import OMAReductions.R_mo_468790_R3_H1_R1_H1_R1_H2_R1

/-!
OpenAI, openai/math (Apache-2.0)
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
部分 Lean 移植来自 laurilehtinen，https://github.com/lefttosolve2/open-math-agents/pull/383012
本文按依赖裁剪、重组并修改证明，缩写原命名空间 OAI.NumberTheory.Transcendence 为 OAT。
-/

-- CurvePeriods.Geometry.Greedy
section
section
noncomputable section
namespace OAT.CurvePeriods
open Module Function
namespace Tests
variable {K L V W X:Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] {J d:Type}
variable {A:Tests K L V} {B:Tests K L W} {C:Tests K L X}
  {E:IntermediateField K L}
public def pre (L:Type) [Field L] [Algebra K L] (f:V →ₗ[K] W) :
    (W →ₗ[K] L) →ₗ[L] (V →ₗ[K] L) where
  toFun ℓ:= ℓ.comp f
  map_add' _ _:= rfl
  map_smul' _ _:= rfl
lemma pre_apply (f:V →ₗ[K] W) (g:W →ₗ[K] L):pre L f g = g.comp f:= rfl
lemma pre_injective (L:Type) [Field L] [Algebra K L] {f:V →ₗ[K] W}
    (hf:Surjective f):Injective (pre L f):= by
  intro ℓ ℓ' h
  ext w
  obtain ⟨v,rfl⟩:= hf w
  exact DFunLike.congr_fun h v
lemma pre_surjective (L:Type) [Field L] [Algebra K L] {f:V →ₗ[K] W}
    (hf:Injective f):Surjective (pre L f):= by
  obtain ⟨g,hg⟩:= f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  intro ℓ
  exact ⟨ℓ.comp g,by rw [pre_apply,LinearMap.comp_assoc,hg]; rfl⟩
lemma Spans.comp (h:B.Spans) {f:V →ₗ[K] W} (hf:Injective f) :
    (B.comp f).Spans:= by
  change Submodule.span L (Set.range (pre L f ∘ B.row)) = ⊤
  rw [Set.range_comp,← Submodule.map_span,h,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (pre_surjective L hf)
lemma Spans.restrict (h:A.Spans) (U:Submodule K V):(A.restrict U).Spans :=
  h.comp U.subtype_injective
lemma DefinedOver.comp (h:B.DefinedOver E) (f:V →ₗ[K] W) :
    (B.comp f).DefinedOver E:= fun j x => h j (f x)
lemma DefinedOver.restrict (h:A.DefinedOver E) (U:Submodule K V) :
    (A.restrict U).DefinedOver E:= h.comp U.subtype
lemma DefinedOver.sub (h:A.DefinedOver E) [Finite J] (r:J→ A.ι) :
    (A.sub r).DefinedOver E:= fun j => h (r j)
lemma row_mem_flag_of_le {i:A.ι} {s:ℝ} (h:s ≤ A.wt i) :
    A.row i ∈ A.flag s :=
  Submodule.subset_span ⟨i,h,rfl⟩
lemma row_mem_flag (A:Tests K L V) (i):A.row i ∈ A.flag (A.wt i) :=
  row_mem_flag_of_le le_rfl
lemma flag_le_iff {s:ℝ} {p:Submodule L (V →ₗ[K] L)} :
    A.flag s ≤ p ↔ ∀ i,s ≤ A.wt i→ A.row i ∈ p:= by
  constructor
  · exact fun h _ hi => h (row_mem_flag_of_le hi)
  · intro h
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact h i hi
lemma flag_antitone (A:Tests K L V):Antitone A.flag :=
  fun _ _ h => flag_le_iff.mpr fun _ hi => row_mem_flag_of_le (h.trans hi)
lemma Spans.flag_eq_top (h:A.Spans) {s:ℝ} (hw:∀ i,s ≤ A.wt i) :
    A.flag s = ⊤:= by
  apply top_unique
  calc
    _ = _:= h.symm
    _ ≤ _:= by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact row_mem_flag_of_le (hw i)
lemma Pulls.mem {f:V →ₗ[K] W} (h:A.Pulls B f) {s} {ℓ} (hℓ:ℓ ∈ B.flag s) :
    ℓ.comp f ∈ A.flag s:= by
  have:B.flag s ≤ (A.flag s).comap (pre L f) :=
    flag_le_iff.mpr fun i hi => A.flag_antitone hi (h i)
  exact this hℓ
lemma Pulls.trans {f:V →ₗ[K] W} {g:W →ₗ[K] X} (h:A.Pulls B f) (k:B.Pulls C g) :
    A.Pulls C (g.comp f) :=
  fun i => h.mem (k i)
lemma Pulls.refl (A:Tests K L V):A.Pulls A LinearMap.id :=
  fun i => A.row_mem_flag i
lemma pulls_comp (B:Tests K L W) (f:V →ₗ[K] W):(B.comp f).Pulls B f :=
  fun i => (B.comp f).row_mem_flag i
lemma pulls_restrict (A:Tests K L V) (U:Submodule K V):(A.restrict U).Pulls A U.subtype :=
  A.pulls_comp _
lemma pulls_sub (A:Tests K L V) [Finite J] (r:J→ A.ι) :
    A.Pulls (A.sub r) LinearMap.id :=
  fun j => A.row_mem_flag (r j)
lemma Pulls.of_comp {f:V →ₗ[K] W} {g:W →ₗ[K] X} (h:A.Pulls C (g.comp f)) :
    A.Pulls (C.comp g) f :=
  fun i => h i
lemma IsBasis.spans_sub [Finite J] {r:J→ A.ι} (h:A.IsBasis r) :
    (A.sub r).Spans:= h.1
lemma IsBasis.spans [Finite J] {r:J→ A.ι} (h:A.IsBasis r):A.Spans:= by
  apply top_unique
  refine h.1.ge.trans (Submodule.span_mono ?_)
  rintro _ ⟨i,rfl⟩
  exact ⟨r i,rfl⟩
lemma IsBasis.injective [Finite J] {r:J→ A.ι} (h:A.IsBasis r):Injective r :=
  fun _ _ h' => h.2.injective (congrArg A.row h')
public def IsBasis.basis [Finite J] {r:J→ A.ι} (h:A.IsBasis r) :
    Basis J L (V →ₗ[K] L) :=
  Basis.mk h.2 h.1.ge
lemma IsBasis.coe_basis [Finite J] {r:J→ A.ι} (h:A.IsBasis r) :
    (h.basis:J→ _) = A.row ∘ r:= by
  simp [basis]
lemma IsBasis.basis_apply [Finite J] {r:J→ A.ι} (h:A.IsBasis r) (j) :
    h.basis j = A.row (r j) :=
  congrFun h.coe_basis _
public structure Optimal (A:Tests K L V) [Fintype J] (r:J→ A.ι):Prop where
  isBasis:A.IsBasis r
  sum_eq:∑ i,A.wt (r i) = A.cost
section
variable [FiniteDimensional K V]
lemma IsBasis.card [Fintype J] {r:J→ A.ι} (h:A.IsBasis r) :
    Fintype.card J = finrank K V:= by
  rw [← finrank_linearMap_self K L,finrank_eq_card_basis h.basis]
lemma isBasis_of_li [Fintype J] {r:J→ A.ι} (hc:Fintype.card J = finrank K V)
    (h:LinearIndependent L (A.row ∘ r)):A.IsBasis r :=
  ⟨h.span_eq_top_of_card_eq_finrank' (by rw [hc,finrank_linearMap_self]),h⟩
lemma IsBasis.reindex [Fintype J] {r:J→ A.ι} (h:A.IsBasis r)
    {I:Type} [Fintype I] (e:I ≃ J):A.IsBasis (r ∘ e) :=
  isBasis_of_li ((Fintype.card_congr e).trans h.card) (h.2.comp _ e.injective)
lemma Optimal.reindex [Fintype J] {r:J→ A.ι} (h:A.Optimal r)
    {I:Type} [Fintype I] (e:I ≃ J):A.Optimal (r ∘ e) :=
  ⟨h.isBasis.reindex e,(e.sum_comp (A.wt ∘ r)).trans h.sum_eq⟩
lemma Spans.exists_isBasis (h:A.Spans) :
    ∃ r:Fin (finrank K V)→ A.ι,A.IsBasis r:= by
  obtain ⟨I,r,hr,span,li⟩:= exists_linearIndependent' L A.row
  have:Finite I:= .of_injective _ hr
  let:= Fintype.ofFinite I
  have hr:A.IsBasis r:= ⟨span.trans h,li⟩
  exact ⟨_,hr.reindex (Fintype.equivFinOfCardEq hr.card).symm⟩
omit [FiniteDimensional K V] in
private lemma candidates_finite (A:Tests K L V) :
    Set.Finite {b | ∃ r:Fin (finrank K V)→ A.ι,A.IsBasis r ∧ ∑ i,A.wt (r i) = b}:= by
  refine (Set.finite_range (fun r:Fin (finrank K V)→ A.ι => ∑ i,A.wt (r i))).subset ?_
  rintro _ ⟨r,_,rfl⟩
  exact ⟨r,rfl⟩
lemma Spans.exists_optimal (h:A.Spans) :
    ∃ r:Fin (finrank K V)→ A.ι,A.Optimal r:= by
  obtain ⟨u,hu⟩:= h.exists_isBasis
  obtain ⟨r,hr,he⟩:= Set.Nonempty.csSup_mem (by exact ⟨_,u,hu,rfl⟩) A.candidates_finite
  exact ⟨r,hr,he⟩
lemma Spans.exists_optimal' (h:A.Spans) [Fintype J] (hc:Fintype.card J = finrank K V) :
    ∃ r:J→ A.ι,A.Optimal r:= by
  obtain ⟨_,hr⟩:= h.exists_optimal
  exact ⟨_,hr.reindex (Fintype.equivFinOfCardEq hc)⟩
lemma IsBasis.le_cost [Fintype J] {r:J→ A.ι} (h:A.IsBasis r) :
    ∑ i,A.wt (r i) ≤ A.cost:= by
  let e:= (Fintype.equivFinOfCardEq h.card).symm
  exact le_csSup A.candidates_finite.bddAbove ⟨_,h.reindex e,e.sum_comp (A.wt ∘ r)⟩
lemma Spans.cost_eq_sum [Fintype A.ι] (h:A.Spans)
    (hc:Fintype.card A.ι = finrank K V):A.cost = ∑ i,A.wt i:= by
  obtain ⟨r,hr⟩:= h.exists_optimal' hc
  rw [← hr.sum_eq]
  exact (Equiv.ofBijective r
    ⟨hr.isBasis.injective,Finite.injective_iff_surjective.mp hr.isBasis.injective⟩).sum_comp A.wt
lemma Spans.wt_dim_le (h:A.Spans) {m:ℝ} (hm:∀ i,m ≤ A.wt i) :
    m * finrank K V ≤ A.cost:= by
  obtain ⟨r,hr⟩:= h.exists_optimal
  rw [← hr.sum_eq,mul_comm]
  simpa using Finset.sum_le_sum (s:= Finset.univ) (fun i _ => hm (r i))
lemma Spans.le_wt_dim (h:A.Spans) {m:ℝ} (hm:∀ i,A.wt i ≤ m) :
    A.cost ≤ m * finrank K V:= by
  obtain ⟨r,hr⟩:= h.exists_optimal
  rw [← hr.sum_eq,mul_comm]
  simpa using Finset.sum_le_sum (s:= Finset.univ) (fun i _ => hm (r i))
lemma Spans.cost_const (h:A.Spans) {m:ℝ} (hm:∀ i,A.wt i = m) :
    A.cost = m * finrank K V :=
  le_antisymm (h.le_wt_dim fun i => (hm i).le) (h.wt_dim_le fun i => (hm i).ge)
lemma Spans.cost_dim_zero (h:A.Spans) (hc:finrank K V = 0):A.cost = 0:= by
  obtain ⟨r,hr⟩:= h.exists_optimal
  have:IsEmpty (Fin (finrank K V)):= by rw [hc]; infer_instance
  rw [← hr.sum_eq,Finset.univ_eq_empty,Finset.sum_empty]
omit [FiniteDimensional K V] in
lemma update_li [DecidableEq J] (b:Basis J K V) {x:V} {i:J}
    (hx:b.repr x i ≠ 0):LinearIndependent K (update (b:J→ V) i x):= by
  refine b.linearIndependent.update _ _ ⟨1,one_mem _,b.repr x,mem_nonZeroDivisors_of_ne_zero hx,?_⟩
  rw [one_smul,b.linearCombination_repr]
variable [Fintype J]
lemma sum_apply_update {α:Type} [DecidableEq J] (f:α→ ℝ) (g:J→ α) (i:J) (x:α) :
    ∑ j,f (update g i x j) = f x - f (g i) + ∑ j,f (g j):= by
  change (∑ j,(f ∘ update g i x) j) = _
  rw [comp_update,Finset.sum_update_of_mem (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => f (g j)) (Finset.mem_univ i),
    ← Finset.erase_eq]
  rw [← add_assoc,sub_add_cancel]
  rfl
namespace Optimal
variable {r:J→ A.ι}
lemma wt_le (h:A.Optimal r) {i:J} {j:A.ι}
    (hc:h.isBasis.basis.repr (A.row j) i ≠ 0):A.wt j ≤ A.wt (r i):= by
  classical
  have:A.IsBasis (update r i j):= by
    apply isBasis_of_li h.isBasis.card
    rw [comp_update,← h.isBasis.coe_basis]
    exact update_li _ hc
  have hb:= this.le_cost
  rw [sum_apply_update,h.sum_eq,add_le_iff_nonpos_left] at hb
  exact sub_nonpos.mp hb
lemma repr_eq_zero (h:A.Optimal r) {s:ℝ} {ℓ} (hℓ:ℓ ∈ A.flag s)
    {i:J} (hi:A.wt (r i) < s):h.isBasis.basis.repr ℓ i = 0:= by
  have:A.flag s ≤ LinearMap.ker (h.isBasis.basis.coord i):= by
    refine flag_le_iff.mpr fun j hj => ?_
    change h.isBasis.basis.repr (A.row j) i = 0
    by_contra hc
    exact hi.not_ge (hj.trans (h.wt_le hc))
  exact this hℓ
lemma pulls (h:A.Optimal r):(A.sub r).Pulls A LinearMap.id:= by
  intro j
  change A.row j ∈ _
  rw [← h.isBasis.basis.sum_repr (A.row j)]
  apply Submodule.sum_mem
  intro i _
  by_cases hi:h.isBasis.basis.repr (A.row j) i = 0
  · rw [hi,zero_smul]
    exact Submodule.zero_mem _
  · apply Submodule.smul_mem
    rw [h.isBasis.basis_apply]
    exact row_mem_flag_of_le (A:= A.sub r) (i:= i) (h.wt_le hi)
end Optimal
lemma exists_perm_repr (b:Basis J K V) {x:J→ V} (hli:LinearIndependent K x) :
    ∃ σ:Equiv.Perm J,∀ i,b.repr (x i) (σ i) ≠ 0:= by
  classical
  have:= (b.is_basis_iff_det.mp ⟨hli,
    hli.span_eq_top_of_card_eq_finrank' (finrank_eq_card_basis b).symm⟩).ne_zero
  rw [Basis.det_apply,Matrix.det_apply'] at this
  obtain ⟨σ,_,h⟩:= Finset.exists_ne_zero_of_sum_ne_zero this
  exact ⟨σ,fun i => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h) i (Finset.mem_univ _)⟩
lemma le_cost_of_mem_flag (h:A.Spans) {x:J→ V →ₗ[K] L} {w:J→ ℝ}
    (hc:Fintype.card J = finrank K V) (hli:LinearIndependent L x)
    (hw:∀ i,x i ∈ A.flag (w i)) :
    ∑ i,w i ≤ A.cost:= by
  obtain ⟨r,hr⟩:= h.exists_optimal' hc
  obtain ⟨σ,hσ⟩:= exists_perm_repr hr.isBasis.basis hli
  calc
    _ ≤ ∑ i,A.wt (r (σ i)):= by
      apply Finset.sum_le_sum
      intro i _
      exact le_of_not_gt fun hi => hσ i (hr.repr_eq_zero (hw i) hi)
    _ = A.cost:= (Equiv.sum_comp σ (A.wt ∘ r)).trans hr.sum_eq
omit [FiniteDimensional K V] in
private lemma li_sum {I:Type} [Fintype I] {f:V →ₗ[K] W}
    {x:I→ V} {y:J→ V} (hx:LinearIndependent K (f ∘ x)) (hy:LinearIndependent K y)
    (h0:∀ j,f (y j) = 0) :
    LinearIndependent K (Sum.elim x y):= by
  rw [Fintype.linearIndependent_iff] at hx hy ⊢
  intro g h
  rw [Fintype.sum_sum_type] at h
  have h1:= congrArg f h
  simp only [map_add,map_sum,map_smul,Sum.elim_inr,h0,smul_zero,Finset.sum_const_zero,add_zero,
    map_zero] at h1
  have hi:∀ i,g (.inl i) = 0:= hx _ h1
  simp only [hi,zero_smul,Finset.sum_const_zero,zero_add] at h
  rintro (i|j)
  · exact hi i
  · exact hy _ h j
variable [FiniteDimensional K W]
lemma Pulls.cost_add_cost_le [FiniteDimensional K X]
    {f:V →ₗ[K] W} (h:A.Pulls B f) (hA:A.Spans) (hB:B.Spans)
    (hf:Surjective f)
    {g:X →ₗ[K] V} (hg:Injective g) (hgf:LinearMap.range g = LinearMap.ker f) :
    (A.comp g).cost + B.cost ≤ A.cost:= by
  obtain ⟨r,hr⟩:= (hA.comp hg).exists_optimal
  obtain ⟨s,hs⟩:= hB.exists_optimal
  have he:_ = _:= Fintype.sum_sum_type
    (Sum.elim ((A.comp g).wt ∘ r) (B.wt ∘ s))
  simp only [Sum.elim_inl,Sum.elim_inr,comp_apply,hr.sum_eq,hs.sum_eq] at he
  rw [← he]
  refine le_cost_of_mem_flag
    (x:= Sum.elim (A.row ∘ r) (pre L f ∘ B.row ∘ s)) hA ?_ ?_ ?_
  · rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
      ← f.finrank_range_add_finrank_ker,LinearMap.range_eq_top.mpr hf,finrank_top,
      ← hgf,LinearMap.finrank_range_of_inj hg,add_comm]
  · apply li_sum (f:= pre L g)
    · exact hr.isBasis.2
    · exact hs.isBasis.2.map' _ (LinearMap.ker_eq_bot.mpr (pre_injective L hf))
    · intro j
      ext x
      have:f (g x) = 0 :=
        LinearMap.mem_ker.mp (hgf.le ⟨x,rfl⟩)
      change B.row (s j) (f (g x)) = 0
      rw [this,map_zero]
  · rintro (i|j)
    · exact A.row_mem_flag (r i)
    · exact h (s j)
lemma Pulls.cost_surjective {f:V →ₗ[K] W} (h:A.Pulls B f)
    (hA:A.Spans) (hB:B.Spans) (hf:Surjective f) :
    (A.restrict (LinearMap.ker f)).cost + B.cost ≤ A.cost :=
  h.cost_add_cost_le hA hB hf (Submodule.subtype_injective _) (Submodule.range_subtype _)
omit [FiniteDimensional K W] in
lemma Pulls.cost_ker_range {f:V →ₗ[K] W} (h:A.Pulls B f)
    (hA:A.Spans) (hB:B.Spans) :
    (A.restrict (LinearMap.ker f)).cost + (B.restrict (LinearMap.range f)).cost ≤ A.cost:= by
  have h':A.Pulls (B.restrict _) f.rangeRestrict:= fun j => h j
  rw [← f.ker_rangeRestrict]
  exact h'.cost_surjective hA (hB.restrict _) (LinearMap.range_eq_top.mp f.range_rangeRestrict)
omit [FiniteDimensional K V] in
lemma Spans.cost_bot (hA:A.Spans):(A.restrict ⊥).cost = 0 :=
  (hA.restrict _).cost_dim_zero (by simp)
lemma Pulls.cost_bijective {f:V →ₗ[K] W} (h:A.Pulls B f)
    (hA:A.Spans) (hB:B.Spans) (hf:Bijective f):B.cost ≤ A.cost:= by
  have h':= h.cost_surjective hA hB hf.2
  rwa [LinearMap.ker_eq_bot.mpr hf.1,hA.cost_bot,zero_add] at h'
lemma Pulls.cost_id {A':Tests K L V} (h:A.Pulls A' LinearMap.id)
    (hA:A.Spans) (hB:A'.Spans):A'.cost ≤ A.cost :=
  h.cost_bijective hA hB bijective_id
lemma Spans.cost_equiv (hB:B.Spans) (e:V ≃ₗ[K] W) :
    (B.comp e.toLinearMap).cost = B.cost:= by
  have hA:= hB.comp (f:= e.toLinearMap) e.injective
  have h:B.Pulls (B.comp e.toLinearMap) e.symm.toLinearMap:= by
    apply Pulls.of_comp
    simpa using Pulls.refl B
  exact le_antisymm (h.cost_bijective hB hA e.symm.bijective)
    ((B.pulls_comp _).cost_bijective hA hB e.bijective)
omit [FiniteDimensional K W] in
lemma Spans.cost_comp (hB:B.Spans) {f:V →ₗ[K] W} (hf:Injective f) :
    (B.comp f).cost = (B.restrict (LinearMap.range f)).cost :=
  (hB.restrict _).cost_equiv (LinearEquiv.ofInjective f hf)
lemma Spans.cost_top (hA:A.Spans):(A.restrict ⊤).cost = A.cost :=
  hA.cost_equiv (Submodule.topEquiv)
lemma Spans.cost_le_sub (hA:A.Spans) (U:Submodule K V)
    {m:ℝ} (hm:∀ i,m ≤ A.wt i) :
    m * (finrank K V - (finrank K U:ℝ)) ≤ A.cost - (A.restrict U).cost:= by
  let T:Tests K L (V ⧸ U) :=
    { ι:= _
      row:= finBasis L ((V ⧸ U) →ₗ[K] L)
      wt:= fun _ => m }
  have hT:T.Spans:= (finBasis L ((V ⧸ U) →ₗ[K] L)).span_eq
  have h:A.Pulls T U.mkQ:= by
    intro i
    rw [hA.flag_eq_top hm]
    trivial
  have h':= h.cost_surjective hA hT U.mkQ_surjective
  rw [U.ker_mkQ,hT.cost_const (m:= m) (fun _ => rfl)] at h'
  rw [← U.finrank_quotient_add_finrank,Nat.cast_add,add_sub_cancel_right]
  exact le_sub_iff_add_le'.mpr h'
lemma Spans.cost_le_diff (hA:A.Spans) {U T:Submodule K V} (h:T ≤ U)
    {m:ℝ} (hm:∀ i,m ≤ A.wt i) :
    m * (finrank K U - (finrank K T:ℝ)) ≤ (A.restrict U).cost - (A.restrict T).cost:= by
  have hi:= Submodule.inclusion_injective h
  have hh:= (hA.restrict U).cost_le_sub (LinearMap.range (Submodule.inclusion h)) hm
  rw [LinearMap.finrank_range_of_inj hi,← (hA.restrict U).cost_comp hi] at hh
  exact hh
lemma Spans.finite_cost (hA:A.Spans) :
    Set.Finite (Set.range fun U => (A.restrict U).cost):= by
  classical
  let:= Fintype.ofFinite A.ι
  refine (Set.finite_range (fun s:Finset A.ι => ∑ i ∈ s,A.wt i)).subset ?_
  rintro _ ⟨U,rfl⟩
  obtain ⟨r,hr⟩:= (hA.restrict U).exists_optimal
  change (A.restrict U).cost ∈ _
  rw [← hr.sum_eq]
  exact ⟨Finset.univ.image r,Finset.sum_image hr.isBasis.injective.injOn⟩
end
lemma definedOver_basis [Fintype J] (b:Basis J K V) :
    A.DefinedOver E ↔ ∀ i j,A.row i (b j) ∈ E:= by
  refine ⟨fun h i j => h i (b j),fun h i x => ?_⟩
  rw [← b.sum_repr x,map_sum]
  exact E.sum_mem fun j _ => by
    rw [map_smul,Algebra.smul_def]
    exact E.mul_mem (E.algebraMap_mem _) (h _ _)
variable [Finite d] [Finite J]
lemma matrix_apply (T:Tests K L (d→ K)) (i:T.ι) (j:d) :
    T.matrix i j = T.row i (Pi.basisFun K d j) :=
  Basis.constr_symm_apply _ _ _ _
lemma matrix_ofMatrix (K:Type) [Field K] [Algebra K L] (M:Matrix J d L) (w:J→ ℝ) :
    (ofMatrix K M w).matrix = M:= by
  ext i j
  exact congrFun (((Pi.basisFun K d).constr L).symm_apply_apply (M i)) j
lemma ofMatrix_matrix (T:Tests K L (d→ K)) :
    ofMatrix K T.matrix T.wt = T:= by
  cases T with
  | mk I R w =>
    change mk I (fun j => ((Pi.basisFun K d).constr L)
      (((Pi.basisFun K d).constr L).symm (R j))) w = _
    simp only [LinearEquiv.apply_symm_apply]
lemma definedOver_matrix (T:Tests K L (d→ K)) :
    T.DefinedOver E ↔ ∀ i j,T.matrix i j ∈ E:= by
  let:= Fintype.ofFinite d
  simp only [matrix_apply]
  exact definedOver_basis _
lemma ofMatrix_definedOver (M:Matrix J d L) (w:J→ ℝ) :
    (ofMatrix K M w).DefinedOver E ↔ ∀ i j,M i j ∈ E:= by
  rw [definedOver_matrix,matrix_ofMatrix]
lemma matrix_li_iff (T:Tests K L (d→ K)) :
    LinearIndependent L T.matrix.row ↔ LinearIndependent L T.row:= by
  let e:= ((Pi.basisFun K d).constr (M':= L) L).symm
  exact ⟨LinearIndependent.of_comp e.toLinearMap,fun h => h.map' e.toLinearMap e.ker⟩
lemma ofMatrix_cost {d:Type} [Fintype d] (K:Type) [Field K] [Algebra K L] {M:Matrix d d L}
    (h:LinearIndependent L M.row) (w:d→ ℝ) :
    (ofMatrix K M w).cost = ∑ i,w i:= by
  let:Fintype (ofMatrix K M w).ι:= inferInstanceAs (Fintype d)
  exact (ofMatrix_spans K h w).cost_eq_sum (finrank_fintype_fun_eq_card K).symm
variable (K L d)
lemma coords_apply (i:d) (x:d→ K) :
    (coords K L d).row i x = algebraMap K L (x i):= rfl
lemma matrix_coords [DecidableEq d] :
    (coords K L d).matrix = (1:Matrix d d L):= by
  ext i j
  rw [matrix_apply,coords_apply,Pi.basisFun_apply,Pi.single_apply,Matrix.one_apply]
  split <;> simp
lemma coords_li:LinearIndependent L (coords K L d).row:= by
  classical
  let:= Fintype.ofFinite d
  rw [← matrix_li_iff,matrix_coords]
  exact (Matrix.linearIndependent_rows_iff_isUnit (A:= (1:Matrix d d L))).mpr isUnit_one
lemma coords_spans:(coords K L d).Spans:= by
  let h:Fintype d:= Fintype.ofFinite d
  let:Fintype (coords K L d).ι:= h
  apply (coords_li K L d).span_eq_top_of_card_eq_finrank'
  rw [finrank_linearMap_self,finrank_fintype_fun_eq_card]
lemma coords_definedOver (E:IntermediateField K L):(coords K L d).DefinedOver E :=
  fun _ _ => E.algebraMap_mem _
end Tests
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Geometry.Quotient
section
section
noncomputable section
namespace OAT.CurvePeriods
open Module Function
namespace Tests
variable {K L V W X:Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] {J d:Type}
variable {A:Tests K L V} {E:IntermediateField K L}
lemma repr_mem [Fintype J] (b:Basis J L (V →ₗ[K] L))
    (hb:∀ j x,b j x ∈ E) {ℓ:V →ₗ[K] L} (hℓ:∀ x,ℓ x ∈ E) (j:J) :
    b.repr ℓ j ∈ E:= by
  let inc:= Algebra.linearMap E L
  have hinj:Injective inc:= (algebraMap E L).injective
  obtain ⟨p,hp⟩:= inc.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let P:= inc.comp p
  have hfix (x:L) (hx:x ∈ E):P x = x :=
    congrArg inc (DFunLike.congr_fun hp (⟨x,hx⟩:E))
  have hm (x y:L) (hy:y ∈ E):P (x * y) = P x * y:= by
    rw [mul_comm x,mul_comm (P x)]
    exact map_smul P (⟨y,hy⟩:E) x
  let c:= fun j => P (b.repr ℓ j)
  have hc:∑ i,c i • b i = ℓ:= by
    ext x
    have hx:= congrArg P (DFunLike.congr_fun (b.sum_repr ℓ) x)
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,map_sum,hfix _ (hℓ x)] at hx ⊢
    exact (Finset.sum_congr rfl (fun i _ => (hm _ _ (hb i x)).symm)).trans hx
  have:= b.repr_sum_self c
  rw [hc] at this
  rw [congrFun this j]
  exact (p _).prop
lemma Pulls.spans {B:Tests K L W} {f:V →ₗ[K] W} (h:A.Pulls B f)
    (hB:B.Spans) (hf:Injective f):A.Spans:= by
  refine top_unique ((hB.comp hf).ge.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨j,rfl⟩
  have:A.flag (B.wt j) ≤ Submodule.span L (Set.range A.row) :=
    flag_le_iff.mpr fun i _ => Submodule.subset_span ⟨i,rfl⟩
  exact this (h j)
lemma pulls_left (A B:Tests K L V):(A.append B).Pulls A LinearMap.id :=
  fun i => (A.append B).row_mem_flag (Sum.inl i)
lemma pulls_right (A B:Tests K L V):(A.append B).Pulls B LinearMap.id :=
  fun i => (A.append B).row_mem_flag (Sum.inr i)
lemma Pulls.append {B C:Tests K L W} {f:V →ₗ[K] W} (h:A.Pulls B f) (k:A.Pulls C f) :
    A.Pulls (B.append C) f:= by
  rintro (i|i)
  · exact h i
  · exact k i
variable [Fintype J] {f:V →ₗ[K] W} {r:J→ A.ι}
private lemma residual [FiniteDimensional K V] (hA:A.Spans) (hE:A.DefinedOver E)
    (hf:Surjective f) (hr:(A.restrict (LinearMap.ker f)).Optimal r) :
    ∃ B:Tests K L W,B.Spans ∧ B.DefinedOver E ∧ A.Pulls B f ∧
      ((A.sub r).append (B.comp f)).Pulls A LinearMap.id:= by
  obtain ⟨g,hg⟩:= f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  let U:= LinearMap.ker f
  let res:= pre L U.subtype
  let b:= hr.isBasis.basis
  let lift:= b.constr L (A.row ∘ r)
  have hL (ℓ):res (lift ℓ) = ℓ:= by
    have:res.comp lift = LinearMap.id:= by
      refine b.ext fun j => ?_
      rw [LinearMap.comp_apply,show lift (b j) = A.row (r j) from Basis.constr_basis _ _ _ _]
      exact (hr.isBasis.basis_apply j).symm
    exact DFunLike.congr_fun this ℓ
  let R:= LinearMap.id - lift.comp res
  have hR (ℓ):res (R ℓ) = 0:= by
    change res (ℓ - lift _) = 0
    rw [map_sub,hL,sub_self]
  let q:= (pre L g).comp R
  have hq (ℓ):(q ℓ).comp f = ℓ - lift (res ℓ):= by
    ext x
    have hm:g (f x) - x ∈ U:= by
      apply LinearMap.mem_ker.mpr
      rw [map_sub,← LinearMap.comp_apply,hg,LinearMap.id_apply,sub_self]
    have hm':R ℓ (g (f x) - x) = 0 :=
      DFunLike.congr_fun (hR ℓ) ⟨_,hm⟩
    rw [map_sub,sub_eq_zero] at hm'
    exact hm'
  have hflag (j):lift (res (A.row j)) ∈ (A.sub r).flag (A.wt j):= by
    unfold lift
    rw [Basis.constr_apply_fintype]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    by_cases hi:b.equivFun (res (A.row j)) i = 0
    · rw [hi,zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (row_mem_flag_of_le (A:= A.sub r) (i:= i) (hr.wt_le hi))
  let B:Tests K L W :=
    { ι:= A.ι
      row:= q ∘ A.row
      wt:= A.wt }
  refine ⟨B,?_,?_,?_,?_⟩
  · change Submodule.span L (Set.range (q ∘ A.row)) = ⊤
    rw [Set.range_comp,← Submodule.map_span,hA,Submodule.map_top]
    apply LinearMap.range_eq_top.mpr
    intro ℓ
    refine ⟨ℓ.comp f,pre_injective L hf ?_⟩
    have hm:res (ℓ.comp f) = 0:= by
      ext x
      change ℓ (f x.val) = 0
      rw [LinearMap.mem_ker.mp x.prop,map_zero]
    rw [pre_apply,hq,hm,map_zero,sub_zero]
    rfl
  · intro j y
    change A.row j (g y) - lift (res (A.row j)) (g y) ∈ E
    apply E.sub_mem (hE _ _)
    unfold lift
    rw [Basis.constr_apply_fintype,LinearMap.sum_apply]
    have hb (i) (x):b i x ∈ E:= by
      rw [show b i = _ from hr.isBasis.basis_apply i]
      exact hE _ _
    refine E.sum_mem fun i _ => ?_
    exact E.mul_mem (repr_mem b hb (ℓ:= res (A.row j)) (fun x => hE j x) i) (hE (r i) _)
  · intro j
    change (q (A.row j)).comp f ∈ A.flag (A.wt j)
    rw [hq]
    exact Submodule.sub_mem _ (A.row_mem_flag _) ((A.pulls_sub r).mem (hflag j))
  · intro j
    have he:A.row j = (q (A.row j)).comp f + lift (res (A.row j)):= by
      rw [hq,sub_add_cancel]
    change A.row j ∈ _
    rw [he]
    exact Submodule.add_mem _ (((A.sub r).append (B.comp f)).row_mem_flag (Sum.inr j))
      (((A.sub r).pulls_left (B.comp f)).mem (hflag j))
lemma exists_quotient [FiniteDimensional K V] [FiniteDimensional K W]
    (hA:A.Spans) (hE:A.DefinedOver E) (hf:Surjective f) :
    ∃ B:Tests K L W,B.Spans ∧ B.DefinedOver E ∧ A.Pulls B f ∧
      (A.restrict (LinearMap.ker f)).cost + B.cost = A.cost:= by
  obtain ⟨r,hr⟩:= (hA.restrict (LinearMap.ker f)).exists_optimal
  obtain ⟨B,hB,hBE,hAB,hC⟩:= residual hA hE hf hr
  refine ⟨B,hB,hBE,hAB,le_antisymm (hAB.cost_surjective hA hB hf) ?_⟩
  obtain ⟨s,hs⟩:= hB.exists_optimal
  let T:= (A.sub r).append ((B.sub s).comp f)
  have hp:T.Pulls A LinearMap.id:= by
    have h1:T.Pulls (A.sub r) LinearMap.id:= pulls_left _ _
    have h2:T.Pulls ((B.sub s).comp f) LinearMap.id:= pulls_right _ _
    have h3:T.Pulls (B.comp f) LinearMap.id:= Pulls.of_comp
      ((h2.trans ((B.sub s).pulls_comp f)).trans hs.pulls)
    exact (h1.append h3).trans hC
  have hT:= hp.spans hA injective_id
  apply le_trans (hp.cost_id hT hA)
  let e:Fin (finrank K f.ker) ⊕ Fin (finrank K W) ≃ T.ι:= Equiv.refl _
  let:Fintype T.ι:= inferInstanceAs (Fintype (Fin (finrank K f.ker) ⊕ Fin (finrank K W)))
  have hc:Fintype.card T.ι = finrank K V:= (Fintype.card_congr e).symm.trans (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
      ← f.finrank_range_add_finrank_ker,LinearMap.range_eq_top.mpr hf,finrank_top,add_comm])
  exact le_of_eq (calc
    T.cost = ∑ i,T.wt i:= hT.cost_eq_sum hc
    _ = ∑ i,T.wt (e i):= (e.sum_comp T.wt).symm
    _ = (∑ i,A.wt (r i)) + ∑ i,B.wt (s i) :=
      Fintype.sum_sum_type (Sum.elim (A.wt ∘ r) (B.wt ∘ s))
    _ = _:= congrArg₂ (· + ·) hr.sum_eq hs.sum_eq)
end Tests
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Geometry.Cost
section
section
noncomputable section
namespace OAT.CurvePeriods
open Module Function Filter Arith
open scoped Topology
variable {K:Type} [Field K] [NumberField K] {S:Marks K}
  {d e:Type}
namespace TestSystem
variable {A:TestSystem S d} {B:TestSystem S e}
  {E:LocalCoeff S}
public abbrev comp (B:TestSystem S e) (f:(d→ K) →ₗ[K] (e→ K)) (hf:Injective f) :
    TestSystem S d where
  test v:= (B.test v).comp f
  spans v:= (B.spans v).comp hf
lemma DefinedOver.comp (h:B.DefinedOver E) (f:(d→ K) →ₗ[K] (e→ K)) (hf:Injective f) :
    (B.comp f hf).DefinedOver E :=
  fun v => (h v).comp f
lemma Pulls.refl (A:TestSystem S d):A.Pulls A LinearMap.id :=
  fun _ => .refl _
lemma Pulls.trans {d':Type} {C:TestSystem S d'} {f g}
    (h:A.Pulls B f) (k:B.Pulls C g):A.Pulls C (g.comp f) :=
  fun v => (h v).trans (k v)
lemma pulls_comp (B:TestSystem S e) (f:(d→ K) →ₗ[K] (e→ K)) (hf:Injective f) :
    (B.comp f hf).Pulls B f :=
  fun v => (B.test v).pulls_comp f
lemma cost_bot (A:TestSystem S d):A.cost ⊥ = 0:= by
  apply Finset.sum_eq_zero
  intro v _
  rw [(A.spans v).cost_bot,mul_zero]
section
variable [Finite d]
lemma cost_top (A:TestSystem S d) :
    A.cost ⊤ = ∑ v,v.val.weight * (A.test v).cost:= by
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [(A.spans v).cost_top]
lemma cost_comp (B:TestSystem S e) (f:(d→ K) →ₗ[K] (e→ K))
    (hf:Injective f) (U:Submodule K (d→ K)) :
    (B.comp f hf).cost U = B.cost (U.map f):= by
  refine Finset.sum_congr rfl fun v _ => ?_
  change _ * ((B.test v).comp (f.comp U.subtype)).cost = _
  rw [(B.spans v).cost_comp (f:= f.comp U.subtype) (hf.comp U.subtype_injective),
    LinearMap.range_comp,Submodule.range_subtype]
lemma cost_comp_top (B:TestSystem S e) (f:(d→ K) →ₗ[K] (e→ K)) (hf:Injective f) :
    (B.comp f hf).cost ⊤ = B.cost (LinearMap.range f):= by
  rw [cost_comp,Submodule.map_top]
lemma Pulls.cost_ker_range {f} (h:A.Pulls B f) :
    A.cost (LinearMap.ker f) + B.cost (LinearMap.range f) ≤ A.cost ⊤:= by
  rw [cost_top]
  unfold cost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left ((h v).cost_ker_range (A.spans v) (B.spans v))
    v.val.weight_pos.le
lemma cost_flag {U:Submodule K (d→ K)} {f:U →ₗ[K] (e→ K)}
    (h:∀ v,((A.test v).restrict U).Pulls (B.test v) f) :
    A.cost ((LinearMap.ker f).map U.subtype) + B.cost (LinearMap.range f) ≤ A.cost U:= by
  unfold cost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ v.val.weight_pos.le
  have hi:Injective (U.subtype ∘ₗ (LinearMap.ker f).subtype) :=
    U.subtype_injective.comp (LinearMap.ker f).subtype_injective
  have hc:= (A.spans v).cost_comp (V:= LinearMap.ker f)
    (f:= U.subtype ∘ₗ (LinearMap.ker f).subtype) hi
  rw [LinearMap.range_comp,Submodule.range_subtype] at hc
  rw [← hc]
  exact (h v).cost_ker_range ((A.spans v).restrict _) (B.spans v)
lemma Pulls.cost_map {f} (h:A.Pulls B f) (U:Submodule K (d→ K)) :
    A.cost (U ⊓ LinearMap.ker f) + B.cost (U.map f) ≤ A.cost U:= by
  have hp (v):= ((A.test v).pulls_restrict U).trans (h v)
  have hc:= cost_flag (A:= A) (B:= B) hp
  rwa [LinearMap.ker_comp,Submodule.map_comap_eq,LinearMap.range_comp,
    Submodule.range_subtype] at hc
lemma Pulls.cost_id {T:TestSystem S d} (h:A.Pulls T LinearMap.id) (U) :
    T.cost U ≤ A.cost U:= by
  simpa [cost_bot] using h.cost_map U
lemma Pulls.cost_eq {T:TestSystem S d} (h:A.Pulls T LinearMap.id)
    (k:T.Pulls A LinearMap.id) :
    A.cost = T.cost :=
  funext fun U => le_antisymm (k.cost_id U) (h.cost_id U)
lemma cost_le_diff {m:S→ ℝ} (hm:∀ v j,m v ≤ (A.test v).wt j)
    {U T:Submodule K (d→ K)} (h:T ≤ U) :
    (∑ v,v.val.weight * m v) * (finrank K U - (finrank K T:ℝ)) ≤ A.cost U - A.cost T:= by
  unfold cost
  rw [Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_assoc,← mul_sub]
  exact mul_le_mul_of_nonneg_left ((A.spans v).cost_le_diff h (hm v)) v.val.weight_pos.le
lemma finite_cost (A:TestSystem S d):(Set.range A.cost).Finite:= by
  have h:= Set.Finite.pi' (fun v => (A.spans v).finite_cost)
  refine (h.image (fun x => ∑ v,v.val.weight * x v)).subset ?_
  rintro _ ⟨U,rfl⟩
  exact ⟨fun v => ((A.test v).restrict U).cost,fun _ => ⟨U,rfl⟩,rfl⟩
lemma exists_quotient [Finite e] (h:A.DefinedOver E)
    {f:(d→ K) →ₗ[K] (e→ K)} (hf:Surjective f) :
    ∃ B:TestSystem S e,B.DefinedOver E ∧ A.Pulls B f ∧
      A.cost (LinearMap.ker f) + B.cost ⊤ = A.cost ⊤:= by
  choose T ht he hp hc using fun v => Tests.exists_quotient (A.spans v) (h v) hf
  refine ⟨⟨T,ht⟩,he,hp,?_⟩
  rw [cost_top,cost_top]
  unfold cost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_add,← hc]
end
lemma exists_basis [Fintype d] (A:TestSystem S d) :
    ∃ B:BasisSystem S d,A.Pulls B.toTest LinearMap.id ∧ B.toTest.Pulls A LinearMap.id ∧
      (∀ E,A.DefinedOver E→ B.toTest.DefinedOver E):= by
  choose r hr using fun v => (A.spans v).exists_optimal' (finrank_fintype_fun_eq_card K).symm
  let T:= fun v => (A.test v).sub (r v)
  let B:BasisSystem S d:= {
    matrix v:= (T v).matrix
    wt v:= (T v).wt
    li v:= (T v).matrix_li_iff.mpr (hr v).isBasis.2 }
  have ht (v):B.toTest.test v = T v:= (T v).ofMatrix_matrix
  exact ⟨B,
    fun v => by rw [ht]; exact (A.test v).pulls_sub (r v),
    fun v => by rw [ht]; exact (hr v).pulls,
    fun _ h v => by rw [ht]; exact (h v).sub (r v)⟩
end TestSystem
namespace BasisSystem
variable [Fintype d] (B:BasisSystem S d) {E:LocalCoeff S}
lemma cost :
    B.toTest.cost ⊤ = ∑ v,v.val.weight * ∑ i,B.wt v i:= by
  rw [B.toTest.cost_top]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact congrArg (_ * ·) (Tests.ofMatrix_cost K (B.li v) _)
lemma definedOver_iff :
    B.toTest.DefinedOver E ↔ ∀ v i j,B.matrix v i j ∈ E v :=
  forall_congr' fun _ => Tests.ofMatrix_definedOver _ _
variable {B}
lemma compound_definedOver (h:B.toTest.DefinedOver E) (k:ℕ) :
    (B.compound k).toTest.DefinedOver E:= by
  rw [definedOver_iff] at h ⊢
  intro v I J
  rw [matrix_compound,Matrix.compound_apply,Matrix.det_apply']
  exact (E v).sum_mem fun _ _ => (E v).mul_mem (intCast_mem _ _)
    ((E v).prod_mem (fun _ _ => h v _ _))
end BasisSystem
public def incidenceCard (n k:ℕ):ℕ:= n.choose k - (n-1).choose k
variable [Fintype d]
open Finset in
lemma sum_sum_powersetCard (k:ℕ) (f:d→ ℝ) :
    (∑ I:Set.powersetCard d k,∑ i ∈ I.val,f i) =
      incidenceCard (Fintype.card d) k * ∑ i,f i:= by
  classical
  calc
    _ = ∑ I ∈ powersetCard k univ,∑ i ∈ I,f i:= by
      symm
      apply sum_subtype
      intro I
      simp
    _ = ∑ i,∑ _I ∈ (powersetCard k univ).filter (i ∈ ·),f i :=
      sum_comm' (fun I i => by simp)
    _ = _:= by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have hc:= card_filter_add_card_filter_not (s:= powersetCard k univ) (i ∈ ·)
      have he:(powersetCard k univ).filter (fun I => ¬i ∈ I) =
          powersetCard k (univ.erase i):= by ext; simp [subset_erase,and_comm]
      rw [he,card_powersetCard,card_powersetCard,card_erase_of_mem (mem_univ i),
        card_univ] at hc
      rw [sum_const,nsmul_eq_mul,incidenceCard,← hc,Nat.add_sub_cancel]
lemma BasisSystem.cost_compound (B:BasisSystem S d) (k:ℕ) :
    (B.compound k).toTest.cost ⊤ =
      incidenceCard (Fintype.card d) k * B.toTest.cost ⊤:= by
  rw [cost,cost,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp_rw [wt_compound]
  rw [sum_sum_powersetCard,mul_left_comm]
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Geometry.Mag
section
section
noncomputable section
namespace OAT.CurvePeriods
open Module Function
namespace Tests
variable {K L V W X:Type} [Field K] [NormedField L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] {J d:Type}
open Real
variable (A:Tests K L V) (t:ℝ)
private lemma finite_mag (x:V) :
    Set.Finite (insert 0 (Set.range fun j => exp (A.wt j * t) * ‖A.row j x‖)) :=
  (Set.finite_range _).insert _
lemma mag_nonneg (x:V):0 ≤ A.mag t x :=
  le_csSup (A.finite_mag t x).bddAbove (Set.mem_insert _ _)
lemma le_mag (j:A.ι) (x:V) :
    exp (A.wt j * t) * ‖A.row j x‖ ≤ A.mag t x :=
  le_csSup (A.finite_mag t x).bddAbove (Set.mem_insert_of_mem _ (Set.mem_range_self j))
lemma norm_le (j:A.ι) (x:V) :
    ‖A.row j x‖ ≤ exp (-(A.wt j * t)) * A.mag t x:= by
  rw [exp_neg,le_inv_mul_iff₀ (exp_pos _)]
  exact A.le_mag _ _ _
variable {A t}
lemma mag_le {x:V} {b:ℝ} (hb:0 ≤ b)
    (h:∀ j,exp (A.wt j * t) * ‖A.row j x‖ ≤ b):A.mag t x ≤ b:= by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro _ (rfl|⟨j,rfl⟩)
  · exact hb
  · exact h j
lemma mag_le_iff {x:V} {b:ℝ} (hb:0 ≤ b) :
    A.mag t x ≤ b ↔ ∀ j,exp (A.wt j * t) * ‖A.row j x‖ ≤ b :=
  ⟨fun h j => (A.le_mag t j x).trans h,mag_le hb⟩
lemma mag_le_exp {x:V} {u:ℝ} :
    A.mag t x ≤ exp u ↔ ∀ j,‖A.row j x‖ ≤ exp (u - A.wt j * t):= by
  simp only [mag_le_iff (exp_pos u).le,exp_sub,le_div_iff₀' (exp_pos _)]
lemma mag_le_rpow {x:V} {H s:ℝ} (hH:0 < H) :
    A.mag (log H) x ≤ H ^ s ↔ ∀ j,‖A.row j x‖ ≤ H ^ (s - A.wt j):= by
  simp only [rpow_def_of_pos hH,mag_le_exp,sub_mul,mul_comm (log H)]
variable (A t)
lemma mag_zero:A.mag t 0 = 0 :=
  le_antisymm (mag_le le_rfl (by simp)) (mag_nonneg ..)
lemma mag_iSup (x:V) :
    A.mag t x = ⨆ j,exp (A.wt j * t) * ‖A.row j x‖:= by
  apply le_antisymm
  · exact mag_le (Real.iSup_nonneg (fun _ => by positivity)) (le_ciSup ((Set.finite_range _).bddAbove))
  · exact Real.iSup_le (fun j => A.le_mag _ j _) (mag_nonneg ..)
lemma mag_smul (c:K) (x:V) :
    A.mag t (c • x) = ‖algebraMap K L c‖ * A.mag t x:= by
  rw [mag_iSup,mag_iSup,Real.mul_iSup_of_nonneg (norm_nonneg _)]
  simp_rw [map_smul,Algebra.smul_def,norm_mul,mul_left_comm ‖_‖]
lemma mag_add_le (x y:V):A.mag t (x+y) ≤ A.mag t x + A.mag t y:= by
  refine mag_le (add_nonneg (mag_nonneg ..) (mag_nonneg ..)) fun j => ?_
  rw [map_add]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (exp_pos _).le).trans ?_
  rw [mul_add]
  exact add_le_add (A.le_mag ..) (A.le_mag ..)
lemma mag_nonarch (h:IsNonarchimedean (norm:L→ ℝ)) :
    IsNonarchimedean (A.mag t):= by
  intro x y
  refine mag_le ((mag_nonneg ..).trans (le_max_left ..)) fun j => ?_
  rw [map_add]
  refine (mul_le_mul_of_nonneg_left (h ..) (exp_pos _).le).trans ?_
  rw [mul_max_of_nonneg _ _ (exp_pos _).le]
  exact max_le_max (A.le_mag ..) (A.le_mag ..)
lemma mag_comp (f:W →ₗ[K] V) (x:W) :
    (A.comp f).mag t x = A.mag t (f x):= rfl
lemma mag_restrict (U:Submodule K V) (x:U) :
    (A.restrict U).mag t x = A.mag t x:= rfl
lemma mag_sub [Finite J] (r:J→ A.ι) (x:V) :
    (A.sub r).mag t x ≤ A.mag t x :=
  mag_le (mag_nonneg ..) fun j => A.le_mag t (r j) x
lemma mag_append (B:Tests K L V) (x:V) :
    (A.append B).mag t x = max (A.mag t x) (B.mag t x):= by
  apply le_antisymm
  · refine mag_le ((mag_nonneg ..).trans (le_max_left ..)) ?_
    rintro (i|i)
    · exact (A.le_mag t i x).trans (le_max_left ..)
    · exact (B.le_mag t i x).trans (le_max_right ..)
  · exact max_le
      (mag_le (mag_nonneg ..) fun i => (A.append B).le_mag t (Sum.inl i) x)
      (mag_le (mag_nonneg ..) fun i => (A.append B).le_mag t (Sum.inr i) x)
lemma mag_coords (L:Type) [NormedField L] [Algebra K L] [Finite d] (x:d→ K) :
    (coords K L d).mag t x = ⨆ i,‖algebraMap K L (x i)‖:= by
  rw [mag_iSup]
  change (⨆ i,exp (0 * t) * ‖algebraMap K L (x i)‖) = _
  simp
lemma mag_ofMatrix [Finite J] [Fintype d] (M:Matrix J d L) (w:J→ ℝ) (x:d→ K) :
    (ofMatrix K M w).mag t x =
      ⨆ j,exp (w j * t) * ‖M.mulVec (fun i => algebraMap K L (x i)) j‖:= by
  rw [mag_iSup]
  exact iSup_congr (fun j:J => congrArg (fun y => exp (w j * t) * ‖y‖) (ofMatrix_apply (K:= K) M w j x))
lemma mag_change (t' c:ℝ) (h:∀ j,A.wt j * (t - t') ≤ c) (x:V) :
    A.mag t x ≤ exp c * A.mag t' x:= by
  refine mag_le (mul_nonneg (exp_pos _).le (mag_nonneg ..)) fun j => ?_
  have hj:= h j
  rw [mul_sub,sub_le_iff_le_add] at hj
  refine (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hj) (norm_nonneg _)).trans ?_
  rw [exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (A.le_mag ..) (exp_pos _).le
lemma mag_lip:∃ C:ℝ,0 ≤ C ∧ ∀ (u v:ℝ) (x:V),
    A.mag u x ≤ exp (C * |u - v|) * A.mag v x:= by
  obtain ⟨C,hC⟩:= (Set.finite_range fun j => |A.wt j|).bddAbove
  refine ⟨max C 0,le_max_right ..,fun u v => A.mag_change _ _ _ fun j => ?_⟩
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ((hC ⟨j,rfl⟩).trans (le_max_left ..)) (abs_nonneg _)
variable {A}
lemma bound_flag {s:ℝ} {ℓ} (h:ℓ ∈ A.flag s) :
    ∃ C:ℝ,∀ t:ℝ,0 ≤ t→ ∀ x,exp (s * t) * ‖ℓ x‖ ≤ C * A.mag t x:= by
  induction h using Submodule.span_induction with
  | mem ℓ hm =>
    obtain ⟨j,hj,rfl⟩:= hm
    refine ⟨1,fun t ht x => ?_⟩
    rw [one_mul]
    exact le_trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hj ht)) (norm_nonneg _)) (A.le_mag ..)
  | zero => exact ⟨0,by simp⟩
  | add _ _ _ _ ih ik =>
    obtain ⟨C,hC⟩:= ih
    obtain ⟨D,hD⟩:= ik
    refine ⟨C+D,fun t ht x => ?_⟩
    rw [LinearMap.add_apply,add_mul]
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (exp_pos _).le).trans ?_
    rw [mul_add]
    exact add_le_add (hC _ ht _) (hD _ ht _)
  | smul a _ _ ih =>
    obtain ⟨C,hC⟩:= ih
    refine ⟨‖a‖ * C,fun t ht x => ?_⟩
    rw [LinearMap.smul_apply,smul_eq_mul,norm_mul,mul_left_comm,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC _ ht _) (norm_nonneg _)
private lemma le_exp (x:ℝ):x ≤ exp x:= by linarith [Real.add_one_le_exp x]
lemma Pulls.mag_bound {B:Tests K L W} {f:V →ₗ[K] W} (h:A.Pulls B f) :
    ∃ C:ℝ,∀ t:ℝ,0 ≤ t→ ∀ x,B.mag t (f x) ≤ exp C * A.mag t x:= by
  choose c hc using fun j => bound_flag (h j)
  obtain ⟨C,hC⟩:= (Set.finite_range c).bddAbove
  exact ⟨C,fun t ht x => mag_le (mul_nonneg (exp_pos _).le (mag_nonneg ..))
    fun j => (hc j t ht x).trans (mul_le_mul_of_nonneg_right
      ((hC ⟨j,rfl⟩).trans (le_exp C)) (mag_nonneg ..))⟩
variable {t}
lemma Spans.bound (h:A.Spans) (t:ℝ) (ℓ:V →ₗ[K] L) :
    ∃ C:ℝ,∀ x,‖ℓ x‖ ≤ exp C * A.mag t x:= by
  obtain ⟨s,hs⟩:= (Set.finite_range A.wt).bddBelow
  have hm:ℓ ∈ A.flag s:= by rw [h.flag_eq_top (fun i => hs ⟨i,rfl⟩)]; trivial
  obtain ⟨C,hC⟩:= bound_flag hm
  specialize hC 0 le_rfl
  simp only [mul_zero,exp_zero,one_mul] at hC
  obtain ⟨D,_,hD⟩:= A.mag_lip
  refine ⟨C + D * |0 - t|,fun x => (hC x).trans ?_⟩
  rw [exp_add,mul_assoc]
  exact mul_le_mul (le_exp C) (hD ..) (mag_nonneg ..) (exp_pos _).le
lemma Spans.mag_pos (h:A.Spans) (t:ℝ) {x:V} (hx:x ≠ 0):0 < A.mag t x:= by
  refine lt_of_le_of_ne (mag_nonneg ..) fun he => hx ?_
  let b:= Free.chooseBasis K V
  apply b.repr.injective
  rw [map_zero]
  ext i
  obtain ⟨C,hC⟩:= h.bound t ((Algebra.linearMap K L).comp (b.coord i))
  specialize hC x
  rw [← he,mul_zero,norm_le_zero_iff] at hC
  exact (map_eq_zero (algebraMap K L)).mp hC
lemma Spans.mag_bound (h:A.Spans) (B:Tests K L W) (f:V →ₗ[K] W) (t u:ℝ) :
    ∃ C:ℝ,∀ x,B.mag u (f x) ≤ exp C * A.mag t x:= by
  choose c hc using fun j => h.bound t ((B.row j).comp f)
  obtain ⟨C,hC⟩:= (Set.finite_range fun j => B.wt j * u + c j).bddAbove
  refine ⟨C,fun x => mag_le (mul_nonneg (exp_pos _).le (mag_nonneg ..)) fun j => ?_⟩
  refine (mul_le_mul_of_nonneg_left (hc j x) (exp_pos _).le).trans ?_
  rw [← mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hC ⟨j,rfl⟩)) (mag_nonneg ..)
end Tests
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Geometry.IntegerHeight
section
section
noncomputable section
namespace OAT.CurvePeriods
open Arith Filter Real
variable {K F:Type} [Field K] [NumberField K] [Field F] [NumberField F]
variable {d:Type} (v:Place K)
lemma supNormAt_eq (x:d→ K):supNormAt v x = v.abvMax x:= rfl
lemma supNormAt_nonneg (x:d→ K):0 ≤ supNormAt v x:= v.abvMax_nonneg x
@[simp] lemma supNormAt_zero:supNormAt v (0:d→ K) = 0:= v.abvMax_zero
lemma supNormAt_smul (a:K) (x:d→ K) :
    supNormAt v (a • x) = v.abv a * supNormAt v x:= by
  unfold supNormAt
  simp only [Pi.smul_apply,smul_eq_mul,map_mul]
  rw [Real.mul_iSup_of_nonneg (v.abv.nonneg a)]
lemma supNormAt_map (i:K →+* F) (w:Place F) (x:d→ K) :
    supNormAt w (fun j => i (x j)) = supNormAt (w.comap i) x:= by simp [supNormAt]
section Finite
variable [Finite d]
lemma supNormAt_pos {x:d→ K} (hx:x ≠ 0):0 < supNormAt v x :=
  v.abvMax_pos (Set.finite_range x) hx
lemma le_supNormAt (x:d→ K) (j:d):v.abv (x j) ≤ supNormAt v x :=
  v.le_abvMax (Set.finite_range x) j
lemma eventually_supNormAt {x:d→ K} (hx:x ≠ 0) :
    ∀ᶠ v:Place K in cofinite,supNormAt v x = 1 :=
  Place.eventually_abvMax (Set.finite_range x) hx
lemma hasFiniteSupport_log_supNormAt (x:d→ K) :
    Function.HasFiniteSupport (fun v:Place K => log (supNormAt v x)) :=
  Place.hasFiniteSupport_log_abvMax (Set.finite_range x)
lemma projHt_eq_height (x:d→ K) :
    projHt x = Height.logHeight x / Module.finrank ℚ K :=
  (Place.logHeight_eq x (Set.finite_range x)).symm
lemma projHt_nonneg (x:d→ K):0 ≤ projHt x:= by
  rw [projHt_eq_height]
  exact div_nonneg (Height.logHeight_nonneg x) (Nat.cast_nonneg _)
lemma projHt_smul {a:K} (ha:a ≠ 0) (x:d→ K):projHt (a • x) = projHt x:= by
  rw [projHt_eq_height,projHt_eq_height,Height.logHeight_smul_eq_logHeight x ha]
lemma projHt_map (i:K →+* F) (x:d→ K):projHt (fun j => i (x j)) = projHt x:= by
  rw [projHt_eq_height,projHt_eq_height]
  exact Place.normalized_logHeight_comp i (Set.finite_range x)
end Finite
@[simp] lemma projHt_zero:projHt (0:d→ K) = 0:= by simp [projHt]
lemma castVec_ne_zero {x:d→ ℤ} (hx:x ≠ 0):(fun i => (x i:ℚ)) ≠ 0:= by
  obtain ⟨j,hj⟩:= Function.ne_iff.mp hx
  exact Function.ne_iff.mpr ⟨j,Int.cast_ne_zero.mpr hj⟩
open Finset
variable [Fintype d]
lemma exists_primitive_repr {x:d→ ℚ} (hx:x ≠ 0) :
    ∃ (a:ℚ) (y:d→ ℤ),x = a • (fun i => (y i:ℚ)) ∧ univ.gcd y = 1:= by
  have:Nonempty d:= (Function.ne_iff.mp hx).nonempty
  obtain ⟨b,hb⟩:= IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose m hm using hb
  obtain ⟨y,hy,hy'⟩:= Finset.extract_gcd m univ_nonempty
  refine ⟨(univ.gcd m:ℤ) / (b.val:ℚ),y,?_,hy'⟩
  funext i
  have hne:(b.val:ℚ) ≠ 0:= Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero b.property)
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hne,mul_comm]
  specialize hm i
  rw [hy i (mem_univ _)] at hm
  simpa [zsmul_eq_mul] using hm.symm
lemma supNormAt_inf_intCast (w:NumberField.InfinitePlace K) (x:d→ ℤ) :
    supNormAt (.inf w) (fun i => (x i:K)) = ‖x‖:= by
  have e (i):(Place.inf w).abv (x i) = ‖x i‖:= w.map_intCast _
  apply le_antisymm
  · exact Real.iSup_le (fun i => (e i).le.trans (norm_le_pi_norm x i)) (norm_nonneg _)
  · rw [pi_norm_le_iff_of_nonneg (supNormAt_nonneg _ _)]
    exact fun i => (e i).ge.trans (le_supNormAt _ (fun i => (x i:K)) i)
omit [Fintype d] in
lemma supNormAt_intCast_le_one (hv:¬v.IsInf) (x:d→ ℤ) :
    supNormAt v (fun i => (x i:K)) ≤ 1 :=
  Real.iSup_le
    (fun _ => (v.isNonarchimedean hv).apply_intCast_le_one)
    zero_le_one
lemma supNormAt_finite_gcd (v:FinPlace ℚ) {x:d→ ℤ} (hg:univ.gcd x = 1) :
    supNormAt (.fin v) (fun i => (x i:ℚ)) = 1:= by
  have:Nonempty d:= (Finset.gcd_ne_zero_iff.mp (hg ▸ one_ne_zero)).nonempty
  have he:= Place.abvMax_fin_pow v (Set.finite_range (fun i => (x i:ℚ)))
  have:v.deg = 1:= (Place.fin v).rat_deg
  rw [this,pow_one,Rat.iSup_finitePlace_apply_eq_one_of_gcd_eq_one _ hg] at he
  exact he
lemma projHt_gcd {x:d→ ℤ} (hg:univ.gcd x = 1) :
    projHt (fun i => (x i:ℚ)) = log ‖x‖:= by
  simp only [projHt,Place.rat_weight,one_mul]
  rw [Place.finsum_split (hasFiniteSupport_log_supNormAt _)]
  simp [supNormAt_inf_intCast,supNormAt_finite_gcd _ hg]
lemma Marks.finsum_le_sum (S:Marks K) {f:Place K→ ℝ}
    (hf:Function.HasFiniteSupport f) (hout:∀ v ∉ S,f v ≤ 0) :
    ∑ᶠ v,f v ≤ ∑ v:S,f v.val:= by
  rw [← finsum_eq_sum_of_fintype,finsum_subtype_eq_finsum_cond]
  refine le_trans ?_ (finsum_mem_def {v | v ∈ S} f).ge
  refine finsum_le_finsum' hf (S.finite_set.subset (Set.support_indicator_subset ..)) ?_
  intro v
  by_cases hv:v ∈ {v | v ∈ S}
  · rw [Set.indicator_of_mem hv]
  · rw [Set.indicator_of_notMem hv]
    exact hout v hv
lemma exp_projHt_le_prod (S:Marks ℚ) {x:d→ ℤ} (hx:x ≠ 0) :
    exp (projHt (fun i => (x i:ℚ))) ≤
      ∏ v:S,supNormAt v.val (fun i => (x i:ℚ)):= by
  simp only [projHt,Place.rat_weight,one_mul]
  refine le_trans (exp_le_exp.mpr (S.finsum_le_sum (hasFiniteSupport_log_supNormAt _) ?_)) ?_
  · intro v hv
    exact log_nonpos (supNormAt_nonneg _ _)
      (supNormAt_intCast_le_one v (fun h => hv (S.mem_of_isInf h)) _)
  · rw [exp_sum]
    exact (prod_congr rfl (fun _ _ => exp_log (supNormAt_pos _ (castVec_ne_zero hx)))).le
lemma prod_supNormAt_le_norm (S:Marks ℚ) (x:d→ ℤ) :
    (∏ v:S,supNormAt v.val (fun i => (x i:ℚ))) ≤ ‖x‖:= by
  rw [S.prod,Fintype.prod_unique,Marks.inf_val,supNormAt_inf_intCast]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (prod_le_one (fun _ _ => supNormAt_nonneg _ _) (fun p _ =>
      supNormAt_intCast_le_one _ (Place.not_isInf_fin p.val) _))
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Geometry.Height
section
section
noncomputable section
namespace OAT.CurvePeriods
open Arith Module Filter Real
open scoped Topology Classical
variable {K:Type} [Field K] [NumberField K] {S:Marks K} {d e:Type}
open Gauge
namespace Marks
variable (S)
public def fill (f:S→ ℝ) (v:Place K):ℝ :=
  if h:v ∈ S then f ⟨v,h⟩ else 0
@[simp] lemma fill_val (f:S→ ℝ) (v:S):S.fill f v.val = f v :=
  dif_pos v.property
lemma fill_zero (f:S→ ℝ) {v:Place K} (hv:v ∉ S):S.fill f v = 0 :=
  dif_neg hv
lemma eventually_out:∀ᶠ v:Place K in cofinite,v ∉ S:= by
  simpa [Filter.eventually_cofinite] using S.finite_set
lemma light_fill (f:S→ ℝ):Light (S.fill f) :=
  light_iff_eventually.mpr (S.eventually_out.mono (fun _ => S.fill_zero f))
lemma mean_eq_sum {f:Place K→ ℝ} (h:∀ v ∉ S,f v = 0) :
    mean f = ∑ v:S,v.val.weight * f v.val:= by
  have hl:Light f:= light_iff_eventually.mpr (S.eventually_out.mono h)
  rw [← hl.hasSum.tsum_eq,← tsum_subtype_eq_of_support_subset (s:= {v | v ∈ S})]
  · change (∑' v:S,v.val.weight * f v.val) = _
    rw [tsum_fintype]
  · intro v hv
    by_contra hvs
    exact hv (by dsimp; rw [h v hvs,mul_zero])
lemma mean_fill (f:S→ ℝ) :
    mean (S.fill f) = ∑ v:S,v.val.weight * f v:= by
  rw [S.mean_eq_sum (fun _ => S.fill_zero f)]
  simp_rw [S.fill_val]
public def mass:ℝ:= ∑ v:S,v.val.weight
lemma mass_nonneg:0 ≤ S.mass :=
  Finset.sum_nonneg (fun v _ => v.val.weight_pos.le)
lemma mean_fill_const (c:ℝ) :
    mean (S.fill (fun _ => c)) = S.mass * c:= by
  rw [mean_fill,mass,Finset.sum_mul]
end Marks
lemma good_supNormAt [Finite d]:Good (supNormAt (K:= K) (d:= d)):= good_sup
lemma hasMean_projHt [Finite d] (x:d→ K) :
    HasMean (fun v => log (supNormAt v x)) (projHt x) :=
  good_supNormAt.hasMean_height x
lemma Tests.Spans.isGauge {V:Type} [AddCommGroup V] [Module K V] {v:Place K}
    {A:Tests K v.Completion V} (h:A.Spans) (t:ℝ) :
    IsGauge v (A.mag t) where
  nonneg:= A.mag_nonneg t
  add_le:= A.mag_add_le t
  smul a x:= by rw [Tests.mag_smul,Place.norm_algebraMap,abv_place]
  nonarch hv:= A.mag_nonarch t ((isSeminorm_completion v).nonarch hv)
  bound f:= by
    obtain ⟨C,hC⟩:= h.bound t ((Algebra.linearMap K v.Completion).comp f)
    refine ⟨exp C,fun x => ?_⟩
    rw [abv_place,← Place.norm_algebraMap]
    exact hC x
namespace TestSystem
variable (A:TestSystem S d) (t:ℝ)
lemma mag_marked (v:S):A.mag t v.val = (A.test v).mag t:= by
  ext
  rw [mag,dif_pos v.property]
lemma mag_unmarked {v:Place K} (hv:v ∉ S):A.mag t v = supNormAt v:= by
  ext
  rw [mag,dif_neg hv]
lemma mag_eq_test {v:Place K} (hv:v ∈ S) :
    A.mag t v = (A.test ⟨v,hv⟩).mag t :=
  A.mag_marked t ⟨v,hv⟩
variable [Finite d]
lemma good:Good (A.mag t) :=
  good_of_eventuallyEq (fun v => by
    by_cases hv:v ∈ S
    · rw [A.mag_eq_test t hv]
      exact (A.spans ⟨v,hv⟩).isGauge t
    · rw [A.mag_unmarked t hv]
      exact isGauge_sup v) good_supNormAt
    (S.eventually_out.mono fun _ hv => A.mag_unmarked t hv)
lemma mag_nonneg (v) (x):0 ≤ A.mag t v x:= (A.good t).nonneg ..
lemma mag_pos (v) {x} (hx:x ≠ 0):0 < A.mag t v x:= (A.good t).pos v hx
lemma mag_zero (v):A.mag t v 0 = 0:= (A.good t).map_zero _
lemma mag_smul (v) (c:K) (x):A.mag t v (c • x) = v.abv c * A.mag t v x :=
  (A.good t).smul v c x
lemma hasMean_ht (x):HasMean (fun v => log (A.mag t v x)) (A.ht t x) :=
  (A.good t).hasMean_height x
lemma ht_smul {c:K} (hc:c ≠ 0) (x):A.ht t (c • x) = A.ht t x :=
  (A.good t).height_smul hc x
lemma ht_zero:A.ht t 0 = 0:= (A.good t).height_zero
lemma ht_sub_projHt (x) :
    A.ht t x - projHt x =
      ∑ v:S,v.val.weight *
        (log ((A.test v).mag t x) - log (supNormAt v.val x)):= by
  rw [← ((A.hasMean_ht t x).sub (hasMean_projHt x)).eq,S.mean_eq_sum]
  · simp_rw [mag_marked]
  · intro v hv
    rw [A.mag_unmarked t hv,sub_self]
lemma ht_sub_ht (B:TestSystem S d) (u:ℝ) (x) :
    A.ht t x - B.ht u x =
      ∑ v:S,v.val.weight *
        (log ((A.test v).mag t x) - log ((B.test v).mag u x)):= by
  rw [← ((A.hasMean_ht t x).sub (B.hasMean_ht u x)).eq,S.mean_eq_sum]
  · simp_rw [mag_marked]
  · intro v hv
    rw [A.mag_unmarked t hv,B.mag_unmarked u hv,sub_self]
lemma ht_le_of_marked {A B:TestSystem S d} {t u:ℝ} {x} (hx:x ≠ 0)
    {C:S→ ℝ} (h:∀ v,(A.test v).mag t x ≤ exp (C v) * (B.test v).mag u x) :
    A.ht t x ≤ B.ht u x + ∑ v:S,v.val.weight * C v:= by
  rw [← sub_le_iff_le_add',ht_sub_ht]
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ v.val.weight_pos.le
  rw [sub_le_iff_le_add,← log_exp (C v),
    ← log_mul (exp_ne_zero _) ((B.spans v).mag_pos u hx).ne']
  exact log_le_log ((A.spans v).mag_pos t hx) (h v)
lemma ht_lip:∃ C:ℝ,0 ≤ C ∧ ∀ (t u:ℝ) (x),
    A.ht t x ≤ A.ht u x + C * |t - u|:= by
  choose c hc h using fun v => (A.test v).mag_lip
  let C:= ∑ v:S,v.val.weight * c v
  have hC:0 ≤ C:= Finset.sum_nonneg (fun v _ => mul_nonneg v.val.weight_pos.le (hc v))
  refine ⟨C,hC,fun t u x => ?_⟩
  by_cases hx:x = 0
  · rw [hx,ht_zero,ht_zero,zero_add]
    exact mul_nonneg hC (abs_nonneg _)
  unfold C
  rw [Finset.sum_mul]
  simp_rw [mul_assoc]
  exact ht_le_of_marked hx fun v => h v t u x
lemma ht_compare (t:ℝ) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ x,|A.ht t x - projHt x| ≤ C:= by
  obtain ⟨E,hE,he⟩:= (A.good t).bound_map good_supNormAt LinearMap.id
  obtain ⟨F,hF,hf⟩:= good_supNormAt.bound_map (A.good t) LinearMap.id
  refine ⟨max (max (mean E) (mean F)) 0,le_max_right ..,fun x => ?_⟩
  by_cases hx:x = 0
  · rw [hx,ht_zero,projHt_zero,sub_self,abs_zero]
    exact le_max_right ..
  apply le_sup_of_le_left
  rw [abs_sub_le_iff]
  constructor
  · exact le_trans (sub_le_iff_le_add'.mpr
      ((A.good t).height_le_add good_supNormAt hF hx (fun v => hf v x))) (le_max_right ..)
  · exact le_trans (sub_le_iff_le_add'.mpr
      (good_supNormAt.height_le_add (A.good t) hE hx (fun v => he v x))) (le_max_left ..)
lemma ht_compare_linear :
    ∃ C:ℝ,0 ≤ C ∧ ∀ t:ℝ,1 ≤ t→ ∀ x,|A.ht t x - projHt x| ≤ C * t:= by
  obtain ⟨C,hC,h⟩:= A.ht_lip
  obtain ⟨D,hD,g⟩:= A.ht_compare 0
  refine ⟨C + D,add_nonneg hC hD,fun t ht x => ?_⟩
  rw [add_mul]
  refine (abs_sub_le _ (A.ht 0 x) _).trans
    (add_le_add ?_ ((g x).trans (le_mul_of_one_le_right hD ht)))
  rw [abs_sub_le_iff,sub_le_iff_le_add',sub_le_iff_le_add']
  have ht':|t| = t:= abs_of_nonneg (zero_le_one.trans ht)
  constructor
  · simpa only [sub_zero,ht'] using h t 0 x
  · simpa only [zero_sub,abs_neg,ht'] using h 0 t x
variable [Finite e]
lemma ht_map_le (B:TestSystem S e) (f:(d→ K) →ₗ[K] (e→ K))
    (p:ℝ→ (d→ K)→ Prop)
    (h:∀ v,∃ C:ℝ,∀ t x,p t x →
      (B.test v).mag t (f x) ≤ exp C * (A.test v).mag t x) :
    ∃ C:ℝ,∀ t x,p t x→ f x ≠ 0→ B.ht t (f x) ≤ A.ht t x + C:= by
  obtain ⟨E,hE,he⟩:= good_supNormAt.bound_map good_supNormAt f
  choose c hc using h
  let F (v:Place K):= if hv:v ∈ S then c ⟨v,hv⟩ else E v
  have hF:Light F:= by
    rw [light_iff_eventually]
    filter_upwards [hE.eventually,S.eventually_out] with v he hv
    simp [F,hv,he]
  refine ⟨mean F,fun t x hp hx => (B.good t).height_le_add (A.good t) hF hx fun v => ?_⟩
  unfold F
  split_ifs with hv
  · rw [A.mag_eq_test t hv,B.mag_eq_test t hv]
    exact hc _ _ _ hp
  · rw [A.mag_unmarked t hv,B.mag_unmarked t hv]
    exact he v x
variable {A} {B:TestSystem S e} {f:(d→ K) →ₗ[K] (e→ K)}
lemma Pulls.ht_le (h:A.Pulls B f) :
    ∃ C:ℝ,∀ t:ℝ,0 ≤ t→ ∀ x,f x ≠ 0→ B.ht t (f x) ≤ A.ht t x + C:= by
  obtain ⟨C,hC⟩:= A.ht_map_le B f (fun t _ => 0 ≤ t) (fun v =>
    ((h v).mag_bound).imp fun _ hc t x ht => hc t ht x)
  exact ⟨C,fun t ht x => hC t x ht⟩
section
omit [Finite d] [Finite e]
variable {t}
lemma mem_low {x} {r} (h:A.ht t x ≤ r):x ∈ A.low t r :=
  Submodule.subset_span h
lemma low_le {W:Submodule K (d→ K)} {r} (h:∀ x,x ≠ 0→ A.ht t x ≤ r→ x ∈ W) :
    A.low t r ≤ W:= by
  rw [low,Submodule.span_le]
  intro x hx
  by_cases hx':x = 0
  · rw [hx']
    exact W.zero_mem
  · exact h x hx' hx
lemma low_map_le {W:Submodule K (e→ K)} {r}
    (h:∀ x,f x ≠ 0→ A.ht t x ≤ r→ f x ∈ W) :
    (A.low t r).map f ≤ W:= by
  refine Submodule.map_le_iff_le_comap.mpr (low_le fun x _ hx => ?_)
  change f x ∈ W
  by_cases hfx:f x = 0
  · rw [hfx]
    exact W.zero_mem
  · exact h x hfx hx
lemma low_mono (A:TestSystem S d) (t):Monotone (A.low t) :=
  fun _ _ h => low_le fun _ _ hx => mem_low (hx.trans h)
end
end TestSystem
lemma eventually_add_lt_slope {a b:ℝ} (h:a < b) (C:ℝ) :
    ∀ᶠ t in atTop,a * t + C < b * t:= by
  filter_upwards [eventually_gt_atTop (C / (b - a))] with t ht
  rw [div_lt_iff₀' (sub_pos.mpr h),sub_mul,lt_sub_iff_add_lt'] at ht
  exact ht
namespace TestSystem
variable {A:TestSystem S d} {B:TestSystem S e} {f:(d→ K) →ₗ[K] (e→ K)}
  {U:Submodule K (d→ K)} {V:Submodule K (e→ K)} {s:ℝ}
lemma StableHull.agrees (h:A.StableHull s U) :
    ∃ b > s,∀ a ∈ Set.Ioc s b,∀ᶠ t in atTop,A.low t (a * t) = U:= by
  obtain ⟨δ,hδ,hup⟩:= h.upper
  refine ⟨s + δ,lt_add_of_pos_right _ hδ,fun a ha => ?_⟩
  filter_upwards [hup,h.lower a ha.1,eventually_ge_atTop (0:ℝ)] with t hup hlow ht
  exact le_antisymm ((A.low_mono t (mul_le_mul_of_nonneg_right ha.2 ht)).trans hup) hlow
lemma stableHull_of_agrees {b} (hb:s < b)
    (h:∀ a ∈ Set.Ioc s b,∀ᶠ t in atTop,A.low t (a * t) = U) :
    A.StableHull s U where
  upper:= by
    refine ⟨b - s,sub_pos.mpr hb,?_⟩
    rw [add_sub_cancel]
    exact (h b ⟨hb,le_rfl⟩).mono fun _ he => he.le
  lower a ha:= by
    filter_upwards [h (min a b) ⟨lt_min ha hb,min_le_right ..⟩,
      eventually_ge_atTop (0:ℝ)] with t he ht
    exact he.ge.trans (A.low_mono t (mul_le_mul_of_nonneg_right (min_le_left ..) ht))
lemma StableHull.mono {r} {W:Submodule K (d→ K)}
    (h:A.StableHull s U) (h':A.StableHull r W) (hsr:s ≤ r) :
    U ≤ W:= by
  obtain ⟨δ,hδ,hu⟩:= h'.upper
  obtain ⟨_,hl,hu'⟩:= ((h.lower _ (hsr.trans_lt (lt_add_of_pos_right _ hδ))).and hu).exists
  exact hl.trans hu'
lemma StableHull.unique {W:Submodule K (d→ K)}
    (h:A.StableHull s U) (h':A.StableHull s W) :
    U = W:= le_antisymm (h.mono h' le_rfl) (h'.mono h le_rfl)
variable [Finite d] [Finite e]
lemma Pulls.eventually_map_low (h:A.Pulls B f) {a b:ℝ} (hab:a < b) :
    ∀ᶠ t in atTop,(A.low t (a * t)).map f ≤ B.low t (b * t):= by
  obtain ⟨C,hC⟩:= h.ht_le
  filter_upwards [eventually_add_lt_slope hab C,eventually_ge_atTop (0:ℝ)] with t he ht
  exact low_map_le fun x hx hlt =>
    mem_low ((hC t ht x hx).trans ((by gcongr:A.ht t x + C ≤ a * t + C).trans he.le))
lemma StableHull.natural (h:A.StableHull s U) (h':B.StableHull s V)
    (hf:A.Pulls B f):U.map f ≤ V:= by
  obtain ⟨δ,hδ,hu⟩:= h'.upper
  obtain ⟨a,hsa,ha⟩:= exists_between (lt_add_of_pos_right s hδ)
  obtain ⟨_,hl,hm,hr⟩ :=
    ((h.lower a hsa).and ((hf.eventually_map_low ha).and hu)).exists
  exact (Submodule.map_mono hl).trans (hm.trans hr)
lemma StableHull.retract (h:B.StableHull s V)
    (f:(d→ K) →ₗ[K] (e→ K)) (g:(e→ K) →ₗ[K] (d→ K))
    (hr:g.comp f = LinearMap.id) (hf:A.Pulls B f) (hg:B.Pulls A g) :
    A.StableHull s (V.map g) where
  upper:= by
    obtain ⟨δ,hδ,hu⟩:= h.upper
    obtain ⟨ε,hε,hlt⟩:= exists_between hδ
    have ha:s + ε < s + δ:= by gcongr
    refine ⟨ε,hε,?_⟩
    filter_upwards [hf.eventually_map_low ha,hu] with t hm hu
    have hle:= Submodule.map_mono (f:= g) (hm.trans hu)
    rwa [← Submodule.map_comp,hr,Submodule.map_id] at hle
  lower a ha:= by
    obtain ⟨b,hsb,hba⟩:= exists_between ha
    filter_upwards [h.lower b hsb,hg.eventually_map_low hba] with t hl hm
    exact (Submodule.map_mono hl).trans hm
end TestSystem
lemma Marks.exists_slack (S:Marks K) {a b:ℝ} (h:a < b) :
    ∃ δ:ℝ,0 < δ ∧ a + δ + S.mass * δ < b:= by
  have hc:0 < 1 + S.mass:= add_pos_of_pos_of_nonneg one_pos S.mass_nonneg
  obtain ⟨δ,hδ,hδ'⟩:= exists_between (div_pos (sub_pos.mpr h) hc)
  rw [lt_div_iff₀' hc,add_mul,one_mul,lt_sub_iff_add_lt',← add_assoc] at hδ'
  exact ⟨δ,hδ,hδ'⟩
namespace TestSystem
public def perturb (A:TestSystem S d) (p:∀ v,(A.test v).ι→ ℝ) :
    TestSystem S d where
  test v:= { A.test v with wt:= (A.test v).wt - p v }
  spans v:= A.spans v
variable {A:TestSystem S d} {p:∀ v,(A.test v).ι→ ℝ}
lemma perturb_mag {δ} (hp:∀ v j,p v j ≤ δ)
    {t} (ht:0 ≤ t) (v) (x) :
    (A.test v).mag t x ≤ exp (δ * t) * ((A.perturb p).test v).mag t x:= by
  refine Tests.mag_le (mul_nonneg (exp_pos _).le (Tests.mag_nonneg ..)) fun j => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (((A.perturb p).test v).le_mag t j x) (exp_pos _).le)
  rw [← mul_assoc,← exp_add,← add_mul]
  have hj:(A.test v).wt j ≤ δ + ((A.perturb p).test v).wt j:= by
    change _ ≤ δ + ((A.test v).wt j - p v j)
    linarith [hp v j]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hj ht))
    (norm_nonneg _)
variable [Finite d]
lemma perturb_ht {δ} (hp:∀ v j,p v j ≤ δ)
    {t} (ht:0 ≤ t) {x} (hx:x ≠ 0) :
    A.ht t x ≤ (A.perturb p).ht t x + S.mass * δ * t:= by
  rw [mul_assoc,Marks.mass,Finset.sum_mul]
  exact ht_le_of_marked hx (fun v => perturb_mag hp ht v x)
lemma StableHull.perturbed {s U} (h:A.StableHull s U) :
    ∃ δ:ℝ,0 < δ ∧ ∀ᶠ t in atTop,∀ p:∀ v,(A.test v).ι→ ℝ,
      (∀ v j,p v j ≤ δ)→ (A.perturb p).low t ((s + δ) * t) ≤ U:= by
  obtain ⟨ε,hε,hu⟩:= h.upper
  obtain ⟨δ,hδ,hsl⟩:= S.exists_slack (lt_add_of_pos_right s hε)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hu,eventually_ge_atTop (0:ℝ)] with t hu ht p hp
  refine low_le fun x hx hle => hu (mem_low ((perturb_ht hp ht hx).trans ?_))
  refine le_trans (add_le_add hle le_rfl) ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hsl.le ht
end TestSystem
end OAT.CurvePeriods
end
end
end

-- Arith.Gauge.SinglePlace
section
section
namespace OAT.Arith
open Real
variable {K:Type*} [Field K] [NumberField K]
namespace Gauge
variable {E:Place K→ ℝ} {m:ℝ}
lemma HasMean.single_le (h:HasMean E m) (hE:∀ v,0 ≤ E v) (v:Place K) :
    v.weight * E v ≤ m:= by
  rw [← h.2]
  exact le_hasSum h.1.hasSum v (fun w _ ↦ mul_nonneg w.weight_pos.le (hE w))
lemma HasMean.lower_bound (h:HasMean E m) {x:K}
    (hle:∀ v,v.abv x ≤ exp (E v)) (hx:x ≠ 0) (v:Place K) :
    exp (E v - m / v.weight) ≤ v.abv x:= by
  rw [← le_log_iff_exp_le (v.abv.pos hx),sub_le_comm,le_div_iff₀' v.weight_pos]
  have hs:= h.sub (hasMean_log x)
  rw [sub_zero] at hs
  exact hs.single_le
    (fun w ↦ sub_nonneg.mpr ((log_le_iff_le_exp (w.abv.pos hx)).mpr (hle w))) v
end Gauge
lemma Place.abv_intCast_le (v:Place K) (z:ℤ):v.abv z ≤ ‖z‖:= by
  rw [← Place.norm_algebraMap,map_intCast]
  simpa using norm_zsmul_le z (1:v.Completion)
open Gauge in
lemma Place.one_le_abv_intCast_mul (v:Place K) {z:ℤ} (hz:z ≠ 0) :
    1 ≤ v.abv z * ‖z‖:= by
  have h1:1 ≤ ‖z‖:= by
    rw [Int.norm_eq_abs]
    exact_mod_cast (show 1 ≤ |z| by have:= abs_pos.mpr hz; omega)
  have hp:0 < ‖z‖:= norm_pos_iff.mpr hz
  have hu (w:Place ℚ):w.abv z ≤ exp (arch w (log ‖z‖)):= by
    by_cases hw:Gauge.IsArch w
    · rw [arch_eq hw,exp_log hp]
      exact w.abv_intCast_le z
    · rw [arch_eq_zero hw,exp_zero]
      exact (w.isNonarchimedean hw).apply_intCast_le_one
  have hl:= (hasMean_arch _).lower_bound hu (by exact_mod_cast hz)
    (v.comap (algebraMap ℚ K))
  rw [Place.rat_weight,div_one,exp_sub,exp_log hp,div_le_iff₀ hp,
    Place.abv_comap,map_intCast] at hl
  exact (Real.one_le_exp (Gauge.arch_nonneg _ (log_nonneg h1))).trans hl
end OAT.Arith
end
end

-- CurvePeriods.Geometry.QMarks
section
section
noncomputable section
namespace OAT.CurvePeriods
open Arith
theorem qMarksPrimeFact (p:Nat.Primes):Fact p.val.Prime:= ⟨p.2⟩
local instance (p:Nat.Primes):Fact p.val.Prime:= ⟨p.2⟩
private theorem qFinPlace_exists (p:Nat.Primes) :
    ∃ v:FinPlace ℚ,v.resPrime = p:= by
  obtain ⟨v⟩:Nonempty (PPlace ℚ p.val):= inferInstance
  exact ⟨v.1,Subtype.ext v.property⟩
theorem resPrime_bijective:Function.Bijective (FinPlace.resPrime (K:= ℚ)) :=
  ⟨FinPlace.rat_resPrime_injective,qFinPlace_exists⟩
public def qFinPlace:Nat.Primes ≃ FinPlace ℚ :=
  (Equiv.ofBijective _ resPrime_bijective).symm
@[simp] lemma qFinPlace_resPrime (p:Nat.Primes) :
    (qFinPlace p).resPrime = p:= qFinPlace.symm_apply_apply p
public def qMarks (s:Finset Nat.Primes):Marks ℚ:= ⟨s.map qFinPlace.toEmbedding⟩
theorem qMarks_surjective:Function.Surjective qMarks:= by
  rintro ⟨s⟩
  obtain ⟨t,rfl⟩:= qFinPlace.finsetCongr.surjective s
  exact ⟨t,rfl⟩
namespace qMarks
variable (s:Finset Nat.Primes)
public def finIndex:s ≃ (qMarks s).finite :=
  qFinPlace.subtypeEquiv (by simp [qMarks])
public abbrev arch:qMarks s:= (qMarks s).inf default
public abbrev fin {s:Finset Nat.Primes} (p:s):qMarks s:= (qMarks s).fin (finIndex s p)
lemma fin_val (p:s):(fin p).val = Place.fin (qFinPlace p.val):= rfl
public def equiv:Option s ≃ qMarks s :=
  (Equiv.optionEquivSumPUnit.{0} _).trans ((Equiv.sumComm _ _).trans
    ((Equiv.sumCongr (Equiv.equivPUnit _).symm (finIndex s)).trans (qMarks s).equiv))
lemma equiv_none:equiv s none = arch s:= rfl
lemma equiv_some (p:s):equiv s (some p) = fin p:= rfl
variable {s}
lemma sum {M:Type*} [AddCommMonoid M] (f:qMarks s→ M) :
    ∑ v,f v = f (arch s) + ∑ p,f (fin p):= by
  rw [← (equiv s).sum_comp f,Fintype.sum_option]
  rfl
lemma prod {M:Type*} [CommMonoid M] (f:qMarks s→ M) :
    ∏ v,f v = f (arch s) * ∏ p,f (fin p):= by
  rw [← (equiv s).prod_comp f,Fintype.prod_option]
  rfl
public def elim {motive:qMarks s→ Sort*}
    (a:motive (arch s)) (b:∀ p,motive (fin p)) (v:qMarks s):motive v :=
  Equiv.piCongrLeft motive (equiv s) (Option.rec a b) v
@[simp] lemma elim_arch {motive:qMarks s→ Sort*}
    (a:motive (arch s)) (b:∀ p,motive (fin p)) :
    elim (motive:= motive) a b (arch s) = a :=
  (equiv s).piCongrLeft_apply_apply motive
    (Option.rec (motive:= fun j => motive (equiv s j)) a b) none
@[simp] lemma elim_fin {motive:qMarks s→ Sort*}
    (a:motive (arch s)) (b:∀ p,motive (fin p)) (p) :
    elim (motive:= motive) a b (fin p) = b p :=
  (equiv s).piCongrLeft_apply_apply motive
    (Option.rec (motive:= fun j => motive (equiv s j)) a b) (some p)
noncomputable local instance (priority:= 2000) (v:Place ℚ):Algebra ℚ v.Completion:= Place.instAlgebraCompletion v
lemma completion_exists_equiv (v:Place ℚ) (R:Type*) [NormedField R] [CharZero R]
    [CompleteSpace R] (hd:DenseRange fun q:ℚ => (q:R))
    (h:∀ q:ℚ,‖(q:R)‖ = v.abv q) :
    ∃ e:v.Completion ≃ₐ[ℚ] R,∀ x,‖e x‖ = ‖x‖:= by
  let f:= v.extend (Rat.castHom R) h
  have hrange:= (v.extend_isometry (Rat.castHom R) h).isClosedEmbedding.isClosed_range
  have surj:Function.Surjective f:= fun y =>
    hrange.closure_subset (closure_mono (by
      rintro _ ⟨q,rfl⟩
      exact ⟨_,v.extend_apply _ h q⟩) (hd y))
  exact ⟨AlgEquiv.ofBijective f.toRatAlgHom ⟨f.injective,surj⟩,v.norm_extend _ h⟩
lemma arch_exists_equiv (s:Finset Nat.Primes) :
    ∃ e:(arch s).val.Completion ≃ₐ[ℚ] ℝ,∀ x,‖e x‖ = ‖x‖:= by
  apply completion_exists_equiv _ _ Rat.denseRange_cast
  intro q
  change _ = (default:NumberField.InfinitePlace ℚ) q
  simpa using (default:NumberField.InfinitePlace ℚ).map_ratCast q |>.symm
public def archEquiv (s:Finset Nat.Primes):(arch s).val.Completion ≃ₐ[ℚ] ℝ :=
  (arch_exists_equiv s).choose
@[simp] lemma norm_archEquiv (x):‖archEquiv s x‖ = ‖x‖ :=
  (arch_exists_equiv s).choose_spec x
lemma fin_exists_equiv (p:s) :
    ∃ e:(fin p).val.Completion ≃ₐ[ℚ] ℚ_[p.val.val],∀ x,‖e x‖ = ‖x‖:= by
  apply completion_exists_equiv _ _ (Padic.denseRange_ratCast _)
  intro q
  let w:PPlace ℚ p.val.val:= ⟨qFinPlace p,congrArg Subtype.val (qFinPlace_resPrime _)⟩
  change _ = w.val.abv q
  simpa using (w.abv_ratCast q).symm
public def finEquiv (p:s):(fin p).val.Completion ≃ₐ[ℚ] ℚ_[p.val.val] :=
  (fin_exists_equiv p).choose
@[simp] lemma norm_finEquiv (p:s) (x):‖finEquiv p x‖ = ‖x‖ :=
  (fin_exists_equiv p).choose_spec x
variable (E:IntermediateField ℚ ℝ) (D:∀ p:s,IntermediateField ℚ ℚ_[p.val.val])
public def coeff:LocalCoeff (qMarks s) :=
  elim (E.comap (archEquiv s).toAlgHom) (fun p => (D p).comap (finEquiv p).toAlgHom)
lemma coeff_arch:coeff E D (arch s) = E.comap (archEquiv s).toAlgHom:= by
  rw [coeff,elim_arch]
lemma coeff_fin (p:s):coeff E D (fin p) = (D p).comap (finEquiv p).toAlgHom:= by
  rw [coeff,elim_fin]
lemma coeff_surjective (C:LocalCoeff (qMarks s)):∃ E D,coeff E D = C:= by
  exact ⟨(C _).map (archEquiv s).toAlgHom,fun p => (C _).map (finEquiv p).toAlgHom,
    funext (elim (by rw [coeff_arch,IntermediateField.comap_map])
      (fun _ => by rw [coeff_fin,IntermediateField.comap_map]))⟩
end qMarks
public def IntegerEquivalence:Prop :=
  ∀ (s:Finset Nat.Primes) (E:IntermediateField ℚ ℝ)
    (D:∀ p:s,IntermediateField ℚ ℚ_[p.val.val]),
    IntegerProduct s E D ↔ JointSubspace (qMarks s) (qMarks.coeff E D)
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Projective.Integer
section
noncomputable section
namespace OAT.CurvePeriods
open Arith Real qMarks
open scoped Classical
variable {d:Type} [Fintype d]
public def IntegerConclusion (m:(d→ ℤ)→ ℝ):Prop :=
  ∀ ε:ℝ,0 < ε →
  ∃ U:Finset (Submodule ℚ (d→ ℚ)),(∀ W ∈ U,W ≠ ⊤) ∧
    ∀ x:d→ ℤ,x ≠ 0→ m x ≤ ‖x‖ ^ (-ε) →
      ∃ W ∈ U,(fun i => (x i:ℚ)) ∈ W
variable {S:Marks ℚ} {m:S→ (d→ ℚ)→ d→ ℝ}
lemma normalizedProduct_eq (x:d→ ℚ) :
    normalizedProduct m x =
    (∏ v,∏ i,m v x i) / (∏ v:S,supNormAt v.val x) ^ Fintype.card d:= by
  simp [normalizedProduct,Finset.prod_div_distrib,Finset.prod_pow]
public def raw (m:S→ (d→ ℚ)→ d→ ℝ) (x:d→ ℤ):ℝ :=
  ∏ v,∏ i,m v (fun j => (x j:ℚ)) i
lemma IntegerConclusion.of_projective (hd:2 ≤ Fintype.card d) (h:ProductConclusion S m) :
    IntegerConclusion (raw m):= by
  intro ε hε
  obtain ⟨U,hU,cov⟩:= h (ε/2) (by positivity)
  have hf:= (isCompact_closedBall (0:d→ ℤ) 1).finite_of_discrete
  let line (x:d→ ℤ):= Submodule.span ℚ {fun i => (x i:ℚ)}
  refine ⟨U ∪ hf.toFinset.image line,?_,?_⟩
  · intro W hW
    obtain hW|hW:= Finset.mem_union.mp hW
    · exact hU W hW
    obtain ⟨x,_,rfl⟩:= Finset.mem_image.mp hW
    intro he
    have hh:= finrank_span_le_card (R:= ℚ) {fun i => (x i:ℚ)}
    rw [show Submodule.span ℚ _ = ⊤ from he] at hh
    simp at hh
    omega
  intro x hx hi
  rcases le_or_gt ‖x‖ 1 with hsmall|hlarge
  · refine ⟨line x,Finset.mem_union_right _ (Finset.mem_image_of_mem _ ?_),
      Submodule.subset_span rfl⟩
    simpa using hsmall
  have ha:= exp_projHt_le_prod S hx
  have hb:= ha.trans (prod_supNormAt_le_norm S x)
  refine (cov _ (castVec_ne_zero hx) ?_).imp
    (fun W hh => ⟨Finset.mem_union_left _ hh.1,hh.2⟩)
  rw [normalizedProduct_eq,div_lt_iff₀ (pow_pos ((exp_pos _).trans_le ha) _)]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le ha _) (exp_pos _).le)
  have hh:‖x‖ ^ (-ε) < ‖x‖ ^ (-(ε/2)) :=
    rpow_lt_rpow_of_exponent_lt hlarge (by linarith)
  refine ((hi.trans_lt hh).trans_le
    (rpow_le_rpow_of_nonpos (exp_pos _) hb (by linarith))).trans_eq ?_
  rw [← exp_nat_mul,← exp_add,← exp_mul]
  congr 1
  ring
lemma ProductConclusion.of_integer
    (hscale:∀ v (a:ℚ) x i,m v (a • x) i = v.val.abv a * m v x i)
    (h:IntegerConclusion (raw m)):ProductConclusion S m:= by
  intro ε hε
  obtain ⟨U,hU,cov⟩:= h ε hε
  refine ⟨U,hU,?_⟩
  intro x hx hi
  obtain ⟨a,y,rfl,hg⟩:= exists_primitive_repr hx
  have ha:a ≠ 0:= by rintro rfl; simp at hx
  have hy:y ≠ 0:= by
    rintro rfl
    exact hx (by simp [← Pi.zero_def])
  refine (cov y hy ?_).imp (fun W hh => ⟨hh.1,W.smul_mem _ hh.2⟩)
  have hnorm:0 < ‖y‖:= norm_pos_iff.mpr hy
  have he (z:d→ ℚ):normalizedProduct m (a • z) = normalizedProduct m z:= by
    unfold normalizedProduct
    exact Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun _ _ => by
      rw [hscale,supNormAt_smul,mul_div_mul_left _ _ (v.val.abv.pos ha).ne']
  rw [he,normalizedProduct_eq,S.prod (fun v => supNormAt v.val _),
    projHt_smul ha,projHt_gcd hg] at hi
  simp only [Fintype.prod_unique,supNormAt_finite_gcd _ hg,Finset.prod_const_one,
    supNormAt_inf_intCast,mul_one] at hi
  rw [div_lt_iff₀ (pow_pos hnorm _)] at hi
  apply hi.le.trans
  rw [rpow_def_of_pos hnorm,← exp_log hnorm,← exp_nat_mul,← exp_add]
  exact le_of_eq (by simp; ring_nf)
section Rows
variable {F G:Type} [NormedField F] [NormedField G]
public def QR (E:Set F) (val:(d→ ℚ)→ d→ ℝ):Prop :=
  ∃ M:Matrix d d F,LinearIndependent F M.row ∧ (∀ i j,M i j ∈ E) ∧
    val = (fun x i => ‖M.mulVec (fun j => (x j:F)) i‖)
variable {E:Set F} {D:Set G} {val:(d→ ℚ)→ d→ ℝ}
lemma QR.map (f:F →+* G) (hf:∀ x,‖f x‖ = ‖x‖) (hD:Set.MapsTo f E D)
    (h:QR E val):QR D val:= by
  obtain ⟨M,hli,hm,rfl⟩:= h
  refine ⟨M.map f,?_,fun i j => hD (hm i j),?_⟩
  · rw [Matrix.linearIndependent_rows_iff_isUnit] at hli ⊢
    exact hli.map f.mapMatrix
  · funext x i
    rw [← hf,f.map_mulVec]
    simp [Function.comp_def]
lemma QR.iff_equiv (e:F ≃+* G) (hf:∀ x,‖e x‖ = ‖x‖) (hD:∀ x,x ∈ E ↔ e x ∈ D) :
    QR E val ↔ QR D val :=
  ⟨QR.map e.toRingHom hf (fun x => (hD x).mp),
   QR.map e.symm.toRingHom (by
      intro y
      change ‖e.symm y‖ = _
      rw [← hf,RingEquiv.apply_symm_apply])
     (fun y hy => (hD (e.symm y)).mpr (by simpa))⟩
lemma QR.scale [CharZero F] (h:QR E val) (a:ℚ) (x:d→ ℚ) (i:d) :
    val (a • x) i = ‖(a:F)‖ * val x i:= by
  obtain ⟨M,_,_,rfl⟩:= h
  dsimp only
  rw [show (fun j => ((a • x) j:F)) = (a:F) • (fun j => (x j:F)) by ext; simp,
    Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,norm_mul]
end Rows
noncomputable local instance (priority:= 2000) (v:Place ℚ):Algebra ℚ v.Completion:= Place.instAlgebraCompletion v
lemma joint_iff (C:LocalCoeff S) :
    JointSubspace S C ↔ ∀ (d:Type) [Fintype d],2 ≤ Fintype.card d →
      ∀ m:S→ (d→ ℚ)→ d→ ℝ,
        (∀ v,QR (C v:Set v.val.Completion) (m v))→ IntegerConclusion (raw m):= by
  constructor
  · intro h d _ hd m hm
    choose M hli hM he using hm
    apply IntegerConclusion.of_projective hd
    rw [funext he]
    exact h d hd M hli hM
  · intro h d _ hd M hli hM
    let m v (x:d→ ℚ) i:= ‖(M v).mulVec (fun j => (x j:v.val.Completion)) i‖
    have hm v:QR (C v:Set v.val.Completion) (m v):= ⟨M v,hli v,hM v,rfl⟩
    change ProductConclusion S m
    refine ProductConclusion.of_integer ?_ (h d hd m hm)
    intro v a x i
    rw [(hm v).scale]
    exact congrArg (· * _) (v.val.norm_algebraMap a)
variable {s:Finset Nat.Primes}
local instance (p:Nat.Primes):Fact p.val.Prime:= ⟨p.2⟩
section
variable {F:Type} [NormedField F] [CharZero F] {P:s→ Type}
  [∀ p,NormedField (P p)] [∀ p,CharZero (P p)]
omit [CharZero F] [∀ p,CharZero (P p)] in
lemma raw_eq (a:Matrix d d F) (b:∀ p,Matrix d d (P p))
    (m:qMarks s→ (d→ ℚ)→ d→ ℝ)
    (ha:m (arch s) = fun x i => ‖a.mulVec (fun j => (x j:F)) i‖)
    (hb:∀ p,m (fin p) = fun x i => ‖(b p).mulVec (fun j => (x j:P p)) i‖) :
    raw m = fun x =>
      (∏ i,‖a.mulVec (fun j => x j) i‖) *
      (∏ p,∏ i,‖(b p).mulVec (fun j => x j) i‖):= by
  funext x
  rw [raw,qMarks.prod]
  simp [ha,hb]
lemma integer_iff (E:IntermediateField ℚ F) (D:∀ p,IntermediateField ℚ (P p)) :
    IntegerProduct s E D ↔ ∀ (d:Type) [Fintype d],2 ≤ Fintype.card d →
      ∀ m:qMarks s→ (d→ ℚ)→ d→ ℝ,
        QR (E:Set F) (m (arch s))→ (∀ p,QR (D p:Set (P p)) (m (fin p))) →
        IntegerConclusion (raw m):= by
  constructor
  · rintro h d _ hd m ⟨a,hli,ha,ea⟩ hp
    choose b hli' hb eb using hp
    rw [raw_eq a b m ea eb]
    exact h d hd a b hli hli' ha hb
  · intro h d _ hd a b hli hli' ha hb
    let m:qMarks s→ (d→ ℚ)→ d→ ℝ :=
      qMarks.elim (fun x i => ‖a.mulVec (fun j => (x j:F)) i‖)
        (fun p x i => ‖(b p).mulVec (fun j => (x j:P p)) i‖)
    have hm:= h d hd m ⟨a,hli,ha,by simp [m]⟩
      (fun p => ⟨b p,hli' p,hb p,by simp [m]⟩)
    rw [raw_eq a b m (by simp [m]) (fun _ => by simp [m])] at hm
    exact hm
end
lemma coeff_qr (E:IntermediateField ℚ ℝ) (D:∀ p:s,IntermediateField ℚ ℚ_[p.val.val])
    (m:qMarks s→ (d→ ℚ)→ d→ ℝ) :
    (∀ v,QR (coeff E D v:Set v.val.Completion) (m v)) ↔
      QR (E:Set ℝ) (m (arch s)) ∧ (∀ p,QR (D p:Set ℚ_[p.val.val]) (m (fin p))):= by
  have a:QR (coeff E D (arch s):Set _) (m (arch s)) ↔ QR (E:Set ℝ) (m (arch s)) :=
    QR.iff_equiv (archEquiv s).toRingEquiv (fun _ => norm_archEquiv _)
      (by rw [coeff_arch]; exact fun _ => Iff.rfl)
  have b p:QR (coeff E D (fin p):Set _) (m (fin p)) ↔ QR (D p:Set _) (m (fin p)) :=
    QR.iff_equiv (finEquiv p).toRingEquiv (fun _ => norm_finEquiv _ _)
      (by rw [coeff_fin]; exact fun _ => Iff.rfl)
  exact ⟨fun h => ⟨a.mp (h _),fun p => (b p).mp (h _)⟩,
    fun h => qMarks.elim (a.mpr h.1) (fun p => (b p).mpr (h.2 p))⟩
theorem IntegerEquivalence.assemblyStep:IntegerEquivalence:= by
  intro s E D
  rw [integer_iff,joint_iff]
  simp only [coeff_qr,and_imp]
lemma integer_of_projective (E:IntermediateField ℚ ℂ)
    (h:ProjectiveAt (qMarks s) E) :
    IntegerProduct s E (P:= fun p => PadicAlgCl p.val.val)
      (fun _ => algebraicClosure ℚ _):= by
  rw [integer_iff]
  intro d _ hd m ha hb
  apply IntegerConclusion.of_projective hd
  have hm:∀ v:qMarks s,
      QR (coeffFieldAt E v.val.base:Set (closureAt v.val.base)) (m v):= by
    refine qMarks.elim ha ?_
    intro p
    rw [fin_val,Place.base_fin,qFinPlace_resPrime]
    exact hb p
  choose M hli hM he using hm
  rw [funext he]
  exact h d hd (fun _ => Rat.castHom _) (by
    intro v x
    have hpos:0 < Nat.card {σ:ℚ →+* closureAt v.val.base //
        Emb.place ⟨_,σ⟩ = v.val}:= by rw [Emb.card_place_fiber]; exact v.val.deg_pos
    obtain ⟨⟨σ,hσ⟩⟩:= (Nat.card_pos_iff.mp hpos).1
    rw [Subsingleton.elim (Rat.castHom _) σ]
    let w:Emb ℚ:= ⟨_,σ⟩
    exact (w.norm_hom x).trans (by rw [← w.place_abv,show w.place = _ from hσ])) M hli hM
theorem IntegerProduct.transfer
    {A B:Type} [NormedField A] [CharZero A] [NormedField B] [CharZero B]
    {E:IntermediateField ℚ A} {F:IntermediateField ℚ B}
    {P Q:s→ Type}
    [∀ p,NormedField (P p)] [∀ p,CharZero (P p)] [∀ p,NormedField (Q p)] [∀ p,CharZero (Q p)]
    {D:∀ p,IntermediateField ℚ (P p)} {C:∀ p,IntermediateField ℚ (Q p)}
    (h:IntegerProduct s F C)
    (a:A →+* B) (ha:∀ x,‖a x‖ = ‖x‖) (hE:∀ x ∈ E,a x ∈ F)
    (b:∀ p,P p →+* Q p) (hb:∀ p x,‖b p x‖ = ‖x‖) (hD:∀ p x,x ∈ D p→ b p x ∈ C p) :
    IntegerProduct s E D:= by
  rw [integer_iff] at h ⊢
  exact fun d _ hd m h₁ h₂ => h d hd m
    (h₁.map a ha (fun _ => hE _)) (fun p => (h₂ p).map (b p) (hb p) (fun _ => hD p _))
theorem IntegerTheorem.assemblyStep (h:ProjectiveTheorem):IntegerTheorem :=
  fun _ => integer_of_projective _ (h ℚ _)
theorem RPInteger.assemblyStep (h:IntegerTheorem):RPInteger :=
  fun s => IntegerProduct.transfer (h s)
    (algebraMap ℝ ℂ) (norm_algebraMap' _) (fun _ hx => hx)
    (fun _ => algebraMap _ _) (fun _ => norm_algebraMap' _)
    (fun p _ hx => mem_algebraicClosure_iff.mpr ((mem_algebraicClosure_iff.mp hx).algHom
      (algebraMap ℚ_[p.val.val] (PadicAlgCl p.val.val)).toRatAlgHom))
theorem IQReal.assemblyStep (h:RPInteger):IQReal :=
  IntegerProduct.transfer (h ∅) (RingHom.id _) (fun _ => rfl) (fun _ hx => hx)
    (fun p => False.elim ((Finset.notMem_empty _) p.property))
    (fun p => False.elim ((Finset.notMem_empty _) p.property))
    (fun p => False.elim ((Finset.notMem_empty _) p.property))
theorem IQComplex.assemblyStep (h:IntegerTheorem):IQComplex :=
  IntegerProduct.transfer (h ∅) (RingHom.id _) (fun _ => rfl) (fun _ hx => hx)
    (fun p => False.elim ((Finset.notMem_empty _) p.property))
    (fun p => False.elim ((Finset.notMem_empty _) p.property))
    (fun p => False.elim ((Finset.notMem_empty _) p.property))
end OAT.CurvePeriods
end
end

-- CurvePeriods.Armory.Assembly
section
section
noncomputable section
namespace OAT.CurvePeriods
open Matrix NumberField
open scoped Kronecker
variable {K:Type} [Field K]
variable {n m d:Type} [Fintype n] [Fintype m] [Fintype d]
  [DecidableEq n] [DecidableEq m] [DecidableEq d]
variable {a:n→ ℕ} {b:m→ ℕ} {e:d→ ℕ}
namespace ArmRepeat
public def refl (A:Arm K n):ArmRepeat A A where
  lift M:= M
  entry i j:= Or.inr ⟨i,j,fun _ => rfl⟩
  lift_one:= rfl
  lift_mul _ _:= rfl
  lift_injective:= id
  lift_tri:= id
  lift_cmp _ _:= rfl
  lift_orient _ _ _ _ _:= rfl
public def trans {A:Arm K n} {B:Arm K m} {C:Arm K d}
    (r:ArmRepeat A B) (s:ArmRepeat B C):ArmRepeat A C where
  lift M:= s.lift (r.lift M)
  entry i j:= by
    rcases s.entry i j with hs|⟨k,l,hs⟩
    · left
      exact fun _ => hs _
    rcases r.entry k l with hr|⟨k',l',hr⟩
    · left
      intro R _ M
      rw [hs,hr,← hs (1:Matrix m m R),s.lift_one]
    · exact Or.inr ⟨k',l',fun M => (hs _).trans (hr M)⟩
  lift_one:= by simp
  lift_mul _ _:= by rw [r.lift_mul,s.lift_mul]
  lift_injective h:= r.lift_injective (s.lift_injective h)
  lift_tri h:= s.lift_tri (r.lift_tri h)
  lift_cmp _ _:= by rw [r.lift_cmp,s.lift_cmp]
  lift_orient _ _ _ _ _:= by rw [r.lift_orient,s.lift_orient]
end ArmRepeat
namespace Arm
public def orbits (L:Set (Matrix n n ℤ)) (U:Set (n→ ℤ)):Set (n→ ℤ) :=
  {x | ∃ l:List (Matrix n n ℤ),(∀ g ∈ l,g ∈ L) ∧ ∃ u ∈ U,l.prod *ᵥ u = x}
lemma zero_mem_orbits (L:Set (Matrix n n ℤ)) (U:Set (n→ ℤ)) :
    0 ∈ orbits L (insert 0 U) :=
  ⟨[],by simp,0,Set.mem_insert _ _,mulVec_zero _⟩
lemma span_orbits (A:Arm K n) (v:InfinitePlace K) :
    Submodule.span ℤ (orbits (A.loop v) (insert 0 A.units)) = ⊤:= by
  apply top_unique
  rw [← A.span v]
  apply Submodule.span_mono
  rintro _ ⟨l,hl,u,hu,rfl⟩
  exact ⟨l,hl,u,Set.mem_insert_of_mem _ hu,rfl⟩
lemma fixed' (A:Arm K n) {x} (hx:x ∈ insert 0 A.units) (v:InfinitePlace K) :
    A.cmp.mat v *ᵥ (fun i => (x i:ℂ)) = fun i => (x i:ℂ):= by
  rcases hx with rfl|hx
  · simp only [Pi.zero_apply,Int.cast_zero]; exact mulVec_zero _
  exact A.fixed hx v
lemma orient_fixed' (A:Arm K n) {x} (hx:x ∈ insert 0 A.units)
    (v:InfinitePlace K) (σ:qbar →+* ℂ) (t:ℕ) [NeZero t] :
    A.orient v σ t *ᵥ (fun i => (x i:ZMod t)) = fun i => (x i:ZMod t):= by
  rcases hx with rfl|hx
  · simp only [Pi.zero_apply,Int.cast_zero]; exact mulVec_zero _
  exact A.orient_fixed hx v σ t
public def Selector
    (f:∀ {R:Type} [CommRing R],Matrix n n R→ Matrix d d R):Prop :=
  ∀ (i j:d),
    (∀ {R:Type} [CommRing R] (M:Matrix n n R),f M i j = (1:Matrix d d R) i j) ∨
    (∃ k l,∀ {R:Type} [CommRing R] (M:Matrix n n R),f M i j = M k l)
public structure Join (a:n→ ℕ) (b:m→ ℕ) (e:d→ ℕ) where
  mat {R:Type} [CommRing R]:Matrix n n R→ Matrix m m R→ Matrix d d R
  vec {R:Type} [CommRing R]:(n→ R)→ (m→ R)→ (d→ R)
  one {R:Type} [CommRing R]:mat (1:Matrix n n R) 1 = 1
  mul {R:Type} [CommRing R] (M M':Matrix n n R) (N N':Matrix m m R) :
    mat (M * M') (N * N') = mat M N * mat M' N'
  mulVec {R:Type} [CommRing R] (M:Matrix n n R) (N:Matrix m m R) (x y) :
    mat M N *ᵥ vec x y = vec (M *ᵥ x) (N *ᵥ y)
  cast_vec {R:Type} [CommRing R] (x y) :
    (fun i => ((vec x y i:ℤ):R)) = vec (fun i => (x i:R)) (fun i => (y i:R))
  tri {R:Type} [CommRing R] {M:Matrix n n R} {N:Matrix m m R} :
    M.BlockTriangular a→ N.BlockTriangular b→ (mat M N).BlockTriangular e
  unitri {R:Type} [CommRing R] {M:Matrix n n R} {N:Matrix m m R} :
    M.BlockUnitriangular a→ N.BlockUnitriangular b→ (mat M N).BlockUnitriangular e
  left:Selector fun M => mat M 1
  right:Selector fun N => mat 1 N
  injL {R:Type} [CommRing R]:Function.Injective fun M:Matrix n n R => mat M 1
  injR {R:Type} [CommRing R]:Function.Injective fun N:Matrix m m R => mat 1 N
  span {X:Set (n→ ℤ)} {Y:Set (m→ ℤ)}:0 ∈ X→ 0 ∈ Y →
    Submodule.span ℤ X = ⊤→ Submodule.span ℤ Y = ⊤ →
    Submodule.span ℤ (Set.image2 vec X Y) = ⊤
namespace Join
variable (J:Join a b e) {R:Type} [CommRing R]
variable {M:Matrix n n R} {N:Matrix m m R}
public def repeatL:Repeat a e where
  lift M:= J.mat M 1
  entry:= J.left
  lift_one:= J.one
  lift_mul _ _:= by rw [← J.mul,one_mul]
  lift_injective h:= J.injL h
  lift_tri h:= J.unitri h blockUnitriangular_one
public def repeatR:Repeat b e where
  lift N:= J.mat 1 N
  entry:= J.right
  lift_one:= J.one
  lift_mul _ _:= by rw [← J.mul,one_mul]
  lift_injective h:= J.injR h
  lift_tri h:= J.unitri blockUnitriangular_one h
lemma split (M:Matrix n n R) (N:Matrix m m R) :
    J.repeatL.lift M * J.repeatR.lift N = J.mat M N:= by
  change J.mat _ _ * J.mat _ _ = _
  rw [← J.mul,mul_one,one_mul]
lemma unit (hM:IsUnit M) (hN:IsUnit N):IsUnit (J.mat M N):= by
  rw [← J.split]
  exact (J.repeatL.isUnit_lift hM).mul (J.repeatR.isUnit_lift hN)
lemma inv (hM:IsUnit M) (hN:IsUnit N) :
    (J.mat M N)⁻¹ = J.mat M⁻¹ N⁻¹:= by
  let:= hM.invertible
  let:= hN.invertible
  apply inv_eq_right_inv
  rw [← J.mul,mul_inv_of_invertible,mul_inv_of_invertible,J.one]
variable {J}
lemma repeat_orbits
    {L:Set (Matrix n n ℤ)} {R:Set (Matrix m m ℤ)}
    {X:Set (n→ ℤ)} {Y:Set (m→ ℤ)} :
    Set.image2 J.vec (orbits L X) (orbits R Y) ⊆
      orbits (J.repeatL.lift '' L ∪ J.repeatR.lift '' R) (Set.image2 J.vec X Y):= by
  rintro _ ⟨_,⟨l,hl,x,hx,rfl⟩,_,⟨r,hr,y,hy,rfl⟩,rfl⟩
  refine ⟨l.map J.repeatL.liftHom ++ r.map J.repeatR.liftHom,
    ?_,J.vec x y,⟨x,hx,y,hy,rfl⟩,?_⟩
  · simp only [List.mem_append,List.mem_map]
    rintro _ (⟨g,hg,rfl⟩|⟨g,hg,rfl⟩)
    · exact Or.inl ⟨_,hl g hg,rfl⟩
    · exact Or.inr ⟨_,hr g hg,rfl⟩
  rw [List.prod_append,← map_list_prod,← map_list_prod]
  change (J.repeatL.lift _ * J.repeatR.lift _) *ᵥ _ = _
  rw [J.split,J.mulVec]
variable (A:Arm K n) (B:Arm K m) (J:Join A.grade B.grade e)
public def build:Arm K d where
  cmp:= .ofUnit (fun v => J.mat (A.cmp.mat v) (B.cmp.mat v))
    fun v => J.unit (A.cmp.unit v) (B.cmp.unit v)
  grade:= e
  tri v:= J.tri (A.tri v) (B.tri v)
  loop v:= J.repeatL.lift '' A.loop v ∪ J.repeatR.lift '' B.loop v
  loop_tri:= by
    rintro v _ (⟨g,hg,rfl⟩|⟨g,hg,rfl⟩)
    · exact J.repeatL.lift_tri (A.loop_tri hg)
    · exact J.repeatR.lift_tri (B.loop_tri hg)
  loop_inv:= by
    rintro v _ (⟨g,hg,rfl⟩|⟨g,hg,rfl⟩)
    · exact Or.inl ⟨_,A.loop_inv hg,J.repeatL.lift_inv (A.loop_tri hg).isUnit⟩
    · exact Or.inr ⟨_,B.loop_inv hg,J.repeatR.lift_inv (B.loop_tri hg).isUnit⟩
  orient v σ t _:= J.mat (A.orient v σ t) (B.orient v σ t)
  orient_unit _ _ _ _:= J.unit (A.orient_unit ..) (B.orient_unit ..)
  orient_high _ _ _:= by rw [A.orient_high,B.orient_high,J.one]
  units:= Set.image2 J.vec (insert 0 A.units) (insert 0 B.units)
  fixed:= by
    rintro _ ⟨x,hx,y,hy,rfl⟩ v
    rw [Comparison.mat_ofUnit,J.cast_vec,J.mulVec,A.fixed' hx,B.fixed' hy]
  orient_fixed:= by
    rintro _ ⟨x,hx,y,hy,rfl⟩ v σ t _
    rw [J.cast_vec,J.mulVec,A.orient_fixed' hx,B.orient_fixed' hy]
  span v:= by
    apply top_unique
    rw [← J.span (zero_mem_orbits ..) (zero_mem_orbits ..)
      (A.span_orbits v) (B.span_orbits v)]
    exact Submodule.span_mono repeat_orbits
lemma build_cmp (v) :
    (J.build A B).cmp.mat v = J.mat (A.cmp.mat v) (B.cmp.mat v):= rfl
lemma build_orient (v σ t) [NeZero t] :
    (J.build A B).orient v σ t = J.mat (A.orient v σ t) (B.orient v σ t):= rfl
public def armL:ArmRepeat A (J.build A B) where
  toRepeat:= J.repeatL
  lift_cmp v M:= by
    let:= (B.cmp.unit v).invertible
    rw [J.build_cmp,J.inv (A.cmp.unit v) (B.cmp.unit v)]
    change J.mat _ 1 = _ * J.mat _ 1 * _
    rw [← J.mul,← J.mul,mul_one,mul_inv_of_invertible]
  lift_orient v σ t _ M:= by
    let:= (B.orient_unit v σ t).invertible
    rw [J.build_orient,J.inv (A.orient_unit ..) (B.orient_unit ..)]
    change J.mat _ 1 = _ * J.mat _ 1 * _
    rw [← J.mul,← J.mul,mul_one,inv_mul_of_invertible]
public def armR:ArmRepeat B (J.build A B) where
  toRepeat:= J.repeatR
  lift_cmp v M:= by
    let:= (A.cmp.unit v).invertible
    rw [J.build_cmp,J.inv (A.cmp.unit v) (B.cmp.unit v)]
    change J.mat 1 _ = _ * J.mat 1 _ * _
    rw [← J.mul,← J.mul,mul_one,mul_inv_of_invertible]
  lift_orient v σ t _ M:= by
    let:= (A.orient_unit v σ t).invertible
    rw [J.build_orient,J.inv (A.orient_unit ..) (B.orient_unit ..)]
    change J.mat 1 _ = _ * J.mat 1 _ * _
    rw [← J.mul,← J.mul,mul_one,inv_mul_of_invertible]
variable {A B}
lemma lifted [NumberField K] {P:ArmClass} {i:Arith.RootI K}
    (hA:A.Lifted P i) (hB:B.Lifted P i) :
    (J.build A B).Lifted P i:= by
  rintro v _ (⟨g,hg,rfl⟩|⟨g,hg,rfl⟩)
  · obtain ⟨d,fd,dd,C,hC,r,x,hx,rfl⟩:= hA hg
    exact ⟨d,fd,dd,C,hC,r.trans (J.armL A B),x,hx,rfl⟩
  · obtain ⟨d,fd,dd,C,hC,r,x,hx,rfl⟩:= hB hg
    exact ⟨d,fd,dd,C,hC,r.trans (J.armR A B),x,hx,rfl⟩
end Join
open Groups
variable (a b) in
public def sum:Join a b (Sum.elim a b) where
  mat M N:= fromBlocks M 0 0 N
  vec:= Sum.elim
  one:= fromBlocks_one
  mul _ _ _ _:= by simp [fromBlocks_multiply]
  mulVec:= fromBlocks_mulVec_sumElim_diag
  cast_vec _ _:= by ext (_|_) <;> rfl
  tri h k:= by
    rintro (i|i) (j|j) hij
    · exact h hij
    · rfl
    · rfl
    · exact k hij
  unitri:= BlockUnitriangular.fromBlocks
  left:= by
    rintro (i|i) (j|j)
    · exact Or.inr ⟨i,j,fun _ => rfl⟩
    all_goals left; intros; simp [one_apply]
  right:= by
    rintro (i|i) (j|j)
    · left; intros; simp [one_apply]
    · left; intros; simp
    · left; intros; simp
    · exact Or.inr ⟨i,j,fun _ => rfl⟩
  injL h:= (fromBlocks_inj.mp h).1
  injR h:= (fromBlocks_inj.mp h).2.2.2
  span {X Y} hX hY sx sy:= by
    apply top_unique
    let T:= (vecSumEquiv n m ℤ).toLinearMap
    have h:T '' (X ×ˢ Y) ⊆ Set.image2 Sum.elim X Y:= by
      rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      exact ⟨x,hx,y,hy,rfl⟩
    apply le_trans _ (Submodule.span_mono h)
    rw [← Submodule.map_span,Submodule.span_prod_eq _ hX hY,sx,sy]
    simp [T]
lemma strict_add {x y:ℕ × ℕ} (h:x < y):x.1 + x.2 < y.1 + y.2:= by
  have h₁:= h.le.1
  have h₂:= h.le.2
  have:¬(y.1 ≤ x.1 ∧ y.2 ≤ x.2):= h.not_ge
  omega
variable (a b) in
public def prod [Nonempty n] [Nonempty m] :
    Join a b (fun i:n × m => a i.1 + b i.2) where
  mat M N:= M ⊗ₖ N
  vec x y:= vecTensor x y
  one:= one_kronecker_one
  mul:= mul_kronecker_mul
  mulVec:= kronecker_mulVec_vecTensor
  cast_vec _ _:= funext fun _ => Int.cast_mul ..
  tri h k:= by
    intro i j hij
    by_contra hn
    have h₁:a i.1 ≤ a j.1:= le_of_not_gt fun g => left_ne_zero_of_mul hn (h g)
    have h₂:b i.2 ≤ b j.2:= le_of_not_gt fun g => right_ne_zero_of_mul hn (k g)
    exact hij.not_ge (add_le_add h₁ h₂)
  unitri h k:= (h.kronecker k).mono (fun _ _ hij => strict_add hij)
  left:= by
    intro i j
    by_cases h:i.2 = j.2
    · right
      exact ⟨i.1,j.1,by intros; simp [kroneckerMap_apply,one_apply,if_pos h]⟩
    left
    intros
    have:i ≠ j:= fun g => h (congrArg _ g)
    simp [kroneckerMap_apply,one_apply,h,this]
  right:= by
    intro i j
    by_cases h:i.1 = j.1
    · right
      exact ⟨i.2,j.2,by intros; simp [kroneckerMap_apply,one_apply,if_pos h]⟩
    left
    intros
    have:i ≠ j:= fun g => h (congrArg _ g)
    simp [kroneckerMap_apply,one_apply,h,this]
  injL h:= by
    obtain ⟨k⟩:= ‹Nonempty m›
    ext i j
    simpa [kroneckerMap_apply] using congrArg (fun M => M (i,k) (j,k)) h
  injR h:= by
    obtain ⟨k⟩:= ‹Nonempty n›
    ext i j
    simpa [kroneckerMap_apply] using congrArg (fun M => M (k,i) (k,j)) h
  span _ _ sx sy:= by
    rw [← Submodule.map₂_span_span,sx,sy]
    apply top_unique
    intro v hv; clear hv
    induction v using vecTensor_induction with
    | tmul _ _ => exact Submodule.apply_mem_map₂ _ trivial trivial
    | add _ _ hu hv => exact Submodule.add_mem _ hu hv
variable (K n) in
public def trivialArm:Arm K n where
  cmp:= 1
  grade:= 0
  tri _:= by intro i j h; exact (lt_irrefl _ h).elim
  loop _:= ∅
  loop_tri h:= h.elim
  loop_inv h:= h.elim
  orient _ _ _ _:= 1
  orient_unit _ _ _ _:= isUnit_one
  orient_high _ _ _:= rfl
  units:= Set.univ
  fixed _ _:= by simp
  orient_fixed _ _ _ _ _:= one_mulVec _
  span _:= by
    apply top_unique
    intro x _
    exact Submodule.subset_span ⟨[],by simp,x,trivial,by simp⟩
end Arm
namespace ArmClass
open Arith
variable [NumberField K] (P:ArmClass) (i:RootI K)
variable {n m:Type} [Fintype n] [Fintype m]
public def Assembled (cmp:Comparison K n):Prop :=
  ∃ (d:Type) (_:Fintype d) (_:DecidableEq d) (A:Arm K d),
    A.Lifted P i ∧ Nonempty (Projection A.cmp cmp)
variable {P i} {x:Comparison K n} {y:Comparison K m}
lemma Assembled.of_lifted [DecidableEq n] {A:Arm K n} (h:A.Lifted P i) :
    P.Assembled i A.cmp :=
  ⟨n,_,_,A,h,⟨.refl _⟩⟩
lemma Assembled.one:P.Assembled i (1:Comparison K n):= by
  classical
  exact .of_lifted (A:= Arm.trivialArm K n) (fun _ _ h => False.elim h)
lemma Assembled.quot (hx:P.Assembled i x) (p:Projection x y):P.Assembled i y:= by
  obtain ⟨d,fd,dd,A,hA,⟨q⟩⟩:= hx
  exact ⟨d,fd,dd,A,hA,⟨q.trans p⟩⟩
lemma Assembled.sum (hx:P.Assembled i x) (hy:P.Assembled i y) :
    P.Assembled i (x.sum y):= by
  obtain ⟨d,fd,dd,A,hA,⟨p⟩⟩:= hx
  obtain ⟨f,ff,df,B,hB,⟨q⟩⟩:= hy
  have h:P.Assembled i (A.cmp.sum B.cmp) :=
    .of_lifted ((Arm.sum ..).lifted hA hB)
  exact h.quot (p.sum q)
lemma Assembled.prod (hx:P.Assembled i x) (hy:P.Assembled i y) :
    P.Assembled i (x.prod y):= by
  obtain ⟨d,fd,dd,A,hA,⟨p⟩⟩:= hx
  obtain ⟨f,ff,df,B,hB,⟨q⟩⟩:= hy
  suffices h:P.Assembled i (A.cmp.prod B.cmp) from h.quot (p.prod q)
  rcases isEmpty_or_nonempty (d × f) with hemp|⟨a,b⟩
  · have:A.cmp.prod B.cmp = 1:= Comparison.ext _ _ (fun _ => Subsingleton.elim ..)
    rw [this]
    exact .one
  · have:Nonempty d:= ⟨a⟩
    have:Nonempty f:= ⟨b⟩
    exact .of_lifted ((Arm.prod ..).lifted hA hB)
variable (P i) in
public def family:CmpFamily K where
  mem:= P.Assembled i
  one:= .one
  sum:= Assembled.sum
  prod:= Assembled.prod
  quot p h:= h.quot p
lemma family_mem [DecidableEq n] {A:Arm K n} (h:P.mem i A):(P.family i).mem A.cmp :=
  Assembled.of_lifted (fun _ g hg => ⟨n,_,_,A,h,.refl A,g,hg,rfl⟩)
theorem family_key (h:KeyFromArm P) [DecidableEq n] (hx:(P.family i).mem x) :
    Key i x:= by
  obtain ⟨d,fd,dd,A,hA,⟨p⟩⟩:= hx
  exact h K i d A hA n x p
end ArmClass
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Projective.Descent
section
section
noncomputable section
namespace OAT.CurvePeriods
namespace Descent
open Arith NumberField Filter
open scoped Classical
local instance (p:Nat.Primes):Fact p.val.Prime:= ⟨p.2⟩
variable {K F:Type} [Field K] [NumberField K] [Field F] [NumberField F]
variable {d:Type} [Fintype d]
lemma map_li_iff {k l:Type*} [Field k] [Field l] (M:Matrix d d k) (f:k →+* l) :
    LinearIndependent l (M.map f).row ↔ LinearIndependent k M.row:= by
  rw [Matrix.linearIndependent_rows_iff_isUnit,Matrix.linearIndependent_rows_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det,Matrix.isUnit_iff_isUnit_det]
  rw [isUnit_iff_ne_zero,isUnit_iff_ne_zero]
  change (f.mapMatrix M).det ≠ 0 ↔ _
  rw [← f.map_det,map_ne_zero_iff f f.injective]
omit [Fintype d] in
lemma exp_mul_height (a:ℝ) (x:d→ K) :
    Real.exp (a * projHt x) =
      (2:ℝ) ^ (a * ∑ᶠ v:Place K,v.weight * (Real.log (supNormAt v x) / Real.log 2)):= by
  rw [Real.rpow_def_of_pos (by norm_num),mul_left_comm,mul_finsum]
  unfold projHt
  have h:= (Real.log_pos (x:= 2) (by norm_num)).ne'
  simp only [mul_left_comm (Real.log 2),mul_div_cancel₀ _ h]
lemma finite_closure_model {p:ℕ} [Fact p.Prime] (v:PPlace K p)
    (σ:K →+* PadicAlgCl p) (h:∀ x,‖σ x‖ = v.place.abv x) :
    ∃ τ:v.place.Completion →+* PadicAlgCl p,(∀ x,‖τ x‖ = ‖x‖) ∧
      (∀ x,τ (algebraMap K _ x) = σ x) ∧
      (letI:= τ.toAlgebra; IsAlgClosure v.place.Completion (PadicAlgCl p)):= by
  let f:= v.extension σ ((PPlace.ofHom_eq_iff _ _).mpr h)
  refine ⟨f.toRingHom,v.norm_algHom f,v.extension_apply σ _,?_⟩
  let:= f.toRingHom.toAlgebra
  have:IsScalarTower ℚ_[p] v.place.Completion (PadicAlgCl p) :=
    .of_algebraMap_eq fun x => (f.commutes x).symm
  exact ⟨inferInstance,.tower_top (K:= ℚ_[p]) _⟩
lemma exists_realization (v:Place K) :
    ∃ τ:v.Completion →+* closureAt v.base,∀ x,‖τ x‖ = ‖x‖:= by
  cases v with
  | inf w => exact ⟨_,Place.Infinity.norm_embedding w⟩
  | fin w =>
    let v:PPlace K w.resPrime.val:= ⟨w,rfl⟩
    obtain ⟨τ,hτ,_⟩:= finite_closure_model v _ v.norm_embedding
    exact ⟨τ,hτ⟩
variable {P:IntermediateField ℚ ℂ} (hP:qbar ≤ P)
include hP in
lemma coeffFieldAt_algebraicClosure (b) :
    algebraicClosure ℚ _ ≤ coeffFieldAt P b:= by
  cases b
  · exact hP
  · exact le_rfl
public def pull {L D:Type} [Field L] [CharZero L] [Algebra K L] [Field D] [CharZero D]
    (E:IntermediateField ℚ D) (σ:L →+* D) (h:∀ x:K,σ (algebraMap K L x) ∈ E) :
    IntermediateField K L :=
  { E.comap σ.toRatAlgHom with algebraMap_mem':= h }
public def cut {v:Place K} (τ:v.Completion →+* closureAt v.base) :
    IntermediateField K v.Completion :=
  pull (coeffFieldAt P v.base) τ fun x => coeffFieldAt_algebraicClosure hP v.base
    (mem_algebraicClosure_iff.mpr
      (((Algebra.IsIntegral.isIntegral (R:= ℚ) x).map
      (τ.comp (algebraMap K _)).toRatAlgHom).isAlgebraic))
lemma cut_mem {v:Place K} (τ:v.Completion →+* closureAt v.base) (x) :
    x ∈ cut hP τ ↔ τ x ∈ coeffFieldAt P v.base:= Iff.rfl
theorem joint_cut (h:GeneralProjective P) (S:Marks K)
    (τ:∀ v:S,v.val.Completion →+* closureAt v.val.base)
    (hτ:∀ v x,‖τ v x‖ = ‖x‖) :
    JointSubspace S (fun v => cut hP (τ v)):= by
  intro d _ hd M hM hE
  change ProductConclusion S (fun v x i => ‖(M v).mulVec (fun j => algebraMap K _ (x j)) i‖)
  let σ v:= (τ v).comp (algebraMap K _)
  have hp:= h K S d hd σ (fun v _ => by simp [σ,hτ]) (fun v => (M v).map (τ v))
    (fun v => (map_li_iff ..).mpr (hM v)) (fun v i j => (cut_mem ..).mp (hE v i j))
  convert hp using 1
  funext v x i
  rw [← hτ v,(τ v).map_mulVec]
  rfl
omit [NumberField K] in
lemma eq_or_conj (σ τ:K →+* ℂ) (h:∀ x,‖σ x‖ = ‖τ x‖) :
    σ = τ ∨ ComplexEmbedding.conjugate σ = τ :=
  InfinitePlace.mk_eq_iff.mp (InfinitePlace.ext _ _ h)
lemma lift (j:F →+* K) (w:Place K) {b:Option Nat.Primes} (hb:w.base = b)
    (σ:F →+* closureAt b) (hσ:∀ x,‖σ x‖ = w.abv (j x)) :
    ∃ τ:w.Completion →+* closureAt b,(∀ x,‖τ x‖ = ‖x‖) ∧
      (∀ x,τ (algebraMap K _ (j x)) = σ x):= by
  subst b
  cases w with
  | inf v =>
    let τ:= Place.Infinity.embedding v
    let σ₀:= τ.comp ((algebraMap K _).comp j)
    have hτ:∀ x,‖τ x‖ = ‖x‖:= Place.Infinity.norm_embedding v
    change F →+* ℂ at σ
    change ∀ x,‖σ x‖ = _ at hσ
    rcases eq_or_conj σ₀ σ (by simp [hσ,σ₀,hτ]) with h|h
    · exact ⟨τ,hτ,RingHom.congr_fun h⟩
    · refine ⟨ComplexEmbedding.conjugate τ,?_,RingHom.congr_fun h⟩
      intro x
      change ‖ComplexEmbedding.conjugate τ x‖ = _
      rw [ComplexEmbedding.conjugate_coe_eq,Complex.norm_conj,hτ]
  | fin v =>
    let p:= v.resPrime.val
    let w:PPlace K p:= ⟨v,rfl⟩
    change F →+* PadicAlgCl p at σ
    have h₀:PPlace.ofHom p (w.embedding.comp j) = PPlace.ofHom p σ :=
      (PPlace.ofHom_eq_iff ..).mpr fun x => by
        rw [RingHom.comp_apply,w.norm_embedding,PPlace.abv_ofHom]
        exact (hσ x).symm
    obtain ⟨g,hg⟩:= (PPlace.ofHom_eq_iff_exists_aut ..).mp h₀
    let τ:= g.toAlgHom.comp (w.extension w.embedding w.ofHom_embedding)
    refine ⟨τ.toRingHom,w.norm_algHom τ,fun x => ?_⟩
    change g (w.extension _ _ (algebraMap K w.place.Completion (j x))) = _
    rw [PPlace.extension_apply]
    exact hg x
variable (j:F →+* K) (S:Marks F)
lemma finite_above :
    (Place.comap j ⁻¹' {v | v ∈ S}).Finite :=
  S.finite_set.preimage' fun v _ => Place.finite_comap j v
public def above:Marks K :=
  ⟨((finite_above j S).preimage Place.fin_injective.injOn).toFinset⟩
lemma mem_above {w:Place K}:w ∈ above j S ↔ w.comap j ∈ S:= by
  cases w with
  | inf _ => exact Iff.rfl
  | fin _ =>
    rw [Marks.mem_fin]
    exact Set.Finite.mem_toFinset _
public def below (w:above j S):S :=
  ⟨w.val.comap j,(mem_above ..).mp w.property⟩
lemma above_empty (h:S.finite = ∅):(above j S).finite = ∅:= by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w
  rw [← Marks.mem_fin,mem_above,Place.comap_fin,Marks.mem_fin,h]
  simp
lemma sum_weight_above (v:S) :
    (∑ w:above j S with below j S w = v,w.val.weight) = v.val.weight:= by
  rw [Finset.sum_filter,← Place.sum_weight_comap j v.val]
  rw [← finsum_eq_sum_of_fintype]
  let f (w:Place K):= if Place.comap j w = v.val then w.weight else 0
  have h:= finsum_subtype_eq_finsum_cond (f:= f) (· ∈ above j S)
  convert h using 1
  · apply finsum_congr
    intro w
    simp only [f,Subtype.ext_iff,below]
  · apply finsum_congr
    intro w
    by_cases hw:w ∈ above j S
    · simp [hw,f]
    · have:Place.comap j w ≠ v.val :=
        fun he => hw ((mem_above ..).mpr (he.symm ▸ v.property))
      simp [hw,this]
lemma normalizedProduct_above
    {m:S→ (d→ F)→ d→ ℝ}
    {n:above j S→ (d→ K)→ d→ ℝ}
    (hm:∀ v x i,0 ≤ m v x i)
    (h:∀ w x i,n w (fun k => j (x k)) i = m (below j S w) x i)
    (x:d→ F) :
    normalizedProduct n (fun k => j (x k)) = normalizedProduct m x:= by
  unfold normalizedProduct
  rw [← Finset.prod_fiberwise _ (below j S)]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← sum_weight_above j S v,Real.rpow_sum_of_nonneg
    (div_nonneg (hm ..) (supNormAt_nonneg ..)) (fun w _ => w.val.weight_pos.le)]
  refine Finset.prod_congr rfl fun w hw => ?_
  obtain ⟨_,rfl⟩:= Finset.mem_filter.mp hw
  rw [h,supNormAt_map]
  rfl
lemma of_above {m:S→ (d→ F)→ d→ ℝ}
    {n:above j S→ (d→ K)→ d→ ℝ}
    (hm:∀ v x i,0 ≤ m v x i)
    (h:∀ w x i,n w (fun k => j (x k)) i = m (below j S w) x i)
    (hn:ProductConclusion (above j S) n):ProductConclusion S m:= by
  intro ε hε
  obtain ⟨U,hU,hsol⟩:= hn ε hε
  let J:(d→ F) →ₛₗ[j] (d→ K) :=
    { toFun:= fun x i => j (x i)
      map_add':= fun _ _ => funext fun _ => map_add j _ _
      map_smul':= fun _ _ => funext fun _ => map_mul j _ _ }
  refine ⟨U.image (Submodule.comap J),?_,?_⟩
  · intro W hW
    obtain ⟨V,hV,rfl⟩:= Finset.mem_image.mp hW
    intro e
    apply hU V hV
    apply top_unique
    rw [← (Pi.basisFun K d).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have:Pi.basisFun F d i ∈ V.comap J:= e.symm ▸ Submodule.mem_top
    rw [Submodule.mem_comap] at this
    have hJ:J (Pi.basisFun F d i) = Pi.basisFun K d i:= by
      ext k
      change j _ = _
      by_cases hki:k = i <;> simp [hki]
    rwa [hJ] at this
  intro x hx hi
  have hx':(fun k => j (x k)) ≠ 0 :=
    fun r => hx (funext fun k => (map_eq_zero j).mp (congrFun r k))
  rw [← normalizedProduct_above j S hm h,← projHt_map j] at hi
  obtain ⟨V,hV,hxV⟩:= hsol _ hx' hi
  exact ⟨_,Finset.mem_image_of_mem _ hV,hxV⟩
public abbrev Coeff (K:Type) [Field K] [NumberField K] :=
  ∀ w:Place K,IntermediateField K w.Completion
public def marks (E:Coeff K) (T:Marks K):LocalCoeff T :=
  fun w => E w.val
public def Captures (E:Coeff K) (b:Option Nat.Primes) (x:closureAt b):Prop :=
  ∀ (w:Place K),w.base = b →
    ∀ (τ:w.Completion →+* closureAt b),(∀ y,‖τ y‖ = ‖y‖) →
      x ∈ τ '' (E w:Set w.Completion)
lemma of_capture (hd:2 ≤ Fintype.card d) (E:Coeff K)
    (h:JointSubspace (above j S) (marks E _))
    (σ:∀ v:S,F →+* closureAt v.val.base) (hσ:∀ v x,‖σ v x‖ = v.val.abv x)
    (L:∀ v:S,Matrix d d (closureAt v.val.base))
    (hL:∀ v:S,LinearIndependent (closureAt v.val.base) (L v).row)
    (hc:∀ v i k,Captures E _ (L v i k)) :
    ProductConclusion S (fun v x i => ‖(L v).mulVec (fun k => σ v (x k)) i‖):= by
  have lift_row (w:above j S):let v:= below j S w
      ∃ M:Matrix d d w.val.Completion,
      LinearIndependent w.val.Completion M.row ∧ (∀ i k,M i k ∈ E w.val) ∧
      ∀ (x:d→ F) i,‖M.mulVec (fun k => algebraMap K _ (j (x k))) i‖ =
        ‖(L v).mulVec (fun k => σ v (x k)) i‖:= by
    intro v
    have hb:w.val.base = v.val.base:= (w.val.base_comap j).symm
    obtain ⟨τ,hτ,r⟩:= lift j _ hb (σ v) (fun x => (hσ v x).trans (w.val.abv_comap j x))
    choose m hm he using fun i k => hc v i k _ hb τ hτ
    have e:(Matrix.of m).map τ = L v:= Matrix.ext he
    refine ⟨Matrix.of m,(map_li_iff _ τ).mp (e.symm ▸ hL v),hm,?_⟩
    intro x i
    rw [← hτ,τ.map_mulVec,← e]
    simp only [Function.comp_def,r]
  choose M hli hM happ using lift_row
  exact of_above j S (fun _ _ _ => norm_nonneg _)
    (n:= fun w y i => ‖(M w).mulVec (fun k => algebraMap K _ (y k)) i‖) happ
    (h d hd M hli hM)
public abbrev Stage:= FiniteGaloisIntermediateField ℚ qbar
scoped instance stage_NumberField (L:Stage):NumberField L :=
  @NumberField.mk _ _ _ L.finiteDimensional
scoped instance stage_IsGalois (L:Stage):IsGalois ℚ L:= L.isGalois
lemma eventually_mem (x:qbar) :
    ∀ᶠ L:Stage in atTop,x ∈ L.toIntermediateField :=
  (eventually_ge_atTop (.adjoin ℚ {x}:Stage)).mono fun _ =>
    FiniteGaloisIntermediateField.adjoin_simple_le_iff.mp
variable (F) in
lemma eventually_embeds :
    ∀ᶠ L:Stage in atTop,Nonempty (F →+* L):= by
  let f:F →ₐ[ℚ] qbar:= IsAlgClosed.lift
  let b:= Module.finBasis ℚ F
  filter_upwards [eventually_all.mpr fun i => eventually_mem (f (b i))] with L h
  refine ⟨f.toRingHom.codRestrict L.toIntermediateField fun x => ?_⟩
  rw [← b.sum_repr x]
  change f _ ∈ _
  rw [map_sum]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def,map_mul,f.commutes,← Algebra.smul_def]
  exact L.toIntermediateField.smul_mem (h i)
variable {D:Type} [Field D] [CharZero D] [IsAlgClosed D]
lemma eventually_factors (f:F →+* D) :
    ∀ᶠ L:Stage in atTop,∀ τ:L →+* D,∃ j:F →+* L,∀ x,τ (j x) = f x:= by
  filter_upwards [eventually_embeds F] with L h τ
  let j:F →+* L:= h.some
  obtain ⟨σ,hσ⟩:= Emb.exists_comp_eq j f
  let:= τ.toAlgebra
  let a:= σ.toRatAlgHom
  refine ⟨(a.restrictNormal L).toRingHom.comp j,fun x =>
    (a.restrictNormal_commutes L (j x)).trans (RingHom.congr_fun hσ x)⟩
lemma eventually_in_image {y:D} (hy:IsAlgebraic ℚ y) :
    ∀ᶠ L:Stage in atTop,∀ τ:L →+* D,∃ x,τ x = y:= by
  let k:= IntermediateField.adjoin ℚ {y}
  let:NumberField k :=
    @NumberField.mk _ _ _ (IntermediateField.adjoin.finiteDimensional hy.isIntegral)
  filter_upwards [eventually_factors (algebraMap k D)] with L h τ
  obtain ⟨j,hj⟩:= h τ
  exact ⟨_,hj ⟨y,IntermediateField.subset_adjoin ℚ _ rfl⟩⟩
lemma eventually_rootI :
    ∀ᶠ L:Stage in atTop,Nonempty (RootI L) :=
  (eventually_mem RootI.QI).mono fun _ h => ⟨⟨⟨_,h⟩,Subtype.ext RootI.QI_sq⟩⟩
public abbrev Staged:= ∀ (L:Stage),RootI L→ Coeff L
variable (E:Staged)
lemma eventually_algebraic (b:Option Nat.Primes) {x:closureAt b} (hx:IsAlgebraic ℚ x) :
    ∀ᶠ L:Stage in atTop,∀ i,Captures (E L i) b x:= by
  filter_upwards [eventually_in_image hx] with L h i w hw τ _
  obtain ⟨y,hy⟩:= h (τ.comp (algebraMap L _))
  exact ⟨_,(E L i w).algebraMap_mem y,hy⟩
public def eventualField:IntermediateField ℚ ℂ where
  carrier:= {x | ∀ᶠ L:Stage in atTop,∀ (i:RootI L) (v:InfinitePlace L),
    (i.equiv v).symm x ∈ E L i (.inf v)}
  algebraMap_mem' x:= .of_forall fun L i v => by
    rw [eq_ratCast,map_ratCast]
    rw [← map_ratCast (algebraMap L _)]
    exact IntermediateField.algebraMap_mem ..
  mul_mem' hx hy:= (Eventually.and hx hy).mono fun L ⟨h,k⟩ i v => by
    rw [map_mul]; exact mul_mem (h i v) (k i v)
  add_mem' hx hy:= (Eventually.and hx hy).mono fun L ⟨h,k⟩ i v => by
    rw [map_add]; exact add_mem (h i v) (k i v)
  inv_mem' x hx:= Eventually.mono hx fun L h i v => by
    rw [map_inv₀]; exact inv_mem (h i v)
lemma mem_eventualField (x:ℂ) :
    x ∈ eventualField E ↔ ∀ᶠ L:Stage in atTop,∀ (i:RootI L) (v:InfinitePlace L),
      (i.equiv v).symm x ∈ E L i (.inf v):= Iff.rfl
lemma qbar_le_eventualField:qbar ≤ eventualField E:= by
  intro x hx
  rw [mem_eventualField]
  filter_upwards [eventually_in_image (mem_algebraicClosure_iff.mp hx)] with L h i v
  obtain ⟨y,hy⟩:= h (i.embedding v)
  rw [← hy,← i.equiv_algebraMap,RingEquiv.symm_apply_apply]
  exact IntermediateField.algebraMap_mem ..
lemma eventually_infinity {x:ℂ} (hx:x ∈ eventualField E)
    (hy:starRingEnd ℂ x ∈ eventualField E) :
    ∀ᶠ L:Stage in atTop,∀ i,Captures (E L i) none x:= by
  rw [mem_eventualField] at hx hy
  filter_upwards [hx,hy] with L h k i w hw τ hτ
  cases w with
  | fin v => cases hw
  | inf v =>
    change _ →+* ℂ at τ
    change ∀ y,‖τ y‖ = ‖y‖ at hτ
    rcases eq_or_conj (i.equiv v).toRingHom τ
        (fun y => (i.norm_equiv v y).trans (hτ y).symm) with rfl|rfl
    · exact ⟨_,h i v,RingEquiv.apply_symm_apply ..⟩
    refine ⟨_,k i v,?_⟩
    rw [ComplexEmbedding.conjugate_coe_eq]
    exact (congrArg (starRingEnd ℂ) ((i.equiv v).apply_symm_apply _)).trans
      (Complex.conj_conj x)
variable (hE:P ≤ eventualField E) (hc:∀ x ∈ P,starRingEnd ℂ x ∈ P)
include hE hc
lemma eventually_captures (b) {x:closureAt b} (hx:x ∈ coeffFieldAt P b) :
    ∀ᶠ L:Stage in atTop,∀ i,Captures (E L i) b x:= by
  cases b with
  | none => exact eventually_infinity E (hE hx) (hE (hc _ hx))
  | some _ => exact eventually_algebraic E _ (mem_algebraicClosure_iff.mp hx)
theorem descent
    (h:∀ (L:Stage) (i:RootI L) (j:F →+* L),
      JointSubspace (above j S) (marks (E L i) _)) :
    ProjectiveAt S P:= by
  intro d _ hd σ hσ M hM hm
  have he:∀ᶠ L:Stage in atTop,∀ v r s i,Captures (E L i) _ (M v r s) :=
    eventually_all.mpr fun v => eventually_all.mpr fun r => eventually_all.mpr fun s =>
      eventually_captures E hE hc _ (hm v r s)
  obtain ⟨L,hL,⟨j⟩,⟨i⟩⟩:= (he.and ((eventually_embeds F).and eventually_rootI)).exists
  exact of_capture j S hd (E L i) (h L i j) σ hσ M hM (fun _ _ _ => hL _ _ _ _)
omit hE hc
public def narrow (i:RootI K):Coeff K
  | .inf v => cut hP (i.equiv v).toRingHom
  | .fin _ => ⊥
lemma mem_narrow_inf (i:RootI K) (v:InfinitePlace K)
    (x:(Place.inf v).Completion) :
    x ∈ narrow hP i (.inf v) ↔ i.equiv v x ∈ P :=
  Iff.rfl
lemma le_eventualField_narrow :
    P ≤ eventualField (fun _ i => narrow hP i):= by
  intro x hx
  rw [mem_eventualField]
  exact .of_forall fun L i v => by
    rw [mem_narrow_inf,RingEquiv.apply_symm_apply]
    exact hx
include hc in
theorem descent_narrow
    (h:∀ (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
          (i:RootI K) (T:Marks K),
        (S.finite = ∅→ T.finite = ∅) →
        JointSubspace T (marks (narrow hP i) T)) :
    ProjectiveAt S P :=
  descent S _ (le_eventualField_narrow hP) hc
    (fun L i j => h L i (above j S) (above_empty j S))
end Descent
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Projective.Proof
section
noncomputable section
namespace OAT.CurvePeriods
open Arith Descent NumberField
namespace ArmClass
variable (P:ArmClass) {K:Type} [Field K] [NumberField K] (i:RootI K)
lemma joint [GeometryResults] [Reduction]
    (frame:FrameTransfer) (h:KeyFromArm P) (S:Marks K) :
    JointSubspace S ((P.family i).coeff i S):= by
  have htr:(CmpFamily.trivial K).Converges i S:= by
    intro n _ _ c hc
    rw [(CmpFamily.trivial_mem c).mp hc]
    exact Reduction.trivial i S (fun _ _ _ => family_key h (P.family i).one) n
  have joint0:JointSubspace S ⊥:= by
    intro d _ hd M hli hM
    exact frame i _ S htr d hd M hli
      (fun v k l => (bot_le:(⊥:LocalCoeff S) ≤ (CmpFamily.trivial K).coeff i S) v (hM v k l))
  obtain ⟨f,g⟩:= GeometryResults.polygon.equivs (⊥:LocalCoeff S)
  have proxy:= g.mp (f.mp joint0)
  exact frame i _ S
    (Reduction.general i S (P.family i)
      (fun _ _ _ _ hc => family_key h hc) proxy)
public def staged:Staged:= fun _ i => (P.family i).field i
lemma of_entryField {n:Type} [Fintype n] {c:Comparison K n}
    (hc:(P.family i).mem c) {v:InfinitePlace K} {z:ℂ}
    (hz:z ∈ c.entryField i v) :
    (i.equiv v).symm z ∈ (P.family i).field i (.inf v):= by
  let E:= (((P.family i).field i (.inf v)).restrictScalars ℚ).comap
    (i.equiv v).symm.toRingHom.toRatAlgHom
  suffices c.entryField i v ≤ E from this hz
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  change (i.equiv v).symm x ∈ (P.family i).field i (.inf v)
  rcases hx with ⟨y,rfl⟩ | ⟨j,k,rfl⟩
  · rw [← i.equiv_algebraMap,RingEquiv.symm_apply_apply]
    exact IntermediateField.algebraMap_mem ..
  · exact (P.family i).entry_mem i hc (.inf v) j k
lemma captured {z:ℂ} (hz:Generates P z):z ∈ eventualField P.staged:= by
  obtain ⟨k,hk,h⟩:= hz
  rw [mem_eventualField]
  filter_upwards [eventually_factors (algebraMap k ℂ)] with L hL i v
  obtain ⟨f,hf⟩:= hL (i.embedding v)
  obtain ⟨d,_,_,A,hA,hz⟩:= h L i v f hf
  exact P.of_entryField i (family_mem hA) hz
lemma captured_adjoin {z:ℂ} (hz:z ∈ IntermediateField.adjoin qbar {w | Generates P w}) :
    z ∈ eventualField P.staged:= by
  let E:= IntermediateField.extendScalars (qbar_le_eventualField P.staged)
  have:IntermediateField.adjoin qbar {w | Generates P w} ≤ E :=
    IntermediateField.adjoin_le_iff.mpr fun _ hw => P.captured hw
  exact this hz
end ArmClass
theorem ProjectiveTheorem.assemblyStep
    (gen:ArcPrimitivesGenerate) (gate:Loop.ArcLeGate)
    (key:GateKeyFromArm) [GeometryResults] [Reduction] (frame:FrameTransfer) :
    ProjectiveTheorem:= by
  have key':KeyFromArm ArcPrimitives:= KeyFromArm.mono gate key
  have h:PeriodComplex ≤ eventualField ArcPrimitives.staged :=
    fun _ hz => ArcPrimitives.captured_adjoin (gen hz)
  intro K _ _ S
  exact descent S _ h (fun _ => Curves.conj_mem_periodField)
    (fun _ i _ => ArcPrimitives.joint i frame key' _)
end OAT.CurvePeriods
end
end


namespace OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H3_R1

def H1 : Prop :=
  OAT.Arith.Gauge.MinkowskiLaws.{0,0} →
  OAT.CurvePeriods.GeometryResults ∧
  OAT.CurvePeriods.Reduction

def H2 : Prop :=
  OAT.CurvePeriods.GeometryResults →
  OAT.CurvePeriods.FrameTransfer

def H3 : Prop :=
  OAT.Tensor.Dual.Multiplicity →
  OAT.Arith.Gauge.ScalarCover.{0} →
  OAT.CurvePeriods.GateKeyFromArm ∧
  OAT.CurvePeriods.Loop.ArcLeGate

theorem main : H1 → H2 → H3 → OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1.H3 := by
  intro hg hf hk hm ha hmink hsc
  obtain ⟨geom, red⟩ := hg hmink
  obtain ⟨key, gate⟩ := hk hm hsc
  exact @OAT.CurvePeriods.IQReal.assemblyStep
    (@OAT.CurvePeriods.RPInteger.assemblyStep
      (@OAT.CurvePeriods.IntegerTheorem.assemblyStep
        (@OAT.CurvePeriods.ProjectiveTheorem.assemblyStep ha gate key geom red (hf geom))))

end OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H3_R1
