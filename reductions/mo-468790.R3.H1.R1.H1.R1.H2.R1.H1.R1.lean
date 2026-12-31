import OMAReductions.R_mo_468790_R3_H1_R1_H1_R1_H2_R1

/-!
OpenAI, openai/math (Apache-2.0)
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
部分 Lean 移植来自 laurilehtinen，https://github.com/lefttosolve2/open-math-agents/pull/383012
本文按依赖裁剪、重组并修改证明，缩写原命名空间 OAI.NumberTheory.Transcendence 为 OAT。
-/

-- Fields.Core
section
section
noncomputable section
universe u v w
open Set Function Cardinal
namespace IntermediateField
variable {F:Type*} {E:Type u} [Field F] [Field E] [Algebra F E]
  {K L M N:IntermediateField F E} {x:E} {s t:Set E}
  {E':Type*} [Field E'] [Algebra F E']
public def adjoinSet (K:IntermediateField F E) (s:Set E):IntermediateField F E :=
  (adjoin K s).restrictScalars F
section
variable (K s)
theorem adjoinSet_eq:K.adjoinSet s = K ⊔ adjoin F s:= by
  rw [adjoinSet,restrictScalars_adjoin,adjoin_union,adjoin_self]
theorem le_adjoinSet:K ≤ K.adjoinSet s:= by rw [adjoinSet_eq]; exact le_sup_left
theorem subset_adjoinSet:s ⊆ K.adjoinSet s:= subset_adjoin K s
@[simp] theorem adjoinSet_empty:K.adjoinSet ∅ = K:= by simp [adjoinSet_eq]
@[simp] theorem adjoinSet_bot:(⊥:IntermediateField F E).adjoinSet s = adjoin F s:= by
  simp [adjoinSet_eq]
@[simp] theorem adjoinSet_coe (L:IntermediateField F E) :
    K.adjoinSet (L:Set E) = K ⊔ L:= by simp [adjoinSet_eq]
theorem map_adjoinSet (f:E →ₐ[F] E') :
    (K.adjoinSet s).map f = (K.map f).adjoinSet (f '' s):= by
  rw [adjoinSet_eq,adjoinSet_eq,map_sup,adjoin_map]
end
theorem adjoinSet_le_iff:K.adjoinSet s ≤ L ↔ K ≤ L ∧ s ⊆ L:= by
  rw [adjoinSet_eq,sup_le_iff,adjoin_le_iff]
theorem adjoinSet_mono (h:K ≤ L) (hst:s ⊆ t):K.adjoinSet s ≤ L.adjoinSet t :=
  adjoinSet_le_iff.mpr ⟨h.trans (le_adjoinSet ..),hst.trans (subset_adjoinSet ..)⟩
theorem adjoinSet_union (K:IntermediateField F E) (s t:Set E) :
    K.adjoinSet (s ∪ t) = (K.adjoinSet s).adjoinSet t:= by
  simp only [adjoinSet_eq,adjoin_union,sup_assoc]
section
variable {I J:Type*} {a:I→ E} {b:J→ E}
variable {F' B:Type*} [Field F'] [Field B] [Algebra F' B] (g:E →+* B) (e:F ≃+* F')
theorem ai_of_ringHom (f:F →+* F')
    (he:∀ x,g (algebraMap F E x) = algebraMap F' B (f x))
    (h:AlgebraicIndependent F' (g ∘ a)):AlgebraicIndependent F a:= by
  let:= f.toAlgebra
  let:= ((algebraMap F' B).comp f).toAlgebra
  have:IsScalarTower F F' B:= .of_algebraMap_eq fun _ => rfl
  let j:E →ₐ[F] B:= { g with commutes':= he }
  exact (h.restrictScalars (algebraMap F F').injective).of_comp j
theorem ai_ringHom_iff
    (he:∀ x,g (algebraMap F E x) = algebraMap F' B (e x)) :
    AlgebraicIndependent F' (g ∘ a) ↔ AlgebraicIndependent F a:= by
  refine ⟨ai_of_ringHom g e.toRingHom he,fun h => ?_⟩
  let:= (g.comp (algebraMap F E)).toAlgebra
  let j:E →ₐ[F] B:= { g with commutes':= fun _ => rfl }
  apply ai_of_ringHom (RingHom.id B) e.symm.toRingHom _ (h.map' j.injective)
  intro x
  change algebraMap F' B x = g (algebraMap F E (e.symm x))
  rw [he,RingEquiv.apply_symm_apply]
theorem isAlgebraic_ringHom_iff
    (he:∀ x,g (algebraMap F E x) = algebraMap F' B (e x)) :
    IsAlgebraic F' (g x) ↔ IsAlgebraic F x:= by
  have h:= ai_ringHom_iff (a:= fun _:Unit => x) g e he
  rw [algebraicIndependent_singleton_iff (),algebraicIndependent_singleton_iff ()] at h
  exact not_iff_not.mp h
theorem ai_bot:AlgebraicIndependent (⊥:IntermediateField F E) a ↔
    AlgebraicIndependent F a :=
  ai_ringHom_iff (RingHom.id E) (botEquiv F E).symm.toRingEquiv (fun _ => rfl)
theorem ai_map_iff (f:E →ₐ[F] E') :
    AlgebraicIndependent (K.map f) (f ∘ a) ↔ AlgebraicIndependent K a :=
  ai_ringHom_iff f.toRingHom (K.equivMap f).toRingEquiv (fun _ => rfl)
theorem _root_.AlgebraicIndependent.mono_base (h:AlgebraicIndependent L a) (hKL:K ≤ L) :
    AlgebraicIndependent K a :=
  ai_of_ringHom (RingHom.id E) (inclusion hKL).toRingHom (fun _ => rfl) h
theorem ai_sum_comm:AlgebraicIndependent F (Sum.elim a b) ↔
    AlgebraicIndependent F (Sum.elim b a) :=
  algebraicIndependent_equiv' (Equiv.sumComm ..) (by ext (_ | _) <;> rfl)
theorem ai_sum_iff:AlgebraicIndependent F (Sum.elim a b) ↔
    AlgebraicIndependent F a ∧ AlgebraicIndependent (adjoin F (range a)) b:= by
  rw [ai_sum_comm,AlgebraicIndependent.sumElim_iff,algebraicIndependent_adjoin_iff]
theorem ai_sum_iff':AlgebraicIndependent K (Sum.elim a b) ↔
    AlgebraicIndependent K a ∧ AlgebraicIndependent (K.adjoinSet (range a)) b :=
  ai_sum_iff
end
public def acl (K:IntermediateField F E):IntermediateField F E :=
  (algebraicClosure K E).restrictScalars F
theorem mem_acl:x ∈ K.acl ↔ IsAlgebraic K x :=
  mem_algebraicClosure_iff
theorem le_acl (K:IntermediateField F E):K ≤ K.acl :=
  fun x hx => (algebraicClosure K E).algebraMap_mem ⟨x,hx⟩
theorem acl_mono (h:K ≤ L):K.acl ≤ L.acl :=
  algebraicClosure.le_restrictScalars K (extendScalars h) E
theorem _root_.IsAlgebraic.mono_base (hx:IsAlgebraic K x) (h:K ≤ L):IsAlgebraic L x :=
  mem_acl.mp (acl_mono h (mem_acl.mpr hx))
theorem ai_acl_iff {ι:Type*} {a:ι→ E} :
    AlgebraicIndependent K.acl a ↔ AlgebraicIndependent K a :=
  ⟨fun h => h.mono_base K.le_acl,fun h => h.algebraicClosure⟩
@[simp] theorem acl_acl (K:IntermediateField F E):K.acl.acl = K.acl:= by
  ext x
  rw [mem_acl,mem_acl]
  exact not_iff_not.mp (algebraicIndependent_iff_transcendental.symm.trans <|
    ai_acl_iff.trans algebraicIndependent_iff_transcendental)
theorem acl_le_acl:K.acl ≤ L.acl ↔ K ≤ L.acl :=
  ⟨le_trans K.le_acl,fun h => L.acl_acl ▸ acl_mono h⟩
theorem map_mem_acl (f:E →ₐ[F] E') :
    f x ∈ (K.map f).acl ↔ x ∈ K.acl :=
  mem_acl.trans ((isAlgebraic_ringHom_iff f.toRingHom (K.equivMap f).toRingEquiv
    (fun _ => rfl)).trans mem_acl.symm)
theorem map_acl_le (f:E →ₐ[F] E') (K:IntermediateField F E) :
    K.acl.map f ≤ (K.map f).acl :=
  map_le_iff_le_comap.mpr fun _ h => (map_mem_acl f).mpr h
theorem acl_eq_self (K:IntermediateField F E) [IsAlgClosed K]:K.acl = K:= by
  refine le_antisymm ?_ K.le_acl
  rw [acl,eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K E)]
  rintro _ ⟨x,rfl⟩
  exact x.2
theorem isAlgebraic_iff_mem [IsAlgClosed K]:IsAlgebraic K x ↔ x ∈ K:= by
  rw [← mem_acl,acl_eq_self]
public instance (K:IntermediateField F E) [IsAlgClosed E]:IsAlgClosed K.acl :=
  show IsAlgClosed (algebraicClosure K E) from IsAlgClosure.isAlgClosed K
theorem isAlgClosed_transfer {A B:Type*} [Field A] [Field B] [IsAlgClosed A] (e:A ≃+* B) :
    IsAlgClosed B:= by
  constructor
  intro p
  have:= (IsAlgClosed.splits (p.map e.symm.toRingHom)).map e.toRingHom
  simpa [Polynomial.map_map] using this
theorem isAlgClosed_map (f:E →ₐ[F] E') (K:IntermediateField F E) [IsAlgClosed K] :
    IsAlgClosed (K.map f) :=
  isAlgClosed_transfer (K.equivMap f).toRingEquiv
theorem map_acl (f:E →ₐ[F] E') (K:IntermediateField F E) [IsAlgClosed E] :
    K.acl.map f = (K.map f).acl:= by
  have:= isAlgClosed_map f K.acl
  exact le_antisymm (map_acl_le f K)
    ((acl_mono (map_mono f K.le_acl)).trans_eq (acl_eq_self _))
theorem acl_bot:(⊥:IntermediateField F E).acl = algebraicClosure F E:= by
  ext x
  rw [mem_acl,mem_algebraicClosure_iff]
  exact isAlgebraic_ringHom_iff (RingHom.id E) (botEquiv F E).symm.toRingEquiv (fun _ => rfl)
section
variable {ι:Type*} [Nonempty ι] {A:ι→ IntermediateField F E} (hA:Directed (· ≤ ·) A)
include hA
theorem mem_directed_iSup:x ∈ iSup A ↔ ∃ i,x ∈ A i:= by
  rw [← SetLike.mem_coe,coe_iSup_of_directed hA,mem_iUnion]
  rfl
theorem exists_of_finite_mem {J:Type*} [Finite J] (a:J→ E) (h:∀ j,a j ∈ iSup A) :
    ∃ i,∀ j,a j ∈ A i:= by
  choose f hf using fun j => (mem_directed_iSup hA).mp (h j)
  obtain ⟨i,hi⟩:= hA.finite_le f
  exact ⟨i,fun j => hi j (hf j)⟩
theorem ai_iSup {J:Type*} {a:J→ E} :
    AlgebraicIndependent ↥(iSup A) a ↔ ∀ i,AlgebraicIndependent (A i) a:= by
  refine ⟨fun h i => h.mono_base (le_iSup ..),fun h => algebraicIndependent_iff.mpr ?_⟩
  intro p hp
  obtain ⟨i,hi⟩:= exists_of_finite_mem hA (fun x:p.coeffs => x.1.1) (fun x => x.1.2)
  let f:= (inclusion (le_iSup A i)).toRingHom
  have hm:p ∈ range (MvPolynomial.map f) :=
    MvPolynomial.mem_range_map_iff_coeffs_subset.mpr fun x hx => ⟨⟨x,hi ⟨x,hx⟩⟩,rfl⟩
  obtain ⟨q,rfl⟩:= hm
  rw [(h i).eq_zero_of_aeval_eq_zero q
    ((MvPolynomial.eval₂_map f a (algebraMap _ E) q).symm.trans hp),map_zero]
theorem mem_acl_iSup:x ∈ (iSup A).acl ↔ ∃ i,x ∈ (A i).acl:= by
  rw [← not_iff_not,not_exists]
  simp only [mem_acl,← Transcendental.eq_def,← algebraicIndependent_iff_transcendental,
    ai_iSup hA]
end
section
variable {ι:Type*} {a:ι→ E}
theorem adjoinSet_finite (K:IntermediateField F E) (a:ι→ E) :
    K.adjoinSet (range a) = ⨆ t:Finset ι,K.adjoinSet (a '' t):= by
  let f:= fun t:Finset ι => K.adjoinSet (a '' t)
  refine le_antisymm (adjoinSet_le_iff.mpr
    ⟨(le_adjoinSet ..).trans (le_iSup f ∅),?_⟩)
    (iSup_le fun t => adjoinSet_mono le_rfl (image_subset_range ..))
  rintro _ ⟨i,rfl⟩
  exact le_iSup f {i} (subset_adjoinSet _ _ ⟨i,Finset.mem_singleton_self _,rfl⟩)
theorem mem_acl_adjoinSet_range:x ∈ (K.adjoinSet (range a)).acl ↔
    ∃ t:Finset ι,x ∈ (K.adjoinSet (a '' t)).acl:= by
  rw [adjoinSet_finite]
  exact mem_acl_iSup (Monotone.directed_le fun _ _ h =>
    adjoinSet_mono le_rfl (image_mono h))
end
open AlgebraicIndependent
public def relDegree (K L:IntermediateField F E):Cardinal.{u} :=
  Algebra.trdeg K (adjoin K (L:Set E))
variable {I:Type u} {a:I→ E}
theorem matroid_indep:(matroid F E).Indep s ↔ AlgebraicIndependent F ((↑):s→ E) :=
  matroid_indep_iff
theorem matroid_closure:(matroid F E).closure s = ((adjoin F s).acl:Set E):= by
  ext
  rw [matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure,
    SetLike.mem_coe,mem_acl,isAlgebraic_adjoin_iff]
theorem matroid_closure' :
    (matroid K E).closure s = ((K.adjoinSet s).acl:Set E) :=
  matroid_closure
theorem mk_le_cRk (h:AlgebraicIndependent F a) (hs:∀ i,a i ∈ s) :
    #I ≤ (matroid F E).cRk s:= by
  rw [mk_congr (Equiv.ofInjective a h.injective)]
  exact (matroid_indep.mpr h.coe_range).cardinalMk_le_cRk_of_subset
    (range_subset_iff.mpr hs)
theorem trdeg_eq_cRk (K:IntermediateField F E) :
    Algebra.trdeg F K = (matroid F E).cRk K:= by
  apply le_antisymm
  · obtain ⟨s,hs⟩:= exists_isTranscendenceBasis F K
    rw [← hs.cardinalMk_eq_trdeg]
    exact mk_le_cRk (hs.1.map' K.val.injective) fun i => i.1.2
  · apply Matroid.cRk_le_iff.mpr
    intro s hs
    let a:s→ K:= fun x => ⟨x,hs.subset x.2⟩
    exact (of_comp (x:= a) K.val (matroid_indep.mp hs.indep)).cardinalMk_le_trdeg
theorem trdeg_adjoin_eq_cRk (F:Type*) [Field F] [Algebra F E] (s:Set E) :
    Algebra.trdeg F (adjoin F s) = (matroid F E).cRk s:= by
  rw [trdeg_eq_cRk]
  refine le_antisymm ?_ ((matroid F E).cRk_mono (subset_adjoin F s))
  rw [← Matroid.cRk_closure _ s,matroid_closure]
  exact (matroid F E).cRk_mono (le_acl _)
theorem relDegree_eq_cRk (K L:IntermediateField F E) :
    K.relDegree L = (matroid K E).cRk L:= by
  rw [relDegree,trdeg_adjoin_eq_cRk]
theorem relDegree_le (h:L ≤ (K ⊔ M).acl):K.relDegree L ≤ K.relDegree M:= by
  rw [relDegree_eq_cRk,relDegree_eq_cRk,← Matroid.cRk_closure _ (M:Set E),
    matroid_closure',adjoinSet_coe]
  exact (matroid K E).cRk_mono h
theorem relDegree_mono (h:L ≤ M):K.relDegree L ≤ K.relDegree M :=
  relDegree_le (h.trans (le_sup_right.trans (le_acl _)))
@[simp] theorem relDegree_sup (K L:IntermediateField F E) :
    K.relDegree (K ⊔ L) = K.relDegree L :=
  le_antisymm (relDegree_le (le_acl _)) (relDegree_mono le_sup_right)
@[simp] theorem relDegree_acl (K L:IntermediateField F E) :
    K.relDegree L.acl = K.relDegree L :=
  le_antisymm (relDegree_le (acl_mono le_sup_right)) (relDegree_mono L.le_acl)
theorem relDegree_adjoinSet (K:IntermediateField F E) (s:Set E) :
    K.relDegree (K.adjoinSet s) = Algebra.trdeg K (adjoin K s):= by
  rw [relDegree_eq_cRk,trdeg_eq_cRk]; rfl
theorem relDegree_top (K:IntermediateField F E) :
    K.relDegree ⊤ = Algebra.trdeg K E:= by
  rw [relDegree_eq_cRk,← matroid_cRank_eq,← Matroid.cRk_ground,
    matroid_e,coe_top]
theorem relDegree_anti (h:K ≤ L.acl):L.relDegree M ≤ K.relDegree M:= by
  rw [relDegree_eq_cRk,relDegree_eq_cRk]
  exact Matroid.cRk_le_iff.mpr fun _ hs =>
    mk_le_cRk ((ai_acl_iff.mpr (matroid_indep.mp hs.indep)).mono_base h)
      (fun i => hs.subset i.2)
@[simp] theorem acl_relDegree (K L:IntermediateField F E) :
    K.acl.relDegree L = K.relDegree L :=
  le_antisymm (relDegree_anti (K.le_acl.trans (le_acl _))) (relDegree_anti le_rfl)
theorem relDegree_eq_zero:K.relDegree L = 0 ↔ L ≤ K.acl:= by
  rw [relDegree,trdeg_eq_zero_iff,isAlgebraic_adjoin_iff_isAlgebraic]
  simp only [← mem_acl]
  exact forall₂_congr fun _ _ => .rfl
@[simp] theorem relDegree_self (K:IntermediateField F E):K.relDegree K = 0 :=
  relDegree_eq_zero.mpr K.le_acl
theorem bot_relDegree (L:IntermediateField F E) :
    relDegree ⊥ L = Algebra.trdeg F L:= by
  rw [relDegree_eq_cRk,trdeg_eq_cRk]
  exact le_antisymm
    (Matroid.cRk_le_iff.mpr fun _ hs =>
      mk_le_cRk (ai_bot.mp (matroid_indep.mp hs.indep)) (fun i => hs.subset i.2))
    (Matroid.cRk_le_iff.mpr fun _ hs =>
      mk_le_cRk (ai_bot.mpr (matroid_indep.mp hs.indep)) (fun i => hs.subset i.2))
theorem relDegree_of_le (h:K ≤ L) :
    K.relDegree L = Algebra.trdeg K (extendScalars h):= by
  rw [relDegree_eq_cRk,trdeg_eq_cRk,coe_extendScalars]
set_option synthInstance.maxHeartbeats 80000 in
private theorem tower_aux (h:K ≤ L) :
    Algebra.trdeg F K + K.relDegree L = Algebra.trdeg F L:= by
  rw [relDegree_of_le h,trdeg_add_eq]
  rfl
theorem relDegree_tower (h:K ≤ L) (h':L ≤ M) :
    K.relDegree L + L.relDegree M = K.relDegree M:= by
  rw [relDegree_of_le h,relDegree_of_le (h.trans h')]
  have hr:(extendScalars h).relDegree (extendScalars (h.trans h')) = L.relDegree M:= by
    rw [relDegree_eq_cRk,relDegree_eq_cRk,coe_extendScalars]
    rfl
  rw [← hr]
  exact tower_aux (show extendScalars h ≤ extendScalars (h.trans h') from h')
theorem relDegree_add (K L M:IntermediateField F E) :
    K.relDegree L + (K ⊔ L).relDegree M = K.relDegree (L ⊔ M):= by
  have:= relDegree_tower (show K ≤ K ⊔ L from le_sup_left)
    (show K ⊔ L ≤ K ⊔ L ⊔ M from le_sup_left)
  rwa [relDegree_sup,relDegree_sup,sup_assoc,relDegree_sup] at this
theorem relDegree_triangle (K L M:IntermediateField F E) :
    K.relDegree (L ⊔ M) ≤ K.relDegree L + L.relDegree M:= by
  rw [← relDegree_add]
  exact add_le_add le_rfl (relDegree_anti (le_sup_right.trans (le_acl _)))
theorem relDegree_sup_le (K L M:IntermediateField F E) :
    K.relDegree (L ⊔ M) ≤ K.relDegree L + K.relDegree M:= by
  rw [← relDegree_add]
  exact add_le_add le_rfl (relDegree_anti (le_sup_left.trans (le_acl _)))
theorem le_acl_of_relDegree_le (h:K.relDegree (L ⊔ M) ≤ K.relDegree L)
    (fin:K.relDegree L < ℵ₀):M ≤ (K ⊔ L).acl:= by
  rw [← relDegree_add] at h
  rw [← relDegree_eq_zero]
  refine nonpos_iff_eq_zero.mp ((add_le_add_iff_of_lt_aleph0 fin).mp ?_)
  rwa [zero_add,add_comm]
theorem exists_ai_of_le_cRk (h:#I ≤ (matroid F E).cRk s) :
    ∃ a:I→ E,AlgebraicIndependent F a ∧ ∀ i,a i ∈ s:= by
  obtain ⟨t,ht⟩:= (matroid F E).exists_isBasis s
  rw [← ht.cardinalMk_eq_cRk] at h
  obtain ⟨f⟩:= h
  exact ⟨_,(matroid_indep.mp ht.indep).comp f f.injective,fun i => ht.subset (f i).2⟩
theorem trdeg_adjoin_le (F:Type*) [Field F] [Algebra F E] (a:I→ E) :
    Algebra.trdeg F (adjoin F (range a)) ≤ #I:= by
  rw [trdeg_adjoin_eq_cRk]
  exact ((matroid F E).cRk_le_cardinalMk _).trans mk_range_le
theorem trdeg_adjoin_of_ai (h:AlgebraicIndependent F a) :
    Algebra.trdeg F (adjoin F (range a)) = #I :=
  le_antisymm (trdeg_adjoin_le ..) (by
    rw [trdeg_adjoin_eq_cRk]; exact mk_le_cRk h (mem_range_self))
theorem ai_of_le_trdeg [Finite I] (h:#I ≤ Algebra.trdeg F (adjoin F (range a))) :
    AlgebraicIndependent F a:= by
  rw [trdeg_adjoin_eq_cRk] at h
  obtain ⟨b,hb,hb'⟩:= exists_ai_of_le_cRk h
  choose f hf using hb'
  have he:a ∘ f = b:= funext hf
  subst b
  have hi:= hb.injective.of_comp
  exact (algebraicIndependent_equiv
    (Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩)).mp hb
theorem le_relDegree_iff :
    #I ≤ K.relDegree L ↔ ∃ a:I→ E,AlgebraicIndependent K a ∧ ∀ i,a i ∈ L:= by
  rw [relDegree_eq_cRk]
  exact ⟨exists_ai_of_le_cRk,fun ⟨_,h,hm⟩ => mk_le_cRk h hm⟩
theorem relDegree_adjoinSet_le (K:IntermediateField F E) (a:I→ E) :
    K.relDegree (K.adjoinSet (range a)) ≤ #I:= by
  rw [relDegree_adjoinSet]
  exact trdeg_adjoin_le ..
theorem relDegree_adjoinSet_of_ai (h:AlgebraicIndependent K a) :
    K.relDegree (K.adjoinSet (range a)) = #I:= by
  rw [relDegree_adjoinSet]
  exact trdeg_adjoin_of_ai h
theorem ai_of_le_relDegree [Finite I] (h:#I ≤ K.relDegree (K.adjoinSet (range a))) :
    AlgebraicIndependent K a:= by
  rw [relDegree_adjoinSet] at h
  exact ai_of_le_trdeg h
theorem mk_le_relDegree (ha:AlgebraicIndependent K a)
    (hr:∀ i,a i ∈ (K ⊔ L).acl):#I ≤ K.relDegree L:= by
  rw [← relDegree_sup,← relDegree_acl]
  exact le_relDegree_iff.mpr ⟨a,ha,hr⟩
theorem relDegree_le_mk (h:L ≤ (K.adjoinSet (range a)).acl):K.relDegree L ≤ #I :=
  (relDegree_mono h).trans (by rw [relDegree_acl]; exact relDegree_adjoinSet_le ..)
theorem relDegree_of_basis (ha:AlgebraicIndependent K a)
    (hr:∀ i,a i ∈ (K ⊔ L).acl)
    (hs:L ≤ (K.adjoinSet (range a)).acl):K.relDegree L = #I :=
  le_antisymm (relDegree_le_mk hs) (mk_le_relDegree ha hr)
theorem exists_basis_subset (F:Type*) [Field F] [Algebra F E] (s:Set E) :
    ∃ t ⊆ s,AlgebraicIndependent F ((↑):t→ E) ∧ s ⊆ (adjoin F t).acl:= by
  obtain ⟨t,h⟩:= (matroid F E).exists_isBasis s
  refine ⟨t,h.subset,matroid_indep.mp h.indep,?_⟩
  rw [← matroid_closure]
  exact h.subset_closure
theorem exists_basis_subset' (K:IntermediateField F E) (s:Set E) :
    ∃ t ⊆ s,AlgebraicIndependent K ((↑):t→ E) ∧ s ⊆ (K.adjoinSet t).acl :=
  exists_basis_subset K s
theorem exists_rel_basis (K L:IntermediateField F E) :
    ∃ (I:Type u) (a:I→ E),AlgebraicIndependent K a ∧ (∀ i,a i ∈ L) ∧
      L ≤ (K.adjoinSet (range a)).acl ∧ K.relDegree L = #I:= by
  obtain ⟨t,ht,hi,hs⟩:= exists_basis_subset' K L
  have he:L ≤ (K.adjoinSet (range ((↑):t→ E))).acl:= by rw [Subtype.range_coe]; exact hs
  exact ⟨t,_,hi,fun x => ht x.2,he,relDegree_of_basis hi
    (fun x => (show L ≤ (K ⊔ L).acl from le_sup_right.trans (le_acl _)) (ht x.2)) he⟩
theorem tb_iff {J:Type*} {b:J→ E} :
    IsTranscendenceBasis F b ↔ AlgebraicIndependent F b ∧ (adjoin F (range b)).acl = ⊤:= by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic,
    ← isAlgebraic_adjoin_iff_top]
  refine and_congr_right fun _ => ?_
  rw [eq_top_iff]
  exact ⟨fun h x _ => mem_acl.mpr (h.1 x),fun h => ⟨fun _ => mem_acl.mp (h trivial)⟩⟩
theorem exists_tb_sum {J:Type*} {b:J→ E} (h:AlgebraicIndependent F b) :
    ∃ s:Set E,IsTranscendenceBasis F (Sum.elim b ((↑):s→ E)):= by
  obtain ⟨s,_,hi,hs⟩:= exists_basis_subset' (adjoin F (range b)) univ
  refine ⟨s,tb_iff.mpr ⟨ai_sum_iff.mpr ⟨h,hi⟩,?_⟩⟩
  rw [Set.Sum.elim_range,Subtype.range_coe,adjoin_union,← adjoinSet_eq]
  exact top_unique hs
theorem relDegree_map {B:Type u} [Field B] [Algebra F B]
    (f:E →ₐ[F] B) (K L:IntermediateField F E) :
    (K.map f).relDegree (L.map f) = K.relDegree L:= by
  obtain ⟨I,a,ha,hm,hs,hr⟩:= exists_rel_basis K L
  rw [hr]
  apply relDegree_of_basis ((ai_map_iff f).mpr ha)
  · intro i
    apply le_acl
    exact (show L.map f ≤ _ from le_sup_right) ⟨a i,hm i,rfl⟩
  rw [range_comp,← map_adjoinSet]
  exact (map_mono f hs).trans (map_acl_le ..)
theorem _root_.AlgebraicIndependent.replace_finite [Finite I] {b:I→ E}
    (ha:AlgebraicIndependent F a)
    (h:∀ i,IsAlgebraic (adjoin F (range b)) (a i)) :
    AlgebraicIndependent F b:= by
  apply ai_of_le_trdeg
  rw [← bot_relDegree]
  apply mk_le_relDegree (ai_bot.mpr ha)
  rw [bot_sup_eq]
  exact fun i => mem_acl.mpr (h i)
theorem _root_.AlgebraicIndependent.replace_blocks {b:I→ E}
    (ha:AlgebraicIndependent F a)
    (h:∀ s:Set I,s.Finite→ ∃ t,s ⊆ t ∧ t.Finite ∧
      ∀ i ∈ t,IsAlgebraic (adjoin F (b '' t)) (a i)) :
    AlgebraicIndependent F b:= by
  refine algebraicIndependent_of_finite_type fun s hs => ?_
  obtain ⟨t,ht,hf,hm⟩:= h s hs
  have:= hf.to_subtype
  have hb:AlgebraicIndependent F (fun i:t => b i) :=
    (ha.comp ((↑):t→ I) Subtype.val_injective).replace_finite (by
      rw [← image_eq_range]; exact fun i => hm i i.2)
  exact hb.comp (Set.inclusion ht) (Set.inclusion_injective ht)
theorem _root_.AlgebraicIndependent.replace_singletons {b:I→ E}
    (ha:AlgebraicIndependent F a)
    (h:∀ i,IsAlgebraic F⟮b i⟯ (a i)) :
    AlgebraicIndependent F b :=
  ha.replace_blocks fun s hs => ⟨s,subset_rfl,hs,fun i hi =>
    (h i).mono_base (adjoin.mono _ _ _ (singleton_subset_iff.mpr (mem_image_of_mem _ hi)))⟩
end IntermediateField
end
end
end

-- MumfordTate.L.Tape
section
section
noncomputable section
namespace OAT.MumfordTate.L
open scoped Kronecker
variable {K L X Y:Type}
public def msteps [Semiring K] {V:ℕ→ Type} [∀ i,Fintype (V i)]
    [DecidableEq (V 0)]
    (A:∀ i,Matrix (V (i+1)) (V i) K) :
    ∀ s:ℕ,Matrix (V s) (V 0) K
  | 0 => 1
  | i+1 => A i * msteps A i
public def shiftMatrix [Semiring K] (p q:ℕ) (x:K):Matrix (Fin p) (Fin q) K :=
  Matrix.of fun i j => (j.val.choose i.val:K) * x ^ (j.val - i.val)
public def trim [Ring K] (p q:ℕ) (x:K):Matrix (Fin p) (Fin q) K :=
  shiftMatrix p p (-x) * shiftMatrix p q x
public def conv [Semiring K] (p q:ℕ) (F:Matrix Y X (PowerSeries K)) :
    Matrix (Fin p × Y) (Fin q × X) K :=
  Matrix.of fun i j => if j.1.val ≤ i.1.val
    then PowerSeries.coeff (i.1.val - j.1.val) (F i.2 j.2)
    else 0
public structure Tape (K:Type) where
  depth:ℕ
  size:ℕ→ ℕ
  center:ℕ→ ℕ→ K
namespace Tape
variable (t:Tape K)
public def map (f:K→ L):Tape L :=
  ⟨t.depth,t.size,fun i j => f (t.center i j)⟩
public abbrev len (m j:ℕ):ℕ :=
  Nat.casesOn j m (fun e => (t.size e) * m)
@[simp] theorem len_zero (m:ℕ):t.len m 0 = m:= rfl
theorem len_succ (m j:ℕ):t.len m (j+1) = t.size j * m:= rfl
variable [Ring K]
public def shifts (m i:ℕ) :
    ∀ j:ℕ,Matrix (Fin m) (Fin (t.len m j)) K
  | 0 => (1:Matrix (Fin m) (Fin m) K)
  | j+1 => shifts m i j *
      trim (t.len m j) (t.len m (j+1)) (t.center i j)
public def sandwich [Fintype Y] [DecidableEq Y]
    (m i:ℕ) (F:Matrix Y X (PowerSeries K)) :
    Matrix (Fin m × Y) (Fin m × X) K :=
  ((t.shifts m i t.depth) ⊗ₖ (1:Matrix Y Y K)) *
    conv (t.len m t.depth) m F
public def exec (m stages:ℕ)
    {V:ℕ→ Type} [∀ i,Fintype (V i)] [∀ i,DecidableEq (V i)]
    (F:∀ i,Matrix (V (i+1)) (V i) (PowerSeries K)) :
    Matrix (Fin m × V stages) (Fin m × V 0) K :=
  msteps (V:= fun i => Fin m × V i)
    (fun i => t.sandwich m i (F i)) stages
end Tape
public def layout {I J P Q:Type}
    (A:Matrix (I × X × P) (J × Y × Q) K) :
    Matrix ((I × X) × P) ((J × Y) × Q) K :=
  A.submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
variable {S M:ℕ→ Type} [∀ i,Fintype (S i)] [∀ i,DecidableEq (S i)]
  [∀ i,Fintype (M i)] [∀ i,DecidableEq (M i)]
public abbrev Steps (S M:ℕ→ Type) (K:Type) :=
  ∀ i,Matrix (S (i+1) × M (i+1)) (S i × M i) K
public def Tape.gate [Ring K] (t:Tape K) (m stages:ℕ)
    (F:Steps S M (PowerSeries K)) :
    Matrix ((Fin m × S stages) × M stages) ((Fin m × S 0) × M 0) K :=
  layout (t.exec m stages (V:= fun i => S i × M i) F)
variable [Ring K] [Ring L] (f:K →+* L)
theorem map_msteps {V:ℕ→ Type} [∀ i,Fintype (V i)] [DecidableEq (V 0)]
    (A:∀ i,Matrix (V (i+1)) (V i) K) (s:ℕ) :
    (msteps A s).map f = msteps (fun i => (A i).map f) s:= by
  induction s with
  | zero => rw [msteps,msteps,Matrix.map_one _ (map_zero f) (map_one f)]
  | succ s ih => rw [msteps,msteps,Matrix.map_mul,ih]
theorem map_tensor {U W:Type} (A:Matrix X Y K) (B:Matrix U W K) :
    (A ⊗ₖ B).map f = (A.map f) ⊗ₖ (B.map f):= by
  ext i j
  exact map_mul f _ _
theorem map_conv (p q:ℕ) (F:Matrix Y X (PowerSeries K)) :
    (conv p q F).map f = conv p q (F.map (PowerSeries.map f)):= by
  ext i j
  simp only [conv,Matrix.map_apply,Matrix.of_apply,PowerSeries.coeff_map]
  split
  · rfl
  · exact map_zero f
theorem map_shiftMatrix (p q:ℕ) (x:K) :
    (shiftMatrix p q x).map f = shiftMatrix p q (f x):= by
  ext i j
  simp only [shiftMatrix,Matrix.map_apply,Matrix.of_apply,map_mul,map_pow,map_natCast]
theorem map_trim (p q:ℕ) (x:K) :
    (trim p q x).map f = trim p q (f x):= by
  rw [trim,trim,Matrix.map_mul,map_shiftMatrix,map_shiftMatrix,map_neg]
namespace Tape
variable (t:Tape K)
theorem map_shifts (m i j:ℕ) :
    (t.shifts m i j).map f = (t.map f).shifts m i j:= by
  induction j with
  | zero =>
    rw [shifts,shifts]
    exact Matrix.map_one f (map_zero f) (map_one f)
  | succ j ih =>
    rw [shifts,shifts,Matrix.map_mul,ih,map_trim]
    rfl
theorem map_sandwich [Fintype Y] [DecidableEq Y]
    (m i:ℕ) (F:Matrix Y X (PowerSeries K)) :
    (t.sandwich m i F).map f =
      (t.map f).sandwich m i (F.map (PowerSeries.map f)):= by
  rw [sandwich,sandwich,Matrix.map_mul,map_tensor,
    Matrix.map_one f (map_zero f) (map_one f),map_shifts,map_conv]
  rfl
theorem map_exec (m stages:ℕ)
    {V:ℕ→ Type} [∀ i,Fintype (V i)] [∀ i,DecidableEq (V i)]
    (F:∀ i,Matrix (V (i+1)) (V i) (PowerSeries K)) :
    (t.exec m stages F).map f =
      (t.map f).exec m stages (fun i => (F i).map (PowerSeries.map f)):= by
  simp only [exec,map_msteps,map_sandwich]
theorem map_gate (m stages:ℕ)
    (F:Steps S M (PowerSeries K)) :
    (t.gate m stages F).map f =
      (t.map f).gate m stages (fun i => (F i).map (PowerSeries.map f)) :=
  congrArg layout (t.map_exec f m stages (V:= fun i => S i × M i) F)
end Tape
end OAT.MumfordTate.L
end
end
end

-- Shared.KroneckerRank
section
section
namespace OAT.MatrixApprox
open scoped Kronecker
theorem rank_kronecker {K m n p q:Type*} [Field K]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A:Matrix m n K) (B:Matrix p q K) :
    (A ⊗ₖ B).rank = A.rank * B.rank:= by
  classical
  let bm:= Pi.basisFun K m
  let bn:= Pi.basisFun K n
  let bp:= Pi.basisFun K p
  let bq:= Pi.basisFun K q
  rw [(A ⊗ₖ B).rank_eq_finrank_range_toLin (bm.tensorProduct bp) (bn.tensorProduct bq),
    Matrix.toLin_kronecker,A.rank_eq_finrank_range_toLin bm bn,
    B.rank_eq_finrank_range_toLin bp bq,TensorProduct.range_map,← TensorProduct.range_mapIncl,
    LinearMap.finrank_range_of_inj (Module.Flat.tensorProduct_mapIncl_injective_of_right _ _),
    Module.finrank_tensorProduct]
end OAT.MatrixApprox
end
end

-- Torsion.ZHat
section
section
noncomputable section
namespace OAT
public instance zhatFact (p:Nat.Primes):Fact p.val.Prime:= ⟨p.2⟩
public abbrev ZHat:= ∀ p:Nat.Primes,ℤ_[p.val]
public abbrev QZ:= AddCircle (1:ℚ)
namespace ZHat
open Function Topology Filter
public def proj (p:Nat.Primes):ZHat →+* ℤ_[p.val] :=
  Pi.evalRingHom _ _
@[simp] lemma proj_apply (p:Nat.Primes) (x:ZHat):proj p x = x p:= rfl
lemma continuous_proj (p:Nat.Primes):Continuous (proj p) :=
  continuous_apply p
lemma surjective_proj (p:Nat.Primes):Surjective (proj p):= by
  classical
  exact fun x => ⟨Pi.single p x,by simp⟩
lemma dvd_iff {x y:ZHat}:x ∣ y ↔ ∀ p,x p ∣ y p:= by
  refine ⟨fun h p => map_dvd (proj p) h,fun h => ?_⟩
  choose z hz using h
  exact ⟨z,funext hz⟩
lemma prime_pow_dvd (p:Nat.Primes) (k:ℕ) {x:ZHat} :
    (p.val:ZHat) ^ k ∣ x ↔ (p.val:ℤ_[p.val]) ^ k ∣ x p:= by
  simp only [dvd_iff,Pi.pow_apply,Pi.natCast_apply]
  refine ⟨fun h => h p,fun h q => ?_⟩
  rcases eq_or_ne q p with (rfl | hp)
  · exact h
  · have hunit:IsUnit (p.val:ℤ_[q.val]):= by
      rw [PadicInt.isUnit_iff,PadicInt.norm_natCast_eq_one_iff,Nat.coprime_primes q.2 p.2]
      exact fun e => hp (Subtype.ext e)
    exact (hunit.pow k).dvd
public instance:CharZero ZHat:= by
  let p:Nat.Primes:= ⟨2,Nat.prime_two⟩
  constructor
  intro m n h
  simpa using congrArg (proj p) h
lemma exists_mod (m:ℕ) (h:m ≠ 0) :
    ∃ f:ZHat →+* ZMod m,∀ x,f x = 0→ (m:ZHat) ∣ x:= by
  induction m using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow p k hp =>
    let q:Nat.Primes:= ⟨p,hp⟩
    have:Fact p.Prime:= ⟨hp⟩
    change ∃ f:ZHat →+* ZMod (q.val ^ k),_
    refine ⟨(PadicInt.toZModPow k).comp (proj q),fun x hx => ?_⟩
    rw [Nat.cast_pow,prime_pow_dvd q]
    rwa [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker]
  | coprime a b ha hb hc ia ib =>
    obtain ⟨f,hf⟩:= ia (by omega)
    obtain ⟨g,hg⟩:= ib (by omega)
    let e:= (ZMod.chineseRemainder hc).symm
    refine ⟨e.toRingHom.comp (f.prod g),fun x hx => ?_⟩
    obtain ⟨h₁,h₂⟩:= Prod.ext_iff.mp (e.map_eq_zero_iff.mp hx)
    have hab:IsCoprime (a:ZHat) (b:ZHat):= by
      simpa using hc.isCoprime.map (Int.castRingHom ZHat)
    rw [Nat.cast_mul]
    exact hab.mul_dvd (hf x h₁) (hg x h₂)
public def mod (m:ℕ) [NeZero m]:ZHat →+* ZMod m :=
  (exists_mod m (NeZero.ne _)).choose
section Mod
variable (m:ℕ) [NeZero m]
lemma mod_eq_zero (x:ZHat) :
    mod m x = 0 ↔ (m:ZHat) ∣ x:= by
  refine ⟨(exists_mod m (NeZero.ne _)).choose_spec _,?_⟩
  rintro ⟨y,rfl⟩
  simp
lemma mod_eq (x y:ZHat) :
    mod m x = mod m y ↔ (m:ZHat) ∣ x - y:= by
  rw [← sub_eq_zero,← map_sub,mod_eq_zero]
lemma dvd_sub_mod_val (x:ZHat):(m:ZHat) ∣ x - (mod m x).val:= by
  rw [← mod_eq]
  simp
lemma ker_mod:RingHom.ker (mod m) = Ideal.span {(m:ZHat)}:= by
  ext x
  rw [RingHom.mem_ker,Ideal.mem_span_singleton,mod_eq_zero]
lemma surjective_mod:Surjective (mod m) :=
  ZMod.ringHom_surjective _
lemma eq_mod (f:ZHat →+* ZMod m):f = mod m:= by
  ext x
  simpa [sub_eq_zero] using map_dvd f (dvd_sub_mod_val m x)
lemma continuous_mod:Continuous (mod m):= by
  refine continuous_iff_isClosed.mpr (fun s _ => ?_)
  rw [show mod m ⁻¹' s = ⋃ i ∈ s,{x | mod m x = i} by ext; simp]
  refine s.toFinite.isClosed_biUnion (fun i _ => ?_)
  obtain ⟨y,rfl⟩:= surjective_mod m i
  let f (z:ZHat):= (m:ZHat) * z + y
  rw [show {x | mod m x = mod m y} = Set.range f by
    ext x
    simp only [Set.mem_ofPred_eq,mod_eq,dvd_def,sub_eq_iff_eq_add,Set.mem_range,f]
    exact exists_congr fun _ => eq_comm]
  exact (isCompact_range (by unfold f; fun_prop)).isClosed
end Mod
lemma cast_mod {m n:ℕ} [NeZero m] [NeZero n] (h:m ∣ n) (x:ZHat) :
    (mod n x).cast = mod m x:= by
  exact DFunLike.congr_fun (eq_mod _ ((ZMod.castHom h (ZMod m)).comp (mod n))) _
lemma mod_eq_of_dvd {m n:ℕ} [NeZero m] [NeZero n] (h:m ∣ n) {x y:ZHat}
    (e:mod n x = mod n y):mod m x = mod m y:= by
  rw [← cast_mod h x,← cast_mod h y,e]
lemma mod_prime_pow (p:Nat.Primes) (k:ℕ) (x:ZHat) :
    mod (p.val ^ k) x = PadicInt.toZModPow k (x p) :=
  DFunLike.congr_fun (eq_mod _ ((PadicInt.toZModPow k).comp (proj p))).symm _
lemma mod_prime (p:Nat.Primes) (x:ZHat) :
    mod p.val x = PadicInt.toZMod (x p) :=
  DFunLike.congr_fun (eq_mod _ (PadicInt.toZMod.comp (proj p))).symm _
lemma eq_of_mod {x y:ZHat} (h:∀ m:ℕ,[NeZero m]→ mod m x = mod m y) :
    x = y:= by
  funext p
  refine PadicInt.ext_of_toZModPow.mp (fun k => ?_)
  rw [← mod_prime_pow,← mod_prime_pow,h]
lemma exists_all_pnat {X:Type*} [TopologicalSpace X] [CompactSpace X]
    (s:ℕ+→ Set X) (hc:∀ m,IsClosed (s m)) (hne:∀ m,(s m).Nonempty)
    (hd:∀ (m n:ℕ+),m.val ∣ n.val→ s n ⊆ s m) :
    ∃ x,∀ m,x ∈ s m:= by
  simp only [← Set.mem_iInter]
  refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed s ?_ hne
    (fun m => (hc m).isCompact) hc
  intro m n
  exact ⟨m*n,hd _ _ (dvd_mul_right m.val n.val),hd _ _ (dvd_mul_left n.val m.val)⟩
lemma exists_of_compatible (f:∀ m:ℕ+,ZMod m)
    (h:∀ m n:ℕ+,m.val ∣ n.val→ (f n).cast = f m) :
    ∃ x,∀ m:ℕ+,mod m x = f m:= by
  apply exists_all_pnat (fun m => {x | mod m x = f m}) (fun m =>
    isClosed_eq (continuous_mod _) continuous_const) (fun m => surjective_mod _ _)
  intro m n d x hx
  change mod m x = f m
  rw [← cast_mod d,show mod n x = f n from hx,h _ _ d]
public def lift (f:∀ m:ℕ+,ZMod m)
    (h:∀ m n:ℕ+,m.val ∣ n.val→ (f n).cast = f m):ZHat :=
  (exists_of_compatible f h).choose
@[simp]
lemma mod_lift (f:∀ m:ℕ+,ZMod m)
    (h:∀ m n:ℕ+,m.val ∣ n.val→ (f n).cast = f m)
    (m:ℕ+):mod m (lift f h) = f m :=
  (exists_of_compatible f h).choose_spec m
lemma hasBasis_mod (x:ZHat) :
    (𝓝 x).HasBasis (fun _:ℕ+ => True) (fun m => {y | mod m y = mod m x}):= by
  constructor
  intro s
  simp only [true_and]
  constructor
  · intro hs
    obtain ⟨u,hus,hu,hx⟩:= mem_nhds_iff.mp hs
    by_contra! h
    let t (m:ℕ+):= {y | mod m y = mod m x} ∩ uᶜ
    have hc m:IsClosed (t m) :=
      (isClosed_eq (continuous_mod _) continuous_const).inter hu.isClosed_compl
    have hn m:(t m).Nonempty:= by
      obtain ⟨y,h₁,h₂⟩:= Set.not_subset.mp (h m)
      exact ⟨y,h₁,fun hy => h₂ (hus hy)⟩
    obtain ⟨y,hy⟩:= exists_all_pnat t hc hn
      (fun _ _ d _ hz => ⟨mod_eq_of_dvd d hz.1,hz.2⟩)
    have he:y = x:= eq_of_mod (fun m _ => (hy ⟨m,NeZero.pos _⟩).1)
    subst y
    exact (hy 1).2 hx
  · rintro ⟨m,hm⟩
    exact mem_of_superset ((continuous_mod (m:ℕ)).continuousAt
      (show {mod m x} ∈ 𝓝 _ from (isOpen_discrete _).mem_nhds rfl)) hm
lemma tendsto_iff {X:Type*} {l:Filter X} {f:X→ ZHat} {x:ZHat} :
    Tendsto f l (𝓝 x) ↔ ∀ m:ℕ+,∀ᶠ i in l,mod m (f i) = mod m x:= by
  simp only [(hasBasis_mod x).tendsto_right_iff,true_implies,Set.mem_ofPred_eq]
lemma continuous_iff {X:Type*} [TopologicalSpace X] {f:X→ ZHat} :
    Continuous f ↔ ∀ m:ℕ+,Continuous (mod m ∘ f):= by
  refine ⟨fun h m => (continuous_mod _).comp h,fun h => ?_⟩
  exact continuous_iff_continuousAt.mpr (fun x => tendsto_iff.mpr (fun m =>
    (h m).continuousAt (show {mod m (f x)} ∈ 𝓝 _ from (isOpen_discrete _).mem_nhds rfl)))
lemma denseRange_natCast:DenseRange (Nat.cast:ℕ→ ZHat):= by
  intro x
  refine mem_closure_iff_nhds.mpr (fun t ht => ?_)
  obtain ⟨m,_,hm⟩:= (hasBasis_mod x).mem_iff.mp ht
  exact ⟨(mod m x).val,hm (by simp),(mod m x).val,rfl⟩
lemma denseRange_intCast:DenseRange (Int.cast:ℤ→ ZHat):= by
  intro x
  refine closure_mono ?_ (denseRange_natCast x)
  rintro _ ⟨n,rfl⟩
  exact ⟨(n:ℤ),by simp⟩
end ZHat
end OAT
end
end
end

-- Arith.AlgHeight.Int
section
section
noncomputable section
namespace OAT.Arith
open Real NumberField
variable {ι:Type*}
private theorem logHeight_intCast {F:Type*} [Field F] [NumberField F]
    (x:ι→ ℤ) (i:ι) (hi:x i = 1) :
    Height.logHeight (fun j => (x j:F)) =
      Module.finrank ℚ F * log (⨆ j,‖x j‖):= by
  have hx:(fun j => (x j:F)) ≠ 0:= by intro h; simpa [hi] using congrFun h i
  have:Nonempty ι:= ⟨i⟩
  have hna (v:FinitePlace F):(⨆ j,v (x j:F)) = 1:= by
    have hv:IsNonarchimedean (v ·):= FinitePlace.add_le v
    have hb (j:ι):v (x j:F) ≤ 1:= hv.apply_intCast_le_one
    refine le_antisymm (ciSup_le hb) ?_
    have H:BddAbove (Set.range (fun j => v (x j:F))) :=
      ⟨1,by rintro _ ⟨j,rfl⟩; exact hb j⟩
    simpa [hi] using le_ciSup H i
  rw [Height.logHeight_eq_log_mulHeight,NumberField.mulHeight_eq hx]
  rw [finprod_eq_one_of_forall_eq_one hna,mul_one]
  simp only [InfinitePlace.map_intCast,Finset.prod_pow_eq_pow_sum,
    InfinitePlace.sum_mult_eq,Real.log_pow]
variable (K:Type*) [Field K] [CharZero K]
private lemma adjoin_intCast (x:ι→ ℤ) :
    IntermediateField.adjoin ℚ (Set.range fun j => (x j:K)) = ⊥:= by
  rw [eq_bot_iff,IntermediateField.adjoin_le_iff]
  rintro _ ⟨j,rfl⟩
  exact IntermediateField.intCast_mem _ _
theorem jointDegree_intCast (x:ι→ ℤ):jointDegree (fun j => (x j:K)) = 1:= by
  rw [jointDegree,adjoin_intCast,IntermediateField.finrank_bot]
theorem projectiveHeight_intCast_of_one {x:ι→ ℤ} (hx:(Set.range x).Finite)
    (i:ι) (hi:x i = 1) :
    projectiveHeight (fun j => (x j:K)) = log (⨆ j,‖x j‖):= by
  let F:= IntermediateField.adjoin ℚ (Set.range fun j => (x j:K))
  have fd:FiniteDimensional ℚ F:= by unfold F; rw [adjoin_intCast]; infer_instance
  have:NumberField F:= @NumberField.mk _ _ _ fd
  rw [projectiveHeight]
  have hx':(Set.range fun j => (x j:K)).Finite:= by
    simpa [← Set.range_comp] using! hx.image (Int.cast:ℤ→ K)
  rw [dif_pos ⟨hx',this⟩,jointDegree_intCast]
  change Height.logHeight (fun j => (x j:F)) / _ = _
  have hf:Module.finrank ℚ F = 1:= jointDegree_intCast K x
  rw [logHeight_intCast x i hi,hf,Nat.cast_one,div_one,one_mul]
theorem affineHeight_intCast {x:ι→ ℤ} (hx:(Set.range x).Finite) :
    affineHeight (fun i => (x i:K)) = log (max 1 (⨆ i,‖x i‖)):= by
  let y (i:Option ι):= i.elim 1 x
  have hy:(Set.range y).Finite :=
    (hx.insert 1).subset (by rintro _ ⟨(_|i),rfl⟩; exact .inl rfl; exact .inr ⟨_,rfl⟩)
  rw [affineHeight,show (fun i:Option ι => i.elim 1 (fun j => (x j:K))) =
    (fun i => (y i:K)) by ext (_|i) <;> simp [y]]
  rw [projectiveHeight_intCast_of_one K hy none rfl]
  congr 1
  have hx':BddAbove (Set.range fun i => ‖x i‖):= by
    simpa only [← Set.range_comp] using! (hx.image norm).bddAbove
  have hy':BddAbove (Set.range fun i => ‖y i‖):= by
    simpa only [← Set.range_comp] using! (hy.image norm).bddAbove
  have h1:(1:ℝ) ≤ ⨆ i,‖y i‖:= by simpa [y] using le_ciSup hy' none
  refine le_antisymm (ciSup_le ?_)
    (max_le h1 (Real.iSup_le (fun i => le_ciSup hy' (some i)) (zero_le_one.trans h1)))
  rintro (_|i)
  · simp [y]
  exact (le_ciSup hx' i).trans (le_max_right ..)
theorem affineHeight_intCast_le {x:ι→ ℤ} {H:ℝ} (hH:0 ≤ H)
    (hx:∀ i,‖x i‖ ≤ exp H):affineHeight (fun i => (x i:K)) ≤ H:= by
  have hf:(Set.range x).Finite :=
    (isCompact_closedBall (0:ℤ) (exp H)).finite_of_discrete.subset (by
      rintro _ ⟨i,rfl⟩; simpa using hx i)
  rw [affineHeight_intCast K hf,Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hH) (Real.iSup_le hx (exp_pos _).le)
theorem height_intCast (x:ℤ) :
    height (x:K) = log (max 1 ‖x‖):= by
  simpa [height] using affineHeight_intCast K (Set.finite_range (fun _:Unit => x))
end OAT.Arith
end
end
end

-- Fields.Automorphism
section
section
noncomputable section
open Function Set IntermediateField Cardinal
universe u v
namespace OAT.Fields
variable {F:Type*} {E:Type u} {D:Type v} [Field F] [Field E] [Field D]
  [Algebra F E] [Algebra F D]
  {I:Type*} {a:I→ E} {b:I→ D}
  {K:IntermediateField F E}
theorem exists_adjoin_equiv (ha:AlgebraicIndependent F a)
    (hb:AlgebraicIndependent F b) :
    ∃ e:adjoin F (range a) ≃ₐ[F] adjoin F (range b),
      ∀ i,(e ⟨a i,subset_adjoin _ _ (mem_range_self _)⟩:D) = b i:= by
  refine ⟨ha.aevalEquivField.symm.trans hb.aevalEquivField,fun i => ?_⟩
  let p:MvPolynomial I F:= MvPolynomial.X i
  have h:ha.aevalEquivField (algebraMap _ _ p) =
      ⟨a i,subset_adjoin _ _ (mem_range_self _)⟩ :=
    Subtype.ext (by rw [ha.aevalEquivField_algebraMap_apply_coe]; exact MvPolynomial.aeval_X ..)
  rw [← h,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply,
    hb.aevalEquivField_algebraMap_apply_coe]
  exact MvPolynomial.aeval_X ..
theorem exists_algHom_tb [IsAlgClosed D] (ha:IsTranscendenceBasis F a)
    (hb:AlgebraicIndependent F b) :
    ∃ f:E →ₐ[F] D,∀ i,f (a i) = b i:= by
  obtain ⟨e,he⟩:= exists_adjoin_equiv ha.1 hb
  have:= ha.isAlgebraic_field
  obtain ⟨f,hf⟩:= IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E:= E)
    ((adjoin F (range b)).val.comp e.toAlgHom)
  refine ⟨f,fun i => ?_⟩
  have h:= DFunLike.congr_fun hf ⟨a i,subset_adjoin _ _ (mem_range_self _)⟩
  exact h.trans (he i)
theorem exists_equiv_tb [IsAlgClosed E] [IsAlgClosed D] (ha:IsTranscendenceBasis F a)
    (hb:IsTranscendenceBasis F b) :
    ∃ e:E ≃ₐ[F] D,∀ i,e (a i) = b i:= by
  obtain ⟨f,hf⟩:= exists_algHom_tb ha hb.1
  have:IsAlgClosed f.fieldRange:= isAlgClosed_transfer f.equivFieldRange.toRingEquiv
  have hr:adjoin F (range b) ≤ f.fieldRange :=
    adjoin_le_iff.mpr (range_subset_iff.mpr fun i => ⟨_,hf i⟩)
  replace hr:= acl_mono hr
  rw [(tb_iff.mp hb).2,acl_eq_self] at hr
  have hs:Surjective f:= fun y => hr (show y ∈ (⊤:IntermediateField F D) from trivial)
  exact ⟨AlgEquiv.ofBijective f ⟨f.injective,hs⟩,hf⟩
theorem equiv_trdeg [IsAlgClosed E] [IsAlgClosed D]
    (h:Cardinal.lift.{v} (Algebra.trdeg F E) = Cardinal.lift.{u} (Algebra.trdeg F D)) :
    Nonempty (E ≃ₐ[F] D):= by
  obtain ⟨s,hs⟩:= exists_isTranscendenceBasis F E
  obtain ⟨t,ht⟩:= exists_isTranscendenceBasis F D
  rw [← hs.cardinalMk_eq_trdeg,← ht.cardinalMk_eq_trdeg] at h
  obtain ⟨e⟩:= Cardinal.lift_mk_eq'.mp h
  obtain ⟨f,_⟩:= exists_equiv_tb hs ((isTranscendenceBasis_equiv e).mpr ht)
  exact ⟨f⟩
theorem algHom_trdeg [IsAlgClosed D]
    (h:Cardinal.lift.{v} (Algebra.trdeg F E) ≤ Cardinal.lift.{u} (Algebra.trdeg F D)) :
    Nonempty (E →ₐ[F] D):= by
  obtain ⟨s,hs⟩:= exists_isTranscendenceBasis F E
  obtain ⟨t,ht⟩:= exists_isTranscendenceBasis F D
  rw [← hs.cardinalMk_eq_trdeg,← ht.cardinalMk_eq_trdeg] at h
  obtain ⟨e⟩:= Cardinal.lift_mk_le'.mp h
  obtain ⟨f,_⟩:= exists_algHom_tb hs (ht.1.comp e e.injective)
  exact ⟨f⟩
private theorem cancel_small {x y z t:Cardinal.{u}} (h₁:x + y = t) (h₂:x + z = t)
    (h:x < ℵ₀ ∨ x < t):y = z:= by
  rcases lt_or_ge x ℵ₀ with hf | hi
  · rw [add_comm] at h₁ h₂
    exact (add_le_add_iff_of_lt_aleph0 hf |>.mp (h₁.trans h₂.symm).le).antisymm
      (add_le_add_iff_of_lt_aleph0 hf |>.mp (h₂.trans h₁.symm).le)
  have hx:= h.resolve_left hi.not_gt
  have hi':= hi.trans hx.le
  have eq {w:Cardinal} (hw:x + w = t):w = t :=
    (le_add_self.trans_eq hw).antisymm (not_lt.mp fun hw' =>
      (add_lt_of_lt hi' hx hw').ne hw)
  exact (eq h₁).trans (eq h₂).symm
variable [IsAlgClosed E]
theorem exists_extend_equiv {B:Type u} [Field B] [Algebra F B] [IsAlgClosed B]
    (f:K →ₐ[F] B)
    (h:Algebra.trdeg F K < ℵ₀ ∨ Algebra.trdeg F K < Algebra.trdeg F E)
    (he:Algebra.trdeg F E = Algebra.trdeg F B) :
    ∃ σ:E ≃ₐ[F] B,∀ x:K,σ x = f x:= by
  let:= f.toRingHom.toAlgebra
  have:IsScalarTower F K B:= .of_algebraMap_eq (fun x => (f.commutes x).symm)
  have hd:Algebra.trdeg K E = Algebra.trdeg K B :=
    cancel_small (trdeg_add_eq F K) ((trdeg_add_eq F K).trans he.symm) h
  obtain ⟨e⟩:Nonempty (E ≃ₐ[K] B):= equiv_trdeg (by simpa)
  exact ⟨e.restrictScalars F,fun x => e.commutes x⟩
theorem exists_extend (f:K →ₐ[F] E)
    (h:Algebra.trdeg F K < ℵ₀ ∨ Algebra.trdeg F K < Algebra.trdeg F E) :
    ∃ σ:E ≃ₐ[F] E,∀ x:K,σ x = f x :=
  exists_extend_equiv f h rfl
theorem exists_extend_adjoin {s:Set E} (h:s.Finite) (f:adjoin F s →ₐ[F] E) :
    ∃ σ:E ≃ₐ[F] E,∀ x:adjoin F s,σ x = f x:= by
  apply exists_extend f
  left
  rw [trdeg_adjoin_eq_cRk]
  exact (Matroid.cRk_le_cardinalMk _ _).trans_lt (mk_lt_aleph0_iff.mpr h.to_subtype)
theorem exists_auto_ai [Finite I] {a':I→ E}
    (ha:AlgebraicIndependent F a) (ha':AlgebraicIndependent F a') :
    ∃ σ:E ≃ₐ[F] E,∀ i,σ (a i) = a' i:= by
  obtain ⟨e,he⟩:= exists_adjoin_equiv ha ha'
  obtain ⟨σ,hσ⟩:= exists_extend_adjoin (finite_range a)
    ((adjoin F (range a')).val.comp e.toAlgHom)
  exact ⟨σ,fun i => (hσ ⟨a i,subset_adjoin _ _ (mem_range_self _)⟩).trans (he i)⟩
theorem exists_auto_transcendental {x y:E} (hx:Transcendental F x)
    (hy:Transcendental F y) :
    ∃ σ:E ≃ₐ[F] E,σ x = y:= by
  obtain ⟨σ,hσ⟩:= exists_auto_ai (algebraicIndependent_iff_transcendental.mpr hx)
    (algebraicIndependent_iff_transcendental.mpr hy)
  exact ⟨σ,hσ 0⟩
variable (F)
theorem fixed_iff [CharZero F] (x:E) :
    (∀ σ:E ≃ₐ[F] E,σ x = x) ↔ x ∈ (⊥:IntermediateField F E):= by
  refine ⟨fun h => ?_,?_⟩
  · have ha:IsAlgebraic F x:= by
      by_contra hx
      have hy:Transcendental F (x + 1) :=
        fun h' => hx (by simpa using h'.sub isAlgebraic_one)
      obtain ⟨σ,hσ⟩:= exists_auto_transcendental hx hy
      have:= hσ.symm.trans (h σ)
      simp at this
    have huniq (f:F⟮x⟯ →ₐ[F] E):f = F⟮x⟯.val:= by
      obtain ⟨σ,hσ⟩:= exists_extend_adjoin (finite_singleton x) f
      apply adjoin_algHom_ext
      intro y hy
      obtain rfl:y = x:= hy
      exact (hσ ⟨y,mem_adjoin_simple_self _ _⟩).symm.trans (h σ)
    have:Unique (F⟮x⟯ →ₐ[F] E):= ⟨⟨_⟩,huniq⟩
    have he:F⟮x⟯ = ⊥:= by
      rw [← IntermediateField.finrank_eq_one_iff,adjoin.finrank ha.isIntegral,
        ← card_algHom_adjoin_integral (K:= E) F ha.isIntegral
          (minpoly.irreducible ha.isIntegral).separable (IsAlgClosed.splits _)]
      exact Nat.card_unique
    exact he ▸ mem_adjoin_simple_self F x
  · rintro ⟨y,rfl⟩ σ
    exact σ.commutes y
variable {F}
theorem fixed_iff_mem [CharZero E] (K:IntermediateField F E) (x:E) :
    (∀ σ:E ≃ₐ[K] E,σ x = x) ↔ x ∈ K:= by
  rw [fixed_iff]
  exact ⟨fun ⟨y,hy⟩ => hy ▸ y.2,fun h => ⟨⟨x,h⟩,rfl⟩⟩
theorem exists_auto_eqOn (f:E →ₐ[F] E) {s:Set E} (h:s.Finite) :
    ∃ σ:E ≃ₐ[F] E,EqOn σ f s:= by
  obtain ⟨σ,hσ⟩:= exists_extend_adjoin h (f.comp (adjoin F s).val)
  exact ⟨σ,fun _ hx => hσ ⟨_,subset_adjoin _ _ hx⟩⟩
theorem isAlgebraic_of_countable_orbit [Uncountable E] (x:E)
    (h:(range fun σ:E ≃ₐ[F] E => σ x).Countable) :
    IsAlgebraic F x:= by
  by_contra hx
  let s:= range fun σ:E ≃ₐ[F] E => σ x
  have hcover:Set.univ ⊆ s ∪ ((· - x) '' s):= by
    intro y _
    by_cases hy:IsAlgebraic F y
    · right
      exact ⟨y + x,exists_auto_transcendental hx
        (fun ha => hx (by simpa using ha.sub hy)),add_sub_cancel_right ..⟩
    · left
      exact exists_auto_transcendental hx hy
  exact not_countable_univ ((h.union (h.image _)).mono hcover)
end OAT.Fields
end
end
end

-- Groups.RSys.Block
section
section
noncomputable section
namespace OAT.Groups
open Matrix
variable {ι:Type*} {d:ι→ Type*}
variable [DecidableEq ι] [Fintype ι] [∀ i,DecidableEq (d i)] [∀ i,Fintype (d i)]
variable {R S:Type*} [CommRing R] [CommRing S]
public def glBlock:(∀ i,GL (d i) R) →* GL (Σ i,d i) R :=
  MonoidHom.toHomUnits
    { toFun:= fun x => blockDiagonal' fun i => (x i).val
      map_one':= blockDiagonal'_one
      map_mul':= fun _ _ => blockDiagonal'_mul _ _ }
@[simp]
lemma glBlock_val (x:∀ i,GL (d i) R) :
    (glBlock x).val = blockDiagonal' fun i => (x i).val:= rfl
@[simp]
lemma glBlock_inv_val (x:∀ i,GL (d i) R) :
    ((glBlock x)⁻¹).val = blockDiagonal' fun i => (x i)⁻¹.val:= rfl
lemma glBlock_injective:Function.Injective (glBlock (d:= d) (R:= R)):= by
  intro x y h
  rw [Units.ext_iff,glBlock_val,glBlock_val,blockDiagonal'_inj] at h
  exact funext fun i => Units.ext (congrFun h i)
lemma map_glBlock (σ:R →+* S) (x:∀ i,GL (d i) R) :
    GeneralLinearGroup.map σ (glBlock x) =
      glBlock (fun i => GeneralLinearGroup.map σ (x i)) :=
  Units.ext (blockDiagonal'_map (fun i => (x i).val) σ (map_zero σ))
section Continuous
variable {m n:Type*} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable [TopologicalSpace R]
lemma continuous_glBlock :
    Continuous (glBlock (d:= d) (R:= R)) :=
  Units.continuous_iff.mpr
    ⟨(continuous_pi fun i => Units.continuous_val.comp (continuous_apply i)).matrix_blockDiagonal',
     (continuous_pi fun i => Units.continuous_coe_inv.comp (continuous_apply i)).matrix_blockDiagonal'⟩
lemma continuous_glSum :
    Continuous (glSum (m:= m) (n:= n) (R:= R)) :=
  Units.continuous_iff.mpr
    ⟨(Units.continuous_val.comp continuous_fst).matrix_fromBlocks
      continuous_const continuous_const (Units.continuous_val.comp continuous_snd),
     (Units.continuous_coe_inv.comp continuous_fst).matrix_fromBlocks
      continuous_const continuous_const (Units.continuous_coe_inv.comp continuous_snd)⟩
lemma continuous_glReindex (e:m ≃ n) :
    Continuous (glReindex (R:= R) e) :=
  Units.continuous_iff.mpr
    ⟨Units.continuous_val.matrix_reindex _ _,Units.continuous_coe_inv.matrix_reindex _ _⟩
lemma continuous_glDual :
    Continuous (glDual (n:= n) (R:= R)) :=
  Units.continuous_iff.mpr
    ⟨Units.continuous_coe_inv.matrix_transpose,Units.continuous_val.matrix_transpose⟩
lemma continuous_glTens [ContinuousMul R] :
    Continuous (glTens (m:= m) (n:= n) (R:= R)) :=
  Units.continuous_iff.mpr
    ⟨continuous_matrix fun i j =>
      ((Units.continuous_val.comp continuous_fst).matrix_elem i.1 j.1).mul
        ((Units.continuous_val.comp continuous_snd).matrix_elem i.2 j.2),
     continuous_matrix fun i j =>
      ((Units.continuous_coe_inv.comp continuous_fst).matrix_elem i.1 j.1).mul
        ((Units.continuous_coe_inv.comp continuous_snd).matrix_elem i.2 j.2)⟩
end Continuous
section Split
public def blockSplit (d:ι→ Type*) (i:ι) :
    (Σ j:ι,d j) ≃ d i ⊕ (Σ j:{j // j ≠ i},d j) where
  toFun
    | ⟨j,k⟩ => if h:j = i then .inl (h ▸ k) else .inr ⟨⟨j,h⟩,k⟩
  invFun:= Sum.elim (fun k => ⟨i,k⟩) (fun ⟨j,k⟩ => ⟨j,k⟩)
  left_inv:= by
    rintro ⟨j,k⟩
    dsimp
    split_ifs with h
    · subst j; rfl
    · rfl
  right_inv:= by
    rintro (k | ⟨⟨j,h⟩,k⟩) <;> simp_all
lemma glBlock_split (x:∀ i,GL (d i) R) (i:ι) :
    glReindex (blockSplit d i) (glBlock x) =
      glSum (x i,glBlock (fun j:{j // j ≠ i} => x j)):= by
  apply Units.ext
  apply Matrix.ext
  rintro (k | ⟨j,k⟩) (l | ⟨j',l⟩)
  · exact blockDiagonal'_apply_eq (fun j => (x j).val) _ _ _
  · exact blockDiagonal'_apply_ne (fun j => (x j).val) _ _ j'.2.symm
  · exact blockDiagonal'_apply_ne (fun j => (x j).val) _ _ j.2
  · change blockDiagonal' (fun a => (x a).val) ⟨j,k⟩ ⟨j',l⟩ =
      blockDiagonal' (fun a:{j // j ≠ i} => (x a).val) ⟨j,k⟩ ⟨j',l⟩
    rcases eq_or_ne j j' with h|h
    · subst j'
      rw [blockDiagonal'_apply_eq,blockDiagonal'_apply_eq]
    · rw [blockDiagonal'_apply_ne _ _ _ (fun e => h (Subtype.ext e)),
          blockDiagonal'_apply_ne _ _ _ h]
end Split
section Copies
variable (J:Type*) [DecidableEq J] [Fintype J]
public def glCopies:GL ι R →* GL (J × ι) R :=
  glTens.comp (MonoidHom.inr _ _)
lemma glCopies_val (x:GL ι R) :
    (glCopies J x).val = kronecker 1 x.val:= rfl
lemma glCopies_val_apply (x:GL ι R) (ij kl:J × ι) :
    (glCopies J x).val ij kl = if ij.1 = kl.1 then x.val ij.2 kl.2 else 0:= by
  simp [glCopies_val,one_apply]
lemma map_glCopies (σ:R →+* S) (x:GL ι R) :
    GeneralLinearGroup.map σ (glCopies J x) =
      glCopies J (GeneralLinearGroup.map σ x):= by
  simpa [glCopies] using map_glTens σ (1:GL J R) x
lemma glCopies_mulVec (x:GL ι R) (v:J × ι→ R) (j:J) (i:ι) :
    ((glCopies J x).val *ᵥ v) (j,i) = (x.val *ᵥ (fun k => v (j,k))) i:= by
  simp [mulVec,dotProduct,Fintype.sum_prod_type,glCopies_val_apply,ite_mul]
lemma glCopies_eq_block (x:GL ι R) :
    glCopies J x = glReindex (Equiv.sigmaEquivProd J ι)
      (glBlock (fun _:J => x)):= by
  apply Units.ext
  ext ⟨j,i⟩ ⟨l,k⟩
  rw [glCopies_val_apply,glReindex_val,glBlock_val]
  change (if j = l then _ else _) =
    blockDiagonal' (fun _:J => x.val) ⟨j,i⟩ ⟨l,k⟩
  split_ifs with h
  · subst l; rw [blockDiagonal'_apply_eq]
  · rw [blockDiagonal'_apply_ne _ _ _ h]
lemma continuous_glCopies [TopologicalSpace R] :
    Continuous (glCopies J (ι:= ι) (R:= R)):= by
  simp_rw [show ⇑(glCopies J (ι:= ι) (R:= R)) = _ from
    funext (glCopies_eq_block (R:= R) (ι:= ι) J)]
  exact (continuous_glReindex _).comp
    (continuous_glBlock.comp (continuous_pi fun _ => continuous_id))
end Copies
end OAT.Groups
end
end
end

-- MatrixApprox.PiKronecker
section
section
noncomputable section
namespace OAT.MatrixApprox
open Matrix Function
variable {ι:Type*} [Fintype ι] {μ ν κ:ι→ Type*} {R S:Type*}
public def piKVec [CommMonoid R] (v:∀ i,μ i→ R) (x:∀ i,μ i):R :=
  ∏ i,v i (x i)
section
variable [CommMonoid R]
theorem piKVec_apply (v:∀ i,μ i→ R) (x:∀ i,μ i) :
    piKVec v x = ∏ i,v i (x i):= rfl
theorem piKVec_mul (v w:∀ i,μ i→ R) :
    piKVec (fun i => v i * w i) = piKVec v * piKVec w:= by
  funext
  exact Finset.prod_mul_distrib
theorem piKronecker_row (A:∀ i,Matrix (μ i) (ν i) R) (x) :
    (piKronecker A).row x = piKVec (fun i => (A i).row (x i)):= rfl
theorem piKronecker_col (A:∀ i,Matrix (μ i) (ν i) R) (x) :
    (piKronecker A).col x = piKVec (fun i => (A i).col (x i)):= rfl
theorem piKronecker_transpose (A:∀ i,Matrix (μ i) (ν i) R) :
    piKronecker (fun i => (A i)ᵀ) = (piKronecker A)ᵀ:= rfl
theorem piKronecker_vecMulVec (v:∀ i,μ i→ R) (w:∀ i,ν i→ R) :
    piKronecker (fun i => vecMulVec (v i) (w i)) = vecMulVec (piKVec v) (piKVec w):= by
  ext
  exact Finset.prod_mul_distrib
theorem piKVec_smul (c:ι→ R) (v:∀ i,μ i→ R) :
    piKVec (fun i => c i • v i) = (∏ i,c i) • piKVec v:= by
  funext
  exact Finset.prod_mul_distrib
theorem piKronecker_smul (c:ι→ R) (A:∀ i,Matrix (μ i) (ν i) R) :
    piKronecker (fun i => c i • A i) = (∏ i,c i) • piKronecker A:= by
  ext
  exact Finset.prod_mul_distrib
theorem piKVec_smul_const (c:R) (v:∀ i,μ i→ R) :
    piKVec (fun i => c • v i) = (c ^ Fintype.card ι) • piKVec v:= by
  rw [piKVec_smul,Finset.prod_const,Finset.card_univ]
theorem piKronecker_smul_const (c:R) (A:∀ i,Matrix (μ i) (ν i) R) :
    piKronecker (fun i => c • A i) = (c ^ Fintype.card ι) • piKronecker A:= by
  rw [piKronecker_smul,Finset.prod_const,Finset.card_univ]
theorem piKVec_star [StarMul R] (v:∀ i,μ i→ R) :
    piKVec (fun i => star (v i)) = star (piKVec v):= by
  funext
  exact (star_prod _ _).symm
theorem piKronecker_conjTranspose [StarMul R] (A:∀ i,Matrix (μ i) (ν i) R) :
    piKronecker (fun i => (A i)ᴴ) = (piKronecker A)ᴴ:= by
  ext
  exact (star_prod _ _).symm
theorem piKVec_map [CommMonoid S] {F:Type*} [FunLike F R S] [MonoidHomClass F R S]
    (v:∀ i,μ i→ R) (f:F) :
    piKVec (fun i => f ∘ v i) = f ∘ piKVec v:= by
  funext
  exact (map_prod f _ _).symm
theorem piKronecker_map [CommMonoid S] {F:Type*} [FunLike F R S] [MonoidHomClass F R S]
    (A:∀ i,Matrix (μ i) (ν i) R) (f:F) :
    piKronecker (fun i => (A i).map f) = (piKronecker A).map f:= by
  ext
  exact (map_prod f _ _).symm
theorem piKVec_comp (v:∀ i,μ i→ R) (f:∀ i,ν i→ μ i) :
    piKVec (fun i => v i ∘ f i) = (piKVec v) ∘ (fun x i => f i (x i)):= rfl
theorem piKronecker_submatrix {μ' ν':ι→ Type*} (A:∀ i,Matrix (μ i) (ν i) R)
    (f:∀ i,μ' i→ μ i) (g:∀ i,ν' i→ ν i) :
    piKronecker (fun i => (A i).submatrix (f i) (g i)) =
      (piKronecker A).submatrix (fun x i => f i (x i)) (fun x i => g i (x i)):= rfl
theorem piKronecker_reindex {μ' ν':ι→ Type*} (A:∀ i,Matrix (μ i) (ν i) R)
    (e:∀ i,μ i ≃ μ' i) (e':∀ i,ν i ≃ ν' i) :
    piKronecker (fun i => reindex (e i) (e' i) (A i)) =
      reindex (Equiv.piCongrRight e) (Equiv.piCongrRight e') (piKronecker A):= rfl
theorem piKVec_equiv {ι':Type*} [Fintype ι'] (v:∀ i,μ i→ R) (e:ι' ≃ ι) :
    piKVec (fun i => v (e i)) = (piKVec v) ∘ e.piCongrLeft μ:= by
  funext x
  obtain ⟨x,rfl⟩:= (e.piCongrLeft μ).symm.surjective x
  rw [Function.comp_apply,Equiv.apply_symm_apply]
  exact e.prod_comp (fun i => v i (x i))
theorem piKronecker_equiv {ι':Type*} [Fintype ι'] (A:∀ i,Matrix (μ i) (ν i) R)
    (e:ι' ≃ ι) :
    piKronecker (fun i => A (e i)) =
      (piKronecker A).submatrix (e.piCongrLeft μ) (e.piCongrLeft ν):= by
  ext x y
  obtain ⟨x,rfl⟩:= (e.piCongrLeft μ).symm.surjective x
  obtain ⟨y,rfl⟩:= (e.piCongrLeft ν).symm.surjective y
  rw [submatrix_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact e.prod_comp (fun i => A i (x i) (y i))
theorem piKVec_unique [Unique ι] (v:∀ i,μ i→ R) :
    piKVec v = v default ∘ Equiv.piUnique μ:= by
  funext
  exact Fintype.prod_unique _
theorem piKronecker_unique [Unique ι] (A:∀ i,Matrix (μ i) (ν i) R) :
    piKronecker A = (A default).submatrix (Equiv.piUnique μ) (Equiv.piUnique ν):= by
  ext
  exact Fintype.prod_unique _
theorem piKVec_sum_type {ι':Type*} [Fintype ι'] {μ:ι ⊕ ι'→ Type*}
    (v:∀ i,μ i→ R) (x) :
    piKVec v x =
      piKVec (fun i => v (.inl i)) (fun i => x (.inl i)) *
      piKVec (fun i => v (.inr i)) (fun i => x (.inr i)) :=
  Fintype.prod_sum_type _
theorem piKronecker_sum_type {ι':Type*} [Fintype ι'] {μ ν:ι ⊕ ι'→ Type*}
    (A:∀ i,Matrix (μ i) (ν i) R) :
    piKronecker A =
      (kronecker (piKronecker (fun i => A (.inl i)))
        (piKronecker (fun i => A (.inr i)))).submatrix
          (Equiv.sumPiEquivProdPi μ) (Equiv.sumPiEquivProdPi ν):= by
  ext
  exact Fintype.prod_sum_type _
theorem piKVec_subtype (p:ι→ Prop) [DecidablePred p] (v:∀ i,μ i→ R) (x) :
    piKVec v x =
      piKVec (fun i:{i // p i} => v i) (fun i => x i) *
      piKVec (fun i:{i // ¬ p i} => v i) (fun i => x i) :=
  (Fintype.prod_subtype_mul_prod_subtype p _).symm
theorem piKronecker_subtype (p:ι→ Prop) [DecidablePred p]
    (A:∀ i,Matrix (μ i) (ν i) R) :
    piKronecker A =
      (kronecker (piKronecker (fun i:{i // p i} => A i))
        (piKronecker (fun i:{i // ¬ p i} => A i))).submatrix
          (Equiv.piEquivPiSubtypeProd p μ) (Equiv.piEquivPiSubtypeProd p ν):= by
  ext
  exact (Fintype.prod_subtype_mul_prod_subtype p _).symm
variable [DecidableEq ι]
theorem piKVec_split (v:∀ i,μ i→ R) (i) (x) :
    piKVec v x = v i (x i) * piKVec (fun j:{j // j ≠ i} => v j) (fun j => x j) :=
  Fintype.prod_eq_mul_prod_subtype_ne _ i
theorem piKronecker_split (A:∀ i,Matrix (μ i) (ν i) R) (i) :
    piKronecker A =
      (kronecker (A i) (piKronecker (fun j:{j // j ≠ i} => A j))).submatrix
        (Equiv.piSplitAt i μ) (Equiv.piSplitAt i ν):= by
  ext
  exact Fintype.prod_eq_mul_prod_subtype_ne _ i
theorem piKVec_update (v:∀ i,μ i→ R) (i w) (x) :
    piKVec (update v i w) x = w (x i) * piKVec (fun j:{j // j ≠ i} => v j) (fun j => x j):= by
  rw [piKVec_split _ i,update_self,
    show (fun j:{j // j ≠ i} => update v i w j) = (fun j:{j // j ≠ i} => v j) from
      funext fun j => update_of_ne j.prop ..]
theorem piKronecker_update (A:∀ i,Matrix (μ i) (ν i) R) (i B) :
    piKronecker (update A i B) =
      (kronecker B (piKronecker (fun j:{j // j ≠ i} => A j))).submatrix
        (Equiv.piSplitAt i μ) (Equiv.piSplitAt i ν):= by
  rw [piKronecker_split _ i,update_self,
    show (fun j:{j // j ≠ i} => update A i B j) = (fun j:{j // j ≠ i} => A j) from
      funext fun j => update_of_ne j.prop ..]
end
section
variable [CommMonoidWithZero R]
theorem piKVec_eq_zero (v:∀ i,μ i→ R) {i} (h:v i = 0):piKVec v = 0:= by
  funext x
  exact Finset.prod_eq_zero (Finset.mem_univ i) (congrFun h (x i))
theorem piKronecker_eq_zero (A:∀ i,Matrix (μ i) (ν i) R) {i} (h:A i = 0) :
    piKronecker A = 0:= by
  ext x y
  exact Finset.prod_eq_zero (Finset.mem_univ i) (congrArg (fun M => M (x i) (y i)) h)
theorem piKVec_single [∀ i,DecidableEq (μ i)] (x:∀ i,μ i) (c:ι→ R) :
    piKVec (μ:= μ) (fun i => Pi.single (x i) (c i)) = Pi.single x (∏ i,c i):= by
  funext
  simp only [piKVec_apply,Pi.single_apply,Fintype.prod_ite_zero,← funext_iff]
@[simp] theorem piKVec_one:piKVec (fun _ => 1:∀ i,μ i→ R) = 1:= by
  funext
  exact Finset.prod_const_one
theorem piKronecker_diagonal [∀ i,DecidableEq (μ i)] (v:∀ i,μ i→ R) :
    piKronecker (fun i => diagonal (v i)) = diagonal (piKVec v):= by
  ext
  simp only [piKronecker_apply,diagonal_apply,Fintype.prod_ite_zero,← funext_iff,
    piKVec_apply]
@[simp] theorem piKronecker_one [∀ i,DecidableEq (μ i)] :
    piKronecker (fun i => (1:Matrix (μ i) (μ i) R)) = 1:= by
  ext
  simp only [piKronecker_apply,Matrix.one_apply,Fintype.prod_ite_zero,← funext_iff,
    Finset.prod_const_one]
end
section
variable [CommSemiring R]
public def piKVecMulti:MultilinearMap R (fun i => μ i→ R) ((∀ i,μ i)→ R) where
  toFun:= piKVec
  map_update_add' _ _ _ _:= by
    funext
    simp only [Pi.add_apply,piKVec_update,add_mul]
  map_update_smul' _ _ _ _:= by
    funext
    simp only [Pi.smul_apply,piKVec_update,smul_mul_assoc]
theorem piKVecMulti_apply (v:∀ i,μ i→ R):piKVecMulti v = piKVec v:= rfl
public def piKroneckerMulti:MultilinearMap R (fun i => Matrix (μ i) (ν i) R)
    (Matrix (∀ i,μ i) (∀ i,ν i) R) where
  toFun:= piKronecker
  map_update_add' _ _ _ _:= by
    simp only [piKronecker_update]
    ext
    exact add_mul _ _ _
  map_update_smul' _ _ _ _:= by
    simp only [piKronecker_update]
    ext
    exact mul_assoc _ _ _
theorem piKroneckerMulti_apply (A:∀ i,Matrix (μ i) (ν i) R) :
    piKroneckerMulti A = piKronecker A:= rfl
variable [DecidableEq ι]
theorem piKVec_dotProduct [∀ i,Fintype (μ i)] (v w:∀ i,μ i→ R) :
    piKVec v ⬝ᵥ piKVec w = ∏ i,v i ⬝ᵥ w i:= by
  simp only [dotProduct,Fintype.prod_sum,Finset.prod_mul_distrib,piKVec_apply]
theorem piKronecker_mulVec [∀ i,Fintype (ν i)]
    (A:∀ i,Matrix (μ i) (ν i) R) (v:∀ i,ν i→ R) :
    piKronecker A *ᵥ piKVec v = piKVec (fun i => A i *ᵥ v i):= by
  funext x
  exact piKVec_dotProduct (fun i => A i (x i)) v
theorem piKronecker_vecMul [∀ i,Fintype (μ i)]
    (v:∀ i,μ i→ R) (A:∀ i,Matrix (μ i) (ν i) R) :
    piKVec v ᵥ* piKronecker A = piKVec (fun i => v i ᵥ* A i):= by
  funext x
  exact piKVec_dotProduct v (fun i j => A i j (x i))
theorem piKronecker_mul [∀ i,Fintype (ν i)] (A:∀ i,Matrix (μ i) (ν i) R)
    (B:∀ i,Matrix (ν i) (κ i) R) :
    piKronecker (fun i => A i * B i) = piKronecker A * piKronecker B:= by
  ext x y
  exact (piKVec_dotProduct (fun i => A i (x i)) (fun i j => B i j (y i))).symm
variable [∀ i,Fintype (μ i)] [∀ i,DecidableEq (μ i)]
public def piKroneckerHom:(∀ i,Matrix (μ i) (μ i) R) →*
    Matrix (∀ i,μ i) (∀ i,μ i) R where
  toFun:= piKronecker
  map_one':= piKronecker_one
  map_mul':= piKronecker_mul
theorem piKroneckerHom_apply (A:∀ i,Matrix (μ i) (μ i) R) :
    piKroneckerHom A = piKronecker A:= rfl
theorem piKronecker_pow (A:∀ i,Matrix (μ i) (μ i) R) (n:ℕ) :
    piKronecker (fun i => A i ^ n) = piKronecker A ^ n :=
  map_pow piKroneckerHom A n
theorem isUnit_piKronecker {A:∀ i,Matrix (μ i) (μ i) R} (hA:∀ i,IsUnit (A i)) :
    IsUnit (piKronecker A) :=
  (show IsUnit A from Pi.isUnit_iff.mpr hA).map piKroneckerHom
end
theorem piKronecker_inv [CommRing R] [DecidableEq ι] [∀ i,Fintype (μ i)]
    [∀ i,DecidableEq (μ i)] {A:∀ i,Matrix (μ i) (μ i) R} (hA:∀ i,IsUnit (A i)) :
    piKronecker (fun i => (A i)⁻¹) = (piKronecker A)⁻¹:= by
  symm
  apply inv_eq_right_inv
  rw [← piKronecker_mul,← piKronecker_one]
  congr 1
  funext i
  exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hA i))
section Tensor
open Module PiTensorProduct
variable [CommSemiring R]
variable {M N:ι→ Type*}
  [∀ i,AddCommMonoid (M i)] [∀ i,AddCommMonoid (N i)]
  [∀ i,Module R (M i)] [∀ i,Module R (N i)]
theorem piKVec_repr (b:∀ i,Basis (μ i) R (M i)) (x:∀ i,M i) :
    piKVec (fun i => ⇑((b i).repr (x i))) =
      (Basis.piTensorProduct b).repr (PiTensorProduct.tprod R x):= by
  funext
  exact (Basis.piTensorProduct_repr_tprod_apply b x _).symm
theorem piKronecker_toMatrix [DecidableEq ι] [∀ i,Fintype (μ i)] [∀ i,DecidableEq (μ i)]
    [∀ i,Finite (ν i)] (b:∀ i,Basis (μ i) R (M i)) (c:∀ i,Basis (ν i) R (N i))
    (f:∀ i,M i →ₗ[R] N i) :
    piKronecker (fun i => LinearMap.toMatrix (b i) (c i) (f i)) =
      LinearMap.toMatrix (Basis.piTensorProduct b) (Basis.piTensorProduct c)
        (PiTensorProduct.map f):= by
  ext
  simp only [piKronecker_apply,LinearMap.toMatrix_apply,Basis.piTensorProduct_apply,
    PiTensorProduct.map_tprod,Basis.piTensorProduct_repr_tprod_apply]
variable [∀ i,Finite (μ i)]
public def piKVecEquiv :
    (PiTensorProduct R (fun i => μ i→ R)) ≃ₗ[R] ((∀ i,μ i)→ R) :=
  (Basis.piTensorProduct (fun i => Pi.basisFun R (μ i))).equivFun
theorem piKVecEquiv_tprod (v:∀ i,μ i→ R) :
    piKVecEquiv (PiTensorProduct.tprod R v) = piKVec v:= by
  rw [piKVecEquiv,Basis.equivFun_apply]
  funext
  simp only [Basis.piTensorProduct_repr_tprod_apply,Pi.basisFun_repr,piKVec_apply]
theorem piKVecEquiv_symm_piKVec (v:∀ i,μ i→ R) :
    piKVecEquiv.symm (piKVec v) = PiTensorProduct.tprod R v:= by
  rw [← piKVecEquiv_tprod,LinearEquiv.symm_apply_apply]
variable {E:Type*} [AddCommMonoid E] [Module R E]
public def piKVecLift:MultilinearMap R (fun i => μ i→ R) E ≃ₗ[R] (((∀ i,μ i)→ R) →ₗ[R] E) :=
  PiTensorProduct.lift.trans (piKVecEquiv.arrowCongr (LinearEquiv.refl _ _))
theorem piKVecLift_piKVec (f:MultilinearMap R (fun i => μ i→ R) E) (v:∀ i,μ i→ R) :
    piKVecLift f (piKVec v) = f v:= by
  change PiTensorProduct.lift f (piKVecEquiv.symm _) = _
  rw [piKVecEquiv_symm_piKVec,PiTensorProduct.lift.tprod]
theorem piKVecLift_symm_apply (f:((∀ i,μ i)→ R) →ₗ[R] E) (v:∀ i,μ i→ R) :
    piKVecLift.symm f v = f (piKVec v):= by
  rw [← piKVecLift_piKVec,LinearEquiv.apply_symm_apply]
theorem piKVec_ext {f g:((∀ i,μ i)→ R) →ₗ[R] E}
    (h:∀ v,f (piKVec v) = g (piKVec v)):f = g:= by
  apply piKVecLift.symm.injective
  exact MultilinearMap.ext fun v => by rw [piKVecLift_symm_apply,piKVecLift_symm_apply,h]
theorem piKVec_basisFun (x:∀ i,μ i) :
    piKVec (fun i => Pi.basisFun R _ (x i)) = Pi.basisFun R _ x:= by
  classical
  simp [Pi.basisFun_apply,piKVec_single]
theorem span_piKVec :
    Submodule.span R (Set.range (piKVec (μ:= μ) (R:= R))) = ⊤:= by
  apply top_unique
  rw [← (Pi.basisFun R _).span_eq]
  exact Submodule.span_mono (by rintro _ ⟨x,rfl⟩; exact ⟨_,piKVec_basisFun x⟩)
theorem piKVec_induction {motive:((∀ i,μ i)→ R)→ Prop} (x:(∀ i,μ i)→ R)
    (pure:∀ v,motive (piKVec v))
    (zero:motive 0)
    (add:∀ x y,motive x→ motive y→ motive (x + y))
    (smul:∀ (c:R) x,motive x→ motive (c • x)) :
    motive x :=
  Submodule.span_induction (p:= fun x _ => motive x)
    (by rintro _ ⟨v,rfl⟩; exact pure v)
    zero (fun x y _ _ => add x y) (fun c x _ => smul c x)
    (show x ∈ Submodule.span R (Set.range piKVec) by rw [span_piKVec]; trivial)
end Tensor
end OAT.MatrixApprox
end
end
end

-- Drive.Defs
section
section
noncomputable section
namespace OAT.Drive
open Matrix MatrixApprox
public structure Vertex (K:IntermediateField ℚ ℂ) (ι:Type) [DecidableEq ι] [Fintype ι] where
  P:GL ι ℂ
  gal:GK K →* GL ι ZHat
theorem _root_.OAT.Drive.Vertex.ext {K:IntermediateField.{0,0} ℚ ℂ} {ι:Type} {inst:DecidableEq.{1} ι} {inst_1:Fintype.{0} ι} {x y:OAT.Drive.Vertex K ι}:Eq.{1} x.P y.P→ Eq.{1} x.gal y.gal→ Eq.{1} x y:= by cases x; cases y; intros; simp_all
theorem _root_.OAT.Drive.Vertex.ext_iff {K:IntermediateField.{0,0} ℚ ℂ} {ι:Type} {inst:DecidableEq.{1} ι} {inst_1:Fintype.{0} ι} {x y:OAT.Drive.Vertex K ι}:Eq.{1} x y ↔ Eq.{1} x.P y.P ∧ Eq.{1} x.gal y.gal:= by cases x; cases y; simp
variable {K:IntermediateField ℚ ℂ} {ι:Type} [DecidableEq ι] [Fintype ι]
public def Vertex.galMod (V:Vertex K ι) (n:ℕ) [NeZero n] :
    GK K →* GL ι (ZMod n) :=
  (GeneralLinearGroup.map (ZHat.mod n)).comp V.gal
public def Vertex.dR (V:Vertex K ι):AGL ι ℤ →* AGL ι ℂ :=
  (MulAut.conj (AGL.linear V.P)).toMonoidHom.comp (AGL.map (Int.castRingHom ℂ))
lemma Vertex.dR_shift (V:Vertex K ι) (x:ι→ ℤ) :
    V.dR (AGL.shift x) = AGL.shift (V.P.val *ᵥ fun i => (x i:ℂ)):= by
  simp [Vertex.dR,AGL.conj_shift,Function.comp_def]
public structure Deck (K:IntermediateField ℚ ℂ) (ι:Type) [DecidableEq ι] [Fintype ι] (n:ℕ) where
  H:Type
  [decEq:DecidableEq H]
  [fin:Fintype H]
  [ne:Nonempty H]
  frame:H→ AGL ι (ZMod n)
  gal:GK K →* Equiv.Perm H
  move:(ι→ ℤ)→ Equiv.Perm H
  threshold:ℕ
  tile:ℕ→ H→ AGL ι ℤ
public noncomputable instance _inst_2dcb_decEq_1:{K:IntermediateField.{0,0} ℚ ℂ}→ {ι:Type}→ [inst:DecidableEq.{1} ι]→ [inst_1:Fintype.{0} ι]→ {n:ℕ}→ (self:OAT.Drive.Deck K ι n)→ DecidableEq.{1} self.H:= @_root_.OAT.Drive.Deck.decEq
public noncomputable instance _inst_2dcb_fin_2:{K:IntermediateField.{0,0} ℚ ℂ}→ {ι:Type}→ [inst:DecidableEq.{1} ι]→ [inst_1:Fintype.{0} ι]→ {n:ℕ}→ (self:OAT.Drive.Deck K ι n)→ Fintype.{0} self.H:= @_root_.OAT.Drive.Deck.fin
public noncomputable instance _inst_2dcb_ne_3:∀ {K:IntermediateField.{0,0} ℚ ℂ} {ι:Type} [inst:DecidableEq.{1} ι] [inst_1:Fintype.{0} ι] {n:ℕ} (self:OAT.Drive.Deck K ι n),Nonempty.{1} self.H:= @_root_.OAT.Drive.Deck.ne
variable {n:ℕ} {J:Type} [DecidableEq J] [Fintype J]
public structure SmallRep (d:ℕ) (ρ:AGL ι ℂ →* Matrix J J ℂ):Prop where
  card:(Fintype.card J:ℝ) ≤ Real.exp d
  polynomial (i j:J) :
    ∃ p:MvPolynomial (AGL.Coord ι) ℤ,p.totalDegree ≤ d ∧
      (∑ e ∈ p.support,‖p.coeff e‖) ≤ Real.exp d ∧
      ∀ g,MvPolynomial.aeval g.coord p = ρ g i j
public def Cube (ι:Type) (A:ℕ) :=
  {a:ι→ ℤ // ∀ i,(a i).natAbs ≤ A}
public instance {A:ℕ}:Fintype (Cube ι A):= by
  let f:Cube ι A→ ι→ Set.Icc (-(A:ℤ)) (A:ℤ) :=
    fun a i => ⟨a.1 i,by have:= a.2 i; constructor <;> omega⟩
  exact Fintype.ofInjective f fun _ _ h =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
namespace Deck
variable (D:Deck K ι n)
public def center (B:ℕ) (h:D.H):AGL ι (ZMod n) :=
  (AGL.map (Int.castRingHom _) (D.tile B h))⁻¹ * D.frame h
public structure Good [NeZero n] (V:Vertex K ι) (c A:ℕ):Prop where
  card:Fintype.card D.H ≤ (n * A)^c
  small {B:ℕ} (hB:2 ≤ B) (hBA:B ≤ A) (h:D.H) (i:AGL.Coord ι) :
    ((D.tile B h).coord i).natAbs ≤ B^c
  frame_gal (σ:GK K) (h:D.H) :
    D.frame (D.gal σ h) = AGL.linear (V.galMod n σ) * D.frame h
  frame_move (a:ι→ ℤ) (h:D.H) :
    D.frame (D.move a h) = AGL.shift (fun i => (a i:ZMod n)) * D.frame h
  move_add (a b:ι→ ℤ):D.move (a + b) = D.move a * D.move b
public abbrev State (m:ℕ) (J:Type):= (D.H × Fin m) × J
variable {m:ℕ}
public def Invariant (M:Matrix (D.State m J) (D.State m J) qbar):Prop :=
  ∀ (σ:GK K) h' b' j' h b j,(σ:GQ) (M ((h',b'),j') ((h,b),j)) =
    M ((D.gal σ h',b'),j') ((D.gal σ h,b),j)
variable (V:Vertex K ι) (ρ:AGL ι ℂ →* Matrix J J ℂ)
public def ideal (m:ℕ) (a:ι→ ℤ):Matrix (D.State m J) (D.State m J) ℂ :=
  of fun ((h',b'),j') ((h,b),j) =>
    if h' = D.move a h ∧ b' = b then ρ (V.dR (AGL.shift a)) j' j else 0
public def Localizes (B:ℕ) (M:Matrix (D.State m J) (D.State m J) ℂ):Prop :=
  ∀ h' b' h b,∃ z:ℂ,(z ≠ 0→ D.center B h' = D.center B h) ∧
    ∀ j' j,
      M ((h',b'),j') ((h,b),j) = z * ρ (V.dR (D.tile B h' * (D.tile B h)⁻¹)) j' j
end Deck
public structure Gate (V:Vertex K ι) (D:Deck K ι n) (ρ:AGL ι ℂ →* Matrix J J ℂ)
    (k c A d m:ℕ) where
  mat:Cube ι A→ Matrix (D.State m J) (D.State m J) qbar
  invariant (a):D.Invariant (mat a)
  height :
    Arith.affineHeight (fun t:Cube ι A × D.State m J × D.State m J =>
      mat t.1 t.2.1 t.2.2) ≤ c * m * Real.log ((n:ℝ) * d * A)
  ref (a) :
    MatSmall (-((k:ℝ) * m)) ((mat a).map qbar.val - D.ideal V ρ m a.1)
  loc (a:Cube ι A) {B:ℕ} :
    2 ≤ B→ B ≤ A→ (∀ i,(a.1 i).natAbs ≤ B) →
    ∃ M,D.Localizes V ρ B M ∧
      Near ((Fintype.card (D.State m J):ℝ) / B) (-((B:ℝ) * m)) ((mat a).map qbar.val) M
public structure Deck.Works (D:Deck K ι n) [NeZero n] (V:Vertex K ι) (Q:Prop)
    (k c A:ℕ):Prop extends D.Good V c A where
  quant:Q→ D.threshold = 0
  gate {J:Type} [DecidableEq J] [Fintype J] {d m:ℕ}
      {ρ:AGL ι ℂ →* Matrix J J ℂ} :
    2 ≤ d→ (n * d * A)^c ≤ m→ D.threshold ≤ m →
      SmallRep d ρ→ Nonempty (Gate V D ρ k c A d m)
public def Vertex.HasDecks (V:Vertex K ι) (Q:Prop) (k c:ℕ):Prop :=
  ∀ {n A:ℕ} [NeZero n],2 ≤ n→ 2 ≤ A →
    ∃ D:Deck K ι n,D.Works V Q k c A
public def Vertex.Ready (V:Vertex K ι) (Q:Prop):Prop :=
  ∀ k:ℕ,∃ c:ℕ,2 ≤ c ∧ V.HasDecks Q k c
variable {Q Q':Prop}
lemma Vertex.HasDecks.mono {V:Vertex K ι} {k c:ℕ} (hv:V.HasDecks Q k c)
    (h:Q'→ Q):V.HasDecks Q' k c:= by
  intro n A _ hn hA
  obtain ⟨D,hd⟩:= hv hn hA
  exact ⟨D,{ hd with quant:= hd.quant ∘ h }⟩
lemma Vertex.Ready.mono {V:Vertex K ι} (hv:V.Ready Q)
    (h:Q'→ Q):V.Ready Q':= by
  intro k
  obtain ⟨c,hc,hv'⟩:= hv k
  exact ⟨c,hc,hv'.mono h⟩
end OAT.Drive
end
end
end

-- Fields.TopAuto
section
section
noncomputable section
open Set Function IntermediateField Filter Polynomial
open scoped Topology
namespace OAT
theorem Fields.exists_extend_qbar (σ:GQ) :
    ∃ τ:Gal(ℂ/ℚ),∀ x:qbar,τ x = σ x:= by
  apply Fields.exists_extend (qbar.val.comp σ.toAlgHom)
  left
  rw [trdeg_eq_zero]
  exact Cardinal.aleph0_pos
theorem galRes_surjective:Surjective galRes:= by
  intro σ
  obtain ⟨τ,hτ⟩:= Fields.exists_extend_qbar σ
  refine ⟨τ,AlgEquiv.ext fun x => Subtype.ext ?_⟩
  rw [coe_galRes,hτ]
namespace Fields
section Limit
variable {F:Type*} [Field F] [Algebra F ℂ] {I:Type*} (l:Ultrafilter I)
  (σ:I→ ℂ →+* ℂ)
private theorem converges_isAlgebraic
    (h:∀ x:F,Tendsto (fun i => σ i (algebraMap F ℂ x)) l (𝓝 (algebraMap F ℂ x)))
    (y:ℂ) (hy:IsAlgebraic F y) :
    ∃ z,Tendsto (fun i => σ i y) l (𝓝 z):= by
  obtain ⟨q,hq,hr⟩:= hy.isIntegral
  let p:= q.map (algebraMap F ℂ)
  have hp:p.Monic:= hq.map _
  have hp':p.IsRoot y:= by rw [IsRoot.def,eval_map]; exact hr
  have ht:Tendsto (fun i => (p.map (σ i)).cauchyBound) l (𝓝 p.cauchyBound):= by
    simp only [cauchyBound,hp.natDegree_map,(hp.map _).leadingCoeff,hp.leadingCoeff,
      nnnorm_one,div_one,coeff_map]
    refine (Tendsto.finset_sup_nhds_apply ?_).add tendsto_const_nhds
    intro n _
    rw [show p.coeff n = algebraMap F ℂ (q.coeff n) from coeff_map ..]
    exact (h _).nnnorm
  obtain ⟨R,hR⟩:= exists_gt p.cauchyBound
  have hb:∀ᶠ i in (l:Filter I),σ i y ∈ Metric.closedBall (0:ℂ) R:= by
    filter_upwards [ht.eventually (gt_mem_nhds hR)] with i hi
    rw [Metric.mem_closedBall,dist_zero_right]
    exact_mod_cast ((hp'.map (f:= σ i)).norm_lt_cauchyBound (hp.map _).ne_zero).le.trans hi.le
  obtain ⟨z,_,hz⟩:= isCompact_iff_ultrafilter_le_nhds'.mp (isCompact_closedBall _ _)
    (l.map (fun i => σ i y)) hb
  exact ⟨z,hz⟩
theorem limit_equiv [Algebra.IsAlgebraic F ℂ]
    (h:∀ x:F,Tendsto (fun i => σ i (algebraMap F ℂ x)) l (𝓝 (algebraMap F ℂ x))) :
    ∃ τ:ℂ ≃ₐ[F] ℂ,∀ y,Tendsto (fun i => σ i y) l (𝓝 (τ y)):= by
  choose f hf using fun y => converges_isAlgebraic l σ h y (Algebra.IsAlgebraic.isAlgebraic y)
  let g:ℂ →ₐ[F] ℂ :=
    { toFun:= f
      map_zero':= tendsto_nhds_unique_of_eventuallyEq (hf _) tendsto_const_nhds
        (.of_forall fun _ => map_zero _)
      map_one':= tendsto_nhds_unique_of_eventuallyEq (hf _) tendsto_const_nhds
        (.of_forall fun _ => map_one _)
      map_add':= fun x y => tendsto_nhds_unique_of_eventuallyEq (hf _) ((hf x).add (hf y))
        (.of_forall fun _ => map_add ..)
      map_mul':= fun x y => tendsto_nhds_unique_of_eventuallyEq (hf _) ((hf x).mul (hf y))
        (.of_forall fun _ => map_mul ..)
      commutes':= fun x => tendsto_nhds_unique (hf _) (h x) }
  exact ⟨AlgEquiv.ofBijective g (Algebra.IsAlgebraic.algHom_bijective g),hf⟩
end Limit
variable {F:Type*} [Field F] [Algebra F ℂ] {x:ℂ}
private theorem lift_near (hx:Transcendental F x) [Algebra.IsAlgebraic F⟮x⟯ ℂ]
    (U:Set (ℂ→ ℂ)) (hU:U ∈ 𝓝 id)
    (y:ℕ→ ℂ) (hy:Tendsto y atTop (𝓝 x)) (ht:∀ n,Transcendental F (y n)) :
    ∃ n,∃ σ:ℂ ≃ₐ[F] ℂ,(σ:ℂ→ ℂ) ∈ U ∧ σ x = y n:= by
  choose σ hσ using fun n => exists_auto_transcendental hx (ht n)
  let l:= Ultrafilter.of (atTop:Filter ℕ)
  have hlim (a:ℂ) (ha:a ∈ F⟮x⟯):Tendsto (fun n => σ n a) l (𝓝 a):= by
    induction ha using adjoin_induction with
    | mem a ha =>
      rcases mem_singleton_iff.mp ha with rfl
      simp_rw [hσ]
      exact hy.mono_left (Ultrafilter.of_le _)
    | algebraMap a => simp
    | add _ _ _ _ ih jh => simp_rw [map_add]; exact ih.add jh
    | mul _ _ _ _ ih jh => simp_rw [map_mul]; exact ih.mul jh
    | inv a _ ih =>
      by_cases h:a = 0
      · simp [h]
      simp_rw [map_inv₀]
      exact ih.inv₀ h
  obtain ⟨τ,hτ⟩:= limit_equiv (F:= F⟮x⟯) l
    (fun n => (σ n).toRingEquiv.toRingHom) (fun a => hlim _ a.2)
  have he:Tendsto (fun n y => σ n (τ.symm y)) l (𝓝 id):= by
    refine tendsto_pi_nhds.mpr fun y => ?_
    have h:= hτ (τ.symm y)
    rw [AlgEquiv.apply_symm_apply] at h
    exact h
  obtain ⟨n,hn⟩:= (he.eventually hU).exists
  refine ⟨n,(τ.symm.restrictScalars F).trans (σ n),hn,?_⟩
  change σ n (τ.symm x) = _
  have h:τ.symm x = x:= τ.symm.commutes ⟨x,mem_adjoin_simple_self _ _⟩
  rw [h,hσ]
private theorem exists_complement (hx:Transcendental F x) :
    ∃ K:IntermediateField F ℂ,Transcendental K x ∧ Algebra.IsAlgebraic K⟮x⟯ ℂ:= by
  let a:Unit→ ℂ:= fun _ => x
  have ha:AlgebraicIndependent F a:= (algebraicIndependent_singleton_iff ()).mpr hx
  obtain ⟨t,ht⟩:= exists_tb_sum ha
  let b:= ((↑):t→ ℂ)
  let K:= adjoin F (range b)
  have hx':AlgebraicIndependent K a:= (ai_sum_iff.mp (ai_sum_comm.mp ht.1)).2
  refine ⟨K,(algebraicIndependent_singleton_iff ()).mp hx',?_⟩
  have he:((K⟮x⟯).restrictScalars F).acl = ⊤:= by
    rw [← (tb_iff.mp ht).2,Set.Sum.elim_range]
    change ((adjoin F (range b))⟮x⟯ |>.restrictScalars F).acl =
      (adjoin F (range a ∪ range b)).acl
    rw [adjoin_adjoin_left,union_comm,show range a = {x} by simp [a]]
  exact ⟨fun z => mem_acl.mp (show z ∈ ((K⟮x⟯).restrictScalars F).acl by rw [he]; trivial)⟩
theorem isAlgebraic_of_countable_orbit_nhds (s:Set ℂ) (hs:s.Countable)
    (h:∀ᶠ f in 𝓝 (id:ℂ→ ℂ),∀ σ:ℂ ≃ₐ[F] ℂ,(σ:ℂ→ ℂ) = f→ σ x ∈ s) :
    IsAlgebraic F x:= by
  by_contra hx
  obtain ⟨K,hx',hK⟩:= exists_complement hx
  let S:= ⋃ n:ℕ,(fun y => (y - x) * (n + 1:ℂ)) '' s
  have hS:S.Countable:= countable_iUnion fun _ => hs.image _
  have:Uncountable ℂ:= Complex.ofReal_injective.uncountable
  apply not_countable_univ (α:= ℂ)
  refine (hS.union (hS.image Neg.neg)).mono ?_
  intro z _
  have hex (w:ℂ):∃ y,Transcendental K y ∧ (y - x = w ∨ y - x = -w):= by
    by_cases hp:IsAlgebraic K (x + w)
    · refine ⟨x - w,fun hm => hx' ?_,Or.inr (by ring)⟩
      apply mem_acl.mp
      rw [show x = ((x + w) + (x - w))/2 by ring]
      exact K.acl.div_mem (mem_acl.mpr (hp.add hm)) (by simp)
    · exact ⟨x + w,hp,Or.inl (by ring)⟩
  choose y ht hy using fun n:ℕ => hex (z / (n + 1:ℂ))
  have hlim:Tendsto y atTop (𝓝 x):= by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have e:(fun n => ‖y n - x‖) = fun n:ℕ => ‖z / (n + 1:ℂ)‖:= by
      ext n
      rcases hy n with e | e <;> simp only [e,norm_neg]
    rw [e]
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul z).norm
  let U:= { f | ∀ σ:ℂ ≃ₐ[F] ℂ,(σ:ℂ→ ℂ) = f→ σ x ∈ s }
  obtain ⟨n,σ,hσ,he⟩:= lift_near hx' U h y hlim ht
  have hm:y n ∈ s:= by
    rw [← he]
    exact hσ (σ.restrictScalars F) rfl
  have hz:(y n - x) * (n + 1:ℂ) ∈ S:= mem_iUnion.mpr ⟨n,_,hm,rfl⟩
  have dne:(n + 1:ℂ) ≠ 0:= by exact_mod_cast Nat.succ_ne_zero n
  rcases hy n with e | e
  · left; rwa [e,div_mul_cancel₀ _ dne] at hz
  · right
    rw [e,neg_mul,div_mul_cancel₀ _ dne] at hz
    exact ⟨-z,hz,neg_neg z⟩
end Fields
end OAT
end
end
end

-- MatrixApprox.Chain
section
section
noncomputable section
namespace OAT.MatrixApprox
open Matrix
open Real (exp log)
section
variable {m n:ℕ→ Type} [∀ i,Fintype (m i)] [∀ i,Fintype (n i)]
variable [DecidableEq (m 0)] [DecidableEq (n 0)]
variable {K L:Type}
export MumfordTate.L (msteps)
section
variable [Semiring K] (A:∀ i,Matrix (m (i+1)) (m i) K)
theorem msteps_zero:msteps A 0 = 1:= rfl
theorem msteps_succ (i:ℕ):msteps A (i+1) = A i * msteps A i:= rfl
theorem msteps_add (a b:ℕ) [DecidableEq (m a)] :
    msteps A (a+b) =
      msteps (V:=fun i => m (a+i)) (fun i => A (a+i)) b * msteps A a:= by
  induction b with
  | zero => simp [msteps_zero]
  | succ b ih =>
    change msteps A (a+b+1) = _
    rw [msteps_succ,msteps_succ,Matrix.mul_assoc,ih]
variable {A} {k:ℕ}
theorem msteps_congr {B:∀ i,Matrix (m (i+1)) (m i) K}
    (h:∀ i < k,A i = B i) :
    msteps A k = msteps B k:= by
  induction k with
  | zero => simp [msteps_zero]
  | succ k ih =>
    rw [msteps_succ,msteps_succ,h _ (Nat.lt_succ_self _),ih (fun i hi => h i (by omega))]
theorem msteps_comm {B:∀ i,Matrix (n (i+1)) (n i) K}
    (C:∀ i,Matrix (n i) (m i) K)
    (h:∀ i < k,C (i+1) * A i = B i * C i) :
    C k * msteps A k = msteps B k * C 0:= by
  induction k with
  | zero => simp [msteps_zero]
  | succ k ih =>
    rw [msteps_succ,msteps_succ,← Matrix.mul_assoc,h _ (Nat.lt_succ_self _),
        Matrix.mul_assoc,ih (fun i hi => h i (by omega)),Matrix.mul_assoc]
end
section
open Finset
variable {A B:∀ i,Matrix (m (i+1)) (m i) K} {a r:ℕ→ ℝ} {k:ℕ}
theorem LowRank.msteps_sub_msteps [Field K]
    (h:∀ i < k,LowRank (r i) (A i - B i)) :
    LowRank (∑ i ∈ range k,r i) (msteps A k - msteps B k):= by
  induction k with
  | zero => simp [msteps_zero,LowRank.zero]
  | succ k ih =>
    rw [msteps_succ,msteps_succ,sum_range_succ,add_comm _ (r k)]
    exact (h k (by omega)).mul_sub_mul (ih fun i hi => h i (by omega))
variable [NormedField K]
theorem MatSmall.msteps
    (h:∀ i < k,MatSmall (a i) (A i)) :
    MatSmall (∑ i ∈ range k,(a i + log (Fintype.card (m i)))) (msteps A k):= by
  induction k with
  | zero => simp [msteps_zero,MatSmall.one]
  | succ k ih =>
    rw [msteps_succ,sum_range_succ]
    refine ((h k (by omega)).mul (ih fun i hi => h i (by omega))).mono ?_
    rw [add_comm (a k),add_assoc]
theorem Near.msteps {c:ℝ}
    (hc:0 ≤ c)
    (h:∀ i < k,Near (r i) (a i - c) (A i) (B i))
    (ha:∀ i < k,MatSmall (a i) (A i)) :
    Near (∑ i ∈ range k,r i)
      ((∑ i ∈ range k,(a i + log (Fintype.card (m i)) + 2)) - c)
      (msteps A k) (msteps B k):= by
  induction k with
  | zero => simp [msteps_zero,Near.refl]
  | succ k ih =>
    specialize ih (fun i hi => h i (by omega)) (fun i hi => ha i (by omega))
    rw [msteps_succ,msteps_succ,sum_range_succ,sum_range_succ]
    have he:= Nat.lt_succ_self k
    refine ((h k he).mul_precision ih (ha k he) ?_ hc).mono (add_comm ..).le ?_
    · refine (MatSmall.msteps (fun i hi => ha i (by omega))).mono ?_
      exact sum_le_sum (fun _ _ => le_add_of_nonneg_right (by norm_num))
    · rw [add_comm (a k)]; simp only [add_assoc,le_refl]
theorem msteps_small {a d:ℝ} (h:∀ i < k,MatSmall a (A i))
    (hd:∀ i < k,log (Fintype.card (m i)) ≤ d) :
    MatSmall (k * (a+d)) (msteps A k):= by
  refine (MatSmall.msteps h).mono ?_
  have hs:∀ i ∈ range k,a + log (Fintype.card (m i)) ≤ a + d :=
    fun i hi => by gcongr; exact hd i (mem_range.mp hi)
  simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum hs
theorem msteps_near {a d r c:ℝ}
    (hc:0 ≤ c) (h:∀ i < k,Near r (a-c) (A i) (B i))
    (ha:∀ i < k,MatSmall a (A i))
    (hd:∀ i < k,log (Fintype.card (m i)) ≤ d) :
    Near (k*r) (k * (a+d+2) - c) (msteps A k) (msteps B k):= by
  refine (Near.msteps hc h ha).mono (by simp) (sub_le_sub ?_ le_rfl)
  have hs:∀ i ∈ range k,a + log (Fintype.card (m i)) + 2 ≤ a + d + 2 :=
    fun i hi => by gcongr; exact hd i (mem_range.mp hi)
  simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum hs
end
end
section list
variable {K:Type*}
variable {i j:Type*} [Fintype i] [DecidableEq i]
variable {l:List j} {A B:j→ Matrix i i K} {a d r c:ℝ}
theorem LowRank.list_prod_sub [Field K]
    (h:∀ x ∈ l,LowRank r (A x - B x)) :
    LowRank (l.length*r) ((l.map A).prod - (l.map B).prod):= by
  induction l with
  | nil => simp [LowRank.zero]
  | cons x l ih =>
    simp only [List.mem_cons,forall_eq_or_imp] at h
    simp only [List.length_cons,List.map_cons,List.prod_cons]
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact h.1.mul_sub_mul (ih h.2)
variable [NormedField K]
theorem MatSmall.list_prod (h:∀ x ∈ l,MatSmall a (A x)) :
    MatSmall (l.length * (a + log (Fintype.card i))) (l.map A).prod:= by
  induction l with
  | nil => simp [MatSmall.one]
  | cons x l ih =>
    simp only [List.mem_cons,forall_eq_or_imp] at h
    simp only [List.length_cons,List.map_cons,List.prod_cons]
    refine (h.1.mul (ih h.2)).mono ?_
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm a,add_assoc]
theorem Near.list_prod (hc:0 ≤ c)
    (h:∀ x ∈ l,Near r (a-c) (A x) (B x)) (ha:∀ x ∈ l,MatSmall a (A x)) :
    Near (l.length*r) (l.length * (a + log (Fintype.card i) + 2) - c)
      (l.map A).prod (l.map B).prod:= by
  induction l with
  | nil => simp [Near.refl]
  | cons x l ih =>
    simp only [List.mem_cons,forall_eq_or_imp] at h ha
    simp only [List.length_cons,List.map_cons,List.prod_cons]
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ r]
    refine (h.1.mul_precision (ih h.2 ha.2) ha.1 ?_ hc).mono le_rfl ?_
    · refine (MatSmall.list_prod ha.2).mono ?_
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) (Nat.cast_nonneg _)
    · rw [add_mul,one_mul,add_comm a]; simp only [add_assoc,le_refl]
end list
end OAT.MatrixApprox
end
end
end

-- MatrixApprox.Coords
section
section
noncomputable section
namespace OAT.MatrixApprox
open Matrix
open Real (exp log)
open scoped Kronecker
variable {K L m n p q r s ι:Type*}
  [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r] [Fintype s]
namespace Coord
section
variable [Semiring K]
public def of [DecidableEq m] [DecidableEq n]
    (A:Matrix m n K) (B:Matrix n m K)
    (h:A * B = 1) (h':B * A = 1):Coord m n K where
  mat:= A
  inv:= B
  mat_inv:= by intro; rw [h]; congr; exact Subsingleton.elim ..
  inv_mat:= by intro; rw [h']; congr; exact Subsingleton.elim ..
theorem ext {G H:Coord m n K} (h:G.mat = H.mat):G = H:= by
  classical
  have e:G.inv = H.inv:= by
    rw [← Matrix.mul_one G.inv,← H.mat_inv,← Matrix.mul_assoc,← h,
        inv_mat,Matrix.one_mul]
  cases G; cases H
  exact Coord.mk.injEq .. |>.mpr ⟨h,e⟩
variable (G:Coord m n K)
@[simp] theorem symm_mat:G.symm.mat = G.inv:= rfl
@[simp] theorem symm_inv:G.symm.inv = G.mat:= rfl
@[simp] theorem symm_symm:G.symm.symm = G:= rfl
theorem comp_mat (H:Coord n p K) :
    (G.comp H).mat = G.mat * H.mat:= rfl
theorem comp_inv (H:Coord n p K) :
    (G.comp H).inv = H.inv * G.inv:= rfl
theorem comp_symm_eq (H:Coord n p K) :
    (G.comp H).symm = H.symm.comp G.symm:= rfl
theorem comp_assoc (H:Coord n p K) (J:Coord p q K) :
    (G.comp H).comp J = G.comp (H.comp J) :=
  ext (Matrix.mul_assoc ..)
variable (K) in
public def perm (e:n ≃ m):Coord m n K where
  mat:= basisMap K e
  inv:= basisMap K e.symm
  mat_inv:= by intro; rw [← basisMap_comp]; simp
  inv_mat:= by intro; rw [← basisMap_comp]; simp
@[simp] theorem _root_.OAT.MatrixApprox.Coord.perm_mat.{_su0,_su1,_su2}:∀ {K:Type _su0} {m:Type _su1} {n:Type _su2} [inst:Fintype.{_su1} m] [inst_1:Fintype.{_su2} n] [inst_2:Semiring.{_su0} K] (e:Equiv.{_su2 + 1,_su1 + 1} n m),Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAT.MatrixApprox.Coord.mat.{_su1,_su2,_su0} (OAT.MatrixApprox.Coord.perm.{_su0,_su1,_su2} K e)) (OAT.MatrixApprox.basisMap.{_su1,_su2,_su0} K ⇑e):= by intros; rfl
@[simp] theorem _root_.OAT.MatrixApprox.Coord.perm_inv.{_su0,_su1,_su2}:∀ {K:Type _su0} {m:Type _su1} {n:Type _su2} [inst:Fintype.{_su1} m] [inst_1:Fintype.{_su2} n] [inst_2:Semiring.{_su0} K] (e:Equiv.{_su2 + 1,_su1 + 1} n m),Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAT.MatrixApprox.Coord.inv.{_su1,_su2,_su0} (OAT.MatrixApprox.Coord.perm.{_su0,_su1,_su2} K e)) (OAT.MatrixApprox.basisMap.{_su2,_su1,_su0} K ⇑(Equiv.symm.{_su2 + 1,_su1 + 1} e)):= by intros; rfl
variable (K m) in
public def refl:Coord m m K:= perm K (.refl _)
@[simp]
theorem perm_symm (e:n ≃ m):(perm K e).symm = perm K e.symm:= rfl
theorem perm_trans (e:n ≃ m) (f:m ≃ p) :
    perm K (e.trans f) = (perm K f).comp (perm K e) :=
  ext (basisMap_comp K f e)
@[simp] theorem refl_mat [DecidableEq m]:(refl K m).mat = 1:= basisMap_id _
@[simp] theorem refl_inv [DecidableEq m]:(refl K m).inv = 1:= basisMap_id _
@[simp] theorem refl_symm:(refl K m).symm = refl K m:= rfl
@[simp] theorem refl_comp:(refl K m).comp G = G:= by
  classical
  apply ext; rw [comp_mat,refl_mat,Matrix.one_mul]
@[simp] theorem comp_refl:G.comp (refl K n) = G:= by
  classical
  apply ext; rw [comp_mat,refl_mat,Matrix.mul_one]
@[simp] theorem comp_symm:G.comp G.symm = refl K m:= by
  classical
  apply ext; rw [comp_mat,symm_mat,mat_inv,refl_mat]
@[simp] theorem symm_comp:G.symm.comp G = refl K n:= G.symm.comp_symm
variable (H:Coord p q K)
theorem comp_change (G':Coord n r K) (H':Coord q s K)
    (A:Matrix r s K) :
    (G.comp G').change (H.comp H') A = G.change H (G'.change H' A):= by
  simp only [change,comp_mat,comp_inv,Matrix.mul_assoc]
@[simp] theorem refl_change (A:Matrix m n K) :
    (refl K m).change (refl K n) A = A:= by
  classical
  simp [change]
@[simp] theorem change_symm_change (A:Matrix m p K) :
    G.change H (G.symm.change H.symm A) = A:= by
  rw [← comp_change,comp_symm,comp_symm,refl_change]
@[simp] theorem symm_change_change (A:Matrix n q K) :
    G.symm.change H.symm (G.change H A) = A :=
  G.symm.change_symm_change H.symm A
theorem change_eq_iff (A:Matrix n q K) (B:Matrix m p K) :
    G.change H A = B ↔ A = G.symm.change H.symm B:= by
  constructor <;> rintro rfl <;> simp
theorem change_mul_mat (A:Matrix n q K) :
    G.change H A * H.mat = G.mat * A:= by
  classical
  rw [change,Matrix.mul_assoc,inv_mat,Matrix.mul_one]
theorem change_eq_iff_comm (A:Matrix n q K) (B:Matrix m p K) :
    G.change H A = B ↔ G.mat * A = B * H.mat:= by
  classical
  constructor
  · rintro rfl; rw [change_mul_mat]
  · intro h; rw [change,h,Matrix.mul_assoc,mat_inv,Matrix.mul_one]
theorem perm_change (e:n ≃ m) (f:q ≃ p) (A:Matrix n q K) :
    (perm K e).change (perm K f) A = reindex e f A:= by
  rw [change,perm_mat,perm_inv,basisMap_mul,mul_basisMap]
  rfl
@[simp]
theorem change_one [DecidableEq m] [DecidableEq n] :
    G.change G 1 = 1:= by simp [change]
theorem change_mul (J:Coord r s K) (A:Matrix n q K) (B:Matrix q s K) :
    G.change J (A * B) = G.change H A * H.change J B:= by
  rw [change_eq_iff_comm,Matrix.mul_assoc,change_mul_mat,← Matrix.mul_assoc _ _ B,
      ← Matrix.mul_assoc,change_mul_mat]
theorem change_list_prod [DecidableEq m] [DecidableEq n] (l:List ι)
    (A:ι→ Matrix n n K) :
    G.change G (l.map A).prod = (l.map fun i => G.change G (A i)).prod:= by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,
                        G.change_mul G,ih]
@[simp] theorem change_zero:G.change H 0 = 0:= by simp [change]
theorem change_add (A B:Matrix n q K) :
    G.change H (A + B) = G.change H A + G.change H B:= by
  simp only [change,Matrix.mul_add,Matrix.add_mul]
theorem change_sum (t:Finset ι) (A:ι→ Matrix n q K) :
    G.change H (∑ i ∈ t,A i) = ∑ i ∈ t,G.change H (A i):= by
  simp only [change,Matrix.mul_sum,Matrix.sum_mul]
variable [Semiring L] {F:Type*} [FunLike F K L] [RingHomClass F K L]
public def map (σ:F):Coord m n L where
  mat:= G.mat.map σ
  inv:= G.inv.map σ
  mat_inv:= by intro; rw [← Matrix.map_mul,mat_inv,Matrix.map_one] <;> simp
  inv_mat:= by intro; rw [← Matrix.map_mul,inv_mat,Matrix.map_one] <;> simp
@[simp] theorem _root_.OAT.MatrixApprox.Coord.map_mat.{_su0,_su1,_su2,_su3,_su4}:∀ {K:Type _su0} {L:Type _su1} {m:Type _su2} {n:Type _su3} [inst:Fintype.{_su2} m] [inst_1:Fintype.{_su3} n] [inst_2:Semiring.{_su0} K] (G:OAT.MatrixApprox.Coord.{_su2,_su3,_su0} m n K) [inst_3:Semiring.{_su1} L] {F:Type _su4} [inst_4:FunLike.{_su4 + 1,_su0 + 1,_su1 + 1} F K L] [inst_5:RingHomClass.{_su4,_su0,_su1} F K L] (σ:F),Eq.{max (max (_su1 + 1) (_su2 + 1)) (_su3 + 1)} (OAT.MatrixApprox.Coord.mat.{_su2,_su3,_su1} (OAT.MatrixApprox.Coord.map.{_su0,_su1,_su2,_su3,_su4} G σ)) (Matrix.map.{_su0,_su1,_su2,_su3} (OAT.MatrixApprox.Coord.mat.{_su2,_su3,_su0} G) ⇑σ):= by intros; rfl
@[simp] theorem _root_.OAT.MatrixApprox.Coord.map_inv.{_su0,_su1,_su2,_su3,_su4}:∀ {K:Type _su0} {L:Type _su1} {m:Type _su2} {n:Type _su3} [inst:Fintype.{_su2} m] [inst_1:Fintype.{_su3} n] [inst_2:Semiring.{_su0} K] (G:OAT.MatrixApprox.Coord.{_su2,_su3,_su0} m n K) [inst_3:Semiring.{_su1} L] {F:Type _su4} [inst_4:FunLike.{_su4 + 1,_su0 + 1,_su1 + 1} F K L] [inst_5:RingHomClass.{_su4,_su0,_su1} F K L] (σ:F),Eq.{max (max (_su1 + 1) (_su2 + 1)) (_su3 + 1)} (OAT.MatrixApprox.Coord.inv.{_su2,_su3,_su1} (OAT.MatrixApprox.Coord.map.{_su0,_su1,_su2,_su3,_su4} G σ)) (Matrix.map.{_su0,_su1,_su3,_su2} (OAT.MatrixApprox.Coord.inv.{_su2,_su3,_su0} G) ⇑σ):= by intros; rfl
theorem map_change (A:Matrix n q K) (σ:F) :
    (G.change H A).map σ = (G.map σ).change (H.map σ) (A.map σ):= by
  rw [change,Matrix.map_mul,Matrix.map_mul]
  rfl
end
theorem change_msteps {R:Type} [Semiring R]
    {μ ν:ℕ→ Type} [∀ i,Fintype (μ i)] [∀ i,Fintype (ν i)]
    [DecidableEq (μ 0)] [DecidableEq (ν 0)]
    (G:∀ i,Coord (μ i) (ν i) R)
    (A:∀ i,Matrix (ν (i+1)) (ν i) R) (k:ℕ) :
    (G k).change (G 0) (msteps A k) =
      msteps (fun i => (G (i+1)).change (G i) (A i)) k:= by
  rw [change_eq_iff_comm]
  apply msteps_comm (fun i => (G i).mat)
  exact fun i _ => ((G _).change_mul_mat (G _) (A i)).symm
theorem change_sub [Ring K] (G:Coord m n K) (H:Coord p q K)
    (A B:Matrix n q K) :
    G.change H (A - B) = G.change H A - G.change H B:= by
  simp only [change,Matrix.mul_sub,Matrix.sub_mul]
section
variable [CommSemiring K]
public def toLinearEquiv (G:Coord m n K):(n→ K) ≃ₗ[K] (m→ K) :=
  LinearEquiv.ofLinearMap G.mat.mulVecLin G.inv.mulVecLin
    (by classical rw [← mulVecLin_mul,mat_inv,mulVecLin_one])
    (by classical rw [← mulVecLin_mul,inv_mat,mulVecLin_one])
theorem toLinearEquiv_apply (G:Coord m n K) (v:n→ K) :
    G.toLinearEquiv v = G.mat *ᵥ v:= rfl
public def equivLinearEquiv [DecidableEq m] [DecidableEq n] :
    Coord m n K ≃ ((n→ K) ≃ₗ[K] (m→ K)) where
  toFun:= toLinearEquiv
  invFun f:= of (LinearMap.toMatrix' f) (LinearMap.toMatrix' f.symm)
    (by rw [← LinearMap.toMatrix'_comp]; simp)
    (by rw [← LinearMap.toMatrix'_comp]; simp)
  left_inv G:= ext (LinearMap.toMatrix'_toLin' G.mat)
  right_inv f:= LinearEquiv.ext fun v =>
    LinearMap.congr_fun (Matrix.toLin'_toMatrix' f.toLinearMap) v
theorem card [StrongRankCondition K] (G:Coord m n K) :
    Fintype.card m = Fintype.card n:= by
  simpa using G.toLinearEquiv.finrank_eq.symm
theorem change_smul (G:Coord m n K) (H:Coord p q K)
    (a:K) (A:Matrix n q K) :
    G.change H (a • A) = a • G.change H A:= by
  rw [change,change,Matrix.mul_smul,Matrix.smul_mul]
public def kronecker (G:Coord m n K) (H:Coord p q K) :
    Coord (m × p) (n × q) K:= by
  classical
  exact of (G.mat ⊗ₖ H.mat) (G.inv ⊗ₖ H.inv)
    (by rw [← mul_kronecker_mul,mat_inv,mat_inv,one_kronecker_one])
    (by rw [← mul_kronecker_mul,inv_mat,inv_mat,one_kronecker_one])
@[simp] theorem _root_.OAT.MatrixApprox.Coord.kronecker_mat.{_su0,_su1,_su2,_su3,_su4}:∀ {K:Type _su0} {m:Type _su1} {n:Type _su2} {p:Type _su3} {q:Type _su4} [inst:Fintype.{_su1} m] [inst_1:Fintype.{_su2} n] [inst_2:Fintype.{_su3} p] [inst_3:Fintype.{_su4} q] [inst_4:CommSemiring.{_su0} K] (G:OAT.MatrixApprox.Coord.{_su1,_su2,_su0} m n K) (H:OAT.MatrixApprox.Coord.{_su3,_su4,_su0} p q K),Eq.{max (max (max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)) (_su3 + 1)) (_su4 + 1)} (OAT.MatrixApprox.Coord.mat.{max _su1 _su3,max _su2 _su4,_su0} (OAT.MatrixApprox.Coord.kronecker.{_su0,_su1,_su2,_su3,_su4} G H)) (Matrix.kroneckerMap.{_su0,_su0,_su0,_su1,_su2,_su3,_su4} (fun x1 x2 => HMul.hMul.{_su0,_su0,_su0} x1 x2) (OAT.MatrixApprox.Coord.mat.{_su1,_su2,_su0} G) (OAT.MatrixApprox.Coord.mat.{_su3,_su4,_su0} H)):= by intros; rfl
@[simp] theorem _root_.OAT.MatrixApprox.Coord.kronecker_inv.{_su0,_su1,_su2,_su3,_su4}:∀ {K:Type _su0} {m:Type _su1} {n:Type _su2} {p:Type _su3} {q:Type _su4} [inst:Fintype.{_su1} m] [inst_1:Fintype.{_su2} n] [inst_2:Fintype.{_su3} p] [inst_3:Fintype.{_su4} q] [inst_4:CommSemiring.{_su0} K] (G:OAT.MatrixApprox.Coord.{_su1,_su2,_su0} m n K) (H:OAT.MatrixApprox.Coord.{_su3,_su4,_su0} p q K),Eq.{max (max (max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)) (_su3 + 1)) (_su4 + 1)} (OAT.MatrixApprox.Coord.inv.{max _su1 _su3,max _su2 _su4,_su0} (OAT.MatrixApprox.Coord.kronecker.{_su0,_su1,_su2,_su3,_su4} G H)) (Matrix.kroneckerMap.{_su0,_su0,_su0,_su2,_su1,_su4,_su3} (fun x1 x2 => HMul.hMul.{_su0,_su0,_su0} x1 x2) (OAT.MatrixApprox.Coord.inv.{_su1,_su2,_su0} G) (OAT.MatrixApprox.Coord.inv.{_su3,_su4,_su0} H)):= by intros; rfl
theorem kronecker_change {t u:Type*} [Fintype t] [Fintype u]
    (G:Coord m n K) (H:Coord p q K)
    (J:Coord r s K) (I:Coord t u K)
    (A:Matrix n s K) (B:Matrix q u K) :
    (G.kronecker H).change (J.kronecker I) (A ⊗ₖ B) =
      G.change J A ⊗ₖ H.change I B:= by
  simp only [change,kronecker_mat,kronecker_inv,mul_kronecker_mul]
theorem kronecker_comp (G:Coord m n K) (H:Coord p q K)
    (J:Coord n r K) (I:Coord q s K) :
    (G.kronecker H).comp (J.kronecker I) =
      (G.comp J).kronecker (H.comp I) :=
  ext (mul_kronecker_mul ..).symm
public def transpose (G:Coord m n K):Coord n m K where
  mat:= G.matᵀ
  inv:= G.invᵀ
  mat_inv:= by intro; rw [← transpose_mul,inv_mat,transpose_one]
  inv_mat:= by intro; rw [← transpose_mul,mat_inv,transpose_one]
@[simp] theorem _root_.OAT.MatrixApprox.Coord.transpose_mat.{_su0,_su1,_su2}:∀ {K:Type _su0} {m:Type _su1} {n:Type _su2} [inst:Fintype.{_su1} m] [inst_1:Fintype.{_su2} n] [inst_2:CommSemiring.{_su0} K] (G:OAT.MatrixApprox.Coord.{_su1,_su2,_su0} m n K),Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAT.MatrixApprox.Coord.mat.{_su2,_su1,_su0} (OAT.MatrixApprox.Coord.transpose.{_su0,_su1,_su2} G)) (Matrix.transpose.{_su0,_su1,_su2} (OAT.MatrixApprox.Coord.mat.{_su1,_su2,_su0} G)):= by intros; rfl
@[simp] theorem _root_.OAT.MatrixApprox.Coord.transpose_inv.{_su0,_su1,_su2}:∀ {K:Type _su0} {m:Type _su1} {n:Type _su2} [inst:Fintype.{_su1} m] [inst_1:Fintype.{_su2} n] [inst_2:CommSemiring.{_su0} K] (G:OAT.MatrixApprox.Coord.{_su1,_su2,_su0} m n K),Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAT.MatrixApprox.Coord.inv.{_su2,_su1,_su0} (OAT.MatrixApprox.Coord.transpose.{_su0,_su1,_su2} G)) (Matrix.transpose.{_su0,_su2,_su1} (OAT.MatrixApprox.Coord.inv.{_su1,_su2,_su0} G)):= by intros; rfl
theorem transpose_change (G:Coord m n K) (H:Coord p q K)
    (A:Matrix n q K) :
    (G.change H A)ᵀ = H.symm.transpose.change G.symm.transpose Aᵀ:= by
  rw [change,transpose_mul,transpose_mul,← Matrix.mul_assoc]; rfl
end
section
variable [Semiring K]
public def ofUnits [DecidableEq m] (U:(Matrix m m K)ˣ):Coord m m K :=
  of U (↑U⁻¹) U.mul_inv U.inv_mul
@[simp] theorem _root_.OAT.MatrixApprox.Coord.ofUnits_mat.{_su0,_su1}:∀ {K:Type _su0} {m:Type _su1} [inst:Fintype.{_su1} m] [inst_1:Semiring.{_su0} K] [inst_2:DecidableEq.{_su1 + 1} m] (U:Units.{max _su0 _su1} (Matrix.{_su1,_su1,_su0} m m K)),Eq.{max (_su0 + 1) (_su1 + 1)} (OAT.MatrixApprox.Coord.mat.{_su1,_su1,_su0} (OAT.MatrixApprox.Coord.ofUnits.{_su0,_su1} U)) ↑U:= by intros; rfl
@[simp] theorem _root_.OAT.MatrixApprox.Coord.ofUnits_inv.{_su0,_su1}:∀ {K:Type _su0} {m:Type _su1} [inst:Fintype.{_su1} m] [inst_1:Semiring.{_su0} K] [inst_2:DecidableEq.{_su1 + 1} m] (U:Units.{max _su0 _su1} (Matrix.{_su1,_su1,_su0} m m K)),Eq.{max (_su0 + 1) (_su1 + 1)} (OAT.MatrixApprox.Coord.inv.{_su1,_su1,_su0} (OAT.MatrixApprox.Coord.ofUnits.{_su0,_su1} U)) ↑(Inv.inv.{max _su0 _su1} U):= by intros; rfl
public def units [DecidableEq m] (G:Coord m m K):(Matrix m m K)ˣ :=
  ⟨G.mat,G.inv,G.mat_inv,G.inv_mat⟩
variable [DecidableEq ι] [Fintype ι]
public def blockDiagonal (G:ι→ Coord m n K):Coord (m × ι) (n × ι) K:= by
  classical
  refine of (Matrix.blockDiagonal fun i => (G i).mat)
    (Matrix.blockDiagonal fun i => (G i).inv) ?_ ?_
  · rw [← blockDiagonal_mul,← blockDiagonal_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← blockDiagonal_mul,← blockDiagonal_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)
@[simp] theorem _root_.OAT.MatrixApprox.Coord.blockDiagonal_inv.{_su0,_su1,_su2,_su3}:∀ {K:Type _su0} {m:Type _su1} {n:Type _su2} {ι:Type _su3} [inst:Fintype.{_su1} m] [inst_1:Fintype.{_su2} n] [inst_2:Semiring.{_su0} K] [inst_3:DecidableEq.{_su3 + 1} ι] [inst_4:Fintype.{_su3} ι] (G:ι→ OAT.MatrixApprox.Coord.{_su1,_su2,_su0} m n K),Eq.{max (max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)) (_su3 + 1)} (OAT.MatrixApprox.Coord.inv.{max _su1 _su3,max _su2 _su3,_su0} (OAT.MatrixApprox.Coord.blockDiagonal.{_su0,_su1,_su2,_su3} G)) (Matrix.blockDiagonal.{_su2,_su1,_su3,_su0} fun i => OAT.MatrixApprox.Coord.inv.{_su1,_su2,_su0} (G i)):= by intros; rfl
@[simp] theorem _root_.OAT.MatrixApprox.Coord.blockDiagonal_mat.{_su0,_su1,_su2,_su3}:∀ {K:Type _su0} {m:Type _su1} {n:Type _su2} {ι:Type _su3} [inst:Fintype.{_su1} m] [inst_1:Fintype.{_su2} n] [inst_2:Semiring.{_su0} K] [inst_3:DecidableEq.{_su3 + 1} ι] [inst_4:Fintype.{_su3} ι] (G:ι→ OAT.MatrixApprox.Coord.{_su1,_su2,_su0} m n K),Eq.{max (max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)) (_su3 + 1)} (OAT.MatrixApprox.Coord.mat.{max _su1 _su3,max _su2 _su3,_su0} (OAT.MatrixApprox.Coord.blockDiagonal.{_su0,_su1,_su2,_su3} G)) (Matrix.blockDiagonal.{_su1,_su2,_su3,_su0} fun i => OAT.MatrixApprox.Coord.mat.{_su1,_su2,_su0} (G i)):= by intros; rfl
theorem blockDiagonal_change (G:ι→ Coord m n K) (H:ι→ Coord p q K)
    (A:ι→ Matrix n q K) :
    (blockDiagonal G).change (blockDiagonal H) (Matrix.blockDiagonal A) =
      Matrix.blockDiagonal (fun i => (G i).change (H i) (A i)):= by
  rw [change,blockDiagonal_mat,blockDiagonal_inv,
    ← blockDiagonal_mul,← blockDiagonal_mul]; rfl
variable {μ ν ρ τ:ι→ Type*}
  [∀ i,Fintype (μ i)] [∀ i,Fintype (ν i)]
  [∀ i,Fintype (ρ i)] [∀ i,Fintype (τ i)]
public def blockDiagonal' (G:∀ i,Coord (μ i) (ν i) K) :
    Coord (Σ i,μ i) (Σ i,ν i) K:= by
  classical
  refine of (Matrix.blockDiagonal' fun i => (G i).mat)
    (Matrix.blockDiagonal' fun i => (G i).inv) ?_ ?_
  · rw [← blockDiagonal'_mul,← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← blockDiagonal'_mul,← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)
@[simp] theorem _root_.OAT.MatrixApprox.Coord.blockDiagonal'_mat.{_su0,_su1,_su2,_su3}:∀ {K:Type _su0} {ι:Type _su1} [inst:Semiring.{_su0} K] [inst_1:DecidableEq.{_su1 + 1} ι] [inst_2:Fintype.{_su1} ι] {μ:ι→ Type _su2} {ν:ι→ Type _su3} [inst_3:(i:ι)→ Fintype.{_su2} (μ i)] [inst_4:(i:ι)→ Fintype.{_su3} (ν i)] (G:(i:ι)→ OAT.MatrixApprox.Coord.{_su2,_su3,_su0} (μ i) (ν i) K),Eq.{max (max (max (_su0 + 1) (_su2 + 1)) (_su3 + 1)) (_su1 + 1)} (OAT.MatrixApprox.Coord.mat.{max _su2 _su1,max _su3 _su1,_su0} (OAT.MatrixApprox.Coord.blockDiagonal'.{_su0,_su1,_su2,_su3} G)) (Matrix.blockDiagonal'.{_su1,_su2,_su3,_su0} fun i => OAT.MatrixApprox.Coord.mat.{_su2,_su3,_su0} (G i)):= by intros; rfl
@[simp] theorem _root_.OAT.MatrixApprox.Coord.blockDiagonal'_inv.{_su0,_su1,_su2,_su3}:∀ {K:Type _su0} {ι:Type _su1} [inst:Semiring.{_su0} K] [inst_1:DecidableEq.{_su1 + 1} ι] [inst_2:Fintype.{_su1} ι] {μ:ι→ Type _su2} {ν:ι→ Type _su3} [inst_3:(i:ι)→ Fintype.{_su2} (μ i)] [inst_4:(i:ι)→ Fintype.{_su3} (ν i)] (G:(i:ι)→ OAT.MatrixApprox.Coord.{_su2,_su3,_su0} (μ i) (ν i) K),Eq.{max (max (max (_su0 + 1) (_su2 + 1)) (_su3 + 1)) (_su1 + 1)} (OAT.MatrixApprox.Coord.inv.{max _su2 _su1,max _su3 _su1,_su0} (OAT.MatrixApprox.Coord.blockDiagonal'.{_su0,_su1,_su2,_su3} G)) (Matrix.blockDiagonal'.{_su1,_su3,_su2,_su0} fun i => OAT.MatrixApprox.Coord.inv.{_su2,_su3,_su0} (G i)):= by intros; rfl
theorem blockDiagonal'_change (G:∀ i,Coord (μ i) (ν i) K)
    (H:∀ i,Coord (ρ i) (τ i) K) (A:∀ i,Matrix (ν i) (τ i) K) :
    (blockDiagonal' G).change (blockDiagonal' H) (Matrix.blockDiagonal' A) =
      Matrix.blockDiagonal' (fun i => (G i).change (H i) (A i)):= by
  rw [change,blockDiagonal'_mat,blockDiagonal'_inv,
    ← blockDiagonal'_mul,← blockDiagonal'_mul]; rfl
end
section
variable [Field K]
public def ofRightInv [DecidableEq m] (A B:Matrix m m K) (h:A * B = 1) :
    Coord m m K :=
  of A B h (mul_eq_one_comm.mp h)
public def diagonal [DecidableEq m] (f:m→ K) (hf:∀ i,f i ≠ 0) :
    Coord m m K :=
  ofRightInv (Matrix.diagonal f) (Matrix.diagonal fun i => (f i)⁻¹)
    (by rw [diagonal_mul_diagonal]; simp [hf])
@[simp] theorem _root_.OAT.MatrixApprox.Coord.diagonal_inv.{_su0,_su1}:∀ {K:Type _su0} {m:Type _su1} [inst:Fintype.{_su1} m] [inst_1:Field.{_su0} K] [inst_2:DecidableEq.{_su1 + 1} m] (f:m→ K) (hf:∀ (i:m),Ne.{_su0 + 1} (f i) 0),Eq.{max (_su0 + 1) (_su1 + 1)} (OAT.MatrixApprox.Coord.inv.{_su1,_su1,_su0} (OAT.MatrixApprox.Coord.diagonal.{_su0,_su1} f hf)) (Matrix.diagonal.{_su0,_su1} fun i => Inv.inv.{_su0} (f i)):= by intros; rfl
@[simp] theorem _root_.OAT.MatrixApprox.Coord.diagonal_mat.{_su0,_su1}:∀ {K:Type _su0} {m:Type _su1} [inst:Fintype.{_su1} m] [inst_1:Field.{_su0} K] [inst_2:DecidableEq.{_su1 + 1} m] (f:m→ K) (hf:∀ (i:m),Ne.{_su0 + 1} (f i) 0),Eq.{max (_su0 + 1) (_su1 + 1)} (OAT.MatrixApprox.Coord.mat.{_su1,_su1,_su0} (OAT.MatrixApprox.Coord.diagonal.{_su0,_su1} f hf)) (Matrix.diagonal.{_su0,_su1} f):= by intros; rfl
theorem diagonal_change_apply [DecidableEq m] [DecidableEq n]
    (f:m→ K) (g:n→ K) (hf:∀ i,f i ≠ 0) (hg:∀ j,g j ≠ 0)
    (A:Matrix m n K) (i j) :
    (diagonal f hf).change (diagonal g hg) A i j = f i * A i j * (g j)⁻¹:= by
  rw [change,diagonal_mat,diagonal_inv,mul_diagonal,diagonal_mul]
theorem rank_change (G:Coord m n K) (H:Coord p q K) (A:Matrix n q K) :
    (G.change H A).rank = A.rank:= by
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · conv_lhs => rw [← G.symm_change_change H A]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
end
section
variable [Fintype ι] [DecidableEq ι]
theorem kronecker_refl [CommSemiring K] (G:Coord m n K) :
    G.kronecker (refl K ι) = blockDiagonal (fun _ => G):= by
  apply ext; rw [kronecker_mat,refl_mat,kronecker_one]; rfl
theorem blockDiagonal_diagonal [Field K] [DecidableEq m] (d:ι→ m→ K)
    (hd:∀ i x,d i x ≠ 0) :
    blockDiagonal (fun i => diagonal (d i) (hd i)) =
      diagonal (fun x:m × ι => d x.2 x.1) (fun x => hd x.2 x.1) :=
  ext (Matrix.blockDiagonal_diagonal d)
theorem blockDiagonal_comp [Semiring K] (G:ι→ Coord m n K) (H:ι→ Coord n p K) :
    blockDiagonal (fun i => (G i).comp (H i)) =
      (blockDiagonal G).comp (blockDiagonal H) :=
  ext (blockDiagonal_mul (fun i => (G i).mat) (fun i => (H i).mat))
end
end Coord
omit [Fintype m] [Fintype r] [Fintype p] [Fintype s] in
theorem reindex_mul [Semiring K] (e:m ≃ p) (f:n ≃ q) (g:r ≃ s)
    (A:Matrix m n K) (B:Matrix n r K) :
    reindex e g (A * B) = reindex e f A * reindex f g B :=
  (submatrix_mul_equiv A B _ f.symm _).symm
omit [Fintype m] [Fintype n] in
theorem reindex_one [One K] [Zero K] [DecidableEq m] [DecidableEq n] (e:m ≃ n) :
    reindex e e (1:Matrix m m K) = 1:= by
  ext; simp only [reindex_apply,submatrix_apply,one_apply,EmbeddingLike.apply_eq_iff_eq]
omit [Fintype m] [Fintype n] [Fintype p] [Fintype q] in
theorem map_reindex (e:m ≃ p) (f:n ≃ q) (A:Matrix m n K) (σ:K→ L) :
    (reindex e f A).map σ = reindex e f (A.map σ):= rfl
namespace Coord
section
variable [Semiring K]
public def reindex (G:Coord m n K) (e:m ≃ p) (f:n ≃ q):Coord p q K:= by
  classical
  exact of (Matrix.reindex e f G.mat) (Matrix.reindex f e G.inv)
    (by rw [← reindex_mul,mat_inv,reindex_one])
    (by rw [← reindex_mul,inv_mat,reindex_one])
@[simp] theorem _root_.OAT.MatrixApprox.Coord.reindex_mat.{_su0,_su1,_su2,_su3,_su4}:∀ {K:Type _su0} {m:Type _su1} {n:Type _su2} {p:Type _su3} {q:Type _su4} [inst:Fintype.{_su1} m] [inst_1:Fintype.{_su2} n] [inst_2:Fintype.{_su3} p] [inst_3:Fintype.{_su4} q] [inst_4:Semiring.{_su0} K] (G:OAT.MatrixApprox.Coord.{_su1,_su2,_su0} m n K) (e:Equiv.{_su1 + 1,_su3 + 1} m p) (f:Equiv.{_su2 + 1,_su4 + 1} n q),Eq.{max (max (_su0 + 1) (_su3 + 1)) (_su4 + 1)} (OAT.MatrixApprox.Coord.mat.{_su3,_su4,_su0} (OAT.MatrixApprox.Coord.reindex.{_su0,_su1,_su2,_su3,_su4} G e f)) ((Matrix.reindex.{_su0,_su3,_su1,_su2,_su4} e f) (OAT.MatrixApprox.Coord.mat.{_su1,_su2,_su0} G)):= by intros; rfl
@[simp] theorem _root_.OAT.MatrixApprox.Coord.reindex_inv.{_su0,_su1,_su2,_su3,_su4}:∀ {K:Type _su0} {m:Type _su1} {n:Type _su2} {p:Type _su3} {q:Type _su4} [inst:Fintype.{_su1} m] [inst_1:Fintype.{_su2} n] [inst_2:Fintype.{_su3} p] [inst_3:Fintype.{_su4} q] [inst_4:Semiring.{_su0} K] (G:OAT.MatrixApprox.Coord.{_su1,_su2,_su0} m n K) (e:Equiv.{_su1 + 1,_su3 + 1} m p) (f:Equiv.{_su2 + 1,_su4 + 1} n q),Eq.{max (max (_su0 + 1) (_su3 + 1)) (_su4 + 1)} (OAT.MatrixApprox.Coord.inv.{_su3,_su4,_su0} (OAT.MatrixApprox.Coord.reindex.{_su0,_su1,_su2,_su3,_su4} G e f)) ((Matrix.reindex.{_su0,_su4,_su2,_su1,_su3} f e) (OAT.MatrixApprox.Coord.inv.{_su1,_su2,_su0} G)):= by intros; rfl
theorem reindex_change {t u:Type*} [Fintype t] [Fintype u]
    (G:Coord m n K) (H:Coord p q K)
    (e:m ≃ r) (f:n ≃ s) (g:p ≃ t) (h:q ≃ u) (A:Matrix n q K) :
    (G.reindex e f).change (H.reindex g h) (Matrix.reindex f h A) =
      Matrix.reindex e g (G.change H A):= by
  rw [change,reindex_mat,reindex_inv,← reindex_mul,← reindex_mul]; rfl
end
end Coord
variable {a b c d:ℝ}
theorem LowRank.change [Field K] {A:Matrix n q K} (h:LowRank d A)
    (G:Coord m n K) (H:Coord p q K) :
    LowRank d (G.change H A):= by
  simpa only [LowRank,Coord.rank_change]
variable [NormedField K]
omit [Fintype m] [Fintype n] [Fintype p] [Fintype q] in
theorem MatSmall.kronecker {A:Matrix m n K} {B:Matrix p q K}
    (h:MatSmall a A) (h':MatSmall b B) :
    MatSmall (a + b) (A ⊗ₖ B) :=
  fun i j => norm_mul_le_exp (h i.1 j.1) (h' i.2 j.2)
namespace Coord
variable {G:Coord m n K}
theorem Small.mono (h:G.Small a) (hab:a ≤ b):G.Small b :=
  ⟨h.1.mono hab,h.2.mono hab⟩
theorem Small.symm (h:G.Small a):G.symm.Small a :=
  ⟨h.2,h.1⟩
theorem Small.transpose (h:G.Small a):G.transpose.Small a :=
  ⟨h.1.transpose,h.2.transpose⟩
theorem Small.comp {H:Coord n p K}
    (h:G.Small a) (h':H.Small b) :
    (G.comp H).Small (a + b + log (Fintype.card n)) :=
  ⟨h.1.mul h'.1,by rw [add_comm a]; exact h'.2.mul h.2⟩
theorem Small.reindex (h:G.Small a) (e:m ≃ p) (f:n ≃ q) :
    (G.reindex e f).Small a :=
  ⟨h.1.reindex e f,h.2.reindex f e⟩
theorem Small.kronecker {H:Coord p q K}
    (h:G.Small a) (h':H.Small b) :
    (G.kronecker H).Small (a + b) :=
  ⟨h.1.kronecker h'.1,h.2.kronecker h'.2⟩
theorem perm_small (e:n ≃ m):(perm K e).Small 0 :=
  ⟨basisMap_small e,basisMap_small e.symm⟩
theorem refl_small:(refl K m).Small 0:= perm_small (.refl _)
theorem diagonal_small [DecidableEq m] {f:m→ K} {hf:∀ i,f i ≠ 0}
    (h:∀ i,‖f i‖ ≤ exp a) (h':∀ i,‖(f i)⁻¹‖ ≤ exp a) :
    (diagonal f hf).Small a :=
  ⟨MatSmall.diagonal h,MatSmall.diagonal h'⟩
variable [DecidableEq ι] [Fintype ι]
theorem blockDiagonal_small {G:ι→ Coord m n K}
    (h:∀ i,(G i).Small a) :
    (blockDiagonal G).Small a :=
  ⟨MatSmall.blockDiagonal (fun i => (h i).1),MatSmall.blockDiagonal (fun i => (h i).2)⟩
theorem blockDiagonal'_small {μ ν:ι→ Type*}
    [∀ i,Fintype (μ i)] [∀ i,Fintype (ν i)]
    {G:∀ i,Coord (μ i) (ν i) K}
    (h:∀ i,(G i).Small a) :
    (blockDiagonal' G).Small a :=
  ⟨MatSmall.blockDiagonal' (fun i => (h i).1),MatSmall.blockDiagonal' (fun i => (h i).2)⟩
end Coord
variable {A B:Matrix n q K} {G:Coord m n K} {H:Coord p q K}
theorem MatSmall.change (h:MatSmall a A) (hG:G.Small b) (hH:H.Small c) :
    MatSmall (b + a + log (Fintype.card n) + c + log (Fintype.card q)) (G.change H A) :=
  (hG.1.mul h).mul hH.2
theorem Near.change (h:Near d a A B) (hG:G.Small b) (hH:H.Small c) :
    Near d (b + a + log (Fintype.card n) + c + log (Fintype.card q))
      (G.change H A) (G.change H B) :=
  (h.mul_left hG.1).mul_right hH.2
end OAT.MatrixApprox
end
end
end

-- MatrixApprox.Tensor
section
section
noncomputable section
namespace OAT.MatrixApprox
open Matrix
open Real (exp log)
open scoped Kronecker
variable {K:Type*}
section binary
variable {m n p q:Type*}
  {A A':Matrix m n K} {B B':Matrix p q K}
  {r s a b e f:ℝ}
theorem map_kronecker {L:Type*} [Mul K] [Mul L]
    {F:Type*} [FunLike F K L] [MulHomClass F K L]
    (A:Matrix m n K) (B:Matrix p q K) (σ:F) :
    (A ⊗ₖ B).map σ = A.map σ ⊗ₖ B.map σ :=
  Matrix.ext fun _ _ => map_mul σ _ _
theorem sub_kronecker [Ring K] (A A':Matrix m n K) (B:Matrix p q K) :
    (A - A') ⊗ₖ B = A ⊗ₖ B - A' ⊗ₖ B :=
  Matrix.ext fun _ _ => sub_mul ..
theorem kronecker_sub [Ring K] (A:Matrix m n K) (B B':Matrix p q K) :
    A ⊗ₖ (B - B') = A ⊗ₖ B - A ⊗ₖ B' :=
  Matrix.ext fun _ _ => mul_sub ..
variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]
namespace LowRank
variable [Field K]
theorem kronecker (h:LowRank r A) (h':LowRank s B) :
    LowRank (r * s) (A ⊗ₖ B):= by
  rw [LowRank,rank_kronecker,Nat.cast_mul]
  exact mul_le_mul h h' (Nat.cast_nonneg _) h.nonneg
theorem kronecker_sub_kronecker (h:LowRank r (A - A')) (h':LowRank s (B - B')) :
    LowRank (r * Fintype.card q + Fintype.card n * s) (A ⊗ₖ B - A' ⊗ₖ B'):= by
  simpa only [sub_kronecker,kronecker_sub,sub_add_sub_cancel] using
    (h.kronecker (width B)).add ((width A').kronecker h')
end LowRank
namespace Near
variable [NormedField K]
theorem kronecker_right_of_rank (h:Near r e A A') (hB:MatSmall b B) (kB:LowRank s B) :
    Near (r * s) (e + b) (A ⊗ₖ B) (A' ⊗ₖ B):= by
  obtain ⟨X,hX,g⟩:= h
  exact ⟨_,hX.kronecker kB,by simpa only [sub_kronecker] using g.kronecker hB⟩
theorem kronecker_left_of_rank (h:Near s f B B') (hA:MatSmall a A) (kA:LowRank r A) :
    Near (r * s) (a + f) (A ⊗ₖ B) (A ⊗ₖ B'):= by
  obtain ⟨X,hX,g⟩:= h
  exact ⟨_,kA.kronecker hX,by simpa only [kronecker_sub] using hA.kronecker g⟩
theorem kronecker_right (h:Near r e A A') (hB:MatSmall b B) :
    Near (r * Fintype.card q) (e + b) (A ⊗ₖ B) (A' ⊗ₖ B) :=
  h.kronecker_right_of_rank hB (LowRank.width B)
theorem kronecker_left (h:Near s f B B') (hA:MatSmall a A) :
    Near (Fintype.card n * s) (a + f) (A ⊗ₖ B) (A ⊗ₖ B') :=
  h.kronecker_left_of_rank hA (LowRank.width A)
theorem kronecker_cross (h:Near r e A A') (h':Near s f B B')
    (hA:MatSmall a A') (hB:MatSmall b B) :
    Near (r * Fintype.card q + Fintype.card n * s)
      (max (e + b) (a + f) + 1) (A ⊗ₖ B) (A' ⊗ₖ B') :=
  (h.kronecker_right hB).trans (h'.kronecker_left hA)
theorem kronecker (h:Near r e A A') (h':Near s f B B')
    (hA:MatSmall a A) (hB:MatSmall b B) :
    Near (r * Fintype.card q + Fintype.card n * s)
      (max (e + b) (max (a + f) (e + f)) + 2) (A ⊗ₖ B) (A' ⊗ₖ B'):= by
  obtain ⟨C,hC,rC⟩:= h.corrected
  obtain ⟨D,hD,rD⟩:= h'.corrected
  refine of_corrected ?_ (rC.kronecker_sub_kronecker rD)
  have hCs:MatSmall (max a e + 1) C:= by simpa using hA.sub hC
  have hsum:= (hC.kronecker hB).add (hCs.kronecker hD)
  rw [sub_kronecker,kronecker_sub,sub_add_sub_cancel] at hsum
  exact hsum.mono (by simpa only [add_zero] using error_arithmetic a b e f 0)
theorem kronecker_rel {c:ℝ}
    (h:Near (r * Fintype.card n) (a - c) A A')
    (h':Near (s * Fintype.card q) (b - c) B B')
    (hA:MatSmall a A) (hB:MatSmall b B) (hc:0 ≤ c) :
    Near ((r + s) * Fintype.card (n × q)) (a + b + 2 - c) (A ⊗ₖ B) (A' ⊗ₖ B'):= by
  refine (h.kronecker h' hA hB).mono ?_ ?_
  · rw [Fintype.card_prod,Nat.cast_mul]; exact le_of_eq (by ring)
  · rw [max_eq_left (show a - c + (b - c) ≤ a + (b - c) by linarith),
        max_eq_left (show a + (b - c) ≤ a - c + b by linarith)]
    linarith
end Near
end binary
section pi
variable {ι:Type*} [Fintype ι] {m n:ι→ Type*}
variable {A B:∀ i,Matrix (m i) (n i) K} {r a:ι→ ℝ}
theorem telescoping {M:ι→ Type*} {N:Type*}
    [Semiring K] [∀ i,AddCommGroup (M i)] [AddCommGroup N]
    [∀ i,Module K (M i)] [Module K N]
    (f:MultilinearMap K M N) (A B:∀ i,M i) :
    ∃ D:ι→ ∀ i,M i,
      (∀ i,D i i = A i - B i) ∧
      (∀ i j,j ≠ i→ D i j = A j ∨ D i j = B j) ∧
      f A - f B = ∑ i,f (D i):= by
  let:LinearOrder ι:= LinearOrder.lift' _ (Fintype.equivFin ι).injective
  have:= f.map_sub_map_piecewise A B Finset.univ
  rw [Finset.piecewise_univ] at this
  refine ⟨_,?_,?_,this⟩
  · intro i; simp
  · intro i j hij; split <;> simp [Ne.symm hij]
theorem piKronecker_telescoping [CommRing K]
    (A B:∀ i,Matrix (m i) (n i) K) :
    ∃ D:ι→ ∀ i,Matrix (m i) (n i) K,
      (∀ i,D i i = A i - B i) ∧
      (∀ i j,j ≠ i→ D i j = A j ∨ D i j = B j) ∧
      piKronecker A - piKronecker B = ∑ i,piKronecker (D i) :=
  telescoping piKroneckerMulti A B
section rank
variable [Field K] [DecidableEq ι] [∀ i,Fintype (m i)] [∀ i,Fintype (n i)]
theorem rank_piKronecker (A:∀ i,Matrix (m i) (n i) K) :
    (piKronecker A).rank = ∏ i,(A i).rank:= by
  calc
    _ = Fintype.card (∀ i,Fin (A i).rank):= ?_
    _ = _:= by simp only [Fintype.card_pi,Fintype.card_fin]
  apply le_antisymm
  · choose X Y e using (fun i => factor_rank (A i))
    exact (rank_le_iff_factor _).mpr
      ⟨_,_,(piKronecker_mul X Y).symm.trans (congrArg _ (funext e))⟩
  · choose L R e using (fun i => op_to_rank (A i))
    refine (le_rank_iff_op _).mpr ⟨piKronecker L,piKronecker R,?_⟩
    rw [← piKronecker_mul,← piKronecker_mul,← piKronecker_one]
    exact congrArg _ (funext e)
theorem LowRank.piKronecker (h:∀ i,LowRank (r i) (A i)) :
    LowRank (∏ i,r i) (piKronecker A):= by
  rw [LowRank,rank_piKronecker,Nat.cast_prod]
  exact Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => h i)
open Finset
theorem piKronecker_lowRank_diff (h:∀ i,LowRank (r i) (A i - B i))
    (hA:∀ i,LowRank (a i) (A i)) (hB:∀ i,LowRank (a i) (B i)) :
    LowRank (∑ i,r i * ∏ j ∈ univ.erase i,a j)
      (piKronecker A - piKronecker B):= by
  obtain ⟨D,hd,hd',e⟩:= piKronecker_telescoping A B
  rw [e]
  apply LowRank.sum
  intro i
  rw [LowRank,rank_piKronecker,Nat.cast_prod,← mul_prod_erase _ _ (mem_univ i),hd]
  refine mul_le_mul (h i) ?_ (prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (h i).nonneg
  refine prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j hj => ?_)
  rcases hd' i j (mem_erase.mp hj).1 with he | he
  · rw [he]; exact hA j
  · rw [he]; exact hB j
theorem piKronecker_lowRank_width (h:∀ i,LowRank (r i) (A i - B i)) :
    LowRank (∑ i,r i * ∏ j ∈ univ.erase i,(Fintype.card (n j):ℝ))
      (piKronecker A - piKronecker B) :=
  piKronecker_lowRank_diff h (fun _ => .width _) (fun _ => .width _)
end rank
open Finset
theorem pi_rank_cost_relative [DecidableEq ι] [∀ i,Fintype (n i)] (r:ι→ ℝ) :
    (∑ i,r i * Fintype.card (n i) * ∏ j ∈ univ.erase i,(Fintype.card (n j):ℝ)) =
      (∑ i,r i) * Fintype.card (∀ i,n i):= by
  rw [sum_mul,Fintype.card_pi,Nat.cast_prod]
  exact sum_congr rfl fun i hi => by
    rw [mul_assoc,mul_prod_erase _ (fun j => (Fintype.card (n j):ℝ)) hi]
theorem piKronecker_lowRank_rel
    [Field K] [DecidableEq ι] [∀ i,Fintype (m i)] [∀ i,Fintype (n i)]
    (h:∀ i,LowRank (r i * Fintype.card (n i)) (A i - B i)) :
    LowRank ((∑ i,r i) * Fintype.card (∀ i,n i)) (piKronecker A - piKronecker B):= by
  rw [← pi_rank_cost_relative]
  exact piKronecker_lowRank_width h
section small
variable [NormedField K]
theorem MatSmall.piKronecker (h:∀ i,MatSmall (a i) (A i)) :
    MatSmall (∑ i,a i) (piKronecker A):= by
  intro x y
  rw [piKronecker_apply,norm_prod,Real.exp_sum]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => h i _ _)
variable {c:ℝ}
theorem piKronecker_small_diff (h:∀ i,MatSmall (a i - c) (A i - B i))
    (hA:∀ i,MatSmall (a i) (A i)) (hB:∀ i,MatSmall (a i) (B i)) :
    MatSmall ((∑ i,a i) - c + log (Fintype.card ι))
      (piKronecker A - piKronecker B):= by
  classical
  obtain ⟨D,hd,hd',e⟩:= piKronecker_telescoping A B
  rw [e]
  apply MatSmall.sum
  intro i
  have he:(∑ j,a j) - c = ∑ j,(a j - if j = i then c else 0):= by simp
  rw [he]
  apply MatSmall.piKronecker
  intro j
  by_cases hij:j = i
  · subst j; rw [hd,if_pos rfl]; exact h i
  · rw [if_neg hij,sub_zero]
    rcases hd' i j hij with he | he
    · rw [he]; exact hA j
    · rw [he]; exact hB j
variable [DecidableEq ι] [∀ i,Fintype (m i)] [∀ i,Fintype (n i)]
theorem Near.piKronecker (h:∀ i,Near (r i) (a i - c) (A i) (B i))
    (hA:∀ i,MatSmall (a i) (A i)) (hc:0 ≤ c) :
    Near (∑ i,r i * ∏ j ∈ univ.erase i,(Fintype.card (n j):ℝ))
      ((∑ i,(a i + 2)) - c) (piKronecker A) (piKronecker B):= by
  choose C hC kC using (fun i => (h i).corrected)
  refine of_corrected ?_ (piKronecker_lowRank_width kC)
  have e (i):MatSmall (a i + 1) (C i):= by
    simpa [max_eq_left (sub_le_self (a i) hc)] using (hA i).sub (hC i)
  refine (piKronecker_small_diff (c:= c) ?_ ?_ e).mono ?_
  · intro i; exact (hC i).mono (by linarith)
  · intro i; exact (hA i).mono (by linarith)
  · simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
    have:log (Fintype.card ι) ≤ (Fintype.card ι:ℝ) :=
      Real.log_le_self (Nat.cast_nonneg _)
    linarith
theorem piKronecker_near_rel (h:∀ i,Near (r i * Fintype.card (n i)) (a i - c) (A i) (B i))
    (hA:∀ i,MatSmall (a i) (A i)) (hc:0 ≤ c) :
    Near ((∑ i,r i) * Fintype.card (∀ i,n i))
      ((∑ i,(a i + 2)) - c) (piKronecker A) (piKronecker B):= by
  rw [← pi_rank_cost_relative]
  exact Near.piKronecker h hA hc
theorem piKronecker_near {u p:ℝ} (hu:0 ≤ u) (hp:0 ≤ p)
    (h:∀ i,Near (r i) (-(p + Fintype.card ι * (u + 2))) (A i) (B i))
    (hA:∀ i,MatSmall u (A i)) :
    Near (∑ i,r i * ∏ j ∈ univ.erase i,(Fintype.card (n j):ℝ))
      (-p) (piKronecker A) (piKronecker B):= by
  refine (Near.piKronecker (c:= p + Fintype.card ι * (u + 2))
    (fun i => (h i).mono le_rfl ?_) hA (by positivity)).mono le_rfl ?_
  · linarith
  · rw [sum_const,card_univ,nsmul_eq_mul]
    linarith
end small
namespace Coord
variable [DecidableEq ι] {p q:ι→ Type*}
variable [∀ i,Fintype (m i)] [∀ i,Fintype (n i)]
variable [∀ i,Fintype (p i)] [∀ i,Fintype (q i)]
section
variable [CommSemiring K]
public def piKronecker (G:∀ i,Coord (m i) (n i) K) :
    Coord (∀ i,m i) (∀ i,n i) K:= by
  classical
  refine of (MatrixApprox.piKronecker fun i => (G i).mat)
    (MatrixApprox.piKronecker fun i => (G i).inv) ?_ ?_
  · rw [← piKronecker_mul,← piKronecker_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← piKronecker_mul,← piKronecker_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)
@[simp] theorem _root_.OAT.MatrixApprox.Coord.piKronecker_mat.{_su0,_su1,_su2,_su3}:∀ {K:Type _su0} {ι:Type _su1} [inst:Fintype.{_su1} ι] {m:ι→ Type _su2} {n:ι→ Type _su3} [inst_1:DecidableEq.{_su1 + 1} ι] [inst_2:(i:ι)→ Fintype.{_su2} (m i)] [inst_3:(i:ι)→ Fintype.{_su3} (n i)] [inst_4:CommSemiring.{_su0} K] (G:(i:ι)→ OAT.MatrixApprox.Coord.{_su2,_su3,_su0} (m i) (n i) K),Eq.{max (max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)) (_su3 + 1)} (OAT.MatrixApprox.Coord.mat.{max _su1 _su2,max _su1 _su3,_su0} (OAT.MatrixApprox.Coord.piKronecker.{_su0,_su1,_su2,_su3} G)) (OAT.MatrixApprox.piKronecker.{_su0,_su1,_su2,_su3} fun i => OAT.MatrixApprox.Coord.mat.{_su2,_su3,_su0} (G i)):= by intros; rfl
@[simp] theorem _root_.OAT.MatrixApprox.Coord.piKronecker_inv.{_su0,_su1,_su2,_su3}:∀ {K:Type _su0} {ι:Type _su1} [inst:Fintype.{_su1} ι] {m:ι→ Type _su2} {n:ι→ Type _su3} [inst_1:DecidableEq.{_su1 + 1} ι] [inst_2:(i:ι)→ Fintype.{_su2} (m i)] [inst_3:(i:ι)→ Fintype.{_su3} (n i)] [inst_4:CommSemiring.{_su0} K] (G:(i:ι)→ OAT.MatrixApprox.Coord.{_su2,_su3,_su0} (m i) (n i) K),Eq.{max (max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)) (_su3 + 1)} (OAT.MatrixApprox.Coord.inv.{max _su1 _su2,max _su1 _su3,_su0} (OAT.MatrixApprox.Coord.piKronecker.{_su0,_su1,_su2,_su3} G)) (OAT.MatrixApprox.piKronecker.{_su0,_su1,_su3,_su2} fun i => OAT.MatrixApprox.Coord.inv.{_su2,_su3,_su0} (G i)):= by intros; rfl
theorem piKronecker_change (G:∀ i,Coord (m i) (n i) K)
    (H:∀ i,Coord (p i) (q i) K) (A:∀ i,Matrix (n i) (q i) K) :
    (piKronecker G).change (piKronecker H) (MatrixApprox.piKronecker A) =
      MatrixApprox.piKronecker (fun i => (G i).change (H i) (A i)):= by
  rw [change,piKronecker_mat,piKronecker_inv,← piKronecker_mul,← piKronecker_mul]; rfl
theorem piKronecker_comp (G:∀ i,Coord (m i) (n i) K)
    (H:∀ i,Coord (n i) (p i) K) :
    piKronecker (fun i => (G i).comp (H i)) = (piKronecker G).comp (piKronecker H) :=
  ext (piKronecker_mul (fun i => (G i).mat) (fun i => (H i).mat))
end
theorem piKronecker_small [NormedField K]
    {G:∀ i,Coord (m i) (n i) K} (h:∀ i,(G i).Small (a i)) :
    (piKronecker G).Small (∑ i,a i) :=
  ⟨MatSmall.piKronecker (fun i => (h i).1),MatSmall.piKronecker (fun i => (h i).2)⟩
end Coord
end pi
variable [NormedField K] [IsUltrametricDist K]
  {m n p ι:Type*} {A B:Matrix m n K} {a b:ℝ}
namespace MatSmall
theorem add_ultra (h:MatSmall a A) (h':MatSmall a B) :
    MatSmall a (A + B) :=
  fun i j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (h' i j))
theorem sub_ultra (h:MatSmall a A) (h':MatSmall a B) :
    MatSmall a (A - B):= by rw [sub_eq_add_neg]; exact h.add_ultra h'.neg
theorem finset_sum_ultra {T:Finset ι} {A:ι→ Matrix m n K}
    (h:∀ i ∈ T,MatSmall a (A i)) :
    MatSmall a (∑ i ∈ T,A i):= by
  intro i j; rw [Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (Real.exp_pos _).le (fun k hk => h k hk i j)
theorem sum_ultra [Fintype ι] {A:ι→ Matrix m n K}
    (h:∀ i,MatSmall a (A i)):MatSmall a (∑ i,A i) :=
  finset_sum_ultra (fun i _ => h i)
theorem mul_ultra [Fintype n] {B:Matrix n p K}
    (h:MatSmall a A) (h':MatSmall b B) :
    MatSmall (a + b) (A * B):= by
  intro i j; rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (Real.exp_pos _).le (fun k _ => norm_mul_le_exp (h i k) (h' k j))
theorem list_prod_ultra [Fintype n] [DecidableEq n] {l:List ι} {A:ι→ Matrix n n K}
    (h:∀ i ∈ l,MatSmall a (A i)) :
    MatSmall (l.length * a) (l.map A).prod:= by
  induction l with
  | nil => simp [one]
  | cons i l ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm,
        List.map_cons,List.prod_cons]
    exact (h i (by simp)).mul_ultra (ih (fun j hj => h j (by simp [hj])))
theorem msteps_ultra {F:Type} [NormedField F] [IsUltrametricDist F]
    {μ:ℕ→ Type} [∀ i,Fintype (μ i)] [DecidableEq (μ 0)]
    {A:∀ i,Matrix (μ (i + 1)) (μ i) F} {a:ℕ→ ℝ} {k:ℕ}
    (h:∀ i < k,MatSmall (a i) (A i)) :
    MatSmall (∑ i ∈ Finset.range k,a i) (MatrixApprox.msteps A k):= by
  induction k with
  | zero => simp [msteps_zero,one]
  | succ k ih =>
    rw [msteps_succ,Finset.sum_range_succ,add_comm _ (a k)]
    exact (h k (by omega)).mul_ultra (ih fun i hi => h i (by omega))
end MatSmall
namespace Near
variable [Fintype n] {r s:ℝ} {C:Matrix m n K}
theorem trans_ultra (h:Near r a A B) (h':Near s a B C):Near (r + s) a A C:= by
  obtain ⟨X,hX,e⟩:= h
  obtain ⟨Y,hY,f⟩:= h'
  exact ⟨_,hX.add hY,by
    rw [show A - C - (X + Y) = (A - B - X) + (B - C - Y) by abel]; exact e.add_ultra f⟩
theorem sum_ultra [Fintype ι] {A B:ι→ Matrix m n K} {r:ι→ ℝ}
    (h:∀ i,Near (r i) a (A i) (B i)) :
    Near (∑ i,r i) a (∑ i,A i) (∑ i,B i):= by
  unfold Near at h
  choose X hX e using h
  exact ⟨_,LowRank.sum hX,by simpa only [Finset.sum_sub_distrib] using MatSmall.sum_ultra e⟩
theorem mul_left_ultra [Fintype m] {L:Matrix p m K}
    (h:Near r a A B) (hL:MatSmall b L) :
    Near r (b + a) (L * A) (L * B):= by
  obtain ⟨X,hX,e⟩:= h
  exact ⟨_,hX.mul_left L,by simpa only [Matrix.mul_sub] using hL.mul_ultra e⟩
theorem mul_right_ultra [Fintype p] {R:Matrix n p K}
    (h:Near r a A B) (hR:MatSmall b R) :
    Near r (a + b) (A * R) (B * R):= by
  obtain ⟨X,hX,e⟩:= h
  exact ⟨_,hX.mul_right R,by simpa only [Matrix.sub_mul] using e.mul_ultra hR⟩
theorem mul_ultra [Fintype p] {C D:Matrix n p K} {c:ℝ}
    (h:Near r (a - c) A B) (h':Near s (b - c) C D)
    (hA:MatSmall a A) (hC:MatSmall b C) (hc:0 ≤ c) :
    Near (r + s) (a + b - c) (A * C) (B * D):= by
  obtain ⟨X,e,hX⟩:= h.corrected
  obtain ⟨Y,f,hY⟩:= h'.corrected
  refine of_corrected ?_ (hX.mul_sub_mul hY)
  have hx:MatSmall a X:= by simpa using hA.sub_ultra (e.mono (sub_le_self a hc))
  simpa only [Matrix.sub_mul,Matrix.mul_sub,sub_add_sub_cancel] using
    ((e.mul_ultra hC).mono (show a - c + b ≤ a + b - c by linarith)).add_ultra
      ((hx.mul_ultra f).mono (by linarith))
end Near
end OAT.MatrixApprox
end
end
end

-- MatrixApprox.RankErr
section
section
noncomputable section
namespace OAT.MatrixApprox
open Matrix Fintype
open scoped Kronecker
variable {m n p q K ι:Type*} [Fintype n]
public def RankErr [Field K] (e:ℝ) (A B:Matrix m n K):Prop :=
  LowRank (e * card n) (A - B)
namespace RankErr
section
variable [Field K] {e f:ℝ} {A B B':Matrix m n K}
theorem low (h:RankErr e A B):LowRank (e * card n) (A - B):= h
theorem mono (h:RankErr e A B) (hle:e ≤ f):RankErr f A B :=
  h.low.mono (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))
theorem trans (h:RankErr e A B) (h':RankErr f B B'):RankErr (e + f) A B':= by
  rw [RankErr,add_mul]
  simpa only [sub_add_sub_cancel] using h.low.add h'.low
theorem symm (h:RankErr e A B):RankErr e B A:= by
  rw [RankErr,← neg_sub]
  exact h.low.neg
theorem refl (A:Matrix m n K):RankErr 0 A A:= by
  rw [RankErr,sub_self,zero_mul]
  exact LowRank.zero
theorem one (A B:Matrix m n K):RankErr 1 A B:= by
  rw [RankErr,one_mul]
  exact LowRank.width _
theorem of_cols (P:n→ Prop) [DecidablePred P]
    (h:∀ i j,¬P j→ A i j = B i j)
    (hle:card {j // P j} ≤ e * (card n:ℝ)):RankErr e A B :=
  (LowRank.of_cols P fun i j hj => sub_eq_zero.mpr (h i j hj)).mono hle
theorem of_rows [Fintype m] (P:m→ Prop) [DecidablePred P]
    (h:∀ i j,¬P i→ A i j = B i j)
    (hle:card {i // P i} ≤ e * (card n:ℝ)):RankErr e A B :=
  (LowRank.of_rows P fun i j hi => sub_eq_zero.mpr (h i j hi)).mono hle
theorem mul_left [Fintype m] (h:RankErr e A B) (C:Matrix p m K) :
    RankErr e (C * A) (C * B):= by
  rw [RankErr,← Matrix.mul_sub]
  exact h.low.mul_left C
theorem mul_right_of_card [Fintype p] (h:RankErr e A B) (C:Matrix n p K)
    (hc:card p = card n) :
    RankErr e (A * C) (B * C):= by
  rw [RankErr,← Matrix.sub_mul,hc]
  exact h.low.mul_right C
theorem mul_right (h:RankErr e A B) (C:Matrix n n K) :
    RankErr e (A * C) (B * C):= h.mul_right_of_card C rfl
theorem mul (h:RankErr e A B) {C D:Matrix n n K} (h':RankErr f C D) :
    RankErr (e + f) (A * C) (B * D) :=
  (h.mul_right C).trans (h'.mul_left B)
theorem smul (h:RankErr e A B) (c:K):RankErr e (c • A) (c • B):= by
  rw [RankErr,← smul_sub]
  exact h.low.smul c
theorem list_prod [DecidableEq n] {l:List ι} {r:ι→ ℝ} {A B:ι→ Matrix n n K}
    (h:∀ i ∈ l,RankErr (r i) (A i) (B i)) :
    RankErr (l.map r).sum (l.map A).prod (l.map B).prod:= by
  induction l with
  | nil => exact RankErr.refl 1
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,List.prod_cons]
    exact (h i (by simp)).mul (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))
theorem reindex [Fintype q] (h:RankErr e A B) (u:m ≃ p) (v:n ≃ q) :
    RankErr e (Matrix.reindex u v A) (Matrix.reindex u v B):= by
  rw [RankErr,← card_congr v]
  exact h.low.reindex u v
theorem change [Fintype m] [Fintype p] [Fintype q] (h:RankErr e A B)
    (G:Coord p m K) (H:Coord q n K) :
    RankErr e (G.change H A) (G.change H B):= by
  rw [RankErr,H.card,← Coord.change_sub]
  exact h.low.change _ _
theorem change_iff [Fintype m] [Fintype p] [Fintype q] (G:Coord p m K) (H:Coord q n K) :
    RankErr e (G.change H A) (G.change H B) ↔ RankErr e A B :=
  ⟨fun h => by simpa using h.change G.symm H.symm,fun h => h.change G H⟩
section
variable [Fintype m] [Fintype p] [Fintype q] {C D:Matrix p q K}
theorem kronecker (h:RankErr e A B) (h':RankErr f C D) :
    RankErr (e + f) (A ⊗ₖ C) (B ⊗ₖ D):= by
  rw [RankErr,card_prod,Nat.cast_mul,
    show (e+f) * ((card n:ℝ) * card q) =
      e * card n * card q + card n * (f * card q) from by ring]
  exact h.low.kronecker_sub_kronecker h'.low
theorem kronecker_left (h:RankErr e A B) (C:Matrix p q K) :
    RankErr e (C ⊗ₖ A) (C ⊗ₖ B):= by simpa using (refl C).kronecker h
theorem kronecker_right (h:RankErr e A B) (C:Matrix p q K) :
    RankErr e (A ⊗ₖ C) (B ⊗ₖ C):= by simpa using h.kronecker (refl C)
end
theorem piKronecker [Fintype ι] [DecidableEq ι] {μ ν:ι→ Type*}
    [∀ i,Fintype (μ i)] [∀ i,Fintype (ν i)]
    {A B:∀ i,Matrix (μ i) (ν i) K} {r:ι→ ℝ}
    (h:∀ i,RankErr (r i) (A i) (B i)) :
    RankErr (∑ i,r i) (piKronecker A) (piKronecker B) :=
  piKronecker_lowRank_rel h
theorem blockDiagonal_avg [Fintype m] [Fintype ι] [DecidableEq ι]
    {A B:ι→ Matrix m n K} {r:ι→ ℝ}
    (h:∀ i,RankErr (r i) (A i) (B i)) (hle:∑ i,r i ≤ e * card ι) :
    RankErr e (blockDiagonal A) (blockDiagonal B):= by
  rw [RankErr,card_prod,Nat.cast_mul,← Matrix.blockDiagonal_sub]
  apply (LowRank.blockDiagonal (fun i => (h i).low)).mono
  rw [← Finset.sum_mul,mul_comm (card n:ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
theorem blockDiagonal [Fintype m] [Fintype ι] [DecidableEq ι]
    {A B:ι→ Matrix m n K} (h:∀ i,RankErr e (A i) (B i)) :
    RankErr e (blockDiagonal A) (blockDiagonal B) :=
  blockDiagonal_avg h (by simp [mul_comm])
end
theorem near [NormedField K] {e:ℝ} {A B:Matrix m n K} (h:RankErr e A B) (a:ℝ) :
    Near (e * card n) a A B :=
  h.low.near a
end RankErr
end OAT.MatrixApprox
end
end
end

-- MatrixApprox.Route
section
section
noncomputable section
namespace OAT.MatrixApprox
open Matrix
open scoped Kronecker
variable {m n p q ι κ τ R S:Type*}
public def blockAt (A:Matrix (m × κ) (n × ι) R) (j:κ) (i:ι):Matrix m n R :=
  A.submatrix (fun x => (x,j)) fun y => (y,i)
@[simp] theorem blockAt_apply (A:Matrix (m × κ) (n × ι) R) (j i x y) :
    blockAt A j i x y = A (x,j) (y,i):= rfl
theorem block_ext {A B:Matrix (m × κ) (n × ι) R}
    (h:∀ j i,blockAt A j i = blockAt B j i):A = B:= by
  ext ⟨x,j⟩ ⟨y,i⟩
  exact congrFun (congrFun (h j i) x) y
theorem blockAt_mul [Fintype n] [Fintype ι] [NonUnitalNonAssocSemiring R]
    (A:Matrix (m × κ) (n × ι) R) (B:Matrix (n × ι) (p × τ) R) (j l) :
    blockAt (A * B) j l = ∑ i,blockAt A j i * blockAt B i l:= by
  ext x y
  simp [mul_apply,Matrix.sum_apply,Fintype.sum_prod_type_right]
section Def
variable [Zero R] [DecidableEq κ] (f:ι→ κ) (A:ι→ Matrix m n R)
public def route:Matrix (m × κ) (n × ι) R :=
  .of fun a b => if a.2 = f b.2 then A b.2 a.1 b.1 else 0
theorem route_apply (a b) :
    route f A a b = if a.2 = f b.2 then A b.2 a.1 b.1 else 0:= rfl
theorem blockAt_route (j i) :
    blockAt (route f A) j i = if j = f i then A i else 0:= by
  ext
  rw [blockAt_apply,route_apply]
  split_ifs <;> rfl
theorem route_id (B:κ→ Matrix m n R):route id B = blockDiagonal B:= by
  ext ⟨x,j⟩ ⟨y,i⟩
  simp [route_apply,blockDiagonal_apply]
  split_ifs with h
  · rw [h]
  · rfl
theorem blockAt_blockDiagonal (B:κ→ Matrix m n R) (j i) :
    blockAt (blockDiagonal B) j i = if j = i then B i else 0:= by
  rw [← route_id]
  exact blockAt_route ..
theorem route_one [One R] [DecidableEq m] :
    route id (fun _:κ => (1:Matrix m m R)) = 1:= by
  rw [route_id]
  exact blockDiagonal_one
theorem map_route [Zero S] {F:Type*} [FunLike F R S] [ZeroHomClass F R S] (φ:F) :
    (route f A).map φ = route f (fun i => (A i).map φ):= by
  ext
  simp [route_apply,apply_ite ⇑φ]
end Def
section Mul
variable [NonUnitalNonAssocSemiring R] [Fintype κ] [Fintype m] [DecidableEq κ]
variable (f:ι→ κ) (A:ι→ Matrix m n R)
theorem blockAt_mul_route (B:Matrix (p × τ) (m × κ) R) (l i) :
    blockAt (B * route f A) l i = blockAt B l (f i) * A i:= by
  rw [blockAt_mul,Finset.sum_eq_single (f i)]
  · rw [blockAt_route,if_pos rfl]
  · intro j _ hj
    rw [blockAt_route,if_neg hj,Matrix.mul_zero]
  · simp
theorem route_mul [DecidableEq τ] (g:κ→ τ) (B:κ→ Matrix p m R) :
    route g B * route f A = route (g ∘ f) (fun i => B (f i) * A i):= by
  refine block_ext fun l i => ?_
  rw [blockAt_mul_route,blockAt_route,blockAt_route,Function.comp_apply]
  split_ifs
  · rfl
  · exact Matrix.zero_mul _
theorem blockAt_mul_blockDiagonal (B:Matrix (p × τ) (m × κ) R) (A:κ→ Matrix m n R) (l j) :
    blockAt (B * blockDiagonal A) l j = blockAt B l j * A j:= by
  rw [← route_id]
  exact blockAt_mul_route ..
theorem blockAt_blockDiagonal_mul (A:κ→ Matrix p m R) (B:Matrix (m × κ) (n × ι) R) (j i) :
    blockAt (blockDiagonal A * B) j i = A j * blockAt B j i:= by
  rw [blockAt_mul,Finset.sum_eq_single j]
  · rw [blockAt_blockDiagonal,if_pos rfl]
  · intro k _ hk
    rw [blockAt_blockDiagonal,if_neg (Ne.symm hk),Matrix.zero_mul]
  · simp
theorem blockDiagonal_mul_route (B:κ→ Matrix p m R) :
    blockDiagonal B * route f A = route f (fun i => B (f i) * A i):= by
  rw [← route_id,route_mul,Function.id_comp]
theorem route_mul_blockDiagonal [DecidableEq τ] (g:κ→ τ) (B:κ→ Matrix p m R)
    (A:κ→ Matrix m n R) :
    route g B * blockDiagonal A = route g (fun j => B j * A j):= by
  rw [← route_id,route_mul,Function.comp_id]
  rfl
end Mul
section BlockCoord
variable [Semiring R] [DecidableEq κ] [DecidableEq ι]
  [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype κ] [Fintype ι]
  (G:κ→ Coord p m R) (H:ι→ Coord q n R)
theorem blockAt_blockDiagonal_change (A:Matrix (m × κ) (n × ι) R) (j i) :
    blockAt ((Coord.blockDiagonal G).change (Coord.blockDiagonal H) A) j i =
      (G j).change (H i) (blockAt A j i):= by
  rw [Coord.change,Coord.blockDiagonal_mat,Coord.blockDiagonal_inv]
  rw [blockAt_mul_blockDiagonal,blockAt_blockDiagonal_mul]
  rfl
theorem blockDiagonal_change_route (f:ι→ κ) (A:ι→ Matrix m n R) :
    (Coord.blockDiagonal G).change (Coord.blockDiagonal H) (route f A) =
      route f (fun i => (G (f i)).change (H i) (A i)):= by
  rw [Coord.change,Coord.blockDiagonal_mat,Coord.blockDiagonal_inv,
    blockDiagonal_mul_route,route_mul_blockDiagonal]
  rfl
theorem blockDiagonal_symm :
    (Coord.blockDiagonal G).symm = Coord.blockDiagonal (fun j => (G j).symm):= rfl
end BlockCoord
section Error
variable [Field R] [Fintype m] [Fintype n] [Fintype ι] [DecidableEq κ]
    {A B:ι→ Matrix m n R} {e:ℝ}
theorem RankErr.route_avg (f:ι→ κ) {r:ι→ ℝ}
    (h:∀ i,RankErr (r i) (A i) (B i)) (hle:∑ i,r i ≤ e * Fintype.card ι) :
    RankErr e (route f A) (route f B):= by
  classical
  have hm:= (RankErr.blockDiagonal_avg h hle).mul_left
    (route f (fun _ => (1:Matrix m m R)))
  simpa only [route_mul_blockDiagonal,Matrix.one_mul] using hm
theorem RankErr.route (f:ι→ κ) (h:∀ i,RankErr e (A i) (B i)) :
    RankErr e (route f A) (route f B) :=
  RankErr.route_avg f h (by simp [mul_comm])
theorem route_good (f:ι→ κ) {d:ℝ}
    (good:ι→ Prop) [DecidablePred good]
    (hle:Fintype.card {i // ¬ good i} ≤ d * (Fintype.card ι:ℝ))
    (he:0 ≤ e) (h:∀ i,good i→ RankErr e (A i) (B i)) :
    RankErr (d + e) (route f A) (route f B):= by
  refine RankErr.route_avg f (r:= fun i => (if ¬ good i then (1:ℝ) else 0) + e) ?_ ?_
  · intro i
    by_cases hi:good i
    · simpa [hi] using h i hi
    · rw [if_pos hi]
      exact (RankErr.one _ _).mono (le_add_of_nonneg_right he)
  · rw [Finset.sum_add_distrib,← Finset.sum_filter,add_mul]
    apply add_le_add _ (by simp [mul_comm])
    simpa [Fintype.card_subtype] using hle
end Error
theorem MatSmall.route [NormedAddCommGroup R] [DecidableEq κ]
    {a:ℝ} {A:ι→ Matrix m n R}
    (h:∀ i,MatSmall a (A i)) (f:ι→ κ) :
    MatSmall a (route f A):= by
  intro x y
  rw [route_apply]
  split_ifs
  · exact h _ _ _
  · simpa using Real.exp_nonneg a
end OAT.MatrixApprox
end
end
end

-- Arith.AlgHeight.Budget
section
section
noncomputable section
namespace OAT.Arith.Emb
open Real
variable {K:Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
namespace Budget
variable {ι:Type*} {a b:ℝ} {f g:Emb K→ ℝ}
lemma mean_le (h:Budget f a):mean K f ≤ a:= h.cost
lemma cost_nonneg (h:Budget f a):0 ≤ a :=
  (mean_nonneg h.light h.nonneg).trans h.mean_le
lemma of_le (h:Budget f a) (hn:∀ v,0 ≤ g v) (hle:∀ v,g v ≤ f v) :
    Budget g a :=
  let hl:= h.light.of_nonneg_of_le hn hle
  ⟨hl,hn,(mean_mono hl h.light hle).trans h.mean_le⟩
lemma zero:Budget (fun _:Emb K => 0) 0 :=
  ⟨light_zero,fun _ => le_rfl,(map_zero (mean K)).le⟩
lemma arch (ha:0 ≤ a):Budget (fun v:Emb K => v.arch a) a :=
  budget_arch ha
lemma const_mul (h:Budget f a) (hb:0 ≤ b) :
    Budget (fun v => b * f v) (b*a) :=
  h.mul hb
lemma sub_log (h:Budget f a) {y:K} (hy:∀ v:Emb K,v.abv y ≤ exp (f v)) :
    Budget (fun v => f v - log (v.abv y)) a:= by
  refine ⟨h.light.sub (light_log y),fun v => sub_nonneg.mpr ?_,?_⟩
  · by_cases hz:y = 0
    · simpa [hz] using h.nonneg v
    · exact (log_le_iff_le_exp (v.abv.pos hz)).mpr (hy v)
  · rw [mean_sub,product_formula,sub_zero]
    exact h.mean_le
lemma logsAff {x:ι→ K} (hx:(Set.range x).Finite) :
    Budget (fun v => v.logsAff x) (affineHeight x) :=
  budget_logsAff hx
lemma affineHeight_le (h:Budget f a) {x:ι→ K}
    (hx:∀ v:Emb K,∀ i,v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ a :=
  h.aff hx
lemma height_le (h:Budget f a) {x:K} (hx:∀ v:Emb K,v.abv x ≤ exp (f v)) :
    height x ≤ a :=
  h.affineHeight_le fun v _ => hx v
end Budget
end OAT.Arith.Emb
end
end
end

-- MatrixApprox.Height
section
section
noncomputable section
namespace OAT.MatrixApprox
open Real (exp log)
open Matrix Arith Emb
open scoped Kronecker
variable {K X Y m n p q ι:Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
public def MatHeight (a:ℝ) (A:X→ Matrix m n K):Prop :=
  ∃ f:Emb K→ ℝ,Budget f a ∧ ∀ v x i j,v.abv (A x i j) ≤ exp (f v)
public def SmallHeight (a:ℝ) (A:Matrix m n K):Prop :=
  MatHeight a (fun _:Unit => A)
variable {a b:ℝ}
theorem MatHeight.affineHeight_le {A:X→ Matrix m n K} (h:MatHeight a A) :
    affineHeight (fun z:X × m × n => A z.1 z.2.1 z.2.2) ≤ a :=
  let ⟨_,hf,h⟩:= h
  hf.affineHeight_le (fun v z => h v z.1 z.2.1 z.2.2)
theorem SmallHeight.affineHeight_le {A:Matrix m n K} (h:SmallHeight a A) :
    affineHeight (fun z:m × n => A z.1 z.2) ≤ a :=
  let ⟨_,hf,h⟩:= h
  hf.affineHeight_le (fun v z => h v () z.1 z.2)
theorem matHeight_iff [Finite X] [Finite m] [Finite n] {A:X→ Matrix m n K} :
    MatHeight a A ↔ affineHeight (fun z:X × m × n => A z.1 z.2.1 z.2.2) ≤ a:= by
  refine ⟨MatHeight.affineHeight_le,fun h =>
    ⟨_,(Budget.logsAff (Set.finite_range _)).mono h,fun v x i j => ?_⟩⟩
  exact v.abv_le_exp_logsAff
    (Set.finite_range (fun z:X × m × n => A z.1 z.2.1 z.2.2)) (x,i,j)
theorem smallHeight_iff [Finite m] [Finite n] {A:Matrix m n K} :
    SmallHeight a A ↔ affineHeight (fun z:m × n => A z.1 z.2) ≤ a:= by
  refine ⟨SmallHeight.affineHeight_le,fun h =>
    ⟨_,(Budget.logsAff (Set.finite_range _)).mono h,fun v _ i j => ?_⟩⟩
  exact v.abv_le_exp_logsAff (Set.finite_range (fun z:m × n => A z.1 z.2)) (i,j)
namespace MatHeight
variable {A B:X→ Matrix m n K}
theorem mono (h:MatHeight a A) (hab:a ≤ b):MatHeight b A :=
  let ⟨_,hf,h⟩:= h
  ⟨_,hf.mono hab,h⟩
theorem nonneg (h:MatHeight a A):0 ≤ a :=
  let ⟨_,hf,_⟩:= h
  hf.cost_nonneg
theorem restrict {B:Y→ Matrix p q K} (h:MatHeight a A)
    (h':∀ y i j,B y i j ≠ 0→ ∃ x k l,B y i j = A x k l) :
    MatHeight a B:= by
  obtain ⟨_,hf,h⟩:= h
  refine ⟨_,hf,fun v y i j => ?_⟩
  by_cases hz:B y i j = 0
  · rw [hz,map_zero]
    exact (Real.exp_pos _).le
  · obtain ⟨x,k,l,he⟩:= h' y i j hz
    rw [he]
    exact h v x k l
theorem precomp (h:MatHeight a A) (f:Y→ X):MatHeight a (fun y => A (f y)) :=
  h.restrict (fun y i j _ => ⟨f y,i,j,rfl⟩)
theorem eval (h:MatHeight a A) (x:X):SmallHeight a (A x) :=
  h.precomp (fun _ => x)
theorem transpose (h:MatHeight a A):MatHeight a (fun x => (A x)ᵀ) :=
  h.restrict (fun x i j _ => ⟨x,j,i,rfl⟩)
theorem submatrix (h:MatHeight a A) (f:p→ m) (g:q→ n) :
    MatHeight a (fun x => (A x).submatrix f g) :=
  h.restrict (fun x i j _ => ⟨x,f i,g j,rfl⟩)
theorem reindex (h:MatHeight a A) (f:m ≃ p) (g:n ≃ q) :
    MatHeight a (fun x => reindex f g (A x)):= h.submatrix _ _
theorem zero:MatHeight 0 (fun _:X => (0:Matrix m n K)) :=
  ⟨_,Budget.zero,by simp⟩
theorem one [DecidableEq m]:MatHeight 0 (fun _:X => (1:Matrix m m K)):= by
  refine ⟨_,Budget.zero,fun v _ i j => ?_⟩
  by_cases h:i = j <;> simp [Matrix.one_apply,h]
theorem neg (h:MatHeight a A):MatHeight a (fun x => -A x):= by
  obtain ⟨_,hf,h⟩:= h
  exact ⟨_,hf,fun v x i j => by simpa using h v x i j⟩
theorem mul [Fintype n] {B:X→ Matrix n p K}
    (h:MatHeight a A) (h':MatHeight b B) :
    MatHeight (a + b + log (Fintype.card n)) (fun x => A x * B x):= by
  obtain ⟨_,hf,h⟩:= h
  obtain ⟨_,hg,h'⟩:= h'
  rw [add_comm]
  refine ⟨_,(Budget.arch (Real.log_natCast_nonneg _)).add (hf.add hg),fun v x i j => ?_⟩
  exact v.abv_sum_le (fun k _ => v.abv_mul_le (h v x i k) (h' v x k j))
theorem add (h:MatHeight a A) (h':MatHeight b B) :
    MatHeight (a + b + log 2) (fun x => A x + B x):= by
  obtain ⟨_,hf,h⟩:= h
  obtain ⟨_,hg,h'⟩:= h'
  rw [add_comm]
  refine ⟨_,(Budget.arch (Real.log_nonneg (by norm_num))).add (hf.add hg),
    fun v x i j => v.abv_add_le ?_ ?_⟩
  · exact (h v x i j).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hg.nonneg v)))
  · exact (h' v x i j).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hf.nonneg v)))
theorem sub (h:MatHeight a A) (h':MatHeight b B) :
    MatHeight (a + b + log 2) (fun x => A x - B x):= by
  simpa only [sub_eq_add_neg] using h.add h'.neg
theorem kronecker {B:X→ Matrix p q K}
    (h:MatHeight a A) (h':MatHeight b B) :
    MatHeight (a + b) (fun x => (A x) ⊗ₖ (B x)) :=
  let ⟨_,hf,h⟩:= h
  let ⟨_,hg,h'⟩:= h'
  ⟨_,hf.add hg,fun v x i j =>
    v.abv_mul_le (h v x i.1 j.1) (h' v x i.2 j.2)⟩
section
variable {X' m' n':ι→ Type*} {s:Finset ι}
  {F:∀ k,X' k→ Matrix (m' k) (n' k) K}
  {b:ι→ ℝ}
theorem pool (h:∀ k ∈ s,MatHeight (b k) (F k)) :
    ∃ f:Emb K→ ℝ,Budget f (∑ k ∈ s,b k) ∧
      ∀ v k,k ∈ s→ ∀ x i j,v.abv (F k x i j) ≤ exp (f v):= by
  choose! f hf h using h
  refine ⟨_,Budget.sum hf,fun v k hk x i j =>
    (h k hk v x i j).trans (Real.exp_le_exp.mpr ?_)⟩
  exact Finset.single_le_sum (f:= fun l => f l v) (fun l hl => (hf l hl).nonneg v) hk
theorem collect [Fintype ι] (h:∀ k,MatHeight (b k) (F k))
    (h':∀ x i j,A x i j ≠ 0→ ∃ k y l r,A x i j = F k y l r) :
    MatHeight (∑ k,b k) A:= by
  obtain ⟨_,hf,h⟩:= pool (s:= Finset.univ) (fun k _ => h k)
  refine ⟨_,hf,fun v x i j => ?_⟩
  by_cases hz:A x i j = 0
  · rw [hz,map_zero]
    exact (Real.exp_pos _).le
  obtain ⟨k,y,l,r,he⟩:= h' x i j hz
  rw [he]
  exact h v k (Finset.mem_univ _) y l r
theorem finset_sum {F:ι→ X→ Matrix m n K}
    (h:∀ k ∈ s,MatHeight (b k) (F k)) :
    MatHeight ((∑ k ∈ s,b k) + log s.card) (fun x => ∑ k ∈ s,F k x):= by
  obtain ⟨_,hf,h⟩:= pool h
  rw [add_comm]
  refine ⟨_,(Budget.arch (Real.log_natCast_nonneg _)).add hf,fun v x i j => ?_⟩
  simp only [Matrix.sum_apply]
  exact v.abv_sum_le (fun k hk => h v k hk x i j)
variable [Fintype ι]
theorem blockDiagonal [DecidableEq ι] {F:ι→ X→ Matrix m n K}
    (h:∀ k,MatHeight (b k) (F k)) :
    MatHeight (∑ k,b k) (fun x => blockDiagonal (fun k => F k x)):= by
  apply collect h
  simp only [blockDiagonal_apply]
  intro x i j
  split_ifs
  · exact fun _ => ⟨i.2,x,i.1,j.1,rfl⟩
  · simp
theorem blockDiagonal' [DecidableEq ι] {F:∀ k,X→ Matrix (m' k) (n' k) K}
    (h:∀ k,MatHeight (b k) (F k)) :
    MatHeight (∑ k,b k) (fun x => blockDiagonal' (fun k => F k x)):= by
  apply collect h
  rintro x ⟨k,i⟩ ⟨l,j⟩
  by_cases he:k = l
  · subst l
    rw [blockDiagonal'_apply_eq]
    exact fun _ => ⟨k,x,i,j,rfl⟩
  · rw [blockDiagonal'_apply_ne _ _ _ he]
    simp
theorem piKronecker {F:∀ k,X→ Matrix (m' k) (n' k) K}
    (h:∀ k,MatHeight (b k) (F k)) :
    MatHeight (∑ k,b k) (fun x => piKronecker (fun k => F k x)):= by
  choose f hf h using h
  exact ⟨_,Budget.sum (fun k _ => hf k),fun v x i j =>
    v.abv_prod_le (fun k _ => h k v x (i k) (j k))⟩
end
theorem list_prod [Fintype m] [DecidableEq m] {l:List ι}
    {F:ι→ X→ Matrix m m K} (h:∀ i ∈ l,MatHeight a (F i)) :
    MatHeight (l.length * (a + log (Fintype.card m)))
      (fun x => (l.map (fun i => F i x)).prod):= by
  induction l with
  | nil => simp [MatHeight.one]
  | cons i l ih =>
    simp only [List.mem_cons,forall_eq_or_imp] at h
    simp only [List.length_cons,List.map_cons,List.prod_cons]
    refine (h.1.mul (ih h.2)).mono ?_
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm a,add_assoc]
end MatHeight
namespace SmallHeight
variable {A B:Matrix m n K}
theorem const (h:SmallHeight a A):MatHeight a (fun _:X => A) :=
  MatHeight.precomp h (fun _ => ())
theorem mono (h:SmallHeight a A) (hab:a ≤ b):SmallHeight b A :=
  MatHeight.mono h hab
theorem nonneg (h:SmallHeight a A):0 ≤ a:= MatHeight.nonneg h
theorem restrict {B:Matrix p q K} (h:SmallHeight a A)
    (h':∀ i j,B i j ≠ 0→ ∃ k l,B i j = A k l):SmallHeight a B :=
  MatHeight.restrict h (fun _ i j hz => ⟨(),h' i j hz⟩)
theorem transpose (h:SmallHeight a A):SmallHeight a Aᵀ :=
  MatHeight.transpose h
theorem submatrix (h:SmallHeight a A) (f:p→ m) (g:q→ n) :
    SmallHeight a (A.submatrix f g):= MatHeight.submatrix h f g
theorem reindex (h:SmallHeight a A) (f:m ≃ p) (g:n ≃ q) :
    SmallHeight a (reindex f g A):= h.submatrix _ _
theorem zero:SmallHeight 0 (0:Matrix m n K):= MatHeight.zero
theorem one [DecidableEq m]:SmallHeight 0 (1:Matrix m m K):= MatHeight.one
theorem neg (h:SmallHeight a A):SmallHeight a (-A):= MatHeight.neg h
theorem mul [Fintype n] {B:Matrix n p K}
    (h:SmallHeight a A) (h':SmallHeight b B) :
    SmallHeight (a + b + log (Fintype.card n)) (A * B) :=
  MatHeight.mul h h'
theorem add (h:SmallHeight a A) (h':SmallHeight b B) :
    SmallHeight (a + b + log 2) (A + B):= MatHeight.add h h'
theorem sub (h:SmallHeight a A) (h':SmallHeight b B) :
    SmallHeight (a + b + log 2) (A - B):= MatHeight.sub h h'
theorem kronecker {B:Matrix p q K} (h:SmallHeight a A) (h':SmallHeight b B) :
    SmallHeight (a + b) (A ⊗ₖ B):= MatHeight.kronecker h h'
theorem finset_sum {s:Finset ι} {F:ι→ Matrix m n K} {b:ι→ ℝ}
    (h:∀ k ∈ s,SmallHeight (b k) (F k)) :
    SmallHeight ((∑ k ∈ s,b k) + log s.card) (∑ k ∈ s,F k) :=
  MatHeight.finset_sum h
theorem list_prod [Fintype m] [DecidableEq m] {l:List ι}
    {F:ι→ Matrix m m K} (h:∀ i ∈ l,SmallHeight a (F i)) :
    SmallHeight (l.length * (a + log (Fintype.card m))) (l.map F).prod :=
  MatHeight.list_prod h
variable [Fintype ι] {b:ι→ ℝ} {m' n':ι→ Type*}
theorem blockDiagonal [DecidableEq ι] {F:ι→ Matrix m n K}
    (h:∀ k,SmallHeight (b k) (F k)) :
    SmallHeight (∑ k,b k) (blockDiagonal F) :=
  MatHeight.blockDiagonal h
variable {F:∀ k,Matrix (m' k) (n' k) K}
theorem blockDiagonal' [DecidableEq ι] (h:∀ k,SmallHeight (b k) (F k)) :
    SmallHeight (∑ k,b k) (blockDiagonal' F) :=
  MatHeight.blockDiagonal' h
theorem piKronecker (h:∀ k,SmallHeight (b k) (F k)) :
    SmallHeight (∑ k,b k) (piKronecker F) :=
  MatHeight.piKronecker h
end SmallHeight
variable {L:Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
  {M:ℕ→ Type} [∀ i,Fintype (M i)] [DecidableEq (M 0)] {c:ℕ→ ℝ} {k:ℕ}
theorem MatHeight.msteps {A:∀ i,X→ Matrix (M (i + 1)) (M i) L}
    (h:∀ i < k,MatHeight (c i) (A i)) :
    MatHeight (∑ i ∈ Finset.range k,(c i + log (Fintype.card (M i))))
      (fun x => msteps (fun i => A i x) k):= by
  induction k with
  | zero => simp [msteps_zero,MatHeight.one]
  | succ k ih =>
    simp only [msteps_succ,Finset.sum_range_succ]
    refine ((h k (by omega)).mul (ih fun i hi => h i (by omega))).mono ?_
    rw [add_comm (c k),add_assoc]
theorem SmallHeight.msteps {A:∀ i,Matrix (M (i + 1)) (M i) L}
    (h:∀ i < k,SmallHeight (c i) (A i)) :
    SmallHeight (∑ i ∈ Finset.range k,(c i + log (Fintype.card (M i)))) (msteps A k) :=
  MatHeight.msteps h
end OAT.MatrixApprox
end
end
end

-- Curves.Localization.Schottky
section
open Filter Metric Set
open scoped Topology
namespace OAT.Curves.Kernel.Disc
variable {c:ℂ} {r:ℝ} {f:ℂ→ ℂ}
theorem exists_log (hr:0 < r) (hf:DifferentiableOn ℂ f (ball c r))
    (hn:∀ z ∈ ball c r,f z ≠ 0) :
    ∃ g:ℂ→ ℂ,DifferentiableOn ℂ g (ball c r) ∧
      (∀ z ∈ ball c r,Complex.exp (g z) = f z) ∧ g c = Complex.log (f c):= by
  have hc:= mem_ball_self (x:= c) hr
  have hsc:IsSimplyConnected (ball c r):= by
    have:= (convex_ball c r).contractibleSpace ⟨_,hc⟩
    exact inferInstanceAs (SimplyConnectedSpace (ball c r))
  obtain ⟨h,hh,he⟩:= Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball
    hf.continuousOn (by rintro ⟨x,hx,h0⟩; exact hn x hx h0)
  have hd:DifferentiableOn ℂ h (ball c r):= by
    intro z hz
    have hU:= isOpen_ball.mem_nhds hz
    exact (HasDerivAt.of_comp_left (hh.continuousAt hU) (Complex.hasDerivAt_exp _)
      (hf.differentiableAt hU).hasDerivAt (Complex.exp_ne_zero _)
      (he.eventuallyEq_of_mem hU)).differentiableAt.differentiableWithinAt
  refine ⟨fun z => h z + (Complex.log (f c) - h c),hd.add_const _,?_,by ring⟩
  intro z hz
  simp only [EqOn,Function.comp_apply] at he
  rw [Complex.exp_add,he hz,Complex.exp_sub,he hc,Complex.exp_log (hn c hc),
    div_self (hn c hc),mul_one]
private theorem exists_sqrt (hr:0 < r) (hf:DifferentiableOn ℂ f (ball c r))
    (hn:∀ z ∈ ball c r,f z ≠ 0) :
    ∃ g:ℂ→ ℂ,DifferentiableOn ℂ g (ball c r) ∧
      ∀ z ∈ ball c r,g z ^ 2 = f z:= by
  obtain ⟨h,hd,he,-⟩:= exists_log hr hf hn
  refine ⟨fun z => Complex.exp (h z / 2),(hd.div_const _).cexp,fun z hz => ?_⟩
  rw [sq,← Complex.exp_add,add_halves,he z hz]
theorem exists_based_sqrt (hf:DifferentiableOn ℂ f (ball c r))
    (hn:∀ z ∈ ball c r,f z ≠ 0)
    {x a:ℂ} (hx:x ∈ ball c r) (ha:a ^ 2 = f x) :
    ∃ g:ℂ→ ℂ,DifferentiableOn ℂ g (ball c r) ∧
      (∀ z ∈ ball c r,g z ^ 2 = f z) ∧ g x = a:= by
  obtain ⟨g,hd,he⟩:= exists_sqrt (pos_of_mem_ball hx) hf hn
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((he _ hx).trans ha.symm) with h | h
  · exact ⟨g,hd,he,h⟩
  · exact ⟨fun z => -g z,hd.neg,fun z hz => by rw [neg_sq,he z hz],neg_eq_iff_eq_neg.mpr h⟩
private theorem local_bloch (hr:0 < r) (hf:DifferentiableOn ℂ f (ball c r))
    {x:ℂ} {M s:ℝ} (hs:0 < s) (hsub:closedBall x s ⊆ ball c r)
    (hx:‖deriv f x‖ = M)
    (hM:∀ z ∈ closedBall x s,‖deriv f z‖ ≤ 2 * M) :
    ball (f x) (M * s / 10) ⊆ f '' ball c r:= by
  intro a ha
  rw [mem_ball,dist_comm,dist_eq_norm] at ha
  have mp:0 < M * s:= by linarith [norm_nonneg (f x - a)]
  by_contra ha'
  obtain ⟨g,gd,ge⟩:= exists_sqrt hr (hf.sub_const a)
    (fun z hz => sub_ne_zero.mpr (fun e => ha' ⟨_,hz,e⟩))
  have hxc:= mem_closedBall_self (x:= x) hs.le
  have hU:= isOpen_ball.mem_nhds (hsub hxc)
  have de:2 * g x * deriv g x = deriv f x:= by
    have hfg:(fun z => f z - a) =ᶠ[𝓝 x] g ^ 2 :=
      eventually_of_mem hU fun z hz => (ge z hz).symm
    simpa using (((gd.differentiableAt hU).hasDerivAt.pow 2).congr_of_eventuallyEq hfg).unique
      ((hf.differentiableAt hU).hasDerivAt.sub_const a)
  have hbound:‖deriv g x‖ * s ≤ √((21 / 10) * (M * s)):= by
    rw [← le_div_iff₀ hs]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs
      (gd.diffContOnCl_ball hsub) fun z hz => Real.le_sqrt_of_sq_le ?_
    have hz':= sphere_subset_closedBall hz
    rw [← norm_pow,ge z (hsub hz')]
    have var:= (convex_closedBall x s).norm_image_sub_le_of_norm_deriv_le
      (fun z' hz' => hf.differentiableAt (isOpen_ball.mem_nhds (hsub hz'))) hM hxc hz'
    rw [← dist_eq_norm_sub z x,mem_sphere.mp hz] at var
    linarith [norm_sub_le_norm_sub_add_norm_sub (f z) (f x) a]
  have bad:(M * s)^2 ≤ 4 * (M * s / 10) * (21/10 * (M * s)):= calc
    _ = 4 * ‖g x‖ ^ 2 * (‖deriv g x‖ * s)^2:= by
        rw [← hx,← de,norm_mul,norm_mul,Complex.norm_ofNat]
        ring
    _ ≤ _:= by
        have hxg:‖g x‖ ^ 2 ≤ M * s / 10:= by
          rw [← norm_pow,ge x (hsub hxc)]
          exact ha.le
        gcongr
        exact (Real.le_sqrt (by positivity) (by positivity)).mp hbound
  linarith [sq_pos_of_pos mp]
theorem bloch (hr:0 < r) (hf:DifferentiableOn ℂ f (ball c r)) :
    ∃ a:ℂ,ball a (‖deriv f c‖ * r / 40) ⊆ f '' ball c r:= by
  rcases (norm_nonneg (deriv f c)).eq_or_lt with h | h
  · exact ⟨0,by simp [← h]⟩
  have hsub:= closedBall_subset_ball (x:= c) (half_lt_self hr)
  have hc:= mem_closedBall_self (x:= c) (half_pos hr).le
  have co:ContinuousOn (fun z => ‖deriv f z‖ * (r/2 - dist z c)) (closedBall c (r/2)) :=
    (((hf.deriv isOpen_ball).continuousOn.mono hsub).norm).mul
      (continuous_const.sub (continuous_id.dist continuous_const)).continuousOn
  obtain ⟨x,_,hmax⟩:= (isCompact_closedBall _ _).exists_isMaxOn ⟨_,hc⟩ co
  have base:‖deriv f c‖ * (r/2) ≤ ‖deriv f x‖ * (r/2 - dist x c):= by
    simpa using hmax hc
  let s:= (r/2 - dist x c) / 2
  have hs:0 < s:= half_pos (pos_of_mul_pos_right ((mul_pos h (half_pos hr)).trans_le base)
    (norm_nonneg _))
  have hds:∀ z ∈ closedBall x s,s ≤ r/2 - dist z c:= by
    intro z hz
    rw [mem_closedBall] at hz
    unfold s at *
    linarith [dist_triangle z x c]
  have hss:closedBall x s ⊆ closedBall c (r/2) :=
    fun z hz => mem_closedBall.mpr (by linarith [hds z hz])
  refine ⟨f x,(ball_subset_ball ?_).trans (local_bloch hr hf hs (hss.trans hsub) rfl ?_)⟩
  · dsimp [s]; linarith
  · intro z hz
    refine le_of_mul_le_mul_right ?_ hs
    calc
      ‖deriv f z‖ * s ≤ ‖deriv f z‖ * (r/2 - dist z c):= by gcongr; exact hds z hz
      _ ≤ ‖deriv f x‖ * (r/2 - dist x c):= hmax (hss hz)
      _ = _:= by dsimp [s]; ring
private theorem real_cosh_net (x:ℝ) :
    ∃ y:ℝ,∃ m:ℤ,|y - x| ≤ 4 ∧ Real.cosh y = m:= by
  wlog hx:0 ≤ x generalizing x
  · obtain ⟨y,m,hy,he⟩:= this (-x) (by linarith)
    exact ⟨-y,m,by rwa [show -y - x = -(y - -x) by ring,abs_neg],by rwa [Real.cosh_neg]⟩
  have hgap:Real.cosh x + 1 ≤ Real.cosh (x + 4):= by
    rw [Real.cosh_eq,Real.cosh_eq,Real.exp_add]
    linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 4) (Real.exp_pos x).le,
      Real.exp_pos (-(x+4)),Real.add_one_le_exp x,
      Real.exp_le_exp.mpr (show -x ≤ x by linarith)]
  obtain ⟨y,⟨h₁,h₂⟩,he⟩:= intermediate_value_Icc (show x ≤ x + 4 by linarith)
    Real.continuous_cosh.continuousOn ⟨Int.le_ceil _,(Int.ceil_lt_add_one _).le.trans hgap⟩
  exact ⟨y,_,abs_le.mpr ⟨by linarith,by linarith⟩,he⟩
private theorem cosh_net (z:ℂ) :
    ∃ w:ℂ,∃ m:ℤ,dist w z ≤ 12 ∧ Complex.cosh w = m:= by
  obtain ⟨y,m,hy,he⟩:= real_cosh_net z.re
  obtain ⟨n,⟨hl,hr⟩⟩:= (existsUnique_add_zsmul_mem_Ico
    (by positivity:(0:ℝ) < 2 * Real.pi) 0 z.im).exists
  refine ⟨↑y + n • ((2 * Real.pi * Complex.I)),m,?_,?_⟩
  · rw [dist_eq_norm]
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    rw [show (12:ℝ) = 4 + 8 by norm_num]
    apply add_le_add
    · simpa
    · simp [zsmul_eq_mul] at hl hr ⊢
      exact abs_le.mpr ⟨by linarith,by linarith [Real.pi_le_four]⟩
  · rw [Complex.cosh_periodic.zsmul n _,← Complex.ofReal_cosh,he]
    push_cast
    rfl
private theorem hexp (w:ℂ) :
    ‖Complex.exp w‖ ≤ 2 * ‖Complex.cosh w‖ + 1:= by
  rcases le_total ‖Complex.exp w‖ 1 with h | h
  · exact h.trans (by linarith [norm_nonneg (Complex.cosh w)])
  calc
    ‖Complex.exp w‖ = ‖2 * Complex.cosh w - Complex.exp (-w)‖:= by
      congr 1; unfold Complex.cosh; ring
    _ ≤ _:= (norm_sub_le ..).trans (by
      rw [norm_mul,Complex.norm_ofNat,Complex.exp_neg,norm_inv]
      exact add_le_add le_rfl (inv_le_one_of_one_le₀ h))
private theorem hcosh (w v:ℂ) :
    ‖Complex.cosh v‖ ≤ Real.exp ‖v - w‖ * (2 * ‖Complex.cosh w‖ + 1):= by
  have aux (a b:ℂ):‖Complex.exp a‖ ≤ Real.exp ‖a - b‖ * (2 * ‖Complex.cosh b‖ + 1):= by
    calc
      ‖Complex.exp a‖ = Real.exp (a - b).re * ‖Complex.exp b‖:= by
        rw [← Complex.norm_exp,← norm_mul,← Complex.exp_add,sub_add_cancel]
      _ ≤ _:= mul_le_mul (Real.exp_le_exp.mpr (Complex.re_le_norm _)) (hexp _)
        (norm_nonneg _) (Real.exp_pos _).le
  have h:= aux (-v) (-w)
  rw [← neg_sub',norm_neg,Complex.cosh_neg] at h
  rw [Complex.cosh,norm_div,Complex.norm_ofNat]
  linarith [norm_add_le (Complex.exp v) (Complex.exp (-v)),aux v w]
private theorem exists_acosh (hr:0 < r) (hf:DifferentiableOn ℂ f (ball c r))
    (hn:∀ z ∈ ball c r,∀ m:ℤ,f z ≠ m) :
    ∃ h:ℂ→ ℂ,DifferentiableOn ℂ h (ball c r) ∧
      ∀ z ∈ ball c r,Complex.cosh (h z) = f z:= by
  have harg:∀ z ∈ ball c r,f z ^ 2 - 1 ≠ 0:= by
    intro z hz
    rw [← one_pow (n:= 2),sq_sub_sq]
    exact mul_ne_zero
      (mt eq_neg_of_add_eq_zero_left (by simpa using hn z hz (-1)))
      (sub_ne_zero.mpr (by simpa using hn z hz 1))
  obtain ⟨w,wd,we⟩:= exists_sqrt hr ((hf.pow 2).sub_const 1) harg
  have hid (z) (hz:z ∈ ball c r):(f z + w z) * (f z - w z) = 1:= by
    rw [← sq_sub_sq,we z hz]
    change _ - (f z ^ 2 - 1) = _
    ring
  obtain ⟨h,hd,he,-⟩:= exists_log hr (hf.add wd)
    (fun z hz => left_ne_zero_of_mul_eq_one (hid z hz))
  refine ⟨h,hd,fun z hz => ?_⟩
  rw [Complex.cosh,Complex.exp_neg,he z hz]
  change (_ + (f z + w z)⁻¹) / _ = _
  rw [inv_eq_of_mul_eq_one_right (hid z hz)]
  simp
private theorem omit_int_bound {s:ℝ} (hs:0 ≤ s) (hsr:s < r)
    (hf:DifferentiableOn ℂ f (ball c r))
    (hn:∀ z ∈ ball c r,∀ m:ℤ,f z ≠ m)
    {z:ℂ} (hz:z ∈ closedBall c s) :
    ‖f z‖ ≤ Real.exp (480 / (r - s) * s) * (2 * ‖f c‖ + 1):= by
  obtain ⟨h,hd,he⟩:= exists_acosh (hs.trans_lt hsr) hf hn
  have hs':0 < r - s:= sub_pos.mpr hsr
  have sub:= closedBall_subset_ball (x:= c) hsr
  have hd':∀ x ∈ closedBall c s,‖deriv h x‖ ≤ 480 / (r - s):= by
    intro x hx
    have sub':ball x (r - s) ⊆ ball c r :=
      ball_subset_ball' (by linarith [mem_closedBall.mp hx])
    rw [le_div_iff₀ hs']
    by_contra! bad
    obtain ⟨a,ha⟩:= bloch hs' (hd.mono sub')
    obtain ⟨w,m,hw,hew⟩:= cosh_net a
    obtain ⟨y,hy,rfl⟩:= ha (mem_ball.mpr (hw.trans_lt (by linarith)))
    exact hn y (sub' hy) m ((he y (sub' hy)).symm.trans hew)
  have hc:= mem_closedBall_self (x:= c) hs
  have var:= (convex_closedBall c s).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => hd.differentiableAt (isOpen_ball.mem_nhds (sub hx))) hd' hc hz
  rw [← he c (sub hc),← he z (sub hz)]
  refine (hcosh (h c) (h z)).trans ?_
  gcongr
  refine var.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rwa [← dist_eq_norm]
theorem schottky {s:ℝ} (hs:0 ≤ s) (hsr:s < r)
    (hf:DifferentiableOn ℂ f (ball c r))
    (h0:∀ z ∈ ball c r,f z ≠ 0)
    (h1:∀ z ∈ ball c r,f z ≠ 1)
    {z:ℂ} (hz:z ∈ closedBall c s) :
    |Real.log ‖f z‖| ≤ Real.exp (480 / (r - s) * s) * (2 * ‖Complex.log (f c)‖ + 8):= by
  have ht:((2 * Real.pi * Complex.I)) ≠ 0:= by
    exact mul_ne_zero (by exact_mod_cast mul_ne_zero (by norm_num) Real.pi_ne_zero) Complex.I_ne_zero
  obtain ⟨g,gd,ge,gc⟩:= exists_log (hs.trans_lt hsr) hf h0
  have hn:∀ x ∈ ball c r,∀ m:ℤ,g x / ((2 * Real.pi * Complex.I)) ≠ m:= by
    intro x hx m e
    apply h1 x hx
    rw [← ge x hx,(div_eq_iff ht).mp e,Complex.exp_int_mul_two_pi_mul_I]
  rw [← ge z (closedBall_subset_ball hsr hz),Complex.norm_exp,Real.log_exp,← gc]
  refine (Complex.abs_re_le_norm _).trans ?_
  have bd:= omit_int_bound hs hsr (gd.div_const ((2 * Real.pi * Complex.I))) hn hz
  change ‖g z / ((2 * Real.pi * Complex.I))‖ ≤ _ * (2 * ‖g c / ((2 * Real.pi * Complex.I))‖ + 1) at bd
  rw [norm_div,norm_div,div_le_iff₀ (norm_pos_iff.mpr ht),mul_assoc,
    add_mul,one_mul,mul_assoc,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ht)] at bd
  refine bd.trans ?_
  gcongr
  rw [norm_mul,Complex.norm_I,mul_one,norm_mul,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
  linarith [Real.pi_le_four]
private theorem schottky' {s:ℝ} {a b:ℂ} {B:ℝ} (hab:a ≠ b)
    (hs:0 ≤ s) (hsr:s < r)
    (hf:DifferentiableOn ℂ f (ball c r))
    (ha:∀ z ∈ ball c r,f z ≠ a)
    (hb:∀ z ∈ ball c r,f z ≠ b)
    (hB:Real.exp (480 / (r - s) * s) * (2 * ‖Complex.log ((f c - a) / (b - a))‖ + 8) ≤ B)
    {z:ℂ} (hz:z ∈ closedBall c s) :
    Real.exp (-B) * ‖b - a‖ ≤ ‖f z - a‖ ∧ ‖f z‖ ≤ Real.exp B * ‖b - a‖ + ‖a‖:= by
  have hba:= sub_ne_zero.mpr hab.symm
  have h0:∀ x ∈ ball c r,(f x - a) / (b - a) ≠ 0 :=
    fun x hx => div_ne_zero (sub_ne_zero.mpr (ha x hx)) hba
  have h1:∀ x ∈ ball c r,(f x - a) / (b - a) ≠ 1:= by
    intro x hx
    simpa [div_eq_one_iff_eq hba] using hb x hx
  obtain ⟨l,u⟩:= abs_le.mp ((schottky hs hsr
    ((hf.sub_const _).div_const _) h0 h1 hz).trans hB)
  have hp:= norm_pos_iff.mpr (h0 z (closedBall_subset_ball hsr hz))
  have hpl:= (Real.le_log_iff_exp_le hp).mp l
  have hpu:= (Real.log_le_iff_le_exp hp).mp u
  rw [norm_div,le_div_iff₀ (norm_pos_iff.mpr hba)] at hpl
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hba)] at hpu
  exact ⟨hpl,(norm_le_norm_sub_add (f z) a).trans (by gcongr)⟩
theorem schottky_uniform {s:ℝ} {a b:ℂ} (hab:a ≠ b)
    (hs:0 ≤ s) (hsr:s < r) (c w:ℂ) :
    ∃ δ > 0,∃ C:ℝ,∀ ⦃f:ℂ→ ℂ⦄,DifferentiableOn ℂ f (ball c r)→ f c = w →
      (∀ z ∈ ball c r,f z ≠ a) →
      (∀ z ∈ ball c r,f z ≠ b) →
      ∀ z ∈ closedBall c s,δ ≤ ‖f z - a‖ ∧ ‖f z‖ ≤ C:= by
  let B:= Real.exp (480 / (r - s) * s) * (2 * ‖Complex.log ((w - a) / (b - a))‖ + 8)
  refine ⟨Real.exp (-B) * ‖b - a‖,mul_pos (Real.exp_pos _)
      (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)),Real.exp B * ‖b - a‖ + ‖a‖,
    fun f hf he ha hb z hz => schottky' hab hs hsr hf ha hb ?_ hz⟩
  rw [he]
private theorem log_bound {z:ℂ} (l:1/4 ≤ ‖z‖) (u:‖z‖ ≤ 1) :
    ‖Complex.log z‖ ≤ 7:= by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re,Complex.log_im]
  rw [abs_of_nonpos (Real.log_nonpos (by linarith) u)]
  have hl:-3 ≤ Real.log ‖z‖:= by
    rw [Real.le_log_iff_exp_le (by linarith),Real.exp_neg]
    exact (show (Real.exp 3)⁻¹ ≤ 1/4 by
      rw [← one_div]
      gcongr; linarith [Real.add_one_le_exp 3]).trans l
  linarith [(Complex.abs_arg_le_pi z).trans Real.pi_le_four]
theorem schottky_small {R:ℝ} (hR:100 ≤ R)
    (hf:DifferentiableOn ℂ f (ball 0 1)) (h0:‖f 0‖ ≤ R)
    (ha:∀ z ∈ ball 0 1,f z ≠ -(2 * R:ℂ))
    (hb:∀ z ∈ ball 0 1,f z ≠ 2 * R)
    {z:ℂ} (hz:‖z‖ ≤ 1/1000) :
    ‖f z‖ ≤ R^20:= by
  let a:= -(2 * R:ℂ)
  let b:= (2 * R:ℂ)
  have hp:0 < R:= by linarith
  have ha':‖a‖ = 2 * R:= by simp [a,abs_of_pos hp]
  have hb':‖b - a‖ = 4 * R:= by
    rw [show b - a = 4 * R by unfold a b; ring]
    simp [abs_of_pos hp]
  have hab:= sub_ne_zero.mp (norm_pos_iff.mp (show 0 < ‖b - a‖ by rw [hb']; positivity))
  have hlog:‖Complex.log ((f 0 - a) / (b - a))‖ ≤ 7:= by
    apply log_bound
    · rw [norm_div,hb',le_div_iff₀ (by positivity),norm_sub_rev]
      linarith [norm_le_norm_sub_add a (f 0)]
    · rw [norm_div,hb',div_le_iff₀ (by positivity)]
      linarith [norm_sub_le (f 0) a]
  have half:Real.exp (1/2) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have B:Real.exp (480 / (1 - 1/1000) * (1/1000)) *
      (2 * ‖Complex.log ((f 0 - a) / (b - a))‖ + 8) ≤ 44:= by
    rw [show (44:ℝ) = 2 * (2 * 7 + 8) by norm_num]
    gcongr
    exact le_trans (Real.exp_le_exp.mpr (by norm_num)) half
  have be:Real.exp 44 ≤ R^15:= calc
    _ = Real.exp (1/2) ^ 88:= by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ 2 ^ 88:= by gcongr
    _ ≤ 100 ^ 15:= by norm_num
    _ ≤ _:= by gcongr
  refine (schottky' hab.symm (by norm_num) (by norm_num) hf ha hb B (by simpa using hz)).2.trans ?_
  rw [ha',hb']
  have hr1:1 ≤ R:= by linarith
  calc
    _ ≤ R^15 * (4 * R) + R^15 * (2 * R):= add_le_add
      (by gcongr)
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hr1))
    _ = R^16 * 6:= by ring
    _ ≤ R^16 * R^4:= by
      gcongr
      exact le_trans (by linarith) (le_self_pow₀ hr1 (by decide))
    _ = _:= by ring
variable {ι E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U:Set ℂ} {L:Filter ι} {F:ι→ ℂ→ E} {g:ℂ→ E}
theorem locallyUniform_of_bounded [L.NeBot] {C:ℝ} (hU:IsOpen U)
    (hF:∀ᶠ i in L,DifferentiableOn ℂ (F i) U ∧ ∀ x ∈ U,‖F i x‖ ≤ C)
    (hpt:∀ x ∈ U,Tendsto (fun i => F i x) L (𝓝 (g x))) :
    TendstoLocallyUniformlyOn F g L U:= by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨s,hs,hsub⟩:= Metric.isOpen_iff.mp hU x hx
  let k:= (C + C) / s
  have lip:∀ᶠ i in L,∀ y ∈ ball x s,dist (F i y) (F i x) ≤ k * dist y x:= by
    filter_upwards [hF] with i hi y hy
    exact Complex.dist_le_div_mul_dist_of_mapsTo_ball (hi.1.mono hsub)
      (fun z hz => mem_closedBall.mpr ((dist_le_norm_add_norm ..).trans
        (add_le_add (hi.2 z (hsub hz)) (hi.2 x hx)))) hy
  refine ⟨ball x s ∩ {y | k * dist y x < ε/3},mem_nhdsWithin_of_mem_nhds ?_,?_⟩
  · refine inter_mem (ball_mem_nhds _ hs)
      ((isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_)
    simpa using hε
  · filter_upwards [lip,Metric.tendsto_nhds.mp (hpt x hx) (ε/3) (by positivity)]
      with i hi hix y hy
    refine (dist_triangle4 _ (g x) (F i x) _).trans_lt ?_
    have hgy:dist (g y) (g x) ≤ k * dist y x :=
      le_of_tendsto ((hpt y (hsub hy.1)).dist (hpt x hx)) (lip.mono fun _ h => h y hy.1)
    rw [dist_comm (g x),dist_comm (F i x) (F i y)]
    linarith [hi y hy.1,(show k * dist y x < ε/3 from hy.2)]
theorem holomorphic_of_bounded [L.NeBot] [CompleteSpace E] {C:ℝ}
    (hU:IsOpen U)
    (hF:∀ᶠ i in L,DifferentiableOn ℂ (F i) U ∧ ∀ x ∈ U,‖F i x‖ ≤ C)
    (hpt:∀ x ∈ U,Tendsto (fun i => F i x) L (𝓝 (g x))) :
    DifferentiableOn ℂ g U :=
  (locallyUniform_of_bounded hU hF hpt).differentiableOn (hF.mono fun _ h => h.1) hU
theorem normal_limit [ProperSpace E] (p:Ultrafilter ι)
    (hF:∀ x ∈ U,∃ V ⊆ U,IsOpen V ∧ x ∈ V ∧
      ∃ C:ℝ,∀ᶠ i in (p:Filter ι),DifferentiableOn ℂ (F i) V ∧ ∀ y ∈ V,‖F i y‖ ≤ C) :
    ∃ g:ℂ→ E,DifferentiableOn ℂ g U ∧
      ∀ x ∈ U,∀ a:ι→ ℂ,Tendsto a p (𝓝 x)→ Tendsto (fun i => F i (a i)) p (𝓝 (g x)):= by
  have hpt:∀ x:ℂ,∃ y:E,x ∈ U→ Tendsto (fun i => F i x) p (𝓝 y):= by
    intro x
    by_cases hx:x ∈ U
    · obtain ⟨_,-,-,hxV,C,hb⟩:= hF x hx
      have he:∀ᶠ i in (p:Filter ι),F i x ∈ closedBall 0 C :=
        hb.mono fun i h => mem_closedBall_zero_iff.mpr (h.2 x hxV)
      obtain ⟨y,-,hy⟩:= (isCompact_closedBall (0:E) C).ultrafilter_le_nhds
        (p.map fun i => F i x) (le_principal_iff.mpr he)
      exact ⟨y,fun _ => hy⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose g hg using hpt
  have gd:DifferentiableOn ℂ g U:= by
    intro x hx
    obtain ⟨V,sub,ho,hxV,C,hb⟩:= hF x hx
    exact ((holomorphic_of_bounded ho hb (fun y hy => hg y (sub hy))).differentiableAt
      (ho.mem_nhds hxV)).differentiableWithinAt
  refine ⟨g,gd,fun x hx a ha => ?_⟩
  obtain ⟨V,sub,ho,hxV,C,hb⟩:= hF x hx
  exact (locallyUniform_of_bounded ho hb (fun y hy => hg y (sub hy))).tendsto_comp
    ((gd.continuousOn x hx).mono sub) hxV (by rwa [ho.nhdsWithin_eq hxV])
end OAT.Curves.Kernel.Disc
end

-- Geo.Analytic.Plots
section
section
noncomputable section
namespace OAT.Analytic
open Set Topology Filter
open scoped ContDiff
public abbrev Cn (n:ℕ):= Fin n→ ℂ
public inductive Reg where
| smooth
| hol
deriving DecidableEq
namespace Reg
public instance:PartialOrder Reg where
  le i j:= i = smooth ∨ j = hol
  le_refl i:= by cases i <;> simp
  le_trans i j k:= by cases i <;> cases j <;> cases k <;> simp
  le_antisymm i j:= by cases i <;> cases j <;> simp
@[simp] lemma smooth_le (k:Reg):smooth ≤ k:= .inl rfl
@[simp] lemma le_hol (k:Reg):k ≤ hol:= .inr rfl
@[simp] lemma not_hol_le_smooth:¬ hol ≤ smooth:= by rintro (h|h) <;> cases h
@[simp] lemma le_smooth {k:Reg}:k ≤ smooth ↔ k = smooth :=
  ⟨(·.antisymm (smooth_le k)),le_of_eq⟩
@[simp] lemma hol_le {k:Reg}:hol ≤ k ↔ k = hol :=
  ⟨(le_hol k).antisymm,fun h => le_of_eq h.symm⟩
end Reg
variable {k l:Reg}
public def SmoothNear {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (f:E→ F) (x:E):Prop :=
  ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ f y
namespace SmoothNear
variable {E F G:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {f f':E→ F} {g:F→ G} {x:E}
protected lemma contDiffAt (h:SmoothNear f x):ContDiffAt ℝ ∞ f x :=
  mem_of_mem_nhds h
protected lemma eventually (h:SmoothNear f x):∀ᶠ y in 𝓝 x,SmoothNear f y :=
  eventually_eventually_nhds.mpr h
protected lemma continuousAt (h:SmoothNear f x):ContinuousAt f x :=
  h.contDiffAt.continuousAt
protected lemma congr (h:SmoothNear f x) (he:f =ᶠ[𝓝 x] f'):SmoothNear f' x :=
  (Eventually.and h (eventually_eventually_nhds.mpr he.symm)).mono fun _ hy =>
    hy.1.congr_of_eventuallyEq hy.2
protected lemma comp (hg:SmoothNear g (f x)) (hf:SmoothNear f x) :
    SmoothNear (g ∘ f) x :=
  (Eventually.and hf (hf.continuousAt.tendsto.eventually hg)).mono fun _ hy => hy.2.comp _ hy.1
lemma of_contDiff (h:ContDiff ℝ ∞ f):SmoothNear f x :=
  .of_forall (fun _ => h.contDiffAt)
lemma of_analyticAt [NormedSpace ℂ E] [NormedSpace ℂ F] [CompleteSpace F]
    (h:AnalyticAt ℂ f x):SmoothNear f x :=
  h.eventually_analyticAt.mono fun _ hy => hy.contDiffAt.restrict_scalars ℝ
end SmoothNear
section
variable {E F G:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  [NormedSpace ℂ E] [NormedSpace ℂ F] [NormedSpace ℂ G]
  {f f':E→ F} {g:F→ G} {x:E}
public def ModelRegAt (k:Reg) (f:E→ F) (x:E):Prop:= match k with
  | .smooth => SmoothNear f x
  | .hol => AnalyticAt ℂ f x
namespace ModelRegAt
protected lemma congr (h:ModelRegAt k f x) (he:f =ᶠ[𝓝 x] f'):ModelRegAt k f' x:= by
  cases k
  · exact SmoothNear.congr h he
  · exact AnalyticAt.congr h he
protected lemma comp (hg:ModelRegAt k g (f x)) (hf:ModelRegAt k f x) :
    ModelRegAt k (g ∘ f) x:= by
  cases k
  · exact SmoothNear.comp hg hf
  · exact AnalyticAt.comp hg hf
protected lemma const {y:F}:ModelRegAt k (fun _ => y) x:= by
  cases k
  · exact SmoothNear.of_contDiff contDiff_const
  · exact analyticAt_const
protected lemma id:ModelRegAt k id x:= by
  cases k
  · exact SmoothNear.of_contDiff contDiff_id
  · exact analyticAt_id
variable [CompleteSpace F]
protected lemma smoothNear (h:ModelRegAt k f x):SmoothNear f x:= by
  cases k
  · exact h
  · exact .of_analyticAt h
protected lemma mono (h:ModelRegAt k f x) (le:l ≤ k):ModelRegAt l f x:= by
  cases l
  · exact h.smoothNear
  · cases Reg.hol_le.mp le; exact h
protected lemma continuousAt (h:ModelRegAt k f x):ContinuousAt f x :=
  h.smoothNear.continuousAt
protected lemma eventually (h:ModelRegAt k f x):∀ᶠ y in 𝓝 x,ModelRegAt k f y:= by
  cases k
  · exact SmoothNear.eventually h
  · exact AnalyticAt.eventually_analyticAt h
end ModelRegAt
end
public class Plots (X:Type*) [TopologicalSpace X] where
  PlotAt (k:Reg) {n:ℕ}:(Cn n→ X)→ Cn n→ Prop
  congr {k:Reg} {n:ℕ} {f g:Cn n→ X} {x:Cn n} :
    PlotAt k f x→ f =ᶠ[𝓝 x] g→ PlotAt k g x
  eventually {k:Reg} {n:ℕ} {f:Cn n→ X} {x:Cn n} :
    PlotAt k f x→ ∀ᶠ y in 𝓝 x,PlotAt k f y
  continuousAt {k:Reg} {n:ℕ} {f:Cn n→ X} {x:Cn n} :
    PlotAt k f x→ ContinuousAt f x
  const {k:Reg} {n:ℕ} {x:Cn n} {c:X}:PlotAt k (fun _ => c) x
  mono {k l:Reg} {n:ℕ} {f:Cn n→ X} {x:Cn n} :
    PlotAt k f x→ l ≤ k→ PlotAt l f x
  precomp {k:Reg} {m n:ℕ} {f:Cn n→ X} {g:Cn m→ Cn n} {x:Cn m} :
    PlotAt k f (g x)→ ModelRegAt k g x→ PlotAt k (f ∘ g) x
export Plots (PlotAt)
namespace Plots.PlotAt
alias congr:= Plots.congr
alias eventually:= Plots.eventually
alias continuousAt:= Plots.continuousAt
alias const:= Plots.const
alias mono:= Plots.mono
alias precomp:= Plots.precomp
end Plots.PlotAt
variable {X Y Z:Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [Plots X] [Plots Y] [Plots Z]
public def RegAt (k:Reg) (f:X→ Y) (x:X):Prop :=
  ∀ᶠ y in 𝓝 x,ContinuousAt f y ∧
    ∀ ⦃l:Reg⦄,l ≤ k→ ∀ ⦃n:ℕ⦄ ⦃p:Cn n→ X⦄ ⦃t:Cn n⦄,
      p t = y→ PlotAt l p t→ PlotAt l (f ∘ p) t
public abbrev SmoothAt (f:X→ Y) (x:X):Prop:= RegAt Reg.smooth f x
public abbrev HolAt (f:X→ Y) (x:X):Prop:= RegAt Reg.hol f x
public def RegOn (k:Reg) (f:X→ Y) (s:Set X):Prop :=
  ∀ ⦃x⦄,x ∈ s→ RegAt k f x
public abbrev SmoothOn (f:X→ Y) (s:Set X):Prop:= RegOn Reg.smooth f s
public abbrev HolOn (f:X→ Y) (s:Set X):Prop:= RegOn Reg.hol f s
variable {f f':X→ Y} {x:X} {g:Y→ Z}
namespace RegAt
protected lemma eventually (h:RegAt k f x):∀ᶠ y in 𝓝 x,RegAt k f y :=
  eventually_eventually_nhds.mpr h
protected lemma continuousAt (h:RegAt k f x):ContinuousAt f x :=
  (Filter.Eventually.self_of_nhds h).1
lemma comp_plot_of_le {n:ℕ} {p:Cn n→ X} {t:Cn n} (h:RegAt k f (p t))
    (le:l ≤ k) (hp:PlotAt l p t):PlotAt l (f ∘ p) t :=
  (Filter.Eventually.self_of_nhds h).2 le rfl hp
lemma comp_plot {n:ℕ} {p:Cn n→ X} {t:Cn n} (h:RegAt k f (p t))
    (hp:PlotAt k p t):PlotAt k (f ∘ p) t :=
  h.comp_plot_of_le le_rfl hp
protected lemma mono (h:RegAt k f x) (le:l ≤ k):RegAt l f x :=
  Eventually.mono h fun _ hy => ⟨hy.1,fun _ hl' => hy.2 (hl'.trans le)⟩
lemma smoothAt (h:RegAt k f x):SmoothAt f x:= h.mono (Reg.smooth_le k)
lemma of_holAt (h:HolAt f x):RegAt k f x:= h.mono (Reg.le_hol k)
protected lemma congr (h:RegAt k f x) (he:f =ᶠ[𝓝 x] f'):RegAt k f' x:= by
  filter_upwards [h,eventually_eventually_nhds.mpr he] with y hy he'
  refine ⟨hy.1.congr he',?_⟩
  rintro _ le _ _ _ rfl hp
  exact (hy.2 le rfl hp).congr (hp.continuousAt.tendsto.eventually he')
protected lemma comp (hg:RegAt k g (f x)) (hf:RegAt k f x):RegAt k (g ∘ f) x:= by
  filter_upwards [hf.eventually,hf.continuousAt.tendsto.eventually hg.eventually] with y hf' hg'
  refine ⟨hg'.continuousAt.comp hf'.continuousAt,?_⟩
  rintro _ le _ p t rfl hp
  exact hg'.comp_plot_of_le (p:= f ∘ p) le (hf'.comp_plot_of_le le hp)
lemma fun_comp (hg:RegAt k g (f x)) (hf:RegAt k f x):RegAt k (fun y => g (f y)) x :=
  hg.comp hf
lemma regOn (h:RegAt k f x):∃ s ∈ 𝓝 x,RegOn k f s :=
  ⟨{y | RegAt k f y},h.eventually,fun _ hy => hy⟩
end RegAt
lemma isOpen_regAt:IsOpen {x | RegAt k f x} :=
  isOpen_iff_mem_nhds.2 fun _ h => RegAt.eventually h
lemma regAt_const {c:Y}:RegAt k (fun _ => c) x :=
  Eventually.of_forall fun _ => ⟨continuousAt_const,fun _ _ _ _ _ _ _ => Plots.const⟩
lemma regAt_id:RegAt k (fun x => x) x :=
  Eventually.of_forall fun _ => ⟨continuousAt_id,fun _ _ _ _ _ _ hp => hp⟩
variable {s t:Set X} {u:Set Y}
namespace RegOn
protected lemma regAt (h:RegOn k f s) (hx:x ∈ s):RegAt k f x:= h hx
protected lemma continuousOn (h:RegOn k f s):ContinuousOn f s :=
  fun _ hx => (h hx).continuousAt.continuousWithinAt
protected lemma mono (h:RegOn k f s) (ht:t ⊆ s):RegOn k f t:= fun _ hx => h (ht hx)
protected lemma of_le (h:RegOn k f s) (le:l ≤ k):RegOn l f s :=
  fun _ hx => (h hx).mono le
protected lemma smoothOn (h:RegOn k f s):SmoothOn f s:= h.of_le (Reg.smooth_le k)
lemma congr' (h:RegOn k f s) (he:∀ x ∈ s,f =ᶠ[𝓝 x] f'):RegOn k f' s :=
  fun _ hx => (h hx).congr (he _ hx)
protected lemma congr (h:RegOn k f s) (hs:IsOpen s) (he:EqOn f f' s):RegOn k f' s :=
  h.congr' fun _ hx => (hs.eventually_mem hx).mono fun _ hy => he hy
protected lemma comp (hg:RegOn k g u) (hf:RegOn k f s) (hm:MapsTo f s u) :
    RegOn k (g ∘ f) s :=
  fun _ hx => (hg (hm hx)).comp (hf hx)
end RegOn
lemma regOn_const {c:Y}:RegOn k (fun _ => c) s:= fun _ _ => regAt_const
lemma regOn_id:RegOn k id s:= fun _ _ => regAt_id
section Initial
variable {A:Type*} [TopologicalSpace A] {I:Type*} {T:I→ Type*}
  [∀ i,TopologicalSpace (T i)] [∀ i,Plots (T i)]
  (pr:∀ i,A→ T i) (d:I→ Set A)
public def Plots.initial:Plots A where
  PlotAt k _ p t :=
    ∀ᶠ b in 𝓝 t,ContinuousAt p b ∧ ∀ i,p b ∈ d i→ PlotAt k (pr i ∘ p) b
  congr h he:= by
    filter_upwards [h,he,eventually_eventually_nhds.mpr he] with b hb he' he''
    refine ⟨hb.1.congr he'',fun i hi => ?_⟩
    rw [← he'] at hi
    exact (hb.2 i hi).congr (EventuallyEq.fun_comp he'' (pr i))
  eventually:= eventually_eventually_nhds.mpr
  continuousAt h:= (Eventually.self_of_nhds h).1
  const:= Eventually.of_forall fun _ => ⟨continuousAt_const,fun _ _ => Plots.const⟩
  mono h le:= h.mono fun _ hb => ⟨hb.1,fun i hi => (hb.2 i hi).mono le⟩
  precomp hp hg:= by
    filter_upwards [hg.continuousAt.tendsto.eventually hp,hg.eventually] with b hb hg'
    exact ⟨hb.1.comp hg'.continuousAt,fun i hi => (hb.2 i hi).precomp hg'⟩
lemma regOn_initial (i:I) (hd:IsOpen (d i)) (hc:ContinuousOn (pr i) (d i)) :
    letI:= Plots.initial pr d
    RegOn k (pr i) (d i):= by
  intro a ha
  filter_upwards [hd.eventually_mem ha] with b hb
  refine ⟨hc.continuousAt (hd.mem_nhds hb),?_⟩
  rintro l _ _ _ _ rfl hp
  exact (Eventually.self_of_nhds hp).2 i hb
lemma regAt_initial {h:X→ A}
    (hreg:∀ᶠ y in 𝓝 x,ContinuousAt h y ∧
      ∀ i,h y ∈ d i→ RegAt k (pr i ∘ h) y) :
    letI:= Plots.initial pr d
    RegAt k h x:= by
  filter_upwards [hreg,eventually_eventually_nhds.mpr hreg] with y hy hy'
  refine ⟨hy.1,?_⟩
  rintro l le _ p t rfl hp
  filter_upwards [hp.continuousAt.tendsto.eventually hy',hp.eventually] with b hb hp'
  exact ⟨hb.1.comp hp'.continuousAt,fun i hi => (hb.2 i hi).comp_plot_of_le le hp'⟩
end Initial
section Induced
variable {A:Type*} [TopologicalSpace A] (j:A→ Y)
public def Plots.induced:Plots A :=
  Plots.initial (fun _:Unit => j) (fun _ => univ)
lemma regAt_induced (hj:Continuous j) {a:A} :
    letI:= Plots.induced j
    RegAt k j a :=
  regOn_initial (k:= k) (fun _ => j) (fun _ => univ) () isOpen_univ hj.continuousOn (mem_univ a)
lemma regAt_induced_of_comp {h:X→ A} (hc:∀ᶠ y in 𝓝 x,ContinuousAt h y)
    (hreg:RegAt k (j ∘ h) x) :
    letI:= Plots.induced j
    RegAt k h x :=
  regAt_initial (fun _:Unit => j) (fun _ => univ)
    ((hc.and hreg.eventually).mono fun _ hy => ⟨hy.1,fun _ _ => hy.2⟩)
lemma regAt_induced_iff (hj:IsInducing j) {h:X→ A} :
    letI:= Plots.induced j
    RegAt k h x ↔ RegAt k (j ∘ h) x:= by
  let:= Plots.induced j
  refine ⟨fun hh => (regAt_induced j hj.continuous).comp hh,fun hh =>
    regAt_induced_of_comp j ?_ hh⟩
  exact hh.eventually.mono fun _ hy => hj.continuousAt_iff.mpr hy.continuousAt
end Induced
section Subtype
public instance {p:X→ Prop}:Plots (Subtype p) :=
  Plots.induced Subtype.val
lemma regAt_subtype {p:Y→ Prop} {h:X→ Subtype p} :
    RegAt k h x ↔ RegAt k (fun x => (h x:Y)) x :=
  regAt_induced_iff Subtype.val (IsInducing.subtypeVal (t:= {y | p y}))
lemma regAt_subtype_val {p:X→ Prop} {x:Subtype p} :
    RegAt k (fun y => y.1) x :=
  regAt_induced Subtype.val continuous_subtype_val
lemma RegAt.subtype_val {p:Y→ Prop} {h:X→ Subtype p} (hh:RegAt k h x) :
    RegAt k (fun x => (h x:Y)) x:= regAt_subtype.mp hh
lemma RegAt.subtype_mk {p:Y→ Prop} (hf:RegAt k f x) (hp:∀ x,p (f x)) :
    RegAt k (fun x => (⟨f x,hp x⟩:Subtype p)) x :=
  regAt_subtype.mpr hf
lemma RegAt.restrict (hf:RegAt k f x) (hx:x ∈ s) :
    RegAt k (s.domRestrict f) ⟨x,hx⟩ :=
  hf.comp (f:= Subtype.val) regAt_subtype_val
end Subtype
public instance:Plots (X × Y) where
  PlotAt k _ p t:= PlotAt k (Prod.fst ∘ p) t ∧ PlotAt k (Prod.snd ∘ p) t
  congr h he:= ⟨h.1.congr (he.fun_comp _),h.2.congr (he.fun_comp _)⟩
  eventually h:= h.1.eventually.and h.2.eventually
  continuousAt h:= h.1.continuousAt.prodMk_nhds h.2.continuousAt
  mono h le:= ⟨h.1.mono le,h.2.mono le⟩
  precomp hp hg:= ⟨hp.1.precomp hg,hp.2.precomp hg⟩
  const:= ⟨Plots.const,Plots.const⟩
lemma plotAt_prod {n:ℕ} {p:Cn n→ X × Y} {t:Cn n} :
    PlotAt k p t ↔ PlotAt k (Prod.fst ∘ p) t ∧ PlotAt k (Prod.snd ∘ p) t:= Iff.rfl
lemma regAt_fst {xy:X × Y}:RegAt k Prod.fst xy :=
  Eventually.of_forall fun _ => ⟨continuous_fst.continuousAt,fun _ _ _ _ _ _ hp => hp.1⟩
lemma regAt_snd {xy:X × Y}:RegAt k Prod.snd xy :=
  Eventually.of_forall fun _ => ⟨continuous_snd.continuousAt,fun _ _ _ _ _ _ hp => hp.2⟩
lemma RegAt.fst {h:X→ Y × Z} (hh:RegAt k h x):RegAt k (fun x => (h x).1) x :=
  regAt_fst.comp hh
lemma RegAt.snd {h:X→ Y × Z} (hh:RegAt k h x):RegAt k (fun x => (h x).2) x :=
  regAt_snd.comp hh
lemma RegAt.prodMk {h:X→ Z} (hf:RegAt k f x) (hh:RegAt k h x) :
    RegAt k (fun x => (f x,h x)) x:= by
  filter_upwards [hf,hh] with y hf' hh'
  exact ⟨hf'.1.prodMk_nhds hh'.1,fun _ le _ _ _ he hp =>
    ⟨hf'.2 le he hp,hh'.2 le he hp⟩⟩
lemma regAt_prod {h:X→ Y × Z} :
    RegAt k h x ↔ RegAt k (fun x => (h x).1) x ∧ RegAt k (fun x => (h x).2) x :=
  ⟨fun hh => ⟨hh.fst,hh.snd⟩,fun hh => hh.1.prodMk hh.2⟩
section Pi
variable {I:Type*} {T:I→ Type*} [∀ i,TopologicalSpace (T i)] [∀ i,Plots (T i)]
  {h:X→ ∀ i,T i}
public instance:Plots (∀ i,T i) :=
  Plots.initial (fun i h => h i) (fun _ => univ)
lemma regAt_apply (i:I) {a:∀ i,T i}:RegAt k (fun u => u i) a :=
  regOn_initial (k:= k) (fun i (h:∀ i,T i) => h i) (fun _ => univ) i isOpen_univ
    (continuous_apply i).continuousOn (mem_univ a)
lemma RegAt.apply (hh:RegAt k h x) (i:I):RegAt k (fun x => h x i) x :=
  (regAt_apply i).comp hh
lemma regAt_pi' :
    RegAt k h x ↔ ∀ᶠ y in 𝓝 x,∀ i,RegAt k (fun x => h x i) y :=
  ⟨fun hh => hh.eventually.mono fun _ hy => hy.apply,
    fun hh => regAt_initial (fun i (h:∀ i,T i) => h i) (fun _ => univ)
      (hh.mono fun _ hy => ⟨continuousAt_pi.mpr fun i => (hy i).continuousAt,fun i _ => hy i⟩)⟩
lemma regAt_pi [Finite I] :
    RegAt k h x ↔ ∀ i,RegAt k (fun x => h x i) x :=
  ⟨fun hh => hh.apply,
    fun hh => regAt_pi'.mpr (eventually_all.mpr fun i => (hh i).eventually)⟩
lemma RegAt.pi [Finite I] (hh:∀ i,RegAt k (fun x => h x i) x) :
    RegAt k (fun x i => h x i) x :=
  regAt_pi.mpr hh
lemma plotAt_pi [Finite I] {n:ℕ} {p:Cn n→ ∀ i,T i} {t:Cn n} :
    PlotAt k p t ↔ ∀ i,PlotAt k (fun t => p t i) t:= by
  refine ⟨fun hp i => (regAt_apply i).comp_plot hp,fun hp => ?_⟩
  have he:∀ᶠ b in 𝓝 t,∀ i,PlotAt k (fun t => p t i) b :=
    eventually_all.mpr fun i => (hp i).eventually
  exact he.mono fun _ hb => ⟨continuousAt_pi.mpr (fun i => (hb i).continuousAt),fun i _ => hb i⟩
end Pi
public class IsSmoothModel (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Plots E]:Prop where
  plotAt_smooth {n:ℕ} {f:Cn n→ E} {x:Cn n} :
    PlotAt .smooth f x ↔ SmoothNear f x
public class IsHolModel (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [Plots E]:Prop extends IsSmoothModel E where
  plotAt_hol {n:ℕ} {f:Cn n→ E} {x:Cn n}:PlotAt .hol f x ↔ AnalyticAt ℂ f x
export IsSmoothModel (plotAt_smooth)
export IsHolModel (plotAt_hol)
section
variable (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
public def Plots.ofReal:Plots E where
  PlotAt _:= SmoothNear
  congr:= SmoothNear.congr
  eventually:= SmoothNear.eventually
  continuousAt:= SmoothNear.continuousAt
  const:= .of_contDiff contDiff_const
  mono h _:= h
  precomp h hg:= h.comp hg.smoothNear
public instance:@IsSmoothModel E _ _ (Plots.ofReal E):= by
  let:= Plots.ofReal E
  exact { plotAt_smooth:= .rfl }
variable [NormedSpace ℂ E] [CompleteSpace E]
public def Plots.ofComplex:Plots E where
  PlotAt k:= ModelRegAt k
  congr:= ModelRegAt.congr
  eventually:= ModelRegAt.eventually
  continuousAt:= ModelRegAt.continuousAt
  const:= .const
  mono:= ModelRegAt.mono
  precomp:= ModelRegAt.comp
public instance isHolModel_ofComplex:@IsHolModel E _ _ _ (Plots.ofComplex E):= by
  let:= Plots.ofComplex E
  exact { plotAt_smooth:= .rfl,plotAt_hol:= .rfl }
end
public instance:Plots ℂ:= Plots.ofComplex ℂ
public instance:IsHolModel ℂ:= isHolModel_ofComplex ℂ
variable {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [Plots E] [Plots F]
lemma plotAt_model [NormedSpace ℂ E] [IsHolModel E] {n:ℕ} {p:Cn n→ E} {t:Cn n} :
    PlotAt k p t ↔ ModelRegAt k p t:= by
  cases k
  · exact plotAt_smooth
  · exact plotAt_hol
public instance [IsSmoothModel E] [IsSmoothModel F]:IsSmoothModel (E × F) where
  plotAt_smooth:= by
    intros
    rw [plotAt_prod,plotAt_smooth,plotAt_smooth]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact (Eventually.and h₁ h₂).mono fun _ hb => hb.1.prodMk hb.2
    · intro h
      exact ⟨Eventually.mono h fun _ hb => hb.fst,Eventually.mono h fun _ hb => hb.snd⟩
public instance [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F] :
    IsHolModel (E × F) where
  toIsSmoothModel:= inferInstance
  plotAt_hol:= by
    intros
    rw [plotAt_prod,plotAt_hol,plotAt_hol]
    exact ⟨fun h => h.1.prod h.2,fun h =>
      ⟨analyticAt_fst.comp h,analyticAt_snd.comp h⟩⟩
section
variable {I:Type*} [Fintype I] {T:I→ Type*}
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)] [∀ i,Plots (T i)]
public instance [∀ i,IsSmoothModel (T i)]:IsSmoothModel (∀ i,T i) where
  plotAt_smooth:= by
    intros
    rw [plotAt_pi]
    simp only [plotAt_smooth,SmoothNear,contDiffAt_pi,eventually_all]
public instance [∀ i,NormedSpace ℂ (T i)] [∀ i,IsHolModel (T i)] :
    IsHolModel (∀ i,T i) where
  toIsSmoothModel:= inferInstance
  plotAt_hol:= by
    intro n p t
    rw [plotAt_pi]
    simp only [plotAt_hol]
    exact (analyticAt_pi_iff (f:= fun i t => p t i)).symm
end
lemma regAt_cn {n:ℕ} {p:Cn n→ X} {t:Cn n} :
    RegAt k p t ↔ PlotAt k p t:= by
  constructor
  · intro h
    have hid:PlotAt k id t:= plotAt_model.mpr .id
    exact h.comp_plot (p:= id) hid
  · intro hp
    filter_upwards [hp.eventually] with b hb
    refine ⟨hb.continuousAt,?_⟩
    rintro l le _ _ _ rfl hq
    exact (hb.mono le).precomp (plotAt_model.mp hq)
alias ⟨RegAt.plotAt,Plots.PlotAt.regAt⟩:= regAt_cn
public instance:Plots ℝ:= Plots.induced Complex.ofReal
lemma regAt_ofReal_iff {h:X→ ℝ} :
    RegAt k (fun x => (h x:ℂ)) x ↔ RegAt k h x :=
  (regAt_induced_iff _ Complex.isometry_ofReal.isEmbedding.isInducing).symm
lemma RegAt.ofReal {h:X→ ℝ} (hh:RegAt k h x) :
    RegAt k (fun x => (h x:ℂ)) x:= regAt_ofReal_iff.mpr hh
public instance:IsSmoothModel ℝ where
  plotAt_smooth:= by
    intro n p t
    rw [← regAt_cn,← regAt_ofReal_iff,regAt_cn,plotAt_smooth]
    exact ⟨fun h => (SmoothNear.of_contDiff Complex.reCLM.contDiff).comp h,
      fun h => (SmoothNear.of_contDiff Complex.ofRealCLM.contDiff).comp h⟩
lemma SmoothNear.smoothAt [IsSmoothModel E] [IsSmoothModel F]
    {f:E→ F} {x:E} (h:SmoothNear f x):SmoothAt f x:= by
  filter_upwards [h.eventually] with y hy
  refine ⟨hy.continuousAt,?_⟩
  rintro l le _ _ _ rfl hp
  cases Reg.le_smooth.mp le
  exact plotAt_smooth.mpr (hy.comp (plotAt_smooth.mp hp))
lemma smoothAt_of_contDiff [IsSmoothModel E] [IsSmoothModel F]
    {f:E→ F} {x:E} (h:ContDiff ℝ ∞ f):SmoothAt f x :=
  (SmoothNear.of_contDiff h).smoothAt
section
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F]
  [CompleteSpace F] {f:E→ F} {x:E}
lemma ModelRegAt.regAt (h:ModelRegAt k f x):RegAt k f x:= by
  filter_upwards [h.eventually] with y hy
  refine ⟨hy.continuousAt,?_⟩
  rintro l le _ _ _ rfl hp
  exact plotAt_model.mpr ((hy.mono le).comp (plotAt_model.mp hp))
lemma holAt_of_analyticAt (h:AnalyticAt ℂ f x):HolAt f x :=
  ModelRegAt.regAt h
end
end OAT.Analytic
end
end
end

-- Geo.Point.Basic
section
section
noncomputable section
open CategoryTheory
namespace AlgebraicGeometry
universe u
variable {X Y Z:Scheme.{u}}
variable {R S A B C:Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C]
public abbrev Sp (R:Type u) [CommRing R]:Scheme.{u}:= Spec (.of R)
public def Sp.map (f:A →+* B):Sp B ⟶ Sp A :=
  Spec.map (CommRingCat.ofHom f)
public structure Scheme.pt (X:Scheme.{u}) (A:Type u) [CommRing A] where
  hom:Sp A ⟶ X
theorem _root_.AlgebraicGeometry.Scheme.pt.ext.{_su0} {X:AlgebraicGeometry.Scheme.{_su0}} {A:Type _su0} {inst:CommRing.{_su0} A} {x y:AlgebraicGeometry.Scheme.pt.{_su0} X A}:Eq.{_su0 + 1} (AlgebraicGeometry.Scheme.pt.hom.{_su0} x) (AlgebraicGeometry.Scheme.pt.hom.{_su0} y)→ Eq.{_su0 + 1} x y:= by cases x; cases y; intros; simp_all
theorem _root_.AlgebraicGeometry.Scheme.pt.ext_iff.{_su0} {X:AlgebraicGeometry.Scheme.{_su0}} {A:Type _su0} {inst:CommRing.{_su0} A} {x y:AlgebraicGeometry.Scheme.pt.{_su0} X A}:Eq.{_su0 + 1} x y ↔ Eq.{_su0 + 1} (AlgebraicGeometry.Scheme.pt.hom.{_su0} x) (AlgebraicGeometry.Scheme.pt.hom.{_su0} y):= by cases x; cases y; simp
public def Scheme.Hom.pt (f:X ⟶ Y) (x:X.pt A):Y.pt A :=
  ⟨(x.hom ≫ f)⟩
public def Scheme.pt.map (x:X.pt A) (f:A →+* B):X.pt B :=
  ⟨(Sp.map f ≫ x.hom)⟩
namespace Sp
@[simp] theorem map_id:map (RingHom.id A) = 𝟙 (Sp A) :=
  Spec.map_id _
theorem map_comp (g:B →+* C) (f:A →+* B) :
    map (g.comp f) = (map g ≫ map f) :=
  Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)
public def pre (f:Sp B ⟶ Sp A):A →+* B :=
  (Spec.preimage f).hom
@[simp] theorem pre_map (f:A →+* B):pre (map f) = f :=
  congrArg CommRingCat.Hom.hom (Spec.preimage_map (CommRingCat.ofHom f))
@[simp] theorem map_pre (f:Sp B ⟶ Sp A):map (pre f) = f :=
  Spec.map_preimage f
end Sp
namespace Scheme.pt
lemma hom_pt (f:X ⟶ Y) (x:X.pt A) :
    (f.pt x).hom = (x.hom ≫ f):= rfl
lemma hom_map (x:X.pt A) (g:A →+* B) :
    (x.map g).hom = (Sp.map g ≫ x.hom):= rfl
@[simp] lemma pt_id (x:X.pt A):Scheme.Hom.pt (𝟙 X) x = x:= by
  apply Scheme.pt.ext
  rw [hom_pt,Category.comp_id]
@[simp] lemma pt_comp (f:X ⟶ Y) (g:Y ⟶ Z) (x:X.pt A) :
    ((f ≫ g)).pt x = g.pt (f.pt x) :=
  Scheme.pt.ext (Category.assoc x.hom f g).symm
@[simp] lemma pt_map (f:X ⟶ Y) (x:X.pt A) (g:A →+* B) :
    f.pt (x.map g) = (f.pt x).map g :=
  Scheme.pt.ext (Category.assoc _ _ _)
@[simp] lemma map_id (x:X.pt A):x.map (RingHom.id A) = x:= by
  apply Scheme.pt.ext
  rw [hom_map,Sp.map_id,Category.id_comp]
@[simp] lemma map_map (x:X.pt A) (f:A →+* B) (g:B →+* C) :
    (x.map f).map g = x.map (g.comp f):= by
  apply Scheme.pt.ext
  rw [hom_map,hom_map,hom_map,Sp.map_comp,Category.assoc]
end Scheme.pt
public def Sp.pt (f:R →+* A):(Sp R).pt A :=
  ⟨Sp.map f⟩
public def Scheme.pt.toRingHom (x:(Sp R).pt A):R →+* A :=
  Sp.pre x.hom
namespace Sp
lemma hom_pt (f:R →+* A):(pt f).hom = map f:= rfl
@[simp] lemma pt_toRingHom (x:(Sp R).pt A):pt x.toRingHom = x :=
  Scheme.pt.ext (map_pre _)
@[simp] lemma toRingHom_pt (f:R →+* A):(pt f).toRingHom = f :=
  pre_map _
@[simp] lemma pt_map (f:R →+* A) (g:A →+* B) :
    (pt f).map g = pt (g.comp f) :=
  Scheme.pt.ext (map_comp g f).symm
@[simp] lemma map_pt (g:R →+* S) (x:(Sp S).pt A) :
    (map g).pt x = pt (x.toRingHom.comp g):= by
  apply Scheme.pt.ext
  rw [Scheme.pt.hom_pt,hom_pt,map_comp]
  unfold Scheme.pt.toRingHom
  rw [map_pre]
@[simp] lemma toRingHom_map (x:(Sp R).pt A) (g:A →+* B) :
    (x.map g).toRingHom = g.comp x.toRingHom:= by
  rw [← pt_toRingHom x,pt_map,toRingHom_pt,toRingHom_pt]
public def ptEquiv:(Sp R).pt A ≃ (R →+* A) where
  toFun:= Scheme.pt.toRingHom
  invFun:= pt
  left_inv:= pt_toRingHom
  right_inv:= toRingHom_pt
end Sp
end AlgebraicGeometry
theorem _root_.AlgebraicGeometry.Sp.map_comp_assoc.{_su0}:∀ {A B C:Type _su0} [inst:CommRing.{_su0} A] [inst_1:CommRing.{_su0} B] [inst_2:CommRing.{_su0} C] (g:RingHom.{_su0,_su0} B C) (f:RingHom.{_su0,_su0} A B) {Z:AlgebraicGeometry.Scheme.{_su0}} (h:Quiver.Hom.{_su0,_su0 + 1} (AlgebraicGeometry.Sp.{_su0} A) Z),Eq.{_su0 + 1} (CategoryTheory.CategoryStruct.comp.{_su0,_su0 + 1} (AlgebraicGeometry.Sp.map.{_su0} (RingHom.comp.{_su0,_su0,_su0} g f)) h) (CategoryTheory.CategoryStruct.comp.{_su0,_su0 + 1} (AlgebraicGeometry.Sp.map.{_su0} g) (CategoryTheory.CategoryStruct.comp.{_su0,_su0 + 1} (AlgebraicGeometry.Sp.map.{_su0} f) h)):= by intros; rw [← CategoryTheory.Category.assoc,@_root_.AlgebraicGeometry.Sp.map_comp]
end
end
end

-- Geo.Scheme.Stalk
section
section
noncomputable section
namespace AlgebraicGeometry.Scheme
universe u
open CategoryTheory Filter Topology
variable (X:Scheme.{u})
public def Os (x:X):Type u:= X.presheaf.stalk x
public instance (x:X):CommRing (X.Os x) :=
  inferInstanceAs <| CommRing (X.presheaf.stalk x)
public instance (x:X):IsLocalRing (X.Os x):= by
  exact inferInstanceAs <| IsLocalRing (X.presheaf.stalk x)
public def germOs (U:X.Opens) (x:X) (hx:x ∈ U):Γ(X,U) →+* X.Os x :=
  (X.presheaf.germ U x hx).hom
public abbrev Raw:Type u:= (x:X)→ X.Os x
public def RegAt (x:X) (s:X.Raw):Prop :=
  ∃ (U:X.Opens) (_:x ∈ U) (t:Γ(X,U)),∀ y hy,s y = X.germOs U y hy t
public def RegOn (U:Set X) (s:X.Raw):Prop :=
  ∀ x ∈ U,X.RegAt x s
open Classical in
public def rawOf (U:X.Opens) (t:Γ(X,U)):X.Raw :=
  fun x ↦ if h:x ∈ U then X.germOs U x h t else 0
variable {X} {Y Z:Scheme.{u}} (f:X ⟶ Y) (g:Y ⟶ Z)
public def Hom.mapOs (x:X):Y.Os (f x) →+* X.Os x :=
  (f.stalkMap x).hom
public def Hom.mapOs' (x:X) (y:Y) (h:f x = y):Y.Os y →+* X.Os x :=
  h ▸ f.mapOs x
public def Hom.rawMap:Y.Raw →+* X.Raw where
  toFun s x:= f.mapOs x (s (f x))
  map_zero':= funext fun _ ↦ map_zero _
  map_add' _ _:= funext fun _ ↦ map_add _ _ _
  map_one':= funext fun _ ↦ map_one _
  map_mul' _ _:= funext fun _ ↦ map_mul _ _ _
namespace Hom
public instance (x:X):IsLocalHom (f.mapOs x) :=
  inferInstanceAs <| IsLocalHom (f.stalkMap x).hom
public instance (x:X) (y:Y) (h:f x = y):IsLocalHom (f.mapOs' x y h):= by
  subst y
  exact inferInstanceAs <| IsLocalHom (f.mapOs x)
lemma mapOs'_rfl (x:X):f.mapOs' x _ rfl = f.mapOs x:= rfl
lemma mapOs_germOs (U:Y.Opens) (x:X) (hx:f x ∈ U) (s:Γ(Y,U)) :
    f.mapOs x (Y.germOs U _ hx s) = X.germOs (f ⁻¹ᵁ U) x hx (f.app U s) :=
  f.germ_stalkMap_apply U x hx s
lemma mapOs'_germOs (U:Y.Opens) (x:X) (y:Y) (h:f x = y) (hy:y ∈ U) (s:Γ(Y,U)) :
    f.mapOs' x y h (Y.germOs U y hy s) =
      X.germOs (f ⁻¹ᵁ U) x (show f x ∈ U by exact h.symm ▸ hy) (f.app U s):= by
  subst y; exact f.mapOs_germOs U x hy s
lemma rawMap_apply (s:Y.Raw) (x:X) :
    f.rawMap s x = f.mapOs x (s (f x)):= rfl
lemma rawMap_apply' (s:Y.Raw) (x:X) (y:Y) (h:f x = y) :
    f.rawMap s x = f.mapOs' x y h (s y):= by
  subst y; rfl
lemma id_mapOs (x:X):(𝟙 X:X ⟶ X).mapOs x = RingHom.id (X.Os x) :=
  CommRingCat.hom_ext_iff.mp (stalkMap_id X x)
lemma comp_mapOs (x:X) :
    ((f ≫ g)).mapOs x = (f.mapOs x).comp (g.mapOs (f x)) :=
  CommRingCat.hom_ext_iff.mp (f.stalkMap_comp g x)
@[simp] lemma id_rawMap (X:Scheme.{u}):(𝟙 X:X ⟶ X).rawMap = RingHom.id X.Raw:= by
  apply RingHom.ext
  intro s
  funext x
  exact DFunLike.congr_fun (id_mapOs x) _
@[simp] lemma comp_rawMap:((f ≫ g)).rawMap = f.rawMap.comp g.rawMap:= by
  apply RingHom.ext
  intro s
  funext x
  exact DFunLike.congr_fun (f.comp_mapOs g x) _
lemma id_mapOs' (x:X):(𝟙 X:X ⟶ X).mapOs' x x rfl = RingHom.id (X.Os x) :=
  id_mapOs x
lemma comp_mapOs' (x:X) (y:Y) (z:Z) (h:f x = y) (i:g y = z) :
    ((f ≫ g)).mapOs' x z ((congrArg g h).trans i) =
      (f.mapOs' x y h).comp (g.mapOs' y z i):= by
  subst y z; exact f.comp_mapOs g x
end Hom
variable (X)
lemma germOs_res {U V:X.Opens} (i:U ⟶ V) (x:X) (hx:x ∈ U) (s:Γ(X,V)) :
    X.germOs U x hx (X.presheaf.map i.op s) =
      X.germOs V x (i.le hx) s :=
  X.presheaf.germ_res_apply i x hx s
lemma exists_germOs_eq {x:X} (a:X.Os x) :
    ∃ (U:X.Opens) (hx:x ∈ U) (s:Γ(X,U)),X.germOs U x hx s = a :=
  X.presheaf.exists_germ_eq a
lemma rawOf_apply {U:X.Opens} (t:Γ(X,U)) {x:X} (hx:x ∈ U) :
    X.rawOf U t x = X.germOs U x hx t:= dif_pos hx
lemma regOn_rawOf (U:X.Opens) (t:Γ(X,U)):X.RegOn U (X.rawOf U t) :=
  fun _ hx ↦ ⟨U,hx,t,fun _ hy ↦ X.rawOf_apply t hy⟩
lemma germOs_ext {U:X.Opens} {s t:Γ(X,U)}
    (h:∀ y hy,X.germOs U y hy s = X.germOs U y hy t):s = t :=
  TopCat.Presheaf.section_ext X.sheaf U s t h
lemma exists_regAt {x:X} (a:X.Os x):∃ s:X.Raw,X.RegAt x s ∧ s x = a:= by
  obtain ⟨U,hx,t,rfl⟩:= X.exists_germOs_eq a
  exact ⟨_,X.regOn_rawOf U t x hx,X.rawOf_apply t hx⟩
variable {X} {x:X} {s t:X.Raw}
lemma RegAt.eventually (h:X.RegAt x s):∀ᶠ y in 𝓝 x,X.RegAt y s:= by
  obtain ⟨U,hx,a,ha⟩:= h
  exact mem_of_superset (U.isOpen.mem_nhds hx) fun _ hy ↦ ⟨U,hy,a,ha⟩
lemma RegAt.exists_mem (h:X.RegAt x s) {P:X→ Prop} (hP:∀ᶠ y in 𝓝 x,P y) :
    ∃ (U:X.Opens) (_:x ∈ U) (_:∀ y ∈ U,P y) (a:Γ(X,U)),
      ∀ y hy,s y = X.germOs U y hy a:= by
  obtain ⟨V,hx,a,ha⟩:= h
  obtain ⟨U,hU,op,hx⟩:= mem_nhds_iff.mp (inter_mem (V.isOpen.mem_nhds hx) hP)
  let i:(⟨U,op⟩:X.Opens) ⟶ V:= homOfLE fun _ hy ↦ (hU hy).1
  exact ⟨⟨U,op⟩,hx,fun _ hy ↦ (hU hy).2,X.presheaf.map i.op a,fun y hy ↦
    (ha y (i.le hy)).trans (X.germOs_res i y hy a).symm⟩
lemma RegAt.congr (h:X.RegAt x s) (e:∀ᶠ y in 𝓝 x,s y = t y):X.RegAt x t:= by
  obtain ⟨U,hx,hU,a,ha⟩:= h.exists_mem e
  exact ⟨U,hx,a,fun y hy ↦ (hU y hy).symm.trans (ha y hy)⟩
lemma RegAt.eventuallyEq (hs:X.RegAt x s) (ht:X.RegAt x t) (h:s x = t x) :
    ∀ᶠ y in 𝓝 x,s y = t y:= by
  obtain ⟨U,hxU,a,ha⟩:= hs
  obtain ⟨V,hxV,b,hb⟩:= ht
  rw [ha x hxU,hb x hxV] at h
  obtain ⟨W,hx,i,j,h'⟩:= X.presheaf.germ_eq x hxU hxV a b h
  filter_upwards [W.isOpen.mem_nhds hx] with y hy
  rw [ha y (i.le hy),hb y (j.le hy),← X.germOs_res i y hy,← X.germOs_res j y hy,h']
lemma RegOn.exists_section {U:X.Opens} (h:X.RegOn U s) :
    ∃ a:Γ(X,U),∀ y hy,X.germOs U y hy a = s y:= by
  choose V hx hV b hb using fun x:U ↦
    (h x x.2).exists_mem (P:= (· ∈ U)) (U.isOpen.mem_nhds x.2)
  let i (x:U):V x ⟶ U:= homOfLE fun _ hy ↦ hV x _ hy
  have cov:U ≤ ⨆ x,V x:= fun y hy ↦
    le_iSup V (⟨y,hy⟩:U) (hx ⟨y,hy⟩)
  obtain ⟨a,ha,-⟩:= X.sheaf.existsUnique_gluing' V U i cov b (by
    intro x y
    apply X.germOs_ext
    intro z hz
    refine (X.germOs_res (homOfLE inf_le_left) z hz (b x)).trans
      (Eq.trans ?_ (X.germOs_res (homOfLE inf_le_right) z hz (b y)).symm)
    exact (hb x z hz.1).symm.trans (hb y z hz.2))
  refine ⟨a,fun y hy ↦ ?_⟩
  let x:U:= ⟨y,hy⟩
  erw [← X.germOs_res (i x) y (hx x)]
  exact (congrArg _ (ha x)).trans (hb x y _).symm
public def RegOn.sectionOf {U:X.Opens} (h:X.RegOn U s):Γ(X,U) :=
  h.exists_section.choose
@[simp]
lemma RegOn.germOs_sectionOf {U:X.Opens} (h:X.RegOn U s) (y:X) (hy:y ∈ U) :
    X.germOs U y hy h.sectionOf = s y :=
  h.exists_section.choose_spec y hy
lemma RegAt.map (x:X) {s:Y.Raw} (h:Y.RegAt (f x) s):X.RegAt x (f.rawMap s):= by
  obtain ⟨U,hx,a,ha⟩:= h
  exact ⟨f ⁻¹ᵁ U,hx,f.app U a,fun y hy ↦ by
    rw [f.rawMap_apply,ha (f y) hy]
    erw [f.mapOs_germOs]⟩
lemma RegOn.map {U:Set Y} {s:Y.Raw} (h:Y.RegOn U s) :
    X.RegOn (f ⁻¹' U) (f.rawMap s) :=
  fun x hx ↦ (h (f x) hx).map f x
lemma RegOn.mono {U V:Set X} (h:X.RegOn U s) (le:V ⊆ U):X.RegOn V s :=
  fun y hy ↦ h y (le hy)
lemma RegAt.exists_regOn (h:X.RegAt x s):∃ U:X.Opens,x ∈ U ∧ X.RegOn U s:= by
  obtain ⟨U,hx,a,ha⟩:= h
  exact ⟨U,hx,fun _ hy ↦ ⟨U,hy,a,ha⟩⟩
lemma RegAt.exists₂ (hs:X.RegAt x s) (ht:X.RegAt x t) :
    ∃ (U:X.Opens) (_:x ∈ U) (a b:Γ(X,U)),
      (∀ y hy,s y = X.germOs U y hy a) ∧ ∀ y hy,t y = X.germOs U y hy b:= by
  obtain ⟨U,hx,h,a,ha⟩:= hs.exists_mem ht.eventually
  have h:X.RegOn U t:= h
  exact ⟨U,hx,a,h.sectionOf,ha,fun y hy ↦ (h.germOs_sectionOf y hy).symm⟩
variable {U:Set X}
lemma RegAt.neg (hs:X.RegAt x s):X.RegAt x (-s):= by
  obtain ⟨U,hx,a,ha⟩:= hs
  exact ⟨U,hx,-a,fun y hy ↦ by rw [Pi.neg_apply,ha y hy,map_neg]⟩
lemma RegOn.neg (hs:X.RegOn U s):X.RegOn U (-s):= fun y hy ↦ (hs y hy).neg
lemma RegAt.add (hs:X.RegAt x s) (ht:X.RegAt x t):X.RegAt x (s + t):= by
  obtain ⟨V,hx,a,b,ha,hb⟩:= hs.exists₂ ht
  exact ⟨V,hx,a + b,fun y hy ↦ by rw [Pi.add_apply,ha y hy,hb y hy,map_add]⟩
lemma RegOn.add (hs:X.RegOn U s) (ht:X.RegOn U t):X.RegOn U (s + t) :=
  fun y hy ↦ (hs y hy).add (ht y hy)
lemma RegAt.sub (hs:X.RegAt x s) (ht:X.RegAt x t):X.RegAt x (s - t):= by
  obtain ⟨V,hx,a,b,ha,hb⟩:= hs.exists₂ ht
  exact ⟨V,hx,a - b,fun y hy ↦ by rw [Pi.sub_apply,ha y hy,hb y hy,map_sub]⟩
lemma RegOn.sub (hs:X.RegOn U s) (ht:X.RegOn U t):X.RegOn U (s - t) :=
  fun y hy ↦ (hs y hy).sub (ht y hy)
lemma RegAt.mul (hs:X.RegAt x s) (ht:X.RegAt x t):X.RegAt x (s * t):= by
  obtain ⟨V,hx,a,b,ha,hb⟩:= hs.exists₂ ht
  exact ⟨V,hx,a * b,fun y hy ↦ by rw [Pi.mul_apply,ha y hy,hb y hy,map_mul]⟩
lemma RegOn.mul (hs:X.RegOn U s) (ht:X.RegOn U t):X.RegOn U (s * t) :=
  fun y hy ↦ (hs y hy).mul (ht y hy)
variable (X)
@[simp] lemma regAt_zero (x:X):X.RegAt x 0 :=
  ⟨⊤,trivial,0,fun _ _ ↦ (map_zero _).symm⟩
@[simp] lemma regAt_one (x:X):X.RegAt x 1 :=
  ⟨⊤,trivial,1,fun _ _ ↦ (map_one _).symm⟩
@[simp] lemma regOn_zero (U:Set X):X.RegOn U 0:= fun y _ ↦ X.regAt_zero y
@[simp] lemma regOn_one (U:Set X):X.RegOn U 1:= fun y _ ↦ X.regAt_one y
public def regAtSubring (x:X):Subring X.Raw where
  carrier:= {s | X.RegAt x s}
  zero_mem':= X.regAt_zero x
  one_mem':= X.regAt_one x
  add_mem':= RegAt.add
  mul_mem':= RegAt.mul
  neg_mem':= RegAt.neg
public def regOnSubring (U:Set X):Subring X.Raw where
  carrier:= {s | X.RegOn U s}
  zero_mem':= X.regOn_zero U
  one_mem':= X.regOn_one U
  add_mem':= RegOn.add
  mul_mem':= RegOn.mul
  neg_mem':= RegOn.neg
variable {X}
lemma mem_regAtSubring:s ∈ X.regAtSubring x ↔ X.RegAt x s:= .rfl
lemma mem_regOnSubring:s ∈ X.regOnSubring U ↔ X.RegOn U s:= .rfl
lemma RegAt.exists_inv (h:X.RegAt x s) (u:IsUnit (s x)) :
    ∃ t,X.RegAt x t ∧ ∀ᶠ y in 𝓝 x,s y * t y = 1:= by
  obtain ⟨a,ha⟩:= isUnit_iff_exists_inv.mp u
  obtain ⟨t,ht,rfl⟩:= X.exists_regAt a
  exact ⟨t,ht,(h.mul ht).eventuallyEq (X.regAt_one x) ha⟩
lemma RegAt.eventually_isUnit (h:X.RegAt x s) (u:IsUnit (s x)) :
    ∀ᶠ y in 𝓝 x,IsUnit (s y):= by
  obtain ⟨t,_,ht⟩:= h.exists_inv u
  exact ht.mono fun _ e ↦ isUnit_iff_exists_inv.mpr ⟨_,e⟩
lemma RegAt.of_mul (h:X.RegAt x (s * t)) (hs:X.RegAt x s) (u:IsUnit (s x)) :
    X.RegAt x t:= by
  obtain ⟨a,ha,e⟩:= hs.exists_inv u
  refine (ha.mul h).congr (e.mono fun y hy ↦ ?_)
  change a y * (s y * t y) = _
  rw [← mul_assoc,mul_comm _ (s y),hy,one_mul]
lemma RegAt.units_inv {s:X.Rawˣ} (h:X.RegAt x ↑s):X.RegAt x ↑(s⁻¹) :=
  RegAt.of_mul (by rw [Units.mul_inv]; apply regAt_one) h
    (s.isUnit.map (Pi.evalRingHom X.Os x))
lemma RegOn.units_inv {s:X.Rawˣ} (h:X.RegOn U ↑s):X.RegOn U ↑(s⁻¹) :=
  fun y hy ↦ (h y hy).units_inv
end AlgebraicGeometry.Scheme
end
end
end

-- Curves.Localization.Uniformization
section
open Filter Metric Set
open scoped Topology ComplexConjugate
noncomputable section
namespace OAT.Curves.Kernel.Disc
public def D:Set ℂ:= ball 0 1
theorem open_D:IsOpen D:= isOpen_ball
theorem zero_D:(0:ℂ) ∈ D:= mem_ball_self one_pos
theorem mem_D {z:ℂ}:z ∈ D ↔ ‖z‖ < 1:= mem_ball_zero_iff
public structure Branch (f:ℂ→ ℂ) (V B:Set ℂ) (s:ℂ→ ℂ):Prop where
  diff:DifferentiableOn ℂ s B
  maps:MapsTo s B V
  rightInv:∀ ⦃y:ℂ⦄,y ∈ B→ f (s y) = y
public structure Cover (U:Set ℂ) (x:ℂ) (V:Set ℂ) (f:ℂ→ ℂ):Prop where
  open_target:IsOpen U
  open_source:IsOpen V
  sub:V ⊆ D
  zero:0 ∈ V
  base:f 0 = x
  diff:DifferentiableOn ℂ f V
  maps:MapsTo f V U
  branch {c:ℂ} {r:ℝ}:ball c r ⊆ U →
    ∀ ⦃z:ℂ⦄,z ∈ V→ f z ∈ ball c r →
    ∃ s:ℂ→ ℂ,Branch f V (ball c r) s ∧ s (f z) = z
variable {U V:Set ℂ} {x z a:ℂ} {f:ℂ→ ℂ}
private def T (a z:ℂ):ℂ:= (a - z) / (1 - conj a * z)
private theorem T_zero (a:ℂ):T a 0 = a:= by simp [T]
private theorem T_self (a:ℂ):T a a = 0:= by simp [T]
private theorem gap_pos (hz:z ∈ D):0 < 1 - ‖z‖^2 :=
  sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_D.mp hz) (by decide))
private theorem T_den_lt (ha:a ∈ D) (hz:z ∈ D):‖a - z‖ < ‖1 - conj a * z‖:= by
  have h:‖1 - conj a * z‖^2 - ‖a - z‖^2 = (1 - ‖a‖^2) * (1 - ‖z‖^2):= by
    simp only [Complex.sq_norm,Complex.normSq_sub,map_one,map_mul,
      Complex.normSq_conj,starRingEnd_self_apply,one_mul]
    ring
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (sub_pos.mp (h.symm ▸ mul_pos
    (gap_pos ha) (gap_pos hz)))
private theorem T_den (ha:a ∈ D) (hz:z ∈ D):1 - conj a * z ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (T_den_lt ha hz))
private theorem T_maps (ha:a ∈ D):MapsTo (T a) D D:= by
  intro z hz
  rw [mem_D,T,norm_div,div_lt_one (norm_pos_iff.mpr (T_den ha hz))]
  exact T_den_lt ha hz
private theorem T_twice (ha:a ∈ D) (hz:z ∈ D):T a (T a z) = z:= by
  rw [T,div_eq_iff (T_den ha (T_maps ha hz))]
  have h:a - z = T a z * (1 - conj a * z):= (div_eq_iff (T_den ha hz)).mp rfl
  linear_combination h
private theorem T_deriv (ha:a ∈ D) (hz:z ∈ D) :
    HasDerivAt (T a) ((-(1 - ‖a‖ ^ 2):ℝ) / (1 - conj a * z)^2) z:= by
  convert! ((hasDerivAt_id' z).const_sub a).div
    (((hasDerivAt_id' z).const_mul (conj a)).const_sub 1) (T_den ha hz) using 1
  rw [Complex.sq_norm,Complex.ofReal_neg,Complex.ofReal_sub,Complex.ofReal_one,← Complex.mul_conj]
  ring
private theorem T_diff (ha:a ∈ D):DifferentiableOn ℂ (T a) D :=
  fun _ hz => (T_deriv ha hz).differentiableAt.differentiableWithinAt
private theorem T_deriv_zero (ha:a ∈ D) :
    ‖deriv (T a) 0‖ = 1 - ‖a‖^2:= by
  rw [(T_deriv ha zero_D).deriv,mul_zero,sub_zero,one_pow,div_one,
    Complex.norm_real,norm_neg,Real.norm_of_nonneg (gap_pos ha).le]
private theorem T_deriv_self (ha:a ∈ D) :
    ‖deriv (T a) a‖ = (1 - ‖a‖^2)⁻¹:= by
  have e:1 - conj a * a = (↑(1 - ‖a‖^2:ℝ):ℂ):= by
    rw [mul_comm,Complex.mul_conj,Complex.sq_norm,Complex.ofReal_sub,Complex.ofReal_one]
  rw [(T_deriv ha ha).deriv,norm_div,norm_pow,e,Complex.norm_real,
    norm_neg,Complex.norm_real,Real.norm_of_nonneg (gap_pos ha).le]
  field_simp [(gap_pos ha).ne']
theorem schwarz_pick {s:ℂ→ ℂ} {r:ℝ}
    (hr:0 < r) (sd:DifferentiableOn ℂ s (ball z r)) (sm:MapsTo s (ball z r) D) :
    ‖deriv s z‖ * r ≤ 1 - ‖s z‖^2:= by
  have hz:= mem_ball_self (x:= z) hr
  have ha:= sm hz
  have cd:= (T_diff ha).comp sd sm
  have cm:MapsTo (T (s z) ∘ s) (ball z r) (closedBall ((T (s z) ∘ s) z) 1):= by
    rw [Function.comp_apply,T_self]
    exact ((T_maps ha).comp sm).mono_right ball_subset_closedBall
  have h:= Complex.norm_deriv_le_div_of_mapsTo_ball cd cm hr
  rw [deriv_comp z (T_deriv ha ha).differentiableAt (sd.differentiableAt (ball_mem_nhds _ hr)),
    norm_mul,T_deriv_self ha,le_div_iff₀ hr,mul_assoc,inv_mul_le_iff₀ (gap_pos ha),mul_one] at h
  exact h
theorem Cover.diffAt (h:Cover U x V f) (hz:z ∈ V) :
    DifferentiableAt ℂ f z :=
  h.diff.differentiableAt (h.open_source.mem_nhds hz)
theorem Cover.deriv_branch (h:Cover U x V f) {B:Set ℂ} (hB:IsOpen B)
    {s:ℂ→ ℂ} (hs:Branch f V B s) {y:ℂ} (hy:y ∈ B) :
    deriv f (s y) * deriv s y = 1:= by
  have e:f ∘ s =ᶠ[𝓝 y] id:= eventually_of_mem (hB.mem_nhds hy) fun _ h' => hs.rightInv h'
  rw [← deriv_comp y (h.diffAt (hs.maps hy)) (hs.diff.differentiableAt (hB.mem_nhds hy)),
    e.deriv_eq,deriv_id]
theorem Cover.lower_deriv_gap (h:Cover U x V f) (hz:z ∈ V) {r:ℝ}
    (hr:0 < r) (sub:ball (f z) r ⊆ U) :
    r ≤ ‖deriv f z‖ * (1 - ‖z‖^2):= by
  have hy:= mem_ball_self (x:= f z) hr
  obtain ⟨s,hs,e⟩:= h.branch sub hz hy
  have d:= h.deriv_branch isOpen_ball hs hy
  have b:= schwarz_pick hr hs.diff (hs.maps.mono_right h.sub)
  rw [e] at b d
  calc
    r = ‖deriv f z‖ * (‖deriv s (f z)‖ * r):= by
        rw [← mul_assoc,← norm_mul,d,norm_one,one_mul]
    _ ≤ _:= by gcongr
theorem Cover.lower_deriv (h:Cover U x V f) (hz:z ∈ V) {r:ℝ}
    (hr:0 < r) (sub:ball (f z) r ⊆ U) :
    r ≤ ‖deriv f z‖ :=
  (h.lower_deriv_gap hz hr sub).trans (mul_le_of_le_one_right (norm_nonneg _)
    (sub_le_self _ (sq_nonneg _)))
theorem Cover.deriv_ne_zero (h:Cover U x V f) (hz:z ∈ V):deriv f z ≠ 0:= by
  obtain ⟨_,hr,sub⟩:= Metric.isOpen_iff.mp h.open_target (f z) (h.maps hz)
  exact norm_pos_iff.mp (hr.trans_le (h.lower_deriv hz hr sub))
variable {b:ℂ}
private theorem sq_mem_D:z^2 ∈ D ↔ z ∈ D:= by
  rw [mem_D,mem_D,norm_pow,pow_lt_one_iff_of_nonneg (norm_nonneg _) (by decide)]
private def ψ (b:ℂ):ℂ→ ℂ:= T (b^2) ∘ (T b ^ 2)
private theorem ψ_zero (b:ℂ):ψ b 0 = 0:= by
  simp [ψ,T_zero,T_self]
private theorem ψ_diff (hb:b ∈ D):DifferentiableOn ℂ (ψ b) D :=
  (T_diff (sq_mem_D.mpr hb)).comp ((T_diff hb).pow _) fun _ hz =>
    sq_mem_D.mpr (T_maps hb hz)
private theorem ψ_deriv (hb:b ∈ D) :
    ‖deriv (ψ b) 0‖ = 2 * ‖b‖ / (1 + ‖b‖^2):= by
  have ha:= sq_mem_D.mpr hb
  have d:= ((T_diff hb).differentiableAt (open_D.mem_nhds zero_D)).hasDerivAt.pow 2
  have e:(T b ^ 2) 0 = b^2:= by simp [T_zero]
  rw [ψ,deriv_comp _ ((T_diff ha).differentiableAt (open_D.mem_nhds (e.symm ▸ ha))) d.differentiableAt,
    d.deriv,e,T_zero,norm_mul,T_deriv_self ha,norm_pow,norm_mul,T_deriv_zero hb]
  norm_num
  rw [show 1 - (‖b‖^2)^2 = (1 - ‖b‖^2) * (1 + ‖b‖^2) by ring]
  field_simp [(gap_pos hb).ne']
private theorem ψ_lift (hb:b ∈ D) {c:ℂ} {r:ℝ} {s:ℂ→ ℂ}
    (sd:DifferentiableOn ℂ s (ball c r))
    (sm:MapsTo s (ball c r) D) (sn:∀ y ∈ ball c r,s y ≠ b^2)
    {y:ℂ} (hy:y ∈ ball c r) (hz:z ∈ D) (sy:s y = ψ b z) :
    ∃ t:ℂ→ ℂ,DifferentiableOn ℂ t (ball c r) ∧ MapsTo t (ball c r) D ∧
      (∀ w ∈ ball c r,ψ b (t w) = s w) ∧ t y = z:= by
  have ha:= sq_mem_D.mpr hb
  have ne:∀ w ∈ ball c r,T (b^2) (s w) ≠ 0 :=
    fun w hw => div_ne_zero (sub_ne_zero.mpr (sn w hw).symm) (T_den ha (sm hw))
  have base:T b z ^ 2 = T (b^2) (s y):= by
    rw [sy]
    exact (T_twice ha (sq_mem_D.mpr (T_maps hb hz))).symm
  obtain ⟨q,qd,qe,qy⟩:= exists_based_sqrt ((T_diff ha).comp sd sm) ne hy base
  have qm:MapsTo q (ball c r) D:= by
    intro w hw
    rw [← sq_mem_D,qe w hw]
    exact T_maps ha (sm hw)
  refine ⟨T b ∘ q,(T_diff hb).comp qd qm,(T_maps hb).comp qm,fun w hw => ?_,?_⟩
  · change T _ ((T b (T b (q w)))^2) = s w
    rw [T_twice hb (qm hw),qe w hw]
    exact T_twice ha (sm hw)
  · rw [Function.comp_apply,qy,T_twice hb hz]
private theorem ψ_cover (h:Cover U x V f) (hb:b ∈ D) (hn:b^2 ∉ V) :
    Cover U x (D ∩ ψ b ⁻¹' V) (f ∘ ψ b) where
  open_target:= h.open_target
  open_source:= (ψ_diff hb).continuousOn.isOpen_inter_preimage open_D h.open_source
  sub:= inter_subset_left
  zero:= ⟨zero_D,by rw [mem_preimage,ψ_zero]; exact h.zero⟩
  base:= by rw [Function.comp_apply,ψ_zero,h.base]
  diff:= h.diff.comp ((ψ_diff hb).mono inter_subset_left) (fun _ hz => hz.2)
  maps _ hz:= h.maps hz.2
  branch sub z hz hy:= by
    obtain ⟨s,hs,e⟩:= h.branch sub hz.2 hy
    obtain ⟨t,td,tm,te,ty⟩:= ψ_lift hb hs.diff (hs.maps.mono_right h.sub)
      (fun _ hw => ne_of_mem_of_not_mem (hs.maps hw) hn) hy hz.1 e
    refine ⟨t,⟨td,fun w hw => ⟨tm hw,?_⟩,fun w hw => ?_⟩,ty⟩
    · rw [mem_preimage,te w hw]; exact hs.maps hw
    · rw [Function.comp_apply,te w hw]; exact hs.rightInv hw
private theorem initial_cover (ho:IsOpen U) (hx:x ∈ U) {R:ℝ} (hR:0 < R)
    (hbound:U ⊆ ball x R) :
    ∃ V f,Cover U x V f:= by
  let F (z:ℂ):= z * R + x
  have Fd:Differentiable ℂ F:= by unfold F; fun_prop
  let G (w:ℂ):= (w - x) / R
  have Gd:Differentiable ℂ G:= by unfold G; fun_prop
  have hr:(R:ℂ) ≠ 0:= by exact_mod_cast hR.ne'
  have F0:F 0 = x:= by simp [F]
  have FG (w:ℂ):F (G w) = w:= by simp [F,G,hr]
  have GF (z:ℂ):G (F z) = z:= by simp [F,G,hr]
  have Gm:MapsTo G U D:= by
    intro w hw
    unfold G
    rw [mem_D,norm_div,Complex.norm_real,Real.norm_of_nonneg hR.le,div_lt_one hR,
      ← dist_eq_norm]
    exact hbound hw
  refine ⟨F ⁻¹' U,F,⟨ho,ho.preimage Fd.continuous,?_,?_,F0,Fd.differentiableOn,
    mapsTo_preimage ..,?_⟩⟩
  · exact fun z hz => GF z ▸ Gm (show F z ∈ U from hz)
  · rwa [mem_preimage,F0]
  · intro c r sub z _ _
    refine ⟨G,⟨Gd.differentiableOn,fun w hw => ?_,fun _ _ => FG _⟩,GF z⟩
    rw [mem_preimage,FG]; exact sub hw
private theorem approximate_cover (ho:IsOpen U) (hx:x ∈ U)
    {R:ℝ} (hR:0 < R) (hbound:U ⊆ ball x R)
    {s:ℝ} (hs:0 < s) (hs':s < 1) :
    ∃ V f,Cover U x V f ∧ ball 0 s ⊆ V:= by
  let S:= {d:ℝ | ∃ V f,Cover U x V f ∧ ‖deriv f 0‖ = d}
  have hne:S.Nonempty:= by
    obtain ⟨_,_,h⟩:= initial_cover ho hx hR hbound
    exact ⟨_,_,_,h,rfl⟩
  obtain ⟨r,hr,sub⟩:= Metric.isOpen_iff.mp ho x hx
  have hlr:∀ d ∈ S,r ≤ d:= by
    rintro _ ⟨_,_,h,rfl⟩
    exact h.lower_deriv h.zero hr (by rwa [h.base])
  have hpos:0 < sInf S:= hr.trans_le (le_csInf hne hlr)
  have hbb:BddBelow S:= ⟨r,fun {d} => hlr d⟩
  let q:= 2 * √s / (1 + √s ^ 2)
  have hs1:√s < 1:= by simpa using Real.sqrt_lt_sqrt hs.le hs'
  have qp:0 < q:= by unfold q; positivity
  have ql:q < 1:= (div_lt_one (by positivity)).mpr
    (by linarith [sq_pos_of_pos (sub_pos.mpr hs1)])
  obtain ⟨_,⟨V,F,h,rfl⟩,hsmall⟩:= exists_lt_of_csInf_lt hne
    ((lt_div_iff₀ qp).mpr (mul_lt_of_lt_one_right hpos ql))
  refine ⟨V,F,h,fun w hw => ?_⟩
  by_contra hn
  have hn0:w ≠ 0:= ne_of_mem_of_not_mem h.zero hn |>.symm
  obtain ⟨b,rfl⟩:∃ b:ℂ,b^2 = w :=
    ⟨Complex.exp (Complex.log w / 2),
      by rw [sq,← Complex.exp_add,add_halves,Complex.exp_log hn0]⟩
  rw [mem_ball_zero_iff,norm_pow] at hw
  have hbs:‖b‖ ≤ √s:= Real.le_sqrt_of_sq_le hw.le
  have hb:= mem_D.mpr (hbs.trans_lt hs1)
  apply not_lt_of_ge (csInf_le hbb ⟨_,_,ψ_cover h hb hn,rfl⟩)
  rw [deriv_comp _ (h.diffAt (by rw [ψ_zero]; exact h.zero))
    ((ψ_diff hb).differentiableAt (open_D.mem_nhds zero_D)),
    norm_mul,ψ_zero,ψ_deriv hb]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    ((lt_div_iff₀ qp).mp hsmall)
  unfold q
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have:‖b‖ * √s ≤ 1 :=
    (mul_le_of_le_one_right (norm_nonneg _) hs1.le).trans (mem_D.mp hb).le
  linarith [mul_nonneg (sub_nonneg.mpr hbs) (sub_nonneg.mpr this)]
private structure Approx (U:Set ℂ) (x:ℂ) (p:Ultrafilter ℕ) (W S:ℕ→ Set ℂ)
    (F:ℕ→ ℂ→ ℂ):Prop where
  cov (n:ℕ):Cover (W n) x (S n) (F n)
  sub (n:ℕ):W n ⊆ U
  source {r:ℝ}:r < 1→ ∀ᶠ n in (p:Filter ℕ),ball 0 r ⊆ S n
  target {c:ℂ} {r:ℝ}:ball c r ⊆ U→ ∀ᶠ n in (p:Filter ℕ),ball c r ⊆ W n
private theorem exists_approx (ho:IsOpen U) (hx:x ∈ U) :
    ∃ p W S F,Approx U x p W S F:= by
  obtain ⟨s,-,hs,ht⟩:= exists_seq_strictMono_tendsto' (by exact one_pos:(0:ℝ) < 1)
  let W (n:ℕ):= U ∩ ball x (n + 1)
  have step (n:ℕ):∃ V f,Cover (W n) x V f ∧ ball 0 (s n) ⊆ V :=
    approximate_cover (ho.inter isOpen_ball) ⟨hx,mem_ball_self (by positivity)⟩
      (by positivity) inter_subset_right (hs n).1 (hs n).2
  choose S F h using step
  refine ⟨Ultrafilter.of atTop,W,S,F,⟨fun n => (h n).1,fun _ => inter_subset_left,
    ?_,?_⟩⟩
  · intro r hr
    refine Eventually.filter_mono (Ultrafilter.of_le _) ?_
    filter_upwards [ht.eventually (le_mem_nhds hr)] with n hn
    exact (ball_subset_ball hn).trans (h n).2
  · intro c r sub
    refine Eventually.filter_mono (Ultrafilter.of_le _) ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (r + dist c x)] with n hn
    exact subset_inter sub (ball_subset_ball' (by linarith))
variable {p:Ultrafilter ℕ} {W S:ℕ→ Set ℂ} {F:ℕ→ ℂ→ ℂ}
private theorem Approx.bounds (h:Approx U x p W S F) (ha:a ∉ U) (hb:b ∉ U)
    (hab:a ≠ b) (hz:z ∈ D) :
    ∃ V ⊆ D,IsOpen V ∧ z ∈ V ∧ ∃ δ > 0,∃ C:ℝ,∀ᶠ n in (p:Filter ℕ),
      DifferentiableOn ℂ (F n) V ∧ ∀ y ∈ V,δ ≤ ‖F n y - a‖ ∧ ‖F n y‖ ≤ C:= by
  obtain ⟨s,hs,hs'⟩:= exists_between (mem_D.mp hz)
  obtain ⟨r,hsr,hr⟩:= exists_between hs'
  obtain ⟨δ,hδ,C,hc⟩:= schottky_uniform hab ((norm_nonneg _).trans hs.le) hsr 0 x
  refine ⟨ball 0 s,ball_subset_ball hs'.le,isOpen_ball,mem_ball_zero_iff.mpr hs,δ,hδ,C,?_⟩
  filter_upwards [h.source hr] with n hn
  have fd:= (h.cov n).diff.mono hn
  have fm:= (h.cov n).maps.mono hn (h.sub n)
  exact ⟨fd.mono (ball_subset_ball hsr.le),fun y hy => hc fd (h.cov n).base
    (fun _ hw => ne_of_mem_of_not_mem (fm hw) ha)
    (fun _ hw => ne_of_mem_of_not_mem (fm hw) hb) y (ball_subset_closedBall hy)⟩
private theorem Approx.limit_branch (h:Approx U x p W S F)
    (lim:∀ w ∈ D,∀ a:ℕ→ ℂ,Tendsto a p (𝓝 w) →
      Tendsto (fun n => F n (a n)) p (𝓝 (f w)))
    {c:ℂ} {r:ℝ} (sub:ball c r ⊆ U) (hz:z ∈ D) (hy:f z ∈ ball c r) :
    ∃ s:ℂ→ ℂ,Branch f D (ball c r) s ∧ s (f z) = z:= by
  have lz:= lim z hz _ tendsto_const_nhds
  have aux:∀ᶠ n in (p:Filter ℕ),
      ∃ s,Branch (F n) (S n) (ball c r) s ∧ s (F n z) = z:= by
    obtain ⟨_,hz',hr⟩:= exists_between (mem_D.mp hz)
    filter_upwards [h.source hr,h.target sub,lz.eventually (isOpen_ball.mem_nhds hy)]
      with n hs hw hzn
    exact (h.cov n).branch hw (hs (mem_ball_zero_iff.mpr hz')) hzn
  obtain ⟨t,ht⟩:∃ t:ℕ→ ℂ→ ℂ,∀ᶠ n in (p:Filter ℕ),
      Branch (F n) (S n) (ball c r) (t n) ∧ t n (F n z) = z:= by
    obtain ⟨v,hv,haux⟩:= eventually_iff_exists_mem.mp aux
    choose! t ht using haux
    exact ⟨t,eventually_of_mem hv ht⟩
  have hbounded:∀ᶠ n in (p:Filter ℕ),
      DifferentiableOn ℂ (t n) (ball c r) ∧ ∀ w ∈ ball c r,‖t n w‖ ≤ 1 :=
    ht.mono fun n hn => ⟨hn.1.diff,fun _ hw => (mem_D.mp ((h.cov n).sub (hn.1.maps hw))).le⟩
  obtain ⟨s,sd,sl⟩:= normal_limit p (fun _ hw =>
    ⟨_,subset_rfl,isOpen_ball,hw,_,hbounded⟩)
  have sy:s (f z) = z :=
    tendsto_nhds_unique_of_eventuallyEq (sl _ hy _ lz) tendsto_const_nhds (ht.mono fun _ hn => hn.2)
  have sb (w) (hw:w ∈ ball c r):‖s w‖ ≤ 1 :=
    le_of_tendsto (sl w hw _ tendsto_const_nhds).norm
      (hbounded.mono fun _ hn => hn.2 w hw)
  have sm:MapsTo s (ball c r) D:= by
    intro w hw
    rw [mem_D]
    by_contra! bad
    have ee:s (f z) = s w:= Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball c r).isPreconnected isOpen_ball sd hw
      (fun {v} hv => (sb v hv).trans bad) hy
    rw [← ee,sy] at bad
    exact bad.not_gt (mem_D.mp hz)
  refine ⟨s,⟨sd,sm,fun w hw => ?_⟩,sy⟩
  exact tendsto_nhds_unique_of_eventuallyEq
    (lim _ (sm hw) _ (sl w hw _ tendsto_const_nhds)) tendsto_const_nhds
    (ht.mono fun _ hn => hn.1.rightInv hw)
theorem exists_cover (ho:IsOpen U) (hx:x ∈ U)
    (ha:a ∉ U) (hb:b ∉ U) (hab:a ≠ b) :
    ∃ f:ℂ→ ℂ,Cover U x D f:= by
  obtain ⟨p,W,S,F,h⟩:= exists_approx ho hx
  obtain ⟨f,fd,lim⟩:= normal_limit (U:= D) (F:= F) p (by
    intro z hz
    obtain ⟨_,sub,hv,hz',_,-,_,hbd⟩:= h.bounds ha hb hab hz
    exact ⟨_,sub,hv,hz',_,hbd.mono fun _ hn =>
      ⟨hn.1,fun y hy => (hn.2 y hy).2⟩⟩)
  have base:= tendsto_nhds_unique_of_eventuallyEq (lim 0 zero_D _ tendsto_const_nhds)
    tendsto_const_nhds (Eventually.of_forall fun n => (h.cov n).base)
  refine ⟨f,⟨ho,open_D,subset_rfl,zero_D,base,fd,?_,fun sub _ => h.limit_branch lim sub⟩⟩
  intro z hz
  by_contra bad
  obtain ⟨d,hd,hne⟩:∃ d ∉ U,f z ≠ d:= by
    by_cases e:f z = a
    · exact ⟨b,hb,e.symm ▸ hab⟩
    · exact ⟨a,ha,e⟩
  obtain ⟨_,-,-,hz',δ,hδ,_,hbd⟩:= h.bounds bad hd hne hz
  have contra:δ ≤ ‖f z - f z‖ :=
    ge_of_tendsto ((lim z hz _ tendsto_const_nhds).sub_const _).norm
      (hbd.mono fun _ hn => (hn.2 z hz').1)
  simpa using hδ.trans_le contra
variable {c y:ℂ} {r:ℝ} {s t:ℂ→ ℂ}
theorem Cover.lift_unique (h:Cover U x V f)
    (sd:DifferentiableOn ℂ s (ball c r)) (td:DifferentiableOn ℂ t (ball c r))
    (e:EqOn (f ∘ s) (f ∘ t) (ball c r))
    (hy:y ∈ ball c r) (sy:s y ∈ V) (eq:s y = t y) :
    EqOn s t (ball c r):= by
  refine (sd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (td.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected hy ?_
  have li:= (h.diff.analyticOnNhd h.open_source _ sy).hasStrictDerivAt.eventually_left_inverse
    (h.deriv_ne_zero sy)
  have nh:= isOpen_ball.mem_nhds hy
  have ts:Tendsto t (𝓝 y) (𝓝 (s y)):= eq.symm ▸ td.continuousOn.continuousAt nh
  filter_upwards [nh,(sd.continuousOn.continuousAt nh).eventually li,ts.eventually li]
    with w hw hws hwt
  exact hws.symm.trans ((congrArg _ (e hw)).trans hwt)
private theorem Cover.branch_unique (h:Cover U x V f)
    (hs:Branch f V (ball c r) s) (ht:Branch f V (ball c r) t)
    (hy:y ∈ ball c r) (eq:s y = t y) :
    EqOn s t (ball c r) :=
  h.lift_unique hs.diff ht.diff
    (fun _ hw => (hs.rightInv hw).trans (ht.rightInv hw).symm) hy (hs.maps hy) eq
public structure Fiber (f:ℂ→ ℂ) (y:ℂ) where
  z:ℂ
  mem:z ∈ D
  overS:f z = y
theorem _root_.OAT.Curves.Kernel.Disc.Fiber.ext {f:ℂ→ ℂ} {y:ℂ} {x y_1:OAT.Curves.Kernel.Disc.Fiber f y}:Eq.{1} x.z y_1.z→ Eq.{1} x y_1:= by cases x; cases y_1; intros; simp_all
theorem _root_.OAT.Curves.Kernel.Disc.Fiber.ext_iff {f:ℂ→ ℂ} {y:ℂ} {x y_1:OAT.Curves.Kernel.Disc.Fiber f y}:Eq.{1} x y_1 ↔ Eq.{1} x.z y_1.z:= by cases x; cases y_1; simp
theorem Cover.branch_at (h:Cover U x D f)
    (sub:ball c r ⊆ U) (hy:y ∈ ball c r) (i:Fiber f y) :
    ∃ s,Branch f D (ball c r) s ∧ s y = i.z:= by
  simpa only [i.overS] using h.branch sub i.mem (by rwa [i.overS])
theorem Cover.branches (h:Cover U x D f)
    (hr:0 < r) (sub:ball c r ⊆ U) :
    ∃ s:Fiber f c→ ℂ→ ℂ,
      (∀ i,Branch f D (ball c r) (s i)) ∧ (∀ i,s i c = i.z) ∧
      ∀ y ∈ ball c r,∃ e:Fiber f c ≃ Fiber f y,∀ i,(e i).z = s i y:= by
  have hc:= mem_ball_self (x:= c) hr
  choose s hs base using h.branch_at sub hc
  refine ⟨s,hs,base,fun w hw => ?_⟩
  let g (i:Fiber f c):Fiber f w:= ⟨s i w,(hs i).maps hw,(hs i).rightInv hw⟩
  have bij:Function.Bijective g:= by
    constructor
    · intro i j eqij
      apply Fiber.ext
      rw [← base,← base]
      exact h.branch_unique (hs i) (hs j) hw (congrArg Fiber.z eqij) hc
    · intro j
      obtain ⟨t,ht,tj⟩:= h.branch_at sub hw j
      let i:Fiber f c:= ⟨t c,ht.maps hc,ht.rightInv hc⟩
      exact ⟨i,Fiber.ext ((h.branch_unique (hs i) ht hc (base i) hw).trans tj)⟩
  exact ⟨.ofBijective g bij,fun _ => rfl⟩
open MeasureTheory
private theorem pack {ι:Type*} (p:ι→ ℂ) (ρ:ι→ ℝ) (hρ:∀ i,0 ≤ ρ i)
    (sub:∀ i,ball (p i) (ρ i) ⊆ D)
    (disj:∀ i j,i ≠ j→ Disjoint (ball (p i) (ρ i)) (ball (p j) (ρ j)))
    (S:Finset ι) :
    ∑ i ∈ S,ρ i ^ 2 ≤ 1:= by
  have hp:0 < volume.real D :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  rw [← mul_le_mul_iff_left₀ hp,one_mul,Finset.sum_mul]
  calc
    _ = ∑ i ∈ S,volume.real (ball (p i) (ρ i)):= by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [measureReal_def]
        rw [Measure.addHaar_ball _ _ (hρ i),Complex.finrank_real_complex,
          ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)]
        rfl
    _ = volume.real (⋃ i ∈ S,ball (p i) (ρ i)) :=
        (measureReal_biUnion_finset (fun i _ j _ => disj i j)
          (fun _ _ => measurableSet_ball) (fun _ _ => measure_ball_lt_top.ne)).symm
    _ ≤ _:= measureReal_mono (iUnion₂_subset fun i _ => sub i) measure_ball_lt_top.ne
theorem Cover.packing (h:Cover U x D f)
    (hr:0 < r) (sub:ball c r ⊆ U) (S:Finset (Fiber f c)) :
    ∑ i ∈ S,(r / ‖deriv f i.z‖ / 40)^2 ≤ 1:= by
  obtain ⟨g,hg,base,-⟩:= h.branches hr sub
  have hc:= mem_ball_self (x:= c) hr
  have aux (i:Fiber f c):∃ a,ball a (r / ‖deriv f i.z‖ / 40) ⊆ g i '' ball c r:= by
    have de:= h.deriv_branch isOpen_ball (hg i) hc
    rw [base] at de
    rw [div_eq_inv_mul r,← norm_inv,inv_eq_of_mul_eq_one_right de]
    exact bloch hr (hg i).diff
  choose p hp using aux
  refine pack p _ (fun i => by positivity)
    (fun i => (hp i).trans (hg i).maps.image_subset) ?_ S
  intro i j hij
  refine disjoint_left.mpr fun w hwi hwj => hij ?_
  obtain ⟨u,hu,rfl⟩:= hp i hwi
  obtain ⟨v,hv,eq⟩:= hp j hwj
  have:v = u:= ((hg j).rightInv hv).symm.trans ((congrArg f eq).trans ((hg i).rightInv hu))
  subst v
  apply Fiber.ext
  rw [← base,← base]
  exact h.branch_unique (hg i) (hg j) hu eq.symm hc
end OAT.Curves.Kernel.Disc
end
end

-- Geo.Analytic.Models
section
section
noncomputable section
namespace OAT.Analytic
open Set Topology Filter
open scoped ContDiff
variable {k:Reg}
public structure CnSplit (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n:ℕ
  inc:E →L[ℝ] Cn n
  proj:Cn n →L[ℝ] E
  proj_inc (x:E):proj (inc x) = x
@[simp] theorem _simp_1e5e_proj_inc_1.{_su0}:∀ {E:Type _su0} [inst:NormedAddCommGroup.{_su0} E] [inst_1:NormedSpace.{0,_su0} ℝ E] (self:OAT.Analytic.CnSplit.{_su0} E) (x:E),Eq.{_su0 + 1} ((OAT.Analytic.CnSplit.proj.{_su0} self) ((OAT.Analytic.CnSplit.inc.{_su0} self) x)) x:= @_root_.OAT.Analytic.CnSplit.proj_inc.{_su0}
public def CnSplit.ofFiniteDimensional (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]:CnSplit E :=
  let n:= Module.finrank ℝ E
  let e:E ≃L[ℝ] (Fin n→ ℝ):= (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let i:(Fin n→ ℝ) →L[ℝ] Cn n :=
    ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
  let p:Cn n →L[ℝ] (Fin n→ ℝ) :=
    ContinuousLinearMap.pi fun j => Complex.reCLM.comp (ContinuousLinearMap.proj j)
  ⟨n,i.comp e.toContinuousLinearMap,e.symm.toContinuousLinearMap.comp p,e.symm_apply_apply⟩
section Model
variable {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [Plots E] [Plots F]
  {f:E→ F} {x:E}
section Smooth
variable [IsSmoothModel E] [IsSmoothModel F]
lemma smoothAt_clm (L:E →L[ℝ] F):SmoothAt (fun x => L x) x :=
  smoothAt_of_contDiff L.contDiff
lemma smoothAt_cle (L:E ≃L[ℝ] F):SmoothAt (fun x => L x) x :=
  smoothAt_of_contDiff L.contDiff
variable [FiniteDimensional ℝ E]
lemma RegAt.smoothNear (hf:RegAt k f x):SmoothNear f x:= by
  let S:= CnSplit.ofFiniteDimensional E
  have h:SmoothNear (f ∘ S.proj) (S.inc x) :=
    plotAt_smooth.mp (((S.proj_inc x).symm ▸ hf.smoothAt:SmoothAt f (S.proj (S.inc x))).comp
      (smoothAt_clm S.proj)).plotAt
  refine (h.comp (.of_contDiff S.inc.contDiff)).congr (Eventually.of_forall fun y => ?_)
  exact congrArg f (S.proj_inc y)
lemma RegAt.contDiffAt (hf:RegAt k f x):ContDiffAt ℝ ∞ f x :=
  hf.smoothNear.contDiffAt
lemma RegAt.differentiableAt (hf:RegAt k f x):DifferentiableAt ℝ f x :=
  hf.contDiffAt.differentiableAt (by simp)
lemma smoothAt_iff:SmoothAt f x ↔ ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ f y :=
  ⟨RegAt.smoothNear,SmoothNear.smoothAt⟩
lemma RegOn.contDiffOn {s:Set E} (hf:RegOn k f s):ContDiffOn ℝ ∞ f s :=
  fun _ hx => (hf hx).contDiffAt.contDiffWithinAt
lemma smoothOn_iff {s:Set E} (hs:IsOpen s) :
    SmoothOn f s ↔ ContDiffOn ℝ ∞ f s :=
  ⟨RegOn.contDiffOn,fun hf _ hx => smoothAt_iff.mpr <|
    (hs.eventually_mem hx).mono fun _ hy => hf.contDiffAt (hs.mem_nhds hy)⟩
lemma forall_smoothAt:(∀ x,SmoothAt f x) ↔ ContDiff ℝ ∞ f:= by
  rw [← contDiffOn_univ,← smoothOn_iff isOpen_univ]
  exact ⟨fun h _ _ => h _,fun h _ => h (mem_univ _)⟩
end Smooth
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F]
lemma holAt_of_smooth_analytic (hs:SmoothAt f x)
    (ha:∀ᶠ y in 𝓝 x,AnalyticAt ℂ f y):HolAt f x:= by
  filter_upwards [hs.eventually,ha] with y hs' ha'
  refine ⟨hs'.continuousAt,?_⟩
  rintro (_|_) _ _ _ _ rfl hp
  · exact hs'.comp_plot hp
  · exact plotAt_hol.mpr (ha'.comp (plotAt_hol.mp hp))
lemma regAt_of_entire (hs:ContDiff ℂ ∞ f) (ha:∀ x,AnalyticAt ℂ f x) :
    RegAt k f x :=
  (holAt_of_smooth_analytic (smoothAt_of_contDiff (hs.restrict_scalars ℝ))
    (Eventually.of_forall ha)).of_holAt
lemma regAt_clm (L:E →L[ℂ] F):RegAt k (fun x => L x) x :=
  regAt_of_entire L.contDiff L.analyticAt
lemma regAt_cle (L:E ≃L[ℂ] F):RegAt k (fun x => L x) x :=
  regAt_of_entire L.contDiff L.analyticAt
variable [FiniteDimensional ℂ E]
lemma RegAt.analyticAt (hf:HolAt f x):AnalyticAt ℂ f x:= by
  let e:E ≃L[ℂ] Cn (Module.finrank ℂ E) :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  have hf':HolAt f (e.symm (e x)):= by simpa using hf
  have h:AnalyticAt ℂ (f ∘ e.symm) (e x) :=
    plotAt_hol.mp (hf'.comp (regAt_cle _)).plotAt
  exact (h.comp (e.analyticAt x)).congr
    (Eventually.of_forall fun y => congrArg f (e.symm_apply_apply y))
lemma RegOn.analyticOnNhd {s:Set E} (hf:HolOn f s):AnalyticOnNhd ℂ f s :=
  fun _ hx => (hf hx).analyticAt
variable [CompleteSpace F]
lemma holAt_iff:HolAt f x ↔ AnalyticAt ℂ f x :=
  ⟨RegAt.analyticAt,holAt_of_analyticAt⟩
lemma holOn_iff {s:Set E}:HolOn f s ↔ AnalyticOnNhd ℂ f s :=
  ⟨RegOn.analyticOnNhd,fun hf _ hx => holAt_iff.mpr (hf _ hx)⟩
end Model
public class RegAdd (k:Reg) (Y:Type*) [TopologicalSpace Y] [Plots Y] [Add Y]:Prop where
  regAt_add {y:Y × Y}:RegAt k (fun z => z.1 + z.2) y
public class RegNeg (k:Reg) (Y:Type*) [TopologicalSpace Y] [Plots Y] [Neg Y]:Prop where
  regAt_neg {y:Y}:RegAt k Neg.neg y
public class RegMul (k:Reg) (Y:Type*) [TopologicalSpace Y] [Plots Y] [Mul Y]:Prop where
  regAt_mul {y:Y × Y}:RegAt k (fun z => z.1 * z.2) y
public class RegInv₀ (k:Reg) (Y:Type*) [TopologicalSpace Y] [Plots Y] [Zero Y] [Inv Y]:Prop where
  regAt_inv {y:Y}:y ≠ 0→ RegAt k Inv.inv y
public class RegSMul (k:Reg) (R Y:Type*) [TopologicalSpace R] [Plots R]
    [TopologicalSpace Y] [Plots Y] [SMul R Y]:Prop where
  regAt_smul {y:R × Y}:RegAt k (fun z => z.1 • z.2) y
variable {X Y:Type*} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  {x:X}
namespace RegAt
variable {f g:X→ Y}
protected lemma add [Add Y] [RegAdd k Y] (hf:RegAt k f x) (hg:RegAt k g x) :
    RegAt k (fun x => f x + g x) x :=
  RegAdd.regAt_add.comp (hf.prodMk hg)
protected lemma neg [Neg Y] [RegNeg k Y] (hf:RegAt k f x) :
    RegAt k (fun x => - f x) x :=
  RegNeg.regAt_neg.comp hf
protected lemma sub [AddGroup Y] [RegAdd k Y] [RegNeg k Y]
    (hf:RegAt k f x) (hg:RegAt k g x) :
    RegAt k (fun x => f x - g x) x:= by
  simpa only [sub_eq_add_neg] using hf.add hg.neg
protected lemma mul [Mul Y] [RegMul k Y] (hf:RegAt k f x) (hg:RegAt k g x) :
    RegAt k (fun x => f x * g x) x :=
  RegMul.regAt_mul.comp (hf.prodMk hg)
protected lemma inv [Zero Y] [Inv Y] [RegInv₀ k Y] (hf:RegAt k f x) (h:f x ≠ 0) :
    RegAt k (fun x => (f x)⁻¹) x :=
  (RegInv₀.regAt_inv h).comp hf
protected lemma div [GroupWithZero Y] [RegMul k Y] [RegInv₀ k Y]
    (hf:RegAt k f x) (hg:RegAt k g x) (h:g x ≠ 0) :
    RegAt k (fun x => f x / g x) x:= by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv h)
protected lemma pow [Monoid Y] [RegMul k Y] (hf:RegAt k f x) (n:ℕ) :
    RegAt k (fun x => f x ^ n) x:= by
  induction n with
  | zero => simp only [pow_zero]; exact regAt_const
  | succ n ih => simp only [pow_succ]; exact ih.mul hf
protected lemma smul {R:Type*} [TopologicalSpace R] [Plots R] [SMul R Y] [RegSMul k R Y]
    {c:X→ R} (hc:RegAt k c x) (hf:RegAt k f x) :
    RegAt k (fun x => c x • f x) x :=
  RegSMul.regAt_smul.comp (hc.prodMk hf)
protected lemma sum [AddCommMonoid Y] [RegAdd k Y]
    {I:Type*} {f:I→ X→ Y} {s:Finset I}
    (hf:∀ i ∈ s,RegAt k (f i) x) :
    RegAt k (fun x => ∑ i ∈ s,f i x) x:= by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact regAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
protected lemma prod [CommMonoid Y] [RegMul k Y]
    {I:Type*} {f:I→ X→ Y} {s:Finset I}
    (hf:∀ i ∈ s,RegAt k (f i) x) :
    RegAt k (fun x => ∏ i ∈ s,f i x) x:= by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact regAt_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
end RegAt
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Plots E]
  {A:Type*} [NormedRing A] [Plots A]
section Complex
variable [NormedSpace ℂ E] [IsHolModel E]
  [NormedAlgebra ℂ A] [NormedSpace ℝ A] [IsHolModel A]
public instance:RegAdd k E where
  regAt_add:= regAt_of_entire (contDiff_fst.add contDiff_snd)
    fun _ => analyticAt_fst.add analyticAt_snd
public instance:RegNeg k E where
  regAt_neg:= regAt_of_entire contDiff_id.neg fun _ => analyticAt_id.neg
public instance:RegMul k A where
  regAt_mul:= regAt_of_entire (contDiff_fst.mul contDiff_snd)
    fun _ => analyticAt_fst.mul analyticAt_snd
public instance [Module A E] [IsBoundedSMul A E] [IsScalarTower ℂ A E]:RegSMul k A E where
  regAt_smul:= regAt_of_entire (contDiff_fst.smul contDiff_snd)
    fun _ => analyticAt_fst.smul analyticAt_snd
end Complex
variable [IsSmoothModel E] [NormedAlgebra ℝ A] [IsSmoothModel A]
public instance:RegAdd .smooth E where
  regAt_add:= smoothAt_of_contDiff (contDiff_fst.add contDiff_snd)
public instance:RegNeg .smooth E where
  regAt_neg:= smoothAt_of_contDiff contDiff_id.neg
public instance:RegMul .smooth A where
  regAt_mul:= smoothAt_of_contDiff (contDiff_fst.mul contDiff_snd)
public instance [Module A E] [IsBoundedSMul A E] [IsScalarTower ℝ A E]:RegSMul .smooth A E where
  regAt_smul:= smoothAt_of_contDiff (contDiff_fst.smul contDiff_snd)
end
public instance:RegInv₀ k ℂ where
  regAt_inv h:= (holAt_of_analyticAt (analyticAt_inv h)).of_holAt
public instance:RegAdd k ℝ where
  regAt_add:= by
    intro
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_add]
    exact regAt_fst.ofReal.add regAt_snd.ofReal
public instance:RegNeg k ℝ where
  regAt_neg:= by
    intro
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_neg]
    exact regAt_id.ofReal.neg
public instance:RegMul k ℝ where
  regAt_mul:= by
    intro
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_mul]
    exact regAt_fst.ofReal.mul regAt_snd.ofReal
public instance:RegInv₀ k ℝ where
  regAt_inv h:= by
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_inv]
    exact regAt_id.ofReal.inv (Complex.ofReal_ne_zero.mpr h)
public instance:RegSMul k ℝ ℝ where
  regAt_smul:= RegMul.regAt_mul
public instance (priority:= 900) {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [Plots E] [IsHolModel E]:RegSMul k ℝ E where
  regAt_smul:= by
    intro y
    have h:RegAt k (fun z:ℝ × E => (z.1:ℂ) • z.2) y:= regAt_fst.ofReal.smul regAt_snd
    exact h.congr (Eventually.of_forall fun z => IsScalarTower.algebraMap_smul ℂ z.1 z.2)
lemma RegAt.re {f:X→ ℂ} (hf:SmoothAt f x) :
    SmoothAt (fun y => (f y).re) x :=
  (smoothAt_clm Complex.reCLM).comp hf
lemma RegAt.im {f:X→ ℂ} (hf:SmoothAt f x) :
    SmoothAt (fun y => (f y).im) x :=
  (smoothAt_clm Complex.imCLM).comp hf
lemma RegAt.conj {f:X→ ℂ} (hf:SmoothAt f x) :
    SmoothAt (fun y => (starRingEnd ℂ) (f y)) x :=
  (smoothAt_cle Complex.conjCLE).comp hf
end OAT.Analytic
end
end
end

-- Geo.An.Basic
section
section
noncomputable section
open CategoryTheory Topology
namespace AlgebraicGeometry
variable {X Y Z S S':Scheme.{0}}
namespace Scheme.pt
public abbrev affineComplexTopology (R:Type) [CommRing R]:TopologicalSpace ((Sp R).pt ℂ) :=
  .induced (fun x => (x.toRingHom:R→ ℂ)) inferInstance
public instance complexTopology:TopologicalSpace (X.pt ℂ) :=
  ⨆ (R:Type) (_:CommRing R) (g:Sp R ⟶ X),
    .coinduced g.pt (affineComplexTopology R)
private theorem isOpen_aux_iff {t:Set (X.pt ℂ)} :
    IsOpen t ↔ ∀ (R:Type) [CommRing R] (g:Sp R ⟶ X),
      IsOpen[affineComplexTopology R] (g.pt ⁻¹' t):= by
  simp only [isOpen_iSup_iff,isOpen_coinduced]
theorem complexTopology_affine (R:Type) [CommRing R] :
    (complexTopology (X:= Sp R)) = affineComplexTopology R:= by
  ext t
  rw [isOpen_aux_iff]
  constructor
  · intro h
    have hid:(Scheme.Hom.pt (𝟙 (Sp R)):(Sp R).pt ℂ→ _) = id:= funext pt_id
    simpa only [hid,Set.preimage_id] using h R (𝟙 _)
  · intro ht A inst g
    let:= affineComplexTopology A
    let:= affineComplexTopology R
    suffices Continuous[affineComplexTopology A,affineComplexTopology R] g.pt from
      ht.preimage this
    rw [affineComplexTopology,affineComplexTopology,continuous_induced_rng]
    rw [← Sp.map_pre g]
    simp only [Function.comp_def,Sp.map_pt,Sp.toRingHom_pt,continuous_pi_iff]
    intro r
    exact (continuous_apply (Sp.pre g r)).comp continuous_induced_dom
theorem isOpen_complex_iff {t:Set (X.pt ℂ)} :
    IsOpen t ↔ ∀ (R:Type) [CommRing R] (g:Sp R ⟶ X),IsOpen (g.pt ⁻¹' t):= by
  rw [isOpen_aux_iff]
  apply forall_congr' fun R => forall_congr' fun _ => forall_congr' fun g => ?_
  rw [← complexTopology_affine]
end Scheme.pt
theorem Scheme.Hom.continuous_pt (f:X ⟶ Y):Continuous (f.pt:X.pt ℂ→ _):= by
  refine continuous_def.2 fun t ht => Scheme.pt.isOpen_complex_iff.mpr fun R _ g => ?_
  have h:f.pt ∘ g.pt = (((g ≫ f)).pt:(Sp R).pt ℂ→ _) :=
    funext fun x => (pt.pt_comp g f x).symm
  rw [← Set.preimage_comp,h]
  exact Scheme.pt.isOpen_complex_iff.mp ht R ((g ≫ f))
namespace Sp
variable (R:Type) [CommRing R]
theorem isEmbedding_toRingHom:IsEmbedding
    (fun x:(Sp R).pt ℂ => (x.toRingHom:R→ ℂ)):= by
  refine ⟨⟨Scheme.pt.complexTopology_affine R⟩,fun x y h => ?_⟩
  exact Sp.ptEquiv.injective (DFunLike.coe_injective h)
theorem continuous_toRingHom_apply (r:R) :
    Continuous (fun x:(Sp R).pt ℂ => x.toRingHom r) :=
  (continuous_apply _).comp (isEmbedding_toRingHom R).continuous
variable {R}
theorem continuous_toRingHom {T:Type*} [TopologicalSpace T] {x:T→ (Sp R).pt ℂ}
    (h:Continuous x) (r:R):Continuous (fun t => (x t).toRingHom r) :=
  (continuous_toRingHom_apply R r).comp h
theorem continuous_point_iff {T:Type*} [TopologicalSpace T] {x:T→ (Sp R).pt ℂ} :
    Continuous x ↔ ∀ r:R,Continuous (fun t => (x t).toRingHom r) :=
  (isEmbedding_toRingHom R).continuous_iff.trans continuous_pi_iff
theorem continuous_pt_iff {T:Type*} [TopologicalSpace T] {x:T→ R →+* ℂ} :
    Continuous (fun t => pt (x t)) ↔ ∀ r:R,Continuous (fun t => x t r):= by
  rw [continuous_point_iff]
  simp only [toRingHom_pt]
theorem continuous_pt {T:Type*} [TopologicalSpace T] {x:T→ R →+* ℂ}
    (h:∀ r:R,Continuous (fun t => x t r)):Continuous (fun t => pt (x t)) :=
  continuous_pt_iff.mpr h
end Sp
namespace Scheme.Hom
public abbrev An (π:X ⟶ S) (s:S.pt ℂ):Type:= {x:X.pt ℂ // π.pt x = s}
variable (f:X ⟶ Y) {π:X ⟶ S} {s:S.pt ℂ}
public def anOf {π':Y ⟶ S'} {s':S'.pt ℂ}
    (h:∀ x:π.An s,π'.pt (f.pt x.1) = s'):π.An s→ π'.An s' :=
  fun x => ⟨f.pt x.1,h x⟩
section Square
variable {π':Y ⟶ S'} {s':S'.pt ℂ}
  (h:∀ x:π.An s,π'.pt (f.pt x.1) = s')
@[simp]
theorem anOf_val (x:π.An s):(f.anOf h x).1 = f.pt x.1:= rfl
theorem continuous_anOf:Continuous (f.anOf h) :=
  (f.continuous_pt.comp continuous_subtype_val).subtype_mk _
variable (k:S ⟶ S') (w:(f ≫ π') = (π ≫ k)) (hs:k.pt s = s')
public def anSq (w:(f ≫ π') = (π ≫ k)) (hs:k.pt s = s'):π.An s→ π'.An s' :=
  f.anOf (fun x => by rw [← pt.pt_comp,w,pt.pt_comp,x.2,hs])
@[simp]
theorem anSq_val (x:π.An s):(f.anSq k w hs x).1 = f.pt x.1:= rfl
theorem continuous_anSq:Continuous (f.anSq k w hs) :=
  f.continuous_anOf _
end Square
section Triangle
variable {π':Y ⟶ S} (w:(f ≫ π') = π)
public def an (w:(f ≫ π') = π):π.An s→ π'.An s :=
  f.anOf (fun x => by rw [← pt.pt_comp,w,x.2])
@[simp]
theorem an_val (x:π.An s):(f.an w x).1 = f.pt x.1:= rfl
theorem continuous_an:Continuous (f.an (s:= s) w) :=
  f.continuous_anOf _
theorem an_id (h:(𝟙 X ≫ π) = π) :
    an (𝟙 X) (s:= s) h = id :=
  funext fun _ => Subtype.ext (pt.pt_id _)
theorem an_comp {π'':Z ⟶ S} (g:Y ⟶ Z) (w':(g ≫ π'') = π') :
    ((f ≫ g)).an (π:= π) (π':= π'') (s:= s)
        (by rw [Category.assoc,w',w]) = (g.an w') ∘ (f.an w) :=
  funext fun _ => Subtype.ext (pt.pt_comp _ _ _)
end Triangle
end Scheme.Hom
end AlgebraicGeometry
end
end
end

-- Geo.Point.Local
section
section
noncomputable section
open CategoryTheory
namespace AlgebraicGeometry
universe u
variable {X Y Z:Scheme.{u}}
variable {A B R:Type u} [CommRing A] [CommRing B] [CommRing R]
namespace Scheme
lemma Hom.pt_injective (f:X ⟶ Y) [Mono f]:Function.Injective (f.pt:X.pt A→ _) :=
  fun _ _ h => pt.ext <| (cancel_mono f).mp (congrArg pt.hom h)
public def ptOs (X:Scheme.{u}) (y:X):X.pt (X.Os y):= ⟨X.fromSpecStalk y⟩
public instance (y:X):Mono (X.ptOs y).hom :=
  inferInstanceAs (Mono (X.fromSpecStalk y))
lemma ptOs_map_injective (y:X) :
    Function.Injective ((X.ptOs y).map:(X.Os y →+* A)→ _):= by
  intro f g h
  have:Sp.map f = Sp.map g:= (cancel_mono (X.ptOs y).hom).mp (congrArg pt.hom h)
  simpa only [Sp.pre_map] using congrArg Sp.pre this
lemma pt_ptOs (f:X ⟶ Y) (x:X) :
    f.pt (X.ptOs x) = (Y.ptOs (f x)).map (f.mapOs x) :=
  pt.ext (SpecMap_stalkMap_fromSpecStalk f).symm
namespace pt
variable [IsLocalRing A] [IsLocalRing B]
public def support (x:X.pt A):X:= x.hom (IsLocalRing.closedPoint A)
@[simp] lemma support_pt (f:X ⟶ Y) (x:X.pt A) :
    (f.pt x).support = f x.support:= rfl
@[simp] lemma support_ptOs (y:X):(X.ptOs y).support = y :=
  fromSpecStalk_closedPoint
lemma support_map (x:X.pt A) (f:A →+* B) [IsLocalHom f] :
    (x.map f).support = x.support :=
  congrArg x.hom (Spec_closedPoint (f:= CommRingCat.ofHom f))
lemma specializes_support (x:X.pt A) (i:Sp A) :
    x.hom i ⤳ x.support :=
  (IsLocalRing.specializes_closedPoint i).map x.hom.continuous
lemma specializes_support_map (x:X.pt A) (f:A →+* B) :
    (x.map f).support ⤳ x.support :=
  x.specializes_support _
public def evalOs (x:X.pt A):X.Os x.support →+* A :=
  (stalkClosedPointTo x.hom).hom
public instance (x:X.pt A):IsLocalHom x.evalOs :=
  isLocalHom_stalkClosedPointTo' x.hom
public def evalOs' (x:X.pt A) (y:X) (h:x.support = y):X.Os y →+* A :=
  h ▸ x.evalOs
lemma evalOs'_rfl (x:X.pt A):x.evalOs' _ rfl = x.evalOs:= rfl
public instance (x:X.pt A) (y:X) (h:x.support = y):IsLocalHom (x.evalOs' y h):= by
  subst y; rw [evalOs'_rfl]; infer_instance
@[simp] lemma ptOs_map_evalOs (x:X.pt A) :
    (X.ptOs x.support).map x.evalOs = x :=
  pt.ext (Spec_stalkClosedPointTo_fromSpecStalk x.hom)
@[simp] lemma ptOs_map_evalOs' (x:X.pt A) (y:X) (h:x.support = y) :
    (X.ptOs y).map (x.evalOs' y h) = x:= by
  subst y
  exact ptOs_map_evalOs x
lemma eq_of_evalOs' (x x':X.pt A) (y:X) (h:x.support = y) (h':x'.support = y)
    (e:x.evalOs' y h = x'.evalOs' y h'):x = x':= by
  exact (x.ptOs_map_evalOs' y h).symm.trans ((congrArg _ e).trans (x'.ptOs_map_evalOs' y h'))
@[simp] lemma evalOs'_ptOs_map (y:X) (f:X.Os y →+* A)
    (h:((X.ptOs y).map f).support = y) :
    ((X.ptOs y).map f).evalOs' y h = f :=
  ptOs_map_injective y (ptOs_map_evalOs' _ _ h)
@[simp] lemma evalOs'_ptOs (y:X) :
    (X.ptOs y).evalOs' y (support_ptOs _) = RingHom.id _ :=
  ptOs_map_injective y ((ptOs_map_evalOs' ..).trans (map_id _).symm)
lemma evalOs'_pt (f:X ⟶ Y) (x:X.pt A) (y:X) (z:Y)
    (h:x.support = y) (k:f y = z) :
    (f.pt x).evalOs' z ((congrArg f h).trans k) =
      (x.evalOs' y h).comp (f.mapOs' y z k):= by
  subst y z
  change (f.pt x).evalOs = x.evalOs.comp (f.mapOs x.support)
  apply ptOs_map_injective
  calc
    _ = f.pt x:= ptOs_map_evalOs _
    _ = f.pt ((X.ptOs x.support).map x.evalOs):= congrArg f.pt (ptOs_map_evalOs x).symm
    _ = (f.pt (X.ptOs x.support)).map x.evalOs:= pt_map _ _ _
    _ = ((Y.ptOs (f x.support)).map (f.mapOs x.support)).map x.evalOs :=
      congrArg (fun a => a.map x.evalOs) (pt_ptOs f x.support)
    _ = _:= map_map _ _ _
lemma evalOs_pt (f:X ⟶ Y) (x:X.pt A) :
    (f.pt x).evalOs = x.evalOs.comp (f.mapOs x.support) :=
  evalOs'_pt f x _ _ rfl rfl
lemma evalOs'_map (x:X.pt A) (f:A →+* B) (y:X)
    (h:x.support = y) (k:(x.map f).support = y) :
    (x.map f).evalOs' y k = f.comp (x.evalOs' y h):= by
  apply ptOs_map_injective
  rw [ptOs_map_evalOs',← map_map,ptOs_map_evalOs']
public def eval (x:X.pt A):X.Raw →+* A :=
  x.evalOs.comp (Pi.evalRingHom X.Os x.support)
lemma eval_def (x:X.pt A) (s:X.Raw):x.eval s = x.evalOs (s x.support):= rfl
lemma eval_def' (x:X.pt A) (y:X) (h:x.support = y) (s:X.Raw) :
    x.eval s = x.evalOs' y h (s y):= by
  subst y
  rfl
lemma eval_congr (x:X.pt A) {s t:X.Raw} (h:s x.support = t x.support) :
    x.eval s = x.eval t :=
  congrArg x.evalOs h
lemma eval_pt (f:X ⟶ Y) (x:X.pt A) (s:Y.Raw) :
    (f.pt x).eval s = x.eval (f.rawMap s):= by
  rw [eval_def' (f.pt x) (f x.support) rfl,evalOs'_pt f x _ _ rfl rfl]
  rfl
lemma eval_map_of_support_eq (x:X.pt A) (f:A →+* B) (s:X.Raw)
    (k:(x.map f).support = x.support) :
    (x.map f).eval s = f (x.eval s):= by
  rw [eval_def' _ _ k,x.evalOs'_map f _ rfl]
  rfl
lemma eval_map (x:X.pt A) (f:A →+* B) [IsLocalHom f] (s:X.Raw) :
    (x.map f).eval s = f (x.eval s) :=
  x.eval_map_of_support_eq f s (x.support_map f)
@[simp] lemma eval_ptOs (y:X) (s:X.Raw):(X.ptOs y).eval s = s y:= by
  rw [eval_def' _ _ (support_ptOs y),evalOs'_ptOs,RingHom.id_apply]
lemma eq_of_eval_reg (x x':X.pt A) (h:x.support = x'.support)
    (e:∀ s:X.Raw,X.RegAt x.support s→ x.eval s = x'.eval s):x = x':= by
  apply eq_of_evalOs' _ _ _ rfl h.symm
  apply RingHom.ext
  intro a
  obtain ⟨s,hs,rfl⟩:= X.exists_regAt a
  simpa only [x.eval_def' _ rfl,x'.eval_def' _ h.symm] using e s hs
lemma eq_of_eval (x x':X.pt A) (h:x.support = x'.support)
    (e:∀ s:X.Raw,x.eval s = x'.eval s):x = x' :=
  eq_of_eval_reg x x' h (fun s _ => e s)
public def lift (x:X.pt A) (f:Y ⟶ X) [IsOpenImmersion f]
    (h:x.support ∈ Set.range f):Y.pt A :=
  ⟨IsOpenImmersion.lift f x.hom (by
    rintro _ ⟨i,rfl⟩
    exact (x.specializes_support i).mem_open f.isOpenEmbedding.isOpen_range h)⟩
@[simp] lemma pt_lift (x:X.pt A) (f:Y ⟶ X) [IsOpenImmersion f]
    (h:x.support ∈ Set.range f):f.pt (x.lift f h) = x :=
  pt.ext (IsOpenImmersion.lift_fac ..)
lemma mem_range_pt_iff (f:Y ⟶ X) [IsOpenImmersion f] (x:X.pt A) :
    x ∈ Set.range f.pt ↔ x.support ∈ Set.range f:= by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.support,rfl⟩
  · exact fun h => ⟨_,x.pt_lift f h⟩
public def restrict (x:X.pt A) (U:X.Opens) (h:x.support ∈ U):U.toScheme.pt A :=
  x.lift U.ι (by rwa [U.range_ι])
@[simp] lemma pt_restrict (x:X.pt A) (U:X.Opens) (h:x.support ∈ U) :
    U.ι.pt (x.restrict U h) = x :=
  x.pt_lift _ _
end pt
lemma Hom.ext_ptOs (f g:X ⟶ Y) (h:∀ x:X,f.pt (X.ptOs x) = g.pt (X.ptOs x)) :
    f = g:= by
  have hb (x:X):f x = g x:= by
    simpa using congrArg Scheme.pt.support (h x)
  refine Hom.ext (by ext x; exact hb x) fun U => ?_
  ext s
  apply X.germOs_ext
  intro x hx
  rw [ConcreteCategory.comp_apply,X.germOs_res]
  have h':f x ∈ U:= by rw [hb]; exact hx
  let t:= Y.rawOf U s
  have H:(f.pt (X.ptOs x)).eval t = (g.pt (X.ptOs x)).eval t:= by rw [h]
  change g x ∈ U at hx
  dsimp only [t] at H
  rw [pt.eval_pt,pt.eval_pt,pt.eval_ptOs,pt.eval_ptOs,Hom.rawMap_apply,
    Hom.rawMap_apply,Y.rawOf_apply s h',Y.rawOf_apply s hx,
    Hom.mapOs_germOs,Hom.mapOs_germOs] at H
  exact H
lemma Hom.ext_local_pt (f g:X ⟶ Y)
    (h:∀ {A:Type u} [CommRing A] [IsLocalRing A] (x:X.pt A),f.pt x = g.pt x) :
    f = g :=
  f.ext_ptOs g (fun _ => h _)
lemma Hom.ext_pt (f g:X ⟶ Y)
    (h:∀ {A:Type u} [CommRing A] (x:X.pt A),f.pt x = g.pt x):f = g :=
  f.ext_local_pt g h
end Scheme
namespace Sp
public def raw:R →+* (Sp R).Raw :=
  RingHom.pi fun x => ((Sp R).ptOs x).toRingHom
lemma raw_apply (r:R) (x:Sp R) :
    raw r x = ((Sp R).ptOs x).toRingHom r:= rfl
public def global:R ≃+* Γ(Sp R,⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv
lemma raw_eq_germ (r:R) (x:Sp R) :
    raw r x = (Sp R).germOs ⊤ x trivial (global r):= by
  let φ:= ((Sp R).germOs ⊤ x trivial).comp global.toRingHom
  have h:(Sp R).ptOs x = pt φ :=
    Scheme.pt.ext (Spec.fromSpecStalk_eq _ x)
  rw [raw_apply,h,toRingHom_pt]
  rfl
lemma raw_injective:Function.Injective (raw:R→ _):= by
  intro r s h
  apply global.injective
  apply (Sp R).germOs_ext
  intro x hx
  rw [← raw_eq_germ,← raw_eq_germ,h]
lemma exists_raw (s:(Sp R).Raw) (hs:(Sp R).RegOn Set.univ s):∃ r,raw r = s:= by
  obtain ⟨t,ht⟩:= Scheme.RegOn.exists_section (U:= ⊤) hs
  obtain ⟨r,rfl⟩:= global.surjective t
  exact ⟨r,funext fun x => (raw_eq_germ r x).trans (ht x trivial)⟩
lemma regAt_raw (r:R) (x:Sp R):(Sp R).RegAt x (raw r) :=
  ⟨⊤,trivial,global r,fun y _ => raw_eq_germ r y⟩
@[simp] lemma eval_raw [IsLocalRing A] (x:(Sp R).pt A) (r:R) :
    x.eval (raw r) = x.toRingHom r:= by
  symm
  calc
    _ = (((Sp R).ptOs x.support).map x.evalOs).toRingHom r:= by rw [x.ptOs_map_evalOs]
    _ = _:= by rw [toRingHom_map]; rfl
end Sp
namespace Scheme.Hom
public def spCoord (f:X ⟶ Sp R):R →+* X.Raw :=
  f.rawMap.comp Sp.raw
lemma spCoord_def (f:X ⟶ Sp R) (r:R) :
    f.spCoord r = f.rawMap (Sp.raw r):= rfl
lemma regAt_spCoord (f:X ⟶ Sp R) (r:R) (x:X):X.RegAt x (f.spCoord r) :=
  (Sp.regAt_raw r (f x)).map f x
@[simp] lemma eval_spCoord [IsLocalRing A] (f:X ⟶ Sp R) (r:R) (x:X.pt A) :
    x.eval (f.spCoord r) = (f.pt x).toRingHom r :=
  (pt.eval_pt f x _).symm.trans (Sp.eval_raw _ r)
lemma spCoord_apply (f:X ⟶ Sp R) (r:R) (x:X) :
    f.spCoord r x = (f.pt (X.ptOs x)).toRingHom r :=
  (pt.eval_ptOs _ _).symm.trans (eval_spCoord ..)
lemma comp_spCoord (f:X ⟶ Y) (g:Y ⟶ Sp R) (r:R) :
    ((f ≫ g)).spCoord r = f.rawMap (g.spCoord r):= by
  rw [spCoord_def,comp_rawMap]; rfl
lemma spCoord_comp_map (f:X ⟶ Sp R) (g:A →+* R) (a:A) :
    ((f ≫ Sp.map g)).spCoord a = f.spCoord (g a):= by
  funext x
  rw [spCoord_apply,spCoord_apply,pt.pt_comp,Sp.map_pt,Sp.toRingHom_pt,
    RingHom.comp_apply]
lemma ext_spCoord (f g:X ⟶ Sp R) (h:∀ r,f.spCoord r = g.spCoord r):f = g:= by
  apply ext_local_pt
  intro A _ _ x
  refine Sp.ptEquiv.injective (RingHom.ext fun r => ?_)
  change (f.pt x).toRingHom r = _
  rw [← eval_spCoord,h,eval_spCoord]; rfl
lemma spCoord_toSpecΓ (s:Γ(X,⊤)) (x:X) :
    X.toSpecΓ.spCoord s x = X.germOs ⊤ x trivial s:= by
  have h:X.toSpecΓ.pt (X.ptOs x) = Sp.pt (X.germOs ⊤ x trivial) :=
    Scheme.pt.ext (X.fromSpecStalk_toSpecΓ x)
  rw [spCoord_apply,h,Sp.toRingHom_pt]
lemma exists_spCoord (r:R →+* X.Raw) (h:∀ a,X.RegOn Set.univ (r a)) :
    ∃ f:X ⟶ Sp R,f.spCoord = r:= by
  have h' (a:R):∃ s,X.toSpecΓ.spCoord s = r a:= by
    obtain ⟨s,hs⟩:= RegOn.exists_section (U:= ⊤) (h a)
    exact ⟨s,funext fun x => (spCoord_toSpecΓ s x).trans (hs x trivial)⟩
  have hi:Function.Injective X.toSpecΓ.spCoord:= by
    intro s t e
    apply X.germOs_ext
    intro x _
    rw [← spCoord_toSpecΓ,← spCoord_toSpecΓ,e]
  choose s hs using h'
  let g:R →+* Γ(X,⊤) :=
    { toFun:= s
      map_zero':= hi (by simp only [hs,map_zero])
      map_add':= fun a b => hi (by simp only [map_add,hs])
      map_one':= hi (by simp only [hs,map_one])
      map_mul':= fun a b => hi (by simp only [map_mul,hs]) }
  exact ⟨(X.toSpecΓ ≫ Sp.map g),
    RingHom.ext fun a => (spCoord_comp_map _ _ a).trans (hs a)⟩
public def ofSpCoord (r:R →+* X.Raw) (h:∀ a,X.RegOn Set.univ (r a)):X ⟶ Sp R :=
  (exists_spCoord r h).choose
@[simp] lemma spCoord_ofSpCoord (r:R →+* X.Raw) (h:∀ a,X.RegOn Set.univ (r a)) :
    (ofSpCoord r h).spCoord = r :=
  (exists_spCoord r h).choose_spec
end Scheme.Hom
namespace Scheme.pt
lemma pt_hom (x:X.pt A) (f:A →+* B):x.hom.pt (Sp.pt f) = x.map f:= rfl
lemma pt_hom_id (x:X.pt A):x.hom.pt (Sp.pt (RingHom.id A)) = x :=
  x.map_id
variable [IsLocalRing A] [IsLocalRing B]
lemma eval_map_of_reg (x:X.pt A) (f:A →+* B)
    (s:X.Raw) (hs:X.RegAt x.support s) :
    (x.map f).eval s = f (x.eval s):= by
  have hs':(Sp A).RegOn Set.univ (x.hom.rawMap s):= by
    obtain ⟨U,hU,h⟩:= hs.exists_regOn
    exact fun i _ => (h _ ((x.specializes_support i).mem_open U.isOpen hU)).map x.hom i
  obtain ⟨a,ha⟩:= Sp.exists_raw _ hs'
  have hx:x.eval s = a:= calc
    _ = (x.hom.pt (Sp.pt (RingHom.id A))).eval s:= by rw [pt_hom_id]
    _ = _:= by rw [eval_pt,← ha,Sp.eval_raw,Sp.toRingHom_pt]; rfl
  rw [hx,← pt_hom,eval_pt,← ha,Sp.eval_raw,Sp.toRingHom_pt]
end Scheme.pt
end AlgebraicGeometry
end
end
end

-- MumfordTate.L.Space
section
section
noncomputable section
namespace OAT.MumfordTate.L
open Curves
open Matrix
open Path.Homotopic.Quotient
open Polynomial in
public structure Base where
  line:Line ℚ
  sep:line.d.Separable
  shape:∃ Q:ℤ[X],Q.coeff 0 = 1 ∧ line.d = X * Q.map (algebraMap ℤ ℚ)
  card:2 ≤ (line.poles (algebraMap ℚ ℂ)).card
  a:ℚ
  pos:0 < a
  small:10 * a ≤ 1
  clear:∀ z ∈ line.poles (algebraMap ℚ ℂ),z ≠ 0→ 10 * (a:ℝ) < ‖z‖
namespace Base
variable (B:Base)
public abbrev poles:Finset ℂ:= B.line.poles (algebraMap ℚ ℂ)
public abbrev plane:Set ℂ:= U B.poles
lemma pos_real:0 < (B.a:ℝ):= by exact_mod_cast B.pos
lemma norm_a:‖(B.a:ℂ)‖ = (B.a:ℝ):= by
  simp [abs_of_pos B.pos_real]
lemma zero_mem:(0:ℂ) ∈ B.poles:= by
  obtain ⟨Q,-,hd⟩:= B.shape
  rw [poles,B.line.mem_poles,hd,Polynomial.eval₂_mul,Polynomial.eval₂_X,zero_mul]
lemma ne_zero (z:B.plane):(z:ℂ) ≠ 0 :=
  fun h => z.prop (h.symm ▸ B.zero_mem)
lemma mem_plane {z:ℂ} (hz:z ≠ 0) (hz':‖z‖ ≤ 10 * (B.a:ℝ)) :
    z ∈ B.plane :=
  fun h => (B.clear z h hz).not_ge hz'
public abbrev anchor:B.plane :=
  ⟨B.a,B.mem_plane (by exact_mod_cast B.pos.ne') (by rw [B.norm_a]; linarith [B.pos_real])⟩
public abbrev Loop:= πpath B.anchor B.anchor
public def InCusp {x y:B.plane} (p:Path x y):Prop :=
  ∀ t,‖(p t:ℂ)‖ < 2 * (B.a:ℝ)
end Base
public structure FlatData (T F:Type) [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
    extends Base where
  M:toBase.Loop→ GL (F ⊕ T) ℤ
  R:F ⊕ T→ ℤ
  W:F→ ℂ
variable {T F:Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
namespace FlatData
variable (C:FlatData T F)
public abbrev MC (p:C.Loop):GL (F ⊕ T) ℂ :=
  GeneralLinearGroup.map (algebraMap ℤ ℂ) (C.M p)
public def readRow (p:C.Loop):F ⊕ T→ ℤ:= C.R ᵥ* (C.M p)⁻¹.val
public def readC (p:C.Loop):F ⊕ T→ ℂ:= fun i => ↑(C.readRow p i)
public def writeCol (p:C.Loop):F→ ℂ :=
  (C.MC p).val.toBlocks₁₁ *ᵥ C.W
end FlatData
public def PSDenom (s:PowerSeries ℚ):Prop :=
  ∃ d:ℕ,d ≠ 0 ∧ ∀ j,IsIntegral ℤ ((d:ℚ) * PowerSeries.coeff j s)
public structure Core (T F:Type) [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
    extends FlatData T F where
  reader_ne:∃ i:F,R (.inl i) ≠ 0
  reader_span:Submodule.span ℂ (Set.range toFlatData.readC) = ⊤
  writer_span:Submodule.span ℂ (Set.range toFlatData.writeCol) = ⊤
  P:GL T ℂ
  A:{x:toFlatData.plane}→ πpath toFlatData.anchor x→ GL (F ⊕ T) ℂ
  A_mon (p:toFlatData.Loop) {x} (q:πpath toFlatData.anchor x) :
    A (p.trans q) = A q * toFlatData.MC p
  A₂₁ {x} (p:πpath toFlatData.anchor x):(A p).val.toBlocks₂₁ = 0
  A₂₂ {x} (p:πpath toFlatData.anchor x):(A p).val.toBlocks₂₂ = P.val
  A_analytic {x} (p:πpath toFlatData.anchor x) (i j) :
    AnalyticAt ℂ (fun y => (A (p.trans (direct x (toU _ y)))).val i j) (x:ℂ)
  rd:F ⊕ T→ PowerSeries ℚ
  wd:F→ PowerSeries ℚ
  rd_denom (i):PSDenom (rd i)
  wd_denom (i):PSDenom (wd i)
  matches_cusp:∃ δ:ℝ,0 < δ ∧
    ∀ (x:toFlatData.plane),‖(x:ℂ)‖ < δ →
    ∀ p:Path toFlatData.anchor x,toFlatData.InCusp p →
      (∀ i,HasSum (fun j => ((PowerSeries.coeff j (rd i):ℚ):ℂ) * (x:ℂ)^j)
        (((fun i => (R i:ℂ)) ᵥ* (A (mk p))⁻¹.val) i)) ∧
      (∀ i,HasSum (fun j => ((PowerSeries.coeff j (wd i):ℚ):ℂ) * (x:ℂ)^j)
        (((A (mk p)).val.toBlocks₁₁ *ᵥ W) i))
end OAT.MumfordTate.L
end
end
end

-- Geo.Analytic.Chart
section
section
noncomputable section
namespace OAT.Analytic
open Set Topology Filter
open scoped ContDiff
public structure RegChart (k:Reg) (X Y:Type*) [TopologicalSpace X] [Plots X]
    [TopologicalSpace Y] [Plots Y] extends OpenPartialHomeomorph X Y where
  regOn:RegOn k toOpenPartialHomeomorph source
  regOn_symm:RegOn k toOpenPartialHomeomorph.symm target
public abbrev Chart (X Y:Type*) [TopologicalSpace X] [Plots X]
    [TopologicalSpace Y] [Plots Y]:= RegChart .hol X Y
variable {k l:Reg}
  {X Y Z W:Type*}
  [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  [TopologicalSpace Z] [Plots Z] [TopologicalSpace W] [Plots W]
  {x:X} {y:Y}
namespace RegChart
variable (e:RegChart k X Y)
public def coeFn:X→ Y:= e.toOpenPartialHomeomorph
public instance:CoeFun (RegChart k X Y) fun _ => X→ Y:= ⟨coeFn⟩
protected def symm:RegChart k Y X :=
  ⟨e.toOpenPartialHomeomorph.symm,e.regOn_symm,e.regOn⟩
@[simp] lemma symm_symm:e.symm.symm = e:= rfl
@[simp] lemma symm_source:e.symm.source = e.target:= rfl
@[simp] lemma symm_target:e.symm.target = e.source:= rfl
@[simp] lemma coe_toOpenPartialHomeomorph:⇑e.toOpenPartialHomeomorph = e:= rfl
@[simp] lemma coe_toOpenPartialHomeomorph_symm:⇑e.toOpenPartialHomeomorph.symm = e.symm:= rfl
@[simp] lemma map_source (hx:x ∈ e.source):e x ∈ e.target:= e.map_source' hx
@[simp] lemma map_target (hy:y ∈ e.target):e.symm y ∈ e.source:= e.map_target' hy
@[simp] lemma left_inv (hx:x ∈ e.source):e.symm (e x) = x:= e.left_inv' hx
@[simp] lemma right_inv (hy:y ∈ e.target):e (e.symm y) = y:= e.right_inv' hy
lemma eventually_left_inv (hx:x ∈ e.source):∀ᶠ z in 𝓝 x,e.symm (e z) = z :=
  (e.open_source.eventually_mem hx).mono fun _ hz => e.left_inv hz
lemma eventually_right_inv (hy:y ∈ e.target):∀ᶠ z in 𝓝 y,e (e.symm z) = z :=
  e.symm.eventually_left_inv hy
lemma regAt (hx:x ∈ e.source):RegAt k (fun x => e x) x:= e.regOn hx
lemma symm_regAt (hy:y ∈ e.target):RegAt k (fun y => e.symm y) y :=
  e.symm.regAt hy
lemma smoothAt (hx:x ∈ e.source):SmoothAt e x:= (e.regAt hx).smoothAt
protected lemma continuousAt (hx:x ∈ e.source):ContinuousAt e x :=
  (e.regAt hx).continuousAt
lemma map_nhds_eq (hx:x ∈ e.source):Filter.map e (𝓝 x) = 𝓝 (e x) :=
  e.toOpenPartialHomeomorph.map_nhds_eq hx
lemma regAt_comp_iff (le:l ≤ k) (hx:x ∈ e.source) {g:Y→ Z} :
    RegAt l (g ∘ e) x ↔ RegAt l g (e x):= by
  refine ⟨fun h => ?_,fun h => h.comp ((e.regAt hx).mono le)⟩
  have he:= e.map_source hx
  have h':RegAt l (g ∘ e) (e.symm (e x)):= (e.left_inv hx).symm ▸ h
  exact (h'.comp ((e.symm_regAt he).mono le)).congr
    ((e.eventually_right_inv he).mono fun _ hy => congrArg g hy)
lemma regAt_postcomp_iff (le:l ≤ k) {f:Z→ X} {z:Z}
    (h:∀ᶠ w in 𝓝 z,f w ∈ e.source) :
    RegAt l (e ∘ f) z ↔ RegAt l f z :=
  ⟨fun hf => (((e.symm_regAt (e.map_source h.self_of_nhds)).mono le).comp (f:= e ∘ f) hf).congr
      (h.mono fun _ hw => e.left_inv hw),
    fun hf => ((e.regAt h.self_of_nhds).mono le).comp hf⟩
public def ofLE (le:l ≤ k):RegChart l X Y :=
  ⟨e.toOpenPartialHomeomorph,e.regOn.of_le le,e.regOn_symm.of_le le⟩
@[simp] lemma ofLE_source (le:l ≤ k):(e.ofLE le).source = e.source:= rfl
@[simp] lemma ofLE_target (le:l ≤ k):(e.ofLE le).target = e.target:= rfl
@[simp] lemma coe_ofLE (le:l ≤ k):⇑(e.ofLE le) = e:= rfl
@[simp] lemma coe_ofLE_symm (le:l ≤ k):⇑(e.ofLE le).symm = e.symm:= rfl
section
variable (k X)
protected def refl:RegChart k X X :=
  ⟨.refl _,regOn_id,regOn_id⟩
@[simp] lemma refl_source:(RegChart.refl k X).source = univ:= rfl
@[simp] lemma refl_target:(RegChart.refl k X).target = univ:= rfl
@[simp] lemma refl_symm:(RegChart.refl k X).symm = RegChart.refl k X:= rfl
@[simp] lemma coe_refl:⇑(RegChart.refl k X) = id:= rfl
end
section
variable (e':RegChart k Y Z)
protected def trans:RegChart k X Z where
  toOpenPartialHomeomorph:= e.toOpenPartialHomeomorph.trans e'.toOpenPartialHomeomorph
  regOn:= by
    rw [OpenPartialHomeomorph.trans_source]
    exact fun _ hx => (e'.regAt hx.2).comp (e.regAt hx.1)
  regOn_symm:= by
    rw [OpenPartialHomeomorph.trans_target]
    exact fun _ hz => (e.symm_regAt hz.2).comp (e'.symm_regAt hz.1)
@[simp] lemma trans_source:(e.trans e').source = e.source ∩ e ⁻¹' e'.source :=
  OpenPartialHomeomorph.trans_source _ _
@[simp] lemma trans_target:(e.trans e').target = e'.target ∩ e'.symm ⁻¹' e.target :=
  OpenPartialHomeomorph.trans_target _ _
@[simp] lemma coe_trans:⇑(e.trans e') = e' ∘ e:= rfl
@[simp] lemma coe_trans_symm:⇑(e.trans e').symm = e.symm ∘ e'.symm:= rfl
end
section
variable (s:Set X)
protected def restr:RegChart k X Y where
  toOpenPartialHomeomorph:= e.toOpenPartialHomeomorph.restr s
  regOn:= by
    rw [OpenPartialHomeomorph.restr_source]
    exact e.regOn.mono inter_subset_left
  regOn_symm:= by
    rw [OpenPartialHomeomorph.restr_target]
    exact e.regOn_symm.mono inter_subset_left
@[simp] lemma restr_source:(e.restr s).source = e.source ∩ interior s :=
  OpenPartialHomeomorph.restr_source _ _
@[simp] lemma restr_target:(e.restr s).target = e.target ∩ e.symm ⁻¹' interior s :=
  OpenPartialHomeomorph.restr_target _ _
@[simp] lemma coe_restr:⇑(e.restr s) = e:= rfl
@[simp] lemma coe_restr_symm:⇑(e.restr s).symm = e.symm:= rfl
end
section
variable (e':RegChart k Z W)
protected def prod:RegChart k (X × Z) (Y × W) where
  toOpenPartialHomeomorph:= e.toOpenPartialHomeomorph.prod e'.toOpenPartialHomeomorph
  regOn _ h:= ((e.regAt h.1).comp regAt_fst).prodMk ((e'.regAt h.2).comp regAt_snd)
  regOn_symm _ h:= ((e.symm_regAt h.1).comp regAt_fst).prodMk ((e'.symm_regAt h.2).comp regAt_snd)
@[simp] lemma prod_source:(e.prod e').source = e.source ×ˢ e'.source:= rfl
@[simp] lemma prod_target:(e.prod e').target = e.target ×ˢ e'.target:= rfl
@[simp] lemma prod_apply (x:X × Z):e.prod e' x = (e x.1,e' x.2):= rfl
@[simp] lemma prod_symm_apply (y:Y × W) :
    (e.prod e').symm y = (e.symm y.1,e'.symm y.2):= rfl
end
section
variable (h:X ≃ₜ Y) (h₁:∀ x,RegAt k h x) (h₂:∀ y,RegAt k h.symm y)
public def ofHomeomorph:RegChart k X Y :=
  ⟨h.toOpenPartialHomeomorph,fun _ _ => h₁ _,fun _ _ => h₂ _⟩
@[simp] lemma ofHomeomorph_source:(ofHomeomorph h h₁ h₂).source = univ:= rfl
@[simp] lemma ofHomeomorph_target:(ofHomeomorph h h₁ h₂).target = univ:= rfl
@[simp] lemma coe_ofHomeomorph:⇑(ofHomeomorph h h₁ h₂) = h:= rfl
@[simp] lemma coe_ofHomeomorph_symm:⇑(ofHomeomorph h h₁ h₂).symm = h.symm:= rfl
end
end RegChart
section
variable (e:PartialEquiv X Y) (hs:IsOpen e.source) (ht:IsOpen e.target)
  (hf:RegOn k e e.source) (hg:RegOn k e.symm e.target)
public def RegChart.ofPartialEquiv:RegChart k X Y where
  toPartialEquiv:= e
  continuousOn_toFun:= hf.continuousOn
  continuousOn_invFun:= hg.continuousOn
  open_source:= hs
  open_target:= ht
  regOn:= hf
  regOn_symm:= hg
end
section
variable (s:Set X) (hs:s.Nonempty)
public def Chart.subtype:Chart s X:= by
  classical
  let g:X→ s:= fun x => if h:x ∈ s then ⟨x,h⟩ else ⟨_,hs.some_mem⟩
  have hg:∀ x ∈ interior s,(g x:X) = x :=
    fun x hx => by simp [g,interior_subset hx]
  let e:PartialEquiv s X:= {
    toFun:= Subtype.val
    invFun:= g
    source:= Subtype.val ⁻¹' interior s
    target:= interior s
    map_source':= fun _ hx => hx
    map_target':= fun x hx => show (g x:X) ∈ interior s by rwa [hg x hx]
    left_inv':= fun _ hx => Subtype.ext (hg _ hx)
    right_inv':= fun _ hx => hg _ hx
  }
  exact RegChart.ofPartialEquiv e (isOpen_interior.preimage continuous_subtype_val)
    isOpen_interior (fun _ _ => regAt_subtype_val)
    (fun _ hx => regAt_subtype.mpr <| regAt_id.congr
      ((isOpen_interior.eventually_mem hx).mono fun _ hy => (hg _ hy).symm))
@[simp] lemma Chart.subtype_source:(Chart.subtype s hs).source = Subtype.val ⁻¹' interior s :=
  rfl
@[simp] lemma Chart.subtype_target:(Chart.subtype s hs).target = interior s:= rfl
@[simp] lemma Chart.coe_subtype:⇑(Chart.subtype s hs) = Subtype.val:= rfl
end
lemma regAt_restrict {s:Set X} {x:s} (hs:s ∈ 𝓝 (x:X)) {f:X→ Y} :
    RegAt k (s.domRestrict f) x ↔ RegAt k f (x:X) :=
  (Chart.subtype s ⟨_,x.2⟩).regAt_comp_iff (g:= f) (x:= x) (Reg.le_hol k)
    (mem_interior_iff_mem_nhds.mpr hs)
namespace Plots
variable {A:Type*} [TopologicalSpace A] {I:Type*} {T:I→ Type*}
  [∀ i,TopologicalSpace (T i)] [∀ i,Plots (T i)]
  (e:∀ i,OpenPartialHomeomorph A (T i))
public def ofAtlas:Plots A :=
  initial (fun i => e i) (fun i => (e i).source)
public def chartOfAtlas
    (h:∀ i j,RegOn k ((e j) ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' (e j).source))
    (i:I):letI:= ofAtlas e; RegChart k A (T i):= by
  letI:= ofAtlas e
  refine ⟨e i,?_,?_⟩
  · exact regOn_initial (fun j => e j) (fun j => (e j).source) i
      (e i).open_source (e i).continuousOn
  · intro y hy
    exact regAt_initial (fun j => e j) (fun j => (e j).source)
      (((e i).open_target.eventually_mem hy).mono fun _ hz =>
        ⟨(e i).symm.continuousAt hz,fun j hj => h i j ⟨hz,hj⟩⟩)
end Plots
section
variable {𝕜 E F:Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [Plots E] [Plots F]
namespace RegChart
section
variable [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
  (e:RegChart k E F) {x:E}
lemma leftInverse_fderiv (hx:x ∈ e.source)
    (hf:DifferentiableAt 𝕜 e x) (hg:DifferentiableAt 𝕜 e.symm (e x)) :
    Function.LeftInverse (fderiv 𝕜 e.symm (e x)) (fderiv 𝕜 e x):= by
  have h:= (hg.hasFDerivAt.comp x hf.hasFDerivAt).unique
    ((hasFDerivAt_id x).congr_of_eventuallyEq (e.eventually_left_inv hx))
  exact fun v => DFunLike.congr_fun h v
public def fderivEquivOf (hx:x ∈ e.source)
    (hf:DifferentiableAt 𝕜 e x) (hg:DifferentiableAt 𝕜 e.symm (e x)):E ≃L[𝕜] F :=
  .equivOfInverse (fderiv 𝕜 e x) (fderiv 𝕜 e.symm (e x))
    (e.leftInverse_fderiv hx hf hg)
    (by simpa only [Function.RightInverse,symm_symm,e.left_inv hx] using
      e.symm.leftInverse_fderiv (e.map_source hx) hg (by simpa [e.left_inv hx] using hf))
end
variable [NormedSpace ℝ E] [NormedSpace ℝ F] {x:E}
section
variable [IsSmoothModel E] [IsSmoothModel F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (e:RegChart k E F)
public def fderivEquiv (hx:x ∈ e.source):E ≃L[ℝ] F :=
  e.fderivEquivOf hx (e.regAt hx).differentiableAt
    (e.symm_regAt (e.map_source hx)).differentiableAt
lemma fderivEquiv_eq (hx:x ∈ e.source) :
    (e.fderivEquiv hx).toContinuousLinearMap = fderiv ℝ e x:= rfl
end
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (e:Chart E F)
public def fderivEquivC (hx:x ∈ e.source):E ≃L[ℂ] F :=
  e.fderivEquivOf hx (e.regAt hx).analyticAt.differentiableAt
    (e.symm_regAt (e.map_source hx)).analyticAt.differentiableAt
lemma fderivEquivC_eq (hx:x ∈ e.source) :
    (e.fderivEquivC hx).toContinuousLinearMap = fderiv ℂ e x:= rfl
end RegChart
namespace Chart
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℂ E] [NormedSpace ℂ F]
  [IsHolModel E] [IsHolModel F] (L:E ≃L[ℂ] F)
public def ofCLE:Chart E F :=
  RegChart.ofHomeomorph L.toHomeomorph (fun _ => regAt_cle L) (fun _ => regAt_cle L.symm)
@[simp] lemma ofCLE_source:(ofCLE L).source = univ:= rfl
@[simp] lemma ofCLE_target:(ofCLE L).target = univ:= rfl
@[simp] lemma coe_ofCLE:⇑(ofCLE L) = L:= rfl
@[simp] lemma coe_ofCLE_symm:⇑(ofCLE L).symm = L.symm:= rfl
end Chart
end
public def HasDim (x:X) (n:ℕ):Prop :=
  ∃ e:Chart X (Cn n),x ∈ e.source
public class CManifold (X:Type*) [TopologicalSpace X] [Plots X]:Prop where
  exists_dim (x:X):∃ n,HasDim x n
public def PureDim (X:Type*) [TopologicalSpace X] [Plots X] (n:ℕ):Prop :=
  ∀ x:X,HasDim x n
public def cdim (x:X):ℕ :=
  open scoped Classical in
  if h:∃ n,HasDim x n then h.choose else 0
variable {n m:ℕ}
lemma PureDim.cManifold (h:PureDim X n):CManifold X :=
  ⟨fun x => ⟨n,h x⟩⟩
lemma HasDim.eventually (h:HasDim x n):∀ᶠ z in 𝓝 x,HasDim z n:= by
  obtain ⟨e,hx⟩:= h
  exact (e.open_source.eventually_mem hx).mono fun _ hz => ⟨e,hz⟩
lemma RegChart.hasDim_iff (e:Chart X Y) (hx:x ∈ e.source) :
    HasDim (e x) n ↔ HasDim x n:= by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨e.trans f,?_⟩
    rw [e.trans_source]
    exact ⟨hx,hf⟩
  · rintro ⟨f,hf⟩
    refine ⟨e.symm.trans f,?_⟩
    rw [RegChart.trans_source]
    exact ⟨e.map_source hx,mem_preimage.mpr (by rwa [e.left_inv hx])⟩
lemma HasDim.unique (hn:HasDim x n) (hm:HasDim x m):n = m:= by
  obtain ⟨e,hx⟩:= hn
  obtain ⟨f,hf⟩:= (e.hasDim_iff hx).mpr hm
  simpa only [Cn,Module.finrank_pi,Fintype.card_fin] using
    (f.fderivEquivC hf).toLinearEquiv.finrank_eq
lemma HasDim.cdim_eq (h:HasDim x n):cdim x = n:= by
  have he:∃ n,HasDim x n:= ⟨n,h⟩
  rw [cdim,dif_pos he]
  exact he.choose_spec.unique h
lemma hasDim_cdim [CManifold X] (x:X):HasDim x (cdim x):= by
  obtain ⟨n,hn⟩:= CManifold.exists_dim x
  rwa [hn.cdim_eq]
lemma cdim_eventually [CManifold X] (x:X):∀ᶠ z in 𝓝 x,cdim z = cdim x :=
  (hasDim_cdim x).eventually.mono fun _ hz => hz.cdim_eq
lemma hasDim_iff [CManifold X]:HasDim x n ↔ cdim x = n :=
  ⟨HasDim.cdim_eq,fun h => h ▸ hasDim_cdim x⟩
section Model
variable (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [Plots E] [IsHolModel E] [FiniteDimensional ℂ E]
lemma pureDim_model:PureDim E (Module.finrank ℂ E) :=
  fun x => ⟨Chart.ofCLE (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv,mem_univ x⟩
public instance (priority:= 100):CManifold E :=
  (pureDim_model E).cManifold
lemma cdim_model (x:E):cdim x = Module.finrank ℂ E:= (pureDim_model E x).cdim_eq
end Model
lemma pureDim_cn (n:ℕ):PureDim (Cn n) n :=
  fun x => ⟨RegChart.refl _ _,mem_univ x⟩
lemma pureDim_complex:PureDim ℂ 1:= by simpa using pureDim_model ℂ
lemma HasDim.prod (hx:HasDim x n) (hy:HasDim y m):HasDim (x,y) (n+m):= by
  obtain ⟨e,hx⟩:= hx
  obtain ⟨f,hy⟩:= hy
  apply ((e.prod f).hasDim_iff (x:= (x,y)) ⟨hx,hy⟩).mp
  have hd:PureDim (Cn n × Cn m) (n + m):= by
    simpa only [Cn,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin] using
      pureDim_model (Cn n × Cn m)
  exact hd _
lemma PureDim.prod (h:PureDim X n) (h':PureDim Y m):PureDim (X × Y) (n+m) :=
  fun z => (h z.1).prod (h' z.2)
public instance [CManifold X] [CManifold Y]:CManifold (X × Y) :=
  ⟨fun z => ⟨_,(hasDim_cdim z.1).prod (hasDim_cdim z.2)⟩⟩
lemma cdim_prod [CManifold X] [CManifold Y] (z:X × Y) :
    cdim z = cdim z.1 + cdim z.2 :=
  ((hasDim_cdim z.1).prod (hasDim_cdim z.2)).cdim_eq
lemma hasDim_subtype {s:Set X} {x:s} (hs:s ∈ 𝓝 (x:X)) :
    HasDim x n ↔ HasDim (x:X) n :=
  ((Chart.subtype s ⟨_,x.2⟩).hasDim_iff (x:= x) (mem_interior_iff_mem_nhds.mpr hs)).symm
lemma PureDim.subtype (h:PureDim X n) {s:Set X} (hs:IsOpen s):PureDim s n :=
  fun x => (hasDim_subtype (hs.mem_nhds x.2)).mpr (h x)
lemma cManifold_subtype [CManifold X] {s:Set X} (hs:IsOpen s):CManifold s :=
  ⟨fun x => ⟨_,(hasDim_subtype (hs.mem_nhds x.2)).mpr (hasDim_cdim _)⟩⟩
public instance [CManifold X] (s:TopologicalSpace.Opens X):CManifold s :=
  cManifold_subtype s.isOpen
end OAT.Analytic
end
end
end

-- Geo.An.Plots
section
section
noncomputable section
open CategoryTheory Filter Topology OAT.Analytic
namespace AlgebraicGeometry
variable {X Y S S':Scheme.{0}} {k:Reg}
namespace Scheme.pt
public instance complexPlots:Plots (X.pt ℂ) where
  PlotAt k _ p t :=
    ∃ (R:Type) (_:CommRing R) (g:Sp R ⟶ X) (q:_→ (Sp R).pt ℂ),
      p =ᶠ[𝓝 t] g.pt ∘ q ∧
      OAT.Analytic.RegAt k (fun z => ((q z).toRingHom:R→ ℂ)) t
  congr:= by
    rintro _ _ _ _ _ ⟨R,i,g,q,h,hq⟩ e
    exact ⟨R,i,g,q,e.symm.trans h,hq⟩
  eventually:= by
    rintro _ _ _ _ ⟨R,i,g,q,h,hq⟩
    filter_upwards [eventually_eventually_nhds.mpr h,hq.eventually] with _ e a
    exact ⟨R,i,g,q,e,a⟩
  continuousAt:= by
    rintro _ _ _ t ⟨R,i,g,q,h,hq⟩
    have hc:ContinuousAt q t :=
      (Sp.isEmbedding_toRingHom R).continuousAt_iff.mpr hq.continuousAt
    exact (g.continuous_pt.continuousAt.comp hc).congr h.symm
  const:= by
    intro _ _ _ c
    refine ⟨ℂ,inferInstance,c.hom,fun _ => ⟨𝟙 _⟩,.of_forall fun _ => ?_,regAt_const⟩
    exact Scheme.pt.ext (Category.id_comp _).symm
  mono:= by
    rintro _ _ _ _ _ ⟨R,i,g,q,h,hq⟩ he
    exact ⟨R,i,g,q,h,hq.mono he⟩
  precomp:= by
    rintro _ _ _ _ v _ ⟨R,i,g,q,h,hq⟩ hv
    exact ⟨R,i,g,q ∘ v,hv.continuousAt.tendsto.eventually h,
      hq.comp hv.regAt⟩
end Scheme.pt
namespace Scheme.Hom
theorem regAt_pt (f:X ⟶ Y) (x:X.pt ℂ):OAT.Analytic.RegAt k f.pt x:= by
  refine Eventually.of_forall fun _ => ⟨f.continuous_pt.continuousAt,?_⟩
  rintro _ _ _ _ _ _ ⟨R,i,g,q,h,hq⟩
  refine ⟨R,i,(g ≫ f),q,?_,hq⟩
  filter_upwards [h] with z hz
  rw [Function.comp_apply,hz,Function.comp_apply,Function.comp_apply,pt.pt_comp]
variable (f:X ⟶ Y) {π:X ⟶ S} {s:S.pt ℂ}
theorem regAt_anOf {π':Y ⟶ S'} {s':S'.pt ℂ}
    (h:∀ x:π.An s,π'.pt (f.pt x.1) = s') (x:π.An s) :
    OAT.Analytic.RegAt k (f.anOf h) x :=
  regAt_subtype.mpr ((f.regAt_pt _).comp regAt_subtype_val)
theorem regAt_anSq {π':Y ⟶ S'} {s':S'.pt ℂ}
    (g:S ⟶ S') (w:(f ≫ π') = (π ≫ g)) (hs:g.pt s = s') (x:π.An s) :
    OAT.Analytic.RegAt k (f.anSq g w hs) x:= f.regAt_anOf _ x
theorem regAt_an {π':Y ⟶ S} (w:(f ≫ π') = π) (x:π.An s) :
    OAT.Analytic.RegAt k (f.an w) x:= f.regAt_anOf _ x
end Scheme.Hom
namespace Sp
variable {R:Type} [CommRing R]
theorem regAt_toRingHom_apply (x:(Sp R).pt ℂ) (r:R) :
    OAT.Analytic.RegAt k (fun y => y.toRingHom r) x:= by
  refine Eventually.of_forall fun _ => ⟨(continuous_toRingHom_apply R r).continuousAt,?_⟩
  rintro _ _ _ _ _ _ ⟨A,i,g,q,h,hq⟩
  refine (hq.apply (Sp.pre g r)).plotAt.congr ?_
  filter_upwards [h] with z hz
  rw [Function.comp_apply,hz,Function.comp_apply]
  conv_rhs => rw [← Sp.map_pre g,Sp.map_pt,Sp.toRingHom_pt]
  rfl
theorem regAt_toRingHom (x:(Sp R).pt ℂ) :
    OAT.Analytic.RegAt k (fun y => (y.toRingHom:R→ ℂ)) x :=
  regAt_pi'.mpr (Eventually.of_forall fun _ _ => regAt_toRingHom_apply _ _)
variable {T:Type*} [TopologicalSpace T] [Plots T] {t:T}
theorem regAt_point_iff {x:T→ (Sp R).pt ℂ} :
    OAT.Analytic.RegAt k x t ↔ OAT.Analytic.RegAt k (fun t => ((x t).toRingHom:R→ ℂ)) t:= by
  refine ⟨fun hx => (regAt_toRingHom _).comp hx,fun h => ?_⟩
  filter_upwards [h.eventually] with a ha
  refine ⟨(isEmbedding_toRingHom R).continuousAt_iff.mpr ha.continuousAt,?_⟩
  rintro _ hk _ p _ rfl hp
  exact ⟨R,inferInstance,𝟙 _,x ∘ p,
    .of_forall fun _ => (Scheme.pt.pt_id _).symm,
    (ha.mono hk).comp hp.regAt⟩
theorem regAt_pt_iff {x:T→ R →+* ℂ} :
    OAT.Analytic.RegAt k (fun t => Sp.pt (x t)) t ↔ OAT.Analytic.RegAt k (fun t => (x t:R→ ℂ)) t:= by
  rw [regAt_point_iff]
  simp only [Sp.toRingHom_pt]
theorem regOn_point_iff {s:Set T} (hs:IsOpen s) {x:T→ (Sp R).pt ℂ} :
    RegOn k x s ↔ ∀ r:R,RegOn k (fun t => (x t).toRingHom r) s:= by
  simp only [RegOn,regAt_point_iff,regAt_pi']
  exact ⟨fun h r _ ht => (h ht).self_of_nhds r,
    fun h _ ht => (hs.eventually_mem ht).mono fun _ hu r => h r hu⟩
theorem regOn_pt_iff {s:Set T} (hs:IsOpen s) {x:T→ R →+* ℂ} :
    RegOn k (fun t => Sp.pt (x t)) s ↔ ∀ r:R,RegOn k (fun t => x t r) s:= by
  rw [regOn_point_iff hs]
  simp only [Sp.toRingHom_pt]
end Sp
end AlgebraicGeometry
end
end
end

-- Shared.ProdSwap
section
section
open scoped Kronecker
variable {m n k p q r R:Type*}
namespace Matrix
public def prodSwap (A:Matrix (m × p) (n × q) R) :
    Matrix (p × m) (q × n) R :=
  A.submatrix Prod.swap Prod.swap
variable (A B:Matrix (m × p) (n × q) R)
@[simp] theorem prodSwap_apply (i j) :
    A.prodSwap i j = A i.swap j.swap:= rfl
@[simp] theorem prodSwap_prodSwap:A.prodSwap.prodSwap = A:= rfl
theorem prodSwap_injective :
    Function.Injective (prodSwap (m:= m) (n:= n) (p:= p) (q:= q) (R:= R)) :=
  Function.LeftInverse.injective (g:= prodSwap) prodSwap_prodSwap
theorem prodSwap_zero [Zero R] :
    (0:Matrix (m × p) (n × q) R).prodSwap = 0:= rfl
theorem prodSwap_add [Add R] :
    (A + B).prodSwap = A.prodSwap + B.prodSwap:= rfl
theorem prodSwap_sub [Sub R] :
    (A - B).prodSwap = A.prodSwap - B.prodSwap:= rfl
theorem prodSwap_smul {S:Type*} [SMul S R] (x:S) :
    (x • A).prodSwap = x • A.prodSwap:= rfl
theorem prodSwap_sum {ι:Type*} [AddCommMonoid R] (s:Finset ι)
    (f:ι→ Matrix (m × p) (n × q) R) :
    (∑ i ∈ s,f i).prodSwap = ∑ i ∈ s,(f i).prodSwap:= by
  ext
  simp only [prodSwap_apply,Matrix.sum_apply]
theorem prodSwap_mul [Fintype n] [Fintype q] [AddCommMonoid R] [Mul R]
    (C:Matrix (n × q) (k × r) R) :
    (A * C).prodSwap = A.prodSwap * C.prodSwap :=
  (submatrix_mul_equiv A C _ (Equiv.prodComm ..) _).symm
theorem prodSwap_one [DecidableEq m] [DecidableEq p] [Zero R] [One R] :
    (1:Matrix (m × p) (m × p) R).prodSwap = 1:= by
  ext
  simp [Matrix.one_apply]
theorem prodSwap_kron [CommMonoid R] (a:Matrix m n R) (b:Matrix p q R) :
    (a ⊗ₖ b).prodSwap = b ⊗ₖ a :=
  Matrix.ext fun _ _ => mul_comm _ _
variable [Semiring R]
theorem prodBlock_one_kron [DecidableEq m] (b:Matrix p q R) (i j:m) :
    ((1:Matrix m m R) ⊗ₖ b).prodBlock i j = if i = j then b else 0:= by
  rw [prodBlock_kronecker,one_apply]
  split <;> simp
theorem prodBlock_mul_one_kron [Fintype n] [Fintype q] [DecidableEq n]
    (b:Matrix q r R) (i:m) (j:n) :
    (A * ((1:Matrix n n R) ⊗ₖ b)).prodBlock i j = A.prodBlock i j * b:= by
  rw [prodBlock_mul,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [prodBlock_one_kron]
  · intro _ _ h
    rw [prodBlock_one_kron,if_neg h,Matrix.mul_zero]
theorem prodBlock_one_kron_mul [Fintype m] [Fintype p] [DecidableEq m]
    (b:Matrix r p R) (i:m) (j:n) :
    (((1:Matrix m m R) ⊗ₖ b) * A).prodBlock i j = b * A.prodBlock i j:= by
  rw [prodBlock_mul,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [prodBlock_one_kron]
  · intro _ _ h
    rw [prodBlock_one_kron,if_neg h.symm,Matrix.zero_mul]
theorem sum_kron_prodBlock [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    ∑ i,∑ j,single i j 1 ⊗ₖ A.prodBlock i j = A:= by
  ext
  simp [Matrix.sum_apply,single_apply,ite_mul,ite_and,Finset.sum_ite_irrel]
end Matrix
namespace OAT.MatrixApprox
open Matrix
open Real (log)
variable [NormedField R] {A B:Matrix (m × p) (n × q) R} {a b:ℝ}
theorem Near.prodSwap [Fintype n] [Fintype q] (h:Near a b A B) :
    Near a b A.prodSwap B.prodSwap :=
  h.submatrix _ _
namespace MatSmall
theorem prodSwap (h:MatSmall a A):MatSmall a A.prodSwap :=
  h.submatrix _ _
theorem prodSwap_iff:MatSmall a A.prodSwap ↔ MatSmall a A :=
  ⟨fun h => h.prodSwap,prodSwap⟩
theorem prodBlock (h:MatSmall a A) (i j):MatSmall a (A.prodBlock i j) :=
  h.submatrix _ _
theorem prodBlock_iff:MatSmall a A ↔ ∀ i j,MatSmall a (A.prodBlock i j) :=
  ⟨prodBlock,fun h i j => h i.1 j.1 i.2 j.2⟩
theorem mul_one_kron [Fintype n] [Fintype q] [DecidableEq n]
    {c:Matrix q r R} (h:MatSmall a A) (hc:MatSmall b c) :
    MatSmall (a+b + log (Fintype.card q)) (A * ((1:Matrix n n R) ⊗ₖ c)):= by
  refine prodBlock_iff.mpr fun i j => ?_
  rw [prodBlock_mul_one_kron]
  exact (h.prodBlock i j).mul hc
theorem one_kron_mul [Fintype m] [Fintype p] [DecidableEq m]
    {c:Matrix r p R} (hc:MatSmall b c) (h:MatSmall a A) :
    MatSmall (b+a + log (Fintype.card p)) (((1:Matrix m m R) ⊗ₖ c) * A):= by
  refine prodBlock_iff.mpr fun i j => ?_
  rw [prodBlock_one_kron_mul]
  exact hc.mul (h.prodBlock i j)
theorem mul_kron_one [Fintype n] [Fintype q] [DecidableEq q]
    {c:Matrix n k R} (h:MatSmall a A) (hc:MatSmall b c) :
    MatSmall (a+b + log (Fintype.card n)) (A * (c ⊗ₖ (1:Matrix q q R))):= by
  rw [← prodSwap_iff,prodSwap_mul,prodSwap_kron]
  exact h.prodSwap.mul_one_kron hc
theorem kron_one_mul [Fintype m] [Fintype p] [DecidableEq p]
    {c:Matrix k m R} (hc:MatSmall b c) (h:MatSmall a A) :
    MatSmall (b+a + log (Fintype.card m)) ((c ⊗ₖ (1:Matrix p p R)) * A):= by
  rw [← prodSwap_iff,prodSwap_mul,prodSwap_kron]
  exact hc.one_kron_mul h.prodSwap
end MatSmall
end OAT.MatrixApprox
end
end

-- Curves.Localization.Geometry
section
noncomputable section
open Set Filter Path.Homotopic.Quotient Metric
open scoped Topology
namespace OAT.Curves.Kernel
variable {A:Finset ℂ} {R S X:ℝ}
lemma Geometry.one_le (h:Geometry A R):1 ≤ R:= (by norm_num:(1:ℝ) ≤ 100).trans h.large
lemma Geometry.pos (h:Geometry A R):0 < R:= one_pos.trans_le h.one_le
lemma Geometry.mono (h:Geometry A R) (hrs:R ≤ S):Geometry A S where
  large:= h.large.trans hrs
  card_le:= h.card_le.trans hrs
  norm_le ha:= (h.norm_le ha).trans (by gcongr)
  sep ha hb hab:= le_trans (div_le_div_of_nonneg_left (by norm_num) h.pos hrs) (h.sep ha hb hab)
lemma eventually_geometry (A:Finset ℂ):∀ᶠ R in atTop,Geometry A R:= by
  have h₁:∀ᶠ R in atTop,∀ a ∈ A,‖a‖ ≤ R / 4:= by
    exact A.eventually_all.mpr fun a _ =>
      (eventually_ge_atTop (‖a‖ * 4)).mono fun _ => (le_div_iff₀ (by norm_num)).mpr
  have h₂:∀ᶠ R in atTop,∀ a ∈ A,∀ b ∈ A,a ≠ b→ 4 / R ≤ dist a b:= by
    refine A.eventually_all.mpr fun a _ => A.eventually_all.mpr fun b _ => ?_
    filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (4 / dist a b)]
      with R hR h hab
    exact (div_le_iff₀' hR).mpr ((div_le_iff₀ (dist_pos.mpr hab)).mp h)
  filter_upwards [eventually_ge_atTop 100,eventually_ge_atTop (A.card:ℝ),h₁,h₂]
    with R hR h hc hs
  exact ⟨hR,h,fun {_} => hc _,fun ha => hs _ ha _⟩
lemma Geometry.subset (h:Geometry A R) {B:Finset ℂ} (hBA:B ⊆ A):Geometry B R where
  large:= h.large
  card_le:= (Nat.cast_le.mpr (Finset.card_le_card hBA)).trans h.card_le
  norm_le ha:= h.norm_le (hBA ha)
  sep ha hb:= h.sep (hBA ha) (hBA hb)
lemma overhead_mono (hR:0 ≤ R) (hrs:R ≤ S):overhead R ≤ overhead S :=
  pow_le_pow_left₀ hR hrs _
lemma overhead_ge (hR:1 ≤ R):R ≤ overhead R :=
  le_self_pow₀ hR (by decide)
lemma overhead_pos (hR:0 < R):0 < overhead R :=
  pow_pos hR _
lemma testRadius_pos (R X:ℝ):0 < testRadius R X:= Real.exp_pos _
lemma testRadius_ge (hR:1 ≤ R) (hX:1 ≤ X):R ≤ testRadius R X:= calc
  _ ≤ overhead R:= overhead_ge hR
  _ ≤ overhead R * X:= le_mul_of_one_le_right (overhead_pos (one_pos.trans_le hR)).le hX
  _ ≤ _:= (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
variable {x y z:U A}
@[simp] lemma mem_core:x ∈ core A R ↔ InCore R x:= .rfl
lemma InCore.mono (hx:InCore R x) (hR:0 < R) (hrs:R ≤ S):InCore S x where
  norm_le:= hx.norm_le.trans hrs
  le_dist ha:= (one_div_le_one_div_of_le hR hrs).trans (hx.le_dist ha)
lemma core_mono (hR:0 < R) (hrs:R ≤ S):core A R ⊆ core A S :=
  fun _ hx => InCore.mono hx hR hrs
lemma dist_pos_puncture (x:U A) {a:ℂ} (ha:a ∈ A) :
    0 < dist (x:ℂ) a :=
  dist_pos.mpr fun he => x.prop (he.symm ▸ ha)
lemma mem_U_of_separated (hR:0 < R) {z:ℂ}
    (h:∀ a ∈ A,1 / R ≤ dist z a):z ∈ U A :=
  fun hz => (one_div_pos.mpr hR).not_ge ((h z hz).trans_eq (dist_self _))
lemma image_val_core (A:Finset ℂ) (hR:0 < R) :
    Subtype.val '' core A R = closedBall 0 R ∩ ⋂ a ∈ A,{z | 1 / R ≤ dist z a}:= by
  ext w
  simp only [mem_inter_iff,mem_closedBall_zero_iff,mem_iInter,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨hw.norm_le,fun _ => hw.le_dist⟩
  · rintro ⟨hn,hd⟩
    exact ⟨⟨w,mem_U_of_separated hR hd⟩,⟨hn,fun {_} => hd _⟩,rfl⟩
lemma isCompact_core (A:Finset ℂ) (hR:0 < R) :
    IsCompact (core A R):= by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,image_val_core A hR]
  exact (isCompact_closedBall ..).inter_right
    (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.dist continuous_const))
lemma eventually_subset_core {K:Set (U A)} (hK:IsCompact K) :
    ∀ᶠ R in atTop,K ⊆ core A R:= by
  obtain ⟨B,hB⟩:= hK.bddAbove_image continuous_subtype_val.norm.continuousOn
  have hd:∀ᶠ R in atTop,∀ a ∈ A,∀ y ∈ K,1 / R ≤ dist (y:ℂ) a:= by
    refine A.eventually_all.mpr fun a ha => ?_
    obtain ⟨d,hd,hd'⟩:= hK.exists_forall_le'
      (continuous_subtype_val.dist continuous_const).continuousOn
      (fun y _ => dist_pos_puncture y ha)
    filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (1 / d)] with R hR h y hy
    exact ((div_le_iff₀' hR).mpr ((div_le_iff₀ hd).mp h)).trans (hd' y hy)
  filter_upwards [eventually_ge_atTop B,hd] with R hR hd y hy
  exact ⟨(hB (mem_image_of_mem _ hy)).trans hR,fun ha => hd _ ha y hy⟩
lemma eventually_inCore (x:U A):∀ᶠ R in atTop,InCore R x:= by
  filter_upwards [eventually_subset_core (K:= {x}) isCompact_singleton]
    with R h using h (mem_singleton x)
lemma InCore.ball_subset (hx:InCore R x):ball (x:ℂ) (1 / R) ⊆ U A :=
  fun _ hz h => (hx.le_dist h).not_gt (mem_ball'.mp hz)
lemma InCore.of_near (hx:InCore R x) {d:ℝ} (hxy:dist x y ≤ d)
    (hn:R + d ≤ S) (hd:1 / S + d ≤ 1 / R):InCore S y where
  norm_le:= by
    calc
      _ ≤ ‖(x:ℂ)‖ + dist (x:ℂ) y:= by
        rw [dist_comm,dist_eq_norm]
        exact norm_le_insert' ..
      _ ≤ R + d:= add_le_add hx.norm_le hxy
      _ ≤ _:= hn
  le_dist {a} ha:= by
    have h:= hd.trans (hx.le_dist ha)
    change dist (x:ℂ) y ≤ d at hxy
    linarith [dist_triangle (x:ℂ) y a]
lemma InCore.of_close (hx:InCore R x) (hR:1 ≤ R)
    (hxy:dist x y ≤ 1 / R / 2):InCore (2 * R) y:= by
  apply hx.of_near hxy
  · linarith [one_div_le_one_div_of_le one_pos hR]
  · rw [mul_comm 2,← div_div]; linarith
lemma core_subset_interior (A:Finset ℂ) (hR:0 < R) (hrs:R < S) :
    core A R ⊆ interior (core A S):= by
  intro x hx
  let d:= min (S - R) (1 / R - 1 / S)
  have hd:0 < d:= lt_min (sub_pos.mpr hrs)
    (sub_pos.mpr (one_div_lt_one_div_of_lt hR hrs))
  refine mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (ball_mem_nhds x hd) fun y hy => ?_)
  exact InCore.of_near hx (mem_ball'.mp hy).le
    (le_sub_iff_add_le'.mp (min_le_left ..))
    (le_sub_iff_add_le'.mp (min_le_right ..))
lemma Edge.refl (hx:InCore R x):Edge R x x:= by
  refine ⟨hx,hx,?_,?_⟩ <;> intro _ _ <;> rw [dist_self] <;> positivity
lemma Edge.symm (h:Edge R x y):Edge R y x :=
  ⟨h.target,h.source,
    fun ha => (dist_comm y x).trans_le (h.right ha),
    fun ha => (dist_comm y x).trans_le (h.left ha)⟩
lemma Edge.mono (h:Edge R x y) (hR:0 < R) (hrs:R ≤ S):Edge S x y :=
  ⟨h.source.mono hR hrs,h.target.mono hR hrs,h.left,h.right⟩
lemma Edge.of_dist (hx:InCore R x) (hy:InCore R y)
    (hxy:dist x y ≤ 1 / R / 2):Edge R x y :=
  ⟨hx,hy,
    fun ha => hxy.trans (by gcongr; exact hx.le_dist ha),
    fun ha => hxy.trans (by gcongr; exact hy.le_dist ha)⟩
lemma Edge.of_close (hx:InCore R x) (hR:1 ≤ R)
    (hxy:dist x y ≤ 1 / R / 4):Edge (2 * R) x y:= by
  have hr:= one_pos.trans_le hR
  exact .of_dist (hx.mono hr (by linarith)) (hx.of_close hR (by
      linarith [one_div_pos.mpr hr]))
    (by rw [mul_comm 2,← div_div]; linarith)
lemma isCompact_edges (A:Finset ℂ) (hR:0 < R) :
    IsCompact {p:U A × U A | Edge R p.1 p.2}:= by
  let K:= core A R
  have heq:{p:U A × U A | Edge R p.1 p.2} = K ×ˢ K ∩ ⋂ a ∈ A,
      ({p | dist p.1 p.2 ≤ dist (p.1:ℂ) a / 2} ∩ {p | dist p.1 p.2 ≤ dist (p.2:ℂ) a / 2}):= by
    ext p
    simp only [Set.mem_ofPred_eq,mem_inter_iff,mem_prod,mem_iInter]
    exact ⟨fun h => ⟨⟨h.source,h.target⟩,fun _ ha => ⟨h.left ha,h.right ha⟩⟩,
      fun h => ⟨h.1.1,h.1.2,fun ha => (h.2 _ ha).1,fun ha => (h.2 _ ha).2⟩⟩
  rw [heq]
  refine ((isCompact_core A hR).prod (isCompact_core A hR)).inter_right ?_
  refine isClosed_iInter fun a => isClosed_iInter fun _ => IsClosed.inter ?_ ?_
  all_goals exact isClosed_le (continuous_fst.dist continuous_snd) (by fun_prop)
public def bubble (x:U A):Set ℂ :=
  ⋂ a ∈ A,ball (x:ℂ) (dist (x:ℂ) a)
lemma mem_bubble {t:ℂ} :
    t ∈ bubble x ↔ ∀ a ∈ A,dist (x:ℂ) t < dist (x:ℂ) a:= by
  simp only [bubble,mem_iInter,mem_ball']
lemma isOpen_bubble (x:U A):IsOpen (bubble x) :=
  isOpen_biInter_finset fun _ _ => isOpen_ball
lemma convex_bubble (x:U A):Convex ℝ (bubble x) :=
  convex_iInter fun _ => convex_iInter fun _ => convex_ball ..
lemma self_mem_bubble (x:U A):(x:ℂ) ∈ bubble x :=
  mem_bubble.mpr fun _ ha => (dist_self _).trans_lt (dist_pos_puncture x ha)
lemma bubble_subset (x:U A):bubble x ⊆ U A :=
  fun _ ht ha => lt_irrefl _ (mem_bubble.mp ht _ ha)
lemma Edge.mem_bubble (h:Edge R x y):(y:ℂ) ∈ bubble x :=
  Kernel.mem_bubble.mpr fun _ ha =>
    (h.left ha).trans_lt (half_lt_self (dist_pos_puncture x ha))
lemma Edge.segment_subset (h:Edge R x y) :
    segment ℝ (x:ℂ) y ⊆ U A :=
  ((convex_bubble x).segment_subset (self_mem_bubble x) h.mem_bubble).trans (bubble_subset x)
lemma Edge.direct_trans (h:Edge R x y) (g:Edge S y z) :
    (direct x y).trans (direct y z) = direct x z :=
  Curves.direct_trans (convex_bubble y) (bubble_subset y)
    h.symm.mem_bubble (self_mem_bubble y) g.mem_bubble
lemma Edge.segment_core (h:Edge R x y) {t:U A}
    (ht:(t:ℂ) ∈ segment ℝ (x:ℂ) y):InCore (2 * R) t where
  norm_le:= by
    have hx:= h.source.norm_le
    have ht':‖(t:ℂ)‖ ≤ R :=
      mem_closedBall_zero_iff.mp ((convex_closedBall (0:ℂ) R).segment_subset
        (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr h.target.norm_le) ht)
    linarith [norm_nonneg (x:ℂ)]
  le_dist {a} ha:= by
    have hxt:dist (x:ℂ) t ≤ dist (x:ℂ) a / 2 :=
      mem_closedBall'.mp ((convex_closedBall (x:ℂ) (dist (x:ℂ) a / 2)).segment_subset
        (mem_closedBall_self (by positivity)) (mem_closedBall'.mpr (h.left ha)) ht)
    rw [mul_comm 2,← div_div]
    linarith [dist_triangle (x:ℂ) t a,h.source.le_dist ha]
variable {n m:ℕ} {p:πpath x y}
lemma Short.source (hp:Short R n p):InCore R x:= by
  induction hp with
  | refl hx => exact hx
  | step _ _ ih => exact ih
lemma Short.target (hp:Short R n p):InCore R y:= by
  cases hp with
  | refl hx => exact hx
  | step _ h => exact h.target
lemma Edge.short (h:Edge R x y):Short R 1 (direct x y):= by
  simpa only [refl_trans] using (Short.refl h.source).step h
lemma Short.trans (hp:Short R n p) {q:πpath y z} (hq:Short R m q) :
    Short R (n + m) (p.trans q):= by
  induction hq with
  | refl _ => simpa only [trans_refl,Nat.add_zero] using hp
  | step _ h ih =>
    rw [← trans_assoc,← Nat.add_assoc]
    exact ih.step h
lemma Short.symm (hp:Short R n p):Short R n p.symm:= by
  induction hp with
  | refl hx => exact Short.refl hx
  | step _ h ih =>
    rw [πpath.symm_of_trans,direct_symm,Nat.add_comm]
    exact h.symm.short.trans ih
lemma Short.cast (hp:Short R n p) {x' y':U A}
    (hx:x' = x) (hy:y' = y):Short R n (p.cast hx hy):= by
  subst x' y'
  simpa using hp
lemma Short.mono_length (hp:Short R n p) (hnm:n ≤ m):Short R m p:= by
  induction m,hnm using Nat.le_induction with
  | base => exact hp
  | succ _ _ ih =>
    simpa only [direct_refl,trans_refl] using ih.step (Edge.refl hp.target)
lemma Short.mono_radius (hp:Short R n p) (hR:0 < R) (hrs:R ≤ S):Short S n p:= by
  induction hp with
  | refl hx => exact Short.refl (hx.mono hR hrs)
  | step _ h ih => exact ih.step (h.mono hR hrs)
lemma Short.mono (hp:Short R n p) (hR:0 < R) (hrs:R ≤ S) (hnm:n ≤ m):Short S m p :=
  (hp.mono_length hnm).mono_radius hR hrs
section
variable {B:Finset ℂ}
lemma InCore.inclusion (hx:InCore R x) (hAB:U A ⊆ U B) :
    InCore R (inclusion hAB x) :=
  let h:(B:Set ℂ) ⊆ A:= compl_subset_compl.mp hAB
  ⟨hx.norm_le,fun ha => hx.le_dist (h ha)⟩
lemma Edge.inclusion (h:Edge R x y) (hAB:U A ⊆ U B) :
    Edge R (inclusion hAB x) (inclusion hAB y) :=
  let hh:(B:Set ℂ) ⊆ A:= compl_subset_compl.mp hAB
  ⟨h.source.inclusion hAB,h.target.inclusion hAB,
    fun ha => h.left (hh ha),fun ha => h.right (hh ha)⟩
lemma Short.inclusion (hp:Short R n p) (hAB:U A ⊆ U B) :
    Short R n (p.map (.inclusion hAB)):= by
  induction hp with
  | refl hx => exact Short.refl (hx.inclusion hAB)
  | step _ h ih =>
    rw [πpath.map_trans,direct_inclusion hAB h.segment_subset]
    exact ih.step (h.inclusion hAB)
end
lemma iterate_unit (P:ℕ→ unitInterval→ Prop) (hn:0 < n)
    (h₀:P 0 0)
    (hstep:∀ k < n,∀ a b:unitInterval,a ≤ b→ dist a b ≤ 1 / (n:ℝ) →
        P k a→ P (k + 1) b) :
    P n 1:= by
  have hn':0 < (n:ℝ):= Nat.cast_pos.mpr hn
  let t (k:ℕ) (hk:k ≤ n):unitInterval :=
    ⟨k / (n:ℝ),by positivity,(div_le_one hn').mpr (by exact_mod_cast hk)⟩
  have H (k:ℕ) (hk:k ≤ n):P k (t k hk):= by
    induction k with
    | zero =>
      simpa [t] using h₀
    | succ k ih =>
      have hk':k ≤ n:= Nat.le_of_succ_le hk
      have he:(t k hk':ℝ) ≤ t (k + 1) hk :=
        show (k:ℝ) / n ≤ ((k + 1:ℕ):ℝ) / n by gcongr; exact Nat.le_succ _
      refine hstep _ hk _ _ he ?_ (ih hk')
      rw [Subtype.dist_eq,Real.dist_eq,abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr he)]
      dsimp [t]
      rw [← sub_div]
      simp
  simpa [t,hn'.ne'] using H n le_rfl
lemma short_of_motion {γ:Path x y} (hn:0 < n)
    (h:∀ s t:unitInterval,dist s t ≤ 1 / (n:ℝ)→ Edge R (γ s) (γ t)) :
    Short R n (mk γ):= by
  have H:Short R n (mk (γ.subpath 0 1)):= by
    refine iterate_unit (fun k t => Short R k (mk (γ.subpath 0 t))) hn ?_ ?_
    · rw [γ.subpath_self,mk_refl]
      exact Short.refl (h 0 0 (by rw [dist_self]; positivity)).source
    · intro k _ s t hst hd hk
      have heq:mk (γ.subpath s t) = direct (γ s) (γ t):= by
        refine eq_direct (convex_bubble (γ s)) (bubble_subset _) ?_
        intro b
        obtain ⟨u,hu,hu'⟩:= (γ.range_subpath_of_le s t hst).le (mem_range_self b)
        have hd':dist s u ≤ dist s t:= by
          rw [Subtype.dist_eq,Subtype.dist_eq]
          exact Real.dist_le_of_mem_uIcc left_mem_uIcc (Icc_subset_uIcc hu)
        rw [← hu']
        exact (h s u (hd'.trans hd)).mem_bubble
      have heq':mk ((γ.subpath 0 s).trans (γ.subpath s t)) = mk (γ.subpath 0 t) :=
        eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩
      rw [← heq',mk_trans,heq]
      exact hk.step (h s t hd)
  rw [γ.subpath_zero_one,mk_cast] at H
  simpa using H.cast γ.source.symm γ.target.symm
lemma exists_short_of_inCore {γ:Path x y} (hR:0 < R)
    (h:∀ t,InCore R (γ t)):∃ n,Short R n (mk γ):= by
  obtain ⟨δ,hδ,hcont⟩:= Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous γ.continuous) (1 / R / 2) (by positivity)
  obtain ⟨n,hn⟩:= exists_nat_one_div_lt hδ
  refine ⟨n + 1,short_of_motion (by omega) ?_⟩
  intro s t hst
  exact .of_dist (h s) (h t) (hcont (hst.trans_lt (by simpa using hn))).le
lemma exists_short (p:πpath x y) :
    ∃ R,Geometry A R ∧ ∃ n,Short R n p:= by
  induction p using πpath.ind with
  | mk γ =>
    obtain ⟨R,hR,h⟩:= ((eventually_geometry A).and
      (eventually_subset_core (isCompact_range γ.continuous))).exists
    exact ⟨R,hR,exists_short_of_inCore hR.pos fun t => h (mem_range_self t)⟩
lemma eventually_short (p:πpath x y) :
    ∀ᶠ R in atTop,Short R ⌈R⌉₊ p:= by
  obtain ⟨S,hS,n,h⟩:= exists_short p
  filter_upwards [eventually_ge_atTop S,eventually_ge_atTop (n:ℝ)] with R hrs hn
  exact h.mono hS.pos hrs (Nat.cast_le.mp (hn.trans (Nat.le_ceil R)))
lemma eventually_short_nat (p:πpath x y) :
    ∀ᶠ n:ℕ in atTop,Short n n p:= by
  simpa using (tendsto_natCast_atTop_atTop (R:= ℝ)).eventually (eventually_short p)
end OAT.Curves.Kernel
end
end

-- Curves.Localization.Poly
section
noncomputable section
open Set
namespace OAT.Curves.Kernel
variable {M N T ι:Type*} {n m:ℕ}
namespace Poly
section
variable [AddCommGroup M] [Module ℂ M] {P Q:ℂ→ M}
variable [AddCommGroup N] [Module ℂ N]
variable [AddCommGroup T] [Module ℂ T]
lemma congr (hP:Poly n P) (h:∀ z,P z = Q z):Poly n Q :=
  funext h ▸ hP
lemma zero:Poly n (fun _ => (0:M)) :=
  ⟨fun _ => 0,by simp⟩
lemma add (hP:Poly n P) (hQ:Poly n Q) :
    Poly n (fun z => P z + Q z):= by
  obtain ⟨f,hf⟩:= hP
  obtain ⟨g,hg⟩:= hQ
  exact ⟨fun i => f i + g i,by simp_rw [hf,hg,smul_add,Finset.sum_add_distrib]; simp⟩
lemma map (hP:Poly n P) (f:M →ₗ[ℂ] N) :
    Poly n (fun z => f (P z)):= by
  obtain ⟨g,hg⟩:= hP
  exact ⟨fun i => f (g i),by simp [hg]⟩
lemma neg (hP:Poly n P):Poly n (fun z => -P z) :=
  hP.map (-LinearMap.id)
lemma sub (hP:Poly n P) (hQ:Poly n Q) :
    Poly n (fun z => P z - Q z):= by
  simpa only [sub_eq_add_neg] using hP.add hQ.neg
lemma const_smul (a:ℂ) (hP:Poly n P):Poly n (fun z => a • P z) :=
  hP.map (a • LinearMap.id)
lemma smul_const {p:ℂ→ ℂ} (hp:Poly n p) (x:M) :
    Poly n (fun z => p z • x) :=
  hp.map (LinearMap.id.smulRight x)
lemma sum (s:Finset ι) {P:ι→ ℂ→ M}
    (h:∀ i ∈ s,Poly n (P i)):Poly n (fun z => ∑ i ∈ s,P i z):= by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (n:= n) (M:= M))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h _ (Finset.mem_insert_self ..)) (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))
lemma monomial {i:ℕ} (hi:i ≤ n) (x:M) :
    Poly n (fun z => z ^ i • x) :=
  ⟨fun j => if j = i then x else 0,by simp [smul_ite,hi]⟩
lemma const (x:M):Poly n (fun _ => x):= by
  simpa using monomial (Nat.zero_le n) x
lemma zero_iff (P:ℂ→ M):Poly 0 P ↔ ∃ x,P = fun _ => x:= by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨f 0,funext (by simpa using hf)⟩
  · rintro ⟨x,rfl⟩; exact const x
lemma pow_id (n:ℕ):Poly n (fun z => z ^ n):= by
  simpa using monomial (le_refl n) (1:ℂ)
protected lemma id:Poly 1 (fun z => z):= by simpa using pow_id 1
lemma mono (hP:Poly n P) (hn:n ≤ m):Poly m P:= by
  obtain ⟨f,hf⟩:= hP
  exact (sum _ (fun i hi =>
    monomial ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hn) (f i))).congr
    (fun z => (hf z).symm)
lemma bilinear {Q:ℂ→ N} (hP:Poly n P) (hQ:Poly m Q)
    (b:M →ₗ[ℂ] N →ₗ[ℂ] T) :
    Poly (n + m) (fun z => b (P z) (Q z)):= by
  obtain ⟨f,hf⟩:= hP
  obtain ⟨g,hg⟩:= hQ
  simp only [hf,hg,map_sum,LinearMap.sum_apply]
  refine sum _ fun j hj => sum _ fun i hi => ?_
  rw [Finset.mem_range,Nat.lt_succ_iff] at hi hj
  exact (monomial (Nat.add_le_add hi hj) (b (f i) (g j))).congr (by
    intro z; simp [pow_add,mul_smul]; exact smul_comm _ _ _)
lemma smul {p:ℂ→ ℂ} (hp:Poly n p) (hP:Poly m P) :
    Poly (n + m) (fun z => p z • P z) :=
  hp.bilinear hP (LinearMap.lsmul ℂ M)
end
section
variable [Ring M] [Algebra ℂ M] {P Q:ℂ→ M}
lemma mul (hP:Poly n P) (hQ:Poly m Q) :
    Poly (n + m) (fun z => P z * Q z) :=
  hP.bilinear hQ (LinearMap.mul ℂ M)
lemma const_mul (a:M) (hP:Poly n P) :
    Poly n (fun z => a * P z) :=
  hP.map (LinearMap.mul ℂ M a)
lemma mul_const (hP:Poly n P) (a:M) :
    Poly n (fun z => P z * a) :=
  hP.map ((LinearMap.mul ℂ M).flip a)
lemma pow (hP:Poly n P) (k:ℕ) :
    Poly (n * k) (fun z => P z ^ k):= by
  induction k with
  | zero => simp only [pow_zero]; exact const _
  | succ k ih => simp only [pow_succ,Nat.mul_succ]; exact ih.mul hP
end
section
variable [AddCommGroup M] [Module ℂ M] {P:ℂ→ M}
lemma comp {p:ℂ→ ℂ} (hP:Poly n P) (hp:Poly m p) :
    Poly (n * m) (fun z => P (p z)):= by
  obtain ⟨f,hf⟩:= hP
  simp only [hf]
  refine sum _ fun i hi => ((hp.pow i).smul_const (f i)).mono ?_
  rw [Finset.mem_range,Nat.lt_succ_iff] at hi
  rw [Nat.mul_comm n]
  gcongr
lemma comp_linear {p:ℂ→ ℂ} (hP:Poly n P) (hp:Poly 1 p) :
    Poly n (fun z => P (p z)):= by
  simpa using hP.comp hp
lemma split (hP:Poly (n + 1) P) :
    ∃ Q,Poly n Q ∧ ∀ z:ℂ,z • Q z = P z - P 0:= by
  obtain ⟨f,hf⟩:= hP
  let Q (z:ℂ):= ∑ i ∈ Finset.range (n + 1),z ^ i • f (i + 1)
  have hd (z):P z = z • Q z + f 0:= by
    rw [hf,Finset.sum_range_succ']
    simp [Q,pow_succ',Finset.smul_sum,mul_smul]
  exact ⟨Q,⟨_,fun _ => rfl⟩,by simp [hd]⟩
lemma divide (hP:Poly n P) (a:ℂ) :
    ∃ Q,Poly (n - 1) Q ∧ ∀ z,(z - a) • Q z = P z - P a:= by
  obtain ⟨Q,hQ,h⟩:= ((hP.comp_linear (Poly.id.add (const a))).mono
    (show n ≤ n - 1 + 1 by omega)).split
  exact ⟨_,hQ.comp_linear (Poly.id.sub (const a)),fun z => by simpa using h (z - a)⟩
end
open Polynomial
section
variable [Ring M] [Algebra ℂ M]
lemma eval_alg (p:M[X]) (hp:p.natDegree ≤ n) :
    Poly n (fun z => p.eval (algebraMap ℂ M z)):= by
  refine ⟨p.coeff,fun z => ?_⟩
  dsimp only
  rw [eval_eq_sum_range' (Nat.lt_succ_iff.mpr hp)]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def,Algebra.commutes,map_pow]
lemma iff_eval_alg {P:ℂ→ M} :
    Poly n P ↔ ∃ p:M[X],p.natDegree ≤ n ∧ ∀ z,P z = p.eval (algebraMap ℂ M z):= by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨∑ i ∈ Finset.range (n + 1),Polynomial.monomial i (f i),
      natDegree_sum_le_of_forall_le _ _ ?_,?_⟩
    · exact fun i hi =>
        (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    · intro z
      rw [hf,eval_finsetSum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [eval_monomial,Algebra.smul_def,Algebra.commutes,map_pow]
  · rintro ⟨p,hp,h⟩
    exact (eval_alg p hp).congr (fun z => (h z).symm)
end
lemma eval (p:ℂ[X]) (hp:p.natDegree ≤ n):Poly n (fun z => p.eval z) :=
  eval_alg p hp
lemma iff_eval {P:ℂ→ ℂ} :
    Poly n P ↔ ∃ p:ℂ[X],p.natDegree ≤ n ∧ ∀ z,P z = p.eval z :=
  iff_eval_alg
section
variable [AddCommGroup M] [Module ℂ M]
variable [AddCommGroup N] [Module ℂ N]
variable {F:ι→ Type*} [∀ i,AddCommGroup (F i)] [∀ i,Module ℂ (F i)]
lemma map_iff (f:M →ₗ[ℂ] N) (hf:Function.Injective f) (P:ℂ→ M) :
    Poly n (fun z => f (P z)) ↔ Poly n P:= by
  obtain ⟨g,hg⟩:= f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact ⟨fun h => (h.map g).congr (fun z => DFunLike.congr_fun hg (P z)),fun h => h.map f⟩
lemma pi_iff {P:ℂ→ ∀ i,F i} :
    Poly n P ↔ ∀ i,Poly n (fun z => P z i):= by
  refine ⟨fun h i => h.map (LinearMap.proj i),fun h => ?_⟩
  choose f hf using h
  refine ⟨fun k i => f i k,fun z => funext fun i => ?_⟩
  simpa using hf i z
lemma separating_iff (f:∀ i,M →ₗ[ℂ] F i)
    (hf:∀ x y,(∀ i,f i x = f i y)→ x = y) {P:ℂ→ M} :
    Poly n P ↔ ∀ i,Poly n (fun z => f i (P z)):= by
  rw [← map_iff (LinearMap.pi f) (fun x y h => hf x y (congrFun h)),pi_iff]
  rfl
lemma basis_iff (b:Module.Basis ι ℂ M) {P:ℂ→ M} :
    Poly n P ↔ ∀ i,∃ p:ℂ[X],p.natDegree ≤ n ∧
      ∀ z,b.repr (P z) i = p.eval z:= by
  rw [separating_iff b.coord (fun _ _ h => b.repr.injective (Finsupp.ext h))]
  exact forall_congr' fun _ => iff_eval
lemma matrix_iff {κ:Type*} {P:ℂ→ Matrix ι κ M} :
    Poly n P ↔ ∀ i j,Poly n (fun z => P z i j):= by
  refine (separating_iff
    (fun a:ι × κ => Matrix.entryLinearMap ℂ M a.1 a.2)
    (fun _ _ h => Matrix.ext fun i j => h (i,j))).trans ?_
  exact Prod.forall
lemma entry {κ:Type*} {P:ℂ→ Matrix ι κ M}
    (hp:Poly n P) (i j):Poly n (fun z => P z i j) :=
  matrix_iff.mp hp i j
end
section
variable [NormedAddCommGroup M] [NormedSpace ℂ M] {P:ℂ→ M}
lemma mapCLM [NormedAddCommGroup N] [NormedSpace ℂ N] (hP:Poly n P)
    (f:M →L[ℂ] N):Poly n (fun z => f (P z)) :=
  hP.map f.toLinearMap
lemma analyticAt (hP:Poly n P) (z:ℂ):AnalyticAt ℂ P z:= by
  obtain ⟨f,hf⟩:= hP
  rw [funext hf]
  exact Finset.analyticAt_fun_sum _ (fun _ _ => (analyticAt_id.pow _).smul analyticAt_const)
lemma analyticOnNhd (hP:Poly n P) (s:Set ℂ) :
    AnalyticOnNhd ℂ P s :=
  fun z _ => hP.analyticAt z
lemma differentiable (hP:Poly n P):Differentiable ℂ P :=
  fun z => (hP.analyticAt z).differentiableAt
lemma continuous (hP:Poly n P):Continuous P :=
  hP.differentiable.continuous
protected lemma deriv (hP:Poly n P):Poly (n - 1) (deriv P):= by
  obtain ⟨f,hf⟩:= hP
  have h (z):deriv P z =
      ∑ i ∈ Finset.range (n + 1),(↑i * z ^ (i - 1)) • f i:= by
    rw [funext hf]
    exact (HasDerivAt.fun_sum (fun i _ => (hasDerivAt_pow i z).smul_const (f i))).deriv
  rw [funext h]
  refine sum _ fun i hi => ?_
  exact (((pow_id _).mono (Nat.sub_le_sub_right
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) 1)).const_mul _).smul_const _
protected lemma iteratedDeriv (hP:Poly n P) (m:ℕ) :
    Poly (n - m) (iteratedDeriv m P):= by
  induction m with
  | zero => simpa
  | succ m ih => simpa only [iteratedDeriv_succ,Nat.sub_sub] using ih.deriv
lemma iteratedDeriv_eq_zero (hP:Poly n P) (hm:n < m) :
    iteratedDeriv m P = 0:= by
  cases m with
  | zero => omega
  | succ m =>
    have h:= hP.iteratedDeriv m
    rw [Nat.sub_eq_zero_of_le (by omega),zero_iff] at h
    obtain ⟨x,hx⟩:= h
    rw [iteratedDeriv_succ,hx]
    ext z; simp
open Metric
lemma of_growth_exterior [CompleteSpace M] (hP:Differentiable ℂ P)
    {R C:ℝ} (h:∀ z,R ≤ ‖z‖→ ‖P z‖ ≤ C * ‖z‖ ^ n) :
    Poly n P:= by
  induction n generalizing P R C with
  | zero =>
    obtain ⟨B,hB⟩:= (isCompact_closedBall (0:ℂ) R).bddAbove_image hP.continuous.norm.continuousOn
    have hb (z):‖P z‖ ≤ max C B:= by
      rcases le_total R ‖z‖ with hz | hz
      · exact le_max_of_le_left (by simpa using h z hz)
      · exact le_max_of_le_right (hB ⟨z,mem_closedBall_zero_iff.mpr hz,rfl⟩)
    rw [zero_iff]
    exact hP.exists_eq_const_of_bounded
      ((isBounded_closedBall (x:= (0:M))).subset
        (range_subset_iff.mpr fun z => mem_closedBall_zero_iff.mpr (hb z)))
  | succ n ih =>
    let Q:= dslope P 0
    have hQ:Differentiable ℂ Q :=
      differentiableOn_univ.mp
        ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hP.differentiableOn)
    have he (z):z • Q z = P z - P 0:= by simpa using sub_smul_dslope P 0 z
    have hp:Poly n Q:= by
      refine ih hQ (R:= max R 1) (C:= C + ‖P 0‖) ?_
      intro z hz
      obtain ⟨hz,hz'⟩:= max_le_iff.mp hz
      apply le_of_mul_le_mul_left _ (one_pos.trans_le hz')
      rw [← norm_smul,he,mul_left_comm,← pow_succ',add_mul]
      exact (norm_sub_le ..).trans (add_le_add (h z hz)
        (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hz')))
    rw [Nat.add_comm]
    exact ((Poly.id.smul hp).add (const (P 0))).congr fun z => by rw [he,sub_add_cancel]
lemma of_growth [CompleteSpace M] (hP:Differentiable ℂ P)
    {C:ℝ} (h:∀ z,‖P z‖ ≤ C * (1 + ‖z‖) ^ n) :
    Poly n P :=
  let hC:0 ≤ C:= by simpa using (norm_nonneg _).trans (h 0)
  of_growth_exterior hP (R:= 1) (C:= C * 2 ^ n) fun z hz =>
    (h z).trans (by rw [mul_assoc,← mul_pow]; gcongr; linarith)
lemma growth (hP:Poly n P) :
    ∃ C:ℝ,∀ z,‖P z‖ ≤ C * (1 + ‖z‖) ^ n:= by
  obtain ⟨f,hf⟩:= hP
  refine ⟨∑ i ∈ Finset.range (n + 1),‖f i‖,fun z => ?_⟩
  rw [hf,Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_smul,norm_pow,mul_comm]
  gcongr
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
end
section
variable [AddCommGroup M] [Module ℂ M]
lemma iff_fin {P:ℂ→ M} :
    Poly n P ↔ ∃ f:Fin (n + 1)→ M,∀ z,P z = ∑ i,z ^ i.val • f i:= by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨fun i => f i,fun z => (hf z).trans
      (Fin.sum_univ_eq_sum_range (fun i => z ^ i • f i) (n + 1)).symm⟩
  · rintro ⟨f,hf⟩
    rw [funext hf]
    exact sum _ fun i _ => monomial (Nat.lt_succ_iff.mp i.isLt) (f i)
private def synth (n:ℕ) (g:ι→ ℂ):(Fin (n + 1)→ M) →ₗ[ℂ] (ι→ M) where
  toFun f i:= ∑ j,(g i) ^ j.val • f j
  map_add' f f':= by ext; simp [smul_add,Finset.sum_add_distrib]
  map_smul' c f:= by
    ext i
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
variable (M) in
public def space (n:ℕ) (g:ι→ ℂ):Submodule ℂ (ι→ M) :=
  (synth n g).range
public instance [FiniteDimensional ℂ M] (n:ℕ) (g:ι→ ℂ) :
    FiniteDimensional ℂ (space M n g):= by
  unfold space; infer_instance
lemma mem_space {g:ι→ ℂ} {q:ι→ M} :
    q ∈ space M n g ↔ ∃ P,Poly n P ∧ ∀ i,P (g i) = q i:= by
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨fun z => ∑ j,z ^ j.val • f j,iff_fin.mpr ⟨f,fun _ => rfl⟩,fun _ => rfl⟩
  · rintro ⟨P,hp,h⟩
    obtain ⟨f,hf⟩:= iff_fin.mp hp
    exact ⟨f,funext fun i => (hf (g i)).symm.trans (h i)⟩
end
section
variable [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
lemma closed_space (n:ℕ) (g:ι→ ℂ) :
    IsClosed (space M n g:Set (ι→ M)) :=
  (space M n g).closed_of_finiteDimensional
lemma continuous_eval_space [TopologicalSpace ι] (n:ℕ) {g:ι→ ℂ} (hg:Continuous g) :
    Continuous (fun p:space M n g × ι => p.1.val p.2):= by
  let L:(Fin (n + 1)→ M) →ₗ[ℂ] space M n g:= (synth n g).rangeRestrict
  obtain ⟨F,hF⟩:= L.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  have he (q:space M n g) (i) :
      q.val i = ∑ j,g i ^ j.val • F q j :=
    congrArg (fun p:space M n g => p.val i) (DFunLike.congr_fun hF q).symm
  simp_rw [he]
  exact continuous_finsetSum _ (fun j _ =>
    ((hg.comp continuous_snd).pow _).smul
      ((continuous_apply j).comp (F.continuous_of_finiteDimensional.comp continuous_fst)))
end
end Poly
lemma seminorm_sum_le [AddCommGroup M] [Module ℂ M] (p:Seminorm ℂ M)
    (s:Finset ι) (f:ι→ M) :
    p (∑ i ∈ s,f i) ≤ ∑ i ∈ s,p (f i):= by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert _ _ hi hs =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (map_add_le_add p _ _).trans (by gcongr)
section
variable [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
lemma continuous_seminorm (p:Seminorm ℂ M):Continuous p:= by
  let b:= Module.finBasis ℂ M
  let g x:= ∑ i,‖b.coord i x‖ * p (b i)
  have hg:Continuous g:= continuous_finsetSum _ fun i _ =>
    ((b.coord i).continuous_of_finiteDimensional.norm).mul continuous_const
  have he:g 0 = 0:= by simp [g]
  refine Seminorm.continuous_of_continuousAt_zero ?_
  rw [ContinuousAt,map_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (he ▸ hg.tendsto 0) (apply_nonneg p) (fun x => calc
      p x = p (∑ i,b.repr x i • b i):= congrArg p (b.sum_repr x).symm
      _ ≤ _:= (seminorm_sum_le p _ _).trans_eq
        (Finset.sum_congr rfl fun _ _ => map_smul_eq_mul ..))
lemma lower_seminorm {p:Seminorm ℂ M} (hp:∀ x,p x = 0→ x = 0) :
    ∃ c:ℝ,0 < c ∧ ∀ x,c * ‖x‖ ≤ p x:= by
  let:= FiniteDimensional.proper ℂ M
  have hpos (x:M) (hx:x ∈ Metric.sphere 0 1):0 < p x :=
    (apply_nonneg p x).lt_of_ne' (fun h => by simp [hp x h] at hx)
  obtain ⟨c,hc,h⟩:= (isCompact_sphere _ _).exists_forall_le'
    (continuous_seminorm p).continuousOn hpos
  refine ⟨c,hc,fun x => ?_⟩
  by_cases hx:x = 0
  · simp [hx]
  have hx':= norm_pos_iff.mpr hx
  have h':= h ((‖x‖:ℂ)⁻¹ • x) (by simp [norm_smul,hx'.ne'])
  rw [map_smul_eq_mul,norm_inv,Complex.norm_of_nonneg hx'.le] at h'
  exact (le_inv_mul_iff₀' hx').mp h'
lemma compact_seminorm {p:Seminorm ℂ M} (hp:∀ x,p x = 0→ x = 0) (B:ℝ) :
    IsCompact {x | p x ≤ B}:= by
  let:= FiniteDimensional.proper ℂ M
  obtain ⟨c,hc,h⟩:= lower_seminorm hp
  exact (isCompact_closedBall 0 (B / c)).of_isClosed_subset
    (isClosed_le (continuous_seminorm p) continuous_const) fun x hx =>
      mem_closedBall_zero_iff.mpr ((le_div_iff₀' hc).mpr ((h x).trans hx))
end
namespace Extends
variable {A:Finset ℂ} {K K':Set (U A)} {B B':ℝ}
section
variable [AddCommGroup M] [Module ℂ M]
lemma mono {p:U A→ Seminorm ℂ M} (h:Extends K p n B)
    (hK:K' ⊆ K) (hn:n ≤ m) (hB:B ≤ B') :
    Extends K' p m B' where
  sep hy:= h.sep (hK hy)
  poly hy x :=
    let ⟨P,hp,he,hz⟩:= h.poly (hK hy) x
    ⟨P,hp.mono hn,he,fun z hz' =>
      (hz z (hK hz')).trans (mul_le_mul_of_nonneg_right hB (apply_nonneg _ _))⟩
lemma of_direct_bound {p:U A→ Seminorm ℂ M}
    (hsep:∀ y ∈ K,∀ x,p y x = 0→ x = 0)
    (h:∀ y ∈ K,∀ z ∈ K,∀ x,p z x ≤ B * p y x) :
    Extends K p n B where
  sep:= hsep _
  poly hy x:= ⟨_,Poly.const x,rfl,fun z hz => h _ hy z hz x⟩
lemma const {p:Seminorm ℂ M} (hp:∀ x,p x = 0→ x = 0) (hB:1 ≤ B) :
    Extends K (fun _ => p) n B :=
  of_direct_bound (fun _ _ => hp) fun _ _ _ _ x =>
    le_mul_of_one_le_left (apply_nonneg p x) hB
end
variable [NormedAddCommGroup M] [NormedSpace ℂ M]
lemma norm (hB:1 ≤ B) :
    Extends K (fun _ => normSeminorm ℂ M) n B :=
  const (fun x (hx:‖x‖ = 0) => norm_eq_zero.mp hx) hB
lemma uniform [FiniteDimensional ℂ M] {p:U A→ Seminorm ℂ M}
    (h:Extends K p n B) (hK:IsCompact K) :
    ∃ D:ℝ,0 < D ∧ ∀ y ∈ K,∀ x,‖x‖ ≤ D * p y x:= by
  let:= isCompact_iff_compactSpace.mp hK
  let g:K→ ℂ:= fun y => y.val
  have hg:Continuous g:= continuous_subtype_val.comp continuous_subtype_val
  let S:= Poly.space M n g
  let T:= {q:K→ M | ∀ y,p y.val (q y) ≤ B}
  have hT:IsCompact T :=
    isCompact_pi_infinite fun y => compact_seminorm (h.sep y.prop) B
  have hST:IsCompact ((Subtype.val:S→ K→ M) ⁻¹' T) :=
    (Poly.closed_space _ _).isClosedEmbedding_subtypeVal.isCompact_preimage hT
  obtain ⟨D,hD⟩:= (hST.prod isCompact_univ).bddAbove_image
    (Poly.continuous_eval_space n hg).norm.continuousOn
  have hu (y) (hy:y ∈ K) (x:M) (hx:p y x = 1):‖x‖ ≤ D:= by
    obtain ⟨P,hp,he,hP⟩:= h.poly hy x
    let q:S:= ⟨_,Poly.mem_space.mpr ⟨P,hp,fun _ => rfl⟩⟩
    have hq:q.val ∈ T:= fun z => (hP z z.prop).trans_eq (by rw [hx,mul_one])
    exact hD ⟨(q,⟨y,hy⟩),⟨hq,trivial⟩,congrArg (‖·‖) he⟩
  refine ⟨max D 1,lt_max_of_lt_right one_pos,fun y hy x => ?_⟩
  rcases (apply_nonneg (p y) x).eq_or_lt with hx | hx
  · simp [h.sep hy x hx.symm]
  have h':= hu y hy ((p y x:ℂ)⁻¹ • x) (by
    rw [map_smul_eq_mul,norm_inv,Complex.norm_of_nonneg hx.le,inv_mul_cancel₀ hx.ne'])
  rw [norm_smul,norm_inv,Complex.norm_of_nonneg hx.le] at h'
  exact (inv_mul_le_iff₀' hx).mp (h'.trans (le_max_left ..))
end Extends
public def PolyApprox [AddCommGroup M] [Module ℂ M]
    (n:ℕ) (g:ι→ ℂ) (p:ι→ Seminorm ℂ M) (d:ι→ ℝ) (q:ι→ M):Prop :=
  ∃ P,Poly n P ∧ ∀ i,p i (q i - P (g i)) ≤ d i
namespace PolyApprox
section
variable [AddCommGroup M] [Module ℂ M]
variable {g:ι→ ℂ} {p:ι→ Seminorm ℂ M}
variable {d d':ι→ ℝ} {q q':ι→ M}
lemma mono (h:PolyApprox n g p d q) (hn:n ≤ m) (hd:d ≤ d') :
    PolyApprox m g p d' q :=
  let ⟨P,hp,hq⟩:= h
  ⟨P,hp.mono hn,fun i => (hq i).trans (hd i)⟩
lemma zero:PolyApprox n g p (fun _ => 0) (fun _ => 0) :=
  ⟨_,Poly.zero,fun _ => by simp⟩
lemma neg (h:PolyApprox n g p d q) :
    PolyApprox n g p d (fun i => -q i):= by
  obtain ⟨P,hp,hq⟩:= h
  refine ⟨_,hp.neg,fun i => ?_⟩
  dsimp only
  rw [← neg_sub',map_neg_eq_map]
  exact hq i
lemma add (h:PolyApprox n g p d q) (h':PolyApprox n g p d' q') :
    PolyApprox n g p (fun i => d i + d' i) (fun i => q i + q' i):= by
  obtain ⟨P,hp,hq⟩:= h
  obtain ⟨P',hp',hq'⟩:= h'
  refine ⟨_,hp.add hp',fun i => ?_⟩
  dsimp only
  rw [add_sub_add_comm]
  exact (map_add_le_add ..).trans (add_le_add (hq i) (hq' i))
lemma sub (h:PolyApprox n g p d q) (h':PolyApprox n g p d' q') :
    PolyApprox n g p (fun i => d i + d' i) (fun i => q i - q' i):= by
  simpa only [sub_eq_add_neg] using h.add h'.neg
lemma smul (c:ℂ) (h:PolyApprox n g p d q) :
    PolyApprox n g p (fun i => ‖c‖ * d i) (fun i => c • q i):= by
  obtain ⟨P,hp,hq⟩:= h
  refine ⟨_,hp.const_smul c,fun i => ?_⟩
  dsimp only
  rw [← smul_sub,map_smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hq i) (norm_nonneg _)
lemma sum {κ:Type*} (s:Finset κ) {d:κ→ ι→ ℝ} {q:κ→ ι→ M}
    (h:∀ k ∈ s,PolyApprox n g p (d k) (q k)) :
    PolyApprox n g p (fun i => ∑ k ∈ s,d k i) (fun i => ∑ k ∈ s,q k i):= by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self ..)).add
      (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))
lemma convex [Module ℝ M] [IsScalarTower ℝ ℂ M]
    (n) (g:ι→ ℂ) (p:ι→ Seminorm ℂ M) (d) :
    Convex ℝ {q | PolyApprox n g p d q}:= by
  intro q hq q' hq' a b ha hb hab
  have h:= (smul (a:ℂ) (show PolyApprox n g p d q from hq)).add (smul (b:ℂ) hq')
  have he (r:ℝ) (x:M):(r:ℂ) • x = r • x:= IsScalarTower.algebraMap_smul ℂ r x
  simp only [Complex.norm_of_nonneg ha,Complex.norm_of_nonneg hb,he,
    ← add_mul,hab,one_mul] at h
  exact h
end
open scoped Pointwise in
lemma isClosed [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
    (n) (g:ι→ ℂ) {p:ι→ Seminorm ℂ M}
    (hp:∀ i x,p i x = 0→ x = 0) (d) :
    IsClosed {q | PolyApprox n g p d q}:= by
  let T:= {q:ι→ M | ∀ i,p i (q i) ≤ d i}
  have hT:IsCompact T:= isCompact_pi_infinite fun i => compact_seminorm (hp i) _
  have he:{q | PolyApprox n g p d q} = T + (Poly.space M n g:Set (ι→ M)):= by
    ext q
    constructor
    · rintro ⟨P,hP,h⟩
      let f (i):= P (g i)
      exact ⟨q - f,h,f,Poly.mem_space.mpr ⟨P,hP,fun _ => rfl⟩,sub_add_cancel ..⟩
    · rintro ⟨e,he,f,hf,rfl⟩
      obtain ⟨P,hP,h⟩:= Poly.mem_space.mp hf
      exact ⟨P,hP,fun i => by simpa [h] using he i⟩
  rw [he]
  exact (Poly.closed_space n g).add_left_of_isCompact hT
end PolyApprox
end OAT.Curves.Kernel
end
end

-- Geo.An.Eval
section
section
noncomputable section
open CategoryTheory Topology Filter OAT.Analytic
namespace AlgebraicGeometry
variable {X Y S:Scheme.{0}} {R:Type} [CommRing R] {k:Reg}
    {T:Type*} [TopologicalSpace T] [Plots T] {t:T}
namespace Sp
theorem complex_support_mem (x:(Sp R).pt ℂ) (r:R) :
    x.support ∈ PrimeSpectrum.basicOpen r ↔ x.toRingHom r ≠ 0:= by
  rw [← pt_toRingHom x,toRingHom_pt]
  change (¬¬IsUnit (x.toRingHom r)) ↔ _
  simp
theorem continuous_support :
    Continuous (fun x:(Sp R).pt ℂ => x.support):= by
  apply PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr
  rintro _ ⟨r,rfl⟩
  have e:((fun x:(Sp R).pt ℂ => x.support) ⁻¹' (PrimeSpectrum.basicOpen r:Set (PrimeSpectrum _)))
      = {x | x.toRingHom r ≠ 0}:= Set.ext fun x => complex_support_mem x r
  erw [e]
  exact isOpen_ne_fun (continuous_toRingHom_apply R r) continuous_const
end Sp
theorem Scheme.pt.continuous_support :
    Continuous (fun x:X.pt ℂ => x.support):= by
  apply continuous_def.mpr
  intro U hU
  apply isOpen_complex_iff.mpr
  intro R _ g
  exact hU.preimage (g.continuous.comp Sp.continuous_support)
namespace Sp
private lemma exists_fraction (x:Sp R) (a:(Sp R).Os x) :
    ∃ r s:R,IsUnit (raw s x) ∧ a * raw s x = raw r x:= by
  let p:PrimeSpectrum R:= x
  let B:= (Spec.structureSheaf R).presheaf.stalk p
  have h (r):raw r x = algebraMap R B r:= raw_eq_germ r x
  obtain ⟨⟨r,s⟩,e⟩:= IsLocalization.surj p.asIdeal.primeCompl (show B from a)
  refine ⟨r,s,?_,?_⟩
  · rw [h]
    exact IsLocalization.map_units B s
  · rw [h,h]
    exact e
theorem regAt_eval {x:(Sp R).pt ℂ} {f:(Sp R).Raw}
    (h:(Sp R).RegAt x.support f) :
    OAT.Analytic.RegAt k (fun y => y.eval f) x:= by
  obtain ⟨r,s,u,e⟩:= exists_fraction _ (f x.support)
  have hs:x.toRingHom s ≠ 0:= by
    rw [← eval_raw]
    exact (u.map x.evalOs).ne_zero
  have he:= (h.mul (regAt_raw s _)).eventuallyEq (regAt_raw r _) e
  apply ((regAt_toRingHom_apply x r).div (regAt_toRingHom_apply x s) hs).congr
  filter_upwards [continuous_support.continuousAt.tendsto.eventually he,
      (continuous_toRingHom_apply R s).continuousAt.eventually_ne hs] with y ey hy
  apply (div_eq_iff hy).mpr
  rw [← eval_raw,← eval_raw,← map_mul]
  exact y.eval_congr ey.symm
end Sp
section Final
variable {Z:Type*} [TopologicalSpace Z] {f:X.pt ℂ→ Z} {U:Set (X.pt ℂ)}
theorem Scheme.pt.continuousOn_iff (hU:IsOpen U) :
    ContinuousOn f U ↔ ∀ (R:Type) [CommRing R] (g:Sp R ⟶ X),
      ContinuousOn (f ∘ g.pt) (g.pt ⁻¹' U):= by
  refine ⟨fun h R _ g => h.comp g.continuous_pt.continuousOn (fun _ => id),fun h => ?_⟩
  rw [continuousOn_open_iff hU]
  intro V hV
  apply isOpen_complex_iff.mpr
  intro R _ g
  exact (h R g).isOpen_inter_preimage (hU.preimage g.continuous_pt) hV
variable [Plots Z]
theorem regOn_pt_iff (hU:IsOpen U) :
    RegOn k f U ↔ ∀ (R:Type) [CommRing R] (g:Sp R ⟶ X),
      RegOn k (f ∘ g.pt) (g.pt ⁻¹' U):= by
  refine ⟨fun h _ _ g _ hx => (h hx).comp (g.regAt_pt _),fun h => ?_⟩
  have hc:= (Scheme.pt.continuousOn_iff hU).mpr
    (fun R _ g => (h R g).continuousOn)
  intro x hx
  filter_upwards [hU.eventually_mem hx] with y hy
  refine ⟨hc.continuousAt (hU.mem_nhds hy),?_⟩
  rintro l le _ p s rfl ⟨R,_,g,q,e,hq⟩
  rw [e.eq_of_nhds] at hy
  exact (((h R g hy).mono le).comp (Sp.regAt_point_iff.mpr hq)).plotAt.congr (e.symm.fun_comp f)
end Final
theorem Scheme.pt.regAt_eval {x:X.pt ℂ} {f:X.Raw} (h:X.RegAt x.support f) :
    (OAT.Analytic.RegAt) k (fun y => y.eval f) x:= by
  obtain ⟨U,hx,hU⟩:= h.exists_regOn
  have ho:= U.isOpen.preimage continuous_support
  refine (regOn_pt_iff ho).mpr ?_ hx
  intro R _ g
  simp only [Function.comp_def,eval_pt]
  intro y hy
  exact Sp.regAt_eval ((hU _ hy).map g _)
theorem Scheme.RegAt.holAt_eval {x:X.pt ℂ} {f:X.Raw} (h:X.RegAt x.support f) :
    HolAt (fun y => y.eval f) x:= pt.regAt_eval h
theorem Scheme.pt.continuousAt_eval {x:X.pt ℂ} {f:X.Raw} (h:X.RegAt x.support f) :
    ContinuousAt (fun y => y.eval f) x :=
  h.holAt_eval.continuousAt
namespace Scheme.pt
variable {I:Type*} {l:Filter I}
theorem exists_affine (x:X.pt ℂ) :
    ∃ (R:Type) (_:CommRing R) (g:Sp R ⟶ X) (_:IsOpenImmersion g)
      (y:(Sp R).pt ℂ),g.pt y = x:= by
  let f:= X.affineCover.f (X.affineCover.idx x.support)
  have h:x.support ∈ Set.range f:= X.affineCover.covers _
  have:IsOpenImmersion f:= by unfold f; infer_instance
  have e:= x.pt_lift f h
  exact ⟨_,_,f,this,_,e⟩
theorem eventually_range_pt (g:X ⟶ Y) [IsOpenImmersion g] (x:X.pt ℂ)
    {v:I→ Y.pt ℂ}
    (h:Tendsto (fun i => (v i).support) l (𝓝 (g.pt x).support)) :
    ∀ᶠ i in l,v i ∈ Set.range g.pt:= by
  have:= g.isOpenEmbedding.isOpen_range.eventually_mem
    (show (g.pt x).support ∈ Set.range g from ⟨_,rfl⟩)
  exact (h.eventually this).mono fun _ => (mem_range_pt_iff _ _).mpr
theorem pull_eval (g:X ⟶ Y) [SurjectiveOnStalks g]
    {x:X.pt ℂ} {f:X.Raw} (h:X.RegAt x.support f) :
    ∃ s:Y.Raw,Y.RegAt (g.pt x).support s ∧
      ∀ᶠ z in 𝓝 x.support,g.rawMap s z = f z:= by
  obtain ⟨a,e⟩:= g.stalkMap_surjective x.support (f x.support)
  obtain ⟨s,hs,rfl⟩:= Y.exists_regAt a
  exact ⟨s,hs,(hs.map g _).eventuallyEq h e⟩
section Limit
public def EvalLimit (u:I→ X.pt ℂ) (l:Filter I) (x:X.pt ℂ):Prop :=
  Tendsto (fun i => (u i).support) l (𝓝 x.support) ∧
  ∀ f:X.Raw,X.RegAt x.support f →
    Tendsto (fun i => (u i).eval f) l (𝓝 (x.eval f))
variable {u:I→ X.pt ℂ} {x:X.pt ℂ}
theorem EvalLimit.of_preimmersion
    (g:X ⟶ Y) [IsPreimmersion g] {v:I→ Y.pt ℂ}
    (h:EvalLimit v l (g.pt x)) (e:v =ᶠ[l] g.pt ∘ u) :
    EvalLimit u l x:= by
  have hc:Tendsto (fun i => (u i).support) l (𝓝 x.support) :=
    g.isEmbedding.tendsto_nhds_iff.mpr (h.1.congr' (e.fun_comp support))
  refine ⟨hc,fun f hf => ?_⟩
  obtain ⟨s,hs,es⟩:= pull_eval g hf
  have ht:= h.2 s hs
  rw [eval_pt,x.eval_congr es.self_of_nhds] at ht
  apply ht.congr'
  filter_upwards [e,hc.eventually es] with i ei hi
  rw [ei,Function.comp_apply,eval_pt]
  exact (u i).eval_congr hi
theorem EvalLimit.tendsto_affine {u:I→ (Sp R).pt ℂ} {x:(Sp R).pt ℂ}
    (h:EvalLimit u l x):Tendsto u l (𝓝 x):= by
  rw [(Sp.isEmbedding_toRingHom R).tendsto_nhds_iff,tendsto_pi_nhds]
  intro r
  simpa only [Sp.eval_raw] using! h.2 _ (Sp.regAt_raw r _)
theorem EvalLimit.tendsto (h:EvalLimit u l x):Tendsto u l (𝓝 x):= by
  classical
  obtain ⟨R,_,g,_,z,rfl⟩:= exists_affine x
  let v:I→ (Sp R).pt ℂ:= fun i =>
    if h:u i ∈ Set.range g.pt then h.choose else z
  have e:g.pt ∘ v =ᶠ[l] u:= by
    filter_upwards [eventually_range_pt g z h.1] with i hi
    simp only [Function.comp_apply,v,dif_pos hi]
    exact hi.choose_spec
  have hv:= (EvalLimit.of_preimmersion g h e.symm).tendsto_affine
  exact (g.continuous_pt.continuousAt.tendsto.comp hv).congr' e
theorem tendsto_iff:Tendsto u l (𝓝 x) ↔
    Tendsto (fun i => (u i).support) l (𝓝 x.support) ∧
    ∀ f:X.Raw,X.RegAt x.support f →
      Tendsto (fun i => (u i).eval f) l (𝓝 (x.eval f)) :=
  ⟨fun h => ⟨continuous_support.continuousAt.tendsto.comp h,
    fun _ hf => (continuousAt_eval hf).tendsto.comp h⟩,
   EvalLimit.tendsto⟩
end Limit
omit [Plots T] in
theorem continuousAt_iff {u:T→ X.pt ℂ}:ContinuousAt u t ↔
    ContinuousAt (fun z => (u z).support) t ∧
    ∀ f:X.Raw,X.RegAt (u t).support f→ ContinuousAt (fun z => (u z).eval f) t :=
  tendsto_iff
section Regular
public def EvalReg (k:Reg) (u:T→ X.pt ℂ) (t:T):Prop :=
  ∀ᶠ z in 𝓝 t,ContinuousAt (fun w => (u w).support) z ∧
    ∀ f:X.Raw,X.RegAt (u z).support f→ (OAT.Analytic.RegAt) k (fun w => (u w).eval f) z
variable {u:T→ X.pt ℂ}
theorem EvalReg.of_preimmersion (g:X ⟶ Y) [IsPreimmersion g]
    {v:T→ Y.pt ℂ} (h:EvalReg k v t) (e:v =ᶠ[𝓝 t] g.pt ∘ u) :
    EvalReg k u t:= by
  unfold EvalReg
  filter_upwards [h,e.eventuallyEq_nhds] with z hz ez
  have hc:ContinuousAt (fun w => (u w).support) z :=
    g.isEmbedding.continuousAt_iff.mpr (hz.1.congr (ez.fun_comp support))
  refine ⟨hc,fun f hf => ?_⟩
  obtain ⟨s,hs,es⟩:= pull_eval g hf
  apply (hz.2 s (by rw [ez.eq_of_nhds]; exact hs)).congr
  filter_upwards [ez,hc.tendsto.eventually es] with w ew hw
  rw [ew,Function.comp_apply,eval_pt]
  exact (u w).eval_congr hw
theorem EvalReg.affine {u:T→ (Sp R).pt ℂ} (h:EvalReg k u t):(OAT.Analytic.RegAt) k u t:= by
  rw [Sp.regAt_point_iff,regAt_pi']
  filter_upwards [h] with z hz
  intro r
  simpa only [Sp.eval_raw] using! hz.2 _ (Sp.regAt_raw r _)
theorem EvalReg.regAt (h:EvalReg k u t):(OAT.Analytic.RegAt) k u t:= by
  classical
  obtain ⟨R,_,g,_,x,hx⟩:= exists_affine (u t)
  let v:T→ (Sp R).pt ℂ:= fun z =>
    if h:u z ∈ Set.range g.pt then h.choose else x
  have he:∀ᶠ z in 𝓝 t,u z ∈ Set.range g.pt :=
    eventually_range_pt g x (by rw [hx]; exact h.self_of_nhds.1)
  have e:g.pt ∘ v =ᶠ[𝓝 t] u:= by
    filter_upwards [he] with z hz
    simp only [Function.comp_apply,v,dif_pos hz]
    exact hz.choose_spec
  have hv:= (EvalReg.of_preimmersion g h e.symm).affine
  exact ((g.regAt_pt _).comp hv).congr e
theorem regAt_iff:(OAT.Analytic.RegAt) k u t ↔
    ∀ᶠ z in 𝓝 t,ContinuousAt (fun w => (u w).support) z ∧
      ∀ f:X.Raw,X.RegAt (u z).support f→ (OAT.Analytic.RegAt) k (fun w => (u w).eval f) z :=
  ⟨fun h => h.eventually.mono (fun _ hz =>
      ⟨continuous_support.continuousAt.comp hz.continuousAt,
       fun _ hf => (regAt_eval hf).comp hz⟩),
    EvalReg.regAt⟩
end Regular
end Scheme.pt
namespace Scheme.Hom
variable (f:X ⟶ Y)
theorem range_pt_support [SurjectiveOnStalks f] {K:Type} [Field K] :
    Set.range (f.pt:X.pt K→ _) = pt.support ⁻¹' Set.range f:= by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨z,hz⟩
    let g:= y.evalOs' _ hz.symm
    have hk:RingHom.ker (f.mapOs z) ≤ RingHom.ker g:= by
      intro a ha
      apply RingHom.mem_ker.mpr
      by_contra h
      have hu:= (isUnit_map_iff g a).mp (isUnit_iff_ne_zero.mpr h)
      exact (hu.map (f.mapOs z)).ne_zero ha
    let h:= (f.mapOs z).liftOfSurjective (f.stalkMap_surjective z) ⟨g,hk⟩
    have e:h.comp (f.mapOs z) = g:= RingHom.liftOfSurjective_comp ..
    refine ⟨(X.ptOs z).map h,?_⟩
    rw [pt.pt_map,pt_ptOs,pt.map_map,e]
    exact y.ptOs_map_evalOs' _ _
theorem isEmbedding_pt [IsPreimmersion f] :
    IsEmbedding (f.pt:X.pt ℂ→ _):= by
  refine ⟨isInducing_iff_nhds.mpr (fun x =>
    le_antisymm (map_le_iff_le_comap.mp f.continuous_pt.continuousAt) ?_),f.pt_injective⟩
  have ht:Tendsto (f.pt ∘ id) (comap f.pt (𝓝 (f.pt x))) (𝓝 (f.pt x)) :=
    map_le_iff_le_comap.mpr le_rfl
  exact tendsto_id'.mp (pt.EvalLimit.of_preimmersion f (u:= id)
    (pt.tendsto_iff.mp ht) .rfl).tendsto
theorem isOpenEmbedding_pt [IsOpenImmersion f] :
    IsOpenEmbedding (f.pt:X.pt ℂ→ _):= by
  refine ⟨f.isEmbedding_pt,?_⟩
  rw [range_pt_support]
  exact f.isOpenEmbedding.isOpen_range.preimage pt.continuous_support
theorem isClosedEmbedding_pt [IsClosedImmersion f] :
    IsClosedEmbedding (f.pt:X.pt ℂ→ _):= by
  refine ⟨f.isEmbedding_pt,?_⟩
  rw [range_pt_support]
  exact f.isClosedEmbedding.isClosed_range.preimage pt.continuous_support
theorem regAt_pt_comp_iff [IsPreimmersion f] {u:T→ X.pt ℂ} :
    (OAT.Analytic.RegAt) k (fun z => f.pt (u z)) t ↔ (OAT.Analytic.RegAt) k u t :=
  ⟨fun h => (pt.EvalReg.of_preimmersion f (pt.regAt_iff.mp h) .rfl).regAt,
    fun h => (f.regAt_pt _).comp h⟩
variable {π:X ⟶ S} {π':Y ⟶ S} {s:S.pt ℂ}
public def anSupport (π:X ⟶ S) (s:S.pt ℂ):C(π.An s,X) :=
  ⟨fun x => x.1.support,pt.continuous_support.comp continuous_subtype_val⟩
theorem regAt_eval {x:π.An s} {v:X.Raw} (h:X.RegAt x.1.support v) :
    (OAT.Analytic.RegAt) k (fun y:π.An s => y.1.eval v) x :=
  (pt.regAt_eval h).comp regAt_subtype_val
theorem regAt_an_iff {u:T→ π.An s}:(OAT.Analytic.RegAt) k u t ↔
    ∀ᶠ z in 𝓝 t,ContinuousAt (fun w => (u w).1.support) z ∧
      ∀ v:X.Raw,X.RegAt (u z).1.support v→ (OAT.Analytic.RegAt) k (fun w => (u w).1.eval v) z :=
  regAt_subtype.trans pt.regAt_iff
theorem tendsto_an_iff {I:Type*} {l:Filter I} {u:I→ π.An s} {x:π.An s} :
    Tendsto u l (𝓝 x) ↔
      Tendsto (fun i => (u i).1.support) l (𝓝 x.1.support) ∧
      ∀ v:X.Raw,X.RegAt x.1.support v →
        Tendsto (fun i => (u i).1.eval v) l (𝓝 (x.1.eval v)) :=
  IsEmbedding.subtypeVal.tendsto_nhds_iff.trans pt.tendsto_iff
theorem support_an (w:(f ≫ π') = π) (x:π.An s) :
    (f.an w x).1.support = f x.1.support:= rfl
theorem isEmbedding_an [IsPreimmersion f] (w:(f ≫ π') = π) :
    IsEmbedding (f.an (s:= s) w) :=
  IsEmbedding.of_comp (f.continuous_an w) continuous_subtype_val
    (f.isEmbedding_pt.comp IsEmbedding.subtypeVal)
theorem regAt_an_comp_iff [IsPreimmersion f] (w:(f ≫ π') = π) {u:T→ π.An s} :
    (OAT.Analytic.RegAt) k (fun z => f.an w (u z)) t ↔ (OAT.Analytic.RegAt) k u t:= by
  rw [regAt_subtype,regAt_subtype]
  exact f.regAt_pt_comp_iff
theorem range_an_support [SurjectiveOnStalks f] (w:(f ≫ π') = π) :
    Set.range (f.an (s:= s) w) = (π'.anSupport s) ⁻¹' Set.range f:= by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · intro hy
    obtain ⟨x,hx⟩:y.1 ∈ Set.range f.pt:= by rw [f.range_pt_support]; exact hy
    exact ⟨⟨x,by rw [← w,pt.pt_comp,hx,y.2]⟩,Subtype.ext hx⟩
theorem isOpenEmbedding_an [IsOpenImmersion f] (w:(f ≫ π') = π) :
    IsOpenEmbedding (f.an (s:= s) w) :=
  ⟨f.isEmbedding_an w,by
    rw [range_an_support]
    exact f.isOpenEmbedding.isOpen_range.preimage (π'.anSupport s).continuous⟩
theorem isClosedEmbedding_an [IsClosedImmersion f] (w:(f ≫ π') = π) :
    IsClosedEmbedding (f.an (s:= s) w) :=
  ⟨f.isEmbedding_an w,by
    rw [range_an_support]
    exact f.isClosedEmbedding.isClosed_range.preimage (π'.anSupport s).continuous⟩
public def chartOpenAux {U V:Type} [TopologicalSpace U] [Plots U]
    [TopologicalSpace V] [Plots V] [Nonempty U]
    (g:U→ V) (h:IsOpenEmbedding g) (hg:∀ u,HolAt g u)
    (hi:∀ (v:V→ U) (x:V),HolAt (fun z => g (v z)) x→ HolAt v x) :
    OAT.Analytic.Chart U V where
  toOpenPartialHomeomorph:= h.toOpenPartialHomeomorph g
  regOn _ _:= hg _
  regOn_symm:= by
    let e:= h.toOpenPartialHomeomorph g
    intro x hx
    exact hi _ x (regAt_id.congr
      ((e.open_target.eventually_mem hx).mono fun _ hy => (e.right_inv hy).symm))
public def ptOpenChart [IsOpenImmersion f] [Nonempty (X.pt ℂ)] :
    OAT.Analytic.Chart (X.pt ℂ) (Y.pt ℂ) :=
  chartOpenAux f.pt f.isOpenEmbedding_pt f.regAt_pt (fun _ _ => f.regAt_pt_comp_iff.mp)
public def anOpenChart [IsOpenImmersion f] [Nonempty (π.An s)] (w:(f ≫ π') = π) :
    OAT.Analytic.Chart (π.An s) (π'.An s) :=
  chartOpenAux (f.an w) (f.isOpenEmbedding_an w) (f.regAt_an w)
    (fun _ _ => (f.regAt_an_comp_iff w).mp)
variable [IsOpenImmersion f]
section
variable [Nonempty (X.pt ℂ)]
@[simp] theorem ptOpenChart_source:f.ptOpenChart.source = Set.univ:= rfl
@[simp] theorem ptOpenChart_target:f.ptOpenChart.target = Set.range f.pt :=
  f.isOpenEmbedding_pt.toOpenPartialHomeomorph_target _
@[simp] theorem coe_ptOpenChart:(f.ptOpenChart:X.pt ℂ→ Y.pt ℂ) = f.pt:= rfl
end
section
variable [Nonempty (π.An s)] (w:(f ≫ π') = π)
@[simp] theorem anOpenChart_source :
    (f.anOpenChart (s:= s) w).source = Set.univ:= rfl
@[simp] theorem anOpenChart_target :
    (f.anOpenChart (s:= s) w).target = Set.range (f.an w) :=
  (f.isOpenEmbedding_an w).toOpenPartialHomeomorph_target _
@[simp] theorem coe_anOpenChart :
    (f.anOpenChart w:π.An s→ π'.An s) = f.an w:= rfl
end
end Scheme.Hom
namespace Scheme.pt
open CategoryTheory.Limits
public def prodPair (x:X.pt ℂ) (y:Y.pt ℂ):(X ⨯ Y).pt ℂ :=
  ⟨prod.lift x.hom y.hom⟩
lemma fst_prodPair (x:X.pt ℂ) (y:Y.pt ℂ) :
    Hom.pt prod.fst (prodPair x y) = x:= pt.ext (prod.lift_fst ..)
lemma snd_prodPair (x:X.pt ℂ) (y:Y.pt ℂ) :
    Hom.pt prod.snd (prodPair x y) = y:= pt.ext (prod.lift_snd ..)
lemma prodPair_eq (z:(X ⨯ Y).pt ℂ) :
    prodPair (Hom.pt prod.fst z) (Hom.pt prod.snd z) = z :=
  pt.ext (prod.hom_ext (prod.lift_fst ..) (prod.lift_snd ..))
private lemma holPair_affine {A:Type} [CommRing A]
    (f:Sp R ⟶ X) (g:Sp A ⟶ Y)
    (w:(Sp R).pt ℂ × (Sp A).pt ℂ) :
    HolAt (fun z => prodPair (f.pt z.1) (g.pt z.2)) w:= by
  let V:= (Sp R).pt ℂ × (Sp A).pt ℂ
  let H:Subalgebra ℂ (V→ ℂ) :=
    { carrier:= {p | ∀ z,HolAt p z}
      algebraMap_mem':= fun _ _ => regAt_const
      add_mem':= fun a b z => (a z).add (b z)
      mul_mem':= fun a b z => (a z).mul (b z) }
  let a:= (RingHom.pi fun z:V => z.1.toRingHom).codRestrict H
    (fun r _ => (Sp.regAt_toRingHom_apply _ r).comp regAt_fst)
  let b:= (RingHom.pi fun z:V => z.2.toRingHom).codRestrict H
    (fun r _ => (Sp.regAt_toRingHom_apply _ r).comp regAt_snd)
  let p:= prod.lift ((Sp.map a ≫ f)) ((Sp.map b ≫ g))
  let φ (z:V):= (Pi.evalRingHom _ z).comp H.val.toRingHom
  have hφ:HolAt (fun z => Sp.pt (φ z)) w :=
    Sp.regAt_pt_iff.mpr (regAt_pi'.mpr (Eventually.of_forall fun z q => q.2 z))
  apply ((p.regAt_pt _).comp hφ).congr (Eventually.of_forall fun z => ?_)
  rw [Function.comp_apply,← prodPair_eq (p.pt _)]
  unfold p
  rw [← pt_comp,← pt_comp,prod.lift_fst,prod.lift_snd,
    pt_comp,pt_comp,Sp.map_pt,Sp.map_pt,Sp.toRingHom_pt]
  have ha:(φ z).comp a = z.1.toRingHom:= RingHom.ext fun _ => rfl
  have hb:(φ z).comp b = z.2.toRingHom:= RingHom.ext fun _ => rfl
  rw [ha,hb,Sp.pt_toRingHom,Sp.pt_toRingHom]
lemma holPair (w:X.pt ℂ × Y.pt ℂ):HolAt (fun z => prodPair z.1 z.2) w:= by
  obtain ⟨x,y⟩:= w
  obtain ⟨R,_,f,_,x,rfl⟩:= exists_affine x
  obtain ⟨A,_,g,_,y,rfl⟩:= exists_affine y
  have:Nonempty ((Sp R).pt ℂ):= ⟨x⟩
  have:Nonempty ((Sp A).pt ℂ):= ⟨y⟩
  exact ((f.ptOpenChart.prod g.ptOpenChart).regAt_comp_iff
    (x:= (x,y)) le_rfl ⟨trivial,trivial⟩).mp (holPair_affine f g _)
public def prodHomeomorph (X Y:Scheme.{0}):(X ⨯ Y).pt ℂ ≃ₜ X.pt ℂ × Y.pt ℂ where
  toFun z:= (Hom.pt prod.fst z,Hom.pt prod.snd z)
  invFun w:= ⟨prod.lift w.1.hom w.2.hom⟩
  left_inv:= prodPair_eq
  right_inv _:= Prod.ext (fst_prodPair _ _) (snd_prodPair _ _)
  continuous_toFun:= (Hom.continuous_pt _).prodMk (Hom.continuous_pt _)
  continuous_invFun:= continuous_iff_continuousAt.mpr fun _ => (holPair _).continuousAt
theorem regAt_prodHomeomorph (z:(X ⨯ Y).pt ℂ):(OAT.Analytic.RegAt) k (prodHomeomorph X Y) z :=
  (Hom.regAt_pt _ _).prodMk (Hom.regAt_pt _ _)
theorem regAt_prodHomeomorph_symm (w:X.pt ℂ × Y.pt ℂ) :
    (OAT.Analytic.RegAt) k (prodHomeomorph X Y).symm w :=
  (holPair w).mono (Reg.le_hol _)
theorem regAt_prod_iff {u:T→ (X ⨯ Y).pt ℂ}:(OAT.Analytic.RegAt) k u t ↔
    (OAT.Analytic.RegAt) k (fun z => Hom.pt prod.fst (u z)) t ∧ (OAT.Analytic.RegAt) k (fun z => Hom.pt prod.snd (u z)) t :=
  ⟨fun h => ⟨(Hom.regAt_pt _ _).comp h,(Hom.regAt_pt _ _).comp h⟩,
   fun h => ((regAt_prodHomeomorph_symm _).comp (h.1.prodMk h.2)).congr
    (Eventually.of_forall fun _ => prodPair_eq _)⟩
end Scheme.pt
open CategoryTheory.Limits
section Pullback
variable {P:Scheme.{0}} {a:P ⟶ X} {b:P ⟶ Y} {f:X ⟶ S} {g:Y ⟶ S}
  (h:IsPullback a b f g)
include h
theorem isImmersion_prod_of_isPullback:IsImmersion (prod.lift a b):= by
  have hd:IsPullback ((a ≫ f)) (prod.lift a b) (prod.lift (𝟙 S) (𝟙 S)) (prod.map f g):= by
    refine IsPullback.mk' ?_ ?_ ?_
    · simp [h.w]
    · intro _ _ _ _ e
      exact h.hom_ext
        (by simpa [prod.lift_fst] using congrArg (fun x => CategoryStruct.comp x prod.fst) e)
        (by simpa [prod.lift_snd] using congrArg (fun x => CategoryStruct.comp x prod.snd) e)
    · intro _ u v e
      have e₁:(((v ≫ prod.fst)) ≫ f) = u:= by simpa [prod.lift_fst] using congrArg (fun x => CategoryStruct.comp x prod.fst) e.symm
      have e₂:(((v ≫ prod.snd)) ≫ g) = u:= by simpa [prod.lift_snd] using congrArg (fun x => CategoryStruct.comp x prod.snd) e.symm
      refine ⟨h.lift _ _ (e₁.trans e₂.symm),?_,?_⟩
      · rw [← Category.assoc,h.lift_fst,e₁]
      · apply prod.hom_ext <;> simp [prod.lift_fst,prod.lift_snd]
  exact MorphismProperty.of_isPullback (P:= @IsImmersion) hd inferInstance
open Scheme
theorem _root_.CategoryTheory.IsPullback.isEmbedding_pt :
    IsEmbedding (fun z:P.pt ℂ => (a.pt z,b.pt z)):= by
  have:= isImmersion_prod_of_isPullback h
  have e:(pt.prodHomeomorph X Y) ∘ (prod.lift a b).pt =
      (fun z => (a.pt z,b.pt z)):= by
    funext z
    change (Hom.pt prod.fst _,Hom.pt prod.snd _) = _
    rw [← pt.pt_comp,← pt.pt_comp,prod.lift_fst,prod.lift_snd]
  rw [← e]
  exact (pt.prodHomeomorph X Y).isEmbedding.comp (prod.lift a b).isEmbedding_pt
theorem _root_.CategoryTheory.IsPullback.regAt_pt_iff {u:T→ P.pt ℂ} :
    (OAT.Analytic.RegAt) k u t ↔ (OAT.Analytic.RegAt) k (fun z => a.pt (u z)) t ∧ (OAT.Analytic.RegAt) k (fun z => b.pt (u z)) t:= by
  have:= isImmersion_prod_of_isPullback h
  rw [← (prod.lift a b).regAt_pt_comp_iff,pt.regAt_prod_iff]
  simp only [← pt.pt_comp,prod.lift_fst,prod.lift_snd]
theorem _root_.CategoryTheory.IsPullback.range_pt :
    Set.range (fun z:P.pt ℂ => (a.pt z,b.pt z)) =
      {p | f.pt p.1 = g.pt p.2}:= by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    exact (pt.pt_comp _ _ _).symm.trans (by rw [h.w]; exact pt.pt_comp _ _ _)
  · intro hp
    exact ⟨⟨h.lift p.1.hom p.2.hom (congrArg pt.hom hp)⟩,
      Prod.ext (pt.ext (h.lift_fst ..)) (pt.ext (h.lift_snd ..))⟩
variable {y:Y.pt ℂ} {s:S.pt ℂ} (e:g.pt y = s)
theorem _root_.CategoryTheory.IsPullback.regAt_anSq_iff {u:T→ b.An y} :
    (OAT.Analytic.RegAt) k (a.anSq g h.w e ∘ u) t ↔ (OAT.Analytic.RegAt) k u t:= by
  rw [regAt_subtype,regAt_subtype,h.regAt_pt_iff]
  refine (and_iff_left ?_).symm
  exact regAt_const.congr (.of_forall fun z => (u z).2.symm)
theorem _root_.CategoryTheory.IsPullback.bijective_anSq :
    Function.Bijective (a.anSq g h.w e):= by
  constructor
  · intro x x' hx
    exact Subtype.ext (h.isEmbedding_pt.injective
      (Prod.ext (congrArg Subtype.val hx) (x.2.trans x'.2.symm)))
  · intro x
    have:(x.1,y) ∈ Set.range (fun z:P.pt ℂ => (a.pt z,b.pt z)):= by
      rw [h.range_pt]
      exact x.2.trans e.symm
    obtain ⟨z,hz⟩:= this
    exact ⟨⟨z,congrArg Prod.snd hz⟩,Subtype.ext (congrArg Prod.fst hz)⟩
public def _root_.CategoryTheory.IsPullback.anHomeomorph:b.An y ≃ₜ f.An s where
  toEquiv:= Equiv.ofBijective _ (h.bijective_anSq e)
  continuous_toFun:= a.continuous_anSq g h.w e
  continuous_invFun:= by
    let v:= Equiv.ofBijective _ (h.bijective_anSq e)
    refine continuous_iff_continuousAt.mpr fun x => OAT.Analytic.RegAt.continuousAt
      (k:= .hol) ((h.regAt_anSq_iff e).mp ?_)
    exact regAt_id.congr (.of_forall fun z => (v.apply_symm_apply z).symm)
theorem _root_.CategoryTheory.IsPullback.coe_anHomeomorph :
    ⇑(h.anHomeomorph e) = a.anSq g h.w e:= rfl
theorem _root_.CategoryTheory.IsPullback.regAt_anHomeomorph (x:b.An y) :
    (OAT.Analytic.RegAt) k (h.anHomeomorph e) x:= a.regAt_anSq g h.w e x
theorem _root_.CategoryTheory.IsPullback.regAt_anHomeomorph_symm (x:f.An s) :
    (OAT.Analytic.RegAt) k (h.anHomeomorph e).symm x :=
  (h.regAt_anSq_iff e).mp (regAt_id.congr (.of_forall fun z =>
    ((h.anHomeomorph e).apply_symm_apply z).symm))
section
variable {π:P ⟶ S} (w:(a ≫ f) = π)
theorem _root_.CategoryTheory.IsPullback.regAt_anPair_iff {u:T→ π.An s} :
    (OAT.Analytic.RegAt) k u t ↔ (OAT.Analytic.RegAt) k (a.an w ∘ u) t ∧ (OAT.Analytic.RegAt) k (b.an (h.w.symm.trans w) ∘ u) t:= by
  rw [regAt_subtype,h.regAt_pt_iff,
    regAt_subtype,regAt_subtype]
  rfl
theorem _root_.CategoryTheory.IsPullback.regAt_anProd_iff {u:T→ π.An s} :
    (OAT.Analytic.RegAt) k (fun z => (a.an w (u z),b.an (h.w.symm.trans w) (u z))) t ↔ (OAT.Analytic.RegAt) k u t:= by
  rw [h.regAt_anPair_iff w]
  exact ⟨fun hu => ⟨hu.fst,hu.snd⟩,fun hu => hu.1.prodMk hu.2⟩
theorem _root_.CategoryTheory.IsPullback.bijective_anProd :
    Function.Bijective (fun z:π.An s => (a.an w z,b.an (h.w.symm.trans w) z)):= by
  constructor
  · intro x x' hx
    exact Subtype.ext (h.isEmbedding_pt.injective
      (congrArg (fun p => (p.1.1,p.2.1)) hx))
  · rintro ⟨x,y⟩
    have:(x.1,y.1) ∈ Set.range (fun z:P.pt ℂ => (a.pt z,b.pt z)):= by
      rw [h.range_pt]
      exact x.2.trans y.2.symm
    obtain ⟨z,hz⟩:= this
    have hx:a.pt z = x.1:= congrArg Prod.fst hz
    exact ⟨⟨z,by rw [← w,pt.pt_comp,hx,x.2]⟩,
      Prod.ext (Subtype.ext hx) (Subtype.ext (congrArg Prod.snd hz))⟩
public def _root_.CategoryTheory.IsPullback.anProdHomeomorph :
    π.An s ≃ₜ f.An s × g.An s where
  toEquiv:= Equiv.ofBijective _ (h.bijective_anProd w)
  continuous_toFun:= (a.continuous_an w).prodMk (b.continuous_an (h.w.symm.trans w))
  continuous_invFun:= by
    let v:= Equiv.ofBijective _ (h.bijective_anProd (s:= s) w)
    refine continuous_iff_continuousAt.mpr fun x => OAT.Analytic.RegAt.continuousAt
      (k:= .hol) ((h.regAt_anProd_iff w).mp ?_)
    exact regAt_id.congr (.of_forall fun z => (v.apply_symm_apply z).symm)
theorem _root_.CategoryTheory.IsPullback.anProdHomeomorph_apply (x:π.An s) :
    h.anProdHomeomorph w x = (a.an w x,b.an (h.w.symm.trans w) x):= rfl
theorem _root_.CategoryTheory.IsPullback.regAt_anProdHomeomorph (x:π.An s) :
    (OAT.Analytic.RegAt) k (h.anProdHomeomorph w) x :=
  (a.regAt_an w x).prodMk (b.regAt_an (h.w.symm.trans w) x)
theorem _root_.CategoryTheory.IsPullback.regAt_anProdHomeomorph_symm (x:f.An s × g.An s) :
    (OAT.Analytic.RegAt) k (h.anProdHomeomorph w).symm x :=
  (h.regAt_anProd_iff w).mp (regAt_id.congr (.of_forall fun z =>
    ((h.anProdHomeomorph w).apply_symm_apply z).symm))
end
end Pullback
end AlgebraicGeometry
end
end
end

-- Curves.Continuation.Model
section
section
noncomputable section
namespace OAT.Curves.Continuation
open Matrix MatrixApprox
open Real (log)
open scoped Kronecker
variable {X Y X' Y':Type*} {m n:ℕ}
  {S:Set (Matrix X Y ℂ)} {F M:Matrix (X × Fin m) (Y × Fin n) ℂ}
  {h p r j:ℝ} {d:ℂ} {g:Matrix X Y ℂ}
theorem kron_mem_allowed {a:Matrix X Y ℂ} (ha:a ∈ S)
    (c:Matrix (Fin m) (Fin n) ℂ) :
    a ⊗ₖ c ∈ allowed m n S :=
  Submodule.subset_span ⟨a,ha,c,rfl⟩
theorem kron_mem_allowed_of_mem_span {a:Matrix X Y ℂ}
    (ha:a ∈ Submodule.span ℂ S) (c:Matrix (Fin m) (Fin n) ℂ) :
    a ⊗ₖ c ∈ allowed m n S:= by
  induction ha using Submodule.span_induction with
  | mem _ ha => exact kron_mem_allowed ha _
  | zero => rw [zero_kronecker]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [add_kronecker]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [smul_kronecker]; exact Submodule.smul_mem _ _ hx
theorem mem_allowed_iff :
    F ∈ allowed m n S ↔ ∀ i k,F.prodSwap.prodBlock i k ∈ Submodule.span ℂ S:= by
  constructor
  · intro hf i k
    unfold allowed at hf
    induction hf using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨a,ha,c,rfl⟩:= hx
      rw [prodSwap_kron,prodBlock_kronecker]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ha)
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul _ _ _ hx => exact Submodule.smul_mem _ _ hx
  · intro hf
    rw [← prodSwap_prodSwap F,← sum_kron_prodBlock F.prodSwap]
    simp only [prodSwap_sum,prodSwap_kron]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ =>
      kron_mem_allowed_of_mem_span (hf i k) _
theorem allowed_mono {S':Set (Matrix X Y ℂ)} (h:S ⊆ S') :
    allowed m n S ≤ allowed m n S' :=
  fun _ hf => mem_allowed_iff.mpr fun i k =>
    Submodule.span_mono h (mem_allowed_iff.mp hf i k)
theorem HasModel.mono [Fintype Y] [DecidableEq Y] (hf:HasModel h p r j S d g F)
    {h' p' r' j':ℝ} (hh:h ≤ h') (hp:p ≤ p') (hr:r ≤ r') (hj:j ≤ j') :
    HasModel h' p' r' j' S d g F:= by
  obtain ⟨h1,h2,M,h3,h4,h5,h6⟩:= hf
  exact ⟨h1.mono hh,h2.mono hj,M,h3,h4.mono hh,h5.mono hj,h6.mono hr hp⟩
theorem HasModel.widen [Fintype Y] [DecidableEq Y] (hf:HasModel h p r j S d g F)
    {S':Set (Matrix X Y ℂ)} (hs:S ⊆ S') :
    HasModel h p r j S' d g F:= by
  obtain ⟨h1,h2,M,h3,h4⟩:= hf
  exact ⟨h1,h2,M,allowed_mono hs h3,h4⟩
variable [Fintype X] [Fintype Y] (a:Matrix Y Y' ℂ) (b:Matrix X' X ℂ)
  {S':Set (Matrix X' Y' ℂ)} {u v c:ℝ}
public def gauge :
    Matrix (X × Fin m) (Y × Fin n) ℂ →ₗ[ℂ] Matrix (X' × Fin m) (Y' × Fin n) ℂ where
  toFun F :=
    (b ⊗ₖ (1:Matrix (Fin m) (Fin m) ℂ)) * F *
      (a ⊗ₖ (1:Matrix (Fin n) (Fin n) ℂ))
  map_add':= by intros; rw [Matrix.mul_add,Matrix.add_mul]
  map_smul':= by intros; rw [Matrix.mul_smul,Matrix.smul_mul]; rfl
theorem gauge_kron (g:Matrix X Y ℂ) (D:Matrix (Fin m) (Fin n) ℂ) :
    gauge a b (g ⊗ₖ D) = (b * g * a) ⊗ₖ D:= by
  simp only [gauge,LinearMap.coe_mk,AddHom.coe_mk,
    ← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
theorem gauge_allowed (hf:F ∈ allowed m n S) (hs:∀ g ∈ S,b * g * a ∈ S') :
    gauge a b F ∈ allowed m n S':= by
  suffices allowed m n S ≤ (allowed m n S').comap (gauge a b) from this hf
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,D,rfl⟩
  change gauge a b _ ∈ allowed m n S'
  rw [gauge_kron]
  exact kron_mem_allowed (hs x hx) D
theorem cut_gauge [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (d:ℂ)
    (F:Matrix (X × Fin m) (Y × Fin n) ℂ) :
    cut d (gauge a b F) = gauge a b (cut d F):= by
  simp only [gauge,LinearMap.coe_mk,AddHom.coe_mk,cut,Matrix.mul_assoc,
    ← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
variable {a b}
theorem small_gauge (hf:MatSmall h F) (ha:MatSmall u a) (hb:MatSmall v b)
    (hc:u + v + log (Fintype.card X) + log (Fintype.card Y) ≤ c) :
    MatSmall (h+c) (gauge a b F) :=
  ((hb.kron_one_mul hf).mul_kron_one ha).mono (by linarith only [hc])
variable [Fintype Y'] [DecidableEq Y] [DecidableEq Y']
theorem HasModel.transform (hf:HasModel h p r j S d g F)
    (ha:MatSmall u a) (hb:MatSmall v b)
    (hc:u + v + log (Fintype.card X) + log (Fintype.card Y) ≤ c)
    (hs:∀ x ∈ S,b * x * a ∈ S') :
    HasModel (h+c) (p+c) r (j+c) S' d (b * g * a) (gauge a b F):= by
  obtain ⟨h1,h2,M,h3,h4,h5,L,hl,he⟩:= hf
  refine ⟨small_gauge h1 ha hb hc,?_,_,gauge_allowed a b h3 hs,
    small_gauge h4 ha hb hc,?_,gauge a b L,?_,?_⟩
  · rw [cut_gauge,← gauge_kron,← map_sub]
    exact small_gauge h2 ha hb hc
  · rw [cut_gauge,← gauge_kron,← map_sub]
    exact small_gauge h5 ha hb hc
  · exact (hl.mul_left _).mul_right _
  · rw [← map_sub,← map_sub]
    exact small_gauge he ha hb hc
end OAT.Curves.Continuation
end
end
end

-- Curves.Continuation.Tau
section
noncomputable section
namespace OAT
open Real (exp log)
open MatrixApprox
theorem norm_natCast_choose_le {R:Type*} [NormedField R] (j i:ℕ) :
    ‖(j.choose i:R)‖ ≤ exp j:= by
  calc
    _ ≤ (j.choose i:ℝ):= by simpa using (norm_nsmul_le (a:= (1:R)) (n:= j.choose i))
    _ ≤ 2 ^ j:= by exact_mod_cast Nat.choose_le_two_pow ..
    _ ≤ exp j:= by
      rw [← mul_one (j:ℝ),Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _
theorem translateMat_small {R:Type*} [NormedField R] {a:R} {h:ℝ}
    (m n:ℕ) (hh:0 ≤ h) (ha:‖a‖ ≤ exp h) :
    MatSmall ((1 + h) * n) (translateMat m n a):= by
  intro i j
  rw [translateMat_apply,norm_mul,norm_pow]
  have hj:= j.isLt.le
  refine (mul_le_mul (norm_natCast_choose_le ..) (pow_le_pow_left₀ (norm_nonneg _) ha _)
    (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,add_mul,one_mul,mul_comm h]
  exact add_le_add (Nat.cast_le.mpr hj)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.sub_le ..).trans hj)) hh)
namespace Curves.Continuation
theorem le_len (m t:ℕ):m ≤ len m t:= by
  rw [len_eq]; exact Nat.le_mul_of_pos_left _ (by positivity)
theorem tau_zero {R:Type*} [CommRing R] (m:ℕ) (z:ℕ→ R) :
    tau m 0 z = (1:Matrix (Fin m) (Fin m) R):= rfl
theorem tau_succ {R:Type*} [CommRing R] (m t:ℕ) (z:ℕ→ R) :
    tau m (t+1) z = tau m t (fun i => z (i+1)) *
      translateMat (len m t) (len m (t+1)) (z 1 - z 0):= rfl
theorem map_tau {R S:Type*} [CommRing R] [CommRing S] (f:R →+* S)
    (m t:ℕ) (z:ℕ→ R) :
    (tau m t z).map f = tau m t (fun i => f (z i)):= by
  induction t generalizing z with
  | zero => rw [tau_zero,tau_zero]; exact Matrix.map_one _ (map_zero f) (map_one f)
  | succ t ih =>
    rw [tau_succ,tau_succ,Matrix.map_mul,ih,← translateMat_map,map_sub]
theorem tau_small {R:Type*} [NormedField R] (m t:ℕ) (z:ℕ→ R)
    {h:ℝ} (hh:0 ≤ h) (hz:∀ i < t,‖z (i+1) - z i‖ ≤ exp h) :
    MatSmall ((4 + 2*h) * len m t) (tau m t z):= by
  induction t generalizing z with
  | zero =>
    rw [tau_zero]
    exact MatSmall.one.mono (by positivity)
  | succ t ih =>
    rw [tau_succ]
    refine ((ih (fun i => z (i+1)) (fun i hi => hz _ (Nat.succ_lt_succ hi))).mul
      (translateMat_small _ _ hh (hz 0 (Nat.zero_lt_succ _)))).mono ?_
    rw [Fintype.card_fin,len,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [Real.log_le_self (Nat.cast_nonneg (len m t))]
end Curves.Continuation
end OAT
end
end

-- Curves.Continuation.System
section
section
noncomputable section
namespace OAT.Curves.Continuation
open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker
variable {A:Finset ℂ} {ι:Type*} [Fintype ι] [DecidableEq ι]
namespace System
open Path.Homotopic.Quotient
variable (s:System A ι) {x y z:U A} {R:ℝ}
theorem mul_symm (p:πpath x y):s.T p * s.T p.symm = 1:= by
  rw [← s.trans,symm_trans,s.refl]
theorem symm_mul (p:πpath x y):s.T p.symm * s.T p = 1:= by
  rw [← s.trans,trans_symm,s.refl]
theorem symm (p:πpath x y):s.T p.symm = (s.T p)⁻¹ :=
  (inv_eq_right_inv (s.mul_symm p)).symm
public def iso (p:πpath x y):(Matrix ι ι ℂ)ˣ :=
  ⟨s.T p,s.T p.symm,s.mul_symm p,s.symm_mul p⟩
public def forward (x:U A) (w:ℂ):Matrix ι ι ℂ :=
  s.T (direct x (toU A w))
public def backward (x:U A) (w:ℂ):Matrix ι ι ℂ :=
  s.T (direct (toU A w) x)
theorem forward_mul_backward (x:U A) (w:ℂ) :
    s.forward x w * s.backward x w = 1:= by
  simpa [forward,backward,direct_symm] using s.mul_symm (direct x (toU A w))
theorem backward_mul_forward (x:U A) (w:ℂ) :
    s.backward x w * s.forward x w = 1:= by
  simpa [forward,backward,direct_symm] using s.symm_mul (direct x (toU A w))
@[simp] theorem forward_coe (x y:U A):s.forward x y = s.T (direct x y):= by
  rw [forward,toU_coe]
@[simp] theorem backward_coe (x y:U A):s.backward x y = s.T (direct y x):= by
  rw [backward,toU_coe]
theorem forward_center (x:U A):AnalyticAt ℂ (s.forward x) (x:ℂ) :=
  analyticAt_op_iff.mpr (s.analytic x)
theorem backward_center (x:U A):AnalyticAt ℂ (s.backward x) (x:ℂ) :=
  analyticAt_op_iff.mpr (s.analytic_rev x)
theorem analytic_direct (h:segment ℝ (x:ℂ) y ⊆ U A) :
    AnalyticAt ℂ (fun p:ℂ × ℂ => s.T (direct (toU A p.1) (toU A p.2))) (x,y):= by
  have ha:AnalyticAt ℂ (fun p:ℂ × ℂ =>
      s.forward y p.2 * s.T (direct x y) * s.backward x p.1) (x,y) :=
    (((s.forward_center y).comp_of_eq analyticAt_snd rfl).op_mul analyticAt_const).op_mul
      ((s.backward_center x).comp_of_eq analyticAt_fst rfl)
  refine ha.congr ?_
  have ht:Tendsto (fun p:ℂ × ℂ => (toU A p.1,toU A p.2)) (𝓝 (x,y)) (𝓝 (x,y)) :=
    ((tendsto_toU x).comp (continuous_fst.continuousAt (x:= ((x:ℂ),(y:ℂ))))).prodMk_nhds
      ((tendsto_toU y).comp (continuous_snd.continuousAt (x:= ((x:ℂ),(y:ℂ)))))
  filter_upwards [ht.eventually (eventually_direct_square h)] with p hp
  rw [forward,← s.trans,hp,s.trans,Matrix.mul_assoc,
    show s.T (direct x (toU A p.1)) * _ = 1 from s.forward_mul_backward x p.1,Matrix.mul_one]
theorem continuous_direct (h:segment ℝ (x:ℂ) y ⊆ U A) :
    ContinuousAt (fun p:U A × U A => s.T (direct p.1 p.2)) (x,y):= by
  have ht:ContinuousAt (fun p:U A × U A => ((p.1:ℂ),(p.2:ℂ))) (x,y) :=
    (continuous_fst.subtype_val.prodMk continuous_snd.subtype_val).continuousAt
  refine ((s.analytic_direct h).continuousAt.comp_of_eq ht rfl).congr ?_
  exact .of_forall fun p => by simp only [Function.comp_apply]; rw [toU_coe,toU_coe]
theorem forward_germ (h:segment ℝ (x:ℂ) y ⊆ U A) :
    s.forward x =ᶠ[𝓝 (y:ℂ)] (fun w => s.forward y w * s.T (direct x y)):= by
  filter_upwards [(tendsto_toU y).eventually (eventually_direct_trans h)] with w hw
  rw [forward,forward,← s.trans,hw]
theorem backward_germ (h:segment ℝ (x:ℂ) y ⊆ U A) :
    s.backward x =ᶠ[𝓝 (y:ℂ)] (fun w => s.T (direct y x) * s.backward y w):= by
  rw [segment_symm] at h
  filter_upwards [(tendsto_toU y).eventually (eventually_direct_trans_left h)] with w hw
  rw [backward,backward,← s.trans,hw]
theorem analytic_forward {w:ℂ} (h:segment ℝ (x:ℂ) w ⊆ U A) :
    AnalyticAt ℂ (s.forward x) w:= by
  let y:U A:= ⟨w,h (right_mem_segment ..)⟩
  exact ((s.forward_center y).op_mul analyticAt_const).congr (s.forward_germ (y:= y) h).symm
theorem analytic_backward {w:ℂ} (h:segment ℝ (x:ℂ) w ⊆ U A) :
    AnalyticAt ℂ (s.backward x) w:= by
  let y:U A:= ⟨w,h (right_mem_segment ..)⟩
  exact (analyticAt_const.op_mul (s.backward_center y)).congr (s.backward_germ (y:= y) h).symm
public def Control (R b:ℝ):Prop :=
  ∀ ⦃x y:U A⦄,Edge R x y→ ‖s.T (direct x y)‖ ≤ exp b
theorem exists_control (hR:0 < R):∃ b:ℝ,1 ≤ b ∧ s.Control R b:= by
  have hc:ContinuousOn (fun p:U A × U A => s.T (direct p.1 p.2))
      {p | Edge R p.1 p.2}:= by
    rintro ⟨x,y⟩ hp
    exact (s.continuous_direct (Edge.segment_subset hp)).continuousWithinAt
  obtain ⟨C,hC⟩:= (isCompact_edges A hR).bddAbove_image hc.norm
  refine ⟨max C 1,le_max_right ..,fun x y h => ?_⟩
  exact (hC ⟨(x,y),h,rfl⟩).trans
    ((le_max_left ..).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
variable {s} {b:ℝ}
theorem Control.short (h:s.Control R b) {p:πpath x y} {n:ℕ}
    (hp:Short R n p):‖s.T p‖ ≤ exp (n * b):= by
  induction hp with
  | refl => simpa [s.refl] using opNorm_one_le
  | step _ he ih =>
    rw [s.trans,Nat.cast_add,add_mul,Nat.cast_one,one_mul,
      add_comm,Real.exp_add]
    exact (norm_mul_le ..).trans (mul_le_mul (h he) ih (norm_nonneg _) (Real.exp_nonneg _))
theorem Control.weaken (h:s.Control R b) {b':ℝ} (hb:b ≤ b') :
    s.Control R b' :=
  fun _ _ he => (h he).trans (Real.exp_le_exp.mpr hb)
theorem Control.restrict (h:s.Control R b) {S:ℝ} (hS:0 < S) (hle:S ≤ R) :
    s.Control S b :=
  fun _ _ he => h (he.mono hS hle)
end System
variable {z:ℕ→ U A} {R δ:ℝ} {t i:ℕ}
open Path.Homotopic.Quotient
theorem path_step (z:ℕ→ U A) (i:ℕ) :
    path (i+1) z = (path i z).trans (direct (z i) (z (i+1))):= by
  induction i generalizing z with
  | zero => simp [path]
  | succ i ih =>
    rw [path,ih,← trans_assoc]
    rfl
theorem Chain.edge (hz:Chain R δ t z) (hδ:δ ≤ 1 / R / 2) (hi:i < t) :
    Edge R (z i) (z (i+1)) :=
  .of_dist (hz.inCore hi.le) (hz.inCore hi) ((hz.dist_le hi).trans hδ)
theorem Chain.short (hz:Chain R δ t z) (hδ:δ ≤ 1 / R / 2) (hi:i ≤ t) :
    Short R i (path i z):= by
  induction i with
  | zero => exact Short.refl (hz.inCore hi)
  | succ i ih =>
    rw [path_step]
    exact (ih (Nat.le_of_succ_le hi)).step (hz.edge hδ hi)
namespace System
variable (s:System A ι)
public def along (z:ℕ→ U A) (i:ℕ) (w:ℂ):Matrix ι ι ℂ :=
  s.forward (z i) w * s.T (path i z)
theorem along_zero:s.along z 0 = s.forward (z 0):= by
  ext w
  simp [along,path,s.refl]
theorem along_germ (hz:Chain R δ t z) (hδ:δ ≤ 1 / R / 2) (hi:i < t) :
    s.along z i =ᶠ[𝓝 (z (i+1):ℂ)] s.along z (i+1):= by
  filter_upwards [s.forward_germ (hz.edge hδ hi).segment_subset] with w hw
  rw [along,along,hw,path_step,s.trans,Matrix.mul_assoc]
theorem analytic_along {w:ℂ} (h:segment ℝ (z i:ℂ) w ⊆ U A) :
    AnalyticAt ℂ (s.along z i) w :=
  (s.analytic_forward h).op_mul analyticAt_const
end System
end OAT.Curves.Continuation
end
end
end

-- Curves.Localization.ModerateSpec
section
noncomputable section
open Path.Homotopic.Quotient
namespace OAT.Curves.Kernel
public def extra (A:Finset ℂ):ℕ:= 1000 * (A.card + 2)
section
variable {A:Finset ℂ} {x:U A} {M:Type*}
public def Hol [NormedAddCommGroup M] [NormedSpace ℂ M] (q:∀ y,πpath x y→ M):Prop :=
  ∀ {y} (p:πpath x y),
    AnalyticAt ℂ (fun z => q _ (p.trans (direct y (toU A z)))) (y:ℂ)
end
public class ModerateClaim:Prop where
  extend {A:Finset ℂ} {R:ℝ}
    {M:Type} [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
    {x:U A} {q:∀ y,πpath x y→ M} {d:ℕ} :
    Geometry A R→ InCore R x→ Hol q →
    (∃ C:ℝ,∀ y p,‖q y p‖ ≤ C * (1 + ‖(y:ℂ)‖) ^ d) →
    ∃ P:ℂ→ M,Poly (d + extra A) P ∧ P x = q x (.refl x) ∧
      ∀ y,InCore R y→ ∀ (N:Seminorm ℂ M) (B:ℝ),(∀ p,N (q y p) ≤ B) →
        N (P y) ≤ R ^ extra A * B
variable {A:Finset ℂ} {x:U A}
lemma Hol.smul {M:Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {q:∀ y,πpath x y→ M} (hq:Hol q)
    {D:ℂ→ ℂ} (hD:∀ y:U A,AnalyticAt ℂ D (y:ℂ)) :
    Hol (x:= x) (fun y p => D y • q y p):= by
  intro y p
  refine AnalyticAt.smul ?_ (hq p)
  exact (hD y).congr ((eventually_coe_toU y).mono fun z hz => congrArg D hz.symm)
variable [ModerateClaim] {R:ℝ}
variable {M:Type} [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
lemma ModerateClaim.with_multiplier
    {D:ℂ→ ℂ} (hD:∀ y:U A,AnalyticAt ℂ D (y:ℂ)) (hxD:D x ≠ 0)
    (hg:Geometry A R) (hx:InCore R x)
    {q:∀ y,πpath x y→ M} (hq:Hol q)
    {d:ℕ} (hgr:∃ C:ℝ,∀ (y:U A) p,‖D y‖ * ‖q y p‖ ≤ C * (1 + ‖(y:ℂ)‖) ^ d) :
    ∃ P:ℂ→ M,Poly (d + extra A) P ∧ P x = q x (.refl x) ∧
      ∀ y,InCore R y→ ∀ (N:Seminorm ℂ M) (B:ℝ),(∀ p,N (q y p) ≤ B) →
        N (P y) ≤ R ^ extra A * (‖D y‖ / ‖D x‖) * B:= by
  let f (y:U A) (p:πpath x y):= (D y / D x) • q y p
  have hf:Hol f:= hq.smul (D:= fun z => D z / D x) fun y =>
    (hD y).div analyticAt_const hxD
  have hfgr:∃ C:ℝ,∀ y p,‖f y p‖ ≤ C * (1 + ‖(y:ℂ)‖) ^ d:= by
    obtain ⟨C,hC⟩:= hgr
    refine ⟨C / ‖D x‖,fun y p => ?_⟩
    dsimp only [f]
    rw [norm_smul,norm_div,div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hC y p) (norm_nonneg _)
  obtain ⟨P,hpoly,hPx,hP⟩:= ModerateClaim.extend hg hx hf hfgr
  refine ⟨P,hpoly,?_,?_⟩
  · simpa [f,hxD] using hPx
  · intro y hy N B hB
    rw [mul_assoc]
    apply hP y hy N
    intro p
    dsimp only [f]
    rw [map_smul_eq_mul,norm_div]
    exact mul_le_mul_of_nonneg_left (hB p) (by positivity)
omit [ModerateClaim] in
lemma exists_bound_moderate_multiplier
    {D:ℂ→ ℂ} (hD:∀ y:U A,ContinuousAt D (y:ℂ))
    (hne:∀ y:U A,D y ≠ 0)
    (hR:0 < R) :
    ∃ L:ℝ,0 < L ∧ ∀ x y:U A,InCore R x→ InCore R y →
      R ^ extra A * (‖D y‖ / ‖D x‖) ≤ L:= by
  have hd:Continuous (fun y:U A => D y):= continuous_iff_continuousAt.mpr fun y =>
    (hD y).comp continuous_subtype_val.continuousAt
  have hc:Continuous (fun p:U A × U A => R ^ extra A * (‖D p.2‖ / ‖D p.1‖)) :=
    continuous_const.mul ((hd.comp continuous_snd).norm.div (hd.comp continuous_fst).norm
      (fun _ => norm_ne_zero_iff.mpr (hne _)))
  obtain ⟨L,hL⟩:= ((isCompact_core A hR).prod (isCompact_core A hR)).bddAbove_image hc.continuousOn
  exact ⟨max L 1,lt_max_of_lt_right one_pos,fun x y hx hy =>
    (hL ⟨(x,y),⟨hx,hy⟩,rfl⟩).trans (le_max_left ..)⟩
end OAT.Curves.Kernel
end
end

-- Curves.Localization.Weight
section
open Filter Metric Set
open scoped Topology
noncomputable section
namespace OAT.Curves.Kernel.Poincare
open Disc
variable {A:Finset ℂ} {R:ℝ}
public def holes (A:Finset ℂ) (R:ℝ):Finset ℂ :=
  insert (-(2 * R:ℂ)) (insert (2 * R:ℂ) A)
lemma holes_left (A:Finset ℂ) (R:ℝ):-(2 * R:ℂ) ∈ holes A R:= by
  simp [holes]
lemma holes_right (A:Finset ℂ) (R:ℝ):(2 * R:ℂ) ∈ holes A R:= by
  simp [holes]
lemma holes_sub (A:Finset ℂ) (R:ℝ):A ⊆ holes A R:= by
  intro a ha; simp [holes,ha]
lemma holes_card (A:Finset ℂ) (R:ℝ) :
    (holes A R).card ≤ A.card + 2 :=
  (Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_insert_le ..) _)
private lemma holes_cases (hg:Geometry A R) {a:ℂ} (ha:a ∈ holes A R) :
    (a ∈ A) ∨ (‖a‖ = 2 * R ∧ (a = -(2 * R:ℂ) ∨ a = 2 * R)):= by
  simp only [holes,Finset.mem_insert] at ha
  rcases ha with rfl | rfl | ha
  · simp [abs_of_pos hg.pos]
  · simp [abs_of_pos hg.pos]
  · exact .inl ha
lemma holes_norm (hg:Geometry A R) {a:ℂ} (ha:a ∈ holes A R) :
    ‖a‖ ≤ 2 * R:= by
  rcases holes_cases hg ha with ha' | ha'
  · exact (hg.norm_le ha').trans (by linarith [hg.pos])
  · exact ha'.1.le
private lemma holes_gap (hg:Geometry A R) {a b:ℂ} (ha:‖a‖ ≤ R) (hb:‖b‖ = 2 * R) :
    4 / R ≤ dist a b:= by
  calc
    _ ≤ 1:= (div_le_one hg.pos).mpr (by linarith [hg.large])
    _ ≤ dist a b:= by
      linarith [dist_triangle 0 a b,dist_zero_left a,dist_zero_left b,hg.large]
lemma holes_sep (hg:Geometry A R) {a b:ℂ}
    (ha:a ∈ holes A R) (hb:b ∈ holes A R) (hne:a ≠ b) :
    4 / R ≤ dist a b:= by
  rcases holes_cases hg ha with ha' | ha' <;> rcases holes_cases hg hb with hb' | hb'
  · exact hg.sep ha' hb' hne
  · exact holes_gap hg (by linarith [hg.norm_le ha',hg.pos]) hb'.1
  · rw [dist_comm]; exact holes_gap hg (by linarith [hg.norm_le hb',hg.pos]) ha'.1
  · have he:b = -a:= by
      rcases ha'.2 with rfl | rfl <;> rcases hb'.2 with rfl | rfl <;> first | contradiction | simp
    rw [he,dist_eq_norm,sub_neg_eq_add,← two_mul,norm_mul,Complex.norm_ofNat,ha'.1]
    exact (div_le_one hg.pos |>.mpr (by linarith [hg.large])).trans (by linarith [hg.large])
lemma core_sep (hg:Geometry A R) {x:U A} (hx:InCore R x)
    {a:ℂ} (ha:a ∈ holes A R) :
    1 / R ≤ dist (x:ℂ) a:= by
  rcases holes_cases hg ha with ha' | ha'
  · exact hx.le_dist ha'
  · exact (div_le_div_of_nonneg_right (by norm_num) hg.pos.le).trans
      (holes_gap hg hx.norm_le ha'.1)
public structure Region (A:Finset ℂ) (R:ℝ) (Ω:Set ℂ):Prop where
  geo:Geometry A R
  open_target:IsOpen Ω
  sub:Ω ⊆ U (holes A R)
  margin {y:U A}:InCore R y→ ball (y:ℂ) (1 / R^2) ⊆ Ω
variable {Ω:Set ℂ}
lemma full_region (hg:Geometry A R):Region A R (U (holes A R)) where
  geo:= hg
  open_target:= isOpen_U _
  sub:= subset_rfl
  margin hy a ha ha':= by
    rw [mem_ball,dist_comm] at ha
    exact ha.not_ge ((one_div_le_one_div_of_le hg.pos (le_self_pow₀ hg.one_le (by decide))).trans
      (core_sep hg hy ha'))
lemma Region.core_mem (h:Region A R Ω) {y:U A} (hy:InCore R y) :
    (y:ℂ) ∈ Ω :=
  h.margin hy (mem_ball_self (one_div_pos.mpr (pow_pos h.geo.pos _)))
lemma Region.subU (h:Region A R Ω):Ω ⊆ U A :=
  fun _ hz ha => h.sub hz (holes_sub _ _ ha)
public structure Model (Ω:Set ℂ) (R:ℝ) (h:ℕ) (x:U A) where
  region:Region A R Ω
  four:4 ≤ h
  core_x:InCore R x
  f:ℂ→ ℂ
  cov:Disc.Cover Ω x D f
variable {x:U A} {h:ℕ}
lemma exists_model (hregion:Region A R Ω) (hh:4 ≤ h) (hx:InCore R x) :
    Nonempty (Model Ω R h x):= by
  have hne:-(2 * R:ℂ) ≠ 2 * R:= by
    exact_mod_cast show -(2 * R) ≠ 2 * R by linarith [hregion.geo.pos]
  obtain ⟨f,hf⟩:= exists_cover hregion.open_target (hregion.core_mem hx)
    (fun ha => hregion.sub ha (holes_left _ _)) (fun hb => hregion.sub hb (holes_right _ _)) hne
  exact ⟨⟨hregion,hh,hx,f,hf⟩⟩
public def depth (z:ℂ):ℝ:= -Real.log (1 - ‖z‖)
lemma exp_depth {z:ℂ} (hz:z ∈ D) :
    Real.exp (-depth z) = 1 - ‖z‖:= by
  rw [depth,neg_neg,Real.exp_log (sub_pos.mpr (mem_D.mp hz))]
lemma depth_nonneg {z:ℂ} (hz:z ∈ D):0 ≤ depth z :=
  neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr (mem_D.mp hz).le)
    (sub_le_self _ (norm_nonneg _)))
@[simp] public lemma depth_zero:depth 0 = 0:= by simp [depth]
public def ratio (A:Finset ℂ) (R:ℝ) (x y:ℂ):ℂ :=
  ∏ a ∈ holes A R,((y - a) / (x - a))
private lemma ratio_self {u:ℂ} (hu:u ∈ U (holes A R)) :
    ratio A R u u = 1 :=
  Finset.prod_eq_one fun _ ha =>
    div_self (sub_ne_zero.mpr (fun e => hu (e.symm ▸ ha)))
private lemma ratio_mul {u v:ℂ} (hu:u ∈ U (holes A R)) (hv:v ∈ U (holes A R)) :
    ratio A R u v * ratio A R v u = 1:= by
  rw [ratio,ratio,← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun a ha => ?_
  exact div_mul_div_cancel₀ (sub_ne_zero.mpr (fun e:u = a => hu (e.symm ▸ ha))) |>.trans
    (div_self (sub_ne_zero.mpr (fun e => hv (e.symm ▸ ha))))
public def Decay (A:Finset ℂ) (R:ℝ) (y:ℂ) (δ:ℝ):Prop :=
  δ = 1 ∨ ∃ a ∈ holes A R,δ = dist y a
lemma Decay.nonneg {y:ℂ} {δ:ℝ} (hd:Decay A R y δ):0 ≤ δ:= by
  rcases hd with rfl | ⟨_,-,rfl⟩
  · exact zero_le_one
  · exact dist_nonneg
variable {y:ℂ} {Z δ:ℝ}
private lemma ratio_bound (hg:Geometry A R) (hx:InCore R x)
    (hZ:R ≤ Z) (hy:‖y‖ ≤ Z) (hd:Decay A R y δ) :
    ‖ratio A R x y‖ ≤ Z ^ (3 * (A.card + 2)) * δ:= by
  have Z1:= hg.one_le.trans hZ
  have Zp:= one_pos.trans_le Z1
  have fac (a:ℂ) (ha:a ∈ holes A R) :
      ‖(y - a) / ((x:ℂ) - a)‖ ≤ Z * dist y a:= by
    rw [norm_div,← dist_eq_norm,← dist_eq_norm]
    calc
      _ ≤ dist y a / (1/R) :=
        div_le_div_of_nonneg_left dist_nonneg (one_div_pos.mpr hg.pos) (core_sep hg hx ha)
      _ ≤ _:= by rw [one_div,div_inv_eq_mul,mul_comm]; gcongr
  have fac' (a:ℂ) (ha:a ∈ holes A R) :
      ‖(y - a) / ((x:ℂ) - a)‖ ≤ Z^3:= by
    rw [show Z ^ 3 = Z * Z ^ 2 by ring]
    refine (fac a ha).trans (mul_le_mul_of_nonneg_left ?_ Zp.le)
    calc
      dist y a ≤ 3 * Z:= by linarith [dist_le_norm_add_norm y a,holes_norm hg ha]
      _ ≤ Z^2:= by rw [sq]; gcongr; linarith [hg.large]
  obtain ⟨a,ha,he⟩:∃ a ∈ holes A R,‖(y - a) / ((x:ℂ) - a)‖ ≤ Z^3 * δ:= by
    rcases hd with rfl | ⟨a,ha,rfl⟩
    · exact ⟨_,holes_left A R,by rw [mul_one]; exact fac' _ (holes_left ..)⟩
    · exact ⟨a,ha,(fac a ha).trans
        (mul_le_mul_of_nonneg_right (le_self_pow₀ Z1 (by decide)) dist_nonneg)⟩
  rw [ratio,norm_prod,← Finset.prod_erase_mul _ _ ha]
  calc
    _ ≤ (∏ _b ∈ (holes A R).erase a,Z^3) * (Z^3 * δ):= by
      exact mul_le_mul (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun _ hb => fac' _ (Finset.mem_of_mem_erase hb))) he (norm_nonneg _) (by positivity)
    _ ≤ _:= by
      rw [← mul_assoc,Finset.prod_erase_mul _ (fun _ => Z^3) ha,Finset.prod_const,← pow_mul]
      have:= hd.nonneg
      gcongr; exact holes_card ..
lemma ratio_lower (hg:Geometry A R) (hx:InCore R x)
    {w:U A} (hw:InCore R w) :
    1 ≤ ‖ratio A R x w‖ * R ^ (3 * (A.card + 2)):= by
  have hu:= (full_region hg).core_mem hx
  have hv:= (full_region hg).core_mem hw
  calc
    _ = ‖ratio A R x w‖ * ‖ratio A R w x‖:= by rw [← norm_mul,ratio_mul hu hv,norm_one]
    _ ≤ _:= by
      gcongr
      simpa using ratio_bound hg hw le_rfl hx.norm_le (.inl rfl)
namespace Model
variable (m:Model Ω R h x)
public def weight (z:ℂ):ℂ :=
  (ratio A R x (m.f z) ^ 20 * dslope m.f 0 z / deriv m.f z) ^ h
lemma weight_zero:m.weight 0 = 1:= by
  rw [weight,m.cov.base,ratio_self (m.region.sub (m.region.core_mem m.core_x)),one_pow,
    dslope_same,one_mul,div_self (m.cov.deriv_ne_zero zero_D),one_pow]
lemma weight_diag {z:ℂ} (hz:z ≠ 0) (he:m.f z = x):m.weight z = 0:= by
  rw [weight,dslope_of_ne _ hz,slope_def_field,he,m.cov.base,sub_self,zero_div,
    mul_zero,zero_div,zero_pow (by have:= m.four; omega)]
lemma weight_diff:DifferentiableOn ℂ m.weight D:= by
  have ratio_d:DifferentiableOn ℂ (fun z => ratio A R x (m.f z)) D:= by
    unfold ratio
    exact DifferentiableOn.fun_finsetProd (fun a _ => (m.cov.diff.sub_const _).div_const _)
  exact (((ratio_d.pow _).mul
    ((Complex.differentiableOn_dslope (open_D.mem_nhds zero_D)).mpr m.cov.diff)).div
    (m.cov.diff.deriv open_D) (fun _ => m.cov.deriv_ne_zero)).pow _
variable {z:ℂ}
lemma local_dslope {w:ℂ} (hw:‖w‖ ≤ 1/2000) (hz:z ∈ ball w (1/2000)) :
    ‖dslope m.f w z‖ ≤ R^22:= by
  have hg:= m.region.geo
  have sub:ball w (1/2000) ⊆ ball 0 (1/1000) :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have bound (v:ℂ) (hv:v ∈ ball w (1/2000)):‖m.f v‖ ≤ R^20:= by
    refine schottky_small hg.large m.cov.diff (by rw [m.cov.base]; exact m.core_x.norm_le)
      (fun _ ht e => m.region.sub (m.cov.maps ht) (e.symm ▸ holes_left A R))
      (fun _ ht e => m.region.sub (m.cov.maps ht) (e.symm ▸ holes_right A R))
      (mem_ball_zero_iff.mp (sub hv)).le
  have map:MapsTo m.f (ball w (1/2000)) (closedBall (m.f w) (2 * R^20)) :=
    fun v hv => (dist_le_norm_add_norm _ _).trans
      (by linarith [bound v hv,bound w (mem_ball_self (by norm_num))])
  refine (Complex.norm_dslope_le_div_of_mapsTo_ball
    (m.cov.diff.mono (sub.trans (ball_subset_ball (by norm_num)))) map hz).trans ?_
  have hs:(4000:ℝ) ≤ R^2:= (show (4000:ℝ) ≤ 100^2 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) hg.large _)
  linarith [mul_le_mul_of_nonneg_right hs (pow_nonneg hg.pos.le 20)]
lemma dslope_bound (hZ:R ≤ Z) (hz:‖m.f z‖ ≤ Z) :
    ‖dslope m.f 0 z‖ ≤ Z ^ 22:= by
  have g:= m.region.geo
  rcases lt_or_ge ‖z‖ (1/2000) with h | h
  · exact (m.local_dslope (by norm_num) (mem_ball_zero_iff.mpr h)).trans
      (pow_le_pow_left₀ g.pos.le hZ _)
  · rw [dslope_of_ne _ (norm_pos_iff.mp (by linarith)),slope_def_field,norm_div,sub_zero,
      m.cov.base]
    have Zl:= g.large.trans hZ
    calc
      _ ≤ (Z + Z) / (1/2000):= by
          gcongr
          exact (norm_sub_le ..).trans (add_le_add hz (m.core_x.norm_le.trans hZ))
      _ = Z * 4000:= by ring
      _ ≤ Z * Z^21:= mul_le_mul_of_nonneg_left (calc
          (4000:ℝ) ≤ 100^2:= by norm_num
          _ ≤ Z^2:= by gcongr
          _ ≤ Z^21:= by gcongr <;> linarith) (by linarith)
      _ = _:= by ring
public def mass (z:ℂ):ℝ :=
  ‖m.weight z‖ * Real.exp (depth z * h / 2)
lemma mass_nonneg (z:ℂ):0 ≤ m.mass z:= by
  unfold mass; positivity
lemma norm_weight_le (hz:z ∈ D):‖m.weight z‖ ≤ m.mass z :=
  le_mul_of_one_le_right (norm_nonneg _)
    (Real.one_le_exp (by have:= depth_nonneg hz; positivity))
variable {ρ:ℝ}
private lemma decay_factor (hp:0 < ρ) (sub:ball y ρ ⊆ Ω) (i:Fiber m.f y) :
    (ρ / ‖deriv m.f i.z‖ / 40 * Real.exp (depth i.z / 2)) ^ h ≤
      (ρ / ‖deriv m.f i.z‖ / 40) ^ 2:= by
  set b:= ρ / ‖deriv m.f i.z‖ / 40
  have bp:0 ≤ b:= by unfold b; positivity
  have bd:b ≤ Real.exp (-depth i.z):= by
    have hy:= m.cov.lower_deriv_gap i.mem hp (by rwa [i.overS])
    have dd:= (div_le_iff₀' (norm_pos_iff.mpr (m.cov.deriv_ne_zero i.mem))).mpr hy
    rw [exp_depth i.mem]
    unfold b
    linarith [sq_nonneg (1 - ‖i.z‖),mem_D.mp i.mem]
  have ble (u:ℝ) (hu:u ≤ depth i.z):b * Real.exp u ≤ 1:= by
    calc
      _ ≤ Real.exp (-depth i.z) * Real.exp (depth i.z):= by gcongr
      _ = _:= by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  calc
    _ ≤ (b * Real.exp (depth i.z / 2)) ^ 4 :=
      pow_le_pow_of_le_one (by positivity) (ble _ (by linarith [depth_nonneg i.mem])) m.four
    _ = (b * (b * Real.exp (depth i.z))) ^ 2:= by
      have eq:Real.exp (depth i.z / 2) ^ 2 = Real.exp (depth i.z):= by
        rw [sq,← Real.exp_add,add_halves]
      rw [← eq]; ring
    _ ≤ _:= by
      gcongr
      exact mul_le_of_le_one_right bp (ble _ le_rfl)
lemma sum_mass_of_dslope (hp:0 < ρ) (sub:ball y ρ ⊆ Ω)
    {M:ℝ} (hM:0 ≤ M)
    {S:Finset (Fiber m.f y)} (hs:∀ i ∈ S,‖dslope m.f 0 i.z‖ ≤ M) :
    ∑ i ∈ S,m.mass i.z ≤ (‖ratio A R x y‖ ^ 20 * (M * 40 / ρ)) ^ h:= by
  let C:= ‖ratio A R x y‖ ^ 20 * (M * 40 / ρ)
  have Cp:0 ≤ C:= by unfold C; positivity
  calc
    _ ≤ ∑ i ∈ S,C ^ h * (ρ / ‖deriv m.f i.z‖ / 40) ^ 2:= by
      refine Finset.sum_le_sum fun i hi => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (m.decay_factor hp sub i) (pow_nonneg Cp h))
      rw [mass,weight,norm_pow,norm_div,norm_mul,norm_pow,i.overS,
        show depth i.z * h / 2 = h * (depth i.z / 2) by ring,Real.exp_nat_mul,
        ← mul_pow,← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      calc
        _ ≤ ‖ratio A R x y‖ ^ 20 * M / ‖deriv m.f i.z‖ * Real.exp (depth i.z / 2):= by
          gcongr; exact hs i hi
        _ = _:= by unfold C; field_simp
    _ ≤ C ^ h:= by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (pow_nonneg Cp h) (m.cov.packing hp sub S)
private lemma sum_mass (hp:0 < ρ) (sub:ball y ρ ⊆ Ω)
    (hZ:R ≤ Z) (hy:‖y‖ ≤ Z) (hd:Decay A R y δ)
    (S:Finset (Fiber m.f y)) :
    ∑ i ∈ S,m.mass i.z ≤
      (Z ^ (100 * (A.card + 2)) * δ ^ 20 / ρ) ^ h:= by
  have g:= m.region.geo
  have Z1:= g.one_le.trans hZ
  have Zp:= one_pos.trans_le Z1
  refine le_trans (m.sum_mass_of_dslope hp sub (by positivity)
    (fun i _ => m.dslope_bound hZ (by rwa [i.overS]))) ?_
  have dp:= hd.nonneg
  gcongr
  calc
    _ ≤ (Z ^ (3 * (A.card + 2)) * δ) ^ 20 * (Z ^ 22 * Z / ρ):= by
      gcongr
      · exact ratio_bound g m.core_x hZ hy hd
      · linarith [g.large]
    _ = Z ^ (3 * (A.card + 2) * 20 + 23) * δ ^ 20 / ρ:= by
      rw [mul_pow,pow_add,pow_mul]
      ring
    _ ≤ _:= by gcongr; omega
public def total (y:ℂ):ℝ :=
  ∑' i:Fiber m.f y,m.mass i.z
lemma total_nonneg (y:ℂ):0 ≤ m.total y :=
  tsum_nonneg (fun _ => m.mass_nonneg _)
lemma fiber_empty (hy:y ∉ Ω):IsEmpty (Fiber m.f y) :=
  ⟨fun i => hy (i.overS ▸ m.cov.maps i.mem)⟩
lemma total_out (hy:y ∉ Ω):m.total y = 0:= by
  have:= m.fiber_empty hy
  simp [total]
lemma summable_mass (y:ℂ):Summable (fun i:Fiber m.f y => m.mass i.z):= by
  by_cases hy:y ∈ Ω
  · obtain ⟨_,hp,sub⟩:= Metric.isOpen_iff.mp m.region.open_target y hy
    exact summable_of_sum_le (fun _ => m.mass_nonneg _)
      (m.sum_mass hp sub (le_max_left ..) (le_max_right ..) (.inl rfl))
  · have:= m.fiber_empty hy
    let:Fintype (Fiber m.f y):= Fintype.ofIsEmpty
    exact (hasSum_fintype _).summable
lemma sum_mass_le_total (S:Finset (Fiber m.f y)) :
    ∑ i ∈ S,m.mass i.z ≤ m.total y :=
  (m.summable_mass y).sum_le_tsum _ (fun _ _ => m.mass_nonneg _)
lemma total_bound (hp:0 < ρ) (sub:ball y ρ ⊆ Ω)
    (hZ:R ≤ Z) (hy:‖y‖ ≤ Z) (hd:Decay A R y δ) :
    m.total y ≤ (Z ^ (100 * (A.card + 2)) * δ ^ 20 / ρ) ^ h :=
  (m.summable_mass y).tsum_le_of_sum_le (m.sum_mass hp sub hZ hy hd)
lemma locally_bounded_total (hy:y ∈ Ω) :
    ∃ C:ℝ,∀ᶠ w in 𝓝 y,m.total w ≤ C:= by
  obtain ⟨r,hr,sub⟩:= Metric.isOpen_iff.mp m.region.open_target y hy
  let Z:= max R (‖y‖ + r)
  refine ⟨(Z ^ (100 * (A.card + 2)) * 1 ^ 20 / (r/2)) ^ h,?_⟩
  filter_upwards [ball_mem_nhds y (half_pos hr)] with w hw
  rw [mem_ball] at hw
  exact m.total_bound (half_pos hr) ((ball_subset_ball' (by linarith)).trans sub)
    (le_max_left ..)
    (le_trans (by rw [dist_eq_norm] at hw; linarith [norm_le_norm_sub_add w y]) (le_max_right ..))
    (.inl rfl)
lemma total_core {w:U A} (hw:InCore R w) :
    m.total w ≤ (R ^ (110 * (A.card + 2))) ^ h:= by
  have R1:= m.region.geo.one_le
  have Rp:= one_pos.trans_le R1
  refine (m.total_bound (by positivity) (m.region.margin hw) le_rfl hw.norm_le (.inl rfl)).trans ?_
  rw [one_pow,mul_one,one_div,div_inv_eq_mul,← pow_add]
  gcongr; omega
lemma total_full (full:U (holes A R) ⊆ Ω)
    (hZ:R ≤ Z) (hy:‖y‖ ≤ Z) (hd:Decay A R y δ) :
    m.total y ≤ Z ^ (100 * (A.card + 2) * h) * δ ^ 2:= by
  have Zp:= m.region.geo.pos.trans_le hZ
  by_cases hy':y ∈ Ω
  case neg => rw [m.total_out hy']; positivity
  obtain ⟨a,ha,hmin⟩:= (holes A R).exists_min_image (dist y) ⟨_,holes_left A R⟩
  let d:= min 1 (dist y a)
  have dp:0 < d:= lt_min one_pos (dist_pos.mpr (fun he => m.region.sub hy' (he.symm ▸ ha)))
  have d1:d ≤ 1:= min_le_left ..
  have sd (b) (hb:b ∈ holes A R):d ≤ dist y b :=
    (min_le_right ..).trans (hmin b hb)
  have sub:ball y d ⊆ Ω:= by
    intro z hz
    rw [mem_ball,dist_comm] at hz
    exact full (fun he => hz.not_ge (sd z he))
  have ddec:Decay A R y d:= by
    rcases min_choice 1 (dist y a) with e | e
    · exact .inl e
    · exact .inr ⟨a,ha,e⟩
  have dd:d ≤ δ:= by
    rcases hd with rfl | ⟨_,hb,rfl⟩
    · exact d1
    · exact sd _ hb
  refine (m.total_bound dp sub hZ hy ddec).trans ?_
  rw [mul_div_assoc,show d^20 / d = d^19 by field_simp,mul_pow,← pow_mul,← pow_mul]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_of_le_one dp.le d1 (show 2 ≤ 19 * h by have:= m.four; omega)).trans
      (pow_le_pow_left₀ dp.le dd _)) (by positivity)
private lemma dist_dslope (z:ℂ) :
    dist (m.f z) x = ‖z‖ * ‖dslope m.f 0 z‖:= by
  rw [dist_eq_norm,← m.cov.base,← sub_smul_dslope,norm_smul,sub_zero]
private lemma small_two (g:Geometry A R):1 / R^2 < 1/2000 :=
  one_div_lt_one_div_of_lt (by norm_num)
    (lt_of_lt_of_le (show (2000:ℝ) < 100^2 by norm_num)
      (pow_le_pow_left₀ (by norm_num) g.large _))
variable {s:ℂ→ ℂ}
private lemma small_branch (hs:Branch m.f D (ball (x:ℂ) (1 / R^2)) s)
    (sx:s x = 0) (hz:‖z‖ < 1 / R^24) :
    s (m.f z) = z:= by
  have g:= m.region.geo
  have Rp:= g.pos
  have lt:1 / R^24 < 1/2000 :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ g.one_le (by decide))) (small_two g)
  have sub:ball 0 (1 / R^24) ⊆ D:= ball_subset_ball (by linarith)
  have map:MapsTo m.f (ball 0 (1 / R^24)) (ball (x:ℂ) (1 / R^2)):= by
    intro w hw
    rw [mem_ball,m.dist_dslope]
    have le:= m.local_dslope (by norm_num:‖(0:ℂ)‖ ≤ _) (ball_subset_ball lt.le hw)
    calc
      _ ≤ ‖w‖ * R^22:= by gcongr
      _ < 1 / R^24 * R^22:= by gcongr; exact mem_ball_zero_iff.mp hw
      _ = _:= by field_simp
  exact (m.cov.lift_unique differentiableOn_id (hs.diff.comp (m.cov.diff.mono sub) map)
    (fun _ hw => (hs.rightInv (map hw)).symm) (mem_ball_self (by positivity)) zero_D
    (by rw [Function.comp_apply,m.cov.base,sx]; rfl) (mem_ball_zero_iff.mpr hz)).symm
private lemma off_dslope (hs:Branch m.f D (ball (x:ℂ) (1 / R^2)) s)
    (sx:s x = 0) (hy:dist y x ≤ 1 / overhead R)
    (i:Fiber m.f y) (hne:i.z ≠ s y) :
    ‖dslope m.f 0 i.z‖ ≤ 1 / R^176:= by
  have lo:1 / R^24 ≤ ‖i.z‖:= by
    by_contra! bad
    exact hne ((m.small_branch hs sx bad).symm.trans (congrArg _ i.overS))
  have Rp:= m.region.geo.pos
  rw [← mul_le_mul_iff_right₀ (by positivity:0 < 1 / R^24)]
  calc
    _ ≤ ‖i.z‖ * ‖dslope m.f 0 i.z‖:= by gcongr
    _ ≤ 1 / overhead R:= by rw [← m.dist_dslope,i.overS]; exact hy
    _ = _:= by rw [one_div_mul_one_div,← pow_add]; rfl
private lemma direct_lower (hs:Branch m.f D (ball (x:ℂ) (1 / R^2)) s)
    (sx:s x = 0) (hy:dist y x ≤ 1 / overhead R) (hy':y ∈ ball (x:ℂ) (1 / R^2)) :
    depth (s y) ≤ 1 ∧
      (‖ratio A R x y‖ ^ 20 / R^24) ^ h ≤ ‖m.weight (s y)‖:= by
  have g:= m.region.geo
  have Rp:= g.pos
  have d:= Complex.dist_le_div_mul_dist_of_mapsTo_ball hs.diff
    (R₂:= 1) (by rw [sx]; exact hs.maps.mono_right ball_subset_closedBall) hy'
  rw [sx,dist_zero_right,one_div_one_div] at d
  have ly:‖s y‖ ≤ 1/2000:= by
    refine d.trans (le_trans ?_ (small_two g).le)
    calc
      _ ≤ R^2 * (1 / overhead R):= by gcongr
      _ ≤ R^2 * (1 / R^4) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ g.one_le (by decide))) (by positivity)
      _ = _:= by field_simp
  constructor
  · rw [← neg_le_neg_iff,← Real.exp_le_exp,exp_depth (hs.maps hy'),Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num) |>.mpr (Real.add_one_le_exp 1)).trans
      (by linarith)
  have hi:‖deriv m.f (s y)‖ ≤ R^22:= by
    rw [← dslope_same]
    exact m.local_dslope ly (mem_ball_self (by norm_num))
  have lo:1 / R^2 ≤ ‖dslope m.f 0 (s y)‖:= by
    by_cases e:s y = 0
    · rw [e,dslope_same]
      exact m.cov.lower_deriv zero_D (by positivity)
        (by rw [m.cov.base]; exact m.region.margin m.core_x)
    rw [div_le_iff₀' (by positivity)]
    have ds:= m.dist_dslope (s y)
    rw [hs.rightInv hy'] at ds
    rw [ds] at d
    exact le_of_mul_le_mul_left (by linarith) (norm_pos_iff.mpr e)
  rw [weight,norm_pow,norm_div,norm_mul,norm_pow,hs.rightInv hy']
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have dp:= norm_pos_iff.mpr (m.cov.deriv_ne_zero (hs.maps hy'))
  calc
    _ = ‖ratio A R x y‖ ^ 20 * (1 / R^2) / R^22:= by field_simp
    _ ≤ _:= by gcongr
theorem dominant {w:U A} (hw:InCore R w) (hy:dist x w ≤ 1 / overhead R) :
    (w:ℂ) ∈ ball (x:ℂ) (1 / R^2) ∧
    ∃ (s:ℂ→ ℂ) (i:Fiber m.f w),
      Branch m.f D (ball (x:ℂ) (1 / R^2)) s ∧ s x = 0 ∧ s w = i.z ∧ depth i.z ≤ 1 ∧
      1 ≤ ‖m.weight i.z‖ * (R ^ (110 * (A.card + 2))) ^ h ∧
      ∀ S:Finset (Fiber m.f w),i ∉ S →
        ∑ j ∈ S,‖m.weight j.z‖ ≤ (1/10:ℝ) ^ h * ‖m.weight i.z‖:= by
  have g:= m.region.geo
  have Rp:= g.pos
  rw [dist_comm] at hy
  have hy':(w:ℂ) ∈ ball (x:ℂ) (1 / R^2) :=
    hy.trans_lt (one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_right₀ (by linarith [g.large]) (by decide)))
  obtain ⟨s,hs,sx⟩:= m.cov.branch_at (m.region.margin m.core_x)
    (mem_ball_self (by positivity)) ⟨0,zero_D,m.cov.base⟩
  let i:Fiber m.f w:= ⟨s w,hs.maps hy',hs.rightInv hy'⟩
  obtain ⟨l,lo⟩:= m.direct_lower hs sx hy hy'
  refine ⟨hy',s,i,hs,sx,rfl,l,?_,?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right lo (by positivity))
    rw [← mul_pow]
    apply one_le_pow₀
    calc
      1 ≤ (‖ratio A R x w‖ * R ^ (3 * (A.card + 2))) ^ 20 :=
        one_le_pow₀ (ratio_lower g m.core_x hw)
      _ = ‖ratio A R x w‖ ^ 20 / R^24 * R ^ (24 + 3 * (A.card + 2) * 20):= by
        rw [mul_pow,pow_add,pow_mul R (3 * (A.card + 2)),← mul_assoc,
          div_mul_cancel₀ _ (by positivity)]
      _ ≤ _:= mul_le_mul_of_nonneg_left (pow_le_pow_right₀ g.one_le (by omega)) (by positivity)
  · intro S hS
    have ds (j) (hj:j ∈ S):= m.off_dslope hs sx hy j
      (fun e => hS ((Fiber.ext e:j = i) ▸ hj))
    refine le_trans (Finset.sum_le_sum fun j _ => m.norm_weight_le j.mem) ?_
    refine (m.sum_mass_of_dslope (by positivity) (m.region.margin hw) (by positivity) ds).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (by positivity))
    rw [← mul_pow,mul_comm (1 / 10:ℝ),div_eq_mul_one_div (‖ratio A R x w‖ ^ 20),
      mul_assoc]
    refine pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
    field_simp
    exact le_trans (by norm_num:(40:ℝ)*10 ≤ 100^2)
      ((pow_le_pow_left₀ (by norm_num) g.large _).trans (pow_le_pow_right₀ g.one_le (by decide)))
private lemma finite_cut (y:ℂ) (T:ℝ) :
    {i:Fiber m.f y | depth i.z ≤ T}.Finite:= by
  by_cases hy:y ∈ Ω
  case neg =>
    have:= m.fiber_empty hy
    exact toFinite _
  obtain ⟨r,hr,sub⟩:= Metric.isOpen_iff.mp m.region.open_target y hy
  have sub':closedBall 0 (1 - Real.exp (-T)) ⊆ D :=
    closedBall_subset_ball (by linarith [Real.exp_pos (-T)])
  obtain ⟨C,hC⟩:= (isCompact_closedBall _ _).exists_bound_of_continuousOn
    ((m.cov.diff.deriv open_D).continuousOn.mono sub')
  have summ:= summable_of_sum_le (fun i => by positivity) (m.cov.packing hr sub)
  have ev:∀ᶠ i:Fiber m.f y in cofinite,¬ depth i.z ≤ T:= by
    filter_upwards [summ.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (by positivity:0 < (r / max 1 C / 40)^2))]
      with i hi he
    have b:= hC i.z (mem_closedBall_zero_iff.mpr (by
      linarith [exp_depth i.mem,Real.exp_le_exp.mpr (neg_le_neg he)]))
    have:= norm_pos_iff.mpr (m.cov.deriv_ne_zero i.mem)
    apply not_le_of_gt hi
    gcongr
    exact b.trans (le_max_right ..)
  exact (mem_cofinite.mp ev).subset fun _ he hn => hn he
public def cut (y:ℂ) (T:ℝ):Finset (Fiber m.f y) :=
  (m.finite_cut y T).toFinset
lemma mem_cut {T:ℝ} {i:Fiber m.f y} :
    i ∈ m.cut y T ↔ depth i.z ≤ T:= by simp [cut]
end Model
end OAT.Curves.Kernel.Poincare
end
end

-- Geo.An.Separated
section
section
noncomputable section
open Filter Topology OAT.Analytic CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry
variable {P X Y S:Scheme.{0}}
section Pullback
variable {a:P ⟶ X} {b:P ⟶ Y} {f:X ⟶ S} {g:Y ⟶ S}
  (h:IsPullback a b f g)
public def _root_.CategoryTheory.IsPullback.ptHomeomorph :
    P.pt ℂ ≃ₜ Function.Pullback (f.pt:X.pt ℂ→ _) g.pt :=
  h.isEmbedding_pt.toHomeomorph.trans (.setCongr h.range_pt)
theorem _root_.CategoryTheory.IsPullback.ptHomeomorph_val (z:P.pt ℂ) :
    (h.ptHomeomorph z).1 = (a.pt z,b.pt z):= rfl
variable {k:Reg}
theorem _root_.CategoryTheory.IsPullback.regAt_ptHomeomorph (z:P.pt ℂ) :
    OAT.Analytic.RegAt k h.ptHomeomorph z :=
  regAt_subtype.mpr ((a.regAt_pt z).prodMk (b.regAt_pt z))
theorem _root_.CategoryTheory.IsPullback.regAt_ptHomeomorph_symm
    (w:Function.Pullback (f.pt:X.pt ℂ→ _) g.pt) :
    OAT.Analytic.RegAt k h.ptHomeomorph.symm w:= by
  rw [h.regAt_pt_iff]
  refine (regAt_prod (h:= fun p => (h.ptHomeomorph (h.ptHomeomorph.symm p)).1)).mp ?_
  exact regAt_subtype_val.congr (.of_forall fun p =>
    congrArg Subtype.val (h.ptHomeomorph.apply_symm_apply p).symm)
end Pullback
namespace Scheme.Hom
variable (f:X ⟶ Y) {π:X ⟶ S} {π':Y ⟶ S} {s:S.pt ℂ}
theorem toPullbackDiag_pt :
    toPullbackDiag (f.pt:X.pt ℂ→ _) =
      (IsPullback.of_hasPullback f f).ptHomeomorph ∘ (pullback.diagonal f).pt:= by
  funext x
  apply Subtype.ext
  simp only [Function.comp_apply,IsPullback.ptHomeomorph_val,← pt.pt_comp,
    pullback.diagonal_fst,pullback.diagonal_snd,pt.pt_id]
  rfl
section
variable [AlgebraicGeometry.IsSeparated f]
theorem isSeparatedMap_pt:IsSeparatedMap (f.pt:X.pt ℂ→ _):= by
  rw [isSeparatedMap_iff_isClosedEmbedding,toPullbackDiag_pt]
  exact (Homeomorph.isClosedEmbedding _).comp (isClosedEmbedding_pt _)
theorem isSeparatedMap_an (w:(f ≫ π') = π):IsSeparatedMap (f.an (s:= s) w) :=
  fun x y e => f.isSeparatedMap_pt.comp_right continuous_subtype_val Subtype.val_injective x y
    (congrArg Subtype.val e)
public instance t2Space_an (y:Y.pt ℂ):T2Space (f.An y) where
  t2 x x':= f.isSeparatedMap_pt.comp_right continuous_subtype_val Subtype.val_injective x x'
    (x.2.trans x'.2.symm)
end
public instance _root_.AlgebraicGeometry.Scheme.pt.t2Space [Scheme.IsSeparated X] :
    T2Space (X.pt ℂ) where
  t2 x x':= (terminal.from X).isSeparatedMap_pt x x' (pt.ext (Subsingleton.elim ..))
section
variable [IsOpenImmersion (pullback.diagonal f)]
theorem isLocallyInjective_pt:IsLocallyInjective (f.pt:X.pt ℂ→ _):= by
  rw [IsLocallyInjective_iff_isOpenEmbedding,toPullbackDiag_pt]
  exact (Homeomorph.isOpenEmbedding _).comp (isOpenEmbedding_pt _)
theorem isLocallyInjective_an (w:(f ≫ π') = π):IsLocallyInjective (f.an (s:= s) w):= by
  intro x
  obtain ⟨U,hU,hx,h⟩:= f.isLocallyInjective_pt.comp_right continuous_subtype_val
    Subtype.val_injective x
  exact ⟨U,hU,hx,fun _ hx _ hy e => h hx hy (congrArg Subtype.val e)⟩
theorem discreteTopology_an (y:Y.pt ℂ):DiscreteTopology (f.An y):= by
  rw [discreteTopology_iff_locallyInjective y,
    ← show f.pt ∘ (@Subtype.val _ _:f.An y→ _) = _ from funext (fun x => x.2)]
  exact f.isLocallyInjective_pt.comp_right continuous_subtype_val Subtype.val_injective
end
end Scheme.Hom
end AlgebraicGeometry
end
end
end

-- Curves.Localization.Trace
section
noncomputable section
open Set Filter Metric Path.Homotopic.Quotient
open scoped Topology
namespace OAT.Curves.Kernel.Poincare.Model
open Disc
variable {A:Finset ℂ} {R:ℝ} {Ω:Set ℂ} {x:U A} {h:ℕ}
  (m:Model Ω R h x)
private abbrev pt {y:U A} (i:Fiber m.f y):D:= ⟨i.z,i.mem⟩
private def discMap:C(D,U A) where
  toFun z:= ⟨m.f z,m.region.subU (m.cov.maps z.prop)⟩
  continuous_toFun:= m.cov.diff.continuousOn.domRestrict.subtype_mk _
variable {y w v:U A}
private lemma pt_eq (i:Fiber m.f y):y = m.discMap (m.pt i):= Subtype.ext i.overS.symm
private lemma convex_D:Convex ℝ D:= convex_ball ..
private def link (i:Fiber m.f y) (j:Fiber m.f w):πpath y w :=
  ((segPath (m.pt i) (m.pt j) (convex_D.segment_subset i.mem j.mem)).map
    m.discMap).cast (m.pt_eq i) (m.pt_eq j)
public def origin:Fiber m.f x :=
  ⟨0,zero_D,m.cov.base⟩
public def path (i:Fiber m.f y):πpath x y :=
  m.link m.origin i
private lemma link_eq (i:Fiber m.f y) (j:Fiber m.f w) (p:Path (m.pt i) (m.pt j)) :
    m.link i j = .mk ((p.map m.discMap.continuous).cast (m.pt_eq i) (m.pt_eq j)):= by
  rw [link,mk_cast,mk_map]
  exact congrArg (fun q => (q.map m.discMap).cast (m.pt_eq i) (m.pt_eq j))
    (πpath.allEq_of_convex convex_D _ (.mk p))
private lemma link_trans (i:Fiber m.f y) (j:Fiber m.f w) (k:Fiber m.f v) :
    (m.link i j).trans (m.link j k) = m.link i k:= by
  rw [link,link,link,← πpath.cast_trans,← πpath.map_trans]
  rw [segPath_trans convex_D subset_rfl (m.pt i).prop (m.pt j).prop (m.pt k).prop]
lemma path_origin:m.path m.origin = refl x:= by
  have e:= m.link_trans m.origin m.origin m.origin
  exact πpath.trans_left_cancel _ (e.trans (trans_refl _).symm)
lemma path_trans {B:Set ℂ} (hc:Convex ℝ B) (sub:B ⊆ Ω)
    (hy:(y:ℂ) ∈ B) (hw:(w:ℂ) ∈ B)
    {s:ℂ→ ℂ} (hs:Branch m.f D B s)
    {i:Fiber m.f y} {j:Fiber m.f w} (hi:s y = i.z) (hj:s w = j.z) :
    (m.path i).trans (direct y w) = m.path j:= by
  suffices e:m.link i j = direct y w by
    rw [← e]
    exact m.link_trans m.origin i j
  let S (z:B):D:= ⟨s z,hs.maps z.2⟩
  have cs:Continuous S:= hs.diff.continuousOn.domRestrict.subtype_mk _
  let p:= segPathRep (s:= B) ⟨y,hy⟩ ⟨w,hw⟩ (hc.segment_subset hy hw)
  let q:Path (m.pt i) (m.pt j) :=
    (p.map cs).cast (Subtype.ext hi.symm) (Subtype.ext hj.symm)
  rw [m.link_eq i j q]
  refine eq_direct hc (sub.trans m.region.subU) fun b => ?_
  change m.f (s (p b)) ∈ B
  rw [hs.rightInv (p b).2]
  exact (p b).2
lemma short_of_lift (i:Fiber m.f y)
    {g:unitInterval→ ℂ} (g0:g 0 = 0) (g1:g 1 = i.z)
    (cg:Continuous g) (hg:∀ t,g t ∈ D)
    {n:ℕ} (hn:0 < n) {S:ℝ}
    (h:∀ s t:unitInterval,dist s t ≤ 1 / (n:ℝ) →
      ∀ a b:U A,m.f (g s) = a→ m.f (g t) = b→ Edge S a b) :
    Short S n (m.path i):= by
  let p:Path (m.pt m.origin) (m.pt i) :=
    { toFun:= fun t => ⟨g t,hg t⟩
      continuous_toFun:= cg.subtype_mk _
      source':= Subtype.ext g0
      target':= Subtype.ext g1 }
  rw [path,m.link_eq _ _ p]
  exact short_of_motion hn fun s t d => h s t d _ _ rfl rfl
variable {M:Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
public def term (q:πpath x y→ M) (i:Fiber m.f y):M :=
  m.weight i.z • q (m.path i)
public def fiberSum (q:πpath x y→ M):M :=
  ∑' i,m.term q i
lemma term_origin (q:πpath x x→ M) :
    m.term q m.origin = q (refl x):= by
  rw [term,path_origin]
  simp [origin,m.weight_zero]
lemma term_off_origin (q:πpath x x→ M) (i:Fiber m.f x) (hi:i ≠ m.origin) :
    m.term q i = 0:= by
  rw [term,m.weight_diag (fun e => hi (Fiber.ext e)) i.overS,zero_smul]
lemma fiberSum_diag (q:πpath x x→ M) :
    m.fiberSum q = q (refl x):= by
  rw [fiberSum,tsum_eq_single _ (m.term_off_origin q),m.term_origin]
variable {q:πpath x y→ M} {C:ℝ}
private lemma seminorm_sum {N:Seminorm ℂ M} (hC:0 ≤ C) (s:Finset (Fiber m.f y))
    (hq:∀ i ∈ s,N (q (m.path i)) ≤ Real.exp (depth i.z * h / 2) * C) :
    N (∑ i ∈ s,m.term q i) ≤ m.total y * C:= by
  refine (seminorm_sum_le ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (m.sum_mass_le_total s) hC))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [term,map_smul_eq_mul,mass,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hq i hi) (norm_nonneg _)
lemma seminorm_fiberSum [FiniteDimensional ℂ M]
    (N:Seminorm ℂ M) (hC:0 ≤ C)
    (hq:∀ i,N (q (m.path i)) ≤ Real.exp (depth i.z * h / 2) * C) :
    N (m.fiberSum q) ≤ m.total y * C:= by
  by_cases h:Summable (m.term q)
  · exact le_of_tendsto ((continuous_seminorm N).continuousAt.tendsto.comp h.hasSum)
      (.of_forall fun s => m.seminorm_sum hC s (fun i _ => hq i))
  rw [fiberSum,tsum_eq_zero_of_not_summable h,map_zero]
  exact mul_nonneg (m.total_nonneg y) hC
lemma tail [FiniteDimensional ℂ M]
    (hsum:Summable (m.term q)) (N:Seminorm ℂ M) (hC:0 ≤ C)
    (s:Finset (Fiber m.f y))
    (hq:∀ i ∉ s,N (q (m.path i)) ≤ Real.exp (depth i.z * h / 2) * C) :
    N (m.fiberSum q - ∑ i ∈ s,m.term q i) ≤ m.total y * C:= by
  classical
  refine le_of_tendsto ((continuous_seminorm N).continuousAt.tendsto.comp
    (hsum.hasSum.sub_const _)) ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [Function.comp_apply,← Finset.sum_sdiff_eq_sub ht]
  exact m.seminorm_sum hC _ fun i hi => hq i (Finset.mem_sdiff.mp hi).2
public def Growth (q:πpath x y→ M) (C:ℝ):Prop :=
  ∀ i,‖q (m.path i)‖ ≤ Real.exp (depth i.z * h / 2) * C
omit [NormedSpace ℂ M] in
lemma growth_of_bounded (hC:0 ≤ C) (hq:∀ p,‖q p‖ ≤ C) :
    m.Growth q C :=
  fun i => (hq _).trans (le_mul_of_one_le_left hC
    (Real.one_le_exp (by have:= depth_nonneg i.mem; positivity)))
lemma summable_term [CompleteSpace M] (hq:m.Growth q C) :
    Summable (m.term q):= by
  refine ((m.summable_mass y).mul_right C).of_norm_bounded fun i => ?_
  rw [term,norm_smul,mass,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hq i) (norm_nonneg _)
lemma norm_fiberSum [FiniteDimensional ℂ M] (hC:0 ≤ C) (hq:m.Growth q C) :
    ‖m.fiberSum q‖ ≤ m.total y * C :=
  m.seminorm_fiberSum (normSeminorm ℂ M) hC hq
open Classical in
public def push (q:∀ y,πpath x y→ M) (z:ℂ):M :=
  if h:z ∈ U A then m.fiberSum (q ⟨z,h⟩) else 0
variable {u:∀ y,πpath x y→ M}
lemma push_at (u:∀ y,πpath x y→ M) (v:U A) :
    m.push u v = m.fiberSum (u v) :=
  dif_pos v.prop
lemma push_diag (u:∀ y,πpath x y→ M) :
    m.push u x = u x (refl x):= by
  rw [push_at,fiberSum_diag]
lemma norm_push [FiniteDimensional ℂ M] {z:ℂ}
    (hC:0 ≤ C) (hq:∀ hz:z ∈ U A,m.Growth (u ⟨z,hz⟩) C) :
    ‖m.push u z‖ ≤ m.total z * C:= by
  unfold push
  split
  · exact m.norm_fiberSum hC (hq _)
  · rw [norm_zero]; exact mul_nonneg (m.total_nonneg _) hC
public def Continues (u:∀ y,πpath x y→ M) (V:Set ℂ):Prop :=
  ∀ (y:U A),(y:ℂ) ∈ V→ ∀ p:πpath x y,
    AnalyticAt ℂ (fun z => u _ (p.trans (direct y (toU A z)))) (y:ℂ)
variable {V:Set ℂ}
private lemma continuesOn {B:Set ℂ} (hu:Continues u V)
    (hc:Convex ℝ B) (sub:B ⊆ U A) (sub':B ⊆ V)
    (hy:(y:ℂ) ∈ B) (p:πpath x y) :
    DifferentiableOn ℂ (fun z => u _ (p.trans (direct y (toU A z)))) B:= by
  intro z hz
  let w:U A:= ⟨z,sub hz⟩
  apply DifferentiableAt.differentiableWithinAt
  apply AnalyticAt.differentiableAt
  refine (hu w (sub' hz) (p.trans (direct y w))).congr ?_
  have seg:segment ℝ (y:ℂ) w ⊆ U A:= (hc.segment_subset hy hz).trans sub
  filter_upwards [(tendsto_toU w).eventually (eventually_direct_trans seg)] with b hb
  rw [trans_assoc,hb]
theorem push_diff [CompleteSpace M] {z:ℂ} (hz:z ∈ Ω)
    (hV:V ∈ 𝓝 z) (hu:Continues u V) (hC:0 ≤ C)
    (hgr:∀ᶠ b in 𝓝 z,∀ hb:b ∈ U A,m.Growth (u ⟨b,hb⟩) C) :
    DifferentiableAt ℂ (m.push u) z:= by
  obtain ⟨B,hB⟩:= m.locally_bounded_total hz
  obtain ⟨r,hr,hball⟩:= Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (m.region.open_target.mem_nhds hz) hV) (hB.and hgr))
  have sub:ball z r ⊆ Ω:= fun _ hb => (hball hb).1.1
  have subU:= sub.trans m.region.subU
  let y:U A:= ⟨z,m.region.subU hz⟩
  have hy:(y:ℂ) ∈ ball z r:= mem_ball_self hr
  obtain ⟨s,hs,hsi,equiv⟩:= m.cov.branches hr sub
  let g (i:Fiber m.f y) (b:ℂ) :=
    m.weight (s i b) • u _ ((m.path i).trans (direct y (toU A b)))
  have gd (i):DifferentiableOn ℂ (g i) (ball z r) :=
    (m.weight_diff.comp (hs i).diff (hs i).maps).smul
      (continuesOn hu (convex_ball ..) subU (fun _ hb => (hball hb).1.2) hy (m.path i))
  let F (S:Finset (Fiber m.f y)) (b:ℂ):= ∑ i ∈ S,g i b
  have pt (b:ℂ) (hb:b ∈ ball z r) :
      Tendsto (fun S => F S b) atTop (𝓝 (m.push u b)) ∧
      ∀ S,‖F S b‖ ≤ B * C:= by
    let w:U A:= ⟨b,subU hb⟩
    have gr:m.Growth (u w) C:= (hball hb).2.2 _
    obtain ⟨e,he⟩:∃ e:Fiber m.f y ≃ Fiber m.f w,∀ i,(e i).z = s i w:= equiv w hb
    have eq (i:Fiber m.f y):g i b = m.term (u w) (e i):= by
      change g i w = _
      rw [term,he,← m.path_trans (convex_ball ..) sub hy
        (show (w:ℂ) ∈ _ from hb) (hs i) (hsi i) (he i).symm]
      unfold g
      rw [toU_coe]
    constructor
    · change HasSum (fun i => g i b) (m.push u w)
      simp only [eq,push_at]
      exact e.hasSum_iff.mpr (m.summable_term gr).hasSum
    · intro S
      calc
        ‖F S b‖ = ‖∑ j ∈ S.map e.toEmbedding,m.term (u w) j‖:= by simp [F,eq]
        _ ≤ m.total w * C:= m.seminorm_sum (N:= normSeminorm ℂ M) hC _ (fun _ _ => gr _)
        _ ≤ _:= mul_le_mul_of_nonneg_right (hball hb).2.1 hC
  refine DifferentiableOn.differentiableAt ?_ (ball_mem_nhds z hr)
  refine holomorphic_of_bounded (C:= B * C) isOpen_ball ?_ (fun b hb => (pt b hb).1)
  exact .of_forall fun S =>
    ⟨DifferentiableOn.fun_sum (fun i _ => gd i),fun b hb => (pt b hb).2 S⟩
variable (M₀:Model (U (holes A R)) R 4 x)
private lemma moderate_mass {z:ℂ} {δ:ℝ} (hd:Decay A R z δ) :
    M₀.total z ≤ R ^ extra A * (1 + ‖z‖) ^ extra A * δ ^ 2:= by
  have g:= M₀.region.geo
  rw [← mul_pow]
  have hz:1 ≤ 1 + ‖z‖:= by simp
  have hZ:R ≤ R * (1 + ‖z‖):= le_mul_of_one_le_right g.pos.le hz
  have hZ':‖z‖ ≤ R * (1 + ‖z‖) :=
    (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (zero_le_one.trans hz) g.one_le)
  refine (M₀.total_full subset_rfl hZ hZ' hd).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (g.one_le.trans hZ) (by unfold extra; omega)) (sq_nonneg _)
variable [FiniteDimensional ℂ M]
private lemma moderate_diff {z:ℂ}
    (hV:V ∈ 𝓝 z) (hu:Continues u V) (hC:0 ≤ C)
    (hgr:∀ᶠ b in 𝓝 z,∀ hb:b ∈ U A,M₀.Growth (u ⟨b,hb⟩) C) :
    DifferentiableAt ℂ (M₀.push u) z:= by
  by_cases hz:z ∈ holes A R
  case neg => exact M₀.push_diff hz hV hu hC hgr
  have vz:M₀.push u z = 0:= by
    have h:= M₀.norm_push hC hgr.self_of_nhds
    rw [M₀.total_out (fun hn => hn hz),zero_mul,norm_le_zero_iff] at h
    exact h
  let g (b:ℂ):= R ^ extra A * (1 + ‖b‖) ^ extra A * dist b z * C
  have cg:Continuous g:= by unfold g; fun_prop
  have gz:g z = 0:= by simp [g]
  refine (hasDerivAt_iff_tendsto_slope.mpr
    (squeeze_zero_norm' ?_ (gz ▸ cg.continuousWithinAt.tendsto))).differentiableAt
  filter_upwards [hgr.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with b hb hne
  rw [slope_def_module,vz,sub_zero,norm_smul,norm_inv,← dist_eq_norm,
    inv_mul_le_iff₀ (dist_pos.mpr hne)]
  refine (M₀.norm_push hC hb).trans ?_
  refine (mul_le_mul_of_nonneg_right (M₀.moderate_mass (.inr ⟨z,hz,rfl⟩)) hC).trans ?_
  unfold g
  exact le_of_eq (by ring)
private lemma moderate_poly {d:ℕ} (hu:Hol u) (hC:0 ≤ C)
    (hg:∀ y p,‖u y p‖ ≤ C * (1 + ‖(y:ℂ)‖) ^ d) :
    Poly (d + extra A) (M₀.push u):= by
  have diff:Differentiable ℂ (M₀.push u):= by
    intro z
    refine M₀.moderate_diff univ_mem (fun _ _ => hu)
      (by positivity:0 ≤ C * (1 + (‖z‖ + 1)) ^ d) ?_
    filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖z‖ < ‖z‖ + 1 by simp))] with b hb hb'
    exact M₀.growth_of_bounded (by positivity) fun p => (hg _ p).trans (by gcongr)
  refine Poly.of_growth diff (C:= R ^ extra A * C) (fun z => ?_)
  have ub:= M₀.moderate_mass (z:= z) (.inl rfl)
  refine le_trans (M₀.norm_push (by positivity:0 ≤ C * (1 + ‖z‖) ^ d)
    (fun _ => M₀.growth_of_bounded (by positivity) (hg _))) ?_
  refine (mul_le_mul_of_nonneg_right ub (by positivity)).trans ?_
  rw [pow_add]
  exact le_of_eq (by ring)
end OAT.Curves.Kernel.Poincare.Model
namespace OAT.Curves.Kernel
open Poincare
theorem ModerateClaim.assemblyStep:ModerateClaim:= by
  constructor
  intro A R M _ _ _ x q d hg hx hq hgr
  obtain ⟨C,hC⟩:= hgr
  obtain ⟨m⟩:= exists_model (full_region hg) (h:= 4) le_rfl hx
  refine ⟨m.push q,?_,m.push_diag q,?_⟩
  · exact m.moderate_poly hq (le_max_right C 0) (fun y p =>
      (hC y p).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
  · intro y hy N B hB
    have hB0:0 ≤ B:= (apply_nonneg N _).trans (hB (direct x y))
    rw [m.push_at]
    refine (m.seminorm_fiberSum N hB0 (fun i => (hB _).trans
      (le_mul_of_one_le_left hB0 (Real.one_le_exp (by have:= depth_nonneg i.mem; positivity))))).trans ?_
    refine mul_le_mul_of_nonneg_right ((m.total_core hy).trans ?_) hB0
    rw [← pow_mul]
    exact pow_le_pow_right₀ hg.one_le (by unfold extra; omega)
theorem SeparatorClaim.assemblyStep.{u}:SeparatorClaim.{u}:= by
  intro A S T hrefl htrans x s
  classical
  obtain ⟨R,hg,hx⟩:= ((eventually_geometry A).and (eventually_inCore x)).exists
  obtain ⟨m⟩:= exists_model (full_region hg) (h:= 4) le_rfl hx
  let q (y) (i:S y) (p:πpath x y):ℂ:= if i = T p s then 1 else 0
  have growth (y i):m.Growth (q y i) 1 :=
    m.growth_of_bounded zero_le_one fun p => by unfold q; split <;> simp
  refine ⟨fun y i => m.fiberSum (q y i),?_,?_,?_,?_⟩
  · simp [m.fiberSum_diag,q,hrefl]
  · intro i hi
    simp [m.fiberSum_diag,q,hrefl,hi]
  · intro y i
    let u (w):= q w (T (direct y w) i)
    have hu:Model.Continues u (bubble y):= by
      intro w hw p
      refine (analyticAt_const (v:= u w p)).congr ?_
      have seg:= ((convex_bubble y).segment_subset (self_mem_bubble y) hw).trans
        (bubble_subset y)
      filter_upwards [(tendsto_toU w).eventually (eventually_direct_trans seg)] with b hb
      unfold u q
      rw [← hb,htrans,htrans]
      simp
    have diff:DifferentiableOn ℂ (m.push u) (bubble y):= fun _ hz =>
      (m.moderate_diff ((isOpen_bubble y).mem_nhds hz) hu zero_le_one
        (.of_forall fun _ _ => growth _ _)).differentiableWithinAt
    refine (diff.analyticAt ((isOpen_bubble y).mem_nhds (self_mem_bubble y))).congr ?_
    filter_upwards [eventually_coe_toU y] with b hb
    exact (congrArg (m.push u) hb.symm).trans (m.push_at u _)
  · refine ⟨extra A,R ^ extra A,pow_pos hg.pos _,fun y i => ?_⟩
    refine (m.norm_fiberSum zero_le_one (growth y i)).trans ?_
    simpa using m.moderate_mass (z:= y) (.inl rfl)
end OAT.Curves.Kernel
end
end


namespace OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  OAT.Curves.Continuation.ContinuationClaim

def H2 : Prop :=
  OAT.Curves.Continuation.ContinuationClaim →
  OAT.CurvePeriods.ArcPrimitivesGenerate

theorem main : H1 → H2 → OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1.H1 := by
  exact fun c f => f c

end OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H1_R1
