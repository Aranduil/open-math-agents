import OMAReductions.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
OpenAI, openai/math (Apache-2.0)
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
部分 Lean 移植来自 laurilehtinen，https://github.com/lefttosolve2/open-math-agents/pull/383012
本文按依赖裁剪、重组并修改证明，缩写原命名空间 OAI.NumberTheory.Transcendence 为 OAT。
-/

-- Arith.Local.StdEmb
section
noncomputable section
namespace OAT.Arith.Local
open Cardinal
variable (p:ℕ) [Fact p.Prime]
theorem mk_padic_le_continuum:#(ℚ_[p]) ≤ 𝔠:= by
  let f:ℚ_[p]→ ℚ→ ℝ:= fun x q => dist x q
  have hf:Function.Injective f:= by
    intro x y h
    have H:dist x = dist y :=
      (Padic.denseRange_ratCast p).equalizer (by fun_prop) (by fun_prop) h
    exact dist_eq_zero.mp ((congrFun H y).trans (dist_self _))
  apply (mk_le_of_injective hf).trans
  rw [mk_arrow,mk_real,Cardinal.mkRat,lift_id,lift_id,continuum_power_aleph0]
private theorem embed_domain {R:Type} [CommRing R] [IsDomain R] [CharZero R]
    (h:#R = 𝔠):∃ f:R →+* ℂ,Function.Injective f:= by
  let F:= FractionRing R
  have hF:#F = 𝔠:= (mk_fractionRing R).trans h
  let L:= AlgebraicClosure F
  have hi:= (algebraMap F L).injective
  have hL:#L = 𝔠:= by
    apply le_antisymm _ (hF.ge.trans (mk_le_of_injective hi))
    exact (Algebra.IsAlgebraic.cardinalMk_le_max F L).trans
      (max_le hF.le aleph0_le_continuum)
  obtain ⟨e⟩:= IsAlgClosed.ringEquiv_of_equiv_of_charZero (K:= L) (L:= ℂ)
    (aleph0_lt_continuum.trans_eq hL.symm)
    (Cardinal.eq.mp (hL.trans mk_complex.symm))
  exact ⟨e.toRingHom.comp ((algebraMap F L).comp (algebraMap R F)),
    e.injective.comp (hi.comp (IsFractionRing.injective R F))⟩
private theorem exists_emb :
    ∃ σ:ℚ_[p] →+* ℂ,
      ∃ f:MvPolynomial ℂ ℚ_[p] →+* ℂ,
        Function.Injective f ∧ f.comp MvPolynomial.C = σ:= by
  have h:#(MvPolynomial ℂ ℚ_[p]) = 𝔠:= by
    rw [MvPolynomial.cardinalMk_eq_max,mk_complex,sup_eq_right.mpr (mk_padic_le_continuum p),
      sup_eq_left.mpr aleph0_le_continuum]
  obtain ⟨f,hf⟩:= embed_domain h
  exact ⟨_,f,hf,rfl⟩
section
public def stdEmb:ℚ_[p] →+* ℂ:= (exists_emb p).choose
theorem exists_injective_mvPolynomial_stdEmb :
    ∃ f:MvPolynomial ℂ ℚ_[p] →+* ℂ,Function.Injective f ∧ f.comp MvPolynomial.C = stdEmb p :=
  (exists_emb p).choose_spec
public def stdEmbInt:ℤ_[p] →+* ℂ :=
  (stdEmb p).comp (algebraMap _ _)
theorem stdEmbInt_apply (x:ℤ_[p]):stdEmbInt p x = stdEmb p ↑x:= rfl
theorem stdEmbInt_injective:Function.Injective (stdEmbInt p) :=
  (stdEmb p).injective.comp Subtype.val_injective
end
end OAT.Arith.Local
end
end

-- Curves.Integrals.LocalSolve
section
section
noncomputable section
open Set Topology
namespace OAT.Curves
namespace LocalSolve
variable {X:Type*} {S:X→ Type*}
public structure IsDomain (ok:(∀ x,S x)→ X→ Prop) (U:Set X):Prop where
  existence:∀ x ∈ U,∀ s:S x,∃ f,(∀ y ∈ U,ok f y) ∧ f x = s
  uniqueness:∀ {f g},(∀ y ∈ U,ok f y)→ (∀ y ∈ U,ok g y) →
    ∀ x ∈ U,f x = g x→ ∀ y ∈ U,f y = g y
end LocalSolve
public structure LocalSolve (X:Type*) [TopologicalSpace X] (S:X→ Type*) where
  ok:(∀ x,S x)→ X→ Prop
  domains:∀ x U,IsOpen U→ x ∈ U →
    ∃ V,x ∈ V ∧ IsOpen V ∧ V ⊆ U ∧ LocalSolve.IsDomain ok V
namespace LocalSolve
variable {X:Type*} [TopologicalSpace X] {S:X→ Type*}
  (P:LocalSolve X S) {x y z:X} {U V:Set X} {f g:(x:X)→ S x}
theorem eventually_eq (hU:IsOpen U) (hf:∀ y ∈ U,P.ok f y) (hg:∀ y ∈ U,P.ok g y)
    (hx:x ∈ U) (he:f x = g x):∀ᶠ y in 𝓝 x,f y = g y:= by
  obtain ⟨V,hxV,hV,hVU,h⟩:= P.domains x U hU hx
  exact Filter.eventually_of_mem (hV.mem_nhds hxV)
    (h.uniqueness (fun y hy => hf y (hVU hy)) (fun y hy => hg y (hVU hy)) x hxV he)
public structure Space (P:LocalSolve X S) where
  base:X
  val:S base
public def proj:P.Space→ X:= Space.base
public def graph (f:∀ x,S x) (x:X):P.Space:= ⟨x,f x⟩
public instance:TopologicalSpace P.Space where
  IsOpen W:= ∀ (U:Set X),IsOpen U→ ∀ f,(∀ y ∈ U,P.ok f y) →
    ∀ x ∈ U,P.graph f x ∈ W→ ∀ᶠ y in 𝓝 x,P.graph f y ∈ W
  isOpen_univ:= by simp
  isOpen_inter _ _ hw hw' _ hu _ hf _ hx h :=
    (hw _ hu _ hf _ hx h.1).and (hw' _ hu _ hf _ hx h.2)
  isOpen_sUnion _ h _ hu _ hf _ hx:= by
    rintro ⟨s,hs,hxs⟩
    exact (h s hs _ hu _ hf _ hx hxs).mono fun _ hh => ⟨s,hs,hh⟩
theorem proj_continuous:Continuous P.proj:= by
  apply continuous_def.2
  intro W hW U _ f _ x _ hx
  exact hW.mem_nhds hx
theorem graph_continuous (hU:IsOpen U) (hf:∀ y ∈ U,P.ok f y) :
    ContinuousOn (P.graph f) U:= by
  rw [hU.continuousOn_iff]
  intro x hx
  rw [continuousAt_def]
  intro W hW
  obtain ⟨V,hVW,hV,hxV⟩:= mem_nhds_iff.mp hW
  exact (hV U hU f hf x hx hxV).mono fun _ hh => hVW hh
theorem graph_open (hU:IsOpen U) (hf:∀ y ∈ U,P.ok f y) :
    IsOpen (P.graph f '' U):= by
  rintro V hV g hg x hx ⟨y,hy,h⟩
  have e:y = x:= congrArg P.proj h
  subst y
  have hxfg:f x = g x:= by simpa [graph] using h
  have he:= P.eventually_eq (hU.inter hV)
    (fun y hy => hf y hy.1) (fun y hy => hg y hy.2) ⟨hy,hx⟩ hxfg
  filter_upwards [hU.mem_nhds hy,he] with y hy hef
  exact ⟨y,hy,by simp [graph,hef]⟩
theorem graph_isOpenMap (hU:IsOpen U) (hf:∀ y ∈ U,P.ok f y) :
    IsOpenMap (fun x:U => P.graph f x):= by
  intro V hV
  rw [← image_image]
  exact P.graph_open (hU.isOpenMap_subtype_val V hV)
    (by rintro _ ⟨x,_,rfl⟩; exact hf x x.property)
private lemma isOpenMap_pair {A B C:Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (h:A × B→ C) (hh:∀ b,IsOpenMap fun a => h (a,b)) :
    IsOpenMap h:= by
  intro U hU
  apply isOpen_iff_mem_nhds.2
  rintro _ ⟨⟨a,b⟩,ha,rfl⟩
  have hopen:IsOpen ((fun a => h (a,b)) '' ((fun a => (a,b)) ⁻¹' U)) :=
    hh b _ (hU.preimage (continuous_id.prodMk continuous_const))
  apply Filter.mem_of_superset (hopen.mem_nhds ⟨a,ha,rfl⟩)
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨(u,b),hu,rfl⟩
theorem covering:IsCoveringMap P.proj:= by
  intro x
  obtain ⟨U,hx,hU,_,h⟩:= P.domains x univ isOpen_univ (mem_univ x)
  choose f hf hinit using h.existence x hx
  let j:U × S x→ P.proj ⁻¹' U :=
    fun (y,s) => ⟨P.graph (f s) y,y.property⟩
  have hbij:Function.Bijective j:= by
    constructor
    · rintro ⟨y,s⟩ ⟨z,t⟩ he
      have eq:y = z:= Subtype.ext (congrArg (P.proj ∘ Subtype.val) he)
      subst z
      have eq:f s y = f t y:= by simpa [j,graph] using he
      have eq:= h.uniqueness (hf s) (hf t) y y.property eq x hx
      simpa [hinit] using eq
    · rintro ⟨⟨y,t⟩,hy⟩
      obtain ⟨g,hg,hgy⟩:= h.existence y hy t
      refine ⟨(⟨y,hy⟩,g x),Subtype.ext ?_⟩
      change P.graph (f (g x)) y = _
      have eq:= h.uniqueness (hf (g x)) hg x hx (hinit _) y hy
      simp [graph,eq,hgy]
  let:TopologicalSpace (S x):= ⊥
  have:DiscreteTopology (S x):= ⟨rfl⟩
  have hc:Continuous j:= continuous_prod_of_discrete_right.2 fun s =>
    (P.graph_continuous hU (hf s)).domRestrict.subtype_mk _
  have ho:IsOpenMap j:= isOpenMap_pair _ fun s =>
    (P.graph_isOpenMap hU (hf s)).subtype_mk _
  let e:= (Equiv.ofBijective j hbij).toHomeomorphOfContinuousOpen hc ho
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I:= S x)
  refine ⟨inferInstance,U,hx,hU,hU.preimage P.proj_continuous,e.symm,?_⟩
  intro t
  obtain ⟨a,rfl⟩:= e.surjective t
  rw [e.symm_apply_apply]
  rfl
public def fiber (x:X):S x ≃ P.proj ⁻¹' {x} :=
  Equiv.ofBijective (fun s => ⟨⟨x,s⟩,rfl⟩) <| by
    constructor
    · intro a b he
      have h:= congrArg Subtype.val he
      exact eq_of_heq (Space.mk.inj h).2
    · rintro ⟨⟨y,s⟩,hy⟩
      change y = x at hy
      subst y
      exact ⟨s,rfl⟩
public def transport (p:Path.Homotopic.Quotient x y):S x ≃ S y :=
  (P.fiber x).trans ((Equiv.ofBijective _ (P.covering.monodromy_bijective p)).trans
    (P.fiber y).symm)
theorem fiber_transport (p:Path.Homotopic.Quotient x y) (s:S x) :
    P.fiber y (P.transport p s) = P.covering.monodromy p (P.fiber x s):= by simp [transport]
@[simp]
theorem transport_refl (x:X) (s:S x) :
    P.transport (.refl x) s = s:= (P.fiber x).injective <| by
  rw [P.fiber_transport,P.covering.monodromy_refl,id_eq]
theorem transport_trans (p:Path.Homotopic.Quotient x y)
    (q:Path.Homotopic.Quotient y z) (s:S x) :
    P.transport (p.trans q) s = P.transport q (P.transport p s) :=
  (P.fiber z).injective <| by
    rw [P.fiber_transport,P.covering.monodromy_trans_apply,P.fiber_transport,P.fiber_transport]
theorem transport_solution (p:Path x y) (hU:IsOpen U) (hp:∀ t,p t ∈ U)
    (hf:∀ y ∈ U,P.ok f y):P.transport (.mk p) (f x) = f y:= by
  let q:Path (P.graph f x) (P.graph f y) :=
    p.map' <| (P.graph_continuous hU hf).mono (by rintro _ ⟨t,rfl⟩; exact hp t)
  apply (P.fiber y).injective
  rw [P.fiber_transport]
  apply P.covering.monodromy_eq_of_map_eq (.mk q)
  erw [← Path.Homotopic.Quotient.mk_map,← Path.Homotopic.Quotient.mk_cast]
  rfl
end LocalSolve
end OAT.Curves
end
end
end

-- Curves.Paths.TWordsCore
section
section
noncomputable section
namespace OAT.Curves
public inductive Bound where
  | fin (n:ℕ)
  | top
deriving DecidableEq
variable {α R S T:Type*} {b c:Bound} {m n:ℕ}
namespace Bound
public def Allows (b:Bound) (n:ℕ):Prop :=
  match b with
  | .fin m => n ≤ m
  | .top => True
public instance:Decidable (b.Allows n):= by cases b <;> unfold Allows <;> infer_instance
@[simp] theorem fin_allows:(fin m).Allows n ↔ n ≤ m:= Iff.rfl
@[simp] theorem top_allows:top.Allows n:= trivial
theorem Allows.mono (h:b.Allows n) (hle:m ≤ n):b.Allows m:= by
  cases b
  · exact hle.trans h
  · trivial
@[simp] theorem allows_zero (b:Bound):b.Allows 0:= by cases b <;> simp
public instance:PartialOrder Bound where
  le b c:= ∀ ⦃n⦄,b.Allows n→ c.Allows n
  le_refl _ _:= id
  le_trans _ _ _ hf hg _ h:= hg (hf h)
  le_antisymm b c h g:= by
    cases b <;> cases c
    · rename_i m n
      exact congrArg fin (Nat.le_antisymm (@h m le_rfl) (@g n le_rfl))
    · rename_i m
      exact (Nat.not_succ_le_self m (@g (m+1) trivial)).elim
    · rename_i n
      exact (Nat.not_succ_le_self n (@h (n+1) trivial)).elim
    · rfl
@[simp] theorem le_top (b:Bound):b ≤ top:= fun _ _ => trivial
@[simp] theorem fin_le:fin n ≤ b ↔ b.Allows n :=
  ⟨fun h => @h n le_rfl,fun h _ hi => h.mono hi⟩
theorem Allows.of_le (h:b.Allows n) (hle:b ≤ c):c.Allows n:= hle h
end Bound
public structure BWord (α:Type*) (b:Bound) where
  val:List α
  isLe:b.Allows val.length
deriving DecidableEq
theorem _root_.OAT.Curves.BWord.ext_iff.{_su0} {α:Type _su0} {b:OAT.Curves.Bound} {x y:OAT.Curves.BWord.{_su0} α b}:Eq.{_su0 + 1} x y ↔ Eq.{_su0 + 1} (OAT.Curves.BWord.val.{_su0} x) (OAT.Curves.BWord.val.{_su0} y):= by cases x; cases y; simp
theorem _root_.OAT.Curves.BWord.ext.{_su0} {α:Type _su0} {b:OAT.Curves.Bound} {x y:OAT.Curves.BWord.{_su0} α b}:Eq.{_su0 + 1} (OAT.Curves.BWord.val.{_su0} x) (OAT.Curves.BWord.val.{_su0} y)→ Eq.{_su0 + 1} x y:= by cases x; cases y; intros; simp_all
public instance:CoeOut (BWord α b) (List α):= ⟨BWord.val⟩
public instance:Inhabited (BWord α b):= ⟨⟨[],b.allows_zero⟩⟩
public abbrev Word (α:Type*) (n:ℕ):= BWord α (.fin n)
@[simp] theorem BWord.allows_length (w:BWord α b):b.Allows w.val.length:= w.isLe
@[simp] theorem Word.length_le (w:Word α n):w.val.length ≤ n:= w.isLe
public structure Series (R:Type*) (α:Type*) (b:Bound) where
  ofFn ::
  coeff:BWord α b→ R
public abbrev Words (R:Type*) (α:Type*):= Series R α .top
public abbrev TWords (R:Type*) (α:Type*) (n:ℕ):= Series R α (.fin n)
namespace Series
variable {l:List α}
public def coeffEquiv:Series R α b ≃ (BWord α b→ R) where
  toFun:= coeff
  invFun:= ofFn
theorem coeff_injective:Function.Injective (coeff:Series R α b→ _):= coeffEquiv.injective
public def of (f:List α→ R):Series R α b:= ⟨fun w => f w⟩
section
variable [Zero R] (f:Series R α b)
public def get (l:List α):R:= if h:b.Allows l.length then f.coeff ⟨l,h⟩ else 0
public instance:CoeFun (Series R α b) (fun _ => List α→ R):= ⟨get⟩
@[simp] theorem coeff_eq (w:BWord α b):f.coeff w = f w :=
  by rw [get,dif_pos w.isLe]
theorem apply_long (hl:¬ b.Allows l.length):f l = 0:= dif_neg hl
theorem ext {f g:Series R α b}
    (h:∀ (l:List α),b.Allows l.length→ f l = g l):f = g :=
  coeff_injective <| funext fun w => by rw [coeff_eq,coeff_eq]; exact h _ w.isLe
@[simp] theorem of_apply (p:List α→ R) (hl:b.Allows l.length) :
    (of p:Series R α b) l = p l:= dif_pos hl
@[simp] theorem of_get:(of f:Series R α b) = f :=
  ext fun _ hl => of_apply _ hl
@[simp] theorem ofFn_apply (p:BWord α b→ R) (w:BWord α b) :
    ofFn p w = p w:= (coeff_eq _ w).symm
theorem get_injective:Function.Injective (get:Series R α b→ _) :=
  fun _ _ h => ext fun _ _ => congrFun h _
end
public instance [Zero R]:Zero (Series R α b):= ⟨⟨0⟩⟩
public instance [Zero R]:Inhabited (Series R α b):= ⟨0⟩
public instance [Add R]:Add (Series R α b):= ⟨fun f g => ⟨f.coeff + g.coeff⟩⟩
public instance [Neg R]:Neg (Series R α b):= ⟨fun f => ⟨-f.coeff⟩⟩
public instance [Sub R]:Sub (Series R α b):= ⟨fun f g => ⟨f.coeff - g.coeff⟩⟩
public instance [SMul S R]:SMul S (Series R α b):= ⟨fun s f => ⟨s • f.coeff⟩⟩
public instance [AddCommMonoid R]:AddCommMonoid (Series R α b) :=
  Function.Injective.addCommMonoid coeff coeff_injective rfl
    (fun _ _ => rfl) (fun _ _ => rfl)
public instance [AddCommGroup R]:AddCommGroup (Series R α b) :=
  Function.Injective.addCommGroup coeff coeff_injective rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
public instance [AddCommMonoid R] [Semiring S] [Module S R]:Module S (Series R α b) :=
  Function.Injective.module S (M:= BWord α b→ R)
    { toFun:= coeff,map_zero':= rfl,map_add':= fun _ _ => rfl }
    coeff_injective (fun _ _ => rfl)
public instance [SMul S T] [SMul S R] [SMul T R] [IsScalarTower S T R] :
    IsScalarTower S T (Series R α b) where
  smul_assoc s t f:= coeff_injective <| smul_assoc s t f.coeff
public instance [SMul S R] [SMul T R] [SMulCommClass S T R] :
    SMulCommClass S T (Series R α b) where
  smul_comm s t f:= coeff_injective <| smul_comm s t f.coeff
@[simp] theorem zero_apply [Zero R] (l:List α):(0:Series R α b) l = 0:= by
  unfold get; split <;> rfl
@[simp] theorem add_apply [AddZeroClass R] (f g:Series R α b) (l:List α) :
    (f + g) l = f l + g l:= by
  unfold get; split
  · rfl
  · rw [add_zero]
@[simp] theorem neg_apply [AddGroup R] (f:Series R α b) (l:List α) :
    (-f) l = -f l:= by
  unfold get; split
  · rfl
  · rw [neg_zero]
@[simp] theorem sub_apply [AddGroup R] (f g:Series R α b) (l:List α) :
    (f - g) l = f l - g l:= by
  unfold get; split
  · rfl
  · rw [sub_zero]
@[simp] theorem smul_apply [Zero R] [SMulZeroClass S R] (s:S)
    (f:Series R α b) (l:List α):(s • f) l = s • f l:= by
  unfold get; split
  · rfl
  · rw [smul_zero]
@[simp] theorem sum_apply [AddCommMonoid R] {ι:Type*} (s:Finset ι)
    (f:ι→ Series R α b) (l:List α) :
    (∑ i ∈ s,f i) l = ∑ i ∈ s,f i l :=
  map_sum (⟨⟨fun f => f l,zero_apply l⟩,fun _ _ => add_apply _ _ _⟩ :
    Series R α b →+ R) f s
open scoped Classical in
public def splits (l:List α):Finset (List α × List α) :=
  (Finset.range (l.length + 1)).image (fun i => (l.take i,l.drop i))
@[simp] theorem mem_splits {p:List α × List α} :
    p ∈ splits l ↔ p.1 ++ p.2 = l:= by
  classical
  obtain ⟨x,y⟩:= p
  rw [splits,Finset.mem_image]
  constructor
  · rintro ⟨_,_,h⟩; cases h; simp
  · rintro rfl; exact ⟨x.length,by simp [Nat.lt_succ_iff],by simp⟩
@[simp] theorem splits_nil:splits ([]:List α) = {([],[])}:= by
  classical
  simp [splits]
theorem split_lengths {p:List α × List α} (hp:p ∈ splits l) :
    p.1.length + p.2.length = l.length:= by rw [← mem_splits.mp hp,List.length_append]
theorem allows_split (hl:b.Allows l.length)
    {p:List α × List α} (hp:p ∈ splits l) :
    b.Allows p.1.length ∧ b.Allows p.2.length:= by
  rw [← split_lengths hp] at hl
  exact ⟨hl.mono (Nat.le_add_right ..),hl.mono (Nat.le_add_left ..)⟩
private theorem splits_injOn (l:List α) :
    Set.InjOn (fun i => (l.take i,l.drop i))
      (Finset.range (l.length + 1):Set ℕ):= by
  intro i hi j hj h
  simpa only [List.length_take,
      min_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
      min_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))] using
    congrArg (fun p => p.1.length) h
@[simp] theorem card_splits (l:List α):(splits l).card = l.length + 1:= by
  classical
  rw [splits,Finset.card_image_of_injOn (splits_injOn l),Finset.card_range]
section
variable [AddCommMonoid R]
theorem sum_splits (l:List α) (f:List α × List α→ R) :
    ∑ p ∈ splits l,f p = ∑ i ∈ Finset.range (l.length+1),f (l.take i,l.drop i):= by
  classical
  exact Finset.sum_image (splits_injOn l)
theorem sum_splits_cons (a:α) (l:List α) (f:List α × List α→ R) :
    ∑ p ∈ splits (a::l),f p =
      f ([],a::l) + ∑ p ∈ splits l,f (a::p.1,p.2):= by
  rw [sum_splits,sum_splits,List.length_cons,Finset.sum_range_succ',add_comm]
  simp
theorem sum_splits_assoc (l:List α) (f:List α→ List α→ List α→ R) :
    ∑ p ∈ splits l,∑ q ∈ splits p.1,f q.1 q.2 p.2 =
      ∑ p ∈ splits l,∑ q ∈ splits p.2,f p.1 q.1 q.2:= by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    simp only [sum_splits_cons,splits_nil,Finset.sum_singleton,Finset.sum_add_distrib]
    rw [ih (fun x y z => f (a::x) y z),← add_assoc]
end
section
variable [Semiring R]
public instance:Mul (Series R α b) :=
  ⟨fun f g => of fun l => ∑ p ∈ splits l,f p.1 * g p.2⟩
theorem mul_apply (f g:Series R α b) (hl:b.Allows l.length) :
    (f * g) l = ∑ p ∈ splits l,f p.1 * g p.2 :=
  of_apply _ hl
@[simp] theorem mul_apply_nil (f g:Series R α b) :
    (f * g) [] = f [] * g []:= by simp [mul_apply]
private theorem assoc (f g h:Series R α b):f * g * h = f * (g * h):= by
  apply Series.ext; intro l hl
  rw [mul_apply _ _ hl,mul_apply _ _ hl]
  refine Eq.trans ?_ ((sum_splits_assoc l (fun x y z => f x * g y * h z)).trans ?_)
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [mul_apply _ _ (allows_split hl hp).1,Finset.sum_mul]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [mul_apply _ _ (allows_split hl hp).2,Finset.mul_sum]
    simp_rw [mul_assoc]
public def const (r:R):Series R α b :=
  of (fun l => match l with
    | [] => r
    | _ => 0)
@[simp] theorem const_apply_nil (r:R):(const r:Series R α b) [] = r:= by simp [const]
@[simp] theorem const_apply_cons (r:R) (a:α) (l:List α) :
    (const r:Series R α b) (a::l) = 0:= by
  by_cases h:b.Allows (a :: l).length
  · exact of_apply _ h
  · exact apply_long _ h
theorem const_apply (r:R) (l:List α) :
    (const r:Series R α b) l = if l = [] then r else 0:= by cases l <;> simp
@[simp] theorem const_mul_apply (r:R) (f:Series R α b) (l:List α) :
    (const r * f:Series R α b) l = r * f l:= by
  by_cases h:b.Allows l.length
  · rw [mul_apply _ _ h,Finset.sum_eq_single_of_mem ([],l) (by simp)]
    · simp
    · rintro ⟨_|_,q⟩ hp hne
      · simp only [mem_splits,List.nil_append] at hp; subst q; contradiction
      · simp
  · rw [apply_long _ h,apply_long _ h,mul_zero]
@[simp] theorem mul_const_apply (f:Series R α b) (r:R) (l:List α) :
    (f * const r:Series R α b) l = f l * r:= by
  by_cases h:b.Allows l.length
  · rw [mul_apply _ _ h,Finset.sum_eq_single_of_mem (l,[]) (by simp)]
    · simp
    · rintro ⟨q,_|_⟩ hp hne
      · simp only [mem_splits,List.append_nil] at hp; subst q; contradiction
      · simp
  · rw [apply_long _ h,apply_long _ h,zero_mul]
public instance:One (Series R α b):= ⟨const 1⟩
@[simp] theorem const_zero:const (0:R) = (0:Series R α b):= by apply Series.ext; intro l _; simp [const_apply]
@[simp] theorem const_add (r s:R) :
    const (r+s) = (const r + const s:Series R α b):= by
  apply Series.ext; intro l _
  cases l <;> simp
@[simp] theorem const_one:const (1:R) = (1:Series R α b):= rfl
@[simp] theorem const_mul (r s:R) :
    const (r*s) = (const r * const s:Series R α b):= by
  apply Series.ext; intro l _
  cases l <;> simp
@[simp] theorem one_apply (l:List α):(1:Series R α b) l = if l = [] then 1 else 0 :=
  const_apply 1 l
public instance:Semiring (Series R α b) where
  mul_assoc:= by exact assoc
  one_mul f:= by apply Series.ext; intro _ _; rw [← const_one,const_mul_apply,one_mul]
  mul_one f:= by apply Series.ext; intro _ _; rw [← const_one,mul_const_apply,mul_one]
  zero_mul f:= by apply Series.ext; intro l h; rw [mul_apply _ _ h]; simp
  mul_zero f:= by apply Series.ext; intro l h; rw [mul_apply _ _ h]; simp
  left_distrib f g h:= by
    apply Series.ext; intro l hl
    simp only [add_apply,mul_apply _ _ hl,mul_add,Finset.sum_add_distrib]
  right_distrib f g h:= by
    apply Series.ext; intro l hl
    simp only [add_apply,mul_apply _ _ hl,add_mul,Finset.sum_add_distrib]
  natCast n:= const n
  natCast_zero:= by change const _ = _; simp
  natCast_succ n:= by change const _ = const _ + _; simp
public def C:R →+* Series R α b where
  toFun:= const
  map_add':= const_add
  map_zero':= const_zero
  map_mul':= const_mul
  map_one':= const_one
public instance [CommSemiring S] [Algebra S R]:Algebra S (Series R α b) where
  algebraMap:= C.comp (algebraMap S R)
  commutes' s f:= by
    change (const _ * f:Series R α b) = f * const _
    apply Series.ext; intro _ _; rw [const_mul_apply,mul_const_apply,Algebra.commutes]
  smul_def' s f:= by
    change _ = (const _ * f:Series R α b)
    apply Series.ext; intro _ _; rw [const_mul_apply,smul_apply,Algebra.smul_def]
theorem algebraMap_eq [CommSemiring S] [Algebra S R] (s:S) :
    algebraMap S (Series R α b) s = const (algebraMap S R s):= rfl
@[simp] theorem algebraMap_apply [CommSemiring S] [Algebra S R] (s:S) (l:List α) :
    algebraMap S (Series R α b) s l = if l = [] then algebraMap S R s else 0 :=
  const_apply _ _
@[simp] theorem natCast_apply (n:ℕ) (l:List α) :
    (n:Series R α b) l = if l = [] then (n:R) else 0 :=
  const_apply _ _
public instance [Nontrivial R]:Nontrivial (Series R α b) :=
  ⟨0,1,fun he => by simpa using congrArg (fun f => f []) he⟩
end
public instance [Ring R]:Ring (Series R α b) where
  intCast n:= const n
  intCast_ofNat n:= by change const _ = _; rw [Int.cast_natCast]; rfl
  intCast_negSucc n:= by
    change const _ = - const _
    apply Series.ext; intro l _; cases l <;> simp
@[simp] theorem intCast_apply [Ring R] (n:ℤ) (l:List α) :
    (n:Series R α b) l = if l = [] then (n:R) else 0 :=
  const_apply _ _
section
variable [Semiring R]
@[simp] theorem ofNat_apply (n:ℕ) [n.AtLeastTwo] (l:List α) :
    (ofNat(n):Series R α b) l = if l = [] then ofNat(n) else 0 :=
  natCast_apply n l
open scoped Classical in
public def W (l:List α):Series R α b:= of (fun q => if l = q then 1 else 0)
@[simp] theorem W_apply [DecidableEq α] (l q:List α) :
    (W l:Series R α b) q = if l = q ∧ b.Allows q.length then 1 else 0:= by
  by_cases h:b.Allows q.length
  · rw [W,of_apply _ h]
    by_cases hl:l = q <;> simp [hl,h]
  · rw [apply_long _ h]; simp [h]
theorem W_long (hl:¬ b.Allows l.length):W l = (0:Series R α b):= by
  classical
  apply Series.ext; intro q hq
  have hne:l ≠ q:= by rintro rfl; contradiction
  simp [hne]
@[simp] theorem W_nil:W [] = (1:Series R α b):= by
  classical
  apply Series.ext; intro q _
  cases q <;> simp
@[simp] theorem W_mul_W (l q:List α) :
    (W l * W q:Series R α b) = W (l ++ q):= by
  classical
  apply Series.ext; intro s hs
  rw [mul_apply _ _ hs]
  calc
    _ = ∑ p ∈ splits s,if (l,q) = p then (1:R) else 0:= by
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨h1,h2⟩:= allows_split hs hp
      simp [h1,h2,Prod.ext_iff,and_comm,← ite_and]
    _ = _:= by simp [hs]
public def X (a:α):Series R α b:= W [a]
theorem W_singleton (a:α):(W [a]:Series R α b) = X a:= rfl
@[simp] theorem X_apply [DecidableEq α] (a:α) (q:List α) :
    (X a:Series R α b) q = if [a] = q ∧ b.Allows q.length then 1 else 0 :=
  W_apply _ _
@[simp] theorem X_apply_nil (a:α):(X a:Series R α b) [] = 0:= by
  classical
  simp
theorem W_cons (a:α) (l:List α):W (a :: l) = (X a * W l:Series R α b) :=
  (W_mul_W [a] l).symm
@[simp] theorem prod_X (l:List α) :
    (l.map X).prod = (W l:Series R α b):= by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [List.map_cons,List.prod_cons,ih,W_cons]
end
section
variable [CommSemiring R]
public def aug:Series R α b →ₐ[R] R where
  toFun f:= f []
  map_zero':= by simp
  map_one':= by simp
  map_add':= by simp
  map_mul':= by simp
  commutes':= by simp
theorem aug_apply (f:Series R α b):aug f = f []:= rfl
@[simp] theorem aug_X (a:α):aug (X a:Series R α b) = 0:= X_apply_nil _
@[simp] theorem aug_W (l:List α) :
    aug (W l:Series R α b) = if l = [] then 1 else 0:= by
  classical
  simp [aug_apply]
end
section
variable [Semiring R] [Semiring S] [Semiring T]
public def map (φ:R →+* S):Series R α b →+* Series S α b where
  toFun f:= of (fun l => φ (f l))
  map_zero':= by apply Series.ext; intro _ h; simp [h]
  map_one':= by apply Series.ext; intro _ h; simp [h,apply_ite φ]
  map_add' _ _:= by apply Series.ext; intro _ h; simp [h]
  map_mul' f g:= by
    apply Series.ext; intro _ h
    rw [of_apply _ h,mul_apply _ _ h,mul_apply _ _ h,map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [map_mul,of_apply _ (allows_split h hp).1,of_apply _ (allows_split h hp).2]
@[simp] theorem map_apply (φ:R →+* S) (f:Series R α b) (l:List α) :
    map φ f l = φ (f l):= by
  by_cases h:b.Allows l.length
  · exact of_apply (fun l => φ (f l)) h
  · rw [apply_long _ h,apply_long _ h,map_zero]
@[simp] theorem map_id (f:Series R α b):map (.id R) f = f:= by apply Series.ext; intro _ _; simp
theorem map_map (ψ:S →+* T) (φ:R →+* S) (f:Series R α b) :
    map ψ (map φ f) = map (ψ.comp φ) f:= by apply Series.ext; intro _ _; simp
@[simp] theorem map_W (φ:R →+* S) (l:List α) :
    map φ (W l:Series R α b) = W l:= by
  classical
  apply Series.ext; intro _ _; simp [apply_ite φ]
@[simp] theorem map_X (φ:R →+* S) (a:α) :
    map φ (X a:Series R α b) = X a:= map_W _ _
theorem map_smul_coeff (φ:R →+* S) (r:R) (f:Series R α b) :
    map φ (r • f) = φ r • map φ f:= by apply Series.ext; intro _ _; simp
@[simp] theorem map_const (φ:R →+* S) (r:R) :
    map φ (const r:Series R α b) = const (φ r):= by apply Series.ext; intro l _; cases l <;> simp
theorem map_injective {φ:R →+* S} (h:Function.Injective φ) :
    Function.Injective (map φ:Series R α b→ _):= by
  intro f g he
  apply Series.ext; intro l _
  apply h
  rw [← map_apply,← map_apply,he]
theorem map_surjective {φ:R →+* S} (h:Function.Surjective φ) :
    Function.Surjective (map φ:Series R α b→ _):= by
  intro f
  choose g hg using fun l => h (f l)
  exact ⟨of g,ext fun l hl => by rw [map_apply,of_apply _ hl,hg]⟩
end
public def mapₐ [CommSemiring T] [Semiring R] [Semiring S] [Algebra T R] [Algebra T S]
    (φ:R →ₐ[T] S):Series R α b →ₐ[T] Series S α b where
  __:= map φ.toRingHom
  toFun:= map φ.toRingHom
  commutes' t:= by rw [algebraMap_eq,map_const,algebraMap_eq]; simp
@[simp] theorem mapₐ_apply [CommSemiring T] [Semiring R] [Semiring S]
    [Algebra T R] [Algebra T S] (φ:R →ₐ[T] S) (f:Series R α b) :
    mapₐ φ f = map φ.toRingHom f:= rfl
@[simp] theorem aug_map [CommSemiring R] [CommSemiring S]
    (φ:R →+* S) (f:Series R α b):aug (map φ f) = φ (aug f):= map_apply _ _ _
variable [CommSemiring R]
public def trunc (h:b ≤ c):Series R α c →ₐ[R] Series R α b where
  toFun f:= of f
  map_zero':= by apply Series.ext; intro _ hl; simp [hl]
  map_one':= by apply Series.ext; intro _ hl; simp [hl]
  map_add' _ _:= by apply Series.ext; intro _ hl; simp [hl]
  commutes' _:= by apply Series.ext; intro _ hl; simp [hl]
  map_mul' _ _:= by
    apply Series.ext; intro _ hl
    rw [of_apply _ hl,mul_apply _ _ (hl.of_le h),mul_apply _ _ hl]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [of_apply _ (allows_split hl hp).1,of_apply _ (allows_split hl hp).2]
@[simp] theorem trunc_apply (h:b ≤ c) (f:Series R α c) (hl:b.Allows l.length) :
    trunc h f l = f l:= of_apply _ hl
@[simp] theorem trunc_refl (f:Series R α b):trunc (le_refl b) f = f:= of_get _
@[simp] theorem trunc_trunc {d:Bound} (g:b ≤ c) (h:c ≤ d) (f:Series R α d) :
    trunc g (trunc h f) = trunc (le_trans g h) f:= by
  apply Series.ext; intro _ hl; simp [hl,hl.of_le g]
@[simp] theorem trunc_of (h:b ≤ c) (f:List α→ R) :
    trunc h (of f) = of f:= by
  apply Series.ext; intro _ hl; simp [hl,hl.of_le h]
theorem trunc_surjective (h:b ≤ c) :
    Function.Surjective (trunc h:Series R α c→ _) :=
  fun f => ⟨of f,by rw [trunc_of,of_get]⟩
@[simp] theorem trunc_W (h:b ≤ c) (l:List α) :
    trunc h (W l:Series R α c) = W l:= trunc_of _ _
@[simp] theorem trunc_X (h:b ≤ c) (a:α) :
    trunc h (X a:Series R α c) = X a:= trunc_W _ _
@[simp] theorem trunc_const (h:b ≤ c) (r:R) :
    trunc h (const r:Series R α c) = const r:= trunc_of _ _
@[simp] theorem aug_trunc (h:b ≤ c) (f:Series R α c) :
    aug (trunc h f) = aug f:= trunc_apply _ _ (by simp)
@[simp] theorem trunc_map [CommSemiring S] (h:b ≤ c) (φ:R →+* S)
    (f:Series R α c):trunc h (map φ f) = map φ (trunc h f):= by
  apply Series.ext; intro _ hl; simp [hl]
theorem trunc_ext {f g:Series R α b}
    (h:∀ n (hn:Bound.fin n ≤ b),trunc hn f = trunc hn g):f = g:= by
  apply Series.ext; intro l hl
  have hle:= Bound.fin_le.mpr hl
  rw [← trunc_apply hle f (Bound.fin_allows.mpr le_rfl),h]
  exact trunc_apply _ _ le_rfl
public def ofTrunc (f:∀ n,Bound.fin n ≤ b→ TWords R α n):Series R α b :=
  ofFn (fun w => f w.val.length (Bound.fin_le.mpr w.isLe) w.val)
theorem trunc_ofTrunc (f:∀ n,Bound.fin n ≤ b→ TWords R α n)
    (hf:∀ m n (g:Bound.fin m ≤ .fin n) (h:Bound.fin n ≤ b),
      trunc g (f n h) = f m (g.trans h))
    (n:ℕ) (hn:Bound.fin n ≤ b) :
    trunc hn (ofTrunc f) = f n hn:= by
  apply Series.ext; intro l hl
  have hle:= Bound.fin_le.mpr hl
  rw [trunc_apply _ _ hl,get,dif_pos (hl.of_le hn)]
  change f l.length _ l = _
  rw [← hf _ _ hle hn]
  exact trunc_apply _ _ le_rfl
public abbrev cut (n:ℕ):Words R α →ₐ[R] TWords R α n:= trunc (Bound.le_top _)
theorem cut_ext {f g:Words R α} (h:∀ n,cut n f = cut n g):f = g :=
  trunc_ext fun n _ => h n
end Series
end OAT.Curves
end
end
end

-- Geo.Topos.Defs
section
section
namespace OAT
open CategoryTheory
universe u v
public structure Site where
  Obj:Type u
  [cat:Category.{0} Obj]
  pt:Type u
  ptOver:Obj→ pt→ Type
  map {U V:Obj} (f:U ⟶ V) (p:pt):ptOver U p→ ptOver V p
  map_id {U:Obj} (p:pt) (x:ptOver U p):map (𝟙 U) p x = x
  map_comp {U V W:Obj} (f:U ⟶ V) (g:V ⟶ W) (p:pt) (x:ptOver U p) :
    map ((f ≫ g)) p x = map g p (map f p x)
  inhabited (p:pt):∃ U,Nonempty (ptOver U p)
  refine_pair {p:pt} {U V:Obj} (x:ptOver U p) (y:ptOver V p) :
    ∃ (W:Obj) (z:ptOver W p) (f:W ⟶ U) (g:W ⟶ V),
      map f p z = x ∧ map g p z = y
  refine_eq {U V:Obj} (f g:U ⟶ V) {p:pt} (x:ptOver U p) :
    map f p x = map g p x →
    ∃ (W:Obj) (z:ptOver W p) (i:W ⟶ U),map i p z = x ∧ (i ≫ f) = (i ≫ g)
public noncomputable instance _inst_9602_cat_1.{_su0}:(self:OAT.Site.{_su0})→ CategoryTheory.Category.{0,_su0} (OAT.Site.Obj.{_su0} self):= @_root_.OAT.Site.cat.{_su0}
@[simp] theorem _simp_9602_map_id_2.{_su0}:∀ (self:OAT.Site.{_su0}) {U:OAT.Site.Obj.{_su0} self} (p:OAT.Site.pt.{_su0} self) (x:OAT.Site.ptOver.{_su0} self U p),Eq.{1} (OAT.Site.map.{_su0} self (CategoryTheory.CategoryStruct.id.{0,_su0} U) p x) x:= @_root_.OAT.Site.map_id.{_su0}
@[simp] theorem _simp_9602_map_comp_3.{_su0}:∀ (self:OAT.Site.{_su0}) {U V W:OAT.Site.Obj.{_su0} self} (f:Quiver.Hom.{0,_su0} U V) (g:Quiver.Hom.{0,_su0} V W) (p:OAT.Site.pt.{_su0} self) (x:OAT.Site.ptOver.{_su0} self U p),Eq.{1} (OAT.Site.map.{_su0} self (CategoryTheory.CategoryStruct.comp.{0,_su0} f g) p x) (OAT.Site.map.{_su0} self g p (OAT.Site.map.{_su0} self f p x)):= @_root_.OAT.Site.map_comp.{_su0}
public abbrev Site.Fam (S:Site) (A:S.pt→ Type*) (U:S.Obj) :=
  ∀ p,S.ptOver U p→ A p
public structure Sheets {S:Site.{u}} (A:S.pt→ Type v) where
  Good {U:S.Obj} (s:S.Fam A U):Prop
  res {U V:S.Obj} (f:V ⟶ U) {s:S.Fam A U} (hs:Good s) :
    Good (fun p y => s p (S.map f p y))
  locality {U:S.Obj} {s:S.Fam A U} (h:∀ p (x:S.ptOver U p),
    ∃ (V:S.Obj) (y:S.ptOver V p) (f:V ⟶ U),S.map f p y = x ∧
      Good (fun q z => s q (S.map f q z))):Good s
  exists_good {p:S.pt} (a:A p) :
    ∃ (U:S.Obj) (x:S.ptOver U p) (s:S.Fam A U),Good s ∧ s p x = a
  local_eq {U:S.Obj} {s t:S.Fam A U} (hs:Good s) (ht:Good t)
    {p:S.pt} (x:S.ptOver U p) (h:s p x = t p x) :
    ∃ (V:S.Obj) (y:S.ptOver V p) (f:V ⟶ U),S.map f p y = x ∧
      ∀ q z,s q (S.map f q z) = t q (S.map f q z)
namespace Sheets
variable {S:Site}
variable {A:S.pt→ Type*} {B:S.pt→ Type*} {C:S.pt→ Type*}
public def Global (a:Sheets A) (s:∀ p,A p):Prop :=
  ∀ U,a.Good (U:= U) (fun p _ => s p)
public def Map (a:Sheets A) (b:Sheets B) (f:∀ p,A p→ B p):Prop :=
  ∀ ⦃U⦄ ⦃s:S.Fam A U⦄,a.Good s→ b.Good (fun p x => f p (s p x))
public def Map₂ (a:Sheets A) (b:Sheets B) (c:Sheets C) (f:∀ p,A p→ B p→ C p):Prop :=
  ∀ ⦃U⦄ ⦃s:S.Fam A U⦄ ⦃t:S.Fam B U⦄,
    a.Good s→ b.Good t→ c.Good (fun p x => f p (s p x) (t p x))
public structure Hom (a:Sheets A) (b:Sheets B) where
  app:∀ p,A p→ B p
  map:a.Map b app
theorem _root_.OAT.Sheets.Hom.ext.{_su0,_su1,_su2} {S:OAT.Site.{_su2}} {A:OAT.Site.pt.{_su2} S→ Type _su0} {B:OAT.Site.pt.{_su2} S→ Type _su1} {a:OAT.Sheets.{_su2,_su0} A} {b:OAT.Sheets.{_su2,_su1} B} {x y:OAT.Sheets.Hom.{_su0,_su1,_su2} a b}:Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAT.Sheets.Hom.app.{_su0,_su1,_su2} x) (OAT.Sheets.Hom.app.{_su0,_su1,_su2} y)→ Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} x y:= by cases x; cases y; intros; simp_all
theorem _root_.OAT.Sheets.Hom.ext_iff.{_su0,_su1,_su2} {S:OAT.Site.{_su2}} {A:OAT.Site.pt.{_su2} S→ Type _su0} {B:OAT.Site.pt.{_su2} S→ Type _su1} {a:OAT.Sheets.{_su2,_su0} A} {b:OAT.Sheets.{_su2,_su1} B} {x y:OAT.Sheets.Hom.{_su0,_su1,_su2} a b}:Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} x y ↔ Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAT.Sheets.Hom.app.{_su0,_su1,_su2} x) (OAT.Sheets.Hom.app.{_su0,_su1,_su2} y):= by cases x; cases y; simp
public instance {a:Sheets A} {b:Sheets B} :
    CoeFun (a.Hom b) (fun _ => ∀ p,A p→ B p) :=
  ⟨Hom.app⟩
end Sheets
public structure Sh (S:Site.{u}) where
  carrier:S.pt→ Type v
  sheets:Sheets carrier
variable {S:Site}
public instance {S:Site.{u}}:CoeFun (Sh.{u,v} S) (fun _ => S.pt→ Type v) :=
  ⟨Sh.carrier⟩
public abbrev Sh.Hom (A:Sh S) (B:Sh S):= A.sheets.Hom B.sheets
public structure Geom (S:Site) (T:Site) where
  pt:S.pt→ T.pt
  overS (U:T.Obj):Sheets (S:= S) (fun p => T.ptOver U (pt p))
  map {U V:T.Obj} (f:U ⟶ V) :
    (overS U).Map (overS V) (fun p => T.map f (pt p))
public class Sheets.Additive {A:S.pt→ Type*} [∀ p,AddCommGroup (A p)] (a:Sheets A):Prop where
  zero:a.Global (fun _ => 0)
  add:a.Map₂ a a (fun _ => (· + ·))
  neg:a.Map a (fun _ => (- ·))
public instance {T:Site}:CoeFun (Geom S T) (fun _ => S.pt→ T.pt) :=
  ⟨Geom.pt⟩
public structure AbSh (S:Site.{u}) where
  stalk:S.pt→ AddCommGrpCat.{v}
  sheets:Sheets (fun p => stalk p)
  additive:sheets.Additive
public noncomputable instance _inst_9602_additive_4.{_su0,_su1}:∀ {S:OAT.Site.{_su0}} (self:OAT.AbSh.{_su0,_su1} S),OAT.Sheets.Additive.{_su1,_su0} (OAT.AbSh.sheets.{_su0,_su1} self):= @_root_.OAT.AbSh.additive.{_su0,_su1}
public abbrev AbSh.toSh (A:AbSh S):Sh S:= ⟨_,A.sheets⟩
public structure AbSh.Hom (A:AbSh S) (B:AbSh S) where
  app:∀ p,A.stalk p →+ B.stalk p
  map:A.sheets.Map B.sheets (fun p => app p)
theorem _root_.OAT.AbSh.Hom.ext_iff.{_su0,_su1,_su2} {S:OAT.Site.{_su0}} {A:OAT.AbSh.{_su0,_su1} S} {B:OAT.AbSh.{_su0,_su2} S} {x y:OAT.AbSh.Hom.{_su0,_su1,_su2} A B}:Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} x y ↔ Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAT.AbSh.Hom.app.{_su0,_su1,_su2} x) (OAT.AbSh.Hom.app.{_su0,_su1,_su2} y):= by cases x; cases y; simp
theorem _root_.OAT.AbSh.Hom.ext.{_su0,_su1,_su2} {S:OAT.Site.{_su0}} {A:OAT.AbSh.{_su0,_su1} S} {B:OAT.AbSh.{_su0,_su2} S} {x y:OAT.AbSh.Hom.{_su0,_su1,_su2} A B}:Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAT.AbSh.Hom.app.{_su0,_su1,_su2} x) (OAT.AbSh.Hom.app.{_su0,_su1,_su2} y)→ Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} x y:= by cases x; cases y; intros; simp_all
end OAT
end
end

-- Groups.Affine.Defs
section
noncomputable section
namespace OAT.Groups
open Set Matrix
public class Preaffine (X:Type) where
  coords (X):Subalgebra ℂ (X→ ℂ)
export Preaffine (coords)
public def point {X:Type} [Preaffine X] (x:X):coords X →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ => ℂ) x).comp (coords X).val
public class Affine (X:Type) [Preaffine X]:Prop where
  fg (X):(coords X).FG
  bijective_point (X):Function.Bijective (@point X _)
public def Regular {X Y:Type} [Preaffine X] [Preaffine Y] (f:X→ Y):Prop :=
  ∀ ⦃g:Y→ ℂ⦄,g ∈ coords Y→ g ∘ f ∈ coords X
public def functionPull {X Y:Type} (f:X→ Y):(Y→ ℂ) →ₐ[ℂ] (X→ ℂ) :=
  AlgHom.pi (fun x => Pi.evalAlgHom ℂ (fun _ => ℂ) (f x))
public def Regular.pull {X Y:Type} [Preaffine X] [Preaffine Y]
    {f:X→ Y} (hf:Regular f):coords Y →ₐ[ℂ] coords X :=
  ((functionPull f).comp (coords Y).val).codRestrict (coords X) fun g => hf g.prop
public instance:Preaffine ℂ where
  coords:= Algebra.adjoin ℂ {(id:ℂ→ ℂ)}
public instance {X Y:Type} [Preaffine X] [Preaffine Y]:Preaffine (X × Y) where
  coords:= (coords X).map (functionPull Prod.fst) ⊔ (coords Y).map (functionPull Prod.snd)
public instance {ι:Type} {X:ι→ Type} [∀ i,Preaffine (X i)]:Preaffine (∀ i,X i) where
  coords:= ⨆ i:ι,(coords (X i)).map (functionPull (fun x => x i))
public instance {m n X:Type} [Preaffine X]:Preaffine (Matrix m n X) :=
  inferInstanceAs (Preaffine (m→ n→ X))
public def Preaffine.induced {X Y:Type} [Preaffine Y] (f:X→ Y):Preaffine X where
  coords:= (coords Y).map (functionPull f)
public instance {X:Type} [Preaffine X] {p:X→ Prop}:Preaffine (Subtype p) :=
  .induced Subtype.val
public instance {X:Type} [Monoid X] [Preaffine X]:Preaffine Xˣ :=
  .induced fun (u:Xˣ) => ((u:X),(↑(u⁻¹):X))
public def zariski (X:Type) [Preaffine X]:TopologicalSpace X :=
  TopologicalSpace.generateFrom (Set.range (fun f:coords X => {x | f.val x ≠ 0}))
section
variable {X:Type} [Preaffine X]
public def ZClosed (s:Set X):Prop:= @IsClosed X (zariski X) s
public def ZOpen (s:Set X):Prop:= @IsOpen X (zariski X) s
public def ZConstructible (s:Set X):Prop:= @Topology.IsConstructible X (zariski X) s
public def zClosure (s:Set X):Set X:= @closure X (zariski X) s
public def ZIrreducible (s:Set X):Prop:= @IsIrreducible X (zariski X) s
public def ZConnected (s:Set X):Prop:= @IsConnected X (zariski X) s
public def zdim (s:Set X):ℕ:= (Algebra.trdeg ℂ (coords s)).toNat
end
public abbrev GalC:= ℂ ≃+* ℂ
public class HasSigma (X:Type) where
  twist:GalC→ X→ X
  twist_refl (x:X):twist (.refl _) x = x
  twist_trans (σ τ:GalC) (x:X):twist (σ.trans τ) x = twist τ (twist σ x)
export HasSigma (twist twist_refl twist_trans)
public instance:HasSigma ℂ where
  twist σ x:= σ x
  twist_refl _:= rfl
  twist_trans _ _ _:= rfl
public instance {X Y:Type} [HasSigma X] [HasSigma Y]:HasSigma (X × Y) where
  twist σ p:= (twist σ p.1,twist σ p.2)
  twist_refl _:= Prod.ext (twist_refl _) (twist_refl _)
  twist_trans _ _ _:= Prod.ext (twist_trans _ _ _) (twist_trans _ _ _)
public instance {ι:Type} {X:ι→ Type} [∀ i,HasSigma (X i)]:HasSigma (∀ i,X i) where
  twist σ x i:= twist σ (x i)
  twist_refl _:= funext fun _ => twist_refl _
  twist_trans _ _ _:= funext fun _ => twist_trans _ _ _
public instance {m n X:Type} [HasSigma X]:HasSigma (Matrix m n X) :=
  inferInstanceAs (HasSigma (m→ n→ X))
public instance:HasSigma ℂˣ where
  twist σ u:= Units.map σ.toRingHom.toMonoidHom u
  twist_refl _:= Units.ext rfl
  twist_trans _ _ _:= Units.ext rfl
public instance {n:Type} [Fintype n] [DecidableEq n]:HasSigma (GL n ℂ) where
  twist σ g:= GeneralLinearGroup.map σ.toRingHom g
  twist_refl _:= Units.ext rfl
  twist_trans _ _ _:= Units.ext rfl
public def Fixes (σ:GalC) (K:Type) [Field K] [Algebra K ℂ]:Prop :=
  ∀ x:K,σ (algebraMap K ℂ x) = algebraMap K ℂ x
section
variable (K:Type) [Field K] [Algebra K ℂ]
variable {X Y:Type} [HasSigma X] [HasSigma Y]
public def IsRationalPoint (x:X):Prop :=
  ∀ σ:GalC,Fixes σ K→ twist σ x = x
public def DefinedOver (s:Set X):Prop :=
  ∀ σ:GalC,Fixes σ K→ MapsTo (twist σ) s s
public def EquivariantOver (f:X→ Y):Prop :=
  ∀ σ:GalC,Fixes σ K→ ∀ x,twist σ (f x) = f (twist σ x)
public def RationalOn {s:Set X} (f:s→ Y):Prop :=
  ∀ σ:GalC,Fixes σ K→ ∀ (x:X) hx hx',twist σ (f ⟨x,hx⟩) = f ⟨twist σ x,hx'⟩
variable [Preaffine X]
public def zClosureOver (s:Set X):Set X :=
  zClosure (⋃ σ:GalC,⋃ (_:Fixes σ K),twist σ '' s)
public def rcoords (s:Set X):Subalgebra K (s→ ℂ) where
  carrier:= {f | f ∈ coords s ∧ RationalOn K f}
  add_mem' {_ _} hf hg :=
    ⟨(coords s).add_mem hf.1 hg.1,fun σ h x hx hx' =>
      (map_add σ _ _).trans (congrArg₂ _ (hf.2 σ h x hx hx') (hg.2 σ h x hx hx'))⟩
  mul_mem' {_ _} hf hg :=
    ⟨(coords s).mul_mem hf.1 hg.1,fun σ h x hx hx' =>
      (map_mul σ _ _).trans (congrArg₂ _ (hf.2 σ h x hx hx') (hg.2 σ h x hx hx'))⟩
  algebraMap_mem' k:= ⟨(coords s).algebraMap_mem (algebraMap K ℂ k),
    fun _ h _ _ _ => h k⟩
end
public class RationalFrame (X:Type) [Preaffine X] [HasSigma X]:Prop where
  generated (X):coords X ≤ Algebra.adjoin ℂ {f | f ∈ coords X ∧ EquivariantOver ℚ f}
end OAT.Groups
end
end

-- Groups.MatrixField
section
noncomputable section
namespace OAT.Groups
open Matrix
variable (K:Type*) [Field K] {Ω:Type*} [Field Ω] [Algebra K Ω]
variable {n:Type*} [Fintype n] [DecidableEq n]
public def matrixField (p:GL n Ω):IntermediateField K Ω :=
  IntermediateField.adjoin K (Set.range (fun ij:n × n => p ij.1 ij.2))
variable {K} {p q:GL n Ω} {F:IntermediateField K Ω}
theorem matrixField_le_iff:matrixField K p ≤ F ↔ ∀ i j,p i j ∈ F:= by
  simp [matrixField,IntermediateField.adjoin_le_iff,Set.range_subset_iff]
theorem matrixField_mem (K:Type*) [Field K] [Algebra K Ω] (p:GL n Ω) (i j:n) :
    p i j ∈ matrixField K p :=
  matrixField_le_iff.mp le_rfl i j
theorem matrixField_le_iff_mem_range:matrixField K p ≤ F ↔
    p ∈ (GeneralLinearGroup.map F.val.toRingHom).range:= by
  rw [matrixField_le_iff]
  constructor
  · intro hp
    let u:Matrix n n F:= of (fun i j => ⟨p i j,hp i j⟩)
    have iu:IsUnit u:= by
      rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
      suffices F.val.toRingHom u.det ≠ 0 from ne_zero_of_map this
      rw [RingHom.map_det]
      exact ((Matrix.isUnit_iff_isUnit_det p.val).mp p.isUnit).ne_zero
    exact ⟨iu.unit,Units.ext rfl⟩
  · rintro ⟨u,rfl⟩ i j
    exact (u i j).prop
theorem matrixField_mul_le (hp:matrixField K p ≤ F) (hq:matrixField K q ≤ F) :
    matrixField K (p*q) ≤ F:= by
  rw [matrixField_le_iff_mem_range] at hp hq ⊢
  exact mul_mem hp hq
@[simp] theorem matrixField_inv :
    matrixField K p⁻¹ = matrixField K p:= by
  apply eq_of_forall_ge_iff
  intro F
  rw [matrixField_le_iff_mem_range,matrixField_le_iff_mem_range]
  exact Subgroup.inv_mem_iff _
theorem matrixField_map {Ω':Type*} [Field Ω'] [Algebra K Ω']
    (f:Ω →ₐ[K] Ω') (p:GL n Ω) :
    matrixField K (GeneralLinearGroup.map f.toRingHom p) = (matrixField K p).map f:= by
  unfold matrixField
  rw [IntermediateField.adjoin_map,← Set.range_comp]
  rfl
end OAT.Groups
end
end

-- Shared.FieldDerivation
section
noncomputable section
namespace OAT.FieldDerivation
section
variable {F K E:Type*} [Field F] [Field K] [Field E]
public def prolong [Algebra F K] [Algebra K E] (D:Derivation F K K) :
    K →+* TrivSqZeroExt E E where
  toFun x:= (algebraMap K E x,algebraMap K E (D x))
  map_one':= by ext <;> simp
  map_zero':= by ext <;> simp
  map_add' x y:= by
    simp only [map_add]
    rfl
  map_mul' x y:= by
    apply TrivSqZeroExt.ext
    · exact map_mul (algebraMap K E) x y
    · change algebraMap K E (D (x * y)) =
        algebraMap K E x * algebraMap K E (D y) + algebraMap K E (D x) * algebraMap K E y
      simp [Derivation.leibniz,smul_eq_mul,mul_comm]
public def extract [Algebra F E] (f:E →+* TrivSqZeroExt E E) (fst:∀ x,(f x).fst = x)
    (zero:∀ a:F,(f (algebraMap F E a)).snd = 0):Derivation F E E where
  toFun x:= (f x).snd
  map_add' x y:= by simp
  map_smul' c x:= by simp [Algebra.smul_def,TrivSqZeroExt.snd_mul,fst,zero]
  map_one_eq_zero':= by change (f 1).snd = 0; simp
  leibniz' x y:= by
    change (f (x * y)).snd = x • (f y).snd + y • (f x).snd
    simp [TrivSqZeroExt.snd_mul,fst,smul_eq_mul,mul_comm]
end
private theorem smooth (K E:Type*) [Field K] [Field E] [Algebra K E] [CharZero E] :
    Algebra.FormallySmooth K E:= by
  obtain ⟨ι,x,hx⟩:= exists_isTranscendenceBasis' K E
  have:= hx.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hx.1
private theorem section_of_smooth {A E:Type*} [CommRing A] [Field E] [Algebra A E]
    [Algebra.FormallySmooth A E] (q:A →+* TrivSqZeroExt E E)
    (hq:∀ a,(q a).fst = algebraMap A E a) :
    ∃ f:E →+* TrivSqZeroExt E E,(∀ a,(f a).fst = a) ∧
      ∀ a:A,f (algebraMap A E a) = q a:= by
  let:Algebra A (TrivSqZeroExt E E):= q.toAlgebra
  let π:TrivSqZeroExt E E →ₐ[A] E :=
    { (TrivSqZeroExt.fstHom E E E).toRingHom with commutes':= hq }
  have ep:Function.Surjective π:= fun x => ⟨(x,0),rfl⟩
  have hn:IsNilpotent (RingHom.ker π):= ⟨2,TrivSqZeroExt.kerIdeal_sq E E⟩
  let f:= Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A E) π ep hn
  exact ⟨f.toRingHom,Algebra.FormallySmooth.liftOfSurjective_apply _ π ep hn,f.commutes⟩
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem lift_independent {K E:Type*} [Field K] [Field E] [Algebra K E] [CharZero E]
    {ι:Type*} {x:ι→ E} (hx:AlgebraicIndependent K x) (v:ι→ E)
    (d:K →+* TrivSqZeroExt E E) (hd:∀ a,(d a).fst = algebraMap K E a) :
    ∃ f:E →+* TrivSqZeroExt E E,(∀ a,(f a).fst = a) ∧
      (∀ a:K,f (algebraMap K E a) = d a) ∧ ∀ i,(f (x i)).snd = v i:= by
  let A:= Algebra.adjoin K (Set.range x)
  let L:= IntermediateField.adjoin K (Set.range x)
  have:Algebra.FormallySmooth A L:= .of_isLocalization (nonZeroDivisors A)
  have:Algebra.FormallySmooth L E:= smooth L E
  have:Algebra.FormallySmooth A E:= .comp A L E
  let y:ι→ TrivSqZeroExt E E:= fun i => (x i,v i)
  let φ:= MvPolynomial.eval₂Hom d y
  have hC (r:K):φ (MvPolynomial.C r) = d r:= MvPolynomial.eval₂Hom_C d y r
  have hX (i:ι):φ (MvPolynomial.X i) = y i:= MvPolynomial.eval₂Hom_X' d y i
  let π:= (TrivSqZeroExt.fstHom E E E).toRingHom
  have hh:π.comp φ = (MvPolynomial.aeval x).toRingHom:= by
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa [hC,π] using hd a
    · intro i
      simp [hX,π,y]
      rfl
  let q:A →+* TrivSqZeroExt E E:= φ.comp hx.aevalEquiv.symm.toRingHom
  have eval (p:MvPolynomial ι K):q (hx.aevalEquiv p) = φ p:= by
    change φ (hx.aevalEquiv.symm (hx.aevalEquiv p)) = _
    rw [AlgEquiv.symm_apply_apply]
  have hq (a:A):(q a).fst = algebraMap A E a:= by
    obtain ⟨p,rfl⟩:= hx.aevalEquiv.surjective a
    rw [eval,hx.algebraMap_aevalEquiv]
    exact DFunLike.congr_fun hh p
  obtain ⟨f,hf,hf'⟩:= section_of_smooth q hq
  have hp (p:MvPolynomial ι K):f (MvPolynomial.aeval x p) = φ p:= by
    rw [← hx.algebraMap_aevalEquiv,hf',eval]
  refine ⟨f,hf,?_,?_⟩
  · intro a
    simpa [hC] using hp (MvPolynomial.C a)
  · intro i
    simpa [hX,y] using congrArg TrivSqZeroExt.snd (hp (MvPolynomial.X i))
section
variable {F K E:Type*} [Field F] [Field K] [Field E] [Algebra K E] [CharZero E]
theorem extend_derivation [Algebra F K] [Algebra F E] [IsScalarTower F K E]
    {ι:Type*} {x:ι→ E} (h:AlgebraicIndependent K x) (D:Derivation F K K) (v:ι→ E) :
    ∃ D':Derivation F E E,(∀ a,D' (algebraMap K E a) = algebraMap K E (D a)) ∧
      ∀ i,D' (x i) = v i:= by
  obtain ⟨f,hf,hc,hi⟩:= lift_independent h v (prolong D) (fun _ => rfl)
  have extend (x:K):(f (algebraMap K E x)).snd = algebraMap K E (D x):= by rw [hc]; rfl
  have hz (a:F):(f (algebraMap F E a)).snd = 0:= by
    rw [IsScalarTower.algebraMap_apply F K E,extend,D.map_algebraMap,map_zero]
  exact ⟨extract f hf hz,extend,hi⟩
theorem derivation_of_independent {ι:Type*} {x:ι→ E}
    (hx:AlgebraicIndependent K x) (v:ι→ E) :
    ∃ D:Derivation K E E,∀ i,D (x i) = v i:= by
  obtain ⟨D,_,h⟩:= extend_derivation hx (0:Derivation K K K) v
  exact ⟨D,h⟩
variable {y:E}
theorem deriv_zero_of_isAlgebraic (D:Derivation K E E) (h:IsAlgebraic K y) :
    D y = 0:= by
  have:CharZero K:= CharZero.of_module E
  have hsep:= (minpoly.irreducible h.isIntegral).separable
  have hp:= D.map_aeval (minpoly K y) y
  rw [minpoly.aeval,map_zero,smul_eq_mul] at hp
  exact (mul_eq_zero.mp hp.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ..))
theorem isAlgebraic_iff_deriv_zero:IsAlgebraic K y ↔ ∀ D:Derivation K E E,D y = 0:= by
  refine ⟨fun h D => deriv_zero_of_isAlgebraic D h,fun h => ?_⟩
  by_contra hy
  have hyt:AlgebraicIndependent K (fun _:Unit => y) :=
    algebraicIndependent_unique_type_iff.mpr hy
  obtain ⟨D,hD⟩:= derivation_of_independent hyt (fun _ => 1)
  exact zero_ne_one ((h D).symm.trans (hD ()))
open IntermediateField
variable {s:Set E} {D D':Derivation K E E}
omit [CharZero E] in
private theorem deriv_zero_adjoin (h:∀ x ∈ s,D x = 0) (hy:y ∈ adjoin K s) :
    D y = 0:= by
  induction hy using adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact D.map_algebraMap x
  | add x y _ _ hx hy => rw [map_add,hx,hy,add_zero]
  | mul x y _ _ hx hy => rw [D.leibniz,hx,hy,smul_zero,smul_zero,add_zero]
  | inv x _ hx => rw [D.leibniz_inv,hx,smul_zero]
theorem deriv_zero_of_isAlgebraic_adjoin
    (hy:IsAlgebraic (adjoin K s) y) (h:∀ x ∈ s,D x = 0):D y = 0:= by
  let d:Derivation (adjoin K s) E E:= {
    toFun:= D
    map_add':= map_add D
    map_smul':= by
      intro a x
      change D (a.val * x) = a.val * D x
      rw [D.leibniz,deriv_zero_adjoin h a.property,smul_zero,add_zero,smul_eq_mul]
    map_one_eq_zero':= D.map_one_eq_zero
    leibniz':= D.leibniz }
  exact deriv_zero_of_isAlgebraic d hy
theorem deriv_eq_of_isAlgebraic_adjoin
    (hy:IsAlgebraic (adjoin K s) y) (h:∀ x ∈ s,D x = D' x):D y = D' y:= by
  rw [← sub_eq_zero,← Derivation.sub_apply]
  exact deriv_zero_of_isAlgebraic_adjoin hy fun x hx =>
    by rw [Derivation.sub_apply,sub_eq_zero,h x hx]
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem algebraicIndependent_iff_deriv {ι:Type*} {x:ι→ E} :
    AlgebraicIndependent K x ↔
      ∀ v:ι→ E,∃ D:Derivation K E E,∀ i,D (x i) = v i:= by
  refine ⟨derivation_of_independent,fun h => ?_⟩
  classical
  apply algebraicIndependent_of_finite_type' (algebraMap K E).injective
  intro t _ _ i hi halg
  obtain ⟨D,hD⟩:= h fun j => if j ∈ t then 0 else 1
  have hne:D (x i) ≠ 0:= by rw [hD,if_neg hi]; exact one_ne_zero
  let s:= x '' t
  have his:IsAlgebraic (adjoin K s) (x i) :=
    halg.extendScalars (IsFractionRing.injective (Algebra.adjoin K s) (adjoin K s))
  apply hne
  apply deriv_zero_of_isAlgebraic_adjoin his
  rintro _ ⟨j,hj,rfl⟩
  rw [hD,if_pos hj]
theorem deriv_intertwine_of_isAlgebraic_adjoin
    {L:Type*} [Field L] [Algebra K L] {D₂:Derivation K L L}
    (e:E ≃ₐ[K] L)
    (hy:IsAlgebraic (adjoin K s) y)
    (h:∀ x ∈ s,e (D x) = D₂ (e x)):e (D y) = D₂ (e y):= by
  let d:Derivation K E E:= {
    toFun x:= e.symm (D₂ (e x))
    map_add':= by intros; simp
    map_smul':= by intros; simp
    map_one_eq_zero':= by change e.symm (D₂ (e 1)) = 0; simp
    leibniz':= by
      intro a b
      change e.symm (D₂ (e _)) = a * e.symm (D₂ (e b)) + b * e.symm (D₂ (e a))
      simp [D₂.leibniz,smul_eq_mul] }
  apply e.symm.injective
  rw [e.symm_apply_apply]
  exact deriv_eq_of_isAlgebraic_adjoin (D':= d) hy fun x hx =>
    show D x = e.symm (D₂ (e x)) by rw [← h x hx,e.symm_apply_apply]
end
end OAT.FieldDerivation
end
end

-- Shared.Liouville
section
section
noncomputable section
open Bornology Filter Asymptotics Polynomial
namespace Differentiable
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [CompleteSpace E]
theorem exists_sum_of_isBigO_pow {f:ℂ→ E} {n:ℕ} (h:Differentiable ℂ f)
    (hb:f =O[cobounded ℂ] (· ^ n)) :
    ∃ c:ℕ→ E,∀ z,f z = ∑ i ∈ Finset.range (n + 1),z ^ i • c i:= by
  induction n generalizing f with
  | zero =>
    rw [Metric.cobounded_eq_cocompact] at hb
    obtain ⟨C,hC⟩:= hb.bound
    simp only [pow_zero,norm_one,mul_one] at hC
    obtain ⟨s,hs,ho⟩:= mem_cocompact.mp hC
    obtain ⟨D,hD⟩:= hs.exists_bound_of_continuousOn h.continuous.continuousOn
    have b:Bornology.IsBounded (Set.range f):= by
      refine isBounded_iff_forall_norm_le.mpr ⟨max C D,?_⟩
      rintro _ ⟨z,rfl⟩
      by_cases hz:z ∈ s
      · exact le_max_of_le_right (hD z hz)
      exact le_max_of_le_left (ho hz)
    exact ⟨fun _ => f 0,fun z => by simpa using h.apply_eq_apply_of_bounded b z 0⟩
  | succ n ih =>
    have d:Differentiable ℂ (dslope f 0):= by
      rw [← differentiableOn_univ,Complex.differentiableOn_dslope univ_mem]
      exact h.differentiableOn
    have b:dslope f 0 =O[cobounded ℂ] (· ^ n):= by
      obtain ⟨C,hC⟩:= hb.bound
      refine isBigO_iff.mpr ⟨C + ‖f 0‖,?_⟩
      filter_upwards [hC,tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with z hz h1
      replace h1:1 ≤ ‖z‖:= h1
      rw [← mul_le_mul_iff_right₀ (zero_lt_one.trans_le h1),← norm_smul]
      have e:= sub_smul_dslope f 0 z
      rw [sub_zero] at e
      rw [e,mul_left_comm,← norm_mul,← pow_succ',add_mul]
      apply (norm_sub_le ..).trans
      refine add_le_add hz (le_mul_of_one_le_right (norm_nonneg _) ?_)
      rw [norm_pow]
      exact one_le_pow₀ h1
    obtain ⟨c,hc⟩:= ih d b
    refine ⟨(Nat.casesOn · (f 0) c),fun z => ?_⟩
    rw [Finset.sum_range_succ']
    simp_rw [pow_succ',mul_smul,← Finset.smul_sum,pow_zero,one_smul]
    change f z = z • (∑ i ∈ Finset.range (n + 1),z ^ i • c i) + f 0
    rw [← hc]
    exact (eq_add_of_sub_eq (by simpa using (sub_smul_dslope f 0 z).symm))
theorem exists_polynomial_of_isBigO {f:ℂ→ ℂ} {n:ℕ} (h:Differentiable ℂ f)
    (hb:f =O[cobounded ℂ] (· ^ n)) :
    ∃ p:ℂ[X],p.natDegree ≤ n ∧ ∀ z,f z = p.eval z:= by
  obtain ⟨c,hc⟩:= h.exists_sum_of_isBigO_pow hb
  refine ⟨∑ i ∈ Finset.range (n + 1),monomial i (c i),?_,fun z => ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ (fun i hi =>
      (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  · simp only [hc,smul_eq_mul,eval_finsetSum,eval_monomial,mul_comm]
end Differentiable
end
end
end

-- Curves.Scheme.ComponentSpec
section
section
namespace OAT.Curves
public class CurveComponents:Prop where
  cut {k:Type} [Field k] [CharZero k] [IsAlgClosed k]
    {A:Type} [CommRing A] [Algebra k A] [SmoothCurve k A]
    {ι:k →+* ℂ} (x:Sol ι A) :
    ∃ r:A,IsIdempotentElem r ∧ ∀ y:Sol ι A,y r ≠ 0 ↔ Joined x y
end OAT.Curves
end
end

-- Curves.Paths.TWordsBasis
section
section
noncomputable section
namespace OAT.Curves
variable {α β γ R S T:Type*} {b c d:Bound} {l:List α} {m n:ℕ}
public def Word.equiv:Word α n ≃ (Σ i:Fin (n+1),List.Vector α i.val) where
  toFun w:= ⟨⟨w.val.length,Nat.lt_succ_iff.mpr w.isLe⟩,w.val,rfl⟩
  invFun
    | ⟨i,v⟩ => ⟨v.val,by rw [v.property]; exact Nat.lt_succ_iff.mp i.isLt⟩
  left_inv _:= rfl
  right_inv:= by
    rintro ⟨⟨_,_⟩,l,h⟩
    cases h
    rfl
public instance [Finite α]:Fintype (Word α n):= by
  letI:= Fintype.ofFinite α
  exact Fintype.ofEquiv _ Word.equiv.symm
theorem Word.card [Fintype α] :
    Fintype.card (Word α n) =
      ∑ i:Fin (n+1),Fintype.card α ^ i.val:= by
  rw [Fintype.card_congr Word.equiv]
  simp
namespace Series
public instance [Finite α] [Finite R]:Fintype (TWords R α n):= by
  classical
  letI:= Fintype.ofFinite R
  exact Fintype.ofEquiv _ coeffEquiv.symm
theorem card [Finite α] [Fintype R] :
    Fintype.card (TWords R α n) = Fintype.card R ^ Fintype.card (Word α n):= by
  classical
  rw [Fintype.card_congr coeffEquiv,Fintype.card_fun]
section
variable (S) [Semiring S] [AddCommMonoid R] [Module S R]
public def coeffEquivₗ:Series R α b ≃ₗ[S] (BWord α b→ R) where
  __:= coeffEquiv
  map_add' _ _:= rfl
  map_smul' _ _:= rfl
@[simp] theorem coeffEquivₗ_apply (f:Series R α b):coeffEquivₗ S f = f.coeff:= rfl
@[simp] theorem coeffEquivₗ_symm_apply (f:BWord α b→ R) :
    (coeffEquivₗ S).symm f = ofFn f:= rfl
public def coeffₗ (l:List α):Series R α b →ₗ[S] R where
  toFun f:= f l
  map_add' _ _:= add_apply ..
  map_smul' _ _:= smul_apply ..
@[simp] theorem coeffₗ_apply (l:List α) (f:Series R α b):coeffₗ S l f = f l:= rfl
public instance [Finite α] [Module.Finite S R]:Module.Finite S (TWords R α n) :=
  Module.Finite.equiv (coeffEquivₗ S).symm
end
theorem W_of_length_gt [Semiring R] (hl:n < l.length) :
    W l = (0:TWords R α n):= W_long (by simpa using hl)
theorem apply_of_length_gt [Zero R] (f:TWords R α n) (hl:n < l.length) :
    f l = 0:= apply_long _ (by simpa using hl)
section
variable [Semiring R] [Finite α]
public def basis (R α:Type*) [Semiring R] [Finite α] (n:ℕ) :
    Module.Basis (Word α n) R (TWords R α n) :=
  Module.Basis.ofEquivFun (coeffEquivₗ R)
public instance:Module.Free R (TWords R α n):= Module.Free.of_basis (basis R α n)
@[simp] theorem basis_repr (f:TWords R α n) (w:Word α n) :
    (basis R α n).repr f w = f w:= by
  simp [basis,Module.Basis.ofEquivFun_repr_apply]
@[simp] theorem basis_equivFun :
    (basis R α n).equivFun = coeffEquivₗ R:= Module.Basis.equivFun_ofEquivFun _
@[simp] theorem basis_apply (w:Word α n) :
    basis R α n w = W w:= by
  classical
  apply (basis R α n).ext_elem
  intro q
  rw [Module.Basis.repr_self_apply,basis_repr,W_apply]
  simp [BWord.ext_iff]
theorem sum_W (f:TWords R α n) :
    ∑ w:Word α n,f w • W w = f:= by
  simpa using (basis R α n).sum_repr f
theorem induction {P:TWords R α n→ Prop}
    (zero:P 0) (add:∀ f g,P f→ P g→ P (f+g))
    (smul:∀ (r:R) f,P f→ P (r • f))
    (word:∀ (l:List α),l.length ≤ n→ P (W l))
    (f:TWords R α n):P f:= by
  rw [← sum_W f]
  exact Finset.sum_induction _ _ add zero (fun w _ => smul _ _ (word _ w.isLe))
variable {M:Type*} [AddCommMonoid M] [Module R M]
theorem linear_ext {f g:TWords R α n →ₗ[R] M}
    (h:∀ (l:List α),l.length ≤ n→ f (W l) = g (W l)):f = g :=
  (basis R α n).ext fun w => by rw [basis_apply]; exact h _ w.isLe
public def constr (x:Word α n→ M):TWords R α n →ₗ[R] M :=
  (basis R α n).constr ℕ x
@[simp] theorem constr_W (x:Word α n→ M) (hl:l.length ≤ n) :
    (constr x:TWords R α n →ₗ[R] M) (W l) = x ⟨l,hl⟩:= by
  simpa [constr] using (basis R α n).constr_basis ℕ x ⟨l,hl⟩
theorem constr_apply (x:Word α n→ M) (f:TWords R α n) :
    constr x f = ∑ w:Word α n,f w • x w:= by
  simp [constr]
end
section
variable [CommSemiring R] [Finite α] [Semiring S] [Algebra R S]
theorem alg_ext {f g:TWords R α n →ₐ[R] S}
    (h:∀ a,f (X a) = g (X a)):f = g:= by
  apply AlgHom.toLinearMap_injective
  refine linear_ext fun l hl => ?_
  clear hl
  change f (W l) = g (W l)
  induction l with
  | nil => simp
  | cons a l ih => rw [W_cons,map_mul,map_mul,h,ih]
variable (x:α→ S) (hx:∀ (l:List α),n < l.length→ (l.map x).prod = 0)
include hx
private theorem eval_aux (l:List α) :
    constr (fun w => (w.val.map x).prod) (W l:TWords R α n) = (l.map x).prod:= by
  by_cases h:l.length ≤ n
  · rw [constr_W _ h]
  · rw [W_of_length_gt (Nat.lt_of_not_ge h),map_zero,hx _ (Nat.lt_of_not_ge h)]
public def eval:TWords R α n →ₐ[R] S :=
  .ofLinearMap (constr (fun w => (w.val.map x).prod))
    (by rw [← W_nil,eval_aux x hx]; rfl)
    (by
      intro f g
      induction f using Series.induction with
      | zero => simp
      | add _ _ i j => rw [add_mul,map_add,map_add,add_mul,i,j]
      | smul _ _ i => rw [smul_mul_assoc,map_smul,map_smul,smul_mul_assoc,i]
      | word l _ =>
        induction g using Series.induction with
        | zero => simp
        | add _ _ i j => rw [mul_add,map_add,map_add,mul_add,i,j]
        | smul _ _ i => rw [mul_smul_comm,map_smul,map_smul,mul_smul_comm,i]
        | word _ _ => simp only [W_mul_W,eval_aux x hx,List.map_append,List.prod_append])
@[simp] theorem eval_W (l:List α) :
    eval x hx (W l:TWords R α n) = (l.map x).prod:= eval_aux x hx l
@[simp] theorem eval_X (a:α) :
    eval x hx (X a:TWords R α n) = x a:= by simp [X]
theorem eval_apply (f:TWords R α n) :
    eval x hx f = ∑ w:Word α n,f w • (w.val.map x).prod:= constr_apply _ _
end
public def OrderGE [Zero R] (f:Series R α b) (n:ℕ):Prop :=
  ∀ l:List α,l.length < n→ f l = 0
section
variable [Zero R] {f:Series R α b}
@[simp] theorem orderGE_zero (f:Series R α b):f.OrderGE 0 :=
  fun _ h => (Nat.not_lt_zero _ h).elim
theorem OrderGE.mono (hf:f.OrderGE n) (hm:m ≤ n):f.OrderGE m :=
  fun l hl => hf l (hl.trans_le hm)
@[simp] theorem OrderGE.zero (n:ℕ):(0:Series R α b).OrderGE n :=
  fun _ _ => zero_apply _
theorem OrderGE.eq_zero (hf:f.OrderGE n) (h:¬ b.Allows n):f = 0 :=
  ext fun l hl => by rw [hf l (lt_of_not_ge (fun hle => h (hl.mono hle))),zero_apply]
@[simp] theorem orderGE_succ_iff (f:TWords R α n):f.OrderGE (n+1) ↔ f = 0 :=
  ⟨fun h => h.eq_zero (by simp),by rintro rfl; simp⟩
theorem orderGE_one_nil:f.OrderGE 1 ↔ f [] = 0:= by
  simp [OrderGE]
end
@[simp] theorem orderGE_one [CommSemiring R] {f:Series R α b} :
    f.OrderGE 1 ↔ aug f = 0:= orderGE_one_nil
namespace OrderGE
variable {f g:Series R α b}
theorem add [AddZeroClass R] (hf:f.OrderGE n) (hg:g.OrderGE n) :
    (f+g).OrderGE n:= fun l hl => by rw [add_apply,hf _ hl,hg _ hl,add_zero]
theorem neg [AddGroup R] (hf:f.OrderGE n) :
    (-f).OrderGE n:= fun l hl => by rw [neg_apply,hf _ hl,neg_zero]
theorem sub [AddGroup R] (hf:f.OrderGE n) (hg:g.OrderGE n) :
    (f-g).OrderGE n:= fun l hl => by rw [sub_apply,hf _ hl,hg _ hl,sub_zero]
theorem sum [AddCommMonoid R] {ι:Type*} {s:Finset ι} {f:ι→ Series R α b}
    (h:∀ i ∈ s,(f i).OrderGE n):(∑ i ∈ s,f i).OrderGE n:= by
  intro l hl
  rw [sum_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi _ hl
theorem smul [Zero R] [SMulZeroClass S R] (hf:f.OrderGE n) (s:S) :
    (s • f).OrderGE n:= fun l hl => by rw [smul_apply,hf _ hl,smul_zero]
variable [Semiring R]
theorem mul (hf:f.OrderGE m) (hg:g.OrderGE n) :
    (f*g).OrderGE (m+n):= by
  intro l hl
  by_cases h:b.Allows l.length
  · rw [mul_apply _ _ h]
    refine Finset.sum_eq_zero fun p hp => ?_
    by_cases hm:p.1.length < m
    · rw [hf _ hm,zero_mul]
    · rw [hg _ (by have:= split_lengths hp; omega),mul_zero]
  · exact apply_long _ h
theorem mul_right (hf:f.OrderGE n) (g:Series R α b) :
    (f*g).OrderGE n:= hf.mul (orderGE_zero _)
theorem mul_left (hg:g.OrderGE n) (f:Series R α b) :
    (f*g).OrderGE n:= by simpa using (orderGE_zero f).mul hg
theorem pow (hf:f.OrderGE m) (n:ℕ):(f^n).OrderGE (m*n):= by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul hf
theorem map [Semiring S] (hf:f.OrderGE n) (φ:R →+* S) :
    (map φ f).OrderGE n:= fun l hl => by rw [map_apply,hf _ hl,map_zero]
end OrderGE
section
variable [Semiring R]
@[simp] theorem orderGE_W (l:List α):(W l:Series R α b).OrderGE l.length:= by
  classical
  intro q hq
  have:l ≠ q:= by rintro rfl; exact lt_irrefl _ hq
  simp [this]
theorem orderGE_X (a:α):(X a:Series R α b).OrderGE 1:= orderGE_W [a]
end
section
variable [CommSemiring R]
theorem OrderGE.trunc {f:Series R α b} (hf:f.OrderGE n) (h:c ≤ b) :
    (trunc h f).OrderGE n:= by
  intro l hl
  by_cases h':c.Allows l.length
  · rw [trunc_apply _ _ h',hf _ hl]
  · exact apply_long _ h'
theorem trunc_eq_zero (h:Bound.fin n ≤ b) {f:Series R α b} :
    trunc h f = 0 ↔ f.OrderGE (n+1):= by
  constructor
  · intro hf l hl
    have hm:(Bound.fin n).Allows l.length:= Nat.lt_succ_iff.mp hl
    rw [← trunc_apply h f hm,hf,zero_apply]
  · intro hf
    exact (hf.trunc h).eq_zero (by simp)
theorem orderGE_pow {f:Series R α b} (hf:aug f = 0) (n:ℕ) :
    (f^n).OrderGE n:= by simpa using (orderGE_one.mpr hf).pow n
theorem pow_eq_zero {f:TWords R α n} (hf:aug f = 0) :
    f^(n+1) = 0:= (orderGE_succ_iff _).mp (orderGE_pow hf _)
theorem orderGE_prod {x:β→ Series R α b} (hx:∀ i,aug (x i) = 0) (l:List β) :
    (l.map x).prod.OrderGE l.length:= by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,add_comm]
    exact (orderGE_one.mpr (hx i)).mul ih
theorem prod_eq_zero {x:β→ TWords R α n} (hx:∀ i,aug (x i) = 0)
    (l:List β) (hl:n < l.length):(l.map x).prod = 0 :=
  (orderGE_prod hx l).eq_zero (by simpa)
end
section
variable [Semiring R] [DecidableEq α]
theorem X_mul_apply_cons (a a':α) (f:Series R α b)
    (hl:b.Allows (a' :: l).length) :
    (X a * f:Series R α b) (a' :: l) = if a = a' then f l else 0:= by
  have hb:b.Allows 1:= hl.mono (by simp)
  rw [mul_apply _ _ hl,sum_splits_cons,X_apply_nil,zero_mul,zero_add]
  rw [Finset.sum_eq_single_of_mem ([],l) (by simp)]
  · by_cases ha:a = a' <;> simp [ha,hb]
  · rintro ⟨_|_,q⟩ hp hne
    · simp at hp; subst q; contradiction
    · simp
end
section
variable [CommSemiring R]
public def tail (a:α):Series R α b →ₗ[R] Series R α b where
  toFun f:= of (fun l => f (a :: l))
  map_add' _ _:= by apply Series.ext; intro _ h; simp [h]
  map_smul' _ _:= by apply Series.ext; intro _ h; simp [h]
@[simp] theorem tail_apply (a:α) (f:Series R α b) (l:List α) :
    tail a f l = f (a :: l):= by
  by_cases h:b.Allows l.length
  · exact of_apply (fun l => f (a :: l)) h
  · rw [apply_long _ h,apply_long _ (fun h' => h (h'.mono (by simp)))]
theorem OrderGE.tail {f:Series R α b} (hf:f.OrderGE (n+1)) (a:α) :
    (tail a f).OrderGE n:= fun l hl => by rw [tail_apply,hf _ (by simpa)]
theorem split_tail [Fintype α] (f:Series R α b) :
    const (aug f) + ∑ a:α,X a * tail a f = f:= by
  classical
  apply Series.ext; intro l hl
  cases l with
  | nil => simp [aug_apply]
  | cons _ _ => simp [X_mul_apply_cons _ _ _ hl]
end
section
variable [CommSemiring R] [CommSemiring S] [Finite α]
theorem OrderGE.hom (φ:Series R α b →+* Series S β c)
    (hx:∀ i,aug (φ (X i)) = 0)
    {f:Series R α b} (hf:f.OrderGE n):(φ f).OrderGE n:= by
  let:= Fintype.ofFinite α
  induction n generalizing f with
  | zero => exact orderGE_zero _
  | succ n ih =>
    have hz:aug f = 0:= hf [] (by simp)
    rw [← split_tail f,hz,const_zero,zero_add,map_sum]
    refine OrderGE.sum fun i _ => ?_
    rw [map_mul,Nat.add_comm]
    exact (orderGE_one.mpr (hx i)).mul (ih (hf.tail i))
theorem ring_ext_aug {φ ψ:Series R α b →+* Series S β c}
    (hC:∀ r,φ (const r) = ψ (const r)) (hX:∀ i,φ (X i) = ψ (X i))
    (h:∀ i,aug (φ (X i)) = 0):φ = ψ:= by
  let:= Fintype.ofFinite α
  suffices hm:∀ n (f:Series R α b) (l:List β),l.length < n→ φ f l = ψ f l from
    RingHom.ext fun f => ext fun l _ => hm _ f l (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro f l hl
    by_cases hc:c.Allows l.length
    · rw [← split_tail f,map_add,map_add,hC,map_sum,map_sum,add_apply,add_apply,
          sum_apply,sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul,map_mul,← hX,mul_apply _ _ hc,mul_apply _ _ hc]
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases hp0:p.1 = []
      · rw [hp0,← aug_apply,h,zero_mul,zero_mul]
      · have:p.2.length < n:= by
          have hne:0 < p.1.length:= Nat.pos_of_ne_zero (by simpa)
          have:= split_lengths hp
          omega
        rw [ih _ _ this]
    · rw [apply_long _ hc,apply_long _ hc]
variable [Algebra R S]
omit [Finite α] in
theorem alg_const (φ:Series R α b →ₐ[R] Series S β c) (r:R) :
    φ (const r) = const (algebraMap R S r) :=
  φ.commutes r
theorem alg_ext_aug {φ ψ:Series R α b →ₐ[R] Series S β c}
    (hX:∀ i,φ (X i) = ψ (X i))
    (h:∀ i,aug (φ (X i)) = 0):φ = ψ :=
  AlgHom.coe_ringHom_injective <|
    ring_ext_aug (fun r => (alg_const φ r).trans (alg_const ψ r).symm) hX h
theorem OrderGE.alg (φ:Series R α b →ₐ[R] Series S β c)
    (hx:∀ i,aug (φ (X i)) = 0)
    {f:Series R α b} (hf:f.OrderGE n):(φ f).OrderGE n:= hf.hom φ.toRingHom hx
theorem aug_alg (φ:Series R α b →ₐ[R] Series S β c)
    (hx:∀ i,aug (φ (X i)) = 0) (f:Series R α b) :
    aug (φ f) = algebraMap R S (aug f):= by
  let:= Fintype.ofFinite α
  have hc (s:S):aug (const s:Series S β c) = s:= const_apply_nil _
  conv_lhs => rw [← split_tail f]
  simp [hx,alg_const,hc]
end
section
variable [CommSemiring R] [Semiring S] [Algebra R S]
variable (f:∀ n,Bound.fin n ≤ b→ S →ₐ[R] TWords R α n)
  (hf:∀ m n (g:Bound.fin m ≤ .fin n) (h:Bound.fin n ≤ b) (s:S),
    trunc g (f n h s) = f m (g.trans h) s)
include hf
public def ofTruncAlg:S →ₐ[R] Series R α b where
  toFun s:= ofTrunc (fun n h => f n h s)
  map_zero':= trunc_ext (by
    intro n h
    rw [trunc_ofTrunc _ (fun _ _ _ _ => hf ..),map_zero,map_zero])
  map_one':= trunc_ext (by
    intro n h
    rw [trunc_ofTrunc _ (fun _ _ _ _ => hf ..),map_one,map_one])
  map_add' s t:= trunc_ext (by
    intro n h
    rw [map_add,trunc_ofTrunc,trunc_ofTrunc,trunc_ofTrunc,map_add] <;>
      exact fun _ _ _ _ => hf ..)
  map_mul' s t:= trunc_ext (by
    intro n h
    rw [map_mul,trunc_ofTrunc,trunc_ofTrunc,trunc_ofTrunc,map_mul] <;>
      exact fun _ _ _ _ => hf ..)
  commutes' r:= trunc_ext (by
    intro n h
    rw [trunc_ofTrunc _ (fun _ _ _ _ => hf ..),AlgHom.commutes,AlgHom.commutes])
theorem trunc_ofTruncAlg (n:ℕ) (h:Bound.fin n ≤ b) (s:S) :
    trunc h (ofTruncAlg f hf s) = f n h s :=
  trunc_ofTrunc (fun n h => f n h s) (fun _ _ _ _ => hf ..) n h
end
section
variable [CommSemiring R] [Finite α]
variable (x:α→ Series R β b) (hx:∀ i,aug (x i) = 0)
include hx
public def subst:Series R α b →ₐ[R] Series R β b :=
  ofTruncAlg
    (fun n h => (eval (fun i => trunc h (x i)) (prod_eq_zero (by simp [hx]))).comp (trunc h))
    (by
      intro m n g h f
      rw [← AlgHom.comp_apply]
      apply DFunLike.congr_fun
      apply alg_ext_aug
      · simp
      · simp [hx])
@[simp] theorem subst_X (i:α):subst x hx (X i) = x i:= by
  refine trunc_ext fun n h => ?_
  rw [subst,trunc_ofTruncAlg,AlgHom.comp_apply,trunc_X,eval_X]
@[simp] theorem aug_subst (f:Series R α b):aug (subst x hx f) = aug f :=
  aug_alg _ (by simp [hx]) _
@[simp] theorem subst_const (r:R):subst x hx (const r) = const r:= alg_const _ _
@[simp] theorem subst_W (l:List α):subst x hx (W l) = (l.map x).prod:= by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [W_cons,map_mul,subst_X,ih,List.map_cons,List.prod_cons]
theorem OrderGE.subst {f:Series R α b} (hf:f.OrderGE n) :
    (subst x hx f).OrderGE n:= hf.alg _ (by simp [hx])
theorem trunc_subst (h:c ≤ b) (f:Series R α b) :
    trunc h (subst x hx f) =
      subst (fun i => trunc h (x i)) (by simp [hx]) (trunc h f):= by
  simp only [← AlgHom.comp_apply]
  apply DFunLike.congr_fun
  apply alg_ext_aug
  · simp
  · simp [hx]
theorem subst_subst [Finite β] (y:β→ Series R γ b) (hy:∀ i,aug (y i) = 0)
    (f:Series R α b) :
    subst y hy (subst x hx f) = subst (fun i => subst y hy (x i)) (by simp [hx]) f:= by
  rw [← AlgHom.comp_apply]
  apply DFunLike.congr_fun
  apply alg_ext_aug
  · simp
  · simp [hx]
theorem map_subst [CommSemiring S] (φ:R →+* S) (f:Series R α b) :
    map φ (subst x hx f) =
      subst (fun i => map φ (x i)) (by simp [hx]) (map φ f):= by
  let y:= fun i => map φ (x i)
  have hy:∀ i,aug (y i) = 0:= by simp [y,hx]
  suffices h:(map φ).comp (subst x hx).toRingHom =
      (subst y hy).toRingHom.comp (map φ) from DFunLike.congr_fun h f
  apply ring_ext_aug
  · simp
  · simp [y]
  · simp [hx]
omit hx in
@[simp] theorem subst_id (f:Series R α b) :
    subst X aug_X f = f :=
  DFunLike.congr_fun (g:= AlgHom.id R _) (alg_ext_aug (by simp) (by simp)) f
end
section
variable [CommSemiring R] [Finite α]
theorem subst_fin (x:α→ TWords R β n) (hx:∀ i,aug (x i) = 0) :
    subst x hx = eval x (prod_eq_zero hx):= alg_ext (by simp)
theorem subst_fin_apply (x:α→ TWords R β n) (hx:∀ i,aug (x i) = 0)
    (f:TWords R α n) :
    subst x hx f = ∑ w:Word α n,f w • (w.val.map x).prod:= by
  rw [subst_fin,eval_apply]
theorem subst_apply (x:α→ Series R β b) (hx:∀ i,aug (x i) = 0)
    (f:Series R α b) (l:List β) :
    subst x hx f l = ∑ w:Word α l.length,f w • (w.val.map x).prod l:= by
  by_cases hl:b.Allows l.length
  · have h:= Bound.fin_le.mpr hl
    have h':(Bound.fin l.length).Allows l.length:= le_rfl
    rw [← trunc_apply h _ h',trunc_subst,subst_fin_apply,sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [smul_apply,trunc_apply _ _ w.isLe,← trunc_apply h (w.val.map x).prod h',
        map_list_prod,List.map_map,Function.comp_def]
  · simp [apply_long _ hl]
end
theorem map_ring_inverse {M N F:Type*} [MonoidWithZero M] [MonoidWithZero N]
    [FunLike F M N] [MonoidHomClass F M N] (φ:F) {x:M} (h:IsUnit x) :
    φ (Ring.inverse x) = Ring.inverse (φ x) :=
  left_inv_eq_right_inv (by rw [← map_mul,Ring.inverse_mul_cancel _ h,map_one])
    (Ring.mul_inverse_cancel _ (h.map φ))
variable [CommRing R]
private theorem geom {f:TWords R α n} (hf:aug f = 1) :
    let g:= ∑ i ∈ Finset.range (n+1),(1 - f)^i
    f * g = 1 ∧ g * f = 1:= by
  have hz:(1-f)^(n+1) = 0:= pow_eq_zero (by simp [hf])
  constructor
  · simpa [hz] using mul_neg_geom_sum (1-f) (n+1)
  · simpa [hz] using geom_sum_mul_neg (1-f) (n+1)
private theorem unit_fin {f:TWords R α n} (hf:aug f = 1):IsUnit f :=
  isUnit_iff_exists.mpr ⟨_,geom hf⟩
theorem isUnit_of_aug_one {f:Series R α b} (hf:aug f = 1):IsUnit f:= by
  let g:= ofTrunc (fun _ h => Ring.inverse (trunc h f))
  have hu (n) (h:Bound.fin n ≤ b):IsUnit (trunc h f):= unit_fin (by simp [hf])
  have hg (n) (h:Bound.fin n ≤ b):trunc h g = Ring.inverse (trunc h f) :=
    trunc_ofTrunc _ (fun _ _ _ _ => by rw [map_ring_inverse _ (hu ..),trunc_trunc]) n h
  refine isUnit_iff_exists.mpr ⟨g,trunc_ext fun n h => ?_,trunc_ext fun n h => ?_⟩
  · rw [map_mul,map_one,hg,Ring.mul_inverse_cancel _ (hu n h)]
  · rw [map_mul,map_one,hg,Ring.inverse_mul_cancel _ (hu n h)]
theorem isUnit_iff {f:Series R α b}:IsUnit f ↔ IsUnit (aug f):= by
  refine ⟨fun h => h.map aug,?_⟩
  rintro ⟨u,hu⟩
  have h:aug (C (↑(u⁻¹:Rˣ):R) * f) = 1:= by
    rw [map_mul,← hu]
    rw [show aug (C (↑(u⁻¹:Rˣ):R):Series R α b) = _ from const_apply_nil _]
    exact Units.inv_mul u
  simpa [← mul_assoc,← map_mul] using
    (u.isUnit.map C).mul (isUnit_of_aug_one h)
theorem inverse_eq_sum {f:TWords R α n} (hf:aug f = 1) :
    Ring.inverse f = ∑ i ∈ Finset.range (n+1),(1-f)^i :=
  left_inv_eq_right_inv (Ring.inverse_mul_cancel _ (isUnit_of_aug_one hf)) (geom hf).1
@[simp] theorem aug_inverse (f:Series R α b) :
    aug (Ring.inverse f) = Ring.inverse (aug f):= by
  by_cases h:IsUnit f
  · exact map_ring_inverse _ h
  · rw [Ring.inverse_non_unit _ h,Ring.inverse_non_unit _ (mt isUnit_iff.mpr h),map_zero]
@[simp] theorem trunc_inverse (h:c ≤ b) (f:Series R α b) :
    trunc h (Ring.inverse f) = Ring.inverse (trunc h f):= by
  by_cases hu:IsUnit f
  · exact map_ring_inverse _ hu
  · have hu':¬ IsUnit (trunc h f):= by simpa [isUnit_iff] using hu
    rw [Ring.inverse_non_unit _ hu,Ring.inverse_non_unit _ hu',map_zero]
@[simp] theorem subst_inverse [Finite α] (x:α→ Series R β b)
    (hx:∀ i,aug (x i) = 0) (f:Series R α b) :
    subst x hx (Ring.inverse f) = Ring.inverse (subst x hx f):= by
  by_cases hu:IsUnit f
  · exact map_ring_inverse _ hu
  · have hu':¬ IsUnit (subst x hx f):= by simpa [isUnit_iff] using hu
    rw [Ring.inverse_non_unit _ hu,Ring.inverse_non_unit _ hu',map_zero]
public def principal (R α:Type*) [CommRing R] (b:Bound):Submonoid (Series R α b) where
  carrier:= {f | aug f = 1}
  one_mem':= map_one aug
  mul_mem':= by simp +contextual
@[simp] theorem mem_principal {f:Series R α b} :
    f ∈ principal R α b ↔ aug f = 1:= Iff.rfl
@[simp] theorem aug_principal (f:principal R α b):aug (f:Series R α b) = 1:= f.property
public instance:Group (principal R α b) where
  inv f:= ⟨Ring.inverse f.val,by simp [Ring.inverse_one]⟩
  inv_mul_cancel f:= Subtype.ext (Ring.inverse_mul_cancel _ (isUnit_of_aug_one f.property))
@[simp] theorem coe_principal_inv (f:principal R α b) :
    ((f⁻¹:principal R α b):Series R α b) = Ring.inverse f.val:= rfl
end Series
end OAT.Curves
end
end
end

-- Deep.Lisse.Basic
section
section
noncomputable section
universe u
namespace OAT
open CategoryTheory
variable {S:Site.{u}} {A:S.pt→ Type*} {B:S.pt→ Type*}
  {a:Sheets A} {b:Sheets B}
namespace Sheets
public def IsLocal (a:Sheets A):Prop :=
  ∀ x,∃ (U:S.Obj) (_:S.ptOver U x) (e:∀ y,S.ptOver U y→ (A x ≃ A y)),
    ∀ i,a.Good (fun y v => e y v i)
public structure Lisse (a:Sheets A):Prop where
  isLocal:a.IsLocal
  finite (x:S.pt):Finite (A x)
theorem IsLocal.of_map (ha:a.IsLocal) (e:∀ x,A x ≃ B x)
    (he:a.Map b (fun x => e x)):b.IsLocal:= by
  intro x
  obtain ⟨U,u,t,ht⟩:= ha x
  exact ⟨U,u,fun y v => (e x).symm.trans ((t y v).trans (e y)),fun i => he (ht _)⟩
theorem Lisse.of_map (ha:a.Lisse) (e:∀ x,A x ≃ B x)
    (he:a.Map b (fun x => e x)):b.Lisse where
  isLocal:= ha.isLocal.of_map e he
  finite x:= have:= ha.finite x; Finite.of_equiv _ (e x)
public structure Frame (a:Sheets A) (U:S.Obj) (I:Type*) where
  equiv (p:S.pt) (x:S.ptOver U p):I ≃ A p
  good (i:I):a.Good (fun p x => equiv p x i)
variable {U V:S.Obj} {I:Type*} {J:Type*}
public instance:CoeFun (a.Frame U I) (fun _ => ∀ p,S.ptOver U p→ (I ≃ A p)) :=
  ⟨Frame.equiv⟩
public def Frame.res (e:a.Frame U I) (f:V ⟶ U):a.Frame V I :=
  ⟨fun p y => e p (S.map f p y),fun i => a.res f (e.good i)⟩
public def Frame.relabel (e:a.Frame U I) (f:J ≃ I):a.Frame U J :=
  ⟨fun p y => f.trans (e p y),fun i => e.good (f i)⟩
theorem IsLocal.frame (ha:a.IsLocal) (p:S.pt) :
    ∃ (U:S.Obj) (x:S.ptOver U p) (e:a.Frame U (A p)),e p x = .refl _:= by
  obtain ⟨U,x,e,he⟩:= ha p
  exact ⟨U,x,Frame.relabel ⟨e,he⟩ (e p x).symm,Equiv.symm_trans_self _⟩
theorem IsLocal.refine_frame (ha:a.IsLocal) {p:S.pt} (x:S.ptOver U p) :
    ∃ (V:S.Obj) (y:S.ptOver V p) (f:V ⟶ U) (e:a.Frame V (A p)),
      S.map f p y = x ∧ e p y = .refl _:= by
  obtain ⟨W,z,d,hd⟩:= ha.frame p
  obtain ⟨V,y,f,g,hy,rfl⟩:= S.refine_pair x z
  exact ⟨V,y,f,d.res g,hy,hd⟩
theorem IsLocal.of_frames
    (h:∀ p,∃ (U:S.Obj) (_:S.ptOver U p) (I:Type*),Nonempty (a.Frame U I)) :
    a.IsLocal:= by
  intro p
  obtain ⟨U,x,I,⟨e⟩⟩:= h p
  let d:= e.relabel (e p x).symm
  exact ⟨U,x,d,d.good⟩
public def reindex (a:Sheets A) (e:∀ p,A p ≃ B p):Sheets B where
  Good s:= a.Good (fun p x => (e p).symm (s p x))
  res f _ h:= a.res f h
  locality h:= a.locality h
  exists_good {p} i:= by
    obtain ⟨U,x,s,hs,eq⟩:= a.exists_good ((e p).symm i)
    exact ⟨U,x,fun q y => e q (s q y),by simpa,by simp [eq]⟩
  local_eq hs ht _ x eq:= by
    obtain ⟨V,y,f,hy,h⟩:= a.local_eq hs ht x (by rw [eq])
    exact ⟨V,y,f,hy,fun q z => (e q).symm.injective (h q z)⟩
theorem map_reindex (a:Sheets A) (e:∀ p,A p ≃ B p) :
    a.Map (a.reindex e) (fun p => e p):= by
  intro U s hs
  change a.Good (fun p x => (e p).symm (e p (s p x)))
  simpa
theorem map_reindex_symm (a:Sheets A) (e:∀ p,A p ≃ B p) :
    (a.reindex e).Map a (fun p => (e p).symm):= fun _ _ hs => hs
theorem Lisse.reindex (ha:a.Lisse) (e:∀ p,A p ≃ B p):(a.reindex e).Lisse :=
  ha.of_map e (a.map_reindex e)
theorem IsLocal.reindex (ha:a.IsLocal) (e:∀ p,A p ≃ B p):(a.reindex e).IsLocal :=
  ha.of_map e (a.map_reindex e)
end Sheets
namespace Site
public structure FTest (S:Site.{u}) where
  size:S.pt→ ℕ
  sheets:Sheets (fun p => Fin (size p))
  isLocal:sheets.IsLocal
public abbrev FTest.obj (T:FTest S) (p:S.pt):= Fin (T.size p)
theorem FTest.lisse (T:FTest S):T.sheets.Lisse :=
  ⟨T.isLocal,fun _ => inferInstance⟩
public structure FPath (S:Site.{u}) (x y:S.pt) where
  test (T:FTest S):T.obj x ≃ T.obj y
  natural {T R:FTest S} (f:T.sheets.Hom R.sheets) (i:T.obj x) :
    test R (f x i) = f y (test T i)
end Site
namespace Sheets.Lisse
public structure Model (a:Sheets A) where
  test:S.FTest
  equiv (p:S.pt):A p ≃ test.obj p
  to_map:a.Map test.sheets (fun p => equiv p)
  from_map:test.sheets.Map a (fun p => (equiv p).symm)
theorem nonempty_model (ha:a.Lisse):Nonempty (Model a):= by
  have:= ha.finite
  choose n e using fun p => Finite.exists_equiv_fin (A p)
  let e':= fun p => (e p).some
  exact ⟨⟨⟨n,a.reindex e',(ha.reindex e').isLocal⟩,e',a.map_reindex _,a.map_reindex_symm _⟩⟩
public def model (ha:a.Lisse):Model a:= ha.nonempty_model.some
end Sheets.Lisse
namespace Site.FPath
variable {x y z w:S.pt}
public def tr (g:S.FPath x y) (ha:a.Lisse):A x ≃ A y :=
  (ha.model.equiv x).trans ((g.test ha.model.test).trans (ha.model.equiv y).symm)
theorem tr_map (g:S.FPath x y) (ha:a.Lisse) (hb:b.Lisse)
    {f:∀ p,A p→ B p} (hf:a.Map b f) (i:A x) :
    g.tr hb (f x i) = f y (g.tr ha i):= by
  let f':ha.model.test.sheets.Hom hb.model.test.sheets :=
    ⟨fun p j => hb.model.equiv p (f p ((ha.model.equiv p).symm j)),
      fun _ _ hs => hb.model.to_map (hf (ha.model.from_map hs))⟩
  apply (hb.model.equiv y).injective
  simpa [tr,f'] using g.natural f' (ha.model.equiv x i)
theorem tr_hom (g:S.FPath x y) (ha:a.Lisse) (hb:b.Lisse)
    (f:a.Hom b) (i:A x):g.tr hb (f x i) = f y (g.tr ha i) :=
  g.tr_map ha hb f.map i
theorem tr_test (g:S.FPath x y) (T:FTest S):g.tr T.lisse = g.test T:= by
  ext i
  have h:= g.natural (T:= T) (R:= T.lisse.model.test)
    ⟨fun p => T.lisse.model.equiv p,T.lisse.model.to_map⟩ i
  change g.test _ (T.lisse.model.equiv x i) = T.lisse.model.equiv y _ at h
  simp [tr,h]
theorem test_ext {g h:S.FPath x y} (H:∀ T,g.test T = h.test T):g = h:= by
  cases g; cases h
  congr; exact funext H
theorem ext {g h:S.FPath x y}
    (H:∀ {A:S.pt→ Type} {a:Sheets A} (ha:a.Lisse),g.tr ha = h.tr ha) :
    g = h:= test_ext fun T => by simpa only [tr_test] using H T.lisse
protected def refl (x:S.pt):S.FPath x x:= ⟨fun _ => .refl _,fun _ _ => rfl⟩
protected def trans (g:S.FPath x y) (h:S.FPath y z):S.FPath x z where
  test T:= (g.test T).trans (h.test T)
  natural f i:= by simp [natural]
protected def symm (g:S.FPath x y):S.FPath y x where
  test T:= (g.test T).symm
  natural f i:= by rw [Equiv.symm_apply_eq,natural,Equiv.apply_symm_apply]
@[simp]
theorem tr_refl (x:S.pt) (ha:a.Lisse):(FPath.refl x).tr ha = .refl _:= by
  ext; simp [tr,FPath.refl]
@[simp]
theorem tr_trans (g:S.FPath x y) (h:S.FPath y z) (ha:a.Lisse) :
    (g.trans h).tr ha = (g.tr ha).trans (h.tr ha):= by
  ext; simp [tr,FPath.trans]
@[simp]
theorem tr_symm (g:S.FPath x y) (ha:a.Lisse):g.symm.tr ha = (g.tr ha).symm:= rfl
@[simp] theorem refl_trans (g:S.FPath x y):(FPath.refl x).trans g = g:= by apply FPath.ext; simp
@[simp] theorem trans_refl (g:S.FPath x y):g.trans (.refl y) = g:= by apply FPath.ext; simp
@[simp] theorem symm_trans (g:S.FPath x y):g.symm.trans g = .refl y:= by apply FPath.ext; simp
@[simp] theorem trans_symm (g:S.FPath x y):g.trans g.symm = .refl x:= by apply FPath.ext; simp
@[simp] theorem symm_symm (g:S.FPath x y):g.symm.symm = g:= rfl
theorem symm_trans_rev (g:S.FPath x y) (h:S.FPath y z) :
    (g.trans h).symm = h.symm.trans g.symm:= rfl
theorem trans_assoc (g:S.FPath x y) (h:S.FPath y z) (k:S.FPath z w) :
    (g.trans h).trans k = g.trans (h.trans k):= rfl
public instance:Group (S.FPath x x) where
  mul g h:= h.trans g
  one:= .refl x
  inv g:= g.symm
  mul_assoc _ _ _:= rfl
  one_mul:= trans_refl
  mul_one:= refl_trans
  inv_mul_cancel:= trans_symm
theorem mul_def (g h:S.FPath x x):g * h = h.trans g:= rfl
theorem inv_def (g:S.FPath x x):g⁻¹ = g.symm:= rfl
theorem one_def:(1:S.FPath x x) = .refl x:= rfl
protected def cast (h:x = y):S.FPath x y:= h ▸ .refl _
theorem tr_cast (ha:a.Lisse) (h:x = y) :
    (FPath.cast h).tr ha = Equiv.cast (congrArg A h):= by
  subst y; exact tr_refl x ha
end Site.FPath
namespace Site
public def Clopen (S:Site) (P:S.pt→ Prop):Prop :=
  ∀ p,∃ (U:S.Obj) (_:S.ptOver U p),∀ q,S.ptOver U q→ (P p ↔ P q)
public def Preconnected (S:Site):Prop :=
  ∀ ⦃P⦄,S.Clopen P→ ∀ p q,(P p ↔ P q)
end Site
end OAT
end
end
end

-- Geo.Topos.Basic
section
section
namespace OAT
open CategoryTheory
namespace Site
theorem refine_square (S:Site) {U V W:S.Obj} (f:V ⟶ U) (g:W ⟶ U)
    {p:S.pt} (x:S.ptOver V p) (y:S.ptOver W p) (h:S.map f p x = S.map g p y) :
    ∃ (Z:S.Obj) (z:S.ptOver Z p) (i:Z ⟶ V) (j:Z ⟶ W),
      S.map i p z = x ∧ S.map j p z = y ∧ (i ≫ f) = (j ≫ g):= by
  obtain ⟨Z,z,i,j,rfl,rfl⟩:= S.refine_pair x y
  obtain ⟨Z',z',k,rfl,e⟩:= S.refine_eq ((i ≫ f)) ((j ≫ g)) z (by simpa using h)
  exact ⟨Z',z',(k ≫ i),(k ≫ j),S.map_comp ..,S.map_comp ..,by simpa using e⟩
end Site
variable {S:Site}
variable {A:S.pt→ Type*} {B:S.pt→ Type*} {C:S.pt→ Type*}
variable {a:Sheets A} {b:Sheets B} {c:Sheets C}
variable {U V:S.Obj}
namespace Sheets
lemma Good.congr {s t:S.Fam A U} (hs:a.Good s)
    (h:∀ p x,s p x = t p x):a.Good t :=
  (show s = t from funext fun p => funext (h p)) ▸ hs
lemma Good.res {s:S.Fam A U} (hs:a.Good s) (f:V ⟶ U) :
    a.Good (fun p y => s p (S.map f p y)) :=
  a.res f hs
lemma exists_good_over (a:Sheets A) {p:S.pt} (x:S.ptOver U p) (v:A p) :
    ∃ (V:S.Obj) (y:S.ptOver V p) (i:V ⟶ U),S.map i p y = x ∧
      ∃ s:S.Fam A V,a.Good s ∧ s p y = v:= by
  obtain ⟨W,z,t,ht,rfl⟩:= a.exists_good v
  obtain ⟨V,y,i,j,rfl,rfl⟩:= S.refine_pair x z
  exact ⟨V,y,i,rfl,_,ht.res j,rfl⟩
lemma Map.id (a:Sheets A):a.Map a (fun _ x => x) :=
  fun _ _ h => h
lemma Map.comp {f:∀ p,A p→ B p} {g:∀ p,B p→ C p}
    (hg:b.Map c g) (hf:a.Map b f):a.Map c (fun p x => g p (f p x)) :=
  fun _ _ h => hg (hf h)
lemma Map.global {f:∀ p,A p→ B p} (hf:a.Map b f) {s:∀ p,A p} (hs:a.Global s) :
    b.Global (fun p => f p (s p)) :=
  fun U => hf (hs U)
lemma Map.reflect {f:∀ p,A p→ B p} (hf:a.Map b f)
    (hinj:∀ p,Function.Injective (f p)) {s:S.Fam A U}
    (h:b.Good (fun p x => f p (s p x))):a.Good s:= by
  apply a.locality
  intro p x
  obtain ⟨V,y,i,rfl,t,ht,e⟩:= a.exists_good_over x (s p x)
  obtain ⟨W,z,j,rfl,e'⟩:= b.local_eq (hf ht) (h.res i) y (congrArg (f p) e)
  refine ⟨W,z,(j ≫ i),S.map_comp ..,(ht.res j).congr fun q z' => hinj q ?_⟩
  simpa using e' q z'
lemma ext {a a':Sheets A} (h:∀ U (s:S.Fam A U),a.Good s ↔ a'.Good s) :
    a = a':= by
  have e:@a.Good = @a'.Good:= funext fun U => funext fun s => propext (h U s)
  cases a
  cases a'
  cases e
  rfl
lemma eq_of_le {a a':Sheets A} (h:a.Map a' (fun _ x => x)):a = a' :=
  ext fun _ _ => ⟨fun hs => h hs,fun hs => h.reflect (fun _ => Function.injective_id) hs⟩
public def id (a:Sheets A):a.Hom a:= ⟨_,Map.id _⟩
public def Hom.comp (g:b.Hom c) (f:a.Hom b):a.Hom c :=
  ⟨_,g.map.comp f.map⟩
@[simp] lemma id_app (a:Sheets A) (p:S.pt) (x:A p):a.id p x = x:= rfl
@[simp] lemma Hom.comp_app (g:b.Hom c) (f:a.Hom b) (p:S.pt) (x:A p) :
    g.comp f p x = g p (f p x):= rfl
public structure Basis (A:S.pt→ Type*) where
  Basic {U:S.Obj} (s:S.Fam A U):Prop
  res {U V:S.Obj} (f:V ⟶ U) {s:S.Fam A U} (hs:Basic s) :
    Basic (fun p y => s p (S.map f p y))
  exists_basic {p:S.pt} (a:A p) :
    ∃ (U:S.Obj) (x:S.ptOver U p) (s:S.Fam A U),Basic s ∧ s p x = a
  local_eq {U:S.Obj} {s t:S.Fam A U} (hs:Basic s) (ht:Basic t)
    {p:S.pt} (x:S.ptOver U p) (h:s p x = t p x) :
    ∃ (V:S.Obj) (y:S.ptOver V p) (f:V ⟶ U),S.map f p y = x ∧
      ∀ q z,s q (S.map f q z) = t q (S.map f q z)
namespace Basis
variable (e:Basis A)
public def Local (s:S.Fam A U):Prop :=
  ∀ p (x:S.ptOver U p),
    ∃ (V:S.Obj) (y:S.ptOver V p) (f:V ⟶ U),S.map f p y = x ∧
      e.Basic (fun q z => s q (S.map f q z))
lemma local_of_basic {s:S.Fam A U} (h:e.Basic s):e.Local s :=
  fun p x => ⟨U,x,𝟙 U,S.map_id p x,e.res _ h⟩
lemma local_res {s:S.Fam A U} (h:e.Local s) (f:V ⟶ U) :
    e.Local (fun p y => s p (S.map f p y)):= by
  intro p x
  obtain ⟨W,y,g,he,hb⟩:= h p (S.map f p x)
  obtain ⟨Z,z,i,j,hx,_,sq⟩:= S.refine_square f g x y he.symm
  refine ⟨Z,z,i,hx,?_⟩
  simpa only [← S.map_comp,sq] using e.res j hb
public def generate:Sheets A where
  Good:= e.Local
  res f _ h:= e.local_res h f
  locality h p x:= by
    obtain ⟨V,y,i,rfl,h'⟩:= h p x
    obtain ⟨W,z,j,rfl,hb⟩:= h' p y
    exact ⟨W,z,(j ≫ i),S.map_comp ..,by simpa using hb⟩
  exists_good v:= by
    obtain ⟨U,x,s,hs,h⟩:= e.exists_basic v
    exact ⟨U,x,s,e.local_of_basic hs,h⟩
  local_eq hs ht _ x h:= by
    obtain ⟨V,y,i,rfl,hsb⟩:= hs _ x
    obtain ⟨W,z,j,rfl,htb⟩:= e.local_res ht i _ y
    obtain ⟨Z,z',k,rfl,he⟩:= e.local_eq (e.res j hsb) htb z h
    exact ⟨Z,z',(k ≫ j ≫ i),by simp,by simpa using he⟩
lemma good {s:S.Fam A U} (h:e.Basic s):e.generate.Good s :=
  e.local_of_basic h
lemma map {f:∀ p,A p→ B p}
    (h:∀ ⦃U⦄ ⦃s:S.Fam A U⦄,e.Basic s→ b.Good (fun p x => f p (s p x))) :
    e.generate.Map b f:= by
  intro U s hs
  apply b.locality
  intro p x
  obtain ⟨V,y,i,h',hb⟩:= hs p x
  exact ⟨V,y,i,h',h hb⟩
lemma map₂ (e':Basis B) {f:∀ p,A p→ B p→ C p}
    (h:∀ ⦃U⦄ ⦃s:S.Fam A U⦄ ⦃t:S.Fam B U⦄,e.Basic s→ e'.Basic t →
      c.Good (fun p x => f p (s p x) (t p x))) :
    e.generate.Map₂ e'.generate c f:= by
  intro U s t hs ht
  apply c.locality
  intro p x
  obtain ⟨V,y,i,rfl,hs'⟩:= hs p x
  obtain ⟨W,z,j,rfl,ht'⟩:= (ht.res i) p y
  exact ⟨W,z,(j ≫ i),S.map_comp ..,by simpa using h (e.res j hs') ht'⟩
end Basis
end Sheets
namespace Site
public def chartBasis (S:Site) (U:S.Obj):Sheets.Basis (S.ptOver U) where
  Basic {V} s:= ∃ f:V ⟶ U,S.map f = s
  res g _ hs:= by
    obtain ⟨f,rfl⟩:= hs
    exact ⟨(g ≫ f),funext fun _ => funext fun _ => S.map_comp ..⟩
  exists_basic x:= ⟨U,x,S.map (𝟙 U),⟨𝟙 U,rfl⟩,S.map_id ..⟩
  local_eq hs ht _ x h:= by
    obtain ⟨f,rfl⟩:= hs
    obtain ⟨g,rfl⟩:= ht
    obtain ⟨W,y,i,e,hi⟩:= S.refine_eq f g x h
    exact ⟨W,y,i,e,fun q z => by rw [← S.map_comp,← S.map_comp,hi]⟩
public def chart (S:Site) (U:S.Obj):Sheets (S.ptOver U) :=
  (S.chartBasis U).generate
lemma chart_good (S:Site) {U V:S.Obj} (f:V ⟶ U):(S.chart U).Good (S.map f) :=
  (S.chartBasis U).good ⟨f,rfl⟩
lemma chart_good_id (S:Site) (U:S.Obj) :
    (S.chart U).Good (U:= U) (fun _ x => x) :=
  (S.chart_good (𝟙 U)).congr fun _ _ => S.map_id ..
end Site
namespace Sheets
lemma Good.map {s:S.Fam A U} (hs:a.Good s):(S.chart U).Map a s :=
  (S.chartBasis U).map (by rintro V _ ⟨f,rfl⟩; exact hs.res f)
lemma Map.good {s:S.Fam A U} (hs:(S.chart U).Map a s):a.Good s :=
  hs (S.chart_good_id U)
public abbrev Sec (a:Sheets A) (U:S.Obj):= (S.chart U).Hom a
public def mkSec (a:Sheets A) (s:S.Fam A U) (hs:a.Good s):a.Sec U :=
  ⟨s,hs.map⟩
@[simp] lemma mkSec_app (s:S.Fam A U) (hs:a.Good s) :
    (a.mkSec s hs).app = s:= rfl
lemma Hom.good (s:a.Sec U):a.Good s :=
  s.map.good
public def Hom.res (s:a.Sec U) (i:V ⟶ U):a.Sec V :=
  a.mkSec _ (s.good.res i)
@[simp] lemma Hom.res_app (s:a.Sec U) (i:V ⟶ U) (p:S.pt) (x:S.ptOver V p) :
    s.res i p x = s p (S.map i p x):= rfl
public def constBasis (S:Site) (X:Type*):Basis (fun _:S.pt => X) where
  Basic s:= ∃ x:X,s = fun _ _ => x
  res _ _ hs:= by obtain ⟨x,rfl⟩:= hs; exact ⟨x,rfl⟩
  exists_basic {p} x:= by
    obtain ⟨U,y⟩:= S.inhabited p
    exact ⟨U,y.some,fun _ _ => x,⟨x,rfl⟩,rfl⟩
  local_eq hs ht _ x h:= by
    obtain ⟨_,rfl⟩:= hs
    obtain ⟨_,rfl⟩:= ht
    exact ⟨_,x,𝟙 _,S.map_id ..,fun _ _ => h⟩
public def const (S:Site) (X:Type*):Sheets (fun _:S.pt => X) :=
  (constBasis S X).generate
lemma global_const {X:Type*} (S:Site) (x:X) :
    (const S X).Global (fun _ => x) :=
  fun _ => (constBasis S X).good ⟨x,rfl⟩
lemma map_from_const {X:Type*} {f:∀ p,X→ A p}
    (h:∀ x,a.Global (fun p => f p x)):(const S X).Map a f :=
  (constBasis S X).map (by rintro U _ ⟨x,rfl⟩; exact h x U)
lemma map_const (S:Site) {X Y:Type*} (f:X→ Y) :
    (const S X).Map (const S Y) (fun _ => f) :=
  map_from_const fun _ => global_const S _
lemma map₂_const (S:Site) {X Y Z:Type*} (f:X→ Y→ Z) :
    (const S X).Map₂ (const S Y) (const S Z) (fun _ => f) :=
  (constBasis S X).map₂ (constBasis S Y) (by
    rintro U _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact global_const S _ U)
public abbrev Sections (a:Sheets A):= (const S Unit).Hom a
public def mkGlobal (a:Sheets A) (s:∀ p,A p) (hs:a.Global s):a.Sections :=
  ⟨fun p _ => s p,map_from_const fun _ => hs⟩
@[simp] lemma mkGlobal_app (s:∀ p,A p) (hs:a.Global s) (p:S.pt) :
    a.mkGlobal s hs p () = s p:= rfl
lemma Hom.isGlobal (s:a.Sections):a.Global (fun p => s p ()) :=
  s.map.global (global_const S ())
end Sheets
public def Sh.const (S:Site) (X:Type*):Sh S:= ⟨_,Sheets.const S X⟩
public def Site.yon (S:Site) (U:S.Obj):Sh S:= ⟨_,S.chart U⟩
public def Site.yonMap (S:Site) {U V:S.Obj} (i:U ⟶ V):(S.yon U).Hom (S.yon V) :=
  ⟨_,(S.chart_good i).map⟩
namespace Sheets
public instance const_additive (S:Site) (X:Type*) [AddCommGroup X] :
    (const S X).Additive where
  zero:= global_const S 0
  add:= map₂_const S _
  neg:= map_const S _
section
variable [∀ p,AddCommGroup (A p)]
lemma global_zero (a:Sheets A) [ha:a.Additive]:a.Global 0:= ha.zero
lemma good_zero (a:Sheets A) [a.Additive] (U:S.Obj):a.Good (U:= U) 0 :=
  a.global_zero U
variable [ha:a.Additive] {s t:S.Fam A U}
lemma Good.add (hs:a.Good s) (ht:a.Good t):a.Good (s + t):= ha.add hs ht
lemma Good.neg (hs:a.Good s):a.Good (-s):= ha.neg hs
lemma Good.sub (hs:a.Good s) (ht:a.Good t):a.Good (s - t):= by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg
lemma Good.nsmul (hs:a.Good s) (n:ℕ):a.Good (n • s):= by
  induction n with
  | zero => rw [zero_nsmul]; exact a.good_zero U
  | succ n ih => rw [succ_nsmul]; exact ih.add hs
lemma Good.zsmul (hs:a.Good s) (z:ℤ):a.Good (z • s):= by
  cases z with
  | ofNat n => simpa using hs.nsmul n
  | negSucc n => simpa using (hs.nsmul (n+1)).neg
end
namespace Hom
lemma app_injective:Function.Injective (fun f:a.Hom b => f.app):= by
  intro f g h
  exact Hom.ext h
variable [∀ p,AddCommGroup (B p)] [b.Additive]
public instance:Zero (a.Hom b) :=
  ⟨⟨0,fun _ _ _ => b.good_zero _⟩⟩
public instance:Add (a.Hom b) :=
  ⟨fun f g => ⟨f.app + g.app,fun _ _ hs => (f.map hs).add (g.map hs)⟩⟩
public instance:Neg (a.Hom b) :=
  ⟨fun f => ⟨-f.app,fun _ _ hs => (f.map hs).neg⟩⟩
public instance:Sub (a.Hom b) :=
  ⟨fun f g => ⟨f.app - g.app,fun _ _ hs => (f.map hs).sub (g.map hs)⟩⟩
public instance:SMul ℕ (a.Hom b) :=
  ⟨fun n f => ⟨n • f.app,fun _ _ hs => (f.map hs).nsmul n⟩⟩
public instance:SMul ℤ (a.Hom b) :=
  ⟨fun z f => ⟨z • f.app,fun _ _ hs => (f.map hs).zsmul z⟩⟩
public instance:AddCommGroup (a.Hom b) :=
  Function.Injective.addCommGroup app app_injective rfl (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) (by intros; rfl)
@[simp] lemma zero_app:(0:a.Hom b).app = 0:= rfl
@[simp] lemma add_app (f g:a.Hom b):(f + g).app = f.app + g.app:= rfl
@[simp] lemma neg_app (f:a.Hom b):(-f).app = -f.app:= rfl
@[simp] lemma sub_app (f g:a.Hom b):(f - g).app = f.app - g.app:= rfl
@[simp] lemma nsmul_app (n:ℕ) (f:a.Hom b):(n • f).app = n • f.app:= rfl
@[simp] lemma zsmul_app (z:ℤ) (f:a.Hom b):(z • f).app = z • f.app:= rfl
end Hom
public def evalAdd (a:Sheets A) [∀ p,AddCommGroup (B p)] (b:Sheets B) [b.Additive]
    (p:S.pt) (x:A p):a.Hom b →+ B p where
  toFun f:= f p x
  map_zero':= rfl
  map_add' _ _:= rfl
end Sheets
namespace AbSh
public abbrev Sec (A:AbSh S) (U:S.Obj):= A.sheets.Sec U
public abbrev Sections (A:AbSh S):= A.sheets.Sections
public def const (S:Site) (X:Type*) [AddCommGroup X]:AbSh S where
  stalk _:= AddCommGrpCat.of X
  sheets:= Sheets.const S X
  additive:= Sheets.const_additive S X
end AbSh
end OAT
end
end

-- Groups.Affine.Twist
section
noncomputable section
namespace OAT.Groups
open Set Matrix
variable {X Y Z:Type} [HasSigma X] [HasSigma Y] [HasSigma Z]
@[simp] theorem twist_refl_apply (x:X):twist (.refl _) x = x :=
  twist_refl x
@[simp] theorem twist_symm_twist (σ:GalC) (x:X) :
    twist σ.symm (twist σ x) = x:= by
  rw [← twist_trans,RingEquiv.self_trans_symm,twist_refl]
@[simp] theorem twist_twist_symm (σ:GalC) (x:X) :
    twist σ (twist σ.symm x) = x:= by
  rw [← twist_trans,RingEquiv.symm_trans_self,twist_refl]
public def twistEquiv (σ:GalC):X ≃ X where
  toFun:= twist σ
  invFun:= twist σ.symm
  left_inv:= twist_symm_twist _
  right_inv:= twist_twist_symm _
@[simp] theorem twistEquiv_apply (σ:GalC) (x:X) :
    twistEquiv σ x = twist σ x:= rfl
@[simp] theorem twistEquiv_symm (σ:GalC) :
    (twistEquiv σ:X ≃ X).symm = twistEquiv σ.symm:= by ext; rfl
theorem twist_injective (σ:GalC):Function.Injective (twist σ:X→ X) :=
  (twistEquiv σ).injective
@[simp] theorem twist_inj (σ:GalC) {x y:X}:twist σ x = twist σ y ↔ x = y :=
  (twist_injective σ).eq_iff
theorem twist_surjective (σ:GalC):Function.Surjective (twist σ:X→ X) :=
  (twistEquiv σ).surjective
@[simp] theorem twist_complex (σ:GalC) (x:ℂ):twist σ x = σ x:= rfl
@[simp] theorem twist_fst (σ:GalC) (p:X × Y):(twist σ p).1 = twist σ p.1:= rfl
@[simp] theorem twist_snd (σ:GalC) (p:X × Y):(twist σ p).2 = twist σ p.2:= rfl
@[simp] theorem twist_prod (σ:GalC) (x:X) (y:Y) :
    twist σ (x,y) = (twist σ x,twist σ y):= rfl
@[simp] theorem twist_pi_apply {ι:Type} {A:ι→ Type} [∀ i,HasSigma (A i)]
    (σ:GalC) (f:∀ i,A i) (i:ι) :
    twist σ f i = twist σ (f i):= rfl
@[simp] theorem twist_matrix_apply {m n:Type} (σ:GalC) (x:Matrix m n X)
    (i:m) (j:n):twist σ x i j = twist σ (x i j):= rfl
@[simp] theorem twist_units_val (σ:GalC) (x:ℂˣ):(twist σ x:ℂ) = σ x:= rfl
@[simp] theorem twist_gl_val {n:Type} [Fintype n] [DecidableEq n] (σ:GalC) (x:GL n ℂ) :
    (twist σ x:Matrix n n ℂ) = twist σ (x:Matrix n n ℂ):= rfl
theorem twist_matrix_eq_map {m n:Type} (σ:GalC) (x:Matrix m n ℂ) :
    twist σ x = x.map σ:= rfl
theorem twist_gl_eq_map {n:Type} [Fintype n] [DecidableEq n] (σ:GalC) (x:GL n ℂ) :
    twist σ x = GeneralLinearGroup.map σ.toRingHom x:= rfl
public class TwistAdd (X:Type) [HasSigma X] [Add X]:Prop where
  twist_add:∀ (σ:GalC) (x y:X),twist σ (x + y) = twist σ x + twist σ y
public class TwistMul (X:Type) [HasSigma X] [Mul X]:Prop where
  twist_mul:∀ (σ:GalC) (x y:X),twist σ (x * y) = twist σ x * twist σ y
export TwistMul (twist_mul)
export TwistAdd (twist_add)
@[simp] theorem _simp_b7bd_twist_mul_1:∀ {X:Type} {inst:OAT.Groups.HasSigma X} {inst_1:Mul.{0} X} [self:OAT.Groups.TwistMul X] (σ:OAT.Groups.GalC) (x y:X),Eq.{1} (OAT.Groups.HasSigma.twist σ (HMul.hMul.{0,0,0} x y)) (HMul.hMul.{0,0,0} (OAT.Groups.HasSigma.twist σ x) (OAT.Groups.HasSigma.twist σ y)):= @_root_.OAT.Groups.TwistMul.twist_mul
@[simp] theorem _simp_b7bd_twist_add_2:∀ {X:Type} {inst:OAT.Groups.HasSigma X} {inst_1:Add.{0} X} [self:OAT.Groups.TwistAdd X] (σ:OAT.Groups.GalC) (x y:X),Eq.{1} (OAT.Groups.HasSigma.twist σ (HAdd.hAdd.{0,0,0} x y)) (HAdd.hAdd.{0,0,0} (OAT.Groups.HasSigma.twist σ x) (OAT.Groups.HasSigma.twist σ y)):= @_root_.OAT.Groups.TwistAdd.twist_add
public def twistMulEquiv [Mul X] [TwistMul X] (σ:GalC):X ≃* X where
  __:= twistEquiv σ
  map_mul':= twist_mul _
@[simp] theorem twistMulEquiv_apply [Mul X] [TwistMul X]
    (σ:GalC) (x:X):twistMulEquiv σ x = twist σ x:= rfl
section
open OAT.Groups
variable {X Y:Type} [HasSigma X] [HasSigma Y]
public def _root_.OAT.Groups.twistAddEquiv [Add X] [TwistAdd X] (σ:GalC):X ≃+ X where
  __:= twistEquiv σ
  map_add':= twist_add _
@[simp] theorem _root_.OAT.Groups.twistAddEquiv_apply [Add X] [TwistAdd X]
    (σ:GalC) (x:X):twistAddEquiv σ x = twist σ x:= rfl
@[simp] theorem _root_.OAT.Groups.twist_zero [AddMonoid X] [TwistAdd X] (σ:GalC) :
    twist σ (0:X) = 0 :=
  map_zero (twistAddEquiv σ:X ≃+ X)
@[simp] theorem _root_.OAT.Groups.twist_neg [AddGroup X] [TwistAdd X] (σ:GalC) (x:X) :
    twist σ (-x) = -twist σ x :=
  map_neg (twistAddEquiv σ) x
@[simp] theorem _root_.OAT.Groups.twist_sub [AddGroup X] [TwistAdd X] (σ:GalC) (x y:X) :
    twist σ (x - y) = twist σ x - twist σ y :=
  map_sub (twistAddEquiv σ) x y
@[simp] theorem _root_.OAT.Groups.twist_nsmul [AddMonoid X] [TwistAdd X]
    (σ:GalC) (x:X) (n:ℕ):twist σ (n • x) = n • twist σ x :=
  map_nsmul (twistAddEquiv σ) n x
@[simp] theorem _root_.OAT.Groups.twist_zsmul [AddGroup X] [TwistAdd X]
    (σ:GalC) (x:X) (n:ℤ):twist σ (n • x) = n • twist σ x :=
  map_zsmul (twistAddEquiv σ) n x
@[simp] theorem _root_.OAT.Groups.twist_finsetSum [AddCommMonoid X] [TwistAdd X] {ι:Type*}
    (σ:GalC) (s:Finset ι) (f:ι→ X) :
    twist σ (∑ i ∈ s,f i) = ∑ i ∈ s,twist σ (f i) :=
  map_sum (twistAddEquiv σ) f s
public instance _instTwistAddProd [Add X] [Add Y] [TwistAdd X] [TwistAdd Y] :
    TwistAdd (X × Y) where
  twist_add σ x y:= Prod.ext (twist_add σ x.1 y.1) (twist_add σ x.2 y.2)
public instance _instTwistAddForall {ι:Type} {A:ι→ Type} [∀ i,HasSigma (A i)]
    [∀ i,Add (A i)] [∀ i,TwistAdd (A i)]:TwistAdd (∀ i,A i) where
  twist_add σ x y:= funext fun i => twist_add σ (x i) (y i)
end
public def twistRingEquiv [Add X] [Mul X] [TwistAdd X] [TwistMul X] (σ:GalC) :
    X ≃+* X where
  __:= twistMulEquiv σ
  map_add':= twist_add _
@[simp] theorem twistRingEquiv_apply [Add X] [Mul X] [TwistAdd X] [TwistMul X]
    (σ:GalC) (x:X):twistRingEquiv σ x = twist σ x:= rfl
@[simp] theorem twist_one [Monoid X] [TwistMul X] (σ:GalC) :
    twist σ (1:X) = 1 :=
  map_one (twistMulEquiv σ:X ≃* X)
@[simp] theorem twist_inv [Group X] [TwistMul X] (σ:GalC) (x:X) :
    twist σ x⁻¹ = (twist σ x)⁻¹ :=
  map_inv (twistMulEquiv σ) x
@[simp] theorem twist_div [Group X] [TwistMul X] (σ:GalC) (x y:X) :
    twist σ (x / y) = twist σ x / twist σ y :=
  map_div (twistMulEquiv σ) x y
@[simp] theorem twist_pow [Monoid X] [TwistMul X]
    (σ:GalC) (x:X) (n:ℕ):twist σ (x ^ n) = twist σ x ^ n :=
  map_pow (twistMulEquiv σ) x n
@[simp] theorem twist_zpow [Group X] [TwistMul X]
    (σ:GalC) (x:X) (n:ℤ):twist σ (x ^ n) = twist σ x ^ n :=
  map_zpow (twistMulEquiv σ) x n
@[simp] theorem twist_finsetProd [CommMonoid X] [TwistMul X] {ι:Type*}
    (σ:GalC) (s:Finset ι) (f:ι→ X) :
    twist σ (∏ i ∈ s,f i) = ∏ i ∈ s,twist σ (f i) :=
  map_prod (twistMulEquiv σ) f s
public instance:TwistMul ℂ where
  twist_mul σ:= map_mul σ
public instance:TwistAdd ℂ where
  twist_add σ:= map_add σ
public instance [Mul X] [Mul Y] [TwistMul X] [TwistMul Y] :
    TwistMul (X × Y) where
  twist_mul σ x y:= Prod.ext (twist_mul σ x.1 y.1) (twist_mul σ x.2 y.2)
public instance {ι:Type} {A:ι→ Type} [∀ i,HasSigma (A i)]
    [∀ i,Mul (A i)] [∀ i,TwistMul (A i)]:TwistMul (∀ i,A i) where
  twist_mul σ x y:= funext fun i => twist_mul σ (x i) (y i)
public instance:TwistMul ℂˣ where
  twist_mul σ:= map_mul (Units.map σ.toRingHom.toMonoidHom)
section Matrices
variable {l m n:Type}
public instance [Add X] [TwistAdd X]:TwistAdd (Matrix m n X) :=
  inferInstanceAs (TwistAdd (m→ n→ X))
@[simp] theorem twist_matrix_mul [Fintype m] [AddCommMonoid X] [Mul X]
    [TwistAdd X] [TwistMul X] (σ:GalC) (a:Matrix l m X) (b:Matrix m n X) :
    twist σ (a * b) = twist σ a * twist σ b:= by
  ext
  simp only [Matrix.mul_apply,twist_matrix_apply,twist_finsetSum,twist_mul]
public instance [Fintype n] [AddCommMonoid X] [Mul X] [TwistAdd X] [TwistMul X] :
    TwistMul (Matrix n n X) where
  twist_mul:= twist_matrix_mul
public instance [Fintype n] [DecidableEq n]:TwistMul (GL n ℂ) where
  twist_mul σ:= map_mul (GeneralLinearGroup.map σ.toRingHom)
@[simp] theorem twist_matrix_mulVec [Fintype n] [Semiring X] [TwistAdd X] [TwistMul X]
    (σ:GalC) (a:Matrix m n X) (v:n→ X) :
    twist σ (a *ᵥ v) = twist σ a *ᵥ twist σ v :=
  funext fun i => (twistRingEquiv σ).toRingHom.map_mulVec a v i
theorem twist_matrix_det [Fintype n] [DecidableEq n] [CommRing X]
    [TwistAdd X] [TwistMul X] (σ:GalC) (a:Matrix n n X) :
    twist σ a.det = (twist σ a).det :=
  (twistRingEquiv σ).toRingHom.map_det a
@[simp] theorem twist_matrix_transpose (σ:GalC) (a:Matrix m n X) :
    twist σ aᵀ = (twist σ a)ᵀ:= rfl
@[simp] theorem twist_gl_smul [Fintype n] [DecidableEq n]
    (σ:GalC) (g:GL n ℂ) (v:n→ ℂ) :
    twist σ (g • v) = twist σ g • twist σ v :=
  twist_matrix_mulVec σ g.val v
end Matrices
variable {K L:Type} [Field K] [Field L] [Algebra K ℂ] [Algebra L ℂ]
theorem Fixes.refl (K:Type) [Field K] [Algebra K ℂ] :
    Fixes (.refl _) K:= fun _ => rfl
theorem Fixes.symm {σ:GalC} (h:Fixes σ K):Fixes σ.symm K:= by
  intro x
  exact σ.injective ((σ.apply_symm_apply _).trans (h x).symm)
theorem Fixes.trans {σ τ:GalC} (h:Fixes σ K) (h':Fixes τ K) :
    Fixes (σ.trans τ) K:= by
  intro x
  rw [RingEquiv.trans_apply,h,h']
theorem Fixes.of_range_subset {σ:GalC} (hσ:Fixes σ L)
    (h:Set.range (algebraMap K ℂ) ⊆ Set.range (algebraMap L ℂ)) :
    Fixes σ K:= by
  intro x
  obtain ⟨y,hy⟩:= h ⟨x,rfl⟩
  rw [← hy]
  exact hσ y
theorem Fixes.of_tower (K:Type) [Field K] [Algebra K ℂ]
    [Algebra K L] [IsScalarTower K L ℂ] {σ:GalC} (h:Fixes σ L) :
    Fixes σ K:= by
  intro x
  rw [IsScalarTower.algebraMap_apply K L ℂ]
  exact h _
@[simp] theorem Fixes.rat (σ:GalC):Fixes σ ℚ:= by
  intro x
  rw [eq_ratCast,map_ratCast]
theorem fixes_complex_iff {σ:GalC}:Fixes σ ℂ ↔ σ = .refl _ :=
  ⟨fun h => RingEquiv.ext h,by rintro rfl; exact Fixes.refl _⟩
theorem fixes_algEquiv (e:ℂ ≃ₐ[K] ℂ):Fixes e.toRingEquiv K:= e.commutes
public def Fixes.algEquiv {σ:GalC} (h:Fixes σ K):ℂ ≃ₐ[K] ℂ where
  __:= σ
  commutes':= h
theorem IsRationalPoint.mono_range {x:X} (hx:IsRationalPoint K x)
    (h:Set.range (algebraMap K ℂ) ⊆ Set.range (algebraMap L ℂ)) :
    IsRationalPoint L x :=
  fun σ hσ => hx σ (hσ.of_range_subset h)
theorem DefinedOver.mono_range {s:Set X} (hs:DefinedOver K s)
    (h:Set.range (algebraMap K ℂ) ⊆ Set.range (algebraMap L ℂ)) :
    DefinedOver L s :=
  fun σ hσ => hs σ (hσ.of_range_subset h)
theorem EquivariantOver.mono_range {f:X→ Y} (hf:EquivariantOver K f)
    (h:Set.range (algebraMap K ℂ) ⊆ Set.range (algebraMap L ℂ)) :
    EquivariantOver L f :=
  fun σ hσ => hf σ (hσ.of_range_subset h)
theorem RationalOn.mono_range {s:Set X} {f:s→ Y} (hf:RationalOn K f)
    (h:Set.range (algebraMap K ℂ) ⊆ Set.range (algebraMap L ℂ)) :
    RationalOn L f :=
  fun σ hσ => hf σ (hσ.of_range_subset h)
section
variable (L) [Algebra K L] [IsScalarTower K L ℂ]
theorem IsRationalPoint.mono {x:X} (hx:IsRationalPoint K x) :
    IsRationalPoint L x :=
  fun σ hσ => hx σ (hσ.of_tower K)
theorem DefinedOver.mono {s:Set X} (hs:DefinedOver K s) :
    DefinedOver L s :=
  fun σ hσ => hs σ (hσ.of_tower K)
theorem EquivariantOver.mono {f:X→ Y} (hf:EquivariantOver K f) :
    EquivariantOver L f :=
  fun σ hσ => hf σ (hσ.of_tower K)
theorem RationalOn.mono {s:Set X} {f:s→ Y} (hf:RationalOn K f) :
    RationalOn L f :=
  fun σ hσ => hf σ (hσ.of_tower K)
end
theorem IsRationalPoint.of_rat (K:Type) [Field K] [Algebra K ℂ]
    {x:X} (hx:IsRationalPoint ℚ x):IsRationalPoint K x :=
  fun σ _ => hx σ (.rat σ)
theorem DefinedOver.of_rat (K:Type) [Field K] [Algebra K ℂ]
    {s:Set X} (hs:DefinedOver ℚ s):DefinedOver K s :=
  fun σ _ => hs σ (.rat σ)
theorem EquivariantOver.of_rat (K:Type) [Field K] [Algebra K ℂ]
    {f:X→ Y} (hf:EquivariantOver ℚ f):EquivariantOver K f :=
  fun σ _ => hf σ (.rat σ)
theorem RationalOn.of_rat (K:Type) [Field K] [Algebra K ℂ]
    {s:Set X} {f:s→ Y} (hf:RationalOn ℚ f):RationalOn K f :=
  fun σ _ => hf σ (.rat σ)
@[simp] theorem isRationalPoint_complex (x:X):IsRationalPoint ℂ x:= by
  intro σ h
  rw [fixes_complex_iff.mp h,twist_refl]
@[simp] theorem definedOver_complex (s:Set X):DefinedOver ℂ s:= by
  intro σ h x hx
  rwa [fixes_complex_iff.mp h,twist_refl]
@[simp] theorem equivariantOver_complex (f:X→ Y):EquivariantOver ℂ f:= by
  intro σ h x
  rw [fixes_complex_iff.mp h,twist_refl,twist_refl]
@[simp] theorem rationalOn_complex {s:Set X} (f:s→ Y):RationalOn ℂ f:= by
  intro σ h
  rw [fixes_complex_iff.mp h]
  intro x hx hx'
  rw [twist_refl]
  exact congrArg f (Subtype.ext (twist_refl _).symm)
@[simp] theorem definedOver_univ:DefinedOver K (univ:Set X) :=
  fun _ _ _ _ => mem_univ _
@[simp] theorem definedOver_empty:DefinedOver K (∅:Set X) :=
  fun _ _ _ h => h
variable {s t:Set X}
theorem DefinedOver.twist_mem_iff (hs:DefinedOver K s) {σ:GalC} (h:Fixes σ K) {x:X} :
    twist σ x ∈ s ↔ x ∈ s :=
  ⟨fun hx => by simpa using hs σ.symm h.symm hx,fun hx => hs σ h hx⟩
theorem DefinedOver.preimage_twist (hs:DefinedOver K s) {σ:GalC} (h:Fixes σ K) :
    twist σ ⁻¹' s = s :=
  Set.ext fun _ => hs.twist_mem_iff h
theorem DefinedOver.image_twist (hs:DefinedOver K s) {σ:GalC} (h:Fixes σ K) :
    twist σ '' s = s:= by
  calc
    _ = twist σ '' (twist σ ⁻¹' s):= by rw [hs.preimage_twist h]
    _ = _:= image_preimage_eq _ (twist_surjective σ)
theorem DefinedOver.compl (hs:DefinedOver K s):DefinedOver K sᶜ :=
  fun _ h _ hx => mt (hs.twist_mem_iff h).mp hx
theorem DefinedOver.inter (hs:DefinedOver K s) (ht:DefinedOver K t) :
    DefinedOver K (s ∩ t) :=
  fun σ h _ hx => ⟨hs σ h hx.1,ht σ h hx.2⟩
theorem DefinedOver.union (hs:DefinedOver K s) (ht:DefinedOver K t) :
    DefinedOver K (s ∪ t) :=
  fun σ h _ hx => Or.imp (fun h' => hs σ h h') (fun h' => ht σ h h') hx
theorem definedOver_iInter {ι:Sort*} {u:ι→ Set X} (hu:∀ i,DefinedOver K (u i)) :
    DefinedOver K (⋂ i,u i) :=
  fun σ h _ hx => mem_iInter.mpr fun i => hu i σ h (mem_iInter.mp hx i)
theorem definedOver_iUnion {ι:Sort*} {u:ι→ Set X} (hu:∀ i,DefinedOver K (u i)) :
    DefinedOver K (⋃ i,u i):= by
  intro σ h x hx
  obtain ⟨i,hi⟩:= mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i,hu i σ h hi⟩
theorem DefinedOver.prod {u:Set Y} (hs:DefinedOver K s) (hu:DefinedOver K u) :
    DefinedOver K (s ×ˢ u) :=
  fun σ h _ hx => ⟨hs σ h hx.1,hu σ h hx.2⟩
theorem DefinedOver.image {f:X→ Y} (hs:DefinedOver K s) (hf:EquivariantOver K f) :
    DefinedOver K (f '' s):= by
  intro σ h
  rintro _ ⟨x,hx,rfl⟩
  rw [hf σ h]
  exact ⟨_,hs σ h hx,rfl⟩
theorem DefinedOver.preimage {f:Y→ X} (hs:DefinedOver K s) (hf:EquivariantOver K f) :
    DefinedOver K (f ⁻¹' s):= by
  intro σ h y hy
  change f (twist σ y) ∈ s
  rw [← hf σ h]
  exact hs σ h hy
theorem definedOver_singleton_iff {x:X}:DefinedOver K {x} ↔ IsRationalPoint K x:= by
  constructor
  · intro h σ hσ
    exact h σ hσ (mem_singleton _)
  · intro h σ hσ
    rintro _ rfl
    exact h σ hσ
theorem DefinedOver.of_isRationalPoint (h:∀ x ∈ s,IsRationalPoint K x):DefinedOver K s:= by
  intro σ hσ x hx
  rwa [h x hx σ hσ]
theorem DefinedOver.range {f:s→ Y} (hs:DefinedOver K s) (hf:RationalOn K f) :
    DefinedOver K (Set.range f):= by
  intro σ h
  rintro _ ⟨⟨x,hx⟩,rfl⟩
  exact ⟨_,(hf σ h x hx (hs σ h hx)).symm⟩
theorem DefinedOver.preimage_on {u:Set Y} {f:s→ Y} (hu:DefinedOver K u)
    (hs:DefinedOver K s) (hf:RationalOn K f) :
    DefinedOver K (Subtype.val '' (f ⁻¹' u)):= by
  intro σ h
  rintro _ ⟨⟨x,hx⟩,hx',rfl⟩
  refine ⟨⟨_,hs σ h hx⟩,?_,rfl⟩
  rw [mem_preimage,← hf σ h x hx]
  exact hu σ h hx'
theorem IsRationalPoint.map {f:X→ Y} {x:X} (hx:IsRationalPoint K x)
    (hf:EquivariantOver K f):IsRationalPoint K (f x):= by
  intro σ h
  rw [hf σ h,hx σ h]
theorem RationalOn.isRationalPoint {f:s→ Y} (hf:RationalOn K f)
    {x:s} (hx:IsRationalPoint K x.val):IsRationalPoint K (f x):= by
  intro σ h
  have hm:twist σ x.val ∈ s:= by rw [hx σ h]; exact x.prop
  exact (hf σ h x.val x.prop hm).trans (congrArg f (Subtype.ext (hx σ h)))
theorem isRationalPoint_algebraMap (x:K) :
    IsRationalPoint K (algebraMap K ℂ x) :=
  fun _ h => h x
@[simp] theorem isRationalPoint_one [Monoid X] [TwistMul X] :
    IsRationalPoint K (1:X) :=
  fun σ _ => twist_one σ
theorem IsRationalPoint.mul [Mul X] [TwistMul X]
    {x y:X} (hx:IsRationalPoint K x) (hy:IsRationalPoint K y) :
    IsRationalPoint K (x * y):= by
  intro σ h
  rw [twist_mul,hx σ h,hy σ h]
theorem IsRationalPoint.inv [Group X] [TwistMul X] {x:X}
    (hx:IsRationalPoint K x):IsRationalPoint K x⁻¹:= by
  intro σ h
  rw [twist_inv,hx σ h]
theorem isRationalPoint_prod_iff {x:X × Y} :
    IsRationalPoint K x ↔ IsRationalPoint K x.1 ∧ IsRationalPoint K x.2 :=
  ⟨fun h => ⟨fun σ hσ => congrArg Prod.fst (h σ hσ),fun σ hσ => congrArg Prod.snd (h σ hσ)⟩,
    fun h σ hσ => Prod.ext (h.1 σ hσ) (h.2 σ hσ)⟩
theorem isRationalPoint_pi_iff {ι:Type} {A:ι→ Type} [∀ i,HasSigma (A i)] {x:∀ i,A i} :
    IsRationalPoint K x ↔ ∀ i,IsRationalPoint K (x i) :=
  ⟨fun h i σ hσ => congrFun (h σ hσ) i,
    fun h σ hσ => funext fun i => h i σ hσ⟩
theorem isRationalPoint_matrix_iff {m n:Type} {a:Matrix m n X} :
    IsRationalPoint K a ↔ ∀ i j,IsRationalPoint K (a i j) :=
  isRationalPoint_pi_iff.trans (forall_congr' fun _ => isRationalPoint_pi_iff)
theorem isRationalPoint_units_iff {x:ℂˣ} :
    IsRationalPoint K x ↔ IsRationalPoint K (x:ℂ) :=
  ⟨fun h σ hσ => congrArg Units.val (h σ hσ),
    fun h σ hσ => Units.ext (h σ hσ)⟩
theorem isRationalPoint_gl_iff {n:Type} [Fintype n] [DecidableEq n] {g:GL n ℂ} :
    IsRationalPoint K g ↔ IsRationalPoint K g.val :=
  ⟨fun h σ hσ => congrArg Units.val (h σ hσ),
    fun h σ hσ => Units.ext (h σ hσ)⟩
theorem equivariantOver_id:EquivariantOver K (id:X→ X) :=
  fun _ _ _ => rfl
theorem equivariantOver_const {y:Y} (hy:IsRationalPoint K y) :
    EquivariantOver K (fun _:X => y) :=
  fun σ h _ => hy σ h
theorem EquivariantOver.comp {f:X→ Y} {g:Y→ Z}
    (hg:EquivariantOver K g) (hf:EquivariantOver K f) :
    EquivariantOver K (g ∘ f) :=
  fun σ h x => (hg σ h (f x)).trans (congrArg g (hf σ h x))
theorem equivariantOver_prod_iff {f:X→ Y × Z} :
    EquivariantOver K f ↔ EquivariantOver K (fun x => (f x).1) ∧
      EquivariantOver K (fun x => (f x).2) :=
  ⟨fun h => ⟨fun σ hσ x => congrArg Prod.fst (h σ hσ x),
    fun σ hσ x => congrArg Prod.snd (h σ hσ x)⟩,
    fun h σ hσ x => Prod.ext (h.1 σ hσ x) (h.2 σ hσ x)⟩
theorem equivariantOver_pi_iff {ι:Type} {A:ι→ Type} [∀ i,HasSigma (A i)]
    {f:X→ (∀ i,A i)} :
    EquivariantOver K f ↔ ∀ i,EquivariantOver K (fun x => f x i) :=
  ⟨fun h i σ hσ x => congrFun (h σ hσ x) i,
    fun h σ hσ x => funext fun i => h i σ hσ x⟩
theorem EquivariantOver.mul [Mul Y] [TwistMul Y]
    {f g:X→ Y} (hf:EquivariantOver K f) (hg:EquivariantOver K g) :
    EquivariantOver K (fun x => f x * g x):= by
  intro σ h x
  rw [twist_mul,hf σ h,hg σ h]
theorem EquivariantOver.inv [Group Y] [TwistMul Y]
    {f:X→ Y} (hf:EquivariantOver K f) :
    EquivariantOver K (fun x => (f x)⁻¹):= by
  intro σ h x
  rw [twist_inv,hf σ h]
theorem EquivariantOver.restrict {f:X→ Y} (hf:EquivariantOver K f) (s:Set X) :
    RationalOn K (s.domRestrict f) :=
  fun σ h x _ _ => hf σ h x
theorem rationalOn_val:RationalOn K (Subtype.val:s→ X) :=
  equivariantOver_id.restrict s
theorem rationalOn_const {y:Y} (hy:IsRationalPoint K y) :
    RationalOn K (fun _:s => y) :=
  (equivariantOver_const hy).restrict s
theorem rationalOn_iff {f:s→ Y} :
    RationalOn K f ↔ ∀ σ:GalC,Fixes σ K→ ∀ ⦃x x':s⦄,
      twist σ x.val = x'.val→ twist σ (f x) = f x':= by
  constructor
  · intro h σ hσ
    rintro ⟨x,hx⟩ ⟨x',hx'⟩ (e:twist σ x = x')
    subst x'
    exact h σ hσ x hx hx'
  · intro h σ hσ x hx hx'
    exact h σ hσ rfl
theorem RationalOn.twist_eq {f:s→ Y} (hf:RationalOn K f)
    {σ:GalC} (hσ:Fixes σ K) {x x':s} (h:twist σ x.val = x'.val) :
    twist σ (f x) = f x' :=
  rationalOn_iff.mp hf σ hσ h
theorem RationalOn.comp {u:Set Y} {f:s→ u} {g:u→ Z}
    (hg:RationalOn K g) (hf:RationalOn K (fun x => (f x).val)) :
    RationalOn K (g ∘ f) :=
  rationalOn_iff.mpr fun _ hσ _ _ h => hg.twist_eq hσ (hf.twist_eq hσ h)
theorem RationalOn.subset {f:s→ Y} (hf:RationalOn K f) (h:t ⊆ s) :
    RationalOn K (f ∘ Set.inclusion h) :=
  hf.comp rationalOn_val
theorem EquivariantOver.comp_rationalOn {f:s→ Y} {g:Y→ Z}
    (hg:EquivariantOver K g) (hf:RationalOn K f) :
    RationalOn K (g ∘ f) :=
  rationalOn_iff.mpr fun σ hσ x _ h =>
    (hg σ hσ (f x)).trans (congrArg g (hf.twist_eq hσ h))
theorem rationalOn_prod_iff {f:s→ Y × Z} :
    RationalOn K f ↔ RationalOn K (fun x => (f x).1) ∧ RationalOn K (fun x => (f x).2) :=
  ⟨fun h => ⟨fun σ hσ x hx hx' => congrArg Prod.fst (h σ hσ x hx hx'),
    fun σ hσ x hx hx' => congrArg Prod.snd (h σ hσ x hx hx')⟩,
    fun h σ hσ x hx hx' => Prod.ext (h.1 σ hσ x hx hx') (h.2 σ hσ x hx hx')⟩
theorem rationalOn_pi_iff {ι:Type} {A:ι→ Type} [∀ i,HasSigma (A i)]
    {f:s→ (∀ i,A i)} :
    RationalOn K f ↔ ∀ i,RationalOn K (fun x => f x i) :=
  ⟨fun h i σ hσ x hx hx' => congrFun (h σ hσ x hx hx') i,
    fun h σ hσ x hx hx' => funext fun i => h i σ hσ x hx hx'⟩
theorem rationalOn_matrix_iff {m n:Type} {f:s→ Matrix m n Y} :
    RationalOn K f ↔ ∀ i j,RationalOn K (fun x => f x i j) :=
  rationalOn_pi_iff.trans (forall_congr' fun _ => rationalOn_pi_iff)
theorem rationalOn_gl_iff {n:Type} [Fintype n] [DecidableEq n] {f:s→ GL n ℂ} :
    RationalOn K f ↔ RationalOn K (fun x => (f x).val) :=
  ⟨fun h σ hσ x hx hx' => congrArg Units.val (h σ hσ x hx hx'),
    fun h σ hσ x hx hx' => Units.ext (h σ hσ x hx hx')⟩
theorem RationalOn.mul [Mul Y] [TwistMul Y]
    {f g:s→ Y} (hf:RationalOn K f) (hg:RationalOn K g) :
    RationalOn K (fun x => f x * g x):= by
  intro σ h x hx hx'
  rw [twist_mul,hf σ h x hx hx',hg σ h x hx hx']
theorem RationalOn.inv [Group Y] [TwistMul Y]
    {f:s→ Y} (hf:RationalOn K f) :
    RationalOn K (fun x => (f x)⁻¹):= by
  intro σ h x hx hx'
  rw [twist_inv,hf σ h x hx hx']
end OAT.Groups
section
open OAT.Groups
variable {X Y:Type} [HasSigma X] [HasSigma Y] {K:Type} [Field K] [Algebra K ℂ]
@[simp] theorem _root_.OAT.Groups.isRationalPoint_zero [AddMonoid X] [TwistAdd X] :
    IsRationalPoint K (0:X) :=
  fun σ _ => twist_zero σ
theorem _root_.OAT.Groups.IsRationalPoint.add [Add X] [TwistAdd X]
    {x y:X} (hx:IsRationalPoint K x) (hy:IsRationalPoint K y) :
    IsRationalPoint K (x + y):= by
  intro σ h
  rw [twist_add,hx σ h,hy σ h]
theorem _root_.OAT.Groups.IsRationalPoint.neg [AddGroup X] [TwistAdd X] {x:X}
    (hx:IsRationalPoint K x):IsRationalPoint K (-x):= by
  intro σ h
  rw [twist_neg,hx σ h]
theorem _root_.OAT.Groups.EquivariantOver.add [Add Y] [TwistAdd Y]
    {f g:X→ Y} (hf:EquivariantOver K f) (hg:EquivariantOver K g) :
    EquivariantOver K (fun x => f x + g x):= by
  intro σ h x
  rw [twist_add,hf σ h,hg σ h]
theorem _root_.OAT.Groups.EquivariantOver.neg [AddGroup Y] [TwistAdd Y]
    {f:X→ Y} (hf:EquivariantOver K f) :
    EquivariantOver K (fun x => -f x):= by
  intro σ h x
  rw [twist_neg,hf σ h]
theorem _root_.OAT.Groups.RationalOn.add [Add Y] [TwistAdd Y] {s:Set X}
    {f g:s→ Y} (hf:RationalOn K f) (hg:RationalOn K g) :
    RationalOn K (fun x => f x + g x):= by
  intro σ h x hx hx'
  rw [twist_add,hf σ h x hx hx',hg σ h x hx hx']
theorem _root_.OAT.Groups.RationalOn.neg [AddGroup Y] [TwistAdd Y] {s:Set X}
    {f:s→ Y} (hf:RationalOn K f) :
    RationalOn K (fun x => -f x):= by
  intro σ h x hx hx'
  rw [twist_neg,hf σ h x hx hx']
end
end
end

-- Groups.Group.Defs
section
noncomputable section
namespace OAT.Groups
open Set
variable {X:Type} [Group X] [Preaffine X]
public def zSubgroupClosure (s:Set X):Subgroup X :=
  sInf {G:Subgroup X | s ⊆ G ∧ ZClosed (G:Set X)}
public def zSubgroupClosureOver (K:Type) [Field K] [Algebra K ℂ] [HasSigma X]
    (s:Set X):Subgroup X :=
  sInf {G:Subgroup X | s ⊆ G ∧ ZClosed (G:Set X) ∧ DefinedOver K (G:Set X)}
public def zIdentityComponent (G:Subgroup X):Subgroup X :=
  Subgroup.closure (@connectedComponentIn X (zariski X) G 1)
lemma subset_zSubgroupClosure (s:Set X):s ⊆ zSubgroupClosure s :=
  fun _ hx => Subgroup.mem_sInf.mpr fun _ h => h.1 hx
lemma zSubgroupClosure_minimal {s:Set X} {G:Subgroup X}
    (h:s ⊆ G) (hG:ZClosed (G:Set X)) :
    zSubgroupClosure s ≤ G:= by
  apply sInf_le
  exact ⟨h,hG⟩
lemma zClosed_zSubgroupClosure (s:Set X):ZClosed (zSubgroupClosure s:Set X):= by
  rw [zSubgroupClosure,Subgroup.coe_sInf]
  let:= zariski X
  exact isClosed_biInter fun _ h => h.2
lemma zSubgroupClosure_mono {s t:Set X} (h:s ⊆ t):zSubgroupClosure s ≤ zSubgroupClosure t :=
  zSubgroupClosure_minimal (h.trans (subset_zSubgroupClosure t)) (zClosed_zSubgroupClosure t)
lemma ZClosed.zSubgroupClosure_eq {G:Subgroup X} (h:ZClosed (G:Set X)) :
    zSubgroupClosure (G:Set X) = G :=
  le_antisymm (zSubgroupClosure_minimal (Subset.refl _) h) (subset_zSubgroupClosure _)
section
variable (K:Type) [Field K] [Algebra K ℂ] [HasSigma X]
lemma subset_zSubgroupClosureOver (s:Set X):s ⊆ zSubgroupClosureOver K s :=
  fun _ hx => Subgroup.mem_sInf.mpr fun _ h => h.1 hx
variable {K} in
lemma zSubgroupClosureOver_minimal {s:Set X} {G:Subgroup X}
    (h:s ⊆ G) (hG:ZClosed (G:Set X)) (hK:DefinedOver K (G:Set X)) :
    zSubgroupClosureOver K s ≤ G:= by
  apply sInf_le
  exact ⟨h,hG,hK⟩
lemma zClosed_zSubgroupClosureOver (s:Set X):ZClosed (zSubgroupClosureOver K s:Set X):= by
  rw [zSubgroupClosureOver,Subgroup.coe_sInf]
  let:= zariski X
  exact isClosed_biInter fun _ h => h.2.1
lemma definedOver_zSubgroupClosureOver (s:Set X) :
    DefinedOver K (zSubgroupClosureOver K s:Set X):= by
  intro σ hσ x hx
  exact Subgroup.mem_sInf.mpr fun G h => h.2.2 σ hσ (Subgroup.mem_sInf.mp hx G h)
lemma zSubgroupClosureOver_mono {s t:Set X} (h:s ⊆ t) :
    zSubgroupClosureOver K s ≤ zSubgroupClosureOver K t :=
  zSubgroupClosureOver_minimal (h.trans (subset_zSubgroupClosureOver K t))
    (zClosed_zSubgroupClosureOver K t) (definedOver_zSubgroupClosureOver K t)
variable {K} in
lemma ZClosed.zSubgroupClosureOver_eq {G:Subgroup X} (h:ZClosed (G:Set X))
    (hK:DefinedOver K (G:Set X)) :
    zSubgroupClosureOver K (G:Set X) = G :=
  le_antisymm (zSubgroupClosureOver_minimal (Subset.refl _) h hK) (subset_zSubgroupClosureOver ..)
lemma zSubgroupClosure_le_zSubgroupClosureOver (s:Set X) :
    zSubgroupClosure s ≤ zSubgroupClosureOver K s :=
  zSubgroupClosure_minimal (subset_zSubgroupClosureOver K s) (zClosed_zSubgroupClosureOver K s)
end
lemma zIdentityComponent_le (G:Subgroup X):zIdentityComponent G ≤ G:= by
  let:= zariski X
  exact (Subgroup.closure_le G).mpr (connectedComponentIn_subset ..)
lemma zIdentityComponent_mono {G H:Subgroup X} (h:G ≤ H) :
    zIdentityComponent G ≤ zIdentityComponent H:= by
  let:= zariski X
  exact Subgroup.closure_mono (connectedComponentIn_mono _ h)
lemma ZConnected.subset_zIdentityComponent {s:Set X} (hs:ZConnected s) {G:Subgroup X}
    (h:s ⊆ G) (h1:1 ∈ s):s ⊆ zIdentityComponent G:= by
  let:= zariski X
  exact (hs.2.subset_connectedComponentIn h1 h).trans Subgroup.subset_closure
lemma ZConnected.le_zIdentityComponent {G H:Subgroup X} (hG:ZConnected (G:Set X))
    (h:G ≤ H):G ≤ zIdentityComponent H :=
  hG.subset_zIdentityComponent h G.one_mem
lemma ZConnected.zIdentityComponent_eq {G:Subgroup X} (hG:ZConnected (G:Set X)) :
    zIdentityComponent G = G :=
  le_antisymm (zIdentityComponent_le G) (hG.le_zIdentityComponent le_rfl)
end OAT.Groups
end
end

-- Curves.Paths.ProPath
section
section
noncomputable section
namespace OAT.Curves
open Path.Homotopic.Quotient Function Topology
open ProfiniteGrp.ProfiniteCompletion (completion)
universe u
variable {X:Type u} [TopologicalSpace X] {w x y z:X}
variable {G:Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
namespace ProPath
public abbrev LoopCompletion (x:X):Type u :=
  completion (GrpCat.of (FundamentalGroup X x))
public def eta (x:X):FundamentalGroup X x →* LoopCompletion x :=
  (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of (FundamentalGroup X x))).hom
theorem denseRange_eta (x:X):DenseRange (eta x) :=
  ProfiniteGrp.ProfiniteCompletion.denseRange _
public def lift (f:FundamentalGroup X x →* G):LoopCompletion x →ₜ* G :=
  (ProfiniteGrp.ProfiniteCompletion.lift
    (P:= ProfiniteGrp.of G) (GrpCat.ofHom f)).hom
@[simp]
theorem lift_eta (f:FundamentalGroup X x →* G) (p:FundamentalGroup X x) :
    lift f (eta x p) = f p :=
  CategoryTheory.ConcreteCategory.congr_hom
    (ProfiniteGrp.ProfiniteCompletion.lift_eta (P:= ProfiniteGrp.of G)
      (GrpCat.ofHom f)) p
open scoped Classical in
public def route (h:Joined x y):πpath x y :=
  if e:y = x then (refl x).cast rfl e else .mk h.somePath
@[simp] theorem route_self (x:X):route (Joined.refl x) = refl x:= by
  simp [route]
end ProPath
public structure ProPath (x y:X) where
  joined:Joined x y
  loop:ProPath.LoopCompletion x
namespace ProPath
theorem loop_injective:Injective (loop:ProPath x y→ _):= by
  rintro ⟨⟩ ⟨⟩
  simp
public instance:TopologicalSpace (ProPath x y) :=
  .induced loop inferInstance
theorem isEmbedding_loop:IsEmbedding (loop:ProPath x y→ _) :=
  ⟨⟨rfl⟩,loop_injective⟩
theorem continuous_loop:Continuous (loop:ProPath x y→ _) :=
  isEmbedding_loop.continuous
public instance:T2Space (ProPath x y) :=
  isEmbedding_loop.t2Space
theorem continuous_mk (h:Joined x y):Continuous (ProPath.mk h) :=
  isEmbedding_loop.continuous_iff.mpr continuous_id
theorem mk_surjective (h:Joined x y):Surjective (ProPath.mk h) :=
  fun p => ⟨p.loop,rfl⟩
public instance:CompactSpace (ProPath x y):= by
  rcases isEmpty_or_nonempty (ProPath x y) with h|⟨⟨p⟩⟩
  · infer_instance
  exact (mk_surjective p.joined).compactSpace (continuous_mk _)
public instance:TotallyDisconnectedSpace (ProPath x y) where
  isTotallyDisconnected_univ _ _ hs _ ha _ hb :=
    loop_injective ((hs.image _ continuous_loop.continuousOn).subsingleton
      (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb))
theorem joined_path (p:πpath x y):Joined x y:= ⟨p.out⟩
public def of (p:πpath x y):ProPath x y :=
  ⟨joined_path p,eta x (p.trans (route (joined_path p)).symm)⟩
theorem loop_of (p:πpath x y) :
    (of p).loop = eta x (p.trans (route (joined_path p)).symm):= rfl
@[simp] theorem loop_of_loop (p:πpath x x):(of p).loop = eta x p:= by
  simp [loop_of]
theorem denseRange_of:DenseRange (of:πpath x y→ _):= by
  intro p
  have hd:= (mk_surjective p.joined).denseRange.comp (denseRange_eta x) (continuous_mk _)
  refine closure_mono ?_ (hd p)
  rintro _ ⟨l,rfl⟩
  refine ⟨(show πpath x x from l).trans (route p.joined),loop_injective ?_⟩
  rw [loop_of]
  simp
theorem induction {motive:ProPath x y→ Prop}
    (closed:IsClosed {p | motive p})
    (of:∀ p:πpath x y,motive (ProPath.of p))
    (p:ProPath x y):motive p :=
  denseRange_of.induction_on p closed of
theorem induction₂ {motive:ProPath w x→ ProPath y z→ Prop}
    (closed:IsClosed {p:_ × _ | motive p.1 p.2})
    (of:∀ p q,motive (ProPath.of p) (ProPath.of q))
    (p:ProPath w x) (q:ProPath y z):motive p q :=
  (denseRange_of.prodMap denseRange_of).induction_on (p:= fun r => motive r.1 r.2)
    (p,q) closed (fun r => of r.1 r.2)
public def cast (p:ProPath w x) (h:y = w) (k:z = x):ProPath y z :=
  h ▸ k ▸ p
@[simp] theorem cast_rfl (p:ProPath x y):p.cast rfl rfl = p:= rfl
@[simp] theorem cast_cast (p:ProPath w x) {a b:X}
    (h:y = w) (k:z = x) (i:a = y) (j:b = z) :
    (p.cast h k).cast i j = p.cast (i.trans h) (j.trans k):= by subst_vars; rfl
@[simp] theorem of_cast (p:πpath w x) (h:y = w) (k:z = x) :
    of (p.cast h k) = (of p).cast h k:= by subst_vars; simp
theorem continuous_cast (h:y = w) (k:z = x) :
    Continuous (fun p:ProPath w x => p.cast h k):= by
  subst_vars
  exact continuous_id
public def refl (x:X):ProPath x x:= of (.refl x)
@[simp] theorem of_refl (x:X):of (.refl x) = refl x:= rfl
@[simp] theorem cast_refl (h:y = x):(refl x).cast h h = refl y :=
  by subst_vars; rfl
public def conjBase (p:πpath x y) :
    LoopCompletion y →ₜ* LoopCompletion x :=
  lift
    { toFun:= fun q => eta x (p.trans ((show πpath y y from q).trans p.symm))
      map_one':= by
        rw [FundamentalGroup.one_def,refl_trans,trans_symm]
        exact map_one _
      map_mul':= by
        intro a b
        rw [← map_mul,FundamentalGroup.mul_def,FundamentalGroup.mul_def]
        simp }
theorem conjBase_eta (p:πpath x y) (q:πpath y y) :
    conjBase p (eta y q) = eta x (p.trans (q.trans p.symm)) :=
  lift_eta _ _
public def trans (p:ProPath x y) (q:ProPath y z):ProPath x z :=
  ⟨p.joined.trans q.joined,
    (of ((route p.joined).trans (route q.joined))).loop *
      conjBase (route p.joined) q.loop * p.loop⟩
@[simp] theorem of_trans (p:πpath x y) (q:πpath y z) :
    of (p.trans q) = (of p).trans (of q):= by
  apply loop_injective
  simp only [trans,loop_of,conjBase_eta]
  rw [← map_mul,← map_mul,FundamentalGroup.mul_def,FundamentalGroup.mul_def]
  simp
theorem continuous_trans:Continuous
    (fun p:ProPath x y × ProPath y z => p.1.trans p.2):= by
  rcases isEmpty_or_nonempty (ProPath x y × ProPath y z) with h|⟨⟨p⟩⟩
  · exact continuous_of_discreteTopology
  refine (continuous_mk (p.1.joined.trans p.2.joined)).comp
    (((continuous_const (y:= (of ((route p.1.joined).trans (route p.2.joined))).loop)).mul
      ((conjBase (route p.1.joined)).continuous.comp
      (continuous_loop.comp continuous_snd))).mul (continuous_loop.comp continuous_fst))
private lemma continuous_trans_pair {Y:Type*} [TopologicalSpace Y] {f:Y→ ProPath x y} {g:Y→ ProPath y z}
    (hf:Continuous f) (hg:Continuous g):Continuous (fun a => (f a).trans (g a)) :=
  Continuous.comp (f:= fun a => (f a,g a)) (g:= fun r:ProPath x y × ProPath y z => r.1.trans r.2)
    continuous_trans (hf.prodMk hg)
private lemma continuous_trans_left (p:ProPath x y):Continuous (fun q:ProPath y z => p.trans q) :=
  continuous_trans_pair continuous_const continuous_id
private lemma continuous_trans_right (q:ProPath y z):Continuous (fun p:ProPath x y => p.trans q) :=
  continuous_trans_pair continuous_id continuous_const
theorem cast_trans (p:ProPath x y) (q:ProPath y z)
    {a b c:X} (h:a = x) (i:b = y) (j:c = z) :
    (p.trans q).cast h j = (p.cast h i).trans (q.cast i j):= by subst_vars; rfl
@[simp] theorem trans_cast_cast (p:ProPath x y) (q:ProPath y z)
    {a b c:X} (h:a = x) (i:b = y) (j:c = z) :
    (p.cast h i).trans (q.cast i j) = (p.trans q).cast h j:= by subst_vars; rfl
@[simp] theorem refl_trans (p:ProPath x y):(refl x).trans p = p:= by
  induction p using induction
  · exact isClosed_eq (continuous_trans_left (refl x)) continuous_id
  · simp only [← of_refl,← of_trans,Path.Homotopic.Quotient.refl_trans]
@[simp] theorem trans_refl (p:ProPath x y):p.trans (refl y) = p:= by
  induction p using induction
  · exact isClosed_eq (continuous_trans_right (refl y)) continuous_id
  · simp only [← of_refl,← of_trans,Path.Homotopic.Quotient.trans_refl]
@[simp] theorem trans_assoc (p:ProPath w x) (q:ProPath x y) (r:ProPath y z) :
    (p.trans q).trans r = p.trans (q.trans r):= by
  induction p using induction with
  | closed => exact isClosed_eq ((continuous_trans_right r).comp (continuous_trans_right q)) (continuous_trans_right (q.trans r))
  | of p =>
  induction q,r using induction₂
  · exact isClosed_eq (continuous_trans_pair ((continuous_trans_left (of p)).comp continuous_fst) continuous_snd) ((continuous_trans_left (of p)).comp continuous_trans)
  simp only [← of_trans,Path.Homotopic.Quotient.trans_assoc]
public def symm (p:ProPath x y):ProPath y x :=
  ⟨p.joined.symm,
   (of (route p.joined).symm).loop * conjBase (route p.joined).symm p.loop⁻¹⟩
@[simp] theorem of_symm (p:πpath x y):of p.symm = (of p).symm:= by
  apply loop_injective
  simp only [symm,loop_of]
  rw [← map_inv,FundamentalGroup.inv_def,conjBase_eta,
      ← map_mul,FundamentalGroup.mul_def]
  simp
theorem continuous_symm:Continuous (symm:ProPath x y→ _):= by
  rcases isEmpty_or_nonempty (ProPath x y) with h|⟨⟨p⟩⟩
  · exact continuous_of_discreteTopology
  let u:= (route p.joined).symm
  exact (continuous_mk p.joined.symm).comp
    ((continuous_const (y:= (of u).loop)).mul
      ((conjBase u).continuous.comp continuous_loop.inv))
@[simp] theorem symm_refl (x:X):(refl x).symm = refl x:= by
  rw [← of_refl,← of_symm,πpath.symm_refl]
@[simp] theorem symm_symm (p:ProPath x y):p.symm.symm = p:= by
  induction p using induction
  · exact isClosed_eq (continuous_symm.comp continuous_symm) continuous_id
  · rw [← of_symm,← of_symm,πpath.symm_symm]
@[simp] theorem trans_symm (p:ProPath x y):p.trans p.symm = refl x:= by
  induction p using induction
  · exact isClosed_eq (continuous_trans_pair continuous_id continuous_symm) (continuous_const (y:= refl x))
  · rw [← of_symm,← of_trans,Path.Homotopic.Quotient.trans_symm,of_refl]
@[simp] theorem symm_trans (p:ProPath x y):p.symm.trans p = refl y:= by
  simpa only [symm_symm] using trans_symm p.symm
@[simp] theorem trans_symm_trans (p:ProPath x y) (q:ProPath x z) :
    p.trans (p.symm.trans q) = q:= by rw [← trans_assoc,trans_symm,refl_trans]
@[simp] theorem symm_trans_trans (p:ProPath x y) (q:ProPath y z) :
    p.symm.trans (p.trans q) = q:= by rw [← trans_assoc,symm_trans,refl_trans]
@[simp] theorem trans_left_cancel_iff (p:ProPath x y) (q r:ProPath y z) :
    p.trans q = p.trans r ↔ q = r:= by
  constructor
  · intro h; simpa using congrArg p.symm.trans h
  · exact congrArg _
@[simp] theorem trans_right_cancel_iff (p q:ProPath x y) (r:ProPath y z) :
    p.trans r = q.trans r ↔ p = q:= by
  constructor
  · intro h; simpa using congrArg (·.trans r.symm) h
  · rintro rfl; rfl
@[simp] theorem symm_of_trans (p:ProPath x y) (q:ProPath y z) :
    (p.trans q).symm = q.symm.trans p.symm :=
  (trans_left_cancel_iff (p.trans q) ..).mp (by rw [trans_symm]; simp)
@[simp] theorem symm_cast (p:ProPath w x) (h:y = w) (k:z = x) :
    (p.cast h k).symm = p.symm.cast k h:= by subst_vars; rfl
public instance:Group (ProPath x x) where
  mul p q:= q.trans p
  mul_assoc p q r:= (r.trans_assoc q p).symm
  one:= refl x
  one_mul:= trans_refl
  mul_one:= refl_trans
  inv:= symm
  inv_mul_cancel:= trans_symm
theorem one_def:(1:ProPath x x) = refl x:= rfl
theorem mul_def (p q:ProPath x x):p * q = q.trans p:= rfl
theorem inv_def (p:ProPath x x):p⁻¹ = p.symm:= rfl
public instance:IsTopologicalGroup (ProPath x x) where
  continuous_mul:= by simp only [mul_def]; exact continuous_trans_pair continuous_snd continuous_fst
  continuous_inv:= by simp only [inv_def]; exact continuous_symm
public def ofLoop (x:X):FundamentalGroup X x →* ProPath x x where
  toFun:= of
  map_one':= rfl
  map_mul' p q:= of_trans q p
public def loopEquiv (x:X):ProPath x x ≃ₜ* LoopCompletion x where
  toFun:= loop
  invFun:= mk (Joined.refl x)
  left_inv _:= rfl
  right_inv _:= rfl
  continuous_toFun:= continuous_loop
  continuous_invFun:= continuous_mk (Joined.refl x)
  map_mul' p q:= by
    induction p,q using induction₂
    · exact isClosed_eq (continuous_loop.comp continuous_mul) ((continuous_loop.comp continuous_fst).mul (continuous_loop.comp continuous_snd))
    · rw [mul_def,← of_trans,loop_of_loop,loop_of_loop,loop_of_loop]
      exact map_mul _ _ _
@[simp] theorem loopEquiv_of (p:πpath x x) :
    loopEquiv x (of p) = eta x p:= loop_of_loop p
public def extendHom (f:FundamentalGroup X x →* G):ProPath x x →ₜ* G :=
  (lift f).comp (loopEquiv x)
@[simp] theorem extendHom_of (f:FundamentalGroup X x →* G) (p:πpath x x) :
    extendHom f (of p) = f p:= by
  change lift f (loopEquiv x (of p)) = _
  rw [loopEquiv_of,lift_eta]
public def transHomeomorph (x:X) (q:ProPath y z) :
    ProPath x y ≃ₜ ProPath x z where
  toFun p:= p.trans q
  invFun p:= p.trans q.symm
  left_inv _:= by simp
  right_inv _:= by simp
  continuous_toFun:= continuous_trans_right q
  continuous_invFun:= continuous_trans_right q.symm
@[simp] theorem transHomeomorph_apply (q:ProPath y z) (p:ProPath x y) :
    transHomeomorph x q p = p.trans q:= rfl
section
variable {D:Type*} [TopologicalSpace D]
public def Extendable (f:πpath x y→ D):Prop :=
  ∃ g:ProPath x y→ D,Continuous g ∧ ∀ p,g (of p) = f p
public def Extendable.extension {f:πpath x y→ D} (h:Extendable f) :
    ProPath x y→ D:= h.choose
theorem Extendable.continuous_extension {f:πpath x y→ D} (h:Extendable f) :
    Continuous h.extension:= h.choose_spec.1
@[simp] theorem Extendable.extension_of {f:πpath x y→ D} (h:Extendable f)
    (p:πpath x y) :
    h.extension (of p) = f p:= h.choose_spec.2 p
theorem extendable_of_hom {f:πpath x y→ D} (ρ:FundamentalGroup X x →* G)
    (g:πpath x y→ G→ D)
    (hg:∀ p,Continuous (g p))
    (h:∀ (l:πpath x x) (p:πpath x y),g p (ρ l) = f (l.trans p)) :
    Extendable f:= by
  rcases isEmpty_or_nonempty (ProPath x y) with he|⟨⟨r⟩⟩
  · exact ⟨isEmptyElim,continuous_of_discreteTopology,fun p => isEmptyElim (of p)⟩
  let p:= route r.joined
  refine ⟨fun q => g p (lift ρ q.loop),(hg p).comp ((lift ρ).continuous.comp continuous_loop),
    fun q => ?_⟩
  simp [loop_of,h,p]
end
variable {Y Z:Type u} [TopologicalSpace Y] [TopologicalSpace Z]
theorem extendable_map (f:C(X,Y)) :
    Extendable (fun p:πpath x y => of (p.map f)):= by
  refine extendable_of_hom ((ofLoop (f x)).comp (FundamentalGroup.map f x))
    (fun p q => q.trans (of (p.map f))) (fun p => continuous_trans_right (of (p.map f))) ?_
  intro l p
  rw [πpath.map_trans,of_trans]
  rfl
public def map (f:C(X,Y)):ProPath x y→ ProPath (f x) (f y) :=
  (extendable_map f).extension
theorem continuous_map (f:C(X,Y)) :
    Continuous (map f:ProPath x y→ _) :=
  (extendable_map f).continuous_extension
@[simp] theorem map_of (f:C(X,Y)) (p:πpath x y) :
    (of p).map f = of (p.map f) :=
  (extendable_map f).extension_of _
@[simp] theorem map_refl (f:C(X,Y)) (x:X) :
    (refl x).map f = refl (f x):= map_of f (.refl x)
@[simp] theorem map_trans (f:C(X,Y)) (p:ProPath x y) (q:ProPath y z) :
    (p.trans q).map f = (p.map f).trans (q.map f):= by
  induction p,q using induction₂
  · exact isClosed_eq ((continuous_map f).comp continuous_trans) (continuous_trans_pair ((continuous_map f).comp continuous_fst) ((continuous_map f).comp continuous_snd))
  · simp only [← of_trans,map_of,πpath.map_trans]
@[simp] theorem map_symm (f:C(X,Y)) (p:ProPath x y) :
    p.symm.map f = (p.map f).symm:= by
  induction p using induction
  · exact isClosed_eq ((continuous_map f).comp continuous_symm) (continuous_symm.comp (continuous_map f))
  · simp only [← of_symm,map_of,πpath.map_symm]
@[simp] theorem map_cast (f:C(X,Y)) (p:ProPath w x) (h:y = w) (k:z = x) :
    (p.cast h k).map f = (p.map f).cast (congrArg f h) (congrArg f k):= by subst_vars; rfl
theorem map_comp (p:ProPath x y) (f:C(X,Y)) (g:C(Y,Z)) :
    p.map (g.comp f) = (p.map f).map g:= by
  induction p using induction
  · exact isClosed_eq (continuous_map (g.comp f)) ((continuous_map g).comp (continuous_map f))
  · rw [map_of,map_of,map_of,Path.Homotopic.Quotient.map_comp]
@[simp] theorem map_id (p:ProPath x y):p.map (.id X) = p:= by
  induction p using induction
  · exact isClosed_eq (g:= fun p:ProPath x y => p) (continuous_map (.id X)) continuous_id
  · simp
theorem map_congr (p:ProPath x y) {f g:C(X,Y)} (h:∀ a,f a = g a) :
    p.map f = (p.map g).cast (h x) (h y):= by
  have:= ContinuousMap.ext h
  subst f
  rfl
theorem map_surjective (f:C(X,Y))
    (h:Surjective (fun p:πpath x y => p.map f)) :
    Surjective (map f:ProPath x y→ _):= by
  intro q
  change q ∈ Set.range _
  induction q using induction with
  | closed => exact (isCompact_range (continuous_map f)).isClosed
  | of q => obtain ⟨p,rfl⟩:= h q; exact ⟨of p,map_of ..⟩
theorem map_leftInverse {f:C(X,Y)} {g:C(Y,X)} (h:LeftInverse g f) (p:ProPath x y) :
    (p.map f).map g = p.cast (h x) (h y) :=
  (map_comp p f g).symm.trans
    ((map_congr p (f:= g.comp f) (g:= .id X) h).trans (congrArg (fun q:ProPath x y =>
      q.cast (h x) (h y)) (map_id p)))
public def congr (e:X ≃ₜ Y) (x y:X):ProPath x y ≃ₜ ProPath (e x) (e y) where
  toFun:= map (e:C(X,Y))
  invFun q:= (q.map (e.symm:C(Y,X))).cast (e.symm_apply_apply x).symm (e.symm_apply_apply y).symm
  continuous_toFun:= continuous_map (e:C(X,Y))
  continuous_invFun:= Continuous.comp (f:= map (e.symm:C(Y,X))) (g:= fun p => p.cast (e.symm_apply_apply x).symm (e.symm_apply_apply y).symm) (continuous_cast _ _) (continuous_map (e.symm:C(Y,X)))
  left_inv p:= by
    dsimp only
    erw [map_leftInverse (f:= (e:C(X,Y))) (g:= (e.symm:C(Y,X))) e.left_inv,
      cast_cast,cast_rfl]
  right_inv q:= by
    erw [map_cast,
      map_leftInverse (f:= (e.symm:C(Y,X))) (g:= (e:C(X,Y))) e.right_inv,
      cast_cast,cast_rfl]
@[simp] theorem congr_apply (e:X ≃ₜ Y) (p:ProPath x y) :
    congr e x y p = p.map (e:C(X,Y)):= rfl
end ProPath
public structure PathAction {X:Type*} [TopologicalSpace X] (F:X→ Type*) where
  act {x y:X}:πpath x y→ F x ≃ F y
  act_trans {x y z:X} (p:πpath x y) (q:πpath y z) (a:F x) :
    act (p.trans q) a = act q (act p a)
theorem _root_.OAT.Curves.PathAction.ext_iff.{_su0,_su1} {X:Type _su0} {inst:TopologicalSpace.{_su0} X} {F:X→ Type _su1} {x y:OAT.Curves.PathAction.{_su0,_su1} F}:Eq.{max (_su0 + 1) (_su1 + 1)} x y ↔ Eq.{max (_su0 + 1) (_su1 + 1)} (@OAT.Curves.PathAction.act.{_su0,_su1} X inst F x) (@OAT.Curves.PathAction.act.{_su0,_su1} X inst F y):= by cases x; cases y; simp
theorem _root_.OAT.Curves.PathAction.ext.{_su0,_su1} {X:Type _su0} {inst:TopologicalSpace.{_su0} X} {F:X→ Type _su1} {x y:OAT.Curves.PathAction.{_su0,_su1} F}:Eq.{max (_su0 + 1) (_su1 + 1)} (@OAT.Curves.PathAction.act.{_su0,_su1} X inst F x) (@OAT.Curves.PathAction.act.{_su0,_su1} X inst F y)→ Eq.{max (_su0 + 1) (_su1 + 1)} x y:= by cases x; cases y; intros; simp_all
@[simp] theorem _simp_7d47_act_trans_1.{_su0,_su1}:∀ {X:Type _su0} [inst:TopologicalSpace.{_su0} X] {F:X→ Type _su1} (self:OAT.Curves.PathAction.{_su0,_su1} F) {x y z:X} (p:OAT.Curves.πpath.{_su0} x y) (q:OAT.Curves.πpath.{_su0} y z) (a:F x),Eq.{_su1 + 1} ((OAT.Curves.PathAction.act.{_su0,_su1} self (Path.Homotopic.Quotient.trans.{_su0} p q)) a) ((OAT.Curves.PathAction.act.{_su0,_su1} self q) ((OAT.Curves.PathAction.act.{_su0,_su1} self p) a)):= @_root_.OAT.Curves.PathAction.act_trans.{_su0,_su1}
namespace PathAction
universe v
section
variable {F:X→ Type v} (T:PathAction F)
@[simp] theorem act_refl (x:X):T.act (refl x) = .refl _ :=
  Equiv.ext fun a => (T.act (refl x)).injective
    (by rw [← act_trans,refl_trans]; rfl)
@[simp] theorem act_symm (p:πpath x y):T.act p.symm = (T.act p).symm :=
  Equiv.ext fun a => (T.act p).injective (by rw [← act_trans]; simp)
theorem act_cast (p:πpath w x) (h:y = w) (k:z = x) (a:F y) :
    T.act (p.cast h k) a = (k ▸ T.act p (h ▸ a)):= by subst_vars; simp
public def loops (x:X):FundamentalGroup X x →* Equiv.Perm (F x) where
  toFun:= T.act
  map_one':= T.act_refl x
  map_mul' p q:= Equiv.ext (T.act_trans q p)
@[simp] theorem loops_apply (p:FundamentalGroup X x):T.loops x p = T.act p:= rfl
open CategoryTheory
public def functor:FundamentalGroupoid X ⥤ Type v where
  obj x:= F x.as
  map p:= (T.act p).toIso.hom
  map_id x:= by
    change (T.act (refl x.as)).toIso.hom = _
    rw [act_refl]
    rfl
  map_comp p q:= by ext a; exact T.act_trans p q a
public def ofFunctor (F:FundamentalGroupoid X ⥤ Type v) :
    PathAction (fun x => F.obj ⟨x⟩) where
  act p:= (asIso (F.map p)).toEquiv
  act_trans {x y z} p q a :=
    ConcreteCategory.congr_hom
      (F.map_comp (X:= ⟨x⟩) (Y:= ⟨y⟩) (Z:= ⟨z⟩) p q) a
theorem functor_ofFunctor (F:FundamentalGroupoid X ⥤ Type v) :
    (ofFunctor F).functor = F:= by rfl
theorem ofFunctor_functor:ofFunctor T.functor = T:= by apply PathAction.ext; funext x y p; exact Equiv.ext fun _ => rfl
end
section
variable {A:Type*} (ρ:FundamentalGroup X x →* Equiv.Perm A)
open scoped Classical in
public def ofLoops:PathAction (fun _:X => A) where
  act {y z} p:= if h:Joined x y then
    ρ ((ProPath.route h).trans (p.trans (ProPath.route (h.trans (ProPath.joined_path p))).symm))
    else .refl _
  act_trans {y z w} p q a:= by
    by_cases h:Joined x y
    · rw [dif_pos h,dif_pos (h.trans (ProPath.joined_path p)),dif_pos h,
          ← Equiv.Perm.mul_apply,← map_mul,FundamentalGroup.mul_def]
      simp
    · have h':¬ Joined x z:= fun i => h (i.trans (ProPath.joined_path p).symm)
      simp [h,h']
@[simp] theorem ofLoops_loop (p:πpath x x) :
    (ofLoops ρ).act p = ρ p:= by
  simp [ofLoops,Joined.refl]
end
variable {F:X→ Type u} (T:PathAction F)
theorem exists_proAct [Finite (F x)] :
    ∃ g:ProPath x y→ F x ≃ F y,
      IsLocallyConstant g ∧ ∀ p,g (.of p) = T.act p:= by
  let:TopologicalSpace (F x ≃ F y):= ⊥
  have:DiscreteTopology (F x ≃ F y):= ⟨rfl⟩
  let:TopologicalSpace (Equiv.Perm (F x)):= ⊥
  have:DiscreteTopology (Equiv.Perm (F x)):= ⟨rfl⟩
  simp only [IsLocallyConstant.iff_continuous]
  exact ProPath.extendable_of_hom (T.loops x)
    (fun p q => q.trans (T.act p)) (fun _ => continuous_of_discreteTopology)
    (fun l p => (Equiv.ext (T.act_trans l p)).symm)
variable [Finite (F x)]
public def proAct:ProPath x y→ F x ≃ F y :=
  T.exists_proAct.choose
theorem isLocallyConstant_proAct:IsLocallyConstant (T.proAct (x:= x) (y:= y)) :=
  T.exists_proAct.choose_spec.1
theorem lc (a:F x):IsLocallyConstant (fun p:ProPath x y => T.proAct p a) :=
  T.isLocallyConstant_proAct.comp (fun e => e a)
@[simp] theorem proAct_of (p:πpath x y) :
    T.proAct (.of p) = T.act p:= T.exists_proAct.choose_spec.2 _
@[simp] theorem proAct_refl :
    T.proAct (.refl x) = .refl _:= by rw [← ProPath.of_refl,proAct_of,act_refl]
@[simp] theorem proAct_trans [Finite (F y)] (p:ProPath x y) (q:ProPath y z) (a:F x) :
    T.proAct (p.trans q) a = T.proAct q (T.proAct p a):= by
  induction p,q using ProPath.induction₂
  · let:TopologicalSpace (F z):= ⊥
    have:DiscreteTopology (F z):= ⟨rfl⟩
    exact isClosed_eq ((T.lc a).continuous.comp ProPath.continuous_trans)
      ((((T.lc a).comp_continuous continuous_fst).prodMk
        (T.isLocallyConstant_proAct.comp_continuous continuous_snd)).comp
          (fun b => b.2 b.1)).continuous
  · simp only [← ProPath.of_trans,proAct_of,act_trans]
@[simp] theorem proAct_symm [Finite (F y)] (p:ProPath x y) :
    T.proAct p.symm = (T.proAct p).symm :=
  Equiv.ext fun a => (T.proAct p).injective (by rw [← proAct_trans]; simp)
end PathAction
namespace ProPath
theorem eq_refl_of_forall_proAct (p:ProPath x x)
    (h:∀ (A:Type u) [Finite A] (T:PathAction (fun _:X => A)) (a:A),
      T.proAct p a = a):p = refl x:= by
  by_contra hne
  obtain ⟨N,hN⟩:= ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (X:= ProPath x x)) (show 1 ∈ ({p}:Set _)ᶜ from Ne.symm hne)
  let A:= ProPath x x ⧸ N.toSubgroup
  let q:ProPath x x →* A:= QuotientGroup.mk' _
  have:Finite A:= by unfold A; infer_instance
  have:DiscreteTopology A:= by unfold A; infer_instance
  let T:= PathAction.ofLoops ((MulAction.toPermHom A A).comp (q.comp (ofLoop x)))
  have hq (r:ProPath x x):T.proAct r 1 = q r:= by
    induction r using induction with
    | closed => exact isClosed_eq (T.lc 1).continuous QuotientGroup.continuous_mk
    | of l =>
      rw [PathAction.proAct_of,PathAction.ofLoops_loop]
      exact mul_one (q (of l))
  exact hN ((QuotientGroup.eq_one_iff _).mp ((hq p).symm.trans (h A T 1))) rfl
theorem ext {p q:ProPath x y}
    (h:∀ (A:Type u) [Finite A] (T:PathAction (fun _:X => A)) (a:A),
      T.proAct p a = T.proAct q a):p = q:= by
  apply (trans_right_cancel_iff _ _ q.symm).mp
  rw [trans_symm]
  exact eq_refl_of_forall_proAct _ fun A _ T a => by
    rw [PathAction.proAct_trans,h A,← PathAction.proAct_trans,trans_symm,
      PathAction.proAct_refl]
    rfl
theorem exists_of_eq {A:Type*} {g:ProPath x y→ A}
    (hg:IsLocallyConstant g) (p:ProPath x y) :
    ∃ q,g (of q) = g p :=
  denseRange_of.exists_mem_open (hg {g p}) ⟨p,show g p = g p from rfl⟩
universe v
theorem continuous_of_lc {D:Type*} [TopologicalSpace D]
    [CompactSpace X] {f:D→ X}
    (h:∀ x y:X,(∀ (A:Type v) (g:X→ A),
      IsLocallyConstant g→ IsLocallyConstant (g ∘ f)→ g x = g y)→ x = y) :
    Continuous f:= by
  let ι:= Σ A:Type v,{g:X→ A // IsLocallyConstant g ∧ IsLocallyConstant (g ∘ f)}
  let (i:ι):TopologicalSpace i.1:= ⊥
  have (i:ι):DiscreteTopology i.1:= ⟨rfl⟩
  let G (x:X) (i:ι):i.1:= i.2.val x
  have hc:Continuous G:= continuous_pi fun i => i.2.property.1.continuous
  have hi:Injective G :=
    fun x y e => h x y fun A g h₁ h₂ => congrFun e ⟨A,g,h₁,h₂⟩
  exact (hc.isClosedEmbedding hi).isEmbedding.continuous_iff.mpr
    (continuous_pi fun i => i.2.property.2.continuous)
theorem continuous_iff {D:Type*} [TopologicalSpace D] {f:D→ ProPath x y} :
    Continuous f ↔
      ∀ (A:Type u) [Finite A] (T:PathAction (fun _:X => A)) (a:A),
        IsLocallyConstant (fun d => T.proAct (f d) a) :=
  ⟨fun hf _ _ T a => (T.lc a).comp_continuous hf,
   fun h => continuous_of_lc fun _ _ he => ext fun A _ T a =>
     he A _ (T.lc a) (h A T a)⟩
end ProPath
end OAT.Curves
end
end
end

-- MumfordTate.M.RHRadial
section
section
noncomputable section
open Filter Asymptotics Set
open scoped Topology
namespace OAT.MumfordTate.M.RH
open Curves
variable {E:Type*} [NormedAddCommGroup E]
public def Moderate (f:ℂ→ E) (a:ℂ):Prop :=
  ∃ n:ℕ,f =O[𝓝[≠] a] (fun z => (z - a)⁻¹ ^ n)
variable {a:ℂ}
namespace Moderate
variable {f g:ℂ→ E}
theorem congr (hf:Moderate f a) (e:f =ᶠ[𝓝[≠] a] g):Moderate g a :=
  hf.imp fun _ h => h.congr' e .rfl
theorem of_isBigO {F:Type*} [NormedAddCommGroup F] {k:ℂ→ F}
    (hf:Moderate f a) (h:k =O[𝓝[≠] a] f):Moderate k a :=
  hf.imp fun _ => h.trans
theorem of_continuousAt (h:ContinuousAt f a):Moderate f a :=
  ⟨0,by simpa using (h.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ⟩
protected theorem const (y:E):Moderate (fun _ => y) a:= of_continuousAt continuousAt_const
theorem eventually (hf:Moderate f a) :
    ∀ᶠ n:ℕ in atTop,f =O[𝓝[≠] a] (fun z => (z - a)⁻¹ ^ n):= by
  obtain ⟨m,hm⟩:= hf
  filter_upwards [eventually_ge_atTop m] with n hn
  refine hm.trans (.of_bound 1 ?_)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a zero_lt_one)] with z hz hz'
  have hp:0 < ‖z - a‖:= norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hl:= (mem_ball_iff_norm.mp hz').le
  rw [one_mul,norm_pow,norm_pow,norm_inv]
  exact pow_le_pow_right₀ ((one_le_inv₀ hp).mpr hl) hn
theorem add (hf:Moderate f a) (hg:Moderate g a) :
    Moderate (fun z => f z + g z) a:= by
  obtain ⟨n,hn,hn'⟩:= (hf.eventually.and hg.eventually).exists
  exact ⟨n,hn.add hn'⟩
theorem neg (hf:Moderate f a):Moderate (fun z => -f z) a :=
  hf.imp fun _ h => h.neg_left
theorem mul {F:Type*} [NormedRing F] {u v:ℂ→ F}
    (hu:Moderate u a) (hv:Moderate v a):Moderate (fun z => u z * v z) a:= by
  obtain ⟨m,hm⟩:= hu
  obtain ⟨n,hn⟩:= hv
  exact ⟨m + n,by simpa only [pow_add] using hm.mul hn⟩
theorem sum {ι:Type*} {s:Finset ι} {u:ι→ ℂ→ E}
    (h:∀ i ∈ s,Moderate (u i) a):Moderate (fun z => ∑ i ∈ s,u i z) a:= by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
end Moderate
lemma power_bound [NormedSpace ℝ E] {f:ℝ→ E} {K R C:ℝ} {n:ℕ}
    (h:∀ t,R ≤ t→ ∃ d,HasDerivAt f d t ∧ t * ‖d‖ ≤ K * ‖f t‖)
    (hR:0 < R) (hC:0 < C) (h0:‖f R‖ ≤ C * R ^ n) (hn:K < n) :
    ∀ u,R ≤ u→ ‖f u‖ ≤ C * u ^ n:= by
  intro u hu
  have d (t:ℝ) (ht:R ≤ t):HasDerivAt f (deriv f t) t:= by
    obtain ⟨y,hy,-⟩:= h t ht
    rw [hy.deriv]
    exact hy
  refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary
    (fun t ht => (d t ht.1).continuousAt.continuousWithinAt)
    (f':= deriv f)
    (fun t ht => (d t ht.1).hasDerivWithinAt)
    (B:= fun t => C * t ^ n) (B':= fun t => C * (n * t ^ (n - 1))) h0
    (fun t => (hasDerivAt_pow n t).const_mul C) ?_
    (right_mem_Icc.mpr hu)
  intro t ht he
  have hp:= hR.trans_le ht.1
  obtain ⟨y,hy,hy'⟩:= h t ht.1
  rw [hy.deriv,← mul_lt_mul_iff_right₀ hp]
  apply hy'.trans_lt
  rw [he]
  apply (mul_lt_mul_of_pos_right hn (mul_pos hC (pow_pos hp n))).trans_eq
  cases n with
  | zero => simp
  | succ n => rw [pow_succ,Nat.add_sub_cancel]; ring
variable {S:Finset ℂ} {x:U S}
open Path.Homotopic.Quotient Metric in
lemma continue_on_convex [NormedSpace ℝ E] {s:Set E} {y:E→ U S} {u:E}
    (hs:Convex ℝ s) (ho:IsOpen s) (hy:ContinuousOn y s)
    (hu:u ∈ s) (p:πpath x (y u)) :
    ∃ q:∀ t,πpath x (y t),q u = p ∧
      ∀ t ∈ s,∀ᶠ t' in 𝓝 t,q t' = (q t).trans (direct (y t) (y t')):= by
  classical
  let Y:C(s,U S):= ⟨fun t => y t,hy.domRestrict⟩
  let path (t t':s):= segPath t t' (hs.segment_subset t.prop t'.prop)
  let q (t:E):πpath x (y t):= if ht:t ∈ s then
    p.trans ((path ⟨u,hu⟩ ⟨t,ht⟩).map Y) else direct x _
  refine ⟨q,?_,fun t ht => ?_⟩
  · simp [q,hu,path]
    exact trans_refl p
  obtain ⟨r,hr,hr'⟩:= isOpen_iff.mp (isOpen_U S) _ (y t).prop
  have h:= (continuous_subtype_val.continuousAt.comp
    (hy.continuousAt (ho.mem_nhds ht))).preimage_mem_nhds (ball_mem_nhds _ hr)
  obtain ⟨δ,hδ,hδ'⟩:= Metric.mem_nhds_iff.mp h
  filter_upwards [ho.mem_nhds ht,ball_mem_nhds t hδ] with t' ht' ht'δ
  have e:(path ⟨t,ht⟩ ⟨t',ht'⟩).map Y = direct (y t) (y t'):= by
    dsimp only [path]
    rw [segPath,← mk_map]
    refine eq_direct (convex_ball ..) hr' fun b => ?_
    exact hδ' ((convex_ball ..).segment_subset (mem_ball_self hδ) ht'δ
      (segPathRep_mem (x:= (⟨t,ht⟩:s)) (y:= ⟨t',ht'⟩) _ b))
  dsimp only [q]
  rw [dif_pos ht,dif_pos ht',← e,trans_assoc,← πpath.map_trans]
  congr 2
  exact πpath.allEq_of_convex hs _ _
variable {y:ℂ→ U S} {f:∀ z,πpath x (y z)→ E}
lemma compact_branch_bound {s:Set ℂ} (hs:IsCompact s)
    (h:∀ z ∈ s,∃ p:πpath x (y z),
      ContinuousAt (fun w => f w (p.trans (direct (y z) (y w)))) z) :
    ∃ M:ℝ,0 < M ∧ ∀ z ∈ s,∃ p,‖f z p‖ ≤ M:= by
  refine hs.induction_on (p:= fun t => ∃ M:ℝ,0 < M ∧ ∀ z ∈ t,∃ p,‖f z p‖ ≤ M)
    ⟨1,zero_lt_one,by simp⟩ ?_ ?_ ?_
  · rintro u v huv ⟨M,hM,hb⟩
    exact ⟨M,hM,fun z hz => hb z (huv hz)⟩
  · rintro u v ⟨M,hM,hu⟩ ⟨N,_,hv⟩
    refine ⟨max M N,lt_max_of_lt_left hM,?_⟩
    rintro z (hz|hz)
    · exact (hu z hz).imp fun _ => le_max_of_le_left
    exact (hv z hz).imp fun _ => le_max_of_le_right
  · intro z hz
    obtain ⟨p,hp⟩:= h z hz
    obtain ⟨M,hM⟩:= exists_gt ‖f z (p.trans (direct (y z) (y z)))‖
    exact ⟨_,hp.norm.continuousWithinAt.preimage_mem_nhdsWithin (gt_mem_nhds hM),
      M,(norm_nonneg _).trans_lt hM,fun _ hw => ⟨_,le_of_lt hw⟩⟩
open Metric
variable [NormedSpace ℂ E]
theorem moderate_branch {K:ℝ}
    (h:∀ᶠ z in 𝓝[≠] a,ContinuousAt y z ∧ ∀ p:πpath x (y z),∃ d,
      HasDerivAt (fun w => f w (p.trans (direct (y z) (y w)))) d z ∧
      ‖z - a‖ * ‖d‖ ≤ K * ‖f z p‖) :
    ∃ p:∀ z,πpath x (y z),Moderate (fun z => f z (p z)) a:= by
  classical
  let:NormedSpace ℝ E:= NormedSpace.restrictScalars ℝ ℂ E
  obtain ⟨n,hn⟩:= exists_nat_gt K
  obtain ⟨r,hr,hr'⟩:= Metric.mem_nhdsWithin_iff.mp h
  have hrp:= inv_pos.mpr hr
  obtain ⟨R,hR⟩:= exists_gt r⁻¹
  have hRp:= hrp.trans hR
  have hδ:= inv_pos.mpr hRp
  obtain ⟨M,hM,hM'⟩:= compact_branch_bound (f:= f) (isCompact_sphere a R⁻¹) (by
    intro z hz
    have hz':z ∈ ball a r ∩ {a}ᶜ:= by
      rw [mem_sphere] at hz
      refine ⟨?_,dist_pos.mp (hδ.trans_eq hz.symm)⟩
      rwa [mem_ball,hz,inv_lt_comm₀ hRp hr]
    obtain ⟨d,hd,-⟩:= (hr' hz').2 (direct x _)
    exact ⟨_,hd.continuousAt⟩)
  let C:= M / R ^ n
  have hC:0 < C:= div_pos hM (pow_pos hRp n)
  have hC':C * R ^ n = M:= div_mul_cancel₀ M (pow_pos hRp n).ne'
  suffices bound:∀ z ∈ ball a R⁻¹ ∩ {a}ᶜ,∃ p,‖f z p‖ ≤ C * ‖z - a‖⁻¹ ^ n by
    let:∀ z,Nonempty (πpath x (y z)):= fun _ => ⟨direct _ _⟩
    choose! p hp using bound
    refine ⟨p,n,.of_bound C (Metric.mem_nhdsWithin_iff.mpr ⟨_,hδ,fun z hz => ?_⟩)⟩
    simpa only [Set.mem_ofPred_eq,norm_pow,norm_inv] using hp z hz
  intro z hz
  let u:= ‖z - a‖⁻¹
  have hz':0 < ‖z - a‖:= norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)
  have hu:R ≤ u:= ((lt_inv_comm₀ hRp hz').mpr (mem_ball_iff_norm.mp hz.1)).le
  let v:= u • (z - a)
  have hv:‖v‖ = 1:= by
    dsimp only [v]
    rw [norm_smul,Real.norm_of_nonneg (hRp.le.trans hu)]
    exact inv_mul_cancel₀ hz'.ne'
  let w (t:ℝ):= a + t⁻¹ • v
  have hwu:w u = z:= by
    dsimp only [w,v]
    rw [inv_smul_smul₀ (hRp.trans_le hu).ne',add_sub_cancel]
  have rad {t:ℝ} (ht:0 < t):‖w t - a‖ = t⁻¹:= by
    dsimp only [w]
    rw [add_sub_cancel_left,norm_smul,hv,mul_one]
    exact Real.norm_of_nonneg (inv_pos.mpr ht).le
  have der {t:ℝ} (ht:0 < t) :
      HasDerivAt w ((-(t ^ 2)⁻¹) • v) t :=
    ((hasDerivAt_inv ht.ne').smul_const v).const_add a
  have disk {t:ℝ} (ht:r⁻¹ < t):w t ∈ ball a r ∩ {a}ᶜ:= by
    have ht':= hrp.trans ht
    constructor
    · rwa [mem_ball_iff_norm,rad ht',inv_lt_comm₀ ht' hr]
    exact dist_pos.mp (by rw [dist_eq_norm,rad ht']; exact inv_pos.mpr ht')
  have sphereR:w R ∈ sphere a R⁻¹:= mem_sphere_iff_norm.mpr (rad hRp)
  obtain ⟨p,hp⟩:= hM' _ sphereR
  have cont:ContinuousOn (fun t => y (w t)) (Ioi r⁻¹) :=
    fun _ ht => ((hr' (disk ht)).1.comp (der (hrp.trans ht)).continuousAt).continuousWithinAt
  obtain ⟨q,hqR,hq⟩:= continue_on_convex (convex_Ioi _) isOpen_Ioi cont hR p
  suffices ∃ p,‖f (w u) p‖ ≤ C * u ^ n by rwa [hwu] at this
  refine ⟨q u,power_bound (f:= fun t => f (w t) (q t)) ?_ hRp hC
    (by rwa [hqR,hC']) hn _ hu⟩
  intro t ht
  have ht1:= hR.trans_le ht
  have ht0:= hrp.trans ht1
  obtain ⟨d,hd,hd'⟩:= (hr' (disk ht1)).2 (q t)
  refine ⟨_,(hd.scomp _ (der ht0)).congr_of_eventuallyEq ?_,?_⟩
  · exact (hq _ ht1).mono fun t' ht' => congrArg (f (w t')) ht'
  rw [norm_smul,norm_smul,hv,mul_one,norm_neg,norm_inv,Real.norm_of_nonneg (sq_nonneg t),
    ← mul_assoc,sq,mul_inv,← mul_assoc,mul_inv_cancel₀ ht0.ne',one_mul]
  rwa [rad ht0] at hd'
end OAT.MumfordTate.M.RH
end
end
end

-- Curves.Paths.PathBasis
section
section
noncomputable section
namespace OAT.Curves
open Path.Homotopic.Quotient Series
public structure PathBasis (C:Type*) [TopologicalSpace C] (α:Type*) where
  equiv {x y:C}:πpath x y ≃ FreeGroup α
  equiv_trans {x y z:C} (p:πpath x y) (q:πpath y z) :
    equiv (p.trans q) = equiv q * equiv p
theorem _root_.OAT.Curves.PathBasis.ext_iff.{_su0,_su1} {C:Type _su0} {inst:TopologicalSpace.{_su0} C} {α:Type _su1} {x y:OAT.Curves.PathBasis.{_su0,_su1} C α}:Eq.{max (_su0 + 1) (_su1 + 1)} x y ↔ Eq.{max (_su0 + 1) (_su1 + 1)} (@OAT.Curves.PathBasis.equiv.{_su0,_su1} C inst α x) (@OAT.Curves.PathBasis.equiv.{_su0,_su1} C inst α y):= by cases x; cases y; simp
theorem _root_.OAT.Curves.PathBasis.ext.{_su0,_su1} {C:Type _su0} {inst:TopologicalSpace.{_su0} C} {α:Type _su1} {x y:OAT.Curves.PathBasis.{_su0,_su1} C α}:Eq.{max (_su0 + 1) (_su1 + 1)} (@OAT.Curves.PathBasis.equiv.{_su0,_su1} C inst α x) (@OAT.Curves.PathBasis.equiv.{_su0,_su1} C inst α y)→ Eq.{max (_su0 + 1) (_su1 + 1)} x y:= by cases x; cases y; intros; simp_all
@[simp] theorem _simp_a73b_equiv_trans_1.{_su0,_su1}:∀ {C:Type _su0} [inst:TopologicalSpace.{_su0} C] {α:Type _su1} (self:OAT.Curves.PathBasis.{_su0,_su1} C α) {x y z:C} (p:OAT.Curves.πpath.{_su0} x y) (q:OAT.Curves.πpath.{_su0} y z),Eq.{_su1 + 1} ((OAT.Curves.PathBasis.equiv.{_su0,_su1} self) (Path.Homotopic.Quotient.trans.{_su0} p q)) (HMul.hMul.{_su1,_su1,_su1} ((OAT.Curves.PathBasis.equiv.{_su0,_su1} self) q) ((OAT.Curves.PathBasis.equiv.{_su0,_su1} self) p)):= @_root_.OAT.Curves.PathBasis.equiv_trans.{_su0,_su1}
variable {C D α β R S:Type*} [TopologicalSpace C] [TopologicalSpace D]
variable {a x y z:C} {n:ℕ}
namespace PathBasis
variable (b:PathBasis C α)
@[simp] theorem equiv_cast (p:πpath x y) {u v:C} (hx:u = x) (hy:v = y) :
    b.equiv (p.cast hx hy) = b.equiv p:= by subst u v; simp
public def loops (x:C):FundamentalGroup C x ≃* FreeGroup α where
  __:= b.equiv
  map_mul' p q:= b.equiv_trans q p
theorem loops_apply (p:FundamentalGroup C x) :
    b.loops x p = b.equiv p:= rfl
@[simp] theorem equiv_refl (x:C):b.equiv (refl x) = 1:= map_one (b.loops x)
@[simp] theorem equiv_symm (p:πpath x y) :
    b.equiv p.symm = (b.equiv p)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← equiv_trans,trans_symm,equiv_refl])
public def refPath (x y:C):πpath x y:= b.equiv.symm 1
@[simp] theorem equiv_refPath (x y:C):b.equiv (b.refPath x y) = 1 :=
  b.equiv.apply_symm_apply _
@[simp] theorem refPath_self (x:C):b.refPath x x = refl x :=
  b.equiv.injective (by simp)
@[simp] theorem refPath_symm (x y:C):(b.refPath x y).symm = b.refPath y x :=
  b.equiv.injective (by simp)
@[simp] theorem refPath_trans (x y z:C) :
    (b.refPath x y).trans (b.refPath y z) = b.refPath x z :=
  b.equiv.injective (by simp)
include b in
theorem joined (x y:C):Joined x y:= by
  obtain ⟨p,_⟩:= mk_surjective (b.refPath x y)
  exact ⟨p⟩
public def gen (x:C) (i:α):πpath x x:= b.equiv.symm (FreeGroup.of i)
@[simp] theorem equiv_gen (x:C) (i:α) :
    b.equiv (b.gen x i) = FreeGroup.of i:= b.equiv.apply_symm_apply _
theorem gen_change_point (x y:C) (i:α) :
    b.gen y i =
      (b.refPath y x).trans ((b.gen x i).trans (b.refPath x y)) :=
  b.equiv.injective (by simp)
theorem hom_ext {M:Type*} [Monoid M] {f g:FundamentalGroup C x →* M}
    (h:∀ i,f (b.gen x i) = g (b.gen x i)):f = g:= by
  let e:= (b.loops x).symm
  have he:f.comp e.toMonoidHom = g.comp e.toMonoidHom:= FreeGroup.ext_hom _ _ h
  exact MonoidHom.ext fun p => by
    obtain ⟨q,rfl⟩:= e.surjective p
    exact DFunLike.congr_fun he q
public def reindex (e:α ≃ β):PathBasis C β where
  equiv:= b.equiv.trans (FreeGroup.freeGroupCongr e).toEquiv
  equiv_trans p q:= by
    change FreeGroup.freeGroupCongr e (b.equiv _) = _
    rw [equiv_trans,map_mul]
    rfl
theorem reindex_equiv (e:α ≃ β) (p:πpath x y) :
    (b.reindex e).equiv p = FreeGroup.freeGroupCongr e (b.equiv p):= rfl
@[simp] theorem reindex_refPath (e:α ≃ β) (x y:C) :
    (b.reindex e).refPath x y = b.refPath x y :=
  (b.reindex e).equiv.injective (by rw [equiv_refPath,reindex_equiv]; simp)
@[simp] theorem reindex_gen (e:α ≃ β) (x:C) (i:β) :
    (b.reindex e).gen x i = b.gen x (e.symm i) :=
  (b.reindex e).equiv.injective (by rw [equiv_gen,reindex_equiv]; simp)
public def toLoop (path:∀ x:C,πpath a x) (x y:C) :
    πpath x y ≃ FundamentalGroup C a :=
  show πpath x y ≃ πpath a a from
  { toFun:= fun p => (path x).trans (p.trans (path y).symm)
    invFun:= fun q => (path x).symm.trans (q.trans (path y))
    left_inv:= by intro; simp
    right_inv:= by intro; simp }
section
variable (path:∀ x:C,πpath a x) (e:FundamentalGroup C a ≃* FreeGroup α)
public def ofFundamentalGroup:PathBasis C α where
  equiv:= (toLoop path _ _).trans e.toEquiv
  equiv_trans {x y z} p q:= by
    change e ((path x).trans ((p.trans q).trans (path z).symm)) =
      e ((path y).trans (q.trans (path z).symm)) *
        e ((path x).trans (p.trans (path y).symm))
    rw [← map_mul,FundamentalGroup.mul_def]
    simp
theorem ofFundamentalGroup_equiv (p:πpath x y) :
    (ofFundamentalGroup path e).equiv p =
      e ((path x).trans (p.trans (path y).symm)):= rfl
theorem ofFundamentalGroup_refPath (x y:C) :
    (ofFundamentalGroup path e).refPath x y = (path x).symm.trans (path y):= by
  apply (ofFundamentalGroup path e).equiv.injective
  rw [equiv_refPath,ofFundamentalGroup_equiv]
  simp
  exact (map_one e).symm
theorem ofFundamentalGroup_loops (h:path a = refl a) :
    (ofFundamentalGroup path e).loops a = e:= by
  ext p
  rw [loops_apply,ofFundamentalGroup_equiv,h]
  simp
theorem ofFundamentalGroup_gen (h:path a = refl a) (i:α) :
    (ofFundamentalGroup path e).gen a i = e.symm (FreeGroup.of i) :=
  congrArg (fun f => MulEquiv.symm f (FreeGroup.of i)) (ofFundamentalGroup_loops path e h)
end
theorem exists_ofFundamentalGroup [PathConnectedSpace C]
    (e:FundamentalGroup C a ≃* FreeGroup α) :
    ∃ b:PathBasis C α,b.loops a = e:= by
  classical
  let p:∀ x:C,πpath a x:= fun x => .mk (PathConnectedSpace.somePath a x)
  exact ⟨ofFundamentalGroup (Function.update p a (refl a)) e,
    ofFundamentalGroup_loops _ _ (Function.update_self ..)⟩
end PathBasis
public structure PathSeries (C:Type*) [TopologicalSpace C] (R:Type*) [CommRing R]
    (β:Type*) (n:ℕ) where
  app {x y:C}:πpath x y→ TWords R β n
  aug_app {x y:C} (p:πpath x y):aug (app p) = 1
  app_trans {x y z:C} (p:πpath x y) (q:πpath y z) :
    app (p.trans q) = app q * app p
theorem _root_.OAT.Curves.PathSeries.ext_iff.{_su0,_su1,_su2} {C:Type _su0} {inst:TopologicalSpace.{_su0} C} {R:Type _su1} {inst_1:CommRing.{_su1} R} {β:Type _su2} {n:ℕ} {x y:OAT.Curves.PathSeries.{_su0,_su1,_su2} C R β n}:Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} x y ↔ Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (@OAT.Curves.PathSeries.app.{_su0,_su1,_su2} C inst R inst_1 β n x) (@OAT.Curves.PathSeries.app.{_su0,_su1,_su2} C inst R inst_1 β n y):= by cases x; cases y; simp
theorem _root_.OAT.Curves.PathSeries.ext.{_su0,_su1,_su2} {C:Type _su0} {inst:TopologicalSpace.{_su0} C} {R:Type _su1} {inst_1:CommRing.{_su1} R} {β:Type _su2} {n:ℕ} {x y:OAT.Curves.PathSeries.{_su0,_su1,_su2} C R β n}:Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (@OAT.Curves.PathSeries.app.{_su0,_su1,_su2} C inst R inst_1 β n x) (@OAT.Curves.PathSeries.app.{_su0,_su1,_su2} C inst R inst_1 β n y)→ Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} x y:= by cases x; cases y; intros; simp_all
@[simp] theorem _simp_a73b_app_trans_2.{_su0,_su1,_su2}:∀ {C:Type _su0} [inst:TopologicalSpace.{_su0} C] {R:Type _su1} [inst_1:CommRing.{_su1} R] {β:Type _su2} {n:ℕ} (self:OAT.Curves.PathSeries.{_su0,_su1,_su2} C R β n) {x y z:C} (p:OAT.Curves.πpath.{_su0} x y) (q:OAT.Curves.πpath.{_su0} y z),Eq.{max (_su1 + 1) (_su2 + 1)} (OAT.Curves.PathSeries.app.{_su0,_su1,_su2} self (Path.Homotopic.Quotient.trans.{_su0} p q)) (HMul.hMul.{max _su1 _su2,max _su1 _su2,max _su1 _su2} (OAT.Curves.PathSeries.app.{_su0,_su1,_su2} self q) (OAT.Curves.PathSeries.app.{_su0,_su1,_su2} self p)):= @_root_.OAT.Curves.PathSeries.app_trans.{_su0,_su1,_su2}
@[simp] theorem _simp_a73b_aug_app_3.{_su0,_su1,_su2}:∀ {C:Type _su0} [inst:TopologicalSpace.{_su0} C] {R:Type _su1} [inst_1:CommRing.{_su1} R] {β:Type _su2} {n:ℕ} (self:OAT.Curves.PathSeries.{_su0,_su1,_su2} C R β n) {x y:C} (p:OAT.Curves.πpath.{_su0} x y),Eq.{_su1 + 1} (OAT.Curves.Series.aug.{_su2,_su1} (OAT.Curves.PathSeries.app.{_su0,_su1,_su2} self p)) 1:= @_root_.OAT.Curves.PathSeries.aug_app.{_su0,_su1,_su2}
namespace PathSeries
variable [CommRing R] (s:PathSeries C R β n)
@[simp] theorem app_cast (p:πpath x y) {u v:C} (hx:u = x) (hy:v = y) :
    s.app (p.cast hx hy) = s.app p:= by subst u v; simp
theorem isUnit_app (p:πpath x y):IsUnit (s.app p):= isUnit_of_aug_one (s.aug_app p)
@[simp] theorem app_refl (x:C):s.app (refl x) = 1 :=
  (s.isUnit_app (refl x)).mul_left_cancel (by rw [← app_trans,refl_trans,mul_one])
@[simp] theorem app_symm (p:πpath x y) :
    s.app p.symm = Ring.inverse (s.app p) :=
  (s.isUnit_app p).mul_left_cancel (by
    rw [Ring.mul_inverse_cancel _ (s.isUnit_app p),← app_trans]
    simp)
public def loopHom (x:C):FundamentalGroup C x →* TWords R β n where
  toFun:= s.app
  map_one':= s.app_refl x
  map_mul' p q:= s.app_trans q p
theorem loopHom_apply (p:FundamentalGroup C x) :
    s.loopHom x p = s.app p:= rfl
public def pull (f:C(D,C)):PathSeries D R β n where
  app p:= s.app (p.map f)
  aug_app:= by simp
  app_trans:= by simp
@[simp] theorem pull_app (f:C(D,C)) {x y:D} (p:πpath x y) :
    (s.pull f).app p = s.app (p.map f):= rfl
end PathSeries
namespace Series
variable [CommRing R] {d:Bound}
public def magnusPrincipal (R:Type*) [CommRing R] (d:Bound) :
    FreeGroup α →* principal R α d :=
  FreeGroup.lift (fun i => ⟨1 + X i,by simp⟩)
public def magnus (R:Type*) [CommRing R] (d:Bound) :
    FreeGroup α →* Series R α d :=
  (principal R α d).subtype.comp (magnusPrincipal R d)
@[simp] theorem aug_magnus (g:FreeGroup α) :
    aug (magnus R d g) = 1:= aug_principal (magnusPrincipal R d g)
@[simp] theorem magnus_of (i:α) :
    magnus R d (FreeGroup.of i) = 1 + X i:= by
  simp [magnus,magnusPrincipal]
@[simp] theorem trunc_magnus {c:Bound} (h:c ≤ d) (g:FreeGroup α) :
    trunc h (magnus R d g) = magnus R c g :=
  DFunLike.congr_fun (f:= (trunc h).toMonoidHom.comp (magnus R d))
    (FreeGroup.ext_hom _ _ (by simp)) g
@[simp] theorem map_magnus [CommRing S] (φ:R →+* S) (g:FreeGroup α) :
    map φ (magnus R d g) = magnus S d g :=
  DFunLike.congr_fun (f:= (map φ).toMonoidHom.comp (magnus R d))
    (FreeGroup.ext_hom _ _ (by simp)) g
end Series
namespace PathBasis
variable (b:PathBasis C α)
public def betti (R:Type*) [CommRing R] (n:ℕ) (p:πpath x y):TWords R α n :=
  magnus R _ (b.equiv p)
variable [CommRing R]
@[simp] theorem betti_cast (p:πpath x y) {u v:C} (hx:u = x) (hy:v = y) :
    b.betti R n (p.cast hx hy) = b.betti R n p:= by subst u v; simp
@[simp] theorem aug_betti (p:πpath x y):aug (b.betti R n p) = 1:= aug_magnus _
@[simp] theorem betti_nil (p:πpath x y):b.betti R n p [] = 1 :=
  (b.aug_betti (R:= R) (n:= n) p)
@[simp] theorem betti_refl (x:C):b.betti R n (refl x) = 1:= by simp [betti]
@[simp] theorem betti_refPath (x y:C):b.betti R n (b.refPath x y) = 1:= by simp [betti]
@[simp] theorem betti_gen (x:C) (i:α):b.betti R n (b.gen x i) = 1 + X i:= by simp [betti]
@[simp] theorem betti_trans (p:πpath x y) (q:πpath y z) :
    b.betti R n (p.trans q) = b.betti R n q * b.betti R n p:= by simp [betti]
@[simp] theorem map_betti [CommRing S] (φ:R →+* S) (p:πpath x y) :
    Series.map φ (b.betti R n p) = b.betti S n p:= map_magnus φ _
@[simp] theorem trunc_betti {m:ℕ} (h:Bound.fin m ≤ .fin n) (p:πpath x y) :
    trunc h (b.betti R n p) = b.betti R m p:= trunc_magnus h _
public def bettiSeries (R:Type*) [CommRing R] (n:ℕ):PathSeries C R α n where
  app:= b.betti R n
  aug_app:= b.aug_betti
  app_trans:= b.betti_trans
@[simp] theorem bettiSeries_app (p:πpath x y) :
    (b.bettiSeries R n).app p = b.betti R n p:= rfl
theorem isUnit_betti (p:πpath x y):IsUnit (b.betti R n p) :=
  isUnit_of_aug_one (b.aug_betti p)
@[simp] theorem betti_symm (p:πpath x y) :
    b.betti R n p.symm = Ring.inverse (b.betti R n p) :=
  (b.bettiSeries R n).app_symm p
variable [Finite α]
theorem betti_induction (x y:C) ⦃R:Type*⦄ [CommRing R] {n:ℕ}
    {P:TWords R α n→ Prop}
    (add:∀ f g,P f→ P g→ P (f + g))
    (smul:∀ (r:R) f,P f→ P (r • f))
    (path:∀ p:πpath x y,P (b.betti R n p))
    (f:TWords R α n):P f:= by
  refine Series.induction ?_ add smul ?_ f
  · simpa using smul 0 _ (path (b.refPath x y))
  · intro l hl
    clear hl
    suffices h:∀ p:πpath x y,P (b.betti R n p * W l) by
      simpa using h (b.refPath x y)
    induction l with
    | nil => simpa
    | cons i l ih =>
      intro p
      have h:= add _ _ (ih ((b.gen x i).trans p)) (smul (-1) _ (ih p))
      rw [betti_trans,betti_gen,mul_add,mul_one,add_mul,neg_one_smul,
          add_comm _ (_ * _ * _),add_assoc,add_neg_cancel,add_zero,mul_assoc,
          ← W_cons] at h
      exact h
theorem span_betti (x y:C) :
    Submodule.span R (Set.range (b.betti R n:πpath x y→ _)) = ⊤:= by
  refine top_unique fun f hf => ?_
  clear hf
  induction f using b.betti_induction x y with
  | add _ _ i j => exact Submodule.add_mem _ i j
  | smul r _ i => exact Submodule.smul_mem _ r i
  | path p => exact Submodule.subset_span ⟨p,rfl⟩
theorem betti_ext (x y:C) {M:Type*} [AddCommMonoid M] [Module R M]
    {f g:TWords R α n →ₗ[R] M}
    (h:∀ p:πpath x y,f (b.betti R n p) = g (b.betti R n p)):f = g:= by
  refine LinearMap.ext fun u => ?_
  induction u using b.betti_induction x y with
  | add _ _ i j => rw [map_add,map_add,i,j]
  | smul _ _ i => rw [map_smul,map_smul,i]
  | path p => exact h p
section
variable (s:PathSeries C R β n)
public def liftLoop (x:C):TWords R α n →ₐ[R] TWords R β n :=
  Series.subst (fun i => s.app (b.gen x i) - 1) (by simp)
@[simp] theorem liftLoop_X (x:C) (i:α) :
    b.liftLoop s x (X i) = s.app (b.gen x i) - 1:= subst_X ..
@[simp] theorem liftLoop_betti (p:πpath x x) :
    b.liftLoop s x (b.betti R n p) = s.app p:= by
  have h:(b.liftLoop s x).toMonoidHom.comp ((b.bettiSeries R n).loopHom x) =
      s.loopHom x:= by
    apply b.hom_ext
    intro i
    change b.liftLoop s x (b.betti R n _) = s.app _
    simp
  exact DFunLike.congr_fun h p
public def lift (x y:C):TWords R α n →ₗ[R] TWords R β n :=
  (LinearMap.mulLeft R (s.app (b.refPath x y))).comp (b.liftLoop s x).toLinearMap
theorem lift_apply (x y:C) (f:TWords R α n) :
    b.lift s x y f = s.app (b.refPath x y) * b.liftLoop s x f:= rfl
theorem lift_self (x:C) :
    b.lift s x x = (b.liftLoop s x).toLinearMap :=
  LinearMap.ext fun _ => by simp [lift_apply]
@[simp] theorem lift_one (x y:C) :
    b.lift s x y 1 = s.app (b.refPath x y):= by simp [lift_apply]
@[simp] theorem lift_betti (p:πpath x y) :
    b.lift s x y (b.betti R n p) = s.app p:= by
  have h:b.betti R n p = b.betti R n (p.trans (b.refPath y x)):= by simp
  rw [h,lift_apply,liftLoop_betti,← s.app_trans]
  simp
theorem lift_mul (x y z:C) (f g:TWords R α n) :
    b.lift s x z (f * g) = b.lift s y z f * b.lift s x y g:= by
  induction f using b.betti_induction y z with
  | add _ _ i j => rw [add_mul,map_add,i,j,map_add,add_mul]
  | smul _ _ i => rw [smul_mul_assoc,map_smul,i,map_smul,smul_mul_assoc]
  | path q =>
    induction g using b.betti_induction x y with
    | add _ _ i j => rw [mul_add,map_add,i,j,map_add,mul_add]
    | smul _ _ i => rw [mul_smul_comm,map_smul,i,map_smul,mul_smul_comm]
    | path p => rw [← betti_trans,lift_betti,s.app_trans,lift_betti,lift_betti]
@[simp] theorem aug_liftLoop (x:C) (f:TWords R α n) :
    aug (b.liftLoop s x f) = aug f:= aug_subst ..
@[simp] theorem aug_lift (x y:C) (f:TWords R α n) :
    aug (b.lift s x y f) = aug f:= by simp [lift_apply]
theorem orderGE_lift (x y:C) {f:TWords R α n} {m:ℕ}
    (hf:f.OrderGE m):(b.lift s x y f).OrderGE m:= by
  rw [lift_apply,liftLoop]
  exact (hf.subst _ _).mul_left _
theorem lift_W (x y:C) (l:List α) :
    b.lift s x y (W l) =
      s.app (b.refPath x y) * (l.map (fun i => s.app (b.gen x i) - 1)).prod:= by
  rw [lift_apply,liftLoop,subst_W]
theorem map_lift [CommRing S] (s':PathSeries C S β n) (φ:R →+* S)
    (x y:C) (h:∀ p:πpath x y,Series.map φ (s.app p) = s'.app p)
    (f:TWords R α n) :
    Series.map φ (b.lift s x y f) = b.lift s' x y (Series.map φ f):= by
  induction f using b.betti_induction x y with
  | add _ _ i j => simp only [map_add,i,j]
  | smul _ _ i => simp only [map_smul_coeff,map_smul,i]
  | path _ => rw [lift_betti,h,map_betti,lift_betti]
theorem trunc_lift {m:ℕ} (s':PathSeries C R β m) (hle:Bound.fin m ≤ .fin n)
    (x y:C) (h:∀ p:πpath x y,trunc hle (s.app p) = s'.app p)
    (f:TWords R α n) :
    trunc hle (b.lift s x y f) = b.lift s' x y (trunc hle f):= by
  induction f using b.betti_induction x y <;> simp [*]
end
public def push (R:Type*) [CommRing R] (n:ℕ) (b':PathBasis D β)
    (f:C(C,D)) (x y:C):TWords R α n →ₗ[R] TWords R β n :=
  b.lift ((b'.bettiSeries R n).pull f) x y
section
variable (b':PathBasis D β) (f:C(C,D))
@[simp] theorem push_betti (p:πpath x y) :
    b.push R n b' f x y (b.betti R n p) = b'.betti R n (p.map f) :=
  b.lift_betti ((b'.bettiSeries R n).pull f) p
@[simp] theorem aug_push (x y:C) (v:TWords R α n) :
    aug (b.push R n b' f x y v) = aug v:= b.aug_lift ..
theorem orderGE_push (x y:C) {v:TWords R α n} {m:ℕ} (h:v.OrderGE m) :
    (b.push R n b' f x y v).OrderGE m:= b.orderGE_lift _ x y h
theorem push_mul (x y z:C) (v w:TWords R α n) :
    b.push R n b' f x z (v * w) =
      b.push R n b' f y z v * b.push R n b' f x y w :=
  b.lift_mul ..
theorem map_push [CommRing S] (φ:R →+* S) (x y:C) (v:TWords R α n) :
    Series.map φ (b.push R n b' f x y v) = b.push S n b' f x y (Series.map φ v):= by
  apply map_lift
  simp
theorem trunc_push {m:ℕ} (h:Bound.fin m ≤ .fin n) (x y:C) (v:TWords R α n) :
    trunc h (b.push R n b' f x y v) = b.push R m b' f x y (trunc h v):= by
  apply trunc_lift
  simp
variable [Finite β]
theorem push_surjective (x y:C) (h:Function.Surjective (fun p:πpath x y => p.map f)) :
    Function.Surjective (b.push R n b' f x y):= by
  intro v
  change v ∈ LinearMap.range _
  induction v using b'.betti_induction (f x) (f y) with
  | add _ _ i j => exact Submodule.add_mem _ i j
  | smul r _ i => exact Submodule.smul_mem _ r i
  | path p =>
    obtain ⟨q,rfl⟩:= h p
    exact ⟨_,b.push_betti b' f q⟩
theorem push_push {E γ:Type*} [TopologicalSpace E]
    (b'':PathBasis E γ) (g:C(D,E)) (x y:C) (v:TWords R α n) :
    b'.push R n b'' g (f x) (f y) (b.push R n b' f x y v) =
      b.push R n b'' (g.comp f) x y v:= by
  induction v using b.betti_induction x y <;> simp [*,map_comp]
end
@[simp] theorem push_id (x y:C) (v:TWords R α n) :
    b.push R n b (.id C) x y v = v:= by
  induction v using b.betti_induction x y <;> simp [*]
theorem push_bijective [Finite β] (b':PathBasis D β) (e:C ≃ₜ D) (x y:C) :
    Function.Bijective (b.push R n b' e x y):= by
  have h:Function.LeftInverse (b'.push R n b e.symm (e x) (e y)) (b.push R n b' e x y):= by
    intro v
    simpa [show (e.symm:C(D,C)).comp e = .id C from ContinuousMap.ext e.left_inv] using
      b.push_push b' e b e.symm x y v
  refine ⟨h.injective,fun w => ⟨b'.push R n b e.symm (e x) (e y) w,?_⟩⟩
  simpa [show (e:C(C,D)).comp e.symm = .id D from ContinuousMap.ext e.right_inv] using
    b'.push_push b e.symm b' e (e x) (e y) w
variable [Finite β]
public def changeBasis (R:Type*) [CommRing R] (n:ℕ) (b':PathBasis C β)
    (x y:C):TWords R α n ≃ₗ[R] TWords R β n :=
  LinearEquiv.ofLinearMap (b.lift (b'.bettiSeries R n) x y) (b'.lift (b.bettiSeries R n) x y)
    (b'.betti_ext x y (by simp)) (b.betti_ext x y (by simp))
section
variable (b':PathBasis C β)
variable {γ:Type*} [Finite γ]
@[simp] theorem changeBasis_symm (x y:C) :
    (b.changeBasis R n b' x y).symm = b'.changeBasis R n b x y:= rfl
theorem changeBasis_apply (x y:C) (v:TWords R α n) :
    b.changeBasis R n b' x y v = b.lift (b'.bettiSeries R n) x y v:= rfl
@[simp] theorem changeBasis_betti (p:πpath x y) :
    b.changeBasis R n b' x y (b.betti R n p) = b'.betti R n p :=
  b.lift_betti (b'.bettiSeries R n) p
@[simp] theorem changeBasis_self (x y:C) :
    b.changeBasis R n b x y = .refl R _ :=
  LinearEquiv.toLinearMap_injective (b.betti_ext x y (by simp))
@[simp] theorem changeBasis_changeBasis (b'':PathBasis C γ) (x y:C)
    (v:TWords R α n) :
    b'.changeBasis R n b'' x y (b.changeBasis R n b' x y v) =
      b.changeBasis R n b'' x y v:= by
  induction v using b.betti_induction x y <;> simp [*]
@[simp] theorem changeBasis_one (x y:C) :
    b.changeBasis R n b' x y 1 = b'.betti R n (b.refPath x y) :=
  b.lift_one (b'.bettiSeries R n) x y
theorem changeBasis_mul (x y z:C) (u v:TWords R α n) :
    b.changeBasis R n b' x z (u * v) =
      b.changeBasis R n b' y z u * b.changeBasis R n b' x y v :=
  b.lift_mul (b'.bettiSeries R n) x y z u v
@[simp] theorem aug_changeBasis (x y:C) (v:TWords R α n) :
    aug (b.changeBasis R n b' x y v) = aug v:= b.aug_lift ..
@[simp] theorem orderGE_changeBasis (x y:C) (v:TWords R α n) (m:ℕ) :
    (b.changeBasis R n b' x y v).OrderGE m ↔ v.OrderGE m:= by
  refine ⟨fun h => ?_,b.orderGE_lift _ x y⟩
  rw [← (b.changeBasis R n b' x y).symm_apply_apply v,changeBasis_symm]
  exact b'.orderGE_lift _ x y h
theorem map_changeBasis [CommRing S] (φ:R →+* S) (x y:C) (v:TWords R α n) :
    Series.map φ (b.changeBasis R n b' x y v) =
      b.changeBasis S n b' x y (Series.map φ v):= by
  simp only [changeBasis_apply]
  apply map_lift
  simp
theorem trunc_changeBasis {m:ℕ} (h:Bound.fin m ≤ .fin n) (x y:C) (v:TWords R α n) :
    trunc h (b.changeBasis R n b' x y v) =
      b.changeBasis R m b' x y (trunc h v):= by
  simp only [changeBasis_apply]
  apply trunc_lift
  simp
theorem push_id_eq (x y:C) :
    b.push R n b' (.id C) x y = (b.changeBasis R n b' x y).toLinearMap :=
  b.betti_ext x y (by simp)
end
public def transport (R:Type*) [CommRing R] (n:ℕ) (b':PathBasis C β)
    (a:C) (p:πpath x y):TWords R α n ≃ₗ[R] TWords R β n :=
  (b.changeBasis R n b' a x).trans (Units.mulLeftLinearEquiv R _ (b'.isUnit_betti p).unit)
variable (b':PathBasis C β)
theorem transport_apply (a:C) (p:πpath x y) (v:TWords R α n) :
    b.transport R n b' a p v =
      b'.betti R n p * b.changeBasis R n b' a x v:= rfl
@[simp] theorem transport_betti (p:πpath x y) (q:πpath a x) :
    b.transport R n b' a p (b.betti R n q) = b'.betti R n (q.trans p):= by
  rw [transport_apply,changeBasis_betti,betti_trans]
@[simp] theorem transport_refl (a x:C) :
    b.transport R n b' a (refl x) = b.changeBasis R n b' a x :=
  LinearEquiv.ext fun _ => by simp [transport_apply]
theorem transport_same (a:C) (p:πpath x y) (v:TWords R α n) :
    b.transport R n b a p v = b.betti R n p * v:= by simp [transport_apply]
theorem transport_transport {γ:Type*} [Finite γ] (b'':PathBasis C γ)
    (a:C) (p:πpath x y) (q:πpath y z) (v:TWords R α n) :
    b'.transport R n b'' a q (b.transport R n b' a p v) =
      b.transport R n b'' a (p.trans q) v:= by
  induction v using b.betti_induction a x <;> simp [*,-betti_trans]
@[simp] theorem transport_symm (a:C) (p:πpath x y) :
    (b.transport R n b' a p).symm = b'.transport R n b a p.symm :=
  LinearEquiv.ext fun _ => (b.transport R n b' a p).injective (by simp [transport_transport])
@[simp] theorem aug_transport (a:C) (p:πpath x y) (v:TWords R α n) :
    aug (b.transport R n b' a p v) = aug v:= by simp [transport_apply]
@[simp] theorem orderGE_transport (a:C) (p:πpath x y) (v:TWords R α n) (m:ℕ) :
    (b.transport R n b' a p v).OrderGE m ↔ v.OrderGE m:= by
  constructor
  · intro h
    rw [← (b.transport R n b' a p).symm_apply_apply v,transport_symm,transport_apply]
    exact OrderGE.mul_left (by simpa) _
  · intro h
    rw [transport_apply]
    exact OrderGE.mul_left (by simpa) _
theorem map_transport [CommRing S] (φ:R →+* S) (a:C) (p:πpath x y) (v:TWords R α n) :
    Series.map φ (b.transport R n b' a p v) =
      b.transport S n b' a p (Series.map φ v):= by
  simp [transport_apply,map_changeBasis]
theorem trunc_transport {m:ℕ} (h:Bound.fin m ≤ .fin n)
    (a:C) (p:πpath x y) (v:TWords R α n) :
    trunc h (b.transport R n b' a p v) =
      b.transport R m b' a p (trunc h v):= by
  simp [transport_apply,trunc_changeBasis]
end PathBasis
end OAT.Curves
end
end
end

-- Curves.Integrals.OneForm
section
section
noncomputable section
namespace OAT.Curves
open Set Topology Filter Analytic
variable {C D:Type*} [TopologicalSpace C] [TopologicalSpace D] [Plots C] [Plots D]
  {p q:ℂ→ C} {z:ℂ}
public structure FormLaws (v:(ℂ→ C)→ ℂ→ ℂ):Prop where
  analytic {p:ℂ→ C} {z:ℂ}:HolAt p z→ AnalyticAt ℂ (v p) z
  congr {p q:ℂ→ C} {z:ℂ}:HolAt p z→ p =ᶠ[𝓝 z] q→ v p z = v q z
  comp {p:ℂ→ C} {f:ℂ→ ℂ} {z:ℂ} :
    HolAt p (f z)→ AnalyticAt ℂ f z →
    v (p ∘ f) z = v p (f z) * deriv f z
variable (C) in
public def formSubmodule:Submodule ℂ ((ℂ→ C)→ ℂ→ ℂ) where
  carrier:= {v | FormLaws v ∧ ∀ ⦃p z⦄,¬ HolAt p z→ v p z = 0}
  zero_mem' :=
    ⟨⟨fun _ => analyticAt_const,fun _ _ => rfl,fun _ _ => by simp⟩,fun _ _ _ => rfl⟩
  add_mem' {v w} h k :=
    ⟨⟨fun hp => (h.1.analytic hp).add (k.1.analytic hp),
      fun hp e => congrArg₂ (· + ·) (h.1.congr hp e) (k.1.congr hp e),
      fun hp hf => by simp only [Pi.add_apply,h.1.comp hp hf,k.1.comp hp hf,add_mul]⟩,
      fun _ _ hp => by simp only [Pi.add_apply,h.2 hp,k.2 hp,add_zero]⟩
  smul_mem' c _ h :=
    ⟨⟨fun hp => analyticAt_const.mul (h.1.analytic hp),
      fun hp e => congrArg (c * ·) (h.1.congr hp e),
      fun hp hf => by simp only [Pi.smul_apply,h.1.comp hp hf,smul_eq_mul,mul_assoc]⟩,
      fun _ _ hp => by simp only [Pi.smul_apply,h.2 hp,smul_zero]⟩
public def OneForm (C:Type*) [TopologicalSpace C] [Plots C]:Type _:= formSubmodule C
deriving AddCommGroup,Module ℂ
namespace OneForm
public def eval (ω:OneForm C):(ℂ→ C)→ ℂ→ ℂ:= ω.1
variable (ω η:OneForm C)
theorem laws:FormLaws ω.eval:= ω.2.1
theorem analytic (hp:HolAt p z):AnalyticAt ℂ (ω.eval p) z :=
  ω.laws.analytic hp
theorem congr (hp:HolAt p z) (e:p =ᶠ[𝓝 z] q) :
    ω.eval p z = ω.eval q z:= ω.laws.congr hp e
theorem comp {f:ℂ→ ℂ} (hp:HolAt p (f z)) (hf:AnalyticAt ℂ f z) :
    ω.eval (p ∘ f) z = ω.eval p (f z) * deriv f z :=
  ω.laws.comp hp hf
theorem eval_zero_of_not (hp:¬ HolAt p z):ω.eval p z = 0:= ω.2.2 hp
theorem ext (h:∀ p z,HolAt p z→ ω.eval p z = η.eval p z):ω = η:= by
  apply Subtype.ext
  funext p z
  change ω.eval p z = η.eval p z
  by_cases hp:HolAt p z
  · exact h p z hp
  · rw [ω.eval_zero_of_not hp,η.eval_zero_of_not hp]
@[simp] theorem zero_eval:(0:OneForm C).eval p z = 0:= rfl
@[simp] theorem add_eval:(ω + η).eval p z = ω.eval p z + η.eval p z:= rfl
@[simp] theorem neg_eval:(-ω).eval p z = -ω.eval p z:= rfl
@[simp] theorem smul_eval (c:ℂ):(c • ω).eval p z = c * ω.eval p z:= rfl
@[simp] theorem sub_eval:(ω - η).eval p z = ω.eval p z - η.eval p z:= rfl
public def evalₗ (p:ℂ→ C) (z:ℂ):OneForm C →ₗ[ℂ] ℂ where
  toFun ω:= ω.eval p z
  map_add' _ _:= rfl
  map_smul' _ _:= rfl
@[simp] theorem evalₗ_apply:evalₗ p z ω = ω.eval p z:= rfl
open Classical in
public def ofLaws (v:(ℂ→ C)→ ℂ→ ℂ) (h:FormLaws v):OneForm C :=
  ⟨fun p z => if HolAt p z then v p z else 0,⟨{
    analytic:= fun hp => (h.analytic hp).congr (hp.eventually.mono fun _ h' => (if_pos h').symm)
    congr:= fun hp e => by rw [if_pos hp,if_pos (hp.congr e),h.congr hp e]
    comp:= fun hp hf => by
      rw [if_pos (hp.comp (holAt_of_analyticAt hf)),if_pos hp,h.comp hp hf]
  },fun _ _ hp => if_neg hp⟩⟩
theorem ofLaws_eval (v:(ℂ→ C)→ ℂ→ ℂ) (h:FormLaws v) (hp:HolAt p z) :
    (ofLaws v h).eval p z = v p z:= by
  classical
  exact if_pos hp
section
variable (f:C→ ℂ) (hf:∀ x,HolAt f x)
public def d (hf:∀ x,HolAt f x):OneForm C :=
  ofLaws (fun p => deriv (f ∘ p)) {
    analytic:= fun hp => ((hf _).comp hp).analyticAt.deriv
    congr:= fun _ e => (e.fun_comp f).deriv_eq
    comp:= fun {_ _ z} hp hg =>
      deriv_comp z ((hf _).comp hp).analyticAt.differentiableAt hg.differentiableAt
  }
theorem d_eval (hp:HolAt p z):(d f hf).eval p z = deriv (f ∘ p) z :=
  ofLaws_eval _ _ hp
public def mul (f:C→ ℂ) (hf:∀ x,HolAt f x) (ω:OneForm C):OneForm C :=
  ofLaws (fun p z => f (p z) * ω.eval p z) {
    analytic:= fun hp => ((hf _).comp hp).analyticAt.mul (ω.analytic hp)
    congr:= fun hp e => by rw [ω.congr hp e,e.self_of_nhds]
    comp:= fun hp hg => by rw [ω.comp hp hg,mul_assoc]; rfl
  }
@[simp] theorem mul_eval:(mul f hf ω).eval p z = f (p z) * ω.eval p z:= by
  by_cases hp:HolAt p z
  · exact ofLaws_eval _ _ hp
  · rw [eval_zero_of_not _ hp,eval_zero_of_not _ hp,mul_zero]
public def ofFun (f g:C→ ℂ) (hf:∀ x,HolAt f x) (hg:∀ x,HolAt g x):OneForm C :=
  mul f hf (d g hg)
end
public def pull (f:C→ D) (hf:∀ x,HolAt f x) (ω:OneForm D):OneForm C :=
  ofLaws (fun p => ω.eval (f ∘ p)) {
    analytic:= fun hp => ω.analytic ((hf _).comp hp)
    congr:= fun hp e => ω.congr ((hf _).comp hp) (e.fun_comp _)
    comp:= fun hp hg => ω.comp ((hf _).comp hp) hg
  }
theorem pull_eval (f:C→ D) (hf:∀ x,HolAt f x) (ω:OneForm D) (hp:HolAt p z) :
    (pull f hf ω).eval p z = ω.eval (f ∘ p) z :=
  ofLaws_eval _ _ hp
end OneForm
end OAT.Curves
namespace OAT.Curves
open OneForm Analytic KaehlerDifferential
variable {k A:Type*} [CommRing k] [CommRing A] [Algebra k A] (ι:k →+* ℂ)
theorem analytic_eval {ι:k →+* ℂ} {p:ℂ→ Sol ι A} {z} (hp:HolAt p z) (a:A) :
    AnalyticAt ℂ (fun t => p t a) z :=
  ((Sol.regAt_apply _ a).comp hp).analyticAt
section
local instance:Module k (OneForm (Sol ι A)):= Module.compHom _ ι
local instance:SMul A (OneForm (Sol ι A)) :=
  ⟨fun a => OneForm.mul _ (fun x => x.regAt_apply a)⟩
private theorem eval_smul_left (a:A) (ω:OneForm (Sol ι A)) (p z) :
    (a • ω).eval p z = p z a * ω.eval p z :=
  mul_eval ..
local instance:Module A (OneForm (Sol ι A)) where
  one_smul _:= by apply OneForm.ext; intro _ _ _; simp [eval_smul_left]
  mul_smul _ _ _:= by apply OneForm.ext; intro _ _ _; simp [eval_smul_left,mul_assoc]
  add_smul _ _ _:= by apply OneForm.ext; intro _ _ _; simp [eval_smul_left,add_mul]
  zero_smul _:= by apply OneForm.ext; intro _ _ _; simp [eval_smul_left]
  smul_add _ _ _:= by apply OneForm.ext; intro _ _ _; simp [eval_smul_left,mul_add]
  smul_zero _:= by apply OneForm.ext; intro _ _ _; simp [eval_smul_left]
local instance:IsScalarTower k A (OneForm (Sol ι A)) :=
  .of_algebraMap_smul fun r ω => by
    change _ = ι r • ω
    apply OneForm.ext; intro _ _ _
    simp [eval_smul_left]
public def oneFormDerivation:Derivation k A (OneForm (Sol ι A)) where
  toFun a:= d _ (fun x => x.regAt_apply a)
  map_add' a b:= by
    apply OneForm.ext; intro p z hp
    simp only [add_eval,d_eval _ _ hp,Function.comp_def,map_add]
    exact deriv_fun_add (analytic_eval hp a).differentiableAt (analytic_eval hp b).differentiableAt
  map_smul' r a:= by
    change _ = ι r • d _ _
    apply OneForm.ext; intro p z hp
    simp only [smul_eval,d_eval _ _ hp,Function.comp_def,Sol.map_smul]
    exact deriv_const_mul _ (analytic_eval hp a).differentiableAt
  map_one_eq_zero':= by
    apply OneForm.ext; intro p z hp
    simp [d_eval _ _ hp,Function.comp_def]
  leibniz' a b:= by
    apply OneForm.ext; intro p z hp
    simp only [add_eval,LinearMap.coe_mk,AddHom.coe_mk,eval_smul_left,d_eval _ _ hp,
      Function.comp_def,map_mul]
    rw [deriv_fun_mul (analytic_eval hp a).differentiableAt (analytic_eval hp b).differentiableAt,
      add_comm,mul_comm _ (p z b)]
public def oneForm:Ω[A⁄k] →ₛₗ[ι] OneForm (Sol ι A) where
  toFun:= (oneFormDerivation ι).liftKaehlerDifferential
  map_add':= map_add _
  map_smul' r:= ((oneFormDerivation ι).liftKaehlerDifferential.restrictScalars k).map_smul r
theorem oneForm_D (a:A) :
    oneForm ι (D k A a) = d _ (fun x => x.regAt_apply a) :=
  (oneFormDerivation ι).liftKaehlerDifferential_comp_D a
theorem oneForm_smul (a:A) (ω:Ω[A⁄k]) :
    oneForm ι (a • ω) = OneForm.mul _ (fun x => x.regAt_apply a) (oneForm ι ω) :=
  (oneFormDerivation ι).liftKaehlerDifferential.map_smul a ω
end
theorem oneForm_eval_D {p:ℂ→ Sol ι A} {z:ℂ} (hp:HolAt p z) (a:A) :
    (oneForm ι (D k A a)).eval p z = deriv (fun t => p t a) z:= by
  rw [oneForm_D,d_eval _ _ hp]
  rfl
theorem oneForm_eval_smul (a:A) (ω:Ω[A⁄k]) (p z) :
    (oneForm ι (a • ω)).eval p z = p z a * (oneForm ι ω).eval p z:= by
  rw [oneForm_smul,OneForm.mul_eval]
theorem differential_induction {motive:Ω[A⁄k]→ Prop}
    (d:∀ a,motive (D k A a))
    (add:∀ a b,motive a→ motive b→ motive (a + b))
    (smul:∀ (a:A) b,motive b→ motive (a • b)) (ω:Ω[A⁄k]) :
    motive ω:= by
  have h:ω ∈ Submodule.span A (Set.range (D k A)):= by
    rw [span_range_derivation]
    exact Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨a,rfl⟩:= h; exact d a
  | zero => simpa using d 0
  | add _ _ _ _ h₁ h₂ => exact add _ _ h₁ h₂
  | smul _ _ _ h => exact smul _ _ h
theorem oneForm_map {L B:Type*} [CommRing L] [CommRing B]
    [Algebra L B] [Algebra A B] [Algebra k L] [Algebra k B]
    [IsScalarTower k A B] [IsScalarTower k L B] [SMulCommClass L A B]
    (κ:L →+* ℂ)
    (f:Sol κ B→ Sol ι A) (hf:∀ x,HolAt f x)
    (hf':∀ x a,f x a = x (algebraMap A B a)) (ω:Ω[A⁄k]) :
    oneForm κ (KaehlerDifferential.map k L A B ω) = pull f hf (oneForm ι ω):= by
  apply OneForm.ext; intro p z hp
  rw [pull_eval _ _ _ hp]
  induction ω using differential_induction with
  | d a =>
    rw [map_D,oneForm_eval_D _ hp,oneForm_eval_D _ ((hf _).comp hp)]
    simp only [Function.comp_apply,hf']
  | add _ _ h₁ h₂ => simp only [map_add,add_eval,h₁,h₂]
  | smul a ω h =>
    rw [map_smul,← IsScalarTower.algebraMap_smul B a,oneForm_eval_smul,oneForm_eval_smul,h]
    simp only [Function.comp_apply,hf']
end OAT.Curves
end
end
end

-- Deep.Comonad.Finite
section
section
noncomputable section
namespace OAT.Sheets
open CategoryTheory
variable {S:Site} {A:S.pt→ Type*} {B:S.pt→ Type*}
variable {a:Sheets A} {b:Sheets B}
variable {P Q:∀ p,A p→ Prop}
public def Open (a:Sheets A) (P:∀ p,A p→ Prop):Prop :=
  ∀ ⦃U:S.Obj⦄ ⦃s:S.Fam A U⦄,a.Good s→ ∀ ⦃p:S.pt⦄ (x:S.ptOver U p),
    P p (s p x)→ ∃ (V:S.Obj) (y:S.ptOver V p) (i:V ⟶ U),
      S.map i p y = x ∧ ∀ q z,P q (s q (S.map i q z))
theorem Open.congr (hp:a.Open P) (e:∀ p x,P p x ↔ Q p x):a.Open Q :=
  show a.Open Q from (show P = Q from funext fun p => funext fun x => propext (e p x)) ▸ hp
public def induceOpen (a:Sheets A) (i:∀ p,B p→ A p)
    (hi:∀ p,Function.Injective (i p))
    (ho:a.Open (fun p y => ∃ x,i p x = y)):Sheets B where
  Good s:= a.Good (fun p x => i p (s p x))
  res f _ hs:= a.res f hs
  locality h:= a.locality h
  exists_good:= by
    intro p x
    obtain ⟨U,u,s,hs,e⟩:= a.exists_good (i p x)
    obtain ⟨V,v,j,rfl,h⟩:= ho hs u ⟨x,e.symm⟩
    obtain ⟨t,ht⟩:= Classical.axiom_of_choice (fun q => Classical.axiom_of_choice (h q))
    refine ⟨V,v,t,?_,hi p ((ht ..).trans e)⟩
    exact (hs.res j).congr (fun q y => (ht q y).symm)
  local_eq hs ht p x h:= by
    obtain ⟨V,v,j,e,f⟩:= a.local_eq hs ht x (congrArg (i p) h)
    exact ⟨V,v,j,e,fun q y => hi q (f q y)⟩
public def Open.sub (hp:a.Open P):Sheets (fun p => Subtype (P p)) :=
  a.induceOpen (fun _ => Subtype.val) (fun _ => Subtype.val_injective)
    (hp.congr (by simp))
theorem Open.map_val (hp:a.Open P):hp.sub.Map a (fun _ => Subtype.val) :=
  fun _ _ h => h
end OAT.Sheets
end
end
end

-- Geo.Topos.Geom
section
section
namespace OAT
open CategoryTheory
namespace Geom
variable {R:Site} {S:Site} {T:Site}
variable (f:Geom S T)
variable {A:T.pt→ Type*} {B:T.pt→ Type*} {C:T.pt→ Type*}
variable {a:Sheets A} {b:Sheets B} {c:Sheets C}
variable {U V:T.Obj} {D:S.Obj}
lemma lift_pair {W:T.Obj}
    (u:(f.overS U).Sec D) (v:(f.overS V).Sec D)
    {p:S.pt} (x:S.ptOver D p)
    (i:W ⟶ U) (j:W ⟶ V) (z:T.ptOver W (f p))
    (hu:u p x = T.map i _ z)
    (hv:v p x = T.map j _ z) :
    ∃ (E:S.Obj) (y:S.ptOver E p) (k:E ⟶ D) (w:(f.overS W).Sec E),
      S.map k p y = x ∧ w p y = z ∧
      (∀ q t,u q (S.map k q t) = T.map i _ (w q t)) ∧
      (∀ q t,v q (S.map k q t) = T.map j _ (w q t)):= by
  obtain ⟨D',x',k,rfl,w,hw,rfl⟩:= (f.overS W).exists_good_over x z
  obtain ⟨E,y,l,rfl,hu'⟩:= (f.overS U).local_eq (u.good.res k) (f.map i hw) x' hu
  obtain ⟨E',y',m,rfl,hv'⟩:= (f.overS V).local_eq ((v.good.res k).res l)
    ((f.map j hw).res l) y hv
  refine ⟨E',y',(m ≫ l ≫ k),(f.overS W).mkSec _ ((hw.res l).res m),by simp,rfl,?_,?_⟩
  · intro q t
    simpa using hu' q (S.map m q t)
  · simpa using hv'
public def pullBasis (a:Sheets A):Sheets.Basis (fun p => A (f p)) where
  Basic {D} s :=
    ∃ (U:T.Obj) (u:(f.overS U).Sec D) (t:a.Sec U),
      (fun p x => t (f p) (u p x)) = s
  res i _ hs:= by
    obtain ⟨U,u,t,rfl⟩:= hs
    exact ⟨U,u.res i,t,rfl⟩
  exists_basic {p} x:= by
    obtain ⟨U,y,t,ht,rfl⟩:= a.exists_good x
    obtain ⟨D,d,u,hu,rfl⟩:= (f.overS U).exists_good y
    exact ⟨D,d,_,⟨U,Sheets.mkSec _ u hu,Sheets.mkSec _ t ht,rfl⟩,rfl⟩
  local_eq h₁ h₂ p x h:= by
    obtain ⟨U,u,s,rfl⟩:= h₁
    obtain ⟨V,v,t,rfl⟩:= h₂
    obtain ⟨W,z,i,j,hu,hv⟩:= T.refine_pair (u p x) (v p x)
    obtain ⟨Z,z',k,rfl,he⟩:= a.local_eq (s.good.res i) (t.good.res j) z (by
      rw [hu,hv]; exact h)
    obtain ⟨E,y,l,w,hy,_,hu',hv'⟩:= f.lift_pair u v x ((k ≫ i)) ((k ≫ j)) z'
      (by simpa using hu.symm) (by simpa using hv.symm)
    refine ⟨E,y,l,hy,fun q t' => ?_⟩
    dsimp only
    rw [hu',hv']
    simpa using he _ (w q t')
public def pullSheets (a:Sheets A):Sheets (fun p => A (f p)) :=
  (f.pullBasis a).generate
lemma pull_good {u:S.Fam (fun p => T.ptOver U (f p)) D} (hu:(f.overS U).Good u)
    {s:T.Fam A U} (hs:a.Good s):(f.pullSheets a).Good (fun p x => s (f p) (u p x)) :=
  (f.pullBasis a).good ⟨U,Sheets.mkSec _ _ hu,a.mkSec _ hs,rfl⟩
lemma from_pull {Z:S.pt→ Type*} {z:Sheets Z} {m:∀ p,A (f p)→ Z p}
    (h:∀ ⦃U⦄ (s:a.Sec U),(f.overS U).Map z (fun p x => m p (s (f p) x))) :
    (f.pullSheets a).Map z m :=
  (f.pullBasis a).map (by rintro D s ⟨U,u,t,rfl⟩; exact h t u.good)
lemma pull_map {m:∀ q,A q→ B q} (h:a.Map b m) :
    (f.pullSheets a).Map (f.pullSheets b) (fun p => m (f p)) :=
  f.from_pull fun _ s _ _ hu => f.pull_good hu (h s.good)
lemma pull_global {s:∀ q,A q} (h:a.Global s) :
    (f.pullSheets a).Global (fun p => s (f p)):= by
  intro D
  apply Sheets.locality
  intro p x
  obtain ⟨U,y⟩:= T.inhabited (f p)
  obtain ⟨E,y,i,hi,u,hu,_⟩:= (f.overS U).exists_good_over x y.some
  exact ⟨E,y,i,hi,f.pull_good hu (h U)⟩
lemma from_pull₂ {Z:S.pt→ Type*} {z:Sheets Z} {m:∀ p,A (f p)→ B (f p)→ Z p}
    (h:∀ ⦃U⦄ (s:a.Sec U) (t:b.Sec U),
      (f.overS U).Map z (fun p x => m p (s (f p) x) (t (f p) x))) :
    (f.pullSheets a).Map₂ (f.pullSheets b) z m:= by
  apply (f.pullBasis a).map₂ (f.pullBasis b)
  rintro D _ _ ⟨U,u,s,rfl⟩ ⟨V,v,t,rfl⟩
  apply Sheets.locality
  intro p x
  obtain ⟨W,y,i,j,hu,hv⟩:= T.refine_pair (u p x) (v p x)
  obtain ⟨E,y',k,w,e,_,hu',hv'⟩:= f.lift_pair u v x i j y hu.symm hv.symm
  refine ⟨E,y',k,e,(h (s.res i) (t.res j) w.good).congr fun q y => ?_⟩
  simp [hu',hv']
lemma pull_map₂ {m:∀ q,A q→ B q→ C q} (h:a.Map₂ b c m) :
    (f.pullSheets a).Map₂ (f.pullSheets b) (f.pullSheets c) (fun p => m (f p)) :=
  f.from_pull₂ fun _ s t _ _ hu => f.pull_good hu (h s.good t.good)
lemma pull_chart (U:T.Obj):f.pullSheets (T.chart U) = f.overS U :=
  Eq.symm <| Sheets.eq_of_le fun _ _ hu => f.pull_good hu (T.chart_good_id U)
lemma pull_const (X:Type*):f.pullSheets (Sheets.const T X) = Sheets.const S X :=
  Eq.symm <| Sheets.eq_of_le <| Sheets.map_from_const fun x => f.pull_global (Sheets.global_const T x)
public instance pull_additive [∀ p,AddCommGroup (A p)] (a:Sheets A) [ha:a.Additive] :
    (f.pullSheets a).Additive where
  zero:= f.pull_global ha.zero
  add:= f.pull_map₂ ha.add
  neg:= f.pull_map ha.neg
public def pullHom (s:a.Hom b):(f.pullSheets a).Hom (f.pullSheets b) :=
  ⟨_,f.pull_map s.map⟩
public def pullSec (s:a.Sec U):(f.overS U).Hom (f.pullSheets a) :=
  ⟨fun p => s (f p),fun _ _ hu => f.pull_good hu s.good⟩
public def pullSections (s:a.Sections):(f.pullSheets a).Sections :=
  Sheets.mkGlobal _ _ (f.pull_global s.isGlobal)
@[simp] lemma pullHom_app (s:a.Hom b) (p:S.pt):f.pullHom s p = s (f p):= rfl
@[simp] lemma pullSec_app (s:a.Sec U) (p:S.pt):f.pullSec s p = s (f p):= rfl
@[simp] lemma pullSections_app (s:a.Sections) (p:S.pt) :
    f.pullSections s p () = s (f p) ():= rfl
public def pullSh (F:Sh T):Sh S:= ⟨_,f.pullSheets F.sheets⟩
public def pullAb (F:AbSh T):AbSh S where
  stalk p:= F.stalk (f p)
  sheets:= f.pullSheets F.sheets
  additive:= f.pull_additive F.sheets
public def comp (g:Geom R S):Geom R T where
  pt p:= f (g p)
  overS U:= g.pullSheets (f.overS U)
  map i:= g.pull_map (f.map i)
public def id (S:Site):Geom S S where
  pt p:= p
  overS:= S.chart
  map i:= (S.chart_good i).map
theorem ext {f g:Geom S T} (h:∀ p,f p = g p)
    (h':∀ U,(f.overS U).Map (g.overS U) (fun p x => h p ▸ x)) :
    f = g:= by
  rcases f with ⟨pf,of_,mf⟩
  rcases g with ⟨pg,og,mg⟩
  obtain rfl:pf = pg:= funext h
  obtain rfl:of_ = og:= funext fun U => Sheets.eq_of_le (h' U)
  rfl
lemma pull_comp (g:Geom R S) (a:Sheets A) :
    (f.comp g).pullSheets a = g.pullSheets (f.pullSheets a) :=
  Sheets.eq_of_le <| (f.comp g).from_pull fun _ s => g.pull_map (f.pullSec s).map
lemma pull_id (a:Sheets A):(id T).pullSheets a = a :=
  Sheets.eq_of_le <| (id T).from_pull fun _ s => s.map
lemma comp_assoc {Q:Site} (g:Geom R S) (h:Geom Q R) :
    (f.comp g).comp h = f.comp (g.comp h):= by
  refine ext (fun _ => rfl) fun U => ?_
  change (h.pullSheets (g.pullSheets _)).Map ((g.comp h).pullSheets _) (fun _ x => x)
  rw [pull_comp]
  exact Sheets.Map.id _
@[simp] lemma comp_id:f.comp (id S) = f:= by
  refine ext (fun _ => rfl) fun U => ?_
  change ((id S).pullSheets _).Map _ (fun _ x => x)
  rw [pull_id]
  exact Sheets.Map.id _
@[simp] lemma id_comp:(id T).comp f = f:= by
  refine ext (fun _ => rfl) fun U => ?_
  change (f.pullSheets (T.chart U)).Map _ (fun _ x => x)
  rw [pull_chart]
  exact Sheets.Map.id _
lemma comp_pt (g:Geom R S) (p:R.pt):(f.comp g) p = f (g p):= rfl
lemma id_pt (p:T.pt):id T p = p:= rfl
end Geom
lemma Sheets.Map.pull_trans
    {R:Site} {S:Site} {T:Site}
    {g:Geom S T} {f:Geom R S}
    {A:T.pt→ Type*} {a:Sheets A} {B:S.pt→ Type*} {b:Sheets B}
    {C:R.pt→ Type*} {c:Sheets C}
    {u:∀ p,A (g p)→ B p} {v:∀ p,B (f p)→ C p}
    (hu:(g.pullSheets a).Map b u) (hv:(f.pullSheets b).Map c v) :
    ((g.comp f).pullSheets a).Map c (fun p x => v p (u _ x)):= by
  rw [Geom.pull_comp]
  exact hv.comp (f.pull_map hu)
end OAT
end
end

-- Geo.Topos.Quotient
section
section
namespace OAT.Sheets
open CategoryTheory
variable {S:Site}
variable {A:S.pt→ Type*} {B:S.pt→ Type*} {C:S.pt→ Type*}
variable {A':S.pt→ Type*} {B':S.pt→ Type*}
variable {a:Sheets A} {b:Sheets B} {c:Sheets C}
variable {a':Sheets A'} {b':Sheets B'}
variable {f:∀ p,A p→ B p}
theorem Map.local_lift (hf:a.Map b f)
    {U:S.Obj} {s:S.Fam B U} (hs:b.Good s)
    {p:S.pt} {x:S.ptOver U p} {v:A p} (h:f p v = s p x) :
    ∃ (V:S.Obj) (y:S.ptOver V p) (i:V ⟶ U),S.map i p y = x ∧
      ∃ t:S.Fam A V,a.Good t ∧ t p y = v ∧
        ∀ q z,f q (t q z) = s q (S.map i q z):= by
  obtain ⟨V,y,i,rfl,t,ht,rfl⟩:= a.exists_good_over x v
  obtain ⟨W,z,j,rfl,e⟩:= b.local_eq (hf ht) (hs.res i) y h
  exact ⟨W,z,(j ≫ i),S.map_comp ..,_,ht.res j,rfl,by simpa using e⟩
theorem Map.local_surj (hf:a.Map b f) (hsurj:∀ p,Function.Surjective (f p))
    {U:S.Obj} {s:S.Fam B U} (hs:b.Good s) {p:S.pt} (x:S.ptOver U p) :
    ∃ (V:S.Obj) (y:S.ptOver V p) (i:V ⟶ U),S.map i p y = x ∧
      ∃ t:S.Fam A V,a.Good t ∧
        ∀ q z,f q (t q z) = s q (S.map i q z):= by
  obtain ⟨v,hv⟩:= hsurj p (s p x)
  obtain ⟨V,y,i,rfl,t,ht,-,e⟩:= hf.local_lift hs hv
  exact ⟨V,y,i,rfl,t,ht,e⟩
theorem Map.of_surjective (hf:a.Map b f) (hsurj:∀ p,Function.Surjective (f p))
    {g:∀ p,B p→ C p} (h:a.Map c (fun p x => g p (f p x))) :
    b.Map c g:= by
  intro U s hs
  refine c.locality fun p x => ?_
  obtain ⟨V,y,i,rfl,t,ht,e⟩:= hf.local_surj hsurj hs x
  exact ⟨V,y,i,rfl,(h ht).congr (fun q z => congrArg (g q) (e q z))⟩
theorem Map₂.of_surjective (hf:a.Map b f) (hsurj:∀ p,Function.Surjective (f p))
    {f':∀ p,A' p→ B' p} (hf':a'.Map b' f') (hsurj':∀ p,Function.Surjective (f' p))
    {g:∀ p,B p→ B' p→ C p}
    (h:a.Map₂ a' c (fun p x y => g p (f p x) (f' p y))) :
    b.Map₂ b' c g:= by
  intro U s s' hs hs'
  refine c.locality fun p x => ?_
  obtain ⟨V,y,i,rfl,t,ht,e⟩:= hf.local_surj hsurj hs x
  obtain ⟨W,z,j,rfl,t',ht',e'⟩:= hf'.local_surj hsurj' (hs'.res i) y
  exact ⟨W,z,(j ≫ i),S.map_comp ..,(h (ht.res j) ht').congr (fun q z => by
    simp only [e,e',S.map_comp])⟩
theorem Map.additive_of_surjective [∀ p,AddCommGroup (A p)] [∀ p,AddCommGroup (B p)]
    [ha:a.Additive] (f:∀ p,A p →+ B p) (hf:a.Map b (fun p => f p))
    (hsurj:∀ p,Function.Surjective (f p)):b.Additive where
  zero U:= (hf (ha.zero U)).congr fun _ _ => map_zero _
  add:= Map₂.of_surjective hf hsurj hf hsurj
    (fun _ _ _ hs ht => (hf (ha.add hs ht)).congr fun _ _ => map_add _ _ _)
  neg:= Map.of_surjective hf hsurj
    (fun _ _ hs => (hf (ha.neg hs)).congr fun _ _ => map_neg _ _)
public def KernelPairOpen (a:Sheets A) (f:∀ p,A p→ B p):Prop :=
  ∀ ⦃U:S.Obj⦄ ⦃s t:S.Fam A U⦄,a.Good s→ a.Good t →
    ∀ ⦃p:S.pt⦄ (x:S.ptOver U p),f p (s p x) = f p (t p x) →
      ∃ (V:S.Obj) (y:S.ptOver V p) (i:V ⟶ U),S.map i p y = x ∧
        ∀ q z,f q (s q (S.map i q z)) = f q (t q (S.map i q z))
theorem Map.kernelPairOpen (hf:a.Map b f):a.KernelPairOpen f :=
  fun _ _ _ hs ht _ x h => b.local_eq (hf hs) (hf ht) x h
public def quotientBasis (a:Sheets A) (f:∀ p,A p→ B p)
    (hf:a.KernelPairOpen f) (hsurj:∀ p,Function.Surjective (f p)) :
    Basis B where
  Basic {U} s:= ∃ t:S.Fam A U,a.Good t ∧ s = fun p x => f p (t p x)
  res:= by
    rintro _ _ i _ ⟨_,ht,rfl⟩
    exact ⟨_,ht.res i,rfl⟩
  exists_basic {p} v:= by
    obtain ⟨w,rfl⟩:= hsurj p v
    obtain ⟨U,x,t,ht,rfl⟩:= a.exists_good w
    exact ⟨U,x,_,⟨_,ht,rfl⟩,rfl⟩
  local_eq:= by rintro _ _ _ ⟨_,hs,rfl⟩ ⟨_,ht,rfl⟩; exact fun x => hf hs ht x
public def quotient (a:Sheets A) (f:∀ p,A p→ B p)
    (hf:a.KernelPairOpen f) (hsurj:∀ p,Function.Surjective (f p)):Sheets B :=
  (a.quotientBasis f hf hsurj).generate
theorem map_quotient (hf:a.KernelPairOpen f) (hsurj:∀ p,Function.Surjective (f p)) :
    a.Map (a.quotient f hf hsurj) f :=
  fun _ _ hs => (a.quotientBasis f hf hsurj).good ⟨_,hs,rfl⟩
theorem quotient_eq_of_map (hf:a.KernelPairOpen f)
    (hsurj:∀ p,Function.Surjective (f p)) (h:a.Map b f) :
    a.quotient f hf hsurj = b :=
  eq_of_le (Map.of_surjective (map_quotient hf hsurj) hsurj h)
end OAT.Sheets
end
end

-- Groups.RationalPoint
section
noncomputable section
namespace OAT.Groups
open Matrix
variable {K:Type} [Field K] [Algebra K ℂ]
theorem isRationalPoint_iff {z:ℂ} :
    IsRationalPoint K z ↔ z ∈ Set.range (algebraMap K ℂ):= by
  constructor
  · intro h
    have:CharZero K:= CharZero.of_module ℂ
    exact (Fields.fixed_iff K z).mp (fun σ => h _ (fixes_algEquiv σ))
  · rintro ⟨x,rfl⟩
    exact isRationalPoint_algebraMap x
theorem isRationalPoint_iff_mem {F:IntermediateField K ℂ} {z:ℂ} :
    IsRationalPoint F z ↔ z ∈ F:= by
  rw [isRationalPoint_iff]
  exact ⟨by rintro ⟨x,rfl⟩; exact x.2,fun h => ⟨⟨_,h⟩,rfl⟩⟩
variable {m n:Type}
theorem isRationalPoint_matrix_iff_range {A:Matrix m n ℂ} :
    IsRationalPoint K A ↔ ∃ A':Matrix m n K,A'.map (algebraMap K ℂ) = A:= by
  rw [isRationalPoint_matrix_iff]
  simp_rw [isRationalPoint_iff,Set.mem_range]
  exact ⟨fun h => by
    choose f hf using h
    exact ⟨of f,Matrix.ext hf⟩,by
    rintro ⟨A',rfl⟩ i j
    exact ⟨_,rfl⟩⟩
theorem isRationalPoint_gl_iff_range [Fintype n] [DecidableEq n] {g:GL n ℂ} :
    IsRationalPoint K g ↔ ∃ g':GL n K,
      GeneralLinearGroup.map (algebraMap K ℂ) g' = g:= by
  rw [isRationalPoint_gl_iff,isRationalPoint_matrix_iff_range]
  constructor
  · rintro ⟨A,hA⟩
    have u:IsUnit A:= by
      rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
      apply ne_zero_of_map (f:= algebraMap K ℂ)
      change (algebraMap K ℂ).mapMatrix A = g.val at hA
      rw [RingHom.map_det,hA]
      exact ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit).ne_zero
    exact ⟨u.unit,Units.ext hA⟩
  · rintro ⟨g',rfl⟩
    exact ⟨g'.val,rfl⟩
namespace IsRationalPoint
variable [Fintype n] [Fintype m] {A:Matrix m n ℂ}
theorem exists_leftInverse [DecidableEq n]
    (h:IsRationalPoint K A) (hA:Function.Injective A.mulVec) :
    ∃ B:Matrix n m ℂ,IsRationalPoint K B ∧ B * A = 1:= by
  classical
  obtain ⟨A,rfl⟩:= isRationalPoint_matrix_iff_range.mp h
  have hi:Function.Injective (toLin' A):= by
    intro v w hvw
    have e:algebraMap K ℂ ∘ v = algebraMap K ℂ ∘ w:= by
      apply hA
      funext i
      change A *ᵥ v = A *ᵥ w at hvw
      rw [← RingHom.map_mulVec,← RingHom.map_mulVec,hvw]
    exact funext fun i => (algebraMap K ℂ).injective (congrFun e i)
  obtain ⟨f,hf⟩:= LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨B,rfl⟩:= toLin'.surjective f
  have he:B * A = 1:= toLin'.injective (by rw [toLin'_mul,hf,toLin'_one])
  refine ⟨B.map (algebraMap K ℂ),isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩,?_⟩
  rw [← Matrix.map_mul,he,Matrix.map_one] <;> simp
theorem exists_rightInverse [DecidableEq m]
    (h:IsRationalPoint K A) (hA:Function.Surjective A.mulVec) :
    ∃ B:Matrix n m ℂ,IsRationalPoint K B ∧ A * B = 1:= by
  have h':IsRationalPoint K Aᵀ :=
    isRationalPoint_matrix_iff.mpr fun _ _ => isRationalPoint_matrix_iff.mp h _ _
  have ht:Function.Injective Aᵀ.mulVec:= by
    obtain ⟨B,hB⟩:= mulVec_surjective_iff_exists_right_inverse.mp hA
    intro x y hxy
    have h:= congr_arg Bᵀ.mulVec hxy
    rwa [mulVec_mulVec,mulVec_mulVec,← transpose_mul,hB,transpose_one,
      one_mulVec,one_mulVec] at h
  obtain ⟨B,hB,e⟩:= h'.exists_leftInverse ht
  exact ⟨Bᵀ,isRationalPoint_matrix_iff.mpr fun _ _ =>
    isRationalPoint_matrix_iff.mp hB _ _,by simpa using congr_arg transpose e⟩
end IsRationalPoint
end OAT.Groups
end
end

-- Drive.Operations
section
section
noncomputable section
namespace OAT.Drive
open Matrix Groups
variable {Q:Prop} {K L:IntermediateField ℚ ℂ} {ι J:Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
variable {δ:ι→ Type} [∀ i,DecidableEq (δ i)] [∀ i,Fintype (δ i)]
public instance [IsEmpty ι]:Subsingleton (Vertex K ι) :=
  ⟨fun _ _ => Vertex.ext (Subsingleton.elim ..) (MonoidHom.ext fun _ => Subsingleton.elim ..)⟩
lemma Vertex.continuous_galMod (V:Vertex K ι) (hv:Continuous V.gal) (n:ℕ) [NeZero n] :
    Continuous (V.galMod n) :=
  (ZHat.continuous_mod n).generalLinearGroup_map.comp hv
public def Vertex.baseChange (V:Vertex K ι) (h:K ≤ L):Vertex L ι where
  P:= V.P
  gal:= V.gal.comp (Subgroup.inclusion (GK_antitone h))
@[simp]
lemma Vertex.baseChange_P (V:Vertex K ι) (h:K ≤ L) :
    (V.baseChange h).P = V.P:= rfl
@[simp]
lemma Vertex.baseChange_gal (V:Vertex K ι) (h:K ≤ L) (σ:GK L) :
    (V.baseChange h).gal σ = V.gal (Subgroup.inclusion (GK_antitone h) σ):= rfl
lemma Vertex.continuous_gal_baseChange {V:Vertex K ι} (hv:Continuous V.gal) (h:K ≤ L) :
    Continuous (V.baseChange h).gal :=
  hv.comp (continuous_subtype_val.subtype_mk _)
public def Deck.baseChange {n:ℕ} (D:Deck K ι n) (h:K ≤ L):Deck L ι n :=
  { D with gal:= D.gal.comp (Subgroup.inclusion (GK_antitone h)) }
lemma Vertex.HasDecks.baseChange {V:Vertex K ι} {k c:ℕ}
    (hv:V.HasDecks Q k c) (h:K ≤ L) :
    (V.baseChange h).HasDecks Q k c:= by
  intro n A _ hn hA
  obtain ⟨D,hd⟩:= hv hn hA
  refine ⟨D.baseChange h,{
    quant:= hd.quant
    card:= hd.card
    small:= hd.small
    frame_gal:= fun σ => hd.frame_gal (Subgroup.inclusion (GK_antitone h) σ)
    frame_move:= hd.frame_move
    move_add:= hd.move_add
    gate:= ?_
  }⟩
  intro J _ _ d m ρ hd' hm ht hρ
  obtain ⟨G⟩:= hd.gate hd' hm ht hρ
  exact ⟨{ G with invariant:= fun a σ => G.invariant a (Subgroup.inclusion (GK_antitone h) σ) }⟩
lemma Vertex.Ready.baseChange {V:Vertex K ι} (hv:V.Ready Q) (h:K ≤ L) :
    (V.baseChange h).Ready Q:= by
  intro k
  obtain ⟨c,hc,hv'⟩:= hv k
  exact ⟨c,hc,hv'.baseChange h⟩
namespace Vertex
public def unit (K:IntermediateField ℚ ℂ) (ι:Type) [DecidableEq ι] [Fintype ι] :
    Vertex K ι where
  P:= 1
  gal:= 1
@[simp] lemma unit_P:(unit K ι).P = 1:= rfl
@[simp] lemma unit_gal (σ:GK K):(unit K ι).gal σ = 1:= rfl
public def reindex (V:Vertex K ι) (e:ι ≃ J):Vertex K J where
  P:= glReindex e V.P
  gal:= (glReindex e).toMonoidHom.comp V.gal
public def sum (V:Vertex K ι) (W:Vertex K J):Vertex K (ι ⊕ J) where
  P:= glSum (V.P,W.P)
  gal:= glSum.comp (V.gal.prod W.gal)
public def sigma (V:∀ i,Vertex K (δ i)):Vertex K (Σ i,δ i) where
  P:= glBlock fun i => (V i).P
  gal:= glBlock.comp (MonoidHom.pi fun i => (V i).gal)
public def copies (J:Type) [DecidableEq J] [Fintype J] (V:Vertex K ι):Vertex K (J × ι) where
  P:= glCopies J V.P
  gal:= (glCopies J).comp V.gal
section
variable (V:Vertex K ι) (W:Vertex K J)
@[simp] lemma sum_P :
    (V.sum W).P = glSum (V.P,W.P):= rfl
@[simp] lemma sum_gal (σ:GK K) :
    (V.sum W).gal σ = glSum (V.gal σ,W.gal σ):= rfl
@[simp] lemma sum_galMod (n:ℕ) [NeZero n] (σ:GK K) :
    (V.sum W).galMod n σ = glSum (V.galMod n σ,W.galMod n σ) :=
  map_glSum _ _ _
end
section
variable (V:∀ i,Vertex K (δ i))
@[simp] lemma sigma_P :
    (sigma V).P = glBlock (fun i => (V i).P):= rfl
@[simp] lemma sigma_gal (σ:GK K) :
    (sigma V).gal σ = glBlock (fun i => (V i).gal σ):= rfl
@[simp] lemma sigma_galMod (n:ℕ) [NeZero n] (σ:GK K) :
    (sigma V).galMod n σ = glBlock (fun i => (V i).galMod n σ) :=
  map_glBlock _ _
end
section
variable (V:Vertex K ι)
@[simp] lemma copies_P :
    (V.copies J).P = glCopies J (V.P):= rfl
@[simp] lemma copies_gal (σ:GK K) :
    (V.copies J).gal σ = glCopies J (V.gal σ):= rfl
@[simp] lemma copies_galMod (n:ℕ) [NeZero n] (σ:GK K) :
    (V.copies J).galMod n σ = glCopies J (V.galMod n σ) :=
  map_glCopies _ _ _
end
section
variable (V:Vertex K ι) (e:ι ≃ J)
@[simp] lemma reindex_P :
    (V.reindex e).P = glReindex e (V.P):= rfl
@[simp] lemma reindex_gal (σ:GK K) :
    (V.reindex e).gal σ = glReindex e (V.gal σ):= rfl
@[simp] lemma reindex_galMod (n:ℕ) [NeZero n] (σ:GK K) :
    (V.reindex e).galMod n σ = glReindex e (V.galMod n σ) :=
  rfl
end
lemma continuous_gal_reindex {V:Vertex K ι} (hv:Continuous V.gal) (e:ι ≃ J) :
    Continuous (V.reindex e).gal :=
  (continuous_glReindex e).comp hv
lemma continuous_gal_sum {V:Vertex K ι} {W:Vertex K J}
    (hv:Continuous V.gal) (hw:Continuous W.gal) :
    Continuous (V.sum W).gal :=
  continuous_glSum.comp (hv.prodMk hw)
lemma continuous_gal_sigma {V:∀ i,Vertex K (δ i)} (hv:∀ i,Continuous (V i).gal) :
    Continuous (sigma V).gal :=
  continuous_glBlock.comp (continuous_pi hv)
lemma continuous_gal_copies {V:Vertex K ι} (hv:Continuous V.gal) :
    Continuous (V.copies J).gal :=
  (continuous_glCopies J).comp hv
lemma sigma_split (V:∀ i,Vertex K (δ i)) (i:ι) :
    (sigma V).reindex (blockSplit δ i) =
      (V i).sum (sigma (fun j:{j // j ≠ i} => V j)) :=
  Vertex.ext (glBlock_split _ _) (MonoidHom.ext fun _ => glBlock_split _ _)
lemma copies_eq_sigma (V:Vertex K ι) :
    V.copies J = (sigma fun _:J => V).reindex (Equiv.sigmaEquivProd J ι) :=
  Vertex.ext (glCopies_eq_block _ _) (MonoidHom.ext fun _ => glCopies_eq_block _ _)
@[simp]
lemma reindex_symm_reindex (V:Vertex K ι) (e:ι ≃ J) :
    (V.reindex e).reindex e.symm = V :=
  Vertex.ext ((glReindex _).symm_apply_apply _) (MonoidHom.ext fun _ => (glReindex _).symm_apply_apply _)
end Vertex
public class Closure:Prop where
  empty {Q:Prop} {K:IntermediateField ℚ ℂ} {ι:Type} [DecidableEq ι] [Fintype ι]
      [IsEmpty ι] (V:Vertex K ι):V.Ready Q
  sum {Q:Prop} {K:IntermediateField ℚ ℂ} {ι J:Type}
      [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
      {V:Vertex K ι} {W:Vertex K J} :
      V.Ready Q→ W.Ready Q→ (V.sum W).Ready Q
  reindex {Q:Prop} {K:IntermediateField ℚ ℂ} {ι J:Type}
      [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
      {V:Vertex K ι} :
      V.Ready Q→ ∀ e:ι ≃ J,(V.reindex e).Ready Q
namespace Vertex.Ready
variable [Closure]
lemma sum {V:Vertex K ι} {W:Vertex K J} (hv:V.Ready Q) (hw:W.Ready Q) :
    (V.sum W).Ready Q:= Closure.sum hv hw
lemma reindex {V:Vertex K ι} (hv:V.Ready Q) (e:ι ≃ J) :
    (V.reindex e).Ready Q:= Closure.reindex hv e
lemma sigma {V:∀ i,Vertex K (δ i)} (hv:∀ i,(V i).Ready Q) :
    (Vertex.sigma V).Ready Q:= by
  induction h:Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι
    · exact Closure.empty _
    · obtain ⟨i⟩:= ‹Nonempty ι›
      rw [← Vertex.reindex_symm_reindex (Vertex.sigma V) (blockSplit δ i),Vertex.sigma_split]
      apply reindex
      apply sum (hv i)
      refine ih _ ?_ (fun j => hv j) rfl
      rw [← h]
      exact Fintype.card_subtype_lt (x:= i) (by simp)
variable (J) in
lemma copies {V:Vertex K ι} (hv:V.Ready Q) :
    (V.copies J).Ready Q:= by
  rw [Vertex.copies_eq_sigma]
  exact reindex (sigma (fun _ => hv)) _
end Vertex.Ready
end OAT.Drive
end
end
end

-- Curves.Paths.Covering
section
section
noncomputable section
namespace OAT.Curves
open Set Function Topology
namespace πpath
variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y] {x y:X}
theorem map_congr (p:πpath x y) {f g:C(X,Y)} (h:∀ a,f a = g a) :
    p.map f = (p.map g).cast (h x) (h y):= by
  have:= ContinuousMap.ext h
  subst f
  simp
end πpath
public abbrev Pfiber {E X:Type*} (f:E→ X) (x:X):= ↥(f ⁻¹' {x})
namespace PathAction
variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {x y z:X}
  {F:X→ Type*} {G:X→ Type*} {H:X→ Type*} (T:PathAction F) (S:PathAction G)
public def Map (g:∀ x,F x→ G x):Prop :=
  ∀ ⦃x y⦄ (p:πpath x y) (a:F x),S.act p (g x a) = g y (T.act p a)
public structure Iso where
  e (x:X):F x ≃ G x
  commutes {x y:X} (p:πpath x y) (a:F x):S.act p (e x a) = e y (T.act p a)
theorem _root_.OAT.Curves.PathAction.Iso.ext.{_su0,_su1,_su2} {X:Type _su0} {inst:TopologicalSpace.{_su0} X} {F:X→ Type _su1} {G:X→ Type _su2} {T:OAT.Curves.PathAction.{_su0,_su1} F} {S:OAT.Curves.PathAction.{_su0,_su2} G} {x y:OAT.Curves.PathAction.Iso.{_su0,_su1,_su2} T S}:Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAT.Curves.PathAction.Iso.e.{_su0,_su1,_su2} x) (OAT.Curves.PathAction.Iso.e.{_su0,_su1,_su2} y)→ Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} x y:= by cases x; cases y; intros; simp_all
theorem _root_.OAT.Curves.PathAction.Iso.ext_iff.{_su0,_su1,_su2} {X:Type _su0} {inst:TopologicalSpace.{_su0} X} {F:X→ Type _su1} {G:X→ Type _su2} {T:OAT.Curves.PathAction.{_su0,_su1} F} {S:OAT.Curves.PathAction.{_su0,_su2} G} {x y:OAT.Curves.PathAction.Iso.{_su0,_su1,_su2} T S}:Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} x y ↔ Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAT.Curves.PathAction.Iso.e.{_su0,_su1,_su2} x) (OAT.Curves.PathAction.Iso.e.{_su0,_su1,_su2} y):= by cases x; cases y; simp
namespace Iso
variable {T S} {R:PathAction H}
public def refl (T:PathAction F):Iso T T where
  e _:= .refl _
  commutes _ _:= rfl
public def symm (i:Iso T S):Iso S T where
  e x:= (i.e x).symm
  commutes {x y} p a:= (i.e y).injective (by rw [← i.commutes]; simp)
public def trans (i:Iso T S) (j:Iso S R):Iso T R where
  e x:= (i.e x).trans (j.e x)
  commutes p a:= (j.commutes p _).trans (congrArg _ (i.commutes p a))
@[simp] theorem symm_e (i:Iso T S) (x):i.symm.e x = (i.e x).symm:= rfl
@[simp] theorem trans_e (i:Iso T S) (j:Iso S R) (x) :
    (i.trans j).e x = (i.e x).trans (j.e x):= rfl
end Iso
public def rename (e:∀ x,F x ≃ G x):PathAction G where
  act {x y} p:= (e x).symm.trans ((T.act p).trans (e y))
  act_trans:= by simp
public def renameIso (e:∀ x,F x ≃ G x):Iso T (T.rename e) where
  e:= e
  commutes p a:= by simp [rename]
public def pull (f:C(Y,X)):PathAction (fun y => F (f y)) where
  act p:= T.act (p.map f)
  act_trans:= by simp
section
variable [PathConnectedSpace X]
theorem map_of_loops (k:F x→ G x)
    (hk:∀ (p:πpath x x) a,S.act p (k a) = k (T.act p a)) :
    ∃! f,Map T S f ∧ f x = k:= by
  let p (y:X):= ProPath.route (PathConnectedSpace.joined x y)
  let f y a:= S.act (p y) (k (T.act (p y).symm a))
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro y z q a
    apply (S.act (p z).symm).injective
    unfold f
    rw [← act_trans,← act_trans,hk]
    simp
  · simp [f,p]
  · rintro g ⟨hg,h⟩
    funext y a
    unfold f
    rw [← h,hg]
    simp
public def isoOfLoops (e:F x ≃ G x)
    (he:∀ (p:πpath x x) a,S.act p (e a) = e (T.act p a)) :
    {i:Iso T S // i.e x = e} :=
  let f:= (map_of_loops T S e he).exists.choose
  have hf:Map T S f ∧ f x = e:= (map_of_loops T S e he).exists.choose_spec
  have hb y:Bijective (f y):= by
    let p:= ProPath.route (PathConnectedSpace.joined x y)
    have:f y = S.act p ∘ e ∘ T.act p.symm:= by
      funext a; rw [Function.comp_apply,Function.comp_apply,← hf.2,hf.1]; simp
    rw [this]
    exact (S.act p).bijective.comp (e.bijective.comp (T.act p.symm).bijective)
  ⟨⟨fun y => Equiv.ofBijective _ (hb y),fun p a => hf.1 p a⟩,Equiv.ext (congrFun hf.2)⟩
end
end PathAction
namespace Covering
variable {E D X Y:Type*}
  [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y]
  {p:E→ X} (hp:IsCoveringMap p) {x y:X}
public def action:PathAction (Pfiber p) :=
  PathAction.ofFunctor hp.monodromyFunctor
@[simp] theorem act (γ:πpath x y) (a:Pfiber p x) :
    (action hp).act γ a = hp.monodromy γ a:= rfl
theorem monodromy_eq_iff (γ:πpath x y) (a:Pfiber p x) (b:Pfiber p y) :
    hp.monodromy γ a = b ↔
      ∃ Γ:πpath a.val b.val,
        Γ.map ⟨p,hp.continuous⟩ = γ.cast a.property b.property:= by
  refine ⟨?_,fun ⟨Γ,h⟩ => hp.monodromy_eq_of_map_eq Γ h⟩
  rintro rfl
  exact ⟨_,hp.map_liftPathQuotient ..⟩
theorem monodromy_lift (f:C(Y,X)) (g:Y→ E) (hc:Continuous g)
    (h:∀ y,p (g y) = f y) {u v:Y} (γ:πpath u v) :
    hp.monodromy (γ.map f) ⟨g u,h u⟩ = ⟨g v,h v⟩:= by
  exact hp.monodromy_eq_of_map_eq (γ.map ⟨g,hc⟩)
    (Path.Homotopic.Quotient.map_comp.symm.trans (πpath.map_congr _ h))
theorem continuous_lift_iff [LocallyPathConnectedSpace Y]
    (f:C(Y,X)) (g:Y→ E) (h:∀ y,p (g y) = f y) :
    Continuous g ↔ ∀ ⦃u v:Y⦄ (γ:πpath u v),
      hp.monodromy (γ.map f) ⟨g u,h u⟩ = ⟨g v,h v⟩:= by
  refine ⟨fun hc _ _ => monodromy_lift hp f g hc h,fun hg =>
    continuous_iff_continuousAt.mpr fun u => ?_⟩
  obtain ⟨e,hu,rfl⟩:= hp.isLocalHomeomorph (g u)
  obtain ⟨s,⟨hs,hc⟩,hsub⟩:= (LocallyPathConnectedSpace.path_connected_basis u).mem_iff.mp
    ((e.open_target.preimage f.continuous).mem_nhds (show f u ∈ _ from h u ▸ e.map_source hu))
  have:PathConnectedSpace s:= isPathConnected_iff_pathConnectedSpace.mp hc
  let i:C(s,Y):= ⟨_,continuous_subtype_val⟩
  let a:s:= ⟨u,mem_of_mem_nhds hs⟩
  let k:= e.symm ∘ f
  have hk:ContinuousOn k s:= e.continuousOn_symm.comp f.continuous.continuousOn hsub
  have hk' (v:s):e (k v) = (f.comp i) v:= e.right_inv (hsub v.property)
  have he:(⟨k a,hk' a⟩:Pfiber e ((f.comp i) a)) = ⟨g a,h a⟩:= by
    exact Subtype.ext (show e.symm (f u) = g u by rw [← h,e.left_inv hu])
  refine (hk.congr ?_).continuousAt hs
  intro v hv
  let γ:= ProPath.route (PathConnectedSpace.joined a ⟨v,hv⟩)
  have hl:= monodromy_lift hp _ _ hk.domRestrict hk' γ
  erw [he,Path.Homotopic.Quotient.map_comp] at hl
  exact congrArg Subtype.val ((hg (γ.map i)).symm.trans hl)
theorem locallyPath_of_localHomeomorph [LocallyPathConnectedSpace X]
    (hl:IsLocalHomeomorph p):LocallyPathConnectedSpace E:= by
  refine ⟨fun a => ⟨fun s => ⟨fun hs => ?_,
    fun ⟨_,⟨ht,_⟩,h⟩ => Filter.mem_of_superset ht h⟩⟩⟩
  obtain ⟨e,ha,rfl⟩:= hl a
  have hmap:= e.symm.map_nhds_eq (e.map_source ha)
  rw [e.left_inv ha] at hmap
  rw [← hmap,Filter.mem_map] at hs
  obtain ⟨t,⟨ht,hc⟩,hsub⟩:= (LocallyPathConnectedSpace.path_connected_basis _).mem_iff.mp
    (Filter.inter_mem hs (e.open_target.mem_nhds (e.map_source ha)))
  refine ⟨e.symm '' t,⟨?_,hc.image' (e.continuousOn_symm.mono (subset_inter_iff.mp hsub).2)⟩,
    image_subset_iff.mpr (subset_inter_iff.mp hsub).1⟩
  rw [← hmap]
  exact Filter.image_mem_map ht
include hp in
theorem locallyPath [LocallyPathConnectedSpace X]:LocallyPathConnectedSpace E :=
  locallyPath_of_localHomeomorph hp.isLocalHomeomorph
section
variable {q:D→ Y} (hq:IsCoveringMap q)
public def fiberMap {f:X→ Y} {g:E→ D} (h:∀ a,q (g a) = f (p a))
    (x:X) (a:Pfiber p x):Pfiber q (f x) :=
  ⟨g a,(h _).trans (congrArg f a.property)⟩
theorem monodromy_natural (f:C(X,Y)) {g:E→ D} (hc:Continuous g)
    (h:∀ a,q (g a) = f (p a))
    (γ:πpath x y) (a:Pfiber p x) :
    hq.monodromy (γ.map f) (fiberMap h x a) =
      fiberMap h y (hp.monodromy γ a):= by
  let Γ:= hp.liftPathQuotient γ a
  apply hq.monodromy_eq_of_map_eq (Γ.map ⟨g,hc⟩)
  erw [← Path.Homotopic.Quotient.map_comp,πpath.map_congr Γ
    (f:= (ContinuousMap.mk q hq.continuous).comp ⟨g,hc⟩)
    (g:= f.comp ⟨p,hp.continuous⟩) h,Path.Homotopic.Quotient.map_comp,
    hp.map_liftPathQuotient γ a]
  erw [Path.Homotopic.Quotient.map_cast,Path.Homotopic.Quotient.cast_cast]
  rfl
theorem map_fiberMap (f:C(X,Y)) {g:E→ D} (hc:Continuous g)
    (h:∀ a,q (g a) = f (p a)) :
    (action hp).Map ((action hq).pull f) (fiberMap h) :=
  fun _ _ => monodromy_natural hp hq f hc h
public def total {f:X→ Y} (g:∀ x,Pfiber p x→ Pfiber q (f x)) (a:E):D :=
  g (p a) ⟨a,rfl⟩
omit [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y] in
theorem total_proj {f:X→ Y} (g:∀ x,Pfiber p x→ Pfiber q (f x))
    (a:E):q (total g a) = f (p a) :=
  (g (p a) ⟨a,rfl⟩).property
omit [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y] in
theorem total_apply {f:X→ Y} (g:∀ x,Pfiber p x→ Pfiber q (f x))
    (a:Pfiber p x):total g a = (g x a).val:= by
  obtain ⟨a,ha⟩:= a
  change p a = x at ha
  subst x
  rfl
theorem continuous_total [LocallyPathConnectedSpace X]
    (f:C(X,Y)) (g:∀ x,Pfiber p x→ Pfiber q (f x))
    (h:(action hp).Map ((action hq).pull f) g) :
    Continuous (total g):= by
  have:= locallyPath hp
  refine (continuous_lift_iff hq (f.comp ⟨p,hp.continuous⟩) _ (total_proj g)).mpr
    (fun {a b} Γ => ?_)
  rw [Path.Homotopic.Quotient.map_comp]
  exact (h _ ⟨a,rfl⟩).trans (congrArg _ (hp.monodromy_map Γ))
end
section
variable {q:D→ X} (hq:IsCoveringMap q)
public def fiberOver {g:E→ D} (h:∀ a,q (g a) = p a)
    (x:X):Pfiber p x→ Pfiber q x :=
  fiberMap (f:= id) h x
theorem map_fiberOver {g:E→ D} (hc:Continuous g)
    (h:∀ a,q (g a) = p a) :
    (action hp).Map (action hq) (fiberOver h):= by
  intro x y γ a
  have:= monodromy_natural hp hq (.id X) hc h γ a
  rw [πpath.map_id] at this
  exact this
public def isoFiberOver (g:E ≃ₜ D) (h:∀ a,q (g a) = p a) :
    (action hp).Iso (action hq) where
  e x:= g.toEquiv.subtypeEquiv (fun a => by simp [h])
  commutes γ a:= map_fiberOver hp hq g.continuous h γ a
variable [LocallyPathConnectedSpace X]
theorem exists_continuous (g:∀ x,Pfiber p x→ Pfiber q x)
    (h:(action hp).Map (action hq) g) :
    ∃ f:E→ D,Continuous f ∧ (∀ a,q (f a) = p a) ∧
      ∀ x (a:Pfiber p x),f a = (g x a).val:= by
  refine ⟨total (f:= id) g,continuous_total hp hq (.id X) g ?_,
    total_proj (f:= id) g,fun _ => total_apply (f:= id) g⟩
  intro x y γ a
  change (action hq).act (γ.map (.id X)) _ = _
  rw [πpath.map_id]
  exact h γ a
theorem exists_homeo (i:(action hp).Iso (action hq)) :
    ∃ f:E ≃ₜ D,(∀ a,q (f a) = p a) ∧
      ∀ x (a:Pfiber p x),f a = (i.e x a).val:= by
  obtain ⟨f,cf,hf,ef⟩:= exists_continuous hp hq (fun x => i.e x) (fun _ _ => i.commutes)
  obtain ⟨g,cg,_,eg⟩:= exists_continuous hq hp (fun x => i.symm.e x)
    (fun _ _ => i.symm.commutes)
  refine ⟨⟨⟨f,g,?_,?_⟩,cf,cg⟩,hf,ef⟩
  · intro a
    rw [show f a = _ from ef (p a) ⟨a,rfl⟩,eg]
    simp
  · intro b
    rw [show g b = _ from eg (q b) ⟨b,rfl⟩,ef]
    simp
theorem exists_continuous_loops [PathConnectedSpace X]
    (k:Pfiber p x→ Pfiber q x)
    (hk:∀ (γ:πpath x x) a,hq.monodromy γ (k a) = k (hp.monodromy γ a)) :
    ∃ f:E→ D,Continuous f ∧ (∀ a,q (f a) = p a) ∧
      ∀ a:Pfiber p x,f a = (k a).val:= by
  obtain ⟨g,⟨hg,rfl⟩,_⟩:= PathAction.map_of_loops (action hp) (action hq) k hk
  obtain ⟨f,cf,hf,ef⟩:= exists_continuous hp hq g hg
  exact ⟨f,cf,hf,ef x⟩
theorem exists_homeo_loops [PathConnectedSpace X]
    (e:Pfiber p x ≃ Pfiber q x)
    (he:∀ (γ:πpath x x) a,hq.monodromy γ (e a) = e (hp.monodromy γ a)) :
    ∃ f:E ≃ₜ D,(∀ a,q (f a) = p a) ∧ ∀ a:Pfiber p x,f a = (e a).val:= by
  obtain ⟨i,rfl⟩:= PathAction.isoOfLoops (action hp) (action hq) e he
  obtain ⟨f,hf,ef⟩:= exists_homeo hp hq i
  exact ⟨f,hf,ef x⟩
end
theorem exists_monodromy_eq (a:Pfiber p x) (b:Pfiber p y) :
    (∃ γ,hp.monodromy γ a = b) ↔ Joined a.val b.val:= by
  simp only [monodromy_eq_iff]
  constructor
  · rintro ⟨γ,Γ,_⟩
    exact ProPath.joined_path Γ
  · intro h
    let Γ:= ProPath.route h
    refine ⟨(Γ.map ⟨p,hp.continuous⟩).cast a.property.symm b.property.symm,Γ,?_⟩
    erw [Path.Homotopic.Quotient.cast_cast,Path.Homotopic.Quotient.cast_rfl_rfl]
theorem connected_iff [LocallyPathConnectedSpace X] :
    ConnectedSpace E ↔ (∃ x,Nonempty (Pfiber p x)) ∧
      ∀ (x y:X) (a:Pfiber p x) (b:Pfiber p y),∃ γ,hp.monodromy γ a = b:= by
  have:= locallyPath hp
  simp only [exists_monodromy_eq]
  constructor
  · intro h
    have:PathConnectedSpace E:= .of_locallyPathConnectedSpace
    obtain ⟨a⟩:= h.toNonempty
    exact ⟨⟨_,⟨⟨a,rfl⟩⟩⟩,fun _ _ _ _ => PathConnectedSpace.joined _ _⟩
  · rintro ⟨⟨x,⟨a⟩⟩,h⟩
    have:PathConnectedSpace E:= ⟨⟨a⟩,fun b c => h _ _ ⟨b,rfl⟩ ⟨c,rfl⟩⟩
    infer_instance
end Covering
universe u
variable {E D X Y:Type u}
  [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y]
  {x y:X}
namespace PathAction
variable {F:X→ Type u} {G:Y→ Type u}
  {T:PathAction F} {S:PathAction G}
theorem Map.proAct_pull {f:C(X,Y)} {g:∀ x,F x→ G (f x)}
    (h:T.Map (S.pull f) g) [Finite (F x)] [Finite (G (f x))]
    (p:ProPath x y) (a:F x) :
    S.proAct (p.map f) (g x a) = g y (T.proAct p a):= by
  induction p using ProPath.induction
  · let:TopologicalSpace (G (f y)):= ⊥
    have:DiscreteTopology (G (f y)):= ⟨rfl⟩
    exact isClosed_eq ((S.lc _).continuous.comp (ProPath.continuous_map f))
      ((T.lc a).comp (g y)).continuous
  · rw [ProPath.map_of,proAct_of,proAct_of]
    exact h _ _
variable {H:X→ Type u} {R:PathAction H} [Finite (F x)] [Finite (H x)]
theorem Map.proAct {g:∀ x,F x→ H x} (h:T.Map R g)
    (p:ProPath x y) (a:F x) :
    R.proAct p (g x a) = g y (T.proAct p a):= by
  induction p using ProPath.induction
  · let:TopologicalSpace (H y):= ⊥
    have:DiscreteTopology (H y):= ⟨rfl⟩
    exact isClosed_eq (R.lc _).continuous ((T.lc a).comp (g y)).continuous
  · rw [proAct_of,proAct_of]
    exact h _ _
theorem Iso.proAct (i:Iso T R) (p:ProPath x y) (a:F x) :
    R.proAct p (i.e x a) = i.e y (T.proAct p a) :=
  Map.proAct (g:= fun x => i.e x) (fun _ _ => i.commutes) p a
end PathAction
namespace Covering
variable {p:E→ X} (hp:IsCoveringMap p)
theorem proAct_eq_iff [Finite (Pfiber p x)] (γ:ProPath x y)
    (a:Pfiber p x) (b:Pfiber p y) :
    (action hp).proAct γ a = b ↔
      ∃ Γ:ProPath a.val b.val,
        Γ.map ⟨p,hp.continuous⟩ = γ.cast a.property b.property:= by
  constructor
  · induction γ using ProPath.induction
    · erw [show {γ | (action hp).proAct γ a = b→ _} =
          {γ | (action hp).proAct γ a ≠ b} ∪
          {γ | γ.cast a.property b.property ∈
            Set.range (ProPath.map ⟨p,hp.continuous⟩)} from
            Set.ext fun _ => imp_iff_not_or]
      exact ((action hp).lc a {b}).isClosed_compl.union
        ((isCompact_range (ProPath.continuous_map _)).isClosed.preimage (ProPath.continuous_cast _ _))
    · intro h
      rw [PathAction.proAct_of,act,monodromy_eq_iff] at h
      obtain ⟨Γ,h⟩:= h
      refine ⟨.of Γ,?_⟩
      rw [ProPath.map_of,h]
      erw [ProPath.of_cast]
  · rintro ⟨Γ,h⟩
    have hγ:γ = (Γ.map ⟨p,hp.continuous⟩).cast a.property.symm b.property.symm:= by
      rw [h]
      erw [ProPath.cast_cast,ProPath.cast_rfl]
    suffices hLift:∀ Δ:ProPath a.val b.val,
        (action hp).proAct ((Δ.map ⟨p,hp.continuous⟩).cast a.property.symm b.property.symm) a = b by
      rw [hγ]
      exact hLift Γ
    clear h hγ Γ γ
    intro Γ
    induction Γ using ProPath.induction
    · exact (((action hp).lc a).comp_continuous
        ((ProPath.continuous_cast a.property.symm b.property.symm).comp
          (ProPath.continuous_map (x:= a.val) (y:= b.val) ⟨p,hp.continuous⟩))).isClosed_fiber b
    · rw [ProPath.map_of,← ProPath.of_cast,PathAction.proAct_of,act,monodromy_eq_iff]
      rename_i Γ
      refine ⟨Γ,?_⟩
      erw [Path.Homotopic.Quotient.cast_cast,Path.Homotopic.Quotient.cast_rfl_rfl]
section
variable {F:E→ Type u} (T:PathAction F)
public abbrev IndFiber (p:E→ X) (F:E→ Type u) (x:X):= Σ a:Pfiber p x,F a
public def indMap (γ:πpath x y) (b:IndFiber p F x):IndFiber p F y :=
  ⟨hp.monodromy γ b.1,T.act (hp.liftPathQuotient γ b.1) b.2⟩
theorem indMap_eq {γ:πpath x y} {a:Pfiber p x} {b:Pfiber p y}
    (Γ:πpath a.val b.val)
    (h:Γ.map ⟨p,hp.continuous⟩ = γ.cast a.property b.property)
    (i:F a):indMap hp T γ ⟨a,i⟩ = ⟨b,T.act Γ i⟩:= by
  have:= hp.monodromy_eq_of_map_eq Γ h
  subst b
  have h':Γ = hp.liftPathQuotient γ a :=
    hp.injective_path_homotopic_map _ _ (h.trans (hp.map_liftPathQuotient ..).symm)
  subst Γ
  rfl
@[simp] theorem indMap_refl (b:IndFiber p F x) :
    indMap hp T (.refl x) b = b:= by
  obtain ⟨⟨a,h⟩,i⟩:= b
  change p a = x at h
  subst x
  simpa using indMap_eq hp T (a:= ⟨a,rfl⟩) (b:= ⟨a,rfl⟩)
    (γ:= .refl _) (.refl a) rfl i
theorem indMap_trans {z:X} (γ:πpath x y) (δ:πpath y z) (b:IndFiber p F x) :
    indMap hp T (γ.trans δ) b = indMap hp T δ (indMap hp T γ b):= by
  obtain ⟨a,i⟩:= b
  rw [indMap_eq hp T
    ((hp.liftPathQuotient γ a).trans (hp.liftPathQuotient δ (hp.monodromy γ a))) _ i,
    T.act_trans]
  · rfl
  · rw [πpath.map_trans,hp.map_liftPathQuotient,hp.map_liftPathQuotient]
    erw [← πpath.cast_trans]
public def induced:PathAction (IndFiber p F) where
  act γ :=
    { toFun:= indMap hp T γ
      invFun:= indMap hp T γ.symm
      left_inv _:= by simp [← indMap_trans]
      right_inv _:= by simp [← indMap_trans] }
  act_trans:= indMap_trans hp T
theorem map_induced:T.Map ((induced hp T).pull ⟨p,hp.continuous⟩)
    (fun a i => ⟨⟨a,rfl⟩,i⟩) :=
  fun a b γ => indMap_eq hp T (γ:= γ.map ⟨p,hp.continuous⟩) (a:= ⟨a,rfl⟩) (b:= ⟨b,rfl⟩) γ (by simp)
theorem proAct_induced {a b:E} [Finite (Pfiber p (p a))] [∀ a,Finite (F a)]
    (Γ:ProPath a b) (i:F a) :
    (induced hp T).proAct (Γ.map ⟨p,hp.continuous⟩) ⟨⟨a,rfl⟩,i⟩ =
      ⟨⟨b,rfl⟩,T.proAct Γ i⟩ :=
  (map_induced hp T).proAct_pull _ _
end
theorem proMap_injective (a b:E) [Finite (Pfiber p (p a))] :
    Injective (ProPath.map ⟨p,hp.continuous⟩:ProPath a b→ _):= by
  intro γ δ h
  apply ProPath.ext
  intro A hA T i
  have e:= proAct_induced hp T γ i
  rw [h,proAct_induced] at e
  exact congrArg (fun b:IndFiber p (fun _ => A) (p b) => b.2) e.symm
theorem proAct_eq_iff_unique [Finite (Pfiber p x)] (γ:ProPath x y)
    (a:Pfiber p x) (b:Pfiber p y) :
    (action hp).proAct γ a = b ↔
      ∃! Γ:ProPath a.val b.val,
        Γ.map ⟨p,hp.continuous⟩ = γ.cast a.property b.property:= by
  have:Finite (Pfiber p (p a)):= by rw [show p a = x from a.property]; infer_instance
  rw [proAct_eq_iff]
  exact ⟨fun ⟨Γ,h⟩ => ⟨Γ,h,fun _ h' => proMap_injective hp _ _ (h'.trans h.symm)⟩,
    ExistsUnique.exists⟩
include hp in
theorem t2Space [T2Space X]:T2Space E:= by
  constructor
  intro a b h
  by_cases he:p a = p b
  · exact hp.isSeparatedMap a b he h
  obtain ⟨s,t,hs,ht,ha,hb,hd⟩:= t2_separation he
  exact ⟨_,_,hs.preimage hp.continuous,ht.preimage hp.continuous,ha,hb,hd.preimage _⟩
end Covering
public structure FinCovering (p:E→ X):Prop where
  covering:IsCoveringMap p
  finite_fiber (x:X):(p ⁻¹' {x}).Finite
namespace FinCovering
open TopologicalSpace
variable {p:E→ X} (h:FinCovering p)
include h
theorem finite (x:X):Finite (Pfiber p x):= h.finite_fiber _
theorem proper:IsProperMap p:= by
  have hl (x:X):∃ s:Opens X,x ∈ s ∧ IsClosedMap ((s:Set X).restrictPreimage p):= by
    have:Finite (p ⁻¹' {x}):= h.finite x
    obtain ⟨_,s,hx,ho,_,e,he⟩:= h.covering x
    refine ⟨⟨s,ho⟩,hx,?_⟩
    have hh:s.restrictPreimage p = Prod.fst ∘ e:= funext fun a => Subtype.ext (he a).symm
    exact hh ▸ isClosedMap_fst_of_compactSpace.comp e.isClosedMap
  choose s hs hc using hl
  have hu:IsOpenCover s:= .mk (top_unique fun x _ => le_iSup s x (hs x))
  exact isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨h.covering.continuous,hu.isClosedMap_iff_restrictPreimage.mpr hc,
     fun x => (h.finite_fiber x).isCompact⟩
omit h in
theorem of_proper [T2Space E] (hp:IsProperMap p) (hl:IsLocalHomeomorph p) :
    FinCovering p:= by
  have he (a):∃ e:OpenPartialHomeomorph E X,a ∈ e.source ∧ (e:E→ X) = p:= by
    obtain ⟨e,ha,h⟩:= hl a
    exact ⟨e,ha,h.symm⟩
  have hf x:(p ⁻¹' {x}).Finite :=
    (hp.isCompact_preimage isCompact_singleton).finite
      (.of_openPartialHomeomorph p Subset.rfl (fun a _ => he a))
  exact ⟨fun x => hp.isClosedMap.isEvenlyCovered_of_openPartialHomeomorph (hf x)
    (fun a _ => he a),hf⟩
theorem comp [T2Space X] {q:D→ E} (k:FinCovering q) :
    FinCovering (p ∘ q) :=
  have:= Covering.t2Space h.covering
  have:= Covering.t2Space k.covering
  of_proper (h.proper.comp k.proper) (h.covering.isLocalHomeomorph.comp k.covering.isLocalHomeomorph)
theorem of_comp [T2Space X] {q:D→ E} (hc:Continuous q) (k:FinCovering (p ∘ q)) :
    FinCovering q :=
  have:= Covering.t2Space h.covering
  have:= Covering.t2Space k.covering
  of_proper (isProperMap_of_comp_of_t2 hc h.covering.continuous k.proper)
    (k.covering.isLocalHomeomorph.of_comp h.covering.isLocalHomeomorph hc)
omit h in
theorem subtype [T2Space X] {s:Set X} (hs:IsClopen s) :
    FinCovering (Subtype.val:s→ X) :=
  of_proper hs.isClosed.isClosedEmbedding_subtypeVal.isProperMap
    hs.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
theorem restrictPreimage (s:Set X):FinCovering (s.restrictPreimage p) where
  covering:= h.covering.restrictPreimage s
  finite_fiber x:= ((h.finite_fiber x).preimage Subtype.val_injective.injOn).subset
    (fun _ h => congrArg Subtype.val h)
end FinCovering
namespace Covering
variable {p:E→ X} (hp:IsCoveringMap p)
section
variable (A:Type*) [TopologicalSpace A] [DiscreteTopology A]
theorem covering_fst:IsCoveringMap (Prod.fst:X × A→ X):= by
  intro x
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I:= A)
  let e:((Prod.fst:X × A→ X) ⁻¹' univ) ≃ₜ ↥(univ:Set X) × A :=
    { toFun:= fun a => (⟨a.val.1,trivial⟩,a.val.2)
      invFun:= fun a => ⟨(a.1,a.2),trivial⟩
      left_inv _:= rfl
      right_inv _:= rfl }
  exact ⟨inferInstance,univ,trivial,isOpen_univ,isOpen_univ,e,fun _ => rfl⟩
theorem monodromy_fst (γ:πpath x y) (a:A) :
    (covering_fst A).monodromy γ ⟨(x,a),rfl⟩ = ⟨(y,a),rfl⟩:= by
  simpa using monodromy_lift (covering_fst A) (.id X) (·,a) (by fun_prop) (fun _ => rfl) γ
end
theorem trivial_of_monodromy [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (x:X) (h:∀ (γ:πpath x x) (a:Pfiber p x),hp.monodromy γ a = a) :
    ∃ e:E ≃ₜ (X × Pfiber p x),∀ a,(e a).1 = p a:= by
  have:= (hp x).discreteTopology_fiber
  let e:Pfiber p x ≃ Pfiber (Prod.fst:X × Pfiber p x→ X) x :=
    { toFun:= fun a => ⟨(x,a),rfl⟩
      invFun:= fun a => a.val.2
      left_inv _:= rfl
      right_inv a:= Subtype.ext (Prod.ext a.property.symm rfl) }
  obtain ⟨f,hf,_⟩:= exists_homeo_loops hp (covering_fst _) e (fun γ a => by
    rw [h]
    exact monodromy_fst _ γ a)
  exact ⟨f,hf⟩
include hp in
theorem trivial_of_simplyConnected [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (x:X):∃ e:E ≃ₜ (X × Pfiber p x),∀ a,(e a).1 = p a :=
  trivial_of_monodromy hp x (fun γ a => by
    rw [Subsingleton.elim γ (.refl x),hp.monodromy_refl]; rfl)
end Covering
end OAT.Curves
end
end
end

-- MumfordTate.M.RHPV
section
section
noncomputable section
open Polynomial Filter
open scoped Topology
namespace OAT.MumfordTate.M.RH
open Curves
public structure Route (B:L.Base) where
  x:B.plane
  path:πpath B.anchor x
variable {B:L.Base}
namespace Route
public abbrev z (r:Route B):ℂ:= r.x
public abbrev base:Route B:= ⟨_,.refl _⟩
public def near (r:Route B) (w:ℂ):Route B :=
  ⟨toU _ w,r.path.trans (direct _ _)⟩
@[simp] lemma near_self (r:Route B):r.near r.z = r:= by
  rw [near,toU_coe r.x,direct_refl,Path.Homotopic.Quotient.trans_refl]
lemma eventually_z_near (r:Route B):∀ᶠ w in 𝓝 r.z,(r.near w).z = w :=
  eventually_coe_toU r.x
end Route
public abbrev evQ (z:ℂ):ℚ[X] →+* ℂ:= eval₂RingHom (algebraMap ℚ ℂ) z
lemma evQ_eq (z:ℂ) (p:ℚ[X]):evQ z p = (p.map (algebraMap ℚ ℂ)).eval z :=
  (eval_map ..).symm
lemma pole_iff (z:ℂ):z ∈ B.poles ↔ evQ z B.line.d = 0 :=
  B.line.mem_poles ..
lemma plane_iff (z:ℂ):z ∈ B.plane ↔ evQ z B.line.d ≠ 0 :=
  not_congr (pole_iff z)
namespace Route
public abbrev ev (r:Route B):= evQ r.z
public abbrev d (r:Route B):= r.ev B.line.d
theorem d_ne (r:Route B):r.d ≠ 0 :=
  (plane_iff _).mp r.x.prop
end Route
public def Single {E:Type*} (f:Route B→ E):Prop :=
  ∀ r s:Route B,r.z = s.z→ f r = f s
public def HasD {E:Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [ContinuousSMul ℂ E] (f f':Route B→ E):Prop :=
  ∀ r:Route B,HasDerivAt (fun w => f (r.near w)) (f' r) r.z
namespace HasD
theorem eval (p:ℂ[X]) :
    HasD (B:= B) (fun r => p.eval r.z) (fun r => (derivative p).eval r.z) :=
  fun r => (p.hasDerivAt _).congr_of_eventuallyEq
    (r.eventually_z_near.mono fun _ e => congrArg (p.eval ·) e)
theorem ev (p:ℚ[X]) :
    HasD (B:= B) (fun r => r.ev p) (fun r => r.ev (derivative p)) :=
  fun r => (p.hasDerivAt_aeval _).congr_of_eventuallyEq
    (r.eventually_z_near.mono fun _ e => congrArg (fun z => evQ z p) e)
end HasD
public structure PV (S:Subalgebra ℚ (Route B→ ℂ)):Prop where
  poly (p:ℚ[X]):(fun r => r.ev p) ∈ S
  rat:∀ f ∈ S,f .base ∈ Set.range (algebraMap ℚ ℂ)
  diff:∀ f ∈ S,∃ g ∈ S,HasD f g
  growth:∀ a ∈ B.poles,∃ s:ℂ→ Route B,(∀ᶠ z in 𝓝[≠] a,(s z).z = z) ∧
    ∀ f ∈ S,Moderate (fun z => f (s z)) a
  growthInv:∃ s:ℂ→ Route B,(∀ᶠ z in 𝓝[≠] (0:ℂ),(s z).z = z⁻¹) ∧
    ∀ f ∈ S,Moderate (fun z => f (s z)) 0
namespace PV
variable {S:Subalgebra ℚ (Route B→ ℂ)} (h:PV S)
include h
theorem rational {p:ℂ[X]} (hp:(fun r => p.eval r.z) ∈ S) :
    ∃ q:ℚ[X],q.map (algebraMap ℚ ℂ) = p:= by
  have hd (n:ℕ):(fun r => (derivative^[n] p).eval r.z) ∈ S:= by
    induction n with
    | zero => exact hp
    | succ n ih =>
      obtain ⟨g,hg,hg'⟩:= h.diff _ ih
      have e:= funext fun r => (hg' r).unique (HasD.eval _ r)
      rw [e] at hg
      simpa only [Function.iterate_succ_apply'] using hg
  let b:= algebraMap ℚ ℂ B.a
  have lift:taylor b p ∈ Polynomial.lifts (algebraMap ℚ ℂ):= by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [taylor_coeff]
    obtain ⟨c,hc⟩:= h.rat _ (hd n)
    change algebraMap ℚ ℂ c = (evalRingHom b) (derivative^[n] p) at hc
    rw [← factorial_smul_hasseDeriv,LinearMap.smul_apply,map_nsmul] at hc
    refine ⟨c / n.factorial,?_⟩
    rw [map_div₀,hc,map_natCast,nsmul_eq_mul,mul_div_cancel_left₀]
    · rfl
    exact_mod_cast n.factorial_ne_zero
  obtain ⟨q,hq⟩:= (lifts_iff_set_range _).mp lift
  refine ⟨taylor (-B.a) q,?_⟩
  rw [map_taylor,hq,taylor_taylor,map_neg,neg_add_cancel]
  simp
open Asymptotics Bornology
omit h in
private lemma pole_extend {a:ℂ} {d f:ℂ→ ℂ}
    (hd:DifferentiableAt ℂ d a) (h0:d a = 0) (hf:Moderate f a) :
    ∀ᶠ n:ℕ in atTop,DifferentiableAt ℂ (fun z => d z ^ n * f z) a:= by
  have dd:d =O[𝓝[≠] a] (· - a):= by
    simpa only [h0,sub_zero] using hd.hasDerivAt.isBigO_sub.mono
      (nhdsWithin_le_nhds (a:= a) (s:= {a}ᶜ))
  rw [← map_add_atTop_eq_nat 2,eventually_map]
  filter_upwards [hf.eventually] with n hn
  let F:= fun z => d z ^ (n + 2) * f z
  have F0:F a = 0:= by simp [F,h0]
  have sf:slope F a =O[𝓝[≠] a] (· - a):= by
    refine ((isBigO_refl (fun z => (z - a)⁻¹) _).mul
      ((dd.pow (n + 2)).mul hn)).congr' ?_ ?_
    · exact Eventually.of_forall fun z => by
        rw [slope_def_module,F0,sub_zero,smul_eq_mul]
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have:= sub_ne_zero.mpr hz
      rw [add_comm n,pow_add,mul_assoc _ ((z - a)^n),← mul_pow,mul_inv_cancel₀ this,
        one_pow,mul_one,sq,inv_mul_cancel_left₀ this]
  refine (hasDerivAt_iff_tendsto_slope.mpr (sf.trans_tendsto ?_)).differentiableAt
  simpa using (tendsto_nhdsWithin_of_tendsto_nhds
    (s:= {a}ᶜ) (a:= a) tendsto_id).sub_const a
theorem cleared {f:Route B→ ℂ} (hf:f ∈ S) (hs:Single f) :
    ∀ᶠ n:ℕ in atTop,∃ q:ℚ[X],∀ r:Route B,r.ev q = r.d ^ n * f r:= by
  let f0 (z:ℂ):= f ((Route.base (B:= B)).near z)
  have f0_eq (r:Route B):f0 r.z = f r:= hs _ _ (coe_toU r.x.prop)
  let d (z:ℂ):= evQ z B.line.d
  have dd (z:ℂ):DifferentiableAt ℂ d z :=
    (B.line.d.hasDerivAt_aeval z).differentiableAt
  let G (n:ℕ) (z:ℂ):= d z ^ n * f0 z
  have Gz (n) (r:Route B):G n r.z = r.d ^ n * f r :=
    congrArg (_ * ·) (f0_eq r)
  have aux:∀ᶠ n in atTop,∀ a ∈ B.poles,DifferentiableAt ℂ (G n) a:= by
    refine (eventually_all_finite B.poles.finite_toSet).mpr fun a ha => ?_
    obtain ⟨s,he,hm⟩:= h.growth a ha
    exact pole_extend (dd a) ((pole_iff _).mp ha)
      ((hm f hf).congr (he.mono fun z hz => ((f0_eq (s z)).symm.trans (congrArg f0 hz))))
  filter_upwards [aux] with n hn
  have hG:(fun r => G n r.z) ∈ S:= by
    simp_rw [Gz]
    exact S.mul_mem (S.pow_mem (h.poly _) n) hf
  have ent:Differentiable ℂ (G n):= by
    intro z
    by_cases hz:z ∈ B.poles
    · exact hn z hz
    let r:Route B:= ⟨⟨z,hz⟩,direct _ _⟩
    obtain ⟨_,_,h'⟩:= h.diff _ hG
    exact ((h' r).congr_of_eventuallyEq
      (r.eventually_z_near.mono fun _ e => congrArg (G n) e.symm)).differentiableAt
  obtain ⟨s,he,hm⟩:= h.growthInv
  have inv:Moderate (fun z => G n z⁻¹) 0 :=
    (hm _ hG).congr (he.mono fun _ e => congrArg (G n) e)
  obtain ⟨k,hk⟩:= inv
  have big:G n =O[cobounded ℂ] (· ^ k):= by
    simpa only [Function.comp_def,inv_inv,sub_zero] using
      hk.comp_tendsto tendsto_inv₀_cobounded'
  obtain ⟨p,-,hp⟩:= ent.exists_polynomial_of_isBigO big
  simp_rw [hp] at hG
  obtain ⟨q,hq⟩:= h.rational hG
  exact ⟨q,fun r => by rw [Route.ev,evQ_eq,hq,← hp,Gz]⟩
end PV
open Asymptotics in
theorem Moderate.of_meromorphicAt {a:ℂ} {E:Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f:ℂ→ E} (h:MeromorphicAt f a):Moderate f a:= by
  obtain ⟨n,hn⟩:= h
  have hb:= ((hn.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:= {a}ᶜ))).isBigO_one ℂ)
  refine ⟨n,((isBigO_refl (fun z => (z - a)⁻¹ ^ n) _).smul hb).congr' ?_ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [inv_pow,inv_smul_smul₀ (pow_ne_zero _ (sub_ne_zero.mpr hz))]
  exact Eventually.of_forall fun _ => mul_one _
lemma meromorphic_evQ {a:ℂ} {f:ℂ→ ℂ}
    (hf:MeromorphicAt f a) (p:ℚ[X]) :
    MeromorphicAt (fun z => evQ (f z) p) a:= by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp_rw [map_add]; exact hp.add hq
  | monomial n c =>
    simp_rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
    simp only [evQ,coe_eval₂RingHom,eval₂_C,eval₂_X]
    exact (MeromorphicAt.const _ _).mul (hf.pow _)
lemma ev_base (p:ℚ[X]) :
    (Route.base (B:= B)).ev p = algebraMap ℚ ℂ (p.eval B.a):= by
  rw [← eval₂_at_apply]
  rfl
public def generated (s:Set (Route B→ ℂ)):Subalgebra ℚ (Route B→ ℂ) :=
  Algebra.adjoin ℚ (insert (fun r => r.d⁻¹)
    ((Set.range fun p => fun r => r.ev p) ∪ s))
namespace generated
variable (s:Set (Route B→ ℂ))
lemma mem {f:Route B→ ℂ} (hf:f ∈ s):f ∈ generated s :=
  Algebra.subset_adjoin (.inr (.inr hf))
lemma poly (p:ℚ[X]):(fun r => r.ev p) ∈ generated s :=
  Algebra.subset_adjoin (.inr (.inl ⟨p,rfl⟩))
lemma denom:(fun r => r.d⁻¹) ∈ generated s :=
  Algebra.subset_adjoin (.inl rfl)
lemma rat (h:∀ f ∈ s,f .base ∈ Set.range (algebraMap ℚ ℂ)) :
    ∀ f ∈ generated s,f .base ∈ Set.range (algebraMap ℚ ℂ):= by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with rfl | (⟨p,rfl⟩ | hf)
    · exact ⟨_,(map_inv₀ ..).trans (congrArg Inv.inv (ev_base _).symm)⟩
    · exact ⟨_,(ev_base _).symm⟩
    exact h f hf
  | algebraMap c => exact ⟨c,rfl⟩
  | add f g _ _ hf hg => exact (algebraMap ℚ ℂ).range.add_mem hf hg
  | mul f g _ _ hf hg => exact (algebraMap ℚ ℂ).range.mul_mem hf hg
lemma diff (h:∀ f ∈ s,∃ g ∈ generated s,HasD f g) :
    ∀ f ∈ generated s,∃ g ∈ generated s,HasD f g:= by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with rfl | (⟨p,rfl⟩ | hf)
    · refine ⟨_,(generated s).mul_mem ((generated s).neg_mem
        (poly s (derivative B.line.d))) ((generated s).pow_mem (denom s) 2),fun r => ?_⟩
      have k:= (HasD.ev B.line.d r).inv (r.near r.z).d_ne
      rw [r.near_self,div_eq_mul_inv,← inv_pow] at k
      exact k
    · exact ⟨_,poly s _,HasD.ev _⟩
    exact h _ hf
  | algebraMap c =>
    exact ⟨0,(generated s).zero_mem,fun _ => hasDerivAt_const _ _⟩
  | add f g _ _ hf hg =>
    obtain ⟨_,hf',hf''⟩:= hf
    obtain ⟨_,hg',hg''⟩:= hg
    exact ⟨_,(generated s).add_mem hf' hg',fun r => (hf'' r).add (hg'' r)⟩
  | mul f g h1 h2 hf hg =>
    obtain ⟨_,hf',hf''⟩:= hf
    obtain ⟨_,hg',hg''⟩:= hg
    refine ⟨_,(generated s).add_mem ((generated s).mul_mem hf' h2)
      ((generated s).mul_mem h1 hg'),fun r => ?_⟩
    have k:= (hf'' r).mul (hg'' r)
    rw [r.near_self] at k
    exact k
lemma growth {a:ℂ} {t:ℂ→ Route B} (ht:MeromorphicAt (fun z => (t z).z) a)
    (h:∀ f ∈ s,Moderate (fun z => f (t z)) a) :
    ∀ f ∈ generated s,Moderate (fun z => f (t z)) a:= by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with rfl | (⟨p,rfl⟩ | hf)
    · exact .of_meromorphicAt (meromorphic_evQ ht _).inv
    · exact .of_meromorphicAt (meromorphic_evQ ht _)
    exact h f hf
  | algebraMap c => exact .const _
  | add _ _ _ _ hf hg => exact hf.add hg
  | mul _ _ _ _ hf hg => exact hf.mul hg
end generated
lemma cofinite_plane (B:L.Base):∀ᶠ z in cofinite,z ∈ B.plane :=
  mem_cofinite.mpr (by simpa only [Set.ofPred_mem_eq,L.Base.plane,U,compl_compl]
    using B.poles.finite_toSet)
lemma simple_pole {a:ℂ} (ha:a ∈ B.poles):evQ a (derivative B.line.d) ≠ 0 :=
  B.sep.aeval_derivative_ne_zero ((pole_iff _).mp ha)
lemma cofinite_evQ_ne {p:ℚ[X]} (hp:p ≠ 0) :
    ∀ᶠ z in cofinite,evQ z p ≠ 0 :=
  mem_cofinite.mpr (by
    by_contra hinf
    exact Polynomial.map_ne_zero hp (eq_zero_of_infinite_isRoot
      (p.map (algebraMap ℚ ℂ)) ((show Set.Infinite _ from hinf).mono fun z hz =>
        (evQ_eq z p).symm.trans (not_not.mp hz))))
lemma eq_of_routes (B:L.Base) {p q:ℚ[X]} (h:∀ r:Route B,r.ev p = r.ev q) :
    p = q:= by
  by_contra he
  obtain ⟨z,hz,hz'⟩:= ((cofinite_plane B).and (cofinite_evQ_ne (sub_ne_zero.mpr he))).exists
  rw [map_sub] at hz'
  exact hz' (sub_eq_zero.mpr (h ⟨⟨z,hz⟩,direct _ _⟩))
public abbrev Route.evR (r:Route B):B.line.R →+* ℂ :=
  (B.line.eval (algebraMap ℚ ℂ) r.z r.d_ne.isUnit).toRingHom
lemma Route.evR_poly (r:Route B) (p:ℚ[X]) :
    r.evR (algebraMap ℚ[X] B.line.R p) = r.ev p:= by
  erw [evR,Sol.coe_toRingHom,Line.sol_poly,Line.eval_t]
  rfl
lemma meromorphic_evR {a:ℂ} {t:ℂ→ Route B}
    (ht:MeromorphicAt (fun z => (t z).z) a) (p:B.line.R) :
    MeromorphicAt (fun z => (t z).evR p) a:= by
  obtain ⟨n,q,h⟩:= IsLocalization.Away.surj B.line.d p
  refine ((meromorphic_evQ ht q).div ((meromorphic_evQ ht B.line.d).pow n)).congr
    (Eventually.of_forall fun z => ?_)
  have e:= congrArg (t z).evR h
  rw [map_mul,map_pow,Route.evR_poly,Route.evR_poly] at e
  exact (div_eq_of_eq_mul (pow_ne_zero n (t z).d_ne) e.symm)
end OAT.MumfordTate.M.RH
end
end
end

-- Curves.Integrals.PathDeriv
section
section
noncomputable section
open Set Topology Filter
namespace OAT.Curves
open Analytic
variable {C D:Type*} [TopologicalSpace C] [TopologicalSpace D]
  {x y z:C}
public abbrev PathFn (x:C) (A:Type*):= ∀ ⦃y:C⦄,πpath x y→ A
variable {A B:Type*} {F:PathFn x A} {g:C→ A} {γ:πpath x y}
public def Continues (F:PathFn x A) (γ:πpath x y) (g:C→ A):Prop :=
  ∃ U ∈ 𝓝 y,∀ ⦃z:C⦄ (p:Path y z),(∀ t,p t ∈ U)→ F (γ.trans (.mk p)) = g z
namespace Continues
theorem self (h:Continues F γ g):g y = F γ:= by
  obtain ⟨U,hU,h⟩:= h
  have:= (h (Path.refl y) (fun _ => mem_of_mem_nhds hU)).symm
  simpa using this
theorem congr (h:Continues F γ g) {g':C→ A} (e:g =ᶠ[𝓝 y] g') :
    Continues F γ g':= by
  obtain ⟨U,hU,h⟩:= h
  refine ⟨_,inter_mem hU e,fun z p hp =>
    (h p (fun t => (hp t).1)).trans ?_⟩
  simpa using (hp 1).2
theorem comp (h:Continues F γ g) (f:A→ B) :
    Continues (fun _ δ => f (F δ)) γ (fun x => f (g x)):= by
  obtain ⟨U,hU,h⟩:= h
  exact ⟨U,hU,fun _ p hp => congrArg f (h p hp)⟩
theorem comp₂ {E:Type*} {F':PathFn x B} {g':C→ B}
    (h:Continues F γ g) (h':Continues F' γ g') (f:A→ B→ E) :
    Continues (fun _ δ => f (F δ) (F' δ)) γ (fun x => f (g x) (g' x)):= by
  obtain ⟨U,hU,h⟩:= h
  obtain ⟨V,hV,h'⟩:= h'
  exact ⟨U ∩ V,inter_mem hU hV,fun _ p hp =>
    congrArg₂ f (h p (fun t => (hp t).1)) (h' p (fun t => (hp t).2))⟩
theorem unique [LocallyPathConnectedSpace C] {g':C→ A}
    (h:Continues F γ g) (h':Continues F γ g') :
    g =ᶠ[𝓝 y] g':= by
  obtain ⟨U,hU,h⟩:= h
  obtain ⟨V,hV,h'⟩:= h'
  filter_upwards [pathComponentIn_mem_nhds (inter_mem hU hV)] with z hz
  obtain ⟨p,hp⟩:= hz
  exact (h p (fun t => (hp t).1)).symm.trans (h' p (fun t => (hp t).2))
theorem propagate (h:Continues F γ g) :
    ∃ U ∈ 𝓝 y,∀ ⦃z⦄ (p:Path y z),(∀ t,p t ∈ U) →
      Continues F (γ.trans (.mk p)) g:= by
  obtain ⟨V,hV,h⟩:= h
  obtain ⟨U,hUV,hU,hy⟩:= mem_nhds_iff.mp hV
  refine ⟨U,hU.mem_nhds hy,fun z p hp =>
    ⟨U,hU.mem_nhds (by simpa using hp 1),fun t q hq => ?_⟩⟩
  rw [Path.Homotopic.Quotient.trans_assoc,← Path.Homotopic.Quotient.mk_trans]
  apply h
  rw [← range_subset_iff,Path.trans_range]
  exact union_subset (range_subset_iff.mpr hp) (range_subset_iff.mpr hq) |>.trans hUV
theorem exists_eventually [LocallyPathConnectedSpace C] (h:Continues F γ g) :
    ∀ᶠ z in 𝓝 y,∃ δ:πpath y z,Continues F (γ.trans δ) g:= by
  obtain ⟨U,hU,hu⟩:= h.propagate
  filter_upwards [pathComponentIn_mem_nhds hU] with z hz
  obtain ⟨p,hp⟩:= hz
  exact ⟨_,hu p hp⟩
end Continues
section
variable {T:Type*} [TopologicalSpace T] {p:T→ C} {q:∀ t,πpath x (p t)} {t:T}
public def BranchAt (p:T→ C) (q:∀ t,πpath x (p t)) (t:T):Prop :=
  ∀ U ∈ 𝓝 (p t),∀ᶠ s in 𝓝 t,∃ r:Path (p t) (p s),
    (∀ u,r u ∈ U) ∧ q s = (q t).trans (.mk r)
theorem Continues.branch (h:Continues F (q t) g) (hq:BranchAt p q t) :
    ∀ᶠ s in 𝓝 t,F (q s) = g (p s):= by
  obtain ⟨U,hU,hu⟩:= h
  filter_upwards [hq U hU] with s hs
  obtain ⟨r,hr,eq⟩:= hs
  rw [eq,hu r hr]
theorem BranchAt.comp {S:Type*} [TopologicalSpace S] {f:S→ T} {s}
    (hq:BranchAt p q (f s)) (hf:ContinuousAt f s) :
    BranchAt (p ∘ f) (fun s => q (f s)) s :=
  fun U hU => hf.tendsto.eventually (hq U hU)
theorem BranchAt.trans (hq:BranchAt p q t) (γ:πpath y x) :
    BranchAt p (fun t => γ.trans (q t)) t:= by
  intro U hU
  filter_upwards [hq U hU] with s hs
  obtain ⟨r,hr,e⟩:= hs
  exact ⟨r,hr,by rw [e,Path.Homotopic.Quotient.trans_assoc]⟩
end
open unitInterval
theorem branchAt_subpath (p:Path x y) (a t:I) :
    BranchAt p (fun s => .mk (p.subpath a s)) t:= by
  intro U hU
  have hc:Continuous (fun z:I × I => p.subpath t z.1 z.2) :=
    p.subpath_continuous_family.comp (continuous_const.prodMk continuous_id)
  have h:∀ᶠ s in 𝓝 t,∀ u ∈ (univ:Set I),p.subpath t s u ∈ U :=
    isCompact_univ.eventually_forall_of_forall_eventually fun u _ =>
      (hc.tendsto (t,u)).eventually (by simpa [Path.subpath_self] using hU)
  filter_upwards [h] with s hs
  refine ⟨p.subpath t s,fun u => hs u trivial,?_⟩
  rw [← Path.Homotopic.Quotient.mk_trans]
  exact (Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩).symm
theorem full_subpath_induction {motive:∀ {x y:C},Path x y→ Prop}
    (h:∀ ⦃x y⦄ (p:Path x y),motive (p.subpath 0 1)) (p:Path x y):motive p:= by
  have step:∀ {a b} (hx:a = x) (hy:b = y),motive (p.cast hx hy)→ motive p:= by
    rintro _ _ rfl rfl; exact id
  have:= h p
  rw [Path.subpath_zero_one] at this
  exact step _ _ this
theorem PathFn.constant
    (h:∀ ⦃y⦄ (γ:πpath x y),Continues F γ (fun _ => F γ)) :
    F γ = F (.refl x):= by
  induction γ using Path.Homotopic.Quotient.ind with
  | _ p =>
    induction p using full_subpath_induction with
    | _ p =>
      have hl:IsLocallyConstant (fun t => F (.mk (p.subpath 0 t))) :=
        (IsLocallyConstant.iff_eventually_eq _).mpr fun t =>
          (h _).branch (branchAt_subpath p 0 t)
      simpa [Path.subpath_self] using hl.apply_eq_of_preconnectedSpace 1 0
variable [Plots C]
public def HasPathDerivAt (F:PathFn x ℂ) (γ:πpath x y) (ω:(ℂ→ C)→ ℂ→ ℂ):Prop :=
  ∃ g,Continues F γ g ∧ ∀ ⦃p z⦄,p z = y→ HolAt p z →
    HasDerivAt (fun t => g (p t)) (ω p z) z
namespace HasPathDerivAt
variable {F G:PathFn x ℂ} {ω η:(ℂ→ C)→ ℂ→ ℂ}
protected theorem congr (h:HasPathDerivAt F γ ω)
    (he:∀ p z,p z = y→ HolAt p z→ ω p z = η p z):HasPathDerivAt F γ η:= by
  obtain ⟨g,hg,d⟩:= h
  exact ⟨g,hg,fun p z e hp => he p z e hp ▸ d e hp⟩
protected theorem const (γ:πpath x y) (c:ℂ) :
    HasPathDerivAt (fun _ _ => c) γ (fun _ _ => 0) :=
  ⟨fun _ => c,⟨_,univ_mem,fun _ _ _ => rfl⟩,fun _ _ _ _ => hasDerivAt_const ..⟩
protected theorem add (h:HasPathDerivAt F γ ω) (k:HasPathDerivAt G γ η) :
    HasPathDerivAt (fun _ δ => F δ + G δ) γ (fun p z => ω p z + η p z):= by
  obtain ⟨g,hg,dg⟩:= h
  obtain ⟨f,hf,df⟩:= k
  exact ⟨_,hg.comp₂ hf (· + ·),fun _ _ e hp => (dg e hp).add (df e hp)⟩
protected theorem sub (h:HasPathDerivAt F γ ω) (k:HasPathDerivAt G γ η) :
    HasPathDerivAt (fun _ δ => F δ - G δ) γ (fun p z => ω p z - η p z):= by
  obtain ⟨g,hg,dg⟩:= h
  obtain ⟨f,hf,df⟩:= k
  exact ⟨_,hg.comp₂ hf (· - ·),fun _ _ e hp => (dg e hp).sub (df e hp)⟩
protected theorem mul (h:HasPathDerivAt F γ ω) (k:HasPathDerivAt G γ η) :
    HasPathDerivAt (fun _ δ => F δ * G δ) γ (fun p z => ω p z * G γ + F γ * η p z):= by
  obtain ⟨g,hg,dg⟩:= h
  obtain ⟨f,hf,df⟩:= k
  refine ⟨_,hg.comp₂ hf (· * ·),fun p z e hp => ?_⟩
  simpa only [e,hf.self,hg.self] using! (dg e hp).mul (df e hp)
protected theorem mul_const (h:HasPathDerivAt F γ ω) (c:ℂ) :
    HasPathDerivAt (fun _ δ => F δ * c) γ (fun p z => ω p z * c):= by
  simpa using h.mul (.const γ c)
protected theorem const_mul (h:HasPathDerivAt F γ ω) (c:ℂ) :
    HasPathDerivAt (fun _ δ => c * F δ) γ (fun p z => c * ω p z):= by
  simpa using (HasPathDerivAt.const γ c).mul h
protected theorem sum {ι:Type*} {F:ι→ PathFn x ℂ} {ω:ι→ (ℂ→ C)→ ℂ→ ℂ}
    {s:Finset ι} (h:∀ i ∈ s,HasPathDerivAt (F i) γ (ω i)) :
    HasPathDerivAt (fun _ δ => ∑ i ∈ s,F i δ) γ (fun p z => ∑ i ∈ s,ω i p z):= by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact .const ..
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun i hi => h _ (Finset.mem_insert_of_mem hi))
theorem deriv [LocallyPathConnectedSpace C] (h:HasPathDerivAt F γ ω)
    {g:C→ ℂ} (hg:Continues F γ g)
    {p:ℂ→ C} {t} (hp:HolAt p t) (e:p t = y) :
    HasDerivAt (fun u => g (p u)) (ω p t) t:= by
  obtain ⟨f,hf,df⟩:= h
  apply (df e hp).congr_of_eventuallyEq
  exact hp.continuousAt.tendsto.eventually (e ▸ hg.unique hf)
theorem branch {p:ℂ→ C} {q:∀ t,πpath x (p t)} {t:ℂ}
    (h:HasPathDerivAt F (q t) ω) (hp:HolAt p t) (hq:BranchAt p q t) :
    HasDerivAt (fun u => F (q u)) (ω p t) t:= by
  obtain ⟨g,hg,d⟩:= h
  exact (d rfl hp).congr_of_eventuallyEq (hg.branch hq)
theorem along {δ:πpath y z} (h:HasPathDerivAt F (γ.trans δ) ω) :
    HasPathDerivAt (fun _ p => F (γ.trans p)) δ ω:= by
  obtain ⟨g,⟨U,hU,c⟩,d⟩:= h
  exact ⟨g,⟨U,hU,fun _ p hp => by
    beta_reduce
    rw [← Path.Homotopic.Quotient.trans_assoc,c p hp]⟩,d⟩
theorem map [Plots D] {f:C(C,D)} {F:PathFn (f x) ℂ} {ω:(ℂ→ D)→ ℂ→ ℂ}
    (h:HasPathDerivAt F (γ.map f) ω) (hf:HolAt f y) :
    HasPathDerivAt (fun _ p => F (p.map f)) γ (fun p => ω (f ∘ p)):= by
  obtain ⟨g,⟨U,hU,c⟩,d⟩:= h
  refine ⟨g ∘ f,⟨_,hf.continuousAt hU,fun _ p hp => ?_⟩,?_⟩
  · beta_reduce
    have eq:(γ.trans (.mk p)).map f =
        (γ.map f).trans (.mk (p.map f.continuous)):= by
      clear c
      induction γ using Path.Homotopic.Quotient.ind with
      | _ _ =>
        rw [← Path.Homotopic.Quotient.mk_trans,← Path.Homotopic.Quotient.mk_map,
          Path.map_trans,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_map]
    rw [eq]
    exact c _ hp
  · rintro p t rfl hp
    exact d (p:= f ∘ p) rfl (hf.comp hp)
end HasPathDerivAt
end OAT.Curves
end
end
end

-- Deep.Lisse.Near
section
section
namespace OAT
open CategoryTheory
namespace Site
theorem refine_family (S:Site) {ι:Type*} [Finite ι] {U:ι→ S.Obj} {p:S.pt}
    (x:∀ i,S.ptOver (U i) p) :
    ∃ V y,∃ f:∀ i,V ⟶ U i,∀ i,S.map (f i) p y = x i:= by
  classical
  cases nonempty_fintype ι
  suffices h:∀ t:Finset ι,∃ V y,∀ i ∈ t,∃ f:V ⟶ U i,S.map f p y = x i by
    obtain ⟨V,y,h⟩:= h Finset.univ
    exact ⟨V,y,Classical.skolem.mp (fun i => h i (Finset.mem_univ i))⟩
  intro t
  induction t using Finset.induction with
  | empty => simpa using S.inhabited p
  | @insert i _ _ ih =>
    obtain ⟨V,y,h⟩:= ih
    obtain ⟨W,z,g,f,hg,rfl⟩:= S.refine_pair (x i) y
    refine ⟨W,z,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨g,hg⟩
    obtain ⟨k,hk⟩:= h j hj
    exact ⟨(f ≫ k),by simpa⟩
variable {S:Site} {p:S.pt} {U V:S.Obj}
public abbrev Near (x:S.ptOver U p) (P:∀ q,S.ptOver U q→ Prop) :=
  ∃ (W:S.Obj) (y:S.ptOver W p) (f:W ⟶ U),S.map f p y = x ∧
    ∀ q z,P q (S.map f q z)
namespace Near
variable {x:S.ptOver U p} {P Q:∀ q,S.ptOver U q→ Prop}
theorem of_forall (h:∀ q z,P q z):Near x P :=
  ⟨U,x,𝟙 _,by simp,fun _ _ => h ..⟩
theorem self (hp:Near x P):P p x:= by
  obtain ⟨_,y,_,rfl,h⟩:= hp
  exact h p y
theorem mono (hp:Near x P) (h:∀ q z,P q z→ Q q z):Near x Q:= by
  obtain ⟨_,_,_,e,hp⟩:= hp
  exact ⟨_,_,_,e,fun q z => h _ _ (hp q z)⟩
theorem of_map (f:V ⟶ U) (y:S.ptOver V p)
    (hp:Near y fun q w => P q (S.map f q w)):Near (S.map f p y) P:= by
  obtain ⟨W,z,g,rfl,h⟩:= hp
  exact ⟨W,z,(g ≫ f),by simp,by simpa⟩
theorem map (f:V ⟶ U) (y:S.ptOver V p) (hp:Near (S.map f p y) P) :
    Near y (fun q w => P q (S.map f q w)):= by
  obtain ⟨W,z,g,e,h⟩:= hp
  obtain ⟨Z,t,i,j,-,ey,he⟩:= S.refine_square _ _ _ _ e
  exact ⟨Z,t,j,ey,fun q w => by dsimp; rw [← map_comp,← he,map_comp]; exact h ..⟩
theorem and (hp:Near x P) (hq:Near x Q):Near x (fun q z => P q z ∧ Q q z):= by
  obtain ⟨W,z,g,rfl,h⟩:= hp
  exact of_map g z ((hq.map g z).mono fun q w hw => ⟨h q w,hw⟩)
theorem all {ι:Type*} [Finite ι] {P:ι→ ∀ q,S.ptOver U q→ Prop}
    (hp:∀ i,Near x (P i)):Near x (fun q z => ∀ i,P i q z):= by
  classical
  cases nonempty_fintype ι
  suffices h:∀ s:Finset ι,Near x (fun q z => ∀ i ∈ s,P i q z) by simpa using h Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => exact of_forall (by simp)
  | @insert i _ _ ih => simpa using (hp i).and ih
end Near
end Site
namespace Sheets
variable {S:Site} {U:S.Obj}
variable {A:S.pt→ Type*} {B:S.pt→ Type*} {a:Sheets A} {b:Sheets B}
  {C:S.pt→ Type*} {c:Sheets C}
theorem Good.near_eq {p:S.pt} {x:S.ptOver U p} {s t:S.Fam A U}
    (hs:a.Good s) (ht:a.Good t) (e:s p x = t p x) :
    Site.Near x (fun q z => s q z = t q z) :=
  a.local_eq hs ht x e
public def prod (a:Sheets A) (b:Sheets B):Sheets (fun p => A p × B p) where
  Good s:= a.Good (fun p x => (s p x).1) ∧ b.Good (fun p x => (s p x).2)
  res f _ h:= ⟨h.1.res f,h.2.res f⟩
  locality h:= by
    choose V y f e g using h
    exact ⟨a.locality (fun p x => ⟨_,_,_,e p x,(g p x).1⟩),
      b.locality (fun p x => ⟨_,_,_,e p x,(g p x).2⟩)⟩
  exists_good:= by
    rintro p ⟨u,v⟩
    obtain ⟨U,x,s,hs,rfl⟩:= a.exists_good u
    obtain ⟨V,y,f,rfl,t,ht,rfl⟩:= b.exists_good_over x v
    exact ⟨V,y,fun q z => (s q (S.map f q z),t q z),⟨hs.res f,ht⟩,rfl⟩
  local_eq hs ht _ x e :=
    Site.Near.mono ((hs.1.near_eq ht.1 (congrArg Prod.fst e)).and
      (hs.2.near_eq ht.2 (congrArg Prod.snd e))) fun _ _ h => Prod.ext h.1 h.2
theorem Good.pair {s:S.Fam A U} {t:S.Fam B U} (hs:a.Good s) (ht:b.Good t) :
    (a.prod b).Good (fun p x => (s p x,t p x)):= ⟨hs,ht⟩
theorem map_fst (a:Sheets A) (b:Sheets B):(a.prod b).Map a (fun _ => Prod.fst) :=
  fun _ _ h => h.1
theorem map_snd (a:Sheets A) (b:Sheets B):(a.prod b).Map b (fun _ => Prod.snd) :=
  fun _ _ h => h.2
theorem Map.pair {f:∀ p,C p→ A p} {g:∀ p,C p→ B p}
    (hf:c.Map a f) (hg:c.Map b g) :
    c.Map (a.prod b) (fun p x => (f p x,g p x)) :=
  fun _ _ h => ⟨hf h,hg h⟩
theorem Map₂.uncurry {f:∀ p,A p→ B p→ C p} (hf:a.Map₂ b c f) :
    (a.prod b).Map c (fun p x => f p x.1 x.2):= fun _ _ h => hf h.1 h.2
theorem Map.curry {f:∀ p,A p × B p→ C p} (hf:(a.prod b).Map c f) :
    a.Map₂ b c (fun p x y => f p (x,y)):= fun _ _ _ hs ht => hf (hs.pair ht)
public instance [∀ p,AddCommGroup (A p)] [∀ p,AddCommGroup (B p)] [a.Additive] [b.Additive] :
    (a.prod b).Additive where
  zero _:= ⟨a.good_zero _,b.good_zero _⟩
  add _ _ _ h g:= ⟨h.1.add g.1,h.2.add g.2⟩
  neg _ _ h:= ⟨h.1.neg,h.2.neg⟩
variable {ι:Type*} [Finite ι] {D:ι→ S.pt→ Type*}
public def pi (d:∀ i,Sheets (D i)):Sheets (fun p => ∀ i,D i p) where
  Good s:= ∀ i,(d i).Good (fun p x => s p x i)
  res f _ h i:= (h i).res f
  locality h i:= (d i).locality fun p x => by
    obtain ⟨_,_,_,e,g⟩:= h p x
    exact ⟨_,_,_,e,g i⟩
  exists_good {p} v:= by
    choose U x s hs e using fun i => (d i).exists_good (v i)
    obtain ⟨V,y,f,h⟩:= S.refine_family x
    exact ⟨V,y,fun q z i => s i q (S.map (f i) q z),fun i => (hs i).res _,
      funext fun i => by simp only [h,e]⟩
  local_eq hs ht _ _ e :=
    Site.Near.mono (Site.Near.all fun i => (hs i).near_eq (ht i) (congr_fun e i))
      fun _ _ h => funext h
theorem map_eval (d:∀ i,Sheets (D i)) (i) :
    (pi d).Map (d i) (fun _ x => x i):= fun _ _ h => h i
theorem Map.pi {d:∀ i,Sheets (D i)} {f:∀ i p,A p→ D i p} (hf:∀ i,a.Map (d i) (f i)) :
    a.Map (pi d) (fun p v i => f i p v):= fun _ _ h i => hf i h
public instance {d:∀ i,Sheets (D i)} [∀ i p,AddCommGroup (D i p)] [∀ i,(d i).Additive] :
    (pi d).Additive where
  zero _ i:= (d i).good_zero _
  add _ _ _ h g i:= (h i).add (g i)
  neg _ _ h i:= (h i).neg
theorem _root_.OAT.Geom.pull_prod {R:Site} (f:Geom R S)
    (a:Sheets A) (b:Sheets B) :
    f.pullSheets (a.prod b) = (f.pullSheets a).prod (f.pullSheets b) :=
  eq_of_le ((f.pull_map (map_fst a b)).pair (f.pull_map (map_snd a b)))
theorem _root_.OAT.Geom.pull_pi {R:Site} (f:Geom R S)
    (d:∀ i,Sheets (D i)) :
    f.pullSheets (pi d) = pi (fun i => f.pullSheets (d i)) :=
  eq_of_le (Map.pi fun i => f.pull_map (map_eval d i))
end Sheets
end OAT
end
end

-- Curves.Integrals.Basic
section
section
noncomputable section
open Set Topology Filter
namespace OAT.Curves
open Analytic
public class IsAnalyticCurve (C:Type*) [TopologicalSpace C] [Plots C]:Prop where
  charts (x:C):∃ e:Chart C ℂ,x ∈ e.source
variable {C:Type*} [TopologicalSpace C] [Plots C]
public instance:IsAnalyticCurve ℂ:= ⟨fun _ => ⟨RegChart.refl ..,mem_univ _⟩⟩
theorem isAnalyticCurve_iff:IsAnalyticCurve C ↔ PureDim C 1:= by
  constructor
  · intro h x
    obtain ⟨e,hx⟩:= h.charts x
    exact (e.hasDim_iff hx).mp (pureDim_complex _)
  · intro h
    constructor
    intro x
    obtain ⟨e,hx⟩:= h x
    obtain ⟨L:Cn 1 ≃L[ℂ] ℂ⟩:= FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
      (𝕜:= ℂ) (E:= Cn 1) (F:= ℂ) (by simp [Cn])
    refine ⟨e.trans (Chart.ofCLE L),?_⟩
    simpa using hx
namespace IsAnalyticCurve
theorem of_isOpen [h:IsAnalyticCurve C] {U:Set C} (hU:IsOpen U) :
    IsAnalyticCurve U :=
  isAnalyticCurve_iff.mpr ((isAnalyticCurve_iff.mp h).subtype hU)
variable [IsAnalyticCurve C]
theorem disk (x:C) {U:Set C} (hU:U ∈ 𝓝 x) :
    ∃ (e:Chart C ℂ) (r:ℝ),x ∈ e.source ∧ e.source ⊆ U ∧
      e.target = Metric.ball (e x) r:= by
  obtain ⟨f,hx⟩:= charts x
  have hf:f.target ∩ (f.symm ⁻¹' U) ∈ 𝓝 (f x):= inter_mem
    (f.open_target.mem_nhds (f.map_source hx))
    ((f.symm.continuousAt (f.map_source hx)) (by rwa [f.left_inv hx]))
  obtain ⟨r,hr,h⟩:= Metric.mem_nhds_iff.mp hf
  refine ⟨(f.symm.restr (Metric.ball (f x) r)).symm,r,?_,?_,?_⟩
  · simpa [Metric.isOpen_ball.interior_eq] using And.intro hx hr
  · simp only [RegChart.symm_source,RegChart.restr_target,RegChart.symm_target,
      RegChart.symm_symm,Metric.isOpen_ball.interior_eq]
    rintro y ⟨hy,hfy⟩
    have:f.symm (f y) ∈ U:= (h hfy).2
    rwa [f.left_inv hy] at this
  · simp only [RegChart.symm_target,RegChart.restr_source,
      Metric.isOpen_ball.interior_eq]
    exact inter_eq_self_of_subset_right (h.trans inter_subset_left)
theorem locally:LocallyPathConnectedSpace C:= by
  refine ⟨fun x => ⟨fun U => ⟨fun hU => ?_,?_⟩⟩⟩
  · obtain ⟨e,_,hx,hsub,ht⟩:= disk x hU
    refine ⟨e.source,⟨e.open_source.mem_nhds hx,?_⟩,hsub⟩
    have he:Convex ℝ e.target:= ht ▸ convex_ball ..
    have:= (he.isPathConnected ⟨_,e.map_source hx⟩).image' e.symm.regOn.continuousOn
    rw [← show _ = e.source from e.symm.image_source_eq_target]; exact this
  · rintro ⟨_,⟨h,_⟩,h'⟩
    exact mem_of_superset h h'
end IsAnalyticCurve
theorem chart_const {e:Chart C ℂ} (hc:IsPreconnected e.target)
    {g:C→ ℂ}
    (hd:∀ (p:ℂ→ C) z,p z ∈ e.source→ HolAt p z →
      HasDerivAt (fun t => g (p t)) 0 z)
    {x y:C} (hx:x ∈ e.source) (hy:y ∈ e.source) :
    g x = g y:= by
  have h:∀ z ∈ e.target,HasDerivAt (fun t => g (e.symm t)) 0 z :=
    fun _ hz => hd _ _ (e.map_target hz) (e.symm_regAt hz)
  have:= e.open_target.is_const_of_deriv_eq_zero hc
    (fun _ hz => (h _ hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => (h _ hz).deriv) (e.map_source hx) (e.map_source hy)
  rwa [e.left_inv hx,e.left_inv hy] at this
section
variable [IsAnalyticCurve C] {x:C}
theorem PathFn.const_of_deriv_zero {F:PathFn x ℂ}
    (h:∀ ⦃y⦄ (γ:πpath x y),HasPathDerivAt F γ (fun _ _ => 0))
    {y} (γ:πpath x y):F γ = F (.refl x):= by
  have:LocallyPathConnectedSpace C:= IsAnalyticCurve.locally
  apply constant
  intro y γ
  obtain ⟨g,hg,_⟩:= h γ
  obtain ⟨e,_,hy,hsub,ht⟩:= IsAnalyticCurve.disk y hg.exists_eventually
  apply hg.congr
  filter_upwards [e.open_source.mem_nhds hy] with z hz
  refine (chart_const ?_ ?_ hz hy).trans hg.self
  · exact ht ▸ (convex_ball ..).isPreconnected
  · intro p t hpt hp
    obtain ⟨δ,hδ⟩:= hsub hpt
    exact (h _).deriv hδ hp rfl
theorem PathFn.unique (F G:PathFn x ℂ)
    (hx:F (.refl x) = G (.refl x))
    (h:∀ ⦃y⦄ (γ:πpath x y),∃ ω,HasPathDerivAt F γ ω ∧ HasPathDerivAt G γ ω)
    {y} (γ:πpath x y):F γ = G γ:= by
  rw [← sub_eq_zero]
  refine (const_of_deriv_zero (F:= fun _ δ => F δ - G δ) ?_ γ).trans (sub_eq_zero.mpr hx)
  intro y δ
  obtain ⟨_,h₁,h₂⟩:= h δ
  simpa using h₁.sub h₂
theorem PathFn.unique_all {F G:PathFn x ℂ}
    (hx:F (.refl x) = G (.refl x))
    (h:∀ ⦃y⦄ (γ:πpath x y),∃ ω,HasPathDerivAt F γ ω ∧ HasPathDerivAt G γ ω) :
    ∀ ⦃y⦄ (γ:πpath x y),F γ = G γ :=
  fun _ γ => unique F G hx h γ
end
namespace Iterated
public def rhs (s:List (OneForm C)→ ℂ) (l:List (OneForm C)) (p:ℂ→ C) (z:ℂ):ℂ :=
  match l with
  | [] => 0
  | ω :: t => ω.eval p z * s t
public def Solves (g:C→ List (OneForm C)→ ℂ) (x:C):Prop :=
  ∀ ⦃p z⦄,p z = x→ HolAt p z→ ∀ l,
    HasDerivAt (fun t => g (p t) l) (rhs (g x) l p z) z
private theorem disk_solution
    (p:ℂ→ C) (B:Set ℂ) (hB:∃ a r,B = Metric.ball a r) (hp:HolOn p B)
    (z₀:ℂ) (s:List (OneForm C)→ ℂ) :
    ∃ f:ℂ→ List (OneForm C)→ ℂ,f z₀ = s ∧
      ∀ l z,z ∈ B→ HasDerivAt (fun t => f t l) (rhs (f z) l p z) z:= by
  let D:= {g:ℂ→ ℂ // DifferentiableOn ℂ g B}
  have step (g:D) (ω:OneForm C) (c:ℂ) :
      ∃ h:D,h.1 z₀ = c ∧ ∀ z ∈ B,HasDerivAt h.1 (ω.eval p z * g.1 z) z:= by
    have hd:DifferentiableOn ℂ (fun z => ω.eval p z * g.1 z) B :=
      (fun z hz =>
        (ω.analytic (hp hz)).differentiableAt.differentiableWithinAt.mul (g.2 z hz))
    obtain ⟨a,r,rfl⟩:= hB
    obtain ⟨h,h₀,hh⟩:= hd.isExactOn_ball.with_val_at z₀ c
    exact ⟨⟨h,fun z hz => (hh z hz).differentiableAt.differentiableWithinAt⟩,h₀,hh⟩
  choose stepFn init der using step
  let f:List (OneForm C)→ D:= List.rec
    ⟨fun _ => s [],differentiableOn_const _⟩
    (fun ω t g => stepFn g ω (s (ω :: t)))
  refine ⟨fun z l => (f l).1 z,?_,?_⟩
  · funext l
    cases l with
    | nil => rfl
    | cons ω t => exact init (f t) ω _
  · rintro (_|⟨ω,t⟩) z hz
    · exact hasDerivAt_const ..
    · exact der (f t) ω _ z hz
private theorem domain {e:Chart C ℂ} (ht:∃ a r,e.target = Metric.ball a r) :
    LocalSolve.IsDomain (S:= fun _ => _) Solves e.source:= by
  constructor
  · intro x hx s
    obtain ⟨f,hfx,hf⟩:= disk_solution e.symm e.target ht e.symm.regOn (e x) s
    refine ⟨fun y => f (e y),?_,hfx⟩
    rintro _ hy p z rfl hp l
    let q:= fun t => e (p t)
    have hq:AnalyticAt ℂ q z:= ((e.regAt hy).comp hp).analyticAt
    have hqz:q z ∈ e.target:= e.map_source hy
    have eq:p =ᶠ[𝓝 z] e.symm ∘ q :=
      (hp.continuousAt.tendsto.eventually (e.eventually_left_inv hy)).mono fun _ h => h.symm
    have dr:rhs (f (q z)) l p z = rhs (f (q z)) l e.symm (q z) * deriv q z:= by
      cases l with
      | nil => simp [rhs]
      | cons ω t =>
        simp only [rhs]
        rw [ω.congr hp eq,ω.comp (e.symm_regAt hqz) hq]
        ring
    rw [dr]
    exact (hf l _ hqz).comp z hq.differentiableAt.hasDerivAt
  · intro f g hf hg x hx he y hy
    funext l
    have aux (l:List (OneForm C)) (hr:∀ p z,p z ∈ e.source →
        rhs (f (p z)) l p z = rhs (g (p z)) l p z) (y) (hy:y ∈ e.source) :
        f y l = g y l:= by
      have hc:IsPreconnected e.target:= by
        obtain ⟨a,r,eq⟩:= ht
        exact eq ▸ (convex_ball ..).isPreconnected
      rw [← sub_eq_zero,chart_const (g:= fun y => f y l - g y l) hc _ hy hx,he,sub_self]
      intro p z hzp hp
      have:= (hf _ hzp rfl hp l).sub (hg _ hzp rfl hp l)
      rw [hr p z hzp,sub_self] at this
      exact this
    induction l generalizing y with
    | nil => exact aux [] (fun _ _ _ => rfl) y hy
    | cons ω l ih =>
      exact aux _ (fun p z h => by simp [rhs,ih (p z) h]) y hy
public def ode [IsAnalyticCurve C]:LocalSolve C (fun _ => List (OneForm C)→ ℂ) where
  ok:= Solves
  domains x _ h hx:= by
    obtain ⟨e,r,hxe,hsub,ht⟩:= IsAnalyticCurve.disk x (h.mem_nhds hx)
    exact ⟨e.source,hxe,e.open_source,hsub,domain ⟨_,r,ht⟩⟩
public def initial:List (OneForm C)→ ℂ
  | [] => 1
  | _ :: _ => 0
end Iterated
open Iterated
variable {x y:C}
open Classical in
public def iteratedIntegral (γ:πpath x y):List (OneForm C)→ ℂ :=
  if _:IsAnalyticCurve C then ode.transport γ initial else 0
variable [IsAnalyticCurve C]
theorem iteratedIntegral_eq (γ:πpath x y) :
    iteratedIntegral γ = ode.transport γ initial :=
  dif_pos (show IsAnalyticCurve C from inferInstance)
theorem iteratedIntegral_refl (x:C) :
    iteratedIntegral (.refl x) = initial:= by
  rw [iteratedIntegral_eq,LocalSolve.transport_refl]
@[simp] theorem iteratedIntegral_refl_cons (x:C) (ω:OneForm C) (l) :
    iteratedIntegral (.refl x) (ω :: l) = 0:= by rw [iteratedIntegral_refl]; rfl
theorem iteratedIntegral_deriv (γ:πpath x y) (l) :
    HasPathDerivAt (fun _ δ => iteratedIntegral δ l) γ (rhs (iteratedIntegral γ) l):= by
  obtain ⟨U,hy,hU,_,h⟩:= ode.domains y univ isOpen_univ (mem_univ y)
  obtain ⟨g,hg,init⟩:= h.existence y hy (iteratedIntegral γ)
  refine ⟨fun x => g x l,⟨U,hU.mem_nhds hy,?_⟩,?_⟩
  · intro _ p hp
    beta_reduce
    rw [iteratedIntegral_eq,LocalSolve.transport_trans,← iteratedIntegral_eq,
      ← init,ode.transport_solution p hU hp hg]
  · rw [← init]
    exact fun _ _ e hp => hg y hy e hp l
theorem iteratedIntegral_deriv_cons (γ:πpath x y) (ω:OneForm C) (l) :
    HasPathDerivAt (fun _ δ => iteratedIntegral δ (ω :: l)) γ
      (fun p z => ω.eval p z * iteratedIntegral γ l) :=
  iteratedIntegral_deriv γ _
@[simp] theorem iteratedIntegral_nil (γ:πpath x y) :
    iteratedIntegral γ [] = 1:= by
  refine (PathFn.const_of_deriv_zero
    (fun _ δ => iteratedIntegral_deriv δ []) γ).trans ?_
  rw [iteratedIntegral_refl]
  rfl
theorem iteratedIntegral_add (γ:πpath x y) (u:List (OneForm C)) (ω η:OneForm C)
    (v:List (OneForm C)) :
    iteratedIntegral γ (u ++ (ω + η) :: v) =
      iteratedIntegral γ (u ++ ω :: v) + iteratedIntegral γ (u ++ η :: v):= by
  induction u generalizing y with
  | nil =>
    simp only [List.nil_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      exact ⟨_,iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).add (iteratedIntegral_deriv_cons ..)).congr
          (fun _ _ _ _ => by simp [add_mul])⟩
  | cons α u ih =>
    simp only [List.cons_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      exact ⟨_,iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).add (iteratedIntegral_deriv_cons ..)).congr
          (fun _ _ _ _ => by rw [ih,mul_add])⟩
theorem iteratedIntegral_smul (γ:πpath x y) (u:List (OneForm C)) (c:ℂ) (ω:OneForm C)
    (v:List (OneForm C)) :
    iteratedIntegral γ (u ++ (c • ω) :: v) =
      c * iteratedIntegral γ (u ++ ω :: v):= by
  induction u generalizing y with
  | nil =>
    simp only [List.nil_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      exact ⟨_,iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).const_mul c).congr
          (fun _ _ _ _ => by simp [mul_assoc])⟩
  | cons α u ih =>
    simp only [List.cons_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      exact ⟨_,iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).const_mul c).congr
          (fun _ _ _ _ => by rw [ih,mul_left_comm])⟩
public def iteratedSlot (γ:πpath x y) (u v:List (OneForm C)):OneForm C →ₗ[ℂ] ℂ where
  toFun ω:= iteratedIntegral γ (u ++ ω :: v)
  map_add' _ _:= iteratedIntegral_add ..
  map_smul' _ _:= iteratedIntegral_smul ..
section Map
variable {D:Type*} [TopologicalSpace D] [Plots D] [IsAnalyticCurve D]
theorem iteratedIntegral_map (γ:πpath x y) (f:C(C,D)) (hf:∀ x,HolAt f x)
    (l:List (OneForm D)) :
    iteratedIntegral (γ.map f) l = iteratedIntegral γ (l.map (OneForm.pull f hf)):= by
  induction l generalizing y with
  | nil => simp
  | cons ω l ih =>
    simp only [List.map_cons]
    revert y
    apply PathFn.unique_all
    · have:(Path.Homotopic.Quotient.refl x).map f = .refl (f x):= rfl
      simp [this]
    · intro y γ
      refine ⟨_,(iteratedIntegral_deriv_cons ..).map (hf _),
        (iteratedIntegral_deriv_cons ..).congr ?_⟩
      intro p z _ hp
      rw [OneForm.pull_eval _ _ _ hp,ih]
end Map
theorem single_deriv (γ:πpath x y) (ω:OneForm C) :
    HasPathDerivAt (fun _ δ => iteratedIntegral δ [ω]) γ ω.eval :=
  (iteratedIntegral_deriv_cons γ ω []).congr fun _ _ _ _ => by simp
theorem single_trans {z:C} (γ:πpath x y) (δ:πpath y z) (ω:OneForm C) :
    iteratedIntegral (γ.trans δ) [ω] = iteratedIntegral γ [ω] + iteratedIntegral δ [ω]:= by
  revert z
  apply PathFn.unique_all
  · simp
  · intro _ δ
    exact ⟨_,(single_deriv ..).along,
      ((HasPathDerivAt.const ..).add (single_deriv ..)).congr
        (fun _ _ _ _ => by simp)⟩
omit [IsAnalyticCurve C] in
theorem pathDeriv_of_hol (f:C→ ℂ) (hf:∀ x,HolAt f x) (γ:πpath x y) :
    HasPathDerivAt (fun z _ => f z) γ (OneForm.d f hf).eval:= by
  refine ⟨f,⟨_,univ_mem,fun _ _ _ => rfl⟩,fun p z _ hp => ?_⟩
  rw [OneForm.d_eval _ _ hp]
  exact ((hf _).comp hp).analyticAt.differentiableAt.hasDerivAt
theorem single_d (γ:πpath x y) (f:C→ ℂ) (hf:∀ x,HolAt f x) :
    iteratedIntegral γ [OneForm.d f hf] = f y - f x:= by
  revert y
  apply PathFn.unique_all
  · simp
  · intro y γ
    exact ⟨_,single_deriv ..,
      ((pathDeriv_of_hol f hf γ).sub (.const ..)).congr (fun _ _ _ _ => by simp)⟩
theorem exists_primitive [ConnectedSpace C] (x:C) (ω:OneForm C)
    (h:∀ γ:πpath x x,iteratedIntegral γ [ω] = 0) :
    ∃ f,∃ hf,OneForm.d f hf = ω:= by
  have:LocallyPathConnectedSpace C:= IsAnalyticCurve.locally
  have hpc:PathConnectedSpace C:= .of_locallyPathConnectedSpace
  let γ (y:C):πpath x y:= .mk (PathConnectedSpace.somePath x y)
  let f y:= iteratedIntegral (γ y) [ω]
  have u {y} (δ:πpath x y):iteratedIntegral δ [ω] = f y:= by
    apply add_right_cancel (b:= iteratedIntegral (γ y).symm [ω])
    simp only [f,← single_trans,h]
  have der (p:ℂ→ C) z (hp:HolAt p z) :
      HasDerivAt (fun t => f (p t)) (ω.eval p z) z :=
    (single_deriv (γ (p z)) ω).deriv ⟨_,univ_mem,fun _ _ _ => u _⟩ hp rfl
  have hf y:HolAt f y:= by
    obtain ⟨e,hy⟩:= IsAnalyticCurve.charts y
    rw [← e.left_inv hy]; dsimp only [HolAt]
    rw [← e.symm.regAt_comp_iff le_rfl (e.map_source hy)]; change HolAt _ _; rw [holAt_iff]
    have hd:DifferentiableOn ℂ (f ∘ e.symm) e.target :=
      fun z hz => (der _ _ (e.symm_regAt hz)).differentiableAt.differentiableWithinAt
    exact hd.analyticOnNhd e.open_target _ (e.map_source hy)
  refine ⟨f,hf,?_⟩
  apply OneForm.ext; intro p z hp
  rw [OneForm.d_eval _ _ hp]
  exact (der p z hp).deriv
end OAT.Curves
end
end
end

-- Curves.ShrinkSpec
section
section
noncomputable section
open Polynomial TensorProduct
namespace OAT.Curves
public def GeoConn (k A:Type) [Field k] [CommRing A] [Algebra k A]:Prop :=
  ∀ (K:Type) [Field K] [Algebra k K],ConnectedSpace (PrimeSpectrum (K ⊗[k] A))
variable {k A:Type} [Field k] [CommRing A] [Algebra k A]
public structure Projection (k A:Type) [Field k] [CommRing A] [Algebra k A] where
  t:A
  finite:(aeval (R:= k) t).Finite
  L:Line k
  B:Cover L
  [alg:Algebra A B]
  [tower:IsScalarTower k A B]
  t_map:algebraMap A B t = B.t
  away:IsLocalization.Away (aeval t L.d) B
  good:L.d.eval 0 ≠ 0
  one:L.d.eval 1 = 0
  neg_one:L.d.eval (-1) = 0
public noncomputable instance _inst_2ecc_alg_1:{k A:Type}→ [inst:Field.{0} k]→ [inst_1:CommRing.{0} A]→ [inst_2:Algebra.{0,0} k A]→ (self:OAT.Curves.Projection k A)→ Algebra.{0,0} A self.B.carrier:= @_root_.OAT.Curves.Projection.alg
public noncomputable instance _inst_2ecc_tower_2:∀ {k A:Type} [inst:Field.{0} k] [inst_1:CommRing.{0} A] [inst_2:Algebra.{0,0} k A] (self:OAT.Curves.Projection k A),IsScalarTower.{0,0,0} k A self.B.carrier:= @_root_.OAT.Curves.Projection.tower
namespace Projection
variable (P:Projection k A)
public def s:A:= aeval P.t P.L.d
public instance:IsLocalization.Away P.s P.B:= P.away
variable {K:Type} [Field K] {ι:k →+* K}
public def z (x:Sol ι A):= x P.t
@[simp]
lemma z_restrict (y:Sol ι P.B) :
    P.z (y.restrict A) = P.B.z y:= by
  rw [z,Sol.restrict_apply,P.t_map]; rfl
lemma apply_s (x:Sol ι A) :
    x P.s = P.L.d.eval₂ ι (P.z x):= by
  let:= ι.toAlgebra
  change Sol.equivAlgHom x (aeval _ _) = aeval (P.z x) _
  rw [← aeval_algHom_apply]; rfl
lemma ne_zero_of_z {x:Sol ι A} (h:P.z x = 0):x P.s ≠ 0:= by
  rw [P.apply_s,h,← map_zero ι,eval₂_at_apply]
  exact ι.injective.ne P.good
section
variable [Algebra k[X] A] [IsScalarTower k k[X] A]
private lemma z_eq (h:algebraMap k[X] A X = P.t) :
    P.z (ι:= ι) = Sol.polynomialEquiv ι ∘ Sol.restrict k[X]:= by
  funext x
  simp only [z,Function.comp_apply,Sol.polynomialEquiv_apply,Sol.restrict_apply,h]
end
lemma finite_fiber (a:K):{x:Sol ι A | P.z x = a}.Finite:= by
  let:= (aeval (R:= k) P.t).toRingHom.toAlgebra
  let:IsScalarTower k k[X] A:= .of_algebraMap_eq (fun a => (aeval P.t |>.commutes a).symm)
  let:Module.Finite k[X] A:= P.finite
  simp_rw [P.z_eq (aeval_X ..),Function.comp_apply,← Equiv.eq_symm_apply]
  exact Sol.finite_restrictFiber ..
variable (σ:k →+* ℂ)
lemma isProperMap:IsProperMap (P.z (ι:= σ)):= by
  let:= (aeval (R:= k) P.t).toRingHom.toAlgebra
  let:IsScalarTower k k[X] A:= .of_algebraMap_eq (fun a => (aeval P.t |>.commutes a).symm)
  let:Module.Finite k[X] A:= P.finite
  rw [P.z_eq (aeval_X ..)]
  exact (Sol.polynomialHomeo σ).isProperMap.comp (Sol.isProperMap_restrict _)
lemma mem_poles (x:Sol σ A):P.z x ∈ P.L.poles σ ↔ x P.s = 0:= by
  rw [P.apply_s,P.L.mem_poles]
lemma range_restrict :
    Set.range (Sol.restrict A (ι:= σ) (B:= P.B)) = P.z ⁻¹' U (P.L.poles σ):= by
  rw [Sol.range_restrict_away P.s]
  ext; simp [P.mem_poles]
lemma finite_compl :
    (Set.range (Sol.restrict A (ι:= σ) (B:= P.B)))ᶜ.Finite:= by
  rw [P.range_restrict,← Set.preimage_compl,U,compl_compl]
  exact (P.L.poles σ).finite_toSet.preimage' fun z _ => P.finite_fiber z
lemma one_mem_poles:1 ∈ P.L.poles σ:= by
  rw [P.L.mem_poles,← map_one σ,eval₂_at_apply,P.one,map_zero]
lemma neg_one_mem_poles:-1 ∈ P.L.poles σ:= by
  rw [P.L.mem_poles,← map_one σ,← map_neg,eval₂_at_apply,P.neg_one,map_zero]
lemma two_le_poles:2 ≤ (P.L.poles σ).card :=
  Finset.one_lt_card.mpr ⟨_,P.one_mem_poles σ,_,P.neg_one_mem_poles σ,by norm_num⟩
end Projection
public class Shrinking:Prop where
  projection (k A:Type) [Field k] [CharZero k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (S:Finset (MaximalSpectrum A)) :
    ∃ P:Projection k A,∀ m ∈ S,P.t ∈ m.asIdeal
  inside (k:Type) {A:Type} [Field k] [CharZero k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (p:Ideal A) [p.IsPrime] (x:A) (hx:x ∉ p) :
    ∃ (L:Line k) (B:Cover L) (_:Algebra A B) (s:A),
      IsScalarTower k A B ∧ IsLocalization.Away s B ∧ x ∣ s ∧ s ∉ p
lemma Shrinking.rational [Shrinking] [CharZero k] [SmoothCurve k A]
    (S:Finset (Sol (RingHom.id k) A)) :
    ∃ P:Projection k A,∀ x ∈ S,P.z x = 0:= by
  classical
  let m (x:Sol (RingHom.id k) A):MaximalSpectrum A :=
    ⟨RingHom.ker x,RingHom.ker_isMaximal_of_surjective x fun a => ⟨_,x.commutes a⟩⟩
  obtain ⟨P,h⟩:= Shrinking.projection k A (S.image m)
  exact ⟨P,fun x hx => h (m x) (Finset.mem_image_of_mem m hx)⟩
open Analytic Topology
public class CurveTopo:Prop where
  chart {k A:Type} [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] {σ:k →+* ℂ} (x:Sol σ A) :
    ∃ e:Chart (Sol σ A) ℂ,x ∈ e.source
  loc {k:Type} (A:Type) [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (σ:k →+* ℂ) :
    LocallyPathConnectedSpace (Sol σ A)
  finite {k A:Type} [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] {σ:k →+* ℂ} {X:Type} [TopologicalSpace X]
      (f:C(X,Sol σ A)) (hf:IsOpenEmbedding f) (hfin:(Set.range f)ᶜ.Finite) :
    DenseRange f ∧ (ConnectedSpace X ↔ ConnectedSpace (Sol σ A)) ∧
    ∀ x y:X,Function.Surjective (fun p:πpath x y => p.map f)
public class CurveConn:Prop where
  iff_connected {k:Type} (A:Type) [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (σ:k →+* ℂ) :
    GeoConn k A ↔ ConnectedSpace (Sol σ A)
variable [SmoothCurve k A]
lemma GeoConn.connected [CurveConn] (h:GeoConn k A) (σ:k →+* ℂ) :
    ConnectedSpace (Sol σ A) :=
  (CurveConn.iff_connected A σ).mp h
lemma GeoConn.pathConnected [CurveConn] [CurveTopo] (h:GeoConn k A) (σ:k →+* ℂ) :
    PathConnectedSpace (Sol σ A):= by
  have:= CurveTopo.loc A σ
  exact pathConnectedSpace_iff_connectedSpace.mpr (h.connected σ)
namespace Projection
variable [CurveTopo] (P:Projection k A) (σ:k →+* ℂ)
lemma denseRange:DenseRange (Sol.restrict A (B:= P.B) (ι:= σ)) :=
  (CurveTopo.finite (Sol.restrictC A) (Sol.isOpenEmbedding_restrict_away P.B P.s)
    (P.finite_compl σ)).1
lemma connected_iff:ConnectedSpace (Sol σ P.B) ↔ ConnectedSpace (Sol σ A) :=
  (CurveTopo.finite (Sol.restrictC A) (Sol.isOpenEmbedding_restrict_away P.B P.s)
    (P.finite_compl σ)).2.1
lemma surjective_path (x y:Sol σ P.B) :
    Function.Surjective (fun p:πpath x y => p.map (Sol.restrictC A)) :=
  (CurveTopo.finite (Sol.restrictC A) (Sol.isOpenEmbedding_restrict_away P.B P.s)
    (P.finite_compl σ)).2.2 x y
include σ in
lemma geoConn_iff [CurveConn]:GeoConn k P.B ↔ GeoConn k A:= by
  rw [CurveConn.iff_connected _ σ,CurveConn.iff_connected A σ,P.connected_iff]
end Projection
end OAT.Curves
end
end
end

-- Deep.Lisse.Operations
section
section
noncomputable section
namespace OAT
open CategoryTheory
variable {S:Site} {U V:S.Obj}
variable {A:S.pt→ Type*} {B:S.pt→ Type*} {C:S.pt→ Type*}
  {a:Sheets A} {b:Sheets B} {c:Sheets C}
variable {ι:Type*} [Finite ι] {D:ι→ S.pt→ Type*} {d:∀ i,Sheets (D i)}
variable {I:Type*} {J:Type*}
variable {R:Site}
namespace Sheets
theorem isLocal_const (S:Site) (I:Type*):(const S I).IsLocal:= by
  intro p
  obtain ⟨U,x⟩:= S.inhabited p
  exact ⟨U,x.some,fun _ _ => .refl I,fun i => global_const S i U⟩
theorem lisse_const (S:Site) (I:Type*) [Finite I]:(const S I).Lisse :=
  ⟨isLocal_const _ _,fun _ => inferInstance⟩
public def Frame.prod (e:a.Frame U I) (f:b.Frame U J):(a.prod b).Frame U (I × J) where
  equiv p x:= (e p x).prodCongr (f p x)
  good ij:= ⟨e.good ij.1,f.good ij.2⟩
theorem IsLocal.prod (ha:a.IsLocal) (hb:b.IsLocal):(a.prod b).IsLocal :=
  of_frames fun p => by
    obtain ⟨U,x,e,-⟩:= ha.frame p
    obtain ⟨V,y,g,f,-⟩:= hb.refine_frame x
    exact ⟨V,y,_,⟨(e.res g).prod f⟩⟩
theorem Lisse.prod (ha:a.Lisse) (hb:b.Lisse):(a.prod b).Lisse where
  isLocal:= ha.isLocal.prod hb.isLocal
  finite p:= have:= ha.finite p; have:= hb.finite p; inferInstance
public def Frame.pi {M:ι→ Type*} (e:∀ i,(d i).Frame U (M i)) :
    (pi d).Frame U (∀ i,M i) where
  equiv p x:= Equiv.piCongrRight fun i => e i p x
  good m i:= (e i).good (m i)
theorem family_frame (hd:∀ i,(d i).IsLocal) (p:S.pt) :
    ∃ (U:S.Obj) (x:S.ptOver U p) (e:∀ i,(d i).Frame U (D i p)),
      ∀ i,e i p x = .refl _:= by
  choose V y e he using fun i => (hd i).frame p
  obtain ⟨U,x,f,h⟩:= S.refine_family y
  exact ⟨U,x,fun i => (e i).res (f i),fun i => by simp [Frame.res,h,he]⟩
theorem IsLocal.pi (hd:∀ i,(d i).IsLocal):(pi d).IsLocal :=
  of_frames fun p => let ⟨_,x,e,_⟩:= family_frame hd p; ⟨_,x,_,⟨.pi e⟩⟩
theorem Lisse.pi (hd:∀ i,(d i).Lisse):(pi d).Lisse where
  isLocal:= IsLocal.pi fun i => (hd i).isLocal
  finite p:= have:= fun i => (hd i).finite p; inferInstance
public def Frame.pull (e:a.Frame U I) (f:Geom R S) {V:R.Obj} (u:(f.overS U).Sec V) :
    (f.pullSheets a).Frame V I where
  equiv p x:= e (f p) (u p x)
  good i:= f.pull_good u.good (e.good i)
theorem IsLocal.pull (ha:a.IsLocal) (f:Geom R S):(f.pullSheets a).IsLocal :=
  of_frames fun p => by
    obtain ⟨U,x,e,-⟩:= ha.frame (f p)
    obtain ⟨V,y,u,hu,-⟩:= (f.overS U).exists_good x
    exact ⟨V,y,_,⟨e.pull f (mkSec _ u hu)⟩⟩
theorem Lisse.pull (ha:a.Lisse) (f:Geom R S):(f.pullSheets a).Lisse :=
  ⟨ha.isLocal.pull f,fun p => ha.finite (f p)⟩
end Sheets
namespace Site.FPath
variable {p q:S.pt}
open Sheets
theorem tr_prod (g:S.FPath p q) (ha:a.Lisse) (hb:b.Lisse) :
    g.tr (ha.prod hb) = (g.tr ha).prodCongr (g.tr hb):= by
  ext v:1
  exact Prod.ext (g.tr_map (ha.prod hb) ha (map_fst a b) v).symm
    (g.tr_map (ha.prod hb) hb (map_snd a b) v).symm
theorem tr_pi (g:S.FPath p q) (hd:∀ i,(d i).Lisse) :
    g.tr (Lisse.pi hd) = Equiv.piCongrRight (fun i => g.tr (hd i)):= by
  ext v i
  exact (g.tr_map (Lisse.pi hd) (hd i) (map_eval d i) v).symm
theorem tr_map₂ (g:S.FPath p q) (ha:a.Lisse) (hb:b.Lisse) (hc:c.Lisse)
    {f:∀ r,A r→ B r→ C r} (hf:a.Map₂ b c f) (v:A p) (w:B p) :
    g.tr hc (f p v w) = f q (g.tr ha v) (g.tr hb w):= by
  simpa [tr_prod _ ha hb] using g.tr_map (ha.prod hb) hc hf.uncurry (v,w)
variable [∀ p,AddCommGroup (A p)] [hadd:a.Additive] in
public def trAdd (g:S.FPath p q) (ha:a.Lisse):A p ≃+ A q :=
  ⟨g.tr ha,g.tr_map₂ ha ha ha hadd.add⟩
@[simp] theorem trAdd_toEquiv [∀ p,AddCommGroup (A p)] [a.Additive]
    (g:S.FPath p q) (ha:a.Lisse):(g.trAdd ha).toEquiv = g.tr ha:= rfl
theorem tr_congr (g:S.FPath p q) {a':Sheets A} (e:a = a') (ha:a.Lisse) (ha':a'.Lisse) :
    g.tr ha = g.tr ha':= by subst a'; rfl
theorem tr_global (g:S.FPath p q) (ha:a.Lisse)
    {s:∀ r,A r} (hs:a.Global s):g.tr ha (s p) = s q :=
  g.tr_hom (lisse_const S Unit) ha (mkGlobal a s hs) ()
@[simp]
theorem tr_const (g:S.FPath p q) (I:Type*) [Finite I] :
    g.tr (lisse_const S I) = .refl _:= by
  ext i
  exact g.tr_global _ (global_const S i)
end Site.FPath
namespace Geom
open Site.FPath
variable (f:Geom R S) {p q r:R.pt}
public def sendPath (g:R.FPath p q):S.FPath (f p) (f q) where
  test t:= g.tr (t.lisse.pull f)
  natural {_ _} k v:= g.tr_hom _ _ (f.pullHom k) v
@[simp]
theorem sendPath_tr (g:R.FPath p q) (ha:a.Lisse) :
    (f.sendPath g).tr ha = g.tr (ha.pull f):= by
  ext v
  apply (ha.model.equiv (f q)).injective
  simp only [Site.FPath.tr,sendPath,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact g.tr_map (ha.pull f) (ha.model.test.lisse.pull f) (f.pull_map ha.model.to_map) v
@[simp]
theorem sendPath_refl (p:R.pt):f.sendPath (.refl p) = .refl _:= by apply Site.FPath.ext; simp
@[simp]
theorem sendPath_symm (g:R.FPath p q) :
    f.sendPath g.symm = (f.sendPath g).symm:= by apply Site.FPath.ext; simp
theorem sendPath_trans (g:R.FPath p q) (h:R.FPath q r) :
    f.sendPath (g.trans h) = (f.sendPath g).trans (f.sendPath h):= by apply Site.FPath.ext; simp
theorem sendPath_comp {T:Site} (e:Geom S T) (g:R.FPath p q) :
    (e.comp f).sendPath g = e.sendPath (f.sendPath g):= by
  apply Site.FPath.ext
  intros
  erw [sendPath_tr,sendPath_tr,sendPath_tr]
  exact g.tr_congr (e.pull_comp f _) _ _
theorem sendPath_id (g:R.FPath p q):(id R).sendPath g = g:= by
  apply Site.FPath.ext
  intros
  rw [sendPath_tr]
  exact g.tr_congr (pull_id _) _ _
end Geom
end OAT
end
end
end

-- Curves.ComparisonSpec
section
section
noncomputable section
open KaehlerDifferential TensorProduct
namespace OAT.Curves
open Analytic
variable {k A:Type} [Field k] [CommRing A] [Algebra k A]
  {ι:k →+* ℂ} {x y:Sol ι A}
public def regularWord (γ:πpath x y) (w:List Ω[A⁄k]):ℂ :=
  iteratedIntegral γ (w.map (oneForm ι))
lemma analyticCurve [CurveTopo] [SmoothCurve k A]:IsAnalyticCurve (Sol ι A) :=
  ⟨CurveTopo.chart⟩
namespace regularWord
variable [IsAnalyticCurve (Sol ι A)]
@[simp]
lemma nil (γ:πpath x y):regularWord γ [] = 1 :=
  iteratedIntegral_nil γ
lemma single_trans {z:Sol ι A} (γ:πpath x y) (δ:πpath y z) (w) :
    regularWord (γ.trans δ) [w] = regularWord γ [w] + regularWord δ [w] :=
  Curves.single_trans γ δ _
@[simp]
lemma single_d (γ:πpath x y) (a:A) :
    regularWord γ [D k A a] = y a - x a:= by
  rw [regularWord,List.map_cons,List.map_nil,oneForm_D,Curves.single_d]
public def slot (γ:πpath x y) (u v:List Ω[A⁄k]) :
    Ω[A⁄k] →ₛₗ[ι] ℂ :=
  (iteratedSlot γ (u.map (oneForm ι)) (v.map (oneForm ι))).comp (oneForm ι)
@[simp]
lemma slot_apply (γ:πpath x y) (u v:List Ω[A⁄k]) (w) :
    slot γ u v w = regularWord γ (u ++ w :: v):= by
  rw [regularWord,List.map_append]
  rfl
lemma add (γ:πpath x y) (u:List Ω[A⁄k]) (s t:Ω[A⁄k]) (v:List Ω[A⁄k]) :
    regularWord γ (u ++ (s+t) :: v) =
    regularWord γ (u ++ s :: v) + regularWord γ (u ++ t :: v):= by
  simp only [← slot_apply,map_add]
lemma smul (γ:πpath x y) (u:List Ω[A⁄k]) (a:k) (s:Ω[A⁄k]) (v:List Ω[A⁄k]) :
    regularWord γ (u ++ (a • s) :: v) =
    ι a * regularWord γ (u ++ s :: v):= by
  simp only [← slot_apply,map_smulₛₗ,smul_eq_mul]
section
variable {K B:Type} [Field K] [CommRing B] [Algebra k K]
  [Algebra k B] [Algebra K B] [IsScalarTower k K B]
  {σ:K →+* ℂ} [IsAnalyticCurve (Sol σ B)] {y z:Sol σ B}
lemma mapTo (γ:πpath y z) (f:A →ₐ[k] B) (g:C(Sol σ B,Sol ι A))
    (h:∀ p a,g p a = p (f a)) (w:List Ω[A⁄k]) :
    regularWord (γ.map g) w = regularWord γ (w.map (omegaMapTo K f)):= by
  let:= f.toRingHom.toAlgebra
  have:IsScalarTower k A B:= .of_algebraMap_eq (fun a => (f.commutes a).symm)
  have:SMulCommClass K A B:= .of_commMonoid ..
  have hg (p):HolAt g p:= by
    refine Sol.regAt_iff.mpr (.of_forall fun q a => ?_)
    simp_rw [h]
    exact Sol.regAt_apply ..
  rw [regularWord,regularWord,iteratedIntegral_map γ g hg,
    List.map_map,List.map_map]
  congr 2
  funext v
  exact (oneForm_map ι σ g hg h v).symm
end
section
variable {B:Type} [CommRing B] [Algebra k B]
  [IsAnalyticCurve (Sol ι B)] {y z:Sol ι B}
lemma comp (γ:πpath y z) (f:A →ₐ[k] B) (w:List Ω[A⁄k]) :
    regularWord (γ.map ⟨_,Sol.continuous_comp f⟩) w =
    regularWord γ (w.map (omegaMap f)) :=
  mapTo γ f _ (fun _ _ => rfl) w
lemma restrict [Algebra A B] [IsScalarTower k A B] (γ:πpath y z) (w:List Ω[A⁄k]) :
    regularWord (γ.map (Sol.restrictC A)) w =
    regularWord γ (w.map (omegaMap (IsScalarTower.toAlgHom k A B))) :=
  comp γ _ w
end
omit [IsAnalyticCurve (Sol ι A)] in
@[simp] lemma cast (γ:πpath x y) {x' y'} (hx:x' = x) (hy:y' = y) (w) :
    regularWord (γ.cast hx hy) w = regularWord γ w:= by subst_vars; simp
end regularWord
section LoopChar
variable {X:Type*} [TopologicalSpace X]
public def loopChars (x:X):Submodule ℂ (πpath x x→ ℂ) where
  carrier:= {f | ∀ p q,f (p.trans q) = f p + f q}
  zero_mem':= by simp
  add_mem':= fun hf hg p q => by simp only [Pi.add_apply,hf p q,hg p q]; abel
  smul_mem':= fun a f hf p q => by simp only [Pi.smul_apply,hf p q,smul_add]
public def LoopChar (x:X):Type _:= loopChars x
deriving AddCommGroup,Module ℂ
namespace LoopChar
variable {x:X}
public instance:FunLike (LoopChar x) (πpath x x) ℂ where
  coe:= Subtype.val
  coe_injective:= Subtype.val_injective
public def mk (f:πpath x x→ ℂ) (h:∀ p q,f (p.trans q) = f p + f q):LoopChar x:= ⟨f,h⟩
lemma ext {f g:LoopChar x} (h:∀ p,f p = g p):f = g:= DFunLike.ext _ _ h
@[simp] lemma mk_apply (f:πpath x x→ ℂ) (h) (p):mk f h p = f p:= rfl
@[simp] lemma trans (f:LoopChar x) (p q):f (p.trans q) = f p + f q:= f.2 p q
@[simp] lemma refl (f:LoopChar x):f (.refl x) = 0:= by
  simpa only [Path.Homotopic.Quotient.refl_trans,left_eq_add] using f.trans (.refl x) (.refl x)
@[simp] lemma zero_apply (p):(0:LoopChar x) p = 0:= rfl
@[simp] lemma add_apply (f g:LoopChar x) (p):(f+g) p = f p + g p:= rfl
@[simp] lemma sub_apply (f g:LoopChar x) (p):(f-g) p = f p - g p:= rfl
@[simp] lemma smul_apply (a:ℂ) (f:LoopChar x) (p):(a • f) p = a * f p:= rfl
public def eval (p:πpath x x):LoopChar x →ₗ[ℂ] ℂ where
  toFun f:= f p
  map_add' _ _:= rfl
  map_smul' _ _:= rfl
@[simp] lemma eval_apply (p:πpath x x) (f):eval p f = f p:= rfl
variable {Y:Type*} [TopologicalSpace Y]
public def pull (g:C(X,Y)) (f:LoopChar (g x)):LoopChar x :=
  mk (fun p => f (p.map g)) <| by
    rintro ⟨p⟩ ⟨q⟩
    rw [← f.trans]
    exact congrArg (fun r => f (.mk r)) (p.map_trans q g.continuous)
@[simp] lemma pull_apply (g:C(X,Y)) (f:LoopChar (g x)) (p):pull g f p = f (p.map g):= rfl
end LoopChar
end LoopChar
namespace HdR
variable [IsAnalyticCurve (Sol ι A)]
public def formIntegral (x:Sol ι A):Ω[A⁄k] →ₛₗ[ι] LoopChar x where
  toFun w:= .mk (fun γ => regularWord γ [w]) (fun p q => regularWord.single_trans p q w)
  map_add' s t:= LoopChar.ext fun γ => regularWord.add γ [] s t []
  map_smul' a s:= LoopChar.ext fun γ => regularWord.smul γ [] a s []
@[simp] lemma formIntegral_apply (x:Sol ι A) (w γ) :
    formIntegral x w γ = regularWord γ [w]:= rfl
public def integral (x:Sol ι A):HdR k A →ₛₗ[ι] LoopChar x :=
  Submodule.liftQ _ (formIntegral x) <| by
    rintro _ ⟨a,rfl⟩
    change formIntegral x (D k A a) = 0
    apply LoopChar.ext; intro _; simp
@[simp] lemma integral_classOf (x:Sol ι A) (w γ) :
    integral x (classOf k A w) γ = regularWord γ [w]:= rfl
end HdR
public class Perfect:Prop where
  equiv_exists {k A:Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
      [Algebra k ℂ] [ConnectedSpace (Sol (algebraMap k ℂ) A)] (x:Sol (algebraMap k ℂ) A) :
    ∃ e:ℂ ⊗[k] HdR k A ≃ₗ[ℂ] LoopChar x,
      ∀ w γ,e (1 ⊗ₜ[k] classOf k A w) γ = regularWord γ [w]
public class PerfectCover:Prop where
  bijective {L:Line ℂ} (B:Cover L)
      [IsAnalyticCurve (Sol (RingHom.id ℂ) B)]
      [ConnectedSpace (Sol (RingHom.id ℂ) B)]
      (x:Sol (RingHom.id ℂ) B) :
    Function.Bijective (HdR.integral x)
theorem classOf_inj [Perfect] [SmoothCurve k A] [ConnectedSpace (Sol ι A)]
    (x:Sol ι A) (s t:Ω[A⁄k])
    (h:∀ γ:πpath x x,regularWord γ [s] = regularWord γ [t]) :
    classOf k A s = classOf k A t:= by
  let:= ι.toAlgebra
  obtain ⟨e,he⟩:= Perfect.equiv_exists x
  apply Module.Flat.tensorProduct_mk_injective k _ ℂ
  change 1 ⊗ₜ[k] _ = 1 ⊗ₜ[k] _
  apply e.injective
  exact LoopChar.ext fun γ => (he s γ).trans ((h γ).trans (he t γ).symm)
theorem Projection.injective_dR [CurveTopo] [Perfect] [SmoothCurve k A]
    (P:Projection k A) (ι:k →+* ℂ) [ConnectedSpace (Sol ι A)] :
    Function.Injective (HdR.map (IsScalarTower.toAlgHom k A P.B)):= by
  intro s t h
  obtain ⟨s,rfl⟩:= classOf_surjective _ _ s
  obtain ⟨t,rfl⟩:= classOf_surjective _ _ t
  rw [HdR.map_classOf,HdR.map_classOf] at h
  have:IsAnalyticCurve (Sol ι A):= analyticCurve
  have:IsAnalyticCurve (Sol ι P.B):= analyticCurve
  have:= (P.connected_iff ι).mpr inferInstance
  obtain ⟨y⟩:= (inferInstance:Nonempty (Sol ι P.B))
  refine classOf_inj ((Sol.restrictC A) y) s t fun γ => ?_
  obtain ⟨γ,rfl⟩:= P.surjective_path ι y y γ
  rw [regularWord.restrict,regularWord.restrict]
  exact congrArg (fun w => HdR.integral y w γ) h
lemma cast_map_map_symm {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e:Y ≃ₜ X) {x y:X} (γ:πpath x y) :
    ((γ.map ⟨_,e.symm.continuous⟩).map ⟨_,e.continuous⟩).cast
      (e.apply_symm_apply x).symm (e.apply_symm_apply y).symm = γ:= by
  obtain ⟨p⟩:= γ
  exact congrArg (fun q => Path.Homotopic.Quotient.mk q) (Path.ext <| funext fun t =>
    e.apply_symm_apply (p t))
lemma regularWord.homeo {K B:Type} [Field K] [CommRing B] [Algebra k K]
    [Algebra k B] [Algebra K B] [IsScalarTower k K B]
    {σ:K →+* ℂ} [IsAnalyticCurve (Sol ι A)] [IsAnalyticCurve (Sol σ B)]
    (γ:πpath x y) (f:A →ₐ[k] B) (e:Sol σ B ≃ₜ Sol ι A)
    (h:∀ p a,e p a = p (f a)) (w:List Ω[A⁄k]) :
    regularWord (γ.map ⟨_,e.symm.continuous⟩) (w.map (omegaMapTo K f)) =
      regularWord γ w:= by
  rw [← regularWord.mapTo _ f ⟨_,e.continuous⟩ h,← regularWord.cast _
    (show x = _ from (e.apply_symm_apply x).symm)
    (show y = _ from (e.apply_symm_apply y).symm),cast_map_map_symm]
end OAT.Curves
end
end
end

-- Deep.Lisse.Paths
section
section
noncomputable section
namespace OAT
open CategoryTheory Topology
variable {S:Site} {p q r:S.pt}
namespace Site
namespace FPath
local instance (a b:ℕ):TopologicalSpace (Fin a ≃ Fin b):= ⊥
local instance (a b:ℕ):DiscreteTopology (Fin a ≃ Fin b):= ⟨rfl⟩
public abbrev Space (p q:S.pt):= ∀ t:FTest S,t.obj p ≃ t.obj q
public structure Condition (S:Site) where
  a:FTest S
  b:FTest S
  f:a.sheets.Hom b.sheets
namespace Condition
public def Holds (c:Condition S) (g:Space p q):Prop :=
  ∀ i,g c.b (c.f p i) = c.f q (g c.a i)
theorem Holds.trans {c:Condition S} {g:Space p q} {h:Space q r}
    (hg:c.Holds g) (hh:c.Holds h) :
    c.Holds (fun t => (g t).trans (h t)):= by
  intro i; unfold Holds at hg hh; simp only [Equiv.trans_apply,hg,hh]
theorem Holds.symm {c:Condition S} {g:Space p q} (hg:c.Holds g) :
    c.Holds (fun t => (g t).symm):= by
  intro i; dsimp; rw [Equiv.symm_apply_eq,hg,Equiv.apply_symm_apply]
theorem holds (c:Condition S) (g:S.FPath p q):c.Holds g.test :=
  g.natural c.f
theorem closed (c:Condition S):IsClosed {g:Space p q | c.Holds g} :=
  have h:Continuous (fun g:Space p q => (g c.a,g c.b)) :=
    (continuous_apply _).prodMk (continuous_apply _)
  (isClosed_discrete {z:(c.a.obj p ≃ c.a.obj q) × (c.b.obj p ≃ c.b.obj q) |
    ∀ i,z.2 (c.f p i) = c.f q (z.1 i)}).preimage h
end Condition
theorem mem_range_test (g:Space p q):g ∈ Set.range test ↔ ∀ c:Condition S,c.Holds g:= by
  constructor
  · rintro ⟨h,rfl⟩ c; exact c.holds h
  · intro h
    exact ⟨⟨g,fun {t u} f => h ⟨t,u,f⟩⟩,rfl⟩
public instance:TopologicalSpace (S.FPath p q) :=
  .induced test inferInstance
theorem closedEmbedding_test:IsClosedEmbedding (test:S.FPath p q→ _) :=
  ⟨⟨⟨rfl⟩,fun _ _ e => test_ext (congr_fun e)⟩,by
    rw [show Set.range test = {g:Space p q | ∀ c:Condition S,c.Holds g} from
      Set.ext mem_range_test,Set.ofPred_forall]; exact isClosed_iInter Condition.closed⟩
public instance:CompactSpace (S.FPath p q):= closedEmbedding_test.compactSpace
public instance:T2Space (S.FPath p q):= closedEmbedding_test.isEmbedding.t2Space
theorem locallyConstant_test (t:FTest S):IsLocallyConstant (fun g:S.FPath p q => g.test t) :=
  (IsLocallyConstant.iff_continuous _).mpr ((continuous_apply _).comp closedEmbedding_test.continuous)
theorem continuous_of_test {X:Type*} [TopologicalSpace X] {f:X→ S.FPath p q}
    (h:∀ t,IsLocallyConstant fun x => (f x).test t):Continuous f :=
  closedEmbedding_test.isInducing.continuous_iff.mpr
    (continuous_pi fun t => (h t).continuous)
theorem locallyConstant_tr {A:S.pt→ Type*} {a:Sheets A} (ha:a.Lisse) :
    IsLocallyConstant (fun g:S.FPath p q => g.tr ha) :=
  (locallyConstant_test ha.model.test).comp fun e =>
    (ha.model.equiv p).trans (e.trans (ha.model.equiv q).symm)
theorem continuous_symm:Continuous (FPath.symm:S.FPath p q→ _) :=
  continuous_of_test fun t => (locallyConstant_test t).comp Equiv.symm
theorem continuous_trans :
    Continuous (fun z:S.FPath p q × S.FPath q r => z.1.trans z.2) :=
  continuous_of_test fun t =>
    (((locallyConstant_test t).comp_continuous continuous_fst).prodMk
      ((locallyConstant_test t).comp_continuous continuous_snd)).comp fun z => z.1.trans z.2
public instance:IsTopologicalGroup (S.FPath p p) where
  continuous_inv:= continuous_symm
  continuous_mul:= continuous_trans.comp continuous_swap
theorem _root_.OAT.Geom.continuous_sendPath {T:Site} (f:Geom S T) :
    Continuous (f.sendPath:S.FPath p q→ _) :=
  continuous_of_test fun t => locallyConstant_tr (t.lisse.pull f)
theorem finite_control {U:Set (Space p q)} (ho:IsOpen U)
    (h:∀ g:S.FPath p q,g.test ∈ U) :
    ∃ s:Finset (Condition S),∀ g:Space p q,(∀ c ∈ s,c.Holds g)→ g ∈ U:= by
  obtain ⟨s,hs⟩:= ho.isClosed_compl.isCompact.elim_finite_subfamily_closed
    _ Condition.closed (by
      rw [← Set.disjoint_iff_inter_eq_empty,Set.disjoint_left]
      intro g hg hc
      obtain ⟨k,rfl⟩:= (mem_range_test _).mpr (Set.mem_iInter.mp hc)
      exact hg (h k))
  exact ⟨s,fun g hg => by
    by_contra hn
    exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hs) hn (Set.mem_iInter₂.mpr hg)⟩
theorem finite_control_test (p q:S.pt) (ts:Finset (FTest S)) :
    ∃ s:Finset (Condition S),∀ g:Space p q,(∀ c ∈ s,c.Holds g) →
      ∃ k:S.FPath p q,∀ t ∈ ts,g t = k.test t:= by
  refine finite_control (U:= {g | ∃ k:S.FPath p q,∀ t ∈ ts,g t = k.test t})
    ?_ (fun k => ⟨k,fun _ _ => rfl⟩)
  rw [Set.ofPred_exists]
  refine isOpen_iUnion fun k => ?_
  simp only [Set.ofPred_forall]
  exact isOpen_biInter_finset fun _ _ =>
    (isOpen_discrete {_}).preimage (continuous_apply _)
open Sheets
theorem nonempty_space (h:S.Preconnected) (p q:S.pt):Nonempty (Space p q):= by
  refine Classical.nonempty_pi.mpr fun t => ?_
  let P r:= Nonempty (t.obj p ≃ t.obj r)
  have:S.Clopen P:= fun r => by
    obtain ⟨U,x,e,-⟩:= t.isLocal.frame r
    exact ⟨U,x,fun _ y => ⟨Nonempty.map (·.trans (e _ y)),Nonempty.map (·.trans (e _ y).symm)⟩⟩
  exact (h this p q).mp ⟨.refl _⟩
theorem partial_frames (h:S.Preconnected) (p:S.pt)
    (s:Finset (Condition S)) (ts:Finset (FTest S)) :
    ∃ (U:S.Obj) (_:S.ptOver U p) (g:∀ q,S.ptOver U q→ Space p q),
      (∀ q y,∀ c ∈ s,c.Holds (g q y)) ∧
      (∀ t ∈ ts,∀ i,t.sheets.Good (fun q y => g q y t i)):= by
  classical
  let js:= (s.image Condition.a ∪ s.image Condition.b) ∪ ts
  obtain ⟨U,x,e,he⟩:= family_frame (fun t:js => t.val.isLocal) p
  let g (q) (y:S.ptOver U q):Space p q :=
    fun t => if ht:t ∈ js then e ⟨t,ht⟩ q y else (nonempty_space h p q).some t
  have hg (t:FTest S) (ht:t ∈ js) i :
      t.sheets.Good (fun q y => g q y t i):= by
    simpa only [g,dif_pos ht] using (e ⟨t,ht⟩).good i
  have:Near x (fun q y => ∀ c:s,c.val.Holds (g q y)):= by
    apply Near.all
    rintro ⟨c,hc⟩
    have ha:c.a ∈ js:= Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc))
    have hb:c.b ∈ js:= Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc))
    show Near x (fun q y => ∀ _,_)
    apply Near.all
    intro i
    exact (hg _ hb _).near_eq (c.f.map (hg _ ha i)) (by simp [g,ha,hb,he])
  obtain ⟨V,y,f,-,h'⟩:= this
  exact ⟨V,y,fun q z => g q (S.map f q z),fun q z c hc => h' q z ⟨c,hc⟩,
    fun _ ht i => (hg _ (Finset.mem_union_right _ ht) i).res f⟩
theorem nonempty (h:S.Preconnected) (p q:S.pt):Nonempty (S.FPath p q):= by
  obtain ⟨s,hs⟩:= finite_control_test p q ∅
  let P r:= ∃ g:Space p r,∀ c ∈ s,c.Holds g
  have:S.Clopen P:= fun r => by
    obtain ⟨U,x,g,hg,-⟩:= partial_frames h r s ∅
    exact ⟨U,x,fun u y =>
      ⟨fun ⟨_,hk⟩ => ⟨_,fun c hc => (hk c hc).trans (hg u y c hc)⟩,
       fun ⟨_,hk⟩ => ⟨_,fun c hc => (hk c hc).trans (hg u y c hc).symm⟩⟩⟩
  obtain ⟨g,hg⟩:= (h this p q).mp ⟨fun _ => .refl _,fun _ _ _ => rfl⟩
  exact (hs g hg).nonempty
theorem frames (h:S.Preconnected) (p:S.pt) (ts:Finset (FTest S)) :
    ∃ (U:S.Obj) (x:S.ptOver U p) (k:∀ q,S.ptOver U q→ S.FPath p q),
      k p x = .refl p ∧
      ∀ t ∈ ts,∀ i,t.sheets.Good (fun q y => (k q y).test t i):= by
  obtain ⟨s,hs⟩:= finite_control_test p p ts
  obtain ⟨U,x,g,hc,hg⟩:= partial_frames h p s ts
  have (q) (y:S.ptOver U q):∃ k:S.FPath p q,∀ t ∈ ts,k.test t = g q y t:= by
    obtain ⟨l⟩:= nonempty h p q
    obtain ⟨k,hk⟩:= hs _ fun c hcs => (hc q y c hcs).trans (c.holds l.symm)
    exact ⟨k.trans l,fun t ht => by
      simp [FPath.trans,← hk t ht,FPath.symm,Equiv.trans_assoc]⟩
  choose k hk using this
  exact ⟨U,x,fun q y => (k p x).symm.trans (k q y),symm_trans _,
    fun t ht i => (hg t ht ((k p x).symm.test t i)).congr
      (fun q y => by simp [FPath.trans,hk q y t ht])⟩
public structure Web (p:S.pt) where
  U:S.Obj
  x:S.ptOver U p
  path (q:S.pt) (y:S.ptOver U q):S.FPath p q
  here:path p x = .refl p
variable {A:S.pt→ Type*} {B:S.pt→ Type*} {a:Sheets A} {b:Sheets B}
public def Web.Frames (w:Web p) (ha:a.Lisse) :=
  ∀ i,a.Good (fun q y => (w.path q y).tr ha i)
theorem Web.frames_of_test (w:Web p) (ha:a.Lisse)
    (hw:∀ j,ha.model.test.sheets.Good (fun q y => (w.path q y).test ha.model.test j)) :
    w.Frames ha :=
  fun i => ha.model.from_map (hw (ha.model.equiv p i))
theorem frame (h:S.Preconnected) (p:S.pt) (ha:a.Lisse):∃ w:Web p,w.Frames ha:= by
  obtain ⟨U,x,k,e,hk⟩:= frames h p {ha.model.test}
  exact ⟨⟨U,x,k,e⟩,Web.frames_of_test _ _ (hk _ (by simp))⟩
theorem frame_pair (h:S.Preconnected) (p:S.pt) (ha:a.Lisse) (hb:b.Lisse) :
    ∃ w:Web p,w.Frames ha ∧ w.Frames hb:= by
  classical
  obtain ⟨U,x,k,e,hk⟩:= frames h p {ha.model.test,hb.model.test}
  exact ⟨⟨U,x,k,e⟩,Web.frames_of_test _ _ (hk _ (by simp)),
    Web.frames_of_test _ _ (hk _ (by simp))⟩
theorem Web.Frames.local_move {w:Web p} {ha:a.Lisse} (hw:w.Frames ha)
    {U:S.Obj} {s:S.Fam A U} (hs:a.Good s) (y:S.ptOver U p) :
    ∃ (V:S.Obj) (z:S.ptOver V p) (f:V ⟶ w.U) (g:V ⟶ U),
      S.map g p z = y ∧ S.map f p z = w.x ∧
      ∀ q t,(w.path q (S.map f q t)).tr ha (s p y) = s q (S.map g q t):= by
  obtain ⟨V,z,f,g,hz,hz'⟩:= S.refine_pair w.x y
  obtain ⟨W,v,i,rfl,hi⟩:= a.local_eq ((hw (s p y)).res f) (hs.res g) z
    (by simp [hz,hz',w.here])
  exact ⟨W,v,(i ≫ f),(i ≫ g),by simpa,by simpa,by simpa⟩
theorem map_of_tr (h:S.Preconnected) (ha:a.Lisse) (hb:b.Lisse)
    {f:∀ p,A p→ B p}
    (hf:∀ p q (k:S.FPath p q) i,k.tr hb (f p i) = f q (k.tr ha i)) :
    a.Map b f :=
  fun _ s hs => b.locality fun p y => by
    obtain ⟨w,wa,wb⟩:= frame_pair h p ha hb
    obtain ⟨V,z,g,l,hz,-,e⟩:= wa.local_move hs y
    exact ⟨V,z,l,hz,((wb (f p (s p y))).res g).congr fun q t => by rw [hf,e]⟩
theorem exists_map (h:S.Preconnected) (ha:a.Lisse) (hb:b.Lisse)
    (f:A p→ B p) (hf:∀ k:S.FPath p p,∀ i,k.tr hb (f i) = f (k.tr ha i)) :
    ∃ g:∀ p,A p→ B p,a.Map b g ∧ g p = f:= by
  let k:= fun q => (nonempty h p q).some
  let g q v:= (k q).tr hb (f (((k q).tr ha).symm v))
  have e (q) (l:S.FPath p q) (i):g q (l.tr ha i) = l.tr hb (f i):= by
    apply ((k q).tr hb).symm.injective
    simpa [g] using (hf (l.trans (k q).symm) i).symm
  refine ⟨g,map_of_tr h ha hb fun q r l v => ?_,
    funext fun i => by simpa using e p (.refl _) i⟩
  obtain ⟨i,rfl⟩:= ((k q).tr ha).surjective v
  rw [e]
  simpa using (e r ((k q).trans l) i).symm
theorem map_unique (h:S.Preconnected) (ha:a.Lisse) (hb:b.Lisse)
    {f g:∀ p,A p→ B p} (hf:a.Map b f) (hg:a.Map b g) (hfg:f p = g p) :
    f = g:= by
  funext q v
  obtain ⟨k⟩:= nonempty h p q
  obtain ⟨i,rfl⟩:= (k.tr ha).surjective v
  rw [← k.tr_map ha hb hf,hfg,k.tr_map ha hb hg]
theorem global_of_tr (h:S.Preconnected) (ha:a.Lisse)
    {s:∀ p,A p} (hs:∀ p q (k:S.FPath p q),k.tr ha (s p) = s q) :
    a.Global s :=
  (map_of_tr h (lisse_const S Unit) ha (f:= fun p _ => s p)
    (fun p q k _ => hs p q k)).global (global_const S ())
theorem global_of_fixed (h:S.Preconnected) (ha:a.Lisse)
    (v:A p) (hv:∀ k:S.FPath p p,k.tr ha v = v) :
    ∃ s,a.Global s ∧ s p = v:= by
  obtain ⟨_,hm,he⟩:= exists_map (p:= p) h (lisse_const S Unit) ha (fun _ => v) (fun k _ => hv k)
  exact ⟨_,hm.global (global_const S ()),congr_fun he ()⟩
public def action (ha:a.Lisse) (p:S.pt):S.FPath p p →* Equiv.Perm (A p) where
  toFun k:= k.tr ha
  map_one':= tr_refl p ha
  map_mul' k l:= tr_trans l k ha
theorem locallyConstant_action (ha:a.Lisse) (p:S.pt):IsLocallyConstant (action ha p) :=
  locallyConstant_tr ha
theorem nhds_basis {U:Set (S.FPath p q)} (k:S.FPath p q) (hU:U ∈ 𝓝 k) :
    ∃ (t:FTest S) (v:t.obj p),∀ l:S.FPath p q,
      l.tr t.lisse v = k.tr t.lisse v→ l ∈ U:= by
  obtain ⟨V,hv,ho,hk⟩:= mem_nhds_iff.mp hU
  obtain ⟨W,hw,rfl⟩:= isOpen_induced_iff.mp ho
  obtain ⟨I,u,hu,hw⟩:= isOpen_pi_iff.mp hw k.test hk
  let J:= Σ t:I,t.val.obj p
  let d:= fun j:J => j.1.val
  let c:= pi fun j => (d j).sheets
  have hc:c.Lisse:= Lisse.pi fun j => (d j).lisse
  let v:= fun j:J => j.2
  refine ⟨hc.model.test,hc.model.equiv p v,fun l hl => hv (hw fun t ht => ?_)⟩
  rw [tr_map l hc _ hc.model.to_map,tr_map k hc _ hc.model.to_map] at hl
  have e:= (hc.model.equiv q).injective hl
  suffices l.test t = k.test t from this.symm ▸ (hu t ht).2
  rw [tr_pi l (fun j => (d j).lisse),tr_pi k (fun j => (d j).lisse)] at e
  ext i:1
  simpa [d,v,tr_test] using congr_fun e ⟨⟨t,ht⟩,i⟩
theorem near_of_tr (h:S.Preconnected) (ha:a.Lisse)
    {P:∀ p,A p→ Prop}
    (hP:∀ p q (k:S.FPath p q) i,P p i→ P q (k.tr ha i))
    {U:S.Obj} {s:S.Fam A U} (hs:a.Good s) (y:S.ptOver U p) (hy:P p (s p y)) :
    Near y (fun q z => P q (s q z)):= by
  obtain ⟨w,hw⟩:= frame h p ha
  obtain ⟨V,v,f,g,ev,-,hh⟩:= hw.local_move hs y
  exact ⟨V,v,g,ev,
    fun q z => by dsimp; exact (hh q z) ▸ hP p q (w.path q _) _ hy⟩
theorem exists_lisse_sub (h:S.Preconnected) (ha:a.Lisse)
    {P:∀ p,A p→ Prop}
    (hP:∀ p q (k:S.FPath p q) i,P p i→ P q (k.tr ha i)) :
    ∃ b:Sheets (fun p => Subtype (P p)),b.Lisse ∧ b.Map a (fun _ => Subtype.val):= by
  have ho:a.Open P:= fun _ _ hs _ => near_of_tr h ha hP hs
  have iff (p q) (k:S.FPath p q) (i):P p i ↔ P q (k.tr ha i) :=
    ⟨hP p q k i,fun hi => by simpa using hP q p k.symm _ hi⟩
  have:= ha.finite
  refine ⟨ho.sub,⟨fun p => ?_,fun _ => inferInstance⟩,ho.map_val⟩
  obtain ⟨w,hw⟩:= frame h p ha
  exact ⟨w.U,w.x,fun q y => ((w.path q y).tr ha).subtypeEquiv (iff p q _),
    fun i => hw i.val⟩
theorem exists_lisse_quotient (h:S.Preconnected) (ha:a.Lisse)
    (f:∀ p,A p→ B p) (hf:∀ p,Function.Surjective (f p))
    (tr':∀ {p q},S.FPath p q→ B p ≃ B q)
    (he:∀ p q (k:S.FPath p q) i,f q (k.tr ha i) = tr' k (f p i)) :
    ∃ b:Sheets B,∃ hb:b.Lisse,a.Map b f ∧
      ∀ p q (k:S.FPath p q),k.tr hb = tr' k:= by
  have hop:a.KernelPairOpen f:= fun _ _ _ hs ht _ y hy =>
    near_of_tr h (ha.prod ha) (P:= fun p z => f p z.1 = f p z.2) (by
      intro p q k i hi
      rw [tr_prod k ha ha]
      change f q (k.tr ha _) = f q (k.tr ha _)
      rw [he,he,hi]) (hs.pair ht) y hy
  let b:= a.quotient f hop hf
  have hm:a.Map b f:= map_quotient hop hf
  have:= ha.finite
  have hb:b.Lisse:= by
    refine ⟨fun p => ?_,fun q => Finite.of_surjective _ (hf q)⟩
    obtain ⟨w,hw⟩:= frame h p ha
    refine ⟨w.U,w.x,fun q y => tr' (w.path q y),fun i => ?_⟩
    obtain ⟨v,rfl⟩:= hf p i
    exact (hm (hw v)).congr fun q y => he ..
  exact ⟨b,hb,hm,fun p q k => by
    ext v
    obtain ⟨i,rfl⟩:= hf p v
    rw [tr_map k ha hb hm,he]⟩
theorem realize_tr (h:S.Preconnected) (p:S.pt) [Finite (B p)]
    (tr':∀ {q r},S.FPath q r→ B q ≃ B r)
    (hid:∀ q,tr' (.refl q) = .refl _)
    (ht:∀ q r s (k:S.FPath q r) (l:S.FPath r s),
      tr' (k.trans l) = (tr' k).trans (tr' l))
    (hc:IsLocallyConstant fun k:S.FPath p p => tr' k) :
    ∃ b:Sheets B,∃ hb:b.Lisse,∀ q r (k:S.FPath q r),k.tr hb = tr' k:= by
  obtain ⟨t,v,hv⟩:= nhds_basis (.refl p) ((hc {Equiv.refl _}).mem_nhds (hid p))
  have key (q) (k l:S.FPath p q) (e:k.tr t.lisse v = l.tr t.lisse v) :
      tr' k = tr' l:= by
    have e':tr' (k.trans l.symm) = Equiv.refl _:= hv _ (by simp [e])
    calc tr' k
        _ = tr' ((k.trans l.symm).trans l):= by simp [trans_assoc]
        _ = tr' l:= by rw [ht,e',Equiv.refl_trans]
  let P q (i:t.obj q):= ∃ k:S.FPath p q,k.tr t.lisse v = i
  obtain ⟨o,ho,hm⟩:= exists_lisse_sub h t.lisse (P:= P) (by
    rintro q r l i ⟨k,rfl⟩
    exact ⟨k.trans l,by simp⟩)
  choose k hk using (fun q (i:Subtype (P q)) => show ∃ _,_ from i.property)
  let f q (z:Subtype (P q) × B p):= tr' (k q z.1) z.2
  have hf (q):Function.Surjective (f q):= by
    obtain ⟨l⟩:= nonempty h p q
    let i:Subtype (P q):= ⟨_,l,rfl⟩
    exact fun b => ⟨(i,_),(tr' (k q i)).apply_symm_apply b⟩
  obtain ⟨b,hb,-,e⟩:= exists_lisse_quotient h (ho.prod (lisse_const S (B p))) f hf tr' (by
    intro q r l z
    rw [tr_prod l ho (lisse_const S (B p)),tr_const]
    have:tr' (k r (l.tr ho z.1)) = tr' ((k q z.1).trans l) :=
      key r _ _ (by rw [hk,tr_trans,Equiv.trans_apply,hk]; exact (l.tr_map ho _ hm _).symm)
    rw [ht] at this
    exact DFunLike.congr_fun this z.2)
  exact ⟨b,hb,e⟩
theorem realize (h:S.Preconnected) {I:Type*} [Finite I]
    (act:S.FPath p p →* Equiv.Perm I) (hc:IsLocallyConstant act) :
    ∃ b:Sheets (fun _:S.pt => I),∃ hb:b.Lisse,∀ k:S.FPath p p,k.tr hb = act k:= by
  let r q:= (nonempty h p q).some
  let l q:= (r p).symm.trans (r q)
  let close {q s} (k:S.FPath q s):= (l q).trans (k.trans (l s).symm)
  have ce (k:S.FPath p p):close k = k:= by simp [close,l]; exact trans_refl k
  obtain ⟨b,hb,e⟩:= realize_tr h p (B:= fun _ => I) (fun k => act (close k))
    (fun q => by simp [close]; exact map_one act)
    (fun q r s k g => by
      have:close (k.trans g) = close g * close k:= by
        simp only [mul_def,close,trans_assoc]
        rw [← trans_assoc (l r).symm,symm_trans,refl_trans]
      rw [this,map_mul]; rfl)
    (by simpa only [ce])
  exact ⟨b,hb,fun k => by rw [e,ce]⟩
theorem mem_closure_of_fixed (h:S.Preconnected) (H:Subgroup (S.FPath p p)) (k:S.FPath p p)
    (hk:∀ (A:S.pt→ Type) (a:Sheets A) (ha:a.Lisse) (v:A p),
      (∀ g ∈ H,g.tr ha v = v)→ k.tr ha v = v) :
    k ∈ closure (H:Set (S.FPath p p)):= by
  refine mem_closure_iff_nhds.mpr fun U hU => ?_
  obtain ⟨t,v,hv⟩:= nhds_basis k hU
  let orbit (i:t.obj p):= ∃ l ∈ H,l.tr t.lisse v = i
  let act:S.FPath p p →* Equiv.Perm (t.obj p→ Prop) :=
    { toFun:= fun g => Equiv.arrowCongr (g.tr t.lisse) (.refl _)
      map_one':= by rw [one_def,tr_refl]; rfl
      map_mul':= by intros; rw [mul_def,tr_trans]; rfl }
  obtain ⟨b,hb,he⟩:= realize h act ((locallyConstant_tr t.lisse).comp
    fun e => Equiv.arrowCongr e (.refl _))
  have iff (g:S.FPath p p) :
      g.tr hb orbit = orbit ↔ ∀ i,orbit i ↔ orbit (g.tr t.lisse i):= by
    rw [he,funext_iff,← (g.tr t.lisse).forall_congr_right]
    simp [act]
  have inv (g) (hg:g ∈ H) (i) (hi:orbit i):orbit (tr g t.lisse i):= by
    obtain ⟨l,hl,rfl⟩:= hi
    exact ⟨g * l,H.mul_mem hg hl,by simp [mul_def]⟩
  have e:= hk _ b hb orbit (fun g hg => (iff _).mpr fun i =>
    ⟨inv g hg i,fun hi => by simpa [inv_def] using inv _ (H.inv_mem hg) _ hi⟩)
  obtain ⟨g,hg,he⟩:= ((iff _).mp e v).mp ⟨1,H.one_mem,by simp [one_def]⟩
  exact ⟨g,hv g he,hg⟩
end FPath
end Site
end OAT
end
end
end

-- Curves.Paths.BasisSpec
section
section
noncomputable section
namespace OAT.Curves
public class FreeCurve:Prop where
  exists_basis {k:Type} (A:Type) [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (ι:k →+* ℂ) [ConnectedSpace (Sol ι A)] :
    ∃ α:Type,Finite α ∧ Nonempty (PathBasis (Sol ι A) α)
section
variable {C:Type*} [TopologicalSpace C]
public def LoopChar.hom {x:C} (f:LoopChar x) :
    FundamentalGroup C x →* Multiplicative ℂ where
  toFun p:= Multiplicative.ofAdd (f p)
  map_one':= congrArg Multiplicative.ofAdd f.refl
  map_mul' p q:= congrArg Multiplicative.ofAdd ((f.trans q p).trans (add_comm ..))
namespace PathBasis
variable {α:Type*} (b:PathBasis C α)
theorem char_ext {x:C} {f g:LoopChar x}
    (h:∀ i,f (b.gen x i) = g (b.gen x i)):f = g:= by
  have he:f.hom = g.hom:= b.hom_ext (fun i => congrArg Multiplicative.ofAdd (h i))
  exact LoopChar.ext fun p => congrArg Multiplicative.toAdd (DFunLike.congr_fun he p)
public def equivLoopChar (x:C):LoopChar x ≃ₗ[ℂ] (α→ ℂ) where
  toFun f i:= f (b.gen x i)
  invFun u :=
    LoopChar.mk
      (fun p => (FreeGroup.lift (fun i => Multiplicative.ofAdd (u i))
        (b.equiv p)).toAdd)
      (by simp [add_comm])
  left_inv f:= b.char_ext (by simp)
  right_inv u:= by ext; simp
  map_add' _ _:= rfl
  map_smul' _ _:= rfl
@[simp] theorem equivLoopChar_apply (x:C) (f:LoopChar x) (i:α) :
    b.equivLoopChar x f i = f (b.gen x i):= rfl
@[simp] theorem equivLoopChar_symm_gen (x:C) (u:α→ ℂ) (i:α) :
    (b.equivLoopChar x).symm u (b.gen x i) = u i :=
  congrFun ((b.equivLoopChar x).apply_symm_apply u) i
include b in
theorem finite_loopChar [Finite α] (x:C):Module.Finite ℂ (LoopChar x) :=
  Module.Finite.equiv (b.equivLoopChar x).symm
include b in
theorem finrank_loopChar [Finite α] (x:C) :
    Module.finrank ℂ (LoopChar x) = Nat.card α:= by
  let:= Fintype.ofFinite α
  rw [(b.equivLoopChar x).finrank_eq,Module.finrank_pi,Nat.card_eq_fintype_card]
public def indexEquiv {β:Type*} [Nonempty C] (b':PathBasis C β):α ≃ β :=
  let x:= Classical.ofNonempty (α:= C)
  Equiv.ofFreeGroupEquiv ((b.loops x).symm.trans (b'.loops x))
end PathBasis
end
public class FreeCover:Prop where
  basis_card {k:Type} [Field k] {L:Line k} (A:Cover L) (ι:k →+* ℂ)
      [ConnectedSpace (A.Pt ι)] :
    ∃ β:Type,Finite β ∧ Nonempty (PathBasis (A.Pt ι) β) ∧
      0 < A.deg ∧ Nat.card β + A.deg = 1 + A.deg * (L.poles ι).card
namespace PathBasis
section
variable {k:Type} [Field k] {L:Line k} {A:Cover L} {ι:k →+* ℂ}
  [ConnectedSpace (A.Pt ι)] [FreeCover] {α:Type*} (b:PathBasis (A.Pt ι) α)
include b
theorem card_cover :
    Nat.card α + A.deg = 1 + A.deg * (L.poles ι).card:= by
  obtain ⟨β,_,⟨b'⟩,_,he⟩:= FreeCover.basis_card A ι
  rwa [Nat.card_congr (b.indexEquiv b')]
theorem card_poles_le:(L.poles ι).card ≤ Nat.card α:= by
  obtain ⟨β,_,_,hd,_⟩:= FreeCover.basis_card A ι
  have he:= b.card_cover
  cases hc:(L.poles ι).card with
  | zero => exact Nat.zero_le _
  | succ c =>
    rw [hc,Nat.mul_succ] at he
    have:c ≤ A.deg * c:= Nat.le_mul_of_pos_left _ hd
    omega
end
variable {k A:Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    {ι:k →+* ℂ} [ConnectedSpace (Sol ι A)] {α β:Type*}
    (b:PathBasis (Sol ι A) α)
include b in
theorem finite_index [FreeCurve]:Finite α:= by
  obtain ⟨β,_,⟨b'⟩⟩:= FreeCurve.exists_basis A ι
  exact Finite.of_equiv β (b.indexEquiv b').symm
variable [Perfect]
include b in
theorem finrank_hdR [Finite α] :
    Module.finrank k (HdR k A) = Nat.card α:= by
  let:= ι.toAlgebra
  obtain ⟨x⟩:= (inferInstance:Nonempty (Sol ι A))
  obtain ⟨e,_⟩:= Perfect.equiv_exists x
  calc
    _ = Module.finrank ℂ (LoopChar x) :=
      (Module.finrank_baseChange (R:= ℂ)).symm.trans e.finrank_eq
    _ = _:= b.finrank_loopChar x
include b in
theorem indices_equiv [Finite α] (c:Module.Basis β k (HdR k A)):Nonempty (α ≃ β):= by
  let:= ι.toAlgebra
  obtain ⟨x⟩:= (inferInstance:Nonempty (Sol ι A))
  obtain ⟨e,_⟩:= Perfect.equiv_exists x
  exact ⟨(Module.Basis.ofEquivFun (b.equivLoopChar x)).indexEquiv ((c.baseChange ℂ).map e)⟩
variable [FreeCurve]
variable (ι)
theorem nonempty_of_basis (c:Module.Basis α k (HdR k A)) :
    Nonempty (PathBasis (Sol ι A) α):= by
  obtain ⟨β,_,⟨b'⟩⟩:= FreeCurve.exists_basis A ι
  obtain ⟨e⟩:= b'.indices_equiv c
  exact ⟨b'.reindex e⟩
include ι in
theorem finite_hdR:Module.Finite k (HdR k A):= by
  let c:= Module.Free.chooseBasis k (HdR k A)
  obtain ⟨b'⟩:= nonempty_of_basis ι c
  have:= b'.finite_index
  exact Module.Finite.of_basis c
theorem nonempty_finrank :
    Nonempty (PathBasis (Sol ι A) (Fin (Module.finrank k (HdR k A)))):= by
  have:= finite_hdR (A:= A) ι
  exact nonempty_of_basis ι (Module.finBasis ..)
end PathBasis
theorem FreeCover.loopChar [FreeCover] {k:Type} [Field k] {L:Line k}
    (A:Cover L) (ι:k →+* ℂ) [ConnectedSpace (A.Pt ι)] (x:A.Pt ι) :
    Module.Finite ℂ (LoopChar x) ∧
      Module.finrank ℂ (LoopChar x) + A.deg = 1 + A.deg * (L.poles ι).card:= by
  obtain ⟨α,_,⟨b⟩,_,he⟩:= FreeCover.basis_card A ι
  exact ⟨b.finite_loopChar x,by rwa [b.finrank_loopChar x]⟩
public def PositiveAround {s:Set ℂ} (a:ℂ) {x:s} (γ:πpath x x):Prop :=
  ∀ ε:ℝ,0 < ε→ ∃ (u:ℂ) (y:s) (p:πpath x y) (q:Path y y),
    u ≠ 0 ∧ ‖u‖ < ε ∧
    (∀ t,(q t:ℂ) = a + u * Complex.exp (2 * Real.pi * Complex.I * (t:ℝ))) ∧
    γ = (p.trans (.mk q)).trans p.symm
public class FreeLine:Prop where
  positive {α:Type} [Finite α] (s:Set ℂ) (p:α ↪ ℂ)
    (hs:s = (Set.range p)ᶜ) :
    ∃ b:PathBasis s α,∀ (x:s) (i:α),PositiveAround (p i) (b.gen x i)
theorem FreeLine.basis_U [FreeLine] (S:Finset ℂ) :
    Nonempty (PathBasis (U S) S):= by
  obtain ⟨b,_⟩:= FreeLine.positive (U S) (Function.Embedding.subtype fun x => x ∈ S)
    (by simp [U])
  exact ⟨b⟩
end OAT.Curves
end
end
end

-- Curves.PeriodSpec
section
section
noncomputable section
namespace OAT.Curves
open Analytic KaehlerDifferential
public class IteratedComparison:Prop where
  word {k A:Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
      {ι:k →+* ℂ} {x y:Sol ι A}
      (p:Path x y) {c:ℝ→ Sol ι A} (hc:PiecewiseSmooth c)
      (h:∀ t:unitInterval,p t = c t) (l:List (List (A × A))) :
    regularWord (.mk p) (l.map (omegaExpr k)) = wordIntegral (pullCoeff c) l 1
  smooth {k A:Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
      {ι:k →+* ℂ} {x y:Sol ι A} (γ:πpath x y) :
    ∃ p:Path x y,(Path.Homotopic.Quotient.mk p = γ) ∧
      (∀ t,SmoothAt p.extend t) ∧ PiecewiseSmooth p.extend
namespace IteratedComparison
variable [IteratedComparison]
theorem mem_periods {A:Type} [CommRing A] [Algebra qbar A] [SmoothCurve qbar A]
    {x y:Sol (algebraMap qbar ℂ) A} (hx:∀ f,x f ∈ qbar) (hy:∀ f,y f ∈ qbar)
    (γ:πpath x y) (w:List Ω[A⁄qbar]) :
    regularWord γ w ∈ periods:= by
  obtain ⟨p,rfl,-,hc⟩:= smooth γ
  obtain ⟨l,rfl⟩:∃ l,List.map (omegaExpr qbar) l = w :=
    by
      induction w with
      | nil => exact ⟨[],rfl⟩
      | cons a w ih =>
        obtain ⟨a,rfl⟩:= exists_omegaExpr a
        obtain ⟨w,rfl⟩:= ih
        exact ⟨a::w,rfl⟩
  exact ⟨A,inferInstance,inferInstance,inferInstance,p.extend,hc,
    by simpa using hx,by simpa using hy,l,word p hc (by simp) l⟩
theorem mem_periods_iff (z:ℂ) :
    z ∈ periods ↔
      ∃ (A:Type) (_:CommRing A) (_:Algebra qbar A) (_:SmoothCurve qbar A)
        (x y:Sol (algebraMap qbar ℂ) A),
        (∀ f,x f ∈ qbar) ∧ (∀ f,y f ∈ qbar) ∧
        ∃ (γ:πpath x y) (w:List Ω[A⁄qbar]),z = regularWord γ w:= by
  constructor
  · rintro ⟨A,_,_,_,c,hc,hx,hy,l,rfl⟩
    let p:Path (c 0) (c 1):= ⟨⟨_,hc.1.domRestrict⟩,rfl,rfl⟩
    exact ⟨A,_,_,inferInstance,_,_,hx,hy,.mk p,_,(word p hc (fun _ => rfl) l).symm⟩
  · rintro ⟨_,_,_,_,_,_,hx,hy,γ,w,rfl⟩
    exact mem_periods hx hy γ w
end IteratedComparison
variable {k A:Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
open TensorProduct
theorem regularWord.mem_periods [CurveTopo] [IteratedComparison] {ι:k →+* ℂ}
    {x y:Sol ι A} (γ:πpath x y) (w)
    (hx:∀ f,x f ∈ qbar) (hy:∀ f,y f ∈ qbar) :
    regularWord γ w ∈ periods:= by
  have hi:∀ r,ι r ∈ qbar:= fun r => x.commutes r ▸ hx _
  let:= (ι.codRestrict qbar hi).toAlgebra
  let e:Sol (algebraMap qbar ℂ) (qbar ⊗[k] A) ≃ₜ Sol ι A :=
    Sol.tensorHomeomorph
  have h (p:Sol ι A) (hp:∀ f,p f ∈ qbar) (f:qbar ⊗[k] A):e.symm p f ∈ qbar:= by
    induction f with
    | zero => simp
    | add a b ha hb => rw [map_add]; exact qbar.add_mem ha hb
    | tmul a b =>
      change Sol.extendTensor (σ:= algebraMap qbar ℂ) p (a ⊗ₜ[k] b) ∈ _
      erw [Sol.extendTensor_tmul]
      exact qbar.mul_mem a.property (hp _)
  have:IsAnalyticCurve (Sol ι A):= analyticCurve
  have:IsAnalyticCurve (Sol (algebraMap qbar ℂ) (qbar ⊗[k] A)):= analyticCurve
  rw [← regularWord.homeo γ Algebra.TensorProduct.includeRight e (fun _ _ => rfl)]
  exact IteratedComparison.mem_periods (h x hx) (h y hy) _ _
theorem regularWord.mem_periodField [CurveTopo] [IteratedComparison] {ι:k →+* ℂ}
    {x y:Sol ι A} (γ:πpath x y) (w)
    (hx:∀ f,x f ∈ qbar) (hy:∀ f,y f ∈ qbar) :
    regularWord γ w ∈ periodField :=
  IntermediateField.subset_adjoin _ _ (regularWord.mem_periods γ w hx hy)
public class OrdinaryLoopField:Prop where
  upper {k A:Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    {ι:k →+* ℂ} {x y:Sol ι A} (γ:πpath x y) (w:List Ω[A⁄k])
    (hx:∀ f,x f ∈ qbar) (hy:∀ f,y f ∈ qbar) :
    regularWord γ w ∈ periodField
  lower (F:IntermediateField qbar ℂ)
    (h:∀ (L:Line qbar),2 ≤ (L.poles (algebraMap qbar ℂ)).card →
      ∀ (B:Cover L),GeoConn qbar B →
      ∀ x:Sol (algebraMap qbar ℂ) B,(∀ f,x f ∈ qbar) →
      ∀ n:ℕ,∃ (α:Type) (_:Fintype α) (ω:α→ Ω[B⁄qbar]),
        Submodule.span qbar (Set.range (fun i => classOf qbar B (ω i))) = ⊤ ∧
        ∀ (γ:πpath x x) (w:List α),w.length ≤ n →
          regularWord γ (w.map ω) ∈ F) :
    periodField ≤ F
end OAT.Curves
end
end
end

-- Curves.Cover.Tame
section
section
noncomputable section
open Polynomial Filter Topology Bornology Asymptotics
open OAT OAT.Curves OAT.MumfordTate.M.RH
namespace OAT.Sol
open scoped NNReal
theorem norm_le_restrict {R A B:Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    (ι:R →+* ℂ) {b:B} (hb:IsIntegral A b) :
    ∃ (s:Finset A),∀ p:Sol ι B,‖p b‖ ≤ (∑ a ∈ s,‖p.restrict A a‖) + 1:= by
  classical
  obtain ⟨q,hq,hb⟩:= hb
  refine ⟨(Finset.range q.natDegree).image q.coeff,fun p => ?_⟩
  have h:= (isRoot_restrict hb p).norm_lt_cauchyBound (hq.map _).ne_zero
  simp only [cauchyBound,(hq.map _).leadingCoeff,nnnorm_one,div_one,hq.natDegree_map,
    coeff_map,coe_toRingHom] at h
  rw [← coe_nnnorm,← NNReal.coe_one,
    show (fun a => ‖p.restrict A a‖) = (fun a => (‖p.restrict A a‖₊:ℝ)) from rfl,
    ← NNReal.coe_sum,← NNReal.coe_add,NNReal.coe_le_coe]
  exact h.le.trans (add_le_add_left (Finset.sup_le fun i hi =>
    Finset.single_le_sum (f:= fun a => ‖p.restrict A a‖₊) (fun _ _ => bot_le)
      (Finset.mem_image_of_mem _ hi)) 1)
end OAT.Sol
namespace OAT.MumfordTate.M.RH.Moderate
lemma norm {E:Type*} [NormedAddCommGroup E] {f:ℂ→ E} {a:ℂ}
    (hf:Moderate f a):Moderate (fun z => ‖f z‖) a :=
  hf.imp fun _ h => h.norm_left
lemma pow {E:Type*} [NormedRing E] {f:ℂ→ E} {a:ℂ}
    (hf:Moderate f a) (n:ℕ):Moderate (fun z => f z ^ n) a:= by
  induction n with
  | zero => simp only [pow_zero]; exact .const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf
lemma pole_extend {a:ℂ} {d f:ℂ→ ℂ}
    (hd:DifferentiableAt ℂ d a) (h0:d a = 0) (hf:Moderate f a) :
    ∀ᶠ n:ℕ in atTop,DifferentiableAt ℂ (fun z => d z ^ n * f z) a:= by
  have dd:d =O[𝓝[≠] a] (· - a):= by
    simpa only [h0,sub_zero] using hd.hasDerivAt.isBigO_sub.mono
      (nhdsWithin_le_nhds (a:= a) (s:= {a}ᶜ))
  rw [← map_add_atTop_eq_nat 2,eventually_map]
  filter_upwards [hf.eventually] with n hn
  let F:= fun z => d z ^ (n + 2) * f z
  have F0:F a = 0:= by simp [F,h0]
  have sf:slope F a =O[𝓝[≠] a] (· - a):= by
    refine ((isBigO_refl (fun z => (z - a)⁻¹) _).mul
      ((dd.pow (n + 2)).mul hn)).congr' ?_ ?_
    · exact Eventually.of_forall fun z => by
        rw [slope_def_module,F0,sub_zero,smul_eq_mul]
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have:= sub_ne_zero.mpr hz
      rw [add_comm n,pow_add,mul_assoc _ ((z - a)^n),← mul_pow,mul_inv_cancel₀ this,
        one_pow,mul_one,sq,inv_mul_cancel_left₀ this]
  refine (hasDerivAt_iff_tendsto_slope.mpr (sf.trans_tendsto ?_)).differentiableAt
  simpa using (tendsto_nhdsWithin_of_tendsto_nhds
    (s:= {a}ᶜ) (a:= a) tendsto_id).sub_const a
end OAT.MumfordTate.M.RH.Moderate
namespace OAT.Curves
variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
public structure TameFn (z:X→ ℂ) (f:X→ ℂ):Prop where
  hol {s:ℂ→ X} {a:ℂ}:ContinuousAt s a→ AnalyticAt ℂ (z ∘ s) a →
    AnalyticAt ℂ (f ∘ s) a
  growth {s:ℂ→ X} {a:ℂ}:MeromorphicAt (z ∘ s) a→ Moderate (f ∘ s) a
namespace TameFn
variable {z:X→ ℂ} {w:Y→ ℂ} {f g:X→ ℂ}
lemma const (c:ℂ):TameFn z (fun _ => c) :=
  ⟨fun _ _ => analyticAt_const,fun _ => .const _⟩
lemma add (hf:TameFn z f) (hg:TameFn z g):TameFn z (f + g) :=
  ⟨fun hs h => (hf.hol hs h).add (hg.hol hs h),fun h => (hf.growth h).add (hg.growth h)⟩
lemma neg (hf:TameFn z f):TameFn z (-f) :=
  ⟨fun hs h => (hf.hol hs h).neg,fun h => (hf.growth h).neg⟩
lemma mul (hf:TameFn z f) (hg:TameFn z g):TameFn z (f * g) :=
  ⟨fun hs h => (hf.hol hs h).mul (hg.hol hs h),fun h => (hf.growth h).mul (hg.growth h)⟩
lemma comp (hf:TameFn z f) {p:Y→ X} (hp:Continuous p) (hw:∀ y,z (p y) = w y) :
    TameFn w (f ∘ p):= by
  obtain rfl:w = z ∘ p:= (funext hw).symm
  exact ⟨fun hs h => hf.hol (hp.continuousAt.comp hs) h,fun h => hf.growth (s:= p ∘ _) h⟩
lemma continuous (hf:TameFn z f) (hz:IsLocalHomeomorph z):Continuous f:= by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨e,hx,rfl⟩:= hz x
  have h:AnalyticAt ℂ (e ∘ e.symm) (e x) :=
    analyticAt_id.congr (EventuallyEq.symm (e.eventually_right_inverse (e.map_source hx)))
  have hg:= hf.hol (e.symm.continuousAt (e.map_source hx)) h
  exact (hg.continuousAt.comp (e.continuousAt hx)).congr
    ((e.eventually_left_inverse hx).mono fun _ => congrArg f)
end TameFn
public def tameAlgebra (z:X→ ℂ):Subalgebra ℂ (X→ ℂ) where
  carrier:= {f | TameFn z f}
  add_mem':= TameFn.add
  mul_mem':= TameFn.mul
  algebraMap_mem':= TameFn.const
variable {k:Type} [Field k]
namespace Line
variable (L:Line k) {ι:k →+* ℂ}
lemma meromorphicAt_eval {s:ℂ→ Sol ι L.R} {a:ℂ}
    (h:MeromorphicAt (fun z => s z L.t) a) (r:L.R) :
    MeromorphicAt (fun z => s z r) a:= by
  obtain ⟨⟨p,q⟩,he⟩:= IsLocalization.surj (Submonoid.powers L.d) r
  have aux (p:k[X]):MeromorphicAt (fun z => s z (algebraMap k[X] L.R p)) a:= by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | monomial n c =>
      simp only [L.sol_poly,eval₂_monomial]
      exact (MeromorphicAt.const _ _).mul (h.pow n)
  refine ((aux p).div (aux q)).congr (.of_forall fun z => ?_)
  have:IsUnit (algebraMap k[X] L.R (q:k[X])):= IsLocalization.map_units L.R q
  exact ((eq_div_iff (this.map (s z)).ne_zero).mpr (by rw [← map_mul,he])).symm
end Line
namespace Cover
variable {L:Line k} (A:Cover L) (ι:k →+* ℂ)
lemma tame_eval (a:A):TameFn (A.z (ι:= ι)) (fun p => p a):= by
  refine ⟨fun hs h => A.analyticAt_eval hs h a,fun {s x} h => ?_⟩
  obtain ⟨t,ht⟩:= Sol.norm_le_restrict ι (Algebra.IsIntegral.isIntegral (R:= L.R) a)
  have hb:Moderate (fun z => (∑ r ∈ t,‖A.res (s z) r‖) + 1) x :=
    Moderate.add (Moderate.sum fun r _ => (Moderate.of_meromorphicAt
      (L.meromorphicAt_eval (s:= fun z => A.res (s z)) h r)).norm) (.const _)
  exact hb.of_isBigO (.of_bound 1 (.of_forall fun z => by
    rw [one_mul]
    exact (ht (s z)).trans (le_abs_self _)))
end Cover
namespace Line
variable (L:Line ℂ)
public abbrev Base:Set ℂ:= U (L.poles (RingHom.id ℂ))
public def baseEval (z:L.Base):Sol (RingHom.id ℂ) L.R:= (L.solEquiv _).symm z
@[simp] lemma baseEval_t (z:L.Base):L.baseEval z L.t = z:= L.eval_t ..
lemma tame_baseEval (r:L.R):TameFn Subtype.val (fun z => L.baseEval z r) :=
  ((Cover.unit L).tame_eval (RingHom.id ℂ) r).comp (p:= L.baseEval)
    (L.solEquiv _).symm.continuous (L.baseEval_t)
lemma rational {f:L.Base→ ℂ} (h:TameFn Subtype.val f) :
    ∃ r:L.R,∀ z,L.baseEval z r = f z:= by
  let S:= L.poles (RingHom.id ℂ)
  have hco:(fun w => (toU S w:ℂ)) =ᶠ[cofinite] id :=
    S.finite_toSet.eventually_cofinite_notMem.mono fun _ => coe_toU
  let g (n:ℕ) (w:ℂ):= L.d.eval w ^ n * f (toU S w)
  have hd (w:ℂ):DifferentiableAt ℂ (fun w => L.d.eval w) w :=
    (L.d.hasDerivAt w).differentiableAt
  have aux:∀ᶠ n in atTop,∀ a ∈ S,DifferentiableAt ℂ (g n) a:= by
    refine (eventually_all_finset _).mpr fun a ha =>
      Moderate.pole_extend (hd a) ((L.mem_poles ..).mp ha)
        (h.growth (s:= toU S) (analyticAt_id.meromorphicAt.congr ?_))
    exact hco.symm.filter_mono (nhdsNE_le_cofinite a)
  obtain ⟨n,hn⟩:= aux.exists
  have ent:Differentiable ℂ (g n):= by
    intro a
    by_cases ha:a ∈ S
    · exact hn a ha
    let z:U S:= ⟨a,ha⟩
    refine ((hd a).pow n).mul (h.hol (s:= toU S) ?_ ?_).differentiableAt
    · change ContinuousAt (toU S) z
      rw [ContinuousAt,toU_coe]; exact tendsto_toU _
    · exact analyticAt_id.congr (EventuallyEq.symm (eventually_coe_toU z))
  have hi:Moderate (fun w => g n w⁻¹) 0:= by
    have e:(fun w => (toU S w⁻¹:ℂ)) =ᶠ[𝓝[≠] 0] Inv.inv :=
      (hco.comp_tendsto inv_injective.tendsto_cofinite).filter_mono (nhdsNE_le_cofinite _)
    have m:MeromorphicAt (Subtype.val ∘ toU S ∘ Inv.inv) 0 :=
      analyticAt_id.meromorphicAt.inv.congr e.symm
    refine Moderate.mul (Moderate.pow ?_ n) (h.growth m)
    apply ((L.tame_baseEval (algebraMap ℂ[X] L.R L.d)).growth m).congr
    filter_upwards [e] with w ew
    rw [Function.comp_apply,Function.comp_apply,L.sol_poly,L.baseEval_t,ew]; rfl
  obtain ⟨k,hk⟩:= hi
  have hb:g n =O[cobounded ℂ] (· ^ k):= by
    simpa only [Function.comp_def,inv_inv,sub_zero] using
      hk.comp_tendsto tendsto_inv₀_cobounded'
  obtain ⟨q,-,hq⟩:= ent.exists_polynomial_of_isBigO hb
  obtain ⟨r,hr⟩:= (L.d_unit.pow n).exists_left_inv
  refine ⟨r * algebraMap ℂ[X] L.R q,fun z => ?_⟩
  have he:L.baseEval z r * L.d.eval z.val ^ n = 1:= by
    simpa only [map_mul,map_pow,map_one,L.sol_poly,L.baseEval_t] using! congrArg (L.baseEval z) hr
  rw [map_mul,L.sol_poly,L.baseEval_t]
  change _ * q.eval z.val = _
  rw [← hq]; unfold g; rw [toU_coe,← mul_assoc,he,one_mul]
end Line
end OAT.Curves
namespace IsCoveringMap
variable {X:Type*} [TopologicalSpace X] {S:Finset ℂ}
    {p:X→ U S}
lemma eventually_monodromy_direct (hp:IsCoveringMap p) (x:X) :
    ∀ᶠ y in 𝓝 x,hp.monodromy (direct (p x) (p y)) ⟨x,rfl⟩ = ⟨y,rfl⟩:= by
  have:= Covering.locallyPath hp
  obtain ⟨r,hr,hB⟩:= Metric.isOpen_iff.mp (isOpen_U S) _ (p x).property
  filter_upwards [pathComponentIn_mem_nhds
    ((continuous_subtype_val.comp hp.continuous).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds _ hr))] with y hy
  obtain ⟨γ,hγ⟩:= hy
  rw [← eq_direct (p:= γ.map hp.continuous) (convex_ball _ _) hB hγ]
  exact hp.monodromy_map (.mk γ)
lemma tendsto_monodromy_direct (hp:IsCoveringMap p) {a:U S} (x:Pfiber p a) :
    Tendsto (fun b => (hp.monodromy (direct a b) x).val) (𝓝 a) (𝓝 x.val):= by
  obtain ⟨x,hx⟩:= x
  change p x = a at hx
  subst a
  rw [← hp.isLocalHomeomorph.map_nhds_eq x,tendsto_map'_iff]
  exact tendsto_id.congr' ((hp.eventually_monodromy_direct x).mono fun _ h =>
    congrArg Subtype.val h.symm)
end IsCoveringMap
namespace OAT.Curves
variable {X:Type} [TopologicalSpace X] {S:Finset ℂ}
    {p:X→ U S}
lemma TameFn.trace {f:X→ ℂ} (hf:TameFn (Subtype.val ∘ p) f)
    (hp:FinCovering p) :
    TameFn Subtype.val (fun a => ∑ᶠ x:Pfiber p a,f x.val):= by
  have:= hp.finite
  let (a:U S):Fintype (Pfiber p a):= Fintype.ofFinite _
  let lift (s:ℂ→ U S) (a:ℂ) (x:Pfiber p (s a)) (w:ℂ) :=
    (hp.covering.monodromy (direct _ (s w)) x).val
  have key s a:(fun b => ∑ᶠ x:Pfiber p b,f x.val) ∘ s =
      fun w => ∑ x,f (lift s a x w):= by
    funext w
    rw [Function.comp_apply,finsum_eq_sum_of_fintype]
    exact (((Covering.action hp.covering).act (direct (s a) (s w))).sum_comp
      (fun x => f x.val)).symm
  have proj s a x:(Subtype.val ∘ p) ∘ lift s a x = Subtype.val ∘ s :=
    funext fun w => congrArg Subtype.val (hp.covering.monodromy (direct _ (s w)) x).property
  constructor
  · intro s a hs h
    rw [key s a]
    refine Finset.analyticAt_fun_sum _ fun x _ => hf.hol ?_ (by rwa [proj])
    unfold ContinuousAt
    have:lift s a x a = x.val:= by simp [lift,hp.covering.monodromy_refl]
    rw [this]; exact (hp.covering.tendsto_monodromy_direct x).comp hs
  · intro s a h
    rw [key s a]
    exact Moderate.sum fun x _ => hf.growth (by rwa [proj])
namespace Cover
lemma proj_finCovering {k:Type} [Field k] {L:Line k} (A:Cover L) (ι:k →+* ℂ) :
    FinCovering (A.proj ι) :=
  ⟨A.isCoveringMap ι,A.finite_fiber_proj ι⟩
variable {L:Line ℂ} (A:Cover L)
lemma pt_baseEval (x:L.Base) (p:A.Fiber (RingHom.id ℂ) x.val) (r:L.R) :
    p.val (algebraMap L.R A r) = L.baseEval x r:= by
  have e:A.res p.val = L.baseEval x:= L.sol_ext (p.property.trans (L.baseEval_t _).symm)
  exact DFunLike.congr_fun e r
lemma algebraize {f:A.Pt (RingHom.id ℂ)→ ℂ} (h:TameFn A.z f) :
    ∃ a:A,∀ p:A.Pt (RingHom.id ℂ),p a = f p:= by
  classical
  let b:= A.basis
  let c:= A.traceDual b
  have hcoeff i:∃ r:L.R,∀ x:L.Base,
      L.baseEval x r = ∑ p:A.Fiber (RingHom.id ℂ) x.val,f p.val * p.val (c i):= by
    obtain ⟨r,e⟩:= L.rational ((h.mul (A.tame_eval (RingHom.id ℂ) (c i))).trace (p:= A.proj (RingHom.id ℂ)) (A.proj_finCovering (RingHom.id ℂ)))
    refine ⟨r,fun x => ?_⟩
    rw [e x,← finsum_comp_equiv (A.projFiber (RingHom.id ℂ) x).symm,finsum_eq_sum_of_fintype]
    rfl
  choose r hr using hcoeff
  refine ⟨∑ i,b i * algebraMap L.R A (r i),?_⟩
  suffices ∀ x:L.Base,∀ p:A.Fiber (RingHom.id ℂ) x.val,
      p.val (∑ i,b i * algebraMap L.R A (r i)) = f p.val from
    fun p => this (A.proj (RingHom.id ℂ) p) ⟨p,rfl⟩
  intro x p
  have dot:= (A.isSplitting (L.eval_isUnit_coe (RingHom.id ℂ) x).ne_zero).dot b p
  simp only [map_sum,map_mul,A.pt_baseEval x p,hr,Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold c
  simp_rw [mul_left_comm (p.val (b _)) (f _),← Finset.mul_sum,dot]
  simp
end Cover
end OAT.Curves
end
end
end

-- Curves.Paths.GalRel
section
section
noncomputable section
namespace OAT
open Set Function Filter Topology
namespace Sol
variable {R A:Type*} [CommRing R] [CommRing A] [Algebra R A]
  {ι ι' ι'':R →+* ℂ} {x:Sol ι A} {x':Sol ι' A} {x'':Sol ι'' A}
  {σ τ:Gal(ℂ/ℚ)}
public def Conj (σ:Gal(ℂ/ℚ)) (x:Sol ι A) (x':Sol ι' A):Prop :=
  ∀ a,σ (x a) = x' a
theorem Conj.base (h:Conj σ x x') (r:R):σ (ι r) = ι' r:= by
  simpa using h (algebraMap R A r)
theorem Conj.one (x:Sol ι A):Conj 1 x x:= fun _ => rfl
theorem Conj.inv (h:Conj σ x x'):Conj (σ⁻¹) x' x:= by
  intro a; rw [← h]; exact σ.symm_apply_apply _
theorem Conj.trans (h:Conj σ x x') (h':Conj τ x' x'') :
    Conj (τ * σ) x x'' :=
  fun a => (congrArg τ (h a)).trans (h' a)
public def conj (σ:Gal(ℂ/ℚ)) (h:∀ r,σ (ι r) = ι' r):Sol ι A ≃ Sol ι' A where
  toFun x:= (x.map σ).ofEq (RingHom.ext h)
  invFun x':= (x'.map σ.symm).ofEq (RingHom.ext (fun r => by
    change σ.symm (ι' r) = _
    rw [← h,σ.symm_apply_apply]))
  left_inv _:= ext fun _ => σ.symm_apply_apply _
  right_inv _:= ext fun _ => σ.apply_symm_apply _
@[simp] theorem conj_apply (h) (x:Sol ι A) (a) :
    conj (ι':= ι') σ h x a = σ (x a):= rfl
@[simp] theorem Conj.conj (σ:Gal(ℂ/ℚ)) (h) (x:Sol ι A) :
    Conj σ x (Sol.conj (ι':= ι') σ h x):= fun _ => rfl
theorem Conj.conj_eq (h:Conj σ x x') :
    Sol.conj σ h.base x = x':= ext h
end Sol
namespace Curves
public structure FinEt (k A:Type) [Field k] [CommRing A] [Algebra k A] where
  carrier:Type
  [ring:CommRing carrier]
  [alg:Algebra k carrier]
  [alg₀:Algebra A carrier]
  [tower:IsScalarTower k A carrier]
  [etale:Algebra.Etale A carrier]
  [finite:Module.Finite A carrier]
public noncomputable instance _inst_a0e1_ring_1:{k A:Type}→ [inst:Field.{0} k]→ [inst_1:CommRing.{0} A]→ [inst_2:Algebra.{0,0} k A]→ (self:OAT.Curves.FinEt k A)→ CommRing.{0} self.carrier:= @_root_.OAT.Curves.FinEt.ring
public noncomputable instance _inst_a0e1_alg_2:{k A:Type}→ [inst:Field.{0} k]→ [inst_1:CommRing.{0} A]→ [inst_2:Algebra.{0,0} k A]→ (self:OAT.Curves.FinEt k A)→ Algebra.{0,0} k self.carrier:= @_root_.OAT.Curves.FinEt.alg
public noncomputable instance _inst_a0e1_alg__3:{k A:Type}→ [inst:Field.{0} k]→ [inst_1:CommRing.{0} A]→ [inst_2:Algebra.{0,0} k A]→ (self:OAT.Curves.FinEt k A)→ Algebra.{0,0} A self.carrier:= @_root_.OAT.Curves.FinEt.alg₀
public noncomputable instance _inst_a0e1_tower_4:∀ {k A:Type} [inst:Field.{0} k] [inst_1:CommRing.{0} A] [inst_2:Algebra.{0,0} k A] (self:OAT.Curves.FinEt k A),IsScalarTower.{0,0,0} k A self.carrier:= @_root_.OAT.Curves.FinEt.tower
public noncomputable instance _inst_a0e1_etale_5:∀ {k A:Type} [inst:Field.{0} k] [inst_1:CommRing.{0} A] [inst_2:Algebra.{0,0} k A] (self:OAT.Curves.FinEt k A),Algebra.Etale.{0,0} A self.carrier:= @_root_.OAT.Curves.FinEt.etale
public noncomputable instance _inst_a0e1_finite_6:∀ {k A:Type} [inst:Field.{0} k] [inst_1:CommRing.{0} A] [inst_2:Algebra.{0,0} k A] (self:OAT.Curves.FinEt k A),Module.Finite.{0,0} A self.carrier:= @_root_.OAT.Curves.FinEt.finite
variable {k A:Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι':k →+* ℂ} {σ:Gal(ℂ/ℚ)}
  {x y z:Sol ι A} {x' y' z':Sol ι' A}
namespace FinEt
public instance:CoeSort (FinEt k A) Type:= ⟨carrier⟩
public def of (k A:Type) [Field k] [CommRing A] [Algebra k A]
    (B:Type) [CommRing B] [Algebra A B] [Algebra.Etale A B] [Module.Finite A B] :
    FinEt k A :=
  letI:= ((algebraMap A B).comp (algebraMap k A)).toAlgebra
  { carrier:= B
    tower:= IsScalarTower.of_algebraMap_eq (fun _ => rfl) }
variable (B:FinEt k A)
public abbrev proj (ι:k →+* ℂ):C(Sol ι B,Sol ι A):= Sol.restrictC A
theorem proj_finCovering (ι:k →+* ℂ):FinCovering (B.proj ι) :=
  ⟨Sol.isCoveringMap_restrict _,Sol.finite_restrictFiber B⟩
public abbrev Fiber (x:Sol ι A):= Sol x.toRingHom B
public def fiberEquiv (x:Sol ι A):Pfiber (B.proj ι) x ≃ B.Fiber x :=
  Sol.restrictFiberEquiv _ _
public instance (x:Sol ι A):Finite (B.Fiber x) :=
  have:= (B.proj_finCovering ι).finite x
  Finite.of_equiv _ (B.fiberEquiv x)
public def action (ι:k →+* ℂ):PathAction (B.Fiber (ι:= ι)) :=
  (Covering.action (B.proj_finCovering ι).covering).rename B.fiberEquiv
public def fiberIso (ι:k →+* ℂ) :
    (Covering.action (B.proj_finCovering ι).covering).Iso (B.action ι) :=
  (Covering.action (B.proj_finCovering ι).covering).renameIso B.fiberEquiv
public def tr (p:ProPath x y):B.Fiber x ≃ B.Fiber y :=
  (B.action ι).proAct p
@[simp] theorem tr_refl (x:Sol ι A):B.tr (.refl x) = .refl _ :=
  (B.action ι).proAct_refl
@[simp] theorem tr_symm (p:ProPath x y):B.tr p.symm = (B.tr p).symm :=
  (B.action ι).proAct_symm p
@[simp] theorem tr_trans (p:ProPath x y) (q:ProPath y z) (u:B.Fiber x) :
    B.tr (p.trans q) u = B.tr q (B.tr p u) :=
  (B.action ι).proAct_trans p q u
theorem lc (x y:Sol ι A) (u:B.Fiber x) :
    IsLocallyConstant (fun p:ProPath x y => B.tr p u) :=
  (B.action ι).lc u
public def point (u:B.Fiber x):Sol ι B :=
  ((B.fiberEquiv x).symm u).val
@[simp] theorem point_apply (u:B.Fiber x) (a):B.point u a = u a:= rfl
theorem proj_point (u:B.Fiber x):B.proj ι (B.point u) = x :=
  ((B.fiberEquiv x).symm u).property
theorem tr_eq_iff (p:ProPath x y) (u:B.Fiber x) (v:B.Fiber y) :
    B.tr p u = v ↔ ∃ q:ProPath (B.point u) (B.point v),
      q.map (B.proj ι) = p.cast (B.proj_point u) (B.proj_point v):= by
  have:= (B.proj_finCovering ι).finite x
  rw [← ((B.fiberIso ι).symm.e y).injective.eq_iff,tr,← (B.fiberIso ι).symm.proAct,
    Covering.proAct_eq_iff]
  rfl
theorem tr_natural {k₂ A₂:Type} [Field k₂] [CommRing A₂] [Algebra k₂ A₂] (D:FinEt k₂ A₂)
    {ι₂:k₂ →+* ℂ} (f:C(Sol ι A,Sol ι₂ A₂))
    (φ:A₂ →+* A) (hf:∀ x a,f x a = x (φ a))
    (ψ:D →+* B) (hψ:∀ a,ψ (algebraMap A₂ D a) = algebraMap A B (φ a))
    (p:ProPath x y) (u:B.Fiber x) (v:D.Fiber (f x)) (h:∀ b,v b = u (ψ b)) (b:D) :
    D.tr (p.map f) v b = B.tr p u (ψ b):= by
  let r x (u:B.Fiber x):D.Fiber (f x) :=
    ⟨u.toRingHom.comp ψ,fun a => by simp [hψ,hf]⟩
  let g:C(Sol ι B,Sol ι₂ D) :=
    ⟨fun a => D.point (r (B.proj ι a) (B.fiberEquiv _ ⟨a,rfl⟩)),
      (Sol.continuous_iff _).mpr fun d => Sol.continuous_apply (ψ d)⟩
  have hg a:D.proj ι₂ (g a) = f (B.proj ι a):= D.proj_point _
  obtain ⟨q,hq⟩:= (B.tr_eq_iff p u _).mp rfl
  rw [show v = r x u from Sol.ext h]
  have e:D.tr (p.map f) (r x u) = r y (B.tr p u):= by
    refine (D.tr_eq_iff ..).mpr ⟨q.map g,?_⟩
    erw [← ProPath.map_comp,ProPath.map_congr q
      (f:= (D.proj ι₂).comp g) (g:= f.comp (B.proj ι)) hg,ProPath.map_comp,
      hq,ProPath.map_cast,ProPath.cast_cast]
    rfl
  exact DFunLike.congr_fun e b
theorem tr_comp {B D:FinEt k A} (f:D →ₐ[A] B) (p:ProPath x y) (u:B.Fiber x) :
    D.tr p (u.comp f) = (B.tr p u).comp f:= by
  have h:= B.tr_natural D (.id _) (.id _) (fun _ _ => rfl) _ (f.commutes) p u
    (u.comp f) (fun _ => rfl)
  rw [ProPath.map_id] at h
  exact Sol.ext h
open TensorProduct in
theorem baseChange (k₂:Type) {A₂:Type} [Field k₂] [CommRing A₂] [Algebra k₂ A₂]
    (φ:A →+* A₂) :
    ∃ (D:FinEt k₂ A₂) (ψ:B →+* D),IsChange φ ψ:= by
  let:= φ.toAlgebra
  exact ⟨of k₂ A₂ (A₂ ⊗[A] B),_,IsChange.tensor A A₂ B⟩
end FinEt
namespace ProPath
public structure GalRel (σ:Gal(ℂ/ℚ)) (p:ProPath x y) (p':ProPath x' y'):Prop where
  source:Sol.Conj σ x x'
  target:Sol.Conj σ y y'
  tr (B:FinEt k A) {u:B.Fiber x} {u':B.Fiber x'} :
    Sol.Conj σ u u'→ Sol.Conj σ (B.tr p u) (B.tr p' u')
namespace GalRel
variable {p:ProPath x y} {p':ProPath x' y'}
theorem tr_conj (h:GalRel σ p p') (B:FinEt k A) (u:B.Fiber x) :
    B.tr p' (Sol.conj σ h.source u) = Sol.conj σ h.target (B.tr p u) :=
  Sol.ext fun b => (h.tr B (Sol.Conj.conj σ h.source u) b).symm
theorem one (p:ProPath x y):GalRel 1 p p:= by
  refine ⟨.one x,.one y,fun B u u' e => ?_⟩
  rw [show u = u' from Sol.ext e]
  exact .one _
theorem inv (h:GalRel σ p p'):GalRel (σ⁻¹) p' p:= by
  refine ⟨h.source.inv,h.target.inv,fun B u u' e => ?_⟩
  exact (h.tr B (inv_inv σ ▸ e.inv)).inv
theorem mul {ι'':k →+* ℂ} {x'' y'':Sol ι'' A} {p'':ProPath x'' y''}
    {τ:Gal(ℂ/ℚ)} (h:GalRel σ p p') (h':GalRel τ p' p'') :
    GalRel (τ * σ) p p'' :=
  ⟨h.source.trans h'.source,h.target.trans h'.target,
    fun B u _ e => (h.tr B (Sol.Conj.conj σ h.source u)).trans (h'.tr B (fun b => e b))⟩
theorem refl (hx:Sol.Conj σ x x'):GalRel σ (.refl x) (.refl x') :=
  ⟨hx,hx,by simp⟩
theorem trans {q:ProPath y z} {q':ProPath y' z'}
    (h:GalRel σ p p') (h':GalRel σ q q') :
    GalRel σ (p.trans q) (p'.trans q'):= by
  refine ⟨h.source,h'.target,fun B u u' e => ?_⟩
  rw [FinEt.tr_trans,FinEt.tr_trans]
  exact h'.tr B (h.tr B e)
theorem symm (h:GalRel σ p p'):GalRel σ p.symm p'.symm:= by
  refine ⟨h.target,h.source,fun B u u' e => ?_⟩
  rw [FinEt.tr_symm,FinEt.tr_symm]
  have:Sol.conj σ h.source ((B.tr p).symm u) = (B.tr p').symm u':= by
    apply (B.tr p').injective
    rw [h.tr_conj,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact Sol.ext e
  exact DFunLike.congr_fun this
theorem cast (h:GalRel σ p p') {a b:Sol ι A} {a' b':Sol ι' A}
    (ha:a = x) (hb:b = y) (ha':a' = x') (hb':b' = y') :
    GalRel σ (p.cast ha hb) (p'.cast ha' hb'):= by subst_vars; exact h
theorem map (h:GalRel σ p p')
    {l R:Type} [Field l] [CommRing R] [Algebra l R] {j j':l →+* ℂ}
    (φ:R →+* A)
    {f:C(Sol ι A,Sol j R)} {f':C(Sol ι' A,Sol j' R)}
    (hf:∀ x a,f x a = x (φ a)) (hf':∀ x a,f' x a = x (φ a)) :
    GalRel σ (p.map f) (p'.map f'):= by
  refine ⟨fun a => by rw [hf,hf']; exact h.source _,
    fun a => by rw [hf,hf']; exact h.target _,fun D u u' e d => ?_⟩
  obtain ⟨B,ψ,hψ⟩:= D.baseChange k φ
  let v:B.Fiber x :=
    (hψ.sol x.toRingHom).symm (u.ofEq (RingHom.ext (hf x)))
  have hv (b):u b = v (ψ b) :=
    (hψ.sol_symm_apply x.toRingHom (u.ofEq (RingHom.ext (hf x))) b).symm
  have hv' (b):u' b = Sol.conj σ h.source v (ψ b):= by rw [← e b,hv]; rfl
  rw [B.tr_natural D f φ hf ψ hψ.commutes p v u hv d,
    B.tr_natural D f' φ hf' ψ hψ.commutes p' _ u' hv' d,h.tr_conj]
  rfl
end GalRel
end ProPath
public class ProGalois:Prop where
  exists_unique {k A:Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    {ι ι':k →+* ℂ} {x y:Sol ι A} {x' y':Sol ι' A}
    {σ:Gal(ℂ/ℚ)} (hx:Sol.Conj σ x x') (hy:Sol.Conj σ y y')
    (p:ProPath x y):∃! p':ProPath x' y',ProPath.GalRel σ p p'
namespace ProPath
variable [ProGalois] [SmoothCurve k A]
theorem GalRel.unique {p:ProPath x y} {p' p'':ProPath x' y'}
    (h:GalRel σ p p') (h':GalRel σ p p''):p' = p'' :=
  (ProGalois.exists_unique h.source h.target p).unique h h'
theorem finite_ext {p q:ProPath x y}
    (h:∀ (B:FinEt k A) (u:B.Fiber x),B.tr p u = B.tr q u) :
    p = q:= by
  refine (GalRel.one p).unique ⟨.one x,.one y,fun B u u' e => ?_⟩
  rw [h,show u = u' from Sol.ext e]
  exact .one _
theorem continuous_of_tr {X:Type*} [TopologicalSpace X] {g:X→ ProPath x y}
    (h:∀ (B:FinEt k A) (u:B.Fiber x),Continuous fun t => B.tr (g t) u) :
    Continuous g:= by
  let r (p:ProPath x y) (B:FinEt k A) (u:B.Fiber x):= B.tr p u
  have hr:Continuous r :=
    continuous_pi (fun B => continuous_pi fun u => (B.lc _ _ u).continuous)
  have he:Injective r :=
    fun _ _ e => finite_ext (fun B u => congrFun (congrFun e B) u)
  exact (hr.isClosedEmbedding he).isEmbedding.continuous_iff.mpr
    (continuous_pi fun B => continuous_pi fun u => h B u)
theorem GalRel.continuous {X:Type*} [TopologicalSpace X]
    {g:X→ Gal(ℂ/ℚ)} {p:X→ ProPath x y} {p':X→ ProPath x' y'}
    (h:∀ t,GalRel (g t) (p t) (p' t)) (hc:Continuous p)
    (hx:∀ (B:FinEt k A) (u:B.Fiber x),
      Continuous fun t => Sol.conj (g t) (h t).source u)
    (hy:∀ (B:FinEt k A) (u:B.Fiber y),
      Continuous fun t => Sol.conj (g t) (h t).target u) :
    Continuous p':= by
  refine continuous_of_tr fun B u' => continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨u,rfl⟩:= (Sol.conj (g t) (h t).source).surjective u'
  apply (hy B (B.tr (p t) u)).continuousAt.congr_of_eventuallyEq
  have:∀ᶠ s in 𝓝 t,Sol.conj (g s) (h s).source u = Sol.conj (g t) (h t).source u :=
    by simpa [nhds_discrete,tendsto_pure] using (hx B u).tendsto t
  filter_upwards [this,(hc.tendsto t).eventually ((B.lc _ _ u).eventually_eq _)] with s e e'
  rw [← e,(h s).tr_conj,e']
variable (σ)
theorem GalRel.continuous_right {X:Type*} [TopologicalSpace X]
    {p:X→ ProPath x y} {p':X→ ProPath x' y'}
    (h:∀ t,GalRel σ (p t) (p' t)) (hc:Continuous p) :
    Continuous p':= by
  rcases isEmpty_or_nonempty X with _|⟨⟨t⟩⟩
  · exact continuous_of_discreteTopology
  exact GalRel.continuous h hc
    (fun _ u => continuous_const (y:= Sol.conj σ (h t).source u))
    (fun _ u => continuous_const (y:= Sol.conj σ (h t).target u))
public def gal (hx:Sol.Conj σ x x') (hy:Sol.Conj σ y y'):ProPath x y ≃ₜ ProPath x' y' where
  toFun p:= (ProGalois.exists_unique hx hy p).exists.choose
  invFun q:= (ProGalois.exists_unique hx.inv hy.inv q).exists.choose
  left_inv p:= (ProGalois.exists_unique hx.inv hy.inv _).exists.choose_spec.unique
    ((ProGalois.exists_unique hx hy p).exists.choose_spec.inv)
  right_inv q:= (ProGalois.exists_unique hx hy _).exists.choose_spec.unique
    (by simpa only [inv_inv] using (ProGalois.exists_unique hx.inv hy.inv q).exists.choose_spec.inv)
  continuous_toFun:= GalRel.continuous_right _
    (fun p => (ProGalois.exists_unique hx hy p).exists.choose_spec) continuous_id
  continuous_invFun:= GalRel.continuous_right _
    (fun q => (ProGalois.exists_unique hx.inv hy.inv q).exists.choose_spec) continuous_id
theorem galRel (hx:Sol.Conj σ x x') (hy:Sol.Conj σ y y') (p:ProPath x y) :
    GalRel σ p (gal σ hx hy p) :=
  (ProGalois.exists_unique hx hy p).exists.choose_spec
variable {σ} in
theorem GalRel.gal_eq {p:ProPath x y} {q:ProPath x' y'}
    (h:GalRel σ p q):gal σ h.source h.target p = q :=
  (galRel ..).unique h
theorem gal_eq_iff (hx:Sol.Conj σ x x') (hy:Sol.Conj σ y y')
    (p:ProPath x y) (q:ProPath x' y'):gal σ hx hy p = q ↔ GalRel σ p q :=
  ⟨fun e => e ▸ galRel ..,GalRel.gal_eq⟩
theorem gal_trans (hx:Sol.Conj σ x x') (hy:Sol.Conj σ y y')
    (hz:Sol.Conj σ z z') (p:ProPath x y) (q:ProPath y z) :
    gal σ hx hz (p.trans q) = (gal σ hx hy p).trans (gal σ hy hz q) :=
  (galRel ..).unique ((galRel ..).trans (galRel ..))
theorem gal_one (p:ProPath x y) :
    gal 1 (.one x) (.one y) p = p :=
  (galRel ..).unique (.one _)
theorem symm_gal (hx:Sol.Conj σ x x') (hy:Sol.Conj σ y y') :
    (gal σ hx hy).symm = gal (σ⁻¹) hx.inv hy.inv:= by
  ext
  rfl
theorem gal_mul {ι'':k →+* ℂ} {x'' y'':Sol ι'' A}
    {τ:Gal(ℂ/ℚ)} (hx:Sol.Conj σ x x') (hy:Sol.Conj σ y y')
    (hx':Sol.Conj τ x' x'') (hy':Sol.Conj τ y' y'') (p:ProPath x y) :
    gal (τ * σ) (hx.trans hx') (hy.trans hy') p =
      gal τ hx' hy' (gal σ hx hy p) :=
  ((galRel ..).mul (galRel ..)).gal_eq
end ProPath
end Curves
namespace Sol
section
variable {R A T:Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing T]
public def extend (x:Sol (RingHom.id R) A) (ι:R →+* T):Sol ι A:= x.map ι
@[simp] theorem extend_apply (x:Sol (RingHom.id R) A) (ι:R →+* T) (a) :
    x.extend ι a = ι (x a):= rfl
theorem conj_extend (x:Sol (RingHom.id R) A) {σ:Gal(ℂ/ℚ)} {ι ι':R →+* ℂ}
    (e:∀ r,σ (ι r) = ι' r):Conj σ (x.extend ι) (x.extend ι') :=
  fun a => e (x a)
end
variable {R A:Type*} [CommRing R] [CommRing A] [Algebra R A]
  {ι ι':R →+* ℂ} {x:Sol ι A} {σ:Gal(ℂ/ℚ)}
public def Algebraic (x:Sol ι A):Prop :=
  ∀ a,x a ∈ qbar
theorem algebraic_integral [Algebra.IsIntegral R A]
    (h:∀ r,ι r ∈ qbar) (x:Sol ι A):x.Algebraic:= by
  let:= ι.toAlgebra
  let:= (ι.codRestrict qbar h).toAlgebra
  have:IsScalarTower R qbar ℂ:= IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro a
  have:IsIntegral R (x a) :=
    (Algebra.IsIntegral.isIntegral a).map (equivAlgHom x)
  exact mem_algebraicClosure_iff.mpr ((this.tower_top (A:= qbar)).isAlgebraic.restrictScalars ℚ)
theorem Algebraic.continuous_conj {X:Type*} [TopologicalSpace X] (hx:x.Algebraic)
    (g:X→ Gal(ℂ/ℚ)) (hc:Continuous (galRes ∘ g))
    (h:∀ t r,g t (ι r) = ι' r) :
    Continuous (fun t => Sol.conj (g t) (h t) x):= by
  refine (continuous_iff _).mpr (fun a => continuous_iff_continuousAt.mpr fun t => ?_)
  refine tendsto_nhds_of_eventually_eq ?_
  let u:qbar:= ⟨x a,hx a⟩
  exact ((hc.tendsto t).eventually (eventually_krull_apply_eq
    (Algebra.IsAlgebraic.isAlgebraic u) _)).mono (fun s e => by
      simpa only [Function.comp_apply,coe_galRes,conj_apply] using congrArg Subtype.val e)
theorem Algebraic.conj (hx:x.Algebraic) {x':Sol ι' A} (h:Conj σ x x') :
    x'.Algebraic :=
  fun a => (h a) ▸ mem_algebraicClosure_iff.mpr
    ((mem_algebraicClosure_iff.mp (hx a)).algHom σ.toAlgHom)
theorem Conj.of_galRes_eq (hx:x.Algebraic)
    {x':Sol ι' A} (h:Conj σ x x') {τ:Gal(ℂ/ℚ)} (e:galRes τ = galRes σ) :
    Conj τ x x' :=
  fun a => (coe_galRes τ ⟨x a,hx a⟩).symm.trans (by rw [e,coe_galRes]; exact h a)
theorem algebraic_extend {k:Type*} [Field k] [NumberField k] [Algebra k A]
    (x:Sol (RingHom.id k) A) (ι:k →+* ℂ):(x.extend ι).Algebraic :=
  fun a => mem_algebraicClosure_iff.mpr
    ((Algebra.IsAlgebraic.isAlgebraic (x a)).algHom ⟨ι,fun r => by simp⟩)
theorem conj_extend_fixed
    {K:IntermediateField ℚ ℂ} [NumberField K] [Algebra K A]
    (x:Sol (RingHom.id K) A)
    (h:galRes σ ∈ GK K) :
    Conj σ (x.extend (algebraMap K ℂ)) (x.extend (algebraMap K ℂ)) :=
  conj_extend x (fun a => (galRes_mem_GK K).mp h _ a.property)
end Sol
namespace Curves
variable {k A:Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι':k →+* ℂ} {σ τ:Gal(ℂ/ℚ)}
  {x y:Sol ι A} {x' y':Sol ι' A}
theorem FinEt.algebraic (B:FinEt k A) (hx:x.Algebraic) (u:B.Fiber x) :
    Sol.Algebraic u :=
  Sol.algebraic_integral hx u
namespace ProPath
theorem GalRel.of_galRes_eq {p:ProPath x y} {p':ProPath x' y'}
    (h:GalRel σ p p') (hx:x.Algebraic) (hy:y.Algebraic)
    (e:galRes τ = galRes σ):GalRel τ p p' :=
  ⟨h.source.of_galRes_eq hx e,h.target.of_galRes_eq hy e,
    fun B _ _ g => (h.tr B (g.of_galRes_eq (B.algebraic hx _) e.symm)).of_galRes_eq
      (B.algebraic hy _) e⟩
variable [ProGalois] [SmoothCurve k A]
theorem continuous_gal {X:Type*} [TopologicalSpace X]
    {g:X→ Gal(ℂ/ℚ)} {p:X→ ProPath x y}
    (hx:x.Algebraic) (hy:y.Algebraic)
    (hx':∀ t,Sol.Conj (g t) x x') (hy':∀ t,Sol.Conj (g t) y y')
    (hc:Continuous (galRes ∘ g)) (hp:Continuous p) :
    Continuous (fun t => gal (g t) (hx' t) (hy' t) (p t)) :=
  GalRel.continuous (fun _ => galRel ..) hp
    (fun B u => (B.algebraic hx u).continuous_conj g hc hx')
    (fun B u => (B.algebraic hy u).continuous_conj g hc hy')
end ProPath
public def liftGQ (g:GQ):Gal(ℂ/ℚ):= (galRes_surjective g).choose
@[simp] theorem galRes_liftGQ (g:GQ):galRes (liftGQ g) = g :=
  (galRes_surjective g).choose_spec
theorem liftGQ_apply (g:GQ) (x:qbar):liftGQ g (x:ℂ) = (g x:ℂ):= by
  rw [← coe_galRes,galRes_liftGQ]
namespace ProPath
section
variable {K:IntermediateField ℚ ℂ} [NumberField K]
    {R:Type} [CommRing R] [Algebra K R]
    [ProGalois] [SmoothCurve K R]
public def galK (x y:Sol (RingHom.id K) R) (g:GK K) :
    ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) ≃ₜ ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) :=
  gal (liftGQ g)
    (x.conj_extend_fixed (by rw [galRes_liftGQ]; exact g.property))
    (y.conj_extend_fixed (by rw [galRes_liftGQ]; exact g.property))
variable (x y z:Sol (RingHom.id K) R)
theorem galK_rel (g:GK K) (p:ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)))
    (h:galRes σ = g) :
    GalRel σ p (galK x y g p):= by
  unfold galK
  exact (galRel ..).of_galRes_eq (x.algebraic_extend _) (y.algebraic_extend _)
    (by rw [galRes_liftGQ,h])
theorem galK_mul (g h:GK K) (p) :
    galK x y (h*g) p = galK x y h (galK x y g p) :=
  (galK_rel x y _ p (σ:= liftGQ h * liftGQ g) (by simp)).unique
    ((galK_rel _ _ g p (galRes_liftGQ _)).mul (galK_rel _ _ h _ (galRes_liftGQ _)))
@[simp] theorem galK_one (p):galK x y 1 p = p :=
  (galK_rel x y 1 p (σ:= 1) (by simp)).unique (.one p)
theorem galK_trans (g:GK K) (p q) :
    galK x z g (p.trans q) = (galK x y g p).trans (galK y z g q) :=
  gal_trans _ _ _ _ _ _
theorem continuous_galK {X:Type*} [TopologicalSpace X] {g:X→ GK K}
    {p:X→ ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))}
    (hc:Continuous g) (hp:Continuous p) :
    Continuous (fun t => galK x y (g t) (p t)):= by
  exact continuous_gal (x.algebraic_extend _) (y.algebraic_extend _)
    (g:= fun t => liftGQ (g t))
    (fun t => x.conj_extend_fixed (by rw [galRes_liftGQ]; exact (g t).property))
    (fun t => y.conj_extend_fixed (by rw [galRes_liftGQ]; exact (g t).property))
    (by simpa [Function.comp_def] using continuous_subtype_val.comp hc)
    hp
end
end ProPath
end Curves
end OAT
end
end
end

-- Curves.Paths.GalExists
section
section
noncomputable section
namespace OAT
open TensorProduct Set Filter Topology
namespace Sol
variable {R A B K K':Type*}
  [CommRing R] [CommRing A] [CommRing B] [CommRing K] [CommRing K']
  [Algebra R A] [Algebra R B] {ι:R →+* K}
public def tensorLift (a:Sol ι A) (b:Sol ι B):Sol ι (A ⊗[R] B) :=
  letI:= ι.toAlgebra
  equivAlgHom.symm (Algebra.TensorProduct.lift
    (equivAlgHom a) (equivAlgHom b) (fun _ _ => .all _ _))
@[simp] theorem tensorLift_tmul (a:Sol ι A) (b:Sol ι B) (x:A) (y:B) :
    tensorLift a b (x ⊗ₜ[R] y) = a x * b y:= by
  let:= ι.toAlgebra
  exact Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => .all _ _) _ _
@[simp] theorem tensorLift_comp_left (a:Sol ι A) (b:Sol ι B) :
    (a.tensorLift b).comp Algebra.TensorProduct.includeLeft = a:= by
  apply Sol.ext; intro x; simp
@[simp] theorem tensorLift_comp_right (a:Sol ι A) (b:Sol ι B) :
    (a.tensorLift b).comp Algebra.TensorProduct.includeRight = b:= by
  apply Sol.ext; intro x; simp
theorem tensor_ext {a b:Sol ι (A ⊗[R] B)}
    (hl:a.comp Algebra.TensorProduct.includeLeft = b.comp Algebra.TensorProduct.includeLeft)
    (hr:a.comp Algebra.TensorProduct.includeRight = b.comp Algebra.TensorProduct.includeRight) :
    a = b :=
  letI:= ι.toAlgebra
  equivAlgHom.injective <| Algebra.TensorProduct.ext
    (congrArg equivAlgHom hl) (congrArg equivAlgHom hr)
theorem tensorLift_map_apply (σ:K →+* K') {ι':R →+* K'}
    {a:Sol ι A} {b:Sol ι B}
    {a':Sol ι' A} {b':Sol ι' B}
    (ha:∀ z,σ (a z) = a' z) (hb:∀ z,σ (b z) = b' z)
    (z:A ⊗[R] B):σ (a.tensorLift b z) = a'.tensorLift b' z:= by
  induction z with
  | zero => simp
  | tmul x y => simp [ha,hb]
  | add u v hu hv => simp only [map_add,hu,hv]
end Sol
namespace Curves
variable {k A:Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι':k →+* ℂ} {σ:Gal(ℂ/ℚ)}
  {x y:Sol ι A} {x' y':Sol ι' A}
namespace FinEt
public instance [SmoothCurve k A] (B:FinEt k A):SmoothCurve k B :=
  SmoothCurve.of_etale k A B
public abbrev tensor (B D:FinEt k A):FinEt k A where
  carrier:= B ⊗[A] D
  etale:= Algebra.Etale.comp A B _
theorem tr_tensorLift (B D:FinEt k A) (p:ProPath x y) (u:B.Fiber x) (v:D.Fiber x) :
    (B.tensor D).tr p (u.tensorLift v) = (B.tr p u).tensorLift (D.tr p v):= by
  apply Sol.tensor_ext
  · rw [← tr_comp,Sol.tensorLift_comp_left,Sol.tensorLift_comp_left]
  · rw [← tr_comp,Sol.tensorLift_comp_right,Sol.tensorLift_comp_right]
theorem tr_tensorLift_eq_iff (B D:FinEt k A) (p:ProPath x y)
    (u:B.Fiber x) (v:D.Fiber x) (u':B.Fiber y) (v':D.Fiber y) :
    (B.tensor D).tr p (u.tensorLift v) = u'.tensorLift v' ↔
      B.tr p u = u' ∧ D.tr p v = v':= by
  rw [tr_tensorLift]
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun z => z.comp Algebra.TensorProduct.includeLeft) h,
      by simpa using congrArg (fun z => z.comp Algebra.TensorProduct.includeRight) h⟩
  · rintro ⟨rfl,rfl⟩
    rfl
theorem exists_tr_iff (B:FinEt k A) (u:B.Fiber x) (v:B.Fiber y) :
    (∃ p,B.tr p u = v) ↔ Joined (B.point u) (B.point v):= by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨q,_⟩:= (B.tr_eq_iff ..).mp h
    exact q.joined
  · intro h
    let q:ProPath (B.point u) (B.point v):= ⟨h,1⟩
    exact ⟨(q.map (B.proj ι)).cast (B.proj_point u).symm (B.proj_point v).symm,
      (B.tr_eq_iff ..).mpr ⟨q,by
        erw [ProPath.cast_cast]
        rfl⟩⟩
end FinEt
theorem ProPath.exists_for_rel (hxy:Joined x y)
    (r:(B:FinEt k A)→ B.Fiber x→ B.Fiber y→ Prop)
    (hj:∀ B u v,r B u v→ Joined (B.point u) (B.point v))
    (ht:∀ B D u v w z,r B u v→ r D w z→ r (B.tensor D) (u.tensorLift w) (v.tensorLift z)) :
    ∃ p,∀ B u v,r B u v→ B.tr p u = v:= by
  let I:= (B:FinEt k A) × (u:B.Fiber x) × {v:B.Fiber y // r B u v}
  rcases isEmpty_or_nonempty I with h|h
  · exact ⟨⟨hxy,1⟩,fun B u v h' => (h.false ⟨B,u,v,h'⟩).elim⟩
  let t (i:I):= {p | i.1.tr p i.2.1 = i.2.2.val}
  have hc i:IsClosed (t i):= ((i.1.lc _ _ _).isClopen_fiber _).isClosed
  have hn i:(t i).Nonempty:= (i.1.exists_tr_iff ..).mpr (hj _ _ _ i.2.2.property)
  have hd:Directed (· ⊇ ·) t:= by
    rintro ⟨B,u,v,hr⟩ ⟨D,w,z,hr'⟩
    refine ⟨⟨_,_,_,ht B D u v w z hr hr'⟩,fun p hp => ?_,fun p hp => ?_⟩
    · exact ((B.tr_tensorLift_eq_iff D p u w v z).mp hp).1
    · exact ((B.tr_tensorLift_eq_iff D p u w v z).mp hp).2
  obtain ⟨p,hp⟩:= IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t hd hn (fun i => (hc i).isCompact) hc
  exact ⟨p,fun B u v h => mem_iInter.mp hp ⟨B,u,v,h⟩⟩
theorem idempotent_eq_of_joined (h:Joined x y) (a:A) (ha:IsIdempotentElem a) :
    x a = y a:= by
  let f (x:Sol ι A):({0,1}:Set ℂ) :=
    ⟨x a,IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map x)⟩
  let p:= h.somePath.map (f:= f) ((Sol.continuous_apply _).subtype_mk _)
  exact congrArg Subtype.val ((isPreconnected_range p.continuous).subsingleton
    ⟨0,p.source⟩ ⟨1,p.target⟩)
variable [CurveComponents]
theorem joined_iff_idempotent [IsAlgClosed k] [SmoothCurve k A] :
    Joined x y ↔ ∀ a,IsIdempotentElem a→ x a = y a:= by
  have:CharZero k:= ι.charZero
  refine ⟨fun h => idempotent_eq_of_joined h,fun h => ?_⟩
  obtain ⟨a,ha,h'⟩:= CurveComponents.cut x
  exact (h' y).mp ((h a ha) ▸ ((h' x).mpr (.refl x)))
theorem joined_iff_tensor_idempotent [SmoothCurve k A]
    {L:Type} [Field L] [IsAlgClosed L] [Algebra k L] (j:L →+* ℂ)
    {x y:Sol (j.comp (algebraMap k L)) A} :
    Joined x y ↔ ∀ a:L ⊗[k] A,IsIdempotentElem a→ x.extendTensor a = y.extendTensor a:= by
  let e:Sol j (L ⊗[k] A) ≃ₜ _:= Sol.tensorHomeomorph
  rw [← joined_iff_idempotent]
  change Joined x y ↔ Joined (e.symm x) (e.symm y)
  exact ⟨fun h => ⟨h.somePath.map e.symm.continuous⟩,
    fun h => by simpa using (show Joined _ _ from ⟨h.somePath.map e.continuous⟩)⟩
theorem joined_conj [SmoothCurve k A]
    (hx:Sol.Conj σ x x') (hy:Sol.Conj σ y y')
    (h:Joined x y):Joined x' y':= by
  let:= ι.toAlgebra
  have he:ι' = (σ:ℂ →+* ℂ).comp (algebraMap k ℂ) :=
    RingHom.ext (fun a => (hx.base a).symm)
  subst ι'
  have key (x:Sol ι A) (x':Sol ((σ:ℂ →+* ℂ).comp (algebraMap k ℂ)) A)
      (hx:Sol.Conj σ x x') (a:ℂ ⊗[k] A) :
      σ (x.extendTensor (σ:= RingHom.id ℂ) a) = x'.extendTensor a:= by
    induction a with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [map_add,h₁,h₂]
    | tmul a b => simp [hx b]
  refine (joined_iff_tensor_idempotent _).mpr (fun a ha => ?_)
  rw [← key x x' hx,← key y y' hy]
  exact congrArg σ ((joined_iff_tensor_idempotent (RingHom.id ℂ)).mp h a ha)
theorem ProPath.exists_galRel [SmoothCurve k A]
    (hx:Sol.Conj σ x x') (hy:Sol.Conj σ y y')
    (p:ProPath x y):∃ p':ProPath x' y',GalRel σ p p':= by
  let r (B:FinEt k A) (u':B.Fiber x') (v':B.Fiber y') :=
    ∃ u:B.Fiber x,Sol.Conj σ u u' ∧ Sol.Conj σ (B.tr p u) v'
  obtain ⟨p',hp'⟩:= ProPath.exists_for_rel (joined_conj hx hy p.joined) r (by
      rintro B u' v' ⟨u,hu,hv⟩
      exact joined_conj (σ:= σ) hu hv ((B.exists_tr_iff ..).mp ⟨p,rfl⟩))
    (by
      rintro B D u' v' w' z' ⟨u,hu,hv⟩ ⟨w,hw,hz⟩
      refine ⟨u.tensorLift w,Sol.tensorLift_map_apply (σ:ℂ →+* ℂ) hu hw,?_⟩
      rw [FinEt.tr_tensorLift]
      exact Sol.tensorLift_map_apply (σ:ℂ →+* ℂ) hv hz)
  refine ⟨p',hx,hy,fun B u u' hu => ?_⟩
  rw [hp' B u' _ ⟨u,hu,Sol.Conj.conj σ hy _⟩]
  exact .conj σ hy _
omit [CurveComponents] in
public abbrev FinEt.trivial (k A:Type) [Field k] [CommRing A] [Algebra k A]:FinEt k A where
  carrier:= A
set_option maxHeartbeats 800000 in
theorem ProPath.exists_tr_of_natural [IsAlgClosed k] [SmoothCurve k A]
    (f:(B:FinEt k A)→ B.Fiber x→ B.Fiber y)
    (hn:∀ (B D:FinEt k A) (g:D.carrier →ₐ[A] B.carrier) (u:B.Fiber x),
      f D (u.comp g) = (f B u).comp g) :
    ∃ p:ProPath x y,∀ (B:FinEt k A) u,B.tr p u = f B u:= by
  have:CharZero k:= ι.charZero
  have hj (B:FinEt k A) (u:B.Fiber x):Joined (B.point u) (B.point (f B u)):= by
    obtain ⟨r,hr,h⟩:= CurveComponents.cut (B.point u)
    have hu:IsUnit (u.toRingHom r):= isUnit_iff_ne_zero.mpr ((h _).mpr (.refl _))
    let D:FinEt k A :=
      { carrier:= Localization.Away r
        etale:= Algebra.Etale.comp A B _
        finite:= .of_surjective (IsScalarTower.toAlgHom A B _).toLinearMap
          (IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem r hr) }
    let i:B →ₐ[A] D:= IsScalarTower.toAlgHom ..
    let v:D.Fiber x:= ⟨IsLocalization.Away.lift r hu,
      fun a => by rw [← i.commutes]; exact (IsLocalization.Away.lift_eq ..).trans (u.commutes a)⟩
    apply (h _).mp
    rw [show u = v.comp i from Sol.ext fun a => (IsLocalization.Away.lift_eq r hu a).symm,hn]
    exact ((IsLocalization.Away.algebraMap_isUnit r).map (f D v)).ne_zero
  have hxy:Joined x y:= by
    let B:= FinEt.trivial k A
    let u:B.Fiber x:= ⟨x.toRingHom,fun _ => rfl⟩
    exact ⟨((hj B u).somePath.map (B.proj ι).continuous).cast
      (B.proj_point u).symm (B.proj_point _).symm⟩
  obtain ⟨p,hp⟩:= exists_for_rel hxy (fun B u v => f B u = v)
    (by rintro B u _ rfl; exact hj B u)
    (by
      rintro B D u _ v _ rfl rfl
      apply Sol.tensor_ext
      · rw [← hn _ B,Sol.tensorLift_comp_left,Sol.tensorLift_comp_left]
      · rw [← hn _ D,Sol.tensorLift_comp_right,Sol.tensorLift_comp_right])
  exact ⟨p,fun B u => hp B u _ rfl⟩
section
variable {L M D:Type} [Field L] [CommRing M] [Nontrivial M] [CommRing D]
theorem joined_of_specialization [SmoothCurve k A] [IsAlgClosed L]
    (j:k →+* L) (d:L →+* D)
    (l:L →+* ℂ) (ρ:L →+* M) (s t:D →+* M)
    (hs:∀ z,s (d z) = ρ z) (ht:∀ z,t (d z) = ρ z)
    (hι:∀ z,l (j z) = ι z)
    (hid:∀ a,IsIdempotentElem a→ s a = t a)
    (φ:A →+* D) (hφ:∀ z,φ (algebraMap k A z) = d (j z))
    (hx:∀ a,∃ z,x a = l z ∧ s (φ a) = ρ z)
    (hy:∀ a,∃ z,y a = l z ∧ t (φ a) = ρ z) :
    Joined x y:= by
  let:= j.toAlgebra
  obtain rfl:ι = l.comp (algebraMap k L):= RingHom.ext fun z => (hι z).symm
  let ψ:Sol (d.comp (algebraMap k L)) A:= ⟨φ,hφ⟩
  have key (x:Sol (l.comp (algebraMap k L)) A) (s:D →+* M)
      (hs:∀ z,s (d z) = ρ z)
      (hx:∀ a,∃ z,x a = l z ∧ s (ψ a) = ρ z)
      (b:L ⊗[k] A) :
      ∃ z,x.extendTensor b = l z ∧ s (ψ.extendTensor b) = ρ z:= by
    induction b with
    | zero => exact ⟨0,by simp⟩
    | add a b ha hb =>
      obtain ⟨u,hu,hu'⟩:= ha
      obtain ⟨v,hv,hv'⟩:= hb
      exact ⟨u+v,by simp [hu,hv,hu',hv']⟩
    | tmul z a =>
      obtain ⟨u,hu,hu'⟩:= hx a
      exact ⟨z*u,by simp [hu,hu',hs]⟩
  refine (joined_iff_tensor_idempotent l).mpr fun b hb => ?_
  obtain ⟨u,hu,hu'⟩:= key x s hs hx b
  obtain ⟨v,hv,hv'⟩:= key y t ht hy b
  rw [hu,hv,ρ.injective (hu'.symm.trans ((hid _ (hb.map _)).trans hv'))]
omit [CurveComponents] [Nontrivial M] in
private theorem tensor_match {B E:FinEt k A} {φ:A →+* D}
    {l:L →+* ℂ} {ρ:L →+* M} {s:D →+* M}
    (u:B.Fiber x) (v:E.Fiber x) (f:Sol φ B) (g:Sol φ E)
    (hf:∀ b,∃ z,u b = l z ∧ s (f b) = ρ z)
    (hg:∀ b,∃ z,v b = l z ∧ s (g b) = ρ z)
    (a:B ⊗[A] E) :
    ∃ z,u.tensorLift v a = l z ∧ s (f.tensorLift g a) = ρ z:= by
  induction a with
  | zero => exact ⟨0,by simp⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨z,h,h'⟩:= h₁
    obtain ⟨w,e,e'⟩:= h₂
    exact ⟨z+w,by simp [h,e,h',e']⟩
  | tmul b c =>
    obtain ⟨z,h,h'⟩:= hf b
    obtain ⟨w,e,e'⟩:= hg c
    exact ⟨z*w,by simp [h,e,h',e']⟩
theorem ProPath.exists_of_specialization [SmoothCurve k A] [IsAlgClosed L]
    (j:k →+* L) (d:L →+* D)
    (l:L →+* ℂ) (ρ:L →+* M) (s t:D →+* M)
    (hs:∀ z,s (d z) = ρ z) (ht:∀ z,t (d z) = ρ z)
    (hι:∀ z,l (j z) = ι z)
    (hid:∀ a,IsIdempotentElem a→ s a = t a)
    (φ:A →+* D) (hφ:∀ z,φ (algebraMap k A z) = d (j z))
    (hx:∀ a,∃ z,x a = l z ∧ s (φ a) = ρ z)
    (hy:∀ a,∃ z,y a = l z ∧ t (φ a) = ρ z) :
    ∃ p:ProPath x y,∀ (B:FinEt k A) (w:Sol φ B) (u:B.Fiber x) (v:B.Fiber y),
      (∀ b,∃ z,u b = l z ∧ s (w b) = ρ z) →
      (∀ b,∃ z,v b = l z ∧ t (w b) = ρ z) →
      B.tr p u = v:= by
  have hxy:= joined_of_specialization j d l ρ s t hs ht hι hid φ hφ hx hy
  obtain ⟨p,hp⟩:= exists_for_rel hxy
    (fun B u v => ∃ w:Sol φ B,(∀ b,∃ z,u b = l z ∧ s (w b) = ρ z) ∧
      (∀ b,∃ z,v b = l z ∧ t (w b) = ρ z))
    (by
      rintro B u v ⟨w,hu,hv⟩
      exact joined_of_specialization j d l ρ s t hs ht hι hid w.toRingHom
        (fun z => by rw [IsScalarTower.algebraMap_apply k A B]; exact (w.commutes _).trans (hφ _))
        hu hv)
    (by
      rintro B E u v u' v' ⟨f,hu,hv⟩ ⟨g,hu',hv'⟩
      exact ⟨f.tensorLift g,tensor_match u u' f g hu hu',tensor_match v v' f g hv hv'⟩)
  exact ⟨p,fun B w u v hu hv => hp B u v ⟨w,hu,hv⟩⟩
end
end Curves
end OAT
end
end
end

-- Curves.PathTopology
section
section
noncomputable section
open Filter Set Topology
namespace OAT.Curves
open Path.Homotopic.Quotient
section Path
open scoped unitInterval
variable {X Y:Type*} [TopologicalSpace Y]
private theorem small_subpath {x y:Y} (p:Path x y) (t:I) {s:Set Y} (hs:s ∈ 𝓝 (p t)) :
    ∀ᶠ z:I × I in 𝓝 (t,t),range (p.subpath z.1 z.2) ⊆ s:= by
  have hc:Continuous (fun z:(I × I) × I => p.subpath z.1.1 z.1.2 z.2) :=
    p.subpath_continuous_family.comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have h:∀ᶠ z:I × I in 𝓝 (t,t),∀ u ∈ (univ:Set I),p.subpath z.1 z.2 u ∈ s :=
    isCompact_univ.eventually_forall_of_forall_eventually fun u _ =>
      (hc.tendsto ((t,t),u)).eventually (by simpa [Path.subpath_self] using hs)
  simpa only [mem_univ,forall_const,range_subset_iff] using h
theorem path_induction (P:∀ x y:Y,πpath x y→ Prop)
    (trans:∀ x y z γ δ,P x y γ→ P y z δ→ P x z (γ.trans δ))
    (loc:∀ x,∃ s ∈ 𝓝 x,∀ y z (p:Path y z),range p ⊆ s→ P y z (.mk p)) :
    ∀ x y γ,P x y γ:= by
  rintro x y ⟨p⟩
  let R (a b):= P _ _ (.mk (p.subpath a b))
  have tr (a b c):R a b→ R b c→ R a c:= by
    intro h h'
    have:= trans _ _ _ _ _ h h'
    rwa [← mk_trans,eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩] at this
  have near (t):∀ᶠ z in 𝓝 t,R t z ∧ R z t:= by
    obtain ⟨s,hs,h⟩:= loc (p t)
    have h₀:= small_subpath p t hs
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h₀,
      (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h₀] with z h₁ h₂
    exact ⟨h _ _ _ h₁,h _ _ _ h₂⟩
  have lc:IsLocallyConstant (R 0) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun t => (near t).mono fun z hz =>
      propext ⟨fun h => tr _ _ _ h hz.2,fun h => tr _ _ _ h hz.1⟩
  have h:R 0 1:= (lc.apply_eq_of_preconnectedSpace 0 1).mp (near 0).self_of_nhds.1
  simp only [R,Path.subpath_zero_one] at h
  have step:∀ {a b} (hx:a = x) (hy:b = y),
      P a b (.mk (p.cast hx hy))→ P x y (.mk p):= by
    rintro _ _ rfl rfl; exact id
  exact step _ _ h
theorem path_induction_dense [LocallyPathConnectedSpace Y] {f:X→ Y} (hf:DenseRange f)
    (P:∀ x y:X,πpath (f x) (f y)→ Prop)
    (trans:∀ x y z γ δ,P x y γ→ P y z δ→ P x z (γ.trans δ))
    (loc:∀ a,∃ s ∈ 𝓝 a,∀ x y (p:Path (f x) (f y)),range p ⊆ s→ P x y (.mk p)) :
    ∀ x y γ,P x y γ:= by
  let R (a b:Y) (γ:πpath a b) :=
    ∃ s ∈ 𝓝 a,∃ t ∈ 𝓝 b,∀ x y (p:Path (f x) a) (q:Path b (f y)),
      range p ⊆ s→ range q ⊆ t→ P x y ((mk p).trans (γ.trans (mk q)))
  have all:∀ a b γ,R a b γ:= by
    apply path_induction
    · rintro a b c γ δ ⟨s,hs,u,hu,hγ⟩ ⟨v,hv,t,ht,hδ⟩
      refine ⟨s,hs,t,ht,fun x z p q hp hq => ?_⟩
      obtain ⟨w,⟨hw,hwc⟩,hsub⟩ :=
        (LocallyPathConnectedSpace.path_connected_basis b).mem_iff.mp (inter_mem hu hv)
      obtain ⟨y,hy⟩:= hf.mem_nhds hw
      obtain ⟨r,hr⟩:= hwc.joinedIn _ (mem_of_mem_nhds hw) _ hy
      have h:= trans _ y _ _ _
        (hγ _ _ _ r hp (range_subset_iff.mpr fun i => (hsub (hr i)).1))
        (hδ _ _ r.symm _ (range_subset_iff.mpr fun i => (hsub (hr (unitInterval.symm i))).2) hq)
      simp only [mk_symm,trans_assoc] at h
      rw [← trans_assoc (mk r)] at h
      simpa [trans_assoc γ δ] using h
    · intro x
      obtain ⟨s,hs,h⟩:= loc x
      refine ⟨interior s,interior_mem_nhds.mpr hs,fun a b r hr =>
        ⟨s,mem_interior_iff_mem_nhds.mp (hr r.source_mem_range),
          s,mem_interior_iff_mem_nhds.mp (hr r.target_mem_range),
          fun y z p q hp hq => ?_⟩⟩
      rw [← mk_trans,← mk_trans]
      apply h
      rw [Path.trans_range,Path.trans_range]
      exact union_subset hp (union_subset (hr.trans interior_subset) hq)
  intro x y γ
  obtain ⟨s,hs,t,ht,h⟩:= all _ _ γ
  simpa using h x y (.refl _) (.refl _)
    (range_subset_iff.mpr fun _ => mem_of_mem_nhds hs)
    (range_subset_iff.mpr fun _ => mem_of_mem_nhds ht)
theorem path_class_eq {s:Set Y} (hs:IsSimplyConnected s)
    {x y:Y} {p q:Path x y} (hp:range p ⊆ s) (hq:range q ⊆ s) :
    mk p = mk q:= by
  have:= hs.simplyConnectedSpace
  lift x to s using hp p.source_mem_range
  lift y to s using hp p.target_mem_range
  let lift (r:Path (x:Y) (y:Y)) (hr:range r ⊆ s):Path x y :=
    ⟨⟨fun t => ⟨r t,hr (mem_range_self _)⟩,r.continuous.subtype_mk _⟩,
      Subtype.ext r.source,Subtype.ext r.target⟩
  exact eq.mpr ((SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
    ⟨_,continuous_subtype_val⟩)
variable [LocallyPathConnectedSpace Y] [TopologicalSpace X]
theorem paths_surjective_locus (f:C(X,Y)) (hf:DenseRange f)
    (loc:∀ a,∃ s ∈ 𝓝 a,IsSimplyConnected s ∧ IsPathConnected (f ⁻¹' s)) :
    ∀ x y,Function.Surjective (fun γ:πpath x y => γ.map f):= by
  apply path_induction_dense hf (fun x y δ => ∃ γ:πpath x y,γ.map f = δ)
  · rintro x y z _ _ ⟨⟨p⟩,rfl⟩ ⟨⟨q⟩,rfl⟩
    exact ⟨mk (p.trans q),congrArg mk (p.map_trans q f.continuous)⟩
  · intro a
    obtain ⟨s,hs,hY,hX⟩:= loc a
    refine ⟨s,hs,fun x y p hp => ?_⟩
    obtain ⟨q,hq⟩:= hX.joinedIn x (hp p.source_mem_range) y (hp p.target_mem_range)
    refine ⟨mk q,?_⟩
    rw [← mk_map]
    exact path_class_eq hY (range_subset_iff.mpr hq) hp
theorem connected_iff_paths (f:C(X,Y)) (hf:DenseRange f)
    (hp:∀ x y,Function.Surjective (fun γ:πpath x y => γ.map f)) :
    ConnectedSpace X ↔ ConnectedSpace Y:= by
  constructor
  · intro h
    rw [connectedSpace_iff_univ,← hf.closure_range]
    exact (isConnected_range f.continuous).closure
  · intro h
    have:= pathConnectedSpace_iff_connectedSpace.mpr h
    have:PathConnectedSpace X:= by
      refine ⟨hf.nonempty,fun x y => ?_⟩
      obtain ⟨⟨p⟩,-⟩:= hp x y (.mk (PathConnectedSpace.somePath ..))
      exact ⟨p⟩
    infer_instance
end Path
end OAT.Curves
namespace OAT.Analytic
variable {X:Type*} [TopologicalSpace X] [Plots X]
section Disk
variable {k:Reg} {E:Type*} [NormedAddCommGroup E] [Plots E] {x:X}
theorem RegChart.exists_disk (e:RegChart k X E) (hx:x ∈ e.source)
    {s:Set X} (hs:s ∈ 𝓝 x) :
    ∃ d:RegChart k X E,x ∈ d.source ∧ d.source ⊆ e.source ∩ s ∧
      ⇑d = e ∧ ⇑d.symm = e.symm ∧ ∃ r > 0,d.target = Metric.ball (e x) r:= by
  have ht:= e.map_source hx
  obtain ⟨r,hr,h⟩:= Metric.mem_nhds_iff.mp (show e.target ∩ e.symm ⁻¹' s ∈ 𝓝 (e x) from
    inter_mem (e.open_target.mem_nhds ht) ((e.symm.continuousAt ht) (by rwa [e.left_inv hx])))
  refine ⟨(e.symm.restr (Metric.ball (e x) r)).symm,?_,?_,rfl,rfl,r,hr,?_⟩
  · simp [hx,Metric.mem_ball_self hr,Metric.isOpen_ball.interior_eq]
  · simp only [symm_source,restr_target,symm_target,symm_symm,Metric.isOpen_ball.interior_eq]
    rintro y ⟨hy,hy'⟩
    exact ⟨hy,e.left_inv hy ▸ mem_preimage.mp (h hy').2⟩
  · rw [symm_target,restr_source,Metric.isOpen_ball.interior_eq,symm_source]
    exact inter_eq_self_of_subset_right (h.trans inter_subset_left)
variable [NormedSpace ℝ E]
theorem RegChart.disk_homeo (d:RegChart k X E) {c:E} {r:ℝ} (hr:0 < r)
    (h:d.target = Metric.ball c r):Nonempty (d.source ≃ₜ E):= by
  let u:OpenPartialHomeomorph E E:= .univBall c r
  exact ⟨d.toOpenPartialHomeomorph.toHomeomorphSourceTarget.trans <|
    (Homeomorph.setCongr (h.trans (OpenPartialHomeomorph.univBall_target c hr).symm)).trans <|
    u.toHomeomorphSourceTarget.symm.trans <|
    (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source c r)).trans <|
    Homeomorph.Set.univ _⟩
end Disk
variable {x:X} {n:ℕ}
theorem HasDim.disk (hx:HasDim x n) {s:Set X} (hs:s ∈ 𝓝 x) :
    ∃ u:Set X,x ∈ u ∧ IsOpen u ∧ u ⊆ s ∧ Nonempty (u ≃ₜ Cn n):= by
  obtain ⟨e,hx⟩:= hx
  obtain ⟨d,hx,hsub,-,-,r,hr,h⟩:= e.exists_disk hx hs
  exact ⟨_,hx,d.open_source,hsub.trans inter_subset_right,d.disk_homeo hr h⟩
variable [CManifold X]
theorem basis_contractible (x:X) :
    (𝓝 x).HasBasis
      (fun u:Set X => x ∈ u ∧ IsOpen u ∧ ContractibleSpace u) id:= by
  constructor
  intro s
  constructor
  · intro hs
    obtain ⟨u,xu,ho,hsub,⟨e⟩⟩:= (hasDim_cdim x).disk hs
    exact ⟨u,⟨xu,ho,e.contractibleSpace⟩,hsub⟩
  · rintro ⟨u,⟨xu,ho,-⟩,hsub⟩
    exact mem_of_superset (ho.mem_nhds xu) hsub
variable (X) in
theorem CManifold.lpc:LocallyPathConnectedSpace X:= by
  apply LocallyPathConnectedSpace.of_bases basis_contractible
  rintro x s ⟨-,-,hs⟩
  change IsPathConnected s
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
theorem exists_good_disk (hx:0 < cdim x) {s t:Set X}
    (hs:s ∈ 𝓝 x) (ht:tᶜ.Countable) :
    ∃ u:Set X,u ∈ 𝓝 x ∧ u ⊆ s ∧ IsSimplyConnected u ∧ IsPathConnected (u ∩ t):= by
  obtain ⟨u,xu,ho,hsub,⟨e⟩⟩:= (hasDim_cdim x).disk hs
  have:= e.contractibleSpace
  refine ⟨u,ho.mem_nhds xu,hsub,inferInstanceAs (SimplyConnectedSpace u),?_⟩
  rw [← Subtype.image_preimage_val]
  apply IsPathConnected.image _ continuous_subtype_val
  rw [← e.symm.isPathConnected_preimage,← compl_compl t,preimage_compl,preimage_compl]
  refine Set.Countable.isPathConnected_compl_of_one_lt_rank ?_
    ((ht.preimage Subtype.val_injective).preimage e.symm.injective)
  apply Module.one_lt_rank_of_one_lt_finrank
  rw [← Module.finrank_mul_finrank ℝ ℂ]
  simp [Cn]
  omega
open Curves
variable {Y:Type*} [TopologicalSpace Y]
theorem paths_removal (hdim:∀ x:X,0 < cdim x)
    (f:C(Y,X)) (hf:IsInducing f) (h:(range f)ᶜ.Countable) :
    DenseRange f ∧ (ConnectedSpace Y ↔ ConnectedSpace X) ∧
    ∀ x y,Function.Surjective (fun p:πpath x y => p.map f):= by
  have:= CManifold.lpc X
  have hd:DenseRange f:= by
    intro x
    refine mem_closure_iff_nhds.mpr fun s hs => ?_
    obtain ⟨u,-,hsub,-,hu⟩:= exists_good_disk (hdim x) hs h
    exact hu.nonempty.mono (inter_subset_inter_left _ hsub)
  have hp:= paths_surjective_locus f hd (by
    intro x
    obtain ⟨u,hn,-,hs,hu⟩:= exists_good_disk (hdim x) univ_mem h
    refine ⟨u,hn,hs,?_⟩
    rwa [hf.isPathConnected_iff,image_preimage_eq_inter_range])
  exact ⟨hd,connected_iff_paths f hd hp,hp⟩
end OAT.Analytic
end
end
end

-- Curves.Shrink
section
open KaehlerDifferential TensorProduct Polynomial
namespace OAT.Curves
namespace ProjectionProof
variable {k A:Type} [Field k] [CommRing A] [Algebra k A]
section
variable {R:Type} [CommRing R]
lemma exists_residue_injective [IsDomain R] [Algebra k R] (f:R →ₐ[k] A)
    (hf:Function.Injective f) :
    ∃ (p:Ideal A) (_:p.IsPrime),
      Function.Injective ((IsScalarTower.toAlgHom k A p.ResidueField).comp f):= by
  obtain ⟨p,-,hp,h⟩:= Ideal.exists_ideal_comap_le_prime (f:= f) ⊥ ⊥
    ((RingHom.injective_iff_ker_eq_bot f).mp hf).le
  refine ⟨p,hp,(RingHom.injective_iff_ker_eq_bot _).mpr
    (le_bot_iff.mp fun x hx => h (show f x ∈ p from Ideal.algebraMap_residueField_eq_zero.mp hx))⟩
lemma algebraic_of_D_zero [CharZero k] {x:A} (h:D k A x = 0) :
    IsAlgebraic k x:= by
  by_contra hx
  obtain ⟨p,hp,hi⟩:= exists_residue_injective (aeval (R:= k) x)
    (transcendental_iff_injective.mp hx)
  let K:= p.ResidueField
  have:CharZero K:= charZero_of_injective_algebraMap (algebraMap k K).injective
  let y:= (IsScalarTower.toAlgHom k A K) x
  have hd:D k K y = 0:= by
    rw [show y = algebraMap A K x from rfl,← map_D k k,h,map_zero]
  have ht:Transcendental k y:= by
    rwa [transcendental_iff_injective,aeval_algHom]
  refine ht (FieldDerivation.isAlgebraic_iff_deriv_zero.mpr fun d => ?_)
  simpa using congrArg d.liftKaehlerDifferential hd
end
variable (k A) in
lemma rank_one [SmoothCurve k A] (R:Type) [CommRing R] [Nontrivial R]
    [Algebra A R] [Module.Free R (R ⊗[A] Ω[A⁄k])] :
    Module.finrank R (R ⊗[A] Ω[A⁄k]) = 1:= by
  obtain ⟨p⟩:= (inferInstance:Nonempty (PrimeSpectrum R))
  simpa [Module.rankAtStalk_eq_finrank_of_free,SmoothCurve.rankAtStalk]
    using Module.rankAtStalk_baseChange (R:= A) (M:= Ω[A⁄k]) p
section
variable [SmoothCurve k A] [CharZero k]
lemma dim_bound {n:ℕ} (f:MvPolynomial (Fin n) k →ₐ[k] A)
    (hf:Function.Injective f):n ≤ 1:= by
  obtain ⟨p,hp,h⟩:= exists_residue_injective f hf
  let K:= p.ResidueField
  have:CharZero K:= charZero_of_injective_algebraMap (algebraMap k K).injective
  let x i:= f (MvPolynomial.X i)
  have hi:AlgebraicIndependent k (fun i => algebraMap A K (x i)):= by
    have e:MvPolynomial.aeval (fun i => algebraMap A K (x i)) =
        (IsScalarTower.toAlgHom k A K).comp f:= by ext i; rw [MvPolynomial.aeval_X]; rfl
    rwa [AlgebraicIndependent,e]
  have hi':LinearIndependent K (fun i => (1:K) ⊗ₜ[A] D k A (x i)):= by
    apply LinearIndependent.of_comp (mapBaseChange k A K)
    refine linearIndependent_iff'.mpr fun s g eq i his => ?_
    obtain ⟨d,hd⟩:= FieldDerivation.derivation_of_independent hi
      (fun j => if j = i then 1 else 0)
    simpa [hd,mapBaseChange_tmul,his] using congrArg d.liftKaehlerDifferential eq
  simpa [rank_one k A K] using hi'.fintype_card_le_finrank
variable (k A) in
lemma normalization:∃ t:A,(aeval (R:= k) t).Finite:= by
  cases subsingleton_or_nontrivial A
  · exact ⟨0,.of_surjective _ fun _ => ⟨0,Subsingleton.elim ..⟩⟩
  obtain ⟨n,f,hf,h⟩:= exists_finite_inj_algHom_of_fg k A
  have hn:= dim_bound f hf
  obtain ⟨g,hg⟩:∃ g:k[X] →ₐ[k] MvPolynomial (Fin n) k,Function.Surjective g:= by
    clear f hf h
    rcases show n = 0 ∨ n = 1 by omega with rfl|rfl
    · refine ⟨aeval 0,fun p => ⟨C (p.coeff 0),?_⟩⟩
      rw [aeval_C]
      exact (MvPolynomial.eq_C_of_isEmpty p).symm
    · exact ⟨(MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.toAlgHom,
        (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.surjective⟩
  refine ⟨f.comp g X,?_⟩
  rw [aeval_algHom,aeval_X_left,AlgHom.comp_id]
  exact h.comp (.of_surjective _ hg)
end
section
open Submodule Set
lemma generators {t:A} (ht:(aeval (R:= k) t).Finite) :
    ∃ B:Finset A,∀ M:Submodule k A,(B:Set A) ⊆ M →
      (∀ x ∈ M,t * x ∈ M)→ M = ⊤:= by
  let:= (aeval (R:= k) t).toRingHom.toAlgebra
  have:Module.Finite k[X] A:= ht
  obtain ⟨B,hB⟩:= (Module.Finite.fg_top (R:= k[X]) (M:= A))
  refine ⟨B,fun M h hm => eq_top_iff.mpr fun x h0 => ?_⟩
  clear h0
  have hx:x ∈ span k[X] (B:Set A):= hB.symm ▸ mem_top
  induction hx using span_induction with
  | mem x hx => exact h hx
  | zero => exact zero_mem M
  | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
  | smul p x _ hx =>
    rw [Algebra.smul_def]
    change aeval t p * x ∈ M
    induction p using Polynomial.induction_on' with
    | add _ _ h₁ h₂ => rw [map_add,add_mul]; exact add_mem h₁ h₂
    | monomial n a =>
      rw [aeval_monomial,mul_assoc,← Algebra.smul_def]
      apply M.smul_mem
      induction n with
      | zero => simpa
      | succ n ih => rw [pow_succ',mul_assoc]; exact hm _ ih
lemma power_finite {t:A} (ht:(aeval (R:= k) t).Finite)
    {W:Submodule k A} (hW:W.FG) :
    ∃ N > 1,∀ a ∈ W,(aeval (R:= k) (t ^ N + a)).Finite:= by
  obtain ⟨B,hB⟩:= generators ht
  let r (n:ℕ):= (fun p:ℕ × A => t ^ p.1 * p.2) '' (Iio n ×ˢ (B:Set A))
  let F n:= span k (r n)
  have mem {i n:ℕ} {b} (hi:i < n) (hb:b ∈ B):t ^ i * b ∈ r n :=
    ⟨(i,b),⟨hi,hb⟩,rfl⟩
  have sub {n} (hn:0 < n):(B:Set A) ⊆ r n :=
    fun _ hb => by simpa using mem hn hb
  have mo:Monotone F:= fun _ _ h => span_mono (image_mono
    (prod_mono (Iio_subset_Iio h) Subset.rfl))
  have top:⨆ n,F n = ⊤:= by
    apply hB
    · exact fun _ hb => (le_iSup F 1) (subset_span (sub zero_lt_one hb))
    · change (⨆ n,F n) ≤ comap (LinearMap.mul k A t) (⨆ n,F n)
      refine iSup_le fun n => span_le.mpr ?_
      rintro _ ⟨⟨i,b⟩,⟨-,hb⟩,rfl⟩
      change t * (t ^ i * b) ∈ (⨆ n,F n)
      rw [← mul_assoc,← pow_succ']
      exact (le_iSup F _) (subset_span (mem (lt_add_one _) hb))
  have compact:= hW.mul (fg_span B.finite_toSet)
  rw [fg_iff_compact,CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le] at compact
  obtain ⟨_,⟨n,rfl⟩,hn⟩:= compact (range F) (range_nonempty _)
    mo.directed_le.directedOn_range (show _ ≤ ⨆ n,F n by rw [top]; exact le_top)
  let N:= n+2
  have hN:1 < N:= by omega
  refine ⟨N,hN,fun a ha => ?_⟩
  let z:= t ^ N + a
  let:= (aeval (R:= k) z).toRingHom.toAlgebra
  have:IsScalarTower k k[X] A:= .of_algebraMap_eq fun x => ((aeval z).commutes x).symm
  let M:= span k[X] (r N)
  have Bsub:(B:Set A) ⊆ M:= (sub (by omega)).trans subset_span
  have Fsub:F n ≤ M.restrictScalars k :=
    (mo (show n ≤ N by omega)).trans (span_le.mpr subset_span)
  have stable:M ≤ comap (LinearMap.mul k[X] A t) M:= by
    apply span_le.mpr
    rintro _ ⟨⟨i,b⟩,⟨(hi:i < N),hb⟩,rfl⟩
    change t * (t ^ i * b) ∈ M
    rw [← mul_assoc,← pow_succ']
    rcases lt_or_eq_of_le (show i+1 ≤ N by omega) with h|h
    · exact subset_span (mem h hb)
    rw [h,show t ^ N = z - a from (add_sub_cancel_right _ _).symm,sub_mul]
    refine sub_mem ?_ (Fsub (hn (mul_mem_mul ha (subset_span hb))))
    rw [← aeval_X (R:= k) z]
    change algebraMap k[X] A X * b ∈ M
    rw [← Algebra.smul_def]
    exact M.smul_mem X (Bsub hb)
  have hm:M = ⊤:= by
    apply restrictScalars_injective k
    exact hB (M.restrictScalars k) Bsub fun _ hx => stable hx
  change Module.Finite k[X] A
  constructor
  rw [← hm]
  exact fg_span (((finite_Iio N).prod B.finite_toSet).image _)
variable (k) [SmoothCurve k A]
noncomputable local instance _linst_f8fd_field_1.{_su0}:{R:Type _su0}→ [inst:CommRing.{_su0} R]→ (I:Ideal.{_su0} R)→ [Ideal.IsMaximal.{_su0} I]→ Field.{_su0} (HasQuotient.Quotient.{_su0,_su0} R I):= @_root_.Ideal.Quotient.field.{_su0}
lemma finite_quotient (m:Ideal A) [m.IsMaximal]:Module.Finite k (A ⧸ m) :=
  finite_of_finite_type_of_isJacobsonRing k _
lemma normalization_zero [CharZero k] (S:Finset (MaximalSpectrum A)) :
    ∃ t:A,(aeval (R:= k) t).Finite ∧ ∀ m ∈ S,t ∈ m.asIdeal:= by
  let f:A →ₗ[k] ((m:S)→ A ⧸ m.val.asIdeal) :=
    .pi fun _ => (Ideal.Quotient.mkₐ k _).toLinearMap
  have (m:S):Module.Finite k (A ⧸ m.val.asIdeal):= finite_quotient ..
  obtain ⟨g,hg⟩:= f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨t,ht⟩:= normalization k A
  obtain ⟨N,-,h⟩:= power_finite ht (Module.Finite.fg_top.map g)
  let y:= f.rangeRestrict (t^N)
  refine ⟨_,h (-g y) (neg_mem (mem_map_of_mem mem_top)),?_⟩
  have hz:f (t^N + -g y) = 0:= by
    rw [map_add,map_neg,← sub_eq_add_neg,sub_eq_zero]
    exact congrArg Subtype.val (DFunLike.congr_fun hg y).symm
  exact fun m hm => Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hz ⟨m,hm⟩)
end
variable (k) in
public def Good (x:A) (m:Ideal A):Prop :=
  ∃ d:Derivation k A A,d x ∉ m
noncomputable local instance _linst_f8fd_field_2.{_su0}:{R:Type _su0}→ [inst:CommRing.{_su0} R]→ (I:Ideal.{_su0} R)→ [Ideal.IsMaximal.{_su0} I]→ Field.{_su0} (HasQuotient.Quotient.{_su0,_su0} R I):= @_root_.Ideal.Quotient.field.{_su0}
section
variable (k) [SmoothCurve k A]
variable (A) in
lemma dual_family :
    ∃ (n:ℕ) (w:Fin n→ Ω[A⁄k]) (d:Fin n→ Derivation k A A),
      ∀ x,D k A x = ∑ i,d i x • w i:= by
  obtain ⟨n,f,hf⟩:= Module.Finite.exists_fin' A Ω[A⁄k]
  obtain ⟨g,hg⟩:= Module.projective_lifting_property f LinearMap.id hf
  refine ⟨n,fun i => f (Pi.single i 1),
    fun i => ((LinearMap.proj i).comp g).compDer (D k A),fun x => ?_⟩
  change _ = ∑ i,g (D k A x) i • f (Pi.single i 1)
  conv => lhs; rw [← LinearMap.id_apply (R:= A) (D k A x),← hg]
  simp_rw [← map_smul,← map_sum,LinearMap.comp_apply]
  congr 1
  ext j
  simp [Pi.single_apply]
lemma exists_good (m:Ideal A) [m.IsMaximal]:∃ x,Good k x m:= by
  obtain ⟨n,w,d,h⟩:= dual_family k A
  by_contra! hh
  let K:= A ⧸ m
  have:= Module.nontrivial_of_finrank_pos
    (show 0 < Module.finrank K (K ⊗[A] Ω[A⁄k]) by rw [rank_one k A]; exact Nat.zero_lt_one)
  obtain ⟨y,hy⟩:= exists_ne (0:K ⊗[A] Ω[A⁄k])
  apply hy
  clear hy
  induction y with
  | zero => simp
  | add y z hy hz => rw [hy,hz,add_zero]
  | tmul a v =>
    induction v using omega_induction with
    | add v v' hv hv' => rw [tmul_add,hv,hv',add_zero]
    | term b x =>
      rw [← smul_tmul,h x,tmul_sum]
      apply Finset.sum_eq_zero
      intro i _
      have hz:algebraMap A K (d i x) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (not_not.mp fun hn => hh x ⟨d i,hn⟩)
      rw [← smul_tmul,Algebra.smul_def (d i x),hz,zero_mul,zero_tmul]
variable [CharZero k]
lemma exists_good_zero (m:Ideal A) [m.IsMaximal] :
    ∃ x ∈ m,Good k x m:= by
  obtain ⟨x,d,hd⟩:= exists_good k m
  let q:= Ideal.Quotient.mkₐ k m
  let p:= minpoly k (q x)
  have:= finite_quotient k m
  have h:aeval (q x) p = 0:= minpoly.aeval ..
  refine ⟨aeval x p,Ideal.Quotient.eq_zero_iff_mem.mp
    (show q _ = 0 by rw [← aeval_algHom_apply]; exact h),d,?_⟩
  suffices q (d (aeval x p)) ≠ 0 from fun h => this (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  rw [d.map_aeval,smul_eq_mul,map_mul,← aeval_algHom_apply]
  exact mul_ne_zero ((minpoly.irreducible (Algebra.IsIntegral.isIntegral (R:= k) (q x))).separable
    |>.aeval_derivative_ne_zero h)
    (fun h => hd (Ideal.Quotient.eq_zero_iff_mem.mp h))
lemma simultaneous (S:Set (Ideal A)) [Finite S]
    (hm:∀ m ∈ S,m.IsMaximal) :
    ∃ x:A,∀ m ∈ S,x ∈ m ∧ Good k x m:= by
  have (m:S):m.val.IsMaximal:= hm _ m.property
  have pair:Pairwise (Function.onFun IsCoprime fun m:S => m.val ^ 2) :=
    fun _ _ h => (Ideal.isCoprime_of_isMaximal (Subtype.val_injective.ne h)).pow
  choose y hy using fun m:S => exists_good_zero k m.val
  obtain ⟨x,hx⟩:= (Ideal.quotientInfRingEquivPiQuotient _ pair).surjective
    (fun m => Ideal.Quotient.mk _ (y m))
  obtain ⟨x,rfl⟩:= Ideal.Quotient.mk_surjective x
  refine ⟨x,fun m hm => ?_⟩
  let i:S:= ⟨m,hm⟩
  have eq:x - y i ∈ m ^ 2:= Ideal.Quotient.eq.mp (congrFun hx i)
  obtain ⟨h,d,hd⟩:= hy i
  refine ⟨?_,d,fun hx => hd ?_⟩
  · exact sub_add_cancel x (y i) ▸ m.add_mem (Ideal.pow_le_self (by decide) eq) h
  suffices d (x - y i) ∈ m by
    simpa only [map_sub,sub_sub_cancel] using m.sub_mem hx this
  rw [pow_two] at eq
  exact Submodule.mul_induction_on (C:= fun z => d z ∈ m) eq
    (fun a ha b hb => d.leibniz a b ▸ m.add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ hb))
    (fun a b ha hb => map_add d a b ▸ m.add_mem ha hb)
end
lemma fiber_zero {t:A} (ht:(aeval (R:= k) t).Finite) :
    {m:Ideal A | m.IsPrime ∧ t ∈ m}.Finite ∧
    ∀ m:Ideal A,m.IsPrime→ t ∈ m→ m.IsMaximal:= by
  let:= (aeval (R:= k) t).toRingHom.toAlgebra
  have:Module.Finite k[X] A:= ht
  let I:= RingHom.ker (evalRingHom (0:k))
  have hI:I.IsMaximal:= RingHom.ker_isMaximal_of_surjective _ fun x => ⟨C x,eval_C⟩
  have eq (m:Ideal A) (hm:m.IsPrime) (h:t ∈ m) :
      I = m.comap (algebraMap k[X] A):= by
    apply hI.eq_of_le (Ideal.IsPrime.ne_top inferInstance)
    unfold I
    rw [ker_evalRingHom,map_zero,sub_zero,Ideal.span_singleton_le_iff_mem]
    show aeval t (X:k[X]) ∈ m
    rwa [aeval_X]
  refine ⟨(Algebra.QuasiFinite.finite_primesOver (S:= A) I).subset ?_,fun m hm h =>
    Ideal.isMaximal_of_isIntegral_of_isMaximal_comap m (eq m hm h ▸ hI)⟩
  exact fun m h => ⟨h.1,⟨eq m h.1 h.2⟩⟩
section
variable (k) [SmoothCurve k A] [CharZero k]
lemma pencil (r g:A) :
    ∃ c:k,c ≠ 0 ∧ ∀ m:Ideal A,m.IsMaximal→ r + c • g ∈ m →
      g ∉ m→ Good k (r + c • g) m:= by
  by_contra! H
  let S:= ({0}ᶜ:Set k)
  choose m hm hr hg bad using fun c:S => H c.val c.property
  let R:= (c:S)→ A ⧸ m c
  let f:A →ₐ[k] R:= AlgHom.pi (fun c => Ideal.Quotient.mkₐ k _)
  let z:R:= fun c => algebraMap _ _ c.val
  have rel (a b:A) (h:∀ c:S,a + c.val • b ∈ m c):f a + z * f b = 0:= by
    funext c
    have:= Ideal.Quotient.eq_zero_iff_mem.mpr (h c)
    change Ideal.Quotient.mkₐ k _ (_ + _ • _) = 0 at this
    rw [map_add,map_smul,Algebra.smul_def] at this
    exact this
  obtain ⟨n,w,d,hd⟩:= dual_family k A
  have lin:D k R (f r) + z • D k R (f g) = 0:= by
    rw [← omegaMap_D,← omegaMap_D,hd r,hd g,map_sum,map_sum,
      Finset.smul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [omegaMap_smul,omegaMap_smul,← mul_smul,← add_smul,rel,zero_smul]
    intro c
    rw [← Derivation.map_smul,← map_add]
    exact not_not.mp fun hn => bad c ⟨d i,hn⟩
  have add:= congrArg (D k R) (rel _ _ hr)
  rw [map_add,Derivation.leibniz,← add_assoc,lin,zero_add,map_zero] at add
  let inv:R:= fun c => (f g c)⁻¹
  have inv_mul:inv * f g = 1 :=
    funext fun c => inv_mul_cancel₀ (show f g c ≠ 0 from
      fun h => hg c (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have dz:D k R z = 0:= by rw [← one_smul R (D k R z),← inv_mul,mul_smul,add,smul_zero]
  obtain ⟨p,hp,hp'⟩:= algebraic_of_D_zero dz
  have:Infinite k:= Infinite.of_injective _ (Nat.cast_injective (R:= k))
  refine hp (p.eq_zero_of_infinite_isRoot ((show S.Infinite from
    (Set.finite_singleton _).infinite_compl).mono ?_))
  intro x hx
  let c:S:= ⟨x,hx⟩
  have hz:= congrArg (Pi.evalAlgHom k _ c) hp'
  rw [map_zero,← aeval_algHom_apply,show Pi.evalAlgHom k _ c z = algebraMap _ _ x from rfl,
    aeval_algebraMap_apply] at hz
  exact (map_eq_zero _).mp hz
lemma finite_simple (S:Finset (MaximalSpectrum A)) :
    ∃ z:A,(aeval (R:= k) z).Finite ∧ (∀ m ∈ S,z ∈ m.asIdeal) ∧
      ∀ m:Ideal A,m.IsPrime→ z ∈ m→ Good k z m:= by
  obtain ⟨t,ht,hS⟩:= normalization_zero k S
  obtain ⟨hf,hm⟩:= fiber_zero ht
  have:= hf.to_subtype
  obtain ⟨g,hg⟩:= simultaneous k {m:Ideal A | m.IsPrime ∧ t ∈ m}
    (fun m h => hm m h.1 h.2)
  obtain ⟨N,hN,h⟩:= power_finite ht (Submodule.fg_span_singleton g)
  obtain ⟨c,hc,hgen⟩:= pencil k (t^N) g
  have fin:= h (c • g) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  refine ⟨_,fin,fun m hM => ?_,fun m hp hz => ?_⟩
  · have ht:= hS m hM
    exact add_mem (Ideal.pow_mem_of_mem _ ht _ (by omega))
      (Submodule.smul_of_tower_mem _ _ (hg _ ⟨inferInstance,ht⟩).1)
  · by_cases hmg:g ∈ m
    · have hmt:t ∈ m:= hp.mem_of_pow_mem N (by
        simpa using m.sub_mem hz (m.smul_of_tower_mem c hmg))
      obtain ⟨d,hd⟩:= (hg m ⟨hp,hmt⟩).2
      refine ⟨d,fun hz' => hd ?_⟩
      have hdt:d (t^N) ∈ m:= by
        rw [d.leibniz_pow,smul_eq_mul]
        exact nsmul_mem (m.mul_mem_right _ (m.pow_mem_of_mem hmt _ (by omega))) N
      rw [map_add,d.map_smul] at hz'
      simpa only [add_sub_cancel_left,inv_smul_smul₀ hc] using
        m.smul_of_tower_mem (c⁻¹) (m.sub_mem hz' hdt)
    · exact hgen m ((fiber_zero fin).2 m hp hz) hz hmg
end
lemma etale_of_mapBaseChange (R S T:Type*) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Algebra.FormallySmooth R T] (h:Function.Bijective (mapBaseChange R S T)) :
    Algebra.FormallyEtale S T:= by
  constructor
  · suffices h0:∀ x:Ω[T⁄S],x = 0 from ⟨fun x y => (h0 x).trans (h0 y).symm⟩
    intro x
    obtain ⟨y,rfl⟩:= map_surjective R S T x
    exact (exact_mapBaseChange_map R S T y).mpr (h.2 y)
  · suffices h0:∀ x:Algebra.H1Cotangent S T,x = 0 from ⟨fun x y => (h0 x).trans (h0 y).symm⟩
    intro x
    have hz:Algebra.H1Cotangent.δ R S T x = 0:= h.1 (by
      rw [map_zero]
      exact (Algebra.H1Cotangent.exact_δ_mapBaseChange ..).mpr ⟨x,rfl⟩)
    obtain ⟨y,rfl⟩:= (Algebra.H1Cotangent.exact_map_δ ..).mp hz
    rw [Subsingleton.elim y 0,map_zero]
lemma unit_bijective {R M:Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e:M ≃ₗ[R] R) (f:M →ₗ[R] R) (x:M) (h:IsUnit (f x)):Function.Bijective f:= by
  refine ⟨(injective_iff_map_eq_zero f).mpr fun y hy => ?_,fun r => ?_⟩
  · have eq:= congrArg f (show e y • x = e x • y by
      apply e.injective; rw [map_smul,map_smul]; exact mul_comm ..)
    rw [map_smul,map_smul,hy,smul_zero,smul_eq_mul] at eq
    apply e.injective
    rw [map_zero]
    exact h.mul_left_eq_zero.mp eq
  · obtain ⟨c,rfl⟩:= h.dvd (a:= r)
    exact ⟨c • x,by rw [map_smul]; exact mul_comm ..⟩
section
variable [SmoothCurve k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
lemma mem_etale (p:PrimeSpectrum A) (h:Good k (algebraMap k[X] A X) p.asIdeal) :
    p ∈ Algebra.etaleLocus k[X] A:= by
  obtain ⟨d,hd⟩:= h
  let R:= Localization.AtPrime p.asIdeal
  have:Algebra.FormallyEtale A R:= .of_isLocalization p.asIdeal.primeCompl
  have:Algebra.FormallySmooth k R:= .comp k A R
  change Algebra.FormallyEtale k[X] R
  apply etale_of_mapBaseChange k k[X] R
  let e:= tensorKaehlerEquivOfFormallyEtale k A R
  let φ₀:= ((Algebra.linearMap A R).comp d.liftKaehlerDifferential).liftBaseChange R
  let φ:= φ₀.comp e.symm.toLinearMap
  let f:= mapBaseChange k k[X] R
  let x:= (1:R) ⊗ₜ[k[X]] D k k[X] X
  have hu:IsUnit (φ (f x)):= by
    unfold φ φ₀ e f x
    rw [mapBaseChange_tmul,map_D,one_smul,IsScalarTower.algebraMap_apply k[X] A R,
      LinearMap.comp_apply,LinearEquiv.coe_coe,
      tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
      LinearMap.liftBaseChange_tmul,one_smul,LinearMap.comp_apply,
      Derivation.liftKaehlerDifferential_comp_D]
    exact IsLocalization.map_units R (⟨_,hd⟩:p.asIdeal.primeCompl)
  have hφ:Function.Bijective φ:= by
    have:Module.Free R (R ⊗[A] Ω[A⁄k]):= Module.free_of_flat_of_isLocalRing
    refine unit_bijective (e.symm.trans (LinearEquiv.ofFinrankEq _ _ ?_)) φ (f x) hu
    rw [rank_one k A R,Module.finrank_self]
  have hf:= unit_bijective ((LinearEquiv.baseChange _ R _ _ (polynomialEquiv k)).trans
    (AlgebraTensorModule.rid _ _ _)) (φ.comp f) x hu
  exact ⟨fun _ _ h => hf.1 (congrArg φ h),fun y =>
    (hf.2 (φ y)).imp fun _ h => hφ.1 h⟩
end
section
variable [SmoothCurve k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
  [Module.Finite k[X] A]
lemma open_etale (h:∀ m:Ideal A,m.IsPrime→ algebraMap k[X] A X ∈ m →
    Good k (algebraMap k[X] A X) m) :
    ∃ L:Line k,L.d.eval 0 ≠ 0 ∧ L.d.eval 1 = 0 ∧ L.d.eval (-1) = 0 ∧
      Algebra.Etale k[X] (Localization.Away (algebraMap k[X] A L.d)):= by
  have:Algebra.FinitePresentation k[X] A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let bad:= PrimeSpectrum.comap (algebraMap k[X] A) '' (Algebra.etaleLocus k[X] A)ᶜ
  have hb:IsClosed bad:= PrimeSpectrum.isClosedMap_comap_of_isIntegral _
    (Algebra.isIntegral_def.mp inferInstance) _ Algebra.isOpen_etaleLocus.isClosed_compl
  let zero:PrimeSpectrum k[X]:= ⟨RingHom.ker (evalRingHom 0),RingHom.ker_isPrime _⟩
  have hz:zero ∈ badᶜ:= by
    rintro ⟨p,hp,e⟩
    refine hp (mem_etale p (h p.asIdeal p.isPrime ?_))
    change X ∈ (PrimeSpectrum.comap (algebraMap k[X] A) p).asIdeal
    rw [e]
    exact eval_X
  obtain ⟨_,⟨p,rfl⟩,hp,hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hz hb.isOpen_compl
  let d:= p * (X ^ 2 - 1)
  have hd:d.eval 0 ≠ 0:= by simpa [d] using (show p.eval 0 ≠ 0 from hp)
  suffices he:Algebra.Etale k[X] (Localization.Away (algebraMap k[X] A d)) from
    ⟨⟨d,fun e => hd (by rw [e,eval_zero])⟩,hd,by show d.eval _ = _; simp [d],
      by show d.eval _ = _; simp [d],he⟩
  refine Algebra.basicOpen_subset_etaleLocus_iff_etale.mp fun q hq => ?_
  by_contra hn
  have hd':d ∉ (PrimeSpectrum.comap (algebraMap k[X] A) q).asIdeal:= hq
  have hp':p ∉ (PrimeSpectrum.comap (algebraMap k[X] A) q).asIdeal :=
    fun hm => hd' (Ideal.mul_mem_right _ _ hm)
  exact hsub hp' ⟨q,hn,rfl⟩
end
noncomputable local instance _linst_f8fd_rightAlgebra_3.{_su0,_su1,_su2}:{R:Type _su0}→ {A:Type _su1}→ {B:Type _su2}→ [inst:CommSemiring.{_su0} R]→ [inst_1:Semiring.{_su1} A]→ [inst_2:Algebra.{_su0,_su1} R A]→ [inst_3:CommSemiring.{_su2} B]→ [inst_4:Algebra.{_su0,_su2} R B]→ Algebra.{_su2,max _su2 _su1} B (TensorProduct.{_su0,_su1,_su2} R A B):= @_root_.Algebra.TensorProduct.rightAlgebra.{_su0,_su1,_su2}
lemma projection [SmoothCurve k A] [CharZero k] (S:Finset (MaximalSpectrum A)) :
    ∃ P:Projection k A,∀ m ∈ S,P.t ∈ m.asIdeal:= by
  obtain ⟨z,hfin,hS,h⟩:= finite_simple k S
  let:= (aeval (R:= k) z).toRingHom.toAlgebra
  have:IsScalarTower k k[X] A:= .of_algebraMap_eq fun r => ((aeval z).commutes r).symm
  have:Module.Finite k[X] A:= hfin
  have hz:algebraMap k[X] A X = z:= aeval_X ..
  obtain ⟨L,h0,h1,h2,het⟩:= open_etale (by simpa only [hz] using h)
    (k:= k) (A:= A)
  let B:= L.R ⊗[k[X]] A
  let s:= algebraMap k[X] A L.d
  have:IsLocalization.Away s B:= by
    simpa only [Algebra.algebraMapSubmonoid_powers] using
      IsLocalization.tensorRight (S:= A) L.R (Submonoid.powers L.d)
  have:Algebra.Etale k[X] B:= .of_equiv
    ((IsLocalization.algEquiv (Submonoid.powers s) (Localization.Away s) B).restrictScalars k[X])
  have:Algebra.Etale k[X] L.R:= .of_isLocalizationAway L.d
  have:Algebra.Etale L.R B:= .of_restrictScalars k[X] _ _
  have:IsScalarTower k A B:= IsScalarTower.to₁₃₄ k k[X] A B
  let C:Cover L:= { carrier:= B }
  refine ⟨{ t:= z
            finite:= hfin
            L:= L
            B:= C
            alg:= inferInstanceAs (Algebra A B)
            tower:= inferInstanceAs (IsScalarTower k A B)
            t_map:= ?_
            away:= inferInstanceAs (IsLocalization.Away s B)
            good:= h0
            one:= h1
            neg_one:= h2 },hS⟩
  rw [C.t_eq]
  change algebraMap A B z = algebraMap k[X] B X
  exact (congrArg _ hz.symm).trans (IsScalarTower.algebraMap_apply k[X] A B X).symm
end ProjectionProof
variable {k A:Type} [Field k] [CommRing A] [Algebra k A]
lemma Projection.notMem (P:Projection k A) {m:Ideal A} [m.IsPrime]
    (h:P.t ∈ m):P.s ∉ m:= by
  let K:= m.ResidueField
  let x:Sol (algebraMap k K) A :=
    ⟨algebraMap A K,fun a => (IsScalarTower.algebraMap_apply k A K a).symm⟩
  have hz:P.z x = 0:= Ideal.algebraMap_residueField_eq_zero.mpr h
  exact fun hs => P.ne_zero_of_z hz (Ideal.algebraMap_residueField_eq_zero.mpr hs)
variable (k) [CharZero k] [SmoothCurve k A]
theorem projection_at (S:Finset (PrimeSpectrum A)) :
    ∃ P:Projection k A,∀ p ∈ S,P.s ∉ p.asIdeal:= by
  classical
  have h (p:PrimeSpectrum A):∃ m:MaximalSpectrum A,p.asIdeal ≤ m.asIdeal:= by
    obtain ⟨m,hm,h⟩:= p.asIdeal.exists_le_maximal p.isPrime.ne_top
    exact ⟨⟨m,hm⟩,h⟩
  choose m hm using h
  obtain ⟨P,hP⟩:= ProjectionProof.projection (k:= k) (S.image m)
  exact ⟨P,fun p hp hs =>
    P.notMem (hP (m p) (Finset.mem_image_of_mem _ hp)) (hm p hs)⟩
theorem Shrinking.assemblyStep:Shrinking where
  projection _ _ _ _ _ _ _:= ProjectionProof.projection
  inside k A _ _ _ _ _ p hp x hx:= by
    let R:= Localization.Away x
    let q:= p.map (algebraMap A R)
    have hq:q.IsPrime:= IsLocalization.isPrime_of_isPrime_disjoint
      (Submonoid.powers x) _ _ hp (by
        rw [Set.disjoint_left]
        rintro _ ⟨n,rfl⟩ hn
        exact hx (hp.mem_of_pow_mem n hn))
    obtain ⟨P,hP⟩:= projection_at k ({⟨q,hq⟩}:Finset (PrimeSpectrum R))
    let:Algebra A P.B:= Algebra.compHom P.B (algebraMap A R)
    have:IsScalarTower A R P.B:= .of_algebraMap_eq fun _ => rfl
    obtain ⟨n,z,hz⟩:= IsLocalization.Away.surj x P.s
    have hass:Associated P.s (algebraMap A R z) :=
      ⟨((IsLocalization.Away.algebraMap_isUnit (S:= R) x).pow n).unit,hz⟩
    refine ⟨_,P.B,inferInstance,x*z,IsScalarTower.to₁₂₄ k A R P.B,
      IsLocalization.Away.mul_of_associated x z _ hass.symm,dvd_mul_right ..,
      hp.mul_notMem hx ?_⟩
    exact fun h => hP ⟨q,hq⟩ (Finset.mem_singleton_self _) (q.mem_of_dvd
      hass.symm.dvd (Ideal.mem_map_of_mem _ h))
end OAT.Curves
end

-- Curves.Patching
section
section
noncomputable section
namespace OAT
section Points
variable {k A K:Type*} [Field k] [Field K] [IsAlgClosed K]
  [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
theorem Sol.exists_over_maximal (ι:k →+* K) (m:Ideal A) [m.IsMaximal] :
    ∃ x:Sol ι A,RingHom.ker x = m:= by
  let:= ι.toAlgebra
  let:= Ideal.Quotient.field m
  have:= finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let f:A ⧸ m →ₐ[k] K:= IsAlgClosed.lift
  refine ⟨Sol.equivAlgHom.symm (f.comp (Ideal.Quotient.mkₐ k m)),?_⟩
  ext x
  change f (Ideal.Quotient.mk m x) = 0 ↔ _
  rw [map_eq_zero,Ideal.Quotient.eq_zero_iff_mem]
theorem Sol.eq_of_forall [IsReduced A] (ι:k →+* K) {a b:A}
    (h:∀ x:Sol ι A,x a = x b):a = b:= by
  have hj:IsJacobsonRing A:= isJacobsonRing_of_finiteType (A:= k)
  suffices a - b ∈ (⊥:Ideal A) from sub_eq_zero.mp this
  rw [← isJacobsonRing_iff.mp hj ⊥ Ideal.isRadical_bot]
  refine Ideal.mem_sInf.mpr fun m hm => ?_
  have:m.IsMaximal:= hm.2
  obtain ⟨x,rfl⟩:= Sol.exists_over_maximal ι m
  exact RingHom.mem_ker.mpr (by rw [map_sub,h x,sub_self])
theorem Sol.coprime_of_forall (ι:k →+* K) {a b:A}
    (h:∀ x:Sol ι A,x a = 0→ x b ≠ 0):IsCoprime a b:= by
  suffices Ideal.span {a,b} = ⊤ from Ideal.mem_span_pair.mp
    ((Ideal.eq_top_iff_one _).mp this)
  by_contra hn
  obtain ⟨m,hm,hsub⟩:= Ideal.exists_le_maximal _ hn
  obtain ⟨x,rfl⟩:= Sol.exists_over_maximal ι m
  exact h x (hsub (Ideal.subset_span (by simp))) (hsub (Ideal.subset_span (by simp)))
end Points
namespace Curves
section ModuleMV
variable {R M N P Q:Type*} [CommRing R]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
  [Module R M] [Module R N] [Module R P] [Module R Q]
open Submonoid
theorem mv_inj {s t:R} (h:IsCoprime s t)
    (f:M →ₗ[R] N) (g:M →ₗ[R] P)
    [IsLocalizedModule (powers s) f] [IsLocalizedModule (powers t) g]
    {x y} (hf:f x = f y) (hg:g x = g y):x = y:= by
  obtain ⟨⟨_,n,rfl⟩,hn⟩:= IsLocalizedModule.exists_of_eq (S:= powers s) hf
  obtain ⟨⟨_,m,rfl⟩,hm⟩:= IsLocalizedModule.exists_of_eq (S:= powers t) hg
  change s^n • x = s^n • y at hn
  change t^m • x = t^m • y at hm
  obtain ⟨a,b,e⟩:= h.pow (m:= n) (n:= m)
  rw [← one_smul R x,← one_smul R y,← e]
  simp only [add_smul,mul_smul,hn,hm]
theorem mv_surj {s t:R} (h:IsCoprime s t)
    (f:N →ₗ[R] Q) (g:P →ₗ[R] Q)
    [IsLocalizedModule (powers t) f] [IsLocalizedModule (powers s) g]
    (x:Q):∃ y z,x = f y + g z:= by
  obtain ⟨⟨y,_,m,rfl⟩,hm⟩:= IsLocalizedModule.surj (powers t) f x
  obtain ⟨⟨z,_,n,rfl⟩,hn⟩:= IsLocalizedModule.surj (powers s) g x
  change t^m • x = f y at hm
  change s^n • x = g z at hn
  obtain ⟨a,b,e⟩:= h.symm.pow (m:= m) (n:= n)
  refine ⟨a • y,b • z,?_⟩
  rw [map_smul,map_smul,← hm,← hn,← mul_smul,← mul_smul,← add_smul,e,one_smul]
private theorem mv_half (s:R)
    (f:M →ₗ[R] N) (g:M →ₗ[R] P) (f':N →ₗ[R] Q) (g':P →ₗ[R] Q)
    [IsLocalizedModule (powers s) f] [IsLocalizedModule (powers s) g']
    (comm:∀ z,f' (f z) = g' (g z)) {x y} (eq:f' x = g' y) :
    ∃ (k:ℕ) (z:M),f z = s^k • x ∧ g z = s^k • y:= by
  obtain ⟨⟨z,_,n,rfl⟩,hz⟩:= IsLocalizedModule.surj (powers s) f x
  change s^n • x = f z at hz
  have hg:g' (g z) = g' (s^n • y):= by rw [← comm,← hz,map_smul,map_smul,eq]
  obtain ⟨⟨_,m,rfl⟩,hm⟩:= IsLocalizedModule.exists_of_eq (S:= powers s) hg
  refine ⟨m+n,s^m • z,?_,?_⟩
  · rw [map_smul,pow_add,mul_smul,hz]
  · rw [map_smul,pow_add,mul_smul]; exact hm
theorem mv_glue {s t:R} (h:IsCoprime s t)
    (f:M →ₗ[R] N) (g:M →ₗ[R] P) (f':N →ₗ[R] Q) (g':P →ₗ[R] Q)
    [IsLocalizedModule (powers s) f] [IsLocalizedModule (powers t) g]
    [IsLocalizedModule (powers t) f'] [IsLocalizedModule (powers s) g']
    (comm:∀ z,f' (f z) = g' (g z)) {x y} (eq:f' x = g' y) :
    ∃ z,f z = x ∧ g z = y:= by
  obtain ⟨n,z,hx,hy⟩:= mv_half s f g f' g' comm eq
  obtain ⟨m,w,hy',hx'⟩:= mv_half t g f g' f' (fun a => (comm a).symm) eq.symm
  obtain ⟨a,b,e⟩:= h.pow (m:= n) (n:= m)
  refine ⟨a • z + b • w,?_,?_⟩ <;>
    simp only [map_add,map_smul,hx,hx',hy,hy',← mul_smul,← add_smul,e,one_smul]
end ModuleMV
variable {k A:Type} [Field k] [CommRing A] [Algebra k A]
namespace Projection
public structure Pair (k A:Type) [Field k] [CommRing A] [Algebra k A] where
  P:Projection k A
  Q:Projection k A
  coprime:IsCoprime P.s Q.s
  R:Type
  [ring:CommRing R]
  [base:Algebra k R]
  [alg:Algebra A R]
  [left:Algebra P.B R]
  [right:Algebra Q.B R]
  [tower:IsScalarTower k A R]
  [towerLeft:IsScalarTower A P.B R]
  [towerRight:IsScalarTower A Q.B R]
  [locLeft:IsLocalization.Away (algebraMap A P.B Q.s) R]
  [locRight:IsLocalization.Away (algebraMap A Q.B P.s) R]
open TensorProduct
noncomputable local instance _linst_2d36_rightAlgebra_1.{_su0,_su1,_su2}:{R:Type _su0}→ {A:Type _su1}→ {B:Type _su2}→ [inst:CommSemiring.{_su0} R]→ [inst_1:Semiring.{_su1} A]→ [inst_2:Algebra.{_su0,_su1} R A]→ [inst_3:CommSemiring.{_su2} B]→ [inst_4:Algebra.{_su0,_su2} R B]→ Algebra.{_su2,max _su2 _su1} B (TensorProduct.{_su0,_su1,_su2} R A B):= @_root_.Algebra.TensorProduct.rightAlgebra.{_su0,_su1,_su2}
lemma exists_pair (P Q:Projection k A) (h:IsCoprime P.s Q.s) :
    ∃ T:Pair k A,T.P = P ∧ T.Q = Q :=
  ⟨{ P:= P
     Q:= Q
     coprime:= h
     R:= P.B ⊗[A] Q.B
     tower:= IsScalarTower.to₁₂₄ k A P.B _
     locLeft:= by
       simpa only [Algebra.algebraMapSubmonoid_powers] using
         IsLocalization.tensor (S:= P.B) Q.B (Submonoid.powers Q.s)
     locRight:= by
       simpa only [Algebra.algebraMapSubmonoid_powers] using
         IsLocalization.tensorRight (S:= Q.B) P.B (Submonoid.powers P.s) },
    rfl,rfl⟩
namespace Pair
public noncomputable instance _inst_2d36_ring_2:{k A:Type}→ [inst:Field.{0} k]→ [inst_1:CommRing.{0} A]→ [inst_2:Algebra.{0,0} k A]→ (self:OAT.Curves.Projection.Pair k A)→ CommRing.{0} self.R:= @_root_.OAT.Curves.Projection.Pair.ring
public noncomputable instance _inst_2d36_base_3:{k A:Type}→ [inst:Field.{0} k]→ [inst_1:CommRing.{0} A]→ [inst_2:Algebra.{0,0} k A]→ (self:OAT.Curves.Projection.Pair k A)→ Algebra.{0,0} k self.R:= @_root_.OAT.Curves.Projection.Pair.base
public noncomputable instance _inst_2d36_alg_4:{k A:Type}→ [inst:Field.{0} k]→ [inst_1:CommRing.{0} A]→ [inst_2:Algebra.{0,0} k A]→ (self:OAT.Curves.Projection.Pair k A)→ Algebra.{0,0} A self.R:= @_root_.OAT.Curves.Projection.Pair.alg
public noncomputable instance _inst_2d36_left_5:{k A:Type}→ [inst:Field.{0} k]→ [inst_1:CommRing.{0} A]→ [inst_2:Algebra.{0,0} k A]→ (self:OAT.Curves.Projection.Pair k A)→ Algebra.{0,0} self.P.B.carrier self.R:= @_root_.OAT.Curves.Projection.Pair.left
public noncomputable instance _inst_2d36_right_6:{k A:Type}→ [inst:Field.{0} k]→ [inst_1:CommRing.{0} A]→ [inst_2:Algebra.{0,0} k A]→ (self:OAT.Curves.Projection.Pair k A)→ Algebra.{0,0} self.Q.B.carrier self.R:= @_root_.OAT.Curves.Projection.Pair.right
public noncomputable instance _inst_2d36_tower_7:∀ {k A:Type} [inst:Field.{0} k] [inst_1:CommRing.{0} A] [inst_2:Algebra.{0,0} k A] (self:OAT.Curves.Projection.Pair k A),IsScalarTower.{0,0,0} k A self.R:= @_root_.OAT.Curves.Projection.Pair.tower
public noncomputable instance _inst_2d36_towerLeft_8:∀ {k A:Type} [inst:Field.{0} k] [inst_1:CommRing.{0} A] [inst_2:Algebra.{0,0} k A] (self:OAT.Curves.Projection.Pair k A),IsScalarTower.{0,0,0} A self.P.B.carrier self.R:= @_root_.OAT.Curves.Projection.Pair.towerLeft
public noncomputable instance _inst_2d36_towerRight_9:∀ {k A:Type} [inst:Field.{0} k] [inst_1:CommRing.{0} A] [inst_2:Algebra.{0,0} k A] (self:OAT.Curves.Projection.Pair k A),IsScalarTower.{0,0,0} A self.Q.B.carrier self.R:= @_root_.OAT.Curves.Projection.Pair.towerRight
public noncomputable instance _inst_2d36_locLeft_10:∀ {k A:Type} [inst:Field.{0} k] [inst_1:CommRing.{0} A] [inst_2:Algebra.{0,0} k A] (self:OAT.Curves.Projection.Pair k A),IsLocalization.Away.{0,0} ((Algebra.algebraMap.{0,0} A self.P.B.carrier) self.Q.s) self.R:= @_root_.OAT.Curves.Projection.Pair.locLeft
public noncomputable instance _inst_2d36_locRight_11:∀ {k A:Type} [inst:Field.{0} k] [inst_1:CommRing.{0} A] [inst_2:Algebra.{0,0} k A] (self:OAT.Curves.Projection.Pair k A),IsLocalization.Away.{0,0} ((Algebra.algebraMap.{0,0} A self.Q.B.carrier) self.P.s) self.R:= @_root_.OAT.Curves.Projection.Pair.locRight
variable (T:Pair k A)
public instance:IsScalarTower k T.P.B T.R:= IsScalarTower.to₁₃₄ k A _ _
public instance:IsScalarTower k T.Q.B T.R:= IsScalarTower.to₁₃₄ k A _ _
public instance:SmoothCurve k T.R:= by
  have:Algebra.Etale T.P.B T.R :=
    .of_isLocalizationAway (algebraMap A T.P.B T.Q.s)
  exact SmoothCurve.of_etale k T.P.B _
public instance:IsLocalization.Away (T.Q.s * T.P.s) T.R :=
  IsLocalization.Away.mul T.P.B _ _ _
lemma ext_funcs {a b:A}
    (h:algebraMap A T.P.B a = algebraMap A T.P.B b)
    (h':algebraMap A T.Q.B a = algebraMap A T.Q.B b) :
    a = b :=
  mv_inj T.coprime (Algebra.linearMap A T.P.B) (Algebra.linearMap A T.Q.B) h h'
open Submonoid
private instance locFunc {B R:Type} [CommRing B] [CommRing R]
    [Algebra A B] [Algebra A R] [Algebra B R] [IsScalarTower A B R]
    (s:A) [IsLocalization.Away (algebraMap A B s) R] :
    IsLocalizedModule (powers s) ((Algebra.linearMap B R).restrictScalars A) :=
  IsLocalizedModule.restrictScalars_powers s _
lemma glue_funcs {p:T.P.B} {q:T.Q.B}
    (h:algebraMap T.P.B T.R p = algebraMap T.Q.B T.R q) :
    ∃ a:A,algebraMap A T.P.B a = p ∧ algebraMap A T.Q.B a = q :=
  mv_glue T.coprime (Algebra.linearMap A T.P.B) (Algebra.linearMap A T.Q.B)
    ((Algebra.linearMap T.P.B T.R).restrictScalars A)
    ((Algebra.linearMap T.Q.B T.R).restrictScalars A)
    (fun a => (IsScalarTower.algebraMap_apply A T.P.B T.R a).symm.trans
      (IsScalarTower.algebraMap_apply A T.Q.B T.R a)) h
lemma split_funcs (x:T.R) :
    ∃ p q,x = algebraMap T.P.B T.R p + algebraMap T.Q.B T.R q :=
  mv_surj T.coprime ((Algebra.linearMap T.P.B T.R).restrictScalars A)
    ((Algebra.linearMap T.Q.B T.R).restrictScalars A) x
end Pair
end Projection
section Pull
variable (k A B R:Type) [Field k] [CommRing A] [CommRing B] [CommRing R]
  [Algebra k A] [Algebra k B] [Algebra k R] [Algebra A B] [Algebra B R] [Algebra A R]
  [IsScalarTower k A B] [IsScalarTower k B R] [IsScalarTower k A R] [IsScalarTower A B R]
noncomputable local instance _linst_2d36_of_commMonoid_12.{_su0,_su1,_su2}:∀ (A:Type _su0) (B:Type _su1) (G:Type _su2) [inst:CommMonoid.{_su2} G] [inst_1:SMul.{_su0,_su2} A G] [inst_2:SMul.{_su1,_su2} B G] [IsScalarTower.{_su0,_su2,_su2} A G G] [IsScalarTower.{_su1,_su2,_su2} B G G],SMulCommClass.{_su0,_su1,_su2} A B G:= @_root_.SMulCommClass.of_commMonoid.{_su0,_su1,_su2}
open KaehlerDifferential
public abbrev omegaPull:Ω[A⁄k] →ₗ[A] Ω[B⁄k]:= KaehlerDifferential.map k k A B
lemma omegaMap_eq_pull (w):omegaMap (IsScalarTower.toAlgHom k A B) w = omegaPull k A B w:= by
  rw [omegaMap,omegaMapTo_toAlgHom]
  rfl
lemma omegaPull_D (a:A) :
    omegaPull k A B (D k A a) = D k B (algebraMap A B a) :=
  map_D k k A B a
lemma omegaPull_tower (w) :
    omegaPull k B R (omegaPull k A B w) = omegaPull k A R w:= by
  rw [← omegaMap_eq_pull,← omegaMap_eq_pull,← omegaMap_eq_pull,← omegaMap_comp]
  apply congrArg (fun f => omegaMap f w)
  exact AlgHom.ext fun a => (IsScalarTower.algebraMap_apply A B R a).symm
omit [Algebra k A] [IsScalarTower k A B] [IsScalarTower k A R] in
private instance locForm (s:A) [IsLocalization.Away (algebraMap A B s) R] :
    IsLocalizedModule (Submonoid.powers s) ((omegaPull k B R).restrictScalars A) :=
  IsLocalizedModule.restrictScalars_powers s _
end Pull
namespace Projection.Pair
variable (T:Projection.Pair k A)
open KaehlerDifferential
lemma ext_forms {a b:Ω[A⁄k]}
    (h:omegaPull k A T.P.B a = omegaPull k A T.P.B b)
    (h':omegaPull k A T.Q.B a = omegaPull k A T.Q.B b) :
    a = b :=
  mv_inj T.coprime (omegaPull k A T.P.B) (omegaPull k A T.Q.B) h h'
lemma glue_forms {p:Ω[T.P.B⁄k]} {q:Ω[T.Q.B⁄k]}
    (h:omegaPull k T.P.B T.R p = omegaPull k T.Q.B T.R q) :
    ∃ a:Ω[A⁄k],omegaPull k A T.P.B a = p ∧ omegaPull k A T.Q.B a = q :=
  mv_glue T.coprime (omegaPull k A T.P.B) (omegaPull k A T.Q.B)
    ((omegaPull k T.P.B T.R).restrictScalars A) ((omegaPull k T.Q.B T.R).restrictScalars A)
    (fun a => (omegaPull_tower k A T.P.B T.R a).trans
      (omegaPull_tower k A T.Q.B T.R a).symm) h
variable [SmoothCurve k A] (ι:k →+* ℂ)
lemma connected_iff [CurveTopo] :
    ConnectedSpace (Sol ι T.R) ↔ ConnectedSpace (Sol ι A):= by
  refine (CurveTopo.finite (Sol.restrictC A)
    (Sol.isOpenEmbedding_restrict_away T.R (T.Q.s*T.P.s)) ?_).2.1
  have hp:= T.P.finite_compl ι
  have hq:= T.Q.finite_compl ι
  rw [Sol.range_restrict_away T.P.s] at hp
  rw [Sol.range_restrict_away T.Q.s] at hq
  rw [Sol.coe_restrictC,Sol.range_restrict_away (T.Q.s*T.P.s)]
  refine (hq.union hp).subset ?_
  rw [← Set.compl_inter]
  exact Set.compl_subset_compl.mpr fun x h =>
    show IsUnit (x (T.Q.s*T.P.s)) from map_mul x _ _ ▸ IsUnit.mul h.1 h.2
lemma exists_through (S:Finset (Sol ι A)) :
    ∃ T:Pair k A,∀ x ∈ S,∃ y:Sol ι T.R,y.restrict A = x:= by
  classical
  have:CharZero k:= ι.charZero
  let pt (x:Sol ι A):PrimeSpectrum A:= ⟨RingHom.ker x,RingHom.ker_isPrime _⟩
  obtain ⟨P,hP⟩:= projection_at k (S.image pt)
  have hf:= P.finite_compl ι
  rw [Sol.range_restrict_away P.s] at hf
  obtain ⟨Q,hQ⟩:= projection_at k ((S ∪ hf.toFinset).image pt)
  have cop:IsCoprime P.s Q.s:= by
    refine Sol.coprime_of_forall ι fun x hx =>
      hQ (pt x) (Finset.mem_image_of_mem pt (Finset.mem_union_right _ (hf.mem_toFinset.mpr ?_)))
    exact fun h => (show IsUnit (x P.s) from h).ne_zero hx
  obtain ⟨T,hp,hq⟩:= exists_pair P Q cop
  refine ⟨T,fun x hx => ?_⟩
  change x ∈ Set.range (Sol.restrict A (B:= T.R))
  rw [Sol.range_restrict_away (T.Q.s * T.P.s),hp,hq]
  rw [Set.mem_ofPred,map_mul]
  exact IsUnit.mul
    (isUnit_iff_ne_zero.mpr (hQ (pt x) (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx))))
    (isUnit_iff_ne_zero.mpr (hP (pt x) (Finset.mem_image_of_mem _ hx)))
end Projection.Pair
open TensorProduct
lemma Cover.reduced {L:Line k} (B:Cover L):IsReduced B:= by
  let K:= FractionRing L.R
  have:= Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[L.R] B)
  exact isReduced_of_injective
    (Algebra.TensorProduct.includeRight:B →ₐ[L.R] K ⊗[L.R] B)
    (Module.Flat.tensorProduct_mk_injective ..)
lemma reduced_curve (ι:k →+* ℂ) [SmoothCurve k A]:IsReduced A:= by
  obtain ⟨T,-⟩:= Projection.Pair.exists_through ι (A:= A) ∅
  have:= T.P.B.reduced
  have:= T.Q.B.reduced
  refine ⟨fun x hx => T.ext_funcs ?_ ?_⟩
  · rw [map_zero]; exact (hx.map _).eq_zero
  · rw [map_zero]; exact (hx.map _).eq_zero
lemma ext_points [SmoothCurve k A] (ι:k →+* ℂ) {a b:A}
    (h:∀ x:Sol ι A,x a = x b):a = b :=
  have:= reduced_curve ι (A:= A)
  Sol.eq_of_forall ι h
end Curves
end OAT
end
end
end

-- Curves.Integrals.Piecewise
section
section
noncomputable section
namespace OAT.Curves
open Analytic Set Filter Topology
variable {X:Type*} [TopologicalSpace X] {x y z:X}
open Path.Homotopic in
theorem path_class_induction {P:∀ {x y:X},πpath x y→ Prop}
    (small:∀ x:X,∃ U ∈ 𝓝 x,∀ ⦃y z:X⦄ (p:Path y z),
      (∀ t,p t ∈ U)→ P (.mk p))
    (trans:∀ ⦃x y z⦄ (γ:πpath x y) (δ:πpath y z),P γ→ P δ→ P (γ.trans δ))
    (γ:πpath x y):P γ:= by
  have eq:P γ = P (.refl x):= by
    refine PathFn.constant (F:= fun _ δ => P δ) fun z δ => ?_
    obtain ⟨U,hU,h⟩:= small z
    refine ⟨U,hU,fun _ p hp => propext ⟨?_,fun t => trans _ _ t (h p hp)⟩⟩
    intro t
    simpa using trans _ _ t (h p.symm (fun _ => hp _))
  rw [eq]
  obtain ⟨_,hU,h⟩:= small x
  exact h (Path.refl x) (fun _ => mem_of_mem_nhds hU)
variable [Plots X]
public structure Sits (p:Path x y):Prop where
  smooth (t):SmoothAt p.extend t
  source:∀ᶠ t in 𝓝 (0:ℝ),p.extend t = x
  target:∀ᶠ t in 𝓝 (1:ℝ),p.extend t = y
lemma Sits.trans {p:Path x y} {q:Path y z} (hp:Sits p) (hq:Sits q) :
    Sits (p.trans q):= by
  have d₁ (t:ℝ):SmoothAt (fun s => 2*s) t :=
    smoothAt_of_contDiff (by fun_prop)
  have d₂ (t:ℝ):SmoothAt (fun s => 2*s-1) t :=
    smoothAt_of_contDiff (by fun_prop)
  have left {t:ℝ} (ht:t < 1/2) :
      (p.trans q).extend =ᶠ[𝓝 t] (p.extend ∘ fun s => 2*s) :=
    (gt_mem_nhds ht).mono fun _ hs => p.extend_trans_of_le_half q hs.le
  have right {t:ℝ} (ht:1/2 < t) :
      (p.trans q).extend =ᶠ[𝓝 t] (q.extend ∘ fun s => 2*s-1) :=
    (lt_mem_nhds ht).mono fun _ hs => p.extend_trans_of_half_le q hs.le
  constructor
  · intro t
    rcases lt_trichotomy t (1/2) with ht|rfl|ht
    · exact ((hp.smooth _).comp (d₁ t)).congr (left ht).symm
    · refine (regAt_const (c:= y)).congr ?_
      filter_upwards [
        (d₁ (1/2)).continuousAt.tendsto.eventually (by norm_num; exact hp.target),
        (d₂ (1/2)).continuousAt.tendsto.eventually (by norm_num; exact hq.source)]
        with s h₁ h₂
      rcases le_total s (1/2) with h|h
      · rw [p.extend_trans_of_le_half q h,h₁]
      · rw [p.extend_trans_of_half_le q h,h₂]
    · exact ((hq.smooth _).comp (d₂ t)).congr (right ht).symm
  · exact (left (by norm_num)).trans
      ((d₁ 0).continuousAt.tendsto.eventually (show ∀ᶠ t in _,p.extend t = x by simpa using hp.source))
  · exact (right (by norm_num)).trans
      ((d₂ 1).continuousAt.tendsto.eventually (show ∀ᶠ t in _,q.extend t = z by norm_num; exact hq.target))
open scoped unitInterval
omit [Plots X] in
lemma path_mk_eq_of_convex {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e:OpenPartialHomeomorph X E) {s:Set E} (hs:Convex ℝ s) (h:s ⊆ e.target)
    (p q:Path x y) (hp:∀ t,p t ∈ e.source ∧ e (p t) ∈ s)
    (hq:∀ t,q t ∈ e.source ∧ e (q t) ∈ s) :
    Path.Homotopic.Quotient.mk p = .mk q:= by
  refine Path.Homotopic.Quotient.eq.mpr ⟨{
    toFun:= fun z => e.symm (AffineMap.lineMap (e (p z.2)) (e (q z.2)) (z.1:ℝ))
    continuous_toFun:= ?_
    map_zero_left:= ?_
    map_one_left:= ?_
    prop':= ?_ }⟩
  · refine e.symm.continuousOn.comp_continuous ?_ (fun z =>
      h (hs.lineMap_mem (hp z.2).2 (hq z.2).2 z.1.2))
    have cp:Continuous (fun z:I × I => e (p z.2)) :=
      e.continuousOn.comp_continuous (by fun_prop) (fun z => (hp z.2).1)
    have:Continuous (fun z:I × I => e (q z.2)) :=
      e.continuousOn.comp_continuous (by fun_prop) (fun z => (hq z.2).1)
    simp only [AffineMap.lineMap_apply_module']
    exact ((continuous_subtype_val.comp continuous_fst).smul (this.sub cp)).add cp
  · intro t; simp [e.left_inv (hp t).1]
  · intro t; simp [e.left_inv (hq t).1]
  · intro t u hu
    have:q u = p u:= by rcases hu with rfl | rfl <;> simp
    simp [this,e.left_inv (hp u).1]
open Real
theorem exists_sits_path [CManifold X] (γ:πpath x y) :
    ∃ p:Path x y,Path.Homotopic.Quotient.mk p = γ ∧ Sits p:= by
  refine path_class_induction (P:= fun {x y} γ => ∃ p:Path x y,Path.Homotopic.Quotient.mk p = γ ∧ Sits p) ?_ ?_ γ
  · intro x
    obtain ⟨n,e,hx⟩:= CManifold.exists_dim x
    obtain ⟨r,hr,h⟩:= Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
    refine ⟨_,inter_mem (e.open_source.mem_nhds hx)
      ((e.continuousAt hx) (Metric.ball_mem_nhds (e x) hr)),?_⟩
    intro y z p hp
    have hp':∀ t,p t ∈ e.source ∧ e (p t) ∈ Metric.ball (e x) r:= hp
    have hy:= hp' 0; rw [p.source] at hy
    have hz:= hp' 1; rw [p.target] at hz
    let g (t:ℝ):= AffineMap.lineMap (e y) (e z) (smoothTransition (3*t-1))
    have hg (t):g t ∈ Metric.ball (e x) r :=
      (convex_ball ..).lineMap_mem hy.2 hz.2 ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
    let f:= e.symm ∘ g
    have df (t):SmoothAt f t:= by
      refine (e.symm.smoothAt (h (hg t))).comp (smoothAt_of_contDiff ?_)
      simp only [g,AffineMap.lineMap_apply_module']
      fun_prop
    have cont:Continuous f:= continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
    have left (t:ℝ) (ht:t < 1/3):f t = y:= by
      simp [f,g,smoothTransition.zero_of_nonpos (show 3*t-1 ≤ 0 by linarith),e.left_inv hy.1]
    have right (t:ℝ) (ht:2/3 < t):f t = z:= by
      simp [f,g,smoothTransition.one_of_one_le (show 1 ≤ 3*t-1 by linarith),e.left_inv hz.1]
    let q:Path y z:= ⟨⟨_,cont.comp continuous_subtype_val⟩,
      left 0 (by norm_num),right 1 (by norm_num)⟩
    have eq (t:ℝ):q.extend t = f t:= by
      rcases lt_or_ge t 0 with ht | ht
      · rw [q.extend_of_le_zero ht.le,left t (by linarith)]
      rcases lt_or_ge 1 t with ht' | ht'
      · rw [q.extend_of_one_le ht'.le,right t (by linarith)]
      rw [q.extend_apply ⟨ht,ht'⟩]
      rfl
    refine ⟨q,(path_mk_eq_of_convex e.toOpenPartialHomeomorph (convex_ball ..) h p q hp' ?_).symm,
      ⟨fun t => (df t).congr (.of_forall fun u => (eq u).symm),?_,?_⟩⟩
    · intro t
      refine ⟨e.map_target (h (hg t)),?_⟩
      change e (e.symm (g t)) ∈ _
      rw [e.right_inv (h (hg t))]
      exact hg t
    · exact (gt_mem_nhds (by norm_num)).mono fun t ht => (eq t).trans (left t ht)
    · exact (lt_mem_nhds (by norm_num)).mono fun t ht => (eq t).trans (right t ht)
  · rintro _ _ _ _ _ ⟨p,rfl,hp⟩ ⟨q,rfl,hq⟩
    exact ⟨p.trans q,rfl,hp.trans hq⟩
variable {T:Type*} [TopologicalSpace T]
omit [Plots X] in
lemma BranchAt.continuousAt {c:T→ X} {γ:∀ t,πpath x (c t)} {t}
    (h:BranchAt c γ t):ContinuousAt c t:= by
  intro U hU
  change ∀ᶠ s in 𝓝 t,c s ∈ U
  filter_upwards [h U hU] with s hs
  obtain ⟨p,hp,-⟩:= hs
  simpa using hp 1
lemma HasPathDerivAt.branch_continuous [IsAnalyticCurve X]
    {c:T→ X} {γ:∀ t,πpath x (c t)} {t}
    {F:PathFn x ℂ} {ω:(ℂ→ X)→ ℂ→ ℂ}
    (d:HasPathDerivAt F (γ t) ω)
    (h:BranchAt c γ t) :
    ContinuousAt (fun s => F (γ s)) t:= by
  obtain ⟨e,he⟩:= IsAnalyticCurve.charts (c t)
  obtain ⟨g,hg,d⟩:= d
  have:= (d (e.left_inv he) (e.symm_regAt (e.map_source he))).continuousAt.comp
    (f:= e ∘ c) ((e.continuousAt he).comp h.continuousAt)
  refine this.congr ?_
  filter_upwards [h.continuousAt.tendsto.eventually (e.eventually_left_inv he),hg.branch h]
    with s e₁ e₂
  exact (congrArg g e₁).trans e₂.symm
lemma iteratedIntegral_continuousAt [IsAnalyticCurve X]
    {c:T→ X} {γ:∀ t,πpath x (c t)} {t}
    (h:BranchAt c γ t) (l) :
    ContinuousAt (fun s => iteratedIntegral (γ s) l) t :=
  (iteratedIntegral_deriv _ l).branch_continuous h
lemma HasPathDerivAt.branch_real
    {c:ℝ→ X} {γ:∀ t,πpath x (c t)} {t}
    {F:PathFn x ℂ} {ω:(ℂ→ X)→ ℂ→ ℂ}
    (d:HasPathDerivAt F (γ t) ω) (h:BranchAt c γ t)
    {p:ℂ→ X} {u:ℝ→ ℂ} {v:ℂ}
    (hp:HolAt p (u t)) (du:HasDerivAt u v t)
    (eq:c =ᶠ[𝓝 t] p ∘ u) :
    HasDerivAt (fun s => F (γ s)) (ω p (u t) * v) t:= by
  obtain ⟨g,hg,d⟩:= d
  exact ((d eq.self_of_nhds.symm hp).comp t du).congr_of_eventuallyEq <|
    (show _ =ᶠ[𝓝 t] (g ∘ c) from hg.branch h).trans (eq.fun_comp _)
private lemma subdivision_mem {n:ℕ} {t:ℕ→ ℝ}
    (ht₀:t 0 = 0) (ht₁:t n = 1) (h:∀ i,i < n→ t i < t (i+1)) :
    ∀ i,i ≤ n→ t i ∈ Icc 0 1:= by
  have:MonotoneOn t (Iic n) :=
    monotoneOn_of_le_succ ordConnected_Iic (fun i _ _ hi => (h i hi).le)
  intro i hi
  rw [← ht₀,← ht₁]
  exact ⟨this (Nat.zero_le _) hi (Nat.zero_le _),this hi self_mem_Iic hi⟩
lemma eq_wordIntegral {α:Type*} (w:α→ ℝ→ ℂ)
    (F:List α→ ℝ→ ℂ) (hF:∀ l,ContinuousOn (F l) (Icc 0 1))
    (hn:∀ t ∈ Icc (0:ℝ) 1,F [] t = 1) (h0:∀ a l,F (a :: l) 0 = 0)
    {n:ℕ} (t:ℕ→ ℝ) (ht₀:t 0 = 0) (ht₁:t n = 1)
    (piece:∀ i,i < n→ t i < t (i+1) ∧ ∀ a,
      IntervalIntegrable (w a) MeasureTheory.volume (t i) (t (i+1)) ∧
      ∀ l,∀ s ∈ Ioo (t i) (t (i+1)),HasDerivAt (F (a :: l)) (w a s * F l s) s)
    (l:List α) :
    EqOn (F l) (wordIntegral w l) (Icc 0 1):= by
  have mem:= subdivision_mem ht₀ ht₁ (fun i hi => (piece i hi).1)
  induction l with
  | nil => simpa only [EqOn,wordIntegral] using hn
  | cons a l ih =>
    let f:= fun s => w a s * F l s
    have aux (i) (hi:i ≤ n):∀ s ∈ Icc (0:ℝ) (t i),
        IntervalIntegrable f MeasureTheory.volume 0 s ∧
        F (a :: l) s = ∫ u in (0:ℝ)..s,f u:= by
      induction i with
      | zero => simp [ht₀,h0]
      | succ i IH =>
        intro s hs
        rcases le_total s (t i) with h | h
        · exact IH (by omega) s ⟨hs.1,h⟩
        have hi':= (mem i (by omega)).1
        have sub:= Icc_subset_Icc hi' (hs.2.trans (mem _ hi).2)
        obtain ⟨pre,eq⟩:= IH (by omega) _ ⟨hi',le_rfl⟩
        obtain ⟨integ,der⟩:= (piece i hi).2 a
        have int:IntervalIntegrable f MeasureTheory.volume (t i) s:= by
          refine (integ.mono_set ?_).mul_continuousOn ?_
          · rw [uIcc_of_le h,uIcc_of_le (h.trans hs.2)]
            exact Icc_subset_Icc le_rfl hs.2
          · rw [uIcc_of_le h]
            exact (hF l).mono sub
        refine ⟨pre.trans int,?_⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals pre int,← eq,
          intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h
            ((hF (a::l)).mono sub)
            (fun x hx => der l x ⟨hx.1,hx.2.trans_le hs.2⟩) int]
        abel
    intro s hs
    rw [(aux n le_rfl s (by rwa [ht₁])).2,wordIntegral]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.1]
    exact fun _ ht => congrArg (_ * ·) (ih ⟨ht.1,ht.2.trans hs.2⟩)
omit [Plots X] in
public def segmentTo (p:Path x y) (t:ℝ):πpath (p 0) (p.extend t) :=
  .mk (p.subpath 0 (projIcc (0:ℝ) 1 zero_le_one t))
omit [Plots X] in
lemma branchAt_segmentTo (p:Path x y) (t:ℝ) :
    BranchAt p.extend (segmentTo p) t :=
  (branchAt_subpath p 0 _).comp continuous_projIcc.continuousAt
lemma iteratedIntegral_cast_fun (γ:πpath x y) {x' y':X} (hx:x' = x) (hy:y' = y) :
    iteratedIntegral (γ.cast hx hy) = iteratedIntegral γ:= by
  subst_vars; simp
lemma iteratedIntegral_segmentTo (p:Path x y) (t:I) :
    iteratedIntegral (segmentTo p t) = iteratedIntegral (.mk (p.subpath 0 t)):= by
  change iteratedIntegral (.mk (p.subpath 0 (projIcc _ _ _ t))) = _
  rw [projIcc_of_mem _ t.2]
@[simp] lemma iteratedIntegral_segmentTo_zero (p:Path x y) :
    iteratedIntegral (segmentTo p 0) = iteratedIntegral (.refl x):= by
  rw [show (0:ℝ) = (0:I) from rfl,iteratedIntegral_segmentTo,Path.subpath_self]
  exact congrArg (fun x => iteratedIntegral (.refl x)) p.source
@[simp] lemma iteratedIntegral_segmentTo_one (p:Path x y) :
    iteratedIntegral (segmentTo p 1) = iteratedIntegral (.mk p):= by
  rw [show (1:ℝ) = (1:I) from rfl,iteratedIntegral_segmentTo,Path.subpath_zero_one]
  exact iteratedIntegral_cast_fun (.mk p) p.source p.target
public class CurveCoord:Prop where
  coordinate {k A:Type} [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] {ι:k →+* ℂ} (x:Sol ι A) :
    ∃ e:Chart (Sol ι A) ℂ,x ∈ e.source ∧ ∃ a:A,∀ y ∈ e.source,e y = y a
open KaehlerDifferential
variable {k A:Type} [Field k] [CommRing A] [Algebra k A]
  {ι:k →+* ℂ} {x y:Sol ι A}
lemma PiecewiseSmooth.of_smoothAt {c:ℝ→ Sol ι A} (h:∀ t,SmoothAt c t) :
    PiecewiseSmooth c:= by
  refine ⟨fun t _ => (h t).continuousAt.continuousWithinAt,
    1,fun n => n,by simp,by simp,fun i _ => ⟨by simp,fun a t _ => ?_⟩⟩
  exact (((Sol.regAt_apply _ a).comp (h t)).contDiffAt.of_le (by simp)).contDiffWithinAt
lemma pullCoeff_integrable {c:ℝ→ Sol ι A} {s t:ℝ} (hst:s < t)
    (h:∀ a:A,ContDiffOn ℝ 1 (fun r => c r a) (Icc s t))
    (l:List (A × A)) :
    IntervalIntegrable (pullCoeff c l) MeasureTheory.volume s t:= by
  induction l with
  | nil => exact intervalIntegrable_const
  | cons p l ih =>
    have d:= (h p.2).continuousOn_derivWithin (uniqueDiffOn_Icc hst) le_rfl
    have cont:= (h p.1).continuousOn.mul d
    rw [← uIcc_of_le hst.le] at cont
    apply (cont.intervalIntegrable.add ih).congr_uIoo
    rw [uIoo_of_le hst.le,uIcc_of_le hst.le]
    intro r hr
    simp only [Pi.mul_apply,pullCoeff,List.map_cons,List.sum_cons]
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
lemma pullCoeff_eval {c:ℝ→ Sol ι A} {p:ℂ→ Sol ι A} {t:ℝ}
    {u:ℝ→ ℂ} {v:ℂ} (hp:HolAt p (u t)) (du:HasDerivAt u v t)
    (eq:c =ᶠ[𝓝 t] p ∘ u) (l:List (A × A)) :
    pullCoeff c l t = (oneForm ι (omegaExpr k l)).eval p (u t) * v:= by
  induction l with
  | nil => simp [pullCoeff,omegaExpr]
  | cons a l ih =>
    have hd:HasDerivAt (fun s => c s a.2) _ t :=
      (((analytic_eval hp a.2).differentiableAt.hasDerivAt).comp t du).congr_of_eventuallyEq
        (eq.fun_comp (fun r => r a.2))
    have he:c t = p (u t):= eq.self_of_nhds
    simp only [pullCoeff,omegaExpr,List.map_cons,List.sum_cons] at ih ⊢
    rw [hd.deriv,ih,he,map_add,OneForm.add_eval,add_mul,oneForm_eval_smul,
      oneForm_eval_D _ hp,mul_assoc]
lemma CurveCoord.curve [CurveCoord] [SmoothCurve k A] :
    IsAnalyticCurve (Sol ι A) :=
  ⟨fun x => by obtain ⟨e,hx,-⟩:= CurveCoord.coordinate x; exact ⟨e,hx⟩⟩
lemma regularWord_branch [CurveCoord] [SmoothCurve k A]
    {c c':ℝ→ Sol ι A} {γ:∀ t,πpath x (c t)} {t:ℝ}
    (h:BranchAt c γ t)
    (eq:c =ᶠ[𝓝 t] c') (d:∀ a,DifferentiableAt ℝ (fun s => c' s a) t)
    (w:List (A × A)) (l:List Ω[A⁄k]) :
    HasDerivAt (fun s => regularWord (γ s) (omegaExpr k w :: l))
      (pullCoeff c' w t * regularWord (γ t) l) t:= by
  have:IsAnalyticCurve (Sol ι A):= CurveCoord.curve
  obtain ⟨e,he,a,ha⟩:= CurveCoord.coordinate (c t)
  have du:DifferentiableAt ℝ (e ∘ c) t:= by
    apply (d a).congr_of_eventuallyEq
    filter_upwards [h.continuousAt (e.open_source.mem_nhds he),eq] with s hs eq
    exact (ha _ hs).trans (eq ▸ rfl)
  have hp:= e.symm_regAt (e.map_source he)
  have hp':c =ᶠ[𝓝 t] e.symm ∘ (e ∘ c) :=
    (h.continuousAt.tendsto.eventually (e.eventually_left_inv he)).mono fun _ h => h.symm
  rw [pullCoeff_eval hp du.hasDerivAt (eq.symm.trans hp'),mul_right_comm]
  exact (iteratedIntegral_deriv_cons (γ t) _ _).branch_real h hp du.hasDerivAt hp'
lemma regularWord_eq [CurveCoord] [SmoothCurve k A]
    (p:Path x y) {c:ℝ→ Sol ι A} (hc:PiecewiseSmooth c)
    (h:∀ t:I,p t = c t) (l:List (List (A × A))) :
    EqOn (fun s => regularWord (segmentTo p s) (l.map (omegaExpr k)))
      (wordIntegral (pullCoeff c) l) (Icc 0 1):= by
  have:IsAnalyticCurve (Sol ι A):= CurveCoord.curve
  obtain ⟨n,t,ht₀,ht₁,piece⟩:= hc.2
  have mem:= subdivision_mem ht₀ ht₁ (fun i hi => (piece i hi).1)
  refine eq_wordIntegral _ (fun l s => regularWord (segmentTo p s) (l.map (omegaExpr k)))
    ?_ (fun _ _ => regularWord.nil _) ?_ t ht₀ ht₁ ?_ l
  · exact fun _ s _ => (iteratedIntegral_continuousAt (branchAt_segmentTo p s) _).continuousWithinAt
  · intros; simp [regularWord]
  · intro i hi
    obtain ⟨lt,d⟩:= piece i hi
    refine ⟨lt,fun a => ⟨pullCoeff_integrable lt d a,fun l s hs => ?_⟩⟩
    refine regularWord_branch (branchAt_segmentTo p s) ?_ ?_ a _
    · filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu
      have:u ∈ I:= ⟨(mem i hi.le).1.trans hu.1,hu.2.trans (mem _ hi).2⟩
      exact (p.extend_apply this).trans (h _)
    · exact fun f => ((d f).contDiffAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt (by simp)
theorem IteratedComparison.assemblyStep [CurveCoord]:IteratedComparison where
  word p _ hc h l:= by
    simpa only [regularWord,iteratedIntegral_segmentTo_one] using
      regularWord_eq p hc h l (right_mem_Icc.mpr zero_le_one)
  smooth {k A} _ _ _ _ {ι} _ _ γ:= by
    have:CManifold (Sol ι A):= (isAnalyticCurve_iff.mp CurveCoord.curve).cManifold
    obtain ⟨p,hp,h⟩:= exists_sits_path γ
    exact ⟨p,hp,h.smooth,PiecewiseSmooth.of_smoothAt h.smooth⟩
end OAT.Curves
end
end
end

-- Curves.Connectivity
section
section
noncomputable section
namespace OAT.Curves
open Analytic
variable {k A:Type} [Field k] [CommRing A] [Algebra k A]
private lemma twice (A B:Type) {C:Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra A B] [Algebra A C] [Algebra B C]
    [IsScalarTower k A B] [IsScalarTower k A C] [IsScalarTower k B C] [IsScalarTower A B C]
    {ι:k →+* ℂ} (y:Sol ι C) :
    (y.restrict B).restrict A = y.restrict A :=
  Sol.ext fun a => congrArg _ (IsScalarTower.algebraMap_apply A B C a).symm
lemma exists_projection_through [SmoothCurve k A] (ι:k →+* ℂ)
    (S:Finset (Sol ι A)) :
    ∃ P:Projection k A,∀ x ∈ S,∃ y:Sol ι P.B,y.restrict A = x:= by
  obtain ⟨T,hT⟩:= Projection.Pair.exists_through ι S
  refine ⟨T.P,fun x hx => ?_⟩
  obtain ⟨y,rfl⟩:= hT x hx
  exact ⟨y.restrict T.P.B,twice ..⟩
theorem CurveCoord.assemblyStep:CurveCoord where
  coordinate {k A} _ _ _ _ {ι} x:= by
    obtain ⟨P,hP⟩:= exists_projection_through ι {x}
    obtain ⟨y,rfl⟩:= hP x (Finset.mem_singleton_self x)
    have:Algebra.Etale A P.B:= .of_isLocalizationAway P.s
    have h:HolIsoAt P.z (y.restrict A):= by
      rw [← (Sol.holIsoAt_restrict A y).comp_iff,
        show _ ∘ Sol.restrict A = P.B.z from funext (P.z_restrict)]
      exact P.B.holIsoAt_z ..
    obtain ⟨e,hx,he⟩:= h.exists_chart
    exact ⟨e,hx,P.t,fun z _ => congrFun he z⟩
theorem CurveTopo.assemblyStep [CurveCoord]:CurveTopo where
  chart x:= (CurveCoord.curve).charts x
  loc A _ _ _ _ ι:= by
    have:CManifold (Sol ι A):= (isAnalyticCurve_iff.mp CurveCoord.curve).cManifold
    exact CManifold.lpc _
  finite {_ A} _ _ _ _ {ι _} _ f hf hfin:= by
    have h:PureDim (Sol ι A) 1:= isAnalyticCurve_iff.mp CurveCoord.curve
    have:= h.cManifold
    exact paths_removal (fun x => by rw [(h x).cdim_eq]; decide) f hf.isInducing hfin.countable
section Clopen
variable {ι:k →+* ℂ}
private lemma pair_cover (T:Projection.Pair k A) (x:Sol ι A) :
    x ∈ Set.range (Sol.restrict A (B:= T.P.B)) ∨ x ∈ Set.range (Sol.restrict A (B:= T.Q.B)):= by
  rw [Sol.range_restrict_away T.P.s,Sol.range_restrict_away T.Q.s]
  have h:IsCoprime (x T.P.s) (x T.Q.s):= T.coprime.map x.toRingHom
  by_cases e:x T.Q.s = 0
  · rw [e] at h
    exact .inl (isCoprime_zero_right.mp h)
  · exact .inr (isUnit_iff_ne_zero.mpr e)
lemma clopen_algebraic [Cover.Clopen] [IsAlgClosed k] [SmoothCurve k A]
    {S:Set (Sol ι A)} (h:IsClopen S) :
    ∃ e:A,IsIdempotentElem e ∧ ∀ x:Sol ι A,x e ≠ 0 ↔ x ∈ S:= by
  classical
  let f (x:Sol ι A):ℂ:= if x ∈ S then 1 else 0
  have localE (P:Projection k A):∃ e:P.B,∀ y:Sol ι P.B,y e = f (y.restrict A):= by
    obtain ⟨e,he,hf⟩:= Cover.Clopen.exists_idempotent P.B ι _ (h.preimage (Sol.continuous_restrict A))
    refine ⟨e,fun y => ?_⟩
    unfold f
    split
    · exact (hf y).mpr ‹_›
    · by_contra hn
      exact ‹y.restrict A ∉ S› ((hf y).mp ((mul_eq_left₀ hn).mp (he.map y)))
  obtain ⟨T,-⟩:= Projection.Pair.exists_through (A:= A) ι ∅
  obtain ⟨p,hp⟩:= localE T.P
  obtain ⟨q,hq⟩:= localE T.Q
  have eq:algebraMap T.P.B T.R p = algebraMap T.Q.B T.R q:= by
    refine ext_points ι fun y => ?_
    rw [← Sol.restrict_apply,← Sol.restrict_apply,hp,hq,twice,twice]
  obtain ⟨e,hep,heq⟩:= T.glue_funcs eq
  have he (x:Sol ι A):x e = f x:= by
    rcases pair_cover T x with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · rw [Sol.restrict_apply,hep,hp]
    · rw [Sol.restrict_apply,heq,hq]
  refine ⟨e,ext_points ι fun x => ?_,fun x => ?_⟩ <;>
    by_cases hx:x ∈ S <;> simp [he,f,hx]
theorem CurveComponents.assemblyStep [Cover.Clopen] [CurveTopo]:CurveComponents where
  cut {_} _ _ _ {A} _ _ _ {ι} x:= by
    have:= CurveTopo.loc A ι
    exact clopen_algebraic (S:= pathComponent x)
      (by rw [pathComponent_eq_connectedComponent]; exact isClopen_connectedComponent)
end Clopen
open PrimeSpectrum in
lemma connectedSpectrum_iff (R:Type*) [CommRing R] :
    ConnectedSpace (PrimeSpectrum R) ↔
      Nontrivial R ∧ ∀ e:R,IsIdempotentElem e→ e = 0 ∨ e = 1:= by
  constructor
  · intro h
    refine ⟨nonempty_iff_nontrivial.mp h.toNonempty,fun e he => ?_⟩
    rcases preconnectedSpace_iff_clopen.mp h.toPreconnectedSpace (basicOpen e)
        (PrimeSpectrum.isClopen_iff.mpr ⟨e,he,rfl⟩) with h'|h'
    · refine .inl (basicOpen_injOn_isIdempotentElem he IsIdempotentElem.zero (SetLike.ext' ?_))
      simpa using h'
    · refine .inr (basicOpen_injOn_isIdempotentElem he IsIdempotentElem.one (SetLike.ext' ?_))
      simpa using h'
  · rintro ⟨hn,h⟩
    refine { toNonempty:= nonempty_iff_nontrivial.mpr hn,
             toPreconnectedSpace:= preconnectedSpace_iff_clopen.mpr (fun S hS => ?_) }
    obtain ⟨e,he,rfl⟩:= PrimeSpectrum.isClopen_iff.mp hS
    rcases h e he with rfl|rfl <;> simp
lemma connected_spectrum_iff_sol [Cover.Clopen] [IsAlgClosed k] [SmoothCurve k A]
    (ι:k →+* ℂ) :
    ConnectedSpace (PrimeSpectrum A) ↔ ConnectedSpace (Sol ι A):= by
  rw [connectedSpectrum_iff]
  constructor
  · rintro ⟨hn,h⟩
    obtain ⟨m,hm⟩:= Ideal.exists_maximal A
    obtain ⟨x,_⟩:= Sol.exists_over_maximal ι m
    refine { toNonempty:= ⟨x⟩
             toPreconnectedSpace:= preconnectedSpace_iff_clopen.mpr (fun S hS => ?_) }
    obtain ⟨e,he,he'⟩:= clopen_algebraic hS
    rcases h e he with rfl|rfl
    · left; ext y; simp [← he' y]
    · right; ext y; simp [← he' y]
  · intro hc
    obtain ⟨x⟩:= hc.toNonempty
    refine ⟨⟨0,1,fun h => by simpa using congrArg x h⟩,fun e he => ?_⟩
    have hi (y:Sol ι A) (hy:y e ≠ 0):y e = 1:= (mul_eq_left₀ hy).mp (he.map y)
    have cl:IsClopen {y:Sol ι A | y e ≠ 0}:= by
      refine ⟨?_,isOpen_ne_fun (Sol.continuous_apply e) continuous_const⟩
      have eq (y:Sol ι A):y e ≠ 0 ↔ y e = 1:= ⟨hi y,fun h => h.symm ▸ one_ne_zero⟩
      simp_rw [eq]
      exact isClosed_eq (Sol.continuous_apply e) continuous_const
    rcases isClopen_iff.mp cl with h|h
    · refine .inl (ext_points ι fun y => ?_)
      rw [map_zero]
      simpa using Set.ext_iff.mp h y
    · refine .inr (ext_points ι fun y => ?_)
      rw [map_one]
      exact hi y ((Set.ext_iff.mp h y).mpr trivial)
open TensorProduct
lemma specialize_tensor_ne {B:Type} [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] (K:Type) [Field K] [Algebra k K] [IsAlgClosed K]
    {x y:B ⊗[k] A} (hx:x ≠ 0) (hy:y ≠ 0) :
    ∃ f:B →ₐ[k] K,Algebra.TensorProduct.map f (AlgHom.id k A) x ≠ 0 ∧
      Algebra.TensorProduct.map f (AlgHom.id k A) y ≠ 0:= by
  let b:= Module.Free.chooseBasis k A
  let β:= (b.baseChange B).repr
  have detect {z} (hz:z ≠ 0):∃ i,β z i ≠ 0:= by
    by_contra! h
    exact hz (β.injective (by rw [map_zero]; exact Finsupp.ext h))
  obtain ⟨i,hi⟩:= detect hx
  obtain ⟨j,hj⟩:= detect hy
  have:∃ p:Sol (algebraMap k K) B,p (β x i * β y j) ≠ 0:= by
    by_contra! h
    exact (mul_ne_zero hi hj) (Sol.eq_of_forall (algebraMap k K) (fun p => by rw [map_zero,h]))
  obtain ⟨p,hp⟩:= this
  let f:= Sol.equivAlgHom p
  have eq (z:B ⊗[k] A) (l) :
      f (β z l) =
        (b.baseChange K).repr (Algebra.TensorProduct.map f (AlgHom.id k A) z) l:= by
    induction z with
    | zero => simp
    | tmul => simp [β,Module.Basis.baseChange_repr_tmul]
    | add _ _ h g => simp [h,g]
  change f _ ≠ 0 at hp
  rw [map_mul,eq,eq] at hp
  exact ⟨f,fun h => hp (by simp [h]),fun h => hp (by simp [h])⟩
lemma geoConn_iff_of_isAlgClosed (K:Type) [Field K] [Algebra k K] [IsAlgClosed K] :
    GeoConn k A ↔ ConnectedSpace (PrimeSpectrum (K ⊗[k] A)):= by
  refine ⟨fun h => h K,?_⟩
  rw [connectedSpectrum_iff]
  rintro ⟨hn,h⟩ L _ _
  rw [connectedSpectrum_iff]
  have:Nontrivial A:= (Algebra.TensorProduct.includeRight:A →ₐ[k] K ⊗[k] A).toRingHom.domain_nontrivial
  refine ⟨inferInstance,?_⟩
  intro t ht
  obtain ⟨B,hB,z,hz⟩:= TensorProduct.Algebra.exists_of_fg t
  have:= B.fg_iff_finiteType.mp hB
  let j:= Algebra.TensorProduct.map B.val (AlgHom.id k A)
  have inj:Function.Injective j :=
    Module.Flat.rTensor_preserves_injective_linearMap B.val.toLinearMap Subtype.val_injective
  change j z = t at hz
  subst t
  have hz:IsIdempotentElem z:= inj (by rw [map_mul]; exact ht)
  by_contra! bad
  have h0:z ≠ 0:= fun e => bad.1 (by rw [e,map_zero])
  have h1:z - 1 ≠ 0:= sub_ne_zero.mpr fun e => bad.2 (by rw [e,map_one])
  obtain ⟨f,hf,hf'⟩:= specialize_tensor_ne K h0 h1
  rw [map_sub,map_one] at hf'
  exact (h _ (hz.map (Algebra.TensorProduct.map f (AlgHom.id k A)))).elim hf (sub_ne_zero.mp hf')
lemma GeoConn.iff_connectedSpace [IsAlgClosed k] :
    GeoConn k A ↔ ConnectedSpace (PrimeSpectrum A) :=
  (geoConn_iff_of_isAlgClosed k).trans (PrimeSpectrum.homeomorphOfRingEquiv
    (Algebra.TensorProduct.lid k A).toRingEquiv).connectedSpace_iff
theorem CurveConn.assemblyStep [Cover.Clopen]:CurveConn where
  iff_connected A _ _ _ _ σ:= by
    let:= σ.toAlgebra
    rw [geoConn_iff_of_isAlgClosed ℂ,connected_spectrum_iff_sol (RingHom.id ℂ)]
    exact Sol.tensorHomeomorph.connectedSpace_iff
end OAT.Curves
end
end
end

-- Curves.Paths.Spread
section
section
noncomputable section
namespace OAT
open Function Set
open scoped TensorProduct
namespace IsChange
section
variable (A B:Type) [CommRing A] [CommRing B] [Algebra A B]
theorem spread [Algebra.FinitePresentation A B] {s:Set B} (hs:s.Finite) :
    ∃ (t:Set A) (g:Set B),t.Finite ∧ g.Finite ∧
      ∀ {A₀:Type} [CommRing A₀] (f:A₀ →+* A),t ⊆ range f →
        ∃ (B₀:Type) (_:CommRing B₀) (_:Algebra A₀ B₀) (h:B₀ →+* B),
          Algebra.FinitePresentation A₀ B₀ ∧ IsChange f h ∧ s ⊆ range h ∧
          h.range = Subring.closure (g ∪ range ((algebraMap A B).comp f)):= by
  let P:= Algebra.Presentation.ofFinitePresentation A B
  let t:= P.coeffs ∪ ⋃ b ∈ s,((P.σ b).coeffs:Set A)
  refine ⟨t,range P.val,P.finite_coeffs.union (hs.biUnion fun _ _ => Finset.finite_toSet _),
    finite_range _,?_⟩
  intro A₀ _ f hf
  let:= f.toAlgebra
  let:= ((algebraMap A B).comp f).toAlgebra
  have:IsScalarTower A₀ A B:= .of_algebraMap_eq fun _ => rfl
  have:P.HasCoeffs A₀:= ⟨fun _ ha => hf (Or.inl ha)⟩
  let B₀:= P.ModelOfHasCoeffs A₀
  let e:A ⊗[A₀] B₀ ≃ₐ[A] B:= P.tensorModelOfHasCoeffsEquiv A₀
  let h:B₀ →+* B:= e.toAlgHom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  have hh:IsChange f h:= of_tensorEquiv e (fun _ => rfl)
  have mk (q:MvPolynomial _ A₀):h (Ideal.Quotient.mk _ q) = MvPolynomial.aeval P.val q:= by
    simpa only [map_one,one_mul] using! P.tensorModelOfHasCoeffsEquiv_tmul A₀ 1 q
  refine ⟨B₀,_,_,h,inferInstance,hh,?_,?_⟩
  · intro b hb
    have:P.σ b ∈ range (MvPolynomial.map (algebraMap A₀ A)) :=
      MvPolynomial.mem_range_map_iff_coeffs_subset.mpr fun _ ha =>
        hf (Or.inr (mem_biUnion hb ha))
    obtain ⟨q,hq⟩:= this
    exact ⟨Ideal.Quotient.mk _ q,by
      rw [mk,← MvPolynomial.aeval_map_algebraMap A,hq,P.aeval_val_σ]⟩
  · apply le_antisymm
    · rintro _ ⟨b,rfl⟩
      obtain ⟨q,rfl⟩:= Ideal.Quotient.mk_surjective b
      rw [mk]
      induction q using MvPolynomial.induction_on with
      | C a =>
        rw [MvPolynomial.aeval_C]
        exact Subring.subset_closure (Or.inr ⟨a,rfl⟩)
      | add _ _ hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X _ i hp =>
        rw [map_mul,MvPolynomial.aeval_X]
        exact mul_mem hp (Subring.subset_closure (Or.inl ⟨i,rfl⟩))
    · apply Subring.closure_le.mpr
      rintro _ (⟨i,rfl⟩ | ⟨r,rfl⟩)
      · exact ⟨Ideal.Quotient.mk _ (MvPolynomial.X i),by rw [mk,MvPolynomial.aeval_X]⟩
      · exact ⟨_,hh.commutes r⟩
end
section
variable {R S A B:Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra S B]
theorem transpose [Algebra R S] [Algebra A B]
    (h:IsChange (algebraMap R S) (algebraMap A B)) :
    IsChange (algebraMap R A) (algebraMap S B):= by
  refine ⟨fun _ => (h.commutes _).symm,fun g => ⟨?_,?_⟩⟩
  · intro x y e
    have:x.toRingHom = y.toRingHom:= h.hom_ext (DFunLike.congr_fun e)
      (fun _ => (x.commutes _).trans (y.commutes _).symm)
    have:= DFunLike.congr_fun this
    exact Sol.ext this
  · intro x
    have k:= fun r => (x.commutes' r).symm
    exact ⟨⟨h.lift x.toRingHom g k,h.lift_apply _ _ _⟩,Sol.ext (h.lift_algebraMap _ _ _)⟩
variable {σ:R →+* S} {f:A →+* B} (h:IsChange σ f)
include h
theorem finite_down (hs:σ.FaithfullyFlat) [Module.Finite S B]:Module.Finite R A:= by
  let:= σ.toAlgebra
  have:Module.FaithfullyFlat R S:= RingHom.faithfullyFlat_algebraMap_iff.mp hs
  change IsChange (algebraMap R S) f at h
  have:Module.Finite S (S ⊗[R] A):= .equiv h.tensorEquiv.symm.toLinearEquiv
  exact .of_finite_tensorProduct_of_faithfullyFlat S
theorem etale_down (hs:σ.FaithfullyFlat) [Algebra.Etale S B]:Algebra.Etale R A:= by
  let:= σ.toAlgebra
  have:Module.FaithfullyFlat R S:= RingHom.faithfullyFlat_algebraMap_iff.mp hs
  change IsChange (algebraMap R S) f at h
  have:Algebra.Etale S (S ⊗[R] A):= .of_equiv h.tensorEquiv.symm
  exact .of_etale_tensorProduct_of_faithfullyFlat S
theorem faithfullyFlat (hs:σ.FaithfullyFlat):f.FaithfullyFlat:= by
  let:= σ.toAlgebra
  let:= f.toAlgebra
  have:Module.FaithfullyFlat R S:= RingHom.faithfullyFlat_algebraMap_iff.mp hs
  change IsChange (algebraMap R S) (algebraMap A B) at h
  exact RingHom.faithfullyFlat_algebraMap_iff.mpr
    (.of_linearEquiv _ _ h.transpose.tensorEquiv.symm.toLinearEquiv)
end
theorem field_faithfullyFlat {k K:Type} [Field k] [Field K] (σ:k →+* K) :
    σ.FaithfullyFlat:= by
  let:= σ.toAlgebra
  exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
section
variable {R S T A B C:Type} [CommRing R] [CommRing S] [CommRing T]
  [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra S B] [Algebra T C]
  {σ:R →+* S} {τ:S →+* T} {f:A →+* B} {p:A →+* C}
theorem cancel {g:B →+* C} (hf:IsChange σ f)
    (hp:IsChange (τ.comp σ) (g.comp f))
    (h:∀ s,g (algebraMap S B s) = algebraMap T C (τ s)):IsChange τ g:= by
  refine ⟨h,fun k => ?_⟩
  exact ((hf.bijective (k.comp τ)).of_comp_iff' _).mp (hp.bijective k)
theorem factor (hf:IsChange σ f) (hp:IsChange (τ.comp σ) p) :
    ∃ g:B →+* C,IsChange τ g ∧ ∀ a,g (f a) = p a:= by
  let g:= hf.lift ((algebraMap T C).comp τ) p hp.commutes
  have e (a):g (f a) = p a:= hf.lift_apply ..
  have:g.comp f = p:= DFunLike.ext _ _ e
  exact ⟨g,hf.cancel (by rw [this]; exact hp) (hf.lift_algebraMap _ _ _),e⟩
theorem finite_control (hf:IsChange σ f) {s:Set B} (hs:s.Finite) :
    ∃ t:Set S,t.Finite ∧ ∀ d:Subring B,(∀ a,f a ∈ d) →
      (∀ r ∈ t,algebraMap S B r ∈ d)→ s ⊆ d:= by
  have (b:B):∃ t:Set S,t.Finite ∧ ∀ d:Subring B,(∀ a,f a ∈ d) →
      (∀ r ∈ t,algebraMap S B r ∈ d)→ b ∈ d:= by
    induction b using hf.induction with
    | smul r a =>
      exact ⟨{r},finite_singleton _,fun d ha hr => by
        rw [Algebra.smul_def]; exact d.mul_mem (hr _ rfl) (ha a)⟩
    | add _ _ h k =>
      obtain ⟨t,ht,h⟩:= h
      obtain ⟨u,hu,k⟩:= k
      exact ⟨t ∪ u,ht.union hu,fun d ha hr =>
        d.add_mem (h d ha (fun _ hr' => hr _ (Or.inl hr')))
          (k d ha (fun _ hr' => hr _ (Or.inr hr')))⟩
  choose t ht h using this
  exact ⟨_,hs.biUnion (fun b _ => ht b),fun d ha hr b hb =>
    h b d ha (fun _ h => hr _ (mem_biUnion hb h))⟩
end
end IsChange
namespace Curves
variable {k K A A':Type} [Field k] [Field K]
  [CommRing A] [CommRing A'] [Algebra k A] [Algebra K A']
namespace FinEt
theorem spread (B:FinEt K A') {s:Set B} (hs:s.Finite) :
    ∃ (t:Set A') (g:Set B),t.Finite ∧ g.Finite ∧
      ∀ {k A:Type} [Field k] [CommRing A] [Algebra k A] {σ:k →+* K} {f:A →+* A'},
        IsChange σ f→ t ⊆ range f →
        ∃ (D:FinEt k A) (p:D →+* B),IsChange f p ∧ s ⊆ range p ∧
          p.range = Subring.closure (g ∪ range ((algebraMap A' B).comp f)):= by
  obtain ⟨t,g,ht,hg,h⟩:= IsChange.spread A' B hs
  refine ⟨_,_,ht,hg,?_⟩
  intro k A _ _ _ σ f hf he
  obtain ⟨D,_,_,p,-,hp,hp₁,hp₂⟩:= h f he
  have hff:= hf.faithfullyFlat (IsChange.field_faithfullyFlat σ)
  have:= hp.finite_down hff
  have:= hp.etale_down hff
  exact ⟨of k A D,p,hp,hp₁,hp₂⟩
variable [Algebra k K] [Algebra.IsAlgebraic k K]
  {f:A →+* A'}
theorem spread_finite (hf:IsChange (algebraMap k K) f) (B:FinEt K A')
    {s:Set B} (hs:s.Finite) :
    ∃ (E:IntermediateField k K) (_:FiniteDimensional k E)
      (A₀:Type) (_:CommRing A₀) (_:Algebra E A₀)
      (i:A →+* A₀) (j:A₀ →+* A') (D:FinEt E A₀) (p:D →+* B),
      j.comp i = f ∧ IsChange (algebraMap k E) i ∧
      IsChange (algebraMap E K) j ∧ IsChange j p ∧ s ⊆ range p:= by
  obtain ⟨t,_,ht,-,h⟩:= B.spread hs
  obtain ⟨u,hu,h'⟩:= hf.finite_control ht
  let E:= IntermediateField.adjoin k u
  have:Finite u:= hu
  have hE:FiniteDimensional k E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hi:= IsChange.tensor k E A
  obtain ⟨j,hj,e⟩:= hi.factor (τ:= algebraMap E K) (p:= f) (by
    rw [← IsScalarTower.algebraMap_eq]; exact hf)
  obtain ⟨D,p,hp,e',-⟩:= h hj (h' j.range
    (fun a => ⟨_,e a⟩) (fun _ r => ⟨_,hj.commutes ⟨_,IntermediateField.subset_adjoin _ _ r⟩⟩))
  exact ⟨_,hE,_,_,_,_,j,D,p,DFunLike.ext _ _ e,hi,hj,hp,e'⟩
theorem cofinal [CharZero k] (hf:IsChange (algebraMap k K) f) (B:FinEt K A') :
    ∃ (D:FinEt k A) (p:D →+* B),
      (∀ a,p (algebraMap A D a) = algebraMap A' B (f a)) ∧
      ∀ {R:Type} [CommRing R] {x:A' →+* R} {u v:Sol x B},
        (∀ d,u (p d) = v (p d))→ u = v:= by
  obtain ⟨E,_,A₀,_,_,i,j,D,p,e,hi,-,hp,-⟩:= spread_finite hf B finite_empty
  let:= i.toAlgebra
  let:= ((algebraMap A₀ D).comp i).toAlgebra
  have:IsScalarTower A A₀ D:= .of_algebraMap_eq fun _ => rfl
  change IsChange _ (algebraMap A A₀) at hi
  have h:= hi.transpose
  have:Algebra.Etale k E:= Cover.finite_etale_extension
  have:= h.etale
  have:= h.finite
  have:= Algebra.Etale.comp A A₀ D
  have:Module.Finite A D:= .trans A₀ D
  exact ⟨of k A D,p,fun a => by rw [← e]; exact hp.commutes (i a),hp.sol_ext⟩
theorem cofinal_tr [CharZero k] (hf:IsChange (algebraMap k K) f)
    {ι:k →+* ℂ} {ι':K →+* ℂ} (g:C(Sol ι' A',Sol ι A))
    (hg:∀ x a,g x a = x (f a)) {x y:Sol ι' A'} {p q:ProPath x y}
    (h:∀ (D:FinEt k A) (v:D.Fiber (g x)),
      D.tr (p.map g) v = D.tr (q.map g) v)
    (B:FinEt K A') (u:B.Fiber x) :
    B.tr p u = B.tr q u:= by
  obtain ⟨D,m,hm,e⟩:= cofinal hf B
  let v:D.Fiber (g x):= ⟨u.toRingHom.comp m,fun a => by simp [hm,hg]⟩
  apply e
  intro d
  rw [← B.tr_natural D g f hg m hm p u v (fun _ => rfl),
    ← B.tr_natural D g f hg m hm q u v (fun _ => rfl),h]
end FinEt
namespace Line
open Polynomial
variable (L:Line K)
theorem exists_change {σ:k →+* K} (h:(L.d.coeffs:Set K) ⊆ range σ) :
    ∃ L₀:Line k,Change σ L₀ L:= by
  obtain ⟨d,hd⟩:= (mem_lifts _).mp ((lifts_iff_coeffs_subset_range _).mpr h)
  exact ⟨⟨d,by rintro rfl; exact L.ne (by rw [← hd,Polynomial.map_zero])⟩,⟨hd.symm⟩⟩
theorem spread_range {s:Set L.R} (hs:s.Finite) :
    ∃ t:Set K,t.Finite ∧ ∀ {k:Type} [Field k] {σ:k →+* K} {L₀:Line k},
      t ⊆ range σ→ ∀ h:Change σ L₀ L,s ⊆ range h.hom:= by
  choose n f e using (IsLocalization.Away.surj L.d (S:= L.R))
  refine ⟨_,hs.biUnion (fun x _ => (f x).coeffs.finite_toSet),?_⟩
  intro k _ σ L₀ ht h x hx
  obtain ⟨g,hg⟩:= (mem_lifts (f x)).mp ((lifts_iff_coeffs_subset_range _).mpr
    (fun _ h => ht (mem_biUnion hx h)))
  obtain ⟨y,hy⟩:= (L₀.d_unit.pow (n x)).dvd (a:= algebraMap _ L₀.R g)
  refine ⟨y,(L.d_unit.pow (n x)).mul_right_cancel ?_⟩
  rw [e,← hg,← h.hom_poly,hy,map_mul,map_pow,h.hom_poly,← h.d,mul_comm]
theorem eval_mem_range {L₀:Line k} {σ:k →+* K} (p:Sol σ L₀.R)
    (ht:p L₀.t ∈ range σ) (a:L₀.R):p a ∈ range σ:= by
  obtain ⟨t,ht⟩:= ht
  have h:= L₀.eval_isUnit p
  rw [← ht,eval₂_at_apply] at h
  let q:= L₀.eval (RingHom.id k) t
    (show IsUnit (Polynomial.eval t L₀.d) from isUnit_iff_ne_zero.mpr (fun e =>
      h.ne_zero (by rw [e,map_zero])))
  have hq:q L₀.t = t:= L₀.eval_t _ _ _
  have:p = q.extend σ:= L₀.sol_ext (by rw [Sol.extend_apply,hq,ht])
  exact ⟨q a,by rw [this]; rfl⟩
end Line
theorem exists_extend_of_mem_range {σ:k →+* K} (p:Sol σ A) (h:∀ a,p a ∈ range σ) :
    ∃ q:Sol (.id k) A,∀ a,σ (q a) = p a:= by
  choose q hq using h
  exact ⟨⟨{ toFun:= q
            map_zero':= σ.injective (by simp [hq])
            map_one':= σ.injective (by simp [hq])
            map_add':= fun _ _ => σ.injective (by simp [hq])
            map_mul':= fun _ _ => σ.injective (by simp [hq]) },
          fun _ => σ.injective ((hq _).trans (p.commutes _))⟩,hq⟩
namespace Cover
variable {L:Line K}
theorem spread_fixed (B:Cover L) {s:Set B} (hs:s.Finite)
    {t:Set (B.Pt (.id K))} (ht:t.Finite) :
    ∃ u:Set K,u.Finite ∧
      ∀ {k:Type} [Field k] {σ:k →+* K} {M:Line k},
        Line.Change σ M L→ u ⊆ range σ →
        ∃ (D:Cover M) (e:Change σ D B),
          s ⊆ range e ∧ ∀ p ∈ t,∃ q:D.Pt (.id k),∀ d,σ (q d) = p (e d):= by
  let F:FinEt K L.R:= { carrier:= B }
  obtain ⟨w,g,hw,hg,H⟩:= F.spread hs
  obtain ⟨v,hv,vh⟩:= L.spread_range hw
  refine ⟨_,hv.union (ht.biUnion fun p _ => (hg.image p).insert (B.z p)),?_⟩
  intro k _ σ M hm hr
  obtain ⟨G,f,hf,hfs,r⟩:= H hm.isChange (vh (subset_union_left.trans hr) hm)
  let D:= ofRing M G
  let e:Change σ D B:= ⟨f,hm,hf⟩
  refine ⟨D,e,hfs,?_⟩
  intro p hp
  have hp':insert (B.z p) (p '' g) ⊆ range σ :=
    fun _ h => hr (Or.inr (mem_biUnion hp h))
  apply exists_extend_of_mem_range (A:= D) (e.pt _ p)
  suffices f.range ≤ σ.range.comap p.toRingHom from fun a => this ⟨a,rfl⟩
  rw [r]
  apply Subring.closure_le.mpr
  rintro x (hx|⟨a,rfl⟩)
  · exact hp' (Or.inr ⟨_,hx,rfl⟩)
  · let q:Sol σ M.R:= hm.isChange.sol (.id K) (p.comp (IsScalarTower.toAlgHom K L.R B))
    change q a ∈ range σ
    apply Line.eval_mem_range q
    change p (algebraMap L.R B (hm.hom M.t)) ∈ range σ
    rw [hm.hom_t]
    exact hp' (mem_insert _ _)
theorem spread (B:Cover L) {s:Set B} (hs:s.Finite)
    {t:Set (B.Pt (.id K))} (ht:t.Finite) :
    ∃ u:Set K,u.Finite ∧
      ∀ {k:Type} [Field k] (σ:k →+* K),u ⊆ range σ →
        ∃ (M:Line k) (D:Cover M) (e:Change σ D B),
          s ⊆ range e ∧ ∀ p ∈ t,∃ q:D.Pt (.id k),∀ d,σ (q d) = p (e d):= by
  obtain ⟨v,hv,h⟩:= B.spread_fixed hs ht
  refine ⟨_,L.d.coeffs.finite_toSet.union hv,fun σ hσ => ?_⟩
  obtain ⟨M,hm⟩:= L.exists_change (subset_union_left.trans hσ)
  exact ⟨M,h hm (subset_union_right.trans hσ)⟩
open Filter Topology
theorem spread_qbar {ι:Type*} [Finite ι] {M:ι→ Line qbar} (B:∀ i,Cover (M i))
    {s:∀ i,Set (B i)} (hs:∀ i,(s i).Finite)
    {t:∀ i,Set ((B i).Pt (.id qbar))} (ht:∀ i,(t i).Finite)
    {v:Set qbar} (hv:v.Finite) (K₀:IntermediateField ℚ ℂ) [NumberField K₀] :
    ∃ (K:IntermediateField ℚ ℂ) (_:NumberField K),IsGalois ℚ K ∧ K₀ ≤ K ∧
      v ⊆ range (inclQbar K) ∧
      ∀ i,∃ (L:Line K) (D:Cover L) (e:Change (inclQbar K).toRingHom D (B i)),
        s i ⊆ range e ∧ ∀ p ∈ t i,∃ q:D.Pt (.id K),∀ d,inclQbar K (q d) = p (e d):= by
  choose u hu d using fun i => (B i).spread (hs i) (ht i)
  let w:= v ∪ ⋃ i,u i
  have hw:w.Finite:= hv.union (finite_iUnion hu)
  have hs:{g:GQ | ∀ x ∈ w,g x = x} ∈ 𝓝 1 :=
    (eventually_all_finite hw).mpr fun _ _ =>
      eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic _) 1
  obtain ⟨K,hK,hg,hk,h⟩:= exists_galois_GK_subset K₀ hs
  have e:w ⊆ range (inclQbar K) :=
    fun x hx => ⟨⟨(x:ℂ),(forall_GK_apply_eq_iff K).mp (fun _ g => h g x hx)⟩,rfl⟩
  exact ⟨K,hK,hg,hk,subset_union_left.trans e,fun i =>
    d i (inclQbar K).toRingHom (fun _ hx => e (Or.inr (mem_iUnion.mpr ⟨i,hx⟩)))⟩
end Cover
end Curves
end OAT
end
end
end


namespace OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1

def H1 : Prop :=
  OAT.Curves.CurveTopo ∧
  OAT.Curves.CurveConn ∧
  OAT.Curves.FreeCover ∧
  OAT.Curves.FreeCurve ∧
  OAT.Curves.Perfect ∧
  OAT.Curves.CurveComponents ∧
  OAT.Curves.IteratedComparison ∧
  OAT.Curves.ProGalois

def H2 : Prop :=
  OAT.Curves.CurveTopo →
  OAT.Curves.CurveConn →
  OAT.Curves.FreeCover →
  OAT.Curves.FreeCurve →
  OAT.Curves.Perfect →
  OAT.Curves.CurveComponents →
  OAT.Curves.IteratedComparison →
  OAT.Curves.ProGalois →
  OAT.Curves.Cover.WindowKit →
  OAT.Curves.Cover.HasTransferQual →
  OAT.Curves.Continuation.ContinuationClaim →
  OAT.CurvePeriods.ArcPrimitivesGenerate

theorem main : H1 → H2 → OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  rintro ⟨a,b,c,d,e,f,g,h⟩ k
  exact k a b c d e f g h

end OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
