import OMAReductions.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1

/-!
OpenAI, openai/math (Apache-2.0)
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
部分 Lean 移植来自 laurilehtinen，https://github.com/lefttosolve2/open-math-agents/pull/383012
本文按依赖裁剪、重组并修改证明，缩写原命名空间 OAI.NumberTheory.Transcendence 为 OAT。
-/

-- Geo.TopSite.Basic
section
section
noncomputable section
namespace OAT
open CategoryTheory TopologicalSpace
public abbrev TopSite (X:Type) [TopologicalSpace X]:Site where
  Obj:= Opens X
  pt:= X
  ptOver U x:= PLift (x ∈ U)
  map f _ hx:= ⟨f.le hx.down⟩
  map_id _ _:= rfl
  map_comp _ _ _ _:= rfl
  inhabited _:= ⟨⊤,⟨⟨trivial⟩⟩⟩
  refine_pair {_ U V} h k :=
    ⟨U ⊓ V,⟨h.down,k.down⟩,inf_le_left.hom,inf_le_right.hom,rfl,rfl⟩
  refine_eq _ _ _ h _:= ⟨_,h,𝟙 _,rfl,rfl⟩
variable {X Y:Type} [TopologicalSpace X] [TopologicalSpace Y]
public abbrev TopSite.map (f:C(X,Y)):Geom (TopSite X) (TopSite Y) where
  pt:= f
  overS U :=
    { Good:= fun _ => True
      res:= fun _ _ _ => trivial
      locality:= fun _ => trivial
      exists_good:= fun h => ⟨Opens.comap f U,h,fun _ h' => h',trivial,rfl⟩
      local_eq:= fun _ _ _ h _ => ⟨_,h,𝟙 _,rfl,fun _ _ => Subsingleton.elim _ _⟩ }
  map _ _ _ _:= trivial
@[simp]
theorem TopSite.map_pt (f:C(X,Y)):(TopSite.map f).pt = (f:X→ Y):= rfl
section
variable {S:Site}
theorem TopSite.over_good (f:Geom S (TopSite X)) (U:Opens X) {V:S.Obj}
    (s:S.Fam (fun x => (TopSite X).ptOver U (f x)) V):(f.overS U).Good s:= by
  refine (f.overS U).locality fun x hx => ?_
  obtain ⟨W,y,t,ht,-⟩:= (f.overS U).exists_good (s x hx)
  obtain ⟨Z,z,i,j,hi,-⟩:= S.refine_pair hx y
  refine ⟨Z,z,i,hi,?_⟩
  have:(fun p hp => s p (S.map i p hp)) = (fun p hp => t p (S.map j p hp)) :=
    Subsingleton.elim _ _
  rw [this]
  exact (f.overS U).res j ht
theorem TopSite.geom_ext {f g:Geom S (TopSite X)} (h:∀ x,f x = g x):f = g:= by
  have hf:= TopSite.over_good f
  have hg:= TopSite.over_good g
  rcases f with ⟨p,a,_⟩
  rcases g with ⟨q,b,_⟩
  obtain rfl:p = q:= funext h
  suffices a = b by subst b; rfl
  funext U
  have hU:@(a U).Good = @(b U).Good:= by
    funext V s
    exact propext ⟨fun _ => hg U s,fun _ => hf U s⟩
  revert hU
  cases a U
  cases b U
  exact (Sheets.mk.injEq ..).mpr
end
theorem Geom.continuous (f:Geom (TopSite X) (TopSite Y)):Continuous f:= by
  refine continuous_def.mpr fun U hU => isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  obtain ⟨V,y,t,-⟩:= (f.overS ⟨U,hU⟩).exists_good (p:= x) ⟨hx⟩
  exact ⟨V,fun _ hy => (t _ ⟨hy⟩).down,V.isOpen,y.down⟩
theorem TopSite.map_bijective :
    Function.Bijective (TopSite.map:C(X,Y)→ Geom _ _) :=
  ⟨fun _ _ h => ContinuousMap.coe_injective (congrArg Geom.pt h),
    fun g => ⟨⟨g,g.continuous⟩,geom_ext (fun _ => rfl)⟩⟩
end OAT
end
end
end

-- Geo.TopSite.Reg
section
section
noncomputable section
namespace OAT
open CategoryTheory TopologicalSpace Filter Topology
variable {X:Type} [TopologicalSpace X]
variable {A:X→ Type*} {B:X→ Type*} {D:X→ Type*}
public abbrev TopSheets (A:X→ Type*):= Sheets (S:= TopSite X) A
theorem TopSite.exists_open_forall {p:X→ Prop} {x:X} (hp:∀ᶠ y in 𝓝 x,p y) :
    ∃ U:Opens X,x ∈ U ∧ ∀ y ∈ U,p y:= by
  obtain ⟨V,hV,ho,hx⟩:= mem_nhds_iff.mp hp
  exact ⟨⟨V,ho⟩,hx,fun _ hy => hV hy⟩
theorem TopSite.eventually_mem {x:X} {U:Opens X} (hx:x ∈ U) :
    ∀ᶠ y in 𝓝 x,y ∈ U:= U.isOpen.mem_nhds hx
theorem TopSite.exists_extend [∀ x,Nonempty (A x)] {U:Opens X}
    (s:(TopSite X).Fam A U) :
    ∃ t:∀ x,A x,∀ x h,t x = s x h:= by
  classical
  refine ⟨fun x => if h:x ∈ U then s x ⟨h⟩ else Classical.ofNonempty,fun x h => ?_⟩
  exact dif_pos h.down
namespace Sheets
public def RegAt (a:TopSheets A) (x:X) (s:∀ y,A y):Prop :=
  ∃ U:Opens X,x ∈ U ∧ a.Good (U:= U) (fun y _ => s y)
public def RegOn (a:TopSheets A) (W:Set X) (s:∀ y,A y):Prop :=
  ∀ ⦃x⦄,x ∈ W→ a.RegAt x s
variable {a:TopSheets A} {b:TopSheets B} {d:TopSheets D}
variable {x:X} {U V:Opens X} {W W':Set X}
variable {s t:∀ y,A y}
theorem Good.regOn (h:a.Good (U:= U) (fun y _ => s y)):a.RegOn U s :=
  fun _ hx => ⟨U,hx,h⟩
theorem RegOn.good (h:a.RegOn U s):a.Good (U:= U) (fun y _ => s y):= by
  refine a.locality fun p hp => ?_
  obtain ⟨V,hx,hV⟩:= h hp.down
  exact ⟨U ⊓ V,⟨hp.down,hx⟩,inf_le_left.hom,rfl,a.res inf_le_right.hom hV⟩
theorem regOn_iff_good :
    a.RegOn U s ↔ a.Good (U:= U) (fun y _ => s y) :=
  ⟨RegOn.good,Good.regOn⟩
theorem RegAt.exists_regOn (h:a.RegAt x s) :
    ∃ U:Opens X,x ∈ U ∧ a.RegOn U s :=
  let ⟨U,hx,hU⟩:= h
  ⟨U,hx,hU.regOn⟩
theorem RegAt.eventually (h:a.RegAt x s):∀ᶠ y in 𝓝 x,a.RegAt y s :=
  let ⟨_,hx,hU⟩:= h.exists_regOn
  (TopSite.eventually_mem hx).mono fun _ hy => hU hy
theorem isOpen_regAt:IsOpen {x | a.RegAt x s} :=
  isOpen_iff_mem_nhds.mpr fun _ hx => RegAt.eventually hx
theorem RegOn.mono (h:a.RegOn W s) (hsub:W' ⊆ W):a.RegOn W' s :=
  fun _ hx => h (hsub hx)
theorem RegAt.congr (h:a.RegAt x s) (hst:∀ᶠ y in 𝓝 x,s y = t y) :
    a.RegAt x t:= by
  obtain ⟨U,hx,hU⟩:= TopSite.exists_open_forall (h.eventually.and hst)
  have hs:a.RegOn U s:= fun _ hy => (hU _ hy).1
  refine ⟨U,hx,?_⟩
  have he:(fun y (_:PLift (y ∈ U)) => s y) = (fun y _ => t y) :=
    funext fun y => funext fun hy => (hU y hy.down).2
  rw [← he]
  exact hs.good
theorem RegOn.congr (h:a.RegOn W s) (ho:IsOpen W) (hst:∀ y ∈ W,s y = t y) :
    a.RegOn W t :=
  fun x hx => (h hx).congr ((show ∀ᶠ y in 𝓝 x,y ∈ W from ho.mem_nhds hx).mono hst)
theorem RegAt.eventuallyEq (hs:a.RegAt x s) (ht:a.RegAt x t)
    (he:s x = t x):∀ᶠ y in 𝓝 x,s y = t y:= by
  obtain ⟨U,hx,hU⟩:= TopSite.exists_open_forall (hs.eventually.and ht.eventually)
  have hus:a.RegOn U s:= fun _ hy => (hU _ hy).1
  have hut:a.RegOn U t:= fun _ hy => (hU _ hy).2
  obtain ⟨V,hy,_,-,hV⟩:= a.local_eq hus.good hut.good ⟨hx⟩ he
  exact (TopSite.eventually_mem hy.down).mono fun _ hz => hV _ ⟨hz⟩
theorem Good.exists_extend [∀ x,Nonempty (A x)] {r:(TopSite X).Fam A U} (hr:a.Good r) :
    ∃ s,a.RegOn U s ∧ ∀ y h,s y = r y h:= by
  obtain ⟨s,he⟩:= TopSite.exists_extend r
  refine ⟨s,regOn_iff_good.mpr ?_,he⟩
  have:(fun y _ => s y) = r:= funext fun y => funext (he y)
  rw [this]
  exact hr
theorem exists_regAt [∀ x,Nonempty (A x)] (a:TopSheets A) (v:A x) :
    ∃ s,a.RegAt x s ∧ s x = v:= by
  obtain ⟨U,hx,r,hr,he⟩:= a.exists_good v
  obtain ⟨s,hs,hs'⟩:= hr.exists_extend
  exact ⟨s,hs hx.down,(hs' x hx).trans he⟩
theorem Global.regAt (h:a.Global s) (x:X):a.RegAt x s:= ⟨⊤,trivial,h ⊤⟩
theorem Global.regOn (h:a.Global s) (W:Set X):a.RegOn W s:= fun x _ => h.regAt x
theorem global_of_regAt (h:∀ x,a.RegAt x s):a.Global s :=
  fun _ => regOn_iff_good.mp (fun x _ => h x)
theorem global_iff_regAt:a.Global s ↔ ∀ x,a.RegAt x s :=
  ⟨fun h => h.regAt,global_of_regAt⟩
@[simp] theorem regOn_univ:a.RegOn Set.univ s ↔ a.Global s :=
  ⟨fun h => global_of_regAt (fun _ => h (Set.mem_univ _)),fun h => h.regOn _⟩
section
variable {f:∀ x,A x→ B x} {g:∀ x,A x→ B x→ D x} {r:∀ x,B x}
theorem Map.regAt (hf:a.Map b f) (hs:a.RegAt x s) :
    b.RegAt x (fun y => f y (s y)) :=
  let ⟨U,hx,hU⟩:= hs
  ⟨U,hx,hf hU⟩
theorem Map.regOn (hf:a.Map b f) (hs:a.RegOn W s) :
    b.RegOn W (fun y => f y (s y)) :=
  fun _ hx => hf.regAt (hs hx)
theorem Map₂.regAt (hg:a.Map₂ b d g) (hs:a.RegAt x s) (hr:b.RegAt x r) :
    d.RegAt x (fun y => g y (s y) (r y)):= by
  obtain ⟨U,hx,hU⟩:= TopSite.exists_open_forall (hs.eventually.and hr.eventually)
  have hus:a.RegOn U s:= fun _ hy => (hU _ hy).1
  have hur:b.RegOn U r:= fun _ hy => (hU _ hy).2
  exact ⟨U,hx,hg hus.good hur.good⟩
theorem Map₂.regOn (hg:a.Map₂ b d g) (hs:a.RegOn W s) (hr:b.RegOn W r) :
    d.RegOn W (fun y => g y (s y) (r y)) :=
  fun _ hx => hg.regAt (hs hx) (hr hx)
theorem Hom.regAt (F:a.Hom b) (hs:a.RegAt x s):b.RegAt x (fun y => F y (s y)) :=
  F.map.regAt hs
theorem Hom.regOn (F:a.Hom b) (hs:a.RegOn W s):b.RegOn W (fun y => F y (s y)) :=
  F.map.regOn hs
variable [∀ x,Nonempty (A x)]
theorem map_of_regAt (h:∀ x s,a.RegAt x s→ b.RegAt x (fun y => f y (s y))) :
    a.Map b f:= by
  intro V s hs
  obtain ⟨s',hs',he⟩:= hs.exists_extend
  have he':(fun y _ => s' y) = s:= funext fun y => funext (he y)
  rw [← he']
  exact RegOn.good fun y hy => h y s' (hs' hy)
theorem map_iff_regAt :
    a.Map b f ↔ ∀ x s,a.RegAt x s→ b.RegAt x (fun y => f y (s y)) :=
  ⟨fun hf _ _ => hf.regAt,map_of_regAt⟩
theorem eq_of_regAt {a':TopSheets A}
    (h:∀ x s,a.RegAt x s ↔ a'.RegAt x s):a = a':= by
  have h1:a.Map a' (fun _ x => x):= map_of_regAt fun x s => (h x s).mp
  have h2:a'.Map a (fun _ x => x):= map_of_regAt fun x s => (h x s).mpr
  have:@a.Good = @a'.Good :=
    funext fun _ => funext fun _ => propext ⟨fun hs => h1 hs,fun hs => h2 hs⟩
  cases a; cases a'; exact (Sheets.mk.injEq ..).mpr this
variable [∀ x,Nonempty (B x)]
theorem map₂_of_regAt
    (h:∀ x s r,a.RegAt x s→ b.RegAt x r→ d.RegAt x (fun y => g y (s y) (r y))) :
    a.Map₂ b d g:= by
  intro V s r hs hr
  obtain ⟨s',hs',hse⟩:= hs.exists_extend
  obtain ⟨r',hr',hre⟩:= hr.exists_extend
  have hse':(fun y _ => s' y) = s:= funext fun y => funext (hse y)
  have hre':(fun y _ => r' y) = r:= funext fun y => funext (hre y)
  rw [← hse',← hre']
  exact RegOn.good fun y hy => h y s' r' (hs' hy) (hr' hy)
theorem map₂_iff_regAt :
    a.Map₂ b d g ↔
      ∀ x s r,a.RegAt x s→ b.RegAt x r→ d.RegAt x (fun y => g y (s y) (r y)) :=
  ⟨fun hg _ _ _ => hg.regAt,map₂_of_regAt⟩
end
section Additive
variable [∀ x,AddCommGroup (A x)] [a.Additive]
theorem regAt_zero (a:TopSheets A) [a.Additive] (x:X):a.RegAt x 0 :=
  (Sheets.Additive.zero (a:= a)).regAt x
theorem regOn_zero (a:TopSheets A) [a.Additive] (W:Set X):a.RegOn W 0 :=
  (Sheets.Additive.zero (a:= a)).regOn W
theorem RegAt.add (hs:a.RegAt x s) (ht:a.RegAt x t):a.RegAt x (s + t) :=
  (Sheets.Additive.add (a:= a)).regAt hs ht
theorem RegAt.neg (hs:a.RegAt x s):a.RegAt x (-s) :=
  (Sheets.Additive.neg (a:= a)).regAt hs
theorem RegAt.sub (hs:a.RegAt x s) (ht:a.RegAt x t):a.RegAt x (s - t):= by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg
public def regAtAddSubgroup (a:TopSheets A) [a.Additive] (x:X) :
    AddSubgroup (∀ x,A x) where
  carrier:= {s | a.RegAt x s}
  add_mem':= RegAt.add
  zero_mem':= a.regAt_zero x
  neg_mem':= RegAt.neg
theorem RegAt.nsmul (hs:a.RegAt x s) (n:ℕ):a.RegAt x (n • s) :=
  (a.regAtAddSubgroup x).nsmul_mem hs n
theorem RegAt.zsmul (hs:a.RegAt x s) (n:ℤ):a.RegAt x (n • s) :=
  (a.regAtAddSubgroup x).zsmul_mem hs n
theorem regAt_sum {ι:Type*} {I:Finset ι} {f:ι→ ∀ x,A x}
    (h:∀ i ∈ I,a.RegAt x (f i)):a.RegAt x (∑ i ∈ I,f i) :=
  (a.regAtAddSubgroup x).sum_mem h
theorem RegOn.add (hs:a.RegOn W s) (ht:a.RegOn W t):a.RegOn W (s + t) :=
  (Sheets.Additive.add (a:= a)).regOn hs ht
theorem RegOn.neg (hs:a.RegOn W s):a.RegOn W (-s) :=
  (Sheets.Additive.neg (a:= a)).regOn hs
theorem RegOn.sub (hs:a.RegOn W s) (ht:a.RegOn W t):a.RegOn W (s - t):= by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg
public def regOnAddSubgroup (a:TopSheets A) [a.Additive] (W:Set X) :
    AddSubgroup (∀ x,A x) where
  carrier:= {s | a.RegOn W s}
  add_mem':= RegOn.add
  zero_mem':= a.regOn_zero W
  neg_mem':= RegOn.neg
theorem RegOn.nsmul (hs:a.RegOn W s) (n:ℕ):a.RegOn W (n • s) :=
  (a.regOnAddSubgroup W).nsmul_mem hs n
theorem RegOn.zsmul (hs:a.RegOn W s) (n:ℤ):a.RegOn W (n • s) :=
  (a.regOnAddSubgroup W).zsmul_mem hs n
theorem regOn_sum {ι:Type*} {I:Finset ι} {f:ι→ ∀ x,A x}
    (h:∀ i ∈ I,a.RegOn W (f i)):a.RegOn W (∑ i ∈ I,f i) :=
  (a.regOnAddSubgroup W).sum_mem h
end Additive
end Sheets
public structure SheetGerms (A:X→ Type*) where
  RegAt (x:X) (s:∀ y,A y):Prop
  congr {x s t}:RegAt x s→ (∀ᶠ y in 𝓝 x,s y = t y)→ RegAt x t
  eventually {x s}:RegAt x s→ ∀ᶠ y in 𝓝 x,RegAt y s
  exists_regAt {x:X} (v:A x):∃ s,RegAt x s ∧ s x = v
  local_eq {x s t}:RegAt x s→ RegAt x t→ s x = t x→ ∀ᶠ y in 𝓝 x,s y = t y
public def Sheets.sheetGerms [∀ x,Nonempty (A x)] (a:TopSheets A):SheetGerms A where
  RegAt:= a.RegAt
  congr:= Sheets.RegAt.congr
  eventually:= Sheets.RegAt.eventually
  exists_regAt:= a.exists_regAt
  local_eq:= Sheets.RegAt.eventuallyEq
namespace SheetGerms
variable (g:SheetGerms A)
public def sheets:TopSheets A where
  Good {U} s:= ∀ x ∈ U,∃ t,g.RegAt x t ∧ ∀ᶠ y in 𝓝 x,∀ h,t y = s y h
  res f _ hs x hx:= by
    obtain ⟨t,ht,he⟩:= hs x (f.le hx)
    exact ⟨t,ht,he.mono fun _ hy _ => hy _⟩
  locality h x hx:= by
    obtain ⟨V,hy,f,-,hV⟩:= h x ⟨hx⟩
    obtain ⟨t,ht,he⟩:= hV x hy.down
    refine ⟨t,ht,?_⟩
    filter_upwards [he,TopSite.eventually_mem hy.down] with y he' hy' h'
    rw [he' ⟨hy'⟩]
  exists_good v:= by
    obtain ⟨s,hs,he⟩:= g.exists_regAt v
    obtain ⟨U,hx,hU⟩:= TopSite.exists_open_forall (g.eventually hs)
    exact ⟨U,⟨hx⟩,fun y _ => s y,
      fun y hy => ⟨s,hU y hy,Eventually.of_forall fun _ _ => rfl⟩,he⟩
  local_eq {U s t} hs ht x hx he:= by
    obtain ⟨s',hs',hse⟩:= hs x hx.down
    obtain ⟨t',ht',hte⟩:= ht x hx.down
    have he':s' x = t' x:= by rw [hse.self_of_nhds hx,hte.self_of_nhds hx,he]
    obtain ⟨V,hy,hV⟩ :=
      TopSite.exists_open_forall ((g.local_eq hs' ht' he').and (hse.and hte))
    refine ⟨U ⊓ V,⟨hx.down,hy⟩,inf_le_left.hom,rfl,fun y hz => ?_⟩
    obtain ⟨hst,hss,htt⟩:= hV y hz.down.2
    rw [← hss,← htt,hst]
@[simp]
theorem regAt_sheets {x:X} {s:∀ y,A y}:g.sheets.RegAt x s ↔ g.RegAt x s:= by
  constructor
  · rintro ⟨U,hx,hs⟩
    obtain ⟨t,ht,he⟩:= hs x hx
    exact g.congr ht ((he.and (TopSite.eventually_mem hx)).mono fun _ hy => hy.1 ⟨hy.2⟩)
  · intro hs
    obtain ⟨U,hx,hU⟩:= TopSite.exists_open_forall (g.eventually hs)
    exact ⟨U,hx,fun y hy => ⟨s,hU y hy,Eventually.of_forall fun _ _ => rfl⟩⟩
public def equiv [∀ x,Nonempty (A x)]:SheetGerms A ≃ TopSheets A where
  toFun:= sheets
  invFun:= Sheets.sheetGerms
  left_inv g:= by
    have h:g.sheets.sheetGerms.RegAt = g.RegAt :=
      funext fun _ => funext fun _ => propext g.regAt_sheets
    cases g
    exact (SheetGerms.mk.injEq ..).mpr h
  right_inv _:= Sheets.eq_of_regAt fun _ _ => regAt_sheets _
end SheetGerms
end OAT
end
end
end

-- Geo.TopSite.Local
section
section
noncomputable section
namespace OAT
open CategoryTheory TopologicalSpace Filter Topology
variable {X Y Z:Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
namespace TopSite
theorem map_id:map (ContinuousMap.id X) = Geom.id (TopSite X) :=
  geom_ext (fun _ => rfl)
theorem map_comp (f:C(Y,Z)) (g:C(X,Y)):map (f.comp g) = (map f).comp (map g) :=
  geom_ext (fun _ => rfl)
theorem chart_good (U:Opens X) {V:Opens X}
    (s:(TopSite X).Fam ((TopSite X).ptOver U) V):((TopSite X).chart U).Good s :=
  over_good (Geom.id (TopSite X)) U s
theorem over_eq_chart (f:C(X,Y)) (U:Opens Y) :
    (map f).overS U = (TopSite X).chart (Opens.comap f U) :=
  Sheets.eq_of_le fun _ _ _ => chart_good _ _
theorem pull_chart (f:C(X,Y)) (U:Opens Y) :
    (map f).pullSheets ((TopSite Y).chart U) = (TopSite X).chart (Opens.comap f U) :=
  ((map f).pull_chart U).trans (over_eq_chart f U)
theorem pull_id {A:X→ Type*} (a:TopSheets A) :
    (map (ContinuousMap.id X)).pullSheets a = a :=
  Eq.symm <| Sheets.eq_of_le fun _ _ hs =>
    (map (ContinuousMap.id X)).pull_good (u:= fun _ h => h) trivial hs
theorem pull_comp {A:Z→ Type*} (f:C(Y,Z)) (g:C(X,Y)) (a:TopSheets A) :
    (map (f.comp g)).pullSheets a = (map g).pullSheets ((map f).pullSheets a):= by
  apply Sheets.eq_of_le
  apply Geom.from_pull
  intro U s V t _
  have ht:((map g).pullSheets ((map f).overS U)).Good t:= by
    rw [over_eq_chart]
    erw [pull_chart g (Opens.comap f U)]
    exact chart_good _ _
  exact (map g).pull_map ((map f).pullSec s).map ht
end TopSite
namespace Sheets
section Pull
variable {A:X→ Type*} {B:Y→ Type*} {a:TopSheets A} {b:TopSheets B}
variable {x:X} {U:Opens Y}
variable (f:C(X,Y))
theorem Good.pull {s:(TopSite Y).Fam B U} (h:b.Good s) :
    ((TopSite.map f).pullSheets b).Good (U:= Opens.comap f U) (fun x hx => s (f x) hx) :=
  (TopSite.map f).pull_good (D:= Opens.comap f U) (U:= U) (u:= fun _ h => h) trivial h
theorem RegAt.pull {s:∀ y,B y} (h:b.RegAt (f x) s) :
    ((TopSite.map f).pullSheets b).RegAt x (fun z => s (f z)) :=
  let ⟨_,hx,hU⟩:= h
  ⟨_,hx,hU.pull f⟩
theorem RegOn.pull {s:∀ y,B y} {W:Set Y} (h:b.RegOn W s) :
    ((TopSite.map f).pullSheets b).RegOn (f ⁻¹' W) (fun z => s (f z)) :=
  fun _ hz => (h hz).pull f
public def Hom.pullOpen (s:b.Sec U):((TopSite.map f).pullSheets b).Sec (Opens.comap f U) :=
  mkSec _ _ (s.good.pull f)
@[simp]
theorem Hom.pullOpen_app (s:b.Sec U) (x:X) (h) :
    s.pullOpen f x h = s (f x) h:= rfl
variable {f}
theorem regAt_pull_iff [∀ y,Nonempty (B y)] {s:∀ x,B (f x)} :
    ((TopSite.map f).pullSheets b).RegAt x s ↔
      ∃ t,b.RegAt (f x) t ∧ ∀ᶠ z in 𝓝 x,t (f z) = s z:= by
  constructor
  · intro hs
    obtain ⟨t,ht,he⟩:= b.exists_regAt (s x)
    exact ⟨t,ht,(ht.pull f).eventuallyEq hs he⟩
  · rintro ⟨t,ht,he⟩
    exact (ht.pull f).congr he
variable {m:∀ x,B (f x)→ A x}
theorem map_pull_iff [∀ y,Nonempty (B y)] :
    ((TopSite.map f).pullSheets b).Map a m ↔
      ∀ x s,b.RegAt (f x) s→ a.RegAt x (fun z => m z (s (f z))):= by
  constructor
  · exact fun h _ _ hs => h.regAt (hs.pull f)
  · intro h
    refine map_of_regAt fun x s hs => ?_
    obtain ⟨t,ht,he⟩:= regAt_pull_iff.mp hs
    exact (h x t ht).congr (he.mono fun z => congrArg (m z))
theorem map_pull_iff_good :
    ((TopSite.map f).pullSheets b).Map a m ↔
      ∀ (V:Opens Y) (s:(TopSite Y).Fam B V),b.Good s →
        a.Good (U:= Opens.comap f V) (fun x hx => m x (s (f x) hx)):= by
  constructor
  · exact fun h _ _ hs => h (hs.pull f)
  · intro h
    apply Geom.from_pull
    intro V s
    rw [TopSite.over_eq_chart]
    exact (h _ _ s.good).map
end Pull
section Good
variable {A:X→ Type*} {a:TopSheets A} {x:X} {U V:Opens X}
variable {s:(TopSite X).Fam A U} {t:(TopSite X).Fam A V}
theorem Good.eventuallyEq (hs:a.Good s) (ht:a.Good t)
    {hx kx} (h:s x hx = t x kx) :
    ∀ᶠ y in 𝓝 x,∀ hy ky,s y hy = t y ky:= by
  let i:U ⊓ V ⟶ U:= inf_le_left.hom
  let j:U ⊓ V ⟶ V:= inf_le_right.hom
  obtain ⟨_,hz,_,-,hW⟩:= a.local_eq (hs.res i) (ht.res j)
    (p:= x) ⟨hx.down,kx.down⟩ h
  exact (TopSite.eventually_mem hz.down).mono fun y hy _ _ => hW y ⟨hy⟩
theorem Good.isOpen_eq (hs:a.Good s) (ht:a.Good t) :
    IsOpen {x | ∃ hx kx,s x hx = t x kx}:= by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,kx,h⟩
  filter_upwards [TopSite.eventually_mem hx.down,TopSite.eventually_mem kx.down,
    hs.eventuallyEq ht h] with y hy ky eq
  exact ⟨⟨hy⟩,⟨ky⟩,eq _ _⟩
theorem good_of_isOpen_eq
    (h:∀ (V:Opens X) (t:(TopSite X).Fam A V),a.Good t →
      IsOpen {x | ∃ hx kx,s x hx = t x kx}) :
    a.Good s:= by
  refine a.locality fun x hx => ?_
  obtain ⟨V,kx,t,ht,e⟩:= a.exists_good (s x hx)
  let W:Opens X:= ⟨_,h V t ht⟩
  have i:W ≤ U:= by rintro _ ⟨hy,-⟩; exact hy.down
  have j:W ≤ V:= by rintro _ ⟨_,ky,-⟩; exact ky.down
  refine ⟨W,⟨hx,kx,e.symm⟩,i.hom,rfl,(ht.res j.hom).congr fun y hy => ?_⟩
  obtain ⟨hy',ky,e'⟩:= hy.down
  exact e'.symm
theorem good_of_pull (f:C(Y,X))
    (hf:∀ W:Set X,W ⊆ U→ IsOpen (f ⁻¹' W)→ IsOpen W)
    (h:((TopSite.map f).pullSheets a).Good (U:= Opens.comap f U)
      (fun y hy => s (f y) hy)) :
    a.Good s:= by
  refine good_of_isOpen_eq fun V t ht => hf _ (fun _ h => ?_) ?_
  · obtain ⟨hy,-⟩:= h
    exact hy.down
  exact h.isOpen_eq (ht.pull f)
end Good
end Sheets
namespace TopSite
public abbrev val (W:Set X):C(W,X):= ⟨Subtype.val,continuous_subtype_val⟩
public abbrev subtype (W:Set X):= map (val W)
end TopSite
namespace Sheets
section Subtype
variable {A:X→ Type*} {a:TopSheets A} {U:Opens X}
public abbrev onSet (a:TopSheets A) (W:Set X):TopSheets (fun x:W => A x) :=
  (TopSite.subtype W).pullSheets a
theorem RegOn.global_onSet {s:∀ x,A x} {W:Set X} (h:a.RegOn W s) :
    (a.onSet W).Global (fun x => s x) :=
  global_of_regAt fun x => (h x.property).pull (TopSite.val W)
theorem good_iff_global_onSet {s:(TopSite X).Fam A U} :
    a.Good s ↔ (a.onSet U).Global (fun x => s x ⟨x.property⟩):= by
  constructor
  · intro hs V
    have h:V ≤ Opens.comap (TopSite.val U) U:= fun x _ => x.property
    exact (hs.pull (TopSite.val U)).res h.hom
  · intro hs
    refine good_of_pull (TopSite.val U) ?_ (hs _)
    intro W hW ho
    have e:Subtype.val '' ((TopSite.val U) ⁻¹' W) = W :=
      Set.image_preimage_eq_of_subset (by simpa only [Subtype.range_coe] using hW)
    exact e ▸ U.isOpen.isOpenMap_subtype_val _ ho
theorem regOn_iff_global_onSet {W:Set X} (ho:IsOpen W) {s:∀ x,A x} :
    a.RegOn W s ↔ (a.onSet W).Global (fun x => s x) :=
  (regOn_iff_good (U:= ⟨W,ho⟩)).trans good_iff_global_onSet
public def secEquivOnSet (a:TopSheets A) (U:Opens X):a.Sec U ≃ (a.onSet U).Sections where
  toFun s:= mkGlobal _ _ (good_iff_global_onSet.mp s.good)
  invFun t:= mkSec _ (fun x hx => t ⟨x,hx.down⟩ ()) (good_iff_global_onSet.mpr t.isGlobal)
  left_inv _:= rfl
  right_inv _:= rfl
@[simp]
theorem secEquivOnSet_app (s:a.Sec U) (x:U) :
    a.secEquivOnSet U s x () = s x ⟨x.property⟩:= rfl
@[simp]
theorem secEquivOnSet_symm_app (s:(a.onSet U).Sections) (x hx) :
    (a.secEquivOnSet U).symm s x hx = s ⟨x,hx.down⟩ ():= rfl
end Subtype
section Const
variable {R:Type*}
theorem regAt_const_iff {x:X} {s:X→ R} :
    (const (TopSite X) R).RegAt x s ↔ ∀ᶠ y in 𝓝 x,s y = s x :=
  let h:= (global_const (TopSite X) (s x)).regAt x
  ⟨fun hs => hs.eventuallyEq h rfl,fun hs => h.congr (hs.mono fun _ => Eq.symm)⟩
theorem global_const_iff {s:X→ R} :
    (const (TopSite X) R).Global s ↔ IsLocallyConstant s:= by
  rw [global_iff_regAt,IsLocallyConstant.iff_eventually_eq]
  exact forall_congr' fun _ => regAt_const_iff
theorem onSet_const (W:Set X) :
    (const (TopSite X) R).onSet W = const (TopSite W) R :=
  (TopSite.subtype W).pull_const R
theorem good_const_iff {U:Opens X} {s:(TopSite X).Fam (fun _ => R) U} :
    (const (TopSite X) R).Good s ↔
      IsLocallyConstant (fun x:U => s x ⟨x.property⟩):= by
  rw [good_iff_global_onSet,onSet_const,global_const_iff]
  rfl
end Const
section Extension
variable {A:X→ Type*} {a:TopSheets A} {U:Opens X}
public def RegOn.sec {s:∀ x,A x} (h:a.RegOn U s):a.Sec U:= mkSec _ _ h.good
@[simp] theorem RegOn.sec_app {s:∀ x,A x} (h:a.RegOn U s) (x hx) :
    h.sec x hx = s x:= rfl
namespace Hom
variable [∀ x,Zero (A x)] (s:a.Sec U)
open Classical in
public def extend (x:X):A x :=
  if h:x ∈ U then s x ⟨h⟩ else 0
@[simp]
theorem extend_of_mem {x:X} (h:x ∈ U):s.extend x = s x ⟨h⟩ :=
  dif_pos h
@[simp]
theorem extend_of_notMem {x:X} (h:x ∉ U):s.extend x = 0 :=
  dif_neg h
theorem regOn_extend:a.RegOn U s.extend :=
  Good.regOn (s.good.congr fun _ h => (s.extend_of_mem h.down).symm)
@[simp]
theorem sec_extend:s.regOn_extend.sec = s :=
  Hom.ext (funext fun _ => funext fun h => s.extend_of_mem h.down)
theorem extend_injective:Function.Injective (extend (a:= a) (U:= U)):= by
  intro s t e
  refine Hom.ext (funext fun x => funext fun h => ?_)
  exact (s.extend_of_mem h.down).symm.trans ((congrFun e x).trans (t.extend_of_mem h.down))
end Hom
section
variable [∀ x,AddCommGroup (A x)] [a.Additive]
@[simp]
theorem Hom.extend_zero:(0:a.Sec U).extend = 0:= by
  funext x
  by_cases hx:x ∈ U
  · rw [extend_of_mem _ hx]
    rfl
  · exact extend_of_notMem _ hx
@[simp]
theorem Hom.extend_add (s t:a.Sec U):(s + t).extend = s.extend + t.extend:= by
  funext x
  by_cases hx:x ∈ U
  · rw [extend_of_mem _ hx,Pi.add_apply,extend_of_mem _ hx,extend_of_mem _ hx]
    rfl
  · simp [hx]
public def extendAddHom (a:TopSheets A) [a.Additive] (U:Opens X) :
    a.Sec U →+ ∀ x,A x where
  toFun:= Hom.extend
  map_zero':= Hom.extend_zero
  map_add':= Hom.extend_add
@[simp] theorem extendAddHom_apply (s:a.Sec U):a.extendAddHom U s = s.extend:= rfl
end
end Extension
section Local
variable {A:X→ Type*} {B:X→ Type*} {a:TopSheets A} {b:TopSheets B}
variable {s:∀ x,A x} {x:X} {m:∀ x,A x→ B x}
theorem regAt_of_pull (f:C(Y,X)) (y:Y) (hf:𝓝 (f y) ≤ Filter.map f (𝓝 y))
    (h:((TopSite.map f).pullSheets a).RegAt y (fun z => s (f z))) :
    a.RegAt (f y) s:= by
  let:∀ x,Nonempty (A x):= fun x => ⟨s x⟩
  obtain ⟨t,ht,he⟩:= regAt_pull_iff.mp h
  exact ht.congr (Eventually.filter_mono hf (eventually_map.mpr he))
theorem Map.exists_lift_regAt (hm:a.Map b m) [∀ x,Nonempty (A x)]
    {t:∀ x,B x} (ht:b.RegAt x t) (v:A x) (hv:m x v = t x) :
    ∃ s,a.RegAt x s ∧ s x = v ∧ ∀ᶠ z in 𝓝 x,m z (s z) = t z:= by
  obtain ⟨s,hs,rfl⟩:= a.exists_regAt v
  exact ⟨s,hs,rfl,(hm.regAt hs).eventuallyEq ht hv⟩
theorem Map.reflect_regAt (hm:a.Map b m)
    (hi:∀ᶠ z in 𝓝 x,Function.Injective (m z))
    (h:b.RegAt x (fun z => m z (s z))) :
    a.RegAt x s:= by
  let:∀ x,Nonempty (A x):= fun x => ⟨s x⟩
  obtain ⟨t,ht,-,he⟩:= hm.exists_lift_regAt h (s x) rfl
  exact ht.congr ((hi.and he).mono fun _ hz => hz.1 hz.2)
end Local
end Sheets
end OAT
end
end
end

-- Geo.TopSite.Total
section
section
noncomputable section
namespace OAT.Sheets
open CategoryTheory TopologicalSpace Filter Topology
variable {X Y:Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A:X→ Type*} {a:TopSheets A}
variable {Z:Type*} [TopologicalSpace Z]
public structure Total (a:TopSheets A) where
  base:X
  fiber:A base
public instance (a:TopSheets A):TopologicalSpace a.Total :=
  ⨆ (U:Opens X) (s:a.Sec U),
    .coinduced (fun x:U => ⟨x,s x ⟨x.property⟩⟩) inferInstance
variable {U:Opens X}
public abbrev graph (a:TopSheets A) (s:(TopSite X).Fam A U) (x:U):a.Total :=
  ⟨x,s x ⟨x.property⟩⟩
theorem Total.isOpen_iff {W:Set a.Total} :
    IsOpen W ↔ ∀ (U:Opens X) (s:a.Sec U),IsOpen (a.graph s ⁻¹' W):= by
  simp only [isOpen_iSup_iff,isOpen_coinduced]
theorem Good.continuous_graph {s:(TopSite X).Fam A U} (h:a.Good s) :
    Continuous (a.graph s) :=
  continuous_def.mpr fun _ ho => Total.isOpen_iff.mp ho U (mkSec _ _ h)
theorem Total.continuous_iff {f:a.Total→ Z} :
    Continuous f ↔ ∀ (U:Opens X) (s:a.Sec U),Continuous (fun x:U => f (a.graph s x)):= by
  constructor
  · exact fun hf _ s => hf.comp s.good.continuous_graph
  · intro h
    exact continuous_def.mpr fun _ ho => isOpen_iff.mpr fun _ s => ho.preimage (h _ s)
theorem Total.continuous_base (a:TopSheets A):Continuous (base (a:= a)) :=
  continuous_iff.mpr fun _ _ => continuous_subtype_val
theorem mem_range_graph {s:(TopSite X).Fam A U} {z:a.Total} :
    z ∈ Set.range (a.graph s) ↔ ∃ h,s z.base h = z.fiber:= by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨⟨x.property⟩,rfl⟩
  · rintro ⟨h,he⟩
    exact ⟨⟨z.base,h.down⟩,congrArg (Total.mk z.base) he⟩
theorem Good.isOpen_range_graph {s:(TopSite X).Fam A U} (h:a.Good s) :
    IsOpen (Set.range (a.graph s)):= by
  refine Total.isOpen_iff.mpr fun V t => ?_
  have e:a.graph t ⁻¹' Set.range (a.graph s) =
      Subtype.val ⁻¹' {x | ∃ hx kx,s x hx = t x kx}:= by
    ext x
    rw [Set.mem_preimage,mem_range_graph]
    exact ⟨fun ⟨hx,he⟩ => ⟨hx,⟨x.property⟩,he⟩,
      fun ⟨hx,_,he⟩ => ⟨hx,he⟩⟩
  rw [e]
  exact (h.isOpen_eq t.good).preimage continuous_subtype_val
theorem Total.exists_sec (z:a.Total) :
    ∃ (U:Opens X) (s:a.Sec U),z ∈ Set.range (a.graph s):= by
  obtain ⟨U,hx,s,hs,he⟩:= a.exists_good z.fiber
  exact ⟨U,mkSec _ _ hs,mem_range_graph.mpr ⟨hx,he⟩⟩
namespace Total
theorem isOpenMap_base (a:TopSheets A):IsOpenMap (base (a:= a)):= by
  intro W ho
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨U,s,x,rfl⟩:= z.exists_sec
  exact ⟨Subtype.val '' (a.graph s ⁻¹' W),by
      rintro _ ⟨y,hy,rfl⟩; exact ⟨_,hy,rfl⟩,
    U.isOpen.isOpenMap_subtype_val _ (isOpen_iff.mp ho _ s),x,hz,rfl⟩
theorem isLocalHomeomorph_base (a:TopSheets A):IsLocalHomeomorph (base (a:= a)):= by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun z => ?_
  obtain ⟨U,s,hz⟩:= z.exists_sec
  have ho:= s.good.isOpen_range_graph
  refine ⟨_,ho.mem_nhds hz,
    .of_continuous_injective_isOpenMap ((continuous_base a).comp continuous_subtype_val) ?_
      ((isOpenMap_base a).comp ho.isOpenMap_subtype_val)⟩
  rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ h
  obtain rfl:x = y:= Subtype.ext h
  rfl
end Total
section Lift
variable {p:Z→ Y}
public def ofLift (hp:IsLocalHomeomorph p) (f:C(X,Y))
    (e:∀ x,A x ≃ {z:Z // p z = f x}):TopSheets A where
  Good {U} s:= Continuous fun x:U => (e x (s x ⟨x.property⟩)).val
  res i _ h:= h.comp (continuous_inclusion i.le)
  locality {U s} h:= by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨V,hx,i,-,hV⟩:= h x ⟨x.property⟩
    have hi:IsOpenEmbedding (Set.inclusion i.le:V→ U) :=
      IsOpenEmbedding.inclusion _ (V.isOpen.preimage continuous_subtype_val)
    exact (hi.continuousAt_iff (x:= (⟨x,hx.down⟩:V))
      (g:= fun y:U => (e y (s y ⟨y.property⟩)).val)).mp hV.continuousAt
  exists_good {x} v:= by
    obtain ⟨g,hx,rfl⟩:= hp (e x v).val
    have hx':f x ∈ g.target:= (e x v).property ▸ g.map_source hx
    let U:Opens X:= ⟨f ⁻¹' g.target,g.open_target.preimage f.continuous⟩
    refine ⟨U,⟨hx'⟩,fun y hy => (e y).symm ⟨g.symm (f y),g.right_inv hy.down⟩,?_,?_⟩
    · simp only [Equiv.apply_symm_apply]
      exact g.symm.continuousOn.comp_continuous
        (f.continuous.comp continuous_subtype_val) (fun y:U => y.property)
    · apply (e x).injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      exact (congrArg g.symm (e x v).property.symm).trans (g.left_inv hx)
  local_eq {U s t} hs ht x hx h:= by
    have ho:= hp.isLocallyInjective.isOpen_eqLocus hs ht
      (funext fun y => (e y _).property.trans (e y _).property.symm)
    let V:Opens X:= ⟨_,U.isOpen.isOpenMap_subtype_val _ ho⟩
    have hV:V ≤ U:= by
      rintro _ ⟨z,-,rfl⟩
      exact z.property
    refine ⟨V,⟨⟨x,hx.down⟩,congrArg (fun b => (e x b).val) h,rfl⟩,hV.hom,rfl,?_⟩
    rintro y ⟨z,hz,rfl⟩
    exact (e z).injective (Subtype.ext hz)
theorem pull_ofLift (hp:IsLocalHomeomorph p) (f:C(X,Y))
    (e:∀ x,A x ≃ {z:Z // p z = f x}) {T:Type} [TopologicalSpace T] (g:C(T,X)) :
    (TopSite.map g).pullSheets (ofLift hp f e) =
      ofLift hp (f.comp g) (fun t => e (g t)):= by
  apply eq_of_le
  rw [map_pull_iff_good]
  intro V s h
  change Continuous _ at h
  let i (x:Opens.comap g V):V:= ⟨g x,x.property⟩
  have hi:Continuous i:= (g.continuous.comp continuous_subtype_val).subtype_mk _
  exact h.comp hi
public def ofFiber (hp:IsLocalHomeomorph p) :
    TopSheets (fun y => {z:Z // p z = y}) :=
  ofLift hp (ContinuousMap.id Y) (fun _ => Equiv.refl _)
public def totalFiberEquiv (hp:IsLocalHomeomorph p):(ofFiber hp).Total ≃ Z where
  toFun z:= z.fiber.val
  invFun z:= ⟨p z,⟨z,rfl⟩⟩
  left_inv:= by rintro ⟨_,z,rfl⟩; rfl
  right_inv _:= rfl
public def totalFiber (hp:IsLocalHomeomorph p):(ofFiber hp).Total ≃ₜ Z :=
  have hc:Continuous (totalFiberEquiv hp) :=
    Total.continuous_iff.mpr fun _ s => s.good
  have hl:IsLocalHomeomorph (p ∘ totalFiberEquiv hp):= by
    rw [show p ∘ totalFiberEquiv hp = Total.base from funext fun z => z.fiber.property]
    exact Total.isLocalHomeomorph_base _
  (totalFiberEquiv hp).toHomeomorphOfContinuousOpen hc (hl.of_comp hp hc).isOpenMap
@[simp] theorem totalFiber_apply (hp:IsLocalHomeomorph p) (z) :
    totalFiber hp z = z.fiber.val:= rfl
@[simp] theorem totalFiber_symm_apply (hp:IsLocalHomeomorph p) (z) :
    (totalFiber hp).symm z = ⟨p z,⟨z,rfl⟩⟩:= rfl
end Lift
public def Total.fiberEquiv (a:TopSheets A) (x:X) :
    A x ≃ {z:a.Total // z.base = x} where
  toFun v:= ⟨⟨x,v⟩,rfl⟩
  invFun z:= z.property ▸ z.val.fiber
  left_inv _:= rfl
  right_inv:= by rintro ⟨z,rfl⟩; rfl
theorem ofLift_total (a:TopSheets A) :
    ofLift (Total.isLocalHomeomorph_base a) (ContinuousMap.id X) (Total.fiberEquiv a) = a :=
  Eq.symm <| eq_of_le fun _ _ hs => hs.continuous_graph
theorem good_iff_continuous_graph {s:(TopSite X).Fam A U} :
    a.Good s ↔ Continuous (a.graph s) :=
  Iff.of_eq (congrArg (fun b => b.Good s) (ofLift_total a).symm)
theorem global_iff_continuous {s:∀ x,A x} :
    a.Global s ↔ Continuous (fun x => (⟨x,s x⟩:a.Total)):= by
  refine ⟨fun h => ?_,fun h V => good_iff_continuous_graph.mpr (h.comp continuous_subtype_val)⟩
  let i (x:X):(⊤:Opens X):= ⟨x,trivial⟩
  have hi:Continuous i:= continuous_id.subtype_mk _
  exact (h ⊤).continuous_graph.comp hi
theorem regAt_iff_continuousAt {s:∀ x,A x} {x:X} :
    a.RegAt x s ↔ ContinuousAt (fun y => (⟨y,s y⟩:a.Total)) x:= by
  constructor
  · rintro ⟨V,hx,h⟩
    exact (V.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff
      (x:= (⟨x,hx⟩:V))).mp h.continuous_graph.continuousAt
  · intro h
    let:∀ y,Nonempty (A y):= fun y => ⟨s y⟩
    obtain ⟨t,⟨V,hx,ht⟩,he⟩:= a.exists_regAt (s x)
    refine (show a.RegAt x t from ⟨V,hx,ht⟩).congr ?_
    filter_upwards [h.preimage_mem_nhds (ht.isOpen_range_graph.mem_nhds
      (mem_range_graph.mpr ⟨⟨hx⟩,he⟩))] with y hy
    obtain ⟨_,e⟩:= mem_range_graph.mp hy
    exact e
section Map
variable {B:X→ Type*} {b:TopSheets B}
public def Total.map (f:∀ x,A x→ B x) (z:a.Total):b.Total :=
  ⟨z.base,f z.base z.fiber⟩
theorem map_iff_continuous {f:∀ x,A x→ B x} :
    a.Map b f ↔ Continuous (Total.map f:a.Total→ b.Total):= by
  refine ⟨fun h => Total.continuous_iff.mpr fun _ s => (h s.good).continuous_graph,?_⟩
  exact fun hf _ _ h => good_iff_continuous_graph.mpr (hf.comp h.continuous_graph)
theorem Map.isLocalHomeomorph {f:∀ x,A x→ B x} (hf:a.Map b f) :
    IsLocalHomeomorph (Total.map f:a.Total→ b.Total) :=
  IsLocalHomeomorph.of_comp (g:= Total.base) (Total.isLocalHomeomorph_base a)
    (Total.isLocalHomeomorph_base b) (map_iff_continuous.mp hf)
end Map
section Pull
variable (f:C(Y,X))
theorem pull_eq_ofLift (a:TopSheets A) :
    (TopSite.map f).pullSheets a =
      ofLift (Total.isLocalHomeomorph_base a) f (fun y => Total.fiberEquiv a (f y)):= by
  conv_lhs => rw [← ofLift_total a]
  exact pull_ofLift _ _ _ _
theorem good_pull_iff_continuous {V:Opens Y}
    {s:(TopSite Y).Fam (fun y => A (f y)) V} :
    ((TopSite.map f).pullSheets a).Good s ↔
      Continuous (fun y:V => (⟨f y,s y ⟨y.property⟩⟩:a.Total)):= by
  rw [pull_eq_ofLift]
  rfl
theorem global_pull_iff_continuous {s:∀ y,A (f y)} :
    ((TopSite.map f).pullSheets a).Global s ↔
      Continuous (fun y => (⟨f y,s y⟩:a.Total)):= by
  refine ⟨fun h => ?_,fun h V => (good_pull_iff_continuous f).mpr
    (h.comp continuous_subtype_val)⟩
  let i (y:Y):(⊤:Opens Y):= ⟨y,trivial⟩
  have hi:Continuous i:= continuous_id.subtype_mk _
  exact ((good_pull_iff_continuous f).mp (h ⊤)).comp hi
namespace Total
public def pullProj (z:((TopSite.map f).pullSheets a).Total):a.Total :=
  ⟨f z.base,z.fiber⟩
theorem continuous_pullProj :
    Continuous (pullProj f (a:= a)) :=
  continuous_iff.mpr fun _ s => (good_pull_iff_continuous f).mp s.good
theorem ext_pull {z z':((TopSite.map f).pullSheets a).Total}
    (h:z.base = z'.base) (h':pullProj f z = pullProj f z'):z = z':= by
  rcases z with ⟨y,v⟩
  rcases z' with ⟨y',v'⟩
  change y = y' at h
  subst y'
  obtain rfl:= eq_of_heq (Total.mk.inj h').2
  rfl
theorem tendsto_pull_iff {ι:Type*} {l:Filter ι}
    {s:ι→ ((TopSite.map f).pullSheets a).Total} {z} :
    Tendsto s l (𝓝 z) ↔
      Tendsto (fun i => (s i).base) l (𝓝 z.base) ∧
      Tendsto (fun i => pullProj f (s i)) l (𝓝 (pullProj f z)):= by
  refine ⟨fun h => ⟨((continuous_base _).tendsto _).comp h,
    ((continuous_pullProj f).tendsto _).comp h⟩,?_⟩
  rintro ⟨hb,hp⟩ W hW
  obtain ⟨V,hVW,hV,hz⟩:= mem_nhds_iff.mp hW
  obtain ⟨O,hO,hz',hi⟩:= (isLocalHomeomorph_base a).isLocallyInjective (pullProj f z)
  have hopen:= isOpenMap_base _ _ (hV.inter (hO.preimage (continuous_pullProj f)))
  change s ⁻¹' W ∈ l
  filter_upwards [hb.eventually (hopen.mem_nhds ⟨z,⟨hz,hz'⟩,rfl⟩),
    hp.eventually (hO.mem_nhds hz')]
  rintro i ⟨t,⟨ht,ht'⟩,he⟩ h
  have:t = s i:= ext_pull f he (hi ht' h (congrArg f he))
  exact hVW (this ▸ ht)
theorem continuous_pull_iff {s:Z→ ((TopSite.map f).pullSheets a).Total} :
    Continuous s ↔ Continuous (fun z => (s z).base) ∧ Continuous (fun z => pullProj f (s z)):= by
  simp only [continuous_iff_continuousAt,ContinuousAt]
  rw [← forall_and]
  exact forall_congr' fun _ => tendsto_pull_iff f
public def pullHomeomorph (a:TopSheets A) :
    ((TopSite.map f).pullSheets a).Total ≃ₜ {p:Y × a.Total // f p.1 = p.2.base} where
  toFun z:= ⟨(z.base,pullProj f z),rfl⟩
  invFun p:= ⟨p.val.1,show A (f p.val.1) from p.property.symm ▸ p.val.2.fiber⟩
  left_inv _:= rfl
  right_inv:= by rintro ⟨⟨y,x,v⟩,e⟩; change f y = x at e; subst x; rfl
  continuous_toFun:= ((continuous_base _).prodMk (continuous_pullProj f)).subtype_mk _
  continuous_invFun:= by
    refine (continuous_pull_iff f).mpr ⟨continuous_subtype_val.fst,
      continuous_subtype_val.snd.congr ?_⟩
    rintro ⟨⟨y,x,v⟩,e⟩
    change f y = x at e
    subst x
    rfl
end Total
end Pull
end OAT.Sheets
end
end
end

-- Deep.Lisse.TopPath
section
section
noncomputable section
namespace OAT
open TopologicalSpace Topology
variable {X Y:Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A:X→ Type*} {B:X→ Type*} {a:TopSheets A} {b:TopSheets B}
namespace Sheets
section Covering
variable {U:Opens X} {ι:Type*}
public def Frame.homeo [TopologicalSpace ι] [DiscreteTopology ι] (e:a.Frame U ι) :
    (Total.base (a:= a) ⁻¹' (U:Set X)) ≃ₜ U × ι where
  toFun z:= (⟨z.1.base,z.2⟩,(e z.1.base ⟨z.2⟩).symm z.1.fiber)
  invFun p:= ⟨⟨p.1,e p.1 ⟨p.1.prop⟩ p.2⟩,p.1.prop⟩
  left_inv:= by intro z; simp
  right_inv:= by intro p; simp
  continuous_invFun:= continuous_prod_of_discrete_right.mpr fun i =>
    (e.good i).continuous_graph.subtype_mk _
  continuous_toFun:= by
    refine (((Total.continuous_base a).comp continuous_subtype_val).subtype_mk _).prodMk ?_
    apply IsLocallyConstant.continuous
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro i
    convert (e.good i).isOpen_range_graph.preimage continuous_subtype_val using 1
    ext z
    simp only [Set.mem_preimage,Set.mem_singleton_iff,mem_range_graph,Equiv.symm_apply_eq]
    exact ⟨fun h => ⟨⟨z.prop⟩,h.symm⟩,fun ⟨_,h⟩ => h.symm⟩
theorem IsLocal.covering (ha:a.IsLocal) :
    IsCoveringMap (Total.base (a:= a)):= by
  intro x
  obtain ⟨U,hx,e,-⟩:= ha.frame x
  let:TopologicalSpace (A x):= ⊥
  have:DiscreteTopology (A x):= ⟨rfl⟩
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I:= A x)
    ⟨this,U,hx.down,U.isOpen,U.isOpen.preimage (Total.continuous_base _),e.homeo,fun _ => rfl⟩
theorem isLocal_ofFiber {Z:Type*} [TopologicalSpace Z] {p:Z→ X} (hp:IsCoveringMap p) :
    (ofFiber hp.isLocalHomeomorph).IsLocal:= by
  intro x
  obtain ⟨-,U,hx,ho,-,e,he⟩:= hp x
  have hs z:p (e.symm z) = z.1:= by rw [← he,e.apply_symm_apply]
  exact ⟨⟨U,ho⟩,⟨hx⟩,fun y hy =>
    { toFun:= fun z => ⟨e.symm (⟨y,hy.down⟩,z),hs _⟩
      invFun:= fun z => (e ⟨z,show p z ∈ U by rw [z.prop]; exact hy.down⟩).2
      left_inv:= by intro; simp
      right_inv:= by
        intro z
        let z':p ⁻¹' U:= ⟨z,show p z ∈ U by rw [z.prop]; exact hy.down⟩
        have:(e z').1 = ⟨y,hy.down⟩:= Subtype.ext ((he z').trans z.prop)
        apply Subtype.ext
        change (e.symm (_,(e z').2)).val = z'.val
        rw [← this,Prod.mk.eta,e.symm_apply_apply] },
    fun z => continuous_subtype_val.comp (e.symm.continuous.comp (continuous_id.prodMk continuous_const))⟩
theorem isLocal_iff:a.IsLocal ↔ IsCoveringMap (Total.base (a:= a)):= by
  refine ⟨IsLocal.covering,fun h => (isLocal_ofFiber h).of_map
    (fun x => (Total.fiberEquiv a x).symm) ?_⟩
  intro U s hs
  rw [good_iff_continuous_graph]
  change Continuous _ at hs
  refine hs.congr fun x => ?_
  exact congrArg Subtype.val ((Total.fiberEquiv a x).apply_symm_apply _).symm
end Covering
namespace IsLocal
open scoped unitInterval
variable {x y z:X}
public def tr (ha:a.IsLocal) (g:(Path.Homotopic.Quotient) x y):A x ≃ A y :=
  (Total.fiberEquiv a x).trans
    ((Equiv.ofBijective _ (ha.covering.monodromy_bijective g)).trans (Total.fiberEquiv a y).symm)
theorem tr_eq (ha:a.IsLocal) (g:(Path.Homotopic.Quotient) x y) (v:A x) :
    Total.fiberEquiv a y (ha.tr g v) = ha.covering.monodromy g (Total.fiberEquiv a x v) :=
  (Total.fiberEquiv a y).apply_symm_apply _
@[simp]
theorem tr_refl (ha:a.IsLocal) (x:X):ha.tr (.refl x) = .refl _:= by
  ext
  apply (Total.fiberEquiv a x).injective
  rw [tr_eq,ha.covering.monodromy_refl]
  rfl
@[simp]
theorem tr_trans (ha:a.IsLocal) (g:(Path.Homotopic.Quotient) x y) (h:(Path.Homotopic.Quotient) y z) :
    ha.tr (g.trans h) = (ha.tr g).trans (ha.tr h):= by
  ext
  apply (Total.fiberEquiv a z).injective
  erw [Equiv.trans_apply,tr_eq,tr_eq,tr_eq,ha.covering.monodromy_trans_apply] <;> exact ha
@[simp]
theorem tr_symm (ha:a.IsLocal) (g:(Path.Homotopic.Quotient) x y):ha.tr g.symm = (ha.tr g).symm:= by
  ext
  apply (ha.tr g).injective
  rw [Equiv.apply_symm_apply,← Equiv.trans_apply,← tr_trans]
  simp
theorem tr_iff (ha:a.IsLocal) {g:Path x y} {v:A x} {w:A y} :
    ha.tr (.mk g) v = w ↔
      ∃ l:I→ a.Total,Continuous l ∧ (∀ t,(l t).base = g t) ∧
        l 0 = ⟨x,v⟩ ∧ l 1 = ⟨y,w⟩:= by
  rw [← (Total.fiberEquiv a y).injective.eq_iff,Subtype.ext_iff,tr_eq]
  refine (exists_eq_left (a':= ⇑(ha.covering.liftPath g ⟨x,v⟩ g.source))
    (p:= fun l => l 1 = ⟨y,w⟩)).symm.trans ?_
  exact exists_congr fun l => by rw [IsCoveringMap.eq_liftPath_iff,and_assoc,and_assoc,funext_iff]; rfl
theorem tr_map (ha:a.IsLocal) (hb:b.IsLocal)
    {f:∀ x,A x→ B x} (hf:a.Map b f)
    (g:(Path.Homotopic.Quotient) x y) (v:A x):hb.tr g (f x v) = f y (ha.tr g v):= by
  induction g using Path.Homotopic.Quotient.ind with | mk g =>
  obtain ⟨l,hl,he,h0,h1⟩:= ha.tr_iff.mp (Eq.refl (ha.tr (.mk g) v))
  exact hb.tr_iff.mpr ⟨_,(map_iff_continuous.mp hf).comp hl,he,
    congrArg (Total.map f) h0,congrArg (Total.map f) h1⟩
theorem tr_pull {x y:Y} (ha:a.IsLocal) (f:C(Y,X))
    (h:((TopSite.map f).pullSheets a).IsLocal) (g:(Path.Homotopic.Quotient) x y) :
    h.tr g = ha.tr (g.map f):= by
  induction g using Path.Homotopic.Quotient.ind with | mk g =>
  ext v
  obtain ⟨l,hl,he,h0,h1⟩:= h.tr_iff.mp (Eq.refl (h.tr (.mk g) v))
  refine (ha.tr_iff.mpr ?_).symm
  exact ⟨_,(Total.continuous_pullProj f).comp hl,fun t => congrArg f (he t),
    congrArg (Total.pullProj f) h0,congrArg (Total.pullProj f) h1⟩
theorem tr_global (ha:a.IsLocal) {s:∀ x,A x} (hs:a.Global s)
    (g:(Path.Homotopic.Quotient) x y):ha.tr g (s x) = s y:= by
  induction g using Path.Homotopic.Quotient.ind with | mk g =>
  exact ha.tr_iff.mpr ⟨_,(global_iff_continuous.mp hs).comp g.continuous,fun _ => rfl,
    by rw [Function.comp_apply,g.source],by rw [Function.comp_apply,g.target]⟩
theorem tr_good (ha:a.IsLocal) {U:Opens X} {s:(TopSite X).Fam A U} (hs:a.Good s)
    (g:Path x y) (hg:∀ t,g t ∈ U) (hx hy):ha.tr (.mk g) (s x hx) = s y hy:= by
  exact ha.tr_iff.mpr ⟨_,hs.continuous_graph.comp (g.continuous.subtype_mk hg),fun _ => rfl,
    congrArg (a.graph s) (show (⟨g 0,hg 0⟩:U) = ⟨x,hx.down⟩ from Subtype.ext g.source),
    congrArg (a.graph s) (show (⟨g 1,hg 1⟩:U) = ⟨y,hy.down⟩ from Subtype.ext g.target)⟩
theorem tr_of_fiber {Z:Type*} [TopologicalSpace Z] {p:Z→ X} (hp:IsCoveringMap p)
    (g:(Path.Homotopic.Quotient) x y) (v:{z // p z = x}) :
    (isLocal_ofFiber hp).tr g v = hp.monodromy g v:= by
  induction g using Path.Homotopic.Quotient.ind with | mk g =>
  apply ((isLocal_ofFiber hp).tr_iff).mpr
  refine ⟨_,(totalFiber hp.isLocalHomeomorph).symm.continuous.comp
    (hp.liftPath g v (g.source.trans v.prop.symm)).continuous,
    congr_fun (hp.liftPath_lifts ..),?_,?_⟩ <;>
    rw [Function.comp_apply,Homeomorph.symm_apply_eq]
  · exact hp.liftPath_zero ..
  · rfl
variable {ι:Type*} [Finite ι] {D:ι→ X→ Type*} {d:∀ i,TopSheets (D i)}
  {C:X→ Type*} {c:TopSheets C}
theorem tr_prod (ha:a.IsLocal) (hb:b.IsLocal) (g:(Path.Homotopic.Quotient) x y) :
    (ha.prod hb).tr g = (ha.tr g).prodCongr (hb.tr g):= by
  ext v:1
  exact Prod.ext ((ha.prod hb).tr_map ha (map_fst a b) g v).symm
    ((ha.prod hb).tr_map hb (map_snd a b) g v).symm
theorem tr_pi (hd:∀ i,(d i).IsLocal) (g:(Path.Homotopic.Quotient) x y) :
    (IsLocal.pi hd).tr g = Equiv.piCongrRight (fun i => (hd i).tr g):= by
  ext v i
  exact ((IsLocal.pi hd).tr_map (hd i) (map_eval d i) g v).symm
theorem tr_map₂ (ha:a.IsLocal) (hb:b.IsLocal) (hc:c.IsLocal)
    {f:∀ r,A r→ B r→ C r} (hf:a.Map₂ b c f) (g:(Path.Homotopic.Quotient) x y) (v:A x) (w:B x) :
    hc.tr g (f x v w) = f y (ha.tr g v) (hb.tr g w):= by
  simpa [tr_prod ha hb] using (ha.prod hb).tr_map hc hf.uncurry g (v,w)
variable [∀ x,AddCommGroup (A x)] [hadd:a.Additive] in
public def trAdd (ha:a.IsLocal) (g:(Path.Homotopic.Quotient) x y):A x ≃+ A y :=
  ⟨ha.tr g,ha.tr_map₂ ha ha hadd.add g⟩
@[simp] theorem trAdd_toEquiv [∀ x,AddCommGroup (A x)] [a.Additive]
    (ha:a.IsLocal) (g:(Path.Homotopic.Quotient) x y):(ha.trAdd g).toEquiv = ha.tr g:= rfl
theorem tr_congr {a':TopSheets A} (e:a = a') (ha:a.IsLocal) (ha':a'.IsLocal)
    (g:(Path.Homotopic.Quotient) x y):ha.tr g = ha'.tr g:= by subst a'; rfl
variable [LocallyPathConnectedSpace X]
theorem good_of_tr (ha:a.IsLocal) {U:Opens X} {s:(TopSite X).Fam A U}
    (hs:∀ (x y:X) (g:Path x y),(∀ t,g t ∈ U)→ ∀ hx hy,
      ha.tr (.mk g) (s x hx) = s y hy) :
    a.Good s:= by
  refine a.locality fun x hx => ?_
  obtain ⟨V,y,i,rfl,t,ht,eq⟩:= a.exists_good_over hx (s x hx)
  let W:Opens X:= ⟨pathComponentIn (V:Set X) x,V.isOpen.pathComponentIn x⟩
  have e:W ≤ V:= pathComponentIn_subset ..
  refine ⟨W,⟨mem_pathComponentIn_self y.down⟩,(e.trans i.le).hom,rfl,
    (ht.res e.hom).congr fun z hz => ?_⟩
  obtain ⟨g,hg⟩:= hz.down
  rw [← ha.tr_good ht g hg y,eq,hs _ _ _ (fun t => i.le (hg t))]
theorem global_of_tr (ha:a.IsLocal) {s:∀ x,A x}
    (hs:∀ (x y:X) (g:(Path.Homotopic.Quotient) x y),ha.tr g (s x) = s y) :
    a.Global s :=
  fun _ => ha.good_of_tr fun x y _ _ _ _ => hs x y _
theorem map_of_tr (ha:a.IsLocal) (hb:b.IsLocal) {f:∀ x,A x→ B x}
    (hf:∀ (x y:X) (g:(Path.Homotopic.Quotient) x y) v,hb.tr g (f x v) = f y (ha.tr g v)) :
    a.Map b f :=
  fun _ _ h => hb.good_of_tr fun x y g hg hx hy =>
    (hf x y _ _).trans (congrArg _ (ha.tr_good h g hg hx hy))
end IsLocal
end Sheets
namespace TopSite
variable {x y z:X}
public def finitePath (g:(Path.Homotopic.Quotient) x y):(TopSite X).FPath x y where
  test t:= t.isLocal.tr g
  natural {s t} f v:= s.isLocal.tr_map t.isLocal f.map g v
@[simp]
theorem finitePath_tr (g:(Path.Homotopic.Quotient) x y) (ha:a.Lisse) :
    (finitePath g).tr ha = ha.isLocal.tr g:= by
  ext v
  apply (ha.model.equiv y).injective
  simp only [Site.FPath.tr,finitePath,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact ha.isLocal.tr_map _ ha.model.to_map g v
@[simp]
theorem finitePath_refl (x:X):finitePath (.refl x) = .refl _:= by apply Site.FPath.ext; simp
@[simp]
theorem finitePath_symm (g:(Path.Homotopic.Quotient) x y):finitePath g.symm = (finitePath g).symm:= by apply Site.FPath.ext; simp
theorem finitePath_trans (g:(Path.Homotopic.Quotient) x y) (h:(Path.Homotopic.Quotient) y z) :
    finitePath (g.trans h) = (finitePath g).trans (finitePath h):= by apply Site.FPath.ext; simp
theorem send_finitePath (g:(Path.Homotopic.Quotient) x y) (f:C(X,Y)) :
    (map f).sendPath (finitePath g) = finitePath (g.map f):= by
  apply Site.FPath.ext
  intro _ _ hb
  erw [Geom.sendPath_tr,finitePath_tr,finitePath_tr]
  exact hb.isLocal.tr_pull f _ g
end TopSite
end OAT
end
end
end

-- Curves.Paths.TopRealize
section
section
noncomputable section
namespace OAT
open TopologicalSpace Filter Topology Function Set
namespace Analytic
theorem CManifold.slc (X:Type*) [TopologicalSpace X] [Plots X] [CManifold X] :
    StronglyLocallyContractibleSpace X :=
  .of_bases basis_contractible fun _ _ h => h.2.2
end Analytic
namespace Curves
universe u
variable {X Y:Type} [TopologicalSpace X] [TopologicalSpace Y]
  {x y z:X} {F:X→ Type u} {F':X→ Type*}
namespace PathAction
public def ofSheaf {f:TopSheets F} (h:f.IsLocal):PathAction F where
  act:= h.tr
  act_trans _ _ _:= by rw [h.tr_trans]; rfl
@[simp] theorem act_ofSheaf {f:TopSheets F} (h:f.IsLocal) (p:πpath x y) :
    (ofSheaf h).act p = h.tr p:= rfl
public def iso_ofSheaf {f:TopSheets F} (h:f.IsLocal) :
    (ofSheaf h).Iso (Covering.action h.covering) where
  e:= Sheets.Total.fiberEquiv f
  commutes p a:= (h.tr_eq p a).symm
theorem map_ofSheaf {f:TopSheets F} {f':TopSheets F'}
    (h:f.IsLocal) (h':f'.IsLocal) {g:∀ x,F x→ F' x} (hg:f.Map f' g) :
    (ofSheaf h).Map (ofSheaf h') g :=
  fun _ _ => h.tr_map h' hg
theorem map_ofSheaf_iff [LocallyPathConnectedSpace X]
    {f:TopSheets F} {f':TopSheets F'}
    (h:f.IsLocal) (h':f'.IsLocal) {g:∀ x,F x→ F' x} :
    (ofSheaf h).Map (ofSheaf h') g ↔ f.Map f' g :=
  ⟨fun k => h.map_of_tr h' (fun _ _ p => k p),map_ofSheaf h h'⟩
end PathAction
public structure FrameAtlas (F:X→ Type u) (I:Type*) where
  patch:I→ Set X
  isOpen:∀ i,IsOpen (patch i)
  covers:∀ x,∃ i,x ∈ patch i
  label:I→ Type u
  val:∀ i x,x ∈ patch i→ (label i ≃ F x)
  compat:∀ i j v w x hi hj,val i x hi v = val j x hj w →
    ∀ᶠ y in 𝓝 x,∀ hi hj,val i y hi v = val j y hj w
namespace FrameAtlas
variable {I:Type*} (A:FrameAtlas F I)
public def patchOpen (i:I):Opens X:= ⟨A.patch i,A.isOpen i⟩
public def basis:Sheets.Basis (S:= TopSite X) F where
  Basic {U} s:= ∃ (i:I) (v:A.label i) (h:U ≤ A.patchOpen i),
    s = fun x hx => A.val i x (h hx.down) v
  res f:= by
    rintro _ ⟨i,v,h,rfl⟩
    exact ⟨i,v,f.le.trans h,rfl⟩
  exists_basic {x} f:= by
    obtain ⟨i,h⟩:= A.covers x
    obtain ⟨v,rfl⟩:= (A.val i x h).surjective f
    exact ⟨A.patchOpen i,⟨h⟩,_,⟨i,v,le_rfl,rfl⟩,rfl⟩
  local_eq {U}:= by
    rintro _ _ ⟨i,v,h,rfl⟩ ⟨j,w,k,rfl⟩ x hx e
    obtain ⟨V,hV,p⟩:= TopSite.exists_open_forall (A.compat i j v w x _ _ e)
    exact ⟨U ⊓ V,⟨hx.down,hV⟩,inf_le_left.hom,rfl,
      fun y hy => p y hy.down.2 _ _⟩
public def sheaf:TopSheets F:= A.basis.generate
public def frame (i:I):A.sheaf.Frame (A.patchOpen i) (A.label i) where
  equiv x h:= A.val i x h.down
  good v:= A.basis.good ⟨i,v,le_rfl,rfl⟩
theorem isLocal:A.sheaf.IsLocal:= .of_frames (fun x => by
  obtain ⟨i,h⟩:= A.covers x
  exact ⟨A.patchOpen i,⟨h⟩,_,⟨A.frame i⟩⟩)
public def action:PathAction F:= .ofSheaf A.isLocal
theorem act_val (i:I) (p:Path x y) (hp:range p ⊆ A.patch i) (v:A.label i) :
    A.action.act (.mk p) (A.val i x (hp p.source_mem_range) v) =
      A.val i y (hp p.target_mem_range) v :=
  A.isLocal.tr_good ((A.frame i).good v) p (fun _ => hp (mem_range_self _))
    ⟨hp p.source_mem_range⟩ ⟨hp p.target_mem_range⟩
theorem action_unique (T:PathAction F)
    (h:∀ i x y (p:Path x y) (hp:range p ⊆ A.patch i) v,
      T.act (.mk p) (A.val i x (hp p.source_mem_range) v) =
        A.val i y (hp p.target_mem_range) v):A.action = T:= by
  have:∀ x y (p:πpath x y) a,A.action.act p a = T.act p a:= by
    apply path_induction
    · intro x y z p q hp hq a
      rw [PathAction.act_trans,hq,hp,PathAction.act_trans]
    · intro x
      obtain ⟨i,hx⟩:= A.covers x
      refine ⟨_,(A.isOpen i).mem_nhds hx,?_⟩
      intro y z p hp a
      obtain ⟨v,rfl⟩:= (A.val i y (hp p.source_mem_range)).surjective a
      rw [A.act_val i p hp,h i y z p hp]
  apply PathAction.ext; funext x y p; exact Equiv.ext (this x y p)
end FrameAtlas
namespace PathAction
variable (T:PathAction F)
public def Trivializes (s:Set X) (x:X) (e:∀ y ∈ s,F x ≃ F y):Prop :=
  ∀ y z (p:Path y z) (hp:range p ⊆ s) a,
    T.act (.mk p) (e y (hp p.source_mem_range) a) = e z (hp p.target_mem_range) a
theorem exists_trivializes {s:Set X} (hs:IsSimplyConnected s) (hx:x ∈ s) :
    ∃ e,T.Trivializes s x e:= by
  choose p hp using hs.isPathConnected.joinedIn x hx
  refine ⟨fun y hy => T.act (.mk (p y hy)),?_⟩
  intro y z q hq a
  rw [← T.act_trans,← Path.Homotopic.Quotient.mk_trans]
  have eq:= @path_class_eq _ _ s hs x z ((p y (hq q.source_mem_range)).trans q)
    (p z (hq q.target_mem_range)) (by
      rw [Path.trans_range]
      exact union_subset (range_subset_iff.mpr (hp _ _)) hq)
    (range_subset_iff.mpr (hp _ _))
  rw [eq]
public def LocallyTrivial:Prop :=
  ∀ x,∃ s,IsOpen s ∧ x ∈ s ∧ ∃ e,T.Trivializes s x e
theorem locallyTrivial [StronglyLocallyContractibleSpace X]:T.LocallyTrivial:= by
  intro x
  obtain ⟨s,⟨hs,h⟩,-⟩:= (contractible_basis x).mem_iff.mp univ_mem
  obtain ⟨e,he⟩:= T.exists_trivializes (by change SimplyConnectedSpace s; infer_instance)
    (mem_of_mem_nhds hs)
  exact ⟨interior s,isOpen_interior,mem_interior_iff_mem_nhds.mpr hs,
    fun y hy => e y (interior_subset hy),fun y z p hp => he _ _ p (hp.trans interior_subset)⟩
theorem LocallyTrivial.realize [LocallyPathConnectedSpace X] {T:PathAction F}
    (h:T.LocallyTrivial):∃ (f:TopSheets F) (hf:f.IsLocal),ofSheaf hf = T:= by
  choose p po pc e he using h
  let A:FrameAtlas F X:= {
    patch:= p
    isOpen:= po
    covers x:= ⟨x,pc x⟩
    label:= F
    val:= e
    compat:= by
      intro i j a b x hi hj eq
      have nh:pathComponentIn (p i ∩ p j) x ∈ 𝓝 x :=
        (((po i).inter (po j)).pathComponentIn x).mem_nhds
          (mem_pathComponentIn_self ⟨hi,hj⟩)
      filter_upwards [nh] with y hy
      intro hi' hj'
      obtain ⟨q,hq⟩:= hy
      rw [← he i x y q (range_subset_iff.mpr (fun t => (hq t).1)),
        ← he j x y q (range_subset_iff.mpr (fun t => (hq t).2)),eq] }
  exact ⟨_,A.isLocal,A.action_unique T he⟩
theorem locallyTrivial_ofSheaf {f:TopSheets F} (h:f.IsLocal) :
    (ofSheaf h).LocallyTrivial:= by
  intro x
  obtain ⟨U,hx,e,-⟩:= h.frame x
  exact ⟨U,U.isOpen,hx.down,fun y hy => e y ⟨hy⟩,fun _ _ p hp a =>
    h.tr_good (e.good a) p (fun _ => hp (mem_range_self _)) _ _⟩
theorem unique_ofSheaf [LocallyPathConnectedSpace X] {f f':TopSheets F}
    (h:f.IsLocal) (h':f'.IsLocal) (he:ofSheaf h = ofSheaf h'):f = f':= by
  have m₁:f.Map f' (fun _ => id):= (map_ofSheaf_iff h h').mp
    (by rw [he]; intro _ _ _ _; rfl)
  have m₂:f'.Map f (fun _ => id):= (map_ofSheaf_iff h' h).mp
    (by rw [he]; intro _ _ _ _; rfl)
  exact Sheets.ext fun _ _ => ⟨fun hs => m₁ hs,fun hs => m₂ hs⟩
variable [StronglyLocallyContractibleSpace X]
theorem exists_isLocal:∃ (f:TopSheets F) (hf:f.IsLocal),ofSheaf hf = T :=
  T.locallyTrivial.realize
public def sheafEquiv:PathAction F ≃ {f:TopSheets F // f.IsLocal} :=
  .symm (Equiv.ofBijective (fun f => ofSheaf f.property)
    ⟨fun _ _ h => Subtype.ext (unique_ofSheaf _ _ h),fun T => by
      obtain ⟨_,h,rfl⟩:= T.exists_isLocal
      exact ⟨⟨_,h⟩,rfl⟩⟩)
theorem exists_covering :
    ∃ (E:Type u) (_:TopologicalSpace E) (p:E→ X) (hp:IsCoveringMap p),
      Nonempty (T.Iso (Covering.action hp)):= by
  obtain ⟨_,h,rfl⟩:= T.exists_isLocal
  exact ⟨_,_,_,_,⟨iso_ofSheaf h⟩⟩
theorem exists_lisse [∀ x,Finite (F x)] :
    ∃ (f:TopSheets F) (hf:f.Lisse),ofSheaf hf.isLocal = T:= by
  obtain ⟨_,h,rfl⟩:= T.exists_isLocal
  exact ⟨_,⟨h,inferInstance⟩,rfl⟩
theorem exists_finCovering {F:X→ Type} [∀ x,Finite (F x)] (T:PathAction F) :
    ∃ (E:Type) (_:TopologicalSpace E) (p:E→ X) (hp:FinCovering p),
      Nonempty (T.Iso (Covering.action hp.covering)):= by
  obtain ⟨E,t,p,h,⟨i⟩⟩:= T.exists_covering
  exact ⟨E,t,p,⟨h,fun x => Finite.of_equiv _ (i.e x)⟩,⟨i⟩⟩
end PathAction
namespace ProPath
open PathAction
public def sitePath (p:ProPath x y):(TopSite X).FPath x y where
  test t:= (ofSheaf t.isLocal).proAct p
  natural f:= (map_ofSheaf _ _ f.map).proAct p
@[simp] theorem sitePath_of (γ:πpath x y) :
    (of γ).sitePath = TopSite.finitePath γ:= by
  exact Site.FPath.test_ext fun t => (ofSheaf t.isLocal).proAct_of γ
theorem continuous_sitePath:Continuous (sitePath (x:= x) (y:= y)) :=
  Site.FPath.continuous_of_test fun t => (ofSheaf t.isLocal).isLocallyConstant_proAct
@[simp] theorem sitePath_trans (p:ProPath x y) (q:ProPath y z) :
    (p.trans q).sitePath = p.sitePath.trans q.sitePath :=
  Site.FPath.test_ext fun t => Equiv.ext ((ofSheaf t.isLocal).proAct_trans p q)
@[simp] theorem sitePath_refl (x:X):(refl x).sitePath = Site.FPath.refl (S:= TopSite X) x:= by
  rw [←of_refl,sitePath_of,TopSite.finitePath_refl]
@[simp] theorem sitePath_symm (p:ProPath x y) :
    p.symm.sitePath = p.sitePath.symm :=
  Site.FPath.test_ext fun t => (ofSheaf t.isLocal).proAct_symm p
theorem sitePath_map (p:ProPath x y) (f:C(X,Y)) :
    (p.map f).sitePath = (TopSite.map f).sendPath p.sitePath:= by
  induction p using ProPath.induction
  · exact isClosed_eq (continuous_sitePath.comp (continuous_map f))
      ((TopSite.map f).continuous_sendPath.comp continuous_sitePath)
  · rw [map_of,sitePath_of,sitePath_of,TopSite.send_finitePath]
theorem sitePath_tr {F:X→ Type} {f:TopSheets F} (h:f.Lisse) (p:ProPath x y) :
    letI:= h.finite
    p.sitePath.tr h = (ofSheaf h.isLocal).proAct p:= by
  let:= h.finite
  let:TopologicalSpace (F x ≃ F y):= ⊥
  have:DiscreteTopology (F x ≃ F y):= ⟨rfl⟩
  induction p using ProPath.induction
  · exact isClosed_eq ((Site.FPath.locallyConstant_tr h).continuous.comp continuous_sitePath)
      (ofSheaf h.isLocal).isLocallyConstant_proAct.continuous
  · rw [sitePath_of,TopSite.finitePath_tr,proAct_of]; rfl
theorem sitePath_injective [StronglyLocallyContractibleSpace X] :
    Injective (sitePath (x:= x) (y:= y)):= by
  intro p q eq
  apply ProPath.ext
  intro A _ T a
  obtain ⟨_,h,rfl⟩:= T.exists_lisse
  rw [← sitePath_tr h,← sitePath_tr h,eq]
end ProPath
end Curves
namespace TopSite
open Curves
variable {X:Type} [TopologicalSpace X] [LocallyPathConnectedSpace X] {x y:X}
theorem exists_path_tr {F:X→ Type*} {f:TopSheets F} (h:f.Lisse)
    (g:(TopSite X).FPath x y) (a:F x) :
    ∃ p:πpath x y,h.isLocal.tr p a = g.tr h a:= by
  let orbit z b:= ∃ p:πpath x z,h.isLocal.tr p a = b
  have stable {z w:X} (p:πpath z w) {b} (hb:orbit z b) :
      orbit w (h.isLocal.tr p b):= by
    obtain ⟨q,rfl⟩:= hb
    exact ⟨q.trans p,by rw [h.isLocal.tr_trans,Equiv.trans_apply]⟩
  have c:= Sheets.lisse_const (TopSite X) Prop
  have m:f.Map (Sheets.const _ Prop) orbit:= by
    apply h.isLocal.map_of_tr c.isLocal
    intro z w p b
    rw [c.isLocal.tr_global (Sheets.global_const _ (orbit z b))]
    exact propext ⟨stable p,fun hb => by simpa using stable p.symm hb⟩
  change orbit y (g.tr h a)
  rw [← g.tr_map h c m,Site.FPath.tr_const,Equiv.refl_apply]
  exact ⟨.refl _,by simp⟩
theorem denseRange_finitePath :
    DenseRange (finitePath (x:= x) (y:= y)):= by
  intro g
  rw [mem_closure_iff_nhds]
  intro U h
  obtain ⟨t,v,k⟩:= g.nhds_basis h
  obtain ⟨p,hp⟩:= exists_path_tr t.lisse g v
  exact ⟨_,k _ (by rw [finitePath_tr,hp]),p,rfl⟩
end TopSite
namespace Curves.ProPath
variable {X:Type} [TopologicalSpace X] {x y:X}
theorem sitePath_surjective [LocallyPathConnectedSpace X] :
    Surjective (sitePath (x:= x) (y:= y)):= by
  intro g
  exact closure_minimal (s:= range TopSite.finitePath)
    (by rintro _ ⟨p,rfl⟩; exact ⟨_,sitePath_of p⟩)
    (isCompact_range continuous_sitePath).isClosed (TopSite.denseRange_finitePath g)
variable [StronglyLocallyContractibleSpace X]
public def siteEquiv (x y:X):ProPath x y ≃ₜ (TopSite X).FPath x y :=
  Continuous.homeoOfEquivCompactToT2 (f:= Equiv.ofBijective _
    ⟨sitePath_injective,sitePath_surjective⟩) continuous_sitePath
@[simp] theorem siteEquiv_apply (p:ProPath x y) :
    siteEquiv x y p = p.sitePath:= rfl
end Curves.ProPath
end OAT
end
end
end

-- Curves.Perfect
section
noncomputable section
open KaehlerDifferential TensorProduct
namespace OAT.Curves
namespace PerfectProof
section Paths
variable {X Y Z:Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x:X} {y:Y} {z:Z}
public def pull (f:C(X,Y)) (e:f x = y):LoopChar y →ₗ[ℂ] LoopChar x where
  toFun v:= LoopChar.mk (fun γ => v ((γ.map f).cast e.symm e.symm)) (by
    subst y
    rintro ⟨γ⟩ ⟨δ⟩
    exact (LoopChar.pull f v).trans (.mk γ) (.mk δ))
  map_add' _ _:= rfl
  map_smul' _ _:= rfl
lemma pull_comp (f:C(X,Y)) (g:C(Y,Z)) (h:C(X,Z))
    (ef:f x = y) (eg:g y = z) (eh:h x = z)
    (comm:∀ a,g (f a) = h a) (v:LoopChar z) :
    pull f ef (pull g eg v) = pull h eh v:= by
  subst y z
  apply LoopChar.ext; intro γ
  obtain ⟨p⟩:= γ
  exact congrArg (fun q => v (.mk q)) (Path.ext (funext fun i => comm (p i)))
public def pullEquiv (f:X ≃ₜ Y) (x:X):LoopChar (f x) ≃ₗ[ℂ] LoopChar x where
  __:= pull ⟨_,f.continuous⟩ (show f x = f x from rfl)
  invFun:= pull ⟨_,f.symm.continuous⟩ (f.symm_apply_apply x)
  left_inv v:= by
    refine (pull_comp ⟨_,f.symm.continuous⟩ ⟨_,f.continuous⟩ (.id _)
      (f.symm_apply_apply x) rfl rfl f.apply_symm_apply v).trans ?_
    apply LoopChar.ext; intro γ; obtain ⟨_⟩:= γ; rfl
  right_inv v:= by
    refine (pull_comp ⟨_,f.continuous⟩ ⟨_,f.symm.continuous⟩ (.id _)
      (x:= x) rfl (f.symm_apply_apply x) rfl f.symm_apply_apply v).trans ?_
    apply LoopChar.ext; intro γ; obtain ⟨_⟩:= γ; rfl
lemma pullEquiv_apply (f:X ≃ₜ Y) (x:X) (v) (p:πpath x x) :
    pullEquiv f x v p = v (p.map ⟨_,f.continuous⟩):= by obtain ⟨_⟩:= p; rfl
lemma pull_injective (f:C(X,Y)) (e:f x = y)
    (h:Function.Surjective (fun γ:πpath x x => γ.map f)) :
    Function.Injective (pull f e):= by
  subst y
  intro v w h'
  apply LoopChar.ext; intro γ
  obtain ⟨⟨γ⟩,rfl⟩:= h γ
  exact DFunLike.congr_fun h' (.mk γ)
end Paths
noncomputable local instance _linst_621e_analyticCurve_1:∀ {k A:Type} [inst:Field.{0} k] [inst_1:CommRing.{0} A] [inst_2:Algebra.{0,0} k A] {ι:RingHom.{0,0} k ℂ} [OAT.Curves.CurveTopo] [OAT.Curves.SmoothCurve.{0,0} k A],OAT.Curves.IsAnalyticCurve.{0} (OAT.Sol.{0,0,0} ι A):= @_root_.OAT.Curves.analyticCurve
variable [CurveTopo]
variable {A B:Type} [CommRing A] [Algebra ℂ A] [SmoothCurve ℂ A]
  [CommRing B] [Algebra ℂ B] [SmoothCurve ℂ B]
open HdR
lemma kills_D (x:(Sol (RingHom.id ℂ)) A) (a:A):formIntegral x (D ℂ A a) = 0 :=
  LoopChar.ext fun _ => by simp
lemma natural [Algebra A B] [IsScalarTower ℂ A B]
    {x:(Sol (RingHom.id ℂ)) A} {y:(Sol (RingHom.id ℂ)) B} (e:y.restrict A = x) (w:Ω[A⁄ℂ]) :
    formIntegral y (omegaPull ℂ A B w) =
      pull (Sol.restrictC A) e (formIntegral x w):= by
  subst x
  apply LoopChar.ext; intro γ
  obtain ⟨p⟩:= γ
  rw [← omegaMap_eq_pull]
  exact (regularWord.restrict (A:= A) (.mk p) [w]).symm
variable [ConnectedSpace ((Sol (RingHom.id ℂ)) A)]
lemma D_inj (x:(Sol (RingHom.id ℂ)) A) {a b:A}
    (h:D ℂ A a = D ℂ A b) (hx:x a = x b):a = b:= by
  have:= CurveTopo.loc A (RingHom.id ℂ)
  have:PathConnectedSpace ((Sol (RingHom.id ℂ)) A):= pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  refine ext_points (RingHom.id ℂ) fun y => ?_
  have:= congrArg (fun w => regularWord (.mk (PathConnectedSpace.somePath x y)) [w]) h
  simpa only [regularWord.single_d,hx,sub_left_inj] using this
variable [PerfectCover]
lemma projection_exact (P:Projection ℂ A) (x:(Sol (RingHom.id ℂ)) A) (y:(Sol (RingHom.id ℂ)) P.B)
    (e:y.restrict A = x) (w:Ω[A⁄ℂ]) (h:formIntegral x w = 0) :
    ∃ b,D ℂ P.B b = omegaPull ℂ A P.B w ∧ y b = 0:= by
  have:= (P.connected_iff (RingHom.id ℂ)).mpr inferInstance
  have hc:classOf ℂ P.B (omegaPull ℂ A P.B w) = 0:= by
    apply (PerfectCover.bijective P.B y).1
    rw [map_zero]
    change formIntegral y _ = 0
    rw [natural e,h,map_zero]
  obtain ⟨b,hb⟩:= (classOf_eq_zero _).mp hc
  exact ⟨b - algebraMap _ _ (y b),by simp [hb],by simp⟩
omit [ConnectedSpace ((Sol (RingHom.id ℂ)) A)] [PerfectCover] [CurveTopo] in
lemma pair (x:(Sol (RingHom.id ℂ)) A) :
    ∃ (T:Projection.Pair ℂ A) (y:(Sol (RingHom.id ℂ)) T.R),
      y.restrict A = x ∧ (y.restrict T.P.B).restrict A = x ∧ (y.restrict T.Q.B).restrict A = x:= by
  obtain ⟨T,h⟩:= Projection.Pair.exists_through (RingHom.id ℂ) {x}
  obtain ⟨y,rfl⟩:= h x (Finset.mem_singleton_self _)
  refine ⟨T,y,rfl,Sol.ext fun a => ?_,Sol.ext fun a => ?_⟩ <;>
    rw [Sol.restrict_apply,Sol.restrict_apply,Sol.restrict_apply,
      ← IsScalarTower.algebraMap_apply]
lemma vanishing (x:(Sol (RingHom.id ℂ)) A) (w:Ω[A⁄ℂ]) (h:formIntegral x w = 0) :
    ∃ a,D ℂ A a = w:= by
  obtain ⟨T,y,-,e,e'⟩:= pair x
  have:= (T.connected_iff (RingHom.id ℂ)).mpr inferInstance
  obtain ⟨p,hp,vp⟩:= projection_exact T.P x _ e w h
  obtain ⟨q,hq,vq⟩:= projection_exact T.Q x _ e' w h
  have eq:algebraMap T.P.B T.R p = algebraMap T.Q.B T.R q:= by
    apply D_inj y _ _
    · rw [← omegaPull_D,← omegaPull_D,hp,hq,omegaPull_tower,omegaPull_tower]
    · exact vp.trans vq.symm
  obtain ⟨a,rfl,rfl⟩:= T.glue_funcs eq
  exact ⟨a,T.ext_forms (by rw [omegaPull_D,hp]) (by rw [omegaPull_D,hq])⟩
lemma projection_surj (P:Projection ℂ A) {x:(Sol (RingHom.id ℂ)) A} {y:(Sol (RingHom.id ℂ)) P.B}
    (e:y.restrict A = x) (v:LoopChar x) :
    ∃ w,formIntegral y w = pull (Sol.restrictC A) e v:= by
  have:= (P.connected_iff (RingHom.id ℂ)).mpr inferInstance
  obtain ⟨w,h⟩:= (PerfectCover.bijective P.B y).2 (pull (Sol.restrictC A) e v)
  obtain ⟨w,rfl⟩:= classOf_surjective _ _ w
  exact ⟨w,h⟩
lemma bijective (x:(Sol (RingHom.id ℂ)) A):Function.Bijective (integral x):= by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro w h
    obtain ⟨w,rfl⟩:= classOf_surjective _ _ w
    exact (classOf_eq_zero w).mpr (vanishing x w h)
  · intro v
    obtain ⟨T,y,e₀,e,e'⟩:= pair x
    have:= (T.connected_iff (RingHom.id ℂ)).mpr inferInstance
    obtain ⟨p,hp⟩:= projection_surj T.P e v
    obtain ⟨q,hq⟩:= projection_surj T.Q e' v
    have hz:formIntegral y
        (omegaPull ℂ T.P.B T.R p - omegaPull ℂ T.Q.B T.R q) = 0:= by
      rw [map_sub,natural rfl,natural rfl,hp,hq,sub_eq_zero]
      trans pull (Sol.restrictC A) e₀ v
      · apply pull_comp; exact fun z => Sol.ext fun a => congrArg z
          (IsScalarTower.algebraMap_apply A T.P.B T.R a).symm
      · symm; apply pull_comp; exact fun z => Sol.ext fun a => congrArg z
          (IsScalarTower.algebraMap_apply A T.Q.B T.R a).symm
    obtain ⟨z,hz⟩:= vanishing y _ hz
    obtain ⟨a,b,rfl⟩:= T.split_funcs z
    have eq:omegaPull ℂ T.P.B T.R (p - D ℂ T.P.B a) =
        omegaPull ℂ T.Q.B T.R (q + D ℂ T.Q.B b):= by
      rw [map_add] at hz
      rw [map_sub,map_add,omegaPull_D,omegaPull_D,sub_eq_iff_eq_add,add_assoc,
        add_comm (D ℂ T.R (algebraMap _ _ b)),hz,add_sub_cancel]
    obtain ⟨w,hw,-⟩:= T.glue_forms eq
    refine ⟨classOf ℂ A w,?_⟩
    change formIntegral x w = v
    apply pull_injective (Sol.restrictC A) e (T.P.surjective_path _ _ _)
    rw [← natural,hw,map_sub,hp,kills_D,sub_zero]
end PerfectProof
open PerfectProof
noncomputable local instance _linst_621e_analyticCurve_2:∀ {k A:Type} [inst:Field.{0} k] [inst_1:CommRing.{0} A] [inst_2:Algebra.{0,0} k A] {ι:RingHom.{0,0} k ℂ} [OAT.Curves.CurveTopo] [OAT.Curves.SmoothCurve.{0,0} k A],OAT.Curves.IsAnalyticCurve.{0} (OAT.Sol.{0,0,0} ι A):= @_root_.OAT.Curves.analyticCurve
private theorem perfectGeneral [CurveTopo] [PerfectCover]
    {k A B:Type} [Field k] [Algebra k ℂ] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra ℂ B] [IsScalarTower k ℂ B]
    [SmoothCurve k A] [SmoothCurve ℂ B]
    [ConnectedSpace (Sol (algebraMap k ℂ) A)]
    (f:A →ₐ[k] B) (hf:IsBaseChange ℂ (HdR.mapTo ℂ f))
    (e:Sol (RingHom.id ℂ) B ≃ₜ Sol (algebraMap k ℂ) A)
    (he:∀ p a,e p a = p (f a)) (x:Sol (algebraMap k ℂ) A) :
    ∃ e:ℂ ⊗[k] HdR k A ≃ₗ[ℂ] LoopChar x,
      ∀ w γ,e (1 ⊗ₜ[k] classOf k A w) γ = regularWord γ [w]:= by
  have:ConnectedSpace (Sol (RingHom.id ℂ) B) :=
    e.symm.surjective.connectedSpace e.symm.continuous
  refine ⟨hf.equiv.trans
    ((LinearEquiv.ofBijective (HdR.integral _) (bijective (e.symm x))).trans
      (pullEquiv e.symm x)),?_⟩
  intro w γ
  simp only [LinearEquiv.trans_apply,IsBaseChange.equiv_tmul,one_smul,HdR.mapTo_classOf,
    pullEquiv_apply,LinearEquiv.ofBijective_apply,HdR.integral_classOf]
  exact regularWord.homeo γ f e he [w]
theorem Perfect.assemblyStep [CurveTopo] [PerfectCover]:Perfect where
  equiv_exists {k A} _ _ _ _ _ _ x:= by
    let e:Sol (RingHom.id ℂ) (ℂ ⊗[k] A) ≃ₜ Sol (algebraMap k ℂ) A :=
      Sol.tensorHomeomorph
    exact perfectGeneral _ (HdR.isBaseChange_tensor k ℂ A) e (fun _ _ => rfl) x
end OAT.Curves
end
end

-- Curves.Paths.Graph
section
section
noncomputable section
open Function Set Topology
namespace OAT.Curves
namespace Bipartite
variable {X A B:Type} [TopologicalSpace X]
public structure Parts (U:Set X) (A:Type) where
  part:A→ Set X
  open_part:∀ i,IsOpen (part i)
  contractible:∀ i,ContractibleSpace (part i)
  unique:∀ {x i j},x ∈ part i→ x ∈ part j→ i = j
  union:⋃ i,part i = U
namespace Parts
variable {U:Set X} (P:Parts U A)
include P in
theorem isOpen:IsOpen U:= P.union ▸ isOpen_iUnion P.open_part
theorem path (i):IsPathConnected (P.part i) :=
  have:= P.contractible i
  isPathConnected_iff_pathConnectedSpace.mpr inferInstance
lemma sub (i):P.part i ⊆ U :=
  fun _ h => P.union.le (mem_iUnion.mpr ⟨_,h⟩)
lemma exists_mem {x} (hx:x ∈ U):∃ i,x ∈ P.part i :=
  mem_iUnion.mp (P.union.ge hx)
public def idx {x} (hx:x ∈ U):A:= (P.exists_mem hx).choose
lemma idx_mem {x} (hx:x ∈ U):x ∈ P.part (P.idx hx) :=
  (P.exists_mem hx).choose_spec
lemma contains {s:Set X} (hs:IsPreconnected s) (sub:s ⊆ U)
    {x i} (hx:x ∈ s) (hi:x ∈ P.part i):s ⊆ P.part i:= by
  have:= Subtype.preconnectedSpace hs
  have h:IsLocallyConstant (fun y:s => P.idx (sub y.property)):= by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    filter_upwards [continuous_subtype_val.continuousAt
      ((P.open_part _).mem_nhds (P.idx_mem (sub y.property)))] with z hz
    exact P.unique (P.idx_mem _) hz
  intro y hy
  rw [← P.unique (P.idx_mem (sub hx)) hi,
    show P.idx (sub hx) = P.idx (sub hy) from h.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩]
  exact P.idx_mem _
open Classical in
public def piece {G:Type} (f:A→ X→ G) (g:X→ G):X→ G :=
  fun x => if h:x ∈ U then f (P.idx h) x else g x
lemma piece_apply {G:Type} (f:A→ X→ G) (g:X→ G) {x i} (hx:x ∈ P.part i) :
    P.piece f g x = f i x:= by
  rw [piece,dif_pos (P.sub i hx),P.unique (P.idx_mem (P.sub i hx)) hx]
end Parts
section Tree
variable {V E:Type} (l r:E→ V)
public def Joins (T:Set E) (s:Set V):Prop :=
  ∀ P:V→ Prop,(∀ e ∈ T,P (l e) ↔ P (r e))→ ∀ a ∈ s,∀ b ∈ s,P a→ P b
public def Sync (T:Set E):Prop :=
  ∀ {G:Type} [Nonempty G] (f:E→ Equiv.Perm G),
    ∃ g:V→ G,∀ e ∈ T,f e (g (l e)) = g (r e)
public structure Tree (T:Set E):Prop where
  joins:Joins l r T univ
  sync:Sync l r T
variable {l r}
private structure Partial (l r:E→ V) (T:Set E) (s:Set V):Prop where
  ends:∀ e ∈ T,l e ∈ s ∧ r e ∈ s
  joins:Joins l r T s
  sync:Sync l r T
  card:T.ncard + 1 = s.ncard
  ne:s.Nonempty
private lemma Partial.flip {T:Set E} {s:Set V} (h:Partial l r T s) :
    Partial r l T s where
  ends e he:= (h.ends e he).symm
  joins P hp:= h.joins P fun e he => (hp e he).symm
  sync:= by
    intro G _ f
    obtain ⟨g,hg⟩:= h.sync (fun e => (f e).symm)
    exact ⟨g,fun e he => by rw [← hg e he,Equiv.apply_symm_apply]⟩
  card:= h.card
  ne:= h.ne
variable [Finite V] [Finite E]
private lemma Partial.step {T:Set E} {s:Set V} (h:Partial l r T s)
    {e} (hl:l e ∈ s) (hr:r e ∉ s):Partial l r (insert e T) (insert (r e) s) where
  ends:= by
    rintro d (rfl|hd)
    · exact ⟨.inr hl,.inl rfl⟩
    · exact ⟨.inr (h.ends d hd).1,.inr (h.ends d hd).2⟩
  joins:= by
    intro P hp
    have j:= h.joins P fun d hd => hp d (.inr hd)
    have k:∀ x ∈ insert (r e) s,P (l e) ↔ P x:= by
      rintro x (rfl|hx)
      · exact hp e (.inl rfl)
      · exact ⟨j _ hl _ hx,j _ hx _ hl⟩
    exact fun a ha b hb => ((k a ha).symm.trans (k b hb)).mp
  ne:= insert_nonempty ..
  card:= by
    rw [ncard_insert_of_notMem hr,ncard_insert_of_notMem
      (show e ∉ T from fun he => hr (h.ends e he).2),h.card]
  sync:= by
    classical
    intro G _ f
    obtain ⟨g,hg⟩:= h.sync f
    refine ⟨fun v => if v ∈ s then g v else f e (g (l e)),?_⟩
    rintro d (rfl|hd) <;> dsimp only
    · rw [if_pos hl,if_neg hr]
    · rw [if_pos (h.ends d hd).1,if_pos (h.ends d hd).2,hg d hd]
lemma exists_tree [Nonempty V] (connected:Joins l r univ univ) :
    ∃ T,Tree l r T ∧ Nat.card T + 1 = Nat.card V:= by
  let S:= {s | ∃ T,Partial l r T s}
  have ne:S.Nonempty:= by
    obtain ⟨v⟩:= (inferInstance:Nonempty V)
    refine ⟨{v},∅,⟨by simp,by simp [Joins],?_,by simp,singleton_nonempty v⟩⟩
    intro G _ f
    exact ⟨fun _ => Classical.ofNonempty,by simp⟩
  obtain ⟨s,⟨T,h⟩,max⟩:= S.toFinite.exists_maximal ne
  have edge (e):l e ∈ s ↔ r e ∈ s:= by
    constructor <;> intro hl <;> by_contra hr
    · exact hr (max ⟨_,h.step hl hr⟩ (subset_insert ..) (.inl rfl))
    · exact hr (max ⟨_,(h.flip.step hl hr).flip⟩ (subset_insert ..) (.inl rfl))
  obtain ⟨v,hv⟩:= h.ne
  obtain rfl:s = univ:= eq_univ_of_forall fun b =>
    connected _ (fun e _ => edge e) v trivial b trivial hv
  exact ⟨T,⟨h.joins,h.sync⟩,by simpa using h.card⟩
end Tree
public structure Trace (X G:Type) [TopologicalSpace X] [Group G] where
  val {x y:X}:πpath x y→ G
  mul {x y z:X} (p:πpath x y) (q:πpath y z) :
    val (p.trans q) = val q * val p
variable {G:Type} [Group G]
namespace Trace
variable (t:Trace X G)
lemma refl (x:X):t.val (.refl x) = 1:= by
  have:= t.mul (.refl x) (.refl x)
  simpa using this.symm
lemma inv {x y} (p:πpath x y):t.val p.symm = (t.val p)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← mul]; simp [refl])
public def Flat (U:Set X) (c:X→ G):Prop :=
  ∀ ⦃x y⦄ (p:Path x y),range p ⊆ U→ t.val (.mk p) * c x = c y
lemma exists_flat {U:Set X} (hu:IsSimplyConnected U):∃ c,t.Flat U c:= by
  classical
  obtain ⟨o,ho⟩:= hu.isPathConnected.nonempty
  choose p hp using fun x => hu.isPathConnected.joinedIn _ ho x
  refine ⟨fun x => if hx:x ∈ U then t.val (.mk (p x hx)) else 1,?_⟩
  intro x y q hq
  dsimp only
  rw [dif_pos (hq q.source_mem_range),dif_pos (hq q.target_mem_range),← mul,
    ← Path.Homotopic.Quotient.mk_trans]
  exact congrArg _ (path_class_eq hu
    (by rw [Path.trans_range]; exact union_subset (range_subset_iff.mpr (hp _ _)) hq)
    (range_subset_iff.mpr (hp _ _)))
lemma exists_faithful [PathConnectedSpace X] (o:X) :
    ∃ t:Trace X (FundamentalGroup X o),∀ x y,Injective (t.val (x:= x) (y:= y)):= by
  let p x:πpath o x:= .mk (PathConnectedSpace.somePath o x)
  refine ⟨⟨fun {x y} q => ((p x).trans q).trans (p y).symm,?_⟩,?_⟩
  · intro x y z a b
    change _ = Path.Homotopic.Quotient.trans _ _
    simp [Path.Homotopic.Quotient.trans_assoc]
  · intro x y a b h
    have:= congrArg (fun g => ((p x).symm.trans g).trans (p y)) h
    simpa [Path.Homotopic.Quotient.trans_assoc] using this
lemma from_frames {U V:Set X} (ou:IsOpen U) (ov:IsOpen V) (cover:∀ x,x ∈ U ∨ x ∈ V)
    (w:X→ G) (hw:∀ x ∈ U ∩ V,∀ᶠ y in 𝓝 x,w y = w x) :
    ∃ t:Trace X G,t.Flat U (fun _ => 1) ∧ t.Flat V w:= by
  let h:Bool→ X→ G:= fun b => if b then w else fun _ => 1
  let a:FrameAtlas (fun _:X => G) Bool :=
    { patch:= fun b => if b then V else U
      isOpen:= fun | true => ov | false => ou
      covers:= fun x => (cover x).elim (fun m => ⟨false,m⟩) (fun m => ⟨true,m⟩)
      label:= fun _ => G
      val:= fun b x _ => Equiv.mulLeft (h b x)
      compat:= by
        intro i j r s x m n e
        by_cases eq:i = j
        · subst j
          cases (Equiv.mulLeft _).injective e
          exact Filter.Eventually.of_forall fun _ _ _ => rfl
        have hx:x ∈ U ∩ V:= by cases i <;> cases j <;> grind
        filter_upwards [hw x hx] with y hy _ _
        have g (b):h b y = h b x:= by cases b <;> simp [h,hy]
        rw [g,g]
        exact e }
  have loc (i) {x y} (p:Path x y) (hp:range p ⊆ a.patch i) (r) :
      a.action.act (.mk p) (h i x * r) = h i y * r :=
    a.act_val i p hp r
  have right:∀ x y (p:πpath x y) (r s),
      a.action.act p r * s = a.action.act p (r*s):= by
    apply path_induction
    · intro x y z p q hp hq r s
      rw [PathAction.act_trans,hq,hp,PathAction.act_trans]
    · intro x
      obtain ⟨i,hi⟩:= a.covers x
      refine ⟨_,(a.isOpen i).mem_nhds hi,fun y z p hp r s => ?_⟩
      rw [← mul_inv_cancel_left (h i y) r,loc i p hp,mul_assoc (h i y),loc i p hp,mul_assoc]
  let t:Trace X G:= ⟨fun p => a.action.act p 1,
    fun p q => by rw [PathAction.act_trans,right,one_mul]⟩
  have flat (i):t.Flat (a.patch i) (h i):= by
    intro x y p hp
    change a.action.act _ 1 * _ = _
    rw [right,one_mul]
    simpa only [mul_one] using loc i p hp 1
  exact ⟨t,flat false,flat true⟩
end Trace
public structure Split (U V:Set X) (A B E:Type) where
  cover:∀ x,x ∈ U ∨ x ∈ V
  left:Parts U A
  right:Parts V B
  band:Parts (U ∩ V) E
namespace Split
variable {U V:Set X} {E:Type} (D:Split U V A B E)
public def patch:A ⊕ B→ Set X:= Sum.elim D.left.part D.right.part
lemma open_patch (i):IsOpen (D.patch i):= by
  cases i
  · exact D.left.open_part _
  · exact D.right.open_part _
lemma covers_patch (x:X):∃ i,x ∈ D.patch i:= by
  cases D.cover x with
  | inl m => exact ⟨.inl _,D.left.idx_mem m⟩
  | inr m => exact ⟨.inr _,D.right.idx_mem m⟩
lemma patch_sc (i):IsSimplyConnected (D.patch i):= by
  have:ContractibleSpace (D.patch i):= by
    cases i
    · exact D.left.contractible _
    · exact D.right.contractible _
  exact inferInstanceAs (SimplyConnectedSpace _)
public def point (e):D.band.part e:= Classical.choice (D.band.path e).nonempty.to_subtype
public def l (e:E):A ⊕ B:= .inl (D.left.idx (D.band.sub _ (D.point e).property).1)
public def r (e:E):A ⊕ B:= .inr (D.right.idx (D.band.sub _ (D.point e).property).2)
lemma band_left (e):D.band.part e ⊆ D.patch (D.l e) :=
  D.left.contains (D.band.path e).isConnected.isPreconnected
    (fun _ h => (D.band.sub e h).1) (D.point e).property (D.left.idx_mem _)
lemma band_right (e):D.band.part e ⊆ D.patch (D.r e) :=
  D.right.contains (D.band.path e).isConnected.isPreconnected
    (fun _ h => (D.band.sub e h).2) (D.point e).property (D.right.idx_mem _)
lemma agree {x:X} {Z:Type} {f:A ⊕ B→ Z}
    (hf:∀ e,x ∈ D.band.part e→ f (D.l e) = f (D.r e))
    {i j} (hi:x ∈ D.patch i) (hj:x ∈ D.patch j) :
    f i = f j:= by
  have lr {a b} (ha:x ∈ D.left.part a) (hb:x ∈ D.right.part b) :
      f (.inl a) = f (.inr b):= by
    obtain ⟨e,he⟩:= D.band.exists_mem ⟨D.left.sub _ ha,D.right.sub _ hb⟩
    rw [D.left.unique ha (D.band_left e he),D.right.unique hb (D.band_right e he)]
    exact hf e he
  cases i <;> cases j
  · rw [D.left.unique hi hj]
  · exact lr hi hj
  · exact (lr hj hi).symm
  · rw [D.right.unique hi hj]
public def vertex (x:X):A ⊕ B:= (D.covers_patch x).choose
lemma vertex_mem (x):x ∈ D.patch (D.vertex x):= (D.covers_patch x).choose_spec
lemma joins [PreconnectedSpace X]:Joins D.l D.r univ univ:= by
  intro P h i _ j _
  have a {x k} (mx:x ∈ D.patch k):P (D.vertex x) = P k :=
    D.agree (fun e _ => propext (h e trivial)) (D.vertex_mem x) mx
  have lc:IsLocallyConstant (P ∘ D.vertex):= by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(D.open_patch _).mem_nhds (D.vertex_mem x)] with y hy using a hy
  obtain ⟨x,hx⟩:= (D.patch_sc i).isPathConnected.nonempty
  obtain ⟨y,hy⟩:= (D.patch_sc j).isPathConnected.nonempty
  rw [← a hx,← a hy]
  exact Eq.mp (lc.apply_eq_of_preconnectedSpace x y)
public structure Frames (t:Trace X G) (s:E→ G) (f:A ⊕ B→ X→ G):Prop where
  flat (i):t.Flat (D.patch i) (f i)
  transition (e) {x}:x ∈ D.band.part e→ f (D.r e) x * s e = f (D.l e) x
lemma exists_frames (t:Trace X G):∃ s f,D.Frames t s f:= by
  choose f hf using fun i => t.exists_flat (D.patch_sc i)
  refine ⟨fun e => (f (D.r e) (D.point e))⁻¹ * f (D.l e) (D.point e),f,hf,?_⟩
  intro e x hx
  obtain ⟨p,hp⟩:= (D.band.path e).joinedIn _ (D.point e).property _ hx
  rw [← hf _ p (range_subset_iff.mpr fun z => D.band_left e (hp z)),
    ← hf _ p (range_subset_iff.mpr fun z => D.band_right e (hp z)),
    mul_assoc,mul_inv_cancel_left]
variable {T:Set E}
lemma normalized_frames (tree:Tree D.l D.r T) (t:Trace X G) :
    ∃ s f,D.Frames t s f ∧ ∀ e ∈ T,s e = 1:= by
  obtain ⟨s,f,h⟩:= D.exists_frames t
  obtain ⟨g,hg⟩:= tree.sync (fun e => Equiv.mulLeft (s e))
  refine ⟨fun e => (g (D.r e))⁻¹ * (s e * g (D.l e)),fun i x => f i x * g i,
    ⟨?_,?_⟩,?_⟩
  · intro i x y p hp
    dsimp only; rw [← mul_assoc,h.flat i p hp]
  · intro e x hx
    rw [mul_assoc,mul_inv_cancel_left,← mul_assoc,h.transition e hx]
  · intro e he
    dsimp only
    rw [show s e * g (D.l e) = g (D.r e) from hg e he,inv_mul_cancel]
public def rightFrame (s:E→ G):X→ G :=
  D.band.piece (fun e _ => (s e)⁻¹) (fun _ => 1)
lemma rightFrame_apply (s:E→ G) {x e} (hx:x ∈ D.band.part e) :
    D.rightFrame s x = (s e)⁻¹ :=
  D.band.piece_apply _ _ hx
lemma trace_of_label (s:E→ G) :
    ∃ t:Trace X G,
      t.Flat U (fun _ => 1) ∧ t.Flat V (D.rightFrame s) ∧ ∃ f,D.Frames t s f:= by
  obtain ⟨t,tu,tv⟩:= Trace.from_frames D.left.isOpen D.right.isOpen D.cover (D.rightFrame s) (by
    intro x hx
    obtain ⟨e,he⟩:= D.band.exists_mem hx
    filter_upwards [(D.band.open_part e).mem_nhds he] with y hy
    rw [D.rightFrame_apply s hy,D.rightFrame_apply s he])
  refine ⟨t,tu,tv,Sum.elim (fun _ _ => 1) (fun _ => D.rightFrame s),?_,?_⟩
  · rintro (a|b) x y p hp
    · exact tu p (hp.trans (D.left.sub _))
    · exact tv p (hp.trans (D.right.sub _))
  · intro e x hx
    change D.rightFrame s x * s e = 1
    rw [D.rightFrame_apply s hx,inv_mul_cancel]
variable {D} {t:Trace X G} {s:E→ G} {f:A ⊕ B→ X→ G}
lemma Frames.surj (h:D.Frames t s f) (tree:Tree D.l D.r T) (ht:∀ e ∈ T,s e = 1)
    (gen:Subgroup.closure (range s) = ⊤)
    (x y:X):Surjective (t.val (x:= x) (y:= y)):= by
  let P i z g:= ∃ p:πpath x z,t.val p = f i z * g
  let V i g:= ∀ z ∈ D.patch i,P i z g
  have step {i z g} (hz:z ∈ D.patch i):V i g ↔ P i z g:= by
    refine ⟨fun hv => hv z hz,?_⟩
    rintro ⟨p,hp⟩ z' hz'
    obtain ⟨q,hq⟩:= (D.patch_sc i).isPathConnected.joinedIn _ hz _ hz'
    refine ⟨p.trans (.mk q),?_⟩
    rw [t.mul,hp,← mul_assoc,h.flat i q (range_subset_iff.mpr hq)]
  have edge e g:V (D.l e) g ↔ V (D.r e) (s e * g):= by
    rw [step (D.band_left _ (D.point e).property),step (D.band_right _ (D.point e).property)]
    unfold P
    rw [← mul_assoc,h.transition e (D.point e).property]
  have same i j g:V i g ↔ V j g:= by
    have a:= tree.joins (fun i => V i g) (fun e he => by
      simpa [ht e he] using edge e g)
    exact ⟨a i trivial j trivial,a j trivial i trivial⟩
  obtain ⟨i,hi⟩:= D.covers_patch x
  obtain ⟨j,hj⟩:= D.covers_patch y
  have trans (a:G):∀ g,V i g ↔ V i (a * g):= by
    have ma:a ∈ Subgroup.closure (range s):= gen ▸ Subgroup.mem_top _
    induction ma using Subgroup.closure_induction with
    | mem _ m =>
      obtain ⟨e,rfl⟩:= m
      exact fun g => (same i _ _).trans ((edge e g).trans (same _ i _))
    | one => simp
    | mul a b _ _ ha hb => intro g; rw [mul_assoc,← ha,← hb]
    | inv a _ ha => intro g; simpa using (ha (a⁻¹ * g)).symm
  have full (g):V j g:= by
    rw [same j i,trans ((f i x)⁻¹ * g⁻¹),inv_mul_cancel_right,step hi]
    exact ⟨.refl x,by rw [t.refl,mul_inv_cancel]⟩
  intro a
  obtain ⟨p,hp⟩:= full ((f j y)⁻¹ * a) y hj
  exact ⟨p,hp.trans (mul_inv_cancel_left _ _)⟩
lemma Frames.factor (h:D.Frames t s f)
    {H:Type} [Group H] {t':Trace X H} {f':A ⊕ B→ X→ H} {s':E→ H}
    (h':D.Frames t' s' f')
    (φ:G →* H) (he:∀ e,φ (s e) = s' e) :
    ∃ g:X→ H,∀ x y (p:πpath x y),t'.val p * g x = g y * φ (t.val p):= by
  let c i x:= f' i x * (φ (f i x))⁻¹
  let g x:= c (D.vertex x) x
  have hg {i x} (hx:x ∈ D.patch i):g x = c i x:= by
    refine D.agree (f:= fun j => c j x) ?_ (D.vertex_mem x) hx
    intro e he'
    unfold c
    rw [← h.transition e he',← h'.transition e he',map_mul,he,
      mul_inv_rev,mul_assoc,mul_inv_cancel_left]
  refine ⟨g,path_induction _ ?_ ?_⟩
  · intro x y z p q hp hq
    rw [t'.mul,t.mul,map_mul,mul_assoc,hp,← mul_assoc,hq,mul_assoc]
  · intro x
    obtain ⟨i,hi⟩:= D.covers_patch x
    refine ⟨_,(D.open_patch i).mem_nhds hi,fun w y p hp => ?_⟩
    rw [hg (hp p.source_mem_range),hg (hp p.target_mem_range)]
    unfold c
    rw [← mul_assoc,h'.flat i p hp,← h.flat i p hp,map_mul,mul_inv_rev,mul_assoc,
      inv_mul_cancel_right]
variable {α:Type}
open Classical in
public def canonical (lab:↥(Tᶜ) ≃ α) (e:E):FreeGroup α :=
  if he:e ∈ Tᶜ then FreeGroup.of (lab ⟨e,he⟩) else 1
lemma tree_basis (tree:Tree D.l D.r T) (lab:↥(Tᶜ) ≃ α) :
    ∃ b:PathBasis X α,
      (∀ {x y} (p:Path x y),range p ⊆ U→ b.equiv (.mk p) = 1) ∧
      (∀ {e e' x y} (p:Path x y),range p ⊆ V →
        x ∈ D.band.part e→ y ∈ D.band.part e' →
        b.equiv (.mk p) = (canonical lab e')⁻¹ * canonical lab e):= by
  obtain ⟨t,tu,tv,f,h⟩:= D.trace_of_label (canonical lab)
  have surj:= h.surj tree (fun e m => by simp [canonical,m]) ?_
  swap
  · rw [eq_top_iff,← FreeGroup.closure_range_of]
    apply Subgroup.closure_mono
    rintro _ ⟨a,rfl⟩
    obtain ⟨⟨e,m⟩,rfl⟩:= lab.surjective a
    exact ⟨e,dif_pos m⟩
  have inj (x y:X):Injective (t.val (x:= x) (y:= y)):= by
    have:PathConnectedSpace X:= by
      refine ⟨⟨x⟩,fun a b => ?_⟩
      obtain ⟨⟨p⟩,-⟩:= surj a b 1
      exact ⟨p⟩
    obtain ⟨t',hi⟩:= Trace.exists_faithful x
    obtain ⟨s',f',h',k⟩:= D.normalized_frames tree t'
    obtain ⟨g,hg⟩:= h.factor h' (FreeGroup.lift fun a => s' (lab.symm a).val) (by
      intro e
      by_cases m:e ∈ T <;> simp [canonical,m]
      exact (k e m).symm)
    intro p q e
    apply hi
    apply mul_right_cancel (b:= g x)
    rw [hg,hg,e]
  refine ⟨⟨Equiv.ofBijective t.val ⟨inj _ _,surj _ _⟩,fun p q => t.mul p q⟩,
    fun p hp => (mul_one _).symm.trans (tu p hp),?_⟩
  intro e e' x y p hp hx hy
  have v:= tv p hp
  rw [D.rightFrame_apply _ hx,D.rightFrame_apply _ hy] at v
  exact (mul_inv_eq_iff_eq_mul.mp v)
variable (D)
include D in
lemma rank [ConnectedSpace X] [Finite A] [Finite B] [Finite E] :
    ∃ α:Type,Finite α ∧ Nonempty (PathBasis X α) ∧
      Nat.card α + (Nat.card A + Nat.card B) = 1 + Nat.card E:= by
  have:Nonempty (A ⊕ B):= ⟨D.vertex Classical.ofNonempty⟩
  obtain ⟨T,tree,c⟩:= exists_tree D.joins
  obtain ⟨b,-⟩:= tree_basis tree (Equiv.refl _)
  refine ⟨_,inferInstance,⟨b⟩,?_⟩
  rw [← Nat.card_sum,← c]
  have:= Set.ncard_add_ncard_compl T
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq]
  omega
end Split
end Bipartite
end OAT.Curves
end
end
end

-- Curves.Cover.Existence
section
section
noncomputable section
open Filter Topology Module
namespace OAT.Curves.Cover
variable {k:Type} [Field k] [IsAlgClosed k] {L:Line k}
variable (A:Cover L) {ι:k →+* ℂ}
lemma pt_mem_range (p:A.Pt ι) (h:A.z p ∈ Set.range ι) (a:A) :
    p a ∈ Set.range ι:= by
  obtain ⟨x,hx⟩:= h
  have hne:L.d.eval₂ (RingHom.id k) x ≠ 0:= by
    apply mt (congrArg ι)
    rw [Polynomial.hom_eval₂,hx,map_zero]
    exact (A.eval_isUnit p).ne_zero
  let g:A.Fiber (RingHom.id k) x→ A.Fiber ι (A.z p) :=
    fun q => ⟨q.val.map ι,(congrArg ι q.property).trans hx⟩
  have hg:Function.Injective g:= fun _ _ h =>
    Subtype.ext (Sol.ext fun b => ι.injective (congrArg (fun q => q.val b) h))
  have hc:= (A.card_fiber hne).trans (A.card_fiber (A.eval_isUnit p).ne_zero).symm
  obtain ⟨q,hq⟩:= ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,hc⟩).2 ⟨p,rfl⟩
  exact ⟨_,congrArg (fun r => r.val a) hq⟩
lemma algebraize_ground {f:A.Pt ι→ ℂ} (h:TameFn A.z f)
    (hf:∀ p,A.z p ∈ Set.range ι→ f p ∈ Set.range ι) :
    ∃ a:A,∀ p:A.Pt ι,p a = f p:= by
  let B:= A.map ι
  let e:Change ι A B:= A.change ι
  let g:B.Pt (RingHom.id ℂ) ≃ₜ A.Pt ι:= e.homeo rfl
  have hz p:A.z (g p) = B.z p:= e.z_homeo rfl p
  obtain ⟨b,hb⟩:= B.algebraize (h.comp g.continuous hz)
  have ge p a:g p a = p (e a):= e.homeo_apply rfl p a
  let:= ι.toAlgebra
  obtain ⟨r,hr⟩:= (Algebra.linearMap k ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ι.injective)
  have proj (x:ℂ) (hx:x ∈ Set.range ι):ι (r x) = x:= by
    obtain ⟨y,rfl⟩:= hx
    exact congrArg ι (DFunLike.congr_fun hr y)
  have aux (t:B):∃ a:A,∀ p,A.z (g p) ∈ Set.range ι→ g p a = ι (r (p t)):= by
    induction t using e.induction with
    | add t u ih ik =>
      obtain ⟨a,ha⟩:= ih
      obtain ⟨c,hc⟩:= ik
      exact ⟨a+c,fun p hp => by simp [ha _ hp,hc _ hp]⟩
    | smul x a =>
      refine ⟨r x • a,fun p hp => ?_⟩
      obtain ⟨y,hy⟩:= A.pt_mem_range (g p) hp a
      rw [Algebra.smul_def,map_mul,Sol.commutes,Algebra.smul_def,map_mul,Sol.commutes,
        ← ge,← hy,RingHom.id_apply,mul_comm x]
      change _ = ι (r (y • x))
      rw [map_smul,smul_eq_mul,map_mul,mul_comm]
  obtain ⟨a,ha⟩:= aux b
  have he:e a = b:= by
    refine B.eq_of_eval (RingHom.id ℂ) (Set.infinite_range_of_injective ι.injective)
      fun p hp => ?_
    rw [← hz] at hp
    rw [← ge,ha p hp,hb p]
    exact proj _ (hf _ hp)
  refine ⟨a,fun q => ?_⟩
  obtain ⟨p,rfl⟩:= g.surjective q
  rw [ge,he]
  exact hb p
theorem existsUnique_pull {A B:Cover L} (f:B.Pt ι→ A.Pt ι)
    (hf:Continuous f) (hz:∀ p,A.z (f p) = B.z p) :
    ∃! g:A →ₐ[L.R] B,pull g = f:= by
  choose g hg using fun a => B.algebraize_ground ((A.tame_eval ι a).comp hf hz)
    (fun p hp => A.pt_mem_range (f p) ((hz p).symm ▸ hp) a)
  change ∀ a p,p (g a) = f p a at hg
  let G:A →ₐ[L.R] B:= {
    toFun:= g
    map_one':= B.pt_ext ι fun p => by simp [hg]
    map_mul':= fun _ _ => B.pt_ext ι fun p => by simp [hg]
    map_zero':= B.pt_ext ι fun p => by simp [hg]
    map_add':= fun _ _ => B.pt_ext ι fun p => by simp [hg]
    commutes':= fun r => B.pt_ext ι fun p => by
      have e:A.res (f p) = B.res p:= L.sol_ext (hz p)
      rw [hg]; exact DFunLike.congr_fun e r }
  have h:pull G = f:= funext fun p => Sol.ext fun a => hg a p
  exact ⟨G,h,fun _ e => pull_injective ι (Eq.trans e h.symm)⟩
open MumfordTate.M.RH in
theorem Clopen.assemblyStep:Clopen where
  exists_idempotent A ι S h:= by
    classical
    let f (p:A.Pt ι):ℂ:= if p ∈ S then 1 else 0
    have hf:TameFn A.z f:= by
      constructor
      · intro s x hs _
        by_cases hx:s x ∈ S
        · exact analyticAt_const.congr ((hs.eventually (h.2.eventually_mem hx)).mono
            fun _ h => (if_pos h).symm)
        · exact analyticAt_const.congr ((hs.eventually (h.1.isOpen_compl.eventually_mem hx)).mono
            fun _ h => (if_neg h).symm)
      · intro s x _
        refine (Moderate.const (1:ℂ)).of_isBigO (.of_bound 1 (.of_forall fun y => ?_))
        by_cases hy:s y ∈ S <;> simp [f,hy]
    have hr (p:A.Pt ι):f p ∈ Set.range ι:= by
      by_cases hp:p ∈ S
      · exact ⟨1,by simp [f,hp]⟩
      · exact ⟨0,by simp [f,hp]⟩
    obtain ⟨a,ha⟩:= A.algebraize_ground hf (fun p _ => hr p)
    exact ⟨a,A.pt_ext ι fun p => by by_cases hp:p ∈ S <;> simp [ha,f,hp],
      fun p => by simp [ha,f]⟩
end OAT.Curves.Cover
namespace OAT.Curves
namespace Line
lemma baseEval_ext {L:Line ℂ} {r s:L.R}
    (h:∀ z,L.baseEval z r = L.baseEval z s):r = s:= by
  refine sub_eq_zero.mp (L.zero_of_eval (RingHom.id ℂ) Set.infinite_univ
    (fun z _ hz => ?_))
  rw [map_sub]
  exact sub_eq_zero.mpr (h ⟨z,mt (L.mem_poles ..).mp hz.ne_zero⟩)
open MumfordTate.M.RH in
lemma unit_of_eval_ne {L:Line ℂ} {r:L.R} (h:∀ z,L.baseEval z r ≠ 0) :
    IsUnit r:= by
  have ht:TameFn Subtype.val (fun z => (L.baseEval z r)⁻¹):= by
    constructor
    · intro s a hs ha
      exact ((L.tame_baseEval r).hol hs ha).inv (h _)
    · intro s a ha
      refine .of_meromorphicAt (L.meromorphicAt_eval (s:= L.baseEval ∘ s) ?_ r).inv
      simpa using! ha
  obtain ⟨t,e⟩:= L.rational ht
  exact isUnit_iff_exists_inv.mpr ⟨t,baseEval_ext (fun z => by simp [e,h])⟩
end Line
namespace Realization
variable (L:Line ℂ) {X:Type} [TopologicalSpace X]
public structure Model where
  proj:X→ L.Base
  fin:FinCovering proj
  sep:Kernel.SeparatorClaim.{0}
namespace Model
variable {L} (m:Model L (X:= X))
public def A:Type:= ↥(tameAlgebra (Subtype.val ∘ m.proj))
public instance:CommRing m.A:= by unfold A; infer_instance
public def ev (x:X):m.A →+* ℂ where
  toFun a:= a.val x
  map_one':= rfl
  map_zero':= rfl
  map_add' _ _:= rfl
  map_mul' _ _:= rfl
lemma ext {a b:m.A} (h:∀ x,m.ev x a = m.ev x b):a = b :=
  Subtype.ext (funext h)
public instance:Algebra L.R m.A:= RingHom.toAlgebra {
  toFun r:= ⟨_,(L.tame_baseEval r).comp m.fin.covering.continuous (fun _ => rfl)⟩
  map_one':= m.ext fun x => map_one (L.baseEval (m.proj x))
  map_zero':= m.ext fun x => map_zero (L.baseEval (m.proj x))
  map_add' a b:= m.ext fun x => map_add (L.baseEval (m.proj x)) a b
  map_mul' a b:= m.ext fun x => map_mul (L.baseEval (m.proj x)) a b }
lemma ev_algebraMap (x:X) (r:L.R) :
    m.ev x (algebraMap L.R m.A r) = L.baseEval (m.proj x) r:= rfl
public instance (y:L.Base):Fintype (Pfiber m.proj y) :=
  letI:= m.fin.finite y
  Fintype.ofFinite _
open MumfordTate.M.RH in
lemma separates (y:L.Base) [DecidableEq (Pfiber m.proj y)] (i:Pfiber m.proj y) :
    ∃ a:m.A,∀ j:Pfiber m.proj y,m.ev j.val a = if j = i then 1 else 0:= by
  have hp:= m.fin.covering
  let T:= Covering.action hp
  obtain ⟨F,hi,hj,hF,d,B,-,hB⟩:= m.sep T.act T.act_refl (fun p q => Equiv.ext (T.act_trans p q)) y i
  let f (x:X):= F (m.proj x) ⟨x,rfl⟩
  have e z (j:Pfiber m.proj z):f j.val = F z j:= by
    obtain ⟨j,hj⟩:= j
    change m.proj j = z at hj
    subst z
    rfl
  have hf:TameFn (Subtype.val ∘ m.proj) f:= by
    constructor
    · intro s a hs h
      refine ((hF (m.proj (s a)) ⟨s a,rfl⟩).comp (x:= a) (f:= (Subtype.val ∘ m.proj) ∘ s) h).congr ?_
      filter_upwards [hs.eventually (hp.eventually_monodromy_direct (s a))] with z hz
      refine (congrArg (fun b => F b ((T.act (direct (m.proj (s a)) b)) ⟨s a,rfl⟩))
        (toU_coe (m.proj (s z)))).trans ?_
      exact (e _ _).symm.trans (congrArg (fun q => f q.val) hz)
    · intro s a h
      refine ((Moderate.const B).mul (((Moderate.const 1).add
        (Moderate.of_meromorphicAt h).norm).pow d)).of_isBigO
        (.of_bound 1 (.of_forall fun z => ?_))
      rw [one_mul]
      exact (hB _ _).trans (le_abs_self _)
  refine ⟨⟨f,hf⟩,fun j => (e _ j).trans ?_⟩
  split_ifs with h
  · rw [h,hi]
  · exact hj _ h
lemma trace_exists :
    ∃ t:m.A →ₗ[L.R] L.R,∀ a y,
      L.baseEval y (t a) = ∑ x:Pfiber m.proj y,m.ev x.val a:= by
  have aux (a:m.A):∃ r,∀ y,L.baseEval y r = ∑ x:Pfiber m.proj y,m.ev x.val a:= by
    simpa only [finsum_eq_sum_of_fintype] using!
      L.rational ((show TameFn _ (fun x => m.ev x a) from a.property).trace m.fin)
  choose t ht using aux
  refine ⟨⟨⟨t,?_⟩,?_⟩,ht⟩
  · intro a b
    exact Line.baseEval_ext fun y => by simp [ht,Finset.sum_add_distrib]
  · intro r a
    refine Line.baseEval_ext fun y => ?_
    rw [smul_eq_mul,map_mul,ht,ht,Algebra.smul_def,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul,ev_algebraMap,show m.proj x.val = y from x.property]
    rfl
lemma injection (y:L.Base) :
    ∃ t:m.A →ₗ[L.R] (Pfiber m.proj y→ L.R),Function.Injective t:= by
  classical
  obtain ⟨t,ht⟩:= m.trace_exists
  choose b hb using m.separates y
  let G:= Matrix.of fun i j => t (b i * b j)
  have hG:G.det ≠ 0:= by
    have h:(L.baseEval y).toRingHom.mapMatrix G = 1:= by
      ext i j
      simp [G,ht,hb,Matrix.one_apply]
      simp [eq_comm]
    apply mt (congrArg (L.baseEval y).toRingHom)
    rw [RingHom.map_det,h,Matrix.det_one,map_zero]
    exact one_ne_zero
  let mul (a:m.A):m.A →ₗ[L.R] m.A :=
    { toFun:= fun z => a * z
      map_add':= mul_add a
      map_smul':= fun r z => mul_smul_comm r a z }
  refine ⟨LinearMap.pi (fun i => t.comp (mul (b i))),
    (injective_iff_map_eq_zero _).mpr fun a ha => ?_⟩
  have hk i:t (b i * a) = 0:= congrFun ha i
  have aux (z:L.Base) (hz:L.baseEval z G.det ≠ 0) (x:Pfiber m.proj z) :
      m.ev x.val a = 0:= by
    let e:= (Covering.action m.fin.covering).act (direct y z)
    let M:= Matrix.of fun i j => m.ev (e j).val (b i)
    have hg:(L.baseEval z).toRingHom.mapMatrix G = M * M.transpose:= by
      ext i j
      simp [G,ht,Matrix.mul_apply,M]
      rw [← e.sum_comp]
    change (L.baseEval z).toRingHom G.det ≠ 0 at hz
    rw [RingHom.map_det,hg,Matrix.det_mul] at hz
    obtain ⟨j,rfl⟩:= e.surjective x
    by_contra h
    apply (left_ne_zero_of_mul hz)
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun k => m.ev (e k).val a,
      mt (congrFun · j) h,?_⟩
    funext i
    have h:= ht (b i * a) z
    rw [hk,map_zero,← e.sum_comp] at h
    simp only [map_mul] at h
    exact h.symm
  apply m.ext
  intro x
  obtain ⟨u,hu⟩:= m.separates (m.proj x) ⟨x,rfl⟩
  have h:t (u * a) = 0:= by
    suffices G.det * t (u * a) = 0 from (mul_eq_zero.mp this).resolve_left hG
    refine Line.baseEval_ext fun z => ?_
    rw [map_zero,map_mul,mul_eq_zero,ht]
    refine or_iff_not_imp_left.mpr fun hz => Finset.sum_eq_zero fun i _ => ?_
    rw [map_mul,aux z hz i,mul_zero]
  simpa [h,hu] using (ht (u * a) (m.proj x)).symm
public instance:Module.Finite L.R m.A :=
  let ⟨t,ht⟩:= m.injection (toU _ 0)
  .of_injective t ht
public instance:Module.Free L.R m.A :=
  let ⟨t,ht⟩:= m.injection (toU _ 0)
  Free.of_equiv (LinearEquiv.ofInjective t ht).symm
public def pt (y:L.Base) (x:Pfiber m.proj y) :
    Sol (L.baseEval y).toRingHom m.A where
  toRingHom:= m.ev x.val
  commutes' r:= (m.ev_algebraMap _ _).trans
    (congrArg (fun z => L.baseEval z r) x.property)
lemma splitting (y:L.Base):Sol.IsSplitting (m.pt y):= by
  classical
  have hi:Function.Injective (m.pt y):= by
    intro x x' h
    obtain ⟨a,ha⟩:= m.separates y x'
    by_contra hne
    have e:m.ev x.val a = m.ev x'.val a:= DFunLike.congr_fun h a
    rw [ha,ha,if_neg hne,if_pos rfl] at e
    exact zero_ne_one e
  have:= Sol.finite (A:= m.A) (L.baseEval y).toRingHom
  let:= Fintype.ofFinite (Sol (L.baseEval y).toRingHom m.A)
  refine .of_injective hi (le_antisymm
    ((Fintype.card_le_of_injective _ hi).trans (Sol.card_le _)) ?_)
  obtain ⟨_,ht⟩:= m.injection y
  simpa using LinearMap.finrank_le_finrank_of_injective ht
public instance:Algebra.Etale L.R m.A:= by
  let b:= Module.finBasis L.R m.A
  rw [EtaleTrace.etale_iff_discr b]
  refine Line.unit_of_eval_ne fun y => ?_
  have hs:= m.splitting y
  have h:= hs.reindex (Fintype.equivFinOfCardEq hs.card).symm
  change (L.baseEval y).toRingHom _ ≠ 0
  rw [h.discr b]
  exact pow_ne_zero _ ((Sol.IsSplitting.iff_isUnit_det b).mp h).ne_zero
lemma realizes :
    ∃ C:Cover L,∃ e:X ≃ₜ C.Pt (RingHom.id ℂ),∀ x,C.z (e x) = m.proj x:= by
  let C:= Cover.ofRing L m.A
  let f (x:X):C.Pt (RingHom.id ℂ):= {
    toRingHom:= m.ev x
    commutes' r:= by
      rw [IsScalarTower.algebraMap_apply ℂ L.R C]
      exact (m.ev_algebraMap x _).trans ((L.baseEval _).commutes _) }
  have hz x:C.z (f x) = m.proj x :=
    (m.ev_algebraMap x _).trans (L.baseEval_t _)
  have hz':IsLocalHomeomorph (Subtype.val ∘ m.proj) :=
    ((isOpen_U _).isOpenEmbedding_subtypeVal.isLocalHomeomorph).comp
      m.fin.covering.isLocalHomeomorph
  have hc:Continuous f :=
    (Sol.continuous_iff f).mpr fun a => (show TameFn (Subtype.val ∘ m.proj)
      (fun x => f x a) from (a:m.A).property).continuous hz'
  have hf:Function.Bijective f:= by
    constructor
    · intro x y h
      have e:m.proj x = m.proj y:= Subtype.ext (by rw [← hz,← hz,h])
      have:(⟨x,e⟩:Pfiber m.proj (m.proj y)) = ⟨y,rfl⟩ :=
        (m.splitting _).injective (Sol.ext fun a => DFunLike.congr_fun h a)
      exact congrArg Subtype.val this
    · intro q
      let y:L.Base:= C.proj _ q
      have r:C.res q = L.baseEval y:= L.sol_ext (L.baseEval_t y).symm
      let q':Sol (L.baseEval y).toRingHom m.A :=
        ⟨q.toRingHom,fun r₀ => DFunLike.congr_fun r r₀⟩
      obtain ⟨x,hx⟩:= (m.splitting y).bijective.2 q'
      exact ⟨x.val,Sol.ext fun a => DFunLike.congr_fun hx a⟩
  rw [← show C.z ∘ f = Subtype.val ∘ m.proj from funext hz] at hz'
  have ho:= (hz'.of_comp (C.isLocalHomeomorph_z _) hc).isOpenMap
  exact ⟨C,IsHomeomorph.homeomorph f ⟨hc,ho,hf⟩,hz⟩
end Model
theorem exists_cover_complex (hs:Kernel.SeparatorClaim.{0}) (p:X→ L.Base) (hp:FinCovering p) :
    ∃ C:Cover L,∃ e:X ≃ₜ C.Pt (RingHom.id ℂ),∀ x,C.z (e x) = p x :=
  Model.realizes ⟨p,hp,hs⟩
end Realization
end OAT.Curves
end
end
end

-- Curves.Cover.Perfect
section
section
noncomputable section
open Filter Topology Asymptotics OAT.Curves OAT.MumfordTate.M.RH
namespace OAT.MumfordTate.M.RH
variable {S:Finset ℂ} {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
lemma moderate_branch_of_moderate_deriv
    {a:ℂ} {x:U S} {y:ℂ→ U S} {f:∀ z,πpath x (y z)→ E}
    {g:ℂ→ ℝ} (hg:Moderate g a)
    (h:∀ᶠ z in 𝓝[≠] a,ContinuousAt y z ∧ ∀ p:πpath x (y z),∃ d,
      HasDerivAt (fun w => f w (p.trans (direct (y z) (y w)))) d z ∧
      ‖z - a‖ * ‖d‖ ≤ g z) :
    ∃ p:∀ z,πpath x (y z),Moderate (fun z => f z (p z)) a:= by
  obtain ⟨n,hn⟩:= hg
  obtain ⟨C,hC⟩:= hn.bound
  let t:ℤ:= -n
  refine (moderate_branch (K:= max C ‖(t:ℂ)‖)
    (f:= fun z p => (f z p,(z - a) ^ t)) (a:= a) ?_).imp (fun _ hp =>
    hp.of_isBigO (.of_bound 1 (.of_forall fun z => by
      rw [one_mul,Prod.norm_def]; exact le_max_left ..)))
  filter_upwards [h,hC,self_mem_nhdsWithin] with z hh hc hz
  refine ⟨hh.1,fun p => ?_⟩
  obtain ⟨d,hd,hd'⟩:= hh.2 p
  have hnz:= sub_ne_zero.mpr hz
  have hD:= (hasDerivAt_zpow t _ (.inl hnz)).comp (h:= fun z => z - a) z
    ((hasDerivAt_id' z).sub_const a)
  rw [mul_one] at hD
  refine ⟨_,hd.prodMk hD,?_⟩
  rw [Prod.norm_def,mul_max_of_nonneg _ _ (norm_nonneg _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show ‖(z - a) ^ t‖ ≤ _ from le_max_right ..)
    ((norm_nonneg _).trans (le_max_right ..)))
  apply max_le
  · rw [inv_pow,← zpow_natCast,← zpow_neg] at hc
    exact hd'.trans ((le_abs_self _).trans (hc.trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))))
  change ‖z - a‖ * ‖(t:ℂ) * (z - a) ^ (t - 1)‖ ≤ _
  rw [← norm_mul,mul_left_comm,← zpow_one_add₀ hnz,add_sub_cancel,norm_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)
end OAT.MumfordTate.M.RH
namespace OAT.Curves
lemma TameFn.of_deriv {S:Finset ℂ} {X:Type} [TopologicalSpace X]
    {p:X→ U S} (hp:FinCovering p) {f g:X→ ℂ}
    (hg:TameFn (Subtype.val ∘ p) g)
    (hd:∀ (s:ℂ→ X) (z:ℂ),ContinuousAt s z →
      AnalyticAt ℂ ((Subtype.val ∘ p) ∘ s) z →
      AnalyticAt ℂ (f ∘ s) z ∧ HasDerivAt (f ∘ s)
        (g (s z) * deriv ((Subtype.val ∘ p) ∘ s) z) z) :
    TameFn (Subtype.val ∘ p) f:= by
  refine ⟨fun hs h => (hd _ _ hs h).1,fun {s a} hy => ?_⟩
  let y:= p ∘ s
  let b:= Subtype.val ∘ y
  change MeromorphicAt b a at hy
  have hne (z):Nonempty (Pfiber p (y z)):= ⟨⟨s z,rfl⟩⟩
  have:= hp.finite
  choose x hx using fun z => Finite.exists_max fun i:Pfiber p (y z) => ‖g i‖
  have mg:Moderate (fun z => g (x z)) a:= hg.growth (s:= fun z => (x z).val) <| by
    convert! hy using 1; exact funext fun z => congrArg Subtype.val (x z).property
  have m:= (Moderate.of_continuousAt (a:= a)
    ((continuousAt_id.sub_const a).norm)).mul
    (mg.norm.mul (Moderate.of_meromorphicAt hy.deriv).norm)
  let T:= Covering.action hp.covering
  let:= Fintype.ofFinite (Pfiber p (y a))
  let F (z) (q:πpath (y a) (y z)) (i):= f (T.act q i)
  suffices ∃ q:∀ z,πpath (y a) (y z),Moderate (fun z => F z (q z)) a by
    obtain ⟨q,hq⟩:= this
    refine hq.of_isBigO (.of_bound 1 (.of_forall fun z => ?_))
    rw [one_mul]
    simpa only [F,Equiv.apply_symm_apply] using!
      norm_le_pi_norm (F z (q z)) ((T.act (q z)).symm ⟨s z,rfl⟩)
  apply moderate_branch_of_moderate_deriv m
  filter_upwards [hy.eventually_analyticAt] with z hz
  have cy:ContinuousAt y z:= tendsto_subtype_rng.mpr hz.continuousAt
  refine ⟨cy,fun q => ⟨fun i => g (T.act q i) * deriv b z,hasDerivAt_pi.mpr (fun i => ?_),?_⟩⟩
  · simp_rw [F,T.act_trans]
    let r w:= (T.act (direct (y z) (y w)) (T.act q i)).val
    have rz:r z = T.act q i:= by simp [r]
    have cr:ContinuousAt r z:= by
      rw [ContinuousAt,rz]
      exact (hp.covering.tendsto_monodromy_direct _).comp cy
    have he:= hd r z cr
    rw [rz,show (Subtype.val ∘ p) ∘ r = b from
      funext fun w => congrArg Subtype.val (T.act (direct _ (y w)) (T.act q i)).property] at he
    exact (he hz).2
  · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    intro i
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hx ..) (norm_nonneg _)
namespace Cover
open Analytic KaehlerDifferential
variable {L:Line ℂ} (A:Cover L)
lemma primitive_tame (a:A) {f:A.Pt (RingHom.id ℂ)→ ℂ} {hf:∀ p,HolAt f p}
    (h:OneForm.d f hf = oneForm (RingHom.id ℂ) (A.ω a)):TameFn A.z f:= by
  refine TameFn.of_deriv (A.proj_finCovering (RingHom.id ℂ)) (A.tame_eval (RingHom.id ℂ) a) fun s z hs hz => ?_
  have h2:HolAt s z:= (A.regAt_z_iff hs).mp (holAt_iff.mpr hz)
  have han:= ((hf _).comp h2).analyticAt
  refine ⟨han,?_⟩
  have hd:= han.differentiableAt.hasDerivAt
  rw [← OneForm.d_eval f hf h2,h,ω_apply,oneForm_eval_smul,oneForm_eval_D _ h2] at hd
  exact hd
section
variable {k:Type} [Field k] {M:Line k} (B:Cover M) (σ:k →+* ℂ)
theorem oneForm_ω_eval (a:B) (x:B.Pt σ) :
    (oneForm σ (B.ω a)).eval (B.chart σ x).symm (B.z x) = x a:= by
  have hz:= B.z_mem_chart_target σ x
  rw [ω_apply,oneForm_eval_smul,oneForm_eval_D _ ((B.chart σ x).symm.regAt hz),
    chart_symm_z]
  have h:(fun t => (B.chart σ x).symm t B.t) =ᶠ[𝓝 (B.z x)] id :=
    ((B.chart σ x).open_target.eventually_mem hz).mono fun _ ht => B.z_chart_symm σ x ht
  rw [h.deriv_eq,deriv_id,mul_one]
theorem oneForm_injective:Function.Injective (oneForm σ (A:= B)):= by
  rintro s t h
  obtain ⟨a,rfl⟩:= B.ω.surjective s
  obtain ⟨b,rfl⟩:= B.ω.surjective t
  exact congrArg B.ω (B.pt_ext σ fun p => by rw [← oneForm_ω_eval,h,oneForm_ω_eval])
end
variable [IsAnalyticCurve (A.Pt (RingHom.id ℂ))] [ConnectedSpace (A.Pt (RingHom.id ℂ))] (x:A.Pt (RingHom.id ℂ))
theorem integral_injective:Function.Injective (HdR.integral x):= by
  refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
  obtain ⟨s,rfl⟩:= classOf_surjective _ _ c
  obtain ⟨a,rfl⟩:= A.ω.surjective s
  obtain ⟨f,hf,he⟩:= exists_primitive x (oneForm (RingHom.id ℂ) (A.ω a))
    (fun γ => DFunLike.congr_fun hc γ)
  obtain ⟨b,hb⟩:= A.algebraize (A.primitive_tame _ he)
  obtain rfl:= funext hb
  rw [classOf_eq_zero]
  exact ⟨b,A.oneForm_injective (RingHom.id ℂ) (by rw [oneForm_D]; exact he)⟩
theorem integral_bijective [FreeCover]:Function.Bijective (HdR.integral x):= by
  obtain ⟨hf,he⟩:= FreeCover.loopChar A (RingHom.id ℂ) x
  have:= Module.Finite.of_injective _ (A.integral_injective x)
  refine ⟨A.integral_injective x,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective (A.integral_injective x)) ?_)
    ).mp (A.integral_injective x)⟩
  have:= x.toRingHom.domain_nontrivial
  let f:= (classOf ℂ A).comp (A.ω.toLinearMap.restrictScalars ℂ)
  have h:= A.irregularity_le _ (L.mem_poles (RingHom.id ℂ)) f fun a ha => by
    obtain ⟨b,hb⟩:= (classOf_eq_zero (A.ω a)).mp ha
    exact ⟨b,A.ω.injective (by rw [ω_δ,hb])⟩
  rw [mul_sub,mul_one,← Nat.cast_mul] at h
  omega
end Cover
theorem PerfectCover.assemblyStep [FreeCover]:PerfectCover where
  bijective:= fun B _ _ x => B.integral_bijective x
end OAT.Curves
end
end
end

-- Curves.Paths.Pieces
section
section
noncomputable section
open Set Topology Filter Function
open scoped unitInterval
namespace OAT.Curves.Bipartite
variable {X Y A B:Type} [TopologicalSpace X] [TopologicalSpace Y]
    {U:Set X}
namespace Parts
public def single (ou:IsOpen U) (h:ContractibleSpace U):Parts U Unit where
  part _:= U
  open_part _:= ou
  contractible _:= h
  unique _ _:= Subsingleton.elim ..
  union:= Set.iUnion_const _
public def reindex (P:Parts U A) (e:A ≃ B):Parts U B where
  part j:= P.part (e.symm j)
  open_part _:= P.open_part _
  contractible _:= P.contractible _
  unique h h':= e.symm.injective (P.unique h h')
  union:= (e.symm.surjective.iUnion_comp P.part).trans P.union
public def sigma {s:A→ Set X} {β:A→ Type} (P:∀ i,Parts (s i) (β i))
    (u:∀ {x i j},x ∈ s i→ x ∈ s j→ i = j)
    (e:(⋃ i,s i) = U):Parts U (Σ i,β i) where
  part a:= (P a.1).part a.2
  open_part a:= (P a.1).open_part a.2
  contractible a:= (P a.1).contractible a.2
  unique:= by
    rintro x ⟨i,a⟩ ⟨j,b⟩ hx hx'
    obtain rfl:i = j:= u ((P i).sub _ hx) ((P j).sub _ hx')
    cases (P i).unique hx hx'
    rfl
  union:= by rw [iUnion_sigma]; simp_rw [Parts.union]; exact e
public def image (P:Parts U A) {f:X→ Y} (h:IsOpenEmbedding f)
    {V:Set Y} (e:f '' U = V):Parts V A where
  part i:= f '' P.part i
  open_part i:= h.isOpenMap _ (P.open_part i)
  contractible i :=
    have:= P.contractible i
    (h.toIsEmbedding.homeomorphImage _).symm.contractibleSpace
  unique:= by
    rintro x i j ⟨z,hz,rfl⟩ ⟨w,hw,e⟩
    cases h.injective e
    exact P.unique hz hw
  union:= by rw [← image_iUnion,P.union,e]
public def prod [ContractibleSpace X] [DiscreteTopology Y]:Parts (univ:Set (X × Y)) Y where
  part y:= Prod.snd ⁻¹' {y}
  open_part _:= (isOpen_discrete _).preimage continuous_snd
  contractible y:= Homeomorph.contractibleSpace (Y:= X) {
    toFun p:= p.val.1
    invFun x:= ⟨(x,y),rfl⟩
    left_inv p:= Subtype.ext (Prod.ext rfl p.property.symm)
    right_inv _:= rfl
    continuous_toFun:= continuous_subtype_val.fst
    continuous_invFun:= (continuous_id.prodMk continuous_const).subtype_mk _
  }
  unique h h':= Eq.trans (Eq.symm h) h'
  union:= eq_univ_of_forall fun p => mem_iUnion.mpr ⟨p.2,rfl⟩
lemma of_cover [LocallyPathConnectedSpace X] (ou:IsOpen U) (ct:ContractibleSpace U)
    {f:Y→ X} (hc:Continuous f) (h:IsCoveringMapOn f U)
    {x} (hx:x ∈ U) :
    Nonempty (Parts (f ⁻¹' U) (Pfiber f x)):= by
  let x':U:= ⟨x,hx⟩
  have:= ou.locallyPathConnectedSpace
  have c:= h.isCoveringMap_restrictPreimage U
  have:= (c x').discreteTopology_fiber
  obtain ⟨e,-⟩:= Covering.trivial_of_simplyConnected c x'
  let r:Pfiber (U.restrictPreimage f) x' ≃ Pfiber f x :=
    { toFun:= fun y => ⟨y.val.val,congrArg Subtype.val y.property⟩
      invFun:= fun y => ⟨⟨y.val,show f y.val ∈ U by rw [show f y.val = x from y.property]; exact hx⟩,
        Subtype.ext y.property⟩
      left_inv _:= rfl
      right_inv _:= rfl }
  refine ⟨(prod.reindex r).image ((ou.preimage hc).isOpenEmbedding_subtypeVal.comp
    e.symm.isOpenEmbedding) ?_⟩
  rw [image_comp,image_univ,e.symm.surjective.range_eq,image_univ,Subtype.range_val]
lemma preimage [LocallyPathConnectedSpace X] [Finite A] (P:Parts U A)
    {f:Y→ X} (hc:Continuous f) (h:IsCoveringMapOn f U)
    (hf:∀ x ∈ U,Finite (Pfiber f x)) :
    ∃ B:Type,Finite B ∧ Nonempty (Parts (f ⁻¹' U) B) ∧
      ∀ d,(∀ x ∈ U,Nat.card (Pfiber f x) = d)→ Nat.card B = Nat.card A * d:= by
  choose x hx using fun a => (P.path a).nonempty
  let Q:= fun a => Classical.choice (of_cover (P.open_part a) (P.contractible a) hc
    (h.mono (P.sub a)) (hx a))
  have:∀ a,Finite (Pfiber f (x a)):= fun a => hf _ (P.sub a (hx a))
  refine ⟨Σ a,Pfiber f (x a),inferInstance,
    ⟨sigma Q (fun h₁ h₂ => P.unique h₁ h₂) (by rw [← preimage_iUnion,P.union])⟩,
    fun d hd => ?_⟩
  let:= Fintype.ofFinite A
  rw [Nat.card_sigma]
  simp [hd _ (P.sub _ (hx _)),Nat.card_eq_fintype_card]
end Parts
lemma contractible_via (f:C(X,Y)) (g:C(Y,X)) [ContractibleSpace Y]
    (h:(ContinuousMap.id X).Homotopic (g.comp f)):ContractibleSpace X:= by
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨x,e⟩:= ((id_nullhomotopic Y).comp_left f).comp_right g
  exact ⟨x,h.trans e⟩
lemma Parts.of_basin (S:A→ Set X)
    (ct:∀ a,ContractibleSpace (S a))
    (uniq:∀ {x a b},x ∈ S a→ x ∈ S b→ a = b)
    (H:C(I × X,X)) (h0:∀ x,H (0,x) = x)
    (h1:∀ x,∃ a,S a ∈ 𝓝 (H (1,x)))
    (stay:∀ a,∃ x ∈ S a,H (1,x) ∈ S a) :
    Nonempty (Parts (univ:Set X) A):= by
  choose k hk' using h1
  have hk x:= mem_of_mem_nhds (hk' x)
  have endc:Continuous (fun x => H (1,x)) :=
    H.continuous.comp (continuous_const.prodMk continuous_id)
  have kl:IsLocallyConstant k:= by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [endc.continuousAt (hk' x)] with z hz
    exact uniq (hk z) hz
  let P a:= {x | k x = a}
  refine ⟨⟨P,fun a => kl {a},?_,fun h h' => Eq.trans (Eq.symm h) h',
    eq_univ_of_forall (fun x => mem_iUnion.mpr ⟨k x,rfl⟩)⟩⟩
  intro a
  obtain ⟨x,hx,hx'⟩:= stay a
  have:= ct a
  have spa:S a ⊆ P a:= fun _ hy =>
    ((kl.comp_continuous (show Continuous (Subtype.val:S a→ X) from continuous_subtype_val)).apply_eq_of_preconnectedSpace
      ⟨_,hy⟩ ⟨x,hx⟩).trans (uniq (hk x) hx')
  have hit (x:P a):H (1,x) ∈ S a:= by have h:= hk x.val; rwa [show k x.val = a from x.property] at h
  have maps (p:I × P a):H (p.1,p.2) ∈ P a:= by
    have hc:Continuous (fun t => H (t,p.2)) :=
      H.continuous.comp (continuous_id.prodMk continuous_const)
    exact ((kl.comp_continuous hc).apply_eq_of_preconnectedSpace p.1 1).trans
      (spa (hit p.2))
  let f:C(P a,S a):= ⟨_,(endc.comp continuous_subtype_val).subtype_mk hit⟩
  refine contractible_via f ⟨inclusion spa,continuous_inclusion _⟩ ⟨⟨⟨_,
    (H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk maps⟩,
      fun x => Subtype.ext (h0 x.val),fun x => rfl⟩⟩
lemma lift_stationary {f:X→ Y} {s:Set Y} (hc:Continuous f)
    (hs:IsOpen s) (hf:IsCoveringMapOn f s)
    (h:C(I × X,Y)) (h0:∀ x,h (0,x) = f x)
    (hm:∀ t x,f x ∈ s→ h (t,x) ∈ s)
    (hid:∀ x,f x ∉ s→ ∀ᶠ z in 𝓝 x,∀ t,h (t,z) = f z) :
    ∃ H:C(I × X,X),(∀ x,H (0,x) = x) ∧ (∀ t x,f (H (t,x)) = h (t,x)) ∧
      ∀ t x,f x ∉ s→ H (t,x) = x:= by
  classical
  let u:= f ⁻¹' s
  have c:= hf.isCoveringMap_restrictPreimage s
  let a:C(I × u,s) :=
    ⟨_,(h.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk
      (fun p => hm _ _ p.2.property)⟩
  let b:C(I × u,u):= c.liftHomotopy a (.id _) (fun x => Subtype.ext (h0 x))
  have b0 x:b (0,x) = x:= c.liftHomotopy_zero ..
  have bl t x:f (b (t,x)) = h (t,x.val) :=
    congrArg Subtype.val (congrFun (c.liftHomotopy_lifts a (.id _) _) _)
  have fix t (x:u) (hx:∀ t,h (t,x.val) = f x.val):b (t,x) = x :=
    (c.const_of_comp (g:= fun t => b (t,x))
      (b.continuous.comp (continuous_id.prodMk continuous_const))
      (fun _ _ => Subtype.ext (by simp only [restrictPreimage_coe,bl,hx])) t 0).trans (b0 x)
  let H (p:I × X):= if hp:f p.2 ∈ s then (b (p.1,⟨p.2,hp⟩)).val else p.2
  have cont:Continuous H:= by
    rw [continuous_iff_continuousAt]
    rintro ⟨t,x⟩
    by_cases hx:f x ∈ s
    · have e:H ∘ Prod.map id Subtype.val = Subtype.val ∘ b:= by
        funext p; exact dif_pos p.2.property
      exact (IsOpenEmbedding.id.prodMap (hs.preimage hc).isOpenEmbedding_subtypeVal).continuousAt_iff.mp
        (show ContinuousAt (H ∘ Prod.map id Subtype.val) (t,(⟨x,hx⟩:u)) from
          e.symm ▸ (continuous_subtype_val.comp b.continuous).continuousAt)
    · apply continuous_snd.continuousAt.congr
      filter_upwards [continuous_snd.continuousAt.eventually (hid x hx)] with p hp
      unfold H
      split
      · rw [fix _ _ hp]
      · rfl
  refine ⟨⟨H,cont⟩,?_,?_,fun t x hx => dif_neg hx⟩
  · intro x; simp [H,b0]
  · intro t x
    by_cases hx:f x ∈ s
    · exact (congrArg f (dif_pos hx)).trans (bl t _)
    · exact (congrArg f (dif_neg hx)).trans ((hid x hx).self_of_nhds t).symm
public def ShrinksTo (a:Y):Prop :=
  ∀ W ∈ 𝓝 a,∃ h:C(I × Y,Y),
    (∀ y,h (0,y) = y) ∧ (∀ y,h (1,y) ∈ W) ∧
    (∀ᶠ y in 𝓝 a,∀ t,h (t,y) = y) ∧
    (∀ y,y ≠ a→ ∀ t,h (t,y) ≠ a)
lemma Parts.of_ramified [StronglyLocallyContractibleSpace X] [T2Space X] [T1Space Y]
    {a:Y} (ha:ShrinksTo a) {f:X→ Y} (hc:Continuous f) (hf:IsClosedMap f)
    (fin:(f ⁻¹' {a}).Finite) (cv:IsCoveringMapOn f ({a}ᶜ)) :
    Nonempty (Parts (univ:Set X) (Pfiber f a)):= by
  obtain ⟨U,op,disj⟩:= fin.t2_separation
  choose S s using fun x:Pfiber f a =>
    (contractible_basis x.val).mem_iff.mp ((op x).2.mem_nhds (op x).1)
  let K:= ⋃ x,interior (S x)
  have w:(f '' Kᶜ)ᶜ ∈ 𝓝 a:= by
    refine (hf _ (isOpen_iUnion (fun _ => isOpen_interior)).isClosed_compl).isOpen_compl.mem_nhds ?_
    rintro ⟨x,hx,h⟩
    exact hx (mem_iUnion.mpr ⟨⟨x,h⟩,mem_interior_iff_mem_nhds.mpr (s ⟨x,h⟩).1.1⟩)
  obtain ⟨h,h0,h1,hid,hm⟩:= ha _ w
  obtain ⟨H,H0,l,id⟩:= lift_stationary hc (isClosed_singleton.isOpen_compl) cv
    ⟨_,h.continuous.comp (continuous_fst.prodMk (hc.comp continuous_snd))⟩
    (fun x => h0 _) (fun t x hx => hm _ hx t)
    (fun x hx => hc.continuousAt.eventually
      ((show f x = a from not_not.mp hx).symm ▸ hid))
  refine of_basin S (fun _ => (s _).1.2) ?_ H H0 ?_ ?_
  · intro x b c hb hc
    refine Subtype.ext (by_contra fun ne =>
      Set.disjoint_left.mp (disj b.property c.property ne) ((s b).2 hb) ((s c).2 hc))
  · intro x
    have:H (1,x) ∈ K:= by
      by_contra hn
      exact h1 (f x) ⟨_,hn,l 1 x⟩
    obtain ⟨z,hz⟩:= mem_iUnion.mp this
    exact ⟨z,mem_interior_iff_mem_nhds.mp hz⟩
  · intro z
    have hz:= mem_of_mem_nhds (s z).1.1
    exact ⟨z,hz,by rw [id 1 z (not_not.mpr z.property)]; exact hz⟩
lemma shrinks_convex {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s:Set V} (hs:Convex ℝ s) (a:s):ShrinksTo a:= by
  intro W hW
  obtain ⟨ε,he,sub⟩:= Metric.nhds_basis_closedBall.mem_iff.mp hW
  let r (x:s):= ε / max ε (dist x a)
  have d x:0 < max ε (dist x a):= he.trans_le (le_max_left ..)
  have rp x:0 < r x:= div_pos he (d x)
  have ru x:r x ≤ 1:= (div_le_one (d x)).mpr (le_max_left ..)
  let k (p:I × s):= 1 - p.1 * (1 - r p.2)
  have kp p:0 < k p:= by
    have q:= mul_le_of_le_one_left (sub_nonneg.mpr (ru p.2)) p.1.property.2
    unfold k
    linarith [rp p.2]
  have ku p:k p ≤ 1:= sub_le_self _ (mul_nonneg p.1.property.1 (sub_nonneg.mpr (ru p.2)))
  let h:C(I × s,s):= by
    have rc:Continuous r:= continuous_const.div
      (continuous_const.max (continuous_id.dist continuous_const)) (fun x => (d x).ne')
    have kc:Continuous k:= by unfold k; fun_prop
    exact ⟨fun p => ⟨(1-k p) • a.val + k p • p.2.val,
      hs a.property p.2.property (sub_nonneg.mpr (ku p)) (kp p).le (sub_add_cancel ..)⟩,
      by fun_prop⟩
  have dist_eq t y:dist (h (t,y)) a = k (t,y) * dist y a:= by
    rw [Subtype.dist_eq,Subtype.dist_eq,dist_eq_norm,dist_eq_norm]
    have e:(h (t,y)).val - a.val = k (t,y) • (y.val - a.val):= by
      simp [h,sub_smul,smul_sub]
      abel
    rw [e,norm_smul,Real.norm_of_nonneg (kp _).le]
  refine ⟨h,fun y => Subtype.ext (by simp [h,k]),?_,?_,?_⟩
  · intro y
    apply sub
    rw [Metric.mem_closedBall,dist_eq,show k (1,y) = r y by simp [k]]
    rw [show r y = ε / _ from rfl,div_mul_eq_mul_div,div_le_iff₀ (d y)]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) he.le
  · filter_upwards [Metric.closedBall_mem_nhds a he] with y hy t
    exact Subtype.ext (by simp [h,k,r,max_eq_left (Metric.mem_closedBall.mp hy),he.ne'])
  · intro y ne t
    rw [← dist_pos,dist_eq]
    exact mul_pos (kp _) (dist_pos.mpr ne)
lemma Parts.ramified_convex [StronglyLocallyContractibleSpace X] [T2Space X]
    {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s:Set V} (hs:Convex ℝ s) (op:IsOpen s) {a:V} (ha:a ∈ s)
    {f:X→ V} (hc:Continuous f) (hf:IsClosedMap f)
    (fin:(f ⁻¹' {a}).Finite) (cv:IsCoveringMapOn f (s \ {a})) :
    ∃ B:Type,Finite B ∧ Nonempty (Parts (f ⁻¹' s) B):= by
  let x:s:= ⟨a,ha⟩
  have hfin:((s.restrictPreimage f) ⁻¹' {x}).Finite:= by
    apply (fin.preimage Subtype.val_injective.injOn).subset
    intro y hy
    exact congrArg Subtype.val hy
  have:= (op.preimage hc).stronglyLocallyContractibleSpace
  obtain ⟨P⟩:= of_ramified (shrinks_convex hs x)
    hc.restrictPreimage (hf.restrictPreimage s) hfin
    ((cv.restrictPreimage s).mono (fun y hy => ⟨y.property,fun h => hy (Subtype.ext h)⟩))
  exact ⟨_,hfin,⟨P.image (op.preimage hc).isOpenEmbedding_subtypeVal (by rw [image_univ,Subtype.range_val])⟩⟩
end OAT.Curves.Bipartite
end
end
end

-- Curves.Cover.Descent
section
section
noncomputable section
open Module
namespace OAT.Curves
variable {K F V:Type*} [Field K] [Field F] [Algebra F K]
theorem li_invariants [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower F K V]
    {S I:Type*} (g:S→ K →+* K)
    (hg:∀ x,(∀ s,g s x = x)→ x ∈ Set.range (algebraMap F K))
    (f:∀ s,V →ₛₗ[g s] V)
    (v:I→ V) (hv:∀ s i,f s (v i) = v i)
    (h:LinearIndependent F v):LinearIndependent K v:= by
  rw [linearIndependent_iff_finset_linearIndependent] at h ⊢
  intro t
  let P:Submodule K (t→ K):= {
    carrier:= {a | ∑ i:t,a i • v i = 0}
    zero_mem':= by simp
    add_mem':= by simp [add_smul,Finset.sum_add_distrib]; intros; simp [*]
    smul_mem':= by simp [mul_smul,← Finset.smul_sum]; intros; simp [*] }
  have hs:= span_fixed_coordinates g
    (fun i => (LinearMap.proj i).comp P.subtype)
    (fun x hx => Subtype.ext (funext hx)) (by
      rintro s ⟨a,ha⟩
      refine ⟨⟨fun i => g s (a i),?_⟩,fun _ => rfl⟩
      change ∑ i:t,a i • v i = 0 at ha
      simpa [map_sum,hv] using! congrArg (f s) ha)
  have h0:(⊤:Submodule K P) ≤ ⊥:= by
    rw [← hs]
    refine Submodule.span_le.mpr ?_
    rintro ⟨a,ha⟩ hfix
    choose b hb using fun i => hg (a i) (fun s => hfix s i)
    have hu:∑ i:t,b i • v i = 0:= by
      simp_rw [← IsScalarTower.algebraMap_smul K (b _),hb]
      exact ha
    refine Submodule.mem_bot _ |>.mpr (Subtype.ext (funext fun i => ?_))
    show a i = 0
    rw [← hb,Fintype.linearIndependent_iff.mp (h t) b hu i,map_zero]
  refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
  have he:(⟨a,ha⟩:P) = 0:= (Submodule.mem_bot _).mp (h0 trivial)
  exact congrArg (fun x => x.val i) he
variable {k:Type} [Field k] [Algebra k ℂ]
theorem finite_field_keys {I:Type} [Finite I] (key:(ℂ ≃ₐ[k] ℂ)→ I)
    (E:IntermediateField k ℂ)
    (h:∀ σ τ,key σ = key τ→ ∀ x ∈ E,σ x = τ x):FiniteDimensional k E:= by
  let G:= ℂ ≃ₐ[k] ℂ
  let g (σ:G):ℂ →+* ℂ:= σ.toAlgHom.toRingHom
  have:CharZero k:= CharZero.of_module ℂ
  let f (σ:G):(G→ ℂ) →ₛₗ[g σ] (G→ ℂ):= {
    toFun v τ:= σ (v (σ⁻¹ * τ))
    map_add' _ _:= funext fun _ => map_add σ _ _
    map_smul' _ _:= funext fun _ => map_mul σ _ _ }
  let b:= Free.chooseBasis k E
  let v:E →ₗ[k] (G→ ℂ) :=
    LinearMap.pi fun σ => σ.toLinearMap.comp E.val.toLinearMap
  have hv σ x:f σ (v x) = v x:= funext fun τ => σ.apply_symm_apply (τ x)
  have vi:Function.Injective v:= fun _ _ e => Subtype.ext (congrFun e 1)
  have ht:= li_invariants g (fun x => (Fields.fixed_iff k x).mp) f
    _ (fun σ i => hv σ (b i)) (b.linearIndependent.map' v (LinearMap.ker_eq_bot.mpr vi))
  let u (x:E) (i:I):ℂ:= Function.invFun key i x
  let T:(I→ ℂ) →ₗ[ℂ] G→ ℂ:= LinearMap.pi fun σ => LinearMap.proj (key σ)
  have hu (x:E):T (u x) = v x :=
    funext fun σ => h _ σ (Function.invFun_eq ⟨σ,rfl⟩) _ x.property
  simp_rw [← hu] at ht
  have:LinearIndependent ℂ (fun i => u (b i)):= .of_comp T ht
  have:= this.finite
  exact Module.Finite.of_basis b
namespace Cover
variable {L:Line k} {M:Line ℂ}
open scoped TensorProduct in
lemma descend_algebra (e:Line.Change (algebraMap k ℂ) L M)
    {D:Type} [CommRing D] [Algebra L.R D] [Algebra k D] [IsScalarTower k L.R D]
    {A:Cover M} (f:D →+* A) (hf:IsChange (algebraMap k ℂ) f)
    (he:∀ r,f (algebraMap L.R D r) = algebraMap M.R A (e.hom r)) :
    ∃ B:Cover L,Nonempty (Change (algebraMap k ℂ) B A):= by
  let:= e.hom.toAlgebra
  have hc:IsChange (algebraMap L.R M.R) f:= e.isChange.of_vertical hf he
  have hb:IsChange (algebraMap k L.R) (algebraMap ℂ M.R):= isChange_base e
  have:Module.Free L.R M.R:= Module.Free.of_basis (hb.basis (Free.chooseBasis k ℂ))
  have:Module.Finite M.R (M.R ⊗[L.R] D) :=
    .equiv hc.tensorEquiv.symm.toLinearEquiv
  have:Algebra.Etale M.R (M.R ⊗[L.R] D):= .of_equiv hc.tensorEquiv.symm
  have:Module.Finite L.R D:= .of_finite_tensorProduct_of_faithfullyFlat M.R
  have:Algebra.Etale L.R D:= .of_etale_tensorProduct_of_faithfullyFlat M.R
  exact ⟨Cover.ofRing L D,⟨⟨f,e,hc⟩⟩⟩
lemma descend_invariants (e:Line.Change (algebraMap k ℂ) L M)
    (A:Cover M) {S:Type*} (g:S→ ℂ →+* ℂ)
    (hg:∀ x,(∀ s,g s x = x) ↔ x ∈ Set.range (algebraMap k ℂ))
    (t:∀ s,Change (g s) A A)
    (hs:Submodule.span M.R {x | ∀ s,t s x = x} = ⊤) :
    ∃ B:Cover L,Nonempty (Change (algebraMap k ℂ) B A):= by
  let:= Algebra.compHom A e.hom
  let:= Algebra.compHom A (algebraMap k ℂ)
  have:IsScalarTower k ℂ A:= .of_algebraMap_eq fun _ => rfl
  have:IsScalarTower k L.R A :=
    .of_algebraMap_eq fun x => by
      change algebraMap ℂ A _ = algebraMap M.R A (e.hom _)
      rw [e.hom_base,← IsScalarTower.algebraMap_apply ℂ M.R]
  let D:Subalgebra L.R A:= {
    carrier:= {x | ∀ s,t s x = x}
    add_mem':= fun hx hy s => by rw [map_add,hx s,hy s]
    mul_mem':= fun hx hy s => by rw [map_mul,hx s,hy s]
    algebraMap_mem':= fun r s => by
      have h:(t s).line.hom.comp e.hom = e.hom :=
        L.hom_ext (fun x => by simp [(hg _).mpr ⟨x,rfl⟩]) (by simp)
      exact ((t s).map_L _).trans (congrArg _ (DFunLike.congr_fun h r)) }
  let b:= Free.chooseBasis k D
  let v:= D.val.toLinearMap.restrictScalars k
  have hi:LinearIndependent ℂ (v ∘ b) :=
    li_invariants g (fun x => (hg x).mp) (fun s => (t s).isBC.linearMap)
      _ (fun s i => (b i).property s) (b.linearIndependent.map' v
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective))
  let P:= Submodule.span ℂ (Set.range (v ∘ b))
  have hD:∀ x:D,v x ∈ P:= by
    have h:(⊤:Submodule k D) ≤ Submodule.comap v (P.restrictScalars k):= by
      rw [← b.span_eq]
      exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact Submodule.subset_span ⟨i,rfl⟩)
    exact fun _ => h trivial
  have hp:⊤ ≤ P:= by
    intro x hx; clear hx
    have hx:= hs.ge (Set.mem_univ x)
    suffices ∀ r:M.R,r • x ∈ P by simpa using this 1
    induction hx using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ hx hy => exact fun r => by rw [smul_add]; exact P.add_mem (hx r) (hy r)
    | smul _ _ _ hx => exact fun r => by rw [smul_smul]; exact hx _
    | mem x hx =>
      intro r
      induction r using e.isChange.induction with
      | add _ _ hr hs => rw [add_smul]; exact P.add_mem hr hs
      | smul c r =>
        rw [smul_assoc]
        apply P.smul_mem
        have he:v (r • (⟨x,hx⟩:D)) = e.hom r • x:= by
          rw [Algebra.smul_def,Algebra.smul_def]
          rfl
        exact he ▸ hD _
  let w:D →ₛₗ[algebraMap k ℂ] A :=
    { toFun:= v
      map_add':= map_add v
      map_smul':= fun c x => by rw [map_smul,IsScalarTower.algebraMap_smul] }
  refine descend_algebra e D.val.toRingHom (IsBC.isChange ?_) (fun _ => rfl)
  exact IsBC.of_basis b (.mk hi hp) w fun i => by rw [Basis.coe_mk]; rfl
end Cover
lemma finite_marked_keys [FreeLine] {S:Finset ℂ} {G J:Type} [Finite J]
    {X:G→ Type} [∀ i,TopologicalSpace (X i)]
    (p:∀ i,X i→ U S) (hp:∀ i,FinCovering (p i))
    (d:ℕ) (hd:∀ i x,Nat.card (Pfiber (p i) x) = d)
    (y:J→ U S) (q:∀ i,J→ X i) (hq:∀ i j,p i (q i j) = y j) :
    ∃ I:Type,Finite I ∧ ∃ key:G→ I,∀ i k,key i = key k →
      ∃ f:X i ≃ₜ X k,(∀ x,p k (f x) = p i x) ∧ ∀ j,f (q i j) = q k j:= by
  classical
  obtain ⟨b⟩:= FreeLine.basis_U S
  let x:= toU S 0
  let t i:= Covering.action (hp i).covering
  let e i:Pfiber (p i) x ≃ Fin d :=
    have:= (hp i).finite x
    letI:= Fintype.ofFinite (Pfiber (p i) x)
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card,hd])
  let ρ i:= (Equiv.permCongrHom (e i)).toMonoidHom.comp ((t i).loops x)
  let m i j:Pfiber (p i) (y j):= ⟨q i j,hq i j⟩
  let label i j:= e i ((t i).act (direct _ _) (m i j))
  refine ⟨_,?_,fun i => (fun s => ρ i (b.gen x s),label i),?_⟩
  · infer_instance
  intro i k hik
  have he:ρ i = ρ k:= b.hom_ext (congrFun (congrArg Prod.fst hik))
  let w:= (e i).trans (e k).symm
  obtain ⟨a,ha⟩:= (t i).isoOfLoops (t k) w (by
    intro γ z
    have h:= DFunLike.congr_fun (DFunLike.congr_fun he γ) (e i z)
    change e i ((t i).act γ ((e i).symm (e i z))) = e k ((t k).act γ (w z)) at h
    rw [(e i).symm_apply_apply] at h
    exact ((e k).eq_symm_apply).mpr h.symm)
  obtain ⟨f,hf,hf'⟩:= Covering.exists_homeo (hp i).covering (hp k).covering a
  refine ⟨f,hf,fun j => (hf' _ (m i j)).trans (congrArg Subtype.val (show _ = m k j from ?_))⟩
  change a.e _ (m i j) = m k j
  apply ((t k).act (direct _ x)).injective
  rw [a.commutes,ha]
  exact (e k).symm_apply_eq.mpr (congrFun (congrArg Prod.snd hik) j)
namespace Cover
public abbrev AutHom (σ:(ℂ ≃ₐ[k] ℂ)):ℂ →+* ℂ:= σ.toAlgHom.toRingHom
variable {M:Line ℂ}
lemma twist_point {A B:Cover M} {σ:(ℂ ≃ₐ[k] ℂ)} (t:Change (AutHom σ) A B) (x:A.Pt (RingHom.id ℂ)) :
    ∃ y:B.Pt (RingHom.id ℂ),∀ a,y (t a) = σ (x a) :=
  ⟨(t.pt (RingHom.id ℂ)).symm (x.map (AutHom σ)),t.pt_symm_apply (RingHom.id ℂ) _⟩
lemma twist_keys [FreeLine] (L:Line k) (e:Line.Change (algebraMap k ℂ) L M)
    (A:Cover M) {J:Type} [Finite J] (x:J→ A.Pt (RingHom.id ℂ))
    (hx:∀ j,A.z (x j) ∈ Set.range (algebraMap k ℂ)) :
    ∃ I:Type,Finite I ∧ ∃ key:(ℂ ≃ₐ[k] ℂ)→ I,∀ σ τ,key σ = key τ →
      ∃ t:Change (AutHom (τ⁻¹ * σ)) A A,∀ j a,x j (t a) = (τ⁻¹ * σ) (x j a):= by
  let d (σ:(ℂ ≃ₐ[k] ℂ)):= e.of_factor e (AutHom σ) (DFunLike.ext _ _ σ.commutes)
  let B σ:= A.mapTo (d σ)
  let u σ:Change _ A (B σ):= A.changeTo (d σ)
  choose q hq using fun σ j => twist_point (u σ) (x j)
  obtain ⟨I,hI,key,h⟩:= finite_marked_keys (fun σ => (B σ).proj (RingHom.id ℂ))
    (fun σ => (B σ).proj_finCovering (RingHom.id ℂ)) A.deg
    (fun σ z => ((B σ).card_fiber_proj ..).trans (u σ).deg)
    (fun j => A.proj (RingHom.id ℂ) (x j)) q (by
      intro σ j
      apply Subtype.ext
      change q σ j (B σ).t = x j A.t
      obtain ⟨a,ha:_ = x j A.t⟩:= hx j
      rw [← (u σ).map_t,hq,← ha,AlgEquiv.commutes])
  refine ⟨I,hI,key,fun σ τ hστ => ?_⟩
  obtain ⟨f,hz,hq'⟩:= h τ σ hστ.symm
  obtain ⟨v,hv⟩:= exists_equiv_of_full f (fun z => congrArg Subtype.val (hz z))
    fun g hg hg' => (existsUnique_pull g hg hg').exists
  let w:= (u τ).ofFactor (Change.id A) (AutHom τ⁻¹)
    (DFunLike.ext _ _ τ.symm_apply_apply)
  refine ⟨w.comp ((Change.ofEquiv v).comp (u σ)),fun j a => ?_⟩
  change x j (w (v (u σ a))) = τ.symm (σ (x j a))
  have hw b:x j (w b) = τ.symm (q τ j b):= by
    obtain ⟨r,rfl⟩:= (u τ).surjective τ.surjective b
    unfold w
    rw [Change.ofFactor_apply,hq τ j r,τ.symm_apply_apply]; rfl
  rw [hw,← hq,← hq',← hv]
  rfl
theorem descend_finite [FreeLine] (L:Line k)
    (e:Line.Change (algebraMap k ℂ) L M) (A:Cover M) :
    ∃ E:IntermediateField k ℂ,FiniteDimensional k E ∧
      ∃ B:Cover (L.map (algebraMap k E)),Nonempty (Change (algebraMap E ℂ) B A):= by
  classical
  have:CharZero k:= CharZero.of_module ℂ
  let n:ℤ:= (Finset.univ.sup A.frame.wt:ℕ)
  let X:= {p:A.Pt (RingHom.id ℂ) // A.z p ∈ Set.range (algebraMap k ℂ)}
  let f (p:X):Module.Dual ℂ (A.W n):= {
    toFun a:= p.val a.val
    map_add' _ _:= map_add _ _ _
    map_smul' c a:= by
      change p.val (c • a.val) = c * _
      rw [Algebra.smul_def,map_mul,Sol.commutes]; rfl }
  have:= A.finite_W n
  obtain ⟨b,x,hb⟩:= exists_basis_pivot f (fun a h => Subtype.ext (by
    refine A.eq_of_eval (RingHom.id ℂ) (Set.infinite_range_of_injective (algebraMap k ℂ).injective) ?_
    intro p hp
    exact (h ⟨p,hp⟩).trans (map_zero p).symm))
  change ∀ a i,b.repr a i = (x i).val a.val at hb
  obtain ⟨I,hI,key,h⟩:= twist_keys L e A (fun j => (x j).val) (fun j => (x j).property)
  let S:= {p:((ℂ ≃ₐ[k] ℂ)) × ((ℂ ≃ₐ[k] ℂ)) // key p.1 = key p.2}
  let g (s:S):= s.val.2⁻¹ * s.val.1
  choose t ht using (fun s:S => h _ _ s.property)
  let E:IntermediateField k ℂ:= {
    carrier:= {z | ∀ s,g s z = z}
    add_mem':= fun ha hb s => by rw [map_add,ha s,hb s]
    mul_mem':= fun ha hb s => by rw [map_mul,ha s,hb s]
    algebraMap_mem':= fun x s => (g s).commutes x
    inv_mem':= fun _ ha s => by rw [map_inv₀,ha s] }
  refine ⟨E,finite_field_keys key E (fun σ τ he z hz => ?_),?_⟩
  · have h:τ.symm (σ z) = z:= hz ⟨⟨σ,τ⟩,he⟩
    rw [← τ.apply_symm_apply (σ z),h]
  refine descend_invariants ((L.change _).of_factor e (algebraMap E ℂ) rfl)
    A (fun s => AutHom (g s)) (fun z => ⟨fun h => ⟨⟨z,h⟩,rfl⟩,by
      rintro ⟨z,rfl⟩; exact z.property⟩) t ?_
  have inv i s:t s (b i).val = (b i).val:= by
    have he:(⟨_,(t s).W_iff.mpr (b i).property⟩:A.W n) = b i:= by
      apply b.repr.injective
      ext j
      rw [hb,ht,← hb]
      simp [Finsupp.single_apply]
    exact congrArg Subtype.val he
  let P:= Submodule.span M.R {a | ∀ s,t s a = a}
  have hsub:(⊤:Submodule ℂ (A.W n)) ≤
      Submodule.comap (A.W n).subtype (P.restrictScalars ℂ):= by
    rw [← b.span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact show (b i).val ∈ P from Submodule.subset_span (inv i)
  apply top_unique
  rw [← A.frame.toBasis.span_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  have hw:(A.frame.wt i:ℤ) ≤ n :=
    Int.ofNat_le.mpr (Finset.le_sup (f:= A.frame.wt) (Finset.mem_univ i))
  exact hsub (show (⟨_,A.W_mono hw (A.frame.mem_W i)⟩:A.W n) ∈ (⊤:Submodule ℂ _) from trivial)
end Cover
theorem Cover.RET.assemblyStep [FreeLine] (hs:Kernel.SeparatorClaim.{0}):Cover.RET where
  full:= Cover.existsUnique_pull
  ess_surj_finite {F} _ _ L {X} _ p hp hf:= by
    let M:= L.map (algebraMap F ℂ)
    have h:L.poles (algebraMap F ℂ) = M.poles (RingHom.id ℂ):= (L.poles_map (algebraMap F ℂ) (RingHom.id ℂ)).symm
    revert p
    rw [h]
    intro p hp hf
    obtain ⟨A,f,hf⟩:= Realization.exists_cover_complex M hs p ⟨hp,hf⟩
    obtain ⟨E,hE,B,⟨t⟩⟩:= A.descend_finite L (L.change _)
    exact ⟨E,hE,B,f.trans (t.homeo rfl),fun x => (t.z_homeo rfl _).trans (hf x)⟩
end OAT.Curves
end
end
end

-- Curves.Paths.Riemann
section
section
noncomputable section
open Function Set Topology
namespace OAT.Curves
variable {k A:Type} [Field k] [CommRing A] [Algebra k A]
  {s:k →+* ℂ}
  {L:Line k}
namespace FinEt
public def asCover (D:Cover L) (B:FinEt k D):Cover L :=
  letI:= ((algebraMap D B).comp (algebraMap L.R D)).toAlgebra
  have:IsScalarTower L.R D B:= IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI:= ((algebraMap L.R B).comp (algebraMap (Polynomial k) L.R)).toAlgebra
  { carrier:= B
    towerPoly:= IsScalarTower.of_algebraMap_eq fun _ => rfl
    tower:= IsScalarTower.to₁₂₄ k L.R D B
    finite:= .trans D _
    etale:= .comp _ D _ }
public def coverMap (D:Cover L) (B:FinEt k D):D →ₐ[L.R] B.asCover D where
  __:= algebraMap D B
  commutes' _:= rfl
lemma z_proj (D:Cover L) (B:FinEt k D) (x:Sol s B) :
    D.z (B.proj s x) = (B.asCover D).z x :=
  Cover.z_pull (B.coverMap D) x
lemma unit_or {u v:A} (h:IsCoprime u v) (x:Sol s A) :
    IsUnit (x u) ∨ IsUnit (x v):= by
  obtain ⟨a,b,e⟩:= h
  have e':= congrArg x e
  simp only [isUnit_iff_ne_zero]
  by_contra! hh
  simp [hh.1,hh.2] at e'
variable [Cover.RET] [IsAlgClosed k]
lemma full_chart (D:Cover L) (B:FinEt k A)
    (f:A →+* D) (g:Sol s D→ Sol s B) (gc:Continuous g)
    (gf:∀ x a,g x (algebraMap A B a) = x (f a)) (b:B) :
    ∃ d,∀ x,g x b = x d:= by
  obtain ⟨E,ψ,h⟩:= B.baseChange k f
  let i (x:Sol s D):Sol s E :=
    ⟨h.lift x.toRingHom (g x).toRingHom (gf x),fun r => by
      rw [IsScalarTower.algebraMap_apply k D E r,h.lift_algebraMap]
      exact x.commutes r⟩
  have ip x d:i x (algebraMap D E d) = x d:= h.lift_algebraMap ..
  have ig x v:i x (ψ v) = g x v:= h.lift_apply ..
  have ic:Continuous i:= by
    rw [Sol.continuous_iff]
    intro e
    induction e using h.induction with
    | smul d v =>
      simp_rw [Algebra.smul_def,map_mul,ip,ig]
      exact (Sol.continuous_apply d).mul ((Sol.continuous_apply v).comp gc)
    | add _ _ h₁ h₂ => simp_rw [map_add]; exact h₁.add h₂
  have iz (x):(E.asCover D).z (i x) = D.z x:= by
    rw [← E.z_proj,show E.proj s (i x) = x from Sol.ext (ip x)]
  obtain ⟨t,ht⟩:= (Cover.RET.full (A:= E.asCover D) (B:= D) i ic iz).exists
  refine ⟨t (ψ b),fun x => ?_⟩
  rw [← ig,← ht]
  rfl
lemma full_curve {D:Type} [CommRing D] [Algebra k D] [SmoothCurve k D] (B:FinEt k A)
    (f:A →+* D) (g:Sol s D→ Sol s B) (gc:Continuous g)
    (gf:∀ x a,g x (algebraMap A B a) = x (f a)) (b:B) :
    ∃ d,∀ x,g x b = x d:= by
  obtain ⟨T,-⟩:= Projection.Pair.exists_through (A:= D) s ∅
  have h (P:Projection k D):∃ p,∀ x:Sol s P.B,g (x.restrict D) b = x p :=
    B.full_chart P.B ((algebraMap D P.B).comp f) _
      (gc.comp (Sol.continuous_restrict D)) (fun x a => gf _ a) b
  obtain ⟨p,hp⟩:= h T.P
  obtain ⟨q,hq⟩:= h T.Q
  have e:algebraMap T.P.B T.R p = algebraMap T.Q.B T.R q:= by
    apply ext_points s
    intro x
    rw [← Sol.restrict_apply,← Sol.restrict_apply,← hp,← hq]
    congr 2
    apply Sol.ext; intro a
    simp only [Sol.restrict_apply,← IsScalarTower.algebraMap_apply]
  obtain ⟨d,rfl,rfl⟩:= T.glue_funcs e
  refine ⟨d,fun x => ?_⟩
  rcases unit_or T.coprime x with xp|xq
  · simpa using hp (Sol.liftAway _ _ x xp)
  · simpa using hq (Sol.liftAway _ _ x xq)
lemma full [SmoothCurve k A] (B D:FinEt k A)
    (g:Sol s D→ Sol s B) (gc:Continuous g)
    (gf:∀ x,B.proj s (g x) = D.proj s x) :
    ∃! f:B →ₐ[A] D,∀ x b,g x b = x (f b):= by
  have h x a:g x (algebraMap A B a) = x (algebraMap A D a):= DFunLike.congr_fun (gf x) a
  choose f hf using B.full_curve _ g gc h
  exact ⟨{
    toFun:= f
    map_zero':= ext_points s fun x => by rw [← hf,map_zero,map_zero]
    map_one':= ext_points s fun x => by rw [← hf,map_one,map_one]
    map_add' u v:= ext_points s fun x => by rw [← hf,map_add,map_add,hf,hf]
    map_mul' u v:= ext_points s fun x => by rw [← hf,map_mul,map_mul,hf,hf]
    commutes' a:= ext_points s fun x => by rw [← hf,h]
  },fun x b => hf b x,
    fun _ hi => AlgHom.ext fun b => ext_points s fun x => (hi x b).symm.trans (hf b x)⟩
end FinEt
variable {Y:Type} [TopologicalSpace Y]
namespace FinEt
public def ofCover {B D:Cover L} (f:B →ₐ[L.R] D):FinEt k B :=
  letI:= f.toAlgebra
  have:IsScalarTower L.R B D:= IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  { carrier:= D
    tower:= IsScalarTower.to₁₃₄ k L.R B D
    etale:= .of_restrictScalars L.R _ _
    finite:= .of_restrictScalars_finite L.R _ _ }
lemma realize_over [Cover.RET] [IsAlgClosed k] {B:Cover L}
    {p:Y→ Sol s B} (hp:FinCovering p) :
    ∃ (E:FinEt k B) (e:Sol s E ≃ₜ Y),∀ x,p (e x) = E.proj s x:= by
  have hb:FinCovering (B.proj s):= ⟨B.isCoveringMap s,B.finite_fiber_proj s⟩
  obtain ⟨D,d,hd⟩:= Cover.RET.ess_surj L s _
    (hb.comp hp).covering (hb.comp hp).finite_fiber
  have hz x:B.z (p (d.symm x)) = D.z x:= by
    have:= hd (d.symm x)
    rw [d.apply_symm_apply] at this
    exact congrArg Subtype.val this.symm
  obtain ⟨f,hf⟩:= (Cover.RET.full (A:= B) (B:= D) (p ∘ d.symm)
    (hp.covering.continuous.comp d.symm.continuous) hz).exists
  exact ⟨ofCover f,d.symm,congrFun hf.symm⟩
end FinEt
lemma FinCovering.homeo_comp {X Z:Type} [TopologicalSpace X] [TopologicalSpace Z]
    {p:Y→ X} (hp:FinCovering p) (e:X ≃ₜ Z):FinCovering (e ∘ p) where
  covering:= hp.covering.homeomorph_comp e
  finite_fiber z:= (hp.finite_fiber (e.symm z)).subset (fun _ h =>
    e.injective ((show _ = z from h).trans (e.apply_symm_apply z).symm))
namespace Riemann
public def locus (p:Y→ Sol s A) (a:A):= {y | p y a ≠ 0}
public structure Chart (p:Y→ Sol s A) where
  P:Projection k A
  E:FinEt k P.B
  e:Sol s E ≃ₜ locus p P.s
  comm (x:Sol s E):p (e x) = (E.proj s x).restrict A
variable {p:Y→ Sol s A}
lemma exists_chart [Cover.RET] [IsAlgClosed k] (hp:FinCovering p) (P:Projection k A) :
    ∃ C:Chart p,C.P = P:= by
  obtain ⟨E,e,h⟩:= FinEt.realize_over ((hp.restrictPreimage _).homeo_comp
    (Sol.awayHomeo P.B P.s (ι:= s)).symm)
  exact ⟨⟨P,E,e,fun x => by rw [← h x]; exact (Sol.restrict_awayHomeo_symm (ι:=s) P.B P.s
    ⟨p (e x),(e x).property⟩).symm⟩,rfl⟩
namespace Chart
variable (C D:Chart p)
public abbrev pullA:A →+* C.E :=
  (algebraMap C.P.B C.E).comp (algebraMap A C.P.B)
lemma comm_apply (x:Sol s C.E) (a) :
    p (C.e x) a = x (C.pullA a) :=
  DFunLike.congr_fun (C.comm x) a
lemma pullA_unit:IsUnit (C.pullA C.P.s) :=
  (IsLocalization.Away.algebraMap_isUnit C.P.s:IsUnit (algebraMap A C.P.B C.P.s)).map (algebraMap C.P.B C.E)
section
variable [Cover.RET] [IsAlgClosed k]
lemma plot {R:Type} [CommRing R] [Algebra k R] [SmoothCurve k R]
    (f:A →+* R) (fu:IsUnit (f C.P.s))
    (g:Sol s R→ locus p C.P.s) (gc:Continuous g)
    (gf:∀ x a,p (g x) a = x (f a)) (b:C.E) :
    ∃ r,∀ x,C.e.symm (g x) b = x r:= by
  refine C.E.full_curve (IsLocalization.Away.lift C.P.s fu) (C.e.symm ∘ g)
    (C.e.symm.continuous.comp gc) ?_ b
  intro x
  suffices h:(C.e.symm (g x)).toRingHom.comp (algebraMap C.P.B C.E) =
      x.toRingHom.comp (IsLocalization.Away.lift C.P.s fu) from DFunLike.congr_fun h
  apply IsLocalization.ringHom_ext (Submonoid.powers C.P.s)
  ext a
  change (C.e.symm (g x)) (C.pullA a) = x (IsLocalization.Away.lift C.P.s fu (algebraMap A C.P.B a))
  rw [← comm_apply,Homeomorph.apply_symm_apply,gf,IsLocalization.Away.lift_eq]
lemma extend_pow (b:C.E) (u:Y→ ℂ) (hu:∀ x,u (C.e x) = x b) :
    ∃ (n:ℕ) (c:D.E),
      ∀ x,u (D.e x) * p (D.e x) C.P.s ^ n = x c:= by
  let r:= D.pullA C.P.s
  let R:= Localization.Away r
  have:Algebra.Etale D.E R:= .of_isLocalizationAway r
  have:SmoothCurve k R:= .of_etale k D.E _
  have unit:IsUnit (algebraMap D.E R r):= IsLocalization.Away.algebraMap_isUnit r
  let g (x:Sol s R):locus p C.P.s :=
    ⟨D.e (x.restrict D.E),by
      change p _ _ ≠ 0
      rw [D.comm_apply]
      exact (unit.map x).ne_zero⟩
  obtain ⟨z,hz⟩:= C.plot ((algebraMap D.E R).comp D.pullA) unit g
    (((continuous_subtype_val.comp D.e.continuous).comp (Sol.continuous_restrict _)).subtype_mk _)
    (fun x a => D.comm_apply _ _) b
  obtain ⟨n,c,hc⟩:= IsLocalization.Away.surj r z
  refine ⟨n+1,c*r,fun x => ?_⟩
  rw [D.comm_apply,map_mul,pow_succ,← mul_assoc]
  change _ * x r = _
  by_cases hx:x r = 0
  · rw [hx,mul_zero,mul_zero]
  obtain ⟨x,rfl⟩:∃ x':Sol s R,x'.restrict D.E = x :=
    ⟨_,Sol.restrict_liftAway _ _ _ (isUnit_iff_ne_zero.mpr hx)⟩
  have e:= hu (C.e.symm (g x))
  rw [Homeomorph.apply_symm_apply,hz] at e
  change u (g x) * _ * _ = _
  rw [e,Sol.restrict_apply,Sol.restrict_apply,
    ← map_pow,← map_mul,hc]
end
omit [TopologicalSpace Y] in
public def base (p:Y→ Sol s A):A →+* (Y→ ℂ) :=
  RingHom.pi (fun y => (p y).toRingHom)
public def reg:Subring (Y→ ℂ) where
  carrier:= {u | ∃ b,∀ x,u (C.e x) = x b}
  zero_mem':= ⟨0,fun x => (map_zero x).symm⟩
  one_mem':= ⟨1,fun x => (map_one x).symm⟩
  add_mem':= fun ⟨a,h⟩ ⟨b,h'⟩ => ⟨a + b,fun x => by rw [Pi.add_apply,h,h',map_add]⟩
  neg_mem':= fun ⟨a,h⟩ => ⟨-a,fun x => by rw [Pi.neg_apply,h,map_neg]⟩
  mul_mem':= fun ⟨a,h⟩ ⟨b,h'⟩ => ⟨a * b,fun x => by rw [Pi.mul_apply,h,h',map_mul]⟩
lemma base_mem (a):base p a ∈ C.reg :=
  ⟨C.pullA a,fun x => C.comm_apply x a⟩
variable {R:Type} [CommRing R] [Algebra A R] [Algebra k R]
public structure Model (q:Y→ Sol s R):Prop where
  comm (y a):q y (algebraMap A R a) = p y a
  sep {r r'}:(∀ y,q y r = q y r')→ r = r'
  funs:range (fun r y => q y r) = ((C.reg ⊓ D.reg:Subring (Y→ ℂ)):Set (Y→ ℂ))
lemma exists_model :
    ∃ (R:Type) (_:CommRing R) (_:Algebra A R) (_:Algebra k R)
      (_:IsScalarTower k A R) (q:Y→ Sol s R),C.Model D q:= by
  let R:= C.reg ⊓ D.reg
  have h (a):base p a ∈ R:= ⟨C.base_mem a,D.base_mem a⟩
  let:= ((base p).codRestrict R h).toAlgebra
  let:= ((algebraMap A R).comp (algebraMap k A)).toAlgebra
  have:IsScalarTower k A R:= IsScalarTower.of_algebraMap_eq fun _ => rfl
  let q (y:Y):Sol s R :=
    ⟨(Pi.evalRingHom _ y).comp R.subtype,fun k => (p y).commutes k⟩
  refine ⟨R,inferInstance,inferInstance,inferInstance,this,q,
    fun _ _ => rfl,fun h => Subtype.ext (funext h),?_⟩
  exact Subtype.range_val
variable {q:Y→ Sol s R}
lemma Model.symm (m:C.Model D q):D.Model C q :=
  ⟨m.comm,m.sep,by rw [m.funs,inf_comm]⟩
lemma Model.res_exists [Cover.RET] [IsAlgClosed k] (m:C.Model D q) :
    ∃ (_:Algebra R C.E) (_:IsScalarTower k R C.E),
      (∀ x,q (C.e x) = x.restrict R) ∧
      (∀ a,algebraMap R C.E (algebraMap A R a) = C.pullA a) ∧
      IsLocalization.Away (algebraMap A R C.P.s) C.E:= by
  have reg r:∃ b,∀ x,q (C.e x) r = x b :=
    (m.funs.le (mem_range_self r)).1
  choose f hf using reg
  let F:R →ₐ[k] C.E :=
    { toFun:= f
      map_zero':= ext_points s fun x => by rw [← hf,map_zero,map_zero]
      map_one':= ext_points s fun x => by rw [← hf,map_one,map_one]
      map_add' a b:= ext_points s fun x => by rw [← hf,map_add,map_add,hf,hf]
      map_mul' a b:= ext_points s fun x => by rw [← hf,map_mul,map_mul,hf,hf]
      commutes' a:= ext_points s fun x => by rw [← hf,Sol.commutes,Sol.commutes] }
  let:= F.toAlgebra
  have:IsScalarTower k R C.E :=
    IsScalarTower.of_algebraMap_eq fun a => (F.commutes a).symm
  have hf:∀ r x,q (C.e x) r = x (algebraMap R C.E r):= hf
  have e (a):algebraMap R C.E (algebraMap A R a) = C.pullA a :=
    ext_points s fun x => by rw [← hf,m.comm,C.comm_apply]
  refine ⟨inferInstance,this,fun x => Sol.ext fun a => hf a x,e,
    .mk _ (by rw [e]; exact C.pullA_unit) ?_ ?_⟩
  · intro b
    classical
    let u (y:Y):= if h:y ∈ locus p C.P.s then C.e.symm ⟨y,h⟩ b else 0
    have hu (x):u (C.e x) = x b:= by simp [u]
    obtain ⟨n,c,hc⟩:= C.extend_pow D b u hu
    let v (y):= u y * p y C.P.s ^ n
    have hv x:v (C.e x) = x (b * C.pullA C.P.s ^ n):= by
      rw [map_mul,map_pow,← C.comm_apply,← hu]
    obtain ⟨r,hr⟩:= m.funs.ge (show v ∈ (C.reg ⊓ D.reg) from ⟨⟨_,hv⟩,c,hc⟩)
    rw [e]
    exact ⟨n,r,ext_points s fun x => by rw [← hv,← hf,← hr]⟩
  · intro r r' h
    refine ⟨1,m.sep fun y => ?_⟩
    rw [pow_one,map_mul,map_mul,m.comm]
    by_cases hy:p y C.P.s = 0
    · rw [hy,zero_mul,zero_mul]
    obtain ⟨x,hx⟩:= C.e.surjective ⟨y,hy⟩
    rw [← show (C.e x).val = y from congrArg Subtype.val hx,hf,hf,h]
variable {C D}
lemma Model.finite_etale [Cover.RET] [IsAlgClosed k]
    (m:C.Model D q) (h:IsCoprime C.P.s D.P.s) :
    Module.Finite A R ∧ Algebra.Etale A R:= by
  rw [← RingHom.finite_algebraMap,← RingHom.etale_algebraMap]
  refine (RingHom.finite_ofLocalizationSpan.and RingHom.Etale.ofLocalizationSpan).ofIsLocalization
    (RingHom.finite_respectsIso.and RingHom.Etale.respectsIso)
    _ {C.P.s,D.P.s} ((Ideal.eq_top_iff_one _).mpr (Ideal.mem_span_pair.mpr h)) ?_
  rintro ⟨a,ha⟩
  obtain ⟨B,B',mb,rfl⟩:∃ B B':Chart p,B.Model B' q ∧ a = B.P.s :=
    ha.elim (fun e => ⟨_,_,m,e⟩) (fun e => ⟨_,_,m.symm,e⟩)
  obtain ⟨_,_,-,e,hloc⟩:= Model.res_exists _ _ mb
  exact ⟨B.P.B,B.E,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,hloc,algebraMap _ _,(RingHom.ext e).symm,
    RingHom.finite_algebraMap.mpr inferInstance,RingHom.etale_algebraMap.mpr inferInstance⟩
variable [IsScalarTower k A R] [Cover.RET] [IsAlgClosed k]
lemma Model.pt (m:C.Model D q) (h:IsCoprime C.P.s D.P.s) (hp:Continuous p)
    (x:Sol s R) :
    ∃ y,q y = x ∧ ContinuousAt q y ∧ ∀ z,q z = x→ z = y:= by
  obtain ⟨B,B',mb,u⟩:∃ B B':Chart p,B.Model B' q ∧
      IsUnit (x (algebraMap A R B.P.s)) :=
    (FinEt.unit_or h (x.restrict A)).elim (fun e => ⟨_,_,m,e⟩) (fun e => ⟨_,_,m.symm,e⟩)
  obtain ⟨_,_,e,-,_⟩:= Model.res_exists _ _ mb
  obtain ⟨x,rfl⟩:∃ w:Sol s B.E,w.restrict R = x :=
    ⟨_,Sol.restrict_liftAway _ _ _ u⟩
  refine ⟨B.e x,e x,?_,fun z hz => ?_⟩
  · have o:IsOpen (locus p B.P.s):= (Sol.isOpen_away B.P.s).preimage hp
    apply (o.isOpenEmbedding_subtypeVal.comp B.e.isOpenEmbedding).continuousAt_iff.mp
    rw [show q ∘ (Subtype.val ∘ B.e) = Sol.restrict R from funext e]
    exact (Sol.continuous_restrict R).continuousAt
  · have uz:p z B.P.s ≠ 0:= by rw [← mb.comm,hz]; exact u.ne_zero
    obtain ⟨w,hw⟩:= B.e.surjective ⟨z,uz⟩
    obtain rfl:= congrArg Subtype.val hw
    rw [e] at hz
    rw [Sol.restrict_injective (Submonoid.powers (algebraMap A R B.P.s)) hz]
end Chart
end Riemann
open Riemann
lemma FinEt.realize [Cover.RET] [IsAlgClosed k] [SmoothCurve k A]
    {p:Y→ Sol s A} (hp:FinCovering p) :
    ∃ (B:FinEt k A) (e:Y ≃ₜ Sol s B),∀ y,B.proj s (e y) = p y:= by
  obtain ⟨T,-⟩:= Projection.Pair.exists_through (A:= A) s ∅
  obtain ⟨C,hC⟩:= exists_chart hp T.P
  obtain ⟨D,hD⟩:= exists_chart hp T.Q
  have h:IsCoprime C.P.s D.P.s:= by rw [hC,hD]; exact T.coprime
  obtain ⟨R,_,_,_,_,q,m⟩:= C.exists_model D
  obtain ⟨_,_⟩:= m.finite_etale h
  let B:FinEt k A:= ⟨R⟩
  have comm y:B.proj s (q y) = p y:= Sol.ext (m.comm y)
  choose r hr hc hu using m.pt h hp.covering.continuous
  have cont:Continuous q :=
    continuous_iff_continuousAt.mpr fun y => hu _ y rfl ▸ hc (q y)
  have fq:FinCovering q :=
    (B.proj_finCovering s).of_comp cont (by rwa [show B.proj s ∘ q = p from funext comm])
  let e:Y ≃ Sol s B:= ⟨q,r,fun y => (hu _ y rfl).symm,hr⟩
  exact ⟨B,e.toHomeomorphOfContinuousOpen cont fq.covering.isOpenMap,comm⟩
variable [Cover.RET] [CurveTopo] [SmoothCurve k A]
open Analytic in
lemma FinEt.realize_action [IsAlgClosed k]
    {F:Sol s A→ Type} [∀ x,Finite (F x)] (T:PathAction F) :
    ∃ B:FinEt k A,Nonempty (T.Iso (B.action s)):= by
  have:CManifold (Sol s A):= by
    refine ⟨fun x => ?_⟩
    obtain ⟨e,he⟩:= CurveTopo.chart x
    exact ⟨_,(e.hasDim_iff he).mp (hasDim_cdim _)⟩
  have:= CManifold.slc (Sol s A)
  obtain ⟨E,_,p,hp,⟨i⟩⟩:= T.exists_finCovering
  obtain ⟨B,e,h⟩:= FinEt.realize hp
  exact ⟨B,⟨(i.trans (Covering.isoFiberOver _ _ e h)).trans (B.fiberIso s)⟩⟩
lemma ProPath.detect_algClosed [IsAlgClosed k] {x y:Sol s A} {p q:ProPath x y}
    (h:∀ (B:FinEt k A) (u:B.Fiber x),B.tr p u = B.tr q u):p = q:= by
  apply ProPath.ext
  intro D _ T d
  obtain ⟨B,⟨i⟩⟩:= FinEt.realize_action T
  apply (i.e y).injective
  rw [← i.proAct,← i.proAct]
  exact h B _
omit [Cover.RET] [CurveTopo] in
lemma ProPath.map_surj_homeo {X:Type} [TopologicalSpace X] (e:X ≃ₜ Y) (x y:X) :
    Surjective (ProPath.map (x:=x) (y:=y) (⟨e,e.continuous⟩:C(X,Y))):= by
  let g:C(Y,X):= ⟨e.symm,e.symm.continuous⟩
  intro p
  refine ⟨(p.map g).cast (e.left_inv x).symm (e.left_inv y).symm,?_⟩
  erw [map_cast,map_leftInverse,cast_cast,cast_rfl]
  exact e.right_inv
open scoped TensorProduct in
lemma ProPath.detect {x y:Sol s A} {p q:ProPath x y}
    (h:∀ (B:FinEt k A) (u:B.Fiber x),B.tr p u = B.tr q u):p = q:= by
  let:= s.toAlgebra
  have:= s.charZero
  let K:= algebraicClosure k ℂ
  have:IsAlgClosed K:= IsAlgClosure.isAlgClosed k
  let e:Sol (algebraMap K ℂ) (K ⊗[k] A) ≃ₜ Sol s A:= Sol.tensorHomeomorph
  obtain ⟨x,rfl⟩:= e.surjective x
  obtain ⟨y,rfl⟩:= e.surjective y
  obtain ⟨p,rfl⟩:= map_surj_homeo e x y p
  obtain ⟨q,rfl⟩:= map_surj_homeo e x y q
  congr 1
  exact detect_algClosed (FinEt.cofinal_tr (IsChange.tensor k K A)
    ⟨e,e.continuous⟩ (fun _ _ => rfl) h)
theorem ProGalois.assemblyStep [CurveComponents]:ProGalois where
  exists_unique hx hy p:= by
    obtain ⟨q,hq⟩:= ProPath.exists_galRel hx hy p
    refine ⟨q,hq,?_⟩
    intro r hr
    apply ProPath.detect
    intro B u
    obtain ⟨u,rfl⟩:= (Sol.conj _ hx).surjective u
    exact (ProPath.GalRel.tr_conj hr B u).trans (hq.tr_conj B u).symm
end OAT.Curves
end
end
end

-- Curves.Paths.Cuts
section
section
noncomputable section
open Function Set Topology
namespace OAT.Curves.Bipartite
variable {α:Type}
public structure Cuts (p:α→ ℂ) where
  c:ℂ
  c_ne:c ≠ 0
  d:ℝ
  pos:0 < d
  sep:∀ i j,i ≠ j→ 2 * d ≤ dist (c*p i).re (c*p j).re
namespace Cuts
variable {p:α→ ℂ}
lemma exists_cuts [Finite α] (h:Injective p):Nonempty (Cuts p):= by
  let bad:α × α→ ℝ:= fun (i,j) => (p i - p j).re / (p i - p j).im
  obtain ⟨r,hr⟩:= (finite_range bad).exists_notMem
  let c:ℂ:= ⟨1,r⟩
  have hc (i j:α) (ne:i ≠ j):(c*p i).re ≠ (c*p j).re:= by
    intro he
    have:(c*(p i - p j)).re = 0:= by rw [mul_sub,Complex.sub_re,he,sub_self]
    rw [Complex.mul_re,show c.re = 1 from rfl,show c.im = r from rfl,one_mul,
      sub_eq_zero] at this
    have hi:(p i - p j).im ≠ 0:= by
      intro e
      rw [e,mul_zero] at this
      exact ne (h (sub_eq_zero.mp (Complex.ext this e)))
    exact hr ⟨(i,j),(div_eq_iff hi).mpr this⟩
  have:∀ᶠ d:ℝ in 𝓝[>] 0,∀ i j,i ≠ j→ 2*d ≤ dist (c*p i).re (c*p j).re:= by
    simp only [Filter.eventually_all]
    intro i j ne
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (half_pos (dist_pos.mpr (hc i j ne))))] with d hd
    linarith
  obtain ⟨d,hd,se⟩:= (Filter.Eventually.and (show ∀ᶠ d:ℝ in 𝓝[>] 0,0<d from self_mem_nhdsWithin) this).exists
  refine ⟨c,?_,d,hd,se⟩
  exact fun e => one_ne_zero (show (1:ℝ) = 0 from congrArg Complex.re e)
variable (C:Cuts p)
public def X:ℂ →L[ℝ] ℝ:= Complex.reCLM.comp (C.c • ContinuousLinearMap.id ℝ ℂ)
public def Y:ℂ →L[ℝ] ℝ:= Complex.imCLM.comp (C.c • ContinuousLinearMap.id ℝ ℂ)
public def xy (x y:ℝ):ℂ:= (x + y * Complex.I) / C.c
@[simp] lemma X_xy (x y):C.X (C.xy x y) = x:= by
  change (C.c * (_ / C.c)).re = _
  simp [mul_div_cancel₀ _ C.c_ne]
@[simp] lemma Y_xy (x y):C.Y (C.xy x y) = y:= by
  change (C.c * (_ / C.c)).im = _
  simp [mul_div_cancel₀ _ C.c_ne]
lemma continuous_xy {Z:Type} [TopologicalSpace Z] {x y:Z→ ℝ}
    (hx:Continuous x) (hy:Continuous y):Continuous (fun z => C.xy (x z) (y z)):= by
  unfold xy
  fun_prop
lemma ext {z w} (hx:C.X z = C.X w) (hy:C.Y z = C.Y w):z = w :=
  mul_left_cancel₀ C.c_ne (Complex.ext hx hy)
public def slit:Set ℂ:= {z | ∀ i,C.X z = C.X (p i)→ C.Y z < C.Y (p i)}
lemma slit_sub:C.slit ⊆ (range p)ᶜ:= by
  rintro _ hz ⟨i,rfl⟩
  exact lt_irrefl _ (hz i rfl)
lemma open_slit [Finite α]:IsOpen C.slit:= by
  simp only [slit,imp_iff_not_or,ofPred_forall,ofPred_or]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_ne.preimage C.X.continuous).union (isOpen_gt' _ |>.preimage C.Y.continuous)
open unitInterval in
lemma slit_vert [Finite α] {S:Set ℝ} [ContractibleSpace S] :
    ContractibleSpace ↥(C.slit ∩ (C.X ⁻¹' S)):= by
  obtain ⟨m,hm⟩:= (finite_range fun i => C.Y (p i)).bddBelow
  obtain ⟨y,hy⟩:= exists_lt m
  have hy' (i):y < C.Y (p i):= hy.trans_le (hm ⟨i,rfl⟩)
  let D:= C.slit ∩ C.X ⁻¹' S
  let f:C(D,S):= ⟨fun z => ⟨_,z.property.2⟩,by fun_prop⟩
  let g:C(S,D):= ⟨fun x => ⟨C.xy x y,fun i _ => by simpa using hy' i,
    show C.X _ ∈ S by rw [X_xy]; exact x.property⟩,Continuous.subtype_mk (C.continuous_xy continuous_subtype_val continuous_const) _⟩
  let h:I × D→ ℂ:= fun q =>
    C.xy (C.X q.2) ((1-q.1.val) • C.Y q.2 + q.1.val • y)
  have hm' (q):h q ∈ D:= by
    constructor
    · intro i e
      simp only [h,X_xy] at e
      simp only [h,Y_xy]
      rw [← mem_Iio]
      exact convex_Iio _ (mem_Iio.mpr (q.2.property.1 i e)) (mem_Iio.mpr (hy' i)) (sub_nonneg.mpr q.1.2.2) q.1.2.1 (by ring)
    · simpa [h] using q.2.property.2
  refine contractible_via f g ⟨⟨⟨_,Continuous.subtype_mk (C.continuous_xy (C.X.continuous.comp (continuous_subtype_val.comp continuous_snd)) (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (C.Y.continuous.comp (continuous_subtype_val.comp continuous_snd))).add ((continuous_subtype_val.comp continuous_fst).smul continuous_const))) hm'⟩,?_,?_⟩⟩
  · intro z
    apply Subtype.ext
    apply C.ext <;> simp [h]
  · intro z
    apply Subtype.ext
    simp [h,g,f]
public def slitParts [Finite α]:Parts C.slit Unit :=
  Parts.single C.open_slit (by
    have:= (convex_univ (𝕜:=ℝ)).contractibleSpace (univ_nonempty (α:=ℝ))
    have h:= C.slit_vert (S:=univ)
    rwa [preimage_univ,inter_univ] at h)
public def strip (i:α):= C.X ⁻¹' Metric.ball (C.X (p i)) C.d
lemma convex_strip (i):Convex ℝ (C.strip i) :=
  (convex_ball ..).linear_preimage C.X.toLinearMap
lemma open_strip (i):IsOpen (C.strip i):= Metric.isOpen_ball.preimage C.X.continuous
lemma mem_strip {z i} (hx:C.X z = C.X (p i)):z ∈ C.strip i:= by
  rw [strip,mem_preimage,hx]
  exact Metric.mem_ball_self C.pos
lemma strip_unique {z i j} (hi:z ∈ C.strip i) (hj:z ∈ C.strip j):i = j:= by
  by_contra ne
  have he:2*C.d ≤ dist (C.X (p i)) (C.X (p j)):= C.sep i j ne
  rw [strip,mem_preimage,Metric.mem_ball] at hi hj
  rw [dist_comm] at hi
  linarith [dist_triangle (C.X (p i)) (C.X z) (C.X (p j))]
lemma strip_sub (i):C.strip i \ {p i} ⊆ (range p)ᶜ:= by
  rintro _ ⟨h,n⟩ ⟨j,rfl⟩
  cases C.strip_unique h (C.mem_strip rfl)
  exact n rfl
lemma strip_slit {z i} (hi:z ∈ C.strip i)
    (h:C.X z = C.X (p i)→ C.Y z < C.Y (p i)):z ∈ C.slit:= by
  intro j hx
  cases C.strip_unique hi (C.mem_strip hx)
  exact h hx
lemma slit_or_strip (z):z ∈ C.slit ∨ z ∈ ⋃ i,C.strip i :=
  or_iff_not_imp_right.mpr fun h i hx => (h (mem_iUnion.mpr ⟨i,C.mem_strip hx⟩)).elim
public def stripParts [Finite α]:Parts (C.slit ∩ ⋃ i,C.strip i) α where
  part i:= C.slit ∩ C.strip i
  open_part i:= C.open_slit.inter (C.open_strip i)
  contractible i:= by
    have:= (convex_ball (C.X (p i)) C.d).contractibleSpace ⟨_,Metric.mem_ball_self C.pos⟩
    exact C.slit_vert
  unique hi hj:= C.strip_unique hi.2 hj.2
  union:= (inter_iUnion ..).symm
public def spike (i):= C.strip i ∩ C.Y ⁻¹' Ioi (C.Y (p i))
lemma convex_spike (i):Convex ℝ (C.spike i) :=
  (C.convex_strip i).inter ((convex_Ioi _).linear_preimage C.Y.toLinearMap)
lemma open_spike (i):IsOpen (C.spike i) :=
  (C.open_strip i).inter (isOpen_Ioi.preimage C.Y.continuous)
public def spikes:= ⋃ i,C.spike i
lemma spikes_sub:C.spikes ⊆ (range p)ᶜ:= by
  refine iUnion_subset fun i z hz => C.strip_sub i ⟨hz.1,?_⟩
  rintro (rfl:z = p i)
  exact lt_irrefl (C.Y (p i)) hz.2
lemma slit_or_spikes {z} (hz:z ∈ (range p)ᶜ):z ∈ C.slit ∨ z ∈ C.spikes:= by
  refine or_iff_not_imp_right.mpr fun h i hx => lt_of_le_of_ne
    (not_lt.mp fun lt => h (mem_iUnion.mpr ⟨i,C.mem_strip hx,lt⟩))
    fun e => hz ⟨i,(C.ext hx e).symm⟩
public def lip (i:α) (right:Bool) :=
  C.spike i ∩ C.X ⁻¹' ((if right then Ioi else Iio) (C.X (p i)))
lemma lip_nonempty (i b):(C.lip i b).Nonempty:= by
  refine ⟨C.xy (C.X (p i) + if b then C.d/2 else -C.d/2) (C.Y (p i)+1),?_⟩
  cases b <;> simp [lip,spike,strip,Metric.mem_ball,abs_of_pos C.pos] <;>
    repeat' first | constructor | linarith [C.pos]
lemma convex_lip (i b):Convex ℝ (C.lip i b):= by
  refine (C.convex_spike i).inter (Convex.linear_preimage ?_ C.X.toLinearMap)
  split
  · exact convex_Ioi _
  · exact convex_Iio _
lemma open_lip (i b):IsOpen (C.lip i b):= by
  refine (C.open_spike i).inter (IsOpen.preimage C.X.continuous ?_)
  split
  · exact isOpen_Ioi
  · exact isOpen_Iio
public def spikeParts:Parts C.spikes α where
  part:= C.spike
  open_part:= C.open_spike
  contractible i:= (C.convex_spike i).contractibleSpace
    ((C.lip_nonempty i true).mono inter_subset_left)
  unique hi hj:= C.strip_unique hi.1 hj.1
  union:= rfl
public def lipParts:Parts (C.slit ∩ C.spikes) (α × Bool) where
  part e:= C.lip e.1 e.2
  open_part e:= C.open_lip e.1 e.2
  contractible e:= (C.convex_lip e.1 e.2).contractibleSpace (C.lip_nonempty ..)
  unique:= by
    rintro z ⟨i,b⟩ ⟨j,c⟩ hi hj
    obtain rfl:i=j:= C.strip_unique hi.1.1 hj.1.1
    cases b <;> cases c
    · rfl
    · exact (lt_asymm (a:=C.X z) (b:=C.X (p i)) hi.2 hj.2).elim
    · exact (lt_asymm (a:=C.X z) (b:=C.X (p i)) hj.2 hi.2).elim
    · rfl
  union:= by
    apply Subset.antisymm
    · refine iUnion_subset ?_
      rintro ⟨i,b⟩ z ⟨h,hb⟩
      refine ⟨C.strip_slit h.1 (fun hx => ?_),mem_iUnion.mpr ⟨i,h⟩⟩
      cases b <;> simp [hx] at hb
    · rintro z ⟨h,k⟩
      obtain ⟨i,m⟩:= mem_iUnion.mp k
      rcases lt_trichotomy (C.X z) (C.X (p i)) with l|e|g
      · exact mem_iUnion.mpr ⟨(i,false),m,l⟩
      · exact (lt_asymm (h i e) m.2).elim
      · exact mem_iUnion.mpr ⟨(i,true),m,g⟩
end Cuts
public def Parts.subtype {X:Type} [TopologicalSpace X] {s U:Set X}
    (P:Parts U α) (h:U ⊆ s):Parts ((Subtype.val:s→ X) ⁻¹' U) α where
  part i:= Subtype.val ⁻¹' P.part i
  open_part i:= (P.open_part i).preimage continuous_subtype_val
  contractible i:= by
    have:= P.contractible i
    exact Homeomorph.contractibleSpace (Y:=P.part i) {
      toFun z:= ⟨z.val.val,z.property⟩
      invFun z:= ⟨⟨z.val,h (P.sub i z.property)⟩,z.property⟩
      left_inv _:= rfl
      right_inv _:= rfl
      continuous_toFun:= by fun_prop
      continuous_invFun:= by fun_prop
    }
  unique hi hj:= P.unique hi hj
  union:= by rw [← preimage_iUnion,P.union]
namespace Cuts
variable {p:α→ ℂ} (C:Cuts p)
public def split [Finite α] :
    Split ((Subtype.val:↥(range p)ᶜ→ ℂ) ⁻¹' C.slit) (Subtype.val ⁻¹' C.spikes)
      Unit α (α × Bool) where
  left:= C.slitParts.subtype C.slit_sub
  right:= C.spikeParts.subtype C.spikes_sub
  band:= C.lipParts.subtype (inter_subset_left.trans C.slit_sub)
  cover z:= C.slit_or_spikes z.property
public def treeSet:Set (α × Bool):= {e | e.2 = false}
public def lab:↥((treeSet (α:=α))ᶜ) ≃ α where
  toFun e:= e.val.1
  invFun i:= ⟨(i,true),show true ≠ false by decide⟩
  left_inv:= by
    rintro ⟨⟨i,_|_⟩,h⟩
    · exact (h rfl).elim
    · rfl
  right_inv _:= rfl
lemma tree [Finite α]:Tree C.split.l C.split.r treeSet:= by
  have el:C.split.l = fun _ => .inl ():= rfl
  have er:C.split.r = fun e => .inr e.1:= by
    funext e
    rw [Split.r]
    apply congrArg
    apply C.split.right.unique (C.split.right.idx_mem _)
    exact (C.split.point e).property.1
  rw [el,er]
  constructor
  · intro P h
    have h':∀ a,P (.inl ()) ↔ P a
      | .inl _ => Iff.rfl
      | .inr i => h (i,false) rfl
    intro a _ b _
    exact ((h' a).symm.trans (h' b)).mp
  · intro G inst f
    obtain ⟨g⟩:= inst
    refine ⟨Sum.elim (fun _ => g) (fun i => f (i,false) g),?_⟩
    rintro ⟨i,b⟩ (rfl:b = false)
    rfl
open unitInterval
private lemma upper_arc {x:ℝ} (hx:Real.pi/2<x) (hk:x<2*Real.pi+Real.pi/2)
    (h:Real.cos x = 0):Real.sin x < 0:= by
  rcases lt_trichotomy x (Real.pi + Real.pi/2) with l|rfl|g
  · exact ((Real.cos_neg_of_pi_div_two_lt_of_lt hx l).ne h).elim
  · simp [Real.sin_add]
  · have:0 < Real.cos (x-2*Real.pi):= Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
    simp [h] at this
lemma circle (i:α) {ε:ℝ} (hε:0 < ε) :
    ∃ (u:ℂ) (y:↥(range p)ᶜ) (q:Path y y) (a:I),
      u ≠ 0 ∧ ‖u‖ < ε ∧
      (∀ t,(q t:ℂ) = p i + u * Complex.exp (2*Real.pi*Complex.I*(t:ℝ))) ∧
      (q 0:ℂ) ∈ C.lip i true ∧ (q a:ℂ) ∈ C.lip i false ∧
      (∀ t ≤ a,(q t:ℂ) ∈ C.spikes) ∧
      (∀ t,a ≤ t→ (q t:ℂ) ∈ C.slit):= by
  have hc:= norm_pos_iff.mpr C.c_ne
  obtain ⟨r,hr,h⟩:= exists_between (lt_min C.pos (mul_pos hε hc))
  let θ (t:I):= Real.pi/4 + 2*Real.pi*t.val
  let e (x:ℝ):= Complex.exp (x * Complex.I)
  let u:= (r/C.c:ℂ) * e (Real.pi/4)
  let z (t:I):= p i + u * Complex.exp (2*Real.pi*Complex.I*(t:ℝ))
  have zz (t):C.c * z t = C.c * p i + r * e (θ t):= by
    unfold z u θ e
    rw [Complex.ofReal_add,add_mul,Complex.exp_add]
    push_cast
    field_simp [C.c_ne]
  have x (t):C.X (z t) = C.X (p i) + r*Real.cos (θ t):= by
    change (C.c * z t).re = (C.c * p i).re + _
    rw [zz]
    simp [e,Complex.exp_ofReal_mul_I_re]
  have y (t):C.Y (z t) = C.Y (p i) + r*Real.sin (θ t):= by
    change (C.c * z t).im = (C.c * p i).im + _
    rw [zz]
    simp [e,Complex.exp_ofReal_mul_I_im]
  have hs (t):z t ∈ C.strip i:= by
    rw [strip,mem_preimage,Metric.mem_ball,x,Real.dist_eq,add_sub_cancel_left,abs_mul,abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le (Real.abs_cos_le_one _)).trans_lt (lt_min_iff.mp h).1
  let a:I:= ⟨1/4,by constructor <;> norm_num⟩
  have ta:θ a = 3*Real.pi/4:= by simp [θ,a]; ring
  have t0:θ 0 = Real.pi/4:= by simp [θ]
  have inc:Monotone θ:= fun _ _ h => by unfold θ; gcongr
  have hp:= Real.pi_pos
  have sp (t) (ht:t ≤ a):z t ∈ C.spike i:= by
    refine ⟨hs _,show _ < C.Y _ from ?_⟩
    rw [y,lt_add_iff_pos_right]
    exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi
      (by linarith [inc (show 0 ≤ t from nonneg t)]) (by linarith [inc ht]))
  have spikes (t) (ht:t ≤ a):z t ∈ C.spikes:= mem_iUnion.mpr ⟨_,sp t ht⟩
  have slit (t) (ht:a ≤ t):z t ∈ C.slit:= by
    refine C.strip_slit (hs _) ?_
    rw [x,y,add_eq_left,mul_eq_zero,or_iff_right hr.ne',add_lt_iff_neg_left]
    intro hx
    apply mul_neg_of_pos_of_neg hr
    refine upper_arc (by linarith [inc ht]) ((inc (show t ≤ 1 from le_one t)).trans_lt ?_) hx
    simp [θ]
    linarith
  have m (t):z t ∈ (range p)ᶜ:= (le_total t a).elim
    (fun ht => C.spikes_sub (spikes t ht)) (fun ht => C.slit_sub (slit t ht))
  have n:‖u‖ = r / ‖C.c‖:= by
    unfold u e
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I]
    simp [abs_of_pos hr]
  refine ⟨u,⟨_,m 0⟩,
    ⟨⟨fun t => ⟨_,m t⟩,by unfold z; fun_prop⟩,rfl,Subtype.ext (show z 1 = z 0 by simp [z])⟩,
    a,norm_pos_iff.mp (n.symm ▸ div_pos hr hc),?_,fun _ => rfl,
    ⟨sp 0 (nonneg a),show C.X (p i) < C.X (z 0) from ?_⟩,
    ⟨sp a le_rfl,show C.X (z a) < C.X (p i) from ?_⟩,
    spikes,slit⟩
  · rw [n,div_lt_iff₀ hc]
    exact (lt_min_iff.mp h).2
  · rw [x,t0,lt_add_iff_pos_right]
    exact mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩)
  · rw [x,ta,add_lt_iff_neg_left]
    exact mul_neg_of_pos_of_neg hr (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith))
open Path.Homotopic.Quotient
lemma subdivide {Z:Type} [TopologicalSpace Z] (b:PathBasis Z α)
    {x y:Z} (q:Path x y) (a:I) :
    b.equiv (.mk q) = b.equiv (.mk (q.subpath a 1)) * b.equiv (.mk (q.subpath 0 a)):= by
  rw [← b.equiv_trans,← mk_trans,
    eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩,Path.subpath_zero_one]
  exact (b.equiv_cast ..).symm
include C in
lemma positive [Finite α] :
    ∃ b:PathBasis ↥(range p)ᶜ α,∀ x i,PositiveAround (p i) (b.gen x i):= by
  obtain ⟨b,hb₁,hb₂⟩:= Split.tree_basis C.tree lab
  refine ⟨b,fun x i ε hε => ?_⟩
  obtain ⟨u,y,q,a,ne,lt,e,r,l,h,g⟩:= C.circle i hε
  refine ⟨u,y,b.refPath x y,q,ne,lt,e,b.equiv.injective ?_⟩
  rw [b.equiv_gen,b.equiv_trans,b.equiv_symm,b.equiv_trans,b.equiv_refPath,
    inv_one,one_mul,mul_one,subdivide b q a,hb₁,one_mul,
    hb₂ (e:=(i,true)) (e':=(i,false)) _ _ r l]
  · simp [Split.canonical,treeSet]
    rfl
  · rw [Path.range_subpath_of_le _ _ _ (nonneg a)]
    rintro _ ⟨t,ht,rfl⟩
    exact h t ht.2
  · rw [Path.range_subpath_of_le _ _ _ (le_one a)]
    rintro _ ⟨t,ht,rfl⟩
    exact g t ht.1
end Cuts
variable {X:Type} [TopologicalSpace X] {f:X→ ℂ}
theorem rank_cover [ConnectedSpace X] (s:Finset ℂ)
    (hc:Continuous f) (hm:∀ x,f x ∉ s) (h:IsCoveringMapOn f (s:Set ℂ)ᶜ)
    (hf:∀ z ∉ s,Finite (Pfiber f z))
    (d) (hd:∀ z ∉ s,Nat.card (Pfiber f z) = d) :
    ∃ α:Type,Finite α ∧ Nonempty (PathBasis X α) ∧
      0 < d ∧ Nat.card α + d = 1 + d*s.card:= by
  let p:= (Subtype.val:s→ ℂ)
  have e:range p = ↑s:= Subtype.range_val
  obtain ⟨C⟩:= Cuts.exists_cuts (p:=p) Subtype.val_injective
  have pull {A:Type} [Finite A] {U:Set ℂ} (P:Parts U A) (sub:U ⊆ (range p)ᶜ) :
      ∃ B:Type,Finite B ∧ Nonempty (Parts (f ⁻¹' U) B) ∧
        Nat.card B = Nat.card A * d:= by
    rw [e] at sub
    obtain ⟨B,h₁,h₂,g⟩:= P.preimage hc (h.mono sub) (fun z hz => hf z (sub hz))
    exact ⟨B,h₁,h₂,g d fun z hz => hd z (sub hz)⟩
  obtain ⟨_,_,⟨L⟩,l⟩:= pull C.slitParts C.slit_sub
  obtain ⟨_,_,⟨R⟩,r⟩:= pull C.spikeParts C.spikes_sub
  obtain ⟨_,_,⟨M⟩,m⟩:= pull C.lipParts (inter_subset_left.trans C.slit_sub)
  obtain ⟨β,n,b,k⟩:= Split.rank {
    left:=L,right:=R,band:=M,
    cover:=fun x => by exact C.slit_or_spikes (by rw [e]; exact hm x)}
  refine ⟨β,n,b,?_,?_⟩
  · obtain ⟨x⟩:= (inferInstance:Nonempty X)
    rw [← hd _ (hm x)]
    exact Nat.card_pos_iff.mpr ⟨⟨x,rfl⟩,hf _ (hm x)⟩
  · rw [l,r,m] at k
    simp [Nat.card_eq_fintype_card] at k ⊢
    linarith
theorem split_ramified [T2Space X] [StronglyLocallyContractibleSpace X]
    (s:Finset ℂ) (hc:Continuous f) (hf:IsClosedMap f)
    (fin:∀ z,(f ⁻¹' {z}).Finite) (h:IsCoveringMapOn f (s:Set ℂ)ᶜ) :
    ∃ (U V:Set X) (A B E:Type),Finite A ∧ Finite B ∧ Finite E ∧
      Nonempty (Split U V A B E):= by
  let p:= (Subtype.val:s→ ℂ)
  have e:range p = ↑s:= Subtype.range_val
  rw [←e] at h
  obtain ⟨C⟩:= Cuts.exists_cuts (p:=p) Subtype.val_injective
  obtain ⟨A,m,⟨L⟩,-⟩:= C.slitParts.preimage hc (h.mono C.slit_sub) (fun z _ => fin z)
  obtain ⟨E,n,⟨M⟩,-⟩:= C.stripParts.preimage hc
    (h.mono (inter_subset_left.trans C.slit_sub)) (fun z _ => fin z)
  choose B g P using fun i => Parts.ramified_convex (C.convex_strip i) (C.open_strip i)
    (C.mem_strip rfl) hc hf (fin _) (h.mono (C.strip_sub i))
  exact ⟨_,_,A,Σ i,B i,E,m,inferInstance,n,⟨{
    left:= L
    right:= Parts.sigma (fun i => Classical.choice (P i))
      (fun hi hj => C.strip_unique hi hj) (preimage_iUnion ..).symm
    band:= M
    cover:= fun x => C.slit_or_strip (f x)
  }⟩⟩
theorem assemblyStepFreeLine:FreeLine:= by
  constructor
  intro α _ s p hs
  subst s
  obtain ⟨C⟩:= Cuts.exists_cuts p.injective
  exact C.positive
end OAT.Curves.Bipartite
end
end
end

-- Curves.Paths.Affine
section
section
noncomputable section
open Set Function Topology
namespace OAT.Curves
open Bipartite
theorem FreeCover.assemblyStep:FreeCover where
  basis_card {k} _ {L} A ι _:= by
    have m x:= (A.proj ι x).property
    have op:= (L.poles ι).finite_toSet.isClosed.isOpen_compl
    refine rank_cover (f:=A.z) _ ((A.isLocalHomeomorph_z ι).continuous) m
      (.of_isCoveringMap_subtype op m (A.isCoveringMap ι))
      (fun z _ => A.finite_fiber ι z) _ ?_
    intro z hz
    change Nat.card (A.Fiber ι z) = _
    rw [Nat.card_eq_fintype_card]
    exact A.card_fiber (mt (L.mem_poles ..).mpr hz)
variable {k A:Type} [Field k] [CommRing A] [Algebra k A]
theorem Projection.covering_over (P:Projection k A) (σ:k →+* ℂ) :
    IsCoveringMapOn (P.z (ι:=σ)) (U (P.L.poles σ)):= by
  let e:= (Sol.isOpenEmbedding_restrict_away P.B P.s).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (P.range_restrict σ))
  have op:IsOpen (U (P.L.poles σ)):= (P.L.poles σ).finite_toSet.isClosed.isOpen_compl
  refine .of_isCoveringMap_restrictPreimage _ op (op.preimage (P.isProperMap σ).continuous)
    ((IsCoveringMap.comp_homeomorph_iff e).mp ?_)
  convert P.B.isCoveringMap σ using 1
  funext y
  exact Subtype.ext (P.z_restrict y)
open Analytic in
theorem Bipartite.smooth_split [SmoothCurve k A] [CurveTopo] [Shrinking] (σ:k →+* ℂ) :
    ∃ (U V:Set (Sol σ A)) (L R E:Type),Finite L ∧ Finite R ∧ Finite E ∧
      Nonempty (Split U V L R E):= by
  have:CManifold (Sol σ A):= by
    refine ⟨fun x => ?_⟩
    obtain ⟨e,he⟩:= CurveTopo.chart x
    exact ⟨_,(e.hasDim_iff he).mp (hasDim_cdim _)⟩
  have:= CManifold.slc (Sol σ A)
  have:= σ.charZero
  obtain ⟨P,-⟩:= Shrinking.projection k A ∅
  have pr:= P.isProperMap σ
  exact split_ramified (P.L.poles σ) pr.continuous pr.isClosedMap P.finite_fiber (P.covering_over σ)
theorem FreeCurve.assemblyStep [CurveTopo] [Shrinking]:FreeCurve where
  exists_basis A _ _ _ _ σ _:= by
    obtain ⟨_,_,_,_,_,_,_,_,⟨D⟩⟩:= smooth_split (A:=A) σ
    obtain ⟨α,h,b,-⟩:= D.rank
    exact ⟨α,h,b⟩
end OAT.Curves
end
end
end

theorem OMA.solution : OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  have hFreeLine : OAT.Curves.FreeLine :=
    @OAT.Curves.Bipartite.assemblyStepFreeLine
  have hSeparatorClaim : OAT.Curves.Kernel.SeparatorClaim.{0} :=
    @OAT.Curves.Kernel.SeparatorClaim.assemblyStep.{0}
  have hRET : OAT.Curves.Cover.RET :=
    @OAT.Curves.Cover.RET.assemblyStep
      hFreeLine hSeparatorClaim
  have hCurveCoord : OAT.Curves.CurveCoord :=
    @OAT.Curves.CurveCoord.assemblyStep
  have hCurveTopo : OAT.Curves.CurveTopo :=
    @OAT.Curves.CurveTopo.assemblyStep
      hCurveCoord
  have hClopen : OAT.Curves.Cover.Clopen :=
    @OAT.Curves.Cover.Clopen.assemblyStep
  have hFreeCover : OAT.Curves.FreeCover :=
    @OAT.Curves.FreeCover.assemblyStep
  have hPerfectCover : OAT.Curves.PerfectCover :=
    @OAT.Curves.PerfectCover.assemblyStep
      hFreeCover
  have hPerfect : OAT.Curves.Perfect :=
    @OAT.Curves.Perfect.assemblyStep
      hCurveTopo hPerfectCover
  have hCurveComponents : OAT.Curves.CurveComponents :=
    @OAT.Curves.CurveComponents.assemblyStep
      hClopen hCurveTopo
  have hProGalois : OAT.Curves.ProGalois :=
    @OAT.Curves.ProGalois.assemblyStep
      hRET hCurveTopo hCurveComponents
  have hShrinking : OAT.Curves.Shrinking :=
    @OAT.Curves.Shrinking.assemblyStep
  have hFreeCurve : OAT.Curves.FreeCurve :=
    @OAT.Curves.FreeCurve.assemblyStep
      hCurveTopo hShrinking
  exact ⟨hCurveTopo, @OAT.Curves.CurveConn.assemblyStep hClopen, hFreeCover,
    hFreeCurve, hPerfect, hCurveComponents, @OAT.Curves.IteratedComparison.assemblyStep hCurveCoord, hProGalois⟩
