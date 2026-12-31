import OMAStatements.S_eppa_finite_tournaments
import Mathlib
-- Source: https://github.com/RayjunWang/EPPAtournaments/tree/44bb477c26e7bf34aa484ffd617d344653ccc699
-- Credit: RayjunWang (RayjunWang/EPPAtournaments), licence Apache-2.0

namespace OMA.P_eppa_finite_tournaments

namespace TournamentEPPA

def IsTournament {A : Type} (r : A → A → Prop) : Prop :=
  (∀ a, ¬ r a a) ∧ ∀ a b, a ≠ b → (r a b ↔ ¬ r b a)

def ExtendsAll {A B : Type} (r : A → A → Prop) (s : B → B → Prop) (e : A ↪ B) : Prop :=
  ∀ (D : Set A) (p : D ↪ A),
    (∀ x y : D, r x.val y.val ↔ r (p x) (p y)) →
    ∃ g : Equiv.Perm B, (∀ x y, s (g x) (g y) ↔ s x y) ∧
      ∀ x : D, g (e x.val) = e (p x)

end TournamentEPPA

noncomputable section

open Set Filter Topology
namespace EPPA

variable {X Y Z A B : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem lc_const (a : A) : IsLocallyConstant (fun _ : X => a) :=
  IsLocallyConstant.const a

theorem lc_eval {f : X → A} (hf : IsLocallyConstant f) (g : A → B) :
    IsLocallyConstant (fun x => g (f x)) := hf.comp g

theorem lc_pi {ι : Type} [Finite ι] {f : X → ι → A}
    (hf : ∀ i, IsLocallyConstant (fun x => f x i)) : IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_eventually_eq f).2 fun x => ?_
  filter_upwards [eventually_all.mpr (fun i => (hf i).eventually_eq x)] with y hy
  exact funext hy

theorem lc_pred {U : Set X} (hU : IsClopen U) :
    IsLocallyConstant (fun x : X => x ∈ U) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  by_cases hx : x ∈ U
  · filter_upwards [hU.isOpen.mem_nhds hx] with y hy
    exact propext (iff_of_true hy hx)
  · filter_upwards [hU.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact propext (iff_of_false hy hx)

theorem lc_ite {U : Set X} [DecidablePred (· ∈ U)] (hU : IsClopen U)
    {f g : X → A} (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) :
    IsLocallyConstant (fun x => if x ∈ U then f x else g x) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  filter_upwards [(lc_pred hU).eventually_eq x, hf.eventually_eq x, hg.eventually_eq x]
    with y hy hyf hyg
  change (y ∈ U) = (x ∈ U) at hy
  simp only [hyf, hyg, show y ∈ U ↔ x ∈ U from Iff.of_eq hy]

theorem lc_clopen {f : X → Prop} (hf : IsLocallyConstant f) :
    IsClopen {x | f x} := by
  simpa only [eq_iff_iff, iff_true] using hf.isClopen_fiber True

theorem lc_eq_set {f g : X → A} (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) :
    IsClopen {x | f x = g x} := lc_clopen (hf.comp₂ hg Eq)

theorem lc_ne_set {f g : X → A} (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) :
    IsClopen {x | f x ≠ g x} := (lc_eq_set hf hg).compl

variable [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]

theorem chooseLC (R : X → A → Prop) (ho : ∀ a, IsOpen {x | R x a})
    (hex : ∀ x, ∃ a, R x a) [Nonempty A] :
    ∃ f : X → A, IsLocallyConstant f ∧ ∀ x, R x (f x) := by
  classical
  let p (s : Set X) := ∃ U : Set X, IsClopen U ∧ s ⊆ U ∧
    ∃ f : X → A, IsLocallyConstant f ∧ ∀ x ∈ U, R x (f x)
  have hu : p univ := by
    refine isCompact_univ.induction_on (p := p) ?_ ?_ ?_ ?_
    · exact ⟨∅, isClopen_empty, Subset.rfl, _, lc_const (Classical.arbitrary A),
        by simp⟩
    · rintro s t hst ⟨U,hU,ht,hf⟩
      exact ⟨U,hU,hst.trans ht,hf⟩
    · rintro s t ⟨U,hU,hs,f,hf,hfr⟩ ⟨V,hV,ht,g,hg,hgr⟩
      refine ⟨U ∪ V,hU.union hV,union_subset_union hs ht,_,lc_ite hU hf hg,?_⟩
      intro x hx
      by_cases hu : x ∈ U
      · simp only [if_pos hu]
        exact hfr x hu
      · simp only [if_neg hu]
        exact hgr x (hx.resolve_left hu)
    · intro x _
      obtain ⟨a,ha⟩ := hex x
      obtain ⟨U,hU,hx,hs⟩ := compact_exists_isClopen_in_isOpen (ho a) ha
      exact ⟨U, mem_nhdsWithin_of_mem_nhds (hU.isOpen.mem_nhds hx),
        U, hU, Subset.rfl, _, lc_const a, fun _ hy => hs hy⟩
  obtain ⟨U,_,hU,f,hf,hfr⟩ := hu
  exact ⟨f,hf,fun x => hfr x (hU (mem_univ x))⟩

theorem chooseLiftLC {s : Set Y} (hs : IsCompact s) {p : Y → X} (hp : Continuous p)
    (R : Y → A → Prop) (hR : ∀ a, IsLocallyConstant (fun y => R y a))
    (hex : ∀ x, ∃ a, ∀ y ∈ s, p y = x → R y a) [Nonempty A] :
    ∃ f : X → A, IsLocallyConstant f ∧ ∀ y ∈ s, R y (f (p y)) := by
  have hopen (a : A) : IsOpen {x | ∀ y ∈ s, p y = x → R y a} := by
    have hC : IsClosed {y | ¬R y a} := (lc_clopen (hR a)).isOpen.isClosed_compl
    convert ((hs.inter_right hC).image hp).isClosed.isOpen_compl using 1
    ext x
    simp [Set.mem_image, and_imp]
    exact ⟨fun h y hy hR he => hR (h y hy he),fun h y hy he => by_contra (fun hR => h y hy hR he)⟩
  obtain ⟨f,hf,h⟩ := chooseLC (fun x a => ∀ y ∈ s, p y = x → R y a) hopen hex
  exact ⟨f,hf,fun y hy => h _ y hy rfl⟩

theorem descendLC {s : Set Y} (hs : IsCompact s) {p : Y → X} (hp : Continuous p)
    {g : Y → A} [Nonempty A] (hg : IsLocallyConstant g)
    (h : ∀ y ∈ s, ∀ z ∈ s, p y = p z → g y = g z) :
    ∃ f : X → A, IsLocallyConstant f ∧ ∀ y ∈ s, f (p y) = g y := by
  classical
  refine chooseLiftLC hs hp (fun y a => a = g y)
    (fun a => lc_eval hg (a = ·)) ?_
  intro x
  by_cases hx : ∃ y ∈ s, p y = x
  · obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨g y,fun z hz he => h y hy z hz he.symm⟩
  · exact ⟨Classical.arbitrary A,fun z hz he => False.elim (hx ⟨z,hz,he⟩)⟩

theorem clopen_between {s u : Set X} (hs : IsCompact s) (hu : IsOpen u) (h : s ⊆ u) :
    ∃ U, IsClopen U ∧ s ⊆ U ∧ U ⊆ u := by
  classical
  have hex (x : X) : ∃ a : Bool, if a then x ∈ u else x ∉ s := by
    by_cases hx : x ∈ s
    · exact ⟨true,h hx⟩
    · exact ⟨false,hx⟩
  obtain ⟨f,hf,hf'⟩ := chooseLC (fun x (a : Bool) => if a then x ∈ u else x ∉ s)
    (by rintro (_|_); exact hs.isClosed.isOpen_compl; exact hu) hex
  refine ⟨_, hf.isClopen_fiber true, ?_, ?_⟩
  · intro x hx
    change f x = true
    by_contra hh
    have := hf' x
    simp [hh,hx] at this
  · intro x hx
    change f x = true at hx
    simpa [hx] using hf' x

end EPPA

end

noncomputable section

open Set Filter Topology
namespace EPPA

structure Graph where
  V : Type
  E : Type
  [vt : TopologicalSpace V]
  [et : TopologicalSpace E]
  [v2 : T2Space V]
  [e2 : T2Space E]
  [vk : CompactSpace V]
  [ek : CompactSpace E]
  [vd : TotallyDisconnectedSpace V]
  [ed : TotallyDisconnectedSpace E]
  s : E → V
  t : E → V
  cs : Continuous s
  ct : Continuous t

instance (G : Graph) : TopologicalSpace G.V := G.vt
instance (G : Graph) : TopologicalSpace G.E := G.et
instance (G : Graph) : T2Space G.V := G.v2
instance (G : Graph) : T2Space G.E := G.e2
instance (G : Graph) : CompactSpace G.V := G.vk
instance (G : Graph) : CompactSpace G.E := G.ek
instance (G : Graph) : TotallyDisconnectedSpace G.V := G.vd
instance (G : Graph) : TotallyDisconnectedSpace G.E := G.ed

namespace Graph

structure Part (G : Graph) where
  v : Set G.V
  e : Set G.E
  cv : IsClosed v
  ce : IsClosed e
  src : ∀ {a}, a ∈ e → G.s a ∈ v
  tgt : ∀ {a}, a ∈ e → G.t a ∈ v

structure Map (G T : Graph) where
  p : G.V → T.V
  q : G.E → T.E
  cp : Continuous p
  cq : Continuous q
  src : ∀ a, p (G.s a) = T.s (q a)
  tgt : ∀ a, p (G.t a) = T.t (q a)

variable {G T : Graph} {A : Type}

def OddPot (G : Graph) : Prop :=
  ∀ (H : Type) [Group H] [Finite H], Odd (Nat.card H) →
  ∀ a : G.E → H, IsLocallyConstant a →
    ∃ b : G.V → H, IsLocallyConstant b ∧ ∀ e, b (G.t e) = a e * b (G.s e)

theorem OddPot.add (ht : G.OddPot) (H : Type) [AddGroup H] [Finite H]
    (h : Odd (Nat.card H)) (a : G.E → H) (ha : IsLocallyConstant a) :
    ∃ b : G.V → H, IsLocallyConstant b ∧ ∀ e, b (G.t e) = a e + b (G.s e) :=
  let _ : Finite (Multiplicative H) := (inferInstance : Finite H)
  ht (Multiplicative H) h a ha

namespace Part
variable (D : G.Part)

theorem kv : IsCompact D.v := D.cv.isCompact
theorem ke : IsCompact D.e := D.ce.isCompact

instance : PartialOrder G.Part := PartialOrder.lift (fun d => (d.v,d.e)) (by
  rintro ⟨v,e,_,_,_,_⟩ ⟨v',e',_,_,_,_⟩ he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  rfl)

def restrict (U : Set G.V) (h : IsClosed U) : G.Part :=
  ⟨D.v ∩ U, D.e ∩ (G.s ⁻¹' U ∩ G.t ⁻¹' U), D.cv.inter h,
    D.ce.inter ((h.preimage G.cs).inter (h.preimage G.ct)),
    fun he => ⟨D.src he.1, he.2.1⟩, fun he => ⟨D.tgt he.1, he.2.2⟩⟩

theorem restrict_le (U : Set G.V) (h : IsClosed U) :
    D.restrict U h ≤ D := ⟨inter_subset_left,inter_subset_left⟩

def cut (J : Set G.E) (h : IsOpen J) : G.Part :=
  ⟨D.v, D.e ∩ Jᶜ, D.cv, D.ce.inter h.isClosed_compl,
    fun he => D.src he.1, fun he => D.tgt he.1⟩

theorem cut_le (J : Set G.E) (h : IsOpen J) :
    D.cut J h ≤ D := ⟨Subset.rfl,inter_subset_left⟩

def Flat (f : G.V → A) := ∀ a ∈ D.e, f (G.s a) = f (G.t a)

theorem Flat.comp {D : G.Part} {f : G.V → A} (h : D.Flat f) {B : Type} (g : A → B) :
    D.Flat (fun x => g (f x)) := fun a ha => congrArg g (h a ha)

theorem Flat.mono {D U : G.Part} {f : G.V → A} (h : D.Flat f) (hu : U ≤ D) :
    U.Flat f := fun a ha => h a (hu.2 ha)

def Conn : Prop := ∀ (f : G.V → Prop), IsLocallyConstant f → D.Flat f →
  ∀ x ∈ D.v, ∀ y ∈ D.v, f x = f y

theorem Conn.eq {D : G.Part} (h : D.Conn) {f : G.V → A} (hf : IsLocallyConstant f)
    (hflat : D.Flat f) {x y} (hx : x ∈ D.v) (hy : y ∈ D.v) : f x = f y := by
  have he := h _ (lc_eval hf (f x = ·)) (hflat.comp (f x = ·)) x hx y hy
  exact Eq.mp he rfl

def fiber (p : G.V → T.V) (x : T.V) := {y ∈ D.v | p y = x}
def Sep (u : G.Map T) (f : G.V → A) : Prop :=
  IsLocallyConstant f ∧ D.Flat f ∧ ∀ x ∈ D.v, ∀ y ∈ D.v, u.p x = u.p y → f x = f y → x = y

theorem Sep.embed {D : G.Part} {u : G.Map T} {f : G.V → A} (h : D.Sep u f)
    {B : Type} (i : A ↪ B) : D.Sep u (fun x => i (f x)) :=
  ⟨lc_eval h.1 i,h.2.1.comp i,fun x hx y hy e hef => h.2.2 x hx y hy e (i.injective hef)⟩

theorem Sep.mono {D U : G.Part} {u : G.Map T} {f : G.V → A} (h : D.Sep u f)
    (hU : U ≤ D) : U.Sep u f :=
  ⟨h.1,h.2.1.mono hU,fun x hx y hy => h.2.2 x (hU.1 hx) y (hU.1 hy)⟩

theorem Sep.inj {D : G.Part} {u : G.Map T} {f : G.V → A} (h : D.Sep u f)
    (x : T.V) : InjOn f (D.fiber (T := T) u.p x) :=
  fun a ha b hb => h.2.2 a ha.1 b hb.1 (ha.2.trans hb.2.symm)

def Inc (u : G.Map T) : Prop :=
  (∀ a ∈ D.e, ∀ b ∈ D.e, u.q a = u.q b → G.s a = G.s b → a = b) ∧
  (∀ a ∈ D.e, ∀ b ∈ D.e, u.q a = u.q b → G.t a = G.t b → a = b)

theorem Inc.mono {D U : G.Part} {u : G.Map T} (h : D.Inc u) (hU : U ≤ D) : U.Inc u :=
  ⟨fun a ha b hb => h.1 a (hU.2 ha) b (hU.2 hb),fun a ha b hb => h.2 a (hU.2 ha) b (hU.2 hb)⟩

def Bound (u : G.Map T) (m : ℕ) : Prop :=
  ∀ x, (D.fiber (T := T) u.p x).Finite ∧ (D.fiber (T := T) u.p x).ncard ≤ m

end Part
end Graph
end EPPA

end

noncomputable section

open Set
namespace EPPA

structure IsTournament {A : Type} (r : A → A → Prop) : Prop where
  irrefl : ∀ x, ¬ r x x
  asymm : ∀ {x y}, r x y → ¬ r y x
  total : ∀ {x y}, x ≠ y → r x y ∨ r y x

namespace Tournament

variable {A : Type} {r : A → A → Prop}

def aut (r : A → A → Prop) : Subgroup (Equiv.Perm A) where
  carrier := {p | ∀ x y, r (p x) (p y) ↔ r x y}
  one_mem' _ _ := Iff.rfl
  mul_mem' {p q} hp hq x y := (hp (q x) (q y)).trans (hq x y)
  inv_mem' {p} hp x y := by simpa using (hp (p.symm x) (p.symm y)).symm

theorem odd_aut [Finite A] (hr : IsTournament r) : Odd (Nat.card (aut r)) := by
  by_contra h
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := aut r) 2
    (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h))
  have hh := pow_orderOf_eq_one g
  rw [hg,pow_two] at hh
  have he : g = 1 := by
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro x
    have h2 : g.val (g.val x) = x :=
      congrArg (fun p : aut r => p.val x) hh
    change g.val x = x
    by_contra hx
    have hiff : r (g.val x) x ↔ r x (g.val x) := by
      have h' := g.property x (g.val x)
      rw [h2] at h'
      exact h'
    exact (hr.total hx).elim (fun hxy => hr.asymm hxy (hiff.mp hxy))
      (fun hyx => hr.asymm hyx (hiff.mpr hyx))
  rw [he,orderOf_one] at hg
  contradiction

structure Req (r : A → A → Prop) where
  dom : Set A
  perm : Equiv.Perm A
  good : ∀ x ∈ dom, ∀ y ∈ dom, r (perm x) (perm y) ↔ r x y

instance reqFinite [Finite A] : Finite (Req r) :=
  Finite.of_injective (fun p => (p.dom,p.perm)) (by
    rintro ⟨s,p,_⟩ ⟨t,q,_⟩ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl)

instance reqTop : TopologicalSpace (Req r) := ⊥
instance reqDisc : DiscreteTopology (Req r) := ⟨rfl⟩

theorem request [Finite A] (U V : Set A) (f : U ≃ V)
    (hf : ∀ x y : U, r x.val y.val ↔ r (f x).val (f y).val) :
    ∃ p : Req r, p.dom = U ∧ ∀ x : U, p.perm x.val = (f x).val := by
  classical
  refine ⟨⟨U,f.extendSubtype,?_⟩,rfl,fun x => f.extendSubtype_apply_of_mem _ x.property⟩
  intro x hx y hy
  rw [f.extendSubtype_apply_of_mem x hx,f.extendSubtype_apply_of_mem y hy]
  exact (hf ⟨x,hx⟩ ⟨y,hy⟩).symm

end Tournament
end EPPA

end

noncomputable section

open Set
open scoped Pointwise
namespace EPPA.Tournament
variable {A : Type} {r : A → A → Prop} {S B : Set A}

def onSet (r : A → A → Prop) (B : Set A) (x y : B) : Prop := r x.val y.val

theorem onSet_tournament (hr : IsTournament r) (B : Set A) : IsTournament (onSet r B) where
  irrefl x := hr.irrefl x.val
  asymm := fun h => hr.asymm h
  total := fun h => hr.total (fun he => h (Subtype.ext he))

structure Chart (r : A → A → Prop) (B S : Set A) (d : A → B) : Prop where
  inj : InjOn d S
  onto : ∀ b : B, ∃ x ∈ S, d x = b
  good : ∀ x ∈ S, ∀ y ∈ S, onSet r B (d x) (d y) ↔ r x y

def HasChart (r : A → A → Prop) (B S : Set A) := ∃ d, Chart r B S d

theorem has_self (r : A → A → Prop) {B : Set A} (hb : B.Nonempty) : HasChart r B B := by
  classical
  let f : A → B := fun x => if h : x ∈ B then ⟨x,h⟩ else hb.to_subtype.some
  have he (x) (hx : x ∈ B) : f x = ⟨x,hx⟩ := dif_pos hx
  refine ⟨f,?_,fun b => ⟨b.val,b.2,he _ b.2⟩,?_⟩
  · intro x hx y hy h
    rw [he _ hx,he _ hy] at h
    exact congrArg Subtype.val h
  · intro x hx y hy
    rw [he _ hx,he _ hy]
    rfl

theorem chart_step (p : Req r) (hs : S ⊆ p.dom) {d : A → B} :
    Chart r B (p.perm '' S) d ↔ Chart r B S (d ∘ p.perm) := by
  constructor
  · intro h
    refine ⟨fun _ hx _ hy he => p.perm.injective
      (h.inj (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) he),?_,?_⟩
    · intro b
      obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := h.onto b
      exact ⟨x,hx,he⟩
    · intro x hx y hy
      exact (h.good _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)).trans
        (p.good x (hs hx) y (hs hy))
  · intro h
    refine ⟨?_,?_,?_⟩
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
      exact congrArg p.perm (h.inj hx hy he)
    · intro b
      obtain ⟨x,hx,he⟩ := h.onto b
      exact ⟨_,mem_image_of_mem _ hx,he⟩
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact (h.good x hx y hy).trans (p.good x (hs hx) y (hs hy)).symm

theorem has_step (p : Req r) (hs : S ⊆ p.dom) (B : Set A) :
    HasChart r B S = HasChart r B (p.perm '' S) := by
  apply propext
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨d ∘ p.perm.symm,(chart_step p hs).mpr ?_⟩
    simpa [Function.comp_def] using hd
  · rintro ⟨d,hd⟩
    exact ⟨_,(chart_step p hs).mp hd⟩

theorem change_coordinates [Finite A] {d f : A → B}
    (hd : Chart r B S d) (hf : Chart r B S f) :
    ∃ g : aut (onSet r B), ∀ T ⊆ S, g • (d '' T) = f '' T := by
  choose u hu he using hd.onto
  have hi : Function.Injective (f ∘ u) := by
    intro x y h
    exact (he x).symm.trans ((congrArg d (hf.inj (hu x) (hu y) h)).trans (he y))
  let g := Equiv.ofBijective (f ∘ u) (Finite.injective_iff_bijective.mp hi)
  have hg : g ∈ aut (onSet r B) := by
    intro x y
    exact (hf.good _ (hu x) _ (hu y)).trans
      (by simpa only [he] using (hd.good _ (hu x) _ (hu y)).symm)
  refine ⟨⟨g,hg⟩,fun T ht => ?_⟩
  change g '' (d '' T) = f '' T
  rw [image_image]
  exact image_congr fun x hx => congrArg f (hd.inj (hu (d x)) (ht hx) (he (d x)))

end EPPA.Tournament

end

noncomputable section

namespace EPPA

structure Wr (Q H : Type) where
  base : Q
  atRow : Q → H

namespace Wr
variable {Q H Z : Type}

theorem ext {g h : Wr Q H}
    (hb : g.base = h.base) (hr : g.atRow = h.atRow) : g = h := by
  cases g
  cases h
  cases hb
  cases hr
  rfl

def equiv (Q H : Type) : Wr Q H ≃ Q × (Q → H) where
  toFun g := (g.base,g.atRow)
  invFun x := ⟨x.1,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite Q] [Finite H] : Finite (Wr Q H) :=
  Finite.of_injective _ (equiv Q H).injective

theorem odd [Finite Q] [Finite H] (hq : Odd (Nat.card Q)) (hh : Odd (Nat.card H)) :
    Odd (Nat.card (Wr Q H)) := by
  rw [Nat.card_congr (equiv Q H),Nat.card_prod,Nat.card_fun]
  exact hq.mul hh.pow

variable [Group Q] [Group H]

instance : Group (Wr Q H) where
  mul g h := ⟨g.base*h.base,fun y => g.atRow y * h.atRow (y*g.base)⟩
  one := ⟨1,fun _ => 1⟩
  inv g := ⟨g.base⁻¹,fun y => (g.atRow (y*g.base⁻¹))⁻¹⟩
  mul_assoc g h k := by
    apply Wr.ext
    · exact mul_assoc g.base h.base k.base
    · funext y
      exact (mul_assoc (g.atRow y) (h.atRow (y*g.base)) (k.atRow (y*(g.base*h.base)))).trans
        (by rw [← mul_assoc y g.base h.base]; rfl)
  one_mul g := by
    apply Wr.ext
    · exact one_mul g.base
    · funext y
      change 1 * g.atRow (y*1) = g.atRow y
      simp
  mul_one g := by
    apply Wr.ext
    · exact mul_one g.base
    · funext y
      exact mul_one _
  inv_mul_cancel g := by
    apply Wr.ext
    · exact inv_mul_cancel _
    · funext y
      exact inv_mul_cancel _

@[simp] theorem base_mul (x y : Wr Q H) : (x*y).base = x.base*y.base := rfl
@[simp] theorem row_mul (x y : Wr Q H) (q : Q) :
    (x*y).atRow q = x.atRow q*y.atRow (q*x.base) := rfl
instance [MulAction H Z] : MulAction (Wr Q H) (Q → Z) where
  smul g v y := g.atRow y • v (y*g.base)
  one_smul v := by
    funext y
    change (1 : H) • v (y*1) = v y
    simp
  mul_smul g h v := by
    funext y
    change (g.atRow y * h.atRow (y*g.base)) • v (y*(g.base*h.base)) =
      g.atRow y • h.atRow (y*g.base) • v (y*g.base*h.base)
    rw [mul_smul,mul_assoc]

theorem act [MulAction H Z] (g : Wr Q H) (v : Q → Z) (y : Q) :
    (g • v) y = g.atRow y • v (y*g.base) := rfl

def shift (H : Type) [Group H] (q : Q) : Wr Q H := ⟨q,fun _ => 1⟩

theorem shift_act [MulAction H Z] (q : Q) (v : Q → Z) (y : Q) :
    (shift H q • v) y = v (y*q) := by rw [act]; exact one_smul _ _

theorem shift_mul (p q : Q) : shift H (p*q) = shift H p * shift H q := by
  apply Wr.ext
  · rfl
  · funext y
    exact (one_mul (1 : H)).symm

def loc (y : Q) (a : H) : Wr Q H := by
  classical
  exact ⟨1,fun z => if z = y then a else 1⟩

open Classical in
theorem loc_act [MulAction H Z] (y : Q) (a : H) (v : Q → Z) (z : Q) :
    (loc y a • v) z = if z = y then a • v z else v z := by
  rw [act]
  by_cases hz : z = y <;> simp [loc,hz]

end Wr
end EPPA

end

noncomputable section

open Set Filter Topology
namespace EPPA.Product

structure Index (I : Type) where
  n : ℕ
  gp : Group (Fin n)
  odd : Odd n
  letter : I → Fin n

namespace Index
variable {I : Type}
def carrier (d : Index I) := Fin d.n
instance instGroup (d : Index I) : Group d.carrier := d.gp
instance instTop (d : Index I) : TopologicalSpace d.carrier := ⊥
instance instDisc (d : Index I) : DiscreteTopology d.carrier := ⟨rfl⟩
instance instFinite (d : Index I) : Finite d.carrier := (inferInstance : Finite (Fin d.n))
theorem oddC (d : Index I) : Odd (Nat.card d.carrier) := by
  let e : d.carrier ≃ Fin d.n := Equiv.refl _
  rw [Nat.card_congr e,Nat.card_fin]
  exact d.odd

end Index

abbrev Point (I : Type) := (d : Index I) → d.carrier
variable {I : Type}

def gen (i : I) : Point I := fun d => d.letter i

def step (x : Point I) (i : I) : Point I := x * gen i

def slot (s : Finset (Index I)) := (d : s) → d.val.carrier
instance slotG (s : Finset (Index I)) : Group (slot s) :=
  (inferInstance : Group ((d : s) → d.val.carrier))
instance slotF (s : Finset (Index I)) : Finite (slot s) :=
  (inferInstance : Finite ((d : s) → d.val.carrier))

def proj (s : Finset (Index I)) (x : Point I) : slot s := fun d => x d

theorem proj_lc (s : Finset (Index I)) : IsLocallyConstant (proj s) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have he (d : s) : ∀ᶠ y in 𝓝 x, y d.val = x d.val :=
    ((IsLocallyConstant.iff_continuous (fun y : Point I => y d.val)).mpr
      (continuous_apply _)).eventually_eq x
  filter_upwards [eventually_all.mpr he] with y hy
  exact funext hy

theorem proj_step (s : Finset (Index I)) (x : Point I) (i : I) :
    proj s (step x i) = proj s x * proj s (gen i) := rfl

theorem odd_slot (s : Finset (Index I)) : Odd (Nat.card (slot s)) := by
  unfold slot
  rw [Nat.card_pi]
  exact Finset.prod_induction _ Odd (fun _ _ => Odd.mul) (by decide)
    (fun d _ => d.val.oddC)

theorem proj_onto (s : Finset (Index I)) : Function.Surjective (proj s) := by
  classical
  intro y
  let x : Point I := fun d => if h : d ∈ s then y ⟨d,h⟩ else 1
  refine ⟨x,funext (fun d => ?_)⟩
  exact dif_pos d.2

theorem factors {A : Type} {f : Point I → A} (hf : IsLocallyConstant f) :
    ∃ (s : Finset (Index I)) (g : slot s → A), ∀ x, f x = g (proj s x) := by
  classical
  let U : Index I → Set (Point I × Point I) := fun d => {z | z.1 d ≠ z.2 d}
  have ho (d) : IsOpen (U d) :=
    isOpen_ne_fun ((continuous_apply d).comp continuous_fst)
      ((continuous_apply d).comp continuous_snd)
  have hk : IsCompact {z : Point I × Point I | f z.1 ≠ f z.2} :=
    (lc_ne_set (hf.comp_continuous continuous_fst) (hf.comp_continuous continuous_snd)).isClosed.isCompact
  have hs : {z : Point I × Point I | f z.1 ≠ f z.2} ⊆ ⋃ d, U d := by
    intro z hz
    by_contra hn
    exact hz (congrArg f (funext (fun d => by_contra fun he =>
      hn (mem_iUnion.mpr ⟨d,he⟩))))
  obtain ⟨s,hs'⟩ := hk.elim_finite_subcover U ho hs
  choose r hr using proj_onto s
  refine ⟨s,fun y => f (r y),?_⟩
  intro x
  by_contra hn
  obtain ⟨d,hd,he⟩ := mem_iUnion₂.mp (hs' (show (x,r (proj s x)) ∈ _ from hn))
  exact he (congrFun (hr (proj s x)).symm ⟨d,hd⟩)

theorem represented {H : Type} [Group H] [Finite H] (hh : Odd (Nat.card H))
    (s : I → H) : ∃ g : Point I → H, IsLocallyConstant g ∧
      ∀ x i, g (step x i) = g x * s i := by
  let := Fintype.ofFinite H
  let e := (Fintype.equivFin H).symm
  let d : Index I := ⟨Fintype.card H,e.group,by simpa [Nat.card_eq_fintype_card] using hh,
    fun i => e.symm (s i)⟩
  let h : d.carrier ≃* H := e.mulEquiv
  have hl := (IsLocallyConstant.iff_continuous (fun x : Point I => x d)).mpr
    (continuous_apply d)
  refine ⟨_,lc_eval hl h,?_⟩
  intro x i
  change h (x d * gen i d) = h (x d) * s i
  rw [map_mul]
  exact congrArg (h (x d) * ·) (e.apply_symm_apply _)

variable [Finite I] [TopologicalSpace I] [DiscreteTopology I]

def base (I : Type) [Finite I] [TopologicalSpace I] [DiscreteTopology I] : Graph where
  V := Point I
  E := Point I × I
  s := Prod.fst
  t := fun z => step z.1 z.2
  cs := continuous_fst
  ct := by
    apply continuous_pi
    intro d
    have hc := (IsLocallyConstant.iff_continuous (fun x : Point I => x d)).mpr (continuous_apply d)
    exact ((hc.comp_continuous continuous_fst).comp₂
      ((IsLocallyConstant.of_discrete id).comp_continuous continuous_snd)
      (fun y i => y * gen i d)).continuous

theorem base_potential (I : Type) [Finite I] [TopologicalSpace I] [DiscreteTopology I] :
    (base I).OddPot := by
  intro H _ _ hh a ha
  let b : Point I → I → H := fun x i => a (x,i)
  have hb : IsLocallyConstant b := lc_pi (fun i =>
    ha.comp_continuous (continuous_id.prodMk continuous_const))
  obtain ⟨s,f,hf⟩ := factors hb
  let α : I → Wr (slot s) H := fun i => ⟨proj s (gen i),fun q => (f q i)⁻¹⟩
  obtain ⟨g,hg,hg'⟩ := represented (Wr.odd (odd_slot s) hh) α
  let B := fun (q : slot s) (v : Wr (slot s) H) =>
    (v.atRow (q*v.base⁻¹))⁻¹
  refine ⟨_,(proj_lc s).comp₂ hg B,?_⟩
  rintro ⟨x,i⟩
  change B (proj s (step x i)) (g (step x i)) = b x i * B (proj s x) (g x)
  rw [hf,proj_step,hg']
  dsimp only [B]
  rw [Wr.base_mul,Wr.row_mul]
  dsimp only [α]
  rw [mul_inv_rev,mul_inv_rev,← mul_assoc,mul_inv_cancel_right,inv_mul_cancel_right,inv_inv]

end EPPA.Product

end

noncomputable section
open Set Filter Topology
namespace EPPA.Graph.Part
variable {G T : Graph} {D U R : G.Part} {u : G.Map T} {A : Type}

def Same (D : G.Part) (x y : G.V) : Prop :=
  ∀ f : G.V → Prop, IsLocallyConstant f → D.Flat f → f x = f y

variable {x y z : G.V}

theorem Same.refl (D : G.Part) (x : G.V) : D.Same x x := fun _ _ _ => rfl
theorem Same.symm (h : D.Same x y) : D.Same y x :=
  fun f hf hg => (h f hf hg).symm
theorem Same.trans (h : D.Same x y) (h' : D.Same y z) : D.Same x z :=
  fun f hf hg => (h f hf hg).trans (h' f hf hg)
theorem same_edge {a : G.E} (ha : a ∈ D.e) : D.Same (G.s a) (G.t a) :=
  fun _ _ h => h a ha
theorem same_closed (D : G.Part) : IsClosed {z : G.V × G.V | D.Same z.1 z.2} := by
  unfold Same
  simp only [Set.ofPred_forall]
  exact isClosed_iInter (fun f => isClosed_iInter (fun hf => isClosed_iInter (fun _ =>
    (lc_eq_set (hf.comp_continuous continuous_fst) (hf.comp_continuous continuous_snd)).isClosed)))

theorem same_closed_at (D : G.Part) (x : G.V) : IsClosed {y | D.Same x y} :=
  (D.same_closed).preimage (continuous_const.prodMk continuous_id)

def comp (D : G.Part) (x : G.V) := D.restrict {y | D.Same x y} (D.same_closed_at x)

theorem comp_le (D : G.Part) (x : G.V) : D.comp x ≤ D := D.restrict_le _ _
theorem mem_comp (hx : x ∈ D.v) : x ∈ (D.comp x).v := ⟨hx,.refl _ _⟩
theorem comp_e {a : G.E} (ha : a ∈ D.e) (h : D.Same x (G.s a)) :
    a ∈ (D.comp x).e := ⟨ha,h,h.trans (same_edge ha)⟩

theorem separate {B : Set (G.V × G.V)} (hB : IsCompact B)
    (h : ∀ z ∈ B, ¬D.Same z.1 z.2) :
    ∃ (n : ℕ) (f : G.V → Fin n), IsLocallyConstant f ∧ D.Flat f ∧
       ∀ z ∈ B, f z.1 ≠ f z.2 := by
  classical
  let I := {f : G.V → Prop // IsLocallyConstant f ∧ D.Flat f}
  let U : I → Set (G.V × G.V) := fun f => {z | f.1 z.1 ≠ f.1 z.2}
  have ho (f : I) : IsOpen (U f) :=
    (lc_ne_set (f.2.1.comp_continuous continuous_fst)
               (f.2.1.comp_continuous continuous_snd)).isOpen
  have hcover : B ⊆ ⋃ f, U f := by
    intro z hz
    by_contra hn
    apply h z hz
    intro f hf hg
    by_contra hne
    exact hn (mem_iUnion.mpr ⟨⟨f,hf,hg⟩,hne⟩)
  obtain ⟨s,hs⟩ := hB.elim_finite_subcover U ho hcover
  let w : G.V → s → Prop := fun x i => i.1.1 x
  let e := Fintype.equivFin (s → Prop)
  have hw : IsLocallyConstant w := lc_pi (fun i => i.1.2.1)
  refine ⟨_,_,lc_eval hw e,?_,?_⟩
  · exact fun a ha => congrArg e (funext (fun i => i.1.2.2 _ ha))
  · intro z hz he
    obtain ⟨i,hi,hne⟩ := mem_iUnion₂.mp (hs hz)
    exact hne (congrFun (e.injective he) ⟨i,hi⟩)

theorem separate_sets {K B : Set G.V} (hk : IsCompact K) (hb : IsCompact B)
    (h : ∀ x ∈ K, ∀ y ∈ B, ¬ D.Same x y) :
    ∃ U : Set G.V, IsClopen U ∧ D.Flat (· ∈ U) ∧ K ⊆ U ∧ ∀ y ∈ B, y ∉ U := by
  obtain ⟨n,f,hf,hg,hh⟩ := separate (D := D) (hk.prod hb) (fun z hz => h _ hz.1 _ hz.2)
  refine ⟨_,lc_clopen (lc_eval hf (· ∈ f '' K)),hg.comp (· ∈ f '' K),
    fun x hx => ⟨x,hx,rfl⟩,?_⟩
  rintro y hy ⟨x,hx,he⟩
  exact hh (x,y) ⟨hx,hy⟩ he

theorem comp_conn (D : G.Part) (x : G.V) : (D.comp x).Conn := by
  classical
  intro f hf hg y hy z hz
  let B := D.e ∩ {a | f (G.s a) ≠ f (G.t a)}
  have hb : IsCompact B := D.ke.inter_right
    (lc_ne_set (hf.comp_continuous G.cs) (hf.comp_continuous G.ct)).isClosed
  have hn : ∀ a ∈ B, ¬ D.Same x (G.s a) :=
    fun a ha h => ha.2 (hg a (comp_e ha.1 h))
  obtain ⟨U,hu,hs,hx,hm⟩ := separate_sets (D := D) (isCompact_singleton (x := x))
    (hb.image G.cs) (by
      rintro _ (rfl : _ = x) _ ⟨a,ha,rfl⟩
      exact hn a ha)
  let g := fun w => if w ∈ U then f w else False
  have hgl : IsLocallyConstant g := lc_ite hu hf (lc_const _)
  have hgf : D.Flat g := by
    intro a ha
    have heu := hs a ha
    dsimp only [g]
    by_cases hU : G.s a ∈ U
    · have hfa : f (G.s a) = f (G.t a) := by
        by_contra hne
        exact hm _ ⟨a,⟨ha,hne⟩,rfl⟩ hU
      rw [if_pos hU,if_pos (Eq.mp heu hU),hfa]
    · rw [if_neg hU,if_neg (fun ht => hU (Eq.mpr heu ht))]
  have h1 : D.Same x y := hy.2
  have h2 : D.Same x z := hz.2
  have hyu : y ∈ U := Eq.mp (h1 _ (lc_pred hu) hs) (hx rfl)
  have hzu : z ∈ U := Eq.mp (h2 _ (lc_pred hu) hs) (hx rfl)
  simpa only [g,if_pos hyu,if_pos hzu] using (h1.symm.trans h2) _ hgl hgf

end EPPA.Graph.Part

end

noncomputable section
open Set Filter Topology
namespace EPPA.Graph.Part
variable {G T : Graph} {D U R : G.Part} {u : G.Map T} {A : Type}

def _root_.OMA.P_eppa_finite_tournaments.EPPA.Graph.sq (G : Graph) : Graph where
  V := G.V × G.V
  E := G.E × G.E
  s z := (G.s z.1,G.s z.2)
  t z := (G.t z.1,G.t z.2)
  cs := (G.cs.comp continuous_fst).prodMk (G.cs.comp continuous_snd)
  ct := (G.ct.comp continuous_fst).prodMk (G.ct.comp continuous_snd)

def mates {X Y : Type} (s : Set X) (p : X → Y) : Set (X × X) :=
  {z | z.1 ∈ s ∧ z.2 ∈ s ∧ p z.1 = p z.2 ∧ z.1 ≠ z.2}

theorem mates_closed {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {s : Set X} (hs : IsClosed s) {p : X → Y} (hp : Continuous p)
    {l : X → B} (hl : IsLocallyConstant l)
    (h : ∀ x ∈ s, ∀ y ∈ s, p x = p y → l x = l y → x = y) : IsClosed (mates s p) := by
  have hc := (hs.prod hs).inter
    ((isClosed_eq (hp.comp continuous_fst) (hp.comp continuous_snd)).inter
      (lc_ne_set (hl.comp_continuous continuous_fst) (hl.comp_continuous continuous_snd)).isClosed)
  convert hc using 1
  ext z
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨⟨a,b⟩,c,fun e => d (h _ a _ b c e)⟩,
    fun ⟨⟨a,b⟩,c,d⟩ => ⟨a,b,c,fun e => d (congrArg l e)⟩⟩

theorem mates_mono {X Y : Type} {s t : Set X} {p : X → Y}
    (h : s ⊆ t) : mates s p ⊆ mates t p :=
  fun _ hz => ⟨h hz.1,h hz.2.1,hz.2.2⟩

structure Equipped (D : G.Part) (u : G.Map T) : Prop where
  inc : D.Inc u
  lbl : ∃ l : G.V → ℕ, IsLocallyConstant l ∧
      ∀ x ∈ D.v, ∀ y ∈ D.v, u.p x = u.p y → l x = l y → x = y

theorem Equipped.mono (h : D.Equipped u) (hle : R ≤ D) : R.Equipped u := by
  obtain ⟨l,hl,hi⟩ := h.lbl
  exact ⟨h.inc.mono hle, l,hl,fun x hx y hy => hi x (hle.1 hx) y (hle.1 hy)⟩

theorem Equipped.edges (h : D.Equipped u) :
    ∃ l : G.E → ℕ, IsLocallyConstant l ∧
      ∀ a ∈ D.e, ∀ b ∈ D.e, u.q a = u.q b → l a = l b → a = b := by
  obtain ⟨l,hl,hi⟩ := h.lbl
  exact ⟨_,hl.comp_continuous G.cs,fun a ha b hb he he' =>
    h.inc.1 a ha b hb he (hi _ (D.src ha) _ (D.src hb)
      (by rw [u.src,u.src,he]) he')⟩

theorem Equipped.bound (h : D.Equipped u) : ∃ m, D.Bound u m := by
  obtain ⟨l,hl,hi⟩ := h.lbl
  refine ⟨(range l).ncard,fun x => ?_⟩
  have hm : MapsTo l (D.fiber (T := T) u.p x) (range l) := fun a _ => mem_range_self a
  have hin : InjOn l (D.fiber (T := T) u.p x) :=
    fun a ha b hb => hi a ha.1 b hb.1 (ha.2.trans hb.2.symm)
  exact ⟨Set.Finite.of_injOn hm hin hl.range_finite,
    ncard_le_ncard_of_injOn l (fun a ha => hm ha) hin hl.range_finite⟩

theorem Equipped.cv (h : D.Equipped u) : IsClosed (mates D.v u.p) := by
  obtain ⟨l,hl,hi⟩ := h.lbl
  exact mates_closed D.cv u.cp hl hi
theorem Equipped.ce (h : D.Equipped u) : IsClosed (mates D.e u.q) := by
  obtain ⟨l,hl,hi⟩ := h.edges
  exact mates_closed D.ce u.cq hl hi

def pair (h : D.Equipped u) : G.sq.Part where
  v := mates D.v u.p
  e := mates D.e u.q
  cv := h.cv
  ce := h.ce
  src := by
    rintro ⟨a,b⟩ ⟨ha,hb,he,hn⟩
    change u.q a = u.q b at he
    exact ⟨D.src ha,D.src hb,(u.src a).trans ((congrArg T.s he).trans (u.src b).symm),
      fun e => hn (h.inc.1 a ha b hb he e)⟩
  tgt := by
    rintro ⟨a,b⟩ ⟨ha,hb,he,hn⟩
    change u.q a = u.q b at he
    exact ⟨D.tgt ha,D.tgt hb,(u.tgt a).trans ((congrArg T.t he).trans (u.tgt b).symm),
      fun e => hn (h.inc.2 a ha b hb he e)⟩

def PairOK (D : G.Part) (u : G.Map T) : Prop := ∀ R : G.sq.Part,
  R.v ⊆ mates D.v u.p → R.e ⊆ mates D.e u.q → R.Conn →
    ∀ x ∈ R.v, ∀ y ∈ R.v, u.p x.1 = u.p y.1 → x = y

theorem PairOK.mono (h : D.PairOK u) (hle : R ≤ D) : R.PairOK u :=
  fun A hv he => h A (hv.trans (mates_mono hle.1)) (he.trans (mates_mono hle.2))

def Bad (D : G.Part) (u : G.Map T) := D.Conn ∧ (mates D.v u.p).Nonempty

structure MinimalBad (D : G.Part) (u : G.Map T) : Prop where
  eqp : D.Equipped u
  conn : D.Conn
  pair : (mates D.v u.p).Nonempty
  minimal : ∀ R : G.Part, R ≤ D → R.Bad u → D ≤ R

theorem MinimalBad.inj (h : D.MinimalBad u) (hle : R ≤ D) (hc : R.Conn)
    (hn : ¬D ≤ R) : InjOn u.p R.v := by
  intro x hx y hy he
  by_contra hne
  exact hn (h.minimal R hle ⟨hc,⟨(x,y),hx,hy,he,hne⟩⟩)

theorem MinimalBad.cut_color (h : D.MinimalBad u) (hle : R ≤ D) (hn : ¬D ≤ R) :
    ∃ (n : ℕ) (f : G.V → Fin n), R.Sep u f := by
  have hno : ∀ z ∈ mates R.v u.p, ¬ R.Same z.1 z.2 := by
    rintro ⟨x,y⟩ ⟨hx,hy,he,hne⟩ hs
    have hh := (R.comp_le x).trans hle
    exact hne (h.inj hh (R.comp_conn x) (fun e => hn (e.trans (R.comp_le x)))
      (mem_comp hx) ⟨hy,hs⟩ he)
  obtain ⟨n,f,hf,hflat,hsep⟩ := separate (h.eqp.mono hle).cv.isCompact hno
  refine ⟨n,f,hf,hflat,?_⟩
  intro x hx y hy he hef
  by_contra hne
  exact hsep (x,y) ⟨hx,hy,he,hne⟩ hef

end EPPA.Graph.Part

end

noncomputable section

open Set EPPA.Product EPPA.Graph.Part
namespace EPPA.Tournament
variable {A : Type} [Finite A] {r : A → A → Prop}

scoped instance setTopology : TopologicalSpace (Set A) := ⊥
scoped instance setDisc : DiscreteTopology (Set A) := ⟨rfl⟩

def liftG (r : A → A → Prop) : Graph where
  V := Point (Req r) × Set A
  E := (Point (Req r) × Req r) × Set A
  s a := (a.1.1,a.2)
  t a := (step a.1.1 a.1.2,a.1.2.perm '' a.2)
  cs := (continuous_fst.comp continuous_fst).prodMk continuous_snd
  ct := by
    refine ((base (Req r)).ct.comp continuous_fst).prodMk ?_
    have hc : Continuous (fun p : Req r × Set A => p.1.perm '' p.2) :=
      continuous_of_discreteTopology
    exact hc.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)

def down (r : A → A → Prop) : (liftG r).Map (base (Req r)) :=
  ⟨Prod.fst,Prod.fst,continuous_fst,continuous_fst,fun _ => rfl,fun _ => rfl⟩

def layer (r : A → A → Prop) (k : ℕ) : (liftG r).Part where
  v := {z | z.2.ncard = k}
  e := {a | a.2.ncard = k ∧ a.2 ⊆ a.1.2.dom}
  cv := (isClosed_discrete {s : Set A | s.ncard = k}).preimage continuous_snd
  ce := (isClosed_discrete {p : Req r × Set A | p.2.ncard = k ∧ p.2 ⊆ p.1.dom}).preimage
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  src h := h.1
  tgt := by
    rintro ⟨⟨x,p⟩,s⟩ ⟨hk,_⟩
    exact (p.perm.injective.injOn.ncard_image).trans hk

theorem label_lc : IsLocallyConstant (fun z : (liftG r).V => z.2) :=
  (IsLocallyConstant.of_discrete id).comp_continuous continuous_snd

theorem layer_equipped (r : A → A → Prop) (k : ℕ) : (layer r k).Equipped (down r) := by
  obtain ⟨l,hl⟩ := Countable.exists_injective_nat (Set A)
  refine ⟨⟨?_,?_⟩,_,lc_eval label_lc l,fun _ _ _ _ e he => Prod.ext e (hl he)⟩
  · intro a _ b _ e he
    exact Prod.ext e (congrArg (fun z : (liftG r).V => z.2) he)
  · rintro ⟨⟨x,p⟩,s⟩ _ ⟨⟨y,q⟩,t⟩ _ e he
    change (x,p) = (y,q) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact Prod.ext rfl (p.perm.injective.image_injective (congrArg Prod.snd he))

def pairDown (r : A → A → Prop) : (liftG r).sq.Map (base (Req r)) :=
  ⟨fun z => z.1.1,fun a => a.1.1,(down r).cp.comp continuous_fst,
    (down r).cq.comp continuous_fst,fun _ => rfl,fun _ => rfl⟩

def unionL (z : (liftG r).sq.V) : Set A := z.1.2 ∪ z.2.2

theorem pair_lc {X : Type} (f : Set A → Set A → X) :
    IsLocallyConstant (fun z : (liftG r).sq.V => f z.1.2 z.2.2) :=
  ((label_lc (r := r)).comp_continuous continuous_fst).comp₂
    ((label_lc (r := r)).comp_continuous continuous_snd) f

theorem union_lc : IsLocallyConstant (unionL (r := r)) := pair_lc (· ∪ ·)

def unionV (z : (liftG r).sq.V) : (liftG r).V := (z.1.1,unionL z)

theorem unionV_cont : Continuous (unionV (r := r)) :=
  (pairDown r).cp.prodMk union_lc.continuous

def unionE (a : (liftG r).sq.E) : (liftG r).E := (a.1.1,a.1.2 ∪ a.2.2)

end EPPA.Tournament

end

noncomputable section

open Set EPPA.Product EPPA.Graph.Part
namespace EPPA.Tournament
variable {A : Type} [Finite A] {r : A → A → Prop} {k : ℕ}
  {R : (liftG r).sq.Part}

def GoodLayer (r : A → A → Prop) (k : ℕ) :=
  ∃ (n : ℕ) (c : (liftG r).V → Fin n), (layer r k).Sep (down r) c

theorem larger {z : (liftG r).sq.V} (h : z ∈ mates (layer r k).v (down r).p) :
    k < (unionL z).ncard := by
  have hs : z.1.2.ncard = k := h.1
  have ht : z.2.2.ncard = k := h.2.1
  rw [← hs]
  refine ncard_lt_ncard ?_
  refine ⟨subset_union_left,fun hle => ?_⟩
  have hts : z.2.2 ⊆ z.1.2 := Subset.trans subset_union_right hle
  exact h.2.2.2 (Prod.ext h.2.2.1 (eq_of_subset_of_ncard_le hts
    (by rw [hs,ht])).symm)

theorem pair_step {a : (liftG r).sq.E} (h : a ∈ mates (layer r k).e (down r).q) :
    unionL ((liftG r).sq.s a) ⊆ a.1.1.2.dom ∧
    unionL ((liftG r).sq.t a) = a.1.1.2.perm '' unionL ((liftG r).sq.s a) ∧
    ((liftG r).sq.t a).2.2 = a.1.1.2.perm '' ((liftG r).sq.s a).2.2 := by
  rcases a with ⟨⟨⟨x,p⟩,s⟩,⟨⟨y,q⟩,t⟩⟩
  have he : (x,p) = (y,q) := h.2.2.1
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact ⟨union_subset h.1.2 h.2.1.2,(image_union (f := p.perm) (s := s) (t := t)).symm,rfl⟩

theorem union_unique (ih : ∀ l, k < l → l ≤ Nat.card A → GoodLayer r l)
    (hv : R.v ⊆ mates (layer r k).v (down r).p)
    (he : R.e ⊆ mates (layer r k).e (down r).q) (hc : R.Conn)
    {x y} (hx : x ∈ R.v) (hy : y ∈ R.v) (hp : x.1.1 = y.1.1) :
    unionL x = unionL y := by
  let l := (unionL x).ncard
  have hn : R.Flat (fun z => (unionL z).ncard) := by
    intro a ha
    dsimp only
    rw [(pair_step (he ha)).2.1,a.1.1.2.perm.injective.injOn.ncard_image]
  have hall (z) (hz : z ∈ R.v) : (unionL z).ncard = l :=
    hc.eq (lc_eval union_lc Set.ncard) hn hz hx
  obtain ⟨n,c,cl,cf,ci⟩ := ih l (larger (hv hx)) (ncard_le_card _)
  have hflat : R.Flat (c ∘ unionV) := by
    intro a ha
    obtain ⟨hs,ht,_⟩ := pair_step (he ha)
    have hm : unionE a ∈ (layer r l).e := ⟨hall _ (R.src ha),hs⟩
    have ht' : unionV ((liftG r).sq.t a) = (liftG r).t (unionE a) := Prod.ext rfl ht
    exact (cf _ hm).trans (congrArg c ht'.symm)
  have hxy := hc.eq (cl.comp_continuous unionV_cont) hflat hx hy
  have hu := ci (unionV x) (hall _ hx) (unionV y) (hall _ hy) hp hxy
  exact congrArg Prod.snd hu

end EPPA.Tournament

end

noncomputable section
open Set Filter Topology
namespace EPPA.Graph.Part
variable {G T : Graph} {D U R : G.Part} {u : G.Map T} {A : Type}

section Chain
variable {ι : Type} [Nonempty ι] (a : ι → G.Part)

def meet : G.Part where
  v := ⋂ i, (a i).v
  e := ⋂ i, (a i).e
  cv := isClosed_iInter fun i => (a i).cv
  ce := isClosed_iInter fun i => (a i).ce
  src h := mem_iInter.mpr fun i => (a i).src (mem_iInter.mp h i)
  tgt h := mem_iInter.mpr fun i => (a i).tgt (mem_iInter.mp h i)

omit [Nonempty ι] in
theorem meet_le (i : ι) : meet a ≤ a i :=
  ⟨iInter_subset _ i,iInter_subset _ i⟩

theorem meet_conn (hd : Directed (· ≥ ·) a) (hc : ∀ i, (a i).Conn) :
    (meet a).Conn := by
  intro f hf hflat x hx y hy
  let B := {e | f (G.s e) ≠ f (G.t e)}
  have hk : IsCompact B :=
    (lc_ne_set (hf.comp_continuous G.cs) (hf.comp_continuous G.ct)).isClosed.isCompact
  have hs : B ⊆ ⋃ i, (a i).eᶜ := by
    intro e he
    by_contra hn
    apply he
    apply hflat
    apply mem_iInter.mpr
    intro i
    by_contra h
    exact hn (mem_iUnion.mpr ⟨i,h⟩)
  have hu : Directed (· ⊆ ·) (fun i => (a i).eᶜ) := by
    intro i j
    obtain ⟨k,hki,hkj⟩ := hd i j
    exact ⟨k,compl_subset_compl.mpr hki.2,compl_subset_compl.mpr hkj.2⟩
  obtain ⟨i,hi⟩ := hk.elim_directed_cover _ (fun i => (a i).ce.isOpen_compl) hs hu
  exact hc i f hf (fun e he => by_contra fun hn => hi hn he)
    x ((meet_le a i).1 hx) y ((meet_le a i).1 hy)

theorem meet_bad (hd : Directed (· ≥ ·) a)
    (he : ∀ i, (a i).Equipped u) (hc : ∀ i, (a i).Bad u) : (meet a).Bad u := by
  refine ⟨meet_conn a hd fun i => (hc i).1,?_⟩
  have hu : Directed (· ⊇ ·) (fun i => mates (a i).v u.p) := by
    intro i j
    obtain ⟨k,hki,hkj⟩ := hd i j
    exact ⟨k,mates_mono hki.1,mates_mono hkj.1⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      _ hu (fun i => (hc i).2) (fun i => (he i).cv.isCompact) (fun i => (he i).cv)
  have hz' := mem_iInter.mp hz
  exact ⟨z,mem_iInter.mpr (fun i => (hz' i).1),mem_iInter.mpr (fun i => (hz' i).2.1),
    (hz' (Classical.arbitrary ι)).2.2⟩

end Chain

theorem minimal_of_bad (h : D.Equipped u) (hbad : D.Bad u) :
    ∃ R : G.Part, R ≤ D ∧ R.MinimalBad u := by
  classical
  let A : Set G.Part := {R | R ≤ D ∧ R.Bad u}
  have step : ∀ c ⊆ A, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ b ∈ A, ∀ z ∈ c, b ≤ z := by
    intro c hs hc y hy
    let a : c → G.Part := fun i => i.val
    let : Nonempty c := ⟨⟨y,hy⟩⟩
    have hd : Directed (· ≥ ·) a := by
      intro i j
      rcases hc.total i.2 j.2 with hij|hji
      · exact ⟨j,hij,le_rfl⟩
      · exact ⟨i,le_rfl,hji⟩
    have hx (i : c) : a i ≤ D ∧ (a i).Bad u := hs i.2
    exact ⟨meet a, ⟨(meet_le a ⟨y,hy⟩).trans (hx ⟨y,hy⟩).1,
      meet_bad a hd (fun i => h.mono (hx i).1) (fun i => (hx i).2)⟩,
      fun z hz => meet_le a ⟨z,hz⟩⟩
  obtain ⟨R,hR,hr⟩ := @zorn_le_nonempty₀ (G.Part)ᵒᵈ _ A step D ⟨le_rfl,hbad⟩
  have hA : R ∈ A := hr.1
  refine ⟨R,hA.1,h.mono hA.1,hA.2.1,hA.2.2,?_⟩
  intro S hs hb
  exact hr.2 ⟨hs.trans hA.1,hb⟩ hs

theorem sep_or_minimal (h : D.Equipped u) :
    (∃ (n : ℕ) (f : G.V → Fin n), D.Sep u f) ∨ (∃ R : G.Part, R ≤ D ∧ R.MinimalBad u) := by
  by_cases hh : ∃ z ∈ mates D.v u.p, D.Same z.1 z.2
  · obtain ⟨⟨x,y⟩,⟨hx,hy,he,hne⟩,hs⟩ := hh
    obtain ⟨R,hle,hR⟩ := minimal_of_bad (h.mono (D.comp_le x))
      ⟨D.comp_conn x,⟨(x,y),mem_comp hx,⟨hy,hs⟩,he,hne⟩⟩
    exact Or.inr ⟨R,hle.trans (D.comp_le x),hR⟩
  · push Not at hh
    obtain ⟨n,f,hf,hflat,hsep⟩ := separate h.cv.isCompact hh
    left
    refine ⟨n,f,hf,hflat,?_⟩
    intro x hx y hy he hef
    by_contra hne
    exact hsep (x,y) ⟨hx,hy,he,hne⟩ hef

end EPPA.Graph.Part

end

noncomputable section
open Set Filter Topology
namespace EPPA.Graph.Part
variable {G T : Graph} {D U R : G.Part} {u : G.Map T} {A : Type}

abbrev Tri := ZMod 3
theorem oddTri : Odd (Nat.card Tri) := by
  rw [Nat.card_eq_fintype_card,ZMod.card]
  decide

theorem pot_eq (hT : T.OddPot) (hc : D.Conn) {f : G.V → Tri}
    (hf : IsLocallyConstant f)
    (hs : ∀ a ∈ D.e, ∀ b ∈ D.e, u.q a = u.q b →
      f (G.t a) - f (G.s a) = f (G.t b) - f (G.s b))
    {x y : G.V} (hx : x ∈ D.v) (hy : y ∈ D.v) (he : u.p x = u.p y) : f x = f y := by
  obtain ⟨a,ha,heq⟩ := descendLC D.ke u.cq
    ((hf.comp_continuous G.ct).comp₂ (hf.comp_continuous G.cs) (· - ·)) hs
  obtain ⟨v,hv,hve⟩ := hT.add _ oddTri a ha
  let g := fun x => f x - v (u.p x)
  have hg : IsLocallyConstant g := hf.comp₂ (hv.comp_continuous u.cp) (· - ·)
  have hfl : D.Flat g := by
    intro e h
    have h' : a (u.q e) = f (G.t e) - f (G.s e) := heq e h
    dsimp [g]
    rw [u.tgt,u.src,hve,h']
    abel
  have h := hc.eq hg hfl hx hy
  dsimp [g] at h
  rw [he] at h
  exact sub_left_inj.mp h

theorem MinimalBad.double (h : D.MinimalBad u) (hT : T.OddPot)
    {a : G.E} (ha : a ∈ D.e) : ∃ b ∈ D.e, u.q b = u.q a ∧ b ≠ a := by
  classical
  by_contra hn
  let J := (Prod.fst '' mates D.e u.q)ᶜ
  have hj : IsOpen J :=
    (h.eqp.ce.isCompact.image continuous_fst).isClosed.isOpen_compl
  have haj : a ∈ J := by
    rintro ⟨⟨a',b⟩,⟨_,hb,he,hne⟩,he'⟩
    change a' = a at he'
    subst a'
    exact hn ⟨b,hb,he.symm,Ne.symm hne⟩
  have hlt : ¬D ≤ D.cut J hj := fun hh => (hh.2 ha).2 haj
  obtain ⟨_,c,hc⟩ := h.cut_color (D.cut_le J hj) hlt
  obtain ⟨⟨x,y⟩,hx,hy,he,hne⟩ := h.pair
  have hxy : c x ≠ c y := fun e => hne (hc.2.2 _ hx _ hy he e)
  let f := fun z => if c z = c x then (1:Tri) else 0
  have hf : IsLocallyConstant f := lc_eval hc.1 (fun k => if k = c x then 1 else 0)
  have hfl : (D.cut J hj).Flat f := hc.2.1.comp (fun k => if k = c x then 1 else 0)
  have hs : ∀ b ∈ D.e, ∀ d ∈ D.e, u.q b = u.q d →
      f (G.t b) - f (G.s b) = f (G.t d) - f (G.s d) := by
    intro b hb d hd hed
    by_cases eh : b = d
    · rw [eh]
    have hb' : b ∈ (D.cut J hj).e :=
      ⟨hb,fun hn => hn ⟨(b,d),⟨hb,hd,hed,eh⟩,rfl⟩⟩
    have hd' : d ∈ (D.cut J hj).e :=
      ⟨hd,fun hn => hn ⟨(d,b),⟨hd,hb,hed.symm,Ne.symm eh⟩,rfl⟩⟩
    rw [hfl _ hb',hfl _ hd',sub_self,sub_self]
  have hfxy : f x = f y := pot_eq (u := u) hT h.conn hf hs hx hy he
  simp [f,Ne.symm hxy] at hfxy

theorem MinimalBad.incident (h : D.MinimalBad u) (x : G.V) (hx : x ∈ D.v) :
    ∃ a ∈ D.e, G.s a = x ∨ G.t a = x := by
  classical
  by_contra hn
  obtain ⟨⟨y,z⟩,hy,hz,_,hne⟩ := h.pair
  obtain ⟨w,hw,hxw⟩ : ∃ w ∈ D.v, x ≠ w := by
    by_cases e : x = y
    · subst y; exact ⟨z,hz,hne⟩
    exact ⟨y,hy,e⟩
  let B := (G.s '' D.e) ∪ (G.t '' D.e) ∪ {w}
  have hB : IsClosed B := (((D.ke.image G.cs).union (D.ke.image G.ct)).union
    isCompact_singleton).isClosed
  have hn' : x ∈ Bᶜ := by
    rintro ((⟨a,ha,he⟩|⟨a,ha,he⟩)|hw)
    · exact hn ⟨a,ha,Or.inl he⟩
    · exact hn ⟨a,ha,Or.inr he⟩
    · exact hxw hw
  obtain ⟨U,hu,hxu,hsub⟩ := compact_exists_isClopen_in_isOpen hB.isOpen_compl hn'
  have hf : D.Flat (· ∈ U) := by
    intro a ha
    exact propext (iff_of_false (fun h => hsub h (Or.inl (Or.inl ⟨a,ha,rfl⟩)))
      (fun h => hsub h (Or.inl (Or.inr ⟨a,ha,rfl⟩))))
  exact hsub (Eq.mp (h.conn.eq (lc_pred hu) hf hx hw) hxu) (Or.inr rfl)

theorem MinimalBad.edge (h : D.MinimalBad u) : D.e.Nonempty := by
  obtain ⟨⟨x,_⟩,hx,_⟩ := h.pair
  obtain ⟨a,ha,_⟩ := h.incident _ hx
  exact ⟨a,ha⟩

end EPPA.Graph.Part

end

noncomputable section
open Set Filter Topology
namespace EPPA.Graph.Part
variable {G T : Graph} {D U R : G.Part} {u : G.Map T} {A : Type}

def join (D R : G.Part) : G.Part where
  v := D.v ∪ R.v
  e := D.e ∪ R.e
  cv := D.cv.union R.cv
  ce := D.ce.union R.ce
  src := fun he => Or.imp (fun h => D.src h) (fun h => R.src h) he
  tgt := fun he => Or.imp (fun h => D.tgt h) (fun h => R.tgt h) he

theorem join_le (hD : D ≤ R) (hU : U ≤ R) : D.join U ≤ R :=
  ⟨union_subset hD.1 hU.1, union_subset hD.2 hU.2⟩

theorem join_conn (hD : D.Conn) (hU : U.Conn) {x : G.V}
    (hx : x ∈ D.v) (hx' : x ∈ U.v) : (D.join U).Conn := by
  intro f hf hg y hy z hz
  have eq (v) (hv : v ∈ (D.join U).v) : f v = f x := by
    rcases hv with hv|hv
    · exact hD.eq hf (fun a ha => hg a (Or.inl ha)) hv hx
    · exact hU.eq hf (fun a ha => hg a (Or.inr ha)) hv hx'
  exact (eq y hy).trans (eq z hz).symm

theorem lift_eq {a b : G.E} (hi : D.Inc u) (ha : a ∈ D.e) (hb : b ∈ D.e)
    (he : u.q a = u.q b) (hp : InjOn u.p D.v) : a = b := by
  exact hi.1 _ ha _ hb he (hp (D.src ha) (D.src hb) (by rw [u.src,u.src,he]))

theorem MinimalBad.join_proper (h : D.MinimalBad u) (hT : T.OddPot)
    (hr : R ≤ D) (cr : R.Conn) (nr : ¬ D ≤ R)
    (hu : U ≤ D) (cu : U.Conn) (nu : ¬ D ≤ U)
    {x : G.V} (hx : x ∈ R.v) (hx' : x ∈ U.v) : ¬ D ≤ R.join U := by
  intro hc
  obtain ⟨a,ha,hax⟩ := h.incident x (hr.1 hx)
  obtain ⟨b,hb,he,hne⟩ := h.double hT ha
  have hr' := h.inj hr cr nr
  have hu' := h.inj hu cu nu
  have hxs (t : G.V) (ht : t ∈ R.v ∨ t ∈ U.v) (hp : u.p t = u.p x) : t = x :=
    ht.elim (fun h => hr' h hx hp) (fun h => hu' h hx' hp)
  apply hne
  rcases hax with hax|hax
  · apply h.eqp.inc.1 _ hb _ ha he
    rw [hax]
    apply hxs _ (hc.1 (D.src hb))
    rw [u.src, he, ← hax, u.src]
  · apply h.eqp.inc.2 _ hb _ ha he
    rw [hax]
    apply hxs _ (hc.1 (D.tgt hb))
    rw [u.tgt, he, ← hax,u.tgt]

theorem MinimalBad.vertex_double (h : D.MinimalBad u) (hT : T.OddPot)
    {x : G.V} (hx : x ∈ D.v) : ∃ y ∈ D.v, u.p y = u.p x ∧ y ≠ x := by
  obtain ⟨a,ha,hax⟩ := h.incident x hx
  obtain ⟨b,hb,he,hne⟩ := h.double hT ha
  rcases hax with rfl|rfl
  · exact ⟨_,D.src hb,by rw [u.src,u.src,he], fun e => hne (h.eqp.inc.1 _ hb _ ha he e)⟩
  · exact ⟨_,D.tgt hb,by rw [u.tgt,u.tgt,he], fun e => hne (h.eqp.inc.2 _ hb _ ha he e)⟩

theorem cut_meets (hc : D.Conn) (hr : R ≤ D) (rn : R.v.Nonempty)
    {J : Set G.E} (hj : IsOpen J) (hsub : ∀ a ∈ D.e, a ∈ J → a ∈ R.e)
    {y : G.V} (hy : y ∈ D.v) :
    ∃ z ∈ R.v, z ∈ ((D.cut J hj).comp y).v := by
  by_contra hn
  obtain ⟨W,hw,hf,hy',hmiss⟩ := separate_sets (D := D.cut J hj)
    (isCompact_singleton (x := y)) R.kv (by
      rintro _ (rfl : _ = y) z hz hs
      exact hn ⟨z,hz,hr.1 hz,hs⟩)
  have hfl : D.Flat (· ∈ W) := by
    intro a ha
    by_cases hh : a ∈ J
    · have ht := hsub a ha hh
      exact propext (iff_of_false (hmiss _ (R.src ht)) (hmiss _ (R.tgt ht)))
    · exact hf a ⟨ha,hh⟩
  obtain ⟨z,hz⟩ := rn
  exact hmiss z hz (Eq.mp (hc.eq (lc_pred hw) hfl hy (hr.1 hz)) (hy' rfl))

theorem MinimalBad.avoid (h : D.MinimalBad u) (hT : T.OddPot)
    (hr : R ≤ D) (cr : R.Conn) (nr : ¬D ≤ R)
    {J : Set G.E} (hj : IsOpen J) (hn : (D.e ∩ J).Nonempty) :
    ∃ a ∈ D.e, a ∈ J ∧ a ∉ R.e := by
  by_contra hno
  have hsub : ∀ a ∈ D.e, a ∈ J → a ∈ R.e :=
    fun a ha hj => by_contra fun hn => hno ⟨a,ha,hj,hn⟩
  obtain ⟨a,ha,haj⟩ := hn
  have hx := R.src (hsub a ha haj)
  obtain ⟨y,hy,he,hne⟩ := h.vertex_double hT (hr.1 hx)
  let U := (D.cut J hj).comp y
  have hu : U ≤ D := ((D.cut J hj).comp_le _).trans (D.cut_le J hj)
  have hnu : ¬D ≤ U := fun hle => ((D.cut J hj).comp_le y).2 (hle.2 ha) |>.2 <| haj
  have cu : U.Conn := (D.cut J hj).comp_conn _
  obtain ⟨z,hz,hz'⟩ := cut_meets h.conn hr ⟨_,hx⟩ hj hsub hy
  apply h.join_proper hT hr cr nr hu cu hnu hz hz'
  exact h.minimal _ (join_le hr hu)
    ⟨join_conn cr cu hz hz',⟨(y,G.s a),Or.inr (mem_comp (D := D.cut J hj) hy),Or.inl hx,he,hne⟩⟩

end EPPA.Graph.Part

end

noncomputable section
open Set Filter Topology
namespace EPPA.Graph.Part
variable {G T : Graph} {D U R : G.Part} {u : G.Map T} {A : Type}

theorem MinimalBad.avoid_base (h : D.MinimalBad u) (hT : T.OddPot)
    (hr : R ≤ D) (cr : R.Conn) (nr : ¬D ≤ R)
    {W : Set T.E} (hw : IsOpen W) (hn : ∃ a ∈ D.e, u.q a ∈ W) :
    ∃ a ∈ D.e, u.q a ∈ W ∧ u.q a ∉ u.q '' R.e := by
  classical
  by_contra hno
  have hcover (a : G.E) (ha : a ∈ D.e) (hw : u.q a ∈ W) : u.q a ∈ u.q '' R.e :=
    by_contra fun hn => hno ⟨a,ha,hw,hn⟩
  obtain ⟨a,ha,hw'⟩ := hn
  obtain ⟨b,hb,he⟩ := hcover a ha hw'
  obtain ⟨l,hl,hi⟩ := h.eqp.edges
  let B := {b' | l b' = l b}
  have hB : IsClopen B := hl.isClopen_fiber _
  let M := u.q '' (R.e ∩ Bᶜ)
  have hm : IsClosed M :=
    ((R.ke.inter_right hB.isOpen.isClosed_compl).image u.cq).isClosed
  have hbm : u.q b ∉ M := by
    rintro ⟨d,⟨hd,hd'⟩,ed⟩
    exact hd' (congrArg l (lift_eq (h.eqp.inc.mono hr) hd hb ed (h.inj hr cr nr)))
  let J := B ∩ u.q ⁻¹' (W ∩ Mᶜ)
  have hj : IsOpen J := hB.isOpen.inter ((hw.inter hm.isOpen_compl).preimage u.cq)
  have hbj : b ∈ J := ⟨rfl,he.symm ▸ hw',hbm⟩
  obtain ⟨x,hx,⟨hxb,hxw,hxm⟩,hxr⟩ := h.avoid hT hr cr nr hj ⟨b,hr.2 hb,hbj⟩
  obtain ⟨y,hy,hey⟩ := hcover x hx hxw
  have hyb : y ∈ B := by_contra fun hn => hxm ⟨y,⟨hy,hn⟩,hey⟩
  have hyx := hi y (hr.2 hy) x hx hey (Eq.trans hyb (Eq.symm hxb))
  exact hxr (hyx ▸ hy)

def left (A : G.sq.Part) : G.Part where
  v := Prod.fst '' A.v
  e := Prod.fst '' A.e
  cv := (A.kv.image (continuous_fst (X := G.V) (Y := G.V))).isClosed
  ce := (A.ke.image (continuous_fst (X := G.E) (Y := G.E))).isClosed
  src := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨G.sq.s a,A.src ha,rfl⟩
  tgt := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨G.sq.t a,A.tgt ha,rfl⟩

theorem left_conn {A : G.sq.Part} (hc : A.Conn) : (left (G := G) A).Conn := by
  intro f hf hg
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact hc.eq (hf.comp_continuous (continuous_fst (X := G.V) (Y := G.V)))
    (fun a ha => hg _ ⟨a,ha,rfl⟩) hx hy

structure Case (D : G.Part) (u : G.Map T) : Prop extends D.MinimalBad u where
  pot : T.OddPot
  ok : D.PairOK u

namespace Case

variable (h : D.Case u)

abbrev P := pair h.eqp
def L (z : G.V × G.V) : G.Part := left (G := G) (h.P.comp z)

theorem left_le (z : G.V × G.V) : h.L z ≤ D := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact ((h.P.comp_le z).1 hx).1
  · rintro _ ⟨x,hx,rfl⟩
    exact ((h.P.comp_le z).2 hx).1

theorem left_proper (z : G.V × G.V) : ¬D ≤ h.L z := by
  intro hh
  obtain ⟨⟨x,y⟩,hx,hy,he,hne⟩ := h.pair
  obtain ⟨v,hv,ev⟩ := hh.1 hx
  obtain ⟨w,hw,ew⟩ := hh.1 hy
  have ep : u.p v.1 = u.p w.1 := (congrArg u.p ev).trans (he.trans (congrArg u.p ew).symm)
  have evw := h.ok _ (h.P.comp_le z).1 (h.P.comp_le z).2 (h.P.comp_conn z) v hv w hw ep
  exact hne (ev.symm.trans ((congrArg Prod.fst evw).trans ew))

theorem avoid_finite {S : Set (G.V × G.V)} (hs : S.Finite) :
    ∃ a ∈ D.e, ∀ z ∈ S, u.q a ∉ u.q '' (h.L z).e := by
  classical
  induction S,hs using Set.Finite.induction_on with
  | empty =>
    obtain ⟨a,ha⟩ := h.edge
    exact ⟨a,ha,by simp⟩
  | @insert z s _ hfin ih =>
    obtain ⟨a,ha,havoid⟩ := ih
    let W := (⋃ y ∈ s, u.q '' (h.L y).e)ᶜ
    have ho : IsOpen W := (hfin.isClosed_biUnion
      (fun y _ => ((h.L y).ke.image u.cq).isClosed)).isOpen_compl
    have hn : u.q a ∈ W := by
      intro hin
      obtain ⟨y,hy,he⟩ := mem_iUnion₂.mp hin
      exact havoid y hy he
    obtain ⟨b,hb,hbw,hbz⟩ := h.avoid_base h.pot (h.left_le z)
      (left_conn (h.P.comp_conn z)) (h.left_proper z) ho ⟨a,ha,hn⟩
    refine ⟨b,hb,?_⟩
    rintro y (rfl|hy) he
    · exact hbz he
    · exact hbw (mem_iUnion₂.mpr ⟨y,hy,he⟩)

end Case

end EPPA.Graph.Part

end

noncomputable section
open Set Filter Topology
namespace EPPA.Graph.Part
variable {G T : Graph} {D U R : G.Part} {u : G.Map T} {A : Type}

namespace Case
variable (h : D.Case u)

def site (D : G.Part) (u : G.Map T) (e : T.E) : Set (G.V × G.V) :=
  G.sq.s '' (mates D.e u.q ∩ {z : G.E × G.E | u.q z.1 = e})

include h in
theorem site_finite (e : T.E) : (site D u e).Finite := by
  obtain ⟨l,hl,hi⟩ := h.eqp.edges
  let B := {a ∈ D.e | u.q a = e}
  have hb : B.Finite :=
    Set.Finite.of_injOn (f := l) (fun a _ => mem_range_self a)
      (fun a ha b hb => hi a ha.1 b hb.1 (ha.2.trans hb.2.symm)) hl.range_finite
  apply Set.Finite.image
  apply (hb.prod hb).subset
  rintro ⟨a,b⟩ ⟨⟨ha,hb,he,_⟩,h⟩
  exact ⟨⟨ha,h⟩,hb,he.symm.trans h⟩

theorem site_avoid (e : T.E) (z : G.V × G.V) (hn : e ∉ u.q '' (h.L z).e) :
    ∀ w ∈ site D u e, ¬ h.P.Same z w := by
  rintro _ ⟨a,⟨ha,he⟩,rfl⟩ hs
  exact hn ⟨a.1,⟨a,comp_e (D := h.P) ha hs,rfl⟩,he⟩

theorem three_sites :
    ∃ (a b c : G.E) (θ : G.V × G.V → Tri),
    a ∈ D.e ∧ b ∈ D.e ∧ c ∈ D.e ∧ IsLocallyConstant θ ∧ h.P.Flat θ ∧
    (∀ z ∈ site D u (u.q a), θ z = 0) ∧
    (∀ z ∈ site D u (u.q b), θ z = 1) ∧
    (∀ z ∈ site D u (u.q c), θ z = 2) := by
  classical
  obtain ⟨a,ha⟩ := h.edge
  have hf := h.site_finite (u.q a)
  obtain ⟨b,hb,hn⟩ := h.avoid_finite hf
  have hg := h.site_finite (u.q b)
  obtain ⟨c,hc,hn'⟩ := h.avoid_finite (hf.union hg)
  have hi := h.site_finite (u.q c)
  obtain ⟨U,hu,hu',hbu,hub⟩ :=
    separate_sets (D := h.P) hg.isCompact (hf.union hi).isCompact (by
      rintro x hx y (hy|hy) he
      · exact h.site_avoid _ y (hn y hy) x hx he.symm
      · exact h.site_avoid _ x (hn' x (Or.inr hx)) y hy he)
  obtain ⟨V,hv,hv',hcv,hvc⟩ :=
    separate_sets (D := h.P) hi.isCompact (hf.union hg).isCompact (by
      intro x hx y hy he
      exact h.site_avoid _ y (hn' y hy) x hx he.symm)
  let θ := fun z => if z ∈ U then (1:Tri) else if z ∈ V then 2 else 0
  have hflat : h.P.Flat θ := by
    intro d hd
    unfold θ
    have h1 := hu' d hd
    have h2 := hv' d hd
    simp only [Iff.of_eq h1, Iff.of_eq h2]
  refine ⟨a,b,c,θ,ha,hb,hc,lc_ite hu (lc_const _) (lc_ite hv (lc_const _) (lc_const _)),
    hflat,?_,?_,?_⟩
  · intro z hz
    simp only [θ, if_neg (hub z (Or.inl hz)), if_neg (hvc z (Or.inl hz))]
  · intro z hz
    simp only [θ, if_pos (hbu hz)]
  · intro z hz
    simp only [θ, if_neg (hub z (Or.inr hz)), if_pos (hcv hz)]

end Case

structure Zones (h : D.Case u) where
  θ : (G.V × G.V) → Tri
  lc : IsLocallyConstant θ
  flat : h.P.Flat θ
  J : Tri → Set G.E
  op : ∀ i, IsOpen (J i)
  ne : ∀ i, (D.e ∩ J i).Nonempty
  unq : ∀ i, InjOn u.q (D.e ∩ J i)
  tag : ∀ i, ∀ a ∈ D.e ∩ J i, ∀ z ∈ Case.site D u (u.q a), θ z = i

theorem Case.zones (h : D.Case u) : Nonempty (Zones h) := by
  classical
  obtain ⟨a,b,c,θ,ha,hb,hc,hl,hf,h0,h1,h2⟩ := h.three_sites
  have centers (i : Tri) : ∃ a ∈ D.e, ∀ z ∈ Case.site D u (u.q a), θ z = i := by
    have hh : i = 0 ∨ i = 1 ∨ i = 2 := by
      exact (by decide : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2) i
    rcases hh with rfl | rfl | rfl
    · exact ⟨_,ha,h0⟩
    · exact ⟨_,hb,h1⟩
    · exact ⟨_,hc,h2⟩
  choose d hd hh using centers
  obtain ⟨l,hll,hi⟩ := h.eqp.edges
  let q' : G.sq.E → T.E := fun z => u.q z.1
  let B := fun i => q' '' (h.P.e ∩ {z | θ (G.sq.s z) ≠ i})
  have cl (i) : IsClosed (B i) :=
    ((h.P.ke.inter_right ((hl.comp_continuous G.sq.cs).isOpen_fiber i).isClosed_compl).image
      (u.cq.comp (continuous_fst (X := G.E) (Y := G.E)))).isClosed
  let J := fun i => {a | l a = l (d i)} ∩ (u.q ⁻¹' (B i)ᶜ)
  refine ⟨⟨θ,hl,hf,J,fun i => (hll.isOpen_fiber _).inter
    ((cl i).isOpen_compl.preimage u.cq),?_,?_,?_⟩⟩
  · intro i
    refine ⟨d i,hd i,rfl,?_⟩
    rintro ⟨z,⟨hz,hz'⟩,he⟩
    exact hz' (hh i _ ⟨z,⟨hz,he⟩,rfl⟩)
  · intro i x hx y hy he
    exact hi x hx.1 y hy.1 he (Eq.trans hx.2.1 (Eq.symm hy.2.1))
  · rintro i a ha _ ⟨z,⟨hz,he⟩,rfl⟩
    by_contra hn
    exact ha.2.2 ⟨z,⟨hz,hn⟩,he⟩

namespace Zones
variable {h : D.Case u} (Z : Zones h)

theorem value {i : Tri} {a b : G.E} (ha : a ∈ D.e ∩ Z.J i)
    (hb : b ∈ D.e) (he : u.q a = u.q b) (hn : a ≠ b) :
    Z.θ (G.s a,G.s b) = i :=
  Z.tag i a ha _ ⟨(a,b),⟨⟨ha.1,hb,he,hn⟩,rfl⟩,rfl⟩

theorem diff {i j : Tri} {a b : G.E} (ha : a ∈ D.e ∩ Z.J i)
    (hb : b ∈ D.e ∩ Z.J j) (he : u.q a = u.q b) : i = j := by
  obtain ⟨c,hc,he',hn⟩ := h.double h.pot ha.1
  exact (Z.value ha hc he'.symm (Ne.symm hn)).symm.trans
    (Z.tag j b hb _ ⟨(a,c),⟨⟨ha.1,hc,he'.symm,Ne.symm hn⟩,he⟩,rfl⟩)

end Zones

end EPPA.Graph.Part

end

noncomputable section
open Set Filter Topology
namespace EPPA.Graph.Part
variable {G T : Graph} {D U R : G.Part} {u : G.Map T} {A : Type}

variable {h : D.Case u}

structure Piece (D R : G.Part) : Prop where
  le : R ≤ D
  conn : R.Conn
  proper : ¬ D ≤ R

theorem Piece.inj (hr : D.Piece R) (h : D.Case u) : InjOn u.p R.v :=
  h.inj hr.le hr.conn hr.proper

theorem Piece.join (hr : D.Piece R) (hu : D.Piece U) (h : D.Case u)
    {x} (hxr : x ∈ R.v) (hxu : x ∈ U.v) : D.Piece (R.join U) :=
  ⟨join_le hr.le hu.le,join_conn hr.conn hu.conn hxr hxu,
    h.join_proper h.pot hr.le hr.conn hr.proper hu.le hu.conn hu.proper hxr hxu⟩

theorem Piece.disjoint (hr : D.Piece R) (hu : D.Piece U) (h : D.Case u)
    {x y} (hx : x ∈ R.v) (hy : y ∈ U.v) (he : u.p x = u.p y) (hn : x ≠ y) :
    R.v ⊆ U.vᶜ := by
  intro z hz hz'
  exact hn ((hr.join hu h hz hz').inj h (Or.inl hx) (Or.inr hy) he)

theorem Sections (h : D.Case u) (hr : D.Piece R) (hu : D.Piece U)
    {θ : G.V × G.V → Tri} (hθ : IsLocallyConstant θ) (hflat : h.P.Flat θ)
    {x y x' y' : G.V} (hx : x ∈ R.v) (hy : y ∈ U.v)
    (he : u.p x = u.p y) (hn : x ≠ y)
    (hx' : x' ∈ R.v) (hy' : y' ∈ U.v) (he' : u.p x' = u.p y') :
    θ (x,y) = θ (x',y') := by
  classical
  let C := (R.v ×ˢ U.v) ∩ {z : G.V × G.V | u.p z.1 = u.p z.2}
  have hC : IsCompact C := (R.kv.prod U.kv).inter_right
    (isClosed_eq (u.cp.comp continuous_fst) (u.cp.comp continuous_snd))
  obtain ⟨g,hg,hg'⟩ := descendLC hC continuous_fst hθ (by
    rintro ⟨v,w⟩ ⟨⟨hv,hw⟩,ev⟩ ⟨r,s⟩ ⟨⟨hr',hs⟩,er⟩ ee
    have ew : w = s := hu.inj h hw hs (ev.symm.trans ((congrArg u.p ee).trans er))
    change v = r at ee
    rw [ew,ee])
  have hs := hr.disjoint hu h hx hy he hn
  obtain ⟨M,hm,hmr,hmu⟩ := clopen_between R.kv U.cv.isOpen_compl hs
  let f := fun v => if v ∈ M then g v else 0
  have hf : IsLocallyConstant f := lc_ite hm hg (lc_const _)
  have hfu (z) (hz : z ∈ U.v) : f z = 0 := if_neg (fun hh => hmu hh hz)
  have hfr {z w} (hz : z ∈ R.v) (hw : w ∈ U.v) (ep : u.p z = u.p w) :
      f z = θ (z,w) := by
    dsimp [f]
    rw [if_pos (hmr hz)]
    exact hg' (z,w) ⟨⟨hz,hw⟩,ep⟩
  let inc := fun a => f (G.t a) - f (G.s a)
  have hinc : IsLocallyConstant inc :=
    (hf.comp_continuous G.ct).comp₂ (hf.comp_continuous G.cs) (· - ·)
  have hcross (a) (ha : a ∈ R.e) (b) (hb : b ∈ U.e) (e : u.q a = u.q b) :
      inc a = inc b := by
    have hn' : a ≠ b := fun e => hs (R.src ha) (e.symm ▸ U.src hb)
    have hθ' : θ (G.s a,G.s b) = θ (G.t a,G.t b) :=
      hflat (a,b) ⟨hr.le.2 ha,hu.le.2 hb,e,hn'⟩
    dsimp [inc]
    rw [hfr (R.src ha) (U.src hb) (by rw [u.src,u.src,e]),
        hfr (R.tgt ha) (U.tgt hb) (by rw [u.tgt,u.tgt,e]),hθ',sub_self,
        hfu _ (U.src hb),hfu _ (U.tgt hb),sub_self]
  have heq (a) (ha : a ∈ (R.join U).e) (b) (hb : b ∈ (R.join U).e) (e : u.q a = u.q b) :
      inc a = inc b := by
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact congrArg inc (lift_eq (h.eqp.inc.mono hr.le) ha hb e (hr.inj h))
    · exact hcross _ ha _ hb e
    · exact (hcross _ hb _ ha e.symm).symm
    · exact congrArg inc (lift_eq (h.eqp.inc.mono hu.le) ha hb e (hu.inj h))
  obtain ⟨a,ha,haa⟩ := descendLC (R.join U).ke u.cq hinc heq
  obtain ⟨v,hv,hve⟩ := h.pot.add _ oddTri a ha
  have hh : (R.join U).Flat (fun w => f w - v (u.p w)) := by
    intro e he
    dsimp only
    rw [u.src,u.tgt,hve,haa _ he]
    dsimp [inc]
    abel
  have heR := hr.conn.eq (hf.comp₂ (hv.comp_continuous u.cp) (· - ·))
      (fun e he => hh e (Or.inl he)) hx hx'
  have heU := hu.conn.eq (hf.comp₂ (hv.comp_continuous u.cp) (· - ·))
      (fun e he => hh e (Or.inr he)) hy hy'
  simp only [Function.comp_apply,hfu y hy,hfu y' hy',zero_sub,neg_inj] at heU
  simp only [Function.comp_apply,hfr hx hy he,hfr hx' hy' he',he,he',heU] at heR
  exact sub_left_inj.mp heR

end EPPA.Graph.Part

end

noncomputable section
open Set Filter Topology
namespace EPPA.Graph.Part
variable {G T : Graph} {D U R : G.Part} {u : G.Map T} {A : Type}

variable {x y : G.V} {K : Set G.V}
def sat (D : G.Part) (K : Set G.V) : Set G.V := {y ∈ D.v | ∃ x ∈ K, D.Same x y}

theorem sat_compact (D : G.Part) (hk : IsCompact K) : IsCompact (D.sat K) := by
  have he : D.sat K = Prod.snd '' ((K ×ˢ D.v) ∩ {z | D.Same z.1 z.2}) := by
    ext y
    constructor
    · rintro ⟨hy,x,hx,h⟩
      exact ⟨(x,y),⟨⟨hx,hy⟩,h⟩,rfl⟩
    · rintro ⟨⟨a,b⟩,⟨⟨ha,hb⟩,h⟩,rfl⟩
      exact ⟨hb,a,ha,h⟩
  rw [he]
  exact ((hk.prod D.kv).inter_right D.same_closed).image continuous_snd

theorem sat_open (hk : IsCompact K) {O : Set G.V} (ho : IsOpen O) (hs : D.sat K ⊆ O) :
    ∃ M, IsClopen M ∧ D.Flat (· ∈ M) ∧ K ⊆ M ∧ ∀ x ∈ D.v, x ∈ M → x ∈ O := by
  obtain ⟨M,hm,hf,hk',ha⟩ := separate_sets (D := D) hk
    (D.kv.inter_right ho.isClosed_compl) (by
      rintro x hx y ⟨hy,hn⟩ h
      exact hn (hs ⟨hy,x,hx,h⟩))
  exact ⟨M,hm,hf,hk', fun x hx hxm => by_contra fun hn => ha x ⟨hx,hn⟩ hxm⟩

def adj (D : G.Part) (K : Set G.V) :=
  K ∪ (G.t '' (D.e ∩ G.s ⁻¹' K)) ∪ (G.s '' (D.e ∩ G.t ⁻¹' K))

theorem adj_compact (D : G.Part) (hk : IsCompact K) : IsCompact (D.adj K) :=
  (hk.union ((D.ke.inter_right (hk.isClosed.preimage G.cs)).image G.ct)).union
    ((D.ke.inter_right (hk.isClosed.preimage G.ct)).image G.cs)

def single (G : Graph) (a : G.E) : G.Part where
  v := {G.s a} ∪ {G.t a}
  e := {a}
  cv := isClosed_singleton.union isClosed_singleton
  ce := isClosed_singleton
  src := by rintro _ (rfl : _ = a); exact Or.inl rfl
  tgt := by rintro _ (rfl : _ = a); exact Or.inr rfl

theorem single_piece (h : D.Case u) {a} (ha : a ∈ D.e) : D.Piece (single G a) := by
  refine ⟨⟨union_subset (singleton_subset_iff.mpr (D.src ha))
    (singleton_subset_iff.mpr (D.tgt ha)),singleton_subset_iff.mpr ha⟩,?_,?_⟩
  · intro f _ hf
    rintro x ((hx : x = _)|(hx : x = _)) y ((hy : y = _)|(hy : y = _)) <;>
      rw [hx,hy] <;> first | rfl | exact hf _ rfl | exact (hf _ rfl).symm
  · obtain ⟨b,hb,_,hn⟩ := h.double h.pot ha
    exact fun hh => hn (hh.2 hb)

variable {h : D.Case u}

namespace Zones
variable (Z : Zones h) {a : G.E}

def roots (D : G.Part) (u : G.Map T) (a : G.E) :=
  G.s '' {b ∈ D.e | u.q b = u.q a ∧ b ≠ a}

def Reach (D : G.Part) (u : G.Map T) (a : G.E) (x : G.V) : Prop :=
  ∃ b ∈ D.e, u.q b = u.q a ∧ b ≠ a ∧
  ∃ R, D.Piece R ∧ G.s b ∈ R.v ∧ x ∈ R.v

variable (ha : a ∈ D.e ∩ Z.J 0)
include ha

theorem roots_compact : IsCompact (roots D u a) := by
  have he : {b ∈ D.e | u.q b = u.q a ∧ b ≠ a} =
      (fun b => (b,a)) ⁻¹' mates D.e u.q := by
    ext b
    exact ⟨fun ⟨hb,he⟩ => ⟨hb,ha.1,he⟩,fun ⟨hb,_,he⟩ => ⟨hb,he⟩⟩
  unfold roots
  rw [he]
  exact (h.eqp.ce.preimage (continuous_id.prodMk continuous_const)).isCompact.image G.cs

omit ha in
theorem roots_reach (h : D.Case u) : roots D u a ⊆ {x | Reach D u a x} := by
  rintro _ ⟨b,⟨hb,he,hn⟩,rfl⟩
  exact ⟨b,hb,he,hn,_,single_piece h hb,Or.inl rfl,Or.inl rfl⟩

theorem reach_not (hx : Reach D u a x) : x ≠ G.s a := by
  obtain ⟨b,hb,he,hn,R,hr,hs,hx⟩ := hx
  rintro rfl
  exact hn (h.eqp.inc.1 _ hb _ ha.1 he (hr.inj h hs hx (by rw [u.src,u.src,he])))

theorem reach_tag (hx : Reach D u a x) (hy : Reach D u a y) (hp : (x,y) ∈ h.P.v) :
    Z.θ (x,y) = 0 := by
  obtain ⟨b,hb,he,hn,R,hr,hs,hx⟩ := hx
  obtain ⟨c,hc,he',hn',U,hu,hs',hy⟩ := hy
  have eq : u.q b = u.q c := he.trans he'.symm
  have hne : G.s b ≠ G.s c := by
    intro e
    exact hp.2.2.2 ((hr.join hu h hs (e.symm ▸ hs')).inj h (Or.inl hx) (Or.inr hy) hp.2.2.1)
  rw [← Sections h hr hu Z.lc Z.flat hs hs' (by rw [u.src,u.src,eq]) hne hx hy hp.2.2.1]
  exact Z.tag 0 a ha _ ⟨(b,c),⟨⟨hb,hc,eq,fun e => hne (congrArg G.s e)⟩,he⟩,rfl⟩

theorem safe_open (hk : IsCompact K) (hr : K ⊆ {x | Reach D u a x}) :
    ∃ O, IsOpen O ∧ K ⊆ O ∧ G.s a ∉ O ∧
      ∀ z ∈ h.P.v, z.1 ∈ O → z.2 ∈ O → Z.θ z = 0 := by
  let B := h.P.v ∩ {z | Z.θ z ≠ 0}
  have hp : IsOpen Bᶜ := (h.P.cv.inter (Z.lc.isOpen_fiber 0).isClosed_compl).isOpen_compl
  have hn : K ×ˢ K ⊆ Bᶜ := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩ ⟨hm,hs⟩
    exact hs (Z.reach_tag ha (hr hx) (hr hy) hm)
  obtain ⟨M,N,hm,hn,hkm,hkn,hs⟩ := generalized_tube_lemma hk hk hp hn
  refine ⟨M ∩ N ∩ {G.s a}ᶜ, (hm.inter hn).inter isClosed_singleton.isOpen_compl,
    fun x hx => ⟨⟨hkm hx,hkn hx⟩,Z.reach_not ha (hr hx)⟩,fun h => h.2 rfl,?_⟩
  intro z hz h1 h2
  exact by_contra fun he => hs (show z ∈ M ×ˢ N from ⟨h1.1.1,h2.1.2⟩) ⟨hz,he⟩

omit ha

theorem reach_mem (hx : Reach D u a x) : x ∈ D.v := by
  obtain ⟨_,_,_,_,_,hr,_,hx⟩ := hx
  exact hr.le.1 hx

theorem reach_extend (h : D.Case u) (hx : Reach D u a x)
    (hr : D.Piece R) (hx' : x ∈ R.v) (hy : y ∈ R.v) : Reach D u a y := by
  obtain ⟨b,hb,e,n,U,hu,hs,hx⟩ := hx
  exact ⟨b,hb,e,n,_,hu.join hr h hx hx',Or.inl hs,Or.inr hy⟩

theorem adj_reach (h : D.Case u) (hr : K ⊆ {x | Reach D u a x}) :
    D.adj K ⊆ {x | Reach D u a x} := by
  rintro _ ((hx|⟨e,⟨he,hx⟩,rfl⟩)|⟨e,⟨he,hx⟩,rfl⟩)
  · exact hr hx
  · exact reach_extend h (hr hx) (single_piece h he) (Or.inl rfl) (Or.inr rfl)
  · exact reach_extend h (hr hx) (single_piece h he) (Or.inr rfl) (Or.inl rfl)

abbrev del (i : Tri) := D.cut (Z.J i) (Z.op i)

theorem sat_reach (i : Tri) (hr : K ⊆ {x | Reach D u a x}) :
    (Z.del i).sat K ⊆ {x | Reach D u a x} := by
  rintro y ⟨hy,x,hx,hs⟩
  have he : D.Piece ((Z.del i).comp x) := by
    refine ⟨((Z.del i).comp_le x).trans (D.cut_le _ _),(Z.del i).comp_conn _,?_⟩
    obtain ⟨b,hb,hj⟩ := Z.ne i
    exact fun hh => (((Z.del i).comp_le x).2 (hh.2 hb)).2 hj
  exact reach_extend h (hr hx) he (mem_comp (D := Z.del i) (reach_mem (D := D) (u := u) (a := a) (hr hx))) ⟨hy,hs⟩

end Zones

end EPPA.Graph.Part

end

noncomputable section
open Set Filter Topology
namespace EPPA.Graph.Part
variable {G T : Graph} {D U R : G.Part} {u : G.Map T} {A : Type}

namespace Zones
variable {h : D.Case u} (Z : Zones h) {a : G.E} {K : Set G.V}

structure Level (a : G.E) (w : ℕ → Tri) (n : ℕ) (f : G.V → ℕ) : Prop where
  lc : IsLocallyConstant f
  bd : ∀ x, f x ≤ n
  start : f (G.s a) = 0
  safe : ∀ z ∈ h.P.v, f z.1 ≠ 0 → f z.2 ≠ 0 → Z.θ z = 0
  step : ∀ b ∈ D.e, f (G.s b) ≠ f (G.t b) →
    ∃ j < n, b ∈ Z.J (w j) ∧
      ((f (G.s b) = j ∧ f (G.t b) = j+1) ∨ (f (G.s b) = j+1 ∧ f (G.t b) = j))

theorem adj_symm {x : G.V} {B : Set G.V} (hx : x ∈ K) (hx' : x ∈ D.adj B) :
    ∃ y ∈ D.adj K, y ∈ B := by
  rcases hx' with (hy|⟨b,⟨hb,hb'⟩,rfl⟩)|⟨b,⟨hb,hb'⟩,rfl⟩
  · exact ⟨x, Or.inl (Or.inl hx),hy⟩
  · exact ⟨_,Or.inr ⟨b,⟨hb,hx⟩,rfl⟩,hb'⟩
  · exact ⟨_,Or.inl (Or.inr ⟨b,⟨hb,hx⟩,rfl⟩),hb'⟩

theorem make_levels (ha : a ∈ D.e ∩ Z.J 0) (w : ℕ → Tri) (n : ℕ)
    (hk : IsCompact K) (hr : K ⊆ {x | Reach D u a x}) :
    ∃ f, Z.Level a w n f ∧ ∀ x ∈ K, f x = n := by
  classical
  induction n generalizing K with
  | zero =>
    exact ⟨fun _ => 0,⟨lc_const _,fun _ => le_rfl,rfl,
      fun _ _ hn => False.elim (hn rfl), fun _ _ hn => False.elim (hn rfl)⟩,fun _ _ => rfl⟩
  | succ n ih =>
    let S := (Z.del (w n)).sat K
    have hs : IsCompact S := (Z.del (w n)).sat_compact hk
    have hsr : S ⊆ {x | Reach D u a x} := Z.sat_reach _ hr
    obtain ⟨f,hf,hfn⟩ := ih (D.adj_compact hs) (adj_reach h hsr)
    obtain ⟨O,ho,hso,han,hos⟩ := Z.safe_open ha hs hsr
    let B := {x | f x ≠ n}
    have hb : IsCompact B := (hf.lc.isOpen_fiber n).isClosed_compl.isCompact
    have hsub : S ⊆ O ∩ (D.adj B)ᶜ := by
      intro x hx
      refine ⟨hso hx,?_⟩
      intro hx'
      obtain ⟨y,hy,hy'⟩ := adj_symm hx hx'
      exact hy' (hfn y hy)
    obtain ⟨M,hm,hmg,hkm,hmo⟩ := sat_open (D := Z.del (w n)) hk
      (ho.inter (D.adj_compact hb).isClosed.isOpen_compl) hsub
    let g := fun x => if x ∈ M then n+1 else f x
    have hmm {x} (hx : x ∈ D.v) (hm : x ∈ M) : f x = n := by
      by_contra hne
      exact (hmo _ hx hm).2 (Or.inl (Or.inl hne))
    have hprev {x} (hx : x ∈ D.v) (hn : g x ≠ 0) (hp : n ≠ 0) : f x ≠ 0 := by
      by_cases hmem : x ∈ M
      · rw [hmm hx hmem]
        exact hp
      simpa [g,hmem] using hn
    refine ⟨g,⟨lc_ite hm (lc_const _) hf.lc,?_,?_,?_,?_⟩,fun x hx => if_pos (hkm hx)⟩
    · intro x
      unfold g
      split
      · exact le_rfl
      · exact (hf.bd _).trans (Nat.le_succ _)
    · have hax : G.s a ∉ M := fun hh => han (hmo _ (D.src ha.1) hh).1
      exact (if_neg hax).trans hf.start
    · intro z hz h1 h2
      by_cases hn : n = 0
      · have hm1 : z.1 ∈ M := by
          by_contra hn1
          exact h1 ((if_neg hn1).trans (le_antisymm ((hf.bd _).trans hn.le) (Nat.zero_le _)))
        have hm2 : z.2 ∈ M := by
          by_contra hn2
          exact h2 ((if_neg hn2).trans (le_antisymm ((hf.bd _).trans hn.le) (Nat.zero_le _)))
        exact hos z hz (hmo _ hz.1 hm1).1 (hmo _ hz.2.1 hm2).1
      exact hf.safe z hz (hprev hz.1 h1 hn) (hprev hz.2.1 h2 hn)
    · intro b hbe hne
      by_cases h1 : G.s b ∈ M
      · have h2 : G.t b ∉ M := fun h2 => hne ((if_pos h1).trans (if_pos h2).symm)
        have hj : b ∈ Z.J (w n) := by_contra fun he => h2 (Eq.mp (hmg b ⟨hbe,he⟩) h1)
        have hft : f (G.t b) = n := by
          by_contra hne'
          exact (hmo _ (D.src hbe) h1).2 (Or.inr ⟨b,⟨hbe,hne'⟩,rfl⟩)
        exact ⟨n,Nat.lt_succ_self _,hj,Or.inr ⟨if_pos h1,(if_neg h2).trans hft⟩⟩
      by_cases h2 : G.t b ∈ M
      · have hj : b ∈ Z.J (w n) := by_contra fun he => h1 (Eq.mpr (hmg b ⟨hbe,he⟩) h2)
        have hfs : f (G.s b) = n := by
          by_contra hne'
          exact (hmo _ (D.tgt hbe) h2).2 (Or.inl (Or.inr ⟨b,⟨hbe,hne'⟩,rfl⟩))
        exact ⟨n,Nat.lt_succ_self _,hj,Or.inl ⟨(if_neg h1).trans hfs,if_pos h2⟩⟩
      simp only [g,if_neg h1,if_neg h2] at hne ⊢
      obtain ⟨j,hj,hj'⟩ := hf.step b hbe hne
      exact ⟨j,Nat.lt_succ_of_lt hj,hj'⟩

end Zones

end EPPA.Graph.Part

end

noncomputable section
open Set Filter Topology
namespace EPPA.Graph.Part
variable {G T : Graph} {D U R : G.Part} {u : G.Map T} {A : Type}

namespace Zones
variable {h : D.Case u} (Z : Zones h) {w : ℕ → Tri} {n : ℕ}

structure Prepared (w : ℕ → Tri) (n : ℕ) (a : G.E) (f : G.V → ℕ) (J : Set G.E) : Prop where
  level : Z.Level a w n f
  op : IsOpen J
  at0 : a ∈ D.e ∩ J
  sub : J ⊆ Z.J 0
  lo : ∀ b ∈ D.e ∩ J, f (G.s b) = 0 ∧ f (G.t b) = 0
  hi : ∀ b ∈ D.e ∩ J, ∀ c ∈ D.e, u.q c = u.q b → c ≠ b →
    f (G.s c) = n ∧ f (G.t c) = n

theorem prepare (w : ℕ → Tri) (n : ℕ) (hw : ∀ j, w j ≠ 0) :
    ∃ a f J, Z.Prepared w n a f J := by
  obtain ⟨a,ha⟩ := Z.ne 0
  obtain ⟨f,hf,hg⟩ :=
    Z.make_levels ha w n (Z.roots_compact ha) (roots_reach h)
  let B := h.P.e ∩ {z : G.E × G.E | f (G.s z.2) ≠ n}
  have hc : IsCompact B := h.P.ke.inter_right
    ((hf.lc.comp_continuous (G.cs.comp continuous_snd)).isOpen_fiber _).isClosed_compl
  let J := Z.J 0 ∩ {b | f (G.s b) = 0} ∩ (Prod.fst '' B)ᶜ
  have hj : IsOpen J := ((Z.op 0).inter ((hf.lc.comp_continuous G.cs).isOpen_fiber _)).inter
    (hc.image continuous_fst).isClosed.isOpen_compl
  have haj : a ∈ J := by
    refine ⟨⟨ha.2,hf.start⟩,?_⟩
    rintro ⟨⟨d,b⟩,⟨⟨_,hb,he,hn⟩,hn'⟩,he'⟩
    change d = a at he'
    subst d
    exact hn' (hg _ ⟨b,⟨hb,he.symm,Ne.symm hn⟩,rfl⟩)
  refine ⟨a,f,J,hf,hj,⟨ha.1,haj⟩,fun _ hz => hz.1.1,?_,?_⟩
  · intro b hb
    refine ⟨hb.2.1.2,?_⟩
    by_contra hn
    obtain ⟨j,_,he,_⟩ := hf.step b hb.1
      (fun he => hn (he.symm.trans hb.2.1.2))
    exact hw j (Z.diff ⟨hb.1,he⟩ ⟨hb.1,hb.2.1.1⟩ rfl)
  · intro b hb c hc he hn
    have hcn : f (G.s c) = n := by_contra fun hn' =>
      hb.2.2 ⟨(b,c),⟨⟨hb.1,hc,he.symm,Ne.symm hn⟩,hn'⟩,rfl⟩
    refine ⟨hcn,?_⟩
    by_contra hne
    obtain ⟨j,_,hh,_⟩ := hf.step c hc (fun e => hne (e.symm.trans hcn))
    exact hw j (Z.diff ⟨hc,hh⟩ ⟨hb.1,hb.2.1.1⟩ he)

end Zones

end EPPA.Graph.Part

end

noncomputable section
open Set Filter Topology
namespace EPPA

variable {X Y A : Type}

def labels (s : Set Y) (p : Y → X) (c : Y → A) (x : X) :=
  c '' {y ∈ s | p y = x}

theorem labels_at {s : Set Y} {p : Y → X} {c : Y → A} {y : Y} (h : y ∈ s) :
    c y ∈ labels s p c (p y) := ⟨y,⟨h,rfl⟩,rfl⟩

variable [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]

theorem labels_nhds {s : Set Y} (hs : IsCompact s) {p : Y → X} (hp : Continuous p)
    {c : Y → A} (hc : IsLocallyConstant c) (x : X) :
    ∀ᶠ z in 𝓝 x, labels s p c z ⊆ labels s p c x := by
  let b := {y | c y ∈ labels s p c x}
  have hb : IsClopen b := lc_clopen (lc_eval hc (· ∈ labels s p c x))
  have hx : x ∉ p '' (s ∩ bᶜ) := by
    rintro ⟨y,⟨hy,h⟩,rfl⟩
    exact h (labels_at hy)
  filter_upwards [((hs.inter_right hb.isOpen.isClosed_compl).image hp).isClosed.isOpen_compl.mem_nhds hx]
    with z hz
  rintro a ⟨y,⟨hy,rfl⟩,rfl⟩
  by_contra h
  exact hz ⟨y,⟨hy,h⟩,rfl⟩

namespace Graph.Part
variable {G T : Graph} {D : G.Part} {u : G.Map T}

theorem label_count {c : G.V → A} (h : D.Sep u c) (x : T.V) :
    (labels D.v u.p c x).ncard = (D.fiber (T := T) u.p x).ncard :=
  (h.inj x).ncard_image

theorem prescribe [Nonempty A] {m : ℕ} (hb : D.Bound u m)
    {c : G.V → A} (h : D.Sep u c) (g : Set A → A → A) :
    ∃ f : G.V → A, IsLocallyConstant f ∧
      ∀ x, (labels D.v u.p c (u.p x)).ncard = m →
        f x = g (labels D.v u.p c (u.p x)) (c x) := by
  let L := fun x => labels D.v u.p c (u.p x)
  have hnb (x : G.V) : ∀ᶠ z in 𝓝 x, L z ⊆ L x :=
    (u.cp.continuousAt.eventually (labels_nhds D.kv u.cp h.1 (u.p x)))
  have hopen (v : A) : IsOpen {x | (L x).ncard = m → v = g (L x) (c x)} := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [hnb x,h.1.eventually_eq x] with y hy hcy
    intro he
    have hle : (L x).ncard ≤ (L y).ncard := he.symm ▸ (show (L x).ncard ≤ m by
      dsimp [L]; rw [label_count h]; exact (hb (u.p x)).2)
    have hfin : (L x).Finite := ((hb (u.p x)).1).image c
    have hxy := eq_of_subset_of_ncard_le hy hle hfin
    rw [hxy,hcy]
    exact hx (hxy ▸ he)
  exact chooseLC (fun x v => (L x).ncard = m → v = g (L x) (c x))
    hopen (fun x => ⟨_,fun _ => rfl⟩)

end Graph.Part
end EPPA

end

noncomputable section

open Polynomial
namespace EPPA

abbrev Vec (n : ℕ) := Fin n → ZMod 3

lemma vec_card (n : ℕ) : Nat.card (Vec n) = 3 ^ n := by
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]

lemma embed_of_card_le {A B : Type} [Finite A] [Finite B]
    (h : Nat.card A ≤ Nat.card B) : Nonempty (A ↪ B) := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  exact Function.Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using h)

lemma split_field (k t l : ℕ) (hk : k ≠ 0) (h : k = t + l) :
    Nonempty (GaloisField 3 k ≃ₗ[ZMod 3] Vec t × Vec l) := by
  apply Nonempty.intro
  apply LinearEquiv.ofFinrankEq
  rw [GaloisField.finrank _ hk, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_fin, Fintype.card_fin, h]

variable {K : Type} [Field K]

abbrev Poly (K : Type) [Field K] (m : ℕ) := ↥(Polynomial.degreeLT K m)

def ev {m : ℕ} (P : Poly K m) (x : K) := P.val.eval x

@[simp] lemma ev_zero (m : ℕ) (x : K) : ev (0 : Poly K m) x = 0 := by
  simp [ev]

@[simp] lemma ev_add {m : ℕ} (a b : Poly K m) (x : K) :
    ev (a+b) x = ev a x + ev b x := by simp [ev]

lemma poly_card [Finite K] (m : ℕ) : Nat.card (Poly K m) = Nat.card K ^ m := by
  rw [Nat.card_congr (degreeLTEquiv K m).toEquiv, Nat.card_fun, Nat.card_fin]

instance [Finite K] (m : ℕ) : Finite (Poly K m) :=
  Finite.of_injective _ (degreeLTEquiv K m).injective

lemma poly_constants {m : ℕ} (hm : 0 < m) (u : K) :
    ∃ P : Poly K m, ∀ x, ev P x = u := by
  have hh : (C u) ∈ degreeLT K m :=
    mem_degreeLT.mpr (lt_of_le_of_lt degree_C_le (by exact_mod_cast hm))
  exact ⟨⟨_,hh⟩, by simp [ev]⟩

lemma interpolate {m : ℕ} {S : Set K} (hS : S.Finite) (hc : S.ncard ≤ m) (g : K → K) :
    ∃ P : Poly K m, ∀ x ∈ S, ev P x = g x := by
  classical
  let s := hS.toFinset
  have hinj : Set.InjOn id (↑s : Set K) := Set.injOn_id _
  have hle : s.card ≤ m := by simpa [s, Set.ncard_eq_toFinset_card S hS] using hc
  have hp := Lagrange.degree_interpolate_lt g hinj
  refine ⟨⟨_, mem_degreeLT.mpr (lt_of_lt_of_le hp (by exact_mod_cast hle))⟩,?_⟩
  intro x hx
  exact Lagrange.eval_interpolate_at_node g hinj (hS.mem_toFinset.mpr hx)

theorem escape [Finite K] [Algebra (ZMod 3) K] {k t l m : ℕ} (hm : 0 < m)
    (e : K ≃ₗ[ZMod 3] Vec t × Vec l) (hc : Nat.card K = 3^k)
    (ht : t*(m+1) < k) {S : Set K} (hS : S.ncard = m+1) :
    ∃ g : K → K, ∀ (P : Poly K m) (b : Vec l),
      ¬ ∀ x ∈ S, (e (g x - ev P x)).2 = b := by
  classical
  let F : Poly K m × (S → Vec t) → (S → K) :=
    fun P x => ev P.1 x + e.symm (P.2 x, 0)
  have hsmall : Nat.card (Poly K m × (S → Vec t)) < Nat.card (S → K) := by
    rw [Nat.card_prod, poly_card, Nat.card_fun, vec_card, Nat.card_fun, Nat.card_coe_set_eq,
      hS, hc, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, Nat.mul_succ k m]
    exact pow_lt_pow_right₀ (by norm_num) (Nat.add_lt_add_left ht _)
  have hn : ¬ Function.Surjective F :=
    fun h => (not_le.mpr hsmall) (Nat.card_le_card_of_surjective F h)
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨v,hv⟩ := hn
  let g : K → K := fun x => if h : x ∈ S then v ⟨x,h⟩ else 0
  refine ⟨g,?_⟩
  intro P b hb
  obtain ⟨Q,hQ⟩ := poly_constants (K := K) hm (e.symm (0,b))
  apply hv (P+Q,fun x => (e (g x - ev P x)).1)
  funext x
  have hg : g x = v x := dif_pos x.property
  change ev (P+Q) (x : K) + e.symm ((e (g x - ev P x)).1,0) = v x
  rw [ev_add, hQ, add_assoc, ← map_add, Prod.mk_add_mk, zero_add, add_zero,
      ← hb x x.property, Prod.mk.eta, e.symm_apply_apply, add_sub_cancel, hg]

end EPPA

end

noncomputable section

open Set Filter Topology
namespace EPPA.Graph.Part
variable {G T : Graph} {D : G.Part} {u : G.Map T} {K : Type} [Field K]
    {m : ℕ} {c : G.V → K}

theorem interp_edge (hb : D.Bound u (m+1)) (hi : D.Inc u)
    (hc : D.Sep u c) {f : G.V → K} {g : Set K → K → K}
    (hf : ∀ x, (labels D.v u.p c (u.p x)).ncard = m+1 →
        f x = g (labels D.v u.p c (u.p x)) (c x)) (e : T.E) :
    ∃ P : Poly K m, ∀ a ∈ D.e, u.q a = e → ev P (c (G.s a)) = f (G.t a) - f (G.s a) := by
  classical
  let S := labels D.e u.q (c ∘ G.s) e
  have hs : S ⊆ labels D.v u.p c (T.s e) := by
    rintro x ⟨a,⟨ha,rfl⟩,rfl⟩
    exact ⟨G.s a,⟨D.src ha,u.src a⟩,rfl⟩
  have ht : S ⊆ labels D.v u.p c (T.t e) := by
    rintro x ⟨a,⟨ha,rfl⟩,rfl⟩
    exact ⟨G.t a,⟨D.tgt ha,u.tgt a⟩,(hc.2.1 a ha).symm⟩
  have hfins : (labels D.v u.p c (T.s e)).Finite := ((hb (T.s e)).1).image c
  have hfint : (labels D.v u.p c (T.t e)).Finite := ((hb (T.t e)).1).image c
  by_cases hS : S.ncard ≤ m
  · let r : K → K := fun z =>
      if hz : z ∈ S then
        f (G.t (Classical.choose hz)) - f (G.s (Classical.choose hz))
      else 0
    obtain ⟨P,hP⟩ := EPPA.interpolate (hfins.subset hs) hS r
    refine ⟨P,?_⟩
    intro a ha he
    have hz : c (G.s a) ∈ S := ⟨a,⟨ha,he⟩,rfl⟩
    rw [hP _ hz]
    dsimp only [r]
    rw [dif_pos hz]
    obtain ⟨⟨hk,hke⟩,hkz⟩ := Classical.choose_spec hz
    have hka := hi.1 _ hk a ha (hke.trans he.symm) (hc.2.2 _ (D.src hk) _ (D.src ha)
      (by rw [u.src,u.src,hke,he]) hkz)
    rw [hka]
  · have heq (x : T.V) (h : S ⊆ labels D.v u.p c x) :
        labels D.v u.p c x = S ∧ (labels D.v u.p c x).ncard = m+1 := by
      have hu : (labels D.v u.p c x).ncard ≤ m+1 := by rw [label_count hc]; exact (hb x).2
      have hf' : (labels D.v u.p c x).Finite := ((hb x).1).image c
      have hle := ncard_le_ncard h hf'
      exact ⟨(eq_of_subset_of_ncard_le h (by omega) hf').symm,by omega⟩
    have hse := heq _ hs
    have hte := heq _ ht
    refine ⟨0,?_⟩
    intro a ha he
    rw [ev_zero,hf _ (by rw [u.tgt, he]; exact hte.2),hf _ (by rw [u.src, he]; exact hse.2),
      u.src,u.tgt,he,hse.1,hte.1,hc.2.1 a ha,sub_self]

theorem interp_lc (hT : T.OddPot) (ho : Odd (Nat.card K)) [Finite K]
    (hb : D.Bound u (m+1)) (hi : D.Inc u) (hc : D.Sep u c)
    (g : Set K → K → K) :
    ∃ (f : G.V → K) (P : T.V → Poly K m), IsLocallyConstant f ∧ D.Flat f ∧
      ∀ x, (labels D.v u.p c (u.p x)).ncard = m+1 →
        f x = g (labels D.v u.p c (u.p x)) (c x) - ev (P (u.p x)) (c x) := by
  obtain ⟨v,hv,hvg⟩ := prescribe hb hc g
  let R := fun (a : G.E) (Q : Poly K m) =>
    ev Q (c (G.s a)) = v (G.t a) - v (G.s a)
  have hR (Q : Poly K m) : IsLocallyConstant (fun a => R a Q) :=
    (lc_eval (hc.1.comp_continuous G.cs) (ev Q)).comp₂
      ((hv.comp_continuous G.ct).comp₂ (hv.comp_continuous G.cs) (· - ·)) Eq
  obtain ⟨Q,hQ,hQi⟩ := chooseLiftLC D.ke u.cq R hR (interp_edge hb hi hc hvg)
  obtain ⟨P,hP,hPi⟩ := hT.add (Poly K m) (by rw [poly_card]; exact ho.pow) Q hQ
  let f := fun x => v x - ev (P (u.p x)) (c x)
  have hfl : IsLocallyConstant f :=
    hv.comp₂ ((hP.comp_continuous u.cp).comp₂ hc.1 ev) (· - ·)
  refine ⟨f,P,hfl,?_,fun x hx => by simp only [f,hvg x hx]⟩
  intro a ha
  have he : ev (Q (u.q a)) (c (G.s a)) = v (G.t a) - v (G.s a) := hQi a ha
  dsimp [f]
  rw [u.tgt,u.src,hPi,ev_add,← hc.2.1 a ha,he]
  abel

end EPPA.Graph.Part

end

noncomputable section

open Set Filter Topology
namespace EPPA.Graph.Part

variable {G T : Graph} {D : G.Part} {u : G.Map T}

theorem reduce (hT : T.OddPot) {m k t l : ℕ} (hm : 0 < m)
    (hs : k = t+l) (ht : t*(m+1) < k) (hb : D.Bound u (m+1)) (hi : D.Inc u)
    {c : G.V → Fin (3^k)} (hc : D.Sep u c) :
    ∃ f : G.V → Vec l, IsLocallyConstant f ∧ D.Flat f ∧
      ∀ b, ∀ x : T.V, ({y ∈ D.fiber (T := T) u.p x | f y = b}).ncard ≤ m := by
  classical
  let K := GaloisField 3 k
  have hk : k ≠ 0 := by omega
  have hK : Nat.card K = 3^k := GaloisField.card _ _ hk
  obtain ⟨e⟩ := split_field k t l hk hs
  obtain ⟨ι⟩ := embed_of_card_le (A := Fin (3^k)) (B := K) (by rw [hK, Nat.card_fin])
  let c' := fun x => ι (c x)
  have hc' : D.Sep u c' := hc.embed ι
  have hex (S : Set K) : ∃ g : K → K, S.ncard = m+1 →
      ∀ (P : Poly K m) (b : Vec l), ¬ ∀ x ∈ S, (e (g x - ev P x)).2 = b := by
    by_cases hh : S.ncard = m+1
    · obtain ⟨g,hg⟩ := EPPA.escape hm e hK ht hh
      exact ⟨g,fun _ => hg⟩
    · exact ⟨0,fun h => False.elim (hh h)⟩
  choose g hg using hex
  obtain ⟨v,P,hv,hfl,he⟩ :=
    interp_lc hT (K := K) (by rw [hK]; exact (show Odd (3 : ℕ) by decide).pow) hb hi hc' g
  let f := fun x => (e (v x)).2
  refine ⟨f,lc_eval hv (fun z => (e z).2), hfl.comp (fun z => (e z).2),?_⟩
  intro b x
  let S := D.fiber (T := T) u.p x
  let S' := {y ∈ S | f y = b}
  have hsub : S' ⊆ S := fun _ h => h.1
  have hle : S.ncard ≤ m+1 := (hb x).2
  have hfin : S.Finite := (hb x).1
  have hle' := ncard_le_ncard hsub hfin
  change S'.ncard ≤ m
  by_contra h
  have heq := eq_of_subset_of_ncard_le hsub (by omega) hfin
  have hn : (labels D.v u.p c' x).ncard = m+1 :=
    (label_count hc' x).trans (show S.ncard = m+1 by omega)
  apply hg _ hn (P x) b
  rintro z ⟨y,hy,rfl⟩
  have hh : y ∈ S' := heq.symm ▸ (show y ∈ S from hy)
  have he' := he y (by rw [hy.2]; exact hn)
  rw [hy.2] at he'
  rw [← he']
  exact hh.2

def budget : ℕ → ℕ
  | 0 => 0
  | n+1 => (n+1)*(budget n+1)

theorem recolor {m : ℕ} (hT : T.OddPot) (hb : D.Bound u m) (hi : D.Inc u)
    {A : Type} [Finite A] {c : G.V → A} (hc : D.Sep u c) :
    ∃ f : G.V → Fin (3^budget m), D.Sep u f := by
  classical
  induction m generalizing D A with
  | zero =>
    refine ⟨fun _ => 0, lc_const _, fun _ _ => rfl,?_⟩
    intro x hx
    have h := hb (u.p x)
    exact False.elim ((Nat.not_lt_of_le h.2) ((ncard_pos h.1).2 ⟨x,hx,rfl⟩))
  | succ m ih =>
    by_cases hm : m = 0
    · subst m
      refine ⟨fun _ => 0, lc_const _, fun _ _ => rfl,?_⟩
      intro x hx y hy he _
      have h := hb (u.p x)
      have hss := (@Set.ncard_le_one_iff_subsingleton _ _ h.1.to_subtype).mp h.2
      exact hss ⟨hx,rfl⟩ ⟨hy,he.symm⟩
    let Can (k : ℕ) := ∃ f : G.V → Fin (3^k), D.Sep u f
    have hc0 : ∃ k, Can k := by
      obtain ⟨ι⟩ := embed_of_card_le (A := A) (B := Fin (3^Nat.card A))
        (by rw [Nat.card_fin]; exact (Nat.lt_pow_self (by decide : 1 < 3)).le)
      exact ⟨_,_,hc.embed ι⟩
    let k := Nat.find hc0
    obtain ⟨d,hd⟩ : Can k := Nat.find_spec hc0
    by_cases h : k ≤ budget (m+1)
    · obtain ⟨ι⟩ := embed_of_card_le (A := Fin (3^k)) (B := Fin (3^budget (m+1)))
        (by rw [Nat.card_fin,Nat.card_fin]; exact Nat.pow_le_pow_right (by decide) h)
      exact ⟨_,hd.embed ι⟩
    let t := budget m + 1
    let l := k - t
    have htk : t*(m+1) < k := by
      rw [Nat.mul_comm]
      exact Nat.lt_of_not_ge h
    have ht : t ≤ k := le_trans (Nat.le_mul_of_pos_right t (Nat.succ_pos _)) htk.le
    obtain ⟨f,hf,hfl,hb'⟩ := reduce hT (Nat.pos_of_ne_zero hm)
      (show k = t+l by dsimp [l]; omega) htk hb hi hd
    let D' := fun b => D.restrict {x | f x = b} (hf.isClosed_fiber b)
    have hc' (b : Vec l) : ∃ g : G.V → Fin (3^budget m), (D' b).Sep u g := by
      have hle : D' b ≤ D := D.restrict_le _ _
      apply ih (D := D' b) _ (hi.mono hle) (hc.mono hle)
      intro x
      refine ⟨(hb x).1.subset (fun y hy => ⟨hy.1.1,hy.2⟩),?_⟩
      exact (ncard_le_ncard (t := {y ∈ D.fiber (T := T) u.p x | f y = b})
        (fun y hy => ⟨⟨hy.1.1,hy.2⟩,hy.1.2⟩)
        ((hb x).1.subset (fun y hy => hy.1))).trans (hb' b x)
    choose g hg using hc'
    let F := fun x => (f x, g (f x) x)
    have hF : D.Sep u F := by
      have hg' : IsLocallyConstant (fun x b => g b x) := lc_pi (fun i => (hg i).1)
      refine ⟨hf.comp₂ hg' (fun z h => (z,h z)),?_,?_⟩
      · intro a ha
        have haa : a ∈ (D' (f (G.t a))).e := ⟨ha,hfl a ha,rfl⟩
        dsimp [F]
        rw [hfl a ha, (hg _).2.1 a haa]
      · intro x hx y hy he he'
        have hxy := (Prod.mk.inj he').1
        have hgg := (Prod.mk.inj he').2
        change g (f x) x = g (f y) y at hgg
        change f x = f y at hxy
        rw [hxy] at hgg
        exact (hg _).2.2 x ⟨hx,hxy⟩ y ⟨hy,rfl⟩ he hgg
    obtain ⟨ι⟩ := embed_of_card_le (A := Vec l × Fin (3^budget m))
      (B := Fin (3^(l+budget m))) (by rw [Nat.card_prod,vec_card,Nat.card_fin,Nat.card_fin,pow_add])
    have hlow : k ≤ l+budget m := Nat.find_min' hc0 ⟨_,hF.embed ι⟩
    dsimp [l,t] at *
    omega

end EPPA.Graph.Part

end

noncomputable section
open Set Filter Topology
namespace EPPA.Graph.Part
variable {G T : Graph} {D U R : G.Part} {u : G.Map T} {A : Type}

namespace Zones
variable {h : D.Case u} (Z : Zones h) {J : Set G.E}
    {c : G.V → A}

def Knows (c : G.V → A) : Prop :=
  ∀ z ∈ h.P.v, ∀ z' ∈ h.P.v,
    c z.1 = c z'.1 → c z.2 = c z'.2 → Z.θ z = Z.θ z'

theorem code {ho : IsOpen J} (hc : (D.cut J ho).Sep u c) (i j : A) :
    ∃ d : G.V → Tri, IsLocallyConstant d ∧
      (∀ a ∈ (D.cut J ho).e, c (G.s a) = i ∨ c (G.s a) = j → d (G.s a) = d (G.t a)) ∧
      ∀ z ∈ h.P.v, c z.1 = i → c z.2 = j → d z.1 - d z.2 = Z.θ z := by
  classical
  let K := h.P.v ∩ {z : G.V × G.V | c z.1 = i ∧ c z.2 = j}
  have hk : IsCompact K := h.P.kv.inter_right
    (((hc.1.comp_continuous continuous_fst).isClosed_fiber i).inter
     ((hc.1.comp_continuous continuous_snd).isClosed_fiber j))
  obtain ⟨d,hd,hd'⟩ := descendLC hk continuous_fst Z.lc (by
    rintro ⟨x,y⟩ ⟨⟨_,hy,hp,_⟩,_,hcy⟩ ⟨r,s⟩ ⟨⟨_,hs,hq,_⟩,_,hcs⟩ he
    have eys : y = s := hc.2.2 _ hy _ hs (hp.symm.trans ((congrArg u.p he).trans hq))
      (hcy.trans hcs.symm)
    change x = r at he
    rw [he,eys])
  let g := fun x => if c x = i then d x else 0
  have hg : IsLocallyConstant g := lc_ite (hc.1.isClopen_fiber i) hd (lc_const 0)
  have heq (z : G.V × G.V) (hz : z ∈ h.P.v) (h1 : c z.1 = i) (h2 : c z.2 = j) :
      g z.1 - g z.2 = Z.θ z := by
    have hn : c z.2 ≠ i :=
      fun h => hz.2.2.2 (hc.2.2 _ hz.1 _ hz.2.1 hz.2.2.1 (h1.trans h.symm))
    dsimp [g]
    rw [if_pos h1, if_neg hn,sub_zero]
    exact hd' z ⟨hz,h1,h2⟩
  let L := (D.cut J ho).e ∩ {a | c (G.s a) = i ∨ c (G.s a) = j}
  have hl : IsCompact L := (D.cut J ho).ke.inter_right
    (lc_clopen (lc_eval (hc.1.comp_continuous G.cs) (fun z => z = i ∨ z = j))).isClosed
  let inc := fun a => g (G.t a) - g (G.s a)
  have hinc : IsLocallyConstant inc :=
    (hg.comp_continuous G.ct).comp₂ (hg.comp_continuous G.cs) (· - ·)
  have he (a) (ha : a ∈ L) (b) (hb : b ∈ L) (hp : u.q a = u.q b)
      (hne : a ≠ b) (hi : c (G.s a) = i) (hj : c (G.s b) = j) : inc a = inc b := by
    have hab : (a,b) ∈ h.P.e := ⟨ha.1.1,hb.1.1,hp,hne⟩
    have eq := ((heq _ (h.P.tgt hab) ((hc.2.1 _ ha.1).symm.trans hi)
      ((hc.2.1 _ hb.1).symm.trans hj)).trans (Z.flat _ hab).symm).trans
      (heq _ (h.P.src hab) hi hj).symm
    change g (G.t a) - g (G.t b) = g (G.s a) - g (G.s b) at eq
    apply sub_eq_zero.mp
    unfold inc
    rw [sub_sub_sub_comm,eq,sub_self]
  have hs : ∀ a ∈ L, ∀ b ∈ L, u.q a = u.q b → inc a = inc b := by
    intro a ha b hb hp
    by_cases hn : a = b
    · rw [hn]
    have hdif : c (G.s a) ≠ c (G.s b) := by
      intro e
      exact hn (h.eqp.inc.1 _ ha.1.1 _ hb.1.1 hp
        (hc.2.2 _ (D.src ha.1.1) _ (D.src hb.1.1) (by rw [u.src,u.src,hp]) e))
    rcases ha.2 with h1|h1 <;> rcases hb.2 with h2|h2
    · exact False.elim (hdif (h1.trans h2.symm))
    · exact he _ ha _ hb hp hn h1 h2
    · exact (he _ hb _ ha hp.symm (Ne.symm hn) h2 h1).symm
    · exact False.elim (hdif (h1.trans h2.symm))
  obtain ⟨r,hr,hr'⟩ := descendLC hl u.cq hinc hs
  obtain ⟨v,hv,hv'⟩ := h.pot.add _ oddTri r hr
  refine ⟨fun x => g x - v (u.p x),hg.comp₂ (hv.comp_continuous u.cp) (· - ·),?_,?_⟩
  · intro a ha hi
    dsimp only
    rw [u.src,u.tgt,hv',hr' a ⟨ha,hi⟩]
    unfold inc
    abel
  · intro z hz hi hj
    dsimp only
    rw [hz.2.2.1,sub_sub_sub_cancel_right]
    exact heq _ hz hi hj

abbrev More (A : Type) := A × (A → Tri) × (A → Tri)

theorem refine_color [Finite A] {ho : IsOpen J} (hc : (D.cut J ho).Sep u c) :
    ∃ F : G.V → More A, (D.cut J ho).Sep u F ∧ Z.Knows F := by
  classical
  choose d hd hf hg using Z.code hc
  let F : G.V → More A := fun x =>
    (c x,fun j => d (c x) j x,fun i => d i (c x) x)
  have hd' : IsLocallyConstant (fun x i j => d i j x) :=
    lc_pi fun i => lc_pi fun j => hd i j
  have hF : IsLocallyConstant F :=
    hc.1.comp₂ hd' (fun i f => (i,fun j => f i j,fun j => f j i))
  refine ⟨F,⟨hF,?_,fun x hx y hy he eq => hc.2.2 x hx y hy he (congrArg Prod.fst eq)⟩,?_⟩
  · intro a ha
    dsimp [F]
    rw [← hc.2.1 a ha]
    exact congrArg (Prod.mk _) (Prod.ext (funext (fun j => hf _ j a ha (Or.inl rfl)))
      (funext (fun j => hf j _ a ha (Or.inr rfl))))
  · intro z hz z' hz' e1 e2
    have i : c z.1 = c z'.1 := congrArg Prod.fst e1
    have j : c z.2 = c z'.2 := congrArg Prod.fst e2
    have h1 : d (c z.1) (c z.2) z.1 = d (c z'.1) (c z.2) z'.1 :=
      congrArg (fun x : More A => x.2.1 (c z.2)) e1
    have h2 : d (c z'.1) (c z.2) z.2 = d (c z'.1) (c z'.2) z'.2 :=
      congrArg (fun x : More A => x.2.2 (c z'.1)) e2
    rw [← hg _ _ z hz rfl rfl,← hg _ _ z' hz' rfl rfl,h1,i,h2,j]

theorem uniform :
    ∃ m, ∀ J, ∀ ho : IsOpen J, (D.e ∩ J).Nonempty →
      ∃ c : G.V → More (Fin (3 ^ budget m)), (D.cut J ho).Sep u c ∧ Z.Knows c := by
  obtain ⟨m,hm⟩ := h.eqp.bound
  refine ⟨m,?_⟩
  rintro J ho ⟨a,ha,hj⟩
  have hn : ¬D ≤ D.cut J ho := fun hh => (hh.2 ha).2 hj
  obtain ⟨n,f,hf⟩ := h.cut_color (D.cut_le J ho) hn
  have hb : (D.cut J ho).Bound u m := hm
  obtain ⟨c,hc⟩ := recolor h.pot hb (h.eqp.inc.mono (D.cut_le J ho)) hf
  exact Z.refine_color hc

end Zones

end EPPA.Graph.Part

end

noncomputable section

namespace EPPA

structure Aff where
  power : ZMod 3
  offset : ZMod 7

namespace Aff

theorem ext {g h : Aff}
    (hp : g.power = h.power) (ho : g.offset = h.offset) : g = h := by
  cases g
  cases h
  cases hp
  cases ho
  rfl

def scale (a : ZMod 3) : ZMod 7 := (2 : ZMod 7)^a.val
theorem scale_add : ∀ a b : ZMod 3, scale (a+b) = scale a * scale b := by decide
theorem scale_zero : scale 0 = 1 := by decide
def equiv : Aff ≃ ZMod 3 × ZMod 7 where
  toFun g := (g.power,g.offset)
  invFun x := ⟨x.1,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite Aff := Finite.of_injective _ equiv.injective

theorem odd : Odd (Nat.card Aff) := by
  rw [Nat.card_congr equiv, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card,
    Nat.card_eq_fintype_card, ZMod.card]
  decide

instance : Group Aff where
  mul g h := ⟨g.power+h.power,scale g.power * h.offset + g.offset⟩
  one := ⟨0,0⟩
  inv g := ⟨-g.power,-(scale (-g.power)*g.offset)⟩
  mul_assoc g h k := by
    apply Aff.ext
    · exact add_assoc _ _ _
    · change scale (g.power+h.power) * k.offset + (scale g.power*h.offset+g.offset) =
        scale g.power * (scale h.power*k.offset+h.offset) + g.offset
      rw [scale_add]
      ring
  one_mul g := by
    apply Aff.ext
    · exact zero_add _
    · change scale 0 * g.offset + 0 = _
      rw [scale_zero,one_mul,add_zero]
  mul_one g := by
    apply Aff.ext
    · exact add_zero _
    · change scale g.power * 0 + g.offset = _
      rw [mul_zero,zero_add]
  inv_mul_cancel g := by
    apply Aff.ext
    · exact neg_add_cancel _
    · exact add_neg_cancel _

instance : MulAction Aff (ZMod 7) where
  smul g x := scale g.power * x + g.offset
  one_smul x := by
    change scale 0 * x + 0 = x
    rw [scale_zero,one_mul,add_zero]
  mul_smul g h x := by
    change scale (g.power+h.power) * x + (scale g.power * h.offset + g.offset) =
      scale g.power * (scale h.power * x + h.offset) + g.offset
    rw [scale_add]
    ring

def around (x : ZMod 7) : Aff := ⟨1,-x⟩

theorem around_smul (x y : ZMod 7) : around x • y = 2*y-x := by
  change scale 1 * y + -x = _
  rw [show scale 1 = 2 by decide, sub_eq_add_neg]

theorem around_self (x : ZMod 7) : around x • x = x := by
  rw [around_smul,two_mul,add_sub_cancel_left]

theorem send_zero (u v : ZMod 7) (hu : u = 1 ∨ u = 2) (hv : v = 1 ∨ v = 2) :
    ∃ g : Aff, g • (0 : ZMod 7) = 0 ∧ g • u = v := by
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · exact ⟨1,one_smul _ _,one_smul _ _⟩
  · exact ⟨⟨1,0⟩,by decide,by decide⟩
  · exact ⟨⟨2,0⟩,by decide,by decide⟩
  · exact ⟨1,one_smul _ _,one_smul _ _⟩

end Aff
end EPPA

end

noncomputable section

open Set
namespace EPPA

namespace Travel

variable {A H X : Type} [Group H] [MulAction H X]

def Eligible (z : A → X) (g : H) :=
  ∀ i j, g • z i ≠ z i → g • z j ≠ z j → i = j

def Made (z : A → X) (g : H) :=
  ∃ l : List H, (∀ a ∈ l, Eligible z a) ∧ l.prod = g

theorem Made.one (z : A → X) : Made z (1:H) := ⟨[],by simp⟩

theorem Made.step {z : A → X} {g : H} (h : Eligible z g) : Made z g :=
  ⟨[g],by simpa using h,by simp⟩

theorem Made.mul {z : A → X} {g h : H} (hg : Made z g) (hh : Made z h) : Made z (g*h) := by
  obtain ⟨l,hl,rfl⟩ := hg
  obtain ⟨r,hr,rfl⟩ := hh
  exact ⟨l++r,fun a ha => (List.mem_append.mp ha).elim (hl a) (hr a),List.prod_append⟩

abbrev Row (A : Type) := Multiplicative (A → ZMod 3)
abbrev Space (A : Type) := Row A → ZMod 7
abbrev Team (A : Type) := Wr (Row A) Aff

instance [Finite A] : Finite (Row A) :=
  (inferInstance : Finite (A → ZMod 3))

def mark (i : A) : Space A := fun y => if y.toAdd i = 0 then 1 else 2

theorem odd_team (A : Type) [Finite A] : Odd (Nat.card (Team A)) := by
  apply Wr.odd _ Aff.odd
  change Odd (Nat.card (A → ZMod 3))
  rw [Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card]
  exact (by decide : Odd (3 : ℕ)).pow

theorem values (i : A) (y : Row A) : mark i y = 1 ∨ mark i y = 2 := by
  unfold mark
  split <;> simp

theorem nonzero (i : A) : mark i ≠ 0 := by
  intro he
  have e := congrFun he (1 : Row A)
  exact (by decide : (1 : ZMod 7) ≠ 0) (show (1 : ZMod 7) = 0 from e)

theorem swap (i j : A) : ∃ g : Team A, g • (0 : Space A) = 0 ∧ g • mark i = mark j := by
  choose a h0 h using fun y : Row A => Aff.send_zero _ _ (values i y) (values j y)
  refine ⟨⟨1,a⟩,?_,?_⟩
  · funext y
    exact h0 y
  · funext y
    rw [Wr.act]
    change a y • mark i (y*1) = mark j y
    rw [mul_one,h]

theorem shift_single {q : Row A} {i : A} (hq : ∀ j, j ≠ i → q.toAdd j = 0) :
    Made (@mark A) (Wr.shift Aff q) := by
  have hs (j : A) (hj : j ≠ i) : Wr.shift Aff q • mark j = mark j := by
    funext y
    rw [Wr.shift_act]
    change (if y.toAdd j + q.toAdd j = 0 then (1 : ZMod 7) else 2) = _
    rw [hq j hj, add_zero]
    rfl
  apply Made.step
  intro k l hk hl
  have ek : k = i := by_contra fun hn => hk (hs k hn)
  have el : l = i := by_contra fun hn => hl (hs l hn)
  exact ek.trans el.symm

variable [Finite A]

theorem shift_all (q : Row A) : Made (@mark A) (Wr.shift Aff q) := by
  classical
  let := Fintype.ofFinite A
  let d (j : A) : A → ZMod 3 := Pi.single j (q.toAdd j)
  have hfin (s : Finset A) : Made (@mark A) (Wr.shift Aff (Multiplicative.ofAdd (∑ j ∈ s, d j))) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact Made.one _
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj]
      change Made (@mark A) (Wr.shift Aff (Multiplicative.ofAdd (d j) *
        Multiplicative.ofAdd (∑ i ∈ s, d i)))
      rw [Wr.shift_mul]
      apply Made.mul _ ih
      apply shift_single (i := j)
      intro k hk
      exact Pi.single_eq_of_ne hk _
  have e : ∑ j, d j = q.toAdd := by
    funext i
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single i q.toAdd
  have hf := hfin Finset.univ
  rw [e] at hf
  exact hf

omit [Finite A] in
theorem loc_conj (y v : Row A) (a : Aff) :
    Wr.loc y a = Wr.shift Aff (y⁻¹*v) * Wr.loc v a * Wr.shift Aff ((y⁻¹*v)⁻¹) := by
  apply Wr.ext
  · change 1 = y⁻¹*v*1*(y⁻¹*v)⁻¹
    simp
  · funext r
    rw [Wr.row_mul,Wr.row_mul]
    have he : r*(y⁻¹*v) = v ↔ r = y := by
      rw [← mul_assoc, mul_eq_right, mul_inv_eq_one]
    simp [Wr.loc, Wr.shift]
    split_ifs <;> tauto

theorem loc_around (y : Row A) (r : ZMod 7) (hr : r = 1 ∨ r = 2) :
    Made (@mark A) (Wr.loc y (Aff.around r)) := by
  obtain ⟨v,hv⟩ : ∃ v : Row A, ∀ i : A, mark i v = r := by
    rcases hr with rfl|rfl
    · exact ⟨1,fun _ => rfl⟩
    · exact ⟨Multiplicative.ofAdd (fun _ : A => (1 : ZMod 3)),fun _ => rfl⟩
  rw [loc_conj y v]
  apply Made.mul _ (shift_all _)
  apply Made.mul (shift_all _)
  apply Made.step
  intro i j hn
  exfalso
  apply hn
  funext w
  rw [Wr.loc_act]
  split
  · subst w; rw [hv,Aff.around_self]
  · rfl

theorem local_zero (y : Row A) (r : ZMod 7) (hr : r = 1 ∨ r = 2) :
    ∃ g : Team A, Made (@mark A) g ∧ (∀ v : Space A, v y = r → (g • v) y = 0) ∧
      ∀ v : Space A, ∀ w, w ≠ y → (g • v) w = v w := by
  have h1 := loc_around y 1 (Or.inl rfl)
  have h2 := loc_around y 2 (Or.inr rfl)
  rcases hr with rfl|rfl
  · refine ⟨_,h2,fun v hv => ?_,fun v w hw => ?_⟩
    · rw [Wr.loc_act, if_pos rfl,hv]
      decide
    · rw [Wr.loc_act,if_neg hw]
  · refine ⟨_,(h2.mul h2).mul (h1.mul h1),fun v hv => ?_,fun v w hw => ?_⟩
    · simp only [mul_smul,Wr.loc_act,hv]
      decide
    · simp only [mul_smul,Wr.loc_act, if_neg hw]

theorem reach_zero (i : A) : ∃ l : List (Team A), (∀ g ∈ l, Eligible (@mark A) g) ∧
    l.prod • mark i = (0 : Space A) := by
  classical
  let := Fintype.ofFinite (Row A)
  have step (s : Finset (Row A)) : ∃ g : Team A, Made (@mark A) g ∧
      ∀ y, (g • mark i) y = if y ∈ s then 0 else mark i y := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨1, Made.one _, fun y => by simp⟩
    | @insert y s hy ih =>
      obtain ⟨g,hg,he⟩ := ih
      obtain ⟨a,ha,hzero,hfix⟩ := local_zero y _ (values i y)
      refine ⟨_,ha.mul hg,?_⟩
      intro w
      rw [mul_smul]
      by_cases hw : w = y
      · subst w
        rw [if_pos (Finset.mem_insert_self _ _)]
        exact hzero _ ((he y).trans (if_neg hy))
      · rw [hfix _ _ hw,he]
        simp [hw]
  obtain ⟨g,⟨l,hl,rfl⟩,he⟩ := step Finset.univ
  exact ⟨l,hl,funext (fun y => (he y).trans (if_pos (Finset.mem_univ _)))⟩

end Travel
end EPPA

end

noncomputable section
open Set
namespace EPPA.Travel
variable {A : Type}

def slot (j : ℕ) : ZMod 3 := if j % 2 = 0 then 1 else 2

theorem slot_ne (j : ℕ) : slot j ≠ 0 := by
  unfold slot
  split <;> decide

def Legal (S : A → ZMod 3 → Prop) (r : ZMod 3) (x y : Space A) : Prop :=
  ∃ g : Team A, g • x = y ∧ ∀ j, S j r → g • mark j = mark j

theorem stay (S : A → ZMod 3 → Prop) (r : ZMod 3) (x : Space A) :
    Legal S r x x := ⟨1,one_smul _ _,fun _ _ => one_smul _ _⟩

theorem step_pair {S : A → ZMod 3 → Prop} (hd : ∀ j, S j 1 → ¬ S j 2)
    {g : Team A} (hg : Eligible (@mark A) g) (x : Space A) :
    ∃ y, Legal S 1 x y ∧ Legal S 2 y (g • x) := by
  classical
  by_cases h : ∀ j, S j 1 → g • mark j = mark j
  · exact ⟨_,⟨g,rfl,h⟩,stay _ _ _⟩
  push Not at h
  obtain ⟨j,hj,hn⟩ := h
  refine ⟨x, stay _ _ _,g,rfl,?_⟩
  intro i hi
  by_contra he
  exact hd j hj ((hg i j he hn) ▸ hi)

theorem schedule {S : A → ZMod 3 → Prop} (hd : ∀ j, S j 1 → ¬ S j 2)
    {l : List (Team A)} (hl : ∀ g ∈ l, Eligible (@mark A) g)
    {n : ℕ} (h : l.length ≤ n) (x : Space A) :
    ∃ f : ℕ → Space A, f 0 = x ∧ f (2*n) = l.prod • x ∧
      ∀ j < 2*n, Legal S (slot j) (f j) (f (j+1)) := by
  classical
  induction l generalizing n with
  | nil => exact ⟨fun _ => x,rfl,by simp,fun _ _ => stay _ _ _⟩
  | cons g l ih =>
    have hle : l.length ≤ n-1 := by simp only [List.length_cons] at h; omega
    let k := 2*(n-1)
    have hsum : 2*n = k + 2 := by dsimp [k]; simp only [List.length_cons] at h; omega
    have h1 : slot k = 1 := if_pos (by dsimp [k]; omega)
    have h2 : slot (k+1) = 2 := if_neg (by dsimp [k]; omega)
    obtain ⟨f,hf,he,hf'⟩ := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) hle
    change f k = l.prod • x at he
    obtain ⟨y,hy,hg⟩ := step_pair hd (hl g List.mem_cons_self) (f k)
    let F j := if j ≤ k then f j else if j = k+1 then y else g • f k
    refine ⟨F,by simp [F,hf],?_,?_⟩
    · rw [hsum,List.prod_cons,mul_smul,← he]
      simp [F]
    intro j hj
    rw [hsum] at hj
    by_cases hlt : j < k
    · simpa only [F,if_pos hlt.le,if_pos (show j+1 ≤ k by omega)] using
        (show Legal S (slot j) (f j) (f (j+1)) from hf' j hlt)
    by_cases hje : j = k
    · subst j
      simpa [F,h1] using hy
    have ej : j = k+1 := by omega
    subst j
    simpa [F,h2] using hg

variable [Finite A]

theorem uniform_path (A : Type) [Finite A] :
    ∃ n, ∀ (S : A → A → ZMod 3 → Prop), (∀ i j, S i j 1 → ¬ S i j 2) →
      ∃ f : A → ℕ → Space A, (∀ i, f i 0 = mark i) ∧ (∀ i, f i (2*n) = 0) ∧
        ∀ i j, j < 2*n → Legal (S i) (slot j) (f i j) (f i (j+1)) := by
  classical
  choose l hl hg using (@reach_zero A _)
  obtain ⟨n,hn⟩ := (finite_range fun i => (l i).length).bddAbove
  refine ⟨n,fun S hd => ?_⟩
  choose f hs he hf using fun i =>
    schedule (hd i) (hl i) (n := n) (hn ⟨i,rfl⟩) (mark i)
  exact ⟨f, hs,fun i => (he i).trans (hg i),hf⟩

end EPPA.Travel

end

noncomputable section
open Set Filter Topology
namespace EPPA.Graph.Part
variable {G T : Graph} {D U R : G.Part} {u : G.Map T} {A : Type}

theorem transport {H X : Type} [Group H] [Finite H] [MulAction H X]
    (hT : T.OddPot) (hH : Odd (Nat.card H)) (hc : D.Conn)
    {v : G.V → X} (hv : IsLocallyConstant v)
    (he : ∀ e, ∃ g : H, ∀ a ∈ D.e, u.q a = e → g • v (G.s a) = v (G.t a))
    {x y} (hx : x ∈ D.v) (hy : y ∈ D.v) (heq : u.p x = u.p y) : v x = v y := by
  obtain ⟨f,hf,h⟩ := chooseLiftLC D.ke u.cq
    (fun a (g : H) => g • v (G.s a) = v (G.t a))
    (fun g => (hv.comp_continuous G.cs).comp₂ (hv.comp_continuous G.ct)
      (fun x y => g • x = y)) he
  obtain ⟨p,hp,hp'⟩ := hT H hH f hf
  have hl := (hp.comp_continuous u.cp).comp₂ hv (fun g x => g⁻¹ • x)
  have hflat : D.Flat (fun x => (p (u.p x))⁻¹ • v x) := by
    intro a ha
    dsimp only
    rw [u.src,u.tgt,hp',mul_inv_rev,mul_smul,← h a ha,inv_smul_smul]
  have hh : (p (u.p x))⁻¹ • v x = (p (u.p y))⁻¹ • v y := hc.eq hl hflat hx hy
  rw [heq] at hh
  exact smul_left_cancel _ hh

namespace Zones
open Travel
variable {h : D.Case u} {Z : Zones h} {n : ℕ} {a : G.E} {f : G.V → ℕ}
    {J : Set G.E} (p : Z.Prepared slot n a f J)

theorem alone {b : G.E} {j : ℕ} (hb : b ∈ D.e ∩ Z.J (slot j))
    (hne : f (G.s b) ≠ f (G.t b))
    {d : G.E} (hd : d ∈ D.e) (he : u.q d = u.q b) (hne' : d ≠ b)
    (hlev : Z.Level a slot n f) : f (G.s d) = 0 ∧ f (G.t d) = 0 := by
  have heq : f (G.s d) = f (G.t d) := by
    by_contra hh
    obtain ⟨k,_,hk,_⟩ := hlev.step d hd hh
    have hkj := Z.diff ⟨hd,hk⟩ hb he
    exact hne' (Z.unq (slot j) ⟨hd,hkj ▸ hk⟩ hb he)
  have hbd : (b,d) ∈ h.P.e := ⟨hb.1,hd,he.symm,Ne.symm hne'⟩
  have htag := Z.value hb hd he.symm (Ne.symm hne')
  have hs : f (G.s d) = 0 := by
    by_contra hds
    apply slot_ne j
    by_cases hbs : f (G.s b) = 0
    · have hbt : f (G.t b) ≠ 0 := fun hh => hne (hbs.trans hh.symm)
      have hdt : f (G.t d) ≠ 0 := heq ▸ hds
      exact htag.symm.trans ((Z.flat _ hbd).trans (hlev.safe _ (h.P.tgt hbd) hbt hdt))
    · exact htag.symm.trans (hlev.safe _ (h.P.src hbd) hbs hds)
  exact ⟨hs,heq.symm.trans hs⟩

def spect (Z : Zones h) (c : G.V → A) (i k : A) (r : Tri) :=
  ∃ z ∈ h.P.v, c z.1 = i ∧ c z.2 = k ∧ Z.θ z = r

theorem spect_disjoint {c : G.V → A} (hk : Z.Knows c) (i k) :
    Z.spect c i k 1 → ¬ Z.spect c i k 2 := by
  rintro ⟨z,hz,h1,h2,e1⟩ ⟨z',hz',h1',h2',e2⟩
  exact (by decide : (1 : Tri) ≠ 2)
    (e1.symm.trans ((hk _ hz _ hz' (h1.trans h1'.symm) (h2.trans h2'.symm)).trans e2))

variable {c : G.V → A} {v : A → ℕ → Space A}

theorem crossing {i : A} {j r s : ℕ} (hl : Legal (Z.spect c i) (slot j) (v i j) (v i (j+1)))
    (h : r = j ∧ s = j+1 ∨ r = j+1 ∧ s = j) :
    Legal (Z.spect c i) (slot j) (v i r) (v i s) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hl
  obtain ⟨g,hg,hf⟩ := hl
  exact ⟨g⁻¹,inv_smul_eq_iff.mpr hg.symm,fun k hk => inv_smul_eq_iff.mpr (hf _ hk).symm⟩

include p in
theorem cross_fiber (hc : (D.cut J p.op).Sep u c)
    (hs : ∀ i, v i 0 = mark i) (ht : ∀ i, v i n = 0)
    (hm : ∀ i j, j < n → Legal (Z.spect c i) (slot j) (v i j) (v i (j+1)))
    (e : T.E) : ∃ g : Team A, ∀ b ∈ D.e, u.q b = e →
      g • v (c (G.s b)) (f (G.s b)) = v (c (G.t b)) (f (G.t b)) := by
  classical
  by_cases hd : ∃ b ∈ D.e ∩ J, u.q b = e
  · obtain ⟨b,hb,rfl⟩ := hd
    obtain ⟨g,h0,hg⟩ := swap (c (G.s b)) (c (G.t b))
    refine ⟨g,?_⟩
    intro d hde he
    by_cases hdb : d = b
    · subst d
      rw [(p.lo b hb).1,(p.lo b hb).2,hs,hs,hg]
    · obtain ⟨h1,h2⟩ := p.hi b hb d hde he hdb
      rw [h1,h2,ht,ht,h0]
  have hflat (b) (hb : b ∈ D.e) (he : u.q b = e) : c (G.s b) = c (G.t b) :=
    hc.2.1 b ⟨hb,fun hj => hd ⟨b,⟨hb,hj⟩,he⟩⟩
  by_cases hl : ∃ b ∈ D.e, u.q b = e ∧ f (G.s b) ≠ f (G.t b)
  · obtain ⟨b,hb,rfl,hn⟩ := hl
    obtain ⟨j,hj,hjb,hcross⟩ := p.level.step b hb hn
    obtain ⟨g,hg,hfix⟩ := crossing (hm (c (G.s b)) j hj) hcross
    refine ⟨g,?_⟩
    intro d hde he
    rw [← hflat d hde he]
    by_cases hdb : d = b
    · subst d
      exact hg
    · obtain ⟨h1,h2⟩ := alone ⟨hb,hjb⟩ hn hde he hdb p.level
      rw [h1,h2,hs]
      exact hfix _ ⟨(G.s b,G.s d),h.P.src (a := (b,d)) ⟨hb,hde,he.symm,Ne.symm hdb⟩,
        rfl,rfl,Z.value ⟨hb,hjb⟩ hde he.symm (Ne.symm hdb)⟩
  · refine ⟨1,?_⟩
    intro b hb he
    have hv : f (G.s b) = f (G.t b) := by_contra fun hn => hl ⟨b,hb,he,hn⟩
    rw [one_smul,hflat _ hb he,hv]

theorem contradiction (Z : Zones h) : False := by
  classical
  obtain ⟨m,hm⟩ := Z.uniform
  let A := More (Fin (3^budget m))
  obtain ⟨n,hn⟩ := uniform_path A
  obtain ⟨a,f,J,p⟩ := Z.prepare slot (2*n) slot_ne
  obtain ⟨c,hc,hk⟩ := hm J p.op ⟨a,p.at0⟩
  obtain ⟨v,hs,ht,hv⟩ := hn (Z.spect c) (spect_disjoint hk)
  let F := fun x => v (c x) (f x)
  have hF : IsLocallyConstant F := hc.1.comp₂ p.level.lc v
  obtain ⟨b,hb,he,hne⟩ := h.double h.pot p.at0.1
  have hh : F (G.s b) = F (G.s a) := transport (u := u) h.pot (odd_team A) h.conn hF
    (cross_fiber p hc hs ht hv) (D.src hb) (D.src p.at0.1) (by rw [u.src,u.src,he])
  dsimp [F] at hh
  rw [(p.hi a p.at0 b hb he hne).1,ht,p.level.start,hs] at hh
  exact nonzero _ hh.symm

end Zones

theorem lifting (hT : T.OddPot) (h : D.Equipped u) (hp : D.PairOK u) :
    ∃ (n : ℕ) (c : G.V → Fin n), D.Sep u c := by
  rcases sep_or_minimal h with hg|⟨R,hr,hm⟩
  · exact hg
  · have he : R.Case u := ⟨hm,hT,hp.mono hr⟩
    obtain ⟨Z⟩ := he.zones
    exact False.elim Z.contradiction

end EPPA.Graph.Part

end

noncomputable section

open Set EPPA.Product EPPA.Graph.Part
open scoped Pointwise
namespace EPPA.Tournament
variable {A : Type} [Finite A] {r : A → A → Prop} {k : ℕ}
  {R : (liftG r).sq.Part} {B : Set A}

theorem charts_on (he : R.e ⊆ mates (layer r k).e (down r).q) (hc : R.Conn)
    {x} (hx : x ∈ R.v) (hb : B = unionL x) (hn : B.Nonempty) :
    ∃ d : Set A → A → B, ∀ z ∈ R.v, Chart r B (unionL z) (d (unionL z)) := by
  classical
  have hf : R.Flat (fun z => HasChart r B (unionL z)) := by
    intro a ha
    obtain ⟨hs,ht,_⟩ := pair_step (he ha)
    dsimp only
    rw [ht]
    exact has_step a.1.1.2 hs B
  have he' (s) : ∃ d : A → B, HasChart r B s → Chart r B s d := by
    by_cases h : HasChart r B s
    · obtain ⟨d,hd⟩ := h
      exact ⟨d,fun _ => hd⟩
    · exact ⟨fun _ => hn.to_subtype.some,fun hh => False.elim (h hh)⟩
  choose d hd using he'
  refine ⟨d,fun z hz => hd _ ?_⟩
  have heq : HasChart r B (unionL z) = HasChart r B (unionL x) :=
    hc.eq (lc_eval union_lc (HasChart r B)) hf hz hx
  rw [heq,← hb]
  exact has_self r hn

def code (d : Set A → A → B) (z : (liftG r).sq.V) : Set B × Set B :=
  (d (unionL z) '' z.1.2,d (unionL z) '' z.2.2)

theorem code_lc (d : Set A → A → B) : IsLocallyConstant (code (r := r) d) :=
  pair_lc fun s t => (d (s ∪ t) '' s,d (s ∪ t) '' t)

theorem code_step (he : R.e ⊆ mates (layer r k).e (down r).q)
    (hu : ∀ {x y}, x ∈ R.v → y ∈ R.v → x.1.1 = y.1.1 → unionL x = unionL y)
    {d : Set A → A → B} (hd : ∀ z ∈ R.v, Chart r B (unionL z) (d (unionL z)))
    (e : (base (Req r)).E) :
    ∃ g : aut (onSet r B), ∀ a ∈ R.e, (pairDown r).q a = e →
      g • code d ((liftG r).sq.s a) = code d ((liftG r).sq.t a) := by
  classical
  by_cases hex : ∃ a ∈ R.e, (pairDown r).q a = e
  case neg => exact ⟨1,fun a ha he => False.elim (hex ⟨a,ha,he⟩)⟩
  obtain ⟨a,ha,rfl⟩ := hex
  obtain ⟨hs,ht,_⟩ := pair_step (he ha)
  have hm := hd _ (R.tgt ha)
  rw [ht] at hm
  obtain ⟨g,hg⟩ := change_coordinates (hd _ (R.src ha))
    ((chart_step a.1.1.2 hs).mp hm)
  refine ⟨g,?_⟩
  intro b hb hp
  obtain ⟨_,htb,hb2⟩ := pair_step (he hb)
  have hsrc := hu (R.src hb) (R.src ha) (congrArg (base (Req r)).s hp)
  have hperm : b.1.1.2 = a.1.1.2 := congrArg Prod.snd hp
  have htb1 : ((liftG r).sq.t b).1.2 = b.1.1.2.perm '' ((liftG r).sq.s b).1.2 := rfl
  have h1 : ((liftG r).sq.s b).1.2 ⊆ unionL ((liftG r).sq.s a) :=
    subset_union_left.trans (le_of_eq hsrc)
  have h2 : ((liftG r).sq.s b).2.2 ⊆ unionL ((liftG r).sq.s a) :=
    subset_union_right.trans (le_of_eq hsrc)
  unfold code
  rw [htb,htb1,hb2,hsrc,hperm,image_image,image_image]
  exact Prod.ext (hg _ h1) (hg _ h2)

theorem layer_pair (hr : IsTournament r)
    (ih : ∀ l, k < l → l ≤ Nat.card A → GoodLayer r l) :
    (layer r k).PairOK (down r) := by
  intro R hv he hc x hx y hy hp
  have hu := fun {a b} (ha : a ∈ R.v) (hb : b ∈ R.v) =>
    union_unique ih hv he hc ha hb
  have hn : (unionL x).Nonempty :=
    (ncard_pos (Set.toFinite _)).mp (Nat.zero_lt_of_lt (larger (hv hx)))
  obtain ⟨d,hd⟩ := charts_on he hc hx rfl hn
  have hcode := transport (u := pairDown r) (base_potential (Req r))
    (odd_aut (onSet_tournament hr (unionL x))) hc (code_lc d)
    (code_step he hu hd) hx hy hp
  have hi := (hd _ hx).inj
  have heu := hu hx hy hp
  unfold code at hcode
  rw [← heu] at hcode
  have h1 := hi.image_eq_image_iff (s₁ := x.1.2) (s₂ := y.1.2)
    subset_union_left (subset_union_left.trans (le_of_eq heu.symm))
  have h2 := hi.image_eq_image_iff (s₁ := x.2.2) (s₂ := y.2.2)
    subset_union_right (subset_union_right.trans (le_of_eq heu.symm))
  have hp' : x.2.1 = y.2.1 := (hv hx).2.2.1.symm.trans (hp.trans (hv hy).2.2.1)
  exact Prod.ext (Prod.ext hp (h1.mp (congrArg Prod.fst hcode)))
    (Prod.ext hp' (h2.mp (congrArg Prod.snd hcode)))

theorem all_layers (hr : IsTournament r) (k : ℕ) : GoodLayer r k := by
  suffices ∀ m l, Nat.card A - l = m → GoodLayer r l from this _ _ rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro l h
    refine lifting (base_potential _) (layer_equipped r l) (layer_pair hr ?_)
    intro j hj hle
    exact ih (Nat.card A - j) (by omega) j rfl

end EPPA.Tournament

end

noncomputable section

open Set
namespace EPPA.Tournament
variable {A B Q : Type} {r : A → A → Prop}

theorem no_swap [Group Q] [MulAction Q B] (hq : Odd (Nat.card Q))
    (g : Q) {x y : B} (hx : g • x = y) (hy : g • y = x) : x = y := by
  have h (m : ℕ) : g ^ (2*m) • x = x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ,pow_add,mul_smul,pow_two,mul_smul,hx,hy,ih]
  obtain ⟨k,hk⟩ := hq
  have hg : g ^ (2*k+1) = 1 := by rw [← hk,pow_card_eq_one']
  calc
    x = g ^ (2*k+1) • x := by rw [hg,one_smul]
    _ = y := by rw [pow_succ',mul_smul,h k,hx]

theorem invariant [Finite B] (Q : Type) [Group Q] [MulAction Q B]
    (hq : Odd (Nat.card Q)) :
    ∃ s : B → B → Prop, IsTournament s ∧ ∀ (g : Q) (x y : B), s (g • x) (g • y) ↔ s x y := by
  obtain ⟨c,hc⟩ := Countable.exists_injective_nat (Set (B × B))
  let l (x y : B) := c (MulAction.orbit Q (x,y))
  have hl (g : Q) (x y : B) : l (g • x) (g • y) = l x y :=
    congrArg c (MulAction.orbit_smul g (x,y))
  refine ⟨fun x y => l x y < l y x,⟨fun _ => lt_irrefl _,fun h => lt_asymm h,?_⟩,?_⟩
  · intro x y hxy
    refine lt_or_gt_of_ne fun he => ?_
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbit_eq_iff.mp (hc he))
    exact hxy (no_swap hq g (congrArg Prod.snd hg) (congrArg Prod.fst hg))
  · intro g x y
    dsimp only
    rw [hl,hl]

theorem request_pair (hr : IsTournament r) {a b c d : A} (hab : r a b) (hcd : r c d) :
    ∃ p : Req r, a ∈ p.dom ∧ b ∈ p.dom ∧ p.perm a = c ∧ p.perm b = d := by
  have hi {x y : A} (h : r x y) : Function.Injective (fun i : Bool => if i then x else y) := by
    have hn : x ≠ y := by rintro rfl; exact hr.irrefl _ h
    intro i j
    cases i <;> cases j <;> simp [hn,hn.symm]
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair _ _ (hi hab) (hi hcd)
  have ha : p a = c := hp true
  have hb : p b = d := hp false
  refine ⟨⟨{a,b},p,?_⟩,by simp,by simp,ha,hb⟩
  intro x hx y hy
  simp only [mem_insert_iff,mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp only [ha,hb,hr.irrefl _,hab,hcd,hr.asymm hab,hr.asymm hcd]

variable [Group Q] [MulAction Q B]

def Realizes (Q : Type) [Group Q] [MulAction Q B] (r : A → A → Prop) (i : A → B) :=
  ∀ p : Req r, ∃ g : Q, ∀ a ∈ p.dom, g • i a = i (p.perm a)

theorem orient_marks [Finite B] (hr : IsTournament r) (hq : Odd (Nat.card Q))
    {i : A → B} (hi : Function.Injective i) (h : Realizes Q r i) :
    ∃ s : B → B → Prop, IsTournament s ∧ (∀ a b, s (i a) (i b) ↔ r a b) ∧
      ∀ (g : Q) (x y : B), s (g • x) (g • y) ↔ s x y := by
  obtain ⟨s,hs,ha⟩ := invariant (B := B) Q hq
  have lift {t : B → B → Prop} (ht : IsTournament t) (hf : ∀ a b, r a b → t (i a) (i b)) :
      ∀ a b, t (i a) (i b) ↔ r a b := by
    intro a b
    refine ⟨fun hab => ?_,hf a b⟩
    have hne : a ≠ b := by rintro rfl; exact ht.irrefl _ hab
    exact (hr.total hne).resolve_right fun hba => ht.asymm hab (hf b a hba)
  by_cases hall : ∀ a b, r a b → s (i a) (i b)
  · exact ⟨s,hs,lift hs hall,ha⟩
  push Not at hall
  obtain ⟨a,b,hab,hbad⟩ := hall
  have hn : a ≠ b := by rintro rfl; exact hr.irrefl _ hab
  have hba := (hs.total (hi.ne hn)).resolve_left hbad
  have ht : IsTournament (fun x y => s y x) :=
    ⟨hs.irrefl,fun h => hs.asymm h,fun h => hs.total (Ne.symm h)⟩
  refine ⟨_,ht,lift ht ?_,fun g x y => ha g y x⟩
  intro c d hcd
  obtain ⟨p,h1,h2,h3,h4⟩ := request_pair hr hab hcd
  obtain ⟨g,hg⟩ := h p
  have hh := (ha g (i b) (i a)).mpr hba
  rwa [hg b h2,hg a h1,h3,h4] at hh

end EPPA.Tournament

end

noncomputable section

open Set EPPA.Product
namespace EPPA
namespace Tournament
variable {A : Type} [Finite A] {r : A → A → Prop}

theorem table (hr : IsTournament r) :
    ∃ (n : ℕ) (s : Finset (Index (Req r))) (w : A → slot s → Fin n),
      Function.Injective w ∧ ∀ p : Req r, ∀ a ∈ p.dom, ∀ q : slot s,
        w a q = w (p.perm a) (q * proj s (gen p)) := by
  obtain ⟨n,c,hl,hf,hi⟩ := all_layers hr 1
  let f : Point (Req r) → A → Fin n := fun x a => c (x,{a})
  have hfl : IsLocallyConstant f :=
    lc_pi fun _ => hl.comp_continuous (continuous_id.prodMk continuous_const)
  obtain ⟨s,t,ht⟩ := factors hfl
  refine ⟨n,s,fun a q => t q a,?_,?_⟩
  · intro a b hab
    have he : f 1 a = f 1 b := by
      rw [ht]
      exact congrFun hab _
    have hh := hi (1,{a}) (ncard_singleton a) (1,{b}) (ncard_singleton b) rfl he
    exact singleton_eq_singleton_iff.mp (congrArg Prod.snd hh)
  · intro p a ha q
    obtain ⟨x,rfl⟩ := proj_onto s q
    have hh := hf ((x,p),{a}) ⟨ncard_singleton _,singleton_subset_iff.mpr ha⟩
    change c (x,{a}) = c (step x p,p.perm '' {a}) at hh
    rw [image_singleton] at hh
    change f x a = f (step x p) (p.perm a) at hh
    rw [ht,ht,proj_step] at hh
    exact hh

def shift (Q X : Type) [Group Q] : MulAction Q (Q → X) where
  smul g w := fun q => w (q*g)
  one_smul w := funext fun x => congrArg w (mul_one x)
  mul_smul g h w := funext fun x => congrArg w (mul_assoc x g h).symm

end Tournament

open Tournament

theorem finite_tournament_eppa {A : Type} [Finite A] (r : A → A → Prop)
    (hr : IsTournament r) :
    ∃ (B : Type) (_ : Finite B) (s : B → B → Prop) (i : A ↪ B),
      IsTournament s ∧ (∀ x y, s (i x) (i y) ↔ r x y) ∧
      ∀ (U V : Set A) (f : U ≃ V),
        (∀ x y : U, r x.val y.val ↔ r (f x).val (f y).val) →
        ∃ g : Equiv.Perm B, (∀ x y, s (g x) (g y) ↔ s x y) ∧
          ∀ x : U, g (i x.val) = i (f x).val := by
  obtain ⟨n,S,w,hi,hw⟩ := table hr
  let : MulAction (slot S) (slot S → Fin n) := shift (slot S) (Fin n)
  have act : Realizes (slot S) r w := by
    intro p
    refine ⟨(proj S (gen p))⁻¹,fun a ha => funext fun q => ?_⟩
    have h := hw p a ha (q * (proj S (gen p))⁻¹)
    rw [inv_mul_cancel_right] at h
    exact h
  obtain ⟨s,hs,he,hact⟩ := orient_marks hr (odd_slot S) hi act
  refine ⟨slot S → Fin n,inferInstance,s,⟨w,hi⟩,hs,he,?_⟩
  intro U V f hf
  obtain ⟨p,hU,hp⟩ := request U V f hf
  obtain ⟨g,hg⟩ := act p
  refine ⟨MulAction.toPerm g,hact g,?_⟩
  intro x
  exact (hg x.val (hU.symm ▸ x.property)).trans (congrArg w (hp x))

end EPPA

end

namespace TournamentEPPA

theorem toEPPA {A : Type} {r : A → A → Prop} (h : IsTournament r) : EPPA.IsTournament r := by
  refine ⟨h.1, ?_, ?_⟩
  · intro x y hxy
    exact (h.2 x y (by rintro rfl; exact h.1 _ hxy)).mp hxy
  · intro x y hne
    exact or_iff_not_imp_right.mpr (h.2 x y hne).mpr

theorem ofEPPA {A : Type} {r : A → A → Prop} (h : EPPA.IsTournament r) : IsTournament r := by
  refine ⟨h.irrefl, ?_⟩
  intro x y hne
  exact ⟨h.asymm, fun h' => (h.total hne).resolve_right h'⟩

end TournamentEPPA
open TournamentEPPA

theorem solution {A : Type} [Finite A] (r : A → A → Prop)
    (hr : IsTournament r) :
    ∃ (B : Type) (_ : Finite B) (s : B → B → Prop) (e : A ↪ B),
      IsTournament s ∧ (∀ x y, s (e x) (e y) ↔ r x y) ∧ ExtendsAll r s e := by
  obtain ⟨B, hB, s, e, hs, hi, ext⟩ := EPPA.finite_tournament_eppa r (toEPPA hr)
  refine ⟨B, hB, s, e, ofEPPA hs, hi, ?_⟩
  intro D p hp
  exact ext D (Set.range p) (Equiv.ofInjective p p.injective) hp

namespace TournamentEPPA

theorem finite_tournament_eppa {A : Type} [Finite A] (r : A → A → Prop)
    (hr : IsTournament r) :
    ∃ (B : Type) (_ : Finite B) (s : B → B → Prop) (e : A ↪ B),
      IsTournament s ∧ (∀ x y, s (e x) (e y) ↔ r x y) ∧ ExtendsAll r s e := by
  exact solution r hr

end TournamentEPPA

theorem bridge : type_of% @OMA.S_eppa_finite_tournaments.main := by
  classical
  intro n A
  obtain ⟨B, hB, s, e, hs, he, ext⟩ :=
    TournamentEPPA.finite_tournament_eppa A.r ⟨A.irrefl, A.total⟩
  letI : Finite B := hB
  letI : Fintype B := Fintype.ofFinite B
  let k := Fintype.equivFin B
  refine ⟨Fintype.card B, ⟨fun i j => s (k.symm i) (k.symm j), ?_, ?_⟩,
    e.trans k.toEmbedding, ?_, ?_⟩
  · intro i
    exact hs.1 _
  · intro i j hij
    exact hs.2 _ _ (fun h => hij (k.symm.injective h))
  · intro i j
    simpa [Function.Embedding.trans_apply] using (he i j).symm
  · intro f hf
    let D : Set (Fin n) := {i | ∃ a, f i = some a}
    let p : D → Fin n := fun i => Classical.choose i.property
    have hp (i : D) : f i.val = some (p i) := Classical.choose_spec i.property
    have hpinj : Function.Injective p := by
      intro i j h
      exact Subtype.ext ((hf _ _ _ _ (hp i) (hp j)).1.mp h)
    obtain ⟨g, hg, hge⟩ := ext D ⟨p, hpinj⟩
      (fun i j => (hf _ _ _ _ (hp i) (hp j)).2)
    refine ⟨k.symm.trans (g.trans k), ?_, ?_⟩
    · intro i j
      simpa using (hg (k.symm i) (k.symm j)).symm
    · intro i a h
      let x : D := ⟨i, a, h⟩
      have hpa : p x = a := Option.some.inj ((hp x).symm.trans h)
      simpa [x, hpa, Function.Embedding.trans_apply] using congrArg k (hge x)

end OMA.P_eppa_finite_tournaments

theorem OMA.solution : type_of% @OMA.S_eppa_finite_tournaments.main :=
  OMA.P_eppa_finite_tournaments.bridge
