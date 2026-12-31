import OMAStatements.S_mo_29962
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_29962

namespace OMA.P29962

theorem emHom_ext {C : SmallCat} {T : Monad C} {A B : EMAlg T} (f g : EMHom A B)
    (h : f.val = g.val) : f = g := by
  cases f; cases g; cases h; rfl

theorem eta_eq_map_eta {C : SmallCat} (T : Monad C) (hT : IsIdempotentMonad T) (X : C.Obj) :
    T.eta (T.obj X) = T.map (T.eta X) := by
  obtain ⟨g, h1, h2⟩ := hT X
  have a1 : T.eta (T.obj X) = g := by
    calc T.eta (T.obj X) = C.comp (T.eta (T.obj X)) (C.comp (T.mu X) g) := by rw [h1, C.comp_id]
      _ = g := by rw [← C.comp_assoc, T.mu_eta_left, C.id_comp]
  have a2 : T.map (T.eta X) = g := by
    calc T.map (T.eta X) = C.comp (T.map (T.eta X)) (C.comp (T.mu X) g) := by rw [h1, C.comp_id]
      _ = g := by rw [← C.comp_assoc, T.mu_eta_right, C.id_comp]
  rw [a1, a2]

theorem alg_eta_inv {C : SmallCat} (T : Monad C) (hT : IsIdempotentMonad T) (A : EMAlg T) :
    C.comp A.alg (T.eta A.carrier) = C.id (T.obj A.carrier) := by
  rw [T.eta_nat, eta_eq_map_eta T hT, ← T.map_comp, A.alg_eta, T.map_id]

theorem essSurj_of_idem {C : SmallCat} (T : Monad C) (hT : IsIdempotentMonad T) :
    IsEssSurj (comparisonFunctor T) := by
  intro A
  refine ⟨A.carrier, ⟨⟨⟨A.alg, A.alg_mu.symm⟩, ⟨T.eta A.carrier, ?_⟩, ?_, ?_⟩⟩⟩
  · change C.comp A.alg (T.eta A.carrier) = C.comp (T.map (T.eta A.carrier)) (T.mu A.carrier)
    rw [T.mu_eta_right, alg_eta_inv T hT A]
  · apply emHom_ext
    exact alg_eta_inv T hT A
  · apply emHom_ext
    exact A.alg_eta

theorem K_faithful {C : SmallCat} (T : Monad C) {X Y : C.Obj} (f g : C.Hom X (T.obj Y))
    (h : (comparisonFunctor T).map (X := X) (Y := Y) f = (comparisonFunctor T).map g) : f = g := by
  have hv : C.comp (T.map f) (T.mu Y) = C.comp (T.map g) (T.mu Y) := congrArg EMHom.val h
  have key : ∀ k : C.Hom X (T.obj Y), C.comp (T.eta X) (C.comp (T.map k) (T.mu Y)) = k := by
    intro k
    rw [← C.comp_assoc, ← T.eta_nat, C.comp_assoc, T.mu_eta_left, C.comp_id]
  rw [← key f, hv, key g]

theorem K_full {C : SmallCat} (T : Monad C) {X Y : (kleisliCat T).Obj}
    (h : EMHom ((comparisonFunctor T).obj X) ((comparisonFunctor T).obj Y)) :
    ∃ f : C.Hom X (T.obj Y), (comparisonFunctor T).map (X := X) (Y := Y) f = h := by
  refine ⟨C.comp (T.eta X) h.val, emHom_ext _ _ ?_⟩
  have hc : C.comp (T.mu X) h.val = C.comp (T.map h.val) (T.mu Y) := h.comm
  change C.comp (T.map (C.comp (T.eta X) h.val)) (T.mu Y) = h.val
  have e := T.map_comp (T.eta X) h.val
  rw [e]
  exact (C.comp_assoc _ _ _).trans ((congrArg (C.comp _) hc.symm).trans
    ((C.comp_assoc _ _ _).symm.trans
      ((congrArg (fun z => C.comp z _) (T.mu_eta_right X)).trans (C.id_comp _))))


section Transfer

variable {C D : SmallCat}

theorem iso_inv_hom_assoc {X Y : D.Obj} (i : Iso (C := D) X Y) {Z : D.Obj} (f : D.Hom Y Z) :
    D.comp i.inv (D.comp i.hom f) = f := by
  rw [← D.comp_assoc, i.inv_hom_id, D.id_comp]

theorem iso_hom_inv_assoc {X Y : D.Obj} (i : Iso (C := D) X Y) {Z : D.Obj} (f : D.Hom X Z) :
    D.comp i.hom (D.comp i.inv f) = f := by
  rw [← D.comp_assoc, i.hom_inv_id, D.id_comp]

theorem iso_cancel_left {X Y : D.Obj} (i : Iso (C := D) X Y) {Z : D.Obj} {f g : D.Hom Y Z}
    (h : D.comp i.hom f = D.comp i.hom g) : f = g := by
  rw [← iso_inv_hom_assoc i f, h, iso_inv_hom_assoc]

def isoRefl (X : D.Obj) : Iso (C := D) X X :=
  ⟨D.id X, D.id X, D.id_comp _, D.id_comp _⟩

def isoSymm {X Y : D.Obj} (i : Iso (C := D) X Y) : Iso (C := D) Y X :=
  ⟨i.inv, i.hom, i.inv_hom_id, i.hom_inv_id⟩

def IsFull (F : Functor C D) : Prop :=
  ∀ (X Y : C.Obj) (h : D.Hom (F.obj X) (F.obj Y)), ∃ f : C.Hom X Y, F.map f = h

def IsFaithful (F : Functor C D) : Prop :=
  ∀ (X Y : C.Obj) (f g : C.Hom X Y), F.map f = F.map g → f = g

theorem prod_iso {P X Y X' Y' : D.Obj} {p₁ : D.Hom P X} {p₂ : D.Hom P Y}
    (hP : IsProductCone D P X Y p₁ p₂) (iX : Iso (C := D) X X') (iY : Iso (C := D) Y Y') :
    IsProductCone D P X' Y' (D.comp p₁ iX.hom) (D.comp p₂ iY.hom) := by
  intro Z f g
  obtain ⟨h, h1, h2, hu⟩ := hP Z (D.comp f iX.inv) (D.comp g iY.inv)
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [← D.comp_assoc, h1, D.comp_assoc, iX.inv_hom_id, D.comp_id]
  · rw [← D.comp_assoc, h2, D.comp_assoc, iY.inv_hom_id, D.comp_id]
  · intro h' e1 e2
    apply hu
    · rw [← e1, D.comp_assoc, D.comp_assoc, iX.hom_inv_id, D.comp_id]
    · rw [← e2, D.comp_assoc, D.comp_assoc, iY.hom_inv_id, D.comp_id]

theorem prod_unique {P Q X Y : D.Obj} {p₁ : D.Hom P X} {p₂ : D.Hom P Y}
    {q₁ : D.Hom Q X} {q₂ : D.Hom Q Y}
    (hP : IsProductCone D P X Y p₁ p₂) (hQ : IsProductCone D Q X Y q₁ q₂) :
    ∃ k : Iso (C := D) P Q, D.comp k.hom q₁ = p₁ ∧ D.comp k.hom q₂ = p₂ := by
  obtain ⟨a, a1, a2, _⟩ := hQ P p₁ p₂
  obtain ⟨b, b1, b2, _⟩ := hP Q q₁ q₂
  obtain ⟨_, _, _, uP⟩ := hP P p₁ p₂
  obtain ⟨_, _, _, uQ⟩ := hQ Q q₁ q₂
  have e1 : D.comp a b = D.id P := by
    have x := uP (D.comp a b) (by rw [D.comp_assoc, b1, a1]) (by rw [D.comp_assoc, b2, a2])
    have y := uP (D.id P) (D.id_comp _) (D.id_comp _)
    rw [x, y]
  have e2 : D.comp b a = D.id Q := by
    have x := uQ (D.comp b a) (by rw [D.comp_assoc, a1, b1]) (by rw [D.comp_assoc, a2, b2])
    have y := uQ (D.id Q) (D.id_comp _) (D.id_comp _)
    rw [x, y]
  exact ⟨⟨a, b, e1, e2⟩, a1, a2⟩

theorem exp_iso {X Y E P X' Y' : D.Obj} {p₁ : D.Hom P E} {p₂ : D.Hom P X} {ev : D.Hom P Y}
    (hE : IsExponential D X Y E P p₁ p₂ ev) (iX : Iso (C := D) X X') (iY : Iso (C := D) Y Y') :
    IsExponential D X' Y' E P p₁ (D.comp p₂ iX.hom) (D.comp ev iY.hom) := by
  refine ⟨?_, ?_⟩
  · have := prod_iso hE.1 (isoRefl E) iX
    simpa [isoRefl, D.comp_id] using this
  · intro Z Q q₁ q₂ hQ f
    have hQ' : IsProductCone D Q Z X q₁ (D.comp q₂ iX.inv) := by
      have := prod_iso hQ (isoRefl Z) (isoSymm iX)
      simpa [isoRefl, isoSymm, D.comp_id] using this
    obtain ⟨g, hg, hu⟩ := hE.2 Z Q q₁ (D.comp q₂ iX.inv) hQ' (D.comp f iY.inv)
    refine ⟨g, ?_, ?_⟩
    · intro m m1 m2
      have := hg m m1 (by rw [← m2, ← D.comp_assoc, D.comp_assoc (D.comp m p₂), iX.hom_inv_id,
        D.comp_id])
      rw [← D.comp_assoc, this, D.comp_assoc, iY.inv_hom_id, D.comp_id]
    · intro g' hg'
      apply hu
      intro m m1 m2
      have := hg' m m1 (by rw [← D.comp_assoc, m2, D.comp_assoc, iX.inv_hom_id, D.comp_id])
      rw [← this, D.comp_assoc, D.comp_assoc, iY.hom_inv_id, D.comp_id]

variable (F : Functor C D) (hfull : IsFull F) (hfaith : IsFaithful F) (hes : IsEssSurj F)
include hfull hfaith hes

theorem term_pres {T : C.Obj} (hT : IsTerminal C T) : IsTerminal D (F.obj T) := by
  intro Z
  obtain ⟨Z0, ⟨j⟩⟩ := hes Z
  obtain ⟨t0, ht0⟩ := hT Z0
  refine ⟨D.comp j.inv (F.map t0), fun f => ?_⟩
  obtain ⟨f0, hf0⟩ := hfull _ _ (D.comp j.hom f)
  rw [← iso_inv_hom_assoc j f, ← hf0, ht0 f0]

theorem prod_pres {P X Y : C.Obj} {p₁ : C.Hom P X} {p₂ : C.Hom P Y}
    (hP : IsProductCone C P X Y p₁ p₂) :
    IsProductCone D (F.obj P) (F.obj X) (F.obj Y) (F.map p₁) (F.map p₂) := by
  intro Z f g
  obtain ⟨Z0, ⟨j⟩⟩ := hes Z
  obtain ⟨f0, hf0⟩ := hfull _ _ (D.comp j.hom f)
  obtain ⟨g0, hg0⟩ := hfull _ _ (D.comp j.hom g)
  obtain ⟨h0, h1, h2, hu⟩ := hP Z0 f0 g0
  refine ⟨D.comp j.inv (F.map h0), ?_, ?_, ?_⟩
  · rw [D.comp_assoc, ← F.map_comp, h1, hf0, iso_inv_hom_assoc]
  · rw [D.comp_assoc, ← F.map_comp, h2, hg0, iso_inv_hom_assoc]
  · intro h' e1 e2
    obtain ⟨k0, hk0⟩ := hfull _ _ (D.comp j.hom h')
    have : k0 = h0 := hu k0
      (hfaith _ _ _ _ (by rw [F.map_comp, hk0, hf0, D.comp_assoc, e1]))
      (hfaith _ _ _ _ (by rw [F.map_comp, hk0, hg0, D.comp_assoc, e2]))
    rw [← this, hk0, iso_inv_hom_assoc]

theorem exp_pres (hprod : HasBinaryProducts C) {X Y E P : C.Obj}
    {p₁ : C.Hom P E} {p₂ : C.Hom P X} {ev : C.Hom P Y}
    (hE : IsExponential C X Y E P p₁ p₂ ev) :
    IsExponential D (F.obj X) (F.obj Y) (F.obj E) (F.obj P) (F.map p₁) (F.map p₂) (F.map ev) := by
  refine ⟨prod_pres F hfull hfaith hes hE.1, ?_⟩
  intro Z Q q₁ q₂ hQ f
  obtain ⟨Z0, ⟨j⟩⟩ := hes Z
  obtain ⟨Q0, r₁, r₂, hr⟩ := hprod Z0 X
  have hFr := prod_pres F hfull hfaith hes hr
  have hQ' : IsProductCone D Q (F.obj Z0) (F.obj X) (D.comp q₁ j.inv) q₂ := by
    have := prod_iso hQ (isoSymm j) (isoRefl _)
    simpa [isoRefl, isoSymm, D.comp_id] using this
  obtain ⟨k, k1, k2⟩ := prod_unique hFr hQ'
  obtain ⟨f0, hf0⟩ := hfull _ _ (D.comp k.hom f)
  obtain ⟨g0, hg, hu⟩ := hE.2 Z0 Q0 r₁ r₂ hr f0
  refine ⟨D.comp j.inv (F.map g0), ?_, ?_⟩
  · intro m m1 m2
    obtain ⟨m0, hm0⟩ := hfull _ _ (D.comp k.hom m)
    have e := hg m0
      (hfaith _ _ _ _ (by
        rw [F.map_comp, F.map_comp, hm0, D.comp_assoc, m1, ← k1, D.comp_assoc, D.comp_assoc]))
      (hfaith _ _ _ _ (by rw [F.map_comp, hm0, D.comp_assoc, m2, k2]))
    apply iso_cancel_left k
    rw [← hf0, ← e, F.map_comp, hm0, D.comp_assoc]
  · intro g' hg'
    obtain ⟨g0', hg0'⟩ := hfull _ _ (D.comp j.hom g')
    have : g0' = g0 := hu g0' (by
      intro m0 m1 m2
      have e := hg' (D.comp k.inv (F.map m0))
        (by rw [D.comp_assoc, ← F.map_comp, m1, F.map_comp, hg0', ← k1, ← D.comp_assoc,
          ← D.comp_assoc, iso_inv_hom_assoc, D.comp_assoc, D.comp_assoc, iso_inv_hom_assoc])
        (by rw [D.comp_assoc, ← F.map_comp, m2, ← k2, iso_inv_hom_assoc])
      apply hfaith
      rw [F.map_comp, hf0, ← e, D.comp_assoc, iso_hom_inv_assoc])
    rw [← iso_inv_hom_assoc j g', ← hg0', this]

theorem ccc_pres (hC : IsCartesianClosed C) : IsCartesianClosed D := by
  obtain ⟨⟨T, hT⟩, hprod, hexp⟩ := hC
  refine ⟨⟨F.obj T, term_pres F hfull hfaith hes hT⟩, ?_, ?_⟩
  · intro X' Y'
    obtain ⟨X, ⟨iX⟩⟩ := hes X'
    obtain ⟨Y, ⟨iY⟩⟩ := hes Y'
    obtain ⟨P, p₁, p₂, hP⟩ := hprod X Y
    exact ⟨_, _, _, prod_iso (prod_pres F hfull hfaith hes hP) iX iY⟩
  · intro X' Y'
    obtain ⟨X, ⟨iX⟩⟩ := hes X'
    obtain ⟨Y, ⟨iY⟩⟩ := hes Y'
    obtain ⟨E, P, p₁, p₂, ev, hE⟩ := hexp X Y
    exact ⟨_, _, _, _, _, exp_iso (exp_pres F hfull hfaith hes hprod hE) iX iY⟩

end Transfer

section Inverse

variable {C D : SmallCat} (F : Functor C D) (hfull : IsFull F) (hes : IsEssSurj F)

noncomputable def invObj (Y : D.Obj) : C.Obj := Classical.choose (hes Y)

noncomputable def invIso (Y : D.Obj) : Iso (C := D) (F.obj (invObj F hes Y)) Y :=
  Classical.choice (Classical.choose_spec (hes Y))

noncomputable def invMap {Y Y' : D.Obj} (g : D.Hom Y Y') :
    C.Hom (invObj F hes Y) (invObj F hes Y') :=
  Classical.choose (hfull _ _ (D.comp (invIso F hes Y).hom (D.comp g (invIso F hes Y').inv)))

theorem invMap_spec {Y Y' : D.Obj} (g : D.Hom Y Y') :
    F.map (invMap F hfull hes g) = D.comp (invIso F hes Y).hom (D.comp g (invIso F hes Y').inv) :=
  Classical.choose_spec (hfull _ _ (D.comp (invIso F hes Y).hom (D.comp g (invIso F hes Y').inv)))

noncomputable def invFunctor (hfaith : IsFaithful F) : Functor D C where
  obj := invObj F hes
  map := fun g => invMap F hfull hes g
  map_id := fun Y => hfaith _ _ _ _ (by
    rw [invMap_spec, D.id_comp, (invIso F hes Y).hom_inv_id, F.map_id])
  map_comp := fun g h => hfaith _ _ _ _ (by
    rw [F.map_comp, invMap_spec, invMap_spec, invMap_spec]
    simp only [D.comp_assoc, iso_inv_hom_assoc])

theorem invFunctor_full (hfaith : IsFaithful F) : IsFull (invFunctor F hfull hes hfaith) := by
  intro Y Y' h
  refine ⟨D.comp (invIso F hes Y).inv (D.comp (F.map h) (invIso F hes Y').hom), ?_⟩
  apply hfaith
  change F.map (invMap F hfull hes _) = F.map (show C.Hom (invObj F hes Y) (invObj F hes Y') from h)
  rw [invMap_spec]
  simp only [D.comp_assoc, iso_hom_inv_assoc]
  exact (D.comp_assoc _ _ _).trans ((congrArg (D.comp _) (invIso F hes Y').hom_inv_id).trans
    (D.comp_id _))

theorem invFunctor_faithful (hfaith : IsFaithful F) :
    IsFaithful (invFunctor F hfull hes hfaith) := by
  intro Y Y' g g' h
  have h2 := congrArg F.map h
  change F.map (invMap F hfull hes _) = F.map (invMap F hfull hes _) at h2
  rw [invMap_spec, invMap_spec] at h2
  have h3 := congrArg (fun z => D.comp z (invIso F hes Y').hom) (iso_cancel_left _ h2)
  simp only [D.comp_assoc, (invIso F hes Y').inv_hom_id, D.comp_id] at h3
  exact h3

theorem invFunctor_essSurj (hfaith : IsFaithful F) :
    IsEssSurj (invFunctor F hfull hes hfaith) := by
  intro X
  refine ⟨F.obj X, ?_⟩
  obtain ⟨a, ha⟩ := hfull _ _ (invIso F hes (F.obj X)).hom
  obtain ⟨b, hb⟩ := hfull _ _ (invIso F hes (F.obj X)).inv
  refine ⟨(⟨a, b, hfaith _ _ _ _ ?_, hfaith _ _ _ _ ?_⟩ :
    Iso (C := C) (invObj F hes (F.obj X)) X)⟩
  · rw [F.map_comp, ha, hb, (invIso F hes _).hom_inv_id, F.map_id]
  · rw [F.map_comp, ha, hb, (invIso F hes _).inv_hom_id, F.map_id]

theorem ccc_iff (hfull : IsFull F) (hes : IsEssSurj F) (hfaith : IsFaithful F) : IsCartesianClosed C ↔ IsCartesianClosed D :=
  ⟨ccc_pres F hfull hfaith hes,
   ccc_pres (invFunctor F hfull hes hfaith) (invFunctor_full F hfull hes hfaith)
    (invFunctor_faithful F hfull hes hfaith) (invFunctor_essSurj F hfull hes hfaith)⟩

end Inverse

theorem K_isFull {C : SmallCat} (T : Monad C) : IsFull (comparisonFunctor T) := by
  intro X Y h
  exact K_full T h

theorem K_isFaithful {C : SmallCat} (T : Monad C) : IsFaithful (comparisonFunctor T) := by
  intro X Y f g h
  exact K_faithful T f g h

theorem part1 : ∀ {C : SmallCat} (T : Monad C),
    IsEssSurj (comparisonFunctor T) →
    (IsCartesianClosed (kleisliCat T) ↔ IsCartesianClosed (emCat T)) := by
  intro C T hes
  exact ccc_iff (comparisonFunctor T) (K_isFull T) hes (K_isFaithful T)

theorem part2 : ∀ {C : SmallCat} (T : Monad C),
    IsIdempotentMonad T →
    (IsCartesianClosed (kleisliCat T) ↔ IsCartesianClosed (emCat T)) := by
  intro C T hT
  exact part1 T (essSurj_of_idem T hT)

/-! ### Generic: exponential property only needs one product cone per test object. -/

theorem exp_of_canonical {D : SmallCat} {X Y E P : D.Obj} {p₁ : D.Hom P E} {p₂ : D.Hom P X}
    {ev : D.Hom P Y} (hP : IsProductCone D P E X p₁ p₂)
    (hcan : ∀ Z : D.Obj, ∃ (Q : D.Obj) (q₁ : D.Hom Q Z) (q₂ : D.Hom Q X),
      IsProductCone D Q Z X q₁ q₂ ∧ ∀ f : D.Hom Q Y, ∃ g : D.Hom Z E,
        (∀ m : D.Hom Q P, D.comp m p₁ = D.comp q₁ g → D.comp m p₂ = q₂ → D.comp m ev = f) ∧
        ∀ g' : D.Hom Z E,
          (∀ m : D.Hom Q P, D.comp m p₁ = D.comp q₁ g' → D.comp m p₂ = q₂ → D.comp m ev = f) →
          g' = g) :
    IsExponential D X Y E P p₁ p₂ ev := by
  refine ⟨hP, ?_⟩
  intro Z Q' q₁' q₂' hQ' f'
  obtain ⟨Q, q₁, q₂, hQ, hU⟩ := hcan Z
  obtain ⟨k, k1, k2⟩ := prod_unique hQ' hQ
  obtain ⟨g, hg, hu⟩ := hU (D.comp k.inv f')
  refine ⟨g, ?_, ?_⟩
  · intro m' m1 m2
    have e := hg (D.comp k.inv m')
      (by rw [D.comp_assoc, m1, ← k1, D.comp_assoc, iso_inv_hom_assoc])
      (by rw [D.comp_assoc, m2, ← k2, iso_inv_hom_assoc])
    rw [D.comp_assoc] at e
    have := congrArg (D.comp k.hom) e
    rw [iso_hom_inv_assoc, iso_hom_inv_assoc] at this
    exact this
  · intro g' hg'
    apply hu
    intro m m1 m2
    have e := hg' (D.comp k.hom m)
      (by rw [D.comp_assoc, m1, ← D.comp_assoc, k1])
      (by rw [D.comp_assoc, m2, k2])
    rw [D.comp_assoc] at e
    rw [← e, iso_inv_hom_assoc]

/-! ### Skeletal finite sets with sizes in a class closed under 1, products, exponentials. -/

def finCat (S : ℕ → Prop) : SmallCat where
  Obj := {n : ℕ // S n}
  Hom := fun a b => Fin a.1 → Fin b.1
  id := fun _ => fun x => x
  comp := fun f g => fun x => g (f x)
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

section FinCat

variable (S : ℕ → Prop) (h1 : S 1) (hmul : ∀ a b, S a → S b → S (a * b))
  (hpow : ∀ a b, S a → S b → S (b ^ a))

theorem finCat_terminal : IsTerminal (finCat S) ⟨1, h1⟩ := by
  intro X
  refine ⟨fun _ => 0, fun f => ?_⟩
  funext x
  exact Subsingleton.elim _ _

theorem finCat_prod (a b : (finCat S).Obj) (hab : S (a.1 * b.1)) :
    IsProductCone (finCat S) ⟨a.1 * b.1, hab⟩ a b
      (fun x => (finProdFinEquiv.symm x).1) (fun x => (finProdFinEquiv.symm x).2) := by
  intro Z f g
  refine ⟨fun z => finProdFinEquiv (f z, g z), ?_, ?_, ?_⟩
  · funext z
    change (finProdFinEquiv.symm (finProdFinEquiv (f z, g z))).1 = f z
    rw [Equiv.symm_apply_apply]
  · funext z
    change (finProdFinEquiv.symm (finProdFinEquiv (f z, g z))).2 = g z
    rw [Equiv.symm_apply_apply]
  · intro h' e1 e2
    funext z
    have x1 := congrFun e1 z
    have x2 := congrFun e2 z
    change (finProdFinEquiv.symm (h' z)).1 = f z at x1
    change (finProdFinEquiv.symm (h' z)).2 = g z at x2
    change h' z = finProdFinEquiv (f z, g z)
    rw [← x1, ← x2, Prod.mk.eta, Equiv.apply_symm_apply]

include h1 hmul hpow in
theorem finCat_ccc : IsCartesianClosed (finCat S) := by
  refine ⟨⟨_, finCat_terminal S h1⟩, fun a b => ⟨_, _, _, finCat_prod S a b (hmul _ _ a.2 b.2)⟩, ?_⟩
  intro a b
  have hE : S (b.1 ^ a.1) := hpow _ _ a.2 b.2
  have hP : S (b.1 ^ a.1 * a.1) := hmul _ _ hE a.2
  refine ⟨⟨b.1 ^ a.1, hE⟩, ⟨_, hP⟩, _, _,
    (fun x => finFunctionFinEquiv.symm (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2),
    exp_of_canonical (finCat_prod S ⟨_, hE⟩ a hP) ?_⟩
  intro Z
  refine ⟨_, _, _, finCat_prod S Z a (hmul _ _ Z.2 a.2), ?_⟩
  intro f
  refine ⟨fun z => finFunctionFinEquiv (fun x => f (finProdFinEquiv (z, x))), ?_, ?_⟩
  · intro m m1 m2
    funext q
    have x1 := congrFun m1 q
    have x2 := congrFun m2 q
    change (finProdFinEquiv.symm (m q)).1 =
      finFunctionFinEquiv (fun x => f (finProdFinEquiv ((finProdFinEquiv.symm q).1, x))) at x1
    change (finProdFinEquiv.symm (m q)).2 = (finProdFinEquiv.symm q).2 at x2
    change finFunctionFinEquiv.symm (finProdFinEquiv.symm (m q)).1
      (finProdFinEquiv.symm (m q)).2 = f q
    rw [x1, x2, Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  · intro g' hg'
    funext z
    have key : ∀ x : Fin a.1, finFunctionFinEquiv.symm (g' z) x = f (finProdFinEquiv (z, x)) := by
      intro x
      have e := congrFun (hg' (fun q => finProdFinEquiv (g' (finProdFinEquiv.symm q).1,
          (finProdFinEquiv.symm q).2))
        (by funext q; exact congrArg Prod.fst (Equiv.symm_apply_apply _ _))
        (by funext q; exact congrArg Prod.snd (Equiv.symm_apply_apply _ _)))
        (finProdFinEquiv (z, x))
      change finFunctionFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv
        (g' (finProdFinEquiv.symm (finProdFinEquiv (z, x))).1,
          (finProdFinEquiv.symm (finProdFinEquiv (z, x))).2))).1
        (finProdFinEquiv.symm (finProdFinEquiv
        (g' (finProdFinEquiv.symm (finProdFinEquiv (z, x))).1,
          (finProdFinEquiv.symm (finProdFinEquiv (z, x))).2))).2 = _ at e
      simp only [Equiv.symm_apply_apply] at e
      exact e
    change g' z = finFunctionFinEquiv (fun x => f (finProdFinEquiv (z, x)))
    rw [← Equiv.symm_apply_eq]
    funext x
    exact key x

end FinCat

/-! ### The reader monad `T X = X × X` on `finCat S`. -/

section Reader

variable (S : ℕ → Prop) (hmul : ∀ a b, S a → S b → S (a * b))

abbrev pr {a b : ℕ} (x : Fin (a * b)) : Fin a × Fin b := finProdFinEquiv.symm x
abbrev mk {a b : ℕ} (x : Fin a) (y : Fin b) : Fin (a * b) := finProdFinEquiv (x, y)

theorem pr_mk {a b : ℕ} (x : Fin a) (y : Fin b) : pr (mk x y) = (x, y) :=
  Equiv.symm_apply_apply _ _

theorem mk_pr {a b : ℕ} (z : Fin (a * b)) : mk (pr z).1 (pr z).2 = z := by
  exact Equiv.apply_symm_apply _ _

def readerMonad : Monad (finCat S) where
  obj := fun a => ⟨a.1 * a.1, hmul _ _ a.2 a.2⟩
  map := fun f x => mk (f (pr x).1) (f (pr x).2)
  map_id := fun a => by funext x; exact mk_pr x
  map_comp := fun f g => by
    funext x
    change mk (g (f (pr x).1)) (g (f (pr x).2)) = mk (g (pr (mk (f (pr x).1) (f (pr x).2))).1)
      (g (pr (mk (f (pr x).1) (f (pr x).2))).2)
    rw [pr_mk]
  eta := fun _ x => mk x x
  eta_nat := fun f => by
    funext x
    change mk (f x) (f x) = mk (f (pr (mk x x)).1) (f (pr (mk x x)).2)
    rw [pr_mk]
  mu := fun _ x => mk (pr (pr x).1).1 (pr (pr x).2).2
  mu_nat := fun f => by
    funext x
    change mk (pr (pr (mk (mk (f (pr (pr x).1).1) (f (pr (pr x).1).2))
        (mk (f (pr (pr x).2).1) (f (pr (pr x).2).2)))).1).1
      (pr (pr (mk (mk (f (pr (pr x).1).1) (f (pr (pr x).1).2))
        (mk (f (pr (pr x).2).1) (f (pr (pr x).2).2)))).2).2 =
      mk (f (pr (mk (pr (pr x).1).1 (pr (pr x).2).2)).1) (f (pr (mk (pr (pr x).1).1 (pr (pr x).2).2)).2)
    simp only [pr_mk]
  mu_assoc := fun a => by
    funext x
    change mk (pr (pr (mk (mk (pr (pr (pr x).1).1).1 (pr (pr (pr x).1).2).2)
        (mk (pr (pr (pr x).2).1).1 (pr (pr (pr x).2).2).2))).1).1
      (pr (pr (mk (mk (pr (pr (pr x).1).1).1 (pr (pr (pr x).1).2).2)
        (mk (pr (pr (pr x).2).1).1 (pr (pr (pr x).2).2).2))).2).2 =
      mk (pr (pr (mk (pr (pr x).1).1 (pr (pr x).2).2)).1).1
        (pr (pr (mk (pr (pr x).1).1 (pr (pr x).2).2)).2).2
    simp only [pr_mk]
  mu_eta_left := fun a => by
    funext x
    change mk (pr (pr (mk x x)).1).1 (pr (pr (mk x x)).2).2 = x
    simp only [pr_mk]; exact mk_pr x
  mu_eta_right := fun a => by
    funext x
    change mk (pr (pr (mk (mk (pr x).1 (pr x).1) (mk (pr x).2 (pr x).2))).1).1
      (pr (pr (mk (mk (pr x).1 (pr x).1) (mk (pr x).2 (pr x).2))).2).2 = x
    simp only [pr_mk]; exact mk_pr x

end Reader

section ReaderFacts

variable (S : ℕ → Prop) (hmul : ∀ a b, S a → S b → S (a * b))

theorem reader_not_idem (h2 : S 2) : ¬ IsIdempotentMonad (readerMonad S hmul) := by
  intro hI
  obtain ⟨g, hg1, _⟩ := hI ⟨2, h2⟩
  have hinj : Function.Injective ((readerMonad S hmul).mu ⟨2, h2⟩ : Fin (2 * 2 * (2 * 2)) → Fin (2 * 2)) := by
    intro x y hxy
    have e1 := congrFun hg1 x
    have e2 := congrFun hg1 y
    change g ((readerMonad S hmul).mu ⟨2, h2⟩ x) = x at e1
    change g ((readerMonad S hmul).mu ⟨2, h2⟩ y) = y at e2
    rw [← e1, ← e2, hxy]
  have := Fintype.card_le_of_injective _ hinj
  change Fintype.card (Fin (2 * 2 * (2 * 2))) ≤ Fintype.card (Fin (2 * 2)) at this
  simp at this

def leftZeroAlg (h2 : S 2) : EMAlg (readerMonad S hmul) where
  carrier := ⟨2, h2⟩
  alg := fun x => (pr x).1
  alg_eta := by
    funext x
    change (pr (mk x x)).1 = x
    rw [pr_mk]
  alg_mu := by
    funext x
    change (pr (mk (pr (pr x).1).1 (pr (pr x).2).1)).1 = (pr (mk (pr (pr x).1).1 (pr (pr x).2).2)).1
    rw [pr_mk, pr_mk]

theorem reader_not_essSurj (h2 : S 2) : ¬ IsEssSurj (comparisonFunctor (readerMonad S hmul)) := by
  intro hes
  obtain ⟨n, ⟨i⟩⟩ := hes (leftZeroAlg S hmul h2)
  have e1 := congrArg EMHom.val i.hom_inv_id
  have e2 := congrArg EMHom.val i.inv_hom_id
  let eqv : Fin (n.1 * n.1) ≃ Fin 2 :=
    { toFun := i.hom.val
      invFun := i.inv.val
      left_inv := fun x => congrFun e1 x
      right_inv := fun x => congrFun e2 x }
  have hc := Fintype.card_congr eqv
  simp only [Fintype.card_fin] at hc
  clear_value eqv
  obtain ⟨m, hm⟩ := n
  change m * m = 2 at hc
  rcases Nat.lt_or_ge m 2 with h | h
  · interval_cases m <;> simp_all
  · nlinarith

end ReaderFacts

/-! ### Pair category `Δ(C)` (homs are pairs of parallel morphisms) is CCC when `C` is. -/

def pairCat (C : SmallCat) : SmallCat where
  Obj := C.Obj
  Hom := fun a b => C.Hom a b × C.Hom a b
  id := fun a => (C.id a, C.id a)
  comp := fun f g => (C.comp f.1 g.1, C.comp f.2 g.2)
  id_comp := fun f => Prod.ext (C.id_comp _) (C.id_comp _)
  comp_id := fun f => Prod.ext (C.comp_id _) (C.comp_id _)
  comp_assoc := fun f g h => Prod.ext (C.comp_assoc _ _ _) (C.comp_assoc _ _ _)

section Pair

variable {C : SmallCat}

theorem pair_comp {a b c : C.Obj} (f : (pairCat C).Hom a b) (g : (pairCat C).Hom b c) :
    (pairCat C).comp f g = (C.comp f.1 g.1, C.comp f.2 g.2) := rfl

theorem pair_prod_of {P X Y : C.Obj} {p₁ : C.Hom P X} {p₂ : C.Hom P Y}
    (h : IsProductCone C P X Y p₁ p₂) :
    IsProductCone (pairCat C) P X Y (p₁, p₁) (p₂, p₂) := by
  intro Z f g
  obtain ⟨ha, ha1, ha2, hau⟩ := h Z f.1 g.1
  obtain ⟨hb, hb1, hb2, hbu⟩ := h Z f.2 g.2
  refine ⟨(ha, hb), ?_, ?_, ?_⟩
  · exact Prod.ext ha1 hb1
  · exact Prod.ext ha2 hb2
  · intro h' e1 e2
    exact Prod.ext (hau _ (congrArg Prod.fst e1) (congrArg Prod.fst e2))
      (hbu _ (congrArg Prod.snd e1) (congrArg Prod.snd e2))

theorem pair_prod_fst {Q Z X : C.Obj} {q₁ : (pairCat C).Hom Q Z} {q₂ : (pairCat C).Hom Q X}
    (h : IsProductCone (pairCat C) Q Z X q₁ q₂) : IsProductCone C Q Z X q₁.1 q₂.1 := by
  intro W f g
  obtain ⟨k, k1, k2, ku⟩ := h W (f, f) (g, g)
  refine ⟨k.1, congrArg Prod.fst k1, congrArg Prod.fst k2, fun h' e1 e2 => ?_⟩
  have := ku (h', k.2) (Prod.ext e1 (show C.comp k.2 q₁.2 = f from congrArg Prod.snd k1))
    (Prod.ext e2 (show C.comp k.2 q₂.2 = g from congrArg Prod.snd k2))
  exact congrArg Prod.fst this

theorem pair_prod_snd {Q Z X : C.Obj} {q₁ : (pairCat C).Hom Q Z} {q₂ : (pairCat C).Hom Q X}
    (h : IsProductCone (pairCat C) Q Z X q₁ q₂) : IsProductCone C Q Z X q₁.2 q₂.2 := by
  intro W f g
  obtain ⟨k, k1, k2, ku⟩ := h W (f, f) (g, g)
  refine ⟨k.2, congrArg Prod.snd k1, congrArg Prod.snd k2, fun h' e1 e2 => ?_⟩
  have := ku (k.1, h') (Prod.ext (show C.comp k.1 q₁.1 = f from congrArg Prod.fst k1) e1)
    (Prod.ext (show C.comp k.1 q₂.1 = g from congrArg Prod.fst k2) e2)
  exact congrArg Prod.snd this

theorem pair_exp {X Y E P : C.Obj} {p₁ : C.Hom P E} {p₂ : C.Hom P X} {ev : C.Hom P Y}
    (h : IsExponential C X Y E P p₁ p₂ ev) :
    IsExponential (pairCat C) X Y E P (p₁, p₁) (p₂, p₂) (ev, ev) := by
  refine ⟨pair_prod_of h.1, ?_⟩
  intro Z Q q₁ q₂ hQ f
  obtain ⟨ga, hga, gau⟩ := h.2 Z Q q₁.1 q₂.1 (pair_prod_fst hQ) f.1
  obtain ⟨gb, hgb, gbu⟩ := h.2 Z Q q₁.2 q₂.2 (pair_prod_snd hQ) f.2
  refine ⟨(ga, gb), ?_, ?_⟩
  · intro m m1 m2
    exact Prod.ext (hga _ (congrArg Prod.fst m1) (congrArg Prod.fst m2))
      (hgb _ (congrArg Prod.snd m1) (congrArg Prod.snd m2))
  · intro g' hg'
    refine Prod.ext (gau _ ?_) (gbu _ ?_)
    · intro m m1 m2
      obtain ⟨mb, mb1, mb2, _⟩ := h.1 Q (C.comp q₁.2 g'.2) q₂.2
      exact congrArg Prod.fst (hg' (m, mb) (Prod.ext m1 mb1) (Prod.ext m2 mb2))
    · intro m m1 m2
      obtain ⟨ma, ma1, ma2, _⟩ := h.1 Q (C.comp q₁.1 g'.1) q₂.1
      exact congrArg Prod.snd (hg' (ma, m) (Prod.ext ma1 m1) (Prod.ext ma2 m2))

theorem pair_ccc (h : IsCartesianClosed C) : IsCartesianClosed (pairCat C) := by
  obtain ⟨⟨T, hT⟩, hp, he⟩ := h
  refine ⟨⟨T, fun X => ?_⟩, fun X Y => ?_, fun X Y => ?_⟩
  · obtain ⟨t, ht⟩ := hT X
    exact ⟨(t, t), fun f => Prod.ext (ht _) (ht _)⟩
  · obtain ⟨P, p₁, p₂, hP⟩ := hp X Y
    exact ⟨P, _, _, pair_prod_of hP⟩
  · obtain ⟨E, P, p₁, p₂, ev, hE⟩ := he X Y
    exact ⟨E, P, _, _, _, pair_exp hE⟩

end Pair

/-! ### The Kleisli category of the reader monad is equivalent to `Δ(finCat S)`. -/

section KlReader

variable (S : ℕ → Prop) (hmul : ∀ a b, S a → S b → S (a * b))

def pairToKl : Functor (pairCat (finCat S)) (kleisliCat (readerMonad S hmul)) where
  obj := fun a => a
  map := fun f x => mk (f.1 x) (f.2 x)
  map_id := fun _ => rfl
  map_comp := fun f g => by
    funext x
    change mk (g.1 (f.1 x)) (g.2 (f.2 x)) = mk (pr (pr (mk (mk (g.1 (pr (mk (f.1 x) (f.2 x))).1)
      (g.2 (pr (mk (f.1 x) (f.2 x))).1)) (mk (g.1 (pr (mk (f.1 x) (f.2 x))).2)
      (g.2 (pr (mk (f.1 x) (f.2 x))).2)))).1).1
      (pr (pr (mk (mk (g.1 (pr (mk (f.1 x) (f.2 x))).1)
      (g.2 (pr (mk (f.1 x) (f.2 x))).1)) (mk (g.1 (pr (mk (f.1 x) (f.2 x))).2)
      (g.2 (pr (mk (f.1 x) (f.2 x))).2)))).2).2
    simp only [pr_mk]

theorem pairToKl_full : IsFull (pairToKl S hmul) := by
  intro a b h
  refine ⟨(fun x => (pr (h x)).1, fun x => (pr (h x)).2), ?_⟩
  funext x
  exact mk_pr (h x)

theorem pairToKl_faithful : IsFaithful (pairToKl S hmul) := by
  intro a b f g h
  have e : ∀ x, mk (f.1 x) (f.2 x) = mk (g.1 x) (g.2 x) := fun x => congrFun h x
  have e' : ∀ x, (f.1 x, f.2 x) = (g.1 x, g.2 x) := fun x => by
    have := congrArg pr (e x)
    rw [pr_mk, pr_mk] at this
    exact this
  exact Prod.ext (funext fun x => congrArg Prod.fst (e' x)) (funext fun x => congrArg Prod.snd (e' x))

theorem pairToKl_essSurj : IsEssSurj (pairToKl S hmul) := fun Y => ⟨Y, ⟨isoRefl Y⟩⟩

theorem kl_reader_ccc (h1 : S 1) (hpow : ∀ a b, S a → S b → S (b ^ a)) :
    IsCartesianClosed (kleisliCat (readerMonad S hmul)) :=
  (ccc_iff (pairToKl S hmul) (pairToKl_full S hmul) (pairToKl_essSurj S hmul)
    (pairToKl_faithful S hmul)).1 (pair_ccc (finCat_ccc S h1 hmul hpow))

end KlReader

/-! ### Size classes used for parts 3 and 4. -/

def S1 (n : ℕ) : Prop := 1 ≤ n

theorem S1_one : S1 1 := le_refl 1
theorem S1_mul : ∀ a b, S1 a → S1 b → S1 (a * b) := fun _ _ ha hb => Nat.mul_le_mul ha hb
theorem S1_pow : ∀ a b, S1 a → S1 b → S1 (b ^ a) := fun _ _ _ hb => Nat.one_le_pow _ _ hb
theorem S1_two : S1 2 := by unfold S1; omega

def S6 (n : ℕ) : Prop := n = 0 ∨ ∃ k, n = 6 ^ k

theorem S6_one : S6 1 := Or.inr ⟨0, rfl⟩
theorem S6_mul : ∀ a b, S6 a → S6 b → S6 (a * b) := by
  rintro a b (rfl | ⟨k, rfl⟩) (rfl | ⟨l, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inl (zero_mul _)
  · exact Or.inl (mul_zero _)
  · exact Or.inr ⟨k + l, (pow_add 6 k l).symm⟩
theorem S6_pow : ∀ a b, S6 a → S6 b → S6 (b ^ a) := by
  rintro a b (rfl | ⟨k, rfl⟩) (rfl | ⟨l, rfl⟩)
  · exact S6_one
  · exact Or.inr ⟨0, pow_zero _⟩
  · exact Or.inl (zero_pow (pow_ne_zero _ (by norm_num)))
  · exact Or.inr ⟨l * 6 ^ k, (pow_mul 6 l _).symm⟩

/-! ### Product of two categories is CCC when both are. -/

def prodCat (C D : SmallCat) : SmallCat where
  Obj := C.Obj × D.Obj
  Hom := fun a b => C.Hom a.1 b.1 × D.Hom a.2 b.2
  id := fun a => (C.id a.1, D.id a.2)
  comp := fun f g => (C.comp f.1 g.1, D.comp f.2 g.2)
  id_comp := fun f => Prod.ext (C.id_comp _) (D.id_comp _)
  comp_id := fun f => Prod.ext (C.comp_id _) (D.comp_id _)
  comp_assoc := fun f g h => Prod.ext (C.comp_assoc _ _ _) (D.comp_assoc _ _ _)

section ProdC

variable {C D : SmallCat}

theorem prodc_prod_of {P X Y : C.Obj} {p₁ : C.Hom P X} {p₂ : C.Hom P Y}
    {P' X' Y' : D.Obj} {p₁' : D.Hom P' X'} {p₂' : D.Hom P' Y'}
    (h : IsProductCone C P X Y p₁ p₂) (h' : IsProductCone D P' X' Y' p₁' p₂') :
    IsProductCone (prodCat C D) (P, P') (X, X') (Y, Y') (p₁, p₁') (p₂, p₂') := by
  intro Z f g
  obtain ⟨ha, ha1, ha2, hau⟩ := h Z.1 f.1 g.1
  obtain ⟨hb, hb1, hb2, hbu⟩ := h' Z.2 f.2 g.2
  refine ⟨(ha, hb), Prod.ext ha1 hb1, Prod.ext ha2 hb2, ?_⟩
  intro k e1 e2
  exact Prod.ext (hau _ (congrArg Prod.fst e1) (congrArg Prod.fst e2))
    (hbu _ (congrArg Prod.snd e1) (congrArg Prod.snd e2))

theorem prodc_prod_fst {Q Z X : (prodCat C D).Obj} {q₁ : (prodCat C D).Hom Q Z}
    {q₂ : (prodCat C D).Hom Q X}
    (h : IsProductCone (prodCat C D) Q Z X q₁ q₂) : IsProductCone C Q.1 Z.1 X.1 q₁.1 q₂.1 := by
  intro W f g
  obtain ⟨k, k1, k2, ku⟩ := h (W, Q.2) (f, q₁.2) (g, q₂.2)
  refine ⟨k.1, congrArg Prod.fst k1, congrArg Prod.fst k2, fun h' e1 e2 => ?_⟩
  have := ku (h', k.2) (Prod.ext e1 (show D.comp k.2 q₁.2 = q₁.2 from congrArg Prod.snd k1))
    (Prod.ext e2 (show D.comp k.2 q₂.2 = q₂.2 from congrArg Prod.snd k2))
  exact congrArg Prod.fst this

theorem prodc_prod_snd {Q Z X : (prodCat C D).Obj} {q₁ : (prodCat C D).Hom Q Z}
    {q₂ : (prodCat C D).Hom Q X}
    (h : IsProductCone (prodCat C D) Q Z X q₁ q₂) : IsProductCone D Q.2 Z.2 X.2 q₁.2 q₂.2 := by
  intro W f g
  obtain ⟨k, k1, k2, ku⟩ := h (Q.1, W) (q₁.1, f) (q₂.1, g)
  refine ⟨k.2, congrArg Prod.snd k1, congrArg Prod.snd k2, fun h' e1 e2 => ?_⟩
  have := ku (k.1, h') (Prod.ext (show C.comp k.1 q₁.1 = q₁.1 from congrArg Prod.fst k1) e1)
    (Prod.ext (show C.comp k.1 q₂.1 = q₂.1 from congrArg Prod.fst k2) e2)
  exact congrArg Prod.snd this

theorem prodc_exp {X Y E P : C.Obj} {p₁ : C.Hom P E} {p₂ : C.Hom P X} {ev : C.Hom P Y}
    {X' Y' E' P' : D.Obj} {p₁' : D.Hom P' E'} {p₂' : D.Hom P' X'} {ev' : D.Hom P' Y'}
    (h : IsExponential C X Y E P p₁ p₂ ev) (h' : IsExponential D X' Y' E' P' p₁' p₂' ev') :
    IsExponential (prodCat C D) (X, X') (Y, Y') (E, E') (P, P') (p₁, p₁') (p₂, p₂')
      (ev, ev') := by
  refine ⟨prodc_prod_of h.1 h'.1, ?_⟩
  intro Z Q q₁ q₂ hQ f
  obtain ⟨ga, hga, gau⟩ := h.2 Z.1 Q.1 q₁.1 q₂.1 (prodc_prod_fst hQ) f.1
  obtain ⟨gb, hgb, gbu⟩ := h'.2 Z.2 Q.2 q₁.2 q₂.2 (prodc_prod_snd hQ) f.2
  refine ⟨(ga, gb), ?_, ?_⟩
  · intro m m1 m2
    exact Prod.ext (hga _ (congrArg Prod.fst m1) (congrArg Prod.fst m2))
      (hgb _ (congrArg Prod.snd m1) (congrArg Prod.snd m2))
  · intro g' hg'
    refine Prod.ext (gau _ ?_) (gbu _ ?_)
    · intro m m1 m2
      obtain ⟨mb, mb1, mb2, _⟩ := h'.1 Q.2 (D.comp q₁.2 g'.2) q₂.2
      exact congrArg Prod.fst (hg' (m, mb) (Prod.ext m1 mb1) (Prod.ext m2 mb2))
    · intro m m1 m2
      obtain ⟨ma, ma1, ma2, _⟩ := h.1 Q.1 (C.comp q₁.1 g'.1) q₂.1
      exact congrArg Prod.snd (hg' (ma, m) (Prod.ext ma1 m1) (Prod.ext ma2 m2))

theorem prodc_ccc (h : IsCartesianClosed C) (h' : IsCartesianClosed D) :
    IsCartesianClosed (prodCat C D) := by
  obtain ⟨⟨T, hT⟩, hp, he⟩ := h
  obtain ⟨⟨T', hT'⟩, hp', he'⟩ := h'
  refine ⟨⟨(T, T'), fun X => ?_⟩, fun X Y => ?_, fun X Y => ?_⟩
  · obtain ⟨t, ht⟩ := hT X.1
    obtain ⟨t', ht'⟩ := hT' X.2
    exact ⟨(t, t'), fun f => Prod.ext (ht _) (ht' _)⟩
  · obtain ⟨P, p₁, p₂, hP⟩ := hp X.1 Y.1
    obtain ⟨P', p₁', p₂', hP'⟩ := hp' X.2 Y.2
    exact ⟨(P, P'), _, _, prodc_prod_of hP hP'⟩
  · obtain ⟨E, P, p₁, p₂, ev, hE⟩ := he X.1 Y.1
    obtain ⟨E', P', p₁', p₂', ev', hE'⟩ := he' X.2 Y.2
    exact ⟨(E, E'), (P, P'), _, _, _, prodc_exp hE hE'⟩

end ProdC

/-! ### Rectangular bands as reader-monad algebras. -/

section Band

variable (S : ℕ → Prop) (hmul : ∀ a b, S a → S b → S (a * b))

def bandAlg (a b : ℕ) (hab : S (a * b)) : EMAlg (readerMonad S hmul) where
  carrier := ⟨a * b, hab⟩
  alg := fun z => mk (pr (pr z).1).1 (pr (pr z).2).2
  alg_eta := by
    funext x
    change mk (pr (pr (mk x x)).1).1 (pr (pr (mk x x)).2).2 = x
    simp only [pr_mk]; exact mk_pr x
  alg_mu := by
    funext x
    change mk (pr (pr (mk (mk (pr (pr (pr x).1).1).1 (pr (pr (pr x).1).2).2)
        (mk (pr (pr (pr x).2).1).1 (pr (pr (pr x).2).2).2))).1).1
      (pr (pr (mk (mk (pr (pr (pr x).1).1).1 (pr (pr (pr x).1).2).2)
        (mk (pr (pr (pr x).2).1).1 (pr (pr (pr x).2).2).2))).2).2 =
      mk (pr (pr (mk (pr (pr x).1).1 (pr (pr x).2).2)).1).1
        (pr (pr (mk (pr (pr x).1).1 (pr (pr x).2).2)).2).2
    simp only [pr_mk]

def bandMap {a b c d : ℕ} (hab : S (a * b)) (hcd : S (c * d)) (f : Fin a → Fin c)
    (g : Fin b → Fin d) : EMHom (bandAlg S hmul a b hab) (bandAlg S hmul c d hcd) where
  val := fun z => mk (f (pr z).1) (g (pr z).2)
  comm := by
    funext x
    change mk (f (pr (mk (pr (pr x).1).1 (pr (pr x).2).2)).1)
        (g (pr (mk (pr (pr x).1).1 (pr (pr x).2).2)).2) =
      mk (pr (pr (mk (mk (f (pr (pr x).1).1) (g (pr (pr x).1).2))
        (mk (f (pr (pr x).2).1) (g (pr (pr x).2).2)))).1).1
        (pr (pr (mk (mk (f (pr (pr x).1).1) (g (pr (pr x).1).2))
        (mk (f (pr (pr x).2).1) (g (pr (pr x).2).2)))).2).2
    simp only [pr_mk]

theorem bandMap_surj {a b c d : ℕ} (hab : S (a * b)) (hcd : S (c * d)) (ha : 0 < a)
    (hb : 0 < b) (h : EMHom (bandAlg S hmul a b hab) (bandAlg S hmul c d hcd)) :
    ∃ f g, bandMap S hmul hab hcd f g = h := by
  let x0 : Fin a := ⟨0, ha⟩
  let y0 : Fin b := ⟨0, hb⟩
  refine ⟨fun x => (pr (h.val (mk x y0))).1, fun y => (pr (h.val (mk x0 y))).2, ?_⟩
  apply emHom_ext
  funext z
  have hc := congrFun h.comm (mk (mk (pr z).1 y0) (mk x0 (pr z).2))
  change h.val (mk (pr (pr (mk (mk (pr z).1 y0) (mk x0 (pr z).2))).1).1
      (pr (pr (mk (mk (pr z).1 y0) (mk x0 (pr z).2))).2).2) =
    mk (pr (pr (mk (h.val (pr (mk (mk (pr z).1 y0) (mk x0 (pr z).2))).1)
      (h.val (pr (mk (mk (pr z).1 y0) (mk x0 (pr z).2))).2))).1).1
      (pr (pr (mk (h.val (pr (mk (mk (pr z).1 y0) (mk x0 (pr z).2))).1)
      (h.val (pr (mk (mk (pr z).1 y0) (mk x0 (pr z).2))).2))).2).2 at hc
  simp only [pr_mk] at hc
  exact hc.symm.trans (congrArg h.val (mk_pr (a := a) (b := b) z))

theorem bandMap_inj {a b c d : ℕ} (hab : S (a * b)) (hcd : S (c * d)) (ha : 0 < a)
    (hb : 0 < b) (f f' : Fin a → Fin c) (g g' : Fin b → Fin d)
    (h : bandMap S hmul hab hcd f g = bandMap S hmul hab hcd f' g') : f = f' ∧ g = g' := by
  have e : ∀ z, mk (f (pr z).1) (g (pr z).2) = mk (f' (pr z).1) (g' (pr z).2) :=
    fun z => congrFun (congrArg EMHom.val h) z
  have e' : ∀ x y, (f x, g y) = (f' x, g' y) := fun x y => by
    have := congrArg pr (e (mk x y))
    simpa only [pr_mk] using this
  exact ⟨funext fun x => congrArg Prod.fst (e' x ⟨0, hb⟩),
    funext fun y => congrArg Prod.snd (e' ⟨0, ha⟩ y)⟩

def bandFunctor : Functor (prodCat (finCat S) (finCat S)) (emCat (readerMonad S hmul)) where
  obj := fun p => bandAlg S hmul p.1.1 p.2.1 (hmul _ _ p.1.2 p.2.2)
  map := fun h => bandMap S hmul _ _ h.1 h.2
  map_id := fun p => emHom_ext _ _ (funext fun z => mk_pr z)
  map_comp := fun f g => emHom_ext _ _ (funext fun z => by
    change mk (g.1 (f.1 (pr z).1)) (g.2 (f.2 (pr z).2)) =
      mk (g.1 (pr (mk (f.1 (pr z).1) (f.2 (pr z).2))).1)
        (g.2 (pr (mk (f.1 (pr z).1) (f.2 (pr z).2))).2)
    simp only [pr_mk])

theorem bandFunctor_full (hpos : ∀ n, S n → 0 < n) : IsFull (bandFunctor S hmul) := by
  intro p q h
  obtain ⟨f, g, hfg⟩ := bandMap_surj S hmul _ _ (hpos _ p.1.2) (hpos _ p.2.2) h
  exact ⟨(f, g), hfg⟩

theorem bandFunctor_faithful (hpos : ∀ n, S n → 0 < n) : IsFaithful (bandFunctor S hmul) := by
  intro p q f g h
  obtain ⟨h1, h2⟩ := bandMap_inj S hmul _ _ (hpos _ p.1.2) (hpos _ p.2.2) _ _ _ _ h
  exact Prod.ext h1 h2

end Band

/-! ### Every reader algebra is a rectangular band. -/

section Rect

variable {S : ℕ → Prop} {hmul : ∀ a b, S a → S b → S (a * b)} (A : EMAlg (readerMonad S hmul))

def bop (x y : Fin A.carrier.1) : Fin A.carrier.1 := A.alg (mk x y)

theorem bop_idem (x : Fin A.carrier.1) : bop A x x = x := congrFun A.alg_eta x

theorem bop_rect (a b c d : Fin A.carrier.1) : bop A (bop A a b) (bop A c d) = bop A a d := by
  have := congrFun A.alg_mu (mk (mk a b) (mk c d))
  change A.alg (mk (A.alg (pr (mk (mk a b) (mk c d))).1) (A.alg (pr (mk (mk a b) (mk c d))).2)) =
    A.alg (mk (pr (pr (mk (mk a b) (mk c d))).1).1 (pr (pr (mk (mk a b) (mk c d))).2).2) at this
  simp only [pr_mk] at this
  exact this

theorem bop_left (a b c : Fin A.carrier.1) : bop A (bop A a b) c = bop A a c := by
  have := bop_rect A a b c c
  rwa [bop_idem A c] at this

theorem bop_right (a b c : Fin A.carrier.1) : bop A a (bop A b c) = bop A a c := by
  have := bop_rect A a a b c
  rwa [bop_idem A a] at this

end Rect

section Ess

variable (A : EMAlg (readerMonad S1 S1_mul)) (x0 : Fin A.carrier.1)

abbrev LA := {x : Fin A.carrier.1 // bop A x x0 = x}
abbrev RB := {y : Fin A.carrier.1 // bop A x0 y = y}

noncomputable def ea : LA A x0 ≃ Fin (Fintype.card (LA A x0)) := Fintype.equivFin _
noncomputable def eb : RB A x0 ≃ Fin (Fintype.card (RB A x0)) := Fintype.equivFin _

def toLA (x : Fin A.carrier.1) : LA A x0 := ⟨bop A x x0, bop_left A x x0 x0⟩
def toRB (x : Fin A.carrier.1) : RB A x0 := ⟨bop A x0 x, bop_right A x0 x0 x⟩

theorem LA_pos : S1 (Fintype.card (LA A x0)) :=
  Fintype.card_pos_iff.2 ⟨⟨x0, bop_idem A x0⟩⟩

theorem RB_pos : S1 (Fintype.card (RB A x0)) :=
  Fintype.card_pos_iff.2 ⟨⟨x0, bop_idem A x0⟩⟩

abbrev bandOf : (prodCat (finCat S1) (finCat S1)).Obj :=
  (⟨Fintype.card (LA A x0), LA_pos A x0⟩, ⟨Fintype.card (RB A x0), RB_pos A x0⟩)

noncomputable def isoHom : EMHom ((bandFunctor S1 S1_mul).obj (bandOf A x0)) A where
  val := fun z => bop A ((ea A x0).symm (pr z).1).1 ((eb A x0).symm (pr z).2).1
  comm := by
    funext w
    change bop A ((ea A x0).symm (pr (mk (pr (pr w).1).1 (pr (pr w).2).2)).1).1
        ((eb A x0).symm (pr (mk (pr (pr w).1).1 (pr (pr w).2).2)).2).1 =
      bop A (bop A ((ea A x0).symm (pr (pr w).1).1).1 ((eb A x0).symm (pr (pr w).1).2).1)
        (bop A ((ea A x0).symm (pr (pr w).2).1).1 ((eb A x0).symm (pr (pr w).2).2).1)
    rw [pr_mk, bop_rect]

noncomputable def isoInv : EMHom A ((bandFunctor S1 S1_mul).obj (bandOf A x0)) where
  val := fun x => mk (ea A x0 (toLA A x0 x)) (eb A x0 (toRB A x0 x))
  comm := by
    funext w
    obtain ⟨⟨u, v⟩, rfl⟩ := finProdFinEquiv.surjective w
    change mk (ea A x0 (toLA A x0 (bop A u v))) (eb A x0 (toRB A x0 (bop A u v))) =
      mk (pr (pr (mk (mk (ea A x0 (toLA A x0 (pr (mk u v)).1)) (eb A x0 (toRB A x0 (pr (mk u v)).1)))
        (mk (ea A x0 (toLA A x0 (pr (mk u v)).2)) (eb A x0 (toRB A x0 (pr (mk u v)).2))))).1).1
        (pr (pr (mk (mk (ea A x0 (toLA A x0 (pr (mk u v)).1)) (eb A x0 (toRB A x0 (pr (mk u v)).1)))
        (mk (ea A x0 (toLA A x0 (pr (mk u v)).2)) (eb A x0 (toRB A x0 (pr (mk u v)).2))))).2).2
    simp only [pr_mk]
    have h1 : toLA A x0 (bop A u v) = toLA A x0 u := Subtype.ext (bop_left A u v x0)
    have h2 : toRB A x0 (bop A u v) = toRB A x0 v := Subtype.ext (bop_right A x0 u v)
    rw [h1, h2]

noncomputable def bandIso : Iso (C := emCat (readerMonad S1 S1_mul))
    ((bandFunctor S1 S1_mul).obj (bandOf A x0)) A where
  hom := isoHom A x0
  inv := isoInv A x0
  hom_inv_id := by
    apply emHom_ext
    funext z
    change mk (ea A x0 (toLA A x0 (bop A ((ea A x0).symm (pr z).1).1 ((eb A x0).symm (pr z).2).1)))
      (eb A x0 (toRB A x0 (bop A ((ea A x0).symm (pr z).1).1 ((eb A x0).symm (pr z).2).1))) = z
    have h1 : toLA A x0 (bop A ((ea A x0).symm (pr z).1).1 ((eb A x0).symm (pr z).2).1) =
        (ea A x0).symm (pr z).1 := by
      apply Subtype.ext
      change bop A (bop A _ _) x0 = _
      rw [bop_left]
      exact ((ea A x0).symm (pr z).1).2
    have h2 : toRB A x0 (bop A ((ea A x0).symm (pr z).1).1 ((eb A x0).symm (pr z).2).1) =
        (eb A x0).symm (pr z).2 := by
      apply Subtype.ext
      change bop A x0 (bop A _ _) = _
      rw [bop_right]
      exact ((eb A x0).symm (pr z).2).2
    rw [h1, h2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact mk_pr z
  inv_hom_id := by
    apply emHom_ext
    funext x
    change bop A ((ea A x0).symm (pr (mk (ea A x0 (toLA A x0 x)) (eb A x0 (toRB A x0 x)))).1).1
      ((eb A x0).symm (pr (mk (ea A x0 (toLA A x0 x)) (eb A x0 (toRB A x0 x)))).2).1 = x
    rw [pr_mk]
    simp only [Equiv.symm_apply_apply]
    change bop A (bop A x x0) (bop A x0 x) = x
    rw [bop_rect, bop_idem]

theorem band_essSurj : IsEssSurj (bandFunctor S1 S1_mul) := by
  intro A
  have hn : 0 < A.carrier.1 := A.carrier.2
  exact ⟨bandOf A ⟨0, hn⟩, ⟨bandIso A ⟨0, hn⟩⟩⟩

theorem S1_pos : ∀ n, S1 n → 0 < n := fun _ h => h

theorem em_S1_ccc : IsCartesianClosed (emCat (readerMonad S1 S1_mul)) :=
  (ccc_iff (bandFunctor S1 S1_mul) (bandFunctor_full S1 S1_mul S1_pos) band_essSurj
    (bandFunctor_faithful S1 S1_mul S1_pos)).1
    (prodc_ccc (finCat_ccc S1 S1_one S1_mul S1_pow) (finCat_ccc S1 S1_one S1_mul S1_pow))

end Ess

/-! ### Part 4: the Eilenberg-Moore category over sizes `0, 6^k` is not Cartesian closed. -/

section Part4

theorem S6_11 : S6 (1 * 1) := Or.inr ⟨0, rfl⟩
theorem S6_23 : S6 (2 * 3) := Or.inr ⟨1, rfl⟩
theorem S6_32 : S6 (3 * 2) := Or.inr ⟨1, rfl⟩

def U6 : EMAlg (readerMonad S6 S6_mul) := bandAlg S6 S6_mul 1 1 S6_11
def X6 : EMAlg (readerMonad S6 S6_mul) := bandAlg S6 S6_mul 2 3 S6_23
def Y6 : EMAlg (readerMonad S6 S6_mul) := bandAlg S6 S6_mul 3 2 S6_32

theorem fin11_eq (x y : Fin (1 * 1)) : x = y := Fin.ext (by have := x.2; have := y.2; omega)

def toU6 (B : EMAlg (readerMonad S6 S6_mul)) : EMHom B U6 where
  val := fun _ => (⟨0, by norm_num⟩ : Fin (1 * 1))
  comm := funext fun _ => fin11_eq _ _

def constHom (E : EMAlg (readerMonad S6 S6_mul)) (e : Fin E.carrier.1) : EMHom U6 E where
  val := fun _ => e
  comm := funext fun _ => (bop_idem E e).symm

theorem card_U6_hom (E : EMAlg (readerMonad S6 S6_mul)) : Nat.card (EMHom U6 E) = E.carrier.1 := by
  have hb : Function.Bijective (constHom E) := by
    constructor
    · intro e e' h
      exact congrFun (congrArg EMHom.val h) (⟨0, by norm_num⟩ : Fin (1 * 1))
    · intro g
      refine ⟨g.val (⟨0, by norm_num⟩ : Fin (1 * 1)), emHom_ext _ _ (funext fun z => ?_)⟩
      change g.val _ = g.val z
      exact congrArg g.val (fin11_eq _ _)
  rw [← Nat.card_eq_of_bijective _ hb, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem card_X6_Y6 : Nat.card (EMHom X6 Y6) = 72 := by
  have hb : Function.Bijective (fun p : (Fin 2 → Fin 3) × (Fin 3 → Fin 2) =>
      bandMap S6 S6_mul S6_23 S6_32 p.1 p.2) := by
    constructor
    · intro p q h
      obtain ⟨h1, h2⟩ := bandMap_inj S6 S6_mul S6_23 S6_32 (by norm_num) (by norm_num) _ _ _ _ h
      exact Prod.ext h1 h2
    · intro g
      obtain ⟨f, g', h⟩ := bandMap_surj S6 S6_mul S6_23 S6_32 (by norm_num) (by norm_num) g
      exact ⟨(f, g'), h⟩
  refine (Nat.card_eq_of_bijective _ hb).symm.trans ?_
  rw [Nat.card_eq_fintype_card]
  simp [Fintype.card_prod, Fintype.card_fun]

theorem U6_prod : IsProductCone (emCat (readerMonad S6 S6_mul)) X6 U6 X6 (toU6 X6)
    ((emCat (readerMonad S6 S6_mul)).id X6) := by
  intro Z f g
  refine ⟨g, ?_, (emCat (readerMonad S6 S6_mul)).comp_id g, ?_⟩
  · exact emHom_ext _ _ (funext fun _ => fin11_eq _ _)
  · intro h' _ e2
    exact ((emCat (readerMonad S6 S6_mul)).comp_id h').symm.trans e2

theorem not_S6_72 : ¬ S6 72 := by
  rintro (h | ⟨k, hk⟩)
  · omega
  · rcases Nat.lt_or_ge k 3 with h | h
    · interval_cases k <;> simp at hk
    · have : 6 ^ 3 ≤ 6 ^ k := Nat.pow_le_pow_right (by norm_num) h
      omega

theorem em_S6_not_ccc : ¬ IsCartesianClosed (emCat (readerMonad S6 S6_mul)) := by
  rintro ⟨_, _, hexp⟩
  obtain ⟨E, P, p₁, p₂, ev, hE⟩ := hexp X6 Y6
  let K := emCat (readerMonad S6 S6_mul)
  choose mf hm1 hm2 hmu using fun g : EMHom U6 E =>
    hE.1 X6 (K.comp (toU6 X6) g) (K.id X6)
  have cond : ∀ (g : EMHom U6 E) (m : K.Hom X6 P), K.comp m p₁ = K.comp (toU6 X6) g →
      K.comp m p₂ = K.id X6 → K.comp m ev = K.comp (mf g) ev := by
    intro g m e1 e2
    rw [hmu g m e1 e2]
  have hb : Function.Bijective (fun g : EMHom U6 E => (K.comp (mf g) ev : EMHom X6 Y6)) := by
    constructor
    · intro g g' h
      obtain ⟨g0, _, hu⟩ := hE.2 U6 X6 (toU6 X6) (K.id X6) U6_prod (K.comp (mf g) ev)
      have a1 := hu g (cond g)
      have a2 := hu g' (fun m e1 e2 => (cond g' m e1 e2).trans h.symm)
      rw [a1, a2]
    · intro f
      obtain ⟨g0, hg0, _⟩ := hE.2 U6 X6 (toU6 X6) (K.id X6) U6_prod f
      exact ⟨g0, hg0 (mf g0) (hm1 g0) (hm2 g0)⟩
  have hc := Nat.card_eq_of_bijective _ hb
  have hc' : E.carrier.1 = 72 := (card_U6_hom E).symm.trans (hc.trans card_X6_Y6)
  have hs := E.carrier.2
  rw [hc'] at hs
  exact not_S6_72 hs

end Part4

/-- Assembly of the four parts. -/
theorem assembled :
    (∀ {C : SmallCat} (T : Monad C),
      IsEssSurj (comparisonFunctor T) →
      (IsCartesianClosed (kleisliCat T) ↔ IsCartesianClosed (emCat T))) ∧
    (∀ {C : SmallCat} (T : Monad C),
      IsIdempotentMonad T →
      (IsCartesianClosed (kleisliCat T) ↔ IsCartesianClosed (emCat T))) ∧
    (∃ (C : SmallCat) (T : Monad C),
      ¬ IsIdempotentMonad T ∧
      ¬ IsEssSurj (comparisonFunctor T) ∧
      IsCartesianClosed (kleisliCat T) ∧
      IsCartesianClosed (emCat T)) ∧
    (∃ (C : SmallCat) (T : Monad C),
      IsCartesianClosed C ∧
      IsCartesianClosed (kleisliCat T) ∧
      ¬ IsCartesianClosed (emCat T)) :=
  ⟨part1, part2,
   ⟨finCat S1, readerMonad S1 S1_mul, reader_not_idem S1 S1_mul S1_two,
    reader_not_essSurj S1 S1_mul S1_two, kl_reader_ccc S1 S1_mul S1_one S1_pow, em_S1_ccc⟩,
   ⟨finCat S6, readerMonad S6 S6_mul, finCat_ccc S6 S6_one S6_mul S6_pow,
    kl_reader_ccc S6 S6_mul S6_one S6_pow, em_S6_not_ccc⟩⟩

end OMA.P29962

theorem OMA.solution : type_of% @OMA.S_mo_29962.main := OMA.P29962.assembled
