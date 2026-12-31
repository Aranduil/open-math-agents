import OMAStatements.S_mo_434896
import Mathlib

namespace OMA.P_mo_434896
open OMA.S_mo_434896

theorem hom_ext {C : SmallCat} {X Y : Psh C} {f g : PshHom X Y}
    (h : ∀ c x, f.app c x = g.app c x) : f = g := by
  cases f; cases g; congr; ext; apply h

theorem bijIso {C : SmallCat} {X Y : Psh C} (f : PshHom X Y)
    (h : ∀ c, Function.Bijective (f.app c)) : Nonempty (PshIso X Y) := by
  choose g hl hr using fun c => Function.bijective_iff_has_inverse.1 (h c)
  exact ⟨f, ⟨g, fun a y => (h _).1 (by rw [hr, f.nat, hr])⟩, hom_ext hl, hom_ext hr⟩

theorem push {C : SmallCat} {I : DirectedPoset} (D : DirDiag I C) {i j k m : I.I} {c : C.Ob}
    {h : I.le i k} {l : I.le j k} (t : I.le k m) {x y} (e : (D.map h).app c x = (D.map l).app c y) :
    (D.map (I.trans h t)).app c x = (D.map (I.trans l t)).app c y := by
  rw [D.map_trans h t, D.map_trans l t]; exact congrArg _ e

theorem mk_map {C : SmallCat} {I : DirectedPoset} (D : DirDiag I C) {i k : I.I} (h : I.le i k) (c : C.Ob)
    (x : (D.obj i).obj c) : Quot.mk (DirColimRel D c) ⟨k, (D.map h).app c x⟩ = Quot.mk _ ⟨i, x⟩ :=
  Quot.sound ⟨k, I.refl k, h, by rw [D.map_refl]; rfl⟩

theorem colim_exact {C : SmallCat} {I : DirectedPoset} (D : DirDiag I C) (c : C.Ob)
    {a b : Σ i : I.I, (D.obj i).obj c}
    (h : Quot.mk (DirColimRel D c) a = Quot.mk _ b) : DirColimRel D c a b :=
  (Equivalence.eqvGen_iff ⟨fun a => ⟨a.1, I.refl _, I.refl _, rfl⟩,
    fun ⟨k, ha, hb, e⟩ => ⟨k, hb, ha, e.symm⟩,
    fun ⟨k, _, _, e⟩ ⟨l, _, _, e'⟩ =>
      let ⟨m, hk, hl⟩ := I.directed k l
      ⟨m, _, _, (push D hk e).trans (push D hl e')⟩⟩).1 (Quot.eqvGen_exact h)

theorem commute (C : SmallCat) (I : DirectedPoset) : FilteredCommutesWithFinLim C I := by
  refine ⟨?_, fun A B => ?_, fun {A B} α β => ?_⟩
  · refine bijIso (Y := pshTerminal C) ⟨fun _ _ => ⟨⟩, fun _ _ => rfl⟩ fun c =>
      ⟨?_, fun x => ⟨Quot.mk _ ⟨I.nonempty.some, x⟩, rfl⟩⟩
    rintro ⟨a⟩ ⟨b⟩ _
    obtain ⟨k, ha, hb⟩ := I.directed a.1 b.1
    exact Quot.sound ⟨k, ha, hb, rfl⟩
  · refine bijIso (X := dirColim (prodDiag A B)) (Y := pshProd (dirColim A) (dirColim B))
      ⟨fun _ => Quot.lift (fun a => (Quot.mk _ ⟨a.1, a.2.1⟩, Quot.mk _ ⟨a.1, a.2.2⟩))
        fun _ _ ⟨k, ha, hb, e⟩ => Prod.ext (Quot.sound ⟨k, ha, hb, congrArg Prod.fst e⟩)
          (Quot.sound ⟨k, ha, hb, congrArg Prod.snd e⟩), fun _ => Quot.ind fun _ => rfl⟩
      fun c => ⟨?_, ?_⟩
    · rintro ⟨a⟩ ⟨b⟩ e
      obtain ⟨k, _, _, ek⟩ := colim_exact A c (congrArg Prod.fst e)
      obtain ⟨l, _, _, el⟩ := colim_exact B c (congrArg Prod.snd e)
      obtain ⟨m, hk, hl⟩ := I.directed k l
      exact Quot.sound ⟨m, _, _, Prod.ext (push A hk ek) (push B hl el)⟩
    · rintro ⟨⟨a⟩, ⟨b⟩⟩
      obtain ⟨k, ha, hb⟩ := I.directed a.1 b.1
      exact ⟨Quot.mk _ ⟨k, (A.map ha).app c a.2, (B.map hb).app c b.2⟩,
        Prod.ext (mk_map A ha c _) (mk_map B hb c _)⟩
  · refine bijIso (X := dirColim (eqDiag α β)) (Y := pshEq (dirColimMap α) (dirColimMap β))
      ⟨fun c => Quot.lift (fun a => ⟨Quot.mk _ ⟨a.1, a.2.1⟩, congrArg (fun x => Quot.mk (DirColimRel B c) ⟨a.1, x⟩) a.2.2⟩)
        fun _ _ ⟨k, ha, hb, e⟩ => Subtype.ext (Quot.sound ⟨k, ha, hb, congrArg Subtype.val e⟩),
        fun _ => Quot.ind fun _ => rfl⟩ fun c => ⟨?_, ?_⟩
    · rintro ⟨a⟩ ⟨b⟩ e
      obtain ⟨k, ha, hb, ek⟩ := colim_exact A c (congrArg Subtype.val e)
      exact Quot.sound ⟨k, ha, hb, Subtype.ext ek⟩
    · rintro ⟨⟨a⟩, e⟩
      obtain ⟨k, ha, _, ek⟩ := colim_exact B c e
      exact ⟨Quot.mk _ ⟨k, (A.map ha).app c a.2, (congrArg (fun f => f.app c a.2) (α.nat ha)).trans
          (ek.trans (congrArg (fun f => f.app c a.2) (β.nat ha)).symm)⟩, Subtype.ext (mk_map A ha c _)⟩

def rep {C : SmallCat} (d : C.Ob) : Psh C :=
  ⟨fun c => C.Hom c d, fun f g => C.comp g f, fun _ => C.comp_id, fun g f x => (C.comp_assoc x g f).symm⟩

def fromRep {C : SmallCat} {X : Psh C} (v : ∀ c, X.obj c) : PshHom (coprodRep C) X :=
  ⟨fun _ a => X.map a.2 (v a.1), fun f a => X.map_comp a.2 f _⟩

theorem projective (C : SmallCat) : IsRegularProjective (coprodRep C) := by
  intro X Y p hp f
  choose v hv using fun c => hp c (f.app c ⟨c,C.id c⟩)
  refine ⟨fromRep v, hom_ext fun c ⟨d, h⟩ => ?_⟩
  simp [pshComp, fromRep, p.nat, hv]
  exact (f.nat h _).symm.trans (congrArg (fun g => f.app c ⟨d, g⟩) (C.id_comp h))

theorem generator (C : SmallCat) : IsGenerator (coprodRep C) ↔ IsStronglyConnected C := by
  classical
  constructor
  · intro hg c d
    by_contra hn
    let Y : Psh C := ⟨fun _ => Bool, fun _ x => x, fun _ _ => rfl, fun _ _ _ => rfl⟩
    have e := hg (X := rep d) (Y := Y) ⟨fun _ _ => true, fun _ _ => rfl⟩ ⟨fun _ _ => false, fun _ _ => rfl⟩
      fun k => (hn ⟨k.app c ⟨c,C.id c⟩⟩).elim
    cases congrArg (fun h => h.app d (C.id d)) e
  · intro hs X Y f g e
    refine hom_ext fun c x => ?_
    have h := congrArg (fun k : PshHom (coprodRep C) Y => k.app c ⟨c,C.id c⟩)
      (e (fromRep (Function.update (fun d => X.map (hs d c).some x) c x)))
    simpa [pshComp, fromRep, X.map_id] using h

def Ndir : DirectedPoset := ⟨Nat, (· ≤ ·), le_refl, le_trans, ⟨0⟩, exists_ge_ge⟩

def Bounded (K : Psh SimplexCat) (n : Nat) (c : SimplexCat.Ob) (x : K.obj c) :=
  ∃ d : Nat, d ≤ n ∧ ∃ (a : SimplexCat.Hom c d) (y : K.obj d), K.map a y = x

def truncK (K : Psh SimplexCat) (n : Nat) : Psh SimplexCat :=
  ⟨fun c => {x : K.obj c // Bounded K n c x},
    fun h x => ⟨K.map h x.1, let ⟨d, hd, a, y, e⟩ := x.2; ⟨d, hd, SimplexCat.comp a h, y, (K.map_comp _ _ _).trans (congrArg _ e)⟩⟩,
    fun _ _ => Subtype.ext (K.map_id _ _), fun _ _ _ => Subtype.ext (K.map_comp _ _ _)⟩

def truncD (K : Psh SimplexCat) : DirDiag Ndir SimplexCat where
  obj := truncK K
  map h := ⟨fun _ x => ⟨x.1, x.2.imp fun _ H => ⟨H.1.trans h, H.2⟩⟩, fun _ _ => rfl⟩
  map_refl _ := rfl
  map_trans _ _ := rfl

def toTrunc (K : Psh SimplexCat) : PshHom K (dirColim (truncD K)) where
  app c x := Quot.mk _ ⟨c, x, c, le_rfl, SimplexCat.id c, x, K.map_id c x⟩
  nat {c d} _ _ := let ⟨_, h, k⟩ := Ndir.directed c d; Quot.sound ⟨_, h, k, rfl⟩

theorem boundedK (K : Psh SimplexCat) (hk : IsCompact K) :
    ∃ n : Nat, ∀ c x, Bounded K n c x := by
  obtain ⟨n, g, e⟩ := hk Ndir (truncD K) (toTrunc K)
  refine ⟨n, fun c x => ?_⟩
  have h : (g.app c x).1 = x := congrArg (Quot.lift (fun a => a.2.1) fun _ _ ⟨_, _, _, e⟩ => congrArg Subtype.val e)
    (congrArg (fun f => f.app c x) e)
  exact h ▸ (g.app c x).2

theorem not_gen (K : Psh SimplexCat) (hk : IsCompact K) : ¬ IsGenerator K := by
  obtain ⟨n, hn⟩ := boundedK K hk
  let d : SimplexCat.Ob := n + 1
  let Y : Psh SimplexCat :=
    ⟨fun c => ∀ b, SimplexCat.Hom b c → Prop,
      fun a p b h => p b (SimplexCat.comp a h), fun _ _ => rfl, fun _ _ _ => rfl⟩
  intro hg
  have e := hg (X := rep d) (Y := Y) ⟨fun _ _ _ _ => False, fun _ _ => rfl⟩
    ⟨fun _ x _ h => Function.Surjective (SimplexCat.comp x h).1, fun _ _ => rfl⟩ fun k => hom_ext fun c x => by
      obtain ⟨l, hl, a, y, rfl⟩ := hn c x
      simp only [pshComp, k.nat a y]
      funext b h
      refine (eq_false fun hs => ?_).symm
      have hc := Fintype.card_le_of_surjective (k.app l y).1 (.of_comp hs)
      simp at hc
      omega
  exact (congrArg (fun t => t.app d (SimplexCat.id d) d (SimplexCat.id d)) e).mpr fun z => ⟨z, rfl⟩

def disc (α : Type) : SmallCat :=
  ⟨α, fun a b => PLift (a = b), fun _ => ⟨rfl⟩, fun g f => ⟨f.down.trans g.down⟩,
    fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

end OMA.P_mo_434896

section
open OMA.S_mo_434896 OMA.P_mo_434896

theorem OMA.solution : type_of% @OMA.S_mo_434896.main := by
  have hs : IsStronglyConnected SimplexCat := fun _ _ => ⟨⟨fun _ => Fin.last _, fun _ _ _ => le_rfl⟩⟩
  have hd : ¬ IsStronglyConnected (disc Bool) := fun h => by
    obtain ⟨⟨e⟩⟩ := h true false
    contradiction
  refine ⟨⟨hs, (generator _).2 hs, projective _, not_gen⟩, commute, generator,
    ⟨_, hd, mt (generator _).1 hd⟩, disc Empty, coprodRep _,
    fun I _ _ => ⟨I.nonempty.some, ⟨nofun, fun {c} => c.elim⟩, hom_ext nofun⟩, (generator _).2 (Empty.elim ·), projective _⟩

end
