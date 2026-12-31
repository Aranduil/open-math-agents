import OMAStatements.S_mo_434950
import Mathlib

-- Credit: @pankajarm


namespace OMA.X434950

open CategoryTheory CategoryTheory.Limits OMA.S_mo_434950

variable {O : Operad} {D : Type 1} [Category.{0} D] [HasFiniteCoproducts D]

noncomputable def codiag (O : Operad) (X : D) : Alg O D where
  X := X
  act _ := Sigma.desc fun _ => 𝟙 X
  act_unit := rfl
  act_map _ _ := by ext; simp
  act_comp _ _ := by ext; simp

lemma act_ins (A : Alg O D) {S : Type} [Finite S] (o : O.ops S) (s : S)
    (c : ∀ s' : S, s' ≠ s → O.ops PEmpty) :
    Sigma.ι (fun _ : PUnit => A.X) PUnit.unit ≫ A.act (O.ins o s c) =
      Sigma.ι (fun _ : S => A.X) s ≫ A.act o := by
  simp [Operad.ins, Operad.sigmaEqUnit, A.act_map, A.act_comp, A.act_unit]

def Cond1 (O : Operad) : Prop :=
  IsEmpty (O.ops PEmpty) → ∀ (S : Type) [Finite S], Nonempty (O.ops S) → Nat.card S = 1

def Cond2 (O : Operad) : Prop :=
  ∀ (N : Type) [Monoid N] (h : O.ops PUnit → N), h O.unit = 1 →
    (∀ u v, h (O.mul u v) = h u * h v) →
    (∀ (S : Type) [Finite S] (o : O.ops S) (s : S) (c c' : ∀ s' : S, s' ≠ s → O.ops PEmpty),
      h (O.ins o s c) = h (O.ins o s c')) →
    ∀ u, h u = 1

lemma exists_c (h1 : Cond1 O) {S : Type} [Finite S] (o : O.ops S) (s : S) :
    Nonempty (∀ s' : S, s' ≠ s → O.ops PEmpty) := by
  by_contra hc
  have := (Nat.card_eq_one_iff_unique.1 (h1 ⟨fun x => hc ⟨fun _ _ => x⟩⟩ S ⟨o⟩)).1
  exact hc ⟨fun _ h => (h (Subsingleton.elim _ _)).elim⟩

lemma act_eq_codiag (h1 : Cond1 O) (h2 : Cond2 O) (A : Alg O D) {S : Type} [Finite S]
    (o : O.ops S) : A.act o = Limits.Sigma.desc (fun _ => 𝟙 A.X) := by
  ext s
  obtain ⟨c⟩ := exists_c h1 o s
  rw [Sigma.ι_desc, ← act_ins A o s c]
  refine h2 (End A.X) (fun u => Sigma.ι (fun _ : PUnit => A.X) ⟨⟩ ≫ A.act u) ?_ (fun u v => ?_)
    (fun _ _ _ _ _ _ => by simp only [act_ins]) _
  · simp [A.act_unit, End.one_def]
  · simp [Operad.mul, A.act_map, A.act_comp, End.mul_def]

lemma suff (h1 : Cond1 O) (h2 : Cond2 O) : (Alg.forget O D).IsEquivalence where
  faithful := ⟨fun {_ _} ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩
  full := ⟨fun {A B} (g : A.X ⟶ B.X) => ⟨⟨g, fun _ => by ext; simp [act_eq_codiag h1 h2]⟩, rfl⟩⟩
  essSurj := ⟨fun Y => ⟨codiag O Y, ⟨Iso.refl _⟩⟩⟩

lemma cond2_end : Cond2 (Operad.endOperad Bool) := by
  intro N _ h hunit _ hins u
  have e : ∀ b, (Operad.endOperad Bool).ins (S := Bool) (fun w => cond (w false) (u fun _ => w true) (w true)) true
      (fun _ _ _ => b) = fun v => cond b (u v) (v ⟨⟩) := fun b => by
    funext v
    simp [Operad.ins, Operad.endOperad]
  have := hins Bool (fun w => cond (w false) (u fun _ => w true) (w true)) true (fun _ _ _ => true) fun _ _ _ => false
  rw [e, e] at this
  exact this.trans hunit

open Classical in
noncomputable def qf (O : Operad) {S : Type} (s : S) (c : ∀ s' : S, s' ≠ s → O.ops PEmpty)
    (s' : S) : O.ops (PLift (s' = s)) :=
  if h : s' = s then O.map (Operad.eqUnit h) O.unit else O.map (Operad.neEmpty h) (c s' h)

lemma ins_eq {S : Type} [Finite S] (o : O.ops S) (s : S) (c : ∀ s' : S, s' ≠ s → O.ops PEmpty) :
    O.ins o s c = O.map (Operad.sigmaEqUnit s) (O.comp o (qf O s c)) := rfl

lemma qf_pos {S : Type} {s s' : S} (c : ∀ s' : S, s' ≠ s → O.ops PEmpty) (h : s' = s) :
    qf O s c s' = O.map (Operad.eqUnit h) O.unit := dif_pos h

lemma qf_neg {S : Type} {s s' : S} (c : ∀ s' : S, s' ≠ s → O.ops PEmpty) (h : ¬ s' = s) :
    qf O s c s' = O.map (Operad.neEmpty h) (c s' h) := dif_neg h

lemma map_map {X Y Z : Type} [Finite X] [Finite Y] [Finite Z] (e : X ≃ Y) (e' : Y ≃ Z)
    (o : O.ops X) : O.map e' (O.map e o) = O.map (e.trans e') o := (O.map_trans e e' o).symm

lemma map_unit_eq {X : Type} [Finite X] (e e' : X ≃ PUnit) (o : O.ops X) :
    O.map e o = O.map e' o := by rw [Subsingleton.elim e e']

lemma qf_comp {S T : Type} (f : T → S) {s : S} {t : T} (hf : ∀ x, x = t ↔ f x = s)
    (c : ∀ s' : S, s' ≠ s → O.ops PEmpty) :
    qf O t (fun y h => c (f y) (mt (hf y).2 h)) = fun x =>
      O.map (Equiv.plift.trans ((Equiv.ofIff (hf x).symm).trans Equiv.plift.symm)) (qf O s c (f x)) := by
  funext x
  by_cases h : x = t
  · rw [qf_pos c ((hf x).1 h), qf_pos _ h, map_map]; rfl
  · rw [qf_neg c (mt (hf x).2 h), qf_neg _ h, map_map]; rfl

lemma L0 (u : O.ops PUnit) (c : ∀ s' : PUnit, s' ≠ PUnit.unit → O.ops PEmpty) :
    O.ins u PUnit.unit c = u := by
  rw [ins_eq, show qf O PUnit.unit c = fun _ => O.map (Operad.eqUnit rfl) O.unit from funext fun _ => qf_pos c rfl,
    O.comp_map_right, O.comp_unit, map_map, map_map, map_unit_eq _ (Equiv.refl _), O.map_refl]

lemma L1 {S S' : Type} [Finite S] [Finite S'] (σ : S ≃ S') (o : O.ops S) (s' : S')
    (c : ∀ x : S', x ≠ s' → O.ops PEmpty) :
    O.ins (O.map σ o) s' c =
      O.ins o (σ.symm s') (fun y h => c (σ y) (mt σ.eq_symm_apply.2 h)) := by
  rw [ins_eq, ins_eq, O.comp_map_left, qf_comp σ (fun _ => σ.eq_symm_apply) c, O.comp_map_right, map_map, map_map]
  exact map_unit_eq _ _ _

lemma L2 {S : Type} [Finite S] {T : S → Type} [∀ s, Finite (T s)] (o : O.ops S)
    (p : ∀ s, O.ops (T s)) (s0 : S) (t0 : T s0)
    (c : ∀ x : (Σ s, T s), x ≠ ⟨s0, t0⟩ → O.ops PEmpty) :
    ∃ c1 c2, O.ins (O.comp o p) ⟨s0, t0⟩ c = O.mul (O.ins o s0 c1) (O.ins (p s0) t0 c2) := by
  have hf : ∀ t, t = t0 ↔ Sigma.mk s0 t = ⟨s0, t0⟩ := fun _ => sigma_mk_injective.eq_iff.symm
  let c2 := fun t (h : t ≠ t0) => c ⟨s0, t⟩ (mt (hf t).2 h)
  let c1 : ∀ s : S, s ≠ s0 → O.ops PEmpty := fun s h =>
    have : IsEmpty (Σ t : T s, PLift ((⟨s, t⟩ : Σ s, T s) = ⟨s0, t0⟩)) :=
      ⟨fun x => h (congrArg Sigma.fst x.2.down)⟩
    O.map (Equiv.equivPEmpty _) (O.comp (p s) (fun t => qf O (⟨s0, t0⟩ : Σ s, T s) c ⟨s, t⟩))
  refine ⟨c1, c2, ?_⟩
  rw [Operad.mul, ins_eq, ins_eq o, O.assoc, O.comp_map_left, O.assoc]
  have hτ : ∀ s, ∃ τ, O.comp (qf O s0 c1 s) (fun _ => O.ins (p s0) t0 c2) =
      O.map τ (O.comp (p s) (fun t => qf O (⟨s0, t0⟩ : Σ s, T s) c ⟨s, t⟩)) := by
    intro s
    by_cases h : s = s0
    · subst s
      rw [qf_pos c1 rfl, O.comp_map_left, O.unit_comp, ins_eq, qf_comp (Sigma.mk s0) hf c, O.comp_map_right,
        map_map, map_map, map_map]
      exact ⟨_, rfl⟩
    · rw [qf_neg c1 h, O.comp_map_left, show (fun _ : PEmpty => O.ins (p s0) t0 c2) = fun _ => O.unit from
        funext (·.elim), O.comp_unit, map_map]
      exact ⟨_, map_map _ _ _⟩
  choose τ hτ using hτ
  rw [funext hτ, O.comp_map_right, map_map, map_map, map_map, map_map]
  exact map_unit_eq _ _ _

lemma uniq_type (hE : (Alg.forget O Type).IsEquivalence) (A : Alg O Type) {S : Type} [Finite S]
    (o : O.ops S) : A.act o = Limits.Sigma.desc (fun _ => 𝟙 A.X) := by
  obtain ⟨⟨f, c⟩, rfl : f = 𝟙 A.X⟩ := (Alg.forget O Type).map_surjective (X := A) (Y := codiag O A.X) (𝟙 A.X)
  simpa [codiag] using c o

lemma sub_sigma {S : Type} {T : S → Type} (hT : ∀ s, Nonempty (T s)) (s : S) :
    Subsingleton (Σ s, T s) ↔ Subsingleton S ∧ Subsingleton (T s) :=
  ⟨fun _ => ⟨Function.Injective.subsingleton (f := fun a => Sigma.mk a (hT a).some) fun _ _ h => congrArg Sigma.fst h,
    sigma_mk_injective.subsingleton (β := Sigma T)⟩, fun ⟨_, h⟩ =>
    have : ∀ a, Subsingleton (T a) := fun a => Subsingleton.elim s a ▸ h
    Sigma.fst_injective.subsingleton⟩

lemma nec1 (hE : (Alg.forget O Type).IsEquivalence) : Cond1 O := by
  intro hemp S _ ⟨o⟩
  have hne : ∀ {X : Type} [Finite X], O.ops X → Nonempty X := fun x => by
    by_contra hX
    rw [not_nonempty_iff] at hX
    exact hemp.false (O.map (Equiv.equivPEmpty _) x)
  let A : Alg O Type :=
    { X := Prop
      act := fun {S} _ _ => Sigma.desc fun _ => TypeCat.ofHom fun x => Subsingleton S ∧ x
      act_unit := by
        ext
        simp [show Subsingleton PUnit from inferInstance]
      act_map := fun σ _ => by
        ext
        simp [σ.subsingleton_congr]
      act_comp := fun _ p => by
        ext ⟨s, t⟩ x
        simp [sub_sigma (fun s => hne (p s)) s, and_assoc] }
  obtain ⟨s⟩ := hne o
  have := congrArg (fun f => (Sigma.ι (fun _ : S => A.X) s ≫ f) True) (uniq_type hE A o)
  simp [A] at this
  exact Nat.card_eq_one_iff_unique.2 ⟨this, ⟨s⟩⟩

lemma nec2 (hE : (Alg.forget O Type).IsEquivalence) : Cond2 O := by
  intro N _ h hunit hmul hins u
  have h1 := nec1 hE
  let A : Alg O Type :=
    { X := N
      act := fun o => Sigma.desc fun s => TypeCat.ofHom fun x : N => h (O.ins o s (exists_c h1 o s).some) * x
      act_unit := by
        ext ⟨⟩ x
        simp [L0, hunit]
      act_map := fun σ o => by
        ext j x
        simp [L1]
        congr 1
        apply hins
      act_comp := fun o p => by
        ext ⟨s, t⟩ x
        simp
        rw [(L2 o p s t _).choose_spec.choose_spec, hmul, mul_assoc]
        congr 1
        apply hins
        congr 1
        apply hins }
  have := congrArg (fun f => (Sigma.ι (fun _ : PUnit => A.X) ⟨⟩ ≫ f) (1 : N)) (uniq_type hE A u)
  simpa [A, L0] using this

end OMA.X434950

theorem OMA.solution : type_of% @OMA.S_mo_434950.main :=
  ⟨fun _ => ⟨fun hE => ⟨OMA.X434950.nec1 (hE Type), OMA.X434950.nec2 (hE Type)⟩,
    fun ⟨h1, h2⟩ _ _ _ => OMA.X434950.suff h1 h2⟩,
    ⟨⟨fun _ => true, fun _ => false, fun h => Bool.noConfusion (congrFun h fun _ => true)⟩⟩,
    fun _ _ _ => OMA.X434950.suff (fun h => (h.false fun _ => true).elim) OMA.X434950.cond2_end⟩
