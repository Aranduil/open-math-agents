import OMAStatements.S_mo_248810

-- Problem: Which Drinfeld centers are balanced monoidal, i.e. have a twist?
-- Upstream: statements/mo-248810.lean (declaration OMA.S_mo_248810.main)
-- Credit: @JohannesDav

section

open CategoryTheory MonoidalCategory

/- Counterexample: objects `ℕ` with tensor `+`, morphisms are integers, existing iff
`min a 2 = min b 2`. A morphism survives tensoring only next to the unit object. -/
instance : SmallCategory ℕ where
  Hom a b := {_v : ℤ // min a 2 = min b 2}
  id _ := ⟨0, rfl⟩
  comp f g := ⟨f.1 + g.1, f.2.trans g.2⟩
  id_comp _ := Subtype.ext (zero_add _)
  comp_id _ := Subtype.ext (add_zero _)
  assoc _ _ _ := Subtype.ext (add_assoc _ _ _)

@[simp] lemma moExt {a b : ℕ} (f g : a ⟶ b) : f = g ↔ f.1 = g.1 := Subtype.ext_iff
@[simp] lemma moComp {a b d : ℕ} (f : a ⟶ b) (g : b ⟶ d) : (f ≫ g).1 = f.1 + g.1 := rfl
@[simp] lemma moId (a : ℕ) : (𝟙 a : a ⟶ a).1 = 0 := rfl

@[simp] def moIso {a b : ℕ} (v : ℤ) (h : a = b) : a ≅ b :=
  { hom := ⟨v, h ▸ rfl⟩, inv := ⟨-v, h ▸ rfl⟩ }

instance : MonoidalCategoryStruct ℕ where
  tensorObj := (· + ·)
  whiskerLeft a _ _ g := ⟨ite (a = 0) g.1 0, by have := g.2; omega⟩
  whiskerRight f c := ⟨ite (c = 0) f.1 0, by have := f.2; omega⟩
  tensorUnit := 0
  associator _ _ _ := moIso 0 (add_assoc _ _ _)
  leftUnitor _ := moIso 0 (zero_add _)
  rightUnitor _ := moIso 0 (add_zero _)

@[simp] lemma moObj (a b : ℕ) : a ⊗ b = a + b := rfl
@[simp] lemma moAssoc (a b c : ℕ) : α_ a b c = moIso 0 (add_assoc a b c) := rfl
@[simp] lemma moLeft (a) {b d : ℕ} (g : b ⟶ d) : (a ◁ g).1 = ite (a = 0) g.1 0 := rfl
@[simp] lemma moRight {a b : ℕ} (f : a ⟶ b) (d) : (f ▷ d).1 = ite (d = 0) f.1 0 := rfl
@[simp] lemma moHom {a b c d : ℕ} (f : a ⟶ b) (g : c ⟶ d) : f ⊗ₘ g = f ▷ c ≫ b ◁ g := rfl

instance : MonoidalCategory ℕ where
  tensorHom_comp_tensorHom _ f g _ := by
    have := f.2
    have := g.2
    simp
    split_ifs <;> omega
  associator_naturality _ _ _ := by
    simp
    split_ifs <;> omega
  leftUnitor_naturality _ := Subtype.ext (add_comm _ _)
  rightUnitor_naturality _ := Subtype.ext (add_comm _ _)

/- The object `1` of the center, with half-braiding `1` at `1` and `0` elsewhere. -/
def moX : Center ℕ :=
  ⟨1,
    { β := fun u => moIso (ite (min u 2 = 1) 1 0) (add_comm _ _)
      monoidal := fun u v => by
        simp
        split_ifs <;> omega
      naturality := fun f => by simp [f.2] }⟩

/- A twist is `2` on `moX ⊗ moX` and `0` on `(moX ⊗ moX) ⊗ moX`, yet there is a morphism of
value `0` between them in the center. -/
theorem OMA.solution : type_of% @OMA.S_mo_248810.main := by
  intro hall
  obtain ⟨θ, hθ⟩ := hall ℕ
  have h := θ.hom.naturality
    (⟨⟨0, rfl⟩, fun u => Subtype.ext (by cases u <;> rfl)⟩ :
      (moX ⊗ moX) ⊗ moX ⟶ moX ⊗ moX)
  rw [hθ, hθ] at h
  cases (congrArg (·.f.1) h : (2 : ℤ) = 0)

end
