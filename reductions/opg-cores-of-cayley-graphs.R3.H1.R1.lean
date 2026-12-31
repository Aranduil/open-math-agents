import OMAReductions.R_opg_cores_of_cayley_graphs_R3

/-!
Four translates of the center of the section operation.
Credit: @qixingyiguan
This is a different quarter bound from the parent reduction. It concerns
translations commuting with every translation, not rigid components.
No determining pair is needed. The general bound H1 is proved below.
-/
namespace OMA.R_opg_cores_of_cayley_graphs_R3_H1_R1

open scoped Classical
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (o : W) (f : W → W → W),
    (∀ x, f x o = x) → (∀ x, f x x = o) → (∀ x y, f x y = f y x) →
    (∀ x, Function.Injective (f x)) →
    (∃ a b t, f a (f b t) ≠ f b (f a t)) →
    4 * Nat.card {c : W // ∀ x y, f c (f x y) = f x (f c y)} ≤ Fintype.card W

def H2 : Prop :=
  ∀ (k : ℕ) (W : Type) [Fintype W] (H : SimpleGraph W),
    (∀ g : H →g H, Function.Bijective g) →
    ∀ (i : W → (Fin k → ZMod 2)) (p : (Fin k → ZMod 2) → W),
    (∀ a, p (i a) = a) →
    (∀ t x y, H.Adj x y → H.Adj (p (i x + t)) (p (i y + t))) →
    let R := fun a b : W => ∀ f g : H →g H,
      f a = g a → f b = g b → ∀ x, f x = g x
    (∀ a b, R a b → a = b) →
    (∀ o, 4 * Fintype.card {x // Relation.ReflTransGen R o x} ≤ Fintype.card W) →
    (∀ o : W, let f := fun a x => p (i x + (i o + i a))
      4 * Nat.card {c : W // ∀ x y, f c (f x y) = f x (f c y)} ≤ Fintype.card W) →
    ∃ (o : W) (g : W → (H →g H)), (∀ a, g a o = a) ∧ (∀ a, g a a = o) ∧
      ∀ a b x, g a (g b x) = g b (g a x)

private theorem twice {A W : Type} (u : A → W) (v : W → W)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (sep : ∀ x y, v (u x) ≠ u y) :
    Function.Injective (fun z : Bool × A => if z.1 then v (u z.2) else u z.2) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  cases i <;> cases j
  · exact Prod.ext rfl (hu h)
  · exact (sep y x h.symm).elim
  · exact (sep x y h).elim
  · exact Prod.ext rfl (hu (hv h))

theorem four_translates : H1 := by
  classical
  intro W _ o f unit sq symm inj witness
  obtain ⟨a,b,t,bad⟩ := witness
  let C := fun c : W => ∀ x y, f c (f x y) = f x (f c y)
  let D := {c : W // C c}
  have mul (c : D) (x y) : f (f c.val x) y = f c.val (f x y) := by
    rw [symm _ y, ← c.property y x, symm y x]
  have inv (c : D) x : f c.val (f c.val x) = x := by
    rw [← mul c c.val x, sq, symm, unit]
  have closed (c d : D) : C (f c.val d.val) := by
    intro x y
    rw [mul c, d.property x y, c.property x, mul c]
  have na : ¬ C a := fun ca => bad (ca b t)
  have sep (c d : D) : f a c.val ≠ d.val := by
    intro h
    have e : f c.val d.val = a := by rw [← h, symm a, inv]
    exact na (e ▸ closed c d)
  let u := fun z : Bool × D => if z.1 then f a z.2.val else z.2.val
  have ui : Function.Injective u := twice (fun c : D => c.val) (f a)
    Subtype.val_injective (inj a) sep
  let A := fun x => C x ∨ ∃ c : D, x = f a c.val
  have inside (z) : A (u z) := by
    rcases z with ⟨j,c⟩
    cases j
    · exact Or.inl c.property
    · exact Or.inr ⟨c,rfl⟩
  have act (c : D) {x} (h : A x) : A (f c.val x) := by
    rcases h with h | ⟨d,rfl⟩
    · exact Or.inl (closed c ⟨x,h⟩)
    · exact Or.inr ⟨⟨_,closed c d⟩, c.property a d.val⟩
  have nb : ¬ A b := by
    rintro (h | ⟨c,rfl⟩)
    · exact bad (h a t).symm
    · apply bad
      rw [symm a c.val, mul c, mul c, ← c.property a (f a t)]
  have disj (x y : Bool × D) : f b (u x) ≠ u y := by
    intro e
    have h : A (f b (u x)) := e.symm ▸ inside y
    apply nb
    rcases inside x with hx | ⟨c,hx⟩
    · rw [symm b] at h
      have value := act ⟨u x,hx⟩ h
      rwa [inv] at value
    · rw [hx, symm a c.val, ← c.property b a, symm b a] at h
      have value := act c h
      rw [inv] at value
      rcases value with z | ⟨d,hd⟩
      · have hb : b = f a (f a b) := by
          apply inj a
          have hz : C (f a b) := z
          rw [symm a (f a b), ← hz a a, sq, unit]
        exact Or.inr ⟨⟨_,z⟩,hb⟩
      · exact Or.inl ((inj a hd).symm ▸ d.property)
  have count := Fintype.card_le_of_injective _ (twice u (f b) ui (inj b) disj)
  change 4 * Nat.card D ≤ Fintype.card W
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_bool] at count
  omega

theorem main : H1 → H2 → OMA.R_opg_cores_of_cayley_graphs_R3.H1 := by
  intro bound reduce k W _ H core i p left good R noPair small
  let g (o a : W) : H →g H :=
    ⟨fun x => p (i x + (i o + i a)), fun {x y} h => good _ x y h⟩
  have symm (o a b : W) : g o a b = g o b a :=
    congrArg p (show i b + (i o + i a) = i a + (i o + i b) by abel)
  have start (o a : W) : g o a o = a := by
    have cancel : i o + i o = 0 := by
      funext j
      exact CharTwo.add_self_eq_zero (i o j)
    change p (i o + (i o + i a)) = a
    rw [← add_assoc, cancel, zero_add, left]
  have back (o a : W) : g o a a = o := by
    change p (i a + (i o + i a)) = o
    rw [add_comm (i o) (i a)]
    exact start a o
  by_cases h : ∃ o, ∀ a b x, g o a (g o b x) = g o b (g o a x)
  · obtain ⟨o,ho⟩ := h
    exact ⟨o,g o,start o,back o,ho⟩
  · push Not at h
    exact reduce k W H core i p left good noPair small fun o =>
      bound W o (fun a => g o a) (start o) (back o) (symm o)
        (fun a => (core (g o a)).injective) (h o)

end OMA.R_opg_cores_of_cayley_graphs_R3_H1_R1
