import OMAReductions.R_mo_161287_R3

/-
移植自 Chris Emery 的 corun1024/4ct，保留网格离散化所需的引理并适配到四着色的置换表示。
https://github.com/corun1024/4ct/tree/3db71e0a786a1f19be04c5266fe3d06fed216885

MIT License

Copyright (c) 2026 Chris Emery

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

--------------------------------------------------------------------------

CREDITS

This software follows the structure of, and contains data translated
mechanically from, the Coq proof of the Four Colour Theorem by Georges
Gonthier and Benjamin Werner (rocq-community/fourcolor), which is distributed
under the CeCILL-B Free Software Licence Agreement (http://www.cecill.info).
No Coq source text is copied here.  The translated data is
`FourColor/Configurations.lean` (from `configurations.v`), the presentation
scripts `FourColor/Present*.lean` (from `present*.v`), and the quiz data
computed from the configurations; each of those modules names its origin in
its header.

CeCILL-B article 5.3.2 permits distribution under a licence other than
CeCILL-B provided the credits required by its article 5.3.4 are given.  This
notice is that credit, and it must be preserved in redistributions of this
software, modified or not, along with the copyright notice above.

Reference: G. Gonthier, "Formal Proof - The Four-Color Theorem", Notices of
the AMS 55 (11), 2008.

-/
noncomputable section
-- Adjoin
section
namespace FourColor
variable {D : Type*}
namespace Setoid
def adjoin (r : Setoid D) (a b : D) : Setoid D where
  r x y := r x y ∨ (r x a ∧ r y b) ∨ (r x b ∧ r y a)
  iseqv := by
    refine ⟨fun x => Or.inl (r.refl' x), ?_, ?_⟩
    · rintro x y (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl (r.symm' h)
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · rintro x y z (h | ⟨h1, h2⟩ | ⟨h1, h2⟩) (k | ⟨k1, k2⟩ | ⟨k1, k2⟩)
      · exact Or.inl (r.trans' h k)
      · exact Or.inr (Or.inl ⟨r.trans' h k1, k2⟩)
      · exact Or.inr (Or.inr ⟨r.trans' h k1, k2⟩)
      · exact Or.inr (Or.inl ⟨h1, r.trans' (r.symm' k) h2⟩)
      · exact Or.inl (r.trans' (r.trans' h1 (r.symm' (r.trans' (r.symm' h2) k1)))
          (r.symm' k2))
      · exact Or.inl (r.trans' h1 (r.symm' k2))
      · exact Or.inr (Or.inr ⟨h1, r.trans' (r.symm' k) h2⟩)
      · exact Or.inl (r.trans' h1 (r.symm' k2))
      · exact Or.inl (r.trans' (r.trans' h1 (r.symm' (r.trans' (r.symm' h2) k1)))
          (r.symm' k2))
theorem adjoin_rel (r : Setoid D) (a b : D) : (adjoin r a b) a b :=
  Or.inr (Or.inl ⟨r.refl' a, r.refl' b⟩)
theorem le_adjoin (r : Setoid D) (a b : D) {x y : D} (h : r x y) : (adjoin r a b) x y :=
  Or.inl h
theorem adjoin_iff (r : Setoid D) (a b : D) (x y : D) :
    (adjoin r a b) x y ↔ (r x y ∨ (r x a ∧ r y b) ∨ (r x b ∧ r y a)) := Iff.rfl
end Setoid
theorem card_subtype_ne_add_one {α : Type*} [Finite α] (b : α) :
    Nat.card {x : α // x ≠ b} + 1 = Nat.card α := by
  classical
  have hbij : Function.Bijective
      (fun o : Option {x : α // x ≠ b} => o.elim b Subtype.val) := by
    constructor
    · rintro (_ | p) (_ | q) h
      · rfl
      · exact absurd h.symm q.2
      · exact absurd h p.2
      · exact congrArg some (Subtype.ext h)
    · intro x
      by_cases hx : x = b
      · exact ⟨none, hx.symm⟩
      · exact ⟨some ⟨x, hx⟩, rfl⟩
  have hc := Nat.card_eq_of_bijective _ hbij
  rw [Finite.card_option] at hc
  omega
namespace Setoid
theorem adjoin_eq_of {r : Setoid D} {a b : D} (hab : r a b) (x y : D) :
    (adjoin r a b) x y ↔ r x y := by
  constructor
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h
    · exact r.trans' h1 (r.trans' hab (r.symm' h2))
    · exact r.trans' h1 (r.trans' (r.symm' hab) (r.symm' h2))
  · exact Or.inl
theorem adjoin_le {r q : Setoid D} {a b : D} (hrq : ∀ x y, r x y → q x y)
    (hab : q a b) {x y : D} (h : (adjoin r a b) x y) : q x y := by
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hrq _ _ h
  · exact q.trans' (hrq _ _ h1) (q.trans' hab (q.symm' (hrq _ _ h2)))
  · exact q.trans' (hrq _ _ h1) (q.trans' (q.symm' hab) (q.symm' (hrq _ _ h2)))
theorem adjoin_eq_self_of {r : Setoid D} {a b : D} (hab : r a b) :
    adjoin r a b = r :=
  Setoid.ext (adjoin_eq_of hab)
variable [Finite D]
theorem card_quotient_adjoin_of_not {r : Setoid D} {a b : D} (hab : ¬ r a b) :
    Nat.card (Quotient (adjoin r a b)) + 1 = Nat.card (Quotient r) := by
  classical
  have hne : ∀ x : D, ¬ r x b → (Quotient.mk r x) ≠ Quotient.mk r b :=
    fun x hx hc => hx (Quotient.exact hc)
  have hane : (Quotient.mk r a) ≠ Quotient.mk r b := hne a hab
  let f : D → {q : Quotient r // q ≠ Quotient.mk r b} := fun x =>
    if hx : r x b then ⟨Quotient.mk r a, hane⟩ else ⟨Quotient.mk r x, hne x hx⟩
  have hwd : ∀ x y : D, (adjoin r a b) x y → f x = f y := by
    rintro x y (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · by_cases hx : r x b
      · have hy : r y b := r.trans' (r.symm' h) hx
        simp only [f, dif_pos hx, dif_pos hy]
      · have hy : ¬ r y b := fun hc => hx (r.trans' h hc)
        simp only [f, dif_neg hx, dif_neg hy]
        exact Subtype.ext (Quotient.sound h)
    · have hx : ¬ r x b := fun hc => hab (r.trans' (r.symm' h1) hc)
      simp only [f, dif_neg hx, dif_pos h2]
      exact Subtype.ext (Quotient.sound h1)
    · have hy : ¬ r y b := fun hc => hab (r.trans' (r.symm' h2) hc)
      simp only [f, dif_pos h1, dif_neg hy]
      exact Subtype.ext (Quotient.sound (r.symm' h2))
  have hbij : Function.Bijective (@Quotient.lift D _ (adjoin r a b) f hwd) := by
    constructor
    · refine fun u v => Quotient.inductionOn₂ u v fun x y hxy => ?_
      simp only [Quotient.lift_mk] at hxy
      refine Quotient.sound ?_
      by_cases hx : r x b
      · by_cases hy : r y b
        · exact Or.inl (r.trans' hx (r.symm' hy))
        · simp only [f, dif_pos hx, dif_neg hy, Subtype.mk.injEq] at hxy
          exact Or.inr (Or.inr ⟨hx, r.symm' (Quotient.exact hxy)⟩)
      · by_cases hy : r y b
        · simp only [f, dif_neg hx, dif_pos hy, Subtype.mk.injEq] at hxy
          exact Or.inr (Or.inl ⟨Quotient.exact hxy, hy⟩)
        · simp only [f, dif_neg hx, dif_neg hy, Subtype.mk.injEq] at hxy
          exact Or.inl (Quotient.exact hxy)
    · rintro ⟨q, hq⟩
      refine Quotient.inductionOn q (motive := fun q => ∀ hq : q ≠ Quotient.mk r b,
        ∃ u, (@Quotient.lift D _ (adjoin r a b) f hwd) u = ⟨q, hq⟩) ?_ hq
      intro x hx
      have hxb : ¬ r x b := fun hc => hx (Quotient.sound hc)
      exact ⟨Quotient.mk (adjoin r a b) x, by
        simp only [Quotient.lift_mk, f, dif_neg hxb]⟩
  rw [Nat.card_eq_of_bijective _ hbij]
  exact card_subtype_ne_add_one _
theorem card_quotient_eq_card_quotient_adjoin
    (r : Setoid D) (a b : D) [Decidable (r a b)] :
    Nat.card (Quotient r)
      = Nat.card (Quotient (adjoin r a b)) + (if r a b then 0 else 1) := by
  by_cases hab : r a b
  · rw [if_pos hab, adjoin_eq_self_of hab, Nat.add_zero]
  · rw [if_neg hab]
    exact (card_quotient_adjoin_of_not hab).symm
end Setoid
end FourColor
end

-- Perm
section
namespace FourColor
open Equiv Equiv.Perm
variable {D D' : Type*}
theorem reflTransGen_perm_pow (f : Perm D) (n : ℕ) (x : D) :
    Relation.ReflTransGen (fun a b => b = f a) x ((f ^ n) x) := by
  induction n with
  | zero => simpa using Relation.ReflTransGen.refl (r := fun a b => b = f a) (a := x)
  | succ n ih =>
    refine ih.tail ?_
    rw [pow_succ']
    rfl
theorem reflTransGen_perm_inv [Finite D] (f : Perm D) (x : D) :
    Relation.ReflTransGen (fun a b => b = f a) x (f⁻¹ x) := by
  have hpos : 0 < orderOf f := orderOf_pos f
  have hmul : f ^ (orderOf f - 1) * f = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
  have h : f ^ (orderOf f - 1) = f⁻¹ := eq_inv_of_mul_eq_one_left hmul
  simpa [h] using reflTransGen_perm_pow f (orderOf f - 1) x
theorem reflTransGen_perm_inv_pow [Finite D] (f : Perm D) (n : ℕ) (x : D) :
    Relation.ReflTransGen (fun a b => b = f a) x ((f⁻¹ ^ n) x) := by
  induction n with
  | zero => simpa using Relation.ReflTransGen.refl (r := fun a b => b = f a) (a := x)
  | succ n ih =>
    refine ih.trans ?_
    rw [pow_succ', Perm.mul_apply]
    exact reflTransGen_perm_inv f _
theorem sameCycle_iff_reflTransGen [Finite D] (f : Perm D) (x y : D) :
    f.SameCycle x y ↔ Relation.ReflTransGen (fun a b => b = f a) x y := by
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : 0 ≤ i
    · lift i to ℕ using hi with n
      simpa using reflTransGen_perm_pow f n x
    · have hnat : ((i.natAbs : ℤ)) = -i := by omega
      have he : (f⁻¹ ^ i.natAbs) x = (f ^ i) x := by
        rw [inv_pow, ← zpow_natCast, hnat, zpow_neg, inv_inv]
      rw [← he]
      exact reflTransGen_perm_inv_pow f _ x
  · intro h
    induction h with
    | refl => exact SameCycle.refl f x
    | tail _ hb ih => exact hb ▸ ih.trans ⟨1, by simp⟩
theorem exists_pow_of_reflTransGen {f : Perm D} {x y : D}
    (h : Relation.ReflTransGen (fun a b => b = f a) x y) : ∃ n : ℕ, (f ^ n) x = y := by
  induction h with
  | refl => exact ⟨0, by simp⟩
  | @tail b c _ hbc ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by rw [pow_succ', Perm.mul_apply, hn, hbc]⟩
noncomputable def cycleCount (f : Perm D) : ℕ := Nat.card (Quotient (SameCycle.setoid f))
theorem cycleCount_congr (e : D ≃ D') {f : Perm D} {f' : Perm D'}
    (h : ∀ x y, f.SameCycle x y ↔ f'.SameCycle (e x) (e y)) :
    cycleCount f = cycleCount f' :=
  Nat.card_congr (Quotient.congr e h)
@[simp] theorem cycleCount_inv (f : Perm D) : cycleCount f⁻¹ = cycleCount f :=
  cycleCount_congr (Equiv.refl D) fun x y => by simp [sameCycle_inv]
theorem cycleCount_conj (g f : Perm D) : cycleCount (g * f * g⁻¹) = cycleCount f :=
  (cycleCount_congr (f := f) (f' := g * f * g⁻¹) g fun x y => by
    refine ⟨fun h => h.conj, fun h => ?_⟩
    have h' := h.conj (g := g⁻¹)
    simpa [mul_assoc] using h').symm
theorem cycleCount_mul_comm (f g : Perm D) : cycleCount (f * g) = cycleCount (g * f) := by
  have h : g * (f * g) * g⁻¹ = g * f := by simp [mul_assoc]
  rw [← cycleCount_conj g (f * g), h]
variable [DecidableEq D]
def skipFun (f : Perm D) (z x : D) : D := if f x = z then f z else f x
theorem skipFun_ne (f : Perm D) (z : D) {x : D} (hx : x ≠ z) : skipFun f z x ≠ z := by
  unfold skipFun
  split
  · rename_i h
    exact fun hz => hx (f.injective (h.trans hz.symm))
  · rename_i h
    exact h
theorem skipFun_inv (f : Perm D) (z : D) {x : D} (hx : x ≠ z) :
    skipFun f⁻¹ z (skipFun f z x) = x := by
  by_cases h : f x = z
  · have hzx : f⁻¹ z = x := by rw [← h]; simp
    simp [skipFun, h, hzx]
  · simp [skipFun, h, hx]
def skip (f : Perm D) (z : D) : Perm {x : D // x ≠ z} where
  toFun u := ⟨skipFun f z u.val, skipFun_ne f z u.2⟩
  invFun u := ⟨skipFun f⁻¹ z u.val, skipFun_ne f⁻¹ z u.2⟩
  left_inv u := Subtype.ext (skipFun_inv f z u.2)
  right_inv u := Subtype.ext (by
    have := skipFun_inv f⁻¹ z u.2
    rwa [inv_inv] at this)
@[simp] theorem skip_val (f : Perm D) (z : D) (u : {x : D // x ≠ z}) :
    (skip f z u).val = skipFun f z u.val := rfl
theorem skip_val_of_ne {f : Perm D} {z : D} {u : {x : D // x ≠ z}} (h : f u.val ≠ z) :
    (skip f z u).val = f u.val := by simp [skipFun, h]
theorem skip_val_of_eq {f : Perm D} {z : D} {u : {x : D // x ≠ z}} (h : f u.val = z) :
    (skip f z u).val = f z := by simp [skipFun, h]
private theorem reflTransGen_skip_of_pow [Finite D] (f : Perm D) (z : D) (n : ℕ) :
    ∀ (u v : {x : D // x ≠ z}), (f ^ n) u.val = v.val →
      Relation.ReflTransGen (fun a b => b = skip f z a) u v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u v hn
    match n with
    | 0 =>
      have : u = v := Subtype.ext (by simpa using hn)
      exact this ▸ Relation.ReflTransGen.refl
    | (m + 1) =>
      by_cases hu : f u.val = z
      · have hfz : f z ≠ z := fun hz => u.2 (f.injective (hu.trans hz.symm))
        match m with
        | 0 =>
          rw [pow_succ, Perm.mul_apply, hu] at hn
          exact absurd (by simpa using hn.symm) v.2
        | (k + 1) =>
          have hstep : (f ^ k) (f z) = v.val := by
            rw [pow_succ, Perm.mul_apply, hu, pow_succ, Perm.mul_apply] at hn
            exact hn
          refine Relation.ReflTransGen.head (b := ⟨f z, hfz⟩) ?_
            (ih k (by omega) ⟨f z, hfz⟩ v hstep)
          exact Subtype.ext (skip_val_of_eq hu).symm
      · have hstep : (f ^ m) (f u.val) = v.val := by
          rw [pow_succ, Perm.mul_apply] at hn
          exact hn
        refine Relation.ReflTransGen.head (b := ⟨f u.val, hu⟩) ?_
          (ih m (by omega) ⟨f u.val, hu⟩ v hstep)
        exact Subtype.ext (skip_val_of_ne hu).symm
theorem sameCycle_skip [Finite D] (f : Perm D) (z : D) (u v : {x : D // x ≠ z}) :
    (skip f z).SameCycle u v ↔ f.SameCycle u.val v.val := by
  rw [sameCycle_iff_reflTransGen, sameCycle_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      refine ih.trans ?_
      subst hbc
      by_cases hb : f b.val = z
      · rw [skip_val_of_eq hb]
        exact Relation.ReflTransGen.head (b := z) hb.symm (Relation.ReflTransGen.single rfl)
      · rw [skip_val_of_ne hb]
        exact Relation.ReflTransGen.single rfl
  · intro h
    obtain ⟨n, hn⟩ := exists_pow_of_reflTransGen h
    exact reflTransGen_skip_of_pow f z n u v hn
end FourColor
namespace FourColor
open Equiv Equiv.Perm
variable {D : Type*} [DecidableEq D]
private def skipQuot (f : Perm D) (z : D) [Finite D] :
    Quotient (SameCycle.setoid (skip f z)) → Quotient (SameCycle.setoid f) :=
  Quotient.lift (fun u => Quotient.mk (SameCycle.setoid f) u.val)
    (fun _ _ h => Quotient.sound ((sameCycle_skip f z _ _).mp h))
private theorem skipQuot_injective [Finite D] (f : Perm D) (z : D) :
    Function.Injective (skipQuot f z) := fun a b =>
  Quotient.inductionOn₂ a b fun u v hab =>
    Quotient.sound ((sameCycle_skip f z u v).mpr (Quotient.exact hab))
theorem cycleCount_skip_of_ne [Finite D] {f : Perm D} {z : D} (hz : f z ≠ z) :
    cycleCount (skip f z) = cycleCount f := by
  refine Nat.card_eq_of_bijective (skipQuot f z) ⟨skipQuot_injective f z, ?_⟩
  refine Quotient.ind fun x => ?_
  by_cases hx : x = z
  · refine ⟨Quotient.mk _ ⟨f z, hz⟩, ?_⟩
    subst hx
    exact Quotient.sound ⟨-1, by simp⟩
  · exact ⟨Quotient.mk _ ⟨x, hx⟩, rfl⟩
theorem cycleCount_skip_of_eq [Finite D] {f : Perm D} {z : D} (hz : f z = z) :
    cycleCount f = 1 + cycleCount (skip f z) := by
  have hfix : ∀ x : D, f.SameCycle x z → x = z := fun _ h => h.eq_of_right hz
  have hbij : Function.Bijective
      (fun o : Option (Quotient (SameCycle.setoid (skip f z))) =>
        o.elim (Quotient.mk (SameCycle.setoid f) z) (skipQuot f z)) := by
    constructor
    · rintro (_ | a) (_ | b) hab
      · rfl
      · revert hab
        refine Quotient.inductionOn b fun v hab => ?_
        exact absurd (hfix v.val (Quotient.exact hab).symm) v.2
      · revert hab
        refine Quotient.inductionOn a fun u hab => ?_
        exact absurd (hfix u.val (Quotient.exact hab)) u.2
      · exact congrArg some (skipQuot_injective f z hab)
    · refine Quotient.ind fun x => ?_
      by_cases hx : x = z
      · exact ⟨none, by rw [hx]; rfl⟩
      · exact ⟨some (Quotient.mk _ ⟨x, hx⟩), rfl⟩
  have hcard := Nat.card_eq_of_bijective _ hbij
  rw [Finite.card_option] at hcard
  simp only [cycleCount]
  omega
theorem cycleCount_skip [Finite D] (f : Perm D) (z : D) :
    cycleCount f = (if f z = z then 1 else 0) + cycleCount (skip f z) := by
  by_cases hz : f z = z
  · rw [if_pos hz]; exact cycleCount_skip_of_eq hz
  · rw [if_neg hz, Nat.zero_add, cycleCount_skip_of_ne hz]
section OrbitCount
open Equiv.Perm Function
variable {D : Type*} [DecidableEq D] [Fintype D]
theorem cycleCount_eq (f : Perm D) :
    cycleCount f = Nat.card (fixedPoints f) + f.cycleFactorsFinset.card := by
  classical
  have hmem : ∀ x : D, ¬ f x = x → f.cycleOf x ∈ f.cycleFactorsFinset := fun x hx =>
    cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hx)
  let T := (fixedPoints f ⊕ {c : Perm D // c ∈ f.cycleFactorsFinset})
  let g : D → T := fun x =>
    if hx : f x = x then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨f.cycleOf x, hmem x hx⟩
  have hwd : ∀ x y : D, (SameCycle.setoid f).r x y → g x = g y := by
    intro x y h0
    have h : SameCycle f x y := h0
    by_cases hx : f x = x
    · have hy : f y = y := (h.apply_eq_self_iff).mp hx
      have hxy : x = y := h.eq_of_left hx
      subst hxy
      simp only [g]
    · have hy : ¬ f y = y := fun hc => hx ((h.apply_eq_self_iff).mpr hc)
      simp only [g, dif_neg hx, dif_neg hy]
      exact congrArg Sum.inr (Subtype.ext h.cycleOf_eq)
  have hbij : Function.Bijective (@Quotient.lift D T (SameCycle.setoid f) g hwd) := by
    constructor
    · refine fun a b => Quotient.inductionOn₂ a b fun x y hxy => ?_
      simp only [Quotient.lift_mk] at hxy
      refine Quotient.sound ?_
      by_cases hx : f x = x
      · by_cases hy : f y = y
        · simp only [g, dif_neg, dif_pos hx, dif_pos hy] at hxy
          have hxy' : x = y := congrArg Subtype.val (Sum.inl_injective hxy)
          subst hxy'
          exact SameCycle.refl f x
        · simp only [g, dif_pos hx, dif_neg hy] at hxy
          simp at hxy
      · by_cases hy : f y = y
        · simp only [g, dif_neg hx, dif_pos hy] at hxy
          simp at hxy
        · simp only [g, dif_neg hx, dif_neg hy] at hxy
          have hxy' : f.cycleOf x = f.cycleOf y :=
            congrArg Subtype.val (Sum.inr_injective hxy)
          exact (sameCycle_iff_cycleOf_eq_of_mem_support (mem_support.mpr hx)
            (mem_support.mpr hy)).mpr hxy'
    · rintro (⟨x, hx⟩ | ⟨c, hc⟩)
      · have hx' : f x = x := hx
        exact ⟨Quotient.mk (SameCycle.setoid f) x, by
          simp only [Quotient.lift_mk, g, dif_pos hx']⟩
      · obtain ⟨a, ha⟩ : c.support.Nonempty :=
          (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
        have hfa : ¬ f a = a := mem_support.mp (mem_cycleFactorsFinset_support_le hc ha)
        refine ⟨Quotient.mk (SameCycle.setoid f) a, ?_⟩
        simp only [Quotient.lift_mk, g, dif_neg hfa]
        exact congrArg Sum.inr (Subtype.ext (cycle_is_cycleOf ha hc).symm)
  have hcard := Nat.card_eq_of_bijective _ hbij
  rw [cycleCount, hcard]
  simp only [T, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe]
theorem card_cycleFactorsFinset (f : Perm D) :
    f.cycleFactorsFinset.card = Multiset.card f.cycleType := by
  simp [Equiv.Perm.cycleType]
theorem cycleCount_eq' (f : Perm D) :
    cycleCount f = (Fintype.card D - f.cycleType.sum) + Multiset.card f.cycleType := by
  rw [cycleCount_eq, card_cycleFactorsFinset, Nat.card_eq_fintype_card, card_fixedPoints]
theorem neg_one_pow_cycleCount (f : Perm D) :
    (-1 : ℤˣ) ^ cycleCount f = (-1 : ℤˣ) ^ Fintype.card D * sign f := by
  rw [cycleCount_eq', sign_of_cycleType, ← pow_add]
  have hle : f.cycleType.sum ≤ Fintype.card D := sum_cycleType_le f
  have hmod : (Fintype.card D - f.cycleType.sum + Multiset.card f.cycleType) % 2
      = (Fintype.card D + (f.cycleType.sum + Multiset.card f.cycleType)) % 2 := by omega
  rcases Nat.even_or_odd (Fintype.card D - f.cycleType.sum + Multiset.card f.cycleType) with
    h | h
  · have hb : Even (Fintype.card D + (f.cycleType.sum + Multiset.card f.cycleType)) :=
      Nat.even_iff.mpr (by rw [← hmod]; exact Nat.even_iff.mp h)
    rw [h.neg_one_pow, hb.neg_one_pow]
  · have hb : Odd (Fintype.card D + (f.cycleType.sum + Multiset.card f.cycleType)) :=
      Nat.odd_iff.mpr (by rw [← hmod]; exact Nat.odd_iff.mp h)
    rw [h.neg_one_pow, hb.neg_one_pow]
end OrbitCount
section Transposition
open Equiv Equiv.Perm
variable {D : Type*} [DecidableEq D] [Fintype D]
omit [Fintype D] in
theorem adjoin_sameCycle_step (g : Perm D) (a b u : D) :
    (Setoid.adjoin (SameCycle.setoid g) a b) u ((swap a b * g) u) := by
  have hstep : g.SameCycle u (g u) := ⟨1, by simp⟩
  rcases eq_or_ne (g u) a with h | ha
  · have h1 : g.SameCycle u a := by rw [← h]; exact hstep
    have h2 : (swap a b * g) u = b := by rw [Perm.mul_apply, h, swap_apply_left]
    exact Or.inr (Or.inl ⟨h1, by rw [h2]⟩)
  · rcases eq_or_ne (g u) b with h | hb
    · have h1 : g.SameCycle u b := by rw [← h]; exact hstep
      have h2 : (swap a b * g) u = a := by rw [Perm.mul_apply, h, swap_apply_right]
      exact Or.inr (Or.inr ⟨h1, by rw [h2]⟩)
    · have h2 : (swap a b * g) u = g u := by
        rw [Perm.mul_apply, swap_apply_of_ne_of_ne ha hb]
      exact Or.inl (by rw [h2]; exact hstep)
theorem sameCycle_swap_mul_le_adjoin (g : Perm D) (a b : D) {x y : D}
    (h : (swap a b * g).SameCycle x y) :
    (Setoid.adjoin (SameCycle.setoid g) a b) x y := by
  rw [sameCycle_iff_reflTransGen] at h
  induction h with
  | refl => exact (Setoid.adjoin (SameCycle.setoid g) a b).refl' x
  | @tail v w _ hvw ih =>
    refine (Setoid.adjoin (SameCycle.setoid g) a b).trans' ih ?_
    rw [hvw]
    exact adjoin_sameCycle_step g a b v
theorem adjoin_sameCycle_swap_mul (g : Perm D) (a b : D) :
    Setoid.adjoin (SameCycle.setoid (swap a b * g)) a b
      = Setoid.adjoin (SameCycle.setoid g) a b := by
  have hg : swap a b * (swap a b * g) = g := by
    rw [← mul_assoc, swap_mul_self, one_mul]
  refine Setoid.ext fun x y => ⟨?_, ?_⟩
  · exact Setoid.adjoin_le (fun _ _ h => sameCycle_swap_mul_le_adjoin g a b h)
      (Setoid.adjoin_rel _ a b)
  · refine Setoid.adjoin_le (fun u v h => ?_) (Setoid.adjoin_rel _ a b)
    exact sameCycle_swap_mul_le_adjoin (swap a b * g) a b (by rw [hg]; exact h)
omit [DecidableEq D] [Fintype D] in
theorem cycleCount_eq_card_adjoin_of_sameCycle {g : Perm D} {a b : D}
    (h : g.SameCycle a b) :
    cycleCount g = Nat.card (Quotient (Setoid.adjoin (SameCycle.setoid g) a b)) := by
  rw [cycleCount, Setoid.adjoin_eq_self_of h]
omit [DecidableEq D] in
theorem cycleCount_eq_card_adjoin_of_not {g : Perm D} {a b : D}
    (h : ¬ g.SameCycle a b) :
    cycleCount g
      = Nat.card (Quotient (Setoid.adjoin (SameCycle.setoid g) a b)) + 1 := by
  rw [cycleCount, ← Setoid.card_quotient_adjoin_of_not (r := SameCycle.setoid g) h]
theorem neg_one_pow_mod_two (m : ℕ) : (-1 : ℤˣ) ^ m = (-1 : ℤˣ) ^ (m % 2) := by
  conv_lhs => rw [← Nat.div_add_mod m 2]
  rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
theorem cycleCount_swap_mul_mod_two (g : Perm D) {a b : D} (hab : a ≠ b) :
    cycleCount (swap a b * g) % 2 ≠ cycleCount g % 2 := by
  intro hmod
  have h1 := neg_one_pow_cycleCount (swap a b * g)
  have h2 := neg_one_pow_cycleCount g
  rw [neg_one_pow_mod_two, hmod, ← neg_one_pow_mod_two, h2, Perm.sign_mul, sign_swap hab] at h1
  have h3 : (1 : ℤˣ) = -1 := by
    have h4 : Perm.sign g = -1 * Perm.sign g := mul_left_cancel h1
    exact mul_right_cancel (a := (1 : ℤˣ)) (b := Perm.sign g) (by rw [one_mul]; exact h4)
  have h5 : (1 : ℤ) = -1 := by simpa using congrArg Units.val h3
  omega
theorem sameCycle_swap_mul_iff (g : Perm D) {a b : D} (hab : a ≠ b) :
    (swap a b * g).SameCycle a b ↔ ¬ g.SameCycle a b := by
  have hpar := cycleCount_swap_mul_mod_two g hab
  constructor
  · intro hs h
    rw [cycleCount_eq_card_adjoin_of_sameCycle hs, adjoin_sameCycle_swap_mul,
      ← cycleCount_eq_card_adjoin_of_sameCycle h] at hpar
    exact hpar rfl
  · intro h
    by_contra hs
    rw [cycleCount_eq_card_adjoin_of_not hs, adjoin_sameCycle_swap_mul,
      ← cycleCount_eq_card_adjoin_of_not h] at hpar
    exact hpar rfl
theorem cycleCount_swap_mul_of_sameCycle (g : Perm D) {a b : D} (hab : a ≠ b)
    (h : g.SameCycle a b) : cycleCount (swap a b * g) = cycleCount g + 1 := by
  have hg := cycleCount_eq_card_adjoin_of_sameCycle h
  by_cases hs : (swap a b * g).SameCycle a b
  · have ht := cycleCount_eq_card_adjoin_of_sameCycle hs
    rw [adjoin_sameCycle_swap_mul] at ht
    exact absurd (by rw [ht, hg] : cycleCount (swap a b * g) % 2 = cycleCount g % 2)
      (cycleCount_swap_mul_mod_two g hab)
  · have ht := cycleCount_eq_card_adjoin_of_not hs
    rw [adjoin_sameCycle_swap_mul] at ht
    rw [ht, hg]
theorem cycleCount_swap_mul_of_not_sameCycle (g : Perm D) {a b : D} (hab : a ≠ b)
    (h : ¬ g.SameCycle a b) : cycleCount (swap a b * g) + 1 = cycleCount g := by
  have hg := cycleCount_eq_card_adjoin_of_not h
  by_cases hs : (swap a b * g).SameCycle a b
  · have ht := cycleCount_eq_card_adjoin_of_sameCycle hs
    rw [adjoin_sameCycle_swap_mul] at ht
    rw [ht, hg]
  · have ht := cycleCount_eq_card_adjoin_of_not hs
    rw [adjoin_sameCycle_swap_mul] at ht
    exact absurd (by rw [ht, hg] : cycleCount (swap a b * g) % 2 = cycleCount g % 2)
      (cycleCount_swap_mul_mod_two g hab)
end Transposition
end FourColor
end

-- Hypermap
section
namespace FourColor
open Equiv Equiv.Perm
variable {D D' : Type*}
theorem eqvGen_mono {r s : D → D → Prop} (h : ∀ x y, r x y → Relation.EqvGen s x y)
    {x y : D} (hxy : Relation.EqvGen r x y) : Relation.EqvGen s x y := by
  induction hxy with
  | rel x y h' => exact h x y h'
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
theorem eqvGen_congr {r s : D → D → Prop} (h : ∀ x y, r x y ↔ s x y) (x y : D) :
    Relation.EqvGen r x y ↔ Relation.EqvGen s x y :=
  ⟨eqvGen_mono fun a b hab => Relation.EqvGen.rel a b ((h a b).mp hab),
   eqvGen_mono fun a b hab => Relation.EqvGen.rel a b ((h a b).mpr hab)⟩
theorem eqvGen_flip {r : D → D → Prop} (x y : D) :
    Relation.EqvGen (fun a b => r b a) x y ↔ Relation.EqvGen r x y :=
  ⟨eqvGen_mono fun a b hab => Relation.EqvGen.symm _ _ (Relation.EqvGen.rel b a hab),
   eqvGen_mono fun a b hab => Relation.EqvGen.symm _ _ (Relation.EqvGen.rel b a hab)⟩
def Mem2 (p : List D) (x y : D) : Prop :=
  ∃ p₁ p₂, p = p₁ ++ x :: p₂ ∧ (y = x ∨ y ∈ p₂)
namespace Mem2
variable {α β : Type*}
theorem mem_left {p : List α} {a b : α} (h : Mem2 p a b) : a ∈ p := by
  obtain ⟨p₁, p₂, rfl, -⟩ := h
  simp
theorem mem_right {p : List α} {a b : α} (h : Mem2 p a b) : b ∈ p := by
  obtain ⟨p₁, p₂, rfl, hb | hb⟩ := h
  · simp [hb]
  · simp [hb]
theorem cons {x a b : α} {p : List α} (h : Mem2 p a b) : Mem2 (x :: p) a b := by
  obtain ⟨p₁, p₂, rfl, hb⟩ := h
  exact ⟨x :: p₁, p₂, by simp, hb⟩
theorem cons_self {x b : α} {p : List α} (h : b = x ∨ b ∈ p) : Mem2 (x :: p) x b :=
  ⟨[], p, rfl, h⟩
theorem cons_iff {x a b : α} {p : List α} :
    Mem2 (x :: p) a b ↔ (a = x ∧ (b = x ∨ b ∈ p)) ∨ Mem2 p a b := by
  constructor
  · rintro ⟨p₁, p₂, hp, hb⟩
    match p₁ with
    | [] =>
      rw [List.nil_append, List.cons_eq_cons] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact Or.inl ⟨rfl, hb⟩
    | c :: p₁ =>
      rw [List.cons_append, List.cons_eq_cons] at hp
      exact Or.inr ⟨p₁, p₂, hp.2, hb⟩
  · rintro (⟨rfl, hb⟩ | h)
    · exact cons_self hb
    · exact h.cons
theorem map_iff {f : α → β} (hf : Function.Injective f) {l : List α} {a b : α} :
    Mem2 (l.map f) (f a) (f b) ↔ Mem2 l a b := by
  induction l with
  | nil => simp [Mem2]
  | cons c l ih =>
    rw [List.map_cons, cons_iff, cons_iff, ih]
    simp only [hf.eq_iff, List.mem_map, hf.eq_iff]
    constructor
    · rintro (⟨rfl, hb | ⟨w, hw, hwb⟩⟩ | h)
      · exact Or.inl ⟨rfl, Or.inl hb⟩
      · exact Or.inl ⟨rfl, Or.inr (hwb ▸ hw)⟩
      · exact Or.inr h
    · rintro (⟨rfl, hb | hb⟩ | h)
      · exact Or.inl ⟨rfl, Or.inl hb⟩
      · exact Or.inl ⟨rfl, Or.inr ⟨b, hb, rfl⟩⟩
      · exact Or.inr h
end Mem2
structure Hypermap (D : Type*) where
  edge : Perm D
  node : Perm D
  face : Perm D
  node_face_edge : node * face * edge = 1
namespace Hypermap
noncomputable def ofCancel3 [Finite D] (e n f : D → D) (h : ∀ x, n (f (e x)) = x) :
    Hypermap D := by
  have he : Function.Injective e := fun x y hxy => by rw [← h x, ← h y, hxy]
  have hn : Function.Surjective n := fun x => ⟨f (e x), h x⟩
  have he' : Function.Bijective e := ⟨he, Finite.surjective_of_injective he⟩
  have hn' : Function.Bijective n := ⟨Finite.injective_iff_surjective.mpr hn, hn⟩
  have hf : Function.Injective f := by
    intro x y hxy
    obtain ⟨x', rfl⟩ := he'.surjective x
    obtain ⟨y', rfl⟩ := he'.surjective y
    have : n (f (e x')) = n (f (e y')) := by rw [hxy]
    rw [h, h] at this
    rw [this]
  have hf' : Function.Bijective f := ⟨hf, Finite.surjective_of_injective hf⟩
  exact
    { edge := Equiv.ofBijective e he'
      node := Equiv.ofBijective n hn'
      face := Equiv.ofBijective f hf'
      node_face_edge := by
        refine Equiv.ext fun x => ?_
        simpa using h x }
@[simp] theorem ofCancel3_edge [Finite D] (e n f : D → D) (h : ∀ x, n (f (e x)) = x)
    (x : D) : (ofCancel3 e n f h).edge x = e x := rfl
@[simp] theorem ofCancel3_node [Finite D] (e n f : D → D) (h : ∀ x, n (f (e x)) = x)
    (x : D) : (ofCancel3 e n f h).node x = n x := rfl
@[simp] theorem ofCancel3_face [Finite D] (e n f : D → D) (h : ∀ x, n (f (e x)) = x)
    (x : D) : (ofCancel3 e n f h).face x = f x := rfl
theorem ext {G H : Hypermap D} (he : G.edge = H.edge) (hn : G.node = H.node)
    (hf : G.face = H.face) : G = H := by
  cases G; cases H; simp_all
section Basic
variable (G : Hypermap D)
private theorem mul_rotate_eq_one {α : Type*} [Group α] {a b c : α} (h : a * b * c = 1) :
    b * c * a = 1 := by
  have h' : a * (b * c) = 1 := by rwa [mul_assoc] at h
  rw [← inv_eq_of_mul_eq_one_right h', inv_mul_cancel]
theorem face_edge_node : G.face * G.edge * G.node = 1 :=
  mul_rotate_eq_one G.node_face_edge
theorem edge_node_face : G.edge * G.node * G.face = 1 :=
  mul_rotate_eq_one G.face_edge_node
@[simp] theorem edgeK (x : D) : G.node (G.face (G.edge x)) = x := by
  simpa using congrArg (fun p : Perm D => p x) G.node_face_edge
@[simp] theorem nodeK (x : D) : G.face (G.edge (G.node x)) = x := by
  simpa using congrArg (fun p : Perm D => p x) G.face_edge_node
@[simp] theorem faceK (x : D) : G.edge (G.node (G.face x)) = x := by
  simpa using congrArg (fun p : Perm D => p x) G.edge_node_face
theorem node_mul_face_eq_edge_inv : G.node * G.face = G.edge⁻¹ := by
  have h : G.edge * (G.node * G.face) = 1 := by rw [← mul_assoc]; exact G.edge_node_face
  exact (inv_eq_of_mul_eq_one_right h).symm
abbrev CEdge : D → D → Prop := G.edge.SameCycle
abbrev CNode : D → D → Prop := G.node.SameCycle
abbrev CFace : D → D → Prop := G.face.SameCycle
end Basic
section Links
variable (G : Hypermap D)
def GLink (x y : D) : Prop := y = G.edge x ∨ y = G.node x ∨ y = G.face x
def Clink (x y : D) : Prop := x = G.node y ∨ G.face x = y
theorem cedge_edge (x : D) : G.CEdge x (G.edge x) := ⟨1, by simp⟩
theorem cnode_node (x : D) : G.CNode x (G.node x) := ⟨1, by simp⟩
theorem cface_face (x : D) : G.CFace x (G.face x) := ⟨1, by simp⟩
theorem glink_edge (x : D) : G.GLink x (G.edge x) := Or.inl rfl
theorem glink_node (x : D) : G.GLink x (G.node x) := Or.inr (Or.inl rfl)
theorem glink_face (x : D) : G.GLink x (G.face x) := Or.inr (Or.inr rfl)
theorem clink_node (x : D) : G.Clink (G.node x) x := Or.inl rfl
theorem clink_face (x : D) : G.Clink x (G.face x) := Or.inr rfl
end Links
section Components
variable (G : Hypermap D)
def gcompSetoid : Setoid D :=
  ⟨Relation.EqvGen G.GLink, Relation.EqvGen.is_equivalence _⟩
noncomputable def compCount : ℕ := Nat.card (Quotient G.gcompSetoid)
def Connected : Prop := G.compCount = 1
theorem eqvGen_clink_iff_glink (x y : D) :
    Relation.EqvGen G.Clink x y ↔ Relation.EqvGen G.GLink x y := by
  constructor
  · refine eqvGen_mono fun a b hab => ?_
    rcases hab with h | h
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel b a (Or.inr (Or.inl h)))
    · exact Relation.EqvGen.rel a b (Or.inr (Or.inr h.symm))
  · refine eqvGen_mono fun a b hab => ?_
    rcases hab with h | h | h
    ·
      have h₁ : G.Clink a (G.face (G.edge a)) := Or.inl (G.edgeK a).symm
      have h₂ : G.Clink b (G.face (G.edge a)) := Or.inr (by rw [h])
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h₁)
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h₂))
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel b a (Or.inl h))
    · exact Relation.EqvGen.rel a b (Or.inr h.symm)
theorem eqvGen_glink_of_sameCycle_edge [Finite D] {x y : D} (h : G.edge.SameCycle x y) :
    Relation.EqvGen G.GLink x y := by
  rw [sameCycle_iff_reflTransGen] at h
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | @tail b c _ hbc ih =>
    exact Relation.EqvGen.trans _ _ _ ih
      (Relation.EqvGen.rel _ _ (show G.GLink b c by rw [hbc]; exact G.glink_edge b))
end Components
section Genus
variable (G : Hypermap D)
noncomputable def EulerLhs : ℕ := 2 * G.compCount + Nat.card D
noncomputable def EulerRhs : ℕ :=
  cycleCount G.edge + (cycleCount G.node + cycleCount G.face)
noncomputable def genus : ℕ := (G.EulerLhs - G.EulerRhs) / 2
def EvenGenus : Prop := G.EulerLhs = 2 * G.genus + G.EulerRhs
def Planar : Prop := G.genus = 0
end Genus
section FiniteConnectivity
variable [Finite D]
variable (G : Hypermap D)
theorem clink_symm {x y : D} (h : G.Clink x y) : Relation.ReflTransGen G.Clink y x := by
  rcases h with h | h
  · subst h
    have hstep : ∀ a b : D, b = G.node⁻¹ a → G.Clink a b := by
      rintro a b rfl; exact Or.inl (by simp)
    have hpath := reflTransGen_perm_inv (G.node⁻¹) y
    simp only [inv_inv] at hpath
    exact Relation.ReflTransGen.mono hstep _ _ hpath
  · subst h
    have hstep : ∀ a b : D, b = G.face a → G.Clink a b := by
      rintro a b rfl; exact Or.inr rfl
    have hpath := reflTransGen_perm_inv G.face (G.face x)
    have hx : G.face⁻¹ (G.face x) = x := by simp
    rw [hx] at hpath
    exact Relation.ReflTransGen.mono hstep _ _ hpath
theorem reflTransGen_clink_symm {x y : D} (h : Relation.ReflTransGen G.Clink x y) :
    Relation.ReflTransGen G.Clink y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (G.clink_symm hbc).trans ih
theorem reflTransGen_clink_of_eqvGen {x y : D} (h : Relation.EqvGen G.Clink x y) :
    Relation.ReflTransGen G.Clink x y := by
  induction h with
  | rel a b hab => exact Relation.ReflTransGen.single hab
  | refl a => exact Relation.ReflTransGen.refl
  | symm a b _ ih => exact G.reflTransGen_clink_symm ih
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
theorem connected_clink (h : G.Connected) (x y : D) :
    Relation.ReflTransGen G.Clink x y := by
  have hsub : Subsingleton (Quotient G.gcompSetoid) := (Nat.card_eq_one_iff_unique.mp h).1
  have : (Quotient.mk G.gcompSetoid x) = Quotient.mk G.gcompSetoid y := Subsingleton.elim _ _
  exact G.reflTransGen_clink_of_eqvGen
    ((G.eqvGen_clink_iff_glink x y).mpr (Quotient.exact this))
theorem connected_clink_list (h : G.Connected) (x y : D) :
    ∃ p : List D, List.IsChain G.Clink (x :: p) ∧
      (x :: p).getLast (List.cons_ne_nil _ _) = y :=
  List.exists_isChain_cons_of_relationReflTransGen (G.connected_clink h x y)
end FiniteConnectivity
section Jordan
variable (G : Hypermap D)
def MoebiusPath : List D → Prop
  | [] => False
  | x :: p =>
    (x :: p).Nodup ∧ List.IsChain G.Clink (x :: p) ∧
      Mem2 p (G.node⁻¹ (p.getLastD x)) (G.node x)
def MoebiusData (x : D) (p : List D) (t : D) : Prop :=
  (x :: p).Nodup ∧ List.IsChain G.Clink (x :: p) ∧ G.node t = p.getLastD x ∧
    Mem2 p t (G.node x)
theorem moebiusPath_of_data {x t : D} {p : List D} (h : G.MoebiusData x p t) :
    G.MoebiusPath (x :: p) := by
  obtain ⟨hu, hc, hn, hm⟩ := h
  refine ⟨hu, hc, ?_⟩
  have ht : G.node⁻¹ (p.getLastD x) = t := by rw [← hn]; simp
  rwa [ht]
def Jordan : Prop := ∀ q, ¬ G.MoebiusPath q
end Jordan
section Derived
variable (G : Hypermap D)
def permN : Hypermap D := ⟨G.node, G.face, G.edge, G.face_edge_node⟩
def permF : Hypermap D := ⟨G.face, G.edge, G.node, G.edge_node_face⟩
def dual : Hypermap D :=
  ⟨G.edge⁻¹, G.face⁻¹, G.node⁻¹, by
    rw [← mul_inv_rev, ← mul_inv_rev, ← mul_assoc, G.edge_node_face, inv_one]⟩
def mirror : Hypermap D :=
  ⟨G.face * G.node, G.node⁻¹, G.face⁻¹, by
    simp [mul_assoc]⟩
@[simp] theorem permN_edge : G.permN.edge = G.node := rfl
@[simp] theorem permN_node : G.permN.node = G.face := rfl
@[simp] theorem permN_face : G.permN.face = G.edge := rfl
@[simp] theorem permF_edge : G.permF.edge = G.face := rfl
@[simp] theorem permF_node : G.permF.node = G.edge := rfl
@[simp] theorem permF_face : G.permF.face = G.node := rfl
@[simp] theorem dual_edge : G.dual.edge = G.edge⁻¹ := rfl
@[simp] theorem dual_node : G.dual.node = G.face⁻¹ := rfl
@[simp] theorem dual_face : G.dual.face = G.node⁻¹ := rfl
@[simp] theorem mirror_edge : G.mirror.edge = G.face * G.node := rfl
@[simp] theorem mirror_node : G.mirror.node = G.node⁻¹ := rfl
@[simp] theorem mirror_face : G.mirror.face = G.face⁻¹ := rfl
@[simp] theorem dual_dual : G.dual.dual = G := by
  refine ext ?_ ?_ ?_
  · change G.dual.edge⁻¹ = G.edge; rw [dual_edge, inv_inv]
  · change G.dual.face⁻¹ = G.node; rw [dual_face, inv_inv]
  · change G.dual.node⁻¹ = G.face; rw [dual_node, inv_inv]
@[simp] theorem mirror_mirror : G.mirror.mirror = G := by
  refine ext ?_ ?_ ?_
  · change G.mirror.face * G.mirror.node = G.edge
    rw [mirror_face, mirror_node, ← mul_inv_rev, G.node_mul_face_eq_edge_inv, inv_inv]
  · change G.mirror.node⁻¹ = G.node; rw [mirror_node, inv_inv]
  · change G.mirror.face⁻¹ = G.face; rw [mirror_face, inv_inv]
theorem compCount_congr {G : Hypermap D} {H : Hypermap D'} (e : D ≃ D')
    (h : ∀ x y, Relation.EqvGen G.GLink x y ↔ Relation.EqvGen H.GLink (e x) (e y)) :
    G.compCount = H.compCount :=
  Nat.card_congr (Quotient.congr e h)
@[simp] theorem compCount_permN : G.permN.compCount = G.compCount :=
  compCount_congr (Equiv.refl D) fun x y =>
    eqvGen_congr (fun a b => by simp only [GLink, permN_edge, permN_node]; tauto) x y
@[simp] theorem compCount_permF : G.permF.compCount = G.compCount :=
  compCount_congr (Equiv.refl D) fun x y =>
    eqvGen_congr (fun a b => by simp only [GLink, permF_edge, permF_node]; tauto) x y
@[simp] theorem compCount_dual : G.dual.compCount = G.compCount := by
  refine compCount_congr (Equiv.refl D) fun x y => ?_
  refine Iff.trans ?_ (eqvGen_flip (r := G.GLink) x y)
  refine eqvGen_congr (fun a b => ?_) x y
  simp only [GLink, dual_edge, dual_node, dual_face]
  constructor
  · rintro (h | h | h) <;> subst h <;> simp
  · rintro (h | h | h) <;> subst h <;> simp
@[simp] theorem compCount_mirror : G.mirror.compCount = G.compCount := by
  refine compCount_congr (Equiv.refl D) fun x y => ?_
  refine Iff.trans ((G.mirror.eqvGen_clink_iff_glink x y).symm) ?_
  refine Iff.trans ?_ (G.eqvGen_clink_iff_glink x y)
  refine Iff.trans ?_ (eqvGen_flip (r := G.Clink) x y)
  refine eqvGen_congr (fun a b => ?_) x y
  change (a = G.node⁻¹ b ∨ G.face⁻¹ a = b) ↔ (b = G.node a ∨ G.face b = a)
  constructor
  · rintro (h | h)
    · exact Or.inl (by rw [h]; simp)
    · exact Or.inr (by rw [← h]; simp)
  · rintro (h | h)
    · exact Or.inl (by rw [h]; simp)
    · exact Or.inr (by rw [← h]; simp)
@[simp] theorem genus_permN : G.permN.genus = G.genus := by
  simp only [genus, EulerLhs, EulerRhs, compCount_permN, permN_edge, permN_node, permN_face]
  ring_nf
@[simp] theorem genus_permF : G.permF.genus = G.genus := by
  simp only [genus, EulerLhs, EulerRhs, compCount_permF, permF_edge, permF_node, permF_face]
  ring_nf
@[simp] theorem genus_dual : G.dual.genus = G.genus := by
  simp only [genus, EulerLhs, EulerRhs, compCount_dual, dual_edge, dual_node, dual_face,
    cycleCount_inv]
  ring_nf
@[simp] theorem genus_mirror : G.mirror.genus = G.genus := by
  have hedge : cycleCount (G.face * G.node) = cycleCount G.edge := by
    rw [cycleCount_mul_comm, G.node_mul_face_eq_edge_inv, cycleCount_inv]
  simp only [genus, EulerLhs, EulerRhs, compCount_mirror, mirror_edge, mirror_node,
    mirror_face, cycleCount_inv, hedge]
@[simp] theorem planar_permN : G.permN.Planar ↔ G.Planar := by simp [Planar]
@[simp] theorem planar_permF : G.permF.Planar ↔ G.Planar := by simp [Planar]
@[simp] theorem planar_dual : G.dual.Planar ↔ G.Planar := by simp [Planar]
@[simp] theorem planar_mirror : G.mirror.Planar ↔ G.Planar := by simp [Planar]
@[simp] theorem connected_permN : G.permN.Connected ↔ G.Connected := by simp [Connected]
@[simp] theorem connected_permF : G.permF.Connected ↔ G.Connected := by simp [Connected]
@[simp] theorem connected_dual : G.dual.Connected ↔ G.Connected := by simp [Connected]
@[simp] theorem connected_mirror : G.mirror.Connected ↔ G.Connected := by simp [Connected]
end Derived
end Hypermap
namespace Hypermap
private theorem neg_one_pow_inj {a b : ℕ} (h : (-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ b) :
    a % 2 = b % 2 := by
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · rw [Nat.even_iff.mp ha, Nat.even_iff.mp hb]
  · rw [ha.neg_one_pow, hb.neg_one_pow] at h; exact absurd h (by decide)
  · rw [ha.neg_one_pow, hb.neg_one_pow] at h; exact absurd h (by decide)
  · rw [Nat.odd_iff.mp ha, Nat.odd_iff.mp hb]
private theorem units_triple {a b c u : ℤˣ} (hu : u * u = 1) (habc : a * b * c = 1) :
    u * a * (u * b * (u * c)) = u := by
  have h3 : u * a * (u * b * (u * c)) = u * u * u * (a * b * c) := by
    simp only [mul_assoc, mul_comm, mul_left_comm]
  rw [h3, habc, mul_one, mul_assoc, hu, mul_one]
theorem eulerLhs_mod_two_eq_eulerRhs_mod_two [Fintype D] [DecidableEq D]
    (G : Hypermap D) : G.EulerLhs % 2 = G.EulerRhs % 2 := by
  have hu : (-1 : ℤˣ) ^ 2 = 1 := by decide
  have hN : Nat.card D = Fintype.card D := Nat.card_eq_fintype_card
  have hu2 : ((-1 : ℤˣ) ^ Fintype.card D) * ((-1 : ℤˣ) ^ Fintype.card D) = 1 := by
    rw [← pow_add]
    exact (Nat.even_iff.mpr (by omega)).neg_one_pow
  have hsign :
      Equiv.Perm.sign G.edge * Equiv.Perm.sign G.node * Equiv.Perm.sign G.face = 1 := by
    have h := congrArg Equiv.Perm.sign G.node_face_edge
    simp only [map_mul, map_one] at h
    calc Equiv.Perm.sign G.edge * Equiv.Perm.sign G.node * Equiv.Perm.sign G.face
        = Equiv.Perm.sign G.node * Equiv.Perm.sign G.face * Equiv.Perm.sign G.edge := by
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ = 1 := h
  refine neg_one_pow_inj ?_
  have hlhs : (-1 : ℤˣ) ^ G.EulerLhs = (-1 : ℤˣ) ^ Fintype.card D := by
    rw [EulerLhs, hN, pow_add, pow_mul, hu, one_pow, one_mul]
  have hrhs : (-1 : ℤˣ) ^ G.EulerRhs = (-1 : ℤˣ) ^ Fintype.card D := by
    rw [EulerRhs, pow_add, pow_add, neg_one_pow_cycleCount, neg_one_pow_cycleCount,
      neg_one_pow_cycleCount]
    exact units_triple hu2 hsign
  rw [hlhs, hrhs]
end Hypermap
end FourColor
end

-- Grid
section
namespace FourColor
abbrev GPoint := ℤ × ℤ
def halfg (d : GPoint) : GPoint := (d.1 / 2, d.2 / 2)
def oddg (d : GPoint) : GPoint := (d.1 % 2, d.2 % 2)
def IsOddg (c : GPoint) : Prop := (c.1 = 0 ∨ c.1 = 1) ∧ (c.2 = 0 ∨ c.2 = 1)
def ccw (p : GPoint) : GPoint := (1 - p.2, p.1)
def arcg (c : GPoint) : GPoint := ccw c - c
def end0g (d : GPoint) : GPoint := halfg d + oddg d
def end1g (d : GPoint) : GPoint := halfg d + ccw (oddg d)
def gface (d : GPoint) : GPoint := d + arcg (oddg d)
def gnode (d : GPoint) : GPoint := d - arcg (oddg d)
def gedge (d : GPoint) : GPoint := d + (arcg (oddg d) - arcg (ccw (oddg d)))
theorem halfgK (d : GPoint) : halfg d + halfg d + oddg d = d := by
  obtain ⟨x, y⟩ := d
  simp only [halfg, oddg, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> omega
theorem oddgP (d : GPoint) : IsOddg (oddg d) := by
  obtain ⟨x, y⟩ := d
  exact ⟨by have := Int.emod_two_eq_zero_or_one x; simpa [oddg] using this,
    by have := Int.emod_two_eq_zero_or_one y; simpa [oddg] using this⟩
theorem oddg_add_self (p d : GPoint) : oddg (p + p + d) = oddg d := by
  obtain ⟨a, b⟩ := p; obtain ⟨x, y⟩ := d
  simp only [oddg, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> omega
theorem halfg_add_self (p d : GPoint) : halfg (p + p + d) = p + halfg d := by
  obtain ⟨a, b⟩ := p; obtain ⟨x, y⟩ := d
  simp only [halfg, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> omega
@[simp] theorem halfg_double (p : GPoint) : halfg (p + p) = p := by
  obtain ⟨x, y⟩ := p
  simp only [halfg, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> omega
@[simp] theorem oddg_double (p : GPoint) : oddg (p + p) = 0 := by
  obtain ⟨x, y⟩ := p
  simp only [oddg, Prod.mk_add_mk, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  constructor <;> omega
theorem oddg_of_isOddg {c : GPoint} (hc : IsOddg c) : oddg c = c := by
  obtain ⟨x, y⟩ := c
  rcases hc with ⟨hx | hx, hy | hy⟩ <;> subst hx <;> subst hy <;> rfl
theorem halfg_of_isOddg {c : GPoint} (hc : IsOddg c) : halfg c = 0 := by
  obtain ⟨x, y⟩ := c
  rcases hc with ⟨hx | hx, hy | hy⟩ <;> subst hx <;> subst hy <;> rfl
theorem oddg_eq {p c : GPoint} (hc : IsOddg c) : oddg (p + p + c) = c := by
  rw [oddg_add_self, oddg_of_isOddg hc]
theorem halfg_eq {p c : GPoint} (hc : IsOddg c) : halfg (p + p + c) = p := by
  rw [halfg_add_self, halfg_of_isOddg hc, add_zero]
theorem isOddg_ccw {c : GPoint} (hc : IsOddg c) : IsOddg (ccw c) := by
  obtain ⟨x, y⟩ := c
  rcases hc with ⟨hx | hx, hy | hy⟩ <;> subst hx <;> subst hy <;>
    exact ⟨by norm_num [ccw], by norm_num [ccw]⟩
theorem ccw4 (p : GPoint) : ccw (ccw (ccw (ccw p))) = p := by
  obtain ⟨x, y⟩ := p
  simp only [ccw, Prod.mk.injEq]
  constructor <;> ring
theorem ccw2 (p : GPoint) : ccw (ccw p) = ((1 : ℤ), (1 : ℤ)) - p := by
  obtain ⟨x, y⟩ := p
  rfl
theorem gface_eq (d : GPoint) : gface d = halfg d + halfg d + ccw (oddg d) := by
  have h := halfgK d
  rw [gface, arcg]
  nth_rewrite 1 [← h]
  abel
theorem oddg_gface (d : GPoint) : oddg (gface d) = ccw (oddg d) := by
  rw [gface_eq, oddg_eq (isOddg_ccw (oddgP d))]
theorem halfg_gface (d : GPoint) : halfg (gface d) = halfg d := by
  rw [gface_eq, halfg_eq (isOddg_ccw (oddgP d))]
theorem gface4 (d : GPoint) : gface (gface (gface (gface d))) = d := by
  rw [gface_eq (gface (gface (gface d))), halfg_gface, halfg_gface, halfg_gface,
    oddg_gface, oddg_gface, oddg_gface, ccw4]
  exact halfgK d
theorem gnode_eq (d : GPoint) : gnode d = halfg d + halfg d + oddg d - arcg (oddg d) := by
  rw [gnode, halfgK]
theorem gnode_gface (d : GPoint) : gnode (gface d) = gedge d := by
  rw [gnode, oddg_gface, gface, gedge]
  abel
theorem arcg_ccw2 {c : GPoint} (hc : IsOddg c) : arcg (ccw (ccw c)) = - arcg c := by
  obtain ⟨x, y⟩ := c
  rcases hc with ⟨hx | hx, hy | hy⟩ <;> subst hx <;> subst hy <;> rfl
theorem arcg_sum {c : GPoint} (hc : IsOddg c) :
    arcg c + arcg (ccw c) + arcg (ccw (ccw c)) + arcg (ccw (ccw (ccw c))) = 0 := by
  obtain ⟨x, y⟩ := c
  rcases hc with ⟨hx | hx, hy | hy⟩ <;> subst hx <;> subst hy <;> rfl
theorem gnode_eq' (d : GPoint) :
    gnode d = (halfg d - arcg (oddg d)) + (halfg d - arcg (oddg d)) + ccw (oddg d) := by
  have h := halfgK d
  rw [gnode, arcg]
  nth_rewrite 1 [← h]
  abel
theorem oddg_gnode (d : GPoint) : oddg (gnode d) = ccw (oddg d) := by
  rw [gnode_eq', oddg_eq (isOddg_ccw (oddgP d))]
theorem halfg_gnode (d : GPoint) : halfg (gnode d) = halfg d - arcg (oddg d) := by
  rw [gnode_eq', halfg_eq (isOddg_ccw (oddgP d))]
theorem gnode4 (d : GPoint) : gnode (gnode (gnode (gnode d))) = d := by
  have hs := arcg_sum (oddgP d)
  have h := halfgK d
  rw [gnode_eq' (gnode (gnode (gnode d)))]
  simp only [halfg_gnode, oddg_gnode, ccw4]
  have hz : halfg d - arcg (oddg d) - arcg (ccw (oddg d)) - arcg (ccw (ccw (oddg d)))
      - arcg (ccw (ccw (ccw (oddg d)))) = halfg d := by
    rw [show halfg d - arcg (oddg d) - arcg (ccw (oddg d)) - arcg (ccw (ccw (oddg d)))
        - arcg (ccw (ccw (ccw (oddg d))))
      = halfg d - (arcg (oddg d) + arcg (ccw (oddg d)) + arcg (ccw (ccw (oddg d)))
        + arcg (ccw (ccw (ccw (oddg d))))) from by abel, hs, sub_zero]
  rw [hz]
  exact h
theorem oddg_gedge (d : GPoint) : oddg (gedge d) = ccw (ccw (oddg d)) := by
  rw [← gnode_gface, oddg_gnode, oddg_gface]
theorem halfg_gedge (d : GPoint) : halfg (gedge d) = halfg d - arcg (ccw (oddg d)) := by
  rw [← gnode_gface, halfg_gnode, oddg_gface, halfg_gface]
theorem gedge_eq (d : GPoint) :
    gedge d = (halfg d - arcg (ccw (oddg d))) + (halfg d - arcg (ccw (oddg d)))
      + ccw (ccw (oddg d)) := by
  rw [← gnode_gface, gnode_eq', oddg_gface, halfg_gface]
theorem gedge2 (d : GPoint) : gedge (gedge d) = d := by
  have h := halfgK d
  have hopp : arcg (ccw (ccw (ccw (oddg d)))) = - arcg (ccw (oddg d)) :=
    arcg_ccw2 (isOddg_ccw (oddgP d))
  rw [gedge_eq (gedge d), halfg_gedge, oddg_gedge, ccw4, hopp]
  rw [show halfg d - arcg (ccw (oddg d)) - -arcg (ccw (oddg d)) = halfg d from by abel]
  exact h
def gfacePerm : Equiv.Perm GPoint where
  toFun := gface
  invFun := fun d => gface (gface (gface d))
  left_inv := gface4
  right_inv := fun d => gface4 d
def gnodePerm : Equiv.Perm GPoint where
  toFun := gnode
  invFun := fun d => gnode (gnode (gnode d))
  left_inv := gnode4
  right_inv := fun d => gnode4 d
def gedgePerm : Equiv.Perm GPoint where
  toFun := gedge
  invFun := gedge
  left_inv := gedge2
  right_inv := gedge2
def gridHypermap : Hypermap GPoint where
  edge := gedgePerm
  node := gnodePerm
  face := gfacePerm
  node_face_edge := Equiv.ext fun d => by
    show gnode (gface (gedge d)) = d
    rw [gnode_gface, gedge2]
structure GRect where
  xmin : ℤ
  xmax : ℤ
  ymin : ℤ
  ymax : ℤ
def GRect.toRegion (r : GRect) : Set GPoint :=
  {p | r.xmin ≤ p.1 ∧ p.1 < r.xmax ∧ r.ymin ≤ p.2 ∧ p.2 < r.ymax}
@[simp] theorem GRect.mem_toRegion (r : GRect) (p : GPoint) :
    p ∈ r.toRegion ↔ r.xmin ≤ p.1 ∧ p.1 < r.xmax ∧ r.ymin ≤ p.2 ∧ p.2 < r.ymax :=
  Iff.rfl
def extendGRect (p : GPoint) (r : GRect) : GRect :=
  ⟨min r.xmin p.1, max r.xmax (p.1 + 1), min r.ymin p.2, max r.ymax (p.2 + 1)⟩
theorem mem_extendGRect_self (p : GPoint) (r : GRect) :
    p ∈ (extendGRect p r).toRegion := by
  refine ⟨min_le_right _ _, ?_, min_le_right _ _, ?_⟩ <;>
    exact lt_of_lt_of_le (by omega) (le_max_right _ _)
theorem subset_extendGRect (p : GPoint) (r : GRect) :
    r.toRegion ⊆ (extendGRect p r).toRegion := by
  rintro q ⟨h1, h2, h3, h4⟩
  exact ⟨le_trans (min_le_left _ _) h1, lt_of_lt_of_le h2 (le_max_left _ _),
    le_trans (min_le_left _ _) h3, lt_of_lt_of_le h4 (le_max_left _ _)⟩
def zwidth (a b : ℤ) : ℕ := (b - a).toNat
def GRect.width (r : GRect) : ℕ := zwidth r.xmin r.xmax
def GRect.height (r : GRect) : ℕ := zwidth r.ymin r.ymax
def GRect.area (r : GRect) : ℕ := r.width * r.height
def GRect.Proper (r : GRect) : Prop := 0 < r.area
theorem zwidth_pos_iff (a b : ℤ) : 0 < zwidth a b ↔ a < b := by
  simp only [zwidth]
  omega
theorem GRect.proper_iff (r : GRect) :
    r.Proper ↔ (r.xmin < r.xmax ∧ r.ymin < r.ymax) := by
  simp only [Proper, area, width, height]
  constructor
  · intro h
    have hx : 0 < zwidth r.xmin r.xmax := by
      rcases Nat.eq_zero_or_pos (zwidth r.xmin r.xmax) with h0 | h0
      · rw [h0] at h; simp at h
      · exact h0
    have hy : 0 < zwidth r.ymin r.ymax := by
      rcases Nat.eq_zero_or_pos (zwidth r.ymin r.ymax) with h0 | h0
      · rw [h0] at h; simp at h
      · exact h0
    exact ⟨(zwidth_pos_iff _ _).mp hx, (zwidth_pos_iff _ _).mp hy⟩
  · rintro ⟨hx, hy⟩
    exact Nat.mul_pos ((zwidth_pos_iff _ _).mpr hx) ((zwidth_pos_iff _ _).mpr hy)
theorem GRect.proper_iff_nonempty (r : GRect) : r.Proper ↔ r.toRegion.Nonempty := by
  rw [proper_iff]
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨(r.xmin, r.ymin), le_rfl, hx, le_rfl, hy⟩
  · rintro ⟨p, h1, h2, h3, h4⟩
    exact ⟨lt_of_le_of_lt h1 h2, lt_of_le_of_lt h3 h4⟩
def GRect.inset (r : GRect) : GRect := ⟨r.xmin + 1, r.xmax - 1, r.ymin + 1, r.ymax - 1⟩
def gtouch (p : GPoint) : GRect := ⟨p.1 - 1, p.1 + 2, p.2 - 1, p.2 + 2⟩
def ltouch (q : GPoint) : GRect := ⟨q.1 - 1, q.1 + 1, q.2 - 1, q.2 + 1⟩
theorem GRect.mem_inset_iff (r : GRect) (p : GPoint) :
    p ∈ r.inset.toRegion ↔ (gtouch p).toRegion ⊆ r.toRegion := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ q ⟨g1, g2, g3, g4⟩
    simp only [inset, gtouch] at *
    exact ⟨by omega, by omega, by omega, by omega⟩
  · intro h
    have h1 := h (show ((p.1 - 1, p.2 - 1) : GPoint) ∈ (gtouch p).toRegion by
      simp only [gtouch, GRect.mem_toRegion]; omega)
    have h2 := h (show ((p.1 + 1, p.2 + 1) : GPoint) ∈ (gtouch p).toRegion by
      simp only [gtouch, GRect.mem_toRegion]; omega)
    simp only [inset, GRect.mem_toRegion] at *
    omega
def refineRect (r : GRect) : GRect :=
  ⟨r.xmin + r.xmin, r.xmax + r.xmax, r.ymin + r.ymin, r.ymax + r.ymax⟩
theorem mem_refineRect (r : GRect) (p : GPoint) :
    p ∈ (refineRect r).toRegion ↔ halfg p ∈ r.toRegion := by
  simp only [refineRect, GRect.mem_toRegion, halfg]
  omega
theorem zwidth_double (a b : ℤ) : zwidth (a + a) (b + b) = 2 * zwidth a b := by
  simp only [zwidth]
  omega
theorem area_refineRect (r : GRect) : (refineRect r).area = 4 * r.area := by
  simp only [GRect.area, GRect.width, GRect.height, refineRect, zwidth_double]
  ring
theorem proper_refineRect (r : GRect) : (refineRect r).Proper ↔ r.Proper := by
  simp only [GRect.Proper, area_refineRect]
  omega
theorem refine_inset (r : GRect) :
    refineRect r.inset = (refineRect r).inset.inset := by
  simp only [refineRect, GRect.inset, GRect.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩
def gchop (d : GPoint) : Set GPoint :=
  if (oddg d).1 = 0 then
    (if (oddg d).2 = 0 then {p | (halfg d).2 ≤ p.2} else {p | (halfg d).1 ≤ p.1})
  else
    (if (oddg d).2 = 0 then {p | p.1 ≤ (halfg d).1} else {p | p.2 ≤ (halfg d).2})
theorem gchop_halfg (d : GPoint) : halfg d ∈ gchop d := by
  simp only [gchop]
  split <;> split <;> simp
theorem arcg_ccw_eq {c : GPoint} (hc : IsOddg c) :
    arcg (ccw c) = (if c.1 = 0 then (if c.2 = 0 then ((0 : ℤ), (1 : ℤ)) else (1, 0))
      else (if c.2 = 0 then (-1, 0) else (0, -1))) := by
  obtain ⟨x, y⟩ := c
  rcases hc with ⟨hx | hx, hy | hy⟩ <;> subst hx <;> subst hy <;> simp [arcg, ccw]
theorem gchop_gedge (d : GPoint) (p : GPoint) : p ∈ gchop (gedge d) ↔ p ∉ gchop d := by
  have hodd : oddg (gedge d) = ((1 : ℤ), (1 : ℤ)) - oddg d := by rw [oddg_gedge, ccw2]
  have hhalf := halfg_gedge d
  have harc := arcg_ccw_eq (oddgP d)
  obtain ⟨hx | hx, hy | hy⟩ := oddgP d
  · have h1 : (oddg (gedge d)).1 = 1 := by rw [hodd]; simp [hx]
    have h2 : (oddg (gedge d)).2 = 1 := by rw [hodd]; simp [hy]
    have h3 : (halfg (gedge d)).2 = (halfg d).2 - 1 := by
      rw [hhalf, harc, if_pos hx, if_pos hy]; rfl
    simp only [gchop, h1, h2, hx, hy, h3, Set.mem_ofPred_eq, if_pos, if_neg, one_ne_zero,
      if_false, if_true]
    omega
  · have h1 : (oddg (gedge d)).1 = 1 := by rw [hodd]; simp [hx]
    have h2 : (oddg (gedge d)).2 = 0 := by rw [hodd]; simp [hy]
    have h3 : (halfg (gedge d)).1 = (halfg d).1 - 1 := by
      rw [hhalf, harc, if_pos hx, if_neg (by omega : ¬((oddg d).2 = 0))]; rfl
    simp only [gchop, h1, h2, hx, hy, h3, Set.mem_ofPred_eq, one_ne_zero, if_false, if_true]
    omega
  · have h1 : (oddg (gedge d)).1 = 0 := by rw [hodd]; simp [hx]
    have h2 : (oddg (gedge d)).2 = 1 := by rw [hodd]; simp [hy]
    have h3 : (halfg (gedge d)).1 = (halfg d).1 + 1 := by
      rw [hhalf, harc, if_neg (by omega : ¬((oddg d).1 = 0)), if_pos hy]
      simp only [Prod.fst_sub]
      omega
    simp only [gchop, h1, h2, hx, hy, h3, Set.mem_ofPred_eq, one_ne_zero, if_false, if_true]
    omega
  · have h1 : (oddg (gedge d)).1 = 0 := by rw [hodd]; simp [hx]
    have h2 : (oddg (gedge d)).2 = 0 := by rw [hodd]; simp [hy]
    have h3 : (halfg (gedge d)).2 = (halfg d).2 + 1 := by
      rw [hhalf, harc, if_neg (by omega : ¬((oddg d).1 = 0)),
        if_neg (by omega : ¬((oddg d).2 = 0))]
      simp only [Prod.snd_sub]
      omega
    simp only [gchop, h1, h2, hx, hy, h3, Set.mem_ofPred_eq, one_ne_zero, if_false, if_true]
    omega
def gchop1 (d : GPoint) : Set GPoint := gchop (gface (gface (gedge d)))
def gchopRect (r : GRect) (d : GPoint) : GRect :=
  if (oddg d).1 = 0 then
    (if (oddg d).2 = 0 then ⟨r.xmin, r.xmax, max r.ymin (halfg d).2, r.ymax⟩
     else ⟨max r.xmin (halfg d).1, r.xmax, r.ymin, r.ymax⟩)
  else
    (if (oddg d).2 = 0 then ⟨r.xmin, min r.xmax ((halfg d).1 + 1), r.ymin, r.ymax⟩
     else ⟨r.xmin, r.xmax, r.ymin, min r.ymax ((halfg d).2 + 1)⟩)
theorem mem_gchopRect (r : GRect) (d : GPoint) (p : GPoint) :
    p ∈ (gchopRect r d).toRegion ↔ p ∈ r.toRegion ∧ p ∈ gchop d := by
  obtain ⟨hx | hx, hy | hy⟩ := oddgP d <;>
    simp only [gchopRect, gchop, hx, hy, GRect.mem_toRegion, Set.mem_ofPred_eq,
      max_le_iff, lt_min_iff, one_ne_zero, if_false, if_true] <;>
    constructor <;> intro h <;> omega
theorem gchopRect_subset (r : GRect) (d : GPoint) :
    (gchopRect r d).toRegion ⊆ r.toRegion := fun _ hp => ((mem_gchopRect r d _).mp hp).1
def gchop1Rect (r : GRect) (d : GPoint) : GRect := gchopRect r (gface (gface (gedge d)))
theorem mem_gchop1Rect (r : GRect) (d : GPoint) (p : GPoint) :
    p ∈ (gchop1Rect r d).toRegion ↔ p ∈ r.toRegion ∧ p ∈ gchop1 d :=
  mem_gchopRect r _ p
def GRect.toFinset (r : GRect) : Finset GPoint :=
  (Finset.Ico r.xmin r.xmax) ×ˢ (Finset.Ico r.ymin r.ymax)
@[simp] theorem GRect.mem_toFinset (r : GRect) (p : GPoint) :
    p ∈ r.toFinset ↔ p ∈ r.toRegion := by
  simp only [toFinset, Finset.mem_product, Finset.mem_Ico, mem_toRegion]
  tauto
@[simp] theorem GRect.card_toFinset (r : GRect) : r.toFinset.card = r.area := by
  simp only [toFinset, Finset.card_product, Int.card_Ico, area, width, height, zwidth]
theorem area_le_of_subset {r s : GRect} (h : r.toRegion ⊆ s.toRegion) : r.area ≤ s.area := by
  rw [← GRect.card_toFinset, ← GRect.card_toFinset]
  exact Finset.card_le_card fun p hp =>
    (GRect.mem_toFinset s p).mpr (h ((GRect.mem_toFinset r p).mp hp))
theorem area_lt_of_ssubset {r s : GRect} {p : GPoint} (h : r.toRegion ⊆ s.toRegion)
    (hps : p ∈ s.toRegion) (hpr : p ∉ r.toRegion) : r.area < s.area := by
  rw [← GRect.card_toFinset, ← GRect.card_toFinset]
  refine Finset.card_lt_card ⟨fun q hq =>
    (GRect.mem_toFinset s q).mpr (h ((GRect.mem_toFinset r q).mp hq)), ?_⟩
  intro hsub
  exact hpr ((GRect.mem_toFinset r p).mp (hsub ((GRect.mem_toFinset s p).mpr hps)))
theorem end0g_gface (d : GPoint) : end0g (gface d) = end1g d := by
  rw [end0g, halfg_gface, oddg_gface, end1g]
theorem halfg_iter_gface (i : ℕ) (d : GPoint) : halfg (gface^[i] d) = halfg d := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', halfg_gface, ih]
theorem oddg_iter_gface (i : ℕ) (d : GPoint) : oddg (gface^[i] d) = ccw^[i] (oddg d) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', oddg_gface, ih, Function.iterate_succ_apply']
theorem arcg_ccw_ne_zero {c : GPoint} (hc : IsOddg c) : arcg (ccw c) ≠ 0 := by
  obtain ⟨x, y⟩ := c
  rcases hc with ⟨hx | hx, hy | hy⟩ <;> subst hx <;> subst hy <;> decide
theorem halfg_gedge_ne (d : GPoint) : halfg (gedge d) ≠ halfg d := by
  rw [halfg_gedge]
  intro hc
  exact arcg_ccw_ne_zero (oddgP d) (sub_eq_self.mp hc)
theorem exists_iter_ccw {c c' : GPoint} (hc : IsOddg c) (hc' : IsOddg c') :
    ∃ i < 4, ccw^[i] c = c' := by
  obtain ⟨x, y⟩ := c
  obtain ⟨x', y'⟩ := c'
  rcases hc with ⟨hx | hx, hy | hy⟩ <;> rcases hc' with ⟨hx' | hx', hy' | hy'⟩ <;>
    subst hx <;> subst hy <;> subst hx' <;> subst hy' <;>
    first
      | exact ⟨0, by norm_num, by decide⟩
      | exact ⟨1, by norm_num, by decide⟩
      | exact ⟨2, by norm_num, by decide⟩
      | exact ⟨3, by norm_num, by decide⟩
theorem exists_iter_gface {d₁ d₂ : GPoint} (h : halfg d₁ = halfg d₂) :
    ∃ i < 4, gface^[i] d₁ = d₂ := by
  obtain ⟨i, hi, hci⟩ := exists_iter_ccw (oddgP d₁) (oddgP d₂)
  refine ⟨i, hi, ?_⟩
  have h1 := halfgK (gface^[i] d₁)
  have h2 := halfgK d₂
  rw [halfg_iter_gface, oddg_iter_gface, hci, h] at h1
  exact h1.symm.trans h2
theorem gface_def (d : GPoint) : gface d = d + arcg (oddg d) := rfl
theorem gnode_def (d : GPoint) : gnode d = d - arcg (oddg d) := rfl
theorem gedge_def (d : GPoint) : gedge d = d + (arcg (oddg d) - arcg (ccw (oddg d))) := rfl
theorem gnode_injective : Function.Injective gnode := by
  intro a b h
  have h4 : gnode (gnode (gnode (gnode a))) = gnode (gnode (gnode (gnode b))) := by
    rw [show gnode a = gnode b from h]
  rwa [gnode4, gnode4] at h4
theorem gface_gedge_gnode (d : GPoint) : gface (gedge (gnode d)) = d := by
  refine gnode_injective ?_
  rw [gnode_gface, gedge2]
theorem gchop_subset_gchop1 (d : GPoint) : gchop d ⊆ gchop1 d := by
  intro q hq
  revert hq
  rcases oddgP d with ⟨hx | hx, hy | hy⟩ <;>
    simp [gchop1, gchop, halfg_gface, oddg_gface, halfg_gedge, oddg_gedge, arcg, ccw,
      hx, hy] <;> omega
theorem mem_gtouch_iff_chop1 (d q : GPoint) :
    q ∈ (gtouch (halfg d)).toRegion ↔
      q ∈ gchop1 d ∧ q ∈ gchop1 (gface d) ∧ q ∈ gchop1 (gface (gface d)) ∧
        q ∈ gchop1 (gface (gface (gface d))) := by
  rcases oddgP d with ⟨hx | hx, hy | hy⟩ <;>
    simp [gchop1, gchop, gtouch, halfg_gface, oddg_gface, halfg_gedge, oddg_gedge,
      arcg, ccw, hx, hy] <;> omega
theorem gchop_shift (d : GPoint) : gchop (gface (gedge (gface d))) = gchop d := by
  ext q
  rcases oddgP d with ⟨hx | hx, hy | hy⟩ <;>
    simp [gchop, halfg_gface, oddg_gface, halfg_gedge, oddg_gedge, arcg, ccw, hx, hy]
theorem gchop1_shift (d : GPoint) : gchop1 (gface (gedge (gface d))) = gchop1 d := by
  ext q
  rcases oddgP d with ⟨hx | hx, hy | hy⟩ <;>
    simp [gchop1, gchop, halfg_gface, oddg_gface, halfg_gedge, oddg_gedge, arcg, ccw,
      hx, hy]
theorem gchop1_gface3_gedge (d : GPoint) :
    gchop1 (gface (gface (gface (gedge d)))) = gchop1 (gface d) := by
  ext q
  rcases oddgP d with ⟨hx | hx, hy | hy⟩ <;>
    simp [gchop1, gchop, halfg_gface, oddg_gface, halfg_gedge, oddg_gedge, arcg, ccw,
      hx, hy]
theorem gtouch_gedge (d : GPoint) : halfg (gedge d) ∈ (gtouch (halfg d)).toRegion := by
  rcases oddgP d with ⟨hx | hx, hy | hy⟩ <;>
    simp [gtouch, halfg_gedge, arcg, ccw, hx, hy] <;> omega
theorem GRect.mem_of_mem_inset {r : GRect} {p : GPoint} (h : p ∈ r.inset.toRegion) :
    p ∈ r.toRegion := by
  simp only [GRect.inset, GRect.mem_toRegion] at h ⊢
  omega
theorem mem_gchopRect_halfg {r : GRect} {d q : GPoint}
    (he : halfg (gedge d) ∈ r.toRegion) (hq : q ∈ (gchopRect r d).toRegion) :
    halfg d ∈ (gchopRect r d).toRegion := by
  rw [mem_gchopRect] at hq ⊢
  refine ⟨?_, gchop_halfg d⟩
  obtain ⟨hqr, hqc⟩ := hq
  revert he hqr hqc
  rcases oddgP d with ⟨hx | hx, hy | hy⟩ <;>
    simp [GRect.mem_toRegion, gchop, halfg_gedge, arcg, ccw, hx, hy] <;> omega
theorem mem_inset_gedge {r : GRect} {d : GPoint} (hp : halfg d ∈ r.inset.toRegion)
    (h2 : halfg (gedge (gface (gface (gedge d)))) ∈ r.toRegion) :
    halfg (gedge d) ∈ r.inset.toRegion := by
  revert hp h2
  rcases oddgP d with ⟨hx | hx, hy | hy⟩ <;>
    simp [GRect.inset, GRect.mem_toRegion, halfg_gedge, halfg_gface, oddg_gface,
      oddg_gedge, arcg, ccw, hx, hy] <;> omega
theorem gnode_gnode_eq (p : GPoint) :
    gnode (gnode p) = p - arcg (oddg p) - arcg (ccw (oddg p)) := by
  rw [gnode_def (gnode p), oddg_gnode, gnode_def p]
theorem gnode_gnode_mem_gtouch (p : GPoint) :
    gnode (gnode p) ∈ (gtouch p).toRegion := by
  rw [gnode_gnode_eq]
  rcases oddgP p with ⟨hx | hx, hy | hy⟩ <;>
    simp [gtouch, arcg, ccw, hx, hy] <;> omega
theorem mem_of_gnode_gnode {r : GRect} {p : GPoint} (h1 : p ∈ r.toRegion)
    (h2 : gnode (gnode p) ∈ r.toRegion) : gnode p ∈ r.toRegion := by
  rw [gnode_gnode_eq] at h2
  rw [gnode_def]
  revert h1 h2
  rcases oddgP p with ⟨hx | hx, hy | hy⟩ <;>
    simp [GRect.mem_toRegion, arcg, ccw, hx, hy] <;> omega
end FourColor
end

-- Matte
section
namespace FourColor
def MRLink (d₁ d₂ : GPoint) : Prop := end1g d₁ = end0g d₂
def IsRingCycle (r : GPoint → GPoint → Prop) (l : List GPoint) : Prop :=
  List.IsChain r (l ++ l.take 1)
def gborder (m : Finset GPoint) : Set GPoint :=
  {d | halfg d ∈ m ∧ halfg (gedge d) ∉ m}
structure Matte where
  disk : Finset GPoint
  ring : List GPoint
  disk_nonempty : disk.Nonempty
  ring_cycle : IsRingCycle MRLink ring
  ring_simple : (ring.map end0g).Nodup
  mem_ring : ∀ d, d ∈ ring ↔ d ∈ gborder disk
namespace Matte
theorem gedge_notMem_ring (m : Matte) {d : GPoint} (hd : d ∈ m.ring) :
    gedge d ∉ m.ring := by
  intro he
  have h1 := (m.mem_ring d).mp hd
  have h2 := (m.mem_ring _).mp he
  rw [gborder, Set.mem_ofPred_eq, gedge2] at h2
  exact h1.2 h2.1
theorem ring_nodup (m : Matte) : m.ring.Nodup :=
  List.Nodup.of_map _ m.ring_simple
def Adj (m₁ m₂ : Matte) : Prop := ∃ d ∈ m₂.ring, gedge d ∈ m₁.ring
theorem adj_symm {m₁ m₂ : Matte} (h : Adj m₁ m₂) : Adj m₂ m₁ := by
  obtain ⟨d, hd, he⟩ := h
  exact ⟨gedge d, he, by rwa [gedge2]⟩
theorem adj_irrefl (m : Matte) : ¬ Adj m m := by
  rintro ⟨d, hd, he⟩
  exact m.gedge_notMem_ring hd he
end Matte
namespace PointMatte
variable (p : GPoint)
def ring : List GPoint :=
  [p + p, gface (p + p), gface (gface (p + p)), gface (gface (gface (p + p)))]
theorem mem_ring_iff (d : GPoint) : d ∈ ring p ↔ halfg d = p := by
  constructor
  · intro hd
    have hh : halfg (p + p) = p := halfg_double p
    simp only [ring, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact hh
    · rw [halfg_gface, hh]
    · rw [halfg_gface, halfg_gface, hh]
    · rw [halfg_gface, halfg_gface, halfg_gface, hh]
  · intro hd
    have hh : halfg (p + p) = p := halfg_double p
    obtain ⟨i, hi, hgi⟩ := exists_iter_gface (d₁ := p + p) (d₂ := d) (by rw [hh, hd])
    simp only [ring, List.mem_cons, List.not_mem_nil, or_false]
    match i, hi with
    | 0, _ => exact Or.inl (by simpa using hgi.symm)
    | 1, _ => exact Or.inr (Or.inl (by simpa [Function.iterate_succ_apply] using hgi.symm))
    | 2, _ => exact Or.inr (Or.inr (Or.inl (by
        simpa [Function.iterate_succ_apply] using hgi.symm)))
    | 3, _ => exact Or.inr (Or.inr (Or.inr (by
        simpa [Function.iterate_succ_apply] using hgi.symm)))
theorem ring_cycle : IsRingCycle MRLink (ring p) := by
  have h4 : gface (gface (gface (gface (p + p)))) = p + p := gface4 _
  simp only [IsRingCycle, ring, List.take_succ_cons, List.take_zero, List.cons_append,
    List.nil_append]
  refine List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_
    (List.IsChain.cons_cons ?_ (List.isChain_singleton _))))
  · exact (end0g_gface _).symm
  · exact (end0g_gface _).symm
  · exact (end0g_gface _).symm
  · have h := end0g_gface (gface (gface (gface (p + p))))
    rw [h4] at h
    exact h.symm
theorem ring_simple : ((ring p).map end0g).Nodup := by
  have hlist : (ring p).map end0g
      = [(0 : GPoint), ccw 0, ccw (ccw 0), ccw (ccw (ccw 0))].map fun c => p + c := by
    simp only [ring, List.map_cons, List.map_nil, end0g, halfg_gface, oddg_gface,
      halfg_double, oddg_double]
  rw [hlist]
  exact List.Nodup.map (fun c c' hcc => add_left_cancel hcc) (by decide)
theorem ring_def (d : GPoint) : d ∈ ring p ↔ d ∈ gborder {p} := by
  rw [mem_ring_iff, gborder, Set.mem_ofPred_eq, Finset.mem_singleton,
    Finset.mem_singleton]
  constructor
  · intro hd
    exact ⟨hd, fun hc => halfg_gedge_ne d (hc.trans hd.symm)⟩
  · exact fun h => h.1
end PointMatte
def pointMatte (p : GPoint) : Matte where
  disk := {p}
  ring := PointMatte.ring p
  disk_nonempty := Finset.singleton_nonempty p
  ring_cycle := PointMatte.ring_cycle p
  ring_simple := PointMatte.ring_simple p
  mem_ring := PointMatte.ring_def p
theorem end0g_gedge (d : GPoint) : end0g (gedge d) = end1g d := by
  rw [end0g, halfg_gedge, oddg_gedge, arcg, end1g]
  abel
theorem end1g_gedge (d : GPoint) : end1g (gedge d) = end0g d := by
  have h : ccw (ccw (ccw (oddg d))) - ccw (ccw (oddg d)) + ccw (oddg d) = oddg d := by
    obtain ⟨x, y⟩ := oddg d
    simp only [ccw, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  rw [end1g, halfg_gedge, oddg_gedge, arcg, end0g]
  rw [show halfg d - (ccw (ccw (oddg d)) - ccw (oddg d)) + ccw (ccw (ccw (oddg d)))
      = halfg d + (ccw (ccw (ccw (oddg d))) - ccw (ccw (oddg d)) + ccw (oddg d)) from by abel, h]
theorem end0g_add_end0g (d : GPoint) : end0g d + end0g d = d + oddg d := by
  calc end0g d + end0g d = halfg d + halfg d + oddg d + oddg d := by
        simp only [end0g]; abel
    _ = d + oddg d := by rw [halfgK]
theorem end1g_add_end1g (d : GPoint) : end1g d + end1g d = gface d + ccw (oddg d) := by
  rw [gface_eq, end1g]
  abel
theorem ccw_ne_self {c : GPoint} (hc : IsOddg c) : ccw c ≠ c := by
  obtain ⟨x, y⟩ := c
  rcases hc with ⟨hx | hx, hy | hy⟩ <;> subst hx <;> subst hy <;> decide
theorem ccw2_ne_self {c : GPoint} (hc : IsOddg c) : ccw (ccw c) ≠ c := by
  obtain ⟨x, y⟩ := c
  rcases hc with ⟨hx | hx, hy | hy⟩ <;> subst hx <;> subst hy <;> decide
theorem gedge_eq_coord (d : GPoint) :
    gedge d = (d.1 + 1 - 2 * (d.2 % 2), d.2 + 2 * (d.1 % 2) - 1) := by
  obtain ⟨a, b⟩ := d
  simp only [gedge, arcg, ccw, oddg, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk.injEq]
  constructor <;> ring
theorem eq_or_eq_gedge_of_mid {d d' : GPoint}
    (h : d + ccw (oddg d) = d' + ccw (oddg d')) : d' = d ∨ d' = gedge d := by
  obtain ⟨a, b⟩ := d
  obtain ⟨a', b'⟩ := d'
  rw [gedge_eq_coord]
  simp only [ccw, oddg, Prod.mk_add_mk, Prod.mk.injEq] at h ⊢
  omega
theorem add_oddg_ne_add_ccw_oddg (d d' : GPoint) : d + oddg d ≠ d' + ccw (oddg d') := by
  obtain ⟨a, b⟩ := d
  obtain ⟨a', b'⟩ := d'
  simp only [oddg, ccw, Prod.mk_add_mk, ne_eq, Prod.mk.injEq, not_and]
  intro _
  omega
theorem halfg_sub_arcg_ccw_mem {c e : GPoint} (hc : IsOddg c) (he : IsOddg e)
    (h : e = c ∨ e = ccw c) : halfg (e - arcg (ccw c)) = -arcg (ccw c) := by
  obtain ⟨x, y⟩ := c
  obtain ⟨s, t⟩ := e
  rcases hc with ⟨hx | hx, hy | hy⟩ <;> rcases he with ⟨hs | hs, ht | ht⟩ <;>
    subst hx <;> subst hy <;> subst hs <;> subst ht <;> revert h <;> decide
theorem halfg_sub_arcg_ccw_notMem {c e : GPoint} (hc : IsOddg c) (he : IsOddg e)
    (h : ¬(e = c ∨ e = ccw c)) : halfg (e - arcg (ccw c)) = 0 := by
  obtain ⟨x, y⟩ := c
  obtain ⟨s, t⟩ := e
  rcases hc with ⟨hx | hx, hy | hy⟩ <;> rcases he with ⟨hs | hs, ht | ht⟩ <;>
    subst hx <;> subst hy <;> subst hs <;> subst ht <;> revert h <;> decide
theorem halfg_halfg_gedge (q : GPoint) :
    halfg (halfg (gedge q))
      = halfg (halfg q) + halfg (oddg (halfg q) - arcg (ccw (oddg q))) := by
  have h : halfg (gedge q)
      = halfg (halfg q) + halfg (halfg q) + (oddg (halfg q) - arcg (ccw (oddg q))) := by
    rw [halfg_gedge, show halfg (halfg q) + halfg (halfg q)
        + (oddg (halfg q) - arcg (ccw (oddg q)))
      = halfg (halfg q) + halfg (halfg q) + oddg (halfg q) - arcg (ccw (oddg q)) from by abel,
      halfgK]
  rw [h, halfg_add_self]
theorem isRingCycle_iff (r : GPoint → GPoint → Prop) (l : List GPoint) :
    IsRingCycle r l ↔ List.IsChain r l ∧ ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, r x y := by
  have hh : (l.take 1).head? = l.head? := by cases l <;> simp
  have hc : List.IsChain r (l.take 1) := by cases l <;> simp
  rw [IsRingCycle, List.isChain_append, hh]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hc, h.2⟩⟩
theorem eq_of_mem_getLast? {α : Type*} {l : List α} {x : α} (hne : l ≠ [])
    (h : x ∈ l.getLast?) : x = l.getLast hne := by
  have h' : l.getLast? = some x := h
  rw [List.getLast?_eq_some_getLast hne] at h'
  exact (Option.some_inj.mp h').symm
theorem eq_of_mem_head? {α : Type*} {l : List α} {x : α} (hne : l ≠ [])
    (h : x ∈ l.head?) : x = l.head hne := by
  have h' : l.head? = some x := h
  rw [List.head?_eq_some_head hne] at h'
  exact (Option.some_inj.mp h').symm
theorem getLast_mem_getLast? {α : Type*} {l : List α} (hne : l ≠ []) :
    l.getLast hne ∈ l.getLast? := by
  rw [List.getLast?_eq_some_getLast hne]; rfl
theorem head_mem_head? {α : Type*} {l : List α} (hne : l ≠ []) :
    l.head hne ∈ l.head? := by
  rw [List.head?_eq_some_head hne]; rfl
theorem IsRingCycle.rotate_one {r : GPoint → GPoint → Prop} {l : List GPoint}
    (h : IsRingCycle r l) : IsRingCycle r (l.rotate 1) := by
  cases l with
  | nil => simpa using h
  | cons a t =>
    cases t with
    | nil => simpa using h
    | cons b t =>
      rw [isRingCycle_iff] at h
      obtain ⟨hchain, hclose⟩ := h
      have hab : r a b := hchain.rel_head? (by simp)
      have hlast : ((a :: b :: t) : List GPoint).getLast?
          = ((b :: t) : List GPoint).getLast? := by simp
      rw [show ((a :: b :: t) : List GPoint).rotate 1 = (b :: t) ++ [a] by simp,
        isRingCycle_iff]
      refine ⟨List.IsChain.append hchain.tail (List.isChain_singleton (R := r) a) ?_, ?_⟩
      · intro x hx y hy
        obtain rfl : a = y := by simpa using hy
        exact hclose x (hlast ▸ hx) a (by simp)
      · intro x hx y hy
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a [])] at hx
        obtain rfl : a = x := by simpa using hx
        obtain rfl : b = y := by simpa using hy
        exact hab
theorem IsRingCycle.rotate {r : GPoint → GPoint → Prop} {l : List GPoint}
    (h : IsRingCycle r l) (n : ℕ) : IsRingCycle r (l.rotate n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [← List.rotate_rotate l n 1]
    exact ih.rotate_one
theorem isRingCycle_rotate_iff {r : GPoint → GPoint → Prop} {l : List GPoint} {n : ℕ} :
    IsRingCycle r (l.rotate n) ↔ IsRingCycle r l := by
  refine ⟨fun h => ?_, fun h => h.rotate n⟩
  obtain ⟨m, hm⟩ := List.IsRotated.forall l n
  exact hm ▸ h.rotate m
theorem exists_rotate_eq_cons {α : Type*} {l : List α} {x : α} (hx : x ∈ l) :
    ∃ (n : ℕ) (t : List α), l.rotate n = x :: t := by
  obtain ⟨s, u, rfl⟩ := List.append_of_mem hx
  exact ⟨s.length, u ++ s, by rw [List.rotate_append_length_eq]; rfl⟩
theorem isRingCycle_surgery {r : GPoint → GPoint → Prop} {s u t : List GPoint}
    (hs : s ≠ []) (hu : u ≠ []) (hcu : List.IsChain r u)
    (hstart : ∀ x, r x (s.head hs) → r x (u.head hu))
    (hend : ∀ y, r (s.getLast hs) y → r (u.getLast hu) y)
    (h : IsRingCycle r (s ++ t)) : IsRingCycle r (u ++ t) := by
  rw [isRingCycle_iff] at h ⊢
  obtain ⟨hchain, hclose⟩ := h
  have hct : List.IsChain r t := hchain.right_of_append
  refine ⟨List.IsChain.append hcu hct ?_, ?_⟩
  · intro x hx y hy
    have ht : t ≠ [] := by rintro rfl; simp at hy
    rw [eq_of_mem_getLast? hu hx, eq_of_mem_head? ht hy]
    exact hend _ (hchain.rel_getLast_head_of_append hs ht)
  · intro x hx y hy
    rw [List.head?_append_of_ne_nil _ hu] at hy
    rw [eq_of_mem_head? hu hy]
    rcases eq_or_ne t [] with rfl | ht
    · rw [List.append_nil] at hx
      rw [eq_of_mem_getLast? hu hx]
      refine hend _ (hstart _ (hclose _ ?_ _ ?_))
      · rw [List.append_nil]; exact getLast_mem_getLast? hs
      · rw [List.append_nil]; exact head_mem_head? hs
    · rw [List.getLast?_append_of_ne_nil _ ht] at hx
      have hx' : x ∈ (s ++ t).getLast? := by
        rw [List.getLast?_append_of_ne_nil _ ht]; exact hx
      have hy' : s.head hs ∈ (s ++ t).head? := by
        rw [List.head?_append_of_ne_nil _ hs]; exact head_mem_head? hs
      exact hstart x (hclose x hx' _ hy')
theorem flatten_map_eq_self {α : Type*} {l : List α} {F : α → List α}
    (h : ∀ y ∈ l, F y = [y]) : (l.map F).flatten = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, List.flatten_cons, h a List.mem_cons_self,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy), List.singleton_append]
theorem mem_flatten_map {α β : Type*} {F : α → List β} {l : List α} {q : β} :
    q ∈ (l.map F).flatten ↔ ∃ a ∈ l, q ∈ F a := by
  simp only [List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨s, ⟨a, ha, rfl⟩, hq⟩; exact ⟨a, ha, hq⟩
  · rintro ⟨a, ha, hq⟩; exact ⟨F a, ⟨a, ha, rfl⟩, hq⟩
theorem head?_flatten_map_pair {α β : Type*} (g h : α → β) (l : List α) :
    ((l.map fun a => [g a, h a]).flatten).head? = l.head?.map g := by
  cases l <;> simp
theorem getLast?_flatten_map_pair {α β : Type*} (g h : α → β) (l : List α) :
    ((l.map fun a => [g a, h a]).flatten).getLast? = l.getLast?.map h := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton t z ih =>
    simp
theorem perm_flatten_map_pair {α β : Type*} (g h : α → β) (l : List α) :
    List.Perm (l.map fun a => [g a, h a]).flatten (l.map g ++ l.map h) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.flatten_cons, List.cons_append]
    exact List.Perm.cons _ ((ih.cons (h a)).trans List.perm_middle.symm)
def CoarseIn (r : Set GPoint) (m : Matte) : Prop :=
  ∀ p ∈ r, ∀ q, halfg q = halfg p → (q ∈ m.disk ↔ p ∈ m.disk)
def rdart0 (d : GPoint) : GPoint := d + d + oddg d
def rdart1 (d : GPoint) : GPoint := gface d + gface d + oddg d
@[simp] theorem halfg_rdart0 (d : GPoint) : halfg (rdart0 d) = d := halfg_eq (oddgP d)
@[simp] theorem oddg_rdart0 (d : GPoint) : oddg (rdart0 d) = oddg d := oddg_eq (oddgP d)
@[simp] theorem halfg_rdart1 (d : GPoint) : halfg (rdart1 d) = gface d := halfg_eq (oddgP d)
@[simp] theorem oddg_rdart1 (d : GPoint) : oddg (rdart1 d) = oddg d := oddg_eq (oddgP d)
theorem end0g_rdart0 (d : GPoint) : end0g (rdart0 d) = d + oddg d := by
  rw [end0g, halfg_rdart0, oddg_rdart0]
theorem end1g_rdart0 (d : GPoint) : end1g (rdart0 d) = d + ccw (oddg d) := by
  rw [end1g, halfg_rdart0, oddg_rdart0]
theorem end0g_rdart1 (d : GPoint) : end0g (rdart1 d) = d + ccw (oddg d) := by
  rw [end0g, halfg_rdart1, oddg_rdart1, gface, arcg]
  abel
theorem end1g_rdart1 (d : GPoint) : end1g (rdart1 d) = gface d + ccw (oddg d) := by
  rw [end1g, halfg_rdart1, oddg_rdart1]
theorem end0g_rdart0_double (d : GPoint) : end0g (rdart0 d) = end0g d + end0g d := by
  rw [end0g_rdart0, end0g_add_end0g]
theorem end1g_rdart1_double (d : GPoint) : end1g (rdart1 d) = end1g d + end1g d := by
  rw [end1g_rdart1, end1g_add_end1g]
theorem mrlink_rdart (d : GPoint) : MRLink (rdart0 d) (rdart1 d) := by
  rw [MRLink, end1g_rdart0, end0g_rdart1]
theorem mrlink_rdart1_rdart0 {d d' : GPoint} (h : MRLink d d') :
    MRLink (rdart1 d) (rdart0 d') := by
  have h' : end1g d = end0g d' := h
  rw [MRLink, end1g_rdart1_double, end0g_rdart0_double, h']
def refineDisk (s : Finset GPoint) : Finset GPoint :=
  s.biUnion fun p => (PointMatte.ring p).toFinset
@[simp] theorem mem_refineDisk {s : Finset GPoint} {q : GPoint} :
    q ∈ refineDisk s ↔ halfg q ∈ s := by
  simp only [refineDisk, Finset.mem_biUnion, List.mem_toFinset, PointMatte.mem_ring_iff]
  exact ⟨fun ⟨_, hp, hq⟩ => hq ▸ hp, fun h => ⟨halfg q, h, rfl⟩⟩
def refineRing (l : List GPoint) : List GPoint :=
  (l.map fun d => [rdart0 d, rdart1 d]).flatten
theorem mem_refineRing {l : List GPoint} {q : GPoint} :
    q ∈ refineRing l ↔ ∃ d ∈ l, oddg q = oddg d ∧ (halfg q = d ∨ halfg q = gface d) := by
  rw [refineRing, mem_flatten_map]
  constructor
  · rintro ⟨d, hd, hq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨d, hd, by simp, Or.inl (by simp)⟩
    · exact ⟨d, hd, by simp, Or.inr (by simp)⟩
  · rintro ⟨d, hd, hc, hp⟩
    refine ⟨d, hd, ?_⟩
    rcases hp with hp | hp
    · have h : rdart0 d = q := by rw [rdart0, ← hc, ← hp, halfgK]
      simp [h]
    · have h : rdart1 d = q := by rw [rdart1, ← hc, ← hp, halfgK]
      simp [h]
theorem refineRing_chain {l : List GPoint} (h : List.IsChain MRLink l) :
    List.IsChain MRLink (refineRing l) := by
  have hnil : [] ∉ l.map fun d => [rdart0 d, rdart1 d] := by simp
  rw [refineRing]
  refine (List.isChain_flatten hnil).mpr ⟨?_, ?_⟩
  · intro s hs
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp hs
    exact List.IsChain.cons_cons (mrlink_rdart d) (List.isChain_singleton _)
  · rw [List.isChain_map]
    refine h.imp fun a b hab x hx y hy => ?_
    obtain rfl : rdart1 a = x := by simpa using hx
    obtain rfl : rdart0 b = y := by simpa using hy
    exact mrlink_rdart1_rdart0 hab
theorem refineRing_cycle {l : List GPoint} (h : IsRingCycle MRLink l) :
    IsRingCycle MRLink (refineRing l) := by
  rw [isRingCycle_iff] at h ⊢
  obtain ⟨hchain, hclose⟩ := h
  refine ⟨refineRing_chain hchain, ?_⟩
  intro x hx y hy
  rcases eq_or_ne l [] with rfl | hne
  · rw [refineRing] at hx; simp at hx
  · rw [refineRing, getLast?_flatten_map_pair, List.getLast?_eq_some_getLast hne] at hx
    rw [refineRing, head?_flatten_map_pair, List.head?_eq_some_head hne] at hy
    obtain rfl : rdart1 (l.getLast hne) = x := by simpa using hx
    obtain rfl : rdart0 (l.head hne) = y := by simpa using hy
    exact mrlink_rdart1_rdart0
      (hclose _ (getLast_mem_getLast? hne) _ (head_mem_head? hne))
theorem refineRing_simple (m : Matte) : ((refineRing m.ring).map end0g).Nodup := by
  have hsplit : (refineRing m.ring).map end0g
      = (m.ring.map fun d => [end0g (rdart0 d), end0g (rdart1 d)]).flatten := by
    simp [refineRing, List.map_flatten, List.map_map, Function.comp_def]
  rw [hsplit]
  refine ((perm_flatten_map_pair (fun d => end0g (rdart0 d))
    (fun d => end0g (rdart1 d)) m.ring).nodup_iff).mpr ?_
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · have hmap : (m.ring.map fun d => end0g (rdart0 d))
        = (m.ring.map end0g).map fun v => v + v := by
      rw [List.map_map]
      exact List.map_congr_left fun d _ => end0g_rdart0_double d
    rw [hmap]
    refine List.Nodup.map ?_ m.ring_simple
    intro v w hvw
    obtain ⟨a, b⟩ := v
    obtain ⟨a', b'⟩ := w
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at hvw ⊢
    omega
  · refine List.Nodup.map_on ?_ m.ring_nodup
    intro d hd d' hd' hEq
    rw [end0g_rdart1, end0g_rdart1] at hEq
    rcases eq_or_eq_gedge_of_mid hEq with h | h
    · exact h.symm
    · exact absurd (h ▸ hd') (m.gedge_notMem_ring hd)
  · intro v hv w hw hvw
    obtain ⟨d, -, hd⟩ := List.mem_map.mp hv
    obtain ⟨d', -, hd'⟩ := List.mem_map.mp hw
    refine add_oddg_ne_add_ccw_oddg d d' ?_
    rw [← end0g_rdart0, ← end0g_rdart1, hd, hd', hvw]
theorem halfg_halfg_gedge_of_refine {q d : GPoint}
    (hc : oddg q = oddg d) (hp : halfg q = d ∨ halfg q = gface d) :
    halfg (halfg (gedge q)) = halfg (gedge d) := by
  have h1 : oddg (halfg q) = oddg d ∨ oddg (halfg q) = ccw (oddg d) := by
    rcases hp with hp | hp
    · exact Or.inl (by rw [hp])
    · exact Or.inr (by rw [hp, oddg_gface])
  have h2 : halfg (halfg q) = halfg d := by
    rcases hp with hp | hp
    · rw [hp]
    · rw [hp, halfg_gface]
  have h3 : IsOddg (oddg (halfg q)) := oddgP (halfg q)
  have key : halfg (oddg (halfg q) - arcg (ccw (oddg q))) = -arcg (ccw (oddg d)) := by
    rw [hc]
    exact halfg_sub_arcg_ccw_mem (oddgP d) h3 h1
  rw [halfg_halfg_gedge, key, h2, halfg_gedge]
  abel
theorem refineRing_def (m : Matte) (q : GPoint) :
    q ∈ refineRing m.ring ↔ q ∈ gborder (refineDisk m.disk) := by
  simp only [gborder, Set.mem_ofPred_eq, mem_refineDisk, mem_refineRing]
  constructor
  · rintro ⟨d, hd, hc, hp⟩
    obtain ⟨hd1, hd2⟩ := (m.mem_ring d).mp hd
    refine ⟨?_, ?_⟩
    · rcases hp with hp | hp
      · rw [hp]; exact hd1
      · rw [hp, halfg_gface]; exact hd1
    · rw [halfg_halfg_gedge_of_refine hc hp]; exact hd2
  · rintro ⟨h1, h2⟩
    have hne : halfg (halfg (gedge q)) ≠ halfg (halfg q) := fun hh => h2 (hh ▸ h1)
    have hcond : oddg (halfg q) = oddg q ∨ oddg (halfg q) = ccw (oddg q) := by
      by_contra hcon
      exact hne (by
        rw [halfg_halfg_gedge,
          halfg_sub_arcg_ccw_notMem (oddgP q) (oddgP (halfg q)) hcon, add_zero])
    have hval : halfg (halfg (gedge q))
        = halfg (halfg q) - arcg (ccw (oddg q)) := by
      rw [halfg_halfg_gedge,
        halfg_sub_arcg_ccw_mem (oddgP q) (oddgP (halfg q)) hcond]
      abel
    refine ⟨halfg (halfg q) + halfg (halfg q) + oddg q, ?_, ?_, ?_⟩
    · rw [m.mem_ring]
      refine ⟨?_, ?_⟩
      · rw [halfg_eq (oddgP q)]; exact h1
      · rw [halfg_gedge, halfg_eq (oddgP q), oddg_eq (oddgP q), ← hval]; exact h2
    · rw [oddg_eq (oddgP q)]
    · have hk : halfg q = halfg (halfg q) + halfg (halfg q) + oddg (halfg q) :=
        (halfgK (halfg q)).symm
      rcases hcond with hcond | hcond
      · exact Or.inl (hk.trans (by rw [hcond]))
      · refine Or.inr (hk.trans ?_)
        rw [gface_eq, halfg_eq (oddgP q), oddg_eq (oddgP q), hcond]
def refineMatte (m : Matte) : Matte where
  disk := refineDisk m.disk
  ring := refineRing m.ring
  disk_nonempty := by
    obtain ⟨p, hp⟩ := m.disk_nonempty
    exact ⟨p + p, by rw [mem_refineDisk, halfg_double]; exact hp⟩
  ring_cycle := refineRing_cycle m.ring_cycle
  ring_simple := refineRing_simple m
  mem_ring := refineRing_def m
@[simp] theorem mem_refineMatte {m : Matte} {q : GPoint} :
    q ∈ (refineMatte m).disk ↔ halfg q ∈ m.disk := mem_refineDisk
theorem refineMatte_coarseIn (m : Matte) (r : Set GPoint) : CoarseIn r (refineMatte m) := by
  intro p _ q hq
  rw [mem_refineMatte, mem_refineMatte, hq]
def ehex (d : GPoint) : GRect := gchopRect (gtouch (halfg d)) d
def equad (d : GPoint) : GRect := gchopRect (ehex d) (gface d)
theorem mem_ehex (d p : GPoint) :
    p ∈ (ehex d).toRegion ↔ p ∈ (gtouch (halfg d)).toRegion ∧ p ∈ gchop d :=
  mem_gchopRect _ _ _
theorem mem_equad (d p : GPoint) :
    p ∈ (equad d).toRegion ↔
      p ∈ (gtouch (halfg d)).toRegion ∧ p ∈ gchop d ∧ p ∈ gchop (gface d) := by
  rw [equad, mem_gchopRect, mem_ehex, and_assoc]
theorem mem_gtouch_self (p : GPoint) : p ∈ (gtouch p).toRegion := by
  simp only [gtouch, GRect.mem_toRegion]
  omega
theorem halfg_mem_ehex (d : GPoint) : halfg d ∈ (ehex d).toRegion :=
  (mem_ehex d _).mpr ⟨mem_gtouch_self _, gchop_halfg d⟩
theorem halfg_mem_equad (d : GPoint) : halfg d ∈ (equad d).toRegion :=
  (mem_equad d _).mpr ⟨mem_gtouch_self _, gchop_halfg d, by
    have h := gchop_halfg (gface d); rwa [halfg_gface] at h⟩
theorem equad_subset_ehex (d : GPoint) : (equad d).toRegion ⊆ (ehex d).toRegion :=
  gchopRect_subset _ _
theorem equad_subset_ehex_gface (d : GPoint) :
    (equad d).toRegion ⊆ (ehex (gface d)).toRegion := by
  intro p hp
  rw [mem_equad] at hp
  rw [mem_ehex, halfg_gface]
  exact ⟨hp.1, hp.2.2⟩
theorem sub_end0g_mem_equad_gface {d e : GPoint} (he : IsOddg e) :
    end0g d - e ∈ (equad (gface d)).toRegion := by
  rw [mem_equad]
  obtain ⟨s, t⟩ := e
  rcases he with ⟨hs | hs, ht | ht⟩ <;> rcases oddgP d with ⟨hx | hx, hy | hy⟩ <;>
    subst hs <;> subst ht <;>
    simp [gtouch, gchop, end0g, halfg_gface, oddg_gface, ccw, hx, hy] <;> omega
theorem end0g_mem_equad_gface (d : GPoint) : end0g d ∈ (equad (gface d)).toRegion := by
  have h := sub_end0g_mem_equad_gface (d := d) (e := 0) ⟨Or.inl rfl, Or.inl rfl⟩
  rwa [sub_zero] at h
theorem end0g_notMem_disk {m : Matte} {d : GPoint}
    (h : ∀ p ∈ m.disk, p ∉ (equad (gface d)).toRegion) : end0g d ∉ m.disk :=
  fun hd => h _ hd (end0g_mem_equad_gface d)
theorem end0g_notMem_map_end0g {m : Matte} {d : GPoint}
    (h : ∀ p ∈ m.disk, p ∉ (equad (gface d)).toRegion) :
    end0g d ∉ m.ring.map end0g := by
  intro hmem
  obtain ⟨d₁, hd₁, hE⟩ := List.mem_map.mp hmem
  have hh : halfg d₁ = end0g d - oddg d₁ := by
    rw [← hE, end0g]; abel
  exact h (halfg d₁) ((m.mem_ring d₁).mp hd₁).1
    (hh ▸ sub_end0g_mem_equad_gface (oddgP d₁))
theorem halfg_gedge_gface_mem_ehex (d : GPoint) :
    halfg (gedge (gface d)) ∈ (ehex d).toRegion := by
  rw [mem_ehex]
  rcases oddgP d with ⟨hx | hx, hy | hy⟩ <;>
    simp [halfg_gedge, halfg_gface, oddg_gface, gtouch, gchop, arcg, ccw, hx, hy] <;> omega
theorem halfg_gedge_gface2_mem_ehex (d : GPoint) :
    halfg (gedge (gface (gface d))) ∈ (ehex d).toRegion := by
  rw [mem_ehex]
  rcases oddgP d with ⟨hx | hx, hy | hy⟩ <;>
    simp [halfg_gedge, halfg_gface, oddg_gface, gtouch, gchop, arcg, ccw, hx, hy] <;> omega
theorem halfg_gedge_gface3_mem_ehex (d : GPoint) :
    halfg (gedge (gface (gface (gface d)))) ∈ (ehex d).toRegion := by
  rw [mem_ehex]
  rcases oddgP d with ⟨hx | hx, hy | hy⟩ <;>
    simp [halfg_gedge, halfg_gface, oddg_gface, gtouch, gchop, arcg, ccw, hx, hy] <;> omega
theorem Matte.end0g_inj (m : Matte) {x y : GPoint} (hx : x ∈ m.ring) (hy : y ∈ m.ring)
    (h : end0g x = end0g y) : x = y :=
  List.inj_on_of_nodup_map m.ring_simple hx hy h
def extDisk (m : Matte) (d : GPoint) : Finset GPoint := insert (halfg d) m.disk
@[simp] theorem mem_extDisk {m : Matte} {d p : GPoint} :
    p ∈ extDisk m d ↔ p = halfg d ∨ p ∈ m.disk := Finset.mem_insert
theorem flatten_map_replace {α : Type*} [DecidableEq α] {A B : List α} {x : α} {u : List α}
    (hA : x ∉ A) (hB : x ∉ B) :
    ((A ++ x :: B).map fun y => if y = x then u else [y]).flatten = A ++ u ++ B := by
  have hA' : ∀ y ∈ A, (if y = x then u else [y]) = [y] := fun y hy => by
    have hne : y ≠ x := fun hyx => hA (hyx ▸ hy)
    simp [hne]
  have hB' : ∀ y ∈ B, (if y = x then u else [y]) = [y] := fun y hy => by
    have hne : y ≠ x := fun hyx => hB (hyx ▸ hy)
    simp [hne]
  rw [List.map_append, List.flatten_append, List.map_cons, List.flatten_cons,
    flatten_map_eq_self hA', flatten_map_eq_self hB']
  simp
structure Ext1Hex (m : Matte) (d : GPoint) : Prop where
  mem_disk : halfg (gedge d) ∈ m.disk
  free : ∀ p ∈ m.disk, p ∉ (ehex d).toRegion
namespace Ext1Hex
theorem halfg_notMem {m : Matte} {d : GPoint} (h : Ext1Hex m d) : halfg d ∉ m.disk :=
  fun hd => h.free _ hd (halfg_mem_ehex d)
theorem gedge_mem_ring {m : Matte} {d : GPoint} (h : Ext1Hex m d) : gedge d ∈ m.ring :=
  (m.mem_ring _).mpr ⟨h.mem_disk, by rw [gedge2]; exact h.halfg_notMem⟩
theorem gedge_gface_notMem {m : Matte} {d : GPoint} (h : Ext1Hex m d) :
    halfg (gedge (gface d)) ∉ m.disk :=
  fun hp => h.free _ hp (halfg_gedge_gface_mem_ehex d)
theorem gedge_gface2_notMem {m : Matte} {d : GPoint} (h : Ext1Hex m d) :
    halfg (gedge (gface (gface d))) ∉ m.disk :=
  fun hp => h.free _ hp (halfg_gedge_gface2_mem_ehex d)
theorem gedge_gface3_notMem {m : Matte} {d : GPoint} (h : Ext1Hex m d) :
    halfg (gedge (gface (gface (gface d)))) ∉ m.disk :=
  fun hp => h.free _ hp (halfg_gedge_gface3_mem_ehex d)
theorem free_equad {m : Matte} {d : GPoint} (h : Ext1Hex m d) :
    ∀ p ∈ m.disk, p ∉ (equad d).toRegion :=
  fun p hp hq => h.free p hp (equad_subset_ehex d hq)
theorem free_equad_gface3 {m : Matte} {d : GPoint} (h : Ext1Hex m d) :
    ∀ p ∈ m.disk, p ∉ (equad (gface (gface (gface d)))).toRegion := by
  intro p hp hq
  have hsub := equad_subset_ehex_gface (gface (gface (gface d))) hq
  rw [gface4] at hsub
  exact h.free p hp hsub
end Ext1Hex
theorem end0g_gface_eq (d : GPoint) : end0g (gface d) = halfg d + ccw (oddg d) := by
  rw [end0g, halfg_gface, oddg_gface]
theorem end0g_gface2_eq (d : GPoint) :
    end0g (gface (gface d)) = halfg d + ccw (ccw (oddg d)) := by
  rw [end0g, halfg_gface, halfg_gface, oddg_gface, oddg_gface]
theorem end0g_gface3_eq (d : GPoint) :
    end0g (gface (gface (gface d))) = halfg d + ccw (ccw (ccw (oddg d))) := by
  rw [end0g, halfg_gface, halfg_gface, halfg_gface, oddg_gface, oddg_gface, oddg_gface]
theorem end0g_gface_ne_gface2 (d : GPoint) :
    end0g (gface d) ≠ end0g (gface (gface d)) := by
  rw [end0g_gface_eq, end0g_gface2_eq]
  exact fun hc => ccw_ne_self (isOddg_ccw (oddgP d)) (add_left_cancel hc).symm
theorem end0g_gface_ne_gface3 (d : GPoint) :
    end0g (gface d) ≠ end0g (gface (gface (gface d))) := by
  rw [end0g_gface_eq, end0g_gface3_eq]
  exact fun hc => ccw2_ne_self (isOddg_ccw (oddgP d)) (add_left_cancel hc).symm
theorem end0g_gface2_ne_gface3 (d : GPoint) :
    end0g (gface (gface d)) ≠ end0g (gface (gface (gface d))) := by
  rw [end0g_gface2_eq, end0g_gface3_eq]
  exact fun hc =>
    ccw_ne_self (isOddg_ccw (isOddg_ccw (oddgP d))) (add_left_cancel hc).symm
theorem end1g_gface3 (d : GPoint) : end1g (gface (gface (gface d))) = end0g d := by
  rw [← end0g_gface, gface4]
def ext1Ring (m : Matte) (d : GPoint) : List GPoint :=
  (m.ring.map fun x =>
    if x = gedge d then [gface d, gface (gface d), gface (gface (gface d))]
    else [x]).flatten
theorem mem_ext1Ring {m : Matte} {d : GPoint} (hd : gedge d ∈ m.ring) (q : GPoint) :
    q ∈ ext1Ring m d ↔
      (q = gface d ∨ q = gface (gface d) ∨ q = gface (gface (gface d)))
        ∨ (q ∈ m.ring ∧ q ≠ gedge d) := by
  rw [ext1Ring, mem_flatten_map]
  constructor
  · rintro ⟨x, hx, hq⟩
    split_ifs at hq with hxe
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      exact Or.inl hq
    · simp only [List.mem_singleton] at hq
      subst hq
      exact Or.inr ⟨hx, hxe⟩
  · rintro (hq | ⟨hq, hne⟩)
    · exact ⟨gedge d, hd, by simpa using hq⟩
    · exact ⟨q, hq, by simp [hne]⟩
theorem ext1Ring_eq {m : Matte} {d : GPoint} {A B : List GPoint}
    (hA : m.ring = A ++ gedge d :: B) :
    ext1Ring m d = A ++ [gface d, gface (gface d), gface (gface (gface d))] ++ B := by
  have hnd : (A ++ gedge d :: B).Nodup := hA ▸ m.ring_nodup
  rw [List.nodup_append] at hnd
  obtain ⟨-, hnd2, hdisj⟩ := hnd
  have hA' : gedge d ∉ A := fun hmem => hdisj _ hmem _ List.mem_cons_self rfl
  have hB' : gedge d ∉ B := (List.nodup_cons.mp hnd2).1
  rw [ext1Ring, hA, flatten_map_replace hA' hB']
theorem ext1Ring_cycle {m : Matte} {d : GPoint} (h : Ext1Hex m d) :
    IsRingCycle MRLink (ext1Ring m d) := by
  obtain ⟨A, B, hA⟩ := List.append_of_mem h.gedge_mem_ring
  have hrot : (ext1Ring m d).rotate A.length
      = [gface d, gface (gface d), gface (gface (gface d))] ++ (B ++ A) := by
    rw [ext1Ring_eq hA, List.append_assoc, List.rotate_append_length_eq, List.append_assoc]
  have hrot' : m.ring.rotate A.length = [gedge d] ++ (B ++ A) := by
    rw [hA, List.rotate_append_length_eq]
    rfl
  rw [← isRingCycle_rotate_iff (n := A.length), hrot]
  refine isRingCycle_surgery (s := [gedge d]) (by simp) (by simp) ?_ ?_ ?_
    (hrot' ▸ m.ring_cycle.rotate A.length)
  · exact List.IsChain.cons_cons (end0g_gface (gface d)).symm
      (List.IsChain.cons_cons (end0g_gface (gface (gface d))).symm
        (List.isChain_singleton _))
  · intro x hx
    have hx' : end1g x = end0g (gedge d) := hx
    change end1g x = end0g (gface d)
    rw [hx', end0g_gedge, end0g_gface]
  · intro y hy
    have hy' : end1g (gedge d) = end0g y := hy
    exact (end1g_gface3 d).trans ((end1g_gedge d).symm.trans hy')
theorem ext1Ring_simple {m : Matte} {d : GPoint} (h : Ext1Hex m d) :
    ((ext1Ring m d).map end0g).Nodup := by
  obtain ⟨A, B, hA⟩ := List.append_of_mem h.gedge_mem_ring
  have hrot : (ext1Ring m d).rotate A.length
      = [gface d, gface (gface d), gface (gface (gface d))] ++ (B ++ A) := by
    rw [ext1Ring_eq hA, List.append_assoc, List.rotate_append_length_eq, List.append_assoc]
  have hrot' : m.ring.rotate A.length = gedge d :: (B ++ A) := by
    rw [hA, List.rotate_append_length_eq]
    rfl
  have hsub : ∀ x ∈ B ++ A, x ∈ m.ring := by
    intro x hx
    rw [← List.mem_rotate (n := A.length), hrot']
    exact List.mem_cons_of_mem _ hx
  have hmsimple : (end0g (gedge d) :: (B ++ A).map end0g).Nodup := by
    have hs := m.ring_simple
    rw [← List.nodup_rotate (n := A.length), ← List.map_rotate, hrot'] at hs
    exact hs
  rw [List.nodup_cons] at hmsimple
  obtain ⟨hnotmem, htnodup⟩ := hmsimple
  refine (List.nodup_rotate (n := A.length)).mp ?_
  rw [← List.map_rotate, hrot, List.map_append, List.nodup_append]
  refine ⟨?_, htnodup, ?_⟩
  · simp [end0g_gface_ne_gface2 d, end0g_gface_ne_gface3 d, end0g_gface2_ne_gface3 d]
  · intro v hv w hw hvw
    have hw' : w ∈ m.ring.map end0g := by
      obtain ⟨x, hx, hxw⟩ := List.mem_map.mp hw
      exact List.mem_map.mpr ⟨x, hsub x hx, hxw⟩
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hv
    rcases hv with rfl | rfl | rfl
    · refine hnotmem ?_
      have heq : end0g (gedge d) = end0g (gface d) := by rw [end0g_gedge, end0g_gface]
      rw [heq, hvw]
      exact hw
    · refine end0g_notMem_map_end0g h.free_equad_gface3 ?_
      rw [hvw]
      exact hw'
    · have hfree : ∀ p ∈ m.disk,
          p ∉ (equad (gface (gface (gface (gface d))))).toRegion := by
        rw [gface4]
        exact h.free_equad
      refine end0g_notMem_map_end0g hfree ?_
      rw [hvw]
      exact hw'
theorem ext1Ring_def {m : Matte} {d : GPoint} (h : Ext1Hex m d) (q : GPoint) :
    q ∈ ext1Ring m d ↔ q ∈ gborder (extDisk m d) := by
  rw [mem_ext1Ring h.gedge_mem_ring, gborder, Set.mem_ofPred_eq, mem_extDisk, mem_extDisk]
  constructor
  · rintro (hq | ⟨hq, hne⟩)
    · have hhq : halfg q = halfg d := by
        rcases hq with rfl | rfl | rfl
        · rw [halfg_gface]
        · rw [halfg_gface, halfg_gface]
        · rw [halfg_gface, halfg_gface, halfg_gface]
      refine ⟨Or.inl hhq, ?_⟩
      rintro (he | he)
      · exact halfg_gedge_ne q (he.trans hhq.symm)
      · rcases hq with rfl | rfl | rfl
        · exact h.gedge_gface_notMem he
        · exact h.gedge_gface2_notMem he
        · exact h.gedge_gface3_notMem he
    · obtain ⟨h1, h2⟩ := (m.mem_ring q).mp hq
      refine ⟨Or.inr h1, ?_⟩
      rintro (he | he)
      · obtain ⟨i, hi, hgi⟩ := exists_iter_gface (d₁ := d) (d₂ := gedge q) he.symm
        have hqe : q = gedge (gface^[i] d) := by rw [hgi, gedge2]
        match i, hi with
        | 0, _ =>
          rw [Function.iterate_zero_apply] at hqe
          exact hne hqe
        | 1, _ =>
          rw [show gface^[1] d = gface d by simp] at hqe
          exact h.gedge_gface_notMem (hqe ▸ h1)
        | 2, _ =>
          rw [show gface^[2] d = gface (gface d) by
            simp [Function.iterate_succ_apply]] at hqe
          exact h.gedge_gface2_notMem (hqe ▸ h1)
        | 3, _ =>
          rw [show gface^[3] d = gface (gface (gface d)) by
            simp [Function.iterate_succ_apply]] at hqe
          exact h.gedge_gface3_notMem (hqe ▸ h1)
      · exact h2 he
  · rintro ⟨h1, h2⟩
    rw [not_or] at h2
    obtain ⟨h2a, h2b⟩ := h2
    rcases h1 with h1 | h1
    · obtain ⟨i, hi, hgi⟩ := exists_iter_gface (d₁ := d) (d₂ := q) h1.symm
      match i, hi with
      | 0, _ =>
        rw [Function.iterate_zero_apply] at hgi
        exact absurd (hgi ▸ h.mem_disk) h2b
      | 1, _ =>
        rw [show gface^[1] d = gface d by simp] at hgi
        exact Or.inl (Or.inl hgi.symm)
      | 2, _ =>
        rw [show gface^[2] d = gface (gface d) by simp [Function.iterate_succ_apply]] at hgi
        exact Or.inl (Or.inr (Or.inl hgi.symm))
      | 3, _ =>
        rw [show gface^[3] d = gface (gface (gface d)) by
          simp [Function.iterate_succ_apply]] at hgi
        exact Or.inl (Or.inr (Or.inr hgi.symm))
    · refine Or.inr ⟨(m.mem_ring q).mpr ⟨h1, h2b⟩, ?_⟩
      rintro rfl
      exact h2a (by rw [gedge2])
def ext1Matte {m : Matte} {d : GPoint} (h : Ext1Hex m d) : Matte where
  disk := extDisk m d
  ring := ext1Ring m d
  disk_nonempty := ⟨halfg d, Finset.mem_insert_self _ _⟩
  ring_cycle := ext1Ring_cycle h
  ring_simple := ext1Ring_simple h
  mem_ring := ext1Ring_def h
@[simp] theorem disk_ext1Matte {m : Matte} {d : GPoint} (h : Ext1Hex m d) :
    (ext1Matte h).disk = insert (halfg d) m.disk := rfl
@[simp] theorem ring_ext1Matte {m : Matte} {d : GPoint} (h : Ext1Hex m d) :
    (ext1Matte h).ring = ext1Ring m d := rfl
theorem halfg_gedge_gface2_mem_equad (d : GPoint) :
    halfg (gedge (gface (gface d))) ∈ (equad d).toRegion := by
  rw [mem_equad]
  rcases oddgP d with ⟨hx | hx, hy | hy⟩ <;>
    simp [halfg_gedge, halfg_gface, oddg_gface, gtouch, gchop, arcg, ccw, hx, hy] <;> omega
theorem halfg_gedge_gface3_mem_equad (d : GPoint) :
    halfg (gedge (gface (gface (gface d)))) ∈ (equad d).toRegion := by
  rw [mem_equad]
  rcases oddgP d with ⟨hx | hx, hy | hy⟩ <;>
    simp [halfg_gedge, halfg_gface, oddg_gface, gtouch, gchop, arcg, ccw, hx, hy] <;> omega
theorem gedge_gface_ne_gedge (d : GPoint) : gedge (gface d) ≠ gedge d := by
  intro hc
  have hd : gface d = d := by
    have := congrArg gedge hc
    rwa [gedge2, gedge2] at this
  exact ccw_ne_self (oddgP d) (by rw [← oddg_gface, hd])
theorem flatten_map_rotate {α β : Type*} (F : α → List β) (A C : List α) :
    (((A ++ C).rotate A.length).map F).flatten
      = (((A ++ C).map F).flatten).rotate ((A.map F).flatten).length := by
  rw [List.rotate_append_length_eq, List.map_append, List.flatten_append, List.map_append,
    List.flatten_append, List.rotate_append_length_eq]
theorem exists_cons_cons_of_ring {m : Matte} {x y : GPoint} {u : List GPoint}
    (hR : IsRingCycle MRLink (x :: u)) (hsub : ∀ z ∈ x :: u, z ∈ m.ring)
    (hx : x ∈ m.ring) (hy : y ∈ m.ring) (hxy : x ≠ y)
    (hlink : end1g x = end0g y) : ∃ t, u = y :: t := by
  rw [isRingCycle_iff] at hR
  cases u with
  | nil =>
    exact absurd (m.end0g_inj hy hx (by
      have hcl := hR.2 x (by simp) x (by simp)
      have hcl' : end1g x = end0g x := hcl
      rw [← hlink, hcl'])) (Ne.symm hxy)
  | cons d₁ t =>
    refine ⟨t, ?_⟩
    have hd₁ : MRLink x d₁ := hR.1.rel_head? (by simp)
    have hd₁' : end1g x = end0g d₁ := hd₁
    have : y = d₁ := m.end0g_inj hy (hsub d₁ (by simp)) (by rw [← hlink, hd₁'])
    rw [this]
theorem exists_rotate_ext2 {m : Matte} {d : GPoint}
    (h1 : gedge d ∈ m.ring) (h2 : gedge (gface d) ∈ m.ring) :
    ∃ (A C t : List GPoint), m.ring = A ++ C ∧
      C ++ A = gedge (gface d) :: gedge d :: t := by
  obtain ⟨A, t₀, hA⟩ := List.append_of_mem h2
  have hrot : m.ring.rotate A.length = gedge (gface d) :: (t₀ ++ A) := by
    rw [hA, List.rotate_append_length_eq]
    rfl
  have hcyc : IsRingCycle MRLink (gedge (gface d) :: (t₀ ++ A)) :=
    hrot ▸ m.ring_cycle.rotate A.length
  have hsub : ∀ z ∈ gedge (gface d) :: (t₀ ++ A), z ∈ m.ring := by
    intro z hz
    rw [← hrot] at hz
    exact List.mem_rotate.mp hz
  have hlink : end1g (gedge (gface d)) = end0g (gedge d) := by
    rw [end1g_gedge, end0g_gedge, end0g_gface]
  obtain ⟨t, ht⟩ :=
    exists_cons_cons_of_ring hcyc hsub h2 h1 (gedge_gface_ne_gedge d) hlink
  exact ⟨A, gedge (gface d) :: t₀, t, hA, by rw [List.cons_append, ht]⟩
structure Ext2Quad (m : Matte) (d : GPoint) : Prop where
  mem_disk : halfg (gedge d) ∈ m.disk
  mem_disk_gface : halfg (gedge (gface d)) ∈ m.disk
  free : ∀ p ∈ m.disk, p ∉ (equad d).toRegion
namespace Ext2Quad
theorem halfg_notMem {m : Matte} {d : GPoint} (h : Ext2Quad m d) : halfg d ∉ m.disk :=
  fun hd => h.free _ hd (halfg_mem_equad d)
theorem gedge_mem_ring {m : Matte} {d : GPoint} (h : Ext2Quad m d) : gedge d ∈ m.ring :=
  (m.mem_ring _).mpr ⟨h.mem_disk, by rw [gedge2]; exact h.halfg_notMem⟩
theorem gedge_gface_mem_ring {m : Matte} {d : GPoint} (h : Ext2Quad m d) :
    gedge (gface d) ∈ m.ring :=
  (m.mem_ring _).mpr ⟨h.mem_disk_gface, by
    rw [gedge2, halfg_gface]; exact h.halfg_notMem⟩
theorem gedge_gface2_notMem {m : Matte} {d : GPoint} (h : Ext2Quad m d) :
    halfg (gedge (gface (gface d))) ∉ m.disk :=
  fun hp => h.free _ hp (halfg_gedge_gface2_mem_equad d)
theorem gedge_gface3_notMem {m : Matte} {d : GPoint} (h : Ext2Quad m d) :
    halfg (gedge (gface (gface (gface d)))) ∉ m.disk :=
  fun hp => h.free _ hp (halfg_gedge_gface3_mem_equad d)
end Ext2Quad
def ext2Darts (d x : GPoint) : List GPoint :=
  if x = gedge (gface d) then [gface (gface d), gface (gface (gface d))]
  else if x = gedge d then [] else [x]
def ext2Ring (m : Matte) (d : GPoint) : List GPoint :=
  (m.ring.map (ext2Darts d)).flatten
theorem mem_ext2Ring {m : Matte} {d : GPoint} (h2 : gedge (gface d) ∈ m.ring)
    (q : GPoint) :
    q ∈ ext2Ring m d ↔
      (q = gface (gface d) ∨ q = gface (gface (gface d)))
        ∨ (q ∈ m.ring ∧ q ≠ gedge (gface d) ∧ q ≠ gedge d) := by
  rw [ext2Ring, mem_flatten_map]
  constructor
  · rintro ⟨x, hx, hq⟩
    rw [ext2Darts] at hq
    split_ifs at hq with hx1 hx2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      exact Or.inl hq
    · simp at hq
    · simp only [List.mem_singleton] at hq
      subst hq
      exact Or.inr ⟨hx, hx1, hx2⟩
  · rintro (hq | ⟨hq, hn1, hn2⟩)
    · exact ⟨gedge (gface d), h2, by rw [ext2Darts]; simpa using hq⟩
    · exact ⟨q, hq, by rw [ext2Darts]; simp [hn1, hn2]⟩
theorem ext2Ring_rotate {m : Matte} {d : GPoint} {A C t : List GPoint}
    (hAC : m.ring = A ++ C) (hCA : C ++ A = gedge (gface d) :: gedge d :: t) :
    (ext2Ring m d).rotate ((A.map (ext2Darts d)).flatten).length
      = [gface (gface d), gface (gface (gface d))] ++ t := by
  have hnd : (C ++ A).Nodup :=
    (List.perm_append_comm (l₁ := A) (l₂ := C)).nodup (hAC ▸ m.ring_nodup)
  rw [hCA, List.nodup_cons, List.nodup_cons] at hnd
  have ht : ∀ z ∈ t, ext2Darts d z = [z] := by
    intro z hz
    have hz1 : z ≠ gedge (gface d) := fun hc =>
      hnd.1 (by rw [hc] at hz; exact List.mem_cons_of_mem _ hz)
    have hz2 : z ≠ gedge d := fun hc => hnd.2.1 (by rw [hc] at hz; exact hz)
    rw [ext2Darts]
    simp [hz1, hz2]
  have hflat : ((gedge (gface d) :: gedge d :: t).map (ext2Darts d)).flatten
      = [gface (gface d), gface (gface (gface d))] ++ t := by
    rw [List.map_cons, List.flatten_cons, List.map_cons, List.flatten_cons,
      flatten_map_eq_self ht]
    rw [ext2Darts, ext2Darts]
    simp [(gedge_gface_ne_gedge d).symm]
  rw [ext2Ring, hAC, ← flatten_map_rotate, List.rotate_append_length_eq, hCA, hflat]
section Ext2
theorem ext2Ring_cycle {m : Matte} {d : GPoint} (h : Ext2Quad m d) :
    IsRingCycle MRLink (ext2Ring m d) := by
  obtain ⟨A, C, t, hAC, hCA⟩ :=
    exists_rotate_ext2 h.gedge_mem_ring h.gedge_gface_mem_ring
  have hrot := ext2Ring_rotate hAC hCA
  have hmrot : m.ring.rotate A.length = [gedge (gface d), gedge d] ++ t := by
    rw [hAC, List.rotate_append_length_eq, hCA]
    rfl
  rw [← isRingCycle_rotate_iff (n := ((A.map (ext2Darts d)).flatten).length), hrot]
  refine isRingCycle_surgery (s := [gedge (gface d), gedge d]) (by simp) (by simp) ?_ ?_ ?_
    (hmrot ▸ m.ring_cycle.rotate A.length)
  · exact List.IsChain.cons_cons (end0g_gface (gface (gface d))).symm
      (List.isChain_singleton _)
  · intro x hx
    have hx' : end1g x = end0g (gedge (gface d)) := hx
    change end1g x = end0g (gface (gface d))
    rw [hx', end0g_gedge, end0g_gface]
  · intro y hy
    have hy' : end1g (gedge d) = end0g y := hy
    exact (end1g_gface3 d).trans ((end1g_gedge d).symm.trans hy')
theorem ext2Ring_simple {m : Matte} {d : GPoint} (h : Ext2Quad m d) :
    ((ext2Ring m d).map end0g).Nodup := by
  obtain ⟨A, C, t, hAC, hCA⟩ :=
    exists_rotate_ext2 h.gedge_mem_ring h.gedge_gface_mem_ring
  have hrot := ext2Ring_rotate hAC hCA
  have hmrot : m.ring.rotate A.length = gedge (gface d) :: gedge d :: t := by
    rw [hAC, List.rotate_append_length_eq, hCA]
  have hsub : ∀ x ∈ t, x ∈ m.ring := by
    intro x hx
    rw [← List.mem_rotate (n := A.length), hmrot]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  have hmsimple : ((gedge (gface d) :: gedge d :: t).map end0g).Nodup := by
    have hs := m.ring_simple
    rw [← List.nodup_rotate (n := A.length), ← List.map_rotate, hmrot] at hs
    exact hs
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hmsimple
  obtain ⟨⟨-, hne1⟩, -, htnodup⟩ := hmsimple
  refine (List.nodup_rotate (n := ((A.map (ext2Darts d)).flatten).length)).mp ?_
  rw [← List.map_rotate, hrot, List.map_append, List.nodup_append]
  refine ⟨by simp [end0g_gface2_ne_gface3 d], htnodup, ?_⟩
  intro v hv w hw hvw
  have hw' : w ∈ m.ring.map end0g := by
    obtain ⟨x, hx, hxw⟩ := List.mem_map.mp hw
    exact List.mem_map.mpr ⟨x, hsub x hx, hxw⟩
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hv
  rcases hv with rfl | rfl
  · refine hne1 ?_
    have heq : end0g (gedge (gface d)) = end0g (gface (gface d)) := by
      rw [end0g_gedge, end0g_gface]
    rw [heq, hvw]
    exact hw
  · have hfree : ∀ p ∈ m.disk, p ∉ (equad (gface (gface (gface (gface d))))).toRegion := by
      rw [gface4]
      exact h.free
    refine end0g_notMem_map_end0g hfree ?_
    rw [hvw]
    exact hw'
theorem ext2Ring_def {m : Matte} {d : GPoint} (h : Ext2Quad m d) (q : GPoint) :
    q ∈ ext2Ring m d ↔ q ∈ gborder (extDisk m d) := by
  rw [mem_ext2Ring h.gedge_gface_mem_ring, gborder, Set.mem_ofPred_eq,
    mem_extDisk, mem_extDisk]
  constructor
  · rintro (hq | ⟨hq, hn1, hn2⟩)
    · have hhq : halfg q = halfg d := by
        rcases hq with rfl | rfl
        · rw [halfg_gface, halfg_gface]
        · rw [halfg_gface, halfg_gface, halfg_gface]
      refine ⟨Or.inl hhq, ?_⟩
      rintro (he | he)
      · exact halfg_gedge_ne q (he.trans hhq.symm)
      · rcases hq with rfl | rfl
        · exact h.gedge_gface2_notMem he
        · exact h.gedge_gface3_notMem he
    · obtain ⟨h1, h2⟩ := (m.mem_ring q).mp hq
      refine ⟨Or.inr h1, ?_⟩
      rintro (he | he)
      · obtain ⟨i, hi, hgi⟩ := exists_iter_gface (d₁ := d) (d₂ := gedge q) he.symm
        have hqe : q = gedge (gface^[i] d) := by rw [hgi, gedge2]
        match i, hi with
        | 0, _ =>
          rw [Function.iterate_zero_apply] at hqe
          exact hn2 hqe
        | 1, _ =>
          rw [show gface^[1] d = gface d by simp] at hqe
          exact hn1 hqe
        | 2, _ =>
          rw [show gface^[2] d = gface (gface d) by
            simp [Function.iterate_succ_apply]] at hqe
          exact h.gedge_gface2_notMem (hqe ▸ h1)
        | 3, _ =>
          rw [show gface^[3] d = gface (gface (gface d)) by
            simp [Function.iterate_succ_apply]] at hqe
          exact h.gedge_gface3_notMem (hqe ▸ h1)
      · exact h2 he
  · rintro ⟨h1, h2⟩
    rw [not_or] at h2
    obtain ⟨h2a, h2b⟩ := h2
    rcases h1 with h1 | h1
    · obtain ⟨i, hi, hgi⟩ := exists_iter_gface (d₁ := d) (d₂ := q) h1.symm
      match i, hi with
      | 0, _ =>
        rw [Function.iterate_zero_apply] at hgi
        exact absurd (hgi ▸ h.mem_disk) h2b
      | 1, _ =>
        rw [show gface^[1] d = gface d by simp] at hgi
        exact absurd (hgi ▸ h.mem_disk_gface) h2b
      | 2, _ =>
        rw [show gface^[2] d = gface (gface d) by simp [Function.iterate_succ_apply]] at hgi
        exact Or.inl (Or.inl hgi.symm)
      | 3, _ =>
        rw [show gface^[3] d = gface (gface (gface d)) by
          simp [Function.iterate_succ_apply]] at hgi
        exact Or.inl (Or.inr hgi.symm)
    · refine Or.inr ⟨(m.mem_ring q).mpr ⟨h1, h2b⟩, ?_, ?_⟩
      · rintro rfl
        exact h2a (by rw [gedge2, halfg_gface])
      · rintro rfl
        exact h2a (by rw [gedge2])
def ext2Matte {m : Matte} {d : GPoint} (h : Ext2Quad m d) : Matte where
  disk := extDisk m d
  ring := ext2Ring m d
  disk_nonempty := ⟨halfg d, Finset.mem_insert_self _ _⟩
  ring_cycle := ext2Ring_cycle h
  ring_simple := ext2Ring_simple h
  mem_ring := ext2Ring_def h
@[simp] theorem disk_ext2Matte {m : Matte} {d : GPoint} (h : Ext2Quad m d) :
    (ext2Matte h).disk = insert (halfg d) m.disk := rfl
@[simp] theorem ring_ext2Matte {m : Matte} {d : GPoint} (h : Ext2Quad m d) :
    (ext2Matte h).ring = ext2Ring m d := rfl
end Ext2
inductive MatteExtension (m : Matte) : Matte → Prop
  | refl : MatteExtension m m
  | step {d : GPoint} {xm₀ xm : Matte} (h : MatteExtension m xm₀)
      (hd : gedge d ∈ xm₀.ring) (hxm : ∀ p, p ∈ xm.disk ↔ p ∈ extDisk xm₀ d) :
      MatteExtension m xm
theorem MatteExtension.subset {m xm : Matte} (h : MatteExtension m xm) :
    ∀ p ∈ m.disk, p ∈ xm.disk := by
  induction h with
  | refl => exact fun _ hp => hp
  | step _ _ hxm ih =>
    exact fun p hp => (hxm p).mpr (mem_extDisk.mpr (Or.inr (ih p hp)))
theorem MatteExtension.trans {m xm ym : Matte} (h : MatteExtension m xm)
    (h' : MatteExtension xm ym) : MatteExtension m ym := by
  induction h' with
  | refl => exact h
  | step _ hd hxm ih => exact MatteExtension.step ih hd hxm
theorem matteExtension_ext1Matte {m : Matte} {d : GPoint} (h : Ext1Hex m d) :
    MatteExtension m (ext1Matte h) :=
  MatteExtension.step MatteExtension.refl h.gedge_mem_ring fun _ => Iff.rfl
theorem matteExtension_ext2Matte {m : Matte} {d : GPoint} (h : Ext2Quad m d) :
    MatteExtension m (ext2Matte h) :=
  MatteExtension.step MatteExtension.refl h.gedge_mem_ring fun _ => Iff.rfl
def ExtendsIn (m : Matte) (r : Set GPoint) (p : GPoint) : Prop :=
  ∃ xm : Matte, MatteExtension m xm ∧ (∀ q ∈ xm.disk, q ∈ r ∨ q ∈ m.disk) ∧ p ∈ xm.disk
theorem ExtendsIn.mono {m : Matte} {r₁ r₂ : Set GPoint} (hr : r₁ ⊆ r₂) {p : GPoint}
    (h : ExtendsIn m r₁ p) : ExtendsIn m r₂ p := by
  obtain ⟨xm, hx, hsub, hp⟩ := h
  exact ⟨xm, hx, fun q hq => (hsub q hq).imp (fun hq' => hr hq') id, hp⟩
theorem extendsIn_of_mem {m : Matte} {r : Set GPoint} {p : GPoint} (hp : p ∈ m.disk) :
    ExtendsIn m r p :=
  ⟨m, MatteExtension.refl, fun _ hq => Or.inr hq, hp⟩
def ndart (q : GPoint) : GPoint := q + q + ccw (ccw (ccw (oddg q)))
@[simp] theorem halfg_ndart (q : GPoint) : halfg (ndart q) = q :=
  halfg_eq (isOddg_ccw (isOddg_ccw (isOddg_ccw (oddgP q))))
@[simp] theorem oddg_ndart (q : GPoint) : oddg (ndart q) = ccw (ccw (ccw (oddg q))) :=
  oddg_eq (isOddg_ccw (isOddg_ccw (isOddg_ccw (oddgP q))))
@[simp] theorem halfg_gedge_ndart (q : GPoint) : halfg (gedge (ndart q)) = gnode q := by
  rw [halfg_gedge, halfg_ndart, oddg_ndart, ccw4, gnode_def]
theorem gedge_gface_ndart (q : GPoint) :
    gedge (gface (ndart q)) = ndart (gface (gedge q)) := by
  have ho : oddg (gface (ndart q)) = oddg q := by rw [oddg_gface, oddg_ndart, ccw4]
  have hh : halfg (gface (ndart q)) = q := by rw [halfg_gface, halfg_ndart]
  have hX : gface (gedge q) = q - arcg (ccw (oddg q)) := by
    rw [gface_def, oddg_gedge, arcg_ccw2 (oddgP q), gedge_def]
    abel
  have hodd : oddg (gface (gedge q)) = ccw (ccw (ccw (oddg q))) := by
    rw [oddg_gface, oddg_gedge]
  rw [gedge_eq, hh, ho, ndart, hodd, hX, ccw4 (ccw (ccw (oddg q)))]
theorem gedge_gface_ndart_gnode (q : GPoint) :
    gedge (gface (ndart (gnode q))) = ndart q := by
  rw [gedge_gface_ndart, gface_gedge_gnode]
theorem gface_ndart_gnode (q : GPoint) : gface (ndart (gnode q)) = gedge (ndart q) := by
  rw [← gedge_gface_ndart_gnode q, gedge2]
theorem ndart_halfg_gedge_gface_ndart (q : GPoint) :
    ndart (halfg (gedge (gface (ndart q)))) = gedge (gface (ndart q)) := by
  rw [gedge_gface_ndart, halfg_ndart]
theorem halfg_of_mem_equad_ndart {q z : GPoint}
    (h : z ∈ (equad (ndart q)).toRegion) : halfg z = halfg q := by
  rw [mem_equad, halfg_ndart] at h
  suffices hs : z.1 / 2 = q.1 / 2 ∧ z.2 / 2 = q.2 / 2 by
    simp only [halfg, Prod.ext_iff]
    exact hs
  have hox : (oddg q).1 = q.1 % 2 := rfl
  have hoy : (oddg q).2 = q.2 % 2 := rfl
  have hx := (oddgP q).1
  have hy := (oddgP q).2
  rw [hox] at hx
  rw [hoy] at hy
  revert h
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    simp [gtouch, gchop, halfg_gface, oddg_gface, oddg_ndart, halfg_ndart, ccw,
      hox, hoy, hx, hy] <;> omega
theorem mem_equad_or_of_mem_ehex {d z : GPoint}
    (h : z ∈ (ehex d).toRegion ∨ z ∈ (ehex (gface (gedge (gface d)))).toRegion) :
    z ∈ (equad d).toRegion ∨ z ∈ (equad (gedge (gface d))).toRegion := by
  simp only [mem_ehex, mem_equad] at h ⊢
  revert h
  rcases oddgP d with ⟨hx | hx, hy | hy⟩ <;>
    simp [gtouch, gchop, halfg_gface, oddg_gface, halfg_gedge,
      oddg_gedge, arcg, ccw, hx, hy] <;> omega
theorem coarseExtendsIn_aux (m : Matte) : ∀ n : ℕ, ∀ r r0 : GRect, ∀ p : GPoint,
    r.area ≤ n → (∃ q ∈ m.disk, q ∈ r.toRegion) → p ∈ r.toRegion →
    (∀ q, q ∈ r0.toRegion → q ∈ m.disk → q ∈ r.toRegion) →
    r.toRegion ⊆ r0.toRegion → p ∈ r0.inset.toRegion → CoarseIn r0.toRegion m →
    ExtendsIn m r.toRegion p := by
  intro n
  induction n with
  | zero =>
    intro r r0 p hn _ hrp _ _ _ _
    have hpos : 0 < r.area := (GRect.proper_iff_nonempty r).mpr ⟨p, hrp⟩
    omega
  | succ n ih =>
  intro r r0 p hn hmr hrp hrm0 hrr0 hr0p hcoarse
  by_cases hmp : p ∈ m.disk
  · exact extendsIn_of_mem hmp
  have ext_hex : ∀ d : GPoint, halfg d = p → (∀ z ∈ m.disk, z ∉ (ehex d).toRegion) →
      ExtendsIn m (gchopRect r (gedge d)).toRegion (halfg (gedge d)) →
      ExtendsIn m r.toRegion p := by
    intro d hdp hfree hext
    obtain ⟨xm, hxm, hsub, hxed⟩ := hext
    have hext1 : Ext1Hex xm d := by
      refine ⟨hxed, ?_⟩
      intro z hz hze
      rcases hsub z hz with hc | hc
      · exact (gchop_gedge d z).mp ((mem_gchopRect r _ z).mp hc).2 ((mem_ehex d z).mp hze).2
      · exact hfree z hc hze
    refine ⟨ext1Matte hext1, hxm.trans (matteExtension_ext1Matte hext1), ?_, ?_⟩
    · intro z hz
      rw [disk_ext1Matte, Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · exact Or.inl (by rw [hdp]; exact hrp)
      · rcases hsub z hz with hc | hc
        · exact Or.inl (gchopRect_subset r _ hc)
        · exact Or.inr hc
    · rw [disk_ext1Matte, hdp]
      exact Finset.mem_insert_self _ _
  have IHp : ∀ d : GPoint, halfg d = p →
      (∃ z ∈ m.disk, z ∈ r0.toRegion ∧ z ∉ gchop1 d) → ExtendsIn m r.toRegion p := by
    intro d hdp hz0
    obtain ⟨z0, hz0m, hz0r0, hz0c⟩ := hz0
    have hpchop : p ∈ gchop d := by rw [← hdp]; exact gchop_halfg d
    have hr01p : p ∈ (gchop1Rect r0 d).inset.toRegion := by
      rw [GRect.mem_inset_iff]
      intro w hw
      rw [mem_gchop1Rect]
      refine ⟨(GRect.mem_inset_iff r0 p).mp hr0p hw, ?_⟩
      have hw' : w ∈ (gtouch (halfg d)).toRegion := by rw [hdp]; exact hw
      exact ((mem_gtouch_iff_chop1 d w).mp hw').1
    by_cases hm01 : ∃ z ∈ m.disk, z ∈ (gchop1Rect r0 d).toRegion
    · obtain ⟨z1, hz1m, hz1⟩ := hm01
      rw [mem_gchop1Rect] at hz1
      have harea : (gchop1Rect r d).area < r.area :=
        area_lt_of_ssubset (fun w hw => ((mem_gchop1Rect r d w).mp hw).1)
          (hrm0 z0 hz0r0 hz0m) (fun hc => hz0c ((mem_gchop1Rect r d z0).mp hc).2)
      refine ExtendsIn.mono (fun w hw => ((mem_gchop1Rect r d w).mp hw).1)
        (ih (gchop1Rect r d) (gchop1Rect r0 d) p (by omega) ?_ ?_ ?_ ?_ hr01p ?_)
      · exact ⟨z1, hz1m, (mem_gchop1Rect r d z1).mpr ⟨hrm0 z1 hz1.1 hz1m, hz1.2⟩⟩
      · exact (mem_gchop1Rect r d p).mpr ⟨hrp, gchop_subset_gchop1 d hpchop⟩
      · intro w hw hwm
        rw [mem_gchop1Rect] at hw ⊢
        exact ⟨hrm0 w hw.1 hwm, hw.2⟩
      · intro w hw
        rw [mem_gchop1Rect] at hw ⊢
        exact ⟨hrr0 hw.1, hw.2⟩
      · intro w hw u hu
        exact hcoarse w (gchopRect_subset r0 _ hw) u hu
    · push_neg at hm01
      refine ext_hex d hdp ?_ ?_
      · intro w hwm hwe
        refine hm01 w hwm ((GRect.mem_inset_iff (gchop1Rect r0 d) p).mp hr01p ?_)
        have hgt := ((mem_ehex d w).mp hwe).1
        rwa [hdp] at hgt
      · have hm_r1 : ∃ w ∈ m.disk, w ∈ (gchopRect r (gedge d)).toRegion := by
          refine ⟨z0, hz0m, (mem_gchopRect r _ z0).mpr ⟨hrm0 z0 hz0r0 hz0m, ?_⟩⟩
          exact (gchop_gedge d z0).mpr fun hc => hz0c (gchop_subset_gchop1 d hc)
        have hpr1 : p ∉ (gchopRect r (gedge d)).toRegion := fun hc =>
          (gchop_gedge d p).mp ((mem_gchopRect r _ p).mp hc).2 hpchop
        have harea : (gchopRect r (gedge d)).area < r.area :=
          area_lt_of_ssubset (fun w hw => ((mem_gchopRect r _ w).mp hw).1) hrp hpr1
        obtain ⟨w0, hw0m, hw0⟩ := hm_r1
        refine ih (gchopRect r (gedge d)) r0 (halfg (gedge d)) (by omega)
          ⟨w0, hw0m, hw0⟩ ?_ ?_ ?_ ?_ hcoarse
        · refine mem_gchopRect_halfg ?_ hw0
          rw [gedge2, hdp]
          exact hrp
        · intro w hw hwm
          refine (mem_gchopRect r _ w).mpr ⟨hrm0 w hw hwm, ?_⟩
          refine (gchop_gedge d w).mpr fun hc => hm01 w hwm ?_
          exact (mem_gchop1Rect r0 d w).mpr ⟨hw, gchop_subset_gchop1 d hc⟩
        · intro w hw
          exact hrr0 ((mem_gchopRect r _ w).mp hw).1
        · refine mem_inset_gedge (by rw [hdp]; exact hr0p) ?_
          refine gchopRect_subset r0 (gedge (gface (gface (gedge d)))) ?_
          refine mem_gchopRect_halfg ?_
            ((mem_gchopRect r0 _ z0).mpr ⟨hz0r0, (gchop_gedge _ z0).mpr hz0c⟩)
          rw [gedge2, halfg_gface, halfg_gface]
          refine (GRect.mem_inset_iff r0 p).mp hr0p ?_
          have hgt := gtouch_gedge d
          rwa [hdp] at hgt
  have hr0_p : p ∈ r0.toRegion := hrr0 hrp
  have m_nd4 : ∀ w, w ∈ r0.toRegion → ∀ z ∈ m.disk,
      z ∈ (equad (ndart w)).toRegion → w ∈ m.disk := fun w hw z hzm hz =>
    (hcoarse w hw z (halfg_of_mem_equad_ndart hz)).mp hzm
  have hr0_np : gnode p ∈ r0.toRegion := by
    refine (GRect.mem_inset_iff r0 p).mp hr0p ?_
    have h := gtouch_gedge (ndart p)
    rwa [halfg_gedge_ndart, halfg_ndart] at h
  have hp4 : ∀ z ∈ m.disk, z ∉ (equad (ndart p)).toRegion := fun z hzm hz =>
    hmp (m_nd4 p hr0_p z hzm hz)
  by_cases hp6 : ∃ z ∈ m.disk, z ∈ (ehex (ndart p)).toRegion
  · obtain ⟨z, hzm, hz6⟩ := hp6
    have hefp : halfg (gedge (gface (ndart p))) ∈ m.disk := by
      refine m_nd4 _ ?_ z hzm ?_
      · refine (GRect.mem_inset_iff r0 p).mp hr0p ?_
        have h := gtouch_gedge (gface (ndart p))
        rwa [halfg_gface, halfg_ndart] at h
      · rw [ndart_halfg_gedge_gface_ndart]
        rcases mem_equad_or_of_mem_ehex (d := ndart p) (Or.inl hz6) with h | h
        · exact absurd h (hp4 z hzm)
        · exact h
    by_cases hfp6 : ∃ w ∈ m.disk, w ∈ (ehex (gface (ndart p))).toRegion
    · obtain ⟨w, hwm, hw6⟩ := hfp6
      have hep : halfg (gedge (ndart p)) ∈ m.disk := by
        rw [halfg_gedge_ndart]
        refine m_nd4 _ hr0_np w hwm ?_
        have hin : w ∈ (ehex (gface (gedge (gface (ndart (gnode p)))))).toRegion := by
          rw [gedge_gface_ndart_gnode]
          exact hw6
        rcases mem_equad_or_of_mem_ehex (d := ndart (gnode p)) (Or.inr hin) with h | h
        · exact h
        · rw [gedge_gface_ndart_gnode] at h
          exact absurd h (hp4 w hwm)
      have hext2 : Ext2Quad m (ndart p) := ⟨hep, hefp, hp4⟩
      refine ⟨ext2Matte hext2, matteExtension_ext2Matte hext2, ?_, ?_⟩
      · intro u hu
        rw [disk_ext2Matte, Finset.mem_insert] at hu
        rcases hu with rfl | hu
        · rw [halfg_ndart]
          exact Or.inl hrp
        · exact Or.inr hu
      · rw [disk_ext2Matte, halfg_ndart]
        exact Finset.mem_insert_self _ _
    · push_neg at hfp6
      refine ext_hex (gface (ndart p)) (by rw [halfg_gface, halfg_ndart]) hfp6 ?_
      exact ⟨m, MatteExtension.refl, fun u hu => Or.inr hu, hefp⟩
  · push_neg at hp6
    by_cases hmp9 : ∃ z ∈ m.disk, z ∈ (gtouch p).toRegion
    · obtain ⟨z, hzm, hz9⟩ := hmp9
      refine ext_hex (ndart p) (halfg_ndart p) hp6 ?_
      by_cases hnd : gnode p ∈ m.disk
      · exact ⟨m, MatteExtension.refl, fun u hu => Or.inr hu,
          by rw [halfg_gedge_ndart]; exact hnd⟩
      · have hnd4 : ∀ w ∈ m.disk, w ∉ (equad (ndart (gnode p))).toRegion :=
          fun w hwm hw => hnd (m_nd4 _ hr0_np w hwm hw)
        have hr0_n2p : gnode (gnode p) ∈ r0.toRegion :=
          (GRect.mem_inset_iff r0 p).mp hr0p (gnode_gnode_mem_gtouch p)
        have hz9' : z ∈ (gtouch (halfg (ndart p))).toRegion := by
          rw [halfg_ndart]; exact hz9
        obtain ⟨hc0, hc1, hc2, hc3⟩ := (mem_gtouch_iff_chop1 (ndart p) z).mp hz9'
        have hep_z : z ∈ gchop (gedge (ndart p)) :=
          (gchop_gedge (ndart p) z).mpr fun hc =>
            hp6 z hzm ((mem_ehex (ndart p) z).mpr ⟨hz9', hc⟩)
        have hzt : z ∈ (gtouch (halfg (gedge (ndart p)))).toRegion := by
          rw [mem_gtouch_iff_chop1]
          refine ⟨gchop_subset_gchop1 _ hep_z, ?_, gchop_subset_gchop1 _ hc0, ?_⟩
          · have h := gchop1_shift (gface (gface (gface (ndart p))))
            rw [gface4] at h
            rw [h]
            exact hc3
          · rw [gchop1_gface3_gedge]
            exact hc1
        have hm_n2p : gnode (gnode p) ∈ m.disk := by
          refine m_nd4 _ hr0_n2p z hzm ?_
          have hin :
              z ∈ (ehex (gface (gedge (gface (ndart (gnode (gnode p))))))).toRegion := by
            rw [gedge_gface_ndart_gnode, gface_ndart_gnode, mem_ehex]
            exact ⟨hzt, hep_z⟩
          rcases mem_equad_or_of_mem_ehex (d := ndart (gnode (gnode p)))
            (Or.inr hin) with h | h
          · exact h
          · rw [gedge_gface_ndart_gnode] at h
            exact absurd h (hnd4 z hzm)
        have hr_np : gnode p ∈ r.toRegion :=
          mem_of_gnode_gnode hrp (hrm0 _ hr0_n2p hm_n2p)
        have hext1 : Ext1Hex m (ndart (gnode p)) := by
          refine ⟨by rw [halfg_gedge_ndart]; exact hm_n2p, ?_⟩
          intro w hwm hw
          rcases mem_equad_or_of_mem_ehex (d := ndart (gnode p)) (Or.inl hw) with h | h
          · exact hnd4 w hwm h
          · rw [gedge_gface_ndart_gnode] at h
            exact hp4 w hwm h
        refine ⟨ext1Matte hext1, matteExtension_ext1Matte hext1, ?_, ?_⟩
        · intro u hu
          rw [disk_ext1Matte, Finset.mem_insert] at hu
          rcases hu with rfl | hu
          · refine Or.inl ?_
            rw [halfg_ndart, mem_gchopRect]
            refine ⟨hr_np, ?_⟩
            have h := gchop_halfg (gedge (ndart p))
            rwa [halfg_gedge_ndart] at h
          · exact Or.inr hu
        · rw [disk_ext1Matte, halfg_ndart, halfg_gedge_ndart]
          exact Finset.mem_insert_self _ _
    · push_neg at hmp9
      obtain ⟨q1, hq1m, hq1r⟩ := hmr
      have hq1r0 : q1 ∈ r0.toRegion := hrr0 hq1r
      by_cases hA : q1 ∈ gchop1 (ndart p)
      · by_cases hB : q1 ∈ gchop1 (gface (ndart p))
        · by_cases hC : q1 ∈ gchop1 (gface (gface (ndart p)))
          · by_cases hD : q1 ∈ gchop1 (gface (gface (gface (ndart p))))
            · have h := (mem_gtouch_iff_chop1 (ndart p) q1).mpr ⟨hA, hB, hC, hD⟩
              rw [halfg_ndart] at h
              exact absurd h (hmp9 q1 hq1m)
            · exact IHp (gface (gface (gface (ndart p))))
                (by rw [halfg_gface, halfg_gface, halfg_gface, halfg_ndart])
                ⟨q1, hq1m, hq1r0, hD⟩
          · exact IHp (gface (gface (ndart p)))
              (by rw [halfg_gface, halfg_gface, halfg_ndart]) ⟨q1, hq1m, hq1r0, hC⟩
        · exact IHp (gface (ndart p)) (by rw [halfg_gface, halfg_ndart])
            ⟨q1, hq1m, hq1r0, hB⟩
      · exact IHp (ndart p) (halfg_ndart p) ⟨q1, hq1m, hq1r0, hA⟩
theorem coarse_extends_in {m : Matte} {r : GRect} (hcoarse : CoarseIn r.toRegion m)
    (hmr : ∃ q ∈ m.disk, q ∈ r.toRegion) {p : GPoint} (hp : p ∈ r.inset.toRegion) :
    ExtendsIn m r.toRegion p :=
  coarseExtendsIn_aux m r.area r r p le_rfl hmr (GRect.mem_of_mem_inset hp)
    (fun _ hq _ => hq) (fun _ hq => hq) hp hcoarse
theorem extend_madj {m m1 : Matte} {r : GRect} (hcoarse : CoarseIn r.toRegion m)
    (hmr : ∃ q ∈ m.disk, q ∈ r.toRegion) (hm1 : ∃ q ∈ m1.disk, q ∈ r.inset.toRegion)
    (hdisj : ∀ q ∈ m.disk, q ∉ m1.disk) :
    ∃ xm : Matte, (∀ q ∈ m.disk, q ∈ xm.disk) ∧
      (∀ q ∈ xm.disk, (q ∈ r.toRegion ∨ q ∈ m.disk) ∧ q ∉ m1.disk) ∧ Matte.Adj m1 xm := by
  obtain ⟨p, hp1, hpr⟩ := hm1
  obtain ⟨xm, hxm, hxsub, hxp⟩ := coarse_extends_in hcoarse hmr hpr
  have key : ∀ ym : Matte, MatteExtension m ym →
      (∀ q ∈ ym.disk, q ∈ r.toRegion ∨ q ∈ m.disk) → (∃ q ∈ m1.disk, q ∈ ym.disk) →
      ∃ zm : Matte, (∀ q ∈ m.disk, q ∈ zm.disk) ∧
        (∀ q ∈ zm.disk, (q ∈ r.toRegion ∨ q ∈ m.disk) ∧ q ∉ m1.disk) ∧
        Matte.Adj m1 zm := by
    intro ym hym
    induction hym with
    | refl =>
      intro _ hmeet
      obtain ⟨q, hq1, hqm⟩ := hmeet
      exact absurd hq1 (hdisj q hqm)
    | @step d ym0 ym hext hd hymd ih =>
      intro hsub hmeet
      have hsub0 : ∀ q ∈ ym0.disk, q ∈ r.toRegion ∨ q ∈ m.disk := fun q hq =>
        hsub q ((hymd q).mpr (mem_extDisk.mpr (Or.inr hq)))
      by_cases hmeet0 : ∃ q ∈ m1.disk, q ∈ ym0.disk
      · exact ih hsub0 hmeet0
      · push_neg at hmeet0
        have hborder := (ym0.mem_ring _).mp hd
        refine ⟨ym0, hext.subset, fun q hq => ⟨hsub0 q hq, fun hq1 => hmeet0 q hq1 hq⟩,
          gedge d, hd, ?_⟩
        rw [gedge2]
        refine (m1.mem_ring d).mpr ⟨?_, fun hc => hmeet0 _ hc hborder.1⟩
        obtain ⟨q, hq1, hqy⟩ := hmeet
        rw [hymd q, mem_extDisk] at hqy
        rcases hqy with rfl | hqy
        · exact hq1
        · exact absurd hq1 fun hc => hmeet0 q hc hqy
  exact key xm hxm hxsub ⟨p, hp1, hxp⟩
def mcorner (m : Matte) (q : GPoint) : ℕ :=
  (if q - ccw (ccw 0) ∈ m.disk then 0 else 1)
    + 2 * ((if q - ccw 0 ∈ m.disk then 0 else 1)
      + (if q - ccw (ccw (ccw 0)) ∈ m.disk then 0 else 1))
theorem mcorner_eq_zero_iff {m : Matte} {q : GPoint} :
    mcorner m q = 0 ↔ q - ccw 0 ∈ m.disk ∧ q - ccw (ccw 0) ∈ m.disk
      ∧ q - ccw (ccw (ccw 0)) ∈ m.disk := by
  rw [mcorner]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> by_contra hc <;> simp [hc] at h
  · rintro ⟨h1, h2, h3⟩
    simp [h1, h2, h3]
theorem mem_disk_of_mem_ltouch {m : Matte} {q : GPoint} (hq : q ∈ m.disk)
    (h : mcorner m q = 0) {p : GPoint} (hp : p ∈ (ltouch q).toRegion) : p ∈ m.disk := by
  obtain ⟨h1, h2, h3⟩ := mcorner_eq_zero_iff.mp h
  have e1 : q - ccw 0 = (q.1 - 1, q.2) := by simp [ccw, Prod.ext_iff]
  have e2 : q - ccw (ccw 0) = (q.1 - 1, q.2 - 1) := by simp [ccw, Prod.ext_iff]
  have e3 : q - ccw (ccw (ccw 0)) = (q.1, q.2 - 1) := by simp [ccw, Prod.ext_iff]
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  have hq' : ((q.1, q.2) : GPoint) ∈ m.disk := hq
  simp only [ltouch, GRect.mem_toRegion] at hp
  have hp4 : p = (q.1 - 1, q.2 - 1) ∨ p = (q.1 - 1, q.2) ∨ p = (q.1, q.2 - 1)
      ∨ p = (q.1, q.2) := by
    simp only [Prod.ext_iff]
    omega
  rcases hp4 with rfl | rfl | rfl | rfl
  · exact h2
  · exact h1
  · exact h3
  · exact hq'
theorem mcorner_eq (m : Matte) (q : GPoint) :
    mcorner m q = (if q - ((1 : ℤ), (1 : ℤ)) ∈ m.disk then 0 else 1)
      + 2 * ((if q - ((1 : ℤ), (0 : ℤ)) ∈ m.disk then 0 else 1)
        + (if q - ((0 : ℤ), (1 : ℤ)) ∈ m.disk then 0 else 1)) := by
  have h1 : ccw (0 : GPoint) = ((1 : ℤ), (0 : ℤ)) := by simp [ccw]
  have h2 : ccw ((1 : ℤ), (0 : ℤ)) = ((1 : ℤ), (1 : ℤ)) := by simp [ccw]
  have h3 : ccw ((1 : ℤ), (1 : ℤ)) = ((0 : ℤ), (1 : ℤ)) := by simp [ccw]
  rw [mcorner, h1, h2, h3]
theorem refine_mcorner {m : Matte} {r : GRect} {q : GPoint}
    (hq : halfg q ∈ m.disk) (hr : halfg q ∈ r.inset.toRegion)
    (hpos : 0 < mcorner m (halfg q)) :
    ∃ xm : Matte, (∀ z, halfg z ∈ m.disk → z ∈ xm.disk) ∧
      (∀ z ∈ xm.disk, halfg z ∈ r.toRegion ∨ halfg z ∈ m.disk) ∧
      mcorner xm q < mcorner m (halfg q) := by
  have ext_along : ∀ c : GPoint, IsOddg c →
      ∃ xm : Matte, (∀ z, halfg z ∈ m.disk → z ∈ xm.disk) ∧
        (∀ z ∈ xm.disk, halfg z ∈ r.toRegion ∨ halfg z ∈ m.disk) ∧
        q - c ∈ xm.disk ∧ ∀ e : GPoint, halfg (q - e) ∈ m.disk → q - e ∈ xm.disk := by
    intro c hc
    have hcoarse : CoarseIn (refineRect r).toRegion (refineMatte m) :=
      refineMatte_coarseIn m _
    have hmr : ∃ w ∈ (refineMatte m).disk, w ∈ (refineRect r).toRegion :=
      ⟨q, mem_refineMatte.mpr hq, (mem_refineRect r q).mpr (GRect.mem_of_mem_inset hr)⟩
    have hgt : q - c ∈ (gtouch q).toRegion := by
      obtain ⟨s, t⟩ := c
      rcases hc with ⟨h1 | h1, h2 | h2⟩ <;> subst h1 <;> subst h2 <;>
        simp [gtouch] <;> omega
    have hins : q - c ∈ (refineRect r).inset.toRegion := by
      have h0 : q ∈ (refineRect r.inset).toRegion := (mem_refineRect r.inset q).mpr hr
      rw [refine_inset] at h0
      exact (GRect.mem_inset_iff _ q).mp h0 hgt
    obtain ⟨xm, hxm, hxsub, hxc⟩ := coarse_extends_in hcoarse hmr hins
    refine ⟨xm, fun z hz => hxm.subset z (mem_refineMatte.mpr hz), fun z hz => ?_, hxc,
      fun e he => hxm.subset _ (mem_refineMatte.mpr he)⟩
    rcases hxsub z hz with h | h
    · exact Or.inl ((mem_refineRect r z).mp h)
    · exact Or.inr (mem_refineMatte.mp h)
  have mono : ∀ {X Y : Prop} [Decidable X] [Decidable Y], (Y → X) →
      (if X then (0 : ℕ) else 1) ≤ (if Y then 0 else 1) := by
    intro X Y _ _ h
    by_cases hY : Y
    · simp [hY, h hY]
    · by_cases hX : X <;> simp [hX, hY]
  have one : ∀ {X : Prop} [Decidable X], (if X then (0 : ℕ) else 1) ≤ 1 := by
    intro X _
    by_cases hX : X <;> simp [hX]
  have zero : ∀ {X : Prop} [Decidable X], X → (if X then (0 : ℕ) else 1) = 0 := by
    intro X _ hX
    simp [hX]
  rw [mcorner_eq] at hpos
  have hpx := Int.emod_two_eq_zero_or_one q.1
  have hpy := Int.emod_two_eq_zero_or_one q.2
  rcases hpx with hpx | hpx <;> rcases hpy with hpy | hpy
  ·
    have k11 : halfg (q - ((1 : ℤ), (1 : ℤ))) = halfg q - ((1 : ℤ), (1 : ℤ)) := by
      simp only [halfg, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
      omega
    have k10 : halfg (q - ((1 : ℤ), (0 : ℤ))) = halfg q - ((1 : ℤ), (0 : ℤ)) := by
      simp only [halfg, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
      omega
    have k01 : halfg (q - ((0 : ℤ), (1 : ℤ))) = halfg q - ((0 : ℤ), (1 : ℤ)) := by
      simp only [halfg, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
      omega
    by_cases hA : halfg q - ((1 : ℤ), (1 : ℤ)) ∈ m.disk
    · by_cases hB : halfg q - ((1 : ℤ), (0 : ℤ)) ∈ m.disk
      · by_cases hC : halfg q - ((0 : ℤ), (1 : ℤ)) ∈ m.disk
        · simp [hA, hB, hC] at hpos
        · obtain ⟨xm, h1, h2, hZ, hE⟩ := ext_along ((0 : ℤ), (1 : ℤ)) ⟨Or.inl rfl, Or.inr rfl⟩
          refine ⟨xm, h1, h2, ?_⟩
          rw [mcorner_eq, mcorner_eq]
          have m1 := mono (X := q - ((1 : ℤ), (1 : ℤ)) ∈ xm.disk)
            (Y := halfg q - ((1 : ℤ), (1 : ℤ)) ∈ m.disk) fun h => hE _ (by rw [k11]; exact h)
          have m2 := mono (X := q - ((1 : ℤ), (0 : ℤ)) ∈ xm.disk)
            (Y := halfg q - ((1 : ℤ), (0 : ℤ)) ∈ m.disk) fun h => hE _ (by rw [k10]; exact h)
          have m3 := zero hZ
          have b3 : (if halfg q - ((0 : ℤ), (1 : ℤ)) ∈ m.disk then (0 : ℕ) else 1) = 1 := by
            simp [hC]
          omega
      · obtain ⟨xm, h1, h2, hZ, hE⟩ := ext_along ((1 : ℤ), (0 : ℤ)) ⟨Or.inr rfl, Or.inl rfl⟩
        refine ⟨xm, h1, h2, ?_⟩
        rw [mcorner_eq, mcorner_eq]
        have m1 := mono (X := q - ((1 : ℤ), (1 : ℤ)) ∈ xm.disk)
          (Y := halfg q - ((1 : ℤ), (1 : ℤ)) ∈ m.disk) fun h => hE _ (by rw [k11]; exact h)
        have m3 := mono (X := q - ((0 : ℤ), (1 : ℤ)) ∈ xm.disk)
          (Y := halfg q - ((0 : ℤ), (1 : ℤ)) ∈ m.disk) fun h => hE _ (by rw [k01]; exact h)
        have m2 := zero hZ
        have b2 : (if halfg q - ((1 : ℤ), (0 : ℤ)) ∈ m.disk then (0 : ℕ) else 1) = 1 := by
          simp [hB]
        omega
    · obtain ⟨xm, h1, h2, hZ, hE⟩ := ext_along ((1 : ℤ), (1 : ℤ)) ⟨Or.inr rfl, Or.inr rfl⟩
      refine ⟨xm, h1, h2, ?_⟩
      rw [mcorner_eq, mcorner_eq]
      have m2 := mono (X := q - ((1 : ℤ), (0 : ℤ)) ∈ xm.disk)
        (Y := halfg q - ((1 : ℤ), (0 : ℤ)) ∈ m.disk) fun h => hE _ (by rw [k10]; exact h)
      have m3 := mono (X := q - ((0 : ℤ), (1 : ℤ)) ∈ xm.disk)
        (Y := halfg q - ((0 : ℤ), (1 : ℤ)) ∈ m.disk) fun h => hE _ (by rw [k01]; exact h)
      have m1 := zero hZ
      have b1 : (if halfg q - ((1 : ℤ), (1 : ℤ)) ∈ m.disk then (0 : ℕ) else 1) = 1 := by
        simp [hA]
      omega
  ·
    have k11 : halfg (q - ((1 : ℤ), (1 : ℤ))) = halfg q - ((1 : ℤ), (0 : ℤ)) := by
      simp only [halfg, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
      omega
    have k10 : halfg (q - ((1 : ℤ), (0 : ℤ))) = halfg q - ((1 : ℤ), (0 : ℤ)) := by
      simp only [halfg, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
      omega
    have k01 : halfg (q - ((0 : ℤ), (1 : ℤ))) = halfg q := by
      simp only [halfg, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
      omega
    obtain ⟨xm, h1, h2, hZ, hE⟩ := ext_along ((1 : ℤ), (0 : ℤ)) ⟨Or.inr rfl, Or.inl rfl⟩
    refine ⟨xm, h1, h2, ?_⟩
    rw [mcorner_eq, mcorner_eq]
    have m1 := mono (X := q - ((1 : ℤ), (1 : ℤ)) ∈ xm.disk)
      (Y := halfg q - ((1 : ℤ), (0 : ℤ)) ∈ m.disk) fun h => hE _ (by rw [k11]; exact h)
    have m2 := zero hZ
    have m3 := zero (hE ((0 : ℤ), (1 : ℤ)) (by rw [k01]; exact hq))
    have o2 := one (X := halfg q - ((1 : ℤ), (0 : ℤ)) ∈ m.disk)
    have o3 := one (X := halfg q - ((0 : ℤ), (1 : ℤ)) ∈ m.disk)
    omega
  ·
    have k11 : halfg (q - ((1 : ℤ), (1 : ℤ))) = halfg q - ((0 : ℤ), (1 : ℤ)) := by
      simp only [halfg, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
      omega
    have k10 : halfg (q - ((1 : ℤ), (0 : ℤ))) = halfg q := by
      simp only [halfg, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
      omega
    have k01 : halfg (q - ((0 : ℤ), (1 : ℤ))) = halfg q - ((0 : ℤ), (1 : ℤ)) := by
      simp only [halfg, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
      omega
    obtain ⟨xm, h1, h2, hZ, hE⟩ := ext_along ((0 : ℤ), (1 : ℤ)) ⟨Or.inl rfl, Or.inr rfl⟩
    refine ⟨xm, h1, h2, ?_⟩
    rw [mcorner_eq, mcorner_eq]
    have m1 := mono (X := q - ((1 : ℤ), (1 : ℤ)) ∈ xm.disk)
      (Y := halfg q - ((0 : ℤ), (1 : ℤ)) ∈ m.disk) fun h => hE _ (by rw [k11]; exact h)
    have m3 := zero hZ
    have m2 := zero (hE ((1 : ℤ), (0 : ℤ)) (by rw [k10]; exact hq))
    have o2 := one (X := halfg q - ((1 : ℤ), (0 : ℤ)) ∈ m.disk)
    have o3 := one (X := halfg q - ((0 : ℤ), (1 : ℤ)) ∈ m.disk)
    omega
  ·
    have k11 : halfg (q - ((1 : ℤ), (1 : ℤ))) = halfg q := by
      simp only [halfg, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
      omega
    have k10 : halfg (q - ((1 : ℤ), (0 : ℤ))) = halfg q := by
      simp only [halfg, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
      omega
    have k01 : halfg (q - ((0 : ℤ), (1 : ℤ))) = halfg q := by
      simp only [halfg, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
      omega
    obtain ⟨xm, h1, h2, hZ, hE⟩ := ext_along 0 ⟨Or.inl rfl, Or.inl rfl⟩
    refine ⟨xm, h1, h2, ?_⟩
    rw [mcorner_eq, mcorner_eq]
    have m1 := zero (hE ((1 : ℤ), (1 : ℤ)) (by rw [k11]; exact hq))
    have m2 := zero (hE ((1 : ℤ), (0 : ℤ)) (by rw [k10]; exact hq))
    have m3 := zero (hE ((0 : ℤ), (1 : ℤ)) (by rw [k01]; exact hq))
    omega
end FourColor
end

-- Component
section
namespace FourColor
open Relation
variable {D : Type*} {z : D}
def compSetoid (r : D → D → Prop) : Setoid D := ⟨EqvGen r, EqvGen.is_equivalence r⟩
theorem compSetoid_iff {r : D → D → Prop} {x y : D} :
    (compSetoid r) x y ↔ EqvGen r x y := Iff.rfl
abbrev Deleted (z : D) : Type _ := {x : D // x ≠ z}
def Attached (r : D → D → Prop) (z x : D) : Prop := r z x ∨ r x z
theorem Attached.eqvGen {r : D → D → Prop} {x : D} (h : Attached r z x) :
    EqvGen r z x :=
  h.elim (EqvGen.rel _ _) fun h => EqvGen.symm _ _ (EqvGen.rel _ _ h)
structure IsDeletion (r : D → D → Prop) (z : D)
    (s : Deleted z → Deleted z → Prop) : Prop where
  sound : ∀ u v : Deleted z, s u v → EqvGen r u.val v.val
  complete : ∀ u v : Deleted z, r u.val v.val → EqvGen s u v
namespace Deletion
variable {r : D → D → Prop} {s : Deleted z → Deleted z → Prop}
theorem eqvGen_val (hs : IsDeletion r z s) {u v : Deleted z} (h : EqvGen s u v) :
    EqvGen r u.val v.val := by
  induction h with
  | rel x y hxy => exact hs.sound x y hxy
  | refl x => exact EqvGen.refl _
  | symm x y _ ih => exact EqvGen.symm _ _ ih
  | trans x y w _ _ ih₁ ih₂ => exact EqvGen.trans _ _ _ ih₁ ih₂
section Isolated
theorem eq_of_eqvGen_isolated (hiso : ∀ y, Attached r z y → y = z) {x y : D}
    (h : EqvGen r x y) :
    (x = z → y = z) ∧ (y = z → x = z) := by
  induction h with
  | rel x y hxy =>
    exact ⟨fun hx => hiso y (Or.inl (hx ▸ hxy)), fun hy => hiso x (Or.inr (hy ▸ hxy))⟩
  | refl x => exact ⟨id, id⟩
  | symm x y _ ih => exact ⟨ih.2, ih.1⟩
  | trans x y w _ _ ih₁ ih₂ =>
    exact ⟨fun hx => ih₂.1 (ih₁.1 hx), fun hw => ih₁.2 (ih₂.2 hw)⟩
theorem eqvGen_of_eqvGen_val_isolated (hiso : ∀ y, Attached r z y → y = z)
    (hs : IsDeletion r z s) {x y : D}
    (h : EqvGen r x y) : ∀ (hx : x ≠ z) (hy : y ≠ z), EqvGen s ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction h with
  | rel x y hxy => exact fun hx hy => hs.complete ⟨x, hx⟩ ⟨y, hy⟩ hxy
  | refl x => exact fun hx _ => EqvGen.refl _
  | symm x y _ ih => exact fun hx hy => EqvGen.symm _ _ (ih hy hx)
  | @trans x y w hxy _ ih₁ ih₂ =>
    intro hx hw
    have hy : y ≠ z := fun hyz => hx ((eq_of_eqvGen_isolated hiso hxy).2 hyz)
    exact EqvGen.trans _ _ _ (ih₁ hx hy) (ih₂ hy hw)
theorem card_comp_of_isolated [Finite D] (hiso : ∀ y, Attached r z y → y = z)
    (hs : IsDeletion r z s) :
    Nat.card (Quotient (compSetoid r)) = Nat.card (Quotient (compSetoid s)) + 1 := by
  have hwd : ∀ u v : Deleted z, (compSetoid s) u v →
      Quotient.mk (compSetoid r) u.val = Quotient.mk (compSetoid r) v.val :=
    fun _ _ h => Quotient.sound (eqvGen_val hs h)
  let F : Option (Quotient (compSetoid s)) → Quotient (compSetoid r) := fun o =>
    o.elim (Quotient.mk (compSetoid r) z)
      (Quotient.lift (fun u : Deleted z => Quotient.mk (compSetoid r) u.val) hwd)
  have hFnone : F none = Quotient.mk (compSetoid r) z := rfl
  have hbij : Function.Bijective F := by
    constructor
    · intro o o' h
      match o, o' with
      | none, none => rfl
      | none, some q =>
        refine q.inductionOn (motive := fun q => F none = F (some q) → none = some q) ?_ h
        intro u hu
        exact absurd ((eq_of_eqvGen_isolated hiso (Quotient.exact hu)).1 rfl) u.2
      | some q, none =>
        refine q.inductionOn (motive := fun q => F (some q) = F none → some q = none) ?_ h
        intro u hu
        exact absurd ((eq_of_eqvGen_isolated hiso (Quotient.exact hu)).2 rfl) u.2
      | some q, some q' =>
        refine Quotient.inductionOn₂ q q'
          (motive := fun q q' => F (some q) = F (some q') → some q = some q') ?_ h
        intro u v huv
        exact congrArg some (Quotient.sound
          (eqvGen_of_eqvGen_val_isolated hiso hs (Quotient.exact huv) u.2 v.2))
    · refine fun q => q.inductionOn fun x => ?_
      by_cases hx : x = z
      · exact ⟨none, by rw [hFnone, hx]⟩
      · exact ⟨some (Quotient.mk (compSetoid s) ⟨x, hx⟩), rfl⟩
  rw [← Nat.card_eq_of_bijective F hbij, Finite.card_option]
end Isolated
section Attached
variable {a b : Deleted z}
theorem eqvGen_attach (ha : Attached r z a.val) (hb : Attached r z b.val) :
    EqvGen r a.val b.val :=
  EqvGen.trans _ _ _ (EqvGen.symm _ _ ha.eqvGen) hb.eqvGen
theorem eqvGen_of_adjoin (hs : IsDeletion r z s) (ha : Attached r z a.val)
    (hb : Attached r z b.val) {u v : Deleted z}
    (h : (Setoid.adjoin (compSetoid s) a b) u v) : EqvGen r u.val v.val := by
  rcases h with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact eqvGen_val hs h
  · exact EqvGen.trans _ _ _ (eqvGen_val hs h₁)
      (EqvGen.trans _ _ _ (eqvGen_attach ha hb) (EqvGen.symm _ _ (eqvGen_val hs h₂)))
  · exact EqvGen.trans _ _ _ (eqvGen_val hs h₁)
      (EqvGen.trans _ _ _ (EqvGen.symm _ _ (eqvGen_attach ha hb))
        (EqvGen.symm _ _ (eqvGen_val hs h₂)))
open scoped Classical in
noncomputable def toAdjoin (s : Deleted z → Deleted z → Prop) (a b : Deleted z)
    (x : D) : Quotient (Setoid.adjoin (compSetoid s) a b) :=
  if hx : x = z then Quotient.mk _ a else Quotient.mk _ ⟨x, hx⟩
theorem toAdjoin_of_ne {x : D} (hx : x ≠ z) :
    toAdjoin s a b x = Quotient.mk _ ⟨x, hx⟩ := by
  simp only [toAdjoin, dif_neg hx]
theorem toAdjoin_self : toAdjoin s a b z = Quotient.mk _ a := by
  simp [toAdjoin]
theorem toAdjoin_attached
    (hab : ∀ u : Deleted z, Attached r z u.val → EqvGen s u a ∨ EqvGen s u b)
    {u : Deleted z} (hu : Attached r z u.val) :
    toAdjoin s a b u.val = Quotient.mk _ a := by
  rw [toAdjoin_of_ne u.2]
  rcases hab u hu with h | h
  · exact Quotient.sound (Setoid.le_adjoin _ a b h)
  · exact Quotient.sound ((Setoid.adjoin (compSetoid s) a b).trans'
      (Setoid.le_adjoin _ a b h) ((Setoid.adjoin (compSetoid s) a b).symm'
        (Setoid.adjoin_rel (compSetoid s) a b)))
theorem toAdjoin_eq_of_eqvGen (hs : IsDeletion r z s)
    (hab : ∀ u : Deleted z, Attached r z u.val → EqvGen s u a ∨ EqvGen s u b)
    {x y : D} (h : EqvGen r x y) : toAdjoin s a b x = toAdjoin s a b y := by
  induction h with
  | rel x y hxy =>
    by_cases hx : x = z
    · by_cases hy : y = z
      · rw [hx, hy]
      · rw [hx, toAdjoin_self, toAdjoin_attached hab (u := ⟨y, hy⟩) (Or.inl (hx ▸ hxy))]
    · by_cases hy : y = z
      · rw [hy, toAdjoin_self, toAdjoin_attached hab (u := ⟨x, hx⟩) (Or.inr (hy ▸ hxy))]
      · rw [toAdjoin_of_ne hx, toAdjoin_of_ne hy]
        exact Quotient.sound (Setoid.le_adjoin _ a b
          (hs.complete ⟨x, hx⟩ ⟨y, hy⟩ hxy))
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y w _ _ ih₁ ih₂ => exact ih₁.trans ih₂
theorem card_comp_of_attached [Finite D] (hs : IsDeletion r z s)
    (ha : Attached r z a.val) (hb : Attached r z b.val)
    (hab : ∀ u : Deleted z, Attached r z u.val → EqvGen s u a ∨ EqvGen s u b) :
    Nat.card (Quotient (compSetoid r))
      = Nat.card (Quotient (Setoid.adjoin (compSetoid s) a b)) := by
  have hwd : ∀ x y : D, (compSetoid r) x y →
      toAdjoin s a b x = toAdjoin s a b y :=
    fun _ _ h => toAdjoin_eq_of_eqvGen hs hab h
  have hbij : Function.Bijective
      (@Quotient.lift D _ (compSetoid r) (toAdjoin s a b) hwd) := by
    constructor
    · refine fun q q' => Quotient.inductionOn₂ q q' fun x y hxy => ?_
      simp only [Quotient.lift_mk] at hxy
      refine Quotient.sound ?_
      by_cases hx : x = z
      · by_cases hy : y = z
        · rw [hx, hy]
        · rw [hx, toAdjoin_self, toAdjoin_of_ne hy] at hxy
          rw [hx]
          exact EqvGen.trans _ _ _ ha.eqvGen
            (eqvGen_of_adjoin hs ha hb (Quotient.exact hxy))
      · by_cases hy : y = z
        · rw [hy, toAdjoin_self, toAdjoin_of_ne hx] at hxy
          rw [hy]
          exact EqvGen.trans _ _ _ (eqvGen_of_adjoin hs ha hb (Quotient.exact hxy))
            (EqvGen.symm _ _ ha.eqvGen)
        · rw [toAdjoin_of_ne hx, toAdjoin_of_ne hy] at hxy
          exact eqvGen_of_adjoin hs ha hb (Quotient.exact hxy)
    · refine fun q => q.inductionOn fun u => ?_
      exact ⟨Quotient.mk (compSetoid r) u.val, by
        simp only [Quotient.lift_mk, toAdjoin_of_ne u.2]⟩
  exact Nat.card_eq_of_bijective _ hbij
theorem card_comp_of_attached_single [Finite D] (hs : IsDeletion r z s)
    (ha : Attached r z a.val)
    (hab : ∀ u : Deleted z, Attached r z u.val → EqvGen s u a) :
    Nat.card (Quotient (compSetoid r)) = Nat.card (Quotient (compSetoid s)) := by
  rw [card_comp_of_attached hs ha ha (fun u hu => Or.inl (hab u hu)),
    Setoid.adjoin_eq_self_of ((compSetoid s).refl' a)]
end Attached
end Deletion
end FourColor
end

-- Walkup
section
namespace FourColor
open Equiv Equiv.Perm
namespace Hypermap
variable {D : Type*} [DecidableEq D] (G : Hypermap D) (z : D)
abbrev Walkup (_G : Hypermap D) (z : D) : Type _ := {x : D // x ≠ z}
def walkupE : Hypermap (Walkup G z) where
  edge := (skip G.node z * skip G.face z)⁻¹
  node := skip G.node z
  face := skip G.face z
  node_face_edge := mul_inv_cancel _
@[simp] theorem walkupE_node : (G.walkupE z).node = skip G.node z := rfl
@[simp] theorem walkupE_face : (G.walkupE z).face = skip G.face z := rfl
@[simp] theorem walkupE_edge_def :
    (G.walkupE z).edge = (skip G.node z * skip G.face z)⁻¹ := rfl
def walkupN : Hypermap (Walkup G z) := (G.permN.walkupE z).permF
def walkupF : Hypermap (Walkup G z) := (G.permF.walkupE z).permN
@[simp] theorem walkupN_edge : (G.walkupN z).edge = skip G.edge z := rfl
@[simp] theorem walkupN_face : (G.walkupN z).face = skip G.face z := rfl
@[simp] theorem walkupF_edge : (G.walkupF z).edge = skip G.edge z := rfl
@[simp] theorem walkupF_node : (G.walkupF z).node = skip G.node z := rfl
def skipEdgeFun (G : Hypermap D) (z x : D) : D :=
  if G.edge z = z then G.edge x
  else if G.face (G.edge x) = z then G.edge z
  else if G.edge x = z then G.edge (G.node z)
  else G.edge x
theorem skipEdgeFun_ne {x : D} (hx : x ≠ z) : skipEdgeFun G z x ≠ z := by
  unfold skipEdgeFun
  split
  · rename_i hez
    exact fun h => hx (G.edge.injective (h.trans hez.symm))
  · rename_i hez
    split
    · exact hez
    · rename_i h1
      split
      · rename_i h2
        intro hcon
        have hk : G.edge (G.node (G.face z)) = z := G.faceK z
        have hn : G.node z = G.node (G.face z) := G.edge.injective (hcon.trans hk.symm)
        have hfz : z = G.face z := G.node.injective hn
        exact h1 (by rw [h2, ← hfz])
      · rename_i h2
        exact h2
private theorem skipFun_eq_of (f : Perm D) (z y : D) (h : f y = z) :
    skipFun f z y = f z := by simp [skipFun, h]
private theorem skipFun_ne_of (f : Perm D) (z y : D) (h : f y ≠ z) :
    skipFun f z y = f y := by simp [skipFun, h]
theorem walkupE_edge_val (u : Walkup G z) :
    ((G.walkupE z).edge u).val = skipEdgeFun G z u.val := by
  obtain ⟨x, hx⟩ := u
  have key : skipFun G.node z (skipFun G.face z (skipEdgeFun G z x)) = x := by
    by_cases hez : G.edge z = z
    · have hwx : skipEdgeFun G z x = G.edge x := by
        simp only [skipEdgeFun]; rw [if_pos hez]
      by_cases h1 : G.face (G.edge x) = z
      · have hnz : G.node z = x := by
          have h := G.edgeK x; rwa [h1] at h
        have hnfz : G.node (G.face z) = z := by
          have h := G.edgeK z; rwa [hez] at h
        rw [hwx, skipFun_eq_of _ _ _ h1, skipFun_eq_of _ _ _ hnfz, hnz]
      · rw [hwx, skipFun_ne_of _ _ _ h1, skipFun_ne_of _ _ _ (by rw [G.edgeK]; exact hx),
          G.edgeK]
    · by_cases h1 : G.face (G.edge x) = z
      · have hnz : G.node z = x := by
          have h := G.edgeK x; rwa [h1] at h
        have hwx : skipEdgeFun G z x = G.edge z := by
          simp only [skipEdgeFun]; rw [if_neg hez, if_pos h1]
        have hfez : G.face (G.edge z) ≠ z := by
          intro hcon
          have hnzz : G.node z = z := by
            have h := G.edgeK z; rwa [hcon] at h
          exact hx (by rw [← hnz, hnzz])
        rw [hwx, skipFun_ne_of _ _ _ hfez, skipFun_eq_of _ _ _ (G.edgeK z), hnz]
      · by_cases h2 : G.edge x = z
        · have hwx : skipEdgeFun G z x = G.edge (G.node z) := by
            simp only [skipEdgeFun]
            rw [if_neg hez, if_neg h1, if_pos h2]
          have hnfz : G.node (G.face z) ≠ z := by
            intro hcon
            have h := G.faceK z
            rw [hcon] at h
            exact hez h
          have hval : G.node (G.face z) = x := by
            apply G.edge.injective
            rw [G.faceK, h2]
          rw [hwx, skipFun_eq_of _ _ _ (G.nodeK z), skipFun_ne_of _ _ _ hnfz, hval]
        · have hwx : skipEdgeFun G z x = G.edge x := by
            simp only [skipEdgeFun]
            rw [if_neg hez, if_neg h1, if_neg h2]
          rw [hwx, skipFun_ne_of _ _ _ h1, skipFun_ne_of _ _ _ (by rw [G.edgeK]; exact hx),
            G.edgeK]
  have hmul : (skip G.node z * skip G.face z) ⟨skipEdgeFun G z x, skipEdgeFun_ne G z hx⟩
      = ⟨x, hx⟩ := Subtype.ext (by simpa using key)
  calc ((G.walkupE z).edge ⟨x, hx⟩).val
      = ((skip G.node z * skip G.face z)⁻¹ ⟨x, hx⟩).val := rfl
    _ = skipEdgeFun G z x := by rw [← hmul]; simp
omit [DecidableEq D] in
theorem card_walkup [Finite D] : Nat.card D = Nat.card (Walkup G z) + 1 := by
  have hbij : Function.Bijective (fun o : Option (Walkup G z) => o.elim z Subtype.val) := by
    constructor
    · rintro (_ | a) (_ | b) hab
      · rfl
      · exact absurd hab.symm b.2
      · exact absurd hab a.2
      · exact congrArg some (Subtype.ext hab)
    · intro x
      by_cases hx : x = z
      · exact ⟨none, hx.symm⟩
      · exact ⟨some ⟨x, hx⟩, rfl⟩
  have hcard := Nat.card_eq_of_bijective _ hbij
  rw [Finite.card_option] at hcard
  omega
theorem skipEdgeFun_of_glink (hz : G.GLink z z) {x : D} (hx : x ≠ z) :
    skipEdgeFun G z x = skipFun G.edge z x := by
  by_cases hez : G.edge z = z
  · have hne : G.edge x ≠ z := fun hc => hx (G.edge.injective (hc.trans hez.symm))
    rw [skipEdgeFun, if_pos hez, skipFun_ne_of G.edge z x hne]
  · rcases hz with h | h | h
    · exact absurd h.symm hez
    · have hnz : G.node z = z := h.symm
      have hfe : G.face (G.edge x) ≠ z := by
        intro hc
        have hk := G.edgeK x
        rw [hc, hnz] at hk
        exact hx hk.symm
      rw [skipEdgeFun, if_neg hez, if_neg hfe, hnz]
      rfl
    · have hfz : G.face z = z := h.symm
      have hiff : G.face (G.edge x) = z ↔ G.edge x = z :=
        ⟨fun hc => G.face.injective (hc.trans hfz.symm), fun hc => by rw [hc, hfz]⟩
      rw [skipEdgeFun, if_neg hez]
      by_cases hex : G.edge x = z
      · rw [if_pos (hiff.mpr hex), skipFun_eq_of G.edge z x hex]
      · rw [if_neg (fun hc => hex (hiff.mp hc)), if_neg hex, skipFun_ne_of G.edge z x hex]
theorem walkupE_edge_of_glink (hz : G.GLink z z) :
    (G.walkupE z).edge = skip G.edge z := by
  refine Equiv.ext fun u => Subtype.ext ?_
  rw [walkupE_edge_val, skip_val, skipEdgeFun_of_glink G z hz u.2]
omit [DecidableEq D] in
theorem edge_ne_of_not_glink (hz : ¬ G.GLink z z) : G.edge z ≠ z :=
  fun h => hz (Or.inl h.symm)
omit [DecidableEq D] in
theorem node_ne_of_not_glink (hz : ¬ G.GLink z z) : G.node z ≠ z :=
  fun h => hz (Or.inr (Or.inl h.symm))
omit [DecidableEq D] in
theorem face_ne_of_not_glink (hz : ¬ G.GLink z z) : G.face z ≠ z :=
  fun h => hz (Or.inr (Or.inr h.symm))
omit [DecidableEq D] in
theorem edge_node_ne_of_not_glink (hz : ¬ G.GLink z z) : G.edge (G.node z) ≠ z := by
  intro h
  have hk : G.face (G.edge (G.node z)) = z := G.nodeK z
  rw [h] at hk
  exact face_ne_of_not_glink G z hz hk
theorem walkupE_edge_eq_swap_mul (hz : ¬ G.GLink z z) :
    (G.walkupE z).edge
      = Equiv.swap (⟨G.edge z, edge_ne_of_not_glink G z hz⟩ : Walkup G z)
          ⟨G.edge (G.node z), edge_node_ne_of_not_glink G z hz⟩ * skip G.edge z := by
  have hez := edge_ne_of_not_glink G z hz
  have hnz := node_ne_of_not_glink G z hz
  have hfz := face_ne_of_not_glink G z hz
  have henz := edge_node_ne_of_not_glink G z hz
  set A : Walkup G z := ⟨G.edge z, hez⟩ with hA
  set B : Walkup G z := ⟨G.edge (G.node z), henz⟩ with hB
  have hAB : A ≠ B := fun h => hnz (G.edge.injective (congrArg Subtype.val h)).symm
  refine Equiv.ext fun u => Subtype.ext ?_
  obtain ⟨x, hx⟩ := u
  rw [walkupE_edge_val]
  by_cases hxe : G.edge x = z
  · have hfe : G.face (G.edge x) ≠ z := by rw [hxe]; exact hfz
    have hskip : skip G.edge z ⟨x, hx⟩ = A := Subtype.ext (skip_val_of_eq hxe)
    rw [Perm.mul_apply, hskip, Equiv.swap_apply_left, skipEdgeFun,
      if_neg hez, if_neg hfe, if_pos hxe]
  · by_cases hxn : x = G.node z
    · have hfe : G.face (G.edge x) = z := by rw [hxn, G.nodeK]
      have hskip : skip G.edge z ⟨x, hx⟩ = B := by
        refine Subtype.ext ?_
        rw [skip_val_of_ne hxe]
        exact congrArg G.edge hxn
      rw [Perm.mul_apply, hskip, Equiv.swap_apply_right, skipEdgeFun,
        if_neg hez, if_pos hfe]
    · have hfe : G.face (G.edge x) ≠ z := by
        intro h
        exact hxn (by rw [← G.edgeK x, h])
      have hval : (skip G.edge z ⟨x, hx⟩).val = G.edge x := skip_val_of_ne hxe
      have hne : skip G.edge z ⟨x, hx⟩ ≠ A := by
        intro h
        exact hx (G.edge.injective (by rw [← hval, h] : G.edge x = G.edge z))
      have hne' : skip G.edge z ⟨x, hx⟩ ≠ B := by
        intro h
        exact hxn (G.edge.injective (by rw [← hval, h] : G.edge x = G.edge (G.node z)))
      rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne hne', skip_val_of_ne hxe,
        skipEdgeFun, if_neg hez, if_neg hfe, if_neg hxe]
theorem sameCycle_skip_edge_swap_iff [Finite D] (hz : ¬ G.GLink z z) :
    (skip G.edge z).SameCycle (⟨G.edge z, edge_ne_of_not_glink G z hz⟩ : Walkup G z)
        ⟨G.edge (G.node z), edge_node_ne_of_not_glink G z hz⟩
      ↔ G.CEdge z (G.node z) := by
  rw [sameCycle_skip]
  show G.edge.SameCycle (G.edge z) (G.edge (G.node z)) ↔ _
  rw [Equiv.Perm.sameCycle_apply_left, Equiv.Perm.sameCycle_apply_right]
theorem cycleCount_walkupE_edge_of_glink [Finite D] (hz : G.GLink z z) :
    (if G.edge z = z then 2 else 1) + cycleCount (G.walkupE z).edge
      = cycleCount G.edge + 1 := by
  rw [walkupE_edge_of_glink G z hz]
  have h := cycleCount_skip G.edge z
  by_cases hez : G.edge z = z
  · rw [if_pos hez] at h ⊢
    omega
  · rw [if_neg hez] at h ⊢
    omega
omit [DecidableEq D] in
theorem edge_ne_edge_node_of_not_glink (hz : ¬ G.GLink z z) :
    (⟨G.edge z, edge_ne_of_not_glink G z hz⟩ : Walkup G z)
      ≠ ⟨G.edge (G.node z), edge_node_ne_of_not_glink G z hz⟩ :=
  fun h => node_ne_of_not_glink G z hz
    (G.edge.injective (congrArg Subtype.val h)).symm
theorem cycleCount_walkupE_edge_of_cross [Fintype D] (hz : ¬ G.GLink z z)
    (hcross : G.CEdge z (G.node z)) :
    cycleCount (G.walkupE z).edge = cycleCount G.edge + 1 := by
  rw [walkupE_edge_eq_swap_mul G z hz,
    cycleCount_swap_mul_of_sameCycle _ (edge_ne_edge_node_of_not_glink G z hz)
      ((sameCycle_skip_edge_swap_iff G z hz).mpr hcross),
    cycleCount_skip_of_ne (edge_ne_of_not_glink G z hz)]
theorem cycleCount_walkupE_edge_of_not_cross [Fintype D] (hz : ¬ G.GLink z z)
    (hcross : ¬ G.CEdge z (G.node z)) :
    cycleCount (G.walkupE z).edge + 1 = cycleCount G.edge := by
  rw [walkupE_edge_eq_swap_mul G z hz,
    cycleCount_swap_mul_of_not_sameCycle _ (edge_ne_edge_node_of_not_glink G z hz)
      (fun h => hcross ((sameCycle_skip_edge_swap_iff G z hz).mp h)),
    cycleCount_skip_of_ne (edge_ne_of_not_glink G z hz)]
open scoped Classical in
theorem cycleCount_walkupE_edge [Fintype D] :
    (if G.GLink z z then (if G.edge z = z then 2 else 1)
      else if G.CEdge z (G.node z) then 0 else 2)
      + cycleCount (G.walkupE z).edge = cycleCount G.edge + 1 := by
  by_cases hz : G.GLink z z
  · rw [if_pos hz]
    exact cycleCount_walkupE_edge_of_glink G z hz
  · rw [if_neg hz]
    by_cases hcross : G.CEdge z (G.node z)
    · rw [if_pos hcross, Nat.zero_add, cycleCount_walkupE_edge_of_cross G z hz hcross]
    · have h := cycleCount_walkupE_edge_of_not_cross G z hz hcross
      rw [if_neg hcross]
      omega
theorem isDeletion_clink : IsDeletion G.Clink z (G.walkupE z).Clink where
  sound := by
    rintro u v (h | h)
    · by_cases hv : G.node v.val = z
      · have hu : u.val = G.node z := (congrArg Subtype.val h).trans (skip_val_of_eq hv)
        refine Relation.EqvGen.trans _ z _ (Relation.EqvGen.rel _ _ ?_)
          (Relation.EqvGen.rel _ _ (Or.inl hv.symm))
        rw [hu]; exact G.clink_node z
      · exact Relation.EqvGen.rel _ _
          (Or.inl ((congrArg Subtype.val h).trans (skip_val_of_ne hv)))
    · by_cases hu : G.face u.val = z
      · have hv : v.val = G.face z :=
          (congrArg Subtype.val h).symm.trans (skip_val_of_eq hu)
        exact Relation.EqvGen.trans _ z _ (Relation.EqvGen.rel _ _ (Or.inr hu))
          (Relation.EqvGen.rel _ _ (Or.inr hv.symm))
      · exact Relation.EqvGen.rel _ _
          (Or.inr ((skip_val_of_ne hu).symm.trans (congrArg Subtype.val h)))
  complete := by
    rintro u v (h | h)
    · have hv : G.node v.val ≠ z := fun hc => u.2 (h.trans hc)
      exact Relation.EqvGen.rel _ _
        (Or.inl (Subtype.ext (h.trans (skip_val_of_ne hv).symm)))
    · have hu : G.face u.val ≠ z := fun hc => v.2 (h.symm.trans hc)
      exact Relation.EqvGen.rel _ _
        (Or.inr (Subtype.ext ((skip_val_of_ne hu).trans h)))
omit [DecidableEq D] in
theorem compCount_eq_card_compSetoid (G : Hypermap D) :
    G.compCount = Nat.card (Quotient (compSetoid G.Clink)) := by
  have h : G.gcompSetoid = compSetoid G.Clink :=
    Setoid.ext fun x y => (G.eqvGen_clink_iff_glink x y).symm
  rw [compCount, h]
omit [DecidableEq D] in
theorem attached_clink_cases {u : Walkup G z} (hu : Attached G.Clink z u.val) :
    u.val = G.face (G.edge z) ∨ u.val = G.face z ∨ u.val = G.node z
      ∨ G.face u.val = z := by
  rcases hu with (h | h) | (h | h)
  · exact Or.inl (G.node.injective ((G.edgeK z).trans h)).symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
theorem clink_walkupE_node {hnz : G.node z ≠ z} {hfez : G.face (G.edge z) ≠ z} :
    (G.walkupE z).Clink ⟨G.node z, hnz⟩ ⟨G.face (G.edge z), hfez⟩ :=
  Or.inl (Subtype.ext (skip_val_of_eq (G.edgeK z)).symm)
theorem clink_walkupE_face {u : Walkup G z} (hu : G.face u.val = z)
    {hfz : G.face z ≠ z} : (G.walkupE z).Clink u ⟨G.face z, hfz⟩ :=
  Or.inr (Subtype.ext (skip_val_of_eq hu))
omit [DecidableEq D] in
theorem face_edge_ne_of_not_glink (hz : ¬ G.GLink z z) : G.face (G.edge z) ≠ z := by
  intro h
  have hk := G.edgeK z
  rw [h] at hk
  exact node_ne_of_not_glink G z hz hk
def ZBarb : Prop := G.edge z = z ∧ G.node z = z ∧ G.face z = z
omit [DecidableEq D] in
theorem zBarb_of_face_eq_of_node_eq (hn : G.node z = z) (hf : G.face z = z) :
    G.ZBarb z := by
  refine ⟨?_, hn, hf⟩
  have h := G.nodeK z
  rw [hn] at h
  exact G.face.injective (h.trans hf.symm)
theorem compCount_walkupE_of_barb [Finite D] (h : G.ZBarb z) :
    G.compCount = (G.walkupE z).compCount + 1 := by
  obtain ⟨he, hn, hf⟩ := h
  rw [compCount_eq_card_compSetoid, compCount_eq_card_compSetoid]
  refine Deletion.card_comp_of_isolated ?_ (isDeletion_clink G z)
  intro y hy
  rcases hy with (hc | hc) | (hc | hc)
  · exact G.node.injective (hc.symm.trans hn.symm)
  · exact hc.symm.trans hf
  · exact hc.trans hn
  · exact G.face.injective (hc.trans hf.symm)
theorem compCount_walkupE_of_glink [Finite D] (hz : G.GLink z z)
    (hbarb : ¬ G.ZBarb z) : G.compCount = (G.walkupE z).compCount := by
  rw [compCount_eq_card_compSetoid, compCount_eq_card_compSetoid]
  by_cases hfz : G.face z = z
  · have hnz : G.node z ≠ z := fun hn => hbarb (zBarb_of_face_eq_of_node_eq G z hn hfz)
    refine Deletion.card_comp_of_attached_single (isDeletion_clink G z)
      (a := ⟨G.node z, hnz⟩) (Or.inr (Or.inl rfl)) ?_
    intro u hu
    rcases attached_clink_cases G z hu with h | h | h | h
    · have hfez : G.face (G.edge z) ≠ z := fun hc => u.2 (h.trans hc)
      rw [show u = (⟨G.face (G.edge z), hfez⟩ : Walkup G z) from Subtype.ext h]
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (clink_walkupE_node G z))
    · exact absurd (h.trans hfz) u.2
    · rw [show u = (⟨G.node z, hnz⟩ : Walkup G z) from Subtype.ext h]
      exact Relation.EqvGen.refl _
    · exact absurd (G.face.injective (h.trans hfz.symm)) u.2
  · refine Deletion.card_comp_of_attached_single (isDeletion_clink G z)
      (a := ⟨G.face z, hfz⟩) (Or.inl (Or.inr rfl)) ?_
    intro u hu
    rcases attached_clink_cases G z hu with h | h | h | h
    · rcases hz with he | hn | hf
      · rw [show u = (⟨G.face z, hfz⟩ : Walkup G z) from Subtype.ext (by rw [h, ← he])]
        exact Relation.EqvGen.refl _
      · exact absurd (h.trans (G.node.injective ((G.edgeK z).trans hn))) u.2
      · exact absurd hf.symm hfz
    · rw [show u = (⟨G.face z, hfz⟩ : Walkup G z) from Subtype.ext h]
      exact Relation.EqvGen.refl _
    · rcases hz with he | hn | hf
      · have hnfz : G.node (G.face z) = z := by
          have hk := G.edgeK z
          rw [← he] at hk
          exact hk
        rw [show u = (⟨G.node z, fun hn => u.2 (h.trans hn)⟩ : Walkup G z) from
          Subtype.ext h]
        refine Relation.EqvGen.rel _ _ (Or.inl (Subtype.ext ?_))
        exact (skip_val_of_eq (u := (⟨G.face z, hfz⟩ : Walkup G z)) hnfz).symm
      · exact absurd (h.trans hn.symm) u.2
      · exact absurd hf.symm hfz
    · exact Relation.EqvGen.rel _ _ (clink_walkupE_face G z h)
theorem compCount_walkupE_of_not_glink [Finite D] (hz : ¬ G.GLink z z) :
    G.compCount = Nat.card (Quotient (Setoid.adjoin
      (compSetoid (G.walkupE z).Clink)
      ⟨G.face (G.edge z), face_edge_ne_of_not_glink G z hz⟩
      ⟨G.face z, face_ne_of_not_glink G z hz⟩)) := by
  rw [compCount_eq_card_compSetoid]
  refine Deletion.card_comp_of_attached (isDeletion_clink G z)
    (Or.inl (Or.inl (G.edgeK z).symm)) (Or.inl (Or.inr rfl)) ?_
  intro u hu
  rcases attached_clink_cases G z hu with h | h | h | h
  · refine Or.inl ?_
    rw [show u = (⟨G.face (G.edge z), face_edge_ne_of_not_glink G z hz⟩ : Walkup G z) from
      Subtype.ext h]
    exact Relation.EqvGen.refl _
  · refine Or.inr ?_
    rw [show u = (⟨G.face z, face_ne_of_not_glink G z hz⟩ : Walkup G z) from Subtype.ext h]
    exact Relation.EqvGen.refl _
  · refine Or.inl ?_
    rw [(Subtype.ext h : u = (⟨G.node z, node_ne_of_not_glink G z hz⟩ : Walkup G z))]
    exact Relation.EqvGen.rel _ _ (clink_walkupE_node G z)
  · exact Or.inr (Relation.EqvGen.rel _ _ (clink_walkupE_face G z h))
def Disconnected : Prop := G.compCount < (G.walkupE z).compCount
theorem compCount_walkupE_of_not_glink_of_not_eqvGen [Finite D] (hz : ¬ G.GLink z z)
    (h : ¬ Relation.EqvGen (G.walkupE z).Clink
      ⟨G.face (G.edge z), face_edge_ne_of_not_glink G z hz⟩
      ⟨G.face z, face_ne_of_not_glink G z hz⟩) :
    G.compCount + 1 = (G.walkupE z).compCount := by
  rw [compCount_walkupE_of_not_glink G z hz, compCount_eq_card_compSetoid,
    ← Setoid.card_quotient_adjoin_of_not (r := compSetoid (G.walkupE z).Clink) h]
theorem compCount_walkupE_of_not_glink_of_eqvGen [Finite D] (hz : ¬ G.GLink z z)
    (h : Relation.EqvGen (G.walkupE z).Clink
      ⟨G.face (G.edge z), face_edge_ne_of_not_glink G z hz⟩
      ⟨G.face z, face_ne_of_not_glink G z hz⟩) :
    G.compCount = (G.walkupE z).compCount := by
  rw [compCount_walkupE_of_not_glink G z hz, compCount_eq_card_compSetoid,
    Setoid.adjoin_eq_self_of (r := compSetoid (G.walkupE z).Clink) h]
theorem eqvGen_clink_walkupE_of_not_cross [Fintype D] (hz : ¬ G.GLink z z)
    (hcross : ¬ G.CEdge z (G.node z)) :
    Relation.EqvGen (G.walkupE z).Clink
      ⟨G.face (G.edge z), face_edge_ne_of_not_glink G z hz⟩
      ⟨G.face z, face_ne_of_not_glink G z hz⟩ := by
  have hez := edge_ne_of_not_glink G z hz
  have henz := edge_node_ne_of_not_glink G z hz
  set A : Walkup G z := ⟨G.edge z, hez⟩ with hA
  set B : Walkup G z := ⟨G.edge (G.node z), henz⟩ with hB
  have hmerge : (G.walkupE z).edge.SameCycle A B := by
    rw [walkupE_edge_eq_swap_mul G z hz,
      sameCycle_swap_mul_iff _ (edge_ne_edge_node_of_not_glink G z hz)]
    exact fun h => hcross ((sameCycle_skip_edge_swap_iff G z hz).mp h)
  have hAB : Relation.EqvGen (G.walkupE z).Clink A B :=
    ((G.walkupE z).eqvGen_clink_iff_glink A B).mpr
      ((G.walkupE z).eqvGen_glink_of_sameCycle_edge hmerge)
  have hAa : (G.walkupE z).Clink A ⟨G.face (G.edge z), face_edge_ne_of_not_glink G z hz⟩ :=
    Or.inr (Subtype.ext (skip_val_of_ne (u := A) (face_edge_ne_of_not_glink G z hz)))
  have hBb : (G.walkupE z).Clink B ⟨G.face z, face_ne_of_not_glink G z hz⟩ :=
    Or.inr (Subtype.ext (skip_val_of_eq (u := B) (G.nodeK z)))
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hAa))
    (Relation.EqvGen.trans _ _ _ hAB (Relation.EqvGen.rel _ _ hBb))
theorem not_glink_and_cross_of_disconnected [Fintype D] (h : G.Disconnected z) :
    ¬ G.GLink z z ∧ G.CEdge z (G.node z) := by
  by_cases hz : G.GLink z z
  · by_cases hbarb : G.ZBarb z
    · exact absurd (compCount_walkupE_of_barb G z hbarb) (by
        simp only [Disconnected] at h; omega)
    · exact absurd (compCount_walkupE_of_glink G z hz hbarb) (by
        simp only [Disconnected] at h; omega)
  · refine ⟨hz, ?_⟩
    by_contra hcross
    exact absurd (compCount_walkupE_of_not_glink_of_eqvGen G z hz
      (eqvGen_clink_walkupE_of_not_cross G z hz hcross)) (by
        simp only [Disconnected] at h; omega)
open scoped Classical in
noncomputable def zComp (b : Prop) : ℕ :=
  if G.GLink z z then (if G.ZBarb z then 2 else 1) else if b then 0 else 1
theorem compCount_walkupE [Fintype D] :
    G.zComp z (G.Disconnected z) + (G.walkupE z).compCount = G.compCount + 1 := by
  simp only [zComp]
  by_cases hz : G.GLink z z
  · have hnd : ¬ G.Disconnected z := fun hd => (not_glink_and_cross_of_disconnected G z hd).1 hz
    rw [if_pos hz]
    by_cases hbarb : G.ZBarb z
    · rw [if_pos hbarb, compCount_walkupE_of_barb G z hbarb]
      omega
    · rw [if_neg hbarb, compCount_walkupE_of_glink G z hz hbarb]
      omega
  · rw [if_neg hz]
    by_cases hcon : Relation.EqvGen (G.walkupE z).Clink
        ⟨G.face (G.edge z), face_edge_ne_of_not_glink G z hz⟩
        ⟨G.face z, face_ne_of_not_glink G z hz⟩
    · have he := compCount_walkupE_of_not_glink_of_eqvGen G z hz hcon
      have hnd : ¬ G.Disconnected z := by simp only [Disconnected]; omega
      rw [if_neg hnd]
      omega
    · have he := compCount_walkupE_of_not_glink_of_not_eqvGen G z hz hcon
      have hd : G.Disconnected z := by simp only [Disconnected]; omega
      rw [if_pos hd]
      omega
omit [DecidableEq D] in
theorem zBarb_of_edge_eq_of_node_eq (he : G.edge z = z) (hn : G.node z = z) :
    G.ZBarb z := by
  refine ⟨he, hn, ?_⟩
  have h := G.edgeK z
  rw [he] at h
  exact G.node.injective (h.trans hn.symm)
omit [DecidableEq D] in
theorem zBarb_of_edge_eq_of_face_eq (he : G.edge z = z) (hf : G.face z = z) :
    G.ZBarb z := by
  refine ⟨he, ?_, hf⟩
  have h := G.edgeK z
  rw [he, hf] at h
  exact h
theorem two_mul_zComp_add_eulerLhs [Fintype D] :
    2 * G.zComp z (G.Disconnected z) + (G.walkupE z).EulerLhs = G.EulerLhs + 1 := by
  have hcard := card_walkup G z
  have hcomp := compCount_walkupE G z
  simp only [EulerLhs]
  omega
theorem two_mul_zComp_add_eulerRhs [Fintype D] :
    2 * G.zComp z (G.CEdge z (G.node z)) + (G.walkupE z).EulerRhs = G.EulerRhs + 1 := by
  have hnode := cycleCount_skip G.node z
  have hface := cycleCount_skip G.face z
  simp only [EulerRhs, zComp, walkupE_node, walkupE_face]
  by_cases hz : G.GLink z z
  · rw [if_pos hz]
    have hedge := cycleCount_walkupE_edge_of_glink G z hz
    by_cases hbarb : G.ZBarb z
    · obtain ⟨he, hn, hf⟩ := id hbarb
      rw [if_pos hbarb]
      rw [if_pos he] at hedge
      rw [if_pos hn] at hnode
      rw [if_pos hf] at hface
      omega
    · rw [if_neg hbarb]
      have h1 : G.edge z = z ∨ G.node z = z ∨ G.face z = z := by
        rcases hz with h | h | h
        exacts [Or.inl h.symm, Or.inr (Or.inl h.symm), Or.inr (Or.inr h.symm)]
      rcases h1 with he | hn | hf
      · have hn' : G.node z ≠ z := fun h => hbarb (zBarb_of_edge_eq_of_node_eq G z he h)
        have hf' : G.face z ≠ z := fun h => hbarb (zBarb_of_edge_eq_of_face_eq G z he h)
        rw [if_pos he] at hedge
        rw [if_neg hn'] at hnode
        rw [if_neg hf'] at hface
        omega
      · have he' : G.edge z ≠ z := fun h => hbarb (zBarb_of_edge_eq_of_node_eq G z h hn)
        have hf' : G.face z ≠ z := fun h => hbarb (zBarb_of_face_eq_of_node_eq G z hn h)
        rw [if_neg he'] at hedge
        rw [if_pos hn] at hnode
        rw [if_neg hf'] at hface
        omega
      · have he' : G.edge z ≠ z := fun h => hbarb (zBarb_of_edge_eq_of_face_eq G z h hf)
        have hn' : G.node z ≠ z := fun h => hbarb (zBarb_of_face_eq_of_node_eq G z h hf)
        rw [if_neg he'] at hedge
        rw [if_neg hn'] at hnode
        rw [if_pos hf] at hface
        omega
  · rw [if_neg hz]
    rw [if_neg (node_ne_of_not_glink G z hz)] at hnode
    rw [if_neg (face_ne_of_not_glink G z hz)] at hface
    by_cases hcross : G.CEdge z (G.node z)
    · rw [if_pos hcross]
      have hedge := cycleCount_walkupE_edge_of_cross G z hz hcross
      omega
    · rw [if_neg hcross]
      have hedge := cycleCount_walkupE_edge_of_not_cross G z hz hcross
      omega
theorem zComp_cross_le_zComp_disconnected [Fintype D] :
    G.zComp z (G.CEdge z (G.node z)) ≤ G.zComp z (G.Disconnected z) := by
  simp only [zComp]
  by_cases hz : G.GLink z z
  · rw [if_pos hz, if_pos hz]
  · rw [if_neg hz, if_neg hz]
    by_cases hd : G.Disconnected z
    · rw [if_pos hd, if_pos (not_glink_and_cross_of_disconnected G z hd).2]
    · rw [if_neg hd]
      by_cases hc : G.CEdge z (G.node z)
      · rw [if_pos hc]
        omega
      · rw [if_neg hc]
theorem genus_walkupE_le [Fintype D] : (G.walkupE z).genus ≤ G.genus := by
  have hl := two_mul_zComp_add_eulerLhs G z
  have hr := two_mul_zComp_add_eulerRhs G z
  have hle := zComp_cross_le_zComp_disconnected G z
  simp only [genus]
  omega
theorem genus_walkupE_eq [Fintype D] (h : G.GLink z z ∨ ¬ G.CEdge z (G.node z)) :
    (G.walkupE z).genus = G.genus := by
  have hl := two_mul_zComp_add_eulerLhs G z
  have hr := two_mul_zComp_add_eulerRhs G z
  have heq : G.zComp z (G.CEdge z (G.node z)) = G.zComp z (G.Disconnected z) := by
    simp only [zComp]
    rcases h with hz | hc
    · rw [if_pos hz, if_pos hz]
    · have hd : ¬ G.Disconnected z := fun hd =>
        hc (not_glink_and_cross_of_disconnected G z hd).2
      by_cases hz : G.GLink z z
      · rw [if_pos hz, if_pos hz]
      · rw [if_neg hz, if_neg hz, if_neg hc, if_neg hd]
  simp only [genus]
  omega
theorem planar_walkupE [Fintype D] (h : G.Planar) : (G.walkupE z).Planar := by
  have := genus_walkupE_le G z
  simp only [Planar] at h ⊢
  omega
theorem evenGenus_walkupE [Fintype D] (h : (G.walkupE z).EvenGenus) : G.EvenGenus := by
  have hl := two_mul_zComp_add_eulerLhs G z
  have hr := two_mul_zComp_add_eulerRhs G z
  have hle := zComp_cross_le_zComp_disconnected G z
  simp only [EvenGenus, genus] at h ⊢
  omega
@[simp] theorem walkupN_node :
    (G.walkupN z).node = (skip G.face z * skip G.edge z)⁻¹ := rfl
@[simp] theorem walkupF_face :
    (G.walkupF z).face = (skip G.edge z * skip G.node z)⁻¹ := rfl
theorem clink_walkupE_of_clink {u v : Walkup G z} (h : G.Clink u.val v.val) :
    (G.walkupE z).Clink u v := by
  rcases h with h | h
  · have hv : G.node v.val ≠ z := fun hc => u.2 (h.trans hc)
    exact Or.inl (Subtype.ext (h.trans (skip_val_of_ne hv).symm))
  · have hu : G.face u.val ≠ z := fun hc => v.2 (h.symm.trans hc)
    exact Or.inr (Subtype.ext ((skip_val_of_ne hu).trans h))
theorem clink_walkupN_of_clink {u v : Walkup G z} (hv : v.val ≠ G.face z)
    (h : G.Clink u.val v.val) : (G.walkupN z).Clink u v := by
  rcases h with h | h
  · refine Or.inl ?_
    have hfe : G.face (G.edge u.val) = v.val := G.node.injective ((G.edgeK u.val).trans h)
    have heu : G.edge u.val ≠ z := fun hc => hv (by rw [← hfe, hc])
    have h1 : ((skip G.edge z) u).val = G.edge u.val := skip_val_of_ne heu
    have h2 : G.face ((skip G.edge z) u).val ≠ z := by rw [h1, hfe]; exact v.2
    have key : (skip G.face z * skip G.edge z) u = v :=
      Subtype.ext (by rw [Perm.mul_apply, skip_val_of_ne h2, h1, hfe])
    rw [walkupN_node, ← key]
    simp
  · have hu : G.face u.val ≠ z := fun hc => v.2 (h.symm.trans hc)
    exact Or.inr (Subtype.ext ((skip_val_of_ne hu).trans h))
theorem clink_walkupF_of_clink {u v : Walkup G z} (hv : v.val ≠ G.face (G.edge z))
    (h : G.Clink u.val v.val) : (G.walkupF z).Clink u v := by
  rcases h with h | h
  · have hv' : G.node v.val ≠ z := fun hc => u.2 (h.trans hc)
    exact Or.inl (Subtype.ext (h.trans (skip_val_of_ne hv').symm))
  · refine Or.inr ?_
    have hen : G.edge (G.node v.val) = u.val := G.face.injective ((G.nodeK v.val).trans h.symm)
    have hnv : G.node v.val ≠ z := by
      intro hc
      refine hv ?_
      have h0 : G.face (G.edge (G.node v.val)) = v.val := G.nodeK v.val
      rw [hc] at h0
      exact h0.symm
    have h1 : ((skip G.node z) v).val = G.node v.val := skip_val_of_ne hnv
    have h2 : G.edge ((skip G.node z) v).val ≠ z := by rw [h1, hen]; exact u.2
    have key : (skip G.edge z * skip G.node z) v = u :=
      Subtype.ext (by rw [Perm.mul_apply, skip_val_of_ne h2, h1, hen])
    rw [walkupF_face, ← key]
    simp
omit [DecidableEq D] in
private theorem isChain_of_map {r : D → D → Prop} {s : Walkup G z → Walkup G z → Prop}
    {P : D → Prop} (hstep : ∀ u v : Walkup G z, P v.val → r u.val v.val → s u v)
    {l : List (Walkup G z)} (hP : ∀ u ∈ l.tail, P u.val)
    (h : List.IsChain r (l.map Subtype.val)) : List.IsChain s l := by
  induction l with
  | nil => exact List.IsChain.nil
  | cons u l ih =>
    match l with
    | [] => exact List.IsChain.singleton u
    | v :: l =>
      rw [List.map_cons, List.map_cons, List.isChain_cons_cons] at h
      refine List.IsChain.cons_cons ?_ (ih (fun w hw => hP w (List.mem_cons_of_mem _ hw)) ?_)
      · exact hstep u v (hP v List.mem_cons_self) h.1
      · rw [List.map_cons]; exact h.2
theorem isChain_clink_walkupE {l : List (Walkup G z)}
    (h : List.IsChain G.Clink (l.map Subtype.val)) :
    List.IsChain (G.walkupE z).Clink l :=
  isChain_of_map G z (P := fun _ => True) (fun _ _ _ hr => clink_walkupE_of_clink G z hr)
    (fun _ _ => trivial) h
theorem isChain_clink_walkupN {l : List (Walkup G z)}
    (hP : ∀ u ∈ l.tail, u.val ≠ G.face z)
    (h : List.IsChain G.Clink (l.map Subtype.val)) :
    List.IsChain (G.walkupN z).Clink l :=
  isChain_of_map G z (P := fun x => x ≠ G.face z)
    (fun _ _ hv hr => clink_walkupN_of_clink G z hv hr) hP h
theorem isChain_clink_walkupF {l : List (Walkup G z)}
    (hP : ∀ u ∈ l.tail, u.val ≠ G.face (G.edge z))
    (h : List.IsChain G.Clink (l.map Subtype.val)) :
    List.IsChain (G.walkupF z).Clink l :=
  isChain_of_map G z (P := fun x => x ≠ G.face (G.edge z))
    (fun _ _ hv hr => clink_walkupF_of_clink G z hv hr) hP h
theorem planar_walkupN [Fintype D] (h : G.Planar) : (G.walkupN z).Planar := by
  rw [walkupN, planar_permF]
  exact planar_walkupE G.permN z ((planar_permN G).mpr h)
theorem planar_walkupF [Fintype D] (h : G.Planar) : (G.walkupF z).Planar := by
  rw [walkupF, planar_permN]
  exact planar_walkupE G.permF z ((planar_permF G).mpr h)
theorem walkupN_node_eq_of {u : Walkup G z} (hnu : G.node u.val ≠ z)
    (heu : G.edge (G.node u.val) ≠ z) :
    (G.walkupN z).node u = ⟨G.node u.val, hnu⟩ := by
  have h1 : (skip G.face z * skip G.edge z) (⟨G.node u.val, hnu⟩ : Walkup G z) = u := by
    refine Subtype.ext ?_
    have h2 : ((skip G.edge z) (⟨G.node u.val, hnu⟩ : Walkup G z)).val = G.edge (G.node u.val) :=
      skip_val_of_ne heu
    have h3 : G.face ((skip G.edge z) (⟨G.node u.val, hnu⟩ : Walkup G z)).val ≠ z := by
      rw [h2, G.nodeK]
      exact u.2
    rw [Perm.mul_apply, skip_val_of_ne h3, h2, G.nodeK]
  rw [walkupN_node, Equiv.Perm.inv_eq_iff_eq]
  exact h1.symm
theorem walkupN_node_eq_jump {u v : Walkup G z} (h1 : G.edge u.val ≠ z)
    (h2 : G.face (G.edge u.val) = z) (h3 : v.val = G.face z) :
    (G.walkupN z).node v = u := by
  have h4 : (skip G.face z * skip G.edge z) u = v := by
    refine Subtype.ext ?_
    have h5 : ((skip G.edge z) u).val = G.edge u.val := skip_val_of_ne h1
    have h6 : G.face ((skip G.edge z) u).val = z := by rw [h5]; exact h2
    rw [Perm.mul_apply, skip_val_of_eq h6, h3]
  rw [walkupN_node, Equiv.Perm.inv_eq_iff_eq]
  exact h4.symm
theorem walkupN_node_eq_edge (hee : G.edge (G.edge z) = z) {v : Walkup G z}
    (h : G.node v.val = z) (hez : G.edge z ≠ z) :
    (G.walkupN z).node v = ⟨G.edge z, hez⟩ := by
  have hv : v.val = G.face (G.edge z) := by
    have hk : G.node (G.face (G.edge z)) = z := G.edgeK z
    exact G.node.injective (h.trans hk.symm)
  have h1 : (skip G.edge z (⟨G.edge z, hez⟩ : Walkup G z)).val = G.edge z :=
    skip_val_of_eq (u := (⟨G.edge z, hez⟩ : Walkup G z)) hee
  have h2 : G.face ((skip G.edge z) (⟨G.edge z, hez⟩ : Walkup G z)).val ≠ z := by
    rw [h1, ← hv]
    exact v.2
  have hkey : (skip G.face z * skip G.edge z) (⟨G.edge z, hez⟩ : Walkup G z) = v :=
    Subtype.ext (by rw [Perm.mul_apply, skip_val_of_ne h2, h1, ← hv])
  rw [walkupN_node, Equiv.Perm.inv_eq_iff_eq]
  exact hkey.symm
theorem walkupF_face_eq_jump {u v : Walkup G z} (h0 : G.node z ≠ z)
    (h1 : G.node v.val = z) (h2 : G.edge (G.node z) ≠ z)
    (h3 : u.val = G.edge (G.node z)) : (G.walkupF z).face u = v := by
  have h4 : (skip G.edge z * skip G.node z) v = u := by
    refine Subtype.ext ?_
    have h5 : ((skip G.node z) v).val = G.node z := skip_val_of_eq h1
    have h6 : G.edge ((skip G.node z) v).val ≠ z := by rw [h5]; exact h2
    rw [Perm.mul_apply, skip_val_of_ne h6, h5, h3]
  rw [walkupF_face, Equiv.Perm.inv_eq_iff_eq]
  exact h4.symm
end Hypermap
end FourColor
end

-- Euler
section
namespace FourColor
namespace Hypermap
universe u
private theorem evenGenus_of_card_le : ∀ (n : ℕ) {D : Type u} [Fintype D]
    (G : Hypermap D), Fintype.card D ≤ n → G.EvenGenus := by
  intro n
  induction n with
  | zero =>
    intro D _ G hn
    have hD : IsEmpty D := Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp hn)
    have hq : ∀ s : Setoid D, Nat.card (Quotient s) = 0 := fun s => by
      have : IsEmpty (Quotient s) :=
        ⟨fun q => Quotient.inductionOn q fun x => isEmptyElim x⟩
      exact Nat.card_of_isEmpty
    simp only [EvenGenus, genus, EulerLhs, EulerRhs, compCount, cycleCount, hq,
      Nat.card_of_isEmpty]
  | succ n ih =>
    intro D _ G hn
    classical
    rcases isEmpty_or_nonempty D with hD | hne
    · have hq : ∀ s : Setoid D, Nat.card (Quotient s) = 0 := fun s => by
        have : IsEmpty (Quotient s) :=
          ⟨fun q => Quotient.inductionOn q fun x => isEmptyElim x⟩
        exact Nat.card_of_isEmpty
      simp only [EvenGenus, genus, EulerLhs, EulerRhs, compCount, cycleCount, hq,
        Nat.card_of_isEmpty]
    · obtain ⟨z⟩ := hne
      refine evenGenus_walkupE G z (ih (G.walkupE z) ?_)
      have hcard := card_walkup G z
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
      omega
theorem evenGenus {D : Type u} [Fintype D] (G : Hypermap D) :
    G.EvenGenus :=
  evenGenus_of_card_le (Fintype.card D) G le_rfl
theorem eulerRhs_le_eulerLhs {D : Type u} [Fintype D] (G : Hypermap D) :
    G.EulerRhs ≤ G.EulerLhs := by
  have h := G.evenGenus
  simp only [EvenGenus] at h
  omega
theorem two_mul_genus {D : Type u} [Fintype D] (G : Hypermap D) :
    2 * G.genus = G.EulerLhs - G.EulerRhs := by
  have h := G.evenGenus
  simp only [EvenGenus] at h
  omega
end Hypermap
end FourColor
end

-- Geometry
section
namespace FourColor
open Equiv Equiv.Perm
variable {D D' : Type*}
def IsCyclicChain (e : D → D → Prop) (p : List D) : Prop :=
  List.IsChain e p ∧ ∀ x ∈ p.getLast?, ∀ y ∈ p.head?, e x y
@[simp] theorem isCyclicChain_nil (e : D → D → Prop) : IsCyclicChain e ([] : List D) := by
  simp [IsCyclicChain]
@[simp] theorem isCyclicChain_singleton {e : D → D → Prop} {x : D} :
    IsCyclicChain e [x] ↔ e x x := by
  simp [IsCyclicChain]
theorem IsCyclicChain.isChain {e : D → D → Prop} {p : List D} (h : IsCyclicChain e p) :
    List.IsChain e p := h.1
theorem isCyclicChain_cons {e : D → D → Prop} {x : D} {t : List D} :
    IsCyclicChain e (x :: t) ↔
      List.IsChain e (x :: t) ∧ e ((x :: t).getLast (List.cons_ne_nil x t)) x := by
  constructor
  · rintro ⟨hc, hw⟩
    exact ⟨hc, hw _ (List.getLast?_eq_some_getLast (List.cons_ne_nil x t)) x rfl⟩
  · rintro ⟨hc, hw⟩
    refine ⟨hc, fun a ha b hb => ?_⟩
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x t), Option.mem_def,
      Option.some.injEq] at ha
    rw [Option.mem_def] at hb
    simp only [List.head?_cons, Option.some.injEq] at hb
    subst ha; subst hb
    exact hw
theorem isCyclicChain_concat {e : D → D → Prop} {x : D} {t : List D} :
    IsCyclicChain e (t ++ [x]) ↔
      List.IsChain e (t ++ [x]) ∧ ∀ b ∈ (t ++ [x]).head?, e x b := by
  rw [IsCyclicChain]
  constructor
  · rintro ⟨hc, hw⟩
    exact ⟨hc, fun b hb => hw x List.getLast?_concat b hb⟩
  · rintro ⟨hc, hw⟩
    refine ⟨hc, fun a ha b hb => ?_⟩
    rw [List.getLast?_concat, Option.mem_def, Option.some.injEq] at ha
    subst ha
    exact hw b hb
theorem isCyclicChain_cons_iff_concat {e : D → D → Prop} {x : D} {t : List D} :
    IsCyclicChain e (x :: t) ↔ IsCyclicChain e (t ++ [x]) := by
  match t with
  | [] => simp
  | y :: t =>
    have hsplit : List.IsChain e ((y :: t) ++ [x]) ↔
        List.IsChain e (y :: t) ∧ e ((y :: t).getLast (List.cons_ne_nil y t)) x := by
      rw [List.isChain_append]
      constructor
      · rintro ⟨h₁, -, h₃⟩
        exact ⟨h₁, h₃ _ (List.getLast?_eq_some_getLast (List.cons_ne_nil y t)) x rfl⟩
      · rintro ⟨h₁, h₂⟩
        refine ⟨h₁, List.isChain_singleton x, fun a ha b hb => ?_⟩
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil y t), Option.mem_def,
          Option.some.injEq] at ha
        rw [Option.mem_def] at hb
        simp only [List.head?_cons, Option.some.injEq] at hb
        subst ha; subst hb
        exact h₂
    rw [isCyclicChain_cons, isCyclicChain_concat, hsplit, List.isChain_cons_cons,
      List.getLast_cons_cons]
    constructor
    · rintro ⟨⟨hxy, hc⟩, hw⟩
      refine ⟨⟨hc, hw⟩, fun b hb => ?_⟩
      rw [Option.mem_def] at hb
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hb
      subst hb
      exact hxy
    · rintro ⟨⟨hc, hw⟩, hxy⟩
      exact ⟨⟨hxy y (by simp), hc⟩, hw⟩
theorem rotate_length_mul (l : List D) (k : ℕ) : l.rotate (l.length * k) = l := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← List.rotate_rotate, ih, List.rotate_length]
@[simp] theorem isCyclicChain_rotate {e : D → D → Prop} {p : List D} {n : ℕ} :
    IsCyclicChain e (p.rotate n) ↔ IsCyclicChain e p := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    match p with
    | [] => simp
    | x :: t => rw [List.rotate_cons_succ, ih, isCyclicChain_cons_iff_concat]
def CyclicNext (r : List D) (x y : D) : Prop :=
  ∃ (n : ℕ) (t : List D), r.rotate n = x :: t ∧ y = t.headD x
@[simp] theorem cyclicNext_rotate {r : List D} {n : ℕ} {x y : D} :
    CyclicNext (r.rotate n) x y ↔ CyclicNext r x y := by
  constructor
  · rintro ⟨m, t, ht, hy⟩
    exact ⟨n + m, t, by rwa [← List.rotate_rotate], hy⟩
  · rintro ⟨m, t, ht, hy⟩
    have hLpos : 0 < r.length := by
      match r with
      | [] => simp at ht
      | _ :: _ => simp
    have hle : n ≤ r.length * (n + 1) + m := by
      have h1 : n + 1 ≤ r.length * (n + 1) := Nat.le_mul_of_pos_left _ hLpos
      omega
    refine ⟨r.length * (n + 1) + m - n, t, ?_, hy⟩
    rw [List.rotate_rotate, Nat.add_sub_cancel' hle, ← List.rotate_rotate,
      rotate_length_mul, ht]
namespace Hypermap
section BridgeAndLoopLess
variable (G : Hypermap D)
def Bridgeless : Prop := ∀ x : D, ¬ G.CFace x (G.edge x)
def Loopless : Prop := ∀ x : D, ¬ G.CNode x (G.edge x)
end BridgeAndLoopLess
theorem bridgeless_dual (G : Hypermap D) : G.dual.Bridgeless ↔ G.Loopless := by
  simp only [Bridgeless, Loopless, CFace, CNode, dual_face, dual_edge, sameCycle_inv]
  constructor
  · intro h x hx
    exact h (G.edge x) (by simpa using hx.symm)
  · intro h y hy
    exact h ((G.edge⁻¹ : Perm D) y) (by simpa using hy.symm)
theorem bridgeless_mirror (G : Hypermap D) : G.mirror.Bridgeless ↔ G.Bridgeless := by
  have key : ∀ y : D, G.mirror.CFace y (G.mirror.edge y) ↔ G.CFace y (G.node y) := by
    intro y
    change (G.face⁻¹ : Perm D).SameCycle y ((G.face * G.node) y) ↔ _
    rw [Perm.mul_apply, sameCycle_inv, sameCycle_apply_right]
  simp only [Bridgeless, key]
  constructor
  · intro h x hx
    refine h (G.face (G.edge x)) ?_
    rw [G.edgeK]
    exact sameCycle_apply_left.mpr hx.symm
  · intro h y hy
    refine h (G.node y) ?_
    have he : (G.face⁻¹ : Perm D) y = G.edge (G.node y) :=
      Perm.inv_eq_iff_eq.mpr (G.nodeK y).symm
    rw [← he]
    refine sameCycle_apply_right.mp ?_
    simpa using hy.symm
noncomputable def arity (G : Hypermap D) (x : D) : ℕ := Function.minimalPeriod G.face x
theorem mem_periodicPts [Finite D] (f : Perm D) (x : D) : x ∈ Function.periodicPts f :=
  Function.mk_mem_periodicPts (orderOf_pos f)
    (by change f^[orderOf f] x = x; rw [Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl)
theorem minimalPeriod_inv (f : Perm D) (x : D) :
    Function.minimalPeriod (f⁻¹ : Perm D) x = Function.minimalPeriod f x := by
  have key : ∀ (g : Perm D) (n : ℕ), Function.IsPeriodicPt (g : D → D) n x →
      Function.IsPeriodicPt ((g⁻¹ : Perm D) : D → D) n x := by
    intro g n hg
    have h' : ((g ^ n : Perm D) : D → D) x = x := hg
    have h'' : (((g ^ n : Perm D)⁻¹ : Perm D) : D → D) x = x := by
      conv_lhs => rw [← h']
      simp
    change (((g⁻¹ : Perm D) ^ n : Perm D) : D → D) x = x
    rw [inv_pow]
    exact h''
  refine Nat.dvd_antisymm ?_ ?_
  · rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
    exact key f _ (Function.isPeriodicPt_minimalPeriod _ x)
  · rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
    have h := key f⁻¹ _ (Function.isPeriodicPt_minimalPeriod ((f⁻¹ : Perm D) : D → D) x)
    simpa using h
section Arity
variable [Finite D] (G : Hypermap D)
theorem arity_pos (x : D) : 0 < G.arity x :=
  Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts G.face x)
omit [Finite D] in
@[simp] theorem iterate_face_arity (x : D) : G.face^[G.arity x] x = x :=
  Function.iterate_minimalPeriod
theorem arity_iterate_face (n : ℕ) (x : D) : G.arity (G.face^[n] x) = G.arity x :=
  Function.minimalPeriod_apply_iterate (mem_periodicPts G.face x) n
@[simp] theorem arity_face (x : D) : G.arity (G.face x) = G.arity x :=
  Function.minimalPeriod_apply (mem_periodicPts G.face x)
theorem arity_cface {x y : D} (h : G.CFace x y) : G.arity x = G.arity y := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [← hn, Perm.coe_pow, arity_iterate_face]
omit [Finite D] in
theorem iterate_face_arity_sub {n : ℕ} {x : D} (h : n ≤ G.arity x) :
    G.face^[G.arity x - n] (G.face^[n] x) = x := by
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel h, iterate_face_arity]
omit [Finite D] in
@[simp] theorem arity_mirror (x : D) : G.mirror.arity x = G.arity x := by
  rw [arity, arity, mirror_face, minimalPeriod_inv]
end Arity
section FacePaths
variable (G : Hypermap D)
def Fband (p : List D) (x : D) : Prop := ∃ y ∈ p, G.CFace x y
def Kernel (p : List D) (x : D) : Prop := ¬ G.Fband p x
def Simple (p : List D) : Prop := p.Pairwise fun x y => ¬ G.CFace x y
def Scycle (e : D → D → Prop) (p : List D) : Prop := IsCyclicChain e p ∧ G.Simple p
variable {G}
@[simp] theorem fband_nil (x : D) : ¬ G.Fband [] x := by simp [Fband]
@[simp] theorem fband_cons {y : D} {p : List D} {x : D} :
    G.Fband (y :: p) x ↔ G.CFace x y ∨ G.Fband p x := by
  simp only [Fband, List.mem_cons]
  constructor
  · rintro ⟨z, rfl | hz, hxz⟩
    exacts [Or.inl hxz, Or.inr ⟨z, hz, hxz⟩]
  · rintro (hxy | ⟨z, hz, hxz⟩)
    exacts [⟨y, Or.inl rfl, hxy⟩, ⟨z, Or.inr hz, hxz⟩]
@[simp] theorem fband_append {p q : List D} {x : D} :
    G.Fband (p ++ q) x ↔ G.Fband p x ∨ G.Fband q x := by
  simp only [Fband, List.mem_append]
  constructor
  · rintro ⟨y, hy | hy, hxy⟩
    exacts [Or.inl ⟨y, hy, hxy⟩, Or.inr ⟨y, hy, hxy⟩]
  · rintro (⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩)
    exacts [⟨y, Or.inl hy, hxy⟩, ⟨y, Or.inr hy, hxy⟩]
theorem fband_concat {p : List D} {y x : D} :
    G.Fband (p ++ [y]) x ↔ G.CFace x y ∨ G.Fband p x := by
  simp [or_comm]
@[simp] theorem fband_reverse {p : List D} {x : D} : G.Fband p.reverse x ↔ G.Fband p x := by
  simp [Fband]
@[simp] theorem fband_rotate {p : List D} {n : ℕ} {x : D} :
    G.Fband (p.rotate n) x ↔ G.Fband p x := by
  simp [Fband, List.mem_rotate]
theorem fband_of_mem {p : List D} {x : D} (hx : x ∈ p) : G.Fband p x :=
  ⟨x, hx, SameCycle.refl _ _⟩
theorem Fband.congr {p : List D} {x y : D} (h : G.CFace x y) :
    G.Fband p x ↔ G.Fband p y :=
  ⟨fun ⟨z, hz, hxz⟩ => ⟨z, hz, h.symm.trans hxz⟩, fun ⟨z, hz, hyz⟩ => ⟨z, hz, h.trans hyz⟩⟩
@[simp] theorem fband_face {p : List D} {x : D} : G.Fband p (G.face x) ↔ G.Fband p x :=
  Fband.congr (sameCycle_apply_right.mpr (SameCycle.refl G.face x)).symm
theorem Kernel.congr {p : List D} {x y : D} (h : G.CFace x y) :
    G.Kernel p x ↔ G.Kernel p y := not_congr (Fband.congr h)
@[simp] theorem kernel_face {p : List D} {x : D} : G.Kernel p (G.face x) ↔ G.Kernel p x :=
  not_congr fband_face
theorem not_mem_of_kernel {p : List D} {x : D} (h : G.Kernel p x) : x ∉ p :=
  fun hx => h (fband_of_mem hx)
theorem exists_fband_comm {p q : List D} :
    (∃ x ∈ q, G.Fband p x) ↔ (∃ x ∈ p, G.Fband q x) := by
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨y, hy, x, hx, hxy.symm⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨y, hy, x, hx, hxy.symm⟩
theorem fband_replicate_congr {x y : D} (h : G.CFace x y) (n : ℕ) (z : D) :
    G.Fband (List.replicate n x) z ↔ G.Fband (List.replicate n y) z := by
  have hz : G.CFace z x ↔ G.CFace z y := ⟨fun hzx => hzx.trans h, fun hzy => hzy.trans h.symm⟩
  induction n with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ, fband_cons, ih, hz]
@[simp] theorem simple_nil : G.Simple ([] : List D) := List.Pairwise.nil
@[simp] theorem simple_cons {x : D} {p : List D} :
    G.Simple (x :: p) ↔ ¬ G.Fband p x ∧ G.Simple p := by
  rw [Simple, List.pairwise_cons]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨fun ⟨y, hy, hxy⟩ => h₁ y hy hxy, h₂⟩,
    fun ⟨h₁, h₂⟩ => ⟨fun y hy hxy => h₁ ⟨y, hy, hxy⟩, h₂⟩⟩
theorem Simple.nodup {p : List D} (h : G.Simple p) : p.Nodup := by
  refine List.Pairwise.imp ?_ h
  intro a b hab hab'
  exact hab (by subst hab'; exact SameCycle.refl _ _)
theorem Simple.of_cons {x : D} {p : List D} (h : G.Simple (x :: p)) : G.Simple p :=
  (simple_cons.mp h).2
theorem Simple.not_fband {x : D} {p : List D} (h : G.Simple (x :: p)) : ¬ G.Fband p x :=
  (simple_cons.mp h).1
theorem simple_append {p q : List D} :
    G.Simple (p ++ q) ↔ G.Simple p ∧ G.Simple q ∧ ∀ x ∈ p, ¬ G.Fband q x := by
  rw [Simple, List.pairwise_append]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, fun x hx ⟨y, hy, hxy⟩ => h₃ x hx y hy hxy⟩,
    fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, fun x hx y hy hxy => h₃ x hx ⟨y, hy, hxy⟩⟩⟩
theorem simple_concat {p : List D} {x : D} :
    G.Simple (p ++ [x]) ↔ ¬ G.Fband p x ∧ G.Simple p := by
  rw [simple_append]
  constructor
  · rintro ⟨hp, -, h⟩
    refine ⟨fun hx => ?_, hp⟩
    obtain ⟨y, hy, hxy⟩ := hx
    exact h y hy ⟨x, List.mem_singleton_self x, hxy.symm⟩
  · rintro ⟨hx, hp⟩
    refine ⟨hp, List.pairwise_singleton _ _, fun y hy hy' => hx ?_⟩
    obtain ⟨z, hz, hyz⟩ := hy'
    rw [List.mem_singleton] at hz
    subst hz
    exact ⟨y, hy, hyz.symm⟩
theorem Simple.perm {p q : List D} (h : G.Simple p) (hpq : p.Perm q) : G.Simple q := by
  refine List.Pairwise.perm h hpq ?_
  intro x y hxy hyx
  exact hxy hyx.symm
theorem simple_append_comm {p q : List D} : G.Simple (p ++ q) ↔ G.Simple (q ++ p) :=
  ⟨fun h => h.perm List.perm_append_comm, fun h => h.perm List.perm_append_comm⟩
@[simp] theorem simple_rotate {p : List D} {n : ℕ} : G.Simple (p.rotate n) ↔ G.Simple p :=
  ⟨fun h => h.perm (List.rotate_perm p n), fun h => h.perm (List.rotate_perm p n).symm⟩
@[simp] theorem simple_reverse {p : List D} : G.Simple p.reverse ↔ G.Simple p :=
  ⟨fun h => h.perm (List.reverse_perm p), fun h => h.perm (List.reverse_perm p).symm⟩
theorem Simple.eq_of_cface {p : List D} (h : G.Simple p) {x y : D} (hx : x ∈ p) (hy : y ∈ p)
    (hxy : G.CFace x y) : x = y := by
  induction p with
  | nil => simp at hx
  | cons a t ih =>
    rw [simple_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exact absurd ⟨y, hy', hxy⟩ h.1
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd ⟨x, hx', hxy.symm⟩ h.1
      · exact ih h.2 hx' hy'
theorem Simple.existsUnique_cface {p : List D} (h : G.Simple p) {x : D} (hx : G.Fband p x) :
    ∃! y, y ∈ p ∧ G.CFace x y := by
  obtain ⟨y, hy, hxy⟩ := hx
  refine ⟨y, ⟨hy, hxy⟩, ?_⟩
  rintro z ⟨hz, hxz⟩
  exact h.eq_of_cface hz hy (hxz.symm.trans hxy)
noncomputable def froot (x : D) : D := (Quotient.mk (SameCycle.setoid G.face) x).out
theorem cface_froot (x : D) : G.CFace x (G.froot x) :=
  (Quotient.mk_out (s := SameCycle.setoid G.face) x).symm
theorem froot_congr {x y : D} (h : G.CFace x y) : G.froot x = G.froot y :=
  congrArg Quotient.out (Quotient.sound h)
open scoped Classical in
noncomputable def fproj (p : List D) (x : D) : D :=
  (p.find? fun y => decide (G.CFace x y)).getD (G.froot x)
open scoped Classical in
private theorem find?_cface_isSome {p : List D} {x : D} (h : G.Fband p x) :
    ∃ y, (p.find? fun y => decide (G.CFace x y)) = some y := by
  obtain ⟨z, hz, hxz⟩ := h
  match hf : p.find? fun y => decide (G.CFace x y) with
  | some y => exact ⟨y, rfl⟩
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (hf z hz) (by simpa using hxz)
theorem fproj_mem {p : List D} {x : D} (h : G.Fband p x) : G.fproj p x ∈ p := by
  classical
  obtain ⟨y, hy⟩ := G.find?_cface_isSome h
  rw [fproj, hy, Option.getD_some]
  exact List.mem_of_find?_eq_some hy
theorem cface_fproj {p : List D} (x : D) : G.CFace x (G.fproj p x) := by
  classical
  match hp : p.find? fun y => decide (G.CFace x y) with
  | some z =>
    rw [fproj, hp, Option.getD_some]
    simpa using List.find?_some hp
  | none =>
    rw [fproj, hp, Option.getD_none]
    exact G.cface_froot x
theorem fproj_congr {p : List D} {x y : D} (h : G.CFace x y) :
    G.fproj p x = G.fproj p y := by
  classical
  have hpred : (fun z => decide (G.CFace x z)) = fun z => decide (G.CFace y z) := by
    funext z
    simp only [decide_eq_decide]
    exact ⟨fun hz => h.symm.trans hz, fun hz => h.trans hz⟩
  rw [fproj, fproj, hpred, G.froot_congr h]
theorem Simple.fproj_eq {p : List D} (hs : G.Simple p) {x y : D} (hy : y ∈ p)
    (h : G.CFace x y) : G.fproj p x = y :=
  hs.eq_of_cface (G.fproj_mem ⟨y, hy, h⟩) hy ((G.cface_fproj x).symm.trans h)
theorem Simple.fproj_self {p : List D} (hs : G.Simple p) {x : D} (hx : x ∈ p) :
    G.fproj p x = x :=
  hs.fproj_eq hx (Equiv.Perm.SameCycle.refl _ _)
theorem simple_map {H : Hypermap D'} {f : D → D'}
    (hf : ∀ x y : D, H.CFace (f x) (f y) ↔ G.CFace x y) (p : List D) :
    H.Simple (p.map f) ↔ G.Simple p := by
  simp only [Simple, List.pairwise_map, hf]
theorem simple_iff_nodup_map {p : List D} :
    G.Simple p ↔ (p.map (Quotient.mk (SameCycle.setoid G.face))).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  constructor
  · refine fun h => List.Pairwise.imp ?_ h
    intro a b hab hq
    exact hab (Quotient.exact hq)
  · refine fun h => List.Pairwise.imp ?_ h
    intro a b hab hface
    exact hab (Quotient.sound hface)
private theorem nodup_of_mem_iff {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (hmem : ∀ a, a ∈ l₁ ↔ a ∈ l₂) (hlen : l₁.length = l₂.length) (h : l₁.Nodup) :
    l₂.Nodup := by
  have h1 : l₁.toFinset = l₂.toFinset := by
    ext a
    simp [hmem a]
  have h2 : l₂.dedup.length = l₂.length := by
    rw [← List.card_toFinset, ← h1, List.card_toFinset, List.dedup_eq_self.mpr h, hlen]
  exact List.dedup_eq_self.mp ((List.dedup_sublist _).eq_of_length h2)
theorem mem_map_quotient_iff_fband {p : List D} {x : D} :
    Quotient.mk (SameCycle.setoid G.face) x ∈ p.map (Quotient.mk (SameCycle.setoid G.face))
      ↔ G.Fband p x := by
  constructor
  · intro h
    obtain ⟨y, hy, hq⟩ := List.mem_map.mp h
    exact ⟨y, hy, (Quotient.exact hq).symm⟩
  · rintro ⟨y, hy, hxy⟩
    exact List.mem_map.mpr ⟨y, hy, (Quotient.sound hxy.symm)⟩
open scoped Classical in
theorem Simple.card_faces {p : List D} (h : G.Simple p) :
    (p.map (Quotient.mk (SameCycle.setoid G.face))).toFinset.card = p.length := by
  rw [List.toFinset_card_of_nodup (G.simple_iff_nodup_map.mp h), List.length_map]
open scoped Classical in
theorem mem_toFinset_map_quotient_iff {p : List D} {x : D} :
    Quotient.mk (SameCycle.setoid G.face) x
        ∈ (p.map (Quotient.mk (SameCycle.setoid G.face))).toFinset ↔ G.Fband p x := by
  rw [List.mem_toFinset]
  exact G.mem_map_quotient_iff_fband
theorem simple_iff_of_fband_eq {p q : List D} (hband : ∀ x, G.Fband p x ↔ G.Fband q x)
    (hlen : p.length = q.length) : G.Simple p ↔ G.Simple q := by
  classical
  have hsub : ∀ r s : List D, (∀ x, G.Fband r x ↔ G.Fband s x) →
      ∀ c ∈ r.map (Quotient.mk (SameCycle.setoid G.face)),
        c ∈ s.map (Quotient.mk (SameCycle.setoid G.face)) := by
    intro r s h c hc
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
    exact G.mem_map_quotient_iff_fband.mpr ((h y).mp (G.fband_of_mem hy))
  have hmem : ∀ c, c ∈ p.map (Quotient.mk (SameCycle.setoid G.face)) ↔
      c ∈ q.map (Quotient.mk (SameCycle.setoid G.face)) := by
    intro c
    refine Quotient.inductionOn c fun x => ?_
    rw [G.mem_map_quotient_iff_fband, G.mem_map_quotient_iff_fband]
    exact hband x
  have hlen' : (p.map (Quotient.mk (SameCycle.setoid G.face))).length
      = (q.map (Quotient.mk (SameCycle.setoid G.face))).length := by simp [hlen]
  rw [simple_iff_nodup_map, simple_iff_nodup_map]
  exact ⟨fun h => nodup_of_mem_iff hmem hlen' h,
    fun h => nodup_of_mem_iff (fun c => (hmem c).symm) hlen'.symm h⟩
theorem Scycle.isCyclicChain {e : D → D → Prop} {p : List D} (h : G.Scycle e p) :
    IsCyclicChain e p := h.1
theorem Scycle.simple {e : D → D → Prop} {p : List D} (h : G.Scycle e p) : G.Simple p := h.2
theorem Scycle.nodup {e : D → D → Prop} {p : List D} (h : G.Scycle e p) : p.Nodup := h.2.nodup
@[simp] theorem scycle_rotate {e : D → D → Prop} {p : List D} {n : ℕ} :
    G.Scycle e (p.rotate n) ↔ G.Scycle e p := by
  rw [Scycle, Scycle, isCyclicChain_rotate, simple_rotate]
end FacePaths
end Hypermap
section ListCycles
theorem sameCycle_of_isChain_cons {f : Perm D} : ∀ (t : List D) (a : D),
    List.IsChain (fun u v => v = f u) (a :: t) → ∀ z ∈ a :: t, f.SameCycle a z := by
  intro t
  induction t with
  | nil =>
    intro a _ z hz
    rw [List.mem_singleton] at hz
    subst hz
    exact SameCycle.refl _ _
  | cons b t ih =>
    intro a h z hz
    obtain ⟨hab, hchain⟩ := List.isChain_cons_cons.mp h
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact SameCycle.refl _ _
    · have hbz := ih b hchain z hz'
      rw [hab] at hbz
      exact sameCycle_apply_left.mp hbz
theorem sameCycle_of_mem_isChain {f : Perm D} {l : List D}
    (h : List.IsChain (fun u v => v = f u) l) {x y : D} (hx : x ∈ l) (hy : y ∈ l) :
    f.SameCycle x y := by
  cases l with
  | nil => simp at hx
  | cons a t =>
    exact (sameCycle_of_isChain_cons t a h x hx).symm.trans (sameCycle_of_isChain_cons t a h y hy)
theorem mem_of_isCyclicChain {f : D → D} {r : List D}
    (h : IsCyclicChain (fun u v => v = f u) r) {x : D} (hx : x ∈ r) : f x ∈ r := by
  obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hx
  cases p₂ with
  | cons z p₂ =>
    have hc := h.isChain
    rw [List.isChain_append_cons_cons] at hc
    rw [← hc.2.1]
    simp
  | nil =>
    have hne : p₁ ++ [x] ≠ [] := by simp
    have hb : (p₁ ++ [x]).head? = some ((p₁ ++ [x]).head hne) := List.head?_eq_some_head hne
    have hbx := h.2 x List.getLast?_concat _ hb
    rw [← hbx]
    exact List.head_mem hne
end ListCycles
namespace Hypermap
section NodeCycles
variable [Finite D] {G : Hypermap D} {r : List D}
theorem cnode_iff_mem (hcyc : IsCyclicChain (fun u v => v = G.node u) r) {x : D} (hx : x ∈ r)
    (y : D) : G.CNode x y ↔ y ∈ r := by
  constructor
  · intro hxy
    have hxy' : Relation.ReflTransGen (fun a b => b = G.node a) x y :=
      (sameCycle_iff_reflTransGen G.node x y).mp hxy
    clear hxy
    induction hxy' with
    | refl => exact hx
    | tail _ hbc ih =>
      rw [hbc]
      exact mem_of_isCyclicChain hcyc ih
  · intro hy
    exact sameCycle_of_mem_isChain hcyc.isChain hx hy
theorem node_mem_iff_mem (hcyc : IsCyclicChain (fun u v => v = G.node u) r) (x : D) :
    G.node x ∈ r ↔ x ∈ r := by
  constructor
  · intro h
    exact (cnode_iff_mem hcyc h x).mp (sameCycle_apply_left.mpr (SameCycle.refl _ _))
  · intro h
    exact mem_of_isCyclicChain hcyc h
end NodeCycles
end Hypermap
namespace Hypermap
private theorem pow_two_eq_one_iff (f : Perm D) :
    f ^ 2 = 1 ↔ ∀ x : D, f (f x) = x := by
  have hf : (f ^ 2 : Perm D) = f * f := pow_two f
  constructor
  · intro h x
    have hx : (f ^ 2 : Perm D) x = x := by rw [h]; rfl
    rwa [hf, Perm.mul_apply] at hx
  · intro h
    ext x
    rw [hf, Perm.mul_apply, h]
    rfl
private theorem pow_three_eq_one_iff (f : Perm D) :
    f ^ 3 = 1 ↔ ∀ x : D, f (f (f x)) = x := by
  have hf : (f ^ 3 : Perm D) = f * (f * f) := by
    rw [pow_succ, pow_two, mul_assoc]
  constructor
  · intro h x
    have hx : (f ^ 3 : Perm D) x = x := by rw [h]; rfl
    rwa [hf, Perm.mul_apply, Perm.mul_apply] at hx
  · intro h
    ext x
    rw [hf, Perm.mul_apply, Perm.mul_apply, h]
    rfl
private theorem inv_ne_iff (f : Perm D) :
    (∀ x : D, (f⁻¹ : Perm D) x ≠ x) ↔ ∀ x : D, f x ≠ x := by
  constructor
  · intro h x hx
    exact h x (Perm.inv_eq_iff_eq.mpr hx.symm)
  · intro h x hx
    exact h x (Perm.inv_eq_iff_eq.mp hx).symm
section SpecialMaps
variable (G : Hypermap D)
structure Plain : Prop where
  edge_edge : ∀ x : D, G.edge (G.edge x) = x
  edge_ne : ∀ x : D, G.edge x ≠ x
structure CubicOn (A : Set D) : Prop where
  node_node_node : ∀ x ∈ A, G.node (G.node (G.node x)) = x
  node_ne : ∀ x ∈ A, G.node x ≠ x
def Cubic : Prop := G.CubicOn Set.univ
def Quasicubic (r : List D) : Prop := G.CubicOn {x | x ∉ r}
def Precubic : Prop := ∀ x : D, Function.minimalPeriod G.node x ≤ 3
def Pentagonal : Prop := ∀ x : D, 4 < G.arity x
variable {G}
theorem plain_iff : G.Plain ↔ (∀ x : D, G.edge (G.edge x) = x) ∧ ∀ x : D, G.edge x ≠ x :=
  ⟨fun h => ⟨h.edge_edge, h.edge_ne⟩, fun h => ⟨h.1, h.2⟩⟩
theorem cubic_iff :
    G.Cubic ↔ (∀ x : D, G.node (G.node (G.node x)) = x) ∧ ∀ x : D, G.node x ≠ x :=
  ⟨fun h => ⟨fun x => h.1 x (Set.mem_univ x), fun x => h.2 x (Set.mem_univ x)⟩,
   fun h => ⟨fun x _ => h.1 x, fun x _ => h.2 x⟩⟩
theorem Plain.node_face (h : G.Plain) (x : D) : G.node (G.face x) = G.edge x := by
  have hx := congrArg (G.edge : D → D) (G.faceK x)
  rwa [h.edge_edge] at hx
theorem Plain.edge_pow_two (h : G.Plain) : G.edge ^ 2 = 1 :=
  (pow_two_eq_one_iff G.edge).mpr h.edge_edge
theorem Plain.cedge_iff [Finite D] (h : G.Plain) {x y : D} :
    G.CEdge x y ↔ y = x ∨ y = G.edge x := by
  constructor
  · intro hxy
    obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
    have key : ∀ m : ℕ, (G.edge ^ m) x = x ∨ (G.edge ^ m) x = G.edge x := by
      intro m
      induction m with
      | zero => exact Or.inl (by simp)
      | succ m ih =>
        rcases ih with hm | hm
        · exact Or.inr (by rw [pow_succ', Perm.mul_apply, hm])
        · exact Or.inl (by rw [pow_succ', Perm.mul_apply, hm, h.edge_edge])
    rcases key n with hk | hk
    exacts [Or.inl (by rw [← hn, hk]), Or.inr (by rw [← hn, hk])]
  · rintro (rfl | rfl)
    exacts [SameCycle.refl _ _, sameCycle_apply_right.mpr (SameCycle.refl _ _)]
theorem Plain.minimalPeriod_edge (h : G.Plain) (x : D) :
    Function.minimalPeriod G.edge x = 2 := by
  have h2 : Function.IsPeriodicPt (G.edge : D → D) 2 x := by
    change G.edge (G.edge x) = x
    exact h.edge_edge x
  rcases (Nat.dvd_prime Nat.prime_two).mp h2.minimalPeriod_dvd with h1 | h1
  · exact absurd (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1) (h.edge_ne x)
  · exact h1
theorem Cubic.node_node_node (h : G.Cubic) (x : D) :
    G.node (G.node (G.node x)) = x := h.1 x (Set.mem_univ x)
theorem Cubic.node_ne (h : G.Cubic) (x : D) : G.node x ≠ x := h.2 x (Set.mem_univ x)
theorem Cubic.node_node (h : G.Cubic) (x : D) :
    G.node (G.node x) = G.face (G.edge x) := by
  conv_lhs => rw [← G.edgeK x]
  exact h.node_node_node (G.face (G.edge x))
theorem Cubic.node_pow_three (h : G.Cubic) : G.node ^ 3 = 1 :=
  (pow_three_eq_one_iff G.node).mpr h.node_node_node
theorem Cubic.cnode_iff [Finite D] (h : G.Cubic) {x y : D} :
    G.CNode x y ↔ y = x ∨ y = G.node x ∨ y = G.node (G.node x) := by
  constructor
  · intro hxy
    obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
    have key : ∀ m : ℕ, (G.node ^ m) x = x ∨ (G.node ^ m) x = G.node x ∨
        (G.node ^ m) x = G.node (G.node x) := by
      intro m
      induction m with
      | zero => exact Or.inl (by simp)
      | succ m ih =>
        rcases ih with hm | hm | hm
        · exact Or.inr (Or.inl (by rw [pow_succ', Perm.mul_apply, hm]))
        · exact Or.inr (Or.inr (by rw [pow_succ', Perm.mul_apply, hm]))
        · exact Or.inl (by rw [pow_succ', Perm.mul_apply, hm, h.node_node_node])
    rcases key n with hk | hk | hk
    exacts [Or.inl (by rw [← hn, hk]), Or.inr (Or.inl (by rw [← hn, hk])),
      Or.inr (Or.inr (by rw [← hn, hk]))]
  · rintro (rfl | rfl | rfl)
    · exact SameCycle.refl _ _
    · exact sameCycle_apply_right.mpr (SameCycle.refl _ _)
    · exact sameCycle_apply_right.mpr (sameCycle_apply_right.mpr (SameCycle.refl _ _))
theorem Cubic.minimalPeriod_node (h : G.Cubic) (x : D) :
    Function.minimalPeriod G.node x = 3 := by
  have h3 : Function.IsPeriodicPt (G.node : D → D) 3 x := by
    change G.node (G.node (G.node x)) = x
    exact h.node_node_node x
  rcases (Nat.dvd_prime Nat.prime_three).mp h3.minimalPeriod_dvd with h1 | h1
  · exact absurd (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1) (h.node_ne x)
  · exact h1
theorem Cubic.precubic (h : G.Cubic) : G.Precubic := fun x => (h.minimalPeriod_node x).le
theorem Quasicubic.node_node_node {r : List D} (h : G.Quasicubic r) {x : D} (hx : x ∉ r) :
    G.node (G.node (G.node x)) = x := h.1 x hx
theorem Quasicubic.node_ne {r : List D} (h : G.Quasicubic r) {x : D} (hx : x ∉ r) :
    G.node x ≠ x := h.2 x hx
theorem Cubic.quasicubic (h : G.Cubic) (r : List D) : G.Quasicubic r :=
  ⟨fun x _ => h.node_node_node x, fun x _ => h.node_ne x⟩
theorem quasicubic_nil_iff : G.Quasicubic [] ↔ G.Cubic :=
  ⟨fun h => ⟨fun x _ => h.1 x (by simp), fun x _ => h.2 x (by simp)⟩,
   fun h => h.quasicubic []⟩
end SpecialMaps
theorem plain_dual (G : Hypermap D) : G.dual.Plain ↔ G.Plain := by
  rw [plain_iff, plain_iff, dual_edge]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x => ?_, (inv_ne_iff G.edge).mp h₂⟩
    have hx := h₁ (G.edge (G.edge x))
    simpa using hx.symm
  · rintro ⟨h₁, h₂⟩
    have hinv : (G.edge⁻¹ : Perm D) = G.edge :=
      inv_eq_of_mul_eq_one_right ((pow_two_eq_one_iff G.edge).mpr h₁ ▸ (pow_two G.edge).symm)
    rw [hinv]
    exact ⟨h₁, h₂⟩
theorem plain_mirror (G : Hypermap D) : G.mirror.Plain ↔ G.Plain := by
  have key : ∀ H : Hypermap D, H.Plain → H.mirror.Plain := by
    intro H h
    refine ⟨fun x => ?_, fun x => ?_⟩
    · change H.face (H.node (H.face (H.node x))) = x
      rw [h.node_face, H.nodeK]
    · change H.face (H.node x) ≠ x
      intro hx
      have h2 : H.face (H.edge (H.node x)) = H.face (H.node x) := by rw [H.nodeK, hx]
      exact h.edge_ne (H.node x) (H.face.injective h2)
  refine ⟨fun h => ?_, key G⟩
  have hm := key G.mirror h
  rwa [mirror_mirror] at hm
theorem cubic_mirror (G : Hypermap D) : G.mirror.Cubic ↔ G.Cubic := by
  rw [cubic_iff, cubic_iff, mirror_node, ← pow_three_eq_one_iff, ← pow_three_eq_one_iff,
    inv_pow, inv_eq_one, inv_ne_iff]
theorem precubic_mirror (G : Hypermap D) : G.mirror.Precubic ↔ G.Precubic := by
  constructor <;> intro h x
  · have hx := h x
    rwa [mirror_node, minimalPeriod_inv] at hx
  · have hx := h x
    rwa [mirror_node, minimalPeriod_inv]
section EulerFormula
variable [Finite D]
theorem card_eq_mul_cycleCount {f : Perm D} {k : ℕ} (hk : k.Prime) (hpow : f ^ k = 1)
    (hfix : ∀ x : D, f x ≠ x) : Nat.card D = k * cycleCount f := by
  classical
  have _ : Fintype D := Fintype.ofFinite D
  have hsupp : f.support = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun x => Perm.mem_support.mpr (hfix x)
  have hmem : ∀ n ∈ f.cycleType, n = k := by
    intro n hn
    have hdvd : n ∣ k := (Perm.dvd_of_mem_cycleType hn).trans (orderOf_dvd_of_pow_eq_one hpow)
    rcases (Nat.dvd_prime hk).mp hdvd with h | h
    · have h2 := Perm.two_le_of_mem_cycleType hn
      omega
    · exact h
  have hrep : f.cycleType = Multiset.replicate (Multiset.card f.cycleType) k :=
    Multiset.eq_replicate_card.mpr hmem
  have hsum : f.cycleType.sum = Multiset.card f.cycleType * k := by
    rw [hrep, Multiset.sum_replicate, smul_eq_mul, Multiset.card_replicate]
  have hcard : f.cycleType.sum = Fintype.card D := by
    rw [Perm.sum_cycleType, hsupp, Finset.card_univ]
  have hcount : cycleCount f = Multiset.card f.cycleType := by
    rw [cycleCount_eq', hcard, Nat.sub_self, Nat.zero_add]
  rw [Nat.card_eq_fintype_card, hcount, ← hcard, hsum]
  exact Nat.mul_comm _ _
theorem Plain.card_eq {G : Hypermap D} (h : G.Plain) :
    Nat.card D = 2 * cycleCount G.edge :=
  card_eq_mul_cycleCount Nat.prime_two h.edge_pow_two h.edge_ne
theorem Cubic.card_eq {G : Hypermap D} (h : G.Cubic) :
    Nat.card D = 3 * cycleCount G.node :=
  card_eq_mul_cycleCount Nat.prime_three h.node_pow_three h.node_ne
theorem cubic_Euler {G : Hypermap D} (hp : G.Plain) (hc : G.Cubic) (hconn : G.Connected) :
    G.Planar ↔ 6 * cycleCount G.face = Nat.card D + 12 := by
  have _ : Fintype D := Fintype.ofFinite D
  have hcc : G.compCount = 1 := hconn
  have heven := G.evenGenus
  simp only [EvenGenus, EulerLhs, EulerRhs] at heven
  rw [hcc] at heven
  have hE := hp.card_eq
  have hN := hc.card_eq
  simp only [Planar]
  omega
end EulerFormula
section Adj
variable (G : Hypermap D)
def Rlink (x y : D) : Prop := G.CFace (G.edge x) y
def Adj (x y : D) : Prop := ∃ z, G.CFace x z ∧ G.Rlink z y
def Chordless (r : List D) : Prop :=
  ∀ x ∈ r, ∀ y ∈ r, G.Adj x y → y = x ∨ CyclicNext r x y ∨ CyclicNext r y x
def RlinkConnected (A : Set D) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∃ p : List D,
    List.IsChain G.Rlink (G.node (G.face x) :: (p ++ [y])) ∧ ∀ z ∈ p, z ∈ A
variable {G}
theorem rlink_edge (x : D) : G.Rlink x (G.edge x) := SameCycle.refl _ _
theorem rlink_congr_right {y₁ y₂ : D} (h : G.CFace y₁ y₂) (x : D) :
    G.Rlink x y₁ ↔ G.Rlink x y₂ :=
  ⟨fun hx => hx.trans h, fun hx => hx.trans h.symm⟩
private theorem exists_simple_rlink_aux :
    ∀ (n : ℕ) (x : D) (p : List D), p.length ≤ n → List.IsChain G.Rlink (x :: p) →
      ∃ q : List D, List.IsChain G.Rlink (x :: q) ∧ G.Simple q ∧
        (x :: q).getLast? = (x :: p).getLast? ∧ (q = [] ↔ p = []) ∧ ∀ z ∈ q, z ∈ p := by
  intro n
  induction n with
  | zero =>
    intro x p hlen _
    have hp : p = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hp
    exact ⟨[], List.isChain_singleton x, simple_nil, rfl, Iff.rfl, by simp⟩
  | succ n ih =>
    intro x p hlen hchain
    cases p with
    | nil => exact ⟨[], List.isChain_singleton x, simple_nil, rfl, Iff.rfl, by simp⟩
    | cons y p =>
      obtain ⟨hxy, hchain'⟩ := List.isChain_cons_cons.mp hchain
      by_cases hb : G.Fband p y
      · obtain ⟨z, hz, hyz⟩ := hb
        obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hz
        have hzchain : List.IsChain G.Rlink (z :: p₂) := by
          have hc : List.IsChain G.Rlink ((y :: p₁) ++ z :: p₂) := by
            simpa using hchain'
          exact (List.isChain_split.mp hc).2
        have hxz : G.Rlink x z := (rlink_congr_right hyz x).mp hxy
        have hlen2 : (z :: p₂).length ≤ n := by
          simp only [List.length_cons, List.length_append] at hlen ⊢
          omega
        obtain ⟨q, hqchain, hqsimple, hqlast, hqnil, hqsub⟩ :=
          ih x (z :: p₂) hlen2 (List.isChain_cons_cons.mpr ⟨hxz, hzchain⟩)
        have hlast : (y :: (p₁ ++ z :: p₂)).getLast? = (z :: p₂).getLast? := by
          rw [show y :: (p₁ ++ z :: p₂) = (y :: p₁) ++ (z :: p₂) from rfl,
            List.getLast?_append, List.getLast?_eq_some_getLast (List.cons_ne_nil z p₂),
            Option.some_or]
        refine ⟨q, hqchain, hqsimple, ?_, ?_, ?_⟩
        · rw [hqlast, List.getLast?_cons_cons, List.getLast?_cons_cons, hlast]
        · constructor
          · intro hq
            rw [hqnil] at hq
            simp at hq
          · intro h0
            simp at h0
        · intro w hw
          have hw' := hqsub w hw
          simp only [List.mem_cons, List.mem_append] at hw' ⊢
          tauto
      · have hlen' : p.length ≤ n := by
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨q, hqchain, hqsimple, hqlast, hqnil, hqsub⟩ := ih y p hlen' hchain'
        refine ⟨y :: q, List.isChain_cons_cons.mpr ⟨hxy, hqchain⟩, ?_, ?_, ?_, ?_⟩
        · refine simple_cons.mpr ⟨?_, hqsimple⟩
          rintro ⟨w, hw, hyw⟩
          exact hb ⟨w, hqsub w hw, hyw⟩
        · rw [List.getLast?_cons_cons, List.getLast?_cons_cons]
          exact hqlast
        · simp
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hqsub w hw')
theorem exists_simple_rlink {x : D} {p : List D} (h : List.IsChain G.Rlink (x :: p)) :
    ∃ q : List D, List.IsChain G.Rlink (x :: q) ∧ G.Simple q ∧
      (x :: q).getLast? = (x :: p).getLast? ∧ (q = [] ↔ p = []) ∧ ∀ z ∈ q, z ∈ p :=
  exists_simple_rlink_aux p.length x p le_rfl h
theorem Rlink.adj {x y : D} (h : G.Rlink x y) : G.Adj x y := ⟨x, SameCycle.refl _ _, h⟩
theorem adj_edge (x : D) : G.Adj x (G.edge x) := (rlink_edge x).adj
theorem adj_congr_left {x₁ x₂ : D} (h : G.CFace x₁ x₂) (y : D) : G.Adj x₁ y ↔ G.Adj x₂ y :=
  ⟨fun ⟨z, hz, hzy⟩ => ⟨z, h.symm.trans hz, hzy⟩, fun ⟨z, hz, hzy⟩ => ⟨z, h.trans hz, hzy⟩⟩
theorem adj_congr_right {y₁ y₂ : D} (h : G.CFace y₁ y₂) (x : D) : G.Adj x y₁ ↔ G.Adj x y₂ :=
  ⟨fun ⟨z, hz, hzy⟩ => ⟨z, hz, hzy.trans h⟩, fun ⟨z, hz, hzy⟩ => ⟨z, hz, hzy.trans h.symm⟩⟩
theorem adj_face_left (x y : D) : G.Adj x y ↔ G.Adj (G.face x) y :=
  adj_congr_left (sameCycle_apply_right.mpr (SameCycle.refl G.face x)) y
theorem adj_face_right (x y : D) : G.Adj x y ↔ G.Adj x (G.face y) :=
  adj_congr_right (sameCycle_apply_right.mpr (SameCycle.refl G.face y)) x
theorem adj_node (x : D) : G.Adj (G.node x) x :=
  ⟨G.node x, SameCycle.refl _ _,
    sameCycle_apply_left.mp (by rw [G.nodeK])⟩
theorem Plain.adj_symm (h : G.Plain) {x y : D} (hxy : G.Adj x y) : G.Adj y x := by
  obtain ⟨z, hxz, hzy⟩ := hxy
  exact ⟨G.edge z, hzy.symm, by rw [Rlink, h.edge_edge]; exact hxz.symm⟩
theorem not_cface_of_not_adj {x y₁ y₂ : D} (h₁ : ¬ G.Adj x y₁) (h₂ : G.Adj x y₂) :
    ¬ G.CFace y₁ y₂ := fun h => h₁ ((adj_congr_right h x).mpr h₂)
theorem Bridgeless.not_cface_of_adj (h : G.Bridgeless) {x y : D} (hxy : G.Adj x y) :
    ¬ G.CFace x y := by
  obtain ⟨z, hxz, hzy⟩ := hxy
  intro hxy
  exact h z ((hxz.symm.trans hxy).trans hzy.symm)
theorem chordless_rotate {r : List D} {n : ℕ} : G.Chordless (r.rotate n) ↔ G.Chordless r := by
  simp only [Chordless, List.mem_rotate, cyclicNext_rotate]
end Adj
section InsertE
variable (G : Hypermap D)
def insertE (G : Hypermap D) : List D → List D
  | [] => []
  | x :: p => x :: G.edge x :: insertE G p
@[simp] theorem insertE_nil : G.insertE [] = [] := rfl
@[simp] theorem insertE_cons (x : D) (p : List D) :
    G.insertE (x :: p) = x :: G.edge x :: G.insertE p := rfl
variable {G}
@[simp] theorem length_insertE (p : List D) : (G.insertE p).length = 2 * p.length := by
  induction p with
  | nil => simp
  | cons x p ih => simp only [insertE_cons, List.length_cons, ih]; omega
@[simp] theorem insertE_append (p q : List D) :
    G.insertE (p ++ q) = G.insertE p ++ G.insertE q := by
  induction p with
  | nil => simp
  | cons x p ih => simp [ih]
theorem mem_insertE [Finite D] (h : G.Plain) {p : List D} {x : D} :
    x ∈ G.insertE p ↔ ∃ y ∈ p, G.CEdge x y := by
  induction p with
  | nil => simp
  | cons y p ih =>
    rw [insertE_cons, List.mem_cons, List.mem_cons, ih]
    constructor
    · rintro (rfl | rfl | ⟨z, hz, hxz⟩)
      · exact ⟨x, by simp, SameCycle.refl _ _⟩
      · exact ⟨y, by simp, sameCycle_apply_left.mpr (SameCycle.refl _ _)⟩
      · exact ⟨z, by simp [hz], hxz⟩
    · rintro ⟨z, hz, hxz⟩
      rcases List.mem_cons.mp hz with hzy | hz'
      · subst hzy
        rcases h.cedge_iff.mp hxz with hx | hx
        · exact Or.inl hx.symm
        · exact Or.inr (Or.inl (by rw [hx, h.edge_edge]))
      · exact Or.inr (Or.inr ⟨z, hz', hxz⟩)
theorem insertE_rotate :
    ∀ (n : ℕ) (p : List D), G.insertE (p.rotate n) = (G.insertE p).rotate (2 * n) := by
  intro n
  induction n with
  | zero => intro p; simp
  | succ n ih =>
    intro p
    cases p with
    | nil => simp
    | cons x t =>
      have h1 : G.insertE (t ++ [x]) = G.insertE t ++ [x, G.edge x] := by
        rw [insertE_append]
        rfl
      have h3 : (x :: G.edge x :: G.insertE t).rotate 2 = G.insertE t ++ [x, G.edge x] := by
        rw [List.rotate_eq_drop_append_take (by simp)]
        simp
      rw [List.rotate_cons_succ, ih (t ++ [x]), h1, insertE_cons,
        show 2 * (n + 1) = 2 + 2 * n by ring, ← List.rotate_rotate, h3]
end InsertE
section Records
variable (G : Hypermap D)
structure PlanarBridgeless : Prop where
  planar : G.Planar
  bridgeless : G.Bridgeless
structure PlainCubic : Prop where
  plain : G.Plain
  cubic : G.Cubic
structure PlainCubicConnected : Prop where
  base : G.PlainCubic
  connected : G.Connected
structure PlanarPlainCubicConnected : Prop where
  base : G.PlainCubicConnected
  planar : G.Planar
structure PlainCubicPentagonal : Prop where
  base : G.PlainCubic
  pentagonal : G.Pentagonal
structure PlanarBridgelessPlain : Prop where
  base : G.PlanarBridgeless
  plain : G.Plain
structure PlanarBridgelessPlainConnected : Prop where
  base : G.PlanarBridgelessPlain
  connected : G.Connected
structure PlanarBridgelessPlainPrecubic : Prop where
  base : G.PlanarBridgelessPlain
  precubic : G.Precubic
variable (r : List D)
structure PlainQuasicubic : Prop where
  plain : G.Plain
  quasicubic : G.Quasicubic r
structure UcyclePlainQuasicubic : Prop where
  base : G.PlainQuasicubic r
  cycle : IsCyclicChain (fun x y => y = G.node x) r
  nodup : r.Nodup
structure UcyclePlanarPlainQuasicubic : Prop where
  base : G.UcyclePlainQuasicubic r
  planar : G.Planar
structure UcyclePlainQuasicubicConnected : Prop where
  base : G.UcyclePlainQuasicubic r
  connected : G.Connected
structure ScyclePlanarBridgelessPlainQuasicubicConnected : Prop where
  base : G.UcyclePlainQuasicubicConnected r
  simple : G.Simple r
  planar : G.Planar
  bridgeless : G.Bridgeless
variable {G r}
theorem ScyclePlanarBridgelessPlainQuasicubicConnected.scycle
    (h : G.ScyclePlanarBridgelessPlainQuasicubicConnected r) :
    G.Scycle (fun x y => y = G.node x) r := ⟨h.base.base.cycle, h.simple⟩
theorem ScyclePlanarBridgelessPlainQuasicubicConnected.planarBridgelessPlainConnected
    (h : G.ScyclePlanarBridgelessPlainQuasicubicConnected r) :
    G.PlanarBridgelessPlainConnected :=
  ⟨⟨⟨h.planar, h.bridgeless⟩, h.base.base.base.plain⟩, h.base.connected⟩
end Records
section QuasicubicEuler
variable [Finite D] {G : Hypermap D} {r : List D}
def nodeOff (G : Hypermap D) {r : List D}
    (hcyc : IsCyclicChain (fun u v => v = G.node u) r) : Perm {x : D // x ∉ r} :=
  G.node.subtypePerm fun x => not_congr (node_mem_iff_mem hcyc x)
@[simp] theorem nodeOff_apply (hcyc : IsCyclicChain (fun u v => v = G.node u) r)
    (u : {x : D // x ∉ r}) : ((G.nodeOff hcyc u : {x : D // x ∉ r}) : D) = G.node (u : D) := rfl
theorem Quasicubic.card_compl (hq : G.Quasicubic r)
    (hcyc : IsCyclicChain (fun u v => v = G.node u) r) :
    Nat.card {x : D // x ∉ r} = 3 * cycleCount (G.nodeOff hcyc) := by
  refine card_eq_mul_cycleCount Nat.prime_three ((pow_three_eq_one_iff _).mpr fun u => ?_)
    fun u hu => ?_
  · exact Subtype.ext (hq.node_node_node u.property)
  · exact hq.node_ne u.property (congrArg Subtype.val hu)
theorem cycleCount_node_eq (hcyc : IsCyclicChain (fun u v => v = G.node u) r) (hr : r ≠ []) :
    cycleCount G.node = cycleCount (G.nodeOff hcyc) + 1 := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : D, x₀ ∈ r := by
    cases r with
    | nil => exact absurd rfl hr
    | cons a t => exact ⟨a, List.mem_cons_self ..⟩
  have hlift : ∀ u v : {x : D // x ∉ r}, (SameCycle.setoid (G.nodeOff hcyc)).r u v →
      Quotient.mk (SameCycle.setoid G.node) (u : D)
        = Quotient.mk (SameCycle.setoid G.node) (v : D) :=
    fun _ _ huv => Quotient.sound (Perm.sameCycle_subtypePerm.mp huv)
  set φ : Quotient (SameCycle.setoid (G.nodeOff hcyc)) → Quotient (SameCycle.setoid G.node) :=
    Quotient.lift (fun u : {x : D // x ∉ r} => Quotient.mk (SameCycle.setoid G.node) (u : D))
      hlift with hφ
  set ψ : Option (Quotient (SameCycle.setoid (G.nodeOff hcyc))) →
      Quotient (SameCycle.setoid G.node) :=
    fun o => o.elim (Quotient.mk (SameCycle.setoid G.node) x₀) φ with hψ
  have hne : ∀ u : {x : D // x ∉ r}, Quotient.mk (SameCycle.setoid G.node) x₀
      ≠ Quotient.mk (SameCycle.setoid G.node) (u : D) := by
    intro u hu
    exact u.property ((cnode_iff_mem hcyc hx₀ (u : D)).mp (Quotient.exact hu))
  have hbij : Function.Bijective ψ := by
    constructor
    · rintro (_ | q₁) (_ | q₂) hq
      · rfl
      · revert hq
        refine Quotient.inductionOn q₂ fun u hq => ?_
        exact absurd hq (hne u)
      · revert hq
        refine Quotient.inductionOn q₁ fun u hq => ?_
        exact absurd hq.symm (hne u)
      · revert hq
        refine Quotient.inductionOn₂ q₁ q₂ fun u v huv => ?_
        exact congrArg some
          (Quotient.sound (Perm.sameCycle_subtypePerm.mpr (Quotient.exact huv)))
    · intro q
      refine Quotient.inductionOn q fun x => ?_
      by_cases hx : x ∈ r
      · exact ⟨none, Quotient.sound ((cnode_iff_mem hcyc hx₀ x).mpr hx)⟩
      · exact ⟨some (Quotient.mk (SameCycle.setoid (G.nodeOff hcyc)) ⟨x, hx⟩), rfl⟩
  have hcard := Nat.card_eq_of_bijective ψ hbij
  simp only [cycleCount]
  rw [← hcard, Finite.card_option]
theorem card_eq_length_add_card_compl (hnodup : r.Nodup) :
    Nat.card D = r.length + Nat.card {x : D // x ∉ r} := by
  classical
  have _ : Fintype D := Fintype.ofFinite D
  have h1 : Nat.card {x : D // x ∈ r} = r.length := by
    have _ : Fintype {x : D // x ∈ r} := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilter : Finset.univ.filter (fun x : D => x ∈ r) = r.toFinset := by
      ext x
      simp
    rw [hfilter, List.toFinset_card_of_nodup hnodup]
  have h2 : Nat.card ({x : D // x ∈ r} ⊕ {x : D // x ∉ r}) = Nat.card D :=
    Nat.card_congr (Equiv.sumCompl fun x : D => x ∈ r)
  rw [← h2, Nat.card_sum, h1]
theorem quasicubic_Euler (h : G.UcyclePlainQuasicubicConnected r) (hr : r ≠ []) :
    G.Planar ↔ 6 * (1 + cycleCount G.face) = Nat.card D + (2 * r.length + 12) := by
  have _ : Fintype D := Fintype.ofFinite D
  have hcc : G.compCount = 1 := h.connected
  have heven := G.evenGenus
  simp only [EvenGenus, EulerLhs, EulerRhs] at heven
  rw [hcc] at heven
  have hE := h.base.base.plain.card_eq
  have hcompl := h.base.base.quasicubic.card_compl h.base.cycle
  have hsplit := card_eq_length_add_card_compl (D := D) h.base.nodup
  have hnode := cycleCount_node_eq h.base.cycle hr
  simp only [Planar]
  omega
end QuasicubicEuler
end Hypermap
end FourColor
end

-- Jordan
section
namespace FourColor
namespace Hypermap
open Equiv Equiv.Perm
section ListHelpers
variable {α β : Type*}
private theorem getLastD_mem_cons (x : α) (p : List α) : p.getLastD x ∈ x :: p := by
  match p with
  | [] => simp
  | y :: p => exact List.mem_cons_of_mem _ (List.getLast_mem _)
private theorem getLastD_map (f : α → β) (p : List α) (a : α) :
    (p.map f).getLastD (f a) = f (p.getLastD a) := by
  match p with
  | [] => rfl
  | y :: p =>
    show ((y :: p).map f).getLast (by simp) = f ((y :: p).getLast (by simp))
    rw [List.getLast_map]
private theorem getLastD_cons (x y : α) (p : List α) :
    (y :: p).getLastD x = p.getLastD y := by
  match p with
  | [] => rfl
  | c :: p => rfl
end ListHelpers
variable {D : Type*} [DecidableEq D] (G : Hypermap D)
theorem mem_of_moebiusData (hJE : ∀ w : D, (G.walkupE w).Jordan) {x t : D}
    {p : List D} (hd : G.MoebiusData x p t) (z : D) : z ∈ x :: p := by
  by_contra hz
  obtain ⟨hnodup, hchain, hnt, hmem2⟩ := hd
  have hne : ∀ w ∈ x :: p, w ≠ z := fun w hw hc => hz (hc ▸ hw)
  have hneP : ∀ w ∈ p, w ≠ z := fun w hw => hne w (List.mem_cons_of_mem _ hw)
  have hx : x ≠ z := hne x List.mem_cons_self
  have ht : t ≠ z := hne t (List.mem_cons_of_mem _ hmem2.mem_left)
  have hnx : G.node x ≠ z := hne _ (List.mem_cons_of_mem _ hmem2.mem_right)
  have hntz : G.node t ≠ z := by
    rw [hnt]
    exact hne _ (getLastD_mem_cons x p)
  set q : List (Walkup G z) := p.attachWith (· ≠ z) hneP with hq
  have hmapq : q.map Subtype.val = p := List.attachWith_map_subtype_val hneP
  have hmap : ((⟨x, hx⟩ : Walkup G z) :: q).map Subtype.val = x :: p := by
    rw [List.map_cons, hmapq]
  have hnodeu : (G.walkupE z).node (⟨x, hx⟩ : Walkup G z) = ⟨G.node x, hnx⟩ :=
    Subtype.ext (skip_val_of_ne (u := (⟨x, hx⟩ : Walkup G z)) hnx)
  refine hJE z _ ((G.walkupE z).moebiusPath_of_data (x := ⟨x, hx⟩) (p := q)
    (t := ⟨t, ht⟩) ⟨?_, ?_, ?_, ?_⟩)
  · exact List.Nodup.of_map Subtype.val (by rw [hmap]; exact hnodup)
  · exact isChain_clink_walkupE G z (by rw [hmap]; exact hchain)
  · refine Subtype.ext ?_
    rw [walkupE_node, skip_val_of_ne (u := (⟨t, ht⟩ : Walkup G z)) hntz]
    have := getLastD_map (Subtype.val (p := fun w : D => w ≠ z)) q ⟨x, hx⟩
    rw [hmapq] at this
    rw [hnt, this]
  · rw [hnodeu]
    exact (Mem2.map_iff (f := (Subtype.val : Walkup G z → D)) Subtype.val_injective).mp
      (by rw [hmapq]; exact hmem2)
theorem face_head_of_moebiusData (hJE : ∀ w : D, (G.walkupE w).Jordan) {x t y : D}
    {p : List D} (hd : G.MoebiusData x (y :: p) t) : G.face x = y := by
  obtain ⟨hnodup, hchain, hnt, hmem2⟩ := hd
  rcases (List.isChain_cons_cons.mp hchain).1 with hxy | hxy
  swap
  · exact hxy
  exfalso
  have hxnotmem : x ∉ y :: p := (List.nodup_cons.mp hnodup).1
  have hne : ∀ w ∈ y :: p, w ≠ x := fun w hw hc => hxnotmem (hc ▸ hw)
  have hneP : ∀ w ∈ p, w ≠ x := fun w hw => hne w (List.mem_cons_of_mem _ hw)
  have hy : y ≠ x := hne y List.mem_cons_self
  have ht : t ≠ x := hne t hmem2.mem_left
  have hlast : G.node t = p.getLastD y := by rw [hnt, getLastD_cons]
  have hntx : G.node t ≠ x := by
    rw [hlast]
    exact hne _ (getLastD_mem_cons y p)
  have hnodey : G.node y = x := hxy.symm
  have hnxx : G.node x ≠ x := by
    have h := skipFun_ne G.node x hy
    simpa only [skipFun, if_pos hnodey] using h
  have hnodev : (G.walkupE x).node (⟨y, hy⟩ : Walkup G x) = ⟨G.node x, hnxx⟩ :=
    Subtype.ext (by simp only [walkupE_node, skip_val, skipFun, if_pos hnodey])
  have htmem : Mem2 p t (G.node x) := by
    rcases Mem2.cons_iff.mp hmem2 with ⟨rfl, -⟩ | h
    · exact absurd (hnodey.symm.trans hlast ▸ hne _ (getLastD_mem_cons t p)) (by simp)
    · exact h
  set q : List (Walkup G x) := p.attachWith (· ≠ x) hneP with hq
  have hmapq : q.map Subtype.val = p := List.attachWith_map_subtype_val hneP
  have hmap : ((⟨y, hy⟩ : Walkup G x) :: q).map Subtype.val = y :: p := by
    rw [List.map_cons, hmapq]
  refine hJE x _ ((G.walkupE x).moebiusPath_of_data (x := ⟨y, hy⟩) (p := q)
    (t := ⟨t, ht⟩) ⟨?_, ?_, ?_, ?_⟩)
  · exact List.Nodup.of_map Subtype.val (by rw [hmap]; exact (List.nodup_cons.mp hnodup).2)
  · exact isChain_clink_walkupE G x (by rw [hmap]; exact (List.isChain_cons_cons.mp hchain).2)
  · refine Subtype.ext ?_
    rw [walkupE_node, skip_val_of_ne (u := (⟨t, ht⟩ : Walkup G x)) hntx]
    have hgl := getLastD_map (Subtype.val (p := fun w : D => w ≠ x)) q ⟨y, hy⟩
    rw [hmapq] at hgl
    rw [hlast, hgl]
  · rw [hnodev]
    exact (Mem2.map_iff (f := (Subtype.val : Walkup G x → D)) Subtype.val_injective).mp
      (by rw [hmapq]; exact htmem)
theorem not_moebiusData_singleton {x t y : D} (hd : G.MoebiusData x [y] t) : False := by
  obtain ⟨hnodup, hchain, hnt, hmem2⟩ := hd
  have hnt' : G.node t = y := by rw [getLastD_cons] at hnt; exact hnt
  rcases Mem2.cons_iff.mp hmem2 with ⟨rfl, hb | hb⟩ | h
  · have hxt : x ≠ t := fun hc => (List.nodup_cons.mp hnodup).1 (by simp [hc])
    exact hxt (G.node.injective (hb.trans hnt'.symm))
  · simp at hb
  · obtain ⟨p₁, p₂, hp, -⟩ := h
    simp at hp
theorem face_snd_of_moebiusData (hJF : ∀ w : D, (G.walkupF w).Jordan) {x t y z : D}
    {p : List D} (hd : G.MoebiusData x (y :: z :: p) t) (hfx : G.face x = y) :
    G.face y = z := by
  obtain ⟨hnodup, hchain, hnt, hmem2⟩ := hd
  have hchain1 := List.isChain_cons_cons.mp hchain
  have hchain2 := List.isChain_cons_cons.mp hchain1.2
  rcases hchain2.1 with hyz | hyz
  swap
  · exact hyz
  exfalso
  have hnd2 : (y :: z :: p).Nodup := (List.nodup_cons.mp hnodup).2
  have hynotin : y ∉ z :: p := (List.nodup_cons.mp hnd2).1
  have hxnotin : x ∉ y :: z :: p := (List.nodup_cons.mp hnodup).1
  have hxy : x ≠ y := fun hc => hxnotin (hc ▸ List.mem_cons_self)
  have hne : ∀ w ∈ z :: p, w ≠ y := fun w hw hc => hynotin (hc ▸ hw)
  have hzy : z ≠ y := hne z List.mem_cons_self
  have hneP : ∀ w ∈ p, w ≠ y := fun w hw => hne w (List.mem_cons_of_mem _ hw)
  have hxz : x ≠ z := fun hc =>
    hxnotin (by rw [hc]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hnodez : G.node z = y := hyz.symm
  have hnodey : G.node y ≠ y := fun hc => hzy (G.node.injective (hnodez.trans hc.symm))
  have hen : G.edge (G.node y) = x := G.face.injective ((G.nodeK y).trans hfx.symm)
  have hfey : G.face (G.edge y) = z := G.node.injective ((G.edgeK y).trans hnodez.symm)
  have hlast : G.node t = p.getLastD z := by rw [hnt, getLastD_cons, getLastD_cons]
  have hnxy : G.node x ≠ y := fun hc => hxz (G.node.injective (hc.trans hnodez.symm))
  set q : List (Walkup G y) := p.attachWith (· ≠ y) hneP with hq
  have hmapq : q.map Subtype.val = p := List.attachWith_map_subtype_val hneP
  have hmapl : ((⟨x, hxy⟩ : Walkup G y) :: (⟨z, hzy⟩ : Walkup G y) :: q).map Subtype.val
      = x :: z :: p := by rw [List.map_cons, List.map_cons, hmapq]
  have hnodupl : ((⟨x, hxy⟩ : Walkup G y) :: (⟨z, hzy⟩ : Walkup G y) :: q).Nodup := by
    refine List.Nodup.of_map Subtype.val ?_
    rw [hmapl]
    exact List.nodup_cons.mpr ⟨fun hc => hxnotin (List.mem_cons_of_mem _ hc),
      (List.nodup_cons.mp hnd2).2⟩
  have hchainl : List.IsChain (G.walkupF y).Clink
      ((⟨x, hxy⟩ : Walkup G y) :: (⟨z, hzy⟩ : Walkup G y) :: q) := by
    refine List.IsChain.cons_cons (Or.inr ?_) ?_
    · exact walkupF_face_eq_jump G y hnodey hnodez (by rw [hen]; exact hxy) hen.symm
    · refine isChain_clink_walkupF G y ?_ (by rw [List.map_cons, hmapq]; exact hchain2.2)
      intro u hu
      rw [hfey]
      have hup : u.val ∈ p := by rw [← hmapq]; exact List.mem_map_of_mem hu
      exact fun hc => (List.nodup_cons.mp (List.nodup_cons.mp hnd2).2).1 (hc ▸ hup)
  have hnodex : (G.walkupF y).node (⟨x, hxy⟩ : Walkup G y) = ⟨G.node x, hnxy⟩ :=
    Subtype.ext (skip_val_of_ne (u := (⟨x, hxy⟩ : Walkup G y)) hnxy)
  have hlastl : (((⟨z, hzy⟩ : Walkup G y) :: q).getLastD (⟨x, hxy⟩ : Walkup G y)).val
      = p.getLastD z := by
    have hgl := getLastD_map (Subtype.val (p := fun w : D => w ≠ y))
      ((⟨z, hzy⟩ : Walkup G y) :: q) ⟨x, hxy⟩
    rw [List.map_cons, hmapq] at hgl
    rw [← hgl, getLastD_cons]
  rcases eq_or_ne t y with rfl | hty
  · refine hJF t _ ((G.walkupF t).moebiusPath_of_data (x := ⟨x, hxy⟩)
      (p := (⟨z, hzy⟩ : Walkup G t) :: q) (t := ⟨z, hzy⟩) ⟨hnodupl, hchainl, ?_, ?_⟩)
    · refine Subtype.ext ?_
      rw [walkupF_node, skip_val_of_eq (u := (⟨z, hzy⟩ : Walkup G t)) hnodez, hlastl, hlast]
    · rw [hnodex]
      refine (Mem2.map_iff (f := (Subtype.val : Walkup G t → D)) Subtype.val_injective).mp ?_
      rw [List.map_cons, hmapq]
      rcases Mem2.cons_iff.mp hmem2 with ⟨-, hb | hb⟩ | h
      · exact absurd hb hnxy
      · exact Mem2.cons_self (List.mem_cons.mp hb)
      · exact absurd (hne _ h.mem_left) (by simp)
  · have ht : t ≠ y := hty
    have hnty : G.node t ≠ y := by
      rw [hlast]
      exact hne _ (getLastD_mem_cons z p)
    refine hJF y _ ((G.walkupF y).moebiusPath_of_data (x := ⟨x, hxy⟩)
      (p := (⟨z, hzy⟩ : Walkup G y) :: q) (t := ⟨t, ht⟩) ⟨hnodupl, hchainl, ?_, ?_⟩)
    · refine Subtype.ext ?_
      rw [walkupF_node, skip_val_of_ne (u := (⟨t, ht⟩ : Walkup G y)) hnty, hlastl, hlast]
    · rw [hnodex]
      refine (Mem2.map_iff (f := (Subtype.val : Walkup G y → D)) Subtype.val_injective).mp ?_
      rw [List.map_cons, hmapq]
      rcases Mem2.cons_iff.mp hmem2 with ⟨hc, -⟩ | h
      · exact absurd hc hty
      · exact h
theorem crossing_eq_of_moebiusData (hJE : ∀ w : D, (G.walkupE w).Jordan) {x t y z : D}
    {p : List D} (hd : G.MoebiusData x (y :: z :: p) t) (hfx : G.face x = y)
    (hfy : G.face y = z) : t = y := by
  by_contra hty
  obtain ⟨hnodup, hchain, hnt, hmem2⟩ := hd
  have hchain1 := List.isChain_cons_cons.mp hchain
  have hchain2 := List.isChain_cons_cons.mp hchain1.2
  have hnd2 : (y :: z :: p).Nodup := (List.nodup_cons.mp hnodup).2
  have hynotin : y ∉ z :: p := (List.nodup_cons.mp hnd2).1
  have hxnotin : x ∉ y :: z :: p := (List.nodup_cons.mp hnodup).1
  have hxy : x ≠ y := fun hc => hxnotin (hc ▸ List.mem_cons_self)
  have hne : ∀ w ∈ z :: p, w ≠ y := fun w hw hc => hynotin (hc ▸ hw)
  have hzy : z ≠ y := hne z List.mem_cons_self
  have hneP : ∀ w ∈ p, w ≠ y := fun w hw => hne w (List.mem_cons_of_mem _ hw)
  have hlast : G.node t = p.getLastD z := by rw [hnt, getLastD_cons, getLastD_cons]
  have hnty : G.node t ≠ y := by
    rw [hlast]
    exact hne _ (getLastD_mem_cons z p)
  have hmem2' : Mem2 (z :: p) t (G.node x) := by
    rcases Mem2.cons_iff.mp hmem2 with ⟨hc, -⟩ | h
    · exact absurd hc hty
    · exact h
  have hnxy : G.node x ≠ y := hne _ hmem2'.mem_right
  set q : List (Walkup G y) := p.attachWith (· ≠ y) hneP with hq
  have hmapq : q.map Subtype.val = p := List.attachWith_map_subtype_val hneP
  have hmapl : ((⟨x, hxy⟩ : Walkup G y) :: (⟨z, hzy⟩ : Walkup G y) :: q).map Subtype.val
      = x :: z :: p := by rw [List.map_cons, List.map_cons, hmapq]
  refine hJE y _ ((G.walkupE y).moebiusPath_of_data (x := ⟨x, hxy⟩)
    (p := (⟨z, hzy⟩ : Walkup G y) :: q) (t := ⟨t, hty⟩) ⟨?_, ?_, ?_, ?_⟩)
  · refine List.Nodup.of_map Subtype.val ?_
    rw [hmapl]
    exact List.nodup_cons.mpr ⟨fun hc => hxnotin (List.mem_cons_of_mem _ hc),
      (List.nodup_cons.mp hnd2).2⟩
  · refine List.IsChain.cons_cons (Or.inr ?_) ?_
    · exact Subtype.ext (by
        rw [walkupE_face, skip_val_of_eq (u := (⟨x, hxy⟩ : Walkup G y)) hfx, hfy])
    · exact isChain_clink_walkupE G y (by rw [List.map_cons, hmapq]; exact hchain2.2)
  · refine Subtype.ext ?_
    have hgl := getLastD_map (Subtype.val (p := fun w : D => w ≠ y))
      ((⟨z, hzy⟩ : Walkup G y) :: q) ⟨x, hxy⟩
    rw [List.map_cons, hmapq] at hgl
    rw [walkupE_node, skip_val_of_ne (u := (⟨t, hty⟩ : Walkup G y)) hnty, ← hgl,
      getLastD_cons, hlast]
  · have hnodex : (G.walkupE y).node (⟨x, hxy⟩ : Walkup G y) = ⟨G.node x, hnxy⟩ :=
      Subtype.ext (skip_val_of_ne (u := (⟨x, hxy⟩ : Walkup G y)) hnxy)
    rw [hnodex]
    refine (Mem2.map_iff (f := (Subtype.val : Walkup G y → D)) Subtype.val_injective).mp ?_
    rw [List.map_cons, hmapq]
    exact hmem2'
theorem node_head_of_moebiusData (hJN : ∀ w : D, (G.walkupN w).Jordan) {x y z : D}
    {p : List D} (hd : G.MoebiusData x (y :: z :: p) y) (hfx : G.face x = y)
    (hfy : G.face y = z) : G.node x = y := by
  by_contra hnxy
  obtain ⟨hnodup, hchain, hnt, hmem2⟩ := hd
  have hchain1 := List.isChain_cons_cons.mp hchain
  have hchain2 := List.isChain_cons_cons.mp hchain1.2
  have hnd2 : (y :: z :: p).Nodup := (List.nodup_cons.mp hnodup).2
  have hynotin : y ∉ z :: p := (List.nodup_cons.mp hnd2).1
  have hxnotin : x ∉ y :: z :: p := (List.nodup_cons.mp hnodup).1
  have hxy : x ≠ y := fun hc => hxnotin (hc ▸ List.mem_cons_self)
  have hne : ∀ w ∈ z :: p, w ≠ y := fun w hw hc => hynotin (hc ▸ hw)
  have hzy : z ≠ y := hne z List.mem_cons_self
  have hneP : ∀ w ∈ p, w ≠ y := fun w hw => hne w (List.mem_cons_of_mem _ hw)
  have hxz : x ≠ z := fun hc =>
    hxnotin (by rw [hc]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hlast : G.node y = p.getLastD z := by rw [hnt, getLastD_cons, getLastD_cons]
  have hlastne : p.getLastD z ≠ y := hne _ (getLastD_mem_cons z p)
  have hfel : G.face (G.edge (p.getLastD z)) = y := by rw [← hlast]; exact G.nodeK y
  have hel : G.edge (p.getLastD z) ≠ y := by
    intro hc
    rw [hc, hfy] at hfel
    exact hzy hfel
  have hnodet : (G.walkupN y).node (⟨z, hzy⟩ : Walkup G y)
      = ⟨p.getLastD z, hlastne⟩ :=
    walkupN_node_eq_jump G y (u := ⟨p.getLastD z, hlastne⟩) (v := ⟨z, hzy⟩) hel hfel hfy.symm
  have henx : G.edge (G.node x) ≠ y := by
    intro hc
    have h0 : G.face (G.edge (G.node x)) = x := G.nodeK x
    rw [hc, hfy] at h0
    exact hxz h0.symm
  have hnodex : (G.walkupN y).node (⟨x, hxy⟩ : Walkup G y) = ⟨G.node x, hnxy⟩ :=
    walkupN_node_eq_of G y (u := ⟨x, hxy⟩) hnxy henx
  set q : List (Walkup G y) := p.attachWith (· ≠ y) hneP with hq
  have hmapq : q.map Subtype.val = p := List.attachWith_map_subtype_val hneP
  have hmapl : ((⟨x, hxy⟩ : Walkup G y) :: (⟨z, hzy⟩ : Walkup G y) :: q).map Subtype.val
      = x :: z :: p := by rw [List.map_cons, List.map_cons, hmapq]
  refine hJN y _ ((G.walkupN y).moebiusPath_of_data (x := ⟨x, hxy⟩)
    (p := (⟨z, hzy⟩ : Walkup G y) :: q) (t := ⟨z, hzy⟩) ⟨?_, ?_, ?_, ?_⟩)
  · refine List.Nodup.of_map Subtype.val ?_
    rw [hmapl]
    exact List.nodup_cons.mpr ⟨fun hc => hxnotin (List.mem_cons_of_mem _ hc),
      (List.nodup_cons.mp hnd2).2⟩
  · refine List.IsChain.cons_cons (Or.inr ?_) ?_
    · exact Subtype.ext (by
        rw [walkupN_face, skip_val_of_eq (u := (⟨x, hxy⟩ : Walkup G y)) hfx, hfy])
    · refine isChain_clink_walkupN G y ?_ (by rw [List.map_cons, hmapq]; exact hchain2.2)
      intro u hu
      rw [hfy]
      have hup : u.val ∈ p := by rw [← hmapq]; exact List.mem_map_of_mem hu
      exact fun hc => (List.nodup_cons.mp (List.nodup_cons.mp hnd2).2).1 (hc ▸ hup)
  · refine Subtype.ext ?_
    have hgl := getLastD_map (Subtype.val (p := fun w : D => w ≠ y))
      ((⟨z, hzy⟩ : Walkup G y) :: q) ⟨x, hxy⟩
    rw [List.map_cons, hmapq] at hgl
    rw [hnodet, ← hgl, getLastD_cons]
  · rw [hnodex]
    refine (Mem2.map_iff (f := (Subtype.val : Walkup G y → D)) Subtype.val_injective).mp ?_
    rw [List.map_cons, hmapq]
    rcases Mem2.cons_iff.mp hmem2 with ⟨-, hb | hb⟩ | h
    · exact absurd hb hnxy
    · exact Mem2.cons_self (List.mem_cons.mp hb)
    · exact absurd (hne _ h.mem_left) (by simp)
theorem node_fourth_of_moebiusData (hJE : ∀ w : D, (G.walkupE w).Jordan) {x y z w : D}
    {p : List D} (hd : G.MoebiusData x (y :: z :: w :: p) y) (hfy : G.face y = z)
    (hnx : G.node x = y) : G.node w = z := by
  obtain ⟨hnodup, hchain, hnt, hmem2⟩ := hd
  have hchain1 := List.isChain_cons_cons.mp hchain
  have hchain2 := List.isChain_cons_cons.mp hchain1.2
  have hchain3 := List.isChain_cons_cons.mp hchain2.2
  rcases hchain3.1 with hzw | hzw
  · exact hzw.symm
  exfalso
  have hnd2 : (y :: z :: w :: p).Nodup := (List.nodup_cons.mp hnodup).2
  have hnd3 : (z :: w :: p).Nodup := (List.nodup_cons.mp hnd2).2
  have hznotin : z ∉ w :: p := (List.nodup_cons.mp hnd3).1
  have hxnotin : x ∉ y :: z :: w :: p := (List.nodup_cons.mp hnodup).1
  have hynotin : y ∉ z :: w :: p := (List.nodup_cons.mp hnd2).1
  have hxz : x ≠ z := fun hc =>
    hxnotin (by rw [hc]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hyz : y ≠ z := fun hc => hynotin (hc ▸ List.mem_cons_self)
  have hne : ∀ v ∈ w :: p, v ≠ z := fun v hv hc => hznotin (hc ▸ hv)
  have hwz : w ≠ z := hne w List.mem_cons_self
  have hneP : ∀ v ∈ p, v ≠ z := fun v hv => hne v (List.mem_cons_of_mem _ hv)
  have hlast : G.node y = p.getLastD w := by
    rw [hnt, getLastD_cons, getLastD_cons, getLastD_cons]
  have hnyz : G.node y ≠ z := by
    rw [hlast]
    exact hne _ (getLastD_mem_cons w p)
  have hnxz : G.node x ≠ z := by rw [hnx]; exact hyz
  set q : List (Walkup G z) := p.attachWith (· ≠ z) hneP with hq
  have hmapq : q.map Subtype.val = p := List.attachWith_map_subtype_val hneP
  have hmapl : ((⟨x, hxz⟩ : Walkup G z) :: (⟨y, hyz⟩ : Walkup G z) ::
      (⟨w, hwz⟩ : Walkup G z) :: q).map Subtype.val = x :: y :: w :: p := by
    rw [List.map_cons, List.map_cons, List.map_cons, hmapq]
  refine hJE z _ ((G.walkupE z).moebiusPath_of_data (x := ⟨x, hxz⟩)
    (p := (⟨y, hyz⟩ : Walkup G z) :: (⟨w, hwz⟩ : Walkup G z) :: q)
    (t := ⟨y, hyz⟩) ⟨?_, ?_, ?_, ?_⟩)
  · refine List.Nodup.of_map Subtype.val ?_
    rw [hmapl]
    refine List.nodup_cons.mpr ⟨fun hc => hxnotin ?_, List.nodup_cons.mpr
      ⟨fun hc => hynotin (List.mem_cons_of_mem _ hc), (List.nodup_cons.mp hnd3).2⟩⟩
    rcases List.mem_cons.mp hc with hc | hc
    · exact hc ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)
  · refine List.IsChain.cons_cons (clink_walkupE_of_clink G z hchain1.1)
      (List.IsChain.cons_cons (Or.inr ?_) ?_)
    · exact Subtype.ext (by
        rw [walkupE_face, skip_val_of_eq (u := (⟨y, hyz⟩ : Walkup G z)) hfy, hzw])
    · exact isChain_clink_walkupE G z (by rw [List.map_cons, hmapq]; exact hchain3.2)
  · refine Subtype.ext ?_
    have hgl := getLastD_map (Subtype.val (p := fun v : D => v ≠ z))
      ((⟨y, hyz⟩ : Walkup G z) :: (⟨w, hwz⟩ : Walkup G z) :: q) ⟨x, hxz⟩
    rw [List.map_cons, List.map_cons, hmapq] at hgl
    rw [walkupE_node, skip_val_of_ne (u := (⟨y, hyz⟩ : Walkup G z)) hnyz, ← hgl,
      getLastD_cons, getLastD_cons, hlast]
  · have hnodex : (G.walkupE z).node (⟨x, hxz⟩ : Walkup G z) = ⟨y, hyz⟩ :=
      Subtype.ext (by rw [walkupE_node, skip_val_of_ne (u := (⟨x, hxz⟩ : Walkup G z)) hnxz, hnx])
    rw [hnodex]
    exact Mem2.cons_self (Or.inl rfl)
theorem not_moebiusData_four (hJF : ∀ v : D, (G.walkupF v).Jordan) {x y z w : D}
    {p : List D} (hd : G.MoebiusData x (y :: z :: w :: p) y) (hfy : G.face y = z)
    (hnx : G.node x = y) (hnw : G.node w = z) : False := by
  obtain ⟨hnodup, hchain, hnt, hmem2⟩ := hd
  have hchain1 := List.isChain_cons_cons.mp hchain
  have hchain2 := List.isChain_cons_cons.mp hchain1.2
  have hchain3 := List.isChain_cons_cons.mp hchain2.2
  have hnd2 : (y :: z :: w :: p).Nodup := (List.nodup_cons.mp hnodup).2
  have hnd3 : (z :: w :: p).Nodup := (List.nodup_cons.mp hnd2).2
  have hznotin : z ∉ w :: p := (List.nodup_cons.mp hnd3).1
  have hxnotin : x ∉ y :: z :: w :: p := (List.nodup_cons.mp hnodup).1
  have hynotin : y ∉ z :: w :: p := (List.nodup_cons.mp hnd2).1
  have hxz : x ≠ z := fun hc =>
    hxnotin (by rw [hc]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hyz : y ≠ z := fun hc => hynotin (hc ▸ List.mem_cons_self)
  have hne : ∀ v ∈ w :: p, v ≠ z := fun v hv hc => hznotin (hc ▸ hv)
  have hwz : w ≠ z := hne w List.mem_cons_self
  have hneP : ∀ v ∈ p, v ≠ z := fun v hv => hne v (List.mem_cons_of_mem _ hv)
  have hyw : y ≠ w := fun hc => hynotin (by rw [hc]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hlast : G.node y = p.getLastD w := by
    rw [hnt, getLastD_cons, getLastD_cons, getLastD_cons]
  have hnyz : G.node y ≠ z := by
    rw [hlast]
    exact hne _ (getLastD_mem_cons w p)
  have hnxz : G.node x ≠ z := by rw [hnx]; exact hyz
  have hnodez : G.node z ≠ z := fun hc => hwz (G.node.injective (hnw.trans hc.symm))
  have hen : G.edge (G.node z) = y := G.face.injective ((G.nodeK z).trans hfy.symm)
  have hfez : G.face (G.edge z) = w := G.node.injective ((G.edgeK z).trans hnw.symm)
  set q : List (Walkup G z) := p.attachWith (· ≠ z) hneP with hq
  have hmapq : q.map Subtype.val = p := List.attachWith_map_subtype_val hneP
  have hmapl : ((⟨x, hxz⟩ : Walkup G z) :: (⟨y, hyz⟩ : Walkup G z) ::
      (⟨w, hwz⟩ : Walkup G z) :: q).map Subtype.val = x :: y :: w :: p := by
    rw [List.map_cons, List.map_cons, List.map_cons, hmapq]
  refine hJF z _ ((G.walkupF z).moebiusPath_of_data (x := ⟨x, hxz⟩)
    (p := (⟨y, hyz⟩ : Walkup G z) :: (⟨w, hwz⟩ : Walkup G z) :: q)
    (t := ⟨y, hyz⟩) ⟨?_, ?_, ?_, ?_⟩)
  · refine List.Nodup.of_map Subtype.val ?_
    rw [hmapl]
    refine List.nodup_cons.mpr ⟨fun hc => hxnotin ?_, List.nodup_cons.mpr
      ⟨fun hc => hynotin (List.mem_cons_of_mem _ hc), (List.nodup_cons.mp hnd3).2⟩⟩
    rcases List.mem_cons.mp hc with hc | hc
    · exact hc ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)
  · refine List.IsChain.cons_cons (clink_walkupF_of_clink G z ?_ hchain1.1)
      (List.IsChain.cons_cons ?_ ?_)
    · rw [hfez]; exact hyw
    · exact Or.inr (walkupF_face_eq_jump G z hnodez hnw (by rw [hen]; exact hyz) hen.symm)
    · refine isChain_clink_walkupF G z ?_ (by rw [List.map_cons, hmapq]; exact hchain3.2)
      intro u hu
      rw [hfez]
      have hup : u.val ∈ p := by rw [← hmapq]; exact List.mem_map_of_mem hu
      exact fun hc => (List.nodup_cons.mp (List.nodup_cons.mp hnd3).2).1 (hc ▸ hup)
  · refine Subtype.ext ?_
    have hgl := getLastD_map (Subtype.val (p := fun v : D => v ≠ z))
      ((⟨y, hyz⟩ : Walkup G z) :: (⟨w, hwz⟩ : Walkup G z) :: q) ⟨x, hxz⟩
    rw [List.map_cons, List.map_cons, hmapq] at hgl
    rw [walkupF_node, skip_val_of_ne (u := (⟨y, hyz⟩ : Walkup G z)) hnyz, ← hgl,
      getLastD_cons, getLastD_cons, hlast]
  · have hnodex : (G.walkupF z).node (⟨x, hxz⟩ : Walkup G z) = ⟨y, hyz⟩ :=
      Subtype.ext (by rw [walkupF_node, skip_val_of_ne (u := (⟨x, hxz⟩ : Walkup G z)) hnxz, hnx])
    rw [hnodex]
    exact Mem2.cons_self (Or.inl rfl)
private theorem cycleCount_eq_one_of_three [Fintype D] {f : Perm D} {x y z : D}
    (hmem : ∀ v : D, v = x ∨ v = y ∨ v = z) (hfx : f x = y) (hfy : f y = z) :
    cycleCount f = 1 := by
  have hxy : f.SameCycle x y := ⟨1, by simpa using hfx⟩
  have hyz : f.SameCycle y z := ⟨1, by simpa using hfy⟩
  have hsc : ∀ v : D, f.SameCycle x v := by
    intro v
    rcases hmem v with rfl | rfl | rfl
    · exact Equiv.Perm.SameCycle.refl f v
    · exact hxy
    · exact hxy.trans hyz
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => ?_⟩, ⟨Quotient.mk _ x⟩⟩
  refine Quotient.inductionOn₂ a b fun u v => Quotient.sound ?_
  exact (hsc u).symm.trans (hsc v)
private theorem compCount_eq_one_of_three [Fintype D] {x y z : D}
    (hmem : ∀ v : D, v = x ∨ v = y ∨ v = z) (hfx : G.face x = y) (hfy : G.face y = z) :
    G.compCount = 1 := by
  have hxy : Relation.EqvGen G.GLink x y := Relation.EqvGen.rel _ _ (hfx ▸ G.glink_face x)
  have hyz : Relation.EqvGen G.GLink y z := Relation.EqvGen.rel _ _ (hfy ▸ G.glink_face y)
  have hsc : ∀ v : D, Relation.EqvGen G.GLink x v := by
    intro v
    rcases hmem v with rfl | rfl | rfl
    · exact Relation.EqvGen.refl _
    · exact hxy
    · exact Relation.EqvGen.trans _ _ _ hxy hyz
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => ?_⟩, ⟨Quotient.mk _ x⟩⟩
  refine Quotient.inductionOn₂ a b fun u v => Quotient.sound ?_
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hsc u)) (hsc v)
private theorem card_eq_three [Fintype D] {x y z : D} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hmem : ∀ v : D, v = x ∨ v = y ∨ v = z) : Nat.card D = 3 := by
  classical
  have huniv : (Finset.univ : Finset D) = {x, y, z} := by
    ext v
    simpa using hmem v
  rw [Nat.card_eq_fintype_card, Fintype.card, huniv]
  simp [hxy, hxz, hyz]
private theorem not_planar_of_three [Fintype D] {x y z : D} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hmem : ∀ v : D, v = x ∨ v = y ∨ v = z) (hfx : G.face x = y)
    (hfy : G.face y = z) (hnx : G.node x = y) (hny : G.node y = z) : ¬ G.Planar := by
  have hnz : G.node z = x := by
    rcases hmem (G.node z) with h | h | h
    · exact h
    · exact absurd (G.node.injective (h.trans hnx.symm)) hxz.symm
    · exact absurd (G.node.injective (h.trans hny.symm)) hyz.symm
  have hfz : G.face z = x := by
    rcases hmem (G.face z) with h | h | h
    · exact h
    · exact absurd (G.face.injective (h.trans hfx.symm)) hxz.symm
    · exact absurd (G.face.injective (h.trans hfy.symm)) hyz.symm
  have hex : G.edge x = y := by
    have h1 : G.node (G.face (G.edge x)) = x := G.edgeK x
    have h2 : G.node (G.face y) = x := by rw [hfy, hnz]
    exact G.face.injective (G.node.injective (h1.trans h2.symm))
  have hey : G.edge y = z := by
    have h1 : G.node (G.face (G.edge y)) = y := G.edgeK y
    have h2 : G.node (G.face z) = y := by rw [hfz, hnx]
    exact G.face.injective (G.node.injective (h1.trans h2.symm))
  simp only [Planar, genus, EulerLhs, EulerRhs,
    compCount_eq_one_of_three G hmem hfx hfy,
    cycleCount_eq_one_of_three hmem hex hey,
    cycleCount_eq_one_of_three hmem hnx hny,
    cycleCount_eq_one_of_three hmem hfx hfy,
    card_eq_three hxy hxz hyz hmem]
  decide
omit [DecidableEq D] in
private theorem jordan_of_card_le : ∀ (n : ℕ) {D : Type*} [DecidableEq D] [Fintype D]
    (G : Hypermap D), Fintype.card D ≤ n → G.Planar → G.Jordan := by
  intro n
  induction n with
  | zero =>
    intro D _ _ G hn _ q hq
    have hD : IsEmpty D := Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp hn)
    match q with
    | [] => exact hq
    | x :: p => exact isEmptyElim x
  | succ n ih =>
    intro D _ _ G hn hplanar q hq
    have hlt : ∀ w : D, Fintype.card (Walkup G w) ≤ n := by
      intro w
      have hcw := card_walkup G w
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcw
      omega
    have hJE : ∀ w : D, (G.walkupE w).Jordan := fun w =>
      ih (G.walkupE w) (hlt w) (planar_walkupE G w hplanar)
    have hJN : ∀ w : D, (G.walkupN w).Jordan := fun w =>
      ih (G.walkupN w) (hlt w) (planar_walkupN G w hplanar)
    have hJF : ∀ w : D, (G.walkupF w).Jordan := fun w =>
      ih (G.walkupF w) (hlt w) (planar_walkupF G w hplanar)
    match q, hq with
    | [], hq => exact hq
    | x :: p, hq =>
      obtain ⟨hnodup, hchain, hmem2⟩ := hq
      have hd : G.MoebiusData x p (G.node⁻¹ (p.getLastD x)) :=
        ⟨hnodup, hchain, by simp, hmem2⟩
      clear hmem2 hchain hnodup
      match p, hd with
      | [], hd =>
        obtain ⟨-, -, -, hm⟩ := hd
        obtain ⟨p₁, p₂, hp, -⟩ := hm
        simp at hp
      | [y], hd => exact not_moebiusData_singleton G hd
      | y :: z :: p', hd =>
        have hfx := face_head_of_moebiusData G hJE hd
        have hfy := face_snd_of_moebiusData G hJF hd hfx
        have hty := crossing_eq_of_moebiusData G hJE hd hfx hfy
        rw [hty] at hd
        have hnx := node_head_of_moebiusData G hJN hd hfx hfy
        match p', hd with
        | [], hd =>
          have hmemall := mem_of_moebiusData G hJE hd
          obtain ⟨hnodup, -, hnt, -⟩ := hd
          have hny : G.node y = z := by
            rw [hnt, getLastD_cons, getLastD_cons]
            rfl
          have hxnotin : x ∉ [y, z] := (List.nodup_cons.mp hnodup).1
          have hxy : x ≠ y := fun hc => hxnotin (hc ▸ List.mem_cons_self)
          have hxz : x ≠ z := fun hc =>
            hxnotin (by rw [hc]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          have hyz : y ≠ z := fun hc =>
            (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 (hc ▸ List.mem_cons_self)
          refine not_planar_of_three G hxy hxz hyz ?_ hfx hfy hnx hny hplanar
          intro v
          have hv := hmemall v
          rcases List.mem_cons.mp hv with h | h
          · exact Or.inl h
          · rcases List.mem_cons.mp h with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (List.mem_singleton.mp h))
        | w :: p'', hd =>
          have hnw := node_fourth_of_moebiusData G hJE hd hfy hnx
          exact not_moebiusData_four G hJF hd hfy hnx hnw
omit [DecidableEq D] in
theorem Planar.jordan [Finite D] (h : G.Planar) : G.Jordan := by
  classical
  have := Fintype.ofFinite D
  exact jordan_of_card_le (Fintype.card D) G le_rfl h
end Hypermap
end FourColor
end

-- Path
section
namespace FourColor
variable {α : Type*} {r : α → α → Prop}
theorem getLastD_cons (x y : α) (p : List α) : (y :: p).getLastD x = p.getLastD y := by
  match p with
  | [] => rfl
  | c :: p => rfl
theorem getLastD_mem_cons (x : α) (p : List α) : p.getLastD x ∈ x :: p := by
  match p with
  | [] => simp
  | y :: p => exact List.mem_cons_of_mem _ (List.getLast_mem _)
theorem getLastD_map {β : Type*} (f : α → β) (p : List α) (a : α) :
    (p.map f).getLastD (f a) = f (p.getLastD a) := by
  match p with
  | [] => rfl
  | y :: p =>
    show ((y :: p).map f).getLast (by simp) = f ((y :: p).getLast (by simp))
    rw [List.getLast_map]
theorem getLastD_append_cons (x a : α) (p q : List α) :
    (p ++ a :: q).getLastD x = q.getLastD a := by
  induction p generalizing x with
  | nil => exact getLastD_cons x a q
  | cons b p ih => rw [List.cons_append, getLastD_cons, ih]
theorem getLast?_cons_eq_some (x : α) : ∀ (q : List α),
    (x :: q).getLast? = some (q.getLastD x)
  | [] => rfl
  | c :: q => by
    rw [List.getLast?_cons_cons, getLast?_cons_eq_some c q, getLastD_cons]
theorem isChain_append_cons : ∀ {l₁ : List α} {x y : α} {l₂ : List α},
    List.IsChain r (x :: l₁) → r (l₁.getLastD x) y → List.IsChain r (y :: l₂) →
      List.IsChain r ((x :: l₁) ++ y :: l₂) := by
  intro l₁
  induction l₁ with
  | nil => intro x y l₂ _ hstep h₂; exact List.IsChain.cons_cons hstep h₂
  | cons c l₁ ih =>
    intro x y l₂ h₁ hstep h₂
    obtain ⟨hxc, htail⟩ := List.isChain_cons_cons.mp h₁
    rw [List.cons_append]
    refine List.IsChain.cons_cons hxc ?_
    exact ih htail (by rwa [getLastD_cons] at hstep) h₂
theorem List.IsChain.exists_nodup {x : α} : ∀ {p : List α}, List.IsChain r (x :: p) →
    ∃ q : List α, List.IsChain r (x :: q) ∧ (x :: q).Nodup ∧
      q.getLastD x = p.getLastD x ∧ ∀ w ∈ q, w ∈ p := by
  intro p
  induction p generalizing x with
  | nil => exact fun _ => ⟨[], List.IsChain.singleton x, by simp, rfl, by simp⟩
  | cons a p ih =>
    intro hp
    obtain ⟨hxa, hchain⟩ := List.isChain_cons_cons.mp hp
    obtain ⟨q, hq, hnodup, hlast, hsub⟩ := ih hchain
    by_cases hx : x ∈ a :: q
    ·
      obtain ⟨q₁, q₂, hsplit⟩ := List.append_of_mem hx
      have hq' : List.IsChain r (q₁ ++ x :: q₂) := hsplit ▸ hq
      have hnodup' : (q₁ ++ x :: q₂).Nodup := hsplit ▸ hnodup
      refine ⟨q₂, (List.isChain_append.mp hq').2.1, (List.nodup_append.mp hnodup').2.1, ?_, ?_⟩
      · rw [getLastD_cons x a p, ← hlast, ← getLastD_append_cons x x q₁ q₂, ← hsplit,
          getLastD_cons]
      · intro w hw
        have hwq : w ∈ a :: q := by rw [hsplit]; simp [hw]
        rcases List.mem_cons.mp hwq with rfl | hwq
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub w hwq)
    · refine ⟨a :: q, List.IsChain.cons_cons hxa hq,
        List.nodup_cons.mpr ⟨hx, hnodup⟩, ?_, ?_⟩
      · rw [getLastD_cons, getLastD_cons, hlast]
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub w hw)
end FourColor
end

-- Orbit
section
namespace FourColor
open Equiv Equiv.Perm Function
variable {D : Type*}
noncomputable def orbitList (f : Perm D) (x : D) : List D :=
  (List.range (minimalPeriod f x)).map fun n => (f ^ n) x
@[simp] theorem length_orbitList (f : Perm D) (x : D) :
    (orbitList f x).length = minimalPeriod f x := by
  simp [orbitList]
theorem isPeriodicPt_orderOf [Finite D] (f : Perm D) (x : D) :
    IsPeriodicPt f (orderOf f) x := by
  show f^[orderOf f] x = x
  rw [Perm.iterate_eq_pow, pow_orderOf_eq_one]
  rfl
theorem minimalPeriod_pos [Finite D] (f : Perm D) (x : D) : 0 < minimalPeriod f x :=
  (isPeriodicPt_orderOf f x).minimalPeriod_pos (orderOf_pos f)
theorem orbitList_ne_nil [Finite D] (f : Perm D) (x : D) : orbitList f x ≠ [] := by
  intro h
  have := length_orbitList f x
  rw [h, List.length_nil] at this
  exact absurd this.symm (minimalPeriod_pos f x).ne'
theorem pow_minimalPeriod (f : Perm D) (x : D) : (f ^ minimalPeriod f x) x = x := by
  have h := isPeriodicPt_minimalPeriod f x
  rwa [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow] at h
theorem mem_orbitList [Finite D] {f : Perm D} {x y : D} :
    y ∈ orbitList f x ↔ f.SameCycle x y := by
  constructor
  · rintro hy
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hy
    exact ⟨n, by simp⟩
  · intro h
    rw [sameCycle_iff_reflTransGen] at h
    obtain ⟨n, hn⟩ := exists_pow_of_reflTransGen h
    refine List.mem_map.mpr ⟨n % minimalPeriod f x, ?_, ?_⟩
    · exact List.mem_range.mpr (Nat.mod_lt _ (minimalPeriod_pos f x))
    · have := iterate_mod_minimalPeriod_eq (f := (f : D → D)) (x := x) (n := n)
      rw [Perm.iterate_eq_pow, Perm.iterate_eq_pow] at this
      rw [this, hn]
theorem nodup_orbitList (f : Perm D) (x : D) : (orbitList f x).Nodup := by
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj hij
  refine iterate_injOn_Iio_minimalPeriod (f := (f : D → D)) (x := x)
    (List.mem_range.mp hi) (List.mem_range.mp hj) ?_
  simpa [Perm.iterate_eq_pow] using hij
theorem isChain_map_range (f : Perm D) : ∀ (n : ℕ) (g : ℕ → D),
    (∀ i, g (i + 1) = f (g i)) →
      List.IsChain (fun a b => b = f a) ((List.range n).map g) := by
  intro n
  induction n with
  | zero => intro g _; simp
  | succ n ih =>
    intro g hg
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine List.isChain_cons.mpr ⟨?_, ih (g ∘ Nat.succ) fun i => hg (i + 1)⟩
    intro b hb
    match n with
    | 0 => simp at hb
    | m + 1 =>
      rw [List.range_succ_eq_map, List.map_cons] at hb
      rw [List.head?_cons, Option.mem_def, Option.some_inj] at hb
      rw [← hb]
      exact hg 0
theorem isChain_orbitList (f : Perm D) (x : D) :
    List.IsChain (fun a b => b = f a) (orbitList f x) :=
  isChain_map_range f _ _ fun i => by rw [pow_succ']; rfl
theorem head_orbitList [Finite D] (f : Perm D) (x : D) :
    (orbitList f x).headD x = x := by
  have hpos := minimalPeriod_pos f x
  match h : minimalPeriod f x with
  | 0 => exact absurd h hpos.ne'
  | m + 1 => simp [orbitList, h, List.range_succ_eq_map]
theorem apply_getLastD_orbitList [Finite D] (f : Perm D) (x : D) :
    f ((orbitList f x).getLastD x) = x := by
  have hpos := minimalPeriod_pos f x
  match h : minimalPeriod f x with
  | 0 => exact absurd h hpos.ne'
  | m + 1 =>
    have hlast : (orbitList f x).getLastD x = (f ^ m) x := by
      have : orbitList f x = (List.range (m + 1)).map fun n => (f ^ n) x := by
        rw [orbitList, h]
      rw [this, List.range_succ, List.map_append, List.map_cons, List.map_nil,
        getLastD_append_cons]
      rfl
    have hp : (f ^ (m + 1)) x = x := by
      have hpm := pow_minimalPeriod f x
      rwa [h] at hpm
    rw [hlast, ← Perm.mul_apply, ← pow_succ']
    exact hp
end FourColor
end

-- Seq
section
namespace FourColor
variable {α β : Type*}
def pairmap (f : α → α → β) : α → List α → List β
  | _, [] => []
  | x, y :: l => f x y :: pairmap f y l
def scanl (g : α → β → α) : α → List β → List α
  | _, [] => []
  | x, y :: l => g x y :: scanl g (g x y) l
@[simp] theorem pairmap_nil (f : α → α → β) (x : α) : pairmap f x [] = [] := rfl
@[simp] theorem pairmap_cons (f : α → α → β) (x y : α) (l : List α) :
    pairmap f x (y :: l) = f x y :: pairmap f y l := rfl
@[simp] theorem scanl_nil (g : α → β → α) (x : α) : scanl g x [] = [] := rfl
@[simp] theorem scanl_cons (g : α → β → α) (x : α) (y : β) (l : List β) :
    scanl g x (y :: l) = g x y :: scanl g (g x y) l := rfl
@[simp] theorem length_pairmap (f : α → α → β) (x : α) (l : List α) :
    (pairmap f x l).length = l.length := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => simp [ih]
@[simp] theorem length_scanl (g : α → β → α) (x : α) (l : List β) :
    (scanl g x l).length = l.length := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => simp [ih]
theorem pairmapK {f : α → α → β} {g : α → β → α} (h : ∀ x y, g x (f x y) = y) (x : α)
    (l : List α) : scanl g x (pairmap f x l) = l := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => simp [h, ih]
theorem scanlK {f : α → α → β} {g : α → β → α} (h : ∀ x y, f x (g x y) = y) (x : α)
    (l : List β) : pairmap f x (scanl g x l) = l := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => simp [h, ih]
theorem list_scanl_eq (g : α → β → α) (x : α) (l : List β) :
    List.scanl g x l = x :: scanl g x l := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => rw [List.scanl_cons, ih]; rfl
theorem pairmap_append_singleton (f : α → α → β) (x y : α) (l : List α) :
    pairmap f x (l ++ [y]) = pairmap f x l ++ [f (l.getLastD x) y] := by
  induction l generalizing x with
  | nil => rfl
  | cons z l ih => rw [List.getLastD_cons]; simpa using ih z
theorem getD_pairmap {α β : Type*} (f : α → α → β) (x : α) (l : List α) (d : α) (db : β) :
    ∀ i, i < l.length → (pairmap f x l).getD i db = f ((x :: l).getD i d) (l.getD i d) := by
  induction l generalizing x with
  | nil => intro i hi; simp at hi
  | cons y l ih =>
    intro i hi
    match i with
    | 0 => rfl
    | i + 1 =>
      simp only [pairmap_cons, List.getD_cons_succ]
      exact ih y i (by simpa using hi)
end FourColor
end

-- Coloring
section
namespace FourColor
inductive Color | c0 | c1 | c2 | c3 deriving DecidableEq, Inhabited
instance : Fintype Color := ⟨⟨{Color.c0, Color.c1, Color.c2, Color.c3}, by decide⟩, fun c => by cases c <;> decide⟩
namespace Hypermap
open Equiv Equiv.Perm
variable {D : Type*} (G : Hypermap D)
structure Coloring (k : D → Color) : Prop where
  edge : ∀ x, k (G.edge x) ≠ k x
  face : ∀ x, k (G.face x) = k x
def FourColorable : Prop := ∃ k : D → Color, G.Coloring k
structure GraphColoring (k : D → Color) : Prop where
  edge : ∀ x, k (G.edge x) ≠ k x
  node : ∀ x, k (G.node x) = k x
def GraphFourColorable : Prop := ∃ k : D → Color, G.GraphColoring k
variable {G}
theorem coloring_dual_iff (k : D → Color) : G.dual.Coloring k ↔ G.GraphColoring k := by
  constructor
  · intro h
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have hinv : G.edge⁻¹ (G.edge x) = x := by simp
      have hx := h.edge (G.edge x)
      rw [dual_edge, hinv] at hx
      exact fun hc => hx hc.symm
    · have hinv : G.node⁻¹ (G.node x) = x := by simp
      have hx := h.face (G.node x)
      rw [dual_face, hinv] at hx
      exact hx.symm
  · intro h
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have hinv : G.edge (G.edge⁻¹ x) = x := by simp
      have hx := h.edge (G.edge⁻¹ x)
      rw [hinv] at hx
      rw [dual_edge]
      exact fun hc => hx hc.symm
    · have hinv : G.node (G.node⁻¹ x) = x := by simp
      have hx := h.node (G.node⁻¹ x)
      rw [hinv] at hx
      rw [dual_face]
      exact hx.symm
theorem fourColorable_dual_iff : G.dual.FourColorable ↔ G.GraphFourColorable :=
  exists_congr fun k => coloring_dual_iff k
end Hypermap
end FourColor
end

-- Patch
section
namespace FourColor
open Equiv Equiv.Perm
variable {D Dd Dr : Type*}
private theorem sameCycle_iff_mem [Finite D] {f : Perm D} {r : List D}
    (hcyc : IsCyclicChain (fun u v => v = f u) r) {x : D} (hx : x ∈ r) (y : D) :
    f.SameCycle x y ↔ y ∈ r := by
  constructor
  · intro hxy
    have hxy' : Relation.ReflTransGen (fun a b => b = f a) x y :=
      (sameCycle_iff_reflTransGen f x y).mp hxy
    clear hxy
    induction hxy' with
    | refl => exact hx
    | tail _ hbc ih =>
      rw [hbc]
      exact mem_of_isCyclicChain hcyc ih
  · intro hy
    exact sameCycle_of_mem_isChain hcyc.isChain hx hy
private theorem mem_iff_apply_mem [Finite D] {f : Perm D} {r : List D}
    (hcyc : IsCyclicChain (fun u v => v = f u) r) (x : D) : f x ∈ r ↔ x ∈ r := by
  constructor
  · intro h
    exact (sameCycle_iff_mem hcyc h x).mp (sameCycle_apply_left.mpr (SameCycle.refl _ _))
  · intro h
    exact mem_of_isCyclicChain hcyc h
private theorem getElem_succ {f : D → D} {r : List D}
    (hcyc : IsCyclicChain (fun u v => v = f u) r) {i k : ℕ} {hi : i < r.length}
    {hk : k < r.length} (hik : k = (i + 1) % r.length) : r[k] = f r[i] := by
  rcases Nat.lt_or_ge (i + 1) r.length with hlt | hge
  · have hk' : k = i + 1 := by rw [hik, Nat.mod_eq_of_lt hlt]
    subst hk'
    exact hcyc.isChain.getElem i hlt
  · have hi1 : i + 1 = r.length := by omega
    have hi' : r.length - 1 = i := by omega
    have hk0 : k = 0 := by rw [hik, hi1, Nat.mod_self]
    subst hk0
    have hmem1 : r[i] ∈ r.getLast? := by
      rw [Option.mem_def, List.getLast?_eq_getElem?, hi', List.getElem?_eq_getElem hi]
    have hmem2 : r[0] ∈ r.head? := by
      rw [Option.mem_def, List.head?_eq_getElem?, List.getElem?_eq_getElem]
    exact hcyc.2 _ hmem1 _ hmem2
private theorem cyclicNext_eq {f : D → D} {r : List D}
    (hcyc : IsCyclicChain (fun u v => v = f u) r) {x y : D} (h : CyclicNext r x y) :
    y = f x := by
  obtain ⟨n, t, hrot, rfl⟩ := h
  have hc : IsCyclicChain (fun u v => v = f u) (x :: t) := by
    rw [← hrot]
    exact isCyclicChain_rotate.mpr hcyc
  match t with
  | [] => simpa using isCyclicChain_singleton.mp hc
  | z :: t' => simpa using (List.isChain_cons_cons.mp hc.isChain).1
private theorem cyclic_index_iff {n i j k l : ℕ} (hi : i < n) (hj : j < n)
    (hk : k = (i + 1) % n) (hl : l = (j + 1) % n) : n - 1 - k = j ↔ n - 1 - i = l := by
  subst hk; subst hl
  rcases Nat.lt_or_ge (i + 1) n with h1 | h1
  · rw [Nat.mod_eq_of_lt h1]
    rcases Nat.lt_or_ge (j + 1) n with h2 | h2
    · rw [Nat.mod_eq_of_lt h2]; omega
    · have h3 : j + 1 = n := by omega
      rw [h3, Nat.mod_self]; omega
  · have h4 : i + 1 = n := by omega
    rw [h4, Nat.mod_self]
    rcases Nat.lt_or_ge (j + 1) n with h2 | h2
    · rw [Nat.mod_eq_of_lt h2]; omega
    · have h3 : j + 1 = n := by omega
      rw [h3, Nat.mod_self]; omega
private theorem cface_iterate (H : Hypermap D) (n : ℕ) (x : D) : H.CFace x (H.face^[n] x) :=
  ⟨(n : ℤ), by rw [zpow_natCast, Perm.coe_pow]⟩
private theorem sameCycle_iterate {A : Type*} (f : Perm A) (n : ℕ) (x : A) :
    f.SameCycle x (f^[n] x) := ⟨(n : ℤ), by rw [zpow_natCast, Perm.coe_pow]⟩
private theorem iterate_mem_iff {A : Type*} {f : Perm A} {l : List A}
    (h : ∀ x, f x ∈ l ↔ x ∈ l) (n : ℕ) (x : A) : f^[n] x ∈ l ↔ x ∈ l := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', h, ih]
private theorem sameCycle_iff_mem_aux {A : Type*} [Finite A] {f : Perm A} {l : List A}
    (h : ∀ x, f x ∈ l ↔ x ∈ l) {x y : A} (hxy : f.SameCycle x y) (hx : x ∈ l) : y ∈ l := by
  obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
  rw [Perm.coe_pow] at hn
  rw [← hn]
  exact (iterate_mem_iff h n x).mpr hx
private def Meets {A : Type*} (s : Setoid A) (p : A → Prop) (q : Quotient s) : Prop :=
  ∃ x, Quotient.mk s x = q ∧ p x
private theorem card_split {X : Type*} [Finite X] (P : X → Prop) :
    Nat.card X = Nat.card {x // P x} + Nat.card {x // ¬ P x} := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl P).symm
private theorem card_subtype_true {X : Type*} : Nat.card {_x : X // True} = Nat.card X :=
  Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)
private theorem card_quotient_eq {A B : Type*} {s : Setoid A} {t : Setoid B} (ι : A → B)
    (P : Quotient s → Prop) (Q : Quotient t → Prop)
    (hwd : ∀ x y : A, s.r x y ↔ t.r (ι x) (ι y))
    (hPQ : ∀ x : A, P (Quotient.mk s x) ↔ Q (Quotient.mk t (ι x)))
    (hsurj : ∀ q, Q q → ∃ x : A, Quotient.mk t (ι x) = q) :
    Nat.card {p : Quotient s // P p} = Nat.card {q : Quotient t // Q q} := by
  have hmap : ∀ x y : A, x ≈ y → ι x ≈ ι y := fun x y h => (hwd x y).mp h
  refine Nat.card_congr (Equiv.ofBijective
    (fun u => ⟨Quotient.map ι hmap u.1, ?_⟩) ⟨?_, ?_⟩)
  · induction u with | mk p hp => ?_
    revert hp
    refine Quotient.inductionOn p ?_
    intro x hx
    exact (hPQ x).mp hx
  · rintro ⟨p, hp⟩ ⟨p', hp'⟩ heq
    have heq' : Quotient.map ι hmap p = Quotient.map ι hmap p' := congrArg Subtype.val heq
    refine Subtype.ext ?_
    change p = p'
    clear heq
    clear hp hp'
    revert heq'
    refine Quotient.inductionOn₂ p p' ?_
    intro x y h
    exact Quotient.sound ((hwd x y).mpr (Quotient.exact h))
  · rintro ⟨q, hq⟩
    obtain ⟨x, hx⟩ := hsurj q hq
    refine ⟨⟨Quotient.mk s x, (hPQ x).mpr (by rw [hx]; exact hq)⟩, Subtype.ext ?_⟩
    exact hx
private theorem card_meets_eq_zero {A : Type*} {s : Setoid A} {p : A → Prop}
    (hp : ∀ x, ¬ p x) : Nat.card {q : Quotient s // Meets s p q} = 0 := by
  have : IsEmpty {q : Quotient s // Meets s p q} :=
    ⟨fun u => by obtain ⟨x, -, hx⟩ := u.2; exact hp x hx⟩
  exact Nat.card_of_isEmpty
private theorem card_meets_eq_one {A : Type*} {s : Setoid A} {p : A → Prop} {x₀ : A}
    (hx₀ : p x₀) (hall : ∀ x, p x → s.r x₀ x) :
    Nat.card {q : Quotient s // Meets s p q} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨⟨Quotient.mk s x₀, ⟨x₀, rfl, hx₀⟩⟩⟩⟩
  rintro ⟨q, x, rfl, hx⟩ ⟨q', y, rfl, hy⟩
  exact Subtype.ext (Quotient.sound (s.trans (s.symm (hall x hx)) (hall y hy)))
private theorem card_mem_list {A : Type*} {l : List A} (h : l.Nodup) :
    Nat.card {x : A // x ∈ l} = l.length := by
  classical
  have hrw : Nat.card {x : A // x ∈ l} = Nat.card {x : A // x ∈ l.toFinset} := by
    simp only [List.mem_toFinset]
  rw [hrw, Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup h]
private theorem cycleCount_pair {A B C : Type*} [Finite A] [Finite B] [Finite C]
    {f : Perm A} {g : Perm B} {fG : Perm C} {a : A → C} {b : B → C} {l : List A}
    (hinja : Function.Injective a) (hinjb : Function.Injective b)
    (hb : ∀ y, b (g y) = fG (b y)) (ha : ∀ x ∉ l, a (f x) = fG (a x))
    (hl : ∀ x, f x ∈ l ↔ x ∈ l)
    (hcover : ∀ z : C, z ∉ Set.range b → z ∈ Set.range a)
    (hmem : ∀ x : A, a x ∈ Set.range b ↔ x ∈ l)
    (hcycle : ∀ x ∈ l, ∀ y ∈ l, f.SameCycle x y) :
    cycleCount f + cycleCount g = cycleCount fG + min l.length 1 := by
  classical
  have hinvb : ∀ z : C, z ∈ Set.range b ↔ fG z ∈ Set.range b := by
    intro z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨g y, hb y⟩
    · rintro ⟨y, hy⟩
      refine ⟨g⁻¹ y, fG.injective ?_⟩
      have h := hb (g⁻¹ y)
      rw [show g (g⁻¹ y) = y by simp] at h
      rw [← h, hy]
  have hinvb' : ∀ {z z' : C}, fG.SameCycle z z' → (z ∈ Set.range b ↔ z' ∈ Set.range b) := by
    intro z z' h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [Perm.coe_pow] at hn
    rw [← hn]
    clear hn
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply' fG n z, ← hinvb]; exact ih
  have hiterb : ∀ (n : ℕ) (y : B), b (g^[n] y) = fG^[n] (b y) := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply' g n y, hb, ih, Function.iterate_succ_apply']
  have hitera : ∀ (n : ℕ) (x : A), x ∉ l → a (f^[n] x) = fG^[n] (a x) := by
    intro n
    induction n with
    | zero => intro x _; simp
    | succ n ih =>
      intro x hx
      have hnb : f^[n] x ∉ l := fun hm => hx ((iterate_mem_iff hl n x).mp hm)
      rw [Function.iterate_succ_apply' f n x, ha _ hnb, ih x hx, Function.iterate_succ_apply']
  have hcycb : ∀ y y' : B, g.SameCycle y y' ↔ fG.SameCycle (b y) (b y') := by
    intro y y'
    constructor
    · intro h
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      rw [Perm.coe_pow] at hn
      rw [← hn, hiterb]
      exact sameCycle_iterate fG n (b y)
    · intro h
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      rw [Perm.coe_pow, ← hiterb] at hn
      rw [← hinjb hn]
      exact sameCycle_iterate g n y
  have hcyca : ∀ (x x' : A), x ∉ l → (f.SameCycle x x' ↔ fG.SameCycle (a x) (a x')) := by
    intro x x' hx
    constructor
    · intro h
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      rw [Perm.coe_pow] at hn
      rw [← hn, hitera n x hx]
      exact sameCycle_iterate fG n (a x)
    · intro h
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      rw [Perm.coe_pow, ← hitera n x hx] at hn
      rw [← hinja hn]
      exact sameCycle_iterate f n x
  set S := Setoid.comap (Subtype.val : {x : A // x ∉ l} → A) (SameCycle.setoid f) with hS
  have h1 : cycleCount f
      = Nat.card {q : Quotient (SameCycle.setoid f) // Meets _ (· ∈ l) q}
        + Nat.card {q : Quotient (SameCycle.setoid f) // ¬ Meets _ (· ∈ l) q} :=
    card_split _
  have h2 : Nat.card {q : Quotient (SameCycle.setoid f) // Meets _ (· ∈ l) q}
      = min l.length 1 := by
    match l, hcycle with
    | [], _ => simpa using card_meets_eq_zero (s := SameCycle.setoid f) (by simp)
    | x₀ :: t, hcycle =>
      have h := card_meets_eq_one (s := SameCycle.setoid f) (x₀ := x₀)
        (p := (· ∈ x₀ :: t)) (by simp) (fun x hx => hcycle x₀ (by simp) x hx)
      simpa using h
  have h3 : Nat.card (Quotient S)
      = Nat.card {q : Quotient (SameCycle.setoid f) // ¬ Meets _ (· ∈ l) q} := by
    rw [← card_subtype_true]
    refine card_quotient_eq Subtype.val _ _ (fun u v => Iff.rfl) ?_ ?_
    · intro u
      simp only [true_iff]
      rintro ⟨x, hx, hxl⟩
      exact u.2 ((sameCycle_iff_mem_aux (f := f) hl (Quotient.exact hx) hxl))
    · intro q hq
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      have hx : x ∉ l := fun hm => hq ⟨x, rfl, hm⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have h4 : cycleCount fG
      = Nat.card {q : Quotient (SameCycle.setoid fG) // Meets _ (· ∈ Set.range b) q}
        + Nat.card {q : Quotient (SameCycle.setoid fG) // ¬ Meets _ (· ∈ Set.range b) q} :=
    card_split _
  have h5 : cycleCount g
      = Nat.card {q : Quotient (SameCycle.setoid fG) // Meets _ (· ∈ Set.range b) q} := by
    change Nat.card (Quotient (SameCycle.setoid g)) = _
    rw [← card_subtype_true]
    refine card_quotient_eq b _ _ hcycb ?_ ?_
    · intro y
      simp only [true_iff]
      exact ⟨b y, rfl, ⟨y, rfl⟩⟩
    · intro q hq
      obtain ⟨z, hz, y, rfl⟩ := hq
      exact ⟨y, hz⟩
  have h6 : Nat.card (Quotient S)
      = Nat.card {q : Quotient (SameCycle.setoid fG) // ¬ Meets _ (· ∈ Set.range b) q} := by
    rw [← card_subtype_true]
    refine card_quotient_eq (fun u : {x : A // x ∉ l} => a u.val) _ _
      (fun u v => hcyca u.val v.val u.2) ?_ ?_
    · intro u
      simp only [true_iff]
      rintro ⟨z, hz, hzb⟩
      have := (hinvb' (Quotient.exact hz)).mp hzb
      exact u.2 ((hmem u.val).mp this)
    · intro q hq
      obtain ⟨z, rfl⟩ := Quotient.exists_rep q
      have hz : z ∉ Set.range b := fun hm => hq ⟨z, rfl, hm⟩
      obtain ⟨x, rfl⟩ := hcover z hz
      exact ⟨⟨x, fun hm => hz ((hmem x).mpr hm)⟩, rfl⟩
  omega
private theorem eqvGen_map {A B : Type*} {r : A → A → Prop} {s : B → B → Prop} (f : A → B)
    (h : ∀ x y, r x y → Relation.EqvGen s (f x) (f y)) {x y : A}
    (hxy : Relation.EqvGen r x y) : Relation.EqvGen s (f x) (f y) := by
  induction hxy with
  | rel x y hr => exact h x y hr
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
private theorem eqvGen_glink_of_cedge [Finite D] (H : Hypermap D) {x y : D}
    (h : H.CEdge x y) : Relation.EqvGen H.GLink x y := by
  have h' : Relation.ReflTransGen (fun a b => b = H.edge a) x y :=
    (sameCycle_iff_reflTransGen H.edge x y).mp h
  clear h
  induction h' with
  | refl => exact Relation.EqvGen.refl _
  | @tail b c _ hbc ih =>
    exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (Or.inl hbc))
private theorem eqvGen_glink_of_cnode [Finite D] (H : Hypermap D) {x y : D}
    (h : H.CNode x y) : Relation.EqvGen H.GLink x y := by
  have h' : Relation.ReflTransGen (fun a b => b = H.node a) x y :=
    (sameCycle_iff_reflTransGen H.node x y).mp h
  clear h
  induction h' with
  | refl => exact Relation.EqvGen.refl _
  | @tail b c _ hbc ih =>
    exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (Or.inr (Or.inl hbc)))
private theorem eqvGen_glink_of_cface [Finite D] (H : Hypermap D) {x y : D}
    (h : H.CFace x y) : Relation.EqvGen H.GLink x y := by
  have h' : Relation.ReflTransGen (fun a b => b = H.face a) x y :=
    (sameCycle_iff_reflTransGen H.face x y).mp h
  clear h
  induction h' with
  | refl => exact Relation.EqvGen.refl _
  | @tail b c _ hbc ih =>
    exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (Or.inr (Or.inr hbc)))
private theorem comp_edge (H : Hypermap D) (x : D) :
    Quotient.mk H.gcompSetoid (H.edge x) = Quotient.mk H.gcompSetoid x :=
  Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (H.glink_edge x)))
private theorem comp_node (H : Hypermap D) (x : D) :
    Quotient.mk H.gcompSetoid (H.node x) = Quotient.mk H.gcompSetoid x :=
  Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (H.glink_node x)))
private theorem comp_face (H : Hypermap D) (x : D) :
    Quotient.mk H.gcompSetoid (H.face x) = Quotient.mk H.gcompSetoid x :=
  Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (H.glink_face x)))
structure Hypermap.PlainOn (G : Hypermap D) (A : Set D) : Prop where
  edge_edge : ∀ x ∈ A, G.edge (G.edge x) = x
  edge_ne : ∀ x ∈ A, G.edge x ≠ x
namespace Hypermap
theorem plainOn_univ_iff {G : Hypermap D} : G.PlainOn Set.univ ↔ G.Plain :=
  ⟨fun h => ⟨fun x => h.edge_edge x (Set.mem_univ x), fun x => h.edge_ne x (Set.mem_univ x)⟩,
   fun h => ⟨fun x _ => h.edge_edge x, fun x _ => h.edge_ne x⟩⟩
theorem Plain.plainOn {G : Hypermap D} (h : G.Plain) (A : Set D) : G.PlainOn A :=
  ⟨fun x _ => h.edge_edge x, fun x _ => h.edge_ne x⟩
end Hypermap
structure Patch (G : Hypermap D) (Gd : Hypermap Dd) (Gr : Hypermap Dr)
    (hd : Dd → D) (hr : Dr → D) (bd : List Dd) (br : List Dr) : Prop where
  injd : Function.Injective hd
  injr : Function.Injective hr
  scycle_d : Gd.Scycle (fun u v => v = Gd.edge u) bd
  cycle_r : IsCyclicChain (fun u v => v = Gr.node u) br
  nodup_r : br.Nodup
  ring : br.map hr = (bd.map hd).reverse
  range_r : ∀ x : D, x ∈ Set.range hr ↔ x ∉ Set.range hd ∨ x ∈ bd.map hd
  edge_d : ∀ ⦃xd : Dd⦄, xd ∉ bd → hd (Gd.edge xd) = G.edge (hd xd)
  node_d : ∀ xd : Dd, hd (Gd.node xd) = G.node (hd xd)
  edge_r : ∀ xr : Dr, hr (Gr.edge xr) = G.edge (hr xr)
  node_r : ∀ ⦃xr : Dr⦄, xr ∉ br → hr (Gr.node xr) = G.node (hr xr)
namespace Patch
variable {G : Hypermap D} {Gd : Hypermap Dd} {Gr : Hypermap Dr} {hd : Dd → D} {hr : Dr → D}
  {bd : List Dd} {br : List Dr}
theorem nodup_d (P : Patch G Gd Gr hd hr bd br) : bd.Nodup := P.scycle_d.nodup
theorem simple_d (P : Patch G Gd Gr hd hr bd br) : Gd.Simple bd := P.scycle_d.simple
theorem nodup_ring (P : Patch G Gd Gr hd hr bd br) : (bd.map hd).Nodup :=
  List.Nodup.map P.injd P.nodup_d
theorem range_d (P : Patch G Gd Gr hd hr bd br) (x : D) :
    x ∈ Set.range hd ↔ x ∉ Set.range hr ∨ x ∈ bd.map hd := by
  constructor
  · intro hx
    by_cases hxr : x ∈ Set.range hr
    · rcases (P.range_r x).mp hxr with h | h
      · exact absurd hx h
      · exact Or.inr h
    · exact Or.inl hxr
  · rintro (h | h)
    · by_contra hx
      exact h ((P.range_r x).mpr (Or.inl hx))
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h
      exact ⟨u, rfl⟩
theorem mem_range_or (P : Patch G Gd Gr hd hr bd br) (x : D) :
    x ∈ Set.range hd ∨ x ∈ Set.range hr := by
  by_cases h : x ∈ Set.range hd
  · exact Or.inl h
  · exact Or.inr ((P.range_r x).mpr (Or.inl h))
theorem mem_map_hr_iff (P : Patch G Gd Gr hd hr bd br) (x : D) :
    x ∈ br.map hr ↔ x ∈ bd.map hd := by
  rw [P.ring, List.mem_reverse]
theorem mem_bd_iff (P : Patch G Gd Gr hd hr bd br) (xd : Dd) :
    hd xd ∈ Set.range hr ↔ xd ∈ bd := by
  constructor
  · intro h
    rcases (P.range_r _).mp h with h' | h'
    · exact absurd ⟨xd, rfl⟩ h'
    · obtain ⟨u, hu, hux⟩ := List.mem_map.mp h'
      rwa [P.injd hux] at hu
  · intro h
    exact (P.range_r _).mpr (Or.inr (List.mem_map.mpr ⟨xd, h, rfl⟩))
theorem mem_br_iff (P : Patch G Gd Gr hd hr bd br) (xr : Dr) :
    hr xr ∈ Set.range hd ↔ xr ∈ br := by
  constructor
  · intro h
    rcases (P.range_d _).mp h with h' | h'
    · exact absurd ⟨xr, rfl⟩ h'
    · rw [← P.mem_map_hr_iff] at h'
      obtain ⟨u, hu, hux⟩ := List.mem_map.mp h'
      rwa [P.injr hux] at hu
  · intro h
    have hmem : hr xr ∈ br.map hr := List.mem_map.mpr ⟨xr, h, rfl⟩
    rw [P.mem_map_hr_iff] at hmem
    obtain ⟨u, _, hux⟩ := List.mem_map.mp hmem
    exact ⟨u, hux⟩
theorem edge_mem_d_iff [Finite Dd] (P : Patch G Gd Gr hd hr bd br) (xd : Dd) :
    Gd.edge xd ∈ bd ↔ xd ∈ bd :=
  mem_iff_apply_mem P.scycle_d.isCyclicChain xd
theorem node_mem_r_iff [Finite Dr] (P : Patch G Gd Gr hd hr bd br) (xr : Dr) :
    Gr.node xr ∈ br ↔ xr ∈ br :=
  mem_iff_apply_mem P.cycle_r xr
theorem cedge_mem_d [Finite Dd] (P : Patch G Gd Gr hd hr bd br) {xd : Dd} (hx : xd ∈ bd)
    (yd : Dd) : Gd.CEdge xd yd ↔ yd ∈ bd :=
  sameCycle_iff_mem P.scycle_d.isCyclicChain hx yd
theorem cnode_mem_r [Finite Dr] (P : Patch G Gd Gr hd hr bd br) {xr : Dr} (hx : xr ∈ br)
    (yr : Dr) : Gr.CNode xr yr ↔ yr ∈ br :=
  sameCycle_iff_mem P.cycle_r hx yr
theorem length_br (P : Patch G Gd Gr hd hr bd br) : br.length = bd.length := by
  have h := congrArg List.length P.ring
  simpa using h
theorem hr_getElem (P : Patch G Gd Gr hd hr bd br) {i j : ℕ} (hi : i < bd.length)
    (hj : j < br.length) (hij : i + j + 1 = bd.length) : hr br[j] = hd bd[i] := by
  have hmap : (br.map hr)[j]? = ((bd.map hd).reverse)[j]? := by rw [P.ring]
  rw [List.getElem?_map, List.getElem?_eq_getElem hj] at hmap
  rw [List.getElem?_reverse' (l := bd.map hd) (i := j) (j := i)
      (by simp only [List.length_map]; omega),
    List.getElem?_map, List.getElem?_eq_getElem hi] at hmap
  simpa using hmap
theorem edge_getElem (P : Patch G Gd Gr hd hr bd br) {i k : ℕ} {hi : i < bd.length}
    {hk : k < bd.length} (hik : k = (i + 1) % bd.length) : Gd.edge bd[i] = bd[k] :=
  (getElem_succ P.scycle_d.isCyclicChain hik).symm
theorem node_getElem (P : Patch G Gd Gr hd hr bd br) {j l : ℕ} {hj : j < br.length}
    {hl : l < br.length} (hjl : l = (j + 1) % br.length) : Gr.node br[j] = br[l] :=
  (getElem_succ P.cycle_r hjl).symm
theorem hd_edge_eq_hr_iff [Finite Dd] [Finite Dr] (P : Patch G Gd Gr hd hr bd br)
    (xd : Dd) (xr : Dr) : hd (Gd.edge xd) = hr xr ↔ hd xd = hr (Gr.node xr) := by
  by_cases hxd : xd ∈ bd
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxd
    have hn : 0 < bd.length := by omega
    have hlen : br.length = bd.length := P.length_br
    obtain ⟨k, hk, hkdef⟩ : ∃ k, k < bd.length ∧ k = (i + 1) % bd.length :=
      ⟨_, Nat.mod_lt _ hn, rfl⟩
    have hk1 : bd.length - 1 - k < br.length := by omega
    have hk2 : bd.length - 1 - i < br.length := by omega
    have h1 := (P.hr_getElem hk hk1 (by omega)).symm
    have h2 := (P.hr_getElem hi hk2 (by omega)).symm
    rw [P.edge_getElem (hk := hk) hkdef, h1, h2]
    by_cases hxr : xr ∈ br
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxr
      obtain ⟨l, hl, hldef⟩ : ∃ l, l < br.length ∧ l = (j + 1) % br.length :=
        ⟨_, Nat.mod_lt _ (by omega), rfl⟩
      rw [P.node_getElem (hl := hl) hldef, P.injr.eq_iff, P.injr.eq_iff,
        List.Nodup.getElem_inj_iff P.nodup_r, List.Nodup.getElem_inj_iff P.nodup_r]
      exact cyclic_index_iff hi (by omega) hkdef (by rw [hldef, hlen])
    · constructor
      · intro h
        have hb : br[bd.length - 1 - k] ∈ br := List.getElem_mem _
        rw [P.injr h] at hb
        exact absurd hb hxr
      · intro h
        have hb : br[bd.length - 1 - i] ∈ br := List.getElem_mem _
        rw [P.injr h] at hb
        exact absurd ((P.node_mem_r_iff xr).mp hb) hxr
  · constructor
    · intro h
      exact absurd ((P.edge_mem_d_iff xd).mp ((P.mem_bd_iff _).mp ⟨xr, h.symm⟩)) hxd
    · intro h
      exact absurd ((P.mem_bd_iff xd).mp ⟨Gr.node xr, h.symm⟩) hxd
theorem exists_hr_of_mem_bd [Finite Dd] [Finite Dr] (P : Patch G Gd Gr hd hr bd br) {xd : Dd}
    (hx : xd ∈ bd) : ∃ xr : Dr, hd (Gd.edge xd) = hr xr ∧ hd xd = hr (Gr.node xr) := by
  obtain ⟨u, hu⟩ := (P.mem_bd_iff xd).mpr hx
  refine ⟨Gr.face (Gr.edge u), ?_, ?_⟩
  · rw [P.hd_edge_eq_hr_iff, Gr.edgeK, hu]
  · rw [Gr.edgeK, hu]
theorem exists_hd_of_mem_br [Finite Dd] [Finite Dr] (P : Patch G Gd Gr hd hr bd br) {xr : Dr}
    (hx : xr ∈ br) : ∃ xd : Dd, hd (Gd.edge xd) = hr xr ∧ hd xd = hr (Gr.node xr) := by
  obtain ⟨u, hu⟩ := (P.mem_br_iff xr).mpr hx
  refine ⟨Gd.node (Gd.face u), ?_, ?_⟩
  · rw [Gd.faceK, hu]
  · rw [← P.hd_edge_eq_hr_iff, Gd.faceK, hu]
theorem face_d [Finite Dd] (P : Patch G Gd Gr hd hr bd br) {xd : Dd} (hx : xd ∉ bd) :
    hd (Gd.face xd) = G.face (hd xd) := by
  have hnf : Gd.node (Gd.face xd) ∉ bd := by
    intro h
    exact hx (by simpa using (P.edge_mem_d_iff (Gd.node (Gd.face xd))).mpr h)
  have key : G.edge (G.node (hd (Gd.face xd))) = G.edge (G.node (G.face (hd xd))) := by
    rw [G.faceK, ← P.node_d, ← P.edge_d hnf, Gd.faceK]
  exact G.node.injective (G.edge.injective key)
theorem face_r (P : Patch G Gd Gr hd hr bd br) {xr : Dr} (hx : Gr.face xr ∉ br) :
    hr (Gr.face xr) = G.face (hr xr) := by
  have h := P.edge_r (Gr.node (Gr.face xr))
  rw [Gr.faceK, P.node_r hx] at h
  rw [h, G.nodeK]
theorem hd_face_eq_face_hr_iff [Finite Dd] [Finite Dr] (P : Patch G Gd Gr hd hr bd br)
    (xd : Dd) (xr : Dr) :
    hd (Gd.face xd) = G.face (hr xr) ↔ hd xd = hr (Gr.face xr) := by
  have hkey := P.hd_edge_eq_hr_iff (Gd.node (Gd.face xd)) (Gr.face xr)
  rw [Gd.faceK, P.node_d] at hkey
  rw [hkey]
  have hu : hr xr = G.edge (hr (Gr.node (Gr.face xr))) := by
    have h := P.edge_r (Gr.node (Gr.face xr))
    rwa [Gr.faceK] at h
  constructor
  · intro h
    rw [h, hu]
    exact G.edgeK _
  · intro h
    have h2 : G.face (G.edge (G.node (hd (Gd.face xd))))
        = G.face (G.edge (hr (Gr.node (Gr.face xr)))) := by rw [h]
    rw [G.nodeK, ← hu] at h2
    exact h2
def Outer (G : Hypermap D) (hr : Dr → D) : Set D := {x | ∃ xr : Dr, G.CFace x (hr xr)}
theorem face_edge_hd (P : Patch G Gd Gr hd hr bd br) (xd : Dd) :
    G.face (G.edge (hd xd)) = hd (Gd.face (Gd.edge xd)) := by
  have hxdw : hd xd = G.node (hd (Gd.face (Gd.edge xd))) := by rw [← P.node_d, Gd.edgeK]
  rw [hxdw, G.nodeK]
private theorem border_return [Finite Dd] (P : Patch G Gd Gr hd hr bd br) {u : Dd}
    (hu : u ∈ bd) : ∃ k : ℕ, Gd.face^[k + 1] u = u ∧ (∀ j < k, Gd.face^[j + 1] u ∉ bd) ∧
      ∀ j ≤ k, hd (Gd.face^[j + 1] u) = G.face^[j] (hd (Gd.face u)) := by
  classical
  have hex : ∃ k, Gd.face^[k + 1] u ∈ bd := by
    refine ⟨Gd.arity u - 1, ?_⟩
    have hpos := Gd.arity_pos u
    rw [show Gd.arity u - 1 + 1 = Gd.arity u by omega, Gd.iterate_face_arity u]
    exact hu
  refine ⟨Nat.find hex, ?_, fun j hj => Nat.find_min hex hj, ?_⟩
  · exact P.simple_d.eq_of_cface (Nat.find_spec hex) hu (cface_iterate Gd _ u).symm
  · intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hnb : Gd.face^[j + 1] u ∉ bd := Nat.find_min hex (by omega)
      rw [Function.iterate_succ_apply' Gd.face (j + 1) u, P.face_d hnb, ih (by omega),
        Function.iterate_succ_apply' G.face j]
theorem cface_hd [Finite Dd] (P : Patch G Gd Gr hd hr bd br) (xd : Dd) :
    G.CFace (hd xd) (hd (Gd.face xd)) := by
  by_cases hxd : xd ∈ bd
  · obtain ⟨k, hk, -, hstep⟩ := P.border_return hxd
    have hres := hstep k le_rfl
    rw [hk] at hres
    rw [hres]
    exact (cface_iterate G k (hd (Gd.face xd))).symm
  · rw [P.face_d hxd]
    exact G.cface_face (hd xd)
theorem cface_of_cface_d [Finite Dd] (P : Patch G Gd Gr hd hr bd br) {xd yd : Dd}
    (h : Gd.CFace xd yd) : G.CFace (hd xd) (hd yd) := by
  have key : ∀ n : ℕ, G.CFace (hd xd) (hd (Gd.face^[n] xd)) := by
    intro n
    induction n with
    | zero => simpa using SameCycle.refl G.face (hd xd)
    | succ n ih =>
      rw [Function.iterate_succ_apply' Gd.face n xd]
      exact ih.trans (P.cface_hd _)
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [Perm.coe_pow] at hn
  rw [← hn]
  exact key n
theorem iterate_face_d [Finite Dd] (P : Patch G Gd Gr hd hr bd br) {xd : Dd}
    (hx : Gd.Kernel bd xd) (n : ℕ) : hd (Gd.face^[n] xd) = G.face^[n] (hd xd) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hker : Gd.Kernel bd (Gd.face^[n] xd) := by
      rintro ⟨y, hy, hcy⟩
      exact hx ⟨y, hy, (cface_iterate Gd n xd).trans hcy⟩
    have hnb : Gd.face^[n] xd ∉ bd := fun hmem => hker ⟨_, hmem, SameCycle.refl _ _⟩
    rw [Function.iterate_succ_apply' Gd.face n xd, P.face_d hnb, ih,
      Function.iterate_succ_apply' G.face n]
theorem mem_outer_hd_iff [Finite D] [Finite Dd] (P : Patch G Gd Gr hd hr bd br) (xd : Dd) :
    hd xd ∈ Outer G hr ↔ Gd.Fband bd xd := by
  constructor
  · intro hx
    by_contra hb
    obtain ⟨xr, hxr⟩ := hx
    obtain ⟨n, hn⟩ := hxr.exists_nat_pow_eq
    rw [Perm.coe_pow, ← P.iterate_face_d hb n] at hn
    have hmem : Gd.face^[n] xd ∈ bd := (P.mem_bd_iff _).mp ⟨xr, hn.symm⟩
    exact hb ⟨_, hmem, cface_iterate Gd n xd⟩
  · rintro ⟨yd, hyd, hxy⟩
    obtain ⟨xr, hxr⟩ := (P.mem_bd_iff yd).mpr hyd
    exact ⟨xr, (P.cface_of_cface_d hxy).trans (by rw [hxr])⟩
theorem cface_hd_iff [Finite D] [Finite Dd] (P : Patch G Gd Gr hd hr bd br) {xd yd : Dd}
    (hx : hd xd ∉ Outer G hr) : Gd.CFace xd yd ↔ G.CFace (hd xd) (hd yd) := by
  refine ⟨fun h => P.cface_of_cface_d h, fun h => ?_⟩
  have hb : Gd.Kernel bd xd := fun hfb => hx ((P.mem_outer_hd_iff xd).mpr hfb)
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [Perm.coe_pow, ← P.iterate_face_d hb n] at hn
  rw [← P.injd hn]
  exact cface_iterate Gd n xd
theorem face_hr_of_mem_br [Finite Dd] [Finite Dr] (P : Patch G Gd Gr hd hr bd br) {xr : Dr}
    (hx : Gr.face xr ∈ br) : ∃ xd : Dd, hd (Gd.edge xd) = hr (Gr.face xr) ∧
      G.face (hr xr) = hd (Gd.face (Gd.edge xd)) := by
  obtain ⟨xd, h1, h2⟩ := P.exists_hd_of_mem_br hx
  refine ⟨xd, h1, ?_⟩
  have hxr : hr xr = G.edge (hd xd) := by
    have h := P.edge_r (Gr.node (Gr.face xr))
    rw [Gr.faceK, ← h2] at h
    exact h
  rw [hxr]
  exact P.face_edge_hd xd
private theorem face_return_r [Finite Dd] [Finite Dr] (P : Patch G Gd Gr hd hr bd br)
    (xr : Dr) : ∃ d : ℕ, 0 < d ∧ G.face^[d] (hr xr) = hr (Gr.face xr) ∧
      ∀ i, 0 < i → i < d → G.face^[i] (hr xr) ∉ Set.range hr := by
  by_cases hfx : Gr.face xr ∈ br
  · obtain ⟨xd, h1, hface1⟩ := P.face_hr_of_mem_br hfx
    have hu : Gd.edge xd ∈ bd := (P.mem_bd_iff _).mp ⟨Gr.face xr, h1.symm⟩
    obtain ⟨k, hk, hmin, hstep⟩ := P.border_return hu
    refine ⟨k + 1, Nat.succ_pos k, ?_, ?_⟩
    · rw [Function.iterate_succ_apply, hface1]
      have hlast := hstep k le_rfl
      rw [hk] at hlast
      rw [← hlast, h1]
    · intro i hi0 hik
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [Function.iterate_succ_apply, hface1, ← hstep j (by omega)]
      intro hmem
      exact hmin j (by omega) ((P.mem_bd_iff _).mp hmem)
  · exact ⟨1, Nat.one_pos, by simpa using (P.face_r hfx).symm, fun i h1 h2 => absurd h2 (by omega)⟩
theorem cface_hr [Finite Dd] [Finite Dr] (P : Patch G Gd Gr hd hr bd br) (xr : Dr) :
    G.CFace (hr xr) (hr (Gr.face xr)) := by
  obtain ⟨d, -, hdeq, -⟩ := P.face_return_r xr
  rw [← hdeq]
  exact cface_iterate G d (hr xr)
private theorem cface_of_iterate [Finite Dd] [Finite Dr] (P : Patch G Gd Gr hd hr bd br) :
    ∀ n : ℕ, ∀ xr yr : Dr, G.face^[n] (hr xr) = hr yr → Gr.CFace xr yr := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro xr yr hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp only [Function.iterate_zero, id_eq] at hn
      rw [P.injr hn]
    · obtain ⟨d, hd0, hdeq, hdmin⟩ := P.face_return_r xr
      rcases Nat.lt_or_ge n d with hnd | hnd
      · exact absurd ⟨yr, hn.symm⟩ (hdmin n hpos hnd)
      · have hsplit : G.face^[n - d] (hr (Gr.face xr)) = hr yr := by
          rw [← hdeq, ← Function.iterate_add_apply, Nat.sub_add_cancel hnd]
          exact hn
        exact sameCycle_apply_left.mp (ih (n - d) (by omega) (Gr.face xr) yr hsplit)
theorem cface_hr_iff [Finite D] [Finite Dd] [Finite Dr] (P : Patch G Gd Gr hd hr bd br)
    (xr yr : Dr) : Gr.CFace xr yr ↔ G.CFace (hr xr) (hr yr) := by
  constructor
  · intro h
    have key : ∀ n : ℕ, G.CFace (hr xr) (hr (Gr.face^[n] xr)) := by
      intro n
      induction n with
      | zero => simpa using SameCycle.refl G.face (hr xr)
      | succ n ih =>
        rw [Function.iterate_succ_apply' Gr.face n xr]
        exact ih.trans (P.cface_hr _)
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [Perm.coe_pow] at hn
    rw [← hn]
    exact key n
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [Perm.coe_pow] at hn
    exact P.cface_of_iterate n xr yr hn
theorem bridgeless [Finite D] [Finite Dd] [Finite Dr] (P : Patch G Gd Gr hd hr bd br)
    (h : G.Bridgeless) : Gd.Bridgeless ∧ Gr.Bridgeless := by
  constructor
  · intro xd hxd
    refine h (hd xd) ?_
    have h1 : G.CFace (hd xd) (hd (Gd.edge xd)) := P.cface_of_cface_d hxd
    have h2 : G.CFace (hd (Gd.edge xd)) (hd (Gd.face (Gd.edge xd))) := P.cface_hd _
    have h3 : G.CFace (G.edge (hd xd)) (hd (Gd.face (Gd.edge xd))) := by
      rw [← P.face_edge_hd xd]
      exact G.cface_face _
    exact (h1.trans h2).trans h3.symm
  · intro xr hxr
    refine h (hr xr) ?_
    rw [← P.edge_r]
    exact (P.cface_hr_iff xr (Gr.edge xr)).mp hxr
theorem bridgeless_patch [Finite D] [Finite Dd] [Finite Dr] (P : Patch G Gd Gr hd hr bd br)
    (hGd : Gd.Bridgeless) (hGr : Gr.Bridgeless) (hch : Gd.Chordless bd) : G.Bridgeless := by
  intro x hx
  by_cases hxr : x ∈ Set.range hr
  · obtain ⟨xr, rfl⟩ := hxr
    refine hGr xr ?_
    rw [P.cface_hr_iff, P.edge_r]
    exact hx
  · obtain ⟨xd, rfl⟩ := (P.mem_range_or x).resolve_right hxr
    have hxd : xd ∉ bd := fun hb => hxr ((P.mem_bd_iff xd).mpr hb)
    rw [← P.edge_d hxd] at hx
    by_cases hout : hd xd ∈ Outer G hr
    · obtain ⟨yd, hyd, hxy⟩ := (P.mem_outer_hd_iff xd).mp hout
      have hout2 : hd (Gd.edge xd) ∈ Outer G hr := by
        obtain ⟨w, hw⟩ := hout
        exact ⟨w, hx.symm.trans hw⟩
      obtain ⟨zd, hzd, hxz⟩ := (P.mem_outer_hd_iff (Gd.edge xd)).mp hout2
      have hkey : G.CFace (hd yd) (hd zd) :=
        ((P.cface_of_cface_d hxy).symm.trans hx).trans (P.cface_of_cface_d hxz)
      have hadj : Gd.Adj yd zd := ⟨xd, hxy.symm, hxz⟩
      rcases hch yd hyd zd hzd hadj with rfl | hnext | hnext
      · exact hGd xd (hxy.trans hxz.symm)
      · have hze : zd = Gd.edge yd := cyclicNext_eq P.scycle_d.isCyclicChain hnext
        obtain ⟨yr, h1, h2⟩ := P.exists_hr_of_mem_bd hyd
        refine hGr (Gr.node yr) ?_
        have hA : Gr.CFace (Gr.edge (Gr.node yr)) yr := by
          have h := Gr.cface_face (Gr.edge (Gr.node yr))
          rwa [Gr.nodeK] at h
        have hB : Gr.CFace (Gr.node yr) yr := by
          rw [P.cface_hr_iff, ← h1, ← h2, ← hze]
          exact hkey
        exact hB.trans hA.symm
      · have hze : yd = Gd.edge zd := cyclicNext_eq P.scycle_d.isCyclicChain hnext
        obtain ⟨zr, h1, h2⟩ := P.exists_hr_of_mem_bd hzd
        refine hGr (Gr.node zr) ?_
        have hA : Gr.CFace (Gr.edge (Gr.node zr)) zr := by
          have h := Gr.cface_face (Gr.edge (Gr.node zr))
          rwa [Gr.nodeK] at h
        have hB : Gr.CFace (Gr.node zr) zr := by
          rw [P.cface_hr_iff, ← h1, ← h2, ← hze]
          exact hkey.symm
        exact hB.trans hA.symm
    · refine hGd xd ?_
      rw [P.cface_hd_iff hout]
      exact hx
private theorem eqvGen_glink_hd [Finite D] [Finite Dd] [Finite Dr] (P : Patch G Gd Gr hd hr bd br)
    {xd yd : Dd} (h : Relation.EqvGen Gd.GLink xd yd) :
    Relation.EqvGen G.GLink (hd xd) (hd yd) := by
  refine eqvGen_map hd (fun a b hab => ?_) h
  rcases hab with rfl | rfl | rfl
  · have h2 : hd a = G.node (hd (Gd.face (Gd.edge a))) := by rw [← P.node_d, Gd.edgeK]
    refine Relation.EqvGen.trans _ _ _ ?_ (eqvGen_glink_of_cface G (P.cface_hd (Gd.edge a))).symm
    exact Relation.EqvGen.symm _ _
      (Relation.EqvGen.rel _ _ (show G.GLink (hd (Gd.face (Gd.edge a))) (hd a) from
        Or.inr (Or.inl h2)))
  · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl (P.node_d a)))
  · exact eqvGen_glink_of_cface G (P.cface_hd a)
private theorem eqvGen_glink_hr [Finite D] [Finite Dd] [Finite Dr] (P : Patch G Gd Gr hd hr bd br)
    {xr yr : Dr} (h : Relation.EqvGen Gr.GLink xr yr) :
    Relation.EqvGen G.GLink (hr xr) (hr yr) := by
  refine eqvGen_map hr (fun a b hab => ?_) h
  rcases hab with rfl | rfl | rfl
  · exact Relation.EqvGen.rel _ _ (Or.inl (P.edge_r a))
  · have hv : hr (Gr.edge (Gr.node a)) = G.edge (hr (Gr.node a)) := P.edge_r _
    have hfa : Gr.face (Gr.edge (Gr.node a)) = a := Gr.nodeK a
    refine Relation.EqvGen.trans _ _ _ ?_
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
        (show G.GLink (hr (Gr.node a)) (hr (Gr.edge (Gr.node a))) from Or.inl hv)))
    have hc := eqvGen_glink_of_cface G (P.cface_hr (Gr.edge (Gr.node a)))
    rw [hfa] at hc
    exact hc.symm
  · exact eqvGen_glink_of_cface G (P.cface_hr a)
open scoped Classical in
private noncomputable def diskComp (Gd : Hypermap Dd) (hd : Dd → D) (bd : List Dd) (x : D) :
    Option (Quotient Gd.gcompSetoid) :=
  if h : x ∈ Set.range hd then some (Quotient.mk _ h.choose)
  else bd.head?.map (Quotient.mk _)
open scoped Classical in
private noncomputable def remComp (Gr : Hypermap Dr) (hr : Dr → D) (br : List Dr) (x : D) :
    Option (Quotient Gr.gcompSetoid) :=
  if h : x ∈ Set.range hr then some (Quotient.mk _ h.choose)
  else br.head?.map (Quotient.mk _)
private theorem ring_comp_d [Finite Dd] (P : Patch G Gd Gr hd hr bd br) {zd : Dd}
    (hz : zd ∈ bd) : bd.head?.map (Quotient.mk Gd.gcompSetoid) = some (Quotient.mk _ zd) := by
  rcases bd with _ | ⟨z, t⟩
  · exact absurd hz (by simp)
  · simp only [List.head?_cons, Option.map_some]
    exact congrArg _ (Quotient.sound
      (eqvGen_glink_of_cedge Gd ((P.cedge_mem_d (by simp) zd).mpr hz)))
private theorem ring_comp_r [Finite Dr] (P : Patch G Gd Gr hd hr bd br) {zr : Dr}
    (hz : zr ∈ br) : br.head?.map (Quotient.mk Gr.gcompSetoid) = some (Quotient.mk _ zr) := by
  rcases br with _ | ⟨z, t⟩
  · exact absurd hz (by simp)
  · simp only [List.head?_cons, Option.map_some]
    exact congrArg _ (Quotient.sound
      (eqvGen_glink_of_cnode Gr ((P.cnode_mem_r (by simp) zr).mpr hz)))
private theorem diskComp_hd (P : Patch G Gd Gr hd hr bd br) (xd : Dd) :
    diskComp Gd hd bd (hd xd) = some (Quotient.mk _ xd) := by
  classical
  have hx : hd xd ∈ Set.range hd := ⟨xd, rfl⟩
  simp only [diskComp, dif_pos hx]
  exact congrArg _ (congrArg _ (P.injd hx.choose_spec))
private theorem remComp_hr (P : Patch G Gd Gr hd hr bd br) (xr : Dr) :
    remComp Gr hr br (hr xr) = some (Quotient.mk _ xr) := by
  classical
  have hx : hr xr ∈ Set.range hr := ⟨xr, rfl⟩
  simp only [remComp, dif_pos hx]
  exact congrArg _ (congrArg _ (P.injr hx.choose_spec))
private theorem diskComp_hr [Finite Dd] (P : Patch G Gd Gr hd hr bd br) (xr : Dr) :
    diskComp Gd hd bd (hr xr) = bd.head?.map (Quotient.mk _) := by
  classical
  by_cases h : hr xr ∈ Set.range hd
  · obtain ⟨zd, hzd⟩ := h
    rw [← hzd, diskComp_hd P zd]
    exact (ring_comp_d P ((P.mem_bd_iff zd).mp ⟨xr, hzd.symm⟩)).symm
  · simp only [diskComp, dif_neg h]
private theorem remComp_hd [Finite Dr] (P : Patch G Gd Gr hd hr bd br) (xd : Dd) :
    remComp Gr hr br (hd xd) = br.head?.map (Quotient.mk _) := by
  classical
  by_cases h : hd xd ∈ Set.range hr
  · obtain ⟨zr, hzr⟩ := h
    rw [← hzr, remComp_hr P zr]
    exact (ring_comp_r P ((P.mem_br_iff zr).mp ⟨xd, hzr.symm⟩)).symm
  · simp only [remComp, dif_neg h]
private theorem diskComp_glink [Finite D] [Finite Dd] [Finite Dr]
    (P : Patch G Gd Gr hd hr bd br) {x y : D} (hxy : G.GLink x y) :
    diskComp Gd hd bd x = diskComp Gd hd bd y := by
  classical
  by_cases hxr : x ∈ Set.range hr
  · obtain ⟨xr, rfl⟩ := hxr
    rw [diskComp_hr P xr]
    rcases hxy with rfl | rfl | rfl
    · rw [← P.edge_r, diskComp_hr P]
    · by_cases hb : xr ∈ br
      · obtain ⟨xd, hxd⟩ := (P.mem_br_iff xr).mpr hb
        have hxdb : xd ∈ bd := (P.mem_bd_iff xd).mp ⟨xr, hxd.symm⟩
        rw [← hxd, ← P.node_d, diskComp_hd P, comp_node]
        exact ring_comp_d P hxdb
      · rw [← P.node_r hb, diskComp_hr P]
    · by_cases hfx : Gr.face xr ∈ br
      · obtain ⟨zd, h1, h2⟩ := P.face_hr_of_mem_br hfx
        have hzb : Gd.edge zd ∈ bd := (P.mem_bd_iff _).mp ⟨Gr.face xr, h1.symm⟩
        rw [h2, diskComp_hd P, comp_face]
        exact ring_comp_d P hzb
      · rw [← P.face_r hfx, diskComp_hr P]
  · obtain ⟨xd, rfl⟩ := (P.mem_range_or x).resolve_right hxr
    have hxdb : xd ∉ bd := fun hb => hxr ((P.mem_bd_iff xd).mpr hb)
    rw [diskComp_hd P xd]
    rcases hxy with rfl | rfl | rfl
    · rw [← P.edge_d hxdb, diskComp_hd P, comp_edge]
    · rw [← P.node_d, diskComp_hd P, comp_node]
    · rw [← P.face_d hxdb, diskComp_hd P, comp_face]
private theorem remComp_glink [Finite D] [Finite Dd] [Finite Dr]
    (P : Patch G Gd Gr hd hr bd br) {x y : D} (hxy : G.GLink x y) :
    remComp Gr hr br x = remComp Gr hr br y := by
  classical
  by_cases hxd : x ∈ Set.range hd
  · obtain ⟨xd, rfl⟩ := hxd
    rw [remComp_hd P xd]
    by_cases hb : xd ∈ bd
    · obtain ⟨xr, hxr⟩ := (P.mem_bd_iff xd).mpr hb
      have hxrb : xr ∈ br := (P.mem_br_iff xr).mp ⟨xd, hxr.symm⟩
      rcases hxy with rfl | rfl | rfl
      · rw [← hxr, ← P.edge_r, remComp_hr P, comp_edge]
        exact ring_comp_r P hxrb
      · rw [← P.node_d, remComp_hd P]
      · by_cases hfx : Gr.face xr ∈ br
        · obtain ⟨zd, h1, h2⟩ := P.face_hr_of_mem_br hfx
          rw [← hxr, h2, remComp_hd P]
        · rw [← hxr, ← P.face_r hfx, remComp_hr P, comp_face]
          exact ring_comp_r P hxrb
    · rcases hxy with rfl | rfl | rfl
      · rw [← P.edge_d hb, remComp_hd P]
      · rw [← P.node_d, remComp_hd P]
      · rw [← P.face_d hb, remComp_hd P]
  · obtain ⟨xr, rfl⟩ := (P.mem_range_or x).resolve_left hxd
    have hxrb : xr ∉ br := fun hb => hxd ((P.mem_br_iff xr).mpr hb)
    rw [remComp_hr P xr]
    rcases hxy with rfl | rfl | rfl
    · rw [← P.edge_r, remComp_hr P, comp_edge]
    · rw [← P.node_r hxrb, remComp_hr P, comp_node]
    · by_cases hfx : Gr.face xr ∈ br
      · obtain ⟨zd, h1, h2⟩ := P.face_hr_of_mem_br hfx
        rw [h2, remComp_hd P, ring_comp_r P hfx, comp_face]
      · rw [← P.face_r hfx, remComp_hr P, comp_face]
private theorem diskComp_eqvGen [Finite D] [Finite Dd] [Finite Dr]
    (P : Patch G Gd Gr hd hr bd br) {x y : D} (h : Relation.EqvGen G.GLink x y) :
    diskComp Gd hd bd x = diskComp Gd hd bd y := by
  induction h with
  | rel x y hxy => exact diskComp_glink P hxy
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
private theorem remComp_eqvGen [Finite D] [Finite Dd] [Finite Dr]
    (P : Patch G Gd Gr hd hr bd br) {x y : D} (h : Relation.EqvGen G.GLink x y) :
    remComp Gr hr br x = remComp Gr hr br y := by
  induction h with
  | rel x y hxy => exact remComp_glink P hxy
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
private theorem eqvGen_glink_hd_iff [Finite D] [Finite Dd] [Finite Dr]
    (P : Patch G Gd Gr hd hr bd br) {xd yd : Dd} :
    Relation.EqvGen Gd.GLink xd yd ↔ Relation.EqvGen G.GLink (hd xd) (hd yd) := by
  refine ⟨eqvGen_glink_hd P, fun h => ?_⟩
  have hc := diskComp_eqvGen P h
  rw [diskComp_hd P, diskComp_hd P] at hc
  exact Quotient.exact (Option.some.inj hc)
private theorem eqvGen_glink_hr_iff [Finite D] [Finite Dd] [Finite Dr]
    (P : Patch G Gd Gr hd hr bd br) {xr yr : Dr} :
    Relation.EqvGen Gr.GLink xr yr ↔ Relation.EqvGen G.GLink (hr xr) (hr yr) := by
  refine ⟨eqvGen_glink_hr P, fun h => ?_⟩
  have hc := remComp_eqvGen P h
  rw [remComp_hr P, remComp_hr P] at hc
  exact Quotient.exact (Option.some.inj hc)
private theorem cycleCount_edge_patch [Finite D] [Finite Dd] [Finite Dr]
    (P : Patch G Gd Gr hd hr bd br) :
    cycleCount Gd.edge + cycleCount Gr.edge = cycleCount G.edge + min bd.length 1 :=
  cycleCount_pair P.injd P.injr P.edge_r (fun _ hx => P.edge_d hx) (P.edge_mem_d_iff)
    (fun z hz => (P.mem_range_or z).resolve_right hz) P.mem_bd_iff
    (fun _ hx y hy => (P.cedge_mem_d hx y).mpr hy)
private theorem cycleCount_node_patch [Finite D] [Finite Dd] [Finite Dr]
    (P : Patch G Gd Gr hd hr bd br) :
    cycleCount Gd.node + cycleCount Gr.node = cycleCount G.node + min bd.length 1 := by
  have h := cycleCount_pair (f := Gr.node) (g := Gd.node) (fG := G.node) (a := hr) (b := hd)
    (l := br) P.injr P.injd P.node_d (fun _ hx => P.node_r hx) (P.node_mem_r_iff)
    (fun z hz => (P.mem_range_or z).resolve_left hz) P.mem_br_iff
    (fun x hx y hy => (P.cnode_mem_r hx y).mpr hy)
  rw [P.length_br] at h
  omega
private theorem cycleCount_face_patch [Finite D] [Finite Dd] [Finite Dr]
    (P : Patch G Gd Gr hd hr bd br) :
    cycleCount Gd.face + cycleCount Gr.face = cycleCount G.face + bd.length := by
  classical
  set S := Setoid.comap (Subtype.val : {xd : Dd // Gd.Kernel bd xd} → Dd)
    (SameCycle.setoid Gd.face) with hS
  have h1 : cycleCount Gd.face
      = Nat.card {q : Quotient (SameCycle.setoid Gd.face) // Meets _ (· ∈ bd) q}
        + Nat.card {q : Quotient (SameCycle.setoid Gd.face) // ¬ Meets _ (· ∈ bd) q} :=
    card_split _
  have h2 : Nat.card {q : Quotient (SameCycle.setoid Gd.face) // Meets _ (· ∈ bd) q}
      = bd.length := by
    rw [← card_mem_list P.nodup_d]
    refine (Nat.card_congr (Equiv.ofBijective
      (fun u : {xd : Dd // xd ∈ bd} => (⟨Quotient.mk _ u.val, ⟨u.val, rfl, u.2⟩⟩ :
        {q : Quotient (SameCycle.setoid Gd.face) // Meets _ (· ∈ bd) q})) ⟨?_, ?_⟩)).symm
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ heq
      exact Subtype.ext (P.simple_d.eq_of_cface hx hy (Quotient.exact (congrArg Subtype.val heq)))
    · rintro ⟨q, x, rfl, hx⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have h3 : Nat.card (Quotient S)
      = Nat.card {q : Quotient (SameCycle.setoid Gd.face) // ¬ Meets _ (· ∈ bd) q} := by
    rw [← card_subtype_true]
    refine card_quotient_eq Subtype.val _ _ (fun u v => Iff.rfl) ?_ ?_
    · intro u
      simp only [true_iff]
      rintro ⟨x, hx, hxl⟩
      exact u.2 ⟨x, hxl, (Quotient.exact hx).symm⟩
    · intro q hq
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      refine ⟨⟨x, ?_⟩, rfl⟩
      rintro ⟨y, hy, hxy⟩
      exact hq ⟨y, Quotient.sound hxy.symm, hy⟩
  have h4 : cycleCount G.face
      = Nat.card {q : Quotient (SameCycle.setoid G.face) // Meets _ (· ∈ Set.range hr) q}
        + Nat.card {q : Quotient (SameCycle.setoid G.face) // ¬ Meets _ (· ∈ Set.range hr) q} :=
    card_split _
  have h5 : cycleCount Gr.face
      = Nat.card {q : Quotient (SameCycle.setoid G.face) // Meets _ (· ∈ Set.range hr) q} := by
    change Nat.card (Quotient (SameCycle.setoid Gr.face)) = _
    rw [← card_subtype_true]
    refine card_quotient_eq hr _ _ (P.cface_hr_iff) ?_ ?_
    · intro y
      simp only [true_iff]
      exact ⟨hr y, rfl, ⟨y, rfl⟩⟩
    · intro q hq
      obtain ⟨z, hz, y, rfl⟩ := hq
      exact ⟨y, hz⟩
  have h6 : Nat.card (Quotient S)
      = Nat.card {q : Quotient (SameCycle.setoid G.face) // ¬ Meets _ (· ∈ Set.range hr) q} := by
    rw [← card_subtype_true]
    refine card_quotient_eq (fun u : {xd : Dd // Gd.Kernel bd xd} => hd u.val) _ _ ?_ ?_ ?_
    · intro u v
      exact P.cface_hd_iff (fun hout => u.2 ((P.mem_outer_hd_iff u.val).mp hout))
    · intro u
      simp only [true_iff]
      rintro ⟨z, hz, y, rfl⟩
      refine u.2 ((P.mem_outer_hd_iff u.val).mp ⟨y, ?_⟩)
      exact (Quotient.exact hz).symm
    · intro q hq
      obtain ⟨z, rfl⟩ := Quotient.exists_rep q
      have hz : z ∉ Set.range hr := fun hm => hq ⟨z, rfl, hm⟩
      obtain ⟨x, rfl⟩ := (P.mem_range_or z).resolve_right hz
      refine ⟨⟨x, ?_⟩, rfl⟩
      intro hb
      obtain ⟨y, hy⟩ := (P.mem_outer_hd_iff x).mpr hb
      exact hq ⟨hr y, Quotient.sound hy.symm, ⟨y, rfl⟩⟩
  omega
theorem card_patch [Finite D] (P : Patch G Gd Gr hd hr bd br) :
    Nat.card Dd + Nat.card Dr = bd.length + Nat.card D := by
  classical
  have _ : Finite Dd := Finite.of_injective hd P.injd
  have _ : Finite Dr := Finite.of_injective hr P.injr
  have hunion : (Set.range hd ∪ Set.range hr) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    exact P.mem_range_or x
  have hinter : (Set.range hd ∩ Set.range hr) = {x | x ∈ bd.map hd} := by
    ext x
    constructor
    · rintro ⟨hx1, hx2⟩
      rcases (P.range_r x).mp hx2 with h | h
      · exact absurd hx1 h
      · exact h
    · intro hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      exact ⟨⟨u, rfl⟩, (P.mem_bd_iff u).mpr hu⟩
  have h := Set.ncard_union_add_ncard_inter (Set.range hd) (Set.range hr)
  rw [hunion, hinter, Set.ncard_range_of_injective P.injd,
    Set.ncard_range_of_injective P.injr, Set.ncard_univ] at h
  have hb : ({x | x ∈ bd.map hd} : Set D).ncard = bd.length := by
    have hset : {x | x ∈ bd.map hd} = ((bd.map hd).toFinset : Set D) := by
      ext x; simp
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup P.nodup_ring, List.length_map]
  rw [hb] at h
  omega
private theorem compCount_r_eq [Finite D] [Finite Dd] [Finite Dr]
    (P : Patch G Gd Gr hd hr bd br) :
    Gr.compCount = Nat.card {q : Quotient G.gcompSetoid // Meets _ (· ∈ Set.range hr) q} := by
  change Nat.card (Quotient Gr.gcompSetoid) = _
  rw [← card_subtype_true]
  refine card_quotient_eq hr _ _ (fun _ _ => eqvGen_glink_hr_iff P) ?_ ?_
  · intro y
    simp only [true_iff]
    exact ⟨hr y, rfl, ⟨y, rfl⟩⟩
  · rintro q ⟨z, hz, y, rfl⟩
    exact ⟨y, hz⟩
private theorem compCount_patch [Finite D] [Finite Dd] [Finite Dr]
    (P : Patch G Gd Gr hd hr bd br) :
    Gd.compCount + Gr.compCount = G.compCount + min bd.length 1 := by
  classical
  have h1 : Gd.compCount
      = Nat.card {p : Quotient Gd.gcompSetoid // Meets _ (· ∈ bd) p}
        + Nat.card {p : Quotient Gd.gcompSetoid // ¬ Meets _ (· ∈ bd) p} := card_split _
  have h4 : G.compCount
      = Nat.card {q : Quotient G.gcompSetoid // Meets _ (· ∈ Set.range hr) q}
        + Nat.card {q : Quotient G.gcompSetoid // ¬ Meets _ (· ∈ Set.range hr) q} :=
    card_split _
  have h5 := compCount_r_eq P
  have h6 : Nat.card {p : Quotient Gd.gcompSetoid // ¬ Meets _ (· ∈ bd) p}
      = Nat.card {q : Quotient G.gcompSetoid // ¬ Meets _ (· ∈ Set.range hr) q} := by
    refine card_quotient_eq hd _ _ (fun _ _ => eqvGen_glink_hd_iff P) ?_ ?_
    · intro xd
      refine not_congr ⟨?_, ?_⟩
      · rintro ⟨zd, hzd, hzb⟩
        exact ⟨hd zd, Quotient.sound (eqvGen_glink_hd P (Quotient.exact hzd)),
          (P.mem_bd_iff zd).mpr hzb⟩
      · rintro ⟨z, hz, yr, rfl⟩
        have hc := diskComp_eqvGen P (Quotient.exact hz)
        rw [diskComp_hr P, diskComp_hd P] at hc
        rcases bd with _ | ⟨w, t⟩
        · simp at hc
        · exact ⟨w, Option.some.inj (by simpa using hc), by simp⟩
    · intro q hq
      obtain ⟨z, rfl⟩ := Quotient.exists_rep q
      have hz : z ∉ Set.range hr := fun hm => hq ⟨z, rfl, hm⟩
      obtain ⟨xd, rfl⟩ := (P.mem_range_or z).resolve_right hz
      exact ⟨xd, rfl⟩
  have h2 : Nat.card {p : Quotient Gd.gcompSetoid // Meets _ (· ∈ bd) p}
      = min bd.length 1 := by
    rcases bd with _ | ⟨z, t⟩
    · rw [card_meets_eq_zero (fun _ => by simp)]
      simp
    · rw [card_meets_eq_one (x₀ := z) (by simp) (fun x hx =>
        eqvGen_glink_of_cedge Gd ((P.cedge_mem_d (by simp) x).mpr hx))]
      simp only [List.length_cons]
      omega
  omega
theorem connected_r [Finite D] [Finite Dd] [Finite Dr] (P : Patch G Gd Gr hd hr bd br)
    (h : G.Connected) (xr : Dr) : Gr.Connected := by
  classical
  have h5 := compCount_r_eq P
  have h4 : G.compCount
      = Nat.card {q : Quotient G.gcompSetoid // Meets _ (· ∈ Set.range hr) q}
        + Nat.card {q : Quotient G.gcompSetoid // ¬ Meets _ (· ∈ Set.range hr) q} :=
    card_split _
  have hpos : 0 < Nat.card {q : Quotient G.gcompSetoid // Meets _ (· ∈ Set.range hr) q} :=
    Nat.card_pos_iff.mpr ⟨⟨⟨Quotient.mk _ (hr xr), ⟨hr xr, rfl, ⟨xr, rfl⟩⟩⟩⟩, inferInstance⟩
  simp only [Hypermap.Connected] at h ⊢
  omega
theorem genus_patch [Finite D] (P : Patch G Gd Gr hd hr bd br) :
    G.genus = Gd.genus + Gr.genus := by
  classical
  have hfd : Finite Dd := Finite.of_injective hd P.injd
  have hfr : Finite Dr := Finite.of_injective hr P.injr
  have _ : Fintype D := Fintype.ofFinite D
  have _ : Fintype Dd := Fintype.ofFinite Dd
  have _ : Fintype Dr := Fintype.ofFinite Dr
  have hG := G.evenGenus
  have hGd := Gd.evenGenus
  have hGr := Gr.evenGenus
  simp only [Hypermap.EvenGenus, Hypermap.EulerLhs, Hypermap.EulerRhs] at hG hGd hGr
  have hc := compCount_patch P
  have he := cycleCount_edge_patch P
  have hn := cycleCount_node_patch P
  have hf := cycleCount_face_patch P
  have hcard := P.card_patch
  omega
theorem planar_patch [Finite D] (P : Patch G Gd Gr hd hr bd br) :
    G.Planar ↔ Gd.Planar ∧ Gr.Planar := by
  simp only [Hypermap.Planar, genus_patch P]
  omega
theorem plain_patch [Finite Dd] (P : Patch G Gd Gr hd hr bd br) :
    G.Plain ↔ Gd.PlainOn {xd | xd ∉ bd} ∧ Gr.Plain := by
  constructor
  · intro hG
    refine ⟨⟨fun xd hxd => ?_, fun xd hxd => ?_⟩, ⟨fun xr => ?_, fun xr => ?_⟩⟩
    · have hexd : Gd.edge xd ∉ bd := fun h => hxd ((P.edge_mem_d_iff xd).mp h)
      refine P.injd ?_
      rw [P.edge_d hexd, P.edge_d hxd, hG.edge_edge]
    · intro h
      have h' : G.edge (hd xd) = hd xd := by rw [← P.edge_d hxd, h]
      exact hG.edge_ne (hd xd) h'
    · refine P.injr ?_
      rw [P.edge_r, P.edge_r, hG.edge_edge]
    · intro h
      have h' : G.edge (hr xr) = hr xr := by rw [← P.edge_r, h]
      exact hG.edge_ne (hr xr) h'
  · rintro ⟨hGd, hGr⟩
    refine ⟨fun x => ?_, fun x => ?_⟩
    · by_cases hxr : x ∈ Set.range hr
      · obtain ⟨xr, rfl⟩ := hxr
        rw [← P.edge_r, ← P.edge_r, hGr.edge_edge]
      · obtain ⟨xd, rfl⟩ := (P.mem_range_or x).resolve_right hxr
        have hxd : xd ∉ bd := fun h => hxr ((P.mem_bd_iff xd).mpr h)
        have hexd : Gd.edge xd ∉ bd := fun h => hxd ((P.edge_mem_d_iff xd).mp h)
        rw [← P.edge_d hxd, ← P.edge_d hexd, hGd.edge_edge xd hxd]
    · by_cases hxr : x ∈ Set.range hr
      · obtain ⟨xr, rfl⟩ := hxr
        rw [← P.edge_r]
        exact fun h => hGr.edge_ne xr (P.injr h)
      · obtain ⟨xd, rfl⟩ := (P.mem_range_or x).resolve_right hxr
        have hxd : xd ∉ bd := fun h => hxr ((P.mem_bd_iff xd).mpr h)
        rw [← P.edge_d hxd]
        exact fun h => hGd.edge_ne xd hxd (P.injd h)
theorem cubic_patch [Finite Dr] (P : Patch G Gd Gr hd hr bd br) :
    G.Cubic ↔ Gd.Cubic ∧ Gr.Quasicubic br := by
  constructor
  · intro hG
    refine ⟨⟨fun xd _ => ?_, fun xd _ => ?_⟩, ⟨fun xr hxr => ?_, fun xr hxr => ?_⟩⟩
    · refine P.injd ?_
      rw [P.node_d, P.node_d, P.node_d, hG.node_node_node]
    · intro h
      exact hG.node_ne (hd xd) (by rw [← P.node_d, h])
    · have h1 : Gr.node xr ∉ br := fun h => hxr ((P.node_mem_r_iff xr).mp h)
      have h2 : Gr.node (Gr.node xr) ∉ br := fun h => h1 ((P.node_mem_r_iff _).mp h)
      refine P.injr ?_
      rw [P.node_r h2, P.node_r h1, P.node_r hxr, hG.node_node_node]
    · intro h
      exact hG.node_ne (hr xr) (by rw [← P.node_r hxr, h])
  · rintro ⟨hGd, hGr⟩
    refine ⟨fun x _ => ?_, fun x _ => ?_⟩
    · by_cases hxd : x ∈ Set.range hd
      · obtain ⟨xd, rfl⟩ := hxd
        rw [← P.node_d, ← P.node_d, ← P.node_d, hGd.node_node_node]
      · obtain ⟨xr, rfl⟩ := (P.mem_range_or x).resolve_left hxd
        have hxr : xr ∉ br := fun h => hxd ((P.mem_br_iff xr).mpr h)
        have h1 : Gr.node xr ∉ br := fun h => hxr ((P.node_mem_r_iff xr).mp h)
        have h2 : Gr.node (Gr.node xr) ∉ br := fun h => h1 ((P.node_mem_r_iff _).mp h)
        rw [← P.node_r hxr, ← P.node_r h1, ← P.node_r h2, hGr.node_node_node hxr]
    · by_cases hxd : x ∈ Set.range hd
      · obtain ⟨xd, rfl⟩ := hxd
        rw [← P.node_d]
        exact fun h => hGd.node_ne xd (P.injd h)
      · obtain ⟨xr, rfl⟩ := (P.mem_range_or x).resolve_left hxd
        have hxr : xr ∉ br := fun h => hxd ((P.mem_br_iff xr).mpr h)
        rw [← P.node_r hxr]
        exact fun h => hGr.node_ne hxr (P.injr h)
end Patch
end FourColor
end

-- Snip
section
namespace FourColor
namespace Hypermap
open Equiv Equiv.Perm
variable {D : Type*} (G : Hypermap D) (r : List D)
def DLink (x y : D) : Prop := x ∉ r ∧ G.Clink x y
def DConnect (x y : D) : Prop :=
  Relation.ReflTransGen (G.DLink r) (G.node⁻¹ y) x
def DiskN (x : D) : Prop := ∃ y ∈ r, G.DConnect r x y
def DiskE (x : D) : Prop := G.DiskN r x ∧ x ∉ r
def DiskF (x : D) : Prop := G.DiskN r x ∧ ¬ G.Fband r x
def DiskFC (x : D) : Prop := ¬ G.DiskN r x ∧ ¬ G.Fband r x
variable {G r}
theorem diskN_nodeInv {x : D} (h : G.DiskN r x) : G.DiskN r (G.node⁻¹ x) := by
  obtain ⟨y, hy, hpath⟩ := h
  by_cases hx : x ∈ r
  · exact ⟨x, hx, Relation.ReflTransGen.refl⟩
  · exact ⟨y, hy, hpath.tail ⟨hx, Or.inl (by simp)⟩⟩
private theorem closed_of_closed_inv [Finite D] {f : Perm D} {P : D → Prop}
    (h : ∀ x, P x → P (f⁻¹ x)) {x : D} (hx : P x) : P (f x) := by
  have hpow : ∀ n : ℕ, P (((f⁻¹) ^ n) x) := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      have hstep : ((f⁻¹) ^ (n + 1)) x = f⁻¹ (((f⁻¹) ^ n) x) := by
        rw [pow_succ']
        rfl
      rw [hstep]
      exact h _ ih
  have hpos : 0 < orderOf f := orderOf_pos f
  have hmul : f⁻¹ * (f⁻¹) ^ (orderOf f - 1) = 1 := by
    rw [← pow_succ', show orderOf f - 1 + 1 = orderOf f by omega, inv_pow,
      pow_orderOf_eq_one, inv_one]
  have hf : f = (f⁻¹) ^ (orderOf f - 1) := by
    have := inv_eq_of_mul_eq_one_right hmul
    rwa [inv_inv] at this
  rw [hf]
  exact hpow _
theorem diskN_node [Finite D] {x : D} (h : G.DiskN r x) : G.DiskN r (G.node x) :=
  closed_of_closed_inv (f := G.node) (fun _ hz => diskN_nodeInv hz) h
theorem diskN_of_mem [Finite D] {x : D} (hx : x ∈ r) : G.DiskN r x := by
  have h : G.DiskN r (G.node⁻¹ x) := ⟨x, hx, Relation.ReflTransGen.refl⟩
  have h2 := diskN_node h
  simpa using h2
theorem diskN_iff [Finite D] {x : D} : G.DiskN r x ↔ x ∈ r ∨ G.DiskE r x := by
  constructor
  · intro h
    by_cases hx : x ∈ r
    · exact Or.inl hx
    · exact Or.inr ⟨h, hx⟩
  · rintro (hx | ⟨h, -⟩)
    · exact diskN_of_mem hx
    · exact h
theorem diskF_faceStep {x : D} (h : G.DiskF r x) : G.DiskF r (G.face x) := by
  obtain ⟨⟨y, hy, hpath⟩, hband⟩ := h
  have hxr : x ∉ r := fun hc => hband (G.fband_of_mem hc)
  refine ⟨⟨y, hy, hpath.tail ⟨hxr, Or.inr rfl⟩⟩, ?_⟩
  rwa [G.fband_face]
theorem diskF_faceInv [Finite D] {x : D} (h : G.DiskF r x) : G.DiskF r (G.face⁻¹ x) := by
  refine closed_of_closed_inv (f := G.face⁻¹) (fun z hz => ?_) h
  rw [inv_inv]
  exact diskF_faceStep hz
theorem diskFC_faceStep [Finite D] {x : D} (h : G.DiskFC r x) : G.DiskFC r (G.face x) := by
  obtain ⟨hN, hband⟩ := h
  have hband' : ¬ G.Fband r (G.face x) := by rwa [G.fband_face]
  refine ⟨fun hc => hN ?_, hband'⟩
  have hF : G.DiskF r (G.face x) := ⟨hc, hband'⟩
  have hx : G.DiskF r (G.face⁻¹ (G.face x)) := diskF_faceInv hF
  simpa using hx.1
theorem diskFC_faceInv [Finite D] {x : D} (h : G.DiskFC r x) : G.DiskFC r (G.face⁻¹ x) := by
  refine closed_of_closed_inv (f := G.face⁻¹) (fun z hz => ?_) h
  rw [inv_inv]
  exact diskFC_faceStep hz
theorem diskN_node_iff [Finite D] {x : D} : G.DiskN r (G.node x) ↔ G.DiskN r x := by
  refine ⟨fun h => ?_, diskN_node⟩
  simpa using diskN_nodeInv h
theorem diskF_face_iff [Finite D] {x : D} : G.DiskF r (G.face x) ↔ G.DiskF r x :=
  ⟨fun h => by simpa using diskF_faceInv h, diskF_faceStep⟩
theorem diskFC_face_iff [Finite D] {x : D} : G.DiskFC r (G.face x) ↔ G.DiskFC r x :=
  ⟨fun h => by simpa using diskFC_faceInv h, diskFC_faceStep⟩
theorem DiskF.diskN {x : D} (h : G.DiskF r x) : G.DiskN r x := h.1
theorem DiskF.not_mem {x : D} (h : G.DiskF r x) : x ∉ r := fun hx => h.2 (fband_of_mem hx)
theorem DiskF.diskE {x : D} (h : G.DiskF r x) : G.DiskE r x := ⟨h.1, h.not_mem⟩
theorem diskF_of_diskN {x : D} (h : G.DiskN r x) (hb : ¬ G.Fband r x) : G.DiskF r x := ⟨h, hb⟩
theorem diskF_or_diskFC {x : D} (h : ¬ G.Fband r x) : G.DiskF r x ∨ G.DiskFC r x := by
  by_cases hN : G.DiskN r x
  · exact Or.inl ⟨hN, h⟩
  · exact Or.inr ⟨hN, h⟩
theorem not_diskF_and_diskFC {x : D} : ¬ (G.DiskF r x ∧ G.DiskFC r x) :=
  fun h => h.2.1 h.1.1
theorem kernel_iff {x : D} : G.Kernel r x ↔ G.DiskF r x ∨ G.DiskFC r x := by
  refine ⟨diskF_or_diskFC, ?_⟩
  rintro (⟨-, hb⟩ | ⟨-, hb⟩) <;> exact hb
theorem fband_or_diskF_or_diskFC (x : D) : G.Fband r x ∨ G.DiskF r x ∨ G.DiskFC r x := by
  by_cases hb : G.Fband r x
  · exact Or.inl hb
  · exact Or.inr (diskF_or_diskFC hb)
theorem dlink_rotate {n : ℕ} {x y : D} : G.DLink (r.rotate n) x y ↔ G.DLink r x y := by
  simp only [DLink, List.mem_rotate]
theorem dconnect_rotate {n : ℕ} {x y : D} :
    G.DConnect (r.rotate n) x y ↔ G.DConnect r x y := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail (dlink_rotate.mp hbc)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail (dlink_rotate.mpr hbc)
@[simp] theorem diskN_rotate {n : ℕ} {x : D} : G.DiskN (r.rotate n) x ↔ G.DiskN r x := by
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y, List.mem_rotate.mp hy, dconnect_rotate.mp h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y, List.mem_rotate.mpr hy, dconnect_rotate.mpr h⟩
@[simp] theorem diskE_rotate {n : ℕ} {x : D} : G.DiskE (r.rotate n) x ↔ G.DiskE r x := by
  simp only [DiskE, diskN_rotate, List.mem_rotate]
@[simp] theorem diskF_rotate {n : ℕ} {x : D} : G.DiskF (r.rotate n) x ↔ G.DiskF r x := by
  simp only [DiskF, diskN_rotate, fband_rotate]
@[simp] theorem diskFC_rotate {n : ℕ} {x : D} : G.DiskFC (r.rotate n) x ↔ G.DiskFC r x := by
  simp only [DiskFC, diskN_rotate, fband_rotate]
section ListAux
variable {α : Type*} {R : α → α → Prop}
private theorem getLastD_append (x : α) (p q : List α) :
    (p ++ q).getLastD x = q.getLastD (p.getLastD x) := by
  match q with
  | [] => rw [List.append_nil]; rfl
  | a :: q => rw [getLastD_append_cons, getLastD_cons]
private theorem isChain_append_getLastD : ∀ {l₁ : List α} {x : α} {l₂ : List α},
    List.IsChain R (x :: l₁) → List.IsChain R (l₁.getLastD x :: l₂) →
      List.IsChain R (x :: (l₁ ++ l₂)) := by
  intro l₁
  induction l₁ with
  | nil => intro x l₂ _ h₂; exact h₂
  | cons a l₁ ih =>
    intro x l₂ h₁ h₂
    obtain ⟨hxa, htail⟩ := List.isChain_cons_cons.mp h₁
    rw [List.cons_append]
    exact List.IsChain.cons_cons hxa (ih htail (by rwa [getLastD_cons] at h₂))
private theorem exists_chain_of_reflTransGen {a b : α} (h : Relation.ReflTransGen R a b) :
    ∃ l : List α, List.IsChain R (a :: l) ∧ l.getLastD a = b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], List.IsChain.singleton _, rfl⟩
  | head hab _ ih =>
    obtain ⟨l, hl, hlast⟩ := ih
    exact ⟨_ :: l, List.IsChain.cons_cons hab hl, by rw [getLastD_cons]; exact hlast⟩
end ListAux
variable (G r)
open scoped Classical in
noncomputable def RClink (x : D) : D := G.face (if x ∈ r then G.edge x else x)
variable {G r}
theorem rclink_of_mem {x : D} (hx : x ∈ r) : G.RClink r x = G.face (G.edge x) := by
  simp only [RClink, hx, ite_true]
theorem rclink_of_not_mem {x : D} (hx : x ∉ r) : G.RClink r x = G.face x := by
  simp only [RClink, hx, ite_false]
theorem node_rclink_of_mem {x : D} (hx : x ∈ r) : G.node (G.RClink r x) = x := by
  rw [rclink_of_mem hx]; exact G.edgeK x
theorem clink_rclink (x : D) : G.Clink x (G.RClink r x) := by
  by_cases hx : x ∈ r
  · exact Or.inl (node_rclink_of_mem hx).symm
  · rw [rclink_of_not_mem hx]; exact Or.inr rfl
theorem diskN_face {x : D} (h : G.DiskN r x) (hx : x ∉ r) : G.DiskN r (G.face x) := by
  obtain ⟨y, hy, hpath⟩ := h
  exact ⟨y, hy, hpath.tail ⟨hx, Or.inr rfl⟩⟩
private theorem exists_nodup_faceChain [Finite D] {u v : D} (h : G.CFace u v) :
    ∃ c : List D, List.IsChain (fun a b => b = G.face a) (u :: c) ∧ (u :: c).Nodup ∧
      c.getLastD u = v := by
  obtain ⟨l, hl, hlast⟩ :=
    exists_chain_of_reflTransGen ((sameCycle_iff_reflTransGen G.face u v).mp h)
  obtain ⟨q, hq, hqn, hqlast, -⟩ := List.IsChain.exists_nodup hl
  exact ⟨q, hq, hqn, by rw [hqlast, hlast]⟩
private theorem isChain_rclink_of_faceChain [Finite D] (hsr : G.Simple r) :
    ∀ (u : D) (c : List D), List.IsChain (fun a b => b = G.face a) (u :: c) →
      (u :: c).Nodup → c.getLastD u ∈ r →
      List.IsChain (fun a b => b = G.RClink r a) (u :: c) := by
  intro u c
  induction c generalizing u with
  | nil => intro _ _ _; exact List.IsChain.singleton _
  | cons b c ih =>
    intro hc hu hlast
    rw [getLastD_cons] at hlast
    obtain ⟨hub, htail⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨hunotin, hnodup⟩ := List.nodup_cons.mp hu
    have hur : u ∉ r := by
      intro hur
      have hmem : c.getLastD b ∈ u :: b :: c :=
        List.mem_cons_of_mem _ (getLastD_mem_cons b c)
      have hface : G.CFace u (c.getLastD b) :=
        sameCycle_of_mem_isChain hc List.mem_cons_self hmem
      exact hunotin (hsr.eq_of_cface hur hlast hface ▸ getLastD_mem_cons b c)
    exact List.IsChain.cons_cons (hub.trans (rclink_of_not_mem hur).symm)
      (ih b htail hnodup hlast)
private theorem exists_ringContour [Finite D] (hsr : G.Simple r) :
    ∀ (p : List D) (y : D), y ∈ r → (∀ t ∈ p, t ∈ r) →
      List.IsChain G.Rlink (y :: p) → p.Nodup →
      ∃ c : List D, List.IsChain (fun a b => b = G.RClink r a) (y :: c) ∧ c.Nodup ∧
        c.getLastD y = p.getLastD y ∧ (∀ t ∈ p, t ∈ c) ∧ ∀ t, G.Fband c t → G.Fband p t := by
  intro p
  induction p with
  | nil =>
    intro y _ _ _ _
    exact ⟨[], List.IsChain.singleton _, List.nodup_nil, rfl, by simp, by simp⟩
  | cons z₀ p ih =>
    intro y hy hsub hchain hnodup
    obtain ⟨hyz₀, htail⟩ := List.isChain_cons_cons.mp hchain
    have hz₀r : z₀ ∈ r := hsub z₀ List.mem_cons_self
    have hsub' : ∀ t ∈ p, t ∈ r := fun t ht => hsub t (List.mem_cons_of_mem _ ht)
    obtain ⟨hz₀p, hnodup'⟩ := List.nodup_cons.mp hnodup
    obtain ⟨c₂, hc₂chain, hc₂nodup, hc₂last, hc₂sub, hc₂band⟩ :=
      ih z₀ hz₀r hsub' htail hnodup'
    have hwz₀ : G.CFace (G.face (G.edge y)) z₀ := (G.cface_face (G.edge y)).symm.trans hyz₀
    obtain ⟨c₁, hc₁chain, hc₁nodup, hc₁last⟩ := exists_nodup_faceChain hwz₀
    have hlast₁ : (G.face (G.edge y) :: c₁).getLastD y = z₀ := by
      rw [getLastD_cons, hc₁last]
    have hz₀mem : z₀ ∈ G.face (G.edge y) :: c₁ := hc₁last ▸ getLastD_mem_cons _ c₁
    have hface₁ : ∀ t ∈ G.face (G.edge y) :: c₁, G.CFace z₀ t := fun t ht =>
      sameCycle_of_mem_isChain hc₁chain hz₀mem ht
    refine ⟨(G.face (G.edge y) :: c₁) ++ c₂, ?_, ?_, ?_, ?_, ?_⟩
    · refine isChain_append_getLastD (List.IsChain.cons_cons ?_ ?_) ?_
      · rw [rclink_of_mem hy]
      · exact isChain_rclink_of_faceChain hsr _ _ hc₁chain hc₁nodup (hc₁last ▸ hz₀r)
      · rw [hlast₁]; exact hc₂chain
    · have hdisj : ∀ t ∈ G.face (G.edge y) :: c₁, t ∉ c₂ := by
        intro t ht ht₂
        obtain ⟨u, hu, htu⟩ := hc₂band t (fband_of_mem ht₂)
        exact hz₀p (hsr.eq_of_cface hz₀r (hsub' u hu) ((hface₁ t ht).trans htu) ▸ hu)
      refine List.nodup_append.mpr ⟨hc₁nodup, hc₂nodup, ?_⟩
      intro a ha b hb hab
      exact hdisj a ha (hab ▸ hb)
    · rw [getLastD_append, hlast₁, hc₂last, getLastD_cons]
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact List.mem_append_left _ hz₀mem
      · exact List.mem_append_right _ (hc₂sub t ht)
    · intro t ht
      rcases fband_append.mp ht with ⟨u, hu, htu⟩ | ht
      · exact fband_cons.mpr (Or.inl (htu.trans (hface₁ u hu).symm))
      · exact fband_cons.mpr (Or.inr (hc₂band t ht))
private theorem diskE_of_faceChain :
    ∀ (p : List D) (u : D), G.DiskN r u →
      List.IsChain (fun a b => b = G.face a) (u :: p) →
      (∀ t ∈ u :: p, t ∉ r) → G.DiskE r (p.getLastD u) := by
  intro p
  induction p with
  | nil => intro u hu _ hoff; exact ⟨hu, hoff u List.mem_cons_self⟩
  | cons a p ih =>
    intro u hu hchain hoff
    obtain ⟨hua, htail⟩ := List.isChain_cons_cons.mp hchain
    have hur : u ∉ r := hoff u List.mem_cons_self
    rw [getLastD_cons]
    exact ih a (by rw [hua]; exact diskN_face hu hur) htail
      (fun t ht => hoff t (List.mem_cons_of_mem _ ht))
private theorem exists_split_getLastD {α : Type*} :
    ∀ (l : List α) (u v : α), v ∈ u :: l →
      ∃ d e : List α, u :: l = (u :: d) ++ e ∧ d.getLastD u = v := by
  intro l
  induction l with
  | nil =>
    intro u v hv
    rw [List.mem_singleton] at hv
    exact ⟨[], [], rfl, hv.symm⟩
  | cons a l ih =>
    intro u v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact ⟨[], a :: l, rfl, rfl⟩
    · obtain ⟨d, e, hde, hdlast⟩ := ih a v hv'
      exact ⟨a :: d, e, by rw [List.cons_append, ← hde], by rw [getLastD_cons, hdlast]⟩
private theorem getLast?_cons_eq {α : Type*} :
    ∀ (p : List α) (x : α), (x :: p).getLast? = some (p.getLastD x) := by
  intro p
  induction p with
  | nil => intro x; rfl
  | cons a p ih => intro x; rw [List.getLast?_cons_cons, ih a, getLastD_cons]
private theorem getLast_cons_eq_getLastD {α : Type*} (x : α) (p : List α) :
    (x :: p).getLast (List.cons_ne_nil x p) = p.getLastD x := by
  have h1 := List.getLast?_eq_some_getLast (List.cons_ne_nil x p)
  rw [getLast?_cons_eq] at h1
  exact (Option.some_inj.mp h1).symm
theorem diskE_edge [Finite D] (hplan : G.Planar) (hscyc : G.Scycle G.Rlink r)
    {x : D} (h : G.DiskE r x) : G.DiskE r (G.edge x) := by
  classical
  obtain ⟨hdN, hxr⟩ := h
  have hsr : G.Simple r := hscyc.simple
  obtain ⟨x', hx'def⟩ : ∃ w : D, w = G.face (G.edge x) := ⟨_, rfl⟩
  have hnx' : G.node x' = x := by rw [hx'def]; exact G.edgeK x
  have hdNx' : G.DiskN r x' := by
    have h1 : G.DiskN r (G.node⁻¹ x) := diskN_nodeInv hdN
    rwa [show G.node⁻¹ x = x' from by rw [Equiv.Perm.inv_eq_iff_eq, hnx']] at h1
  obtain ⟨a₀, q, hq₀⟩ := List.exists_cons_of_ne_nil (orbitList_ne_nil G.face x')
  have hq : orbitList G.face x' = x' :: q := by
    have hhd := head_orbitList G.face x'
    rw [hq₀] at hhd ⊢
    rw [List.headD_cons] at hhd
    rw [hhd]
  have hqchain : List.IsChain (fun a b => b = G.face a) (x' :: q) := by
    rw [← hq]; exact isChain_orbitList G.face x'
  have hqnodup : (x' :: q).Nodup := by rw [← hq]; exact nodup_orbitList G.face x'
  have hqmem : ∀ t : D, t ∈ x' :: q ↔ G.CFace x' t := by
    intro t; rw [← hq]; exact mem_orbitList
  have hqlast : q.getLastD x' = G.edge x := by
    have hcl := apply_getLastD_orbitList G.face x'
    rw [hq, getLastD_cons] at hcl
    exact G.face.injective (by rw [hcl, hx'def])
  by_cases hoffE : ∃ t ∈ x' :: q, t ∈ r
  case neg =>
    have hoff : ∀ t ∈ x' :: q, t ∉ r := fun t ht htr => hoffE ⟨t, ht, htr⟩
    rw [← hqlast]
    exact diskE_of_faceChain q x' hdNx' hqchain hoff
  obtain ⟨y, hyq, hyr⟩ := hoffE
  obtain ⟨ra, rb, hrsplit⟩ := List.append_of_mem hyr
  obtain ⟨r₁, hr₁def⟩ : ∃ l : List D, l = rb ++ ra := ⟨_, rfl⟩
  have hrot : r.rotate ra.length = y :: r₁ := by
    rw [hrsplit, hr₁def,
      List.rotate_eq_drop_append_take (by simp), List.drop_left, List.take_left]
    rfl
  have hcycrr : IsCyclicChain G.Rlink (y :: r₁) := by
    rw [← hrot]; exact isCyclicChain_rotate.mpr hscyc.isCyclicChain
  have hsimrr : G.Simple (y :: r₁) := by
    rw [← hrot]; exact simple_rotate.mpr hsr
  have hmemrr : ∀ t : D, t ∈ y :: r₁ ↔ t ∈ r := by
    intro t; rw [← hrot]; exact List.mem_rotate
  obtain ⟨hr₁y, hr₁nodup⟩ := List.nodup_cons.mp hsimrr.nodup
  have hzy : G.Rlink (r₁.getLastD y) y := by
    have h1 := (isCyclicChain_cons.mp hcycrr).2
    rwa [getLast_cons_eq_getLastD] at h1
  have hzr : r₁.getLastD y ∈ r := (hmemrr _).mp (getLastD_mem_cons y r₁)
  obtain ⟨z', hz'def⟩ : ∃ w : D, w = G.face (G.edge (r₁.getLastD y)) := ⟨_, rfl⟩
  have hnz' : G.node z' = r₁.getLastD y := by rw [hz'def]; exact G.edgeK _
  have hyz' : G.CFace y z' := by
    rw [hz'def]; exact hzy.symm.trans (G.cface_face _)
  have hz'q : z' ∈ x' :: q := (hqmem z').mpr (((hqmem y).mp hyq).trans hyz')
  have hz'ne : z' ≠ x' := by
    intro heq
    have h1 : G.face (G.edge (r₁.getLastD y)) = G.face (G.edge x) := by
      rw [← hz'def, ← hx'def]; exact heq
    exact hxr (G.edge.injective (G.face.injective h1) ▸ hzr)
  have hz'mem : z' ∈ q := (List.mem_cons.mp hz'q).resolve_left hz'ne
  obtain ⟨q₁, q₂, hqsplit⟩ := List.append_of_mem hz'mem
  have hqcat : x' :: q = (x' :: q₁) ++ (z' :: q₂) := by rw [hqsplit]; rfl
  obtain ⟨hq₁chain, hq₂chain, hLq1'⟩ := List.isChain_append.mp (hqcat ▸ hqchain)
  have hLq1 : G.face (q₁.getLastD x') = z' :=
    (hLq1' _ (by rw [getLast?_cons_eq]; rfl) z' rfl).symm
  obtain ⟨hq₁nodup, hq₂nodup, hdisjq⟩ := List.nodup_append.mp (hqcat ▸ hqnodup)
  have hq₂last : q₂.getLastD z' = G.edge x := by
    rw [← hqlast, hqsplit, getLastD_append_cons]
  rcases List.mem_append.mp (hqcat ▸ hyq) with hy1 | hy2
  ·
    have hdNz' : G.DiskN r z' := by
      have h1 : G.DiskN r (G.node⁻¹ (r₁.getLastD y)) := diskN_nodeInv (diskN_of_mem hzr)
      rwa [show G.node⁻¹ (r₁.getLastD y) = z' from
        by rw [Equiv.Perm.inv_eq_iff_eq, hnz']] at h1
    have hoff2 : ∀ t ∈ z' :: q₂, t ∉ r := by
      intro t ht htr
      have hzt : G.CFace z' t :=
        sameCycle_of_mem_isChain hq₂chain List.mem_cons_self ht
      exact hdisjq y hy1 t ht (hsr.eq_of_cface hyr htr (hyz'.trans hzt))
    rw [← hq₂last]
    exact diskE_of_faceChain q₂ z' hdNz' hq₂chain hoff2
  obtain ⟨c₂, hc₂chain, hc₂nodup, hc₂last, hc₂sub, hc₂band⟩ :=
    exists_ringContour hsr r₁ y hyr (fun t ht => (hmemrr t).mp (List.mem_cons_of_mem _ ht))
      hcycrr.isChain hr₁nodup
  have hc₂ny : ∀ t ∈ c₂, ¬ G.CFace y t := by
    intro t ht hyt
    obtain ⟨u, hu, htu⟩ := hc₂band t (fband_of_mem ht)
    exact hr₁y (hsr.eq_of_cface hyr ((hmemrr u).mp (List.mem_cons_of_mem _ hu))
      (hyt.trans htu) ▸ hu)
  obtain ⟨d, e, hde, hdlast⟩ := exists_split_getLastD q₂ z' y hy2
  have hdsub : ∀ t ∈ z' :: d, t ∈ z' :: q₂ := by
    intro t ht; rw [hde]; exact List.mem_append_left _ ht
  have hdchain : List.IsChain (fun a b => b = G.face a) (z' :: d) :=
    (List.isChain_append.mp (hde ▸ hq₂chain)).1
  have hdnodup : (z' :: d).Nodup := (List.nodup_append.mp (hde ▸ hq₂nodup)).1
  obtain ⟨c, hcdef⟩ : ∃ l : List D, l = d ++ c₂ := ⟨_, rfl⟩
  have hcface : ∀ t ∈ z' :: d, G.CFace y t := by
    intro t ht
    exact sameCycle_of_mem_isChain hdchain (hdlast ▸ getLastD_mem_cons z' d) ht
  have hcchain : List.IsChain (fun a b => b = G.RClink r a) (z' :: c) := by
    rw [hcdef]
    refine isChain_append_getLastD
      (isChain_rclink_of_faceChain hsr z' d hdchain hdnodup (hdlast ▸ hyr)) ?_
    rw [hdlast]; exact hc₂chain
  have hcnodup : (z' :: c).Nodup := by
    rw [hcdef, ← List.cons_append]
    refine List.nodup_append.mpr ⟨hdnodup, hc₂nodup, ?_⟩
    intro a ha b hb hab
    exact hc₂ny b (hab ▸ hb) (hab ▸ hcface a ha)
  have hclast : c.getLastD z' = r₁.getLastD y := by
    rw [hcdef, getLastD_append, hdlast, hc₂last]
  have hcsub : ∀ t ∈ y :: r₁, t ∈ z' :: c := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · rw [hcdef, ← hdlast]
      exact List.mem_append_left _ (getLastD_mem_cons z' d)
    · rw [hcdef]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (hc₂sub t ht))
  have hcq₁ : ∀ t ∈ z' :: c, t ∉ x' :: q₁ := by
    intro t ht ht₁
    rw [hcdef] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hdisjq t ht₁ t List.mem_cons_self rfl
    rcases List.mem_append.mp ht with ht | ht
    · exact hdisjq t ht₁ t (hdsub t (List.mem_cons_of_mem _ ht)) rfl
    · refine hc₂ny t ht (hyz'.trans ?_)
      have h1 : G.CFace (q₁.getLastD x') t :=
        sameCycle_of_mem_isChain hq₁chain (getLastD_mem_cons x' q₁) ht₁
      exact ((hLq1 ▸ G.cface_face (q₁.getLastD x')).symm).trans h1
  have hcyclic : IsCyclicChain (fun a b => b = G.RClink r a) (z' :: c) := by
    refine isCyclicChain_cons.mpr ⟨hcchain, ?_⟩
    show z' = G.RClink r ((z' :: c).getLast (List.cons_ne_nil z' c))
    rw [getLast_cons_eq_getLastD, hclast, rclink_of_mem hzr, hz'def]
  have hLclosed : ∀ u ∈ z' :: c, G.RClink r u ∈ z' :: c := fun u hu =>
    mem_of_isCyclicChain hcyclic hu
  have hx'L : x' ∉ z' :: c := fun hc => hcq₁ x' hc List.mem_cons_self
  obtain ⟨x₀, hx₀r, hx₀path⟩ := hdN
  obtain ⟨pp, hppchain, hpplast⟩ := exists_chain_of_reflTransGen hx₀path
  have hx₀L : G.node⁻¹ x₀ ∈ z' :: c := by
    have h1 : G.RClink r x₀ ∈ z' :: c :=
      hLclosed x₀ (hcsub x₀ ((hmemrr x₀).mpr hx₀r))
    rwa [show G.RClink r x₀ = G.node⁻¹ x₀ from
      by rw [Equiv.Perm.eq_inv_iff_eq, node_rclink_of_mem hx₀r]] at h1
  have key : ∀ (pl : List D) (u : D), List.IsChain (G.DLink r) (u :: pl) →
      pl.getLastD u = x → (∃ t ∈ u :: pl, t ∈ z' :: c) →
      ∃ (x₁ : D) (ql : List D), G.node x₁ ∈ z' :: c ∧ List.IsChain G.Clink (x₁ :: ql) ∧
        ql.getLastD x₁ = x' ∧ ∀ t ∈ x₁ :: ql, t ∉ z' :: c := by
    intro pl
    induction pl with
    | nil =>
      intro u _ hlast hmem
      obtain ⟨t, ht, htL⟩ := hmem
      rw [List.mem_singleton] at ht
      subst ht
      refine ⟨x', [], ?_, List.IsChain.singleton _, rfl, ?_⟩
      · rw [hnx', ← hlast]; exact htL
      · intro s hs; rw [List.mem_singleton] at hs; subst hs; exact hx'L
    | cons a pl ih =>
      intro u hchain hlast hmem
      obtain ⟨hua, htail⟩ := List.isChain_cons_cons.mp hchain
      rw [getLastD_cons] at hlast
      by_cases hpE : ∃ t ∈ a :: pl, t ∈ z' :: c
      · exact ih a htail hlast hpE
      have hp : ∀ t ∈ a :: pl, t ∉ z' :: c := fun t ht htL => hpE ⟨t, ht, htL⟩
      obtain ⟨hur, hclink⟩ := hua
      have huL : u ∈ z' :: c := by
        obtain ⟨t, ht, htL⟩ := hmem
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact htL
        · exact absurd htL (hp t ht')
      have hfaceL : G.face u ∈ z' :: c := by
        have h1 := hLclosed u huL
        rwa [rclink_of_not_mem hur] at h1
      have hna : G.node a = u := by
        rcases hclink with h1 | h2
        · exact h1.symm
        · exact absurd (h2 ▸ hfaceL) (hp a List.mem_cons_self)
      refine ⟨a, pl ++ [x'], by rw [hna]; exact huL, ?_, ?_, ?_⟩
      · refine isChain_append_getLastD (List.IsChain.imp (fun _ _ hd => hd.2) htail) ?_
        rw [hlast]
        exact List.IsChain.cons_cons (Or.inl hnx'.symm) (List.IsChain.singleton _)
      · rw [getLastD_append]; rfl
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact hp _ List.mem_cons_self
        rcases List.mem_append.mp ht' with h1 | h1
        · exact hp _ (List.mem_cons_of_mem _ h1)
        · rw [List.mem_singleton] at h1; subst h1; exact hx'L
  obtain ⟨x₁, pth, hnx₁L, hpthchain, hpthlast, hpthoff⟩ :=
    key pp (G.node⁻¹ x₀) hppchain hpplast ⟨G.node⁻¹ x₀, List.mem_cons_self, hx₀L⟩
  have hq₁clink : List.IsChain G.Clink (x' :: q₁) :=
    List.IsChain.imp (fun _ _ hf => Or.inr hf.symm) hq₁chain
  have hc0chain : List.IsChain G.Clink (x₁ :: (pth ++ q₁)) :=
    isChain_append_getLastD hpthchain (by rw [hpthlast]; exact hq₁clink)
  have hc0last : (pth ++ q₁).getLastD x₁ = q₁.getLastD x' := by
    rw [getLastD_append, hpthlast]
  have hc0off : ∀ t ∈ x₁ :: (pth ++ q₁), t ∉ z' :: c := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact hpthoff _ List.mem_cons_self
    rcases List.mem_append.mp ht' with h1 | h1
    · exact hpthoff _ (List.mem_cons_of_mem _ h1)
    · exact fun hL => hcq₁ _ hL (List.mem_cons_of_mem _ h1)
  obtain ⟨c₁, hc₁chain, hc₁nodup, hc₁last, hc₁sub⟩ := List.IsChain.exists_nodup hc0chain
  have hcclink : List.IsChain G.Clink (z' :: c) :=
    List.IsChain.imp (fun a _ hf => by rw [hf]; exact clink_rclink a) hcchain
  have hdata : G.MoebiusData x₁ (c₁ ++ z' :: c) z' := by
    refine ⟨?_, ?_, ?_, c₁, c, rfl, List.mem_cons.mp hnx₁L⟩
    · refine List.nodup_append.mpr ⟨hc₁nodup, hcnodup, ?_⟩
      intro s hs t ht hst
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact hc0off _ List.mem_cons_self (hst ▸ ht)
      · exact hc0off _ (List.mem_cons_of_mem _ (hc₁sub _ hs')) (hst ▸ ht)
    · refine isChain_append_cons hc₁chain ?_ hcclink
      rw [hc₁last, hc0last]
      exact Or.inr hLq1
    · rw [getLastD_append_cons, hclast, hnz']
  have hjordan : G.Jordan := hplan.jordan
  exact absurd (G.moebiusPath_of_data hdata) (hjordan _)
theorem diskE_edgeInv [Finite D] (hplan : G.Planar) (hscyc : G.Scycle G.Rlink r)
    {x : D} (h : G.DiskE r x) : G.DiskE r (G.edge⁻¹ x) := by
  refine closed_of_closed_inv (f := G.edge⁻¹) (fun z hz => ?_) h
  rw [inv_inv]
  exact diskE_edge hplan hscyc hz
theorem diskE_edge_iff [Finite D] (hplan : G.Planar) (hscyc : G.Scycle G.Rlink r)
    {x : D} : G.DiskE r (G.edge x) ↔ G.DiskE r x := by
  refine ⟨fun h => ?_, diskE_edge hplan hscyc⟩
  simpa using diskE_edgeInv hplan hscyc h
theorem diskN_edge_of_not_mem [Finite D] (hplan : G.Planar) (hscyc : G.Scycle G.Rlink r)
    {x : D} (h : G.DiskN r x) (hx : x ∉ r) : G.DiskN r (G.edge x) :=
  (diskE_edge hplan hscyc ⟨h, hx⟩).1
theorem diskE_edge_of_diskF [Finite D] (hplan : G.Planar) (hscyc : G.Scycle G.Rlink r)
    {x : D} (h : G.DiskF r x) : G.DiskE r (G.edge x) :=
  diskE_edge hplan hscyc h.diskE
section ListCyclic
variable {α : Type*}
private theorem rel_getElem_succ {e : α → α → Prop} {l : List α} (hcyc : IsCyclicChain e l)
    {i k : ℕ} (hi : i < l.length) (hk : k < l.length) (hik : k = (i + 1) % l.length) :
    e l[i] l[k] := by
  rcases Nat.lt_or_ge (i + 1) l.length with hlt | hge
  · have hk' : k = i + 1 := by rw [hik, Nat.mod_eq_of_lt hlt]
    subst hk'
    exact List.isChain_iff_getElem.mp hcyc.isChain i hlt
  · have hi1 : i + 1 = l.length := by omega
    have hi' : l.length - 1 = i := by omega
    have hk0 : k = 0 := by rw [hik, hi1, Nat.mod_self]
    subst hk0
    have hmem1 : l[i] ∈ l.getLast? := by
      rw [Option.mem_def, List.getLast?_eq_getElem?, hi', List.getElem?_eq_getElem hi]
    have hmem2 : l[0] ∈ l.head? := by
      rw [Option.mem_def, List.head?_eq_getElem?, List.getElem?_eq_getElem]
    exact hcyc.2 _ hmem1 _ hmem2
private theorem rel_next [DecidableEq α] {e : α → α → Prop} {l : List α}
    (hcyc : IsCyclicChain e l) (hl : l.Nodup) {x : α} (hx : x ∈ l) : e x (l.next x hx) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [List.next_getElem l hl i hi]
  exact rel_getElem_succ hcyc hi _ rfl
private theorem isCyclicChain_of_map_eq_rotate {F : α → α} {l : List α}
    (h : l.map F = l.rotate 1) : IsCyclicChain (fun a b => b = F a) l := by
  have hget : ∀ (i k : ℕ) (hi : i < l.length) (hk : k < l.length),
      k = (i + 1) % l.length → F l[i] = l[k] := by
    intro i k hi hk hik
    have h2 := List.getElem_of_eq h (show i < (l.map F).length by simpa using hi)
    rw [List.getElem_map, List.getElem_rotate] at h2
    subst hik
    exact h2
  refine ⟨List.isChain_iff_getElem.mpr ?_, ?_⟩
  · intro i hi
    exact (hget i (i + 1) (by omega) hi (by rw [Nat.mod_eq_of_lt hi])).symm
  · intro a ha b hb
    have hne : l ≠ [] := by
      intro h0; rw [h0] at ha; simp at ha
    have hpos : 0 < l.length := List.length_pos_iff.mpr hne
    have hae : a = l[l.length - 1] := by
      rw [Option.mem_def, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (show l.length - 1 < l.length by omega)] at ha
      exact (Option.some_inj.mp ha).symm
    have hbe : b = l[0] := by
      rw [Option.mem_def, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos] at hb
      exact (Option.some_inj.mp hb).symm
    rw [hae, hbe]
    exact (hget (l.length - 1) 0 (by omega) hpos
      (by rw [Nat.sub_add_cancel hpos, Nat.mod_self])).symm
private theorem next_congr [DecidableEq α] {l : List α} {a b : α} (hab : a = b)
    (ha : a ∈ l) (hb : b ∈ l) : l.next a ha = l.next b hb := by
  subst hab; rfl
end ListCyclic
section SnipDisk
variable [DecidableEq D]
variable (G r)
def snipdEdge (x : D) : D := if h : x ∈ r then r.next x h else G.edge x
def snipdFace (x : D) : D := if h : x ∈ r then G.face (G.edge (r.prev x h)) else G.face x
variable {G r}
theorem snipdEdge_of_mem {x : D} (hx : x ∈ r) : G.snipdEdge r x = r.next x hx := dif_pos hx
theorem snipdEdge_of_not_mem {x : D} (hx : x ∉ r) : G.snipdEdge r x = G.edge x := dif_neg hx
theorem snipdFace_of_mem {x : D} (hx : x ∈ r) :
    G.snipdFace r x = G.face (G.edge (r.prev x hx)) := dif_pos hx
theorem snipdFace_of_not_mem {x : D} (hx : x ∉ r) : G.snipdFace r x = G.face x := dif_neg hx
variable [Finite D]
theorem diskN_snipdEdge (hplan : G.Planar) (hscyc : G.Scycle G.Rlink r)
    {x : D} (h : G.DiskN r x) : G.DiskN r (G.snipdEdge r x) := by
  by_cases hx : x ∈ r
  · rw [snipdEdge_of_mem hx]
    exact diskN_of_mem (List.next_mem _ _ _)
  · rw [snipdEdge_of_not_mem hx]
    exact diskN_edge_of_not_mem hplan hscyc h hx
theorem diskN_snipdFace {x : D} (h : G.DiskN r x) : G.DiskN r (G.snipdFace r x) := by
  by_cases hx : x ∈ r
  · rw [snipdFace_of_mem hx]
    refine diskN_node_iff.mp ?_
    rw [G.edgeK]
    exact diskN_of_mem (List.prev_mem _ _ _)
  · rw [snipdFace_of_not_mem hx]
    exact diskN_face h hx
theorem snipd_cancel3 (hplan : G.Planar) (hscyc : G.Scycle G.Rlink r) {x : D} (hx : G.DiskN r x) :
    G.node (G.snipdFace r (G.snipdEdge r x)) = x := by
  by_cases hxr : x ∈ r
  · rw [snipdEdge_of_mem hxr, snipdFace_of_mem (List.next_mem _ _ _),
      List.prev_next r hscyc.nodup x hxr, G.edgeK]
  · have hedge : G.edge x ∉ r := (diskE_edge hplan hscyc ⟨hx, hxr⟩).2
    rw [snipdEdge_of_not_mem hxr, snipdFace_of_not_mem hedge, G.edgeK]
variable (G r)
noncomputable def snipDisk (hplan : G.Planar) (hscyc : G.Scycle G.Rlink r) :
    Hypermap {x : D // G.DiskN r x} :=
  Hypermap.ofCancel3
    (fun u => ⟨G.snipdEdge r u.1, diskN_snipdEdge hplan hscyc u.2⟩)
    (fun u => ⟨G.node u.1, diskN_node u.2⟩)
    (fun u => ⟨G.snipdFace r u.1, diskN_snipdFace u.2⟩)
    (fun u => Subtype.ext (snipd_cancel3 hplan hscyc u.2))
variable {G r}
@[simp] theorem snipDisk_edge (hplan : G.Planar) (hscyc : G.Scycle G.Rlink r)
    (u : {x : D // G.DiskN r x}) : ((snipDisk G r hplan hscyc).edge u).1 = G.snipdEdge r u.1 :=
  rfl
@[simp] theorem snipDisk_node (hplan : G.Planar) (hscyc : G.Scycle G.Rlink r)
    (u : {x : D // G.DiskN r x}) : ((snipDisk G r hplan hscyc).node u).1 = G.node u.1 := rfl
@[simp] theorem snipDisk_face (hplan : G.Planar) (hscyc : G.Scycle G.Rlink r)
    (u : {x : D // G.DiskN r x}) : ((snipDisk G r hplan hscyc).face u).1 = G.snipdFace r u.1 :=
  rfl
variable (G r)
def snipd (u : {x : D // G.DiskN r x}) : D := u.1
def snipdRing : List {x : D // G.DiskN r x} :=
  r.pmap (fun x (h : x ∈ r) => (⟨x, diskN_of_mem h⟩ : {x : D // G.DiskN r x})) fun _ h => h
variable {G r}
omit [DecidableEq D] [Finite D] in
theorem snipd_injective : Function.Injective (G.snipd r) := fun _ _ h => Subtype.ext h
omit [DecidableEq D] in
@[simp] theorem map_snipdRing : (G.snipdRing r).map (G.snipd r) = r := by
  rw [snipdRing, List.map_pmap]
  simp [snipd]
omit [DecidableEq D] in
theorem mem_snipdRing {u : {x : D // G.DiskN r x}} : u ∈ G.snipdRing r ↔ G.snipd r u ∈ r := by
  constructor
  · intro h
    have h2 : G.snipd r u ∈ (G.snipdRing r).map (G.snipd r) := List.mem_map_of_mem h
    rwa [map_snipdRing] at h2
  · intro h
    have h2 : G.snipd r u ∈ (G.snipdRing r).map (G.snipd r) := by
      rw [map_snipdRing]; exact h
    obtain ⟨v, hv, hveq⟩ := List.mem_map.mp h2
    rwa [snipd_injective hveq] at hv
omit [DecidableEq D] in
theorem nodup_snipdRing (hscyc : G.Scycle G.Rlink r) : (G.snipdRing r).Nodup :=
  List.Nodup.of_map _ (by rw [map_snipdRing]; exact hscyc.nodup)
theorem isCyclicChain_snipdRing (hplan : G.Planar) (hscyc : G.Scycle G.Rlink r) :
    IsCyclicChain (fun u v => v = (snipDisk G r hplan hscyc).edge u) (G.snipdRing r) := by
  refine isCyclicChain_of_map_eq_rotate ?_
  refine List.map_injective_iff.mpr (snipd_injective (G := G) (r := r)) ?_
  rw [List.map_map, List.map_rotate, map_snipdRing, snipdRing, List.map_pmap,
    ← List.pmap_next_eq_rotate_one r hscyc.nodup]
  refine List.pmap_congr_left _ ?_
  intro a ha _ _
  exact snipdEdge_of_mem ha
theorem cface_snipd (hplan : G.Planar) (hscyc : G.Scycle G.Rlink r)
    {u v : {x : D // G.DiskN r x}} (h : (snipDisk G r hplan hscyc).CFace u v) :
    G.CFace (G.snipd r u) (G.snipd r v) := by
  have hstep : ∀ w : {x : D // G.DiskN r x},
      G.CFace (G.snipd r w) (G.snipd r ((snipDisk G r hplan hscyc).face w)) := by
    intro w
    change G.CFace w.1 (G.snipdFace r w.1)
    by_cases hw : w.1 ∈ r
    · rw [snipdFace_of_mem hw]
      have h1 := rel_next hscyc.isCyclicChain hscyc.nodup (List.prev_mem r w.1 hw)
      rw [List.next_prev r hscyc.nodup w.1 hw] at h1
      exact h1.symm.trans (G.cface_face _)
    · rw [snipdFace_of_not_mem hw]
      exact G.cface_face w.1
  replace h := (sameCycle_iff_reflTransGen (snipDisk G r hplan hscyc).face u v).mp h
  induction h with
  | refl => exact SameCycle.refl _ _
  | tail _ hbc ih =>
    rw [hbc]
    exact ih.trans (hstep _)
theorem simple_snipdRing (hplan : G.Planar) (hscyc : G.Scycle G.Rlink r) :
    (snipDisk G r hplan hscyc).Simple (G.snipdRing r) := by
  refine List.Pairwise.imp_of_mem ?_ (nodup_snipdRing hscyc)
  intro a b ha hb hab hcf
  exact hab (snipd_injective (hscyc.simple.eq_of_cface (mem_snipdRing.mp ha)
    (mem_snipdRing.mp hb) (cface_snipd hplan hscyc hcf)))
theorem scycle_snipdRing (hplan : G.Planar) (hscyc : G.Scycle G.Rlink r) :
    (snipDisk G r hplan hscyc).Scycle
      (fun u v => v = (snipDisk G r hplan hscyc).edge u) (G.snipdRing r) :=
  ⟨isCyclicChain_snipdRing hplan hscyc, simple_snipdRing hplan hscyc⟩
end SnipDisk
section SnipRem
variable [DecidableEq D] [Finite D]
variable (G r)
def sniprNode (x : D) : D := if h : x ∈ r then r.prev x h else G.node x
def sniprFace (x : D) : D :=
  if h : G.node (G.face x) ∈ r then r.next (G.node (G.face x)) h else G.face x
variable {G r}
omit [Finite D] in
theorem sniprNode_of_mem {x : D} (hx : x ∈ r) : G.sniprNode r x = r.prev x hx :=
  dif_pos hx
omit [Finite D] in
theorem sniprNode_of_not_mem {x : D} (hx : x ∉ r) : G.sniprNode r x = G.node x :=
  dif_neg hx
omit [Finite D] in
theorem sniprFace_of_mem {x : D} (hx : G.node (G.face x) ∈ r) :
    G.sniprFace r x = r.next (G.node (G.face x)) hx := dif_pos hx
omit [Finite D] in
theorem sniprFace_of_not_mem {x : D} (hx : G.node (G.face x) ∉ r) :
    G.sniprFace r x = G.face x := dif_neg hx
omit [DecidableEq D] in
theorem not_diskE_edge (hplan : G.Planar) (hscyc : G.Scycle G.Rlink r) {x : D}
    (h : ¬ G.DiskE r x) : ¬ G.DiskE r (G.edge x) :=
  fun hc => h ((diskE_edge_iff hplan hscyc).mp hc)
theorem not_diskE_sniprNode {x : D} (h : ¬ G.DiskE r x) :
    ¬ G.DiskE r (G.sniprNode r x) := by
  by_cases hx : x ∈ r
  · rw [sniprNode_of_mem hx]
    exact fun hc => hc.2 (List.prev_mem _ _ _)
  · rw [sniprNode_of_not_mem hx]
    exact fun hc => h ⟨diskN_node_iff.mp hc.1, hx⟩
theorem not_diskE_sniprFace (hplan : G.Planar) (hscyc : G.Scycle G.Rlink r) {x : D}
    (h : ¬ G.DiskE r x) : ¬ G.DiskE r (G.sniprFace r x) := by
  by_cases hx : G.node (G.face x) ∈ r
  · rw [sniprFace_of_mem hx]
    exact fun hc => hc.2 (List.next_mem _ _ _)
  · rw [sniprFace_of_not_mem hx]
    intro hc
    refine h ?_
    have h2 := diskE_edge hplan hscyc (⟨diskN_node hc.1, hx⟩ : G.DiskE r (G.node (G.face x)))
    rwa [G.faceK] at h2
theorem snipr_cancel3 (hscyc : G.Scycle G.Rlink r) {x : D}
    (hx : ¬ G.DiskE r x) : G.sniprNode r (G.sniprFace r (G.edge x)) = x := by
  by_cases hxr : x ∈ r
  · have hn : G.node (G.face (G.edge x)) ∈ r := by rw [G.edgeK]; exact hxr
    rw [sniprFace_of_mem hn, next_congr (G.edgeK x) hn hxr,
      sniprNode_of_mem (List.next_mem _ _ _), List.prev_next r hscyc.nodup x hxr]
  · have hn : G.node (G.face (G.edge x)) ∉ r := by rw [G.edgeK]; exact hxr
    have hfe : G.face (G.edge x) ∉ r := by
      intro hc
      refine hx ⟨?_, hxr⟩
      have h2 : G.DiskN r (G.node (G.face (G.edge x))) := diskN_node (diskN_of_mem hc)
      rwa [G.edgeK] at h2
    rw [sniprFace_of_not_mem hn, sniprNode_of_not_mem hfe, G.edgeK]
variable (G r)
noncomputable def snipRem (hplan : G.Planar) (hscyc : G.Scycle G.Rlink r) :
    Hypermap {x : D // ¬ G.DiskE r x} :=
  Hypermap.ofCancel3
    (fun u => ⟨G.edge u.1, not_diskE_edge hplan hscyc u.2⟩)
    (fun u => ⟨G.sniprNode r u.1, not_diskE_sniprNode u.2⟩)
    (fun u => ⟨G.sniprFace r u.1, not_diskE_sniprFace hplan hscyc u.2⟩)
    (fun u => Subtype.ext (snipr_cancel3 hscyc u.2))
def snipr (u : {x : D // ¬ G.DiskE r x}) : D := u.1
def sniprRing : List {x : D // ¬ G.DiskE r x} :=
  r.reverse.pmap (fun x (h : x ∈ r.reverse) =>
    (⟨x, fun hc => hc.2 (List.mem_reverse.mp h)⟩ : {x : D // ¬ G.DiskE r x})) fun _ h => h
variable {G r}
@[simp] theorem snipRem_edge (hplan : G.Planar) (hscyc : G.Scycle G.Rlink r)
    (u : {x : D // ¬ G.DiskE r x}) : ((snipRem G r hplan hscyc).edge u).1 = G.edge u.1 := rfl
@[simp] theorem snipRem_node (hplan : G.Planar) (hscyc : G.Scycle G.Rlink r)
    (u : {x : D // ¬ G.DiskE r x}) :
    ((snipRem G r hplan hscyc).node u).1 = G.sniprNode r u.1 := rfl
@[simp] theorem snipRem_face (hplan : G.Planar) (hscyc : G.Scycle G.Rlink r)
    (u : {x : D // ¬ G.DiskE r x}) :
    ((snipRem G r hplan hscyc).face u).1 = G.sniprFace r u.1 := rfl
omit [DecidableEq D] [Finite D] in
theorem snipr_injective : Function.Injective (G.snipr r) := fun _ _ h => Subtype.ext h
omit [DecidableEq D] [Finite D] in
@[simp] theorem map_sniprRing : (G.sniprRing r).map (G.snipr r) = r.reverse := by
  rw [sniprRing, List.map_pmap]
  simp [snipr]
omit [DecidableEq D] [Finite D] in
theorem mem_sniprRing {u : {x : D // ¬ G.DiskE r x}} :
    u ∈ G.sniprRing r ↔ G.snipr r u ∈ r := by
  constructor
  · intro h
    have h2 : G.snipr r u ∈ (G.sniprRing r).map (G.snipr r) := List.mem_map_of_mem h
    rw [map_sniprRing] at h2
    exact List.mem_reverse.mp h2
  · intro h
    have h2 : G.snipr r u ∈ (G.sniprRing r).map (G.snipr r) := by
      rw [map_sniprRing]; exact List.mem_reverse.mpr h
    obtain ⟨v, hv, hveq⟩ := List.mem_map.mp h2
    rwa [snipr_injective hveq] at hv
omit [DecidableEq D] [Finite D] in
theorem nodup_sniprRing (hscyc : G.Scycle G.Rlink r) : (G.sniprRing r).Nodup :=
  List.Nodup.of_map _ (by rw [map_sniprRing]; exact List.nodup_reverse.mpr hscyc.nodup)
theorem isCyclicChain_sniprRing (hplan : G.Planar) (hscyc : G.Scycle G.Rlink r) :
    IsCyclicChain (fun u v => v = (snipRem G r hplan hscyc).node u) (G.sniprRing r) := by
  refine isCyclicChain_of_map_eq_rotate ?_
  refine List.map_injective_iff.mpr (snipr_injective (G := G) (r := r)) ?_
  rw [List.map_map, List.map_rotate, map_sniprRing, sniprRing, List.map_pmap,
    ← List.pmap_next_eq_rotate_one r.reverse (List.nodup_reverse.mpr hscyc.nodup)]
  refine List.pmap_congr_left _ ?_
  intro a ha _ _
  change G.sniprNode r a = _
  rw [sniprNode_of_mem (List.mem_reverse.mp ha)]
  exact (List.next_reverse_eq_prev r hscyc.nodup a (List.mem_reverse.mp ha)).symm
end SnipRem
section SnipPatch
variable [DecidableEq D] [Finite D]
theorem snip_patch (hplan : G.Planar) (hscyc : G.Scycle G.Rlink r) :
    Patch G (snipDisk G r hplan hscyc) (snipRem G r hplan hscyc)
      (G.snipd r) (G.snipr r) (G.snipdRing r) (G.sniprRing r) where
  injd := snipd_injective
  injr := snipr_injective
  scycle_d := scycle_snipdRing hplan hscyc
  cycle_r := isCyclicChain_sniprRing hplan hscyc
  nodup_r := nodup_sniprRing hscyc
  ring := by rw [map_sniprRing, map_snipdRing]
  range_r := by
    intro x
    have h1 : x ∈ Set.range (G.snipr r) ↔ ¬ G.DiskE r x :=
      ⟨by rintro ⟨u, rfl⟩; exact u.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩
    have h2 : x ∈ Set.range (G.snipd r) ↔ G.DiskN r x :=
      ⟨by rintro ⟨u, rfl⟩; exact u.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩
    rw [h1, h2, map_snipdRing, DiskE]
    tauto
  edge_d := by
    intro xd hxd
    exact snipdEdge_of_not_mem fun hc => hxd (mem_snipdRing.mpr hc)
  node_d := fun _ => rfl
  edge_r := fun _ => rfl
  node_r := by
    intro xr hxr
    exact sniprNode_of_not_mem fun hc => hxr (mem_sniprRing.mpr hc)
theorem planar_snipDisk (hplan : G.Planar) (hscyc : G.Scycle G.Rlink r) :
    (snipDisk G r hplan hscyc).Planar :=
  ((snip_patch hplan hscyc).planar_patch.mp hplan).1
theorem planar_snipRem (hplan : G.Planar) (hscyc : G.Scycle G.Rlink r) :
    (snipRem G r hplan hscyc).Planar :=
  ((snip_patch hplan hscyc).planar_patch.mp hplan).2
end SnipPatch
end Hypermap
end FourColor
end

-- Sew
section
namespace FourColor
open Equiv Equiv.Perm
variable {Dd Dr : Type*}
structure SewMatch (Gd : Hypermap Dd) (Gr : Hypermap Dr) (bd : List Dd)
    (br : List Dr) where
  toRest : Dd → Dr
  toDisk : Dr → Dd
  mem_edge : ∀ x : Dd, Gd.edge x ∈ bd ↔ x ∈ bd
  mem_node : ∀ y : Dr, Gr.node y ∈ br ↔ y ∈ br
  toRest_mem : ∀ x ∈ bd, toRest x ∈ br
  toDisk_mem : ∀ y ∈ br, toDisk y ∈ bd
  toDisk_toRest : ∀ x ∈ bd, toDisk (toRest x) = x
  toRest_toDisk : ∀ y ∈ br, toRest (toDisk y) = y
  node_toRest : ∀ x ∈ bd, Gr.node (toRest x) = toRest (Gd.node (Gd.face x))
namespace SewMatch
variable {Gd : Hypermap Dd} {Gr : Hypermap Dr} {bd : List Dd} {br : List Dr}
  (m : SewMatch Gd Gr bd br)
theorem edge_toDisk {y : Dr} (hy : y ∈ br) :
    Gd.edge (m.toDisk y) = m.toDisk (Gr.face (Gr.edge y)) := by
  set z := Gr.face (Gr.edge y) with hz
  have hnz : Gr.node z = y := Gr.edgeK y
  have hzb : z ∈ br := (m.mem_node z).mp (by rw [hnz]; exact hy)
  have hzd : m.toDisk z ∈ bd := m.toDisk_mem z hzb
  have hstep := m.node_toRest _ hzd
  rw [m.toRest_toDisk z hzb, hnz] at hstep
  have hmem : Gd.node (Gd.face (m.toDisk z)) ∈ bd := by
    have h1 : Gd.edge (Gd.node (Gd.face (m.toDisk z))) = m.toDisk z := Gd.faceK _
    exact (m.mem_edge _).mp (by rw [h1]; exact hzd)
  have hy' : m.toDisk y = Gd.node (Gd.face (m.toDisk z)) := by
    rw [hstep, m.toDisk_toRest _ hmem]
  rw [hy', Gd.faceK]
abbrev _root_.FourColor.SewDart (Dd : Type*) {Dr : Type*} (br : List Dr) : Type _ :=
  Dd ⊕ {y : Dr // y ∉ br}
variable [DecidableEq Dr]
def sewd (x : Dd) : SewDart Dd br := Sum.inl x
def sewr (y : Dr) : SewDart Dd br :=
  if h : y ∈ br then Sum.inl (m.toDisk y) else Sum.inr ⟨y, h⟩
@[simp] theorem sewr_of_mem {y : Dr} (hy : y ∈ br) :
    m.sewr y = Sum.inl (m.toDisk y) := by
  rw [sewr, dif_pos hy]
theorem sewr_of_not_mem {y : Dr} (hy : y ∉ br) :
    m.sewr y = Sum.inr ⟨y, hy⟩ := by
  rw [sewr, dif_neg hy]
theorem sewr_toRest {x : Dd} (hx : x ∈ bd) : m.sewr (m.toRest x) = Sum.inl x := by
  rw [m.sewr_of_mem (m.toRest_mem x hx), m.toDisk_toRest x hx]
variable [DecidableEq Dd]
def sewEdge : SewDart Dd br → SewDart Dd br
  | Sum.inl x => if h : x ∈ bd then m.sewr (Gr.edge (m.toRest x)) else Sum.inl (Gd.edge x)
  | Sum.inr u => m.sewr (Gr.edge u.val)
def sewFaceRest (y : Dr) : SewDart Dd br :=
  match m.sewr (Gr.face y) with
  | Sum.inl x => Sum.inl (Gd.face x)
  | Sum.inr u => Sum.inr u
def sewFace : SewDart Dd br → SewDart Dd br
  | Sum.inl x => if h : x ∈ bd then m.sewFaceRest (m.toRest x) else Sum.inl (Gd.face x)
  | Sum.inr u => m.sewFaceRest u.val
def sewNode : SewDart Dd br → SewDart Dd br
  | Sum.inl x => Sum.inl (Gd.node x)
  | Sum.inr u => m.sewr (Gr.node u.val)
theorem sewFace_sewr (y : Dr) : m.sewFace (m.sewr y) = m.sewFaceRest y := by
  by_cases hy : y ∈ br
  · rw [m.sewr_of_mem hy]
    show (if h : m.toDisk y ∈ bd then _ else _) = _
    rw [dif_pos (m.toDisk_mem y hy), m.toRest_toDisk y hy]
  · rw [m.sewr_of_not_mem hy]
    rfl
theorem sewCancel3 (w : SewDart Dd br) : m.sewNode (m.sewFace (m.sewEdge w)) = w := by
  match w with
  | Sum.inl x =>
    by_cases hx : x ∈ bd
    ·
      show m.sewNode (m.sewFace (if h : x ∈ bd then _ else _)) = _
      rw [dif_pos hx, m.sewFace_sewr]
      set y := m.toRest x with hy
      have hyb : y ∈ br := m.toRest_mem x hx
      have hfe : Gr.face (Gr.edge y) ∈ br := by
        refine (m.mem_node _).mp ?_
        rw [Gr.edgeK]
        exact hyb
      have hkey : m.toDisk (Gr.face (Gr.edge y)) = Gd.edge x := by
        have h := m.edge_toDisk hyb
        rw [m.toDisk_toRest x hx] at h
        exact h.symm
      show m.sewNode (match m.sewr (Gr.face (Gr.edge y)) with
        | Sum.inl z => Sum.inl (Gd.face z)
        | Sum.inr u => Sum.inr u) = _
      rw [m.sewr_of_mem hfe, hkey]
      show Sum.inl (Gd.node (Gd.face (Gd.edge x))) = Sum.inl x
      rw [Gd.edgeK]
    ·
      show m.sewNode (m.sewFace (if h : x ∈ bd then _ else _)) = _
      rw [dif_neg hx]
      have hex : Gd.edge x ∉ bd := fun hc => hx ((m.mem_edge x).mp hc)
      show m.sewNode (if h : Gd.edge x ∈ bd then _ else _) = _
      rw [dif_neg hex]
      show Sum.inl (Gd.node (Gd.face (Gd.edge x))) = Sum.inl x
      rw [Gd.edgeK]
  | Sum.inr u =>
    show m.sewNode (m.sewFace (m.sewr (Gr.edge u.val))) = _
    rw [m.sewFace_sewr]
    have hfe : Gr.face (Gr.edge u.val) ∉ br := by
      intro hc
      refine u.2 ?_
      have := (m.mem_node (Gr.face (Gr.edge u.val))).mpr hc
      rwa [Gr.edgeK] at this
    show m.sewNode (match m.sewr (Gr.face (Gr.edge u.val)) with
      | Sum.inl z => Sum.inl (Gd.face z)
      | Sum.inr v => Sum.inr v) = _
    rw [m.sewr_of_not_mem hfe]
    show m.sewr (Gr.node (Gr.face (Gr.edge u.val))) = _
    rw [Gr.edgeK, m.sewr_of_not_mem u.2]
theorem sewd_injective : Function.Injective (sewd (Dd := Dd) (br := br)) := by
  intro x y h
  exact Sum.inl_injective h
theorem sewr_injective : Function.Injective m.sewr := by
  intro y y' h
  by_cases hy : y ∈ br <;> by_cases hy' : y' ∈ br
  · rw [m.sewr_of_mem hy, m.sewr_of_mem hy'] at h
    have := Sum.inl_injective h
    rw [← m.toRest_toDisk y hy, ← m.toRest_toDisk y' hy', this]
  · rw [m.sewr_of_mem hy, m.sewr_of_not_mem hy'] at h
    exact absurd h (by simp)
  · rw [m.sewr_of_not_mem hy, m.sewr_of_mem hy'] at h
    exact absurd h (by simp)
  · rw [m.sewr_of_not_mem hy, m.sewr_of_not_mem hy'] at h
    exact congrArg Subtype.val (Sum.inr_injective h)
noncomputable def sewMap [Finite Dd] [Finite Dr] : Hypermap (SewDart Dd br) :=
  Hypermap.ofCancel3 m.sewEdge m.sewNode m.sewFace m.sewCancel3
@[simp] theorem sewMap_edge [Finite Dd] [Finite Dr] (w : SewDart Dd br) :
    (m.sewMap).edge w = m.sewEdge w := rfl
@[simp] theorem sewMap_node [Finite Dd] [Finite Dr] (w : SewDart Dd br) :
    (m.sewMap).node w = m.sewNode w := rfl
@[simp] theorem sewMap_face [Finite Dd] [Finite Dr] (w : SewDart Dd br) :
    (m.sewMap).face w = m.sewFace w := rfl
theorem sewMap_patch [Finite Dd] [Finite Dr]
    (hbd : Gd.Scycle (fun u v => v = Gd.edge u) bd)
    (hbr : IsCyclicChain (fun u v => v = Gr.node u) br) (hbrn : br.Nodup)
    (hring : br.map m.toDisk = bd.reverse) :
    Patch m.sewMap Gd Gr (sewd (br := br)) m.sewr bd br where
  injd := sewd_injective
  injr := m.sewr_injective
  scycle_d := hbd
  cycle_r := hbr
  nodup_r := hbrn
  ring := by
    have h1 : br.map m.sewr = br.map (fun y => sewd (br := br) (m.toDisk y)) :=
      List.map_congr_left fun y hy => m.sewr_of_mem hy
    rw [h1]
    have h2 : br.map (fun y => sewd (br := br) (m.toDisk y))
        = (br.map m.toDisk).map (sewd (br := br)) := by
      rw [List.map_map]
      rfl
    rw [h2, hring, List.map_reverse]
  range_r := by
    intro w
    match w with
    | Sum.inl x =>
      constructor
      · rintro ⟨y, hy⟩
        refine Or.inr ?_
        by_cases hyb : y ∈ br
        · rw [m.sewr_of_mem hyb] at hy
          have hx : m.toDisk y = x := Sum.inl_injective hy
          exact List.mem_map.mpr ⟨x, hx ▸ m.toDisk_mem y hyb, rfl⟩
        · rw [m.sewr_of_not_mem hyb] at hy
          exact absurd hy (by simp)
      · rintro (hc | hc)
        · exact absurd ⟨x, rfl⟩ hc
        · obtain ⟨z, hz, hzx⟩ := List.mem_map.mp hc
          have hzx' : z = x := Sum.inl_injective hzx
          refine ⟨m.toRest x, ?_⟩
          rw [m.sewr_toRest (hzx' ▸ hz)]
    | Sum.inr u =>
      constructor
      · intro _
        refine Or.inl fun hc => ?_
        obtain ⟨x, hx⟩ := hc
        exact absurd hx (by simp [sewd])
      · intro _
        exact ⟨u.val, m.sewr_of_not_mem u.2⟩
  edge_d := by
    intro xd hxd
    show _ = m.sewEdge (Sum.inl xd)
    show _ = (if h : xd ∈ bd then _ else _)
    rw [dif_neg hxd]
    rfl
  node_d := fun _ => rfl
  edge_r := by
    intro xr
    show _ = m.sewEdge (m.sewr xr)
    by_cases hxr : xr ∈ br
    · rw [m.sewr_of_mem hxr]
      show _ = (if h : m.toDisk xr ∈ bd then _ else _)
      rw [dif_pos (m.toDisk_mem xr hxr), m.toRest_toDisk xr hxr]
    · rw [m.sewr_of_not_mem hxr]
      rfl
  node_r := by
    intro xr hxr
    show _ = m.sewNode (m.sewr xr)
    rw [m.sewr_of_not_mem hxr]
    rfl
end SewMatch
end FourColor
end

-- GridMap
section
namespace FourColor
instance (r : GRect) : Decidable r.Proper := Nat.decLt 0 r.area
instance (m₁ m₂ : Matte) : Decidable (Matte.Adj m₁ m₂) :=
  List.decidableBEx (fun d => gedge d ∈ m₁.ring) m₂.ring
variable {Nr : ℕ}
structure AdjIndex (Nr : ℕ) where
  fst : Fin Nr
  snd : Fin Nr
  lt : fst < snd
namespace AdjIndex
theorem ext' {e f : AdjIndex Nr} (h₁ : e.fst = f.fst) (h₂ : e.snd = f.snd) : e = f := by
  cases e; cases f; cases h₁; cases h₂; rfl
theorem fst_ne_snd (e : AdjIndex Nr) : e.fst ≠ e.snd := ne_of_lt e.lt
def Incident (e : AdjIndex Nr) (i : Fin Nr) : Prop := i = e.fst ∨ i = e.snd
theorem incident_fst (e : AdjIndex Nr) : e.Incident e.fst := Or.inl rfl
theorem incident_snd (e : AdjIndex Nr) : e.Incident e.snd := Or.inr rfl
instance : DecidableEq (AdjIndex Nr) := fun e f =>
  if h : e.fst = f.fst ∧ e.snd = f.snd then isTrue (ext' h.1 h.2)
  else isFalse fun hc => h (by cases hc; exact ⟨rfl, rfl⟩)
def equivSubtype : AdjIndex Nr ≃ {p : Fin Nr × Fin Nr // p.1 < p.2} where
  toFun e := ⟨(e.fst, e.snd), e.lt⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance : Fintype (AdjIndex Nr) := Fintype.ofEquiv _ equivSubtype.symm
end AdjIndex
def CMatte (Nr : ℕ) : Type := Fin Nr → Matte
def AdjBox (Nr : ℕ) : Type := AdjIndex Nr → GRect
def CMProper (cm : CMatte Nr) : Prop :=
  ∀ i j : Fin Nr, (∃ p ∈ (cm i).disk, p ∈ (cm j).disk) → i = j
def ABProper (ab : AdjBox Nr) : Prop :=
  ∀ (e f : AdjIndex Nr) (p : GPoint), p ∈ (ab e).toRegion → p ∈ (ab f).toRegion → e = f
def ABCMProper (ab : AdjBox Nr) (cm : CMatte Nr) (e : AdjIndex Nr) (i : Fin Nr) : Prop :=
  (ab e).Proper →
    (e.Incident i → ∃ p ∈ (cm i).disk, p ∈ (ab e).inset.toRegion) ∧
      ((∃ p ∈ (cm i).disk, p ∈ (ab e).toRegion) → e.Incident i)
def Apart (ab : AdjBox Nr) (cm : CMatte Nr) (e : AdjIndex Nr) : Prop :=
  (ab e).Proper ∧ ¬ Matte.Adj (cm e.fst) (cm e.snd)
instance (ab : AdjBox Nr) (cm : CMatte Nr) : DecidablePred (Apart ab cm) :=
  fun _ => instDecidableAnd
def apartFinset (ab : AdjBox Nr) (cm : CMatte Nr) : Finset (AdjIndex Nr) :=
  Finset.univ.filter (Apart ab cm)
theorem mem_apartFinset {ab : AdjBox Nr} {cm : CMatte Nr} {e : AdjIndex Nr} :
    e ∈ apartFinset ab cm ↔ Apart ab cm e := by
  simp [apartFinset]
def ExtInvariant (ab : AdjBox Nr) (cm : CMatte Nr) : Prop :=
  ∀ (e : AdjIndex Nr) (i : Fin Nr), Apart ab cm e →
    (e.Incident i → CoarseIn (ab e).toRegion (cm i) ∧
        ∃ p ∈ (cm i).disk, p ∈ (ab e).inset.toRegion) ∧
      ((∃ p ∈ (cm i).disk, p ∈ (ab e).toRegion) → e.Incident i)
private theorem extend_aux {ab : AdjBox Nr} (habP : ABProper ab)
    (hcoarseBox : ∀ (e : AdjIndex Nr) (p q : GPoint), halfg p = halfg q →
      p ∈ (ab e).toRegion → q ∈ (ab e).toRegion) :
    ∀ (n : ℕ) (cm : CMatte Nr), (apartFinset ab cm).card ≤ n → CMProper cm →
      ExtInvariant ab cm →
      ∃ xcm : CMatte Nr, CMProper xcm ∧
        ∀ e : AdjIndex Nr, (ab e).Proper → Matte.Adj (xcm e.fst) (xcm e.snd) := by
  intro n
  induction n with
  | zero =>
    intro cm hcard hcmP _
    refine ⟨cm, hcmP, fun e hep => ?_⟩
    by_contra hadj
    have hmem : e ∈ apartFinset ab cm := mem_apartFinset.mpr ⟨hep, hadj⟩
    have := Finset.card_pos.mpr ⟨e, hmem⟩
    omega
  | succ n ih =>
    intro cm hcard hcmP hinv
    by_cases hempty : ∀ e : AdjIndex Nr, ¬ Apart ab cm e
    · exact ⟨cm, hcmP, fun e hep => by
        by_contra hadj; exact hempty e ⟨hep, hadj⟩⟩
    push Not at hempty
    obtain ⟨e, he⟩ := hempty
    have hij : e.fst ≠ e.snd := e.fst_ne_snd
    obtain ⟨-, p₁, hp₁d, hp₁i⟩ := (hinv e e.fst he).1 e.incident_fst
    obtain ⟨hcoarse₂, p₂, hp₂d, hp₂i⟩ := (hinv e e.snd he).1 e.incident_snd
    obtain ⟨cm2, hsub2, hcm2, hadj2⟩ :=
      extend_madj (m := cm e.snd) (m1 := cm e.fst) (r := ab e) hcoarse₂
        ⟨p₂, hp₂d, GRect.mem_of_mem_inset hp₂i⟩ ⟨p₁, hp₁d, hp₁i⟩
        (fun q hq hq1 => hij (hcmP _ _ ⟨q, hq1, hq⟩))
    obtain ⟨xcm, hxj, hxi⟩ :
        ∃ xcm : CMatte Nr, xcm e.snd = cm2 ∧ ∀ i, i ≠ e.snd → xcm i = cm i :=
      ⟨fun i => if i = e.snd then cm2 else cm i, by simp, fun i hi => by simp [hi]⟩
    have hnot2 : ∀ i, i ≠ e.snd → ∀ q ∈ cm2.disk, q ∉ (cm i).disk := by
      intro i hi q hq hqi
      obtain ⟨hor, hnot₁⟩ := hcm2 q hq
      by_cases hie : i = e.fst
      · exact hnot₁ (hie ▸ hqi)
      · rcases hor with hab | hj
        · rcases (hinv e i he).2 ⟨q, hqi, hab⟩ with h | h
          · exact hie h
          · exact hi h
        · exact hi (hcmP i e.snd ⟨q, hqi, hj⟩)
    have hxP : CMProper xcm := by
      rintro i j ⟨p, hpi, hpj⟩
      by_cases hi : i = e.snd
      · by_cases hj : j = e.snd
        · rw [hi, hj]
        · rw [hi, hxj] at hpi
          rw [hxi j hj] at hpj
          exact absurd hpj (hnot2 j hj p hpi)
      · by_cases hj : j = e.snd
        · rw [hj, hxj] at hpj
          rw [hxi i hi] at hpi
          exact absurd hpi (hnot2 i hi p hpj)
        · rw [hxi i hi] at hpi
          rw [hxi j hj] at hpj
          exact hcmP i j ⟨p, hpi, hpj⟩
    have hadjcm2 : ∀ i, i ≠ e.snd → Matte.Adj (cm i) (cm e.snd) → Matte.Adj (cm i) cm2 := by
      rintro i hi ⟨d, hd, hed⟩
      have hd' := ((cm e.snd).mem_ring d).mp hd
      have hed' := ((cm i).mem_ring _).mp hed
      simp only [gborder, Set.mem_ofPred_eq] at hd' hed'
      exact ⟨d, (cm2.mem_ring d).mpr
        ⟨hsub2 _ hd'.1, fun hc => hnot2 i hi _ hc hed'.1⟩, hed⟩
    have hsubapart : ∀ f : AdjIndex Nr, Apart ab xcm f → Apart ab cm f := by
      rintro f ⟨hfp, hfadj⟩
      refine ⟨hfp, fun hc => hfadj ?_⟩
      by_cases h₁ : f.fst = e.snd
      · have h₂ : f.snd ≠ e.snd := fun hc' => f.fst_ne_snd (h₁.trans hc'.symm)
        rw [h₁, hxj, hxi _ h₂]
        rw [h₁] at hc
        exact Matte.adj_symm (hadjcm2 f.snd h₂ (Matte.adj_symm hc))
      · by_cases h₂ : f.snd = e.snd
        · rw [hxi _ h₁, h₂, hxj]
          exact hadjcm2 f.fst h₁ (h₂ ▸ hc)
        · rw [hxi _ h₁, hxi _ h₂]; exact hc
    have henot : ¬ Apart ab xcm e := by
      rintro ⟨-, hn⟩
      exact hn (by rw [hxi _ hij, hxj]; exact hadj2)
    have hcard' : (apartFinset ab xcm).card ≤ n := by
      have hsub : apartFinset ab xcm ⊆ apartFinset ab cm := fun f hf =>
        mem_apartFinset.mpr (hsubapart f (mem_apartFinset.mp hf))
      have hmem : e ∈ apartFinset ab cm := mem_apartFinset.mpr he
      have hlt : (apartFinset ab xcm).card < (apartFinset ab cm).card :=
        Finset.card_lt_card ⟨hsub, fun hc => henot (mem_apartFinset.mp (hc hmem))⟩
      omega
    refine ih xcm hcard' hxP ?_
    intro f i hf
    have hfcm : Apart ab cm f := hsubapart f hf
    have hfe : f ≠ e := by rintro rfl; exact henot hf
    have hbf : ∀ q, q ∈ (ab e).toRegion → q ∉ (ab f).toRegion := fun q hqe hqf =>
      hfe (habP e f q hqe hqf).symm
    by_cases hi : i = e.snd
    · rw [hi, hxj]
      obtain ⟨hA, hB⟩ := hinv f e.snd hfcm
      refine ⟨fun hinc => ?_, ?_⟩
      · obtain ⟨hcoarse, p, hpd, hpi⟩ := hA hinc
        refine ⟨fun p hp q hq => ?_, p, hsub2 p hpd, hpi⟩
        have hqf : q ∈ (ab f).toRegion := hcoarseBox f p q hq.symm hp
        constructor
        · intro hqd
          rcases (hcm2 q hqd).1 with hae | hjd
          · exact absurd hqf (hbf q hae)
          · exact hsub2 p ((hcoarse p hp q hq).mp hjd)
        · intro hpd'
          rcases (hcm2 p hpd').1 with hae | hjd
          · exact absurd hp (hbf p hae)
          · exact hsub2 q ((hcoarse p hp q hq).mpr hjd)
      · rintro ⟨p, hpd, hpf⟩
        rcases (hcm2 p hpd).1 with hae | hjd
        · exact absurd hpf (hbf p hae)
        · exact hB ⟨p, hjd, hpf⟩
    · rw [hxi i hi]
      exact hinv f i hfcm
theorem cm_extend_adj {ab0 : AdjBox Nr} {cm0 : CMatte Nr} (hab0 : ABProper ab0)
    (hcm0 : CMProper cm0) (habcm0 : ∀ e i, ABCMProper ab0 cm0 e i) :
    ∃ cm : CMatte Nr, CMProper cm ∧
      ∀ e : AdjIndex Nr, (ab0 e).Proper → Matte.Adj (cm e.fst) (cm e.snd) := by
  set ab : AdjBox Nr := fun e => refineRect (ab0 e) with hab
  set cm1 : CMatte Nr := fun i => refineMatte (cm0 i) with hcm1
  have habP : ABProper ab := by
    intro e f p hpe hpf
    exact hab0 e f (halfg p) ((mem_refineRect _ _).mp hpe) ((mem_refineRect _ _).mp hpf)
  have hcoarseBox : ∀ (e : AdjIndex Nr) (p q : GPoint), halfg p = halfg q →
      p ∈ (ab e).toRegion → q ∈ (ab e).toRegion := by
    intro e p q hpq hp
    rw [hab, mem_refineRect] at hp ⊢
    rwa [← hpq]
  have hcm1P : CMProper cm1 := by
    rintro i j ⟨p, hpi, hpj⟩
    exact hcm0 i j ⟨halfg p, mem_refineMatte.mp hpi, mem_refineMatte.mp hpj⟩
  have hinv : ExtInvariant ab cm1 := by
    intro e i hape
    have hprop : (ab0 e).Proper := (proper_refineRect (ab0 e)).mp hape.1
    obtain ⟨hA, hB⟩ := habcm0 e i hprop
    refine ⟨fun hinc => ⟨refineMatte_coarseIn _ _, ?_⟩, ?_⟩
    · obtain ⟨p, hpd, hpi⟩ := hA hinc
      refine ⟨p + p, by rw [hcm1, mem_refineMatte, halfg_double]; exact hpd, ?_⟩
      have h1 : p + p ∈ (refineRect (ab0 e).inset).toRegion := by
        rw [mem_refineRect, halfg_double]; exact hpi
      rw [refine_inset] at h1
      exact GRect.mem_of_mem_inset h1
    · rintro ⟨p, hpd, hpr⟩
      exact hB ⟨halfg p, mem_refineMatte.mp hpd, (mem_refineRect _ _).mp hpr⟩
  obtain ⟨cm, hcmP, hadj⟩ := extend_aux habP hcoarseBox _ cm1 le_rfl hcm1P hinv
  exact ⟨cm, hcmP, fun e hep => hadj e ((proper_refineRect (ab0 e)).mpr hep)⟩
def cmPixels (cm : CMatte Nr) : Finset GPoint :=
  (Finset.univ : Finset (Fin Nr)).biUnion fun i => (cm i).disk
theorem mem_cmPixels {cm : CMatte Nr} {p : GPoint} :
    p ∈ cmPixels cm ↔ ∃ i, p ∈ (cm i).disk := by
  simp [cmPixels]
noncomputable def cmBBox (cm : CMatte Nr) : GRect :=
  (cmPixels cm).toList.foldr extendGRect ⟨0, 1, 0, 1⟩
private theorem subset_foldr_extendGRect (l : List GPoint) (r : GRect) :
    r.toRegion ⊆ (l.foldr extendGRect r).toRegion := by
  induction l with
  | nil => exact fun _ h => h
  | cons q l ih => exact fun p hp => subset_extendGRect q _ (ih hp)
private theorem mem_foldr_extendGRect {l : List GPoint} {p : GPoint} (hp : p ∈ l)
    (r : GRect) : p ∈ (l.foldr extendGRect r).toRegion := by
  induction l with
  | nil => exact absurd hp (List.not_mem_nil)
  | cons q l ih =>
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact mem_extendGRect_self p _
    · exact subset_extendGRect q _ (ih hp')
theorem sub_cmBBox (cm : CMatte Nr) (i : Fin Nr) {p : GPoint} (hp : p ∈ (cm i).disk) :
    p ∈ (cmBBox cm).toRegion :=
  mem_foldr_extendGRect (Finset.mem_toList.mpr (mem_cmPixels.mpr ⟨i, hp⟩)) _
theorem cmBBox_proper (cm : CMatte Nr) : (cmBBox cm).Proper := by
  rw [GRect.proper_iff_nonempty]
  refine ⟨(0, 0), subset_foldr_extendGRect _ ⟨0, 1, 0, 1⟩ ?_⟩
  exact ⟨le_rfl, by norm_num, le_rfl, by norm_num⟩
variable {bb : GRect}
def gmgrid (bb : GRect) : Finset GPoint :=
  (refineRect bb).toFinset ∪ (refineRect bb).toFinset.image gedge
theorem mem_gmgrid {d : GPoint} :
    d ∈ gmgrid bb ↔ halfg d ∈ bb.toRegion ∨ halfg (gedge d) ∈ bb.toRegion := by
  simp only [gmgrid, Finset.mem_union, Finset.mem_image, GRect.mem_toFinset, mem_refineRect]
  constructor
  · rintro (h | ⟨c, hc, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (by rwa [gedge2])
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨gedge d, h, gedge2 d⟩
theorem gedge_mem_gmgrid {d : GPoint} : gedge d ∈ gmgrid bb ↔ d ∈ gmgrid bb := by
  rw [mem_gmgrid, mem_gmgrid, gedge2, or_comm]
abbrev GmDart (bb : GRect) : Type := {d : GPoint // d ∈ gmgrid bb}
def gmedge (u : GmDart bb) : GmDart bb := ⟨gedge u.1, gedge_mem_gmgrid.mpr u.2⟩
@[simp] theorem gmedge_val (u : GmDart bb) : (gmedge u).1 = gedge u.1 := rfl
def gmface (u : GmDart bb) : GmDart bb :=
  if h₃ : gnode (gnode (gnode u.1)) ∈ gmgrid bb then ⟨gnode (gnode (gnode u.1)), h₃⟩
  else if h₂ : gnode (gnode u.1) ∈ gmgrid bb then ⟨gnode (gnode u.1), h₂⟩
  else if h₁ : gnode u.1 ∈ gmgrid bb then ⟨gnode u.1, h₁⟩
  else u
def gmnode (u : GmDart bb) : GmDart bb :=
  if h₁ : gedge (gnode u.1) ∈ gmgrid bb then ⟨gedge (gnode u.1), h₁⟩
  else if h₂ : gedge (gnode (gnode u.1)) ∈ gmgrid bb then ⟨gedge (gnode (gnode u.1)), h₂⟩
  else if h₃ : gedge (gnode (gnode (gnode u.1))) ∈ gmgrid bb then
    ⟨gedge (gnode (gnode (gnode u.1))), h₃⟩
  else u
theorem gmface_val (u : GmDart bb) :
    (gmface u).1 =
      if gnode (gnode (gnode u.1)) ∈ gmgrid bb then gnode (gnode (gnode u.1))
      else if gnode (gnode u.1) ∈ gmgrid bb then gnode (gnode u.1)
      else if gnode u.1 ∈ gmgrid bb then gnode u.1 else u.1 := by
  simp only [gmface]
  split_ifs <;> rfl
theorem gmnode_val (u : GmDart bb) :
    (gmnode u).1 =
      if gedge (gnode u.1) ∈ gmgrid bb then gedge (gnode u.1)
      else if gedge (gnode (gnode u.1)) ∈ gmgrid bb then gedge (gnode (gnode u.1))
      else if gedge (gnode (gnode (gnode u.1))) ∈ gmgrid bb then
        gedge (gnode (gnode (gnode u.1)))
      else u.1 := by
  simp only [gmnode]
  split_ifs <;> rfl
theorem halfg_gedge_gnode (d : GPoint) : halfg (gedge (gnode d)) = halfg d := by
  rw [← halfg_gface, gface_gedge_gnode]
theorem gmedgeK (u : GmDart bb) : gmnode (gmface (gmedge u)) = u := by
  refine Subtype.ext ?_
  have hd : u.1 ∈ gmgrid bb := u.2
  have e3 : gnode (gnode (gnode (gedge u.1))) = gface u.1 := by
    rw [← gnode_gface u.1, gnode4]
  have e4 : gnode (gface u.1) = gedge u.1 := gnode_gface u.1
  by_cases h₃ : gface u.1 ∈ gmgrid bb
  · have hw : (gmface (gmedge u)).1 = gface u.1 := by
      rw [gmface_val, gmedge_val, e3, if_pos h₃]
    rw [gmnode_val, hw, e4, gedge2 u.1, if_pos hd]
  ·
    have hbb : halfg (gedge u.1) ∈ bb.toRegion := by
      rcases mem_gmgrid.mp hd with h | h
      · exact absurd (mem_gmgrid.mpr (Or.inl (by rwa [halfg_gface]))) h₃
      · exact h
    have hc₃ : gedge (gface u.1) ∉ gmgrid bb := fun h => h₃ (gedge_mem_gmgrid.mp h)
    by_cases h₂ : gnode (gnode (gedge u.1)) ∈ gmgrid bb
    · have hw : (gmface (gmedge u)).1 = gnode (gnode (gedge u.1)) := by
        rw [gmface_val, gmedge_val, e3, if_neg h₃, if_pos h₂]
      rw [gmnode_val, hw, e3, e4, gedge2 u.1, if_neg hc₃, if_pos hd]
    ·
      have h₁ : gnode (gedge u.1) ∈ gmgrid bb := by
        refine mem_gmgrid.mpr (Or.inr ?_)
        rw [halfg_gedge_gnode]
        exact hbb
      have hw : (gmface (gmedge u)).1 = gnode (gedge u.1) := by
        rw [gmface_val, gmedge_val, e3, if_neg h₃, if_neg h₂, if_pos h₁]
      have hc₂ : gedge (gnode (gnode (gedge u.1))) ∉ gmgrid bb := fun h =>
        h₂ (gedge_mem_gmgrid.mp h)
      rw [gmnode_val, hw, e3, e4, gedge2 u.1, if_neg hc₂, if_neg hc₃, if_pos hd]
noncomputable def gmdartMap (bb : GRect) : Hypermap (GmDart bb) :=
  Hypermap.ofCancel3 gmedge gmnode gmface gmedgeK
@[simp] theorem gmdartMap_edge (u : GmDart bb) : (gmdartMap bb).edge u = gmedge u := rfl
@[simp] theorem gmdartMap_node (u : GmDart bb) : (gmdartMap bb).node u = gmnode u := rfl
@[simp] theorem gmdartMap_face (u : GmDart bb) : (gmdartMap bb).face u = gmface u := rfl
theorem plain_gmdartMap (bb : GRect) : (gmdartMap bb).Plain where
  edge_edge u := Subtype.ext (gedge2 u.1)
  edge_ne u h := halfg_gedge_ne u.1 (congrArg halfg (congrArg Subtype.val h))
def GmInner (bb : GRect) (u : GmDart bb) : Prop := halfg u.1 ∈ bb.toRegion
theorem gmInner_or_gmInner_gmedge (u : GmDart bb) :
    GmInner bb u ∨ GmInner bb (gmedge u) := mem_gmgrid.mp u.2
theorem gmnode_val_of_inner {u : GmDart bb} (h : GmInner bb u) :
    (gmnode u).1 = gedge (gnode u.1) := by
  rw [gmnode_val, if_pos (mem_gmgrid.mpr (Or.inl (by rwa [halfg_gedge_gnode])))]
theorem gmInner_gmnode {u : GmDart bb} (h : GmInner bb u) : GmInner bb (gmnode u) := by
  simpa [GmInner, gmnode_val_of_inner h, halfg_gedge_gnode] using h
private def oddgs : Finset GPoint := {(0, 0), (1, 0), (1, 1), (0, 1)}
private theorem mem_oddgs {c : GPoint} : c ∈ oddgs ↔ IsOddg c := by
  obtain ⟨x, y⟩ := c
  change _ ↔ (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1)
  simp only [oddgs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega
private theorem isOddg_cases {c : GPoint} (hc : IsOddg c) :
    c = (0, 0) ∨ c = (1, 0) ∨ c = (1, 1) ∨ c = (0, 1) := by
  have h := mem_oddgs.mpr hc
  simpa only [oddgs, Finset.mem_insert, Finset.mem_singleton] using h
private def gdir (c : GPoint) : GPoint :=
  if c = (0, 0) then (0, -1) else if c = (1, 0) then (1, 0)
  else if c = (1, 1) then (0, 1) else (-1, 0)
private theorem halfg_gedge_gdir (d : GPoint) :
    halfg (gedge d) = halfg d + gdir (oddg d) := by
  rw [halfg_gedge]
  rcases isOddg_cases (oddgP d) with h | h | h | h <;> rw [h] <;>
    norm_num [gdir, arcg, ccw, Prod.ext_iff] <;> omega
private def gmSide (bb : GRect) (c : GPoint) : GRect :=
  if c = (0, 0) then ⟨bb.xmin, bb.xmax, bb.ymin, bb.ymin + 1⟩
  else if c = (1, 0) then ⟨bb.xmax - 1, bb.xmax, bb.ymin, bb.ymax⟩
  else if c = (1, 1) then ⟨bb.xmin, bb.xmax, bb.ymax - 1, bb.ymax⟩
  else ⟨bb.xmin, bb.xmin + 1, bb.ymin, bb.ymax⟩
private theorem mem_gmSide (hbb : bb.Proper) {c : GPoint} (hc : c ∈ oddgs) (p : GPoint) :
    p ∈ (gmSide bb c).toRegion ↔ p ∈ bb.toRegion ∧ p + gdir c ∉ bb.toRegion := by
  obtain ⟨hx, hy⟩ := (GRect.proper_iff bb).mp hbb
  rcases isOddg_cases (mem_oddgs.mp hc) with rfl | rfl | rfl | rfl <;>
    norm_num [gmSide, gdir, GRect.mem_toRegion, Prod.ext_iff] <;> omega
private def gmFrameIn (bb : GRect) : Finset GPoint :=
  (refineRect bb).toFinset.filter fun d => halfg (gedge d) ∉ bb.toFinset
private theorem mem_gmFrameIn {d : GPoint} :
    d ∈ gmFrameIn bb ↔ halfg d ∈ bb.toRegion ∧ halfg (gedge d) ∉ bb.toRegion := by
  rw [gmFrameIn, Finset.mem_filter, GRect.mem_toFinset, mem_refineRect, GRect.mem_toFinset]
private theorem gmFrameIn_eq (hbb : bb.Proper) :
    gmFrameIn bb = oddgs.biUnion fun c => (gmSide bb c).toFinset.image fun p => p + p + c := by
  ext d
  simp only [Finset.mem_biUnion, Finset.mem_image, GRect.mem_toFinset, mem_gmFrameIn]
  constructor
  · rintro ⟨h1, h2⟩
    have hd : oddg d ∈ oddgs := mem_oddgs.mpr (oddgP d)
    refine ⟨oddg d, hd, halfg d, ?_, halfgK d⟩
    rw [mem_gmSide hbb hd]
    exact ⟨h1, by rw [← halfg_gedge_gdir]; exact h2⟩
  · rintro ⟨c, hc, p, hp, rfl⟩
    have hc' : IsOddg c := mem_oddgs.mp hc
    rw [mem_gmSide hbb hc] at hp
    rw [halfg_eq hc']
    refine ⟨hp.1, ?_⟩
    rw [halfg_gedge_gdir, halfg_eq hc', oddg_eq hc']
    exact hp.2
private theorem double_add_injective (c : GPoint) :
    Function.Injective fun p : GPoint => p + p + c := by
  intro p q h
  have h' : p + p = q + q := by
    simpa using congrArg (fun z : GPoint => z - c) h
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at h' ⊢
  omega
private theorem card_gmFrameIn (hbb : bb.Proper) :
    (gmFrameIn bb).card = 2 * (bb.width + bb.height) := by
  obtain ⟨hx, hy⟩ := (GRect.proper_iff bb).mp hbb
  rw [gmFrameIn_eq hbb, Finset.card_biUnion]
  · have hcard : ∀ c ∈ oddgs,
        ((gmSide bb c).toFinset.image fun p => p + p + c).card = (gmSide bb c).area := by
      intro c _
      rw [Finset.card_image_of_injective _ (double_add_injective c), GRect.card_toFinset]
    rw [Finset.sum_congr rfl hcard]
    simp only [oddgs]
    rw [Finset.sum_insert (by norm_num [Prod.ext_iff]),
      Finset.sum_insert (by norm_num [Prod.ext_iff]),
      Finset.sum_insert (by norm_num [Prod.ext_iff]), Finset.sum_singleton]
    norm_num [gmSide, GRect.area, GRect.width, GRect.height, zwidth, Prod.ext_iff]
    omega
  · intro c hc c' hc' hne
    refine Finset.disjoint_left.mpr ?_
    rintro d hd hd'
    simp only [Finset.mem_image] at hd hd'
    obtain ⟨p, -, rfl⟩ := hd
    obtain ⟨q, -, hq⟩ := hd'
    have h1 : oddg (p + p + c) = c := oddg_eq (mem_oddgs.mp hc)
    have h2 : oddg (q + q + c') = c' := oddg_eq (mem_oddgs.mp hc')
    exact hne (by rw [← h1, ← hq, h2])
theorem card_gmdart (hbb : bb.Proper) :
    Nat.card (GmDart bb) = 2 * (2 * (bb.width * bb.height) + bb.width + bb.height) := by
  have hcard : Nat.card (GmDart bb) = (gmgrid bb).card := by
    simp [GmDart, Nat.card_eq_fintype_card]
  have hginj : Function.Injective gedge := Function.LeftInverse.injective gedge2
  have hsplit : gmgrid bb =
      (refineRect bb).toFinset ∪ ((gmFrameIn bb).image gedge) := by
    ext d
    simp only [gmgrid, Finset.mem_union, Finset.mem_image, GRect.mem_toFinset,
      mem_refineRect, mem_gmFrameIn]
    constructor
    · rintro (h | ⟨e, he, rfl⟩)
      · exact Or.inl h
      · by_cases hd : halfg (gedge e) ∈ bb.toRegion
        · exact Or.inl hd
        · exact Or.inr ⟨e, ⟨he, hd⟩, rfl⟩
    · rintro (h | ⟨e, ⟨he, -⟩, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, he, rfl⟩
  have hdisj : Disjoint (refineRect bb).toFinset ((gmFrameIn bb).image gedge) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hd hd'
    simp only [Finset.mem_image, mem_gmFrameIn] at hd'
    obtain ⟨e, ⟨-, he⟩, rfl⟩ := hd'
    exact he ((GRect.mem_toFinset _ _).mp hd |> (mem_refineRect bb _).mp)
  rw [hcard, hsplit, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hginj, card_gmFrameIn hbb, GRect.card_toFinset,
    area_refineRect, GRect.area]
  ring
theorem end0g_gnode (d : GPoint) : end0g (gnode d) = end0g d := by
  have h3 : end0g (gnode d) = halfg (gnode d) + oddg (gnode d) := rfl
  have h4 : end0g d = halfg d + oddg d := rfl
  have h5 : arcg (oddg d) = ccw (oddg d) - oddg d := rfl
  rw [h3, h4, halfg_gnode, oddg_gnode, h5]
  abel
private theorem end0g_gnode_iter (k : ℕ) (d : GPoint) : end0g (gnode^[k] d) = end0g d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', end0g_gnode, ih]
private theorem oddg_gnode_iter (k : ℕ) (d : GPoint) :
    oddg (gnode^[k] d) = ccw^[k] (oddg d) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', oddg_gnode, ih, Function.iterate_succ_apply']
theorem exists_iter_gnode {d₁ d₂ : GPoint} (h : end0g d₁ = end0g d₂) :
    ∃ i < 4, gnode^[i] d₁ = d₂ := by
  obtain ⟨i, hi, hci⟩ := exists_iter_ccw (oddgP d₁) (oddgP d₂)
  refine ⟨i, hi, ?_⟩
  have h2 : oddg (gnode^[i] d₁) = oddg d₂ := by rw [oddg_gnode_iter, hci]
  have h1 : end0g (gnode^[i] d₁) = end0g d₂ := by rw [end0g_gnode_iter]; exact h
  have hh : halfg (gnode^[i] d₁) = halfg d₂ := by
    simp only [end0g, h2] at h1
    exact add_right_cancel h1
  have hkey : gnode^[i] d₁ = halfg d₂ + halfg d₂ + oddg d₂ := by
    rw [← hh, ← h2]; exact (halfgK _).symm
  rw [hkey, halfgK]
theorem end0g_gmface (u : GmDart bb) : end0g (gmface u).1 = end0g u.1 := by
  rw [gmface_val]
  split_ifs <;> simp only [end0g_gnode]
private theorem gmface_of_min {u w : GmDart bb} {m : ℕ}
    (hm1 : 1 ≤ m) (hm3 : m ≤ 3) (hw : w.1 = gnode^[m] u.1)
    (hmin : ∀ j, 1 ≤ j → j < m → gnode^[j] u.1 ∉ gmgrid bb) :
    gmface w = u := by
  refine Subtype.ext ?_
  rw [gmface_val, hw]
  have hm : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm with rfl | rfl | rfl
  · simp only [Function.iterate_one, gnode4]
    exact if_pos u.2
  · have h1 : gnode u.1 ∉ gmgrid bb := by
      simpa only [Function.iterate_one] using hmin 1 le_rfl (by omega)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, gnode4]
    rw [if_neg h1, if_pos u.2]
  · have h1 : gnode u.1 ∉ gmgrid bb := by
      simpa only [Function.iterate_one] using hmin 1 le_rfl (by omega)
    have h2 : gnode (gnode u.1) ∉ gmgrid bb := by
      simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using
        hmin 2 (by omega) (by omega)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, gnode4]
    rw [if_neg h2, if_neg h1, if_pos u.2]
private theorem cface_iter_gnode : ∀ k : ℕ, k < 4 →
    ∀ (u : GmDart bb) (h : gnode^[k] u.1 ∈ gmgrid bb),
      (gmdartMap bb).CFace u ⟨gnode^[k] u.1, h⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk4 u h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [show (⟨gnode^[0] u.1, h⟩ : GmDart bb) = u from Subtype.ext rfl]
    · classical
      obtain ⟨m, hm1, hmk, hmem, hmin⟩ :
          ∃ m, 1 ≤ m ∧ m ≤ k ∧ gnode^[m] u.1 ∈ gmgrid bb ∧
            ∀ j, 1 ≤ j → j < m → gnode^[j] u.1 ∉ gmgrid bb := by
        have hP : ∃ n : ℕ, gnode^[n + 1] u.1 ∈ gmgrid bb :=
          ⟨k - 1, by rwa [Nat.sub_add_cancel hk]⟩
        refine ⟨Nat.find hP + 1, by omega, ?_, Nat.find_spec hP, ?_⟩
        · have h2 : Nat.find hP ≤ k - 1 := Nat.find_le (by rwa [Nat.sub_add_cancel hk])
          omega
        · intro j hj1 hjm
          have h3 := Nat.find_min hP (m := j - 1) (by omega)
          rwa [Nat.sub_add_cancel hj1] at h3
      have hstep : gmface (⟨gnode^[m] u.1, hmem⟩ : GmDart bb) = u :=
        gmface_of_min hm1 (by omega) rfl hmin
      have hcf : (gmdartMap bb).CFace u ⟨gnode^[m] u.1, hmem⟩ := by
        have h0 := (gmdartMap bb).cface_face (⟨gnode^[m] u.1, hmem⟩ : GmDart bb)
        rw [(gmdartMap_face (⟨gnode^[m] u.1, hmem⟩ : GmDart bb)).trans hstep] at h0
        exact h0.symm
      rcases eq_or_lt_of_le hmk with heq | hlt
      · subst heq; exact hcf
      · have hrest : gnode^[k - m] (gnode^[m] u.1) = gnode^[k] u.1 := by
          rw [← Function.iterate_add_apply]
          congr 1
          omega
        have h' : gnode^[k - m] ((⟨gnode^[m] u.1, hmem⟩ : GmDart bb) : GPoint) ∈ gmgrid bb := by
          change gnode^[k - m] (gnode^[m] u.1) ∈ gmgrid bb
          rw [hrest]; exact h
        have hih := ih (k - m) (by omega) (by omega) ⟨gnode^[m] u.1, hmem⟩ h'
        rw [show (⟨gnode^[k - m] ((⟨gnode^[m] u.1, hmem⟩ : GmDart bb) : GPoint), h'⟩ : GmDart bb)
          = ⟨gnode^[k] u.1, h⟩ from Subtype.ext hrest] at hih
        exact hcf.trans hih
open Equiv Equiv.Perm in
private theorem congr_of_sameCycle' {D : Type*} {α : Sort*} {f : Perm D} {F : D → α}
    (hF : ∀ z, F (f z) = F z) {x y : D} (h : f.SameCycle x y) : F x = F y := by
  obtain ⟨i, rfl⟩ := h
  have hinv : ∀ z : D, F (f⁻¹ z) = F z := by
    intro z
    simpa using (hF (f⁻¹ z)).symm
  induction i using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show ((n : ℤ) + 1) = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, hF]
    exact ih
  | pred n ih =>
    rw [show (-(n : ℤ) - 1) = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, hinv]
    exact ih
theorem cface_end0g (u v : GmDart bb) :
    (gmdartMap bb).CFace u v ↔ end0g u.1 = end0g v.1 := by
  constructor
  · intro hcf
    refine congr_of_sameCycle' (F := fun w : GmDart bb => end0g w.1) (fun w => ?_) hcf
    rw [gmdartMap_face]
    exact end0g_gmface w
  · intro h
    obtain ⟨i, hi, hiv⟩ := exists_iter_gnode h
    have hmem : gnode^[i] u.1 ∈ gmgrid bb := by rw [hiv]; exact v.2
    have hcf := cface_iter_gnode i hi u hmem
    rwa [show (⟨gnode^[i] u.1, hmem⟩ : GmDart bb) = v from Subtype.ext hiv] at hcf
private theorem gdir_00 : gdir (0, 0) = (0, -1) := by simp [gdir]
private theorem gdir_10 : gdir (1, 0) = (1, 0) := by norm_num [gdir]
private theorem gdir_11 : gdir (1, 1) = (0, 1) := by norm_num [gdir]
private theorem gdir_01 : gdir (0, 1) = (-1, 0) := by norm_num [gdir]
open Equiv Equiv.Perm in
private theorem cycleCount_eq_card_range {D α : Type*} [Finite D] {f : Perm D} {g : D → α}
    (h : ∀ x y, f.SameCycle x y ↔ g x = g y) :
    cycleCount f = Nat.card (Set.range g) := by
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun x : D => (⟨g x, x, rfl⟩ : Set.range g))
      fun a b hab => Subtype.ext ((h a b).mp hab)) ⟨?_, ?_⟩)
  · intro q₁ q₂ hq
    revert hq
    refine Quotient.inductionOn₂ q₁ q₂ fun a b hab => ?_
    exact Quotient.sound ((h a b).mpr (congrArg Subtype.val hab))
  · rintro ⟨y, x, rfl⟩
    exact ⟨Quotient.mk _ x, rfl⟩
private theorem card_toRegion (r : GRect) : Nat.card r.toRegion = r.area := by
  have h : Nat.card r.toRegion = Nat.card {p : GPoint // p ∈ r.toFinset} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun p => (GRect.mem_toFinset r p).symm)
  rw [h, Nat.card_eq_fintype_card, Fintype.card_coe, GRect.card_toFinset]
private def gmFrame (bb : GRect) : GRect := ⟨bb.xmin, bb.xmax + 1, bb.ymin, bb.ymax + 1⟩
private theorem range_end0g (hbb : bb.Proper) :
    Set.range (fun u : GmDart bb => end0g u.1) = (gmFrame bb).toRegion := by
  obtain ⟨hx, hy⟩ := (GRect.proper_iff bb).mp hbb
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    rcases mem_gmgrid.mp u.2 with hin | hout
    · rcases isOddg_cases (oddgP u.1) with hc | hc | hc | hc <;>
      · simp only [end0g, hc, gmFrame, GRect.mem_toRegion, Prod.fst_add, Prod.snd_add] at hin ⊢
        omega
    · rw [halfg_gedge_gdir] at hout
      rcases isOddg_cases (oddgP u.1) with hc | hc | hc | hc <;>
      · rw [hc] at hout
        simp only [gdir_00, gdir_10, gdir_11, gdir_01, GRect.mem_toRegion, Prod.fst_add,
          Prod.snd_add] at hout
        simp only [end0g, hc, gmFrame, GRect.mem_toRegion, Prod.fst_add, Prod.snd_add]
        omega
  · intro hp
    classical
    set c : GPoint := (if p.1 = bb.xmax then 1 else 0, if p.2 = bb.ymax then 1 else 0) with hc
    have hcodd : IsOddg c := by
      constructor
      · rw [hc]; dsimp only; split <;> simp
      · rw [hc]; dsimp only; split <;> simp
    have hq : p - c ∈ bb.toRegion := by
      simp only [hc, gmFrame, GRect.mem_toRegion, Prod.fst_sub, Prod.snd_sub] at hp ⊢
      split_ifs at * <;> omega
    have hd : (p - c) + (p - c) + c ∈ gmgrid bb :=
      mem_gmgrid.mpr (Or.inl (by rw [halfg_eq hcodd]; exact hq))
    refine ⟨⟨_, hd⟩, ?_⟩
    change end0g ((p - c) + (p - c) + c) = p
    rw [end0g, halfg_eq hcodd, oddg_eq hcodd, sub_add_cancel]
theorem fcard_gmface (hbb : bb.Proper) :
    cycleCount (gmdartMap bb).face = (bb.width + 1) * (bb.height + 1) := by
  obtain ⟨hx, hy⟩ := (GRect.proper_iff bb).mp hbb
  rw [cycleCount_eq_card_range (f := (gmdartMap bb).face)
    (g := fun u : GmDart bb => end0g u.1) (fun u v => cface_end0g u v),
    range_end0g hbb, card_toRegion]
  have e1 : (gmFrame bb).width = bb.width + 1 := by
    simp only [gmFrame, GRect.width, zwidth]; omega
  have e2 : (gmFrame bb).height = bb.height + 1 := by
    simp only [gmFrame, GRect.height, zwidth]; omega
  rw [GRect.area, e1, e2]
private theorem gmnode_injective : Function.Injective (gmnode : GmDart bb → GmDart bb) :=
  fun _ _ hab => (gmdartMap bb).node.injective (by rw [gmdartMap_node, gmdartMap_node]; exact hab)
private theorem gmInner_gmnode_iff (u : GmDart bb) : GmInner bb (gmnode u) ↔ GmInner bb u := by
  classical
  refine ⟨fun h => ?_, gmInner_gmnode⟩
  set I : Finset (GmDart bb) := Finset.univ.filter (GmInner bb) with hI
  have hmaps : I.image gmnode ⊆ I := by
    intro v hv
    simp only [hI, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨w, hw, rfl⟩ := hv
    exact gmInner_gmnode hw
  have hcard : (I.image gmnode).card = I.card :=
    Finset.card_image_of_injective _ gmnode_injective
  have heq : I.image gmnode = I := Finset.eq_of_subset_of_card_le hmaps (le_of_eq hcard.symm)
  have hmemI : gmnode u ∈ I := by
    simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h
  rw [← heq, Finset.mem_image] at hmemI
  obtain ⟨w, hw, hwu⟩ := hmemI
  simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  rwa [gmnode_injective hwu] at hw
private noncomputable def gmnodeInner (bb : GRect) :
    Equiv.Perm {u : GmDart bb // GmInner bb u} :=
  ((gmdartMap bb).node).subtypePerm fun u => by
    simpa only [gmdartMap_node] using gmInner_gmnode_iff u
@[simp] private theorem gmnodeInner_val (u : {u : GmDart bb // GmInner bb u}) :
    ((gmnodeInner bb u : {u : GmDart bb // GmInner bb u}) : GmDart bb)
      = (gmdartMap bb).node (u : GmDart bb) := rfl
private theorem gmInner_cnode {u v : GmDart bb} (hu : GmInner bb u)
    (h : (gmdartMap bb).CNode u v) : GmInner bb v := by
  have hstep : ∀ z : GmDart bb,
      (fun w : GmDart bb => GmInner bb w) ((gmdartMap bb).node z)
        = (fun w : GmDart bb => GmInner bb w) z := by
    intro z
    exact propext (by simpa only [gmdartMap_node] using gmInner_gmnode_iff z)
  exact congr_of_sameCycle' (F := fun w : GmDart bb => GmInner bb w) hstep h ▸ hu
private theorem halfg_cnode {u v : GmDart bb} (hu : GmInner bb u)
    (h : (gmdartMap bb).CNode u v) : halfg v.1 = halfg u.1 := by
  have hv : GmInner bb v := gmInner_cnode hu h
  have hsc : (gmnodeInner bb).SameCycle ⟨u, hu⟩ ⟨v, hv⟩ :=
    Equiv.Perm.sameCycle_subtypePerm.mpr h
  have hstep : ∀ z : {u : GmDart bb // GmInner bb u},
      (fun w : {u : GmDart bb // GmInner bb u} => halfg (w : GmDart bb).1) (gmnodeInner bb z)
        = (fun w : {u : GmDart bb // GmInner bb u} => halfg (w : GmDart bb).1) z := by
    intro z
    simp only [gmnodeInner_val, gmdartMap_node, gmnode_val_of_inner z.2, halfg_gedge_gnode]
  exact (congr_of_sameCycle'
    (F := fun w : {u : GmDart bb // GmInner bb u} => halfg (w : GmDart bb).1) hstep hsc).symm
theorem fcard_gmnode : bb.area ≤ cycleCount (gmdartMap bb).node := by
  classical
  have hmem : ∀ p : {p : GPoint // p ∈ bb.toFinset}, (p : GPoint) + p ∈ gmgrid bb := fun p =>
    mem_gmgrid.mpr (Or.inl (by rw [halfg_double]; exact (GRect.mem_toFinset _ _).mp p.2))
  have hinner : ∀ p : {p : GPoint // p ∈ bb.toFinset},
      GmInner bb (⟨(p : GPoint) + p, hmem p⟩ : GmDart bb) := by
    intro p
    change halfg ((p : GPoint) + p) ∈ bb.toRegion
    rw [halfg_double]
    exact (GRect.mem_toFinset _ _).mp p.2
  have hinj : Function.Injective (fun p : {p : GPoint // p ∈ bb.toFinset} =>
      Quotient.mk (Equiv.Perm.SameCycle.setoid (gmdartMap bb).node)
        (⟨(p : GPoint) + p, hmem p⟩ : GmDart bb)) := by
    intro p q hpq
    have hsc : (gmdartMap bb).CNode (⟨(p : GPoint) + p, hmem p⟩ : GmDart bb)
        ⟨(q : GPoint) + q, hmem q⟩ := Quotient.exact hpq
    have hh := halfg_cnode (hinner p) hsc
    rw [halfg_double, halfg_double] at hh
    exact Subtype.ext hh.symm
  have hle := Nat.card_le_card_of_injective _ hinj
  have hc : Nat.card {p : GPoint // p ∈ bb.toFinset} = bb.area := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, GRect.card_toFinset]
  rwa [hc] at hle
private theorem eq_of_halfg_oddg {d e : GPoint} (h1 : halfg d = halfg e) (h2 : oddg d = oddg e) :
    d = e :=
  calc d = halfg d + halfg d + oddg d := (halfgK d).symm
    _ = halfg e + halfg e + oddg e := by rw [h1, h2]
    _ = e := halfgK e
private theorem oddg_gmnode_of_inner {w : GmDart bb} (h : GmInner bb w) :
    oddg (gmnode w).1 = ccw (ccw (ccw (oddg w.1))) := by
  rw [gmnode_val_of_inner h, oddg_gedge, oddg_gnode]
private theorem inner_pixel_darts {w : GmDart bb} (hw : GmInner bb w) (v : GmDart bb)
    (hv : halfg v.1 = halfg w.1) : Relation.EqvGen (gmdartMap bb).GLink w v := by
  have hstep : ∀ z : GmDart bb, Relation.EqvGen (gmdartMap bb).GLink z (gmnode z) := fun z =>
    Relation.EqvGen.rel _ _ (Or.inr (Or.inl (gmdartMap_node z).symm))
  have h1 : GmInner bb (gmnode w) := gmInner_gmnode hw
  have h2 : GmInner bb (gmnode (gmnode w)) := gmInner_gmnode h1
  have p1 : halfg (gmnode w).1 = halfg w.1 := by
    rw [gmnode_val_of_inner hw, halfg_gedge_gnode]
  have p2 : halfg (gmnode (gmnode w)).1 = halfg w.1 := by
    rw [gmnode_val_of_inner h1, halfg_gedge_gnode, p1]
  have p3 : halfg (gmnode (gmnode (gmnode w))).1 = halfg w.1 := by
    rw [gmnode_val_of_inner h2, halfg_gedge_gnode, p2]
  have o1 : oddg (gmnode w).1 = ccw (ccw (ccw (oddg w.1))) := oddg_gmnode_of_inner hw
  have o2 : oddg (gmnode (gmnode w)).1 = ccw (ccw (oddg w.1)) := by
    rw [oddg_gmnode_of_inner h1, o1]; simp only [ccw4]
  have o3 : oddg (gmnode (gmnode (gmnode w))).1 = ccw (oddg w.1) := by
    rw [oddg_gmnode_of_inner h2, o2]; simp only [ccw4]
  obtain ⟨i, hi, hci⟩ := exists_iter_ccw (oddgP w.1) (oddgP v.1)
  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi4 with rfl | rfl | rfl | rfl <;>
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hci
  · rw [← show w = v from Subtype.ext (eq_of_halfg_oddg hv.symm hci)]
    exact Relation.EqvGen.refl w
  · rw [← show gmnode (gmnode (gmnode w)) = v from
      Subtype.ext (eq_of_halfg_oddg (p3.trans hv.symm) (o3.trans hci))]
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ (hstep w) (hstep (gmnode w)))
      (hstep (gmnode (gmnode w)))
  · rw [← show gmnode (gmnode w) = v from
      Subtype.ext (eq_of_halfg_oddg (p2.trans hv.symm) (o2.trans hci))]
    exact Relation.EqvGen.trans _ _ _ (hstep w) (hstep (gmnode w))
  · rw [← show gmnode w = v from
      Subtype.ext (eq_of_halfg_oddg (p1.trans hv.symm) (o1.trans hci))]
    exact hstep w
private theorem eqvGen_glink_step {v : GmDart bb} (hv : GmInner bb v) {c : GPoint}
    (hc : IsOddg c) (hq : halfg v.1 + gdir c ∈ bb.toRegion) :
    ∃ w : GmDart bb, GmInner bb w ∧ halfg w.1 = halfg v.1 + gdir c ∧
      Relation.EqvGen (gmdartMap bb).GLink v w := by
  have hd : halfg v.1 + halfg v.1 + c ∈ gmgrid bb :=
    mem_gmgrid.mpr (Or.inl (by rw [halfg_eq hc]; exact hv))
  have hzp : halfg (⟨halfg v.1 + halfg v.1 + c, hd⟩ : GmDart bb).1 = halfg v.1 := halfg_eq hc
  have hzin : GmInner bb (⟨halfg v.1 + halfg v.1 + c, hd⟩ : GmDart bb) := by
    have : halfg (halfg v.1 + halfg v.1 + c) ∈ bb.toRegion := by rw [halfg_eq hc]; exact hv
    exact this
  have hvz : Relation.EqvGen (gmdartMap bb).GLink v ⟨halfg v.1 + halfg v.1 + c, hd⟩ :=
    inner_pixel_darts hv _ hzp
  have hew : halfg (gmedge (⟨halfg v.1 + halfg v.1 + c, hd⟩ : GmDart bb)).1
      = halfg v.1 + gdir c := by
    have : halfg (gedge (halfg v.1 + halfg v.1 + c)) = halfg v.1 + gdir c := by
      rw [halfg_gedge_gdir, halfg_eq hc, oddg_eq hc]
    exact this
  refine ⟨gmedge ⟨halfg v.1 + halfg v.1 + c, hd⟩, ?_, hew, ?_⟩
  · have : halfg (gmedge (⟨halfg v.1 + halfg v.1 + c, hd⟩ : GmDart bb)).1 ∈ bb.toRegion := by
      rw [hew]; exact hq
    exact this
  · exact Relation.EqvGen.trans _ _ _ hvz
      (Relation.EqvGen.rel _ _ (Or.inl (gmdartMap_edge _).symm))
private theorem connected_of_forall_eqvGen {D : Type*} [Finite D] (H : Hypermap D) (z : D)
    (h : ∀ u : D, Relation.EqvGen H.GLink u z) : H.Connected := by
  have hcard : Nat.card (Quotient H.gcompSetoid) = 1 := by
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩, ⟨Quotient.mk H.gcompSetoid z⟩⟩
    refine Quotient.ind fun a => Quotient.ind fun b => ?_
    exact Quotient.sound (Relation.EqvGen.trans _ _ _ (h a)
      (Relation.EqvGen.symm _ _ (h b)))
  exact hcard
theorem gmdart_connected (hbb : bb.Proper) : (gmdartMap bb).Connected := by
  obtain ⟨hx, hy⟩ := (GRect.proper_iff bb).mp hbb
  have hp0bb : ((bb.xmin, bb.ymin) : GPoint) ∈ bb.toRegion := ⟨le_rfl, hx, le_rfl, hy⟩
  have hu0 : ((bb.xmin, bb.ymin) : GPoint) + (bb.xmin, bb.ymin) ∈ gmgrid bb :=
    mem_gmgrid.mpr (Or.inl (by rw [halfg_double]; exact hp0bb))
  have hu0p : halfg ((⟨(bb.xmin, bb.ymin) + (bb.xmin, bb.ymin), hu0⟩ : GmDart bb)).1
      = ((bb.xmin, bb.ymin) : GPoint) := halfg_double _
  refine connected_of_forall_eqvGen _ ⟨(bb.xmin, bb.ymin) + (bb.xmin, bb.ymin), hu0⟩ ?_
  have key : ∀ n : ℕ, ∀ v : GmDart bb, GmInner bb v →
      ((halfg v.1).1 - bb.xmin).toNat + ((halfg v.1).2 - bb.ymin).toNat ≤ n →
      Relation.EqvGen (gmdartMap bb).GLink v
        ⟨(bb.xmin, bb.ymin) + (bb.xmin, bb.ymin), hu0⟩ := by
    intro n
    induction n with
    | zero =>
      intro v hv hn
      have hvb : halfg v.1 ∈ bb.toRegion := hv
      simp only [GRect.mem_toRegion] at hvb
      refine inner_pixel_darts hv _ ?_
      rw [hu0p]
      exact (Prod.ext (by omega) (by omega)).symm
    | succ n ih =>
      intro v hv hn
      have hvb : halfg v.1 ∈ bb.toRegion := hv
      simp only [GRect.mem_toRegion] at hvb
      by_cases hx0 : bb.xmin < (halfg v.1).1
      · obtain ⟨w, hw, hwp, hvw⟩ := eqvGen_glink_step hv (c := (0, 1))
          ⟨Or.inl rfl, Or.inr rfl⟩
          (by rw [gdir_01]; simp only [GRect.mem_toRegion, Prod.fst_add, Prod.snd_add]; omega)
        refine Relation.EqvGen.trans _ _ _ hvw (ih w hw ?_)
        rw [hwp, gdir_01]
        simp only [Prod.fst_add, Prod.snd_add]
        omega
      · by_cases hy0 : bb.ymin < (halfg v.1).2
        · obtain ⟨w, hw, hwp, hvw⟩ := eqvGen_glink_step hv (c := (0, 0))
            ⟨Or.inl rfl, Or.inl rfl⟩
            (by rw [gdir_00]; simp only [GRect.mem_toRegion, Prod.fst_add, Prod.snd_add]; omega)
          refine Relation.EqvGen.trans _ _ _ hvw (ih w hw ?_)
          rw [hwp, gdir_00]
          simp only [Prod.fst_add, Prod.snd_add]
          omega
        · refine inner_pixel_darts hv _ ?_
          rw [hu0p]
          exact (Prod.ext (by omega) (by omega)).symm
  intro u
  by_cases hu : GmInner bb u
  · exact key _ u hu le_rfl
  · exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ (Or.inl (gmdartMap_edge u).symm))
      (key _ (gmedge u) ((gmInner_or_gmInner_gmedge u).resolve_left hu) le_rfl)
theorem gmdart_planar (hbb : bb.Proper) : (gmdartMap bb).Planar := by
  have hconn : (gmdartMap bb).compCount = 1 := gmdart_connected hbb
  have hcard := card_gmdart hbb
  have hedge : Nat.card (GmDart bb) = 2 * cycleCount (gmdartMap bb).edge :=
    (plain_gmdartMap bb).card_eq
  have hnode : bb.width * bb.height ≤ cycleCount (gmdartMap bb).node := fcard_gmnode
  have hface : cycleCount (gmdartMap bb).face
      = bb.width * bb.height + bb.width + bb.height + 1 := by
    rw [fcard_gmface hbb]; ring
  simp only [Hypermap.Planar, Hypermap.genus, Hypermap.EulerLhs, Hypermap.EulerRhs, hconn]
  obtain ⟨A, hA⟩ : ∃ A, bb.width * bb.height = A := ⟨_, rfl⟩
  rw [hA] at hcard hnode hface
  omega
section Rings
variable {cm : CMatte Nr}
theorem mem_gmgrid_of_mem_ring {i : Fin Nr} {d : GPoint} (hd : d ∈ (cm i).ring) :
    d ∈ gmgrid (cmBBox cm) :=
  mem_gmgrid.mpr (Or.inl (sub_cmBBox cm i (((cm i).mem_ring d).mp hd).1))
noncomputable def gmring (cm : CMatte Nr) (i : Fin Nr) : List (GmDart (cmBBox cm)) :=
  (cm i).ring.pmap (fun d h => (⟨d, h⟩ : GmDart (cmBBox cm)))
    fun _ hd => mem_gmgrid_of_mem_ring hd
@[simp] theorem val_gmring (cm : CMatte Nr) (i : Fin Nr) :
    (gmring cm i).map Subtype.val = (cm i).ring := by
  rw [gmring, List.map_pmap]
  simp [List.pmap_eq_map]
theorem mem_gmring {i : Fin Nr} {u : GmDart (cmBBox cm)} :
    u ∈ gmring cm i ↔ u.1 ∈ (cm i).ring := by
  rw [← val_gmring cm i, List.mem_map]
  exact ⟨fun h => ⟨u, h, rfl⟩, fun ⟨v, hv, hvu⟩ => (Subtype.ext hvu : v = u) ▸ hv⟩
private theorem simple_iff_nodup_end0g {bb : GRect} (l : List (GmDart bb)) :
    (gmdartMap bb).Simple l ↔ (l.map fun u => end0g u.1).Nodup := by
  rw [Hypermap.Simple, List.Nodup, List.pairwise_map]
  constructor
  · exact fun h => h.imp fun {a b} hab hq => hab ((cface_end0g a b).mpr hq)
  · exact fun h => h.imp fun {a b} hab hc => hab ((cface_end0g a b).mp hc)
private theorem rlink_iff_mrlink {bb : GRect} (u v : GmDart bb) :
    (gmdartMap bb).Rlink u v ↔ MRLink u.1 v.1 := by
  rw [Hypermap.Rlink, cface_end0g, gmdartMap_edge, gmedge_val, end0g_gedge, MRLink]
theorem gmring_cycle (cm : CMatte Nr) (i : Fin Nr) :
    (gmdartMap (cmBBox cm)).Scycle (gmdartMap (cmBBox cm)).Rlink (gmring cm i) := by
  constructor
  · have hring := (isRingCycle_iff MRLink (cm i).ring).mp (cm i).ring_cycle
    rw [← val_gmring cm i] at hring
    obtain ⟨hchain, hwrap⟩ := hring
    constructor
    · rw [List.isChain_map] at hchain
      exact hchain.imp fun {a b} hab => (rlink_iff_mrlink a b).mpr hab
    · intro x hx z hz
      rw [rlink_iff_mrlink]
      refine hwrap x.1 ?_ z.1 ?_
      · rw [List.getLast?_map]; exact Option.mem_map_of_mem _ hx
      · rw [List.head?_map]; exact Option.mem_map_of_mem _ hz
  · rw [simple_iff_nodup_end0g]
    have hmap : ((gmring cm i).map fun u => end0g u.1) = (cm i).ring.map end0g := by
      rw [← val_gmring cm i, List.map_map]; rfl
    rw [hmap]
    exact (cm i).ring_simple
private theorem inner_of_gmnode {bb : GRect} {b : GmDart bb} (h : GmInner bb (gmnode b)) :
    GmInner bb b ∧ halfg (gmnode b).1 = halfg b.1 := by
  have hb : GmInner bb b := (gmInner_gmnode_iff b).mp h
  exact ⟨hb, by rw [gmnode_val_of_inner hb, halfg_gedge_gnode]⟩
theorem gm_disk_def (cm : CMatte Nr) (i : Fin Nr) {u : GmDart (cmBBox cm)}
    (h : (gmdartMap (cmBBox cm)).DiskN (gmring cm i) u) : halfg u.1 ∈ (cm i).disk := by
  obtain ⟨y, hy, hpath⟩ := h
  have hydisk : halfg y.1 ∈ (cm i).disk := (((cm i).mem_ring y.1).mp (mem_gmring.mp hy)).1
  have hbase : halfg ((gmdartMap (cmBBox cm)).node⁻¹ y).1 ∈ (cm i).disk := by
    have hgn : gmnode ((gmdartMap (cmBBox cm)).node⁻¹ y) = y := by
      rw [← gmdartMap_node]; simp
    have hin : GmInner (cmBBox cm) (gmnode ((gmdartMap (cmBBox cm)).node⁻¹ y)) := by
      rw [hgn]; exact sub_cmBBox cm i hydisk
    obtain ⟨-, hh⟩ := inner_of_gmnode hin
    rw [hgn] at hh
    rw [← hh]; exact hydisk
  induction hpath with
  | refl => exact hbase
  | tail hbc hcd ih =>
    rename_i b c
    have hbdisk : halfg b.1 ∈ (cm i).disk := ih
    obtain ⟨hbr, hlink⟩ := hcd
    rcases hlink with hnb | hfb
    ·
      have hin : GmInner (cmBBox cm) (gmnode c) := by
        have : gmnode c = b := by rw [← gmdartMap_node]; exact hnb.symm
        rw [this]
        exact sub_cmBBox cm i hbdisk
      obtain ⟨-, hh⟩ := inner_of_gmnode hin
      have hbc' : gmnode c = b := by rw [← gmdartMap_node]; exact hnb.symm
      rw [hbc'] at hh
      rw [← hh]; exact hbdisk
    ·
      have hedge : halfg (gedge b.1) ∈ (cm i).disk := by
        by_contra hc
        exact hbr (mem_gmring.mpr (((cm i).mem_ring b.1).mpr ⟨hbdisk, hc⟩))
      have hnc : gmnode c = gmedge b := by
        have h1 : (gmdartMap (cmBBox cm)).edge ((gmdartMap (cmBBox cm)).node c) = b := by
          rw [← hfb]; exact (gmdartMap (cmBBox cm)).faceK b
        have h2 := congrArg (gmdartMap (cmBBox cm)).edge h1
        simp only [gmdartMap_edge, gmdartMap_node] at h2
        rw [← h2]
        exact (Subtype.ext (gedge2 _)).symm
      have hin : GmInner (cmBBox cm) (gmnode c) := by
        rw [hnc]
        exact sub_cmBBox cm i hedge
      obtain ⟨-, hh⟩ := inner_of_gmnode hin
      rw [hnc] at hh
      rw [← hh]
      exact hedge
theorem disjoint_gmdisk {cm : CMatte Nr} (hcm : CMProper cm) {i j : Fin Nr} (hij : i ≠ j)
    {u : GmDart (cmBBox cm)} (hi : (gmdartMap (cmBBox cm)).DiskN (gmring cm i) u)
    (hj : (gmdartMap (cmBBox cm)).DiskN (gmring cm j) u) : False :=
  hij (hcm i j ⟨halfg u.1, gm_disk_def cm i hi, gm_disk_def cm j hj⟩)
end Rings
section Cutout
variable {cm : CMatte Nr}
private theorem isCyclicChain_imp {α : Type*} {R S : α → α → Prop} (H : ∀ a b, R a b → S a b)
    {l : List α} (h : IsCyclicChain R l) : IsCyclicChain S l :=
  ⟨h.1.imp H, fun x hx y hy => H x y (h.2 x hx y hy)⟩
private theorem isCyclicChain_imp_of_mem {α : Type*} {R S : α → α → Prop} {l : List α}
    (H : ∀ a ∈ l, ∀ b ∈ l, R a b → S a b) (h : IsCyclicChain R l) : IsCyclicChain S l :=
  ⟨h.1.imp_of_mem_imp fun a b ha hb => H a ha b hb,
    fun x hx y hy => H x (List.mem_of_mem_getLast? hx) y (List.mem_of_mem_head? hy)
      (h.2 x hx y hy)⟩
private theorem isCyclicChain_of_map {α β : Type*} {R : β → β → Prop} {f : α → β} {l : List α}
    (h : IsCyclicChain R (l.map f)) : IsCyclicChain (fun a b => R (f a) (f b)) l := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨(List.isChain_map f).mp h1, fun x hx y hy => h2 (f x) ?_ (f y) ?_⟩
  · rw [List.getLast?_map]; exact Option.mem_map_of_mem _ hx
  · rw [List.head?_map]; exact Option.mem_map_of_mem _ hy
private theorem perm_invariant_of_closed {D : Type*} [Finite D] {f : Equiv.Perm D}
    {P : D → Prop} (h : ∀ x, P x → P (f x)) (x : D) : P (f x) ↔ P x := by
  classical
  have _ : Fintype D := Fintype.ofFinite D
  refine ⟨fun hfx => ?_, h x⟩
  set I : Finset D := Finset.univ.filter P with hI
  have hmaps : I.image f ⊆ I := by
    intro v hv
    simp only [hI, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨w, hw, rfl⟩ := hv
    exact h w hw
  have hcard : (I.image f).card = I.card := Finset.card_image_of_injective _ f.injective
  have heq : I.image f = I := Finset.eq_of_subset_of_card_le hmaps (le_of_eq hcard.symm)
  have hmemI : f x ∈ I := by
    simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hfx
  rw [← heq, Finset.mem_image] at hmemI
  obtain ⟨w, hw, hwx⟩ := hmemI
  simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  rwa [f.injective hwx] at hw
structure GmCutout (cm : CMatte Nr) (E : Finset (Fin Nr)) : Type 1 where
  Dart : Type
  decEq : DecidableEq Dart
  fin : Finite Dart
  map : Hypermap Dart
  emb : Dart → GmDart (cmBBox cm)
  ring : Fin Nr → List Dart
  planar : map.Planar
  emb_injective : Function.Injective emb
  emb_edge : ∀ x, emb (map.edge x) = (gmdartMap (cmBBox cm)).edge (emb x)
  emb_cface : ∀ x y, (gmdartMap (cmBBox cm)).CFace (emb x) (emb y) ↔ map.CFace x y
  emb_node : ∀ x, (∀ i ∈ E, x ∉ ring i) →
    emb (map.node x) = (gmdartMap (cmBBox cm)).node (emb x)
  ring_eq : ∀ i, ((ring i).map emb).reverse = gmring cm i
  ring_cycle : ∀ i ∈ E, IsCyclicChain (fun a b => b = map.node a) (ring i)
  ring_nodup : ∀ i ∈ E, (ring i).Nodup
noncomputable def gmCutoutNil (cm : CMatte Nr) : GmCutout cm ∅ where
  Dart := GmDart (cmBBox cm)
  decEq := inferInstance
  fin := inferInstance
  map := gmdartMap (cmBBox cm)
  emb := id
  ring := fun i => (gmring cm i).reverse
  planar := gmdart_planar (cmBBox_proper cm)
  emb_injective := Function.injective_id
  emb_edge := fun _ => rfl
  emb_cface := fun _ _ => Iff.rfl
  emb_node := fun _ _ => rfl
  ring_eq := fun i => by simp
  ring_cycle := fun i hi => absurd hi (by simp)
  ring_nodup := fun i hi => absurd hi (by simp)
noncomputable def gmCutoutStep (hcm : CMProper cm) {E : Finset (Fin Nr)} {j : Fin Nr}
    (hj : j ∈ E) (C : GmCutout cm (E.erase j)) : GmCutout cm E := by
  haveI := C.decEq
  haveI := C.fin
  have hplanGM : (gmdartMap (cmBBox cm)).Planar := gmdart_planar (cmBBox_proper cm)
  have h_ring : ∀ (i : Fin Nr) (x : C.Dart), C.emb x ∈ gmring cm i ↔ x ∈ C.ring i := by
    intro i x
    rw [← C.ring_eq i, List.mem_reverse, List.mem_map]
    exact ⟨fun ⟨_, hy, hxy⟩ => C.emb_injective hxy ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  have h_rlink : ∀ a b : C.Dart,
      (gmdartMap (cmBBox cm)).Rlink (C.emb a) (C.emb b) ↔ C.map.Rlink a b := by
    intro a b
    rw [Hypermap.Rlink, Hypermap.Rlink, ← C.emb_edge, C.emb_cface]
  have hscyc : C.map.Scycle C.map.Rlink ((C.ring j).reverse) := by
    obtain ⟨hcyc, hsimp⟩ := gmring_cycle cm j
    rw [← C.ring_eq j] at hcyc hsimp
    have hmr : ((C.ring j).map C.emb).reverse = ((C.ring j).reverse).map C.emb := by simp
    rw [hmr] at hcyc hsimp
    exact ⟨isCyclicChain_imp (fun a b hab => (h_rlink a b).mp hab) (isCyclicChain_of_map hcyc),
      (Hypermap.simple_map (G := C.map) (fun x y => C.emb_cface x y) _).mp hsimp⟩
  have hMj_not_ring : ∀ (i : Fin Nr), i ≠ j → ∀ x : C.Dart,
      (gmdartMap (cmBBox cm)).DiskN (gmring cm j) (C.emb x) → x ∉ C.ring i := by
    intro i hij x hx hxi
    exact disjoint_gmdisk hcm hij (Hypermap.diskN_of_mem ((h_ring i x).mpr hxi)) hx
  have hMj_node : ∀ x : C.Dart, (gmdartMap (cmBBox cm)).DiskN (gmring cm j) (C.emb x) →
      C.emb (C.map.node x) = (gmdartMap (cmBBox cm)).node (C.emb x) := fun x hx =>
    C.emb_node x fun i hi => hMj_not_ring i (Finset.ne_of_mem_erase hi) x hx
  have hMj_closed : ∀ x : C.Dart, (gmdartMap (cmBBox cm)).DiskN (gmring cm j) (C.emb x) →
      (gmdartMap (cmBBox cm)).DiskN (gmring cm j) (C.emb (C.map.node x)) := by
    intro x hx
    rw [hMj_node x hx]
    exact Hypermap.diskN_node hx
  have hMj_iff : ∀ x : C.Dart,
      (gmdartMap (cmBBox cm)).DiskN (gmring cm j) (C.emb (C.map.node x)) ↔
        (gmdartMap (cmBBox cm)).DiskN (gmring cm j) (C.emb x) :=
    fun x => perm_invariant_of_closed (f := C.map.node)
      (P := fun y => (gmdartMap (cmBBox cm)).DiskN (gmring cm j) (C.emb y)) hMj_closed x
  have h_mj : ∀ x : C.Dart, C.map.DiskN ((C.ring j).reverse) x →
      (gmdartMap (cmBBox cm)).DiskN (gmring cm j) (C.emb x) := by
    intro x hx
    obtain ⟨z, hz, hpath⟩ := hx
    have hzM : (gmdartMap (cmBBox cm)).DiskN (gmring cm j) (C.emb z) :=
      Hypermap.diskN_of_mem ((h_ring j z).mpr (List.mem_reverse.mp hz))
    have hbase : (gmdartMap (cmBBox cm)).DiskN (gmring cm j) (C.emb (C.map.node⁻¹ z)) := by
      rw [← hMj_iff (C.map.node⁻¹ z)]
      simpa using hzM
    induction hpath with
    | refl => exact hbase
    | tail hbc hcd ih =>
      rename_i b c
      obtain ⟨hbr, hlink⟩ := hcd
      rcases hlink with hnb | hfb
      · rw [← hMj_iff c, ← hnb]; exact ih
      · rw [← hMj_iff c]
        have hbDiskE : (gmdartMap (cmBBox cm)).DiskE (gmring cm j) (C.emb b) :=
          ⟨ih, fun hc => hbr (List.mem_reverse.mpr ((h_ring j b).mp hc))⟩
        have hkey : C.map.edge (C.map.node c) = b := by rw [← hfb]; exact C.map.faceK b
        have hE2 : (gmdartMap (cmBBox cm)).DiskE (gmring cm j)
            ((gmdartMap (cmBBox cm)).edge (C.emb (C.map.node c))) := by
          rw [← C.emb_edge, hkey]; exact hbDiskE
        exact ((Hypermap.diskE_edge_iff hplanGM (gmring_cycle cm j)).mp hE2).1
  have hnotDiskE : ∀ (i : Fin Nr), ∀ x ∈ C.ring i, ¬ C.map.DiskE ((C.ring j).reverse) x := by
    intro i x hx hD
    by_cases hij : i = j
    · exact hD.2 (List.mem_reverse.mpr (hij ▸ hx))
    · exact hMj_not_ring i hij x (h_mj x hD.1) hx
  set rj : Fin Nr → List {x : C.Dart // ¬ C.map.DiskE ((C.ring j).reverse) x} := fun i =>
    (C.ring i).pmap (fun x hx => (⟨x, hx⟩ :
      {x : C.Dart // ¬ C.map.DiskE ((C.ring j).reverse) x})) (fun x hx => hnotDiskE i x hx)
    with hrjdef
  have hrj : ∀ i, (rj i).map Subtype.val = C.ring i := by
    intro i
    rw [hrjdef, List.map_pmap]
    simp
  have h_rj : ∀ (i : Fin Nr) (x : {x : C.Dart // ¬ C.map.DiskE ((C.ring j).reverse) x}),
      x ∈ rj i ↔ x.1 ∈ C.ring i := by
    intro i x
    rw [← hrj i, List.mem_map]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨_, hy, hyx⟩ => (Subtype.ext hyx : _ = x) ▸ hy⟩
  have hrjj : rj j = C.map.sniprRing ((C.ring j).reverse) := by
    refine List.map_injective_iff.mpr (fun a b hab => Subtype.ext hab) ?_
    rw [hrj j]
    have hms := Hypermap.map_sniprRing (G := C.map) (r := (C.ring j).reverse)
    rw [List.reverse_reverse] at hms
    exact hms.symm
  have hnotring : ∀ (i : Fin Nr), i ≠ j → ∀ x ∈ rj i,
      x ∉ C.map.sniprRing ((C.ring j).reverse) := by
    intro i hij x hx hc
    exact hMj_not_ring i hij x.1
      (h_mj x.1 (Hypermap.diskN_of_mem (Hypermap.mem_sniprRing.mp hc))) ((h_rj i x).mp hx)
  have hpatch := Hypermap.snip_patch (G := C.map) (r := (C.ring j).reverse) C.planar hscyc
  exact
    { Dart := {x : C.Dart // ¬ C.map.DiskE ((C.ring j).reverse) x}
      decEq := inferInstance
      fin := inferInstance
      map := Hypermap.snipRem C.map ((C.ring j).reverse) C.planar hscyc
      emb := fun x => C.emb x.1
      ring := rj
      planar := Hypermap.planar_snipRem C.planar hscyc
      emb_injective := fun _ _ hab => Subtype.ext (C.emb_injective hab)
      emb_edge := by
        intro x
        rw [Hypermap.snipRem_edge]
        exact C.emb_edge x.1
      emb_cface := by
        intro x y
        rw [C.emb_cface]
        exact (hpatch.cface_hr_iff x y).symm
      emb_node := by
        intro x hx
        have hxr : x ∉ C.map.sniprRing ((C.ring j).reverse) := by
          rw [← hrjj]; exact hx j hj
        have h1 : ((Hypermap.snipRem C.map ((C.ring j).reverse) C.planar hscyc).node x).1
            = C.map.node x.1 := hpatch.node_r hxr
        rw [h1]
        refine C.emb_node x.1 fun i hi hc => ?_
        exact hx i (Finset.mem_of_mem_erase hi) ((h_rj i x).mpr hc)
      ring_eq := by
        intro i
        have hmi : (rj i).map (fun x => C.emb x.1) = (C.ring i).map C.emb := by
          rw [← hrj i, List.map_map]; rfl
        rw [hmi]
        exact C.ring_eq i
      ring_cycle := by
        intro i hi
        by_cases hij : i = j
        · subst hij
          rw [hrjj]
          exact Hypermap.isCyclicChain_sniprRing C.planar hscyc
        · have hcy := C.ring_cycle i (Finset.mem_erase.mpr ⟨hij, hi⟩)
          rw [← hrj i] at hcy
          refine isCyclicChain_imp_of_mem (fun a ha b _ hab => ?_) (isCyclicChain_of_map hcy)
          have h1 : ((Hypermap.snipRem C.map ((C.ring j).reverse) C.planar hscyc).node a).1
              = C.map.node a.1 := hpatch.node_r (hnotring i hij a ha)
          exact Subtype.ext (hab.trans h1.symm)
      ring_nodup := by
        intro i hi
        by_cases hij : i = j
        · subst hij
          rw [hrjj]
          exact Hypermap.nodup_sniprRing hscyc
        · refine List.Nodup.of_map Subtype.val ?_
          rw [hrj i]
          exact C.ring_nodup i (Finset.mem_erase.mpr ⟨hij, hi⟩) }
theorem GmCutout.mem_ring {E : Finset (Fin Nr)} (C : GmCutout cm E) (i : Fin Nr) (x : C.Dart) :
    C.emb x ∈ gmring cm i ↔ x ∈ C.ring i := by
  rw [← C.ring_eq i, List.mem_reverse, List.mem_map]
  exact ⟨fun ⟨_, hy, hxy⟩ => C.emb_injective hxy ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
private theorem has_cutout_aux (hcm : CMProper cm) :
    ∀ (n : ℕ) (E : Finset (Fin Nr)), E.card ≤ n → Nonempty (GmCutout cm E) := by
  intro n
  induction n with
  | zero =>
    intro E hE
    have hEe : E = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hE)
    subst hEe
    exact ⟨gmCutoutNil cm⟩
  | succ n ih =>
    intro E hE
    rcases E.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · exact ⟨gmCutoutNil cm⟩
    · have hpos : 0 < E.card := Finset.card_pos.mpr ⟨j, hj⟩
      have hcard : (E.erase j).card ≤ n := by
        have := Finset.card_erase_of_mem hj
        omega
      obtain ⟨C⟩ := ih (E.erase j) hcard
      exact ⟨gmCutoutStep hcm hj C⟩
theorem has_cutout (hcm : CMProper cm) : Nonempty (GmCutout cm Finset.univ) :=
  has_cutout_aux hcm _ _ le_rfl
noncomputable def gridCutout (hcm : CMProper cm) : GmCutout cm Finset.univ :=
  Classical.choice (has_cutout hcm)
noncomputable def gridMap (hcm : CMProper cm) : Hypermap (gridCutout hcm).Dart :=
  (gridCutout hcm).map.dual
theorem gridMap_eq (hcm : CMProper cm) : gridMap hcm = (gridCutout hcm).map.dual := rfl
theorem GmCutout.loopless (C : GmCutout cm Finset.univ) : C.map.Loopless := by
  have := C.decEq
  have := C.fin
  have hmain : ∀ x : C.Dart, GmInner (cmBBox cm) (C.emb x) →
      ¬ C.map.CNode x (C.map.edge x) := by
    intro x hin hcn
    by_cases hring : ∃ i, x ∈ C.ring i
    · obtain ⟨i, hi⟩ := hring
      have hcyc := C.ring_cycle i (Finset.mem_univ i)
      have hex : C.map.edge x ∈ C.ring i := (Hypermap.cnode_iff_mem hcyc hi _).mp hcn
      have h1 : (C.emb x).1 ∈ (cm i).ring := mem_gmring.mp ((C.mem_ring i x).mpr hi)
      have h4 : (C.emb (C.map.edge x)).1 = gedge (C.emb x).1 := by
        rw [C.emb_edge, gmdartMap_edge, gmedge_val]
      have h2 : gedge (C.emb x).1 ∈ (cm i).ring := by
        rw [← h4]
        exact mem_gmring.mp ((C.mem_ring i _).mpr hex)
      exact (cm i).gedge_notMem_ring h1 h2
    · push Not at hring
      have hstep : ∀ y : C.Dart, GmInner (cmBBox cm) (C.emb y) → (∀ i, y ∉ C.ring i) →
          GmInner (cmBBox cm) (C.emb (C.map.node y)) ∧ (∀ i, C.map.node y ∉ C.ring i) ∧
            halfg (C.emb (C.map.node y)).1 = halfg (C.emb y).1 := by
        intro y hiny hoff
        have hn : C.emb (C.map.node y) = (gmdartMap (cmBBox cm)).node (C.emb y) :=
          C.emb_node y fun i _ => hoff i
        refine ⟨by rw [hn, gmdartMap_node]; exact gmInner_gmnode hiny, ?_, ?_⟩
        · intro i hc
          exact hoff i
            ((Hypermap.node_mem_iff_mem (C.ring_cycle i (Finset.mem_univ i)) y).mp hc)
        · rw [hn, gmdartMap_node, gmnode_val_of_inner hiny, halfg_gedge_gnode]
      have hiter : ∀ (k : ℕ) (y : C.Dart), GmInner (cmBBox cm) (C.emb y) →
          (∀ i, y ∉ C.ring i) → halfg (C.emb (C.map.node^[k] y)).1 = halfg (C.emb y).1 := by
        intro k
        induction k with
        | zero => intro y _ _; rfl
        | succ k ih =>
          intro y hiny hoff
          rw [Function.iterate_succ_apply]
          obtain ⟨h1, h2, h3⟩ := hstep y hiny hoff
          rw [ih (C.map.node y) h1 h2, h3]
      obtain ⟨k, hk⟩ := hcn.exists_nat_pow_eq
      rw [Equiv.Perm.coe_pow] at hk
      have hfin := hiter k x hin hring
      rw [hk, C.emb_edge, gmdartMap_edge, gmedge_val] at hfin
      exact halfg_gedge_ne _ hfin
  intro x hx
  by_cases hin : GmInner (cmBBox cm) (C.emb x)
  · exact hmain x hin hx
  · have hin2 : GmInner (cmBBox cm) (C.emb (C.map.edge x)) := by
      rw [C.emb_edge]
      exact (gmInner_or_gmInner_gmedge (C.emb x)).resolve_left hin
    have hee : C.map.edge (C.map.edge x) = x := by
      apply C.emb_injective
      rw [C.emb_edge, C.emb_edge, gmdartMap_edge, gmdartMap_edge]
      exact Subtype.ext (gedge2 _)
    exact hmain (C.map.edge x) hin2 (by rw [hee]; exact hx.symm)
theorem planar_bridgeless_grid_map (hcm : CMProper cm) :
    (gridMap hcm).Planar ∧ (gridMap hcm).Bridgeless := by
  constructor
  · rw [gridMap_eq, Hypermap.planar_dual]
    exact (gridCutout hcm).planar
  · rw [gridMap_eq, Hypermap.bridgeless_dual]
    exact (gridCutout hcm).loopless
theorem GmCutout.coloring (C : GmCutout cm Finset.univ) (h : C.map.dual.FourColorable) :
    ∃ k : Fin Nr → Color, ∀ i j : Fin Nr, Matte.Adj (cm i) (cm j) → k i ≠ k j := by
  have := C.decEq
  have := C.fin
  obtain ⟨k, hk⟩ := Hypermap.fourColorable_dual_iff.mp h
  have knode : ∀ x y : C.Dart, C.map.CNode x y → k x = k y := fun x y hxy =>
    congr_of_sameCycle' (F := k) (fun z => hk.node z) hxy
  have hconst : ∀ (i : Fin Nr) (x : C.Dart), x ∈ C.ring i →
      ((C.ring i).head?).elim Color.c0 k = k x := by
    intro i x hx
    obtain ⟨a, ha⟩ : ∃ a, (C.ring i).head? = some a := by
      cases hl : C.ring i with
      | nil => rw [hl] at hx; exact absurd hx (List.not_mem_nil)
      | cons b t => exact ⟨b, rfl⟩
    rw [ha]
    exact knode a x ((Hypermap.cnode_iff_mem (C.ring_cycle i (Finset.mem_univ i))
      (List.mem_of_mem_head? ha) x).mpr hx)
  refine ⟨fun i => ((C.ring i).head?).elim Color.c0 k, fun i j hadj => ?_⟩
  obtain ⟨d, hdj, hdi⟩ := hadj
  have hdmem : d ∈ gmgrid (cmBBox cm) := mem_gmgrid_of_mem_ring hdj
  have hu : (⟨d, hdmem⟩ : GmDart (cmBBox cm)) ∈ gmring cm j := mem_gmring.mpr hdj
  rw [← C.ring_eq j, List.mem_reverse, List.mem_map] at hu
  obtain ⟨x, hxj, hxd⟩ := hu
  have hei : C.map.edge x ∈ C.ring i := by
    refine (C.mem_ring i _).mp (mem_gmring.mpr ?_)
    have hval : (C.emb (C.map.edge x)).1 = gedge d := by
      rw [C.emb_edge, gmdartMap_edge, gmedge_val, hxd]
    rw [hval]
    exact hdi
  simp only
  rw [hconst i _ hei, hconst j _ hxj]
  exact hk.edge x
theorem grid_map_coloring (hcm : CMProper cm) (h : (gridMap hcm).FourColorable) :
    ∃ k : Fin Nr → Color, ∀ i j : Fin Nr, Matte.Adj (cm i) (cm j) → k i ≠ k j :=
  (gridCutout hcm).coloring h
theorem exists_grid_map {ab0 : AdjBox Nr} {cm0 : CMatte Nr} (hab0 : ABProper ab0)
    (hcm0 : CMProper cm0) (habcm0 : ∀ e i, ABCMProper ab0 cm0 e i) :
    ∃ (D : Type) (_ : Finite D) (G : Hypermap D), G.Planar ∧ G.Bridgeless ∧
      (G.FourColorable → ∃ k : Fin Nr → Color, ∀ e : AdjIndex Nr,
        (ab0 e).Proper → k e.fst ≠ k e.snd) := by
  obtain ⟨cm, hcm, hadj⟩ := cm_extend_adj hab0 hcm0 habcm0
  refine ⟨(gridCutout hcm).Dart, (gridCutout hcm).fin, gridMap hcm,
    (planar_bridgeless_grid_map hcm).1, (planar_bridgeless_grid_map hcm).2, fun h => ?_⟩
  obtain ⟨k, hk⟩ := grid_map_coloring hcm h
  exact ⟨k, fun e he => hk e.fst e.snd (hadj e he)⟩
end Cutout
end FourColor
end

-- RealPlane
section
namespace FourColor
abbrev Point := ℝ × ℝ
abbrev Region := Set Point
abbrev PlaneMap := Point → Region
structure Rect where
  x₀ : ℝ
  x₁ : ℝ
  y₀ : ℝ
  y₁ : ℝ
def Rect.toRegion (r : Rect) : Region :=
  {z | r.x₀ < z.1 ∧ z.1 < r.x₁ ∧ r.y₀ < z.2 ∧ z.2 < r.y₁}
instance : CoeFun Rect (fun _ => Point → Prop) := ⟨fun r z => z ∈ r.toRegion⟩
def IsOpenRegion (r : Region) : Prop :=
  ∀ z ∈ r, ∃ u : Rect, z ∈ u.toRegion ∧ u.toRegion ⊆ r
def regionClosure (r : Region) : Region :=
  {z | ∀ u : Region, IsOpenRegion u → z ∈ u → (r ∩ u).Nonempty}
def IsConnectedRegion (r : Region) : Prop :=
  ∀ u v : Region, IsOpenRegion u → IsOpenRegion v → r ⊆ u ∪ v →
    (u ∩ r).Nonempty → (v ∩ r).Nonempty → (u ∩ v).Nonempty
theorem isOpen_rect (u : Rect) : IsOpen u.toRegion := by
  have : u.toRegion = (Set.Ioo u.x₀ u.x₁) ×ˢ (Set.Ioo u.y₀ u.y₁) := by
    ext z
    simp only [Rect.toRegion, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioo]
    tauto
  rw [this]
  exact (isOpen_Ioo).prod isOpen_Ioo
theorem isOpenRegion_iff (r : Region) : IsOpenRegion r ↔ IsOpen r := by
  constructor
  · intro h
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨u, hzu, hur⟩ := h z hz
    exact ⟨u.toRegion, hur, isOpen_rect u, hzu⟩
  · intro h z hz
    rw [isOpen_prod_iff] at h
    obtain ⟨s, t, hs, ht, hzs, hzt, hst⟩ := h z.1 z.2 hz
    obtain ⟨a, b, hab, habs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hs.mem_nhds hzs)
    obtain ⟨c, d, hcd, hcdt⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ht.mem_nhds hzt)
    refine ⟨⟨a, b, c, d⟩, ⟨hab.1, hab.2, hcd.1, hcd.2⟩, ?_⟩
    rintro w ⟨hw1, hw2, hw3, hw4⟩
    exact hst ⟨habs ⟨hw1, hw2⟩, hcdt ⟨hw3, hw4⟩⟩
theorem regionClosure_eq (r : Region) : regionClosure r = closure r := by
  ext z
  simp only [regionClosure, Set.mem_ofPred_eq, mem_closure_iff]
  constructor
  · intro h u hu hzu
    have hm := h u ((isOpenRegion_iff u).mpr hu) hzu
    rwa [Set.inter_comm] at hm
  · intro h u hu hzu
    have hm := h u ((isOpenRegion_iff u).mp hu) hzu
    rwa [Set.inter_comm] at hm
structure PlainMap (m : PlaneMap) : Prop where
  symm : ∀ z₁ z₂, z₂ ∈ m z₁ → z₁ ∈ m z₂
  trans : ∀ z₁ z₂, z₂ ∈ m z₁ → m z₂ ⊆ m z₁
def cover (m : PlaneMap) : Region := {z | z ∈ m z}
def Submap (m₁ m₂ : PlaneMap) : Prop := ∀ z, m₁ z ⊆ m₂ z
def AtMostRegions (n : ℕ) (m : PlaneMap) : Prop :=
  ∃ f : ℕ → Point, ∀ z ∈ cover m, ∃ i < n, z ∈ m (f i)
structure SimpleMap (m : PlaneMap) : Prop where
  plain : PlainMap m
  isOpen : ∀ z, IsOpenRegion (m z)
  isConnected : ∀ z, IsConnectedRegion (m z)
structure FiniteSimpleMap (m : PlaneMap) : Prop where
  simple : SimpleMap m
  finite : ∃ n, AtMostRegions n m
def border (m : PlaneMap) (z₁ z₂ : Point) : Region :=
  regionClosure (m z₁) ∩ regionClosure (m z₂)
def cornerMap (m : PlaneMap) (z : Point) : PlaneMap :=
  fun z₁ => {z₂ | z₂ ∈ m z₁ ∧ z ∈ regionClosure (m z₁)}
def notCorner (m : PlaneMap) : Region := {z | AtMostRegions 2 (cornerMap m z)}
def Adjacent (m : PlaneMap) (z₁ z₂ : Point) : Prop :=
  z₂ ∉ m z₁ ∧ (notCorner m ∩ border m z₁ z₂).Nonempty
structure Coloring (m k : PlaneMap) : Prop where
  plain : PlainMap k
  cover_subset : cover k ⊆ cover m
  consistent : Submap m k
  adjacent : ∀ z₁ z₂, Adjacent m z₁ z₂ → z₂ ∉ k z₁
def ColorableWith (n : ℕ) (m : PlaneMap) : Prop :=
  ∃ k, Coloring m k ∧ AtMostRegions n k
def FourColorTheorem : Prop := ∀ m : PlaneMap, SimpleMap m → ColorableWith 4 m
def FourColorTheoremFinite : Prop :=
  ∀ m : PlaneMap, FiniteSimpleMap m → ColorableWith 4 m
end FourColor
end

-- RealPlaneMathlib
section
namespace FourColor
theorem isConnectedRegion_of_isPreconnected {r : Region} (h : IsPreconnected r) :
    IsConnectedRegion r := by
  intro u v hu hv hsub hur hvr
  obtain ⟨z, -, hzu, hzv⟩ := h u v ((isOpenRegion_iff u).mp hu) ((isOpenRegion_iff v).mp hv)
    hsub (by obtain ⟨z, hz⟩ := hur; exact ⟨z, hz.2, hz.1⟩)
    (by obtain ⟨z, hz⟩ := hvr; exact ⟨z, hz.2, hz.1⟩)
  exact ⟨z, hzu, hzv⟩
end FourColor
end

-- Approx
section
namespace FourColor
theorem exp2_pos (s : ℕ) : (0 : ℝ) < 2 ^ s := by positivity
theorem one_lt_exp2_mul_of_le {s t : ℕ} {d : ℝ} (hd : 0 < d) (hst : s ≤ t)
    (h : 1 < 2 ^ s * d) : 1 < 2 ^ t * d :=
  h.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hst) hd.le)
theorem exists_exp2_mul_gt {x : ℝ} (hx : 0 < x) : ∃ s : ℕ, 1 < 2 ^ s * x := by
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (1 / x) (one_lt_two (α := ℝ))
  exact ⟨s, (div_lt_iff₀ hx).mp hs⟩
def Approx (s : ℕ) (x : ℝ) (m : ℤ) : Prop :=
  (m : ℝ) ≤ 2 ^ s * x ∧ 2 ^ s * x < m + 1
theorem approx_iff {s : ℕ} {x : ℝ} {m : ℤ} : Approx s x m ↔ ⌊(2 : ℝ) ^ s * x⌋ = m :=
  Int.floor_eq_iff.symm
theorem approx_floor (s : ℕ) (x : ℝ) : Approx s x ⌊(2 : ℝ) ^ s * x⌋ := approx_iff.mpr rfl
theorem approx_inj {s : ℕ} {x : ℝ} {m₁ m₂ : ℤ} (h₁ : Approx s x m₁) (h₂ : Approx s x m₂) :
    m₁ = m₂ :=
  (approx_iff.mp h₁).symm.trans (approx_iff.mp h₂)
theorem approx_exists (s : ℕ) (x : ℝ) : ∃ m : ℤ, Approx s x m := ⟨_, approx_floor s x⟩
noncomputable def scaleR (s : ℕ) (m : ℤ) : ℝ := (m : ℝ) / 2 ^ s
theorem approx_scaleR (s : ℕ) (m : ℤ) : Approx s (scaleR s m) m := by
  have h : (2 : ℝ) ^ s * scaleR s m = (m : ℝ) := by
    rw [scaleR, mul_div_cancel₀ _ (exp2_pos s).ne']
  exact ⟨h.ge, by rw [h]; linarith⟩
theorem approx_half {s : ℕ} {x : ℝ} {m : ℤ} (h : Approx (s + 1) x m) : Approx s x (m / 2) := by
  obtain ⟨h₁, h₂⟩ := h
  have hq : 2 * (m / 2) + m % 2 = m := by omega
  have hr : 0 ≤ m % 2 ∧ m % 2 ≤ 1 := by omega
  have hqR : 2 * ((m / 2 : ℤ) : ℝ) + ((m % 2 : ℤ) : ℝ) = (m : ℝ) := by exact_mod_cast hq
  have hr0 : (0 : ℝ) ≤ ((m % 2 : ℤ) : ℝ) := by exact_mod_cast hr.1
  have hr1 : ((m % 2 : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hr.2
  have hp : (2 : ℝ) ^ (s + 1) = 2 * 2 ^ s := by ring
  rw [hp] at h₁ h₂
  exact ⟨by linarith, by linarith⟩
theorem approx_between {s : ℕ} {x₁ x₂ : ℝ} {m₁ m₂ : ℤ} (h₁ : Approx (s + 1) x₁ m₁)
    (h₂ : Approx (s + 1) x₂ m₂) (hd : 1 < 2 ^ s * (x₂ - x₁)) :
    ∃ m : ℤ, m₁ + 1 ≤ m ∧ m + 1 ≤ m₂ := by
  obtain ⟨ha, hb⟩ := approx_floor s (x₁ + x₂)
  set m := ⌊(2 : ℝ) ^ s * (x₁ + x₂)⌋ with hm
  obtain ⟨h₁a, h₁b⟩ := h₁
  obtain ⟨h₂a, h₂b⟩ := h₂
  have hp : (2 : ℝ) ^ (s + 1) = 2 * 2 ^ s := by ring
  rw [hp] at h₁a h₁b h₂a h₂b
  have hy : (2 : ℝ) ^ s * (x₁ + x₂) = 2 ^ s * x₁ + 2 ^ s * x₂ := by ring
  have hz : (2 : ℝ) ^ s * (x₂ - x₁) = 2 ^ s * x₂ - 2 ^ s * x₁ := by ring
  rw [hy] at ha hb
  rw [hz] at hd
  refine ⟨m, ?_, ?_⟩
  · have hlt : (m₁ : ℝ) < (m : ℝ) := by linarith
    have : m₁ < m := by exact_mod_cast hlt
    omega
  · have hlt : ((m : ℤ) : ℝ) < (m₂ : ℝ) := by linarith
    have : m < m₂ := by exact_mod_cast hlt
    omega
theorem lt_of_approx {s : ℕ} {u v : ℝ} {mu mv : ℤ} (hu : Approx s u mu) (hv : Approx s v mv)
    (h : mu + 1 ≤ mv) : u < v := by
  have h₃ : ((mu : ℝ) + 1) ≤ (mv : ℝ) := by exact_mod_cast h
  have h₄ : (2 : ℝ) ^ s * u < 2 ^ s * v := by linarith [hu.2, hv.1]
  exact lt_of_mul_lt_mul_left h₄ (exp2_pos s).le
theorem approx_near {s : ℕ} {x : ℝ} {m n : ℤ} (hn : Approx s x n)
    (h₁ : (m : ℝ) - 1 < 2 ^ s * x) (h₂ : 2 ^ s * x < (m : ℝ) + 1) :
    m - 1 ≤ n ∧ n < m + 1 := by
  obtain ⟨ha, hb⟩ := hn
  constructor
  · have h : (m : ℝ) < (n : ℝ) + 2 := by linarith
    have : m < n + 2 := by exact_mod_cast h
    omega
  · have h : (n : ℝ) < (m : ℝ) + 1 := lt_of_le_of_lt ha h₂
    exact_mod_cast h
noncomputable def gapprox (s : ℕ) (z : Point) : GPoint :=
  (⌊(2 : ℝ) ^ s * z.1⌋, ⌊(2 : ℝ) ^ s * z.2⌋)
def ApproxPoint (s : ℕ) (z : Point) (p : GPoint) : Prop :=
  Approx s z.1 p.1 ∧ Approx s z.2 p.2
theorem approxPoint_gapprox (s : ℕ) (z : Point) : ApproxPoint s z (gapprox s z) :=
  ⟨approx_floor s z.1, approx_floor s z.2⟩
theorem approxPoint_eq {s : ℕ} {z : Point} {p : GPoint} (h : ApproxPoint s z p) :
    p = gapprox s z :=
  Prod.ext (approx_iff.mp h.1).symm (approx_iff.mp h.2).symm
theorem approxPoint_inj {s : ℕ} {z : Point} {p₁ p₂ : GPoint} (h₁ : ApproxPoint s z p₁)
    (h₂ : ApproxPoint s z p₂) : p₁ = p₂ :=
  (approxPoint_eq h₁).trans (approxPoint_eq h₂).symm
theorem approxPoint_exists (s : ℕ) (z : Point) : ∃ p : GPoint, ApproxPoint s z p :=
  ⟨_, approxPoint_gapprox s z⟩
noncomputable def scalePoint (s : ℕ) (p : GPoint) : Point := (scaleR s p.1, scaleR s p.2)
theorem approxPoint_scalePoint (s : ℕ) (p : GPoint) : ApproxPoint s (scalePoint s p) p :=
  ⟨approx_scaleR s p.1, approx_scaleR s p.2⟩
theorem approxPoint_halfg {s : ℕ} {z : Point} {p : GPoint} (h : ApproxPoint (s + 1) z p) :
    ApproxPoint s z (halfg p) :=
  ⟨approx_half h.1, approx_half h.2⟩
def memApprox (s : ℕ) (gr : Set GPoint) : Region := {z | ∃ p, ApproxPoint s z p ∧ p ∈ gr}
theorem memApprox_mono {s : ℕ} {gr₁ gr₂ : Set GPoint} (h : gr₁ ⊆ gr₂) :
    memApprox s gr₁ ⊆ memApprox s gr₂ := fun _ ⟨p, hp, hg⟩ => ⟨p, hp, h hg⟩
theorem memApprox_scalePoint {s : ℕ} {gr : Set GPoint} {p : GPoint} :
    scalePoint s p ∈ memApprox s gr ↔ p ∈ gr := by
  constructor
  · rintro ⟨q, hq, hg⟩
    rwa [approxPoint_inj (approxPoint_scalePoint s p) hq]
  · exact fun h => ⟨p, approxPoint_scalePoint s p, h⟩
theorem toRegion_refineRect (r : GRect) : (refineRect r).toRegion = halfg ⁻¹' r.toRegion := by
  ext p
  exact mem_refineRect r p
theorem memApprox_refine (s : ℕ) (gr : Set GPoint) :
    memApprox (s + 1) (halfg ⁻¹' gr) = memApprox s gr := by
  ext z
  constructor
  · rintro ⟨p, hp, hg⟩
    exact ⟨halfg p, approxPoint_halfg hp, hg⟩
  · rintro ⟨p, hp, hg⟩
    refine ⟨gapprox (s + 1) z, approxPoint_gapprox _ _, ?_⟩
    have hh : halfg (gapprox (s + 1) z) = p :=
      approxPoint_inj (approxPoint_halfg (approxPoint_gapprox (s + 1) z)) hp
    rw [Set.mem_preimage, hh]
    exact hg
theorem memApprox_refine_inset (s : ℕ) (b : GRect) :
    memApprox s b.inset.toRegion ⊆ memApprox (s + 1) (refineRect b).inset.toRegion := by
  intro z hz
  rw [← memApprox_refine s b.inset.toRegion] at hz
  obtain ⟨p, hp, hg⟩ := hz
  refine ⟨p, hp, GRect.mem_of_mem_inset ?_⟩
  have : p ∈ (refineRect b.inset).toRegion := (mem_refineRect _ p).mpr hg
  rwa [refine_inset] at this
theorem memApprox_iterate_refineRect (s : ℕ) : ∀ (t : ℕ) (r : GRect),
    memApprox (t + s) (refineRect^[s] r).toRegion = memApprox t r.toRegion := by
  induction s with
  | zero => intro t r; rfl
  | succ s ih =>
    intro t r
    rw [Function.iterate_succ_apply, show t + (s + 1) = t + 1 + s by omega,
      ih (t + 1) (refineRect r), toRegion_refineRect, memApprox_refine]
theorem memApprox_iterate_refine_inset (s : ℕ) : ∀ (t : ℕ) (r : GRect),
    memApprox t r.inset.toRegion ⊆ memApprox (t + s) (refineRect^[s] r).inset.toRegion := by
  induction s with
  | zero => intro t r; exact fun _ hz => hz
  | succ s ih =>
    intro t r z hz
    rw [Function.iterate_succ_apply, show t + (s + 1) = t + 1 + s by omega]
    exact ih (t + 1) (refineRect r) (memApprox_refine_inset t r hz)
structure SRect where
  scale : ℕ
  rect : GRect
def SRect.toRegion (b : SRect) : Region := memApprox b.scale b.rect.toRegion
def SRect.inset (b : SRect) : SRect := ⟨b.scale, b.rect.inset⟩
def refineSRect (s : ℕ) (b : SRect) : SRect := ⟨b.scale + s, refineRect^[s] b.rect⟩
theorem toRegion_refineSRect (s : ℕ) (b : SRect) : (refineSRect s b).toRegion = b.toRegion :=
  memApprox_iterate_refineRect s b.scale b.rect
theorem inset_refineSRect (s : ℕ) (b : SRect) :
    b.inset.toRegion ⊆ (refineSRect s b).inset.toRegion :=
  memApprox_iterate_refine_inset s b.scale b.rect
theorem approx_rect {z : Point} {r : Rect} (hz : z ∈ r.toRegion) :
    ∃ b : SRect, z ∈ b.inset.toRegion ∧ b.toRegion ⊆ r.toRegion := by
  obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := hz
  obtain ⟨s₁, hs₁⟩ := exists_exp2_mul_gt (sub_pos.mpr hx₀)
  obtain ⟨s₂, hs₂⟩ := exists_exp2_mul_gt (sub_pos.mpr hx₁)
  obtain ⟨s₃, hs₃⟩ := exists_exp2_mul_gt (sub_pos.mpr hy₀)
  obtain ⟨s₄, hs₄⟩ := exists_exp2_mul_gt (sub_pos.mpr hy₁)
  set s := max (max s₁ s₂) (max s₃ s₄) with hsdef
  have H₁ : 1 < 2 ^ s * (z.1 - r.x₀) :=
    one_lt_exp2_mul_of_le (sub_pos.mpr hx₀) ((le_max_left _ _).trans (le_max_left _ _)) hs₁
  have H₂ : 1 < 2 ^ s * (r.x₁ - z.1) :=
    one_lt_exp2_mul_of_le (sub_pos.mpr hx₁) ((le_max_right _ _).trans (le_max_left _ _)) hs₂
  have H₃ : 1 < 2 ^ s * (z.2 - r.y₀) :=
    one_lt_exp2_mul_of_le (sub_pos.mpr hy₀) ((le_max_left _ _).trans (le_max_right _ _)) hs₃
  have H₄ : 1 < 2 ^ s * (r.y₁ - z.2) :=
    one_lt_exp2_mul_of_le (sub_pos.mpr hy₁) ((le_max_right _ _).trans (le_max_right _ _)) hs₄
  have Dx : Approx (s + 1) z.1 ⌊(2 : ℝ) ^ (s + 1) * z.1⌋ := approx_floor _ _
  have Dy : Approx (s + 1) z.2 ⌊(2 : ℝ) ^ (s + 1) * z.2⌋ := approx_floor _ _
  have Dx₀ : Approx (s + 1) r.x₀ ⌊(2 : ℝ) ^ (s + 1) * r.x₀⌋ := approx_floor _ _
  have Dx₁ : Approx (s + 1) r.x₁ ⌊(2 : ℝ) ^ (s + 1) * r.x₁⌋ := approx_floor _ _
  have Dy₀ : Approx (s + 1) r.y₀ ⌊(2 : ℝ) ^ (s + 1) * r.y₀⌋ := approx_floor _ _
  have Dy₁ : Approx (s + 1) r.y₁ ⌊(2 : ℝ) ^ (s + 1) * r.y₁⌋ := approx_floor _ _
  obtain ⟨nx₀, hnx₀, hnx₀'⟩ := approx_between Dx₀ Dx H₁
  obtain ⟨nx₁, hnx₁, hnx₁'⟩ := approx_between Dx Dx₁ H₂
  obtain ⟨ny₀, hny₀, hny₀'⟩ := approx_between Dy₀ Dy H₃
  obtain ⟨ny₁, hny₁, hny₁'⟩ := approx_between Dy Dy₁ H₄
  refine ⟨⟨s + 1, ⟨nx₀, nx₁ + 1, ny₀, ny₁ + 1⟩⟩, ⟨gapprox (s + 1) z, approxPoint_gapprox _ _, ?_⟩,
    ?_⟩
  · simp only [SRect.inset, GRect.inset, GRect.mem_toRegion, gapprox]
    omega
  · rintro w ⟨q, hq, hqm⟩
    simp only [GRect.mem_toRegion] at hqm
    obtain ⟨hq₁, hq₂, hq₃, hq₄⟩ := hqm
    refine ⟨lt_of_approx Dx₀ hq.1 (by omega), lt_of_approx hq.1 Dx₁ (by omega),
      lt_of_approx Dy₀ hq.2 (by omega), lt_of_approx hq.2 Dy₁ (by omega)⟩
theorem rect_approx {s : ℕ} {z : Point} {p : GPoint} (h : ApproxPoint s z p) :
    ∃ r : Rect, z ∈ r.toRegion ∧ r.toRegion ⊆ memApprox s (ltouch p).toRegion := by
  have hpos := exp2_pos s
  refine ⟨⟨scaleR s (p.1 - 1), scaleR s (p.1 + 1), scaleR s (p.2 - 1), scaleR s (p.2 + 1)⟩,
    ?_, ?_⟩
  · obtain ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩ := h
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [scaleR, Int.cast_sub, Int.cast_add, Int.cast_one, div_lt_iff₀ hpos,
        lt_div_iff₀ hpos] <;> nlinarith
  · rintro w ⟨hw₁, hw₂, hw₃, hw₄⟩
    simp only [scaleR, Int.cast_sub, Int.cast_add, Int.cast_one, div_lt_iff₀ hpos,
      lt_div_iff₀ hpos] at hw₁ hw₂ hw₃ hw₄
    refine ⟨gapprox s w, approxPoint_gapprox s w, ?_⟩
    have hx := approx_near (m := p.1) (approx_floor s w.1) (by linarith) (by linarith)
    have hy := approx_near (m := p.2) (approx_floor s w.2) (by linarith) (by linarith)
    simp only [ltouch, GRect.mem_toRegion, gapprox]
    omega
noncomputable def Rect.cap (r₁ r₂ : Rect) : Rect :=
  ⟨max r₁.x₀ r₂.x₀, min r₁.x₁ r₂.x₁, max r₁.y₀ r₂.y₀, min r₁.y₁ r₂.y₁⟩
theorem Rect.cap_toRegion (r₁ r₂ : Rect) :
    (r₁.cap r₂).toRegion = r₁.toRegion ∩ r₂.toRegion := by
  ext z
  simp only [Rect.cap, Rect.toRegion, Set.mem_ofPred_eq, Set.mem_inter_iff, max_lt_iff,
    lt_min_iff]
  tauto
theorem Rect.mem_cap (r₁ r₂ : Rect) (z : Point) :
    z ∈ (r₁.cap r₂).toRegion ↔ z ∈ r₁.toRegion ∧ z ∈ r₂.toRegion := by
  rw [Rect.cap_toRegion, Set.mem_inter_iff]
noncomputable def sepLo (x₁ x₂ : ℝ) : ℝ := if x₂ ≤ (x₁ + x₂) / 2 then x₂ - 1 else (x₁ + x₂) / 2
noncomputable def sepHi (x₁ x₂ : ℝ) : ℝ := if (x₁ + x₂) / 2 ≤ x₂ then x₂ + 1 else (x₁ + x₂) / 2
noncomputable def sepInterval (x₁ x₂ : ℝ) : Set ℝ := Set.Ioo (sepLo x₁ x₂) (sepHi x₁ x₂)
theorem mem_sepInterval (x₁ x₂ : ℝ) : x₂ ∈ sepInterval x₁ x₂ := by
  constructor
  · simp only [sepLo]
    split_ifs with hc
    · linarith
    · exact lt_of_not_ge hc
  · simp only [sepHi]
    split_ifs with hc
    · linarith
    · exact lt_of_not_ge hc
theorem meet_sepInterval {x y t : ℝ} (h₁ : t ∈ sepInterval x y) (h₂ : t ∈ sepInterval y x) :
    x = y := by
  obtain ⟨h₁lo, h₁hi⟩ := h₁
  obtain ⟨h₂lo, h₂hi⟩ := h₂
  simp only [sepLo, sepHi] at h₁lo h₁hi h₂lo h₂hi
  split_ifs at h₁lo h₁hi h₂lo h₂hi <;> linarith
noncomputable def sepRect (z₁ z₂ : Point) : Rect :=
  ⟨sepLo z₁.1 z₂.1, sepHi z₁.1 z₂.1, sepLo z₁.2 z₂.2, sepHi z₁.2 z₂.2⟩
theorem mem_sepRect (z₁ z₂ : Point) : z₂ ∈ (sepRect z₁ z₂).toRegion :=
  ⟨(mem_sepInterval z₁.1 z₂.1).1, (mem_sepInterval z₁.1 z₂.1).2,
    (mem_sepInterval z₁.2 z₂.2).1, (mem_sepInterval z₁.2 z₂.2).2⟩
theorem meet_sepRect {z₁ z₂ : Point}
    (h : ((sepRect z₁ z₂).toRegion ∩ (sepRect z₂ z₁).toRegion).Nonempty) : z₁ = z₂ := by
  obtain ⟨w, ⟨h₁x, h₂x, h₁y, h₂y⟩, ⟨h₃x, h₄x, h₃y, h₄y⟩⟩ := h
  exact Prod.ext (meet_sepInterval ⟨h₁x, h₂x⟩ ⟨h₃x, h₄x⟩)
    (meet_sepInterval ⟨h₁y, h₂y⟩ ⟨h₃y, h₄y⟩)
theorem meet_sepRect_mem {z₁ z₂ : Point}
    (h : ((sepRect z₁ z₂).toRegion ∩ (sepRect z₂ z₁).toRegion).Nonempty) (r : Rect)
    (hz : z₁ ∈ r.toRegion) : z₂ ∈ r.toRegion := by
  rwa [meet_sepRect h] at hz
structure SMatte where
  scale : ℕ
  matte : Matte
def SMatte.toRegion (m : SMatte) : Region := memApprox m.scale (↑m.matte.disk : Set GPoint)
def refineSMatte (s : ℕ) (m : SMatte) : SMatte := ⟨m.scale + s, refineMatte^[s] m.matte⟩
theorem disk_refineMatte (m : Matte) :
    (↑(refineMatte m).disk : Set GPoint) = halfg ⁻¹' (↑m.disk : Set GPoint) := by
  ext q
  simp only [Set.mem_preimage, Finset.mem_coe, mem_refineMatte]
theorem memApprox_iterate_refineMatte (s : ℕ) : ∀ (t : ℕ) (m : Matte),
    memApprox (t + s) (↑(refineMatte^[s] m).disk : Set GPoint)
      = memApprox t (↑m.disk : Set GPoint) := by
  induction s with
  | zero => intro t m; rfl
  | succ s ih =>
    intro t m
    rw [Function.iterate_succ_apply, show t + (s + 1) = t + 1 + s by omega,
      ih (t + 1) (refineMatte m), disk_refineMatte, memApprox_refine]
theorem toRegion_refineSMatte (s : ℕ) (m : SMatte) :
    (refineSMatte s m).toRegion = m.toRegion :=
  memApprox_iterate_refineMatte s m.scale m.matte
end FourColor
end

-- Finitize
section
namespace FourColor
variable {m : PlaneMap} {z z₁ z₂ t : Point}
theorem mem_cover_iff : z ∈ cover m ↔ z ∈ m z := Iff.rfl
theorem PlainMap.region_eq (hm : PlainMap m) (h : z₂ ∈ m z₁) : m z₂ = m z₁ :=
  Set.Subset.antisymm (hm.trans _ _ h) (hm.trans _ _ (hm.symm _ _ h))
theorem PlainMap.mem_cover_left (hm : PlainMap m) (h : z₂ ∈ m z₁) : z₁ ∈ cover m :=
  hm.trans _ _ h (hm.symm _ _ h)
theorem PlainMap.mem_cover_right (hm : PlainMap m) (h : z₂ ∈ m z₁) : z₂ ∈ cover m := by
  rw [mem_cover_iff, hm.region_eq h]
  exact h
theorem Adjacent.congr (hm : PlainMap m) {w₁ w₂ : Point} (h : Adjacent m z₁ z₂)
    (h₁ : w₁ ∈ m z₁) (h₂ : w₂ ∈ m z₂) : Adjacent m w₁ w₂ := by
  have e₁ : m w₁ = m z₁ := hm.region_eq h₁
  have e₂ : m w₂ = m z₂ := hm.region_eq h₂
  refine ⟨?_, ?_⟩
  · rw [e₁]
    intro hw
    have hz : m z₂ = m z₁ := by rw [← e₂]; exact hm.region_eq hw
    exact h.1 (hz ▸ hm.mem_cover_left h₂)
  · simpa only [border, e₁, e₂] using h.2
end FourColor
end

-- Discretize
section
namespace FourColor
open Hypermap
variable {m₀ : PlaneMap}
def MrProper (m₀ : PlaneMap) {Nr : ℕ} (mr : Fin Nr → Point) : Prop :=
  ∀ i, mr i ∈ cover m₀ ∧ ∀ j, mr j ∈ m₀ (mr i) → i = j
theorem exists_map_repr (hm : PlainMap m₀) (hfin : ∃ n, AtMostRegions n m₀) :
    ∃ (Nr : ℕ) (mr : Fin Nr → Point), MrProper m₀ mr ∧
      ∀ z ∈ cover m₀, ∃ i, z ∈ m₀ (mr i) := by
  classical
  obtain ⟨n, f, hf⟩ := hfin
  set T : Finset ℕ :=
    (Finset.range n).filter (fun i => f i ∈ cover m₀ ∧ ∀ j < i, f i ∉ m₀ (f j)) with hT
  have hmemT : ∀ i, i ∈ T ↔ i < n ∧ f i ∈ cover m₀ ∧ ∀ j < i, f i ∉ m₀ (f j) := by
    intro i; rw [hT, Finset.mem_filter, Finset.mem_range]
  set E := T.equivFin with hE
  refine ⟨T.card, fun k => f ((E.symm k : {x // x ∈ T}) : ℕ), fun k => ⟨?_, ?_⟩, ?_⟩
  · exact ((hmemT _).mp (E.symm k).2).2.1
  · intro j hj
    have ha := (hmemT _).mp (E.symm k).2
    have hb := (hmemT _).mp (E.symm j).2
    have hab : ((E.symm k : {x // x ∈ T}) : ℕ) = ((E.symm j : {x // x ∈ T}) : ℕ) := by
      rcases lt_trichotomy ((E.symm k : {x // x ∈ T}) : ℕ)
          ((E.symm j : {x // x ∈ T}) : ℕ) with h | h | h
      · exact absurd hj (hb.2.2 _ h)
      · exact h
      · exact absurd (hm.symm _ _ hj) (ha.2.2 _ h)
    have : E.symm k = E.symm j := Subtype.ext hab
    exact E.symm.injective this
  · intro z hz
    obtain ⟨i, hin, hzi⟩ := hf z hz
    have hQi : f i ∈ m₀ (f i) := hm.mem_cover_left hzi
    have hex : ∃ j, f i ∈ m₀ (f j) := ⟨i, hQi⟩
    set j := Nat.find hex with hj
    have hQj : f i ∈ m₀ (f j) := Nat.find_spec hex
    have hjle : j ≤ i := Nat.find_le hQi
    have hjT : j ∈ T := by
      refine (hmemT j).mpr ⟨lt_of_le_of_lt hjle hin, hm.mem_cover_left hQj, ?_⟩
      intro c hc hcon
      exact Nat.find_min hex hc (hm.trans _ _ hcon hQj)
    refine ⟨E ⟨j, hjT⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact hm.trans _ _ hQj hzi
def InterpolantAt (z : Point) (U V W : Region) : Prop :=
  z ∈ W ∧ U ⊆ W ∧ W ⊆ V
def SMatteInterpolated (U V : Region) : Region :=
  {z | ∃ w : SMatte, InterpolantAt z U V w.toRegion}
theorem mem_smatte_toRegion {w : SMatte} {z : Point} :
    z ∈ w.toRegion ↔ ∃ p : GPoint, ApproxPoint w.scale z p ∧ p ∈ w.matte.disk :=
  Iff.rfl
theorem mem_srect_toRegion {b : SRect} {z : Point} :
    z ∈ b.toRegion ↔ ∃ p : GPoint, ApproxPoint b.scale z p ∧ p ∈ b.rect.toRegion :=
  Iff.rfl
theorem mem_srect_inset_toRegion {b : SRect} {z : Point} :
    z ∈ b.inset.toRegion ↔ ∃ p : GPoint, ApproxPoint b.scale z p ∧ p ∈ b.rect.inset.toRegion :=
  Iff.rfl
theorem ltouch_subset_gtouch (p : GPoint) : (ltouch p).toRegion ⊆ (gtouch p).toRegion := by
  intro q hq
  simp only [ltouch, GRect.mem_toRegion] at hq
  simp only [gtouch, GRect.mem_toRegion]
  omega
theorem isOpenRegion_rect (r : Rect) : IsOpenRegion r.toRegion :=
  (isOpenRegion_iff _).mpr (isOpen_rect r)
theorem subset_regionClosure (r : Region) : r ⊆ regionClosure r :=
  fun z hz _ _ hzu => ⟨z, hz, hzu⟩
theorem refineSRect_add (a b : ℕ) (r : SRect) :
    refineSRect (a + b) r = refineSRect a (refineSRect b r) := by
  simp only [refineSRect, SRect.mk.injEq]
  exact ⟨by omega, Function.iterate_add_apply _ a b _⟩
private theorem interpolated_nhds (U : Region) (mm : SMatte) (z : Point) :
    ∀ n : ℕ, ∀ (w : SMatte) (b : SRect), b.scale = w.scale →
      z ∈ b.inset.toRegion → b.toRegion ⊆ U →
      InterpolantAt z mm.toRegion U w.toRegion →
      (∃ p : GPoint, ApproxPoint w.scale z p ∧ p ∈ w.matte.disk ∧
        mcorner w.matte p < n) →
      ∃ r : Rect, z ∈ r.toRegion ∧ r.toRegion ⊆ SMatteInterpolated mm.toRegion U := by
  intro n
  induction n with
  | zero => rintro _ _ _ _ _ _ ⟨_, _, _, h⟩; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    rintro w b hbs hzb hbU ⟨hzw, hmw, hwU⟩ ⟨p, hp, hpd, hpc⟩
    by_cases hc : mcorner w.matte p = 0
    ·
      obtain ⟨r, hzr, hrsub⟩ := rect_approx hp
      refine ⟨r, hzr, fun t htr => ?_⟩
      obtain ⟨q, hq, hql⟩ := hrsub htr
      exact ⟨w, ⟨q, hq, mem_disk_of_mem_ltouch hpd hc hql⟩, hmw, hwU⟩
    ·
      have hcpos : 0 < mcorner w.matte p := Nat.pos_of_ne_zero hc
      obtain ⟨q, hq, hqi⟩ := hzb
      have hqp : q = p := approxPoint_inj (hbs ▸ hq) hp
      have hbp : p ∈ b.rect.inset.toRegion := hqp ▸ hqi
      obtain ⟨p2, hp2⟩ := approxPoint_exists (w.scale + 1) z
      have hhalf : halfg p2 = p := approxPoint_inj (approxPoint_halfg hp2) hp
      obtain ⟨xm, hx1, hx2, hx3⟩ :=
        refine_mcorner (m := w.matte) (r := b.rect) (q := p2)
          (by rw [hhalf]; exact hpd) (by rw [hhalf]; exact hbp) (by rw [hhalf]; exact hcpos)
      have hxp2 : p2 ∈ xm.disk := hx1 p2 (by rw [hhalf]; exact hpd)
      refine ih ⟨w.scale + 1, xm⟩ (refineSRect 1 b) (by simp [refineSRect, hbs]) ?_ ?_
        ⟨⟨p2, hp2, hxp2⟩, ?_, ?_⟩ ⟨p2, hp2, hxp2, ?_⟩
      · exact inset_refineSRect 1 b ⟨q, hq, hqi⟩
      · rw [toRegion_refineSRect]; exact hbU
      · intro t htm
        obtain ⟨c, hc1, hc2⟩ := hmw htm
        refine ⟨gapprox (w.scale + 1) t, approxPoint_gapprox _ _, hx1 _ ?_⟩
        rw [approxPoint_inj (approxPoint_halfg (approxPoint_gapprox (w.scale + 1) t)) hc1]
        exact hc2
      · rintro t ⟨c, hc1, hc2⟩
        rcases hx2 c hc2 with h | h
        · exact hbU ⟨halfg c, by rw [hbs]; exact approxPoint_halfg hc1, h⟩
        · exact hwU ⟨halfg c, approxPoint_halfg hc1, h⟩
      · have hlt := hx3
        rw [hhalf] at hlt
        exact hlt.trans_le (Nat.lt_succ_iff.mp hpc)
private theorem isOpenRegion_smatteInterpolated {U : Region} (hU : IsOpenRegion U)
    (mm : SMatte) : IsOpenRegion (SMatteInterpolated mm.toRegion U) := by
  rintro z ⟨w, hzw, hmw, hwU⟩
  obtain ⟨r, hzr, hrU⟩ := hU z (hwU hzw)
  obtain ⟨b1, hzb1, hb1r⟩ := approx_rect hzr
  obtain ⟨p, hp, hpd⟩ : ∃ p : GPoint, ApproxPoint (refineSMatte b1.scale w).scale z p ∧
      p ∈ (refineSMatte b1.scale w).matte.disk := by
    rw [← mem_smatte_toRegion, toRegion_refineSMatte]; exact hzw
  refine interpolated_nhds U mm z (mcorner (refineSMatte b1.scale w).matte p + 1)
    (refineSMatte b1.scale w) (refineSRect w.scale b1) (Nat.add_comm _ _)
    (inset_refineSRect w.scale b1 hzb1) ?_ ?_ ⟨p, hp, hpd, Nat.lt_succ_self _⟩
  · rw [toRegion_refineSRect]; exact fun t ht => hrU (hb1r ht)
  · rw [toRegion_refineSMatte]; exact ⟨hzw, hmw, hwU⟩
private theorem isOpenRegion_not_smatteInterpolated {U : Region} (hU : IsOpenRegion U)
    (mm : SMatte) : IsOpenRegion (U \ SMatteInterpolated mm.toRegion U) := by
  rintro z ⟨hzU, hz1⟩
  obtain ⟨r, hzr, hrU⟩ := hU z hzU
  obtain ⟨b, hzb, hbr⟩ := approx_rect hzr
  have hclaim : ∀ t ∈ b.toRegion, t ∉ SMatteInterpolated mm.toRegion U := by
    rintro t htb ⟨w, htw, hmw, hwU⟩
    set B := refineSRect (w.scale + 1) b with hB
    set M := refineSMatte (b.scale + 1) w with hM
    have hscale : B.scale = M.scale := by
      rw [hB, hM]
      change b.scale + (w.scale + 1) = w.scale + (b.scale + 1)
      omega
    have hcoarse : CoarseIn B.rect.toRegion M.matte := by
      have : M.matte = refineMatte (refineMatte^[b.scale] w.matte) := by
        rw [hM]; simp [refineSMatte, Function.iterate_succ_apply']
      rw [this]; exact refineMatte_coarseIn _ _
    obtain ⟨p, hp, hpi⟩ : ∃ p : GPoint, ApproxPoint B.scale z p ∧ p ∈ B.rect.inset.toRegion :=
      inset_refineSRect (w.scale + 1) b hzb
    obtain ⟨q, hq, hqr⟩ : ∃ q : GPoint, ApproxPoint B.scale t q ∧ q ∈ B.rect.toRegion := by
      rw [← mem_srect_toRegion, hB, toRegion_refineSRect]; exact htb
    obtain ⟨q', hq', hq'd⟩ : ∃ q' : GPoint, ApproxPoint M.scale t q' ∧ q' ∈ M.matte.disk := by
      rw [← mem_smatte_toRegion, hM, toRegion_refineSMatte]; exact htw
    have hqq : q' = q := approxPoint_inj (by rw [hscale]; exact hq') hq
    obtain ⟨xm, hext, hsub, hxp⟩ :=
      coarse_extends_in hcoarse ⟨q, hqq ▸ hq'd, hqr⟩ hpi
    refine hz1 ⟨⟨B.scale, xm⟩, ⟨p, hp, hxp⟩, ?_, ?_⟩
    · intro u hu
      obtain ⟨c, hc1, hc2⟩ : ∃ c : GPoint, ApproxPoint M.scale u c ∧ c ∈ M.matte.disk := by
        rw [← mem_smatte_toRegion, hM, toRegion_refineSMatte]; exact hmw hu
      exact ⟨c, show ApproxPoint B.scale u c by rw [hscale]; exact hc1, hext.subset c hc2⟩
    · rintro u ⟨c, hc1, hc2⟩
      rcases hsub c hc2 with h | h
      · have hub : u ∈ B.toRegion := ⟨c, hc1, h⟩
        rw [hB, toRegion_refineSRect] at hub
        exact hrU (hbr hub)
      · have hum : u ∈ M.toRegion := ⟨c, by rw [← hscale]; exact hc1, h⟩
        rw [hM, toRegion_refineSMatte] at hum
        exact hwU hum
  obtain ⟨p, hp, hpi⟩ : ∃ p : GPoint, ApproxPoint b.scale z p ∧ p ∈ b.rect.inset.toRegion := hzb
  obtain ⟨rp, hzrp, hrpsub⟩ := rect_approx hp
  refine ⟨rp, hzrp, fun u hu => ?_⟩
  obtain ⟨c, hc1, hc2⟩ := hrpsub hu
  have hub : u ∈ b.toRegion :=
    ⟨c, hc1, (GRect.mem_inset_iff _ p).mp hpi (ltouch_subset_gtouch p hc2)⟩
  exact ⟨hrU (hbr hub), hclaim u hub⟩
theorem connected_matte {U : Region} (hUopen : IsOpenRegion U)
    (hUconn : IsConnectedRegion U) {mm : SMatte} (hmU : mm.toRegion ⊆ U) :
    U ⊆ SMatteInterpolated mm.toRegion U := by
  classical
  intro z hz
  by_contra hz1
  obtain ⟨p0, hp0⟩ := mm.matte.disk_nonempty
  have hz0 : scalePoint mm.scale p0 ∈ mm.toRegion := memApprox_scalePoint.mpr hp0
  have hmeet : (SMatteInterpolated mm.toRegion U ∩ U).Nonempty :=
    ⟨scalePoint mm.scale p0, ⟨mm, hz0, fun _ h => h, hmU⟩, hmU hz0⟩
  have hmeet2 : ((U \ SMatteInterpolated mm.toRegion U) ∩ U).Nonempty := ⟨z, ⟨hz, hz1⟩, hz⟩
  obtain ⟨w, hw1, hw2⟩ :=
    hUconn (SMatteInterpolated mm.toRegion U) (U \ SMatteInterpolated mm.toRegion U)
      (isOpenRegion_smatteInterpolated hUopen mm)
      (isOpenRegion_not_smatteInterpolated hUopen mm)
      (fun t ht => by
        by_cases h : t ∈ SMatteInterpolated mm.toRegion U
        · exact Or.inl h
        · exact Or.inr ⟨ht, h⟩)
      hmeet hmeet2
  exact hw2.2 hw1
noncomputable def capList (r₀ : Rect) (l : List Rect) : Rect := l.foldr Rect.cap r₀
theorem mem_capList {r₀ : Rect} : ∀ (l : List Rect) {z : Point},
    z ∈ (capList r₀ l).toRegion ↔ z ∈ r₀.toRegion ∧ ∀ r ∈ l, z ∈ r.toRegion := by
  intro l
  induction l with
  | nil => intro z; simp [capList]
  | cons a t ih =>
    intro z
    have hstep : capList r₀ (a :: t) = Rect.cap a (capList r₀ t) := rfl
    rw [hstep, Rect.mem_cap, ih]
    constructor
    · rintro ⟨ha, h0, hall⟩
      refine ⟨h0, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ha
      · exact hall r hr
    · rintro ⟨h0, hall⟩
      exact ⟨hall a (by simp), h0, fun r hr => hall r (by simp [hr])⟩
def emptyGRect : GRect := ⟨0, 0, 0, 0⟩
theorem notMem_emptyGRect (p : GPoint) : p ∉ emptyGRect.toRegion := by
  simp only [emptyGRect, GRect.mem_toRegion]
  omega
theorem not_proper_emptyGRect : ¬ emptyGRect.Proper := by
  simp [emptyGRect, GRect.Proper, GRect.area, GRect.width, GRect.height, zwidth]
theorem mem_iterate_refineRect : ∀ (n : ℕ) (r : GRect) (p : GPoint),
    p ∈ (refineRect^[n] r).toRegion ↔ halfg^[n] p ∈ r.toRegion := by
  intro n
  induction n with
  | zero => intro r p; simp
  | succ n ih =>
    intro r p
    rw [Function.iterate_succ_apply' refineRect n r, mem_refineRect, ih,
      Function.iterate_succ_apply]
theorem proper_iterate_refineRect : ∀ (n : ℕ) (r : GRect),
    (refineRect^[n] r).Proper ↔ r.Proper := by
  intro n
  induction n with
  | zero => intro r; simp
  | succ n ih => intro r; rw [Function.iterate_succ_apply, ih, proper_refineRect]
theorem eq_of_mem_same (hm : PlainMap m₀) {Nr : ℕ} {mr : Fin Nr → Point}
    (hmr : MrProper m₀ mr) {w : Point} {i j : Fin Nr}
    (hi : mr i ∈ m₀ w) (hj : mr j ∈ m₀ w) : i = j :=
  (hmr i).2 j (hm.trans _ _ (hm.symm _ _ hi) hj)
theorem not_three_closures (hm : PlainMap m₀) {Nr : ℕ} {mr : Fin Nr → Point}
    (hmr : MrProper m₀ mr) {z : Point} (hz : z ∈ notCorner m₀)
    {i j l : Fin Nr} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hi : z ∈ regionClosure (m₀ (mr i))) (hj : z ∈ regionClosure (m₀ (mr j)))
    (hl : z ∈ regionClosure (m₀ (mr l))) : False := by
  obtain ⟨f, hf⟩ := hz
  have key : ∀ a : Fin Nr, z ∈ regionClosure (m₀ (mr a)) → ∃ k < 2, mr a ∈ m₀ (f k) := by
    intro a ha
    obtain ⟨k, hk2, hk⟩ := hf (mr a) ⟨(hmr a).1, ha⟩
    exact ⟨k, hk2, hk.1⟩
  obtain ⟨ki, hki2, hki⟩ := key i hi
  obtain ⟨kj, hkj2, hkj⟩ := key j hj
  obtain ⟨kl, hkl2, hkl⟩ := key l hl
  have hcase : ki = kj ∨ ki = kl ∨ kj = kl := by omega
  rcases hcase with h | h | h
  · exact hij (eq_of_mem_same hm hmr hki (h ▸ hkj))
  · exact hil (eq_of_mem_same hm hmr hki (h ▸ hkl))
  · exact hjl (eq_of_mem_same hm hmr hkj (h ▸ hkl))
theorem adjIndex_eq_of_incident {Nr : ℕ} {e f : AdjIndex Nr}
    (h1 : e.Incident f.fst) (h2 : e.Incident f.snd) : e = f := by
  have hf := f.lt
  have he := e.lt
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h1 ▸ h2 ▸ hf) (lt_irrefl _)
  · exact AdjIndex.ext' h1.symm h2.symm
  · exact absurd (lt_trans (h1 ▸ hf) (h2 ▸ he)) (lt_irrefl _)
  · exact absurd (h1 ▸ h2 ▸ hf) (lt_irrefl _)
def ABMrProper (m₀ : PlaneMap) {Nr : ℕ} (mr : Fin Nr → Point) (b : SRect)
    (e : AdjIndex Nr) (i : Fin Nr) : Prop :=
  b.rect.Proper →
    (e.Incident i → (b.inset.toRegion ∩ m₀ (mr i)).Nonempty) ∧
      ((b.toRegion ∩ m₀ (mr i)).Nonempty → e.Incident i)
def MrAdj (m₀ : PlaneMap) {Nr : ℕ} (mr : Fin Nr → Point) (e : AdjIndex Nr) : Prop :=
  Adjacent m₀ (mr e.fst) (mr e.snd)
theorem exists_adjbox (hm : SimpleMap m₀) {Nr : ℕ} {mr : Fin Nr → Point}
    (hmr : MrProper m₀ mr) :
    ∃ (s : ℕ) (ab : AdjBox Nr), ABProper ab ∧
      (∀ (e : AdjIndex Nr) (i : Fin Nr), ABMrProper m₀ mr ⟨s, ab e⟩ e i) ∧
      (∀ e : AdjIndex Nr, MrAdj m₀ mr e → (ab e).Proper) := by
  classical
  have hap0 : ∀ e : AdjIndex Nr, ∃ z : Point,
      MrAdj m₀ mr e → z ∈ notCorner m₀ ∩ border m₀ (mr e.fst) (mr e.snd) := by
    intro e
    by_cases h : MrAdj m₀ mr e
    · obtain ⟨z, hz⟩ := h.2
      exact ⟨z, fun _ => hz⟩
    · exact ⟨(0, 0), fun hc => absurd hc h⟩
  choose ap hap using hap0
  have harr0 : ∀ (e : AdjIndex Nr) (i : Fin Nr), ∃ r : Rect, ap e ∈ r.toRegion ∧
      (MrAdj m₀ mr e → (r.toRegion ∩ regionClosure (m₀ (mr i))).Nonempty → e.Incident i) := by
    intro e i
    by_cases harc : MrAdj m₀ mr e
    · by_cases hinc : e.Incident i
      · exact ⟨sepRect (ap e) (ap e), mem_sepRect _ _, fun _ _ => hinc⟩
      · by_cases hex : ∃ r : Rect, ap e ∈ r.toRegion ∧
            ((r.toRegion ∩ regionClosure (m₀ (mr i))).Nonempty → e.Incident i)
        · obtain ⟨r, h1, h2⟩ := hex
          exact ⟨r, h1, fun _ => h2⟩
        · exfalso
          have hcl : ap e ∈ regionClosure (m₀ (mr i)) := by
            intro U hUopen hapU
            by_contra hnon
            obtain ⟨r, hzr, hrU⟩ := hUopen (ap e) hapU
            refine hex ⟨r, hzr, fun hmeet => ?_⟩
            obtain ⟨v, hvr, hvcl⟩ := hmeet
            exact absurd (hvcl U hUopen (hrU hvr)) hnon
          have habe := hap e harc
          rw [AdjIndex.Incident, not_or] at hinc
          exact not_three_closures hm.plain hmr habe.1 hinc.1 hinc.2 e.fst_ne_snd hcl
            habe.2.1 habe.2.2
    · exact ⟨sepRect (ap e) (ap e), mem_sepRect _ _, fun hc => absurd hc harc⟩
  choose arr harr1 harr2 using harr0
  set ar0 : AdjIndex Nr → Rect := fun e =>
    capList (sepRect (ap e) (ap e)) ((Finset.univ : Finset (Fin Nr)).toList.map (arr e))
    with har0
  set ar : AdjIndex Nr → Rect := fun e => capList (ar0 e)
    ((Finset.univ : Finset (AdjIndex Nr)).toList.map fun f => sepRect (ap f) (ap e)) with har
  have hape : ∀ e, ap e ∈ (ar e).toRegion := by
    intro e
    refine mem_capList _ |>.mpr ⟨mem_capList _ |>.mpr ⟨mem_sepRect _ _, ?_⟩, ?_⟩
    · intro r hr
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
      exact harr1 e i
    · intro r hr
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp hr
      exact mem_sepRect _ _
  have harsub : ∀ (e : AdjIndex Nr) (i : Fin Nr), (ar e).toRegion ⊆ (arr e i).toRegion := by
    intro e i v hv
    exact (mem_capList _ |>.mp ((mem_capList _ |>.mp hv).1)).2 _
      (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ i)))
  have harsep : ∀ e f : AdjIndex Nr,
      (ar e).toRegion ⊆ (sepRect (ap f) (ap e)).toRegion := by
    intro e f v hv
    exact (mem_capList _ |>.mp hv).2 _
      (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ f)))
  have harinj : ∀ e f : AdjIndex Nr, MrAdj m₀ mr e → MrAdj m₀ mr f →
      ((ar e).toRegion ∩ (ar f).toRegion).Nonempty → e = f := by
    rintro e f he hf ⟨v, hve, hvf⟩
    have hpeq : ap f = ap e := meet_sepRect ⟨v, harsep e f hve, harsep f e hvf⟩
    have h1 : e.Incident f.fst :=
      harr2 e f.fst he ⟨ap e, harsub e f.fst (hape e), hpeq ▸ (hap f hf).2.1⟩
    have h2 : e.Incident f.snd :=
      harr2 e f.snd he ⟨ap e, harsub e f.snd (hape e), hpeq ▸ (hap f hf).2.2⟩
    exact adjIndex_eq_of_incident h1 h2
  choose b0 hb0i hb0r using fun e : AdjIndex Nr => approx_rect (hape e)
  set S := (∑ e : AdjIndex Nr, (b0 e).scale) + 1 with hSdef
  have hle : ∀ e : AdjIndex Nr, (b0 e).scale + 1 ≤ S := by
    intro e
    have h := Finset.single_le_sum (f := fun e : AdjIndex Nr => (b0 e).scale)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
    omega
  set u : AdjIndex Nr → ℕ := fun e => S - 1 - (b0 e).scale with hudef
  have hSu : ∀ e : AdjIndex Nr, (refineSRect (u e + 1) (b0 e)).scale = S := by
    intro e
    have h := hle e
    simp only [refineSRect, hudef]
    omega
  set ab : AdjBox Nr := fun e =>
    if MrAdj m₀ mr e then (refineSRect (u e + 1) (b0 e)).rect else emptyGRect with habdef
  have habe : ∀ e : AdjIndex Nr, MrAdj m₀ mr e →
      (⟨S, ab e⟩ : SRect) = refineSRect (u e + 1) (b0 e) := by
    intro e he
    have h1 : ab e = (refineSRect (u e + 1) (b0 e)).rect := by
      simp [habdef, he]
    rw [h1, ← hSu e]
  have harc_of : ∀ e : AdjIndex Nr, (ab e).Proper → MrAdj m₀ mr e := by
    intro e hp
    by_contra h
    have h1 : ab e = emptyGRect := by simp [habdef, h]
    rw [h1] at hp
    exact not_proper_emptyGRect hp
  have hb0proper : ∀ e : AdjIndex Nr, (b0 e).rect.Proper := by
    intro e
    obtain ⟨p, _, hpi⟩ := hb0i e
    exact (GRect.proper_iff_nonempty _).mpr ⟨p, GRect.mem_of_mem_inset hpi⟩
  have habproper : ∀ e : AdjIndex Nr, MrAdj m₀ mr e → (ab e).Proper := by
    intro e he
    have h1 : ab e = (refineSRect (u e + 1) (b0 e)).rect := by
      simp [habdef, he]
    rw [h1]
    exact (proper_iterate_refineRect _ _).mpr (hb0proper e)
  have habregion : ∀ e : AdjIndex Nr, MrAdj m₀ mr e →
      (⟨S, ab e⟩ : SRect).toRegion ⊆ (ar e).toRegion := by
    intro e he
    rw [habe e he, toRegion_refineSRect]
    exact hb0r e
  refine ⟨S, ab, ?_, ?_, habproper⟩
  ·
    intro e f p hpe hpf
    have hae : MrAdj m₀ mr e := by
      by_contra h
      have h1 : ab e = emptyGRect := by simp [habdef, h]
      rw [h1] at hpe
      exact notMem_emptyGRect p hpe
    have haf : MrAdj m₀ mr f := by
      by_contra h
      have h1 : ab f = emptyGRect := by simp [habdef, h]
      rw [h1] at hpf
      exact notMem_emptyGRect p hpf
    refine harinj e f hae haf ⟨scalePoint S p, habregion e hae ?_, habregion f haf ?_⟩
    · exact memApprox_scalePoint.mpr hpe
    · exact memApprox_scalePoint.mpr hpf
  ·
    intro e i hprop
    have hae : MrAdj m₀ mr e := harc_of e hprop
    constructor
    · intro hinc
      have hcl : ap e ∈ regionClosure (m₀ (mr i)) := by
        rcases hinc with rfl | rfl
        · exact (hap e hae).2.1
        · exact (hap e hae).2.2
      have h2 : ap e ∈ memApprox ((b0 e).scale + 1)
          (refineRect ((b0 e).rect.inset)).toRegion := by
        rw [toRegion_refineRect, memApprox_refine]
        exact hb0i e
      obtain ⟨p, hp, hpr⟩ := h2
      rw [refine_inset] at hpr
      obtain ⟨r, hzr, hrsub⟩ := rect_approx hp
      obtain ⟨v, hvm, hvr⟩ := hcl r.toRegion (isOpenRegion_rect r) hzr
      obtain ⟨c, hc, hcl'⟩ := hrsub hvr
      have hcin : c ∈ ((refineRect (b0 e).rect).inset).toRegion :=
        (GRect.mem_inset_iff _ p).mp hpr (ltouch_subset_gtouch p hcl')
      have hv1 : v ∈ (refineSRect 1 (b0 e)).inset.toRegion := by
        refine ⟨c, hc, ?_⟩
        simpa only [refineSRect, Function.iterate_one, SRect.inset] using hcin
      have hv2 : v ∈ (refineSRect (u e) (refineSRect 1 (b0 e))).inset.toRegion :=
        inset_refineSRect (u e) _ hv1
      rw [← refineSRect_add] at hv2
      rw [habe e hae]
      exact ⟨v, hv2, hvm⟩
    · rintro ⟨v, hvb, hvm⟩
      exact harr2 e i hae
        ⟨v, harsub e i (habregion e hae hvb), subset_regionClosure _ hvm⟩
private theorem exists_base_smatte {U : Region} (hU : IsOpenRegion U) {z : Point}
    (hz : z ∈ U) : ∃ w : SMatte, w.toRegion ⊆ U := by
  obtain ⟨r, hzr, hrsub⟩ := hU z hz
  obtain ⟨b, hbi, hbr⟩ := approx_rect hzr
  obtain ⟨p, _, hpi⟩ := hbi
  refine ⟨⟨b.scale, pointMatte p⟩, ?_⟩
  rintro t ⟨q, hq, hqd⟩
  have hqp : q = p := Finset.mem_singleton.mp hqd
  exact hrsub (hbr ⟨q, hq, hqp ▸ GRect.mem_of_mem_inset hpi⟩)
theorem exists_smatte (hm : SimpleMap m₀) {Nr : ℕ} {mr : Fin Nr → Point}
    (hmr : MrProper m₀ mr) {s : ℕ} {ab : AdjBox Nr}
    (habP : ∀ (e : AdjIndex Nr) (i : Fin Nr), ABMrProper m₀ mr ⟨s, ab e⟩ e i) :
    ∃ (t : ℕ) (cm : Fin Nr → Matte), ∀ i : Fin Nr,
      (⟨t, cm i⟩ : SMatte).toRegion ⊆ m₀ (mr i) ∧
        ∀ e : AdjIndex Nr, e.Incident i → (ab e).Proper →
          ((⟨t, cm i⟩ : SMatte).toRegion ∩ (⟨s, ab e⟩ : SRect).inset.toRegion).Nonempty := by
  classical
  have hstep : ∀ (i : Fin Nr) (E : List (AdjIndex Nr)), ∃ w : SMatte,
      w.toRegion ⊆ m₀ (mr i) ∧ ∀ e ∈ E, e.Incident i → (ab e).Proper →
        (w.toRegion ∩ (⟨s, ab e⟩ : SRect).inset.toRegion).Nonempty := by
    intro i E
    induction E with
    | nil =>
      obtain ⟨w, hw⟩ := exists_base_smatte (hm.isOpen (mr i)) (hmr i).1
      exact ⟨w, hw, by simp⟩
    | cons e E ih =>
      obtain ⟨w, hwsub, hwE⟩ := ih
      by_cases hinc : e.Incident i
      · by_cases hprop : (ab e).Proper
        · obtain ⟨z, hz1, hz2⟩ := ((habP e i hprop).1 hinc)
          obtain ⟨w1, hw1z, hw1m, hw1U⟩ :=
            connected_matte (hm.isOpen (mr i)) (hm.isConnected (mr i)) hwsub hz2
          refine ⟨w1, hw1U, fun f hf hfi hfp => ?_⟩
          rcases List.mem_cons.mp hf with rfl | hf
          · exact ⟨z, hw1z, hz1⟩
          · obtain ⟨v, hv1, hv2⟩ := hwE f hf hfi hfp
            exact ⟨v, hw1m hv1, hv2⟩
        · refine ⟨w, hwsub, fun f hf hfi hfp => ?_⟩
          rcases List.mem_cons.mp hf with rfl | hf
          · exact absurd hfp hprop
          · exact hwE f hf hfi hfp
      · refine ⟨w, hwsub, fun f hf hfi hfp => ?_⟩
        rcases List.mem_cons.mp hf with rfl | hf
        · exact absurd hfi hinc
        · exact hwE f hf hfi hfp
  choose w hwsub hwmeet using
    fun i : Fin Nr => hstep i (Finset.univ : Finset (AdjIndex Nr)).toList
  set T := ∑ i : Fin Nr, (w i).scale with hTdef
  have hle : ∀ i : Fin Nr, (w i).scale ≤ T :=
    fun i => Finset.single_le_sum (f := fun i : Fin Nr => (w i).scale)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  set v : Fin Nr → ℕ := fun i => T - (w i).scale with hvdef
  have hTv : ∀ i : Fin Nr, (refineSMatte (v i) (w i)).scale = T := by
    intro i
    have h := hle i
    simp only [refineSMatte, hvdef]
    omega
  have hcm : ∀ i : Fin Nr, (⟨T, (refineSMatte (v i) (w i)).matte⟩ : SMatte)
      = refineSMatte (v i) (w i) := by
    intro i
    rw [← hTv i]
  refine ⟨T, fun i => (refineSMatte (v i) (w i)).matte, fun i => ?_⟩
  rw [hcm i, toRegion_refineSMatte]
  exact ⟨hwsub i, fun e hei hep =>
    hwmeet i e (Finset.mem_toList.mpr (Finset.mem_univ e)) hei hep⟩
theorem Adjacent.symm' (hm : PlainMap m₀) {z t : Point} (h : Adjacent m₀ z t) :
    Adjacent m₀ t z := by
  refine ⟨fun hc => h.1 (hm.symm _ _ hc), ?_⟩
  obtain ⟨u, hu1, hu2⟩ := h.2
  exact ⟨u, hu1, hu2.2, hu2.1⟩
def colorOfNat : ℕ → Color
  | 0 => Color.c0
  | 1 => Color.c1
  | 2 => Color.c2
  | _ => Color.c3
def natOfColor : Color → ℕ
  | Color.c0 => 0
  | Color.c1 => 1
  | Color.c2 => 2
  | Color.c3 => 3
theorem colorOfNat_natOfColor (c : Color) : colorOfNat (natOfColor c) = c := by
  cases c <;> rfl
theorem natOfColor_lt (c : Color) : natOfColor c < 4 := by cases c <;> decide
theorem discretize (m : PlaneMap) (hm : FiniteSimpleMap m) :
    ∃ (E : Type) (_ : Finite E) (G : Hypermap E),
      G.PlanarBridgeless ∧ (G.FourColorable → ColorableWith 4 m) := by
  classical
  obtain ⟨Nr, mr, hmr, hmrcov⟩ := exists_map_repr hm.simple.plain hm.finite
  obtain ⟨s, ab, habP, habmr, habadj⟩ := exists_adjbox hm.simple hmr
  obtain ⟨t, cm, hcmP⟩ := exists_smatte hm.simple hmr habmr
  set SS := s + t with hSS
  set abG : AdjBox Nr := fun e => refineRect^[t] (ab e) with habG
  set cmG : CMatte Nr := fun i => refineMatte^[s] (cm i) with hcmG
  have habSR : ∀ e : AdjIndex Nr, (⟨SS, abG e⟩ : SRect) = refineSRect t ⟨s, ab e⟩ := fun _ => rfl
  have hcmSM : ∀ i : Fin Nr, (⟨SS, cmG i⟩ : SMatte) = refineSMatte s ⟨t, cm i⟩ := by
    intro i
    simp only [hSS, hcmG, refineSMatte, SMatte.mk.injEq]
    exact ⟨Nat.add_comm s t, trivial⟩
  have habproper : ∀ e : AdjIndex Nr, (abG e).Proper ↔ (ab e).Proper := by
    intro e; rw [habG]; exact proper_iterate_refineRect t (ab e)
  have hABP : ABProper abG := by
    intro e f p hpe hpf
    rw [habG] at hpe hpf
    exact habP e f (halfg^[t] p) ((mem_iterate_refineRect t (ab e) p).mp hpe)
      ((mem_iterate_refineRect t (ab f) p).mp hpf)
  have hcmsub : ∀ i : Fin Nr, (⟨SS, cmG i⟩ : SMatte).toRegion ⊆ m (mr i) := by
    intro i
    rw [hcmSM i, toRegion_refineSMatte]
    exact (hcmP i).1
  have hCMP : CMProper cmG := by
    rintro i j ⟨p, hpi, hpj⟩
    have hzi : scalePoint SS p ∈ m (mr i) := hcmsub i (memApprox_scalePoint.mpr hpi)
    have hzj : scalePoint SS p ∈ m (mr j) := hcmsub j (memApprox_scalePoint.mpr hpj)
    exact eq_of_mem_same hm.simple.plain hmr (hm.simple.plain.symm _ _ hzi)
      (hm.simple.plain.symm _ _ hzj)
  have habmr2 : ∀ (e : AdjIndex Nr) (i : Fin Nr), ABMrProper m mr ⟨SS, abG e⟩ e i := by
    intro e i hprop
    have hp0 : (ab e).Proper := (habproper e).mp hprop
    refine ⟨fun hinc => ?_, fun hmeet => ?_⟩
    · obtain ⟨z, hz1, hz2⟩ := (habmr e i hp0).1 hinc
      exact ⟨z, by rw [habSR e]; exact inset_refineSRect t _ hz1, hz2⟩
    · refine (habmr e i hp0).2 ?_
      obtain ⟨z, hz1, hz2⟩ := hmeet
      rw [habSR e, toRegion_refineSRect] at hz1
      exact ⟨z, hz1, hz2⟩
  have hABCM : ∀ (e : AdjIndex Nr) (i : Fin Nr), ABCMProper abG cmG e i := by
    intro e i hprop
    have hp0 : (ab e).Proper := (habproper e).mp hprop
    refine ⟨fun hinc => ?_, fun hmeet => ?_⟩
    · obtain ⟨z, hz1, hz2⟩ := (hcmP i).2 e hinc hp0
      obtain ⟨p, hp, hpd⟩ := (by rw [hcmSM i, toRegion_refineSMatte]; exact hz1 :
        z ∈ (⟨SS, cmG i⟩ : SMatte).toRegion)
      obtain ⟨q, hq, hqi⟩ := (by rw [habSR e]; exact inset_refineSRect t _ hz2 :
        z ∈ (⟨SS, abG e⟩ : SRect).inset.toRegion)
      exact ⟨p, hpd, (approxPoint_inj hq hp) ▸ hqi⟩
    · obtain ⟨p, hpd, hpr⟩ := hmeet
      refine (habmr2 e i hprop).2 ⟨scalePoint SS p, memApprox_scalePoint.mpr hpr, ?_⟩
      exact hcmsub i (memApprox_scalePoint.mpr hpd)
  obtain ⟨D, hD, G, hplanar, hbridge, hcolor⟩ := exists_grid_map hABP hCMP hABCM
  refine ⟨D, hD, G, ⟨hplanar, hbridge⟩, fun hfc => ?_⟩
  obtain ⟨k0, hk0⟩ := hcolor hfc
  have hkey : ∀ i j : Fin Nr, Adjacent m (mr i) (mr j) → i ≠ j → k0 i ≠ k0 j := by
    intro i j hadj hne
    have hpr : ∀ e : AdjIndex Nr, MrAdj m mr e → (abG e).Proper :=
      fun e he => (habproper e).mpr (habadj e he)
    rcases lt_or_gt_of_ne hne with h | h
    · exact hk0 ⟨i, j, h⟩ (hpr ⟨i, j, h⟩ hadj)
    · exact (hk0 ⟨j, i, h⟩ (hpr ⟨j, i, h⟩ (Adjacent.symm' hm.simple.plain hadj))).symm
  set kk : PlaneMap :=
    fun z => {u | ∃ i : Fin Nr, z ∈ m (mr i) ∧ ∃ j : Fin Nr, u ∈ m (mr j) ∧ k0 i = k0 j}
    with hkkdef
  have hmemkk : ∀ z u : Point, u ∈ kk z ↔
      ∃ i : Fin Nr, z ∈ m (mr i) ∧ ∃ j : Fin Nr, u ∈ m (mr j) ∧ k0 i = k0 j :=
    fun _ _ => Iff.rfl
  have hplain : PlainMap kk := by
    constructor
    · rintro z u ⟨i, hzi, j, huj, hij⟩
      exact ⟨j, huj, i, hzi, hij.symm⟩
    · rintro z u ⟨i, hzi, j, huj, hij⟩ y ⟨a, hua, b, hyb, hab⟩
      have hja : j = a := eq_of_mem_same hm.simple.plain hmr
        (hm.simple.plain.symm _ _ huj) (hm.simple.plain.symm _ _ hua)
      exact ⟨i, hzi, b, hyb, by rw [hij, hja, hab]⟩
  refine ⟨kk, ⟨hplain, ?_, ?_, ?_⟩, ?_⟩
  · rintro z ⟨i, hzi, -⟩
    exact hm.simple.plain.mem_cover_right hzi
  · rintro z u hzu
    obtain ⟨i, hzi⟩ := hmrcov z (hm.simple.plain.mem_cover_left hzu)
    exact ⟨i, hzi, i, hm.simple.plain.trans _ _ hzi hzu, rfl⟩
  · rintro z u hadj ⟨i, hzi, j, huj, hij⟩
    have hne : i ≠ j := by
      rintro rfl
      exact hadj.1 (hm.simple.plain.trans _ _ (hm.simple.plain.symm _ _ hzi) huj)
    refine hkey i j ⟨fun hc => hne ((hmr i).2 j hc), ?_⟩ hne hij
    obtain ⟨y, hy1, hy2⟩ := hadj.2
    refine ⟨y, hy1, ?_, ?_⟩
    · have h := hy2.1
      rwa [hm.simple.plain.region_eq hzi] at h
    · have h := hy2.2
      rwa [hm.simple.plain.region_eq huj] at h
  · have hpick : ∀ c : Color, ∃ p : Point, (∃ i : Fin Nr, k0 i = c) →
        ∃ a : Fin Nr, p = mr a ∧ k0 a = c := by
      intro c
      by_cases h : ∃ i : Fin Nr, k0 i = c
      · obtain ⟨i, hi⟩ := h
        exact ⟨mr i, fun _ => ⟨i, rfl, hi⟩⟩
      · exact ⟨(0, 0), fun hc => absurd hc h⟩
    choose pick hpick using hpick
    refine ⟨fun n => pick (colorOfNat n), fun z hz => ?_⟩
    obtain ⟨i, hzi, -⟩ := hz
    obtain ⟨a, hpa, hka⟩ := hpick (colorOfNat (natOfColor (k0 i)))
      ⟨i, by rw [colorOfNat_natOfColor]⟩
    refine ⟨natOfColor (k0 i), natOfColor_lt _, ?_⟩
    simp only [hpa]
    rw [colorOfNat_natOfColor] at hka
    exact ⟨a, (hmr a).1, i, hzi, hka⟩
end FourColor
end


open FourColor

theorem OMA.solution : OMA.R_mo_161287_R3.H2 := by
  rintro n G q m ⟨hq,hs,ht,ho,hfin,ha⟩
  have hm : FiniteSimpleMap m :=
    ⟨⟨⟨hs,ht⟩,fun z => (isOpenRegion_iff _).mpr (ho z).1,
        fun z => isConnectedRegion_of_isPreconnected (ho z).2⟩,hfin⟩
  obtain ⟨D,inst,M,hM,transfer⟩ := discretize m hm
  letI : Fintype D := @Fintype.ofFinite D inst
  have eu : M.EulerLhs = M.EulerRhs := by
    have h := M.evenGenus
    unfold Hypermap.EvenGenus at h
    rwa [show M.genus = 0 from hM.planar, mul_zero, zero_add] at h
  refine ⟨D,inst,M.edge,M.node,M.face,⟨M.node_face_edge,?_,hM.bridgeless⟩,?_⟩
  · rw [Nat.add_comm (Nat.card D), Nat.add_assoc]
    exact eu
  rintro ⟨k,he,hf⟩
  let eqv : Fin 4 ≃ Color := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]
    decide)
  obtain ⟨u,hu,g,hg⟩ := transfer ⟨eqv ∘ k,fun x => eqv.injective.ne (he x),
    fun x => congrArg eqv (hf x)⟩
  have h (a : Fin n) : ∃ i : Fin 4, q a ∈ u (g i.val) := by
    obtain ⟨i,hi,hi'⟩ := hg _ (hu.consistent _ (hq a))
    exact ⟨⟨i,hi⟩,hi'⟩
  choose c hc using h
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro a b hab heq
  obtain ⟨hne,z,⟨w,hw⟩,hz,hz'⟩ := ha a b hab
  have hAdj : Adjacent m (q a) (q b) := by
    refine ⟨hne,z,⟨w,?_⟩,by rwa [regionClosure_eq],by rwa [regionClosure_eq]⟩
    rintro y ⟨hy,hy'⟩
    rw [regionClosure_eq] at hy'
    obtain ⟨i,hi,hi',hi''⟩ := hw y ⟨hy,hy'⟩
    exact ⟨i,hi,hi',by rwa [regionClosure_eq]⟩
  apply hu.adjacent _ _ hAdj
  have hqa := hc a
  rw [heq] at hqa
  exact hu.plain.trans _ _ (hu.plain.symm _ _ hqa) (hc b)
