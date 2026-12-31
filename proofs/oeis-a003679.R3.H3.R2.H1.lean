import OMAReductions.R_oeis_a003679_R3_H3_R2

/-!
# Extracting an Eisenstein norm from a modular root

Credit: @retiredrats
Source: https://oeis.org/A003679
A related pigeonhole argument for a different form is due to @StarrySky123123
in https://github.com/lefttosolve2/open-math-agents/pull/371494 .

Use a (floor(sqrt d)+1)-by-(floor(sqrt d)+1) box and the map (i,j) ↦ i+w*j.
The norm of a nontrivial difference is a multiple of d in (0,3d].
The middle multiple 2d cannot be a norm modulo 4 because d is odd.
Equality at the top forces the first coordinate to have square d.
-/

namespace Norm3679

private theorem pair (d w : ℕ) (hd : 0 < d) (hw : d ∣ w^2+w+1) :
    ∃ X Y : ℤ, (X ≠ 0 ∨ Y ≠ 0) ∧ X^2 ≤ (d:ℤ) ∧ Y^2 ≤ (d:ℤ) ∧
      (d:ℤ) ∣ X^2+X*Y+Y^2 := by
  let : NeZero d := ⟨hd.ne'⟩
  let r := d.sqrt
  let F : Fin (r+1) × Fin (r+1) → ZMod d := fun t => t.1.val + (w : ZMod d)*t.2.val
  have more : Fintype.card (ZMod d) < Fintype.card (Fin (r+1) × Fin (r+1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin, ← sq]
    exact Nat.lt_succ_sqrt' d
  obtain ⟨⟨i,j⟩,⟨k,l⟩,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt F more
  let X := (k.val : ℤ) - i.val
  let Y := (j.val : ℤ) - l.val
  have bound (a b : Fin (r+1)) : ((a.val:ℤ)-b.val)^2 ≤ d := by
    have h : (r:ℤ)^2 ≤ d := by exact_mod_cast Nat.sqrt_le' d
    have h₁ : 0 ≤ (r:ℤ) + ((a.val:ℤ)-b.val) := by omega
    have h₂ : 0 ≤ (r:ℤ) - ((a.val:ℤ)-b.val) := by omega
    linarith only [h, mul_nonneg h₁ h₂]
  refine ⟨X,Y,?_,bound _ _,bound _ _,?_⟩
  · by_contra! h
    dsimp [X,Y] at h
    exact ne (Prod.ext (Fin.ext (show i.val = k.val by omega)) (Fin.ext (show j.val = l.val by omega)))
  · have he : (X : ZMod d) = (w : ZMod d) * (Y : ZMod d) := by
      dsimp [X,Y]
      push_cast
      dsimp [F] at e
      linear_combination -e
    have hw' := (ZMod.natCast_eq_zero_iff _ d).mpr hw
    push_cast at hw'
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [he]
    linear_combination (Y : ZMod d)^2 * hw'

private theorem notTwo (d w : ℕ) (hw : d ∣ w^2+w+1) (x y : ℤ) :
    x^2+x*y+y^2 ≠ 2*(d:ℤ) := by
  have odd : ¬ 2 ∣ d := by
    intro h
    have he := (ZMod.natCast_eq_zero_iff _ 2).mpr (dvd_trans h hw)
    push_cast at he
    exact (by decide : ∀ a : ZMod 2, a^2+a+1 ≠ 0) w he
  have nd : (d:ZMod 4) ≠ 0 ∧ (d:ZMod 4) ≠ 2 := by
    have he : d%4 = 1 ∨ d%4 = 3 := by omega
    rcases he with h|h
    · have hh : (d:ZMod 4) = (1:ℕ) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
      rw [hh]; decide
    · have hh : (d:ZMod 4) = (3:ℕ) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
      rw [hh]; decide
  intro h
  have hh := congrArg (fun t : ℤ => (t : ZMod 4)) h
  push_cast at hh
  exact (by decide : ∀ a b c : ZMod 4, (c ≠ 0 ∧ c ≠ 2) → a^2 + a*b + b^2 ≠ 2*c) x y d nd hh

end Norm3679

open Norm3679

theorem OMA.solution : OMA.R_oeis_a003679_R3_H3_R2.H1 := by
  intro d w hd hw
  obtain ⟨x,y,h,hx,hy,k,e⟩ := pair d w hd hw
  have pos : 0 < x^2+x*y+y^2 := by
    rcases h with h|h
    · linarith only [sq_pos_of_ne_zero h, sq_nonneg (x+2*y)]
    · linarith only [sq_pos_of_ne_zero h, sq_nonneg (2*x+y)]
  have up : x^2+x*y+y^2 ≤ 3*(d:ℤ) := by linarith only [hx,hy,sq_nonneg (x-y)]
  have h₁ : 1 ≤ k := by
    by_contra! h'
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (d:ℤ) by omega) (show k ≤ 0 by omega)
    omega
  have h₃ : k ≤ 3 := by
    by_contra! h'
    nlinarith [show (0:ℤ)<d by omega]
  interval_cases k
  · exact ⟨x,y,by linarith⟩
  · exact (notTwo d w hw x y (by linarith)).elim
  · exact ⟨x,0,by linarith only [e, hx, hy, sq_nonneg (x-y)]⟩
