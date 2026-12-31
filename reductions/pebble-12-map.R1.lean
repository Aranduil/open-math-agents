import OMAStatements.S_pebble_12_map
import Mathlib

-- Reduction pebble-12-map.R1 of A two-number map from twelve pebbles: do the numbers ever meet?
-- Credit: @thatoneguy006
-- Thanks to @yaosio for unguarded affine pullbacks and @damred for the inverse residue approach.

namespace OMA.R_pebble_12_map_R1

open OMA.S_pebble_12_map

/- Use integer coordinates with reflection T(x,y) = (-y,-x). The two generators
   below are T and A. The other original move is T A T. Each forbidden line
   includes its reflected orientation by allowing negative parameters. -/

/-- One more move from a return at time 0 mod 4. -/
def H1 : Prop :=
  ∀ p : ℤ, p % 8 = 3 ∨ p % 8 = 4 ∨ p % 8 = 6 →
    ¬ Relation.ReflTransGen (fun a b : ℤ × ℤ =>
      b = (-a.2, -a.1) ∨ b = (4*a.1-1, a.2-a.1)) (3, 1) (4*p-1, 20*p-7)

/-- Two moves in the same direction. -/
def H2 : Prop :=
  ∀ p : ℤ, p % 8 = 0 ∨ p % 8 = 3 ∨ p % 8 = 4 →
    ¬ Relation.ReflTransGen (fun a b : ℤ × ℤ =>
      b = (-a.2, -a.1) ∨ b = (4*a.1-1, a.2-a.1)) (3, 1) (4*p-1, 84*p-27)

/-- Two moves with a change of direction. -/
def H3 : Prop :=
  ∀ p : ℤ, p % 8 = 2 ∨ p % 8 = 3 ∨ p % 8 = 4 ∨ p % 8 = 7 →
    ¬ Relation.ReflTransGen (fun a b : ℤ × ℤ =>
      b = (-a.2, -a.1) ∨ b = (4*a.1-1, a.2-a.1)) (3, 1) (20*p+3, 36*p+5)

-- At every fourth move we have (x,y) = (3,1) mod 4. The last two moves
-- AA, BB, BA, AB force respectively one of the four congruences mod 32.
lemma afterReturn (h₁ : H1) (h₂ : H2) (h₃ : H3) (x y : ℤ)
    (hr : Relation.ReflTransGen (fun a b : ℤ × ℤ =>
      b = (-a.2, -a.1) ∨ b = (4*a.1-1, a.2-a.1)) (3, 1) (x,y))
    (hx : x % 4 = 3) (hy : y % 4 = 1)
    (hc : x % 32 = 11 ∨ y % 32 = 21 ∨ (x+4*y) % 32 = 19 ∨ (4*x+y) % 32 = 13) :
    y ≠ 5*x-2 ∧ y ≠ 21*x-6 ∧ 5*y ≠ 9*x-2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    let p := (x+1)/4
    have ex : x = 4*p-1 := by dsimp [p]; omega
    have ey : y = 20*p-7 := by omega
    rw [ex, ey] at hr
    exact h₁ p (by omega) hr
  · intro e
    let p := (x+1)/4
    have ex : x = 4*p-1 := by dsimp [p]; omega
    have ey : y = 84*p-27 := by omega
    rw [ex, ey] at hr
    exact h₂ p (by omega) hr
  · intro e
    let p := 2*((x+1)/4) - (y-1)/4 - 1
    have ex : x = 20*p+3 := by dsimp [p]; omega
    have ey : y = 36*p+5 := by omega
    rw [ex, ey] at hr
    exact h₃ p (by omega) hr

lemma avoid (h₁ : H1) (h₂ : H2) (h₃ : H3) (z : ℤ × ℤ)
    (hz : Relation.ReflTransGen (fun a b : ℤ × ℤ =>
      b = (-a.2, -a.1) ∨ b = (4*a.1-1, a.2-a.1)) (3, 1) z) :
    z.1 ≠ z.2 ∧ z.1 ≠ z.2+1 := by
  let safe (x y : ℤ) := x ≠ y ∧ x ≠ y+1
  -- At phase one record two additional inequalities for the following move.
  let good (x y : ℤ) :=
    (x % 4 = 3 ∧ y % 4 = 1 ∧
      (x % 32 = 11 ∨ y % 32 = 21 ∨ (x+4*y) % 32 = 19 ∨ (4*x+y) % 32 = 13)) ∨
    (((x % 4 = 3 ∧ y % 4 = 2) ∨ (x % 4 = 2 ∧ y % 4 = 1)) ∧
      safe x y ∧ safe (4*x-1) (y-x) ∧ safe (x-y) (4*y+1)) ∨
    (x % 4 = y % 4 ∧ x % 2 = 1 ∧ safe x y) ∨
    (((x % 4 = 3 ∧ y % 4 = 0) ∨ (x % 4 = 0 ∧ y % 4 = 1)) ∧
      (x % 8 = 3 ∨ y % 8 = 5))
  have inv : good z.1 z.2 := by
    induction hz with
    | refl => exact Or.inl ⟨by decide, by decide, Or.inr (Or.inr (Or.inr (by decide)))⟩
    | @tail a b ha hab ih =>
      rcases hab with rfl | rfl
      · change good (-a.2) (-a.1)
        rcases ih with h | h | h | h
        · left; omega
        · right; left; unfold safe at *; omega
        · right; right; left; unfold safe at *; omega
        · right; right; right; omega
      · change good (4*a.1-1) (a.2-a.1)
        rcases ih with ⟨hx, hy, hc⟩ | h | h | h
        · have ha' := afterReturn h₁ h₂ h₃ a.1 a.2 ha hx hy hc
          right; left; unfold safe; omega
        · right; right; left; exact ⟨by omega, by omega, h.2.2.1⟩
        · right; right; right; omega
        · left; omega
  rcases inv with h | h | h | h
  · omega
  · exact h.2.1
  · exact h.2.2
  · omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_pebble_12_map.main := by
  intro h₁ h₂ h₃
  let edge := fun a b : ℤ × ℤ =>
    b = (-a.2, -a.1) ∨ b = (4*a.1-1, a.2-a.1)
  have live (n : ℕ) : ∃ u v : ℕ, run n = some (u,v) ∧ 2 ≤ u ∧ 1 ≤ v ∧
      Relation.ReflTransGen edge (3,1) (↑u,↑v) := by
    induction n with
    | zero => exact ⟨3, 1, rfl, by decide, by decide, .refl⟩
    | succ n ih =>
      obtain ⟨u, v, e, hu, hv, hr⟩ := ih
      rw [run, e]
      change ∃ a b : ℕ, step (u,v) = some (a,b) ∧ _
      by_cases h : u < v
      · refine ⟨4*u-1, v-u, by simp [step, h], by omega, by omega, ?_⟩
        apply hr.tail
        right
        exact Prod.ext (by dsimp; omega) (by dsimp; omega)
      · have hs := avoid h₁ h₂ h₃ _ hr
        change (u : ℤ) ≠ v ∧ (u : ℤ) ≠ (v : ℤ)+1 at hs
        have h' : v+1 < u := by omega
        refine ⟨u-v, 4*v+1, by simp [step, h, h'], by omega, by omega, ?_⟩
        have ht : Relation.ReflTransGen edge (3,1) (-(v : ℤ), -(u : ℤ)) :=
          hr.tail (Or.inl rfl)
        have ha : Relation.ReflTransGen edge (3,1) (4*(-(v : ℤ))-1, -(u : ℤ)-(-(v : ℤ))) :=
          ht.tail (Or.inr rfl)
        apply ha.tail
        left
        exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  intro n
  obtain ⟨u, v, e, _⟩ := live n
  rw [e]
  exact Option.some_ne_none _

end OMA.R_pebble_12_map_R1
