import OMAReductions.R_oeis_a322049_c2_R1_H1_R1
import Mathlib

/-!
Reduction oeis-a322049-c2.R1.H1.R1.H3.R1 of step oeis-a322049-c2.R1.H1.R1.H3
Credit: @Zihanbubu
Source of the board and its reflection lemmas: @GuillaumeBAUD-coder
(#399975), @Valdemar1703 (#406273), with prior credits there.
A pre-dyadic octant is split at y=m and x-y=m. Each part folds onto
the preceding scale by its own isometry. Only two fixed finite lists
of possible defects at the two mirror boundaries are allowed.
-/

namespace OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1
open OMA.S_oeis_a322049_c2
open OMA.R_oeis_a322049_c2_R1.Corner

/-- Central translate. -/
def H1 : Prop :=
  let Front : ℕ → ℤ → ℤ → Prop := fun i a b =>
    0 ≤ b ∧ b ≤ a ∧ (a,b) ∈ gen (i-1) ∧ (i = 1 ∨ (a,b) ∉ gen (i-2))
  ∀ k : ℕ,
    let m := (2 : ℕ)^k
    ∀ x y : ℤ, Front (2*m) x y → (m:ℤ) ≤ y → (m:ℤ) ≤ x-y →
      Front m (x-2*(m:ℤ)) (y-(m:ℤ))

/-- Lower reflected translate, allowing seven possible boundary defects. -/
def H2 : Prop :=
  let Front : ℕ → ℤ → ℤ → Prop := fun i a b =>
    0 ≤ b ∧ b ≤ a ∧ (a,b) ∈ gen (i-1) ∧ (i = 1 ∨ (a,b) ∉ gen (i-2))
  ∀ k : ℕ,
    let m := (2 : ℕ)^k
    ∀ x y : ℤ, Front (2*m) x y → y < (m:ℤ) →
      2*(m:ℤ) < x-y ∧
        (Front m (x-2*(m:ℤ)) ((m:ℤ)-y) ∨
        (4*(m:ℤ)-x,y) ∈ ({(6,1),(22,1),(22,3),(21,4),(15,4),(14,1),(14,3)}
          : Finset (ℤ × ℤ)))

/-- Upper reflected translate, allowing three possible diagonal defects. -/
def H3 : Prop :=
  let Front : ℕ → ℤ → ℤ → Prop := fun i a b =>
    0 ≤ b ∧ b ≤ a ∧ (a,b) ∈ gen (i-1) ∧ (i = 1 ∨ (a,b) ∉ gen (i-2))
  ∀ k : ℕ,
    let m := (2 : ℕ)^k
    ∀ x y : ℤ, Front (2*m) x y → (m:ℤ) ≤ y → x-y < (m:ℤ) →
      Front m (y-(m:ℤ)) (x-2*(m:ℤ)) ∨
        (3*(m:ℤ)-x,3*(m:ℤ)-y) ∈ ({(4,5),(3,4),(2,3)} : Finset (ℤ × ℤ))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a322049_c2_R1_H1_R1.H3 := by
  intro central lower upper
  let Front : ℕ → ℤ → ℤ → Prop := fun i a b =>
    0 ≤ b ∧ b ≤ a ∧ (a,b) ∈ gen (i-1) ∧ (i = 1 ∨ (a,b) ∉ gen (i-2))
  have track (k : ℕ) :
      ∀ x y : ℤ, Front (2^k) x y →
        (x-y ≤ ((2^k:ℕ):ℤ) → 3*((2^k:ℕ):ℤ) ≤ x+y+9) ∧
        (y ≤ ((2^k:ℕ):ℤ) → 2*((2^k:ℕ):ℤ) ≤ x+22) := by
    induction k with
    | zero =>
      intro x y h
      have : (x,y) ∈ gen 0 := h.2.2.1
      simp only [gen, Finset.mem_singleton, Prod.mk.injEq] at this
      simp only [pow_zero, Nat.cast_one]
      omega
    | succ k ih =>
      rw [pow_succ']
      intro x y h
      have hy := h.1
      have hx := h.2.1
      rcases lt_or_ge y ((2^k:ℕ):ℤ) with lo | hi
      · obtain ⟨sep,old | defect⟩ := lower k x y h lo
        · have := ih (x-2*((2^k:ℕ):ℤ)) (((2^k:ℕ):ℤ)-y) old
          omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at defect
          omega
      · rcases lt_or_ge (x-y) ((2^k:ℕ):ℤ) with diag | mid
        · rcases upper k x y h hi diag with old | defect
          · have := ih (y-((2^k:ℕ):ℤ)) (x-2*((2^k:ℕ):ℤ)) old
            omega
          · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at defect
            omega
        · have := ih (x-2*((2^k:ℕ):ℤ)) (y-((2^k:ℕ):ℤ)) (central k x y h hi mid)
          omega

  have abs_mem (n : ℕ) (x y : ℤ) :
      (|x|,|y|) ∈ gen n ↔ (x,y) ∈ gen n := by
    rcases abs_choice x with h | h <;> rcases abs_choice y with g | g <;>
      rw [h,g] <;> simp only [gen_nx,gen_ny]

  intro k _ t x y h
  have z : (|x|, |y|) ∈ gen (t-1) \ gen (t-2) := by
    simpa only [Finset.mem_sdiff, abs_mem] using h
  have oct (a b : ℤ) (pb : 0 ≤ b) (ab : b ≤ a)
      (born : (a,b) ∈ gen (t-1) \ gen (t-2)) :
      2*(t:ℤ) - 22 ≤ a ∨ 3*(t:ℤ) - 9 ≤ a+b := by
    have u := Finset.mem_sdiff.mp born
    have front : Front t a b := ⟨pb,ab,u.1,Or.inr u.2⟩
    have z' := track k a b front
    unfold t
    omega
  rcases le_total |y| |x| with hy | hx
  · rw [max_eq_left hy]
    exact oct _ _ (abs_nonneg _) hy z
  · rw [max_eq_right hx, add_comm |x| |y|]
    apply oct _ _ (abs_nonneg _) hx
    rw [Finset.mem_sdiff,gen_sw (t-1) |x| |y|,gen_sw (t-2) |x| |y|]
    exact Finset.mem_sdiff.mp z

end OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1

