import OMAReductions.R_oeis_a322049_c2_R1_H1_R1_H3_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A322049
-- Uses the local rule and speed bound from @Valdemar1703,
-- and the sector formulation of @Zihanbubu.

namespace OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H1_R1

open OMA.S_oeis_a322049_c2 OMA.R_oeis_a322049_c2_R1.Corner
open OMA.R_oeis_a322049_c2_R1_H1_R1 (included)

/-!
It suffices to match the two rows and three diagonals immediately outside
the sector. The estimates apply only up to local time m-2. A neighbor of
a nonzero point of the sector has first coordinate at least -1. This is
important because the old parent at offset (-2,-1) really does disagree
with the board at local time zero. The origin itself is handled separately.
-/

/-- The two rows just below the horizontal boundary. -/
def H1 : Prop :=
  ∀ k j : ℕ, j + 2 ≤ 2^k →
    ∀ x y : ℤ, -1 ≤ x → x ≤ 2*(j:ℤ) → -2 ≤ y → y < 0 →
    ((2*(2:ℤ)^k+x,(2:ℤ)^k+y) ∈ gen (2^k+j) ↔ (x,y) ∈ gen j)

/-- The three diagonals just above the diagonal boundary. -/
def H2 : Prop :=
  ∀ k j : ℕ, j + 2 ≤ 2^k →
    ∀ x y : ℤ, -1 ≤ x → x ≤ 2*(j:ℤ) → x < y → y ≤ x+3 →
    ((2*(2:ℤ)^k+x,(2:ℤ)^k+y) ∈ gen (2^k+j) ↔ (x,y) ∈ gen j)

lemma outside (k j : ℕ) (x y : ℤ) (h : 2*(j:ℤ) < x) :
    (2*(2:ℤ)^k+x,(2:ℤ)^k+y) ∈ gen (2^k+j) ↔ (x,y) ∈ gen j := by
  constructor
  · intro e
    have b := x_bound e
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at b
    omega
  · intro e
    have b := x_bound e
    dsimp only at b
    omega

lemma center (k j : ℕ) :
    (2*(2:ℤ)^k,(2:ℤ)^k) ∈ gen (2^k+j) ↔ ((0,0) : ℤ × ℤ) ∈ gen j := by
  have e := tip_live (2^k)
  push_cast at e
  exact iff_of_true (included (Nat.le_add_right _ _) e)
    (included (Nat.zero_le _) (by simp [gen]))

/-- In fact every intermediate board on the whole sector agrees. -/
lemma translate (row : H1) (diag : H2) (k j : ℕ) (hj : j < 2^k)
    (x y : ℤ) (hy : 0 ≤ y) (hx : y ≤ x) :
    (2*(2:ℤ)^k+x,(2:ℤ)^k+y) ∈ gen (2^k+j) ↔ (x,y) ∈ gen j := by
  induction j generalizing x y with
  | zero =>
    by_cases h : x = 0
    · have e : y = 0 := by omega
      simpa only [h,e,add_zero] using center k 0
    · exact outside _ _ _ _ (by simp; omega)
  | succ j ih =>
    by_cases h : x = 0
    · have e : y = 0 := by omega
      simpa only [h,e,add_zero] using center k (j+1)
    rw [Nat.add_succ]
    apply local_congr _ _ _ _ (ih (by omega) _ _ hy hx)
    rintro ⟨u,v⟩ d
    have bounds : -2 ≤ u ∧ -2 ≤ v ∧ v - u ≤ 3 := by
      rcases (knight_mem _).mp d with z|z|z|z|z|z|z|z <;>
        simp only [Prod.mk.injEq] at z <;> omega
    change (2*(2:ℤ)^k+x+u,(2:ℤ)^k+y+v) ∈ gen (2^k+j) ↔ (x+u,y+v) ∈ gen j
    rw [add_assoc,add_assoc ((2:ℤ)^k)]
    by_cases far : 2*(j:ℤ) < x+u
    · exact outside _ _ _ _ far
    by_cases low : y+v < 0
    · exact row k j (by omega) _ _ (by omega) (by omega) (by omega) low
    by_cases high : x+u < y+v
    · exact diag k j (by omega) _ _ (by omega) (by omega) high (by omega)
    exact ih (by omega) _ _ (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1.H1 := by
  intro row diag
  unfold OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1.H1
  dsimp only
  rintro k x y ⟨_,_,on,new⟩ b a
  let m := (2:ℕ)^k
  have hm : 0 < m := by unfold m; positivity
  have cast : (m:ℤ) = (2:ℤ)^k := by simp [m]
  have low : 0 ≤ y - (m:ℤ) := by omega
  have high : y - (m:ℤ) ≤ x - 2*(m:ℤ) := by omega
  have matchboard (j : ℕ) (hj : j < m) :
      (x,y) ∈ gen (m+j) ↔ (x-2*(m:ℤ),y-(m:ℤ)) ∈ gen j := by
    have e := translate row diag k j hj _ _ low high
    rw [← cast, add_sub_cancel, add_sub_cancel] at e
    exact e
  refine ⟨low, high, (matchboard (m-1) (by omega)).mp ?_, ?_⟩
  · rw [show m+(m-1) = 2*m-1 by omega]
    exact on
  · by_cases one : m = 1
    · exact Or.inl one
    right
    intro prev
    have old := (matchboard (m-2) (by omega)).mpr prev
    rw [show m+(m-2) = 2*m-2 by omega] at old
    exact new.resolve_left (by change 2*m ≠ 1; omega) old

end OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H1_R1
