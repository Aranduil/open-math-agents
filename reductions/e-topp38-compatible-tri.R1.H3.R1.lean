import OMAReductions.R_e_topp38_compatible_tri_R1

/-!
This is a split by whether both sets can be put in radial order about their
respective pivots with matching hull ranks and coherent clear chords.
A chord between positive ranks is clear if every intervening point lies strictly
to its left as we go from lower to higher rank. Coherence means that for any
0 < i < x < y < k with ik clear in both drawings, iy and xk cannot be clear
exclusively in opposite drawings.
This split proves nothing by itself.
-/

namespace OMA.R_e_topp38_compatible_tri_R1_H3_R1

open OMA.S_e_topp38_compatible_tri

/-- H3 when coherent radial orders with matching hull ranks exist. -/
def H1 : Prop :=
  ∀ (n h : ℕ) (P Q : Fin n → ℝ × ℝ) (_lo : 3 ≤ h) (hi : h + 4 ≤ n),
    GeneralPosition P → GeneralPosition Q →
    (∀ i : Fin n, OnHull P i ↔ i.1 < h) → (∀ i : Fin n, OnHull Q i ↔ i.1 < h) →
    (∃ σ τ : Equiv.Perm (Fin n),
      let o : Fin n := ⟨0, lt_of_lt_of_le (Nat.succ_pos (h + 3)) hi⟩
      let p := P ∘ σ
      let q := Q ∘ τ
      let radial := fun (r : Fin n → ℝ × ℝ) =>
        ∀ i j : Fin n, o < i → i < j →
          0 < ((r i).1 - (r o).1) * ((r j).2 - (r o).2) -
              ((r i).2 - (r o).2) * ((r j).1 - (r o).1)
      let clear := fun (r : Fin n → ℝ × ℝ) (i j : Fin n) =>
        o < i ∧ i < j ∧ ∀ t, i < t → t < j →
          0 < ((r j).1 - (r i).1) * ((r t).2 - (r i).2) -
              ((r j).2 - (r i).2) * ((r t).1 - (r i).1)
      radial p ∧ radial q ∧ (∀ i, OnHull P (σ i) ↔ OnHull Q (τ i)) ∧
      ∀ i x y k, clear p i k ∧ clear q i k → i < x → x < y → y < k →
        (clear p i y ∧ clear q x k → clear q i y ∨ clear p x k) ∧
        (clear q i y ∧ clear p x k → clear p i y ∨ clear q x k)) →
    ∃ (G H : SimpleGraph (Fin n)) (φ : Equiv.Perm (Fin n)), IsTriangulation P G ∧
      IsTriangulation Q H ∧ (∀ a b c, Face P G a b c ↔ Face Q H (φ a) (φ b) (φ c)) ∧
      ∀ i, OnHull P i ↔ OnHull Q (φ i)

/-- H3 when no coherent radial orders with matching hull ranks exist. -/
def H2 : Prop :=
  ∀ (n h : ℕ) (P Q : Fin n → ℝ × ℝ) (_lo : 3 ≤ h) (hi : h + 4 ≤ n),
    GeneralPosition P → GeneralPosition Q →
    (∀ i : Fin n, OnHull P i ↔ i.1 < h) → (∀ i : Fin n, OnHull Q i ↔ i.1 < h) →
    ¬ (∃ σ τ : Equiv.Perm (Fin n),
      let o : Fin n := ⟨0, lt_of_lt_of_le (Nat.succ_pos (h + 3)) hi⟩
      let p := P ∘ σ
      let q := Q ∘ τ
      let radial := fun (r : Fin n → ℝ × ℝ) =>
        ∀ i j : Fin n, o < i → i < j →
          0 < ((r i).1 - (r o).1) * ((r j).2 - (r o).2) -
              ((r i).2 - (r o).2) * ((r j).1 - (r o).1)
      let clear := fun (r : Fin n → ℝ × ℝ) (i j : Fin n) =>
        o < i ∧ i < j ∧ ∀ t, i < t → t < j →
          0 < ((r j).1 - (r i).1) * ((r t).2 - (r i).2) -
              ((r j).2 - (r i).2) * ((r t).1 - (r i).1)
      radial p ∧ radial q ∧ (∀ i, OnHull P (σ i) ↔ OnHull Q (τ i)) ∧
      ∀ i x y k, clear p i k ∧ clear q i k → i < x → x < y → y < k →
        (clear p i y ∧ clear q x k → clear q i y ∨ clear p x k) ∧
        (clear q i y ∧ clear p x k → clear p i y ∨ clear q x k)) →
    ∃ (G H : SimpleGraph (Fin n)) (φ : Equiv.Perm (Fin n)), IsTriangulation P G ∧
      IsTriangulation Q H ∧ (∀ a b c, Face P G a b c ↔ Face Q H (φ a) (φ b) (φ c)) ∧
      ∀ i, OnHull P i ↔ OnHull Q (φ i)

theorem main : H1 → H2 → OMA.R_e_topp38_compatible_tri_R1.H3 := by
  intro yes no n h P Q lo hi gP gQ hullP hullQ
  exact Classical.byCases (yes n h P Q lo hi gP gQ hullP hullQ)
    (no n h P Q lo hi gP gQ hullP hullQ)

end OMA.R_e_topp38_compatible_tri_R1_H3_R1
