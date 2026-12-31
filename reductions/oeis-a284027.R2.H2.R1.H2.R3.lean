import OMAReductions.R_oeis_a284027_R2_H2_R1

/-!
# A 21-site invariant for the Rule 782 support disjunction

Credit: @qtyan0721. AI-assisted proof.
At odd times at least 29, the three inputs on diagonal 15 must avoid
two adjacent ones involving the middle site. No individual input has to
stay dark. This constraint is necessary and sufficient for reproducing
the selected pattern, and sufficient for the support disjunction.
H1 is the finite initial pattern. H2 on the actual orbit is open.

Related: the 49-site proof of @ipt01titus uses triples on diagonal 16.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284025.R1.H1.R2.lean
Moving edge and symmetry lemmas of the imported R2 by @eskrishnaram-ai
and @qu1r0ra. The parity argument follows the one from A284025.R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284025.R2.lean
-/
namespace OMA.R_oeis_a284027_R2_H2_R1_H2_R3
open OMA.S_oeis_a284027 (cell)
open OMA.R_oeis_a284027_R2 (inv_base inv_step mid_step cell_neg_j cell_swap)

def H1 : Prop :=
  (∀ x : ℕ, 3 ≤ x → x+17 ≤ 29+1 → cell 782 29 x 0 = false) ∧ cell 782 29 2 0 = false ∧
      cell 782 29 2 1 = true ∧
      cell 782 29 4 1 = true ∧
      cell 782 29 3 2 = false ∧
      cell 782 29 6 1 = true ∧
      cell 782 29 4 3 = true ∧
      cell 782 29 7 2 = true ∧
      cell 782 29 6 3 = false ∧
      cell 782 29 6 4 = true ∧
      cell 782 29 5 5 = false ∧
      cell 782 29 10 1 = true ∧
      cell 782 29 9 2 = true ∧
      cell 782 29 8 3 = false ∧
      cell 782 29 7 4 = false ∧
      cell 782 29 6 5 = false ∧
      cell 782 29 8 4 = false ∧
      cell 782 29 7 5 = true ∧
      cell 782 29 10 3 = false ∧
      cell 782 29 9 4 = false ∧
      cell 782 29 8 5 = false ∧
      cell 782 29 10 4 = true ∧
      cell 782 29 9 5 = true

def H2 : Prop := ∀ t : ℕ, 29 ≤ t → t%2 = 1 →
  (cell 782 t 10 5 = true → cell 782 t 11 4 = false ∧ cell 782 t 9 6 = false)

lemma still (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j := by
  let update := fun c e w n s : Bool =>
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
  have evolve (t : ℕ) (i j : ℤ) :
      cell 782 (t + 1) i j = update (cell 782 t i j) (cell 782 t (i + 1) j)
        (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := rfl
  have idempotent (c e w n s : Bool) : update (update c e w n s) e w n s = update c e w n s := by
    unfold update
    cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide +kernel
  have isolated (c : Bool) : update c false false false false = c := by cases c <;> rfl
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [evolve, dead (i + 1) j (by omega), dead (i - 1) j (by omega),
      dead i (j + 1) (by omega), dead i (j - 1) (by omega), isolated]
  | succ t ih =>
    have he := ih (i + 1) j (by omega)
    have hw := ih (i - 1) j (by omega)
    have hn := ih i (j + 1) (by omega)
    have hs := ih i (j - 1) (by omega)
    rw [evolve (t + 1), he, hw, hn, hs, evolve t i j, idempotent]

lemma updateAt (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = (782 : ℕ).testBit ((cell 782 t i j).toNat + 2 *
      ((cell 782 t (i + 1) j).toNat + (cell 782 t (i - 1) j).toNat +
       (cell 782 t i (j + 1)).toNat + (cell 782 t i (j - 1)).toNat)) := rfl

lemma boundary (t : ℕ) (h : cell 782 t 2 1 = true ∧
      cell 782 t 4 1 = true ∧
      cell 782 t 3 2 = false ∧
      cell 782 t 6 1 = true ∧
      cell 782 t 4 3 = true ∧
      cell 782 t 7 2 = true ∧
      cell 782 t 6 3 = false ∧
      cell 782 t 6 4 = true ∧
      cell 782 t 5 5 = false ∧
      cell 782 t 10 1 = true ∧
      cell 782 t 9 2 = true ∧
      cell 782 t 8 3 = false ∧
      cell 782 t 7 4 = false ∧
      cell 782 t 6 5 = false ∧
      cell 782 t 8 4 = false ∧
      cell 782 t 7 5 = true ∧
      cell 782 t 10 3 = false ∧
      cell 782 t 9 4 = false ∧
      cell 782 t 8 5 = false ∧
      cell 782 t 10 4 = true ∧
      cell 782 t 9 5 = true) :
    (cell 782 (t+1) 10 4 = true ∧ cell 782 (t+1) 9 5 = true) ↔
    (cell 782 t 10 5 = true → cell 782 t 11 4 = false ∧ cell 782 t 9 6 = false) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h10_3,h9_4,h8_5,h10_4,h9_5⟩ := h
  rw [updateAt t 10 4, updateAt t 9 5]
  norm_num only
  rw [h10_4, h9_5, h9_4, h10_3, h8_5]
  cases cell 782 t 10 5 <;> cases cell 782 t 11 4 <;> cases cell 782 t 9 6 <;> decide

lemma midpoint (t : ℕ) (ht : 29 ≤ t) (m : (∀ x : ℕ, 3 ≤ x → x+17 ≤ t+1 → cell 782 t x 0 = false))
    (h2_0 : cell 782 t 2 0 = false) (h : cell 782 t 2 1 = true ∧
      cell 782 t 4 1 = true ∧
      cell 782 t 3 2 = false ∧
      cell 782 t 6 1 = true ∧
      cell 782 t 4 3 = true ∧
      cell 782 t 7 2 = true ∧
      cell 782 t 6 3 = false ∧
      cell 782 t 6 4 = true ∧
      cell 782 t 5 5 = false ∧
      cell 782 t 10 1 = true ∧
      cell 782 t 9 2 = true ∧
      cell 782 t 8 3 = false ∧
      cell 782 t 7 4 = false ∧
      cell 782 t 6 5 = false ∧
      cell 782 t 8 4 = false ∧
      cell 782 t 7 5 = true ∧
      cell 782 t 10 3 = false ∧
      cell 782 t 9 4 = false ∧
      cell 782 t 8 5 = false ∧
      cell 782 t 10 4 = true ∧
      cell 782 t 9 5 = true)
    (b : (cell 782 t 10 5 = true → cell 782 t 11 4 = false ∧ cell 782 t 9 6 = false)) :
    cell 782 (t+1) 6 4 = true ∧
      cell 782 (t+1) 5 5 = false ∧
      cell 782 (t+1) 8 4 = false ∧
      cell 782 (t+1) 7 5 = true ∧
      cell 782 (t+1) 10 4 = true ∧
      cell 782 (t+1) 9 5 = true ∧
      cell 782 (t+1) 3 1 = false ∧
      cell 782 (t+1) 2 2 = false ∧
      cell 782 (t+1) 2 0 = false ∧
      cell 782 (t+1) 5 1 = false ∧
      cell 782 (t+1) 4 2 = false ∧
      cell 782 (t+1) 4 0 = false ∧
      cell 782 (t+1) 3 3 = false ∧
      cell 782 (t+1) 7 1 = false ∧
      cell 782 (t+1) 6 2 = false ∧
      cell 782 (t+1) 6 0 = false ∧
      cell 782 (t+1) 8 2 = false ∧
      cell 782 (t+1) 7 3 = true ∧
      cell 782 (t+1) 9 1 = false ∧
      cell 782 (t+1) 10 2 = false ∧
      cell 782 (t+1) 10 0 = false ∧
      cell 782 (t+1) 9 3 = true := by
  have pair := (boundary t h).mpr b
  obtain ⟨h2_1,h4_1,h3_2,h6_1,h4_3,h7_2,h6_3,h6_4,h5_5,h10_1,h9_2,h8_3,h7_4,h6_5,h8_4,h7_5,h10_3,h9_4,h8_5,h10_4,h9_5⟩ := h
  have h3_0 : cell 782 t 3 0 = false := m 3 (by omega) (by omega)
  have h5_0 : cell 782 t 5 0 = false := m 5 (by omega) (by omega)
  have h4_0 : cell 782 t 4 0 = false := m 4 (by omega) (by omega)
  have h7_0 : cell 782 t 7 0 = false := m 7 (by omega) (by omega)
  have h6_0 : cell 782 t 6 0 = false := m 6 (by omega) (by omega)
  have h9_0 : cell 782 t 9 0 = false := m 9 (by omega) (by omega)
  have h10_0 : cell 782 t 10 0 = false := m 10 (by omega) (by omega)
  have h11_0 : cell 782 t 11 0 = false := m 11 (by omega) (by omega)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [updateAt]
    norm_num only
    rw [h6_4, h7_4, h6_5, h6_3]
    cases cell 782 t 5 4 <;> rfl
  · rw [updateAt]
    norm_num only
    rw [cell_swap t 5 4, cell_swap t 6 5, h5_5, h6_5]
    cases cell 782 t 5 4 <;> rfl
  · rw [updateAt]
    norm_num only
    rw [h8_4, h9_4, h7_4, h8_5, h8_3]
    rfl
  · rw [updateAt]
    norm_num only
    rw [h7_5, h8_5, h6_5, h7_4]
    cases cell 782 t 7 6 <;> rfl
  · exact pair.1
  · exact pair.2
  · rw [updateAt]
    norm_num only
    rw [h4_1, h2_1, h3_2, h3_0]
    cases cell 782 t 3 1 <;> rfl
  · rw [updateAt]
    norm_num only
    rw [cell_swap t 2 1, cell_swap t 3 2, h3_2, h2_1]
    cases cell 782 t 2 2 <;> rfl
  · rw [updateAt]
    norm_num only
    rw [cell_neg_j t 2 1, h2_0, h3_0, h2_1]
    cases cell 782 t 1 0 <;> rfl
  · rw [updateAt]
    norm_num only
    rw [h6_1, h4_1, h5_0]
    cases cell 782 t 5 1 <;> cases cell 782 t 5 2 <;> rfl
  · rw [updateAt]
    norm_num only
    rw [h3_2, h4_3, h4_1]
    cases cell 782 t 4 2 <;> cases cell 782 t 5 2 <;> rfl
  · rw [updateAt]
    norm_num only
    rw [cell_neg_j t 4 1, h4_0, h5_0, h3_0, h4_1]
    rfl
  · rw [updateAt]
    norm_num only
    rw [cell_swap t 3 2, cell_swap t 4 3, h4_3, h3_2]
    cases cell 782 t 3 3 <;> rfl
  · rw [updateAt]
    norm_num only
    rw [h6_1, h7_2, h7_0]
    cases cell 782 t 7 1 <;> cases cell 782 t 8 1 <;> rfl
  · rw [updateAt]
    norm_num only
    rw [h7_2, h6_3, h6_1]
    cases cell 782 t 6 2 <;> cases cell 782 t 5 2 <;> rfl
  · rw [updateAt]
    norm_num only
    rw [cell_neg_j t 6 1, h6_0, h7_0, h5_0, h6_1]
    rfl
  · rw [updateAt]
    norm_num only
    rw [h9_2, h7_2, h8_3]
    cases cell 782 t 8 2 <;> cases cell 782 t 8 1 <;> rfl
  · rw [updateAt]
    norm_num only
    rw [h8_3, h6_3, h7_4, h7_2]
    cases cell 782 t 7 3 <;> rfl
  · rw [updateAt]
    norm_num only
    rw [h10_1, h9_2, h9_0]
    cases cell 782 t 9 1 <;> cases cell 782 t 8 1 <;> rfl
  · rw [updateAt]
    norm_num only
    rw [h9_2, h10_3, h10_1]
    cases cell 782 t 10 2 <;> cases cell 782 t 11 2 <;> rfl
  · rw [updateAt]
    norm_num only
    rw [cell_neg_j t 10 1, h10_0, h11_0, h9_0, h10_1]
    rfl
  · rw [updateAt]
    norm_num only
    rw [h10_3, h8_3, h9_4, h9_2]
    cases cell 782 t 9 3 <;> rfl

lemma restore (t : ℕ) (odd : t%2 = 1) (h : cell 782 t 2 1 = true ∧
      cell 782 t 4 1 = true ∧
      cell 782 t 3 2 = false ∧
      cell 782 t 6 1 = true ∧
      cell 782 t 4 3 = true ∧
      cell 782 t 7 2 = true ∧
      cell 782 t 6 3 = false ∧
      cell 782 t 6 4 = true ∧
      cell 782 t 5 5 = false ∧
      cell 782 t 10 1 = true ∧
      cell 782 t 9 2 = true ∧
      cell 782 t 8 3 = false ∧
      cell 782 t 7 4 = false ∧
      cell 782 t 6 5 = false ∧
      cell 782 t 8 4 = false ∧
      cell 782 t 7 5 = true ∧
      cell 782 t 10 3 = false ∧
      cell 782 t 9 4 = false ∧
      cell 782 t 8 5 = false ∧
      cell 782 t 10 4 = true ∧
      cell 782 t 9 5 = true)
    (e : cell 782 (t+1) 6 4 = true ∧
      cell 782 (t+1) 5 5 = false ∧
      cell 782 (t+1) 8 4 = false ∧
      cell 782 (t+1) 7 5 = true ∧
      cell 782 (t+1) 10 4 = true ∧
      cell 782 (t+1) 9 5 = true ∧
      cell 782 (t+1) 3 1 = false ∧
      cell 782 (t+1) 2 2 = false ∧
      cell 782 (t+1) 2 0 = false ∧
      cell 782 (t+1) 5 1 = false ∧
      cell 782 (t+1) 4 2 = false ∧
      cell 782 (t+1) 4 0 = false ∧
      cell 782 (t+1) 3 3 = false ∧
      cell 782 (t+1) 7 1 = false ∧
      cell 782 (t+1) 6 2 = false ∧
      cell 782 (t+1) 6 0 = false ∧
      cell 782 (t+1) 8 2 = false ∧
      cell 782 (t+1) 7 3 = true ∧
      cell 782 (t+1) 9 1 = false ∧
      cell 782 (t+1) 10 2 = false ∧
      cell 782 (t+1) 10 0 = false ∧
      cell 782 (t+1) 9 3 = true) :
    cell 782 (t+2) 2 1 = true ∧
      cell 782 (t+2) 4 1 = true ∧
      cell 782 (t+2) 3 2 = false ∧
      cell 782 (t+2) 6 1 = true ∧
      cell 782 (t+2) 4 3 = true ∧
      cell 782 (t+2) 7 2 = true ∧
      cell 782 (t+2) 6 3 = false ∧
      cell 782 (t+2) 6 4 = true ∧
      cell 782 (t+2) 5 5 = false ∧
      cell 782 (t+2) 10 1 = true ∧
      cell 782 (t+2) 9 2 = true ∧
      cell 782 (t+2) 8 3 = false ∧
      cell 782 (t+2) 7 4 = false ∧
      cell 782 (t+2) 6 5 = false ∧
      cell 782 (t+2) 8 4 = false ∧
      cell 782 (t+2) 7 5 = true ∧
      cell 782 (t+2) 10 3 = false ∧
      cell 782 (t+2) 9 4 = false ∧
      cell 782 (t+2) 8 5 = false ∧
      cell 782 (t+2) 10 4 = true ∧
      cell 782 (t+2) 9 5 = true := by
  obtain ⟨h2_1,h4_1,h3_2,h6_1,h4_3,h7_2,h6_3,_,_,h10_1,h9_2,h8_3,h7_4,h6_5,_,_,h10_3,h9_4,h8_5,_,_⟩ := h
  obtain ⟨e6_4,e5_5,e8_4,e7_5,e10_4,e9_5,e3_1,e2_2,e2_0,e5_1,e4_2,e4_0,e3_3,e7_1,e6_2,e6_0,e8_2,e7_3,e9_1,e10_2,e10_0,e9_3⟩ := e
  rw [show t+2=t+1+1 by omega]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [updateAt (t+1) 2 1]
    norm_num only
    rw [e3_1, e2_2, e2_0, still t 2 1 (by omega), h2_1]
    cases cell 782 (t+1) 1 1 <;> rfl
  · rw [updateAt (t+1) 4 1]
    norm_num only
    rw [e5_1, e3_1, e4_2, e4_0, still t 4 1 (by omega), h4_1]
    rfl
  · rw [updateAt (t+1) 3 2]
    norm_num only
    rw [e4_2, e2_2, e3_3, e3_1, still t 3 2 (by omega), h3_2]
    rfl
  · rw [updateAt (t+1) 6 1]
    norm_num only
    rw [e7_1, e5_1, e6_2, e6_0, still t 6 1 (by omega), h6_1]
    rfl
  · rw [updateAt (t+1) 4 3]
    norm_num only
    rw [e3_3, e4_2, still t 4 3 (by omega), h4_3]
    rw [updateAt t 5 3, updateAt t 4 4]
    norm_num only
    rw [cell_swap t 4 3, cell_swap t 5 4, h4_3, h6_3]
    cases cell 782 t 5 3 <;> cases cell 782 t 4 4 <;>
      cases cell 782 t 5 2 <;> cases cell 782 t 5 4 <;> rfl
  · rw [updateAt (t+1) 7 2]
    norm_num only
    rw [e8_2, e6_2, e7_3, e7_1, still t 7 2 (by omega), h7_2]
    rfl
  · rw [updateAt (t+1) 6 3]
    norm_num only
    rw [e7_3, e6_4, e6_2, still t 6 3 (by omega), h6_3]
    cases cell 782 (t+1) 5 3 <;> rfl
  · exact (still (t+1) 6 4 (by omega)).trans e6_4
  · exact (still (t+1) 5 5 (by omega)).trans e5_5
  · rw [updateAt (t+1) 10 1]
    norm_num only
    rw [e9_1, e10_2, e10_0, still t 10 1 (by omega), h10_1]
    cases cell 782 (t+1) 11 1 <;> rfl
  · rw [updateAt (t+1) 9 2]
    norm_num only
    rw [e10_2, e8_2, e9_3, e9_1, still t 9 2 (by omega), h9_2]
    rfl
  · rw [updateAt (t+1) 8 3]
    norm_num only
    rw [e9_3, e7_3, e8_4, e8_2, still t 8 3 (by omega), h8_3]
    rfl
  · rw [updateAt (t+1) 7 4]
    norm_num only
    rw [e8_4, e6_4, e7_5, e7_3, still t 7 4 (by omega), h7_4]
    rfl
  · rw [updateAt (t+1) 6 5]
    norm_num only
    rw [e7_5, e5_5, e6_4, still t 6 5 (by omega), h6_5]
    cases cell 782 (t+1) 6 6 <;> rfl
  · exact (still (t+1) 8 4 (by omega)).trans e8_4
  · exact (still (t+1) 7 5 (by omega)).trans e7_5
  · rw [updateAt (t+1) 10 3]
    norm_num only
    rw [e9_3, e10_4, e10_2, still t 10 3 (by omega), h10_3]
    cases cell 782 (t+1) 11 3 <;> rfl
  · rw [updateAt (t+1) 9 4]
    norm_num only
    rw [e10_4, e8_4, e9_5, e9_3, still t 9 4 (by omega), h9_4]
    rfl
  · rw [updateAt (t+1) 8 5]
    norm_num only
    rw [e9_5, e7_5, e8_4, still t 8 5 (by omega), h8_5]
    cases cell 782 (t+1) 8 6 <;> rfl
  · exact (still (t+1) 10 4 (by omega)).trans e10_4
  · exact (still (t+1) 9 5 (by omega)).trans e9_5

lemma follow {Edge : ℕ → Prop}
    (base : Edge 22) (advance : ∀ t, 22 ≤ t → Edge t → Edge (t+1))
    (move : ∀ t : ℕ, Edge t → (∀ x : ℕ, 3 ≤ x → x+17 ≤ t+1 → cell 782 t x 0 = false) →
      cell 782 t 2 0 = false → (∀ x : ℕ, 3 ≤ x → x+17 ≤ (t+1)+1 → cell 782 (t+1) x 0 = false))
    (a : H1) (b : H2) (n : ℕ) :
    let t := 29+2*n
    (∀ x : ℕ, 3 ≤ x → x+17 ≤ t+1 → cell 782 t x 0 = false) ∧ cell 782 t 2 0 = false ∧
      cell 782 t 2 1 = true ∧
      cell 782 t 4 1 = true ∧
      cell 782 t 3 2 = false ∧
      cell 782 t 6 1 = true ∧
      cell 782 t 4 3 = true ∧
      cell 782 t 7 2 = true ∧
      cell 782 t 6 3 = false ∧
      cell 782 t 6 4 = true ∧
      cell 782 t 5 5 = false ∧
      cell 782 t 10 1 = true ∧
      cell 782 t 9 2 = true ∧
      cell 782 t 8 3 = false ∧
      cell 782 t 7 4 = false ∧
      cell 782 t 6 5 = false ∧
      cell 782 t 8 4 = false ∧
      cell 782 t 7 5 = true ∧
      cell 782 t 10 3 = false ∧
      cell 782 t 9 4 = false ∧
      cell 782 t 8 5 = false ∧
      cell 782 t 10 4 = true ∧
      cell 782 t 9 5 = true := by
  have front (s : ℕ) (hs : 22 ≤ s) : Edge s := by
    induction s, hs using Nat.le_induction with
    | base => exact base
    | succ i hi ih => exact advance i hi ih
  induction n with
  | zero => exact a
  | succ n ih =>
    let t := 29+2*n
    have ht : 29 ≤ t := by unfold t; omega
    have odd : t%2 = 1 := by unfold t; omega
    obtain ⟨m,z,h⟩ := ih
    have e := midpoint t ht m z h (b t ht odd)
    have u := move t (front t (by omega)) m z
    have v : cell 782 (t+1) 2 0 = false := e.2.2.2.2.2.2.2.2.1
    dsimp only
    rw [show 29+2*(n+1) = t+2 by unfold t; omega]
    exact ⟨move (t+1) (front (t+1) (by omega)) u v,
      (still (t+1) 2 0 (by omega)).trans v, restore t odd h e⟩

theorem pattern_iff (a : H1) :
    H2 ↔ ∀ t : ℕ, 29 ≤ t → t%2 = 1 →
      cell 782 t 2 1 = true ∧
      cell 782 t 4 1 = true ∧
      cell 782 t 3 2 = false ∧
      cell 782 t 6 1 = true ∧
      cell 782 t 4 3 = true ∧
      cell 782 t 7 2 = true ∧
      cell 782 t 6 3 = false ∧
      cell 782 t 6 4 = true ∧
      cell 782 t 5 5 = false ∧
      cell 782 t 10 1 = true ∧
      cell 782 t 9 2 = true ∧
      cell 782 t 8 3 = false ∧
      cell 782 t 7 4 = false ∧
      cell 782 t 6 5 = false ∧
      cell 782 t 8 4 = false ∧
      cell 782 t 7 5 = true ∧
      cell 782 t 10 3 = false ∧
      cell 782 t 9 4 = false ∧
      cell 782 t 8 5 = false ∧
      cell 782 t 10 4 = true ∧
      cell 782 t 9 5 = true := by
  constructor
  · intro b t ht odd
    obtain ⟨n,rfl⟩ : ∃ n, t = 29+2*n := ⟨(t-29)/2,by omega⟩
    exact (follow inv_base inv_step mid_step a b n).2.2
  · intro p t ht odd
    apply (boundary t (p t ht odd)).mp
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,u,v⟩ := p (t+2) (by omega) (by omega)
    exact ⟨(still (t+1) 10 4 (by omega)).symm.trans u,
      (still (t+1) 9 5 (by omega)).symm.trans v⟩

theorem permanent (a : H1) (b : H2) (t : ℕ) (ht : 29 ≤ t) :
    cell 782 t 4 3 = true := by
  have oddcase (s : ℕ) (hs : 29 ≤ s) (odd : s%2=1) : cell 782 s 4 3 = true :=
    ((pattern_iff a).mp b s hs odd).2.2.2.2.1
  by_cases ho : t%2=1
  · exact oddcase t ht ho
  obtain ⟨s,rfl⟩ : ∃ s, t=s+1 := ⟨t-1,by omega⟩
  exact (still s 4 3 (by omega)).trans (oddcase s (by omega) (by omega))

theorem main : H1 → H2 → OMA.R_oeis_a284027_R2_H2_R1.H2 := by
  intro a b t ht
  exact Or.inr (permanent a b t ht)

end OMA.R_oeis_a284027_R2_H2_R1_H2_R3
