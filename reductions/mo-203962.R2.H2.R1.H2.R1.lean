import OMAReductions.R_mo_203962_R2_H2_R1

-- Credit: @KirAnRumyantsev1
-- Separate the sharp-strip case of the residual extension problem for
-- Ferrers diagrams with at least three distinct positive row lengths.
-- A sharp cut has a proper coloring attaining its row/column/corner bound.
-- Such a strip forces every old color to occur at most once in the
-- remaining corner. The first step handles that stronger rainbow condition,
-- including non-strip corners; the second retains only diagrams without
-- a qualifying strip at the indicated rank.

namespace FerrersSharpStrip
open OMA.S_mo_203962

theorem rainbow_of_strip {D : YoungDiagram} {C : D.cells → ℕ} (proper : Proper C)
    (n r c : ℕ) (strip : D.colLen c ≤ r+1 ∨ D.rowLen r ≤ c+1) : (∀ a : Fin n, (Finset.univ.filter (fun x : D.cells => C x = a.val ∧ r ≤ x.val.1 ∧ c ≤ x.val.2)).card ≤ 1) := by
  intro a
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨eqX,rx,cx⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨eqY,ry,cy⟩ := (Finset.mem_filter.mp hy).2
  by_contra ne
  apply (fun hr => proper x y ne hr (eqX.trans eqY.symm))
  rcases strip with h | h
  · have Hx := (YoungDiagram.mem_iff_lt_colLen.mp x.property).trans_le ((D.colLen_anti _ _ cx).trans h)
    have Hy := (YoungDiagram.mem_iff_lt_colLen.mp y.property).trans_le ((D.colLen_anti _ _ cy).trans h)
    exact Or.inl ((Nat.le_antisymm (Nat.le_of_lt_succ Hx) rx).trans (Nat.le_antisymm (Nat.le_of_lt_succ Hy) ry).symm)
  · have Hx := (YoungDiagram.mem_iff_lt_rowLen.mp x.property).trans_le ((D.rowLen_anti _ _ rx).trans h)
    have Hy := (YoungDiagram.mem_iff_lt_rowLen.mp y.property).trans_le ((D.rowLen_anti _ _ ry).trans h)
    exact Or.inr ((Nat.le_antisymm (Nat.le_of_lt_succ Hx) cx).trans (Nat.le_antisymm (Nat.le_of_lt_succ Hy) cy).symm)

end FerrersSharpStrip

namespace OMA.R_mo_203962_R2_H2_R1_H2_R1
open OMA.S_mo_203962 FerrersSharpStrip

/-- All sharp interior cuts with at most one corner cell of each old color.
The corner need not be a strip. -/
def H1 : Prop := ∀ (D : YoungDiagram) (n r c : ℕ), 0 < n →
  n ≤ max (D.rowLen 0) (D.colLen 0) → 0 < r → 0 < c → r ≤ n → c ≤ n →
  ∀ C : D.cells → ℕ, Proper C → (∀ other : D.cells → ℕ, Proper other → ∀ k ≤ n, prefixCount other k ≤ prefixCount C k) →
    (n*(r+c)+(Finset.univ.filter (fun x : D.cells => r ≤ x.val.1 ∧ c ≤ x.val.2)).card) ≤ prefixCount C n → (∀ a : Fin n, (Finset.univ.filter (fun x : D.cells => C x = a.val ∧ r ≤ x.val.1 ∧ c ≤ x.val.2)).card ≤ 1) →
    ∃ C' : D.cells → ℕ, Proper C' ∧ (∀ other : D.cells → ℕ, Proper other → ∀ k ≤ n+1, prefixCount other k ≤ prefixCount C' k)

/-- The residual step for ranks with no sharp interior one-row or one-column corner. -/
def H2 : Prop := ∀ D : YoungDiagram,
  (∃ i j k : ℕ, 0 < D.rowLen k ∧ D.rowLen k < D.rowLen j ∧ D.rowLen j < D.rowLen i) →
  (1,1) ∈ D →
  (¬ ∃ C : D.cells → ℕ, Proper C ∧ ∀ x, C x < D.rowLen x.val.1) →
  (¬ ∃ C : D.cells → ℕ, Proper C ∧ ∀ x, C x < D.colLen x.val.2) →
  ∀ n : ℕ, 4 ≤ n → n < max (D.rowLen 0) (D.colLen 0) →
    ¬ (∃ r c : ℕ, 0 < r ∧ 0 < c ∧ r ≤ n ∧ c ≤ n ∧
      (D.colLen c ≤ r+1 ∨ D.rowLen r ≤ c+1) ∧
      ∃ W : D.cells → ℕ, Proper W ∧ (n*(r+c)+(Finset.univ.filter (fun x : D.cells => r ≤ x.val.1 ∧ c ≤ x.val.2)).card) ≤ prefixCount W n) →
    (∃ C : D.cells → ℕ, Proper C ∧ (∀ other : D.cells → ℕ, Proper other → ∀ k ≤ n, prefixCount other k ≤ prefixCount C k)) →
    ∃ C' : D.cells → ℕ, Proper C' ∧ (∀ other : D.cells → ℕ, Proper other → ∀ k ≤ n+1, prefixCount other k ≤ prefixCount C' k)

theorem main : H1 → H2 → OMA.R_mo_203962_R2_H2_R1.H2 := by
  intro rainbow residual D three box rowH colH n hn hmax before
  by_cases strip : (∃ r c : ℕ, 0 < r ∧ 0 < c ∧ r ≤ n ∧ c ≤ n ∧
      (D.colLen c ≤ r+1 ∨ D.rowLen r ≤ c+1) ∧
      ∃ W : D.cells → ℕ, Proper W ∧ (n*(r+c)+(Finset.univ.filter (fun x : D.cells => r ≤ x.val.1 ∧ c ≤ x.val.2)).card) ≤ prefixCount W n)
  · obtain ⟨r,c,hr,hc,hrn,hcn,thin,W,hW,hcut⟩ := strip
    obtain ⟨C,hC,hbest⟩ := before
    exact rainbow D n r c (by omega) hmax.le hr hc hrn hcn C hC hbest
      (hcut.trans (hbest W hW n (Nat.le_refl n))) (rainbow_of_strip hC n r c thin)
  · exact residual D three box rowH colH n hn hmax strip before
end OMA.R_mo_203962_R2_H2_R1_H2_R1
