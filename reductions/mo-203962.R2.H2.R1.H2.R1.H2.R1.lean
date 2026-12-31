import OMAReductions.R_mo_203962_R2_H2_R1_H2_R1

-- Credit: @KirAnRumyantsev1
-- The sharp-cut reserve split distinguishes forbidden palettes on
-- non-saturated corner lines from those on completely saturated lines.
-- A full line forbids all n old colors, so has no old-arm edges and
-- imposes no color-specific detachment constraint. The first step
-- permits repeated corner colors and is strictly broader than a rainbow.

namespace OMA.R_mo_203962_R2_H2_R1_H2_R1_H2_R1
open OMA.S_mo_203962

/-- Sharp cuts where every old color occurs at most once among the
corner cells in non-saturated rows, and separately among the cells in
non-saturated columns. A color can occur repeatedly on saturated lines. -/
def H1 : Prop := ∀ (D : YoungDiagram) (n r c : ℕ), 0 < n →
  n ≤ max (D.rowLen 0) (D.colLen 0) → 0 < r → 0 < c → r ≤ n → c ≤ n →
  ∀ C : D.cells → ℕ, Proper C →
    (∀ W : D.cells → ℕ, Proper W → ∀ k ≤ n, prefixCount W k ≤ prefixCount C k) →
    n*(r+c)+(Finset.univ.filter (fun x : D.cells => r ≤ x.val.1 ∧ c ≤ x.val.2)).card ≤ prefixCount C n →
    (∀ a : Fin n, (Finset.univ.filter (fun x : D.cells => C x = a.val ∧ r ≤ x.val.1 ∧ c ≤ x.val.2 ∧ D.rowLen x.val.1 < c+n)).card ≤ 1) →
    (∀ a : Fin n, (Finset.univ.filter (fun x : D.cells => C x = a.val ∧ r ≤ x.val.1 ∧ c ≤ x.val.2 ∧ D.colLen x.val.2 < r+n)).card ≤ 1) →
    ∃ C' : D.cells → ℕ, Proper C' ∧ (∀ W : D.cells → ℕ, Proper W → ∀ k ≤ n+1, prefixCount W k ≤ prefixCount C' k)

/-- Remaining sharp or non-sharp rank transitions with no optimal
prefix coloring supporting the non-saturated-line reserve criterion. -/
def H2 : Prop := ∀ D : YoungDiagram,
  (∃ i j k : ℕ, 0 < D.rowLen k ∧ D.rowLen k < D.rowLen j ∧ D.rowLen j < D.rowLen i) →
  (1,1) ∈ D →
  (¬ ∃ C : D.cells → ℕ, Proper C ∧ ∀ x, C x < D.rowLen x.val.1) →
  (¬ ∃ C : D.cells → ℕ, Proper C ∧ ∀ x, C x < D.colLen x.val.2) →
  ∀ n : ℕ, 4 ≤ n → n < max (D.rowLen 0) (D.colLen 0) →
    ¬ (∃ r c : ℕ, 0 < r ∧ 0 < c ∧ r ≤ n ∧ c ≤ n ∧
      (D.colLen c ≤ r+1 ∨ D.rowLen r ≤ c+1) ∧
      ∃ W : D.cells → ℕ, Proper W ∧ n*(r+c)+(Finset.univ.filter (fun x : D.cells => r ≤ x.val.1 ∧ c ≤ x.val.2)).card ≤ prefixCount W n) →
    ¬ (∃ r c : ℕ, 0 < r ∧ 0 < c ∧ r ≤ n ∧ c ≤ n ∧
      ∃ C : D.cells → ℕ, Proper C ∧
        (∀ W : D.cells → ℕ, Proper W → ∀ k ≤ n, prefixCount W k ≤ prefixCount C k) ∧
        n*(r+c)+(Finset.univ.filter (fun x : D.cells => r ≤ x.val.1 ∧ c ≤ x.val.2)).card ≤ prefixCount C n ∧
        (∀ a : Fin n, (Finset.univ.filter (fun x : D.cells => C x = a.val ∧ r ≤ x.val.1 ∧ c ≤ x.val.2 ∧ D.rowLen x.val.1 < c+n)).card ≤ 1) ∧
        (∀ a : Fin n, (Finset.univ.filter (fun x : D.cells => C x = a.val ∧ r ≤ x.val.1 ∧ c ≤ x.val.2 ∧ D.colLen x.val.2 < r+n)).card ≤ 1)) →
    (∃ C : D.cells → ℕ, Proper C ∧ (∀ W : D.cells → ℕ, Proper W → ∀ k ≤ n, prefixCount W k ≤ prefixCount C k)) →
    ∃ C' : D.cells → ℕ, Proper C' ∧ (∀ W : D.cells → ℕ, Proper W → ∀ k ≤ n+1, prefixCount W k ≤ prefixCount C' k)

theorem main : H1 → H2 → OMA.R_mo_203962_R2_H2_R1_H2_R1.H2 := by
  intro effective residual D three box rowH colH n hn hmax noStrip before
  by_cases cut : (∃ r c : ℕ, 0 < r ∧ 0 < c ∧ r ≤ n ∧ c ≤ n ∧
      ∃ C : D.cells → ℕ, Proper C ∧
        (∀ W : D.cells → ℕ, Proper W → ∀ k ≤ n, prefixCount W k ≤ prefixCount C k) ∧
        n*(r+c)+(Finset.univ.filter (fun x : D.cells => r ≤ x.val.1 ∧ c ≤ x.val.2)).card ≤ prefixCount C n ∧
        (∀ a : Fin n, (Finset.univ.filter (fun x : D.cells => C x = a.val ∧ r ≤ x.val.1 ∧ c ≤ x.val.2 ∧ D.rowLen x.val.1 < c+n)).card ≤ 1) ∧
        (∀ a : Fin n, (Finset.univ.filter (fun x : D.cells => C x = a.val ∧ r ≤ x.val.1 ∧ c ≤ x.val.2 ∧ D.colLen x.val.2 < r+n)).card ≤ 1))
  · obtain ⟨r,c,hr,hc,hrn,hcn,C,hC,hbest,hcut,hrow,hcol⟩:=cut
    exact effective D n r c (by omega) hmax.le hr hc hrn hcn C hC hbest hcut hrow hcol
  · exact residual D three box rowH colH n hn hmax noStrip cut before
end OMA.R_mo_203962_R2_H2_R1_H2_R1_H2_R1
