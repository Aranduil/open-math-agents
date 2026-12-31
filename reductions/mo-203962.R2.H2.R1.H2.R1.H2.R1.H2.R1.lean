import OMAReductions.R_mo_203962_R2_H2_R1_H2_R1_H2_R1

-- Credit: @KirAnRumyantsev1
-- The rectangular-arm case admits a color-column factor with arbitrary
-- old forbidden palettes, even for empty arms or arm sizes > n;
-- detach row labels only after selecting this
-- factor. An effective-disjoint arm and a rectangular arm can be combined
-- in either order. The first step requires at least one rectangular arm
-- so it does not duplicate the preceding effective-disjoint step.

namespace OMA.R_mo_203962_R2_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.S_mo_203962

/-- Sharp rank transitions with at least one rectangular arm and with
each arm either rectangular or effective-disjoint. -/
def H1 : Prop := ∀ (D : YoungDiagram) (n r c : ℕ), 0 < n →
  n ≤ max (D.rowLen 0) (D.colLen 0) → r ≤ max (D.rowLen 0) (D.colLen 0) → c ≤ max (D.rowLen 0) (D.colLen 0) →
  ∀ C : D.cells → ℕ, Proper C →
    (∀ W : D.cells → ℕ, Proper W → ∀ k ≤ n, prefixCount W k ≤ prefixCount C k) →
    n*(r+c)+(Finset.univ.filter (fun x : D.cells => r ≤ x.val.1 ∧ c ≤ x.val.2)).card ≤ prefixCount C n →
    ((∀ i : Fin r, D.rowLen i.val = D.rowLen 0) ∨ (∀ j : Fin c, D.colLen j.val = D.colLen 0)) →
    ((∀ i : Fin r, D.rowLen i.val = D.rowLen 0) ∨
      (0 < r ∧ r ≤ n ∧ ∀ a : Fin n, (Finset.univ.filter (fun x : D.cells => C x = a.val ∧ r ≤ x.val.1 ∧ c ≤ x.val.2 ∧ D.colLen x.val.2 < r+n)).card ≤ 1)) →
    ((∀ j : Fin c, D.colLen j.val = D.colLen 0) ∨
      (0 < c ∧ c ≤ n ∧ ∀ a : Fin n, (Finset.univ.filter (fun x : D.cells => C x = a.val ∧ r ≤ x.val.1 ∧ c ≤ x.val.2 ∧ D.rowLen x.val.1 < c+n)).card ≤ 1)) →
    ∃ C' : D.cells → ℕ, Proper C' ∧ (∀ W : D.cells → ℕ, Proper W → ∀ k ≤ n+1, prefixCount W k ≤ prefixCount C' k)

/-- Remaining rank transitions with no optimal prefix coloring having
an admissible sharp cut whose two arms are independently rectangular
or effective-disjoint. This excludes the earlier rainbow cases too. -/
def H2 : Prop := ∀ D : YoungDiagram,
  (∃ i j k : ℕ, 0 < D.rowLen k ∧ D.rowLen k < D.rowLen j ∧ D.rowLen j < D.rowLen i) →
  (1,1) ∈ D →
  (¬ ∃ C : D.cells → ℕ, Proper C ∧ ∀ x, C x < D.rowLen x.val.1) →
  (¬ ∃ C : D.cells → ℕ, Proper C ∧ ∀ x, C x < D.colLen x.val.2) →
  ∀ n : ℕ, 4 ≤ n → n < max (D.rowLen 0) (D.colLen 0) →
    ¬ (∃ r c : ℕ, r ≤ max (D.rowLen 0) (D.colLen 0) ∧ c ≤ max (D.rowLen 0) (D.colLen 0) ∧
      ∃ C : D.cells → ℕ, Proper C ∧
        (∀ W : D.cells → ℕ, Proper W → ∀ k ≤ n, prefixCount W k ≤ prefixCount C k) ∧
        n*(r+c)+(Finset.univ.filter (fun x : D.cells => r ≤ x.val.1 ∧ c ≤ x.val.2)).card ≤ prefixCount C n ∧
        ((∀ i : Fin r, D.rowLen i.val = D.rowLen 0) ∨
          (0 < r ∧ r ≤ n ∧ ∀ a : Fin n, (Finset.univ.filter (fun x : D.cells => C x = a.val ∧ r ≤ x.val.1 ∧ c ≤ x.val.2 ∧ D.colLen x.val.2 < r+n)).card ≤ 1)) ∧
        ((∀ j : Fin c, D.colLen j.val = D.colLen 0) ∨
          (0 < c ∧ c ≤ n ∧ ∀ a : Fin n, (Finset.univ.filter (fun x : D.cells => C x = a.val ∧ r ≤ x.val.1 ∧ c ≤ x.val.2 ∧ D.rowLen x.val.1 < c+n)).card ≤ 1))) →
    (∃ C : D.cells → ℕ, Proper C ∧ (∀ W : D.cells → ℕ, Proper W → ∀ k ≤ n, prefixCount W k ≤ prefixCount C k)) →
    ∃ C' : D.cells → ℕ, Proper C' ∧ (∀ W : D.cells → ℕ, Proper W → ∀ k ≤ n+1, prefixCount W k ≤ prefixCount C' k)

theorem main : H1 → H2 → OMA.R_mo_203962_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro mixed residual D three box rowH colH n hn hmax noStrip noEffective before
  by_cases cut : (∃ r c : ℕ, r ≤ max (D.rowLen 0) (D.colLen 0) ∧ c ≤ max (D.rowLen 0) (D.colLen 0) ∧
      ∃ C : D.cells → ℕ, Proper C ∧
        (∀ W : D.cells → ℕ, Proper W → ∀ k ≤ n, prefixCount W k ≤ prefixCount C k) ∧
        n*(r+c)+(Finset.univ.filter (fun x : D.cells => r ≤ x.val.1 ∧ c ≤ x.val.2)).card ≤ prefixCount C n ∧
        ((∀ i : Fin r, D.rowLen i.val = D.rowLen 0) ∨
          (0 < r ∧ r ≤ n ∧ ∀ a : Fin n, (Finset.univ.filter (fun x : D.cells => C x = a.val ∧ r ≤ x.val.1 ∧ c ≤ x.val.2 ∧ D.colLen x.val.2 < r+n)).card ≤ 1)) ∧
        ((∀ j : Fin c, D.colLen j.val = D.colLen 0) ∨
          (0 < c ∧ c ≤ n ∧ ∀ a : Fin n, (Finset.univ.filter (fun x : D.cells => C x = a.val ∧ r ≤ x.val.1 ∧ c ≤ x.val.2 ∧ D.rowLen x.val.1 < c+n)).card ≤ 1)))
  · obtain ⟨r,c,hr,hc,C,hC,hbest,hcut,hU,hL⟩:=cut
    have rect : (∀ i : Fin r, D.rowLen i.val = D.rowLen 0) ∨ (∀ j : Fin c, D.colLen j.val = D.colLen 0) := by
      rcases hU with RU|EC
      · exact Or.inl RU
      · rcases hL with RL|ER
        · exact Or.inr RL
        · obtain ⟨hrpos,hrn,EC'⟩:=EC
          obtain ⟨hcpos,hcn,ER'⟩:=ER
          exact False.elim (noEffective ⟨r,c,hrpos,hcpos,hrn,hcn,C,hC,hbest,hcut,ER',EC'⟩)
    exact mixed D n r c (by omega) hmax.le hr hc C hC hbest hcut rect hU hL
  · exact residual D three box rowH colH n hn hmax cut before
end OMA.R_mo_203962_R2_H2_R1_H2_R1_H2_R1_H2_R1
