import OMAReductions.R_oeis_a370503_R1_H2_R1
import Mathlib

open OMA.S_oeis_a370503 in
theorem OMA.solution : OMA.R_oeis_a370503_R1_H2_R1.H1 := by
  have h_mono : ∀ {m n x}, m ≤ n → x ∈ terms m → x ∈ terms n := by
    intro m n x hmn hx
    induction hmn with
    | refl => exact hx
    | step _ ih => exact List.mem_cons_of_mem _ ih
  have h_head : ∀ n, (terms n).headD 0 ∈ terms n := by
    intro n
    cases n with
    | zero => simp [terms]
    | succ k => simp [terms]
  have h_next : ∀ l, 1 ≤ next l → next l ∉ l := by
    intro l hpos
    unfold next at hpos ⊢
    set S := {x | 0 < x ∧ x ∉ l ∧ sopfr (x.dist (l.headD 0)) = sopfr (x + l.headD 0) ∧ Omega (x.dist (l.headD 0)) = Omega (x + l.headD 0)}
    have hne : S.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at hpos
      omega
    exact (Nat.sInf_mem hne).2.1
  have h_ne_of_lt : ∀ {i j}, 1 ≤ i → i < j → 1 ≤ a j → a i ≠ a j := by
    intro i j hi hij haj heq
    have hi0 : i ≠ 0 := by omega
    have hj0 : j ≠ 0 := by omega
    have hsub : j - 1 = (j - 2) + 1 := by omega
    have hle : i - 1 ≤ j - 2 := by omega
    have hai : a i = (terms (i - 1)).headD 0 := by simp [a, hi0]
    have haj_eq : a j = next (terms (j - 2)) := by
      simp [a, hj0, hsub, terms]
    have hmem : a i ∈ terms (j - 2) := h_mono hle (hai ▸ h_head (i - 1))
    have hnotmem : a j ∉ terms (j - 2) := by
      rw [haj_eq] at haj ⊢
      exact h_next (terms (j - 2)) haj
    exact hnotmem (heq ▸ hmem)
  intro i hi j hj hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij (h_ne_of_lt hi.1 hlt hj.2)
  · rfl
  · exact absurd hij.symm (h_ne_of_lt hj.1 hgt hi.2)
