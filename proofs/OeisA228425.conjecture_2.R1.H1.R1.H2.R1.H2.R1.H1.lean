import OMAReductions.R_OeisA228425_conjecture_2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.AdjacentPolygonsHi

local instance (priority := 1100) (n : ℕ) : Decidable n.Prime := Nat.decidablePrime' n

def value (k x y : ℕ) := Nat.polygonalNumber k x + Nat.polygonalNumber (k + 1) y

set_option maxHeartbeats 6000000 in
theorem obstruct (k : ℕ) (lo : 606 < k) (hi : k ≤ 1212) :
    ∃ n : ℕ, 1 < n ∧ ∀ x y : ℕ, 0 < x → 0 < y → x + y = n → ¬ (value k x y).Prime := by
  have tab : ∀ i : Fin 606, ∃ t : Fin 11, ∀ j : Fin (t.val + 1),
      ¬ (value (i.val + 607) (j.val + 1) (t.val + 1 - j.val)).Prime := by
    decide +kernel
  obtain ⟨t, h⟩ := tab ⟨k - 607, by omega⟩
  refine ⟨t.val + 2, by omega, ?_⟩
  intro x y hx hy e
  have bad := h ⟨x - 1, by omega⟩
  change ¬ (value (k - 607 + 607) (x - 1 + 1) (t.val + 1 - (x - 1))).Prime at bad
  rwa [show k - 607 + 607 = k by omega, show x - 1 + 1 = x by omega,
    show t.val + 1 - (x - 1) = y by omega] at bad

end OMA.AdjacentPolygonsHi

theorem OMA.solution : OMA.R_OeisA228425_conjecture_2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k lo hi h
  obtain ⟨n, hn, bad⟩ := OMA.AdjacentPolygonsHi.obstruct k lo hi
  obtain ⟨x, y, hx, hy, e, hp⟩ := h n hn
  exact (bad x y hx hy e hp).elim
