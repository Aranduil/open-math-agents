import OMAReductions.R_OeisA228425_conjecture_2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A228425
namespace OMA.AdjacentPolygons

local instance (priority := 1100) (n : ℕ) : Decidable n.Prime := Nat.decidablePrime' n

def value (k x y : ℕ) := Nat.polygonalNumber k x + Nat.polygonalNumber (k + 1) y

/- Index a total by t = n − 2 and a split by j = x − 1.
The dependent bound on j enforces positivity of both summands. -/
set_option maxHeartbeats 3000000 in
theorem obstruct (k : ℕ) (lo : 303 < k) (hi : k ≤ 606) :
    ∃ n : ℕ, 1 < n ∧ n ≤ 14 ∧
      ∀ x y : ℕ, 0 < x → 0 < y → x + y = n → ¬ (value k x y).Prime := by
  have tab : ∀ i : Fin 303, ∃ t : Fin 13, ∀ j : Fin (t.val + 1),
      ¬ (value (i.val + 304) (j.val + 1) (t.val + 1 - j.val)).Prime := by
    decide +kernel
  obtain ⟨t, h⟩ := tab ⟨k - 304, by omega⟩
  refine ⟨t.val + 2, by omega, by omega, ?_⟩
  intro x y hx hy e
  have bad := h ⟨x - 1, by omega⟩
  change ¬ (value (k - 304 + 304) (x - 1 + 1) (t.val + 1 - (x - 1))).Prime at bad
  rwa [show k - 304 + 304 = k by omega, show x - 1 + 1 = x by omega,
    show t.val + 1 - (x - 1) = y by omega] at bad

/-- No lower uniform cutoff works. At order 597 every total from 2 to 13 succeeds. -/
theorem sharp : ∀ t : Fin 12, ∃ j : Fin (t.val + 1),
    (value 597 (j.val + 1) (t.val + 1 - j.val)).Prime := by
  decide +kernel

end OMA.AdjacentPolygons

theorem OMA.solution : OMA.R_OeisA228425_conjecture_2_R1_H1_R1_H2_R1.H1 := by
  intro k lo hi h
  obtain ⟨n, hn, -, bad⟩ := OMA.AdjacentPolygons.obstruct k lo hi
  obtain ⟨x, y, hx, hy, e, hp⟩ := h n hn
  exact (bad x y hx hy e hp).elim
