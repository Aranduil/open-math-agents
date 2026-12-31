import OMAReductions.R_oeis_a271644_R1_H2_R2_H1_R1

-- Step oeis-a271644.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a271644.R1.H2.R2.H1.R1
-- Credit: @yidakra
-- H1 := ∀ p : ℕ, 10000 < p → p ≤ 11000 → p.Prime → (p % 40 = 31 ∨ p % 40 = 39) →     ∃ w x y z : ℕ, 0 < w ∧ p = w^2 + x^2 + y^2 + z^2 ∧ IsSquare (w*x + 2*x*y + 2*y*z)

namespace OMA.A271644s
/-- Witnesses `(w, x, y, z, s)` with `w x + 2 x y + 2 y z = s ^ 2`, one for each prime in the range. -/
def W : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 1, 46, 89, 91),
  (1, 58, 33, 75, 94),
  (3, 38, 3, 93, 30),
  (5, 6, 17, 99, 60),
  (3, 50, 75, 45, 120),
  (1, 15, 21, 98, 69),
  (1, 70, 69, 27, 116),
  (1, 26, 79, 59, 116),
  (1, 9, 26, 99, 75),
  (3, 51, 86, 25, 115),
  (1, 2, 103, 5, 38),
  (1, 22, 101, 5, 74),
  (1, 39, 21, 94, 75),
  (1, 25, 2, 101, 23)]
/-- Row test: `p` is outside the two residue classes, or has a small divisor, or a witness fits. -/
def r (p : ℕ) : Bool :=
  (p % 40 != 31 && p % 40 != 39) || (List.range' 2 103).any (fun m => p % m == 0) ||
    W.any fun t => Nat.blt 0 t.1 && p == t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2.1 ^ 2 &&
      t.1 * t.2.1 + 2 * t.2.1 * t.2.2.1 + 2 * t.2.2.1 * t.2.2.2.1 == t.2.2.2.2 * t.2.2.2.2
lemma T : ((List.range 1000).all fun k => r (10001 + k)) = true := by
  decide +kernel
end OMA.A271644s

open OMA.A271644s in
theorem OMA.solution : OMA.R_oeis_a271644_R1_H2_R2_H1_R1.H1 := by
  intro p h1 h2 hp hm
  have h := List.all_eq_true.1 T (p - 10001) (List.mem_range.2 (by omega))
  rw [show 10001 + (p - 10001) = p by omega] at h
  simp only [r, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.any_eq_true,
    List.mem_range'_1, Nat.blt_eq] at h
  rcases h with (h | ⟨m, hm2, hd⟩) | ⟨⟨w, x, y, z, s⟩, -, ⟨h0, hs⟩, hq⟩
  · omega
  · rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero hd) with e | e <;> omega
  · exact ⟨w, x, y, z, h0, hs, s, hq⟩
