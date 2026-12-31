import OMAReductions.R_oeis_a198472_R2_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Source: short_ready and digit_mul in the R2 reduction by @jmillertasirio

/- Two endpoints suffice. If b < x + 4 √x and x ≤ b, then
b - 4 √b < x ≤ b. This leaves 12 or 15 inputs congruent to 6 modulo 12. Cover the whole
progression, even when the input itself is not practical. -/

open OMA.S_oeis_a198472 (IsPractical)
open OMA.R_oeis_a198472_R2 (short_ready digit_mul)

namespace PracticalPairs

-- Each candidate summand is stored as a practical base and a multiplier.
private def value (t : ℕ × ℕ) := t.1 * t.2

private def valid (b : ℕ) (t : ℕ × ℕ) : Bool :=
  (t.1 == 78 || [6, 8, 12, 16, 18, 20, 28, 30, 54, 66].any fun m =>
    0 < t.1 && t.1 % m == 0 && t.1 ≤ 2 * m * m) &&
  0 < t.2 && t.2 ≤ 2 * t.1 && value t ≤ b

private lemma cover (L : List (ℕ × ℕ)) (a n : ℕ) {b x : ℕ}
    (ok : (L.all (valid b)) = true)
    (pairs : ((List.range n).all fun i =>
      L.any fun t => L.any fun u => value t + value u == 2 * (a + 12 * i + 1)) = true)
    (i : ℕ) (hi : i < n) (hx : x = a + 12 * i) :
    ∃ u v : ℕ, IsPractical u ∧ IsPractical v ∧ u + v = 2 * (x + 1) ∧ u ≤ b ∧ v ≤ b := by
  have sound (t) (ht : t ∈ L) : IsPractical (value t) ∧ value t ≤ b := by
    have h := List.all_eq_true.mp ok t ht
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨digit_mul (short_ready h.1.1.1) h.1.1.2 h.1.2, h.2⟩
  have h := List.all_eq_true.mp pairs i (List.mem_range.mpr hi)
  simp only [List.any_eq_true, beq_iff_eq] at h
  obtain ⟨t, ht, u, hu, sum⟩ := h
  obtain ⟨pt, bt⟩ := sound t ht
  obtain ⟨pu, bu⟩ := sound u hu
  exact ⟨value t, value u, pt, pu, hx.symm ▸ sum, bt, bu⟩

end PracticalPairs

theorem OMA.solution : OMA.R_oeis_a198472_R2_H2_R1_H2_R1.H1 := by
  intro p lo hi _ _
  by_cases hp : p ≤ 1352
  · refine ⟨1352, hp, by omega, ?_⟩
    intro x _ hx near _ res
    have bound : Nat.sqrt x < 37 := Nat.sqrt_lt.mpr (by omega)
    -- 1218, 1230, ..., 1350
    exact PracticalPairs.cover
      [(32,34), (40,29), (28,44), (32,40), (42,31), (78,17), (54,25), (104,13)]
      1218 12 (by decide) (by decide) (x / 12 - 101) (by omega) (by omega)
  · refine ⟨1976, by omega, by omega, ?_⟩
    intro x _ hx near _ res
    have bound : Nat.sqrt x < 45 := Nat.sqrt_lt.mpr (by omega)
    -- 1806, 1818, ..., 1974
    exact PracticalPairs.cover
      [(32,52), (54,33), (42,43), (32,58), (56,34), (78,25), (32,61), (42,47), (104,19)]
      1806 15 (by decide) (by decide) (x / 12 - 150) (by omega) (by omega)
