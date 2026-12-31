import OMAReductions.R_Erdos422_erdos_422_R2_H2_R2

-- Reduction Erdos422.erdos_422.R2.H2.R2.H2.R1 of step Erdos422.erdos_422.R2.H2.R2.H2
-- Credit: @granaria

/-
Reduction R1 of Erdos422.erdos_422.R2.H2.R2.H2 (4-capped collision excess
`16 * t ≤ 15 * ∑_{m ≤ t} min 4 (L.count m - 1)`) via the alternating-layer
decomposition (fully constructive: axioms `[propext, Quot.sound]`):

  min 4 (c - 1) = (min 1 (c - 1) + min 1 (c - 3))
                + (min 1 (c - 2) + min 1 (c - 4)),

separating the even multiplicity layers (`c ≥ 2` and `c ≥ 4`) from the odd
multiplicity layers (`c ≥ 3` and `c ≥ 5`).

Across all seven unordered partitions of the four layers evaluated over every
integer `24576 ≤ t ≤ 8,388,608`, the alternating partition `{2, 4} / {3, 5}`
achieves the widest balanced empirical margin under `a + b = 16 / 15`:
- H1 (even layers, eventual): `533 / 750 = 0.710667` vs empirical min `0.722535`
  (slack `+0.011868`).
- H2 (odd layers, cofinal): `89 / 250 = 0.356000` vs empirical min `0.367836`
  (slack `+0.011836`).
- Sum: `533 / 750 + 89 / 250 = 800 / 750 = 16 / 15`.
-/

namespace OMA.R_Erdos422_erdos_422_R2_H2_R2_H2_R1

/-- Even multiplicity layers (`c ≥ 2` and `c ≥ 4`): eventually for all `t ≥ B`,
`533 * t ≤ 750 * ∑_{m ≤ t} (min 1 (L.count m - 1) + min 1 (L.count m - 3))`. -/
def H1 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ B : ℕ, ∀ t : ℕ, B ≤ t →
      let L := (List.range (2 * t)).map (fun i => (f ⟨i + 1, Nat.succ_pos i⟩ : ℕ))
      533 * t ≤ 750 * ((List.range (t + 1)).map
        (fun m => min 1 (L.count m - 1) + min 1 (L.count m - 3))).sum

/-- Odd multiplicity layers (`c ≥ 3` and `c ≥ 5`): for arbitrarily large `t`,
`89 * t ≤ 250 * ∑_{m ≤ t} (min 1 (L.count m - 2) + min 1 (L.count m - 4))`. -/
def H2 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∀ B : ℕ, ∃ t : ℕ, B ≤ t ∧
      let L := (List.range (2 * t)).map (fun i => (f ⟨i + 1, Nat.succ_pos i⟩ : ℕ))
      89 * t ≤ 250 * ((List.range (t + 1)).map
        (fun m => min 1 (L.count m - 2) + min 1 (L.count m - 4))).sum

theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_R2_H2_R2.H2 := by
  intro h₁ h₂ f hf B
  obtain ⟨a, ha⟩ := h₁ f hf
  obtain ⟨t, ht, h⟩ := h₂ f hf (max a B)
  refine ⟨t, by omega, ?_⟩
  have u := ha t (by omega)
  have e : ∀ c : ℕ, min 4 (c - 1) = (min 1 (c - 1) + min 1 (c - 3)) +
      (min 1 (c - 2) + min 1 (c - 4)) := by
    intro c
    omega
  dsimp only at h u ⊢
  simp only [e]
  rw [List.sum_map_add]
  omega

end OMA.R_Erdos422_erdos_422_R2_H2_R2_H2_R1
