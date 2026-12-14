import OMAStatements.S_arxiv_1805_02156
import Mathlib

namespace OMA.R_arxiv_1805_02156_R1

open OMA.S_arxiv_1805_02156 Filter

/-- A uniform strong colouring estimate for individual graphs at large degree. -/
def H1 : Prop :=
  ∀ a : ℝ, 9 / 2 < a → ∃ D : ℕ, ∀ (n m : ℕ) (G : MultiGraph n m),
    planar G → D ≤ maximumDegree G →
    ((strongConflictGraph G).chromaticNumber.toNat : ℝ) ≤ a * maximumDegree G

/-- A family of planar multigraphs with bounded additive loss from slope 9/2. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ D : ℕ, ∃ (n m : ℕ) (G : MultiGraph n m),
    planar G ∧ D ≤ maximumDegree G ∧
    9 / 2 * (maximumDegree G : ℝ) - C ≤ (strongConflictGraph G).chromaticNumber.toNat

lemma cap (h : H1) (a : ℝ) (ha : 9 / 2 < a) :
    ∀ᶠ d : ℕ in atTop,
      BddAbove {x : ℕ | ∃ (n m : ℕ) (G : MultiGraph n m),
        planar G ∧ maximumDegree G = d ∧ (strongConflictGraph G).chromaticNumber.toNat = x} ∧
      (planarStrongIndex d : ℝ) ≤ a * d := by
  obtain ⟨D, hu⟩ := h a ha
  filter_upwards [eventually_ge_atTop D] with d hd
  have ha0 : 0 ≤ a := by linarith
  have hb : ∀ x ∈ {x : ℕ | ∃ (n m : ℕ) (G : MultiGraph n m),
      planar G ∧ maximumDegree G = d ∧ (strongConflictGraph G).chromaticNumber.toNat = x},
      x ≤ ⌊a * d⌋₊ := by
    rintro x ⟨n, m, G, hp, he, rfl⟩
    apply Nat.le_floor
    subst d
    exact hu n m G hp hd
  refine ⟨⟨_, hb⟩, ?_⟩
  have hle : planarStrongIndex d ≤ ⌊a * d⌋₊ := csSup_le' hb
  exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1805_02156.main := by
  intro hu hl
  let r := fun d : ℕ => (planarStrongIndex d : ℝ) / (2 * (d : ℝ) - 1)
  have upper : ∀ y : ℝ, 9 / 4 < y → ∀ᶠ d : ℕ in atTop, r d < y := by
    intro y hy
    obtain ⟨N, hN⟩ := exists_nat_gt (y / (y - 9 / 4))
    filter_upwards [cap hu (y + 9 / 4) (by linarith), eventually_ge_atTop N,
      eventually_ge_atTop 1] with d hcap hd hd1
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hgap := (div_lt_iff₀ (by linarith : 0 < y - 9 / 4)).mp
      (hN.trans_le (Nat.cast_le.mpr hd))
    apply (div_lt_iff₀ (by linarith : 0 < 2 * (d : ℝ) - 1)).mpr
    linarith [hcap.2]
  have hb : IsBoundedUnder (· ≤ ·) atTop r :=
    isBoundedUnder_of_eventually_le ((upper 3 (by norm_num)).mono fun _ h => h.le)
  have hc : IsCoboundedUnder (· ≤ ·) atTop r := by
    refine isCoboundedUnder_le_of_le atTop (x := min 0 (r 0)) ?_
    intro d
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst d
      exact min_le_right _ _
    · have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
      exact (min_le_left _ _).trans (div_nonneg (by positivity) (by linarith))
  refine le_antisymm ((limsup_le_iff hc hb).mpr upper) ((le_limsup_iff hc hb).mpr ?_)
  intro y hy
  obtain ⟨C, hw⟩ := hl
  obtain ⟨N, hN⟩ := exists_nat_gt ((C - y) / (9 / 2 - 2 * y))
  obtain ⟨D, hD⟩ := eventually_atTop.1 (cap hu 5 (by norm_num))
  apply frequently_atTop.mpr
  intro M
  obtain ⟨n, m, G, hp, hd, hwit⟩ := hw (M + N + D + 1)
  let d := maximumDegree G
  change M + N + D + 1 ≤ d at hd
  refine ⟨d, by omega, ?_⟩
  have hle : (strongConflictGraph G).chromaticNumber.toNat ≤ planarStrongIndex d :=
    le_csSup (hD d (by omega)).1 ⟨n, m, G, hp, rfl, rfl⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hgap := (div_lt_iff₀ (by linarith : 0 < 9 / 2 - 2 * y)).mp
    (hN.trans_le (Nat.cast_le.mpr (show N ≤ d by omega)))
  apply (lt_div_iff₀ (by linarith : 0 < 2 * (d : ℝ) - 1)).mpr
  change 9 / 2 * (d : ℝ) - C ≤ _ at hwit
  linarith [hwit.trans (Nat.cast_le.mpr hle)]

end OMA.R_arxiv_1805_02156_R1
