import OMAReductions.R_oeis_a284024_R1

/- Two exterior conditions protect the axis of Rule 782. The interior patch extends to
(10,5). There the two interior neighbors are on. At the next two sites, the exterior
tests prevent births in alternating updates. The known moving axis and checkerboard
pairing are provided by the parent reduction (PR #141230). The two-anchor
patch for A284027 in oeis-a284027.R1.H2.R2 motivated this extension. -/

namespace OMA.R_oeis_a284024_R1_H2_R2
open OMA.S_oeis_a284024 (cell)
open OMA.R_oeis_a284024_R1.Rule782

/- Row j stores the bits at x ≥ j in the reflected first octant. At time 22+k
we certify the square of radius 20-k, so all inputs to the next update lie
inside the preceding square. -/
/- The rows store the D4-symmetric time slices from 22 through 30. A row is
indexed by the smaller absolute coordinate and a bit by the larger. The
square being checked shrinks by one at each update. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private lemma finite_core :
    (∀ t : ℕ, 22 ≤ t → t < 30 → cell 782 t 2 1 = true) ∧
    (∀ i j : ℤ, i.natAbs ≤ 12 → j.natAbs ≤ 12 →
      cell 782 30 i j = ((#[3, 863574, 1364640, 535184, 304240, 70272, 1297728, 1511424, 2073856, 1561088, 1280000, 65536, 507904, 65536, 65536] : Array ℕ)[min i.natAbs j.natAbs]?.getD 0).testBit
        (max i.natAbs j.natAbs)) := by
  let rows : Array (Array ℕ) := #[
    #[2064387, 1568022, 1283232, 67656, 508992, 66176, 67136, 256],
    #[1507329, 239894, 1646248, 1329240, 877664, 279168, 232512, 66816],
    #[1441793, 633108, 613052, 2017912, 603184, 281216, 170304, 66816, 66560],
    #[1966083, 568596, 119444, 1805176, 605328, 346752, 176448, 70912, 232960, 66560],
    #[720899, 699702, 54144, 1255888, 535680, 346752, 238912, 70912, 511744, 67072, 65536],
    #[65537, 1748342, 553760, 1517776, 664576, 351872, 238912, 282624, 879872, 279040, 229376, 65536],
    #[65537, 1224020, 1667616, 1936080, 926784, 489088, 189760, 290816, 1649920, 281088, 163840, 65536, 65536],
    #[65539, 503124, 1168032, 559760, 304224, 209536, 183616, 1388544, 1811712, 1399296, 165888, 65536, 229376, 65536],
    #[3, 863574, 1364640, 535184, 304240, 70272, 1297728, 1511424, 2073856, 1561088, 1280000, 65536, 507904, 65536, 65536]]
  let sample (k : ℕ) (i j : ℤ) : Bool :=
    (((rows[k]?.getD #[])[min i.natAbs j.natAbs]?.getD 0).testBit (max i.natAbs j.natAbs))
  let rule (c e w n s : Bool) := (782 : ℕ).testBit
    (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
  have init : ∀ i j : Fin 21, cell 782 22 (i.val : ℤ) (j.val : ℤ) =
      sample 0 (i.val : ℤ) (j.val : ℤ) := by
    simp only [cell_eq_gridVal 22 (by decide)]
    dsimp only [sample, rows]
    decide +kernel
  have step : ∀ k : Fin 8, ∀ i j : Fin 21,
      i.val+k.val+1 ≤ 20 → j.val+k.val+1 ≤ 20 →
      rule (sample k i j) (sample k ((i.val : ℤ)+1) j)
        (sample k ((i.val : ℤ)-1) j) (sample k i ((j.val : ℤ)+1))
        (sample k i ((j.val : ℤ)-1)) = sample (k.val+1) i j := by
    dsimp only [rule, sample, rows]
    decide +kernel
  have scan (k : ℕ) (hk : k ≤ 8) (i j : ℤ) (hi : i.natAbs+k ≤ 20) (hj : j.natAbs+k ≤ 20) :
      cell 782 (22+k) i j = sample k i j := by
    induction k generalizing i j with
    | zero =>
      rw [cell_natAbs]
      exact init ⟨i.natAbs, by omega⟩ ⟨j.natAbs, by omega⟩
    | succ k ih =>
      rw [cell_natAbs, show 22+(k+1) = (22+k)+1 by omega, Rule782Core.evolve]
      rw [ih (by omega) (i.natAbs : ℤ) (j.natAbs : ℤ) (by omega) (by omega),
        ih (by omega) ((i.natAbs : ℤ)+1) (j.natAbs : ℤ) (by omega) (by omega),
        ih (by omega) ((i.natAbs : ℤ)-1) (j.natAbs : ℤ) (by omega) (by omega),
        ih (by omega) (i.natAbs : ℤ) ((j.natAbs : ℤ)+1) (by omega) (by omega),
        ih (by omega) (i.natAbs : ℤ) ((j.natAbs : ℤ)-1) (by omega) (by omega)]
      exact step ⟨k, by omega⟩ ⟨i.natAbs, by omega⟩ ⟨j.natAbs, by omega⟩ hi hj
  constructor
  · intro t ht hu
    obtain ⟨k, rfl⟩ : ∃ k, t=22+k := ⟨t-22, by omega⟩
    have hk : k < 8 := by omega
    rw [scan k (by omega) 2 1 (by change 2+k ≤ 20; omega) (by change 1+k ≤ 20; omega)]
    dsimp only [sample,rows]
    interval_cases k <;> decide +kernel
  · intro i j hi hj
    exact scan 8 (by decide) i j (by omega) (by omega)

def H1 : Prop := ∀ t : ℕ, 30 ≤ t → t % 2 = 0 →
  cell 782 t 11 3 = true ∨ cell 782 t 12 4 = true

def H2 : Prop := ∀ t : ℕ, 30 ≤ t → t % 2 = 1 →
  cell 782 t 12 5 = cell 782 t 11 6

section

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_oeis_a284024_R1.H2 := by
  intro h₁ h₂
  let Patch (t : ℕ) : Prop :=
    cell 782 t 2 1 = true ∧
    cell 782 t 2 2 = false ∧
    cell 782 t 3 1 = false ∧
    cell 782 t 3 2 = false ∧
    cell 782 t 3 3 = false ∧
    cell 782 t 4 1 = true ∧
    cell 782 t 4 2 = false ∧
    cell 782 t 4 3 = true ∧
    cell 782 t 5 2 = true ∧
    cell 782 t 5 3 = false ∧
    cell 782 t 5 5 = false ∧
    cell 782 t 6 1 = true ∧
    cell 782 t 6 2 = false ∧
    cell 782 t 6 3 = false ∧
    cell 782 t 6 4 = true ∧
    cell 782 t 6 5 = false ∧
    cell 782 t 7 1 = false ∧
    cell 782 t 7 2 = true ∧
    cell 782 t 7 3 = true ∧
    cell 782 t 7 4 = false ∧
    cell 782 t 7 5 = true ∧
    cell 782 t 8 2 = false ∧
    cell 782 t 8 3 = false ∧
    cell 782 t 8 4 = false ∧
    cell 782 t 8 5 = false ∧
    cell 782 t 9 1 = false ∧
    cell 782 t 9 2 = true ∧
    cell 782 t 9 3 = true ∧
    cell 782 t 9 4 = false ∧
    cell 782 t 9 5 = true ∧
    cell 782 t 10 1 = true ∧
    cell 782 t 10 2 = false ∧
    cell 782 t 10 3 = false ∧
    cell 782 t 10 4 = true ∧
    cell 782 t 10 5 = false ∧
    cell 782 t 11 4 = false ∧
    cell 782 t 11 5 = false
  have initial : Patch 30 := by
    simp (disch := decide) only [Patch, finite_core.2] <;> decide +kernel
  have advance (t : ℕ) (ht : 30 ≤ t) (state : Patch t) : Patch (t+1) := by
    obtain ⟨v2_1, v2_2, v3_1, v3_2, v3_3, v4_1, v4_2, v4_3, v5_2, v5_3, v5_5, v6_1, v6_2, v6_3, v6_4, v6_5, v7_1, v7_2, v7_3, v7_4, v7_5, v8_2, v8_3, v8_4, v8_5, v9_1, v9_2, v9_3, v9_4, v9_5, v10_1, v10_2, v10_3, v10_4, v10_5, v11_4, v11_5⟩ := state
    have v2_0 := (safeAxis t (by omega)).2
    have v3_0 : cell 782 t 3 0 = false := (Rule782Core.invariant t (by omega)).2 3 (by decide) (by omega)
    have v4_0 : cell 782 t 4 0 = false := (Rule782Core.invariant t (by omega)).2 4 (by decide) (by omega)
    have v5_0 : cell 782 t 5 0 = false := (Rule782Core.invariant t (by omega)).2 5 (by decide) (by omega)
    have v6_0 : cell 782 t 6 0 = false := (Rule782Core.invariant t (by omega)).2 6 (by decide) (by omega)
    have v7_0 : cell 782 t 7 0 = false := (Rule782Core.invariant t (by omega)).2 7 (by decide) (by omega)
    have v8_0 : cell 782 t 8 0 = false := (Rule782Core.invariant t (by omega)).2 8 (by decide) (by omega)
    have v9_0 : cell 782 t 9 0 = false := (Rule782Core.invariant t (by omega)).2 9 (by decide) (by omega)
    have v10_0 : cell 782 t 10 0 = false := (Rule782Core.invariant t (by omega)).2 10 (by decide) (by omega)
    have v2_3 := (cell_swap t 3 2).trans v3_2
    have v3_4 := (cell_swap t 4 3).trans v4_3
    have v5_6 := (cell_swap t 6 5).trans v6_5
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v2_1, v3_1, v2_2, v2_0]
      cases cell 782 t 1 1 <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v2_2, v3_2, cell_swap t 2 1, v2_3, v2_1] <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v3_1, v4_1, v2_1, v3_2, v3_0] <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v3_2, v4_2, v2_2, v3_3, v3_1] <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v3_3, v4_3, v2_3, v3_4, v3_2] <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v4_1, v3_1, v4_2, v4_0]
      cases cell 782 t 5 1 <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v4_2, v5_2, v3_2, v4_3, v4_1] <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v4_3, v5_3, v3_3, v4_2]
      cases cell 782 t 4 4 <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v5_2, v6_2, v4_2, v5_3]
      cases cell 782 t 5 1 <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v5_3, v6_3, v4_3, v5_2]
      cases cell 782 t 5 4 <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v5_5, v6_5, cell_swap t 5 4, v5_6]
      cases cell 782 t 5 4 <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v6_1, v7_1, v6_2, v6_0]
      cases cell 782 t 5 1 <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v6_2, v7_2, v5_2, v6_3, v6_1] <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v6_3, v7_3, v5_3, v6_4, v6_2] <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v6_4, v7_4, v6_5, v6_3]
      cases cell 782 t 5 4 <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v6_5, v7_5, v5_5, v6_4]
      cases cell 782 t 6 6 <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v7_1, v6_1, v7_2, v7_0]
      cases cell 782 t 8 1 <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v7_2, v8_2, v6_2, v7_3, v7_1] <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v7_3, v8_3, v6_3, v7_4, v7_2] <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v7_4, v8_4, v6_4, v7_5, v7_3] <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v7_5, v8_5, v6_5, v7_4]
      cases cell 782 t 7 6 <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v8_2, v9_2, v7_2, v8_3]
      cases cell 782 t 8 1 <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v8_3, v9_3, v7_3, v8_4, v8_2] <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v8_4, v9_4, v7_4, v8_5, v8_3] <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v8_5, v9_5, v7_5, v8_4]
      cases cell 782 t 8 6 <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v9_1, v10_1, v9_2, v9_0]
      cases cell 782 t 8 1 <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v9_2, v10_2, v8_2, v9_3, v9_1] <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v9_3, v10_3, v8_3, v9_4, v9_2] <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v9_4, v10_4, v8_4, v9_5, v9_3] <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v9_5, v10_5, v8_5, v9_4]
      cases cell 782 t 9 6 <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v10_1, v9_1, v10_2, v10_0]
      cases cell 782 t 11 1 <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v10_2, v9_2, v10_3, v10_1]
      cases cell 782 t 11 2 <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v10_3, v9_3, v10_4, v10_2]
      cases cell 782 t 11 3 <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v10_4, v9_4, v10_5, v10_3]
      cases cell 782 t 11 4 <;> rfl
    · rw [Rule782Core.evolve]
      norm_num only
      rw [v10_5, v9_5, v10_4, v11_5]
      cases cell 782 t 10 6 <;> rfl
    · by_cases he : t % 2 = 0
      · rw [Rule782Core.evolve]
        norm_num only
        rw [v11_4, v10_4, v11_5]
        rcases h₁ t ht he with ha | hb
        · rw [ha]
          cases cell 782 t 12 4 <;> rfl
        · rw [hb]
          cases cell 782 t 11 3 <;> rfl
      · exact (Rule782Core.paired t 11 4 (by omega)).trans v11_4
    · by_cases ho : t % 2 = 1
      · rw [Rule782Core.evolve]
        norm_num only
        rw [v11_5, v10_5, v11_4, h₂ t ht ho]
        cases cell 782 t 11 6 <;> rfl
      · exact (Rule782Core.paired t 11 5 (by omega)).trans v11_5
  have all_patches (t : ℕ) (ht : 30 ≤ t) : Patch t := by
    induction t, ht using Nat.le_induction with
    | base => exact initial
    | succ t ht ih => exact advance t ht ih
  have support (t : ℕ) (ht : 22 ≤ t) : cell 782 t 2 1 = true := by
    by_cases hlate : 30 ≤ t
    · exact (all_patches t hlate).1
    · exact finite_core.1 t ht (by omega)
  intro t ht _ silent
  have diag : cell 782 (t+1) 1 1 = false := by
    rw [Rule782Core.evolve]
    norm_num only
    rw [cell_swap t 1 0, cell_swap t 2 1, support t ht, silent]
    cases cell 782 t 1 1 <;> rfl
  rw [show t+2 = (t+1)+1 by omega, Rule782Core.evolve]
  norm_num only
  rw [cell_neg_j (t+1) 1 1, diag, (safeAxis (t+1) (by omega)).1,
    (safeAxis (t+1) (by omega)).2]
  cases cell 782 (t+1) 1 0 <;> rfl

end

end OMA.R_oeis_a284024_R1_H2_R2
