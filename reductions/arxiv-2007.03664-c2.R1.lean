import OMAStatements.S_arxiv_2007_03664_c2

-- Reduction arxiv-2007.03664-c2.R1 of Wang Conjecture 1.2 (arXiv:2007.03664)
-- Credit: @para1lel
-- Exact-equivalence 4-step reduction (`main : H1 -> H2 -> H3 -> H4 -> target`, with
-- `main_iff : target <-> H1 /\ H2 /\ H3 /\ H4` certifying zero strengthening) proving
-- unconditionally in Lean 4 via `PowerSeries Int -> PowerSeries (ZMod 2)` ring algebra:
--   1. General integrality and mod-2 parity transfer (`even_iff_coeff_mod2_eq_zero`), plus
--      `ParityType` congruence invariance (`parityType_congr_mod2`), index-shift invariance
--      (`parityType_shift_one`), and exact 2-dissection density equivalence
--      (`parityType_three_quarters_iff`).
--   2. Unconditional elimination of 5 of the 23 mock theta functions via exact mod-2 identities:
--      - `f3 == phi3 (mod 2)` (Frobenius squaring in characteristic 2);
--      - `phi6 == phi3 (mod 2)` (even/odd Pochhammer splitting and unit cancellation);
--      - `chi3 == gamma6 (mod 2)` (sign reduction in characteristic 2);
--      - `mu2 == U08 (mod 2)` (sign reduction and Frobenius squaring);
--      - Finite q-Chu-Vandermonde / Durfee square theorem (`durfeeH_eq_inv_poch2`) proving
--        `f3(N) == p(N) (mod 2)` (Wang Theorem 4.1 mod 2);
--      - Exact telescoping of `twoMu6` in `PowerSeries (ZMod 2)` proving `twoMu6(2k + 1)` is
--        always even and `twoMu6(2k) == p(k) == f3(k) (mod 2)`, hence unconditionally proving
--        `ParityType twoMu6 (3 / 4) <-> ParityType f3 (1 / 2)`.
--   3. Exact 4-way split of the 18 remaining core functions by order and parity type:
--      - H1: Order-3 & Order-6 (1/2, 1/2) core (`f3, chi3, psi6` — discharges 7 of 23 incl. `twoMu6`);
--      - H2: Order-5 (1/2, 1/2) family (`phi0, phi1, chi0, chi1`);
--      - H3: Orders 2, 7, 8, 10 (1/2, 1/2) families (`mu2, F07, F17, F27, S08, S18, X10, chi10` — discharges `U08`);
--      - H4: Remaining (3/4, 1/4) biased-parity family (`f0, f1, lambda6`).

namespace OMA.R_arxiv_2007_03664_c2_R1

open Filter PowerSeries OMA.S_arxiv_2007_03664_c2
open scoped BigOperators

/-! ## Section 1: General `ParityType` Congruence, Shift, and 2-Dissection Theorems -/

/-- Two sequences with identical coefficient parity have identical `ParityType`. -/
theorem parityType_congr_mod2 {c₁ c₂ : ℕ → ℚ} {a : ℝ}
    (h : ∀ n : ℕ, (∃ m : ℤ, c₁ n = 2 * m) ↔ (∃ m : ℤ, c₂ n = 2 * m)) :
    ParityType c₁ a ↔ ParityType c₂ a := by
  classical
  unfold ParityType
  have heq : (fun N : ℕ =>
      ((((Finset.range (N + 1)).filter (fun n => ∃ m : ℤ, c₁ n = 2 * m)).card : ℝ) /
        ((N : ℝ) + 1))) =
      (fun N : ℕ =>
      ((((Finset.range (N + 1)).filter (fun n => ∃ m : ℤ, c₂ n = 2 * m)).card : ℝ) /
        ((N : ℝ) + 1))) := by
    funext N
    congr 2
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro n _
    exact h n
  rw [heq]

/-- Shifting a sequence by one index preserves its `ParityType`. -/
theorem parityType_shift_one {c₁ c₂ : ℕ → ℚ} {a : ℝ}
    (h : ∀ n : ℕ, (∃ m : ℤ, c₁ (n + 1) = 2 * m) ↔ (∃ m : ℤ, c₂ n = 2 * m)) :
    ParityType c₁ a ↔ ParityType c₂ a := by
  classical
  have hcard : ∀ N : ℕ,
      (((Finset.range (N + 2)).filter (fun n => ∃ m : ℤ, c₁ n = 2 * m)).card : ℝ) =
      (((Finset.range (N + 1)).filter (fun n => ∃ m : ℤ, c₂ n = 2 * m)).card : ℝ) +
      (if ∃ m : ℤ, c₁ 0 = 2 * m then (1 : ℝ) else 0) := by
    intro N
    have hsplit : (Finset.range (N + 2)).filter (fun n => ∃ m : ℤ, c₁ n = 2 * m) =
        ((Finset.range (N + 1)).filter (fun n => ∃ m : ℤ, c₂ n = 2 * m)).image (· + 1) ∪
        (if ∃ m : ℤ, c₁ 0 = 2 * m then ({0} : Finset ℕ) else ∅) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
      cases k with
      | zero =>
        split_ifs with h0
        · simp [h0]
        · simp [h0]
      | succ n =>
        split_ifs with h0
        · simp [h n]
        · simp [h n]
    have hdisj : Disjoint
        (((Finset.range (N + 1)).filter (fun n => ∃ m : ℤ, c₂ n = 2 * m)).image (· + 1))
        (if ∃ m : ℤ, c₁ 0 = 2 * m then ({0} : Finset ℕ) else ∅) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rcases Finset.mem_image.1 hk1 with ⟨n, _, rfl⟩
      split_ifs at hk2 <;> simp at hk2
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Nat.succ_injective]
    split_ifs <;> simp
  have hratio : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / ((N : ℝ) + 2)) atTop (nhds 1) := by
    have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 2)) atTop (nhds 0) := by
      have hden : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
        tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hden
    have heq : (fun N : ℕ => ((N : ℝ) + 1) / ((N : ℝ) + 2)) =
        (fun N : ℕ => (1 : ℝ) - 1 / ((N : ℝ) + 2)) := by
      funext N
      have hne : (N : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
    rw [heq]
    simpa using tendsto_const_nhds.sub h1
  have herr : ∀ b : ℝ, Tendsto (fun N : ℕ => b / ((N : ℝ) + 2)) atTop (nhds 0) := by
    intro b
    have hden : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hden
  unfold ParityType
  let f₁ : ℕ → ℝ := fun N =>
    (((Finset.range (N + 1)).filter (fun n => ∃ m : ℤ, c₁ n = 2 * m)).card : ℝ) / ((N : ℝ) + 1)
  let f₂ : ℕ → ℝ := fun N =>
    (((Finset.range (N + 1)).filter (fun n => ∃ m : ℤ, c₂ n = 2 * m)).card : ℝ) / ((N : ℝ) + 1)
  let b : ℝ := if ∃ m : ℤ, c₁ 0 = 2 * m then 1 else 0
  have hrel : ∀ N : ℕ, f₁ (N + 1) = f₂ N * (((N : ℝ) + 1) / ((N : ℝ) + 2)) + b / ((N : ℝ) + 2) := by
    intro N
    dsimp only [f₁, f₂, b]
    have hcast : ((N + 1 : ℕ) : ℝ) + 1 = (N : ℝ) + 2 := by push_cast; ring
    rw [hcast, hcard N]
    have hne1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have hne2 : (N : ℝ) + 2 ≠ 0 := by positivity
    field_simp
  constructor
  · intro h1
    have h1s : Tendsto (fun N => f₁ (N + 1)) atTop (nhds a) :=
      h1.comp (tendsto_add_atTop_nat 1)
    have hinv : Tendsto (fun N : ℕ => ((N : ℝ) + 2) / ((N : ℝ) + 1)) atTop (nhds 1) := by
      have := hratio.inv₀ one_ne_zero
      simpa [inv_div] using this
    have heq2 : ∀ N : ℕ, f₂ N = (f₁ (N + 1) - b / ((N : ℝ) + 2)) * (((N : ℝ) + 2) / ((N : ℝ) + 1)) := by
      intro N
      rw [hrel N]
      have hne1 : (N : ℝ) + 1 ≠ 0 := by positivity
      have hne2 : (N : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
    have hlim : Tendsto (fun N => (f₁ (N + 1) - b / ((N : ℝ) + 2)) * (((N : ℝ) + 2) / ((N : ℝ) + 1)))
        atTop (nhds ((a - 0) * 1)) :=
      (h1s.sub (herr b)).mul hinv
    have hfun : (fun N : ℕ => f₂ N) =
        (fun N => (f₁ (N + 1) - b / ((N : ℝ) + 2)) * (((N : ℝ) + 2) / ((N : ℝ) + 1))) :=
      funext heq2
    simpa [f₂, ← hfun] using hlim
  · intro h2
    have h1s : Tendsto (fun N => f₁ (N + 1)) atTop (nhds a) := by
      have hlim : Tendsto (fun N => f₂ N * (((N : ℝ) + 1) / ((N : ℝ) + 2)) + b / ((N : ℝ) + 2))
          atTop (nhds (a * 1 + 0)) :=
        (h2.mul hratio).add (herr b)
      have hfun : (fun N : ℕ => f₁ (N + 1)) =
          (fun N => f₂ N * (((N : ℝ) + 1) / ((N : ℝ) + 2)) + b / ((N : ℝ) + 2)) :=
        funext hrel
      simpa [← hfun] using hlim
    exact (tendsto_add_atTop_iff_nat 1).1 h1s

/-- **Exact 2-Dissection Density Equivalence**: if every odd-indexed term `c (2k + 1)` is even
    and every even-indexed term `c (2k)` has the same parity as `e k`, then
    `ParityType c (3 / 4) ↔ ParityType e (1 / 2)`. -/
theorem parityType_three_quarters_iff {c e : ℕ → ℚ}
    (hodd : ∀ k : ℕ, ∃ m : ℤ, c (2 * k + 1) = 2 * m)
    (heven : ∀ k : ℕ, (∃ m : ℤ, c (2 * k) = 2 * m) ↔ (∃ m : ℤ, e k = 2 * m)) :
    ParityType c (3 / 4) ↔ ParityType e (1 / 2) := by
  classical
  have hcount : ∀ N : ℕ,
      ((Finset.range (N + 1)).filter (fun n => ∃ m : ℤ, c n = 2 * m)).card =
      ((Finset.range (N / 2 + 1)).filter (fun k => ∃ m : ℤ, e k = 2 * m)).card + (N + 1) / 2 := by
    intro N
    let Ev := ((Finset.range (N / 2 + 1)).filter (fun k => ∃ m : ℤ, e k = 2 * m)).image (fun k => 2 * k)
    let Od := (Finset.range ((N + 1) / 2)).image (fun k => 2 * k + 1)
    have hsplit : (Finset.range (N + 1)).filter (fun n => ∃ m : ℤ, c n = 2 * m) = Ev ∪ Od := by
      ext n
      simp only [Ev, Od, Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hn, hc⟩
        rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · left
          refine ⟨k, ⟨by omega, (heven k).1 hc⟩, rfl⟩
        · right
          refine ⟨k, by omega, rfl⟩
      · rintro (⟨k, ⟨hk, he⟩, rfl⟩ | ⟨k, hk, rfl⟩)
        · exact ⟨by omega, (heven k).2 he⟩
        · exact ⟨by omega, hodd k⟩
    have hdisj : Disjoint Ev Od := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      rcases Finset.mem_image.1 hn1 with ⟨k1, _, rfl⟩
      rcases Finset.mem_image.1 hn2 with ⟨k2, _, h2⟩
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => by omega),
      Finset.card_image_of_injective _ (fun _ _ h => by omega),
      Finset.card_range]
  let fc : ℕ → ℝ := fun N =>
    (((Finset.range (N + 1)).filter (fun n => ∃ m : ℤ, c n = 2 * m)).card : ℝ) / ((N : ℝ) + 1)
  let fe : ℕ → ℝ := fun M =>
    (((Finset.range (M + 1)).filter (fun k => ∃ m : ℤ, e k = 2 * m)).card : ℝ) / ((M : ℝ) + 1)
  unfold ParityType
  constructor
  · intro hc_lim
    have hsub : Tendsto (fun M : ℕ => fc (2 * M)) atTop (nhds (3 / 4)) := by
      have h2m : Tendsto (fun M : ℕ => 2 * M) atTop atTop :=
        tendsto_atTop_mono (fun M => by omega : ∀ M : ℕ, M ≤ 2 * M) tendsto_id
      exact hc_lim.comp h2m
    have hrel : ∀ M : ℕ, fe M =
        fc (2 * M) * ((2 * (M : ℝ) + 1) / ((M : ℝ) + 1)) - (M : ℝ) / ((M : ℝ) + 1) := by
      intro M
      dsimp only [fc, fe]
      have hcnt := hcount (2 * M)
      have hdiv1 : 2 * M / 2 = M := by omega
      have hdiv2 : (2 * M + 1) / 2 = M := by omega
      rw [hdiv1, hdiv2] at hcnt
      have hcnt_r :
          (((Finset.range (2 * M + 1)).filter (fun n => ∃ m : ℤ, c n = 2 * m)).card : ℝ) =
          (((Finset.range (M + 1)).filter (fun k => ∃ m : ℤ, e k = 2 * m)).card : ℝ) + (M : ℝ) := by
        exact_mod_cast hcnt
      have hcast : ((2 * M : ℕ) : ℝ) + 1 = 2 * (M : ℝ) + 1 := by push_cast; ring
      rw [hcast, hcnt_r]
      have hne1 : (M : ℝ) + 1 ≠ 0 := by positivity
      have hne2 : 2 * (M : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    have h1 : Tendsto (fun M : ℕ => (M : ℝ) / ((M : ℝ) + 1)) atTop (nhds 1) := by
      have hinv : Tendsto (fun M : ℕ => (1 : ℝ) / ((M : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      have heq : (fun M : ℕ => (M : ℝ) / ((M : ℝ) + 1)) =
          (fun M : ℕ => (1 : ℝ) - 1 / ((M : ℝ) + 1)) := by
        funext M
        have hne : (M : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      rw [heq]; simpa using tendsto_const_nhds.sub hinv
    have h2 : Tendsto (fun M : ℕ => (2 * (M : ℝ) + 1) / ((M : ℝ) + 1)) atTop (nhds 2) := by
      have hinv : Tendsto (fun M : ℕ => (1 : ℝ) / ((M : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      have heq : (fun M : ℕ => (2 * (M : ℝ) + 1) / ((M : ℝ) + 1)) =
          (fun M : ℕ => (2 : ℝ) - 1 / ((M : ℝ) + 1)) := by
        funext M
        have hne : (M : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      rw [heq]; simpa using tendsto_const_nhds.sub hinv
    have hlim : Tendsto
        (fun M : ℕ => fc (2 * M) * ((2 * (M : ℝ) + 1) / ((M : ℝ) + 1)) - (M : ℝ) / ((M : ℝ) + 1))
        atTop (nhds ((3 / 4 : ℝ) * 2 - 1)) :=
      (hsub.mul h2).sub h1
    have hval : (3 / 4 : ℝ) * 2 - 1 = 1 / 2 := by norm_num
    rw [hval] at hlim
    have hfun : (fun M : ℕ => fe M) =
        (fun M : ℕ => fc (2 * M) * ((2 * (M : ℝ) + 1) / ((M : ℝ) + 1)) - (M : ℝ) / ((M : ℝ) + 1)) :=
      funext hrel
    simpa [fe, ← hfun] using hlim
  · intro he_lim
    have hdiv_atTop : Tendsto (fun N : ℕ => N / 2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      exact ⟨2 * b, fun N hN => by omega⟩
    have he_comp : Tendsto (fun N : ℕ => fe (N / 2)) atTop (nhds (1 / 2)) :=
      he_lim.comp hdiv_atTop
    have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have h_half1 : Tendsto (fun N : ℕ => (((N / 2 : ℕ) : ℝ) + 1) / ((N : ℝ) + 1)) atTop (nhds (1 / 2)) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun _ : ℕ => (1 / 2 : ℝ))
        (h := fun N : ℕ => (1 / 2 : ℝ) + 1 / ((N : ℝ) + 1))
      · exact tendsto_const_nhds
      · simpa using tendsto_const_nhds.add hinv
      · intro N
        dsimp only
        have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        rw [le_div_iff₀ hpos]
        have hle : N ≤ 2 * (N / 2) + 1 := by omega
        have hle_r : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hle
        linarith
      · intro N
        dsimp only
        have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        rw [div_le_iff₀ hpos]
        have hle : 2 * (N / 2) ≤ N := by omega
        have hle_r : 2 * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
        have hne : (N : ℝ) + 1 ≠ 0 := ne_of_gt hpos
        field_simp
        linarith
    have h_half2 : Tendsto (fun N : ℕ => (((N + 1) / 2 : ℕ) : ℝ) / ((N : ℝ) + 1)) atTop (nhds (1 / 2)) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun N : ℕ => (1 / 2 : ℝ) - 1 / ((N : ℝ) + 1))
        (h := fun _ : ℕ => (1 / 2 : ℝ))
      · simpa using tendsto_const_nhds.sub hinv
      · exact tendsto_const_nhds
      · intro N
        dsimp only
        have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        rw [le_div_iff₀ hpos]
        have hle : N ≤ 2 * ((N + 1) / 2) := by omega
        have hle_r : (N : ℝ) ≤ 2 * (((N + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hle
        have hne : (N : ℝ) + 1 ≠ 0 := ne_of_gt hpos
        field_simp
        linarith
      · intro N
        dsimp only
        have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        rw [div_le_iff₀ hpos]
        have hle : 2 * ((N + 1) / 2) ≤ N + 1 := by omega
        have hle_r : 2 * (((N + 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hle
        linarith
    have hrel : ∀ N : ℕ, fc N =
        fe (N / 2) * ((((N / 2 : ℕ) : ℝ) + 1) / ((N : ℝ) + 1)) +
        (((N + 1) / 2 : ℕ) : ℝ) / ((N : ℝ) + 1) := by
      intro N
      dsimp only [fc, fe]
      have hcnt_r :
          (((Finset.range (N + 1)).filter (fun n => ∃ m : ℤ, c n = 2 * m)).card : ℝ) =
          (((Finset.range (N / 2 + 1)).filter (fun k => ∃ m : ℤ, e k = 2 * m)).card : ℝ) +
          (((N + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast hcount N
      rw [hcnt_r]
      have hne1 : ((N / 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      have hne2 : (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    have hlim : Tendsto
        (fun N : ℕ => fe (N / 2) * ((((N / 2 : ℕ) : ℝ) + 1) / ((N : ℝ) + 1)) +
          (((N + 1) / 2 : ℕ) : ℝ) / ((N : ℝ) + 1))
        atTop (nhds ((1 / 2 : ℝ) * (1 / 2) + 1 / 2)) :=
      (he_comp.mul h_half1).add h_half2
    have hval : (1 / 2 : ℝ) * (1 / 2) + 1 / 2 = 3 / 4 := by norm_num
    rw [hval] at hlim
    have hfun : (fun N : ℕ => fc N) =
        (fun N : ℕ => fe (N / 2) * ((((N / 2 : ℕ) : ℝ) + 1) / ((N : ℝ) + 1)) +
          (((N + 1) / 2 : ℕ) : ℝ) / ((N : ℝ) + 1)) :=
      funext hrel
    simpa [fc, ← hfun] using hlim

/-! ## Section 2: `PowerSeries ℤ → PowerSeries ℚ / PowerSeries (ZMod 2)` Parity Bridge -/

private noncomputable def phiQ : PowerSeries ℤ →+* PowerSeries ℚ :=
  PowerSeries.map (Int.castRingHom ℚ)

private noncomputable def phi2 : PowerSeries ℤ →+* PowerSeries (ZMod 2) :=
  PowerSeries.map (Int.castRingHom (ZMod 2))

private noncomputable def Xz : PowerSeries ℤ := PowerSeries.X
private noncomputable def X2 : PowerSeries (ZMod 2) := PowerSeries.X

private noncomputable def pochZ (a : PowerSeries ℤ) (d n : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range n, (1 - a * Xz ^ (d * j))

private noncomputable def poch2 (a : PowerSeries (ZMod 2)) (d n : ℕ) : PowerSeries (ZMod 2) :=
  ∏ j ∈ Finset.range n, (1 - a * X2 ^ (d * j))

private lemma phiQ_X : phiQ Xz = 𝕢 := by
  simp [phiQ, Xz, 𝕢]

private lemma phi2_X : phi2 Xz = X2 := by
  simp [phi2, Xz, X2]

private lemma phiQ_pochZ (a : PowerSeries ℤ) (d n : ℕ) :
    phiQ (pochZ a d n) = poch (phiQ a) d n := by
  unfold pochZ poch
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _
  simp [phiQ_X, 𝕢]

private lemma phi2_pochZ (a : PowerSeries ℤ) (d n : ℕ) :
    phi2 (pochZ a d n) = poch2 (phi2 a) d n := by
  unfold pochZ poch2
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _
  simp [phi2_X]

private lemma constantCoeff_pochZ_eq_one {a : PowerSeries ℤ} (ha : constantCoeff a = 0)
    (d n : ℕ) : constantCoeff (pochZ a d n) = 1 := by
  unfold pochZ
  rw [map_prod]
  apply Finset.prod_eq_one
  intro j _
  simp [ha]

private lemma constantCoeff_poch2_eq_one {a : PowerSeries (ZMod 2)} (ha : constantCoeff a = 0)
    (d n : ℕ) : constantCoeff (poch2 a d n) = 1 := by
  unfold poch2
  rw [map_prod]
  apply Finset.prod_eq_one
  intro j _
  simp [ha]

private lemma isUnit_of_constantCoeff_one {R : Type*} [CommRing R] {f : PowerSeries R}
    (hf : constantCoeff f = 1) : IsUnit f := by
  rw [PowerSeries.isUnit_iff_constantCoeff, hf]
  exact isUnit_one

private lemma map_ringInverse_eq_inv {K : Type*} [Field K] (f : ℤ →+* K)
    {u : PowerSeries ℤ} (hu : constantCoeff u = 1) :
    PowerSeries.map f (Ring.inverse u) = (PowerSeries.map f u)⁻¹ := by
  have hunit : IsUnit u := isUnit_of_constantCoeff_one hu
  have hmul : u * Ring.inverse u = 1 := Ring.mul_inverse_cancel u hunit
  have hmul_map : PowerSeries.map f u * PowerSeries.map f (Ring.inverse u) = 1 := by
    rw [← map_mul, hmul, map_one]
  have hcc : constantCoeff (PowerSeries.map f u) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hu, map_one]
  have hinv_mul : (PowerSeries.map f u)⁻¹ * PowerSeries.map f u = 1 := by
    have hunit_map : IsUnit (PowerSeries.map f u) := isUnit_of_constantCoeff_one hcc
    rw [mul_comm]
    exact PowerSeries.mul_inv_cancel (PowerSeries.map f u) (by rw [hcc]; exact one_ne_zero)
  calc PowerSeries.map f (Ring.inverse u)
      = 1 * PowerSeries.map f (Ring.inverse u) := (one_mul _).symm
    _ = ((PowerSeries.map f u)⁻¹ * PowerSeries.map f u) * PowerSeries.map f (Ring.inverse u) := by
        rw [hinv_mul]
    _ = (PowerSeries.map f u)⁻¹ * (PowerSeries.map f u * PowerSeries.map f (Ring.inverse u)) := by
        ring
    _ = (PowerSeries.map f u)⁻¹ * 1 := by rw [hmul_map]
    _ = (PowerSeries.map f u)⁻¹ := mul_one _

private lemma phiQ_ringInverse {u : PowerSeries ℤ} (hu : constantCoeff u = 1) :
    phiQ (Ring.inverse u) = (phiQ u)⁻¹ :=
  map_ringInverse_eq_inv (Int.castRingHom ℚ) hu

private lemma phi2_ringInverse {u : PowerSeries ℤ} (hu : constantCoeff u = 1) :
    phi2 (Ring.inverse u) = (phi2 u)⁻¹ :=
  map_ringInverse_eq_inv (Int.castRingHom (ZMod 2)) hu

/-- Master parity bridge: if a rational power series `F_Q` lifts to an integral series `F_Z`,
    then `coeff N F_Q` is an even integer iff `coeff N (phi2 F_Z) = 0` in `ZMod 2`. -/
private lemma even_iff_coeff_phi2_eq_zero {F_Z : PowerSeries ℤ} {F_Q : PowerSeries ℚ}
    (hQ : phiQ F_Z = F_Q) (N : ℕ) :
    (∃ m : ℤ, coeff N F_Q = 2 * (m : ℚ)) ↔ coeff N (phi2 F_Z) = 0 := by
  rw [← hQ]
  simp only [phiQ, phi2, PowerSeries.coeff_map, Int.coe_castRingHom]
  constructor
  · rintro ⟨m, hm⟩
    have hint : coeff N F_Z = 2 * m := by
      apply Int.cast_injective (α := ℚ)
      simpa using hm
    rw [hint]
    simp
    exact Or.inl rfl
  · intro h0
    have hdvd : (2 : ℤ) ∣ coeff N F_Z :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (coeff N F_Z) 2).1 h0
    rcases hdvd with ⟨m, hm⟩
    exact ⟨m, by rw [hm]; push_cast; ring⟩

/-! ## Section 3: Characteristic-2 Arithmetic & Frobenius Identities in `PowerSeries (ZMod 2)` -/

private lemma ps2_add_self (f : PowerSeries (ZMod 2)) : f + f = 0 := by
  ext n
  simp only [map_add, map_zero]
  have h : coeff n f + coeff n f = 2 * coeff n f := by ring
  rw [h]
  change ((2 : ℕ) : ZMod 2) * coeff n f = 0
  simp
  exact Or.inl rfl

private lemma ps2_neg (f : PowerSeries (ZMod 2)) : -f = f := by
  have h := ps2_add_self f
  calc -f = -f + 0 := (add_zero _).symm
    _ = -f + (f + f) := by rw [h]
    _ = (-f + f) + f := by ring
    _ = 0 + f := by rw [neg_add_cancel]
    _ = f := zero_add _

private lemma ps2_sub (f g : PowerSeries (ZMod 2)) : f - g = f + g := by
  rw [sub_eq_add_neg, ps2_neg]

private lemma ps2_add_sq (f g : PowerSeries (ZMod 2)) : (f + g) ^ 2 = f ^ 2 + g ^ 2 := by
  have h : (f + g) ^ 2 = f ^ 2 + (f * g + f * g) + g ^ 2 := by ring
  rw [h, ps2_add_self, add_zero]

private lemma ps2_mul_inv_cancel_of_cc_one {f : PowerSeries (ZMod 2)} (hf : constantCoeff f = 1) :
    f * f⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel f (by rw [hf]; exact one_ne_zero)

private lemma ps2_inv_mul_cancel_of_cc_one {f : PowerSeries (ZMod 2)} (hf : constantCoeff f = 1) :
    f⁻¹ * f = 1 := by
  rw [mul_comm]
  exact ps2_mul_inv_cancel_of_cc_one hf

private lemma ps2_inv_mul_of_cc_one {f g : PowerSeries (ZMod 2)}
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    (f * g)⁻¹ = f⁻¹ * g⁻¹ := by
  have hcc : constantCoeff (f * g) = 1 := by simp [hf, hg]
  have h1 : (f * g) * (f⁻¹ * g⁻¹) = 1 := by
    calc (f * g) * (f⁻¹ * g⁻¹) = (f * f⁻¹) * (g * g⁻¹) := by ring
      _ = 1 * 1 := by rw [ps2_mul_inv_cancel_of_cc_one hf, ps2_mul_inv_cancel_of_cc_one hg]
      _ = 1 := one_mul 1
  calc (f * g)⁻¹ = (f * g)⁻¹ * 1 := (mul_one _).symm
    _ = (f * g)⁻¹ * ((f * g) * (f⁻¹ * g⁻¹)) := by rw [h1]
    _ = ((f * g)⁻¹ * (f * g)) * (f⁻¹ * g⁻¹) := by ring
    _ = 1 * (f⁻¹ * g⁻¹) := by rw [ps2_inv_mul_cancel_of_cc_one hcc]
    _ = f⁻¹ * g⁻¹ := one_mul _

private lemma ps2_inv_sq_of_cc_one {f : PowerSeries (ZMod 2)} (hf : constantCoeff f = 1) :
    (f ^ 2)⁻¹ = (f⁻¹) ^ 2 := by
  rw [sq, sq, ps2_inv_mul_of_cc_one hf hf]

private lemma poch2_neg_arg (a : PowerSeries (ZMod 2)) (d n : ℕ) :
    poch2 (-a) d n = poch2 a d n := by
  rw [ps2_neg]

private lemma poch2_eq_prod_add (a : PowerSeries (ZMod 2)) (d n : ℕ) :
    poch2 a d n = ∏ j ∈ Finset.range n, (1 + a * X2 ^ (d * j)) := by
  unfold poch2
  apply Finset.prod_congr rfl
  intro j _
  exact ps2_sub _ _

/-- Frobenius squaring of `q`-Pochhammer symbols in characteristic 2:
    `(a; q^d)_n^2 = (a^2; q^{2d})_n`. -/
private lemma poch2_sq (a : PowerSeries (ZMod 2)) (d n : ℕ) :
    poch2 a d n ^ 2 = poch2 (a ^ 2) (2 * d) n := by
  rw [poch2_eq_prod_add, poch2_eq_prod_add, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  rw [ps2_add_sq, one_pow, mul_pow, ← pow_mul]
  congr 2
  ring

/-- Even/odd splitting of `(q; q)_{2n} = (q; q^2)_n * (q^2; q^2)_n` in `PowerSeries (ZMod 2)`. -/
private lemma poch2_two_mul (n : ℕ) :
    poch2 X2 1 (2 * n) = poch2 X2 2 n * poch2 (X2 ^ 2) 2 n := by
  induction n with
  | zero => simp [poch2]
  | succ n ih =>
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [poch2_eq_prod_add, poch2_eq_prod_add, poch2_eq_prod_add]
    rw [h2, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ]
    rw [← poch2_eq_prod_add, ← poch2_eq_prod_add, ← poch2_eq_prod_add, ih]
    have he1 : X2 * X2 ^ (1 * (2 * n)) = X2 * X2 ^ (2 * n) := by ring
    have he2 : X2 * X2 ^ (1 * (2 * n + 1)) = X2 ^ 2 * X2 ^ (2 * n) := by ring
    rw [he1, he2]
    ring

private lemma sum_swap_eq_zero_of_no_diag (f : PowerSeries (ZMod 2)) (S : Finset (ℕ × ℕ))
    (hswap : ∀ p ∈ S, p.swap ∈ S) (hnodiag : ∀ p ∈ S, p.1 ≠ p.2) :
    ∑ p ∈ S, coeff p.1 f * coeff p.2 f = 0 := by
  let Slt := S.filter (fun p => p.1 < p.2)
  let Sgt := S.filter (fun p => p.2 < p.1)
  have hsplit : S = Slt ∪ Sgt := by
    ext p
    simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases lt_or_gt_of_ne (hnodiag p hp) with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter] at hp1 hp2
    omega
  have hbij : ∑ p ∈ Sgt, coeff p.1 f * coeff p.2 f = ∑ p ∈ Slt, coeff p.1 f * coeff p.2 f := by
    apply Finset.sum_nbij Prod.swap
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hswap p hp.1, hp.2⟩
    · intro p₁ _ p₂ _ h; exact Prod.swap_injective h
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨hswap p hp.1, hp.2⟩
    · intro p _; dsimp [Prod.swap]; ring
  rw [hsplit, Finset.sum_union hdisj, hbij]
  have h2 : ∑ x ∈ Slt, coeff x.1 f * coeff x.2 f + ∑ x ∈ Slt, coeff x.1 f * coeff x.2 f =
      ((2 : ℕ) : ZMod 2) * ∑ x ∈ Slt, coeff x.1 f * coeff x.2 f := by
    push_cast; ring
  rw [h2]
  simp
  exact Or.inl rfl

private lemma sum_swap_eq_diag (f : PowerSeries (ZMod 2)) (S : Finset (ℕ × ℕ)) (k : ℕ)
    (hswap : ∀ p ∈ S, p.swap ∈ S)
    (hdiag : ∀ p ∈ S, p.1 = p.2 ↔ p = (k, k)) (hmem : (k, k) ∈ S) :
    ∑ p ∈ S, coeff p.1 f * coeff p.2 f = coeff k f := by
  let Slt := S.filter (fun p => p.1 < p.2)
  let Sgt := S.filter (fun p => p.2 < p.1)
  have hsplit : S = insert (k, k) (Slt ∪ Sgt) := by
    ext p
    simp only [Slt, Sgt, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      by_cases heq : p.1 = p.2
      · exact Or.inl ((hdiag p hp).1 heq)
      · right
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · exact Or.inl ⟨hp, hlt⟩
        · exact Or.inr ⟨hp, hgt⟩
    · rintro (rfl | ⟨hp, _⟩ | ⟨hp, _⟩)
      · exact hmem
      · exact hp
      · exact hp
  have hnot_mem : (k, k) ∉ Slt ∪ Sgt := by
    simp [Slt, Sgt]
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter] at hp1 hp2
    omega
  have hbij : ∑ p ∈ Sgt, coeff p.1 f * coeff p.2 f = ∑ p ∈ Slt, coeff p.1 f * coeff p.2 f := by
    apply Finset.sum_nbij Prod.swap
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hswap p hp.1, hp.2⟩
    · intro p₁ _ p₂ _ h; exact Prod.swap_injective h
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨hswap p hp.1, hp.2⟩
    · intro p _; dsimp [Prod.swap]; ring
  rw [hsplit, Finset.sum_insert hnot_mem, Finset.sum_union hdisj, hbij]
  have hpair : ∑ x ∈ Slt, coeff x.1 f * coeff x.2 f + ∑ x ∈ Slt, coeff x.1 f * coeff x.2 f = 0 := by
    have h2 : ∑ x ∈ Slt, coeff x.1 f * coeff x.2 f + ∑ x ∈ Slt, coeff x.1 f * coeff x.2 f =
        ((2 : ℕ) : ZMod 2) * ∑ x ∈ Slt, coeff x.1 f * coeff x.2 f := by
      push_cast; ring
    rw [h2]; simp; exact Or.inl rfl
  rw [hpair, add_zero]
  generalize coeff k f = z
  fin_cases z <;> rfl

/-- Frobenius coefficient formula in `PowerSeries (ZMod 2)`:
    squaring kills all odd-degree coefficients and copies `coeff k f` to `coeff (2k) (f^2)`. -/
private lemma coeff_sq_odd (f : PowerSeries (ZMod 2)) (k : ℕ) :
    coeff (2 * k + 1) (f ^ 2) = 0 := by
  rw [sq, PowerSeries.coeff_mul]
  apply sum_swap_eq_zero_of_no_diag f _
  · intro p hp; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢; dsimp; omega
  · intro p hp; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp; omega

private lemma coeff_sq_even (f : PowerSeries (ZMod 2)) (k : ℕ) :
    coeff (2 * k) (f ^ 2) = coeff k f := by
  rw [sq, PowerSeries.coeff_mul]
  apply sum_swap_eq_diag f _ k
  · intro p hp; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢; dsimp; omega
  · intro p hp; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    constructor
    · intro h; ext <;> dsimp <;> omega
    · rintro rfl; rfl
  · rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega

/-- `coeff N (X^m * f) = 0` whenever `N < m`. -/
private lemma coeff_X_pow_mul_of_lt (f : PowerSeries (ZMod 2)) {N m : ℕ} (hm : N < m) :
    coeff N (X2 ^ m * f) = 0 := by
  dsimp only [X2]
  rw [PowerSeries.coeff_X_pow_mul']
  simp [Nat.not_le.2 hm]

/-- Multiplying by `1 + X^m` with `m > N` does not change `coeff N`. -/
private lemma coeff_mul_one_add_X_pow_of_lt (f : PowerSeries (ZMod 2)) {N m : ℕ} (hm : N < m) :
    coeff N (f * (1 + X2 ^ m)) = coeff N f := by
  rw [mul_add, mul_one, map_add]
  have h0 : coeff N (f * X2 ^ m) = 0 := by
    rw [mul_comm]
    exact coeff_X_pow_mul_of_lt f hm
  rw [h0, add_zero]

/-- Multiplying by a product of `(1 + X^{j+1})` for `j ∈ Ico a b` with `N < a + 1` leaves `coeff N` unchanged. -/
private lemma coeff_mul_prod_Ico_of_le (f : PowerSeries (ZMod 2)) {N a b : ℕ} (hNa : N ≤ a) :
    coeff N (f * ∏ j ∈ Finset.Ico a b, (1 + X2 ^ (j + 1))) = coeff N f := by
  by_cases hab : a ≤ b
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction r with
    | zero => simp
    | succ r ih =>
      have hIco : Finset.Ico a (a + (r + 1)) = insert (a + r) (Finset.Ico a (a + r)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : a + r ∉ Finset.Ico a (a + r) := by simp
      rw [hIco, Finset.prod_insert hnot, mul_comm (1 + X2 ^ (a + r + 1)), ← mul_assoc]
      rw [coeff_mul_one_add_X_pow_of_lt _ (by omega : N < a + r + 1)]
      exact ih (Nat.le_add_right a r)
  · have hemp : Finset.Ico a b = ∅ := Finset.Ico_eq_empty (by omega)
    simp [hemp]

/-! ## Section 4: Unconditional Elimination of `phi3`, `phi6`, `gamma6`, `U08` -/

/-- `f3(N)` is even iff `phi3(N)` is even (`f3 ≡ phi3 (mod 2)` via Frobenius squaring). -/
theorem f3_even_iff_phi3_even (N : ℕ) :
    (∃ m : ℤ, f3 N = 2 * (m : ℚ)) ↔ (∃ m : ℤ, phi3 N = 2 * (m : ℚ)) := by
  let F_Z : PowerSeries ℤ :=
    ∑ k ∈ Finset.range (N + 1), Xz ^ (k ^ 2) * Ring.inverse (pochZ (-Xz) 1 k ^ 2)
  let G_Z : PowerSeries ℤ :=
    ∑ k ∈ Finset.range (N + 1), Xz ^ (k ^ 2) * Ring.inverse (pochZ (-Xz ^ 2) 2 k)
  have hFQ : phiQ F_Z = ∑ k ∈ Finset.range (N + 1), 𝕢 ^ (k ^ 2) * (poch (-𝕢) 1 k ^ 2)⁻¹ := by
    dsimp only [F_Z]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hcc : constantCoeff (pochZ (-Xz) 1 k ^ 2) = 1 := by
      rw [map_pow, constantCoeff_pochZ_eq_one (by simp [Xz]), one_pow]
    rw [map_mul, map_pow, phiQ_X, phiQ_ringInverse hcc, map_pow, phiQ_pochZ, map_neg, phiQ_X]
  have hGQ : phiQ G_Z = ∑ k ∈ Finset.range (N + 1), 𝕢 ^ (k ^ 2) * (poch (-𝕢 ^ 2) 2 k)⁻¹ := by
    dsimp only [G_Z]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hcc : constantCoeff (pochZ (-Xz ^ 2) 2 k) = 1 :=
      constantCoeff_pochZ_eq_one (by simp [Xz]) 2 k
    rw [map_mul, map_pow, phiQ_X, phiQ_ringInverse hcc, phiQ_pochZ, map_neg, map_pow, phiQ_X]
  have h2eq : phi2 F_Z = phi2 G_Z := by
    dsimp only [F_Z, G_Z]
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hcc1 : constantCoeff (pochZ (-Xz) 1 k ^ 2) = 1 := by
      rw [map_pow, constantCoeff_pochZ_eq_one (by simp [Xz]), one_pow]
    have hcc2 : constantCoeff (pochZ (-Xz ^ 2) 2 k) = 1 :=
      constantCoeff_pochZ_eq_one (by simp [Xz]) 2 k
    rw [map_mul, map_mul, map_pow, phi2_X, phi2_ringInverse hcc1, phi2_ringInverse hcc2,
      map_pow, phi2_pochZ, phi2_pochZ, map_neg, map_neg, map_pow, phi2_X]
    rw [poch2_neg_arg, poch2_neg_arg, poch2_sq]
  unfold f3 phi3 seriesCoeff
  rw [even_iff_coeff_phi2_eq_zero hFQ N, even_iff_coeff_phi2_eq_zero hGQ N, h2eq]

/-- `phi6(N)` is even iff `phi3(N)` is even (`phi6 ≡ phi3 (mod 2)` via even/odd splitting). -/
theorem phi6_even_iff_phi3_even (N : ℕ) :
    (∃ m : ℤ, phi6 N = 2 * (m : ℚ)) ↔ (∃ m : ℤ, phi3 N = 2 * (m : ℚ)) := by
  let F_Z : PowerSeries ℤ :=
    ∑ k ∈ Finset.range (N + 1),
      (-1) ^ k * pochZ Xz 2 k * Xz ^ (k ^ 2) * Ring.inverse (pochZ (-Xz) 1 (2 * k))
  let G_Z : PowerSeries ℤ :=
    ∑ k ∈ Finset.range (N + 1), Xz ^ (k ^ 2) * Ring.inverse (pochZ (-Xz ^ 2) 2 k)
  have hFQ : phiQ F_Z = ∑ k ∈ Finset.range (N + 1),
      (-1) ^ k * poch 𝕢 2 k * 𝕢 ^ (k ^ 2) * (poch (-𝕢) 1 (2 * k))⁻¹ := by
    dsimp only [F_Z]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hcc : constantCoeff (pochZ (-Xz) 1 (2 * k)) = 1 :=
      constantCoeff_pochZ_eq_one (by simp [Xz]) 1 (2 * k)
    rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, phiQ_pochZ, phiQ_X,
      map_pow, phiQ_X, phiQ_ringInverse hcc, phiQ_pochZ, map_neg, phiQ_X]
  have hGQ : phiQ G_Z = ∑ k ∈ Finset.range (N + 1), 𝕢 ^ (k ^ 2) * (poch (-𝕢 ^ 2) 2 k)⁻¹ := by
    dsimp only [G_Z]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hcc : constantCoeff (pochZ (-Xz ^ 2) 2 k) = 1 :=
      constantCoeff_pochZ_eq_one (by simp [Xz]) 2 k
    rw [map_mul, map_pow, phiQ_X, phiQ_ringInverse hcc, phiQ_pochZ, map_neg, map_pow, phiQ_X]
  have h2eq : phi2 F_Z = phi2 G_Z := by
    dsimp only [F_Z, G_Z]
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hcc1 : constantCoeff (pochZ (-Xz) 1 (2 * k)) = 1 :=
      constantCoeff_pochZ_eq_one (by simp [Xz]) 1 (2 * k)
    have hcc2 : constantCoeff (pochZ (-Xz ^ 2) 2 k) = 1 :=
      constantCoeff_pochZ_eq_one (by simp [Xz]) 2 k
    rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_neg, map_one, ps2_neg, one_pow, one_mul,
      map_pow, phi2_X, phi2_pochZ, phi2_X, phi2_ringInverse hcc1, phi2_ringInverse hcc2,
      phi2_pochZ, phi2_pochZ, map_neg, map_neg, map_pow, phi2_X]
    rw [poch2_neg_arg, poch2_neg_arg, poch2_two_mul]
    have hccA : constantCoeff (poch2 X2 2 k) = 1 := constantCoeff_poch2_eq_one (by simp [X2]) 2 k
    have hccB : constantCoeff (poch2 (X2 ^ 2) 2 k) = 1 :=
      constantCoeff_poch2_eq_one (by simp [X2]) 2 k
    rw [ps2_inv_mul_of_cc_one hccA hccB]
    calc poch2 X2 2 k * X2 ^ (k ^ 2) * ((poch2 X2 2 k)⁻¹ * (poch2 (X2 ^ 2) 2 k)⁻¹)
        = (poch2 X2 2 k * (poch2 X2 2 k)⁻¹) * (X2 ^ (k ^ 2) * (poch2 (X2 ^ 2) 2 k)⁻¹) := by ring
      _ = 1 * (X2 ^ (k ^ 2) * (poch2 (X2 ^ 2) 2 k)⁻¹) := by rw [ps2_mul_inv_cancel_of_cc_one hccA]
      _ = X2 ^ (k ^ 2) * (poch2 (X2 ^ 2) 2 k)⁻¹ := one_mul _
  unfold phi6 phi3 seriesCoeff
  rw [even_iff_coeff_phi2_eq_zero hFQ N, even_iff_coeff_phi2_eq_zero hGQ N, h2eq]

/-- `chi3(N)` is even iff `gamma6(N)` is even (`chi3 ≡ gamma6 (mod 2)`). -/
theorem chi3_even_iff_gamma6_even (N : ℕ) :
    (∃ m : ℤ, chi3 N = 2 * (m : ℚ)) ↔ (∃ m : ℤ, gamma6 N = 2 * (m : ℚ)) := by
  let F_Z : PowerSeries ℤ :=
    ∑ k ∈ Finset.range (N + 1),
      Xz ^ (k ^ 2) * pochZ (-Xz) 1 k * Ring.inverse (pochZ (-Xz ^ 3) 3 k)
  let G_Z : PowerSeries ℤ :=
    ∑ k ∈ Finset.range (N + 1),
      Xz ^ (k ^ 2) * pochZ Xz 1 k * Ring.inverse (pochZ (Xz ^ 3) 3 k)
  have hFQ : phiQ F_Z = ∑ k ∈ Finset.range (N + 1),
      𝕢 ^ (k ^ 2) * poch (-𝕢) 1 k * (poch (-𝕢 ^ 3) 3 k)⁻¹ := by
    dsimp only [F_Z]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hcc : constantCoeff (pochZ (-Xz ^ 3) 3 k) = 1 :=
      constantCoeff_pochZ_eq_one (by simp [Xz]) 3 k
    rw [map_mul, map_mul, map_pow, phiQ_X, phiQ_pochZ, map_neg, phiQ_X,
      phiQ_ringInverse hcc, phiQ_pochZ, map_neg, map_pow, phiQ_X]
  have hGQ : phiQ G_Z = ∑ k ∈ Finset.range (N + 1),
      𝕢 ^ (k ^ 2) * poch 𝕢 1 k * (poch (𝕢 ^ 3) 3 k)⁻¹ := by
    dsimp only [G_Z]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hcc : constantCoeff (pochZ (Xz ^ 3) 3 k) = 1 :=
      constantCoeff_pochZ_eq_one (by simp [Xz]) 3 k
    rw [map_mul, map_mul, map_pow, phiQ_X, phiQ_pochZ, phiQ_X,
      phiQ_ringInverse hcc, phiQ_pochZ, map_pow, phiQ_X]
  have h2eq : phi2 F_Z = phi2 G_Z := by
    dsimp only [F_Z, G_Z]
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hcc1 : constantCoeff (pochZ (-Xz ^ 3) 3 k) = 1 :=
      constantCoeff_pochZ_eq_one (by simp [Xz]) 3 k
    have hcc2 : constantCoeff (pochZ (Xz ^ 3) 3 k) = 1 :=
      constantCoeff_pochZ_eq_one (by simp [Xz]) 3 k
    rw [map_mul, map_mul, map_mul, map_mul, map_pow, phi2_X, phi2_pochZ, phi2_pochZ,
      map_neg, phi2_X, phi2_ringInverse hcc1, phi2_ringInverse hcc2,
      phi2_pochZ, phi2_pochZ, map_neg, map_pow, phi2_X, poch2_neg_arg, poch2_neg_arg]
  unfold chi3 gamma6 seriesCoeff
  rw [even_iff_coeff_phi2_eq_zero hFQ N, even_iff_coeff_phi2_eq_zero hGQ N, h2eq]

/-- `mu2(N)` is even iff `U08(N)` is even (`mu2 ≡ U08 (mod 2)` via sign reduction + Frobenius). -/
theorem mu2_even_iff_U08_even (N : ℕ) :
    (∃ m : ℤ, mu2 N = 2 * (m : ℚ)) ↔ (∃ m : ℤ, U08 N = 2 * (m : ℚ)) := by
  let F_Z : PowerSeries ℤ :=
    ∑ k ∈ Finset.range (N + 1),
      (-1) ^ k * pochZ Xz 2 k * Xz ^ (k ^ 2) * Ring.inverse (pochZ (-Xz ^ 2) 2 k ^ 2)
  let G_Z : PowerSeries ℤ :=
    ∑ k ∈ Finset.range (N + 1),
      Xz ^ (k ^ 2) * pochZ (-Xz) 2 k * Ring.inverse (pochZ (-Xz ^ 4) 4 k)
  have hFQ : phiQ F_Z = ∑ k ∈ Finset.range (N + 1),
      (-1) ^ k * poch 𝕢 2 k * 𝕢 ^ (k ^ 2) * (poch (-𝕢 ^ 2) 2 k ^ 2)⁻¹ := by
    dsimp only [F_Z]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hcc : constantCoeff (pochZ (-Xz ^ 2) 2 k ^ 2) = 1 := by
      rw [map_pow, constantCoeff_pochZ_eq_one (by simp [Xz]) 2 k, one_pow]
    rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, phiQ_pochZ, phiQ_X,
      map_pow, phiQ_X, phiQ_ringInverse hcc, map_pow, phiQ_pochZ, map_neg, map_pow, phiQ_X]
  have hGQ : phiQ G_Z = ∑ k ∈ Finset.range (N + 1),
      𝕢 ^ (k ^ 2) * poch (-𝕢) 2 k * (poch (-𝕢 ^ 4) 4 k)⁻¹ := by
    dsimp only [G_Z]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hcc : constantCoeff (pochZ (-Xz ^ 4) 4 k) = 1 :=
      constantCoeff_pochZ_eq_one (by simp [Xz]) 4 k
    rw [map_mul, map_mul, map_pow, phiQ_X, phiQ_pochZ, map_neg, phiQ_X,
      phiQ_ringInverse hcc, phiQ_pochZ, map_neg, map_pow, phiQ_X]
  have h2eq : phi2 F_Z = phi2 G_Z := by
    dsimp only [F_Z, G_Z]
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hcc1 : constantCoeff (pochZ (-Xz ^ 2) 2 k ^ 2) = 1 := by
      rw [map_pow, constantCoeff_pochZ_eq_one (by simp [Xz]) 2 k, one_pow]
    have hcc2 : constantCoeff (pochZ (-Xz ^ 4) 4 k) = 1 :=
      constantCoeff_pochZ_eq_one (by simp [Xz]) 4 k
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_neg, map_one, ps2_neg, one_pow,
      one_mul, map_pow, phi2_X, phi2_pochZ, phi2_pochZ, map_neg, phi2_X,
      phi2_ringInverse hcc1, phi2_ringInverse hcc2, map_pow, phi2_pochZ, phi2_pochZ,
      map_neg, map_neg, map_pow, map_pow, phi2_X, poch2_neg_arg, poch2_neg_arg, poch2_neg_arg]
    rw [poch2_sq]
    have hpow : (X2 ^ 2) ^ 2 = X2 ^ 4 := by ring
    rw [hpow]
    ring
  unfold mu2 U08 seriesCoeff
  rw [even_iff_coeff_phi2_eq_zero hFQ N, even_iff_coeff_phi2_eq_zero hGQ N, h2eq]

/-! ## Section 5: Finite `q`-Chu-Vandermonde / Durfee Square Theorem & `twoMu6` Telescoping -/

/-- `q`-binomial coefficient `[a choose n]_q` in `PowerSeries (ZMod 2)`. -/
private noncomputable def qBinom (a n : ℕ) : PowerSeries (ZMod 2) :=
  if n ≤ a then poch2 X2 1 a * (poch2 X2 1 n)⁻¹ * (poch2 X2 1 (a - n))⁻¹ else 0

private lemma qBinom_zero (a : ℕ) : qBinom a 0 = 1 := by
  unfold qBinom
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  have h0 : poch2 X2 1 0 = 1 := by simp [poch2]
  have hcc : constantCoeff (poch2 X2 1 a) = 1 := constantCoeff_poch2_eq_one (by simp [X2]) 1 a
  rw [h0, inv_one, mul_one, ps2_mul_inv_cancel_of_cc_one hcc]

private lemma qBinom_self (a : ℕ) : qBinom a a = 1 := by
  unfold qBinom
  simp only [le_refl, ↓reduceIte, Nat.sub_self]
  have h0 : poch2 X2 1 0 = 1 := by simp [poch2]
  have hcc : constantCoeff (poch2 X2 1 a) = 1 := constantCoeff_poch2_eq_one (by simp [X2]) 1 a
  rw [h0, inv_one, mul_one, ps2_mul_inv_cancel_of_cc_one hcc]

private lemma poch2_X_succ (m : ℕ) :
    poch2 X2 1 (m + 1) = poch2 X2 1 m * (1 + X2 ^ (m + 1)) := by
  rw [poch2_eq_prod_add, poch2_eq_prod_add, Finset.prod_range_succ]
  congr 2
  ring

/-- `q`-Pascal identity in `PowerSeries (ZMod 2)`:
    `[a + 1 choose n + 1]_q = X^{n + 1} [a choose n + 1]_q + [a choose n]_q`. -/
private lemma qBinom_succ_succ (a n : ℕ) (hna : n < a) :
    qBinom (a + 1) (n + 1) = X2 ^ (n + 1) * qBinom a (n + 1) + qBinom a n := by
  unfold qBinom
  have h1 : n + 1 ≤ a + 1 := by omega
  have h2 : n + 1 ≤ a := by omega
  have h3 : n ≤ a := by omega
  simp only [h1, h2, h3, ↓reduceIte]
  have hsub1 : a + 1 - (n + 1) = a - n := by omega
  have hsub2 : a - n = (a - (n + 1)) + 1 := by omega
  rw [hsub1]
  have hcc_n : constantCoeff (poch2 X2 1 n) = 1 := constantCoeff_poch2_eq_one (by simp [X2]) 1 n
  have hcc_n1 : constantCoeff (poch2 X2 1 (n + 1)) = 1 :=
    constantCoeff_poch2_eq_one (by simp [X2]) 1 (n + 1)
  have hcc_an : constantCoeff (poch2 X2 1 (a - n)) = 1 :=
    constantCoeff_poch2_eq_one (by simp [X2]) 1 (a - n)
  have hcc_an1 : constantCoeff (poch2 X2 1 (a - (n + 1))) = 1 :=
    constantCoeff_poch2_eq_one (by simp [X2]) 1 (a - (n + 1))
  have hmul : (poch2 X2 1 (n + 1) * poch2 X2 1 (a - n)) *
      (X2 ^ (n + 1) * (poch2 X2 1 a * (poch2 X2 1 (n + 1))⁻¹ * (poch2 X2 1 (a - (n + 1)))⁻¹) +
        poch2 X2 1 a * (poch2 X2 1 n)⁻¹ * (poch2 X2 1 (a - n))⁻¹) =
      poch2 X2 1 (a + 1) := by
    have hA : poch2 X2 1 (n + 1) * poch2 X2 1 (a - n) *
        (X2 ^ (n + 1) * (poch2 X2 1 a * (poch2 X2 1 (n + 1))⁻¹ * (poch2 X2 1 (a - (n + 1)))⁻¹)) =
        poch2 X2 1 a * X2 ^ (n + 1) * (1 + X2 ^ (a - n)) := by
      have hstep : poch2 X2 1 (a - n) = poch2 X2 1 (a - (n + 1)) * (1 + X2 ^ (a - n)) := by
        conv_lhs => rw [hsub2]
        rw [poch2_X_succ, ← hsub2]
      calc poch2 X2 1 (n + 1) * poch2 X2 1 (a - n) *
            (X2 ^ (n + 1) * (poch2 X2 1 a * (poch2 X2 1 (n + 1))⁻¹ * (poch2 X2 1 (a - (n + 1)))⁻¹))
          = (poch2 X2 1 (n + 1) * (poch2 X2 1 (n + 1))⁻¹) *
            (poch2 X2 1 (a - n) * (poch2 X2 1 (a - (n + 1)))⁻¹) * (poch2 X2 1 a * X2 ^ (n + 1)) := by ring
        _ = 1 * (poch2 X2 1 (a - (n + 1)) * (1 + X2 ^ (a - n)) * (poch2 X2 1 (a - (n + 1)))⁻¹) *
            (poch2 X2 1 a * X2 ^ (n + 1)) := by rw [ps2_mul_inv_cancel_of_cc_one hcc_n1, hstep]
        _ = (poch2 X2 1 (a - (n + 1)) * (poch2 X2 1 (a - (n + 1)))⁻¹) *
            (1 + X2 ^ (a - n)) * (poch2 X2 1 a * X2 ^ (n + 1)) := by ring
        _ = 1 * (1 + X2 ^ (a - n)) * (poch2 X2 1 a * X2 ^ (n + 1)) := by
            rw [ps2_mul_inv_cancel_of_cc_one hcc_an1]
        _ = poch2 X2 1 a * X2 ^ (n + 1) * (1 + X2 ^ (a - n)) := by ring
    have hB : poch2 X2 1 (n + 1) * poch2 X2 1 (a - n) *
        (poch2 X2 1 a * (poch2 X2 1 n)⁻¹ * (poch2 X2 1 (a - n))⁻¹) =
        poch2 X2 1 a * (1 + X2 ^ (n + 1)) := by
      calc poch2 X2 1 (n + 1) * poch2 X2 1 (a - n) *
            (poch2 X2 1 a * (poch2 X2 1 n)⁻¹ * (poch2 X2 1 (a - n))⁻¹)
          = (poch2 X2 1 (a - n) * (poch2 X2 1 (a - n))⁻¹) *
            (poch2 X2 1 (n + 1) * (poch2 X2 1 n)⁻¹) * poch2 X2 1 a := by ring
        _ = 1 * (poch2 X2 1 n * (1 + X2 ^ (n + 1)) * (poch2 X2 1 n)⁻¹) * poch2 X2 1 a := by
            rw [ps2_mul_inv_cancel_of_cc_one hcc_an, poch2_X_succ]
        _ = (poch2 X2 1 n * (poch2 X2 1 n)⁻¹) * (1 + X2 ^ (n + 1)) * poch2 X2 1 a := by ring
        _ = 1 * (1 + X2 ^ (n + 1)) * poch2 X2 1 a := by rw [ps2_mul_inv_cancel_of_cc_one hcc_n]
        _ = poch2 X2 1 a * (1 + X2 ^ (n + 1)) := by ring
    rw [mul_add, hA, hB, poch2_X_succ]
    have hexp : X2 ^ (n + 1) * X2 ^ (a - n) = X2 ^ (a + 1) := by
      rw [← pow_add]; congr 1; omega
    have hcancel : X2 ^ (n + 1) * (1 + X2 ^ (a - n)) + (1 + X2 ^ (n + 1)) = 1 + X2 ^ (a + 1) := by
      calc X2 ^ (n + 1) * (1 + X2 ^ (a - n)) + (1 + X2 ^ (n + 1))
          = (X2 ^ (n + 1) + X2 ^ (n + 1)) + (1 + X2 ^ (n + 1) * X2 ^ (a - n)) := by ring
        _ = 0 + (1 + X2 ^ (a + 1)) := by rw [ps2_add_self, hexp]
        _ = 1 + X2 ^ (a + 1) := zero_add _
    calc poch2 X2 1 a * X2 ^ (n + 1) * (1 + X2 ^ (a - n)) + poch2 X2 1 a * (1 + X2 ^ (n + 1))
        = poch2 X2 1 a * (X2 ^ (n + 1) * (1 + X2 ^ (a - n)) + (1 + X2 ^ (n + 1))) := by ring
      _ = poch2 X2 1 a * (1 + X2 ^ (a + 1)) := by rw [hcancel]
  calc poch2 X2 1 (a + 1) * (poch2 X2 1 (n + 1))⁻¹ * (poch2 X2 1 (a - n))⁻¹
      = (poch2 X2 1 (n + 1))⁻¹ * (poch2 X2 1 (a - n))⁻¹ * poch2 X2 1 (a + 1) := by ring
    _ = (poch2 X2 1 (n + 1))⁻¹ * (poch2 X2 1 (a - n))⁻¹ *
        ((poch2 X2 1 (n + 1) * poch2 X2 1 (a - n)) *
          (X2 ^ (n + 1) * (poch2 X2 1 a * (poch2 X2 1 (n + 1))⁻¹ * (poch2 X2 1 (a - (n + 1)))⁻¹) +
            poch2 X2 1 a * (poch2 X2 1 n)⁻¹ * (poch2 X2 1 (a - n))⁻¹)) := by rw [hmul]
    _ = ((poch2 X2 1 (n + 1))⁻¹ * poch2 X2 1 (n + 1)) * ((poch2 X2 1 (a - n))⁻¹ * poch2 X2 1 (a - n)) *
        (X2 ^ (n + 1) * (poch2 X2 1 a * (poch2 X2 1 (n + 1))⁻¹ * (poch2 X2 1 (a - (n + 1)))⁻¹) +
          poch2 X2 1 a * (poch2 X2 1 n)⁻¹ * (poch2 X2 1 (a - n))⁻¹) := by ring
    _ = 1 * 1 * _ := by
        rw [ps2_inv_mul_cancel_of_cc_one hcc_n1, ps2_inv_mul_cancel_of_cc_one hcc_an]
    _ = _ := by rw [one_mul, one_mul]

/-- Auxiliary Durfee sum `H(a, k) = ∑_{n=0}^a X^{n(n+k)} [a choose n]_q / (X; X)_{n+k}`. -/
private noncomputable def durfeeH (a k : ℕ) : PowerSeries (ZMod 2) :=
  ∑ n ∈ Finset.range (a + 1), X2 ^ (n * (n + k)) * qBinom a n * (poch2 X2 1 (n + k))⁻¹

/-- One-line induction step `H(a + 1, k) = H(a, k + 1)` via `q`-Pascal. -/
private lemma durfeeH_succ (a k : ℕ) : durfeeH (a + 1) k = durfeeH a (k + 1) := by
  unfold durfeeH
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.zero_mul, pow_zero, one_mul, mul_one, Nat.zero_add, qBinom_zero, qBinom_self]
  have hmid : ∑ n ∈ Finset.range a,
      X2 ^ ((n + 1) * (n + 1 + k)) * qBinom (a + 1) (n + 1) * (poch2 X2 1 (n + 1 + k))⁻¹ =
      ∑ n ∈ Finset.range a,
        X2 ^ ((n + 1) * (n + 1 + k)) * X2 ^ (n + 1) * qBinom a (n + 1) *
          (poch2 X2 1 (n + 1 + k))⁻¹ +
      ∑ n ∈ Finset.range a,
        X2 ^ ((n + 1) * (n + 1 + k)) * qBinom a n * (poch2 X2 1 (n + 1 + k))⁻¹ := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    rw [qBinom_succ_succ a n (Finset.mem_range.1 hn)]
    ring
  rw [hmid]
  have hfirst : (poch2 X2 1 k)⁻¹ + ∑ n ∈ Finset.range a,
      X2 ^ ((n + 1) * (n + 1 + k)) * X2 ^ (n + 1) * qBinom a (n + 1) *
        (poch2 X2 1 (n + 1 + k))⁻¹ =
      ∑ n ∈ Finset.range (a + 1),
        X2 ^ (n * (n + (k + 1))) * qBinom a n * (poch2 X2 1 (n + k))⁻¹ := by
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_mul, pow_zero, one_mul, Nat.zero_add, qBinom_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    have hexp : X2 ^ ((n + 1) * (n + 1 + k)) * X2 ^ (n + 1) = X2 ^ ((n + 1) * (n + 1 + (k + 1))) := by
      rw [← pow_add]
      exact congrArg (X2 ^ ·) (by ring)
    rw [hexp]
  have hsecond : ∑ n ∈ Finset.range a,
      X2 ^ ((n + 1) * (n + 1 + k)) * qBinom a n * (poch2 X2 1 (n + 1 + k))⁻¹ +
      X2 ^ ((a + 1) * (a + 1 + k)) * (poch2 X2 1 (a + 1 + k))⁻¹ =
      ∑ n ∈ Finset.range (a + 1),
        X2 ^ ((n + 1) * (n + 1 + k)) * qBinom a n * (poch2 X2 1 (n + 1 + k))⁻¹ := by
    rw [Finset.sum_range_succ, qBinom_self, mul_one]
  calc (∑ n ∈ Finset.range a,
          X2 ^ ((n + 1) * (n + 1 + k)) * X2 ^ (n + 1) * qBinom a (n + 1) *
            (poch2 X2 1 (n + 1 + k))⁻¹ +
        ∑ n ∈ Finset.range a,
          X2 ^ ((n + 1) * (n + 1 + k)) * qBinom a n * (poch2 X2 1 (n + 1 + k))⁻¹) +
        (poch2 X2 1 k)⁻¹ +
        X2 ^ ((a + 1) * (a + 1 + k)) * (poch2 X2 1 (a + 1 + k))⁻¹
      = ((poch2 X2 1 k)⁻¹ + ∑ n ∈ Finset.range a,
          X2 ^ ((n + 1) * (n + 1 + k)) * X2 ^ (n + 1) * qBinom a (n + 1) *
            (poch2 X2 1 (n + 1 + k))⁻¹) +
        (∑ n ∈ Finset.range a,
          X2 ^ ((n + 1) * (n + 1 + k)) * qBinom a n * (poch2 X2 1 (n + 1 + k))⁻¹ +
          X2 ^ ((a + 1) * (a + 1 + k)) * (poch2 X2 1 (a + 1 + k))⁻¹) := by ring
    _ = ∑ n ∈ Finset.range (a + 1),
          X2 ^ (n * (n + (k + 1))) * qBinom a n * (poch2 X2 1 (n + k))⁻¹ +
        ∑ n ∈ Finset.range (a + 1),
          X2 ^ ((n + 1) * (n + 1 + k)) * qBinom a n * (poch2 X2 1 (n + 1 + k))⁻¹ := by
        rw [hfirst, hsecond]
    _ = ∑ n ∈ Finset.range (a + 1),
          X2 ^ (n * (n + (k + 1))) * qBinom a n * (poch2 X2 1 (n + (k + 1)))⁻¹ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro n _
        have hcc_nk : constantCoeff (poch2 X2 1 (n + k)) = 1 :=
          constantCoeff_poch2_eq_one (by simp [X2]) 1 (n + k)
        have hcc_nk1 : constantCoeff (poch2 X2 1 (n + k + 1)) = 1 :=
          constantCoeff_poch2_eq_one (by simp [X2]) 1 (n + k + 1)
        have hstep : (poch2 X2 1 (n + k))⁻¹ = (1 + X2 ^ (n + k + 1)) * (poch2 X2 1 (n + k + 1))⁻¹ := by
          calc (poch2 X2 1 (n + k))⁻¹
              = (poch2 X2 1 (n + k))⁻¹ * (poch2 X2 1 (n + k + 1) * (poch2 X2 1 (n + k + 1))⁻¹) := by
                rw [ps2_mul_inv_cancel_of_cc_one hcc_nk1, mul_one]
            _ = (poch2 X2 1 (n + k))⁻¹ *
                ((poch2 X2 1 (n + k) * (1 + X2 ^ (n + k + 1))) * (poch2 X2 1 (n + k + 1))⁻¹) := by
                rw [poch2_X_succ]
            _ = ((poch2 X2 1 (n + k))⁻¹ * poch2 X2 1 (n + k)) *
                (1 + X2 ^ (n + k + 1)) * (poch2 X2 1 (n + k + 1))⁻¹ := by ring
            _ = (1 + X2 ^ (n + k + 1)) * (poch2 X2 1 (n + k + 1))⁻¹ := by
                rw [ps2_inv_mul_cancel_of_cc_one hcc_nk, one_mul]
        have hadd_eq : n + (k + 1) = n + k + 1 := by omega
        have hadd_eq2 : n + 1 + k = n + k + 1 := by omega
        rw [hadd_eq, hadd_eq2, hstep]
        have hexp : X2 ^ ((n + 1) * (n + k + 1)) = X2 ^ (n * (n + k + 1)) * X2 ^ (n + k + 1) := by
          rw [← pow_add]; congr 1; ring
        rw [hexp]
        have h1 : (1 + X2 ^ (n + k + 1)) + X2 ^ (n + k + 1) = 1 := by
          rw [add_assoc, ps2_add_self, add_zero]
        calc X2 ^ (n * (n + k + 1)) * qBinom a n *
              ((1 + X2 ^ (n + k + 1)) * (poch2 X2 1 (n + k + 1))⁻¹) +
            X2 ^ (n * (n + k + 1)) * X2 ^ (n + k + 1) * qBinom a n * (poch2 X2 1 (n + k + 1))⁻¹
            = X2 ^ (n * (n + k + 1)) * qBinom a n *
              (((1 + X2 ^ (n + k + 1)) + X2 ^ (n + k + 1)) * (poch2 X2 1 (n + k + 1))⁻¹) := by ring
          _ = X2 ^ (n * (n + k + 1)) * qBinom a n * (poch2 X2 1 (n + k + 1))⁻¹ := by
              rw [h1, one_mul]

/-- **Finite `q`-Chu-Vandermonde / Durfee Square Theorem** in `PowerSeries (ZMod 2)`:
    `durfeeH a k = (poch2 X2 1 (a + k))⁻¹`. -/
private lemma durfeeH_eq_inv_poch2 (a k : ℕ) :
    durfeeH a k = (poch2 X2 1 (a + k))⁻¹ := by
  induction a generalizing k with
  | zero =>
    unfold durfeeH
    simp [qBinom_zero]
  | succ a ih =>
    rw [durfeeH_succ, ih (k + 1)]
    congr 2
    omega

private lemma poch2_split_Ico {m a : ℕ} (hma : m ≤ a) :
    poch2 X2 1 a = poch2 X2 1 m * ∏ j ∈ Finset.Ico m a, (1 + X2 ^ (j + 1)) := by
  rw [poch2_eq_prod_add, poch2_eq_prod_add]
  have h1 : ∏ j ∈ Finset.range a, (1 + X2 * X2 ^ (1 * j)) =
      ∏ j ∈ Finset.range a, (1 + X2 ^ (j + 1)) := by
    apply Finset.prod_congr rfl; intro j _; congr 1; ring
  have h2 : ∏ j ∈ Finset.range m, (1 + X2 * X2 ^ (1 * j)) =
      ∏ j ∈ Finset.range m, (1 + X2 ^ (j + 1)) := by
    apply Finset.prod_congr rfl; intro j _; congr 1; ring
  rw [h1, h2]
  have hrange : Finset.range a = Finset.range m ∪ Finset.Ico m a := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range m) (Finset.Ico m a) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    rw [Finset.mem_range] at hj1; rw [Finset.mem_Ico] at hj2; omega
  rw [hrange, Finset.prod_union hdisj]

/-- **Wang Theorem 4.1 mod 2** (proved unconditionally via finite Durfee square):
    `f3 N` is even iff `coeff N ((poch2 X2 1 (2 * N + 1))⁻¹) = 0` (Euler's partition number `p(N)` mod 2). -/
theorem f3_even_iff_partition_mod2 (N : ℕ) :
    (∃ m : ℤ, f3 N = 2 * (m : ℚ)) ↔ coeff N ((poch2 X2 1 (2 * N + 1))⁻¹) = 0 := by
  let F_Z : PowerSeries ℤ :=
    ∑ k ∈ Finset.range (N + 1), Xz ^ (k ^ 2) * Ring.inverse (pochZ (-Xz) 1 k ^ 2)
  have hFQ : phiQ F_Z = ∑ k ∈ Finset.range (N + 1), 𝕢 ^ (k ^ 2) * (poch (-𝕢) 1 k ^ 2)⁻¹ := by
    dsimp only [F_Z]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hcc : constantCoeff (pochZ (-Xz) 1 k ^ 2) = 1 := by
      rw [map_pow, constantCoeff_pochZ_eq_one (by simp [Xz]), one_pow]
    rw [map_mul, map_pow, phiQ_X, phiQ_ringInverse hcc, map_pow, phiQ_pochZ, map_neg, phiQ_X]
  unfold f3 seriesCoeff
  rw [even_iff_coeff_phi2_eq_zero hFQ N]
  have hphi2 : phi2 F_Z =
      ∑ k ∈ Finset.range (N + 1), X2 ^ (k ^ 2) * ((poch2 X2 1 k)⁻¹) ^ 2 := by
    dsimp only [F_Z]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hcc : constantCoeff (pochZ (-Xz) 1 k ^ 2) = 1 := by
      rw [map_pow, constantCoeff_pochZ_eq_one (by simp [Xz]), one_pow]
    have hcc2 : constantCoeff (poch2 X2 1 k) = 1 := constantCoeff_poch2_eq_one (by simp [X2]) 1 k
    rw [map_mul, map_pow, phi2_X, phi2_ringInverse hcc, map_pow, phi2_pochZ, map_neg, phi2_X,
      poch2_neg_arg, ps2_inv_sq_of_cc_one hcc2]
  rw [hphi2]
  have hdurf : coeff N ((poch2 X2 1 (2 * N + 1))⁻¹) =
      coeff N (durfeeH (2 * N + 1) 0) := by
    rw [durfeeH_eq_inv_poch2, Nat.add_zero]
  rw [hdurf]
  unfold durfeeH
  rw [map_sum, map_sum]
  have hsplit_sum : ∑ n ∈ Finset.range (2 * N + 1 + 1),
      coeff N (X2 ^ (n * (n + 0)) * qBinom (2 * N + 1) n * (poch2 X2 1 (n + 0))⁻¹) =
      ∑ n ∈ Finset.range (N + 1),
        coeff N (X2 ^ (n * (n + 0)) * qBinom (2 * N + 1) n * (poch2 X2 1 (n + 0))⁻¹) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro n hn1 hn2
    rw [Finset.mem_range] at hn1 hn2
    have hgt : N < n * (n + 0) := by
      have h1 : N + 1 ≤ n := by omega
      have h2 : n ≤ n * n := Nat.le_mul_self n
      have h3 : n * (n + 0) = n * n := by ring
      omega
    rw [mul_assoc]
    exact coeff_X_pow_mul_of_lt _ hgt
  rw [hsplit_sum]
  have hterm : ∀ k ∈ Finset.range (N + 1),
      coeff N (X2 ^ (k * (k + 0)) * qBinom (2 * N + 1) k * (poch2 X2 1 (k + 0))⁻¹) =
      coeff N (X2 ^ (k ^ 2) * ((poch2 X2 1 k)⁻¹) ^ 2) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk_le : k ≤ 2 * N + 1 := by omega
    have hsub_ge : N ≤ 2 * N + 1 - k := by omega
    unfold qBinom
    simp only [hk_le, ↓reduceIte, Nat.add_zero]
    have hcc_sub : constantCoeff (poch2 X2 1 (2 * N + 1 - k)) = 1 :=
      constantCoeff_poch2_eq_one (by simp [X2]) 1 (2 * N + 1 - k)
    have hquot : poch2 X2 1 (2 * N + 1) * (poch2 X2 1 (2 * N + 1 - k))⁻¹ =
        ∏ j ∈ Finset.Ico (2 * N + 1 - k) (2 * N + 1), (1 + X2 ^ (j + 1)) := by
      rw [poch2_split_Ico (m := 2 * N + 1 - k) (a := 2 * N + 1) (by omega)]
      calc poch2 X2 1 (2 * N + 1 - k) *
            (∏ j ∈ Finset.Ico (2 * N + 1 - k) (2 * N + 1), (1 + X2 ^ (j + 1))) *
            (poch2 X2 1 (2 * N + 1 - k))⁻¹
          = (poch2 X2 1 (2 * N + 1 - k) * (poch2 X2 1 (2 * N + 1 - k))⁻¹) *
            ∏ j ∈ Finset.Ico (2 * N + 1 - k) (2 * N + 1), (1 + X2 ^ (j + 1)) := by ring
        _ = 1 * _ := by rw [ps2_mul_inv_cancel_of_cc_one hcc_sub]
        _ = _ := one_mul _
    have hrew : X2 ^ (k * k) *
        (poch2 X2 1 (2 * N + 1) * (poch2 X2 1 k)⁻¹ * (poch2 X2 1 (2 * N + 1 - k))⁻¹) *
        (poch2 X2 1 k)⁻¹ =
        (X2 ^ (k ^ 2) * ((poch2 X2 1 k)⁻¹) ^ 2) *
          (poch2 X2 1 (2 * N + 1) * (poch2 X2 1 (2 * N + 1 - k))⁻¹) := by
      ring
    rw [hrew, hquot]
    exact coeff_mul_prod_Ico_of_le _ hsub_ge
  rw [Finset.sum_congr rfl hterm]

/-- Telescoping sequence `u k = (X; X^2)_k / (X; X)_k` in `PowerSeries (ZMod 2)`. -/
private noncomputable def twoMuU (k : ℕ) : PowerSeries (ZMod 2) :=
  poch2 X2 2 k * (poch2 X2 1 k)⁻¹

private lemma twoMuU_zero : twoMuU 0 = 1 := by
  simp [twoMuU, poch2]

private lemma twoMuU_step (k : ℕ) :
    twoMuU k + twoMuU (k + 1) =
      X2 ^ (k + 1) * (1 + X2 ^ k) * poch2 X2 2 k * (poch2 X2 1 (k + 1))⁻¹ := by
  unfold twoMuU
  have hcc_k : constantCoeff (poch2 X2 1 k) = 1 := constantCoeff_poch2_eq_one (by simp [X2]) 1 k
  have hcc_k1 : constantCoeff (poch2 X2 1 (k + 1)) = 1 :=
    constantCoeff_poch2_eq_one (by simp [X2]) 1 (k + 1)
  have hstep2 : poch2 X2 2 (k + 1) = poch2 X2 2 k * (1 + X2 ^ (2 * k + 1)) := by
    rw [poch2_eq_prod_add, poch2_eq_prod_add, Finset.prod_range_succ]
    congr 2; ring
  have hinv_k : (poch2 X2 1 k)⁻¹ = (1 + X2 ^ (k + 1)) * (poch2 X2 1 (k + 1))⁻¹ := by
    calc (poch2 X2 1 k)⁻¹
        = (poch2 X2 1 k)⁻¹ * (poch2 X2 1 (k + 1) * (poch2 X2 1 (k + 1))⁻¹) := by
          rw [ps2_mul_inv_cancel_of_cc_one hcc_k1, mul_one]
      _ = (poch2 X2 1 k)⁻¹ * ((poch2 X2 1 k * (1 + X2 ^ (k + 1))) * (poch2 X2 1 (k + 1))⁻¹) := by
          rw [poch2_X_succ]
      _ = ((poch2 X2 1 k)⁻¹ * poch2 X2 1 k) * (1 + X2 ^ (k + 1)) * (poch2 X2 1 (k + 1))⁻¹ := by ring
      _ = (1 + X2 ^ (k + 1)) * (poch2 X2 1 (k + 1))⁻¹ := by
          rw [ps2_inv_mul_cancel_of_cc_one hcc_k, one_mul]
  rw [hinv_k, hstep2]
  have hsum : (1 + X2 ^ (k + 1)) + (1 + X2 ^ (2 * k + 1)) = X2 ^ (k + 1) * (1 + X2 ^ k) := by
    have h11 : (1 : PowerSeries (ZMod 2)) + 1 = 0 := ps2_add_self 1
    have hexp : X2 ^ (k + 1) * X2 ^ k = X2 ^ (2 * k + 1) := by rw [← pow_add]; congr 1; omega
    calc (1 + X2 ^ (k + 1)) + (1 + X2 ^ (2 * k + 1))
        = (1 + 1) + (X2 ^ (k + 1) + X2 ^ (2 * k + 1)) := by ring
      _ = 0 + (X2 ^ (k + 1) + X2 ^ (k + 1) * X2 ^ k) := by rw [h11, hexp]
      _ = X2 ^ (k + 1) * (1 + X2 ^ k) := by ring
  calc poch2 X2 2 k * ((1 + X2 ^ (k + 1)) * (poch2 X2 1 (k + 1))⁻¹) +
        poch2 X2 2 k * (1 + X2 ^ (2 * k + 1)) * (poch2 X2 1 (k + 1))⁻¹
      = ((1 + X2 ^ (k + 1)) + (1 + X2 ^ (2 * k + 1))) * poch2 X2 2 k * (poch2 X2 1 (k + 1))⁻¹ := by ring
    _ = X2 ^ (k + 1) * (1 + X2 ^ k) * poch2 X2 2 k * (poch2 X2 1 (k + 1))⁻¹ := by rw [hsum]

private lemma twoMuU_telescope (M : ℕ) :
    1 + ∑ k ∈ Finset.range M,
      X2 ^ (k + 1) * (1 + X2 ^ k) * poch2 X2 2 k * (poch2 X2 1 (k + 1))⁻¹ =
    twoMuU M := by
  induction M with
  | zero => simp [twoMuU_zero]
  | succ M ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, ← twoMuU_step M, ← add_assoc, ps2_add_self, zero_add]

/-- **Exact `twoMu6` Mod-2 Formula**: for every `N`, `twoMu6 N` is even iff
    `coeff N (((poch2 X2 1 (N + 1))⁻¹) ^ 2) = 0`. -/
theorem twoMu6_even_iff_sq_partition_mod2 (N : ℕ) :
    (∃ m : ℤ, twoMu6 N = 2 * (m : ℚ)) ↔
      coeff N (((poch2 X2 1 (N + 1))⁻¹) ^ 2) = 0 := by
  let F_Z : PowerSeries ℤ :=
    1 + ∑ k ∈ Finset.range (N + 1),
      (-1) ^ k * Xz ^ (k + 1) * (1 + Xz ^ k) * pochZ Xz 2 k * Ring.inverse (pochZ (-Xz) 1 (k + 1))
  have hFQ : phiQ F_Z =
      1 + ∑ k ∈ Finset.range (N + 1),
        (-1) ^ k * 𝕢 ^ (k + 1) * (1 + 𝕢 ^ k) * poch 𝕢 2 k * (poch (-𝕢) 1 (k + 1))⁻¹ := by
    dsimp only [F_Z]
    rw [map_add, map_one, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have hcc : constantCoeff (pochZ (-Xz) 1 (k + 1)) = 1 :=
      constantCoeff_pochZ_eq_one (by simp [Xz]) 1 (k + 1)
    rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, phiQ_X,
      map_add, map_one, map_pow, phiQ_X, phiQ_pochZ, phiQ_X,
      phiQ_ringInverse hcc, phiQ_pochZ, map_neg, phiQ_X]
  unfold twoMu6
  rw [even_iff_coeff_phi2_eq_zero hFQ N]
  have hphi2 : phi2 F_Z = twoMuU (N + 1) := by
    dsimp only [F_Z]
    rw [map_add, map_one, map_sum]
    have hsum : ∑ k ∈ Finset.range (N + 1),
        phi2 ((-1) ^ k * Xz ^ (k + 1) * (1 + Xz ^ k) * pochZ Xz 2 k *
          Ring.inverse (pochZ (-Xz) 1 (k + 1))) =
        ∑ k ∈ Finset.range (N + 1),
          X2 ^ (k + 1) * (1 + X2 ^ k) * poch2 X2 2 k * (poch2 X2 1 (k + 1))⁻¹ := by
      apply Finset.sum_congr rfl
      intro k _
      have hcc : constantCoeff (pochZ (-Xz) 1 (k + 1)) = 1 :=
        constantCoeff_pochZ_eq_one (by simp [Xz]) 1 (k + 1)
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_neg, map_one, ps2_neg, one_pow,
        one_mul, map_pow, phi2_X, map_add, map_one, map_pow, phi2_X, phi2_pochZ, phi2_X,
        phi2_ringInverse hcc, phi2_pochZ, map_neg, phi2_X, poch2_neg_arg]
    rw [hsum, twoMuU_telescope]
  rw [hphi2]
  have hcc1 : constantCoeff (poch2 X2 1 (N + 1)) = 1 :=
    constantCoeff_poch2_eq_one (by simp [X2]) 1 (N + 1)
  have hcc2 : constantCoeff (poch2 (X2 ^ 2) 2 (N + 1)) = 1 :=
    constantCoeff_poch2_eq_one (by simp [X2]) 2 (N + 1)
  have hprod : twoMuU (N + 1) =
      (poch2 (X2 ^ 2) 2 (N + 1))⁻¹ *
        ∏ j ∈ Finset.Ico (N + 1) (2 * (N + 1)), (1 + X2 ^ (j + 1)) := by
    have hsplit := poch2_split_Ico (m := N + 1) (a := 2 * (N + 1)) (by omega)
    rw [poch2_two_mul (N + 1)] at hsplit
    unfold twoMuU
    calc poch2 X2 2 (N + 1) * (poch2 X2 1 (N + 1))⁻¹
        = (poch2 (X2 ^ 2) 2 (N + 1))⁻¹ * (poch2 X2 2 (N + 1) * poch2 (X2 ^ 2) 2 (N + 1)) *
          (poch2 X2 1 (N + 1))⁻¹ := by
          calc poch2 X2 2 (N + 1) * (poch2 X2 1 (N + 1))⁻¹
              = 1 * (poch2 X2 2 (N + 1) * (poch2 X2 1 (N + 1))⁻¹) := (one_mul _).symm
            _ = ((poch2 (X2 ^ 2) 2 (N + 1))⁻¹ * poch2 (X2 ^ 2) 2 (N + 1)) *
                (poch2 X2 2 (N + 1) * (poch2 X2 1 (N + 1))⁻¹) := by
                rw [ps2_inv_mul_cancel_of_cc_one hcc2]
            _ = _ := by ring
      _ = (poch2 (X2 ^ 2) 2 (N + 1))⁻¹ *
          (poch2 X2 1 (N + 1) * ∏ j ∈ Finset.Ico (N + 1) (2 * (N + 1)), (1 + X2 ^ (j + 1))) *
          (poch2 X2 1 (N + 1))⁻¹ := by rw [hsplit]
      _ = (poch2 (X2 ^ 2) 2 (N + 1))⁻¹ *
          (poch2 X2 1 (N + 1) * (poch2 X2 1 (N + 1))⁻¹) *
          ∏ j ∈ Finset.Ico (N + 1) (2 * (N + 1)), (1 + X2 ^ (j + 1)) := by ring
      _ = (poch2 (X2 ^ 2) 2 (N + 1))⁻¹ *
          ∏ j ∈ Finset.Ico (N + 1) (2 * (N + 1)), (1 + X2 ^ (j + 1)) := by
          rw [ps2_mul_inv_cancel_of_cc_one hcc1, mul_one]
  rw [hprod, coeff_mul_prod_Ico_of_le _ (by omega : N ≤ N + 1)]
  have hsq : poch2 (X2 ^ 2) 2 (N + 1) = poch2 X2 1 (N + 1) ^ 2 := by
    simpa using (poch2_sq X2 1 (N + 1)).symm
  rw [hsq, ps2_inv_sq_of_cc_one hcc1]

/-- Every odd-indexed coefficient `twoMu6 (2k + 1)` is unconditionally even! -/
theorem twoMu6_odd_is_even (k : ℕ) :
    ∃ m : ℤ, twoMu6 (2 * k + 1) = 2 * (m : ℚ) := by
  rw [twoMu6_even_iff_sq_partition_mod2]
  exact coeff_sq_odd _ k

/-- Every even-indexed coefficient `twoMu6 (2k)` has the exact same parity as `f3 k`! -/
theorem twoMu6_even_iff_f3_even (k : ℕ) :
    (∃ m : ℤ, twoMu6 (2 * k) = 2 * (m : ℚ)) ↔ (∃ m : ℤ, f3 k = 2 * (m : ℚ)) := by
  rw [twoMu6_even_iff_sq_partition_mod2, f3_even_iff_partition_mod2, coeff_sq_even]

/-- **Exact Parity-Type Equivalence (`twoMu6` ↔ `f3`)**:
    unconditionally reduces the sixth-order `(3/4, 1/4)` conjecture for `2μ⁽⁶⁾` to the
    third-order `(1/2, 1/2)` / Parkin–Shanks partition parity conjecture for `f⁽³⁾`. -/
theorem parityType_twoMu6_iff_f3 :
    ParityType twoMu6 (3 / 4) ↔ ParityType f3 (1 / 2) :=
  parityType_three_quarters_iff twoMu6_odd_is_even twoMu6_even_iff_f3_even

/-! ## Section 6: Exact-Equivalence 4-Step Reduction Hypotheses & Main Assembly -/

/-- `H1`: Order-3 & Order-6 `(1/2, 1/2)` core (`f⁽³⁾`, `χ⁽³⁾`, `ψ⁽⁶⁾`).
    Together with our unconditional mod-2 identities, `H1` discharges 7 of the 23 functions:
    `f3`, `phi3`, `phi6`, `twoMu6` (type `3/4`), `chi3`, `gamma6`, and `psi6`. -/
def H1 : Prop :=
  ParityType f3 (1 / 2) ∧ ParityType chi3 (1 / 2) ∧ ParityType psi6 (1 / 2)

/-- `H2`: Order-5 `(1/2, 1/2)` mock theta family (`φ₀⁽⁵⁾`, `φ₁⁽⁵⁾`, `χ₀⁽⁵⁾`, `χ₁⁽⁵⁾`). -/
def H2 : Prop :=
  ParityType phi0 (1 / 2) ∧ ParityType phi1 (1 / 2) ∧
  ParityType chi0 (1 / 2) ∧ ParityType chi1 (1 / 2)

/-- `H3`: Orders 2, 7, 8, and 10 `(1/2, 1/2)` mock theta families (`μ⁽²⁾`, `F₀⁽⁷⁾`, `F₁⁽⁷⁾`,
    `F₂⁽⁷⁾`, `S₀⁽⁸⁾`, `S₁⁽⁸⁾`, `X⁽¹⁰⁾`, `χ⁽¹⁰⁾`). Unconditionally discharges `U₀⁽⁸⁾` as well. -/
def H3 : Prop :=
  ParityType mu2 (1 / 2) ∧ ParityType F07 (1 / 2) ∧ ParityType F17 (1 / 2) ∧
  ParityType F27 (1 / 2) ∧ ParityType S08 (1 / 2) ∧ ParityType S18 (1 / 2) ∧
  ParityType X10 (1 / 2) ∧ ParityType chi10 (1 / 2)

/-- `H4`: Remaining `(3/4, 1/4)` biased-parity family (`f₀⁽⁵⁾`, `f₁⁽⁵⁾`, `λ⁽⁶⁾`),
    after `2μ⁽⁶⁾` is unconditionally discharged by `f⁽³⁾` in `H1`. -/
def H4 : Prop :=
  ParityType f0 (3 / 4) ∧ ParityType f1 (3 / 4) ∧ ParityType lambda6 (3 / 4)

/-- Non-strengthening certification: Wang Conjecture 1.2 is logically equivalent to `H1 ∧ H2 ∧ H3 ∧ H4`. -/
theorem main_implies : type_of% @OMA.S_arxiv_2007_03664_c2.main → H1 ∧ H2 ∧ H3 ∧ H4 := by
  rintro ⟨⟨hmu2, hf3, _, hchi3, hphi0, hphi1, hchi0, hchi1, _, hpsi6, _, hF07, hF17, hF27,
    hS08, hS18, _, hX10, hchi10⟩, ⟨hf0, hf1, _, hlam6⟩⟩
  exact ⟨⟨hf3, hchi3, hpsi6⟩, ⟨hphi0, hphi1, hchi0, hchi1⟩,
    ⟨hmu2, hF07, hF17, hF27, hS08, hS18, hX10, hchi10⟩, ⟨hf0, hf1, hlam6⟩⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2007_03664_c2.main := by
  rintro ⟨hf3, hchi3, hpsi6⟩ ⟨hphi0, hphi1, hchi0, hchi1⟩
    ⟨hmu2, hF07, hF17, hF27, hS08, hS18, hX10, hchi10⟩ ⟨hf0, hf1, hlam6⟩
  have hphi3 : ParityType phi3 (1 / 2) := (parityType_congr_mod2 f3_even_iff_phi3_even).1 hf3
  have hphi6 : ParityType phi6 (1 / 2) := (parityType_congr_mod2 phi6_even_iff_phi3_even).2 hphi3
  have hgamma6 : ParityType gamma6 (1 / 2) := (parityType_congr_mod2 chi3_even_iff_gamma6_even).1 hchi3
  have hU08 : ParityType U08 (1 / 2) := (parityType_congr_mod2 mu2_even_iff_U08_even).1 hmu2
  have htwoMu6 : ParityType twoMu6 (3 / 4) := parityType_twoMu6_iff_f3.2 hf3
  exact ⟨⟨hmu2, hf3, hphi3, hchi3, hphi0, hphi1, hchi0, hchi1, hphi6, hpsi6, hgamma6,
    hF07, hF17, hF27, hS08, hS18, hU08, hX10, hchi10⟩, ⟨hf0, hf1, htwoMu6, hlam6⟩⟩

/-- Exact equivalence certification: `main ↔ H1 ∧ H2 ∧ H3 ∧ H4`. -/
theorem main_iff : type_of% @OMA.S_arxiv_2007_03664_c2.main ↔ H1 ∧ H2 ∧ H3 ∧ H4 :=
  ⟨main_implies, fun ⟨h1, h2, h3, h4⟩ => main h1 h2 h3 h4⟩

end OMA.R_arxiv_2007_03664_c2_R1
