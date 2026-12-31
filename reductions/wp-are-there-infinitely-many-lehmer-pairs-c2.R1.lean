import OMAStatements.S_wp_are_there_infinitely_many_lehmer_pairs_c2

-- Reduction wp-are-there-infinitely-many-lehmer-pairs-c2.R1 of Are there infinitely many Lehmer pairs?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_wp_are_there_infinitely_many_lehmer_pairs_c2_R1

open OMA.S_wp_are_there_infinitely_many_lehmer_pairs_c2

/-!
## Exact-Equivalence 2-Step Reduction of the Lehmer Pair Conjecture

We eliminate all infinite series (`tsum`), convergence proofs, and negative-ordinate symmetry
from the Lehmer pair conjecture, proving unconditionally in Lean 4:

1. **Complex-Analytic Structure of `criticalOrdinates`**:
   - Schwarz reflection (`riemannZeta_conj_of_ne_one`): `conj (ζ (conj s)) = ζ s` for all `s ≠ 1`,
     proved via `DifferentiableAt.conj_conj`, `zeta_eq_tsum_one_div_nat_cpow` on the real ray
     `(1, ∞)`, and the Identity Theorem on `ℂ \ {1}`.
   - Immediate symmetry `neg_mem_criticalOrdinates : -t ∈ criticalOrdinates ↔ t ∈ criticalOrdinates`.
   - Local finiteness (`criticalOrdinates_inter_Icc_finite`): every compact interval `[a, b]`
     contains only finitely many critical ordinates (via `IsCompact.inter_riemannZetaZeros_finite`).

2. **Symmetry, Uniqueness, and Positive-Unboundedness Equivalence**:
   - `AreConsecutive`, `lehmerSum`, and `IsLehmerPair` are invariant under `(γ, γ') ↦ (-γ', -γ)`.
   - Each critical ordinate has at most one successor and one predecessor.
   - `infinite_lehmerPairs_iff_pos_unbounded`: for every `C : ℝ`, the set of Lehmer pairs is
     infinite iff there exist Lehmer pairs `(γ, γ')` with arbitrarily large positive `γ`.

3. **Explicit Telescoping Series Bounds, Full Summability, and Far-Tail Decay**:
   - Elementary telescoping proves `∑' n, 1 / (m + n)^2 ≤ 2 / √m` and
     `∑' n, log(m + n + 1) / (m + n)^2 ≤ 6 / √m` for every `m ≥ 1`.
   - From the classical Backlund (1918) / Titchmarsh Theorem 9.2 unit-interval zero-count bound
     `H1`, we deduce full summability of `lehmerSum γ γ'` and the explicit decomposition into a
     pure finite `Finset.sum` on `[γ - m, γ + m]` plus a far tail bounded by
     `20 * A * (log(γ + 3) + 3) / √m ≤ 1 / γ^3`.

4. **Exact Conditional Equivalence (`H1 → (main ↔ H2)`)**:
   - `H1` (settled, classical 1918): unit-interval zero count `≤ A * log(|u| + 2)`.
   - `H2` (open frontier, zero `tsum`): arbitrarily large positive consecutive pairs `(γ, γ')`
     satisfying the Lehmer inequality against every finite subset `F` of critical ordinates in
     the explicit window `|t - γ| ≤ max (2 * (γ' - γ)) (max 1 ((20 * A * (log(γ + 3) + 3) * γ^3)^2)) + 1`
     with margin `+ 1 / γ^3`.
   - Both `main : H1 → H2 → target` and `main_implies_H2 : H1 → target → H2` (using the single
     conjugate zero `-γ` to lower-bound `lehmerSum γ γ' ≥ 1 / (4 * γ^2)`) are proved in Lean 4.
-/

private lemma riemannZeta_ofReal_conj {x : ℝ} (hx : 1 < x) :
    starRingEnd ℂ (riemannZeta (x : ℂ)) = riemannZeta (x : ℂ) := by
  have hre : 1 < ((x : ℂ)).re := by simpa using hx
  rw [zeta_eq_tsum_one_div_nat_cpow hre]
  have hterm : ∀ n : ℕ, (1 : ℂ) / (n : ℂ) ^ (x : ℂ) = (((1 : ℝ) / (n : ℝ) ^ x : ℝ) : ℂ) := by
    intro n
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg n),
      Complex.ofReal_natCast]
  simp_rw [hterm, ← Complex.ofReal_tsum, Complex.conj_ofReal]

private lemma riemannZeta_conj_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    starRingEnd ℂ (riemannZeta (starRingEnd ℂ s)) = riemannZeta s := by
  let U : Set ℂ := {(1 : ℂ)}ᶜ
  have hUopen : IsOpen U := isOpen_compl_singleton
  have hUpre : IsPreconnected U :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  let g : ℂ → ℂ := fun z => starRingEnd ℂ (riemannZeta (starRingEnd ℂ z))
  have hg_diff : DifferentiableOn ℂ g U := by
    intro z hz
    have hzc : starRingEnd ℂ z ≠ 1 := by
      intro h
      apply hz
      have h' := congrArg (starRingEnd ℂ) h
      simpa using h'
    have hd : DifferentiableAt ℂ riemannZeta (starRingEnd ℂ z) := differentiableAt_riemannZeta hzc
    have hcc : DifferentiableAt ℂ (fun w => starRingEnd ℂ (riemannZeta (starRingEnd ℂ w)))
        (starRingEnd ℂ (starRingEnd ℂ z)) := hd.conj_conj
    simpa [g] using hcc.differentiableWithinAt
  have hg_an : AnalyticOnNhd ℂ g U := hg_diff.analyticOnNhd hUopen
  have hz_diff : DifferentiableOn ℂ riemannZeta U :=
    fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt
  have hz_an : AnalyticOnNhd ℂ riemannZeta U := hz_diff.analyticOnNhd hUopen
  have h2U : (2 : ℂ) ∈ U := by norm_num [U]
  have hfreq : ∃ᶠ z in nhdsWithin (2 : ℂ) {(2 : ℂ)}ᶜ, g z = riemannZeta z := by
    rw [Filter.frequently_iff]
    intro S hS
    rw [mem_nhdsWithin] at hS
    obtain ⟨V, hVopen, h2V, hVS⟩ := hS
    obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hVopen (2 : ℂ) h2V
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδpos : 0 < δ := lt_min (half_pos hεpos) (by norm_num)
    have hδlt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hεpos)
    let x : ℝ := 2 + δ
    have hxgt1 : 1 < x := by linarith
    have hxne2 : (x : ℂ) ≠ (2 : ℂ) := by
      intro h
      have h' : x = 2 := by exact_mod_cast h
      linarith
    have hxV : (x : ℂ) ∈ V := by
      apply hball
      rw [Metric.mem_ball, Complex.dist_eq]
      have hsub : (x : ℂ) - (2 : ℂ) = ((δ : ℝ) : ℂ) := by
        simp [x]
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hδpos)]
      exact hδlt
    refine ⟨(x : ℂ), hVS ⟨hxV, hxne2⟩, ?_⟩
    simp only [g, Complex.conj_ofReal]
    exact riemannZeta_ofReal_conj hxgt1
  exact hg_an.eqOn_of_preconnected_of_frequently_eq hz_an hUpre h2U hfreq hs

private lemma neg_mem_criticalOrdinates {t : ℝ} :
    -t ∈ criticalOrdinates ↔ t ∈ criticalOrdinates := by
  have haux : ∀ u : ℝ, u ∈ criticalOrdinates → -u ∈ criticalOrdinates := by
    intro u hu
    change riemannZeta ((1 / 2 : ℂ) + ((-u : ℝ) : ℂ) * Complex.I) = 0
    have hne : ((1 / 2 : ℂ) + (u : ℂ) * Complex.I) ≠ 1 := by
      intro h
      have hre := congrArg Complex.re h
      norm_num at hre
    have hconj : starRingEnd ℂ ((1 / 2 : ℂ) + (u : ℂ) * Complex.I) =
        (1 / 2 : ℂ) + ((-u : ℝ) : ℂ) * Complex.I := by
      simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    have hzeta := riemannZeta_conj_of_ne_one hne
    rw [hconj] at hzeta
    have h0 : starRingEnd ℂ (riemannZeta ((1 / 2 : ℂ) + ((-u : ℝ) : ℂ) * Complex.I)) = 0 := by
      rw [hzeta]
      exact hu
    have h1 := congrArg (starRingEnd ℂ) h0
    simpa using h1
  exact ⟨fun h => by simpa using haux (-t) h, haux t⟩

private lemma criticalOrdinates_inter_Icc_finite (a b : ℝ) :
    (criticalOrdinates ∩ Set.Icc a b).Finite := by
  let φ : ℝ → ℂ := fun t => (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hφ_cont : Continuous φ :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hφ_inj : Function.Injective φ := by
    intro x y h
    have him := congrArg Complex.im h
    simpa [φ] using him
  have hcomp : IsCompact (φ '' Set.Icc a b) := isCompact_Icc.image hφ_cont
  have hfin : (φ '' Set.Icc a b ∩ riemannZetaZeros).Finite :=
    hcomp.inter_riemannZetaZeros_finite
  have hsub : criticalOrdinates ∩ Set.Icc a b ⊆ φ ⁻¹' (φ '' Set.Icc a b ∩ riemannZetaZeros) := by
    intro t ⟨ht, hIcc⟩
    exact ⟨⟨t, hIcc, rfl⟩, ht⟩
  exact (hfin.preimage (hφ_inj.injOn)).subset hsub

private lemma areConsecutive_neg {γ γ' : ℝ} :
    AreConsecutive (-γ') (-γ) ↔ AreConsecutive γ γ' := by
  have haux : ∀ a b : ℝ, AreConsecutive a b → AreConsecutive (-b) (-a) := by
    rintro a b ⟨ha, hb, hab, hnone⟩
    refine ⟨neg_mem_criticalOrdinates.mpr hb, neg_mem_criticalOrdinates.mpr ha,
      neg_lt_neg hab, ?_⟩
    intro t ht ⟨ht1, ht2⟩
    exact hnone (-t) (neg_mem_criticalOrdinates.mpr ht) ⟨by linarith, by linarith⟩
  exact ⟨fun h => by simpa using haux (-γ') (-γ) h, haux γ γ'⟩

private lemma areConsecutive_unique_right {γ γ₁ γ₂ : ℝ}
    (h1 : AreConsecutive γ γ₁) (h2 : AreConsecutive γ γ₂) : γ₁ = γ₂ := by
  rcases lt_trichotomy γ₁ γ₂ with hlt | heq | hgt
  · exact False.elim (h2.2.2.2 γ₁ h1.2.1 ⟨h1.2.2.1, hlt⟩)
  · exact heq
  · exact False.elim (h1.2.2.2 γ₂ h2.2.1 ⟨h2.2.2.1, hgt⟩)

private lemma areConsecutive_unique_left {γ₁ γ₂ γ' : ℝ}
    (h1 : AreConsecutive γ₁ γ') (h2 : AreConsecutive γ₂ γ') : γ₁ = γ₂ := by
  have h1' := areConsecutive_neg.mpr h1
  have h2' := areConsecutive_neg.mpr h2
  have heq := areConsecutive_unique_right h1' h2'
  linarith

private lemma lehmerSum_nonneg (γ γ' : ℝ) : 0 ≤ lehmerSum γ γ' := by
  unfold lehmerSum
  refine tsum_nonneg ?_
  intro t
  positivity

private lemma lehmerSum_neg (γ γ' : ℝ) : lehmerSum (-γ') (-γ) = lehmerSum γ γ' := by
  unfold lehmerSum
  let e : {t : ℝ // t ∈ criticalOrdinates ∧ t ≠ -γ' ∧ t ≠ -γ} ≃
      {t : ℝ // t ∈ criticalOrdinates ∧ t ≠ γ ∧ t ≠ γ'} :=
    { toFun := fun t =>
        ⟨-t.1, neg_mem_criticalOrdinates.mpr t.2.1,
          fun h => t.2.2.2 (by linarith), fun h => t.2.2.1 (by linarith)⟩
      invFun := fun t =>
        ⟨-t.1, neg_mem_criticalOrdinates.mpr t.2.1,
          fun h => t.2.2.2 (by linarith), fun h => t.2.2.1 (by linarith)⟩
      left_inv := fun t => Subtype.ext (neg_neg t.1)
      right_inv := fun t => Subtype.ext (neg_neg t.1) }
  rw [← e.tsum_eq]
  refine tsum_congr ?_
  intro t
  change 1 / (t.1 - -γ') ^ 2 + 1 / (t.1 - -γ) ^ 2 =
    1 / (-t.1 - γ) ^ 2 + 1 / (-t.1 - γ') ^ 2
  have h1 : (-t.1 - γ) ^ 2 = (t.1 - -γ) ^ 2 := by ring
  have h2 : (-t.1 - γ') ^ 2 = (t.1 - -γ') ^ 2 := by ring
  rw [h1, h2, add_comm]

private lemma isLehmerPair_neg {C γ γ' : ℝ} :
    IsLehmerPair C (-γ') (-γ) ↔ IsLehmerPair C γ γ' := by
  unfold IsLehmerPair
  rw [areConsecutive_neg, lehmerSum_neg]
  have hsq : (-γ' - -γ) ^ 2 = (γ - γ') ^ 2 := by ring
  rw [hsq]

private lemma infinite_lehmerPairs_iff_pos_unbounded (C : ℝ) :
    Set.Infinite {p : ℝ × ℝ | IsLehmerPair C p.1 p.2} ↔
      ∀ T : ℝ, ∃ γ γ' : ℝ, T < γ ∧ IsLehmerPair C γ γ' := by
  constructor
  · intro hinf T
    by_contra h
    push Not at h
    let M : ℝ := max T 0
    have hupper : ∀ p : ℝ × ℝ, IsLehmerPair C p.1 p.2 → p.1 ≤ M := by
      intro p hp
      have hleT : p.1 ≤ T := le_of_not_gt (fun hgt => h p.1 p.2 hgt hp)
      exact le_trans hleT (le_max_left T 0)
    have hlower : ∀ p : ℝ × ℝ, IsLehmerPair C p.1 p.2 → -M ≤ p.2 := by
      intro p hp
      have hneg := isLehmerPair_neg.mpr hp
      have hle := hupper (-p.2, -p.1) hneg
      linarith
    have hsplit : {p : ℝ × ℝ | IsLehmerPair C p.1 p.2} ⊆
        {p : ℝ × ℝ | IsLehmerPair C p.1 p.2 ∧ p.1 ∈ Set.Icc (-M) M} ∪
        {p : ℝ × ℝ | IsLehmerPair C p.1 p.2 ∧ p.1 < -M} := by
      intro p hp
      by_cases h1 : -M ≤ p.1
      · exact Or.inl ⟨hp, h1, hupper p hp⟩
      · exact Or.inr ⟨hp, lt_of_not_ge h1⟩
    have hfin1 : {p : ℝ × ℝ | IsLehmerPair C p.1 p.2 ∧ p.1 ∈ Set.Icc (-M) M}.Finite := by
      have hdom : (criticalOrdinates ∩ Set.Icc (-M) M).Finite :=
        criticalOrdinates_inter_Icc_finite (-M) M
      refine Set.Finite.of_finite_image (f := Prod.fst) ?_ ?_
      · refine hdom.subset ?_
        rintro _ ⟨p, ⟨hp, hIcc⟩, rfl⟩
        exact ⟨hp.1.1, hIcc⟩
      · intro p hp q hq hfst
        have hsnd : p.2 = q.2 := by
          have hp1 : AreConsecutive p.1 p.2 := hp.1.1
          have hq1 : AreConsecutive p.1 q.2 := by simpa [hfst] using hq.1.1
          exact areConsecutive_unique_right hp1 hq1
        exact Prod.ext hfst hsnd
    have hfin2 : {p : ℝ × ℝ | IsLehmerPair C p.1 p.2 ∧ p.1 < -M}.Finite := by
      refine Set.Subsingleton.finite ?_
      intro p hp q hq
      have hpm : -M ≤ p.2 := hlower p hp.1
      have hqm : -M ≤ q.2 := hlower q hq.1
      have hp1 : p.1 = q.1 := by
        rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
        · exact False.elim (hp.1.1.2.2.2 q.1 hq.1.1.1 ⟨hlt, lt_of_lt_of_le hq.2 hpm⟩)
        · exact heq
        · exact False.elim (hq.1.1.2.2.2 p.1 hp.1.1.1 ⟨hgt, lt_of_lt_of_le hp.2 hqm⟩)
      have hp2 : p.2 = q.2 := by
        have hq1 : AreConsecutive p.1 q.2 := by simpa [hp1] using hq.1.1
        exact areConsecutive_unique_right hp.1.1 hq1
      exact Prod.ext hp1 hp2
    exact hinf ((hfin1.union hfin2).subset hsplit)
  · intro hunb hfin
    by_cases hne : {p : ℝ × ℝ | IsLehmerPair C p.1 p.2}.Nonempty
    · let S : Finset (ℝ × ℝ) := hfin.toFinset
      have hSne : S.Nonempty := by
        rcases hne with ⟨p, hp⟩
        exact ⟨p, hfin.mem_toFinset.mpr hp⟩
      let M : ℝ := (S.image Prod.fst).max' (hSne.image Prod.fst)
      obtain ⟨γ, γ', hγM, hpair⟩ := hunb M
      have hmem : γ ∈ S.image Prod.fst :=
        Finset.mem_image.mpr ⟨(γ, γ'), hfin.mem_toFinset.mpr hpair, rfl⟩
      have hle : γ ≤ M := Finset.le_max' _ _ hmem
      linarith
    · obtain ⟨γ, γ', _, hpair⟩ := hunb 0
      exact hne ⟨(γ, γ'), hpair⟩

private lemma partial_sum_inv_sq_shift_le (m : ℕ) (hm : 1 ≤ m) (N : ℕ) :
    (∑ n ∈ Finset.range N, (1 : ℝ) / ((m + n : ℕ) : ℝ) ^ 2) ≤ 2 / Real.sqrt (m : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsqrt_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
    calc
      Real.sqrt (m : ℝ) ≤ Real.sqrt ((m : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      _ = (m : ℝ) := Real.sqrt_sq (le_of_lt hmpos)
  have hinv_le : (1 : ℝ) / (m : ℝ) ≤ 1 / Real.sqrt (m : ℝ) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hmpos) hsqrt_le
  cases N with
  | zero =>
    simp
    positivity
  | succ K =>
    rw [Finset.sum_range_succ']
    have h0 : (1 : ℝ) / ((m + 0 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) := by
      simp only [add_zero]
      have hsq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le hmpos hsq
    have htail :
        (∑ k ∈ Finset.range K, (1 : ℝ) / ((m + (k + 1) : ℕ) : ℝ) ^ 2) ≤ 1 / (m : ℝ) := by
      have hstep : ∀ k : ℕ,
          (1 : ℝ) / ((m + (k + 1) : ℕ) : ℝ) ^ 2 ≤
            1 / ((m + k : ℕ) : ℝ) - 1 / ((m + (k + 1) : ℕ) : ℝ) := by
        intro k
        have hpos1 : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by
          have : 0 < m + k := by omega
          exact_mod_cast this
        have hpos2 : (0 : ℝ) < ((m + (k + 1) : ℕ) : ℝ) := by
          have : 0 < m + (k + 1) := by omega
          exact_mod_cast this
        have hdiff : ((m + (k + 1) : ℕ) : ℝ) - ((m + k : ℕ) : ℝ) = 1 := by
          push_cast; ring
        rw [div_sub_div _ _ (ne_of_gt hpos1) (ne_of_gt hpos2)]
        rw [one_mul, mul_one, hdiff]
        have hle : ((m + k : ℕ) : ℝ) * ((m + (k + 1) : ℕ) : ℝ) ≤
            ((m + (k + 1) : ℕ) : ℝ) ^ 2 := by
          have h12 : ((m + k : ℕ) : ℝ) ≤ ((m + (k + 1) : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_succ (m + k)
          nlinarith
        exact one_div_le_one_div_of_le (mul_pos hpos1 hpos2) hle
      have htele :
          (∑ k ∈ Finset.range K,
            (1 / ((m + k : ℕ) : ℝ) - 1 / ((m + (k + 1) : ℕ) : ℝ))) =
            1 / ((m + 0 : ℕ) : ℝ) - 1 / ((m + K : ℕ) : ℝ) := by
        induction K with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ, ih]
          ring
      calc
        (∑ k ∈ Finset.range K, (1 : ℝ) / ((m + (k + 1) : ℕ) : ℝ) ^ 2)
          ≤ ∑ k ∈ Finset.range K,
              (1 / ((m + k : ℕ) : ℝ) - 1 / ((m + (k + 1) : ℕ) : ℝ)) :=
            Finset.sum_le_sum (fun k _ => hstep k)
        _ = 1 / ((m + 0 : ℕ) : ℝ) - 1 / ((m + K : ℕ) : ℝ) := htele
        _ ≤ 1 / (m : ℝ) := by
          simp only [add_zero]
          have hnn : (0 : ℝ) ≤ 1 / ((m + K : ℕ) : ℝ) := by positivity
          linarith
    have hsplit2 : (2 : ℝ) / Real.sqrt (m : ℝ) = 1 / Real.sqrt (m : ℝ) + 1 / Real.sqrt (m : ℝ) := by
      ring
    linarith

private lemma tsum_inv_sq_shift_le (m : ℕ) (hm : 1 ≤ m) :
    Summable (fun n : ℕ => (1 : ℝ) / ((m + n : ℕ) : ℝ) ^ 2) ∧
      (∑' n : ℕ, (1 : ℝ) / ((m + n : ℕ) : ℝ) ^ 2) ≤ 2 / Real.sqrt (m : ℝ) := by
  have hnonneg : ∀ n : ℕ, (0 : ℝ) ≤ 1 / ((m + n : ℕ) : ℝ) ^ 2 := fun n => by positivity
  have hsum : Summable (fun n : ℕ => (1 : ℝ) / ((m + n : ℕ) : ℝ) ^ 2) :=
    summable_of_sum_range_le hnonneg (partial_sum_inv_sq_shift_le m hm)
  refine ⟨hsum, ?_⟩
  exact Real.tsum_le_of_sum_range_le hnonneg (partial_sum_inv_sq_shift_le m hm)

private lemma log_succ_le_two_sqrt (k : ℕ) (hk : 1 ≤ k) :
    Real.log ((k + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hsq : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) :=
    Real.sq_sqrt (le_of_lt hk1pos)
  have hlog : Real.log ((k + 1 : ℕ) : ℝ) = 2 * Real.log (Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
    rw [← hsq, Real.log_pow]
    norm_num
  have h1 : Real.log (Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hk1pos)
  have h2 : Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) + 1 := by
    have hnn : 0 ≤ Real.sqrt (k : ℝ) + 1 := by positivity
    rw [← Real.sqrt_sq hnn]
    apply Real.sqrt_le_sqrt
    have hsqk : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (le_of_lt hkpos)
    have hsknn : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
    push_cast
    nlinarith
  linarith

private lemma partial_sum_log_div_sq_shift_le (m : ℕ) (hm : 1 ≤ m) (N : ℕ) :
    (∑ n ∈ Finset.range N, Real.log ((m + n + 1 : ℕ) : ℝ) / ((m + n : ℕ) : ℝ) ^ 2) ≤
      6 / Real.sqrt (m : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmain : ∀ n : ℕ,
      Real.log ((m + n + 1 : ℕ) : ℝ) / ((m + n : ℕ) : ℝ) ^ 2 ≤
        2 * (1 / (((m + n : ℕ) : ℝ) * Real.sqrt ((m + n : ℕ) : ℝ))) := by
    intro n
    have hk1 : 1 ≤ m + n := by omega
    have hkpos : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk1)
    have hskpos : 0 < Real.sqrt ((m + n : ℕ) : ℝ) := Real.sqrt_pos.mpr hkpos
    have hlog := log_succ_le_two_sqrt (m + n) hk1
    have hsq : Real.sqrt ((m + n : ℕ) : ℝ) ^ 2 = ((m + n : ℕ) : ℝ) :=
      Real.sq_sqrt (le_of_lt hkpos)
    have hdiv : Real.log ((m + n + 1 : ℕ) : ℝ) / ((m + n : ℕ) : ℝ) ^ 2 ≤
        (2 * Real.sqrt ((m + n : ℕ) : ℝ)) / ((m + n : ℕ) : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hlog (sq_nonneg _)
    have heq : (2 * Real.sqrt ((m + n : ℕ) : ℝ)) / ((m + n : ℕ) : ℝ) ^ 2 =
        2 * (1 / (((m + n : ℕ) : ℝ) * Real.sqrt ((m + n : ℕ) : ℝ))) := by
      field_simp [ne_of_gt hkpos, ne_of_gt hskpos]
      nlinarith [hsq]
    linarith
  have hsum_inv :
      (∑ n ∈ Finset.range N, (1 : ℝ) / (((m + n : ℕ) : ℝ) * Real.sqrt ((m + n : ℕ) : ℝ))) ≤
        3 / Real.sqrt (m : ℝ) := by
    cases N with
    | zero =>
      simp
      positivity
    | succ K =>
      rw [Finset.sum_range_succ']
      have h0 : (1 : ℝ) / (((m + 0 : ℕ) : ℝ) * Real.sqrt ((m + 0 : ℕ) : ℝ)) ≤
          1 / Real.sqrt (m : ℝ) := by
        simp only [add_zero]
        have hle : Real.sqrt (m : ℝ) ≤ (m : ℝ) * Real.sqrt (m : ℝ) := by
          have := Real.sqrt_nonneg (m : ℝ)
          nlinarith
        exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hmpos) hle
      have hstep : ∀ k : ℕ,
          (1 : ℝ) / (((m + (k + 1) : ℕ) : ℝ) * Real.sqrt ((m + (k + 1) : ℕ) : ℝ)) ≤
            2 / Real.sqrt ((m + k : ℕ) : ℝ) - 2 / Real.sqrt ((m + (k + 1) : ℕ) : ℝ) := by
        intro k
        have hpos1 : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by
          have : 0 < m + k := by omega
          exact_mod_cast this
        have hpos2 : (0 : ℝ) < ((m + (k + 1) : ℕ) : ℝ) := by
          have : 0 < m + (k + 1) := by omega
          exact_mod_cast this
        set a : ℝ := Real.sqrt ((m + k : ℕ) : ℝ)
        set b : ℝ := Real.sqrt ((m + (k + 1) : ℕ) : ℝ)
        have ha : 0 < a := Real.sqrt_pos.mpr hpos1
        have hb : 0 < b := Real.sqrt_pos.mpr hpos2
        have ha2 : a ^ 2 = ((m + k : ℕ) : ℝ) := Real.sq_sqrt (le_of_lt hpos1)
        have hb2 : b ^ 2 = ((m + (k + 1) : ℕ) : ℝ) := Real.sq_sqrt (le_of_lt hpos2)
        have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ (m + k))
        have hdiff_sq : b ^ 2 - a ^ 2 = 1 := by
          rw [hb2, ha2]; push_cast; ring
        have hmul_pos : 0 < a * b * (b + a) := by positivity
        have hden : a * b * (b + a) ≤ 2 * (b ^ 2 * b) := by nlinarith
        have hrhs : 2 / a - 2 / b = 2 / (a * b * (b + a)) := by
          have hba : b - a = 1 / (b + a) := by
            have hne : b + a ≠ 0 := by linarith
            field_simp [hne]
            nlinarith [hdiff_sq]
          rw [div_sub_div _ _ (ne_of_gt ha) (ne_of_gt hb)]
          have : 2 * b - a * 2 = 2 * (b - a) := by ring
          rw [this, hba]
          field_simp [ne_of_gt ha, ne_of_gt hb]
        rw [hrhs, ← hb2]
        have h2 : (1 : ℝ) / (b ^ 2 * b) = 2 / (2 * (b ^ 2 * b)) := by
          field_simp [ne_of_gt hb]
        rw [h2]
        exact div_le_div_of_nonneg_left (by norm_num) hmul_pos hden
      have htele :
          (∑ k ∈ Finset.range K,
            (2 / Real.sqrt ((m + k : ℕ) : ℝ) - 2 / Real.sqrt ((m + (k + 1) : ℕ) : ℝ))) =
            2 / Real.sqrt ((m + 0 : ℕ) : ℝ) - 2 / Real.sqrt ((m + K : ℕ) : ℝ) := by
        induction K with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ, ih]
          ring
      have htail :
          (∑ k ∈ Finset.range K,
            (1 : ℝ) / (((m + (k + 1) : ℕ) : ℝ) * Real.sqrt ((m + (k + 1) : ℕ) : ℝ))) ≤
            2 / Real.sqrt (m : ℝ) := by
        calc
          _ ≤ ∑ k ∈ Finset.range K,
                (2 / Real.sqrt ((m + k : ℕ) : ℝ) - 2 / Real.sqrt ((m + (k + 1) : ℕ) : ℝ)) :=
              Finset.sum_le_sum (fun k _ => hstep k)
          _ = 2 / Real.sqrt ((m + 0 : ℕ) : ℝ) - 2 / Real.sqrt ((m + K : ℕ) : ℝ) := htele
          _ ≤ 2 / Real.sqrt (m : ℝ) := by
            simp only [add_zero]
            have hnn : (0 : ℝ) ≤ 2 / Real.sqrt ((m + K : ℕ) : ℝ) := by positivity
            linarith
      have hsplit3 : (3 : ℝ) / Real.sqrt (m : ℝ) = 2 / Real.sqrt (m : ℝ) + 1 / Real.sqrt (m : ℝ) := by
        ring
      linarith
  calc
    (∑ n ∈ Finset.range N, Real.log ((m + n + 1 : ℕ) : ℝ) / ((m + n : ℕ) : ℝ) ^ 2)
      ≤ ∑ n ∈ Finset.range N,
          2 * (1 / (((m + n : ℕ) : ℝ) * Real.sqrt ((m + n : ℕ) : ℝ))) :=
        Finset.sum_le_sum (fun n _ => hmain n)
    _ = 2 * ∑ n ∈ Finset.range N,
          (1 / (((m + n : ℕ) : ℝ) * Real.sqrt ((m + n : ℕ) : ℝ))) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * (3 / Real.sqrt (m : ℝ)) := by linarith
    _ = 6 / Real.sqrt (m : ℝ) := by ring

private lemma tsum_log_div_sq_shift_le (m : ℕ) (hm : 1 ≤ m) :
    Summable (fun n : ℕ => Real.log ((m + n + 1 : ℕ) : ℝ) / ((m + n : ℕ) : ℝ) ^ 2) ∧
      (∑' n : ℕ, Real.log ((m + n + 1 : ℕ) : ℝ) / ((m + n : ℕ) : ℝ) ^ 2) ≤
        6 / Real.sqrt (m : ℝ) := by
  have hnonneg : ∀ n : ℕ,
      (0 : ℝ) ≤ Real.log ((m + n + 1 : ℕ) : ℝ) / ((m + n : ℕ) : ℝ) ^ 2 := by
    intro n
    have h1 : (1 : ℝ) ≤ ((m + n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m + n)
    exact div_nonneg (Real.log_nonneg h1) (sq_nonneg _)
  have hsum := summable_of_sum_range_le hnonneg (partial_sum_log_div_sq_shift_le m hm)
  exact ⟨hsum, Real.tsum_le_of_sum_range_le hnonneg (partial_sum_log_div_sq_shift_le m hm)⟩

private lemma summable_and_farTail_le {A : ℝ} (hApos : 0 < A)
    (hA : ∀ u : ℝ, ((criticalOrdinates ∩ Set.Icc u (u + 1)).ncard : ℝ) ≤ A * Real.log (|u| + 2))
    {γ γ' : ℝ} (hγ2 : 2 < γ) (hγγ' : γ < γ')
    {m : ℕ} (hm : 1 ≤ m) (hm2 : 2 * (γ' - γ) ≤ (m : ℝ)) :
    Summable (fun t : {t : ℝ // t ∈ criticalOrdinates ∧ t ≠ γ ∧ t ≠ γ'} =>
      1 / ((t : ℝ) - γ) ^ 2 + 1 / ((t : ℝ) - γ') ^ 2) ∧
    lehmerSum γ γ' ≤
      (∑ t ∈ ((criticalOrdinates_inter_Icc_finite (γ - m) (γ + m)).toFinset.filter
          (fun t => t ≠ γ ∧ t ≠ γ')),
        (1 / (t - γ) ^ 2 + 1 / (t - γ') ^ 2)) +
      20 * A * (Real.log (γ + 3) + 3) / Real.sqrt (m : ℝ) := by
  classical
  let f : ℝ → ℝ := fun t => 1 / (t - γ) ^ 2 + 1 / (t - γ') ^ 2
  have hf_nn : ∀ t : ℝ, 0 ≤ f t := fun t => by positivity
  let Floc : Finset ℝ :=
    (criticalOrdinates_inter_Icc_finite (γ - m) (γ + m)).toFinset.filter
      (fun t => t ≠ γ ∧ t ≠ γ')
  -- Bound for any finite set of far ordinates (|t - γ| > m)
  have hfar_fin : ∀ G : Finset ℝ,
      (∀ t ∈ G, t ∈ criticalOrdinates ∧ (m : ℝ) < |t - γ|) →
      (∑ t ∈ G, f t) ≤ 20 * A * (Real.log (γ + 3) + 3) / Real.sqrt (m : ℝ) := by
    intro G hG
    -- Every t ∈ G has a shell index n : ℕ with m + n ≤ |t - γ| < m + n + 1
    let shell : ℝ → ℕ := fun t => Nat.floor |t - γ| - m
    let K : ℕ := (G.image shell).sup id + 1
    have hG_sub : G ⊆ (Finset.range K).biUnion (fun n => G.filter (fun t => shell t = n)) := by
      intro t ht
      rw [Finset.mem_biUnion]
      refine ⟨shell t, ?_, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩
      rw [Finset.mem_range]
      have hle : shell t ≤ (G.image shell).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem shell ht)
      omega
    have hG_sum : (∑ t ∈ G, f t) ≤
        ∑ n ∈ Finset.range K, ∑ t ∈ G.filter (fun t => shell t = n), f t := by
      calc
        (∑ t ∈ G, f t) ≤ ∑ t ∈ (Finset.range K).biUnion
            (fun n => G.filter (fun t => shell t = n)), f t :=
          Finset.sum_le_sum_of_subset_of_nonneg hG_sub (fun t _ _ => hf_nn t)
        _ = ∑ n ∈ Finset.range K, ∑ t ∈ G.filter (fun t => shell t = n), f t := by
          rw [Finset.sum_biUnion]
          intro i _ j _ hij
          exact Finset.disjoint_filter.mpr (fun _ _ hi hj => hij (hi.symm.trans hj))
    -- Bound each shell n
    have hshell_bound : ∀ n : ℕ,
        (∑ t ∈ G.filter (fun t => shell t = n), f t) ≤
          10 * A * (Real.log (γ + 3) * (1 / ((m + n : ℕ) : ℝ) ^ 2) +
            Real.log ((m + n + 1 : ℕ) : ℝ) / ((m + n : ℕ) : ℝ) ^ 2) := by
      intro n
      set Gn := G.filter (fun t => shell t = n)
      have hmn_pos : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by
        have : 0 < m + n := by omega
        exact_mod_cast this
      -- Each t ∈ Gn satisfies f t ≤ 5 / (m + n)^2 and lies in left or right unit interval
      let I_r : Finset ℝ :=
        (criticalOrdinates_inter_Icc_finite (γ + (m + n : ℕ)) (γ + (m + n : ℕ) + 1)).toFinset
      let I_l : Finset ℝ :=
        (criticalOrdinates_inter_Icc_finite (γ - (m + n : ℕ) - 1) (γ - (m + n : ℕ))).toFinset
      have hGn_sub : Gn ⊆ I_r ∪ I_l := by
        intro t ht
        rw [Finset.mem_filter] at ht
        rcases ht with ⟨htG, hsh⟩
        rcases hG t htG with ⟨htcrit, htm⟩
        have hfl_ge : m ≤ Nat.floor |t - γ| := by
          exact Nat.le_floor (le_of_lt htm)
        have hfl_eq : Nat.floor |t - γ| = m + n := by
          dsimp only [shell] at hsh
          omega
        have hlo : ((m + n : ℕ) : ℝ) ≤ |t - γ| := by
          rw [← hfl_eq]
          exact Nat.floor_le (abs_nonneg _)
        have hhi : |t - γ| < ((m + n : ℕ) : ℝ) + 1 := by
          have := Nat.lt_floor_add_one |t - γ|
          rw [hfl_eq] at this
          simpa using this
        rw [Finset.mem_union]
        by_cases hsign : 0 ≤ t - γ
        · left
          rw [abs_of_nonneg hsign] at hlo hhi
          rw [Set.Finite.mem_toFinset]
          exact ⟨htcrit, ⟨by linarith, by linarith⟩⟩
        · right
          rw [abs_of_neg (lt_of_not_ge hsign)] at hlo hhi
          rw [Set.Finite.mem_toFinset]
          exact ⟨htcrit, ⟨by linarith, by linarith⟩⟩
      have hft_le : ∀ t ∈ Gn, f t ≤ 5 / ((m + n : ℕ) : ℝ) ^ 2 := by
        intro t ht
        rw [Finset.mem_filter] at ht
        rcases ht with ⟨htG, hsh⟩
        rcases hG t htG with ⟨_, htm⟩
        have hfl_ge : m ≤ Nat.floor |t - γ| := Nat.le_floor (le_of_lt htm)
        have hfl_eq : Nat.floor |t - γ| = m + n := by
          dsimp only [shell] at hsh
          omega
        have hlo : ((m + n : ℕ) : ℝ) ≤ |t - γ| := by
          rw [← hfl_eq]
          exact Nat.floor_le (abs_nonneg _)
        have habs_half : |t - γ| / 2 ≤ |t - γ'| := by
          have htri : |t - γ| ≤ |t - γ'| + |γ' - γ| := by
            have : t - γ = (t - γ') + (γ' - γ) := by ring
            rw [this]
            exact abs_add_le _ _
          have hgap : |γ' - γ| = γ' - γ := abs_of_pos (sub_pos.mpr hγγ')
          rw [hgap] at htri
          linarith
        have hsq1 : ((m + n : ℕ) : ℝ) ^ 2 ≤ (t - γ) ^ 2 := by
          rw [← sq_abs (t - γ)]
          exact sq_le_sq' (by linarith) hlo
        have hsq2 : ((m + n : ℕ) : ℝ) ^ 2 / 4 ≤ (t - γ') ^ 2 := by
          rw [← sq_abs (t - γ')]
          have hle2 : ((m + n : ℕ) : ℝ) / 2 ≤ |t - γ'| := by linarith
          have hsq' : (((m + n : ℕ) : ℝ) / 2) ^ 2 ≤ |t - γ'| ^ 2 :=
            sq_le_sq' (by linarith) hle2
          linarith
        have hinv1 : 1 / (t - γ) ^ 2 ≤ 1 / ((m + n : ℕ) : ℝ) ^ 2 :=
          one_div_le_one_div_of_le (sq_pos_of_pos hmn_pos) hsq1
        have hinv2 : 1 / (t - γ') ^ 2 ≤ 4 / ((m + n : ℕ) : ℝ) ^ 2 := by
          have hpos4 : (0 : ℝ) < ((m + n : ℕ) : ℝ) ^ 2 / 4 := by positivity
          have := one_div_le_one_div_of_le hpos4 hsq2
          have heq : 1 / (((m + n : ℕ) : ℝ) ^ 2 / 4) = 4 / ((m + n : ℕ) : ℝ) ^ 2 := by ring
          linarith
        dsimp only [f]
        have hsplit5 : (5 : ℝ) / ((m + n : ℕ) : ℝ) ^ 2 =
            1 / ((m + n : ℕ) : ℝ) ^ 2 + 4 / ((m + n : ℕ) : ℝ) ^ 2 := by ring
        linarith
      have hcard_r : (I_r.card : ℝ) ≤ A * Real.log (γ + ((m + n : ℕ) : ℝ) + 3) := by
        have hfin_r := criticalOrdinates_inter_Icc_finite (γ + (m + n : ℕ)) (γ + (m + n : ℕ) + 1)
        have hnc : I_r.card = (criticalOrdinates ∩
            Set.Icc (γ + (m + n : ℕ)) (γ + (m + n : ℕ) + 1)).ncard := by
          rw [Set.ncard_eq_toFinset_card _ hfin_r]
        rw [hnc]
        have h1 := hA (γ + (m + n : ℕ))
        have habs : |γ + ((m + n : ℕ) : ℝ)| + 2 ≤ γ + ((m + n : ℕ) : ℝ) + 3 := by
          rw [abs_of_nonneg (by positivity)]
          linarith
        have hlog_le : Real.log (|γ + ((m + n : ℕ) : ℝ)| + 2) ≤
            Real.log (γ + ((m + n : ℕ) : ℝ) + 3) :=
          Real.log_le_log (by positivity) habs
        exact le_trans h1 (mul_le_mul_of_nonneg_left hlog_le (le_of_lt hApos))
      have hcard_l : (I_l.card : ℝ) ≤ A * Real.log (γ + ((m + n : ℕ) : ℝ) + 3) := by
        have hfin_l :=
          criticalOrdinates_inter_Icc_finite (γ - (m + n : ℕ) - 1) (γ - (m + n : ℕ))
        have hIcc_eq : Set.Icc (γ - (m + n : ℕ) - 1) (γ - (m + n : ℕ)) =
            Set.Icc (γ - (m + n : ℕ) - 1) ((γ - (m + n : ℕ) - 1) + 1) := by
          congr 1; ring
        have hnc : I_l.card = (criticalOrdinates ∩
            Set.Icc (γ - (m + n : ℕ) - 1) ((γ - (m + n : ℕ) - 1) + 1)).ncard := by
          rw [← hIcc_eq, Set.ncard_eq_toFinset_card _ hfin_l]
        rw [hnc]
        have h1 := hA (γ - (m + n : ℕ) - 1)
        have habs : |γ - ((m + n : ℕ) : ℝ) - 1| + 2 ≤ γ + ((m + n : ℕ) : ℝ) + 3 := by
          have htri : |γ - ((m + n : ℕ) : ℝ) - 1| ≤ γ + ((m + n : ℕ) : ℝ) + 1 := by
            rw [abs_le]
            constructor <;> linarith
          linarith
        have hlog_le : Real.log (|γ - ((m + n : ℕ) : ℝ) - 1| + 2) ≤
            Real.log (γ + ((m + n : ℕ) : ℝ) + 3) :=
          Real.log_le_log (by positivity) habs
        exact le_trans h1 (mul_le_mul_of_nonneg_left hlog_le (le_of_lt hApos))
      have hcard_Gn : (Gn.card : ℝ) ≤ 2 * A * Real.log (γ + ((m + n : ℕ) : ℝ) + 3) := by
        have hle1 : Gn.card ≤ (I_r ∪ I_l).card := Finset.card_le_card hGn_sub
        have hle2 : (I_r ∪ I_l).card ≤ I_r.card + I_l.card := Finset.card_union_le I_r I_l
        have hle3 : (Gn.card : ℝ) ≤ (I_r.card : ℝ) + (I_l.card : ℝ) := by
          exact_mod_cast le_trans hle1 hle2
        linarith
      have hlog_prod : Real.log (γ + ((m + n : ℕ) : ℝ) + 3) ≤
          Real.log (γ + 3) + Real.log ((m + n + 1 : ℕ) : ℝ) := by
        have hprod : γ + ((m + n : ℕ) : ℝ) + 3 ≤ (γ + 3) * ((m + n + 1 : ℕ) : ℝ) := by
          push_cast
          nlinarith
        rw [← Real.log_mul (by linarith) (by positivity)]
        exact Real.log_le_log (by positivity) hprod
      calc
        (∑ t ∈ Gn, f t) ≤ ∑ _t ∈ Gn, (5 / ((m + n : ℕ) : ℝ) ^ 2) :=
          Finset.sum_le_sum hft_le
        _ = (Gn.card : ℝ) * (5 / ((m + n : ℕ) : ℝ) ^ 2) := by simp
        _ ≤ (2 * A * Real.log (γ + ((m + n : ℕ) : ℝ) + 3)) * (5 / ((m + n : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_Gn (by positivity)
        _ = 10 * A * (Real.log (γ + ((m + n : ℕ) : ℝ) + 3) / ((m + n : ℕ) : ℝ) ^ 2) := by ring
        _ ≤ 10 * A * ((Real.log (γ + 3) + Real.log ((m + n + 1 : ℕ) : ℝ)) /
              ((m + n : ℕ) : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right hlog_prod (sq_nonneg _)
        _ = 10 * A * (Real.log (γ + 3) * (1 / ((m + n : ℕ) : ℝ) ^ 2) +
              Real.log ((m + n + 1 : ℕ) : ℝ) / ((m + n : ℕ) : ℝ) ^ 2) := by ring
    have hinv_sum := partial_sum_inv_sq_shift_le m hm K
    have hlog_sum := partial_sum_log_div_sq_shift_le m hm K
    have hlog_nn : 0 ≤ Real.log (γ + 3) := Real.log_nonneg (by linarith)
    calc
      (∑ t ∈ G, f t) ≤ ∑ n ∈ Finset.range K,
          10 * A * (Real.log (γ + 3) * (1 / ((m + n : ℕ) : ℝ) ^ 2) +
            Real.log ((m + n + 1 : ℕ) : ℝ) / ((m + n : ℕ) : ℝ) ^ 2) :=
        le_trans hG_sum (Finset.sum_le_sum (fun n _ => hshell_bound n))
      _ = 10 * A * (Real.log (γ + 3) * (∑ n ∈ Finset.range K, (1 : ℝ) / ((m + n : ℕ) : ℝ) ^ 2) +
            ∑ n ∈ Finset.range K, Real.log ((m + n + 1 : ℕ) : ℝ) / ((m + n : ℕ) : ℝ) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 10 * A * (Real.log (γ + 3) * (2 / Real.sqrt (m : ℝ)) + 6 / Real.sqrt (m : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hinv_sum hlog_nn
        linarith
      _ = 20 * A * (Real.log (γ + 3) + 3) / Real.sqrt (m : ℝ) := by ring
  -- Now bound EVERY finite partial sum over the full subtype
  let B : ℝ := (∑ t ∈ Floc, f t) + 20 * A * (Real.log (γ + 3) + 3) / Real.sqrt (m : ℝ)
  have hall_fin : ∀ S : Finset {t : ℝ // t ∈ criticalOrdinates ∧ t ≠ γ ∧ t ≠ γ'},
      (∑ t ∈ S, f t.1) ≤ B := by
    intro S
    let Sim : Finset ℝ := S.image Subtype.val
    have hSim_eq : (∑ t ∈ S, f t.1) = ∑ t ∈ Sim, f t := by
      rw [Finset.sum_image (fun x _ y _ h => Subtype.ext h)]
    rw [hSim_eq]
    let Sloc := Sim.filter (fun t => |t - γ| ≤ (m : ℝ))
    let Sfar := Sim.filter (fun t => ¬ |t - γ| ≤ (m : ℝ))
    have hsplit : (∑ t ∈ Sim, f t) = (∑ t ∈ Sloc, f t) + (∑ t ∈ Sfar, f t) :=
      (Finset.sum_filter_add_sum_filter_not Sim (fun t => |t - γ| ≤ (m : ℝ)) f).symm
    rw [hsplit]
    have hloc_sub : Sloc ⊆ Floc := by
      intro t ht
      rw [Finset.mem_filter] at ht
      rcases ht with ⟨htSim, hle⟩
      rcases Finset.mem_image.mp htSim with ⟨⟨t', htcrit, hne1, hne2⟩, _, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨?_, hne1, hne2⟩
      rw [Set.Finite.mem_toFinset]
      exact ⟨htcrit, ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩⟩
    have hloc_le : (∑ t ∈ Sloc, f t) ≤ ∑ t ∈ Floc, f t :=
      Finset.sum_le_sum_of_subset_of_nonneg hloc_sub (fun t _ _ => hf_nn t)
    have hfar_ok : ∀ t ∈ Sfar, t ∈ criticalOrdinates ∧ (m : ℝ) < |t - γ| := by
      intro t ht
      rw [Finset.mem_filter] at ht
      rcases ht with ⟨htSim, hnotle⟩
      rcases Finset.mem_image.mp htSim with ⟨⟨t', htcrit, _, _⟩, _, rfl⟩
      exact ⟨htcrit, lt_of_not_ge hnotle⟩
    have hfar_le := hfar_fin Sfar hfar_ok
    dsimp only [B]
    linarith
  have hsummable : Summable (fun t : {t : ℝ // t ∈ criticalOrdinates ∧ t ≠ γ ∧ t ≠ γ'} => f t.1) :=
    summable_of_sum_le (fun t => hf_nn t.1) hall_fin
  refine ⟨hsummable, ?_⟩
  unfold lehmerSum
  exact Real.tsum_le_of_sum_le (fun t => hf_nn t.1) hall_fin

private lemma lehmerSum_ge_inv_four_sq {γ γ' : ℝ} (hγ : 0 < γ) (hγγ' : γ < γ')
    (hγmem : γ ∈ criticalOrdinates)
    (hsum : Summable (fun t : {t : ℝ // t ∈ criticalOrdinates ∧ t ≠ γ ∧ t ≠ γ'} =>
      1 / ((t : ℝ) - γ) ^ 2 + 1 / ((t : ℝ) - γ') ^ 2)) :
    1 / (4 * γ ^ 2) ≤ lehmerSum γ γ' := by
  let t₀ : {t : ℝ // t ∈ criticalOrdinates ∧ t ≠ γ ∧ t ≠ γ'} :=
    ⟨-γ, neg_mem_criticalOrdinates.mpr hγmem, by linarith, by linarith⟩
  have hle : (1 / ((t₀ : ℝ) - γ) ^ 2 + 1 / ((t₀ : ℝ) - γ') ^ 2) ≤ lehmerSum γ γ' := by
    unfold lehmerSum
    exact hsum.le_tsum t₀ (fun t _ => by positivity)
  have hterm : 1 / (4 * γ ^ 2) ≤ 1 / ((t₀ : ℝ) - γ) ^ 2 + 1 / ((t₀ : ℝ) - γ') ^ 2 := by
    have h1 : ((t₀ : ℝ) - γ) ^ 2 = 4 * γ ^ 2 := by
      dsimp only [t₀]; ring
    rw [h1]
    have hnn : (0 : ℝ) ≤ 1 / ((t₀ : ℝ) - γ') ^ 2 := by positivity
    linarith
  exact le_trans hterm hle

/-- Step 1 (Classical Backlund 1918 / Titchmarsh Theorem 9.2 unit-interval zero-count bound):
every unit interval `[u, u + 1]` on the critical line contains at most `A * log(|u| + 2)` zeros
of the Riemann zeta function. -/
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ u : ℝ,
    ((criticalOrdinates ∩ Set.Icc u (u + 1)).ncard : ℝ) ≤ A * Real.log (|u| + 2)

/-- Step 2 (Open local finite-window Lehmer pair frontier, with zero `tsum` and zero infinite
series): for every `A > 0`, there exists `C > 5 / 4` such that arbitrarily large positive
consecutive critical ordinates `(γ, γ')` satisfy the Lehmer inequality against every finite
subset `F` of critical ordinates inside the explicit local window around `γ` with margin `+ 1 / γ^3`. -/
def H2 : Prop :=
  ∀ A : ℝ, 0 < A →
    ∃ C : ℝ, 5 / 4 < C ∧
      ∀ T : ℝ, ∃ γ γ' : ℝ,
        T < γ ∧ AreConsecutive γ γ' ∧
        ∀ F : Finset ℝ,
          (∀ t ∈ F, t ∈ criticalOrdinates ∧ t ≠ γ ∧ t ≠ γ' ∧
            |t - γ| ≤
              max (2 * (γ' - γ)) (max 1 ((20 * A * (Real.log (γ + 3) + 3) * γ ^ 3) ^ 2)) + 1) →
          C * ((∑ t ∈ F, (1 / (t - γ) ^ 2 + 1 / (t - γ') ^ 2)) + 1 / γ ^ 3) ≤
            1 / (γ - γ') ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_wp_are_there_infinitely_many_lehmer_pairs_c2.main := by
  classical
  intro hH1 hH2
  obtain ⟨A, hApos, hA⟩ := hH1
  obtain ⟨C, hC, hPairs⟩ := hH2 A hApos
  refine ⟨C, hC, ?_⟩
  rw [infinite_lehmerPairs_iff_pos_unbounded C]
  intro T
  obtain ⟨γ, γ', hγgt, hcons, hlocal⟩ := hPairs (max T 2)
  have hγT : T < γ := lt_of_le_of_lt (le_max_left T 2) hγgt
  have hγ2 : 2 < γ := lt_of_le_of_lt (le_max_right T 2) hγgt
  have hγγ' : γ < γ' := hcons.2.2.1
  let Rbase : ℝ := max (2 * (γ' - γ)) (max 1 ((20 * A * (Real.log (γ + 3) + 3) * γ ^ 3) ^ 2))
  let m : ℕ := Nat.ceil Rbase
  have hRbase_ge1 : 1 ≤ Rbase := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm_ge1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ (m : ℝ) := le_trans hRbase_ge1 (Nat.le_ceil Rbase)
    exact_mod_cast this
  have hm2 : 2 * (γ' - γ) ≤ (m : ℝ) :=
    le_trans (le_max_left _ _) (Nat.le_ceil Rbase)
  have hm_lt : (m : ℝ) ≤ Rbase + 1 := by
    have hnn : 0 ≤ Rbase := by linarith
    exact le_of_lt (Nat.ceil_lt_add_one hnn)
  have hdecomp := summable_and_farTail_le hApos hA hγ2 hγγ' hm_ge1 hm2
  let Floc : Finset ℝ :=
    (criticalOrdinates_inter_Icc_finite (γ - m) (γ + m)).toFinset.filter
      (fun t => t ≠ γ ∧ t ≠ γ')
  have hFloc_ok : ∀ t ∈ Floc, t ∈ criticalOrdinates ∧ t ≠ γ ∧ t ≠ γ' ∧ |t - γ| ≤ Rbase + 1 := by
    intro t ht
    rw [Finset.mem_filter] at ht
    rcases ht with ⟨htIcc, hne1, hne2⟩
    rw [Set.Finite.mem_toFinset] at htIcc
    refine ⟨htIcc.1, hne1, hne2, ?_⟩
    have habs : |t - γ| ≤ (m : ℝ) := abs_le.mpr ⟨by linarith [htIcc.2.1], by linarith [htIcc.2.2]⟩
    linarith
  have htail_le : 20 * A * (Real.log (γ + 3) + 3) / Real.sqrt (m : ℝ) ≤ 1 / γ ^ 3 := by
    have hlog_nn : 0 ≤ Real.log (γ + 3) := Real.log_nonneg (by linarith)
    have hval_nn : 0 ≤ 20 * A * (Real.log (γ + 3) + 3) * γ ^ 3 := by positivity
    have hsq_le : (20 * A * (Real.log (γ + 3) + 3) * γ ^ 3) ^ 2 ≤ (m : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_ceil Rbase)
    have hsqrt_ge : 20 * A * (Real.log (γ + 3) + 3) * γ ^ 3 ≤ Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_sq hval_nn]
      exact Real.sqrt_le_sqrt hsq_le
    have hγ3_pos : 0 < γ ^ 3 := by positivity
    have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm_ge1))
    rw [div_le_div_iff₀ hsm_pos hγ3_pos]
    linarith
  have hsum_le : lehmerSum γ γ' ≤
      (∑ t ∈ Floc, (1 / (t - γ) ^ 2 + 1 / (t - γ') ^ 2)) + 1 / γ ^ 3 := by
    linarith [hdecomp.2, htail_le]
  have hCpos : 0 < C := by linarith
  refine ⟨γ, γ', hγT, hcons, ?_⟩
  calc
    C * lehmerSum γ γ'
      ≤ C * ((∑ t ∈ Floc, (1 / (t - γ) ^ 2 + 1 / (t - γ') ^ 2)) + 1 / γ ^ 3) :=
        mul_le_mul_of_nonneg_left hsum_le (le_of_lt hCpos)
    _ ≤ 1 / (γ - γ') ^ 2 := hlocal Floc hFloc_ok

/-- Converse verification: assuming the classical unit-interval zero-count bound `H1`, the
original Lehmer pair conjecture implies `H2`, certifying exact conditional equivalence
`H1 → (main ↔ H2)` with zero strengthening on the open frontier. -/
private theorem main_implies_H2 :
    H1 → type_of% @OMA.S_wp_are_there_infinitely_many_lehmer_pairs_c2.main → H2 := by
  classical
  intro hH1 hmain A _
  obtain ⟨A₀, hA₀pos, hA₀⟩ := hH1
  obtain ⟨C₀, hC₀, hinf⟩ := hmain
  let C : ℝ := (5 / 4 + C₀) / 2
  have hC_gt : 5 / 4 < C := by dsimp only [C]; linarith
  have hC_lt : C < C₀ := by dsimp only [C]; linarith
  have hCpos : 0 < C := by linarith
  have hgap : 0 < C₀ - C := by linarith
  refine ⟨C, hC_gt, ?_⟩
  intro T
  rw [infinite_lehmerPairs_iff_pos_unbounded C₀] at hinf
  let T' : ℝ := max (max T 2) (4 * C / (C₀ - C) + 1)
  obtain ⟨γ, γ', hγgt, hcons, hleh⟩ := hinf T'
  have hγT : T < γ := lt_of_le_of_lt (le_trans (le_max_left T 2) (le_max_left _ _)) hγgt
  have hγ2 : 2 < γ := lt_of_le_of_lt (le_trans (le_max_right T 2) (le_max_left _ _)) hγgt
  have hγbig : 4 * C / (C₀ - C) < γ := by
    have h1 : 4 * C / (C₀ - C) + 1 ≤ T' := le_max_right _ _
    linarith
  have hγγ' : γ < γ' := hcons.2.2.1
  let m₀ : ℕ := Nat.ceil (max 1 (2 * (γ' - γ)))
  have hm₀_ge1 : 1 ≤ m₀ := by
    have : (1 : ℝ) ≤ (m₀ : ℝ) := le_trans (le_max_left _ _) (Nat.le_ceil _)
    exact_mod_cast this
  have hm₀2 : 2 * (γ' - γ) ≤ (m₀ : ℝ) :=
    le_trans (le_max_right _ _) (Nat.le_ceil _)
  have hsummable := (summable_and_farTail_le hA₀pos hA₀ hγ2 hγγ' hm₀_ge1 hm₀2).1
  have hlb := lehmerSum_ge_inv_four_sq (by linarith) hγγ' hcons.1 hsummable
  refine ⟨γ, γ', hγT, hcons, ?_⟩
  intro F hF
  have hF_le : (∑ t ∈ F, (1 / (t - γ) ^ 2 + 1 / (t - γ') ^ 2)) ≤ lehmerSum γ γ' := by
    let S : Finset {t : ℝ // t ∈ criticalOrdinates ∧ t ≠ γ ∧ t ≠ γ'} :=
      F.attach.image (fun t =>
        ⟨t.1, (hF t.1 t.2).1, (hF t.1 t.2).2.1, (hF t.1 t.2).2.2.1⟩)
    have hSeq : (∑ t ∈ F, (1 / (t - γ) ^ 2 + 1 / (t - γ') ^ 2)) =
        ∑ t ∈ S, (1 / ((t : ℝ) - γ) ^ 2 + 1 / ((t : ℝ) - γ') ^ 2) := by
      rw [Finset.sum_image]
      · exact (Finset.sum_attach F (fun t => 1 / (t - γ) ^ 2 + 1 / (t - γ') ^ 2)).symm
      · intro a _ b _ hab
        exact Subtype.ext
          (congrArg (fun x : {t : ℝ // t ∈ criticalOrdinates ∧ t ≠ γ ∧ t ≠ γ'} => x.1) hab)
    rw [hSeq]
    unfold lehmerSum
    exact hsummable.sum_le_tsum S (fun t _ => by positivity)
  have hmargin : C * (1 / γ ^ 3) ≤ (C₀ - C) * (1 / (4 * γ ^ 2)) := by
    have hγpos : 0 < γ := by linarith
    have h1 : 4 * C < (C₀ - C) * γ := by
      have h1' : 4 * C < γ * (C₀ - C) := by rwa [div_lt_iff₀ hgap] at hγbig
      linarith
    have h2 : 4 * C * γ ^ 2 ≤ (C₀ - C) * γ ^ 3 := by nlinarith
    have hden1 : 0 < γ ^ 3 := by positivity
    have hden2 : 0 < 4 * γ ^ 2 := by positivity
    have hlhs : C * (1 / γ ^ 3) = C / γ ^ 3 := by ring
    have hrhs : (C₀ - C) * (1 / (4 * γ ^ 2)) = (C₀ - C) / (4 * γ ^ 2) := by ring
    rw [hlhs, hrhs, div_le_div_iff₀ hden1 hden2]
    linarith
  have hmargin' : C * (1 / γ ^ 3) ≤ (C₀ - C) * lehmerSum γ γ' :=
    le_trans hmargin (mul_le_mul_of_nonneg_left hlb (le_of_lt hgap))
  have hmain_bound : C * ((∑ t ∈ F, (1 / (t - γ) ^ 2 + 1 / (t - γ') ^ 2)) + 1 / γ ^ 3) ≤
      C₀ * lehmerSum γ γ' := by
    have hmul : C * (∑ t ∈ F, (1 / (t - γ) ^ 2 + 1 / (t - γ') ^ 2)) ≤ C * lehmerSum γ γ' :=
      mul_le_mul_of_nonneg_left hF_le (le_of_lt hCpos)
    linarith
  exact le_trans hmain_bound hleh

end OMA.R_wp_are_there_infinitely_many_lehmer_pairs_c2_R1
