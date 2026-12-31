import OMAStatements.S_generalized_pythagorean_partition_regularity_conjecture

-- Reduction generalized-pythagorean-partition-regularity-conjecture.R1 of Generalized Pythagorean Partition Regularity for Multiplicative Actions
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_generalized_pythagorean_partition_regularity_conjecture_R1

open OMA.S_generalized_pythagorean_partition_regularity_conjecture

/-- Distinct positive integer solutions to a x^2 + b y^2 = c z^2. -/
private def IsSol (a b c x y z : ℕ+) : Prop :=
  (x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧
    (a : ℕ) * (x : ℕ) ^ 2 + (b : ℕ) * (y : ℕ) ^ 2 = (c : ℕ) * (z : ℕ) ^ 2

/-- Multiplicative dilation invariance of distinct solutions. -/
private lemma isSol_mul (d : ℕ+) {a b c x y z : ℕ+} (h : IsSol a b c x y z) :
    IsSol a b c (d * x) (d * y) (d * z) := by
  rcases h with ⟨⟨hxy, hxz, hyz⟩, heq⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro h'
    apply hxy
    exact mul_left_cancel h'
  · intro h'
    apply hxz
    exact mul_left_cancel h'
  · intro h'
    apply hyz
    exact mul_left_cancel h'
  · simp only [PNat.mul_coe]
    calc
      (a : ℕ) * ((d : ℕ) * (x : ℕ)) ^ 2 + (b : ℕ) * ((d : ℕ) * (y : ℕ)) ^ 2
          = (d : ℕ) ^ 2 * ((a : ℕ) * (x : ℕ) ^ 2 + (b : ℕ) * (y : ℕ) ^ 2) := by ring
      _ = (d : ℕ) ^ 2 * ((c : ℕ) * (z : ℕ) ^ 2) := by rw [heq]
      _ = (c : ℕ) * ((d : ℕ) * (z : ℕ)) ^ 2 := by ring

/-- Symmetry swapping the first two coefficients and variables. -/
private lemma isSol_swap {a b c x y z : ℕ+} (h : IsSol a b c x y z) :
    IsSol b a c y x z := by
  rcases h with ⟨⟨hxy, hxz, hyz⟩, heq⟩
  refine ⟨⟨hxy.symm, hyz, hxz⟩, ?_⟩
  linarith

/-- Multiplying all coefficients by a positive factor preserves solutions. -/
private lemma isSol_of_mul_coeff (d : ℕ+) {a b c x y z : ℕ+} (h : IsSol a b c x y z) :
    IsSol (d * a) (d * b) (d * c) x y z := by
  rcases h with ⟨hdist, heq⟩
  refine ⟨hdist, ?_⟩
  simp only [PNat.mul_coe]
  calc
    (d : ℕ) * (a : ℕ) * (x : ℕ) ^ 2 + (d : ℕ) * (b : ℕ) * (y : ℕ) ^ 2
        = (d : ℕ) * ((a : ℕ) * (x : ℕ) ^ 2 + (b : ℕ) * (y : ℕ) ^ 2) := by ring
    _ = (d : ℕ) * ((c : ℕ) * (z : ℕ) ^ 2) := by rw [heq]
    _ = (d : ℕ) * (c : ℕ) * (z : ℕ) ^ 2 := by ring

/-- In the Pythagorean-type equation a x^2 + b y^2 = a z^2, x < z holds automatically. -/
private lemma pythagorean_lt_of_eq {a b x y z : ℕ+}
    (heq : (a : ℕ) * (x : ℕ) ^ 2 + (b : ℕ) * (y : ℕ) ^ 2 = (a : ℕ) * (z : ℕ) ^ 2) :
    x < z := by
  change (x : ℕ) < (z : ℕ)
  have ha : 0 < (a : ℕ) := a.pos
  have hb : 0 < (b : ℕ) := b.pos
  have hy : 0 < (y : ℕ) := y.pos
  have hby : 0 < (b : ℕ) * (y : ℕ) ^ 2 := by positivity
  have hlt : (a : ℕ) * (x : ℕ) ^ 2 < (a : ℕ) * (z : ℕ) ^ 2 := by linarith
  have hsq : (x : ℕ) ^ 2 < (z : ℕ) ^ 2 := lt_of_mul_lt_mul_left hlt (Nat.zero_le _)
  nlinarith

/-- In the balanced Rado equation a x^2 + b y^2 = (a + b) z^2, x ≠ y implies z lies strictly
between x and y, and hence x, y, z are pairwise distinct. -/
private lemma balanced_between_of_ne {a b x y z : ℕ+} (hxy : x ≠ y)
    (heq : (a : ℕ) * (x : ℕ) ^ 2 + (b : ℕ) * (y : ℕ) ^ 2 = ((a : ℕ) + (b : ℕ)) * (z : ℕ) ^ 2) :
    (x < z ∧ z < y) ∨ (y < z ∧ z < x) := by
  have ha : 0 < (a : ℕ) := a.pos
  have hb : 0 < (b : ℕ) := b.pos
  have hxy' : (x : ℕ) ≠ (y : ℕ) := fun h => hxy (Subtype.ext h)
  rcases lt_or_gt_of_ne hxy' with hlt | hgt
  · left
    have hsq : (x : ℕ) ^ 2 < (y : ℕ) ^ 2 := by nlinarith
    have hxz : (x : ℕ) ^ 2 < (z : ℕ) ^ 2 := by nlinarith
    have hzy : (z : ℕ) ^ 2 < (y : ℕ) ^ 2 := by nlinarith
    exact ⟨by change (x : ℕ) < (z : ℕ); nlinarith, by change (z : ℕ) < (y : ℕ); nlinarith⟩
  · right
    have hsq : (y : ℕ) ^ 2 < (x : ℕ) ^ 2 := by nlinarith
    have hyz : (y : ℕ) ^ 2 < (z : ℕ) ^ 2 := by nlinarith
    have hzx : (z : ℕ) ^ 2 < (x : ℕ) ^ 2 := by nlinarith
    exact ⟨by change (y : ℕ) < (z : ℕ); nlinarith, by change (z : ℕ) < (x : ℕ); nlinarith⟩

private lemma balanced_distinct_of_ne {a b x y z : ℕ+} (hxy : x ≠ y)
    (heq : (a : ℕ) * (x : ℕ) ^ 2 + (b : ℕ) * (y : ℕ) ^ 2 = ((a : ℕ) + (b : ℕ)) * (z : ℕ) ^ 2) :
    x ≠ z ∧ y ≠ z := by
  rcases balanced_between_of_ne hxy heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨ne_of_lt h1, ne_of_gt h2⟩
  · exact ⟨ne_of_gt h2, ne_of_lt h1⟩

/-- Unconditional explicit infinite family of distinct solutions to a x^2 + b y^2 = a z^2. -/
private theorem exists_pythagorean_sol_ge (a b m : ℕ+) :
    ∃ x y z : ℕ+, m ≤ x ∧ m ≤ y ∧ m ≤ z ∧ IsSol a b a x y z := by
  let t : ℕ := (b : ℕ) + 2
  have ha : 1 ≤ (a : ℕ) := a.pos
  have hb : 1 ≤ (b : ℕ) := b.pos
  have hble : (b : ℕ) ≤ (a : ℕ) * t ^ 2 := by
    dsimp [t]
    nlinarith
  have hx0_pos : 0 < (a : ℕ) * t ^ 2 - (b : ℕ) := by
    dsimp [t]
    have : (b : ℕ) < (a : ℕ) * ((b : ℕ) + 2) ^ 2 := by nlinarith
    omega
  have hy0_pos : 0 < 2 * (a : ℕ) * t := by positivity
  have hz0_pos : 0 < (a : ℕ) * t ^ 2 + (b : ℕ) := by positivity
  let x0 : ℕ+ := ⟨(a : ℕ) * t ^ 2 - (b : ℕ), hx0_pos⟩
  let y0 : ℕ+ := ⟨2 * (a : ℕ) * t, hy0_pos⟩
  let z0 : ℕ+ := ⟨(a : ℕ) * t ^ 2 + (b : ℕ), hz0_pos⟩
  have hyx : (y0 : ℕ) < (x0 : ℕ) := by
    change 2 * (a : ℕ) * t < (a : ℕ) * t ^ 2 - (b : ℕ)
    have h1 : (b : ℕ) ^ 2 ≤ (a : ℕ) * (b : ℕ) ^ 2 := Nat.le_mul_of_pos_left _ a.pos
    have h2 : (b : ℕ) ≤ (a : ℕ) * (b : ℕ) := Nat.le_mul_of_pos_left _ a.pos
    have : 2 * (a : ℕ) * t + (b : ℕ) < (a : ℕ) * t ^ 2 := by
      dsimp [t]
      nlinarith
    omega
  have hxz : (x0 : ℕ) < (z0 : ℕ) := by
    change (a : ℕ) * t ^ 2 - (b : ℕ) < (a : ℕ) * t ^ 2 + (b : ℕ)
    omega
  have heq : (a : ℕ) * (x0 : ℕ) ^ 2 + (b : ℕ) * (y0 : ℕ) ^ 2 = (a : ℕ) * (z0 : ℕ) ^ 2 := by
    change (a : ℕ) * ((a : ℕ) * t ^ 2 - (b : ℕ)) ^ 2 + (b : ℕ) * (2 * (a : ℕ) * t) ^ 2 =
      (a : ℕ) * ((a : ℕ) * t ^ 2 + (b : ℕ)) ^ 2
    zify [hble]
    ring
  have hsol0 : IsSol a b a x0 y0 z0 :=
    ⟨⟨fun h => ne_of_gt hyx (congrArg Subtype.val h),
      fun h => ne_of_lt hxz (congrArg Subtype.val h),
      fun h => ne_of_lt (lt_trans hyx hxz) (congrArg Subtype.val h)⟩, heq⟩
  refine ⟨m * x0, m * y0, m * z0, ?_, ?_, ?_, isSol_mul m hsol0⟩
  · change (m : ℕ) ≤ (m : ℕ) * (x0 : ℕ)
    exact Nat.le_mul_of_pos_right _ x0.pos
  · change (m : ℕ) ≤ (m : ℕ) * (y0 : ℕ)
    exact Nat.le_mul_of_pos_right _ y0.pos
  · change (m : ℕ) ≤ (m : ℕ) * (z0 : ℕ)
    exact Nat.le_mul_of_pos_right _ z0.pos

/-- Unconditional explicit infinite family of distinct solutions to a x^2 + b y^2 = (a + b) z^2. -/
private theorem exists_balanced_sol_ge (a b m : ℕ+) :
    ∃ x y z : ℕ+, m ≤ x ∧ m ≤ y ∧ m ≤ z ∧ IsSol a b (a + b) x y z := by
  let t : ℕ := 3 * (a : ℕ)
  have ha : 1 ≤ (a : ℕ) := a.pos
  have hb : 1 ≤ (b : ℕ) := b.pos
  have hsub1 : 2 * (a : ℕ) * t + (a : ℕ) < (b : ℕ) * t ^ 2 := by
    dsimp [t]
    nlinarith
  have hsub2 : (a : ℕ) < (b : ℕ) * t ^ 2 + 2 * (b : ℕ) * t := by
    dsimp [t]
    nlinarith
  have hle1 : 2 * (a : ℕ) * t + (a : ℕ) ≤ (b : ℕ) * t ^ 2 := le_of_lt hsub1
  have hle2 : (a : ℕ) ≤ (b : ℕ) * t ^ 2 + 2 * (b : ℕ) * t := le_of_lt hsub2
  have hx0_pos : 0 < (b : ℕ) * t ^ 2 + 2 * (b : ℕ) * t - (a : ℕ) := by omega
  have hy0_pos : 0 < (b : ℕ) * t ^ 2 - (2 * (a : ℕ) * t + (a : ℕ)) := by omega
  have hz0_pos : 0 < (b : ℕ) * t ^ 2 + (a : ℕ) := by positivity
  let x0 : ℕ+ := ⟨(b : ℕ) * t ^ 2 + 2 * (b : ℕ) * t - (a : ℕ), hx0_pos⟩
  let y0 : ℕ+ := ⟨(b : ℕ) * t ^ 2 - (2 * (a : ℕ) * t + (a : ℕ)), hy0_pos⟩
  let z0 : ℕ+ := ⟨(b : ℕ) * t ^ 2 + (a : ℕ), hz0_pos⟩
  have hyz : (y0 : ℕ) < (z0 : ℕ) := by
    change (b : ℕ) * t ^ 2 - (2 * (a : ℕ) * t + (a : ℕ)) < (b : ℕ) * t ^ 2 + (a : ℕ)
    omega
  have hzx : (z0 : ℕ) < (x0 : ℕ) := by
    change (b : ℕ) * t ^ 2 + (a : ℕ) < (b : ℕ) * t ^ 2 + 2 * (b : ℕ) * t - (a : ℕ)
    have : 2 * (a : ℕ) < 2 * (b : ℕ) * t := by
      dsimp [t]
      nlinarith
    omega
  have heq : (a : ℕ) * (x0 : ℕ) ^ 2 + (b : ℕ) * (y0 : ℕ) ^ 2 =
      ((a + b : ℕ+) : ℕ) * (z0 : ℕ) ^ 2 := by
    change (a : ℕ) * ((b : ℕ) * t ^ 2 + 2 * (b : ℕ) * t - (a : ℕ)) ^ 2 +
      (b : ℕ) * ((b : ℕ) * t ^ 2 - (2 * (a : ℕ) * t + (a : ℕ))) ^ 2 =
      ((a : ℕ) + (b : ℕ)) * ((b : ℕ) * t ^ 2 + (a : ℕ)) ^ 2
    zify [hle1, hle2]
    ring
  have hsol0 : IsSol a b (a + b) x0 y0 z0 :=
    ⟨⟨fun h => ne_of_gt (lt_trans hyz hzx) (congrArg Subtype.val h),
      fun h => ne_of_gt hzx (congrArg Subtype.val h),
      fun h => ne_of_lt hyz (congrArg Subtype.val h)⟩, heq⟩
  refine ⟨m * x0, m * y0, m * z0, ?_, ?_, ?_, isSol_mul m hsol0⟩
  · change (m : ℕ) ≤ (m : ℕ) * (x0 : ℕ)
    exact Nat.le_mul_of_pos_right _ x0.pos
  · change (m : ℕ) ≤ (m : ℕ) * (y0 : ℕ)
    exact Nat.le_mul_of_pos_right _ y0.pos
  · change (m : ℕ) ≤ (m : ℕ) * (z0 : ℕ)
    exact Nat.le_mul_of_pos_right _ z0.pos

/-- Unconditional existence of arbitrarily large distinct solutions for every Rado triple
(discharges k = 1 completely). -/
private theorem exists_distinct_sol_of_isRadoTriple (a b c m : ℕ+) (h : IsRadoTriple a b c) :
    ∃ x y z : ℕ+, m ≤ x ∧ m ≤ y ∧ m ≤ z ∧ IsSol a b c x y z := by
  rcases h with rfl | rfl | rfl
  · exact exists_pythagorean_sol_ge a b m
  · rcases exists_pythagorean_sol_ge b a m with ⟨x, y, z, hx, hy, hz, hsol⟩
    exact ⟨y, x, z, hy, hx, hz, isSol_swap hsol⟩
  · exact exists_balanced_sol_ge a b m

/-- Unconditional Tychonoff compactness equivalence: infinite-coloring partition regularity
over N+ is equivalent to a uniform finite Ramsey threshold N. -/
private theorem partitionRegular_iff_finite_threshold (a b c : ℕ+) (k : ℕ) :
    (∀ χ : ℕ+ → Fin k, ∃ x y z : ℕ+, IsSol a b c x y z ∧ χ x = χ y ∧ χ y = χ z) ↔
    (∃ N : ℕ+, ∀ χ : ℕ+ → Fin k,
      ∃ x y z : ℕ+, x ≤ N ∧ y ≤ N ∧ z ≤ N ∧ IsSol a b c x y z ∧ χ x = χ y ∧ χ y = χ z) := by
  constructor
  · intro hInf
    let _ : TopologicalSpace (Fin k) := ⊥
    have _ : DiscreteTopology (Fin k) := ⟨rfl⟩
    let SolT := {t : ℕ+ × ℕ+ × ℕ+ // IsSol a b c t.1 t.2.1 t.2.2}
    let U : SolT → Set (ℕ+ → Fin k) :=
      fun t => {χ | χ t.1.1 = χ t.1.2.1 ∧ χ t.1.2.1 = χ t.1.2.2}
    have hUopen : ∀ t : SolT, IsOpen (U t) := by
      intro t
      have h1 : IsOpen {χ : ℕ+ → Fin k | χ t.1.1 = χ t.1.2.1} := by
        have hcont : Continuous (fun χ : ℕ+ → Fin k => (χ t.1.1, χ t.1.2.1)) :=
          (continuous_apply t.1.1).prodMk (continuous_apply t.1.2.1)
        exact hcont.isOpen_preimage {p : Fin k × Fin k | p.1 = p.2} (isOpen_discrete _)
      have h2 : IsOpen {χ : ℕ+ → Fin k | χ t.1.2.1 = χ t.1.2.2} := by
        have hcont : Continuous (fun χ : ℕ+ → Fin k => (χ t.1.2.1, χ t.1.2.2)) :=
          (continuous_apply t.1.2.1).prodMk (continuous_apply t.1.2.2)
        exact hcont.isOpen_preimage {p : Fin k × Fin k | p.1 = p.2} (isOpen_discrete _)
      exact h1.inter h2
    have hUcov : (Set.univ : Set (ℕ+ → Fin k)) ⊆ ⋃ t : SolT, U t := by
      intro χ _
      rcases hInf χ with ⟨x, y, z, hsol, h1, h2⟩
      exact Set.mem_iUnion.mpr ⟨⟨(x, y, z), hsol⟩, ⟨h1, h2⟩⟩
    rcases isCompact_univ.elim_finite_subcover U hUopen hUcov with ⟨S, hScov⟩
    let N : ℕ+ := ⟨S.sup (fun t => max (t.1.1 : ℕ) (max (t.1.2.1 : ℕ) (t.1.2.2 : ℕ))) + 1,
      Nat.succ_pos _⟩
    refine ⟨N, fun χ => ?_⟩
    have hmem : χ ∈ ⋃ t ∈ S, U t := hScov (Set.mem_univ χ)
    rcases Set.mem_iUnion₂.mp hmem with ⟨t, htS, h1, h2⟩
    have hle : max (t.1.1 : ℕ) (max (t.1.2.1 : ℕ) (t.1.2.2 : ℕ)) ≤
        S.sup (fun s => max (s.1.1 : ℕ) (max (s.1.2.1 : ℕ) (s.1.2.2 : ℕ))) :=
      Finset.le_sup (f := fun s : SolT => max (s.1.1 : ℕ) (max (s.1.2.1 : ℕ) (s.1.2.2 : ℕ))) htS
    refine ⟨t.1.1, t.1.2.1, t.1.2.2, ?_, ?_, ?_, t.2, h1, h2⟩
    · change (t.1.1 : ℕ) ≤ S.sup _ + 1
      omega
    · change (t.1.2.1 : ℕ) ≤ S.sup _ + 1
      omega
    · change (t.1.2.2 : ℕ) ≤ S.sup _ + 1
      omega
  · rintro ⟨N, hFin⟩ χ
    rcases hFin χ with ⟨x, y, z, _, _, _, hsol, h1, h2⟩
    exact ⟨x, y, z, hsol, h1, h2⟩

/-- Unconditional Ergodic-to-Combinatorial Reduction (Conjecture 1 implies Conjecture 2):
combinatorial partition regularity of a x^2 + b y^2 = c z^2 on N+ implies positive-measure
recurrence for every multiplicative action on every probability space in any universe. -/
private theorem ergodic_of_partitionRegular
    {a b c : ℕ+}
    (hPR : ∀ k : ℕ+, ∀ χ : ℕ+ → Fin (k : ℕ),
      ∃ x y z : ℕ+, IsSol a b c x y z ∧ χ x = χ y ∧ χ y = χ z)
    {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsProbabilityMeasure μ] (T : ℕ+ → X → X)
    (hTmul : ∀ m n : ℕ+, T m ∘ T n = T (m * n))
    (A : Set X) (k : ℕ+)
    (hcov : Set.univ = ⋃ j ∈ Finset.Icc 1 k, T j ⁻¹' A) :
    ∃ x y z : ℕ+, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      0 < μ (T x ⁻¹' A ∩ T y ⁻¹' A ∩ T z ⁻¹' A) ∧
      (a : ℕ) * (x : ℕ) ^ 2 + (b : ℕ) * (y : ℕ) ^ 2 = (c : ℕ) * (z : ℕ) ^ 2 := by
  let SolT := {t : ℕ+ × ℕ+ × ℕ+ // IsSol a b c t.1 t.2.1 t.2.2}
  have hcover_sol :
      (Set.univ : Set X) ⊆
        ⋃ t : SolT, (T t.1.1 ⁻¹' A ∩ T t.1.2.1 ⁻¹' A ∩ T t.1.2.2 ⁻¹' A) := by
    intro ω _
    let lift : Fin (k : ℕ) → ℕ+ := fun c => ⟨c.val + 1, Nat.succ_pos _⟩
    have hstep : ∀ n : ℕ+, ∃ j : Fin (k : ℕ), T (lift j * n) ω ∈ A := by
      intro n
      have hmem : T n ω ∈ (Set.univ : Set X) := Set.mem_univ _
      rw [hcov] at hmem
      rcases Set.mem_iUnion₂.mp hmem with ⟨j, hjIcc, hjA⟩
      have hj1 : 1 ≤ (j : ℕ) := (Finset.mem_Icc.mp hjIcc).1
      have hjk : (j : ℕ) ≤ (k : ℕ) := (Finset.mem_Icc.mp hjIcc).2
      refine ⟨⟨(j : ℕ) - 1, by omega⟩, ?_⟩
      have hj_eq : lift ⟨(j : ℕ) - 1, by omega⟩ = j := by
        apply Subtype.ext
        change (j : ℕ) - 1 + 1 = (j : ℕ)
        omega
      rw [hj_eq]
      have hcomp := congr_fun (hTmul j n) ω
      simpa [Function.comp_apply, Set.mem_preimage] using (hcomp ▸ hjA)
    let χ : ℕ+ → Fin (k : ℕ) := fun n => Classical.choose (hstep n)
    have hχ : ∀ n : ℕ+, T (lift (χ n) * n) ω ∈ A :=
      fun n => Classical.choose_spec (hstep n)
    rcases hPR k χ with ⟨x, y, z, hsol, hxy_col, hyz_col⟩
    let j : ℕ+ := lift (χ x)
    have hxA : T (j * x) ω ∈ A := hχ x
    have hyA : T (j * y) ω ∈ A := by
      have : j = lift (χ y) := congrArg lift hxy_col
      rw [this]
      exact hχ y
    have hzA : T (j * z) ω ∈ A := by
      have : j = lift (χ z) := congrArg lift (hxy_col.trans hyz_col)
      rw [this]
      exact hχ z
    exact Set.mem_iUnion.mpr ⟨⟨(j * x, j * y, j * z), isSol_mul j hsol⟩, ⟨⟨hxA, hyA⟩, hzA⟩⟩
  by_contra hnone
  have hnull : ∀ t : SolT, μ (T t.1.1 ⁻¹' A ∩ T t.1.2.1 ⁻¹' A ∩ T t.1.2.2 ⁻¹' A) = 0 := by
    intro t
    by_contra hne
    exact hnone
      ⟨t.1.1, t.1.2.1, t.1.2.2, t.2.1.1, t.2.1.2.1, t.2.1.2.2, pos_iff_ne_zero.mpr hne, t.2.2⟩
  have hunion_zero :
      μ (⋃ t : SolT, (T t.1.1 ⁻¹' A ∩ T t.1.2.1 ⁻¹' A ∩ T t.1.2.2 ⁻¹' A)) = 0 :=
    MeasureTheory.measure_iUnion_null hnull
  have huniv_zero : μ (Set.univ : Set X) = 0 :=
    nonpos_iff_eq_zero.mp ((MeasureTheory.measure_mono hcover_sol).trans hunion_zero.le)
  rw [MeasureTheory.measure_univ] at huniv_zero
  exact one_ne_zero huniv_zero

/-- H1: Combinatorial partition regularity for coprime generalized Pythagorean equations
a x^2 + b y^2 = a z^2 under every finite coloring with k >= 2 colors (includes Erdős-Graham
Pythagorean triples x^2 + y^2 = z^2 at a = b = 1). -/
def H1 : Prop :=
  ∀ a b : ℕ+, Nat.Coprime (a : ℕ) (b : ℕ) →
    ∀ k : ℕ, 2 ≤ k →
      ∀ χ : ℕ+ → Fin k,
        ∃ x y z : ℕ+, x ≠ y ∧ y ≠ z ∧
          χ x = χ y ∧ χ y = χ z ∧
          (a : ℕ) * (x : ℕ) ^ 2 + (b : ℕ) * (y : ℕ) ^ 2 = (a : ℕ) * (z : ℕ) ^ 2

/-- H2: Combinatorial partition regularity for coprime balanced quadratic Rado equations
a x^2 + b y^2 = (a + b) z^2 (with a <= b) under every finite coloring with k >= 2 colors
(includes three-term arithmetic progressions of squares x^2 + y^2 = 2 z^2 at a = b = 1). -/
def H2 : Prop :=
  ∀ a b : ℕ+, Nat.Coprime (a : ℕ) (b : ℕ) → a ≤ b →
    ∀ k : ℕ, 2 ≤ k →
      ∀ χ : ℕ+ → Fin k,
        ∃ x y z : ℕ+, x ≠ y ∧
          χ x = χ y ∧ χ y = χ z ∧
          (a : ℕ) * (x : ℕ) ^ 2 + (b : ℕ) * (y : ℕ) ^ 2 =
            ((a : ℕ) + (b : ℕ)) * (z : ℕ) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_generalized_pythagorean_partition_regularity_conjecture.main := by
  intro h1 h2 a b c hRado X _ μ _ T hT A _ hkcov
  rcases hkcov with ⟨k0, hcov⟩
  refine ergodic_of_partitionRegular ?_ μ T hT.2.2.2 A k0 hcov
  intro k χ
  by_cases hk1 : (k : ℕ) = 1
  · rcases exists_distinct_sol_of_isRadoTriple a b c 1 hRado with ⟨x, y, z, _, _, _, hsol⟩
    have : Subsingleton (Fin (k : ℕ)) := by
      rw [hk1]
      infer_instance
    exact ⟨x, y, z, hsol, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · have hk2 : 2 ≤ (k : ℕ) := by
      have hkpos : 1 ≤ (k : ℕ) := k.pos
      omega
    let g : ℕ := Nat.gcd (a : ℕ) (b : ℕ)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (b : ℕ) a.pos
    have hga : g ∣ (a : ℕ) := Nat.gcd_dvd_left (a : ℕ) (b : ℕ)
    have hgb : g ∣ (b : ℕ) := Nat.gcd_dvd_right (a : ℕ) (b : ℕ)
    have ha'_pos : 0 < (a : ℕ) / g := Nat.div_pos (Nat.le_of_dvd a.pos hga) hg_pos
    have hb'_pos : 0 < (b : ℕ) / g := Nat.div_pos (Nat.le_of_dvd b.pos hgb) hg_pos
    let d : ℕ+ := ⟨g, hg_pos⟩
    let a' : ℕ+ := ⟨(a : ℕ) / g, ha'_pos⟩
    let b' : ℕ+ := ⟨(b : ℕ) / g, hb'_pos⟩
    have hda : d * a' = a := by
      apply Subtype.ext
      exact Nat.mul_div_cancel' hga
    have hdb : d * b' = b := by
      apply Subtype.ext
      exact Nat.mul_div_cancel' hgb
    have hcop : Nat.Coprime (a' : ℕ) (b' : ℕ) :=
      Nat.coprime_div_gcd_div_gcd hg_pos
    rcases hRado with rfl | rfl | rfl
    · rcases h1 a' b' hcop (k : ℕ) hk2 χ with ⟨x, y, z, hxy, hyz, hc1, hc2, heq⟩
      have hxz : x ≠ z := ne_of_lt (pythagorean_lt_of_eq heq)
      have hsol' : IsSol a' b' a' x y z := ⟨⟨hxy, hxz, hyz⟩, heq⟩
      have hsol : IsSol a b a x y z := by
        simpa [hda, hdb] using isSol_of_mul_coeff d hsol'
      exact ⟨x, y, z, hsol, hc1, hc2⟩
    · rcases h1 b' a' hcop.symm (k : ℕ) hk2 χ with ⟨x, y, z, hxy, hyz, hc1, hc2, heq⟩
      have hxz : x ≠ z := ne_of_lt (pythagorean_lt_of_eq heq)
      have hsol' : IsSol b' a' b' x y z := ⟨⟨hxy, hxz, hyz⟩, heq⟩
      have hsol : IsSol a b b y x z := by
        simpa [hda, hdb] using isSol_of_mul_coeff d (isSol_swap hsol')
      exact ⟨y, x, z, hsol, hc1.symm, hc1.trans hc2⟩
    · have hdab : d * (a' + b') = a + b := by
        apply Subtype.ext
        change g * ((a : ℕ) / g + (b : ℕ) / g) = (a : ℕ) + (b : ℕ)
        rw [mul_add, Nat.mul_div_cancel' hga, Nat.mul_div_cancel' hgb]
      rcases le_total a' b' with hle | hle
      · rcases h2 a' b' hcop hle (k : ℕ) hk2 χ with ⟨x, y, z, hxy, hc1, hc2, heq⟩
        rcases balanced_distinct_of_ne hxy heq with ⟨hxz, hyz⟩
        have hsol' : IsSol a' b' (a' + b') x y z := ⟨⟨hxy, hxz, hyz⟩, heq⟩
        have hsol : IsSol a b (a + b) x y z := by
          simpa [hda, hdb, hdab] using isSol_of_mul_coeff d hsol'
        exact ⟨x, y, z, hsol, hc1, hc2⟩
      · rcases h2 b' a' hcop.symm hle (k : ℕ) hk2 χ with ⟨x, y, z, hxy, hc1, hc2, heq⟩
        rcases balanced_distinct_of_ne hxy heq with ⟨hxz, hyz⟩
        have hsol' : IsSol b' a' (b' + a') x y z := ⟨⟨hxy, hxz, hyz⟩, heq⟩
        have hsol_sw : IsSol a' b' (a' + b') y x z := by
          simpa [add_comm] using isSol_swap hsol'
        have hsol : IsSol a b (a + b) y x z := by
          simpa [hda, hdb, hdab] using isSol_of_mul_coeff d hsol_sw
        exact ⟨y, x, z, hsol, hc1.symm, hc1.trans hc2⟩

end OMA.R_generalized_pythagorean_partition_regularity_conjecture_R1
