import OMAStatements.S_arxiv_1805_09362_c2

-- Reduction arxiv-1805.09362-c2.R1 of Positively curved Riemannian orbifolds and Alexandrov spaces with circle symmetry in dimension 4
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_1805_09362_c2_R1

open OMA.S_arxiv_1805_09362_c2

/-!
## Exact-Equivalence 3-Step Reduction of Harvey-Searle Condition Q0

We establish the following unconditional structural theorems about isometric circle actions on
compact Alexandrov 3-spaces with spherical lower comparison (`HasSphericalLowerComparison X`):

1. **Compactness Attainment & Orbit-Space Pseudometric**:
   - The infimum defining `orbitDist x y` is attained by some `t : Circle` (`exists_circle_dist_eq_orbitDist`).
   - `orbitDist` is a `Circle`-bi-invariant pseudometric (`orbitDist_nonneg`, `orbitDist_self`,
     `orbitDist_le_dist`, `orbitDist_smul_right`, `orbitDist_smul_left`, `orbitDist_symm`,
     `orbitDist_triangle`), vanishes iff two points lie in the same orbit (`orbitDist_eq_zero_iff`),
     and is bounded above by `Real.pi` (`orbitDist_le_pi`).
   - Horizontal geodesic lifting (`orbitSpace_isGeodesic`): every pair of orbits is joined by a
     horizontal minimizing geodesic in `X` whose projection is a unit-speed geodesic for `orbitDist`.
   - Quotient Alexandrov curvature >= 1 (`orbitDist_spherical_comparison`): `HasSphericalLowerComparison X`
     descends unconditionally to the spherical lower comparison inequality on `(X, orbitDist)`
     whenever `orbitDist x y + orbitDist z w < Real.pi`.
   - Isotropy is orbit-invariant (`hasIsotropy_smul`), and smallness of any metric or orbit space
     forces diameter `<= Real.pi / 2` (`diam_le_pi_div_two_of_small`).

2. **Double Branched Cover Geometry & Implication Q0(2) -> Q0(1)**:
   - On any `IsDoubleBranchedCover τ f a b`, `dist p (τ q) = dist (τ p) q`,
     `orbitDist (f p) (f q) ≤ dist p q`, `orbitDist (f (τ p)) (f p) = 0`,
     `orbitDist (f p) (f a) = dist p a`, `orbitDist (f p) (f b) = dist p b`,
     and `0 < orbitDist (f a) (f b)` (branch orbits are distinct).
   - **Unconditional Discharge (`small_of_doubleBranchedCover_small`)**: if ANY compact double
     branched cover `D` over two isotropy orbits is small (perimeter `<= Real.pi`), then the
     orbit space `(X, orbitDist)` is automatically small (Condition Q0(1) holds unconditionally).

3. **Exact-Equivalence 3-Step Split (`main <-> H1 /\ H2 /\ H3`)**:
   - `H1`: Condition Q0(1) in the remaining case where `X` admits NO compact double branched cover
     over two isotropy orbits (given geodesic and spherical lower comparison properties of `orbitDist`).
   - `H2`: Condition Q0(2), smallness of every compact double branched cover over two isotropy orbits.
   - `H3`: Condition Q0(3), `diam(X / Circle) <= Real.pi / 4` when three distinct isotropy orbits
     exist, with Condition Q0(1), `diam <= Real.pi / 2`, Condition Q0(2), geodesic orbit space,
     and quotient spherical lower comparison all supplied as hypotheses.
-/

private lemma orbitDist_le_dist {X : Type*} [MetricSpace X] [MulAction Circle X] (x y : X) :
    orbitDist x y ≤ dist x y := by
  unfold orbitDist
  refine csInf_le ⟨0, ?_⟩ ⟨1, by simp⟩
  rintro _ ⟨t, rfl⟩
  exact dist_nonneg

private lemma orbitDist_nonneg {X : Type*} [MetricSpace X] [MulAction Circle X] (x y : X) :
    0 ≤ orbitDist x y := by
  unfold orbitDist
  exact Real.sInf_nonneg (by rintro _ ⟨t, rfl⟩; exact dist_nonneg)

private lemma orbitDist_self {X : Type*} [MetricSpace X] [MulAction Circle X] (x : X) :
    orbitDist x x = 0 := by
  refine le_antisymm ?_ (orbitDist_nonneg x x)
  exact le_trans (orbitDist_le_dist x x) (by simp)

private lemma exists_circle_dist_eq_orbitDist {X : Type*} [MetricSpace X] [MulAction Circle X]
    [ContinuousSMul Circle X] (x y : X) :
    ∃ t : Circle, dist x (t • y) = orbitDist x y := by
  have hcont : Continuous (fun t : Circle => dist x (t • y)) :=
    continuous_const.dist (continuous_id.smul continuous_const)
  obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  refine ⟨t₀, le_antisymm ?_ ?_⟩
  · unfold orbitDist
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    exact ht₀ (Set.mem_univ t)
  · unfold orbitDist
    refine csInf_le ⟨0, ?_⟩ ⟨t₀, rfl⟩
    rintro _ ⟨t, rfl⟩
    exact dist_nonneg

private lemma orbitDist_smul_right {X : Type*} [MetricSpace X] [MulAction Circle X]
    (x y : X) (s : Circle) :
    orbitDist x (s • y) = orbitDist x y := by
  unfold orbitDist
  congr 1
  ext r
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t * s, by dsimp only; rw [mul_smul]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t * s⁻¹, by dsimp only; rw [mul_smul, inv_smul_smul]⟩

private lemma orbitDist_smul_left {X : Type*} [MetricSpace X] [MulAction Circle X]
    (hiso : ∀ t : Circle, Isometry (fun x : X => t • x)) (x y : X) (s : Circle) :
    orbitDist (s • x) y = orbitDist x y := by
  unfold orbitDist
  congr 1
  ext r
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨s⁻¹ * t, ?_⟩
    dsimp only
    have h1 : dist (s • x) (t • y) = dist (s • x) (s • ((s⁻¹ * t) • y)) := by
      rw [mul_smul, smul_inv_smul]
    rw [h1, (hiso s).dist_eq]
  · rintro ⟨t, rfl⟩
    refine ⟨s * t, ?_⟩
    dsimp only
    rw [mul_smul, (hiso s).dist_eq]

private lemma orbitDist_symm {X : Type*} [MetricSpace X] [MulAction Circle X]
    (hiso : ∀ t : Circle, Isometry (fun x : X => t • x)) (x y : X) :
    orbitDist x y = orbitDist y x := by
  unfold orbitDist
  congr 1
  ext r
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t⁻¹, ?_⟩
    dsimp only
    have h1 : dist y (t⁻¹ • x) = dist (t • y) (t • (t⁻¹ • x)) := ((hiso t).dist_eq _ _).symm
    rw [h1, smul_inv_smul, dist_comm]
  · rintro ⟨t, rfl⟩
    refine ⟨t⁻¹, ?_⟩
    dsimp only
    have h1 : dist x (t⁻¹ • y) = dist (t • x) (t • (t⁻¹ • y)) := ((hiso t).dist_eq _ _).symm
    rw [h1, smul_inv_smul, dist_comm]

private lemma orbitDist_triangle {X : Type*} [MetricSpace X] [MulAction Circle X]
    [ContinuousSMul Circle X] (hiso : ∀ t : Circle, Isometry (fun x : X => t • x))
    (x y z : X) :
    orbitDist x z ≤ orbitDist x y + orbitDist y z := by
  obtain ⟨t₁, ht₁⟩ := exists_circle_dist_eq_orbitDist x y
  obtain ⟨t₂, ht₂⟩ := exists_circle_dist_eq_orbitDist y z
  calc
    orbitDist x z = orbitDist x ((t₁ * t₂) • z) := (orbitDist_smul_right x z (t₁ * t₂)).symm
    _ ≤ dist x ((t₁ * t₂) • z) := orbitDist_le_dist x ((t₁ * t₂) • z)
    _ ≤ dist x (t₁ • y) + dist (t₁ • y) ((t₁ * t₂) • z) := dist_triangle _ _ _
    _ = dist x (t₁ • y) + dist (t₁ • y) (t₁ • (t₂ • z)) := by rw [mul_smul]
    _ = dist x (t₁ • y) + dist y (t₂ • z) := by rw [(hiso t₁).dist_eq]
    _ = orbitDist x y + orbitDist y z := by rw [ht₁, ht₂]

private lemma orbitDist_eq_zero_iff {X : Type*} [MetricSpace X] [MulAction Circle X]
    [ContinuousSMul Circle X] (x y : X) :
    orbitDist x y = 0 ↔ ∃ t : Circle, t • y = x := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := exists_circle_dist_eq_orbitDist x y
    rw [h] at ht
    exact ⟨t, (dist_eq_zero.mp ht).symm⟩
  · rintro ⟨t, ht⟩
    refine le_antisymm ?_ (orbitDist_nonneg x y)
    unfold orbitDist
    refine csInf_le ⟨0, ?_⟩ ⟨t, ?_⟩
    · rintro _ ⟨s, rfl⟩
      exact dist_nonneg
    · dsimp only
      rw [ht, dist_self]

private lemma orbitDist_le_pi {X : Type*} [MetricSpace X] [MulAction Circle X]
    (hcurv : HasSphericalLowerComparison X) (x y : X) :
    orbitDist x y ≤ Real.pi :=
  le_trans (orbitDist_le_dist x y) (hcurv.2.1 x y)

private lemma orbitSpace_isGeodesic {X : Type*} [MetricSpace X] [MulAction Circle X]
    [ContinuousSMul Circle X] (hgeo : IsGeodesic X)
    (hiso : ∀ t : Circle, Isometry (fun x : X => t • x)) (x y : X) :
    ∃ g : ℝ → X, g 0 = x ∧ orbitDist (g (orbitDist x y)) y = 0 ∧
      ∀ s ∈ Set.Icc 0 (orbitDist x y), ∀ t ∈ Set.Icc 0 (orbitDist x y),
        orbitDist (g s) (g t) = |s - t| := by
  obtain ⟨u, hu⟩ := exists_circle_dist_eq_orbitDist x y
  obtain ⟨g, hg0, hgd, hdist⟩ := hgeo x (u • y)
  have hgd' : g (orbitDist x y) = u • y := by rwa [hu] at hgd
  have hdist' : ∀ s ∈ Set.Icc 0 (orbitDist x y), ∀ t ∈ Set.Icc 0 (orbitDist x y),
      dist (g s) (g t) = |s - t| := by
    rwa [hu] at hdist
  refine ⟨g, hg0, ?_, ?_⟩
  · rw [hgd', orbitDist_smul_left hiso, orbitDist_self]
  · have hle : ∀ s ∈ Set.Icc 0 (orbitDist x y), ∀ t ∈ Set.Icc 0 (orbitDist x y),
        s ≤ t → orbitDist (g s) (g t) = t - s := by
      intro s hs t ht hst
      refine le_antisymm ?_ ?_
      · calc
          orbitDist (g s) (g t) ≤ dist (g s) (g t) := orbitDist_le_dist (g s) (g t)
          _ = |s - t| := hdist' s hs t ht
          _ = t - s := by rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
      · have h0mem : (0 : ℝ) ∈ Set.Icc 0 (orbitDist x y) := ⟨le_rfl, orbitDist_nonneg x y⟩
        have hdmem : orbitDist x y ∈ Set.Icc 0 (orbitDist x y) := ⟨orbitDist_nonneg x y, le_rfl⟩
        have htri1 : orbitDist (g 0) (g (orbitDist x y)) ≤
            orbitDist (g 0) (g s) + orbitDist (g s) (g (orbitDist x y)) :=
          orbitDist_triangle hiso _ _ _
        have htri2 : orbitDist (g s) (g (orbitDist x y)) ≤
            orbitDist (g s) (g t) + orbitDist (g t) (g (orbitDist x y)) :=
          orbitDist_triangle hiso _ _ _
        have h0d : orbitDist (g 0) (g (orbitDist x y)) = orbitDist x y := by
          rw [hg0, hgd', orbitDist_smul_right]
        have h0s : orbitDist (g 0) (g s) ≤ s := by
          calc
            orbitDist (g 0) (g s) ≤ dist (g 0) (g s) := orbitDist_le_dist _ _
            _ = |0 - s| := hdist' 0 h0mem s hs
            _ = s := by rw [zero_sub, abs_neg, abs_of_nonneg hs.1]
        have htd : orbitDist (g t) (g (orbitDist x y)) ≤ orbitDist x y - t := by
          calc
            orbitDist (g t) (g (orbitDist x y)) ≤ dist (g t) (g (orbitDist x y)) :=
              orbitDist_le_dist _ _
            _ = |t - orbitDist x y| := hdist' t ht (orbitDist x y) hdmem
            _ = orbitDist x y - t := by
              rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
        linarith
    intro s hs t ht
    rcases le_total s t with hst | hts
    · rw [hle s hs t ht hst, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    · rw [orbitDist_symm hiso, hle t ht s hs hts, abs_of_nonneg (sub_nonneg.mpr hts)]

private lemma hasIsotropy_smul {X : Type*} [MulAction Circle X] (t : Circle) (x : X) :
    HasIsotropy (t • x) ↔ HasIsotropy x := by
  constructor
  · rintro ⟨s, hs1, hsx⟩
    refine ⟨s, hs1, ?_⟩
    have h1 : t • (s • x) = t • x := by
      calc
        t • (s • x) = (t * s) • x := (mul_smul t s x).symm
        _ = (s * t) • x := by rw [mul_comm]
        _ = s • (t • x) := mul_smul s t x
        _ = t • x := hsx
    exact (MulAction.injective t) h1
  · rintro ⟨s, hs1, hsx⟩
    refine ⟨s, hs1, ?_⟩
    calc
      s • (t • x) = (s * t) • x := (mul_smul s t x).symm
      _ = (t * s) • x := by rw [mul_comm]
      _ = t • (s • x) := mul_smul t s x
      _ = t • x := by rw [hsx]

private lemma orbitDist_spherical_comparison {X : Type*} [MetricSpace X] [MulAction Circle X]
    [ContinuousSMul Circle X] (hcurv : HasSphericalLowerComparison X)
    (hiso : ∀ t : Circle, Isometry (fun x : X => t • x))
    (x y z w : X) (hpos : 0 < orbitDist x y)
    (hseg : orbitDist x w + orbitDist w y = orbitDist x y)
    (hsum : orbitDist x y + orbitDist z w < Real.pi) :
    Real.cos (orbitDist z w) * Real.sin (orbitDist x y) ≤
      Real.sin (orbitDist w y) * Real.cos (orbitDist z x) +
      Real.sin (orbitDist x w) * Real.cos (orbitDist z y) := by
  obtain ⟨t₁, ht₁⟩ := exists_circle_dist_eq_orbitDist w x
  obtain ⟨t₂, ht₂⟩ := exists_circle_dist_eq_orbitDist w y
  obtain ⟨t₃, ht₃⟩ := exists_circle_dist_eq_orbitDist w z
  let x' : X := t₁ • x
  let y' : X := t₂ • y
  let z' : X := t₃ • z
  have hxw : dist x' w = orbitDist x w := by
    rw [dist_comm, ht₁, orbitDist_symm hiso]
  have hwy : dist w y' = orbitDist w y := ht₂
  have hzw : dist z' w = orbitDist z w := by
    rw [dist_comm, ht₃, orbitDist_symm hiso]
  have hxy : dist x' y' = orbitDist x y := by
    refine le_antisymm ?_ ?_
    · calc
        dist x' y' ≤ dist x' w + dist w y' := dist_triangle x' w y'
        _ = orbitDist x w + orbitDist w y := by rw [hxw, hwy]
        _ = orbitDist x y := hseg
    · calc
        orbitDist x y = orbitDist x' y' := by
          rw [orbitDist_smul_left hiso, orbitDist_smul_right]
        _ ≤ dist x' y' := orbitDist_le_dist x' y'
  have hpos' : 0 < dist x' y' := by rwa [hxy]
  have hseg' : dist x' w + dist w y' = dist x' y' := by rw [hxw, hwy, hxy, hseg]
  have hperim' : dist x' y' + dist y' z' + dist z' x' < 2 * Real.pi := by
    have hyz : dist y' z' ≤ orbitDist w y + orbitDist z w := by
      calc
        dist y' z' ≤ dist y' w + dist w z' := dist_triangle y' w z'
        _ = dist w y' + dist z' w := by rw [dist_comm y' w, dist_comm w z']
        _ = orbitDist w y + orbitDist z w := by rw [hwy, hzw]
    have hzx : dist z' x' ≤ orbitDist z w + orbitDist x w := by
      calc
        dist z' x' ≤ dist z' w + dist w x' := dist_triangle z' w x'
        _ = dist z' w + dist x' w := by rw [dist_comm w x']
        _ = orbitDist z w + orbitDist x w := by rw [hzw, hxw]
    linarith
  have hcmp := hcurv.2.2 x' y' z' w hpos' hperim' hseg'
  rw [hzw, hxy, hwy, hxw] at hcmp
  have hzx_le : orbitDist z x ≤ dist z' x' := by
    calc
      orbitDist z x = orbitDist z' x' := by
        rw [orbitDist_smul_left hiso, orbitDist_smul_right]
      _ ≤ dist z' x' := orbitDist_le_dist z' x'
  have hzy_le : orbitDist z y ≤ dist z' y' := by
    calc
      orbitDist z y = orbitDist z' y' := by
        rw [orbitDist_smul_left hiso, orbitDist_smul_right]
      _ ≤ dist z' y' := orbitDist_le_dist z' y'
  have hcos_zx : Real.cos (dist z' x') ≤ Real.cos (orbitDist z x) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨orbitDist_nonneg z x, orbitDist_le_pi hcurv z x⟩
      ⟨dist_nonneg, hcurv.2.1 z' x'⟩
      hzx_le
  have hcos_zy : Real.cos (dist z' y') ≤ Real.cos (orbitDist z y) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨orbitDist_nonneg z y, orbitDist_le_pi hcurv z y⟩
      ⟨dist_nonneg, hcurv.2.1 z' y'⟩
      hzy_le
  have hsin_wy : 0 ≤ Real.sin (orbitDist w y) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (orbitDist_nonneg w y) (orbitDist_le_pi hcurv w y)
  have hsin_xw : 0 ≤ Real.sin (orbitDist x w) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (orbitDist_nonneg x w) (orbitDist_le_pi hcurv x w)
  calc
    Real.cos (orbitDist z w) * Real.sin (orbitDist x y)
      ≤ Real.sin (orbitDist w y) * Real.cos (dist z' x') +
        Real.sin (orbitDist x w) * Real.cos (dist z' y') := hcmp
    _ ≤ Real.sin (orbitDist w y) * Real.cos (orbitDist z x) +
        Real.sin (orbitDist x w) * Real.cos (orbitDist z y) :=
      add_le_add (mul_le_mul_of_nonneg_left hcos_zx hsin_wy)
        (mul_le_mul_of_nonneg_left hcos_zy hsin_xw)

private lemma diam_le_pi_div_two_of_small {X : Type*} [MetricSpace X] [MulAction Circle X]
    (hiso : ∀ t : Circle, Isometry (fun x : X => t • x))
    (hsmall : ∀ x y z : X, orbitDist x y + orbitDist y z + orbitDist z x ≤ Real.pi)
    (x y : X) :
    orbitDist x y ≤ Real.pi / 2 := by
  have h := hsmall x y x
  rw [orbitDist_symm hiso y x, orbitDist_self] at h
  linarith

private lemma dist_tau_symm {X D : Type*} [MetricSpace X] [MulAction Circle X] [MetricSpace D]
    {τ : D → D} {f : D → X} {a b : D}
    (hcov : IsDoubleBranchedCover τ f a b) (p q : D) :
    dist p (τ q) = dist (τ p) q := by
  have h1 := hcov.2.1.dist_eq p (τ q)
  rw [hcov.2.2.1 q] at h1
  exact h1.symm

private lemma orbitDist_le_dist_cover {X D : Type*} [MetricSpace X] [MulAction Circle X]
    [MetricSpace D] {τ : D → D} {f : D → X} {a b : D}
    (hcov : IsDoubleBranchedCover τ f a b) (p q : D) :
    orbitDist (f p) (f q) ≤ dist p q := by
  rw [hcov.2.2.2.2.2.2.2 p q]
  exact min_le_left _ _

private lemma orbitDist_f_tau {X D : Type*} [MetricSpace X] [MulAction Circle X]
    [MetricSpace D] {τ : D → D} {f : D → X} {a b : D}
    (hcov : IsDoubleBranchedCover τ f a b) (p : D) :
    orbitDist (f (τ p)) (f p) = 0 := by
  rw [hcov.2.2.2.2.2.2.2 (τ p) p, dist_self]
  exact min_eq_right dist_nonneg

private lemma orbitDist_cover_fixed_a {X D : Type*} [MetricSpace X] [MulAction Circle X]
    [MetricSpace D] {τ : D → D} {f : D → X} {a b : D}
    (hcov : IsDoubleBranchedCover τ f a b) (p : D) :
    orbitDist (f p) (f a) = dist p a := by
  have ha : τ a = a := (hcov.2.2.2.2.1 a).mpr (Or.inl rfl)
  rw [hcov.2.2.2.2.2.2.2 p a, ha, min_self]

private lemma orbitDist_cover_fixed_b {X D : Type*} [MetricSpace X] [MulAction Circle X]
    [MetricSpace D] {τ : D → D} {f : D → X} {a b : D}
    (hcov : IsDoubleBranchedCover τ f a b) (p : D) :
    orbitDist (f p) (f b) = dist p b := by
  have hb : τ b = b := (hcov.2.2.2.2.1 b).mpr (Or.inr rfl)
  rw [hcov.2.2.2.2.2.2.2 p b, hb, min_self]

private lemma orbitDist_cover_ab_pos {X D : Type*} [MetricSpace X] [MulAction Circle X]
    [MetricSpace D] {τ : D → D} {f : D → X} {a b : D}
    (hcov : IsDoubleBranchedCover τ f a b) :
    0 < orbitDist (f a) (f b) := by
  rw [orbitDist_cover_fixed_b hcov a]
  exact dist_pos.mpr hcov.2.2.2.1

private lemma small_of_doubleBranchedCover_small {X D : Type*} [MetricSpace X] [MulAction Circle X]
    [MetricSpace D] (hiso : ∀ t : Circle, Isometry (fun x : X => t • x))
    {τ : D → D} {f : D → X} {a b : D}
    (hcov : IsDoubleBranchedCover τ f a b)
    (hD : ∀ p q r : D, dist p q + dist q r + dist r p ≤ Real.pi) :
    ∀ x y z : X, orbitDist x y + orbitDist y z + orbitDist z x ≤ Real.pi := by
  intro x y z
  obtain ⟨p, t₁, hp⟩ := hcov.2.2.2.2.2.2.1 x
  obtain ⟨q, t₂, hq⟩ := hcov.2.2.2.2.2.2.1 y
  obtain ⟨r, t₃, hr⟩ := hcov.2.2.2.2.2.2.1 z
  rw [← hp, ← hq, ← hr]
  rw [orbitDist_smul_left hiso, orbitDist_smul_right,
      orbitDist_smul_left hiso, orbitDist_smul_right,
      orbitDist_smul_left hiso, orbitDist_smul_right]
  have h1 := orbitDist_le_dist_cover hcov p q
  have h2 := orbitDist_le_dist_cover hcov q r
  have h3 := orbitDist_le_dist_cover hcov r p
  linarith [hD p q r]

/-- Step 1 (Condition Q0(1) without double branched covers): smallness of the orbit space
for every fixed-point-free, faithful, isometric circle action on a closed orientable
Alexandrov 3-space of curvature >= 1 that admits no compact double branched cover over two
isotropy orbits, with geodesic and spherical lower comparison properties of `orbitDist` supplied. -/
def H1 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
    [FaithfulSMul Circle X],
    IsSphericalManifold X → dimH (Set.univ : Set X) = 3 → HasSphericalLowerComparison X →
    (∀ t : Circle, Isometry (fun x : X => t • x)) →
    (∀ x : X, ∃ t : Circle, t • x ≠ x) →
    (¬ ∃ (D : Type) (_ : MetricSpace D) (_ : CompactSpace D) (τ : D → D) (f : D → X) (a b : D),
      IsDoubleBranchedCover τ f a b ∧ HasIsotropy (f a) ∧ HasIsotropy (f b)) →
    (∀ x y : X, ∃ g : ℝ → X, g 0 = x ∧ orbitDist (g (orbitDist x y)) y = 0 ∧
      ∀ s ∈ Set.Icc 0 (orbitDist x y), ∀ t ∈ Set.Icc 0 (orbitDist x y),
        orbitDist (g s) (g t) = |s - t|) →
    (∀ x y z w : X, 0 < orbitDist x y →
      orbitDist x w + orbitDist w y = orbitDist x y →
      orbitDist x y + orbitDist z w < Real.pi →
      Real.cos (orbitDist z w) * Real.sin (orbitDist x y) ≤
        Real.sin (orbitDist w y) * Real.cos (orbitDist z x) +
        Real.sin (orbitDist x w) * Real.cos (orbitDist z y)) →
    ∀ x y z : X, orbitDist x y + orbitDist y z + orbitDist z x ≤ Real.pi

/-- Step 2 (Condition Q0(2)): every compact double branched cover of the orbit space over two
isotropy orbits is small (every triangle has perimeter at most `Real.pi`). By
`small_of_doubleBranchedCover_small`, this also unconditionally discharges Condition Q0(1)
whenever any such double branched cover exists. -/
def H2 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
    [FaithfulSMul Circle X],
    IsSphericalManifold X → dimH (Set.univ : Set X) = 3 → HasSphericalLowerComparison X →
    (∀ t : Circle, Isometry (fun x : X => t • x)) →
    (∀ x : X, ∃ t : Circle, t • x ≠ x) →
    ∀ (D : Type) [MetricSpace D] [CompactSpace D] (τ : D → D) (f : D → X) (a b : D),
      IsDoubleBranchedCover τ f a b → HasIsotropy (f a) → HasIsotropy (f b) →
      ∀ p q r : D, dist p q + dist q r + dist r p ≤ Real.pi

/-- Step 3 (Condition Q0(3) given Q0(1), Q0(2), diameter <= pi/2, and quotient curvature >= 1):
when three pairwise distinct isotropy orbits exist, the orbit space has diameter at most `pi/4`. -/
def H3 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
    [FaithfulSMul Circle X],
    IsSphericalManifold X → dimH (Set.univ : Set X) = 3 → HasSphericalLowerComparison X →
    (∀ t : Circle, Isometry (fun x : X => t • x)) →
    (∀ x : X, ∃ t : Circle, t • x ≠ x) →
    (∀ x y z : X, orbitDist x y + orbitDist y z + orbitDist z x ≤ Real.pi) →
    (∀ x y : X, orbitDist x y ≤ Real.pi / 2) →
    (∀ (D : Type) [MetricSpace D] [CompactSpace D] (τ : D → D) (f : D → X) (a b : D),
      IsDoubleBranchedCover τ f a b → HasIsotropy (f a) → HasIsotropy (f b) →
      ∀ p q r : D, dist p q + dist q r + dist r p ≤ Real.pi) →
    (∀ x y : X, ∃ g : ℝ → X, g 0 = x ∧ orbitDist (g (orbitDist x y)) y = 0 ∧
      ∀ s ∈ Set.Icc 0 (orbitDist x y), ∀ t ∈ Set.Icc 0 (orbitDist x y),
        orbitDist (g s) (g t) = |s - t|) →
    (∀ x y z w : X, 0 < orbitDist x y →
      orbitDist x w + orbitDist w y = orbitDist x y →
      orbitDist x y + orbitDist z w < Real.pi →
      Real.cos (orbitDist z w) * Real.sin (orbitDist x y) ≤
        Real.sin (orbitDist w y) * Real.cos (orbitDist z x) +
        Real.sin (orbitDist x w) * Real.cos (orbitDist z y)) →
    (∃ x y z : X, HasIsotropy x ∧ HasIsotropy y ∧ HasIsotropy z ∧
      orbitDist x y ≠ 0 ∧ orbitDist y z ≠ 0 ∧ orbitDist z x ≠ 0) →
    ∀ x y : X, orbitDist x y ≤ Real.pi / 4

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1805_09362_c2.main := by
  intro hH1 hH2 hH3 X _ _ _ _ _ hsm hdim hcurv hiso hfree
  have hgeoOrb := orbitSpace_isGeodesic hcurv.1 hiso
  have hcmpOrb := orbitDist_spherical_comparison hcurv hiso
  have hQ2 : ∀ (D : Type) [MetricSpace D] [CompactSpace D] (τ : D → D) (f : D → X) (a b : D),
      IsDoubleBranchedCover τ f a b → HasIsotropy (f a) → HasIsotropy (f b) →
      ∀ p q r : D, dist p q + dist q r + dist r p ≤ Real.pi :=
    hH2 X hsm hdim hcurv hiso hfree
  have hQ1 : ∀ x y z : X, orbitDist x y + orbitDist y z + orbitDist z x ≤ Real.pi := by
    by_cases hEx :
        ∃ (D : Type) (_ : MetricSpace D) (_ : CompactSpace D) (τ : D → D) (f : D → X) (a b : D),
          IsDoubleBranchedCover τ f a b ∧ HasIsotropy (f a) ∧ HasIsotropy (f b)
    · rcases hEx with ⟨D, _, _, τ, f, a, b, hcov, ha, hb⟩
      exact small_of_doubleBranchedCover_small hiso hcov (hQ2 D τ f a b hcov ha hb)
    · exact hH1 X hsm hdim hcurv hiso hfree hEx hgeoOrb hcmpOrb
  have hdiam : ∀ x y : X, orbitDist x y ≤ Real.pi / 2 :=
    diam_le_pi_div_two_of_small hiso hQ1
  have hQ3 : (∃ x y z : X, HasIsotropy x ∧ HasIsotropy y ∧ HasIsotropy z ∧
      orbitDist x y ≠ 0 ∧ orbitDist y z ≠ 0 ∧ orbitDist z x ≠ 0) →
      ∀ x y : X, orbitDist x y ≤ Real.pi / 4 :=
    hH3 X hsm hdim hcurv hiso hfree hQ1 hdiam hQ2 hgeoOrb hcmpOrb
  exact ⟨hQ1, hQ2, hQ3⟩

/-- Converse verification: the original conjecture implies all three steps, confirming exact
logical equivalence `main ↔ H1 ∧ H2 ∧ H3`. -/
private theorem main_implies : type_of% @OMA.S_arxiv_1805_09362_c2.main → H1 ∧ H2 ∧ H3 := by
  intro htarget
  refine ⟨?_, ?_, ?_⟩
  · intro X _ _ _ _ _ hsm hdim hcurv hiso hfree _ _ _
    exact (htarget X hsm hdim hcurv hiso hfree).1
  · intro X _ _ _ _ _ hsm hdim hcurv hiso hfree
    exact (htarget X hsm hdim hcurv hiso hfree).2.1
  · intro X _ _ _ _ _ hsm hdim hcurv hiso hfree _ _ _ _ _
    exact (htarget X hsm hdim hcurv hiso hfree).2.2

end OMA.R_arxiv_1805_09362_c2_R1
