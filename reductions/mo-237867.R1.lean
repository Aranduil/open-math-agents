import OMAStatements.S_mo_237867
import Mathlib.Algebra.Group.Shrink
import Mathlib.Data.Countable.Small
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Interval

/-!
# Detecting rank one from lengths of conjugates on one orbit

Source: https://mathoverflow.net/questions/237867
Credit: @winsid96
The displacement estimates cited below are from @Aryan-Poonacha.

Write |u| for d(x,ux) at one fixed x. H2 asks for g ≠ 1 such that for
each real C the conjugates u of g satisfying |u^n| ≤ |g^n| + C for all
sufficiently large n have bounded |u|. The cutoff may depend on u.
Indeed d(hx,g^n hx) = |(h⁻¹gh)^n|. This is the open step.

H1 is standard semisimplicity for a geometric action, still to formalize.
Properness and torsion freeness exclude nonidentity elliptics. The stronger
unique roots convention of IsMulTorsionFree holds under the source
assumptions. For a nonidentity common power, the centralizer acts by
translations on the line factor of its minimum set (Bridson and Haefliger,
II.6.8). A nonidentity kernel element would give a copy of ℤ² together
with that power. Thus the translation homomorphism is injective.

The Lean implication uses the uniform displacement gap to bound root
exponents. Commuting pairs have a common root by Bézout and cancellation.
Hence a displacement sublevel lies near the axis. In a flat half-plane
one can go arbitrarily far from it while the excess for long powers
tends to zero. The midpoint estimate does not assume g preserves the flat.
A countable group and a separable space suffice for the two steps, as
proved by liftRank. No bound on the original universes is required.

Conversely, on paper, take x on a rank-one axis. By Bestvina and Fujiwara,
https://arxiv.org/pdf/math/0702274 Theorem 5.4, the axis is K-contracting.
For y at distance r from it, the axis projections of y and g^n y are nL
apart, with L the translation length. If nL > 2K, the two open balls of
radius r are disjoint since their projections each have diameter ≤ K.
The initial and final segments of length r on the joining geodesic
project within K of the respective endpoints by continuity. Projection
is nonexpansive, so the whole length is at least 2r + nL - 2K. An eventual
upper bound nL + C thus bounds r and hence d(y,gy) ≤ 2r + L.
-/

namespace OMA.R_mo_237867_R1

open OMA.S_mo_237867

section

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/843ba449e1d4a1215dacd280870c2271f3bcab2a/proofs/mo-365576.lean#L464-L475 (via LTS Wiki)
lemma dist_pow_le (hG : ∀ g : G, Isometry (fun x : X => g • x)) (h : G) (z : X) (n : ℕ) :
    dist z (h ^ n • z) ≤ n * dist z (h • z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := dist_triangle z (h ^ n • z) (h ^ (n + 1) • z)
    have h2 : dist (h ^ n • z) (h ^ (n + 1) • z) = dist z (h • z) := by
      rw [pow_succ, mul_smul]; exact (hG (h ^ n)).dist_eq _ _
    rw [h2] at h1
    push_cast
    linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/843ba449e1d4a1215dacd280870c2271f3bcab2a/proofs/mo-365576.lean#L476-L481 (via LTS Wiki)
omit [MetricSpace X] in
lemma axis_pow {γ : ℝ → X} {h : G} {T : ℝ} (hh : ∀ t, h • γ t = γ (t + T)) (n : ℕ) (t : ℝ) :
    h ^ n • γ t = γ (t + n * T) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, hh, ih]; congr 1; push_cast; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/843ba449e1d4a1215dacd280870c2271f3bcab2a/proofs/mo-365576.lean#L483-L496 (via LTS Wiki)
lemma disp_ge (hG : ∀ g : G, Isometry (fun x : X => g • x)) {γ : ℝ → X} (hγ : Isometry γ)
    {h : G} {T : ℝ} (hT : 0 ≤ T) (hh : ∀ t, h • γ t = γ (t + T)) (z : X) : T ≤ dist z (h • z) := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * dist z (γ 0) / (T - dist z (h • z)))
  rw [div_lt_iff₀ (by linarith)] at hn
  have h1 := dist_pow_le hG h z n
  have h2 : dist (γ 0) (h ^ n • γ 0) = n * T := by
    have hnT : 0 ≤ (n : ℝ) * T := mul_nonneg (Nat.cast_nonneg n) hT
    rw [axis_pow hh, hγ.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; ring
  have h3 : dist (h ^ n • z) (h ^ n • γ 0) = dist z (γ 0) := (hG (h ^ n)).dist_eq _ _
  have h4 := dist_triangle4 (γ 0) z (h ^ n • z) (h ^ n • γ 0)
  rw [h2, h3, dist_comm (γ 0) z] at h4
  nlinarith

lemma signedLength (iso : ∀ g : G, Isometry (fun x : X => g • x))
    {a : ℝ → X} (ha : Isometry a) {r : G} {L : ℝ} (hL : 0 < L)
    (step : ∀ t, r • a t = a (t + L)) (n : ℤ) (z : X) :
    |(n : ℝ)| * L ≤ dist z (r ^ n • z) := by
  have pos (k : ℕ) : (k : ℝ) * L ≤ dist z (r ^ k • z) :=
    disp_ge iso ha (mul_nonneg (Nat.cast_nonneg _) hL.le) (axis_pow step k) z
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k),
      zpow_natCast]
    exact pos k
  | negSucc k =>
    have e : dist z ((r ^ (k + 1))⁻¹ • z) = dist z (r ^ (k + 1) • z) := by
      rw [← (iso (r ^ (k + 1))).dist_eq]
      rw [smul_inv_smul, dist_comm]
    rw [zpow_negSucc, e]
    change |((-(↑(k+1 : ℕ)) : ℤ) : ℝ)| * L ≤ _
    rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact pos (k+1)

end

section

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]

/-- The midpoint of the axis segment controls the displacements of *all* powers,
even if the half-plane is not preserved by the action. -/
lemma flatExcess {g : G} {a : ℝ → X} (iso : ∀ h : G, Isometry (fun x : X => h • x))
    (axis : IsAxis g a) (flat : BoundsFlatHalfPlane a) (r : ℝ) (hr : 0 ≤ r) :
    ∃ y : X, (∀ t, r ≤ dist y (a t)) ∧
      ∀ n : ℕ, dist y (g ^ n • y) ^ 2 ≤ dist (a 0) (g ^ n • a 0) ^ 2 + 4 * r ^ 2 := by
  obtain ⟨ha, L, _, step⟩ := axis
  obtain ⟨F, edge, plane⟩ := flat
  let y := F 0 ⟨r, hr⟩
  have radial (t : ℝ) : dist y (a t) ^ 2 = t ^ 2 + r ^ 2 := by
    rw [← edge t]
    simpa [y] using plane 0 t ⟨r, hr⟩ ⟨0, le_rfl⟩
  refine ⟨y, fun t => ?_, fun n => ?_⟩
  · nlinarith [dist_nonneg (x := y) (y := a t), radial t, sq_nonneg t]
  let u : ℝ := n * L / 2
  have mid : g ^ n • a (-u) = a u := by
    rw [axis_pow step]
    congr 1
    unfold u
    ring
  have back : dist (a u) (g ^ n • y) = dist y (a (-u)) := by
    rw [← mid, (iso (g ^ n)).dist_eq, dist_comm]
  have sum := dist_triangle y (a u) (g ^ n • y)
  rw [back] at sum
  have width : dist (a 0) (g ^ n • a 0) ^ 2 = 4 * u ^ 2 := by
    rw [axis_pow step, ha.dist_eq, Real.dist_eq, sq_abs]
    unfold u
    ring
  rw [width]
  have hb := pow_le_pow_left₀ dist_nonneg sum 2
  nlinarith [radial u, radial (-u), sq_nonneg (dist y (a u) - dist y (a (-u)))]

end

section

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]

/-- In a proper cocompact action by isometries, if all nonidentity elements
are axial then every point has the same positive lower displacement bound. -/
lemma uniformGap [ProperSpace X] [Nonempty X] (geo : Geometric G X)
    (axes : ∀ r : G, r ≠ 1 → ∃ a : ℝ → X, IsAxis r a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : G, r ≠ 1 → ∀ y : X, δ ≤ dist y (r • y) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨iso, proper, K, hK, cover⟩ := geo
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall x
  let ball := Metric.closedBall x (R + 1)
  let S := {u : G | ∃ z ∈ ball, u • z ∈ ball} \ {1}
  have fin : S.Finite := (proper ball (isCompact_closedBall _ _)).sdiff
  let D := ⋃ u ∈ S, (fun z : X => dist z (u • z)) '' K
  have hd : IsCompact D :=
    fin.isCompact_biUnion fun u _ => hK.image (continuous_id.dist (iso u).continuous)
  have nz : (0 : ℝ) ∈ Dᶜ := by
    intro hz
    obtain ⟨u, hu, z, _, he⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨a, ha, L, hL, step⟩ := axes u hu.2
    have lb := disp_ge iso ha hL.le step z
    exact (hL.trans_le lb).ne he.symm
  obtain ⟨ε, pos, small⟩ := Metric.isOpen_iff.mp hd.isClosed.isOpen_compl 0 nz
  refine ⟨min ε 1, lt_min pos one_pos, fun r hr y => ?_⟩
  obtain ⟨h, z, hz, rfl⟩ := cover y
  let u := h⁻¹ * r * h
  have du : dist z (u • z) = dist (h • z) (r • h • z) := by
    rw [← (iso h).dist_eq]
    simp [u, mul_smul]
  rw [← du]
  by_contra! bad
  have dz : dist z x ≤ R := hR hz
  have hu : u ∈ S := by
    refine ⟨⟨z, Metric.mem_closedBall.mpr (by linarith), Metric.mem_closedBall.mpr ?_⟩, ?_⟩
    · rw [dist_comm]
      linarith [dist_triangle x z (u • z), dist_comm z x, min_le_right ε (1 : ℝ)]
    · change h⁻¹ * r * h ≠ 1
      intro eq
      apply hr
      simpa [mul_assoc] using congrArg (fun v => h * v * h⁻¹) eq
  exact @small (dist z (u • z)) (Metric.mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact bad.trans_le (min_le_left _ _))) (Set.mem_iUnion₂.mpr ⟨u, hu, z, hz, rfl⟩)

end

section

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]

/-- The absolute value of a root exponent is bounded by the displacement
of the given element at any basepoint divided by the uniform gap. -/
lemma finiteRoots [IsMulTorsionFree G] [ProperSpace X] [Nonempty X] (geo : Geometric G X)
    (axes : ∀ r : G, r ≠ 1 → ∃ a : ℝ → X, IsAxis r a) {g : G} (hg : g ≠ 1) :
    Set.Finite {r : G | ∃ n : ℤ, r ^ n = g} := by
  obtain ⟨δ, pos, gap⟩ := uniformGap geo axes
  obtain ⟨z⟩ := ‹Nonempty X›
  obtain ⟨N, big⟩ := exists_nat_gt (dist z (g • z) / δ)
  have fin (n : ℤ) : Set.Finite {r : G | r ^ n = g} := by
    apply Set.Subsingleton.finite
    intro a ha b hb
    change a ^ n = g at ha
    change b ^ n = g at hb
    have hn : n ≠ 0 := by
      rintro rfl
      exact hg (ha.symm.trans (zpow_zero _))
    exact zpow_left_injective hn (ha.trans hb.symm)
  apply ((Set.finite_Icc (-(N : ℤ)) N).biUnion (fun n _ => fin n)).subset
  rintro r ⟨n, hn⟩
  refine Set.mem_iUnion₂.mpr ⟨n, ?_, hn⟩
  have hr : r ≠ 1 := by
    rintro rfl
    exact hg (hn.symm.trans (one_zpow _))
  obtain ⟨a, ha, L, hL, step⟩ := axes r hr
  have lb := gap r hr (a 0)
  rw [step, ha.dist_eq, Real.dist_eq, zero_add, zero_sub, abs_neg, abs_of_pos hL] at lb
  have bd := (mul_le_mul_of_nonneg_left lb (abs_nonneg (n : ℝ))).trans
    (signedLength geo.1 ha hL step n z)
  rw [hn] at bd
  have h := ((le_div_iff₀ pos).mpr bd).trans big.le
  have k : |n| ≤ (N : ℤ) := by exact_mod_cast h
  exact abs_le.mp k

end

section

variable {G : Type*} [Group G] [IsMulTorsionFree G]

/-- In the absence of a copy of ℤ², two commuting elements admit a common root.
First obtain a nonzero relation, then cancel the gcd using unique roots. -/
lemma commonRoot (noZ : ¬ (∃ f : Multiplicative (ℤ × ℤ) →* G, Function.Injective f))
    {g c : G} (hg : g ≠ 1) (hc : Commute c g) :
    ∃ r : G, (∃ n : ℤ, r ^ n = g) ∧ ∃ m : ℤ, r ^ m = c := by
  let f : Multiplicative (ℤ × ℤ) →* G := {
    toFun := fun z => g ^ z.toAdd.1 * c ^ z.toAdd.2
    map_one' := by simp
    map_mul' := by
      intro x y
      change g ^ (x.toAdd.1 + y.toAdd.1) * c ^ (x.toAdd.2 + y.toAdd.2) = _
      rw [zpow_add, zpow_add]
      exact ((hc.symm.zpow_left _).zpow_right _).mul_mul_mul_comm _ _ }
  have ker : ∃ z, f z = 1 ∧ z ≠ 1 := by
    by_contra! contra
    exact noZ ⟨f, (injective_iff_map_eq_one f).mpr contra⟩
  obtain ⟨z, hz, nz⟩ := ker
  let i := z.toAdd.1
  let j := -z.toAdd.2
  have rel : g ^ i = c ^ j := by
    rw [show j = -z.toAdd.2 from rfl, zpow_neg, ← mul_eq_one_iff_eq_inv]
    exact hz
  have hj : j ≠ 0 := by
    intro hj
    rw [hj, zpow_zero] at rel
    have hi := (IsMulTorsionFree.zpow_eq_one_iff.mp rel).resolve_left hg
    apply nz
    apply Multiplicative.toAdd.injective
    exact Prod.ext hi (neg_eq_zero.mp hj)
  obtain ⟨d, m, n, hd, cop, hi, hj'⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right i hj)
  have eq : g ^ m = c ^ n := by
    apply pow_left_injective hd.ne'
    change (g ^ m) ^ d = (c ^ n) ^ d
    rw [← zpow_natCast (g ^ m) d, ← zpow_natCast (c ^ n) d, ← zpow_mul, ← zpow_mul, ← hi, ← hj']
    exact rel
  let a := m.gcdA n
  let b := m.gcdB n
  have bez : m * a + n * b = 1 := by
    unfold a b
    rw [← Int.gcd_eq_gcd_ab, cop, Int.natCast_one]
  have h := (hc.zpow_left a).zpow_right b
  refine ⟨c ^ a * g ^ b, ⟨n, ?_⟩, m, ?_⟩
  · rw [h.mul_zpow, ← zpow_mul, mul_comm a, zpow_mul, ← eq, ← zpow_mul, ← zpow_mul,
      mul_comm b, ← zpow_add, bez, zpow_one]
  · rw [h.mul_zpow, ← zpow_mul g, mul_comm b, zpow_mul g, eq, ← zpow_mul,
      ← zpow_mul, mul_comm a, ← zpow_add, bez, zpow_one]

end

section

variable {G : Type*} [Group G] [IsMulTorsionFree G]

lemma finiteCosets (noZ : ¬ (∃ f : Multiplicative (ℤ × ℤ) →* G, Function.Injective f)) {g : G} (hg : g ≠ 1)
    (roots : Set.Finite {r : G | ∃ n : ℤ, r ^ n = g}) :
    ∃ S : Set G, S.Finite ∧
      ∀ c : G, c * g = g * c → ∃ s ∈ S, ∃ k : ℤ, c = g ^ k * s := by
  classical
  have chooseExp (r : G) : ∃ n : ℤ, (∃ k : ℤ, r ^ k = g) → r ^ n = g := by
    by_cases h : ∃ k : ℤ, r ^ k = g
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun H => (h H).elim⟩
  choose n hn using chooseExp
  let T (r : G) := (fun k : ℤ => r ^ k) '' Set.Ico 0 |n r|
  have fin (r : G) : (T r).Finite := (Set.finite_Ico _ _).image _
  refine ⟨⋃ r ∈ {r : G | ∃ k : ℤ, r ^ k = g}, T r,
    roots.biUnion (fun r _ => fin r), fun c hc => ?_⟩
  obtain ⟨r, hr, m, rfl⟩ := commonRoot noZ hg hc
  have e := hn r hr
  have nz : n r ≠ 0 := by
    intro h
    rw [h, zpow_zero] at e
    exact hg e.symm
  refine ⟨r ^ (m % n r), Set.mem_iUnion₂.mpr ⟨r, hr, m % n r,
    ⟨Int.emod_nonneg _ nz, Int.emod_lt_abs _ nz⟩, rfl⟩, m / n r, ?_⟩
  rw [← e, ← zpow_mul, ← zpow_add, add_comm, Int.emod_add_mul_ediv]

end

section

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]

/-- Every displacement sublevel lies a bounded distance from a centralizer orbit.
Move a point into a compact fundamental set, then choose one representative for
each of the finitely many possible conjugates. -/
lemma centralCover [ProperSpace X] (geo : Geometric G X) (g : G) (x : X) (B : ℝ) :
    ∃ D : ℝ, ∀ y : X, dist y (g • y) ≤ B →
      ∃ c : G, c * g = g * c ∧ dist y (c • x) ≤ D := by
  classical
  obtain ⟨iso, proper, K, hK, cover⟩ := geo
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall x
  let ball := Metric.closedBall x (R + |B|)
  let S := {u : G | ∃ z ∈ ball, u • z ∈ ball}
  have fin : S.Finite := proper ball (isCompact_closedBall _ _)
  have reps (u : G) : ∃ r : G, (∃ h : G, h⁻¹ * g * h = u) → r⁻¹ * g * r = u := by
    by_cases h : ∃ h : G, h⁻¹ * g * h = u
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨1, fun hu => (h hu).elim⟩
  choose r hr using reps
  obtain ⟨M, hM⟩ := (fin.image (fun u => dist x ((r u)⁻¹ • x))).bddAbove
  refine ⟨R + M, fun y hy => ?_⟩
  obtain ⟨h, z, hz, rfl⟩ := cover y
  let u := h⁻¹ * g * h
  have dz : dist z x ≤ R := hR hz
  have du : dist z (u • z) ≤ B := by
    rw [← (iso h).dist_eq]
    simpa [u, mul_smul] using hy
  have hu : u ∈ S := by
    refine ⟨z, Metric.mem_closedBall.mpr (le_trans dz (le_add_of_nonneg_right (abs_nonneg _))),
      Metric.mem_closedBall.mpr ?_⟩
    rw [dist_comm]
    linarith [dist_triangle x z (u • z), dist_comm z x, le_abs_self B]
  have eq := hr u ⟨h, rfl⟩
  have comm : (h * (r u)⁻¹) * g = g * (h * (r u)⁻¹) := by
    calc
      _ = h * ((r u)⁻¹ * g * r u) * (r u)⁻¹ := by simp [mul_assoc]
      _ = _ := by rw [eq]; simp [u, ← mul_assoc]
  refine ⟨_, comm, ?_⟩
  rw [mul_smul, (iso h).dist_eq]
  exact (dist_triangle z x _).trans (add_le_add dz (hM ⟨u, hu, rfl⟩))

end

section

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]

lemma orbitAxis {g : G} {a : ℝ → X} (axis : IsAxis g a) (k : ℤ) :
    ∃ t, g ^ k • a 0 = a t := by
  obtain ⟨_, L, _, step⟩ := axis
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact ⟨_, axis_pow step n 0⟩
  | negSucc n =>
    refine ⟨-((↑(n + 1 : ℕ) : ℝ) * L), ?_⟩
    rw [zpow_negSucc, inv_smul_eq_iff, axis_pow step, neg_add_cancel]

/-- A bounded one-step displacement sublevel is confined to a tube around
any chosen axis when the cyclic subgroup has finite index in the centralizer. -/
lemma axisTube [ProperSpace X] (geo : Geometric G X) {g : G} {a : ℝ → X}
    (axis : IsAxis g a) (cosets : ∃ S : Set G, S.Finite ∧
      ∀ c : G, c * g = g * c → ∃ s ∈ S, ∃ k : ℤ, c = g ^ k * s) (B : ℝ) :
    ∃ R : ℝ, ∀ y : X, dist y (g • y) ≤ B → ∃ t, dist y (a t) ≤ R := by
  obtain ⟨S, fin, rep⟩ := cosets
  obtain ⟨M, hM⟩ := (fin.image (fun s : G => dist (s • a 0) (a 0))).bddAbove
  obtain ⟨D, hD⟩ := centralCover geo g (a 0) B
  refine ⟨D + M, fun y hy => ?_⟩
  obtain ⟨c, comm, hc⟩ := hD y hy
  obtain ⟨s, hs, k, rfl⟩ := rep c comm
  obtain ⟨t, ht⟩ := orbitAxis axis k
  refine ⟨t, (dist_triangle y _ _).trans (add_le_add hc ?_)⟩
  rw [← ht, mul_smul, (geo.1 (g ^ k)).dist_eq]
  exact hM ⟨s, hs, rfl⟩

end

section

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]

/-- Every orbit is a net. -/
lemma orbitNet (geo : Geometric G X) (x : X) :
    ∃ D : ℝ, ∀ y : X, ∃ h : G, dist y (h • x) ≤ D := by
  obtain ⟨K, hK, cover⟩ := geo.2.2
  obtain ⟨D, hd⟩ := hK.isBounded.subset_closedBall x
  refine ⟨D, fun y => ?_⟩
  obtain ⟨h, z, hz, rfl⟩ := cover y
  exact ⟨h, by rw [(geo.1 h).dist_eq]; exact hd hz⟩

lemma longPowers (iso : ∀ h : G, Isometry (fun x : X => h • x))
    {g : G} {a : ℝ → X} (axis : IsAxis g a) (y x : X) (r : ℝ)
    (bound : ∀ n : ℕ, dist y (g ^ n • y) ^ 2 ≤ dist (a 0) (g ^ n • a 0) ^ 2 + 4 * r ^ 2) :
    ∃ N : ℕ, ∀ n ≥ N, dist y (g ^ n • y) ≤ dist x (g ^ n • x) + 1 := by
  obtain ⟨ha, L, hL, step⟩ := axis
  obtain ⟨N, big⟩ := exists_nat_gt (4 * r ^ 2 / L)
  rw [div_lt_iff₀ hL] at big
  refine ⟨N, fun n hn => ?_⟩
  have large := big.trans_le (mul_le_mul_of_nonneg_right
    (show (N : ℝ) ≤ n by exact_mod_cast hn) hL.le)
  have lo := disp_ge iso ha (mul_nonneg (Nat.cast_nonneg n) hL.le) (axis_pow step n) x
  have sq := bound n
  rw [axis_pow step, ha.dist_eq, Real.dist_eq, sq_abs, zero_add, zero_sub, neg_sq] at sq
  have pos := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hL.le
  have up : dist y (g ^ n • y) ≤ n * L + 1 := by nlinarith
  exact up.trans (add_le_add lo le_rfl)

/-- Only displacements on a single orbit are needed. The test makes no
reference to axes, centralizers or embedded flats. -/
lemma orbitCriterion [ProperSpace X] (geo : Geometric G X) {g : G}
    (axis : ∃ a : ℝ → X, IsAxis g a) (cosets : ∃ S : Set G, S.Finite ∧
      ∀ c : G, c * g = g * c → ∃ s ∈ S, ∃ k : ℤ, c = g ^ k * s)
    (gap : ∃ x : X, ∀ C : ℝ, ∃ B : ℝ, ∀ h : G,
      B < dist (h • x) (g • h • x) → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        dist x (g ^ n • x) + C < dist (h • x) (g ^ n • h • x)) :
    RankOne (X := X) g := by
  refine ⟨axis, fun a ha flat => ?_⟩
  obtain ⟨x, test⟩ := gap
  obtain ⟨D, net⟩ := orbitNet geo x
  obtain ⟨B, tail⟩ := test (2 * D + 1)
  obtain ⟨R, tube⟩ := axisTube geo ha cosets B
  let r := max (D + R) 0 + 1
  have hr : 0 ≤ r := by unfold r; linarith [le_max_right (D + R) (0 : ℝ)]
  obtain ⟨y, far, bound⟩ := flatExcess geo.1 ha flat r hr
  obtain ⟨h, near⟩ := net y
  have big : B < dist (h • x) (g • h • x) := by
    by_contra! small
    obtain ⟨t, ht⟩ := tube (h • x) small
    have v := (far t).trans ((dist_triangle y (h • x) _).trans (add_le_add near ht))
    unfold r at v
    linarith [le_max_left (D + R) (0 : ℝ)]
  obtain ⟨N, away⟩ := longPowers geo.1 ha y x r bound
  obtain ⟨n, hn, high⟩ := tail h big N
  have ub := dist_triangle4 (h • x) y (g ^ n • y) (g ^ n • h • x)
  rw [(geo.1 (g ^ n)).dist_eq, dist_comm (h • x) y] at ub
  linarith [away n hn]

end

section

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]

lemma smallSpace (Y : Type*) [MetricSpace Y] [ProperSpace Y] [Nonempty Y] :
    Small.{0} Y := by
  let f : Y → ℕ → ℝ := fun y n => dist (TopologicalSpace.denseSeq Y n) y
  refine small_of_injective (f := f) ?_
  intro x y h
  have e : (fun z => dist z x) = (fun z => dist z y) :=
    (TopologicalSpace.denseRange_denseSeq Y).equalizer
      (continuous_id.dist continuous_const) (continuous_id.dist continuous_const) h
  have he : dist x x = dist x y := congrFun e x
  exact dist_eq_zero.mp (he.symm.trans (dist_self x))

lemma countableAction [ProperSpace X] [Nonempty X] (act : Geometric G X) : Countable G := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let P : ℕ → Set G := fun n => {g | ∃ y ∈ Metric.closedBall x (n : ℝ),
    g • y ∈ Metric.closedBall x (n : ℝ)}
  have hc (n : ℕ) : (P n).Countable :=
    (act.2.1 _ (isCompact_closedBall x (n : ℝ))).countable
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion hc).mono
  intro g _
  obtain ⟨n, hn⟩ := exists_nat_gt (dist (g • x) x)
  exact Set.mem_iUnion.mpr ⟨n, x, Metric.mem_closedBall_self (Nat.cast_nonneg _),
    Metric.mem_closedBall.mpr hn.le⟩

lemma properCopy {Y : Type*} [MetricSpace Y] [ProperSpace X] (q : Y ≃ᵢ X) :
    ProperSpace Y := by
  constructor
  intro y r
  convert (isCompact_closedBall (q y) r).image q.symm.continuous using 1
  ext z
  simp only [Set.mem_image, Metric.mem_closedBall]
  constructor
  · intro h
    exact ⟨q z, by rwa [q.dist_eq], q.symm_apply_apply z⟩
  · rintro ⟨x, h, rfl⟩
    rwa [← q.dist_eq, q.apply_symm_apply]

lemma catCopy {Y : Type*} [MetricSpace Y] (q : Y ≃ᵢ X) (cat : CATZero X) : CATZero Y := by
  intro x y
  obtain ⟨m, hx, hy, hz⟩ := cat (q x) (q y)
  refine ⟨q.symm m, ?_, ?_, fun z => ?_⟩
  · rw [← q.dist_eq x (q.symm m), q.apply_symm_apply, ← q.dist_eq x y]
    exact hx
  · rw [← q.dist_eq y (q.symm m), q.apply_symm_apply, ← q.dist_eq x y]
    exact hy
  · rw [← q.dist_eq z (q.symm m), q.apply_symm_apply, ← q.dist_eq z x, ← q.dist_eq z y,
      ← q.dist_eq x y]
    exact hz (q z)

end

section

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]
variable {H Y : Type*} [Group H] [MetricSpace Y] [MulAction H Y]
  (e : H ≃* G) (q : Y ≃ᵢ X) (compat : ∀ h : H, ∀ y : Y, q (h • y) = e h • q y)
include compat

lemma geoCopy (geo : Geometric G X) : Geometric H Y := by
  refine ⟨fun h => Isometry.of_dist_eq fun y z => ?_, fun K hK => ?_, ?_⟩
  · rw [← q.dist_eq (h • y), compat, compat, (geo.1 (e h)).dist_eq, q.dist_eq]
  · apply ((geo.2.1 _ (hK.image q.continuous)).preimage e.injective.injOn).subset
    rintro h ⟨y, hy, hhy⟩
    exact ⟨q y, ⟨y, hy, rfl⟩, h • y, hhy, compat h y⟩
  · obtain ⟨K, hK, cover⟩ := geo.2.2
    refine ⟨q.symm '' K, hK.image q.symm.continuous, fun y => ?_⟩
    obtain ⟨g, x, hx, hg⟩ := cover (q y)
    refine ⟨e.symm g, q.symm x, ⟨x, hx, rfl⟩, q.injective ?_⟩
    rwa [compat, e.apply_symm_apply, q.apply_symm_apply]

lemma rankCopy {h : H} (rank : RankOne (X := Y) h) : RankOne (X := X) (e h) := by
  constructor
  · obtain ⟨a, ha, L, hL, step⟩ := rank.1
    refine ⟨q ∘ a, q.isometry.comp ha, L, hL, fun t => ?_⟩
    simp only [Function.comp_apply, ← compat, step]
  · rintro a ⟨ha, L, hL, step⟩ ⟨F, edge, plane⟩
    apply rank.2 (q.symm ∘ a) ⟨q.symm.isometry.comp ha, L, hL, ?_⟩
    · exact ⟨fun t r => q.symm (F t r), fun t => by simp only [edge, Function.comp_apply],
        fun t u s v => by rw [q.symm.dist_eq, plane]⟩
    · intro t
      apply q.injective
      simp only [Function.comp_apply, compat, q.apply_symm_apply, step]

end

section

/-- It suffices to treat actions on small types. Properness gives countability
of the group and a countable dense sequence for the ambient space. -/
lemma liftRank (solve : ∀ (G X : Type) [Group G] [IsMulTorsionFree G]
    [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction G X],
    CATZero X → Geometric G X →
    (∃ g : G, g ≠ 1) → ¬ (∃ f : Multiplicative (ℤ × ℤ) →* G, Function.Injective f) →
    ∃ g : G, RankOne (X := X) g) :
    ∀ (G X : Type*) [Group G] [IsMulTorsionFree G]
        [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction G X]
        (_hCAT : CATZero X) (_hgeom : Geometric G X)
        (_hNotVC : ¬ ∃ g : G, (Subgroup.zpowers g).index ≠ 0)
        (_hNoZ2 : ¬ ∃ f : Multiplicative (ℤ × ℤ) →* G, Function.Injective f),
        ∃ g : G, RankOne (X := X) g := by
  intro G X _ _ _ _ _ _ cat geo nonvc noZ
  have := countableAction geo
  have := smallSpace X
  let H := Shrink.{0} G
  let Y := Shrink.{0} X
  let e : H ≃* G := Shrink.mulEquiv
  let p : Y ≃ X := (equivShrink X).symm
  let : MetricSpace Y := MetricSpace.induced p p.injective inferInstance
  let q : Y ≃ᵢ X := ⟨p, MetricSpace.isometry_induced p p.injective⟩
  let : ProperSpace Y := properCopy q
  let : Nonempty Y := ⟨q.symm (Classical.arbitrary X)⟩
  let : IsMulTorsionFree H := by
    constructor
    intro n hn a b hab
    apply e.injective
    apply IsMulTorsionFree.pow_left_injective hn
    change e a ^ n = e b ^ n
    rw [← map_pow, ← map_pow]
    exact congrArg e hab
  let : MulAction H Y := {
    smul := fun h y => q.symm (e h • q y)
    one_smul := by
      intro y
      change q.symm (e 1 • q y) = y
      simp
    mul_smul := by
      intro a b y
      change q.symm (e (a * b) • q y) = q.symm (e a • q (q.symm (e b • q y)))
      simp only [map_mul, mul_smul, q.apply_symm_apply] }
  have compat (h : H) (y : Y) : q (h • y) = e h • q y := q.apply_symm_apply _
  have ne : ∃ h : H, h ≠ 1 := by
    by_contra! h
    have top : Subgroup.zpowers (1 : G) = ⊤ := by
      apply top_unique
      intro g _
      have eg : g = 1 := by simpa using congrArg e (h (e.symm g))
      rw [eg]
      exact Subgroup.one_mem _
    exact nonvc ⟨1, by rw [top, Subgroup.index_top]; exact one_ne_zero⟩
  have nz : ¬ (∃ f : Multiplicative (ℤ × ℤ) →* H, Function.Injective f) := by
    rintro ⟨f, hf⟩
    exact noZ ⟨e.toMonoidHom.comp f, e.injective.comp hf⟩
  obtain ⟨h, hh⟩ := solve H Y (catCopy q cat) (geoCopy e q compat geo) ne nz
  exact ⟨e h, rankCopy e q compat hh⟩

end

/-- Semisimplicity and exclusion of elliptic elements. -/
def H1 : Prop :=
  ∀ (G X : Type) [Group G] [IsMulTorsionFree G]
    [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction G X],
    CATZero X → Geometric G X →
    ∀ r : G, r ≠ 1 → ∃ a : ℝ → X, IsAxis r a

/-- For one g and one basepoint, require unbounded additive excess along
a subsequence as the one-step displacement goes to infinity. -/
def H2 : Prop :=
  ∀ (G X : Type) [Group G] [IsMulTorsionFree G]
    [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction G X],
    CATZero X → Geometric G X →
    (∃ h : G, h ≠ 1) → ¬ (∃ f : Multiplicative (ℤ × ℤ) →* G, Function.Injective f) →
    ∃ g : G, g ≠ 1 ∧ ∃ x : X, ∀ C : ℝ, ∃ B : ℝ, ∀ h : G,
      B < dist (h • x) (g • h • x) → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        dist x (g ^ n • x) + C < dist (h • x) (g ^ n • h • x)

theorem main : H1 → H2 → type_of% @OMA.S_mo_237867.main := by
  intro axial gap
  apply liftRank
  intro G X _ _ _ _ _ _ cat geo ne noZ
  have axes := axial G X cat geo
  obtain ⟨g, hg, test⟩ := gap G X cat geo ne noZ
  exact ⟨g, orbitCriterion geo (axes g hg)
    (finiteCosets noZ hg (finiteRoots geo axes hg)) test⟩

end OMA.R_mo_237867_R1
