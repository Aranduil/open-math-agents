import OMAStatements.S_mo_412537_c2

namespace OMA.S_mo_412537_c2

open Filter Topology Metric
open scoped InnerProductSpace

private def AxisCase (G : Subgroup O3) : Prop :=
  ∃ v : E3, ‖v‖ = 1 ∧
    ((∀ A : O3, A ∈ G ↔ A v = v) ∨ (∀ A : O3, A ∈ G ↔ (A v = v ∨ A v = -v)))

private lemma restrict_symmetries {G : Subgroup O3} (h : IsSymmetryGroupOfCompact G) :
    IsOrthogonalSymmetryGroupOfCompact G := by
  obtain ⟨K, hK, hs⟩ := h
  refine ⟨K, hK, fun A => ?_⟩
  change A.toIsometryEquiv '' K = K ↔ A ∈ G
  rw [hs]
  constructor
  · rintro ⟨B, hB, he⟩
    have e : A = B := LinearIsometryEquiv.ext he
    exact e.symm ▸ hB
  · exact fun hA => ⟨A, hA, fun _ => rfl⟩

private lemma image_of_both {A : O3} {K : Set E3}
    (h : ∀ x ∈ K, A x ∈ K) (hi : ∀ x ∈ K, A.symm x ∈ K) :
    A '' K = K := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  · intro x hx
    exact ⟨A.symm x, hi x hx, A.apply_symm_apply x⟩

private lemma moves_into {G : Subgroup O3} {K : Set E3}
    (hs : ∀ A : O3, A '' K = K ↔ A ∈ G) {A : O3} (h : A ∈ G)
    {x : E3} (hx : x ∈ K) : A x ∈ K := by
  have ha := Set.mem_image_of_mem A hx
  rw [(hs A).mpr h] at ha
  exact ha

/- Adding a concentric outer sphere forces the origin to be fixed. -/

private lemma antipodes_bound (p u : E3) (hu : ‖u‖ = 3)
    (h₁ : ‖p - u‖ ≤ 3) (h₂ : ‖p - -u‖ ≤ 3) : p = 0 := by
  rw [sub_neg_eq_add] at h₂
  have hp := parallelogram_law_with_norm ℝ p u
  rw [hu] at hp
  have h₃ : (0 : ℝ) ≤ 3 := by norm_num
  have a := (sq_le_sq₀ (norm_nonneg (p - u)) h₃).mpr h₁
  have b := (sq_le_sq₀ (norm_nonneg (p + u)) h₃).mpr h₂
  apply norm_eq_zero.mp
  apply (sq_nonpos_iff ‖p‖).mp
  linarith only [hp, a, b]

private lemma center_fixed {S : Set E3} (hS : ∀ x ∈ S, ‖x‖ < 3)
    (f : E3 ≃ᵢ E3) (hf : f '' (S ∪ sphere 0 3) = S ∪ sphere 0 3) :
    f 0 = 0 := by
  have hb (x : E3) (hx : ‖x‖ = 3) : ‖f.symm 0 - x‖ ≤ 3 := by
    have hm : f x ∈ f '' (S ∪ sphere 0 3) :=
      ⟨x, Or.inr (mem_sphere_zero_iff_norm.mpr hx), rfl⟩
    rw [hf] at hm
    rw [← dist_eq_norm, ← f.dist_eq, f.apply_symm_apply, dist_comm, dist_zero_right]
    rcases hm with h | h
    · exact (hS _ h).le
    · exact (mem_sphere_zero_iff_norm.mp h).le
  let u : E3 := (3 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hu : ‖u‖ = 3 := by
    dsimp only [u]
    rw [norm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), OrthonormalBasis.norm_eq_one,
      mul_one]
  have he := antipodes_bound (f.symm 0) u hu (hb u hu) (hb (-u) ((norm_neg u).trans hu))
  exact (congrArg f he.symm).trans (f.apply_symm_apply 0)

set_option maxHeartbeats 400000 in
private lemma realize_inner {G : Subgroup O3} {S : Set E3} (hc : IsCompact S)
    (hb : ∀ x ∈ S, ‖x‖ < 3) (hs : ∀ A : O3, (∀ x ∈ S, A x ∈ S) ↔ A ∈ G) :
    IsSymmetryGroupOfCompact G := by
  have hpres (A : O3) (hA : A ∈ G) : ∀ x ∈ S ∪ sphere 0 3, A x ∈ S ∪ sphere 0 3 := by
    rintro x (hx | hx)
    · exact Or.inl ((hs A).mpr hA x hx)
    · exact Or.inr (mem_sphere_zero_iff_norm.mpr
        ((A.norm_map x).trans (mem_sphere_zero_iff_norm.mp hx)))
  refine ⟨S ∪ sphere 0 3, hc.union (isCompact_sphere _ _), fun f => ?_⟩
  constructor
  · intro hf
    let A := f.toRealLinearIsometryEquivOfMapZero (center_fixed hb f hf)
    refine ⟨A, (hs A).mp ?_, fun _ => rfl⟩
    intro x hx
    have hm : A x ∈ f '' (S ∪ sphere 0 3) := ⟨x, Or.inl hx, rfl⟩
    rw [hf] at hm
    rcases hm with h | h
    · exact h
    · have he := mem_sphere_zero_iff_norm.mp h
      rw [A.norm_map] at he
      exact ((hb x hx).ne he).elim
  · rintro ⟨A, hA, he⟩
    rw [show (⇑f : E3 → E3) = ⇑A from funext he]
    exact image_of_both (hpres A hA) (hpres A⁻¹ (G.inv_mem hA))

private lemma realize_axis {G : Subgroup O3} (h : AxisCase G) :
    IsSymmetryGroupOfCompact G := by
  obtain ⟨v, hv, h | h⟩ := h
  · apply realize_inner (Set.finite_singleton v).isCompact
    · intro x hx
      rw [Set.mem_singleton_iff.mp hx, hv]
      norm_num
    · intro A
      rw [h A]
      constructor
      · exact fun ha => Set.mem_singleton_iff.mp (ha v (Set.mem_singleton v))
      · intro e x hx
        rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff]
        exact e
  · apply realize_inner ((Set.finite_singleton (-v)).insert v).isCompact
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> simp only [norm_neg, hv] <;> norm_num
    · intro A
      rw [h A]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · exact fun ha => ha v (Or.inl rfl)
      · rintro e x (rfl | rfl)
        · exact e
        · rw [map_neg]
          rcases e with e | e
          · exact Or.inr (congrArg Neg.neg e)
          · exact Or.inl ((congrArg Neg.neg e).trans (neg_neg v))

private lemma realize_top : IsSymmetryGroupOfCompact ⊤ := by
  apply realize_inner (S := ∅) Set.finite_empty.isCompact
  · exact fun x hx => (Set.notMem_empty x hx).elim
  · intro A
    exact ⟨fun _ => Subgroup.mem_top A, fun _ x hx => (Set.notMem_empty x hx).elim⟩

/- The images of a basis give finitely many candidates. One further orbit
   rules out all the candidates outside the prescribed finite group. -/

private noncomputable def frame : OrthonormalBasis (Fin 3) ℝ E3 :=
  EuclideanSpace.basisFun (Fin 3) ℝ

private noncomputable def marks (G : Subgroup O3) : Set E3 :=
  Set.range (fun p : G × Fin 3 => (p.1.val) (frame p.2))

private lemma mark_norm {G : Subgroup O3} {x : E3} (hx : x ∈ marks G) : ‖x‖ = 1 := by
  obtain ⟨p, rfl⟩ := hx
  exact (p.1.val.norm_map _).trans (frame.norm_eq_one p.2)

private lemma candidates_finite {G : Subgroup O3} (h : (marks G).Finite) :
    {A : O3 | (∀ i, A (frame i) ∈ marks G) ∧ A ∉ G}.Finite := by
  let C := {A : O3 | (∀ i, A (frame i) ∈ marks G) ∧ A ∉ G}
  letI : Finite (marks G) := h.to_subtype
  let F : C → Fin 3 → marks G := fun A i => ⟨A.val (frame i), A.property.1 i⟩
  change Finite C
  apply Finite.of_injective F
  intro A B e
  apply Subtype.ext
  apply frame.toBasis.ext_linearIsometryEquiv
  intro i
  exact congrArg (fun z : marks G => z.val) (congrFun e i)

set_option maxHeartbeats 400000 in
private lemma separate_maps {ι : Type} [Finite ι] (A B : ι → O3) (hne : ∀ i, A i ≠ B i) :
    ∃ z : E3, ‖z‖ = 2 ∧ ∀ i, A i z ≠ B i z := by
  let P (i : ι) := LinearMap.ker
    ((A i).toLinearEquiv.toLinearMap - (B i).toLinearEquiv.toLinearMap)
  have hp (i : ι) : P i ≠ ⊤ := by
    intro ht
    apply hne i
    apply LinearIsometryEquiv.ext
    intro x
    have hx : x ∈ P i := by
      rw [ht]
      exact Submodule.mem_top
    have he : A i x - B i x = 0 := LinearMap.mem_ker.mp hx
    exact sub_eq_zero.mp he
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P hp
  have hdiff (i : ι) : A i x ≠ B i x := by
    intro he
    apply hx i
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr he)
  obtain ⟨u, hu, hd⟩ : ∃ u : E3, ‖u‖ = 1 ∧ ∀ i, A i u ≠ B i u := by
    by_cases hz : x = 0
    · refine ⟨frame 0, frame.norm_eq_one 0, fun i => ?_⟩
      exact (hdiff i (by rw [hz, map_zero, map_zero])).elim
    · refine ⟨NormedSpace.normalize x, NormedSpace.norm_normalize hz, fun i e => hdiff i ?_⟩
      calc
        A i x = A i (‖x‖ • NormedSpace.normalize x) := by rw [NormedSpace.norm_smul_normalize]
        _ = B i (‖x‖ • NormedSpace.normalize x) := by rw [map_smul, map_smul, e]
        _ = B i x := by rw [NormedSpace.norm_smul_normalize]
  refine ⟨(2 : ℝ) • u, ?_, fun i e => hd i ?_⟩
  · rw [norm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hu, mul_one]
  · rw [map_smul, map_smul] at e
    exact (smul_right_inj (by norm_num : (2 : ℝ) ≠ 0)).mp e

private lemma find_marker {G : Subgroup O3} [Finite G] (hm : (marks G).Finite) :
    ∃ z : E3, ‖z‖ = 2 ∧ ∀ A : O3, (∀ i, A (frame i) ∈ marks G) →
      (∃ B ∈ G, B z = A z) → A ∈ G := by
  let C := {A : O3 | (∀ i, A (frame i) ∈ marks G) ∧ A ∉ G}
  letI : Finite C := (candidates_finite hm).to_subtype
  have hn (p : C × G) : p.1.val ≠ p.2.val := by
    intro e
    exact p.1.property.2 (e.symm ▸ p.2.property)
  obtain ⟨z, hz, hd⟩ := separate_maps (fun p : C × G => p.1.val) (fun p => p.2.val) hn
  refine ⟨z, hz, ?_⟩
  rintro A hA ⟨B, hB, e⟩
  by_contra ha
  exact hd (⟨A, hA, ha⟩, ⟨B, hB⟩) e.symm

set_option maxHeartbeats 400000 in
private lemma realize_finite {G : Subgroup O3} (hf : (G : Set O3).Finite) :
    IsSymmetryGroupOfCompact G := by
  letI : Finite G := hf.to_subtype
  have hm : (marks G).Finite := Set.finite_range (fun p : G × Fin 3 => p.1.val (frame p.2))
  obtain ⟨z, hz, test⟩ := find_marker hm
  let T := Set.range (fun B : G => B.val z)
  have ht : T.Finite := Set.finite_range (fun B : G => B.val z)
  have ht₂ {x : E3} (hx : x ∈ T) : ‖x‖ = 2 := by
    obtain ⟨B, rfl⟩ := hx
    exact (B.val.norm_map z).trans hz
  apply realize_inner (hm.union ht).isCompact
  · rintro x (hx | hx)
    · rw [mark_norm hx]
      norm_num
    · rw [ht₂ hx]
      norm_num
  intro A
  constructor
  · intro h
    apply test A
    · intro i
      have hi : frame i ∈ marks G := ⟨(⟨1, G.one_mem⟩, i), rfl⟩
      rcases h (frame i) (Or.inl hi) with h₁ | h₂
      · exact h₁
      · have e := ht₂ h₂
        rw [A.norm_map, frame.norm_eq_one] at e
        norm_num at e
    · have hi : z ∈ T := ⟨⟨1, G.one_mem⟩, rfl⟩
      rcases h z (Or.inr hi) with h₁ | h₂
      · have e := mark_norm h₁
        rw [A.norm_map, hz] at e
        norm_num at e
      · obtain ⟨B, e⟩ := h₂
        exact ⟨B.val, B.property, e⟩
  · rintro hA x (hx | hx)
    · obtain ⟨p, rfl⟩ := hx
      exact Or.inl ⟨(⟨A * p.1.val, G.mul_mem hA p.1.property⟩, p.2), rfl⟩
    · obtain ⟨B, rfl⟩ := hx
      exact Or.inr ⟨⟨A * B.val, G.mul_mem hA B.property⟩, rfl⟩

private lemma realize {G : Subgroup O3}
    (h : (G : Set O3).Finite ∨ G = ⊤ ∨ AxisCase G) : IsSymmetryGroupOfCompact G := by
  rcases h with hf | rfl | ha
  · exact realize_finite hf
  · exact realize_top
  · exact realize_axis ha

/- An infinitesimal motion obtained from an infinite subgroup. -/

private abbrev Op := E3 →L[ℝ] E3

private noncomputable def opOf (A : O3) : Op :=
  A.toLinearIsometry.toContinuousLinearMap

private noncomputable def step (A : O3) : Op :=
  NormedSpace.normalize (opOf A - opOf 1)

private lemma step_apply (A : O3) (x : E3) :
    step A x = ‖opOf A - opOf 1‖⁻¹ • (A x - x) := rfl

private lemma step_norm {A : O3} (ha : A ≠ 1) : ‖step A‖ = 1 := by
  apply NormedSpace.norm_normalize
  intro h
  have he : opOf A = opOf 1 := sub_eq_zero.mp h
  apply ha
  exact LinearIsometryEquiv.ext (fun x => congrArg (fun T : Op => T x) he)

private lemma point_limit {T : ℕ → Op} {L : Op} (h : Tendsto T atTop (𝓝 L)) (x : E3) :
    Tendsto (fun n => T n x) atTop (𝓝 (L x)) := by
  have hc : Continuous (fun U : Op => U x) :=
    Continuous.clm_apply (f := fun U : Op => U) (g := fun _ => x) continuous_id continuous_const
  exact (hc.tendsto L).comp h

private lemma ratios_limit {b : ℕ → O3} {L : Op}
    (hb : Tendsto (fun n => opOf (b n)) atTop (𝓝 L)) (x : E3) :
    Tendsto (fun n => (b n).symm (b (n + 1) x)) atTop (𝓝 x) := by
  have ht : Tendsto (fun n => b n x) atTop (𝓝 (L x)) := point_limit hb x
  have hd := (ht.comp (tendsto_add_atTop_nat 1)).dist ht
  rw [dist_self] at hd
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine Tendsto.congr ?_ hd
  intro n
  change dist (b (n + 1) x) (b n x) = dist ((b n).symm (b (n + 1) x)) x
  rw [← (b n).dist_map ((b n).symm (b (n + 1) x)) x, (b n).apply_symm_apply]

set_option maxHeartbeats 400000 in
private lemma near_identity {G : Subgroup O3} (hi : (G : Set O3).Infinite) :
    ∃ a : ℕ → O3, (∀ n, a n ∈ G) ∧ (∀ n, a n ≠ 1) ∧
      ∀ x : E3, Tendsto (fun n => a n x) atTop (𝓝 x) := by
  let u := hi.natEmbedding (G : Set O3)
  let f (n : ℕ) : O3 := (u n).val
  have hf (n : ℕ) : opOf (f n) ∈ sphere (0 : Op) 1 :=
    mem_sphere_zero_iff_norm.mpr (f n).toLinearIsometry.norm_toContinuousLinearMap
  obtain ⟨L, _, φ, hφ, hl⟩ := (isCompact_sphere (0 : Op) 1).tendsto_subseq
    (x := fun n => opOf (f n)) hf
  let b (n : ℕ) := f (φ n)
  have hb (n : ℕ) : b n ∈ G := (u (φ n)).property
  have hinj : Function.Injective b := by
    intro i j he
    exact hφ.injective (u.injective (Subtype.ext he))
  refine ⟨fun n => (b n)⁻¹ * b (n + 1), fun n => G.mul_mem (G.inv_mem (hb n)) (hb (n + 1)),
    ?_, ratios_limit (b := b) (L := L) hl⟩
  intro n he
  change (b n)⁻¹ * b (n + 1) = 1 at he
  have eq : b n = b (n + 1) := by
    calc
      b n = b n * ((b n)⁻¹ * b (n + 1)) := by rw [he, mul_one]
      _ = b (n + 1) := mul_inv_cancel_left _ _
  have := hinj eq
  omega

private structure Motion (G : Subgroup O3) where
  a : ℕ → O3
  mem : ∀ n, a n ∈ G
  X : Op
  ne : X ≠ 0
  lim : ∀ x : E3, Tendsto (fun n => a n x) atTop (𝓝 x)
  vel : ∀ x : E3, Tendsto (fun n => step (a n) x) atTop (𝓝 (X x))

set_option maxHeartbeats 400000 in
private lemma get_motion {G : Subgroup O3} (hi : (G : Set O3).Infinite) :
    Nonempty (Motion G) := by
  obtain ⟨a, ha, hne, ht⟩ := near_identity hi
  have hs (n : ℕ) : step (a n) ∈ sphere (0 : Op) 1 :=
    mem_sphere_zero_iff_norm.mpr (step_norm (hne n))
  obtain ⟨X, hx, φ, hφ, hd⟩ := (isCompact_sphere (0 : Op) 1).tendsto_subseq
    (x := fun n => step (a n)) hs
  have hX : X ≠ 0 := by
    have h := mem_sphere_zero_iff_norm.mp hx
    intro e
    rw [e, norm_zero] at h
    norm_num at h
  exact ⟨⟨fun n => a (φ n), fun n => ha (φ n), X, hX,
    fun x => (ht x).comp hφ.tendsto_atTop, fun x => point_limit hd x⟩⟩

private lemma step_skew (A : O3) (x y : E3) :
    ⟪step A x, A y⟫_ℝ = -⟪x, step A y⟫_ℝ := by
  rw [step_apply, step_apply, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, A.inner_map_map]
  ring

variable {G : Subgroup O3}

private lemma Motion.skew (m : Motion G) (x y : E3) :
    ⟪m.X x, y⟫_ℝ = -⟪x, m.X y⟫_ℝ := by
  have h₁ : Tendsto (fun n => ⟪step (m.a n) x, m.a n y⟫_ℝ) atTop (𝓝 ⟪m.X x, y⟫_ℝ) :=
    (m.vel x).inner (𝕜 := ℝ) (m.lim y)
  have h₂ : Tendsto (fun n => ⟪x, step (m.a n) y⟫_ℝ) atTop (𝓝 ⟪x, m.X y⟫_ℝ) :=
    tendsto_const_nhds.inner (𝕜 := ℝ) (m.vel y)
  exact tendsto_nhds_unique_of_eventuallyEq h₁ h₂.neg
    (Eventually.of_forall fun n => step_skew (m.a n) x y)

private lemma Motion.diag (m : Motion G) (x : E3) : ⟪m.X x, x⟫_ℝ = 0 := by
  have h := m.skew x x
  rw [real_inner_comm (m.X x) x] at h
  linarith

private lemma Motion.fixed (m : Motion G) {x : E3} (h : ∀ᶠ n in atTop, m.a n x = x) :
    m.X x = 0 := by
  refine tendsto_nhds_unique_of_eventuallyEq (m.vel x) tendsto_const_nhds ?_
  filter_upwards [h] with n hn
  change step (m.a n) x = 0
  rw [step_apply, hn, sub_self, smul_zero]

private lemma Motion.one_side (m : Motion G) {x y : E3}
    (h : ∀ᶠ n in atTop, ⟪m.a n x, y⟫_ℝ ≤ ⟪x, y⟫_ℝ) : ⟪m.X x, y⟫_ℝ ≤ 0 := by
  have ht : Tendsto (fun n => ⟪step (m.a n) x, y⟫_ℝ) atTop (𝓝 ⟪m.X x, y⟫_ℝ) :=
    (m.vel x).inner (𝕜 := ℝ) tendsto_const_nhds
  apply le_of_tendsto ht
  filter_upwards [h] with n hn
  rw [step_apply, real_inner_smul_left, inner_sub_left]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (sub_nonpos.mpr hn)

private def MaxPair (m : Motion G) (x y : E3) : Prop :=
  (∀ᶠ n in atTop, ⟪m.a n x, y⟫_ℝ ≤ ⟪x, y⟫_ℝ) ∧
  (∀ᶠ n in atTop, ⟪(m.a n).symm x, y⟫_ℝ ≤ ⟪x, y⟫_ℝ)

private lemma Motion.stationary (m : Motion G) {x y : E3} (h : MaxPair m x y) :
    ⟪m.X x, y⟫_ℝ = 0 := by
  have h₁ := m.one_side h.1
  have h₂ : ⟪m.X y, x⟫_ℝ ≤ 0 := by
    apply m.one_side
    filter_upwards [h.2] with n hn
    rw [(m.a n).inner_map_eq_flip, real_inner_comm ((m.a n).symm x) y,
      real_inner_comm x y]
    exact hn
  rw [real_inner_comm x (m.X y)] at h₂
  linarith [m.skew x y]

/- Two independent vectors have a one-dimensional common perpendicular. -/

private noncomputable abbrev planeOf (x y : E3) := Submodule.span ℝ ({x, y} : Set E3)

private lemma plane_left (x y : E3) : x ∈ planeOf x y :=
  Submodule.subset_span (Set.mem_insert x {y})

private lemma plane_right (x y : E3) : y ∈ planeOf x y :=
  Submodule.subset_span (Set.mem_insert_of_mem x (Set.mem_singleton y))

private lemma two_dims {P : Submodule ℝ E3} {x y : E3} (hx : x ≠ 0)
    (hy : y ∉ Submodule.span ℝ {x}) (h₁ : x ∈ P) (h₂ : y ∈ P) :
    1 < Module.finrank ℝ P := by
  have hlt : Submodule.span ℝ {x} < P :=
    lt_of_le_not_ge ((Submodule.span_singleton_le_iff_mem x P).mpr h₁) (fun h => hy (h h₂))
  have h := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_span_singleton hx] at h
  exact h

private lemma perp_plane {x y u : E3} (h₁ : ⟪u, x⟫_ℝ = 0) (h₂ : ⟪u, y⟫_ℝ = 0) :
    u ∈ (planeOf x y)ᗮ := by
  apply ((planeOf x y).mem_orthogonal' u).mpr
  intro z hz
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hz
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h₁, h₂, mul_zero,
    mul_zero, add_zero]

private lemma perp_multiple {x y u w : E3} (hx : x ≠ 0) (hy : y ∉ Submodule.span ℝ {x})
    (hu : u ≠ 0) (h₁ : u ∈ (planeOf x y)ᗮ) (h₂ : w ∈ (planeOf x y)ᗮ) :
    w ∈ Submodule.span ℝ {u} := by
  by_contra hn
  have d₁ := two_dims hx hy (plane_left x y) (plane_right x y)
  have d₂ := two_dims hu hn h₁ h₂
  have d₃ := (planeOf x y).finrank_add_finrank_orthogonal
  have d : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  omega

private lemma Motion.ker_perp (m : Motion G) {v : E3} (hv : m.X v = 0) (w : E3) :
    ⟪m.X w, v⟫_ℝ = 0 := by
  rw [m.skew, hv, inner_zero_right, neg_zero]

private lemma Motion.ker_line (m : Motion G) {v w : E3} (hv : v ≠ 0)
    (h₁ : m.X v = 0) (h₂ : m.X w = 0) : w ∈ Submodule.span ℝ {v} := by
  by_contra hw
  obtain ⟨z, hz⟩ := ContinuousLinearMap.exists_ne_zero m.ne
  have hp (t : E3) : m.X t ∈ (planeOf v w)ᗮ :=
    perp_plane (m.ker_perp h₁ t) (m.ker_perp h₂ t)
  have hm := perp_multiple hv hw hz (hp z) (hp (m.X z))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
  have h := m.skew (m.X z) z
  rw [← hc, real_inner_smul_left, m.diag, mul_zero] at h
  linarith [real_inner_self_pos.mpr hz]

private lemma sign_of_equal_norm {x y : E3} (hx : x ≠ 0) (hy : y ∈ Submodule.span ℝ {x})
    (hn : ‖y‖ = ‖x‖) : y = x ∨ y = -x := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [norm_smul, Real.norm_eq_abs] at hn
  have he : |c| = 1 := mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) (hn.trans (one_mul _).symm)
  rcases eq_or_eq_neg_of_abs_eq he with h | h
  · exact Or.inl (by rw [h, one_smul])
  · exact Or.inr (by rw [h, neg_one_smul])

private lemma antipodal_max {x : E3} (A : O3) (h : ⟪A x, -x⟫_ℝ ≤ ⟪x, -x⟫_ℝ) :
    A x = x := by
  rw [inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq] at h
  have he := norm_sub_sq_real (A x) x
  rw [A.norm_map] at he
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply (sq_nonpos_iff ‖A x - x‖).mp
  linarith only [h, he]

private lemma distinct_norm_ne {x y : E3} (hn : ‖y‖ = ‖x‖) (hne : y ≠ x) : x ≠ 0 := by
  intro e
  rw [e, norm_zero] at hn
  exact hne ((norm_eq_zero.mp hn).trans e.symm)

private lemma Motion.perp_left (m : Motion G) {x y : E3} (h : MaxPair m x y) :
    m.X x ∈ (planeOf x y)ᗮ :=
  perp_plane (m.diag x) (m.stationary h)

private lemma Motion.perp_right (m : Motion G) {x y : E3} (h : MaxPair m x y) :
    m.X y ∈ (planeOf x y)ᗮ := by
  refine perp_plane ?_ (m.diag y)
  rw [real_inner_comm x (m.X y)]
  linarith [m.stationary h, m.skew x y]

/- At a maximum the plane of the two vectors contains a nonzero kernel vector.
   This also covers antipodal points, where the maximizing point is fixed. -/
private lemma Motion.kernel_in_plane (m : Motion G) {x y : E3}
    (hn : ‖y‖ = ‖x‖) (hne : y ≠ x) (h : MaxPair m x y) :
    ∃ v ∈ planeOf x y, v ≠ 0 ∧ m.X v = 0 := by
  have hx := distinct_norm_ne hn hne
  by_cases hz : m.X x = 0
  · exact ⟨x, plane_left _ _, hx, hz⟩
  have hy : y ∉ Submodule.span ℝ {x} := by
    intro he
    have e := (sign_of_equal_norm hx he hn).resolve_left hne
    apply hz
    apply m.fixed
    filter_upwards [h.1] with n hh
    rw [e] at hh
    exact antipodal_max _ hh
  have hm := perp_multiple hx hy hz (m.perp_left h) (m.perp_right h)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
  refine ⟨y - c • x, (planeOf x y).sub_mem (plane_right _ _)
    ((planeOf x y).smul_mem c (plane_left _ _)), ?_, ?_⟩
  · intro e
    exact hy (Submodule.mem_span_singleton.mpr ⟨c, (sub_eq_zero.mp e).symm⟩)
  · rw [map_sub, map_smul, hc, sub_self]

private lemma Motion.on_plane (m : Motion G) {x y : E3} (h : MaxPair m x y)
    {u : E3} (hu : u ∈ planeOf x y) : m.X u ∈ (planeOf x y)ᗮ := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hu
  rw [map_add, map_smul, map_smul]
  exact ((planeOf x y)ᗮ).add_mem (((planeOf x y)ᗮ).smul_mem a (m.perp_left h))
    (((planeOf x y)ᗮ).smul_mem b (m.perp_right h))

private lemma Motion.entire_kernel (m : Motion G) {x y v : E3}
    (hn : ‖y‖ = ‖x‖) (hne : y ≠ x) (h : MaxPair m x y) (hv : m.X v = 0) :
    v ∈ planeOf x y := by
  obtain ⟨w, hw, hw₀, hwX⟩ := m.kernel_in_plane hn hne h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (m.ker_line hw₀ hwX hv)
  rw [← hc]
  exact (planeOf x y).smul_mem c hw

/- Maximize against a missing point on the same sphere. -/

private lemma sphere_max {S : Set E3} (hc : IsCompact S) {z y : E3}
    (hz : z ∈ S) (hn : ‖y‖ = ‖z‖) (hy : y ∉ S) :
    ∃ x ∈ S, ‖y‖ = ‖x‖ ∧ y ≠ x ∧
      ∀ A : O3, (∀ w ∈ S, A w ∈ S) → ⟪A x, y⟫_ℝ ≤ ⟪x, y⟫_ℝ := by
  have hcompact : IsCompact (S ∩ sphere 0 ‖y‖) := hc.inter_right isClosed_sphere
  have hne : (S ∩ sphere 0 ‖y‖).Nonempty :=
    ⟨z, hz, mem_sphere_zero_iff_norm.mpr hn.symm⟩
  have hcont : Continuous (fun w : E3 => ⟪w, y⟫_ℝ) :=
    continuous_id.inner (𝕜 := ℝ) continuous_const
  obtain ⟨x, hx, hmax⟩ := hcompact.exists_isMaxOn hne hcont.continuousOn
  have he : ‖x‖ = ‖y‖ := mem_sphere_zero_iff_norm.mp hx.2
  refine ⟨x, hx.1, he.symm, fun e => hy (e.symm ▸ hx.1), ?_⟩
  intro A hA
  exact (isMaxOn_iff.mp hmax) (A x)
    ⟨hA _ hx.1, mem_sphere_zero_iff_norm.mpr ((A.norm_map x).trans he)⟩

private lemma missing_point {K : Set E3} (hs : ∀ A : O3, A '' K = K ↔ A ∈ G)
    (hp : G ≠ ⊤) : ∃ z ∈ K, ∃ y : E3, ‖y‖ = ‖z‖ ∧ y ∉ K := by
  by_contra h
  have hall (A : O3) (z : E3) (hz : z ∈ K) : A z ∈ K := by
    by_contra hy
    exact h ⟨z, hz, A z, A.norm_map z, hy⟩
  apply hp
  apply G.eq_top_iff'.mpr
  intro A
  exact (hs A).mp (image_of_both (hall A) (hall A.symm))

private lemma translated_bound {x y : E3}
    (hm : ∀ B : O3, B ∈ G → ⟪B x, y⟫_ℝ ≤ ⟪x, y⟫_ℝ)
    {A B : O3} (ha : A ∈ G) (hb : B ∈ G) :
    ⟪B (A x), A y⟫_ℝ ≤ ⟪A x, A y⟫_ℝ := by
  have h := hm (A⁻¹ * (B * A)) (G.mul_mem (G.inv_mem ha) (G.mul_mem hb ha))
  change ⟪A.symm (B (A x)), y⟫_ℝ ≤ ⟪x, y⟫_ℝ at h
  rw [← A.inner_map_map (A.symm (B (A x))) y, A.apply_symm_apply] at h
  rw [A.inner_map_map]
  exact h

private lemma Motion.max_translates (m : Motion G) {x y : E3}
    (hm : ∀ B : O3, B ∈ G → ⟪B x, y⟫_ℝ ≤ ⟪x, y⟫_ℝ)
    {A : O3} (ha : A ∈ G) : MaxPair m (A x) (A y) :=
  ⟨Eventually.of_forall fun n => translated_bound hm ha (m.mem n),
   Eventually.of_forall fun n => translated_bound hm ha (G.inv_mem (m.mem n))⟩

set_option maxHeartbeats 400000 in
private lemma Motion.orbit_plane (m : Motion G) {x y v : E3}
    (hn : ‖y‖ = ‖x‖) (hne : y ≠ x)
    (hm : ∀ B : O3, B ∈ G → ⟪B x, y⟫_ℝ ≤ ⟪x, y⟫_ℝ)
    (hv : m.X v = 0) {A : O3} (ha : A ∈ G) : A v ∈ planeOf x y := by
  have hn' : ‖A.symm y‖ = ‖A.symm x‖ := by rw [A.symm.norm_map, A.symm.norm_map, hn]
  have hp := m.entire_kernel hn' (A.symm.map_ne hne)
    (m.max_translates hm (G.inv_mem ha)) hv
  obtain ⟨a, b, e⟩ := Submodule.mem_span_pair.mp hp
  apply Submodule.mem_span_pair.mpr
  refine ⟨a, b, ?_⟩
  rw [← e, map_add, map_smul, map_smul, A.apply_symm_apply, A.apply_symm_apply]

set_option maxHeartbeats 400000 in
private lemma Motion.orbit_kernel (m : Motion G) {x y v : E3}
    (hn : ‖y‖ = ‖x‖) (hne : y ≠ x)
    (hm : ∀ B : O3, B ∈ G → ⟪B x, y⟫_ℝ ≤ ⟪x, y⟫_ℝ)
    (hv : m.X v = 0) {A : O3} (ha : A ∈ G) : m.X (A v) = 0 := by
  have hA := m.orbit_plane hn hne hm hv ha
  have hp : m.X (A v) ∈ planeOf x y := by
    apply (planeOf x y).closed_of_finiteDimensional.mem_of_tendsto (m.vel (A v))
    apply Eventually.of_forall
    intro n
    have hB := m.orbit_plane hn hne hm hv (G.mul_mem (m.mem n) ha)
    rw [step_apply]
    exact (planeOf x y).smul_mem _ ((planeOf x y).sub_mem hB hA)
  have hmax : MaxPair m x y := m.max_translates hm G.one_mem
  have ho := m.on_plane hmax hA
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (Submodule.inner_right_of_mem_orthogonal hp ho)

private lemma Motion.axis (m : Motion G) {K : Set E3} (hc : IsCompact K)
    (hs : ∀ A : O3, A '' K = K ↔ A ∈ G) (hp : G ≠ ⊤) :
    ∃ v : E3, ‖v‖ = 1 ∧ m.X v = 0 ∧ ∀ A ∈ G, A v = v ∨ A v = -v := by
  obtain ⟨z, hz, y, hny, hy⟩ := missing_point hs hp
  obtain ⟨x, _, hn, hne, ht⟩ := sphere_max hc hz hny hy
  have hm (B : O3) (hb : B ∈ G) : ⟪B x, y⟫_ℝ ≤ ⟪x, y⟫_ℝ :=
    ht B (fun _ hw => moves_into hs hb hw)
  have hmax : MaxPair m x y := m.max_translates hm G.one_mem
  obtain ⟨w, _, hw, hwX⟩ := m.kernel_in_plane hn hne hmax
  let v := NormedSpace.normalize w
  have hv : ‖v‖ = 1 := NormedSpace.norm_normalize hw
  have hvX : m.X v = 0 := by
    change m.X (‖w‖⁻¹ • w) = 0
    rw [map_smul, hwX, smul_zero]
  have hv₀ : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  refine ⟨v, hv, hvX, fun A ha => ?_⟩
  have hA := m.orbit_kernel hn hne hm hvX ha
  exact sign_of_equal_norm hv₀ (m.ker_line hv₀ hvX hA) (A.norm_map v)

/- Translate a section of fixed height so that its center is zero. -/

private noncomputable def sectionAt (K : Set E3) (v : E3) (t : ℝ) : Set E3 :=
  ((fun w => w - t • v) '' K) ∩ {w | ⟪v, w⟫_ℝ = 0}

private lemma section_compact {K : Set E3} (hc : IsCompact K) (v : E3) (t : ℝ) :
    IsCompact (sectionAt K v t) := by
  have ht : Continuous (fun w : E3 => w - t • v) := continuous_id.sub continuous_const
  have hv : Continuous (fun w : E3 => ⟪v, w⟫_ℝ) :=
    continuous_const.inner (𝕜 := ℝ) continuous_id
  exact (hc.image ht).inter_right (isClosed_eq hv continuous_const)

private lemma fixed_inner {A : O3} {v : E3} (ha : A v = v) (x : E3) :
    ⟪v, A x⟫_ℝ = ⟪v, x⟫_ℝ := by
  have h := A.inner_map_map v x
  rw [ha] at h
  exact h

private lemma fixed_shift {A : O3} {v : E3} (ha : A v = v) (t : ℝ) (x : E3) :
    A (x - t • v) = A x - t • v := by
  rw [map_sub, map_smul, ha]

private lemma fixed_inverse {A : O3} {v : E3} (ha : A v = v) : A.symm v = v :=
  A.symm_apply_eq.mpr ha.symm

private lemma section_preserved {K : Set E3} (hs : ∀ A : O3, A '' K = K ↔ A ∈ G)
    {A : O3} {v : E3} (hA : A ∈ G) (ha : A v = v) (t : ℝ) :
    ∀ x ∈ sectionAt K v t, A x ∈ sectionAt K v t := by
  intro x hx
  obtain ⟨⟨w, hw, he⟩, ho⟩ := hx
  refine ⟨⟨A w, moves_into hs hA hw, ?_⟩, (fixed_inner ha x).trans ho⟩
  change w - t • v = x at he
  rw [← he]
  exact (fixed_shift ha t w).symm

private lemma Motion.eventually_fixed (m : Motion G) {v : E3} (hv : ‖v‖ = 1)
    (hline : ∀ A ∈ G, A v = v ∨ A v = -v) : ∀ᶠ n in atTop, m.a n v = v := by
  have hne : v ≠ -v := by
    intro he
    have h := congrArg (fun x : E3 => ⟪v, x⟫_ℝ) he
    change ⟪v, v⟫_ℝ = ⟪v, -v⟫_ℝ at h
    rw [inner_neg_right, real_inner_self_eq_norm_sq, hv] at h
    norm_num at h
  filter_upwards [(m.lim v).eventually_ne hne] with n hn
  exact (hline _ (m.mem n)).resolve_right hn

set_option maxHeartbeats 400000 in
private lemma Motion.full_section (m : Motion G) {K : Set E3} (hc : IsCompact K)
    (hs : ∀ A : O3, A '' K = K ↔ A ∈ G) {v : E3} (hv : ‖v‖ = 1)
    (hk : m.X v = 0) (hf : ∀ᶠ n in atTop, m.a n v = v)
    {t : ℝ} {z y : E3} (hz : z ∈ sectionAt K v t) (hn : ‖y‖ = ‖z‖)
    (hy : ⟪v, y⟫_ℝ = 0) : y ∈ sectionAt K v t := by
  by_contra h
  obtain ⟨x, hx, hn', hne, hmax⟩ := sphere_max (section_compact hc v t) hz hn h
  have hp : MaxPair m x y := by
    constructor
    · filter_upwards [hf] with n en
      exact hmax (m.a n) (section_preserved hs (m.mem n) en t)
    · filter_upwards [hf] with n en
      exact hmax (m.a n).symm
        (section_preserved hs (A := (m.a n).symm) (G.inv_mem (m.mem n)) (fixed_inverse en) t)
  have hm := m.entire_kernel hn' hne hp hk
  have ho : v ∈ (planeOf x y)ᗮ := perp_plane hx.2 hy
  have e : ⟪v, v⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hm ho
  rw [real_inner_self_eq_norm_sq, hv] at e
  norm_num at e

private lemma Motion.maps_fixed (m : Motion G) {K : Set E3} (hc : IsCompact K)
    (hs : ∀ A : O3, A '' K = K ↔ A ∈ G) {v : E3} (hv : ‖v‖ = 1)
    (hk : m.X v = 0) (hf : ∀ᶠ n in atTop, m.a n v = v)
    {A : O3} (ha : A v = v) : ∀ z ∈ K, A z ∈ K := by
  intro z hz
  let t := ⟪v, z⟫_ℝ
  have he : ⟪v, z - t • v⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
    dsimp only [t]
    ring
  have hz' : z - t • v ∈ sectionAt K v t := ⟨⟨z, hz, rfl⟩, he⟩
  have hm := m.full_section hc hs hv hk hf hz' (A.norm_map (z - t • v))
    ((fixed_inner ha (z - t • v)).trans he)
  rw [fixed_shift ha] at hm
  obtain ⟨w, hw, ew⟩ := hm.1
  change w - t • v = A z - t • v at ew
  exact (sub_left_inj.mp ew) ▸ hw

private lemma sandwich {v : E3} (hv : ‖v‖ = 1)
    (lo : ∀ A : O3, A v = v → A ∈ G)
    (hi : ∀ A ∈ G, A v = v ∨ A v = -v) : AxisCase G := by
  refine ⟨v, hv, ?_⟩
  by_cases h : ∃ B ∈ G, B v = -v
  · obtain ⟨B, hb, he⟩ := h
    right
    intro A
    refine ⟨hi A, ?_⟩
    rintro (hA | hA)
    · exact lo A hA
    · apply (G.mul_mem_cancel_left (G.inv_mem hb)).mp
      apply lo
      change B.symm (A v) = v
      exact B.symm_apply_eq.mpr (hA.trans he.symm)
  · left
    intro A
    exact ⟨fun ha => (hi A ha).resolve_right (fun e => h ⟨A, ha, e⟩), lo A⟩

private lemma classify (h : IsOrthogonalSymmetryGroupOfCompact G) :
    (G : Set O3).Finite ∨ G = ⊤ ∨ AxisCase G := by
  by_cases hf : (G : Set O3).Finite
  · exact Or.inl hf
  right
  by_cases ht : G = ⊤
  · exact Or.inl ht
  right
  obtain ⟨K, hc, hs⟩ := h
  obtain ⟨m⟩ := get_motion (G := G) hf
  obtain ⟨v, hv, hk, hi⟩ := m.axis hc hs ht
  have he := m.eventually_fixed hv hi
  refine sandwich hv ?_ hi
  intro A ha
  exact (hs A).mp (image_of_both (m.maps_fixed hc hs hv hk he ha)
    (m.maps_fixed hc hs hv hk he (fixed_inverse ha)))

theorem main_proof : ∀ G : Subgroup O3,
    [IsSymmetryGroupOfCompact G,
      IsOrthogonalSymmetryGroupOfCompact G,
      (G : Set O3).Finite ∨ G = ⊤ ∨
        ∃ v : E3, ‖v‖ = 1 ∧
          ((∀ A : O3, A ∈ G ↔ A v = v) ∨ (∀ A : O3, A ∈ G ↔ (A v = v ∨ A v = -v)))].TFAE := by
  intro G
  rw [List.tfae_cons_cons, List.tfae_cons_cons]
  exact ⟨⟨restrict_symmetries, fun h => realize (classify h)⟩,
    ⟨classify, fun h => restrict_symmetries (realize h)⟩, List.tfae_singleton _⟩

end OMA.S_mo_412537_c2
theorem OMA.solution : type_of% @OMA.S_mo_412537_c2.main := OMA.S_mo_412537_c2.main_proof
