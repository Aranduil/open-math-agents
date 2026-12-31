import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R2

-- Step wp-hodge-conjecture.R2.H3.R1.H2.R2.H2
-- Credit: @PythonProgrammer77

noncomputable section
open OMA.S_wp_hodge_conjecture Set Filter
open scoped Classical BigOperators Topology

section BarycentricSubdivision

private lemma stdSimplex_map_val_apply {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y) (x : ↥(_root_.stdSimplex ℝ X)) (l : Y) :
    (_root_.stdSimplex.map f x).val l = ∑ j : X, if f j = l then x.val j else 0 := by
  change (Finsupp.mapDomain f (Finsupp.equivFunOnFinite.symm x.val)) l = _
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Finsupp.single_apply]

private lemma skip_val {m : ℕ} (a : Fin (m + 1)) (u : Fin m) :
    (a.succAbove u).val = if u.val < a.val then u.val else u.val + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split <;> rfl

/-- Standard vertices of `BarySimplex k`. -/
private def idVerts (k : ℕ) : Fin (k + 1) → BarySimplex k :=
  fun i => ⟨Pi.single i (1 : ℝ),
    ⟨fun j => by by_cases h : j = i <;> simp [h],
     by simp [Pi.single_apply]⟩⟩

/-- Affine map determined by a tuple of vertices in `BarySimplex d`. -/
private def affFun {k d : ℕ} (v : Fin (k + 1) → BarySimplex d) (t : BarySimplex k) :
    BarySimplex d :=
  ⟨fun j => ∑ i : Fin (k + 1), t.val i * (v i).val j,
    ⟨fun j => Finset.sum_nonneg fun i _ => mul_nonneg (t.property.1 i) ((v i).property.1 j),
     by
       rw [Finset.sum_comm]
       have h1 : ∀ i : Fin (k + 1), (∑ j : Fin (d + 1), t.val i * (v i).val j) = t.val i := fun i => by
         rw [← Finset.mul_sum, (v i).property.2, mul_one]
       simp_rw [h1]
       exact t.property.2⟩⟩

private def affSimp {k d : ℕ} (v : Fin (k + 1) → BarySimplex d) : Simplex k (BarySimplex d) :=
  ⟨affFun v, Continuous.subtype_mk
    (continuous_pi fun _j => continuous_finsetSum Finset.univ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).mul continuous_const) _⟩

private lemma affFun_idVerts {k : ℕ} (t : BarySimplex k) : affFun (idVerts k) t = t := by
  apply Subtype.ext; funext j
  change (∑ i : Fin (k + 1), t.val i * Pi.single (M := fun _ : Fin (k + 1) => ℝ) i (1 : ℝ) j) = t.val j
  rw [Finset.sum_eq_single j]
  · simp [Pi.single_eq_same]
  · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma affSimp_idVerts (k : ℕ) : affSimp (idVerts k) = ContinuousMap.id _ := by
  ext t j; exact congrArg (fun x : BarySimplex k => x.val j) (affFun_idVerts t)

private lemma affFun_vertex {k d : ℕ} (v : Fin (k + 1) → BarySimplex d) (i : Fin (k + 1)) :
    affFun v (idVerts k i) = v i := by
  apply Subtype.ext; funext j
  change (∑ r : Fin (k + 1), Pi.single (M := fun _ : Fin (k + 1) => ℝ) i (1 : ℝ) r * (v r).val j) = (v i).val j
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_eq_same]
  · intro r _ hri; simp [Pi.single_eq_of_ne hri]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma simplexFace_affSimp {k d : ℕ} (v : Fin (k + 2) → BarySimplex d) (a : Fin (k + 2)) :
    simplexFace (affSimp v) a = affSimp (v ∘ a.succAbove) := by
  ext t j
  change (∑ l : Fin (k + 2), (_root_.stdSimplex.map a.succAbove t).val l * (v l).val j) =
    ∑ r : Fin (k + 1), t.val r * (v (a.succAbove r)).val j
  simp_rw [stdSimplex_map_val_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (a.succAbove r)]
  · simp
  · intro l _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- An affine map between standard simplices commutes with finite convex combinations. -/
private def IsAffSimpMap {d₁ d₂ : ℕ} (φ : BarySimplex d₁ → BarySimplex d₂) : Prop :=
  ∀ {k : ℕ} (v : Fin (k + 1) → BarySimplex d₁) (t : BarySimplex k),
    φ (affFun v t) = affFun (φ ∘ v) t

private lemma isAffSimpMap_affFun {k d : ℕ} (u : Fin (k + 1) → BarySimplex d) :
    IsAffSimpMap (affFun u) := by
  intro m v t
  apply Subtype.ext; funext j
  change (∑ r : Fin (k + 1), (∑ i : Fin (m + 1), t.val i * (v i).val r) * (u r).val j) =
    ∑ i : Fin (m + 1), t.val i * (∑ r : Fin (k + 1), (v i).val r * (u r).val j)
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private lemma isAffSimpMap_stdSimplexMap {d₁ d₂ : ℕ} (f : Fin (d₁ + 1) → Fin (d₂ + 1)) :
    IsAffSimpMap (_root_.stdSimplex.map f) := by
  intro k v t
  apply Subtype.ext; funext j
  rw [stdSimplex_map_val_apply]
  trans (∑ l : Fin (d₁ + 1), ∑ i : Fin (k + 1), t.val i * (if f l = j then (v i).val l else 0))
  · refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : f l = j
    · simp only [h, ↓reduceIte]; rfl
    · simp only [h, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [Function.comp_apply]
    rw [← Finset.mul_sum, stdSimplex_map_val_apply]
    refine congrArg (t.val i * ·) (Finset.sum_congr rfl fun l _ => by split_ifs <;> rfl)

/-- Barycenter of a vertex tuple in `BarySimplex d`. -/
private def bary {k d : ℕ} (v : Fin (k + 1) → BarySimplex d) : BarySimplex d :=
  affFun v ⟨fun _ => (1 : ℝ) / (k + 1 : ℝ),
    ⟨fun _ => by positivity,
     by
       rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
       have hpos : (k + 1 : ℝ) ≠ 0 := by positivity
       push_cast; field_simp⟩⟩

private lemma isAffSimpMap_bary {d₁ d₂ : ℕ} {φ : BarySimplex d₁ → BarySimplex d₂}
    (hφ : IsAffSimpMap φ) {k : ℕ} (v : Fin (k + 1) → BarySimplex d₁) :
    φ (bary v) = bary (φ ∘ v) :=
  hφ v _

/-- Formal affine chains in `BarySimplex d`. -/
private abbrev AffChain (k d : ℕ) := (Fin (k + 1) → BarySimplex d) →₀ ℚ

private def affBoundary (k d : ℕ) : AffChain (k + 1) d →ₗ[ℚ] AffChain k d :=
  Finsupp.linearCombination ℚ fun v =>
    ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val)

private def affAug (d : ℕ) : AffChain 0 d →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun _ => (1 : ℚ)

private def affCone {d : ℕ} (p : BarySimplex d) (k : ℕ) : AffChain k d →ₗ[ℚ] AffChain (k + 1) d :=
  Finsupp.linearCombination ℚ fun v => Finsupp.single (Fin.cons p v) 1

private def affMap {k d₁ d₂ : ℕ} (φ : BarySimplex d₁ → BarySimplex d₂) :
    AffChain k d₁ →ₗ[ℚ] AffChain k d₂ :=
  Finsupp.lmapDomain ℚ ℚ fun v => φ ∘ v

private def realize (k d : ℕ) : AffChain k d →ₗ[ℚ] Chain k (BarySimplex d) :=
  Finsupp.lmapDomain ℚ ℚ affSimp

private def mapChain {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : C(E, F)) : Chain k E →ₗ[ℚ] Chain k F :=
  Finsupp.lmapDomain ℚ ℚ fun s => f.comp s

private lemma mapChain_comp {k : ℕ} {E F G : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    (g : C(F, G)) (f : C(E, F)) (c : Chain k E) :
    mapChain g (mapChain f c) = mapChain (g.comp f) c := by
  simp only [mapChain, Finsupp.lmapDomain_apply]
  rw [← Finsupp.mapDomain_comp]
  rfl

private lemma mapChain_id {k : ℕ} {E : Type*} [TopologicalSpace E] (c : Chain k E) :
    mapChain (ContinuousMap.id E) c = c := by
  simp only [mapChain, Finsupp.lmapDomain_apply]
  have hfn : (fun s : Simplex k E => (ContinuousMap.id E).comp s) = id := by
    funext s; ext t; rfl
  rw [hfn, Finsupp.mapDomain_id]

private lemma mapChain_boundary {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : C(E, F)) (c : Chain (k + 1) E) :
    boundary k (mapChain f c) = mapChain f (boundary k c) := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun s q => ?_)
  have hsing : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by
    ext r; by_cases h : r = s <;> simp [h]
  rw [hsing, map_smul, map_smul, map_smul, map_smul]
  congr 1
  simp only [mapChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, boundary,
    Finsupp.linearCombination_single, one_smul, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl

private lemma mapChain_chainIn {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {X : Set F} (f : C(E, F)) (hf : ∀ x, f x ∈ X) (c : Chain k E) :
    ChainIn X (mapChain f c) := by
  have hc : c = ∑ s ∈ c.support, Finsupp.single s (c s) := (Finsupp.sum_single c).symm
  intro τ hτ
  by_contra hnot
  apply hτ
  rw [hc, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  simp only [mapChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have hne : f.comp s ≠ τ := fun heq => hnot fun w => by rw [← heq]; exact hf _
  rw [Finsupp.single_eq_of_ne hne.symm]

private lemma realize_affBoundary (k d : ℕ) (c : AffChain (k + 1) d) :
    realize k d (affBoundary k d c) = boundary k (realize (k + 1) d c) := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun v q => ?_)
  have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
    ext r; by_cases h : r = v <;> simp [h]
  rw [hsing, map_smul, map_smul, map_smul, map_smul]
  congr 1
  simp only [realize, affBoundary, boundary, Finsupp.lmapDomain_apply,
    Finsupp.linearCombination_single, one_smul, Finsupp.mapDomain_single,
    Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [simplexFace_affSimp]

private lemma realize_affMap {k d₁ d₂ : ℕ} (φ : C(BarySimplex d₁, BarySimplex d₂))
    (hφ : IsAffSimpMap φ) (c : AffChain k d₁) :
    realize k d₂ (affMap φ c) = mapChain φ (realize k d₁ c) := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun v q => ?_)
  simp only [realize, affMap, mapChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  congr 1
  ext t j
  exact congrArg (fun x : BarySimplex d₂ => x.val j) (hφ v t).symm

private lemma affMap_affBoundary {k d₁ d₂ : ℕ} (φ : BarySimplex d₁ → BarySimplex d₂)
    (c : AffChain (k + 1) d₁) :
    affMap φ (affBoundary k d₁ c) = affBoundary k d₂ (affMap φ c) := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun v q => ?_)
  have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
    ext r; by_cases h : r = v <;> simp [h]
  rw [hsing, map_smul, map_smul, map_smul, map_smul]
  congr 1
  simp only [affMap, affBoundary, Finsupp.lmapDomain_apply, Finsupp.linearCombination_single,
    one_smul, Finsupp.mapDomain_single, Finsupp.mapDomain_finsetSum]
  rfl

private lemma affMap_affCone {k d₁ d₂ : ℕ} (φ : BarySimplex d₁ → BarySimplex d₂)
    (p : BarySimplex d₁) (c : AffChain k d₁) :
    affMap φ (affCone p k c) = affCone (φ p) k (affMap φ c) := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun v q => ?_)
  have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
    ext r; by_cases h : r = v <;> simp [h]
  rw [hsing, map_smul, map_smul, map_smul, map_smul]
  congr 1
  simp only [affMap, affCone, Finsupp.lmapDomain_apply, Finsupp.linearCombination_single,
    one_smul, Finsupp.mapDomain_single]
  congr 1
  funext i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j; simp

private lemma affAug_affBoundary (d : ℕ) (c : AffChain 1 d) :
    affAug d (affBoundary 0 d c) = 0 := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun v q => ?_)
  have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
    ext r; by_cases h : r = v <;> simp [h]
  rw [hsing, map_smul, map_smul]
  simp only [affBoundary, affAug, Finsupp.linearCombination_single, one_smul, map_sum]
  rw [Fin.sum_univ_two]
  simp

private lemma affBoundary_affBoundary (k d : ℕ) (c : AffChain (k + 2) d) :
    affBoundary k d (affBoundary (k + 1) d c) = 0 := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun v q => ?_)
  have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
    ext r; by_cases h : r = v <;> simp [h]
  rw [hsing, map_smul, map_smul]
  suffices h0 : affBoundary k d (affBoundary (k + 1) d (Finsupp.single v 1)) = 0 by
    rw [h0, smul_zero]
  have hstep1 : affBoundary (k + 1) d (Finsupp.single v 1) =
      ∑ i : Fin (k + 3), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val) := by
    simp only [affBoundary, Finsupp.linearCombination_single, one_smul]
  rw [hstep1, map_sum]
  have hterm : ∀ i : Fin (k + 3),
      affBoundary k d (Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val)) =
      ∑ j : Fin (k + 2), Finsupp.single (v ∘ i.succAbove ∘ j.succAbove) ((-1 : ℚ) ^ (i.val + j.val)) := by
    intro i
    simp only [affBoundary, Finsupp.linearCombination_single, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, ← pow_add]
    rfl
  simp_rw [hterm]
  let f (i : Fin (k + 3)) (j : Fin (k + 2)) : AffChain k d :=
    Finsupp.single (v ∘ i.succAbove ∘ j.succAbove) ((-1 : ℚ) ^ (i.val + j.val))
  have hsplit : (∑ i : Fin (k + 3), ∑ j : Fin (k + 2), f i j) =
      (∑ i : Fin (k + 3), ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => j.val < i.val), f i j) +
      (∑ i : Fin (k + 3), ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => i.val ≤ j.val), f i j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd : ∀ j : Fin (k + 2),
        f i j = (if j.val < i.val then f i j else 0) + (if i.val ≤ j.val then f i j else 0) := fun j => by
      by_cases h : j.val < i.val
      · have h2 : ¬ i.val ≤ j.val := by omega
        simp [h, h2]
      · have h2 : i.val ≤ j.val := by omega
        simp [h, h2]
    conv_lhs => arg 2; ext j; rw [hd j]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  change (∑ i : Fin (k + 3), ∑ j : Fin (k + 2), f i j) = 0
  rw [hsplit]
  suffices hneg : (∑ i : Fin (k + 3), ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => j.val < i.val), f i j) =
      - ∑ i : Fin (k + 3), ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => i.val ≤ j.val), f i j by
    rw [hneg, neg_add_cancel]
  simp_rw [← Finset.sum_neg_distrib]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun a ha => ⟨⟨a.2.val, by omega⟩,
      ⟨a.1.val - 1, by have := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2; omega⟩⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ ha
    have hji : j.val < i.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
    omega
  · rintro ⟨i₁, j₁⟩ ha₁ ⟨i₂, j₂⟩ ha₂ heq
    have h1 : j₁.val < i₁.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha₁).2).2
    have h2 : j₂.val < i₂.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha₂).2).2
    have hj_eq : j₁.val = j₂.val := congrArg (fun p => p.1.val) heq
    have hi_eq : i₁.val - 1 = i₂.val - 1 := congrArg (fun p => p.2.val) heq
    have hi : i₁ = i₂ := Fin.ext (by omega)
    have hj : j₁ = j₂ := Fin.ext hj_eq
    subst hi; subst hj; rfl
  · rintro ⟨i', j'⟩ hmem
    have hij : i'.val ≤ j'.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).2
    refine ⟨⟨⟨j'.val + 1, by omega⟩, ⟨i'.val, by omega⟩⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]; omega
    · ext <;> simp
  · rintro ⟨i, j⟩ ha
    have hji : j.val < i.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2
    dsimp only [f]
    rw [← Finsupp.single_neg]
    have hcomp : (v ∘ i.succAbove ∘ j.succAbove) =
        (v ∘ (⟨j.val, by omega⟩ : Fin (k + 3)).succAbove ∘ (⟨i.val - 1, by omega⟩ : Fin (k + 2)).succAbove) := by
      congr 1
      funext u
      apply Fin.ext
      simp only [Function.comp_apply, skip_val]
      split_ifs <;> omega
    rw [hcomp]
    congr 1
    have hexp : i.val + j.val = (j.val + (i.val - 1)) + 1 := by omega
    rw [hexp, pow_succ]
    ring

private lemma affBoundary_affCone_zero {d : ℕ} (p : BarySimplex d) (c : AffChain 0 d) :
    affBoundary 0 d (affCone p 0 c) = c - affAug d c • Finsupp.single (fun _ : Fin 1 => p) 1 := by
  refine Finsupp.induction_linear c (by simp)
    (fun a b ha hb => by simp only [map_add, ha, hb, add_smul]; abel) (fun v q => ?_)
  have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
    ext r; by_cases h : r = v <;> simp [h]
  rw [hsing, map_smul, map_smul, map_smul, smul_assoc]
  rw [← smul_sub]
  congr 1
  simp only [affCone, affBoundary, affAug, Finsupp.linearCombination_single, one_smul]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  have h0 : Fin.cons p v ∘ (0 : Fin 2).succAbove = v := by
    funext u; fin_cases u; rfl
  have h1 : Fin.cons p v ∘ (1 : Fin 2).succAbove = fun _ : Fin 1 => p := by
    funext u; fin_cases u; rfl
  rw [h0, h1, Finsupp.single_neg, sub_eq_add_neg]

private lemma affBoundary_affCone_succ {d : ℕ} (p : BarySimplex d) (k : ℕ) (c : AffChain (k + 1) d) :
    affBoundary (k + 1) d (affCone p (k + 1) c) = c - affCone p k (affBoundary k d c) := by
  refine Finsupp.induction_linear c (by simp)
    (fun a b ha hb => by simp only [map_add, ha, hb]; abel) (fun v q => ?_)
  have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
    ext r; by_cases h : r = v <;> simp [h]
  rw [hsing, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
  congr 1
  have hL : affBoundary (k + 1) d (affCone p (k + 1) (Finsupp.single v 1)) =
      ∑ i : Fin (k + 3), Finsupp.single (Fin.cons p v ∘ i.succAbove) ((-1 : ℚ) ^ i.val) := by
    simp only [affCone, affBoundary, Finsupp.linearCombination_single, one_smul]
  have hR : affCone p k (affBoundary k d (Finsupp.single v 1)) =
      ∑ x : Fin (k + 2), affCone p k (Finsupp.single (v ∘ x.succAbove) ((-1 : ℚ) ^ x.val)) := by
    simp only [affBoundary, Finsupp.linearCombination_single, one_smul, map_sum]
  rw [hL, hR, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, pow_zero]
  have h0 : Fin.cons p v ∘ (0 : Fin (k + 3)).succAbove = v := by
    funext u
    have : (0 : Fin (k + 3)).succAbove u = u.succ := by apply Fin.ext; simp
    rw [Function.comp_apply, this, Fin.cons_succ]
  rw [h0]
  have hrest : (∑ x : Fin (k + 2),
      Finsupp.single (Fin.cons p v ∘ x.succ.succAbove) ((-1 : ℚ) ^ (x.val + 1))) =
      - ∑ x : Fin (k + 2), affCone p k (Finsupp.single (v ∘ x.succAbove) ((-1 : ℚ) ^ x.val)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [affCone, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one,
      ← Finsupp.single_neg, pow_succ]
    have hx : Fin.cons p v ∘ x.succ.succAbove = Fin.cons p (v ∘ x.succAbove) := by
      funext u
      refine Fin.cases ?_ ?_ u
      · have h0' : x.succ.succAbove 0 = 0 := by apply Fin.ext; simp
        rw [Function.comp_apply, h0', Fin.cons_zero, Fin.cons_zero]
      · intro r
        have hr' : x.succ.succAbove r.succ = (x.succAbove r).succ := by
          apply Fin.ext; simp only [skip_val, Fin.val_succ]; split_ifs <;> omega
        rw [Function.comp_apply, hr', Fin.cons_succ, Fin.cons_succ, Function.comp_apply]
    rw [hx]
    congr 1; ring
  rw [hrest, sub_eq_add_neg]

/-- Affine barycentric subdivision `affSd k d`. -/
private def affSd : (k d : ℕ) → AffChain k d →ₗ[ℚ] AffChain k d
  | 0, _ => LinearMap.id
  | k + 1, d => Finsupp.linearCombination ℚ fun v =>
      affCone (bary v) k (affSd k d (affBoundary k d (Finsupp.single v 1)))

private lemma affSd_succ_single (k d : ℕ) (v : Fin (k + 2) → BarySimplex d) :
    affSd (k + 1) d (Finsupp.single v 1) =
      affCone (bary v) k (affSd k d (affBoundary k d (Finsupp.single v 1))) := by
  simp only [affSd, Finsupp.linearCombination_single, one_smul]

private lemma affMap_affSd {k d₁ d₂ : ℕ} {φ : BarySimplex d₁ → BarySimplex d₂}
    (hφ : IsAffSimpMap φ) (c : AffChain k d₁) :
    affMap φ (affSd k d₁ c) = affSd k d₂ (affMap φ c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun v q => ?_)
    have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
      ext r; by_cases h : r = v <;> simp [h]
    rw [hsing, map_smul, map_smul, map_smul, map_smul]
    congr 1
    have hmap1 : affMap φ (Finsupp.single v (1 : ℚ)) = Finsupp.single (φ ∘ v) 1 := by
      simp only [affMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [hmap1, affSd_succ_single, affSd_succ_single, affMap_affCone, isAffSimpMap_bary hφ v, ih,
      affMap_affBoundary, hmap1]

private lemma affBoundary_affSd (k d : ℕ) (c : AffChain (k + 1) d) :
    affBoundary k d (affSd (k + 1) d c) = affSd k d (affBoundary k d c) := by
  induction k with
  | zero =>
    refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun v q => ?_)
    have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
      ext r; by_cases h : r = v <;> simp [h]
    rw [hsing, map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [affSd_succ_single]
    simp only [affSd, LinearMap.id_apply]
    rw [affBoundary_affCone_zero, affAug_affBoundary, zero_smul, sub_zero]
  | succ k ih =>
    refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun v q => ?_)
    have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
      ext r; by_cases h : r = v <;> simp [h]
    rw [hsing, map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [affSd_succ_single, affBoundary_affCone_succ, ih, affBoundary_affBoundary, map_zero, map_zero,
      sub_zero]

/-- Affine chain homotopy `affHom k d` between `id` and `affSd k d`. -/
private def affHom : (k d : ℕ) → AffChain k d →ₗ[ℚ] AffChain (k + 1) d
  | 0, _ => 0
  | k + 1, d => Finsupp.linearCombination ℚ fun v =>
      affCone (bary v) (k + 1)
        (Finsupp.single v 1 - affSd (k + 1) d (Finsupp.single v 1) -
          affHom k d (affBoundary k d (Finsupp.single v 1)))

private lemma affHom_succ_single (k d : ℕ) (v : Fin (k + 2) → BarySimplex d) :
    affHom (k + 1) d (Finsupp.single v 1) =
      affCone (bary v) (k + 1)
        (Finsupp.single v 1 - affSd (k + 1) d (Finsupp.single v 1) -
          affHom k d (affBoundary k d (Finsupp.single v 1))) := by
  simp only [affHom, Finsupp.linearCombination_single, one_smul]

private lemma affMap_affHom {k d₁ d₂ : ℕ} {φ : BarySimplex d₁ → BarySimplex d₂}
    (hφ : IsAffSimpMap φ) (c : AffChain k d₁) :
    affMap φ (affHom k d₁ c) = affHom k d₂ (affMap φ c) := by
  induction k with
  | zero => simp [affHom]
  | succ k ih =>
    refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun v q => ?_)
    have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
      ext r; by_cases h : r = v <;> simp [h]
    rw [hsing, map_smul, map_smul, map_smul, map_smul]
    congr 1
    have hmap1 : affMap φ (Finsupp.single v (1 : ℚ)) = Finsupp.single (φ ∘ v) 1 := by
      simp only [affMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [hmap1, affHom_succ_single, affHom_succ_single, affMap_affCone, isAffSimpMap_bary hφ v]
    congr 1
    rw [map_sub, map_sub, hmap1, affMap_affSd hφ, hmap1, ih, affMap_affBoundary, hmap1]

private lemma affBoundary_affHom (k d : ℕ) (c : AffChain (k + 1) d) :
    affBoundary (k + 1) d (affHom (k + 1) d c) + affHom k d (affBoundary k d c) =
      c - affSd (k + 1) d c := by
  induction k with
  | zero =>
    refine Finsupp.induction_linear c (by simp)
      (fun a b ha hb => by simp only [map_add]; rw [add_add_add_comm, ha, hb]; abel) (fun v q => ?_)
    have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
      ext r; by_cases h : r = v <;> simp [h]
    rw [hsing, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]
    congr 1
    rw [affHom_succ_single]
    simp only [affHom, LinearMap.zero_apply, sub_zero, add_zero]
    rw [affBoundary_affCone_succ, map_sub, affBoundary_affSd]
    simp [affSd]
  | succ k ih =>
    refine Finsupp.induction_linear c (by simp)
      (fun a b ha hb => by simp only [map_add]; rw [add_add_add_comm, ha, hb]; abel) (fun v q => ?_)
    have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
      ext r; by_cases h : r = v <;> simp [h]
    rw [hsing, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]
    congr 1
    rw [affHom_succ_single, affBoundary_affCone_succ]
    have harg : affBoundary (k + 1) d
        (Finsupp.single v 1 - affSd (k + 1 + 1) d (Finsupp.single v 1) -
          affHom (k + 1) d (affBoundary (k + 1) d (Finsupp.single v 1))) = 0 := by
      rw [map_sub, map_sub, affBoundary_affSd]
      have hih := ih (affBoundary (k + 1) d (Finsupp.single v 1))
      rw [affBoundary_affBoundary, map_zero, add_zero] at hih
      rw [hih]
      abel
    rw [harg, map_zero, sub_zero]
    abel

/-- Mesh contraction of `affSd`: every simplex in the support of `affSd k d (single v 1)`
has all vertices inside the convex hull of `v` and pairwise distances scaled by `k / (k + 1)`. -/
private lemma affFun_dist_le {k d : ℕ} (v : Fin (k + 1) → BarySimplex d) (p : BarySimplex d)
    {M : ℝ} (hM : 0 ≤ M) (hv : ∀ i, dist p (v i) ≤ M) (t : BarySimplex k) :
    dist p (affFun v t) ≤ M := by
  rw [Subtype.dist_eq, dist_pi_le_iff hM]
  intro j
  rw [Real.dist_eq]
  have hdiff : p.val j - (affFun v t).val j =
      ∑ i : Fin (k + 1), t.val i * (p.val j - (v i).val j) := by
    have h1 : p.val j = ∑ i : Fin (k + 1), t.val i * p.val j := by
      rw [← Finset.sum_mul, t.property.2, one_mul]
    conv_lhs => rw [h1]
    change (∑ i, t.val i * p.val j) - ∑ i, t.val i * (v i).val j = _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdiff]
  calc |∑ i : Fin (k + 1), t.val i * (p.val j - (v i).val j)|
      ≤ ∑ i : Fin (k + 1), |t.val i * (p.val j - (v i).val j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (k + 1), t.val i * |p.val j - (v i).val j| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (t.property.1 i)]
    _ ≤ ∑ i : Fin (k + 1), t.val i * M := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (t.property.1 i)
        have hdi := hv i
        rw [Subtype.dist_eq, dist_pi_le_iff hM] at hdi
        simpa [Real.dist_eq] using hdi j
    _ = M := by rw [← Finset.sum_mul, t.property.2, one_mul]

private lemma dist_bary_vertex {k d : ℕ} (v : Fin (k + 1) → BarySimplex d) (a : Fin (k + 1))
    {D : ℝ} (hD : 0 ≤ D) (hmesh : ∀ i j, dist (v i) (v j) ≤ D) :
    dist (bary v) (v a) ≤ (k : ℝ) / (k + 1 : ℝ) * D := by
  have hM : 0 ≤ (k : ℝ) / (k + 1 : ℝ) * D := by positivity
  rw [Subtype.dist_eq, dist_pi_le_iff hM]
  intro j
  rw [Real.dist_eq]
  have hpos : (0 : ℝ) < k + 1 := by positivity
  have hdiff : (bary v).val j - (v a).val j =
      (1 / (k + 1 : ℝ)) * ∑ i ∈ Finset.univ.erase a, ((v i).val j - (v a).val j) := by
    have hsum : (∑ i : Fin (k + 1), ((v i).val j - (v a).val j)) =
        ∑ i ∈ Finset.univ.erase a, ((v i).val j - (v a).val j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), sub_self, zero_add]
    rw [← hsum]
    change (∑ i : Fin (k + 1), (1 / (k + 1 : ℝ)) * (v i).val j) - (v a).val j = _
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
  calc (1 / (k + 1 : ℝ)) * |∑ i ∈ Finset.univ.erase a, ((v i).val j - (v a).val j)|
      ≤ (1 / (k + 1 : ℝ)) * ∑ i ∈ Finset.univ.erase a, |(v i).val j - (v a).val j| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (k + 1 : ℝ)) * ∑ _i ∈ Finset.univ.erase a, D := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
        have hdi := hmesh i a
        rw [Subtype.dist_eq, dist_pi_le_iff hD] at hdi
        simpa [Real.dist_eq] using hdi j
    _ = (k : ℝ) / (k + 1 : ℝ) * D := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
          Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
        ring

private lemma affSd_support_mesh (k d : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ∀ (v : Fin (k + 1) → BarySimplex d), (∀ i j, dist (v i) (v j) ≤ D) →
    ∀ w ∈ (affSd k d (Finsupp.single v 1)).support,
      (∀ a, ∃ t : BarySimplex k, w a = affFun v t) ∧
      ∀ a b, dist (w a) (w b) ≤ (k : ℝ) / (k + 1 : ℝ) * D := by
  induction k with
  | zero =>
    intro v _hmesh w hw
    have hweq : w = v := by
      simp only [affSd, LinearMap.id_apply, Finsupp.mem_support_iff] at hw
      by_contra hne
      exact hw (Finsupp.single_eq_of_ne hne)
    rw [hweq]
    refine ⟨fun a => ⟨idVerts 0 a, (affFun_vertex v a).symm⟩, fun a b => ?_⟩
    fin_cases a; fin_cases b; simp
  | succ k ih =>
    intro v hmesh w hw
    -- w is in support of affCone (bary v) k (affSd k d (affBoundary k d (single v 1)))
    have hmem : ∃ i : Fin (k + 2), ∃ w' ∈ (affSd k d (Finsupp.single (v ∘ i.succAbove) 1)).support,
        w = Fin.cons (bary v) w' := by
      by_contra hno
      push Not at hno
      apply Finsupp.mem_support_iff.mp hw
      rw [affSd_succ_single]
      simp only [affBoundary, Finsupp.linearCombination_single, one_smul, map_sum,
        Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hsing : Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val) =
          ((-1 : ℚ) ^ i.val) • Finsupp.single (v ∘ i.succAbove) 1 := by
        ext r; by_cases h : r = v ∘ i.succAbove <;> simp [h]
      rw [hsing, map_smul, map_smul, Finsupp.smul_apply]
      set c := affSd k d (Finsupp.single (v ∘ i.succAbove) 1)
      have hc_eq : c = ∑ w' ∈ c.support, Finsupp.single w' (c w') := (Finsupp.sum_single c).symm
      rw [hc_eq, map_sum, Finsupp.finsetSum_apply]
      have hzero : (∑ w' ∈ c.support, (affCone (bary v) k (Finsupp.single w' (c w'))) w) = 0 := by
        refine Finset.sum_eq_zero fun w' hw' => ?_
        have h1 : Finsupp.single w' (c w') = c w' • Finsupp.single w' 1 := by
          ext r; by_cases h : r = w' <;> simp [h]
        rw [h1, map_smul, Finsupp.smul_apply]
        simp only [affCone, Finsupp.linearCombination_single, one_smul]
        rw [Finsupp.single_eq_of_ne (hno i w' hw'), smul_zero]
      rw [hzero, smul_zero]
    obtain ⟨i, w', hw', rfl⟩ := hmem
    obtain ⟨hcvx', hmesh'⟩ := ih (v ∘ i.succAbove) (fun a b => hmesh (i.succAbove a) (i.succAbove b)) w' hw'
    have hcvx : ∀ a : Fin (k + 2), ∃ t : BarySimplex (k + 1),
        (Fin.cons (bary v) w' : Fin (k + 2) → BarySimplex d) a = affFun v t := by
      intro a
      refine Fin.cases ?_ ?_ a
      · exact ⟨⟨fun _ => (1 : ℝ) / ((k + 1 : ℕ) + 1 : ℝ), ⟨fun _ => by positivity, by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have : ((k + 1 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
          push_cast; field_simp⟩⟩, rfl⟩
      · intro r
        obtain ⟨t', ht'⟩ := hcvx' r
        refine ⟨_root_.stdSimplex.map i.succAbove t', ?_⟩
        simp only [Fin.cons_succ, ht']
        exact (congrFun (congrArg DFunLike.coe (simplexFace_affSimp v i)) t').symm
    have hmono : (k : ℝ) / (k + 1 : ℝ) * D ≤ ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ) * D := by
      refine mul_le_mul_of_nonneg_right ?_ hD
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith
    refine ⟨hcvx, fun a b => ?_⟩
    refine Fin.cases ?_ ?_ a <;> refine Fin.cases ?_ ?_ b
    · simp only [Fin.cons_zero, dist_self]; positivity
    · intro r
      simp only [Fin.cons_zero, Fin.cons_succ]
      obtain ⟨t, ht⟩ := hcvx r.succ
      simp only [Fin.cons_succ] at ht
      rw [ht]
      exact affFun_dist_le v (bary v) (by positivity) (fun l => dist_bary_vertex v l hD hmesh) t
    · intro r
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [dist_comm]
      obtain ⟨t, ht⟩ := hcvx r.succ
      simp only [Fin.cons_succ] at ht
      rw [ht]
      exact affFun_dist_le v (bary v) (by positivity) (fun l => dist_bary_vertex v l hD hmesh) t
    · intro r₁ r₂
      simp only [Fin.cons_succ]
      exact (hmesh' r₂ r₁).trans hmono

private lemma affSd_iter_mesh (k d N : ℕ) (v : Fin (k + 1) → BarySimplex d)
    {D : ℝ} (hD : 0 ≤ D) (hmesh : ∀ i j, dist (v i) (v j) ≤ D) :
    ∀ w ∈ ((affSd k d)^[N] (Finsupp.single v 1)).support,
      ∀ a b, dist (w a) (w b) ≤ ((k : ℝ) / (k + 1 : ℝ)) ^ N * D := by
  induction N with
  | zero =>
    intro w hw a b
    simp only [Function.iterate_zero, id_eq, Finsupp.mem_support_iff] at hw
    have hweq : w = v := by
      by_contra hne; exact hw (Finsupp.single_eq_of_ne hne)
    subst hweq
    simpa using hmesh a b
  | succ N ih =>
    intro w hw a b
    rw [Function.iterate_succ_apply'] at hw
    set c := (affSd k d)^[N] (Finsupp.single v 1)
    have hmem : ∃ u ∈ c.support, w ∈ (affSd k d (Finsupp.single u 1)).support := by
      by_contra hno
      push Not at hno
      apply Finsupp.mem_support_iff.mp hw
      have hc : c = ∑ u ∈ c.support, c u • Finsupp.single u (1 : ℚ) := by
        conv_lhs => rw [← Finsupp.sum_single c]
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        ext r; by_cases h : r = u <;> simp [h]
      rw [hc, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [map_smul, Finsupp.smul_apply]
      have h0 : (affSd k d (Finsupp.single u 1)) w = 0 := by
        by_contra hne; exact hno u hu (Finsupp.mem_support_iff.mpr hne)
      rw [h0, smul_zero]
    obtain ⟨u, hu, hw'⟩ := hmem
    have hu_mesh := ih u hu
    have hbound := (affSd_support_mesh k d (by positivity) u hu_mesh w hw').2 a b
    calc dist (w a) (w b)
        ≤ (k : ℝ) / (k + 1 : ℝ) * (((k : ℝ) / (k + 1 : ℝ)) ^ N * D) := hbound
      _ = ((k : ℝ) / (k + 1 : ℝ)) ^ (N + 1) * D := by rw [pow_succ']; ring

/-- Singular barycentric subdivision operator and chain homotopy on any topological space `E`. -/
private def sd (k : ℕ) {E : Type*} [TopologicalSpace E] : Chain k E →ₗ[ℚ] Chain k E :=
  Finsupp.linearCombination ℚ fun s : Simplex k E =>
    mapChain s (realize k k (affSd k k (Finsupp.single (idVerts k) 1)))

private def homOp (k : ℕ) {E : Type*} [TopologicalSpace E] : Chain k E →ₗ[ℚ] Chain (k + 1) E :=
  Finsupp.linearCombination ℚ fun s : Simplex k E =>
    mapChain s (realize (k + 1) k (affHom k k (Finsupp.single (idVerts k) 1)))

private lemma sd_chainIn {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c : Chain k E} (hc : ChainIn X c) : ChainIn X (sd k c) := by
  have hc_eq : c = ∑ s ∈ c.support, c s • Finsupp.single s (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ext r; by_cases h : r = s <;> simp [h]
  intro τ hτ
  by_contra hnot
  apply hτ
  rw [hc_eq, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [map_smul, Finsupp.smul_apply]
  simp only [sd, Finsupp.linearCombination_single, one_smul]
  have hsX : ∀ x, s x ∈ X := hc s (Finsupp.mem_support_iff.mp hs)
  have h0 : (mapChain s (realize k k (affSd k k (Finsupp.single (idVerts k) 1)))) τ = 0 := by
    by_contra hne
    exact hnot (mapChain_chainIn s hsX _ τ hne)
  rw [h0, smul_zero]

private lemma homOp_chainIn {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c : Chain k E} (hc : ChainIn X c) : ChainIn X (homOp k c) := by
  have hc_eq : c = ∑ s ∈ c.support, c s • Finsupp.single s (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ext r; by_cases h : r = s <;> simp [h]
  intro τ hτ
  by_contra hnot
  apply hτ
  rw [hc_eq, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [map_smul, Finsupp.smul_apply]
  simp only [homOp, Finsupp.linearCombination_single, one_smul]
  have hsX : ∀ x, s x ∈ X := hc s (Finsupp.mem_support_iff.mp hs)
  have h0 : (mapChain s (realize (k + 1) k (affHom k k (Finsupp.single (idVerts k) 1)))) τ = 0 := by
    by_contra hne
    exact hnot (mapChain_chainIn s hsX _ τ hne)
  rw [h0, smul_zero]

private lemma stdSimplexMap_comp_idVerts {k : ℕ} (i : Fin (k + 2)) :
    _root_.stdSimplex.map i.succAbove ∘ idVerts k = idVerts (k + 1) ∘ i.succAbove := by
  funext r
  apply Subtype.ext; funext l
  rw [Function.comp_apply, stdSimplex_map_val_apply]
  trans (∑ j : Fin (k + 1), if j = r then (if i.succAbove r = l then (1 : ℝ) else 0) else 0)
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hjr : j = r
    · subst hjr; simp only [idVerts, Pi.single_eq_same, ↓reduceIte]; split_ifs <;> rfl
    · simp [idVerts, hjr]
  · simp [idVerts, Pi.single_apply, eq_comm]

private lemma boundary_sd (k : ℕ) {E : Type*} [TopologicalSpace E] (c : Chain (k + 1) E) :
    boundary k (sd (k + 1) c) = sd k (boundary k c) := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun s q => ?_)
  have hsing : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by
    ext r; by_cases h : r = s <;> simp [h]
  rw [hsing, map_smul, map_smul, map_smul, map_smul]
  congr 1
  have hL : sd (k + 1) (Finsupp.single s 1) =
      mapChain s (realize (k + 1) (k + 1) (affSd (k + 1) (k + 1) (Finsupp.single (idVerts (k + 1)) 1))) := by
    simp only [sd, Finsupp.linearCombination_single, one_smul]
  rw [hL, mapChain_boundary, ← realize_affBoundary, affBoundary_affSd]
  simp only [boundary, affBoundary, Finsupp.linearCombination_single, one_smul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : Finsupp.single (idVerts (k + 1) ∘ i.succAbove) ((-1 : ℚ) ^ i.val) =
      ((-1 : ℚ) ^ i.val) • Finsupp.single (idVerts (k + 1) ∘ i.succAbove) 1 := by
    ext r; by_cases h : r = idVerts (k + 1) ∘ i.succAbove <;> simp [h]
  have h2 : Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val) =
      ((-1 : ℚ) ^ i.val) • Finsupp.single (simplexFace s i) 1 := by
    ext r; by_cases h : r = simplexFace s i <;> simp [h]
  rw [h1, h2, map_smul, map_smul, map_smul, map_smul]
  simp only [sd, Finsupp.linearCombination_single, one_smul]
  congr 1
  let φ : C(BarySimplex k, BarySimplex (k + 1)) :=
    ⟨_root_.stdSimplex.map i.succAbove, _root_.stdSimplex.continuous_map i.succAbove⟩
  have hφ : IsAffSimpMap φ := isAffSimpMap_stdSimplexMap i.succAbove
  have hv : Finsupp.single (idVerts (k + 1) ∘ i.succAbove) (1 : ℚ) =
      affMap φ (Finsupp.single (idVerts k) 1) := by
    simp only [affMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1
    exact (stdSimplexMap_comp_idVerts i).symm
  rw [hv, ← affMap_affSd hφ, realize_affMap φ hφ, mapChain_comp]
  rfl

private lemma boundary_homOp (k : ℕ) {E : Type*} [TopologicalSpace E] (c : Chain (k + 1) E) :
    boundary (k + 1) (homOp (k + 1) c) + homOp k (boundary k c) = c - sd (k + 1) c := by
  refine Finsupp.induction_linear c (by simp)
    (fun a b ha hb => by simp only [map_add]; rw [add_add_add_comm, ha, hb]; abel) (fun s q => ?_)
  have hsing : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by
    ext r; by_cases h : r = s <;> simp [h]
  rw [hsing, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]
  congr 1
  have h1 : boundary (k + 1) (homOp (k + 1) (Finsupp.single s 1)) =
      mapChain s (realize (k + 1) (k + 1)
        (affBoundary (k + 1) (k + 1) (affHom (k + 1) (k + 1) (Finsupp.single (idVerts (k + 1)) 1)))) := by
    simp only [homOp, Finsupp.linearCombination_single, one_smul]
    rw [mapChain_boundary, ← realize_affBoundary]
  have h2 : homOp k (boundary k (Finsupp.single s 1)) =
      mapChain s (realize (k + 1) (k + 1)
        (affHom k (k + 1) (affBoundary k (k + 1) (Finsupp.single (idVerts (k + 1)) 1)))) := by
    simp only [boundary, affBoundary, Finsupp.linearCombination_single, one_smul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha : Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val) =
        ((-1 : ℚ) ^ i.val) • Finsupp.single (simplexFace s i) 1 := by
      ext r; by_cases h : r = simplexFace s i <;> simp [h]
    have hb : Finsupp.single (idVerts (k + 1) ∘ i.succAbove) ((-1 : ℚ) ^ i.val) =
        ((-1 : ℚ) ^ i.val) • Finsupp.single (idVerts (k + 1) ∘ i.succAbove) 1 := by
      ext r; by_cases h : r = idVerts (k + 1) ∘ i.succAbove <;> simp [h]
    rw [ha, hb, map_smul, map_smul, map_smul, map_smul]
    simp only [homOp, Finsupp.linearCombination_single, one_smul]
    congr 1
    let φ : C(BarySimplex k, BarySimplex (k + 1)) :=
      ⟨_root_.stdSimplex.map i.succAbove, _root_.stdSimplex.continuous_map i.succAbove⟩
    have hφ : IsAffSimpMap φ := isAffSimpMap_stdSimplexMap i.succAbove
    have hv : Finsupp.single (idVerts (k + 1) ∘ i.succAbove) (1 : ℚ) =
        affMap φ (Finsupp.single (idVerts k) 1) := by
      simp only [affMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      congr 1
      exact (stdSimplexMap_comp_idVerts i).symm
    rw [hv, ← affMap_affHom hφ, realize_affMap φ hφ, mapChain_comp]
    rfl
  rw [h1, h2, ← map_add, ← map_add, affBoundary_affHom, map_sub, map_sub]
  refine congrArg₂ (· - ·) ?_ ?_
  · simp only [realize, mapChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, affSimp_idVerts]
    rfl
  · simp only [sd, Finsupp.linearCombination_single, one_smul]

private lemma sd_mapChain_realize {k d : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex d E) (c : AffChain k d) :
    sd k (mapChain s (realize k d c)) = mapChain s (realize k d (affSd k d c)) := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun v q => ?_)
  have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
    ext r; by_cases h : r = v <;> simp [h]
  rw [hsing, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul]
  congr 1
  have h1 : mapChain s (realize k d (Finsupp.single v 1)) = Finsupp.single (s.comp (affSimp v)) 1 := by
    simp only [realize, mapChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [h1]
  simp only [sd, Finsupp.linearCombination_single, one_smul]
  have hφ : IsAffSimpMap (affSimp v) := isAffSimpMap_affFun v
  have hv : Finsupp.single v (1 : ℚ) = affMap (affSimp v) (Finsupp.single (idVerts k) 1) := by
    simp only [affMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1
    funext i
    exact (affFun_vertex v i).symm
  rw [hv, ← affMap_affSd hφ, realize_affMap (affSimp v) hφ, mapChain_comp]

private lemma sd_iter_single (k N : ℕ) {E : Type*} [TopologicalSpace E] (s : Simplex k E) :
    (sd k)^[N] (Finsupp.single s 1) =
      mapChain s (realize k k ((affSd k k)^[N] (Finsupp.single (idVerts k) 1))) := by
  induction N with
  | zero =>
    simp only [Function.iterate_zero, id_eq, realize, mapChain, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, affSimp_idVerts]
    rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, sd_mapChain_realize]

private lemma boundary_sd_iter (k N : ℕ) {E : Type*} [TopologicalSpace E] (c : Chain (k + 1) E) :
    boundary k ((sd (k + 1))^[N] c) = (sd k)^[N] (boundary k c) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', boundary_sd, ih]

/-- Two-open-set Lebesgue number lemma for a continuous map from a compact metric space. -/
private lemma two_open_lebesgue {K E : Type*} [MetricSpace K] [CompactSpace K]
    [TopologicalSpace E] {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (s : C(K, E)) (hs : ∀ x, s x ∈ U ∪ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : Set K, (∀ x ∈ A, ∀ y ∈ A, dist x y < δ) →
      (∀ x ∈ A, s x ∈ U) ∨ (∀ x ∈ A, s x ∈ V) := by
  have hrad : ∀ x : K, ∃ r : ℝ, 0 < r ∧
      (Metric.ball x (2 * r) ⊆ s ⁻¹' U ∨ Metric.ball x (2 * r) ⊆ s ⁻¹' V) := by
    intro x
    rcases hs x with hxU | hxV
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.preimage s.continuous) x hxU
      refine ⟨ε / 2, by positivity, Or.inl ?_⟩
      have : 2 * (ε / 2) = ε := by ring
      rw [this]; exact hball
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hV.preimage s.continuous) x hxV
      refine ⟨ε / 2, by positivity, Or.inr ?_⟩
      have : 2 * (ε / 2) = ε := by ring
      rw [this]; exact hball
  choose rad hrad_pos hrad_sub using hrad
  have hcov : (Set.univ : Set K) ⊆ ⋃ x : K, Metric.ball x (rad x) := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hrad_pos x)⟩
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover
    (fun x : K => Metric.ball x (rad x)) (fun _ => Metric.isOpen_ball) hcov
  by_cases hFe : F.Nonempty
  · let δ : ℝ := F.inf' hFe rad
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hFe).mpr fun x _ => hrad_pos x
    refine ⟨δ, hδ_pos, fun A hAdiam => ?_⟩
    rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact Or.inl fun _ hx => hx.elim
    · obtain ⟨x, hxF, hx₀ball⟩ := Set.mem_iUnion₂.mp (hFcov (Set.mem_univ x₀))
      have hsub : A ⊆ Metric.ball x (2 * rad x) := by
        intro y hyA
        rw [Metric.mem_ball] at hx₀ball ⊢
        have hδle : δ ≤ rad x := Finset.inf'_le rad hxF
        calc dist y x ≤ dist y x₀ + dist x₀ x := dist_triangle y x₀ x
          _ < δ + rad x := add_lt_add (hAdiam y hyA x₀ hx₀) hx₀ball
          _ ≤ 2 * rad x := by linarith
      rcases hrad_sub x with hsubU | hsubV
      · exact Or.inl fun y hy => hsubU (hsub hy)
      · exact Or.inr fun y hy => hsubV (hsub hy)
  · rw [Finset.not_nonempty_iff_eq_empty] at hFe
    refine ⟨1, zero_lt_one, fun A _ => Or.inl fun x _ => ?_⟩
    have := hFcov (Set.mem_univ x)
    simp [hFe] at this

end BarycentricSubdivision

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2.H2 := by
  dsimp only [OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2.H2]
  intro n m X T U V hU hV a haXUV hbdryT
  have haX : ChainIn X a := fun s hs t => (haXUV s hs t).1
  -- Uniform Lebesgue number δ > 0 across all simplices in a.support
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ a.support,
      ∀ A : Set (BarySimplex (m + 1)), (∀ x ∈ A, ∀ y ∈ A, dist x y < δ) →
        (∀ x ∈ A, s x ∈ U) ∨ (∀ x ∈ A, s x ∈ V) := by
    by_cases hne : a.support.Nonempty
    · have hex : ∀ s : a.support, ∃ δ : ℝ, 0 < δ ∧
          ∀ A : Set (BarySimplex (m + 1)), (∀ x ∈ A, ∀ y ∈ A, dist x y < δ) →
            (∀ x ∈ A, s.val x ∈ U) ∨ (∀ x ∈ A, s.val x ∈ V) := fun s =>
        two_open_lebesgue hU hV s.val fun x => (haXUV s.val (Finsupp.mem_support_iff.mp s.property) x).2
      choose δf hδf_pos hδf_prop using hex
      have hfin : (a.support.attach).Nonempty := Finset.attach_nonempty_iff.mpr hne
      let δ : ℝ := a.support.attach.inf' hfin δf
      refine ⟨δ, (Finset.lt_inf'_iff hfin).mpr fun s _ => hδf_pos s, fun s hs A hAdiam => ?_⟩
      have hle : δ ≤ δf ⟨s, hs⟩ := Finset.inf'_le δf (Finset.mem_attach _ ⟨s, hs⟩)
      exact hδf_prop ⟨s, hs⟩ A fun x hx y hy => (hAdiam x hx y hy).trans_le hle
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun s hs => by simp [hne] at hs⟩
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := hδ_ex
  -- Choose N large enough that ((m + 1) / (m + 2))^N < δ
  have hratio_lt : ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) + 1 : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]; push_cast; linarith
  have hratio_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) + 1 : ℝ) := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ_pos hratio_lt
  let aN : Chain (m + 1) (HSpace n) := (sd (m + 1))^[N] a
  -- Every simplex in aN.support has image contained in U or in V
  have haN_UV : ∀ τ ∈ aN.support, (∀ t, τ t ∈ U) ∨ (∀ t, τ t ∈ V) := by
    intro τ hτ
    have hfrom_a : ∃ s ∈ a.support, τ ∈ ((sd (m + 1))^[N] (Finsupp.single s 1)).support := by
      by_contra hno
      push Not at hno
      apply Finsupp.mem_support_iff.mp hτ
      have ha_eq : a = ∑ s ∈ a.support, a s • Finsupp.single s (1 : ℚ) := by
        conv_lhs => rw [← Finsupp.sum_single a]
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ext r; by_cases h : r = s <;> simp [h]
      have hlin_gen : ∀ K : ℕ, (sd (m + 1))^[K] (∑ s ∈ a.support, a s • Finsupp.single s (1 : ℚ)) =
          ∑ s ∈ a.support, a s • (sd (m + 1))^[K] (Finsupp.single s 1) := by
        intro K
        induction K with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih, map_sum]
          refine Finset.sum_congr rfl fun s _ => by rw [map_smul, Function.iterate_succ_apply']
      have hlin : (sd (m + 1))^[N] a =
          ∑ s ∈ a.support, a s • (sd (m + 1))^[N] (Finsupp.single s 1) := by
        conv_lhs => rw [ha_eq]
        exact hlin_gen N
      change ((sd (m + 1))^[N] a) τ = 0
      rw [hlin, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [Finsupp.smul_apply]
      have h0 : ((sd (m + 1))^[N] (Finsupp.single s 1)) τ = 0 := by
        by_contra hne; exact hno s hs (Finsupp.mem_support_iff.mpr hne)
      rw [h0, smul_zero]
    obtain ⟨s, hs, hτs⟩ := hfrom_a
    rw [sd_iter_single] at hτs
    set affN := (affSd (m + 1) (m + 1))^[N] (Finsupp.single (idVerts (m + 1)) 1)
    have hfrom_w : ∃ w ∈ affN.support, τ = s.comp (affSimp w) := by
      by_contra hno
      push Not at hno
      apply Finsupp.mem_support_iff.mp hτs
      have haff : affN = ∑ w ∈ affN.support, Finsupp.single w (affN w) := (Finsupp.sum_single affN).symm
      rw [haff, map_sum, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun w hw => ?_
      simp only [realize, mapChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rw [Finsupp.single_eq_of_ne (hno w hw)]
    obtain ⟨w, hw, rfl⟩ := hfrom_w
    have hid_mesh : ∀ i j : Fin (m + 2), dist (idVerts (m + 1) i) (idVerts (m + 1) j) ≤ 1 := by
      intro i j
      rw [Subtype.dist_eq, dist_pi_le_iff zero_le_one]
      intro l
      rw [Real.dist_eq]
      change |Pi.single (M := fun _ : Fin (m + 2) => ℝ) i (1 : ℝ) l -
          Pi.single (M := fun _ : Fin (m + 2) => ℝ) j (1 : ℝ) l| ≤ 1
      by_cases h1 : l = i <;> by_cases h2 : l = j <;> simp [Pi.single_apply, h1, h2] <;>
        split_ifs <;> norm_num
    have hw_mesh : ∀ a b, dist (w a) (w b) ≤ (((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) + 1 : ℝ)) ^ N := by
      intro a b
      simpa using affSd_iter_mesh (m + 1) (m + 1) N (idVerts (m + 1)) zero_le_one hid_mesh w hw a b
    have hdiam : ∀ x ∈ Set.range (affFun w), ∀ y ∈ Set.range (affFun w), dist x y < δ := by
      rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩
      have h1 : ∀ i, dist (affFun w t₁) (w i) ≤ (((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) + 1 : ℝ)) ^ N := fun i => by
        rw [dist_comm]
        exact affFun_dist_le w (w i) (by positivity) (fun j => hw_mesh i j) t₁
      have h2 : dist (affFun w t₁) (affFun w t₂) ≤ (((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) + 1 : ℝ)) ^ N :=
        affFun_dist_le w (affFun w t₁) (by positivity) h1 t₂
      exact h2.trans_lt hN
    rcases hδ_prop s hs (Set.range (affFun w)) hdiam with hsubU | hsubV
    · exact Or.inl fun t => hsubU (affFun w t) ⟨t, rfl⟩
    · exact Or.inr fun t => hsubV (affFun w t) ⟨t, rfl⟩
  have hsd_iter_chainIn : ∀ {k : ℕ} {Y : Set (HSpace n)} (r : ℕ) {u : Chain k (HSpace n)},
      ChainIn Y u → ChainIn Y ((sd k)^[r] u) := by
    intro k Y r u hu
    induction r with
    | zero => exact hu
    | succ r ih => rw [Function.iterate_succ_apply']; exact sd_chainIn ih
  have haN_X : ChainIn X aN := hsd_iter_chainIn N haX
  -- Split aN into c (supported in U) and d (remaining, hence supported in V)
  let c : Chain (m + 1) (HSpace n) :=
    ∑ τ ∈ aN.support.filter (fun τ => ∀ t, τ t ∈ U), Finsupp.single τ (aN τ)
  let d : Chain (m + 1) (HSpace n) :=
    ∑ τ ∈ aN.support.filter (fun τ => ¬ ∀ t, τ t ∈ U), Finsupp.single τ (aN τ)
  have hcd : c + d = aN := by
    dsimp only [c, d]
    rw [Finset.sum_filter_add_sum_filter_not]
    exact Finsupp.sum_single aN
  have hc_XU : ChainIn (X ∩ U) c := by
    intro τ hτ
    by_contra hnot
    apply hτ
    dsimp only [c]
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    obtain ⟨hσaN, hσU⟩ := Finset.mem_filter.mp hσ
    have hne : σ ≠ τ := fun heq => hnot fun t => by
      rw [← heq]
      exact ⟨haN_X σ (Finsupp.mem_support_iff.mp hσaN) t, hσU t⟩
    rw [Finsupp.single_eq_of_ne hne.symm]
  have hd_XV : ChainIn (X ∩ V) d := by
    intro τ hτ
    by_contra hnot
    apply hτ
    dsimp only [d]
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    obtain ⟨hσaN, hσnU⟩ := Finset.mem_filter.mp hσ
    have hσV : ∀ t, σ t ∈ V := (haN_UV σ hσaN).resolve_left hσnU
    have hne : σ ≠ τ := fun heq => hnot fun t => by
      rw [← heq]
      exact ⟨haN_X σ (Finsupp.mem_support_iff.mp hσaN) t, hσV t⟩
    rw [Finsupp.single_eq_of_ne hne.symm]
  have hbdry_cd : ChainIn T (boundary m (c + d)) := by
    rw [hcd]
    change ChainIn T (boundary m ((sd (m + 1))^[N] a))
    rw [boundary_sd_iter]
    exact hsd_iter_chainIn N hbdryT
  let b : Chain (m + 2) (HSpace n) :=
    ∑ r ∈ Finset.range N, homOp (m + 1) ((sd (m + 1))^[r] a)
  let e : Chain (m + 1) (HSpace n) :=
    ∑ r ∈ Finset.range N, homOp m ((sd m)^[r] (boundary m a))
  have hsum_chainIn : ∀ {k : ℕ} {Y : Set (HSpace n)} (S : Finset ℕ) (f : ℕ → Chain k (HSpace n)),
      (∀ r ∈ S, ChainIn Y (f r)) → ChainIn Y (∑ r ∈ S, f r) := by
    intro k Y S f hf τ hτ
    by_contra hnot
    apply hτ
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun r hr => ?_
    by_contra hne
    exact hnot (hf r hr τ hne)
  have hbX : ChainIn X b := hsum_chainIn _ _ fun r _ => homOp_chainIn (hsd_iter_chainIn r haX)
  have heT : ChainIn T e := hsum_chainIn _ _ fun r _ => homOp_chainIn (hsd_iter_chainIn r hbdryT)
  have htele : boundary (m + 1) b + e = a - aN := by
    dsimp only [b, e, aN]
    rw [map_sum, ← Finset.sum_add_distrib]
    have hstep : ∀ r : ℕ,
        boundary (m + 1) (homOp (m + 1) ((sd (m + 1))^[r] a)) +
          homOp m ((sd m)^[r] (boundary m a)) =
        (sd (m + 1))^[r] a - (sd (m + 1))^[r + 1] a := by
      intro r
      rw [← boundary_sd_iter m r a, boundary_homOp, Function.iterate_succ_apply']
    simp_rw [hstep]
    have htele_gen : ∀ K : ℕ,
        (∑ r ∈ Finset.range K, ((sd (m + 1))^[r] a - (sd (m + 1))^[r + 1] a)) =
          a - (sd (m + 1))^[K] a := by
      intro K
      induction K with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        abel
    exact htele_gen N
  refine ⟨c, d, hc_XU, hd_XV, hbdry_cd, e, heT, b, hbX, ?_⟩
  rw [hcd]
  exact eq_sub_of_add_eq htele
