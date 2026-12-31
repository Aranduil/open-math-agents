import OMAStatements.S_mo_326629
-- Earlier partial proof by: claude-opus-5-6

namespace OMA.H6

open Set Topology Metric
open scoped Manifold ContinuousMap

universe u v w

/-! ### T1: the circle is a finite CW complex -/

section Circle

/-- One cell in dimension 0, one in dimension 1. -/
def CCell : ℕ → Type
  | 0 => Unit
  | 1 => Unit
  | _ + 2 => Empty

noncomputable def cHomeo : (Fin 1 → ℝ) ≃ₜ ℝ :=
  (Homeomorph.funUnique (Fin 1) ℝ).trans
    ((Homeomorph.addRight (1 : ℝ)).trans (Homeomorph.mulRight₀ (1 / 2 : ℝ) (by norm_num)))

theorem cHomeo_apply (x : Fin 1 → ℝ) : cHomeo x = (x 0 + 1) * (1 / 2) := rfl

theorem norm_fin_one (x : Fin 1 → ℝ) : ‖x‖ = |x 0| :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => by
    rw [Subsingleton.elim i 0]; exact le_rfl) (norm_le_pi_norm x 0)

noncomputable def cOne : OpenPartialHomeomorph (Fin 1 → ℝ) (AddCircle (1 : ℝ)) :=
  cHomeo.toOpenPartialHomeomorph.trans (AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0)

theorem cOne_apply (x : Fin 1 → ℝ) :
    cOne x = (((x 0 + 1) * (1 / 2) : ℝ) : AddCircle (1 : ℝ)) := rfl

theorem cOne_source : cOne.source = ball 0 1 := by
  ext x
  rw [mem_ball_zero_iff, norm_fin_one, abs_lt]
  have : x ∈ cOne.source ↔ (x 0 + 1) * (1 / 2) ∈ Ioo (0 : ℝ) (0 + 1) := by
    simp [cOne, cHomeo_apply]
  rw [this, mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem cOne_target : cOne.target = {(0 : AddCircle (1 : ℝ))}ᶜ := by
  ext x
  simp [cOne]

noncomputable def cMap : (n : ℕ) → CCell n → PartialEquiv (Fin n → ℝ) (AddCircle (1 : ℝ))
  | 0, _ => PartialEquiv.single 0 0
  | 1, _ => cOne.toPartialEquiv
  | _ + 2, i => i.elim

theorem c_eventually : ∀ᶠ n in Filter.atTop, IsEmpty (CCell n) :=
  Filter.eventually_atTop.2 ⟨2, fun n hn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact inferInstanceAs (IsEmpty Empty)⟩

theorem c_finite : ∀ n, Finite (CCell n)
  | 0 => inferInstanceAs (Finite Unit)
  | 1 => inferInstanceAs (Finite Unit)
  | _ + 2 => inferInstanceAs (Finite Empty)

theorem c_source : ∀ (n : ℕ) (i : CCell n), (cMap n i).source = ball 0 1
  | 0, _ => by
    ext x
    simp [cMap, PartialEquiv.single, Subsingleton.elim x 0]
  | 1, _ => cOne_source
  | _ + 2, i => i.elim

theorem c_cont : ∀ (n : ℕ) (i : CCell n), ContinuousOn (cMap n i) (closedBall 0 1)
  | 0, _ => continuous_of_discreteTopology.continuousOn
  | 1, _ => ((AddCircle.continuous_mk' (1 : ℝ)).comp cHomeo.continuous).continuousOn
  | _ + 2, i => i.elim

theorem c_symm : ∀ (n : ℕ) (i : CCell n), ContinuousOn (cMap n i).symm (cMap n i).target
  | 0, _ => continuousOn_const
  | 1, _ => cOne.continuousOn_symm
  | _ + 2, i => i.elim

theorem c_img (n : ℕ) (i : CCell n) : cMap n i '' ball 0 1 = (cMap n i).target := by
  rw [← c_source n i, PartialEquiv.image_source_eq_target]

theorem c_disj : (univ : Set (Σ n, CCell n)).PairwiseDisjoint
    (fun ni => cMap ni.1 ni.2 '' ball 0 1) := by
  have h01 : ∀ i j, Disjoint (cMap 0 i '' ball 0 1) (cMap 1 j '' ball 0 1) := fun i j => by
    rw [c_img, c_img]
    have : (cMap 1 j).target = {(0 : AddCircle (1 : ℝ))}ᶜ := cOne_target
    rw [this]
    exact disjoint_compl_right
  rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
  match n, m, i, j with
  | 0, 0, (), () => exact absurd rfl hne
  | 0, 1, i, j => exact h01 i j
  | 1, 0, i, j => exact (h01 j i).symm
  | 1, 1, (), () => exact absurd rfl hne
  | _ + 2, _, i, _ => exact i.elim
  | _, _ + 2, _, j => exact j.elim

theorem c_mapsTo : ∀ (n : ℕ) (i : CCell n),
    MapsTo (cMap n i) (sphere 0 1) (⋃ (m < n) (j : CCell m), cMap m j '' closedBall 0 1)
  | 0, _ => fun x hx => by
    rw [Subsingleton.elim x 0, mem_sphere_zero_iff_norm, norm_zero] at hx
    exact absurd hx zero_ne_one
  | 1, _ => fun x hx => by
    rw [mem_sphere_zero_iff_norm, norm_fin_one] at hx
    simp only [mem_iUnion]
    refine ⟨0, zero_lt_one, (), 0, by simp, ?_⟩
    change (0 : AddCircle (1 : ℝ)) = (((x 0 + 1) * (1 / 2) : ℝ) : AddCircle (1 : ℝ))
    rcases (abs_eq zero_le_one).1 hx with h | h
    · rw [h, show ((1 : ℝ) + 1) * (1 / 2) = 1 by norm_num]
      exact (AddCircle.coe_period (1 : ℝ)).symm
    · rw [h, show (-(1 : ℝ) + 1) * (1 / 2) = 0 by norm_num]
      rfl
  | _ + 2, i => i.elim

theorem c_one_mem (u : CCell 1) {z : AddCircle (1 : ℝ)} (hz : z ≠ 0) :
    z ∈ cMap 1 u '' ball 0 1 := by
  rw [c_img]
  have : (cMap 1 u).target = {(0 : AddCircle (1 : ℝ))}ᶜ := cOne_target
  rw [this]
  exact hz

theorem c_union : ⋃ (n : ℕ) (j : CCell n), cMap n j '' closedBall 0 1 = univ := by
  refine eq_univ_of_forall fun z => ?_
  simp only [mem_iUnion]
  by_cases hz : z = 0
  · exact ⟨0, (), 0, by simp, hz.symm⟩
  · exact ⟨1, (), image_mono ball_subset_closedBall (c_one_mem _ hz)⟩

/-- The circle as a CW complex in the sense of the statement. -/
noncomputable instance circleCW : CWComplex (univ : Set (AddCircle (1 : ℝ))) :=
  CWComplex.mkFinite univ CCell cMap c_eventually c_finite c_source c_cont c_symm c_disj c_mapsTo
    c_union

instance circle_finite : CWComplex.Finite (univ : Set (AddCircle (1 : ℝ))) :=
  CWComplex.finite_mkFinite univ CCell cMap c_eventually c_finite c_source c_cont c_symm c_disj
    c_mapsTo c_union

end Circle

/-! ### T2: direct limits along open embeddings -/

section Limit

variable {S : ℕ → Type u}

def tr (f : ∀ k, S k → S (k + 1)) {k m : ℕ} (h : k ≤ m) : S k → S m :=
  Nat.leRecOn h (fun {k} => f k)

theorem tr_self (f : ∀ k, S k → S (k + 1)) {k : ℕ} (x : S k) : tr f le_rfl x = x :=
  Nat.leRecOn_self x

theorem tr_succ (f : ∀ k, S k → S (k + 1)) {k m : ℕ} (h : k ≤ m) (x : S k) :
    tr f (h.trans m.le_succ) x = f m (tr f h x) :=
  Nat.leRecOn_succ h x

theorem tr_trans (f : ∀ k, S k → S (k + 1)) {k m l : ℕ} (h : k ≤ m) (h' : m ≤ l) (x : S k) :
    tr f (h.trans h') x = tr f h' (tr f h x) :=
  Nat.leRecOn_trans h h' x

theorem tr_isOpenEmbedding [∀ k, TopologicalSpace (S k)] (f : ∀ k, S k → S (k + 1))
    (hf : ∀ k, IsOpenEmbedding (f k)) {k m : ℕ} (h : k ≤ m) : IsOpenEmbedding (tr f h) := by
  induction m, h using Nat.le_induction with
  | base =>
    have : tr f (le_refl k) = id := funext fun x => tr_self f x
    rw [this]
    exact .id
  | succ m h ih =>
    have : tr f (h.trans m.le_succ) = f m ∘ tr f h := funext fun x => tr_succ f h x
    exact this ▸ (hf m).comp ih

def limSetoid (f : ∀ k, S k → S (k + 1)) : Setoid (Σ k, S k) where
  r x y := ∃ (m : ℕ) (hx : x.1 ≤ m) (hy : y.1 ≤ m), tr f hx x.2 = tr f hy y.2
  iseqv := ⟨fun x => ⟨x.1, le_rfl, le_rfl, rfl⟩, fun ⟨m, hx, hy, e⟩ => ⟨m, hy, hx, e.symm⟩,
    fun ⟨m, hx, hy, e⟩ ⟨l, hy', hz, e'⟩ => ⟨max m l, hx.trans (le_max_left _ _),
      hz.trans (le_max_right _ _), by
        rw [tr_trans f hx (le_max_left _ _), e, ← tr_trans, tr_trans f hz (le_max_right _ _), ← e',
          ← tr_trans]⟩⟩

/-- The direct limit of the sequence. -/
def Lim (f : ∀ k, S k → S (k + 1)) : Type u := Quotient (limSetoid f)

def incl (f : ∀ k, S k → S (k + 1)) (k : ℕ) (x : S k) : Lim f := Quotient.mk (limSetoid f) ⟨k, x⟩

theorem incl_eq_iff (f : ∀ k, S k → S (k + 1)) {k l : ℕ} (x : S k) (y : S l) :
    incl f k x = incl f l y ↔ ∃ (m : ℕ) (hx : k ≤ m) (hy : l ≤ m), tr f hx x = tr f hy y :=
  Quotient.eq (r := limSetoid f)

theorem incl_succ (f : ∀ k, S k → S (k + 1)) (k : ℕ) (x : S k) :
    incl f (k + 1) (f k x) = incl f k x := by
  refine (incl_eq_iff f _ _).2 ⟨k + 1, le_rfl, k.le_succ, ?_⟩
  have := tr_succ f (le_refl k) x
  rw [tr_self] at this ⊢
  exact this.symm

theorem incl_cover (f : ∀ k, S k → S (k + 1)) : (⋃ k, range (incl f k)) = univ := by
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨⟨k, x⟩, rfl⟩ := Quotient.exists_rep z
  exact mem_iUnion.2 ⟨k, x, rfl⟩

instance [∀ k, TopologicalSpace (S k)] (f : ∀ k, S k → S (k + 1)) : TopologicalSpace (Lim f) :=
  inferInstanceAs (TopologicalSpace (Quotient (limSetoid f)))

theorem isOpen_lim [∀ k, TopologicalSpace (S k)] (f : ∀ k, S k → S (k + 1)) {U : Set (Lim f)} :
    IsOpen U ↔ ∀ k, IsOpen (incl f k ⁻¹' U) := by
  have h1 : IsOpen U ↔ IsOpen ((Quotient.mk (limSetoid f)) ⁻¹' U) := Iff.rfl
  rw [h1, isOpen_sigma_iff]
  rfl

theorem incl_isOpenEmbedding [∀ k, TopologicalSpace (S k)] (f : ∀ k, S k → S (k + 1))
    (hf : ∀ k, IsOpenEmbedding (f k)) (k : ℕ) : IsOpenEmbedding (incl f k) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact continuous_def.2 fun U hU => (isOpen_lim f).1 hU k
  · intro x y h
    obtain ⟨m, hx, hy, e⟩ := (incl_eq_iff f x y).1 h
    exact (tr_isOpenEmbedding f hf hx).injective e
  · intro U hU
    refine (isOpen_lim f).2 fun l => ?_
    have : incl f l ⁻¹' (incl f k '' U) =
        ⋃ (m : ℕ) (hk : k ≤ m) (hl : l ≤ m), tr f hl ⁻¹' (tr f hk '' U) := by
      ext y
      simp only [mem_preimage, mem_image, mem_iUnion]
      constructor
      · rintro ⟨x, hx, e⟩
        obtain ⟨m, hk, hl, e'⟩ := (incl_eq_iff f x y).1 e
        exact ⟨m, hk, hl, x, hx, e'⟩
      · rintro ⟨m, hk, hl, x, hx, e'⟩
        exact ⟨x, hx, (incl_eq_iff f x y).2 ⟨m, hk, hl, e'⟩⟩
    rw [this]
    exact isOpen_iUnion fun m => isOpen_iUnion fun hk => isOpen_iUnion fun hl =>
      ((tr_isOpenEmbedding f hf hk).isOpenMap U hU).preimage (tr_isOpenEmbedding f hf hl).continuous

variable [∀ k, TopologicalSpace (S k)] {f : ∀ k, S k → S (k + 1)}
  {M : Type v} [TopologicalSpace M] {i : ∀ k, S k → M}

theorem range_mono (hif : ∀ k x, i (k + 1) (f k x) = i k x) : Monotone fun k => range (i k) :=
  monotone_nat_of_le_succ fun k => by
    rintro _ ⟨x, rfl⟩
    exact ⟨f k x, hif k x⟩

theorem lim_t2 [∀ k, T2Space (S k)] (hi : ∀ k, IsOpenEmbedding (i k))
    (hif : ∀ k x, i (k + 1) (f k x) = i k x) (hU : (⋃ k, range (i k)) = univ) : T2Space M := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hU ▸ mem_univ x : x ∈ ⋃ k, range (i k))
  obtain ⟨l, hl⟩ := mem_iUnion.1 (hU ▸ mem_univ y : y ∈ ⋃ k, range (i k))
  obtain ⟨a, rfl⟩ := range_mono hif (le_max_left k l) hk
  obtain ⟨b, rfl⟩ := range_mono hif (le_max_right k l) hl
  obtain ⟨U, V, hUo, hVo, ha, hb, hd⟩ := t2_separation (fun h => hxy (congrArg _ h) : a ≠ b)
  exact ⟨_, _, (hi _).isOpenMap U hUo, (hi _).isOpenMap V hVo, mem_image_of_mem _ ha,
    mem_image_of_mem _ hb, (disjoint_image_iff (hi _).injective).2 hd⟩

theorem lim_secondCountable [∀ k, SecondCountableTopology (S k)]
    (hi : ∀ k, IsOpenEmbedding (i k)) (hU : (⋃ k, range (i k)) = univ) :
    SecondCountableTopology M := by
  have : ∀ k, SecondCountableTopology (range (i k)) := fun k =>
    (hi k).isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover
    (fun k => (hi k).isOpen_range) hU

theorem lim_connected [∀ k, ConnectedSpace (S k)] (hi : ∀ k, IsOpenEmbedding (i k))
    (hif : ∀ k x, i (k + 1) (f k x) = i k x) (hU : (⋃ k, range (i k)) = univ) :
    ConnectedSpace M := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (S 0))
  have h : IsPreconnected (univ : Set M) := hU ▸ isPreconnected_iUnion
    ⟨i 0 x, mem_iInter.2 fun k => range_mono hif (Nat.zero_le k) ⟨x, rfl⟩⟩
    fun k => isPreconnected_range (hi k).continuous
  exact { isPreconnected_univ := h, toNonempty := ⟨i 0 x⟩ }

end Limit

/-! ### Manifolds glued along an open cover by manifolds -/

section Glue

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} {S : ι → Type u}
  [∀ k, TopologicalSpace (S k)] [∀ k, ChartedSpace E (S k)] {M : Type v} [TopologicalSpace M]
  {i : ∀ k, S k → M}

/-- The charts of the pieces, seen in `M`. -/
def gAtlas (hi : ∀ k, IsOpenEmbedding (i k)) : Set (OpenPartialHomeomorph M E) :=
  {ψ | ∃ (k : ι) (_ : Nonempty (S k)), ∃ e ∈ atlas E (S k),
    ψ = ((hi k).toOpenPartialHomeomorph (i k)).symm.trans e}

theorem exists_chart (hi : ∀ k, IsOpenEmbedding (i k)) (hU : (⋃ k, range (i k)) = univ) (x : M) :
    ∃ ψ ∈ gAtlas (E := E) hi, x ∈ ψ.source := by
  obtain ⟨k, y, rfl⟩ := mem_iUnion.1 (hU ▸ mem_univ x : x ∈ ⋃ k, range (i k))
  have : Nonempty (S k) := ⟨y⟩
  refine ⟨_, ⟨k, this, chartAt E y, chart_mem_atlas E y, rfl⟩, ?_⟩
  simp [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

noncomputable abbrev gluedCharts (hi : ∀ k, IsOpenEmbedding (i k))
    (hU : (⋃ k, range (i k)) = univ) : ChartedSpace E M where
  atlas := gAtlas hi
  chartAt x := (exists_chart hi hU x).choose
  mem_chart_source x := (exists_chart hi hU x).choose_spec.2
  chart_mem_atlas x := (exists_chart hi hU x).choose_spec.1

/-- A space covered by open embeddings of `C^n` manifolds with `C^n` transition maps. -/
theorem glued_isManifold {n : WithTop ℕ∞} [∀ k, IsManifold 𝓘(ℝ, E) n (S k)]
    (hi : ∀ k, IsOpenEmbedding (i k)) (hU : (⋃ k, range (i k)) = univ)
    (ht : ∀ k l, ∃ φ : S k → S l, (∀ x, i k x ∈ range (i l) → i l (φ x) = i k x) ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n φ (i k ⁻¹' range (i l))) :
    letI := gluedCharts (E := E) hi hU
    IsManifold 𝓘(ℝ, E) n M := by
  letI := gluedCharts (E := E) hi hU
  refine isManifold_of_contDiffOn 𝓘(ℝ, E) n M ?_
  rintro _ _ ⟨k, _, a, ha, rfl⟩ ⟨l, _, b, hb, rfl⟩
  obtain ⟨φ, hφ, hφc⟩ := ht k l
  have ha' := IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E)) (n := n) ha
  have hb' := IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E)) (n := n) hb
  have hs : ∀ x, i k x ∈ range (i l) →
      ((hi l).toOpenPartialHomeomorph (i l)).symm (i k x) = φ x := fun x hx => by
    rw [← hφ x hx, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  have key : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n (b ∘ φ ∘ a.symm)
      {x | x ∈ a.target ∧ i k (a.symm x) ∈ range (i l) ∧ φ (a.symm x) ∈ b.source} :=
    (contMDiffOn_of_mem_maximalAtlas hb').comp
      (hφc.comp ((contMDiffOn_symm_of_mem_maximalAtlas ha').mono fun x hx => hx.1)
        fun x hx => hx.2.1) fun x hx => hx.2.2
  have hsub : ∀ x ∈ 𝓘(ℝ, E).symm ⁻¹' ((((hi k).toOpenPartialHomeomorph (i k)).symm.trans a).symm.trans
      (((hi l).toOpenPartialHomeomorph (i l)).symm.trans b)).source ∩ range 𝓘(ℝ, E),
      x ∈ a.target ∧ i k (a.symm x) ∈ range (i l) ∧ φ (a.symm x) ∈ b.source := fun x hx => by
    have h : x ∈ a.target ∧ i k (a.symm x) ∈ range (i l) ∧
        ((hi l).toOpenPartialHomeomorph (i l)).symm (i k (a.symm x)) ∈ b.source := by
      simpa using hx
    exact ⟨h.1, h.2.1, hs _ h.2.1 ▸ h.2.2⟩
  refine ((contMDiffOn_iff_contDiffOn.1 key).mono hsub).congr fun x hx => ?_
  have := hs _ (hsub x hx).2.1
  simp [this]

end Glue

section LimitManifold

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : ℕ → Type u}
  [∀ k, TopologicalSpace (S k)] [∀ k, ChartedSpace E (S k)]
  {f : ∀ k, S k → S (k + 1)} {M : Type v} [TopologicalSpace M] {i : ∀ k, S k → M}

/-- Transition maps of a tower whose steps have `C^n` inverses on their ranges. -/
theorem tower_transition {n : WithTop ℕ∞}
    (hfC : ∀ k, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) n (f k)) (g : ∀ k, S (k + 1) → S k)
    (hgf : ∀ k x, g k (f k x) = x)
    (hgC : ∀ k, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n (g k) (range (f k)))
    (hi : ∀ k, Function.Injective (i k)) (hif : ∀ k x, i (k + 1) (f k x) = i k x) (k l : ℕ) :
    ∃ φ : S k → S l, (∀ x, i k x ∈ range (i l) → i l (φ x) = i k x) ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n φ (i k ⁻¹' range (i l)) := by
  have hm : Monotone fun k => range (i k) := monotone_nat_of_le_succ fun k => by
    rintro _ ⟨x, rfl⟩
    exact ⟨f k x, hif k x⟩
  rcases le_total k l with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have up : ∀ d, ∃ φ : S k → S (k + d), (∀ x, i (k + d) (φ x) = i k x) ∧
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) n φ := fun d => by
      induction d with
      | zero => exact ⟨id, fun _ => rfl, contMDiff_id⟩
      | succ d ih =>
        obtain ⟨φ, h1, h2⟩ := ih
        exact ⟨f (k + d) ∘ φ, fun x => (hif _ _).trans (h1 x), (hfC _).comp h2⟩
    obtain ⟨φ, h1, h2⟩ := up d
    exact ⟨φ, fun x _ => h1 x, h2.contMDiffOn⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction d with
    | zero => exact ⟨id, fun _ _ => rfl, contMDiffOn_id⟩
    | succ d ih =>
      obtain ⟨φ, h1, h2⟩ := ih
      have key : ∀ x : S (l + d + 1), i (l + d + 1) x ∈ range (i l) →
          x ∈ range (f (l + d)) ∧ i (l + d) (g (l + d) x) = i (l + d + 1) x := fun x hx => by
        obtain ⟨w, hw⟩ := hm (Nat.le_add_right l d) hx
        have : x = f (l + d) w := hi _ (hw.symm.trans (hif _ _).symm)
        subst this
        exact ⟨⟨w, rfl⟩, by rw [hgf, hif]⟩
      refine ⟨φ ∘ g (l + d), fun x hx => ?_, h2.comp ((hgC _).mono fun x hx => (key x hx).1)
        fun x hx => ?_⟩
      · exact (h1 _ (by rw [(key x hx).2]; exact hx)).trans (key x hx).2
      · change i (l + d) (g (l + d) x) ∈ range (i l)
        rw [(key x hx).2]
        exact hx

/-- **T2.** The limit of a tower of connected manifolds along `C^n` open embeddings with `C^n`
inverses is a manifold of the kind used in the statement. -/
theorem exists_limit_manifold {n : WithTop ℕ∞} [∀ k, IsManifold 𝓘(ℝ, E) n (S k)]
    [∀ k, T2Space (S k)] [∀ k, SecondCountableTopology (S k)] [∀ k, ConnectedSpace (S k)]
    (hf : ∀ k, IsOpenEmbedding (f k)) (hfC : ∀ k, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) n (f k))
    (g : ∀ k, S (k + 1) → S k) (hgf : ∀ k x, g k (f k x) = x)
    (hgC : ∀ k, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n (g k) (range (f k))) :
    ∃ (L : Type u) (_ : TopologicalSpace L) (_ : ChartedSpace E L) (j : ∀ k, S k → L),
      T2Space L ∧ SecondCountableTopology L ∧ ConnectedSpace L ∧ IsManifold 𝓘(ℝ, E) n L ∧
      (∀ k, IsOpenEmbedding (j k)) ∧ (∀ k x, j (k + 1) (f k x) = j k x) ∧
      Monotone (fun k => range (j k)) ∧ (⋃ k, range (j k)) = univ := by
  have hi := incl_isOpenEmbedding f hf
  exact ⟨Lim f, inferInstance, gluedCharts hi (incl_cover f), incl f,
    lim_t2 hi (incl_succ f) (incl_cover f), lim_secondCountable hi (incl_cover f),
    lim_connected hi (incl_succ f) (incl_cover f),
    glued_isManifold hi (incl_cover f)
      (tower_transition hfC g hgf hgC (fun k => (hi k).injective) (incl_succ f)),
    hi, incl_succ f, range_mono (incl_succ f), incl_cover f⟩

end LimitManifold

/-! ### T3: homotopy type of a tower with a core -/

section Tower

variable {Y : Type u}

/-- Run the `k`-th homotopy, then the next, with speeds interpolating between the `k`-th alone
(at `t = k`) and the next alone (at `t = k + 1`). Same as in helper 3. -/
noncomputable def stage (N : ℕ → Y → ℝ → Y) (k : ℕ) (y : Y) (t s : ℝ) : Y :=
  N (k + 1) (N k y (s * min 1 (2 - 2 * (t - k)))) (s * min 1 (2 * (t - k)))

noncomputable def glue (N : ℕ → Y → ℝ → Y) (y : Y) (t s : ℝ) : Y := stage N ⌊t⌋₊ y t s

theorem glue_eq_stage {W : ℕ → Set Y} {N : ℕ → Y → ℝ → Y} (hm : Monotone W)
    (h0 : ∀ k, ∀ y ∈ W k, N k y 0 = y) (hN : ∀ k, ∀ y ∈ W k, ∀ s, N k y s ∈ W (k + 1))
    {k : ℕ} {t : ℝ} (ht : t ∈ Icc (k : ℝ) (k + 1)) {y : Y} (hy : y ∈ W k) (s : ℝ) :
    glue N y t s = stage N k y t s := by
  rcases ht.2.lt_or_eq with h | h
  · have : ⌊t⌋₊ = k := (Nat.floor_eq_iff (k.cast_nonneg.trans ht.1)).2 ⟨ht.1, h⟩
    rw [glue, this]
  · have h' : t = ((k + 1 : ℕ) : ℝ) := by rw [h]; push_cast; rfl
    have hy' : y ∈ W (k + 1) := hm k.le_succ hy
    have e1 : glue N y t s = N (k + 1) y s := by
      rw [glue, h', Nat.floor_natCast, stage]
      norm_num
      exact h0 _ _ (hN _ _ hy' _)
    have e2 : stage N k y t s = N (k + 1) y s := by
      rw [stage, h]
      norm_num
      rw [h0 _ _ hy]
    rw [e1, e2]

/-- Continuity can be checked on the pieces `t ∈ [k, k + 1]`. -/
theorem continuous_pieces {Z : Type v} {T : Type w} [TopologicalSpace Z] [TopologicalSpace T]
    {t : Z → ℝ} (ht : Continuous t) (ht0 : ∀ z, 0 ≤ t z) {G : Z → T} (g : ℕ → Z → T)
    (hg : ∀ k : ℕ, ContinuousOn (g k) (t ⁻¹' Icc (k : ℝ) (k + 1)))
    (e : ∀ k : ℕ, ∀ z ∈ t ⁻¹' Icc (k : ℝ) (k + 1), G z = g k z) : Continuous G := by
  have hlf : LocallyFinite fun k : ℕ => Icc (k : ℝ) (k + 1) := fun x => by
    refine ⟨Iio (x + 1), Iio_mem_nhds (lt_add_one x), (finite_lt_nat (⌈x + 1⌉₊)).subset ?_⟩
    rintro k ⟨r, hr1, hr2⟩
    exact Nat.cast_lt.1 ((hr1.1.trans_lt hr2).trans_le (Nat.le_ceil _))
  refine (hlf.preimage_continuous ht).continuous ?_ (fun k => isClosed_Icc.preimage ht)
    fun k => (hg k).congr (e k)
  exact eq_univ_of_forall fun z => mem_iUnion.2
    ⟨⌊t z⌋₊, Nat.floor_le (ht0 z), (Nat.lt_floor_add_one _).le⟩

variable [TopologicalSpace Y]

theorem continuous_glue {W : ℕ → Set Y} {N : ℕ → Y → ℝ → Y} (hm : Monotone W)
    (hc : ∀ k, ContinuousOn (fun p : Y × ℝ => N k p.1 p.2) (W k ×ˢ univ))
    (h0 : ∀ k, ∀ y ∈ W k, N k y 0 = y) (hN : ∀ k, ∀ y ∈ W k, ∀ s, N k y s ∈ W (k + 1))
    {Z : Type v} [TopologicalSpace Z] {y : Z → Y} {t s : Z → ℝ} (hy : Continuous y)
    (ht : Continuous t) (hs : Continuous s) (ht0 : ∀ z, 0 ≤ t z)
    (hW : ∀ z, ∀ k : ℕ, t z ≤ k + 1 → y z ∈ W k) :
    Continuous fun z => glue N (y z) (t z) (s z) := by
  refine continuous_pieces ht ht0 (fun k z => stage N k (y z) (t z) (s z)) (fun k => ?_)
    fun k z hz => glue_eq_stage hm h0 hN hz (hW z k hz.2) _
  have c1 : ContinuousOn (fun z => N k (y z) (s z * min 1 (2 - 2 * (t z - k))))
      (t ⁻¹' Icc (k : ℝ) (k + 1)) :=
    (hc k).comp (f := fun z => (y z, s z * min 1 (2 - 2 * (t z - k))))
      (Continuous.continuousOn (by fun_prop)) fun z hz => ⟨hW z k hz.2, mem_univ _⟩
  exact (hc (k + 1)).comp
    (f := fun z => (N k (y z) (s z * min 1 (2 - 2 * (t z - k))), s z * min 1 (2 * (t z - k))))
    (c1.prodMk (Continuous.continuousOn (by fun_prop)))
    fun z hz => ⟨hN k _ (hW z k hz.2) _, mem_univ _⟩

/-- A function that grows along an increasing open exhaustion. -/
theorem exists_growth [NormalSpace Y] [ParacompactSpace Y] {W : ℕ → Set Y}
    (ho : ∀ k, IsOpen (W k)) (hm : Monotone W) (hU : (⋃ k, W k) = univ) :
    ∃ f : C(Y, ℝ), (∀ y, 2 ≤ f y) ∧ ∀ y, ∀ k : ℕ, y ∉ W k → (k : ℝ) + 2 ≤ f y := by
  obtain ⟨f, hf⟩ := exists_continuous_forall_mem_convex_of_local_const (X := Y) (E := ℝ)
    (t := fun y => {r : ℝ | 2 ≤ r ∧ ∀ k : ℕ, y ∉ W k → (k : ℝ) + 2 ≤ r})
    (fun y => by
      have : {r : ℝ | 2 ≤ r ∧ ∀ k : ℕ, y ∉ W k → (k : ℝ) + 2 ≤ r} =
          Ici 2 ∩ ⋂ k : ℕ, ⋂ _ : y ∉ W k, Ici ((k : ℝ) + 2) := by
        ext r; simp
      rw [this]
      exact (convex_Ici 2).inter (convex_iInter₂ fun k _ => convex_Ici _))
    (fun y => by
      obtain ⟨n, hn⟩ := mem_iUnion.1 (hU ▸ mem_univ y : y ∈ ⋃ k, W k)
      refine ⟨(n : ℝ) + 2, Filter.eventually_of_mem ((ho _).mem_nhds hn) fun z hz =>
        ⟨by linarith [n.cast_nonneg (α := ℝ)], fun k hk => ?_⟩⟩
      have : k ≤ n := by
        by_contra h
        exact hk (hm (not_le.1 h).le hz)
      have : (k : ℝ) ≤ n := by exact_mod_cast this
      linarith)
  exact ⟨f, fun y => (hf y).1, fun y k => (hf y).2 k⟩

section OverX

variable {X : Type v} [TopologicalSpace X]

/-- The inclusion of `A` in `B` is homotopic inside `B`, relative to the core `c`, to `c ∘ p` for some
`p` with `p ∘ c = id`. The map `p` belongs to the stage and need not agree with other stages. -/
def CoreIn (c : X → Y) (A B : Set Y) : Prop :=
  ∃ (p : Y → X) (N : Y → ℝ → Y), ContinuousOn p A ∧
    ContinuousOn (fun q : Y × ℝ => N q.1 q.2) (A ×ˢ univ) ∧ (∀ x, p (c x) = x) ∧
    (∀ y ∈ A, ∀ s, N y s ∈ B) ∧ (∀ y ∈ A, N y 0 = y) ∧ (∀ y ∈ A, N y 1 = c (p y)) ∧
    ∀ x s, N (c x) s = c x

theorem homotopyEquiv_of_function {W : ℕ → Set Y} (hm : Monotone W) (c : C(X, Y))
    (hN : ∀ k, CoreIn c (W k) (W (k + 1))) (f : C(Y, ℝ))
    (hf2 : ∀ y, 2 ≤ f y) (hf : ∀ y, ∀ k : ℕ, y ∉ W k → (k : ℝ) + 2 ≤ f y) :
    ∃ e : Y ≃ₕ X, e.invFun = c := by
  choose p N hp hc hpc hNW h0 h1 hcr using hN
  have hfW : ∀ y, ∀ k : ℕ, f y ≤ k + 1 → y ∈ W k := fun y k hk => by
    by_contra hy
    linarith [hf y k hy]
  let R : Y → X := fun y => p (⌊f y⌋₊ + 1) (N ⌊f y⌋₊ y (min 1 (2 - 2 * (f y - ⌊f y⌋₊))))
  have hR : Continuous R := by
    refine continuous_pieces f.continuous (fun y => by linarith [hf2 y])
      (fun k y => p (k + 1) (N k y (min 1 (2 - 2 * (f y - k))))) (fun k => ?_) fun k y hy => ?_
    · exact (hp (k + 1)).comp ((hc k).comp (f := fun y => (y, min 1 (2 - 2 * (f y - k))))
        (Continuous.continuousOn (by fun_prop)) fun y hy => ⟨hfW y k hy.2, mem_univ _⟩)
        fun y hy => hNW k _ (hfW y k hy.2) _
    · have hyW : y ∈ W k := hfW y k hy.2
      rcases hy.2.lt_or_eq with h | h
      · have : ⌊f y⌋₊ = k := (Nat.floor_eq_iff (k.cast_nonneg.trans hy.1)).2 ⟨hy.1, h⟩
        simp only [R, this]
      · have h' : f y = ((k + 1 : ℕ) : ℝ) := by rw [h]; push_cast; rfl
        have e1 : R y = p (k + 1) y := by
          simp only [R, h', Nat.floor_natCast]
          rw [sub_self, mul_zero, sub_zero, min_eq_left one_le_two,
            h1 _ _ (hm k.le_succ hyW), hpc]
        rw [e1, h]
        norm_num
        rw [h0 _ _ hyW]
  have hend : ∀ y, glue N y (f y) 1 = c (R y) := fun y => by
    have hy := hfW y ⌊f y⌋₊ (Nat.lt_floor_add_one _).le
    rw [glue, stage, one_mul, one_mul]
    rcases le_total (f y - ⌊f y⌋₊) (1 / 2) with h | h
    · have e : min 1 (2 - 2 * (f y - ⌊f y⌋₊)) = 1 := min_eq_left (by linarith)
      simp only [R]
      rw [e, h1 _ _ hy, hcr, hpc]
    · rw [min_eq_left (by linarith : (1 : ℝ) ≤ 2 * (f y - ⌊f y⌋₊)), h1 _ _ (hNW _ _ hy _)]
  have C1 : Continuous fun p : unitInterval × Y => glue N p.2 (f p.2) (p.1 : ℝ) :=
    continuous_glue hm hc h0 hNW (by fun_prop) (by fun_prop) (by fun_prop)
      (fun p => by linarith [hf2 p.2]) fun p k hk => hfW _ _ hk
  let r : C(Y, X) := ⟨R, hR⟩
  have H1 : (ContinuousMap.id Y).Homotopic (c.comp r) := by
    refine ⟨⟨⟨_, C1⟩, fun y => ?_, fun y => ?_⟩⟩
    · have hy := hfW y ⌊f y⌋₊ (Nat.lt_floor_add_one _).le
      simp [glue, stage, h0 _ _ hy, h0 _ _ (hm (Nat.le_succ _) hy)]
    · simpa [r] using hend y
  refine ⟨⟨r, c, H1.symm, ?_⟩, rfl⟩
  have : r.comp c = ContinuousMap.id X := ContinuousMap.ext fun x => by
    change R (c x) = x
    simp only [R, hcr, hpc]
  rw [this]

/-- **T3, general form.** An increasing open exhaustion with a common core `c`, each stage
deforming inside the next one, relative to `c`, to `c ∘ p k` with `p k ∘ c = id`: then `c` is a
homotopy equivalence. No global retraction is assumed. -/
theorem homotopyEquiv_of_core [NormalSpace Y] [ParacompactSpace Y] {W : ℕ → Set Y}
    (ho : ∀ k, IsOpen (W k)) (hm : Monotone W) (hU : (⋃ k, W k) = univ) (c : C(X, Y))
    (hN : ∀ k, CoreIn c (W k) (W (k + 1))) : ∃ e : Y ≃ₕ X, e.invFun = c := by
  obtain ⟨f, hf2, hf⟩ := exists_growth ho hm hU
  exact homotopyEquiv_of_function hm c hN f hf2 hf

/-- The core `c` is a strong deformation retract of `T`. -/
def CoreRetract {T : Type w} [TopologicalSpace T] (c : C(X, T)) : Prop :=
  ∃ (p : C(T, X)) (N : C(T × ℝ, T)), (∀ x, p (c x) = x) ∧ (∀ y, N (y, 0) = y) ∧
    (∀ y, N (y, 1) = c (p y)) ∧ ∀ x s, N (c x, s) = c x

/-- T3 for a limit as produced by T2, with data on the pieces only. -/
theorem lim_homotopyEquiv {S : ℕ → Type w} [∀ k, TopologicalSpace (S k)] [∀ k, Nonempty (S k)]
    {f : ∀ k, S k → S (k + 1)} [NormalSpace Y] [ParacompactSpace Y] {i : ∀ k, S k → Y}
    (hi : ∀ k, IsOpenEmbedding (i k)) (hif : ∀ k x, i (k + 1) (f k x) = i k x)
    (hU : (⋃ k, range (i k)) = univ) (c : ∀ k, C(X, S k))
    (hcf : ∀ k x, c (k + 1) x = f k (c k x)) (hr : ∀ k, CoreRetract (c k)) :
    ∃ e : Y ≃ₕ X, ∀ x, e.invFun x = i 0 (c 0 x) := by
  have hm : Monotone fun k => range (i k) := range_mono hif
  have hck : ∀ k x, i k (c k x) = i 0 (c 0 x) := fun k x => by
    induction k with
    | zero => rfl
    | succ k ih => rw [hcf, hif, ih]
  let cM : C(X, Y) := ⟨fun x => i 0 (c 0 x), (hi 0).continuous.comp (c 0).continuous⟩
  obtain ⟨e, he⟩ := homotopyEquiv_of_core (fun k => (hi k).isOpen_range) hm hU cM fun k => by
    obtain ⟨p, N, hpc, h0, h1, hcr⟩ := hr k
    let e := (hi k).toOpenPartialHomeomorph (i k)
    have he : ∀ y, e.symm (i k y) = y := fun y =>
      IsOpenEmbedding.toOpenPartialHomeomorph_left_inv (i k) (hi k)
    have hce : ContinuousOn e.symm (range (i k)) := by simpa [e] using e.continuousOn_symm
    have hcM : ∀ x, e.symm (cM x) = c k x := fun x => by
      rw [show cM x = i k (c k x) from (hck k x).symm, he]
    refine ⟨fun y => p (e.symm y), fun y s => i k (N (e.symm y, s)),
      p.continuous.comp_continuousOn hce, ?_, fun x => ?_, fun y hy s => ?_, ?_, ?_, fun x s => ?_⟩
    · exact ((hi k).continuous.comp N.continuous).comp_continuousOn
        ((hce.comp continuousOn_fst fun q hq => hq.1).prodMk continuousOn_snd)
    · beta_reduce
      rw [hcM, hpc]
    · exact hm k.le_succ ⟨_, rfl⟩
    · rintro _ ⟨y, rfl⟩
      beta_reduce
      rw [he, h0]
    · rintro _ ⟨y, rfl⟩
      beta_reduce
      rw [he, h1]
      exact hck k _
    · beta_reduce
      rw [hcM, hcr]
      exact hck k x
  exact ⟨e, fun x => by rw [he]; rfl⟩

theorem CoreRetract.of_homeo {T : Type w} {T' : Type*} [TopologicalSpace T] [TopologicalSpace T']
    (h : T ≃ₜ T') {c : C(X, T)} {c' : C(X, T')} (hc : ∀ x, h (c x) = c' x)
    (hr : CoreRetract c') : CoreRetract c := by
  obtain ⟨p, N, hpc, h0, h1, hcr⟩ := hr
  refine ⟨⟨fun y => p (h y), by fun_prop⟩, ⟨fun q => h.symm (N (h q.1, q.2)), by fun_prop⟩,
    fun x => ?_, fun y => ?_, fun y => ?_, fun x s => ?_⟩
  · simp [hc, hpc]
  · simp [h0]
  · simp [h1, ← hc]
  · simp [hc, hcr]
    simp [← hc]

end OverX

/-! ### Solid tori -/

section Torus

variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An embedded circle of winding number one in `V × circle` is a strong deformation retract. -/
theorem coreRetract_torus (c : C(AddCircle (1 : ℝ), V × AddCircle (1 : ℝ)))
    (hc : Function.Injective c) (u : C(AddCircle (1 : ℝ), ℝ))
    (hu : ∀ x, (c x).2 = x + (u x : AddCircle (1 : ℝ))) : CoreRetract c := by
  obtain ⟨U, hU⟩ := ContinuousMap.exists_extension (c.continuous.isClosedEmbedding hc) u
  have hUc : ∀ x, U (c x) = u x := fun x => DFunLike.congr_fun hU x
  have hq : Continuous fun t : ℝ => (t : AddCircle (1 : ℝ)) := AddCircle.continuous_mk' 1
  let p : C(V × AddCircle (1 : ℝ), AddCircle (1 : ℝ)) :=
    ⟨fun y => y.2 - (U y : AddCircle (1 : ℝ)), continuous_snd.sub (hq.comp U.continuous)⟩
  have hp : ∀ y, p y = y.2 - (U y : AddCircle (1 : ℝ)) := fun _ => rfl
  have hpc : ∀ x, p (c x) = x := fun x => by rw [hp, hUc, hu, add_sub_cancel_right]
  refine ⟨p, ⟨fun q => ((1 - q.2) • q.1.1 + q.2 • (c (p q.1)).1,
    q.1.2 + ((q.2 * (u (p q.1) - U q.1) : ℝ) : AddCircle (1 : ℝ))), ?_⟩, hpc, fun y => ?_,
    fun y => ?_, fun x s => ?_⟩
  · exact Continuous.prodMk (by fun_prop) ((continuous_snd.comp continuous_fst).add
      (hq.comp (by fun_prop)))
  · simp
  · refine Prod.ext (by simp) ?_
    simp only [ContinuousMap.coe_mk, one_mul]
    rw [hu, hp, AddCircle.coe_sub]
    abel
  · refine Prod.ext ?_ ?_
    · simp only [ContinuousMap.coe_mk, hpc]
      rw [← add_smul, sub_add_cancel, one_smul]
    · simp [hpc, hUc]

def coreSeq {S : ℕ → Type u} [∀ k, TopologicalSpace (S k)] {X : Type w} [TopologicalSpace X]
    (f : ∀ k, C(S k, S (k + 1))) (c : C(X, S 0)) : ∀ k, C(X, S k)
  | 0 => c
  | k + 1 => (f k).comp (coreSeq f c k)

/-- **Limits of solid tori are homotopy equivalent to the circle.** The pieces are homeomorphic to
`V × circle`, and each step has winding number one: it moves the circle coordinate by a real
function `θ k`. -/
theorem torus_limit {S : ℕ → Type u} [∀ k, TopologicalSpace (S k)]
    (h : ∀ k, S k ≃ₜ V × AddCircle (1 : ℝ)) {f : ∀ k, S k → S (k + 1)}
    (hf : ∀ k, IsOpenEmbedding (f k)) (θ : ∀ k, C(S k, ℝ))
    (hθ : ∀ k y, (h (k + 1) (f k y)).2 = (h k y).2 + (θ k y : AddCircle (1 : ℝ)))
    {M : Type w} [TopologicalSpace M] [NormalSpace M] [ParacompactSpace M] {i : ∀ k, S k → M}
    (hi : ∀ k, IsOpenEmbedding (i k)) (hif : ∀ k x, i (k + 1) (f k x) = i k x)
    (hU : (⋃ k, range (i k)) = univ) : Nonempty (M ≃ₕ AddCircle (1 : ℝ)) := by
  have : ∀ k, Nonempty (S k) := fun k => ⟨(h k).symm (0, 0)⟩
  let F : ∀ k, C(S k, S (k + 1)) := fun k => ⟨f k, (hf k).continuous⟩
  let c0 : C(AddCircle (1 : ℝ), S 0) := ⟨fun x => (h 0).symm (0, x), by fun_prop⟩
  have hinj : ∀ k, Function.Injective (coreSeq F c0 k) := fun k => by
    induction k with
    | zero => exact fun x y e => congrArg Prod.snd ((h 0).symm.injective e)
    | succ k ih => exact (hf k).injective.comp ih
  have hu : ∀ k, ∃ u : C(AddCircle (1 : ℝ), ℝ), ∀ x,
      (h k (coreSeq F c0 k x)).2 = x + (u x : AddCircle (1 : ℝ)) := fun k => by
    induction k with
    | zero => exact ⟨0, fun x => by simp [coreSeq, c0]⟩
    | succ k ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨u + (θ k).comp (coreSeq F c0 k), fun x => ?_⟩
      change (h (k + 1) (f k (coreSeq F c0 k x))).2 = _
      rw [hθ, hu, ContinuousMap.add_apply, AddCircle.coe_add, add_assoc]
      rfl
  obtain ⟨e, -⟩ := lim_homotopyEquiv hi hif hU (coreSeq F c0) (fun _ _ => rfl) fun k => by
    obtain ⟨u, hu⟩ := hu k
    exact CoreRetract.of_homeo (h k)
      (c' := ⟨fun x => h k (coreSeq F c0 k x), by fun_prop⟩) (fun _ => rfl)
      (coreRetract_torus _ ((h k).injective.comp (hinj k)) u hu)
  exact ⟨e⟩

/-- **T1 + T2 + T3.** A tower of `C^n` solid tori with steps of winding number one has a limit that
satisfies every hypothesis of the statement, with the circle as finite CW complex. -/
theorem exists_torus_limit {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : WithTop ℕ∞} {S : ℕ → Type u} [∀ k, TopologicalSpace (S k)]
    [∀ k, ChartedSpace E (S k)] [∀ k, IsManifold 𝓘(ℝ, E) n (S k)]
    [SecondCountableTopology V] (h : ∀ k, S k ≃ₜ V × AddCircle (1 : ℝ))
    {f : ∀ k, S k → S (k + 1)} (hf : ∀ k, IsOpenEmbedding (f k))
    (hfC : ∀ k, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) n (f k)) (g : ∀ k, S (k + 1) → S k)
    (hgf : ∀ k x, g k (f k x) = x)
    (hgC : ∀ k, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n (g k) (range (f k))) (θ : ∀ k, C(S k, ℝ))
    (hθ : ∀ k y, (h (k + 1) (f k y)).2 = (h k y).2 + (θ k y : AddCircle (1 : ℝ))) :
    ∃ (L : Type u) (_ : TopologicalSpace L) (_ : ChartedSpace E L) (j : ∀ k, S k → L),
      T2Space L ∧ SecondCountableTopology L ∧ ConnectedSpace L ∧ IsManifold 𝓘(ℝ, E) n L ∧
      Nonempty (L ≃ₕ AddCircle (1 : ℝ)) ∧
      (∀ k, IsOpenEmbedding (j k)) ∧ (∀ k x, j (k + 1) (f k x) = j k x) ∧
      Monotone (fun k => range (j k)) ∧ (⋃ k, range (j k)) = univ := by
  have : ∀ k, T2Space (S k) := fun k => (h k).symm.t2Space
  have : ∀ k, SecondCountableTopology (S k) := fun k => (h k).isEmbedding.secondCountableTopology
  have : ∀ k, ConnectedSpace (S k) := fun k => (h k).symm.surjective.connectedSpace
    (h k).symm.continuous
  obtain ⟨L, _, _, j, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_limit_manifold hf hfC g hgf hgC
  have := ChartedSpace.locallyCompactSpace E L
  have : TopologicalSpace.MetrizableSpace L := Manifold.metrizableSpace 𝓘(ℝ, E) L
  letI := TopologicalSpace.metrizableSpaceMetric L
  exact ⟨L, inferInstance, inferInstance, j, h1, h2, h3, h4, torus_limit h hf θ hθ h5 h6 h8,
    h5, h6, h7, h8⟩

end Torus

end Tower

/-! ### T4: the solid torus as an analytic manifold, and maps given by lifts -/

section Cover

variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] {E : Type w} [NormedAddCommGroup E]
  [NormedSpace ℝ E] (L : E ≃L[ℝ] V × ℝ)

/-- The covering `E = V × ℝ → V × circle`. -/
def proj (x : E) : V × AddCircle (1 : ℝ) := ((L x).1, ((L x).2 : AddCircle (1 : ℝ)))

theorem proj_continuous : Continuous (proj L) :=
  (continuous_fst.comp L.continuous).prodMk
    ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_snd.comp L.continuous))

theorem proj_surjective : Function.Surjective (proj L) := by
  rintro ⟨v, z⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
  refine ⟨L.symm (v, t), ?_⟩
  rw [proj, L.apply_symm_apply]

theorem proj_eq {x y : E} (h : proj L x = proj L y) :
    (L x).1 = (L y).1 ∧ ∃ m : ℤ, (L y).2 = (L x).2 + m := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine ⟨h1, ?_⟩
  change ((L x).2 : AddCircle (1 : ℝ)) = ((L y).2 : AddCircle (1 : ℝ)) at h2
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h2)
  rw [zsmul_eq_mul, mul_one] at hm
  exact ⟨m, by linarith⟩

theorem exists_section (x : E) : ∃ e : OpenPartialHomeomorph E (V × AddCircle (1 : ℝ)),
    (∀ y, e y = proj L y) ∧ x ∈ e.source := by
  refine ⟨L.toHomeomorph.toOpenPartialHomeomorph.trans ((OpenPartialHomeomorph.refl V).prod
    (AddCircle.openPartialHomeomorphCoe (1 : ℝ) ((L x).2 - 1 / 2))), fun y => rfl, ?_⟩
  have h1 : (L x).2 ∈ Ioo ((L x).2 - 1 / 2) ((L x).2 - 1 / 2 + 1) := by
    constructor <;> linarith
  simpa using h1

theorem proj_isOpenMap : IsOpenMap (proj L) := by
  refine isOpenMap_iff_nhds_le.2 fun x => ?_
  obtain ⟨e, he, hx⟩ := exists_section L x
  have h : (e : E → V × AddCircle (1 : ℝ)) = proj L := funext he
  exact h ▸ (e.map_nhds_eq hx).ge

/-- The local inverses of the covering. -/
def torusAtlas : Set (OpenPartialHomeomorph (V × AddCircle (1 : ℝ)) E) :=
  {ψ | ∃ e : OpenPartialHomeomorph E (V × AddCircle (1 : ℝ)), (∀ y, e y = proj L y) ∧ ψ = e.symm}

theorem exists_torus_chart (z : V × AddCircle (1 : ℝ)) : ∃ ψ ∈ torusAtlas L, z ∈ ψ.source := by
  obtain ⟨x, rfl⟩ := proj_surjective L z
  obtain ⟨e, he, hx⟩ := exists_section L x
  exact ⟨e.symm, ⟨e, he, rfl⟩, he x ▸ e.map_source hx⟩

noncomputable abbrev torusCharts : ChartedSpace E (V × AddCircle (1 : ℝ)) where
  atlas := torusAtlas L
  chartAt z := (exists_torus_chart L z).choose
  mem_chart_source z := (exists_torus_chart L z).choose_spec.2
  chart_mem_atlas z := (exists_torus_chart L z).choose_spec.1

/-- A continuous local deck transformation is locally a translation. -/
theorem deck_contDiffOn {n : WithTop ℕ∞} {T : Set E} (hT : IsOpen T) {τ : E → E}
    (hτ : ContinuousOn τ T) (h : ∀ x ∈ T, proj L (τ x) = proj L x) : ContDiffOn ℝ n τ T := by
  intro x hx
  have hL : Continuous fun y => (L y).2 := continuous_snd.comp L.continuous
  have hc : ContinuousAt (fun y => (L (τ y)).2 - (L y).2) x :=
    (hL.continuousAt.comp (hτ.continuousAt (hT.mem_nhds hx))).sub hL.continuousAt
  have hev : ∀ᶠ y in 𝓝 x, τ y = y + (τ x - x) := by
    filter_upwards [hT.mem_nhds hx, hc.eventually (Metric.ball_mem_nhds _ one_pos)] with y hy hd
    obtain ⟨h1, m, hm⟩ := proj_eq L (h y hy).symm
    obtain ⟨h1', m', hm'⟩ := proj_eq L (h x hx).symm
    have hmm : m = m' := by
      have h3 : |((m - m' : ℤ) : ℝ)| < 1 := by
        rw [Real.dist_eq, hm, hm'] at hd
        push_cast
        rwa [add_sub_cancel_left, add_sub_cancel_left] at hd
      have := Int.abs_lt_one_iff.1 (by exact_mod_cast h3 : |m - m'| < 1)
      omega
    subst hmm
    apply L.injective
    rw [map_add, map_sub]
    refine Prod.ext ?_ ?_
    · simp [← h1, ← h1']
    · simp [hm, hm']
  exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hev).contDiffWithinAt

theorem torus_isManifold (n : WithTop ℕ∞) :
    letI := torusCharts L
    IsManifold 𝓘(ℝ, E) n (V × AddCircle (1 : ℝ)) := by
  letI := torusCharts L
  refine isManifold_of_contDiffOn 𝓘(ℝ, E) n _ ?_
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  have key : ContDiffOn ℝ n (e.symm.symm.trans e'.symm) (e.symm.symm.trans e'.symm).source :=
    deck_contDiffOn L (e.symm.symm.trans e'.symm).open_source
      (e.symm.symm.trans e'.symm).continuousOn fun x hx => by
        have hx2 : e x ∈ e'.target := by
          have := hx.2
          simpa using this
        change proj L (e'.symm (e x)) = _
        rw [← he', e'.right_inv hx2, he]
  exact (key.mono fun x hx => hx.1).congr fun x hx => rfl

theorem proj_contMDiff (n : WithTop ℕ∞) :
    letI := torusCharts L
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) n (proj L) := by
  letI := torusCharts L
  haveI := torus_isManifold L n
  intro x
  obtain ⟨e, he, hx⟩ := exists_section L x
  have ha : e.symm ∈ atlas E (V × AddCircle (1 : ℝ)) := ⟨e, he, rfl⟩
  have h1 := (contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E)) (n := n) ha)).contMDiffAt
      (e.open_source.mem_nhds hx)
  have h2 : (e.symm.symm : E → V × AddCircle (1 : ℝ)) = proj L := funext he
  rwa [h2] at h1

theorem section_contMDiffAt (n : WithTop ℕ∞) {e : OpenPartialHomeomorph E (V × AddCircle (1 : ℝ))}
    (he : ∀ y, e y = proj L y) {z : V × AddCircle (1 : ℝ)} (hz : z ∈ e.target) :
    letI := torusCharts L
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) n e.symm z := by
  letI := torusCharts L
  haveI := torus_isManifold L n
  have ha : e.symm ∈ atlas E (V × AddCircle (1 : ℝ)) := ⟨e, he, rfl⟩
  exact (contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E)) (n := n) ha)).contMDiffAt
      (e.open_target.mem_nhds hz)

variable {f : V × AddCircle (1 : ℝ) → V × AddCircle (1 : ℝ)} {F : E → E} {n : WithTop ℕ∞}

/-- A self-map of the solid torus with a `C^n` lift is `C^n`. -/
theorem lift_contMDiff (hF : ContDiff ℝ n F) (h : ∀ x, f (proj L x) = proj L (F x)) :
    letI := torusCharts L
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) n f := by
  letI := torusCharts L
  intro z
  obtain ⟨x, rfl⟩ := proj_surjective L z
  obtain ⟨e, he, hx⟩ := exists_section L x
  have hz : proj L x ∈ e.target := he x ▸ e.map_source hx
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) n (proj L ∘ F ∘ e.symm) (proj L x) :=
    (proj_contMDiff L n).contMDiffAt.comp _
      (hF.contMDiff.contMDiffAt.comp _ (section_contMDiffAt L n he hz))
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [e.open_target.mem_nhds hz] with z' hz'
  have h3 : proj L (e.symm z') = z' := by rw [← he, e.right_inv hz']
  change f z' = proj L (F (e.symm z'))
  rw [← h, h3]

/-- An injective self-map of the solid torus with a `C^n` lift of invertible derivative is an open
embedding, and its inverse is `C^n` on the range. -/
theorem lift_embedding [CompleteSpace E] (hn : n ≠ 0) (hF : ContDiff ℝ n F)
    (hF' : ∀ x, ∃ F' : E ≃L[ℝ] E, HasFDerivAt F (F' : E →L[ℝ] E) x)
    (h : ∀ x, f (proj L x) = proj L (F x)) (hf : Function.Injective f)
    {g : V × AddCircle (1 : ℝ) → V × AddCircle (1 : ℝ)} (hg : ∀ z, g (f z) = z) :
    letI := torusCharts L
    IsOpenEmbedding f ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n g (range f) := by
  letI := torusCharts L
  have hcomp : f ∘ proj L = proj L ∘ F := funext h
  have hq : IsOpenQuotientMap (proj L) := ⟨proj_surjective L, proj_continuous L, proj_isOpenMap L⟩
  constructor
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ hf fun U hU => ?_
    · rw [hq.isQuotientMap.continuous_iff, hcomp]
      exact (proj_continuous L).comp hF.continuous
    · have hFo : IsOpenMap F := isOpenMap_iff_nhds_le.2 fun x => by
        obtain ⟨F', hF'⟩ := hF' x
        exact (hF.contDiffAt.hasStrictFDerivAt' hF' hn).map_nhds_eq_of_equiv.ge
      rw [← image_preimage_eq U (proj_surjective L), ← image_comp, hcomp]
      exact ((proj_isOpenMap L).comp hFo) _ (hU.preimage (proj_continuous L))
  · rintro _ ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := proj_surjective L z
    obtain ⟨F', hF'⟩ := hF' x
    have hs := hF.contDiffAt.hasStrictFDerivAt' hF' hn
    let G := (hF.contDiffAt (x := x)).localInverse hF' hn
    have hG : ContDiffAt ℝ n G (F x) := hF.contDiffAt.to_localInverse hF' hn
    have hr : ∀ᶠ w in 𝓝 (F x), F (G w) = w := hs.eventually_right_inverse
    obtain ⟨e, he, hx⟩ := exists_section L (F x)
    have hz : proj L (F x) ∈ e.target := he (F x) ▸ e.map_source hx
    have hex : e.symm (proj L (F x)) = F x := by rw [← he, e.left_inv hx]
    have hes := section_contMDiffAt L n he hz
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) n (proj L ∘ G ∘ e.symm) (proj L (F x)) :=
      (proj_contMDiff L n).contMDiffAt.comp _
        (ContMDiffAt.comp _ (by rw [hex]; exact hG.contMDiffAt) hes)
    rw [h]
    refine (h2.congr_of_eventuallyEq ?_).contMDiffWithinAt
    have ht : Filter.Tendsto e.symm (𝓝 (proj L (F x))) (𝓝 (F x)) := by
      have := hes.continuousAt.tendsto
      rwa [hex] at this
    filter_upwards [e.open_target.mem_nhds hz, ht.eventually hr] with z' hz' hz2
    have h3 : proj L (e.symm z') = z' := by rw [← he, e.right_inv hz']
    change g z' = proj L (G (e.symm z'))
    rw [← hg (proj L (G (e.symm z'))), h, hz2, h3]

/-- **Tower of solid tori from lifts.** Self-maps `f k` of the solid torus, injective, with `C^n`
lifts `F k` of invertible derivative and with winding number one, produce a manifold satisfying all
hypotheses of the statement, homotopy equivalent to the circle. -/
theorem exists_limit_of_lifts [FiniteDimensional ℝ E] [SecondCountableTopology V] (hn : n ≠ 0)
    (f : ℕ → V × AddCircle (1 : ℝ) → V × AddCircle (1 : ℝ)) (F : ℕ → E → E)
    (hF : ∀ k, ContDiff ℝ n (F k))
    (hF' : ∀ k x, ∃ F' : E ≃L[ℝ] E, HasFDerivAt (F k) (F' : E →L[ℝ] E) x)
    (h : ∀ k x, f k (proj L x) = proj L (F k x)) (hf : ∀ k, Function.Injective (f k))
    (θ : ℕ → C(V × AddCircle (1 : ℝ), ℝ))
    (hθ : ∀ k y, (f k y).2 = y.2 + (θ k y : AddCircle (1 : ℝ))) :
    ∃ (M : Type v) (_ : TopologicalSpace M) (_ : ChartedSpace E M)
      (j : ℕ → V × AddCircle (1 : ℝ) → M),
      T2Space M ∧ SecondCountableTopology M ∧ ConnectedSpace M ∧ IsManifold 𝓘(ℝ, E) n M ∧
      Nonempty (M ≃ₕ AddCircle (1 : ℝ)) ∧
      (∀ k, IsOpenEmbedding (j k)) ∧ (∀ k x, j (k + 1) (f k x) = j k x) ∧
      Monotone (fun k => range (j k)) ∧ (⋃ k, range (j k)) = univ := by
  letI := torusCharts L
  haveI := torus_isManifold L n
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  choose g hg using fun k => (hf k).hasLeftInverse
  exact exists_torus_limit (S := fun _ => V × AddCircle (1 : ℝ)) (fun _ => Homeomorph.refl _)
    (fun k => (lift_embedding L hn (hF k) (hF' k) (h k) (hf k) (hg k)).1)
    (fun k => lift_contMDiff L (hF k) (h k)) g hg
    (fun k => (lift_embedding L hn (hF k) (hF' k) (h k) (hf k) (hg k)).2) θ hθ

end Cover

/-! ### T5: towers given by equivariant maps, and the link with the statement -/

section Equivariant

variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] {E : Type w} [NormedAddCommGroup E]
  [NormedSpace ℝ E] (L : E ≃L[ℝ] V × ℝ)

/-- The deck translation. -/
def deck : E := L.symm (0, 1)

theorem proj_eq_iff {x y : E} : proj L x = proj L y ↔ ∃ m : ℤ, y = x + m • deck L := by
  constructor
  · intro h
    obtain ⟨h1, m, hm⟩ := proj_eq L h
    refine ⟨m, L.injective ?_⟩
    rw [map_add, map_zsmul, deck, L.apply_symm_apply]
    exact Prod.ext (by simp [h1]) (by simp [hm])
  · rintro ⟨m, rfl⟩
    refine Prod.ext ?_ ?_
    · simp [proj, deck]
    · have : (L (x + m • deck L)).2 = (L x).2 + m • (1 : ℝ) := by simp [deck]
      change ((L x).2 : AddCircle (1 : ℝ)) = ((L (x + m • deck L)).2 : AddCircle (1 : ℝ))
      rw [this, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

theorem equivariant_zsmul {F : E → E} (hF : ∀ x, F (x + deck L) = F x + deck L) (x : E) (m : ℤ) :
    F (x + m • deck L) = F x + m • deck L := by
  have hp : Function.Periodic (fun x => F x - x) (deck L) := fun x => by
    simp only [hF]
    abel
  have := hp.zsmul m x
  beta_reduce at this
  rw [sub_eq_iff_eq_add] at this
  rw [this]
  abel

/-- The self-map of the solid torus induced by an equivariant map. -/
noncomputable def descend (F : E → E) (z : V × AddCircle (1 : ℝ)) : V × AddCircle (1 : ℝ) :=
  proj L (F (Function.surjInv (proj_surjective L) z))

theorem descend_proj {F : E → E} (hF : ∀ x, F (x + deck L) = F x + deck L) (x : E) :
    descend L F (proj L x) = proj L (F x) := by
  obtain ⟨m, hm⟩ := (proj_eq_iff L).1 (Function.surjInv_eq (proj_surjective L) (proj L x))
  refine (proj_eq_iff L).2 ⟨m, ?_⟩
  rw [← equivariant_zsmul L hF, ← hm]

theorem descend_winding {F : E → E} (hFc : Continuous F)
    (hF : ∀ x, F (x + deck L) = F x + deck L) : ∃ θ : C(V × AddCircle (1 : ℝ), ℝ),
      ∀ z, (descend L F z).2 = z.2 + (θ z : AddCircle (1 : ℝ)) := by
  have hq : IsOpenQuotientMap (proj L) := ⟨proj_surjective L, proj_continuous L, proj_isOpenMap L⟩
  let φ : E → ℝ := fun x => (L (F x)).2 - (L x).2
  have hφ : Continuous φ := by fun_prop
  have hφp : ∀ x y, proj L x = proj L y → φ x = φ y := fun x y h => by
    obtain ⟨m, rfl⟩ := (proj_eq_iff L).1 h
    simp only [φ, equivariant_zsmul L hF, map_add, Prod.snd_add]
    ring
  let θ : V × AddCircle (1 : ℝ) → ℝ := fun z => φ (Function.surjInv (proj_surjective L) z)
  have hθ : ∀ x, θ (proj L x) = φ x := fun x => hφp _ _ (Function.surjInv_eq _ _)
  refine ⟨⟨θ, hq.isQuotientMap.continuous_iff.2 (hφ.congr fun x => (hθ x).symm)⟩, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := proj_surjective L z
  rw [descend_proj L hF]
  change ((L (F x)).2 : AddCircle (1 : ℝ)) =
    ((L x).2 : AddCircle (1 : ℝ)) + (θ (proj L x) : AddCircle (1 : ℝ))
  rw [hθ, ← AddCircle.coe_add]
  simp [φ]

/-- **Tower of solid tori from equivariant maps of the universal cover.** -/
theorem exists_limit_of_equivariant [FiniteDimensional ℝ E] [SecondCountableTopology V]
    {n : WithTop ℕ∞} (hn : n ≠ 0) (F : ℕ → E → E) (hF : ∀ k, ContDiff ℝ n (F k))
    (hF' : ∀ k x, ∃ F' : E ≃L[ℝ] E, HasFDerivAt (F k) (F' : E →L[ℝ] E) x)
    (hd : ∀ k x, F k (x + deck L) = F k x + deck L)
    (hinj : ∀ k x y, proj L (F k x) = proj L (F k y) → proj L x = proj L y) :
    ∃ (M : Type v) (_ : TopologicalSpace M) (_ : ChartedSpace E M)
      (j : ℕ → V × AddCircle (1 : ℝ) → M),
      T2Space M ∧ SecondCountableTopology M ∧ ConnectedSpace M ∧ IsManifold 𝓘(ℝ, E) n M ∧
      Nonempty (M ≃ₕ AddCircle (1 : ℝ)) ∧ (∀ k, IsOpenEmbedding (j k)) ∧
      (∀ k x, j (k + 1) (proj L (F k x)) = j k (proj L x)) ∧
      Monotone (fun k => range (j k)) ∧ (⋃ k, range (j k)) = univ := by
  choose θ hθ using fun k => descend_winding L (hF k).continuous (hd k)
  obtain ⟨M, t, ch, j, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    exists_limit_of_lifts L hn (fun k => descend L (F k)) F hF hF' (fun k => descend_proj L (hd k))
      (fun k z z' h => by
        obtain ⟨x, rfl⟩ := proj_surjective L z
        obtain ⟨y, rfl⟩ := proj_surjective L z'
        simp only [descend_proj L (hd k)] at h
        exact hinj k x y h) θ hθ
  exact ⟨M, t, ch, j, h1, h2, h3, h4, h5, h6,
    fun k x => by rw [← h7 k (proj L x), descend_proj L (hd k)], h8, h9⟩

end Equivariant

/-- The statement, as a proposition. -/
def Statement : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ⊤ M]
    (X : Type v) [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] [CWComplex.Finite (Set.univ : Set X)],
    Nonempty (M ≃ₕ X) →
    ∃ (n : ℕ) (U : Fin n → Set M),
      (∀ i, IsOpen (U i) ∧ ContractibleSpace ↥(U i)) ∧
      (⋃ i, U i) = Set.univ ∧
      ∀ s : Finset (Fin n), s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
        ContractibleSpace ↥(⋂ i ∈ s, U i)

theorem exists_coordinates :
    Nonempty (EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ) :=
  ⟨ContinuousLinearEquiv.ofFinrankEq (by simp)⟩

end OMA.H6

namespace OMA.H8

open Set Topology Metric Real

/-- The model of the universal cover: `(a, b, s)`, deck translation `(0, 0, 1)`. -/
abbrev P : Type := ℝ × ℝ × ℝ

/-! ### F1: the core curve -/

/-- The core curve `Q_D`. -/
noncomputable def core (D : ℕ) (s : ℝ) : P :=
  (sin (2 * π * s), sin (4 * π * s), s + D * cos (2 * π * s))

theorem sin_four (s : ℝ) : sin (4 * π * s) = 2 * sin (2 * π * s) * cos (2 * π * s) := by
  rw [← sin_two_mul]
  congr 1
  ring

theorem cos_four (s : ℝ) : cos (4 * π * s) = 2 * cos (2 * π * s) ^ 2 - 1 := by
  rw [← cos_two_mul]
  congr 1
  ring

theorem core_injective (D : ℕ) : Function.Injective (core D) := by
  intro s t h
  have h1 : sin (2 * π * s) = sin (2 * π * t) := congrArg (fun p : P => p.1) h
  have h2 : sin (4 * π * s) = sin (4 * π * t) := congrArg (fun p : P => p.2.1) h
  have h3 : s + D * cos (2 * π * s) = t + D * cos (2 * π * t) := congrArg (fun p : P => p.2.2) h
  have key : cos (2 * π * s) = cos (2 * π * t) → s = t := fun h4 => by
    rw [h4] at h3
    linarith
  rw [sin_four, sin_four, ← h1] at h2
  by_cases hS : sin (2 * π * s) = 0
  · have e1 : cos (2 * π * s) = 1 ∨ cos (2 * π * s) = -1 := by
      have := sin_sq_add_cos_sq (2 * π * s)
      rw [hS] at this
      exact mul_self_eq_one_iff.1 (by linarith)
    have e2 : cos (2 * π * t) = 1 ∨ cos (2 * π * t) = -1 := by
      have := sin_sq_add_cos_sq (2 * π * t)
      rw [← h1, hS] at this
      exact mul_self_eq_one_iff.1 (by linarith)
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
    · exact key (e1.trans e2.symm)
    · have h5 : 2 * π * t = 2 * π * s + ((2 * D : ℕ) : ℝ) * (2 * π) := by
        rw [e1, e2] at h3
        have : t = s + 2 * D := by linarith
        rw [this]
        push_cast
        ring
      exact key (by rw [h5, cos_add_nat_mul_two_pi])
    · have h5 : 2 * π * s = 2 * π * t + ((2 * D : ℕ) : ℝ) * (2 * π) := by
        rw [e1, e2] at h3
        have : s = t + 2 * D := by linarith
        rw [this]
        push_cast
        ring
      exact key (by rw [h5, cos_add_nat_mul_two_pi])
    · exact key (e1.trans e2.symm)
  · exact key (mul_left_cancel₀ (mul_ne_zero two_ne_zero hS) h2)

/-! ### F2: the tube map and its derivative -/

/-- The tube map around `Q_D` with frame `n1 = (-2 cos 4πs, cos 2πs, 0)` (never zero, orthogonal to
the planar part of `Q_D'`) and `n2 = (0, 0, 1)`, both disc coordinates reparametrised by `σ`. -/
noncomputable def tube (σ : ℝ → ℝ) (D : ℕ) (x : P) : P :=
  (sin (2 * π * x.2.2) - 2 * σ x.1 * cos (4 * π * x.2.2),
    sin (4 * π * x.2.2) + σ x.1 * cos (2 * π * x.2.2),
    x.2.2 + D * cos (2 * π * x.2.2) + σ x.2.1)

theorem tube_core {σ : ℝ → ℝ} (hσ : σ 0 = 0) (D : ℕ) (s : ℝ) : tube σ D (0, 0, s) = core D s := by
  simp [tube, core, hσ]

theorem tube_contDiff {n : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ n σ) (D : ℕ) :
    ContDiff ℝ n (tube σ D) := by
  have hs : ContDiff ℝ n (fun y : P => y.2.2) := contDiff_snd.snd
  have ha : ContDiff ℝ n (fun y : P => σ y.1) := hσ.comp contDiff_fst
  have hb : ContDiff ℝ n (fun y : P => σ y.2.1) := hσ.comp contDiff_snd.fst
  have h (c : ℝ) : ContDiff ℝ n (fun y : P => c * y.2.2) := contDiff_const.mul hs
  exact ((h _).sin.sub ((contDiff_const.mul ha).mul (h _).cos)).prodMk
    (((h _).sin.add (ha.mul (h _).cos)).prodMk ((hs.add (contDiff_const.mul (h _).cos)).add hb))

theorem tube_deck (σ : ℝ → ℝ) (D : ℕ) (x : P) (m : ℤ) :
    tube σ D (x + (0, 0, (m : ℝ))) = tube σ D x + (0, 0, (m : ℝ)) := by
  have h1 : 2 * π * (x.2.2 + m) = 2 * π * x.2.2 + m * (2 * π) := by ring
  have h2 : 4 * π * (x.2.2 + m) = 4 * π * x.2.2 + ((2 * m : ℤ) : ℝ) * (2 * π) := by
    push_cast
    ring
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [tube, Prod.fst_add, Prod.snd_add, add_zero, h1, h2, cos_add_int_mul_two_pi,
      sin_add_int_mul_two_pi]
  · simp only [tube, Prod.fst_add, Prod.snd_add, add_zero, h1, h2, cos_add_int_mul_two_pi,
      sin_add_int_mul_two_pi]
  · simp only [tube, Prod.fst_add, Prod.snd_add, add_zero, h1, cos_add_int_mul_two_pi]
    ring

theorem exists_equiv {F : P → P} {A : P →L[ℝ] P} {x : P} (h : HasFDerivAt F A x)
    (hA : ∀ w, A w = 0 → w = 0) : ∃ e : P ≃L[ℝ] P, HasFDerivAt F (e : P →L[ℝ] P) x := by
  have hi : Function.Injective (A : P →ₗ[ℝ] P) :=
    (injective_iff_map_eq_zero (A : P →ₗ[ℝ] P)).2 hA
  refine ⟨(LinearEquiv.ofInjectiveEndo (A : P →ₗ[ℝ] P) hi).toContinuousLinearEquiv, ?_⟩
  have : (((LinearEquiv.ofInjectiveEndo (A : P →ₗ[ℝ] P) hi).toContinuousLinearEquiv :
      P ≃L[ℝ] P) : P →L[ℝ] P) = A := ContinuousLinearMap.ext fun w => rfl
  rwa [this]

theorem small_mul {a p q : ℝ} (ha : |a| ≤ 1 / 20) (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
    |a * (p * q)| ≤ 1 / 20 := by
  rw [abs_mul, abs_mul]
  have h1 : |p| * |q| ≤ 1 := mul_le_one₀ hp (abs_nonneg q) hq
  have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
  linarith

/-- The Jacobian of the tube map, up to the factors `2π`, `σ'` and sign, is positive. -/
theorem jac_pos {a : ℝ} (ha : |a| ≤ 1 / 20) (s : ℝ) :
    0 < 4 * cos (4 * π * s) ^ 2 + cos (2 * π * s) ^ 2
      - 2 * (a * (sin (2 * π * s) * cos (4 * π * s)))
      + 4 * (a * (sin (4 * π * s) * cos (2 * π * s))) := by
  have h1 := abs_le.1 (small_mul ha (abs_sin_le_one (2 * π * s)) (abs_cos_le_one (4 * π * s)))
  have h2 := abs_le.1 (small_mul ha (abs_sin_le_one (4 * π * s)) (abs_cos_le_one (2 * π * s)))
  have h3 : 31 / 64 ≤ 4 * cos (4 * π * s) ^ 2 + cos (2 * π * s) ^ 2 := by
    rw [cos_four]
    nlinarith [sq_nonneg (cos (2 * π * s) ^ 2 - 15 / 32)]
  linarith [h1.2, h2.1]

theorem hasDerivAt_sin_mul (c s : ℝ) : HasDerivAt (fun s => sin (c * s)) (cos (c * s) * c) s := by
  simpa using ((hasDerivAt_id s).const_mul c).sin

theorem hasDerivAt_cos_mul (c s : ℝ) : HasDerivAt (fun s => cos (c * s)) (-sin (c * s) * c) s := by
  simpa using ((hasDerivAt_id s).const_mul c).cos

theorem tube_hasFDerivAt {σ : ℝ → ℝ} (D : ℕ) {x : P} {u v : ℝ} (hu : HasDerivAt σ u x.1)
    (hv : HasDerivAt σ v x.2.1) (hu0 : u ≠ 0) (hv0 : v ≠ 0) (ha : |σ x.1| ≤ 1 / 20) :
    ∃ e : P ≃L[ℝ] P, HasFDerivAt (tube σ D) (e : P →L[ℝ] P) x := by
  let pa : P →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let pb : P →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let ps : P →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hs : HasFDerivAt (fun y : P => y.2.2) ps x := ps.hasFDerivAt
  have hsin (c : ℝ) : HasFDerivAt (fun y : P => sin (c * y.2.2)) ((cos (c * x.2.2) * c) • ps) x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun s => sin (c * s)) (f := fun y : P => y.2.2) x
      (hasDerivAt_sin_mul c x.2.2) hs
  have hcos (c : ℝ) : HasFDerivAt (fun y : P => cos (c * y.2.2)) ((-sin (c * x.2.2) * c) • ps) x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun s => cos (c * s)) (f := fun y : P => y.2.2) x
      (hasDerivAt_cos_mul c x.2.2) hs
  have hA : HasFDerivAt (fun y : P => σ y.1) (u • pa) x := hu.comp_hasFDerivAt x pa.hasFDerivAt
  have hB : HasFDerivAt (fun y : P => σ y.2.1) (v • pb) x := hv.comp_hasFDerivAt x pb.hasFDerivAt
  have h := ((hsin (2 * π)).sub ((hA.const_mul 2).mul (hcos (4 * π)))).prodMk
    (((hsin (4 * π)).add (hA.mul (hcos (2 * π)))).prodMk
      ((hs.add ((hcos (2 * π)).const_mul (D : ℝ))).add hB))
  refine exists_equiv h fun w hw => ?_
  have e1 := congrArg (fun p : P => p.1) hw
  have e2 := congrArg (fun p : P => p.2.1) hw
  have e3 := congrArg (fun p : P => p.2.2) hw
  simp only [ContinuousLinearMap.prod_apply, add_apply,
    sub_apply, smul_apply, smul_eq_mul, Prod.fst_zero,
    Prod.snd_zero, pa, pb, ps, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd'] at e1 e2 e3
  have hK := jac_pos ha x.2.2
  have hC := cos_four x.2.2
  set a := σ x.1
  set c := cos (2 * π * x.2.2)
  set S := sin (2 * π * x.2.2)
  set C := cos (4 * π * x.2.2)
  set T := sin (4 * π * x.2.2)
  have hds : w.2.2 = 0 := by
    have : (2 * π * (4 * C ^ 2 + c ^ 2 - 2 * (a * (S * C)) + 4 * (a * (T * c)))) * w.2.2 = 0 := by
      linear_combination c * e1 + 2 * C * e2
    exact (mul_eq_zero.1 this).resolve_left (mul_pos two_pi_pos hK).ne'
  rw [hds] at e1 e2 e3
  have hda : w.1 = 0 := by
    have : u * w.1 = 0 := by linear_combination 2 * c * e2 + (1 / 2) * e1 + (u * w.1) * hC
    exact (mul_eq_zero.1 this).resolve_left hu0
  have hdb : w.2.1 = 0 := by
    have : v * w.2.1 = 0 := by linear_combination e3
    exact (mul_eq_zero.1 this).resolve_left hv0
  exact Prod.ext hda (Prod.ext hdb hds)

/-! ### F3: the thin tube is embedded -/

theorem exists_eps (D : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 20 ∧ ∀ x y : P,
    |x.1| < ε → |x.2.1| < ε → |y.1| < ε → |y.2.1| < ε → tube id D x = tube id D y → x = y := by
  let R : ℝ := 2 * D + 3
  let K : Set P := (fun s : ℝ => ((0, 0, s) : P)) '' Icc (-R) R
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hG : ContDiff ℝ 1 (tube id D) := tube_contDiff contDiff_id D
  have hinj : InjOn (tube id D) K := by
    rintro _ ⟨s, _, rfl⟩ _ ⟨t, _, rfl⟩ h
    beta_reduce at h
    rw [tube_core rfl, tube_core rfl] at h
    rw [core_injective D h]
  obtain ⟨t, ht, hti⟩ := hinj.exists_mem_nhdsSet hK (fun x _ => hG.continuous.continuousAt) (by
    rintro _ ⟨s, _, rfl⟩
    obtain ⟨e, he⟩ := tube_hasFDerivAt (σ := id) D (x := (0, 0, s)) (hasDerivAt_id _)
      (hasDerivAt_id _) one_ne_zero one_ne_zero (by simp)
    have hst := hG.contDiffAt.hasStrictFDerivAt' he one_ne_zero
    exact ⟨_, (hst.toOpenPartialHomeomorph _).open_source.mem_nhds
      hst.mem_toOpenPartialHomeomorph_source, (hst.toOpenPartialHomeomorph _).injOn⟩)
  obtain ⟨U, hU, hKU, hUt⟩ := mem_nhdsSet_iff_exists.1 ht
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨min δ (1 / 20), lt_min hδ (by norm_num), min_le_right _ _, ?_⟩
  have hmem : ∀ x : P, |x.1| < δ → |x.2.1| < δ → |x.2.2| ≤ R → x ∈ t := fun x h1 h2 h3 => by
    refine hUt (hδU (mem_thickening_iff.2 ⟨(0, 0, x.2.2), ⟨x.2.2, abs_le.1 h3, rfl⟩, ?_⟩))
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, sub_self, abs_zero]
    exact max_lt h1 (max_lt h2 hδ)
  intro x y hx1 hx2 hy1 hy2 h
  rw [lt_min_iff] at hx1 hx2 hy1 hy2
  have h3 : x.2.2 + D * cos (2 * π * x.2.2) + x.2.1 = y.2.2 + D * cos (2 * π * y.2.2) + y.2.1 :=
    congrArg (fun p : P => p.2.2) h
  have hD : (0 : ℝ) ≤ D := D.cast_nonneg
  have b1 := abs_le.1 (abs_cos_le_one (2 * π * x.2.2))
  have b2 := abs_le.1 (abs_cos_le_one (2 * π * y.2.2))
  have b3 := abs_lt.1 hx2.2
  have b4 := abs_lt.1 hy2.2
  have c1 := mul_le_mul_of_nonneg_left b1.1 hD
  have c2 := mul_le_mul_of_nonneg_left b1.2 hD
  have c3 := mul_le_mul_of_nonneg_left b2.1 hD
  have c4 := mul_le_mul_of_nonneg_left b2.2 hD
  have f1 := Int.floor_le x.2.2
  have f2 := Int.lt_floor_add_one x.2.2
  have hz : ∀ z : P, z + (0, 0, ((-⌊x.2.2⌋ : ℤ) : ℝ)) = (z.1, z.2.1, z.2.2 - ⌊x.2.2⌋) := fun z => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [sub_eq_add_neg]
  have h' : tube id D (x + (0, 0, ((-⌊x.2.2⌋ : ℤ) : ℝ))) =
      tube id D (y + (0, 0, ((-⌊x.2.2⌋ : ℤ) : ℝ))) := by rw [tube_deck, tube_deck, h]
  have hx : x + (0, 0, ((-⌊x.2.2⌋ : ℤ) : ℝ)) ∈ t := by
    rw [hz]
    refine hmem _ hx1.1 hx2.1 (abs_le.2 ⟨?_, ?_⟩) <;> simp only [R] <;> linarith
  have hy : y + (0, 0, ((-⌊x.2.2⌋ : ℤ) : ℝ)) ∈ t := by
    rw [hz]
    refine hmem _ hy1.1 hy2.1 (abs_le.2 ⟨?_, ?_⟩) <;> simp only [R] <;> linarith
  exact add_right_cancel (hti hx hy h')

/-! ### F4: the squeeze -/

/-- An analytic diffeomorphism of the line onto the interval of radius `ε π / 4 < ε`. -/
noncomputable def sq (ε t : ℝ) : ℝ := ε / 2 * arctan t

theorem sq_zero (ε : ℝ) : sq ε 0 = 0 := by simp [sq]

theorem sq_contDiff (ε : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (sq ε) :=
  contDiff_const.mul contDiff_arctan

theorem sq_hasDerivAt (ε t : ℝ) : HasDerivAt (sq ε) (ε / 2 * (1 / (1 + t ^ 2))) t :=
  (hasDerivAt_arctan t).const_mul _

theorem sq_deriv_ne {ε : ℝ} (hε : 0 < ε) (t : ℝ) : ε / 2 * (1 / (1 + t ^ 2)) ≠ 0 := by positivity

theorem sq_abs_lt {ε : ℝ} (hε : 0 < ε) (t : ℝ) : |sq ε t| < ε := by
  have h1 := arctan_lt_pi_div_two t
  have h2 := neg_pi_div_two_lt_arctan t
  have h3 := pi_lt_four
  rw [sq, abs_lt]
  constructor <;> nlinarith

theorem sq_injective {ε : ℝ} (hε : 0 < ε) : Function.Injective (sq ε) := fun _ _ h =>
  arctan_injective (mul_left_cancel₀ (half_pos hε).ne' h)

/-! ### F5: the finger maps on the model -/

/-- The finger map on `ℝ × ℝ × ℝ`. -/
noncomputable def fingerP (ε : ℝ) (D : ℕ) : P → P := tube (sq ε) D

theorem fingerP_spec (D : ℕ) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ContDiff ℝ ⊤ (fingerP ε D) ∧
    (∀ x, ∃ e : P ≃L[ℝ] P, HasFDerivAt (fingerP ε D) (e : P →L[ℝ] P) x) ∧
    (∀ x (m : ℤ), fingerP ε D (x + (0, 0, (m : ℝ))) = fingerP ε D x + (0, 0, (m : ℝ))) ∧
    (∀ x y (m : ℤ), fingerP ε D y = fingerP ε D x + (0, 0, (m : ℝ)) →
      y = x + (0, 0, (m : ℝ))) ∧
    ∀ s, fingerP ε D (0, 0, s) = core D s := by
  obtain ⟨ε₀, h0, h1, h2⟩ := exists_eps D
  refine ⟨ε₀, h0, fun ε hε hle => ⟨tube_contDiff (sq_contDiff ε) D, fun x =>
    tube_hasFDerivAt D (sq_hasDerivAt ε _) (sq_hasDerivAt ε _) (sq_deriv_ne hε _)
      (sq_deriv_ne hε _) ((sq_abs_lt hε _).le.trans (hle.trans h1)), tube_deck _ D, ?_,
    tube_core (sq_zero ε) D⟩⟩
  intro x y m h
  rw [fingerP, ← tube_deck] at h
  have hs := fun t => (sq_abs_lt hε t).trans_le hle
  generalize x + (0, 0, (m : ℝ)) = z at h ⊢
  have h3 := h2 (sq ε y.1, sq ε y.2.1, y.2.2) (sq ε z.1, sq ε z.2.1, z.2.2) (hs _) (hs _) (hs _)
    (hs _) h
  obtain ⟨g1, g⟩ := Prod.mk.inj h3
  obtain ⟨g2, g3⟩ := Prod.mk.inj g
  exact Prod.ext (sq_injective hε g1) (Prod.ext (sq_injective hε g2) g3)

/-! ### F5: transfer to the coordinates of `exists_limit_of_equivariant` -/

section Transfer

universe v w

open OMA.H6 (proj deck proj_eq proj_eq_iff)

/-- Linear coordinates `(w, s) ↦ (w 0, w 1, s)`. -/
noncomputable def toP : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] P :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (z.1 0, z.1 1, z.2)
      invFun := fun p => (!₂[p.1, p.2.1], p.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun z => by
        refine Prod.ext ?_ rfl
        ext i
        fin_cases i <;> rfl
      right_inv := fun _ => rfl }

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ)

/-- The finger map `F_D` in the coordinates `L`. -/
noncomputable def finger (ε : ℝ) (D : ℕ) (x : E) : E :=
  (L.trans toP).symm (fingerP ε D (L.trans toP x))

/-- The explicit formula. -/
theorem finger_apply (ε : ℝ) (D : ℕ) (w : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    L (finger L ε D (L.symm (w, s))) =
      (!₂[sin (2 * π * s) - 2 * (ε / 2 * arctan (w 0)) * cos (4 * π * s),
        sin (4 * π * s) + ε / 2 * arctan (w 0) * cos (2 * π * s)],
        s + D * cos (2 * π * s) + ε / 2 * arctan (w 1)) := by
  change L (L.symm (toP.symm (fingerP ε D (toP (L (L.symm (w, s))))))) = _
  rw [L.apply_symm_apply, L.apply_symm_apply]
  rfl

theorem trans_deck (x : E) (m : ℤ) :
    L.trans toP (x + m • deck L) = L.trans toP x + (0, 0, (m : ℝ)) := by
  have h : L.trans toP (deck L) = (0, 0, 1) := by
    change toP (L (L.symm (0, 1))) = _
    rw [L.apply_symm_apply]
    rfl
  rw [map_add, map_zsmul, h]
  simp

/-- **(a)-(d) and the core formula.** All sufficiently thin finger maps satisfy the hypotheses of
`exists_limit_of_equivariant`, and `F_D (0, s) = Q_D s`. -/
theorem finger_spec (D : ℕ) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ContDiff ℝ ⊤ (finger L ε D) ∧
    (∀ x, ∃ F' : E ≃L[ℝ] E, HasFDerivAt (finger L ε D) (F' : E →L[ℝ] E) x) ∧
    (∀ x, finger L ε D (x + deck L) = finger L ε D x + deck L) ∧
    (∀ x y, proj L (finger L ε D x) = proj L (finger L ε D y) → proj L x = proj L y) ∧
    ∀ s : ℝ, L (finger L ε D (L.symm (0, s))) =
      (!₂[sin (2 * π * s), sin (4 * π * s)], s + D * cos (2 * π * s)) := by
  obtain ⟨ε₀, h0, h⟩ := fingerP_spec D
  refine ⟨ε₀, h0, fun ε hε hle => ?_⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := h ε hε hle
  have hΦ : ∀ x, L.trans toP (finger L ε D x) = fingerP ε D (L.trans toP x) := fun x =>
    (L.trans toP).apply_symm_apply _
  refine ⟨(L.trans toP).symm.contDiff.comp (h1.comp (L.trans toP).contDiff), fun x => ?_,
    fun x => (L.trans toP).injective ?_, fun x y hxy => ?_, fun s => ?_⟩
  · obtain ⟨e, he⟩ := h2 (L.trans toP x)
    exact ⟨((L.trans toP).trans e).trans (L.trans toP).symm,
      (L.trans toP).symm.hasFDerivAt.comp x (he.comp x (L.trans toP).hasFDerivAt)⟩
  · have := trans_deck L x 1
    have h5 := trans_deck L (finger L ε D x) 1
    rw [one_zsmul] at this h5
    rw [h5, hΦ, hΦ, this, h3]
  · obtain ⟨m, hm⟩ := (proj_eq_iff L).1 hxy
    refine (proj_eq_iff L).2 ⟨m, (L.trans toP).injective ?_⟩
    rw [trans_deck]
    refine h4 _ _ m ?_
    rw [← hΦ, ← hΦ, hm, trans_deck]
  · rw [finger_apply]
    simp

end Transfer

end OMA.H8

namespace OMA.H5

open Set Topology unitInterval

universe u v w

section HomIn

variable {Y : Type u} [TopologicalSpace Y] {P : Set Y} {a b c d : Y}

/-- `p` and `q` are homotopic relative to the end points, inside the set `P`. -/
def HomIn (P : Set Y) {a b : Y} (p q : Path a b) : Prop :=
  ∃ H : p.Homotopy q, ∀ z, H z ∈ P

/-- A path with values in `P`, as a path of the subspace `P`. -/
def lft (p : Path a b) (hp : ∀ t, p t ∈ P) :
    Path (⟨a, by simpa using hp 0⟩ : P) ⟨b, by simpa using hp 1⟩ where
  toFun t := ⟨p t, hp t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := by simp
  target' := by simp

theorem HomIn.left {p q : Path a b} (h : HomIn P p q) (t : I) : p t ∈ P := by
  obtain ⟨H, hH⟩ := h
  simpa using hH (0, t)

theorem HomIn.right {p q : Path a b} (h : HomIn P p q) (t : I) : q t ∈ P := by
  obtain ⟨H, hH⟩ := h
  simpa using hH (1, t)

theorem HomIn.mono {Q : Set Y} (hPQ : P ⊆ Q) {p q : Path a b} (h : HomIn P p q) : HomIn Q p q :=
  h.imp fun _ hH z => hPQ (hH z)

theorem homIn_iff {p q : Path a b} (hp : ∀ t, p t ∈ P) (hq : ∀ t, q t ∈ P) :
    HomIn P p q ↔ (lft p hp).Homotopic (lft q hq) := by
  constructor
  · rintro ⟨F, hF⟩
    exact ⟨{
      toFun := fun t => ⟨F t, hF t⟩
      continuous_toFun := (map_continuous F).subtype_mk _
      map_zero_left := fun t => Subtype.ext (by simp [lft])
      map_one_left := fun t => Subtype.ext (by simp [lft])
      prop' := by
        intro t s hs
        apply Subtype.ext
        rcases hs with rfl | rfl <;> simp [lft] }⟩
  · rintro ⟨F⟩
    exact ⟨F.map ⟨Subtype.val, continuous_subtype_val⟩, fun t => (F t).2⟩

theorem trans_mem {p : Path a b} {q : Path b c} (hp : ∀ t, p t ∈ P) (hq : ∀ t, q t ∈ P) (t : I) :
    p.trans q t ∈ P := by
  rw [Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

theorem symm_mem {p : Path a b} (hp : ∀ t, p t ∈ P) (t : I) : p.symm t ∈ P := hp _

theorem trans_mem_iff {p : Path a b} {q : Path b c} :
    (∀ t, p.trans q t ∈ P) ↔ (∀ t, p t ∈ P) ∧ ∀ t, q t ∈ P := by
  rw [← range_subset_iff, ← range_subset_iff, ← range_subset_iff, Path.trans_range, union_subset_iff]

theorem lft_trans (p : Path a b) (q : Path b c) (hp : ∀ t, p t ∈ P) (hq : ∀ t, q t ∈ P)
    (h : ∀ t, p.trans q t ∈ P) : lft (p.trans q) h = (lft p hp).trans (lft q hq) := by
  apply Path.ext
  funext t
  apply Subtype.ext
  change (p.trans q) t = _
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs <;> rfl

theorem HomIn.refl {p : Path a b} (hp : ∀ t, p t ∈ P) : HomIn P p p :=
  (homIn_iff hp hp).2 (Path.Homotopic.refl _)

theorem HomIn.symm {p q : Path a b} (h : HomIn P p q) : HomIn P q p :=
  (homIn_iff h.right h.left).2 ((homIn_iff h.left h.right).1 h).symm

theorem HomIn.trans {p q r : Path a b} (h : HomIn P p q) (h' : HomIn P q r) : HomIn P p r :=
  (homIn_iff h.left h'.right).2
    (((homIn_iff h.left h.right).1 h).trans ((homIn_iff h'.left h'.right).1 h'))

theorem HomIn.comp {p p' : Path a b} {q q' : Path b c} (h : HomIn P p p') (h' : HomIn P q q') :
    HomIn P (p.trans q) (p'.trans q') := by
  rw [homIn_iff (trans_mem h.left h'.left) (trans_mem h.right h'.right),
    lft_trans _ _ h.left h'.left, lft_trans _ _ h.right h'.right]
  exact ((homIn_iff h.left h.right).1 h).hcomp ((homIn_iff h'.left h'.right).1 h')

theorem homIn_assoc {p : Path a b} {q : Path b c} {r : Path c d} (hp : ∀ t, p t ∈ P)
    (hq : ∀ t, q t ∈ P) (hr : ∀ t, r t ∈ P) :
    HomIn P ((p.trans q).trans r) (p.trans (q.trans r)) := by
  rw [homIn_iff (trans_mem (trans_mem hp hq) hr) (trans_mem hp (trans_mem hq hr)),
    lft_trans _ _ (trans_mem hp hq) hr, lft_trans _ _ hp hq,
    lft_trans _ _ hp (trans_mem hq hr), lft_trans _ _ hq hr]
  exact Path.Homotopic.trans_assoc _ _ _

theorem homIn_symm_trans {p : Path a b} (hp : ∀ t, p t ∈ P) :
    HomIn P (p.symm.trans p) (Path.refl b) := by
  have hb : ∀ t, Path.refl b t ∈ P := fun _ => by simpa using hp 1
  have hs : ∀ t, p.symm t ∈ P := symm_mem hp
  rw [homIn_iff (trans_mem hs hp) hb, lft_trans _ _ hs hp]
  exact Path.Homotopic.symm_trans (lft p hp)

theorem homIn_refl_trans {p : Path a b} (hp : ∀ t, p t ∈ P) :
    HomIn P ((Path.refl a).trans p) p := by
  have ha : ∀ t, Path.refl a t ∈ P := fun _ => by simpa using hp 0
  rw [homIn_iff (trans_mem ha hp) hp, lft_trans _ _ ha hp]
  exact Path.Homotopic.refl_trans (lft p hp)

theorem homIn_trans_refl {p : Path a b} (hp : ∀ t, p t ∈ P) :
    HomIn P (p.trans (Path.refl b)) p := by
  have hb : ∀ t, Path.refl b t ∈ P := fun _ => by simpa using hp 1
  rw [homIn_iff (trans_mem hp hb) hp, lft_trans _ _ hp hb]
  exact Path.Homotopic.trans_refl (lft p hp)

theorem homIn_symm_cancel {p : Path a b} {q : Path b c} (hp : ∀ t, p t ∈ P) (hq : ∀ t, q t ∈ P) :
    HomIn P (p.symm.trans (p.trans q)) q :=
  (homIn_assoc (symm_mem hp) hp hq).symm.trans
    (((homIn_symm_trans hp).comp (HomIn.refl hq)).trans (homIn_refl_trans hq))

theorem homIn_refl_of_trans {p : Path a b} {q : Path b b} (h : HomIn P (p.trans q) p) :
    HomIn P q (Path.refl b) := by
  obtain ⟨hp, hq⟩ := trans_mem_iff.1 h.left
  exact (homIn_symm_cancel hp hq).symm.trans
    (((HomIn.refl (symm_mem hp)).comp h).trans (homIn_symm_trans hp))

theorem homIn_of_simplyConnected (hP : IsSimplyConnected P) {p q : Path a b}
    (hp : ∀ t, p t ∈ P) (hq : ∀ t, q t ∈ P) : HomIn P p q := by
  have := hP.simplyConnectedSpace
  exact (homIn_iff hp hq).2 (SimplyConnectedSpace.paths_homotopic _ _)

end HomIn

section Subdivision

variable {Y : Type u} [TopologicalSpace Y]

/-- The monotone path of the unit interval from `s` to `t`. -/
def seg {s t : I} (h : s ≤ t) : Path s t where
  toFun r := max s (min t r)
  continuous_toFun := by fun_prop
  source' := by
    rw [min_eq_right unitInterval.nonneg', max_eq_left unitInterval.nonneg']
  target' := by
    rw [min_eq_left unitInterval.le_one', max_eq_right h]

theorem seg_mem {s t : I} (h : s ≤ t) (r : I) : seg h r ∈ Icc s t :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

/-- Induction over paths in a union of open sets (Lebesgue number subdivision). -/
theorem path_ind {ι : Type v} (V : ι → Set Y) (hVo : ∀ i, IsOpen (V i))
    (Q : ∀ a b : Y, Path a b → Prop)
    (h1 : ∀ i a b (γ : Path a b), (∀ t, γ t ∈ V i) → Q a b γ)
    (h2 : ∀ a b c (γ : Path a b) (δ : Path b c), (∀ t, γ t ∈ ⋃ i, V i) → (∀ t, δ t ∈ ⋃ i, V i) →
      Q a b γ → Q b c δ → Q a c (γ.trans δ))
    (h3 : ∀ a b (γ δ : Path a b), HomIn (⋃ i, V i) γ δ → Q a b γ → Q a b δ)
    {a b : Y} (γ : Path a b) (hγ : ∀ t, γ t ∈ ⋃ i, V i) : Q a b γ := by
  obtain ⟨t, t0, tm, ⟨N, hN⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => γ ⁻¹' V i) (fun i => (hVo i).preimage γ.continuous)
    (fun s _ => by simpa using hγ s)
  have key : ∀ n, ∃ sg : Path (0 : I) (t n), Q _ _ (sg.map γ.continuous) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hγ 0)
      exact ⟨(Path.refl 0).cast rfl t0, h1 i _ _ _ fun s => hi⟩
    | succ n ih =>
      obtain ⟨sg, hsg⟩ := ih
      obtain ⟨i, hi⟩ := ht n
      refine ⟨sg.trans (seg (tm n.le_succ)), ?_⟩
      rw [Path.map_trans]
      exact h2 _ _ _ _ _ (fun s => hγ _) (fun s => hγ _) hsg
        (h1 i _ _ _ fun s => hi (seg_mem _ s))
  have key1 : ∃ sg : Path (0 : I) 1, Q _ _ (sg.map γ.continuous) := by
    have h := key N
    rwa [hN N le_rfl] at h
  obtain ⟨sg, hsg⟩ := key1
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let idp : Path (0 : I) 1 := ⟨⟨id, continuous_id⟩, rfl, rfl⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic sg idp
  have h4 : Q _ _ (idp.map γ.continuous) :=
    h3 _ _ _ _ ⟨H.map γ.toContinuousMap, fun z => hγ (H z)⟩ hsg
  have gen : ∀ a' b' (_ : a' = a) (_ : b' = b) (δ : Path a' b'), (∀ t, δ t = γ t) →
      Q a' b' δ → Q a b γ := by
    rintro _ _ rfl rfl δ h hq
    rwa [show γ = δ from Path.ext (funext fun t => (h t).symm)]
  exact gen _ _ γ.source γ.target _ (fun _ => rfl) h4

end Subdivision

section Main

variable {Y : Type u} [TopologicalSpace Y]

/-- Composites of the edge paths `e i j h`. -/
inductive Word {ι : Type v} {x : ι → Y} {R : ι → ι → Prop}
    (e : ∀ i j, R i j → Path (x i) (x j)) : ∀ i j, Path (x i) (x j) → Prop
  | edge (i j : ι) (h : R i j) : Word e i j (e i j h)
  | comp (i j k : ι) (p : Path (x i) (x j)) (q : Path (x j) (x k)) :
      Word e i j p → Word e j k q → Word e i k (p.trans q)

theorem N1 {ι : Type v} (V : ι → Set Y) (hVo : ∀ i, IsOpen (V i))
    (hV : ∀ i, IsSimplyConnected (V i))
    (hVV : ∀ i j, (V i ∩ V j).Nonempty → IsPathConnected (V i ∩ V j)) :
    ∃ (x : ι → Y) (e : ∀ i j, (V i ∩ V j).Nonempty → Path (x i) (x j)),
      (∀ i, x i ∈ V i) ∧ (∀ i j h t, e i j h t ∈ V i ∪ V j) ∧
      ∀ (a b : Y) (γ : Path a b), (∀ t, γ t ∈ ⋃ i, V i) →
        ∀ (i j : ι) (p : Path (x i) a) (q : Path (x j) b), (∀ t, p t ∈ V i) → (∀ t, q t ∈ V j) →
          ∃ w, Word e i j w ∧ HomIn (⋃ i, V i) (p.trans γ) (w.trans q) := by
  have hpc := fun i => (hV i).isPathConnected
  choose x hx using fun i => (hpc i).nonempty
  have hE : ∀ i j, (V i ∩ V j).Nonempty → ∃ (z : Y) (_ : z ∈ V i ∩ V j) (r : Path (x i) z)
      (s : Path (x j) z), (∀ t, r t ∈ V i) ∧ ∀ t, s t ∈ V j := by
    rintro i j ⟨z, hz⟩
    obtain ⟨r, hr⟩ := (hpc i).joinedIn _ (hx i) _ hz.1
    obtain ⟨s, hs⟩ := (hpc j).joinedIn _ (hx j) _ hz.2
    exact ⟨z, hz, r, s, hr, hs⟩
  choose z hz r s hr hs using hE
  have hsub : ∀ i, V i ⊆ ⋃ i, V i := fun i => subset_iUnion V i
  obtain ⟨e, he⟩ : ∃ e : ∀ i j, (V i ∩ V j).Nonempty → Path (x i) (x j),
      ∀ i j h, e i j h = (r i j h).trans (s i j h).symm := ⟨_, fun _ _ _ => rfl⟩
  have heV : ∀ i j h t, e i j h t ∈ V i ∪ V j := by
    intro i j h t
    rw [he]
    have m1 : ∀ t, r i j h t ∈ V i ∪ V j := fun t => Or.inl (hr i j h t)
    have m2 : ∀ t, s i j h t ∈ V i ∪ V j := fun t => Or.inr (hs i j h t)
    exact trans_mem m1 (symm_mem m2) t
  have heG : ∀ i j h t, e i j h t ∈ ⋃ i, V i := fun i j h t =>
    (heV i j h t).elim (fun h' => hsub i h') (fun h' => hsub j h')
  have S : ∀ i k (h : (V i ∩ V k).Nonempty) (a : Y) (p : Path (x i) a) (p' : Path (x k) a),
      (∀ t, p t ∈ V i) → (∀ t, p' t ∈ V k) → HomIn (⋃ i, V i) p ((e i k h).trans p') := by
    intro i k h a p p' hp hp'
    obtain ⟨g, hg⟩ := (hVV i k h).joinedIn _ (hz i k h) a
      ⟨by simpa using hp 1, by simpa using hp' 1⟩
    have hs' : ∀ t, (s i k h).symm t ∈ V k := symm_mem (hs i k h)
    have A1 : HomIn (⋃ i, V i) p ((r i k h).trans g) :=
      (homIn_of_simplyConnected (hV i) hp (trans_mem (hr i k h) fun t => (hg t).1)).mono (hsub i)
    have A2 : HomIn (⋃ i, V i) g ((s i k h).symm.trans p') :=
      (homIn_of_simplyConnected (hV k) (fun t => (hg t).2) (trans_mem hs' hp')).mono (hsub k)
    have hrG : ∀ t, r i k h t ∈ ⋃ i, V i := fun t => hsub i (hr i k h t)
    rw [he]
    exact A1.trans (((HomIn.refl hrG).comp A2).trans
      (homIn_assoc hrG (fun t => hsub k (hs' t)) (fun t => hsub k (hp' t))).symm)
  refine ⟨x, e, hx, heV, ?_⟩
  intro a b γ hγ
  refine path_ind V hVo (fun a b γ => ∀ (i j : ι) (p : Path (x i) a) (q : Path (x j) b),
    (∀ t, p t ∈ V i) → (∀ t, q t ∈ V j) →
      ∃ w, Word e i j w ∧ HomIn (⋃ i, V i) (p.trans γ) (w.trans q)) ?_ ?_ ?_ γ hγ
  · intro k a b γ hγ i j p q hp hq
    have hak : a ∈ V k := by simpa using hγ 0
    have hbk : b ∈ V k := by simpa using hγ 1
    have hai : a ∈ V i := by simpa using hp 1
    have hbj : b ∈ V j := by simpa using hq 1
    obtain ⟨pa, hpa⟩ := (hpc k).joinedIn _ (hx k) _ hak
    obtain ⟨pb, hpb⟩ := (hpc k).joinedIn _ (hx k) _ hbk
    have h1 : (V i ∩ V k).Nonempty := ⟨a, hai, hak⟩
    have h2 : (V k ∩ V j).Nonempty := ⟨b, hbk, hbj⟩
    refine ⟨(e i k h1).trans (e k j h2), .comp _ _ _ _ _ (.edge _ _ _) (.edge _ _ _), ?_⟩
    have B1 := (S i k h1 a p pa hp hpa).comp (HomIn.refl fun t => hsub k (hγ t))
    have B2 := homIn_assoc (heG i k h1) (fun t => hsub k (hpa t)) (fun t => hsub k (hγ t))
    have B3 := (homIn_of_simplyConnected (hV k) (trans_mem hpa hγ) hpb).mono (hsub k)
    have B4 := (HomIn.refl (heG i k h1)).comp (B3.trans (S k j h2 b pb q hpb hq))
    have B5 := homIn_assoc (heG i k h1) (heG k j h2) (fun t => hsub j (hq t))
    exact B1.trans (B2.trans (B4.trans B5.symm))
  · intro a m b γ δ hγ hδ ih1 ih2 i j p q hp hq
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hδ 0)
    rw [Path.source] at hk
    obtain ⟨pm, hpm⟩ := (hpc k).joinedIn _ (hx k) _ hk
    obtain ⟨w1, hw1, H1⟩ := ih1 i k p pm hp hpm
    obtain ⟨w2, hw2, H2⟩ := ih2 k j pm q hpm hq
    refine ⟨w1.trans w2, .comp _ _ _ _ _ hw1 hw2, ?_⟩
    have m1 := (trans_mem_iff.1 H1.right).1
    have m2 := (trans_mem_iff.1 H2.right).1
    have B1 := (homIn_assoc (fun t => hsub i (hp t)) hγ hδ).symm
    have B2 := H1.comp (HomIn.refl hδ)
    have B3 := homIn_assoc m1 (fun t => hsub k (hpm t)) hδ
    have B4 := (HomIn.refl m1).comp H2
    have B5 := homIn_assoc m1 m2 (fun t => hsub j (hq t))
    exact B1.trans (B2.trans (B3.trans (B4.trans B5.symm)))
  · intro a b γ δ h ih i j p q hp hq
    obtain ⟨w, hw, H⟩ := ih i j p q hp hq
    exact ⟨w, hw, ((HomIn.refl fun t => hsub i (hp t)).comp h.symm).trans H⟩

theorem N2 [SimplyConnectedSpace Y] {ι : Type v} [Finite ι] (V : ι → Set Y)
    (hVo : ∀ i, IsOpen (V i)) (hV : ∀ i, IsSimplyConnected (V i))
    (hVV : ∀ i j, (V i ∩ V j).Nonempty → IsPathConnected (V i ∩ V j))
    {κ : Type w} (W : κ → Set Y) (hWo : ∀ k, IsOpen (W k)) (hW : (⋃ k, W k) = univ) :
    ∃ A : Finset κ, ∀ (a : Y) (γ : Path a a), (∀ t, γ t ∈ ⋃ i, V i) →
      HomIn ((⋃ i, V i) ∪ ⋃ k ∈ A, W k) γ (Path.refl a) := by
  obtain ⟨x, e, hx, he, h⟩ := N1 V hVo hV hVV
  obtain ⟨y0⟩ : Nonempty Y := PathConnectedSpace.nonempty
  let c : ∀ i, Path y0 (x i) := fun i => PathConnectedSpace.somePath y0 (x i)
  let H : ∀ i j (h : (V i ∩ V j).Nonempty), ((c i).trans (e i j h)).Homotopy (c j) :=
    fun i j h => (SimplyConnectedSpace.paths_homotopic _ _).some
  have hK : IsCompact (⋃ i, ⋃ j, ⋃ h : (V i ∩ V j).Nonempty, range (H i j h)) :=
    isCompact_iUnion fun i => isCompact_iUnion fun j => isCompact_iUnion fun h =>
      isCompact_range (map_continuous (H i j h))
  obtain ⟨A, hA⟩ := hK.elim_finite_subcover W hWo (by rw [hW]; exact subset_univ _)
  refine ⟨A, ?_⟩
  set P := (⋃ i, V i) ∪ ⋃ k ∈ A, W k with hP
  have hG : (⋃ i, V i) ⊆ P := subset_union_left
  have hedge : ∀ i j h, HomIn P ((c i).trans (e i j h)) (c j) := fun i j h =>
    ⟨H i j h, fun z => Or.inr (hA (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨h, z, rfl⟩⟩⟩))⟩
  have hc : ∀ i t, c i t ∈ P := fun i => (hedge i i ⟨x i, hx i, hx i⟩).right
  have hword : ∀ i j w, Word e i j w → HomIn P ((c i).trans w) (c j) := by
    intro i j w hw
    induction hw with
    | edge i j h => exact hedge i j h
    | comp i j k p q _ _ ih1 ih2 =>
      have hp := (trans_mem_iff.1 ih1.left).2
      have hq := (trans_mem_iff.1 ih2.left).2
      exact (homIn_assoc (hc i) hp hq).symm.trans ((ih1.comp (HomIn.refl hq)).trans ih2)
  intro a γ hγ
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hγ 0)
  rw [Path.source] at hi
  obtain ⟨p, hp⟩ := (hV i).isPathConnected.joinedIn _ (hx i) _ hi
  obtain ⟨w, hw, H1⟩ := h _ _ γ hγ i i p p hp hp
  have hpP : ∀ t, p t ∈ P := fun t => hG (mem_iUnion.2 ⟨i, hp t⟩)
  have hwP := (trans_mem_iff.1 (hword i i w hw).left).2
  have C1 := homIn_assoc (hc i) hpP (fun t => hG (hγ t))
  have C2 := (HomIn.refl (hc i)).comp (H1.mono hG)
  have C3 := (homIn_assoc (hc i) hwP hpP).symm
  have C4 := (hword i i w hw).comp (HomIn.refl hpP)
  exact homIn_refl_of_trans (C1.trans (C2.trans (C3.trans C4)))

theorem N3_simplyConnected {V : Set Y} (h : ContractibleSpace V) : IsSimplyConnected V :=
  SimplyConnectedSpace.ofContractible V

/-- One good cover `U` of `Y`: loops in a finite union of members die in a larger finite union. -/
theorem N3 [SimplyConnectedSpace Y] {κ : Type w} (U : κ → Set Y) (hUo : ∀ k, IsOpen (U k))
    (hUc : ∀ k, ContractibleSpace (U k))
    (hUU : ∀ k l, (U k ∩ U l).Nonempty → ContractibleSpace ↥(U k ∩ U l))
    (hU : (⋃ k, U k) = univ) (S : Finset κ) :
    ∃ T : Finset κ, S ⊆ T ∧ ∀ (a : Y) (γ : Path a a), (∀ t, γ t ∈ ⋃ k ∈ S, U k) →
      HomIn (⋃ k ∈ T, U k) γ (Path.refl a) := by
  classical
  obtain ⟨A, hA⟩ := N2 (fun k : S => U k) (fun k => hUo k) (fun k => N3_simplyConnected (hUc k))
    (fun k l h => (N3_simplyConnected (hUU k l h)).isPathConnected) U hUo hU
  refine ⟨S ∪ A, Finset.subset_union_left, fun a γ hγ => (hA a γ fun t => ?_).mono ?_⟩
  · simpa using hγ t
  · rintro y (hy | hy)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      exact mem_biUnion (Finset.mem_union_left _ k.2) hk
    · obtain ⟨k, hk, hy⟩ := mem_iUnion₂.1 hy
      exact mem_biUnion (Finset.mem_union_right _ hk) hy

theorem N4 {ι : Type v} (V : ι → Set Y) (t : Y ≃ₜ Y)
    (h : ∀ i j, {n : ℤ | ¬ Disjoint ((t ^ n : Y ≃ₜ Y) '' V i) (V j)}.Finite)
    (S : Finset (ι × ℤ)) :
    ∃ k0 : ℕ, ∀ k : ℤ, (k0 : ℤ) ≤ |k| →
      Disjoint (⋃ s ∈ S, (t ^ s.2 : Y ≃ₜ Y) '' V s.1)
        ((t ^ k : Y ≃ₜ Y) '' ⋃ s ∈ S, (t ^ s.2 : Y ≃ₜ Y) '' V s.1) := by
  have hB : (⋃ s ∈ S, ⋃ r ∈ S, (fun k : ℤ => k + r.2 - s.2) ⁻¹'
      {n : ℤ | ¬ Disjoint ((t ^ n : Y ≃ₜ Y) '' V r.1) (V s.1)}).Finite :=
    S.finite_toSet.biUnion fun s _ => S.finite_toSet.biUnion fun r _ =>
      (h r.1 s.1).preimage (fun k _ l _ hkl => by simpa using hkl)
  obtain ⟨M, hM⟩ := (hB.image Int.natAbs).bddAbove
  refine ⟨M + 1, fun k hk => ?_⟩
  rw [Set.disjoint_left]
  intro y hy hy'
  obtain ⟨s, hs, z, hz, hzy⟩ := mem_iUnion₂.1 hy
  obtain ⟨y', hy', hyy⟩ := hy'
  obtain ⟨r, hr, z', hz', hzy'⟩ := mem_iUnion₂.1 hy'
  have hzz : (t ^ (k + r.2 - s.2) : Y ≃ₜ Y) z' = z := by
    rw [show k + r.2 - s.2 = -s.2 + (k + r.2) by ring, zpow_add, zpow_add, Homeomorph.mul_apply,
      Homeomorph.mul_apply, hzy', hyy, ← hzy, ← Homeomorph.mul_apply, ← zpow_add,
      neg_add_cancel, zpow_zero, Homeomorph.one_apply]
  have hkB : k.natAbs ≤ M := hM (mem_image_of_mem _ (mem_biUnion hs (mem_biUnion hr
    (Set.not_disjoint_iff.2 ⟨z, ⟨z', hz', hzz⟩, hz⟩))))
  have := Int.abs_eq_natAbs k
  omega

/-- The pair condition, from the good cover condition of the statement. -/
theorem pair_of_goodCover {ι : Type v} (U : ι → Set Y)
    (h : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty → ContractibleSpace ↥(⋂ i ∈ s, U i))
    (i j : ι) (hij : (U i ∩ U j).Nonempty) : ContractibleSpace ↥(U i ∩ U j) := by
  classical
  have e : (⋂ k ∈ ({i, j} : Finset ι), U k) = U i ∩ U j := by
    ext y
    simp
  have h' := h {i, j} (Finset.insert_nonempty _ _) (by rwa [e])
  rwa [e] at h'

/-- A finite subfamily of a cover by path connected open sets lies in one with connected union. -/
theorem exists_pathConnected_finset [PathConnectedSpace Y] {κ : Type w} (U : κ → Set Y)
    (hUo : ∀ k, IsOpen (U k)) (hUc : ∀ k, IsPathConnected (U k)) (hU : (⋃ k, U k) = univ)
    (S : Finset κ) : ∃ T : Finset κ, S ⊆ T ∧ IsPathConnected (⋃ k ∈ T, U k) := by
  classical
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨y0⟩ : Nonempty Y := PathConnectedSpace.nonempty
  choose x hx using fun k => (hUc k).nonempty
  let c : ∀ k, Path y0 (x k) := fun k => PathConnectedSpace.somePath y0 (x k)
  set K : Set Y := insert y0 (⋃ k ∈ S, range (c k)) with hKdef
  have hK : IsCompact K :=
    (S.isCompact_biUnion fun k _ => isCompact_range (c k).continuous).insert y0
  have hcK : ∀ k ∈ S, range (c k) ⊆ K := fun k hk =>
    (subset_biUnion_of_mem (u := fun k => range (c k)) hk).trans (subset_insert _ _)
  have hKj : ∀ z ∈ K, JoinedIn K y0 z := by
    rintro z (rfl | hz)
    · exact JoinedIn.refl (mem_insert _ _)
    · obtain ⟨k, hk, hz⟩ := mem_iUnion₂.1 hz
      exact ((isPathConnected_range (c k).continuous).joinedIn y0 ⟨0, (c k).source⟩ z hz).mono
        (hcK k hk)
  obtain ⟨A, hA⟩ := hK.elim_finite_subcover U hUo (by rw [hU]; exact subset_univ _)
  set T := S ∪ A.filter fun k => (U k ∩ K).Nonempty with hT
  have hKT : K ⊆ ⋃ k ∈ T, U k := by
    intro z hz
    obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 (hA hz)
    exact mem_biUnion (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hk, z, hzk, hz⟩)) hzk
  have hmeet : ∀ k ∈ T, (U k ∩ K).Nonempty := by
    intro k hk
    rcases Finset.mem_union.1 hk with hk | hk
    · exact ⟨x k, hx k, hcK k hk ⟨1, (c k).target⟩⟩
    · exact (Finset.mem_filter.1 hk).2
  refine ⟨T, Finset.subset_union_left, y0, hKT (mem_insert _ _), fun {y} hy => ?_⟩
  obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 hy
  obtain ⟨z, hzk, hzK⟩ := hmeet k hk
  exact ((hKj z hzK).mono hKT).trans (((hUc k).joinedIn z hzk y hyk).mono
    (subset_biUnion_of_mem (u := fun k => U k) hk))

theorem zpow_image (t : Y ≃ₜ Y) (m n : ℤ) (A : Set Y) :
    (t ^ m : Y ≃ₜ Y) '' ((t ^ n : Y ≃ₜ Y) '' A) = (t ^ (m + n) : Y ≃ₜ Y) '' A := by
  rw [zpow_add, image_image]
  rfl

theorem contractible_image {A : Set Y} (e : Y ≃ₜ Y) (h : ContractibleSpace A) :
    ContractibleSpace ↥(e '' A) :=
  (e.image A).symm.contractibleSpace

/-- N1 to N4 together, for the translates of a family `V` under the powers of `t`. -/
theorem N5 [SimplyConnectedSpace Y] {ι : Type v} (V : ι → Set Y) (t : Y ≃ₜ Y)
    (hVo : ∀ i, IsOpen (V i)) (hVc : ∀ i, ContractibleSpace (V i))
    (hVV : ∀ i j (n : ℤ), ((t ^ n : Y ≃ₜ Y) '' V i ∩ V j).Nonempty →
      ContractibleSpace ↥((t ^ n : Y ≃ₜ Y) '' V i ∩ V j))
    (hU : (⋃ s : ι × ℤ, (t ^ s.2 : Y ≃ₜ Y) '' V s.1) = univ)
    (h : ∀ i j, {n : ℤ | ¬ Disjoint ((t ^ n : Y ≃ₜ Y) '' V i) (V j)}.Finite)
    (S : Finset (ι × ℤ)) :
    ∃ (T : Finset (ι × ℤ)) (P : Set Y) (k0 : ℕ), S ⊆ T ∧
      P = (⋃ s ∈ T, (t ^ s.2 : Y ≃ₜ Y) '' V s.1) ∧ IsOpen P ∧ IsPathConnected P ∧
      (∀ (a : Y) (γ : Path a a), (∀ r, γ r ∈ ⋃ s ∈ S, (t ^ s.2 : Y ≃ₜ Y) '' V s.1) →
        HomIn P γ (Path.refl a)) ∧
      ∀ k : ℤ, (k0 : ℤ) ≤ |k| → Disjoint P ((t ^ k : Y ≃ₜ Y) '' P) := by
  let U : ι × ℤ → Set Y := fun s => (t ^ s.2 : Y ≃ₜ Y) '' V s.1
  have hUo : ∀ s, IsOpen (U s) := fun s => (t ^ s.2 : Y ≃ₜ Y).isOpenMap _ (hVo s.1)
  have hUc : ∀ s, ContractibleSpace (U s) := fun s => contractible_image _ (hVc s.1)
  have hUU : ∀ s r, (U s ∩ U r).Nonempty → ContractibleSpace ↥(U s ∩ U r) := by
    intro s r hsr
    have e : U s ∩ U r =
        (t ^ r.2 : Y ≃ₜ Y) '' ((t ^ (s.2 - r.2) : Y ≃ₜ Y) '' V s.1 ∩ V r.1) := by
      rw [image_inter (t ^ r.2 : Y ≃ₜ Y).injective, zpow_image, add_sub_cancel]
    rw [e] at hsr ⊢
    exact contractible_image _ (hVV _ _ _ hsr.of_image)
  obtain ⟨T0, hST, hT0⟩ := N3 U hUo hUc hUU hU S
  obtain ⟨T, hT, hTc⟩ := exists_pathConnected_finset U hUo
    (fun s => (N3_simplyConnected (hUc s)).isPathConnected) hU T0
  obtain ⟨k0, hk0⟩ := N4 V t h T
  exact ⟨T, ⋃ s ∈ T, U s, k0, hST.trans hT, rfl, isOpen_biUnion fun s _ => hUo s, hTc,
    fun a γ hγ => (hT0 a γ hγ).mono (biUnion_subset_biUnion_left hT), hk0⟩

end Main

end OMA.H5

namespace OMA.H9

open Set Topology OMA.H5

universe u v w

section Sheets

variable {Y : Type u} {M : Type v} [TopologicalSpace Y] [TopologicalSpace M]
  {t : Y ≃ₜ Y} {p : Y → M}

omit [TopologicalSpace M] in
theorem p_zpow (hfib : ∀ x y, p x = p y ↔ ∃ n : ℤ, y = (t ^ n : Y ≃ₜ Y) x) (n : ℤ) (x : Y) :
    p ((t ^ n : Y ≃ₜ Y) x) = p x :=
  ((hfib x _).2 ⟨n, rfl⟩).symm

theorem zpow_inj (hfree : ∀ (x : Y) (n : ℤ), (t ^ n : Y ≃ₜ Y) x = x → n = 0) {m n : ℤ} {x : Y}
    (h : (t ^ m : Y ≃ₜ Y) x = (t ^ n : Y ≃ₜ Y) x) : m = n := by
  have h1 : (t ^ (-n + m) : Y ≃ₜ Y) x = x := by
    rw [zpow_add, Homeomorph.mul_apply, h, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel,
      zpow_zero, Homeomorph.one_apply]
  have h2 := hfree x _ h1
  omega

/-- A contractible open set has a continuous section, with open range. -/
theorem exists_section [LocallyPathConnectedSpace M] (hp : IsCoveringMap p)
    (hs : Function.Surjective p) {A : Set M} (hAo : IsOpen A) (hAc : ContractibleSpace A) :
    ∃ σ : C(A, Y), (∀ x, p (σ x) = x) ∧ IsOpen (range σ) := by
  have : LocallyPathConnectedSpace A := hAo.locallyPathConnectedSpace
  obtain ⟨a⟩ : Nonempty A := PathConnectedSpace.nonempty
  obtain ⟨y, hy⟩ := hs a
  obtain ⟨σ, ⟨-, hσ⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M)) a y hy
  refine ⟨σ, fun x => congrFun hσ x, ?_⟩
  have hl : IsLocalHomeomorph σ := IsLocalHomeomorph.of_comp (g := p)
    (by rw [hσ]; exact hAo.isOpenEmbedding_subtypeVal.isLocalHomeomorph) hp.isLocalHomeomorph
    σ.continuous
  exact hl.isOpenMap.isOpen_range

theorem section_homeo (hp : Continuous p) {A : Set M} (σ : C(A, Y)) (hσ : ∀ x, p (σ x) = x) :
    ∃ h : range σ ≃ₜ A, ∀ y, (h y : M) = p y := by
  have hm : ∀ y ∈ range σ, p y ∈ A := by
    rintro _ ⟨a, rfl⟩
    rw [hσ]
    exact a.2
  exact ⟨{
    toFun := fun y => ⟨p y, hm y y.2⟩
    invFun := fun x => ⟨σ x, mem_range_self x⟩
    left_inv := by
      rintro ⟨_, a, rfl⟩
      exact Subtype.ext (congrArg σ (Subtype.ext (hσ a)))
    right_inv := fun x => Subtype.ext (hσ x)
    continuous_toFun := (hp.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := σ.continuous.subtype_mk _ }, fun _ => rfl⟩

theorem preimage_eq (hfib : ∀ x y, p x = p y ↔ ∃ n : ℤ, y = (t ^ n : Y ≃ₜ Y) x) {A : Set M}
    (σ : C(A, Y)) (hσ : ∀ x, p (σ x) = x) :
    p ⁻¹' A = ⋃ n : ℤ, (t ^ n : Y ≃ₜ Y) '' range σ := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := (hfib (σ ⟨p x, hx⟩) x).1 (hσ _)
    exact mem_iUnion.2 ⟨n, _, mem_range_self _, hn.symm⟩
  · intro hx
    obtain ⟨n, _, ⟨a, rfl⟩, rfl⟩ := mem_iUnion.1 hx
    rw [mem_preimage, p_zpow hfib, hσ]
    exact a.2

theorem sheet_unique (hfib : ∀ x y, p x = p y ↔ ∃ n : ℤ, y = (t ^ n : Y ≃ₜ Y) x)
    (hfree : ∀ (x : Y) (n : ℤ), (t ^ n : Y ≃ₜ Y) x = x → n = 0) {A : Set M}
    (σ : C(A, Y)) (hσ : ∀ x, p (σ x) = x) {m n : ℤ} {x : Y}
    (hm : x ∈ (t ^ m : Y ≃ₜ Y) '' range σ) (hn : x ∈ (t ^ n : Y ≃ₜ Y) '' range σ) : m = n := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hm
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := hn
  have hab : a = b := by
    have h := congrArg p (ha.trans hb.symm)
    rw [p_zpow hfib, p_zpow hfib, hσ, hσ] at h
    exact Subtype.ext h
  subst hab
  exact zpow_inj hfree (ha.trans hb.symm)

/-- (L1) An open contractible set of the base has a sheet. -/
theorem L1 [LocallyPathConnectedSpace M] (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (hfib : ∀ x y, p x = p y ↔ ∃ n : ℤ, y = (t ^ n : Y ≃ₜ Y) x)
    (hfree : ∀ (x : Y) (n : ℤ), (t ^ n : Y ≃ₜ Y) x = x → n = 0)
    {A : Set M} (hAo : IsOpen A) (hAc : ContractibleSpace A) :
    ∃ V : Set Y, IsOpen V ∧ (∃ h : V ≃ₜ A, ∀ y, (h y : M) = p y) ∧
      p ⁻¹' A = (⋃ n : ℤ, (t ^ n : Y ≃ₜ Y) '' V) ∧
      Pairwise fun m n : ℤ => Disjoint ((t ^ m : Y ≃ₜ Y) '' V) ((t ^ n : Y ≃ₜ Y) '' V) := by
  obtain ⟨σ, hσ, hσo⟩ := exists_section hp hs hAo hAc
  exact ⟨range σ, hσo, section_homeo hp.continuous σ hσ, preimage_eq hfib σ hσ, fun m n hmn =>
    Set.disjoint_left.2 fun x hm hn => hmn (sheet_unique hfib hfree σ hσ hm hn)⟩

theorem inter_mem (hfib : ∀ x y, p x = p y ↔ ∃ n : ℤ, y = (t ^ n : Y ≃ₜ Y) x) {A B : Set M}
    (σ : C(A, Y)) (hσ : ∀ x, p (σ x) = x) (τ : C(B, Y)) (hτ : ∀ x, p (τ x) = x) {n : ℤ} {y : Y}
    (hy : y ∈ (t ^ n : Y ≃ₜ Y) '' range σ ∩ range τ) : p y ∈ A ∩ B := by
  obtain ⟨⟨_, ⟨a, rfl⟩, h⟩, ⟨b, hb⟩⟩ := hy
  constructor
  · rw [← h, p_zpow hfib, hσ]
    exact a.2
  · rw [← hb, hτ]
    exact b.2

/-- If the sheets meet at one point, the two sections agree up to `t ^ n` over the intersection. -/
theorem sections_agree (hp : IsCoveringMap p)
    (hfib : ∀ x y, p x = p y ↔ ∃ n : ℤ, y = (t ^ n : Y ≃ₜ Y) x) {A B : Set M}
    (hAB : PreconnectedSpace ↥(A ∩ B))
    (σ : C(A, Y)) (hσ : ∀ x, p (σ x) = x) (τ : C(B, Y)) (hτ : ∀ x, p (τ x) = x) {n : ℤ} {y : Y}
    (hy : y ∈ (t ^ n : Y ≃ₜ Y) '' range σ ∩ range τ) (z : M) (h1 : z ∈ A) (h2 : z ∈ B) :
    (t ^ n : Y ≃ₜ Y) (σ ⟨z, h1⟩) = τ ⟨z, h2⟩ := by
  obtain ⟨⟨_, ⟨⟨a, ha⟩, rfl⟩, h⟩, ⟨⟨b, hb⟩, hb'⟩⟩ := hy
  have hab : a = b := by
    have h' := congrArg p (h.trans hb'.symm)
    rwa [p_zpow hfib, hσ, hτ] at h'
  subst hab
  have key := hp.eq_of_comp_eq (g₁ := fun x : ↥(A ∩ B) => (t ^ n : Y ≃ₜ Y) (σ ⟨x, x.2.1⟩))
    (g₂ := fun x : ↥(A ∩ B) => τ ⟨x, x.2.2⟩)
    ((t ^ n : Y ≃ₜ Y).continuous.comp (σ.continuous.comp (continuous_subtype_val.subtype_mk _)))
    (τ.continuous.comp (continuous_subtype_val.subtype_mk _))
    (funext fun x => by
      change p ((t ^ n : Y ≃ₜ Y) (σ ⟨x, x.2.1⟩)) = p (τ ⟨x, x.2.2⟩)
      rw [p_zpow hfib, hσ, hτ]) ⟨a, ha, hb⟩ (h.trans hb'.symm)
  exact congrFun key ⟨z, h1, h2⟩

/-- (L2) The nonempty intersections are copies of the intersections in the base. -/
theorem L2_homeo (hp : IsCoveringMap p)
    (hfib : ∀ x y, p x = p y ↔ ∃ n : ℤ, y = (t ^ n : Y ≃ₜ Y) x) {A B : Set M}
    (hAB : PreconnectedSpace ↥(A ∩ B))
    (σ : C(A, Y)) (hσ : ∀ x, p (σ x) = x) (τ : C(B, Y)) (hτ : ∀ x, p (τ x) = x) {n : ℤ}
    (hne : ((t ^ n : Y ≃ₜ Y) '' range σ ∩ range τ).Nonempty) :
    ∃ e : ↥(A ∩ B) ≃ₜ ↥((t ^ n : Y ≃ₜ Y) '' range σ ∩ range τ), ∀ x, p (e x) = x := by
  obtain ⟨y, hy⟩ := hne
  have k := sections_agree hp hfib hAB σ hσ τ hτ hy
  exact ⟨{
    toFun := fun x => ⟨τ ⟨x, x.2.2⟩, ⟨_, mem_range_self _, k x x.2.1 x.2.2⟩, mem_range_self _⟩
    invFun := fun y => ⟨p y, inter_mem hfib σ hσ τ hτ y.2⟩
    left_inv := fun x => Subtype.ext (hτ _)
    right_inv := by
      rintro ⟨_, h, b, rfl⟩
      exact Subtype.ext (congrArg τ (Subtype.ext (hτ b)))
    continuous_toFun :=
      (τ.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
    continuous_invFun := (hp.continuous.comp continuous_subtype_val).subtype_mk _ },
    fun x => hτ _⟩

/-- (L2) At most one translate of a sheet meets another sheet. -/
theorem L2_unique (hp : IsCoveringMap p)
    (hfib : ∀ x y, p x = p y ↔ ∃ n : ℤ, y = (t ^ n : Y ≃ₜ Y) x)
    (hfree : ∀ (x : Y) (n : ℤ), (t ^ n : Y ≃ₜ Y) x = x → n = 0) {A B : Set M}
    (hAB : PreconnectedSpace ↥(A ∩ B))
    (σ : C(A, Y)) (hσ : ∀ x, p (σ x) = x) (τ : C(B, Y)) (hτ : ∀ x, p (τ x) = x) {m n : ℤ}
    (hm : ((t ^ m : Y ≃ₜ Y) '' range σ ∩ range τ).Nonempty)
    (hn : ((t ^ n : Y ≃ₜ Y) '' range σ ∩ range τ).Nonempty) : m = n := by
  obtain ⟨y, hy⟩ := hm
  obtain ⟨z, hz⟩ := hn
  have hz' := inter_mem hfib σ hσ τ hτ hz
  exact zpow_inj hfree ((sections_agree hp hfib hAB σ hσ τ hτ hy _ hz'.1 hz'.2).trans
    (sections_agree hp hfib hAB σ hσ τ hτ hz _ hz'.1 hz'.2).symm)

end Sheets

section Height

variable {Y : Type u} [TopologicalSpace Y] {t : Y ≃ₜ Y}

theorem f_zpow {f : Y → ℝ} (hft : ∀ x, f (t x) = f x + 1) (n : ℤ) :
    ∀ x, f ((t ^ n : Y ≃ₜ Y) x) = f x + n := by
  refine Int.induction_on n ?_ ?_ ?_
  · intro x
    simp
  · intro n ih x
    rw [zpow_add, Homeomorph.mul_apply, ih, zpow_one, hft]
    push_cast
    ring
  · intro n ih x
    have h := hft ((t⁻¹ : Y ≃ₜ Y) x)
    rw [show t ((t⁻¹ : Y ≃ₜ Y) x) = x from t.apply_symm_apply x] at h
    rw [sub_eq_add_neg, zpow_add, Homeomorph.mul_apply, ih, zpow_neg_one]
    push_cast
    linarith

/-- (L3), from the sheets and an invariant partition of unity on `Y`. -/
theorem L3_aux {ι : Type w} [Fintype ι] (V : ι → Set Y) (hVo : ∀ i, IsOpen (V i))
    (hd : ∀ i (m n : ℤ) x, x ∈ (t ^ m : Y ≃ₜ Y) '' V i → x ∈ (t ^ n : Y ≃ₜ Y) '' V i → m = n)
    (h : ∀ i j, {n : ℤ | ¬ Disjoint ((t ^ n : Y ≃ₜ Y) '' V i) (V j)}.Finite)
    (φ : ι → Y → ℝ) (hφ : ∀ i, Continuous (φ i)) (hφt : ∀ i x, φ i (t x) = φ i x)
    (hφ1 : ∀ i x, |φ i x| ≤ 1) (hφs : ∀ x, ∑ i, φ i x = 1) (F : ι → Set Y)
    (hF : ∀ i, IsClosed (F i)) (hF0 : ∀ i x, x ∉ F i → φ i x = 0)
    (hFV : ∀ i, F i ⊆ ⋃ n : ℤ, (t ^ n : Y ≃ₜ Y) '' V i) :
    ∃ f : Y → ℝ, Continuous f ∧ (∀ x, f (t x) = f x + 1) ∧ ∀ j, ∃ B, ∀ x ∈ V j, |f x| ≤ B := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ι → Y → ℤ, ∀ i m x, x ∈ (t ^ m : Y ≃ₜ Y) '' V i → c i x = m := by
    refine ⟨fun i x => if h : ∃ m : ℤ, x ∈ (t ^ m : Y ≃ₜ Y) '' V i then h.choose else 0, ?_⟩
    intro i m x hx
    have h' : ∃ m : ℤ, x ∈ (t ^ m : Y ≃ₜ Y) '' V i := ⟨m, hx⟩
    simp only [dif_pos h']
    exact hd i _ _ x h'.choose_spec hx
  refine ⟨fun x => ∑ i, φ i x * (c i x : ℝ), ?_, ?_, ?_⟩
  · refine continuous_finsetSum _ fun i _ => continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ F i
    · obtain ⟨m, hm⟩ := mem_iUnion.1 (hFV i hx)
      have e : (fun y => φ i y * (m : ℝ)) =ᶠ[𝓝 x] fun y => φ i y * (c i y : ℝ) := by
        filter_upwards [((t ^ m : Y ≃ₜ Y).isOpenMap _ (hVo i)).mem_nhds hm] with y hy
        rw [hc i m y hy]
      exact ((hφ i).mul continuous_const).continuousAt.congr e
    · have e : (fun _ => (0 : ℝ)) =ᶠ[𝓝 x] fun y => φ i y * (c i y : ℝ) := by
        filter_upwards [(hF i).isOpen_compl.mem_nhds hx] with y hy
        rw [hF0 i y hy, zero_mul]
      exact continuousAt_const.congr e
  · intro x
    have e : ∀ i, φ i (t x) * (c i (t x) : ℝ) = φ i x * (c i x : ℝ) + φ i x := by
      intro i
      rw [hφt]
      by_cases hx : x ∈ F i
      · obtain ⟨m, hm⟩ := mem_iUnion.1 (hFV i hx)
        have hm' : t x ∈ (t ^ (1 + m) : Y ≃ₜ Y) '' V i := by
          obtain ⟨v, hv, rfl⟩ := hm
          exact ⟨v, hv, by rw [zpow_add, zpow_one, Homeomorph.mul_apply]⟩
        rw [hc i m x hm, hc i _ _ hm']
        push_cast
        ring
      · rw [hF0 i x hx]
        ring
    change ∑ i, φ i (t x) * (c i (t x) : ℝ) = ∑ i, φ i x * (c i x : ℝ) + 1
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, hφs]
  · intro j
    have hB : ∀ i, ∃ B : ℕ, ∀ x ∈ V j, |φ i x * (c i x : ℝ)| ≤ B := by
      intro i
      obtain ⟨B, hB⟩ := ((h i j).image Int.natAbs).bddAbove
      refine ⟨B, fun x hxj => ?_⟩
      by_cases hx : x ∈ F i
      · obtain ⟨m, hm⟩ := mem_iUnion.1 (hFV i hx)
        have hmB : m.natAbs ≤ B :=
          hB (mem_image_of_mem _ (Set.not_disjoint_iff.2 ⟨x, hm, hxj⟩))
        have hmB' : |(m : ℝ)| ≤ B := by
          have h1 : |m| ≤ (B : ℤ) := by
            rw [Int.abs_eq_natAbs]
            exact_mod_cast hmB
          exact_mod_cast h1
        rw [hc i m x hm, abs_mul]
        calc |φ i x| * |(m : ℝ)| ≤ 1 * |(m : ℝ)| :=
              mul_le_mul_of_nonneg_right (hφ1 i x) (abs_nonneg _)
          _ ≤ B := by rwa [one_mul]
      · rw [hF0 i x hx, zero_mul, abs_zero]
        exact Nat.cast_nonneg B
    choose B hB using hB
    exact ⟨∑ i, (B i : ℝ), fun x hx => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => hB i x hx)⟩

/-- (L4), last part: two equivariant functions stay close along the translates of a compact set. -/
theorem L4_compact {f s : Y → ℝ} (hf : Continuous f) (hft : ∀ x, f (t x) = f x + 1)
    (hs : Continuous s) (hst : ∀ x, s (t x) = s x + 1) {K : Set Y} (hK : IsCompact K) :
    ∃ C, ∀ x ∈ ⋃ n : ℤ, (t ^ n : Y ≃ₜ Y) '' K, |f x - s x| ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf.sub hs).continuousOn
  refine ⟨C, fun x hx => ?_⟩
  obtain ⟨n, y, hy, rfl⟩ := mem_iUnion.1 hx
  rw [f_zpow hft, f_zpow hst, add_sub_add_right_eq_sub]
  exact hC y hy

/-- (L4), first part, from the sheets and any height function bounded on each sheet. -/
theorem L4_aux [SimplyConnectedSpace Y] {ι : Type w} [Fintype ι] (V : ι → Set Y)
    (hVo : ∀ i, IsOpen (V i)) (hVc : ∀ i, ContractibleSpace (V i))
    (hVV : ∀ i j (n : ℤ), ((t ^ n : Y ≃ₜ Y) '' V i ∩ V j).Nonempty →
      ContractibleSpace ↥((t ^ n : Y ≃ₜ Y) '' V i ∩ V j))
    (hU : (⋃ s : ι × ℤ, (t ^ s.2 : Y ≃ₜ Y) '' V s.1) = univ)
    (h : ∀ i j, {n : ℤ | ¬ Disjoint ((t ^ n : Y ≃ₜ Y) '' V i) (V j)}.Finite)
    (f : Y → ℝ) (hft : ∀ x, f (t x) = f x + 1) (hfB : ∀ i, ∃ B, ∀ x ∈ V i, |f x| ≤ B) (e : ℝ) :
    ∃ (P : Set Y) (k0 : ℕ), IsOpen P ∧ IsPathConnected P ∧
      (∀ (a : Y) (γ : Path a a), (∀ r, |f (γ r)| < e) → HomIn P γ (Path.refl a)) ∧
      (∀ k : ℤ, (k0 : ℤ) ≤ |k| → Disjoint P ((t ^ k : Y ≃ₜ Y) '' P)) ∧
      ∀ x ∈ P, f x ∈ Ioo (-(k0 : ℝ)) k0 := by
  choose B hB using hfB
  have hB' : ∀ i, ∀ x ∈ V i, |f x| ≤ ∑ i, |B i| := fun i x hx =>
    ((hB i x hx).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |B i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
  obtain ⟨N, hN⟩ := exists_nat_ge ((∑ i, |B i|) + e)
  obtain ⟨T, P, k0, -, hP, hPo, hPc, hloop, hdis⟩ := N5 V t hVo hVc hVV hU h
    (Finset.univ ×ˢ Finset.Icc (-(N : ℤ)) N)
  obtain ⟨k1, hk1⟩ := exists_nat_gt ((∑ i, |B i|) + ∑ s ∈ T, |(s.2 : ℝ)|)
  refine ⟨P, max k0 k1, hPo, hPc, fun a γ hγ => hloop a γ fun r => ?_, fun k hk => hdis k ?_, ?_⟩
  · obtain ⟨⟨i, m⟩, v, hv, hvr⟩ := mem_iUnion.1 (hU.symm ▸ mem_univ (γ r) :
      γ r ∈ ⋃ s : ι × ℤ, (t ^ s.2 : Y ≃ₜ Y) '' V s.1)
    refine mem_iUnion₂.2 ⟨(i, m), ?_, v, hv, hvr⟩
    have h1 := hγ r
    rw [← hvr, f_zpow hft] at h1
    have h2 := abs_lt.1 h1
    have h3 := abs_le.1 (hB' i v hv)
    have h4 : -(N : ℝ) ≤ m := by linarith [h2.1, h3.2]
    have h5 : (m : ℝ) ≤ N := by linarith [h2.2, h3.1]
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_Icc.2
      ⟨by exact_mod_cast h4, by exact_mod_cast h5⟩⟩
  · exact le_trans (by exact_mod_cast le_max_left k0 k1) hk
  · intro x hx
    rw [hP] at hx
    obtain ⟨s, hs, v, hv, rfl⟩ := mem_iUnion₂.1 hx
    have h1 : |(s.2 : ℝ)| ≤ ∑ s ∈ T, |(s.2 : ℝ)| :=
      Finset.single_le_sum (f := fun s : ι × ℤ => |(s.2 : ℝ)|) (fun s _ => abs_nonneg _) hs
    have h2 : (k1 : ℝ) ≤ ((max k0 k1 : ℕ) : ℝ) := by exact_mod_cast le_max_right k0 k1
    rw [f_zpow hft, mem_Ioo, ← abs_lt]
    have h3 := abs_add_le (f v) (s.2 : ℝ)
    have h4 := hB' _ v hv
    linarith

end Height

section Main

variable {Y : Type u} {M : Type v} [TopologicalSpace Y] [TopologicalSpace M]

/-- (L1), (L2), (L3) for a finite good cover of the base. -/
theorem L123 [LocallyPathConnectedSpace M] [NormalSpace M] (t : Y ≃ₜ Y) (p : Y → M)
    (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (hfib : ∀ x y, p x = p y ↔ ∃ n : ℤ, y = (t ^ n : Y ≃ₜ Y) x)
    (hfree : ∀ (x : Y) (n : ℤ), (t ^ n : Y ≃ₜ Y) x = x → n = 0)
    {ι : Type w} [Fintype ι] (U : ι → Set M)
    (hU : ∀ i, IsOpen (U i) ∧ ContractibleSpace ↥(U i)) (hUU : (⋃ i, U i) = univ)
    (hUi : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, U i)) :
    ∃ (V : ι → Set Y) (f : Y → ℝ),
      (∀ i, IsOpen (V i)) ∧ (∀ i, ∃ h : V i ≃ₜ U i, ∀ y, (h y : M) = p y) ∧
      (∀ i, p ⁻¹' U i = ⋃ n : ℤ, (t ^ n : Y ≃ₜ Y) '' V i) ∧
      (∀ i (m n : ℤ) x, x ∈ (t ^ m : Y ≃ₜ Y) '' V i → x ∈ (t ^ n : Y ≃ₜ Y) '' V i → m = n) ∧
      (∀ i j (n : ℤ), ((t ^ n : Y ≃ₜ Y) '' V i ∩ V j).Nonempty →
        ∃ e : ↥(U i ∩ U j) ≃ₜ ↥((t ^ n : Y ≃ₜ Y) '' V i ∩ V j), ∀ x, p (e x) = x) ∧
      (∀ i j (m n : ℤ), ((t ^ m : Y ≃ₜ Y) '' V i ∩ V j).Nonempty →
        ((t ^ n : Y ≃ₜ Y) '' V i ∩ V j).Nonempty → m = n) ∧
      (⋃ s : ι × ℤ, (t ^ s.2 : Y ≃ₜ Y) '' V s.1) = univ ∧
      Continuous f ∧ (∀ x, f (t x) = f x + 1) ∧ ∀ i, ∃ B, ∀ x ∈ V i, |f x| ≤ B := by
  choose σ hσ hσo using fun i => exists_section hp hs (hU i).1 (hU i).2
  have hpre : ∀ i j (n : ℤ), ((t ^ n : Y ≃ₜ Y) '' range (σ i) ∩ range (σ j)).Nonempty →
      PreconnectedSpace ↥(U i ∩ U j) := by
    rintro i j n ⟨y, hy⟩
    have := pair_of_goodCover U hUi i j ⟨_, inter_mem hfib (σ i) (hσ i) (σ j) (hσ j) hy⟩
    infer_instance
  have hun : ∀ i j (m n : ℤ), ((t ^ m : Y ≃ₜ Y) '' range (σ i) ∩ range (σ j)).Nonempty →
      ((t ^ n : Y ≃ₜ Y) '' range (σ i) ∩ range (σ j)).Nonempty → m = n := fun i j m n hm hn =>
    L2_unique hp hfib hfree (hpre i j m hm) (σ i) (hσ i) (σ j) (hσ j) hm hn
  have hfin : ∀ i j, {n : ℤ | ¬ Disjoint ((t ^ n : Y ≃ₜ Y) '' range (σ i)) (range (σ j))}.Finite :=
    fun i j => Set.Subsingleton.finite fun m hm n hn =>
      hun i j m n (Set.not_disjoint_iff_nonempty_inter.1 hm)
        (Set.not_disjoint_iff_nonempty_inter.1 hn)
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ U
    (fun i => (hU i).1) (locallyFinite_of_finite U) hUU.ge
  have hpt : ∀ x, p (t x) = p x := fun x => by simpa using p_zpow hfib 1 x
  obtain ⟨f, hf, hft, hfB⟩ := L3_aux (t := t) (fun i => range (σ i)) hσo
    (fun i m n x => sheet_unique hfib hfree (σ i) (hσ i)) hfin (fun i x => φ i (p x))
    (fun i => (φ i).continuous.comp hp.continuous) (fun i x => by rw [hpt])
    (fun i x => by rw [abs_of_nonneg (φ.nonneg i _)]; exact φ.le_one i _)
    (fun x => by rw [← finsum_eq_sum_of_fintype]; exact φ.sum_eq_one (mem_univ _))
    (fun i => p ⁻¹' tsupport (φ i)) (fun i => (isClosed_tsupport _).preimage hp.continuous)
    (fun i x hx => image_eq_zero_of_notMem_tsupport hx)
    (fun i => (preimage_mono (hφ i)).trans (preimage_eq hfib (σ i) (hσ i)).le)
  refine ⟨fun i => range (σ i), f, hσo, fun i => section_homeo hp.continuous (σ i) (hσ i),
    fun i => preimage_eq hfib (σ i) (hσ i),
    fun i m n x => sheet_unique hfib hfree (σ i) (hσ i),
    fun i j n hn => L2_homeo hp hfib (hpre i j n hn) (σ i) (hσ i) (σ j) (hσ j) hn, hun, ?_,
    hf, hft, hfB⟩
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hUU.ge (mem_univ (p x)))
  obtain ⟨n, hn⟩ := mem_iUnion.1 ((preimage_eq hfib (σ i) (hσ i)).le hi)
  exact mem_iUnion.2 ⟨(i, n), hn⟩

/-- (L4) The nerve step for an infinite cyclic covering. One function `f` serves every `e`. -/
theorem L4 [SimplyConnectedSpace Y] [LocallyPathConnectedSpace M] [NormalSpace M]
    (t : Y ≃ₜ Y) (p : Y → M) (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (hfib : ∀ x y, p x = p y ↔ ∃ n : ℤ, y = (t ^ n : Y ≃ₜ Y) x)
    (hfree : ∀ (x : Y) (n : ℤ), (t ^ n : Y ≃ₜ Y) x = x → n = 0)
    {ι : Type w} [Fintype ι] (U : ι → Set M)
    (hU : ∀ i, IsOpen (U i) ∧ ContractibleSpace ↥(U i)) (hUU : (⋃ i, U i) = univ)
    (hUi : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, U i)) :
    ∃ f : Y → ℝ, Continuous f ∧ (∀ x, f (t x) = f x + 1) ∧
      (∀ e : ℝ, ∃ (P : Set Y) (k0 : ℕ), IsOpen P ∧ IsPathConnected P ∧
        (∀ (a : Y) (γ : Path a a), (∀ r, |f (γ r)| < e) → HomIn P γ (Path.refl a)) ∧
        (∀ k : ℤ, (k0 : ℤ) ≤ |k| → Disjoint P ((t ^ k : Y ≃ₜ Y) '' P)) ∧
        ∀ x ∈ P, f x ∈ Ioo (-(k0 : ℝ)) k0) ∧
      ∀ (K : Set Y) (s : Y → ℝ), IsCompact K → Continuous s → (∀ x, s (t x) = s x + 1) →
        ∃ C, ∀ x ∈ ⋃ n : ℤ, (t ^ n : Y ≃ₜ Y) '' K, |f x - s x| ≤ C := by
  obtain ⟨V, f, hVo, hVh, -, -, hVV, hun, hcov, hf, hft, hfB⟩ :=
    L123 t p hp hs hfib hfree U hU hUU hUi
  refine ⟨f, hf, hft, fun e => ?_, fun K s hK hsc hst => L4_compact hf hft hsc hst hK⟩
  refine L4_aux V hVo (fun i => ?_) (fun i j n hn => ?_) hcov (fun i j => ?_) f hft hfB e
  · obtain ⟨h, -⟩ := hVh i
    have := (hU i).2
    exact h.contractibleSpace
  · obtain ⟨h, -⟩ := hVV i j n hn
    have := pair_of_goodCover U hUi i j (by
      obtain ⟨y, hy⟩ := hn
      exact ⟨_, (h.symm ⟨y, hy⟩).2⟩)
    exact h.symm.contractibleSpace
  · exact Set.Subsingleton.finite fun m hm n hn =>
      hun i j m n (Set.not_disjoint_iff_nonempty_inter.1 hm)
        (Set.not_disjoint_iff_nonempty_inter.1 hn)

end Main

end OMA.H9

namespace OMA.H10

open Set Topology OMA.H6 OMA.H5 OMA.H9

universe u v w

/-! ### A1: the infinite cyclic cover of the limit -/

section General

/-- An increasing union of open simply connected pieces is simply connected. -/
theorem simplyConnected_lim {S : ℕ → Type u} [∀ k, TopologicalSpace (S k)]
    [∀ k, SimplyConnectedSpace (S k)] {f : ∀ k, S k → S (k + 1)} {Y : Type v}
    [TopologicalSpace Y] {i : ∀ k, S k → Y} (hi : ∀ k, IsOpenEmbedding (i k))
    (hif : ∀ k x, i (k + 1) (f k x) = i k x) (hU : (⋃ k, range (i k)) = univ) :
    SimplyConnectedSpace Y := by
  have hm : Monotone fun k => range (i k) := range_mono hif
  have hs : ∀ k, IsSimplyConnected (range (i k)) := fun k =>
    (hi k).isEmbedding.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.1 inferInstance
  have hj : ∀ K : Set Y, IsCompact K → ∃ k, K ⊆ range (i k) := fun K hK =>
    hK.elim_directed_cover (fun k => range (i k)) (fun k => (hi k).isOpen_range)
      (by rw [hU]; exact subset_univ K) hm.directed_le
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨?_, fun x γ => ?_⟩
  · obtain ⟨x⟩ : Nonempty (S 0) := inferInstance
    refine ⟨⟨i 0 x⟩, fun a b => ?_⟩
    obtain ⟨k, hk⟩ := hj {a, b} (Set.toFinite _).isCompact
    exact ((hs k).isPathConnected.joinedIn a (hk (by simp)) b (hk (by simp))).joined
  · obtain ⟨k, hk⟩ := hj (range γ) (isCompact_range γ.continuous)
    obtain ⟨H, -⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.1 (hs k)).2 x γ
      fun t => hk ⟨t, rfl⟩
    exact ⟨H⟩

/-- A quotient map by a homeomorphism that acts freely and discontinuously is a covering. -/
theorem covering_of_action {Y : Type u} {M : Type v} [TopologicalSpace Y] [TopologicalSpace M]
    (t : Y ≃ₜ Y) (p : Y → M) (hq : IsQuotientMap p)
    (hfib : ∀ x y, p x = p y ↔ ∃ n : ℤ, y = (t ^ n : Y ≃ₜ Y) x)
    (hdis : ∀ e : Y, ∃ U ∈ 𝓝 e, ∀ n : ℤ, ((t ^ n : Y ≃ₜ Y) '' U ∩ U).Nonempty → n = 0) :
    IsCoveringMap p := by
  letI : AddAction ℤ Y :=
    { vadd := fun n x => (t ^ n : Y ≃ₜ Y) x
      zero_vadd := fun x => by
        change (t ^ (0 : ℤ) : Y ≃ₜ Y) x = x
        rw [zpow_zero]
        rfl
      add_vadd := fun m n x => by
        change (t ^ (m + n) : Y ≃ₜ Y) x = (t ^ m : Y ≃ₜ Y) ((t ^ n : Y ≃ₜ Y) x)
        rw [zpow_add]
        rfl }
  have h : IsAddQuotientCoveringMap p ℤ :=
    { toIsQuotientMap := hq
      continuous_const_vadd := fun n => (t ^ n : Y ≃ₜ Y).continuous
      apply_eq_iff_mem_orbit := fun {a b} => eq_comm.trans ((hfib b a).trans
        ⟨fun ⟨n, h⟩ => ⟨n, h.symm⟩, fun ⟨n, h⟩ => ⟨n, h.symm⟩⟩)
      disjoint := hdis }
  exact h.isCoveringMap

end General

section Tower

variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] {E : Type w} [NormedAddCommGroup E]
  [NormedSpace ℝ E] (L : E ≃L[ℝ] V × ℝ) {F : ℕ → E → E}

/-- The limit of the maps `F k : E → E`. -/
abbrev Y (F : ℕ → E → E) : Type w := Lim (S := fun _ => E) F

/-- The stage `k` of the limit. -/
abbrev J (F : ℕ → E → E) (k : ℕ) : E → Y F := incl (S := fun _ => E) F k

theorem L_deck (x : E) (m : ℤ) : L (x + m • deck L) = ((L x).1, (L x).2 + m) := by
  rw [map_add, map_zsmul, deck, L.apply_symm_apply]
  exact Prod.ext (by simp) (by simp)

/-- The hypotheses (a) - (d) on the steps of a tower. -/
def IsTower (F : ℕ → E → E) : Prop :=
  (∀ k, ContDiff ℝ ⊤ (F k)) ∧
  (∀ k x, ∃ F' : E ≃L[ℝ] E, HasFDerivAt (F k) (F' : E →L[ℝ] E) x) ∧
  (∀ k x, F k (x + deck L) = F k x + deck L) ∧
  (∀ k x y, proj L (F k x) = proj L (F k y) → proj L x = proj L y)

variable {L}

theorem IsTower.isOpenEmbedding [CompleteSpace E] (h : IsTower L F) (k : ℕ) :
    IsOpenEmbedding (F k) := by
  obtain ⟨hF, hF', hd, hinj⟩ := h
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (hF k).continuous (fun x y e => ?_) ?_
  · obtain ⟨m, rfl⟩ := (proj_eq_iff L).1 (hinj k x y (congrArg _ e))
    rw [equivariant_zsmul L (hd k), left_eq_add] at e
    rw [e, add_zero]
  · exact isOpenMap_iff_nhds_le.2 fun x => by
      obtain ⟨F', h'⟩ := hF' k x
      exact ((hF k).contDiffAt.hasStrictFDerivAt' h' (by simp)).map_nhds_eq_of_equiv.ge

theorem J_openEmbedding [CompleteSpace E] (h : IsTower L F) (k : ℕ) : IsOpenEmbedding (J F k) :=
  incl_isOpenEmbedding (S := fun _ => E) F h.isOpenEmbedding k

theorem J_succ (k : ℕ) (x : E) : J F (k + 1) (F k x) = J F k x :=
  incl_succ (S := fun _ => E) F k x

theorem J_cover : (⋃ k, range (J F k)) = univ := incl_cover (S := fun _ => E) F

theorem exists_J (y : Y F) : ∃ k x, J F k x = y := mem_iUnion.1 (J_cover.ge (mem_univ y))

theorem exists_J₂ (y z : Y F) : ∃ k a b, J F k a = y ∧ J F k b = z := by
  have hm : Monotone fun k => range (J F k) := range_mono (S := fun _ => E) (f := F) J_succ
  obtain ⟨k, hk⟩ := exists_J y
  obtain ⟨l, hl⟩ := exists_J z
  obtain ⟨a, ha⟩ := hm (le_max_left k l) hk
  obtain ⟨b, hb⟩ := hm (le_max_right k l) hl
  exact ⟨_, a, b, ha, hb⟩

theorem Y_simplyConnected [CompleteSpace E] (h : IsTower L F) : SimplyConnectedSpace (Y F) :=
  simplyConnected_lim (S := fun _ => E) (f := F) (J_openEmbedding h) J_succ J_cover

theorem tr_add {c : E} (hc : ∀ k x, F k (x + c) = F k x + c) {k m : ℕ} (h : k ≤ m) (x : E) :
    tr (S := fun _ => E) F h (x + c) = tr (S := fun _ => E) F h x + c := by
  induction m, h using Nat.le_induction with
  | base => rw [tr_self, tr_self]
  | succ m h ih =>
    rw [tr_succ (S := fun _ => E) F h, tr_succ (S := fun _ => E) F h, ih, hc]

/-- The translation of the limit by a vector that all steps respect. -/
def shiftFun (c : E) (hc : ∀ k x, F k (x + c) = F k x + c) : Y F → Y F :=
  Quotient.map (sa := limSetoid (S := fun _ => E) F) (sb := limSetoid (S := fun _ => E) F)
    (fun x => ⟨x.1, x.2 + c⟩) fun _ _ ⟨m, hx, hy, e⟩ => ⟨m, hx, hy, by
      rw [tr_add hc, tr_add hc, e]⟩

theorem shiftFun_J {c : E} (hc : ∀ k x, F k (x + c) = F k x + c) (k : ℕ) (x : E) :
    shiftFun c hc (J F k x) = J F k (x + c) := rfl

theorem J_continuous (k : ℕ) : Continuous (J F k) :=
  continuous_def.2 fun _ hU => (isOpen_lim (S := fun _ => E) F).1 hU k

theorem continuous_Y {Z : Type u} [TopologicalSpace Z] {g : Y F → Z}
    (hg : ∀ k, Continuous fun x => g (J F k x)) : Continuous g :=
  continuous_def.2 fun _ hU => (isOpen_lim (S := fun _ => E) F).2 fun k => hU.preimage (hg k)

theorem shiftFun_continuous {c : E} (hc : ∀ k x, F k (x + c) = F k x + c) :
    Continuous (shiftFun c hc) :=
  continuous_Y fun k => (J_continuous k).comp (continuous_id.add continuous_const)

/-- The deck translation of the limit. -/
theorem exists_deck (h : IsTower L F) :
    ∃ t : Y F ≃ₜ Y F, ∀ k x, t (J F k x) = J F k (x + deck L) := by
  have h1 := h.2.2.1
  have h2 : ∀ k x, F k (x + -deck L) = F k x + -deck L := fun k x => by
    have := h1 k (x + -deck L)
    rw [neg_add_cancel_right] at this
    rw [this, add_neg_cancel_right]
  exact ⟨{
    toFun := shiftFun _ h1
    invFun := shiftFun _ h2
    left_inv := fun y => by
      obtain ⟨k, x, rfl⟩ := exists_J y
      rw [shiftFun_J, shiftFun_J, add_neg_cancel_right]
    right_inv := fun y => by
      obtain ⟨k, x, rfl⟩ := exists_J y
      rw [shiftFun_J, shiftFun_J, neg_add_cancel_right]
    continuous_toFun := shiftFun_continuous h1
    continuous_invFun := shiftFun_continuous h2 }, fun _ _ => rfl⟩

theorem deck_zpow {t : Y F ≃ₜ Y F} (ht : ∀ k x, t (J F k x) = J F k (x + deck L)) (n : ℤ) :
    ∀ k x, (t ^ n : Y F ≃ₜ Y F) (J F k x) = J F k (x + n • deck L) := by
  refine Int.induction_on n ?_ ?_ ?_
  · intro k x
    rw [zpow_zero, zero_zsmul, add_zero]
    rfl
  · intro n ih k x
    rw [zpow_add, Homeomorph.mul_apply, zpow_one, ht, ih, add_zsmul, one_zsmul, add_assoc,
      add_comm (deck L)]
  · intro n ih k x
    have h1 : (t⁻¹ : Y F ≃ₜ Y F) (J F k x) = J F k (x - deck L) := by
      refine t.injective ?_
      rw [show t ((t⁻¹ : Y F ≃ₜ Y F) (J F k x)) = J F k x from t.apply_symm_apply _, ht,
        sub_add_cancel]
    rw [sub_eq_add_neg, zpow_add, Homeomorph.mul_apply, zpow_neg_one, h1, ih, add_zsmul,
      neg_one_zsmul]
    congr 1
    abel

theorem J_deck_inj [CompleteSpace E] (h : IsTower L F) {k : ℕ} {x y : E} {n : ℤ}
    (e : J F k (x + n • deck L) = J F k y) : (L y).2 = (L x).2 + n := by
  rw [← (J_openEmbedding h k).injective e, L_deck]

theorem deck_free [CompleteSpace E] (h : IsTower L F) {t : Y F ≃ₜ Y F}
    (ht : ∀ k x, t (J F k x) = J F k (x + deck L)) (y : Y F) (n : ℤ)
    (e : (t ^ n : Y F ≃ₜ Y F) y = y) : n = 0 := by
  obtain ⟨k, x, rfl⟩ := exists_J y
  rw [deck_zpow ht] at e
  have h1 := J_deck_inj h e
  exact_mod_cast (left_eq_add.1 h1 : (n : ℝ) = 0)

theorem deck_disjoint [CompleteSpace E] (h : IsTower L F) {t : Y F ≃ₜ Y F}
    (ht : ∀ k x, t (J F k x) = J F k (x + deck L)) (y : Y F) :
    ∃ U ∈ 𝓝 y, ∀ n : ℤ, ((t ^ n : Y F ≃ₜ Y F) '' U ∩ U).Nonempty → n = 0 := by
  obtain ⟨k, x, rfl⟩ := exists_J y
  have hL : Continuous fun z => (L z).2 := continuous_snd.comp L.continuous
  refine ⟨J F k '' {z | |(L z).2 - (L x).2| < 1 / 2}, (J_openEmbedding h k).isOpenMap.image_mem_nhds
    ((isOpen_lt (hL.sub continuous_const).abs continuous_const).mem_nhds (by simp)), ?_⟩
  rintro n ⟨_, ⟨_, ⟨a, ha, rfl⟩, e⟩, b, hb, rfl⟩
  rw [deck_zpow ht] at e
  have h1 := J_deck_inj h e
  have h2 := abs_lt.1 (show |(L a).2 - (L x).2| < 1 / 2 from ha)
  have h3 := abs_lt.1 (show |(L b).2 - (L x).2| < 1 / 2 from hb)
  have h4 : |(n : ℝ)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast h4)

variable {M : Type u} [TopologicalSpace M] {j : ℕ → V × AddCircle (1 : ℝ) → M}

/-- The covering from the limit of the maps `F k` to the limit of the solid tori. -/
theorem exists_cover [CompleteSpace E] (h : IsTower L F) (hj : ∀ k, IsOpenEmbedding (j k))
    (hjF : ∀ k x, j (k + 1) (proj L (F k x)) = j k (proj L x))
    (hU : (⋃ k, range (j k)) = univ) {t : Y F ≃ₜ Y F}
    (ht : ∀ k x, t (J F k x) = J F k (x + deck L)) :
    ∃ p : Y F → M, (∀ k x, p (J F k x) = j k (proj L x)) ∧ IsCoveringMap p ∧
      Function.Surjective p ∧ ∀ x y, p x = p y ↔ ∃ n : ℤ, y = (t ^ n : Y F ≃ₜ Y F) x := by
  have hjt : ∀ {k m : ℕ} (hkm : k ≤ m) (x : E),
      j m (proj L (tr (S := fun _ => E) F hkm x)) = j k (proj L x) := fun {k m} hkm x => by
    induction m, hkm using Nat.le_induction with
    | base => rw [tr_self]
    | succ m hkm ih => rw [tr_succ (S := fun _ => E) F hkm, hjF, ih]
  let p : Y F → M := Quotient.lift (s := limSetoid (S := fun _ => E) F)
    (fun x => j x.1 (proj L x.2)) fun x y ⟨m, hx, hy, e⟩ => by
      rw [← hjt hx, e, hjt hy]
  have hp : ∀ k x, p (J F k x) = j k (proj L x) := fun _ _ => rfl
  have hs : Function.Surjective p := fun z => by
    obtain ⟨k, w, rfl⟩ := mem_iUnion.1 (hU.ge (mem_univ z))
    obtain ⟨x, rfl⟩ := proj_surjective L w
    exact ⟨J F k x, hp k x⟩
  have hc : Continuous p := continuous_Y fun k => (hj k).continuous.comp (proj_continuous L)
  have ho : IsOpenMap p := fun U hUo => by
    have : p '' U = ⋃ k, j k '' (proj L '' (J F k ⁻¹' U)) := by
      ext z
      simp only [mem_iUnion, mem_image, mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨k, x, rfl⟩ := exists_J y
        exact ⟨k, _, ⟨x, hy, rfl⟩, (hp k x).symm⟩
      · rintro ⟨k, _, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨_, hx, hp k x⟩
    rw [this]
    exact isOpen_iUnion fun k => (hj k).isOpenMap _
      (proj_isOpenMap L _ (hUo.preimage (J_continuous k)))
  have hfib : ∀ x y, p x = p y ↔ ∃ n : ℤ, y = (t ^ n : Y F ≃ₜ Y F) x := fun x y => by
    obtain ⟨k, a, b, rfl, rfl⟩ := exists_J₂ x y
    rw [hp, hp, (hj k).injective.eq_iff, proj_eq_iff]
    refine exists_congr fun n => ?_
    rw [deck_zpow ht, (J_openEmbedding h k).injective.eq_iff]
  exact ⟨p, hp, covering_of_action t p (IsOpenQuotientMap.mk hs hc ho).isQuotientMap hfib
    (deck_disjoint h ht), hs, hfib⟩

/-- An equivariant function stays close to the height along every closed tube of every stage. -/
theorem tube_bound [ProperSpace V] {t : Y F ≃ₜ Y F}
    (ht : ∀ k x, t (J F k x) = J F k (x + deck L)) {f : Y F → ℝ} (hf : Continuous f)
    (hft : ∀ x, f (t x) = f x + 1) (k : ℕ) (R : ℝ) :
    ∃ C, ∀ x, ‖(L x).1‖ ≤ R → |f (J F k x) - (L x).2| ≤ C := by
  have hK : IsCompact (L.symm '' (Metric.closedBall (0 : V) R ×ˢ Icc (0 : ℝ) 1)) :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).image L.symm.continuous
  have hL : Continuous fun z => (L z).2 := continuous_snd.comp L.continuous
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((hf.comp (J_continuous k)).sub hL).continuousOn
  refine ⟨C, fun x hx => ?_⟩
  have h1 := L_deck L x (-⌊(L x).2⌋)
  have h2 := hC (x + (-⌊(L x).2⌋) • deck L) ⟨L (x + (-⌊(L x).2⌋) • deck L), by
    rw [h1]
    refine ⟨mem_closedBall_zero_iff.2 hx, ?_, ?_⟩
    · push_cast
      linarith [Int.floor_le (L x).2]
    · push_cast
      linarith [Int.lt_floor_add_one (L x).2], L.symm_apply_apply _⟩
  have h3 : f (J F k (x + (-⌊(L x).2⌋) • deck L)) = f (J F k x) + ((-⌊(L x).2⌋ : ℤ) : ℝ) := by
    rw [← deck_zpow ht, f_zpow hft]
  have h4 : f (J F k (x + (-⌊(L x).2⌋) • deck L)) - (L (x + (-⌊(L x).2⌋) • deck L)).2 =
      f (J F k x) - (L x).2 := by
    rw [h3, h1]
    ring
  rw [← h4]
  exact h2

/-! ### A2: what a finite good cover gives on the limit -/

variable (L)

/-- Exactly what `L4` gives for the limit of the tower, its deck translation `t` and the heights of
the stages: one function `f`; for every `e` a set `P` and a number `k0`; for every stage `k` and
radius `R` a bound `C`. -/
def NerveData (F : ℕ → E → E) (t : Y F ≃ₜ Y F) : Prop :=
  ∃ f : Y F → ℝ, Continuous f ∧ (∀ x, f (t x) = f x + 1) ∧
    (∀ e : ℝ, ∃ (P : Set (Y F)) (k0 : ℕ), IsOpen P ∧ IsPathConnected P ∧
      (∀ (a : Y F) (γ : Path a a), (∀ r, |f (γ r)| < e) → HomIn P γ (Path.refl a)) ∧
      (∀ k : ℤ, (k0 : ℤ) ≤ |k| → Disjoint P ((t ^ k : Y F ≃ₜ Y F) '' P)) ∧
      ∀ x ∈ P, f x ∈ Ioo (-(k0 : ℝ)) k0) ∧
    ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x : E, ‖(L x).1‖ ≤ R → |f (J F k x) - (L x).2| ≤ C

end Tower

section Statement

local instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- The statement gives the nerve data for every tower. -/
theorem nerveData_of_statement (H : Statement.{0, 0})
    (L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ)
    {F : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : IsTower L F)
    {t : Y F ≃ₜ Y F} (ht : ∀ k x, t (J F k x) = J F k (x + deck L)) : NerveData L F t := by
  obtain ⟨M, _, _, j, _, _, _, _, h5, h6, h7, -, h9⟩ :=
    exists_limit_of_equivariant L (n := ⊤) (by simp) F h.1 h.2.1 h.2.2.1 h.2.2.2
  obtain ⟨n, U, hU, hUU, hUi⟩ := H 3 M (AddCircle (1 : ℝ)) h5
  obtain ⟨p, -, hp, hs, hfib⟩ := exists_cover h h6 h7 h9 ht
  have : SimplyConnectedSpace (Y F) := Y_simplyConnected h
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨f, hf, hft, h1, -⟩ := L4 t p hp hs hfib (deck_free h ht) U hU hUU hUi
  exact ⟨f, hf, hft, h1, tube_bound ht hf hft⟩

end Statement

end OMA.H10

section
namespace OMA.H11

open Set Topology Complex
open scoped ComplexConjugate

noncomputable section

/-! ### Logarithms and winding numbers -/

theorem const_of_exp_eq_one {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {h : X → ℂ}
    (hc : Continuous h) (h1 : ∀ x, exp (h x) = 1) (x y : X) : h x = h y :=
  Complex.isCoveringMap_exp.const_of_comp hc
    (fun a b => Subtype.ext (by simp only [h1])) x y

/-- `f` is closed with period 1 and winds `p` times around 0. -/
def IsWind (f : ℝ → ℂ) (p : ℤ) : Prop :=
  ∃ α : ℝ → ℂ, Continuous α ∧ (∀ s, f s = exp (α s)) ∧ ∀ s, α (s + 1) = α s + p * (2 * Real.pi * I)

theorem IsWind.smul {f : ℝ → ℂ} {p : ℤ} (h : IsWind f p) {c : ℝ} (hc : 0 < c) :
    IsWind (fun s => (c : ℂ) * f s) p := by
  obtain ⟨α, h1, h2, h3⟩ := h
  refine ⟨fun s => (Real.log c : ℂ) + α s, by fun_prop, fun s => ?_, fun s => ?_⟩
  · change (c : ℂ) * f s = _
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hc, h2]
  · simp only [h3]; ring

/-! ### Spinor lifts of a periodic map into `ℂ × ℝ` minus 0 -/

def nm (v : ℂ × ℝ) : ℝ := √(normSq v.1 + v.2 ^ 2)

/-- `(a, b)` is a nowhere zero 1-periodic solution of `σ(d) (a, b) = |d| (a, b)`, that is, a lift of
`d / |d|` through the Hopf map. -/
structure IsLift (d : ℝ × ℝ → ℂ × ℝ) (a b : ℝ × ℝ → ℂ) : Prop where
  ca : Continuous a
  cb : Continuous b
  pa : ∀ s x, a (s + 1, x) = a (s, x)
  pb : ∀ s x, b (s + 1, x) = b (s, x)
  ne : ∀ q, a q ≠ 0 ∨ b q ≠ 0
  e1 : ∀ q, ((d q).2 : ℂ) * a q + (d q).1 * b q = nm (d q) * a q
  e2 : ∀ q, conj (d q).1 * a q - (d q).2 * b q = nm (d q) * b q

/-- The degree is `n`: the winding numbers of `a` at the two ends of some lift differ by `n`. -/
def HasDeg (d : ℝ × ℝ → ℂ × ℝ) (m : ℝ) (n : ℤ) : Prop :=
  ∃ a b p, IsLift d a b ∧ IsWind (fun s => a (s, m)) p ∧ IsWind (fun s => a (s, m + 1)) (p + n)

theorem nm_sq (v : ℂ × ℝ) : (nm v : ℂ) * nm v = v.1 * conj v.1 + v.2 * v.2 := by
  have h : nm v * nm v = normSq v.1 + v.2 ^ 2 :=
    Real.mul_self_sqrt (by have := normSq_nonneg v.1; positivity)
  rw [Complex.mul_conj, ← Complex.ofReal_mul, h]
  push_cast; ring

theorem nm_pos {v : ℂ × ℝ} (h : v ≠ 0) : 0 < nm v := by
  apply Real.sqrt_pos.2
  by_cases h1 : v.1 = 0
  · have h2 : v.2 ≠ 0 := fun h2 => h (Prod.ext h1 h2)
    have := normSq_nonneg v.1
    positivity
  · have := normSq_pos.2 h1
    positivity

theorem nm_cont : Continuous nm := by
  unfold nm; fun_prop

theorem nm_vert {c : ℝ} (hc : 0 < c) : nm (0, c) = c := by
  simp [nm, Real.sqrt_sq hc.le]

theorem eig_u {u : ℂ} {z n : ℝ} {a b : ℂ} (h1 : (z : ℂ) * a + u * b = n * a)
    (h2 : conj u * a - z * b = n * b) :
    u * (a * conj a + b * conj b) = 2 * n * (a * conj b) ∧
    (z : ℂ) * (a * conj a + b * conj b) = n * (a * conj a - b * conj b) := by
  have h1' := congrArg conj h1
  have h2' := congrArg conj h2
  simp only [map_add, map_sub, map_mul, conj_conj, conj_ofReal] at h1' h2'
  constructor
  · linear_combination conj b * h1 + a * h2'
  · linear_combination conj a * h1 - b * h2'

theorem spin_ne {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) : a * conj a + b * conj b ≠ 0 := by
  rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add]
  refine Complex.ofReal_ne_zero.2 (ne_of_gt ?_)
  have h1 := normSq_nonneg a
  have h2 := normSq_nonneg b
  rcases h with h | h
  · have := normSq_pos.2 h; linarith
  · have := normSq_pos.2 h; linarith

/-- `v` and `w` do not point in opposite directions. -/
def NA (v w : ℂ × ℝ) : Prop := ¬ ((nm w : ℂ) * v.1 = -(nm v * w.1) ∧ nm w * v.2 = -(nm v * w.2))

theorem IsLift.step {d d' : ℝ × ℝ → ℂ × ℝ} {a b : ℝ × ℝ → ℂ} (h : IsLift d a b)
    (hc : Continuous d') (hp : ∀ s x, d' (s + 1, x) = d' (s, x)) (hn : ∀ q, NA (d q) (d' q)) :
    IsLift d' (fun q => ((nm (d' q) : ℂ) + (d' q).2) * a q + (d' q).1 * b q)
      (fun q => conj (d' q).1 * a q + ((nm (d' q) : ℂ) - (d' q).2) * b q) := by
  have ha := h.ca
  have hb := h.cb
  have hN := nm_cont.comp hc
  have hN' : Continuous fun q => (nm (d' q) : ℂ) := Complex.continuous_ofReal.comp hN
  refine ⟨by fun_prop, by fun_prop, fun s x => ?_, fun s x => ?_, fun q => ?_, fun q => ?_,
    fun q => ?_⟩
  · simp only [hp, h.pa, h.pb]
  · simp only [hp, h.pa, h.pb]
  · by_contra hq
    push Not at hq
    obtain ⟨q1, q2⟩ := hq
    obtain ⟨e1, e2⟩ := eig_u (h.e1 q) (h.e2 q)
    obtain ⟨f1, f2⟩ := eig_u (u := (d' q).1) (z := (d' q).2) (n := -nm (d' q)) (a := a q) (b := b q)
      (by push_cast; linear_combination q1) (by push_cast; linear_combination q2)
    push_cast at f1 f2
    have hs := spin_ne (h.ne q)
    refine hn q ⟨mul_right_cancel₀ hs ?_, ?_⟩
    · linear_combination (nm (d' q) : ℂ) * e1 + (nm (d q) : ℂ) * f1
    · have : ((nm (d' q) * (d q).2 : ℝ) : ℂ) = ((-(nm (d q) * (d' q).2) : ℝ) : ℂ) := by
        push_cast
        refine mul_right_cancel₀ hs ?_
        linear_combination (nm (d' q) : ℂ) * e2 + (nm (d q) : ℂ) * f2
      exact_mod_cast this
  · linear_combination -(a q) * nm_sq (d' q)
  · linear_combination -(b q) * nm_sq (d' q)

/-- The admissible maps: periodic, never 0, vertical and constant at both ends. -/
structure Adm (d : ℝ × ℝ → ℂ × ℝ) (m : ℝ) : Prop where
  c : Continuous d
  p : ∀ s x, d (s + 1, x) = d (s, x)
  n : ∀ q, d q ≠ 0
  l : ∀ s, d (s, m) = (0, m)
  r : ∀ s, d (s, m + 1) = (0, m + 1)

theorem HasDeg.step {d d' : ℝ × ℝ → ℂ × ℝ} {m : ℝ} (hm : 0 < m) {n : ℤ} (h : HasDeg d m n)
    (h' : Adm d' m) (hn : ∀ q, NA (d q) (d' q)) : HasDeg d' m n := by
  obtain ⟨a, b, p, h1, h2, h3⟩ := h
  have hm1 : 0 < m + 1 := by linarith
  refine ⟨_, _, p, h1.step h'.c h'.p hn, ?_, ?_⟩
  · have := h2.smul (c := 2 * m) (by positivity)
    convert this using 2 with s
    simp only [h'.l, nm_vert hm]; push_cast; ring
  · have := h3.smul (c := 2 * (m + 1)) (by positivity)
    convert this using 2 with s
    simp only [h'.r, nm_vert hm1]; push_cast; ring

/-! ### Uniqueness -/

theorem expLift {f : ℝ × ℝ → ℂ} (hf : Continuous f) (h0 : ∀ q, f q ≠ 0) :
    ∃ L : ℝ × ℝ → ℂ, Continuous L ∧ ∀ q, f q = exp (L q) := by
  obtain ⟨F, ⟨-, hF⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨f, hf⟩ (exp_log (h0 0)) (fun x => h0 x)
  exact ⟨F, F.continuous, fun q => (congrFun hF q).symm⟩

theorem period {L : ℝ × ℝ → ℂ} (hL : Continuous L)
    (h : ∀ s x, exp (L (s + 1, x)) = exp (L (s, x))) :
    ∃ k : ℤ, ∀ s x, L (s + 1, x) = L (s, x) + k * (2 * Real.pi * I) := by
  have h1 : ∀ q : ℝ × ℝ, exp (L (q.1 + 1, q.2) - L q) = 1 := fun q => by
    rw [Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (h1 0)
  refine ⟨k, fun s x => ?_⟩
  have h2 := const_of_exp_eq_one (h := fun q : ℝ × ℝ => L (q.1 + 1, q.2) - L q)
    (by fun_prop) h1 (s, x) 0
  simp only at h2
  linear_combination h2 + hk

theorem exists_wind {f : ℝ → ℂ} (hf : Continuous f) (h0 : ∀ s, f s ≠ 0)
    (hp : ∀ s, f (s + 1) = f s) : ∃ p, IsWind f p := by
  obtain ⟨L, h1, h2⟩ := expLift (f := fun q => f q.1) (by fun_prop) (fun q => h0 q.1)
  obtain ⟨k, hk⟩ := period h1 (fun s x => by rw [← h2, ← h2]; exact hp s)
  exact ⟨k, fun s => L (s, 0), by fun_prop, fun s => h2 (s, 0), fun s => hk s 0⟩

theorem wind_add {f f' l : ℝ → ℂ} {p p' k : ℤ} (h : IsWind f p) (h' : IsWind f' p')
    (hl : Continuous l) (hk : ∀ s, l (s + 1) = l s + k * (2 * Real.pi * I))
    (hf : ∀ s, f' s = exp (l s) * f s) : p' = k + p := by
  obtain ⟨α, a1, a2, a3⟩ := h
  obtain ⟨β, b1, b2, b3⟩ := h'
  have h1 : ∀ s, exp (β s - (l s + α s)) = 1 := fun s => by
    rw [Complex.exp_sub, Complex.exp_add, ← a2, ← b2, ← hf, div_self]
    rw [b2]; exact Complex.exp_ne_zero _
  have h2 := const_of_exp_eq_one (h := fun s => β s - (l s + α s)) (by fun_prop) h1 (0 + 1) 0
  simp only [a3, b3, hk] at h2
  have h3 : ((p' : ℂ) - (k + p)) * (2 * Real.pi * I) = 0 := by linear_combination h2
  have h4 := (mul_eq_zero.1 h3).resolve_right Complex.two_pi_I_ne_zero
  have h5 : (p' : ℂ) = ((k + p : ℤ) : ℂ) := by push_cast; linear_combination h4
  exact_mod_cast h5

theorem HasDeg.unique {d : ℝ × ℝ → ℂ × ℝ} {m : ℝ} (hd : ∀ q, d q ≠ 0) {n n' : ℤ}
    (h : HasDeg d m n) (h' : HasDeg d m n') : n = n' := by
  obtain ⟨a, b, p, h1, h2, h3⟩ := h
  obtain ⟨a', b', p', h1', h2', h3'⟩ := h'
  have hs : ∀ q, a q * conj (a q) + b q * conj (b q) ≠ 0 := fun q => spin_ne (h1.ne q)
  have hx : ∀ q, a q * b' q = a' q * b q := fun q => by
    have hN : (nm (d q) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (nm_pos (hd q)).ne'
    have : (2 * (nm (d q) : ℂ)) * (a q * b' q - a' q * b q) = 0 := by
      linear_combination b q * h1'.e1 q - b' q * h1.e1 q + a' q * h1.e2 q - a q * h1'.e2 q
    have := (mul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero hN)
    linear_combination this
  set l : ℝ × ℝ → ℂ := fun q =>
    (a' q * conj (a q) + b' q * conj (b q)) / (a q * conj (a q) + b q * conj (b q)) with hl
  have la : ∀ q, a' q = l q * a q := fun q => by
    rw [hl]; simp only; rw [div_mul_eq_mul_div, eq_div_iff (hs q)]
    linear_combination -(conj (b q)) * hx q
  have lb : ∀ q, b' q = l q * b q := fun q => by
    rw [hl]; simp only; rw [div_mul_eq_mul_div, eq_div_iff (hs q)]
    linear_combination (conj (a q)) * hx q
  have ha := h1.ca
  have hb := h1.cb
  have ha' := h1'.ca
  have hb' := h1'.cb
  have lc : Continuous l := by
    refine Continuous.div (by fun_prop) (by fun_prop) hs
  have l0 : ∀ q, l q ≠ 0 := fun q h0 => by
    rcases h1'.ne q with h | h
    · exact h (by rw [la, h0, zero_mul])
    · exact h (by rw [lb, h0, zero_mul])
  obtain ⟨L, L1, L2⟩ := expLift lc l0
  obtain ⟨k, hk⟩ := period L1 (fun s x => by
    rw [← L2, ← L2, hl]; simp only [h1.pa, h1.pb, h1'.pa, h1'.pb])
  have e1 := wind_add h2 h2' (l := fun s => L (s, m)) (by fun_prop) (fun s => hk s m)
    (fun s => by simp only [la, L2])
  have e2 := wind_add h3 h3' (l := fun s => L (s, m + 1)) (by fun_prop) (fun s => hk s (m + 1))
    (fun s => by simp only [la, L2])
  linarith

/-! ### Homotopies -/

theorem na_of_lt {v w : ℂ × ℝ} (h : ‖w - v‖ < ‖v‖) (h1 : (nm w : ℂ) * v.1 = -(nm v * w.1))
    (h2 : nm w * v.2 = -(nm v * w.2)) : False := by
  have hv : v ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h)
  have h3 : nm v • (w - v) = -((nm w + nm v) • v) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, Prod.fst_sub, Prod.fst_neg, Complex.real_smul]
      push_cast
      linear_combination h1
    · simp only [Prod.smul_snd, Prod.snd_sub, Prod.snd_neg, smul_eq_mul]
      linear_combination h2
  have h4 := congrArg norm h3
  have p1 := nm_pos hv
  have p2 : 0 ≤ nm w := Real.sqrt_nonneg _
  rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg p1.le,
    Real.norm_of_nonneg (by linarith)] at h4
  have h5 := mul_lt_mul_of_pos_left h p1
  have h6 := mul_nonneg p2 (norm_nonneg v)
  linarith

/-- Projection of `x` to the window `[m, m + 1]`. -/
def clamp (m x : ℝ) : ℝ := max m (min x (m + 1))

theorem clamp_mem (m x : ℝ) : m ≤ clamp m x ∧ clamp m x ≤ m + 1 :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem clamp_of_mem {m x : ℝ} (h : m ≤ x) (h' : x ≤ m + 1) : clamp m x = x := by
  rw [clamp, min_eq_left h', max_eq_right h]

theorem clamp_clamp (m x : ℝ) : clamp m (clamp m x) = clamp m x :=
  clamp_of_mem (clamp_mem m x).1 (clamp_mem m x).2

theorem clamp_cont (m : ℝ) : Continuous (clamp m) := by
  unfold clamp; fun_prop

theorem family {F : ℝ → ℝ × ℝ → ℂ × ℝ} (m : ℝ) (hc : Continuous fun p : ℝ × ℝ × ℝ => F p.1 p.2)
    (hp : ∀ r s x, F r (s + 1, x) = F r (s, x)) (hcl : ∀ r s x, F r (s, x) = F r (s, clamp m x))
    (hn : ∀ r ∈ Icc (0 : ℝ) 1, ∀ q, F r q ≠ 0) (Q : ℝ → Prop)
    (hQ : ∀ r ∈ Icc (0 : ℝ) 1, ∀ r' ∈ Icc (0 : ℝ) 1, (∀ q, NA (F r q) (F r' q)) → Q r → Q r')
    (h0 : Q 0) : Q 1 := by
  refine (isPreconnected_Icc.induction₂' (s := Icc (0 : ℝ) 1) (fun r r' => Q r → Q r')
    (fun r hr => ?_) (fun x y z _ _ _ h1 h2 h => h2 (h1 h))
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)) h0
  have K := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := m) (b := m + 1))
  have c2 : Continuous fun z : ℝ × ℝ × ℝ => ‖F r z.2‖ :=
    (hc.comp (continuous_const.prodMk continuous_snd)).norm
  have c1 : Continuous fun z : ℝ × ℝ × ℝ => ‖F z.1 z.2 - F r z.2‖ :=
    (hc.sub (hc.comp (continuous_const.prodMk continuous_snd))).norm
  have ev : ∀ᶠ r' in 𝓝 r, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc m (m + 1), ‖F r' q - F r q‖ < ‖F r q‖ :=
    K.eventually_forall_of_forall_eventually (fun y _ => (isOpen_lt c1 c2).mem_nhds (by
      simpa using hn r hr y))
  filter_upwards [mem_nhdsWithin_of_mem_nhds ev, self_mem_nhdsWithin] with r' h hr'
  have all : ∀ q, ‖F r' q - F r q‖ < ‖F r q‖ := by
    rintro ⟨s, x⟩
    have red : ∀ t, F t (s, x) = F t (Int.fract s, clamp m x) := fun t => by
      have hper : Function.Periodic (fun s => F t (s, clamp m x)) 1 := fun s => hp t s _
      have := (hper.int_mul ⌊s⌋) (Int.fract s)
      simp only [mul_one, Int.fract_add_floor] at this
      rw [hcl, this]
    rw [red, red]
    exact h _ ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, clamp_mem m x⟩
  exact ⟨hQ r hr r' hr' (fun q hq => na_of_lt (all q) hq.1 hq.2),
    hQ r' hr' r hr (fun q hq => na_of_lt (all q)
      (by linear_combination hq.1) (by linear_combination hq.2))⟩

/-! ### The invariant of a curve -/

/-- The difference map of `g`, with `x` projected to the window `[m, m + 1]`. -/
def dif (m : ℝ) (g : ℝ → ℂ × ℝ) (q : ℝ × ℝ) : ℂ × ℝ := g (q.1 + clamp m q.2) - g q.1

/-- `n` is the degree of the difference map of `g` on the window `[m, m + 1]`. -/
def IsW (m : ℕ) (g : ℝ → ℂ × ℝ) (n : ℤ) : Prop := HasDeg (dif m g) m n

open Classical in
/-- The invariant `w_m(g)`. -/
def w (m : ℕ) (g : ℝ → ℂ × ℝ) : ℤ := if h : ∃ n, IsW m g n then h.choose else 0

/-- Continuous, `g (s + 1) = g s + (0, 1)`, and no double point `g (s + x) = g s` in the window. -/
structure Good (m : ℕ) (g : ℝ → ℂ × ℝ) : Prop where
  c : Continuous g
  p : ∀ s, g (s + 1) = g s + (0, 1)
  n : ∀ s x, (m : ℝ) ≤ x → x ≤ m + 1 → g (s + x) ≠ g s

theorem add_nat {g : ℝ → ℂ × ℝ} (hp : ∀ s, g (s + 1) = g s + (0, 1)) (s : ℝ) (m : ℕ) :
    g (s + m) = g s + (0, (m : ℝ)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, hp, ih, add_assoc]
    simp

theorem Good.adm {m : ℕ} {g : ℝ → ℂ × ℝ} (h : Good m g) : Adm (dif m g) m := by
  have hc := h.c
  have hcl := clamp_cont m
  refine ⟨by unfold dif; fun_prop, fun s x => ?_, fun q => ?_, fun s => ?_, fun s => ?_⟩
  · simp only [dif]
    rw [show s + 1 + clamp m x = s + clamp m x + 1 by ring, h.p, h.p]; abel
  · exact sub_ne_zero.2 (h.n _ _ (clamp_mem _ _).1 (clamp_mem _ _).2)
  · simp only [dif]
    rw [clamp_of_mem le_rfl (by linarith), add_nat h.p]; abel
  · simp only [dif]
    rw [clamp_of_mem (by linarith) le_rfl, ← add_assoc, h.p, add_nat h.p]
    refine Prod.ext ?_ ?_
    · simp
    · simp; ring

theorem IsLift.end_ne {d : ℝ × ℝ → ℂ × ℝ} {a b : ℝ × ℝ → ℂ} (h : IsLift d a b) {q : ℝ × ℝ} {c : ℝ}
    (hc : 0 < c) (hq : d q = (0, c)) : a q ≠ 0 := by
  have h2 := h.e2 q
  rw [hq, nm_vert hc] at h2
  simp only [map_zero, zero_mul, zero_sub] at h2
  have h3 : (2 * (c : ℂ)) * b q = 0 := by linear_combination -h2
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have h4 := (mul_eq_zero.1 h3).resolve_left (mul_ne_zero two_ne_zero hc')
  exact (h.ne q).resolve_right (fun h => h h4)

theorem isLift_vert {d : ℝ × ℝ → ℂ × ℝ} {c : ℝ × ℝ → ℝ} (hc : ∀ q, 0 < c q)
    (hd : ∀ q, d q = (0, c q)) : IsLift d (fun _ => 1) (fun _ => 0) := by
  refine ⟨by fun_prop, by fun_prop, fun _ _ => rfl, fun _ _ => rfl, fun _ => .inl one_ne_zero,
    fun q => ?_, fun q => ?_⟩
  · simp [hd, nm_vert (hc q)]
  · simp [hd]

/-- (I1) The degree exists and is unique. -/
theorem existsUnique_isW {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℂ × ℝ} (h : Good m g) :
    ∃! n, IsW m g n := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hA := h.adm
  have hc := h.c
  have hcl := clamp_cont m
  let F : ℝ → ℝ × ℝ → ℂ × ℝ := fun t q => g (q.1 + (m + t * (clamp m q.2 - m))) - g q.1
  have F1 : F 1 = dif m g := by
    funext q; simp only [F, dif]; congr 2; ring
  have F0 : ∀ q, F 0 q = (0, (m : ℝ)) := fun q => by
    simp only [F, zero_mul, add_zero]; rw [add_nat h.p]; abel
  have key := family (F := F) m (by fun_prop)
    (fun r s x => by
      simp only [F]
      rw [show s + 1 + (m + r * (clamp m x - m)) = s + (m + r * (clamp m x - m)) + 1 by ring,
        h.p, h.p]; abel)
    (fun r s x => by simp only [F, clamp_clamp])
    (fun r hr q => sub_ne_zero.2 (h.n _ _
      (by nlinarith [hr.1, (clamp_mem m q.2).1])
      (by nlinarith [hr.1, hr.2, (clamp_mem m q.2).1, (clamp_mem m q.2).2])))
    (fun r => ∃ a b, IsLift (F r) a b)
    (fun r _ r' _ hna ⟨a, b, hab⟩ => ⟨_, _, hab.step (by fun_prop)
      (fun s x => by
        simp only [F]
        rw [show s + 1 + (m + r' * (clamp m x - m)) = s + (m + r' * (clamp m x - m)) + 1 by ring,
          h.p, h.p]; abel) hna⟩)
    ⟨_, _, isLift_vert (fun _ => hm0) F0⟩
  rw [F1] at key
  obtain ⟨a, b, hab⟩ := key
  have ha := hab.ca
  obtain ⟨p, hp⟩ := exists_wind (f := fun s => a (s, m)) (by fun_prop)
    (fun s => hab.end_ne hm0 (hA.l s)) (fun s => hab.pa s _)
  obtain ⟨p', hp'⟩ := exists_wind (f := fun s => a (s, m + 1)) (by fun_prop)
    (fun s => hab.end_ne (by linarith) (hA.r s)) (fun s => hab.pa s _)
  have hw : IsW m g (p' - p) := ⟨a, b, p, hab, hp, by rwa [add_sub_cancel]⟩
  exact ⟨_, hw, fun n hn => HasDeg.unique hA.n hn hw⟩

theorem isW_w {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℂ × ℝ} (h : Good m g) : IsW m g (w m g) := by
  have h1 := (existsUnique_isW hm h).exists
  rw [w, dif_pos h1]
  exact h1.choose_spec

theorem w_eq {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℂ × ℝ} (h : Good m g) {n : ℤ} (hn : IsW m g n) :
    w m g = n :=
  (existsUnique_isW hm h).unique (isW_w hm h) hn

/-- (I1) Homotopy invariance. -/
theorem w_homotopy {m : ℕ} (hm : 1 ≤ m) {G : ℝ → ℝ → ℂ × ℝ}
    (hc : Continuous fun p : ℝ × ℝ => G p.1 p.2) (hp : ∀ r s, G r (s + 1) = G r s + (0, 1))
    (hn : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s x, (m : ℝ) ≤ x → x ≤ m + 1 → G r (s + x) ≠ G r s) :
    w m (G 0) = w m (G 1) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hcl := clamp_cont m
  have good : ∀ r ∈ Icc (0 : ℝ) 1, Good m (G r) := fun r hr =>
    ⟨hc.comp (continuous_const.prodMk continuous_id), hp r, hn r hr⟩
  have g0 := good 0 (left_mem_Icc.2 zero_le_one)
  have g1 := good 1 (right_mem_Icc.2 zero_le_one)
  refine (w_eq hm g1 ?_).symm
  exact family (F := fun r => dif m (G r)) m
    ((hc.comp (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1 + clamp m p.2.2)) (by fun_prop)).sub
      (hc.comp (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) (by fun_prop)))
    (fun r s x => by
      simp only [dif]
      rw [show s + 1 + clamp m x = s + clamp m x + 1 by ring, hp, hp]; abel)
    (fun r s x => by simp only [dif, clamp_clamp])
    (fun r hr => (good r hr).adm.n)
    (fun r => IsW m (G r) (w m (G 0)))
    (fun r _ r' hr' hna h => HasDeg.step hm0 h (good r' hr').adm hna)
    (isW_w hm g0)

/-! ### The straight line -/

def line (s : ℝ) : ℂ × ℝ := (0, s)

/-- (I2) -/
theorem line_good {m : ℕ} (hm : 1 ≤ m) : Good m line := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨by unfold line; fun_prop, fun s => by simp [line], fun s x h _ h2 => ?_⟩
  have := congrArg Prod.snd h2
  simp only [line] at this
  linarith

/-! ### The curves `core D` -/

def core (D : ℝ) (s : ℝ) : ℂ × ℝ :=
  ((Real.sin (2 * Real.pi * s) : ℂ) + (Real.sin (4 * Real.pi * s) : ℂ) * I,
    s + D * Real.cos (2 * Real.pi * s))

/-- Position in the window, measured from its middle, times `π`. -/
def ep (m : ℕ) (x : ℝ) : ℝ := Real.pi * (clamp m x - m - 1 / 2)

def ph (m : ℕ) (q : ℝ × ℝ) : ℝ := 2 * Real.pi * q.1 + ep m q.2

theorem ep_cont (m : ℕ) : Continuous (ep m) := by
  have := clamp_cont m
  unfold ep; fun_prop

theorem ph_cont (m : ℕ) : Continuous (ph m) := by
  have := ep_cont m
  unfold ph; fun_prop

theorem dif_core (D : ℝ) (m : ℕ) (q : ℝ × ℝ) : dif m (core D) q =
    (((-2 * Real.sin (ph m q) * Real.cos (ep m q.2) : ℝ) : ℂ) +
      ((4 * Real.sin (ep m q.2) * Real.cos (ep m q.2) * (2 * Real.cos (ph m q) ^ 2 - 1) : ℝ) : ℂ) * I,
      clamp m q.2 - 2 * D * Real.cos (ph m q) * Real.cos (ep m q.2)) := by
  obtain ⟨s, x⟩ := q
  set e := ep m x with he
  set f := ph m (s, x) with hf
  have hx : Real.pi * clamp m x = e + Real.pi * m + Real.pi / 2 := by rw [he, ep]; ring
  have hs : 2 * Real.pi * s = f - e := by rw [hf, ph]; ring
  have a1 : 2 * Real.pi * (s + clamp m x) = (f + e + Real.pi) + m * (2 * Real.pi) := by
    linear_combination hs + 2 * hx
  have a2 : 4 * Real.pi * (s + clamp m x) = 2 * (f + e) + (2 * m + 1 : ℕ) * (2 * Real.pi) := by
    push_cast; linear_combination 2 * hs + 4 * hx
  have a3 : 4 * Real.pi * s = 2 * (f - e) := by linear_combination 2 * hs
  have b1 : Real.sin (2 * Real.pi * (s + clamp m x)) - Real.sin (2 * Real.pi * s) =
      -2 * Real.sin f * Real.cos e := by
    rw [a1, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, hs, Real.sin_add, Real.sin_sub]; ring
  have b2 : Real.sin (4 * Real.pi * (s + clamp m x)) - Real.sin (4 * Real.pi * s) =
      4 * Real.sin e * Real.cos e * (2 * Real.cos f ^ 2 - 1) := by
    rw [a2, Real.sin_add_nat_mul_two_pi, a3, Real.sin_two_mul, Real.sin_two_mul, Real.sin_add,
      Real.sin_sub, Real.cos_add, Real.cos_sub]
    linear_combination (-4 * Real.sin e * Real.cos e) * Real.sin_sq_add_cos_sq f
  have b3 : Real.cos (2 * Real.pi * (s + clamp m x)) - Real.cos (2 * Real.pi * s) =
      -2 * Real.cos f * Real.cos e := by
    rw [a1, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, hs, Real.cos_add, Real.cos_sub]; ring
  refine Prod.ext ?_ ?_
  · simp only [dif, core, Prod.fst_sub]
    rw [← b1, ← b2]; push_cast; ring
  · simp only [dif, core, Prod.snd_sub]
    linear_combination D * b3

theorem ep_mem (m : ℕ) (x : ℝ) : -(Real.pi / 2) ≤ ep m x ∧ ep m x ≤ Real.pi / 2 := by
  have h := clamp_mem m x
  have := Real.pi_pos
  constructor <;> unfold ep <;> nlinarith [h.1, h.2]

theorem ep_zero {m : ℕ} {x : ℝ} (h : Real.sin (ep m x) = 0) : clamp m x = m + 1 / 2 := by
  have h1 := ep_mem m x
  have hp := Real.pi_pos
  have h2 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h
  have := (mul_eq_zero.1 h2).resolve_left hp.ne'
  linarith

/-- The model lift. -/
def ma (m : ℕ) (q : ℝ × ℝ) : ℂ :=
  ((-Real.sin (ph m q) : ℝ) : ℂ) + ((Real.sin (ep m q.2) + 1 - Real.cos (ph m q) : ℝ) : ℂ) * I

def mb (m : ℕ) (q : ℝ × ℝ) : ℂ := ((Real.cos (ep m q.2) : ℝ) : ℂ)

def hopf (a b : ℂ) : ℂ × ℝ := (2 * (a * conj b), normSq a - normSq b)

theorem nm_hopf (a b : ℂ) : nm (hopf a b) = normSq a + normSq b := by
  have h1 := normSq_nonneg a
  have h2 := normSq_nonneg b
  have h3 : normSq (2 : ℂ) = 4 := by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by simp, normSq_ofReal]; norm_num
  rw [nm, hopf, normSq_mul, normSq_mul, normSq_conj, h3,
    show 4 * (normSq a * normSq b) + (normSq a - normSq b) ^ 2 = (normSq a + normSq b) ^ 2 by ring,
    Real.sqrt_sq (by linarith)]

theorem ph_succ (m : ℕ) (s x : ℝ) : ph m (s + 1, x) = ph m (s, x) + 2 * Real.pi := by
  simp only [ph]; ring

theorem model_lift (m : ℕ) : IsLift (fun q => hopf (ma m q) (mb m q)) (ma m) (mb m) := by
  have h1 := ep_cont m
  have h2 := ph_cont m
  refine ⟨by unfold ma; fun_prop, by unfold mb; fun_prop, fun s x => ?_, fun s x => rfl,
    fun q => ?_, fun q => ?_, fun q => ?_⟩
  · simp only [ma, ph_succ, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · by_contra h
    push Not at h
    have e1 := congrArg Complex.re h.1
    have e2 := congrArg Complex.im h.1
    have e3 : Real.cos (ep m q.2) = 0 := Complex.ofReal_eq_zero.1 h.2
    rw [ma] at e1 e2
    simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, add_im, mul_im, zero_re,
      zero_im] at e1 e2
    have k1 := Real.sin_sq_add_cos_sq (ph m q)
    have k2 := Real.sin_sq_add_cos_sq (ep m q.2)
    have e1' : Real.sin (ph m q) = 0 := by linarith
    rw [e1'] at k1
    rw [e3] at k2
    have e4 : Real.cos (ph m q) = Real.sin (ep m q.2) + 1 := by linarith
    rw [e4] at k1
    have e5 : Real.sin (ep m q.2) = -1 / 2 := by linarith
    rw [e5] at k2
    norm_num at k2
  · rw [nm_hopf]
    simp only [hopf]
    push_cast [normSq_eq_conj_mul_self]
    ring
  · rw [nm_hopf]
    simp only [hopf, map_mul, conj_conj, map_ofNat]
    push_cast [normSq_eq_conj_mul_self]
    ring

theorem model_deg (m : ℕ) : HasDeg (fun q => hopf (ma m q) (mb m q)) m 1 := by
  refine ⟨_, _, -1, model_lift m, ⟨fun s => -(2 * Real.pi * s) * I, by fun_prop, fun s => ?_,
    fun s => ?_⟩, ⟨fun s => Real.pi / 2 * I + log (((2 + Real.sin (2 * Real.pi * s) : ℝ) : ℂ) +
      ((Real.cos (2 * Real.pi * s) : ℝ) : ℂ) * I), ?_, fun s => ?_, fun s => ?_⟩⟩
  · have e1 : ep m m = -(Real.pi / 2) := by
      rw [ep, clamp_of_mem le_rfl (by linarith)]; ring
    have e2 : ph m (s, m) = 2 * Real.pi * s - Real.pi / 2 := by rw [ph]; simp only [e1]; ring
    beta_reduce
    rw [show -(2 * (Real.pi : ℂ) * s) * I = ((-(2 * Real.pi * s) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [ma, e1, e2, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two, Real.sin_neg,
      Real.cos_neg, Real.sin_pi_div_two]
    push_cast; ring
  · push_cast; ring
  · refine Continuous.add (by fun_prop) (Continuous.clog (by fun_prop) fun s => .inl ?_)
    have := Real.neg_one_le_sin (2 * Real.pi * s)
    simp only [add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im]
    linarith
  · have e1 : ep m (m + 1) = Real.pi / 2 := by
      rw [ep, clamp_of_mem (by linarith) le_rfl]; ring
    have e2 : ph m (s, m + 1) = 2 * Real.pi * s + Real.pi / 2 := by rw [ph]; simp only [e1]
    rw [Complex.exp_add, Complex.exp_log, Complex.exp_pi_div_two_mul_I]
    · simp only [ma, e1, e2, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, Real.sin_pi_div_two]
      push_cast
      linear_combination -(Complex.cos (2 * Real.pi * s)) * I_mul_I
    · intro h0
      have := congrArg Complex.re h0
      have h1 := Real.neg_one_le_sin (2 * Real.pi * s)
      simp only [add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, zero_re] at this
      linarith
  · beta_reduce
    rw [show 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi by ring, Real.sin_add_two_pi,
      Real.cos_add_two_pi]
    simp

theorem model_na {D : ℝ} {m : ℕ} (hm : 1 ≤ m) (hD : (m : ℝ) + 1 / 2 < 2 * D)
    (hgood : Good m (core D)) (q : ℝ × ℝ) :
    NA (hopf (ma m q) (mb m q)) (dif m (core D) q) := by
  rintro ⟨h1, h2⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hN := nm_pos (hgood.adm.n q)
  have hN' : 0 < nm (hopf (ma m q) (mb m q)) := nm_pos (fun h => by
    have h3 := nm_hopf (ma m q) (mb m q)
    rw [h] at h3
    have h4 : nm (0 : ℂ × ℝ) = 0 := by simp [nm]
    have := normSq_nonneg (ma m q)
    have := normSq_nonneg (mb m q)
    rcases (model_lift m).ne q with h | h
    · have := normSq_pos.2 h; linarith
    · have := normSq_pos.2 h; linarith)
  generalize nm (dif m (core D) q) = N at *
  generalize nm (hopf (ma m q) (mb m q)) = N' at *
  have hz := ep_zero (m := m) (x := q.2)
  have hx := (clamp_mem m q.2).1
  have hc : 0 ≤ Real.cos (ep m q.2) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (ep_mem m q.2).1 (ep_mem m q.2).2
  have k1 := Real.sin_sq_add_cos_sq (ph m q)
  have k2 := Real.sin_sq_add_cos_sq (ep m q.2)
  have r1 := congrArg Complex.re h1
  have r2 := congrArg Complex.im h1
  rw [dif_core] at h2 r1 r2
  simp only [hopf, ma, mb, normSq_add_mul_I, normSq_ofReal, conj_ofReal] at h2 r1 r2
  generalize Real.sin (ph m q) = S at *
  generalize Real.cos (ph m q) = C at *
  generalize Real.sin (ep m q.2) = σ at *
  generalize Real.cos (ep m q.2) = c at *
  generalize clamp m q.2 = x at *
  simp only [add_re, mul_re, neg_re, ofReal_re, ofReal_im, I_re, I_im, add_im, mul_im, neg_im,
    re_ofNat, im_ofNat] at r1 r2
  have r1' : S * c * (N + N') = 0 := by linear_combination (-1 / 2) * r1
  have hNN : N + N' ≠ 0 := by positivity
  have hx0 : 0 < x := by linarith
  have hDp : 0 < D := by linarith
  rcases mul_eq_zero.1 ((mul_eq_zero.1 r1').resolve_right hNN) with hS | hc0
  · subst hS
    have hC : (C - 1) * (C + 1) = 0 := by linear_combination k1
    rcases mul_eq_zero.1 hC with hC | hC
    · obtain rfl : C = 1 := by linarith
      have r3 : σ * c * (2 * N + 4 * N') = 0 := by linear_combination r2
      rcases mul_eq_zero.1 ((mul_eq_zero.1 r3).resolve_right (by positivity)) with hσ | hc0
      · have hx1 := hz hσ
        subst hσ
        have hc1 : c = 1 := by nlinarith
        subst hc1
        nlinarith [mul_pos hN' (show 0 < 2 * D - x by linarith)]
      · subst hc0
        nlinarith [mul_pos hN' hx0, mul_nonneg hN.le (sq_nonneg σ)]
    · obtain rfl : C = -1 := by linarith
      have hσ : -1 ≤ σ := by nlinarith
      have h5 : 0 ≤ (σ + 2) ^ 2 - c ^ 2 := by nlinarith
      nlinarith [mul_pos hN' hx0, mul_nonneg hN.le h5, mul_nonneg hN'.le (mul_nonneg hDp.le hc)]
  · subst hc0
    nlinarith [mul_pos hN' hx0, mul_nonneg hN.le (sq_nonneg S),
      mul_nonneg hN.le (sq_nonneg (σ + 1 - C))]

/-- `core D` has no double points in any window when `2 D` is not a half-integer. -/
theorem core_good {D : ℝ} (hDn : 0 ≤ D) {m : ℕ} (hm : 1 ≤ m) (hD : ∀ k : ℕ, (k : ℝ) + 1 / 2 ≠ 2 * D) :
    Good m (core D) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨by unfold core; fun_prop, fun s => ?_, fun s x hx hx' h => ?_⟩
  · refine Prod.ext ?_ ?_
    · simp only [core, Prod.fst_add, add_zero]
      rw [show 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi by ring,
        show 4 * Real.pi * (s + 1) = 4 * Real.pi * s + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_two_pi, Real.sin_add_nat_mul_two_pi]
    · simp only [core, Prod.snd_add]
      rw [show 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi by ring, Real.cos_add_two_pi]
      ring
  · have h0 : dif m (core D) (s, x) = 0 := by
      simp only [dif, clamp_of_mem hx hx']; exact sub_eq_zero.2 h
    rw [dif_core] at h0
    have r1 := congrArg (fun v : ℂ × ℝ => v.1.re) h0
    have r2 := congrArg (fun v : ℂ × ℝ => v.1.im) h0
    have r3 := congrArg Prod.snd h0
    have hz := ep_zero (m := m) (x := x)
    have hc : 0 ≤ Real.cos (ep m x) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (ep_mem m x).1 (ep_mem m x).2
    have k1 := Real.sin_sq_add_cos_sq (ph m (s, x))
    have k2 := Real.sin_sq_add_cos_sq (ep m x)
    simp only [clamp_of_mem hx hx'] at r1 r2 r3 hz
    generalize Real.sin (ph m (s, x)) = S at *
    generalize Real.cos (ph m (s, x)) = C at *
    generalize Real.sin (ep m x) = σ at *
    generalize Real.cos (ep m x) = c at *
    simp only [add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, Prod.fst_zero, zero_re, add_im,
      mul_im, zero_im, Prod.snd_zero] at r1 r2 r3
    have hc0 : c ≠ 0 := by rintro rfl; linarith
    have hS : S = 0 := by
      have : S * c = 0 := by linear_combination (-1 / 2) * r1
      exact (mul_eq_zero.1 this).resolve_right hc0
    subst hS
    have hC2 : C ^ 2 = 1 := by linear_combination k1
    have hσ : σ = 0 := by
      have : σ * c = 0 := by linear_combination (1 / 4) * r2 - 2 * σ * c * hC2
      exact (mul_eq_zero.1 this).resolve_right hc0
    have hx1 := hz hσ
    subst hσ
    have hc1 : c = 1 := by nlinarith
    subst hc1
    have hC : (C - 1) * (C + 1) = 0 := by linear_combination hC2
    rcases mul_eq_zero.1 hC with hC | hC
    · obtain rfl : C = 1 := by linarith
      exact hD m (by linarith)
    · obtain rfl : C = -1 := by linarith
      linarith

/-- (I3) -/
theorem w_core {D m : ℕ} (hm : 1 ≤ m) (hD : m + 1 ≤ 2 * D) : w m (core D) = 1 := by
  have hD' : (m : ℝ) + 1 ≤ 2 * D := by exact_mod_cast hD
  have hg : Good m (core D) := core_good (Nat.cast_nonneg D) hm (fun k h => by
    have h1 : (2 * k + 1 : ℝ) = 4 * D := by linarith
    have h2 : 2 * k + 1 = 4 * D := by exact_mod_cast h1
    omega)
  exact w_eq hm hg (HasDeg.step (by exact_mod_cast hm) (model_deg m) hg.adm
    (model_na hm (by linarith) hg))

end

end OMA.H11
end

namespace OMA.H13

open Set Topology Metric OMA.H6
open scoped Manifold ContinuousMap

universe u v

section CW

variable (X : Type) [TopologicalSpace X] [CWComplex (univ : Set X)]

abbrev UCell (n : ℕ) : Type v := ULift.{v} (RelCWComplex.cell (univ : Set X) n)

noncomputable def uMap (n : ℕ) (i : UCell.{v} X n) : PartialEquiv (Fin n → ℝ) (ULift.{v} X) :=
  (RelCWComplex.map (C := (univ : Set X)) n i.down).transEquiv Equiv.ulift.symm

theorem u_img (n : ℕ) (i : UCell.{v} X n) (A : Set (Fin n → ℝ)) :
    uMap X n i '' A = ULift.down ⁻¹' (RelCWComplex.map (C := (univ : Set X)) n i.down '' A) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, ULift.ext _ _ h⟩

theorem u_disj : (univ : Set (Σ n, UCell.{v} X n)).PairwiseDisjoint
    (fun ni => uMap X ni.1 ni.2 '' ball 0 1) := by
  rintro ⟨n, ⟨i⟩⟩ - ⟨m, ⟨j⟩⟩ - hne
  have h := RelCWComplex.pairwiseDisjoint' (C := (univ : Set X)) (mem_univ ⟨n, i⟩) (mem_univ ⟨m, j⟩)
    (fun h => hne (by cases h; rfl))
  simp only [Function.onFun, u_img] at h ⊢
  exact h.preimage _

theorem u_mapsTo (n : ℕ) (i : UCell.{v} X n) :
    MapsTo (uMap X n i) (sphere 0 1) (⋃ (m < n) (j : UCell.{v} X m), uMap X m j '' closedBall 0 1) := by
  obtain ⟨I, hI⟩ := CWComplex.mapsTo (C := (univ : Set X)) n i.down
  intro x hx
  have h := hI hx
  simp only [mem_iUnion] at h ⊢
  obtain ⟨m, hm, j, -, hj⟩ := h
  refine ⟨m, hm, ⟨j⟩, ?_⟩
  rw [u_img]
  exact hj

theorem u_union : ⋃ (n : ℕ) (j : UCell.{v} X n), uMap X n j '' closedBall 0 1 = univ := by
  refine eq_univ_of_forall fun z => ?_
  have h : z.down ∈ ⋃ (n : ℕ) (j : RelCWComplex.cell (univ : Set X) n), RelCWComplex.closedCell n j :=
    (CWComplex.union (C := (univ : Set X))).symm ▸ mem_univ z.down
  simp only [mem_iUnion] at h ⊢
  obtain ⟨n, j, hj⟩ := h
  refine ⟨n, ⟨j⟩, ?_⟩
  rw [u_img]
  exact hj

variable [CWComplex.Finite (univ : Set X)]

theorem u_eventually : ∀ᶠ n in Filter.atTop, IsEmpty (UCell.{v} X n) :=
  (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set X))).mono
    fun _ h => ⟨fun i => h.false i.down⟩

theorem u_finite (n : ℕ) : _root_.Finite (UCell.{v} X n) :=
  have : _root_.Finite (RelCWComplex.cell (univ : Set X) n) :=
    RelCWComplex.FiniteType.finite_cell (C := (univ : Set X)) n
  _root_.Finite.of_equiv _ Equiv.ulift.{v}.symm

theorem exists_uliftCW : ∃ _ : CWComplex (univ : Set (ULift.{v} X)),
    CWComplex.Finite (univ : Set (ULift.{v} X)) :=
  ⟨CWComplex.mkFinite univ (UCell.{v} X) (uMap X) (u_eventually X) (u_finite X)
      (fun n i => RelCWComplex.source_eq n i.down)
      (fun n i => Homeomorph.ulift.symm.continuous.comp_continuousOn (RelCWComplex.continuousOn n i.down))
      (fun n i => (RelCWComplex.continuousOn_symm n i.down).comp continuous_uliftDown.continuousOn
        fun _ hx => hx)
      (u_disj X) (u_mapsTo X) (u_union X),
    CWComplex.finite_mkFinite univ (UCell.{v} X) (uMap X) (u_eventually X) (u_finite X)
      (fun n i => RelCWComplex.source_eq n i.down)
      (fun n i => Homeomorph.ulift.symm.continuous.comp_continuousOn (RelCWComplex.continuousOn n i.down))
      (fun n i => (RelCWComplex.continuousOn_symm n i.down).comp continuous_uliftDown.continuousOn
        fun _ hx => hx)
      (u_disj X) (u_mapsTo X) (u_union X)⟩

end CW

theorem contractible_up {M : Type} [TopologicalSpace M] {A : Set (ULift.{u} M)}
    (h : ContractibleSpace A) : ContractibleSpace ↥((ULift.up : M → ULift.{u} M) ⁻¹' A) :=
  (Homeomorph.subtype (p := fun x : M => (ULift.up x : ULift.{u} M) ∈ A) (q := fun y => y ∈ A)
    Homeomorph.ulift.symm fun _ => Iff.rfl).contractibleSpace

/-- The statement in any universes gives the statement in the lowest ones. -/
theorem statement_down (H : Statement.{u, v}) : Statement.{0, 0} := by
  intro d M _ _ _ _ _ _ X _ _ _ _ ⟨e⟩
  have hi : ∀ _ : Unit, IsOpenEmbedding (ULift.up : M → ULift.{u} M) :=
    fun _ => Homeomorph.ulift.symm.isOpenEmbedding
  have hU : (⋃ _ : Unit, range (ULift.up : M → ULift.{u} M)) = univ :=
    eq_univ_of_forall fun z => mem_iUnion.2 ⟨(), z.down, rfl⟩
  letI := gluedCharts (E := EuclideanSpace ℝ (Fin d)) (S := fun _ : Unit => M) hi hU
  haveI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ⊤ (ULift.{u} M) :=
    glued_isManifold (E := EuclideanSpace ℝ (Fin d)) (S := fun _ : Unit => M) hi hU
      fun _ _ => ⟨id, fun _ _ => rfl, contMDiffOn_id⟩
  haveI : T2Space (ULift.{u} M) := (Homeomorph.ulift.{u} (X := M)).symm.t2Space
  haveI : SecondCountableTopology (ULift.{u} M) :=
    (Homeomorph.ulift.{u} (X := M)).secondCountableTopology
  haveI : ConnectedSpace (ULift.{u} M) :=
    (Homeomorph.ulift.{u} (X := M)).symm.surjective.connectedSpace Homeomorph.ulift.symm.continuous
  haveI : T2Space (ULift.{v} X) := (Homeomorph.ulift.{v} (X := X)).symm.t2Space
  obtain ⟨i1, i2⟩ := exists_uliftCW.{v} X
  obtain ⟨n, U, h1, h2, h3⟩ := H d (ULift.{u} M) (ULift.{v} X)
    ⟨(Homeomorph.ulift.toHomotopyEquiv.trans e).trans Homeomorph.ulift.symm.toHomotopyEquiv⟩
  refine ⟨n, fun i => ULift.up ⁻¹' U i, fun i => ⟨(h1 i).1.preimage continuous_uliftUp,
    contractible_up (h1 i).2⟩, ?_, fun s hs hne => ?_⟩
  · rw [← preimage_iUnion, h2, preimage_univ]
  · have hq : (⋂ i ∈ s, (ULift.up : M → ULift.{u} M) ⁻¹' U i) = ULift.up ⁻¹' ⋂ i ∈ s, U i := by
      simp only [preimage_iInter]
    rw [hq] at hne ⊢
    exact contractible_up (h3 s hs (hne.image ULift.up |>.mono (image_preimage_subset _ _)))

end OMA.H13


namespace OMA.Tube
open Set Topology OMA.H5 OMA.H6 OMA.H10 OMA.H11
noncomputable section

abbrev Space := ℂ × ℝ

/-- Data at a single stage. The width B is independent of the stage. -/
structure Stage (B W : ℝ) (g : ℝ → Space) where
  Y : Type
  [top : TopologicalSpace Y]
  [t2 : T2Space Y]
  j : Space → Y
  emb : IsOpenEmbedding j
  f : Y → ℝ
  cf : Continuous f
  period : ∀ x, f (j (x + (0, 1))) = f (j x) + 1
  fill : ∀ (a : Y) (γ : Path a a), (∀ r, |f (γ r)| < 1) →
    HomIn {y | |f y| < B} γ (Path.refl a)
  fillWide : ∀ (a : Y) (γ : Path a a), (∀ r, |f (γ r)| < B+1) →
    HomIn {y | |f y| < W} γ (Path.refl a)
  expand : ∀ K : Set Y, IsCompact K → ∃ h : Space → Y, IsOpenEmbedding h ∧ K ⊆ range h
  bound : ∀ s, |f (j (g s)) - s| ≤ B
  inside : ∀ s, ‖(g s).1‖ < 5
  cg : Continuous g
  pg : ∀ s, g (s + 1) = g s + (0, 1)

def UniformBound : Prop :=
  ∀ B W : ℝ, 1 ≤ B → B+1 ≤ W → ∃ N : ℕ, ∀ m ≥ N, ∀ g, Stage B W g → w m g = 0

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev V := EuclideanSpace ℝ (Fin 2)
abbrev Coord := E ≃L[ℝ] V × ℝ

def cv : H8.P ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => ((x.1 : ℂ) + x.2.1 * Complex.I, x.2.2)
      invFun := fun x => (x.1.re, x.1.im, x.2)
      map_add' := fun x y => by ext <;> simp <;> ring
      map_smul' := fun r x => by ext <;> simp <;> ring
      left_inv := fun x => by ext <;> simp
      right_inv := fun x => by ext <;> simp }

def co (L : Coord) : E ≃L[ℝ] Space := (L.trans H8.toP).trans cv

lemma co_deck (L : Coord) : co L (deck L) = (0, 1) := by
  change cv (H8.toP (L (L.symm (0, 1)))) = _
  rw [L.apply_symm_apply]
  change ((↑((0 : V) 0) : ℂ) + ↑((0 : V) 1) * Complex.I, (1 : ℝ)) = _
  simp

lemma co_symm_deck (L : Coord) (x : Space) :
    (co L).symm (x + (0, 1)) = (co L).symm x + deck L := by
  rw [map_add, ← co_deck L, ContinuousLinearEquiv.symm_apply_apply]

lemma co_symm_line (L : Coord) (s : ℝ) : (co L).symm (line s) = L.symm (0, s) := by
  apply (co L).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change line s = cv (H8.toP (L (L.symm (0, s))))
  rw [L.apply_symm_apply]
  change ((0 : ℂ), s) = ((↑((0 : V) 0) : ℂ) + ↑((0 : V) 1) * Complex.I, s)
  simp

def D (k : ℕ) : ℕ := 8 ^ (k+1)

lemma D_pos (k : ℕ) : 1 ≤ D k := Nat.one_le_pow _ _ (by decide)

def Step (k : ℕ) (F : Space → Space) : Prop :=
  Continuous F ∧ Function.Injective F ∧ (∀ x, F (x + (0, 1)) = F x + (0, 1)) ∧
    (∀ s, F (line s) = core (D k) s) ∧
    (∀ x, ‖(F x).1‖ < 5) ∧ (∀ x, |(F x).2 - x.2| ≤ (D k : ℝ) + 1)

def push (L : Coord) (F : E → E) (x : Space) := co L (F ((co L).symm x))

lemma step_exists (L : Coord) : ∃ F : ℕ → E → E, IsTower L F ∧ ∀ k, Step k (push L (F k)) := by
  choose ε₀ h₀ spec using fun k => H8.finger_spec L (D k)
  let ε := fun k => min (ε₀ k) (1 / 20)
  have hp : ∀ k, 0 < ε k := fun k => lt_min (h₀ k) (by norm_num)
  have hs := fun k => spec k (ε k) (hp k) (min_le_left _ _)
  let F := fun k => H8.finger L (ε k) (D k)
  have ht : IsTower L F :=
    ⟨fun k => (hs k).1, fun k => (hs k).2.1, fun k => (hs k).2.2.1, fun k => (hs k).2.2.2.1⟩
  refine ⟨F, ht, fun k => ?_⟩
  have formula (x : Space) :
      push L (F k) x = cv (H8.fingerP (ε k) (D k) (cv.symm x)) := by
    let e := L.trans H8.toP
    change cv (e (e.symm (H8.fingerP (ε k) (D k) (e (e.symm (cv.symm x)))))) = _
    rw [e.apply_symm_apply, e.apply_symm_apply]
  have small (x : ℝ) : |H8.sq (ε k) x| ≤ 1 / 20 :=
    (H8.sq_abs_lt (hp k) x).le.trans (min_le_right _ _)
  refine ⟨(co L).continuous.comp (((ht.1 k).continuous).comp (co L).symm.continuous),
    (co L).injective.comp ((ht.isOpenEmbedding k).injective.comp (co L).symm.injective),
    fun x => ?_, fun s => ?_, fun x => ?_, fun x => ?_⟩
  · unfold push
    rw [co_symm_deck, ht.2.2.1, map_add, co_deck]
  · rw [formula]
    have e : cv.symm (line s) = (0, 0, s) := by
      change ((0 : ℂ).re, (0 : ℂ).im, s) = _
      simp
    rw [e, H8.fingerP, H8.tube_core (H8.sq_zero _)]
    rfl
  · rw [formula]
    generalize cv.symm x = p
    let a := H8.sq (ε k) p.1
    let z := 2 * Real.pi * p.2.2
    let u := 4 * Real.pi * p.2.2
    change ‖((Real.sin z - 2 * a * Real.cos u : ℝ) : ℂ) +
      ((Real.sin u + a * Real.cos z : ℝ) : ℂ) * Complex.I‖ < 5
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := abs_sub_le (Real.sin z) (0 : ℝ) (2 * a * Real.cos u)
    simp only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h1
    have h2 := abs_add_le (Real.sin u) (a * Real.cos z)
    rw [abs_mul] at h2
    have ha : |a| ≤ 1/20 := small _
    nlinarith [Real.abs_sin_le_one z, Real.abs_sin_le_one u,
      mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one z),
      mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one u)]
  · rw [formula]
    change |x.2 + D k * Real.cos (2 * Real.pi * x.2) + H8.sq (ε k) x.1.im - x.2| ≤ _
    rw [add_sub_right_comm, add_sub_cancel_left]
    refine (abs_add_le _ _).trans (add_le_add ?_ ((small _).trans (by norm_num)))
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.abs_cos_le_one _)

def curve (R : ℕ → Space → Space) : ℕ → ℝ → Space
  | 0 => line
  | k+1 => R k ∘ curve R k

variable {R : ℕ → Space → Space}

lemma curve_prop (step : ∀ k, Step k (R k)) (k : ℕ) :
    Continuous (curve R k) ∧ (∀ s, curve R k (s + 1) = curve R k s + (0,1)) ∧
    (∀ s, ‖(curve R k s).1‖ < 5) ∧
    ∀ s, |(curve R k s).2 - s| ≤ 3 * (8 : ℝ)^k := by
  induction k with
  | zero =>
    have h := line_good (m := 1) le_rfl
    exact ⟨h.c, h.p, by simp [curve, line], by simp [curve, line]⟩
  | succ k ih =>
    obtain ⟨hc, -, hp, -, hb, hd⟩ := step k
    rw [curve]
    refine ⟨hc.comp ih.1, fun s => ?_, fun s => hb _, fun s => ?_⟩
    · simp only [Function.comp_apply, ih.2.1, hp]
    · refine (abs_sub_le _ (curve R k s).2 _).trans ?_
      have e := hd (curve R k s)
      simp only [D, Nat.cast_pow, Nat.cast_ofNat] at e
      rw [pow_succ] at e ⊢
      have hh : (1:ℝ) ≤ 8^k := one_le_pow₀ (by norm_num)
      dsimp only [Function.comp_apply]
      linarith [ih.2.2.2 s]

lemma curve_w (step : ∀ k, Step k (R k)) (k : ℕ) : w (D k) (curve R (k+1)) = 1 := by
  obtain ⟨hc, hp, -, hb⟩ := curve_prop step k
  obtain ⟨hR, hinj, hper, hline, -⟩ := step k
  let G := fun (r s : ℝ) => R k ((1-r) • curve R k s + r • line s)
  have ct : Continuous fun p : ℝ × ℝ => G p.1 p.2 := by
    have hl := (line_good (m := 1) le_rfl).c
    unfold G
    exact hR.comp (by fun_prop)
  have per : ∀ r s, G r (s+1) = G r s + (0,1) := by
    intro r s
    have hl := (line_good (m := 1) le_rfl).p s
    unfold G
    rw [hp, hl, ← hper, smul_add, smul_add]
    congr 1
    module
  have nz : ∀ r ∈ Icc (0:ℝ) 1, ∀ s x, (D k : ℝ) ≤ x → x ≤ (D k : ℝ)+1 →
      G r (s+x) ≠ G r s := by
    intro r hr s x hx _ h
    have e := congrArg Prod.snd (hinj h)
    change (1-r) * (curve R k (s+x)).2 + r * (s+x) = (1-r) * (curve R k s).2 + r * s at e
    have hd : 8 ^ k * (8:ℝ) ≤ x := by simpa only [D, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, pow_succ] using hx
    have hd' : (0:ℝ) < 8^k := by positivity
    have i1 := (abs_le.1 (hb (s+x))).1
    have i2 := (abs_le.1 (hb s)).2
    have f : (curve R k s).2 < (curve R k (s+x)).2 := by linarith
    rcases hr.2.eq_or_lt with h1|h1
    · rw [h1] at e; linarith
    · nlinarith [mul_pos (sub_pos.mpr f) (sub_pos.mpr h1), mul_nonneg (by linarith : 0 ≤ x) hr.1]
  have H := w_homotopy (D_pos k) ct per nz
  have h0 : G 0 = curve R (k+1) := by funext; simp [G, curve]
  have h1 : G 1 = core (D k) := by funext; simp [G, hline]
  rw [h0, h1] at H
  exact H.trans (w_core (D_pos k) (by have := D_pos k; omega))

lemma curve_at (L : Coord) (F : ℕ → E → E) (k : ℕ) (s : ℝ) :
    J F k ((co L).symm (curve (fun i => push L (F i)) k s)) =
      J F 0 (L.symm (0, s)) := by
  induction k with
  | zero => exact congrArg _ (co_symm_line L s)
  | succ k ih =>
    simp only [curve, Function.comp_apply, push, ContinuousLinearEquiv.symm_apply_apply, J_succ]
    exact ih

lemma disproof_of_bound (H : UniformBound) : ¬ Statement.{0,0} := by
  intro hh
  obtain ⟨L⟩ := exists_coordinates
  obtain ⟨F, ht, hR⟩ := step_exists L
  obtain ⟨t, hdeck⟩ := exists_deck ht
  obtain ⟨f,hc,hp,slabs,bd⟩ := nerveData_of_statement hh L ht hdeck
  obtain ⟨P,b,-,-,kill,-,hb⟩ := slabs 1
  obtain ⟨C,hC⟩ := bd 0 0
  let B : ℝ := max 1 (max b C)
  have hbB : (b : ℝ) ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hCB : C ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Q,w,-,-,kill2,-,hw⟩ := slabs (B+1)
  let W : ℝ := max (B+1) w
  obtain ⟨k,hk⟩ := H B W (le_max_left _ _) (le_max_left _ _)
  let R := fun i => push L (F i)
  let g := curve R (k+1)
  have hD : k ≤ D k := by
    have h := Nat.lt_two_pow_self (n := k)
    have hh : 2^k ≤ (8:ℕ)^k := Nat.pow_le_pow_left (by decide) k
    unfold D
    rw [pow_succ]
    omega
  haveI : T2Space (Y F) :=
    lim_t2 (S := fun _ => E) (f := F) (fun i => J_openEmbedding ht i) J_succ J_cover
  obtain ⟨cg,pg,inside,-⟩ := curve_prop hR (k+1)
  have s : Stage B W g :=
    { Y := Y F
      j := J F (k+1) ∘ (co L).symm
      emb := (J_openEmbedding ht (k+1)).comp (co L).symm.toHomeomorph.isOpenEmbedding
      f := f
      cf := hc
      period := fun x => by
        simp only [Function.comp_apply, co_symm_deck, ← hdeck, hp]
      fill := fun a γ hγ => (kill a γ hγ).mono fun y hy => by
        exact lt_of_lt_of_le (abs_lt.mpr (hb y hy)) hbB
      fillWide := fun a γ hγ => (kill2 a γ hγ).mono fun y hy => by
        exact lt_of_lt_of_le (abs_lt.mpr (hw y hy)) (le_max_right _ _)
      expand := fun K hK => by
        have hm : Monotone fun k => range (J F k) := range_mono (S := fun _ => E) (f := F) J_succ
        obtain ⟨i,hi⟩ := hK.elim_directed_cover (fun k => range (J F k))
          (fun k => (J_openEmbedding ht k).isOpen_range) (by rw [J_cover]; exact subset_univ K) hm.directed_le
        refine ⟨J F i ∘ (co L).symm,(J_openEmbedding ht i).comp (co L).symm.toHomeomorph.isOpenEmbedding,?_⟩
        intro y hy
        obtain ⟨x,rfl⟩ := hi hy
        exact ⟨co L x,by simp⟩
      bound := fun s => by
        have h1 := hC (L.symm (0,s)) (by simp)
        rw [L.apply_symm_apply] at h1
        change |f (J F (k+1) ((co L).symm (curve (fun i => push L (F i)) (k+1) s))) - s| ≤ B
        rw [curve_at]
        exact h1.trans hCB
      inside := inside
      cg := cg
      pg := pg }
  exact one_ne_zero ((curve_w hR k).symm.trans (hk _ hD g s))

end
end OMA.Tube

theorem OMA.disproof_of_uniform (H : OMA.Tube.UniformBound) :
    ¬ (type_of% @OMA.S_mo_326629.main) := fun h =>
  OMA.Tube.disproof_of_bound H (OMA.H13.statement_down h)

namespace OMA.Tube

open Set Topology Complex Filter
noncomputable section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {s t : Set X} {u : Set Y} {f g : X → ℂ}

def LogOn (s : Set X) (f : X → ℂ) : Prop :=
  ∃ l : X → ℂ, ContinuousOn l s ∧ ∀ x ∈ s, exp (l x) = f x

lemma LogOn.mono (h : LogOn s f) (hsub : t ⊆ s) : LogOn t f := by
  obtain ⟨l,hc,e⟩ := h
  exact ⟨l,hc.mono hsub,fun x hx => e _ (hsub hx)⟩

lemma LogOn.congr (h : LogOn s f) (e : EqOn f g s) : LogOn s g := by
  obtain ⟨l,hc,el⟩ := h
  exact ⟨l,hc,fun x hx => (el x hx).trans (e hx)⟩

lemma LogOn.comp (h : LogOn s f) {a : Y → X} (ha : ContinuousOn a u) (hs : MapsTo a u s) :
    LogOn u (fun x => f (a x)) := by
  obtain ⟨l,hc,e⟩ := h
  exact ⟨l ∘ a, hc.comp ha hs, fun x hx => e _ (hs hx)⟩

lemma LogOn.div (h : LogOn s f) (hg : LogOn s g) : LogOn s (fun x => f x / g x) := by
  obtain ⟨l,hc,he⟩ := h
  obtain ⟨k,kc,ke⟩ := hg
  exact ⟨fun x => l x - k x, hc.sub kc, fun x hx => by rw [exp_sub, he _ hx, ke _ hx]⟩

lemma LogOn.mul (h : LogOn s f) (hg : LogOn s g) : LogOn s (fun x => f x * g x) := by
  obtain ⟨l,hc,he⟩ := h
  obtain ⟨k,kc,ke⟩ := hg
  exact ⟨fun x => l x + k x, hc.add kc, fun x hx => by rw [exp_add, he _ hx, ke _ hx]⟩

lemma log_const {a : ℂ} (ha : a ≠ 0) : LogOn s (fun _ => a) :=
  ⟨fun _ => log a, continuousOn_const, fun _ _ => exp_log ha⟩

lemma log_one : LogOn s (fun _ => (1:ℂ)) := log_const one_ne_zero

lemma LogOn.ne (h : LogOn s f) (x : X) (hx : x ∈ s) : f x ≠ 0 := by
  obtain ⟨l,-,he⟩ := h
  rw [← he _ hx]
  exact exp_ne_zero _

lemma log_slit (hc : ContinuousOn f s) (hs : ∀ x ∈ s, f x ∈ slitPlane) : LogOn s f :=
  ⟨fun x => log (f x), hc.clog hs, fun x hx => exp_log (slitPlane_ne_zero (hs x hx))⟩

lemma log_unique_const (hp : IsPreconnected s) (hc : ContinuousOn f s)
    (h : ∀ x ∈ s, exp (f x) = 1) {x y : X} (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  haveI := isPreconnected_iff_preconnectedSpace.mp hp
  exact isCoveringMap_exp.const_of_comp hc.restrict
    (fun a b => Subtype.ext ((h _ a.property).trans (h _ b.property).symm)) ⟨x,hx⟩ ⟨y,hy⟩

lemma log_unique (hp : IsPreconnected s) (hc : ContinuousOn f s) (hd : ContinuousOn g s)
    (h : ∀ x ∈ s, exp (f x) = exp (g x)) {x y : X} (hx : x ∈ s) (hy : y ∈ s)
    (e : f x = g x) : f y = g y := by
  have hh : ∀ z ∈ s, exp ((f - g) z) = 1 := fun z hz => by
    rw [Pi.sub_apply, exp_sub, h z hz, div_self (exp_ne_zero _)]
  exact sub_eq_zero.mp ((log_unique_const hp (hc.sub hd) hh hy hx).trans (sub_eq_zero.mpr e))

lemma LogOn.atPoint (h : LogOn s f) {x : X} (hx : x ∈ s) {z : ℂ} (hz : exp z = f x) :
    ∃ l : X → ℂ, ContinuousOn l s ∧ (∀ a ∈ s, exp (l a) = f a) ∧ l x = z := by
  obtain ⟨k,c,e⟩ := h
  refine ⟨fun a => k a + (z - k x), c.add continuousOn_const, fun a ha => ?_, by abel⟩
  rw [exp_add, exp_sub, hz, ← e x hx, div_self (exp_ne_zero _), mul_one, e a ha]

lemma ext_closed [NormalSpace X] (hs : IsClosed s) (hc : ContinuousOn f s) :
    ∃ g : X → ℂ, Continuous g ∧ EqOn g f s := by
  obtain ⟨g,hg⟩ := ContinuousMap.exists_extension' hs.isClosedEmbedding_subtypeVal
    (⟨_,hc.restrict⟩ : C(s,ℂ))
  exact ⟨g, g.continuous, fun x hx => congrFun hg ⟨x,hx⟩⟩

lemma log_of_simple [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hc : Continuous f) (hn : ∀ x, f x ≠ 0) : LogOn univ f := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨l,⟨-,hl⟩,-⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨f,hc⟩ (exp_log (hn x)) (fun x => hn x)
  exact ⟨l,l.continuous.continuousOn,fun x _ => congrFun hl x⟩

lemma log_of_set [SimplyConnectedSpace s] [LocallyPathConnectedSpace s]
    (hc : ContinuousOn f s) (hn : ∀ x ∈ s, f x ≠ 0) : LogOn s f := by
  classical
  obtain ⟨l,hl,el⟩ := log_of_simple hc.restrict (fun x => hn x x.property)
  refine ⟨fun x => if h : x ∈ s then l ⟨x,h⟩ else 0, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    convert continuousOn_univ.mp hl using 1
    ext x
    simp
  · simp only [dif_pos hx]
    exact el ⟨x,hx⟩ trivial

lemma slice_near {F : X × Y → ℂ} (hu : IsCompact u) (hc : ContinuousOn F (s ×ˢ u))
    (hne : ∀ z ∈ s ×ˢ u, F z ≠ 0) {x : X} (hx : x ∈ s) :
    ∀ᶠ a in 𝓝[s] x, ∀ y ∈ u, F (a,y) / F (x,y) ∈ slitPlane := by
  let G := fun z : X × Y => F z / F (x,z.2)
  have cg : ContinuousOn G (s ×ˢ u) :=
    hc.div (hc.comp (continuous_const.prodMk continuous_snd).continuousOn
      (fun z hz => ⟨hx,hz.2⟩)) (fun z hz => hne _ ⟨hx,hz.2⟩)
  have h : G ⁻¹' slitPlane ∈ 𝓝ˢ[s ×ˢ u] (({x} : Set X) ×ˢ u) := by
    obtain ⟨v,hv,ev⟩ := continuousOn_iff'.mp cg slitPlane isOpen_slitPlane
    refine mem_nhdsSetWithin.mpr ⟨v,hv,?_,fun p hp => ((ev.symm.subset hp).1)⟩
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    change a = x at ha
    subst a
    have hm : (x,b) ∈ G ⁻¹' slitPlane ∩ (s ×ˢ u) := by
      refine ⟨?_,hx,hb⟩
      change F (x,b) / F (x,b) ∈ slitPlane
      rw [div_self (hne _ ⟨hx,hb⟩)]
      exact one_mem_slitPlane
    exact (ev.subset hm).1
  obtain ⟨v,hv,sub⟩ := generalized_tube_lemma_left isCompact_singleton hu h
  rw [nhdsSetWithin_singleton] at hv
  exact Filter.mem_of_superset hv fun a ha y hy => sub (show (a,y) ∈ v ×ˢ u from ⟨ha,hy⟩)

lemma log_slice {F : X × Y → ℂ} (hs : IsPreconnected s) (hu : IsCompact u)
    (hc : ContinuousOn F (s ×ˢ u)) (hne : ∀ z ∈ s ×ˢ u, F z ≠ 0)
    {x a : X} (hx : x ∈ s) (ha : a ∈ s)
    (hlog : LogOn u fun y => F (x,y)) : LogOn u fun y => F (a,y) := by
  have c (w : X) (hw : w ∈ s) : ContinuousOn (fun y => F (w,y)) u :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hw,hy⟩)
  refine hs.induction₂' (fun z w => (LogOn u fun y => F (z,y)) → (LogOn u fun y => F (w,y)))
    (fun z hz => ?_) (fun _ _ _ _ _ _ h k l => k (h l)) hx ha hlog
  filter_upwards [slice_near hu hc hne hz, self_mem_nhdsWithin] with w h hw
  have e := log_slit (f := fun y => F (w,y) / F (z,y))
    ((c w hw).div (c z hz) (fun y hy => hne _ ⟨hz,hy⟩)) h
  exact ⟨fun l => (e.mul l).congr (fun y hy => div_mul_cancel₀ _ (hne _ ⟨hz,hy⟩)),
    fun l => (l.div e).congr (fun y hy => by
      change F (w,y) / (F (w,y) / F (z,y)) = F (z,y)
      rw [div_div_cancel₀ (hne (w,y) ⟨hw,hy⟩)])⟩

lemma log_prod {F : X × Y → ℂ} (hu : IsCompact u) (hconn : IsPreconnected u)
    (hc : ContinuousOn F (s ×ˢ u)) (hne : ∀ z ∈ s ×ˢ u, F z ≠ 0)
    (hvert : ∀ x ∈ s, LogOn u fun y => F (x,y)) {y : Y} (hy : y ∈ u)
    (hhor : LogOn s fun x => F (x,y)) : LogOn (s ×ˢ u) F := by
  classical
  obtain ⟨b,bc,be⟩ := hhor
  choose! L hL eL nL using fun x hx => (hvert x hx).atPoint hy (be x hx)
  refine ⟨fun z => L z.1 z.2, fun z hz => ?_, fun z hz => eL _ hz.1 _ hz.2⟩
  let x := z.1
  let G := fun p : X × Y => log (F p / F (x,p.2))
  have hg (p : X × Y) (hp : p ∈ s ×ˢ u) (h : F p / F (x,p.2) ∈ slitPlane) :
      ContinuousWithinAt G (s ×ˢ u) p :=
    ((hc p hp).div ((hc.comp (f := fun q : X × Y => (x,q.2))
      (continuous_const.prodMk continuous_snd).continuousOn (s := s ×ˢ u)
      (fun q hq => ⟨hz.1,hq.2⟩)) p hp) (hne (x,p.2) ⟨hz.1,hp.2⟩)).clog h
  have eh : F z / F (x,z.2) ∈ slitPlane := by
    change F z / F z ∈ slitPlane
    rw [div_self (hne _ hz)]
    exact one_mem_slitPlane
  have h1 : ContinuousOn (fun p : X × Y => L x p.2) (s ×ˢ u) :=
    (hL x hz.1).comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have h2 : ContinuousOn (fun p : X × Y => b p.1) (s ×ˢ u) :=
    bc.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have h3 := hg (x,y) ⟨hz.1,hy⟩ (by rw [div_self (hne (x,y) ⟨hz.1,hy⟩)]; exact one_mem_slitPlane)
  have h4 : ContinuousWithinAt (fun p : X × Y => G (p.1,y)) (s ×ˢ u) z :=
    h3.comp (f := fun p : X × Y => (p.1,y)) (continuous_fst.prodMk continuous_const).continuousWithinAt (fun _ hp => ⟨hp.1,hy⟩)
  refine ContinuousWithinAt.congr_of_eventuallyEq_of_mem
    (((h1 z hz).add (hg z hz eh)).add (((h2 z hz).sub (continuousWithinAt_const (b := b x))).sub h4))
    ?_ hz
  · have ft : Tendsto Prod.fst (𝓝[s ×ˢ u] z) (𝓝[s] x) :=
      continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ hp => hp.1)
    filter_upwards [ft.eventually (slice_near hu hc hne hz.1), self_mem_nhdsWithin] with p h hp
    let w := p.1
    have hw := hp.1
    have eg (a : Y) (ha : a ∈ u) : exp (G (w,a)) = F (w,a) / F (x,a) :=
      exp_log (slitPlane_ne_zero (h a ha))
    have hq' : exp (b w - b x - G (w,y)) = 1 := by
      rw [exp_sub, exp_sub, be _ hw, be _ hz.1, eg y hy, div_self]
      exact div_ne_zero (hne (w,y) ⟨hw,hy⟩) (hne (x,y) ⟨hz.1,hy⟩)
    have ce : ContinuousOn (fun a => G (w,a)) u :=
      fun a ha => (hg (w,a) ⟨hw,ha⟩ (h a ha)).comp (f := fun q => (w,q))
        (continuous_const.prodMk continuous_id).continuousWithinAt (fun _ ht => ⟨hw,ht⟩)
    refine log_unique hconn (hL w hw)
      (((hL x hz.1).add ce).add (continuousOn_const (c := b w - b x - G (w,y))))
      (fun a ha => ?_) hy hp.2 ?_
    · simp only [Pi.add_apply, exp_add, eL w hw _ ha, eL x hz.1 _ ha, eg a ha, hq', mul_one]
      exact (mul_div_cancel₀ _ (hne (x,a) ⟨hz.1,ha⟩)).symm
    · simp only [Pi.add_apply, nL w hw, nL x hz.1]
      abel

end
end OMA.Tube
namespace OMA.Tube
open Set Topology Complex Filter
noncomputable section

variable {X : Type*} [TopologicalSpace X] {s t : Set X} {f : X → ℂ}

lemma log_disjoint_union (hs : IsClosed s) (ht : IsClosed t) (hd : Disjoint s t)
    (h : LogOn s f) (k : LogOn t f) : LogOn (s ∪ t) f := by
  classical
  obtain ⟨l,hc,he⟩ := h
  obtain ⟨m,kc,ke⟩ := k
  let L := s.piecewise l m
  have e : EqOn L l s := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have e' : EqOn L m t := fun x hx => piecewise_eq_of_notMem _ _ _ (disjoint_right.mp hd hx)
  refine ⟨L, (hc.congr e).union_of_isClosed (kc.congr e') hs ht, fun x hx => ?_⟩
  rcases hx with hx | hx
  · rw [e hx, he _ hx]
  · rw [e' hx, ke _ hx]

lemma clopen_around [CompactSpace X] [T2Space X] {x : X} (ht : IsOpen t)
    (h : connectedComponent x ⊆ t) :
    ∃ v : Set X, IsClopen v ∧ x ∈ v ∧ v ⊆ t := by
  rw [connectedComponent_eq_iInter_isClopen] at h
  have H1 := ht.isClosed_compl.isCompact.inter_iInter_nonempty
    (fun s : { s : Set X // IsClopen s ∧ x ∈ s } => s) fun s => s.2.1.1
  rw [← not_disjoint_iff_nonempty_inter, imp_not_comm, not_forall] at H1
  obtain ⟨si, H2⟩ := H1 (disjoint_compl_left_iff_subset.2 h)
  refine ⟨⋂ U ∈ si, Subtype.val U, isClopen_biInter_finset (fun s _ => s.2.1),
    mem_iInter₂.2 (fun s _ => s.2.2), ?_⟩
  rwa [← disjoint_compl_left_iff_subset, disjoint_iff_inter_eq_empty,
        ← not_nonempty_iff_eq_empty]

lemma log_univ_components [T2Space X] [CompactSpace X] (hc : Continuous f) (hn : ∀ x, f x ≠ 0)
    (h : ∀ x : X, LogOn (connectedComponent x) f) : LogOn univ f := by
  classical
  suffices h : ∃ v : Set X, univ ⊆ v ∧ IsClopen v ∧ LogOn v f from
    h.choose_spec.2.2.mono h.choose_spec.1
  apply isCompact_univ.induction_on (p := fun w => ∃ v : Set X, w ⊆ v ∧ IsClopen v ∧ LogOn v f)
  · exact ⟨∅, subset_rfl, isClopen_empty, fun _ => 0, continuousOn_const, by simp⟩
  · rintro a b h ⟨v,hv,j,k⟩
    exact ⟨v,h.trans hv,j,k⟩
  · rintro a b ⟨v,ha,hv,hℓ⟩ ⟨w,hb,hw,hℓ'⟩
    refine ⟨v ∪ w,union_subset_union ha hb,hv.union hw,?_⟩
    rw [show v ∪ w = v ∪ (w \ v) by grind]
    exact log_disjoint_union hv.isClosed (hw.diff hv).isClosed disjoint_sdiff_right hℓ
      (hℓ'.mono sdiff_subset)
  intro x _
  obtain ⟨l,lc,le⟩ := h x
  obtain ⟨k,kc,e⟩ := ext_closed isClosed_connectedComponent lc
  let V := {a | f a / exp (k a) ∈ slitPlane}
  have ov : IsOpen V := isOpen_slitPlane.preimage (hc.div (kc.cexp) (fun _ => exp_ne_zero _))
  have sk : connectedComponent x ⊆ V := fun a ha => by
    change f a / exp (k a) ∈ slitPlane
    rw [e ha, le a ha, div_self (hn a)]
    exact one_mem_slitPlane
  obtain ⟨v,cv,hx,sv⟩ := clopen_around ov sk
  refine ⟨v,mem_nhdsWithin_of_mem_nhds (cv.isOpen.mem_nhds hx),v,subset_rfl,cv,?_⟩
  have hr : LogOn v (fun a => f a / exp (k a)) :=
    log_slit (hc.div kc.cexp (fun _ => exp_ne_zero _)).continuousOn fun _ ha => sv ha
  have hk : LogOn v (fun a => exp (k a)) := ⟨k,kc.continuousOn,fun _ _ => rfl⟩
  exact (hr.mul hk).congr fun _ _ => div_mul_cancel₀ _ (exp_ne_zero _)

lemma log_components [T2Space X] (hs : IsCompact s) (hc : ContinuousOn f s) (hn : ∀ x ∈ s, f x ≠ 0)
    (h : ∀ v ⊆ s, IsCompact v → IsConnected v → LogOn v f) : LogOn s f := by
  classical
  haveI := isCompact_iff_compactSpace.mp hs
  have main : LogOn univ (s.domRestrict f) := by
    apply log_univ_components hc.domRestrict (fun a => hn _ a.property)
    intro x
    have hv : Subtype.val '' connectedComponent x ⊆ s := fun _ ⟨a,_,e⟩ => e ▸ a.property
    exact (h _ hv (isClosed_connectedComponent.isCompact.image continuous_subtype_val)
      (isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn)).comp
        continuous_subtype_val.continuousOn (mapsTo_image _ _)
  obtain ⟨l,lc,le⟩ := main
  refine ⟨fun x => if hx : x ∈ s then l ⟨x,hx⟩ else 0, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert continuousOn_univ.mp lc using 1
    ext x
    simp
  · simp only [dif_pos hx]
    exact le ⟨x,hx⟩ trivial
end
end OMA.Tube

namespace OMA.Tube
open Set Topology Complex Filter OMA.H11
open scoped ComplexConjugate
noncomputable section

abbrev Spinor := ℂ × ℂ
structure Spin (v : Space) (p : Spinor) : Prop where
  ne : p.1 ≠ 0 ∨ p.2 ≠ 0
  e1 : (v.2 : ℂ) * p.1 + v.1 * p.2 = nm v * p.1
  e2 : conj v.1 * p.1 - v.2 * p.2 = nm v * p.2

def project (v : Space) (p : Spinor) : Spinor :=
  (((nm v : ℂ) + v.2) * p.1 + v.1 * p.2, conj v.1 * p.1 + ((nm v : ℂ) - v.2) * p.2)

def ratio (p q : Spinor) : ℂ :=
  (p.1 * conj q.1 + p.2 * conj q.2) / (q.1 * conj q.1 + q.2 * conj q.2)

variable {d e : Space} {p q r : Spinor} {X : Type*} [TopologicalSpace X] {s t : Set X}

lemma project_cont : Continuous fun z : Space × Spinor => project z.1 z.2 := by
  have hn := nm_cont
  unfold project
  fun_prop

lemma project_on {v : X → Space} {a : X → Spinor} (hv : ContinuousOn v s) (ha : ContinuousOn a s) :
    ContinuousOn (fun x => project (v x) (a x)) s :=
  project_cont.comp_continuousOn (f := fun x => (v x, a x)) (hv.prodMk ha)

lemma ratio_on {a b : X → Spinor} {v : X → Space} (ha : ContinuousOn a s)
    (hb : ContinuousOn b s) (hn : ∀ x ∈ s, Spin (v x) (b x)) :
    ContinuousOn (fun x => ratio (a x) (b x)) s := by
  unfold ratio
  refine ContinuousOn.div ?_ ?_ (fun x hx => spin_ne (hn x hx).ne)
  · exact (ha.fst.mul (continuous_conj.comp_continuousOn hb.fst)).add
      (ha.snd.mul (continuous_conj.comp_continuousOn hb.snd))
  · exact (hb.fst.mul (continuous_conj.comp_continuousOn hb.fst)).add
      (hb.snd.mul (continuous_conj.comp_continuousOn hb.snd))

lemma mk_project (h : (project e p).1 ≠ 0 ∨ (project e p).2 ≠ 0) : Spin e (project e p) := by
  refine ⟨h,?_,?_⟩ <;> simp only [project]
  · linear_combination -p.1 * nm_sq e
  · linear_combination -p.2 * nm_sq e

lemma Spin.step (h : Spin d p) (hn : NA d e) : Spin e (project e p) := by
  apply mk_project
  by_contra hq
  push Not at hq
  obtain ⟨q1,q2⟩ := hq
  simp only [project] at q1 q2
  obtain ⟨e1,e2⟩ := eig_u h.e1 h.e2
  obtain ⟨f1,f2⟩ := eig_u (u := e.1) (z := e.2) (n := -nm e) (a := p.1) (b := p.2)
    (by push_cast; linear_combination q1) (by push_cast; linear_combination q2)
  push_cast at f1 f2
  have hs := spin_ne h.ne
  refine hn ⟨mul_right_cancel₀ hs ?_,?_⟩
  · linear_combination (nm e : ℂ) * e1 + (nm d : ℂ) * f1
  · have : ((nm e * d.2 : ℝ) : ℂ) = ((-(nm d * e.2) : ℝ) : ℂ) := by
      push_cast
      refine mul_right_cancel₀ hs ?_
      linear_combination (nm e : ℂ) * e2 + (nm d : ℂ) * f2
    exact_mod_cast this

lemma Spin.scale (h : Spin d p) {z : ℂ} (hz : z ≠ 0) : Spin d (z • p) := by
  refine ⟨?_,?_,?_⟩ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · exact h.ne.imp (mul_ne_zero hz) (mul_ne_zero hz)
  · linear_combination z * h.e1
  · linear_combination z * h.e2

lemma Spin.ratio_smul (hp : Spin d p) (hq : Spin d q) (hd : d ≠ 0) : ratio p q • q = p := by
  have hs := spin_ne hq.ne
  have hx : q.1 * p.2 = p.1 * q.2 := by
    have hN : (nm d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (nm_pos hd).ne'
    have : (2 * (nm d : ℂ)) * (q.1 * p.2 - p.1 * q.2) = 0 := by
      linear_combination q.2 * hp.e1 - p.2 * hq.e1 + p.1 * hq.e2 - q.1 * hp.e2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hN))
  refine Prod.ext ?_ ?_ <;> simp only [ratio, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, div_eq_iff hs]
  · linear_combination conj q.2 * hx
  · linear_combination -(conj q.1) * hx

lemma Spin.ratio_ne (hp : Spin d p) (hq : Spin d q) (hd : d ≠ 0) : ratio p q ≠ 0 := by
  intro hz
  have e := hp.ratio_smul hq hd
  rw [hz,zero_smul] at e
  subst p
  simpa using hp.ne

lemma Spin.ratio_eq (hq : Spin d q) {z : ℂ} (he : z • q = p) : ratio p q = z := by
  subst p
  simp only [ratio, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [div_eq_iff (spin_ne hq.ne)]
  ring

lemma Spin.ratio_self (hp : Spin d p) : ratio p p = 1 := hp.ratio_eq (one_smul _ _)

lemma Spin.ratio_mul (hp : Spin d p) (hq : Spin d q) (hr : Spin d r) (hd : d ≠ 0) :
    ratio p q * ratio q r = ratio p r := by
  symm
  apply hr.ratio_eq
  rw [mul_smul, hq.ratio_smul hr hd, hp.ratio_smul hq hd]

lemma Spin.ratio_div (hp : Spin d p) (hq : Spin d q) (hr : Spin d r) (hd : d ≠ 0) :
    ratio p r / ratio q r = ratio p q := by
  rw [div_eq_iff (hq.ratio_ne hr hd), hp.ratio_mul hq hr hd]

lemma Spin.ratio_first (hp : Spin d p) (hq : Spin d q) (hd : d ≠ 0) :
    ratio p q * q.1 = p.1 := congrArg Prod.fst (hp.ratio_smul hq hd)

lemma Spin.first_ne (hp : Spin d p) (hd : 0 < d.2) : p.1 ≠ 0 := by
  intro he
  have a := hp.e2
  rw [he,mul_zero,zero_sub] at a
  have e : (-(d.2 : ℂ)) = nm d := mul_right_cancel₀ (hp.ne.resolve_left (not_not.mpr he))
    (by rw [neg_mul]; exact a)
  have : -d.2 = nm d := by exact_mod_cast e
  linarith [show 0 ≤ nm d from Real.sqrt_nonneg _]

lemma Spin.ratio_fst_div (hp : Spin d p) (hq : Spin d q) (hd : 0 < d.2) :
    ratio p q = p.1 / q.1 := by
  have hn : d ≠ 0 := fun h => by rw [h] at hd; exact lt_irrefl _ hd
  exact (eq_div_iff (hq.first_ne hd)).mpr (hp.ratio_first hq hn)

lemma Spin.project_self (hp : Spin d p) :
    project d p = (2 * (nm d : ℂ)) • p := by
  refine Prod.ext ?_ ?_ <;> simp only [project,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · linear_combination hp.e1
  · linear_combination hp.e2

lemma Spin.project_ratio (hp : Spin d p) (hq : Spin d q) :
    ratio (project d p) q = 2 * (nm d : ℂ) * ratio p q := by
  rw [hp.project_self]
  simp only [ratio,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

end
end OMA.Tube

namespace OMA.Tube
open Set Topology Complex Filter OMA.H11
open scoped ComplexConjugate
noncomputable section

def cylinder : Set Space := {x | ‖x.1‖ ≤ 5}
def rim : Set Space := {x | ‖x.1‖ = 5}
lemma rim_closed : IsClosed rim := isClosed_eq continuous_fst.norm continuous_const
lemma cylinder_closed : IsClosed cylinder := isClosed_le continuous_fst.norm continuous_const
lemma rim_sub : rim ⊆ cylinder := fun _ h => le_of_eq h

def move (m : ℝ) (x : Space) : Space := x + (0,m)
def up := move 1

lemma move_cont (m : ℝ) : Continuous (move m) := continuous_id.add continuous_const
lemma up_cont : Continuous up := move_cont 1
lemma move_rim (m : ℝ) {x : Space} (h : x ∈ rim) : move m x ∈ rim := by
  simpa [move,rim] using h
lemma up_rim {x : Space} (h : x ∈ rim) : up x ∈ rim := move_rim _ h

def sec (m : ℝ) (x y : Space) : Space := move m y - x

def insideVec (m : ℝ) (x y : Space) : Spinor :=
  project (sec m x y) (1, conj (-x.1))
def outsideVec (m : ℝ) (x y : Space) : Spinor :=
  project (sec m x y) (1, conj y.1)

lemma sec_up (m : ℝ) (x y : Space) : sec m (up x) (up y) = sec m x y := by
  unfold sec up move
  abel

lemma sec_cont (m : ℝ) : Continuous fun p : Space × Space => sec m p.1 p.2 :=
  ((move_cont m).comp continuous_snd).sub continuous_fst

lemma in_cont (m : ℝ) : Continuous fun p : Space × Space => insideVec m p.1 p.2 :=
  project_cont.comp (f := fun p : Space × Space => (sec m p.1 p.2,(1,conj (-p.1.1))))
    ((sec_cont m).prodMk (continuous_const.prodMk (continuous_conj.comp continuous_fst.fst.neg)))
lemma out_cont (m : ℝ) : Continuous fun p : Space × Space => outsideVec m p.1 p.2 :=
  project_cont.comp (f := fun p : Space × Space => (sec m p.1 p.2,(1,conj p.2.1)))
    ((sec_cont m).prodMk (continuous_const.prodMk (continuous_conj.comp continuous_snd.fst)))

variable {x y : Space} {m : ℝ}

lemma nm_ge_abs (v : Space) : |v.2| ≤ nm v := by
  rw [nm, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (normSq_nonneg _))

lemma project_pos {d : Space} {a : ℂ} (h : 0 ≤ (d.1 * conj a).re) (hz : 0 < d.2) :
    0 < (project d (1, conj a)).1.re := by
  simp only [project,mul_one,add_re,ofReal_re]
  linarith [show 0 ≤ nm d from Real.sqrt_nonneg _]

lemma project_ok {d : Space} {a : ℂ} (h : 0 ≤ (d.1 * conj a).re)
    (ha : a ≠ 0) (hd : d ≠ 0) : Spin d (project d (1,conj a)) := by
  apply mk_project
  by_contra! h0
  have e := congrArg Complex.re h0.1
  simp only [project,mul_one,add_re,ofReal_re,zero_re] at e
  have eq : nm d = -d.2 := by linarith [(abs_le.mp (nm_ge_abs d)).1]
  have ns : d.1 = 0 := by
    have hc : nm d * nm d = normSq d.1 + d.2 ^ 2 :=
      Real.mul_self_sqrt (by have := normSq_nonneg d.1; positivity)
    rw [eq] at hc
    exact normSq_eq_zero.mp (by nlinarith)
  have h2 := h0.2
  simp only [project,ns,map_zero,zero_mul,zero_add] at h2
  have he := (mul_eq_zero.mp h2).resolve_right (by simpa using ha)
  have : nm d = d.2 := by exact_mod_cast sub_eq_zero.mp he
  linarith [nm_pos hd]

lemma dot_bound {u v : ℂ} (h : ‖u‖ ≤ ‖v‖) : (u * conj v).re ≤ (v * conj v).re := by
  rw [mul_conj,ofReal_re,normSq_eq_norm_sq]
  refine (re_le_norm _).trans ?_
  rw [norm_mul,norm_conj,sq]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

lemma in_dot (hx : x ∈ rim) (hy : y ∈ cylinder) (m : ℝ) :
    0 ≤ ((sec m x y).1 * conj (-x.1)).re := by
  have h := dot_bound (u := y.1) (v := x.1) (le_trans hy (ge_of_eq hx))
  simp only [sec,move,Prod.fst_sub,Prod.fst_add,add_zero,map_neg,mul_neg,sub_mul,neg_re,sub_re]
  linarith

lemma out_dot (hx : x ∈ cylinder) (hy : y ∈ rim) (m : ℝ) :
    0 ≤ ((sec m x y).1 * conj y.1).re := by
  have h := dot_bound (u := x.1) (v := y.1) (le_trans hx (ge_of_eq hy))
  simp only [sec,move,Prod.fst_sub,Prod.fst_add,add_zero,sub_mul,sub_re]
  linarith

lemma rim_ne (hx : x ∈ rim) : x.1 ≠ 0 :=
  norm_pos_iff.mp (by change ‖x.1‖ = 5 at hx; rw [hx]; norm_num)

lemma in_spin (hx : x ∈ rim) (hy : y ∈ cylinder) (hn : sec m x y ≠ 0) :
    Spin (sec m x y) (insideVec m x y) :=
  project_ok (in_dot hx hy _) (neg_ne_zero.mpr (rim_ne hx)) hn

lemma out_spin (hx : x ∈ cylinder) (hy : y ∈ rim) (hn : sec m x y ≠ 0) :
    Spin (sec m x y) (outsideVec m x y) :=
  project_ok (out_dot hx hy _) (rim_ne hy) hn

lemma in_vertical {c : ℝ} (hc : 0 < c) (e : sec m x y = (0,c)) :
    (insideVec m x y).1 = (2:ℂ) * c := by
  simp only [insideVec,project,e,nm_vert hc,mul_one,zero_mul,add_zero]; ring

lemma out_vertical {c : ℝ} (hc : 0 < c) (e : sec m x y = (0,c)) :
    (outsideVec m x y).1 = (2:ℂ) * c := by
  simp only [outsideVec,project,e,nm_vert hc,mul_one,zero_mul,add_zero]; ring

variable {X : Type*} [TopologicalSpace X] {s : Set X} {a b : X → Space}

lemma spin_sec {p : X → Spinor} (hp : ∀ x ∈ s, Spin (sec m (a x) (b x)) (p x))
    (hn : ∀ x ∈ s, sec m (a x) (b x) ≠ 0) (hx : ∀ x ∈ s, a x ∈ rim) (hy : ∀ x ∈ s, b x ∈ rim)
    (cp : ContinuousOn p s) (ca : ContinuousOn a s) (cb : ContinuousOn b s)
    (hz : ∀ x ∈ s, 0 < (sec m (a x) (b x)).2)
    (ho : LogOn s fun x => ratio (p x) (outsideVec m (a x) (b x))) :
    LogOn s fun x => ratio (p x) (insideVec m (a x) (b x)) := by
  have li := log_slit ((in_cont m).comp_continuousOn (ca.prodMk cb)).fst
    (fun x h => mem_slitPlane_iff.mpr (.inl (project_pos (in_dot (hx x h) (rim_sub (hy x h)) _) (hz x h))))
  have lo := log_slit ((out_cont m).comp_continuousOn (ca.prodMk cb)).fst
    (fun x h => mem_slitPlane_iff.mpr (.inl (project_pos (out_dot (rim_sub (hx x h)) (hy x h) _) (hz x h))))
  refine (ho.mul (lo.div li)).congr (fun x h => ?_)
  have i := in_spin (hx x h) (rim_sub (hy x h)) (hn x h)
  have o := out_spin (rim_sub (hx x h)) (hy x h) (hn x h)
  exact (congrArg (ratio (p x) (outsideVec m (a x) (b x)) * ·)
    (o.ratio_fst_div i (hz x h)).symm).trans ((hp x h).ratio_mul o i (hn x h))

end
end OMA.Tube
namespace OMA.Tube
open Set Topology Complex Filter OMA.H11
noncomputable section

def Clean (s t : Set Space) : Prop :=
  ∀ a : Space → ℂ, ContinuousOn a t → (∀ x ∈ t, a x ≠ 0) → LogOn (t ∩ rim) a → LogOn s a

def Separated (m : ℝ) (s t : Set Space) : Prop := ∀ x ∈ s, ∀ y ∈ t, sec m x y ≠ 0

structure Box (m : ℝ) where
  S : Set Space
  T : Set Space
  b : Space
  bs : b ∈ S
  br : b ∈ rim
  ks : IsCompact S
  kt : IsCompact T
  cs : IsPreconnected S
  st : S ⊆ T
  sub : T ⊆ cylinder
  sep : Separated m S T
  clean : Clean S T
  first : LogOn (T ∩ rim) fun y => ratio (insideVec m b y) (outsideVec m b y)
  second : LogOn (S ∩ rim) fun x => ratio (outsideVec m x b) (insideVec m x b)

variable {m : ℝ} (B : Box m)

lemma Box.sb : B.S ⊆ cylinder := B.st.trans B.sub
lemma Box.ss : Separated m B.S B.S := fun x hx y hy => B.sep x hx y (B.st hy)
lemma Box.os (x : Space) (hx : x ∈ B.S) : Spin (sec m x B.b) (outsideVec m x B.b) :=
  out_spin (B.sb hx) B.br (B.ss x hx _ B.bs)
lemma Box.isp (y : Space) (hy : y ∈ B.T) : Spin (sec m B.b y) (insideVec m B.b y) :=
  in_spin B.br (B.sub hy) (B.sep B.b B.bs y hy)

structure Frame (m : ℝ) (s : Set Space) (x : Space) (a : Space → Spinor) : Prop where
  c : ContinuousOn a s
  sp : ∀ y ∈ s, Spin (sec m x y) (a y)
  edge : LogOn (s ∩ rim) fun y => ratio (a y) (outsideVec m x y)

lemma Box.initial : Frame m B.T B.b (insideVec m B.b) :=
  ⟨((in_cont m).comp (continuous_const.prodMk continuous_id)).continuousOn, B.isp, B.first⟩

lemma Box.compare {x : Space} (hx : x ∈ B.S) {a b : Space → Spinor}
    (ha : Frame m B.T x a) (hb : Frame m B.T x b) :
    LogOn B.S fun y => ratio (a y) (b y) := by
  refine B.clean _ (ratio_on (v := sec m x) ha.c hb.c hb.sp)
    (fun y hy => (ha.sp _ hy).ratio_ne (hb.sp _ hy) (B.sep _ hx _ hy)) ?_
  refine (ha.edge.div hb.edge).congr (fun y hy => ?_)
  exact (ha.sp _ hy.1).ratio_div (hb.sp _ hy.1)
    (out_spin (B.sb hx) hy.2 (B.sep _ hx _ hy.1)) (B.sep _ hx _ hy.1)

lemma Box.local_frame {x : Space} (hx : x ∈ B.S) {a : Space → Spinor}
    (h : Frame m B.T x a) :
    ∀ᶠ z in 𝓝[B.S] x, Frame m B.T z (fun y => project (sec m z y) (a y)) := by
  let V := {p : Space × Space | ‖sec m p.1 p.2 - sec m x p.2‖ < ‖sec m x p.2‖}
  have ct : Continuous fun p : Space × Space => sec m x p.2 :=
    (sec_cont m).comp (continuous_const.prodMk continuous_snd)
  have ov : IsOpen V := isOpen_lt (((sec_cont m).sub ct).norm) ct.norm
  have sv : ({x} : Set Space) ×ˢ B.T ⊆ V := by
    rintro ⟨w,y⟩ ⟨hw,hy⟩
    change w = x at hw
    subst w
    change ‖sec m x y - sec m x y‖ < ‖sec m x y‖
    simpa using norm_pos_iff.mpr (B.sep x hx y hy)
  obtain ⟨u,v,ou,_,xu,tv,uv⟩ := generalized_tube_lemma isCompact_singleton B.kt ov sv
  let G := fun p : Space × Space =>
    ratio (project (sec m p.1 p.2) (a p.2)) (outsideVec m p.1 p.2) /
    ratio (a p.2) (outsideVec m x p.2)
  have cg : ContinuousOn G (B.S ×ˢ (B.T ∩ rim)) := by
    have co : ContinuousOn (fun p : Space × Space => outsideVec m x p.2) (B.S ×ˢ (B.T ∩ rim)) :=
      ((out_cont m).comp (continuous_const.prodMk continuous_snd)).continuousOn
    have ca : ContinuousOn (fun p : Space × Space => a p.2) (B.S ×ˢ (B.T ∩ rim)) :=
      h.c.comp continuous_snd.continuousOn (fun _ hp => hp.2.1)
    refine (ratio_on (v := fun p : Space × Space => sec m p.1 p.2)
      (project_on (sec_cont m).continuousOn ca) (out_cont m).continuousOn
      (fun p hp => out_spin (B.sb hp.1) hp.2.2 (B.sep _ hp.1 _ hp.2.1))).div
      (ratio_on (v := fun p : Space × Space => sec m x p.2) ca co
        (fun p hp => out_spin (B.sb hx) hp.2.2 (B.sep _ hx _ hp.2.1))) ?_
    exact fun p hp => (h.sp _ hp.2.1).ratio_ne
      (out_spin (B.sb hx) hp.2.2 (B.sep _ hx _ hp.2.1)) (B.sep _ hx _ hp.2.1)
  have e : G ⁻¹' slitPlane ∈ 𝓝ˢ[B.S ×ˢ (B.T ∩ rim)] (({x} : Set Space) ×ˢ (B.T ∩ rim)) := by
    obtain ⟨v,hv,ev⟩ := continuousOn_iff'.mp cg slitPlane isOpen_slitPlane
    refine mem_nhdsSetWithin.mpr ⟨v,hv,?_,fun _ hp => (ev.symm.subset hp).1⟩
    rintro ⟨w,y⟩ ⟨hw,hy⟩
    change w = x at hw
    subst w
    refine (show (x,y) ∈ v ∩ (B.S ×ˢ (B.T ∩ rim)) from ?_).1
    apply ev.subset
    refine ⟨?_,hx,hy⟩
    change ratio (project (sec m x y) (a y)) (outsideVec m x y) / ratio (a y) (outsideVec m x y) ∈ slitPlane
    have o := out_spin (B.sb hx) hy.2 (B.sep _ hx _ hy.1)
    rw [(h.sp y hy.1).project_ratio o, mul_div_cancel_right₀ _ ((h.sp y hy.1).ratio_ne o (B.sep _ hx _ hy.1))]
    apply mem_slitPlane_iff.mpr
    left
    simp [nm_pos (B.sep _ hx _ hy.1)]
  obtain ⟨q,hq,eq⟩ := generalized_tube_lemma_left isCompact_singleton (B.kt.inter_right rim_closed) e
  rw [nhdsSetWithin_singleton] at hq
  filter_upwards [hq, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ou.mem_nhds (xu (mem_singleton x)))] with z hz hzs hzu
  refine ⟨project_on ((sec_cont m).comp (continuous_const.prodMk continuous_id)).continuousOn h.c,
    fun y hy => (h.sp _ hy).step (fun hna => na_of_lt
      (uv (show (z,y) ∈ u ×ˢ v from ⟨hzu,tv hy⟩)) hna.1 hna.2), ?_⟩
  have hg : LogOn (B.T ∩ rim) fun y => G (z,y) :=
    log_slit (cg.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hzs,hy⟩))
      fun y hy => eq (show (z,y) ∈ q ×ˢ (B.T ∩ rim) from ⟨hz,hy⟩)
  exact (hg.mul h.edge).congr fun y hy => div_mul_cancel₀ _
    ((h.sp y hy.1).ratio_ne (out_spin (B.sb hx) hy.2 (B.sep _ hx _ hy.1)) (B.sep _ hx _ hy.1))

end
end OMA.Tube
namespace OMA.Tube
open Set Topology Complex Filter OMA.H11 Metric
noncomputable section

variable {m : ℝ} (B : Box m)

lemma cylinder_convex : Convex ℝ cylinder := by
  have e : cylinder = closedBall (0 : ℂ) 5 ×ˢ (univ : Set ℝ) := by
    ext x
    simp [cylinder,mem_closedBall_zero_iff]
  rw [e]
  exact (convex_closedBall _ _).prod convex_univ

lemma Box.transport {c : Set Space} (cc : IsPreconnected c) (sc : c ⊆ cylinder)
    {x z : Space} (hx : x ∈ c) (hz : z ∈ c)
    (cl : ∀ a ∈ c, ∀ b ∈ B.T, ‖sec m a b - sec m x b‖ < ‖sec m x b‖)
    {v : Space → Spinor} (hv : Frame m B.T x v) :
    Frame m B.T z (fun y => project (sec m z y) (v y)) := by
  have ne (a : Space) (ha : a ∈ c) (b : Space) (hb : b ∈ B.T) : sec m a b ≠ 0 := by
    intro e
    have h := cl _ ha _ hb
    rw [e,zero_sub,norm_neg] at h
    exact lt_irrefl _ h
  have spin (a : Space) (ha : a ∈ c) (b : Space) (hb : b ∈ B.T) :
      Spin (sec m a b) (project (sec m a b) (v b)) :=
    (hv.sp _ hb).step (fun h => na_of_lt (cl _ ha _ hb) h.1 h.2)
  have ho (a : Space) (ha : a ∈ c) (b : Space) (hb : b ∈ B.T ∩ rim) :=
    out_spin (sc ha) hb.2 (ne _ ha _ hb.1)
  let F := fun p : Space × Space => ratio (project (sec m p.1 p.2) (v p.2)) (outsideVec m p.1 p.2)
  have cf : ContinuousOn F (c ×ˢ (B.T ∩ rim)) := by
    refine ratio_on (v := fun p => sec m p.1 p.2)
      (project_on (sec_cont m).continuousOn ?_) (out_cont m).continuousOn
      (fun p hp => ho _ hp.1 _ hp.2)
    exact hv.c.comp continuous_snd.continuousOn fun _ hp => hp.2.1
  refine ⟨project_on ((sec_cont m).comp (continuous_const.prodMk continuous_id)).continuousOn hv.c,
    spin _ hz, log_slice cc (B.kt.inter_right rim_closed) cf
    (fun p hp => (spin _ hp.1 _ hp.2.1).ratio_ne (ho _ hp.1 _ hp.2) (ne _ hp.1 _ hp.2.1)) hx hz ?_⟩
  have ct : Continuous fun y => nm (sec m x y) :=
    nm_cont.comp ((sec_cont m).comp (continuous_const.prodMk continuous_id))
  have lg : LogOn (B.T ∩ rim) fun y => 2 * (nm (sec m x y) : ℂ) := by
    apply log_slit (continuous_const.mul (continuous_ofReal.comp ct)).continuousOn
    intro y hy
    apply mem_slitPlane_iff.mpr
    left
    simp [nm_pos (ne _ hx y hy.1)]
  exact (lg.mul hv.edge).congr (fun y hy => ((hv.sp y hy.1).project_ratio (ho _ hx _ hy)).symm)

lemma Box.frame_exists {z : Space} (hz : z ∈ B.S) : ∃ a, Frame m B.T z a := by
  refine B.cs.induction₂' (fun x z => (∃ a, Frame m B.T x a) → (∃ a, Frame m B.T z a))
    (fun x hx => ?_) (fun _ _ _ _ _ _ a b => b ∘ a) B.bs hz ⟨_,B.initial⟩
  have csec : Continuous fun b => sec m x b :=
    (sec_cont m).comp (continuous_const.prodMk continuous_id)
  obtain ⟨y,hy,e⟩ := B.kt.exists_isMinOn ⟨B.b,B.st B.bs⟩ csec.norm.continuousOn
  let r := ‖sec m x y‖ / 4
  have hr : 0 < r := div_pos (norm_pos_iff.mpr (B.sep _ hx _ hy)) (by norm_num)
  let c := ball x r ∩ cylinder
  have cc := ((convex_ball x r).inter cylinder_convex).isPreconnected
  have xc : x ∈ c := ⟨mem_ball_self hr,B.sb hx⟩
  have cl (u : Space) (hu : u ∈ c) (v : Space) (hv : v ∈ c) (b : Space) (hb : b ∈ B.T) :
      ‖sec m v b - sec m u b‖ < ‖sec m u b‖ := by
    have h1 : ‖sec m x y‖ ≤ ‖sec m x b‖ := e hb
    have h2 := norm_sub_norm_le (sec m x b) (sec m u b)
    have h3 := norm_sub_le_norm_sub_add_norm_sub u x v
    have hu' := mem_ball.mp hu.1
    have hv' := mem_ball.mp hv.1
    rw [dist_eq_norm] at hu' hv'
    rw [norm_sub_rev x v] at h3
    rw [show sec m x b - sec m u b = u - x by unfold sec; abel] at h2
    rw [show sec m v b - sec m u b = u - v by unfold sec; abel]
    unfold r at hu' hv'
    linarith [norm_nonneg (sec m x y)]
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), self_mem_nhdsWithin] with a ha hsa
  have ac : a ∈ c := ⟨ha,B.sb hsa⟩
  exact ⟨fun ⟨_,h⟩ => ⟨_,B.transport cc inter_subset_right xc ac (cl _ xc) h⟩,
    fun ⟨_,h⟩ => ⟨_,B.transport cc inter_subset_right ac xc (cl _ ac) h⟩⟩

end
end OMA.Tube
namespace OMA.Tube
open Set Topology Complex Filter OMA.H11
noncomputable section

variable {m : ℝ} (B : Box m)

structure Gauge (K : Set Space) (a : Space × Space → Spinor) : Prop where
  sub : K ⊆ B.S
  c : ContinuousOn a (K ×ˢ B.S)
  sp : ∀ x ∈ K, ∀ y ∈ B.S, Spin (sec m x y) (a (x,y))
  norm : ∀ x ∈ K, a (x,B.b) = outsideVec m x B.b
  ok : ∀ x ∈ K, ∀ v, Frame m B.T x v → LogOn B.S fun y => ratio (a (x,y)) (v y)

variable {B} {K L : Set Space} {a b : Space × Space → Spinor}

lemma Gauge.mono (h : Gauge B K a) (hl : L ⊆ K) : Gauge B L a :=
  ⟨hl.trans h.sub,h.c.mono (prod_mono_left hl),fun x hx => h.sp x (hl hx),
    fun x hx => h.norm x (hl hx),fun x hx => h.ok x (hl hx)⟩

lemma Gauge.compare (ha : Gauge B K a) (hb : Gauge B L b) :
    LogOn ((K ∩ L) ×ˢ B.S) fun p => ratio (a p) (b p) := by
  have h1 := ha.mono (inter_subset_left (t := L))
  have h2 := hb.mono (inter_subset_right (s := K))
  refine log_prod B.ks B.cs
    (ratio_on (v := fun p : Space × Space => sec m p.1 p.2)
      h1.c h2.c (fun p hp => h2.sp _ hp.1 _ hp.2))
    (fun p hp => (h1.sp _ hp.1 _ hp.2).ratio_ne (h2.sp _ hp.1 _ hp.2)
      (B.ss _ (h1.sub hp.1) _ hp.2))
    (fun x hx => ?_) B.bs ?_
  · obtain ⟨v,hv⟩ := B.frame_exists (h1.sub hx)
    exact ((h1.ok x hx v hv).div (h2.ok x hx v hv)).congr fun y hy =>
      (h1.sp _ hx _ hy).ratio_div (h2.sp _ hx _ hy) (hv.sp _ (B.st hy)) (B.ss _ (h1.sub hx) _ hy)
  · apply log_one.congr
    intro x hx
    simp only [h1.norm _ hx, h2.norm _ hx, (B.os x (h1.sub hx)).ratio_self]

lemma Gauge.adjust (ha : Gauge B K a) {l : Space × Space → ℂ} (cl : Continuous l) :
    Gauge B K (fun p => exp (l p - l (p.1,B.b)) • a p) := by
  have ct : Continuous (fun p : Space × Space => exp (l p - l (p.1,B.b))) := by fun_prop
  refine ⟨ha.sub,ct.continuousOn.smul ha.c,
    fun x hx y hy => (ha.sp x hx y hy).scale (exp_ne_zero _), fun x hx => ?_,fun x hx v hv => ?_⟩
  · simp [ha.norm x hx]
  have hd : LogOn B.S (fun y => exp (l (x,y) - l (x,B.b))) :=
    ⟨_, ((cl.comp (continuous_const.prodMk continuous_id)).sub continuous_const).continuousOn,
      fun _ _ => rfl⟩
  refine (hd.mul (ha.ok x hx v hv)).congr (fun y hy => ?_)
  symm
  apply (hv.sp y (B.st hy)).ratio_eq
  rw [mul_smul,(ha.sp x hx y hy).ratio_smul (hv.sp y (B.st hy)) (B.ss _ (ha.sub hx) _ hy)]

lemma Gauge.glue (ha : Gauge B K a) (hb : Gauge B L b) (ck : IsClosed K) (cl : IsClosed L) :
    ∃ c, Gauge B (K ∪ L) c := by
  classical
  obtain ⟨l,hl,le⟩ := ha.compare hb
  obtain ⟨u,cu,eu⟩ := ext_closed ((ck.inter cl).prod B.ks.isClosed) hl
  let d := fun p : Space × Space => exp (u p - u (p.1,B.b)) • b p
  have hd : Gauge B L d := hb.adjust cu
  have e (x : Space) (hx : x ∈ K ∩ L) (y : Space) (hy : y ∈ B.S) :
      d (x,y) = a (x,y) := by
    have e0 : exp (u (x,B.b)) = 1 := by
      rw [eu (show (x,B.b) ∈ (K ∩ L) ×ˢ B.S from ⟨hx,B.bs⟩), le _ ⟨hx,B.bs⟩]
      simp only [ha.norm x hx.1,hb.norm x hx.2,(B.os _ (ha.sub hx.1)).ratio_self]
    change exp (u (x,y) - u (x,B.b)) • b (x,y) = _
    rw [exp_sub,e0,div_one,eu (show (x,y) ∈ (K ∩ L) ×ˢ B.S from ⟨hx,hy⟩), le _ ⟨hx,hy⟩]
    exact (ha.sp _ hx.1 _ hy).ratio_smul (hb.sp _ hx.2 _ hy) (B.ss _ (ha.sub hx.1) _ hy)
  let c := fun p : Space × Space => if p.1 ∈ K then a p else d p
  have ek : EqOn c a (K ×ˢ B.S) := fun p hp => if_pos hp.1
  have el : EqOn c d (L ×ˢ B.S) := by
    intro p hp
    dsimp only [c]
    split_ifs with h
    · exact (e p.1 ⟨h,hp.1⟩ p.2 hp.2).symm
    · rfl
  refine ⟨c,union_subset ha.sub hb.sub,?_,fun x hx y hy => ?_,fun x hx => ?_,fun x hx v hv => ?_⟩
  · rw [union_prod]
    exact (ha.c.congr ek).union_of_isClosed (hd.c.congr el) (ck.prod B.ks.isClosed)
      (cl.prod B.ks.isClosed)
  · rcases hx with h|h
    · rw [ek (show (x,y) ∈ K ×ˢ B.S from ⟨h,hy⟩)]; exact ha.sp x h y hy
    · rw [el (show (x,y) ∈ L ×ˢ B.S from ⟨h,hy⟩)]; exact hd.sp x h y hy
  · rcases hx with h|h
    · exact (ek (show (x,B.b) ∈ K ×ˢ B.S from ⟨h,B.bs⟩)).trans (ha.norm _ h)
    · exact (el (show (x,B.b) ∈ L ×ˢ B.S from ⟨h,B.bs⟩)).trans (hd.norm _ h)
  · rcases hx with h|h
    · exact (ha.ok x h v hv).congr fun y hy =>
        congrArg (fun p => ratio p (v y)) (ek (show (x,y) ∈ K ×ˢ B.S from ⟨h,hy⟩)).symm
    · exact (hd.ok x h v hv).congr fun y hy =>
        congrArg (fun p => ratio p (v y)) (el (show (x,y) ∈ L ×ˢ B.S from ⟨h,hy⟩)).symm

variable (B)

lemma Box.gauge : ∃ a, Gauge B B.S a := by
  classical
  have h : ∃ K, B.S ⊆ K ∧ IsClosed K ∧ ∃ a, Gauge B K a := by
    apply B.ks.induction_on (p := fun U => ∃ K, U ⊆ K ∧ IsClosed K ∧ ∃ a, Gauge B K a)
    · refine ⟨∅,subset_rfl,isClosed_empty,fun _ => 0,empty_subset _,continuousOn_const,?_,?_,?_⟩ <;> simp
    · rintro i j hij ⟨K,hk,c,e⟩
      exact ⟨K,hij.trans hk,c,e⟩
    · rintro i j ⟨K,hk,ck,a,ha⟩ ⟨L,hl,cl,b,hb⟩
      exact ⟨K ∪ L,union_subset_union hk hl,ck.union cl,ha.glue hb ck cl⟩
    intro x hx
    obtain ⟨v,hv⟩ := B.frame_exists hx
    obtain ⟨K,hk,ck,sk⟩ := exists_mem_nhds_isClosed_subset
      (show {z | Frame m B.T z (fun y => project (sec m z y) (v y)) ∨ z ∉ B.S} ∈ 𝓝 x by
        have h := B.local_frame hx hv
        rw [eventually_nhdsWithin_iff] at h
        filter_upwards [h] with z hz
        exact or_iff_not_imp_right.mpr fun hn => hz (not_not.mp hn))
    let V := K ∩ B.S
    have hf (z : Space) (hz : z ∈ V) : Frame m B.T z (fun y => project (sec m z y) (v y)) :=
      (sk hz.1).resolve_right (not_not.mpr hz.2)
    let A := fun p : Space × Space => project (sec m p.1 p.2) (v p.2)
    have ca : ContinuousOn A (V ×ˢ B.S) :=
      project_on (sec_cont m).continuousOn (hv.c.comp continuous_snd.continuousOn (fun _ h => B.st h.2))
    let c := fun z : Space => ratio (outsideVec m z B.b) (A (z,B.b))
    have cc : ContinuousOn c V := ratio_on (v := fun z => sec m z B.b)
      ((out_cont m).comp (continuous_id.prodMk continuous_const)).continuousOn
      (ca.comp (continuous_id.prodMk continuous_const).continuousOn (fun z hz => ⟨hz,B.bs⟩))
      (fun z hz => (hf z hz).sp _ (B.st B.bs))
    have cn (z : Space) (hz : z ∈ V) : c z ≠ 0 :=
      (B.os z hz.2).ratio_ne ((hf z hz).sp _ (B.st B.bs)) (B.ss z hz.2 _ B.bs)
    refine ⟨V,inter_mem (mem_nhdsWithin_of_mem_nhds hk) self_mem_nhdsWithin,
      V,subset_rfl,ck.inter B.ks.isClosed,fun p => c p.1 • A p,inter_subset_right,
      (cc.comp continuous_fst.continuousOn (fun p hp => hp.1)).smul ca,fun z hz y hy =>
      ((hf z hz).sp _ (B.st hy)).scale (cn z hz),fun z hz => ?_,fun z hz u hu => ?_⟩
    · exact (B.os z hz.2).ratio_smul ((hf z hz).sp _ (B.st B.bs)) (B.ss z hz.2 _ B.bs)
    · refine ((log_const (cn z hz)).mul (B.compare hz.2 (hf z hz) hu)).congr fun y hy => ?_
      symm
      apply (hu.sp _ (B.st hy)).ratio_eq
      rw [mul_smul, ((hf z hz).sp _ (B.st hy)).ratio_smul (hu.sp _ (B.st hy)) (B.ss _ hz.2 _ hy)]
  obtain ⟨K,hk,_,a,ha⟩ := h
  exact ⟨a, ha.mono hk⟩
end
end OMA.Tube

namespace OMA.Tube
open Set Topology Complex Filter OMA.H11
noncomputable section

variable {m : ℝ} {B : Box m} {a : Space × Space → Spinor} (h : Gauge B B.S a)

def ri (m : ℝ) (a : Space × Space → Spinor) (p : Space × Space) :=
  ratio (a p) (insideVec m p.1 p.2)

def ro (m : ℝ) (a : Space × Space → Spinor) (p : Space × Space) :=
  ratio (a p) (outsideVec m p.1 p.2)

lemma vec_up (m : ℝ) (x y : Space) :
    insideVec m (up x) (up y) = insideVec m x y ∧ outsideVec m (up x) (up y) = outsideVec m x y := by
  simp only [insideVec,outsideVec,sec_up]
  simp [up,move]

include h
lemma Gauge.ci : ContinuousOn (ri m a) ((B.S ∩ rim) ×ˢ B.S) :=
  ratio_on (v := fun p => sec m p.1 p.2)
    (h.c.mono (prod_mono_left inter_subset_left)) (in_cont m).continuousOn
    (fun p hp => in_spin hp.1.2 (B.sb hp.2) (B.ss _ hp.1.1 _ hp.2))

lemma Gauge.co : ContinuousOn (ro m a) (B.S ×ˢ (B.S ∩ rim)) :=
  ratio_on (v := fun p => sec m p.1 p.2)
    (h.c.mono (prod_mono_right inter_subset_left)) (out_cont m).continuousOn
    (fun p hp => out_spin (B.sb hp.1) hp.2.2 (B.ss _ hp.1 _ hp.2.1))

lemma Gauge.ni (p : Space × Space) (hp : p ∈ (B.S ∩ rim) ×ˢ B.S) : ri m a p ≠ 0 :=
  (h.sp _ hp.1.1 _ hp.2).ratio_ne (in_spin hp.1.2 (B.sb hp.2) (B.ss _ hp.1.1 _ hp.2))
    (B.ss _ hp.1.1 _ hp.2)

lemma Gauge.no (p : Space × Space) (hp : p ∈ B.S ×ˢ (B.S ∩ rim)) : ro m a p ≠ 0 :=
  (h.sp _ hp.1 _ hp.2.1).ratio_ne (out_spin (B.sb hp.1) hp.2.2 (B.ss _ hp.1 _ hp.2.1))
    (B.ss _ hp.1 _ hp.2.1)

lemma Gauge.horiz {y : Space} (hy : y ∈ B.S) :
    LogOn (B.S ∩ rim) fun x => ri m a (x,y) := by
  refine log_slice (F := fun p : Space × Space => ri m a (p.2,p.1)) B.cs
    (B.ks.inter_right rim_closed) (h.ci.comp continuous_swap.continuousOn
      (fun _ hp => ⟨hp.2,hp.1⟩)) (fun p hp => h.ni _ ⟨hp.2,hp.1⟩) B.bs hy ?_
  exact B.second.congr (fun x hx => by simp only [ri,h.norm x hx.1])

lemma Gauge.vert {x : Space} (hx : x ∈ B.S) :
    LogOn (B.S ∩ rim) fun y => ro m a (x,y) := by
  refine log_slice B.cs (B.ks.inter_right rim_closed) h.co h.no B.bs hx ?_
  have l := (h.ok _ B.bs _ B.initial).mono (inter_subset_left (s := B.S) (t := rim))
  refine (l.mul (B.first.mono (inter_subset_inter B.st subset_rfl))).congr (fun y hy => ?_)
  exact (h.sp _ B.bs _ hy.1).ratio_mul (B.isp y (B.st hy.1))
    (out_spin (B.sb B.bs) hy.2 (B.ss _ B.bs _ hy.1)) (B.ss _ B.bs _ hy.1)

lemma Gauge.diag_rim {D : Set Space} (kd : IsCompact D) (ds : D ⊆ B.S)
    (v : Space → Space) (cv : Continuous v) (vs : MapsTo v D B.S)
    (vr : MapsTo v rim rim) (vz : ∀ x, 0 < (sec m x (v x)).2) :
    LogOn (D ∩ rim) fun x => ri m a (x,v x) := by
  refine log_components (kd.inter_right rim_closed)
    (h.ci.comp (continuous_id.prodMk cv).continuousOn (fun x hx => ⟨⟨ds hx.1,hx.2⟩,vs hx.1⟩))
    (fun x hx => h.ni _ ⟨⟨ds hx.1,hx.2⟩,vs hx.1⟩) ?_
  intro K hk kc kp
  have hK (x : Space) (hx : x ∈ K) : x ∈ B.S ∩ rim := ⟨ds (hk hx).1,(hk hx).2⟩
  have vK (x : Space) (hx : x ∈ K) : v x ∈ B.S ∩ rim := ⟨vs (hk hx).1,vr (hk hx).2⟩
  obtain ⟨b,hb,minb⟩ := kc.exists_isMinOn kp.nonempty continuous_snd.continuousOn
  let F := fun p : Space × Space => ri m a (p.1,v p.2)
  have cf : ContinuousOn F (K ×ˢ K) :=
    h.ci.comp (continuous_fst.prodMk (cv.comp continuous_snd)).continuousOn
      (fun p hp => ⟨hK _ hp.1,(vK _ hp.2).1⟩)
  have fnz : ∀ p ∈ K ×ˢ K, F p ≠ 0 := fun _ hp => h.ni _ ⟨hK _ hp.1,(vK _ hp.2).1⟩
  have lo : LogOn K fun y => ro m a (b,v y) :=
    (h.vert (hK _ hb).1).comp cv.continuousOn (fun _ hy => vK _ hy)
  have lv : LogOn K fun y => F (b,y) := by
    refine spin_sec (a := fun _ => b) (b := v) (p := fun y => a (b,v y))
      (fun y hy => h.sp _ (hK _ hb).1 _ (vK _ hy).1)
      (fun y hy => B.ss _ (hK _ hb).1 _ (vK _ hy).1)
      (fun _ _ => (hK _ hb).2) (fun y hy => (vK _ hy).2)
      (h.c.comp (continuous_const.prodMk cv).continuousOn (fun _ hy => ⟨(hK _ hb).1,(vK _ hy).1⟩))
      continuousOn_const cv.continuousOn (fun y hy => ?_) lo
    have he : b.2 ≤ y.2 := minb hy
    have hzy := vz y
    simp only [sec,move,Prod.snd_add,Prod.snd_sub] at hzy ⊢
    linarith
  have lh : LogOn K fun x => F (x,b) :=
    (h.horiz (vK _ hb).1).mono (fun x hx => hK x hx)
  have hm := log_prod kc kp.isPreconnected cf fnz
    (fun x hx => log_slice kp.isPreconnected kc cf fnz hb hx lv) hb lh
  exact hm.comp (continuous_id.prodMk continuous_id).continuousOn (fun _ hx => ⟨hx,hx⟩)

end
end OMA.Tube

namespace OMA.Tube
open Set Topology Complex Filter OMA.H11
noncomputable section

variable {m : ℝ} {B : Box m} {a : Space × Space → Spinor}

structure Strip (B : Box m) where
  D : Set Space
  C : Set Space
  A : Set Space
  ds : D ⊆ B.S
  us : MapsTo up D B.S
  cd : C ⊆ D
  ac : A ⊆ C
  ar : A ⊆ rim
  ba : B.b ∈ A
  ua : up B.b ∈ A
  kd : IsCompact D
  kc : IsCompact C
  cc : IsPreconnected C
  pa : IsPreconnected A
  clean : Clean C D

def changeRatio (a : Space × Space → Spinor) (p : Space × Space) :=
  ratio (a (up p.1, up p.2)) (a p)

variable (W : Strip B)
lemma Strip.cs : W.C ⊆ B.S := W.cd.trans W.ds
lemma Strip.cu : MapsTo up W.C B.S := fun _ hx => W.us (W.cd hx)
lemma Strip.bc : B.b ∈ W.C := W.ac W.ba
lemma Strip.asr : W.A ⊆ B.S ∩ rim := fun _ hx => ⟨W.cs (W.ac hx),W.ar hx⟩

variable (h : Gauge B B.S a)
include h

lemma Gauge.spu {x y : Space} (hx : up x ∈ B.S) (hy : up y ∈ B.S) :
    Spin (sec m x y) (a (up x,up y)) := by
  rw [← sec_up]
  exact h.sp _ hx _ hy

lemma Gauge.change_ne (p : Space × Space) (hp : p ∈ W.C ×ˢ W.C) : changeRatio a p ≠ 0 :=
  (h.spu (W.cu hp.1) (W.cu hp.2)).ratio_ne (h.sp _ (W.cs hp.1) _ (W.cs hp.2))
    (B.ss _ (W.cs hp.1) _ (W.cs hp.2))

lemma Gauge.alongA : LogOn (W.A ×ˢ B.S) (ri m a) := by
  have sub : W.A ×ˢ B.S ⊆ (B.S ∩ rim) ×ˢ B.S := prod_mono_left W.asr
  refine log_prod B.ks B.cs (h.ci.mono sub) (fun p hp => h.ni p (sub hp))
    (fun x hx => log_slice W.pa B.ks (h.ci.mono sub) (fun p hp => h.ni p (sub hp))
      W.ba hx (h.ok B.b B.bs _ B.initial)) B.bs ?_
  exact (h.horiz B.bs).mono W.asr

include W in
lemma Gauge.outEnd : LogOn B.S (fun x => ro m a (x,up B.b)) := by
  refine log_slice (F := fun p : Space × Space => ro m a (p.2,p.1))
    W.pa B.ks (h.co.comp continuous_swap.continuousOn
      (fun p hp => ⟨hp.2,W.asr hp.1⟩)) (fun p hp => h.no _ ⟨hp.2,W.asr hp.1⟩)
      W.ba W.ua ?_
  exact log_one.congr (fun x hx => by simp only [ro,h.norm x hx,(B.os x hx).ratio_self])

lemma Gauge.change_log : LogOn (W.C ×ˢ W.C) (changeRatio a) := by
  have cu : ContinuousOn (changeRatio a) (W.C ×ˢ W.C) :=
    ratio_on (v := fun p => sec m p.1 p.2)
      (h.c.comp ((up_cont.comp continuous_fst).prodMk (up_cont.comp continuous_snd)).continuousOn
        (fun p hp => ⟨W.cu hp.1,W.cu hp.2⟩))
      (h.c.mono (prod_mono W.cs W.cs))
      (fun p hp => h.sp _ (W.cs hp.1) _ (W.cs hp.2))
  have cn := h.change_ne W
  refine log_prod W.kc W.cc cu cn (fun x hx => log_slice W.cc W.kc cu cn W.bc hx ?_) W.bc ?_
  · have L := h.alongA W
    have L1 := L.comp (a := fun y => (up B.b,up y)) (u := W.C)
      (continuous_const.prodMk up_cont).continuousOn (fun y hy => ⟨W.ua,W.cu hy⟩)
    have L2 := L.comp (a := fun y => (B.b,y)) (u := W.C)
      (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨W.ba,W.cs hy⟩)
    refine (L1.div L2).congr fun y hy => ?_
    simp only [ri,changeRatio,(vec_up m _ _).1]
    exact (h.spu (W.cu W.bc) (W.cu hy)).ratio_div (h.sp _ B.bs _ (W.cs hy))
      (B.isp _ (B.st (W.cs hy))) (B.ss _ B.bs _ (W.cs hy))
  · refine ((h.outEnd W).comp up_cont.continuousOn W.cu).congr fun x hx => ?_
    simp only [ro, changeRatio, (vec_up m _ _).2, h.norm x (W.cs hx)]

lemma Gauge.phase {v : Space → Space} (cv : Continuous v) (vs : MapsTo v W.D B.S)
    (vr : MapsTo v rim rim) {d : ℝ} (hd : 0 < d) (e : ∀ x, sec m x (v x) = (0,d)) :
    LogOn W.C (fun x => (a (x,v x)).1) := by
  have vz : ∀ x, 0 < (sec m x (v x)).2 := fun x => by simpa [e] using hd
  refine W.clean _ (h.c.comp (continuous_id.prodMk cv).continuousOn
    (fun x hx => ⟨W.ds hx,vs hx⟩)).fst
    (fun x hx => (h.sp x (W.ds hx) _ (vs hx)).first_ne (vz x)) ?_
  have l := h.diag_rim W.kd W.ds v cv vs vr vz
  have hn : (2:ℂ) * d ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hd.ne')
  refine (l.mul (log_const hn)).congr fun x hx => ?_
  have hi := in_spin hx.2 (B.sb (vs hx.1)) (B.ss _ (W.ds hx.1) _ (vs hx.1))
  rw [← in_vertical hd (e x)]
  exact (h.sp x (W.ds hx.1) _ (vs hx.1)).ratio_first hi (B.ss _ (W.ds hx.1) _ (vs hx.1))

omit h in
lemma sec_self (m : ℝ) (x : Space) : sec m x x = (0,m) := by unfold sec move; abel
omit h in
lemma sec_step (m : ℝ) (x : Space) : sec m x (up x) = (0,m+1) := by
  apply Prod.ext <;> simp [sec,move,up] <;> ring

lemma Gauge.identity (hm : 0 < m) {P L : Space → ℂ} {Q : Space × Space → ℂ}
    (pc : ContinuousOn P W.C) (lc : ContinuousOn L W.C) (qc : ContinuousOn Q (W.C ×ˢ W.C))
    (pe : ∀ x ∈ W.C, exp (P x) = (a (x,x)).1)
    (le : ∀ x ∈ W.C, exp (L x) = (a (x,up x)).1)
    (qe : ∀ p ∈ W.C ×ˢ W.C, exp (Q p) = changeRatio a p)
    {E : Set Space} (ce : IsPreconnected E) (ec : E ⊆ W.C) (eu : MapsTo up E W.C)
    {x : Space} (hx : x ∈ E) (be : B.b ∈ E) :
    L (up x) - L x - Q (x,up x) = P (up x) - P x - Q (x,x) := by
  have hm1 : 0 < m + 1 := by linarith
  let di := fun z => P (up z) - P z - Q (z,z)
  let dj := fun z => L (up z) - L z - Q (z,up z)
  have ci : ContinuousOn di E := ((pc.comp up_cont.continuousOn eu).sub (pc.mono ec)).sub
    (qc.comp (continuous_id.prodMk continuous_id).continuousOn (fun z hz => ⟨ec hz,ec hz⟩))
  have cj : ContinuousOn dj E := ((lc.comp up_cont.continuousOn eu).sub (lc.mono ec)).sub
    (qc.comp (continuous_id.prodMk up_cont).continuousOn (fun z hz => ⟨ec hz,eu hz⟩))
  have z (u v : Space) (hu : u ∈ W.C) (hv : v ∈ W.C) (hp : 0 < (sec m u v).2) :
      (a (up u,up v)).1 / (a (u,v)).1 / exp (Q (u,v)) = 1 := by
    rw [qe _ ⟨hu,hv⟩,changeRatio,(h.spu (W.cu hu) (W.cu hv)).ratio_fst_div
      (h.sp _ (W.cs hu) _ (W.cs hv)) hp]
    exact div_self (div_ne_zero ((h.spu (W.cu hu) (W.cu hv)).first_ne hp)
      ((h.sp _ (W.cs hu) _ (W.cs hv)).first_ne hp))
  have ei : ∀ u ∈ E, exp (di u) = 1 := fun u hu => by
    unfold di; rw [exp_sub,exp_sub,pe _ (eu hu),pe _ (ec hu)]
    exact z u u (ec hu) (ec hu) (by simpa [sec_self] using hm)
  have ej : ∀ u ∈ E, exp (dj u) = 1 := fun u hu => by
    unfold dj; rw [exp_sub,exp_sub,le _ (eu hu),le _ (ec hu)]
    exact z u (up u) (ec hu) (eu hu) (by simpa [sec_step] using hm1)
  change dj x = di x
  rw [log_unique_const ce cj ej hx be, log_unique_const ce ci ei hx be]
  obtain ⟨J,jc,je⟩ := h.alongA W
  have p (u : Space) (hu : u ∈ W.A) :
      exp (P u - J (u,u)) = 2 * (m : ℂ) := by
    rw [exp_sub,pe u (W.ac hu),je _ ⟨hu,W.cs (W.ac hu)⟩,ri, ← in_vertical hm (sec_self m u)]
    have hi := B.ss _ (W.cs (W.ac hu)) _ (W.cs (W.ac hu))
    have ho := in_spin (W.ar hu) (B.sb (W.cs (W.ac hu))) hi
    have hv := h.sp _ (W.cs (W.ac hu)) _ (W.cs (W.ac hu))
    exact (div_eq_iff (hv.ratio_ne ho hi)).mpr ((hv.ratio_first ho hi).symm.trans (mul_comm _ _))
  have l (u : Space) (hu : u ∈ W.A) :
      exp (L u - J (u,up u)) = 2 * ((m + 1 : ℝ) : ℂ) := by
    rw [exp_sub,le u (W.ac hu),je _ ⟨hu,W.cu (W.ac hu)⟩,ri, ← in_vertical hm1 (sec_step m u)]
    have hi := B.ss _ (W.cs (W.ac hu)) _ (W.cu (W.ac hu))
    have ho := in_spin (W.ar hu) (B.sb (W.cu (W.ac hu))) hi
    have hv := h.sp _ (W.cs (W.ac hu)) _ (W.cu (W.ac hu))
    exact (div_eq_iff (hv.ratio_ne ho hi)).mpr ((hv.ratio_first ho hi).symm.trans (mul_comm _ _))
  have q (u : Space) (hu : u ∈ W.A) : exp (Q (B.b,u) - (J (up B.b,up u) - J (B.b,u))) = 1 := by
    rw [exp_sub,exp_sub,qe _ ⟨W.bc,W.ac hu⟩,je _ ⟨W.ua,W.cu (W.ac hu)⟩,
      je _ ⟨W.ba,W.cs (W.ac hu)⟩,ri,ri,(vec_up _ _ _).1]
    have hv := h.sp _ B.bs _ (W.cs (W.ac hu))
    have hn := B.ss _ B.bs _ (W.cs (W.ac hu))
    rw [(h.spu (W.cu W.bc) (W.cu (W.ac hu))).ratio_div hv (B.isp _ (B.st (W.cs (W.ac hu)))) hn]
    exact div_self (h.change_ne W (B.b,u) ⟨W.bc,W.ac hu⟩)
  have eqs : ∀ {f : Space → ℂ}, ContinuousOn f W.A → (∀ u ∈ W.A, exp (f u) = exp (f B.b)) →
      f (up B.b) = f B.b := by
    intro f cf he
    exact log_unique W.pa cf continuousOn_const he W.ba W.ua rfl
  have p1 := eqs (f := fun u => P u - J (u,u)) ((pc.mono W.ac).sub
    (jc.comp (continuous_id.prodMk continuous_id).continuousOn (fun u hu => ⟨hu,W.cs (W.ac hu)⟩)))
    (fun u hu => (p _ hu).trans (p _ W.ba).symm)
  have l1 := eqs (f := fun u => L u - J (u,up u)) ((lc.mono W.ac).sub
    (jc.comp (continuous_id.prodMk up_cont).continuousOn (fun u hu => ⟨hu,W.cu (W.ac hu)⟩)))
    (fun u hu => (l _ hu).trans (l _ W.ba).symm)
  have q1 := eqs (f := fun u => Q (B.b,u) - (J (up B.b,up u) - J (B.b,u)))
    ((qc.comp (continuous_const.prodMk continuous_id).continuousOn (fun u hu => ⟨W.bc,W.ac hu⟩)).sub
      ((jc.comp (continuous_const.prodMk up_cont).continuousOn (fun u hu => ⟨W.ua,W.cu (W.ac hu)⟩)).sub
        (jc.comp (continuous_const.prodMk continuous_id).continuousOn (fun u hu => ⟨W.ba,W.cs (W.ac hu)⟩))))
    (fun u hu => (q _ hu).trans (q _ W.ba).symm)
  dsimp only [dj,di] at *
  linear_combination l1 - p1 - q1

end
end OMA.Tube
namespace OMA.Tube
open Set Topology Complex Filter OMA.H11
noncomputable section

def unit : Set ℝ := Icc 0 1
lemma zunit : (0 : ℝ) ∈ unit := ⟨le_rfl,zero_le_one⟩
lemma ounit : (1 : ℝ) ∈ unit := ⟨zero_le_one,le_rfl⟩

structure Corridor (m : ℕ) (g : ℝ → Space) where
  B : Box m
  W : Strip B
  E : Set Space
  pc : IsPreconnected E
  ec : E ⊆ W.C
  eu : MapsTo up E W.C
  be : B.b ∈ E
  ge : g 0 ∈ E
  gc : MapsTo g unit W.C

variable {m : ℕ} {g : ℝ → Space} (H : Corridor m g)

lemma Corridor.sum (hp : ∀ s, g (s + 1) = g s + (0,1)) {s t : ℝ} (hs : s ∈ unit) (ht : t ∈ unit) :
    g (s + t) ∈ H.B.S := by
  by_cases e : s+t ≤ 1
  · exact H.W.cs (H.gc (show s+t ∈ unit from ⟨add_nonneg hs.1 ht.1,e⟩))
  · have h : s+t-1 ∈ unit := ⟨by linarith, by linarith [hs.2, ht.2]⟩
    have y := H.W.cu (H.gc h)
    unfold up move at y
    rwa [← hp, sub_add_cancel] at y

lemma Corridor.diff (hp : ∀ s, g (s+1) = g s + (0,1)) (s : ℝ) {t : ℝ} (ht : t ∈ unit) :
    dif m g (s,m+t) = sec m (g s) (g (s+t)) := by
  simp only [dif,clamp_of_mem (show (m:ℝ) ≤ m+t by linarith [ht.1])
    (show (m:ℝ)+t ≤ m+1 by linarith [ht.2]),sec,move]
  rw [show s+((m:ℝ)+t) = s+t+m by ring,add_nat hp]

include H in
lemma Corridor.good (cg : Continuous g) (hp : ∀ s, g (s + 1) = g s + (0,1)) : Good m g := by
  refine ⟨cg,hp,fun s x hx hx' e => ?_⟩
  let t := x-m
  have ht : t ∈ unit := ⟨by unfold t; linarith, by unfold t; linarith⟩
  have hper : Function.Periodic (fun a => g (a+x) - g a) 1 := fun a => by
    change g (a+1+x) - g (a+1) = g (a+x) - g a
    rw [add_right_comm,hp,hp]
    abel
  have he := (hper.int_mul ⌊s⌋) (Int.fract s)
  simp only [mul_one,Int.fract_add_floor,e,sub_self] at he
  have hf : Int.fract s ∈ unit := ⟨Int.fract_nonneg _ ,(Int.fract_lt_one _).le⟩
  have hs := H.B.ss _ (H.W.cs (H.gc hf)) _ (H.sum hp hf ht)
  apply hs
  rw [← Corridor.diff (m := m) hp _ ht, dif, show (m:ℝ)+t = x by unfold t; ring, clamp_of_mem hx hx']
  exact he.symm

lemma wind_on_unit {f L : ℝ → ℂ} {n : ℤ} (h : IsWind f n)
    (hc : ContinuousOn L unit) (he : ∀ s ∈ unit, exp (L s) = f s) :
    L 1 - L 0 = n * (2 * Real.pi * Complex.I) := by
  obtain ⟨l,lc,le,lp⟩ := h
  have c := log_unique_const (show IsPreconnected unit from isPreconnected_Icc)
    (hc.sub lc.continuousOn) (fun s hs => by
      simp only [Pi.sub_apply,exp_sub,he _ hs,le,div_self (exp_ne_zero _)]) ounit zunit
  simp only [Pi.sub_apply] at c
  have hh := lp 0
  rw [zero_add] at hh
  linear_combination c + hh

set_option maxHeartbeats 1200000 in
include H in
lemma Corridor.zero (hm : 1 ≤ m) (cg : Continuous g) (hp : ∀ s, g (s + 1) = g s + (0,1)) :
    w m g = 0 := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (0:ℝ) < m+1 := by linarith
  obtain ⟨a,h⟩ := H.B.gauge
  obtain ⟨P,pc,pe⟩ := h.phase H.W continuous_id H.W.ds (mapsTo_id _) hm0 (sec_self _)
  obtain ⟨L,lc,le⟩ := h.phase H.W up_cont H.W.us (fun _ hx => up_rim hx) hm1 (sec_step _)
  obtain ⟨Q,qc,qe⟩ := h.change_log H.W
  have key := h.identity H.W hm0 pc lc qc pe le qe H.pc H.ec H.eu H.ge H.be
  have hg := H.good cg hp
  obtain ⟨A,B,p,ha,hw,hw'⟩ := isW_w hm hg
  let D := unit ×ˢ unit
  let d := fun z : ℝ × ℝ => sec m (g z.1) (g (z.1+z.2))
  let V := fun z : ℝ × ℝ => (A (z.1,(m:ℝ)+z.2),B (z.1,(m:ℝ)+z.2))
  let U := fun z : ℝ × ℝ => a (g z.1,g (z.1+z.2))
  have sp (z : ℝ × ℝ) (hz : z ∈ D) : Spin (d z) (V z) := by
    unfold d
    rw [← Corridor.diff (m := m) hp _ hz.2]
    exact ⟨ha.ne _,ha.e1 _,ha.e2 _⟩
  have su (z : ℝ × ℝ) (hz : z ∈ D) : Spin (d z) (U z) :=
    h.sp _ (H.W.cs (H.gc hz.1)) _ (H.sum hp hz.1 hz.2)
  have dn (z : ℝ × ℝ) (hz : z ∈ D) : d z ≠ 0 :=
    H.B.ss _ (H.W.cs (H.gc hz.1)) _ (H.sum hp hz.1 hz.2)
  have cu : ContinuousOn U D :=
    h.c.comp ((cg.comp continuous_fst).prodMk (cg.comp (continuous_fst.add continuous_snd))).continuousOn
      (fun _ hz => ⟨H.W.cs (H.gc hz.1),H.sum hp hz.1 hz.2⟩)
  have cv : Continuous V :=
    (ha.ca.prodMk ha.cb).comp (continuous_fst.prodMk (continuous_const.add continuous_snd))
  have conv : Convex ℝ D := (convex_Icc _ _).prod (convex_Icc _ _)
  haveI : ContractibleSpace D := conv.contractibleSpace ⟨(0,0),zunit,zunit⟩
  haveI : LocallyPathConnectedSpace D := conv.locallyPathConnectedSpace
  obtain ⟨K,kc,ke⟩ := log_of_set (ratio_on (v := d) cv.continuousOn cu su)
    (fun z hz => (sp _ hz).ratio_ne (su _ hz) (dn _ hz))
  have gv (s : ℝ) : g (s+1) = up (g s) := hp s
  have g1 : g 1 = up (g 0) := by simpa using gv 0
  have c0 : ContinuousOn (fun s => K (s,0) + P (g s)) unit :=
    (kc.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs,zunit⟩)).add
      (pc.comp cg.continuousOn H.gc)
  have c1 : ContinuousOn (fun s => K (s,1) + L (g s)) unit :=
    (kc.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs,ounit⟩)).add
      (lc.comp cg.continuousOn H.gc)
  have e0 : ∀ s ∈ unit, exp (K (s,0) + P (g s)) = A (s,m) := by
    intro s hs
    rw [exp_add,ke _ ⟨hs,zunit⟩,pe _ (H.gc hs)]
    have e := (sp (s,0) ⟨hs,zunit⟩).ratio_first (su _ ⟨hs,zunit⟩) (dn _ ⟨hs,zunit⟩)
    simpa only [U,V,add_zero,id_eq] using e
  have e1 : ∀ s ∈ unit, exp (K (s,1) + L (g s)) = A (s,m+1) := by
    intro s hs
    rw [exp_add,ke _ ⟨hs,ounit⟩,le _ (H.gc hs)]
    have e := (sp (s,1) ⟨hs,ounit⟩).ratio_first (su _ ⟨hs,ounit⟩) (dn _ ⟨hs,ounit⟩)
    simpa only [U,V,gv] using e
  have bottom := wind_on_unit hw c0 e0
  have top := wind_on_unit hw' c1 e1
  have cQ : ContinuousOn (fun t => K (0,t) - K (1,t) - Q (g 0,g t)) unit :=
    ((kc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨zunit,ht⟩)).sub
      (kc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨ounit,ht⟩))).sub
      (qc.comp (continuous_const.prodMk cg).continuousOn (fun _ ht => ⟨H.gc zunit,H.gc ht⟩))
  have eQ : ∀ t ∈ unit, exp (K (0,t) - K (1,t) - Q (g 0,g t)) = 1 := by
    intro t ht
    have hV : V (1,t) = V (0,t) := by
      have p1 := ha.pa 0 ((m:ℝ)+t)
      have p2 := ha.pb 0 ((m:ℝ)+t)
      simp only [zero_add] at p1 p2
      exact Prod.ext p1 p2
    have hU : U (1,t) = a (up (g 0),up (g t)) := by simp only [U,g1,add_comm (1:ℝ) t,gv]
    have hU0 : U (0,t) = a (g 0,g t) := by simp [U]
    have hD : d (1,t) = d (0,t) := by simp only [d,g1,add_comm (1:ℝ) t,gv,zero_add,sec_up]
    have hsp := su (1,t) ⟨ounit,ht⟩
    rw [hD] at hsp
    have hn := dn (0,t) ⟨zunit,ht⟩
    have hsp0 := sp (0,t) ⟨zunit,ht⟩
    have hsu := su (0,t) ⟨zunit,ht⟩
    simp only [exp_sub,exp_sub,ke (0,t) ⟨zunit,ht⟩,ke (1,t) ⟨ounit,ht⟩,qe (g 0,g t) ⟨H.gc zunit,H.gc ht⟩,hV]
    rw [div_eq_iff (h.change_ne H.W (g 0,g t) ⟨H.gc zunit,H.gc ht⟩),one_mul,
      div_eq_iff (hsp0.ratio_ne hsp hn), mul_comm]
    have ee := hsp0.ratio_mul hsp hsu hn
    simp only [changeRatio,← hU, ← hU0]
    exact ee.symm
  have side := log_unique_const (show IsPreconnected unit from isPreconnected_Icc) cQ eQ ounit zunit
  rw [g1] at top bottom side
  push_cast at top
  have z : (w m g : ℂ) * (2 * Real.pi * Complex.I) = 0 := by
    linear_combination bottom - top - side + key
  exact_mod_cast (mul_eq_zero.mp z).resolve_right two_pi_I_ne_zero

end
end OMA.Tube

namespace OMA.Tube

def Corridors : Prop :=
  ∀ B W : ℝ, 1 ≤ B → B+1 ≤ W → ∃ N : ℕ, ∀ m ≥ N, ∀ g, Stage B W g → Nonempty (Corridor m g)

theorem uniform_of_corridors (h : Corridors) : UniformBound := by
  intro b w hb hw
  obtain ⟨N,hN⟩ := h b w hb hw
  refine ⟨max 1 N,fun m hm g d => ?_⟩
  obtain ⟨H⟩ := hN m ((le_max_right _ _).trans hm) g d
  exact H.zero ((le_max_left _ _).trans hm) d.cg d.pg
end OMA.Tube

theorem OMA.disproof_of_corridors (h : OMA.Tube.Corridors) :
    ¬ (type_of% @OMA.S_mo_326629.main) :=
  OMA.disproof_of_uniform (OMA.Tube.uniform_of_corridors h)

namespace OMA.Tube
open Set Topology Complex Filter
noncomputable section

variable {X : Type*} [TopologicalSpace X] {s t u : Set X} {f g : X → ℂ} {k : X → ℤ}

lemma LogOn.ipow (h : LogOn s f) (ck : ContinuousOn k s) :
    LogOn s (fun x => f x ^ k x) := by
  obtain ⟨l,cl,e⟩ := h
  refine ⟨fun x => (k x : ℂ) * l x,
    ((continuous_of_discreteTopology (f := fun i : ℤ => (i:ℂ))).comp_continuousOn ck).mul cl,
    fun x hx => ?_⟩
  rw [exp_int_mul,e _ hx]

lemma ipow_on (cf : ContinuousOn f s) (nf : ∀ x ∈ s, f x ≠ 0) (ck : ContinuousOn k s) :
    ContinuousOn (fun x => f x ^ k x) s := by
  intro x hx
  apply ((cf.zpow₀ (k x) (fun y hy => .inl (nf y hy))) x hx).congr_of_eventuallyEq_of_mem _ hx
  filter_upwards [(ck x hx).preimage_mem_nhdsWithin (isOpen_discrete _ |>.mem_nhds (mem_singleton (k x)))] with y hy
  exact congrArg (fun n : ℤ => f y ^ n) (show k y = k x from hy)

lemma log_of_ipow (hs : IsConnected s) (cf : ContinuousOn f s) (nf : ∀ x ∈ s, f x ≠ 0)
    {n : ℤ} (hn : n ≠ 0) (h : LogOn s (fun x => f x ^ n)) : LogOn s f := by
  obtain ⟨l,cl,e⟩ := h
  obtain ⟨x,hx⟩ := hs.nonempty
  let a := fun y => l y / (n : ℂ)
  have ca : ContinuousOn a s := cl.div_const _
  have dn : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  let b := fun y => f y / exp (a y)
  have cb : ContinuousOn b s := cf.div ca.cexp (fun _ _ => exp_ne_zero _)
  have eb : ∀ y ∈ s, b y ^ n = 1 := fun y hy => by
    simp only [b,a,div_zpow,← exp_int_mul,mul_div_cancel₀ _ dn,e _ hy,div_self (zpow_ne_zero n (nf y hy))]
  have hd : Set.Finite (b '' s) := by
    have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
    classical
    refine (Polynomial.nthRootsFinset n.natAbs (1:ℂ)).finite_toSet.subset ?_
    rintro _ ⟨y,hy,rfl⟩
    apply (Polynomial.mem_nthRootsFinset hpos _).mpr
    have e1 := eb y hy
    cases n <;> simpa using e1
  have hh := (hs.isPreconnected.image b cb).isDiscrete_iff_subsingleton.mp hd.isDiscrete
  have bl := (log_const (div_ne_zero (nf _ hx) (exp_ne_zero (a x))) (s := s)).congr
    (g := b) fun y hy => hh (mem_image_of_mem b hx) (mem_image_of_mem b hy)
  exact (bl.mul (show LogOn s fun y => exp (a y) from ⟨a,ca,fun _ _ => rfl⟩)).congr
    (fun _ _ => div_mul_cancel₀ _ (exp_ne_zero _))

lemma paste {A : Type*} [TopologicalSpace A] {a b : X → A}
    (hs : IsClosed s) (ht : IsClosed t) (ca : ContinuousOn a s) (cb : ContinuousOn b t)
    (e : EqOn a b (s ∩ t)) :
    ∃ c : X → A, ContinuousOn c (s ∪ t) ∧ EqOn c a s ∧ EqOn c b t := by
  classical
  let c := s.piecewise a b
  have ec : EqOn c a s := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have ed : EqOn c b t := fun x hx => by
    by_cases h : x ∈ s
    · exact (ec h).trans (e ⟨h,hx⟩)
    exact piecewise_eq_of_notMem _ _ _ h
  exact ⟨c,(ca.congr ec).union_of_isClosed (cb.congr ed) hs ht, ec,ed⟩

lemma exp_int_on (cf : ContinuousOn f s) (e : ∀ x ∈ s, exp (f x) = 1) :
    ∃ n : X → ℤ, ContinuousOn n s ∧ ∀ x ∈ s, f x = n x * (2 * Real.pi * Complex.I) := by
  choose! n hn using fun x hx => exp_eq_one_iff.mp (e x hx)
  refine ⟨n,?_,hn⟩
  rw [Complex.isClosedEmbedding_intCast.isEmbedding.continuousOn_iff]
  exact (cf.div_const (2 * Real.pi * Complex.I)).congr fun x hx => by
    simp only [Function.comp_apply,hn x hx,mul_div_cancel_right₀ _ (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)]

lemma int_split [NormalSpace X] (hs : IsClosed s) (ht : IsClosed t)
    (hl : ∀ a : X → ℂ, ContinuousOn a (s ∪ t) → (∀ x ∈ s ∪ t, a x ≠ 0) → LogOn (s ∪ t) a)
    (ck : ContinuousOn k (s ∩ t)) :
    ∃ a b : X → ℤ, ContinuousOn a s ∧ ContinuousOn b t ∧ ∀ x ∈ s ∩ t, b x - a x = k x := by
  let τ : ℂ := 2 * Real.pi * Complex.I
  have nz : τ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  obtain ⟨r,cr,er⟩ := ext_closed (hs.inter ht)
    ((continuous_of_discreteTopology (f := fun i : ℤ => (i:ℂ) * τ)).comp_continuousOn ck)
  obtain ⟨q,cq,es,et⟩ := paste (a := fun x => exp (r x)) (b := fun _ => (1:ℂ))
    hs ht cr.cexp.continuousOn continuousOn_const (fun x hx => by
      change exp (r x) = 1; rw [er hx]; exact exp_int_mul_two_pi_mul_I _)
  obtain ⟨l,cl,el⟩ := hl q cq (by
    rintro x (hx|hx)
    · rw [es hx]; exact exp_ne_zero _
    rw [et hx]; exact one_ne_zero)
  obtain ⟨a,ca,ea⟩ := exp_int_on ((cl.mono subset_union_left).sub cr.continuousOn)
    (fun x hx => by simp only [Pi.sub_apply,exp_sub,el _ (Or.inl hx),es hx,div_self (exp_ne_zero _)])
  obtain ⟨b,cb,eb⟩ := exp_int_on (cl.mono subset_union_right)
    (fun x hx => (el x (Or.inr hx)).trans (et hx))
  refine ⟨a,b,ca,cb,fun x hx => ?_⟩
  have h : (((b x - a x : ℤ) : ℂ)) * τ = (k x:ℂ) * τ := by
    rw [Int.cast_sub,sub_mul,← eb x hx.2,← ea x hx.1, Pi.sub_apply,sub_sub_cancel]
    exact er hx
  exact_mod_cast mul_right_cancel₀ nz h

end
end OMA.Tube

namespace OMA.Tube
open Set Topology Complex Filter
noncomputable section

variable {X : Type*} [TopologicalSpace X] {s t u : Set X} {f g : X → ℂ} {k : X → ℤ}

def Unwind (s : Set X) :=
  ∀ a : X → ℂ, ContinuousOn a s → (∀ x ∈ s, a x ≠ 0) → LogOn s a

structure Weight (s : Set X) (a : X → ℤ) : Prop where
  c : ContinuousOn a s
  nz : ∀ x ∈ s, a x ≠ 0

lemma mult_split [T2Space X] [NormalSpace X] (ks : IsCompact s) (kt : IsCompact t)
    (hl : Unwind (s ∪ t)) (ck : Weight (s ∩ t) k) :
    ∃ a b : X → ℤ, Weight s a ∧ Weight t b ∧ ∀ x ∈ s ∩ t, b x = k x * a x := by
  classical
  have step (P : Finset ℤ) (nz : ∀ j ∈ P, j ≠ 0) :
      ∃ a b : X → ℤ, Weight s a ∧ Weight t b ∧
        ∀ x ∈ s ∩ t, b x = (if k x ∈ P then k x else 1) * a x := by
    induction P using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => 1,fun _ => 1,⟨continuousOn_const,fun _ _ => one_ne_zero⟩,
        ⟨continuousOn_const,fun _ _ => one_ne_zero⟩,by simp⟩
    | @insert j P nj ih =>
      have jn := nz j (by simp)
      obtain ⟨a,b,ca,cb,eq⟩ := ih (fun i hi => nz i (by simp [hi]))
      let ind := fun i : ℤ => if i = j then (1:ℤ) else 0
      obtain ⟨r,q,cr,cq,er⟩ := int_split ks.isClosed kt.isClosed hl
        ((continuous_of_discreteTopology (f := ind)).comp_continuousOn ck.c)
      obtain ⟨L,hL⟩ := ks.bddBelow_image cr
      let w := fun i : ℤ => j ^ (i-L).toNat
      have cw : Continuous w := continuous_of_discreteTopology
      have ne (i : ℤ) : w i ≠ 0 := pow_ne_zero _ jn
      refine ⟨fun x => w (r x) * a x, fun x => w (q x) * b x,
        ⟨(cw.comp_continuousOn cr).mul ca.c,fun x hx => mul_ne_zero (ne _) (ca.nz _ hx)⟩,
        ⟨(cw.comp_continuousOn cq).mul cb.c,fun x hx => mul_ne_zero (ne _) (cb.nz _ hx)⟩,?_⟩
      intro x hx
      have e : q x - r x = if k x = j then (1:ℤ) else 0 := er x hx
      have le : L ≤ r x := hL (mem_image_of_mem _ hx.1)
      dsimp only
      rw [eq x hx]
      by_cases h : k x = j
      · rw [if_pos h] at e
        simp only [w,h,Finset.mem_insert, true_or, ↓reduceIte,nj,one_mul,
          show (q x-L).toNat = (r x-L).toNat + 1 by omega,pow_succ]
        ring
      · rw [if_neg h] at e
        rw [sub_eq_zero.mp e]
        simp only [Finset.mem_insert,h,false_or]
        ring
  have hk := ((ks.inter_right kt.isClosed).image_of_continuousOn ck.c).finite_of_discrete
  obtain ⟨a,b,ca,cb,he⟩ := step hk.toFinset (fun j hj => by
    obtain ⟨x,hx,rfl⟩ := hk.mem_toFinset.mp hj
    exact ck.nz _ hx)
  exact ⟨a,b,ca,cb,fun x hx => by rw [he x hx,if_pos (hk.mem_toFinset.mpr (mem_image_of_mem _ hx))]⟩

lemma unwound [NormalSpace X] (hs : IsClosed s) (ht : IsClosed t) (hl : Unwind (s ∪ t))
    (cf : ContinuousOn f s) (nf : ∀ x ∈ s, f x ≠ 0)
    (cg : ContinuousOn g t) (ng : ∀ x ∈ t, g x ≠ 0)
    (h : LogOn (s ∩ t) (fun x => f x / g x)) : LogOn t g := by
  obtain ⟨l,cl,e⟩ := h
  obtain ⟨p,cp,ep⟩ := ext_closed (hs.inter ht) cl
  obtain ⟨a,ca,ea,eb⟩ := paste hs ht (cf.div cp.cexp.continuousOn (fun _ _ => exp_ne_zero _))
    cg (fun x hx => by
      change f x / exp (p x) = g x
      rw [ep hx,e x hx,div_div_cancel₀ (nf _ hx.1)])
  have la := hl a ca (fun x hx => by
    rcases hx with hx|hx
    · rw [ea hx]; exact div_ne_zero (nf _ hx) (exp_ne_zero _)
    rw [eb hx]; exact ng _ hx)
  exact (la.mono subset_union_right).congr eb

lemma matched [T2Space X] [NormalSpace X] (ks : IsCompact s) (kt : IsCompact t)
    (hl : Unwind (s ∪ t)) (ck : Weight (s ∩ t) k)
    (cf : ContinuousOn f s) (nf : ∀ x ∈ s, f x ≠ 0)
    (cg : ContinuousOn g t) (ng : ∀ x ∈ t, g x ≠ 0)
    (h : LogOn (s ∩ t) (fun x => f x / g x ^ k x)) : LogOn t g := by
  obtain ⟨a,b,ca,cb,e⟩ := mult_split ks kt hl ck
  have hb := unwound ks.isClosed kt.isClosed hl (ipow_on cf nf ca.c)
    (fun x hx => zpow_ne_zero _ (nf _ hx)) (ipow_on cg ng cb.c)
    (fun x hx => zpow_ne_zero _ (ng _ hx)) ((h.ipow (ca.c.mono inter_subset_left)).congr
      (fun x hx => by dsimp only; rw [div_zpow,← zpow_mul,e _ hx]))
  refine log_components kt cg ng fun v hv kv pv => ?_
  obtain ⟨x,hx⟩ := pv.nonempty
  exact log_of_ipow pv (cg.mono hv) (fun y hy => ng _ (hv hy)) (cb.nz _ (hv hx))
    ((hb.mono hv).congr fun y hy => congrArg _ (pv.isPreconnected.constant (cb.c.mono hv) hy hx))
end
end OMA.Tube

namespace OMA.Tube
open Set Topology Filter
noncomputable section

variable {X K V S : Set Space} {x y : Space}

lemma move_add (a b : ℝ) (x : Space) : move a (move b x) = move (a+b) x := by
  ext <;> simp [move] <;> ring

lemma move_zero (x : Space) : move 0 x = x := by simp [move]
lemma move_neg (a : ℝ) (x : Space) : move (-a) (move a x) = x := by rw [move_add,neg_add_cancel,move_zero]
lemma move_pos (a : ℝ) (x : Space) : move a (move (-a) x) = x := by rw [move_add,add_neg_cancel,move_zero]
lemma move_fst (a : ℝ) (x : Space) : (move a x).1 = x.1 := add_zero _
lemma move_snd (a : ℝ) (x : Space) : (move a x).2 = x.2 + a := rfl
lemma move_cyl (a : ℝ) (hx : x ∈ cylinder) : move a x ∈ cylinder := by simpa [cylinder,move] using hx
lemma move_mem {a : ℝ} : x ∈ move a '' K ↔ move (-a) x ∈ K := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [move_neg]
  exact fun h => ⟨_,h,move_pos a x⟩

def sign (e : Bool) (a : ℝ) := if e then a else -a
lemma sign_inv (e : Bool) (a : ℝ) : sign e (sign e a) = a := by cases e <;> simp [sign]
lemma sign_add (e : Bool) (a b : ℝ) : sign e (a+b) = sign e a + sign e b := by cases e <;> simp [sign,add_comm]
lemma sign_le (e : Bool) (a : ℝ) : sign e a ≤ |a| := by
  cases e
  · exact neg_le_abs _
  exact le_abs_self _
lemma sign_not (e : Bool) (a : ℝ) : sign (!e) a = -sign e a := by cases e <;> simp [sign]

def tail (X : Set Space) (e : Bool) (r : ℝ) := {x ∈ X | r ≤ sign e x.2}
def pole (e : Bool) (r : ℝ) : Space := (5,sign e r)
lemma pole_rim (e : Bool) (r : ℝ) : pole e r ∈ rim := by
  change ‖(5:ℂ)‖ = 5
  norm_num
lemma pole_height (e : Bool) (r : ℝ) : sign e (pole e r).2 = r := sign_inv _ _

structure Road (X : Set Space) : Prop where
  cls : IsClosed X
  conn : IsPreconnected X
  lp : LocallyPathConnectedSpace X
  cyl : X ⊆ cylinder
  wall : rim ⊆ X
  mov : ∀ a : ℝ, MapsTo (move a) X X
  tailc : ∀ e r, IsPreconnected (tail X e r)

lemma cylinder_eq : cylinder = Metric.closedBall (0:ℂ) 5 ×ˢ (univ : Set ℝ) := by
  ext x
  simp [cylinder,Metric.mem_closedBall]
lemma rim_eq : rim = Metric.sphere (0:ℂ) 5 ×ˢ (univ : Set ℝ) := by
  ext x
  simp [rim,Metric.mem_sphere]

lemma cylConv : Convex ℝ cylinder := by
  rw [cylinder_eq]
  exact (convex_closedBall _ _).prod (convex_univ)

lemma rim_lp : LocallyPathConnectedSpace rim := by
  let O := {x : Space | x.1 ≠ 0}
  have ho : IsOpen O := isOpen_ne_fun continuous_fst continuous_const
  haveI := ho.locallyPathConnectedSpace
  let inc : rim → O := fun x => ⟨x.1,rim_ne x.property⟩
  let ret : O → rim := fun x => ⟨((5:ℂ) / ↑‖x.val.1‖ * x.val.1, x.val.2), by
    change ‖(5:ℂ) / ↑‖x.val.1‖ * x.val.1‖ = 5
    rw [norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr x.property)]
    norm_num⟩
  have ci : Continuous inc := continuous_subtype_val.subtype_mk _
  have cr : Continuous ret := by
    exact (((continuous_const.div (Complex.continuous_ofReal.comp continuous_subtype_val.fst.norm)
      (fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr x.property))).mul
        continuous_subtype_val.fst).prodMk continuous_subtype_val.snd).subtype_mk _
  refine (IsQuotientMap.of_inverse ci cr ?_).locallyPathConnectedSpace
  intro x
  apply Subtype.ext
  change ((5:ℂ) / ↑‖x.val.1‖ * x.val.1, x.val.2) = x.val
  simp [show ‖x.val.1‖ = 5 from x.property]

lemma tailc_prod {U : Set ℂ} (h : IsPreconnected U) (e : Bool) (r : ℝ) :
    IsPreconnected (tail (U ×ˢ (univ : Set ℝ)) e r) := by
  cases e
  · rw [show tail (U ×ˢ (univ : Set ℝ)) false r = U ×ˢ Iic (-r) by
      ext z; simp [tail,sign,le_neg]]
    exact h.prod isPreconnected_Iic
  rw [show tail (U ×ˢ (univ : Set ℝ)) true r = U ×ˢ Ici r by ext z; simp [tail,sign]]
  exact h.prod isPreconnected_Ici

lemma cylR : Road cylinder := by
  refine ⟨cylinder_closed,cylConv.isPreconnected,cylConv.locallyPathConnectedSpace _,
    subset_rfl,rim_sub,fun a _ h => move_cyl a h,?_⟩
  rw [cylinder_eq]
  exact tailc_prod (convex_closedBall _ _).isPreconnected

lemma rimR : Road rim := by
  have h := isPreconnected_sphere (show 1 < Module.rank ℝ ℂ by rw [Complex.rank_real_complex]; norm_num)
    (0:ℂ) 5
  refine ⟨rim_closed,?_,rim_lp,rim_sub,subset_rfl,fun a _ h => move_rim a h,?_⟩
  · rw [rim_eq]
    exact h.prod isPreconnected_univ
  rw [rim_eq]
  exact tailc_prod h

lemma cyl_log : Unwind cylinder := by
  haveI := cylR.lp
  haveI := cylConv.contractibleSpace ⟨_,rim_sub (pole_rim true 0)⟩
  exact fun _ => log_of_set

lemma in_open {Z : Type*} [TopologicalSpace Z] {S : Set Z} {x y : Z} (hx : x ∈ S)
    (p : IsPreconnected S) (hy : y ∈ S) :
    (⟨y,hy⟩ : S) ∈ connectedComponent (⟨x,hx⟩ : S) := by
  haveI := isPreconnected_iff_preconnectedSpace.mp p
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  exact trivial

lemma cc_rel (hX : Road X) (cK : IsClosed K) (hx : x ∈ X \ K) :
    ∃ o : Set Space, IsOpen o ∧ X ∩ o = connectedComponentIn (X \ K) x := by
  haveI := hX.lp
  have ho : IsOpen ((Subtype.val : X → Space) ⁻¹' (X \ K)) := by
    rw [show (Subtype.val : X → Space) ⁻¹' (X \ K) = Subtype.val ⁻¹' Kᶜ by
      ext a; simp [a.property]]
    exact cK.isOpen_compl.preimage continuous_subtype_val
  have op : IsOpen ((Subtype.val : X → Space) ⁻¹' connectedComponentIn (X \ K) x) := by
    rw [continuous_subtype_val.continuousOn.preimage_connectedComponentIn x]
    exact isOpen_biUnion fun a _ => ho.connectedComponentIn
  obtain ⟨o,oo,eo⟩ := isOpen_induced_iff.mp op
  refine ⟨o,oo,Set.Subset.antisymm ?_ ?_⟩
  · exact fun y hy => show (⟨y,hy.1⟩ : X) ∈ Subtype.val ⁻¹' connectedComponentIn (X \ K) x from
      eo.subset hy.2
  intro y hy
  have h := (connectedComponentIn_subset _ _ hy).1
  exact ⟨h,show (⟨y,h⟩ : X) ∈ Subtype.val ⁻¹' o from eo.symm.subset hy⟩

lemma cc_open_comp (hX : Road X) (cK : IsClosed K) (hx : x ∈ X \ K) :
    IsClosed (X \ connectedComponentIn (X \ K) x) := by
  obtain ⟨o,ho,eo⟩ := cc_rel hX cK hx
  rw [← eo,show X \ (X ∩ o) = X ∩ oᶜ by grind]
  exact hX.cls.inter ho.isClosed_compl

lemma cc_adhere (hX : Road X) (cK : IsClosed K) (hx : x ∈ X \ K) :
    IsClosed (connectedComponentIn (X \ K) x ∪ K) := by
  rw [← closure_subset_iff_isClosed,closure_union,cK.closure_eq]
  refine union_subset ?_ subset_union_right
  intro y hy
  by_cases h : y ∈ K
  · exact Or.inr h
  have hXy : y ∈ X := closure_minimal ((connectedComponentIn_subset _ _).trans sdiff_subset) hX.cls hy
  have hY : y ∈ X \ K := ⟨hXy,h⟩
  by_contra nh
  have sub : connectedComponentIn (X \ K) x ⊆ X \ connectedComponentIn (X \ K) y := by
    refine fun z hz => ⟨(connectedComponentIn_subset _ _ hz).1,fun he => nh (.inl ?_)⟩
    rw [connectedComponentIn_eq hz,← connectedComponentIn_eq he]
    exact mem_connectedComponentIn hY
  exact (closure_minimal sub (cc_open_comp hX cK hY) hy).2 (mem_connectedComponentIn hY)
end
end OMA.Tube

namespace OMA.Tube
open Set Topology Filter
noncomputable section

variable {X K J A S U V : Set Space} {e : Bool} {x y : Space} {r : ℝ}

lemma compact_z (k : IsCompact K) : ∃ R : ℝ, ∀ x ∈ K, |x.2| < R := by
  obtain ⟨R,hR⟩ := k.exists_bound_of_continuousOn continuous_snd.continuousOn
  exact ⟨R+1,fun x hx => lt_of_le_of_lt (by simpa using hR _ hx) (lt_add_one R)⟩

open scoped Classical in
def limitZ (K : Set Space) := if h : IsCompact K then (compact_z h).choose else 0
lemma limitZ_lt (k : IsCompact K) (hx : x ∈ K) : |x.2| < limitZ K := by
  rw [limitZ,dif_pos k]
  exact (compact_z k).choose_spec _ hx

def side (X K : Set Space) (e : Bool) :=
  connectedComponentIn (X \ K) (pole e (limitZ K))

def Cuts (X K : Set Space) : Prop := Disjoint (side X K false) (side X K true)

lemma side_sub (X K : Set Space) (e : Bool) : side X K e ⊆ X \ K :=
  connectedComponentIn_subset _ _
lemma side_x (hx : x ∈ side X K e) : x ∈ X := (side_sub _ _ _ hx).1
lemma side_not (hx : x ∈ side X K e) : x ∉ K := (side_sub _ _ _ hx).2
lemma side_pc (X K : Set Space) (e : Bool) : IsPreconnected (side X K e) :=
  isPreconnected_connectedComponentIn
lemma Road.far (h : Road X) (k : IsCompact K) (e : Bool) {x : Space}
    (hx : x ∈ X) (hz : limitZ K ≤ sign e x.2) : x ∈ side X K e := by
  apply (h.tailc e (limitZ K)).subset_connectedComponentIn _ _ (show x ∈ tail X e (limitZ K) from ⟨hx,hz⟩)
  · exact ⟨h.wall (pole_rim _ _),(pole_height _ _).ge⟩
  exact fun a ha => ⟨ha.1,fun hu => (not_lt_of_ge (ha.2.trans (sign_le e _))) (limitZ_lt k hu)⟩

lemma Road.pole_mem (h : Road X) (k : IsCompact K) (e : Bool) {R : ℝ} (hr : limitZ K ≤ R) :
    pole e R ∈ side X K e := h.far k e (h.wall (pole_rim _ _)) (by rwa [pole_height])

lemma Road.side_cls (h : Road X) (k : IsCompact K) (e : Bool) :
    IsClosed (X \ side X K e) :=
  cc_open_comp h k.isClosed (side_sub X K e (h.pole_mem k e le_rfl))

lemma Road.side_adh (h : Road X) (k : IsCompact K) (e : Bool) :
    IsClosed (side X K e ∪ K) :=
  cc_adhere h k.isClosed (side_sub X K e (h.pole_mem k e le_rfl))

lemma side_take (p : IsPreconnected S) (hs : S ⊆ X \ K) (hx : x ∈ S) (h : x ∈ side X K e) :
    S ⊆ side X K e := by
  unfold side at *
  rw [connectedComponentIn_eq h]
  exact p.subset_connectedComponentIn hx hs

lemma Cuts.disj (c : Cuts X K) (e : Bool) : Disjoint (side X K e) (side X K (!e)) := by
  cases e
  · exact c
  exact Disjoint.symm c

lemma Cuts.avoid (c : Cuts X K) (hx : x ∈ side X K e) : x ∉ side X K (!e) :=
  disjoint_left.mp (c.disj e) hx

lemma cc_extend (hs : IsClosed S) (hv : IsClosed V) (hu : IsPreconnected (S ∪ V))
    (hi : IsPreconnected (S ∩ V)) : IsPreconnected S := by
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed hs).mpr
  intro u v cu cv h d
  have h1 (a b : Set Space) (ca : IsClosed a) (cb : IsClosed b) (dab : Disjoint a b)
      (sv : S ∩ V ⊆ a) (sab : S ⊆ a ∪ b) : S ⊆ a ∨ S ⊆ b := by
    have d' : Disjoint (a ∪ V) (S ∩ b) := by grind
    rcases (isPreconnected_iff_subset_of_fully_disjoint_closed (hs.union hv)).mp hu
      (a ∪ V) (S ∩ b) (ca.union hv) (hs.inter cb) (by grind) d' with h|h
    · exact Or.inl fun x hx => (h (.inl hx)).elim id (fun hy => sv ⟨hx,hy⟩)
    exact Or.inr fun x hx => (h (.inl hx)).2
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed (hs.inter hv)).mp hi u v
    cu cv (inter_subset_left.trans h) d with ha|hb
  · exact h1 u v cu cv d ha h
  exact (h1 v u cv cu d.symm hb (by grind)).symm

lemma Road.side_other (h : Road X) (k : IsCompact K) (p : IsPreconnected K) (s : K ⊆ X) (e : Bool) :
    IsPreconnected (X \ side X K e) := by
  have sub := side_sub X K e
  refine cc_extend (h.side_cls k e) (h.side_adh k e) ?_ ?_
  · rw [show X \ side X K e ∪ (side X K e ∪ K) = X by grind]
    exact h.conn
  rw [show (X \ side X K e) ∩ (side X K e ∪ K) = K by grind]
  exact p

lemma Road.side_close (h : Road X) (k : IsCompact K) (p : IsPreconnected K)
    (s : K ⊆ X) (e : Bool) : IsPreconnected (side X K e ∪ K) := by
  have sub := side_sub X K e
  refine cc_extend (h.side_adh k e) (h.side_cls k e) ?_ ?_
  · rw [show (side X K e ∪ K) ∪ (X \ side X K e) = X by grind]
    exact h.conn
  rw [show (side X K e ∪ K) ∩ (X \ side X K e) = K by grind]
  exact p

lemma Road.side_move (h : Road X) (k : IsCompact K) (e : Bool) (a : ℝ) :
    MapsTo (move a) (side X K e) (side X (move a '' K) e) := by
  let R := max (limitZ K) (limitZ (move a '' K) - sign e a)
  have p := h.pole_mem k e (R := R) (le_max_left _ _)
  have sub : move a '' side X K e ⊆ X \ move a '' K := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨h.mov _ (side_x hz),fun h' => side_not hz (by simpa only [move_neg] using move_mem.mp h')⟩
  have y := h.far (k.image (move_cont a)) e (h.mov a (side_x p))
    (by rw [move_snd,sign_add,pole_height]; exact sub_le_iff_le_add.mp (le_max_right _ _))
  exact (mapsTo_image _ _).mono_right (side_take ((side_pc X K e).image _ (move_cont a).continuousOn)
    sub (mem_image_of_mem _ p) y)

lemma Road.side_move_iff (h : Road X) (k : IsCompact K) (e : Bool) (a : ℝ) :
    move a x ∈ side X (move a '' K) e ↔ x ∈ side X K e := by
  refine ⟨fun hx => ?_, fun hx => h.side_move k e a hx⟩
  have q := h.side_move (k.image (move_cont a)) e (-a) hx
  rw [move_neg,image_image, show (fun z => move (-a) (move a z)) = id from funext (move_neg a),image_id] at q
  exact q

lemma Cuts.move (c : Cuts X K) (h : Road X) (k : IsCompact K) (a : ℝ) :
    Cuts X (move a '' K) := by
  apply disjoint_left.mpr
  intro z hz hu
  have e := move_pos a z
  exact (disjoint_left.mp c) ((h.side_move_iff k false a).mp (e.symm ▸ hz))
    ((h.side_move_iff k true a).mp (e.symm ▸ hu))

lemma side_nest (h : Road X) (kj : IsCompact J) (kk : IsCompact K)
    (sub : J ⊆ side X K e) (p : IsPreconnected J) (ne : J.Nonempty)
    (s : K ⊆ side X J (!e)) : X \ side X J (!e) ⊆ side X K e := by
  obtain ⟨a,ha⟩ := ne
  exact side_take (h.side_other kj p (fun _ hz => side_x (sub hz)) (!e))
    (fun _ hx => ⟨hx.1,fun hk => hx.2 (s hk)⟩) ⟨side_x (sub ha),fun hx => side_not hx ha⟩ (sub ha)

lemma side_opposite (h : Road X) (kj : IsCompact J) (kk : IsCompact K)
    (sub : J ⊆ side X K e) (p : IsPreconnected K) (s : K ⊆ X) (c : Cuts X K) :
    K ⊆ side X J (!e) := by
  let R := max (limitZ K) (limitZ J)
  have h1 := h.pole_mem kk (!e) (R := R) (le_max_left _ _)
  have h2 := h.pole_mem kj (!e) (R := R) (le_max_right _ _)
  apply subset_union_right.trans (side_take (h.side_close kk p s (!e)) _ (Or.inl h1) h2)
  rintro a (ha|ha)
  · exact ⟨side_x ha,fun hj => c.avoid (sub hj) ha⟩
  exact ⟨s ha,fun hj => side_not (sub hj) ha⟩

lemma side_either (h : Road X) (kj : IsCompact J) (kk : IsCompact K)
    (pj : IsPreconnected J) (j : J ⊆ X) (pk : IsPreconnected K) (s : K ⊆ X)
    (d : Disjoint J K) (cj : Cuts X J) :
    J ⊆ side X K false ∨ J ⊆ side X K true := by
  by_contra! hn
  have a (e : Bool) : Disjoint J (side X K e) := by
    apply disjoint_left.mpr
    intro x hx he
    have z := side_take pj (fun y hy => ⟨j hy,disjoint_left.mp d hy⟩) hx he
    cases e
    · exact hn.1 z
    exact hn.2 z
  have q (e : Bool) : side X K e ∪ K ⊆ side X J e := by
    let R := max (limitZ K) (limitZ J)
    refine side_take (h.side_close kk pk s e) ?_ (Or.inl (h.pole_mem kk e
      (R := R) (le_max_left _ _))) (h.pole_mem kj e (le_max_right _ _))
    rintro y (hy|hy)
    · exact ⟨side_x hy,disjoint_right.mp (a e) hy⟩
    exact ⟨s hy,disjoint_right.mp d hy⟩
  have kn : K.Nonempty := by
    by_contra hk
    have he := not_nonempty_iff_eq_empty.mp hk
    have hs : X ⊆ side X K false := side_take h.conn (by simp [he]) (h.wall (pole_rim false _))
      (h.pole_mem kk false le_rfl)
    exact hn.1 (j.trans hs)
  obtain ⟨x,hx⟩ := kn
  exact disjoint_left.mp cj (q false (.inr hx)) (q true (.inr hx))
end
end OMA.Tube

namespace OMA.Tube
open Set Topology Complex Filter OMA.H11
open scoped ComplexConjugate
noncomputable section

variable {K J A S : Set Space} {a b : Space} {e : Bool} {r : ℝ}

def row (r : ℝ) : Set Space := {x ∈ rim | x.2 = r}

lemma row_eq (r : ℝ) : row r = Metric.sphere (0:ℂ) 5 ×ˢ ({r} : Set ℝ) := by
  ext z
  simp [row,rim,Metric.mem_sphere]

lemma row_log {a : Space → ℂ} (ca : ContinuousOn a rim) (na : ∀ z ∈ rim, a z ≠ 0)
    (h : LogOn (row r) a) (k : IsCompact K) (sub : K ⊆ rim) : LogOn K a := by
  let F := fun p : ℝ × Space => (p.2.1,(1-p.1)*r + p.1*p.2.2)
  have c : Continuous F := by unfold F; fun_prop
  have s : MapsTo F (univ ×ˢ K) rim := fun p hp => show p.2 ∈ rim from sub hp.2
  have L : LogOn K (fun x => a (F (0,x))) :=
    h.comp (c.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun z hz => ⟨show z ∈ rim from sub hz,by simp [F]⟩)
  have H := log_slice isPreconnected_univ k (ca.comp c.continuousOn s)
    (fun p hp => na _ (s hp)) (mem_univ 0) (mem_univ 1) L
  exact H.congr fun z _ => by simp [F]

structure Ring (K : Set Space) : Prop where
  k : IsCompact K
  p : IsConnected K
  s : K ⊆ rim
  bad : ¬ LogOn K Prod.fst

lemma row_ring (r : ℝ) : Ring (row r) := by
  refine ⟨?_,?_,fun _ hx => hx.1,?_⟩
  · rw [row_eq]
    exact (isCompact_sphere _ _).prod isCompact_singleton
  · have h := isPathConnected_sphere (show 1 < Module.rank ℝ ℂ by rw [Complex.rank_real_complex]; norm_num)
      (0:ℂ) (show (0:ℝ) ≤ 5 by norm_num)
    rw [row_eq]
    exact (h.prod (isPathConnected_singleton r)).isConnected
  rintro ⟨l,cl,el⟩
  let τ := (2 * Real.pi * Complex.I : ℂ)
  let u := fun t : ℝ => ((5:ℂ) * exp ((t:ℂ) * τ),r)
  have cu : Continuous u := by unfold u; fun_prop
  have su : MapsTo u univ (row r) := by
    intro z _
    refine ⟨?_,rfl⟩
    change ‖(5:ℂ) * exp ((z:ℂ) * τ)‖ = 5
    rw [norm_mul,norm_exp]
    simp [τ]
  have cc : Continuous fun t : ℝ => log 5 + (t:ℂ)*τ := by fun_prop
  have E := log_unique_const isPreconnected_univ ((cl.comp cu.continuousOn su).sub cc.continuousOn)
    (fun t ht => by
      simp only [Pi.sub_apply,Function.comp_apply,exp_sub,el _ (su ht),u,exp_add,
        exp_log (by norm_num : (5:ℂ) ≠ 0),div_self (mul_ne_zero (by norm_num : (5:ℂ) ≠ 0) (exp_ne_zero _))])
    (mem_univ 1) (mem_univ 0)
  have et : exp τ = 1 := exp_two_pi_mul_I
  have ne : τ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  apply ne
  simpa [u,et] using E

lemma Ring.translate (h : Ring K) (r : ℝ) : Ring (move r '' K) := by
  refine ⟨h.k.image (move_cont r),h.p.image _ (move_cont r).continuousOn,
    fun _ ⟨y,hy,e⟩ => e ▸ move_rim r (h.s hy),fun l => h.bad ?_⟩
  exact (l.comp (move_cont r).continuousOn (mapsTo_image _ _)).congr fun _ _ => move_fst _ _

lemma ring_of_cuts (k : IsCompact K) (s : K ⊆ rim) (h : Cuts rim K) :
    ∃ J ⊆ K, Ring J := by
  by_contra nh
  obtain ⟨l,cl,el⟩ := log_components k continuous_fst.continuousOn (fun _ hx => rim_ne (s hx))
    fun J sub kj pj => by
      by_contra hj
      exact nh ⟨J,sub,kj,pj,sub.trans s,hj⟩
  obtain ⟨m,cm,em⟩ := ext_closed k.isClosed cl
  let L := side rim K false
  have eq : (L ∪ K) ∪ (rim \ L) = rim := by
    have ls : L ⊆ rim := fun _ hz => side_x hz
    grind
  obtain ⟨a,ca,ea,eb⟩ := paste (rimR.side_adh k false) (rimR.side_cls k false)
    cm.cexp.continuousOn continuous_fst.continuousOn (fun x hx => by
      have hh := hx.1.resolve_left hx.2.2
      exact (congrArg exp (em hh)).trans (el _ hh))
  rw [eq] at ca
  have na : ∀ x ∈ rim, a x ≠ 0 := by
    intro z hz
    by_cases he : z ∈ L
    · rw [ea (.inl he)]; exact exp_ne_zero _
    rw [eb ⟨hz,he⟩]; exact rim_ne hz
  have low : LogOn (row (-limitZ K)) a :=
    ⟨m,cm.continuousOn,fun x hx => (ea (.inl (rimR.far k false hx.1
      (by rw [hx.2]; simp [sign])))).symm⟩
  have j := row_ring (limitZ K)
  refine j.bad ((row_log ca na low j.k j.s).congr ?_)
  exact fun x hx => eb ⟨hx.1,disjoint_right.mp h (rimR.far k true hx.1 (by rw [hx.2]; exact le_rfl))⟩

def mark (x y : Space) := ratio (outsideVec 0 x y) (insideVec 0 x y)

lemma sec0 (x y : Space) : sec 0 x y = y - x := by rw [sec,move_zero]

lemma mark_top (s : K ⊆ rim) (ha : a ∈ rim) (hz : ∀ x ∈ K, x.2 < a.2) :
    LogOn K (fun x => mark x a) := by
  have hu (x) (hx : x ∈ K) : 0 < (sec 0 x a).2 := by rw [sec0]; exact sub_pos.mpr (hz x hx)
  have hn (x) (hx : x ∈ K) : sec 0 x a ≠ 0 := by
    rw [sec0]; exact sub_ne_zero.mpr fun h => (hz _ hx).ne (congrArg Prod.snd h.symm)
  have li := log_slit ((in_cont 0).comp (continuous_id.prodMk (continuous_const (y := a)))).fst.continuousOn
    (s := K) (fun x hx => mem_slitPlane_iff.mpr (.inl (project_pos (in_dot (s hx) (rim_sub ha) _) (hu x hx))))
  have lo := log_slit ((out_cont 0).comp (continuous_id.prodMk (continuous_const (y := a)))).fst.continuousOn
    (s := K) (fun x hx => mem_slitPlane_iff.mpr (.inl (project_pos (out_dot (rim_sub (s hx)) ha _) (hu x hx))))
  exact (lo.div li).congr fun x hx => ((out_spin (rim_sub (s hx)) ha (hn x hx)).ratio_fst_div
    (in_spin (s hx) (rim_sub ha) (hn x hx)) (hu x hx)).symm

lemma project_neg {d : Space} {z : ℂ} (h : 0 ≤ (d.1 * conj z).re) (nz : z ≠ 0)
    (hz : d.2 < 0) : 0 < ((project d (1, conj z)).2 * z).re := by
  have ht : 0 < nm d - d.2 := sub_pos.mpr (hz.trans_le (Real.sqrt_nonneg _))
  have e : (conj d.1 * z).re = (d.1 * conj z).re := by simp [mul_re]
  simp only [project,mul_one,add_mul,mul_assoc,mul_comm (conj z) z,mul_conj,add_re, ← ofReal_sub,← ofReal_mul,ofReal_re]
  exact add_pos_of_nonneg_of_pos (e.ge.trans' h) (mul_pos ht (normSq_pos.mpr nz))

lemma mark_bot (s : K ⊆ rim) (ha : a ∈ rim) (hz : ∀ x ∈ K, a.2 < x.2) :
    LogOn K (fun x => mark x a / x.1) := by
  have hu (x) (hx : x ∈ K) : (sec 0 x a).2 < 0 := by rw [sec0]; exact sub_neg.mpr (hz x hx)
  have hn (x) (hx : x ∈ K) : sec 0 x a ≠ 0 := by
    rw [sec0]; exact sub_ne_zero.mpr fun h => (hz _ hx).ne (congrArg Prod.snd h)
  have ci : Continuous (fun x => (insideVec 0 x a).2 * (-x.1)) :=
    ((in_cont 0).comp (continuous_id.prodMk continuous_const)).snd.mul continuous_fst.neg
  have co : Continuous (fun x => (outsideVec 0 x a).2 * a.1) :=
    ((out_cont 0).comp (continuous_id.prodMk continuous_const)).snd.mul continuous_const
  have li := log_slit ci.continuousOn (s := K) (fun x hx => mem_slitPlane_iff.mpr (.inl
    (project_neg (in_dot (s hx) (rim_sub ha) _) (neg_ne_zero.mpr (rim_ne (s hx))) (hu x hx))))
  have lo := log_slit co.continuousOn (s := K) (fun x hx => mem_slitPlane_iff.mpr (.inl
    (project_neg (out_dot (rim_sub (s hx)) ha _) (rim_ne ha) (hu x hx))))
  refine ((lo.div li).div (log_const (neg_ne_zero.mpr (rim_ne ha)))).congr fun x hx => ?_
  have i := in_spin (s hx) (rim_sub ha) (hn x hx)
  have o := out_spin (rim_sub (s hx)) ha (hn x hx)
  have e : (outsideVec 0 x a).2 = mark x a * (insideVec 0 x a).2 :=
    congrArg Prod.snd (o.ratio_smul i (hn x hx)).symm
  have ni := (mul_ne_zero_iff.mp (li.ne _ hx)).1
  have na := rim_ne ha
  have nx := rim_ne (s hx)
  dsimp only
  rw [e]
  field_simp
  <;> ring
end
end OMA.Tube

namespace OMA.Tube
open Set Topology Complex Filter OMA.H11
noncomputable section

variable {K J A S : Set Space} {a b : Space} {e : Bool} {r : ℝ}

def count (e : Bool) : ℤ := if e then 0 else 1

lemma mark_on (k : IsCompact K) (s : K ⊆ rim) (h : a ∈ side rim K e) :
    LogOn K (fun x => mark x a / x.1 ^ count e) := by
  let F := fun p : Space × Space => mark p.2 p.1 / p.2.1 ^ count e
  let U := side rim K e ×ˢ K
  have hn (p : Space × Space) (hp : p ∈ U) : sec 0 p.2 p.1 ≠ 0 := by
    rw [sec0]
    exact sub_ne_zero.mpr fun eq => side_not hp.1 (eq.symm ▸ hp.2)
  have hi (p : Space × Space) (hp : p ∈ U) :
      Spin (sec 0 p.2 p.1) (insideVec 0 p.2 p.1) :=
    in_spin (s hp.2) (rim_sub (side_x hp.1)) (hn _ hp)
  have cn (p : Space × Space) (hp : p ∈ U) : p.2.1 ^ count e ≠ 0 :=
    zpow_ne_zero _ (rim_ne (s hp.2))
  have cf : ContinuousOn F U :=
    (ratio_on ((out_cont 0).comp continuous_swap).continuousOn
      ((in_cont 0).comp continuous_swap).continuousOn hi).div
      (continuous_snd.fst.continuousOn.zpow₀ _ (fun _ hp => .inl (rim_ne (s hp.2)))) cn
  have nf (p : Space × Space) (hp : p ∈ U) : F p ≠ 0 :=
    div_ne_zero ((out_spin (rim_sub (s hp.2)) (side_x hp.1) (hn _ hp)).ratio_ne (hi p hp) (hn _ hp)) (cn _ hp)
  refine log_slice (side_pc _ _ _) k cf nf (rimR.pole_mem k e le_rfl) h ?_
  cases e
  · simpa [F,count] using mark_bot s (pole_rim false (limitZ K))
      (fun x hx => (abs_lt.mp (limitZ_lt k hx)).1)
  simpa [F,count] using mark_top s (pole_rim true (limitZ K))
    (fun x hx => (abs_lt.mp (limitZ_lt k hx)).2)

lemma Ring.cuts (h : Ring K) : Cuts rim K := by
  apply disjoint_left.mpr
  intro x hl hr
  have l : LogOn K (fun z => mark z x / z.1) := by simpa [count] using mark_on h.k h.s hl
  have r : LogOn K (fun z => mark z x) := by simpa [count] using mark_on h.k h.s hr
  exact h.bad ((r.div l).congr (fun z hz => div_div_cancel₀ (r.ne _ hz)))

lemma Ring.which (h : Ring K) (kj : IsCompact J) (pj : IsPreconnected J) (sj : J ⊆ rim)
    (d : Disjoint K J) : ∃ e, K ⊆ side rim J e := by
  rcases side_either rimR h.k kj h.p.isPreconnected h.s pj sj d h.cuts with h|h
  · exact ⟨false,h⟩
  exact ⟨true,h⟩

lemma Ring.above (h : Ring K) (hr : 0 < r) (d : Disjoint (move r '' K) K) :
    move r '' K ⊆ side rim K true := by
  obtain ⟨e,he⟩ := (h.translate r).which h.k h.p.isPreconnected h.s d
  cases e
  · obtain ⟨x,hx,xx⟩ := h.k.exists_isMaxOn h.p.nonempty continuous_snd.continuousOn
    let S := {z : Space | x.2+r ≤ z.2} ∩ rim
    have p : IsPreconnected S := by
      rw [show S = tail rim true (x.2+r) by ext; simp [S,tail,sign,and_comm]]
      exact rimR.tailc _ _
    have a : move r x ∈ S := ⟨show x.2+r ≤ x.2+r from le_rfl,move_rim _ (h.s hx)⟩
    have sub : S ⊆ rim \ K := fun z hz => ⟨hz.2,fun h' =>
      (not_le.mpr (lt_add_of_pos_right x.2 hr)) (hz.1.trans (xx h'))⟩
    let R := max (x.2+r) (limitZ K)
    have y : pole true R ∈ S := ⟨show x.2+r ≤ R from le_max_left _ _,pole_rim _ _⟩
    exact (disjoint_left.mp h.cuts (side_take p sub a (he (mem_image_of_mem _ hx)) y)
      (rimR.pole_mem h.k true (le_max_right _ _))).elim
  exact he
end
end OMA.Tube

namespace OMA.Tube
open Set Topology Complex Filter OMA.H11
open scoped ComplexConjugate
noncomputable section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {s : Set X} {a b : X} {t u : Set Y} {d : X × Y → Space} {p : X × Y → Spinor} {f : Y → ℂ}

lemma uniform_near (kt : IsCompact t) {F : X × Y → Z} (cf : ContinuousOn F (s ×ˢ t))
    (ha : a ∈ s) {U : Set Z} (o : IsOpen U) (h : ∀ y ∈ t, F (a,y) ∈ U) :
    ∀ᶠ z in 𝓝[s] a, ∀ y ∈ t, F (z,y) ∈ U := by
  have h' : F ⁻¹' U ∈ 𝓝ˢ[s ×ˢ t] (({a} : Set X) ×ˢ t) := by
    obtain ⟨v,hv,ev⟩ := continuousOn_iff'.mp cf U o
    refine mem_nhdsSetWithin.mpr ⟨v,hv,?_,fun _ hp => (ev.symm.subset hp).1⟩
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x = a at hx
    subst x
    exact (ev.subset (show (a,y) ∈ F ⁻¹' U ∩ (s ×ˢ t) from ⟨h _ hy,ha,hy⟩)).1
  obtain ⟨v,hv,ev⟩ := generalized_tube_lemma_left isCompact_singleton kt h'
  rw [nhdsSetWithin_singleton] at hv
  exact Filter.mem_of_superset hv fun z hz y hy => ev (show (z,y) ∈ v ×ˢ t from ⟨hz,hy⟩)

def Ready (d : X × Y → Space) (p : X × Y → Spinor) (t u : Set Y) (f : Y → ℂ) (a : X) : Prop :=
  ∃ v : Y → Spinor, ContinuousOn v t ∧ (∀ y ∈ t, Spin (d (a,y)) (v y)) ∧
    LogOn u (fun y => ratio (v y) (p (a,y)) / f y)

def passage (d : X × Y → Space) (p : X × Y → Spinor) (a b : X) (y : Y) :=
  ratio (project (d (b,y)) (p (a,y))) (p (b,y))

lemma spin_move (ha : a ∈ s) (hb : b ∈ s) (su : u ⊆ t) (cd : ContinuousOn d (s ×ˢ t))
    (sp : ∀ z ∈ s ×ˢ u, Spin (d z) (p z)) (nd : ∀ z ∈ s ×ˢ t, d z ≠ 0)
    (near : ∀ y ∈ t, NA (d (a,y)) (d (b,y))) (log : LogOn u (passage d p a b))
    (h : Ready d p t u f a) : Ready d p t u f b := by
  obtain ⟨v,cv,ev,lv⟩ := h
  have db : ContinuousOn (fun y => d (b,y)) t :=
    cd.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hb,hy⟩)
  refine ⟨fun y => project (d (b,y)) (v y),project_on db cv,fun y hy => (ev _ hy).step (near _ hy),
    (lv.mul log).congr ?_⟩
  intro y hy
  have ea := (ev _ (su hy)).ratio_smul (sp (a,y) ⟨ha,hy⟩) (nd _ ⟨ha,su hy⟩)
  have m : ∀ (z : ℂ) w q, project w (z • q) = z • project w q := by
    intro z w q
    refine Prod.ext ?_ ?_ <;> simp only [project,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  have w : ∀ (z : ℂ) q r, ratio (z • q) r = z * ratio q r := by
    intro z q r
    simp only [ratio,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring
  have E := congrArg (fun q => ratio (project (d (b,y)) q) (p (b,y))) ea
  simp only [m,w] at E
  dsimp only [passage]
  rw [← E]; ring

lemma nearby (kt : IsCompact t) (cd : ContinuousOn d (s ×ˢ t))
    (nd : ∀ z ∈ s ×ˢ t, d z ≠ 0) (hx : a ∈ s) :
    ∀ᶠ z in 𝓝[s] a, ∀ y ∈ t, NA (d (a,y)) (d (z,y)) ∧ NA (d (z,y)) (d (a,y)) := by
  let D := fun z : X × Y => d (a,z.2)
  have cD : ContinuousOn D (s ×ˢ t) :=
    cd.comp (continuous_const.prodMk continuous_snd).continuousOn (fun _ hz => ⟨hx,hz.2⟩)
  let F := fun z => ‖d z - D z‖ - min ‖d z‖ ‖D z‖
  have cf : ContinuousOn F (s ×ˢ t) :=
    (cd.sub cD).norm.sub ((continuous_fst.min continuous_snd).comp_continuousOn (cd.norm.prodMk cD.norm))
  have hF (y : Y) (hy : y ∈ t) : F (a,y) ∈ Iio (0:ℝ) := by
    rw [mem_Iio]; unfold F
    apply sub_neg.mpr
    simpa only [D,sub_self,norm_zero,min_self] using norm_pos_iff.mpr (nd (a,y) ⟨hx,hy⟩)
  filter_upwards [uniform_near kt cf hx isOpen_Iio hF] with z h
  intro y hy
  have e : ‖d (z,y) - d (a,y)‖ < min ‖d (z,y)‖ ‖d (a,y)‖ := sub_neg.mp (h _ hy)
  exact ⟨fun he => na_of_lt (lt_min_iff.mp e).2 he.1 he.2,
    fun he => na_of_lt (v := d (z,y)) (w := d (a,y)) (by rw [norm_sub_rev]; exact (lt_min_iff.mp e).1) he.1 he.2⟩

lemma uniform_log (ku : IsCompact u) {F : X × Y → ℂ} (cf : ContinuousOn F (s ×ˢ u))
    (ha : a ∈ s) (h : ∀ y ∈ u, F (a,y) ∈ slitPlane) :
    ∀ᶠ z in 𝓝[s] a, LogOn u (fun y => F (z,y)) := by
  filter_upwards [uniform_near ku cf ha isOpen_slitPlane h,self_mem_nhdsWithin] with z hz hs
  exact log_slit (cf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hs,hy⟩)) hz

lemma proj_slit {v : Space} {w : Spinor} (hS : Spin v w) (hn : v ≠ 0) :
    ratio (project v w) w ∈ slitPlane := by
  rw [hS.project_ratio hS,hS.ratio_self,mul_one]
  exact mem_slitPlane_iff.mpr (.inl (by simp [nm_pos hn]))

lemma passage_log (ku : IsCompact u)
    (cd : ContinuousOn d (s ×ˢ u)) (cp : ContinuousOn p (s ×ˢ u))
    (sp : ∀ z ∈ s ×ˢ u, Spin (d z) (p z)) (nd : ∀ z ∈ s ×ˢ u, d z ≠ 0) (hx : a ∈ s) :
    ∀ᶠ z in 𝓝[s] a, LogOn u (passage d p a z) ∧ LogOn u (passage d p z a) := by
  let D := fun z : X × Y => d (a,z.2)
  let P := fun z : X × Y => p (a,z.2)
  have cD : ContinuousOn D (s ×ˢ u) :=
    cd.comp (continuous_const.prodMk continuous_snd).continuousOn (fun _ hz => ⟨hx,hz.2⟩)
  have cP : ContinuousOn P (s ×ˢ u) :=
    cp.comp (continuous_const.prodMk continuous_snd).continuousOn (fun _ hz => ⟨hx,hz.2⟩)
  have c1 := ratio_on (v := d) (project_on cd cP) cp sp
  have c2 := ratio_on (v := D) (project_on cD cp) cP (fun z hz => sp (a,z.2) ⟨hx,hz.2⟩)
  have h1 := uniform_log ku c1 hx (fun y hy => proj_slit (sp (a,y) ⟨hx,hy⟩) (nd (a,y) ⟨hx,hy⟩))
  have h2 := uniform_log ku c2 hx (fun y hy => proj_slit (sp (a,y) ⟨hx,hy⟩) (nd (a,y) ⟨hx,hy⟩))
  exact h1.and h2

lemma transport (hs : IsPreconnected s) (kt : IsCompact t) (ku : IsCompact u)
    (su : u ⊆ t) (cd : ContinuousOn d (s ×ˢ t)) (cp : ContinuousOn p (s ×ˢ u))
    (sp : ∀ z ∈ s ×ˢ u, Spin (d z) (p z)) (nd : ∀ z ∈ s ×ˢ t, d z ≠ 0)
    (ha : a ∈ s) (hb : b ∈ s) (h : Ready d p t u f a) : Ready d p t u f b := by
  refine hs.induction₂' (fun w z => Ready d p t u f w → Ready d p t u f z) (fun x hx => ?_)
    (fun _ _ _ _ _ _ h k r => k (h r)) ha hb h
  have du : s ×ˢ u ⊆ s ×ˢ t := prod_mono_right su
  have hL := passage_log ku (cd.mono du) cp sp (fun z hz => nd z (du hz)) hx
  filter_upwards [nearby kt cd nd hx,hL,self_mem_nhdsWithin] with z hz hq hz'
  exact ⟨spin_move hx hz' su cd sp nd (fun y hy => (hz y hy).1) hq.1,
    spin_move hz' hx su cd sp nd (fun y hy => (hz y hy).2) hq.2⟩
end
end OMA.Tube

namespace OMA.Tube
open Set Topology Complex Filter OMA.H11
noncomputable section

variable {K P C A B : Set Space} {a b : Space}

def Reports (K : Set Space) (a b : Space) (f : Space → ℂ) : Prop :=
  ContinuousOn f K ∧ (∀ x ∈ K, f x ≠ 0) ∧
    LogOn (K ∩ rim) (fun x => f x * mark x b / mark x a)

lemma reporter (k : IsCompact K) (s : K ⊆ cylinder) (p : IsPreconnected P)
    (sp : P ⊆ cylinder) (d : Disjoint P K) (ha : a ∈ P) (hb : b ∈ P)
    (ar : a ∈ rim) (br : b ∈ rim) : ∃ f : Space → ℂ, Reports K a b f := by
  let D := fun z : Space × Space => sec 0 z.2 z.1
  let U := fun z : Space × Space => insideVec 0 z.2 z.1
  have n (z : Space × Space) (hz : z ∈ P ×ˢ K) : D z ≠ 0 := by
    rw [show D z = z.1-z.2 from sec0 _ _]
    exact sub_ne_zero.mpr (fun e => disjoint_left.mp d hz.1 (e.symm ▸ hz.2))
  have i (z : Space × Space) (hz : z ∈ P ×ˢ (K ∩ rim)) : Spin (D z) (U z) :=
    in_spin hz.2.2 (sp hz.1) (n _ ⟨hz.1,hz.2.1⟩)
  have o (z : Space) (hz : z ∈ P) (zr : z ∈ rim) (x) (hx : x ∈ K) :
      Spin (D (z,x)) (outsideVec 0 x z) := out_spin (s hx) zr (n _ ⟨hz,hx⟩)
  have l : Ready D U K (K ∩ rim) (fun x => mark x a) a := by
    refine ⟨fun x => outsideVec 0 x a,
      ((out_cont 0).comp (continuous_id.prodMk continuous_const)).continuousOn,o a ha ar,?_⟩
    exact log_one.congr fun x hx => (div_self ((o a ha ar _ hx.1).ratio_ne
      (i (a,x) ⟨ha,hx⟩) (n _ ⟨ha,hx.1⟩))).symm
  obtain ⟨v,cv,ev,lv⟩ := transport (d := D) (p := U) p k (k.inter_right rim_closed) inter_subset_left
    ((sec_cont 0).comp continuous_swap).continuousOn ((in_cont 0).comp continuous_swap).continuousOn
    i n ha hb l
  refine ⟨fun x => ratio (v x) (outsideVec 0 x b),ratio_on cv
    ((out_cont 0).comp (continuous_id.prodMk continuous_const)).continuousOn (o b hb br),
    fun x hx => (ev x hx).ratio_ne (o b hb br _ hx) (n (b,x) ⟨hb,hx⟩),?_⟩
  exact lv.congr fun x hx => congrArg (· / mark x a)
    ((ev x hx.1).ratio_mul (o b hb br _ hx.1) (i (b,x) ⟨hb,hx⟩) (n (b,x) ⟨hb,hx.1⟩)).symm

lemma Reports.degree {f : Space → ℂ} (r : Reports K a b f)
    (k : IsCompact C) (cs : C ⊆ K ∩ rim) {e t : Bool}
    (ea : a ∈ side rim C e) (eb : b ∈ side rim C t) :
    LogOn C (fun x => f x / x.1 ^ (count e - count t)) := by
  have sub : C ⊆ rim := cs.trans inter_subset_right
  have la := mark_on k sub ea
  have lb := mark_on k sub eb
  refine ((r.2.2.mono cs).mul (la.div lb)).congr ?_
  intro x hx
  have na := (div_ne_zero_iff.mp (la.ne x hx)).1
  have nb := (div_ne_zero_iff.mp (lb.ne x hx)).1
  have nx := rim_ne (sub hx)
  simp only [zpow_sub₀ nx]
  field_simp

lemma Reports.degrees {f : Space → ℂ} (r : Reports K a b f)
    (ra : Ring A) (ha : a ∈ A) (da : Disjoint A K)
    (rb : Ring B) (hb : b ∈ B) (db : Disjoint B K)
    (k : IsCompact C) (p : IsPreconnected C) (cs : C ⊆ K ∩ rim) :
    ∃ n : ℤ, LogOn C (fun x => f x / x.1 ^ n) := by
  have s := cs.trans inter_subset_right
  obtain ⟨e,he⟩ := ra.which k p s (da.mono_right (cs.trans inter_subset_left))
  obtain ⟨t,ht⟩ := rb.which k p s (db.mono_right (cs.trans inter_subset_left))
  exact ⟨_,r.degree k cs (he ha) (ht hb)⟩

end
end OMA.Tube

namespace OMA.Tube
open Set Topology Complex Filter
noncomputable section

variable {X : Type*} [TopologicalSpace X] [T2Space X] {s t u : Set X} {f g : X → ℂ} {x : X}

lemma cc_compact (ks : IsCompact s) (hx : x ∈ s) : IsCompact (connectedComponentIn s x) := by
  haveI := isCompact_iff_compactSpace.mp ks
  rw [connectedComponentIn_eq_image hx]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

lemma cc_connected (hx : x ∈ s) : IsConnected (connectedComponentIn s x) :=
  ⟨⟨x,mem_connectedComponentIn hx⟩,isPreconnected_connectedComponentIn⟩

lemma cc_around (ks : IsCompact s) (hx : x ∈ s) (ot : IsOpen t)
    (h : connectedComponentIn s x ⊆ t) :
    ∃ v : Set X, x ∈ v ∧ v ⊆ s ∧ v ⊆ t ∧ IsClosed v ∧ IsClosed (s \ v) := by
  haveI := isCompact_iff_compactSpace.mp ks
  rw [connectedComponentIn_eq_image hx,image_subset_iff] at h
  obtain ⟨v,hv,xv,sv⟩ := clopen_around (ot.preimage continuous_subtype_val) h
  refine ⟨Subtype.val '' v,⟨⟨x,hx⟩,xv,rfl⟩,fun _ ⟨z,_,e⟩ => e ▸ z.property,
    image_subset_iff.mpr sv,(hv.isClosed.isCompact.image continuous_subtype_val).isClosed,?_⟩
  convert (hv.isOpen.isClosed_compl.isCompact.image continuous_subtype_val).isClosed using 1
  ext y
  constructor
  · rintro ⟨h,hv⟩
    exact ⟨⟨y,h⟩,fun h' => hv ⟨⟨y,h⟩,h',rfl⟩,rfl⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨z.property,fun ⟨a,ha,e⟩ => hz (show z ∈ v by rwa [← Subtype.ext e])⟩

lemma log_near [NormalSpace X] (ks : IsCompact s) (hx : x ∈ s) (cf : ContinuousOn f s)
    (nf : ∀ y ∈ s, f y ≠ 0) (h : LogOn (connectedComponentIn s x) f) :
    ∃ v : Set X, x ∈ v ∧ v ⊆ s ∧ IsClosed v ∧ IsClosed (s \ v) ∧ LogOn v f := by
  obtain ⟨l,cl,el⟩ := h
  obtain ⟨p,cp,ep⟩ := ext_closed (cc_compact ks hx).isClosed cl
  obtain ⟨o,ho,eo⟩ := continuousOn_iff'.mp (cf.div cp.cexp.continuousOn (fun _ _ => exp_ne_zero _))
    slitPlane isOpen_slitPlane
  have sub : connectedComponentIn s x ⊆ o := fun y hy => by
    have hs := connectedComponentIn_subset _ _ hy
    apply (show y ∈ o ∩ s from eo.subset ⟨?_,hs⟩).1
    change f y / exp (p y) ∈ slitPlane
    rw [ep hy,el _ hy,div_self (nf y hs)]
    exact one_mem_slitPlane
  obtain ⟨v,xv,vs,vo,cv,cv'⟩ := cc_around ks hx ho sub
  refine ⟨v,xv,vs,cv,cv',?_⟩
  have L := log_slit ((cf.div cp.cexp.continuousOn (fun _ _ => exp_ne_zero _)).mono vs)
    (fun y hy => (eo.symm.subset ⟨vo hy,vs hy⟩).1)
  exact (L.mul (show LogOn v (fun y => exp (p y)) from ⟨p,cp.continuousOn,fun _ _ => rfl⟩)).congr
    (fun _ _ => div_mul_cancel₀ _ (exp_ne_zero _))

def DegOn (s : Set X) (f g : X → ℂ) (k : X → ℤ) :=
  LogOn s (fun x => f x / g x ^ k x)

lemma degrees [NormalSpace X] (ks : IsCompact s) (cf : ContinuousOn f s) (nf : ∀ x ∈ s, f x ≠ 0)
    (cg : ContinuousOn g s) (ng : ∀ x ∈ s, g x ≠ 0)
    (h : ∀ x ∈ s, ∃ n : ℤ, LogOn (connectedComponentIn s x) (fun y => f y / g y ^ n)) :
    ∃ k : X → ℤ, ContinuousOn k s ∧ DegOn s f g k := by
  classical
  let P := fun w : Set X => ∃ v : Set X, w ⊆ v ∧ v ⊆ s ∧ IsClosed v ∧ IsClosed (s \ v) ∧
    ∃ k : X → ℤ, ContinuousOn k v ∧ DegOn v f g k
  suffices H : P s by
    obtain ⟨v,hv,_,_,_,k,ck,ek⟩ := H
    exact ⟨k,ck.mono hv,LogOn.mono ek hv⟩
  apply ks.induction_on (p := P)
  · exact ⟨∅,subset_rfl,empty_subset _,isClosed_empty,by simpa using ks.isClosed,
      fun _ => 0,continuousOn_const,fun _ => 0,continuousOn_const,by simp⟩
  · rintro a b hab ⟨v,hv,hv'⟩
    exact ⟨v,hab.trans hv,hv'⟩
  · rintro a b ⟨v,av,vs,cv,dv,i,ci,ei⟩ ⟨w,bw,ws,cw,dw,j,cj,ej⟩
    have ce : IsClosed (w \ v) := by
      rw [show w \ v = w ∩ (s \ v) by grind]
      exact cw.inter dv
    obtain ⟨k,ck,ek,ek'⟩ := paste cv ce ci (cj.mono sdiff_subset) (fun _ hx => (hx.2.2 hx.1).elim)
    refine ⟨v ∪ (w \ v),by grind,by grind,cv.union ce,?_,k,ck,?_⟩
    · rw [show s \ (v ∪ (w \ v)) = (s \ v) ∩ (s \ w) by grind]
      exact dv.inter dw
    exact log_disjoint_union cv ce disjoint_sdiff_right
      (LogOn.congr ei fun y hy => by (try dsimp); rw [ek hy])
      ((LogOn.mono ej sdiff_subset).congr fun y hy => by (try dsimp); rw [ek' hy])
  intro x hx
  obtain ⟨n,hn⟩ := h x hx
  obtain ⟨v,xv,vs,cv,dv,lv⟩ := log_near ks hx (cf.div (cg.zpow₀ n (fun _ hy => .inl (ng _ hy)))
    (fun y hy => zpow_ne_zero _ (ng _ hy))) (fun y hy => div_ne_zero (nf _ hy)
      (zpow_ne_zero n (ng _ hy))) hn
  exact ⟨v,mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨_,dv.compl_mem_nhds (fun h => h.2 xv),by grind⟩,
    v,subset_rfl,vs,cv,dv,fun _ => n,continuousOn_const,lv⟩

end
end OMA.Tube

namespace OMA.Tube
open Set Topology Complex Filter
noncomputable section

variable {X : Type*} [TopologicalSpace X] {s t u v : Set X} {f g : X → ℂ}

def Detect (s u : Set X) (g : X → ℂ) (v : Set X) : Prop :=
  ∃ (f : X → ℂ) (k : X → ℤ), ContinuousOn f s ∧ (∀ x ∈ s, f x ≠ 0) ∧
    ContinuousOn k u ∧ DegOn u f g k ∧ ∀ x ∈ v, k x ≠ 0

lemma Detect.union (ku : IsCompact u) (ng : ∀ x ∈ u, g x ≠ 0)
    {w : Set X} (hv : v ⊆ u) (hw : w ⊆ u) (d : Detect s u g v) (e : Detect s u g w) :
    Detect s u g (v ∪ w) := by
  obtain ⟨a,i,ca,na,ci,di,hi⟩ := d
  obtain ⟨b,j,cb,nb,cj,dj,hj⟩ := e
  obtain ⟨N,hN⟩ := ku.bddAbove_image (ci.abs)
  let M := max 0 N + 1
  have hM : 0 < M := by unfold M; omega
  refine ⟨fun x => a x * b x ^ M,fun x => i x + j x * M,
    ca.mul (cb.zpow₀ M (fun _ hx => .inl (nb _ hx))),
    fun x hx => mul_ne_zero (na _ hx) (zpow_ne_zero _ (nb _ hx)),ci.add (cj.mul continuousOn_const),?_,?_⟩
  · refine (LogOn.mul di (LogOn.ipow dj (continuousOn_const (c := M)))).congr fun x hx => ?_
    simp only [div_zpow,← zpow_mul,zpow_add₀ (ng x hx),div_mul_div_comm]
  intro x hx
  have lt : |i x| < M := lt_of_le_of_lt (hN (mem_image_of_mem _ (union_subset hv hw hx)))
    (by unfold M; omega)
  by_cases he : j x = 0
  · simp only [he,zero_mul,add_zero]
    exact hi _ (hx.resolve_right fun h => hj _ h he)
  intro hz
  have hh : i x = -(j x * M) := eq_neg_of_add_eq_zero_left hz
  rw [hh,abs_neg,abs_mul,abs_of_pos hM] at lt
  exact (not_le.mpr lt) (le_mul_of_one_le_left hM.le (by have := abs_pos.mpr he; omega))

lemma Detect.localize (d : Detect s u g {x}) (hx : x ∈ u) :
    ∃ v ∈ 𝓝[u] x, v ⊆ u ∧ Detect s u g v := by
  obtain ⟨a,i,ca,na,ci,di,hi⟩ := d
  exact ⟨{y | i y ≠ 0} ∩ u, inter_mem ((ci _ hx).preimage_mem_nhdsWithin
    (isOpen_ne.mem_nhds (hi x rfl))) self_mem_nhdsWithin,inter_subset_right,
    a,i,ca,na,ci,di,fun y hy => hy.1⟩

lemma Detect.trivial [T2Space X] [NormalSpace X] (ku : IsCompact u)
    (cg : ContinuousOn g u) (ng : ∀ x ∈ u, g x ≠ 0)
    {x : X} (hx : x ∈ u) (h : LogOn (connectedComponentIn u x) g) : Detect s u g {x} := by
  obtain ⟨v,xv,vu,cv,dv,lv⟩ := log_near ku hx cg ng h
  obtain ⟨k,ck,ev,ed⟩ := paste cv dv (continuousOn_const (c := (1:ℤ)))
    (continuousOn_const (c := 0)) (fun _ hy => (hy.2.2 hy.1).elim)
  have eq : v ∪ (u \ v) = u := by grind
  rw [eq] at ck
  refine ⟨fun _ => 1,k,continuousOn_const,fun _ _ => one_ne_zero,ck,?_,?_⟩
  · rw [← eq]
    exact log_disjoint_union cv dv disjoint_sdiff_right
      ((log_one.div lv).congr fun y hy => by simp [ev hy])
      (log_one.congr fun y hy => by simp [ed hy])
  rintro y rfl
  rw [ev xv]; exact one_ne_zero

def Critical (s u : Set X) (g : X → ℂ) (C : Set X) : Prop :=
  ¬ LogOn C g ∧ ∀ f : X → ℂ, ContinuousOn f s → (∀ y ∈ s, f y ≠ 0) →
    (∀ v ⊆ u, IsCompact v → IsConnected v → ∃ n : ℤ, LogOn v (fun y => f y / g y ^ n)) →
    LogOn C f

lemma critical [T2Space X] [NormalSpace X] (ks : IsCompact s) (kt : IsCompact t)
    (hl : Unwind (s ∪ t)) (cg : ContinuousOn g t) (ng : ∀ x ∈ t, g x ≠ 0)
    (bad : ¬ LogOn t g) :
    ∃ C ⊆ s ∩ t, IsCompact C ∧ IsConnected C ∧ Critical s (s ∩ t) g C := by
  let u := s ∩ t
  have ku : IsCompact u := ks.inter_right kt.isClosed
  by_contra hc
  have d (x : X) (hx : x ∈ u) : Detect s u g {x} := by
    by_cases gl : LogOn (connectedComponentIn u x) g
    · exact Detect.trivial ku (cg.mono inter_subset_right) (fun _ hy => ng _ hy.2) hx gl
    have e : ¬ Critical s u g (connectedComponentIn u x) :=
      fun H => hc ⟨_,connectedComponentIn_subset u x,cc_compact ku hx,cc_connected hx,H⟩
    obtain ⟨f,cf,nf,hf,fl⟩ := not_forall.mp (show ¬ ∀ f : X → ℂ, ContinuousOn f s →
        (∀ y ∈ s, f y ≠ 0) → (∀ v ⊆ u, IsCompact v → IsConnected v →
          ∃ n : ℤ, LogOn v (fun y => f y / g y ^ n)) → LogOn (connectedComponentIn u x) f
      from fun h => e ⟨gl,h⟩) |>.imp (fun f h => by simpa only [_root_.not_imp] using h)
    obtain ⟨k,ck,dk⟩ := degrees ku (cf.mono inter_subset_left) (fun _ hy => nf _ hy.1)
      (cg.mono inter_subset_right) (fun _ hy => ng _ hy.2) (fun y hy =>
        hf _ (connectedComponentIn_subset u y) (cc_compact ku hy) (cc_connected hy))
    refine ⟨f,k,cf,nf,ck,dk,?_⟩
    intro y hy ez
    rw [show y = x from hy] at ez
    apply fl
    refine (LogOn.mono dk (connectedComponentIn_subset u x)).congr fun y hy => ?_
    have ey := isPreconnected_connectedComponentIn.constant (ck.mono (connectedComponentIn_subset u x))
      hy (mem_connectedComponentIn hx)
    simp [ey,ez]
  have H : u ⊆ u ∧ Detect s u g u := by
    apply ku.induction_on (p := fun v => v ⊆ u ∧ Detect s u g v)
    · exact ⟨empty_subset _,fun _ => 1,fun _ => 0,continuousOn_const,fun _ _ => one_ne_zero,
        continuousOn_const,log_one.congr (by intro y hy; simp),by simp⟩
    · rintro v w vw ⟨wu,f,k,cf,nf,ck,dk,nk⟩
      exact ⟨vw.trans wu,f,k,cf,nf,ck,dk,fun _ hy => nk _ (vw hy)⟩
    · rintro v w ⟨hv,dv⟩ ⟨hw,dw⟩
      exact ⟨union_subset hv hw,dv.union ku (fun _ hy => ng _ hy.2) hv hw dw⟩
    exact fun x hx => (d x hx).localize hx
  obtain ⟨f,k,cf,nf,ck,dk,nk⟩ := H.2
  exact bad (matched ks kt hl (k := k) ⟨ck,nk⟩ cf nf cg ng dk)
end
end OMA.Tube

namespace OMA.Tube
open Set Topology Complex Filter
noncomputable section

structure Gate (K C : Set Space) : Prop where
  k : IsCompact K
  p : IsConnected K
  s : K ⊆ cylinder
  r : Ring C
  sub : C ⊆ K
  block : ∀ {P A B : Set Space}, IsCompact P → IsPreconnected P → P ⊆ cylinder →
    Disjoint P K → Ring A → A ⊆ P → A ⊆ side rim C false →
    Ring B → B ⊆ P → B ⊆ side rim C true → False

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  {F G Q : Set X} {R : X → Space} {g : X → ℂ}

lemma map_gate (kF : IsCompact F) (cR : ContinuousOn R F) (sR : MapsTo R F cylinder)
    (rR : MapsTo R (F ∩ G) rim) (e : EqOn g (fun x => (R x).1) (F ∩ G))
    (hQ : Q ⊆ F ∩ G) (kQ : IsCompact Q) (pQ : IsConnected Q)
    (hq : Critical F (F ∩ G) g Q) :
    ∃ K ⊆ R '' F, ∃ C, Gate K C := by
  have qf := hQ.trans inter_subset_left
  obtain ⟨z,hz⟩ := pQ.nonempty
  let W := connectedComponentIn F z
  let K := R '' W
  let C := R '' Q
  have qw : Q ⊆ W := pQ.isPreconnected.subset_connectedComponentIn hz qf
  have wf : W ⊆ F := connectedComponentIn_subset _ _
  have nc : ¬ LogOn C Prod.fst := fun l => hq.1 (((l.comp (cR.mono qf) (mapsTo_image _ _))).congr
    (fun x hx => (e (hQ hx)).symm))
  have r : Ring C := ⟨kQ.image_of_continuousOn (cR.mono qf),pQ.image R (cR.mono qf),
    (rR.mono_left hQ).image_subset,nc⟩
  refine ⟨K,image_mono wf,C,(cc_compact kF (qf hz)).image_of_continuousOn (cR.mono wf),
    (cc_connected (qf hz)).image R (cR.mono wf),(sR.mono_left wf).image_subset,r,image_mono qw,?_⟩
  intro P A B kp pp sp dp ra ap al rb bp br
  obtain ⟨a,ha⟩ := ra.p.nonempty
  obtain ⟨b,hb⟩ := rb.p.nonempty
  obtain ⟨O,oO,eO⟩ := continuousOn_iff'.mp cR _ kp.isClosed.isOpen_compl
  have wo : W ⊆ O := fun x hx => (eO.subset ⟨disjoint_right.mp dp (mem_image_of_mem _ hx),wf hx⟩).1
  obtain ⟨V,zv,vf,vo,cv,dv⟩ := cc_around kF (qf hz) oO wo
  have qv : Q ⊆ V := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp pQ.isPreconnected V (F \ V)
      cv dv (by grind) (by grind) with h|h
    · exact h
    exact (False.elim ((h hz).2 zv))
  let T := R '' V
  have ds : Disjoint P T := disjoint_right.mpr (by
    rintro _ ⟨x,hx,rfl⟩
    exact (eO.symm.subset ⟨vo hx,vf hx⟩).1)
  obtain ⟨f,hf⟩ := reporter ((kF.of_isClosed_subset cv vf).image_of_continuousOn (cR.mono vf))
    ((sR.mono_left vf).image_subset) pp sp ds (ap ha) (bp hb) (ra.s ha) (rb.s hb)
  obtain ⟨u,cu,uv,ud⟩ := paste cv dv (hf.1.comp (cR.mono vf) (mapsTo_image R V))
    (continuousOn_const (c := (1:ℂ))) (fun _ hx => (hx.2.2 hx.1).elim)
  rw [show V ∪ (F \ V) = F by grind] at cu
  have nu (x : X) (hx : x ∈ F) : u x ≠ 0 := by
    by_cases xv : x ∈ V
    · rw [uv xv]; exact hf.2.1 _ (mem_image_of_mem _ xv)
    rw [ud ⟨hx,xv⟩]; exact one_ne_zero
  have lu : LogOn Q u := by
    refine hq.2 u cu nu ?_
    intro D sd kd pd
    have df := sd.trans inter_subset_left
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp pd.isPreconnected V (F \ V)
      cv dv (by grind) (by grind) with h|h
    · have cr := cR.mono df
      obtain ⟨n,ln⟩ := hf.degrees ra ha (ds.mono_left ap) rb hb (ds.mono_left bp)
        (kd.image_of_continuousOn cr) (pd.isPreconnected.image _ cr)
        (subset_inter (image_mono h) (rR.mono_left sd).image_subset)
      exact ⟨n,(ln.comp cr (mapsTo_image _ _)).congr fun x hx => by
        simp only [uv (h hx),e (sd hx),Function.comp_apply]⟩
    exact ⟨0,log_one.congr fun x hx => by simp [ud (h hx)]⟩
  have lc : LogOn C (fun x => f x / x.1) := by
    simpa [count] using hf.degree r.k (subset_inter (image_mono qv) r.s) (al ha) (br hb)
  have lq := lc.comp (cR.mono qf) (mapsTo_image R Q)
  refine hq.1 ((lu.div lq).congr fun x hx => ?_)
  simp only [uv (qv hx),e (hQ hx),Function.comp_apply]
  exact div_div_cancel₀ (hf.2.1 _ (mem_image_of_mem _ (qv hx)))

end
end OMA.Tube

namespace OMA.Tube
open Set Topology Filter OMA.H5
noncomputable section

abbrev Time := unitInterval
abbrev Tile := Time × Time

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {s t : Set X}
  {a b : X} {f : X → ℂ}

def Agree (f g : Time → ℂ) : Prop :=
  ∀ (p q : Time → ℂ), Continuous p → Continuous q →
    (∀ t, Complex.exp (p t) = f t) → (∀ t, Complex.exp (q t) = g t) →
    p 0 = q 0 → p 1 = q 1

lemma agree_boundary {s : Set Tile} {L : Tile → ℂ}
    (bottom : ∀ z, ((0:Time),z) ∈ s) (top : ∀ z, ((1:Time),z) ∈ s)
    (left : ∀ z, (z,(0:Time)) ∈ s) (right : ∀ z, (z,(1:Time)) ∈ s)
    (el : ∀ z, L (z,0) = L (0,0)) (er : ∀ z, L (z,1) = L (0,1)) (h : LogOn s L) :
    Agree (fun z => L (0,z)) (fun z => L (1,z)) := by
  obtain ⟨k,ck,ek⟩ := h
  have c (x : Time) (hx : ∀ z, (x,z) ∈ s) : ContinuousOn (fun z => k (x,z)) univ :=
    ck.comp (continuous_const.prodMk continuous_id).continuousOn (fun z _ => hx z)
  have v (x : Time) (hx : ∀ z, (z,x) ∈ s) (e : ∀ z, L (z,x) = L (0,x)) :
      k (1,x) = k (0,x) := by
    have g : ContinuousOn (fun z => k (z,x)) univ :=
      ck.comp (continuous_id.prodMk continuous_const).continuousOn (fun z _ => hx z)
    exact log_unique isPreconnected_univ g (continuousOn_const (c := k (0,x)))
      (fun z _ => (ek _ (hx z)).trans ((e z).trans (ek _ (hx 0)).symm)) (mem_univ 0) (mem_univ 1) rfl
  intro p q cp cq ep eq e0
  have cmp (a : Time) (ha : ∀ z, (a,z) ∈ s) (l : Time → ℂ) (cl : Continuous l)
      (ee : ∀ z, Complex.exp (l z) = L (a,z)) :
      l 1 - k (a,1) = l 0 - k (a,0) :=
    log_unique_const isPreconnected_univ (cl.continuousOn.sub (c a ha))
      (fun z _ => by simp only [Pi.sub_apply,Complex.exp_sub,ee z,ek _ (ha z)]
                     rw [← ee z]; exact div_self (Complex.exp_ne_zero _)) (mem_univ 1) (mem_univ 0)
  have e := cmp 1 top q cq eq
  rw [v 0 left el,v 1 right er,← e0] at e
  exact sub_left_inj.mp ((cmp 0 bottom p cp ep).trans e.symm)

def Coherent (s : Set X) (f : X → ℂ) : Prop :=
  ∀ a b : X, ∀ p q : Path a b, (∀ z, p z ∈ s) → (∀ z, q z ∈ s) →
    Agree (fun z => f (p z)) (fun z => f (q z))

lemma coherent_log [PathConnectedSpace X] [LocallyPathConnectedSpace X] (cf : Continuous f)
    (nf : ∀ x, f x ≠ 0) (h : Coherent univ f) : LogOn univ f := by
  let F : C(X,{z : ℂ // z ≠ 0}) := ⟨fun x => ⟨f x,nf x⟩,cf.subtype_mk _⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let w := Complex.log (f x)
  have he : (⟨Complex.exp w,Complex.exp_ne_zero w⟩ : {z : ℂ // z ≠ 0}) = F x :=
    Subtype.ext (Complex.exp_log (nf x))
  have cov := Complex.isCoveringMap_exp
  obtain ⟨l,⟨_,el⟩,_⟩ := cov.isLocalHomeomorph.existsUnique_continuousMap_lifts F x w he
    (fun γ γ0 => by
      have e : F.comp γ 0 = (⟨Complex.exp w,Complex.exp_ne_zero w⟩ : {z : ℂ // z ≠ 0}) :=
        (congrArg F γ0).trans he.symm
      obtain ⟨l,el,hl⟩ := cov.exists_path_lifts (F.comp γ) w e
      exact ⟨l,hl,el⟩)
    (fun p q u v hp hq hu hv eu ev e => by
      let γ : Path x (p 1) := ⟨p,hp,rfl⟩
      let δ : Path x (p 1) := ⟨q,hq,e.symm⟩
      exact h _ _ γ δ (fun _ => trivial) (fun _ => trivial) u v
        u.continuous v.continuous (fun z => congrArg Subtype.val (congrFun eu z))
        (fun z => congrArg Subtype.val (congrFun ev z)) (hu.trans hv.symm))
  exact ⟨l,l.continuous.continuousOn,fun y _ => congrArg Subtype.val (congrFun el y)⟩

lemma coherent_on [PathConnectedSpace s] [LocallyPathConnectedSpace s]
    (cf : ContinuousOn f s) (nf : ∀ x ∈ s, f x ≠ 0) (h : Coherent s f) : LogOn s f := by
  classical
  obtain ⟨l,c,e⟩ := coherent_log cf.domRestrict (fun x => nf _ x.property)
    (fun a b p q _ _ => h _ _ (p.map continuous_subtype_val) (q.map continuous_subtype_val)
      (fun z => (p z).property) (fun z => (q z).property))
  refine ⟨fun x => if hx : x ∈ s then l ⟨x,hx⟩ else 0, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert continuousOn_univ.mp c using 1
    ext x
    simp
  · simp only [dif_pos hx]
    exact e ⟨x,hx⟩ trivial

lemma two_paths {p q : Path a b} (sub : s ⊆ t)
    (fill : ∀ (a : X) (γ : Path a a), (∀ z, γ z ∈ s) → HomIn t γ (Path.refl a))
    (hp : ∀ z, p z ∈ s) (hq : ∀ z, q z ∈ s) : HomIn t p q := by
  have hp' : ∀ z, p z ∈ t := fun z => sub (hp z)
  have hq' : ∀ z, q z ∈ t := fun z => sub (hq z)
  have k := fill _ _ (trans_mem (symm_mem hp) hq)
  exact (homIn_trans_refl hp').symm.trans (((HomIn.refl hp').comp k.symm).trans
    (by simpa using homIn_symm_cancel (symm_mem hp') hq'))

lemma tile_log : Unwind (univ : Set Tile) := by
  intro f cf nf
  haveI : ContractibleSpace Time := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,by simp⟩
  haveI : LocallyPathConnectedSpace Time := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace _
  exact log_of_simple (continuousOn_univ.mp cf) (fun x => nf x trivial)
end
end OMA.Tube
namespace OMA.Tube
open Set Topology Filter OMA.H5
noncomputable section

variable {X K S U : Set Space} {a b : Space} {f : Space → ℂ}

lemma cc_lp (r : Road X) (k : IsClosed K) (ha : a ∈ X \ K) :
    LocallyPathConnectedSpace (connectedComponentIn (X \ K) a) := by
  haveI := r.lp
  obtain ⟨o,ho,e⟩ := cc_rel r k ha
  have sub : connectedComponentIn (X \ K) a ⊆ X := (connectedComponentIn_subset _ _).trans sdiff_subset
  apply (IsOpenEmbedding.inclusion sub ?_).locallyPathConnectedSpace
  rw [← e,preimage_inter,show (Subtype.val : X → Space) ⁻¹' X = univ by ext z; simp,
    univ_inter]
  exact ho.preimage continuous_subtype_val

lemma log_connected (r : Road X) (k : IsClosed K) (p : IsConnected S) (s : S ⊆ X \ K)
    (cf : ContinuousOn f (X \ K)) (nf : ∀ x ∈ X \ K, f x ≠ 0)
    (h : Coherent (X \ K) f) : LogOn S f := by
  obtain ⟨z,hz⟩ := p.nonempty
  let C := connectedComponentIn (X \ K) z
  haveI := cc_lp r k (s hz)
  haveI := isConnected_iff_connectedSpace.mp (cc_connected (s hz))
  haveI : PathConnectedSpace C := .of_locallyPathConnectedSpace
  have sub : C ⊆ X \ K := connectedComponentIn_subset _ _
  refine LogOn.mono (coherent_on (cf.mono sub) (fun _ hx => nf _ (sub hx)) ?_)
    (p.isPreconnected.subset_connectedComponentIn hz s)
  exact fun _ _ p q hp hq => h _ _ p q (fun z => sub (hp z)) (fun z => sub (hq z))

lemma compact_join (r : Road X) (k : IsClosed K) (p : IsPreconnected S) (s : S ⊆ X \ K)
    (ha : a ∈ S) (hb : b ∈ S) :
    ∃ P ⊆ X \ K, IsCompact P ∧ IsPreconnected P ∧ a ∈ P ∧ b ∈ P := by
  let C := connectedComponentIn (X \ K) a
  haveI := cc_lp r k (s ha)
  haveI := isConnected_iff_connectedSpace.mp (cc_connected (s ha))
  haveI : PathConnectedSpace C := .of_locallyPathConnectedSpace
  let x : C := ⟨a,mem_connectedComponentIn (s ha)⟩
  let y : C := ⟨b,p.subset_connectedComponentIn ha s hb⟩
  let γ := PathConnectedSpace.somePath x y
  let g : Time → Space := fun t => (γ t).val
  have cg : Continuous g := continuous_subtype_val.comp γ.continuous
  refine ⟨range g,range_subset_iff.mpr (fun t => connectedComponentIn_subset _ _ (γ t).property),
    isCompact_range cg,isPreconnected_range cg,⟨0,?_⟩,⟨1,?_⟩⟩
  · exact congrArg Subtype.val γ.source
  exact congrArg Subtype.val γ.target

end
end OMA.Tube

namespace OMA.Tube
open Set Topology Filter
noncomputable section

variable {F : Space → ℝ} {K : Set Space} {x : Space}

structure Pitch (F : Space → ℝ) : Prop where
  c : Continuous F
  add : ∀ x, F (up x) = F x + 1

lemma Pitch.period (h : Pitch F) (x : Space) (i : ℤ) : F (move i x) = F x + i := by
  let G := fun t : ℝ => F (move t x) - t
  have hp : Function.Periodic G 1 := by
    intro t
    dsimp [G]
    rw [add_comm t 1,← move_add,show move 1 = up from rfl,h.add]
    ring
  have e := (hp.int_mul i) 0
  simp only [G,mul_one,zero_add,move_zero,sub_zero] at e
  exact sub_eq_iff_eq_add.mp e

lemma Pitch.error (h : Pitch F) : ∃ R : ℝ, ∀ x ∈ cylinder, |F x - x.2| ≤ R := by
  have k := (isCompact_closedBall (0:ℂ) 5).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))
  obtain ⟨R,hR⟩ := k.exists_bound_of_continuousOn (h.c.sub continuous_snd).continuousOn
  refine ⟨R,fun x hx => ?_⟩
  have hb := hR (move ((-⌊x.2⌋ : ℤ):ℝ) x) (by
    rw [mem_prod,move_fst,move_snd,Int.cast_neg]
    refine ⟨mem_closedBall_zero_iff.mpr hx,?_,?_⟩
    · linarith [Int.floor_le x.2]
    linarith [Int.lt_floor_add_one x.2])
  simp only [Pi.sub_apply,h.period,move_snd,add_sub_add_right_eq_sub,Real.norm_eq_abs] at hb
  exact hb

def slab (F : Space → ℝ) (r : ℝ) := {x ∈ cylinder | |F x| ≤ r}
def block (r : ℝ) := Metric.closedBall (0:ℂ) 5 ×ˢ Icc (-r) r

lemma block_k (r : ℝ) : IsCompact (block r) := (isCompact_closedBall _ _).prod isCompact_Icc
lemma block_s (r : ℝ) : block r ⊆ cylinder := fun _ hx => mem_closedBall_zero_iff.mp hx.1
lemma block_in {r : ℝ} (hx : x ∈ cylinder) (h : |x.2| ≤ r) : x ∈ block r :=
  ⟨mem_closedBall_zero_iff.mpr hx,abs_le.mp h⟩

lemma block_log {r : ℝ} (hr : 0 ≤ r) : Unwind (block r) := by
  have c : Convex ℝ (block r) := (convex_closedBall _ _).prod (convex_Icc _ _)
  haveI := c.locallyPathConnectedSpace _
  haveI := c.contractibleSpace ⟨(0,0),block_in (by simp [cylinder]) (by simpa using hr)⟩
  exact fun _ => log_of_set

lemma Pitch.slab_k (h : Pitch F) (r : ℝ) : IsCompact (slab F r) := by
  obtain ⟨R,hR⟩ := h.error
  refine (block_k (R+r)).of_isClosed_subset (cylinder_closed.inter (isClosed_le h.c.abs continuous_const)) ?_
  intro x hx
  refine block_in hx.1 ?_
  have a := abs_le.mp (hR _ hx.1)
  have b := abs_le.mp hx.2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma Pitch.low_high (h : Pitch F) (e : Bool) (r : ℝ) :
    ∃ R : ℝ, ∀ x ∈ tail cylinder e R, r < sign e (F x) := by
  obtain ⟨C,hC⟩ := h.error
  refine ⟨r+C+1,fun x hx => ?_⟩
  have l := abs_le.mp (hC x hx.1)
  have m := hx.2
  cases e <;> simp only [sign,Bool.false_eq_true,↓reduceIte] at m ⊢ <;> linarith

lemma Pitch.zero_ring (h : Pitch F) : ∃ C, Ring C ∧ ∀ x ∈ C, F x = 0 := by
  let K := {x ∈ rim | F x = 0}
  have k : IsCompact K := (h.slab_k 0).of_isClosed_subset
    (rim_closed.inter (isClosed_eq h.c continuous_const)) (fun _ hx => ⟨rim_sub hx.1,by simp [hx.2]⟩)
  have far (e : Bool) : ∃ y ∈ side rim K e, 0 < sign e (F y) := by
    obtain ⟨R,hR⟩ := h.low_high e 0
    let L := max R (limitZ K)
    exact ⟨pole e L,rimR.pole_mem k e (le_max_right _ _),hR _
      ⟨rim_sub (pole_rim _ _),by rw [pole_height]; exact le_max_left _ _⟩⟩
  have cut : Cuts rim K := by
    apply disjoint_left.mpr
    intro z hz he
    obtain ⟨x,hx,xx⟩ := far false
    obtain ⟨y,hy,yy⟩ := far true
    have hy' := side_take (side_pc _ _ _) (side_sub _ _ _) he hz hy
    obtain ⟨w,hw,ew⟩ := (side_pc rim K false).intermediate_value hx hy' h.c.continuousOn
      (show (0:ℝ) ∈ Icc (F x) (F y) from ⟨(neg_pos.mp xx).le,le_of_lt yy⟩)
    exact side_not hw ⟨side_x hw,ew⟩
  obtain ⟨C,hC,r⟩ := ring_of_cuts k (show K ⊆ rim from fun _ hx => hx.1) cut
  exact ⟨C,r,fun _ hx => (hC hx).2⟩

variable {Y : Type*} [TopologicalSpace Y] {j : Space → Y} {f : Y → ℝ}

def outer (j : Space → Y) := (j '' {x | ‖x.1‖ < 5})ᶜ
def inner (j : Space → Y) := j '' cylinder
lemma outer_cls (hj : IsOpenEmbedding j) : IsClosed (outer j) :=
  (hj.isOpenMap _ (isOpen_lt continuous_fst.norm continuous_const)).isClosed_compl
lemma in_or_out (j : Space → Y) : inner j ∪ outer j = univ := by
  refine eq_univ_of_forall fun y => or_iff_not_imp_right.mpr ?_
  intro h
  obtain ⟨x,hx,rfl⟩ := not_not.mp h
  exact ⟨x,show ‖x.1‖ ≤ 5 from le_of_lt hx,rfl⟩
lemma rim_out (hj : IsOpenEmbedding j) (hx : x ∈ rim) : j x ∈ outer j := by
  rintro ⟨y,hy,e⟩
  exact (ne_of_lt hy) ((congrArg (fun z : Space => ‖z.1‖) (hj.injective e)).trans hx)

lemma inv_cont (hj : IsOpenEmbedding j) : ContinuousOn (Function.invFun j) (range j) := by
  rw [hj.isEmbedding.continuousOn_iff]
  exact continuousOn_id.congr fun y hy => Function.invFun_eq hy

lemma inv_inside (hj : IsOpenEmbedding j) :
    MapsTo (Function.invFun j) (inner j) cylinder := by
  rintro _ ⟨x,hx,rfl⟩
  rwa [Function.leftInverse_invFun hj.injective x]

lemma inv_on_rim (hj : IsOpenEmbedding j) :
    MapsTo (Function.invFun j) (inner j ∩ outer j) rim := by
  rintro _ ⟨⟨x,hx,rfl⟩,ho⟩
  rw [Function.leftInverse_invFun hj.injective x]
  exact le_antisymm hx (not_lt.mp (fun h => ho ⟨x,h,rfl⟩))

lemma inner_cls [T2Space Y] (hj : IsOpenEmbedding j) (hf : Continuous f) (h : Pitch (f ∘ j)) :
    IsClosed (inner j) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro y hy
  let r := |f y| + 1
  have u := (isOpen_lt hf.abs (continuous_const (y := r))).mem_nhds
    (show y ∈ {z | |f z| < r} from lt_add_one |f y|)
  have v := ((h.slab_k r).image hj.continuous).isClosed.compl_mem_nhds
    (x := y) (fun ⟨x,hx,e⟩ => hy ⟨x,hx.1,e⟩)
  filter_upwards [u,v] with z hu hv
  rintro ⟨x,hx,rfl⟩
  exact hv ⟨x,⟨hx,show |f (j x)| ≤ r from le_of_lt hu⟩,rfl⟩

end
end OMA.Tube

namespace OMA.Tube
open Set Topology Complex Filter OMA.H11
open scoped ComplexConjugate
noncomputable section

def capV (x : Space) : Space :=
  (↑(2*(5-‖x.1‖)) * x.1, ‖x.1‖^2 - (5-‖x.1‖)^2)
def capP (x : Space) : Spinor := (x.1, ↑(5-‖x.1‖))
lemma capV_c : Continuous capV := by unfold capV; fun_prop
lemma capP_c : Continuous capP := by unfold capP; fun_prop

lemma capV_rim {x : Space} (hx : x ∈ rim) : capV x = (0,25) := by
  change ‖x.1‖ = 5 at hx
  norm_num [capV,hx]

lemma capV_nm (x : Space) : nm (capV x) = ‖x.1‖ ^ 2 + (5-‖x.1‖)^2 := by
  simp only [nm,capV]
  rw [normSq_mul,normSq_ofReal,normSq_eq_norm_sq]
  rw [show 2 * (5-‖x.1‖) * (2*(5-‖x.1‖)) * ‖x.1‖^2 + (‖x.1‖^2-(5-‖x.1‖)^2)^2 =
    (‖x.1‖^2+(5-‖x.1‖)^2)^2 by ring,Real.sqrt_sq (by positivity)]

lemma capV_ne (x : Space) : capV x ≠ 0 := by
  intro h
  have e := capV_nm x
  rw [h,show nm 0 = 0 by simp [nm]] at e
  nlinarith [sq_nonneg (‖x.1‖-5/2)]

lemma cap_spin (x : Space) : Spin (capV x) (capP x) := by
  refine ⟨?_,?_,?_⟩
  · by_cases h : x.1 = 0
    · right; norm_num [capP,h]
    exact .inl h
  · rw [capV_nm]
    simp only [capV,capP]
    push_cast
    ring
  rw [capV_nm]
  simp only [capV,capP,map_mul,conj_ofReal,mul_assoc,mul_comm (conj x.1) x.1,mul_conj,normSq_eq_norm_sq]
  push_cast
  ring

lemma north : Spin (0,25) (1,0) := by
  refine ⟨.inl one_ne_zero,?_,?_⟩ <;> simp [nm_vert (by norm_num : (0:ℝ)<25)]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {j : Space → Y} {f : Y → ℝ}

def Expansion (Y : Type*) [TopologicalSpace Y] :=
  ∀ K : Set Y, IsCompact K → ∃ h : Space → Y, IsOpenEmbedding h ∧ K ⊆ range h

lemma spin_on_compact (ex : Expansion Y) {K : Set Y} (k : IsCompact K)
    {D : Y → Space} (cD : Continuous D) (nD : ∀ y, D y ≠ 0) {z : Y} (hz : z ∈ K)
    (ez : D z = (0,25)) :
    ∃ p : Y → Spinor, ContinuousOn p K ∧ ∀ x ∈ K, Spin (D x) (p x) := by
  obtain ⟨h,eh,kh⟩ := ex K k
  let r := Function.invFun h
  let F := fun q : ℝ × Y => D (h ((1-q.1) • r z + q.1 • r q.2))
  have cr : ContinuousOn (fun q : ℝ × Y => r q.2) (univ ×ˢ K) :=
    (inv_cont eh).comp continuous_snd.continuousOn (fun _ h => kh h.2)
  have cf : ContinuousOn F (univ ×ˢ K) := (cD.comp eh.continuous).comp_continuousOn
    (((continuous_const.sub continuous_fst).continuousOn.smul continuousOn_const).add
      (continuous_fst.continuousOn.smul cr))
  let P : ℝ × Y → Spinor := fun _ => (1,0)
  have ha : Ready F P K ∅ (fun _ => 1) 0 := by
    refine ⟨fun _ => (1,0),continuousOn_const,fun y _ => ?_,fun _ => 0,continuousOn_const,by simp⟩
    simpa [F,r,Function.invFun_eq (kh hz),ez] using north
  obtain ⟨p,cp,ep,_⟩ := transport (d := F) (p := P) isPreconnected_univ k isCompact_empty
    (empty_subset _) cf continuousOn_const (fun _ hx => hx.2.elim) (fun _ _ => nD _)
    (mem_univ 0) (mem_univ 1) ha
  refine ⟨p,cp,fun y hy => ?_⟩
  simpa [F,r,Function.invFun_eq (kh hy)] using ep y hy

lemma cap_field (hj : IsOpenEmbedding j) (hf : Continuous f) (h : Pitch (f ∘ j)) :
    ∃ D : Y → Space, Continuous D ∧ (∀ y, D y ≠ 0) ∧
      (∀ x ∈ cylinder, D (j x) = capV x) ∧ ∀ y ∈ outer j, D y = (0,25) := by
  obtain ⟨D,cd,ed,eo⟩ := paste (inner_cls hj hf h) (outer_cls hj)
    (capV_c.comp_continuousOn ((inv_cont hj).mono (image_subset_range j cylinder)))
    (continuousOn_const (c := ((0,25) : Space))) (fun _ hx => capV_rim (inv_on_rim hj hx))
  rw [in_or_out] at cd
  refine ⟨D,continuousOn_univ.mp cd,fun y => ?_,fun x hx => ?_,fun y hy => eo hy⟩
  · have hv : y ∈ inner j ∪ outer j := by rw [in_or_out]; exact trivial
    rcases hv with v|v
    · rw [ed v]; exact capV_ne _
    rw [eo v]; norm_num
  rw [ed (mem_image_of_mem _ hx)]
  exact congrArg capV (Function.leftInverse_invFun hj.injective x)

lemma outside_character (hj : IsOpenEmbedding j) (hf : Continuous f) (h : Pitch (f ∘ j))
    (ex : Expansion Y) {K : Set Y} (k : IsCompact K) :
    ∃ a : Y → ℂ, ContinuousOn a (K ∩ outer j) ∧ (∀ y ∈ K ∩ outer j, a y ≠ 0) ∧
      ∃ l : Space → ℂ, Continuous l ∧
        ∀ x ∈ rim, j x ∈ K → a (j x) = exp (l x) * x.1 := by
  obtain ⟨D,cD,nD,eD,oD⟩ := cap_field hj hf h
  obtain ⟨R,hR⟩ := compact_z ((k.inter_right (inner_cls hj hf h)).image_of_continuousOn
    ((inv_cont hj).mono (inter_subset_right.trans (image_subset_range j cylinder))))
  let L := max 0 R
  let S := K ∪ j '' block L
  have z : (5,0) ∈ block L := block_in (rim_sub (pole_rim true 0)) (by
    change |(0:ℝ)| ≤ L
    rw [abs_zero]; exact le_max_left _ _)
  have ez : D (j (5,0)) = (0,25) := oD _ (rim_out hj (pole_rim true 0))
  obtain ⟨p,cp,sp⟩ := spin_on_compact ex (show IsCompact S from k.union ((block_k L).image hj.continuous))
    cD nD (Or.inr (mem_image_of_mem j z)) ez
  have sm : MapsTo j (block L) S := fun _ hx => Or.inr (mem_image_of_mem j hx)
  have sp' (x) (hx : x ∈ block L) : Spin (capV x) (p (j x)) :=
    (eD x (block_s L hx)) ▸ sp _ (sm hx)
  obtain ⟨l,cl,el⟩ := block_log (le_max_left 0 R) _
    (ratio_on (v := capV) (cp.comp hj.continuous.continuousOn sm) capP_c.continuousOn (fun x _ => cap_spin x))
    (fun x hx => (sp' _ hx).ratio_ne (cap_spin x) (capV_ne x))
  obtain ⟨m,cm,em⟩ := ext_closed (block_k L).isClosed cl
  refine ⟨fun y => (p y).1,cp.fst.mono (inter_subset_left.trans subset_union_left),fun y hy =>
    (sp _ (.inl hy.1)).first_ne (by rw [oD y hy.2]; norm_num),m,cm,?_⟩
  intro x hx hk
  have hz := hR _ (mem_image_of_mem (Function.invFun j)
    (show j x ∈ K ∩ inner j from ⟨hk,mem_image_of_mem _ (rim_sub hx)⟩))
  rw [Function.leftInverse_invFun hj.injective x] at hz
  have xl := block_in (r := L) (rim_sub hx) (hz.le.trans (le_max_right _ _))
  rw [em xl,el x xl]
  exact ((sp' x xl).ratio_first (cap_spin x) (capV_ne x)).symm
end
end OMA.Tube

namespace OMA.Tube
open Set Topology Complex Filter OMA.H5
noncomputable section

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {j : Space → Y} {f : Y → ℝ}
  {B : ℝ} {a b : Space} {p q : Path a b}

def Fills (f : Y → ℝ) (r R : ℝ) : Prop :=
  ∀ (a : Y) (γ : Path a a), (∀ t, |f (γ t)| < r) →
    HomIn {y | |f y| < R} γ (Path.refl a)

lemma Fills.two {r R : ℝ} (h : Fills f r R) (le : r ≤ R) (hj : Continuous j)
    (hp : ∀ t, |f (j (p t))| < r) (hq : ∀ t, |f (j (q t))| < r) :
    HomIn {y | |f y| < R} (p.map hj) (q.map hj) :=
  two_paths (s := {y | |f y| < r}) (fun _ hy => lt_of_lt_of_le hy le) h hp hq

lemma bad_pair {F : Space → ℝ} (h : Pitch F) :
    ∃ (a b : Space) (p q : Path a b),
      (∀ t, p t ∈ rim ∧ |F (p t)| < 1) ∧ (∀ t, q t ∈ rim ∧ |F (q t)| < 1) ∧
      ¬ Agree (fun z => (p z).1) (fun z => (q z).1) := by
  obtain ⟨C,r,hc⟩ := h.zero_ring
  let K := {x | 1 ≤ |F x|}
  have h0 : C ⊆ rim \ K := fun x hx => ⟨r.s hx,by simp [K,hc _ hx]⟩
  by_contra nh
  refine r.bad (log_connected rimR (isClosed_le continuous_const h.c.abs) r.p h0
    continuous_fst.continuousOn (fun x hx => rim_ne hx.1) ?_)
  exact fun a b p q hp hq => Classical.byContradiction fun z => nh ⟨a,b,p,q,
    fun t => ⟨(hp t).1,lt_of_not_ge (hp t).2⟩,
    fun t => ⟨(hq t).1,lt_of_not_ge (hq t).2⟩,z⟩

lemma tile_character (hj : IsOpenEmbedding j) (hf : Continuous f) (h : Pitch (f ∘ j))
    (ex : Expansion Y) {H : Tile → Y} (ch : Continuous H) :
    ∃ g : Tile → ℂ, ContinuousOn g (H ⁻¹' outer j) ∧ (∀ y ∈ H ⁻¹' outer j, g y ≠ 0) ∧
      ∀ z : Tile, ∀ x ∈ rim, H z = j x → g z = x.1 := by
  obtain ⟨a,ca,na,l,cl,el⟩ := outside_character hj hf h ex (isCompact_range ch)
  have ci : ContinuousOn (Function.invFun j ∘ H) (H ⁻¹' inner j) :=
    (inv_cont hj).comp ch.continuousOn (fun _ hx => image_subset_range j cylinder hx)
  obtain ⟨m,cm,em⟩ := ext_closed ((inner_cls hj hf h).preimage ch) (cl.comp_continuousOn ci)
  have mt : MapsTo H (H ⁻¹' outer j) (range H ∩ outer j) := fun x hx => ⟨mem_range_self x,hx⟩
  refine ⟨fun z => a (H z) / exp (m z),
    (ca.comp ch.continuousOn mt).div cm.cexp.continuousOn (fun _ _ => exp_ne_zero _),
    fun z hz => div_ne_zero (na _ (mt hz)) (exp_ne_zero _),?_⟩
  intro z x hx e
  have hz : z ∈ H ⁻¹' inner j := show H z ∈ inner j from e.symm ▸ mem_image_of_mem j (rim_sub hx)
  dsimp only
  rw [em hz,e,el x hx ⟨z,e⟩]
  simp only [Function.comp_apply,e,Function.leftInverse_invFun hj.injective x]
  exact mul_div_cancel_left₀ _ (exp_ne_zero _)

lemma filled_gate (hj : IsOpenEmbedding j) (hf : Continuous f) (h : Pitch (f ∘ j))
    (ex : Expansion Y) (hB : 1 ≤ B) (fill : Fills f 1 B) :
    ∃ K ⊆ slab (f ∘ j) B, ∃ C, Gate K C := by
  obtain ⟨a,b,p,q,hp,hq,bad⟩ := bad_pair h
  obtain ⟨H,hH⟩ := fill.two (p := p) (q := q) hB hj.continuous
    (fun z => (hp z).2) (fun z => (hq z).2)
  have ch : Continuous (H : Tile → Y) := map_continuous H
  let F := H ⁻¹' inner j
  let G := H ⁻¹' outer j
  let R := Function.invFun j ∘ H
  have kF : IsCompact F := ((inner_cls hj hf h).preimage ch).isCompact
  have kG : IsCompact G := ((outer_cls hj).preimage ch).isCompact
  have u : F ∪ G = univ := by rw [show F ∪ G = H ⁻¹' (inner j ∪ outer j) from preimage_union.symm,in_or_out,preimage_univ]
  obtain ⟨g,cg,ng,eg⟩ := tile_character hj hf h ex ch
  have hp' (z) : H (0,z) = j (p z) := by simp
  have hq' (z) : H (1,z) = j (q z) := by simp
  have ha : a ∈ rim := by simpa using (hp 0).1
  have hb : b ∈ rim := by simpa using (hp 1).1
  have hl (z) : H (z,0) = j a := by simp
  have hr (z) : H (z,1) = j b := by simp
  have em {z x} (hx : x ∈ rim) (e : H z = j x) : z ∈ G :=
    show H z ∈ outer j from e.symm ▸ rim_out hj hx
  have gb : ¬ LogOn G g := by
    intro l
    have t := agree_boundary (fun z => em (hp z).1 (hp' z)) (fun z => em (hq z).1 (hq' z))
      (fun z => em ha (hl z)) (fun z => em hb (hr z))
      (fun z => (eg _ _ ha (hl z)).trans (eg _ _ ha (hl 0)).symm)
      (fun z => (eg _ _ hb (hr z)).trans (eg _ _ hb (hr 0)).symm) l
    rw [show (fun z => g (0,z)) = (fun z => (p z).1) from funext (fun z => eg _ _ (hp z).1 (hp' z)),
      show (fun z => g (1,z)) = (fun z => (q z).1) from funext (fun z => eg _ _ (hq z).1 (hq' z))] at t
    exact bad t
  obtain ⟨Q,hq,kq,pq,cc⟩ := critical kF kG (by rw [u]; exact tile_log) cg ng gb
  have v (z) (hz : z ∈ F) : H z = j (R z) := (Function.invFun_eq
    (image_subset_range j cylinder (show H z ∈ j '' cylinder from hz))).symm
  have cr : ContinuousOn R F := (inv_cont hj).comp ch.continuousOn
    (fun _ hz => image_subset_range j cylinder hz)
  have sr : MapsTo R F cylinder := fun _ hz => inv_inside hj hz
  have rr : MapsTo R (F ∩ G) rim := fun _ hz => inv_on_rim hj ⟨hz.1,hz.2⟩
  obtain ⟨K,sk,C,t⟩ := map_gate kF cr sr rr (fun z hz => eg _ _ (rr hz) (v z hz.1)) hq kq pq cc
  refine ⟨K,sk.trans ?_,C,t⟩
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨sr hz,?_⟩
  change |f (j (R z))| ≤ B
  rw [← v z hz]
  exact le_of_lt (hH z)

end
end OMA.Tube

namespace OMA.Tube
open Set Topology Complex Filter OMA.H5
noncomputable section

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {j : Space → Y} {f : Y → ℝ}
  {B W : ℝ} {S T K V : Set Space}

lemma Clean.mono (h : Clean K V) (hs : S ⊆ K) (hv : V ⊆ T) : Clean S T := by
  exact fun a ca na la => (h a (ca.mono hv) (fun _ hx => na _ (hv hx))
    (la.mono (inter_subset_inter hv subset_rfl))).mono hs

lemma clean_of_normal (sub : K ⊆ V) (cv : IsClosed V)
    (h : ∀ a : Space → ℂ, ContinuousOn a V → (∀ x ∈ V, a x ≠ 0) →
      (∀ x ∈ V ∩ rim, a x = 1) → LogOn K a) : Clean K V := by
  intro a ca na la
  obtain ⟨l,cl,el⟩ := la
  obtain ⟨p,cp,ep⟩ := ext_closed (cv.inter rim_closed) cl
  have r := h (fun x => a x / exp (p x)) (ca.div cp.cexp.continuousOn (fun _ _ => exp_ne_zero _))
    (fun x hx => div_ne_zero (na _ hx) (exp_ne_zero _))
    (fun x hx => by rw [ep hx,el _ hx,div_self (na _ hx.1)])
  exact (r.mul (show LogOn K (fun x => exp (p x)) from ⟨p,cp.continuousOn,fun _ _ => rfl⟩)).congr
    fun x _ => div_mul_cancel₀ _ (exp_ne_zero _)

lemma Fills.coherent (h : Fills f B W) (le : B ≤ W) (hj : Continuous j) {a : Y → ℂ}
    (ca : ContinuousOn a {y | |f y| ≤ W}) (na : ∀ y, |f y| ≤ W → a y ≠ 0) :
    Coherent (cylinder \ {x | B ≤ |f (j x)|}) (a ∘ j) := by
  intro x y p q hp hq
  obtain ⟨H,hH⟩ := h.two (p := p) (q := q) le hj (fun t => lt_of_not_ge (hp t).2)
    (fun t => lt_of_not_ge (hq t).2)
  have ch : Continuous (H : Tile → Y) := map_continuous H
  have l : LogOn (univ : Set Tile) (a ∘ H) :=
    tile_log _ (ca.comp ch.continuousOn (fun z _ => (show |f (H z)| < W from hH z).le))
      (fun z _ => na _ (le_of_lt (hH z)))
  have E := agree_boundary (s := univ) (L := a ∘ H) (fun _ => trivial) (fun _ => trivial)
    (fun _ => trivial) (fun _ => trivial) (fun z => by simp) (fun z => by simp) l
  simpa using E

lemma extend_outer (hj : IsOpenEmbedding j) (hf : Continuous f) (h : Pitch (f ∘ j))
    {a : Space → ℂ} (ca : ContinuousOn a (slab (f ∘ j) W))
    (na : ∀ x ∈ slab (f ∘ j) W, a x ≠ 0) (ea : ∀ x ∈ slab (f ∘ j) W ∩ rim, a x = 1) :
    ∃ v : Y → ℂ, ContinuousOn v {y | |f y| ≤ W} ∧ (∀ y, |f y| ≤ W → v y ≠ 0) ∧
      ∀ x ∈ slab (f ∘ j) W, v (j x) = a x := by
  let C := slab (f ∘ j) W
  let M := {y | |f y| ≤ W}
  have ci : IsClosed (j '' C) := ((h.slab_k W).image hj.continuous).isClosed
  have co : IsClosed (M ∩ outer j) := (isClosed_le hf.abs continuous_const).inter (outer_cls hj)
  have u : (j '' C) ∪ (M ∩ outer j) = M := by
    ext y
    refine ⟨fun hy => ?_,fun hy => ?_⟩
    · rcases hy with ⟨x,hx,rfl⟩|hy
      · exact hx.2
      exact hy.1
    have z := (in_or_out j).symm.subset (mem_univ y)
    rcases z with ⟨x,hx,rfl⟩|hz
    · exact Or.inl ⟨x,⟨hx,hy⟩,rfl⟩
    exact Or.inr ⟨hy,hz⟩
  have ri : MapsTo (Function.invFun j) (j '' C) C := by
    rintro _ ⟨x,hx,rfl⟩
    rwa [Function.leftInverse_invFun hj.injective x]
  obtain ⟨v,cv,ev,ew⟩ := paste ci co
    (ca.comp ((inv_cont hj).mono (image_subset_range _ _)) ri)
    (continuousOn_const (c := (1:ℂ))) (fun y hy => ea _ ⟨ri hy.1,inv_on_rim hj
      ⟨image_mono (show C ⊆ cylinder from fun _ hx => hx.1) hy.1,hy.2.2⟩⟩)
  rw [u] at cv
  refine ⟨v,cv,fun y hy => ?_,fun x hx => ?_⟩
  · rcases u.symm.subset hy with h'|h'
    · rw [ev h']; exact na _ (ri h')
    rw [ew h']; exact one_ne_zero
  rw [ev (mem_image_of_mem j hx)]
  exact congrArg a (Function.leftInverse_invFun hj.injective x)

lemma slab_clean (hj : IsOpenEmbedding j) (hf : Continuous f) (h : Pitch (f ∘ j))
    (le : B+1 ≤ W) (fill : Fills f (B+1) W)
    (pk : IsConnected K) (sk : K ⊆ slab (f ∘ j) B) : Clean K (slab (f ∘ j) W) := by
  let A := cylinder \ {x | B+1 ≤ |f (j x)|}
  have ka : K ⊆ A := fun x hx => ⟨(sk hx).1,not_le.mpr (lt_of_le_of_lt (sk hx).2 (lt_add_one B))⟩
  have av : A ⊆ slab (f ∘ j) W := fun x hx => ⟨hx.1,(lt_of_not_ge hx.2).le.trans le⟩
  refine clean_of_normal (ka.trans av) (h.slab_k _).isClosed ?_
  intro a ca na ea
  obtain ⟨v,cv,nv,ev⟩ := extend_outer hj hf h ca na ea
  have cv' : ContinuousOn (v ∘ j) A := cv.comp hj.continuous.continuousOn (fun _ hx => (av hx).2)
  refine (log_connected cylR (isClosed_le continuous_const h.c.abs) pk ka cv'
    (fun x hx => nv _ (av hx).2) (fill.coherent le hj.continuous cv nv)).congr ?_
  exact fun x hx => ev _ (av (ka hx))

lemma clean_restrict (sub : K ⊆ V) (lc : Clean K S) (ks : IsCompact S) (cv : IsClosed V)
    (cs : IsClosed (S \ V)) (sk : K ⊆ S) : Clean K V := by
  intro a ca na la
  have sv : IsClosed (S ∩ V) := ks.isClosed.inter cv
  obtain ⟨u,cu,eu,ev⟩ := paste sv cs (ca.mono inter_subset_right) (continuousOn_const (c := (1:ℂ)))
    (fun _ hx => (hx.2.2 hx.1.2).elim)
  have eq : S ∩ V ∪ (S \ V) = S := by grind
  rw [eq] at cu
  have nu : ∀ x ∈ S, u x ≠ 0 := fun x hx => by
    rcases eq.symm.subset hx with h|h
    · rw [eu h]; exact na x h.2
    rw [ev h]; exact one_ne_zero
  have lu : LogOn (S ∩ rim) u := by
    rw [← eq,union_inter_distrib_right]
    exact log_disjoint_union (sv.inter rim_closed) (cs.inter rim_closed)
      (disjoint_left.mpr fun _ hx hy => hy.1.2 hx.1.2)
      ((la.mono (inter_subset_inter inter_subset_right subset_rfl)).congr fun _ hx => (eu hx.1).symm)
      (log_one.congr fun _ hx => (ev hx.1).symm)
  exact (lc u cu nu lu).congr fun x hx => eu ⟨sk hx,sub hx⟩

lemma thick_clean (hj : IsOpenEmbedding j) (hf : Continuous f) (h : Pitch (f ∘ j))
    (le : B+1 ≤ W) (fill : Fills f (B+1) W)
    (pk : IsConnected K) (sk : K ⊆ slab (f ∘ j) B) :
    ∃ V, K ⊆ V ∧ IsCompact V ∧ IsPreconnected V ∧ V ⊆ slab (f ∘ j) (W+1) ∧ Clean K V := by
  let L := {x : Space | W+1 ≤ |(f ∘ j) x|}
  let U := cylinder \ L
  let S := slab (f ∘ j) W
  have kS : K ⊆ S := fun _ hx => ⟨(sk hx).1,(sk hx).2.trans (by linarith)⟩
  have su : S ⊆ U := fun x hx => ⟨hx.1,not_le.mpr (lt_of_le_of_lt hx.2 (lt_add_one W))⟩
  obtain ⟨x,hx⟩ := pk.nonempty
  let O := connectedComponentIn U x
  have ko : K ⊆ O := pk.isPreconnected.subset_connectedComponentIn hx (kS.trans su)
  have cL : IsClosed L := isClosed_le continuous_const h.c.abs
  have sub : closure O ⊆ slab (f ∘ j) (W+1) :=
    closure_minimal (fun _ hy => by
      have a : _ ∈ U := connectedComponentIn_subset _ _ hy
      exact ⟨a.1,(lt_of_not_ge a.2).le⟩) (h.slab_k _).isClosed
  have co : IsClosed (S \ closure O) := by
    have eq : S \ closure O = S ∩ (cylinder \ O) := by
      ext y
      constructor
      · exact fun hy => ⟨hy.1,(su hy.1).1,fun h => hy.2 (subset_closure h)⟩
      intro hy
      have cl : closure O ⊆ O ∪ L := closure_minimal subset_union_left (cc_adhere cylR cL (su (kS hx)))
      exact ⟨hy.1,fun q => (cl q).elim hy.2.2 (su hy.1).2⟩
    rw [eq]
    exact (h.slab_k W).isClosed.inter (cc_open_comp cylR cL (su (kS hx)))
  have kv := ko.trans subset_closure
  exact ⟨closure O,kv,(h.slab_k _).of_isClosed_subset isClosed_closure sub,
    isPreconnected_connectedComponentIn.closure,sub,
    clean_restrict kv (slab_clean hj hf h le fill pk sk) (h.slab_k W) isClosed_closure co kS⟩
end
end OMA.Tube

namespace OMA.Tube
open Set Topology Filter
noncomputable section

variable {K J P C A B : Set Space} {e : Bool} {x y : Space} {r : ℝ}

lemma move_image (r : ℝ) (K : Set Space) : move (-r) '' (move r '' K) = K := by
  rw [image_image,show (fun x => move (-r) (move r x)) = id from funext (move_neg r),image_id]

lemma side_mapped (h : Road C) (k : IsCompact K) (s : P ⊆ side C K e) (r : ℝ) :
    move r '' P ⊆ side C (move r '' K) e :=
  image_subset_iff.mpr fun _ hx => h.side_move k e r (s hx)

lemma Gate.translate (h : Gate K C) (r : ℝ) : Gate (move r '' K) (move r '' C) := by
  refine ⟨h.k.image (move_cont r),h.p.image _ (move_cont r).continuousOn,
    ((cylR.mov r).mono_left h.s).image_subset,h.r.translate r,image_mono h.sub,?_⟩
  intro P A B kp pp sp dp ra ap al rb bp br
  have d : Disjoint (move (-r) '' P) K := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ hk
    exact disjoint_left.mp dp hx (move_mem.mpr hk)
  have sa := side_mapped rimR (h.r.translate r).k al (-r)
  have sb := side_mapped rimR (h.r.translate r).k br (-r)
  rw [move_image] at sa sb
  exact h.block (kp.image (move_cont (-r))) (pp.image _ (move_cont (-r)).continuousOn)
    ((cylR.mov (-r)).mono_left sp).image_subset d (ra.translate (-r)) (image_mono ap) sa
    (rb.translate (-r)) (image_mono bp) sb

lemma Gate.one_side (h : Gate K C) (kp : IsCompact P) (pp : IsPreconnected P) (sp : P ⊆ cylinder)
    (dp : Disjoint P K) (a : Ring A) (ap : A ⊆ P) (ae : A ⊆ side rim C e)
    (b : Ring B) (bp : B ⊆ P) : B ⊆ side rim C e := by
  obtain ⟨t,ht⟩ := b.which h.r.k h.r.p.isPreconnected h.r.s (dp.mono bp h.sub)
  cases e <;> cases t
  · exact ht
  · exact (h.block kp pp sp dp a ap ae b bp ht).elim
  · exact (h.block kp pp sp dp b bp ht a ap ae).elim
  exact ht

lemma Gate.cuts (h : Gate K C) : Cuts cylinder K := by
  apply disjoint_left.mpr
  intro z zl zr
  let R := max (limitZ K) (limitZ C) + 1
  have kR : limitZ K ≤ R := (le_max_left _ _).trans (lt_add_one _).le
  have cR : limitZ C ≤ R := (le_max_right _ _).trans (lt_add_one _).le
  let A := row (-R)
  let B := row R
  let U := side cylinder K false
  have al : A ⊆ side rim C false := fun x hx => rimR.far h.r.k false hx.1
    (by rw [hx.2]; simpa [sign] using cR)
  have br : B ⊆ side rim C true := fun x hx => rimR.far h.r.k true hx.1
    (by rw [hx.2]; exact cR)
  have au : A ⊆ U := fun x hx => cylR.far h.k false (rim_sub hx.1)
    (by rw [hx.2]; simpa [sign] using kR)
  have bu : B ⊆ U := fun x hx =>
    side_take (side_pc _ _ _) (side_sub _ _ _) zr zl (cylR.far h.k true (rim_sub hx.1)
      (by rw [hx.2]; exact kR))
  have ra : Ring A := row_ring _
  have rb : Ring B := row_ring _
  obtain ⟨a,ha⟩ := ra.p.nonempty
  obtain ⟨b,hb⟩ := rb.p.nonempty
  obtain ⟨Q,sq,kq,pq,aq,bq⟩ := compact_join cylR h.k.isClosed (side_pc _ _ _)
    (side_sub _ _ _) (au ha) (bu hb)
  have sub : Q ∪ A ∪ B ⊆ cylinder \ K :=
    union_subset (union_subset sq (au.trans (side_sub _ _ _))) (bu.trans (side_sub _ _ _))
  exact h.block ((kq.union ra.k).union rb.k)
    ((pq.union a aq ha ra.p.isPreconnected).union b (Or.inl bq) hb rb.p.isPreconnected)
    (sub.trans sdiff_subset) (disjoint_left.mpr fun _ hx => (sub hx).2)
    ra (subset_union_right.trans subset_union_left) al rb subset_union_right br

lemma Ring.beyond (h : Ring C) (kp : IsCompact P) (d : Disjoint P C)
    (ord : ∀ B, Ring B → B ⊆ P → B ⊆ side rim C (!e)) : C ⊆ side rim P e := by
  by_contra nh
  let U := side rim P e
  let D := side rim C e
  have dc : Disjoint U C := by
    refine disjoint_left.mpr fun x hx cx => nh (side_take h.p.isPreconnected ?_ cx hx)
    exact fun _ hz => ⟨h.s hz,disjoint_right.mp d hz⟩
  have ud : U ⊆ D := by
    let R := max (limitZ P) (limitZ C)
    exact side_take (side_pc _ _ _) (fun _ hz => ⟨side_x hz,disjoint_left.mp dc hz⟩)
      (rimR.pole_mem kp e (R := R) (le_max_left _ _)) (rimR.pole_mem h.k e (le_max_right _ _))
  let J := P ∩ (D ∪ C)
  have kj : IsCompact J := kp.inter_right (rimR.side_adh h.k e)
  have sj : J ⊆ rim := fun _ hz => hz.2.elim side_x (fun w => h.s w)
  have cu : IsClosed (U ∪ J) := by
    have eq : U ∪ J = (U ∪ P) ∩ (D ∪ C) := by unfold J; grind
    rw [eq]
    exact (rimR.side_adh kp e).inter (rimR.side_adh h.k e)
  have sub : side rim J e ⊆ U := by
    let R := max (limitZ P) (limitZ J)
    have a : pole e R ∈ U := rimR.pole_mem kp e (le_max_left _ _)
    have b := rimR.pole_mem kj e (R := R) (le_max_right _ _)
    have cv := rimR.side_cls kp e
    have co : side rim J e ⊆ (U ∪ J) ∪ (rim \ U) := fun x hx => by
      by_cases he : x ∈ U
      · exact Or.inl (Or.inl he)
      exact Or.inr ⟨side_x hx,he⟩
    have de : side rim J e ∩ ((U ∪ J) ∩ (rim \ U)) = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun _ hx => hx.2.1.elim hx.2.2.2 (side_not hx.1)
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp (side_pc _ _ _) _ _ cu cv co de with m|m
    · exact fun x hx => (m hx).resolve_right (side_not hx)
    exact ((m b).2 a).elim
  have cut : Cuts rim J := by
    have ss : Disjoint (side rim J e) (side rim J (!e)) := by
      apply disjoint_left.mpr
      intro z hz he
      let R := max (limitZ J) (limitZ C)
      have a := rimR.pole_mem kj (!e) (R := R) (le_max_left _ _)
      exact h.cuts.avoid (ud (sub (side_take (side_pc _ _ _) (side_sub _ _ _) he hz a)))
        (rimR.pole_mem h.k (!e) (le_max_right _ _))
    cases e
    · exact ss
    exact ss.symm
  obtain ⟨B,bj,rb⟩ := ring_of_cuts kj sj cut
  obtain ⟨x,hx⟩ := rb.p.nonempty
  have q := bj hx
  exact h.cuts.avoid (q.2.resolve_right (disjoint_left.mp d q.1)) (ord B rb (bj.trans inter_subset_left) hx)

lemma Gate.beyond (h : Gate K C) (kp : IsCompact P) (pp : IsPreconnected P) (sp : P ⊆ cylinder)
    (dp : Disjoint P K) (a : Ring A) (ap : A ⊆ P) (ae : A ⊆ side rim C (!e)) :
    C ⊆ side rim P e :=
  h.r.beyond kp (dp.mono_right h.sub) (fun _ => h.one_side kp pp sp dp a ap ae)

end
end OMA.Tube

namespace OMA.Tube
open Set Topology Complex Filter
noncomputable section

variable {K J P Q H : Set Space} {a b : Space} {p g l : Space → ℂ}

lemma jump_log (c : IsClosed (H ∪ K)) (d : IsClosed (rim \ H)) (cp : Continuous p)
    (eg : EqOn g (fun x => exp (p x)) (H ∪ K)) (eg' : EqOn g (fun _ => 1) (rim \ H))
    (k : IsCompact P) (s : P ⊆ rim) (h : IsPreconnected P)
    (ap : a ∈ P) (bp : b ∈ P) (ah : a ∈ H) (bh : b ∉ H)
    (cl : ContinuousOn l P) (el : ∀ x ∈ P, exp (l x) = g x)
    {z : ℂ} (ez : exp z = 1) (ep : ∀ x ∈ P ∩ K, p x = z) :
    l a - l b = p a - z := by
  let S := P ∩ (H ∪ K)
  let T := P ∩ (rim \ H)
  obtain ⟨f,cf,ef,ef'⟩ := paste (k.isClosed.inter c) (k.isClosed.inter d)
    ((cp.sub continuous_const).continuousOn (f := fun x => p x - z))
    (continuousOn_const (c := (0:ℂ))) (fun x hx =>
      sub_eq_zero.mpr (ep x ⟨hx.1.1,hx.1.2.resolve_left hx.2.2.2⟩))
  have co : P ∩ (H ∪ K) ∪ (P ∩ (rim \ H)) = P := by grind
  rw [co] at cf
  have ex (x : Space) (hx : x ∈ P) : exp (f x) = g x := by
    rcases co.symm.subset hx with hu|hu
    · rw [ef hu,eg hu.2]; simp [exp_sub,ez]
    rw [ef' hu,eg' hu.2,exp_zero]
  have e := log_unique_const h (cl.sub cf)
    (fun x hx => by rw [Pi.sub_apply,exp_sub,el x hx,← ex x hx,div_self (exp_ne_zero _)]) ap bp
  simp only [Pi.sub_apply,ef (show a ∈ P ∩ (H ∪ K) from ⟨ap,.inl ah⟩),
    ef' (show b ∈ P ∩ (rim \ H) from ⟨bp,s bp,bh⟩)] at e
  linear_combination e

lemma join_rim (kk : IsCompact K) (kj : IsCompact J) (d : Disjoint K J)
    (kp : IsCompact P) (pp : IsPreconnected P) (sp : P ⊆ rim \ K)
    (kq : IsCompact Q) (pq : IsPreconnected Q) (sq : Q ⊆ rim \ J)
    (ap : a ∈ P) (bp : b ∈ P) (aq : a ∈ Q) (bq : b ∈ Q) :
    b ∈ connectedComponentIn (rim \ (K ∪ J)) a := by
  by_contra nh
  let M := K ∪ J
  let H := connectedComponentIn (rim \ M) a
  have k := kk.union kj
  have a0 : a ∈ rim \ M := ⟨(sp ap).1,fun h => h.elim (sp ap).2 (sq aq).2⟩
  have ah : a ∈ H := mem_connectedComponentIn a0
  have c : IsClosed (H ∪ M) := cc_adhere rimR k.isClosed a0
  have c' : IsClosed (rim \ H) := cc_open_comp rimR k.isClosed a0
  let τ := (2 * Real.pi * Complex.I : ℂ)
  have et : exp τ = 1 := exp_two_pi_mul_I
  have nt : τ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  obtain ⟨r,cr,er,er'⟩ := paste kk.isClosed kj.isClosed (continuousOn_const (c := τ))
    (continuousOn_const (c := (0:ℂ))) (fun x hx => (disjoint_left.mp d hx.1 hx.2).elim)
  obtain ⟨p,cp,ep⟩ := ext_closed k.isClosed cr
  obtain ⟨g,cg,eg,eg'⟩ := paste c c' cp.cexp.continuousOn
    (continuousOn_const (c := (1:ℂ))) (fun x hx => by
      have hx' := hx.1.resolve_left hx.2.2
      change exp (p x) = 1
      rw [ep hx']
      rcases hx' with hx|hx
      · rw [er hx]; exact et
      rw [er' hx]; exact exp_zero)
  have co : rim ⊆ (H ∪ M) ∪ (rim \ H) := by grind
  have ng (x : Space) (hx : x ∈ rim) : g x ≠ 0 := by
    rcases co hx with h|h
    · rw [eg h]; exact exp_ne_zero _
    rw [eg' h]; exact one_ne_zero
  let R := limitZ M
  have row_sub : row R ⊆ rim \ M := fun x hx => ⟨hx.1,fun hm =>
    (not_lt_of_ge (show R ≤ |x.2| from (hx.2.ge.trans (le_abs_self _)))) (limitZ_lt k hm)⟩
  have lg : LogOn (row R) g := by
    by_cases he : (row R ∩ H).Nonempty
    · obtain ⟨x,hx,xh⟩ := he
      have sub : row R ⊆ H := by
        unfold H at xh ⊢
        rw [connectedComponentIn_eq xh]
        exact (row_ring R).p.isPreconnected.subset_connectedComponentIn hx row_sub
      exact ⟨p,cp.continuousOn,fun x hx => (eg (Or.inl (sub hx))).symm⟩
    exact log_one.congr fun x hx => (eg' ⟨hx.1,fun h => he ⟨x,hx,h⟩⟩).symm
  obtain ⟨l,cl,el⟩ := row_log (cg.mono co) ng lg (kp.union kq)
    (union_subset (sp.trans sdiff_subset) (sq.trans sdiff_subset))
  have e1 := jump_log c c' cp eg eg' kp (sp.trans sdiff_subset) pp ap bp ah nh
    (cl.mono subset_union_left) (fun x hx => el x (.inl hx)) exp_zero
    (fun x hx => (ep hx.2).trans (er' (hx.2.resolve_left (sp hx.1).2)))
  have e2 := jump_log c c' cp eg eg' kq (sq.trans sdiff_subset) pq aq bq ah nh
    (cl.mono subset_union_right) (fun x hx => el x (.inr hx)) et
    (fun x hx => (ep hx.2).trans (er (hx.2.resolve_right (sq hx.1).2)))
  apply nt
  linear_combination e2 - e1

lemma side_join (kk : IsCompact K) (kj : IsCompact J) (d : Disjoint K J) {e t : Bool}
    (ak : a ∈ side rim K e) (bk : b ∈ side rim K e) (aj : a ∈ side rim J t) (bj : b ∈ side rim J t) :
    ∃ A ⊆ rim \ (K ∪ J), IsPreconnected A ∧ a ∈ A ∧ b ∈ A := by
  obtain ⟨P,sp,kp,pp,ap,bp⟩ := compact_join rimR kk.isClosed (side_pc _ _ _) (side_sub _ _ _) ak bk
  obtain ⟨Q,sq,kq,pq,aq,bq⟩ := compact_join rimR kj.isClosed (side_pc _ _ _) (side_sub _ _ _) aj bj
  exact ⟨_,connectedComponentIn_subset _ a,isPreconnected_connectedComponentIn,
    mem_connectedComponentIn ⟨side_x ak,fun h => h.elim (side_not ak) (side_not aj)⟩,
    join_rim kk kj d kp pp sp kq pq sq ap bp aq bq⟩

end
end OMA.Tube

namespace OMA.Tube
open Set Topology Filter
noncomputable section

def bar (i : ℤ) (X : Set Space) := move i '' X
def wing (K : Set Space) (i : ℤ) (e : Bool) := side cylinder (bar i K) e
def lane (K : Set Space) (i j : ℤ) := (cylinder \ wing K i false) ∩ (cylinder \ wing K j true)

structure Rails (q : ℤ) (K C V : Set Space) : Prop where
  q2 : 2 ≤ q
  gate : Gate K C
  kv : K ⊆ V
  compact : IsCompact V
  pre : IsPreconnected V
  sub : V ⊆ cylinder
  clean : Clean K V
  sep : ∀ i j : ℤ, i + q ≤ j → Disjoint (bar i V) (bar j V)

variable {K C V S T : Set Space} {i j m n q : ℤ} {x : Space}

lemma bar_zero (K : Set Space) : bar 0 K = K := by
  simp only [bar,Int.cast_zero,show move 0 = id from funext move_zero,image_id]
lemma bar_add (i j : ℤ) (K : Set Space) : bar i (bar j K) = bar (i+j) K := by
  simp only [bar,image_image,move_add,Int.cast_add]
lemma bar_mem (i : ℤ) (hx : x ∈ K) : move i x ∈ bar i K := mem_image_of_mem _ hx
lemma bar_mono (i : ℤ) (h : S ⊆ T) : bar i S ⊆ bar i T := image_mono h
lemma bar_cyl (i : ℤ) (h : K ⊆ cylinder) : bar i K ⊆ cylinder :=
  ((cylR.mov i).mono_left h).image_subset
lemma bar_disj (h : Disjoint (bar i V) (bar j V)) (s : S ⊆ V) (t : T ⊆ V) :
    Disjoint (bar i S) (bar j T) := h.mono (bar_mono _ s) (bar_mono _ t)

lemma Clean.move (h : Clean S T) (i : ℤ) : Clean (bar i S) (bar i T) := by
  intro a ca na la
  have l : LogOn S (a ∘ Tube.move i) :=
    h _ (ca.comp (move_cont _).continuousOn (mapsTo_image _ _))
      (fun x hx => na _ (bar_mem i hx))
      (la.comp (move_cont _).continuousOn (fun _ hx => ⟨bar_mem _ hx.1,move_rim _ hx.2⟩))
  exact (l.comp (move_cont (-i)).continuousOn (u := bar i S) (fun _ hx => move_mem.mp hx)).congr
    fun _ _ => congrArg a (move_pos _ _)

lemma Gate.above (h : Gate K C) {r : ℝ} (hr : 0 < r) (d : Disjoint (move r '' K) K) :
    move r '' K ⊆ side cylinder K true := by
  have g := h.translate r
  rcases side_either cylR g.k h.k g.p.isPreconnected g.s h.p.isPreconnected h.s d g.cuts with l|l
  · obtain ⟨x,hx,xx⟩ := h.k.exists_isMaxOn h.p.nonempty continuous_snd.continuousOn
    let P := tail cylinder true (x.2+r)
    have p : IsPreconnected P := cylR.tailc _ _
    have a : move r x ∈ P := ⟨move_cyl _ (h.s hx),show x.2+r ≤ x.2+r from le_rfl⟩
    have sub : P ⊆ cylinder \ K := fun z hz => ⟨hz.1,fun h' =>
      (not_le.mpr (lt_add_of_pos_right x.2 hr)) ((show x.2+r ≤ z.2 from hz.2).trans (xx h'))⟩
    let R := max (x.2+r) (limitZ K)
    have y : pole true R ∈ P := ⟨rim_sub (pole_rim _ _),show x.2+r ≤ R from le_max_left _ _⟩
    exact (disjoint_left.mp h.cuts (side_take p sub a (l (mem_image_of_mem _ hx)) y)
      (cylR.pole_mem h.k true (le_max_right _ _))).elim
  exact l

lemma Rings_order (h : Ring C) (ne : i < j) (d : Disjoint (bar i C) (bar j C)) :
    bar j C ⊆ side rim (bar i C) true ∧ bar i C ⊆ side rim (bar j C) false := by
  have eq : move ((j-i:ℤ):ℝ) '' (bar i C) = bar j C := by
    change bar (j-i) (bar i C) = _
    rw [bar_add,sub_add_cancel]
  have left : bar j C ⊆ side rim (bar i C) true := by
    rw [← eq]
    exact (h.translate i).above (by exact_mod_cast sub_pos.mpr ne) (by rw [← eq] at d; exact d.symm)
  exact ⟨left,side_opposite rimR (h.translate j).k (h.translate i).k left
    (h.translate i).p.isPreconnected (h.translate i).s (h.translate i).cuts⟩

variable (r : Rails q K C V)
include r

lemma Rails.gt (i : ℤ) : Gate (bar i K) (bar i C) := r.gate.translate i
lemma Rails.less (h : i+q ≤ j) : i < j := by have := r.q2; omega

lemma Rails.right (h : i+q ≤ j) : bar j K ⊆ wing K i true := by
  have eq : move ((j-i:ℤ):ℝ) '' (bar i K) = bar j K := by
    change bar (j-i) (bar i K) = _
    rw [bar_add,sub_add_cancel]
  rw [← eq]
  exact (r.gt i).above (by exact_mod_cast sub_pos.mpr (r.less h))
    (by rw [eq]; exact (bar_disj (r.sep _ _ h) r.kv r.kv).symm)

lemma Rails.left (h : i+q ≤ j) : bar i K ⊆ wing K j false :=
  side_opposite cylR (r.gt j).k (r.gt i).k (r.right h)
    (r.gt i).p.isPreconnected (r.gt i).s (r.gt i).cuts

lemma Rails.goR (h : i+q ≤ j) : cylinder \ wing K j false ⊆ wing K i true :=
  side_nest cylR (r.gt j).k (r.gt i).k (r.right h)
    (r.gt j).p.isPreconnected (r.gt j).p.nonempty (r.left h)
lemma Rails.goL (h : i+q ≤ j) : cylinder \ wing K i true ⊆ wing K j false :=
  side_nest cylR (r.gt i).k (r.gt j).k (r.left h)
    (r.gt i).p.isPreconnected (r.gt i).p.nonempty (r.right h)

lemma Rails.rimL (h : i+q ≤ j) : bar i C ⊆ side rim (bar j K) false := by
  have sub := r.gate.sub.trans r.kv
  have e := (Rings_order r.gate.r (r.less h) (bar_disj (r.sep i j h) sub sub)).1
  exact (r.gt i).beyond (r.gt j).k (r.gt j).p.isPreconnected (r.gt j).s
    (bar_disj (r.sep i j h) r.kv r.kv).symm (r.gt j).r (r.gt j).sub e

lemma Rails.rimRgt (h : i+q ≤ j) : bar j C ⊆ side rim (bar i K) true := by
  have sub := r.gate.sub.trans r.kv
  have e := (Rings_order r.gate.r (r.less h) (bar_disj (r.sep i j h) sub sub)).2
  exact (r.gt j).beyond (r.gt i).k (r.gt i).p.isPreconnected (r.gt i).s
    (bar_disj (r.sep i j h) r.kv r.kv) (r.gt i).r (r.gt i).sub e

lemma Rails.wideR (h : i+q ≤ j) : bar j V ⊆ wing K i true := by
  obtain ⟨a,ha⟩ := (r.gt j).p.nonempty
  have d := bar_disj (r.sep i j h) r.kv subset_rfl
  exact side_take (r.pre.image _ (move_cont j).continuousOn)
    (fun _ hz => ⟨bar_cyl j r.sub hz,disjoint_right.mp d hz⟩)
    (bar_mono j r.kv ha) (r.right h ha)

lemma Rails.wideL (h : i+q ≤ j) : bar i V ⊆ wing K j false := by
  obtain ⟨a,ha⟩ := (r.gt i).p.nonempty
  have d := bar_disj (r.sep i j h) subset_rfl r.kv
  exact side_take (r.pre.image _ (move_cont i).continuousOn)
    (fun _ hz => ⟨bar_cyl i r.sub hz,disjoint_left.mp d hz⟩)
    (bar_mono i r.kv ha) (r.left h ha)

lemma Rails.wide (h : i+q ≤ m) (k : m+q ≤ j) : bar m V ⊆ lane K i j :=
  fun _ hx => ⟨⟨bar_cyl _ r.sub hx,(r.gt i).cuts.avoid (r.wideR h hx)⟩,
    bar_cyl _ r.sub hx,(r.gt j).cuts.avoid (r.wideL k hx)⟩

lemma Rails.middle (h : i+q ≤ 0) (k : q ≤ j) : K ⊆ lane K i j :=
  r.kv.trans (by simpa only [bar_zero] using r.wide h (show 0+q ≤ j by omega))

lemma Rails.grow (l : m+q ≤ i) (u : j+q ≤ n) : lane K i j ⊆ lane K m n :=
  fun _ hx => ⟨⟨hx.1.1,(r.gt m).cuts.avoid (r.goR l hx.1)⟩,hx.2.1,(r.gt n).cuts.avoid (r.goL u hx.2)⟩

lemma Rails.lane_off (l : j+q ≤ m) : Disjoint (lane K i j) (lane K m n) :=
  disjoint_left.mpr fun _ hx hy => hx.2.2 (r.goR l hy.1)
end
end OMA.Tube

namespace OMA.Tube
open Set Topology Filter
noncomputable section
variable {K C V : Set Space} {i j m n q : ℤ} {x : Space}

lemma wing_not {e : Bool} (hx : x ∈ wing K i e) : x ∉ bar i K := side_not hx
lemma lane_sub (K : Set Space) (i j : ℤ) : lane K i j ⊆ cylinder := fun _ hx => hx.1.1

lemma lane_move (k : IsCompact K) (m : ℤ) :
    MapsTo (move m) (lane K i j) (lane K (m+i) (m+j)) := by
  have pull (i : ℤ) (e : Bool) (x : Space) (h : move m x ∈ wing K (m+i) e) : x ∈ wing K i e := by
    rw [wing,← bar_add] at h
    exact (cylR.side_move_iff (k.image (move_cont i)) e m).mp h
  exact fun x hx => ⟨⟨move_cyl _ hx.1.1,fun he => hx.1.2 (pull _ _ _ he)⟩,
    move_cyl _ hx.2.1,fun he => hx.2.2 (pull _ _ _ he)⟩

variable (r : Rails q K C V)
include r
lemma Rails.lane_k (i j : ℤ) : IsCompact (lane K i j) := by
  let L := max (limitZ (bar i K)) (limitZ (bar j K))
  refine (block_k L).of_isClosed_subset
    ((cylR.side_cls (r.gt i).k false).inter (cylR.side_cls (r.gt j).k true)) ?_
  intro x hx
  refine block_in hx.1.1 (abs_le.mpr ⟨?_,?_⟩)
  · by_contra! h
    exact hx.1.2 (cylR.far (r.gt i).k false hx.1.1 ((le_max_left _ _).trans (by
      change L ≤ -x.2
      linarith)))
  · by_contra! h
    exact hx.2.2 (cylR.far (r.gt j).k true hx.2.1 ((le_max_right _ _).trans h.le))

lemma Rails.ledge (h : i+q ≤ j) : wing K i false ∪ bar i K ⊆ cylinder \ wing K j true := by
  intro x hx
  have hs : x ∈ wing K j false := by
    rcases hx with hx|hx
    · exact r.goL h ⟨side_x hx,(r.gt i).cuts.avoid hx⟩
    exact r.left h hx
  exact ⟨side_x hs,(r.gt j).cuts.avoid hs⟩

lemma Rails.lane_p (h : i+q ≤ j) : IsPreconnected (lane K i j) := by
  let L := wing K i false ∪ bar i K
  have sub : L ⊆ cylinder \ wing K j true := r.ledge h
  have eq : lane K i j ∪ L = cylinder \ wing K j true := by
    apply Set.Subset.antisymm (union_subset inter_subset_right sub)
    intro x hx
    by_cases h : x ∈ wing K i false
    · exact Or.inr (.inl h)
    exact Or.inl ⟨⟨hx.1,h⟩,hx⟩
  have e : lane K i j ∩ L = bar i K := by
    refine Set.Subset.antisymm (fun _ hx => hx.2.resolve_left hx.1.1.2) (fun x hx => ?_)
    exact ⟨⟨⟨(r.gt i).s hx,fun h => wing_not h hx⟩,sub (.inr hx)⟩,.inr hx⟩
  refine cc_extend (r.lane_k i j).isClosed (show IsClosed L from cylR.side_adh (r.gt i).k false) ?_ ?_
  · rw [eq]
    exact cylR.side_other (r.gt j).k (r.gt j).p.isPreconnected (r.gt j).s _
  rw [e]
  exact (r.gt i).p.isPreconnected

lemma Rails.lane_clean (l : m+q ≤ i) (h : i+q ≤ j) (u : j+q ≤ n) :
    Clean (lane K i j) (lane K m n) := by
  intro a ca na la
  have log (v : ℤ) (lv : m+q ≤ v) (uv : v+q ≤ n) : LogOn (bar v K) a :=
    (r.clean.move v) a (ca.mono (r.wide lv uv)) (fun _ hx => na _ (r.wide lv uv hx))
      (la.mono (inter_subset_inter (r.wide lv uv) subset_rfl))
  have hq := r.q2
  have lc := log_disjoint_union (r.gt i).k.isClosed (r.gt j).k.isClosed
    (bar_disj (r.sep _ _ h) r.kv r.kv) (log i l (by omega)) (log j (by omega) u)
  let D := (wing K i false ∪ bar i K) ∪ (wing K j true ∪ bar j K)
  have cD : IsClosed D := (cylR.side_adh (r.gt i).k false).union (cylR.side_adh (r.gt j).k true)
  have sub : D ⊆ cylinder :=
    union_subset (union_subset (fun _ hx => side_x hx) (r.gt i).s)
      (union_subset (fun _ hx => side_x hx) (r.gt j).s)
  have eq : D ∪ lane K i j = cylinder := by
    refine Set.Subset.antisymm (union_subset sub (lane_sub _ _ _)) ?_
    intro x hx
    by_cases hi : x ∈ wing K i false
    · exact Or.inl (.inl (.inl hi))
    by_cases hj : x ∈ wing K j true
    · exact Or.inl (.inr (.inl hj))
    exact Or.inr ⟨⟨hx,hi⟩,hx,hj⟩
  have sk : D ∩ lane K i j ⊆ bar i K ∪ bar j K := fun x hx =>
    hx.1.imp (fun h => h.resolve_left hx.2.1.2) (fun h => h.resolve_left hx.2.2.2)
  have grow := r.grow l u
  exact unwound cD (r.lane_k _ _).isClosed (by rw [eq]; exact cyl_log)
    continuousOn_const (fun _ _ => one_ne_zero) (ca.mono grow)
    (fun _ hx => na _ (grow hx)) (log_one.div (lc.mono sk))

lemma Rails.inside (h : i+q ≤ 0) (k : q ≤ j) {S : Set Space} (p : IsPreconnected S)
    (s : S ⊆ cylinder \ (bar i K ∪ bar j K)) (hit : (S ∩ K).Nonempty) : S ⊆ lane K i j := by
  obtain ⟨a,ha,ak⟩ := hit
  have hok := r.middle h k ak
  exact fun x hx => ⟨⟨(s hx).1,fun g => hok.1.2 (side_take p
    (fun _ hy => ⟨(s hy).1,fun b => (s hy).2 (.inl b)⟩) hx g ha)⟩,
    (s hx).1,fun g => hok.2.2 (side_take p
      (fun _ hy => ⟨(s hy).1,fun b => (s hy).2 (.inr b)⟩) hx g ha)⟩

lemma Rails.arc (h : i+q ≤ 0) (k : 1+q ≤ j) {b : Space} (hb : b ∈ C) :
    ∃ A ⊆ lane K i j, A ⊆ rim ∧ IsPreconnected A ∧ b ∈ A ∧ up b ∈ A := by
  have hq := r.q2
  have h0 : b ∈ bar 0 C := by rwa [bar_zero]
  have h1 : up b ∈ bar 1 C := by simpa [up] using bar_mem 1 hb
  obtain ⟨A,s,p,a,b'⟩ := side_join (r.gt i).k (r.gt j).k
    (bar_disj (r.sep i j (by omega)) r.kv r.kv)
    (r.rimRgt h h0) (r.rimRgt (by omega : i+q ≤ 1) h1)
    (r.rimL (by omega : 0+q ≤ j) h0) (r.rimL k h1)
  exact ⟨A,r.inside h (by omega) p (s.trans (sdiff_subset_sdiff_left rim_sub)) ⟨b,a,r.gate.sub hb⟩,
    s.trans sdiff_subset,p,a,b'⟩
end
end OMA.Tube

namespace OMA.Tube
open Set Topology Filter
noncomputable section

variable {K C V : Set Space} {F : Space → ℝ} {g : ℝ → Space}
  {q i j : ℤ} {B W : ℝ} {x : Space}

lemma Pitch.on_bar (h : Pitch F) (s : V ⊆ slab F W) (hx : x ∈ bar i V) : |F x - i| ≤ W := by
  obtain ⟨y,hy,rfl⟩ := hx
  rw [h.period,add_sub_cancel_right]
  exact (s hy).2

lemma Pitch.separate (h : Pitch F) (s : V ⊆ slab F W) (hq : 2 * W < (q:ℝ)) (e : i+q ≤ j) :
    Disjoint (bar i V) (bar j V) := by
  apply disjoint_left.mpr
  intro x hi hj
  have h1 := (abs_le.mp (h.on_bar s hi)).2
  have h2 := (abs_le.mp (h.on_bar s hj)).1
  have h3 : (i:ℝ) + q ≤ j := by exact_mod_cast e
  linarith

lemma curve_hit (h : Pitch F) (gt : Gate K C) (cg : Continuous g) (sg : ∀ s, g s ∈ cylinder)
    (bg : ∀ s, |F (g s) - s| ≤ B) : ∃ s, g s ∈ K := by
  by_contra! nh
  have rg : range g ⊆ cylinder \ K := range_subset_iff.mpr fun s => ⟨sg s,nh s⟩
  obtain ⟨R,hR⟩ := h.error
  let L := limitZ K + B + R
  have l : g (-L) ∈ side cylinder K false := by
    apply cylR.far gt.k _ (sg _)
    change limitZ K ≤ -(g (-L)).2
    have m := (abs_le.mp (bg (-L))).2
    have n := (abs_le.mp (hR _ (sg (-L)))).1
    unfold L at *
    linarith
  have r : g L ∈ side cylinder K true := by
    apply cylR.far gt.k _ (sg _)
    change limitZ K ≤ (g L).2
    have m := (abs_le.mp (bg L)).1
    have n := (abs_le.mp (hR _ (sg L))).2
    unfold L at *
    linarith
  exact disjoint_left.mp gt.cuts (side_take (isPreconnected_range cg) rg (mem_range_self _) l (mem_range_self _)) r

lemma Rails.center (r : Rails q K C V) (h : Pitch F) (sk : K ⊆ slab F B) (hb : 1 ≤ B)
    (hq : 4*B < (q:ℝ)) (cg : Continuous g) (sg : ∀ s, g s ∈ cylinder)
    (bg : ∀ s, |F (g s) - s| ≤ B) :
    MapsTo g (Icc (0:ℝ) 1) (lane K (-q) q) := by
  obtain ⟨z,hz⟩ := curve_hit h r.gate cg sg bg
  let J := Icc (-(2*B)) (2*B)
  have zJ : z ∈ J := by
    have a := abs_le.mp (bg z)
    have b := abs_le.mp (sk hz).2
    exact ⟨by linarith,by linarith⟩
  have sub : g '' J ⊆ cylinder \ (bar (-q) K ∪ bar q K) := by
    rintro _ ⟨x,hx,rfl⟩
    have a := abs_le.mp (bg x)
    have b : -(2*B) ≤ x ∧ x ≤ 2*B := hx
    refine ⟨sg _,?_⟩
    rintro (hx|hx)
    · have d := (abs_le.mp (h.on_bar sk hx)).2
      rw [Int.cast_neg] at d
      linarith
    have d := (abs_le.mp (h.on_bar sk hx)).1
    linarith
  have inside := r.inside (show -q+q ≤ 0 by omega) le_rfl
    (isPreconnected_Icc.image _ cg.continuousOn) sub ⟨_,mem_image_of_mem g zJ,hz⟩
  exact fun x hx => inside (mem_image_of_mem _ (show x ∈ J from
    ⟨by linarith [hx.1],by linarith [hx.2]⟩))

lemma Rails.upward (r : Rails q K C V) {i j m n : ℤ} (l : m+q ≤ 1+i) (u : 1+j+q ≤ n) :
    MapsTo up (lane K i j) (lane K m n) := by
  have sm := lane_move (i := i) (j := j) r.gate.k 1
  rw [Int.cast_one] at sm
  exact sm.mono_right (r.grow l u)

lemma Rails.separated (r : Rails q K C V) {i j k l : ℤ} {m : ℕ} (e : j+q ≤ (m:ℤ)+k) :
    Separated m (lane K i j) (lane K k l) := by
  intro x hx y hy h
  have z : move m y = x := sub_eq_zero.mp h
  have p := lane_move r.gate.k (m:ℤ) hy
  rw [Int.cast_natCast,z] at p
  exact disjoint_left.mp (r.lane_off e) hx p

end
end OMA.Tube

namespace OMA.Tube
open Set Topology Complex Filter OMA.H11
noncomputable section

variable {S T A : Set Space} {b : Space} {n : ℝ}

def inMark (n : ℝ) (x y : Space) := ratio (insideVec n x y) (outsideVec n x y)
def outMark (n : ℝ) (x y : Space) := ratio (outsideVec n x y) (insideVec n x y)
def Axes (n : ℝ) (S T : Set Space) (b : Space) : Prop :=
  (LogOn (T ∩ rim) fun y => inMark n b y) ∧ (LogOn (S ∩ rim) fun x => outMark n x b)

lemma axes_high (sb : b ∈ S) (st : S ⊆ T) (br : b ∈ rim)
    (high : ∀ x ∈ S, ∀ y ∈ T, x.2 < y.2 + n) : Axes n S T b := by
  have high' (x) (hx : x ∈ S) (y) (hy : y ∈ T) : 0 < (sec n x y).2 := sub_pos.mpr (high x hx y hy)
  have ne (x) (hx : x ∈ S) (y) (hy : y ∈ T) : sec n x y ≠ 0 := fun he =>
    (high' x hx y hy).ne (congrArg Prod.snd he.symm)
  have ci1 : Continuous (fun y => (insideVec n b y).1) :=
    ((in_cont n).comp (continuous_const.prodMk continuous_id)).fst
  have co1 : Continuous (fun y => (outsideVec n b y).1) :=
    ((out_cont n).comp (continuous_const.prodMk continuous_id)).fst
  have ci2 : Continuous (fun x => (insideVec n x b).1) :=
    ((in_cont n).comp (continuous_id.prodMk continuous_const)).fst
  have co2 : Continuous (fun x => (outsideVec n x b).1) :=
    ((out_cont n).comp (continuous_id.prodMk continuous_const)).fst
  constructor
  · have li := log_slit (s := T ∩ rim) ci1.continuousOn fun y hy =>
      mem_slitPlane_iff.mpr (.inl (project_pos (in_dot br (rim_sub hy.2) _) (high' _ sb _ hy.1)))
    have lo := log_slit (s := T ∩ rim) co1.continuousOn fun y hy =>
      mem_slitPlane_iff.mpr (.inl (project_pos (out_dot (rim_sub br) hy.2 _) (high' _ sb _ hy.1)))
    exact (li.div lo).congr fun y hy => ((in_spin br (rim_sub hy.2) (ne _ sb _ hy.1)).ratio_fst_div
      (out_spin (rim_sub br) hy.2 (ne _ sb _ hy.1)) (high' _ sb _ hy.1)).symm
  have li := log_slit (s := S ∩ rim) ci2.continuousOn fun x hx =>
    mem_slitPlane_iff.mpr (.inl (project_pos (in_dot hx.2 (rim_sub br) _) (high' _ hx.1 _ (st sb))))
  have lo := log_slit (s := S ∩ rim) co2.continuousOn fun x hx =>
    mem_slitPlane_iff.mpr (.inl (project_pos (out_dot (rim_sub hx.2) br _) (high' _ hx.1 _ (st sb))))
  exact (lo.div li).congr fun x hx => ((out_spin (rim_sub hx.2) br (ne _ hx.1 _ (st sb))).ratio_fst_div
    (in_spin hx.2 (rim_sub br) (ne _ hx.1 _ (st sb))) (high' _ hx.1 _ (st sb))).symm

lemma mark_step (n : ℝ) (x y : Space) :
    inMark (n+1) (up x) y = inMark n x y ∧ outMark n x (up y) = outMark (n+1) x y := by
  have h1 : sec (n+1) (up x) y = sec n x y := by
    unfold sec move up
    rw [show (0,n+1) = ((0,n):Space) + (0,1) by simp]
    unfold move
    abel
  have h2 : sec n x (up y) = sec (n+1) x y := by
    rw [sec,up,move_add,sec]
  simp only [inMark,outMark,insideVec,outsideVec,h1,h2,show (up x).1 = x.1 from move_fst _ _,
    show (up y).1 = y.1 from move_fst _ _,and_self]

lemma axes_step (ks : IsCompact S) (kt : IsCompact T) (st : S ⊆ T) (sa : A ⊆ S) (ar : A ⊆ rim)
    (pa : IsPreconnected A) (ha : b ∈ A) (ua : up b ∈ A)
    (hn : Separated n S T) (hn' : Separated (n+1) S T) (hi : Axes (n+1) S T b) : Axes n S T b := by
  constructor
  · have hc : ContinuousOn (fun p : Space × Space => inMark (n+1) p.1 p.2) (A ×ˢ (T ∩ rim)) :=
      ratio_on (v := fun p => sec (n+1) p.1 p.2)
        (in_cont _).continuousOn (out_cont _).continuousOn
        (fun p hp => out_spin (rim_sub (ar hp.1)) hp.2.2 (hn' _ (sa hp.1) _ hp.2.1))
    have ne : ∀ p ∈ A ×ˢ (T ∩ rim), inMark (n+1) p.1 p.2 ≠ 0 := by
      intro p hp
      have e := hn' _ (sa hp.1) _ hp.2.1
      exact (in_spin (ar hp.1) (rim_sub hp.2.2) e).ratio_ne
        (out_spin (rim_sub (ar hp.1)) hp.2.2 e) e
    exact (log_slice pa (kt.inter_right rim_closed) hc ne ha ua hi.1).congr fun _ _ => (mark_step _ _ _).1
  have hc : ContinuousOn (fun p : Space × Space => outMark n p.2 p.1) (A ×ˢ (S ∩ rim)) :=
    ratio_on (v := fun p => sec n p.2 p.1)
      ((out_cont n).comp continuous_swap).continuousOn ((in_cont n).comp continuous_swap).continuousOn
      (fun p hp => in_spin hp.2.2 (rim_sub (ar hp.1)) (hn _ hp.2.1 _ (st (sa hp.1))))
  have ne : ∀ p ∈ A ×ˢ (S ∩ rim), outMark n p.2 p.1 ≠ 0 := by
    intro p hp
    have e := hn _ hp.2.1 _ (st (sa hp.1))
    exact (out_spin (rim_sub hp.2.2) (ar hp.1) e).ratio_ne
      (in_spin hp.2.2 (rim_sub (ar hp.1)) e) e
  exact log_slice pa (ks.inter_right rim_closed) hc ne ua ha
    (hi.2.congr fun _ _ => (mark_step _ _ _).2.symm)

lemma axes {m : ℕ} (ks : IsCompact S) (kt : IsCompact T) (st : S ⊆ T)
    (sa : A ⊆ S) (ar : A ⊆ rim) (pa : IsPreconnected A) (ha : b ∈ A) (ua : up b ∈ A)
    (hn : ∀ n : ℕ, m ≤ n → Separated n S T) : Axes m S T b := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2 * limitZ T)
  have hi : Axes ((m:ℝ)+k) S T b := by
    apply axes_high (sa ha) st (ar ha)
    intro x hx y hy
    linarith [(abs_lt.mp (limitZ_lt kt (st hx))).2,(abs_lt.mp (limitZ_lt kt hy)).1,
      Nat.cast_nonneg (α := ℝ) m]
  suffices H : ∀ j : ℕ, Axes ((m:ℝ)+j) S T b → Axes m S T b from H _ hi
  intro j
  induction j with
  | zero => simpa using id (α := Axes m S T b)
  | succ j ih =>
    rw [Nat.cast_succ,← add_assoc]
    refine fun h => ih (axes_step ks kt st sa ar pa ha ua ?_ ?_ h)
    · simpa using hn (m+j) (by omega)
    simpa [Nat.cast_succ,← add_assoc] using hn (m+j+1) (by omega)
end
end OMA.Tube

namespace OMA.Tube
open Set Topology Filter
noncomputable section

variable {K C V : Set Space} {g : ℝ → Space} {q : ℤ} {m : ℕ}

set_option maxHeartbeats 600000 in
lemma Rails.corridor (r : Rails q K C V) (cent : MapsTo g unit (lane K (-q) q))
    (hm : 20*q ≤ (m:ℤ)) : Nonempty (Corridor m g) := by
  have h := r.q2
  obtain ⟨b,hb⟩ := r.gate.r.p.nonempty
  let E := lane K (-q) q
  let U := lane K (-3*q) (3*q)
  let D := lane K (-5*q) (5*q)
  let S := lane K (-7*q) (7*q)
  let T := lane K (-9*q) (9*q)
  obtain ⟨A,au,ar,pa,ba,ua⟩ := r.arc (i := -3*q) (j := 3*q) (by omega) (by omega) hb
  have be : b ∈ E := r.middle (by omega) le_rfl (r.gate.sub hb)
  have eu : E ⊆ U := r.grow (by omega) (by omega)
  have ud : U ⊆ D := r.grow (by omega) (by omega)
  have ds : D ⊆ S := r.grow (by omega) (by omega)
  have st : S ⊆ T := r.grow (by omega) (by omega)
  have sep : ∀ n : ℕ, m ≤ n → Separated n S T :=
    fun n hn => r.separated (by omega)
  have ax := axes (m := m) (r.lane_k _ _) (r.lane_k _ _) st
    (au.trans (ud.trans ds)) ar pa ba ua sep
  let Bx : Box m :=
    { S := S
      T := T
      b := b
      bs := ds (ud (eu be))
      br := ar ba
      ks := r.lane_k _ _
      kt := r.lane_k _ _
      cs := r.lane_p (by omega)
      st := st
      sub := lane_sub _ _ _
      sep := sep _ le_rfl
      clean := r.lane_clean (by omega) (by omega) (by omega)
      first := ax.1
      second := ax.2 }
  have us : MapsTo up D S := r.upward (by omega) (by omega)
  have cu : Clean U D := r.lane_clean (by omega) (by omega) (by omega)
  have pu : IsPreconnected U := r.lane_p (by omega)
  let w : Strip Bx :=
    { D := D
      C := U
      A := A
      ds := ds
      us := us
      cd := ud
      ac := au
      ar := ar
      ba := ba
      ua := ua
      kd := r.lane_k _ _
      kc := r.lane_k _ _
      cc := pu
      pa := pa
      clean := cu }
  have em : MapsTo up E U := r.upward (by omega) (by omega)
  exact ⟨Bx,w,E,r.lane_p (by omega),eu,em,be,cent zunit,cent.mono_right eu⟩

set_option maxHeartbeats 600000 in
theorem make_corridors : Corridors := by
  intro B W hB hW
  obtain ⟨k,hk⟩ := exists_nat_gt (4*(W+1))
  refine ⟨20*k,fun n hn g s => ?_⟩
  letI : TopologicalSpace s.Y := s.top
  letI : T2Space s.Y := s.t2
  let F := s.f ∘ s.j
  have h : Pitch F := ⟨s.cf.comp s.emb.continuous,s.period⟩
  obtain ⟨K,sk,C,gt⟩ := filled_gate s.emb s.cf h s.expand hB s.fill
  obtain ⟨V,kv,cv,pv,sv,cl⟩ := thick_clean s.emb s.cf h hW s.fillWide gt.p sk
  let q : ℤ := k
  have hq : 4*(W+1) < (q:ℝ) := by simpa [q] using hk
  have hq2 : 2 ≤ q := by exact_mod_cast (show (2:ℝ) ≤ q by linarith)
  have r : Rails q K C V := ⟨hq2,gt,kv,cv,pv,fun _ hx => (sv hx).1,cl,
    fun _ _ e => h.separate sv (by linarith) e⟩
  have center := r.center h sk hB (by linarith) s.cg (fun z => (s.inside z).le) s.bound
  exact r.corridor center (by unfold q; omega)

end
end OMA.Tube

open OMA.S_mo_326629 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326629.main) := by
  exact OMA.disproof_of_corridors OMA.Tube.make_corridors
