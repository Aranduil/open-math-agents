import OMAReductions.R_RiemannZetaValues_transcendental_three_R2_H1_R1_H1_R1_H4_R1_H4_R1

/-!
-- Source: https://github.com/openai/math/tree/0a7d702/lean/OAI/NumberTheory/Transcendence
-- Credit: OpenAI (openai/math, commit 0a7d702, Apache License 2.0)
Adapted under Apache License 2.0 into a shallow 4-ary reduction tree (<= 4 levels below H1).
-/

-- === MOD: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Budget ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Emb
open Real
variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
namespace Budget
variable {ι : Type*} {a b : ℝ} {f g : Emb K → ℝ}
lemma mean_le (h : Budget f a) : mean K f ≤ a := h.cost
lemma cost_nonneg (h : Budget f a) : 0 ≤ a :=
  (mean_nonneg h.light h.nonneg).trans h.mean_le
lemma of_le (h : Budget f a) (hn : ∀ v, 0 ≤ g v) (hle : ∀ v, g v ≤ f v) :
    Budget g a :=
  let hl := h.light.of_nonneg_of_le hn hle
  ⟨hl, hn, (mean_mono hl h.light hle).trans h.mean_le⟩
lemma zero : Budget (fun _ : Emb K => 0) 0 :=
  ⟨light_zero, fun _ => le_rfl, (map_zero (mean K)).le⟩
lemma arch (ha : 0 ≤ a) : Budget (fun v : Emb K => v.arch a) a :=
  budget_arch ha
lemma const_mul (h : Budget f a) (hb : 0 ≤ b) :
    Budget (fun v => b * f v) (b*a) :=
  h.mul hb
lemma sub_log (h : Budget f a) {y : K} (hy : ∀ v : Emb K, v.abv y ≤ exp (f v)) :
    Budget (fun v => f v - log (v.abv y)) a := by
  refine ⟨h.light.sub (light_log y), fun v => sub_nonneg.mpr ?_, ?_⟩
  · by_cases hz : y = 0
    · simpa [hz] using h.nonneg v
    · exact (log_le_iff_le_exp (v.abv.pos hz)).mpr (hy v)
  · rw [mean_sub, product_formula, sub_zero]
    exact h.mean_le
lemma logsAff {x : ι → K} (hx : (Set.range x).Finite) :
    Budget (fun v => v.logsAff x) (affineHeight x) :=
  budget_logsAff hx
lemma affineHeight_le (h : Budget f a) {x : ι → K}
    (hx : ∀ v : Emb K, ∀ i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ a :=
  h.aff hx
lemma height_le (h : Budget f a) {x : K} (hx : ∀ v : Emb K, v.abv x ≤ exp (f v)) :
    height x ≤ a :=
  h.affineHeight_le fun v _ => hx v
end Budget
end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real NumberField
variable {ι : Type*}
private theorem logHeight_intCast {F : Type*} [Field F] [NumberField F]
    (x : ι → ℤ) (i : ι) (hi : x i = 1) :
    Height.logHeight (fun j => (x j : F)) =
      Module.finrank ℚ F * log (⨆ j, ‖x j‖) := by
  have hx : (fun j => (x j : F)) ≠ 0 := by intro h; simpa [hi] using congrFun h i
  have : Nonempty ι := ⟨i⟩
  have hna (v : FinitePlace F) : (⨆ j, v (x j : F)) = 1 := by
    have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
    have hb (j : ι) : v (x j : F) ≤ 1 := hv.apply_intCast_le_one
    refine le_antisymm (ciSup_le hb) ?_
    have H : BddAbove (Set.range (fun j => v (x j : F))) :=
      ⟨1, by rintro _ ⟨j, rfl⟩; exact hb j⟩
    simpa [hi] using le_ciSup H i
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rw [finprod_eq_one_of_forall_eq_one hna, mul_one]
  simp only [InfinitePlace.map_intCast, Finset.prod_pow_eq_pow_sum,
    InfinitePlace.sum_mult_eq, Real.log_pow]
variable (K : Type*) [Field K] [CharZero K]
private lemma adjoin_intCast (x : ι → ℤ) :
    IntermediateField.adjoin ℚ (Set.range fun j => (x j : K)) = ⊥ := by
  rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  exact IntermediateField.intCast_mem _ _
theorem jointDegree_intCast (x : ι → ℤ) : jointDegree (fun j => (x j : K)) = 1 := by
  rw [jointDegree, adjoin_intCast, IntermediateField.finrank_bot]
theorem projectiveHeight_intCast_of_one {x : ι → ℤ} (hx : (Set.range x).Finite)
    (i : ι) (hi : x i = 1) :
    projectiveHeight (fun j => (x j : K)) = log (⨆ j, ‖x j‖) := by
  let F := IntermediateField.adjoin ℚ (Set.range fun j => (x j : K))
  have fd : FiniteDimensional ℚ F := by unfold F; rw [adjoin_intCast]; infer_instance
  have : NumberField F := @NumberField.mk _ _ _ fd
  rw [projectiveHeight]
  have hx' : (Set.range fun j => (x j : K)).Finite := by
    simpa [← Set.range_comp] using! hx.image (Int.cast : ℤ → K)
  rw [dif_pos ⟨hx', this⟩, jointDegree_intCast]
  change Height.logHeight (fun j => (x j : F)) / _ = _
  have hf : Module.finrank ℚ F = 1 := jointDegree_intCast K x
  rw [logHeight_intCast x i hi, hf, Nat.cast_one, div_one, one_mul]
theorem affineHeight_intCast {x : ι → ℤ} (hx : (Set.range x).Finite) :
    affineHeight (fun i => (x i : K)) = log (max 1 (⨆ i, ‖x i‖)) := by
  let y (i : Option ι) := i.elim 1 x
  have hy : (Set.range y).Finite :=
    (hx.insert 1).subset (by rintro _ ⟨(_|i), rfl⟩; exact .inl rfl; exact .inr ⟨_, rfl⟩)
  rw [affineHeight, show (fun i : Option ι => i.elim 1 (fun j => (x j : K))) =
    (fun i => (y i : K)) by ext (_|i) <;> simp [y]]
  rw [projectiveHeight_intCast_of_one K hy none rfl]
  congr 1
  have hx' : BddAbove (Set.range fun i => ‖x i‖) := by
    simpa only [← Set.range_comp] using! (hx.image norm).bddAbove
  have hy' : BddAbove (Set.range fun i => ‖y i‖) := by
    simpa only [← Set.range_comp] using! (hy.image norm).bddAbove
  have h1 : (1 : ℝ) ≤ ⨆ i, ‖y i‖ := by simpa [y] using le_ciSup hy' none
  refine le_antisymm (ciSup_le ?_)
    (max_le h1 (Real.iSup_le (fun i => le_ciSup hy' (some i)) (zero_le_one.trans h1)))
  rintro (_|i)
  · simp [y]
  exact (le_ciSup hx' i).trans (le_max_right ..)
theorem affineHeight_intCast_le {x : ι → ℤ} {H : ℝ} (hH : 0 ≤ H)
    (hx : ∀ i, ‖x i‖ ≤ exp H) : affineHeight (fun i => (x i : K)) ≤ H := by
  have hf : (Set.range x).Finite :=
    (isCompact_closedBall (0 : ℤ) (exp H)).finite_of_discrete.subset (by
      rintro _ ⟨i, rfl⟩; simpa using hx i)
  rw [affineHeight_intCast K hf, Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hH) (Real.iSup_le hx (exp_pos _).le)
theorem height_intCast (x : ℤ) :
    height (x : K) = log (max 1 ‖x‖) := by
  simpa [height] using affineHeight_intCast K (Set.finite_range (fun _ : Unit => x))
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Orbit ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open IntermediateField
variable {K ι : Type*} [Field K] [CharZero K] {x : ι → K}
public def conjugateTuples (x : ι → K) : Set (ι → K) :=
  Set.range (fun g : Gal(K/ℚ) ↦ fun i ↦ g (x i))
public def conjugateRanges (x : ι → K) : Set (Set K) :=
  Set.range (fun g : Gal(K/ℚ) ↦ Set.range (fun i ↦ g (x i)))
lemma conjugateRanges_eq (x : ι → K) :
    conjugateRanges x = Set.range '' conjugateTuples x :=
  Set.range_comp Set.range (fun g : Gal(K/ℚ) ↦ fun i ↦ g (x i))
public def allConjugates (x : ι → K) (p : Gal(K/ℚ) × ι) : K :=
  p.1 (x p.2)
lemma range_allConjugates (x : ι → K) :
    Set.range (allConjugates x) = ⋃₀ conjugateRanges x := by
  ext
  constructor
  · rintro ⟨⟨g, i⟩, rfl⟩
    exact ⟨_, ⟨g, rfl⟩, i, rfl⟩
  · rintro ⟨_, ⟨g, rfl⟩, i, rfl⟩
    exact ⟨(g, i), rfl⟩
lemma mem_fixingSubgroup_jointField (x : ι → K) (g : Gal(K/ℚ)) :
    g ∈ (jointField x).fixingSubgroup ↔ ∀ i, g (x i) = x i := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h i ↦ h _ (mem_jointField x i), fun h y hy ↦ ?_⟩
  have he : g.toAlgHom.comp (jointField x).val = (jointField x).val := by
    apply adjoin_algHom_ext
    rintro _ ⟨i, rfl⟩
    exact h i
  exact DFunLike.congr_fun he ⟨y, hy⟩
lemma fixingSubgroup_jointField (x : ι → K) :
    (jointField x).fixingSubgroup = MulAction.stabilizer Gal(K/ℚ) x := by
  ext
  rw [mem_fixingSubgroup_jointField, MulAction.mem_stabilizer_iff, funext_iff]
  rfl
open scoped Pointwise in
lemma ncard_conjugateRanges_le (H : Subgroup Gal(K/ℚ)) [H.FiniteIndex]
    (h : ∀ g ∈ H, ∀ i, g (x i) ∈ Set.range x) :
    (conjugateRanges x).ncard ≤ H.index := by
  have horb : conjugateRanges x = MulAction.orbit Gal(K/ℚ) (Set.range x) := by
    apply congrArg Set.range
    exact funext fun g ↦ Set.range_comp g x
  rw [horb, ← MulAction.index_stabilizer]
  apply Subgroup.index_antitone
  intro g hg
  rw [MulAction.mem_stabilizer_iff]
  show (g : Gal(K/ℚ)) '' Set.range x = _
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact h g hg i
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, h _ (H.inv_mem hg) i, g.apply_symm_apply _⟩
variable [Normal ℚ K]
lemma ncard_conjugateTuples (x : ι → K) :
    (conjugateTuples x).ncard = jointDegree x := by
  have : IsGalois ℚ K := ⟨⟩
  rw [jointDegree_eq, finrank_eq_fixingSubgroup_index, fixingSubgroup_jointField,
    MulAction.index_stabilizer]
  rfl
lemma finite_conjugateTuples (hx : (Set.range x).Finite) : (conjugateTuples x).Finite :=
  Set.finite_of_ncard_pos (by rw [ncard_conjugateTuples]; exact jointDegree_pos hx)
lemma jointDegree_le_index (H : Subgroup Gal(K/ℚ)) [H.FiniteIndex]
    (h : ∀ g ∈ H, ∀ i, g (x i) = x i) :
    jointDegree x ≤ H.index := by
  have : IsGalois ℚ K := ⟨⟩
  rw [jointDegree_eq, finrank_eq_fixingSubgroup_index]
  exact Subgroup.index_antitone (fun _ hg ↦ (mem_fixingSubgroup_jointField ..).mpr (h _ hg))
lemma finite_conjugateRanges (hx : (Set.range x).Finite) : (conjugateRanges x).Finite := by
  rw [conjugateRanges_eq]
  exact (finite_conjugateTuples hx).image _
lemma ncard_conjugateRanges_le_jointDegree (hx : (Set.range x).Finite) :
    (conjugateRanges x).ncard ≤ jointDegree x := by
  rw [conjugateRanges_eq, ← ncard_conjugateTuples]
  exact Set.ncard_image_le (finite_conjugateTuples hx)
lemma finiteRange_allConjugates (hx : (Set.range x).Finite) :
    (Set.range (allConjugates x)).Finite := by
  rw [range_allConjugates]
  refine (finite_conjugateRanges hx).sUnion ?_
  rintro _ ⟨g, rfl⟩
  exact finiteRange_map hx g
lemma affineHeight_allConjugates (hx : (Set.range x).Finite) :
    affineHeight (allConjugates x) ≤ (conjugateRanges x).ncard * affineHeight x := by
  classical
  let := (finite_conjugateRanges hx).fintype
  choose g hg using (fun s : conjugateRanges x ↦
    show ∃ g : Gal(K/ℚ), Set.range (fun i ↦ g (x i)) = s.val from s.property)
  calc
    _ ≤ ∑ s, affineHeight (fun i ↦ g s (x i)) := by
      refine affineHeight_le_sum_of_cover (fun s _ ↦ finiteRange_map hx (g s)) ?_
      rintro ⟨f, i⟩
      refine ⟨⟨_, f, rfl⟩, Finset.mem_univ _, ?_⟩
      rw [hg]
      exact ⟨i, rfl⟩
    _ = _ := by simp [affineHeight_map]
namespace Emb
lemma exists_comap_eq (v w : Emb K) (h : v.base = w.base) :
    ∃ g : Gal(K/ℚ), v.comap (g : K →+* K) = w := by
  rcases v with ⟨p, κ⟩
  rcases w with ⟨q, σ⟩
  change p = q at h
  subst q
  let := κ.toAlgebra
  exact ⟨σ.toRatAlgHom.restrictNormal' K, congrArg (mk p)
    (RingHom.ext (σ.toRatAlgHom.restrictNormal_commutes K))⟩
lemma logsAff_le_conjugateRanges (v : Emb K) (hx : (Set.range x).Finite) :
    v.logsAff x ≤ (conjugateRanges x).ncard * affineHeight x := by
  have hf := finiteRange_allConjugates hx
  have h (w : Emb K) (hw : w.base = v.base) : v.logsAff x ≤ w.logsAff (allConjugates x) := by
    obtain ⟨g, rfl⟩ := exists_comap_eq w v hw
    exact logsAff_le _ (w.logsAff_nonneg hf) fun i ↦ w.abv_le_exp_logsAff hf (g, i)
  refine le_trans ?_ (affineHeight_allConjugates hx)
  rw [← mean_logsAff hf]
  refine le_trans ?_ (contribution_le_mean v.base (light_logsAff hf)
    (fun w ↦ w.logsAff_nonneg hf))
  obtain ⟨b, hb⟩ := (light_logsAff hf).bounded
  rw [contribution_apply]
  exact (localMean_mem_Icc (fun σ ↦ ⟨h ⟨_, σ⟩ rfl,
    (le_abs_self _).trans (hb ⟨_, σ⟩)⟩)).1
lemma abv_le_conjugateRanges (v : Emb K) (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ Real.exp ((conjugateRanges x).ncard * affineHeight x) :=
  (v.abv_le_exp_logsAff hx i).trans (Real.exp_le_exp.mpr (v.logsAff_le_conjugateRanges hx))
end Emb
lemma Emb.abv_le_index (v : Emb K) (hx : (Set.range x).Finite)
    (H : Subgroup Gal(K/ℚ)) [H.FiniteIndex]
    (h : ∀ g ∈ H, ∀ i, g (x i) ∈ Set.range x) (i : ι) :
    v.abv (x i) ≤ Real.exp (H.index * affineHeight x) :=
  (v.abv_le_conjugateRanges hx i).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ncard_conjugateRanges_le H h))
      (affineHeight_nonneg _)))
section Complex
lemma Emb.abv_le_numberField (v : Emb qbar) {x : ι → qbar} (hx : (Set.range x).Finite)
    (k : IntermediateField ℚ ℂ) [NumberField k]
    (h : ∀ g ∈ GK k, ∀ i, g (x i) ∈ Set.range x) (i : ι) :
    v.abv (x i) ≤ Real.exp (Module.finrank ℚ k * affineHeight x) := by
  rw [← index_GK]
  exact v.abv_le_index hx (GK k) h i
lemma norm_galois_le_numberField {x : ι → qbar} (hx : (Set.range x).Finite)
    (k : IntermediateField ℚ ℂ) [NumberField k]
    (h : ∀ g ∈ GK k, ∀ i, g (x i) ∈ Set.range x) (σ : GQ) (i : ι) :
    ‖(σ (x i) : ℂ)‖ ≤ Real.exp (Module.finrank ℚ k * affineHeight x) :=
  Emb.abv_le_numberField ⟨none, qbar.val.toRingHom.comp σ⟩ hx k h i
end Complex
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.AbsoluteLaws ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
variable {ι : Type*}
public instance : Laws (Emb K) where
  light_arch c := by simp only [arch_emb]; exact Emb.light_arch c
  light_log := Emb.light_log
  light_of_le hg := Emb.light.mono hg
  light_add hf hg := Emb.light.add hf hg
  light_mul c _ hf := Emb.light.const_mul hf c
  mean_arch c := by simp only [arch_emb]; exact Emb.mean_arch c
  product_formula := Emb.product_formula
  mean_mono hf hg := Emb.mean_mono hf hg
  mean_add _ _ := Emb.mean_add ..
  mean_mul _ _ _ := Emb.mean_const_mul ..
lemma log_sup_emb (v : Emb K) (x : ι → K) : log (sup v x) = v.logs x := rfl
lemma height_sup_emb {x : ι → K} (hx : (Set.range x).Finite) :
    height (sup (P := Emb K)) x = projectiveHeight x :=
  Emb.mean_logs hx
lemma height_sup_emb_finite [Finite ι] (x : ι → K) :
    height (sup (P := Emb K)) x = projectiveHeight x :=
  height_sup_emb (Set.finite_range _)
lemma height_test_emb [Finite ι] {V : Type*} [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] (ι → K)) (x : V) :
    height (fun v : Emb K => test v f) x = projectiveHeight (f x) :=
  height_sup_emb_finite _
lemma height_affine_emb {x : ι → K} (hx : (Set.range x).Finite) :
    height (sup (P := Emb K)) (fun o => Option.elim o 1 x) = affineHeight x :=
  Emb.mean_logsAff hx
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι : Type*}
lemma arch_eq {v : P} (h : IsArch v) (c : ℝ) : arch v c = c := if_pos h
lemma arch_eq_zero {v : P} (h : ¬IsArch v) (c : ℝ) : arch v c = 0 := if_neg h
@[simp] lemma arch_zero (v : P) : arch v 0 = 0 := by simp [arch]
lemma arch_add (v : P) (a b : ℝ) : arch v (a + b) = arch v a + arch v b := by
  by_cases h : IsArch v <;> simp [arch, h]
lemma arch_neg (v : P) (a : ℝ) : arch v (-a) = - arch v a := by
  by_cases h : IsArch v <;> simp [arch, h]
lemma arch_sub (v : P) (a b : ℝ) : arch v (a - b) = arch v a - arch v b := by
  rw [sub_eq_add_neg, arch_add, arch_neg, ← sub_eq_add_neg]
lemma arch_const_mul (v : P) (a b : ℝ) : arch v (a * b) = a * arch v b := by
  by_cases h : IsArch v <;> simp [arch, h]
 lemma arch_mono (v : P) {a b : ℝ} (h : a ≤ b) : arch v a ≤ arch v b := by
  unfold arch
  split <;> [exact h; exact le_rfl]
lemma arch_nonneg (v : P) {a : ℝ} (h : 0 ≤ a) : 0 ≤ arch v a :=
  (arch_zero _).symm.trans_le (arch_mono v h)
export Laws (light_arch light_log mean_mono mean_arch mean_mul mean_add product_formula)
section
variable [Laws P] {f g : P → ℝ}
lemma light_zero : Light (fun _ : P => 0) := by
  simpa using (light_arch (P := P) 0)
lemma Light.mono (hg : Light g) (h : ∀ v, |f v| ≤ |g v|) : Light f :=
  Laws.light_of_le hg h
lemma Light.add (hf : Light f) (hg : Light g) : Light fun v => f v + g v :=
  Laws.light_add hf hg
lemma Light.const_mul (c : ℝ) (hf : Light f) : Light fun v => c * f v :=
  Laws.light_mul c hf
lemma Light.abs (hf : Light f) : Light fun v => |f v| :=
  hf.mono (fun _ => (abs_abs _).le)
lemma Light.neg (hf : Light f) : Light fun v => - f v :=
  hf.mono (fun _ => (abs_neg _).le)
lemma Light.sub (hf : Light f) (hg : Light g) : Light fun v => f v - g v := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg
lemma light_squeeze {h : P → ℝ} (hf : Light f) (hg : Light g)
    (hl : ∀ v, f v ≤ h v) (hr : ∀ v, h v ≤ g v) : Light h := by
  apply (hf.abs.add hg.abs).mono
  intro v
  rw [abs_of_nonneg (by positivity : 0 ≤ |f v| + |g v|), abs_le]
  exact ⟨le_trans (by linear_combination abs_nonneg (g v) + neg_le_abs (f v)) (hl v),
    (hr v).trans (by linear_combination abs_nonneg (f v) + le_abs_self (g v))⟩
lemma Light.max (hf : Light f) (hg : Light g) : Light fun v => max (f v) (g v) := by
  refine light_squeeze hf (hf.abs.add hg.abs) (fun _ => le_max_left ..) fun v => ?_
  exact max_le
    ((le_abs_self _).trans <| le_add_of_nonneg_right (abs_nonneg _))
    ((le_abs_self _).trans <| le_add_of_nonneg_left (abs_nonneg _))
lemma mean_zero : mean (fun _ : P => 0) = 0 := by simpa using (mean_arch (P := P) 0)
lemma mean_nonneg (hf : Light f) (h : ∀ v, 0 ≤ f v) : 0 ≤ mean f :=
  mean_zero.symm.trans_le (mean_mono light_zero hf h)
lemma mean_neg (hf : Light f) : mean (fun v => -f v) = -mean f := by
  simpa using mean_mul (-1) hf
lemma mean_sub (hf : Light f) (hg : Light g) :
    mean (fun v => f v - g v) = mean f - mean g := by
  simp only [sub_eq_add_neg]
  rw [mean_add hf hg.neg, mean_neg hg]
end
public structure HasMean (f : P → ℝ) (m : ℝ) : Prop where
  light : Light f
  eq : mean f = m
theorem Light.hasMean {f : P → ℝ} (hf : Light f) : HasMean f (mean f) := ⟨hf, rfl⟩
section
variable [Laws P] {f g : P → ℝ} {a b : ℝ}
theorem HasMean.le (hf : HasMean f a) (hg : HasMean g b)
    (h : ∀ v, f v ≤ g v) : a ≤ b := by
  rw [← hf.eq, ← hg.eq]
  exact mean_mono hf.light hg.light h
theorem hasMean_arch (c : ℝ) : HasMean (fun v : P => arch v c) c :=
  ⟨light_arch c, mean_arch c⟩
theorem hasMean_log (x : K) : HasMean (fun v : P => log (abv v x)) 0 :=
  ⟨light_log _, product_formula _⟩
theorem hasMean_zero : HasMean (fun _ : P => 0) 0 := ⟨light_zero, mean_zero⟩
theorem HasMean.neg (hf : HasMean f a) : HasMean (fun v => -f v) (-a) :=
  ⟨hf.light.neg, by rw [mean_neg hf.light, hf.eq]⟩
theorem HasMean.add (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun v => f v + g v) (a + b) :=
  ⟨hf.light.add hg.light, by rw [mean_add hf.light hg.light, hf.eq, hg.eq]⟩
theorem HasMean.sub (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun v => f v - g v) (a - b) :=
  ⟨hf.light.sub hg.light, by rw [mean_sub hf.light hg.light, hf.eq, hg.eq]⟩
theorem HasMean.const_mul (c : ℝ) (hf : HasMean f a) :
    HasMean (fun v => c * f v) (c * a) :=
  ⟨hf.light.const_mul c, by rw [mean_mul c hf.light, hf.eq]⟩
theorem hasMean_sum {s : Finset ι} {f : ι → P → ℝ} {m : ι → ℝ}
    (h : ∀ i ∈ s, HasMean (f i) (m i)) :
    HasMean (fun v => ∑ i ∈ s, f i v) (∑ i ∈ s, m i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (hasMean_zero (P := P))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih (fun _ hj => h _ (by simp [hj])))
lemma light_sum {s : Finset ι} {f : ι → P → ℝ}
    (h : ∀ i ∈ s, Light (f i)) : Light (fun v => ∑ i ∈ s, f i v) :=
  (hasMean_sum (fun i hi => (h i hi).hasMean)).light
lemma mean_sum {s : Finset ι} {f : ι → P → ℝ}
    (h : ∀ i ∈ s, Light (f i)) :
    mean (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, mean (f i) :=
  (hasMean_sum (fun i hi => (h i hi).hasMean)).eq
lemma exists_light_bound [Finite ι] {f : ι → P → ℝ}
    (h : ∀ i, Light (f i)) :
    ∃ g, Light g ∧ (∀ v, 0 ≤ g v) ∧ ∀ v i, f i v ≤ g v := by
  cases nonempty_fintype ι
  refine ⟨_, light_sum (s := Finset.univ) (fun i _ => (h i).abs),
    fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun v i => ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |f j v|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
end
theorem isSeminorm_abv (v : P) : IsSeminorm v (abv v) where
  nonneg := (abv v).nonneg
  add_le := (abv v).add_le
  smul := map_mul (abv v)
  nonarch := System.nonarch v
theorem isSeminorm_zero (v : P) : IsSeminorm v (fun _ : V => 0) where
  nonneg _ := le_rfl
  add_le := by simp
  smul := by simp
  nonarch _ _ _ := le_max_left ..
variable {v : P}
namespace IsSeminorm
variable {g : V → ℝ} (hg : IsSeminorm v g)
include hg
theorem map_zero : g 0 = 0 := by simpa using hg.smul 0 0
theorem map_neg (x : V) : g (-x) = g x := by simpa using hg.smul (-1) x
theorem sub_le (x y : V) : g (x - y) ≤ g x + g y := by
  simpa only [sub_eq_add_neg, hg.map_neg] using hg.add_le x (-y)
theorem comp (f : W →ₗ[K] V) : IsSeminorm v (fun x => g (f x)) where
  nonneg _ := hg.nonneg _
  add_le x y := by rw [map_add]; exact hg.add_le ..
  smul a x := by rw [map_smul, hg.smul]
  nonarch hv x y := by simp only [map_add]; exact hg.nonarch hv _ _
theorem scale {c : ℝ} (hc : 0 ≤ c) : IsSeminorm v (fun x => c * g x) where
  nonneg x := mul_nonneg hc (hg.nonneg x)
  add_le x y := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hg.add_le ..) hc
  smul a x := by rw [hg.smul, mul_left_comm]
  nonarch hv x y := by
    beta_reduce
    rw [← mul_max_of_nonneg _ _ hc]
    exact mul_le_mul_of_nonneg_left (hg.nonarch hv _ _) hc
theorem sum_le (s : Finset ι) (f : ι → V) :
    g (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [hg.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hg.add_le ..).trans (add_le_add le_rfl ih)
theorem sum_bound_nonarch (hv : ¬IsArch v) {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) : g (∑ i ∈ s, f i) ≤ C := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [hg.map_zero] using hC
  exact ((hg.nonarch hv).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)
theorem sum_bound {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) :
    g (∑ i ∈ s, f i) ≤ exp (arch v (log s.card)) * C := by
  by_cases hv : IsArch v
  · refine (hg.sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
    rw [arch_eq hv, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_exp_log _) hC
  · simpa only [arch_eq_zero hv, exp_zero, one_mul] using hg.sum_bound_nonarch hv hC h
theorem sum_bound' [Fintype ι] {f : ι → V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, g (f i) ≤ C) :
    g (∑ i, f i) ≤ exp (arch v (log (Fintype.card ι))) * C :=
  hg.sum_bound hC (fun i _ => h i)
end IsSeminorm
theorem isSeminorm_iSup {g : ι → V → ℝ} (hg : ∀ i, IsSeminorm v (g i))
    (hb : ∀ x, BddAbove (Set.range (fun i => g i x))) :
    IsSeminorm v (fun x => ⨆ i, g i x) := by
  have h0 (x : V) : 0 ≤ ⨆ i, g i x := iSup_nonneg fun i => (hg i).nonneg x
  refine ⟨h0, fun x y => Real.iSup_le ?_ (add_nonneg (h0 _) (h0 _)),
    fun a x => ?_, fun hv x y => Real.iSup_le ?_ ((h0 _).trans (le_max_left ..))⟩
  · exact fun i => ((hg i).add_le x y).trans (add_le_add (le_ciSup (hb x) i) (le_ciSup (hb y) i))
  · rw [mul_iSup_of_nonneg ((abv v).nonneg _)]
    exact iSup_congr (fun i => (hg i).smul a x)
  · exact fun i => ((hg i).nonarch hv x y).trans (max_le_max (le_ciSup (hb x) i) (le_ciSup (hb y) i))
namespace IsGauge
variable {g : V → ℝ} (hg : IsGauge v g)
include hg
theorem zero_iff (x : V) : g x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; exact hg.map_zero⟩
  by_contra hx
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨C, hc⟩ := hg.bound f
  specialize hc x
  norm_num [h, hf] at hc
theorem pos {x : V} (hx : x ≠ 0) : 0 < g x :=
  (hg.nonneg _).lt_of_ne' ((hg.zero_iff _).not.mpr hx)
theorem bound_exp (f : V →ₗ[K] K) : ∃ c : ℝ, ∀ x, abv v (f x) ≤ exp c * g x := by
  obtain ⟨C, h⟩ := hg.bound f
  exact ⟨log C, fun x => (h x).trans (mul_le_mul_of_nonneg_right (le_exp_log _) (hg.nonneg _))⟩
theorem bound_finite [Finite ι] (f : ι → V →ₗ[K] K) :
    ∃ c : ℝ, ∀ x i, abv v (f i x) ≤ exp c * g x := by
  choose c h using fun i => hg.bound_exp (f i)
  obtain ⟨d, hd⟩ := (Set.finite_range c).bddAbove
  exact ⟨d, fun x i => (h i x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr <| hd <| Set.mem_range_self i) (hg.nonneg _))⟩
theorem comp {f : W →ₗ[K] V} (hf : Function.Injective f) :
    IsGauge v (fun x => g (f x)) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨hg.toIsSeminorm.comp _, fun l => ?_⟩
  obtain ⟨C, h⟩ := hg.bound (l.comp r)
  refine ⟨C, fun x => ?_⟩
  have hr' : r (f x) = x := LinearMap.congr_fun hr x
  simpa only [LinearMap.comp_apply, hr'] using h (f x)
theorem submodule (S : Submodule K V) : IsGauge v (fun x : S => g x) :=
  hg.comp S.subtype_injective
theorem of_le {h : V → ℝ} (hh : IsSeminorm v h) (C : ℝ)
    (hC : ∀ x, g x ≤ C * h x) : IsGauge v h := by
  refine ⟨hh, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hg.bound_exp f
  refine ⟨exp c * C, fun x => (hc x).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC _) (exp_pos _).le
theorem scale {c : ℝ} (hc : 0 < c) : IsGauge v (fun x => c * g x) :=
  hg.of_le (hg.toIsSeminorm.scale hc.le) (c⁻¹) (fun _ => (inv_mul_cancel_left₀ hc.ne' _).symm.le)
end IsGauge
namespace Good
variable {g : P → V → ℝ} (hg : Good g)
include hg
theorem isGauge (v) : IsGauge v (g v) := by
  refine ⟨hg.seminorm v, fun f => ?_⟩
  obtain ⟨E, -, h⟩ := hg.lower f
  exact ⟨_, h v⟩
theorem nonneg (v) (x) : 0 ≤ g v x := (hg.seminorm v).nonneg x
theorem pos (v) {x} (hx : x ≠ 0) : 0 < g v x := (hg.isGauge v).pos hx
theorem map_zero (v) : g v 0 = 0 := (hg.seminorm v).map_zero
theorem smul (v) (a : K) (x) : g v (a • x) = abv v a * g v x :=
  (hg.seminorm v).smul ..
theorem comp {f : W →ₗ[K] V} (hf : Function.Injective f) :
    Good (fun v x => g v (f x)) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨fun v => (hg.seminorm v).comp _, fun _ => hg.upper _, fun l => ?_⟩
  obtain ⟨E, hE, h⟩ := hg.lower (l.comp r)
  refine ⟨E, hE, fun v x => ?_⟩
  have hr' : r (f x) = x := LinearMap.congr_fun hr x
  simpa only [LinearMap.comp_apply, hr'] using h v (f x)
theorem submodule (S : Submodule K V) : Good (fun v (x : S) => g v x) :=
  hg.comp S.subtype_injective
variable [Laws P]
theorem upper_finite [Finite ι] (x : ι → V) :
    ∃ E, Light E ∧ ∀ v i, g v (x i) ≤ exp (E v) := by
  choose E hE h using fun i => hg.upper (x i)
  obtain ⟨F, hF, -, h'⟩ := exists_light_bound hE
  exact ⟨F, hF, fun v i => (h i v).trans (exp_le_exp.mpr <| h' v i)⟩
theorem lower_finite [Finite ι] (f : ι → V →ₗ[K] K) :
    ∃ E, Light E ∧ ∀ v x i, abv v (f i x) ≤ exp (E v) * g v x := by
  choose E hE h using fun i => hg.lower (f i)
  obtain ⟨F, hF, -, h'⟩ := exists_light_bound hE
  exact ⟨F, hF, fun v x i => (h i v x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr <| h' v i) (hg.nonneg ..))⟩
theorem of_compare {h : P → V → ℝ} (hs : ∀ v, IsSeminorm v (h v))
    {E F : P → ℝ} (hE : Light E) (hF : Light F)
    (he : ∀ v x, g v x ≤ exp (E v) * h v x)
    (hf : ∀ v x, h v x ≤ exp (F v) * g v x) : Good h := by
  refine ⟨hs, fun x => ?_, fun f => ?_⟩
  · obtain ⟨A, hA, ha⟩ := hg.upper x
    refine ⟨_, hF.add hA, fun v => (hf _ _).trans ?_⟩
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left (ha _) (exp_pos _).le
  · obtain ⟨A, hA, ha⟩ := hg.lower f
    refine ⟨_, hA.add hE, fun v x => (ha _ _).trans ?_⟩
    rw [exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (he _ _) (exp_pos _).le
theorem scale {E : P → ℝ} (hE : Light E) :
    Good (fun v x => exp (E v) * g v x) := by
  refine hg.of_compare (fun v => (hg.seminorm v).scale (exp_pos _).le) hE.neg hE
    (fun v x => ?_) (fun _ _ => le_rfl)
  rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
theorem light_log (x : V) : Light fun v => log (g v x) := by
  by_cases hx : x = 0
  · simpa only [hx, hg.map_zero, log_zero] using (light_zero (P := P))
  obtain ⟨A, hA, ha⟩ := hg.upper x
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨B, hB, hb⟩ := hg.lower f
  refine light_squeeze hB.neg hA (fun v => ?_) (fun v => (log_le_iff_le_exp (hg.pos v hx)).mpr (ha v))
  rw [← exp_le_exp, exp_log (hg.pos v hx), exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _), mul_comm]
  simpa [hf] using hb v x
theorem hasMean_height (x : V) : HasMean (fun v => log (g v x)) (height g x) :=
  (hg.light_log _).hasMean
theorem height_zero : height g 0 = 0 := by simp [height, hg.map_zero, mean_zero]
theorem height_smul {a : K} (ha : a ≠ 0) (x : V) :
    height g (a • x) = height g x := by
  by_cases hx : x = 0
  · rw [hx, smul_zero]
  have e v : log (g v (a • x)) = log (abv v a) + log (g v x) := by
    rw [hg.smul, log_mul (by simpa) (hg.pos v hx).ne']
  unfold height
  simp_rw [e]
  exact (((hasMean_log _).add (hg.hasMean_height _)).eq).trans (zero_add _)
theorem height_le {x : V} (hx : x ≠ 0)
    {E : P → ℝ} (hE : Light E) (h : ∀ v, g v x ≤ exp (E v)) :
    height g x ≤ mean E :=
  (hg.hasMean_height x).le hE.hasMean (fun v => (log_le_iff_le_exp (hg.pos v hx)).mpr (h v))
theorem neg_le_height {x : V} {a : K} (ha : a ≠ 0)
    {E : P → ℝ} (hE : Light E) (h : ∀ v, abv v a ≤ exp (E v) * g v x) :
    - mean E ≤ height g x := by
  rw [neg_le_iff_add_nonneg']
  refine (hasMean_log a).le (hE.hasMean.add (hg.hasMean_height _)) (fun v => ?_)
  exact (log_le_iff_le_exp ((abv v).pos ha)).mpr ((h v).trans (by
    rw [exp_add]; exact mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le))
end Good
theorem isGauge_abv (v : P) : IsGauge v (abv v) where
  toIsSeminorm := isSeminorm_abv v
  bound f := by
    refine ⟨abv v (f 1), fun x => ?_⟩
    rw [mul_comm, ← map_mul, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
theorem good_abv [Laws P] : Good (fun v : P => abv v) where
  seminorm := isSeminorm_abv
  upper x := ⟨_, light_log x, fun _ => le_exp_log _⟩
  lower f := by
    refine ⟨_, light_log (f 1), fun v x => ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_exp_log _) ((abv v).nonneg _))
    rw [mul_comm, ← map_mul, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
omit [AddCommGroup V] [Module K V] in
theorem copies_le {g : V → ℝ} {x : ι → V} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, g (x i) ≤ c) : copies g x ≤ c := Real.iSup_le h hc
omit [AddCommGroup V] [Module K V] in
theorem le_copies [Finite ι] (g : V → ℝ) (x : ι → V) (i : ι) :
    g (x i) ≤ copies g x := le_ciSup (Set.finite_range (fun i => g (x i))).bddAbove i
theorem IsSeminorm.copies [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g) :
    IsSeminorm v (copies (ι := ι) g) :=
  isSeminorm_iSup (fun i => hg.comp (LinearMap.proj (φ := fun _ => V) i))
    (fun _ => (Set.finite_range _).bddAbove)
theorem IsSeminorm.copies_single [Finite ι] [DecidableEq ι] {g : V → ℝ}
    (hg : IsSeminorm v g) (i : ι) (x : V) : Gauge.copies g (Pi.single i x) = g x := by
  apply le_antisymm
  · refine copies_le (hg.nonneg _) fun j => ?_
    by_cases h : j = i
    · rw [h, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, hg.map_zero]; exact hg.nonneg _
  · simpa using le_copies g (Pi.single i x) i
theorem IsSeminorm.bound_on_copies [Fintype ι] [DecidableEq ι] {g : V → ℝ}
    (hg : IsSeminorm v g) {h : W → ℝ} (hh : IsSeminorm v h)
    (f : (ι → V) →ₗ[K] W) {c : ℝ}
    (hf : ∀ y i, h (f (Pi.single i y)) ≤ exp c * g y) (x) :
    h (f x) ≤ exp (arch v (log (Fintype.card ι)) + c) * Gauge.copies g x := by
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
  rw [exp_add, mul_assoc]
  exact hh.sum_bound' (mul_nonneg (exp_pos _).le (hg.copies.nonneg _))
    (fun i => (hf _ i).trans <| mul_le_mul_of_nonneg_left (le_copies g x i) (exp_pos _).le)
theorem IsGauge.copies [Finite ι] {g : V → ℝ} (hg : IsGauge v g) :
    IsGauge v (copies (ι := ι) g) := by
  refine ⟨hg.toIsSeminorm.copies, fun f => ?_⟩
  cases nonempty_fintype ι
  obtain ⟨c, hc⟩ := hg.bound_finite (fun i => f.comp (LinearMap.single K (fun _ => V) i))
  exact ⟨_, hg.bound_on_copies (isSeminorm_abv _) f (c := c) hc⟩
theorem Good.copies [Laws P] [Finite ι] {g : P → V → ℝ} (hg : Good g) :
    Good (fun v => copies (ι := ι) (g v)) := by
  refine ⟨fun v => (hg.seminorm v).copies, fun x => ?_, fun f => ?_⟩
  · obtain ⟨E, hE, h⟩ := hg.upper_finite x
    exact ⟨E, hE, fun v => copies_le (exp_pos _).le (h v)⟩
  · cases nonempty_fintype ι
    obtain ⟨E, hE, h⟩ := hg.lower_finite (fun i => f.comp (LinearMap.single K (fun _ => V) i))
    exact ⟨_, (light_arch _).add hE,
      fun v => (hg.seminorm v).bound_on_copies (isSeminorm_abv _) f (c := E v) (h v)⟩
theorem sup_nonneg (v : P) (x : ι → K) : 0 ≤ sup v x :=
  iSup_nonneg (fun _ => (abv v).nonneg _)
theorem sup_le {x : ι → K} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, abv v (x i) ≤ c) :
    sup v x ≤ c := Real.iSup_le h hc
theorem le_sup [Finite ι] (v : P) (x : ι → K) (i : ι) :
    abv v (x i) ≤ sup v x := le_copies _ _ _
theorem isGauge_sup [Finite ι] (v : P) : IsGauge v (sup (ι := ι) v) :=
  (isGauge_abv v).copies
theorem good_sup [Laws P] [Finite ι] : Good (sup (P := P) (ι := ι)) :=
  good_abv.copies
@[simp]
theorem sup_single [Finite ι] [DecidableEq ι] (v : P) (i : ι) (x : K) :
    sup v (Pi.single i x) = abv v x :=
  (isSeminorm_abv v).copies_single i x
theorem le_test [Finite ι] (v : P) (f : V →ₗ[K] (ι → K)) (x : V) (i : ι) :
    abv v (f x i) ≤ test v f x := le_sup v (f x) i
theorem test_le {f : V →ₗ[K] (ι → K)} {x : V} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, abv v (f x i) ≤ c) : test v f x ≤ c :=
  sup_le hc h
theorem test_nonneg (v : P) (f : V →ₗ[K] (ι → K)) (x : V) : 0 ≤ test v f x :=
  sup_nonneg v (f x)
theorem isSeminorm_test [Finite ι] (v : P) (f : V →ₗ[K] (ι → K)) :
    IsSeminorm v (test v f) :=
  (isGauge_sup v).toIsSeminorm.comp f
theorem isGauge_test [Finite ι] (v : P) {f : V →ₗ[K] (ι → K)}
    (hf : Function.Injective f) : IsGauge v (test v f) :=
  (isGauge_sup v).comp hf
theorem good_test [Laws P] [Finite ι] {f : V →ₗ[K] (ι → K)}
    (hf : Function.Injective f) : Good (fun v : P => test v f) :=
  good_sup.comp hf
theorem height_sup_nonneg [Laws P] [Finite ι] (x : ι → K) :
    0 ≤ height (sup (P := P)) x := by
  by_cases hx : x = 0
  · rw [hx, good_sup.height_zero]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by simpa [funext_iff] using hx
  have := (good_sup (P := P)).neg_le_height (x := x) hi light_zero
    (fun v => by simpa using le_sup v x i)
  simpa [mean_zero] using this
theorem height_test_nonneg [Laws P] [Finite ι] (f : V →ₗ[K] (ι → K)) (x : V) :
    0 ≤ height (fun v : P => test v f) x :=
  height_sup_nonneg (f x)
theorem isGauge_repr [Finite ι] (v : P) (b : Basis ι K V) :
    IsGauge v (fun x => sup v (b.repr x)) := by
  simpa only [LinearEquiv.coe_coe, Basis.equivFun_apply] using
    (isGauge_sup v).comp (f := b.equivFun.toLinearMap) b.equivFun.injective
theorem good_repr [Laws P] [Finite ι] (b : Basis ι K V) :
    Good (fun v : P => fun x => sup v (b.repr x)) := by
  simpa only [LinearEquiv.coe_coe, Basis.equivFun_apply] using
    (good_sup (P := P)).comp (f := b.equivFun.toLinearMap) b.equivFun.injective
@[simp]
theorem sup_repr_self [Finite ι] (v : P) (b : Basis ι K V) (i) :
    sup v (b.repr (b i)) = 1 := by simp [Finsupp.single_eq_pi_single]
theorem IsSeminorm.le_of_basis [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) {x : V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, abv v (b.repr x i) * g (b i) ≤ C) :
    g x ≤ exp (arch v (log (finrank K V))) * C := by
  cases nonempty_fintype ι
  rw [← b.sum_repr x, Module.finrank_eq_card_basis b]
  exact hg.sum_bound' hC (fun i => by rw [hg.smul]; exact h i)
theorem IsSeminorm.le_repr [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) {c : ℝ} (h : ∀ i, g (b i) ≤ exp c) (x : V) :
    g x ≤ exp (arch v (log (finrank K V)) + c) * sup v (b.repr x) := by
  rw [exp_add, mul_assoc, mul_comm (exp c)]
  exact hg.le_of_basis b (mul_nonneg (sup_nonneg ..) (exp_pos _).le)
    (fun i => mul_le_mul (le_sup v _ i) (h i) (hg.nonneg _) (sup_nonneg ..))
theorem isGauge_of_basis [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) (c : ℝ) (h : ∀ x i, abv v (b.repr x i) ≤ exp c * g x) : IsGauge v g :=
  (isGauge_repr v b).of_le hg (exp c) fun x =>
    sup_le (mul_nonneg (exp_pos _).le (hg.nonneg _)) (h x)
theorem good_of_basis [Laws P] [Finite ι] {g : P → V → ℝ}
    (hg : ∀ v, IsSeminorm v (g v)) (b : Basis ι K V)
    {E F : P → ℝ} (hE : Light E) (hF : Light F)
    (he : ∀ v i, g v (b i) ≤ exp (E v))
    (hf : ∀ v x i, abv v (b.repr x i) ≤ exp (F v) * g v x) : Good g :=
  (good_repr b).of_compare hg hF ((light_arch _).add hE)
    (fun v x => sup_le (mul_nonneg (exp_pos _).le ((hg v).nonneg _)) (hf v x))
    (fun v x => (hg v).le_repr b (he v) x)
theorem exists_exp_upper [Finite ι] (x : ι → ℝ) :
    ∃ c : ℝ, ∀ i, x i ≤ exp c := by
  obtain ⟨C, hC⟩ := (Set.finite_range x).bddAbove
  exact ⟨_, fun i => (hC (Set.mem_range_self i)).trans (le_exp_log _)⟩
theorem IsGauge.lower_basis [Finite ι] {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    ∃ c : ℝ, ∀ x i, abv v (b.repr x i) ≤ exp c * g x :=
  hg.bound_finite b.coord
theorem Good.lower_basis [Laws P] [Finite ι] {g : P → V → ℝ} (hg : Good g) (b : Basis ι K V) :
    ∃ E, Light E ∧ ∀ v x i, abv v (b.repr x i) ≤ exp (E v) * g v x :=
  hg.lower_finite b.coord
theorem IsSeminorm.compare_basis [Finite ι]
    {g h : V → ℝ} (hg : IsSeminorm v g) (hh : IsSeminorm v h)
    (b : Basis ι K V) {c d : ℝ} (hc : ∀ i, g (b i) ≤ exp c)
    (hd : ∀ x i, abv v (b.repr x i) ≤ exp d * h x) (x) :
    g x ≤ exp (arch v (log (finrank K V)) + c + d) * h x := by
  refine (hg.le_repr b hc x).trans ?_
  rw [exp_add _ d, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sup_le (mul_nonneg (exp_pos _).le (hh.nonneg _)) (hd x)) (exp_pos _).le
theorem IsGauge.bound_map [FiniteDimensional K V]
    {g : V → ℝ} {h : W → ℝ} (hg : IsGauge v g) (hh : IsSeminorm v h) (f : V →ₗ[K] W) :
    ∃ c : ℝ, ∀ x, h (f x) ≤ exp c * g x := by
  let b := Module.finBasis K V
  obtain ⟨c, hc⟩ := exists_exp_upper (fun i => h (f (b i)))
  obtain ⟨d, hd⟩ := hg.lower_basis b
  exact ⟨_, (hh.comp f).compare_basis hg.toIsSeminorm b hc hd⟩
theorem Good.bound_map [Laws P] [FiniteDimensional K V]
    {g : P → V → ℝ} {h : P → W → ℝ} (hg : Good g) (hh : Good h) (f : V →ₗ[K] W) :
    ∃ E, Light E ∧ ∀ v x, h v (f x) ≤ exp (E v) * g v x := by
  let b := Module.finBasis K V
  obtain ⟨E, hE, he⟩ := hh.upper_finite (fun i => f (b i))
  obtain ⟨F, hF, hf⟩ := hg.lower_basis b
  exact ⟨_, ((light_arch _).add hE).add hF,
    fun v => ((hh.seminorm v).comp f).compare_basis (hg.seminorm v) b (he v) (hf v)⟩
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.Det ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι κ : Type*} {v : P}
public def evalMatrix {L : Type*} [AddCommMonoid L] [Module K L]
    (f : ι → V →ₗ[K] L) (x : κ → V) : Matrix ι κ L :=
  Matrix.of fun i j => f i (x j)
@[simp]
theorem evalMatrix_apply {L : Type*} [AddCommMonoid L] [Module K L]
    (f : ι → V →ₗ[K] L) (x : κ → V) (i j) :
    evalMatrix f x i j = f i (x j) := rfl
theorem evalMatrix_coord (b : Basis ι K V) (x : κ → V) :
    evalMatrix b.coord x = b.toMatrix x := rfl
variable [Fintype ι] [DecidableEq ι]
omit [Fintype ι] in
theorem evalMatrix_coord_self (b : Basis ι K V) :
    evalMatrix b.coord b = 1 := by simp [evalMatrix_coord]
section
variable {L : Type*} [Field L] [Algebra K L]
omit [DecidableEq ι] in
theorem evalMatrix_mul (b : Basis ι K V) (f : ι → V →ₗ[K] L) (x : κ → V) :
    evalMatrix f b * (b.toMatrix x).map (algebraMap K L) = evalMatrix f x := by
  ext i j
  simp only [Matrix.mul_apply, evalMatrix_apply, Matrix.map_apply, Basis.toMatrix_apply]
  simp_rw [mul_comm (f i _), ← Algebra.smul_def, ← map_smul, ← map_sum, Basis.sum_repr]
theorem det_evalMatrix_mul (b : Basis ι K V) (f : ι → V →ₗ[K] L) (x : ι → V) :
    (evalMatrix f b).det * algebraMap K L (b.det x) = (evalMatrix f x).det := by
  rw [← evalMatrix_mul b f x, Matrix.det_mul, Basis.det_apply, RingHom.map_det]
  rfl
private theorem log_factorial_le (n : ℕ) : log n.factorial ≤ n * log n := by
  rw [log_le_iff_le_exp (by exact_mod_cast n.factorial_pos), exp_nat_mul]
  exact le_trans (by exact_mod_cast n.factorial_le_pow : (n.factorial : ℝ) ≤ (n : ℝ) ^ n)
    (pow_le_pow_left₀ (by positivity) (le_exp_log _) _)
variable {α : AbsoluteValue L ℝ}
theorem abv_algebraMap (hα : IsSeminorm v α) (x : K) : α (algebraMap K L x) = abv v x := by
  simpa [Algebra.smul_def] using hα.smul x 1
theorem abv_det_le (hα : IsSeminorm v α) (M : Matrix ι ι L) (r c : ι → ℝ)
    (h : ∀ i j, α (M i j) ≤ exp (r i + c j)) :
    α M.det ≤ exp ((∑ i, r i) + (∑ j, c j) +
      Fintype.card ι * arch v (log (Fintype.card ι))) := by
  rw [Matrix.det_apply]
  refine (hα.sum_bound' (C := exp ((∑ i, r i) + (∑ j, c j)))
    (exp_pos _).le (fun σ => ?_)).trans ?_
  · rw [α.map_units_int_smul, map_prod]
    refine (Finset.prod_le_prod (fun _ _ => α.nonneg _) (fun i _ => h (σ i) i)).trans ?_
    rw [← exp_sum, Finset.sum_add_distrib, Equiv.sum_comp σ]
  · rw [← exp_add, exp_le_exp, Fintype.card_perm, add_comm, ← arch_const_mul]
    exact add_le_add le_rfl (arch_mono _ (log_factorial_le _))
end
theorem le_logDet {g : V → ℝ} {b : Basis ι K V} {c : ℝ}
    (h : ∀ a, c ≤ frameCost v g b a) : c ≤ logDet v g b :=
  have : Nonempty (Basis ι K V) := ⟨b⟩
  le_ciInf h
theorem exists_frame (v : P) (g : V → ℝ) (b : Basis ι K V) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, frameCost v g b a ≤ logDet v g b + ε := by
  by_contra! h
  exact (le_logDet fun a => (h a).le).not_gt (lt_add_of_pos_right _ hε)
theorem det_pos (v : P) (b a : Basis ι K V) : 0 < abv v (b.det a) :=
  (abv v).pos (b.isUnit_det a).ne_zero
section
variable {L : Type*} [Field L] [Algebra K L] {α : AbsoluteValue L ℝ} {g : V → ℝ}
theorem tests_le_frameCost (hα : IsSeminorm v α)
    (f : ι → V →ₗ[K] L) (w : ι → ℝ)
    (hf : ∀ x i, α (f i x) ≤ exp (-w i) * g x)
    (b : Basis ι K V) (hd : (evalMatrix f b).det ≠ 0) (a : Basis ι K V) :
    log (α (evalMatrix f b).det) + (∑ i, w i) -
      finrank K V * arch v (log (finrank K V)) ≤ frameCost v g b a := by
  have h (i j) : α (evalMatrix f a i j) ≤ exp (-w i + log (g (a j))) := by
    rw [exp_add]
    exact (hf _ i).trans (mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)
  have H := abv_det_le hα (evalMatrix f a) (fun i => -w i) (fun j => log (g (a j))) h
  have hp := α.pos hd
  have hp' := det_pos v b a
  rw [Finset.sum_neg_distrib, ← Module.finrank_eq_card_basis b,
    ← det_evalMatrix_mul b f a, map_mul, abv_algebraMap hα,
    ← log_le_iff_le_exp (mul_pos hp hp'), log_mul hp.ne' hp'.ne'] at H
  unfold frameCost
  linear_combination H
theorem tests_le_logDet (hα : IsSeminorm v α)
    (f : ι → V →ₗ[K] L) (w : ι → ℝ)
    (hf : ∀ x i, α (f i x) ≤ exp (-w i) * g x)
    (b : Basis ι K V) (hd : (evalMatrix f b).det ≠ 0) :
    log (α (evalMatrix f b).det) + (∑ i, w i) -
      finrank K V * arch v (log (finrank K V)) ≤ logDet v g b :=
  le_logDet (tests_le_frameCost hα f w hf b hd)
theorem det_tests_le (hα : IsSeminorm v α) (f : ι → V →ₗ[K] L)
    (hf : ∀ x i, α (f i x) ≤ g x) (b : Basis ι K V) :
    α (evalMatrix f b).det ≤
      exp (logDet v g b + finrank K V * arch v (log (finrank K V))) := by
  by_cases hd : (evalMatrix f b).det = 0
  · rw [hd, map_zero]; exact (exp_pos _).le
  rw [← log_le_iff_le_exp (α.pos hd), ← sub_le_iff_le_add]
  simpa using tests_le_logDet (g := g) hα f (fun _ => 0) (by simpa) b hd
end
section
variable {g : V → ℝ}
theorem le_frameCost_of_repr (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp (-w i) * g x) (a) :
    (∑ i, w i) - finrank K V * arch v (log (finrank K V)) ≤ frameCost v g b a := by
  simpa [evalMatrix_coord_self] using tests_le_frameCost
    (g := g) (isSeminorm_abv v) b.coord w h b (by simp [evalMatrix_coord_self]) a
theorem le_logDet_of_repr (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp (-w i) * g x) :
    (∑ i, w i) - finrank K V * arch v (log (finrank K V)) ≤ logDet v g b :=
  le_logDet (le_frameCost_of_repr b w h)
theorem le_logDet_of_repr_const (b : Basis ι K V) (c : ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp c * g x) :
    - (finrank K V * (c + arch v (log (finrank K V)))) ≤ logDet v g b := by
  have H := le_logDet_of_repr (v := v) (g := g) b (fun _ => -c) (by simpa)
  rw [Finset.sum_const, Finset.card_univ, ← Module.finrank_eq_card_basis b, nsmul_eq_mul] at H
  linear_combination H
@[simp]
theorem frameCost_self (v : P) (g : V → ℝ) (b : Basis ι K V) :
    frameCost v g b b = ∑ i, log (g (b i)) := by simp [frameCost, Basis.det_self]
namespace IsGauge
variable (hg : IsGauge v g)
include hg
theorem bddBelow (b : Basis ι K V) : BddBelow (Set.range (frameCost v g b)) := by
  obtain ⟨c, hc⟩ := hg.lower_basis b
  have h := le_frameCost_of_repr (v := v) (g := g) b (fun _ => -c) (by simpa)
  exact ⟨_, Set.forall_mem_range.mpr h⟩
theorem logDet_le_frameCost (b a : Basis ι K V) :
    logDet v g b ≤ frameCost v g b a :=
  ciInf_le (hg.bddBelow b) a
theorem logDet_le_sum (b : Basis ι K V) : logDet v g b ≤ ∑ i, log (g (b i)) := by
  rw [← frameCost_self v]
  exact hg.logDet_le_frameCost ..
theorem logDet_le_of_basis (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ i, g (b i) ≤ exp (w i)) : logDet v g b ≤ ∑ i, w i :=
  (hg.logDet_le_sum b).trans <| Finset.sum_le_sum
    fun i _ => (log_le_iff_le_exp (hg.pos (b.ne_zero i))).mpr (h _)
theorem logDet_le_zero (b : Basis ι K V) (h : ∀ i, g (b i) ≤ 1) : logDet v g b ≤ 0 := by
  simpa using hg.logDet_le_of_basis b (fun _ => 0) (by simpa)
end IsGauge
end
section
variable (v : P) (g : V → ℝ) (h : W → ℝ)
theorem frameCost_change (b b' a : Basis ι K V) :
    frameCost v g b' a = frameCost v g b a + log (abv v (b.det b')) := by
  unfold frameCost
  rw [← Basis.det_mul_det b b' a, map_mul,
    log_mul (det_pos ..).ne' (det_pos ..).ne']
  ring
theorem frameCost_map (f : V ≃ₗ[K] W) (b a : Basis ι K V) :
    frameCost v h (b.map f) (a.map f) = frameCost v (fun x => h (f x)) b a := by
  unfold frameCost
  rw [Basis.det_map, show f.symm ∘ (a.map f) = ⇑a from funext (by simp)]
  simp
theorem logDet_map (f : V ≃ₗ[K] W) (b : Basis ι K V) :
    logDet v h (b.map f) = logDet v (fun x => h (f x)) b := by
  have hs : Function.Surjective (fun a : Basis ι K V => a.map f) :=
    fun a => ⟨a.map f.symm, by ext; simp⟩
  unfold logDet
  rw [← hs.iInf_comp]
  exact iInf_congr (frameCost_map v h f b)
variable [Fintype κ] [DecidableEq κ]
theorem frameCost_reindex (e : ι ≃ κ) (b a : Basis ι K V) :
    frameCost v g (b.reindex e) (a.reindex e) = frameCost v g b a := by
  unfold frameCost
  rw [Basis.det_reindex, show a.reindex e ∘ e = ⇑a from funext (by simp)]
  rw [← Equiv.sum_comp e]
  simp
theorem logDet_reindex (e : ι ≃ κ) (b : Basis ι K V) :
    logDet v g (b.reindex e) = logDet v g b := by
  have hs : Function.Surjective (fun a : Basis ι K V => a.reindex e) :=
    fun a => ⟨a.reindex e.symm, by ext; simp⟩
  unfold logDet
  rw [← hs.iInf_comp]
  exact iInf_congr (frameCost_reindex v g e b)
end
theorem IsGauge.logDet_change {g : V → ℝ} (hg : IsGauge v g) (b b' : Basis ι K V) :
    logDet v g b' = logDet v g b + log (abv v (b.det b')) := by
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    exact le_logDet (fun a => sub_le_iff_le_add.mpr
      ((hg.logDet_le_frameCost b' a).trans_eq (frameCost_change v g b b' a)))
  exact le_logDet (fun a => (add_le_add_left (hg.logDet_le_frameCost b a) _).trans_eq
    (frameCost_change v g b b' a).symm)
section
variable {g h : V → ℝ}
lemma log_le_of_le_exp_mul {x y c : ℝ} (hx : 0 < x) (h : x ≤ exp c * y) :
    log x ≤ log y + c := by
  rw [log_le_iff_le_exp hx, add_comm, exp_add]
  exact h.trans (mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)
namespace IsGauge
variable (hg : IsGauge v g)
include hg
theorem logDet_le_add (c : ℝ) (hle : ∀ x, g x ≤ exp c * h x) (b : Basis ι K V) :
    logDet v g b ≤ logDet v h b + finrank K V * c := by
  rw [← sub_le_iff_le_add]
  refine le_logDet fun a => sub_le_iff_le_add.mpr ((hg.logDet_le_frameCost b a).trans ?_)
  have hf := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    log_le_of_le_exp_mul (hg.pos (a.ne_zero i)) (hle _))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hf
  unfold frameCost
  rw [Module.finrank_eq_card_basis a]
  linear_combination hf
theorem logDet_mono (hle : ∀ x, g x ≤ h x) (b : Basis ι K V) :
    logDet v g b ≤ logDet v h b := by
  simpa using hg.logDet_le_add (h := h) 0 (by simpa) b
theorem logDet_scale (c : ℝ) (b : Basis ι K V) :
    logDet v (fun x => exp c * g x) b = logDet v g b + finrank K V * c := by
  apply le_antisymm
  · exact (hg.scale (exp_pos _)).logDet_le_add c (fun _ => le_rfl) b
  · rw [← le_sub_iff_add_le, sub_eq_add_neg, ← mul_neg]
    exact hg.logDet_le_add _ (fun _ => by rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]) b
end IsGauge
end
namespace Good
variable [Laws P] {g h : P → V → ℝ} (hg : Good g)
include hg
theorem light_logDet (b : Basis ι K V) : Light fun v => logDet v (g v) b := by
  obtain ⟨E, hE, he⟩ := hg.lower_basis b
  refine light_squeeze ((hE.add (light_arch _)).const_mul _).neg
    (light_sum (s := Finset.univ) (fun i _ => hg.light_log (b i)))
    (fun v => le_logDet_of_repr_const b (E v) (he v)) ?_
  exact fun v => (hg.isGauge v).logDet_le_sum b
theorem cost_eq (b : Basis ι K V) : cost g = mean (fun v => logDet v (g v) b) := by
  have : FiniteDimensional K V := b.equivFun.symm.finiteDimensional
  rw [cost, dif_pos this]
  let a := Module.finBasis K V
  let b' := b.reindex (b.indexEquiv a)
  have e v : logDet v (g v) b = logDet v (g v) a + log (abv v (a.det b')) :=
    (logDet_reindex ..).symm.trans ((hg.isGauge v).logDet_change a b')
  simp_rw [e]
  rw [mean_add (hg.light_logDet a) (Laws.light_log _), product_formula, add_zero]
theorem hasMean_logDet (b : Basis ι K V) :
    HasMean (fun v => logDet v (g v) b) (cost g) :=
  ⟨hg.light_logDet b, (hg.cost_eq b).symm⟩
omit [DecidableEq ι] in
theorem cost_le_sum_height (b : Basis ι K V) : cost g ≤ ∑ i, height g (b i) :=
  (hg.hasMean_logDet b).le (hasMean_sum (fun i _ => hg.hasMean_height (b i)))
    (fun v => (hg.isGauge v).logDet_le_sum b)
variable [FiniteDimensional K V]
theorem cost_le_add (hh : Good h) {E : P → ℝ} (hE : Light E)
    (hle : ∀ v x, g v x ≤ exp (E v) * h v x) : cost g ≤ cost h + finrank K V * mean E :=
  (hg.hasMean_logDet (Module.finBasis K V)).le
    ((hh.hasMean_logDet (Module.finBasis K V)).add (hE.hasMean.const_mul _))
    (fun v => (hg.isGauge v).logDet_le_add _ (hle v) _)
theorem cost_mono (hh : Good h) (hle : ∀ v x, g v x ≤ h v x) : cost g ≤ cost h :=
  (hg.hasMean_logDet (Module.finBasis K V)).le
    (hh.hasMean_logDet (Module.finBasis K V)) (fun v => (hg.isGauge v).logDet_mono (hle v) _)
theorem cost_scale {E : P → ℝ} (hE : Light E) :
    cost (fun v x => exp (E v) * g v x) = cost g + finrank K V * mean E := by
  let b := Module.finBasis K V
  rw [(hg.scale hE).cost_eq b]
  simp_rw [fun v => (hg.isGauge v).logDet_scale (E v) b]
  exact ((hg.hasMean_logDet b).add (hE.hasMean.const_mul _)).eq
theorem cost_equiv (f : W ≃ₗ[K] V) :
    cost (fun v x => g v (f x)) = cost g := by
  have := f.symm.finiteDimensional
  let b := Module.finBasis K W
  have h : Good (fun v x => g v (f x)) := hg.comp (f := f.toLinearMap) f.injective
  rw [h.cost_eq b, hg.cost_eq (b.map f)]
  simp_rw [logDet_map]
theorem cost_le_of_equiv {h : P → W → ℝ} (hh : Good h) (f : W ≃ₗ[K] V)
    {E : P → ℝ} (hE : Light E)
    (hle : ∀ v x, g v (f x) ≤ exp (E v) * h v x) :
    cost g ≤ cost h + finrank K V * mean E := by
  rw [← hg.cost_equiv f, ← f.finrank_eq]
  have := f.symm.finiteDimensional
  exact (hg.comp (f := f.toLinearMap) f.injective).cost_le_add hh hE hle
theorem cost_eq_of_equiv {h : P → W → ℝ} (f : W ≃ₗ[K] V)
    (heq : ∀ v x, g v (f x) = h v x) : cost g = cost h := by
  rw [← hg.cost_equiv f, show (fun v x => g v (f x)) = h from funext fun v => funext (heq v)]
end Good
theorem logDet_subsingleton [Subsingleton V] (v : P) (g : V → ℝ) (b : Basis ι K V) :
    logDet v g b = 0 := by
  have : IsEmpty ι := ⟨fun i => b.ne_zero i (Subsingleton.elim ..)⟩
  have : Nonempty (Basis ι K V) := ⟨b⟩
  simp [logDet, frameCost]
theorem cost_subsingleton [Laws P] [Subsingleton V] (g : P → V → ℝ) : cost g = 0 := by
  simp [cost, logDet_subsingleton, mean_zero]
theorem IsGauge.logDet_line [Unique ι] {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    logDet v g b = log (g (b default)) := by
  have : Nonempty (Basis ι K V) := ⟨b⟩
  refine (iInf_congr (fun a => ?_)).trans ciInf_const
  have he := b.sum_repr (a default)
  have he' : (b.det a) • b default = a default := by
    rw [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
    rwa [Fintype.sum_unique] at he
  unfold frameCost
  rw [Fintype.sum_unique, ← he', hg.smul, log_mul (det_pos ..).ne' (hg.pos (b.ne_zero _)).ne']
  ring
theorem Good.cost_line [Laws P] {g : P → V → ℝ} (hg : Good g) (hr : finrank K V = 1)
    {x : V} (hx : x ≠ 0) : cost g = height g x := by
  have : FiniteDimensional K V := .of_finrank_pos (by rw [hr]; decide)
  let b := Module.finBasisOfFinrankEq K V hr
  have h := b.sum_repr x
  rw [Fintype.sum_unique] at h
  have hne : b.repr x default ≠ 0 := by
    intro hn
    rw [hn, zero_smul] at h
    exact hx h.symm
  conv_rhs => rw [← h]
  rw [hg.height_smul hne, hg.cost_eq b]
  simp_rw [fun v => (hg.isGauge v).logDet_line b]
  rfl
theorem cost_abv [Laws P] : cost (fun v : P => abv v) = 0 :=
  (good_abv.cost_line (by simp) (one_ne_zero (α := K))).trans (product_formula 1)
theorem logDet_sup_le_zero (v : P) :
    logDet v (sup v) (Pi.basisFun K ι) ≤ 0 :=
  (isGauge_sup v).logDet_le_zero _ (fun _ => by simp)
theorem le_logDet_sup (v : P) :
    - (Fintype.card ι * arch v (log (Fintype.card ι))) ≤
      logDet v (sup v) (Pi.basisFun K ι) := by
  have h (x : ι → K) (i) :
      abv v ((Pi.basisFun K ι).repr x i) ≤ exp 0 * sup v x := by
    rw [Pi.basisFun_repr, exp_zero, one_mul]
    exact le_sup ..
  simpa only [Module.finrank_pi, zero_add] using le_logDet_of_repr_const _ 0 h
omit [Fintype ι] [DecidableEq ι] in
theorem cost_sup_le_zero [Finite ι] [Laws P] :
    cost (sup (P := P) (ι := ι)) ≤ 0 := by
  cases nonempty_fintype ι
  exact (good_sup.hasMean_logDet _).le hasMean_zero logDet_sup_le_zero
omit [DecidableEq ι] in
theorem le_cost_sup [Laws P] :
    - (Fintype.card ι * log (Fintype.card ι)) ≤ cost (sup (P := P) (ι := ι)) :=
  ((hasMean_arch _).const_mul _).neg.le (good_sup.hasMean_logDet _) le_logDet_sup
open Function (update)
theorem det_update (a : Basis ι K V) (i) (x) :
    a.det (update (⇑a) i x) = a.repr x i := by
  rw [Basis.det_apply, Basis.toMatrix_update, ← Matrix.cramer_apply]
  simp [Matrix.cramer_one]
theorem exists_basis_det (b : Basis ι K V) {x : ι → V} (h : b.det x ≠ 0) :
    ∃ a : Basis ι K V, ⇑a = x :=
  let h' := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr h)
  ⟨_, Basis.coe_mk h'.1 h'.2.ge⟩
theorem frameCost_perm (v : P) (g : V → ℝ) (b a : Basis ι K V) (e : ι ≃ ι) :
    frameCost v g b (a.reindex e) = frameCost v g b a := by
  unfold frameCost
  rw [Basis.coe_reindex, AlternatingMap.map_perm _ _ e.symm,
    AbsoluteValue.map_units_int_smul]
  exact congrArg (· - _) (e.symm.sum_comp (fun i => log (g (a i))))
theorem frame_update (v : P) (g : V → ℝ) (b a : Basis ι K V)
    {i} {x} (h : a.repr x i ≠ 0) :
    ∃ a' : Basis ι K V, ⇑a' = update (⇑a) i x ∧
      frameCost v g b a' = frameCost v g b a +
        (log (g x) - (log (abv v (a.repr x i)) + log (g (a i)))) := by
  obtain ⟨a', he⟩ := exists_basis_det (x := update (⇑a) i x) a (by rwa [det_update])
  refine ⟨a', he, ?_⟩
  rw [frameCost_change v g a b a', frameCost_change v g a b a,
    frameCost_self, frameCost, he, det_update]
  have e :
      (∑ j, log (g (update (⇑a) i x j))) - (∑ j, log (g (a j))) =
        log (g x) - log (g (a i)) := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single i, Function.update_self]
    intro j hj
    rw [Function.update_of_ne hj, sub_self]
  linear_combination e
public def Auerbach (v : P) (g : V → ℝ) (a : Basis ι K V) (ε : ℝ) : Prop :=
  ∀ x i, abv v (a.repr x i) * g (a i) ≤ exp ε * g x
namespace IsGauge
variable {g : V → ℝ} (hg : IsGauge v g)
include hg
theorem auerbach {b a : Basis ι K V} {ε : ℝ}
    (h : frameCost v g b a ≤ logDet v g b + ε) :
    Auerbach v g a ε := by
  intro x i
  by_cases hx : x = 0
  · simp [hx, hg.map_zero]
  by_cases hd : a.repr x i = 0
  · rw [hd, map_zero, zero_mul]
    exact mul_nonneg (exp_pos _).le (hg.nonneg _)
  obtain ⟨a', -, e⟩ := frame_update v g b a hd
  have h' := hg.logDet_le_frameCost b a'
  suffices log (abv v (a.repr x i)) + log (g (a i)) ≤ ε + log (g x) by
    rwa [← exp_le_exp, exp_add, exp_add, exp_log ((abv v).pos hd),
      exp_log (hg.pos (a.ne_zero _)), exp_log (hg.pos hx)] at this
  rw [e] at h'
  linear_combination h + h'
theorem exists_auerbach [FiniteDimensional K V] {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Basis (Fin (finrank K V)) K V, Auerbach v g a ε := by
  obtain ⟨a, ha⟩ := exists_frame v g (Module.finBasis K V) hε
  exact ⟨a, hg.auerbach ha⟩
theorem exists_exchange (b a : Basis ι K V) {x : V} (hx : x ≠ 0) :
    ∃ i, a.repr x i ≠ 0 ∧ ∃ a' : Basis ι K V,
      ⇑a' = update (⇑a) i x ∧
      frameCost v g b a' ≤ frameCost v g b a + arch v (log (finrank K V)) := by
  have : Nonempty ι := by
    by_contra! h
    exact hx (by simpa using (a.sum_repr x).symm)
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => abv v (a.repr x i) * g (a i))
  have h := hg.le_of_basis a (mul_nonneg ((abv v).nonneg _) (hg.nonneg _)) hi
  have hd : a.repr x i ≠ 0 := by
    intro he
    rw [he, map_zero, zero_mul, mul_zero] at h
    exact (hg.pos hx).not_ge h
  obtain ⟨a', he, e⟩ := frame_update v g b a hd
  refine ⟨i, hd, a', he, ?_⟩
  have hl := log_le_of_le_exp_mul (hg.pos hx) h
  rw [log_mul ((abv v).pos hd).ne' (hg.pos (a.ne_zero _)).ne'] at hl
  rw [e]
  linear_combination hl
end IsGauge
omit [Fintype ι] [DecidableEq ι] in
theorem Auerbach.repr_le {g : V → ℝ} {a : Basis ι K V} {ε : ℝ}
    (h : Auerbach v g a ε) (hg : IsGauge v g) (x i) :
    abv v (a.repr x i) ≤ exp (ε - log (g (a i))) * g x := by
  rw [exp_sub, exp_log (hg.pos (a.ne_zero _)), div_mul_eq_mul_div,
    le_div_iff₀ (hg.pos (a.ne_zero _))]
  exact h x i
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.Operations ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {v : P}
open Function (Surjective)
section
variable {p : V →ₗ[K] W} {g : V → ℝ}
theorem le_quotient (hp : Surjective p) {y : W} {c : ℝ}
    (h : ∀ x, p x = y → c ≤ g x) : c ≤ quotient g p y :=
  le_csInf (Set.Nonempty.image _ (hp y)) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
theorem le_mul_quotient (hp : Surjective p) {y : W} {c t : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, p x = y → t ≤ c * g x) : t ≤ c * quotient g p y := by
  rcases hc.eq_or_lt with rfl | hc
  · obtain ⟨x, hx⟩ := hp y
    simpa using h x hx
  rw [← div_le_iff₀' hc]
  exact le_quotient hp (fun x hx => (div_le_iff₀' hc).mpr (h x hx))
theorem exists_lift_lt (hp : Surjective p) {y : W} {c : ℝ}
    (h : quotient g p y < c) : ∃ x, p x = y ∧ g x < c := by
  by_contra! hn
  exact h.not_ge (le_quotient hp hn)
namespace IsSeminorm
variable (hg : IsSeminorm v g)
include hg
theorem quotient_le (p : V →ₗ[K] W) (x) : quotient g p (p x) ≤ g x :=
  csInf_le ⟨0, by rintro _ ⟨z, -, rfl⟩; exact hg.nonneg _⟩ ⟨x, rfl, rfl⟩
theorem quotient (hp : Surjective p) : IsSeminorm v (quotient g p) := by
  let q := Gauge.quotient g p
  have h0 (y) : 0 ≤ q y := le_quotient hp (fun _ _ => hg.nonneg _)
  show IsSeminorm v q
  refine ⟨h0, fun y z => ?_, fun a y => ?_, fun hv y z => ?_⟩
  · rw [← sub_le_iff_le_add]
    refine le_quotient hp ?_
    rintro x rfl
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine le_quotient hp ?_
    rintro w rfl
    rw [sub_le_iff_le_add', ← map_add]
    exact (hg.quotient_le p _).trans (hg.add_le ..)
  · have H (a : K) (y : W) : q (a • y) ≤ abv v a * q y := by
      apply le_mul_quotient hp ((abv v).nonneg _)
      rintro x rfl
      rw [← map_smul, ← hg.smul]
      exact hg.quotient_le ..
    apply le_antisymm (H ..)
    by_cases ha : a = 0
    · rw [ha, _root_.map_zero, zero_mul]; exact h0 _
    have h := H a⁻¹ (a • y)
    rw [inv_smul_smul₀ ha, map_inv₀, ← div_eq_inv_mul] at h
    exact (le_div_iff₀' ((abv v).pos ha)).mp h
  · by_contra h
    obtain ⟨h₁, h₂⟩ := max_lt_iff.mp (lt_of_not_ge h)
    obtain ⟨x, rfl, hx⟩ := exists_lift_lt hp h₁
    obtain ⟨w, rfl, hw⟩ := exists_lift_lt hp h₂
    exact (lt_irrefl _) (((hg.quotient_le p (x + w)).trans (hg.nonarch hv _ _)).trans_lt
      (by rw [map_add]; exact max_lt hx hw))
end IsSeminorm
theorem IsGauge.quotient (hg : IsGauge v g) (hp : Surjective p) :
    IsGauge v (quotient g p) := by
  refine ⟨hg.toIsSeminorm.quotient hp, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hg.bound_exp (f.comp p)
  refine ⟨exp c, fun y => le_mul_quotient hp (exp_pos _).le ?_⟩
  rintro x rfl
  exact hc x
theorem IsGauge.exists_lift (hg : IsGauge v g) (hp : Surjective p)
    (y) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, p x = y ∧ g x ≤ exp ε * Gauge.quotient g p y := by
  by_cases hy : y = 0
  · exact ⟨0, by rw [map_zero, hy], by rw [hy, hg.map_zero, (hg.quotient hp).map_zero, mul_zero]⟩
  obtain ⟨x, hpx, hx⟩ := exists_lift_lt hp
    (lt_mul_of_one_lt_left ((hg.quotient hp).pos hy) (one_lt_exp_iff.mpr hε))
  exact ⟨x, hpx, hx.le⟩
theorem Good.quotient {g : P → V → ℝ} (hg : Good g) (hp : Surjective p) :
    Good (fun v => quotient (g v) p) := by
  refine ⟨fun v => (hg.seminorm v).quotient hp, fun y => ?_, fun f => ?_⟩
  · obtain ⟨x, rfl⟩ := hp y
    obtain ⟨E, hE, h⟩ := hg.upper x
    exact ⟨E, hE, fun v => ((hg.seminorm v).quotient_le p _).trans (h v)⟩
  · obtain ⟨E, hE, h⟩ := hg.lower (f.comp p)
    refine ⟨E, hE, fun v y => le_mul_quotient hp (exp_pos _).le ?_⟩
    rintro x rfl
    exact h v x
end
namespace IsGauge
variable {g : V → ℝ} (hg : IsGauge v g)
include hg
private theorem ratio_le {f : V →ₗ[K] K} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, abv v (f x) ≤ C * g x) (x) : abv v (f x) / g x ≤ C := by
  by_cases hx : x = 0
  · simp [hx, hC]
  exact (div_le_iff₀ (hg.pos hx)).mpr (h x)
private theorem ratio_bdd (f : V →ₗ[K] K) :
    BddAbove (Set.range fun x => abv v (f x) / g x) := by
  obtain ⟨c, hc⟩ := hg.bound_exp f
  exact ⟨exp c, by rintro _ ⟨x, rfl⟩; exact hg.ratio_le (exp_pos _).le hc x⟩
theorem dual_le {f : V →ₗ[K] K} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, abv v (f x) ≤ C * g x) : dual v g f ≤ C :=
  ciSup_le (hg.ratio_le hC h)
theorem apply_le_dual (f : V →ₗ[K] K) (x) :
    abv v (f x) ≤ dual v g f * g x := by
  by_cases hx : x = 0
  · simp [hx, hg.map_zero]
  exact (div_le_iff₀ (hg.pos hx)).mp (le_ciSup (hg.ratio_bdd f) x)
theorem dual_seminorm : IsSeminorm v (dual v g) := by
  refine isSeminorm_iSup (fun x => ?_) hg.ratio_bdd
  simp_rw [div_eq_inv_mul]
  exact ((isSeminorm_abv v).comp (Module.Dual.eval K V x)).scale
    (inv_nonneg.mpr (hg.nonneg _))
theorem dual_nonneg (f) : 0 ≤ dual v g f := hg.dual_seminorm.nonneg f
theorem dual [FiniteDimensional K V] : IsGauge v (dual v g) := by
  refine ⟨hg.dual_seminorm, fun f => ?_⟩
  obtain ⟨x, rfl⟩ := (Module.evalEquiv K V).surjective f
  exact ⟨g x, fun l => (hg.apply_le_dual l x).trans_eq (mul_comm ..)⟩
end IsGauge
theorem Good.dual [FiniteDimensional K V] {g : P → V → ℝ} (hg : Good g) :
    Good (fun v => dual v (g v)) := by
  refine ⟨fun v => (hg.isGauge v).dual_seminorm, fun l => ?_, fun f => ?_⟩
  · obtain ⟨E, hE, h⟩ := hg.lower l
    exact ⟨E, hE, fun v => (hg.isGauge v).dual_le (exp_pos _).le (h v)⟩
  · obtain ⟨x, rfl⟩ := (Module.evalEquiv K V).surjective f
    obtain ⟨E, hE, h⟩ := hg.upper x
    refine ⟨E, hE, fun v l => ((hg.isGauge v).apply_le_dual l x).trans ?_⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h v) ((hg.isGauge v).dual_nonneg _)
section
variable {g : V → ℝ} {h : W → ℝ}
private abbrev Candidates (v : P) (g : V → ℝ) (h : W → ℝ) :=
  {r : V ⊗[K] W → ℝ // IsSeminorm v r ∧ ∀ x y, r (x ⊗ₜ y) ≤ g x * h y}
private lemma tensor_eq : tensor v g h = fun z => ⨆ r : Candidates v g h, r.val z := by
  funext z
  unfold tensor iSup
  congr 1
  ext a
  constructor
  · rintro ⟨r, h₁, h₂, ha⟩; exact ⟨⟨r,h₁,h₂⟩, ha⟩
  · rintro ⟨⟨r,h₁,h₂⟩, ha⟩; exact ⟨r,h₁,h₂,ha⟩
private lemma tensor_bdd (z : V ⊗[K] W) :
    BddAbove (Set.range (fun r : Candidates v g h => r.val z)) := by
  induction z with
  | zero => exact ⟨0, by rintro _ ⟨r, rfl⟩; exact r.2.1.map_zero.le⟩
  | tmul x y => exact ⟨g x * h y, by rintro _ ⟨r, rfl⟩; exact r.2.2 ..⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact (r.2.1.add_le ..).trans (add_le_add (ha ⟨r,rfl⟩) (hb ⟨r,rfl⟩))
theorem isSeminorm_tensor (v : P) (g : V → ℝ) (h : W → ℝ) : IsSeminorm v (tensor v g h) := by
  rw [tensor_eq]
  exact isSeminorm_iSup (fun r => r.2.1) tensor_bdd
theorem tensor_nonneg (v : P) (g : V → ℝ) (h : W → ℝ) (z) :
    0 ≤ tensor v g h z :=
  (isSeminorm_tensor v g h).nonneg _
namespace IsSeminorm
theorem tensor_tmul_le (hg : IsSeminorm v g) (hh : IsSeminorm v h) (x y) :
    tensor v g h (x ⊗ₜ y) ≤ g x * h y := by
  rw [tensor_eq]
  exact Real.iSup_le (fun r => r.2.2 ..) (mul_nonneg (hg.nonneg _) (hh.nonneg _))
theorem le_tensor {r : V ⊗[K] W → ℝ} (hr : IsSeminorm v r)
    (hb : ∀ x y, r (x ⊗ₜ y) ≤ g x * h y) (z) :
    r z ≤ tensor v g h z := by
  rw [tensor_eq]
  exact le_ciSup (tensor_bdd _) ⟨r,hr,hb⟩
theorem le_mul_tensor {r : V ⊗[K] W → ℝ} (hr : IsSeminorm v r)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x y, r (x ⊗ₜ y) ≤ C * (g x * h y)) (z) :
    r z ≤ C * tensor v g h z := by
  rcases hC.eq_or_lt with rfl | hC
  · simp only [zero_mul] at hb ⊢
    induction z with
    | zero => simp [hr.map_zero]
    | tmul x y => exact hb ..
    | add x y hx hy => exact (hr.add_le ..).trans (add_nonpos hx hy)
  rw [← inv_mul_le_iff₀ hC]
  exact (hr.scale (inv_pos.mpr hC).le).le_tensor
    (fun x y => (inv_mul_le_iff₀ hC).mpr (hb x y)) z
theorem map_le_mul_tensor
    {U : Type*} [AddCommGroup U] [Module K U]
    {r : U → ℝ} (hr : IsSeminorm v r) (f : V ⊗[K] W →ₗ[K] U)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x y, r (f (x ⊗ₜ y)) ≤ C * (g x * h y)) (z) :
    r (f z) ≤ C * tensor v g h z :=
  (hr.comp f).le_mul_tensor hC hf z
variable {V' W' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
theorem tensor_map_le {g' : V' → ℝ} {h' : W' → ℝ}
    (hg' : IsSeminorm v g') (hh' : IsSeminorm v h')
    {f : V →ₗ[K] V'} {l : W →ₗ[K] W'} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ∀ x, g' (f x) ≤ C * g x)
    (hl : ∀ y, h' (l y) ≤ D * h y) (z) :
    tensor v g' h' (TensorProduct.map f l z) ≤ (C * D) * tensor v g h z := by
  refine (isSeminorm_tensor ..).map_le_mul_tensor _ (mul_nonneg hC hD) (fun x y => ?_) z
  rw [TensorProduct.map_tmul, mul_mul_mul_comm C D]
  exact (hg'.tensor_tmul_le hh' ..).trans
    (mul_le_mul (hf _) (hl _) (hh'.nonneg _) ((hg'.nonneg _).trans (hf _)))
end IsSeminorm
variable {ι κ : Type*}
theorem tensor_repr_le (b : Basis ι K V) (c : Basis κ K W)
    {i : ι} {j : κ} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ x, abv v (b.repr x i) ≤ C * g x)
    (hc : ∀ y, abv v (c.repr y j) ≤ D * h y) (z) :
    abv v ((b.tensorProduct c).repr z (i,j)) ≤ (C * D) * tensor v g h z := by
  refine (isSeminorm_abv v).map_le_mul_tensor ((b.tensorProduct c).coord (i,j))
    (mul_nonneg hC hD) (fun x y => ?_) z
  rw [Basis.coord_apply, Basis.tensorProduct_repr_tmul_apply, smul_eq_mul,
    mul_comm (c.repr y j), map_mul, mul_mul_mul_comm C D]
  exact mul_le_mul (hb _) (hc _) ((abv v).nonneg _) (((abv v).nonneg _).trans (hb _))
theorem IsGauge.tensor [FiniteDimensional K V] [FiniteDimensional K W]
    (hg : IsGauge v g) (hh : IsGauge v h) : IsGauge v (tensor v g h) := by
  let b := Module.finBasis K V
  let c := Module.finBasis K W
  obtain ⟨d, hd⟩ := hg.lower_basis b
  obtain ⟨e, he⟩ := hh.lower_basis c
  apply isGauge_of_basis (isSeminorm_tensor ..) (b.tensorProduct c) (d + e)
  rintro z ⟨i, j⟩
  rw [exp_add]
  exact tensor_repr_le b c (exp_pos _).le (exp_pos _).le
    (fun x => hd x i) (fun y => he y j) z
end
theorem Good.tensor [Laws P] [FiniteDimensional K V] [FiniteDimensional K W]
    {g : P → V → ℝ} {h : P → W → ℝ} (hg : Good g) (hh : Good h) :
    Good (fun v => tensor v (g v) (h v)) := by
  let b := Module.finBasis K V
  let c := Module.finBasis K W
  obtain ⟨D, hD, hd⟩ := hg.lower_basis b
  obtain ⟨E, hE, he⟩ := hh.lower_basis c
  obtain ⟨B, hB, hb⟩ := hg.upper_finite b
  obtain ⟨F, hF, hf⟩ := hh.upper_finite c
  apply good_of_basis (fun _ => isSeminorm_tensor ..) (b.tensorProduct c)
    (hB.add hF) (hD.add hE)
  · rintro v ⟨i, j⟩
    rw [exp_add, Basis.tensorProduct_apply]
    exact ((hg.seminorm v).tensor_tmul_le (hh.seminorm v) ..).trans
      (mul_le_mul (hb ..) (hf ..) (hh.nonneg ..) (exp_pos _).le)
  · rintro v z ⟨i, j⟩
    rw [exp_add]
    exact tensor_repr_le b c (exp_pos _).le (exp_pos _).le
      (fun x => hd v x i) (fun y => he v y j) z
public def evalLeft (f : V →ₗ[K] K) : V ⊗[K] W →ₗ[K] W :=
  (TensorProduct.lid K W).toLinearMap.comp (f.rTensor W)
public def evalRight (f : W →ₗ[K] K) : V ⊗[K] W →ₗ[K] V :=
  (TensorProduct.rid K V).toLinearMap.comp (f.lTensor V)
@[simp]
theorem evalLeft_tmul (f : V →ₗ[K] K) (x : V) (y : W) :
    evalLeft f (x ⊗ₜ y) = f x • y := by simp [evalLeft]
@[simp]
theorem evalRight_tmul (f : W →ₗ[K] K) (x : V) (y : W) :
    evalRight f (x ⊗ₜ y) = f y • x := by simp [evalRight]
theorem evalLeft_right (f : V →ₗ[K] K) (l : W →ₗ[K] K) (z : V ⊗[K] W) :
    l (evalLeft f z) = f (evalRight l z) := by
  induction z with
  | zero => simp
  | tmul => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]
theorem sum_evalLeft {ι : Type*} [Fintype ι] (b : Basis ι K V) (z : V ⊗[K] W) :
    ∑ i, (b i ⊗ₜ evalLeft (b.coord i) z) = z := by
  induction z with
  | zero => simp
  | tmul =>
    simp only [evalLeft_tmul, Basis.coord_apply, ← TensorProduct.smul_tmul,
      ← TensorProduct.sum_tmul, Basis.sum_repr]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]
theorem sum_evalRight {ι : Type*} [Fintype ι] (b : Basis ι K W) (z : V ⊗[K] W) :
    ∑ i, (evalRight (b.coord i) z ⊗ₜ b i) = z := by
  induction z with
  | zero => simp
  | tmul =>
    simp only [evalRight_tmul, Basis.coord_apply, TensorProduct.smul_tmul,
      ← TensorProduct.tmul_sum, Basis.sum_repr]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]
variable {g : V → ℝ} {h : W → ℝ}
theorem IsSeminorm.evalLeft_le (hh : IsSeminorm v h) (f : V →ₗ[K] K)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x, abv v (f x) ≤ C * g x) (z) :
    h (evalLeft f z) ≤ C * tensor v g h z := by
  refine hh.map_le_mul_tensor _ hC (fun x y => ?_) z
  rw [evalLeft_tmul, hh.smul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf x) (hh.nonneg _)
theorem IsSeminorm.evalRight_le (hg : IsSeminorm v g) (f : W →ₗ[K] K)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ y, abv v (f y) ≤ C * h y) (z) :
    g (evalRight f z) ≤ C * tensor v g h z := by
  refine hg.map_le_mul_tensor _ hC (fun x y => ?_) z
  rw [evalRight_tmul, hg.smul, mul_comm (g x), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf y) (hg.nonneg _)
theorem map_le_tensor_quotient
    (hg : IsSeminorm v g) (hh : IsSeminorm v h)
    {V' W' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
    {p : V →ₗ[K] V'} {q : W →ₗ[K] W'}
    (hp : Surjective p) (hq : Surjective q)
    {U : Type*} [AddCommGroup U] [Module K U]
    {r : U → ℝ} (hr : IsSeminorm v r) (f : V' ⊗[K] W' →ₗ[K] U)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x y, r (f (p x ⊗ₜ q y)) ≤ C * (g x * h y)) (z) :
    r (f z) ≤ C * tensor v (quotient g p) (quotient h q) z := by
  refine hr.map_le_mul_tensor _ hC (fun x' y' => ?_) z
  rw [mul_comm (quotient g p x'), ← mul_assoc]
  apply le_mul_quotient hp (mul_nonneg hC ((hh.quotient hq).nonneg _))
  rintro x rfl
  rw [mul_right_comm]
  apply le_mul_quotient hq (mul_nonneg hC (hg.nonneg _))
  rintro y rfl
  rw [mul_assoc]
  exact hf x y
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.Exact ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
open Function (Exact Injective Surjective)
variable {U : Type*} [AddCommGroup U] [Module K U] {ι κ : Type*} {v : P}
section
variable {i : U →ₗ[K] V} {p : V →ₗ[K] W}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
public def CompatibleDet (i : U →ₗ[K] V) (p : V →ₗ[K] W) (b : Basis ι K U) (c : Basis κ K W)
    (d : Basis (ι ⊕ κ) K V) : Prop :=
  ∀ (x : ι → U) (y : κ → V), d.det (Sum.elim (i ∘ x) y) = b.det x * c.det (p ∘ y)
theorem exists_compatibleDet (hi : Injective i) (hp : Surjective p) (hip : Exact i p)
    (b : Basis ι K U) (c : Basis κ K W) : ∃ d, CompatibleDet i p b c d := by
  obtain ⟨s, hs⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨e, rfl, rfl⟩ := hip.splitInjectiveEquiv hp ⟨s,hs⟩
  refine ⟨(b.prod c).map e.symm, fun x y => ?_⟩
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply,
    ← Matrix.det_fromBlocks_zero₂₁ _ (b.toMatrix (fun j => (e (y j)).1))]
  congr 1
  ext (j|j) (k|k) <;> simp [Basis.toMatrix_apply, Basis.map_repr]
lemma le_of_small_loss (C : ℝ) {x y : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + C * ε) : x ≤ y := by
  apply le_of_forall_pos_le_add
  intro t ht
  rcases le_or_gt C 0 with hc | hc
  · linear_combination h 1 one_pos + hc + ht
  simpa only [mul_div_cancel₀ _ hc.ne'] using h (t / C) (by positivity)
variable {b : Basis ι K U} {c : Basis κ K W} {d : Basis (ι ⊕ κ) K V} {g : V → ℝ}
theorem IsGauge.logDet_exact_le (hg : IsGauge v g)
    (h : CompatibleDet i p b c d) (hp : Surjective p) :
    logDet v g d ≤ logDet v (fun x => g (i x)) b + logDet v (Gauge.quotient g p) c := by
  apply le_of_small_loss (2 + Fintype.card κ)
  intro ε hε
  let q := Gauge.quotient g p
  obtain ⟨a, ha⟩ := exists_frame v (fun x => g (i x)) b hε
  obtain ⟨a', ha'⟩ := exists_frame v q c hε
  choose y hy he using fun j => hg.exists_lift hp (a' j) hε
  have hd := h a y
  rw [show p ∘ y = ⇑a' from funext hy] at hd
  obtain ⟨A, hA⟩ := exists_basis_det (x := Sum.elim (i ∘ a) y) d
    (by rw [hd]; exact mul_ne_zero (b.isUnit_det a).ne_zero (c.isUnit_det a').ne_zero)
  refine (hg.logDet_le_frameCost d A).trans ?_
  rw [frameCost, hA, hd, map_mul, log_mul (det_pos ..).ne' (det_pos ..).ne',
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  have hpos j : y j ≠ 0 := by
    have := A.ne_zero (.inr j)
    rwa [hA, Sum.elim_inr] at this
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    log_le_of_le_exp_mul (hg.pos (hpos j)) (he j))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  unfold frameCost at ha ha'
  linear_combination hs + ha + ha'
private theorem IsGauge.adapt (hg : IsGauge v g) (hi : Injective i) (b : Basis ι K U)
    (d e : Basis (ι ⊕ κ) K V) (s : Finset ι) :
    ∃ A : Basis (ι ⊕ κ) K V, (∀ j ∈ s, A (.inl j) ∈ Set.range i) ∧
      frameCost v g d A ≤ frameCost v g d e + s.card * arch v (log (finrank K V)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨e, by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨A, hA, hc⟩ := ih
    let f : U →ₗ[K] (s → K) := LinearMap.pi fun k => (A.coord (.inl k)).comp i
    have := b.equivFun.symm.finiteDimensional
    have hf : LinearMap.ker f ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      rw [Module.finrank_pi, Fintype.card_coe, Module.finrank_eq_card_basis b]
      exact Finset.card_lt_univ_of_notMem hj
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
    obtain ⟨l, hl, a, ha, hca⟩ := hg.exists_exchange d A (x := i x) ((map_ne_zero_iff i hi).mpr hx0)
    refine ⟨a.reindex (Equiv.swap (.inl j) l), ?_, ?_⟩
    · intro k hk
      rw [Basis.reindex_apply, Equiv.symm_swap, ha]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [Equiv.swap_apply_left, Function.update_self]
        exact Set.mem_range_self _
      · have hkl : Sum.inl k ≠ l := by
          rintro rfl
          exact hl (congrFun (LinearMap.mem_ker.mp hx) ⟨k, hk⟩)
        have hkj : k ≠ j := fun he => hj (he ▸ hk)
        rw [Equiv.swap_apply_of_ne_of_ne (by simpa) hkl, Function.update_of_ne hkl]
        exact hA k hk
    · rw [frameCost_perm, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
      linear_combination hc + hca
theorem IsGauge.le_logDet_exact (hg : IsGauge v g)
    (h : CompatibleDet i p b c d) (hi : Injective i) (hp : Surjective p) :
    logDet v (fun x => g (i x)) b + logDet v (Gauge.quotient g p) c
      ≤ logDet v g d + finrank K U * arch v (log (finrank K V)) := by
  rw [← sub_le_iff_le_add, Module.finrank_eq_card_basis b]
  refine le_logDet fun e => sub_le_iff_le_add.mpr ?_
  obtain ⟨A, hA, he⟩ := hg.adapt hi b d e Finset.univ
  rw [Finset.card_univ] at he
  apply le_trans _ he
  choose x hx using fun j => hA j (Finset.mem_univ j)
  let y := fun j => A (.inr j)
  have hd := h x y
  rw [show Sum.elim (i ∘ x) y = ⇑A from funext <| Sum.forall.mpr ⟨hx, fun _ => rfl⟩] at hd
  have hn := (d.isUnit_det A).ne_zero
  rw [hd, mul_ne_zero_iff] at hn
  obtain ⟨a, rfl⟩ := exists_basis_det b hn.1
  obtain ⟨a', ha⟩ := exists_basis_det c hn.2
  have hq := hg.quotient hp
  apply (add_le_add ((hg.comp hi).logDet_le_frameCost b a) (hq.logDet_le_frameCost c a')).trans
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    show log (Gauge.quotient g p (a' j)) ≤ log (g (A (.inr j))) from
      Real.log_le_log (hq.pos (a'.ne_zero j)) (by rw [ha]; exact hg.quotient_le p _))
  unfold frameCost
  rw [hd, ← ha, map_mul, log_mul (det_pos ..).ne' (det_pos ..).ne', Fintype.sum_sum_type]
  simp only [hx]
  linear_combination hs
end
namespace Good
variable [Laws P] [FiniteDimensional K V] {i : U →ₗ[K] V} {p : V →ₗ[K] W}
variable {g : P → V → ℝ} (hg : Good g)
include hg
theorem cost_exact_le (hi : Injective i) (hp : Surjective p) (hip : Exact i p) :
    cost g ≤ cost (fun v x => g v (i x)) + cost (fun v => Gauge.quotient (g v) p) := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  obtain ⟨d, hd⟩ := exists_compatibleDet hi hp hip (Module.finBasis K U) (Module.finBasis K W)
  exact (hg.hasMean_logDet d).le
    (((hg.comp hi).hasMean_logDet _).add ((hg.quotient hp).hasMean_logDet _))
    (fun v => (hg.isGauge v).logDet_exact_le hd hp)
theorem le_cost_exact (hi : Injective i) (hp : Surjective p) (hip : Exact i p) :
    cost (fun v x => g v (i x)) + cost (fun v => Gauge.quotient (g v) p)
      ≤ cost g + finrank K U * log (finrank K V) := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  obtain ⟨d, hd⟩ := exists_compatibleDet hi hp hip (Module.finBasis K U) (Module.finBasis K W)
  exact (((hg.comp hi).hasMean_logDet _).add ((hg.quotient hp).hasMean_logDet _)).le
    ((hg.hasMean_logDet d).add ((hasMean_arch _).const_mul _))
    (fun v => (hg.isGauge v).le_logDet_exact hd hi hp)
theorem cost_submodule_quotient_le (S : Submodule K V) :
    cost g ≤ cost (fun v (x : S) => g v x) + cost (fun v => Gauge.quotient (g v) S.mkQ) :=
  hg.cost_exact_le (i := S.subtype) (p := S.mkQ) S.subtype_injective S.mkQ_surjective
    (LinearMap.exact_subtype_mkQ S)
theorem le_cost_submodule_quotient (S : Submodule K V) :
    cost (fun v (x : S) => g v x) + cost (fun v => Gauge.quotient (g v) S.mkQ)
      ≤ cost g + finrank K S * log (finrank K V) :=
  hg.le_cost_exact (i := S.subtype) (p := S.mkQ) S.subtype_injective S.mkQ_surjective
    (LinearMap.exact_subtype_mkQ S)
variable {h : P → W → ℝ} {r : P → U → ℝ} {E F : P → ℝ}
theorem le_cost_exact_of_bound
    (hr : Good r) (hh : Good h) (hi : Injective i) (hp : Surjective p) (hip : Exact i p)
    (hE : Light E) (hF : Light F)
    (he : ∀ v x, r v x ≤ exp (E v) * g v (i x))
    (hf : ∀ v y, h v (p y) ≤ exp (F v) * g v y) :
    cost r + cost h ≤ cost g + finrank K U * (mean E + log (finrank K V))
      + finrank K W * mean F := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  have hf' (v) (z) : h v z ≤ exp (F v) * Gauge.quotient (g v) p z := by
    apply le_mul_quotient hp (exp_pos _).le
    rintro y rfl
    exact hf ..
  linear_combination hr.cost_le_add (hg.comp hi) hE he +
    hh.cost_le_add (hg.quotient hp) hF hf' + hg.le_cost_exact hi hp hip
theorem cost_exact_le_of_bound
    (hr : Good r) (hh : Good h) (hi : Injective i) (hp : Surjective p) (hip : Exact i p)
    (hE : Light E) (hF : Light F)
    (he : ∀ v x, g v (i x) ≤ exp (E v) * r v x)
    (hf : ∀ v z, Gauge.quotient (g v) p z ≤ exp (F v) * h v z) :
    cost g ≤ cost r + cost h + finrank K U * mean E + finrank K W * mean F := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  linear_combination (hg.comp hi).cost_le_add hr hE he +
    (hg.quotient hp).cost_le_add hh hF hf + hg.cost_exact_le hi hp hip
theorem le_cost_of_surjective
    (hh : Good h) (hp : Surjective p) (hF : Light F)
    (hf : ∀ v y, h v (p y) ≤ exp (F v) * g v y) :
    cost (fun v (x : LinearMap.ker p) => g v x) + cost h
      ≤ cost g + finrank K (LinearMap.ker p) * log (finrank K V) + finrank K W * mean F := by
  simpa only [mean_zero, zero_add] using hg.le_cost_exact_of_bound
    (hg.submodule (LinearMap.ker p)) hh (LinearMap.ker p).subtype_injective hp
    (LinearMap.exact_subtype_ker_map p) light_zero hF (by simp) hf
end Good
variable {g : P → V → ℝ} {h : P → W → ℝ} {E F : P → ℝ}
private lemma nonbot_map {p : W →ₗ[K] V} (hp : Injective p)
    {S : Submodule K W} (hS : S ≠ ⊥) : S.map p ≠ ⊥ := by
  intro he
  apply hS
  exact Submodule.map_injective_of_injective hp (he.trans (Submodule.map_bot p).symm)
namespace Detect
variable (d : Detect g E)
include d
theorem comp {p : W →ₗ[K] V} (hp : Injective p) : Detect (fun v x => g v (p x)) E := by
  intro S hS
  obtain ⟨f, ⟨_, ⟨x,hx,rfl⟩, hf⟩, hb⟩ := d _ (nonbot_map hp hS)
  exact ⟨f.comp p, ⟨x,hx,hf⟩, fun v y hy => hb v _ ⟨y,hy,rfl⟩⟩
theorem submodule (S : Submodule K V) : Detect (fun v (x : S) => g v x) E :=
  d.comp S.subtype_injective
theorem of_bound {h : P → V → ℝ}
    (hb : ∀ v x, g v x ≤ exp (F v) * h v x) : Detect h (fun v => E v + F v) := by
  intro S hS
  obtain ⟨f, hf, hb'⟩ := d S hS
  refine ⟨f,hf,fun v x hx => (hb' v x hx).trans ?_⟩
  rw [exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb ..) (exp_pos _).le
theorem neg_le_height [Laws P] (hg : Good g) (hE : Light E) {x : V} (hx : x ≠ 0) :
    - mean E ≤ height g x := by
  obtain ⟨f, ⟨y,hy,hyf⟩, hf⟩ := d _ (Submodule.span_singleton_eq_bot.not.mpr hx)
  have hne : f x ≠ 0 := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    intro h
    exact hyf (by rw [map_smul, h, smul_zero])
  exact hg.neg_le_height hne hE (fun v => hf v _ (Submodule.mem_span_singleton_self x))
end Detect
theorem detect_test [Finite ι] {f : V →ₗ[K] (ι → K)} (hf : Injective f) :
    Detect (fun v => test v f) (fun _ : P => 0) := by
  intro S hS
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  obtain ⟨i, hi⟩ : ∃ i, f x i ≠ 0 := by simpa [funext_iff] using ((map_ne_zero_iff f hf).mpr hx0)
  exact ⟨(LinearMap.proj i).comp f, ⟨x,hx,hi⟩, fun v y _ => by
    rw [exp_zero, one_mul]; exact le_test v f y i⟩
namespace Detect
variable [FiniteDimensional K V]
theorem exists_line [Nontrivial V] (d : Detect g E) :
    ∃ S : Submodule K V, finrank K S = 1 ∧
      Detect (fun v => quotient (g v) S.mkQ) E := by
  let P' (S : Submodule K V) := ∀ T : Submodule K V, ¬ T ≤ S →
    ∃ f : V →ₗ[K] K, S ≤ LinearMap.ker f ∧ ¬ T ≤ LinearMap.ker f ∧
      ∀ v, ∀ x ∈ T, abv v (f x) ≤ exp (E v) * g v x
  obtain ⟨S, ⟨hS, hP⟩, hmin⟩ := (measure (fun S : Submodule K V => finrank K S)).wf.has_min
    {S | S ≠ ⊥ ∧ P' S} ⟨⊤, top_ne_bot, fun _ h => (h le_top).elim⟩
  refine ⟨S, le_antisymm ?_ (Submodule.one_le_finrank_iff.mpr hS), ?_⟩
  · obtain ⟨f, ⟨x,hx,hxf⟩, hf⟩ := d S hS
    let R := S ⊓ LinearMap.ker f
    have hRS : R < S := lt_of_le_not_ge inf_le_left (fun he => hxf (he hx).2)
    have hbot : R = ⊥ := by
      by_contra hn
      refine hmin R ⟨hn, ?_⟩ (Submodule.finrank_lt_finrank_of_lt hRS)
      intro T hT
      by_cases ht : T ≤ S
      · exact ⟨f,inf_le_right,fun h => hT (le_inf ht h), fun _ _ hy => hf _ _ (ht hy)⟩
      · obtain ⟨f',hf',h⟩ := hP T ht
        exact ⟨f',hRS.le.trans hf',h⟩
    have hin : Injective (f.comp S.subtype) := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      have hy' : y.val ∈ R := ⟨y.prop, hy⟩
      rw [hbot, Submodule.mem_bot] at hy'
      exact Subtype.ext hy'
    simpa using LinearMap.finrank_le_finrank_of_injective hin
  · intro T hT
    have hn : ¬ T.comap S.mkQ ≤ S := by
      intro h
      apply hT
      rw [← le_bot_iff]
      intro y hy
      obtain ⟨x,rfl⟩ := S.mkQ_surjective y
      have hx : x ∈ LinearMap.ker S.mkQ := by rw [Submodule.ker_mkQ]; exact h hy
      rw [Submodule.mem_bot]; exact hx
    obtain ⟨f,hS,hf,h⟩ := hP _ hn
    refine ⟨S.liftQ f hS, ?_, ?_⟩
    · by_contra! he
      exact hf (fun x hx => he (S.mkQ x) hx)
    · intro v y hy
      apply le_mul_quotient S.mkQ_surjective (exp_pos _).le
      rintro x rfl
      exact h v x hy
open scoped QuotientGroup
private theorem bound_aux [Laws P] (d : Detect g E) (hg : Good g) (hE : Light E)
    (N : ℕ) (hN : finrank K V ≤ N) :
    -(finrank K V * (mean E + log N)) ≤ cost g := by
  induction n : finrank K V using Nat.strong_induction_on generalizing V with
  | h n' ih =>
    cases subsingleton_or_nontrivial V
    · simp [cost_subsingleton, ← n, Module.finrank_zero_of_subsingleton]
    obtain ⟨S,hS,hd⟩ := d.exists_line
    have hr := S.finrank_quotient_add_finrank
    rw [hS] at hr
    have hq := ih _ (show finrank K (V ⧸ S) < n' by omega) hd (hg.quotient S.mkQ_surjective)
      (by omega) rfl
    have := Module.nontrivial_of_finrank_pos (show 0 < finrank K S by omega)
    obtain ⟨x, hx⟩ := exists_ne (0 : S)
    have hx' := (d.submodule S).neg_le_height (hg.submodule S) hE hx
    have he := hg.le_cost_submodule_quotient S
    rw [(hg.submodule S).cost_line hS hx, hS, Nat.cast_one, one_mul] at he
    have hl := Real.log_le_log (by exact_mod_cast Module.finrank_pos (R := K) (M := V))
      (Nat.cast_le (α := ℝ) |>.mpr hN)
    rw [← n, ← hr, Nat.cast_add, Nat.cast_one]
    linear_combination hq + hx' + he + hl
theorem le_cost [Laws P] (d : Detect g E) (hg : Good g) (hE : Light E) :
    -(finrank K V * (mean E + log (finrank K V))) ≤ cost g :=
  d.bound_aux hg hE _ le_rfl
end Detect
lemma le_of_le_all_exp_mul {x y : ℝ} (hy : 0 ≤ y)
    (h : ∀ ε, 0 < ε → x ≤ exp ε * y) : x ≤ y := by
  by_contra! hx
  rcases hy.eq_or_lt with e | hy
  · have h' := h 1 one_pos
    rw [← e, mul_zero] at h'
    exact hx.not_ge (h'.trans e.le)
  have hl := le_of_forall_pos_le_add (fun ε he =>
    log_le_of_le_exp_mul (hy.trans hx) (h ε he))
  exact hl.not_gt (Real.log_lt_log hy hx)
theorem evalLeft_le_of_components [FiniteDimensional K W]
    {g : V → ℝ} {h : W → ℝ} (hg : IsSeminorm v g) (hh : IsGauge v h)
    (f : V →ₗ[K] K) {C : ℝ} (hC : 0 ≤ C)
    (z : V ⊗[K] W) (hf : ∀ l : W →ₗ[K] K,
      abv v (f (evalRight l z)) ≤ C * g (evalRight l z)) :
    h (evalLeft f z) ≤
      exp (arch v (log (finrank K W))) * (C * tensor v g h z) := by
  have h0 := mul_nonneg hC (tensor_nonneg v g h z)
  apply le_of_le_all_exp_mul (mul_nonneg (exp_pos _).le h0)
  intro ε hε
  obtain ⟨a,ha⟩ := hh.exists_auerbach hε
  rw [mul_left_comm]
  refine hh.le_of_basis a (mul_nonneg (exp_pos _).le h0) (fun i => ?_)
  rw [← Basis.coord_apply, evalLeft_right]
  have hi := hh.pos (a.ne_zero i)
  rw [← le_div_iff₀ hi, mul_left_comm, mul_div_assoc]
  apply (hf _).trans (mul_le_mul_of_nonneg_left _ hC)
  have hb := hg.evalRight_le (a.coord i) (exp_pos _).le (fun y => ha.repr_le hh y i) z
  rwa [exp_sub, exp_log hi, div_mul_eq_mul_div] at hb
theorem Detect.tensor [FiniteDimensional K W] (d : Detect g E) (d' : Detect h F)
    (hg : Good g) (hh : Good h) :
    Detect (fun v => tensor v (g v) (h v))
      (fun v => E v + F v + arch v (log (finrank K W))) := by
  intro S hS
  let T := ⨆ l : W →ₗ[K] K, S.map (evalRight l)
  have hT' (l : W →ₗ[K] K) (z) (hz : z ∈ S) : evalRight l z ∈ T :=
    (le_iSup (fun l => S.map (evalRight l)) l) ⟨z,hz,rfl⟩
  have hT : T ≠ ⊥ := by
    obtain ⟨z,hz,hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
    intro he
    have h0 (l : W →ₗ[K] K) : evalRight l z = 0 := by simpa [he] using hT' l z hz
    exact hz0 (by simpa [h0] using (sum_evalRight (Module.finBasis K W) z).symm)
  obtain ⟨f,⟨x,hx,hx0⟩,hf⟩ := d _ hT
  have hn : S.map (evalLeft f) ≠ ⊥ := by
    intro he
    have ht : T ≤ LinearMap.ker f := by
      refine iSup_le fun l => ?_
      rintro _ ⟨z,hz,rfl⟩
      have h0 : evalLeft f z = 0 := by
        have : evalLeft f z ∈ S.map (evalLeft f) := ⟨z,hz,rfl⟩
        simpa [he] using this
      rw [LinearMap.mem_ker, ← evalLeft_right, h0, map_zero]
    exact hx0 (ht hx)
  obtain ⟨l,⟨_,⟨z,hz,rfl⟩,hzl⟩,hl⟩ := d' _ hn
  refine ⟨l.comp (evalLeft f), ⟨z,hz,hzl⟩, fun v y hy => ?_⟩
  apply (hl v _ ⟨y,hy,rfl⟩).trans
  have hy' := evalLeft_le_of_components (hg.seminorm v) (hh.isGauge v) f (exp_pos _).le
    y (fun l => hf v _ (hT' l y hy))
  refine (mul_le_mul_of_nonneg_left hy' (exp_pos _).le).trans_eq ?_
  rw [exp_add, exp_add]
  ring
variable [Fintype ι] [DecidableEq ι]
public def Framed (v : P) (g : V → ℝ) (b : Basis ι K V) (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : Basis ι K V, ∃ w : ι → ℝ,
    (∀ i, g (a i) ≤ exp (ε + w i)) ∧
    (∀ x i, abv v (a.repr x i) ≤ exp (ε - w i) * g x) ∧
    (∑ i, w i) - log (abv v (b.det a)) = t
theorem IsGauge.framed {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    Framed v g b (logDet v g b) := by
  intro ε hε
  cases isEmpty_or_nonempty ι
  · have : Nonempty (Basis ι K V) := ⟨b⟩
    exact ⟨b,0, isEmptyElim, fun _ => isEmptyElim, by simp [logDet, frameCost]⟩
  obtain ⟨a, ha⟩ := exists_frame v g b hε
  let c := (frameCost v g b a - logDet v g b) / Fintype.card ι
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (Fintype.card_pos (α := ι))
  have hn' := zero_lt_one.trans_le hn
  have hc0 := sub_nonneg.mpr (hg.logDet_le_frameCost b a)
  have hc : 0 ≤ c := div_nonneg hc0 hn'.le
  have hc' : c ≤ ε := (div_le_self hc0 hn).trans (sub_le_iff_le_add'.mpr ha)
  refine ⟨a, fun i => log (g (a i)) - c, fun i => ?_, fun x i => ?_, ?_⟩
  · exact (le_exp_log _).trans (exp_le_exp.mpr (by linear_combination hc'))
  · exact ((hg.auerbach ha).repr_le hg x i).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr <| by linear_combination hc) (hg.nonneg _))
  · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold c
    rw [mul_div_cancel₀ _ hn'.ne', frameCost]
    ring
theorem IsGauge.logDet_of_framed {g : V → ℝ} (hg : IsGauge v g)
    {b : Basis ι K V} {t} (h : Framed v g b t) :
    logDet v g b ≤ t ∧
    t ≤ logDet v g b + finrank K V * arch v (log (finrank K V)) := by
  constructor <;> apply le_of_small_loss (Fintype.card ι) <;> intro ε hε
  · obtain ⟨a,w,hg',-,he⟩ := h ε hε
    have h' := hg.logDet_le_of_basis a _ hg'
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hg.logDet_change b a] at h'
    linear_combination h' + he
  · obtain ⟨a,w,-,hr,he⟩ := h ε hε
    have h' := le_logDet_of_repr (g := g) (v := v) a (fun i => w i - ε) (by simpa)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hg.logDet_change b a] at h'
    linear_combination h' - he
theorem Good.cost_of_framed [Laws P] (hg : Good g) {b : Basis ι K V}
    {T : P → ℝ} {t} (hm : HasMean T t)
    (h : ∀ v, Framed v (g v) b (T v)) :
    cost g ≤ t ∧ t ≤ cost g + finrank K V * log (finrank K V) := by
  have h' v := (hg.isGauge v).logDet_of_framed (h v)
  have hc := hg.hasMean_logDet b
  exact ⟨hc.le hm (fun v => (h' v).1),
    hm.le (hc.add ((hasMean_arch _).const_mul _)) (fun v => (h' v).2)⟩
variable [Fintype κ] [DecidableEq κ]
theorem det_tensorProduct (b a : Basis ι K V) (c d : Basis κ K W) :
    (b.tensorProduct c).det (a.tensorProduct d) =
      b.det a ^ Fintype.card κ * c.det d ^ Fintype.card ι := by
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply, ← Matrix.det_kronecker]
  congr 1
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [Basis.toMatrix_apply, Basis.tensorProduct_apply,
    Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
  rfl
theorem Framed.tensor {g : V → ℝ} {h : W → ℝ}
    {b : Basis ι K V} {c : Basis κ K W}
    {s t} (hs : Framed v g b s) (ht : Framed v h c t)
    (hg : IsSeminorm v g) (hh : IsSeminorm v h) :
    Framed v (tensor v g h) (b.tensorProduct c) (finrank K W * s + finrank K V * t) := by
  intro ε hε
  obtain ⟨a, u, ha, hr, rfl⟩ := hs _ (half_pos hε)
  obtain ⟨d, w, hd, hd', rfl⟩ := ht _ (half_pos hε)
  refine ⟨a.tensorProduct d, fun i => u i.1 + w i.2, ?_, ?_, ?_⟩
  · rintro ⟨i,j⟩
    rw [Basis.tensorProduct_apply,
      show ε + (u i + w j) = (ε/2 + u i) + (ε/2 + w j) by ring, exp_add]
    exact (hg.tensor_tmul_le hh ..).trans
      (mul_le_mul (ha i) (hd j) (hh.nonneg _) (exp_pos _).le)
  · rintro z ⟨i,j⟩
    rw [show ε - (u i + w j) = (ε/2 - u i) + (ε/2 - w j) by ring, exp_add]
    exact tensor_repr_le a d (exp_pos _).le (exp_pos _).le
      (fun x => hr x i) (fun y => hd' y j) z
  · rw [det_tensorProduct, map_mul, map_pow, map_pow,
      log_mul (pow_ne_zero _ (det_pos ..).ne') (pow_ne_zero _ (det_pos ..).ne'),
      log_pow, log_pow, Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis c,
      Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
theorem Good.cost_tensor [Laws P] [FiniteDimensional K V] [FiniteDimensional K W]
    (hg : Good g) (hh : Good h) :
    cost (fun v => Gauge.tensor v (g v) (h v)) ≤ finrank K W * cost g + finrank K V * cost h ∧
    finrank K W * cost g + finrank K V * cost h ≤
      cost (fun v => Gauge.tensor v (g v) (h v))
      + finrank K (V ⊗[K] W) * log (finrank K (V ⊗[K] W)) := by
  let b := Module.finBasis K V
  let c := Module.finBasis K W
  exact (hg.tensor hh).cost_of_framed
    (((hg.hasMean_logDet b).const_mul _).add ((hh.hasMean_logDet c).const_mul _))
    (fun v => ((hg.isGauge v).framed b).tensor ((hh.isGauge v).framed c)
      (hg.seminorm v) (hh.seminorm v))
theorem det_dualBasis (b a : Basis ι K V) :
    b.dualBasis.det a.dualBasis = (b.det a)⁻¹ := by
  have hi := Basis.det_mul_det b a b
  rw [Basis.det_self] at hi
  rw [← eq_inv_of_mul_eq_one_right hi, Basis.det_apply, Basis.det_apply,
    ← Matrix.det_transpose (a.toMatrix b)]
  congr 1
  ext i j
  simp [Basis.toMatrix_apply, Basis.dualBasis_repr]
theorem Framed.dual {g : V → ℝ} {b : Basis ι K V} {t}
    (ht : Framed v g b t) (hg : IsGauge v g) :
    Framed v (dual v g) b.dualBasis (-t) := by
  intro ε hε
  obtain ⟨a,w,ha,hr,rfl⟩ := ht ε hε
  refine ⟨a.dualBasis, fun i => - w i, fun i => ?_, fun f i => ?_, ?_⟩
  · rw [← sub_eq_add_neg]
    exact hg.dual_le (exp_pos _).le (fun x => by simpa using hr x i)
  · rw [Basis.dualBasis_repr, sub_neg_eq_add, mul_comm]
    exact (hg.apply_le_dual f (a i)).trans
      (mul_le_mul_of_nonneg_left (ha i) (hg.dual_nonneg _))
  · rw [Finset.sum_neg_distrib, det_dualBasis, map_inv₀, log_inv]
    ring
theorem Good.cost_dual [Laws P] [FiniteDimensional K V] (hg : Good g) :
    cost (fun v => Gauge.dual v (g v)) ≤ - cost g ∧
    - cost g ≤ cost (fun v => Gauge.dual v (g v)) + finrank K V * log (finrank K V) := by
  let b := Module.finBasis K V
  have h := hg.dual.cost_of_framed (hg.hasMean_logDet b).neg
    (fun v => ((hg.isGauge v).framed b).dual (hg.isGauge v))
  rwa [show finrank K (V →ₗ[K] K) = _ from Subspace.dual_finrank_eq] at h
theorem det_pi_basis (b a : Basis ι K V) :
    (Pi.basis (fun _ : κ => b)).det (Pi.basis (fun _ : κ => a)) =
      b.det a ^ Fintype.card κ := by
  let e := (Equiv.sigmaEquivProd κ ι).trans (Equiv.prodComm ..)
  have he : (Pi.basis (fun _ : κ => b)).toMatrix (Pi.basis (fun _ : κ => a)) =
      (Matrix.blockDiagonal (fun _ : κ => b.toMatrix a)).submatrix e e := by
    ext ⟨i,k⟩ ⟨j,l⟩
    rw [Basis.toMatrix_apply, Pi.basis_repr, Pi.basis_apply, Matrix.submatrix_apply]
    change (b.repr ((Pi.single j (a l) : κ → V) i)) k = Matrix.blockDiagonal _ (k,i) (l,j)
    by_cases h : i = j
    · rw [h, Pi.single_eq_same, Matrix.blockDiagonal_apply_eq, Basis.toMatrix_apply]
    · rw [Pi.single_eq_of_ne h, map_zero, Matrix.blockDiagonal_apply_ne _ _ _ h]
      rfl
  rw [Basis.det_apply, he, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal,
    Finset.prod_const, Finset.card_univ, Basis.det_apply]
theorem Framed.copies {g : V → ℝ} {b : Basis ι K V} {t}
    (ht : Framed v g b t) (hg : IsSeminorm v g) :
    Framed v (copies g) (Pi.basis (fun _ : κ => b)) (Fintype.card κ * t) := by
  intro ε hε
  obtain ⟨a,w,ha,hr,rfl⟩ := ht ε hε
  refine ⟨Pi.basis (fun _ : κ => a), fun i => w i.2, fun i => ?_, fun x i => ?_, ?_⟩
  · rw [Pi.basis_apply, hg.copies_single]
    exact ha _
  · rw [Pi.basis_repr]
    exact (hr ..).trans (mul_le_mul_of_nonneg_left (le_copies ..) (exp_pos _).le)
  · rw [det_pi_basis, map_pow, log_pow, Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_sub]
omit [DecidableEq κ] in
theorem Good.cost_copies [Laws P] [FiniteDimensional K V] (hg : Good g) :
    cost (fun v => Gauge.copies (ι := κ) (g v)) ≤ Fintype.card κ * cost g ∧
    Fintype.card κ * cost g ≤ cost (fun v => Gauge.copies (ι := κ) (g v)) +
      finrank K (κ → V) * log (finrank K (κ → V)) := by
  let b := Module.finBasis K V
  exact hg.copies.cost_of_framed ((hg.hasMean_logDet b).const_mul _)
    (fun v => ((hg.isGauge v).framed b).copies (hg.seminorm v))
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.Pivot ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {I J : Type*}
public def Pivot (f : V →ₗ[K] (J → K)) (b : Basis I K V) : Prop :=
  ∀ i, ∃ j, ∀ x, f x j = b.repr x i
variable [Fintype I] [DecidableEq I]
private theorem basis_exchange (b : Basis I K V) (f : V →ₗ[K] (J → K))
    (i : I) (j : J) (h : f (b i) j ≠ 0) :
    ∃ a : Basis I K V,
      (∀ x, f x j = a.repr x i) ∧
      (∀ k, k ≠ i → ∀ x, b.repr x k = a.repr x k) ∧
      b.det a = (f (b i) j)⁻¹ ∧
      ∀ k, b k - a k = ((f (b k) j - if k = i then 1 else 0) / f (b i) j) • b i := by
  let t (k : I) := (f (b k) j - if k = i then 1 else 0) / f (b i) j
  let A (k : I) := b k - t k • b i
  have ho (k) (hk : k ≠ i) (l) : b.repr (A l) k = b.repr (b l) k := by
    simp [A, Finsupp.single_apply, Ne.symm hk]
  have hd : b.det A = (f (b i) j)⁻¹ := by
    have hm : b.toMatrix A =
        (b.toMatrix b).updateRow i (fun k => b.repr (A k) i) := by
      ext k l
      rw [Matrix.updateRow_apply, Basis.toMatrix_apply, Basis.toMatrix_apply]
      split
      · next he => rw [he]
      · next he => exact ho _ he _
    rw [Basis.det_apply, hm, ← Matrix.cramer_transpose_apply]
    simp [Matrix.cramer_one, A, t]
    field_simp; ring
  obtain ⟨a, ha⟩ := exists_basis_det b (hd.trans_ne (inv_ne_zero h))
  refine ⟨a, ?_, ?_, by rw [ha, hd], fun k => by simp [ha, A, t]⟩
  · have he : (LinearMap.proj j).comp f = a.coord i := by
      apply a.ext
      intro k
      rw [Basis.coord_apply, Basis.repr_self_apply, ha]
      simp [A, t, div_mul_cancel₀ _ h]
    exact fun x => LinearMap.congr_fun he x
  · intro k hk
    have he : b.coord k = a.coord k := by
      apply a.ext
      intro l
      rw [Basis.coord_apply, Basis.coord_apply, a.repr_self_apply, ha,
        ho _ hk, b.repr_self_apply]
    exact fun x => LinearMap.congr_fun he x
variable {f : V →ₗ[K] (J → K)} {b : Basis I K V}
theorem Pivot.exchange (hb : Pivot f b) {i : I} {j : J} (h : f (b i) j ≠ 0) :
    ∃ a : Basis I K V, Pivot f a ∧
      (∀ x, f x j = a.repr x i) ∧
      (∀ k, k ≠ i → ∀ x, b.repr x k = a.repr x k) ∧
      b.det a = (f (b i) j)⁻¹ ∧
      ∀ k, b k - a k = ((f (b k) j - if k = i then 1 else 0) / f (b i) j) • b i := by
  obtain ⟨a, ha, ho, hm⟩ := basis_exchange b f i j h
  refine ⟨a, fun k => ?_, ha, ho, hm⟩
  by_cases hk : k = i
  · subst k; exact ⟨_, ha⟩
  · obtain ⟨l, hl⟩ := hb k
    exact ⟨l, fun x => (hl x).trans (ho k hk x)⟩
omit [DecidableEq I] in
theorem exists_pivot (b : Basis I K V) (hf : Function.Injective f) :
    ∃ a : Basis I K V, Pivot f a := by
  suffices ∀ s : Finset I, ∃ a : Basis I K V, ∀ i ∈ s, ∃ j, ∀ x, f x j = a.repr x i by
    simpa [Pivot] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨b, by simp⟩
  | insert i s hi ih =>
    obtain ⟨b', hb⟩ := ih
    have : ∃ j, f (b' i) j ≠ 0 := by
      by_contra! h
      exact b'.ne_zero i (hf (by rw [map_zero]; exact funext h))
    obtain ⟨j, h⟩ := this
    obtain ⟨a, ha, ho, -⟩ := basis_exchange b' f i j h
    refine ⟨a, fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact ⟨_, ha⟩
    obtain ⟨l, hl⟩ := hb k hk
    exact ⟨l, fun x => (hl x).trans (ho k (by rintro rfl; contradiction) x)⟩
omit [DecidableEq I] in
theorem finite_pivot [Finite J] : Set.Finite {b : Basis I K V | Pivot f b} := by
  let T := {b : Basis I K V // Pivot f b}
  choose j hj using (fun b : T => b.property)
  have hin : Function.Injective j := by
    intro b c h
    have he (x) (i) : b.val.repr x i = c.val.repr x i := by rw [← hj, ← hj, h]
    apply Subtype.ext
    ext i
    exact b.val.ext_elem (fun k => by rw [b.val.repr_self_apply, he, c.val.repr_self_apply])
  exact Finite.of_injective _ hin
omit [DecidableEq I] in
theorem exists_pivot_small [Finite J] (α : AbsoluteValue K ℝ)
    (b : Basis I K V) (hf : Function.Injective f) :
    ∃ a : Basis I K V, Pivot f a ∧ ∀ i j, α (f (a i) j) ≤ 1 := by
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image _
    (fun a : Basis I K V => α (b.det a)) finite_pivot (exists_pivot b hf)
  change Pivot f a at ha
  refine ⟨a, ha, fun i j => ?_⟩
  by_cases h : f (a i) j = 0
  · rw [h, map_zero]; exact zero_le_one
  obtain ⟨c, hc, -, -, hd, -⟩ := ha.exchange h
  specialize hmin c hc
  rw [← Basis.det_mul_det b a c, hd, map_mul, map_inv₀, ← div_eq_mul_inv,
    le_div_iff₀ (α.pos h)] at hmin
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (α.pos (b.isUnit_det a).ne_zero)
theorem exists_retraction [Finite J] [DecidableEq J] (α : AbsoluteValue K ℝ)
    (f : V →ₗ[K] (J → K)) (hf : Function.Injective f) :
    ∃ p : (J → K) →ₗ[K] V, (∀ x, p (f x) = x) ∧
      (∀ j i, α (f (p (Pi.single j 1)) i) ≤ 1) ∧
      (∀ j i, α ((Pi.single j (1 : K) : J → K) i - f (p (Pi.single j 1)) i) ≤ 1) := by
  have := FiniteDimensional.of_injective f hf
  obtain ⟨a, ha, hs⟩ := exists_pivot_small α (Module.finBasis K V) hf
  choose j hj using ha
  have hin : Function.Injective j := by
    intro i k h
    by_contra hik
    have he := hj i (a i)
    rw [h, hj, Basis.repr_self_apply, Basis.repr_self_apply, if_neg hik, if_pos rfl] at he
    exact zero_ne_one he
  let p : (J → K) →ₗ[K] V := a.equivFun.symm.toLinearMap.comp
    (LinearMap.pi (fun i => LinearMap.proj (φ := fun _ => K) (j i)))
  have hp x i : a.repr (p x) i = x (j i) := by
    rw [← Basis.equivFun_apply]
    change a.equivFun (a.equivFun.symm (fun k => x (j k))) i = _
    rw [LinearEquiv.apply_symm_apply]
  have hr x : p (f x) = x := a.ext_elem (fun i => by rw [hp, hj])
  refine ⟨p, hr, ?_⟩
  rw [← forall_and]
  intro k
  rw [← forall_and]
  intro l
  by_cases h : k ∈ Set.range j
  · obtain ⟨i, rfl⟩ := h
    have he : p (Pi.single (j i) 1) = a i := by
      apply a.ext_elem
      intro m
      rw [hp, Basis.repr_self_apply]
      by_cases him : i = m
      · simp [him]
      rw [Pi.single_eq_of_ne (hin.ne (Ne.symm him)), if_neg him]
    rw [he]
    refine ⟨hs i l, ?_⟩
    by_cases hl : l = j i
    · rw [hl, Pi.single_eq_same, hj, Basis.repr_self_apply, if_pos rfl, sub_self, map_zero]
      exact zero_le_one
    · rw [Pi.single_eq_of_ne hl, zero_sub, α.map_neg]
      exact hs ..
  · have he : p (Pi.single k 1) = 0 := by
      apply a.ext_elem
      intro i
      rw [hp, Pi.single_eq_of_ne (show j i ≠ k from fun e => h ⟨i,e⟩)]
      simp
    rw [he, map_zero, Pi.zero_apply, map_zero, sub_zero]
    refine ⟨zero_le_one, ?_⟩
    by_cases hl : l = k
    · simp [hl]
    rw [Pi.single_eq_of_ne hl, map_zero]
    exact zero_le_one
omit [DecidableEq I] in
theorem exists_pivot_with {S : Type*} [Finite S]
    (b : Basis I K V) (hf : Function.Injective f)
    (t : S → J) (ht : Function.Surjective (fun x s => f x (t s))) :
    ∃ a : Basis I K V, Pivot f a ∧ ∀ s, ∃ i, ∀ x, f x (t s) = a.repr x i := by
  cases nonempty_fintype S
  suffices ∀ u : Finset S, ∃ a : Basis I K V, Pivot f a ∧
      ∀ s ∈ u, ∃ i, ∀ x, f x (t s) = a.repr x i by simpa using this Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty => simpa using exists_pivot b hf
  | insert s u hs ih =>
    obtain ⟨a, ha, ho⟩ := ih
    obtain ⟨x, hx⟩ := ht (Pi.single s 1)
    have : ∃ i, a.repr x i ≠ 0 ∧ f (a i) (t s) ≠ 0 := by
      by_contra! hn
      have h := congrFun hx s
      dsimp only at h
      rw [← a.sum_repr x, map_sum, Finset.sum_apply, Pi.single_eq_same] at h
      exact zero_ne_one ((Finset.sum_eq_zero (by
        intro i _
        rw [map_smul, Pi.smul_apply]
        by_cases he : a.repr x i = 0
        · rw [he, zero_smul]
        · rw [hn i he, smul_zero])).symm.trans h)
    obtain ⟨i, hi, hn⟩ := this
    obtain ⟨a', ha', he, ho', -⟩ := ha.exchange hn
    refine ⟨a', ha', fun r hr => ?_⟩
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ⟨_, he⟩
    obtain ⟨k, hk⟩ := ho r hr
    have ne : k ≠ i := by
      rintro rfl
      apply hi
      rw [← hk]
      exact (congrFun hx r).trans (Pi.single_eq_of_ne (by rintro rfl; contradiction) _)
    exact ⟨k, fun y => (hk y).trans (ho' k ne y)⟩
omit [Fintype I] [DecidableEq I] in
theorem Pivot.le_test [Finite J] (hb : Pivot f b) (v : P) (x : V) (i) :
    abv v (b.repr x i) ≤ test v f x := by
  obtain ⟨j, hj⟩ := hb i
  rw [← hj]
  exact Gauge.le_test ..
omit [Fintype I] [DecidableEq I] in
theorem Pivot.injective (hb : Pivot f b) : Function.Injective f := by
  intro x y h
  apply b.ext_elem
  intro i
  obtain ⟨j, hj⟩ := hb i
  rw [← hj, ← hj, h]
variable [Finite J]
theorem Pivot.logDet_lower (hb : Pivot f b) (v : P) :
    0 ≤ logDet v (test v f) b + finrank K V * arch v (log (finrank K V)) := by
  have h := le_logDet_of_repr_const (v := v) (g := test v f) b 0
    (fun x i => by rw [exp_zero, one_mul]; exact hb.le_test ..)
  linear_combination h
theorem Pivot.entry_le (hb : Pivot f b) (v : P) (i j) :
    abv v (f (b i) j) ≤
      exp (logDet v (test v f) b + finrank K V * arch v (log (finrank K V))) := by
  by_cases h : f (b i) j = 0
  · rw [h, map_zero]; exact (exp_pos _).le
  obtain ⟨c, hc, -, -, hd, -⟩ := hb.exchange h
  have h' := hc.logDet_lower v
  rw [(isGauge_test v hb.injective).logDet_change b c, hd, map_inv₀, log_inv] at h'
  rw [← log_le_iff_le_exp ((abv v).pos h)]
  linear_combination h'
omit [DecidableEq I] in
theorem exists_pivot_unit (v : P) (b : Basis I K V) (hf : Function.Injective f) :
    ∃ a : Basis I K V, Pivot f a ∧ ∀ i, test v f (a i) ≤ 1 := by
  obtain ⟨a, ha, hs⟩ := exists_pivot_small (abv v) b hf
  exact ⟨a, ha, fun i => test_le zero_le_one (hs i)⟩
omit [DecidableEq I] in
theorem Pivot.exists_height_bound [Laws P] (hb : Pivot f b) :
    ∃ E : P → ℝ,
      HasMean E (cost (fun v : P => test v f) + finrank K V * log (finrank K V)) ∧
      (∀ v, 0 ≤ E v) ∧ ∀ v i j, abv v (f (b i) j) ≤ exp (E v) := by
  exact ⟨_, ((good_test hb.injective).hasMean_logDet b).add
    ((hasMean_arch _).const_mul _), hb.logDet_lower, hb.entry_le⟩
theorem cost_test_lower [Laws P] (hf : Function.Injective f) :
    0 ≤ cost (fun v : P => test v f) + finrank K V * log (finrank K V) := by
  have := FiniteDimensional.of_injective f hf
  obtain ⟨b, hb⟩ := exists_pivot (Module.finBasis K V) hf
  obtain ⟨E, he, h0, -⟩ := hb.exists_height_bound (P := P)
  exact hasMean_zero.le he h0
theorem tensor_test_le (hf : Function.Injective f) {v : P} {h : W → ℝ}
    (hh : IsSeminorm v h) (z : V ⊗[K] W) {C : ℝ} (hC : 0 ≤ C)
    (hz : ∀ j, h (evalLeft ((LinearMap.proj j).comp f) z) ≤ C) :
    tensor v (test v f) h z ≤ exp (arch v (log (finrank K V))) * C := by
  have := FiniteDimensional.of_injective f hf
  obtain ⟨a, ha, hs⟩ := exists_pivot_unit v (Module.finBasis K V) hf
  conv_lhs => rw [← sum_evalLeft a z]
  conv_rhs => rw [Module.finrank_eq_card_basis a]
  apply (isSeminorm_tensor ..).sum_bound' hC
  intro i
  refine ((isSeminorm_test v f).tensor_tmul_le hh ..).trans ?_
  obtain ⟨j, hj⟩ := ha i
  rw [← show (LinearMap.proj j).comp f = a.coord i from LinearMap.ext hj]
  exact (mul_le_mul (hs i) (hz j) (hh.nonneg _) zero_le_one).trans_eq (one_mul _)
variable {L : Type*} [Finite L]
theorem tensor_test_test_le (hf : Function.Injective f) (g : W →ₗ[K] (L → K))
    (t : J → L → V ⊗[K] W →ₗ[K] K)
    (ht : ∀ j k x y, t j k (x ⊗ₜ y) = f x j * g y k)
    (v : P) (z : V ⊗[K] W) {C : ℝ} (hC : 0 ≤ C) (hz : ∀ j k, abv v (t j k z) ≤ C) :
    tensor v (test v f) (test v g) z ≤ exp (arch v (log (finrank K V))) * C := by
  refine tensor_test_le hf (isSeminorm_test ..) z hC (fun j => test_le hC fun k => ?_)
  have h (u : V ⊗[K] W) : g (evalLeft ((LinearMap.proj j).comp f) u) k = t j k u := by
    induction u with
    | zero => simp
    | tmul x y => simp [ht]
    | add x y hx hy => simp [hx, hy]
  rw [h]
  exact hz ..
theorem le_tensor_test_test (f : V →ₗ[K] (J → K)) (g : W →ₗ[K] (L → K))
    (t : V ⊗[K] W →ₗ[K] K) (j : J) (k : L)
    (ht : ∀ x y, t (x ⊗ₜ y) = f x j * g y k)
    (v : P) (z : V ⊗[K] W) :
    abv v (t z) ≤ tensor v (test v f) (test v g) z := by
  refine ((isSeminorm_abv v).comp t).le_tensor (fun x y => ?_) z
  rw [ht, map_mul]
  exact mul_le_mul (le_test ..) (le_test ..) ((abv v).nonneg _) (test_nonneg ..)
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.QC.BaseChange ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open TensorProduct
universe u v w
variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]
public structure IsBC (σ : R →+* S) (f : M → N) : Prop where
  exists_equiv : ∀ [Algebra R S], algebraMap R S = σ →
    ∃ e : S ⊗[R] M ≃ₗ[S] N, ∀ x, e (1 ⊗ₜ[R] x) = f x
namespace IsBC
variable {σ : R →+* S} {f : M → N}
section Algebra
variable [alg : Algebra R S]
theorem of_equiv (e : S ⊗[R] M ≃ₗ[S] N) (he : ∀ x, e (1 ⊗ₜ[R] x) = f x) :
    IsBC (algebraMap R S) f where
  exists_equiv := by
    intro alg' ha
    have : alg' = alg := Algebra.algebra_ext _ _ (DFunLike.congr_fun ha)
    subst alg'
    exact ⟨e, he⟩
public def equiv (h : IsBC (algebraMap R S) f) : S ⊗[R] M ≃ₗ[S] N :=
  (h.exists_equiv rfl).choose
theorem equiv_apply (h : IsBC (algebraMap R S) f) (x : M) :
    h.equiv (1 ⊗ₜ[R] x) = f x :=
  (h.exists_equiv rfl).choose_spec x
@[simp] theorem equiv_tmul (h : IsBC (algebraMap R S) f) (s : S) (x : M) :
    h.equiv (s ⊗ₜ[R] x) = s • f x := by
  rw [← h.equiv_apply, ← map_smul, smul_tmul', smul_eq_mul, mul_one]
theorem equiv_symm_apply (h : IsBC (algebraMap R S) f) (x : M) :
    h.equiv.symm (f x) = 1 ⊗ₜ[R] x := by
  rw [← h.equiv_apply, LinearEquiv.symm_apply_apply]
variable [Module R N] [IsScalarTower R S N]
theorem isBaseChange {f : M →ₗ[R] N} (h : IsBC (algebraMap R S) f) :
    IsBaseChange S f :=
  IsBaseChange.of_equiv _ h.equiv_apply
theorem _root_.IsBaseChange.isBC {f : M →ₗ[R] N} (h : IsBaseChange S f) :
    IsBC (algebraMap R S) f :=
  of_equiv h.equiv (fun x => (h.equiv_tmul _ _).trans (one_smul S (f x)))
theorem iff_isBaseChange (f : M →ₗ[R] N) :
    IsBC (algebraMap R S) f ↔ IsBaseChange S f :=
  ⟨isBaseChange, IsBaseChange.isBC⟩
end Algebra
protected theorem map_add (h : IsBC σ f) (x y : M) : f (x + y) = f x + f y := by
  let := σ.toAlgebra
  obtain ⟨e, he⟩ := h.exists_equiv rfl
  rw [← he, ← he x, ← he y, tmul_add, map_add]
protected theorem map_smul (h : IsBC σ f) (r : R) (x : M) :
    f (r • x) = σ r • f x := by
  let := σ.toAlgebra
  obtain ⟨e, he⟩ := h.exists_equiv rfl
  rw [← he, ← he x, tmul_smul, ← IsScalarTower.algebraMap_smul S r, map_smul]
  rfl
public def linearMap (h : IsBC σ f) : M →ₛₗ[σ] N where
  toFun := f
  map_add' := h.map_add
  map_smul' := h.map_smul
@[simp] theorem linearMap_apply (h : IsBC σ f) (x : M) : h.linearMap x = f x := rfl
protected theorem map_zero (h : IsBC σ f) : f 0 = 0 := map_zero h.linearMap
theorem induction (h : IsBC σ f) (motive : N → Prop)
    (smul : ∀ (s : S) x, motive (s • f x))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (y : N) : motive y := by
  let := σ.toAlgebra
  have h' : IsBC (algebraMap R S) f := h
  obtain ⟨z, rfl⟩ := h'.equiv.surjective y
  induction z with
  | zero => rw [map_zero]; simpa using smul 0 0
  | tmul s x => rw [equiv_tmul]; exact smul s x
  | add _ _ ih jh => rw [map_add]; exact add _ _ ih jh
theorem span_range (h : IsBC σ f) :
    Submodule.span S (Set.range f) = ⊤ := by
  refine top_unique (fun y hy => ?_)
  clear hy
  induction y using h.induction with
  | smul s x => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  | add _ _ hu hv => exact Submodule.add_mem _ hu hv
theorem ext {P : Type*} [AddCommMonoid P] [Module T P]
    {τ : S →+* T} (h : IsBC σ f) {u v : N →ₛₗ[τ] P}
    (hEq : ∀ x, u (f x) = v (f x)) : u = v := by
  ext y
  induction y using h.induction with
  | smul => rw [u.map_smulₛₗ, v.map_smulₛₗ, hEq]
  | add _ _ ih jh => rw [map_add, map_add, ih, jh]
section Lift
variable {P : Type*} [AddCommMonoid P] [Module S P]
theorem exists_lift (h : IsBC σ f) (g : M →ₛₗ[σ] P) :
    ∃ u : N →ₗ[S] P, ∀ x, u (f x) = g x := by
  let := σ.toAlgebra
  let := Module.compHom N σ
  let := Module.compHom P σ
  have : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  have : IsScalarTower R S P := IsScalarTower.of_compHom R S P
  let f' : M →ₗ[R] N := ⟨⟨f, h.map_add⟩, h.map_smul⟩
  let g' : M →ₗ[R] P := ⟨⟨g, map_add g⟩, g.map_smulₛₗ⟩
  have bc : IsBaseChange S f' := isBaseChange (f := f') h
  exact ⟨bc.lift g', bc.lift_eq g'⟩
public def lift (h : IsBC σ f) (g : M →ₛₗ[σ] P) : N →ₗ[S] P :=
  (h.exists_lift g).choose
@[simp] theorem lift_apply (h : IsBC σ f) (g : M →ₛₗ[σ] P) (x : M) :
    h.lift g (f x) = g x :=
  (h.exists_lift g).choose_spec x
end Lift
section LiftSemi
variable {P : Type*} [AddCommMonoid P] [Module T P]
theorem exists_liftₛₗ (h : IsBC σ f) (τ : S →+* T) (g : M →ₛₗ[τ.comp σ] P) :
    ∃ u : N →ₛₗ[τ] P, ∀ x, u (f x) = g x := by
  let := Module.compHom P τ
  let g' : M →ₛₗ[σ] P := ⟨⟨g, map_add g⟩, g.map_smulₛₗ⟩
  obtain ⟨u, hu⟩ := h.exists_lift g'
  exact ⟨⟨⟨u, map_add u⟩, u.map_smulₛₗ⟩, hu⟩
public def liftₛₗ (h : IsBC σ f) (τ : S →+* T) (g : M →ₛₗ[τ.comp σ] P) : N →ₛₗ[τ] P :=
  (h.exists_liftₛₗ τ g).choose
@[simp] theorem liftₛₗ_apply (h : IsBC σ f) (τ : S →+* T) (g : M →ₛₗ[τ.comp σ] P) (x : M) :
    h.liftₛₗ τ g (f x) = g x :=
  (h.exists_liftₛₗ τ g).choose_spec x
end LiftSemi
theorem of_lift_unique {S : Type u} [CommSemiring S] {σ : R →+* S}
    {M : Type v} [AddCommMonoid M] [Module R M]
    {N : Type w} [AddCommMonoid N] [Module S N] (f : M →ₛₗ[σ] N)
    (h : ∀ (P : Type (max u v w)) [AddCommMonoid P] [Module S P] (g : M →ₛₗ[σ] P),
      ∃! u : N →ₗ[S] P, ∀ x, u (f x) = g x) :
    IsBC σ f := by
  let := σ.toAlgebra
  let := Module.compHom N σ
  have : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  let f' : M →ₗ[R] N := ⟨⟨f, map_add f⟩, f.map_smulₛₗ⟩
  change IsBC (algebraMap R S) f'
  apply IsBaseChange.isBC
  apply IsBaseChange.of_lift_unique
  intro P _ _ _ _ g
  let g' : M →ₛₗ[σ] P := ⟨⟨g, map_add g⟩, fun r x =>
    (g.map_smul r x).trans (IsScalarTower.algebraMap_smul S _ _).symm⟩
  obtain ⟨u, hu, huniq⟩ := h P g'
  exact ⟨u, LinearMap.ext hu, fun _ e => huniq _ (DFunLike.congr_fun e)⟩
theorem congr {g : M → N} {τ : R →+* S} (h : IsBC σ f) (e : σ = τ)
    (he : ∀ x, f x = g x) : IsBC τ g := by
  rw [← e, ← funext he]
  exact h
section Comp
variable {P : Type*} [AddCommMonoid P] [Module T P]
variable {τ : S →+* T}
theorem comp {g : N → P} (hg : IsBC τ g) (hf : IsBC σ f) :
    IsBC (τ.comp σ) (fun x => g (f x)) := by
  have : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
  let F : M →ₛₗ[τ.comp σ] P := hg.linearMap.comp hf.linearMap
  apply of_lift_unique F
  intro Q _ _ k
  obtain ⟨a, ha⟩ := hf.exists_liftₛₗ τ k
  obtain ⟨b, hb⟩ := hg.exists_lift a
  refine ⟨b, fun x => (hb (f x)).trans (ha x), fun c hc => ?_⟩
  refine hg.ext fun y => ?_
  have eq : c.comp hg.linearMap = a := hf.ext fun x => (hc x).trans (ha x).symm
  exact (DFunLike.congr_fun eq y).trans (hb y).symm
theorem of_comp (hf : IsBC σ f) (g : N →ₛₗ[τ] P)
    (h : IsBC (τ.comp σ) (fun x => g (f x))) : IsBC τ g := by
  have : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
  apply of_lift_unique
  intro Q _ _ k
  obtain ⟨a, ha⟩ := h.exists_lift (k.comp hf.linearMap)
  have e : a.comp g = k := hf.ext ha
  refine ⟨a, DFunLike.congr_fun e, fun b hb => ?_⟩
  exact h.ext fun x => (hb (f x)).trans (ha x).symm
theorem comp_iff (hf : IsBC σ f) (g : N →ₛₗ[τ] P) :
    IsBC (τ.comp σ) (fun x => g (f x)) ↔ IsBC τ g :=
  ⟨of_comp hf g, fun h => h.comp hf⟩
end Comp
theorem ringHom (σ : R →+* S) : IsBC σ σ := by
  let := σ.toAlgebra
  exact (IsBaseChange.linearMap R S).isBC
theorem tensor (R S M : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] :
    IsBC (algebraMap R S) (TensorProduct.mk R S M 1) :=
  (TensorProduct.isBaseChange R M S).isBC
theorem surjective (h : IsBC σ f) (hσ : Function.Surjective σ) :
    Function.Surjective f := by
  intro y
  induction y using h.induction with
  | smul s x => obtain ⟨r, rfl⟩ := hσ s; exact ⟨_, h.map_smul r x⟩
  | add _ _ ih jh =>
    obtain ⟨x, rfl⟩ := ih
    obtain ⟨y, rfl⟩ := jh
    exact ⟨_, h.map_add x y⟩
theorem bijective (h : IsBC σ f) (hσ : Function.Bijective σ) :
    Function.Bijective f := by
  let e := RingEquiv.ofBijective σ hσ
  let τ := e.symm.toRingHom
  let g : M →ₛₗ[τ.comp σ] M := ⟨⟨id, fun _ _ => rfl⟩, fun r x =>
    congrArg (· • x) (e.symm_apply_apply r).symm⟩
  obtain ⟨u, hu⟩ := h.exists_liftₛₗ τ g
  have hu' : Function.LeftInverse u f := hu
  exact ⟨hu'.injective, h.surjective hσ.2⟩
theorem of_bijective (f : M →ₛₗ[σ] N) (hσ : Function.Surjective σ)
    (hf : Function.Bijective f) : IsBC σ f := by
  apply of_lift_unique
  intro P _ _ g
  let e := Equiv.ofBijective f hf
  let u : N → P := fun y => g (e.symm y)
  have hu (x : M) : u (f x) = g x := congrArg g (e.symm_apply_apply x)
  let U : N →ₗ[S] P := {
    toFun := u
    map_add' := by
      rintro x y
      obtain ⟨x, rfl⟩ := hf.2 x
      obtain ⟨y, rfl⟩ := hf.2 y
      rw [← map_add, hu, hu, hu, map_add]
    map_smul' := by
      intro s y
      obtain ⟨r, rfl⟩ := hσ s
      obtain ⟨x, rfl⟩ := hf.2 y
      change u (σ r • f x) = σ r • u (f x)
      rw [← f.map_smulₛₗ, hu, hu, g.map_smulₛₗ]
  }
  refine ⟨U, hu, fun v hv => LinearMap.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hf.2 y
  exact (hv x).trans (hu x).symm
theorem iff_bijective (f : M →ₛₗ[σ] N) (hσ : Function.Bijective σ) :
    IsBC σ f ↔ Function.Bijective f :=
  ⟨fun h => h.bijective hσ, of_bijective f hσ.2⟩
theorem iff_bijective_id {P : Type*} [AddCommMonoid P] [Module R P] (f : M →ₗ[R] P) :
    IsBC (RingHom.id R) f ↔ Function.Bijective f :=
  iff_bijective _ Function.bijective_id
protected theorem id :
    IsBC (RingHom.id R) (fun x : M => x) :=
  (iff_bijective_id LinearMap.id).mpr Function.bijective_id
theorem of_linearEquiv {P : Type*} [AddCommMonoid P] [Module R P] (e : M ≃ₗ[R] P) :
    IsBC (RingHom.id R) e :=
  (iff_bijective_id e.toLinearMap).mpr e.bijective
theorem iff_lift_bijective {P : Type*} [AddCommMonoid P] [Module S P]
    (h : IsBC σ f) (g : M →ₛₗ[σ] P) :
    IsBC σ g ↔ Function.Bijective (h.lift g) := by
  rw [← iff_bijective_id, ← h.comp_iff]
  simp
section LiftEquiv
variable {P : Type*} [AddCommMonoid P] [Module S P] {g : M → P}
public def liftEquiv (h : IsBC σ f) (h' : IsBC σ g) : N ≃ₗ[S] P :=
  LinearEquiv.ofBijective _ ((h.iff_lift_bijective h'.linearMap).mp h')
@[simp] theorem liftEquiv_apply (h : IsBC σ f) (h' : IsBC σ g) (x : M) :
    h.liftEquiv h' (f x) = g x :=
  h.lift_apply _ _
@[simp] theorem liftEquiv_symm_apply (h : IsBC σ f) (h' : IsBC σ g) (x : M) :
    (h.liftEquiv h').symm (g x) = f x := by
  rw [← h.liftEquiv_apply h' x, LinearEquiv.symm_apply_apply]
end LiftEquiv
end IsBC
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.IsBC
open Function TensorProduct
variable {R S : Type*} [CommRing R] [CommRing S]
variable {M₁ M₂ M₃ M₄ M₅ : Type*} {N₁ N₂ N₃ N₄ N₅ : Type*}
variable [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃] [AddCommGroup M₄] [AddCommGroup M₅]
variable [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃] [AddCommGroup N₄] [AddCommGroup N₅]
variable [Module R M₁] [Module R M₂] [Module R M₃] [Module R M₄] [Module R M₅]
variable [Module S N₁] [Module S N₂] [Module S N₃] [Module S N₄] [Module S N₅]
section Algebra
variable [Algebra R S]
private def extend (f : M₁ →ₛₗ[algebraMap R S] N₁) : S ⊗[R] M₁ →ₗ[S] N₁ :=
  (tensor R S M₁).lift f
private theorem iff_extend (f : M₁ →ₛₗ[algebraMap R S] N₁) :
    IsBC (algebraMap R S) f ↔ Bijective (extend f) :=
  (tensor R S M₁).iff_lift_bijective f
private theorem extend_square {i₁ : M₁ →ₛₗ[algebraMap R S] N₁}
    {i₂ : M₂ →ₛₗ[algebraMap R S] N₂}
    {f₁ : M₁ →ₗ[R] M₂} {g₁ : N₁ →ₗ[S] N₂} (comm : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) :
    g₁.comp (extend i₁) = (extend i₂).comp (f₁.baseChange S) := by
  apply (tensor R S M₁).ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mk_apply, LinearMap.baseChange_tmul]
  simpa only [extend, ← mk_apply, lift_apply] using comm x
end Algebra
variable {σ : R →+* S}
section
variable (f₁ : M₁ →ₗ[R] M₂) (f₂ : M₂ →ₗ[R] M₃) (f₃ : M₃ →ₗ[R] M₄) (f₄ : M₄ →ₗ[R] M₅)
variable (g₁ : N₁ →ₗ[S] N₂) (g₂ : N₂ →ₗ[S] N₃) (g₃ : N₃ →ₗ[S] N₄) (g₄ : N₄ →ₗ[S] N₅)
variable (i₁ : M₁ →ₛₗ[σ] N₁) (i₂ : M₂ →ₛₗ[σ] N₂) (i₃ : M₃ →ₛₗ[σ] N₃)
variable (i₄ : M₄ →ₛₗ[σ] N₄) (i₅ : M₅ →ₛₗ[σ] N₅)
theorem five (hσ : σ.Flat)
    (sq₁ : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (sq₂ : ∀ x, g₂ (i₂ x) = i₃ (f₂ x))
    (sq₃ : ∀ x, g₃ (i₃ x) = i₄ (f₃ x)) (sq₄ : ∀ x, g₄ (i₄ x) = i₅ (f₄ x))
    (u₁ : Exact f₁ f₂) (u₂ : Exact f₂ f₃) (u₃ : Exact f₃ f₄)
    (v₁ : Exact g₁ g₂) (v₂ : Exact g₂ g₃) (v₃ : Exact g₃ g₄)
    (bc₁ : IsBC σ i₁) (bc₂ : IsBC σ i₂) (bc₄ : IsBC σ i₄) (bc₅ : IsBC σ i₅) :
    IsBC σ i₃ := by
  let := σ.toAlgebra
  have : Module.Flat R S := hσ
  apply (iff_extend i₃).mpr
  exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (f₁.baseChange S) (f₂.baseChange S) (f₃.baseChange S) (f₄.baseChange S) g₁ g₂ g₃ g₄
    (extend i₁) (extend i₂) (extend i₃) (extend i₄) (extend i₅)
    (extend_square sq₁) (extend_square sq₂) (extend_square sq₃) (extend_square sq₄)
    (Module.Flat.lTensor_exact S u₁)
    (Module.Flat.lTensor_exact S u₂)
    (Module.Flat.lTensor_exact S u₃) v₁ v₂ v₃
    ((iff_extend i₁).mp bc₁).2 ((iff_extend i₂).mp bc₂) ((iff_extend i₄).mp bc₄)
    ((iff_extend i₅).mp bc₅).1
theorem of_right_exact
    (sq₁ : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (sq₂ : ∀ x, g₂ (i₂ x) = i₃ (f₂ x))
    (u : Exact f₁ f₂) (su : Surjective f₂) (v : Exact g₁ g₂) (sv : Surjective g₂)
    (bc₁ : IsBC σ i₁) (bc₂ : IsBC σ i₂) :
    IsBC σ i₃ := by
  let := σ.toAlgebra
  apply (iff_extend i₃).mpr
  exact LinearMap.bijective_of_surjective_of_bijective_of_right_exact
    (f₁.baseChange S) (f₂.baseChange S) g₁ g₂
    (extend i₁) (extend i₂) (extend i₃)
    (extend_square sq₁) (extend_square sq₂) (lTensor_exact S u su) v
    ((iff_extend i₁).mp bc₁).2 ((iff_extend i₂).mp bc₂)
    (LinearMap.baseChange_surjective S su) sv
theorem of_left_exact (hσ : σ.Flat)
    (sq₁ : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (sq₂ : ∀ x, g₂ (i₂ x) = i₃ (f₂ x))
    (u : Exact f₁ f₂) (iu : Injective f₁) (v : Exact g₁ g₂) (iv : Injective g₁)
    (bc₂ : IsBC σ i₂) (bc₃ : IsBC σ i₃) :
    IsBC σ i₁ := by
  let := σ.toAlgebra
  have : Module.Flat R S := hσ
  apply (iff_extend i₁).mpr
  exact LinearMap.bijective_of_bijective_of_injective_of_left_exact
    (f₁.baseChange S) (f₂.baseChange S) g₁ g₂
    (extend i₁) (extend i₂) (extend i₃)
    (extend_square sq₁) (extend_square sq₂) (Module.Flat.lTensor_exact S u) v
    ((iff_extend i₂).mp bc₂) ((iff_extend i₃).mp bc₃).1
    (Module.Flat.lTensor_preserves_injective_linearMap f₁ iu) iv
end
section
variable (f₁ : M₁ →ₗ[R] M₂) (f₂ : M₂ →ₗ[R] M₃)
variable (g₁ : N₁ →ₗ[S] N₂) (g₂ : N₂ →ₗ[S] N₃)
variable {i₁ : M₁ → N₁} {i₂ : M₂ → N₂} {i₃ : M₃ → N₃}
theorem map_exact_or
    (bc₁ : IsBC σ i₁) (bc₂ : IsBC σ i₂) (bc₃ : IsBC σ i₃)
    (sq₁ : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (sq₂ : ∀ x, g₂ (i₂ x) = i₃ (f₂ x))
    (u : Exact f₁ f₂) (h : Surjective f₂ ∨ σ.Flat) :
    Exact g₁ g₂ := by
  let := σ.toAlgebra
  apply (LinearMap.exact_iff_of_surjective_of_bijective_of_injective
    (f₁.baseChange S) (f₂.baseChange S) g₁ g₂
    (extend bc₁.linearMap) (extend bc₂.linearMap) (extend bc₃.linearMap)
    (extend_square sq₁) (extend_square sq₂)
    ((iff_extend bc₁.linearMap).mp bc₁).2
    ((iff_extend bc₂.linearMap).mp bc₂)
    ((iff_extend bc₃.linearMap).mp bc₃).1).mp
  rcases h with hs | hσ
  · exact lTensor_exact S u hs
  · have : Module.Flat R S := hσ
    exact Module.Flat.lTensor_exact S u
theorem map_surjective (bc₂ : IsBC σ i₂)
    (sq : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (h : Surjective f₁) :
    Surjective g₁ := by
  intro y
  induction y using bc₂.induction with
  | smul s x =>
    obtain ⟨x, rfl⟩ := h x
    exact ⟨s • i₁ x, by rw [map_smul, sq]⟩
  | add _ _ ih jh =>
    obtain ⟨a, rfl⟩ := ih
    obtain ⟨b, rfl⟩ := jh
    exact ⟨_, map_add g₁ a b⟩
theorem map_injective (bc₁ : IsBC σ i₁) (bc₂ : IsBC σ i₂)
    (sq : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (h : Injective f₁) (hσ : σ.Flat) :
    Injective g₁ := by
  let := σ.toAlgebra
  have : Module.Flat R S := hσ
  have sq' := extend_square (i₁ := bc₁.linearMap) (i₂ := bc₂.linearMap) (f₁ := f₁)
    (g₁ := g₁) sq
  intro x y hxy
  obtain ⟨x, rfl⟩ := ((iff_extend bc₁.linearMap).mp bc₁).2 x
  obtain ⟨y, rfl⟩ := ((iff_extend bc₁.linearMap).mp bc₁).2 y
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, sq'] at hxy
  apply congrArg
  exact Module.Flat.lTensor_preserves_injective_linearMap f₁ h
    (((iff_extend bc₂.linearMap).mp bc₂).1 hxy)
end
section Basis
variable {ι : Type*} {i : M₁ → N₁}
public def basis (h : IsBC σ i) (b : Module.Basis ι R M₁) : Module.Basis ι S N₁ :=
  letI := σ.toAlgebra
  (b.baseChange S).map (equiv (show IsBC (algebraMap R S) i from h))
@[simp] theorem basis_apply (h : IsBC σ i) (b : Module.Basis ι R M₁) (j : ι) :
    h.basis b j = i (b j) := by
  let := σ.toAlgebra
  have H : IsBC (algebraMap R S) i := h
  change (b.baseChange S).map H.equiv j = _
  simp
theorem of_basis (b : Module.Basis ι R M₁) (c : Module.Basis ι S N₁)
    (i : M₁ →ₛₗ[σ] N₁) (h : ∀ j, i (b j) = c j) : IsBC σ i := by
  let := σ.toAlgebra
  let e := (b.baseChange S).equiv c (Equiv.refl ι)
  have heq : extend i = e.toLinearMap := by
    apply (b.baseChange S).ext
    intro j
    have he : e.toLinearMap (b.baseChange S j) = c j := Module.Basis.equiv_apply _ _ _ _
    rw [he, Module.Basis.baseChange_apply, ← h]
    exact (tensor R S M₁).lift_apply i _
  apply (iff_extend i).mpr
  rw [heq]
  exact e.bijective
theorem finsupp (σ : R →+* S) (ι : Type*) :
    IsBC σ (Finsupp.mapRange (α := ι) σ (map_zero σ)) := by
  let f : R →ₛₗ[σ] S := (ringHom σ).linearMap
  apply of_basis Finsupp.basisSingleOne Finsupp.basisSingleOne (Finsupp.mapRange.linearMap f)
  intro j
  simp [f]
theorem span (h : IsBC σ i) (b : ι → M₁)
    (hb : Submodule.span R (Set.range b) = ⊤) :
    Submodule.span S (Set.range (fun j => i (b j))) = ⊤ := by
  let L := Submodule.span S (Set.range (fun j => i (b j)))
  have : (⊤ : Submodule R M₁) ≤ L.comap h.linearMap := by
    rw [← hb]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Submodule.mem_comap.mpr (Submodule.subset_span ⟨j, rfl⟩)
  apply top_unique
  rw [← h.span_range]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  exact this (show x ∈ (⊤ : Submodule R M₁) from trivial)
theorem finite [Module.Finite R M₁] (h : IsBC σ i) : Module.Finite S N₁ := by
  let := σ.toAlgebra
  have H : IsBC (algebraMap R S) i := h
  exact Module.Finite.equiv H.equiv
theorem flat [Module.Flat R M₁] (h : IsBC σ i) : Module.Flat S N₁ := by
  let := σ.toAlgebra
  have H : IsBC (algebraMap R S) i := h
  exact Module.Flat.of_linearEquiv H.equiv.symm
theorem pi [Finite ι] {M N : ι → Type*}
    [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)]
    [∀ j, AddCommGroup (N j)] [∀ j, Module S (N j)]
    {f : ∀ j, M j → N j} (h : ∀ j, IsBC σ (f j)) :
    IsBC σ (fun (x : ∀ j, M j) j => f j (x j)) := by
  classical
  let := Fintype.ofFinite ι
  let := σ.toAlgebra
  have H : ∀ j, IsBC (algebraMap R S) (f j) := h
  apply of_equiv ((piRight R S S M).trans (LinearEquiv.piCongrRight (fun j => (H j).equiv)))
  intro x
  ext j
  simp [piRight_apply]
theorem prod {i' : M₂ → N₂} (h : IsBC σ i) (h' : IsBC σ i') :
    IsBC σ (fun x : M₁ × M₂ => (i x.1, i' x.2)) := by
  let := σ.toAlgebra
  have H : IsBC (algebraMap R S) i := h
  have H' : IsBC (algebraMap R S) i' := h'
  apply of_equiv ((prodRight R S S M₁ M₂).trans (H.equiv.prodCongr H'.equiv))
  intro x
  simp
theorem of_subsingleton [Subsingleton M₁] [Subsingleton N₁] (σ : R →+* S) (i : M₁ → N₁) :
    IsBC σ i := by
  let := σ.toAlgebra
  exact of_equiv (LinearEquiv.ofBijective 0
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩)
    (fun _ => Subsingleton.elim _ _)
end Basis
end OAI.NumberTheory.Transcendence.IsBC
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.LinearAlgebra.SpanMap ===
section
section
noncomputable section
namespace Submodule
variable {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
variable {M : Type*} [AddCommMonoid M] [Module R M]
variable {N : Type*} [AddCommMonoid N] [Module S N]
variable {P : Type*} [AddCommMonoid P] [Module T P]
variable {σ : R →+* S} {τ : S →+* T}
public def spanMap (f : M →ₛₗ[σ] N) (p : Submodule R M) : Submodule S N :=
  span S (f '' p)
lemma mem_spanMap_of_mem (f : M →ₛₗ[σ] N) {p : Submodule R M} {x} (hx : x ∈ p) :
    f x ∈ p.spanMap f :=
  subset_span ⟨x, hx, rfl⟩
lemma spanMap_le_iff_le_comap {f : M →ₛₗ[σ] N} {p : Submodule R M} {q : Submodule S N} :
    p.spanMap f ≤ q ↔ p ≤ q.comap f :=
  span_le.trans Set.image_subset_iff
lemma gc_spanMap_comap (f : M →ₛₗ[σ] N) :
    GaloisConnection (spanMap f) (comap f) :=
  fun _ _ => spanMap_le_iff_le_comap
variable (f : M →ₛₗ[σ] N)
lemma spanMap_eq_map [RingHomSurjective σ] (p : Submodule R M) :
    p.spanMap f = p.map f :=
  eq_of_forall_ge_iff fun _ => by rw [spanMap_le_iff_le_comap, map_le_iff_le_comap]
lemma spanMap_id (p : Submodule R M) : p.spanMap LinearMap.id = p := by
  rw [spanMap_eq_map, map_id]
lemma spanMap_mono : Monotone (spanMap f) :=
  (gc_spanMap_comap f).monotone_l
@[simp]
lemma spanMap_bot : spanMap f ⊥ = ⊥ :=
  (gc_spanMap_comap f).l_bot
lemma spanMap_sup (p q : Submodule R M) :
    (p ⊔ q).spanMap f = p.spanMap f ⊔ q.spanMap f :=
  (gc_spanMap_comap f).l_sup
lemma spanMap_iSup {ι : Sort*} (p : ι → Submodule R M) :
    (⨆ i, p i).spanMap f = ⨆ i, (p i).spanMap f :=
  (gc_spanMap_comap f).l_iSup
lemma spanMap_top :
    spanMap f ⊤ = span S (Set.range f) := by
  exact congrArg (span S) (Set.image_univ (f := f))
lemma spanMap_span (s : Set M) :
    (span R s).spanMap f = span S (f '' s) :=
  eq_of_forall_ge_iff fun _ => by
    rw [spanMap_le_iff_le_comap, span_le, span_le, Set.image_subset_iff]; rfl
lemma spanMap_span_range {ι : Sort*} (v : ι → M) :
    (span R (Set.range v)).spanMap f = span S (Set.range (f ∘ v)) := by
  rw [spanMap_span, Set.range_comp]
lemma spanMap_spanMap {ρ : R →+* T} [RingHomCompTriple σ τ ρ] (g : N →ₛₗ[τ] P)
    (p : Submodule R M) :
    (p.spanMap f).spanMap g = p.spanMap (g.comp f) :=
  eq_of_forall_ge_iff fun _ => by
    rw [spanMap_le_iff_le_comap, spanMap_le_iff_le_comap, spanMap_le_iff_le_comap]
    rfl
variable {f}
lemma spanMap_map
    {M' : Type*} [AddCommMonoid M'] [Module R M']
    {N' : Type*} [AddCommMonoid N'] [Module S N']
    {g : M' →ₛₗ[σ] N'} {a : M →ₗ[R] M'} {a' : N →ₗ[S] N'}
    (hs : ∀ x, a' (f x) = g (a x)) (p : Submodule R M) :
    (p.map a).spanMap g = (p.spanMap f).map a' := by
  rw [← spanMap_eq_map, ← spanMap_eq_map a', spanMap_spanMap, spanMap_spanMap]
  rw [show a'.comp f = g.comp a from LinearMap.ext hs]
end Submodule
namespace OAI.NumberTheory.Transcendence.IsBC
open Function Submodule
open scoped TensorProduct
section
variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable {M : Type*} [AddCommMonoid M] [Module R M]
variable {N : Type*} [AddCommMonoid N] [Module S N]
variable {σ : R →+* S} {f : M →ₛₗ[σ] N}
lemma spanMap_top (h : IsBC σ f) :
    Submodule.spanMap f ⊤ = ⊤ := by
  rw [Submodule.spanMap_top, h.span_range]
variable [Algebra R S] {f : M → N}
lemma _root_.Submodule.baseChange_eq_spanMap (p : Submodule R M) :
    p.baseChange S = p.spanMap (IsBC.tensor R S M).linearMap :=
  baseChange_eq_span S p
lemma map_baseChange (h : IsBC (algebraMap R S) f) (p : Submodule R M) :
    (p.baseChange S).map h.equiv.toLinearMap = p.spanMap h.linearMap := by
  rw [baseChange_eq_spanMap, ← spanMap_eq_map, spanMap_spanMap]
  congr 1
  exact LinearMap.ext h.equiv_apply
public def extract (h : IsBC (algebraMap R S) f) (l : S →ₗ[R] R) : N →+ M :=
  let g := (TensorProduct.lid R M).toLinearMap.comp (l.rTensor M)
  g.toAddMonoidHom.comp h.equiv.symm.toLinearMap.toAddMonoidHom
lemma extract_smul_apply (h : IsBC (algebraMap R S) f) (l : S →ₗ[R] R) (s : S) (x : M) :
    h.extract l (s • f x) = l s • x := by
  change (TensorProduct.lid R M) ((l.rTensor M) (h.equiv.symm (s • f x))) = _
  rw [← h.equiv_tmul, LinearEquiv.symm_apply_apply]
  rfl
lemma extract_apply_apply (h : IsBC (algebraMap R S) f) (l : S →ₗ[R] R) (x : M) :
    h.extract l (f x) = l 1 • x := by
  simpa only [one_smul] using h.extract_smul_apply l 1 x
lemma sum_extract (h : IsBC (algebraMap R S) f)
    {ι : Type*} (b : Module.Basis ι R S) (y : N) :
    ∃ t : Finset ι, ∀ u : Finset ι, t ⊆ u →
      (∑ i ∈ u, b i • f (h.extract (b.coord i) y)) = y := by
  classical
  induction y using h.induction with
  | smul s x =>
    refine ⟨(b.repr s).support, fun u hu => ?_⟩
    simp only [extract_smul_apply, h.map_smul, smul_smul, ← Algebra.commutes,
      ← Algebra.smul_def,
      ← Finset.sum_smul]
    have hs : (∑ i ∈ (b.repr s).support, (b.coord i s) • b i) = s :=
      b.linearCombination_repr s
    rw [← Finset.sum_subset hu, hs]
    intro i _ hi
    change (b.repr s i) • b i = 0
    rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
  | add y z ih jh =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨t', ht'⟩ := jh
    refine ⟨t ∪ t', fun u hu => ?_⟩
    obtain ⟨h₁, h₂⟩ := Finset.union_subset_iff.mp hu
    simp only [_root_.map_add, h.map_add, smul_add, Finset.sum_add_distrib, ht u h₁, ht' u h₂]
lemma extract_natural (h : IsBC (algebraMap R S) f)
    {M' : Type*} [AddCommMonoid M'] [Module R M']
    {N' : Type*} [AddCommMonoid N'] [Module S N']
    {g : M' → N'} (h' : IsBC (algebraMap R S) g)
    {a : M →ₗ[R] M'} {a' : N →ₗ[S] N'} (hs : ∀ x, a' (f x) = g (a x))
    (l : S →ₗ[R] R) (y : N) :
    h'.extract l (a' y) = a (h.extract l y) := by
  induction y using h.induction with
  | smul s x => rw [_root_.map_smul, hs, extract_smul_apply, extract_smul_apply,
      _root_.map_smul]
  | add _ _ ih jh => simp only [_root_.map_add, ih, jh]
variable {f : M →ₛₗ[algebraMap R S] N}
lemma extract_mem (h : IsBC (algebraMap R S) f)
    {p : Submodule R M} {y : N} (hy : y ∈ p.spanMap f)
    (l : S →ₗ[R] R) :
    h.extract l y ∈ p := by
  suffices ∀ s : S, h.extract l (s • y) ∈ p from (one_smul S y ▸ this 1)
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    intro s
    rw [extract_smul_apply]
    exact p.smul_mem _ hx
  | zero => simp
  | add _ _ _ _ ih jh =>
    intro s
    rw [smul_add, _root_.map_add]
    exact p.add_mem (ih s) (jh s)
  | smul _ _ _ ih =>
    intro s
    rw [smul_smul]
    exact ih _
lemma mem_spanMap_iff [Module.Free R S] (h : IsBC (algebraMap R S) f)
    {p : Submodule R M} {y : N} :
    y ∈ p.spanMap f ↔ ∀ l : S →ₗ[R] R, h.extract l y ∈ p := by
  refine ⟨fun hy => h.extract_mem hy, fun hx => ?_⟩
  obtain ⟨t, ht⟩ := h.sum_extract (Module.Free.chooseBasis R S) y
  rw [← ht t le_rfl]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (mem_spanMap_of_mem _ (hx _))
end
section
variable {K L : Type*} [Field K] [Field L]
variable {M : Type*} [AddCommGroup M] [Module K M]
variable {N : Type*} [AddCommGroup N] [Module L N]
variable {σ : K →+* L} {f : M →ₛₗ[σ] N}
lemma apply_mem_spanMap_iff (h : IsBC σ f) {p : Submodule K M} {x : M} :
    f x ∈ p.spanMap f ↔ x ∈ p := by
  refine ⟨fun hx => ?_, mem_spanMap_of_mem f⟩
  let := σ.toAlgebra
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  have ex := h.extract_mem hx l
  rwa [extract_apply_apply, hl, one_smul] at ex
lemma comap_spanMap (h : IsBC σ f) (p : Submodule K M) :
    (p.spanMap f).comap f = p := by
  ext; rw [mem_comap, h.apply_mem_spanMap_iff]
lemma spanMap_injective (h : IsBC σ f) : Injective (spanMap f) :=
  LeftInverse.injective h.comap_spanMap
lemma spanMap_le_spanMap_iff (h : IsBC σ f) {p q : Submodule K M} :
    p.spanMap f ≤ q.spanMap f ↔ p ≤ q := by
  rw [spanMap_le_iff_le_comap, h.comap_spanMap]
lemma field_injective {f : M → N} (h : IsBC σ f) : Injective f := by
  have h' : IsBC σ h.linearMap := h
  rw [show f = (h.linearMap : M → N) from rfl, injective_iff_map_eq_zero]
  intro x hx
  rw [← mem_bot K, ← h'.apply_mem_spanMap_iff, hx]
  exact Submodule.zero_mem _
lemma spanMap_inf (h : IsBC σ f) (p q : Submodule K M) :
    (p ⊓ q).spanMap f = p.spanMap f ⊓ q.spanMap f := by
  let := σ.toAlgebra
  ext
  simp only [h.mem_spanMap_iff, mem_inf, forall_and]
lemma spanMap_iInf (h : IsBC σ f) {ι : Sort*} (p : ι → Submodule K M) :
    (⨅ i, p i).spanMap f = ⨅ i, (p i).spanMap f := by
  let := σ.toAlgebra
  ext
  simp only [h.mem_spanMap_iff, mem_iInf]
  exact forall_comm
variable {M' : Type*} [AddCommGroup M'] [Module K M']
variable {N' : Type*} [AddCommGroup N'] [Module L N']
variable {g : M' →ₛₗ[σ] N'}
variable {a : M →ₗ[K] M'} {a' : N →ₗ[L] N'}
lemma spanMap_comap (h : IsBC σ f) (h' : IsBC σ g)
    (hs : ∀ x, a' (f x) = g (a x)) (p : Submodule K M') :
    (p.comap a).spanMap f = (p.spanMap g).comap a' := by
  let := σ.toAlgebra
  ext
  simp only [h.mem_spanMap_iff, h'.mem_spanMap_iff, mem_comap,
    h.extract_natural h' hs]
lemma spanMap_range (h : IsBC σ f)
    (hs : ∀ x, a' (f x) = g (a x)) :
    (LinearMap.range a).spanMap g = LinearMap.range a' := by
  rw [← Submodule.map_top, spanMap_map hs, h.spanMap_top, Submodule.map_top]
lemma spanMap_ker (h : IsBC σ f) (h' : IsBC σ g)
    (hs : ∀ x, a' (f x) = g (a x)) :
    (LinearMap.ker a).spanMap f = LinearMap.ker a' := by
  rw [← comap_bot, h.spanMap_comap h' hs, spanMap_bot, comap_bot]
lemma restrict_iff_spanMap (h : IsBC σ f) {p : Submodule K M} {q : Submodule L N}
    (hf : ∀ x ∈ p, f x ∈ q) :
    IsBC σ (f.restrict hf) ↔ p.spanMap f = q := by
  constructor
  · intro h'
    simpa only [range_subtype] using
      h'.spanMap_range (g := f) (a := p.subtype) (a' := q.subtype) (fun _ => rfl)
  rintro rfl
  obtain ⟨r, hr⟩ := LinearMap.exists_extend (LinearMap.id (R := K) (M := p))
  apply of_lift_unique
  intro P _ _ g
  let u := (h.lift (g.comp r)).comp (p.spanMap f).subtype
  have hu (x : p) : u (f.restrict hf x) = g x := by
    change h.lift (g.comp r) (f x) = _
    rw [lift_apply]
    change g ((r.comp p.subtype) x) = _
    rw [hr]
    rfl
  refine ⟨u, hu, fun v hv => ?_⟩
  ext ⟨x, hx⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    exact (hv ⟨x, hx⟩).trans (hu ⟨x, hx⟩).symm
  | zero => exact (_root_.map_zero v).trans (_root_.map_zero u).symm
  | add x y hx hy ih jh =>
    change v (⟨x, hx⟩ + ⟨y, hy⟩) = u (⟨x, hx⟩ + ⟨y, hy⟩)
    simp [ih, jh]
  | smul s x hx ih =>
    change v (s • ⟨x, hx⟩) = u (s • ⟨x, hx⟩)
    simp [ih]
lemma restrict_spanMap (h : IsBC σ f) (p : Submodule K M) :
    IsBC σ (f.restrict (p := p) (fun _ => mem_spanMap_of_mem f)) :=
  (h.restrict_iff_spanMap _).mpr rfl
lemma apply_mem_span_image_iff {f : M → N} (h : IsBC σ f) {x} {s : Set M} :
    f x ∈ Submodule.span L (f '' s) ↔ x ∈ Submodule.span K s := by
  rw [show f = (h.linearMap : M → N) from rfl, ← spanMap_span]
  exact (show IsBC σ h.linearMap from h).apply_mem_spanMap_iff
lemma linearIndependent_comp_iff {f : M → N} (h : IsBC σ f)
    {ι : Type*} (v : ι → M) :
    LinearIndependent L (f ∘ v) ↔ LinearIndependent K v := by
  rw [linearIndependent_iff_notMem_span, linearIndependent_iff_notMem_span]
  refine forall_congr' fun i => not_congr ?_
  rw [Set.image_comp, comp_apply, h.apply_mem_span_image_iff]
lemma map_injective_iff (h : IsBC σ f) (h' : IsBC σ g)
    (hs : ∀ x, a' (f x) = g (a x)) :
    Injective a' ↔ Injective a := by
  rw [← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot, ← h.spanMap_injective.eq_iff,
    h.spanMap_ker h' hs, spanMap_bot]
lemma map_surjective_iff (h : IsBC σ f) (h' : IsBC σ g)
    (hs : ∀ x, a' (f x) = g (a x)) :
    Surjective a' ↔ Surjective a := by
  rw [← LinearMap.range_eq_top, ← LinearMap.range_eq_top, ← h'.spanMap_injective.eq_iff,
    h.spanMap_range hs, h'.spanMap_top]
end
end OAI.NumberTheory.Transcendence.IsBC
end
end
end


-- === MOD: OAI.NumberTheory.Transcendence.Curves.Cover.Frame ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Polynomial Module
variable {k : Type} [Field k] [CharZero k] {L : Line k} {A : Cover L}
  {a : A} {n : ℤ}
open LaurentSeries
lemma cancel_order {K : Type} [Field K] {s t : K⸨X⸩} (hs : s ≠ 0)
    {n m : ℤ} (h : HasOrder (s*t) n) (h' : s.order + m ≤ n) :
    HasOrder t m := by
  by_cases ht : t = 0
  · simp [ht, hasOrder_zero]
  rw [hasOrder_iff_of_ne_zero ht]
  rw [hasOrder_iff_of_ne_zero (mul_ne_zero hs ht), HahnSeries.order_mul hs ht] at h
  exact le_of_add_le_add_left (h'.trans h)
theorem reg_of_smul {f : k[X]} (hne : f ≠ 0) (hf : IsCoprime f L.d)
    (ha : f • a ∈ A.reg) : a ∈ A.reg := by
  let ι := algebraMap k (AlgebraicClosure k)
  refine reg_of_branch (ι := ι) (IsAlgClosed.splits _) fun y hy => ?_
  obtain ⟨e,h⟩ := A.exists_unwinds ι (some y)
  refine ⟨e,h,fun p => ?_⟩
  have hz : f.eval₂ ι y ≠ 0 := by
    have hh : IsCoprime (f.eval₂ ι y) (L.d.eval₂ ι y) := hf.map (eval₂RingHom ι y)
    rw [hy, isCoprime_zero_right] at hh
    exact hh.ne_zero
  have ho := p.hasOrder_some ha
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul] at ho
  refine cancel_order (mt (L.subst_poly_eq_zero ..).mp hne) ho ?_
  rw [Line.order_subst_some, rootMultiplicity_eq_zero (by simpa [IsRoot, eval_map] using hz)]
  simp
omit [CharZero k] in
theorem smul_W_iff {f : k[X]} (hf : f ≠ 0) (ha : a ∈ A.reg) :
    f • a ∈ A.W n ↔ a ∈ A.W (n - f.natDegree) := by
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R]
  constructor
  · intro h
    refine mem_W_iff.mpr ⟨ha, fun K _ ι e p => ?_⟩
    have ho := p.hasOrder_none h
    rw [Branch.smul] at ho
    exact cancel_order (mt (L.subst_poly_eq_zero ..).mp hf) ho
      (by rw [Line.order_subst_none]; exact le_of_eq (by ring))
  · intro h
    simpa using smul_mem_W ((L.algebraMap_mem_Bdd (p := f)).mpr (fun _ => le_rfl)) h
theorem smul_coprime_W_iff {f : k[X]} (hne : f ≠ 0) (hf : IsCoprime f L.d) :
    f • a ∈ A.W n ↔ a ∈ A.W (n - f.natDegree) :=
  ⟨fun h => (smul_W_iff hne (reg_of_smul hne hf h.1)).mp h,
   fun h => (smul_W_iff hne h.1).mpr h⟩
theorem X_sub_C_W_iff {x : k} (hx : L.d.eval x ≠ 0) :
    (X - C x) • a ∈ A.W n ↔ a ∈ A.W (n-1) := by
  rw [smul_coprime_W_iff (X_sub_C_ne_zero _)
      ((irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp hx)),
    natDegree_X_sub_C, Int.ofNat_one]
variable {I : Type}
section
variable (b : Basis I L.R A) (wt : I → ℕ)
  (hb : ∀ i, b i ∈ A.W (wt i))
  (h : ∀ n (a : A), a ∈ A.W n → ∀ i, b.repr a i ∈ L.Bdd (n-wt i))
public def Frame.ofBasis : A.Frame I where
  toBasis := b
  wt := wt
  mem_reg_iff := by
    let := Module.Finite.finite_basis b
    let := Fintype.ofFinite I
    intro a
    constructor
    · intro ha i
      obtain ⟨n,hn⟩ := reg_iff_exists_W.mp ha
      exact ⟨_,L.algebraMap_poly (h _ a hn i)⟩
    · intro ha
      rw [← b.sum_repr a]
      refine A.reg.sum_mem fun i _ => ?_
      obtain ⟨p,hp⟩ := ha i
      rw [← hp, IsScalarTower.algebraMap_smul]
      exact A.reg.smul_mem (hb i).1 _
  mem_W_iff := by
    let := Module.Finite.finite_basis b
    let := Fintype.ofFinite I
    intro a n
    refine ⟨h _ _, fun ha => ?_⟩
    rw [← b.sum_repr a]
    exact (A.W n).sum_mem fun i _ => by simpa using smul_mem_W (ha i) (hb i)
@[simp] theorem Frame.ofBasis_toBasis : (Frame.ofBasis b wt hb h).toBasis = b := rfl
@[simp] theorem Frame.ofBasis_wt : (Frame.ofBasis b wt hb h).wt = wt := rfl
end
variable [Fintype I]
theorem frame_of_generation (g : I → A) (wt : I → ℕ)
    (hcard : Fintype.card I = A.deg)
    (hg : ∀ i, g i ∈ A.W (wt i))
    (h : ∀ n (a : A), a ∈ A.W n →
      ∃ c : I → L.R, (∀ i, c i ∈ L.Bdd (n-wt i)) ∧ ∑ i, c i • g i = a) :
    ∃ F : A.Frame I, (∀ i, F i = g i) ∧ F.wt = wt := by
  have hs : ⊤ ≤ Submodule.span L.R (Set.range g) := by
    intro a _
    obtain ⟨m,ha⟩ := exists_d_pow_smul_reg a
    obtain ⟨n,hn⟩ := reg_iff_exists_W.mp ha
    obtain ⟨c,_,hc⟩ := h _ _ hn
    rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, _root_.map_pow] at hc
    rw [← Submodule.smul_mem_iff_of_isUnit _ (L.d_unit.pow m), ← hc]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  let b := basisOfTopLeSpanOfCardEqFinrank g hs hcard
  have hb : ⇑b = g := coe_basisOfTopLeSpanOfCardEqFinrank ..
  rw [← hb] at hg h ⊢
  refine ⟨Frame.ofBasis b wt hg ?_, fun _ => rfl, rfl⟩
  intro n a ha i
  obtain ⟨c,hc,rfl⟩ := h n a ha
  classical
  simpa [Finsupp.single_apply] using hc i
theorem frame_of_specialization {x : k} (hx : L.d.eval x ≠ 0)
    (g : I → A) (wt : I → ℕ)
    (hcard : Fintype.card I = A.deg)
    (hg : ∀ i, g i ∈ A.W (wt i))
    (h : ∀ (n : ℕ) (a : A), a ∈ A.W n →
      ∃ c : I → k, (∀ i, n < wt i → c i = 0) ∧
        ∃ b : A, a - ∑ i, c i • g i = (X - C x) • b) :
    ∃ F : A.Frame I, (∀ i, F i = g i) ∧ F.wt = wt := by
  refine frame_of_generation g wt hcard hg ?_
  intro n
  induction n using (measure (fun n : ℤ => (n+1).toNat)).wf.induction with
  | h n ih =>
    intro a ha
    rcases lt_or_ge n 0 with hn|hn
    · rw [A.W_neg hn, Submodule.mem_bot] at ha
      exact ⟨0, by simp [ha]⟩
    lift n to ℕ using hn
    obtain ⟨c,hc,b,hb⟩ := h n a ha
    have hb' : b ∈ A.W ((n:ℤ)-1) := by
      rw [← X_sub_C_W_iff hx, ← hb]
      refine (A.W n).sub_mem ha ((A.W n).sum_mem fun i _ => ?_)
      rcases le_or_gt (wt i) n with hi|hi
      · exact (A.W n).smul_mem _ (A.W_mono (Int.ofNat_le.mpr hi) (hg i))
      · simp [hc i hi]
    have lt : ((n:ℤ)-1+1).toNat < ((n:ℤ)+1).toNat := by omega
    obtain ⟨d,hd,hd'⟩ := ih ((n:ℤ)-1) lt b hb'
    refine ⟨fun i => algebraMap k[X] L.R (X-C x) * d i + algebraMap k L.R (c i), fun i => ?_, ?_⟩
    · apply Submodule.add_mem
      · have hf : algebraMap k[X] L.R (X-C x) ∈ L.Bdd 1 := by simp [-map_sub]
        convert L.mul_mem_Bdd hf (hd i) using 2
        omega
      · rcases le_or_gt (wt i) n with hi|hi
        · rw [IsScalarTower.algebraMap_apply k k[X] L.R, Polynomial.algebraMap_eq]
          simp [hi]
        · simp [hc i hi]
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, IsScalarTower.algebraMap_smul]
      rw [← Finset.smul_sum, hd', ← hb, sub_add_cancel]
end OAI.NumberTheory.Transcendence.Curves.Cover
namespace OAI.NumberTheory.Transcendence
open Module
variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [Fintype I]
theorem exists_basis_weighted (s : ℕ → Set V)
    (hs : Submodule.span k (⋃ n, s n) = ⊤)
    (hI : Fintype.card I = finrank k V) :
    ∃ (b : Basis I k V) (w : I → ℕ), (∀ i, b i ∈ s (w i)) ∧
      ∀ n, ∀ x ∈ s n, ∀ i, n < w i → b.repr x i = 0 := by
  classical
  have hex : ∃ N, ∃ (b : Basis I k V) (w : I → ℕ),
      (∀ i, b i ∈ s (w i)) ∧ ∑ i, w i = N := by
    obtain ⟨t,ht,hsp,hli⟩ := exists_linearIndependent k (⋃ n, s n)
    let b := Basis.mk hli (by rw [Subtype.range_coe, hsp, hs])
    let := Module.Finite.finite_basis b
    let := Fintype.ofFinite t
    let e : I ≃ t := Fintype.equivOfCardEq (hI.trans (finrank_eq_card_basis b))
    choose w hw using fun i => Set.mem_iUnion.mp (ht (e i).property)
    exact ⟨_,b.reindex e.symm,w, by simpa [b], rfl⟩
  obtain ⟨b,w,hb,hw⟩ := Nat.find_spec hex
  refine ⟨b,w,hb,fun n x hx i hi => ?_⟩
  by_contra hne
  have : Nonempty I := ⟨i⟩
  have hli := b.linearIndependent.update i x
    ⟨1, one_mem _, b.repr x, mem_nonZeroDivisors_of_ne_zero hne, by simp⟩
  have hlt : ∑ j, Function.update w i n j < ∑ j, w j := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, by simpa⟩
    by_cases hj : j = i
    · simpa [hj] using hi.le
    · simp [hj]
  rw [hw] at hlt
  refine Nat.find_min hex hlt ⟨Basis.mk hli
    (hli.span_eq_top_of_card_eq_finrank hI).ge, Function.update w i n, fun j => ?_, rfl⟩
  by_cases hj : j = i
  · simpa [hj]
  · simpa [hj] using hb j
end OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Polynomial Module
variable {k : Type} [Field k] {L : Line k} (A : Cover L)
namespace Eval
variable {x : k} (hx : L.d.eval x ≠ 0)
public def point : Sol (RingHom.id k) L.R :=
  L.eval _ _ hx.isUnit
theorem point_poly (f : k[X]) :
    point hx (algebraMap k[X] L.R f) = f.eval x := by
  erw [point, Line.sol_poly, Line.eval_t]
  rfl
theorem dvd_of_point {r : L.R} (h : point hx r = 0) :
    algebraMap k[X] L.R (X - C x) ∣ r := by
  obtain ⟨n,f,hf⟩ := IsLocalization.Away.surj L.d r
  have hd : X - C x ∣ f :=
    dvd_iff_isRoot.mpr (by rw [IsRoot, ← point_poly hx, ← hf, _root_.map_mul, h, zero_mul])
  rw [← (L.d_unit.pow n).dvd_mul_right, hf]
  exact _root_.map_dvd _ hd
public def eval : A →ₗ[k] (Fin A.deg → k) where
  toFun a i := point hx (A.basis.repr a i)
  map_add' a b := funext fun i => by simp
  map_smul' r a := funext fun i => by
    simp only [← IsScalarTower.algebraMap_smul (R := k) L.R r a, map_smul,
      Finsupp.smul_apply, smul_eq_mul]
    simp
theorem eval_poly_smul (f : k[X]) (a : A) :
    eval A hx (f • a) = f.eval x • eval A hx a := by
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R]
  funext i
  change point hx (A.basis.repr (_ • a) i) = _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, _root_.map_mul, point_poly]
  rfl
theorem surj : Function.Surjective (eval A hx) := by
  intro v
  exact ⟨∑ i, algebraMap k L.R (v i) • A.basis i, funext fun j => by
    change point hx (A.basis.repr (∑ i, algebraMap k L.R (v i) • A.basis i) j) = _
    simp only [map_sum, map_smul, Basis.repr_self, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    simp [Finsupp.single_apply, apply_ite (point hx)]⟩
theorem kernel {a : A} (h : eval A hx a = 0) :
    ∃ b : A, a = (X - C x) • b := by
  choose r hr using fun i => dvd_of_point hx (r := A.basis.repr a i) (congrFun h i)
  exact ⟨∑ i, r i • A.basis i, by
    rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Finset.smul_sum]
    simp_rw [← mul_smul, ← hr]
    rw [Basis.sum_repr]⟩
variable [CharZero k]
theorem exists_lift (v : Fin A.deg → k) :
    ∃ n : ℕ, ∃ a ∈ A.W n, eval A hx a = v := by
  obtain ⟨a,ha⟩ := surj A hx v
  obtain ⟨m,hm⟩ := exists_d_pow_smul_reg a
  obtain ⟨n,hn⟩ := reg_iff_exists_W.mp hm
  exact ⟨n,_, (A.W n).smul_mem ((L.d.eval x)^m)⁻¹ hn, by
    rw [map_smul, eval_poly_smul, ha, eval_pow, inv_smul_smul₀ (pow_ne_zero _ hx)]⟩
end Eval
variable [CharZero k]
theorem exists_frame_mem (s : ℕ → Set A)
    (hs : ∀ n : ℕ, Submodule.span k (s n) = A.W n) :
    ∃ F : A.Frame (Fin A.deg), ∀ i, F i ∈ s (F.wt i) := by
  obtain ⟨x,hx⟩ : ∃ x, L.d.eval x ≠ 0 := by
    by_contra! h
    have : Infinite k := Infinite.of_injective _ Nat.cast_injective
    exact L.ne (Polynomial.funext fun x => by simp [h])
  let E := Eval.eval A hx
  have hall : Submodule.span k (⋃ n, E '' s n) = ⊤ := by
    refine top_unique fun v _ => ?_
    obtain ⟨n,a,ha,rfl⟩ := Eval.exists_lift A hx v
    apply Submodule.span_mono (Set.subset_iUnion _ n)
    rw [← Submodule.map_span, hs]
    exact ⟨a,ha,rfl⟩
  obtain ⟨b,w,hb,hmin⟩ := exists_basis_weighted (I := Fin A.deg) _ hall (by simp)
  choose g hg hg' using hb
  have hw (i) : g i ∈ A.W (w i) := by
    rw [← hs]
    exact Submodule.subset_span (hg i)
  obtain ⟨F,hF,hwt⟩ := frame_of_specialization hx g w (by simp) hw (by
    intro n a ha
    refine ⟨b.repr (E a), fun i hi => ?_, Eval.kernel A hx ?_⟩
    · have hk : A.W n ≤ LinearMap.ker (b.coord i ∘ₗ E) := by
        rw [← hs, Submodule.span_le]
        exact fun y hy => hmin n (E y) ⟨y,hy,rfl⟩ i hi
      exact hk ha
    · change E _ = _
      simp [hg'])
  exact ⟨F,by simpa only [hF,hwt]⟩
theorem exists_frame : Nonempty (A.Frame (Fin A.deg)) :=
  (A.exists_frame_mem (fun n => A.W n) (by simp)).nonempty
public def frame : A.Frame (Fin A.deg) := A.exists_frame.some
theorem finite_W (n : ℤ) : Module.Finite k (A.W n) :=
  A.frame.finite_W n
theorem finrank_W_le (n : ℤ) :
    finrank k (A.W n) ≤ (n+1).toNat * A.deg := by
  rw [A.frame.finrank_W n, mul_comm]
  exact (Finset.sum_le_sum (g := fun _ => (n+1).toNat) fun i _ => by omega).trans_eq
    (by simp)
end OAI.NumberTheory.Transcendence.Curves.Cover
namespace OAI.NumberTheory.Transcendence
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {I : Type*}
theorem exists_basis_pivot (f : I → Dual K V)
    (h : ∀ x : V, (∀ i, f i x = 0) → x = 0) :
    ∃ (b : Basis (Fin (finrank K V)) K V) (p : Fin (finrank K V) → I),
      ∀ x j, b.repr x j = f (p j) x := by
  have hbot : (Submodule.span K (Set.range f)).dualCoannihilator = ⊥ := by
    refine le_bot_iff.mp fun x hx => h x fun i =>
      (Submodule.mem_dualCoannihilator x).mp hx _ (Submodule.subset_span ⟨i,rfl⟩)
  have htop : Submodule.span K (Set.range f) = ⊤ := by
    have := congrArg Submodule.dualAnnihilator hbot
    rwa [Subspace.dualCoannihilator_dualAnnihilator_eq, Submodule.dualAnnihilator_bot] at this
  obtain ⟨d,w,hd,-⟩ := exists_basis_weighted (k := K) (I := Fin (finrank K V))
    (fun _ => Set.range f) (by simpa [Set.iUnion_const]) (by simp [Subspace.dual_finrank_eq])
  choose p hp using hd
  refine ⟨d.dualBasis.map (evalEquiv K V).symm,p,fun x j => ?_⟩
  rw [Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply, Basis.dualBasis_repr, hp]
  rfl
theorem span_fixed_coordinates {S : Type*} (g : S → K →+* K)
    (f : I → Dual K V) (h : ∀ x : V, (∀ i, f i x = 0) → x = 0)
    (hg : ∀ s x, ∃ y, ∀ i, g s (f i x) = f i y) :
    Submodule.span K {x | ∀ s i, g s (f i x) = f i x} = ⊤ := by
  obtain ⟨b,p,hp⟩ := exists_basis_pivot f h
  apply top_unique
  rw [← b.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨j,rfl⟩ s i
  obtain ⟨y,hy⟩ := hg s (b j)
  have : y = b j := by
    apply b.repr.injective
    ext l
    rw [hp y, ← hy, ← hp]
    simp [Finsupp.single_apply]
  rw [hy,this]
end OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Transcendence
open scoped TensorProduct
variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra S B] {σ : R →+* S} {f : A →+* B}
theorem IsChange.isBC (h : IsChange σ f) : IsBC σ f := by
  let := σ.toAlgebra
  change IsChange (algebraMap R S) f at h
  exact .of_equiv h.tensorEquiv.toLinearEquiv (by simp)
theorem IsBC.isChange (h : IsBC σ f) : IsChange σ f := by
  let := σ.toAlgebra
  change IsBC (algebraMap R S) f at h
  have hm (x y : S ⊗[R] A) : h.equiv (x*y) = h.equiv x * h.equiv y := by
    induction x with
    | zero => simp
    | add => simp [add_mul, *]
    | tmul s a =>
      induction y with
      | zero => simp
      | add => simp [mul_add, *]
      | tmul => simp [Algebra.smul_def, mul_mul_mul_comm]
  let e : S ⊗[R] A ≃ₐ[S] B := AlgEquiv.ofLinearEquiv h.equiv
    (show h.equiv (1 ⊗ₜ[R] 1) = 1 by simp) hm
  exact .of_tensorEquiv e h.equiv_apply
end OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Transcendence.Curves
open Module Polynomial
variable {k K E : Type} [Field k] [Field K] [Field E]
  {L : Line k} {M : Line K} {N : Line E}
  {σ : k →+* K} {τ : k →+* E}
theorem Line.Change.of_factor
    (u : Change σ L M) (v : Change τ L N)
    (ρ : K →+* E) (h : ρ.comp σ = τ) :
    Change ρ M N :=
  ⟨by rw [u.d, Polynomial.map_map, h, v.d]⟩
namespace Cover.Change
variable {A : Cover L} {B : Cover M} {D : Cover N}
  (u : Change σ A B)
public def ofFactor (v : Change τ A D) (ρ : K →+* E) (h : ρ.comp σ = τ) :
    Change ρ B D :=
  let g := B.changeTo (u.line.of_factor v.line ρ h)
  (ofEquiv (((g.comp u).ofEq h).compare v)).comp g
@[simp] theorem ofFactor_apply (v : Change τ A D) (ρ : K →+* E) (h) (a : A) :
    u.ofFactor v ρ h (u a) = v a :=
  compare_apply ..
public def kBasis {I : Type*} (b : Basis I k A) : Basis I K B := u.isChange.basis b
@[simp] theorem kBasis_apply {I : Type*} (b : Basis I k A) (i : I) :
    u.kBasis b i = u (b i) := u.isChange.basis_apply ..
theorem kBasis_repr {I : Type*} (b : Basis I k A) (a : A) (i : I) :
    (u.kBasis b).repr (u a) i = σ (b.repr a i) := u.isChange.basis_repr ..
theorem ofFactor_repr {I : Type*} (b : Basis I k A)
    (v : Change τ A D) (ρ : K →+* E) (h) (z : B) (i : I) :
    (v.kBasis b).repr (u.ofFactor v ρ h z) i = ρ ((u.kBasis b).repr z i) := by
  have he : (u.ofFactor v ρ h).kBasis (u.kBasis b) = v.kBasis b :=
    DFunLike.ext _ _ (by simp)
  rw [← he, kBasis_repr]
theorem mem_range_iff {I : Type*} (b : Basis I k A) (z : B) :
    z ∈ Set.range u ↔ ∀ i, (u.kBasis b).repr z i ∈ Set.range σ := by
  constructor
  · rintro ⟨a,rfl⟩ i; exact ⟨_,(u.kBasis_repr b a i).symm⟩
  · intro h
    choose c hc using h
    let d := (u.kBasis b).repr z
    refine ⟨∑ i ∈ d.support, c i • b i, ?_⟩
    simp only [map_sum, u.smul, hc, ← u.kBasis_apply]
    exact (u.kBasis b).linearCombination_repr z
variable [CharZero k] (n : ℤ)
theorem span_W_of_closed [IsAlgClosed K] :
    Submodule.span K (u '' (A.W n : Set A)) = B.W n := by
  let := σ.toAlgebra
  have := charZero_of_injective_ringHom σ.injective
  have := B.finite_W n
  let b := Basis.ofVectorSpace k A
  let c := u.kBasis b
  let g (s : K ≃ₐ[k] K) : K →+* K := s.toAlgHom.toRingHom
  let f := fun i => (c.coord i) ∘ₗ (B.W n).subtype
  have h := span_fixed_coordinates g f (fun x hx =>
    Subtype.ext (c.repr.injective (by ext i; simpa [f] using hx i))) (by
      intro s x
      let v := u.ofFactor u (g s) (DFunLike.ext _ _ s.commutes)
      exact ⟨⟨v x.val, v.W_iff.mpr x.property⟩, fun i => (u.ofFactor_repr ..).symm⟩)
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,hx,rfl⟩
    exact u.W_iff.mpr hx
  rw [← Submodule.map_subtype_top (B.W n), ← h, Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,ha⟩ := (u.mem_range_iff b x).mpr
    fun i => (Fields.fixed_iff k _).mp fun s => hx s i
  exact ⟨a, u.W_iff.mp (ha.symm ▸ x.property), ha⟩
omit [CharZero k] in
theorem isBC : IsBC σ u := u.isChange.isBC
theorem span_W :
    Submodule.span K (u '' (A.W n : Set A)) = B.W n := by
  let v := B.change (algebraMap K (AlgebraicClosure K))
  have := charZero_of_injective_ringHom σ.injective
  ext b
  rw [← v.isBC.apply_mem_span_image_iff, ← Set.image_comp]
  change _ ∈ Submodule.span _ ((v.comp u) '' _) ↔ _
  rw [(v.comp u).span_W_of_closed, v.W_iff]
public def WMap : A.W n →ₛₗ[σ] B.W n :=
  u.isBC.linearMap.restrict fun _ h => u.W_iff.mpr h
@[simp] theorem WMap_apply (a : A.W n) : (u.WMap n a : B) = u a := rfl
theorem isBC_W : IsBC σ (u.WMap n) :=
  ((show IsBC σ u.isBC.linearMap from u.isBC).restrict_iff_spanMap
    (fun _ h => u.W_iff.mpr h)).mpr (u.span_W n)
public def frame {I : Type} (F : A.Frame I) : B.Frame I :=
  haveI := charZero_of_injective_ringHom σ.injective
  .ofBasis (u.basis F.toBasis) F.wt
    (fun i => by rw [u.basis_apply, u.W_iff]; exact F.mem_W _)
    (by
      intro m z hz i
      rw [← u.span_W m] at hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a,ha,rfl⟩ := hx
        rw [u.basis_repr]
        obtain ⟨p,hp,he⟩ := L.mem_Bdd.mp (F.mem_W_iff.mp ha i)
        rw [← he, u.line.hom_poly, M.algebraMap_mem_Bdd, natDegree_map]
        exact fun h => hp fun hz => h (by simp [hz])
      | zero => simp
      | add => simp only [map_add, Finsupp.add_apply]; exact Submodule.add_mem _ ‹_› ‹_›
      | smul c x _ ih =>
        rw [← IsScalarTower.algebraMap_smul M.R c x, map_smul, Finsupp.smul_apply,
          IsScalarTower.algebraMap_smul]
        exact Submodule.smul_mem _ _ ih)
variable {I : Type} (F : A.Frame I)
@[simp] theorem frame_toBasis : (u.frame F).toBasis = u.basis F.toBasis := rfl
@[simp] theorem frame_apply (i : I) : u.frame F i = u (F i) := u.basis_apply ..
@[simp] theorem frame_wt : (u.frame F).wt = F.wt := rfl
theorem frame_repr (a : A) (i : I) :
    (u.frame F).repr (u a) i = u.line.hom (F.repr a i) :=
  u.basis_repr ..
theorem frame_coordPoly {a : A} (ha : a ∈ A.reg) (i : I) :
    (u.frame F).coordPoly i (u a) = (F.coordPoly i a).map σ := by
  apply M.injective
  rw [(u.frame F).algebraMap_coordPoly (u.reg_iff.mpr ha), u.frame_repr, ← u.line.hom_poly,
    F.algebraMap_coordPoly ha]
theorem WBasis_frame (s : F.WIdx n) :
    (u.frame F).WBasis n s = u.WMap n (F.WBasis n s) := by
  apply Subtype.ext
  erw [Frame.WBasis_apply, WMap_apply, Frame.WBasis_apply]
  simp
theorem WBasis_frame_repr (a : A.W n) (s : F.WIdx n) :
    ((u.frame F).WBasis n).repr (u.WMap n a) s = σ ((F.WBasis n).repr a s) := by
  calc
    _ = ((u.frame F).coordPoly s.1 (u (a : A))).coeff s.2 :=
      (u.frame F).WBasis_repr n (u.WMap n a) s
    _ = ((F.coordPoly s.1 a).map σ).coeff s.2 :=
      congrArg (fun q : Polynomial K => q.coeff s.2) (u.frame_coordPoly F a.property.1 s.1)
    _ = _ := by rw [Polynomial.coeff_map, F.WBasis_repr]
include u in
theorem finrank_W :
    finrank K (B.W n) = finrank k (A.W n) := by
  rw [(u.frame A.frame).finrank_W, A.frame.finrank_W, frame_wt]
public def regHom : A.reg →+* B.reg where
  toFun a := ⟨u a,u.reg_iff.mpr a.2⟩
  map_zero' := Subtype.ext (map_zero u)
  map_one' := Subtype.ext (map_one u)
  map_add' _ _ := Subtype.ext (map_add u _ _)
  map_mul' _ _ := Subtype.ext (map_mul u _ _)
@[simp] theorem regHom_apply (a : A.reg) :
    (u.regHom a : B) = u a := rfl
theorem isChange_reg_poly :
    IsChange (mapRingHom σ) u.regHom :=
  IsChange.of_basis A.frame.regBasis (u.frame A.frame).regBasis
    (fun p => Subtype.ext (u.map_poly p))
    (fun _ => Subtype.ext (by simp))
theorem isChange_reg : IsChange σ u.regHom := by
  have h : IsChange σ (mapRingHom σ) :=
    .of_basis (Polynomial.basisMonomials k) (Polynomial.basisMonomials K) (by simp) (by simp)
  exact h.vertical u.isChange_reg_poly
end Cover.Change
namespace Cover
open LaurentSeries
variable {A : Cover L} {a : A}
theorem divide_reg {f : k[X]} (hf : IsUnit (algebraMap k[X] L.R f))
    (hd : (L.d.map σ).Splits)
    (h : ∀ y, L.d.eval₂ σ y = 0 → ∃ e, A.Unwinds σ (some y) e ∧
      ∀ p : A.Branch σ (some y) e,
        HasOrder (p.val a) ((rootMultiplicity y (f.map σ) : ℤ) * e)) :
    ∃ b ∈ A.reg, f • b = a := by
  have hu : IsUnit (algebraMap k[X] A f) := by
    rw [IsScalarTower.algebraMap_apply k[X] L.R A]
    exact hf.map _
  obtain ⟨b,hb⟩ := hu.dvd (a := a)
  refine ⟨b, reg_of_branch hd (fun y hy => ?_), (Algebra.smul_def ..).trans hb.symm⟩
  obtain ⟨e,he,ho⟩ := h y hy
  refine ⟨e,he,fun p => ?_⟩
  specialize ho p
  rw [hb, IsScalarTower.algebraMap_apply k[X] L.R A, _root_.map_mul,
    p.algebraMap_apply] at ho
  exact cancel_order (hf.map _ |>.ne_zero) ho (by rw [Line.order_subst_some, add_zero])
variable [CharZero k]
theorem divide_d {n : ℤ} (hd : (L.d.map σ).Splits)
    (h : ∀ y, L.d.eval₂ σ y = 0 → ∃ e, A.Unwinds σ (some y) e ∧
      ∀ p : A.Branch σ (some y) e,
        HasOrder (p.val a) ((rootMultiplicity y (L.d.map σ) : ℤ) * e))
    {e : ℕ+} (he : A.Unwinds σ none e)
    (hi : ∀ p : A.Branch σ none e, HasOrder (p.val a) (-n * e)) :
    ∃ b ∈ A.W (n - L.d.natDegree), L.d • b = a := by
  obtain ⟨b,hb,rfl⟩ := divide_reg L.d_unit hd h
  exact ⟨b,(smul_W_iff L.ne hb).mp (he.mem_W_iff.mpr ⟨A.reg.smul_mem hb _, hi⟩),rfl⟩
variable [IsAlgClosed k] {x : k} {e : ℕ+}
theorem divide_at_puncture (hx : L.d.eval x = 0) (he : A.Unwinds (.id k) (some x) e)
    (ha : a ∈ A.reg) (h : ∀ p : A.Branch (.id k) (some x) e, HasOrder (p.val a) e) :
    ∃ b ∈ A.reg, (X-C x) • b = a := by
  have hu : IsUnit (algebraMap k[X] L.R (X-C x)) :=
    isUnit_of_dvd_unit (_root_.map_dvd _ (dvd_iff_isRoot.mpr hx)) L.d_unit
  refine divide_reg (σ := RingHom.id k) hu (IsAlgClosed.splits _) fun y hy => ?_
  classical
  rw [Polynomial.map_id, rootMultiplicity_X_sub_C]
  split
  · subst y
    exact ⟨e,he,by simpa using h⟩
  · obtain ⟨d,hd⟩ := A.exists_unwinds (.id k) (some y)
    exact ⟨d,hd,fun p => by simpa using p.hasOrder_some ha⟩
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MumfordTate.L.Cusp ===
section
section
noncomputable section
open scoped LaurentSeries Polynomial
open Module TensorProduct
namespace OAI.NumberTheory.Transcendence.Curves
variable {k : Type} [Field k]
namespace Line
variable (L : Line k)
public instance cuspAlgebra : Algebra L.R k⸨X⸩ :=
  let h : IsUnit (algebraMap k[X] k⸨X⸩ L.d) :=
    ((map_ne_zero_iff _ (Polynomial.algebraMap_hahnSeries_injective ℤ)).mpr L.ne).isUnit
  (IsLocalization.Away.lift L.d h).toAlgebra
theorem cusp_poly (f : k[X]) :
    algebraMap L.R k⸨X⸩ (algebraMap k[X] L.R f) = algebraMap k[X] k⸨X⸩ f :=
  IsLocalization.Away.lift_eq ..
theorem cusp_t :
    algebraMap L.R k⸨X⸩ L.t = HahnSeries.single 1 (1:k) := by
  rw [t, cusp_poly, Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_X,
    HahnSeries.ofPowerSeries_X]
theorem cusp_const (a : k) :
    algebraMap L.R k⸨X⸩ (algebraMap k L.R a) = HahnSeries.C a := by
  rw [IsScalarTower.algebraMap_apply k k[X] L.R, Polynomial.algebraMap_eq,
    cusp_poly, Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_C,
    HahnSeries.ofPowerSeries_C]
theorem cusp_injective : Function.Injective (algebraMap L.R k⸨X⸩) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro a ha
  obtain ⟨⟨f,s⟩, h⟩ := IsLocalization.surj (Submonoid.powers L.d) a
  change a * algebraMap _ _ s.val = algebraMap _ _ f at h
  have : algebraMap k[X] k⸨X⸩ f = 0 := by
    rw [← cusp_poly L, ← h, map_mul, ha, zero_mul]
  have hf : f = 0 := Polynomial.algebraMap_hahnSeries_injective ℤ (by simpa using this)
  rw [hf, map_zero] at h
  exact (mul_eq_zero.mp h).resolve_right (IsLocalization.map_units L.R s).ne_zero
end Line
namespace Cover
variable {L : Line k}
public abbrev Cusp (A : Cover L) := k⸨X⸩ ⊗[L.R] A
variable (A : Cover L)
public def cusp : A →ₐ[L.R] A.Cusp := Algebra.TensorProduct.includeRight
variable {A}
variable {ι : Type*}
namespace Cusp
public def coord (s : A.Cusp) (b : Basis ι L.R A) (i : ι) : k⸨X⸩ :=
  (b.baseChange k⸨X⸩).repr s i
theorem sum_tmul_coord [Fintype ι] (s : A.Cusp) (b : Basis ι L.R A) :
    ∑ i, s.coord b i ⊗ₜ[L.R] b i = s := by
  simpa [coord, TensorProduct.smul_tmul'] using (b.baseChange k⸨X⸩).sum_repr s
public def mulMat [Fintype ι] [DecidableEq ι] (b : Basis ι L.R A) :
    A.Cusp →ₐ[k⸨X⸩] Matrix ι ι k⸨X⸩ :=
  Algebra.leftMulMatrix (b.baseChange k⸨X⸩)
theorem mulMat_apply [Fintype ι] [DecidableEq ι] (b : Basis ι L.R A)
    (s : A.Cusp) (i j : ι) :
    mulMat b s i j = coord (s * A.cusp (b j)) b i := by
  rw [mulMat, Algebra.leftMulMatrix_eq_repr_mul, Basis.baseChange_apply]
  rfl
section
variable {R : Type*} [CommRing R] (f : k⸨X⸩ →+* R) (g : A →+* R)
public def eval
    (hc : ∀ c, g (algebraMap k A c) = f (HahnSeries.C c))
    (ht : g A.t = f (HahnSeries.single 1 (1:k))) :
    A.Cusp →+* R :=
  let sol : Sol (f.comp HahnSeries.C) A := ⟨g, hc⟩
  let rel : Sol (f.comp (algebraMap L.R k⸨X⸩)) A :=
    ⟨g, by
      let y : Sol (f.comp HahnSeries.C) L.R :=
        ⟨f.comp (algebraMap L.R k⸨X⸩), fun c => by simp [Line.cusp_const]⟩
      have : A.res sol = y := by
        refine L.sol_ext ?_
        change g A.t = f _
        rw [L.cusp_t, ht]
      intro r
      exact DFunLike.congr_fun this r⟩
  Sol.extendTensor rel |>.toRingHom
@[simp] theorem eval_tmul
    (hc : ∀ c, g (algebraMap k A c) = f (HahnSeries.C c))
    (ht : g A.t = f (HahnSeries.single 1 (1:k)))
    (s : k⸨X⸩) (a : A) :
    eval f g hc ht (s ⊗ₜ[L.R] a) = f s * g a := by
  simp only [eval, Sol.coe_toRingHom, Sol.extendTensor_tmul]
  rfl
end
end Cusp
end Cover
end OAI.NumberTheory.Transcendence.Curves
namespace LaurentSeries
public def HasDenom {k : Type} [Field k] (s : k⸨X⸩) : Prop :=
  ∃ d : ℕ, d ≠ 0 ∧ ∀ i, IsIntegral ℤ ((d:k) * s.coeff i)
end LaurentSeries
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Cover.Different ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open HahnSeries LaurentSeries
namespace LocalBounds
variable {k : Type} [Field k] {e : ℕ+}
private theorem average {u : kˣ} (hu : IsPrimitiveRoot (u : k) (e : ℕ))
    {s : k⸨X⸩} (hs : HasOrder s 0) :
    HasOrder (C ((e : ℕ) * s.coeff 0) -
      ∑ i ∈ Finset.range e, rescale (u^i) s) e := by
  refine hasOrder_iff.mpr fun j hj => ?_
  simp only [coeff_sub, coeff_sum, coeff_rescale]
  rcases lt_trichotomy j 0 with h|rfl|h
  · simp [hs.coeff_eq_zero h, h.ne]
  · simp
  lift j to ℕ using h.le
  have hj' := hu.pow_ne_one_of_pos_of_lt (by omega) (Int.ofNat_lt.mp hj)
  simp only [zpow_natCast, Units.val_pow_eq_pow_val, ← Finset.sum_mul]
  simp_rw [pow_right_comm _ _ j]
  rw [geom_sum_eq hj', pow_right_comm, hu.pow_eq_one]
  simp [show j ≠ 0 by omega]
variable [CharZero k] [IsAlgClosed k] {P I : Type} [Fintype I]
  (B : P → I → k⸨X⸩)
  (hB : ∀ p i, HasOrder (B p i) 0)
  (hrot : ∀ p (u : kˣ), u^(e:ℕ) = 1 → ∃ q, ∀ i, rescale u (B q i) = B p i)
  (hred : ∀ c : I → k, (∀ p, HasOrder (∑ i, C (c i) * B p i) e) → ∀ i, c i = 0)
include hB hrot hred
theorem detect (v : I → k⸨X⸩) (hv : ∀ i, HasOrder (v i) 0)
    (h : ∀ p, HasOrder (∑ i, v i * B p i) e)
    (i : I) : (v i).coeff 0 = 0 := by
  obtain ⟨x,hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (e:ℕ)
  let u := Units.mk0 x (hx.ne_zero e.ne_zero)
  have hu : IsPrimitiveRoot (u : k) (e : ℕ) := hx
  have hpow : u^(e:ℕ) = 1 := Units.ext (by simp [hu.pow_eq_one])
  refine (mul_eq_zero.mp (hred (fun i => (e:ℕ) * (v i).coeff 0) ?_ i)).resolve_left (by simp)
  intro p
  have ha : HasOrder (∑ i, (∑ j ∈ Finset.range e, rescale (u^j) (v i)) * B p i) e := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine hasOrder_sum fun j _ => ?_
    obtain ⟨q,hq⟩ := hrot p (u^j) (by rw [pow_right_comm, hpow, one_pow])
    simpa only [map_sum, map_mul, hq] using (h q).rescale (u^j)
  rw [← sub_add_cancel (∑ i, C ((e:ℕ) * (v i).coeff 0) * B p i)
    (∑ i, (∑ j ∈ Finset.range e, rescale (u^j) (v i)) * B p i)]
  refine HasOrder.add ?_ ha
  rw [← Finset.sum_sub_distrib]
  refine hasOrder_sum fun i _ => ?_
  rw [← sub_mul]
  exact ((average hu (hv i)).mul (hB p i)).mono (by omega)
theorem bound (v : I → k⸨X⸩) {n : ℤ}
    (h : ∀ p, HasOrder (∑ i, v i * B p i) n) :
    ∀ i, HasOrder (v i) (n + (1-e)) := by
  suffices ∀ m, (∀ i, HasOrder (v i) m) → ∀ i, HasOrder (v i) (n + (1-e)) by
    obtain ⟨m,hm⟩ := exists_forall_hasOrder v
    exact this m hm
  intro m
  induction m using (measure (fun m => (n + (1-e) - m).toNat)).wf.induction with
  | h m ih =>
    intro hm
    rcases le_or_gt (n + (1-e)) m with hm'|hm'
    · exact fun i => (hm i).mono hm'
    have hlt : (n + (1-e) - (m+1)).toNat < (n + (1-e) - m).toNat := by omega
    refine ih (m+1) hlt (fun i => hasOrder_iff.mpr fun j hj => ?_)
    rcases lt_or_eq_of_le (show j ≤ m by omega) with hj'|rfl
    · exact (hm i).coeff_eq_zero hj'
    have hzero := detect B hB hrot hred (fun i => single (-j) 1 * v i)
      (fun i => hasOrder_single_one_mul_iff.mpr (by simpa using hm i)) (by
        intro p
        simp only [mul_assoc, ← Finset.mul_sum, hasOrder_single_one_mul_iff]
        exact (h p).mono (by omega)) i
    simpa only [coeff_single_mul, one_mul, zero_sub, neg_neg] using hzero
end LocalBounds
open Polynomial hiding C expand
variable {k K : Type} [Field k] [Field K] {L : Line k} {A : Cover L}
  {ι : k →+* K} {I : Type}
theorem Branch.ordinary {x : K} {e : ℕ+}
    (p : A.Branch ι (some x) e)
    (hx : L.d.eval₂ ι x ≠ 0) (a : A) :
    HasOrder (p.val a) 0 := by
  obtain ⟨n,hn⟩ := exists_d_pow_smul_reg a
  have h := p.hasOrder_some hn
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul] at h
  refine cancel_order (mt (L.subst_poly_eq_zero ..).mp (pow_ne_zero _ L.ne)) h ?_
  rw [Line.order_subst_some, rootMultiplicity_eq_zero]
  · simp
  · rw [IsRoot, eval_map, eval₂_pow]
    exact pow_ne_zero _ hx
namespace Frame
variable (F : A.Frame I) {x : Option K} {e : ℕ+}
public def shift (x : Option K) (i : I) : ℤ :=
  match x with
  | some _ => 0
  | none => F.wt i
public def localEntry (p : A.Branch ι x e) (i : I) : K⸨X⸩ :=
  single (F.shift x i * e) 1 * p.val (F i)
theorem regular_localEntry (p : A.Branch ι x e) (i : I) :
    HasOrder (F.localEntry p i) 0 := by
  rw [localEntry, hasOrder_single_one_mul_iff]
  cases x with
  | some x => simpa [shift] using p.hasOrder_some (F.mem_reg i)
  | none => simpa [shift] using p.hasOrder_none (F.mem_W i)
theorem rescale_localEntry (p : A.Branch ι x e) (i : I) (u : Kˣ)
    (hu : u^(e:ℕ) = 1) :
    rescale u (F.localEntry p i) =
      F.localEntry (p.rescale u hu) i := by
  rw [localEntry, localEntry, map_mul, rescale_single, zpow_mul', zpow_natCast, hu]
  simp
public def localDual (p : A.Branch ι x e) (i : I) : K⸨X⸩ :=
  single (-(F.shift x i * e)) 1 * p.val (A.traceDual F.toBasis i)
theorem local_dot [Fintype I] [DecidableEq (A.Branch ι x e)]
    (he : A.Unwinds ι x e) (p q : A.Branch ι x e) :
    ∑ i, F.localDual q i * F.localEntry p i = if p = q then 1 else 0 := by
  rw [← he.isSplitting.dot F.toBasis p q]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [localDual, localEntry, mul_mul_mul_comm, single_mul_single, neg_add_cancel, mul_one,
    show single 0 (1:K) = (1:K⸨X⸩) from rfl, one_mul, mul_comm]
private theorem repr_sum [Fintype I] (r : I → L.R) (i : I) :
    F.repr (∑ j, r j • F j) i = r i := by
  classical
  simp [Finsupp.single_apply]
section Closed
variable [CharZero k] [IsAlgClosed k] [Fintype I]
private theorem red_some (x : k) (hx : L.d.eval x = 0)
    (he : A.Unwinds (.id k) (some x) e) (c : I → k)
    (h : ∀ p : A.Branch (.id k) (some x) e,
      HasOrder (∑ i, C (c i) * F.localEntry p i) e)
    (i : I) : c i = 0 := by
  let a := ∑ j, algebraMap k[X] L.R (Polynomial.C (c j)) • F j
  have ha : a ∈ A.reg := A.reg.sum_mem fun j _ => by
    rw [IsScalarTower.algebraMap_smul]
    exact A.reg.smul_mem (F.mem_reg j) _
  obtain ⟨b,hb,hba⟩ := divide_at_puncture hx he ha (by
    intro p
    simp only [a, map_sum, Branch.smul, Line.subst_poly, eval₂_C]
    simpa [localEntry,shift] using h p)
  have hpol : Polynomial.C (c i) = (X - Polynomial.C x) * F.coordPoly i b := by
    apply L.injective
    rw [_root_.map_mul, F.algebraMap_coordPoly hb, ← smul_eq_mul, ← Finsupp.smul_apply,
      ← map_smul, IsScalarTower.algebraMap_smul, hba]
    unfold a
    rw [repr_sum]
  simpa using congrArg (eval x) hpol
omit [IsAlgClosed k] in
private theorem red_none
    (he : A.Unwinds (.id k) none e) (c : I → k)
    (h : ∀ p : A.Branch (.id k) none e,
      HasOrder (∑ i, C (c i) * F.localEntry p i) e)
    (i : I) : c i = 0 := by
  obtain ⟨n,hn⟩ := (Set.finite_range F.wt).bddAbove
  have hn (j) : F.wt j ≤ n := hn ⟨j,rfl⟩
  let f (j) := Polynomial.C (c j) * X ^ (n - F.wt j)
  let a := ∑ j, algebraMap k[X] L.R (f j) • F j
  have ha : a ∈ A.reg := A.reg.sum_mem fun j _ => by
    rw [IsScalarTower.algebraMap_smul]
    exact A.reg.smul_mem (F.mem_reg j) _
  have hp (p : A.Branch (.id k) none e) :
      p.val a = single (-(n : ℤ)*e) 1 * ∑ j, C (c j) * F.localEntry p j := by
    simp only [a, map_sum, Branch.smul, Line.subst_poly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [f, localEntry, shift, single_pow, hn, ← mul_assoc, single_mul_single,
      show -(((n : ℤ)-F.wt j)*e) = -((n:ℤ)*e)+F.wt j*e by ring]
  have hw : a ∈ A.W ((n : ℤ)-1) := he.mem_W_iff.mpr ⟨ha,fun p => by
    rw [hp, hasOrder_single_one_mul_iff]
    exact (h p).mono (le_of_eq (by ring))⟩
  have hi := F.mem_W_iff.mp hw i
  unfold a at hi
  rw [F.repr_sum, Line.algebraMap_mem_Bdd] at hi
  by_contra hz
  have hc : Polynomial.C (c i) ≠ 0 := C_ne_zero.mpr hz
  specialize hi (mul_ne_zero hc (pow_ne_zero _ X_ne_zero))
  unfold f at hi
  rw [natDegree_mul hc (pow_ne_zero _ X_ne_zero), natDegree_C, natDegree_X_pow] at hi
  omega
private theorem localDual_closed_split (x : Option k)
    (he : A.Unwinds (.id k) x e) (p : A.Branch (.id k) x e) (i : I) :
    HasOrder (F.localDual p i) (1-e) := by
  have : DecidableEq (A.Branch (.id k) x e) := Classical.typeDecidableEq _
  by_cases hreg : ∃ y, x = some y ∧ L.d.eval y ≠ 0
  · obtain ⟨y,rfl,hy⟩ := hreg
    rw [localDual, hasOrder_single_one_mul_iff]
    exact (p.ordinary hy _).mono (by simp [shift]; have := e.pos; omega)
  rw [← zero_add ((1:ℤ)-e)]
  refine LocalBounds.bound F.localEntry F.regular_localEntry ?_ ?_ (F.localDual p)
    (fun q : A.Branch (.id k) x e => ?_) i
  · intro q u hu
    obtain ⟨r,rfl⟩ := (Branch.rescale_bijective u hu).surjective q
    exact ⟨r,fun _ => F.rescale_localEntry ..⟩
  · cases x with
    | none => exact F.red_none he
    | some x => exact F.red_some x (by_contra fun h => hreg ⟨x,rfl,h⟩) he
  · rw [F.local_dot he]
    split
    · exact hasOrder_one
    · exact hasOrder_zero _
omit [CharZero k] [IsAlgClosed k] in
theorem hasOrder_of_expand_strict {d : ℕ+} {n : ℤ} {s : k⸨X⸩}
    (h : HasOrder (expand d s) (d*n + 1)) :
    HasOrder s (n+1) := by
  refine hasOrder_iff.mpr fun j hj => ?_
  rw [← coeff_expand_mul d]
  exact h.coeff_eq_zero (Int.lt_add_one_iff.mpr
    (mul_le_mul_of_nonneg_left (by omega) (by positivity)))
private theorem localDual_closed {x : Option k}
    (p : A.Branch (.id k) x e) (i : I) :
    HasOrder (F.localDual p i) (1-e) := by
  obtain ⟨d,hd⟩ := A.exists_unwinds (.id k) x
  rw [show (1:ℤ)-e = - (e:ℤ)+1 by ring]
  apply hasOrder_of_expand_strict (d := d)
  have hh := F.localDual_closed_split x (hd.of_dvd (dvd_mul_right d e)) (p.expand d) i
  simpa [localDual, mul_assoc, mul_left_comm, sub_eq_add_neg, add_comm] using hh
end Closed
variable [CharZero k]
theorem bound_localDual (p : A.Branch ι x e) (i : I) :
    HasOrder (F.localDual p i) (1-e) := by
  have := F.finiteIndex
  let := Fintype.ofFinite I
  let g := algebraMap K (AlgebraicClosure K)
  let u := A.change (g.comp ι)
  have := charZero_of_injective_ringHom (g.comp ι).injective
  rw [← hasOrder_mapHom_iff g.injective]
  have hh := (u.frame F).localDual_closed
    ((u.branch (.id _) _ _).symm (p.map g)) i
  have he : (u.frame F).shift (x.map g) i = F.shift x i := by
    cases x <;> rfl
  rw [localDual, he, u.frame_toBasis, u.traceDual, u.basis_apply,
    u.branch_symm_apply, Branch.map_apply] at hh
  rwa [localDual, map_mul, mapHom_single, map_one]
theorem traceDual_some {x : K} (p : A.Branch ι (some x) e) (i : I) :
    HasOrder (p.val (A.traceDual F.toBasis i)) (1-e) := by
  simpa [localDual,shift] using F.bound_localDual p i
theorem traceDual_none (p : A.Branch ι none e) (i : I) :
    HasOrder (p.val (A.traceDual F.toBasis i)) (((F.wt i : ℤ)-1)*e + 1) := by
  have h := F.bound_localDual p i
  rw [localDual, hasOrder_single_one_mul_iff, shift] at h
  exact h.mono (le_of_eq (by ring))
theorem d_traceDual_reg (i : I) :
    L.d • A.traceDual F.toBasis i ∈ A.reg := by
  let g := algebraMap k (AlgebraicClosure k)
  refine reg_of_branch (ι := g) (IsAlgClosed.splits _) fun y hy => ?_
  obtain ⟨e,he⟩ := A.exists_unwinds g (some y)
  refine ⟨e,he,fun p => ?_⟩
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul]
  refine ((hasOrder_order _).mul (F.traceDual_some p i)).mono ?_
  have h : 1 ≤ rootMultiplicity y (L.d.map g) :=
    (rootMultiplicity_pos (Polynomial.map_ne_zero L.ne)).mpr
      (by rw [IsRoot, eval_map]; exact hy)
  have := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h) (show 0 ≤ (e : ℤ) by positivity)
  rw [Line.order_subst_some]
  omega
theorem d_traceDual_none (p : A.Branch ι none e) (i : I) :
    HasOrder (p.val (L.d • A.traceDual F.toBasis i))
      (-((L.d.natDegree : ℤ)+1-F.wt i)*e + 1) := by
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul]
  exact ((hasOrder_order _).mul (F.traceDual_none p i)).mono (le_of_eq (by
    rw [Line.order_subst_none]; ring))
theorem d_traceDual_W (i : I) :
    L.d • A.traceDual F.toBasis i ∈ A.W ((L.d.natDegree : ℤ)+1-F.wt i) :=
  Cover.mem_W_iff.mpr ⟨F.d_traceDual_reg i,
    fun _ _ _ _ p => (F.d_traceDual_none p i).mono (by omega)⟩
theorem wt_le (i : I) : F.wt i ≤ L.d.natDegree := by
  by_contra! h
  obtain ⟨e,he⟩ := A.exists_unwinds (algebraMap k (AlgebraicClosure k)) none
  have hh : 0 ≤ -((L.d.natDegree : ℤ)+1-F.wt i)*e :=
    mul_nonneg (by omega) (by positivity)
  have hz := he.zero (F.d_traceDual_reg i)
    (fun p => (F.d_traceDual_none p i).mono (by omega))
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R] at hz
  exact (A.traceDual F.toBasis).ne_zero i
    (L.d_unit.smul_left_cancel.mp (hz.trans (smul_zero _).symm))
variable [Fintype I]
omit [CharZero k] [Fintype I] in
theorem local_inner [DecidableEq I] (he : A.Unwinds ι x e) (i j : I) :
    ∑ p : A.Branch ι x e, F.localEntry p i * F.localDual p j =
      if i = j then 1 else 0 := by
  simp only [localEntry,localDual]
  simp_rw [mul_mul_mul_comm (single _ _) _ (single _ _)]
  rw [← Finset.mul_sum, he.isSplitting.coord]
  split
  · subst j
    rw [single_mul_single, add_neg_cancel,mul_one,mul_one]
    rfl
  · rw [mul_zero]
omit [CharZero k] in
theorem recover_local_coordinates (he : A.Unwinds ι x e)
    (v : I → K⸨X⸩) (j : I) :
    ∑ p : A.Branch ι x e, (∑ i, v i * F.localEntry p i) * F.localDual p j =
      v j := by
  classical
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, F.local_inner he]
  simp
theorem local_order_iff (he : A.Unwinds ι x e) (v : I → K⸨X⸩) {n : ℤ} :
    (∀ p : A.Branch ι x e, HasOrder (∑ i, expand e (v i) * F.localEntry p i) (e*n)) ↔
      (∀ i, HasOrder (v i) n) := by
  refine ⟨fun h i => ?_, fun h p => ?_⟩
  · rw [← sub_add_cancel n 1]
    apply hasOrder_of_expand_strict (d := e)
    rw [← F.recover_local_coordinates he (fun j => expand e (v j)) i]
    exact hasOrder_sum fun p _ =>
      ((h p).mul (F.bound_localDual p i)).mono (le_of_eq (by ring))
  · exact hasOrder_sum fun i _ =>
      (((h i).expand e).mul (F.regular_localEntry p i)).mono (by simp)
theorem branch_order_iff (he : A.Unwinds ι x e) (a : A) {n : ℤ} :
    (∀ p : A.Branch ι x e, HasOrder (p.val a) (e*n)) ↔
      (∀ i, HasOrder (L.subst ι x 1 (F.repr a i)) (n + F.shift x i)) := by
  let v (i) := single (-(F.shift x i)) 1 * L.subst ι x 1 (F.repr a i)
  have h (p : A.Branch ι x e) :
      ∑ i, expand e (v i) * F.localEntry p i = p.val a := by
    conv_rhs => rw [← F.toBasis.sum_repr a, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [localEntry, Branch.smul]
    dsimp [v]
    rw [map_mul, expand_single, L.expand_subst, mul_one,
      mul_mul_mul_comm, single_mul_single, mul_neg, mul_comm (e:ℤ),
      neg_add_cancel, mul_one,
      show single 0 (1:K) = (1:K⸨X⸩) from rfl, one_mul]
  simp_rw [← h]
  rw [F.local_order_iff he]
  simp only [v, hasOrder_single_one_mul_iff, sub_neg_eq_add]
end Frame
open TensorProduct Module
variable {e : ℕ+}
namespace Cusp
public def overfield (ι : k →+* K) (e : ℕ+) : k⸨X⸩ →+* K⸨X⸩ :=
  (expand e).toRingHom.comp (mapHom ι)
@[simp] theorem overfield_apply (v : k⸨X⸩) :
    overfield ι e v = expand e (mapHom ι v) := rfl
public def evalBranch (p : A.Branch ι (some 0) e) : Sol (overfield ι e) A.Cusp :=
  ⟨eval (overfield ι e) p.val.toRingHom (by simp) (by simp [p.t]), fun v => by
    rw [Algebra.TensorProduct.algebraMap_apply, eval_tmul]
    simp⟩
theorem evalBranch_tmul (p : A.Branch ι (some 0) e) (v : k⸨X⸩) (a : A) :
    evalBranch p (v ⊗ₜ[L.R] a) = overfield ι e v * p.val a :=
  eval_tmul (overfield ι e) p.val.toRingHom (by simp) (by simp [p.t]) v a
@[simp] theorem evalBranch_cusp (p : A.Branch ι (some 0) e) (a : A) :
    evalBranch p (A.cusp a) = p.val a := by
  change evalBranch p (1 ⊗ₜ[L.R] a) = _
  rw [evalBranch_tmul, map_one, one_mul]
theorem splitting (he : A.Unwinds ι (some 0) e) :
    Sol.IsSplitting (fun p : A.Branch ι (some 0) e => evalBranch p) :=
  .of_basis (A.basis.baseChange k⸨X⸩) (he.isSplitting.basis A.basis)
    (fun i p => by
      simp [evalBranch_tmul]
      exact he.isSplitting.basis_apply A.basis i p)
theorem evalBranch_coord [Fintype I] (b : Basis I L.R A)
    (p : A.Branch ι (some 0) e) (v : A.Cusp) :
    evalBranch p v =
      ∑ i, expand e (mapHom ι (v.coord b i)) * p.val (b i) := by
  conv_lhs => rw [← v.sum_tmul_coord b, map_sum]
  simp [evalBranch_tmul]
end Cusp
namespace Frame
variable [CharZero k] (F : A.Frame I)
theorem order_cusp_iff (he : A.Unwinds ι (some 0) e) (v : A.Cusp) (n : ℤ) :
    (∀ p : A.Branch ι (some 0) e, HasOrder (Cusp.evalBranch p v) (e*n)) ↔
      ∀ i, HasOrder (v.coord F.toBasis i) n := by
  have := F.finiteIndex
  let := Fintype.ofFinite I
  simp_rw [Cusp.evalBranch_coord F.toBasis]
  simpa [localEntry, shift, hasOrder_mapHom_iff ι.injective] using
    F.local_order_iff he (fun i => mapHom ι (v.coord F.toBasis i)) (n := n)
theorem mulMat_order [Fintype I] [DecidableEq I]
    (he : A.Unwinds ι (some 0) e) {v : A.Cusp} {n : ℤ}
    (h : ∀ p : A.Branch ι (some 0) e, HasOrder (Cusp.evalBranch p v) (e*n))
    (i j : I) :
    HasOrder (Cusp.mulMat F.toBasis v i j) n := by
  rw [Cusp.mulMat_apply]
  refine (F.order_cusp_iff he _ n).mp (fun p => ?_) i
  rw [map_mul, Cusp.evalBranch_cusp]
  exact ((h p).mul (p.hasOrder_some (F.mem_reg j))).mono (by omega)
theorem mulMat_idempotent [Fintype I] [DecidableEq I]
    {v : A.Cusp} (h : IsIdempotentElem v) (i j : I) :
    HasOrder (Cusp.mulMat F.toBasis v i j) 0 := by
  obtain ⟨e,he⟩ := A.exists_unwinds (algebraMap k (AlgebraicClosure k)) (some 0)
  refine F.mulMat_order he (fun p => ?_) i j
  rw [mul_zero]
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (h.map (Cusp.evalBranch p)) with h|h
  · rw [h]; exact hasOrder_zero _
  · rw [h]; exact hasOrder_one
end Frame
end OAI.NumberTheory.Transcendence.Curves.Cover
namespace LaurentSeries
open HahnSeries
variable {R : Type*} [CommRing R]
public def euler : R⸨X⸩ →ₗ[R] R⸨X⸩ :=
  LinearMap.mulLeft R (single 1 1) ∘ₗ derivative R
theorem euler_apply (s : R⸨X⸩) : euler s = single 1 1 * derivative R s := rfl
@[simp] theorem coeff_euler (s : R⸨X⸩) (i : ℤ) :
    (euler s).coeff i = (i : R) * s.coeff i := by
  rw [euler_apply, coeff_single_mul]
  simp [derivative_apply, hasseDeriv_coeff, zsmul_eq_mul]
@[simp] theorem euler_single (i : ℤ) (r : R) :
    euler (single i r) = single i ((i : R)*r) := by
  ext j
  by_cases h : j = i <;> simp [h]
@[simp] theorem euler_C (r : R) : euler (C r) = 0 := by simp
theorem HasOrder.euler {s : R⸨X⸩} {i : ℤ} (h : HasOrder s i) : HasOrder (euler s) i :=
  hasOrder_iff.mpr fun _ hj => by simp [h.coeff_eq_zero hj]
theorem hasOrder_euler_iff [CharZero R] [IsDomain R] {s : R⸨X⸩} {i : ℤ} (hi : i ≤ 0) :
    HasOrder (euler s) i ↔ HasOrder s i := by
  refine ⟨fun h => hasOrder_iff.mpr fun j hj => ?_, HasOrder.euler⟩
  have h' := h.coeff_eq_zero hj
  simpa [(hj.trans_le hi).ne] using h'
theorem euler_mul (s t : R⸨X⸩) : euler (s*t) = euler s*t + s*euler t := by
  ext i
  have hs := hasOrder_order s
  have ht := hasOrder_order t
  rw [coeff_euler, coeff_add, hs.coeff_mul ht, hs.euler.coeff_mul ht, hs.coeff_mul ht.euler,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_euler, coeff_euler, Int.cast_sub]
  ring
theorem derivative_leibniz (s t : R⸨X⸩) :
    derivative R (s*t) = derivative R s*t + s*derivative R t := by
  apply (isUnit_single_one 1).mul_right_inj.mp
  rw [mul_add, ← mul_assoc, mul_left_comm _ s]
  exact euler_mul s t
end LaurentSeries
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open HahnSeries LaurentSeries
open Polynomial hiding C expand
variable {k K : Type} [Field k] [Field K] {L : Line k} {A : Cover L}
  {ι : k →+* K} {x : Option K} {e : ℕ+}
theorem Branch.euler_apply (p : A.Branch ι x e) (a : A) :
    euler (p.val a) = p.val (A.δ a) * euler (Line.coord x e) := by
  simpa only [p.t] using A.derivation_at p.val (fun b => euler (p.val b)) (by simp)
    (by intros; simp only [map_mul, euler_mul]; ring)
    (by simp) a
private theorem order_mul_iff {s t : K⸨X⸩} (hs : s ≠ 0) (n : ℤ) :
    HasOrder (s*t) n ↔ HasOrder t (n-s.order) := by
  refine ⟨fun h => cancel_order hs h (by omega), fun h => ?_⟩
  exact ((hasOrder_order s).mul h).mono (by omega)
variable [CharZero K] {a : A} {q : k[X]}
private theorem coord_euler (x : Option K) (e : ℕ+) :
    euler (Line.coord x e) ≠ 0 ∧
      (euler (Line.coord x e)).order = x.elim (-(e:ℤ)) (fun _ => e) := by
  cases x <;> simp [order_single]
theorem Branch.order_smul_delta_some {y : K} (p : A.Branch ι (some y) e)
    (hq : q ≠ 0) (n : ℤ) :
    HasOrder (p.val (q • A.δ a))
      (n + ((rootMultiplicity y (q.map ι) : ℤ)-1)*e) ↔
        HasOrder (euler (p.val a)) n := by
  rw [p.euler_apply, mul_comm (p.val _), order_mul_iff (coord_euler ..).1, (coord_euler ..).2,
    ← IsScalarTower.algebraMap_smul (R := k[X]) L.R, p.smul,
    order_mul_iff (mt (L.subst_poly_eq_zero ..).mp hq), Line.order_subst_some, Option.elim_some]
  ring_nf
theorem Branch.order_smul_delta_none (p : A.Branch ι none e)
    (hq : q ≠ 0) (n : ℤ) :
    HasOrder (p.val (q • A.δ a)) (-(n+q.natDegree-1)*e) ↔
      HasOrder (euler (p.val a)) (-n*e) := by
  rw [p.euler_apply, mul_comm (p.val _), order_mul_iff (coord_euler ..).1, (coord_euler ..).2,
    ← IsScalarTower.algebraMap_smul (R := k[X]) L.R, p.smul,
    order_mul_iff (mt (L.subst_poly_eq_zero ..).mp hq), Line.order_subst_none, Option.elim_none]
  ring_nf
variable {n : ℤ}
theorem smul_delta_mem [IsAlgClosed K] (hq : q ≠ 0)
    (hz : ∀ y : K, L.d.eval₂ ι y = 0 → q.eval₂ ι y = 0)
    (ha : a ∈ A.W n) :
    q • A.δ a ∈ A.W (n+q.natDegree-1) := by
  have := ι.charZero
  obtain ⟨e,he⟩ := A.exists_unwinds ι none
  refine he.mem_W_iff.mpr ⟨?_,
    fun p => (p.order_smul_delta_none hq _).mpr (p.hasOrder_none ha).euler⟩
  refine reg_of_branch (ι := ι) (IsAlgClosed.splits _) fun y hy => ?_
  obtain ⟨e,he⟩ := A.exists_unwinds ι (some y)
  have m := (rootMultiplicity_pos (p := q.map ι) (Polynomial.map_ne_zero hq)).mpr
    (by rw [IsRoot, eval_map]; exact hz y hy)
  exact ⟨e,he,fun p =>
    ((p.order_smul_delta_some hq _).mpr (p.hasOrder_some ha.1).euler).mono (by
      rw [zero_add]; exact mul_nonneg (by omega) (by positivity))⟩
theorem d_delta_mem [CharZero k] (ha : a ∈ A.W n) :
    L.d • A.δ a ∈ A.W (n+L.d.natDegree-1) :=
  smul_delta_mem (ι := algebraMap k (AlgebraicClosure k)) L.ne (by simp) ha
theorem smul_delta_mem_iff [IsAlgClosed K] (hq : q ≠ 0)
    (hz : ∀ y : K, L.d.eval₂ ι y = 0 → rootMultiplicity y (q.map ι) = 1)
    (hn : 0 ≤ n) :
    q • A.δ a ∈ A.W (n+q.natDegree-1) ↔ a ∈ A.W n := by
  have := ι.charZero
  constructor
  · intro h
    obtain ⟨e,he⟩ := A.exists_unwinds ι none
    refine he.mem_W_iff.mpr ⟨?_,fun p =>
      (hasOrder_euler_iff (mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity))).mp
        ((p.order_smul_delta_none hq n).mp (p.hasOrder_none h))⟩
    refine reg_of_branch (ι := ι) (IsAlgClosed.splits _) fun y hy => ?_
    obtain ⟨e,he⟩ := A.exists_unwinds ι (some y)
    refine ⟨e,he,fun p =>
      (hasOrder_euler_iff le_rfl).mp ((p.order_smul_delta_some hq 0).mp ?_)⟩
    simpa [hz y hy] using p.hasOrder_some h.1
  · refine smul_delta_mem (ι := ι) hq fun y hy => ?_
    rw [← eval_map]
    exact (rootMultiplicity_pos (Polynomial.map_ne_zero hq)).mp (by rw [hz y hy]; decide)
variable [CharZero k] (A)
open Module
theorem finrank_W_sub {m n : ℤ} (hm : L.d.natDegree ≤ m+1) (hn : L.d.natDegree ≤ n+1) :
    (finrank k (A.W m) : ℤ) - finrank k (A.W n) = A.deg * (m-n) := by
  rw [A.frame.finrank_W m, A.frame.finrank_W n, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  have he : (A.deg : ℤ) * (m-n) = ∑ _ : Fin A.deg, (m-n) := by simp [mul_sub]
  rw [he]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := A.frame.wt_le i
  omega
variable [IsAlgClosed k] [Nontrivial A]
  {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
theorem irregularity_le (S : Finset k) (hS : ∀ y, y ∈ S ↔ L.d.eval y = 0)
    (f : A →ₗ[k] V) (hf : ∀ a, f a = 0 → ∃ b, A.δ b = a) :
    1 + A.deg * ((S.card : ℤ) - 1) ≤ finrank k V := by
  classical
  let q := ∏ y ∈ S, (X - Polynomial.C y)
  have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _
  have hc : q.natDegree = S.card := natDegree_finsetProd_X_sub_C_eq_card S id
  have hu : IsUnit (algebraMap k[X] A q) := by
    rw [IsScalarTower.algebraMap_apply k[X] L.R A]
    refine IsUnit.map _ ?_
    unfold q
    rw [map_prod]
    exact IsUnit.prod_iff.mpr fun y hy => isUnit_of_dvd_unit
      (_root_.map_dvd _ (dvd_iff_isRoot.mpr ((hS y).mp hy))) L.d_unit
  have hz : ∀ y, L.d.eval₂ (.id k) y = 0 → rootMultiplicity y (q.map (.id k)) = 1 := by
    intro y hy
    rw [Polynomial.map_id, ← count_roots, roots_prod_X_sub_C]
    exact Multiset.count_eq_one_of_mem S.2 ((hS y).mpr hy)
  let n : ℤ := L.d.natDegree
  let m := n + q.natDegree - 1
  have hn : 0 ≤ n := by omega
  let d : A.W n →ₗ[k] A.W m :=
    (LinearMap.mulLeft k (algebraMap k[X] A q) ∘ₗ A.δ.toLinearMap).restrict
      (fun a ha => by
        change algebraMap k[X] A q * A.δ a ∈ _
        rw [← Algebra.smul_def]
        exact (smul_delta_mem_iff hq hz hn).mpr ha)
  have hker : d.ker ≠ ⊥ := by
    let x : A.W n := ⟨1,A.W_mono hn A.one_mem_W⟩
    have hx : x ∈ d.ker := LinearMap.mem_ker.mpr (Subtype.ext (by
      change _ * A.δ 1 = 0
      simp))
    intro he
    rw [he, Submodule.mem_bot] at hx
    exact one_ne_zero (congrArg (fun x : A.W n => (x:A)) hx)
  let g := (hu.unit⁻¹ : Aˣ)
  let p : A.W m →ₗ[k] V := f ∘ₗ LinearMap.mulLeft k (g:A) ∘ₗ (A.W m).subtype
  have hp : p.ker ≤ d.range := by
    intro a ha
    obtain ⟨b,hb⟩ := hf ((g:A) * a) ha
    have he : algebraMap k[X] A q * A.δ b = a := by
      rw [hb, ← mul_assoc, ← hu.unit_spec]
      simp [g]
    exact ⟨⟨b,(smul_delta_mem_iff hq hz hn).mp (by rw [Algebra.smul_def, he]; exact a.2)⟩,
      Subtype.ext he⟩
  have := A.finite_W n
  have := A.finite_W m
  rw [show (S.card : ℤ)-1 = m-n by omega, ← A.finrank_W_sub (by omega) (by omega),
    ← p.finrank_range_add_finrank_ker, ← d.finrank_range_add_finrank_ker]
  have h1 := Submodule.finrank_mono hp
  have h2 := p.range.finrank_le
  have h3 : finrank k d.ker ≠ 0 := fun h => hker (Submodule.finrank_eq_zero.mp h)
  omega
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.RCost.SplitDiagonal ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Module Function
open scoped TensorProduct
variable {k : Type} [Field k] {L : Line k} {A T : Cover L}
namespace Cover
section Casimir
variable {J : Type} [Fintype J] (b : Basis J L.R A)
public def casimir (g g' : A →ₐ[L.R] T) : T :=
  ∑ j, g (b j) * g' (A.traceDual b j)
theorem casimir_idempotent (g g' : A →ₐ[L.R] T) :
    IsIdempotentElem (casimir b g g') :=
  (A.dual b).idempotent (Sol.equivAlgHom.symm g) (Sol.equivAlgHom.symm g')
theorem casimir_self (g : A →ₐ[L.R] T) : casimir b g g = 1 :=
  (A.dual b).dot_self (Sol.equivAlgHom.symm g)
theorem point_casimir_zero_iff {K : Type} [CommRing K] [IsDomain K]
    {ι : k →+* K} {z : K} (p : T.Fiber ι z) (g g' : A →ₐ[L.R] T) :
    p.val (casimir b g g') = 0 ↔ pullFiber g p ≠ pullFiber g' p := by
  have hz : IsUnit (L.d.eval₂ ι z) := p.property ▸ T.eval_isUnit p.val
  let e := A.fiberEquiv z hz
  rw [← e.injective.ne_iff]
  simp only [casimir, map_sum, map_mul]
  change ∑ j, (e (pullFiber g p)) (b j) * (e (pullFiber g' p)) (A.traceDual b j)
    = 0 ↔ _
  constructor
  · intro h h'
    rw [h', (A.dual b).dot_self] at h
    exact one_ne_zero h
  · exact (A.dual b).dot_zero
end Casimir
variable {I : Type*} {f : I → A →ₐ[L.R] T}
theorem Splits.casimir [DecidableEq I] (h : Splits f)
    {J : Type} [Fintype J] (b : Basis J L.R A) (i i' : I) :
    ∑ j, f i (b j) * f i' (A.traceDual b j) = if i = i' then 1 else 0 := by
  split
  next e => subst i'; exact casimir_self ..
  next e =>
    apply T.pt_ext (algebraMap k (AlgebraicClosure k))
    intro p
    rw [map_zero]
    exact (point_casimir_zero_iff b ⟨p,rfl⟩ ..).mpr ((h ⟨p,rfl⟩).injective.ne e)
variable [Fintype I]
theorem Splits.of_fiber_split {K : Type} [CommRing K] [IsDomain K]
    {ι : k →+* K} {z : K} {S : Type} {x : S → T.Fiber ι z}
    (hi : Fintype.card I = A.deg)
    (hx : T.IsSplitting x)
    (h : ∀ s, Injective fun i => pullFiber (f i) (x s)) :
    Splits f := by
  intro E _ _ ι' z' p
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  have hz : L.d.eval₂ ι' z' ≠ 0 := p.property ▸ (T.eval_isUnit p.val).ne_zero
  constructor
  · intro i i' he
    by_contra hn
    have ha : Cover.casimir A.basis (f i) (f i') = 0 :=
      hx.idempotent_zero (casimir_idempotent ..) fun s =>
        (point_casimir_zero_iff _ (x s) ..).mpr ((h s).ne hn)
    exact (point_casimir_zero_iff A.basis p (f i) (f i')).mp (by rw [ha, map_zero]) he
  · rw [A.card_fiber hz, hi]
theorem Splits.of_fiber {K : Type} [Field K] [IsAlgClosed K]
    {ι : k →+* K} {z : K}
    (hi : Fintype.card I = A.deg)
    (hz : L.d.eval₂ ι z ≠ 0)
    (h : ∀ p : T.Fiber ι z, Injective fun i => pullFiber (f i) p) :
    Splits f :=
  Splits.of_fiber_split hi (T.isSplitting hz) h
theorem SplitBy.of_fiber (f : I → A →ₐ[L.R] T)
    {K : Type} [Field K] [IsAlgClosed K] {ι : k →+* K} {z : K}
    (hi : Fintype.card I = A.deg)
    (hz : L.d.eval₂ ι z ≠ 0)
    (h : ∀ p : T.Fiber ι z, Injective fun i => pullFiber (f i) p) :
    A.SplitBy T :=
  Splits.splitBy (Splits.of_fiber hi hz h) (Fintype.equivFinOfCardEq hi)
end Cover
namespace RCost.Short
open Polynomial
public abbrev D (L : Line k) : ℕ := L.d.natDegree + 1
public abbrev B (L : Line k) : ℕ := D L + D L
public abbrev pred (L : Line k) : ℕ := D L + L.d.natDegree
public abbrev top (L : Line k) : ℕ := B L + B L
public abbrev mid (L : Line k) : ℕ := B L + D L
public abbrev TW (A T : Cover L) (b : ℕ) := A.W b ⊗[k] T.W b
section Mult
variable (A) {m n : ℕ}
public abbrev punct : A := algebraMap k[X] A L.d
theorem punct_unit : IsUnit (punct A) := by
  rw [punct, IsScalarTower.algebraMap_apply k[X] L.R A]
  exact L.d_unit.map _
theorem map_punct (f : A →ₐ[L.R] T) : f (punct A) = punct T :=
  (f.restrictScalars k[X]).commutes _
public def mulPunct (h : m + D L ≤ n) : A.W m →ₗ[k] A.W n :=
  (LinearMap.mulLeft k (punct A)).restrict fun _ hx =>
    A.W_mono (show (D L : ℤ) + (m : ℤ) ≤ n by omega)
      (Cover.mul_mem_W (A.polynomial_mem_W (by intro; dsimp [D]; omega)) hx)
@[simp] theorem mulPunct_apply (h : m + D L ≤ n) (x : A.W m) :
    (mulPunct A h x).val = punct A * x.val := rfl
theorem mulPunct_injective (h : m + D L ≤ n) : Injective (mulPunct A h) :=
  fun _ _ e => Subtype.ext ((punct_unit A).mul_right_inj.mp (congrArg Subtype.val e))
public abbrev mulLow : A.W (D L) →ₗ[k] A.W (B L) := mulPunct A le_rfl
public abbrev mulHigh : A.W (mid L) →ₗ[k] A.W (top L) :=
  mulPunct A (by unfold mid top B; omega)
public abbrev H := (A.W (B L)) ⧸ LinearMap.range (mulLow A)
public abbrev toH : A.W (B L) →ₗ[k] H A := Submodule.mkQ _
theorem toH_surjective : Surjective (toH A) := Submodule.mkQ_surjective _
public abbrev centered (c : k) : A := A.t - algebraMap k A c
theorem centered_mem (c : k) : centered A c ∈ A.W 1 :=
  (A.W _).sub_mem A.t_mem_W (by
    simpa [Algebra.smul_def] using (A.W 1).smul_mem c
      (A.W_mono (show (0:ℤ) ≤ 1 by decide) A.one_mem_W))
theorem centered_pow_mem (c : k) (j : ℕ) : centered A c ^ j ∈ A.W j := by
  induction j with
  | zero => simpa using A.one_mem_W
  | succ _ ih => simpa [pow_succ] using Cover.mul_mem_W ih (centered_mem A c)
public def shift (c : k) (j : ℕ) (h : m + j ≤ n) : A.W m →ₗ[k] A.W n :=
  (LinearMap.mulLeft k (centered A c ^ j)).restrict fun _ hx =>
    A.W_mono (show (j:ℤ) + m ≤ n by omega) (Cover.mul_mem_W (centered_pow_mem ..) hx)
@[simp] theorem shift_apply (c : k) (j : ℕ) (h : m + j ≤ n) (x : A.W m) :
    (shift A c j h x).val = centered A c ^ j * x.val := rfl
theorem map_centered (f : A →ₐ[L.R] T) (c : k) : f (centered A c) = centered T c := by
  rw [centered, centered, map_sub,
    show f A.t = T.t from f.commutes _,
    show f (algebraMap k A c) = _ from (f.restrictScalars k).commutes c]
public abbrev raise (c : k) (b : ℕ) : A.W b →ₗ[k] A.W (b+1 : ℕ) :=
  shift A c 1 le_rfl
public abbrev up (b : ℕ) : A.W b →ₗ[k] A.W (b+1 : ℕ) :=
  Submodule.inclusion (A.W_mono (by omega))
@[simp] theorem up_apply (b : ℕ) (x : A.W b) : (up A b x).val = x.val := rfl
variable (T)
local instance (b : ℕ) : AddCommGroup (TW A T b) := inferInstance
local instance (b : ℕ) : Module k (TW A T b) := inferInstance
public def diff (c : k) (b : ℕ) : TW A T b →ₗ[k] TW A T (b+1) :=
  TensorProduct.map (raise A c b) (up T b) - TensorProduct.map (up A b) (raise T c b)
theorem diff_tmul (c : k) (b : ℕ) (x : A.W b) (y : T.W b) :
    diff A T c b (x ⊗ₜ y) = raise A c b x ⊗ₜ up T b y - up A b x ⊗ₜ raise T c b y := by
  rw [diff, LinearMap.sub_apply, TensorProduct.map_tmul, TensorProduct.map_tmul]
end Mult
section Diagonal
variable {I : Type} (f : I → A →ₐ[L.R] T)
public def diag (b : ℕ) : TW A T b →ₗ[k] (I → T.W (b+b : ℕ)) :=
  TensorProduct.lift (LinearMap.mk₂ k
    (fun x y i => ⟨f i x * y, by
      rw [Nat.cast_add]
      exact Cover.mul_mem_W (Cover.map_mem_W (f i) x.property) y.property⟩)
    (by intros; ext; simp [add_mul])
    (fun r x y => funext fun i => Subtype.ext <| by
      change f i (r • x.val) * y.val = r • _
      rw [show f i (r • x.val) = _ from map_smul ((f i).restrictScalars k) r x.val]
      exact smul_mul_assoc ..)
    (by intros; ext; simp [mul_add])
    (fun r x y => funext fun i => Subtype.ext <| mul_smul_comm ..))
theorem diag_tmul (b : ℕ) (x : A.W b) (y : T.W b) (i) :
    (diag f b (x ⊗ₜ y) i).val = f i x * y := by
  rw [diag, TensorProduct.lift.tmul]; rfl
theorem diag_diff (c : k) (b : ℕ) (x : TW A T b) :
    diag f (b+1) (diff A T c b x) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add _ _ ih ih' => rw [map_add, map_add, ih, ih', add_zero]
  | tmul x y =>
    rw [diff_tmul, map_sub, sub_eq_zero]
    ext i
    rw [diag_tmul, diag_tmul, up_apply, up_apply, raise, raise, shift_apply, shift_apply,
      pow_one, pow_one, map_mul, map_centered]
    ac_rfl
public abbrev Image := LinearMap.range (diag f (B L))
public abbrev onto : TW A T (B L) →ₗ[k] Image f := LinearMap.rangeRestrict _
theorem diag_sum {S : Type} (b : ℕ) (s : Finset S)
    (z : S → TW A T b) (i) :
    (diag f b (∑ j ∈ s, z j) i).val = ∑ j ∈ s, (diag f b (z j) i).val := by
  rw [map_sum, Finset.sum_apply, Submodule.coe_sum]
theorem exists_diag_mul {S : Type} (G : T.Frame S)
    (b : ℕ) (hw : ∀ s, G.wt s ≤ b)
    {m : ℕ} (hm : m ≤ b) {a : A} (ha : a ∈ A.W m)
    {y : T} (hy : y ∈ T.W ((b:ℤ)+b-m)) :
    ∃ z : TW A T b, ∀ i, (diag f b z i).val = f i a * y := by
  let n := (b:ℤ)+b-m
  have := G.finiteIndex
  let := Fintype.ofFinite S
  let e := G.WBasis n
  have monomial (s : G.WIdx n) :
      ∃ z : TW A T b, ∀ i, (diag f b z i).val = f i a * (e s).val := by
    obtain ⟨s,j⟩ := s
    let l := min j.val (b-m)
    let r := j.val - l
    have hl : (l:ℤ) + m ≤ b := by unfold l; omega
    have hr : (r:ℤ) + G.wt s ≤ b := by
      have := hw s
      have hj := j.isLt
      unfold r l
      unfold n at *
      omega
    have hj : l+r = j.val := by unfold r l; omega
    let u : A.W b := ⟨A.t ^ l * a, A.W_mono hl
      (Cover.mul_mem_W (A.t_pow_mem_W l) ha)⟩
    let v : T.W b := ⟨T.t ^ r * G s, T.W_mono hr
      (Cover.mul_mem_W (T.t_pow_mem_W r) (G.mem_W s))⟩
    refine ⟨u ⊗ₜ v, fun i => ?_⟩
    rw [diag_tmul, G.WBasis_apply]
    change f i (A.t ^ l * a) * (T.t ^ r * G s) = f i a * (T.t ^ j.val * G s)
    rw [map_mul, map_pow, show f i A.t = T.t from (f i).commutes _, ← hj, pow_add]
    ac_rfl
  choose z hz using monomial
  let c := e.repr ⟨y,hy⟩
  refine ⟨∑ s, c s • z s, fun i => ?_⟩
  rw [diag_sum]
  calc
    _ = f i a * (∑ s, c s • e s).val := by
      rw [Submodule.coe_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, Pi.smul_apply, Submodule.coe_smul_of_tower, hz,
        Submodule.coe_smul_of_tower, mul_smul_comm]
    _ = _ := by rw [e.sum_repr]
public structure GoodFrame {S : Type} (F : A.Frame S) : Prop where
  weight (s) : F.wt s ≤ D L
  dual (s) : punct A * A.traceDual F.toBasis s ∈ A.W ((D L:ℤ) - F.wt s)
public def Contains : Prop := ∀ y : I → T.W (mid L), (fun i => mulHigh T (y i)) ∈ Image f
theorem contains_of_splits [Fintype I] (hf : Cover.Splits f)
    {S R : Type} {F : A.Frame S} {G : T.Frame R} (hF : GoodFrame F) (hG : GoodFrame G) :
    Contains f := by
  classical
  have := F.finiteIndex
  let := Fintype.ofFinite S
  have hdb : D L ≤ B L := Nat.le_add_right ..
  intro y
  let a := A.traceDual F.toBasis
  let v (j : I) (s : S) := f j (punct A * a s) * (y j).val
  have hv j s : v j s ∈ T.W ((B L:ℤ) + B L - F.wt s) :=
    T.W_mono (by show (D L:ℤ) - F.wt s + mid L ≤ _; unfold mid B; omega)
      (Cover.mul_mem_W (Cover.map_mem_W (f j) (hF.dual s)) (y j).property)
  choose z hz using fun j s => exists_diag_mul f G (B L)
    (fun r => (hG.weight r).trans hdb) ((hF.weight s).trans hdb) (F.mem_W s) (hv j s)
  refine ⟨∑ j, ∑ s, z j s, ?_⟩
  ext i
  simp_rw [diag_sum, hz]
  calc
    _ = ∑ j, (if i = j then 1 else 0) * (punct T * (y j).val) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hf.casimir F.toBasis i j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold v a
      rw [map_mul, map_punct]
      ac_rfl
    _ = _ := by simp [mulHigh]; rfl
namespace Contains
variable {f} (hc : Contains f)
public def bulk : (I → T.W (mid L)) →ₗ[k] Image f :=
  (LinearMap.pi fun i => (mulHigh T).comp (LinearMap.proj i)).codRestrict _ hc
theorem bulk_apply (y : I → T.W (mid L)) (i) :
    (hc.bulk y).val i = mulHigh T (y i) := rfl
theorem bulk_injective : Injective hc.bulk :=
  fun _ _ e => funext fun i => mulPunct_injective _ (by unfold mid top B; omega)
    (congrFun (congrArg Subtype.val e) i)
local instance : AddCommGroup (Image f) := Submodule.addCommGroup (Image f)
local instance : Module k (Image f) := Submodule.module (Image f)
public abbrev Edge := Image f ⧸ LinearMap.range hc.bulk
public abbrev toEdge : Image f →ₗ[k] hc.Edge := Submodule.mkQ _
theorem toEdge_surjective : Surjective hc.toEdge := Submodule.mkQ_surjective _
theorem zero_left (x : A.W (D L)) (y : T.W (B L)) :
    hc.toEdge (onto f (mulLow A x ⊗ₜ y)) = 0 := by
  rw [toEdge, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let z : I → T.W (mid L) := fun i => ⟨f i x * y,
    T.W_mono (show (D L:ℤ)+B L ≤ mid L by unfold mid; omega)
      (Cover.mul_mem_W (Cover.map_mem_W (f i) x.property) y.property)⟩
  refine ⟨z, Subtype.ext ?_⟩
  ext i
  rw [bulk_apply]
  change punct T * (f i x.val * y.val) = (diag f _ _ i).val
  rw [diag_tmul]
  change _ = f i (punct A * x.val) * _
  rw [map_mul, map_punct, mul_assoc]
theorem zero_right (x : A.W (B L)) (y : T.W (D L)) :
    hc.toEdge (onto f (x ⊗ₜ mulLow T y)) = 0 := by
  rw [toEdge, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let z : I → T.W (mid L) := fun i => ⟨f i x * y,
    T.W_mono (show (B L:ℤ)+D L ≤ mid L by unfold mid; omega)
      (Cover.mul_mem_W (Cover.map_mem_W (f i) x.property) y.property)⟩
  refine ⟨z, Subtype.ext ?_⟩
  ext i
  rw [bulk_apply]
  change punct T * (f i x.val * y.val) = (diag f _ _ i).val
  rw [diag_tmul]
  exact mul_left_comm _ _ _
theorem descent_tensor
    {U V X Y Z : Type}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z]
    (u : U →ₗ[k] X) (v : V →ₗ[k] Y)
    (g : X ⊗[k] Y →ₗ[k] Z) (hs : Surjective g)
    (hl : ∀ a y, g (u a ⊗ₜ y) = 0) (hr : ∀ x b, g (x ⊗ₜ v b) = 0) :
    ∃ e : (X ⧸ LinearMap.range u) ⊗[k] (Y ⧸ LinearMap.range v) →ₗ[k] Z,
      Surjective e ∧ ∀ x y, e (Submodule.mkQ _ x ⊗ₜ Submodule.mkQ _ y) = g (x ⊗ₜ y) := by
  let g₁ := (LinearMap.range u).liftQ (TensorProduct.curry g) (by
    rintro _ ⟨a,rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.ext fun y => hl a y))
  let g₂ := (LinearMap.range v).liftQ g₁.flip (by
    rintro _ ⟨b,rfl⟩
    apply LinearMap.mem_ker.mpr
    refine LinearMap.ext fun x => ?_
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective _ x
    exact hr x b)
  let e := TensorProduct.lift g₂.flip
  have he (x y) : e (Submodule.mkQ _ x ⊗ₜ Submodule.mkQ _ y) = g (x ⊗ₜ y) := by
    unfold e
    rw [TensorProduct.lift.tmul]
    rfl
  refine ⟨e, fun z => ?_, he⟩
  obtain ⟨q,rfl⟩ := hs z
  refine ⟨TensorProduct.map (Submodule.mkQ _) (Submodule.mkQ _) q, ?_⟩
  induction q using TensorProduct.induction_on with
  | zero => simp
  | tmul => rw [TensorProduct.map_tmul, he]
  | add _ _ ih ih' => rw [map_add, map_add, map_add, ih, ih']
theorem edge_descent :
    ∃ e : H A ⊗[k] H T →ₗ[k] hc.Edge, Surjective e ∧
      ∀ x y, e (toH A x ⊗ₜ toH T y) = hc.toEdge (onto f (x ⊗ₜ y)) :=
  descent_tensor (mulLow A) (mulLow T) (hc.toEdge.comp (onto f))
    (hc.toEdge_surjective.comp (LinearMap.surjective_rangeRestrict _))
    hc.zero_left hc.zero_right
end Contains
end Diagonal
public class Frameable (A : Cover L) : Prop where
  exists_good : ∃ F : A.Frame (Fin A.deg), GoodFrame F
public abbrev twistCap (L : Line k) := 8 * D L
public abbrev cap (A : Cover L) := twistCap L * A.deg
variable (A) [Frameable A]
scoped instance (n : ℤ) : Module.Finite k (A.W n) := by
  obtain ⟨F,_⟩ := Frameable.exists_good (A := A)
  exact F.finite_W n
theorem dim_bound {n : ℕ} (hn : n < twistCap L) :
    finrank k (A.W n) ≤ cap A := by
  obtain ⟨F,_⟩ := Frameable.exists_good (A := A)
  rw [F.finrank_W]
  calc
    _ ≤ ∑ _ : Fin A.deg, twistCap L := Finset.sum_le_sum fun _ _ => by omega
    _ = _ := by simp [cap, mul_comm]
theorem dim_jump (n j : ℕ) (hn : D L ≤ n) :
    finrank k (A.W (n+j : ℕ)) = finrank k (A.W n) + j*A.deg := by
  obtain ⟨F,hF⟩ := Frameable.exists_good (A := A)
  rw [F.finrank_W, F.finrank_W, show j*A.deg = ∑ _ : Fin A.deg, j by simp [mul_comm],
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by have := hF.weight i; omega
theorem dim_H : finrank k (H A) ≤ cap A :=
  le_trans (Submodule.finrank_quotient_le _) (dim_bound A (by unfold twistCap B D; omega))
variable (T) [Frameable T]
theorem dim_TW {n : ℕ} (hn : n < twistCap L) :
    finrank k (TW A T n) ≤ cap A * cap T := by
  unfold TW
  rw [finrank_tensorProduct]
  exact Nat.mul_le_mul (dim_bound A hn) (dim_bound T hn)
theorem dim_H_tensor : finrank k (H A ⊗[k] H T) ≤ cap A * cap T := by
  rw [finrank_tensorProduct]
  exact Nat.mul_le_mul (dim_H A) (dim_H T)
variable {A T} {I : Type} (f : I → A →ₐ[L.R] T)
theorem dim_image : finrank k (Image f) ≤ cap A * cap T :=
  (LinearMap.finrank_range_le _).trans (dim_TW A T (by unfold B twistCap D; omega))
theorem dim_edge [Finite I] (hc : Contains f) : finrank k hc.Edge ≤ cap A * cap T :=
  (Submodule.finrank_quotient_le _).trans (dim_image f)
theorem contains [Fintype I] (hf : Cover.Splits f) : Contains f :=
  contains_of_splits f hf Frameable.exists_good.choose_spec Frameable.exists_good.choose_spec
end RCost.Short
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.RCost.TraceSplit ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover
open Polynomial Module
variable {k : Type} [Field k] {L : Line k} {A : Cover L} {ι : Type}
variable {R : Type} [CommRing R] {σ : k →+* R} {z : R}
variable {I : Type} [Fintype I]
theorem IsSplitting.eval₂_tracePoly {x : I → A.Fiber σ z} (h : A.IsSplitting x)
    (F : A.Frame ι) {u : A} (hu : u ∈ A.reg) :
    (A.tracePoly u).eval₂ σ z = ∑ i, (x i).1 u := by
  rw [← h.trace, ← F.eval₂_tracePoly _ hu]
  simp
variable {K : Type} [Field K] {M : Line K} {B : Cover M} {τ : k →+* K}
theorem Change.tracePoly (e : Change τ A B) (F : A.Frame ι)
    {u : A} (hu : u ∈ A.reg) : B.tracePoly (e u) = (A.tracePoly u).map τ := by
  change M.poly (Algebra.trace M.R B (e u)) = _
  rw [e.trace, ← F.algebraMap_tracePoly hu, e.line.hom_poly, M.poly_algebraMap]
theorem Frame.zero_of_tracePoly (F : A.Frame ι)
    {u : A} (hu : u ∈ A.reg) (h : ∀ i, A.tracePoly (u * F i) = 0) :
    u = 0 := by
  apply (A.traceDual F.toBasis).repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply, ← (A.dual F.toBasis).symm.trace,
    ← F.algebraMap_tracePoly (A.reg.mul_mem hu (F.mem_reg i)), h, map_zero]
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.RCost.TaylorSplit ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover
open scoped Polynomial
open PowerSeries
variable {k : Type} [Field k] {L : Line k} {A : Cover L} {ι : Type}
variable {R : Type} [CommRing R] {σ : k →+* R} {z : R}
variable {I : Type} [Fintype I]
public def fiberTaylor (p : A.Fiber σ z) : A.Fiber (C.comp σ) (C z + X) :=
  ⟨A.taylor p.1, by change A.taylor p.1 A.t = _; rw [A.taylor_t, p.2]⟩
namespace IsSplitting
variable {x : I → A.Fiber σ z} (h : A.IsSplitting x)
include h
variable [Nontrivial R]
theorem taylor : A.IsSplitting (fun i => fiberTaylor (x i)) := by
  classical
  have hz : IsUnit (L.d.eval₂ (C.comp σ) (C z + X)) := by
    rw [isUnit_iff_constantCoeff, Polynomial.hom_eval₂, ← RingHom.comp_assoc]
    simpa using h.good
  let b := (Module.finBasisOfFinrankEq L.R A h.card.symm).reindex (Fintype.equivFin I).symm
  rw [iff_isUnit_det b hz, isUnit_iff_constantCoeff, RingHom.map_det]
  convert (iff_isUnit_det b h.good).mp h using 2
  ext i j
  exact A.constantCoeff_taylor _ _
end IsSplitting
theorem coe_taylor_map (f : k[X]) :
    (Polynomial.taylor z (f.map σ) : R⟦X⟧) = f.eval₂ (C.comp σ) (C z + X) := by
  suffices Polynomial.coeToPowerSeries.ringHom.comp ((Polynomial.taylorAlgHom z).toRingHom.comp
      (Polynomial.mapRingHom σ)) = Polynomial.eval₂RingHom (C.comp σ) (C z + X) from
    DFunLike.congr_fun this f
  apply Polynomial.ringHom_ext <;> simp [add_comm]
namespace IsSplitting
variable {x : I → A.Fiber σ z} (h : A.IsSplitting x)
variable [Nontrivial R]
include h
theorem tracePoly_taylor (F : A.Frame ι)
    {u : A} (hu : u ∈ A.reg) :
    (Polynomial.taylor z ((A.tracePoly u).map σ) : R⟦X⟧) =
      ∑ i, A.taylor (x i).1 u := by
  rw [coe_taylor_map]
  exact h.taylor.eval₂_tracePoly F hu
theorem trace_taylor_poly {u : A} {f : k[X]}
    (hf : algebraMap k[X] L.R f = Algebra.trace L.R A u) :
    (Polynomial.taylor z (f.map σ) : R⟦X⟧) =
      ∑ i, A.taylor (x i).1 u := by
  have := h.taylor.trace u
  rw [← hf, L.sol_poly, L.eval_t, ← coe_taylor_map] at this
  exact this
theorem coordPoly_taylor (F : A.Frame ι)
    {u : A} (hu : u ∈ A.reg) (j : ι) :
    (Polynomial.taylor z ((F.coordPoly j u).map σ) : R⟦X⟧) =
      ∑ i, A.taylor (x i).1 u * A.taylor (x i).1 (A.traceDual F.toBasis j) := by
  simp_rw [← map_mul]
  apply h.trace_taylor_poly
  rw [A.trace_traceDual, F.algebraMap_coordPoly hu]
end IsSplitting
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.RCost.Wjets ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover
open Polynomial Module
variable {k : Type} [Field k] {L : Line k} {A : Cover L}
variable {m n : ℤ} {u : A}
section scalar
variable (A)
public def Wpoly (m n : ℤ) (f : k[X]) (hf : f.natDegree + m ≤ n) :
    A.W m →ₗ[k] A.W n where
  toFun u := ⟨algebraMap k[X] A f * (u : A), A.W_mono hf <|
    mul_mem_W (A.polynomial_mem_W (fun _ => le_rfl)) u.property⟩
  map_add' _ _ := Subtype.ext (mul_add ..)
  map_smul' _ _ := Subtype.ext (mul_smul_comm ..)
@[simp] theorem Wpoly_val {f : k[X]} (hf : f.natDegree + m ≤ n)
    (u : A.W m) :
    (A.Wpoly m n f hf u : A) = algebraMap k[X] A f * (u : A) := rfl
theorem mul_poly_injective {f : k[X]} (hne : f ≠ 0) :
    Function.Injective ((algebraMap k[X] A f) * ·) := by
  rw [IsScalarTower.algebraMap_apply k[X] L.R A]
  simp_rw [← Algebra.smul_def]
  exact smul_right_injective A ((map_ne_zero_iff _ L.injective).mpr hne)
theorem Wpoly_injective {f : k[X]} (hf : f.natDegree + m ≤ n)
    (hne : f ≠ 0) :
    Function.Injective (A.Wpoly m n f hf) :=
  fun _ _ h => Subtype.ext <| A.mul_poly_injective hne (congrArg Subtype.val h)
public def Wshift (c : k) (l : ℕ) (hlt : l + m ≤ n) : A.W m →ₗ[k] A.W n :=
  A.Wpoly m n ((X - C c)^l) (by simpa using hlt)
theorem algebraMap_shift (c : k) (l : ℕ) :
    algebraMap k[X] A ((X - C c)^l) =
      (A.t - algebraMap k A c)^l := by
  rw [map_pow, map_sub, ← t_eq, ← algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]
theorem shift_mem (c : k) (l : ℕ) :
    (A.t - algebraMap k A c)^l ∈ A.W l := by
  rw [← A.algebraMap_shift]
  exact A.polynomial_mem_W (fun _ => by simp)
@[simp] theorem Wshift_val (c : k) (l : ℕ) (hlt : l + m ≤ n)
    (u : A.W m) :
    (A.Wshift c l hlt u : A) = (A.t - algebraMap k A c)^l * (u : A) := by
  rw [Wshift, Wpoly_val, algebraMap_shift]
theorem Wshift_injective (c : k) (l : ℕ) (hlt : l + m ≤ n) :
    Function.Injective (A.Wshift c l hlt) :=
  A.Wpoly_injective _ (pow_ne_zero l (X_sub_C_ne_zero _))
end scalar
public def Wjets (A : Cover L) (m : ℤ) (c : k) (l : ℕ) :
    A.W m →ₗ[k] (A.Fiber (.id k) c × Fin l → k) :=
  A.jets c l ∘ₗ (A.W m).subtype
theorem Wjets_apply (c : k) (l : ℕ) (x : A.W m) :
    A.Wjets m c l x = A.jets c l x := rfl
variable {ι : Type} {c : k} {l : ℕ}
theorem jets_shift_zero (c : k) (l : ℕ) (u : A) :
    A.jets c l ((A.t - algebraMap k A c)^l * u) = 0 := by
  ext i
  rw [jets_shift, if_neg (not_le.mpr i.2.isLt)]
  rfl
namespace Frame
variable (F : A.Frame ι) (hs : A.IsSplitting (fun p : A.Fiber (.id k) c => p))
include hs
theorem dvd_coordPoly_of_jets_zero (hu : u ∈ A.reg) (hz : A.jets c l u = 0) (i : ι) :
    (X - C c)^l ∣ F.coordPoly i u := by
  have hd : PowerSeries.X ^ l ∣ (Polynomial.taylor c (F.coordPoly i u) : PowerSeries k) := by
    rw [← Polynomial.map_id (p := F.coordPoly i u), hs.coordPoly_taylor F hu]
    exact Finset.dvd_sum (fun p _ => dvd_mul_of_dvd_left
      (PowerSeries.X_pow_dvd_iff.mpr ((A.jets_zero_iff ..).mp hz p)) _)
  rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
  simpa [taylor_apply] using PowerSeries.X_pow_dvd_iff.mp hd
include F
theorem jets_zero_iff (hu : u ∈ A.W m) :
    A.jets c l u = 0 ↔
      ∃ v ∈ A.W (m - l), u = (A.t - algebraMap k A c)^l * v := by
  constructor
  · intro hz
    have := F.finiteIndex
    let := Fintype.ofFinite ι
    choose f hf using F.dvd_coordPoly_of_jets_zero hs hu.1 hz
    let v := ∑ i, f i • F i
    have hv : v ∈ A.reg :=
      A.reg.sum_mem (fun i _ => A.reg.smul_mem (F.mem_reg i) _)
    have h : algebraMap k[X] A ((X - C c)^l) * v = u := by
      simp only [v, ← Algebra.smul_def, Finset.smul_sum, smul_smul, ← hf]
      exact F.sum_coordPoly hu.1
    refine ⟨v, ?_, (A.algebraMap_shift c l ▸ h.symm)⟩
    have := (F.mul_mem_W_iff (pow_ne_zero l (X_sub_C_ne_zero c)) hv).mp (h.symm ▸ hu)
    simpa using this
  · rintro ⟨v, _, rfl⟩; exact jets_shift_zero ..
theorem zero_of_jets_zero (hlt : m < l) (hu : u ∈ A.W m) (hz : A.jets c l u = 0) :
    u = 0 := by
  obtain ⟨v, hv, rfl⟩ := (F.jets_zero_iff hs hu).mp hz
  rw [F.W_neg (by omega), Submodule.mem_bot] at hv
  rw [hv, mul_zero]
theorem Wjets_injective (hlt : m < l) :
    Function.Injective (A.Wjets m c l) :=
  (injective_iff_map_eq_zero _).mpr fun x hx =>
    Subtype.ext (F.zero_of_jets_zero hs hlt x.property hx)
theorem ker_Wjets (he : l + n = m) :
    LinearMap.ker (A.Wjets m c l) =
      LinearMap.range (A.Wshift c l he.le) := by
  ext x : 1
  rw [LinearMap.mem_ker, Wjets_apply, F.jets_zero_iff hs x.property,
    show m - l = n by omega, LinearMap.mem_range]
  simp only [Subtype.ext_iff, Wshift_val, Subtype.exists]
  simp [eq_comm]
theorem finrank_range_Wjets (m : ℤ) (l : ℕ) :
    finrank k (LinearMap.range (A.Wjets m c l)) + finrank k (A.W (m - l)) =
      finrank k (A.W m) := by
  have := F.finite_W m
  have := (A.Wjets m c l).finrank_range_add_finrank_ker
  rwa [F.ker_Wjets hs (n := m - l) (by omega),
    LinearMap.finrank_range_of_inj (A.Wshift_injective ..)] at this
omit hs in
theorem finrank_add_deg (hlt : ∀ i, (F.wt i : ℤ) + l ≤ m + 1) :
    finrank k (A.W (m - l)) + A.deg * l = finrank k (A.W m) := by
  have := F.finiteIndex
  let := Fintype.ofFinite ι
  have e : A.deg * l = ∑ _i : ι, l := by
    simp [deg, finrank_eq_card_basis F.toBasis]
  rw [F.finrank_W, F.finrank_W, e, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  specialize hlt i
  omega
theorem Wjets_surjective (hlt : ∀ i, (F.wt i : ℤ) + l ≤ m + 1) :
    Function.Surjective (A.Wjets m c l) := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, hs.card]
  have := F.finrank_add_deg hlt
  have := F.finrank_range_Wjets hs m l
  omega
omit hs in
theorem finrank_W_le (m : ℤ) :
    finrank k (A.W m) ≤ A.deg * (m + 1).toNat := by
  have := F.finiteIndex
  let := Fintype.ofFinite ι
  rw [F.finrank_W, deg, finrank_eq_card_basis F.toBasis]
  simpa using (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => show (m - F.wt i + 1).toNat ≤ (m + 1).toNat by omega))
end Frame
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.RCost.LocalJet ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost
open Cover PowerSeries
open scoped Polynomial
variable {k : Type} [Field k] {L : Line k} {A : Cover L} {c : k}
public abbrev D (L : Line k) := L.d.natDegree + 1
public abbrev Sheet (A : Cover L) (c : k) := A.Fiber (.id k) c
public abbrev J (A : Cover L) (c : k) (l : ℕ) := Sheet A c × Fin l
public abbrev Ordinary (A : Cover L) (c : k) :=
  A.IsSplitting (fun p : Sheet A c => p)
theorem D_pos (L : Line k) : 0 < D L := Nat.succ_pos _
public def Framed (A : Cover L) : Prop :=
  ∃ F : A.Frame (Fin A.deg), (∀ i, F.wt i ≤ D L) ∧
    ∀ i, L.d • A.traceDual F.toBasis i ∈ A.W (D L - (F.wt i : ℤ))
public def jet (p : Sheet A c) (i : ℕ) : A →ₗ[k] k where
  toFun f := coeff i (A.taylor p.val f)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp [taylor_smul]
theorem jet_apply (p : Sheet A c) (i : ℕ) (f : A) :
    jet p i f = coeff i (A.taylor p.val f) := rfl
theorem jet_shift (p : Sheet A c) (i j : ℕ) (f : A) :
    jet p i ((A.t - algebraMap k A c)^j * f) =
      if j ≤ i then jet p (i-j) f else 0 := by
  simp only [jet_apply, map_mul, map_pow, A.fiber_taylor_sub, coeff_X_pow_mul']
public def tail (c : k) (l j : ℕ) (f : A) : J A c l → k :=
  fun i => jet i.1 (j + i.2.val) f
public structure Witness (g : A) : Prop where
  clear : L.d • g ∈ A.W (D L)
  test {f : A} {n : ℤ} (hf : f ∈ A.W n) :
    Algebra.trace L.R A (f * g) ∈ L.Bdd n
section Formula
variable {ι : Type} [Fintype ι] (F : A.Frame ι) (r : ι → k[X])
theorem witness_sum (hd : ∀ i,
      L.d • A.traceDual F.toBasis i ∈ A.W (D L - (F.wt i : ℤ)))
    (hr : ∀ i, (r i).natDegree ≤ F.wt i) :
    Witness (∑ i, r i • A.traceDual F.toBasis i) where
  clear := by
    rw [Finset.smul_sum]
    refine (A.W _).sum_mem (fun i _ => ?_)
    rw [smul_comm, Algebra.smul_def]
    exact A.W_mono (show F.wt i + (D L - (F.wt i : ℤ)) ≤ D L by omega)
      (mul_mem_W (A.polynomial_mem_W (fun _ => by exact_mod_cast hr i)) (hd i))
  test {f n} hf := by
    rw [Finset.mul_sum, map_sum]
    refine (L.Bdd _).sum_mem (fun i _ => ?_)
    rw [mul_smul_comm, ← IsScalarTower.algebraMap_smul (R := k[X]) L.R,
      map_smul, smul_eq_mul, trace_traceDual]
    exact L.Bdd_mono (show F.wt i + (n - F.wt i) ≤ n by omega)
      (L.mul_mem_Bdd
        (L.algebraMap_mem_Bdd.mpr (fun _ => by exact_mod_cast hr i))
        (F.mem_W_iff.mp hf i))
private theorem reconstruct (hs : Ordinary A c)
    (z : Sheet A c → k⟦X⟧) (p : Sheet A c) :
    ∑ i, (∑ q : Sheet A c, z q * A.taylor q.1 (F i)) *
      A.taylor p.1 (A.traceDual F.toBasis i) = z p := by
  classical
  have h (q : Sheet A c) :
      ∑ i, A.taylor q.1 (F i) * A.taylor p.1 (A.traceDual F.toBasis i) =
        if q = p then 1 else 0 :=
    hs.taylor.dot F.toBasis q p
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, h]
  simp
end Formula
theorem witnesses (hs : Ordinary A c) (hF : Framed A)
    {m : ℕ} {z : Sheet A c → k⟦X⟧}
    (h : ∀ f ∈ A.W (m - 1 : ℤ),
      coeff m (∑ p, z p * A.taylor p.1 f) = 0) :
    ∃ g : A, Witness g ∧ ∀ p i, i ≤ m → jet p i g = coeff i (z p) := by
  obtain ⟨F, _, hd⟩ := hF
  let b (i : Fin A.deg) := ∑ p, z p * A.taylor p.1 (F i)
  let r (i : Fin A.deg) := Polynomial.taylor (-c) (trunc (m+1) (b i))
  refine ⟨_, witness_sum F r hd ?_, ?_⟩
  · intro i
    rw [Polynomial.natDegree_taylor, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_trunc]
    split
    · have e := h _ (A.W_mono (by omega)
        (mul_mem_W (A.shift_mem c (m-n)) (F.mem_W i)))
      simp_rw [map_mul, map_pow, A.fiber_taylor_sub,
        mul_left_comm (z _) (X ^ _), ← Finset.mul_sum] at e
      rwa [coeff_X_pow_mul', if_pos (by omega), show m-(m-n) = n by omega] at e
    · rfl
  · intro p j hj
    rw [← reconstruct F hs z p, jet_apply, ← sub_eq_zero, ← map_sub]
    refine (X_pow_dvd_iff (n := m+1)).mp ?_ j (by omega)
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum (fun i _ => ?_)
    rw [Algebra.smul_def, map_mul, ← sub_mul, fiber_taylor_poly]
    apply dvd_mul_of_dvd_left
    change X ^ (m+1) ∣ (Polynomial.taylor c (r i) : k⟦X⟧) - b i
    refine X_pow_dvd_iff.mpr (fun k hk => ?_)
    simp [r, Polynomial.taylor_taylor, coeff_trunc, hk]
theorem Witness.zero_coeff (hs : Ordinary A c) {g : A} (hg : Witness g)
    {f : A} {n : ℕ} (hf : f ∈ A.W (n - 1 : ℤ)) :
    coeff n (∑ p : Sheet A c, A.taylor p.1 f * A.taylor p.1 g) = 0 := by
  obtain ⟨r, hr, e⟩ := L.mem_Bdd.mp (hg.test hf)
  simp_rw [← map_mul]
  rw [← hs.trace_taylor_poly e, Polynomial.map_id, Polynomial.coeff_coe]
  by_cases hz : r = 0
  · simp [hz]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rw [Polynomial.natDegree_taylor]
  specialize hr hz
  omega
public def row (c : k) (m : ℕ) (g : A) : J A c (m+1) → k :=
  fun i => jet i.1 (m-i.2.val) g
private theorem coeff_mul_split (f g : k⟦X⟧) (m j : ℕ) :
    coeff (j+m) (f*g) =
      (∑ i : Fin j, coeff (j+m-i.val) g * coeff i.val f) +
        (∑ i : Fin (m+1), coeff (m-i.val) g * coeff (j+i.val) f) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [show (j+m).succ = j+(m+1) from rfl, Finset.sum_range_add _ j (m+1), ← Fin.sum_univ_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range]
  simp [mul_comm, show ∀ i, j+m-(j+i) = m-i by omega]
theorem Witness.pair (hs : Ordinary A c) {g : A} (hg : Witness g)
    {m j : ℕ} {f : A} (hf : f ∈ A.W (m - 1 + (j : ℤ))) :
    row c m g ⬝ᵥ tail c (m+1) j f =
      -∑ i : J A c j, jet i.1 (j + m - i.2.val) g * A.jets c j f i := by
  have h := hg.zero_coeff hs (n := j + m)
    (A.W_mono (by omega) hf)
  simp_rw [map_sum, coeff_mul_split, Finset.sum_add_distrib] at h
  rw [eq_neg_iff_add_eq_zero, add_comm, dotProduct,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact h
theorem witness_row (hs : Ordinary A c) (hF : Framed A)
    {m : ℕ} (r : J A c (m+1) → k)
    (h : ∀ f ∈ A.W (m - 1 : ℤ), r ⬝ᵥ A.jets c (m+1) f = 0) :
    ∃ g : A, Witness g ∧ row c m g = r := by
  let z (p : Sheet A c) :=
    mk (fun n => r (p, ⟨m-n, by omega⟩))
  have hz (p : Sheet A c) (i : Fin (m+1)) :
      coeff (m-i.val) (z p) = r (p, i) := by
    rw [coeff_mk]
    congr
    omega
  obtain ⟨g, hg, e⟩ := witnesses hs hF (m := m) (z := z) (by
    intro f hf
    rw [map_sum, ← h f hf, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [mul_comm]
    simpa [hz, jets_apply] using coeff_mul_split (A.taylor p.1 f) (z p) m 0)
  refine ⟨g, hg, ?_⟩
  funext ⟨p, i⟩
  exact (e p _ (Nat.sub_le m i.val)).trans (hz p i)
end RCost
end OAI.NumberTheory.Transcendence.Curves
namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost
open Cover PowerSeries
variable {k : Type} [Field k]
public structure Carry (α : AbsoluteValue k ℝ) (N : ℕ) (r : ℝ) : Prop where
  one : 1 ≤ r
  size : IsNonarchimedean α ∨ (N : ℝ) ≤ r
variable {α : AbsoluteValue k ℝ} {N : ℕ} {r M : ℝ}
namespace Carry
variable (h : Carry α N r)
include h
theorem nonneg : 0 ≤ r := zero_le_one.trans h.one
theorem mono {N' : ℕ} {r' : ℝ} (hN : N' ≤ N) (hr : r ≤ r') :
    Carry α N' r' :=
  ⟨h.one.trans hr, h.size.imp_right (fun h => (Nat.cast_le.mpr hN).trans (h.trans hr))⟩
theorem sum {ι : Type*} {s : Finset ι} {f : ι → k} (hs : s.card ≤ N)
    (hM : 0 ≤ M) (hf : ∀ i ∈ s, α (f i) ≤ M) :
    α (∑ i ∈ s, f i) ≤ r*M := by
  rcases h.size with hv | hN
  · refine le_trans ?_ (le_mul_of_one_le_left hM h.one)
    rcases Finset.eq_empty_or_nonempty s with rfl | ht
    · simpa using hM
    exact (hv.apply_sum_le_sup ht).trans (Finset.sup'_le _ _ hf)
  · refine (α.sum_le s f).trans ((Finset.sum_le_sum hf).trans ?_)
    simpa using mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hs).trans hN) hM
theorem add {x y : k} (hN : 2 ≤ N) (hx : α x ≤ M) (hy : α y ≤ M) :
    α (x + y) ≤ r*M := by
  simpa using h.sum (f := ![x,y]) (s := Finset.univ) (by simpa using hN)
    ((α.nonneg _).trans hx) (by intro i _; fin_cases i <;> assumption)
theorem sub {x y : k} (hN : 2 ≤ N) (hx : α x ≤ M) (hy : α y ≤ M) :
    α (x - y) ≤ r*M := by
  rw [sub_eq_add_neg]
  exact h.add hN hx (by rwa [α.map_neg])
end Carry
public def ShortPS (α : AbsoluteValue k ℝ) (l : ℕ) (f : k⟦X⟧) (M : ℝ) : Prop :=
  ∀ i, i < l → α (coeff i f) ≤ M
variable {l : ℕ}
namespace ShortPS
theorem mono {l' : ℕ} {M' : ℝ} {f : k⟦X⟧} (hf : ShortPS α l f M)
    (hl : l' ≤ l) (hM : M ≤ M') : ShortPS α l' f M' :=
  fun i hi => (hf i (hi.trans_le hl)).trans hM
theorem one : ShortPS α l 1 1 := by
  intro i hi
  rw [coeff_one]
  split <;> simp
theorem mul {f g : k⟦X⟧} {m : ℝ}
    (hf : ShortPS α l f m) (hg : ShortPS α l g M) (h : Carry α N r) (hl : l ≤ N) :
    ShortPS α l (f*g) (r*(m*M)) := by
  intro i hi
  have hm := (α.nonneg _).trans (hf i hi)
  have hM := (α.nonneg _).trans (hg i hi)
  rw [coeff_mul]
  apply h.sum (by simpa using (Nat.succ_le_of_lt (hi.trans_le hl))) (by positivity)
  rintro ⟨a,b⟩ hab
  have : a+b = i := by simpa using hab
  rw [map_mul]
  exact mul_le_mul (hf a (by omega)) (hg b (by omega)) (α.nonneg _) hm
end ShortPS
variable {L : Line k} {A : Cover L} {c : k} {f : A}
public def ShortJet (α : AbsoluteValue k ℝ) (c : k) (l : ℕ) (f : A) (M : ℝ) : Prop :=
  ∀ p : Sheet A c, ∀ i, i < l → α (jet p i f) ≤ M
namespace ShortJet
theorem mono {l' : ℕ} {M' : ℝ} (hf : ShortJet α c l f M)
    (hl : l' ≤ l) (hM : M ≤ M') : ShortJet α c l' f M' :=
  fun p i hi => (hf p i (hi.trans_le hl)).trans hM
theorem jets (hf : ShortJet α c l f M) (i : J A c l) :
    α (A.jets c l f i) ≤ M :=
  hf i.1 _ i.2.isLt
theorem of_jets (hf : ∀ i, α (A.jets c l f i) ≤ M) : ShortJet α c l f M :=
  fun p i hi => hf (p, ⟨i, hi⟩)
theorem of_row {m : ℕ} (hf : ∀ i, α (row c m f i) ≤ M) : ShortJet α c (m+1) f M := by
  intro p i hi
  rw [← show m - (m-i) = i by omega]
  exact hf (p, ⟨m-i, by omega⟩)
theorem ps (hf : ShortJet α c l f M) (p : Sheet A c) :
    ShortPS α l (A.taylor p.1 f) M :=
  hf p
theorem shift {l' : ℕ} (hf : ShortJet α c l f M) (hM : 0 ≤ M) (j : ℕ)
    (hl : l' ≤ j + l) :
    ShortJet α c l' ((A.t - algebraMap k A c)^j * f) M := by
  intro p i hi
  rw [jet_shift]
  split
  · exact hf p _ (by omega)
  · simpa
theorem of_shift {l' : ℕ} {j : ℕ}
    (hf : ShortJet α c l ((A.t - algebraMap k A c)^j * f) M)
    (hl : j + l' ≤ l) : ShortJet α c l' f M := by
  intro p i hi
  simpa [jet_shift] using hf p (i+j) (by omega)
end ShortJet
public def boundary (L : Line k) (c a : k) : k⟦X⟧ :=
  C a * (Polynomial.taylor c L.d : k⟦X⟧)
theorem taylor_boundary (p : Sheet A c) (a : k) (f : A) :
    A.taylor p.1 (a • L.d • f) = boundary L c a * A.taylor p.1 f := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul,
    taylor_algebraMap, fiber_taylor_poly, RingHom.id_apply, ← mul_assoc]
  rfl
public structure Boundary (α : AbsoluteValue k ℝ) (L : Line k) (c a : k) (l : ℕ)
    (r : ℝ) : Prop where
  unit : IsUnit (boundary L c a)
  short : ShortPS α l (boundary L c a) r
  inv : ShortPS α l (boundary L c a)⁻¹ r
namespace Boundary
variable {a : k} (hb : Boundary α L c a l r)
include hb
theorem mono {l' : ℕ} {r' : ℝ} (hl : l' ≤ l) (hr : r ≤ r') :
    Boundary α L c a l' r' :=
  ⟨hb.unit, hb.short.mono hl hr, hb.inv.mono hl hr⟩
theorem forward (h : Carry α N r) (hl : l ≤ N) (hf : ShortJet α c l f M) :
    ShortJet α c l (a • L.d • f) (r*(r*M)) := by
  intro p i hi
  rw [jet_apply, taylor_boundary]
  exact hb.short.mul (hf.ps p) h hl i hi
theorem backward (h : Carry α N r) (hl : l ≤ N) (hf : ShortJet α c l (a • L.d • f) M) :
    ShortJet α c l f (r*(r*M)) := by
  intro p i hi
  have := hb.inv.mul (hf.ps p) h hl i hi
  rwa [taylor_boundary, ← mul_assoc, PowerSeries.inv_mul_cancel _ (hb.unit.map constantCoeff).ne_zero,
    one_mul] at this
end Boundary
public structure Local (α : AbsoluteValue k ℝ) (A : Cover L) (c : k)
    (l : ℕ) (r : ℝ) : Prop where
  ord : Ordinary A c
  frame : Framed A
  carry : Carry α (l*(A.deg+1)) r
  boundary : ∃ a, Boundary α L c a l r
  grow {n : ℕ} (hn : n < l) {f : A} (hf : f ∈ A.W n) {M : ℝ}
    (hM : 0 ≤ M) (hs : ShortJet α c (n+1) f M) :
    ShortJet α c l f (r*M)
namespace Local
variable (h : Local α A c l r)
include h
theorem one : 1 ≤ r := h.carry.one
theorem nonneg : 0 ≤ r := h.carry.nonneg
theorem carry_l : Carry α l r :=
  h.carry.mono (by rw [Nat.mul_add, Nat.mul_one]; omega) le_rfl
theorem carry_j {j : ℕ} (hj : j ≤ l) :
    Carry α (Fintype.card (J A c j)) r := by
  refine h.carry.mono ?_ le_rfl
  rw [Fintype.card_prod, Fintype.card_fin, h.ord.card, Nat.mul_comm]
  exact Nat.mul_le_mul hj (by omega)
theorem witness (hl : D L < l) {g : A} (hg : Witness g) (hM : 0 ≤ M)
    (hs : ShortJet α c (D L + 1) g M) :
    ShortJet α c l g (r^5*M) := by
  obtain ⟨a, hb⟩ := h.boundary
  have := (hb.mono hl le_rfl).forward h.carry_l hl hs
  have hr := h.nonneg
  have := h.grow hl ((A.W _).smul_mem _ hg.clear) (by positivity) this
  exact (hb.backward h.carry_l le_rfl this).mono le_rfl (by apply le_of_eq; ring)
theorem dual_tail {m j : ℕ} (hm : D L ≤ m) (hl : j + m < l)
    (hf : f ∈ A.W (m - 1 + (j : ℤ))) (hM : 0 ≤ M) (hs : ShortJet α c j f M)
    {t : J A c (m+1) → k}
    (ht : ∀ x ∈ A.W (m-1 : ℤ), t ⬝ᵥ A.jets c (m+1) x = 0)
    (hb : ∀ i, α (t i) ≤ 1) :
    α (t ⬝ᵥ tail c (m+1) j f) ≤ r^6*M := by
  obtain ⟨g, hg, rfl⟩ := witness_row h.ord h.frame t ht
  have hgs : ShortJet α c l g (r^5) := by
    simpa only [mul_one] using h.witness (by omega) hg zero_le_one
      ((ShortJet.of_row hb).mono (Nat.succ_le_succ hm) le_rfl)
  rw [hg.pair h.ord hf, α.map_neg, show r^6*M = r*(r^5*M) by ring]
  have hr := h.nonneg
  refine (h.carry_j (j := j) (by omega)).sum (by simp) (by positivity)
    (fun i _ => ?_)
  rw [map_mul]
  exact mul_le_mul (hgs _ _ (by omega)) (hs.jets i) (α.nonneg _) (by positivity)
end Local
end RCost
end OAI.NumberTheory.Transcendence.Curves
namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost
open PowerSeries
open scoped Polynomial
variable {k : Type} [Field k] {α : AbsoluteValue k ℝ} {l : ℕ} {r : ℝ}
private theorem geometric_coeff (a : k) (n : ℕ) :
    coeff n (1 - C a * X)⁻¹ = a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := congrArg (coeff (n+1))
      (PowerSeries.mul_inv_cancel (1 - C a * X) (by simp)).symm
    rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul, ih] at h
    rw [pow_succ', ← sub_eq_zero, ← h]
    simp [coeff_one]
private theorem geometric_short (hr : 1 ≤ r) (a : k) (ha : α a ≤ r) :
    ShortPS α l (1 - C a * X) (r ^ l) ∧
      ShortPS α l (1 - C a * X)⁻¹ (r ^ l) := by
  constructor
  · intro i hi
    rw [map_sub, coeff_one, coeff_C_mul, coeff_X]
    have h : 1 ≤ r^l := one_le_pow₀ hr
    have h' := ha.trans (le_self_pow₀ hr (by omega : l ≠ 0))
    rcases i with _|_|i
    · simpa
    · simpa [α.map_neg]
    · simpa using zero_le_one.trans h
  · intro i hi
    rw [geometric_coeff, map_pow]
    exact (pow_le_pow_left₀ (α.nonneg _) ha _).trans (pow_le_pow_right₀ hr hi.le)
private def normPoly (c : k) (p : k[X]) : k⟦X⟧ :=
  C (p.eval c)⁻¹ * (Polynomial.taylor c p : k⟦X⟧)
private theorem normPoly_mul (c : k) (p q : k[X]) :
    normPoly c (p*q) = normPoly c p * normPoly c q := by
  simp [normPoly, Polynomial.taylor_mul]
  ring
private theorem normPoly_of_constant (c : k) {p : k[X]} (hp : p.natDegree = 0)
    (hne : p.eval c ≠ 0) : normPoly c p = 1 := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hp] at hne ⊢
  simp only [Polynomial.eval_C] at hne
  simp [normPoly, ← map_mul, hne]
private theorem normPoly_linear (c a : k) (hne : a - c ≠ 0) :
    normPoly c (Polynomial.X - Polynomial.C a) = 1 - C (a - c)⁻¹ * X := by
  have h : C (a - c)⁻¹ * (C a - C c) = 1 := by
    rw [← map_sub, ← map_mul, inv_mul_cancel₀ hne, map_one]
  simp [normPoly]
  rw [← neg_sub a c, inv_neg, map_neg]
  linear_combination h
private theorem normPoly_short [IsAlgClosed k] (h : Carry α l r)
    (c : k) (p : k[X]) (hd : ∀ a, α (a - c) < r⁻¹ → p.eval a ≠ 0) :
    ShortPS α l (normPoly c p) (r ^ ((l+1)*p.natDegree)) ∧
      ShortPS α l (normPoly c p)⁻¹ (r ^ ((l+1)*p.natDegree)) := by
  have hr : 0 < r := zero_lt_one.trans_le h.one
  generalize he : p.natDegree = n
  induction n generalizing p with
  | zero =>
    rw [normPoly_of_constant _ he (hd c (by simpa)), show (1 : k⟦X⟧)⁻¹ = 1 by
      simp,
      Nat.mul_zero, pow_zero]
    exact ⟨ShortPS.one, ShortPS.one⟩
  | succ n ih =>
    have hp : p ≠ 0 := by rintro rfl; simp at he
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p (by
      rw [Polynomial.degree_eq_natDegree hp, he]
      positivity)
    have hge : r⁻¹ ≤ α (a-c) := not_lt.mp (fun he => hd a he ha)
    have hne : a - c ≠ 0 := by intro e; simp [e] at hge; linarith
    have hle : α (a-c)⁻¹ ≤ r := by
      rw [map_inv₀]
      simpa using one_div_le_one_div_of_le (by positivity) hge
    obtain ⟨hab, hai⟩ := geometric_short (l := l) h.one _ hle
    obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr ha
    rw [Polynomial.natDegree_mul (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp),
      Polynomial.natDegree_X_sub_C] at he
    simp_rw [Polynomial.eval_mul] at hd
    obtain ⟨hqb, hqi⟩ := ih q (fun b hb => right_ne_zero_of_mul (hd b hb)) (by omega)
    rw [normPoly_mul, normPoly_linear _ _ hne, PowerSeries.mul_inv_rev,
      Nat.mul_add, Nat.mul_one, pow_add, pow_succ]
    exact ⟨(hab.mul hqb h le_rfl).mono le_rfl (by apply le_of_eq; ring),
      (hqi.mul hai h le_rfl).mono le_rfl (by apply le_of_eq; ring)⟩
theorem boundary_unit {L : Line k} {c a : k} (hc : L.d.eval c ≠ 0) (ha : a ≠ 0) :
    IsUnit (boundary L c a) := by
  rw [isUnit_iff_constantCoeff, boundary, map_mul, ← coeff_zero_eq_constantCoeff_apply
    (φ := (Polynomial.taylor c L.d : k⟦X⟧)), Polynomial.coeff_coe, Polynomial.taylor_coeff_zero]
  simpa using (mul_ne_zero ha hc).isUnit
theorem boundary_of_disk [IsAlgClosed k] {L : Line k} {c : k}
    (h : Carry α l r) (hd : ∀ a, α (a - c) < r⁻¹ → L.d.eval a ≠ 0) :
    Boundary α L c (L.d.eval c)⁻¹ l (r ^ ((l+1)*L.d.natDegree)) := by
  have hc := hd c (by simpa using zero_lt_one.trans_le h.one)
  obtain ⟨hb, hi⟩ := normPoly_short h c L.d hd
  exact ⟨boundary_unit hc (inv_ne_zero hc), hb, hi⟩
end RCost
end OAI.NumberTheory.Transcendence.Curves
namespace OAI.NumberTheory.Transcendence.Curves.RCost
open Cover
open scoped Classical
section Retraction
variable {k V I : Type} [Field k] [AddCommGroup V] [Module k V]
public structure Retraction (α : AbsoluteValue k ℝ) (f : V →ₗ[k] (I → k)) where
  back : (I → k) →ₗ[k] V
  left : ∀ x, back (f x) = x
  bound : ∀ j i, α (f (back (Pi.single j 1)) i) ≤ 1
  diff : ∀ j i, α ((Pi.single j 1 : I → k) i - f (back (Pi.single j 1)) i) ≤ 1
namespace Retraction
theorem exists_of_injective [Finite I] (α : AbsoluteValue k ℝ) (f : V →ₗ[k] (I → k))
    (hf : Function.Injective f) : Nonempty (Retraction α f) := by
  obtain ⟨p, hp, hb, hd⟩ := Arith.Gauge.exists_retraction α f hf
  exact ⟨p, hp, hb, hd⟩
variable {α : AbsoluteValue k ℝ} {f : V →ₗ[k] (I → k)} (p : Retraction α f)
public def mat (i j : I) : k :=
  f (p.back (Pi.single j 1)) i
public def diffMat (i j : I) : k :=
  (Pi.single j 1 : I → k) i - p.mat i j
variable [Fintype I]
theorem mul (x : I → k) (i : I) :
    p.mat i ⬝ᵥ x = f (p.back x) i := by
  conv_rhs => rw [show x = ∑ j, x j • Pi.single j (1:k) by
    ext; simp [Finset.sum_apply, Pi.single_apply]]
  simp [Finset.sum_apply, mat, dotProduct, mul_comm]
theorem diff_mul (x : I → k) (i : I) :
    p.diffMat i ⬝ᵥ x = x i - f (p.back x) i := by
  rw [← p.mul]
  simp [diffMat, dotProduct, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
theorem kill (x : V) (i : I) :
    p.diffMat i ⬝ᵥ f x = 0 := by
  rw [p.diff_mul, p.left, sub_self]
theorem error_le {x y : I → k} {r M : ℝ}
    (h : Carry α (Fintype.card I) r) (hM : 0 ≤ M)
    (hy : ∀ i, α (x i - y i) ≤ M) (i : I) :
    α (f (p.back x) i - f (p.back y) i) ≤ r*M := by
  rw [← p.mul, ← p.mul, ← dotProduct_sub, dotProduct]
  apply h.sum (by simp) hM
  intro j _
  rw [map_mul]
  exact (mul_le_of_le_one_left (α.nonneg _) (p.bound j i)).trans (hy j)
end Retraction
end Retraction
variable {k : Type} [Field k] {L : Line k} {A : Cover L} {c : k}
public abbrev window (A : Cover L) (c : k) (m : ℕ) :
    A.W (m-1 : ℤ) →ₗ[k] (J A c (m+1) → k) :=
  A.Wjets (m-1 : ℤ) c (m+1)
theorem Framed.window_injective (hF : Framed A) (hs : Ordinary A c) (m : ℕ) :
    Function.Injective (window A c m) := by
  obtain ⟨F, _⟩ := hF
  exact F.Wjets_injective hs (by omega)
namespace Local
variable {α : AbsoluteValue k ℝ} {l m j : ℕ} {r M : ℝ}
variable (h : Local α A c l r)
include h
theorem tail_error (p : Retraction α (window A c m)) (hm : D L ≤ m) (hl : j + m < l)
    {f : A} (hf : f ∈ A.W (m - 1 + (j : ℤ))) (hM : 0 ≤ M) (hs : ShortJet α c j f M)
    (i : J A c (m+1)) :
    α (tail c (m+1) j f i - window A c m (p.back (tail c (m+1) j f)) i) ≤ r^6*M := by
  rw [← p.diff_mul]
  exact h.dual_tail hm hl hf hM hs (fun x hx => p.kill ⟨x, hx⟩ i) (fun k => p.diff k i)
private theorem lift_core (p : Retraction α (window A c m))
    (hm : D L ≤ m) (hl : j + m < l)
    (y : J A c j → k) (hM : 0 ≤ M) (hy : ∀ i, α (y i) ≤ M) :
    ∃ x ∈ A.W (m - 1 + (j : ℤ)), A.jets c j x = y ∧ ShortJet α c l x (r^7*M) := by
  obtain ⟨F, hw, _⟩ := h.frame
  obtain ⟨f, he⟩ := F.Wjets_surjective (m := m - 1 + (j : ℤ)) h.ord
    (by intro i; have := hw i; omega) y
  rw [Wjets_apply] at he
  have hs : ShortJet α c j (f : A) M := ShortJet.of_jets (by rwa [he])
  let g := p.back (tail c (m+1) j (f : A))
  let x := (f : A) - (A.t - algebraMap k A c)^j * (g : A)
  have hx : x ∈ A.W (m - 1 + (j : ℤ)) :=
    Submodule.sub_mem _ f.property (A.W_mono (by omega)
      (mul_mem_W (A.shift_mem c j) g.property))
  have he' : A.jets c j x = y := by
    simp [x, jets_shift_zero, he]
  refine ⟨x, hx, he', ?_⟩
  rw [show r^7*M = r*(r^6*M) by ring]
  refine h.grow hl (A.W_mono (by omega) hx) (by have := h.nonneg; positivity) ?_
  intro q i hi
  dsimp [x]
  rw [map_sub, jet_shift]
  split
  · have := h.tail_error p hm hl f.property hM hs (q, ⟨i-j, by omega⟩)
    change α (jet q (j + (i-j)) f - jet q (i-j) g) ≤ _ at this
    rwa [show j + (i-j) = i by omega] at this
  · rw [sub_zero]
    exact (hs q i (by omega)).trans (le_mul_of_one_le_left hM (one_le_pow₀ h.one))
theorem retraction (m : ℕ) : Nonempty (Retraction α (window A c m)) :=
  Retraction.exists_of_injective α _ (h.frame.window_injective h.ord m)
theorem lift {n : ℤ} (hl : j + D L < l)
    (hn : L.d.natDegree + (j : ℤ) ≤ n)
    (y : J A c j → k) (hM : 0 ≤ M) (hy : ∀ i, α (y i) ≤ M) :
    ∃ x ∈ A.W n, A.jets c j x = y ∧ ShortJet α c l x (r^7*M) := by
  obtain ⟨p⟩ := h.retraction (D L)
  obtain ⟨x, hx, hxx⟩ := h.lift_core p le_rfl hl y hM hy
  exact ⟨x, A.W_mono (by unfold D; omega) hx, hxx⟩
end Local
end OAI.NumberTheory.Transcendence.Curves.RCost
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.RCost.Division ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost.Short
open Cover
open scoped TensorProduct
variable {k : Type} [Field k] {L : Line k} {A T : Cover L} {c : k} {b : ℕ}
local instance {I : Type} (f : I → A.carrier →ₐ[L.R] T.carrier) : AddCommGroup (Image f) := Submodule.addCommGroup (Image f)
local instance {I : Type} (f : I → A.carrier →ₐ[L.R] T.carrier) : Module k (Image f) := Submodule.module (Image f)
public def column (A : Cover L) (b : ℕ) (q : Sheet T c) (j : ℕ) :
    TW A T b →ₗ[k] A.W b :=
  (TensorProduct.rid k _).toLinearMap.comp <|
    TensorProduct.map LinearMap.id ((jet q j).comp (T.W b).subtype)
public def bi (p : Sheet A c) (q : Sheet T c) (i j : ℕ) :
    TW A T b →ₗ[k] k :=
  (jet p i).comp ((A.W b).subtype.comp (column A b q j))
section
variable (p : Sheet A c) (q : Sheet T c)
theorem bi_eq_column (i j : ℕ) (z : TW A T b) :
    bi p q i j z = jet p i (column A b q j z) := rfl
theorem bi_tmul (i j : ℕ) (x : A.W b) (y : T.W b) :
    bi p q i j (x ⊗ₜ y) = jet p i x * jet q j y := by
  simp [bi, column, mul_comm]
public def flip (z : TW A T b) : TW T A b :=
  TensorProduct.comm k _ _ z
theorem bi_flip (i j : ℕ) (z : TW A T b) :
    bi q p j i (flip z) = bi p q i j z := by
  unfold flip
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul => simp [bi_tmul, mul_comm]
  | add _ _ ih ih' => simp [ih, ih']
theorem bi_diff (i j : ℕ) (w : TW A T b) :
    bi p q i j (diff A T c b w) =
      (if 1 ≤ i then bi p q (i-1) j w else 0) -
      (if 1 ≤ j then bi p q i (j-1) w else 0) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul =>
    simp only [diff_tmul, map_sub, bi_tmul, up_apply, raise, shift_apply, centered, jet_shift]
    split_ifs <;> simp
  | add _ _ ih ih' =>
    simp only [map_add, ih, ih']
    split_ifs <;> abel
theorem bi_zero_of_diff {w : TW A T b} (hw : diff A T c b w = 0) (i j : ℕ) :
    bi p q i j w = 0 := by
  have h (i j : ℕ) := bi_diff p q (i+1) j w
  simp [hw] at h
  induction j generalizing i with
  | zero => simpa using (h i 0).symm
  | succ j ih => simpa [ih] using (h i (j+1)).symm
public def db (z : TW A T b) (n : ℕ) : k :=
  ∑ j ∈ Finset.range (n+1), bi p q (n-j) j z
public def part (z : TW A T b) (i j : ℕ) : k :=
  ∑ v ∈ Finset.range (j+1), bi p q (i+j+1-v) v z
theorem db_flip (z : TW A T b) (n : ℕ) :
    db q p (flip z) n = db p q z n := by
  unfold db
  simp_rw [bi_flip]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Finset.mem_range] at hv
  rw [show n+1-1-v = n-v by omega, show n-(n-v)=v by omega]
theorem part_add_flip (z : TW A T b) (i j : ℕ) :
    part p q z i j + part q p (flip z) j i = db p q z (i+j+1) := by
  unfold part db
  rw [show i+j+1+1 = (j+1)+(i+1) by omega, Finset.sum_range_add _ (j+1) (i+1)]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Finset.mem_range] at hv
  rw [bi_flip]
  congr 2 <;> omega
theorem part_succ (z : TW A T b) (i j : ℕ) :
    bi p q (i+1) (j+1) z = part p q z i (j+1) - part p q z (i+1) j := by
  rw [part, Finset.sum_range_succ, part,
    show i+(j+1)+1 - (j+1) = i+1 by omega,
    show i+(j+1) = i+1+j by omega, add_sub_cancel_left]
theorem part_zero (z : TW A T b) (i : ℕ) :
    bi p q (i+1) 0 z = part p q z i 0 := by simp [part]
theorem part_last (z : TW A T b) (j : ℕ) :
    bi p q 0 (j+1) z = db p q z (j+1) - part p q z 0 j := by
  rw [db, Finset.sum_range_succ, part, zero_add, Nat.sub_self, add_sub_cancel_left]
public def stack (z : TW A T b) (j : ℕ) : A :=
  ∑ v ∈ Finset.range (j+1), centered A c ^ v * (column A b q v z : A)
theorem stack_mem (z : TW A T b) (j : ℕ) :
    stack q z j ∈ A.W (b - 1 + ((j+1 : ℕ) : ℤ)) := by
  refine (A.W _).sum_mem (fun v hv => ?_)
  rw [Finset.mem_range] at hv
  exact A.W_mono (by omega)
    (mul_mem_W (A.shift_mem c v) (column A b q v z).property)
theorem jet_stack_head (z : TW A T b) (j : ℕ) {n : ℕ} (hn : n < j+1) :
    jet p n (stack q z j) = db p q z n := by
  simp only [stack, map_sum, centered, jet_shift, ← bi_eq_column, db]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext v; simp; omega
theorem jet_stack_tail (z : TW A T b) (i j : ℕ) :
    jet p (j+1+i) (stack q z j) = part p q z i j := by
  simp only [stack, map_sum, centered, jet_shift, ← bi_eq_column, part]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Finset.mem_range] at hv
  rw [if_pos (by omega), show j+1+i=i+j+1 by omega]
end
section Diagonal
variable {I : Type} (f : I → A →ₐ[L.R] T)
theorem jet_diag (z : TW A T b) (q : Sheet T c) (s : I) (n : ℕ) :
    jet q n (diag f b z s) = db (pullFiber (f s) q) q z n := by
  induction z using TensorProduct.induction_on with
  | zero => simp [db]
  | add _ _ ih ih' =>
    simp only [map_add, Pi.add_apply, Submodule.coe_add, ih, ih', db,
      Finset.sum_add_distrib]
  | tmul x y =>
    rw [diag_tmul, jet_apply, map_mul, ← A.taylor_pull, mul_comm,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [bi_tmul]
    exact mul_comm ..
variable {f} {α : AbsoluteValue k ℝ} {l : ℕ} {M : ℝ}
public def DiagSmall (α : AbsoluteValue k ℝ) (c : k) (l : ℕ) (z : TW A T b) (M : ℝ) : Prop :=
  ∀ (p : Sheet A c) (q : Sheet T c) n, n < l → α (db p q z n) ≤ M
theorem DiagSmall.flip' {z : TW A T b} (h : DiagSmall α c l z M) :
    DiagSmall α c l (flip z) M := by
  intro q p n hn
  rw [db_flip]
  exact h p q n hn
theorem diagSmall_of_splits [IsAlgClosed k] (hf : Cover.Splits f)
    {z : TW A T b} (h : ∀ s, ShortJet α c l (diag f b z s : T) M) :
    DiagSmall α c l z M := by
  intro p q n hn
  obtain ⟨s, hs⟩ := (hf q).surjective p
  change pullFiber _ _ = _ at hs
  rw [← hs, ← jet_diag]
  exact h s q n hn
end Diagonal
public abbrev testLow (A : Cover L) (c : k) (b : ℕ) :=
  A.Wjets b c (b+1+1)
section Estimate
variable {α : AbsoluteValue k ℝ} {l : ℕ} {r M : ℝ}
theorem exists_retLow (hA : Local α A c l r) (b : ℕ) :
    Nonempty (Retraction α (testLow A c b)) := by
  have := hA.retraction (b+1)
  rwa [window, show ((b+1 : ℕ) : ℤ) - 1 = b by omega] at this
public def table (z : TW A T b) (p : J A c (b+1)) (q : J T c (b+1)) :=
  part p.1 q.1 z p.2 q.2
theorem column_error (hA : Local α A c l r) (hm : D L ≤ b) (hl : b+b+1 < l)
    {z : TW A T b} (hM : 0 ≤ M) (hz : DiagSmall α c l z M)
    (p : Retraction α (window A c b)) (i : J A c (b+1)) (j : J T c (b+1)) :
    α (table z i j - window A c b (p.back (table z · j)) i) ≤ r^6*M := by
  have et : tail c (b+1) (j.2.val+1) (stack j.1 z j.2) = (table z · j) :=
    funext fun _ => jet_stack_tail ..
  have := hA.tail_error p hm (by omega) (stack_mem j.1 z j.2) hM
    (fun q n hn => by rw [jet_stack_head _ _ _ _ hn]; exact hz q j.1 n (by omega)) i
  rwa [et] at this
theorem column_error' (hA : Local α A c l r) (hm : D L ≤ b+1)
    (hl : b+1+(b+1)+1 < l)
    {z : TW A T (b+1)} (hM : 0 ≤ M) (hz : DiagSmall α c l z M) :
    ∀ (p : Retraction α (testLow A c b)) i j,
    α (table z i j - testLow A c b (p.back (table z · j)) i) ≤ r^6*M := by
  have := column_error hA hm hl hM hz
  rwa [window, show ((b+1 : ℕ) : ℤ) - 1 = b by omega] at this
open scoped Classical
public def byRows (p : Retraction α (testLow A c b)) (x : J A c (b+1+1) → T.W b) : TW A T b :=
  letI : DecidableEq (J A c (b+1+1)) := fun _ _ => Classical.propDecidable _
  ∑ i, p.back (Pi.single i 1) ⊗ₜ x i
theorem bi_byRows (p : Retraction α (testLow A c b)) (x : J A c (b+1+1) → T.W b)
    (i : J A c (b+1+1)) (j : J T c (b+1+1)) :
    bi i.1 j.1 i.2 j.2 (byRows p x) =
      testLow A c b (p.back (fun u => testLow T c b (x u) j)) i := by
  rw [byRows, map_sum, ← p.mul]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [bi_tmul]
  rfl
theorem rows_exist (hT : Local α T c l r) (hm : D L ≤ b+1)
    (hl : b+1+(b+1)+1 < l) {z : TW A T (b+1)} (hM : 0 ≤ M)
    (hz : DiagSmall α c l z M) (i : J A c (b+1+1)) :
    ∃ x : T.W b, ∀ j, α (table z i j - testLow T c b x j) ≤ r^7*M := by
  obtain ⟨p⟩ := exists_retLow hT b
  refine ⟨-p.back (table (flip z) · i), fun j => ?_⟩
  have hh := column_error' hT hm hl hM hz.flip' p j i
  have e : table z i j + table (flip z) j i = db i.1 j.1 z (i.2.val+j.2.val+1) :=
    part_add_flip ..
  rw [map_neg, Pi.neg_apply, eq_sub_of_add_eq e, sub_neg_eq_add,
    show ∀ a b c : k, a-b+c = a-(b-c) by intros; abel, show r^7*M = r*(r^6*M) by ring]
  exact hT.carry_l.sub (by omega) ((hz _ _ _ (by omega)).trans
    (le_mul_of_one_le_left hM (one_le_pow₀ hT.one))) hh
theorem close_table (hA : Local α A c l r) (hT : Local α T c l r)
    (hm : D L ≤ b+1)
    (hl : b+1+(b+1)+1 < l) {z : TW A T (b+1)} (hM : 0 ≤ M)
    (hz : DiagSmall α c l z M) :
    ∃ w : TW A T b, ∀ (i : J A c (b+1+1)) (j : J T c (b+1+1)),
      α (table z i j - bi i.1 j.1 i.2 j.2 w) ≤ r^9*M := by
  choose x hx using rows_exist hT hm hl hM hz
  obtain ⟨p⟩ := exists_retLow hA b
  refine ⟨byRows p x, fun i j => ?_⟩
  let y := (table z · j)
  let y' := fun u => testLow T c b (x u) j
  have hr := hA.nonneg
  have hh : α (testLow A c b (p.back y) i - testLow A c b (p.back y') i) ≤ r^8*M := by
    rw [show r^8*M = r*(r^7*M) by ring]
    exact p.error_le (hA.carry_j (by omega)) (by positivity) (fun i => hx i j) _
  rw [bi_byRows, ← sub_add_sub_cancel (table z i j) (testLow A c b (p.back y) i),
    show r^9*M = r*(r^8*M) by ring]
  exact hA.carry_l.add (by omega) ((column_error' hA hm hl hM hz p i j).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA.one (by decide)) hM)) hh
theorem division (hA : Local α A c l r) (hT : Local α T c l r)
    (hm : D L ≤ b+1) (hl : b+1+(b+1)+1 < l)
    {z : TW A T (b+1)} (hM : 0 ≤ M) (hz : DiagSmall α c l z M) :
    ∃ w : TW A T b, ∀ (p : Sheet A c) (q : Sheet T c) i j,
      i ≤ b+1 → j ≤ b+1 →
      α (bi p q i j (z - diff A T c b w)) ≤ r^10*M := by
  obtain ⟨w,hw⟩ := close_table hA hT hm hl hM hz
  refine ⟨w, fun p q i j hi hj => ?_⟩
  have hp (u v : ℕ) (hu : u ≤ b+1) (hv : v ≤ b+1) :
      α (part p q z u v - bi p q u v w) ≤ r^9*M :=
    hw (p, ⟨u, by omega⟩) (q, ⟨v, by omega⟩)
  have hd (n : ℕ) (hn : n < l) : α (db p q z n) ≤ r^9*M :=
    (hz p q n hn).trans (le_mul_of_one_le_left hM (one_le_pow₀ hA.one))
  have hm' := le_mul_of_one_le_left
    (mul_nonneg (pow_nonneg hA.nonneg 9) hM) hA.one
  rw [map_sub, bi_diff, show r^10*M = r*(r^9*M) by ring]
  cases i <;> cases j <;> simp
  · simpa [db] using (hd 0 (by omega)).trans hm'
  · rw [part_last, show ∀ a b c : k, a-b+c = a-(b-c) by intros; abel]
    exact hA.carry_l.sub (by omega) (hd _ (by omega)) (hp _ _ hi (by omega))
  · rw [part_zero]
    exact (hp _ _ (by omega) hj).trans hm'
  · rw [part_succ, sub_sub_sub_comm]
    exact hA.carry_l.sub (by omega) (hp _ _ (by omega) hj) (hp _ _ hi (by omega))
end Estimate
open Arith.Gauge
variable {P : Type} [System P k]
public abbrev len (L : Line k) := top L + 2
public structure Station (v : P) (A : Cover L) (c : k) (r : ℝ) : Prop
    extends Local (abv v) A c (len L) r where
  bdry : Boundary (abv v) L c 1 (len L) r
  size : ∀ m : ℕ, m ≤ twistCap L * (A.deg + 1) →
    Real.exp (arch v (Real.log m)) ≤ r
public def jetGauge (A : Cover L) (c : k) (n l : ℕ) (v : P) : A.W n → ℝ :=
  test v (A.Wjets n c l)
public abbrev gw (A : Cover L) (c : k) (n : ℕ) (v : P) :=
  jetGauge A c n (n+1) v
public abbrev gtw (A T : Cover L) (c : k) (n : ℕ) (v : P) : TW A T n → ℝ :=
  tensor v (gw A c n v) (gw T c n v)
public abbrev gh (A : Cover L) (c : k) (v : P) : H A → ℝ :=
  quotient (gw A c (B L) v) (toH A)
variable {I : Type}
public def gi (f : I → A →ₐ[L.R] T) (c : k) (v : P) (z : Image f) : ℝ :=
  copies (gw T c (top L) v) z.val
variable {f : I → A →ₐ[L.R] T}
public abbrev Contains.ge (hc : Contains f) (c : k) (v : P) : hc.Edge → ℝ :=
  quotient (gi f c v) hc.toEdge
variable {n l : ℕ} {v : P}
theorem gw_semi : IsSeminorm v (gw A c n v) := isSeminorm_test ..
theorem short_jetGauge (c : k) (l : ℕ) (v : P) (x : A.W n) :
    ShortJet (abv v) c l x.val (jetGauge A c n l v x) :=
  ShortJet.of_jets (fun i => le_test v (A.Wjets n c l) x i)
theorem short_gw (c : k) (v : P) (x : A.W n) :
    ShortJet (abv v) c (n+1) x.val (gw A c n v x) :=
  short_jetGauge c _ v x
theorem jetGauge_le {x : A.W n} {M : ℝ} (hM : 0 ≤ M)
    (hx : ShortJet (abv v) c l x.val M) :
    jetGauge A c n l v x ≤ M :=
  test_le hM hx.jets
theorem gw_le {x : A.W n} {M : ℝ} (hM : 0 ≤ M)
    (hx : ShortJet (abv v) c (n+1) x.val M) :
    gw A c n v x ≤ M := jetGauge_le hM hx
theorem jets_inj [Frameable A] (hA : Ordinary A c) (hl : n < l) :
    Function.Injective (A.Wjets n c l) := by
  obtain ⟨F, _⟩ := Frameable.exists_good (A := A)
  exact F.Wjets_injective hA (by omega)
section Good
variable (P) [Laws P]
theorem jetGauge_good [Frameable A] (hA : Ordinary A c) (hl : n < l) :
    Good (P := P) (jetGauge A c n l) :=
  good_test (jets_inj hA hl)
theorem gw_good [Frameable A] (hA : Ordinary A c) (n : ℕ) :
    Good (P := P) (gw A c n) :=
  jetGauge_good P hA (by omega)
theorem gh_good [Frameable A] (hA : Ordinary A c) :
    Good (P := P) (gh A c) :=
  (gw_good P hA _).quotient (toH_surjective _)
theorem gtw_good [Frameable A] [Frameable T] (hA : Ordinary A c)
    (hT : Ordinary T c) (n : ℕ) :
    Good (P := P) (gtw A T c n) :=
  (gw_good P hA n).tensor (gw_good P hT n)
variable [Frameable T] [Finite I]
theorem gi_good (f : I → A →ₐ[L.R] T) (hT : Ordinary T c) :
    Good (P := P) (gi f c) :=
  (gw_good P hT _).copies.submodule (Image f)
theorem Contains.ge_good (hc : Contains f) (hT : Ordinary T c) :
    Good (P := P) (hc.ge c) :=
  (gi_good P f hT).quotient hc.toEdge_surjective
end Good
theorem gw_shift (v : P) {j m : ℕ} (he : j + m = n) (x : A.W m) :
    gw A c n v (A.Wshift c j (by omega) x) = gw A c m v x := by
  apply le_antisymm
  · refine gw_le (gw_semi.nonneg _) ?_
    rw [Wshift_val]
    exact (short_gw c v x).shift (gw_semi.nonneg _) _ (by omega)
  · refine gw_le (gw_semi.nonneg _) ?_
    have := short_gw c v (n := n) (A.Wshift c j (by omega) x)
    rw [Wshift_val] at this
    exact this.of_shift (by omega)
theorem gw_jets (v : P) {j : ℕ} (hj : j ≤ n+1) (x : A.W n) :
    Arith.Gauge.sup v (A.Wjets n c j x) ≤ gw A c n v x :=
  jetGauge_le (gw_semi.nonneg _) ((short_gw c v x).mono hj le_rfl)
namespace Station
variable {r : ℝ} (hA : Station v A c r)
include hA
theorem expand (hn : n < len L) (x : A.W n) :
    ShortJet (abv v) c (len L) x.val (r*gw A c n v x) :=
  hA.grow hn x.property (gw_semi.nonneg _) (short_gw c v x)
theorem gw_long (hn : n < len L) (hl : l ≤ len L) (x : A.W n) :
    jetGauge A c n l v x ≤ r*gw A c n v x :=
  jetGauge_le (mul_nonneg hA.nonneg (gw_semi.nonneg _)) ((hA.expand hn x).mono hl le_rfl)
theorem jets_lift (hn : n < len L) {j : ℕ} (hj : j + D L ≤ n)
    (y : J A c j → k) :
    ∃ x : A.W n, A.Wjets n c j x = y ∧
      gw A c n v x ≤ r^7*Arith.Gauge.sup v y := by
  obtain ⟨x, hx, he, hs⟩ := hA.lift (lt_of_le_of_lt hj hn)
    (n := n) (by unfold D at hj; omega) y (sup_nonneg v y)
    (Arith.Gauge.le_sup v y)
  exact ⟨⟨x, hx⟩, he, gw_le
    (mul_nonneg (pow_nonneg hA.nonneg _) (sup_nonneg ..)) (hs.mono hn le_rfl)⟩
theorem punct_le {m : ℕ} (h : m + D L ≤ n) (hn : n < len L) (x : A.W m) :
    gw A c n v (mulPunct A h x) ≤ r^3 * gw A c m v x := by
  have ht := hA.bdry.forward hA.carry_l le_rfl (hA.expand (by omega) x)
  rw [one_smul, Algebra.smul_def] at ht
  refine gw_le (mul_nonneg (pow_nonneg hA.nonneg _) (gw_semi.nonneg _)) ?_
  exact ht.mono hn (le_of_eq (by ring))
theorem le_punct {m : ℕ} (h : m + D L ≤ n) (hn : n < len L) (x : A.W m) :
    gw A c m v x ≤ r^3 * gw A c n v (mulPunct A h x) := by
  have ht : ShortJet (abv v) c (len L) ((1:k) • L.d • x.val)
      (r*gw A c n v (mulPunct A h x)) := by
    rw [one_smul, Algebra.smul_def]
    exact hA.expand hn (mulPunct A h x)
  refine gw_le (mul_nonneg (pow_nonneg hA.nonneg _) (gw_semi.nonneg _)) ?_
  exact (hA.bdry.backward hA.carry_l le_rfl ht).mono (by omega)
    (le_of_eq (by ring))
omit hA in
theorem bulk_le [Finite I] (hT : Station v T c r) (hc : Contains f)
    (x : I → T.W (mid L)) :
    gi f c v (hc.bulk x) ≤ r^3 * copies (gw T c (mid L) v) x := by
  have hr := pow_nonneg hT.nonneg 3
  refine copies_le (mul_nonneg hr (gw_semi.copies.nonneg x)) (fun i => ?_)
  rw [hc.bulk_apply]
  exact (hT.punct_le _ (show top L < len L by unfold len; omega) _).trans
    (mul_le_mul_of_nonneg_left (le_copies _ _ i) hr)
theorem onto_tmul (hT : Station v T c r) (f : I → A →ₐ[L.R] T)
    (x : A.W (B L)) (y : T.W (B L)) :
    gi f c v (onto f (x ⊗ₜ y)) ≤
      r^3 * (gw A c (B L) v x * gw T c (B L) v y) := by
  have hr := mul_nonneg (pow_nonneg hA.nonneg 3)
    (mul_nonneg ((gw_semi (c := c) (v := v)).nonneg x)
      ((gw_semi (c := c) (v := v)).nonneg y))
  refine copies_le hr (fun i => gw_le hr (fun q n hn => ?_))
  change abv v (jet q n (diag f _ (x ⊗ₜ y) i)) ≤ _
  rw [diag_tmul, jet_apply, map_mul, ← taylor_pull]
  have hl : B L < len L := by unfold len top; omega
  exact (((hA.expand hl x).ps (pullFiber (f i) q)).mul ((hT.expand hl y).ps q)
    hA.carry_l le_rfl n (by unfold len; omega)).trans (le_of_eq (by ring))
theorem descent_le [Finite I] (hT : Station v T c r) (hc : Contains f)
    (e : H A ⊗[k] H T →ₗ[k] hc.Edge)
    (he : ∀ x y, e (toH A x ⊗ₜ toH T y) = hc.toEdge (onto f (x ⊗ₜ y)))
    (z : H A ⊗[k] H T) :
    hc.ge c v (e z) ≤ r^3 * tensor v (gh A c v) (gh T c v) z := by
  have hg : IsSeminorm v (gi f c v) :=
    gw_semi.copies.comp (Image f).subtype
  refine map_le_tensor_quotient gw_semi gw_semi (toH_surjective A)
    (toH_surjective T) (hg.quotient hc.toEdge_surjective) e (pow_nonneg hA.nonneg _)
    (fun x y => ?_) z
  rw [he]
  exact (hg.quotient_le _ _).trans (hA.onto_tmul hT f ..)
theorem sub_le {V : Type} [AddCommGroup V] [Module k V] {g : V → ℝ}
    (hg : IsSeminorm v g) {x y : V} {M : ℝ} (hx : g x ≤ M) (hy : g y ≤ M) :
    g (x-y) ≤ r*M := by
  have hM := (hg.nonneg x).trans hx
  have := hg.sum_bound' (f := ![x,-y]) hM (by
    intro i
    fin_cases i <;> simpa [hg.map_neg])
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hA.size 2 ?_) hM)
  · simpa [sub_eq_add_neg]
  · rw [Nat.mul_add, Nat.mul_one]; unfold twistCap D; omega
theorem up_le (hn : n+1 < len L) (x : A.W n) :
    gw A c (n+1) v (up A n x) ≤ r*gw A c n v x :=
  gw_le (mul_nonneg hA.nonneg (gw_semi.nonneg _))
    ((hA.expand (by omega) x).mono hn le_rfl)
omit hA in
theorem raise_eq (c : k) (v : P) (x : A.W n) :
    gw A c (n+1) v (raise A c n x) = gw A c n v x := by
  have e : raise A c n x = A.Wshift c 1 (by omega) x := by
    ext; rw [raise, shift_apply, Wshift_val]
  rw [e, gw_shift _ (by omega)]
theorem diff_le (hT : Station v T c r) (hn : n+1 < len L)
    (w : TW A T n) :
    gtw A T c (n+1) v (diff A T c n w) ≤ r^2 * gtw A T c n v w := by
  have hg : IsSeminorm v (gtw A T c (n+1) v) := isSeminorm_tensor ..
  refine hg.map_le_mul_tensor _ (sq_nonneg r) (fun x y => ?_) w
  rw [diff_tmul, sq, mul_assoc]
  apply hA.sub_le hg
  · refine (gw_semi.tensor_tmul_le gw_semi _ _).trans ?_
    rw [raise_eq, mul_left_comm r]
    exact mul_le_mul_of_nonneg_left (hT.up_le hn y) (gw_semi.nonneg x)
  · refine (gw_semi.tensor_tmul_le gw_semi _ _).trans ?_
    rw [raise_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hA.up_le hn x) (gw_semi.nonneg y)
theorem gtw_le [Frameable A] (hn : n < twistCap L)
    {z : TW A T n} {M : ℝ} (hM : 0 ≤ M)
    (hz : ∀ (p : Sheet A c) (q : Sheet T c) i j, i ≤ n → j ≤ n →
      abv v (bi p q i j z) ≤ M) :
    gtw A T c n v z ≤ r*M := by
  refine (tensor_test_test_le (jets_inj hA.ord (lt_add_one n)) (T.Wjets n c (n+1))
    (fun i j => bi i.1 j.1 i.2 j.2) (fun i j x y => bi_tmul _ _ _ _ x y)
    v z hM (fun i j => hz _ _ _ _ (by omega) (by omega))).trans ?_
  refine mul_le_mul_of_nonneg_right (hA.size _ ((dim_bound A hn).trans ?_)) hM
  exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
section Strict
variable [IsAlgClosed k] [Finite I] [Frameable A]
variable (hT : Station v T c r) (hf : Cover.Splits f)
include hT hf
theorem approx (z : TW A T (B L)) :
    ∃ w : TW A T (pred L),
      gtw A T c (B L) v (z - diff A T c (pred L) w)
      ≤ r^12 * gi f c v (onto f z) := by
  have hi : IsSeminorm v (gi f c v) := gw_semi.copies.comp (Image f).subtype
  have hm := mul_nonneg hA.nonneg (hi.nonneg (onto f z))
  have hz : DiagSmall (abv v) c (len L) z (r * gi f c v (onto f z)) := by
    refine diagSmall_of_splits hf (fun s => ?_)
    have htop : top L < len L := by unfold len; omega
    exact (hT.expand htop _).mono le_rfl (mul_le_mul_of_nonneg_left
      (le_copies _ (diag f (B L) z) s) hA.nonneg)
  obtain ⟨w, hw⟩ := division (b := pred L) hA.toLocal hT.toLocal
    (by change D L ≤ B L; unfold B; omega)
    (by change top L + 1 < top L + 2; omega) hm hz
  have hl : B L < twistCap L := by unfold B twistCap D; omega
  exact ⟨w, (hA.gtw_le hl (mul_nonneg (pow_nonneg hA.nonneg _) hm) hw).trans
    (le_of_eq (by ring))⟩
omit hA hT hf [IsAlgClosed k] [Finite I] [Frameable A] in
theorem onto_diff (w : TW A T (pred L)) :
    onto f (diff A T c (pred L) w) = 0 :=
  Subtype.ext (diag_diff ..)
theorem onto_lift (y : Image f) :
    ∃ x, onto f x = y ∧
      gtw A T c (B L) v x ≤ r^12 * gi f c v y := by
  have hs : Function.Surjective (onto f) := LinearMap.surjective_rangeRestrict _
  obtain ⟨z,rfl⟩ := hs y
  obtain ⟨w, hw⟩ := hA.approx hT hf z
  exact ⟨_, by rw [map_sub, onto_diff, sub_zero], hw⟩
variable [Laws P] [Frameable T]
omit hf [IsAlgClosed k] [Finite I] in
theorem diff_injective :
    Function.Injective (diff A T c (pred L)) := by
  refine (injective_iff_map_eq_zero _).mpr (fun w hw => ?_)
  have hg := (gtw_good P hA.ord hT.ord (pred L)).isGauge v
  apply (hg.zero_iff _).mp
  refine le_antisymm ?_ (hg.nonneg _)
  simpa using hA.gtw_le (n := pred L) (z := w)
    (by unfold pred twistCap D; omega) (le_refl 0) (by
      intros; rw [bi_zero_of_diff _ _ hw, map_zero])
theorem ker_onto :
    LinearMap.ker (onto f) = LinearMap.range (diff A T c (pred L)) := by
  ext z : 1
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := hA.approx hT hf z
    rw [hz, (gi_good P f hT.ord).map_zero, mul_zero] at hw
    have hg := (gtw_good P hA.ord hT.ord (B L)).isGauge v
    exact ⟨w, (sub_eq_zero.mp ((hg.zero_iff _).mp (le_antisymm hw (hg.nonneg _)))).symm⟩
  · rintro ⟨w,rfl⟩; exact onto_diff w
end Strict
end Station
end RCost.Short
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.RCost.LiftKit ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover
public class LiftKit : Prop where
  complex {L : Line ℂ} (A : Cover L) {R : ℝ} (hR : 1 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R)
      (hd : ∀ w, ‖w - z‖ < R⁻¹ → L.d.eval w ≠ 0)
      (y : A.Fiber (.id ℂ) z → ℂ) (hy : ∀ p, ‖y p‖ ≤ 1) :
    ∃ x ∈ A.W (L.d.natDegree + 1),
      (∀ p : A.Fiber (.id ℂ) z, p.val x = y p) ∧
      A.spectral (.id ℂ) x ≤
        (64 * (L.d.natDegree + 2 : ℝ) * (A.deg + 1) * R) ^
          (64 * (L.d.natDegree + 3)^2)
  finite {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
      {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
      {L : Line k} (A : Cover L) (ι : k →+* Ω)
      {g : ℕ} (hg : A.SplittingBudget g) (hu : ‖(g : Ω)‖ = 1)
      {c : k} (hc : ‖ι c‖ ≤ 1) (hd : ∀ w, ‖w - ι c‖ < 1 → L.d.eval₂ ι w ≠ 0)
      (j : ℕ) (y : A.Fiber (.id k) c × Fin j → k) (hy : ∀ i, ‖ι (y i)‖ ≤ 1) :
    ∃ x ∈ A.W (L.d.natDegree + j), A.jets c j x = y ∧ A.spectral ι x ≤ 1
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.RCost.Lift ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost
open Cover
variable {L : Line ℂ} {A : Cover L} {B R : ℝ} {z : ℂ}
public abbrev cw (L : Line ℂ) := L.d.natDegree + 3
public structure ComplexDisk (A : Cover L) (B : ℝ) (z : ℂ) : Prop where
  one : 1 ≤ B
  large : 2 * (cw L : ℝ) * (A.deg + 1) ≤ B
  center : 1 + ‖z‖ ≤ B
  good : ∀ w, ‖w - z‖ < 4*B⁻¹ → L.d.eval w ≠ 0
namespace ComplexDisk
theorem make (A : Cover L) (hR : 1 ≤ R) (hz : ‖z‖ ≤ R)
    (hd : ∀ w, ‖w - z‖ < R⁻¹ → L.d.eval w ≠ 0) :
    ComplexDisk A (64 * (L.d.natDegree + 2 : ℝ) * (A.deg + 1) * R) z := by
  have hl : 4 ≤ 64 * (L.d.natDegree + 2 : ℝ) * (A.deg + 1) := by
    calc
      _ ≤ 64 * (L.d.natDegree + 2 : ℝ) * 1 := by linarith
      _ ≤ _ := by gcongr; linarith
  have hp : 0 < R := by linarith
  have hl' := mul_le_mul_of_nonneg_right hl hp.le
  refine ⟨by linarith, ?_, by linarith, ?_⟩
  · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hR)
    unfold cw
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · intro w hw
    refine hd _ (hw.trans_le ?_)
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity),
      ← div_eq_inv_mul, le_div_iff₀ hp]
    exact hl'
variable (h : ComplexDisk A B z)
include h
theorem pos : 0 < B := zero_lt_one.trans_le h.one
theorem good_small (w : ℂ) (hw : ‖w-z‖ < B⁻¹) : L.d.eval w ≠ 0 :=
  h.good w (hw.trans_le (le_mul_of_one_le_left (inv_nonneg.mpr h.pos.le) (by norm_num)))
theorem carry : Carry (NormedField.toAbsoluteValue ℂ) (cw L*(A.deg+1)) B := by
  refine ⟨h.one, Or.inr (le_trans ?_ h.large)⟩
  push_cast
  gcongr
  linarith
variable [SpectralKit] {n : ℕ} {f : A} {M : ℝ}
theorem window (hn : n < cw L) (hf : f ∈ A.W n)
    (hM : 0 ≤ M) (hs : ShortJet (NormedField.toAbsoluteValue ℂ) z (n+1) f M) :
    A.spectralAt (.id ℂ) z B⁻¹ f ≤ B*M := by
  have hp := h.pos
  have hw := SpectralKit.diskComplex A (.id ℂ) (by positivity) h.good
  rw [show 4 * B⁻¹ / 4 = B⁻¹ by ring] at hw
  refine (hw.window hf hM (fun p i hi => ?_)).trans ?_
  · exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ h.one))).trans (hs p i (by omega))
  · apply mul_le_mul_of_nonneg_right _ hM
    refine le_trans ?_ h.large
    have hi : (n:ℝ) + 1 ≤ cw L := by exact_mod_cast hn
    simpa only [mul_one] using mul_le_mul
      (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2))
      (show (1:ℝ) ≤ A.deg + 1 by linarith) zero_le_one (by positivity)
theorem spectral (hn : n < cw L) (hf : f ∈ A.W n)
    (hM : 0 ≤ M) (hs : ShortJet (NormedField.toAbsoluteValue ℂ) z (n+1) f M) :
    A.spectral (.id ℂ) f ≤ B^(cw L ^ 2)*M := by
  have hp := h.pos
  refine ((SpectralKit.complex A (.id ℂ)).compare (c := z) (r := B⁻¹) (s := B^2)
    hf (by positivity) (one_le_pow₀ h.one) ?_).trans ?_
  · intro w hw
    rw [sq, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
    exact (norm_sub_le ..).trans ((add_le_add_left (by simpa using hw) _).trans h.center)
  · calc
      _ ≤ (B*M)*(B^2)^n := mul_le_mul_of_nonneg_right (h.window hn hf hM hs) (by positivity)
      _ = B^(2*n+1)*M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ h.one (by nlinarith)) hM
theorem growth (hn : n < cw L) (hf : f ∈ A.W n)
    (hM : 0 ≤ M) (hs : ShortJet (NormedField.toAbsoluteValue ℂ) z (n+1) f M) :
    ShortJet (NormedField.toAbsoluteValue ℂ) z (cw L) f (B^(cw L ^ 2)*M) := by
  have hp := h.pos
  intro p i hi
  have hh := ((SpectralKit.diskComplex A (.id ℂ) (by positivity)
    h.good_small).coeff_le hf.1 p i).trans (h.window hn hf hM hs)
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
    show (B*M)*B^i = B^(i+1)*M by ring] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h.one (by nlinarith)) hM)
theorem toLocal (hF : Framed A) :
    Local (NormedField.toAbsoluteValue ℂ) A z (cw L) (B^(cw L ^ 2)) where
  ord := A.isSplitting (h.good_small z (by simpa using h.pos))
  frame := hF
  carry := h.carry.mono le_rfl (le_self_pow₀ h.one (by unfold cw; positivity))
  boundary := ⟨_, (boundary_of_disk
    (h.carry.mono (show cw L ≤ _ by rw [Nat.mul_add, Nat.mul_one]; omega) le_rfl)
    h.good_small).mono le_rfl (pow_le_pow_right₀ h.one (by unfold cw; nlinarith))⟩
  grow hn _ hf _ hM hs := h.growth hn hf hM hs
end ComplexDisk
end RCost
end OAI.NumberTheory.Transcendence.Curves
namespace OAI.NumberTheory.Transcendence.Curves.RCost
open Cover
variable {k : Type} [Field k] [IsAlgClosed k] {L : Line k} {A : Cover L}
variable {Ω : Type} [NontriviallyNormedField Ω] {ι : k →+* Ω} {c : k}
public def abv (ι : k →+* Ω) : AbsoluteValue k ℝ :=
  (NormedField.toAbsoluteValue Ω).comp ι.injective
variable {l : ℕ} {M : ℝ}
theorem short_abv {f : A} :
    ShortJet (abv ι) c l f M ↔
      ∀ p : A.Fiber ι (ι c), ∀ i, i < l →
        ‖PowerSeries.coeff i (A.taylor p.1 f)‖ ≤ M := by
  change _ ↔ ∀ p : A.Fiber (ι.comp (.id k)) (ι c), ∀ i, i < l →
    ‖PowerSeries.coeff i (A.taylor p.1 f)‖ ≤ M
  rw [← (A.mapFiber ι).forall_congr_right]
  simp only [mapFiber_val, taylor_map, PowerSeries.coeff_map]
  rfl
variable [IsUltrametricDist Ω]
public structure UnitDisk (A : Cover L) (ι : k →+* Ω) (c : k) : Prop where
  center : ‖ι c‖ ≤ 1
  good : ∀ w, ‖w - ι c‖ < 1 → L.d.eval₂ ι w ≠ 0
  bounds : A.DiskBounds ι (ι c) 1 1 1 (fun _ => 1)
omit [IsAlgClosed k] in
theorem carry_ultra (ι : k →+* Ω) (l : ℕ) :
    Carry (abv ι) l 1 := by
  refine ⟨le_rfl, Or.inl (fun x y => ?_)⟩
  change ‖ι (x+y)‖ ≤ _
  rw [map_add]
  exact IsUltrametricDist.norm_add_le_max ..
namespace UnitDisk
variable (h : UnitDisk A ι c) {n : ℕ} {f : A}
include h
omit [IsAlgClosed k] [IsUltrametricDist Ω] in
theorem ok (a : k) (ha : abv ι (a-c) < 1) : L.d.eval a ≠ 0 := by
  have hg := h.good (ι a) (by rw [← map_sub]; exact ha)
  rwa [Polynomial.eval₂_at_apply, map_ne_zero_iff ι ι.injective] at hg
omit [IsUltrametricDist Ω] in
theorem spectralAt (hf : f ∈ A.W n) (hM : 0 ≤ M)
    (hs : ShortJet (abv ι) c (n+1) f M) :
    A.spectralAt ι (ι c) 1 f ≤ M := by
  simpa only [one_mul] using h.bounds.window hf hM
    (fun p i hi => by simpa using short_abv.mp hs p i (by omega))
theorem spectral (hf : f ∈ A.W n) (hM : 0 ≤ M)
    (hs : ShortJet (abv ι) c (n+1) f M) :
    A.spectral ι f ≤ M := by
  refine spectral_le hM (fun p hp => le_trans (le_spectralAt hf.1 p ?_) (h.spectralAt hf hM hs))
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hp (by simpa using h.center))
theorem toLocal (hF : Framed A) (l : ℕ) :
    Local (abv ι) A c l 1 where
  ord := A.isSplitting (h.ok c (by simp))
  frame := hF
  carry := carry_ultra ..
  boundary := ⟨_, (boundary_of_disk (carry_ultra ι l)
    (by simpa only [inv_one] using h.ok)).mono le_rfl (by simp)⟩
  grow := by
    intro n _ f hf M hM hs
    refine short_abv.mpr (fun p i _ => ?_)
    simpa using (h.bounds.coeff_le hf.1 p i).trans (h.spectralAt hf hM hs)
end UnitDisk
end OAI.NumberTheory.Transcendence.Curves.RCost
namespace OAI.NumberTheory.Transcendence.Curves.RCost
open Cover
theorem liftKit [SpectralKit] (framed : ∀ {k : Type} [Field k] [CharZero k]
    {L : Line k} (A : Cover L), Framed A) :
    LiftKit where
  complex {L} A {R} hR {z} hz hd y hy := by
    let B := 64 * (L.d.natDegree + 2 : ℝ) * (A.deg + 1) * R
    have h : ComplexDisk A B z := .make A hR hz hd
    obtain ⟨x, hx, he, hs⟩ := (h.toLocal (framed A)).lift (j := 1)
      (by unfold cw D; omega) le_rfl (fun i => y i.1) zero_le_one (fun i => hy _)
    simp only [Nat.cast_one] at hx
    refine ⟨x, hx, fun p => ?_, ?_⟩
    · exact (A.coeff_zero_taylor p.1 x).symm.trans (congrFun he (p,0))
    · have hx' : x ∈ A.W (D L) := by simpa [D]
      have hn : D L < cw L := by unfold D cw; omega
      have hp := h.pos
      refine (h.spectral hn hx' ?_ (hs.mono hn le_rfl)).trans ?_
      · positivity
      · change _ ≤ B^(64 * cw L ^ 2)
        rw [mul_one, ← pow_mul, ← pow_add]
        exact pow_le_pow_right₀ h.one (by omega)
  finite {k} _ _ _ {Ω} _ _ _ {L} A ι {g} hg hu {c} hc hd j y hy := by
    have h : UnitDisk A ι c :=
      ⟨hc, hd, by simpa [hu] using SpectralKit.diskFinite A ι hg zero_lt_one hd⟩
    obtain ⟨x, hx, he, hs⟩ := (h.toLocal (framed A) (j + D L + 1)).lift
      (Nat.lt_succ_self (j + D L)) le_rfl y zero_le_one hy
    refine ⟨x, hx, he, ?_⟩
    apply h.spectral (n := L.d.natDegree + j) (by simpa) zero_le_one
    exact hs.mono (by unfold D; omega) (by simp)
end OAI.NumberTheory.Transcendence.Curves.RCost
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.RCost.Height ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost
open Cover
section
variable {k : Type} [Field k] [CharZero k] {L : Line k} (A : Cover L)
theorem framed : Framed A := by
  refine ⟨A.frame, fun i => (A.frame.wt_le i).trans (Nat.le_succ _), fun i => ?_⟩
  simpa [D] using A.frame.d_traceDual_W i
namespace Short
scoped instance : Frameable A := by
  obtain ⟨F,hw,hd⟩ := framed A
  exact ⟨F,hw,fun i => by simpa only [Algebra.smul_def] using hd i⟩
end Short
end
theorem assemblyStepLift [SpectralKit] : LiftKit := liftKit framed
namespace Short
open LaurentSeries Arith Arith.Gauge
variable {L : Line qbar} {A : Cover L} {c : qbar}
public def threshold (L : Line qbar) (e : ℕ+) : Option qbar → ℤ
  | none => -(pred L : ℤ) * e
  | some z => Polynomial.rootMultiplicity z L.d * (e : ℤ)
variable {z : Option qbar} {e : ℕ+} {j : ℤ}
theorem order_mulLow (x : A.W (D L)) (p : A.Branch (.id _) z e) :
    HasOrder (p.val (mulLow A x)) (threshold L e z) := by
  rw [mulLow, mulPunct_apply]
  cases z with
  | none =>
    apply p.hasOrder_none
    refine A.W_mono (show (L.d.natDegree : ℤ) + D L ≤ pred L by unfold pred; omega)
      (mul_mem_W (A.polynomial_mem_W fun _ => le_rfl) x.property)
  | some z =>
    rw [map_mul, punct, IsScalarTower.algebraMap_apply (Polynomial qbar) L.R A,
      p.algebraMap_apply]
    simpa [threshold, Line.order_subst_some] using
      (hasOrder_order (L.subst (.id _) (some z) e (algebraMap _ L.R L.d))).mul
        (p.hasOrder_some x.property.1)
theorem zero_H {x : A.W (B L)}
    (h : ∀ z : Option qbar, (∀ w ∈ z, L.d.eval w = 0) →
      ∀ e, A.Unwinds (.id _) z e → ∀ p : A.Branch (.id _) z e,
        HasOrder (p.val x) (threshold L e z)) :
    toH A x = 0 := by
  obtain ⟨e,he⟩ := A.exists_unwinds (.id _) none
  obtain ⟨y,hy,hx⟩ := divide_d (n := pred L) (a := x.val) (IsAlgClosed.splits _)
    (fun z hz => by
      obtain ⟨e,he⟩ := A.exists_unwinds (.id _) (some z)
      exact ⟨e,he,by simpa [threshold] using h (some z) (by simpa using hz) e he⟩)
    he (h none (by simp) e he)
  rw [toH, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact ⟨⟨y,by simpa [pred] using hy⟩, Subtype.ext ((Algebra.smul_def ..).symm.trans hx)⟩
public def testH (hj : j < threshold L e z) (p : A.Branch (.id _) z e) :
    H A →ₗ[qbar] qbar :=
  Submodule.liftQ _
    { toFun := fun x => (p.val x).coeff j
      map_add' := by intro x y; rw [Submodule.coe_add, map_add, HahnSeries.coeff_add]
      map_smul' := by
        intro r x
        rw [Submodule.coe_smul_of_tower, Algebra.smul_def, map_mul, p.val.commutes]
        change (algebraMap _ _ r * p.val x).coeff j = _
        rw [← Algebra.smul_def, HahnSeries.coeff_smul, RingHom.id_apply] }
    (by
      rintro _ ⟨x,rfl⟩
      exact LinearMap.mem_ker.mpr (hasOrder_iff.mp (order_mulLow x p) j hj))
public abbrev Place := Emb qbar
open Real
theorem detect {loss E : Place → ℝ} (h : ∀ v, A.Window c v (loss v))
    (hl : ∀ v, (2 * B L + 2 : ℝ) * loss v ≤ E v) :
    Detect (gh A c) E := by
  intro S hS
  obtain ⟨x0,hx0,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  obtain ⟨x,rfl⟩ := toH_surjective A x0
  have := mt (zero_H (x := x)) hne
  simp only [hasOrder_iff] at this
  push Not at this
  obtain ⟨z,hz,e,he,p0,j0,hj0,hc⟩ := this
  let P (j : ℤ) := ∃ p : A.Branch (.id _) z e,
    ∃ x, toH A x ∈ S ∧ (p.val x).coeff j ≠ 0
  have hb : ∃ b, ∀ j, P j → b ≤ j := by
    cases z with
    | none =>
      exact ⟨- (B L : ℤ) * e, fun j ⟨p,y,_,hy⟩ => le_of_not_gt fun hj =>
        hy (hasOrder_iff.mp (p.hasOrder_none y.property) j hj)⟩
    | some z =>
      exact ⟨0, fun j ⟨p,y,_,hy⟩ => le_of_not_gt fun hj =>
        hy (hasOrder_iff.mp (p.hasOrder_some y.property.1) j hj)⟩
  have hp0 : P j0 := ⟨p0,x,hx0,hc⟩
  obtain ⟨j,⟨p,y,hy,hc'⟩,min⟩ := Int.exists_least_of_bdd hb ⟨j0,hp0⟩
  refine ⟨testH ((min j0 hp0).trans_lt hj0) p, ⟨_,hy,hc'⟩, fun v a ha => ?_⟩
  apply le_mul_quotient (toH_surjective A) (exp_nonneg _)
  rintro b rfl
  have hm := (gw_semi (c := c) (v := v)).nonneg b
  refine ((h v).leading (j := j) b.property hm (short_gw c v b).jets hz he ?_ p).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hl v)) hm)
  exact fun q => hasOrder_iff.mpr fun i hi => by
    by_contra hn
    exact hi.not_ge (min i ⟨q,b,ha,hn⟩)
public abbrev wide (A : Cover L) := twistCap L * (A.deg+1)
theorem cap_lt_wide (A : Cover L) : cap A < wide A := by
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by unfold twistCap D; omega)
public structure Book (E : Place → ℝ) (n : ℕ) : Prop where
  light : Light E
  arch_le (v) : arch v (log (n+1)) ≤ E v
variable {E : Place → ℝ} {n : ℕ}
namespace Book
variable (h : Book E n)
include h
theorem nonneg (v) : 0 ≤ E v :=
  (arch_nonneg v (log_nonneg (show 1 ≤ (n:ℝ)+1 by simp))).trans (h.arch_le v)
theorem mono {m : ℕ} (hm : m ≤ n) : Book E m :=
  ⟨h.light, fun v => le_trans (arch_mono _ (log_le_log (by positivity) (by gcongr))) (h.arch_le v)⟩
theorem arch_lt (v) {m : ℕ} (hm : m ≤ n+1) : arch v (log m) ≤ E v := by
  rcases m.eq_zero_or_pos with rfl|hp
  · simpa using h.nonneg v
  exact le_trans (arch_mono _ (log_le_log (by positivity) (by exact_mod_cast hm))) (h.arch_le v)
theorem mean_nonneg : 0 ≤ mean E := Gauge.mean_nonneg h.light h.nonneg
theorem log_le : log (n+1) ≤ mean E :=
  (mean_arch _).symm.trans_le <| mean_mono (light_arch _) h.light h.arch_le
end Book
public structure Deck (A : Cover L) (c : qbar) (E : Place → ℝ) : Prop
    extends Book E (cap A) where
  ord : Ordinary A c
  station (v) : Station v A c (exp (E v))
  detect : Detect (gh A c) E
theorem fixed (hc : L.d.eval c ≠ 0) :
    ∃ F : Place → ℝ, Light F ∧ (∀ v, 0 ≤ F v) ∧
      ∀ v, Boundary (Gauge.abv v) L c 1 (len L) (exp (F v)) := by
  let d := boundary L c 1
  let x (i : Bool × Fin (len L)) := PowerSeries.coeff i.2.val (if i.1 then d else d⁻¹)
  have hx := Emb.budget_logsAff (Set.finite_range x)
  refine ⟨_, hx.light, hx.nonneg, fun v => ⟨?_, fun i hi => ?_, fun i hi => ?_⟩⟩
  · simpa [boundary, PowerSeries.isUnit_iff_constantCoeff, Polynomial.taylor_coeff_zero] using hc
  · exact v.abv_le_exp_logsAff (Set.finite_range x) (true, ⟨i,hi⟩)
  · exact v.abv_le_exp_logsAff (Set.finite_range x) (false, ⟨i,hi⟩)
theorem makeDeck (hc : L.d.eval c ≠ 0) (b : Book E (wide A))
    (hf : ∀ v, Boundary (Gauge.abv v) L c 1 (len L) (exp (E v)))
    {loss : Place → ℝ} (h : ∀ v, A.Window c v (loss v))
    (hl : ∀ v, (3 * len L) * loss v ≤ E v) :
    Deck A c E := by
  have ord := A.isSplitting (τ := .id _) hc
  refine ⟨b.mono (cap_lt_wide A).le, ord, fun v => {
    ord
    frame := framed A
    carry := ?_
    boundary := ⟨_,hf v⟩
    grow := ?_
    bdry := hf v
    size := fun m hm => exp_le_exp.mpr (b.arch_lt v (Nat.le_succ_of_le hm))
  }, detect h ?_⟩
  · refine ⟨one_le_exp (b.nonneg v), ?_⟩
    by_cases hv : IsArch v
    · right
      have hv' := b.arch_le v
      rw [arch_eq hv] at hv'
      refine le_trans ?_ ((log_le_iff_le_exp (by positivity)).mp hv')
      norm_cast
      apply Nat.le_succ_of_le
      exact Nat.mul_le_mul_right _ (by unfold len top B twistCap D; omega)
    · exact Or.inl (System.nonarch v hv)
  · intro n hn x hx M hm hs
    refine ShortJet.of_jets (fun i => ((h v).extend hx hm hs.jets _ i).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (le_trans
        (mul_le_mul_of_nonneg_right ?_ (h v).nonneg) (hl v))) hm))
    exact_mod_cast show 2*n+len L+1 ≤ 3*len L by omega
  · exact fun v => le_trans (mul_le_mul_of_nonneg_right (by unfold len top; push_cast; linarith)
      (h v).nonneg) (hl v)
public structure Joint (A T : Cover L) (c : qbar) (E : Place → ℝ) : Prop
    extends Book E (cap A * cap T) where
  lhs : Deck A c E
  rhs : Deck T c E
theorem log_wide (A T : Cover L) :
    log (↑(wide A * wide T) + 1) ≤
      2 * log (twistCap L + 1) + 2 * log (A.deg + T.deg + 2) := by
  let s := (twistCap L : ℝ) + 1
  let r := (A.deg : ℝ) + T.deg + 2
  have ha : (wide A : ℝ) + 1 ≤ s*r := by
    unfold wide s r; push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  have ht : (wide T : ℝ) + 1 ≤ s*r := by
    unfold wide s r; push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  have hs : 0 < s := by unfold s; positivity
  have hr : 0 < r := by unfold r; positivity
  rw [← mul_add, ← log_mul hs.ne' hr.ne', two_mul, ← log_mul (by positivity) (by positivity)]
  refine log_le_log (by positivity) (le_trans ?_ (mul_le_mul ha ht (by positivity) (by positivity)))
  push_cast; nlinarith
theorem exists_joint [WindowKit] (hc : L.d.eval c ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A T : Cover L, A.SplitBy T → T.Regular →
      ∃ E, Joint A T c E ∧ mean E ≤ C * log (A.deg + T.deg + 2) := by
  obtain ⟨F,hF,hF0,hFv⟩ := fixed hc
  obtain ⟨C,hC,win⟩ := WindowKit.bound L c hc
  let K := (3 : ℝ) * len L
  have hK : 0 ≤ K := by unfold K; positivity
  let a := mean F + 2 * log (twistCap L + 1)
  have ha : 0 ≤ a := add_nonneg (mean_nonneg hF hF0)
    (mul_nonneg (by norm_num) (log_nonneg (le_add_of_nonneg_left (by positivity))))
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨2 + a / log 2 + K*C, by
    have := div_nonneg ha h2.le
    have := mul_nonneg hK (zero_le_one.trans hC)
    linarith, fun A T hA hT => ?_⟩
  obtain ⟨loss,b,_,hw⟩ := win T.deg
  let W := wide A * wide T
  let s := log (W+1)
  have hs (v : Place) : 0 ≤ arch v s := arch_nonneg v (log_nonneg (by simp))
  let E (v : Place) := F v + K * loss v + arch v s
  have hkl := Light.const_mul K (show Light loss from b.light)
  have boo : Book E W :=
    ⟨(hF.add hkl).add (light_arch s), fun v => le_add_of_nonneg_left
      (add_nonneg (hF0 v) (mul_nonneg hK (b.nonneg v)))⟩
  have deck (S : Cover L) (hS : S.SplitBy T) (hle : wide S ≤ W) :
      Deck S c E := by
    refine makeDeck hc (boo.mono hle) (fun v => (hFv v).mono le_rfl
      (exp_le_exp.mpr ((le_add_of_nonneg_right (mul_nonneg hK (b.nonneg v))).trans
        (le_add_of_nonneg_right (hs v))))) (hw (hS.budget hT))
      (fun v => (le_add_of_nonneg_left (hF0 v)).trans (le_add_of_nonneg_right (hs v)))
  have pos (S : Cover L) : 1 ≤ wide S := (cap_lt_wide S).trans_le' (Nat.zero_le _)
  refine ⟨E, ⟨boo.mono (Nat.mul_le_mul (cap_lt_wide A).le (cap_lt_wide T).le),
    deck A hA (Nat.le_mul_of_pos_right _ (pos T)),
    deck T hT.left (Nat.le_mul_of_pos_left _ (pos A))⟩, ?_⟩
  let z := log (A.deg + T.deg + 2)
  have hz : a ≤ a / log 2 * z := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h2]
    exact mul_le_mul_of_nonneg_left (log_le_log (by norm_num) (le_add_of_nonneg_left (by positivity))) ha
  have hl : mean loss ≤ C*z :=
    b.cost.trans (mul_le_mul_of_nonneg_left
      (log_le_log (by positivity) (by simp)) (zero_le_one.trans hC))
  unfold E
  rw [mean_add (hF.add hkl) (light_arch s), mean_arch, mean_add hF hkl, mean_mul _ (show Light loss from b.light)]
  unfold s W
  unfold a z at *
  linear_combination hz + K * hl + log_wide A T
open Module Function
open scoped TensorProduct
local instance {I : Type} {A T : Cover L} (f : I → A.carrier →ₐ[L.R] T.carrier) : AddCommGroup (Image f) := Submodule.addCommGroup (Image f)
local instance {I : Type} {A T : Cover L} (f : I → A.carrier →ₐ[L.R] T.carrier) : Module qbar (Image f) := Submodule.module (Image f)
public abbrev rankOf (V : Type) [AddCommGroup V] [Module qbar V] := finrank qbar V
public def err (E : Place → ℝ) (n : ℕ) := n * mean E
public abbrev costOf {V : Type} [AddCommGroup V] [Module qbar V]
    (v : Place → V → ℝ) := cost v
namespace Book
variable (b : Book E n)
include b
theorem err_nonneg : 0 ≤ err E n := mul_nonneg (by positivity) b.mean_nonneg
theorem scaled {m : ℕ} (hm : m ≤ n) {p x : ℝ} (hp : 0 ≤ p) (hx : x ≤ p * mean E) :
    m * x ≤ p * err E n := by
  unfold err
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hx (by positivity) |>.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (mul_nonneg hp b.mean_nonneg))
theorem scale_exp {m : ℕ} (hm : m ≤ n) (p : ℕ) :
    m * mean (fun v => (p : ℝ)*E v) ≤ p * err E n := by
  rw [mean_mul _ b.light]
  exact b.scaled hm (by positivity) le_rfl
theorem log_small {m : ℕ} (hm : m ≤ n) : log m ≤ mean E :=
  (mean_arch _).symm.trans_le <| mean_mono (light_arch _) b.light
    (fun v => b.arch_lt v (Nat.le_succ_of_le hm))
theorem sized {m : ℕ} (hm : m ≤ n) {x : ℝ} (hx : x ≤ mean E) :
    m*x ≤ err E n := by simpa using b.scaled hm zero_le_one (by simpa using hx)
variable {U V W : Type} [AddCommGroup U] [Module qbar U]
  [AddCommGroup V] [Module qbar V] [FiniteDimensional qbar V]
  [AddCommGroup W] [Module qbar W]
  {i : U →ₗ[qbar] V} {j : V →ₗ[qbar] W}
  {f : Place → U → ℝ} {g : Place → V → ℝ} {h : Place → W → ℝ}
section
variable (d : rankOf V ≤ n) (hf : Good f) (hg : Good g) (hh : Good h)
  (hi : Function.Injective i) (hj : Surjective j) (he : LinearMap.ker j = LinearMap.range i)
  (p q : ℕ)
include d hf hg hh hi hj he
theorem middle_le
    (hp : ∀ v x, g v (i x) ≤ exp (E v)^p * f v x)
    (hq : ∀ v y, quotient (g v) j y ≤ exp (E v)^q * h v y) :
    cost g ≤ cost f + cost h + (p+q : ℝ)*err E n := by
  refine (hg.cost_exact_le_of_bound hf hh hi hj (LinearMap.exact_iff.mpr he)
    (b.light.const_mul (p : ℝ)) (b.light.const_mul (q : ℝ))
    (by simpa only [exp_nat_mul]) (by simpa only [exp_nat_mul])).trans ?_
  linear_combination
    b.scale_exp ((LinearMap.finrank_le_finrank_of_injective hi).trans d) p +
    b.scale_exp ((LinearMap.finrank_le_finrank_of_surjective hj).trans d) q
theorem le_middle
    (hp : ∀ v x, f v x ≤ exp (E v)^p * g v (i x))
    (hq : ∀ v y, h v (j y) ≤ exp (E v)^q * g v y) :
    cost f + cost h ≤ cost g + (p+q+1 : ℝ)*err E n := by
  refine (hg.le_cost_exact_of_bound hf hh hi hj (LinearMap.exact_iff.mpr he)
    (b.light.const_mul (p : ℝ)) (b.light.const_mul (q : ℝ))
    (by simpa only [exp_nat_mul]) (by simpa only [exp_nat_mul])).trans ?_
  have di := (LinearMap.finrank_le_finrank_of_injective hi).trans d
  linear_combination
    b.scale_exp di p + b.sized di (b.log_small d) +
    b.scale_exp ((LinearMap.finrank_le_finrank_of_surjective hj).trans d) q
end
theorem detected (d : rankOf V ≤ n) (hg : Good g) (hh : Good h)
    (hj : Surjective j)
    (hq : ∀ v y, h v (j y) ≤ exp (E v)^3 * g v y)
    {D : Place → ℝ} (det : Detect g D) (bd : Light D) (hd : mean D ≤ 3 * mean E) :
    cost h ≤ cost g + 8 * err E n := by
  let S := LinearMap.ker j
  have hs := hg.submodule S
  have h1 := b.le_middle d hs hg hh S.subtype_injective hj
    (Submodule.range_subtype _).symm 0 3 (by simp) hq
  have ds := S.finrank_le.trans d
  push_cast at h1
  linear_combination h1 + (det.submodule S).le_cost hs bd +
    b.scaled ds (by norm_num) hd + b.sized ds (b.log_small ds)
end Book
theorem swap_err {d m n : ℕ} (hd : d ≤ m) (h : 0 ≤ mean E) {x p : ℝ}
    (hp : 0 ≤ p) (hx : x ≤ p * err E n) :
    d*x ≤ p*err E (m*n) := by
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
  unfold err
  rw [Nat.cast_mul, mul_left_comm, ← mul_assoc (d:ℝ)]
  gcongr
theorem swap_err' {d m n : ℕ} (hd : d ≤ n) (h : 0 ≤ mean E) {x p : ℝ}
    (hp : 0 ≤ p) (hx : x ≤ p * err E m) :
    d*x ≤ p*err E (m*n) :=
  Nat.mul_comm n m ▸ swap_err hd h hp hx
theorem len_twist (L : Line qbar) : len L ≤ twistCap L := by
  unfold len top B twistCap D
  omega
public abbrev wc (A : Cover L) (c : qbar) (n : ℕ) := costOf (gw A c n)
public abbrev base (A : Cover L) (c : qbar) := wc A c (D L)
namespace Deck
variable (a : Deck A c E)
include a
theorem good (n) : Good (P := Place) (gw A c n) := gw_good Place a.ord n
theorem hgood : Good (P := Place) (gh A c) := gh_good Place a.ord
theorem transport (hn : D L ≤ n) (hl : n < len L) :
    wc A c n - base A c ≤ 7 * err E (cap A) ∧
    base A c - wc A c n ≤ 2 * err E (cap A) := by
  let j := n - D L
  have e : j + D L = n := Nat.sub_add_cancel hn
  have ez : (j : ℤ) + D L = n := by omega
  have hi := A.Wshift_injective c j ez.le
  have he := A.frame.ker_Wjets a.ord ez
  have hj : Surjective (A.Wjets n c j) := A.frame.Wjets_surjective a.ord fun i => by
    have := A.frame.wt_le i
    unfold D at e; omega
  have dn := dim_bound A (hl.trans_le (len_twist L))
  have dj := (LinearMap.finrank_le_finrank_of_surjective hj).trans dn
  rw [finrank_fintype_fun_eq_card] at dj
  unfold base wc costOf
  constructor
  · have h := a.middle_le dn (a.good _) (a.good _) good_sup hi hj he 0 7
      (fun v x => by rw [pow_zero, one_mul, gw_shift v e])
      (fun v y => by
        obtain ⟨x,rfl,hx⟩ := (a.station v).jets_lift hl e.le y
        exact (gw_semi.quotient_le _ _).trans hx)
    simp only [Nat.cast_zero, Nat.cast_ofNat] at h
    linear_combination h + cost_sup_le_zero (P := Place) (ι := J A c j)
  · have h := a.le_middle dn (a.good _) (a.good _) good_sup hi hj he 0 0
      (fun v x => by rw [pow_zero, one_mul, gw_shift v e])
      (fun v x => by rw [pow_zero, one_mul]; exact gw_jets v (by omega) x)
    simp only [Nat.cast_zero] at h
    linear_combination h + le_cost_sup (P := Place) (ι := J A c j) + a.sized dj (a.log_small dj)
theorem longer (hn : D L ≤ n) (hl : n < len L) {l : ℕ}
    (hl₁ : n < l) (hl₂ : l ≤ len L) :
    jetCost A c n l ≤ base A c + 8 * err E (cap A) := by
  refine ((jetGauge_good Place a.ord hl₁).cost_le_add (a.good _) a.light
    (fun v => (a.station v).gw_long hl hl₂)).trans ?_
  linear_combination (a.transport hn hl).1 +
    a.sized (dim_bound A (hl.trans_le (len_twist L))) le_rfl
end Deck
theorem b_len (L : Line qbar) : B L < len L := by unfold len top; omega
theorem d_b (L : Line qbar) : D L ≤ B L := Nat.le_add_right ..
theorem b_cap (L : Line qbar) : B L < twistCap L := (b_len L).trans_le (len_twist L)
theorem Deck.boundary_cost (a : Deck A c E) :
    costOf (gh A c) ≤ 11 * err E (cap A) := by
  have h := a.le_middle (dim_bound A (b_cap L)) (a.good (D L)) (a.good _) a.hgood
    (mulPunct_injective A le_rfl) (toH_surjective A) (Submodule.ker_mkQ _) 3 0
    (fun v => (a.station v).le_punct _ (b_len L))
    (fun v x => by rw [pow_zero, one_mul]; exact gw_semi.quotient_le _ _)
  simp only [Nat.cast_ofNat, Nat.cast_zero] at h
  linear_combination h + (a.transport (d_b L) (b_len L)).1
namespace Joint
variable {T : Cover L} {f : Fin A.deg → A →ₐ[L.R] T}
variable (b : Joint A T c E)
include b
theorem igood (f : Fin A.deg → A →ₐ[L.R] T) : Good (P := Place) (gi f c) :=
  gi_good Place f b.rhs.ord
theorem egood (hc : Contains f) : Good (P := Place) (hc.ge c) :=
  hc.ge_good Place b.rhs.ord
theorem edge_cost (hc : Contains f) :
    costOf (hc.ge c) ≤ 30 * err E (cap A * cap T) := by
  obtain ⟨e,s,he⟩ := hc.edge_descent
  have ha := b.lhs.hgood
  have ht := b.rhs.hgood
  have d := b.lhs.detect.tensor b.rhs.detect ha ht
  refine (b.detected (dim_H_tensor A T) (ha.tensor ht) (b.egood hc) s
    (fun v => (b.lhs.station v).descent_le (b.rhs.station v) hc e he)
    d ((b.light.add b.light).add (light_arch _)) ?_).trans ?_
  · rw [mean_add (b.light.add b.light) (light_arch _), mean_add b.light b.light, mean_arch]
    linear_combination b.rhs.log_small (dim_H T)
  · linear_combination (ha.cost_tensor ht).1 +
      swap_err' (dim_H T) b.mean_nonneg (by norm_num) b.lhs.boundary_cost +
      swap_err (dim_H A) b.mean_nonneg (by norm_num) b.rhs.boundary_cost
theorem image_cost (hc : Contains f) :
    costOf (gi f c) ≤ A.deg * base T c + 40 * err E (cap A * cap T) := by
  have gm := b.rhs.good (mid L)
  have h := b.middle_le (dim_image f) gm.copies (b.igood f) (b.egood hc)
    hc.bulk_injective hc.toEdge_surjective (Submodule.ker_mkQ hc.bulk.range) 3 0
    (fun v => Station.bulk_le (b.rhs.station v) hc)
    (fun v z => by rw [pow_zero, one_mul])
  simp only [Nat.cast_ofNat, Nat.cast_zero] at h
  have hh := (gm.cost_copies (κ := Fin A.deg)).1
  rw [Fintype.card_fin] at hh
  have t := (b.rhs.transport (n := mid L) (Nat.le_add_left ..)
    (by unfold mid len top B; omega)).1
  have hd : A.deg ≤ cap A := Nat.le_mul_of_pos_left _ (by unfold twistCap D; omega)
  linear_combination h + hh + b.edge_cost hc + swap_err hd b.mean_nonneg (by norm_num) t
theorem tw_good (n : ℕ) : Good (P := Place) (gtw A T c n) :=
  gtw_good Place b.lhs.ord b.rhs.ord n
theorem along (hf : Splits f) :
    costOf (gtw A T c (B L)) ≤
      costOf (gtw A T c (pred L)) + A.deg * base T c + 54 * err E (cap A * cap T) := by
  let u := Classical.ofNonempty (α := Place)
  have h := b.middle_le (dim_TW A T (b_cap L)) (b.tw_good (pred L)) (b.tw_good (B L)) (b.igood f)
    ((b.lhs.station u).diff_injective (b.rhs.station u))
    (show Surjective (onto f) from LinearMap.surjective_rangeRestrict _)
    ((b.lhs.station u).ker_onto (b.rhs.station u) hf) 2 12
    (fun v => (b.lhs.station v).diff_le (b.rhs.station v) (b_len L))
    (fun v y => by
      obtain ⟨x,rfl,hx⟩ := (b.lhs.station v).onto_lift (b.rhs.station v) hf y
      exact (((b.tw_good (B L)).seminorm v).quotient_le _ _).trans hx)
  simp only [Nat.cast_ofNat] at h
  linear_combination h + b.image_cost (contains f hf)
public def term (A T : Cover L) (c : qbar) (n : ℕ) :=
  rankOf (T.W n) * base A c + rankOf (A.W n) * base T c
theorem approx_term (hn : D L ≤ n) (hl : n < len L) :
    costOf (gtw A T c n) - term A T c n ≤ 14 * err E (cap A * cap T) ∧
    term A T c n - costOf (gtw A T c n) ≤ 5 * err E (cap A * cap T) := by
  have a := b.lhs.transport hn hl
  have t := b.rhs.transport hn hl
  have l := hl.trans_le (len_twist L)
  have d := dim_TW A T l
  have h := (b.lhs.good n).cost_tensor (b.rhs.good n)
  unfold term
  constructor
  · linear_combination h.1 +
      swap_err' (dim_bound T l) b.mean_nonneg (by norm_num) a.1 +
      swap_err (dim_bound A l) b.mean_nonneg (by norm_num) t.1
  · linear_combination h.2 + b.sized d (b.log_small d) +
      swap_err' (dim_bound T l) b.mean_nonneg (by norm_num) a.2 +
      swap_err (dim_bound A l) b.mean_nonneg (by norm_num) t.2
theorem diagonal (hf : Splits f) :
    T.deg * base A c ≤ 73 * err E (cap A * cap T) := by
  have hp : D L ≤ pred L := Nat.le_add_right ..
  have jump (A : Cover L) : rankOf (A.W (B L)) = rankOf (A.W (pred L)) + A.deg := by
    have := dim_jump A (pred L) 1 hp
    rw [one_mul] at this
    exact this
  have e : term A T c (B L) - term A T c (pred L) =
      T.deg * base A c + A.deg * base T c := by
    rw [term, term, jump, jump]
    simp only [Nat.cast_add]
    ring
  linear_combination b.along hf + (b.approx_term (d_b L) (b_len L)).2 +
    (b.approx_term hp ((Nat.lt_succ_self _).trans (b_len L))).1 - e
end Joint
theorem joint_bound {T : Cover L} (b : Joint A T c E) (hf : A.SplitBy T) (hT : T.Regular)
    (hn : D L ≤ n) (hl : n < len L) {l : ℕ} (hl₁ : n < l) (hl₂ : l ≤ len L) :
    jetCost A c n l ≤ ((73 * twistCap L + 8) * twistCap L) * A.deg * mean E := by
  obtain ⟨f,hf⟩ := hf
  have d := b.diagonal hf
  have t := b.lhs.longer hn hl hl₁ hl₂
  have ht : 0 < (T.deg : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hT.right
  unfold err cap at d t
  simp only [Nat.cast_mul] at d t ⊢
  apply le_of_mul_le_mul_left _ ht
  linear_combination d + (T.deg : ℝ) * t
theorem assemblyStepHeight [WindowKit] : DetCost where
  spec L c hc := by
    obtain ⟨C,hC,h⟩ := exists_joint hc
    let K := ((73 : ℝ) * twistCap L + 8) * twistCap L
    have ht : 1 ≤ (twistCap L : ℝ) := by
      exact_mod_cast show 1 ≤ twistCap L by unfold twistCap D; omega
    have hk : 1 ≤ K := one_le_mul_of_one_le_of_one_le (by linarith) ht
    refine ⟨K*C, one_le_mul_of_one_le_of_one_le hk hC, ?_⟩
    intro A T hf hT n hn hn' l hl hl'
    obtain ⟨E,b,hE⟩ := h A T hf hT
    have e : len L = 4 * (L.d.natDegree + 1) + 2 := by unfold len top B D; omega
    refine (joint_bound b hf hT hn (by omega) hl (by omega)).trans ?_
    have hk' : 0 ≤ K := zero_le_one.trans hk
    change K * _ * _ ≤ _
    linear_combination (K * A.deg) * hE
end Short
end RCost
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.RCost.SplitMap ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover
open Function
variable {k : Type} [Field k] {L : Line k} {A T : Cover L}
variable {K : Type} [Field K] {M : Line K} {B S : Cover M}
variable {I : Type*} {f : I → A →ₐ[L.R] T} {σ : k →+* K}
theorem Splits.change (h : Splits f) (e : Change σ A B) (d : Change σ T S) :
    Splits (fun i => e.hom d (f i)) := by
  intro E _ _ ι x p
  apply (Bijective.of_comp_iff' (e.fiber ι x).bijective _).mp
  convert h (d.fiber ι x p) using 1
  funext i
  exact Subtype.ext (e.pt_pull d (f i) ι p.val)
theorem SplitBy.change (h : A.SplitBy T) (e : Change σ A B) (d : Change σ T S) :
    B.SplitBy S := by
  obtain ⟨_, hf⟩ := h
  exact Splits.splitBy (hf.change e d) (finCongr e.deg.symm)
theorem Regular.change (h : A.Regular) (e : Change σ A B) : B.Regular :=
  ⟨h.1.change e e, e.deg.trans_ne h.2⟩
theorem SplitBy.map (h : A.SplitBy T) (σ : k →+* K) :
    (A.map σ).SplitBy (T.map σ) := h.change (A.change σ) (T.change σ)
theorem Regular.map (h : A.Regular) (σ : k →+* K) :
    (A.map σ).Regular := h.change (A.change σ)
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Taylor.Change ===
section
section
namespace OAI.NumberTheory.Transcendence.Curves.Cover.Change
variable {k k' : Type} [Field k] [Field k'] {L : Line k} {L' : Line k'}
  {A : Cover L} {B : Cover L'} {σ : k →+* k'} (e : Change σ A B)
@[simp] theorem hasse_map (i : ℕ) (a : A) :
    B.hasse i (e a) = e (A.hasse i a) :=
  A.hasse_naturality B σ e.toRingHom e.map_base e.map_t i a
@[simp] theorem δ_map (a : A) :
    B.δ (e a) = e (A.δ a) := by
  simpa only [hasse_one] using e.hasse_map 1 a
section
variable {R : Type*} [CommRing R] {ι : k →+* R} {ι' : k' →+* R}
theorem taylor_of_pt {q : B.Pt ι'} {p : A.Pt ι} (h : ∀ a, q (e a) = p a) (a : A) :
    B.taylor q (e a) = A.taylor p a := by
  ext
  rw [coeff_taylor, coeff_taylor, hasse_map, h]
end
variable {R : Type} [CommRing R] {ι' : k' →+* R}
@[simp] theorem taylor_map (q : B.Pt ι') (a : A) :
    B.taylor q (e a) = A.taylor (e.pt _ q) a :=
  e.taylor_of_pt (fun _ => rfl) _
theorem taylor_pt_symm (p : A.Pt (ι'.comp σ)) (a : A) :
    B.taylor ((e.pt ι').symm p) (e a) = A.taylor p a := by
  simp
end OAI.NumberTheory.Transcendence.Curves.Cover.Change
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Taylor.Echelon ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Echelon
open Function Module Real
open scoped Classical
variable {K V J S T : Type*} [Field K] [AddCommGroup V] [Module K V] [LinearOrder S]
section
variable (key : J → S) (f : V →ₗ[K] J → K)
public def poles : Set J :=
  {j | ∃ x : V, f x j ≠ 0 ∧ ∀ i, key i < key j → f x i = 0}
public def select : V →ₗ[K] poles key f → K where
  toFun x j := f x j
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
variable {key f} [Fintype J]
theorem vanishes {x : V} {Z : Set J}
    (h : ∀ j ∈ Z, ∀ i, key i < key j → i ∈ Z)
    (hp : ∀ j ∈ poles key f, j ∈ Z → f x j = 0) :
    ∀ j ∈ Z, f x j = 0 := by
  by_contra! hn
  let bad := Finset.univ.filter fun j => j ∈ Z ∧ f x j ≠ 0
  obtain ⟨j,hj,hmin⟩ := bad.exists_min_image key (by simpa [bad,Finset.Nonempty])
  obtain ⟨_,hz,hne⟩ := Finset.mem_filter.mp hj
  refine hne (hp j ⟨x,hne,fun i hi => ?_⟩ hz)
  exact of_not_not fun he => hi.not_ge
    (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h j hz i hi,he⟩))
theorem bijective (hk : Injective key) (hf : Injective f) :
    Bijective (select key f) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply hf
    rw [map_zero]
    exact funext fun j => vanishes (key := key) (Z := Set.univ) (by simp)
      (fun i hi _ => congrFun hx ⟨i,hi⟩) j trivial
  intro v
  suffices ∀ Z : Finset (poles key f), ∃ x, ∀ i ∈ Z, f x i = v i by
    obtain ⟨x,hx⟩ := this Finset.univ
    exact ⟨x, funext fun i => hx i (Finset.mem_univ _)⟩
  intro Z
  induction Z using Finset.induction_on_max_value (fun (j : poles key f) => key j.val) with
  | empty => exact ⟨0, by simp⟩
  | insert j Z hj le ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy,hy'⟩ := j.property
    refine ⟨x + ((v j - f x j) / f y j) • y, fun i hi => ?_⟩
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [div_mul_cancel₀ _ hy, add_sub_cancel]
    · have ne : key i ≠ key j := fun he => hj (Subtype.ext (hk he) ▸ hi)
      rw [hy' i (lt_of_le_of_ne (le i hi) ne), mul_zero, add_zero, hx i hi]
variable (hk : Injective key) (hf : Injective f)
public def eqv : V ≃ₗ[K] poles key f → K :=
  LinearEquiv.ofBijective (select key f) (bijective hk hf)
public def interpolate : (J → K) →ₗ[K] V :=
  (eqv hk hf).symm.toLinearMap ∘ₗ LinearMap.pi (fun i => LinearMap.proj i.val)
theorem interp_at (w : J → K) (i : poles key f) :
    f (interpolate hk hf w) i = w i :=
  congrFun ((eqv hk hf).apply_symm_apply (fun j => w j)) i
theorem interp_eq (x : V) : interpolate hk hf (f x) = x :=
  (eqv hk hf).symm_apply_apply x
include hk hf in
theorem card : Fintype.card (poles key f) = finrank K V :=
  (finrank_eq_card_basis (Basis.ofEquivFun (eqv hk hf))).symm
theorem compatible {key' : J → S} (hk' : Injective key')
    (e : Equiv.Perm J) (he : ∀ j, key' (e j) = key j)
    (σ : K →+* K) (hσ : ∀ x, ∃ y, ∀ j, σ (f x j) = f y (e j))
    (w : J → K) (hw : ∀ j, σ (w j) = w (e j)) (j : J) :
    σ (f (interpolate hk hf w) j) = f (interpolate hk' hf w) (e j) := by
  have hm : Set.MapsTo e (poles key f) (poles key' f) := by
    rintro i ⟨x,ne,hx⟩
    obtain ⟨y,hy⟩ := hσ x
    refine ⟨y, by simpa [← hy], fun j hj => ?_⟩
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [← hy, hx j (by simpa [he] using hj), map_zero]
  have hb := (Fintype.bijective_iff_injective_and_card (Set.MapsTo.restrict _ _ _ hm)).mpr
    ⟨fun i j h => Subtype.ext (e.injective (congrArg Subtype.val h)),
      (card hk hf).trans (card hk' hf).symm⟩
  obtain ⟨y,hy⟩ := hσ (interpolate hk hf w)
  suffices y = interpolate hk' hf w from this ▸ hy j
  apply (eqv hk' hf).injective
  funext i
  change f y i = f _ i
  rw [interp_at]
  obtain ⟨i,rfl⟩ := hb.2 i
  change f y (e i) = w (e i)
  rw [← hy, interp_at, hw]
theorem bounds [CharZero K] [Algebra.IsAlgebraic ℚ K] {N : ℝ}
    (hc : Gauge.cost (fun v : Emb K => Gauge.test v f) ≤ N)
    (hd : (finrank K V : ℝ) ≤ N) :
    ∃ l, Emb.Budget l (N + (N + N*N)) ∧
      ∀ (v : Emb K) (w : J → K) (b : ℝ),
        (∀ j, v.abv (w j) ≤ exp b) →
        ∀ j, v.abv (f (interpolate hk hf w) j) ≤ exp (l v + b) := by
  let a := Basis.ofEquivFun (eqv hk hf)
  have hr (i) (x) : a.repr x i = f x i := Basis.ofEquivFun_repr_apply ..
  have p : Gauge.Pivot f a := fun i => ⟨i, fun x => (hr i x).symm⟩
  obtain ⟨u,m,nn,hu⟩ := p.exists_height_bound (P := Emb K)
  have hn := (Nat.cast_nonneg _).trans hd
  have bu : Emb.Budget u (N + N*N) :=
    ⟨m.1,nn,m.2.le.trans (add_le_add hc (mul_le_mul_of_nonneg
      hd ((log_le_self (by positivity)).trans hd) (by positivity) hn))⟩
  refine ⟨_,(Emb.budget_arch hn).add bu, fun v w b hw j => ?_⟩
  rw [← a.sum_repr (interpolate hk hf w), map_sum, Finset.sum_apply, add_assoc]
  refine v.abv_sum_le_of_card ?_ fun i _ => ?_
  · rw [Finset.card_univ, card hk hf]; linarith [add_one_le_exp N]
  rw [map_smul, Pi.smul_apply, hr, interp_at, smul_eq_mul, mul_comm]
  exact v.abv_mul_le (hu v i j) (hw i)
end
public def expense (N : ℝ) := N + (N + N * (N + (N + N*N)))
theorem exists_projection [CharZero K] [Algebra.IsAlgebraic ℚ K]
    [Fintype J] [Fintype T] [Nonempty T]
    (key : T → J → S) (hk : ∀ t, Injective (key t))
    (f : V →ₗ[K] J → K) (hf : Injective f) {N : ℝ}
    (hc : Gauge.cost (fun v : Emb K => Gauge.test v f) ≤ N)
    (hd : (finrank K V : ℝ) ≤ N)
    (ht : (Fintype.card T : ℝ) ≤ N) :
    ∃ P : (J → K) →ₗ[K] (J → K),
      (∀ w, ∃ x, f x = P w) ∧
      (∀ x, P (f x) = f x) ∧
      (∀ Z : Set J, (∀ t, ∀ j ∈ Z, ∀ i, key t i < key t j → i ∈ Z) →
        ∀ w : J → K, (∀ j ∈ Z, w j = 0) → ∀ j ∈ Z, P w j = 0) ∧
      (∀ (e : Equiv.Perm J) (s : Equiv.Perm T), (∀ t j, key (s t) (e j) = key t j) →
        ∀ σ : K →+* K, (∀ x, ∃ y, ∀ j, σ (f x j) = f y (e j)) →
          ∀ w : J → K, (∀ j, σ (w j) = w (e j)) → ∀ j, σ (P w j) = P w (e j)) ∧
      ∃ l, Emb.Budget l (expense N) ∧
        ∀ (v : Emb K) (w : J → K) (b : ℝ),
          (∀ j, v.abv (w j) ≤ exp b) → ∀ j, v.abv (P w j) ≤ exp (l v + b) := by
  let g := (Fintype.card T : K)
  have hg : g ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let F := g⁻¹ • (∑ t, interpolate (hk t) hf)
  let P := f ∘ₗ F
  have app (w j) :
      P w j = g⁻¹ * ∑ t, f (interpolate (hk t) hf w) j := by
    simp [P,F,Finset.sum_apply]
  refine ⟨P, fun w => ⟨F w,rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    funext j
    simp_rw [app, interp_eq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hg _
  · intro Z hz w hw j hj
    rw [app, Finset.sum_eq_zero, mul_zero]
    intro t _
    exact vanishes (hz t) (fun i hi hi' =>
      (interp_at _ _ w ⟨i,hi⟩).trans (hw i hi')) j hj
  · intro e s he σ hσ w hw j
    rw [app, app, map_mul, map_inv₀, map_sum, show σ g = g by simp [g]]
    congr 1
    exact Fintype.sum_equiv s _ _ fun t =>
      compatible (hk t) hf (hk (s t)) e (he t) σ hσ w hw j
  choose u bu hu using (fun t => bounds (hk t) hf hc hd)
  have hone : (1 : ℝ) ≤ Fintype.card T := by exact_mod_cast Fintype.card_pos (α := T)
  have hn : 0 ≤ N := zero_le_one.trans (hone.trans ht)
  let y (_ : Unit) := g⁻¹
  have hy : affineHeight y ≤ N := by
    change height _ ≤ _
    rw [height_inv]
    have h := height_intCast K (Fintype.card T : ℤ)
    rw [Int.cast_natCast, Int.norm_natCast, max_eq_right hone] at h
    exact h.le.trans ((log_le_self (by positivity)).trans ht)
  have fin := Set.finite_range y
  have bs := Emb.Budget.sum (s := Finset.univ) (fun t _ => bu t)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at bs
  refine ⟨_, ((Emb.budget_logsAff fin).mono hy).add ((Emb.budget_arch hn).add
    (bs.mono (mul_le_mul_of_nonneg_right ht (by positivity)))), fun v w b hw j => ?_⟩
  rw [app, add_assoc]
  refine v.abv_mul_le (v.abv_le_exp_logsAff fin ()) ?_
  rw [add_assoc]
  refine v.abv_sum_le_of_card (by rw [Finset.card_univ]; linarith [add_one_le_exp N])
    fun t h => (hu t v w b hw j).trans ?_
  exact exp_le_exp.mpr (add_le_add_left
    (Finset.single_le_sum (f := fun t => u t v) (fun a _ => (bu a).nonneg v) h) b)
end OAI.NumberTheory.Transcendence.Arith.Echelon
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Taylor.Economy ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover.Economy
open Arith Real
variable {M : Line qbar} {B : Cover M} {c : qbar} {D : ℕ}
public abbrev Slot (B : Cover M) (c : qbar) := B.Fiber (.id qbar) c
public abbrev Vec (B : Cover M) (c : qbar) := Slot B c → qbar
public abbrev Idx (B : Cover M) (c : qbar) (D : ℕ) := Slot B c × Fin (D+1)
public abbrev Jet (B : Cover M) (c : qbar) (D : ℕ) := Idx B c D → qbar
public def val (c : qbar) : B →ₗ[qbar] Vec B c where
  toFun x p := p.val x
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp [Sol.map_smul]
public abbrev j (c : qbar) (D : ℕ) : B →ₗ[qbar] Jet B c D := B.jets c (D+1)
public def head : Jet B c D →ₗ[qbar] Vec B c := LinearMap.pi fun p => LinearMap.proj (p,0)
theorem head_j (x : B) : head (j c D x) = val c x := by
  funext p
  change B.jets c _ x (p,0) = p.val x
  simp [jets_apply]
public structure Symm (B : Cover M) (c : qbar) where
  σ : qbar →+* qbar
  e : Equiv.Perm (Slot B c)
namespace Symm
variable (s : Symm B c)
public def idx (D : ℕ) : Equiv.Perm (Idx B c D) := s.e.prodCongr (Equiv.refl _)
public def fixed (x : Vec B c) := ∀ p, s.σ (x p) = x (s.e p)
public def preserved (x : Jet B c D) := ∀ i, s.σ (x i) = x (s.idx D i)
public def preserves (P : Jet B c D →ₗ[qbar] Jet B c D) :=
  ∀ w, s.preserved w → s.preserved (P w)
end Symm
public def cheap (v : Emb qbar) (b : ℝ) {I : Type} (x : I → qbar) :=
  ∀ i, v.abv (x i) ≤ exp b
theorem cheap.mono {v : Emb qbar} {a b : ℝ} {I : Type} {x : I → qbar}
    (h : cheap v a x) (hab : a ≤ b) : cheap v b x :=
  fun i => (h i).trans (exp_le_exp.mpr hab)
section Combining
public abbrev Proj (B : Cover M) (c : qbar) (D : ℕ) :=
  Jet B c (2*D) →ₗ[qbar] Jet B c (2*D)
public structure Good (P : Proj B c D) (l : Emb qbar → ℝ) : Prop where
  ok : M.d.eval c ≠ 0
  nonneg : ∀ v, 0 ≤ l v
  image w : ∃ x ∈ B.W D, j c (2*D) x = P w
  id {x} : x ∈ B.W D → P (j c (2*D) x) = j c (2*D) x
  tri (k : ℕ) (u w : Jet B c (2*D)) :
    (∀ i : Idx B c (2*D), i.2.val < k → u i = w i) →
    ∀ i : Idx B c (2*D), i.2.val < k → P u i = P w i
  cost v b w : cheap v b w → cheap v (l v + b) (P w)
public abbrev Lift (B : Cover M) (c : qbar) (D : ℕ) :=
  Vec B c →ₗ[qbar] Jet B c D
public structure Partial (P : Proj B c D) (m : ℕ) (l : Emb qbar → ℝ)
    (H : Lift B c D) : Prop where
  image w : ∃ x ∈ B.W m, j c D x = H w
  lead {x} : x ∈ B.W m → head (H (val c x)) = val c x
  fixed (s : Symm B c) : s.preserves P → ∀ w, s.fixed w → s.preserved (H w)
  cost v b w : cheap v b w → cheap v (l v + b) (H w)
public def inject (k : ℕ) : Vec B c →ₗ[qbar] Jet B c D where
  toFun w i := if i.2.val = k then w i.1 else 0
  map_add' _ _ := by funext i; by_cases h : i.2.val = k <;> simp [h]
  map_smul' _ _ := by ext; simp
variable {P : Proj B c D} {l : Emb qbar → ℝ} (h : Good P l)
include h
theorem partial_lift {m : ℕ} (hm : m ≤ D) :
    ∃ H, Partial P m l H := by
  let k := D-m
  let e (i : Idx B c D) : Idx B c (2*D) := (i.1, ⟨k+i.2, by omega⟩)
  refine ⟨LinearMap.pi (fun i => (LinearMap.proj (e i)).comp (P.comp (inject k))),
    ?_, ?_, ?_, ?_⟩
  · intro w
    obtain ⟨y,hy,eq⟩ := h.image (inject k w)
    have hz : B.jets c k y = 0 := by
      funext i
      change j c (2*D) y (i.1, ⟨i.2,by omega⟩) = 0
      rw [eq, h.tri k (inject k w) 0 (fun u hu => if_neg hu.ne), map_zero]
      rfl
      exact i.2.2
    obtain ⟨x,hx,rfl⟩ := (B.frame.jets_zero_iff (B.isSplitting h.ok) hy).mp hz
    rw [show (D : ℤ)-k = m by omega] at hx
    refine ⟨x,hx,funext fun i => ?_⟩
    change _ = P (inject k w) (e i)
    rw [← eq]
    dsimp only [j]
    rw [jets_shift]
    simp [e, jets_apply]
  · intro x hx
    let y := (B.t-algebraMap qbar B c)^k * x
    have hy : y ∈ B.W D :=
      B.W_mono (by omega : (k:ℤ)+m ≤ D) (mul_mem_W (B.shift_mem c k) hx)
    have hs : ∀ i : Idx B c (2*D), i.2.val < k+1 →
        inject k (val c x) i = j c (2*D) y i := by
      rintro ⟨p,n⟩ hn
      dsimp only [j,y]
      rw [jets_shift]
      change (if n.val = k then p.val x else 0) = if k ≤ n.val then _ else _
      change n.val < k+1 at hn
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hl | hi
      · rw [if_neg hl.ne, if_neg (not_le.mpr hl)]
      · rw [if_pos hi, if_pos hi.ge]
        simp [jets_apply, hi]
    funext p
    change P (inject k (val c x)) (e (p,0)) = _
    have hi : (e (p,0)).2.val < k+1 := by simp [e]
    rw [h.tri _ _ _ hs _ hi, h.id hy, ← hs _ hi]
    exact if_pos (by simp [e])
  · intro s hp w hw i
    refine hp (inject k w) ?_ (e i)
    intro u
    change s.σ (if u.2.val = k then w u.1 else 0) =
      if u.2.val = k then w (s.e u.1) else 0
    split
    · exact hw _
    · exact map_zero _
  · intro v b w hw i
    refine h.cost _ _ (inject k w) ?_ (e i)
    intro u
    change v.abv (if u.2.val = k then w u.1 else 0) ≤ _
    split
    · exact hw _
    · rw [map_zero]; exact exp_nonneg _
public def running (l : Emb qbar → ℝ) (m : ℕ) (v : Emb qbar) :=
  m * (l v + 2*v.arch (log 2))
public structure Fit (P : Proj B c D) (m : ℕ) (l : Emb qbar → ℝ) (J : Lift B c D) : Prop where
  image w : ∃ x ∈ B.W ((m : ℤ) - 1), j c D x = J w
  filtered (i : ℕ) (hi : i < m) (x : B) (hx : x ∈ B.W i) :
    head (J (val c x)) = val c x ∧ ∃ y ∈ B.W i, j c D y = J (val c x)
  fixed (s : Symm B c) : s.preserves P → ∀ w, s.fixed w → s.preserved (J w)
  cost v w : cheap v 0 w → cheap v (running l m v) (J w)
theorem fit (m : ℕ) (hm : m ≤ D+1) : ∃ J, Fit P m l J := by
  induction m with
  | zero =>
    refine ⟨0, fun w => ⟨0, Submodule.zero_mem _, by simp⟩, fun i hi => by omega, ?_, ?_⟩
    · exact fun s _ w _ i => map_zero _
    · intro v w _ i; simp; exact (exp_pos _).le
  | succ m ih =>
    obtain ⟨J,hJ⟩ := ih (by omega)
    obtain ⟨H,hH⟩ := partial_lift h (by omega : m ≤ D)
    let F := J + H.comp (LinearMap.id - head.comp J)
    have app (w) : F w = J w + H (w - head (J w)) := rfl
    have step (w) : ∃ x ∈ B.W m, j c D x = J w := by
      obtain ⟨x,hx,e⟩ := hJ.image w
      exact ⟨x, B.W_mono (by omega) hx, e⟩
    have img (w) : ∃ x ∈ B.W m, j c D x = F w := by
      obtain ⟨x,hx,e⟩ := step w
      obtain ⟨y,hy,e'⟩ := hH.image (w - head (J w))
      exact ⟨x+y, (B.W _).add_mem hx hy, by rw [map_add,e,e',app]⟩
    refine ⟨F, by simpa using img, ?_, ?_, ?_⟩
    · intro i hi x hx
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi'|rfl
      · have hs := hJ.filtered _ hi' x hx
        rw [app, hs.1, sub_self, map_zero, add_zero]
        exact hs
      · refine ⟨?_, img _⟩
        obtain ⟨y,hy,e⟩ := step (val c x)
        rw [app, ← e, map_add, head_j, ← map_sub, hH.lead ((B.W _).sub_mem hx hy),
          map_sub, add_sub_cancel]
    · intro s hp w hw i
      have u := hJ.fixed s hp w hw
      rw [app, Pi.add_apply, Pi.add_apply, map_add, u i]
      congr 1
      refine hH.fixed s hp _ ?_ i
      intro p
      rw [Pi.sub_apply, Pi.sub_apply, map_sub, hw p]
      exact congrArg (_ - ·) (u (p,0))
    · intro v w hw i
      have u := hJ.cost v w hw
      have t := v.arch_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
      have := h.nonneg v
      have hw' := hw.mono (by unfold running; positivity : 0 ≤ running l m v)
      have diff : cheap v (v.arch (log 2) + running l m v) (w - head (J w)) :=
        fun p => v.abv_sub_le (hw' p) (u (p,0))
      rw [app, Pi.add_apply, show running l (m+1) v =
        v.arch (log 2) + (l v + (v.arch (log 2) + running l m v)) by
          unfold running; push_cast; ring]
      exact v.abv_add_le (u.mono (by linarith) i) (hH.cost _ _ _ diff i)
end Combining
variable {k : Type} [Field k] {L : Line k} {A T : Cover L}
  {ρ : k →+* qbar} (u : Change ρ A B)
public abbrev Fix (ρ : k →+* qbar) :=
  {σ : qbar →+* qbar // σ.comp ρ = ρ}
section Galois
theorem rational [CharZero k] {x : qbar} (h : ∀ σ : Fix ρ, σ.val x = x) :
    ∃ a, ρ a = x := by
  let := ρ.toAlgebra
  have : Algebra.IsAlgebraic k qbar := .tower_top (K := ℚ) k
  have : Normal k qbar := ⟨fun _ => IsAlgClosed.splits _⟩
  have : IsGalois k qbar := ⟨⟩
  exact (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) x).mpr fun σ =>
    h ⟨σ.toAlgHom.toRingHom, RingHom.ext (fun a => σ.commutes a)⟩
variable (a : k) (σ : Fix ρ)
public def labels : Slot B (ρ a) ≃ A.Fiber ρ (ρ a) := u.fiber (.id _) (ρ a)
public def act (A : Cover L) : Equiv.Perm (A.Fiber ρ (ρ a)) :=
  A.mapFiberOf σ.val σ.property (RingHom.congr_fun σ.property a)
theorem act_apply (p : A.Fiber ρ (ρ a)) (x : A) :
    (act a σ A p).val x = σ.val (p.val x) := mapFiberOf_apply ..
public def action : Symm B (ρ a) where
  σ := σ.val
  e := labels u a |>.trans (act a σ A) |>.trans (labels u a).symm
theorem action_e (p : Slot B (ρ a)) :
    labels u a ((action u a σ).e p) = act a σ A (labels u a p) :=
  Equiv.apply_symm_apply ..
theorem fixed_val (x : A) : (action u a σ).fixed (val (ρ a) (u x)) := by
  intro p
  change σ.val ((labels u a p).val x) = (labels u a _).val x
  rw [action_e, act_apply]
variable [CharZero k] (m : ℕ)
public def basis : Module.Basis (A.frame.WIdx m) qbar (B.W m) :=
  (u.frame A.frame).WBasis m
theorem basis_image (i) : basis u m i = u.WMap m (A.frame.WBasis m i) :=
  u.WBasis_frame ..
public abbrev wj (c : qbar) (m D : ℕ) : B.W m →ₗ[qbar] Jet B c D :=
  B.Wjets m c (D+1)
theorem preserved_basis (i) : (action u a σ).preserved
    (wj (ρ a) m D (basis u m i)) := by
  intro z
  rw [basis_image]
  change σ.val (B.jets _ _ (u _) z) = B.jets _ _ (u _) ((action u a σ).idx D z)
  simp only [jets_apply, coeff_taylor, Change.hasse_map]
  exact fixed_val u a σ _ z.1
theorem moved (x : B.W m) :
    ∃ y : B.W m,
      (∀ z, σ.val (wj (ρ a) m D x z) = wj (ρ a) m D y ((action u a σ).idx D z)) ∧
      ∀ i, σ.val ((basis u m).repr x i) = (basis u m).repr y i := by
  let b := basis u m
  let y := b.equivFun.symm (fun i => σ.val (b.repr x i))
  have yc (i) : σ.val (b.repr x i) = b.repr y i :=
    congrFun (b.equivFun.apply_symm_apply (fun i => σ.val (b.repr x i))).symm i
  refine ⟨y, fun z => ?_, yc⟩
  conv_lhs => rw [← b.sum_repr x]
  conv_rhs => rw [← b.sum_repr y]
  rw [map_sum, Finset.sum_apply, map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    map_mul, yc, show σ.val (wj _ _ _ (b i) z) = _ from preserved_basis u a σ m i z]
theorem wj_inj (hc : M.d.eval c ≠ 0) (hm : m ≤ D) :
    Function.Injective (wj (B := B) c m D) :=
  B.frame.Wjets_injective (B.isSplitting hc) (by omega)
theorem descend (hc : M.d.eval (ρ a) ≠ 0) (hm : m ≤ D)
    (x : B.W m)
    (h : ∀ σ, (action u a σ).preserved (wj (ρ a) m D x)) :
    ∃ x' ∈ A.W m, u x' = x := by
  have fixed (i) (σ : Fix ρ) :
      σ.val ((basis u m).repr x i) = (basis u m).repr x i := by
    obtain ⟨y, hy, yc⟩ := moved (D := D) u a σ m x
    have e : x = y := (wj_inj m hc hm) (by
      funext z
      obtain ⟨z,rfl⟩ := ((action u a σ).idx D).surjective z
      exact (h σ z).symm.trans (hy z))
    rw [yc, ← e]
  choose s hs using (fun i => rational (fixed i))
  let x' := ∑ i, s i • A.frame.WBasis m i
  have e : u.WMap m x' = x := by
    simp only [x', map_sum, LinearMap.map_smulₛₗ, hs, ← basis_image]
    exact (basis u m).sum_repr x
  exact ⟨_, x'.property, congrArg Subtype.val e⟩
end Galois
variable (a : k)
section Extract
variable [CharZero k]
theorem choose_frame {P : Proj B (ρ a) D} {l : Emb qbar → ℝ} {J : Lift B (ρ a) D}
    (hc : M.d.eval (ρ a) ≠ 0) (hD : M.d.natDegree ≤ D)
    (hp : ∀ σ, (action u a σ).preserves P) (hj : Fit P (D+1) l J) :
    ∃ F : A.Frame (Fin A.deg), ∀ i, j (ρ a) D (u (F i)) = J (val (ρ a) (u (F i))) := by
  let S (n : ℕ) := {x : A | x ∈ A.W n ∧ (n ≤ D → val (ρ a) (u x) ≠ 0 →
    j (ρ a) D (u x) = J (val (ρ a) (u x)))}
  have span (n) : Submodule.span k (S n) = A.W n := by
    refine le_antisymm (Submodule.span_le.mpr fun _ hx => hx.1) fun x hx => ?_
    by_cases hn : n ≤ D
    swap
    · exact Submodule.subset_span ⟨hx, fun h => (hn h).elim⟩
    obtain ⟨lead,y,hy,eq⟩ := hj.filtered n (by omega) (u x) (u.W_iff.mpr hx)
    have inv (σ) : (action u a σ).preserved (j (ρ a) D y) := by
      rw [eq]
      exact hj.fixed _ (hp σ) _ (fixed_val u a σ x)
    obtain ⟨z,hz,hzy⟩ := descend u a n hc hn ⟨y,hy⟩ inv
    change u z = y at hzy
    subst y
    rw [← eq, head_j] at lead
    have h1 : z ∈ S n := ⟨hz,fun _ _ => by rw [eq,lead]⟩
    have h2 : x-z ∈ S n := ⟨(A.W _).sub_mem hx hz,fun _ h =>
      (h (by rw [map_sub,map_sub,lead,sub_self])).elim⟩
    rw [← sub_add_cancel x z]
    exact Submodule.add_mem _ (Submodule.subset_span h2) (Submodule.subset_span h1)
  obtain ⟨F,hF⟩ := A.exists_frame_mem S span
  refine ⟨F, fun i => (hF i).2 (((u.frame F).wt_le i).trans hD) ?_⟩
  let b := (B.isSplitting hc).basis (u.frame F).toBasis
  have e : b i = val (ρ a) (u (F i)) := by
    funext p
    change b i p = p.val _
    simp only [b,IsSplitting.basis_apply]
    rw [Change.frame_apply]
  rw [← e]
  exact b.ne_zero i
end Extract
variable [CharZero k]
theorem project (hs : A.SplitBy T) (hT : T.Regular)
    (hc : M.d.eval (ρ a) ≠ 0)
    {N : ℝ} (cost : RCost.jetCost B (ρ a) D (2*D+1) ≤ N)
    (dim : (Module.finrank qbar (B.W D) : ℝ) ≤ N)
    (deg : (T.deg : ℝ) ≤ N) :
    ∃ (P : Proj B (ρ a) D), ∃ l,
      Good P l ∧ (∀ σ, (action u a σ).preserves P) ∧ Emb.Budget l (Echelon.expense N) := by
  obtain ⟨f,hf⟩ := hs
  have ha : L.d.eval₂ ρ (ρ a) ≠ 0 :=
    (u.line.eval₂_d (.id _) _).symm.trans_ne hc
  have : Nonempty (T.Fiber ρ (ρ a)) :=
    Fintype.card_pos_iff.mp (by rw [T.card_fiber ha]; exact Nat.pos_of_ne_zero hT.2)
  let enum (t : T.Fiber ρ (ρ a)) : Fin A.deg ≃ A.Fiber ρ (ρ a) :=
    Equiv.ofBijective _ (hf t)
  let label t := (labels u a).trans (enum t).symm
  let key t (z : Idx B (ρ a) (2*D)) := toLex (z.2.val, label t z.1)
  have hk (t) : Function.Injective (key t) := by
    intro i j e
    obtain ⟨a,b⟩ := Prod.mk.inj (toLex.injective e)
    exact Prod.ext ((label t).injective b) (Fin.ext a)
  obtain ⟨P,img,retr,tri,fixed,l,b,cheap⟩ := Echelon.exists_projection key hk
    (wj (ρ a) D (2*D)) (wj_inj D hc (by omega)) cost dim
    (by rwa [T.card_fiber ha])
  refine ⟨P,l,⟨hc,b.nonneg, fun w => ?_, fun hx => retr ⟨_,hx⟩, ?_, fun v b w => cheap v w b⟩, ?_,b⟩
  · obtain ⟨x,hx⟩ := img w
    exact ⟨x,x.property,hx⟩
  · intro m v w h i hi
    rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
    refine tri {i | i.2.val < m} ?_ _ (fun j hj => sub_eq_zero.mpr (h j hj)) i hi
    intro t j hj i hij
    rcases Prod.Lex.toLex_lt_toLex.mp hij with hij | ⟨hij,_⟩
    · exact lt_trans hij hj
    · exact lt_of_eq_of_lt hij hj
  · intro σ
    refine fixed ((action u a σ).idx _) (act a σ T) ?_ σ.val ?_
    · have h (t p) : label (act a σ T t) ((action u a σ).e p) = label t p := by
        dsimp only [label]
        rw [Equiv.trans_apply, action_e, Equiv.trans_apply]
        obtain ⟨i,he⟩ := (enum t).surjective (labels u a p)
        rw [← he, Equiv.symm_apply_apply, Equiv.symm_apply_eq]
        apply Subtype.ext
        refine Sol.ext fun x => ?_
        rw [act_apply]
        exact (act_apply a σ t (f i x)).symm
      intro t i
      exact congrArg (fun x => toLex (i.2.val,x)) (h t i.1)
    · intro x
      obtain ⟨y,hy,_⟩ := moved (D:=2*D) u a σ D x
      exact ⟨y,hy⟩
theorem economical (hs : A.SplitBy T) (hT : T.Regular)
    (hc : M.d.eval (ρ a) ≠ 0) (hD : M.d.natDegree ≤ D)
    {N : ℝ} (cost : RCost.jetCost B (ρ a) D (2*D+1) ≤ N)
    (dim : (Module.finrank qbar (B.W D) : ℝ) ≤ N)
    (deg : (T.deg : ℝ) ≤ N) :
    ∃ F : A.Frame (Fin A.deg), ∃ l,
      Emb.Budget l ((D+1) * (Echelon.expense N + 2 * log 2)) ∧
      ∀ (v : Emb qbar) (b : Fin A.deg → qbar),
        let x := ∑ i, b i • u (F i)
        (∀ p : B.Fiber (.id _) (ρ a), v.abv (p.val x) ≤ 1) →
        ∀ j, v.abv (B.jets (ρ a) (D+1) x j) ≤ exp (l v) := by
  obtain ⟨P,l,h,p,b⟩ := project u a hs hT hc cost dim deg
  obtain ⟨J,hj⟩ := fit h _ le_rfl
  obtain ⟨F,hF⟩ := choose_frame u a hc hD p hj
  refine ⟨F,running l (D+1),?_,?_⟩
  · rw [← Nat.cast_add_one]
    exact (b.add ((Emb.budget_arch (log_nonneg (by norm_num))).mul
      (by norm_num))).mul (Nat.cast_nonneg _)
  · intro v b x hx
    change cheap _ _ (j (ρ a) D x)
    have e : j (ρ a) D x = J (val (ρ a) x) := by
      simp only [x, map_sum, map_smul, hF]
    rw [e]
    exact hj.cost v _ (fun p => (hx p).trans (exp_zero).ge)
end OAI.NumberTheory.Transcendence.Curves.Cover.Economy
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Taylor.RationalGrowth ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace DiskEstimates
open Polynomial Filter
open scoped Topology
section
variable (K : Type*) [NontriviallyNormedField K] [IsAlgClosed K]
theorem lt_norm_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∃ a : K, x < ‖a‖ ∧ ‖a‖ < y := by
  rcases hx.eq_or_lt with h|hx
  · subst x
    exact NormedField.exists_norm_lt K hxy
  have hy := hx.trans hxy
  obtain ⟨b,hb⟩ := NormedField.exists_one_lt_norm K
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖b‖ ((one_lt_div hx).mpr hxy)
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn; exact (not_lt_of_ge hb.le) hn
  obtain ⟨m,hm,hm'⟩ := exists_mem_Ico_zpow (pow_pos hx n) hb
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (b^(m+1)) (Nat.pos_of_ne_zero hn0)
  refine ⟨a, (pow_lt_pow_iff_left₀ hx.le (norm_nonneg _) hn0).mp ?_,
    (pow_lt_pow_iff_left₀ (norm_nonneg _) hy.le hn0).mp ?_⟩
  · rwa [← norm_pow, ha, norm_zpow]
  · rw [← norm_pow, ha, norm_zpow, zpow_add_one₀ (by linarith)]
    calc
      _ ≤ x ^ n * ‖b‖ := mul_le_mul_of_nonneg_right hm (norm_nonneg _)
      _ < y ^ n := by rwa [← lt_div_iff₀' (pow_pos hx n), ← div_pow]
theorem frequently_norm {r : ℝ} (hr : 0 < r) :
    ∃ᶠ x in 𝓝 r, 0 < x ∧ x < r ∧ ∃ a : K, ‖a‖ = x := by
  refine Frequently.filter_mono ((nhdsLT_basis r).frequently_iff.mpr fun y hy => ?_)
    nhdsWithin_le_nhds
  obtain ⟨a,h,h'⟩ := lt_norm_lt K (le_max_left ..) (max_lt hr hy)
  obtain ⟨h,h''⟩ := max_lt_iff.mp h
  exact ⟨_,⟨h'',h'⟩,h,h',a,rfl⟩
end
theorem fourier_coeff {K : Type*} [Field K] (p : K[X])
    {n : ℕ} (hn : p.natDegree < n) {z : K} (hz : IsPrimitiveRoot z n)
    {i : ℕ} (hi : i < n) (a : K) :
    p.coeff i * a^i * n =
      ∑ j ∈ Finset.range n, p.eval (a * z^j) / (z^i)^j := by
  have hz0 := hz.ne_zero (by omega)
  simp_rw [eval_eq_sum_range' hn, Finset.sum_div, mul_pow, ← mul_assoc, mul_div_assoc]
  rw [Finset.sum_comm]
  have term (j k : ℕ) :
      (z ^ j) ^ k / (z ^ i) ^ j = (z ^ k / z ^ i)^j := by rw [div_pow, pow_right_comm z]
  simp_rw [term, ← Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · simp [div_self (pow_ne_zero i hz0)]
  · intro k hk h
    have hne : z ^ k / z ^ i ≠ 1 :=
      fun hc ↦ h (hz.pow_inj (Finset.mem_range.mp hk) hi
        ((div_eq_one_iff_eq (pow_ne_zero i hz0)).mp hc))
    rw [geom_sum_eq hne, div_pow, pow_right_comm z k, pow_right_comm z i, hz.pow_eq_one]
    simp
  · exact fun h => (h (Finset.mem_range.mpr hi)).elim
public def Averaging (K : Type*) [NormedField K] : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, m < n ∧ 0 < ‖(n : K)‖ ∧
    ∀ (M : ℝ) (f : ℕ → K), (∀ j, ‖f j‖ ≤ M) →
      ‖∑ j ∈ Finset.range n, f j‖ ≤ M * ‖(n : K)‖
theorem complex_averaging : Averaging ℂ := by
  intro m
  refine ⟨m+1, m.lt_succ_self, by rw [Complex.norm_natCast]; positivity, ?_⟩
  intro M f h
  rw [Complex.norm_natCast, mul_comm M]
  simpa using norm_sum_le_of_le (Finset.range (m+1)) (fun j _ => h j)
theorem ultra_averaging (K : Type*) [NormedField K] [IsUltrametricDist K] :
    Averaging K := by
  intro m
  obtain ⟨n,hn,hn'⟩ : ∃ n : ℕ, m < n ∧ 1 ≤ ‖(n : K)‖ := by
    have h := IsUltrametricDist.norm_add_le_max ((m+1+1 : ℕ) : K) (-((m+1 : ℕ) : K))
    rw [norm_neg, ← sub_eq_add_neg] at h
    rw [Nat.cast_succ, add_sub_cancel_left, norm_one, ← Nat.cast_succ, le_max_iff] at h
    rcases h with h|h <;> exact ⟨_, by omega, h⟩
  refine ⟨n,hn,zero_lt_one.trans_le hn', fun M f h => ?_⟩
  have hM := (norm_nonneg _).trans (h 0)
  exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM
    (fun j _ => h j)).trans (le_mul_of_one_le_right hM hn')
theorem norm_coeff_mul_norm_pow_le {K : Type*} [NormedField K] [IsAlgClosed K]
    (hK : Averaging K) (p : K[X]) (a : K) {M : ℝ}
    (h : ∀ t : K, ‖t‖ = ‖a‖ → ‖p.eval t‖ ≤ M) (i : ℕ) :
    ‖p.coeff i‖ * ‖a‖^i ≤ M := by
  obtain ⟨n, hn, hn0, hav⟩ := hK (max i p.natDegree)
  have : NeZero (n : K) := ⟨norm_pos_iff.mp hn0⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  have hz1 : ‖z‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (show n ≠ 0 by omega), ← norm_pow,
        hz.pow_eq_one, norm_one]
  rw [← mul_le_mul_iff_left₀ hn0, ← norm_pow, ← norm_mul, ← norm_mul,
      fourier_coeff p (by omega) hz (by omega)]
  refine hav _ _ fun j => ?_
  rw [norm_div, norm_pow, norm_pow, hz1, one_pow, one_pow, div_one]
  exact h _ (by rw [norm_mul, norm_pow, hz1, one_pow, mul_one])
theorem norm_coeff_mul_pow_le {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K]
    (hK : Averaging K) (p : K[X]) {r M : ℝ} (hr : 0 < r)
    (h : ∀ t : K, ‖t‖ < r → ‖p.eval t‖ ≤ M) (i : ℕ) :
    ‖p.coeff i‖ * r^i ≤ M := by
  refine le_of_tendsto_of_tendsto_of_frequently
    (tendsto_const_nhds.mul (tendsto_id.pow i)) tendsto_const_nhds ?_
  apply (frequently_norm K hr).mono
  rintro _ ⟨-,h',a,rfl⟩
  exact norm_coeff_mul_norm_pow_le hK p a (fun t ht => h t (ht ▸ h')) i
theorem norm_eval_le_of_exclusions {K : Type*} [NontriviallyNormedField K]
    {U : Set K} (hU : IsOpen U) (p : K[X]) {M : ℝ} {S : Set K} (hS : S.Finite)
    (h : ∀ t ∈ U, t ∉ S → ‖p.eval t‖ ≤ M)
    {t : K} (ht : t ∈ U) : ‖p.eval t‖ ≤ M := by
  apply le_of_tendsto (p.continuous.norm.continuousWithinAt (s := {t}ᶜ))
  have : ∀ᶠ s in 𝓝[≠] t, s ∉ S := nhdsNE_le_cofinite _ (show Sᶜ ∈ cofinite by simpa)
  filter_upwards [this, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds ht)] with s hs hs' using h s hs' hs
section
variable {K : Type*} [NormedField K] [CharZero K] {I : Type*} [Fintype I]
theorem ne_one_of_power_sums_tendsto {x : I → K}
    (h : Tendsto (fun n : ℕ => ∑ i, x i ^ n) atTop (𝓝 0)) (i : I) :
    x i ≠ 1 := by
  classical
  have recstep (s : Finset I) : Tendsto
      (fun n : ℕ => ∑ j, x j ^ n * ∏ k ∈ s, (x j - x k)) atTop (𝓝 0) := by
    induction s using Finset.induction_on with
    | empty => simpa using h
    | @insert k s hk ih =>
      have h1 := ih.comp (tendsto_add_atTop_nat 1)
      have h2 := h1.sub (ih.mul_const (x k))
      rw [zero_mul, sub_zero] at h2
      apply h2.congr
      intro n
      rw [Function.comp_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.prod_insert hk, pow_succ]
      ring
  intro hi
  let s := Finset.univ.filter fun j => x j ≠ 1
  let t := Finset.univ.filter fun j => x j = 1
  let c := ∏ k ∈ s, (1 - x k)
  have ht : 0 < t.card := Finset.card_pos.mpr ⟨i, by simp [t,hi]⟩
  have hc : c ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr
      (Ne.symm (Finset.mem_filter.mp hk).2)
  have hc' : t.card • c ≠ 0 := by
    rw [nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast ht.ne') hc
  apply hc'
  refine tendsto_nhds_unique tendsto_const_nhds ((recstep s).congr fun n => ?_)
  rw [← Finset.sum_filter_of_ne (p := fun j => x j = 1)]
  · exact Finset.sum_eq_card_nsmul fun j hj => by
      rw [(Finset.mem_filter.mp hj).2, one_pow, one_mul]
  · intro j hj hne
    by_contra he
    exact right_ne_zero_of_mul hne <| Finset.prod_eq_zero
      (show j ∈ s from Finset.mem_filter.mpr ⟨hj,he⟩) (sub_self _)
theorem le_of_norm_power_sums_affine {x : I → K} {M a b : ℝ} (hM : 0 ≤ M)
    (h : ∀ n : ℕ, ‖∑ i, x i ^ n‖ ≤ (a*n+b)*M^n) (i : I) :
    ‖x i‖ ≤ M := by
  by_contra! hx
  have hxi : 0 < ‖x i‖ := hM.trans_lt hx
  apply ne_one_of_power_sums_tendsto (x := fun j => x j / x i) _ i
  · exact div_self (norm_pos_iff.mp hxi)
  have h0 : 0 ≤ M / ‖x i‖ := by positivity
  have h1 := (div_lt_one hxi).mpr hx
  have ht : Tendsto (fun n : ℕ => (a*n+b)*(M / ‖x i‖)^n) atTop (𝓝 0) := by
    simpa only [add_mul, mul_assoc, pow_one, mul_zero, add_zero] using
      ((tendsto_pow_const_mul_const_pow_of_lt_one 1 h0 h1).const_mul a).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul b)
  refine squeeze_zero_norm (fun n => ?_) ht
  simp_rw [div_pow]
  rw [← Finset.sum_div, norm_div, norm_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h n) (by positivity)
theorem le_of_norm_power_sums {x : I → K} {M b : ℝ} (hM : 0 ≤ M)
    (h : ∀ n : ℕ, ‖∑ i, x i ^ n‖ ≤ b*M^n) (i : I) :
    ‖x i‖ ≤ M :=
  le_of_norm_power_sums_affine (a := 0) (b := b) hM (by simpa) i
end
section
variable {K : Type*} [NormedField K]
theorem norm_eval_le {p : K[X]} {n : ℕ} (hn : p.natDegree ≤ n)
    {r M : ℝ} (hr : 0 < r) (h : ∀ i, ‖p.coeff i‖ * r ^ i ≤ M)
    (t : K) {s : ℝ} (hs : 1 ≤ s) (ht : ‖t‖ ≤ r * s) :
    ‖p.eval t‖ ≤ (n+1 : ℝ) * (M * s^n) := by
  have hM : 0 ≤ M := (by positivity : 0 ≤ ‖p.coeff 0‖ * r ^ 0).trans (h 0)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hn)]
  have hs0 : 0 ≤ s := by linarith
  have hbound (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      ‖p.coeff i * t ^ i‖ ≤ M * s^n := by
    rw [norm_mul,norm_pow]
    calc
      _ ≤ ‖p.coeff i‖ * (r*s)^i := by gcongr
      _ ≤ M * s^n := by
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul (h _) (pow_le_pow_right₀ hs (Nat.le_of_lt_succ
          (Finset.mem_range.mp hi))) (by positivity) hM
  simpa using norm_sum_le_of_le _ hbound
theorem norm_le_of_power_sum_polynomials [CharZero K] {I : Type*} [Fintype I]
    {x : I → K} {t : K} (p : ℕ → K[X])
    {n : ℕ} (hn : ∀ m, (p m).natDegree ≤ n*m)
    (hp : ∀ m, (p m).eval t = ∑ i, x i ^ m)
    {r M C : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (h : ∀ m i, ‖(p m).coeff i‖ * r ^ i ≤ C * M^m)
    {s : ℝ} (hs : 1 ≤ s) (ht : ‖t‖ ≤ r * s) (i : I) :
    ‖x i‖ ≤ M * s^n := by
  have hs0 : 0 ≤ s := by linarith
  refine le_of_norm_power_sums_affine (a := n*C) (b := C)
    (by positivity) (fun m => ?_) i
  rw [← hp m]
  refine (norm_eval_le (hn m) hr (h m) t hs ht).trans (le_of_eq ?_)
  rw [mul_pow M, pow_mul, Nat.cast_mul]
  ring
theorem norm_eval_ge {p : K[X]} (hp : p.Splits)
    {t : K} {r : ℝ} (hr : 0 ≤ r) (ht : ∀ a ∈ p.roots, r ≤ dist t a) :
    ‖p.leadingCoeff‖ * r ^ p.natDegree ≤ ‖p.eval t‖ := by
  rw [hp.eval_eq_prod_roots, norm_mul, hp.natDegree_eq_card_roots]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  generalize p.roots = m at *
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', norm_mul,
        ← dist_eq_norm]
    exact mul_le_mul (ht _ (Multiset.mem_cons_self ..))
      (ih (fun _ ha => ht _ (Multiset.mem_cons_of_mem ha))) (by positivity) dist_nonneg
theorem norm_eval_eq [IsUltrametricDist K] {p : K[X]} (hp : p.Splits)
    {c : K} {r : ℝ} (h : ∀ t, ‖t - c‖ < r → p.eval t ≠ 0)
    {t : K} (ht : ‖t - c‖ < r) :
    ‖p.eval t‖ = ‖p.eval c‖ := by
  have hr (a) (ha : a ∈ p.roots) : r ≤ ‖c - a‖ := by
    rw [norm_sub_rev]
    exact le_of_not_gt fun hc => h a hc (mem_roots'.mp ha).2
  rw [hp.eval_eq_prod_roots, hp.eval_eq_prod_roots, norm_mul, norm_mul]
  congr 1
  generalize p.roots = m at *
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    have ha := ht.trans_le (hr a (Multiset.mem_cons_self ..))
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
        norm_mul, norm_mul, ih (fun _ hb => hr _ (Multiset.mem_cons_of_mem hb)),
        IsUltrametricDist.norm_sub_eq_max_of_norm_sub_ne_norm_sub t c a ha.ne,
        max_eq_right ha.le]
end
end DiskEstimates
namespace Line
open DiskEstimates Polynomial
variable {k : Type} [Field k] (L : Line k) (ι : k →+* ℂ)
theorem inv_norm_eval_d_le {R : ℝ} (hR : 0 < R) (t : ℂ)
    (h : ∀ a ∈ L.poles ι, 1/R ≤ dist t a) :
    ‖L.d.eval₂ ι t‖⁻¹ ≤ ‖ι L.d.leadingCoeff‖⁻¹ * R^L.d.natDegree := by
  have hb := norm_eval_ge (IsAlgClosed.splits (L.d.map ι))
    (show 0 ≤ 1/R by positivity) (fun a ha => h a (Multiset.mem_toFinset.mpr ha))
  rw [eval_map, leadingCoeff_map, natDegree_map] at hb
  have hl : 0 < ‖ι L.d.leadingCoeff‖ :=
    norm_pos_iff.mpr (ι.injective.ne (leadingCoeff_ne_zero.mpr L.ne) |>.trans_eq (map_zero _))
  simpa [one_div, mul_comm] using one_div_le_one_div_of_le (by positivity) hb
theorem exists_growth_bound (x : L.R) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ (R : ℝ), 1 ≤ R → ∀ p : Sol ι L.R,
      ‖p L.t‖ ≤ R → (∀ a ∈ L.poles ι, 1/R ≤ dist (p L.t) a) → ‖p x‖ ≤ C * R^n := by
  obtain ⟨m,f,hf⟩ := IsLocalization.Away.surj L.d x
  let g := f.map ι
  obtain ⟨M,hM⟩ := (g.finite_range_coeff.image norm).bddAbove
  have hc (i) : ‖g.coeff i‖ ≤ M := hM ⟨_,⟨i,rfl⟩,rfl⟩
  have hM0 := (norm_nonneg _).trans (hc 0)
  refine ⟨(g.natDegree+1 : ℝ)*M * (‖ι L.d.leadingCoeff‖⁻¹)^m,
    g.natDegree + L.d.natDegree * m, by positivity, fun R hR p hp h => ?_⟩
  have hx := congrArg p hf
  rw [_root_.map_mul, _root_.map_pow, L.sol_poly, L.sol_poly, ← eval_map (p := f)] at hx
  have hd := (L.eval_isUnit p).ne_zero
  calc
    ‖p x‖ = ‖g.eval (p L.t)‖ * (‖L.d.eval₂ ι (p L.t)‖⁻¹) ^ m := by
      rw [show g = f.map ι from rfl, ← hx, norm_mul, norm_pow, inv_pow,
          mul_inv_cancel_right₀ (pow_ne_zero m (norm_ne_zero_iff.mpr hd))]
    _ ≤ ((g.natDegree+1 : ℝ)*(M*R^g.natDegree)) *
        (‖ι L.d.leadingCoeff‖⁻¹ * R ^ L.d.natDegree) ^ m := by
      have hr0 : 0 < R := by linarith
      exact mul_le_mul
        (norm_eval_le le_rfl zero_lt_one (by simpa) (p L.t) hR (by simpa))
        (pow_le_pow_left₀ (by positivity) (L.inv_norm_eval_d_le ι hr0 _ h) _)
        (by positivity) (by positivity)
    _ = _ := by rw [pow_add, pow_mul, mul_pow]; ring
end Line
open Polynomial
theorem DiskEstimates.norm_le_of_monic_root {K : Type*} [NormedField K]
    {p : K[X]} (hp : p.Monic) {z : K} (hz : p.IsRoot z)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ i < p.natDegree, ‖p.coeff i‖ ≤ M) :
    ‖z‖ ≤ M + 1 := by
  let m : NNReal := ⟨M,hM⟩
  exact NNReal.coe_le_coe.mpr ((hz.norm_lt_cauchyBound hp.ne_zero).le.trans
    (show p.cauchyBound ≤ m + 1 by
      rw [cauchyBound, hp.leadingCoeff, nnnorm_one, div_one]
      exact add_le_add (Finset.sup_le fun _ hi => h _ (Finset.mem_range.mp hi)) le_rfl))
namespace Cover
variable {k : Type} [Field k] {L : Line k} (A : Cover L) (ι : k →+* ℂ)
theorem exists_growth_bound (x : A) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ (R : ℝ), 1 ≤ R → ∀ p : A.Pt ι,
      ‖A.z p‖ ≤ R → (∀ a ∈ L.poles ι, 1/R ≤ dist (A.z p) a) → ‖p x‖ ≤ C * R^n := by
  obtain ⟨f,hf,hx⟩ := Algebra.IsIntegral.isIntegral (R := L.R) x
  choose c n hc h using L.exists_growth_bound ι
  obtain ⟨C,hC⟩ := (f.finite_range_coeff.image c).bddAbove
  obtain ⟨N,hN⟩ := (f.finite_range_coeff.image n).bddAbove
  have hC0 : 0 ≤ C := (hc _).trans (hC ⟨_,⟨0,rfl⟩,rfl⟩)
  refine ⟨C+1,N, by positivity, fun R hR p hp hd => ?_⟩
  let g := p.toRingHom.comp (algebraMap L.R A)
  have hz : (f.map g).IsRoot (p.toRingHom x) := by
    rw [IsRoot, eval_map, ← hom_eval₂, hx, map_zero]
  rw [add_mul,one_mul]
  have hr0 : 0 ≤ R := by linarith
  refine (DiskEstimates.norm_le_of_monic_root (M := C*R^N) (hf.map g)
    hz (by positivity) ?_).trans (add_le_add le_rfl (one_le_pow₀ hR))
  intro i _
  rw [coeff_map]
  exact (h _ R hR (A.res p) hp hd).trans (mul_le_mul (hC ⟨_,⟨i,rfl⟩,rfl⟩)
    (pow_le_pow_right₀ hR (hN ⟨_,⟨i,rfl⟩,rfl⟩)) (by positivity) hC0)
open Filter
theorem exists_growth (x : A) :
    ∃ n : ℕ, ∀ᶠ (R : ℝ) in atTop, ∀ p : A.Pt ι,
      ‖A.z p‖ ≤ R → (∀ a ∈ L.poles ι, 1/R ≤ dist (A.z p) a) → ‖p x‖ ≤ R^n := by
  obtain ⟨C,n,hC,h⟩ := A.exists_growth_bound ι x
  refine ⟨n+1, ?_⟩
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop 1] with R hr hR p hp hd
  rw [pow_succ']
  exact (h R hR p hp hd).trans (mul_le_mul_of_nonneg_right hr (pow_nonneg (hC.trans hr) n))
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Taylor.Growth ===
section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open DiskEstimates
open Polynomial hiding taylor
variable {k : Type} [Field k] [CharZero k] {L : Line k} {A : Cover L}
namespace Growth
variable {x : A}
theorem degree {n : ℕ} (hx : x ∈ A.W n) (m : ℕ) :
    (A.tracePoly (x^m)).natDegree ≤ n*m := by
  by_cases h : A.tracePoly (x^m) = 0
  · simp [h]
  have hp (i : ℕ) : x^i ∈ A.W (n*i) := by
    induction i with
    | zero => simpa using A.one_mem_W
    | succ i ih => simpa [pow_succ, mul_add] using mul_mem_W ih hx
  obtain ⟨F⟩ := A.exists_frame
  exact_mod_cast F.tracePoly_degree (hp m) h
variable {Ω : Type} [NontriviallyNormedField Ω] [IsAlgClosed Ω]
  {ι : k →+* Ω} {c : Ω} {r : ℝ}
theorem eval (hx : x ∈ A.reg) (m : ℕ) {z : Ω} (hz : L.d.eval₂ ι z ≠ 0) :
    (A.tracePoly (x^m)).eval₂ ι z = ∑ p : A.Fiber ι z, (p.val x)^m := by
  obtain ⟨F⟩ := A.exists_frame
  simpa using (A.isSplitting hz).eval₂_tracePoly F (A.reg.pow_mem hx m)
theorem growth_of_coeff {n : ℕ} (hx : x ∈ A.W n) (hr : 0 < r)
    {M C : ℝ} (hM : 0 ≤ M)
    (h : ∀ m i, ‖(Polynomial.taylor c ((A.tracePoly (x^m)).map ι)).coeff i‖ * r^i ≤ C * M^m)
    {s : ℝ} (hs : 1 ≤ s)
    (p : A.Pt ι) (hp : ‖A.z p - c‖ ≤ r * s) :
    ‖p x‖ ≤ M * s^n := by
  have : CharZero Ω := charZero_of_injective_ringHom ι.injective
  refine norm_le_of_power_sum_polynomials
    (x := fun q : A.Fiber ι (A.z p) => q.val x) _ ?_ ?_ hr hM h hs hp ⟨p,rfl⟩
  · intro m
    rw [natDegree_taylor, natDegree_map]
    exact degree hx m
  · intro m
    rw [taylor_eval, sub_add_cancel, eval_map, eval hx.1 m (A.eval_isUnit p).ne_zero]
public def SumLoss (A : Cover L) (ι : k →+* Ω) (C : ℝ) : Prop :=
  ∀ {z : Ω}, L.d.eval₂ ι z ≠ 0 → ∀ {M : ℝ}, 0 ≤ M →
    ∀ f : A.Fiber ι z → Ω, (∀ p, ‖f p‖ ≤ M) → ‖∑ p, f p‖ ≤ C*M
variable {C : ℝ} (av : Averaging Ω) (hs : SumLoss A ι C)
include av hs
theorem coeff_est (hx : x ∈ A.reg) (hr : 0 < r) {M : ℝ} (hM : 0 ≤ M)
    (h : A.spectralAt ι c r x ≤ M) (m i : ℕ) :
    ‖(Polynomial.taylor c ((A.tracePoly (x^m)).map ι)).coeff i‖ * r^i ≤ C * M^m := by
  refine norm_coeff_mul_pow_le av _ hr (fun t ht => ?_) i
  rw [taylor_eval]
  have hS := finite_setOfPred_isRoot (Polynomial.map_ne_zero (f := ι) L.ne)
  have ht' : t + c ∈ Metric.ball c r := by simpa [dist_eq_norm] using ht
  refine norm_eval_le_of_exclusions Metric.isOpen_ball _ hS ?_ ht'
  intro z hz hd
  have hd : L.d.eval₂ ι z ≠ 0 := by
    rw [← eval_map]
    exact hd
  rw [eval_map, eval hx m hd]
  refine hs hd (pow_nonneg hM m) _ fun p => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((le_spectralAt hx p.val (by rw [p.property, ← dist_eq_norm]; exact le_of_lt hz)).trans h) m
theorem bounds : A.SpectralBounds ι C where
  growthAt hx _ _ hr p :=
    growth_of_coeff hx hr (spectralAt_nonneg ..)
      (coeff_est av hs hx.1 hr (spectralAt_nonneg ..) le_rfl)
      (le_max_left ..) p ((div_le_iff₀' hr).mp (le_max_right ..))
  testAt hx _ _ hr _ hM := by
    refine ⟨coeff_est av hs hx hr hM, fun h => spectralAt_le hM ?_⟩
    obtain ⟨n,hn⟩ := reg_iff_exists_W.mp hx
    intro p hp
    simpa using growth_of_coeff hn hr hM h (s := 1) le_rfl p (by simpa)
  posAt {x} hx hne c _ hr := by
    contrapose! hne
    apply A.pt_ext ι
    intro p
    obtain ⟨n,hn⟩ := reg_iff_exists_W.mp hx
    have h := growth_of_coeff hn hr le_rfl (coeff_est av hs hx hr le_rfl hne)
      (le_max_left ..) p ((div_le_iff₀' hr).mp (le_max_right ..))
    simpa using h
end Growth
theorem spectralBounds_complex (A : Cover L) (ι : k →+* ℂ) :
    A.SpectralBounds ι A.deg := by
  refine Growth.bounds complex_averaging ?_
  intro z hz M _ f h
  simpa [A.card_fiber hz] using norm_sum_le_of_le Finset.univ (fun p _ => h p)
variable {Ω : Type} [NontriviallyNormedField Ω]
theorem spectralBounds_ultra [IsAlgClosed Ω] [IsUltrametricDist Ω]
    (A : Cover L) (ι : k →+* Ω) :
    A.SpectralBounds ι 1 := by
  refine Growth.bounds (ultra_averaging _) ?_
  intro z _ M hm f h
  rw [one_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hm (fun p _ => h p)
section Leading
open LaurentSeries
variable {K : Type} [Field K] {ρ : k →+* K} {σ : K →+* Ω}
omit [CharZero k] in
theorem growth_subst (z : Option K) (e : ℕ+) (f : k[X]) {b : ℝ}
    (h : ∀ i, ‖(Polynomial.taylor (σ (z.getD 0)) (f.map (σ.comp ρ))).coeff i‖ ≤ b)
    (j : ℤ) :
    ‖σ ((L.subst ρ z e (algebraMap k[X] L.R f)).coeff j)‖ ≤ b := by
  have hb := (norm_nonneg _).trans (h 0)
  cases z with
  | none =>
    by_cases hj : ∃ n : ℕ, j = -(n : ℤ) * e
    · obtain ⟨n,rfl⟩ := hj
      rw [L.coeff_subst_none]
      simpa using h n
    · rw [L.coeff_subst_none_ne _ _ _ (not_exists.mp hj)]
      simpa
  | some z =>
    by_cases hj : ∃ n : ℕ, j = (n : ℤ) * e
    · obtain ⟨n,rfl⟩ := hj
      rw [L.coeff_subst_some, ← coeff_map, map_taylor, Polynomial.map_map]
      exact h n
    · rw [L.coeff_subst_some_ne _ _ _ _ (not_exists.mp hj)]
      simpa
theorem coeff_pow0 {x : K⸨X⸩} {j : ℤ} (h : HasOrder x j) (m : ℕ) :
    (x^m).coeff (m*j) = x.coeff j ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      (h.pow m).coeff_mul_add h, ih, pow_succ]
theorem Unwinds.initial_bound {z : Option K} {e : ℕ+} (h : A.Unwinds ρ z e)
    {loss : ℝ} (hs : A.SpectralBounds (σ.comp ρ) loss)
    {x : A} (hx : x ∈ A.reg) {j : ℤ}
    (hj : ∀ p : A.Branch ρ z e, HasOrder (p.val x) j)
    (p : A.Branch ρ z e) :
    ‖σ ((p.val x).coeff j)‖ ≤ A.spectralAt (σ.comp ρ) (σ (z.getD 0)) 1 x := by
  have : CharZero Ω := charZero_of_injective_ringHom (σ.comp ρ).injective
  refine le_of_norm_power_sums
    (x := fun q : A.Branch ρ z e => σ ((q.val x).coeff j)) (b := loss)
    (spectralAt_nonneg ..) ?_ p
  intro m
  obtain ⟨F⟩ := A.exists_frame
  have hb := (hs.testAt hx (c := σ (z.getD 0)) zero_lt_one (spectralAt_nonneg ..)).mp le_rfl m
  simp only [one_pow, mul_one] at hb
  have hb := growth_subst (L := L) z e _ hb (m*j)
  rw [F.algebraMap_tracePoly (A.reg.pow_mem hx m), Line.subst,
      h.isSplitting.trace, HahnSeries.coeff_sum, map_sum] at hb
  simpa only [_root_.map_pow, coeff_pow0 (hj _)] using hb
end Leading
section
variable {E : Type} [NormedField E]
public structure ReadsDisk (ι : k →+* Ω) (c : Ω) (r : ℝ)
    (τ : k →+* E) (z : E) : Prop where
  pos : 0 < r
  eval (f : k[X]) {M : ℝ} :
    ‖f.eval₂ τ z‖ ≤ M ↔
      ∀ i, ‖(Polynomial.taylor c (f.map ι)).coeff i‖ * r^i ≤ M
namespace ReadsDisk
variable {ι : k →+* Ω} {c : Ω} {r : ℝ} {τ : k →+* E} {z : E}
omit [CharZero k] in
theorem standard [IsUltrametricDist Ω] {z : Ω} (hz : IsGauss ι z) :
    ReadsDisk ι 0 1 ι z where
  pos := zero_lt_one
  eval f := by simp [hz.norm_eval_le_iff]
omit [CharZero k] in
theorem scaled [IsUltrametricDist E] {σ : Ω →+* E}
    (hσ : ∀ a, ‖σ a‖ = ‖a‖) (hz : IsGauss σ z)
    (c : Ω) {s : Ω} (hs : 0 < ‖s‖) :
    ReadsDisk ι c ‖s‖ (σ.comp ι) (σ c + σ s * z) where
  pos := hs
  eval f := by
    have he : ((Polynomial.taylor c (f.map ι)).comp (C s * X)).eval₂ σ z =
        f.eval₂ (σ.comp ι) (σ c + σ s * z) := by
      rw [taylor_apply, eval₂_comp, eval₂_comp, eval₂_map]
      simp [add_comm]
    intro M
    rw [← he, hz.norm_eval_le_iff]
    simp only [comp_C_mul_X_coeff, hσ, norm_mul, norm_pow]
omit [CharZero k] in
theorem ne (h : ReadsDisk ι c r τ z) {f : k[X]} (hf : f ≠ 0) :
    f.eval₂ τ z ≠ 0 := by
  intro he
  have hc := (h.eval f).mp (show ‖_‖ ≤ 0 by simp [he])
  have : Polynomial.taylor c (f.map ι) = 0 := by
    ext i
    specialize hc i
    rw [← zero_mul (r^i), mul_le_mul_iff_left₀ (pow_pos h.pos i)] at hc
    simpa using hc
  exact hf (by simpa [taylor_eq_zero] using this)
variable [IsAlgClosed Ω] [IsUltrametricDist Ω]
theorem spectral_split [IsUltrametricDist E] (h : ReadsDisk ι c r τ z)
    {I : Type} [Fintype I] {p : I → A.Fiber τ z} (hp : A.IsSplitting p)
    {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectralAt ι c r x ≤ M ↔ ∀ i, ‖(p i).val x‖ ≤ M := by
  obtain ⟨F⟩ := A.exists_frame
  rw [(A.spectralBounds_ultra ι).testAt hx h.pos hM]
  simp_rw [← h.eval, hp.eval₂_tracePoly F (A.reg.pow_mem hx _), _root_.map_pow]
  have : CharZero E := charZero_of_injective_ringHom τ.injective
  constructor
  · exact fun ht => le_of_norm_power_sums hM ht
  · intro hm m
    rw [one_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hM m) ?_
    intro i _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hm i) m
theorem spectral [IsAlgClosed E] [IsUltrametricDist E] (h : ReadsDisk ι c r τ z)
    {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectralAt ι c r x ≤ M ↔ ∀ p : A.Fiber τ z, ‖p.val x‖ ≤ M :=
  h.spectral_split (A.isSplitting (h.ne L.ne)) hx hM
omit [CharZero k] in
theorem norm_const (h : ReadsDisk ι c r τ z)
    (f : k[X]) {R : ℝ} (hr : r < R)
    (hd : ∀ w, ‖w - c‖ < R → f.eval₂ ι w ≠ 0)
    {w : Ω} (hw : ‖w - c‖ ≤ r) :
    ‖f.eval₂ ι w‖ = ‖f.eval₂ τ z‖ := by
  simp_rw [← eval_map] at hd
  have hs := IsAlgClosed.splits (f.map ι)
  rw [← eval_map, norm_eval_eq hs hd (hw.trans_lt hr)]
  apply le_antisymm
  · simpa [taylor_coeff_zero] using (h.eval f).mp le_rfl 0
  · refine (h.eval f).mpr (norm_coeff_mul_pow_le (ultra_averaging _) _ h.pos ?_)
    intro t ht
    rw [taylor_eval, norm_eval_eq hs hd (by simpa using ht.trans hr)]
end ReadsDisk
omit [CharZero k] in
theorem norm_pow_poly_smul {τ : k →+* E} (p : A.Pt τ)
    (f : k[X]) (n : ℕ) (x : A) :
    ‖p (f^n • x)‖ = ‖f.eval₂ τ (A.z p)‖^n * ‖p x‖ := by
  rw [Algebra.smul_def, _root_.map_mul, _root_.map_pow, _root_.map_pow, norm_mul, norm_pow,
    IsScalarTower.algebraMap_apply k[X] L.R A]
  congr 3
  exact L.sol_poly (A.res p) f
variable [IsAlgClosed Ω] [IsUltrametricDist Ω]
theorem ReadsDisk.bound_iff [IsAlgClosed E] [IsUltrametricDist E]
    {ι : k →+* Ω} {c : Ω} {r : ℝ} {τ : k →+* E} {z : E}
    (h : ReadsDisk ι c r τ z)
    {R : ℝ} (hr : r < R)
    (hd : ∀ w, ‖w - c‖ < R → L.d.eval₂ ι w ≠ 0)
    (x : A) {M : ℝ} (hM : 0 ≤ M) :
    (∀ p : A.Pt ι, ‖A.z p - c‖ ≤ r → ‖p x‖ ≤ M) ↔
      ∀ p : A.Fiber τ z, ‖p.val x‖ ≤ M := by
  obtain ⟨n,hn⟩ := exists_d_pow_smul_reg x
  have hn0 : 0 < ‖L.d.eval₂ τ z‖^n :=
    pow_pos (norm_pos_iff.mpr (h.ne L.ne)) n
  trans A.spectralAt ι c r (L.d^n • x) ≤ ‖L.d.eval₂ τ z‖^n * M
  · constructor
    · intro hm
      refine spectralAt_le (mul_nonneg hn0.le hM) (fun p hp => ?_)
      rw [norm_pow_poly_smul, h.norm_const L.d hr hd hp, mul_le_mul_iff_right₀ hn0]
      exact hm p hp
    · intro hm p hp
      have hb := (le_spectralAt hn p hp).trans hm
      rwa [norm_pow_poly_smul, h.norm_const L.d hr hd hp, mul_le_mul_iff_right₀ hn0] at hb
  · rw [h.spectral hn (mul_nonneg hn0.le hM)]
    refine forall_congr' fun p => ?_
    rw [norm_pow_poly_smul, p.property, mul_le_mul_iff_right₀ hn0]
theorem gauss_iff {ι : k →+* Ω} {z : Ω} (hz : IsGauss ι z)
    {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectral ι x ≤ M ↔ ∀ p : A.Fiber ι z, ‖p.val x‖ ≤ M :=
  (ReadsDisk.standard hz).spectral hx hM
end
end OAI.NumberTheory.Transcendence.Curves.Cover
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Taylor.TransferProof ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover.TransferProof
open Arith Real PowerSeries
open scoped Classical
variable {k : Type} [Field k] {L : Line k} {A : Cover L}
public abbrev Frames (A : Cover L) := A.Frame (Fin A.deg)
public def mk (F : Frames A) : A.Transfer where
  u b i := if b then A.traceDual F.toBasis i else F i
  dual ι _ hx b i j := by
    cases b
    · exact (A.isSplitting hx).coord F.toBasis i j
    · simpa [mul_comm, eq_comm] using (A.isSplitting hx).coord F.toBasis j i
variable {ρ : k →+* qbar} {c : qbar}
public abbrev degree (M : Line qbar) := M.d.natDegree + 1
public def factor (M : Line qbar) (c : qbar) : PowerSeries qbar := Polynomial.taylor c M.d
public def core (T : A.Transfer) (b : Bool) (p q : A.Fiber ρ c) : PowerSeries qbar :=
  factor (L.map ρ) c ^ b.toNat * T.series b p.val q.val
public def seed (T : A.Transfer) (ρ : k →+* qbar) (c : qbar) :
    Bool × A.Fiber ρ c × A.Fiber ρ c × Fin (degree (L.map ρ)+1) → qbar :=
  fun (b,p,q,i) => coeff i (core T b p q)
theorem inverse (F : Frames A) (hc : L.d.eval₂ ρ c ≠ 0) (p r : A.Fiber ρ c) :
    (∑ q, core (mk F) false p q * core (mk F) true r q) =
      if p = r then factor (L.map ρ) c else 0 := by
  simp only [core, Bool.toNat_false, pow_zero, one_mul, Bool.toNat_true, pow_one,
    show ∀ x y, x * (factor (L.map ρ) c * y) = _ from fun x y => mul_left_comm .., ← Finset.mul_sum]
  let X (b) := Matrix.of fun (s : A.Fiber ρ c) i => A.taylor s.val ((mk F).u b i)
  let E (b) := (mk F).evalMat b ρ c
  let Y b := (E b).map C
  have e : (E true).transpose * E false = 1 := (mk F).transpose_mul_evalMat true hc
  have y : (Y true).transpose * Y false = 1 := by
    change (E true).transpose.map C * (E false).map C = 1
    rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  have x : X false * (X true).transpose = 1 :=
    (A.isSplitting hc).taylor.matrix_mul F.toBasis
  change _ * ((X false * (Y true).transpose) *
    (X true * (Y false).transpose).transpose) p r = _
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (Y false), y, Matrix.one_mul, x, Matrix.one_apply]
  simp
theorem recurrence (F : Frames A) (hc : L.d.eval₂ ρ c ≠ 0)
    (v : Emb qbar) {a : ℝ} (ha : 0 ≤ a) (D : ℕ)
    (hf : ∀ i, i ≤ D → v.abv (coeff i (factor (L.map ρ) c)) ≤ exp a)
    (h : ∀ p q : A.Fiber ρ c, ∀ i, i ≤ D →
      v.abv (coeff i (core (mk F) false p q)) ≤ exp a)
    (b : Bool) (r p : A.Fiber ρ c) (i : ℕ) (hi : i ≤ D) :
    v.abv (coeff i (core (mk F) b r p)) ≤
      Real.exp ((D+1) * (v.arch (log 2 + ((D+1) + A.deg)) + a)) := by
  let s := v.arch (log 2 + ((D+1) + A.deg)) + a
  have has : a ≤ s :=
    le_add_of_nonneg_left (v.arch_nonneg (add_nonneg (log_nonneg (by norm_num)) (by positivity)))
  have hs := ha.trans has
  refine le_trans ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (add_le_add_left (Nat.cast_le.mpr hi) 1) hs))
  cases b
  · exact (h r p i hi).trans (exp_le_exp.mpr
      (has.trans (le_mul_of_one_le_left hs (by simp))))
  induction i using Nat.strong_induction_on generalizing p with
  | h i ih =>
    have e := congrArg (coeff i) (inverse F hc p r)
    simp_rw [map_sum, coeff_mul] at e
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (a := (0,i)) (by simp)] at e
    have lead (q : A.Fiber ρ c) :
        coeff 0 (core (mk F) false p q) = if p=q then 1 else 0 := by
      simp [core, Transfer.K_same]
    simp only [lead, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at e
    rw [eq_sub_of_add_eq e, show (i+1:ℝ)*s =
      v.arch (log 2) + (v.arch (D+1) + (v.arch A.deg + (a + i * s))) by
        rw [add_mul, one_mul]; dsimp only [s]; rw [Emb.arch_add, Emb.arch_add]; ring]
    refine v.abv_sub_le ?_ (v.abv_sum_le_of_card ?_ ?_)
    · split
      · refine (hf i hi).trans (exp_le_exp.mpr ?_)
        linarith only [v.arch_nonneg (show 0 ≤ (D:ℝ)+1 by positivity),
          v.arch_nonneg (Nat.cast_nonneg A.deg),
          mul_nonneg (Nat.cast_nonneg i) hs]
      · rw [map_zero, map_zero]; positivity
    · simp; linarith only [show (i:ℝ) ≤ D by exact_mod_cast hi, add_one_le_exp ((D:ℝ)+1)]
    · rintro ⟨j,k⟩ hjk
      obtain ⟨ne,sum⟩ := Finset.mem_erase.mp hjk
      simp at sum ne
      have hk : k < i := by omega
      refine v.abv_sum_le_of_card (by rw [Finset.card_univ, A.card_fiber hc]
                                      linarith [add_one_le_exp A.deg]) fun q _ =>
        v.abv_mul_le (h _ _ _ (by omega)) ((ih k hk q (by omega)).trans
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hs)))
public def col (T : A.Transfer) (b : Bool) (q : A.Pt ρ) : A.map ρ :=
  ∑ i, q (T.u (!b) i) • A.change ρ (T.u b i)
public def cleared (T : A.Transfer) (b : Bool) (q : A.Pt ρ) : A.map ρ :=
  (L.map ρ).d ^ b.toNat • col T b q
theorem series_eq (T : A.Transfer) (b : Bool) (q : A.Pt ρ)
    (p : (A.map ρ).Pt (.id qbar)) :
    (A.map ρ).taylor p (col T b q) =
      T.series b ((A.change ρ).pt (.id _) p) q := by
  simp [col, Transfer.series, taylor_smul, smul_eq_C_mul, mul_comm]
theorem core_eq (T : A.Transfer) (b : Bool) (q : A.Fiber ρ c)
    (p : (A.map ρ).Fiber (.id qbar) c) :
    (A.map ρ).taylor p.val (cleared T b q.val) =
      core T b ((A.change ρ).fiber (.id _) c p) q := by
  rw [cleared, Algebra.smul_def, map_pow, map_mul, map_pow,
    fiber_taylor_poly, series_eq]; rfl
theorem membership [CharZero k] (F : Frames A) (b : Bool) (q : A.Pt ρ) :
    cleared (mk F) b q ∈ (A.map ρ).W (degree (L.map ρ)) := by
  let u := A.change ρ
  rw [cleared, col, Finset.smul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [smul_comm]
  refine Submodule.smul_mem _ _ ?_
  cases b
  · simp only [Bool.toNat_false, pow_zero, one_smul]
    change u (F i) ∈ _
    rw [← u.frame_apply]
    refine (A.map ρ).W_mono ?_ ((u.frame F).mem_W i)
    have := (u.frame F).wt_le i
    unfold degree; omega
  · have h := (u.frame F).d_traceDual_W i
    rw [u.frame_toBasis, u.traceDual, u.basis_apply] at h
    rw [Bool.toNat_true, pow_one]
    exact (A.map ρ).W_mono (by unfold degree; omega) h
public def fk (M : Line qbar) (c : qbar) (i : Fin (degree M+1)) :=
  coeff i.val (factor M c)
public def primary (M : Line qbar) (c : qbar) (N : ℝ) : ℝ :=
  let d : ℝ := degree M + 1
  d * (log 2 + (d + N) +
    (d * (Echelon.expense N + 2 * log 2) + affineHeight (fk M c)))
theorem cheap_seed [CharZero k] {T : Cover L} (hs : A.SplitBy T) (hT : T.Regular)
    (a : k) (ha : L.d.eval₂ ρ (ρ a) ≠ 0)
    {N : ℝ}
    (cost : RCost.jetCost (A.map ρ) (ρ a) (degree (L.map ρ)) (2*degree (L.map ρ)+1) ≤ N)
    (dim : (Module.finrank qbar ((A.map ρ).W (degree (L.map ρ))) : ℝ) ≤ N)
    (da : (A.deg : ℝ) ≤ N) (dt : (T.deg : ℝ) ≤ N) :
    ∃ F : Frames A, affineHeight (seed (mk F) ρ (ρ a)) ≤ primary (L.map ρ) (ρ a) N := by
  let M := L.map ρ
  let c := ρ a
  let d := degree M
  have hc : M.d.eval c ≠ 0 := (Polynomial.eval_map _ _).trans_ne ha
  obtain ⟨F,l,bl,hl⟩ := Economy.economical (A.change ρ) a hs hT hc (Nat.le_succ _) cost dim dt
  have fin := Set.finite_range (fk M c)
  have arch := Emb.budget_arch (K := qbar)
    (show 0 ≤ log 2 + (((d : ℝ)+1) + A.deg) from
      add_nonneg (log_nonneg (by norm_num)) (by positivity))
  refine ⟨F, ((arch.add (bl.add (Emb.budget_logsAff fin))).mul
    (by positivity : 0 ≤ (d : ℝ)+1)).mono ?_ |>.aff ?_⟩
  · dsimp [primary]; gcongr
  rintro v ⟨b,r,p,i⟩
  have nl := bl.nonneg v
  have na := v.logsAff_nonneg fin
  refine recurrence F ha v (add_nonneg nl na) d ?_ ?_ b r p _ (Nat.le_of_lt_succ i.isLt)
  · exact fun n hn => (v.abv_le_exp_logsAff fin ⟨n, Nat.lt_succ_of_le hn⟩).trans
      (exp_le_exp.mpr (le_add_of_nonneg_left nl))
  · intro p q n hn
    obtain ⟨p,rfl⟩ := ((A.change ρ).fiber (.id _) c).surjective p
    rw [← core_eq, cleared, Bool.toNat_false, pow_zero, one_smul]
    refine le_trans ?_ (exp_le_exp.mpr (le_add_of_nonneg_right na))
    refine hl v _ ?_ (p, ⟨n,Nat.lt_succ_of_le hn⟩)
    intro s
    change v.abv (s.val (col (mk F) false q.val)) ≤ 1
    rw [← (A.map ρ).constantCoeff_taylor, series_eq, Transfer.constantCoeff_series]
    change v.abv ((mk F).K false ((A.change ρ).fiber (.id _) c s).val q.val) ≤ _
    rw [Transfer.K_same]
    split <;> simp
variable [NumberField k]
public def bill (F : Frames A) (ρ : k →+* qbar) (a : k) :=
  affineHeight (seed (mk F) ρ (ρ a))
theorem orbit (F : Frames A) (a : k) (v : Emb qbar) (i) :
    v.abv (seed (mk F) ρ (ρ a) i) ≤ exp ((Module.finrank ℚ k : ℝ) * bill F ρ a) := by
  let E := ρ.toRatAlgHom.fieldRange
  have he : Module.finrank ℚ k = E.fixingSubgroup.index :=
    ρ.toRatAlgHom.equivFieldRange.toLinearEquiv.finrank_eq.trans
      E.finrank_eq_fixingSubgroup_index
  have : E.fixingSubgroup.FiniteIndex := ⟨by rw [← he]; exact Module.finrank_pos.ne'⟩
  rw [he]
  refine v.abv_le_index (Set.finite_range _) _ ?_ i
  rintro g hg ⟨b,p,q,j⟩
  let σ := g.toAlgHom.toRingHom
  have fix (x) : σ (ρ x) = ρ x :=
    (IntermediateField.mem_fixingSubgroup_iff ..).mp hg _ ⟨x,rfl⟩
  have comp : σ.comp ρ = ρ := RingHom.ext fix
  let e := A.mapFiberOf σ comp (fix a)
  refine ⟨⟨b,e p,e q,j⟩,?_⟩
  dsimp only [seed]
  change _ = σ _
  have fm : PowerSeries.map σ (factor (L.map ρ) (ρ a)) = factor (L.map ρ) (ρ a) := by
    ext n : 1
    simp only [factor, coeff_map, Polynomial.coeff_coe]
    change σ ((Polynomial.taylor _ (L.d.map ρ)).coeff _) = _
    rw [← Polynomial.coeff_map, Polynomial.map_taylor, fix, Polynomial.map_map, comp]
    rfl
  rw [← coeff_map]
  unfold core
  rw [map_mul (PowerSeries.map σ), map_pow (PowerSeries.map σ), fm,
    Transfer.map_series_of _ σ b _ _ (e p).val (e q).val]
    <;> exact fun _ => (mapFiberOf_apply ..).symm
variable (F : Frames A) (ρ) (a : k)
theorem norm_bound {v : Emb qbar} {l : ℝ} (wa : (A.map ρ).Window (ρ a) v l)
    {m : ℝ} (h : ∀ i, v.abv (seed (mk F) ρ (ρ a) i) ≤ exp m)
    (b : Bool) (q : A.Fiber ρ (ρ a)) :
    (A.map ρ).spectral v.hom (cleared (mk F) b q.val) ≤
      Real.exp ((degree (L.map ρ)+1) * l + m) := by
  rw [exp_add]
  refine wa.bound (membership F b _) (exp_nonneg _) ?_
  rintro ⟨p,j⟩
  rw [jets_apply, core_eq]
  exact h ⟨b,_,q,j⟩
theorem height_bound (Z : Finset qbar) {l : Emb qbar → ℝ} {H : ℝ}
    (bud : Emb.Budget l H)
    (wa : ∀ v, (A.map ρ).Window (ρ a) v (l v))
    (w : ∀ x ∈ Z, (L.map ρ).d.eval x ≠ 0 → ∀ v, (A.map ρ).Window x v (l v))
    (m : ℕ) :
    affineHeight ((mk F).coeffs ρ a Z m) ≤
      (2*degree (L.map ρ)+3+m)*H + bill F ρ a := by
  have fin := Set.finite_range (seed (mk F) ρ (ρ a))
  refine ((bud.mul (by positivity : 0 ≤ 2*(degree (L.map ρ) : ℝ)+3+m)).add
    (Emb.budget_logsAff fin)).aff ?_
  rintro v ⟨⟨x,p⟩,q,b,i⟩
  obtain ⟨p,rfl⟩ := ((A.change ρ).fiber (.id _) x.val).surjective p
  have ord := ((A.map ρ).eval_isUnit p.val).ne_zero
  rw [p.property] at ord
  change v.abv (coeff _ ((mk F).series b ((A.change ρ).pt _ p.val) q.val)) ≤ _
  rw [← series_eq]
  refine ((w _ x.property ord v).clearing (membership F b q.val) p i).trans ?_
  refine (mul_le_mul_of_nonneg_left (norm_bound ρ F a (wa v)
    (v.abv_le_exp_logsAff fin) b q) (exp_nonneg _)).trans ?_
  rw [← exp_add, exp_le_exp, ← add_assoc, ← add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (bud.nonneg v)) le_rfl
  have hi : (i.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  cases b <;> simp <;> linarith
public def front (L : Line k) : ℝ :=
  let x := L.d.leadingCoeff⁻¹
  (minpoly ℚ x).natDegree * height x
lemma front_nonneg : 0 ≤ front L :=
  mul_nonneg (Nat.cast_nonneg _) (height_nonneg _)
theorem arch_bound {l : Emb qbar → ℝ} {C : ℝ}
    (wa : ∀ v, (A.map ρ).Window (ρ a) v (l v))
    (wl : ∀ v, v.base = none → l v ≤ C)
    (ι : k →+* ℂ) (b : Bool) (p : A.Pt ι) (q : A.Fiber ι (ι a))
    {R : ℝ} (hR : 0 ≤ R)
    (hp : ‖A.z p‖ ≤ exp R)
    (hd : ∀ z ∈ L.poles ι, exp (-R) ≤ ‖A.z p - z‖) :
    ‖(mk F).K b p q.val‖ ≤
      exp (front L + (degree (L.map ρ)+1)*C + Module.finrank ℚ k * bill F ρ a +
        (degree (L.map ρ)+(L.d.natDegree : ℝ)) * R) := by
  have den : (‖L.d.eval₂ ι (A.z p)‖^b.toNat)⁻¹ ≤ exp (front L + L.d.natDegree * R) := by
    cases b
    · simp only [Bool.toNat_false, pow_zero, inv_one]
      exact one_le_exp (add_nonneg front_nonneg (by positivity))
    · rw [Bool.toNat_true, pow_one, exp_add, exp_nat_mul]
      refine (L.inv_norm_eval_d_le ι (exp_pos R) _
        (by simpa [dist_eq_norm, exp_neg] using hd)).trans ?_
      rw [← norm_inv, ← map_inv₀]
      exact mul_le_mul_of_nonneg_right (norm_map_le ..) (by positivity)
  have ne := norm_ne_zero_iff.mpr (A.eval_isUnit p).ne_zero
  rw [← inv_mul_cancel_left₀ (pow_ne_zero b.toNat ne) ‖(mk F).K b p q.val‖]
  obtain ⟨σ,rfl⟩ := Emb.exists_comp_eq ρ ι
  obtain ⟨q,rfl⟩ := (A.mapFiber (ι := ρ) (x := ρ a) σ).surjective q
  obtain ⟨p,rfl⟩ := ((A.change ρ).pt σ).surjective p
  have eq : (mk F).K b ((A.change ρ).pt σ p) (A.mapFiber σ q).val =
      p (col (mk F) b q.val) := by
    simp [Transfer.K,col,Sol.map_smul,mul_comm]
  refine (mul_le_mul_of_nonneg_right den (by positivity)).trans ?_
  rw [eq, Change.z_pt, ← (A.change ρ).line.eval₂_d, ← norm_pow_poly_smul]
  let v : Emb qbar := ⟨none,σ⟩
  have y := ((A.map ρ).spectralBounds_complex σ).growth (membership F b q.val) p
  rw [Change.z_pt] at hp
  have z := y.trans (mul_le_mul (norm_bound ρ F a (wa v) (orbit F a v) b q)
    (pow_le_pow_left₀ (by positivity) (max_le (one_le_exp hR) hp) _) (by positivity)
    (exp_nonneg _))
  refine (mul_le_mul_of_nonneg_left z (exp_nonneg _)).trans ?_
  rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (wl v rfl)
    (show 0 ≤ (degree (L.map ρ):ℝ) + 1 by positivity)]
public def Poly (f : ℝ → ℝ) := ∃ n : ℕ, ∀ x, 2 ≤ x → |f x| ≤ x^n
namespace Poly
variable {f g : ℝ → ℝ}
theorem const (a : ℝ) : Poly (fun _ => a) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt |a| (by norm_num : (1:ℝ) < 2)
  exact ⟨n, fun _ h => hn.le.trans (pow_le_pow_left₀ (by norm_num) h _)⟩
theorem id : Poly (fun x => x) :=
  ⟨1, fun x hx => by rw [pow_one, abs_of_pos (by linarith)]⟩
theorem add (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨n,hn⟩ := hg
  refine ⟨m+n+1, fun x hx => ?_⟩
  have h : 1 ≤ x := by linarith
  rw [pow_succ']
  refine (abs_add_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hx
    (pow_nonneg (zero_le_one.trans h) (m+n))))
  rw [two_mul]
  exact add_le_add ((hm x hx).trans (pow_le_pow_right₀ h (by omega)))
    ((hn x hx).trans (pow_le_pow_right₀ h (by omega)))
theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨n,hn⟩ := hg
  refine ⟨m+n, fun x hx => ?_⟩
  rw [abs_mul, pow_add]
  exact mul_le_mul (hm x hx) (hn x hx) (abs_nonneg _) (pow_nonneg (by linarith) _)
end Poly
public def size (A T : Cover L) := A.deg + (T.deg : ℝ) + 2
lemma seed_poly [RCost.DetCost] (ha : L.d.eval₂ ρ (ρ a) ≠ 0) :
    ∃ f, Poly f ∧ ∀ A T : Cover L, A.SplitBy T → T.Regular →
      ∃ F : Frames A, bill F ρ a ≤ f (size A T) := by
  obtain ⟨C,hC,h⟩ := RCost.DetCost.spec (L.map ρ) (ρ a)
    ((Polynomial.eval_map _ _).trans_ne ha)
  let D := degree (L.map ρ)
  let N (x : ℝ) := C * x * x + x * (D+1)
  have pn : Poly N := ((Poly.const C).mul Poly.id |>.mul Poly.id).add
    (Poly.id.mul (Poly.const _))
  refine ⟨fun x => primary (L.map ρ) (ρ a) (N x), ?_, ?_⟩
  · dsimp only [primary, Echelon.expense]
    repeat' first | exact pn | exact Poly.const _ | apply Poly.add | apply Poly.mul
  intro A T hs hT
  specialize h _ _ (hs.map ρ) (hT.map ρ) D le_rfl (by unfold D degree; omega)
    (2*D+1) (by omega) (by unfold D degree; omega)
  rw [(A.change ρ).deg, (T.change ρ).deg] at h
  have hd := (A.map ρ).frame.finrank_W_le D
  rw [(A.change ρ).deg, show ((D : ℤ)+1).toNat = D+1 by omega] at hd
  let x := size A T
  have da : (A.deg : ℝ) ≤ x := by unfold x size; linarith
  have dt : (T.deg : ℝ) ≤ x := by unfold x size; linarith
  have hx : 1 ≤ x := by unfold x size; linarith
  have x0 := zero_le_one.trans hx
  have C0 := zero_le_one.trans hC
  have dim : x * (D+1) ≤ N x := le_add_of_nonneg_left (by positivity)
  have xn : x ≤ N x := (le_mul_of_one_le_right x0 (by simp : (1:ℝ) ≤ D+1)).trans dim
  refine cheap_seed hs hT a ha ?_ ?_ (da.trans xn) (dt.trans xn)
  · exact h.trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left da C0) (log_le_self x0) (log_nonneg hx)
      (mul_nonneg C0 x0)).trans (le_add_of_nonneg_right (by positivity)))
  · exact le_trans (by exact_mod_cast hd)
      ((mul_le_mul_of_nonneg_right da (by positivity : (0:ℝ) ≤ D+1)).trans dim)
end OAI.NumberTheory.Transcendence.Curves.Cover.TransferProof
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open TransferProof Arith Real
theorem HasTransferQuant.assemblyStep [WindowKit] [RCost.DetCost] :
    HasTransferQuant := by
  classical
  intro k _ _ L ρ a ha Z
  have ha' : L.d.eval₂ ρ (ρ a) ≠ 0 := by simpa using ha
  obtain ⟨f,pf,cheap⟩ := seed_poly ρ a ha'
  obtain ⟨C,hC,w⟩ := WindowKit.family (L.map ρ) (insert (ρ a) Z)
  let D : ℝ := degree (L.map ρ)
  let arch (x) := front L + (D+1)*C + Module.finrank ℚ k * f x
  let fee (x) := (2*D+3) * (C*x) + f x
  let H x := 1 + arch x + fee x
  have poly : Poly H := by
    dsimp only [H, arch, fee]
    repeat' first | exact pf | exact TransferProof.Poly.const _ | exact TransferProof.Poly.id | apply TransferProof.Poly.add | apply TransferProof.Poly.mul
  obtain ⟨n,p⟩ := poly
  obtain ⟨t,ht⟩ := exists_nat_gt (max C (D+L.d.natDegree))
  let b := n+t
  have hb : max C (D+L.d.natDegree) ≤ b := ht.le.trans (Nat.cast_le.mpr (Nat.le_add_left ..))
  obtain ⟨cb,db⟩ := max_le_iff.mp hb
  refine ⟨b, by exact_mod_cast hC.trans cb, ?_⟩
  intro A T hs hT
  let x := size A T
  have x2 : 2 ≤ x := by unfold x size; linarith
  have x1 : 1 ≤ x := by linarith
  have x0 := zero_le_one.trans x1
  obtain ⟨F,hF⟩ := cheap _ _ hs hT
  have f0 : 0 ≤ f x := (affineHeight_nonneg _).trans hF
  have budget := (hs.map ρ).budget (hT.map ρ)
  rw [(T.change ρ).deg] at budget
  obtain ⟨l,cost,loss,win⟩ := w T.deg
  have C0 := zero_le_one.trans hC
  have cost' := cost.mono (mul_le_mul_of_nonneg_left (show log (T.deg+2) ≤ log x by
    apply log_le_log (by positivity); unfold x size; linarith) C0)
  have wa := win (ρ a) (Finset.mem_insert_self ..)
    ((Polynomial.eval_map _ _).trans_ne ha') budget
  have D0 : 0 ≤ D := Nat.cast_nonneg _
  have fL : 0 ≤ front L := front_nonneg
  have h1 : 0 ≤ arch x := by unfold arch; positivity
  have h2 : 0 ≤ fee x := by unfold fee; positivity
  refine ⟨H x, by unfold H; linarith,
    fun _ => (le_abs_self _).trans ((p _ x2).trans (pow_le_pow_right₀ x1 (Nat.le_add_right ..))),
    TransferProof.mk F, ?_, ?_⟩
  · intro m
    refine (height_bound ρ F a Z cost' wa (fun y hy hz =>
      win y (Finset.mem_insert_of_mem hy) hz budget) m).trans ?_
    rw [add_mul, add_right_comm]
    refine add_le_add ?_ ?_
    · refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (log_le_self x0) C0) (by positivity)) hF).trans ?_
      exact le_add_of_nonneg_left (add_nonneg zero_le_one h1)
    · rw [← mul_assoc, mul_comm _ C]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cb (Nat.cast_nonneg _))
        (log_nonneg x1)
  · intro ι side p q R hR hp hd
    refine (arch_bound ρ F a wa loss ι side p q hR hp hd).trans (exp_le_exp.mpr
      (add_le_add ?_ (mul_le_mul_of_nonneg_right db hR)))
    refine (add_le_add_right (mul_le_mul_of_nonneg_left hF (by positivity)) _).trans ?_
    change arch x ≤ 1 + arch x + fee x
    linarith only [h2]
theorem HasTransferQual.assemblyStep (h : HasTransferQuant) : HasTransferQual :=
  HasTransfer.mono h (fun _ => trivial)
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end



theorem OMA.solution : OMA.R_RiemannZetaValues_transcendental_three_R2_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro hWK
  let := hWK
  let : OAI.NumberTheory.Transcendence.Curves.RCost.DetCost :=
    OAI.NumberTheory.Transcendence.Curves.RCost.Short.assemblyStepHeight
  intro k _ _ L ρ a ha Z
  obtain ⟨c, hc, h⟩ := OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant.assemblyStep (k := k) L ρ a ha Z
  refine ⟨c, hc, fun hs hT => ?_⟩
  obtain ⟨H, hH, _, hK⟩ := h hs hT
  exact ⟨H, hH, False.elim, hK⟩
