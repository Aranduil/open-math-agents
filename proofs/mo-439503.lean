import OMAStatements.S_mo_439503

section

open MeasureTheory OMA.S_mo_439503

private abbrev e₁ : ZPoint := (1, 0)
private abbrev e₂ : ZPoint := (0, 1)
private abbrev d : ZPoint := (1, 1)
private noncomputable abbrev η : ℝ := 1 / 2

private theorem mem_quadrant (x : E) :
    x ∈ cone e₁ e₂ ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  change (∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    x 0 = a * (1 : ℤ) + b * (0 : ℤ) ∧ x 1 = a * (0 : ℤ) + b * (1 : ℤ)) ↔ _
  constructor
  · rintro ⟨a, b, ha, hb, hx, hy⟩
    norm_num at hx hy
    exact ⟨hx ▸ ha, hy ▸ hb⟩
  · rintro ⟨hx, hy⟩
    exact ⟨x 0, x 1, hx, hy, by norm_num, by norm_num⟩

private theorem mem_lower (x : E) :
    x ∈ cone e₁ d ↔ 0 ≤ x 1 ∧ x 1 ≤ x 0 := by
  change (∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    x 0 = a * (1 : ℤ) + b * (1 : ℤ) ∧ x 1 = a * (0 : ℤ) + b * (1 : ℤ)) ↔ _
  constructor
  · rintro ⟨a, b, ha, hb, hx, hy⟩
    norm_num at hx hy
    constructor <;> linarith
  · rintro ⟨hy, hxy⟩
    refine ⟨x 0 - x 1, x 1, sub_nonneg.mpr hxy, hy, ?_, by norm_num⟩
    norm_num

private theorem mem_upper (x : E) :
    x ∈ cone d e₂ ↔ 0 ≤ x 0 ∧ x 0 ≤ x 1 := by
  change (∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    x 0 = a * (1 : ℤ) + b * (0 : ℤ) ∧ x 1 = a * (1 : ℤ) + b * (1 : ℤ)) ↔ _
  constructor
  · rintro ⟨a, b, ha, hb, hx, hy⟩
    norm_num at hx hy
    constructor <;> linarith
  · rintro ⟨hx, hxy⟩
    refine ⟨x 0, x 1 - x 0, hx, sub_nonneg.mpr hxy, by norm_num, ?_⟩
    norm_num

private theorem cone_union : cone e₁ d ∪ cone d e₂ = cone e₁ e₂ := by
  ext x
  simp only [Set.mem_union, mem_lower, mem_upper, mem_quadrant]
  constructor
  · rintro (⟨hy, hxy⟩ | ⟨hx, hxy⟩)
    · exact ⟨hy.trans hxy, hy⟩
    · exact ⟨hx, hx.trans hxy⟩
  · rintro ⟨hx, hy⟩
    rcases le_total (x 1) (x 0) with h | h
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr ⟨hx, h⟩

private theorem loc_zero (z : ZPoint) : loc z 0 = (z.1 : ℝ) := rfl
private theorem loc_one (z : ZPoint) : loc z 1 = (z.2 : ℝ) := rfl

private theorem half_noninteger (k : ℤ) : η ≠ (k : ℝ) := by
  intro h
  unfold η at h
  have he : (2 : ℝ) * (k : ℝ) = (1 : ℝ) := by linarith
  have hi : 2 * k = 1 := by exact_mod_cast he
  omega

private theorem phase_diagonal (z : ZPoint) (hz : z.1 = z.2) : phase η η (loc z) = 1 := by
  rw [phase, η, loc_zero, loc_one, ← hz]
  push_cast
  apply Complex.exp_eq_one_iff.mpr
  exact ⟨z.1, by ring⟩

private theorem diagonal_null : volume {x : E | x 0 = x 1} = 0 := by
  let f : E →L[ℝ] ℝ := EuclideanSpace.proj 0 - EuclideanSpace.proj 1
  have hf (x : E) : f x = x 0 - x 1 := rfl
  have hker : (↑f.toLinearMap.ker : Set E) = {x : E | x 0 = x 1} := by
    ext x
    change (f x = 0) ↔ x 0 = x 1
    rw [hf, sub_eq_zero]
  rw [← hker]
  apply Measure.addHaar_submodule
  intro h
  have hx : loc e₁ ∈ f.toLinearMap.ker := h.symm ▸ Submodule.mem_top
  change f (loc e₁) = 0 at hx
  rw [hf, loc_zero, loc_one] at hx
  norm_num [e₁] at hx

private theorem integral_split (s : ℝ) :
    regionIntegral e₁ e₂ η η s =
      regionIntegral e₁ d η η s + regionIntegral d e₂ η η s := by
  let B : Set E := Metric.closedBall 0 (Real.sqrt s)
  let L : Set E := cone e₁ d ∩ B
  let R : Set E := cone d e₂ ∩ B
  have h₀ : Continuous (fun x : E => x 0) := (EuclideanSpace.proj 0).continuous
  have h₁ : Continuous (fun x : E => x 1) := (EuclideanSpace.proj 1).continuous
  have hR : MeasurableSet R := by
    have hc : cone d e₂ = {x : E | 0 ≤ x 0} ∩ {x : E | x 0 ≤ x 1} :=
      Set.ext mem_upper
    simpa only [R, hc] using
      (((isClosed_le continuous_const h₀).inter (isClosed_le h₀ h₁)).measurableSet.inter
        (Metric.isClosed_closedBall : IsClosed B).measurableSet)
  have hp : Continuous (phase η η) := by
    unfold phase
    exact Complex.continuous_exp.comp
      (continuous_const.mul
        ((continuous_const.mul (Complex.continuous_ofReal.comp h₀)).add
          (continuous_const.mul (Complex.continuous_ofReal.comp h₁))))
  have hB : IntegrableOn (phase η η) B volume :=
    hp.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hdisj : AEDisjoint volume L R := by
    apply measure_mono_null _ diagonal_null
    rintro x ⟨⟨hl, _⟩, ⟨hr, _⟩⟩
    exact le_antisymm ((mem_upper x).mp hr).2 ((mem_lower x).mp hl).2
  have hu : L ∪ R = cone e₁ e₂ ∩ B := by
    change (cone e₁ d ∩ B) ∪ (cone d e₂ ∩ B) = _
    rw [← Set.union_inter_distrib_right, cone_union]
  have hi := setIntegral_union₀ hdisj hR.nullMeasurableSet
    (hB.mono_set (Set.inter_subset_right : L ⊆ B))
    (hB.mono_set (Set.inter_subset_right : R ⊆ B))
  rw [hu] at hi
  exact hi

private theorem shell_union (m : ℕ) :
    shell e₁ d m ∪ shell d e₂ m = shell e₁ e₂ m := by
  ext z
  have hc : loc z ∈ cone e₁ d ∨ loc z ∈ cone d e₂ ↔ loc z ∈ cone e₁ e₂ := by
    rw [← Set.mem_union, cone_union]
  simp only [shell, Finset.mem_union, Finset.mem_filter, ← hc]
  tauto

private noncomputable def diagonalShell (m : ℕ) : Finset ZPoint :=
  shell e₁ d m ∩ shell d e₂ m

private theorem shell_split (m : ℕ) :
    shellSum e₁ d η η m + shellSum d e₂ η η m =
      shellSum e₁ e₂ η η m + ((diagonalShell m).card : ℂ) := by
  classical
  have hphase : ∀ z ∈ diagonalShell m, phase η η (loc z) = 1 := by
    intro z hz
    obtain ⟨hl, hr⟩ := Finset.mem_inter.mp hz
    have hlc : loc z ∈ cone e₁ d := (Finset.mem_filter.mp hl).2.2
    have hrc : loc z ∈ cone d e₂ := (Finset.mem_filter.mp hr).2.2
    apply phase_diagonal
    have he := le_antisymm ((mem_upper _).mp hrc).2 ((mem_lower _).mp hlc).2
    rw [loc_zero, loc_one] at he
    exact Int.cast_injective he
  have hsum : ∑ z ∈ diagonalShell m, phase η η (loc z) =
      ((diagonalShell m).card : ℂ) := by
    rw [Finset.sum_congr rfl hphase]
    simp
  unfold shellSum
  rw [← hsum, ← shell_union m]
  exact Finset.sum_union_inter.symm

private theorem diagonal_mem (k : ℕ) :
    ((k : ℤ), (k : ℤ)) ∈ diagonalShell (2 * k ^ 2) := by
  classical
  have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have hbox : (k : ℤ) ∈ Finset.Icc (-((2 * k ^ 2 : ℕ) : ℤ) - 1)
      (((2 * k ^ 2 : ℕ) : ℤ) + 1) := by
    rw [Finset.mem_Icc]
    push_cast
    constructor
    · nlinarith [sq_nonneg (k : ℤ)]
    · nlinarith [sq_nonneg ((k : ℤ) - 1)]
  have hs : (k : ℤ) ^ 2 + (k : ℤ) ^ 2 = ((2 * k ^ 2 : ℕ) : ℤ) := by
    push_cast
    ring
  have hr : (0 : ℝ) ≤ ((k : ℤ) : ℝ) := by exact_mod_cast hk
  unfold diagonalShell
  rw [Finset.mem_inter]
  constructor
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨hbox, hbox⟩, hs, (mem_lower _).mpr ?_⟩
    rw [loc_one, loc_zero]
    exact ⟨hr, le_rfl⟩
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨hbox, hbox⟩, hs, (mem_upper _).mpr ?_⟩
    rw [loc_zero, loc_one]
    exact ⟨hr, le_rfl⟩

private theorem diagonal_count (n : ℕ) :
    n + 1 ≤ ∑ m ∈ Finset.range (2 * n ^ 2 + 1), (diagonalShell m).card := by
  let f (k : ℕ) := 2 * k ^ 2
  have hinj : Function.Injective f := by
    intro i j hij
    apply Nat.pow_left_injective (n := 2) (by decide)
    change i ^ 2 = j ^ 2
    change 2 * i ^ 2 = 2 * j ^ 2 at hij
    omega
  have hsub : (Finset.range (n + 1)).image f ⊆ Finset.range (2 * n ^ 2 + 1) := by
    intro m hm
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hkn 2))
  calc
    n + 1 = ∑ _k ∈ Finset.range (n + 1), (1 : ℕ) := by simp
    _ ≤ ∑ k ∈ Finset.range (n + 1), (diagonalShell (f k)).card :=
      Finset.sum_le_sum fun k _ => Finset.card_pos.mpr ⟨_, diagonal_mem k⟩
    _ = ∑ m ∈ (Finset.range (n + 1)).image f, (diagonalShell m).card := by
      rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    _ ≤ ∑ m ∈ Finset.range (2 * n ^ 2 + 1), (diagonalShell m).card :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

private noncomputable def discrepancy (u v : ZPoint) (s : ℝ) : ℂ :=
  (∑ m ∈ Finset.range (⌊s⌋₊ + 1), shellSum u v η η m) - regionIntegral u v η η s

private theorem discrepancy_split (s : ℝ) :
    discrepancy e₁ d s + discrepancy d e₂ s - discrepancy e₁ e₂ s =
      ((∑ m ∈ Finset.range (⌊s⌋₊ + 1), (diagonalShell m).card : ℕ) : ℂ) := by
  have hs := Finset.sum_congr
    (rfl : Finset.range (⌊s⌋₊ + 1) = Finset.range (⌊s⌋₊ + 1))
    (fun m _ => shell_split m)
  simp only [Finset.sum_add_distrib] at hs
  unfold discrepancy
  rw [integral_split]
  push_cast
  linear_combination hs

/-- At frequency `(1/2, 1/2)`, splitting the first quadrant along its diagonal
leaves one unit of discrepancy for each lattice point on the shared ray. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439503.main) := by
  intro h
  obtain ⟨Kl, hl⟩ := h e₁ d (by norm_num [e₁, d]) η η half_noninteger half_noninteger
  obtain ⟨Kr, hr⟩ := h d e₂ (by norm_num [d, e₂]) η η half_noninteger half_noninteger
  obtain ⟨Kq, hq⟩ := h e₁ e₂ (by norm_num [e₁, e₂]) η η half_noninteger half_noninteger
  obtain ⟨n, hn⟩ := exists_nat_gt (Kl + Kr + Kq)
  let s : ℝ := ((2 * n ^ 2 : ℕ) : ℝ)
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hb₁ : ‖discrepancy e₁ d s‖ ≤ Kl := hl s hs
  have hb₂ : ‖discrepancy d e₂ s‖ ≤ Kr := hr s hs
  have hb₃ : ‖discrepancy e₁ e₂ s‖ ≤ Kq := hq s hs
  have hb : ‖discrepancy e₁ d s + discrepancy d e₂ s - discrepancy e₁ e₂ s‖ ≤ Kl + Kr + Kq :=
    (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hb₁ hb₂)) hb₃)
  have hfloor : ⌊s⌋₊ = 2 * n ^ 2 := Nat.floor_natCast _
  rw [discrepancy_split, RCLike.norm_natCast, hfloor] at hb
  have hcount : ((n + 1 : ℕ) : ℝ) ≤
      ((∑ m ∈ Finset.range (2 * n ^ 2 + 1), (diagonalShell m).card : ℕ) : ℝ) := by
    exact_mod_cast diagonal_count n
  have hle := hcount.trans hb
  rw [Nat.cast_add, Nat.cast_one] at hle
  linarith only [hn, hle]

end
