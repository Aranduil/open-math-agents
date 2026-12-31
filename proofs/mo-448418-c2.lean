import OMAStatements.S_mo_448418_c2
import Mathlib

namespace OMA.P_mo_448418_c2

open OMA.S_mo_448418_c2 Set Finset

lemma le_locVar {f : ℝ → ℝ} (hf : Continuous f) {x δ y : ℝ} (hy : y ∈ Icc x (x + δ)) :
    |f x - f y| ≤ locVar f x δ := by
  apply le_csSup _ (mem_image_of_mem _ hy)
  exact isCompact_Icc.bddAbove_image (by fun_prop : Continuous fun y => |f x - f y|).continuousOn

lemma locVar_le {f : ℝ → ℝ} {x δ c : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ y ∈ Icc x (x + δ), |f x - f y| ≤ c) : locVar f x δ ≤ c :=
  csSup_le ((Set.nonempty_Icc.2 (by linarith)).image _) (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)

lemma locVar_eq {f : ℝ → ℝ} {x δ c y₀ : ℝ} (hm : y₀ ∈ Icc x (x + δ)) (hv : |f x - f y₀| = c)
    (h : ∀ y ∈ Icc x (x + δ), |f x - f y| ≤ c) : locVar f x δ = c :=
  IsGreatest.csSup_eq ⟨⟨y₀, hm, hv⟩, by rintro _ ⟨y, hy, rfl⟩; exact h y hy⟩

lemma locVar_neg (f : ℝ → ℝ) (x δ : ℝ) : locVar (fun x => -f x) x δ = locVar f x δ := by
  unfold locVar
  congr 1
  ext s
  simp only [mem_image]
  constructor <;> rintro ⟨y, hy, rfl⟩ <;> exact ⟨y, hy, by rw [neg_sub_neg, abs_sub_comm]⟩

lemma cum {f : ℝ → ℝ} (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ) {N : ℕ} {v : ℕ → ℝ}
    (hv : ∀ i < N, locVar f ((i : ℕ) * δ) δ ≤ v i) :
    ∀ i < N, ∀ x ∈ Icc ((i : ℕ) * δ) (((i + 1 : ℕ) : ℝ) * δ),
      |f x - f 0| ≤ ∑ j ∈ range (i + 1), v j := by
  intro i
  induction i with
  | zero =>
    intro hN x hx
    have e : ((0 : ℕ) : ℝ) * δ = 0 := by simp
    have h := le_locVar hf (x := ((0 : ℕ) : ℝ) * δ) (δ := δ) (y := x) (by
      obtain ⟨h1, h2⟩ := hx; constructor <;> push_cast at * <;> linarith)
    have h0 := hv 0 hN
    rw [e] at h h0
    rw [sum_range_one, abs_sub_comm]
    linarith
  | succ i ih =>
    intro hN x hx
    have hp : (((i + 1 : ℕ) : ℝ) * δ) ∈ Icc ((i : ℕ) * δ) (((i + 1 : ℕ) : ℝ) * δ) := by
      constructor <;> push_cast <;> nlinarith
    have h1 := ih (by omega) _ hp
    have h2 := le_locVar hf (x := ((i + 1 : ℕ) : ℝ) * δ) (δ := δ) (y := x) (by
      obtain ⟨hx1, hx2⟩ := hx; constructor <;> push_cast at * <;> linarith)
    have h3 := hv (i + 1) hN
    rw [sum_range_succ]
    calc |f x - f 0| ≤ |f x - f (((i + 1 : ℕ) : ℝ) * δ)| + |f (((i + 1 : ℕ) : ℝ) * δ) - f 0| :=
          abs_sub_le _ _ _
      _ ≤ _ := by rw [abs_sub_comm (f x)]; linarith

lemma clamp_mono {α β s t : ℝ} (h : s ≤ t) : clampTo α β s ≤ clampTo α β t := by
  unfold clampTo; exact max_le_max le_rfl (min_le_min le_rfl h)

lemma clamp_between {α β s t x : ℝ} (hab : α ≤ β) (hlt : clampTo α β s < clampTo α β t)
    (hx : x ∈ Icc (clampTo α β s) (clampTo α β t)) : s ≤ x ∧ x ≤ t ∧ α ≤ x ∧ x ≤ β := by
  unfold clampTo at *
  obtain ⟨h1, h2⟩ := hx
  simp only [max_def, min_def] at *
  split_ifs at * <;> (refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)

lemma split_int {g : ℝ → ℝ} (hg : Continuous g) {α β δ : ℝ} {N : ℕ} (hα : 0 ≤ α)
    (hαβ : α ≤ β) (hβ : β ≤ (N : ℝ) * δ) :
    ∫ x in α..β, g x = ∑ i ∈ range N,
      ∫ x in clampTo α β ((i : ℕ) * δ)..clampTo α β (((i + 1 : ℕ) : ℝ) * δ), g x := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (f := g)
    (μ := MeasureTheory.volume) (a := fun i : ℕ => clampTo α β ((i : ℝ) * δ)) (n := N)
    (fun k _ => hg.intervalIntegrable _ _)
  have h0 : clampTo α β (((0 : ℕ) : ℝ) * δ) = α := by
    unfold clampTo
    rw [Nat.cast_zero, zero_mul, min_eq_right (by linarith), max_eq_left hα]
  have hN : clampTo α β ((N : ℝ) * δ) = β := by
    unfold clampTo
    rw [min_eq_left hβ, max_eq_right hαβ]
  rw [h0, hN] at h
  exact h.symm

lemma int_le {g : ℝ → ℝ} (hg : Continuous g) {p q C : ℝ} (hpq : p ≤ q)
    (h : ∀ x ∈ Icc p q, g x ≤ C) : ∫ x in p..q, g x ≤ (q - p) * C := by
  have := intervalIntegral.integral_mono_on hpq (hg.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) _ _) h
  simpa [intervalIntegral.integral_const, smul_eq_mul] using this

lemma int_ge {g : ℝ → ℝ} (hg : Continuous g) {p q C : ℝ} (hpq : p ≤ q)
    (h : ∀ x ∈ Icc p q, C ≤ g x) : (q - p) * C ≤ ∫ x in p..q, g x := by
  have := intervalIntegral.integral_mono_on hpq (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    (hg.intervalIntegrable _ _) h
  simpa [intervalIntegral.integral_const, smul_eq_mul] using this

lemma bound_up {a δ M α β : ℝ} {N : ℕ} {v : ℕ → ℝ} (hδ : 0 < δ) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hβa : β ≤ a) (haN : a ≤ (N : ℝ) * δ) {f : ℝ → ℝ} (hf : Adm a δ M N v f) :
    ∫ x in α..β, (f x - f 0) ≤ bnd α β δ N v (M - f 0) := by
  obtain ⟨hc, hM, hv⟩ := hf
  rw [split_int (δ := δ) (by fun_prop) hα hαβ (by linarith), bnd]
  apply sum_le_sum
  intro i hi
  rw [Finset.mem_range] at hi
  have hpq : clampTo α β ((i : ℕ) * δ) ≤ clampTo α β (((i + 1 : ℕ) : ℝ) * δ) :=
    clamp_mono (by push_cast; nlinarith)
  unfold cellLen
  rcases hpq.eq_or_lt with h | h
  · rw [h]; simp
  · apply int_le (by fun_prop) hpq
    intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := clamp_between hαβ h hx
    have hcum := cum hc hδ hv i hi x ⟨h1, h2⟩
    have hxM := hM x ⟨by linarith, by linarith⟩
    apply le_min
    · have := (abs_le.1 hxM).2; linarith
    · exact (abs_le.1 hcum).2

lemma adm_neg {a δ M : ℝ} {N : ℕ} {v : ℕ → ℝ} {f : ℝ → ℝ} (hf : Adm a δ M N v f) :
    Adm a δ M N v (fun x => -f x) := by
  obtain ⟨hc, hM, hv⟩ := hf
  refine ⟨by fun_prop, fun x hx => by rw [abs_neg]; exact hM x hx, fun i hi => ?_⟩
  rw [locVar_neg]; exact hv i hi

lemma int_neg (f : ℝ → ℝ) (α β : ℝ) :
    ∫ x in α..β, (-f x - -f 0) = -∫ x in α..β, (f x - f 0) := by
  rw [← intervalIntegral.integral_neg]
  congr 1; funext x; ring

lemma bound_lo {a δ M α β : ℝ} {N : ℕ} {v : ℕ → ℝ} (hδ : 0 < δ) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hβa : β ≤ a) (haN : a ≤ (N : ℝ) * δ) {f : ℝ → ℝ} (hf : Adm a δ M N v f) :
    -bnd α β δ N v (M + f 0) ≤ ∫ x in α..β, (f x - f 0) := by
  have h := bound_up hδ hα hαβ hβa haN (adm_neg hf)
  rw [int_neg, sub_neg_eq_add] at h
  linarith

lemma bnd_mono {α β δ : ℝ} {N : ℕ} {v : ℕ → ℝ} (hδ : 0 < δ) {K K' : ℝ} (h : K ≤ K') :
    bnd α β δ N v K ≤ bnd α β δ N v K' := by
  unfold bnd
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left (min_le_min h le_rfl)
  unfold cellLen
  exact sub_nonneg.2 (clamp_mono (by push_cast; nlinarith))


/-- The ramp of width `η` starting at `c`. -/
noncomputable def rp (η c x : ℝ) : ℝ := max 0 (min 1 ((x - c) / η))

lemma rp_nonneg (η c x : ℝ) : 0 ≤ rp η c x := le_max_left _ _

lemma rp_le_one (η c x : ℝ) : rp η c x ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma rp_zero {η c x : ℝ} (hη : 0 < η) (h : x ≤ c) : rp η c x = 0 := by
  unfold rp
  apply max_eq_left
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)

lemma rp_one {η c x : ℝ} (hη : 0 < η) (h : c + η ≤ x) : rp η c x = 1 := by
  unfold rp
  have : 1 ≤ (x - c) / η := by rw [le_div_iff₀ hη]; linarith
  rw [min_eq_left this, max_eq_right zero_le_one]

lemma min_sub_le (K s w : ℝ) (hw : 0 ≤ w) : min K (s + w) - min K s ≤ w := by
  have h1 : min K (s + w) ≤ min (K + w) (s + w) := min_le_min (by linarith) le_rfl
  rw [min_add_add_right] at h1
  linarith

lemma construct {a δ M α β y₀ : ℝ} {N : ℕ} {v : ℕ → ℝ} (hδ : 0 < δ) (hα : 0 ≤ α)
    (hαβ : α ≤ β) (hβa : β ≤ a) (haN : a ≤ (N : ℝ) * δ) (hv : ∀ i, 0 ≤ v i) (hy : |y₀| ≤ M)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f, Adm a δ M N v f ∧ f 0 = y₀ ∧
      bnd α β δ N v (M - y₀) - ε < ∫ x in α..β, (f x - f 0) := by
  set K := M - y₀ with hKdef
  have hy' := abs_le.1 hy
  have hK : 0 ≤ K := by linarith
  set mm : ℕ → ℝ := fun i => min K (∑ j ∈ range i, v j) with hmm
  have mm0 : mm 0 = 0 := by simp [hmm, hK]
  have mmK : ∀ i, mm i ≤ K := fun i => min_le_left _ _
  set d : ℕ → ℝ := fun i => mm (i + 1) - mm i with hd
  have d_le : ∀ i, d i ≤ v i := by
    intro i
    simp only [hd, hmm, sum_range_succ]
    exact min_sub_le _ _ _ (hv i)
  have d_nn : ∀ i, 0 ≤ d i := by
    intro i
    simp only [hd, hmm, sum_range_succ]
    exact sub_nonneg.2 (min_le_min le_rfl (by linarith [hv i]))
  have dsum : ∀ n, ∑ j ∈ range n, d j = mm n := by
    intro n; rw [sum_range_sub (f := mm), mm0, sub_zero]
  set η := min δ (ε / (K + 1)) with hη
  have hηpos : 0 < η := lt_min hδ (div_pos hε (by linarith))
  have hηδ : η ≤ δ := min_le_left _ _
  have hηK : η * K < ε := by
    have h1 : η ≤ ε / (K + 1) := min_le_right _ _
    have h2 : η * K ≤ ε / (K + 1) * K := mul_le_mul_of_nonneg_right h1 hK
    have h3 : ε / (K + 1) * K < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  set r : ℕ → ℝ → ℝ := fun j x => rp η ((j : ℝ) * δ) x with hr
  set f : ℝ → ℝ := fun x => y₀ + ∑ j ∈ range N, d j * r j x with hf
  have r_lt : ∀ j i : ℕ, j < i → ∀ x, (i : ℝ) * δ ≤ x → r j x = 1 := by
    intro j i hji x hx
    have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hji
    exact rp_one hηpos (by nlinarith)
  have r_gt : ∀ j : ℕ, ∀ x, x ≤ (j : ℝ) * δ → r j x = 0 := fun j x hx => rp_zero hηpos hx
  have fcont : Continuous f := by
    simp only [hf, hr, rp]
    fun_prop
  have f0 : f 0 = y₀ := by
    simp only [hf]
    rw [sum_eq_zero fun j _ => by rw [r_gt j 0 (by positivity), mul_zero], add_zero]
  have fsum_le : ∀ x, ∑ j ∈ range N, d j * r j x ≤ K := by
    intro x
    calc ∑ j ∈ range N, d j * r j x ≤ ∑ j ∈ range N, d j :=
          sum_le_sum fun j _ => by nlinarith [d_nn j, rp_le_one η ((j : ℝ) * δ) x]
      _ = mm N := dsum N
      _ ≤ K := mmK N
  have fsum_nn : ∀ x, 0 ≤ ∑ j ∈ range N, d j * r j x :=
    fun x => sum_nonneg fun j _ => mul_nonneg (d_nn j) (rp_nonneg _ _ _)
  have hadm : Adm a δ M N v f := by
    refine ⟨fcont, fun x _ => ?_, fun i hi => ?_⟩
    · have := fsum_le x; have := fsum_nn x
      rw [abs_le]; constructor <;> simp only [hf] <;> linarith
    · apply locVar_le hδ.le
      intro y hy
      have hdiff : f y - f ((i : ℕ) * δ) = d i * r i y := by
        simp only [hf]
        rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
        rw [sum_eq_single_of_mem i (Finset.mem_range.2 hi)]
        · rw [r_gt i _ le_rfl]; ring
        · intro j _ hji
          rcases lt_or_gt_of_ne hji with h | h
          · rw [r_lt j i h y hy.1, r_lt j i h _ le_rfl]; ring
          · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
            rw [r_gt j y (by nlinarith [hy.2]), r_gt j _ (by nlinarith)]; ring
      rw [abs_sub_comm, hdiff, abs_of_nonneg (mul_nonneg (d_nn i) (rp_nonneg _ _ _))]
      nlinarith [d_le i, d_nn i, rp_le_one η ((i : ℝ) * δ) y]
  have cellbd : ∀ i < N, ∀ x, (i : ℝ) * δ ≤ x →
      mm (i + 1) - d i * (1 - r i x) ≤ f x - f 0 := by
    intro i hi x hx
    rw [f0]
    simp only [hf, add_sub_cancel_left]
    have h1 : ∑ j ∈ range (i + 1), d j * r j x ≤ ∑ j ∈ range N, d j * r j x :=
      sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        fun j _ _ => mul_nonneg (d_nn j) (rp_nonneg _ _ _)
    have h2 : ∑ j ∈ range (i + 1), d j * r j x = mm i + d i * r i x := by
      rw [sum_range_succ, ← dsum i]
      congr 1
      exact sum_congr rfl fun j hj => by rw [r_lt j i (Finset.mem_range.1 hj) x hx, mul_one]
    have h3 : mm (i + 1) = mm i + d i := by simp only [hd]; ring
    linarith
  refine ⟨f, hadm, f0, ?_⟩
  rw [split_int (δ := δ) (by fun_prop) hα hαβ (by linarith)]
  have key : ∀ i ∈ range N, cellLen α β δ i * min K (∑ j ∈ range (i + 1), v j) - d i * η ≤
      ∫ x in clampTo α β ((i : ℕ) * δ)..clampTo α β (((i + 1 : ℕ) : ℝ) * δ), (f x - f 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hpq : clampTo α β ((i : ℕ) * δ) ≤ clampTo α β (((i + 1 : ℕ) : ℝ) * δ) :=
      clamp_mono (by push_cast; nlinarith)
    unfold cellLen
    set p := clampTo α β ((i : ℕ) * δ) with hp
    set q := clampTo α β (((i + 1 : ℕ) : ℝ) * δ) with hq
    change (q - p) * mm (i + 1) - d i * η ≤ _
    rcases hpq.eq_or_lt with h | h
    · rw [h]; simp; nlinarith [d_nn i]
    · have hpi : (i : ℝ) * δ ≤ p := (clamp_between hαβ h ⟨le_rfl, h.le⟩).1
      set s := max p (min q ((i : ℝ) * δ + η)) with hs
      have hps : p ≤ s := le_max_left _ _
      have hsq : s ≤ q := max_le h.le (min_le_left _ _)
      have hsp : s - p ≤ η := by
        rcases le_total p (min q ((i : ℝ) * δ + η)) with h' | h'
        · rw [hs, max_eq_right h']; linarith [min_le_right q ((i : ℝ) * δ + η)]
        · rw [hs, max_eq_left h']; linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous fun x => f x - f 0).intervalIntegrable p s)
        ((by fun_prop : Continuous fun x => f x - f 0).intervalIntegrable s q)]
      have I1 := int_ge (C := mm (i + 1) - d i) (by fun_prop : Continuous fun x => f x - f 0)
        hps (fun x hx => by
          have := cellbd i hi x (by linarith [hx.1])
          nlinarith [d_nn i, rp_nonneg η ((i : ℝ) * δ) x])
      have I2 : (q - s) * mm (i + 1) ≤ ∫ x in s..q, (f x - f 0) := by
        rcases hsq.eq_or_lt with h2 | h2
        · rw [h2]; simp
        · apply int_ge (by fun_prop) hsq
          intro x hx
          have hge : (i : ℝ) * δ + η ≤ x := by
            have : min q ((i : ℝ) * δ + η) = (i : ℝ) * δ + η := by
              rcases le_total q ((i : ℝ) * δ + η) with h3 | h3
              · exfalso
                rw [min_eq_left h3] at hs
                have : s = q := by rw [hs]; exact max_eq_right h.le
                linarith
              · exact min_eq_right h3
            linarith [hx.1, le_max_right p (min q ((i : ℝ) * δ + η))]
          have := cellbd i hi x (by linarith)
          rw [show r i x = 1 from rp_one hηpos hge] at this
          linarith
      nlinarith [d_nn i]
  have total := sum_le_sum key
  rw [sum_sub_distrib, ← sum_mul, dsum N] at total
  unfold bnd
  nlinarith [mmK N, d_nn 0]


lemma part_gen (a δ M α β y₀ : ℝ) (N : ℕ) (v : ℕ → ℝ) (hδ : 0 < δ) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hβa : β ≤ a) (haN : a ≤ (N : ℝ) * δ) (hv : ∀ i, 0 ≤ v i) (hy : |y₀| ≤ M) :
    (∀ f, Adm a δ M N v f → f 0 = y₀ →
        -bnd α β δ N v (M + y₀) ≤ ∫ x in α..β, (f x - f 0) ∧
          ∫ x in α..β, (f x - f 0) ≤ bnd α β δ N v (M - y₀)) ∧
      IsLUB {s | ∃ f, Adm a δ M N v f ∧ f 0 = y₀ ∧ s = ∫ x in α..β, (f x - f 0)}
        (bnd α β δ N v (M - y₀)) ∧
      IsGLB {s | ∃ f, Adm a δ M N v f ∧ f 0 = y₀ ∧ s = ∫ x in α..β, (f x - f 0)}
        (-bnd α β δ N v (M + y₀)) ∧
      IsLUB {s | ∃ f, Adm a δ M N v f ∧ s = |∫ x in α..β, (f x - f 0)|}
        (bnd α β δ N v (2 * M)) := by
  have hy' := abs_le.1 hy
  refine ⟨fun f hf h0 => ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h1 := bound_lo hδ hα hαβ hβa haN hf
    have h2 := bound_up hδ hα hαβ hβa haN hf
    rw [show M + f 0 = M + y₀ by rw [h0]] at h1
    rw [show M - f 0 = M - y₀ by rw [h0]] at h2
    exact ⟨h1, h2⟩
  · rintro _ ⟨f, hf, h0, rfl⟩
    have := bound_up hδ hα hαβ hβa haN hf
    rwa [show M - f 0 = M - y₀ by rw [h0]] at this
  · intro b hb
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨f, hf, h0, hlt⟩ := construct hδ hα hαβ hβa haN hv hy ε hε
    have := hb ⟨f, hf, h0, rfl⟩
    linarith
  · rintro _ ⟨f, hf, h0, rfl⟩
    have := bound_lo hδ hα hαβ hβa haN hf
    rwa [show M + f 0 = M + y₀ by rw [h0]] at this
  · intro b hb
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨g, hg, h0, hlt⟩ := construct (M := M) hδ hα hαβ hβa haN hv (y₀ := -y₀)
      (by rw [abs_neg]; exact hy) ε hε
    have hm := hb ⟨fun x => -g x, adm_neg hg, by simp [h0], rfl⟩
    rw [int_neg] at hm
    rw [sub_neg_eq_add] at hlt
    linarith
  · rintro _ ⟨f, hf, rfl⟩
    have hf0 := abs_le.1 (hf.2.1 0 ⟨le_rfl, by linarith⟩)
    have h1 := bound_lo hδ hα hαβ hβa haN hf
    have h2 := bound_up hδ hα hαβ hβa haN hf
    have m1 := bnd_mono (α := α) (β := β) (N := N) (v := v) hδ
      (show M + f 0 ≤ 2 * M by linarith)
    have m2 := bnd_mono (α := α) (β := β) (N := N) (v := v) hδ
      (show M - f 0 ≤ 2 * M by linarith)
    rw [abs_le]; constructor <;> linarith
  · intro b hb
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨f, hf, h0, hlt⟩ := construct (M := M) hδ hα hαβ hβa haN hv (y₀ := -M)
      (by rw [abs_neg, abs_of_nonneg (by linarith)]) ε hε
    have := hb ⟨f, hf, rfl⟩
    rw [sub_neg_eq_add, ← two_mul] at hlt
    linarith [le_abs_self (∫ x in α..β, (f x - f 0))]

/-- Progress of `x` through `[p, q]`. -/
noncomputable def cl (x p q : ℝ) : ℝ := min (max x p) q - p

lemma cl_lo {x p q : ℝ} (h : x ≤ p) (hpq : p ≤ q) : cl x p q = 0 := by
  unfold cl; rw [max_eq_right h, min_eq_left hpq, sub_self]

lemma cl_mid {x p q : ℝ} (h1 : p ≤ x) (h2 : x ≤ q) : cl x p q = x - p := by
  unfold cl; rw [max_eq_left h1, min_eq_left h2]

lemma cl_hi {x p q : ℝ} (h : q ≤ x) (hpq : p ≤ q) : cl x p q = q - p := by
  unfold cl; rw [max_eq_left (hpq.trans h), min_eq_right h]

/-- A function with exact local variations `1, 1/2, 2` on the cells of `[0, 3]`. -/
noncomputable def fE (x : ℝ) : ℝ :=
  -1 + 2 * cl x 0 (1 / 2) - cl x (1 / 2) 1 - 1 / 2 * cl x 1 2 + 2 * cl x 2 3

lemma fE_cont : Continuous fE := by
  unfold fE cl; fun_prop

lemma fE_a {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : fE x = -1 + 2 * x := by
  unfold fE
  rw [cl_mid h0 h1, cl_lo h1 (by norm_num), cl_lo (by linarith) (by norm_num),
    cl_lo (by linarith) (by norm_num)]; ring

lemma fE_b {x : ℝ} (h0 : 1 / 2 ≤ x) (h1 : x ≤ 1) : fE x = 1 / 2 - x := by
  unfold fE
  rw [cl_hi h0 (by norm_num), cl_mid h0 h1, cl_lo h1 (by norm_num),
    cl_lo (by linarith) (by norm_num)]; ring

lemma fE_c {x : ℝ} (h0 : 1 ≤ x) (h1 : x ≤ 2) : fE x = -x / 2 := by
  unfold fE
  rw [cl_hi (by linarith) (by norm_num), cl_hi h0 (by norm_num), cl_mid h0 h1,
    cl_lo h1 (by norm_num)]; ring

lemma fE_d {x : ℝ} (h0 : 2 ≤ x) (h1 : x ≤ 3) : fE x = 2 * x - 5 := by
  unfold fE
  rw [cl_hi (by linarith) (by norm_num), cl_hi (by linarith) (by norm_num),
    cl_hi h0 (by norm_num), cl_mid h0 h1]; ring

lemma part_ex :
    bnd 1 3 1 3 vEx 2 = 7 / 2 ∧
      (∃ f : ℝ → ℝ, Continuous f ∧ (∀ x ∈ Icc (0 : ℝ) 3, |f x| ≤ 1) ∧ f 0 = -1 ∧
        ∀ i < 3, locVar f ((i : ℕ) * 1) 1 = vEx i) ∧
      ∀ f : ℝ → ℝ, Continuous f → (∀ x ∈ Icc (0 : ℝ) 3, |f x| ≤ 1) → f 0 = -1 →
        (∀ i < 3, locVar f ((i : ℕ) * 1) 1 = vEx i) →
        ∫ x in (1 : ℝ)..3, (f x - f 0) ≤ 3 := by
  refine ⟨?_, ⟨fE, fE_cont, ?_, ?_, ?_⟩, ?_⟩
  · simp only [bnd, cellLen, clampTo, vEx, sum_range_succ, sum_range_zero]
    norm_num [max_def, min_def]
  · intro x hx
    obtain ⟨h0, h3⟩ := hx
    rw [abs_le]
    rcases le_total x (1 / 2) with ha | ha
    · rw [fE_a h0 ha]; constructor <;> linarith
    rcases le_total x 1 with hb | hb
    · rw [fE_b ha hb]; constructor <;> linarith
    rcases le_total x 2 with hc | hc
    · rw [fE_c hb hc]; constructor <;> linarith
    · rw [fE_d hc h3]; constructor <;> linarith
  · rw [fE_a le_rfl (by norm_num)]; norm_num
  · intro i hi
    interval_cases i
    · simp only [vEx, Nat.cast_zero, zero_mul, if_true]
      apply locVar_eq (y₀ := 1 / 2) ⟨by norm_num, by norm_num⟩
      · rw [fE_a le_rfl (by norm_num), fE_a (by norm_num) le_rfl]; norm_num
      · intro y hy
        obtain ⟨h0, h1⟩ := hy
        rw [fE_a le_rfl (by norm_num)]
        rw [abs_le]
        rcases le_total y (1 / 2) with ha | ha
        · rw [fE_a h0 ha]; constructor <;> linarith
        · rw [fE_b ha (by linarith)]; constructor <;> linarith
    · simp only [vEx, Nat.cast_one, one_mul, one_ne_zero, if_false, if_true]
      apply locVar_eq (y₀ := 2) ⟨by norm_num, by norm_num⟩
      · rw [fE_c le_rfl (by norm_num), fE_c (by norm_num) le_rfl]; norm_num
      · intro y hy
        obtain ⟨h0, h1⟩ := hy
        rw [fE_c le_rfl (by norm_num), fE_c h0 (by linarith), abs_le]
        constructor <;> linarith
    · simp only [vEx, Nat.cast_ofNat, mul_one, OfNat.ofNat_ne_zero, if_false,
        OfNat.ofNat_ne_one]
      apply locVar_eq (y₀ := 3) ⟨by norm_num, by norm_num⟩
      · rw [fE_d le_rfl (by norm_num), fE_d (by norm_num) le_rfl]; norm_num
      · intro y hy
        obtain ⟨h0, h1⟩ := hy
        rw [fE_d le_rfl (by norm_num), fE_d h0 (by linarith), abs_le]
        constructor <;> linarith
  · intro f hc hM h0 hv
    have v0 := hv 0 (by norm_num)
    have v1 := hv 1 (by norm_num)
    have v2 := hv 2 (by norm_num)
    simp only [vEx, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, Nat.cast_ofNat, mul_one,
      if_true, one_ne_zero, if_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at v0 v1 v2
    have hS : IsCompact ((fun y => |f 2 - f y|) '' Icc 2 (2 + 1)) :=
      isCompact_Icc.image (by fun_prop)
    obtain ⟨y, hy, hyv⟩ := hS.sSup_mem ((Set.nonempty_Icc.2 (by norm_num)).image _)
    change |f 2 - f y| = locVar f 2 1 at hyv
    rw [v2] at hyv
    have e01 := le_locVar hc (x := 0) (δ := 1) (y := 1) ⟨by norm_num, by norm_num⟩
    have e12 := le_locVar hc (x := 1) (δ := 1) (y := 2) ⟨by norm_num, by norm_num⟩
    rw [v0] at e01
    rw [v1] at e12
    have b2 := abs_le.1 (hM 2 ⟨by norm_num, by norm_num⟩)
    have by' := abs_le.1 (hM y ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    have a01 := abs_le.1 e01
    have a12 := abs_le.1 e12
    have f2 : f 2 = -1 := by
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.1 hyv with h | h <;> linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 2)
      ((by fun_prop : Continuous fun x => f x - f 0).intervalIntegrable 1 2)
      ((by fun_prop : Continuous fun x => f x - f 0).intervalIntegrable 2 3)]
    have I1 := int_le (C := 1) (by fun_prop : Continuous fun x => f x - f 0)
      (by norm_num : (1 : ℝ) ≤ 2) (fun x hx => by
        have := abs_le.1 (le_locVar hc (x := 1) (δ := 1) (y := x)
          ⟨hx.1, by linarith [hx.2]⟩)
        rw [v1] at this
        linarith)
    have I2 := int_le (C := 2) (by fun_prop : Continuous fun x => f x - f 0)
      (by norm_num : (2 : ℝ) ≤ 3) (fun x hx => by
        have := abs_le.1 (hM x ⟨by linarith [hx.1], hx.2⟩)
        linarith)
    norm_num at I1 I2
    linarith

end OMA.P_mo_448418_c2

open OMA.P_mo_448418_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_448418_c2.main :=
  ⟨part_gen, part_ex⟩
