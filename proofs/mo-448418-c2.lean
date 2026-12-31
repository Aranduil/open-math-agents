import OMAStatements.S_mo_448418_c2
import Mathlib

namespace OMA.P_mo_448418_c2

open OMA.S_mo_448418_c2 Set Finset intervalIntegral

lemma le_locVar {f : ℝ → ℝ} (hf : Continuous f) {x δ y : ℝ} (hy : y ∈ Icc x (x + δ)) :
    |f x - f y| ≤ locVar f x δ :=
  le_csSup (isCompact_Icc.bddAbove_image (by fun_prop)) (mem_image_of_mem _ hy)

lemma locVar_le {f : ℝ → ℝ} {x δ c : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ y ∈ Icc x (x + δ), |f x - f y| ≤ c) : locVar f x δ ≤ c :=
  csSup_le ((Set.nonempty_Icc.2 (le_add_of_nonneg_right hδ)).image _) (forall_mem_image.2 h)

lemma locVar_eq {f : ℝ → ℝ} {x δ c y₀ : ℝ} (hm : y₀ ∈ Icc x (x + δ)) (hv : |f x - f y₀| = c)
    (h : ∀ y ∈ Icc x (x + δ), |f x - f y| ≤ c) : locVar f x δ = c :=
  IsGreatest.csSup_eq ⟨⟨y₀, hm, hv⟩, forall_mem_image.2 h⟩

lemma cum {f : ℝ → ℝ} (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ) {N : ℕ} {v : ℕ → ℝ}
    (hv : ∀ i < N, locVar f ((i : ℕ) * δ) δ ≤ v i) {i : ℕ} (hi : i < N) {x : ℝ}
    (hx : x ∈ Icc (i * δ) ((i + 1 : ℕ) * δ)) :
    |f x - f 0| ≤ ∑ j ∈ range (i + 1), v j := by
  have h : ∀ k < N, ∀ y ∈ Icc (k * δ) ((k + 1 : ℕ) * δ), dist (f (k * δ)) (f y) ≤ v k :=
    fun k hk y hy => (le_locVar hf (by rwa [Nat.cast_succ, add_one_mul] at hy)).trans (hv k hk)
  have := dist_le_range_sum_of_dist_le (f := fun k : ℕ => f (k * δ)) (d := v) i fun hk =>
    h _ (hk.trans hi) _ ⟨by push_cast; nlinarith, le_rfl⟩
  rw [sum_range_succ, ← Real.dist_eq, dist_comm]
  exact (dist_triangle _ (f (i * δ)) _).trans (add_le_add (by simpa using this) (h i hi x hx))

lemma clamp_mono {α β s t : ℝ} (h : s ≤ t) : clampTo α β s ≤ clampTo α β t :=
  max_le_max_left _ (min_le_min_left _ h)

lemma clamp_hi {α β t : ℝ} (h : α ≤ β) (ht : β ≤ t) : clampTo α β t = β := by
  rw [clampTo, min_eq_left ht, max_eq_right h]

lemma int_le {g : ℝ → ℝ} (hg : Continuous g) {p q C : ℝ} (hpq : p ≤ q)
    (h : ∀ x ∈ Ioo p q, g x ≤ C) : ∫ x in p..q, g x ≤ (q - p) * C :=
  (integral_mono_on_of_le_Ioo hpq (hg.intervalIntegrable _ _) intervalIntegrable_const h).trans_eq
    (by simp)

lemma bound_up {a δ M α β : ℝ} {N : ℕ} {v : ℕ → ℝ} (hδ : 0 < δ) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hβa : β ≤ a) (haN : a ≤ (N : ℝ) * δ) {f : ℝ → ℝ} (hf : Adm a δ M N v f) :
    ∫ x in α..β, (f x - f 0) ≤ bnd α β δ N v (M - f 0) := by
  obtain ⟨hc, hM, hv⟩ := hf
  have hg : Continuous fun x => f x - f 0 := by fun_prop
  have h := sum_integral_adjacent_intervals (μ := MeasureTheory.volume) (n := N)
    (a := fun i : ℕ => clampTo α β (i * δ)) fun _ _ => hg.intervalIntegrable _ _
  simp only [Nat.cast_zero, zero_mul, clamp_hi hαβ (hβa.trans haN),
    show clampTo α β 0 = α from max_eq_left (min_le_of_right_le hα)] at h
  rw [← h]
  refine sum_le_sum fun i hi => int_le hg (clamp_mono (by push_cast; nlinarith)) fun x hx => ?_
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hx.1
  obtain ⟨h3, h4⟩ := lt_min_iff.1 ((lt_max_iff.1 hx.2).resolve_left h1.not_gt)
  have h5 := (min_lt_iff.1 h2).resolve_left h3.not_gt
  exact le_min (sub_le_sub_right ((le_abs_self _).trans (hM x ⟨by linarith, by linarith⟩)) _)
    ((le_abs_self _).trans (cum hc hδ hv (mem_range.1 hi) ⟨h5.le, h4.le⟩))

lemma adm_neg {a δ M : ℝ} {N : ℕ} {v : ℕ → ℝ} {f : ℝ → ℝ} (hf : Adm a δ M N v f) :
    Adm a δ M N v (fun x => -f x) := by
  refine ⟨hf.1.neg, fun x hx => by simpa using hf.2.1 x hx,
    fun i hi => le_of_eq_of_le ?_ (hf.2.2 i hi)⟩
  unfold locVar
  congr 2; funext y; rw [neg_sub_neg, abs_sub_comm]

lemma int_neg (f : ℝ → ℝ) (α β : ℝ) :
    ∫ x in α..β, (-f x - -f 0) = -∫ x in α..β, (f x - f 0) := by
  simp only [← neg_sub', integral_neg]

lemma bound_lo {a δ M α β : ℝ} {N : ℕ} {v : ℕ → ℝ} (hδ : 0 < δ) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hβa : β ≤ a) (haN : a ≤ (N : ℝ) * δ) {f : ℝ → ℝ} (hf : Adm a δ M N v f) :
    -bnd α β δ N v (M + f 0) ≤ ∫ x in α..β, (f x - f 0) := by
  have h := bound_up hδ hα hαβ hβa haN (adm_neg hf)
  rw [int_neg, sub_neg_eq_add] at h
  linarith

lemma bnd_mono {α β δ : ℝ} {N : ℕ} {v : ℕ → ℝ} (hδ : 0 < δ) {K K' : ℝ} (h : K ≤ K') :
    bnd α β δ N v K ≤ bnd α β δ N v K' :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_min_right _ h)
    (sub_nonneg.2 (clamp_mono (by push_cast; nlinarith)))

/-- The ramp of width `η` starting at `c`. -/
noncomputable def rp (η c x : ℝ) : ℝ := max 0 (min 1 ((x - c) / η))

lemma rp_cont (η c : ℝ) : Continuous (rp η c) := by unfold rp; fun_prop

lemma rp_le_one (η c x : ℝ) : rp η c x ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma rp_zero {η c x : ℝ} (hη : 0 < η) (h : x ≤ c) : rp η c x = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hη.le))

lemma rp_one {η c x : ℝ} (hη : 0 < η) (h : c + η ≤ x) : rp η c x = 1 := by
  rw [rp, min_eq_left ((one_le_div hη).2 (le_sub_iff_add_le'.2 h)), max_eq_right zero_le_one]

lemma min_sub_le (K s w : ℝ) (hw : 0 ≤ w) : min K (s + w) - min K s ≤ w :=
  sub_le_iff_le_add'.2 ((min_le_min_right _ (le_add_of_nonneg_right hw)).trans_eq
    (min_add_add_right K s w))

lemma construct {a δ M α β y₀ : ℝ} {N : ℕ} {v : ℕ → ℝ} (hδ : 0 < δ)
    (hαβ : α ≤ β) (hβa : β ≤ a) (haN : a ≤ (N : ℝ) * δ) (hv : ∀ i, 0 ≤ v i) (hy : |y₀| ≤ M)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f, Adm a δ M N v f ∧ f 0 = y₀ ∧
      bnd α β δ N v (M - y₀) - ε < ∫ x in α..β, (f x - f 0) := by
  set K := M - y₀
  have hy' := abs_le.1 hy
  have hK : 0 ≤ K := by linarith
  set mm : ℕ → ℝ := fun i => min K (∑ j ∈ range i, v j) with hmm
  have mm0 : mm 0 = 0 := by simp [hmm, hK]
  set d : ℕ → ℝ := fun i => mm (i + 1) - mm i with hd
  have d_le : ∀ i, d i ≤ v i := by
    intro i
    simp only [hd, hmm, sum_range_succ]
    exact min_sub_le _ _ _ (hv i)
  have d_nn : ∀ i, 0 ≤ d i := by
    intro i
    simp only [hd, hmm, sum_range_succ]
    exact sub_nonneg.2 (min_le_min_left _ (le_add_of_nonneg_right (hv i)))
  have dsum : ∀ n, ∑ j ∈ range n, d j = mm n := by
    intro n; rw [sum_range_sub (f := mm), mm0, sub_zero]
  set η := min δ (ε / (K + 1))
  have hηpos : 0 < η := lt_min hδ (div_pos hε (by linarith))
  have hηδ : η ≤ δ := min_le_left _ _
  have hηK : η * K < ε := by
    have := (le_div_iff₀ (by linarith : 0 < K + 1)).1 (min_le_right δ (ε / (K + 1)))
    linarith
  set f : ℝ → ℝ := fun x => y₀ + ∑ j ∈ range N, d j * rp η (j * δ) x with hf
  have f0 : f 0 = y₀ := by
    simp only [hf]
    rw [sum_eq_zero fun j _ => by rw [rp_zero hηpos (by positivity), mul_zero], add_zero]
  have hadm : Adm a δ M N v f := by
    refine ⟨by simp only [hf, rp]; fun_prop, fun x _ => ?_,
      fun i hi => locVar_le hδ.le fun y hy => ?_⟩
    · have h1 : ∑ j ∈ range N, d j * rp η (j * δ) x ≤ K :=
        (sum_le_sum fun j _ => mul_le_of_le_one_right (d_nn j) (rp_le_one _ _ _)).trans
          ((dsum N).trans_le (min_le_left _ _))
      have h2 : 0 ≤ ∑ j ∈ range N, d j * rp η (j * δ) x :=
        sum_nonneg fun j _ => mul_nonneg (d_nn j) (le_max_left _ _)
      rw [abs_le]; constructor <;> simp only [hf] <;> linarith
    · have hdiff : f y - f (i * δ) = d i * rp η (i * δ) y := by
        simp only [hf]
        rw [add_sub_add_left_eq_sub, ← sum_sub_distrib, sum_eq_single_of_mem i (mem_range.2 hi)]
        · rw [rp_zero hηpos le_rfl, mul_zero, sub_zero]
        · intro j _ hji
          rcases hji.lt_or_gt with h | h
          · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
            have h1 : ∀ x, i * δ ≤ x → rp η (j * δ) x = 1 := fun x hx =>
              rp_one hηpos (by nlinarith)
            rw [h1 y hy.1, h1 _ le_rfl, sub_self]
          · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
            rw [rp_zero hηpos (by nlinarith [hy.2]), rp_zero hηpos (by nlinarith), sub_self]
      rw [abs_sub_comm, hdiff, abs_of_nonneg (mul_nonneg (d_nn i) (by exact le_max_left _ _))]
      exact (mul_le_of_le_one_right (d_nn i) (rp_le_one _ _ _)).trans (d_le i)
  refine ⟨f, hadm, f0, ?_⟩
  have e : ∫ x in α..β, (f x - f 0) = ∑ j ∈ range N, d j * ∫ x in α..β, rp η (j * δ) x := by
    rw [f0]
    simp only [hf, add_sub_cancel_left]
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · exact fun j _ => (continuous_const.mul (rp_cont _ _)).intervalIntegrable _ _
  have rint : ∀ j : ℕ, β - clampTo α β (j * δ) - η ≤ ∫ x in α..β, rp η (j * δ) x := by
    intro j
    have h1 : clampTo α β (j * δ + η) ≤ clampTo α β (j * δ) + η := by
      unfold clampTo
      exact max_le (by linarith [le_max_left α (min β (j * δ))])
        (by linarith [min_sub_le β (j * δ) η hηpos.le, le_max_right α (min β (j * δ))])
    have h2 : clampTo α β (j * δ + η) ≤ β := max_le hαβ (min_le_left _ _)
    have h3 := integral_mono_on_of_le_Ioo h2 (intervalIntegrable_const (c := (1 : ℝ)))
      ((rp_cont η (j * δ)).intervalIntegrable (μ := MeasureTheory.volume) _ _) fun x hx =>
      (rp_one hηpos ((min_lt_iff.1 (max_lt_iff.1 hx.1).2).resolve_left hx.2.not_gt).le).ge
    have h4 := integral_mono_interval (μ := MeasureTheory.volume) (f := rp η (j * δ))
      (a := clampTo α β (j * δ + η)) (le_max_left _ _) h2 le_rfl
      (MeasureTheory.ae_of_all _ fun x => le_max_left _ _) ((rp_cont _ _).intervalIntegrable α β)
    simp at h3
    linarith
  have this := sum_le_sum fun j (_ : j ∈ range N) => mul_le_mul_of_nonneg_left (rint j) (d_nn j)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, dsum] at this
  have key : bnd α β δ N v K = mm N * β - ∑ j ∈ range N, d j * clampTo α β (j * δ) := by
    have h := sum_range_sub (fun i : ℕ => mm i * clampTo α β (i * δ)) N
    simp only [clamp_hi hαβ (hβa.trans haN), mm0, zero_mul, sub_zero] at h
    rw [← h, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [cellLen, hd, hmm]; ring
  have := mul_le_mul_of_nonneg_right (min_le_left _ _ : mm N ≤ K) hηpos.le
  rw [key, e]
  linarith

/-- A function with exact local variations `1, 1/2, 2` on the cells of `[0, 3]`. -/
noncomputable def fE (x : ℝ) : ℝ := max (min (2 * x - 1) (max (1 / 2 - x) (-x / 2))) (2 * x - 5)

lemma fE_bd {x : ℝ} (h0 : 0 ≤ x) : -1 ≤ fE x ∧ fE x ≤ max 0 (2 * x - 5) := by
  refine ⟨?_, max_le_max_right _ (min_le_iff.2 ((le_total x (1 / 2)).imp (fun h => by linarith)
    fun h => max_le (by linarith) (by linarith)))⟩
  rcases le_total x 2 with h | h
  · exact le_max_of_le_left (le_min (by linarith) (le_max_of_le_right (by linarith)))
  · exact le_max_of_le_right (by linarith)

end OMA.P_mo_448418_c2

open OMA.S_mo_448418_c2 OMA.P_mo_448418_c2 Set Finset intervalIntegral in
theorem OMA.solution : type_of% @OMA.S_mo_448418_c2.main :=
  by
  refine ⟨fun a δ M α β y₀ N v hδ hα hαβ hβa haN hv hy => ?_, ?_⟩
  · refine ⟨fun f hf h0 => by
        subst h0; exact ⟨bound_lo hδ hα hαβ hβa haN hf, bound_up hδ hα hαβ hβa haN hf⟩,
      ⟨?_, fun b hb => le_of_forall_pos_lt_add fun ε hε => ?_⟩,
      ⟨?_, fun b hb => le_of_forall_pos_lt_add fun ε hε => ?_⟩,
      ⟨?_, fun b hb => le_of_forall_pos_lt_add fun ε hε => ?_⟩⟩
    · rintro _ ⟨f, hf, rfl, rfl⟩
      exact bound_up hδ hα hαβ hβa haN hf
    · obtain ⟨f, hf, h0, hlt⟩ := construct hδ hαβ hβa haN hv hy ε hε
      linarith [hb ⟨f, hf, h0, rfl⟩]
    · rintro _ ⟨f, hf, rfl, rfl⟩
      exact bound_lo hδ hα hαβ hβa haN hf
    · obtain ⟨g, hg, h0, hlt⟩ := construct (M := M) (y₀ := -y₀) hδ hαβ hβa haN hv
        (by rwa [abs_neg]) ε hε
      have := hb ⟨_, adm_neg hg, by simp [h0], rfl⟩
      rw [int_neg] at this
      rw [sub_neg_eq_add] at hlt
      linarith
    · rintro _ ⟨f, hf, rfl⟩
      have := abs_le.1 (hf.2.1 0 ⟨le_rfl, by linarith⟩)
      exact abs_le.2
        ⟨(neg_le_neg (bnd_mono hδ (by linarith))).trans (bound_lo hδ hα hαβ hβa haN hf),
          (bound_up hδ hα hαβ hβa haN hf).trans (bnd_mono hδ (by linarith))⟩
    · obtain ⟨f, hf, h0, hlt⟩ := construct (M := M) (y₀ := -M) hδ hαβ hβa haN hv
        (abs_le.2 ⟨le_rfl, by linarith [abs_nonneg y₀]⟩) ε hε
      rw [sub_neg_eq_add, ← two_mul] at hlt
      linarith [hb ⟨f, hf, rfl⟩, le_abs_self (∫ x in α..β, (f x - f 0))]
  · have e : fE 0 = -1 ∧ fE 1 = -(1 / 2) ∧ fE 2 = -1 := by
      norm_num [fE, max_def, min_def]
    refine ⟨by norm_num [bnd, cellLen, clampTo, vEx, sum_range_succ, max_def, min_def],
      ⟨fE, by unfold fE; fun_prop, fun x hx => ?_, e.1, fun i hi => ?_⟩, fun f hc hM h0 hv => ?_⟩
    · have := fE_bd hx.1
      exact abs_le.2 ⟨this.1, this.2.trans (max_le zero_le_one (by linarith [hx.2]))⟩
    · interval_cases i <;> [apply locVar_eq (y₀ := 1 / 2); apply locVar_eq (y₀ := 2);
        apply locVar_eq (y₀ := 3)]
      all_goals first
        | intro y ⟨h1, h2⟩
          norm_num [vEx, e] at h1 h2 ⊢
          have := fE_bd (x := y) (by linarith)
          rw [abs_le]
          rcases max_cases 0 (2 * y - 5) with h | h <;> constructor <;> linarith [this.1, this.2]
        | norm_num [fE, vEx, max_def, min_def]
    · have v0 := hv 0 (by norm_num)
      have v1 := hv 1 (by norm_num)
      have v2 := hv 2 (by norm_num)
      norm_num [vEx] at v0 v1 v2
      have e01 := abs_le.1 ((le_locVar hc (x := 0) (δ := 1) (y := 1) (by norm_num)).trans_eq v0)
      have e12 := abs_le.1 ((le_locVar hc (x := 1) (δ := 1) (y := 2) (by norm_num)).trans_eq v1)
      have h2 : 2 ≤ |f 2| + 1 := v2.symm.trans_le (locVar_le zero_le_one fun y hy =>
        (abs_sub _ _).trans (add_le_add le_rfl (hM y ⟨by linarith [hy.1], by linarith [hy.2]⟩)))
      have f2 : f 2 ≤ -1 := by
        rcases le_abs.1 (show 1 ≤ |f 2| by linarith) with h | h <;> linarith [e01.1, e12.1]
      have hg : Continuous fun x => f x - f 0 := by fun_prop
      rw [← integral_add_adjacent_intervals (b := 2) (hg.intervalIntegrable 1 2)
        (hg.intervalIntegrable 2 3)]
      have I1 := int_le (C := 1) hg one_le_two fun x hx => by
        have := abs_le.1 ((le_locVar hc (x := 1) (δ := 1) (y := x)
          ⟨hx.1.le, by linarith [hx.2]⟩).trans_eq v1)
        linarith [e12.2]
      have I2 := int_le (C := 2) hg (show (2 : ℝ) ≤ 3 by norm_num) fun x hx => by
        linarith [(abs_le.1 (hM x ⟨by linarith [hx.1], hx.2.le⟩)).2]
      linarith
