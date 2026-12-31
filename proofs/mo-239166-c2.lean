import OMAStatements.S_mo_239166_c2
import Mathlib
namespace OMA.P_mo_239166_c2
open Filter Topology OMA.S_mo_239166_c2

def Fk (k : ℝ) : Filter (ℕ × ℝ) :=
  comap (fun p : ℕ × ℝ => p.1) atTop ⊓ comap (fun p : ℕ × ℝ => (p.1 : ℝ) * p.2) (𝓝 k)

lemma Fk_fst (k : ℝ) : Tendsto (fun p : ℕ × ℝ => p.1) (Fk k) atTop :=
  tendsto_comap.mono_left inf_le_left

lemma Fk_mul (k : ℝ) : Tendsto (fun p : ℕ × ℝ => (p.1 : ℝ) * p.2) (Fk k) (𝓝 k) :=
  tendsto_comap.mono_left inf_le_right

lemma tendsto_phi (k j : ℝ) : Tendsto (fun n : ℕ => ((n, k / (n + j)) : ℕ × ℝ)) atTop (Fk k) := by
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_id, tendsto_comap_iff.2 ?_⟩
  have h := (tendsto_natCast_div_add_atTop j).mul_const k
  rw [one_mul] at h
  exact h.congr fun n => by simp only [Function.comp_apply]; ring

instance (k : ℝ) : (Fk k).NeBot := (tendsto_phi k 0).neBot

lemma Fk_snd (k : ℝ) : Tendsto (fun p : ℕ × ℝ => p.2) (Fk k) (𝓝 0) := by
  refine ((Fk_mul k).div_atTop (tendsto_natCast_atTop_atTop.comp (Fk_fst k))).congr' ?_
  filter_upwards [(Fk_fst k).eventually_ne_atTop 0] with p hp
  simp [hp]

lemma Fk_pos {k : ℝ} (hk : 0 < k) : ∀ᶠ p in Fk k, 0 < p.2 :=
  ((Fk_mul k).eventually (lt_mem_nhds hk)).mono fun _ h => pos_of_mul_pos_right h (Nat.cast_nonneg _)

lemma riemann {ι : Type*} {l : Filter ι} {N : ι → ℕ} {η : ι → ℝ} {k : ℝ} (hk : 0 < k)
    (hη : Tendsto η l (𝓝 0)) (hηp : ∀ᶠ i in l, 0 < η i)
    (hNη : Tendsto (fun i => (N i : ℝ) * η i) l (𝓝 k)) {f : ℝ → ℂ} (hf : Continuous f) :
    Tendsto (fun i => (η i : ℂ) * ∑ m ∈ Finset.range (N i), f (η i * (m + 1 : ℕ))) l
      (𝓝 (∫ x in (0 : ℝ)..k, f x)) := by
  have hi : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b := fun a b => hf.intervalIntegrable a b
  refine (((intervalIntegral.continuous_primitive hi 0).tendsto k).comp hNη).congr_dist
    (Metric.tendsto_nhds.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (hf.continuousOn (s := Set.Icc 0 (k + 1))))
    (ε / (2 * (k + 1))) (by positivity)
  filter_upwards [hηp, hη.eventually (ge_mem_nhds hδ), hNη.eventually (gt_mem_nhds (lt_add_one k))]
    with i h1 h2 h3
  have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun m : ℕ => m * η i) (n := N i)
    fun _ _ => hi _ _
  simp only [Nat.cast_zero, zero_mul] at h
  rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm, Function.comp_apply, ← h,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun _ => ε / (2 * (k + 1)) * η i) fun m hm => ?_).trans_lt ?_
  · have hm' : ((m + 1 : ℕ) : ℝ) ≤ N i := by exact_mod_cast Finset.mem_range.1 hm
    have hd : ((m + 1 : ℕ) : ℝ) * η i - m * η i = η i := by push_cast; ring
    have h4 := intervalIntegral.integral_sub
      (intervalIntegrable_const (c := f (η i * (m + 1 : ℕ)))) (hi (m * η i) ((m + 1 : ℕ) * η i))
    rw [intervalIntegral.integral_const, hd, Complex.real_smul] at h4
    rw [← h4]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * (k + 1))) fun x hx => ?_).trans_eq
      (by rw [hd, abs_of_pos h1])
    rw [Set.uIoc_of_le (by linarith)] at hx
    have : 0 ≤ (m : ℝ) * η i := by positivity
    have : η i * (m + 1 : ℕ) ≤ k + 1 := by nlinarith
    rw [← dist_eq_norm]
    push_cast at hx hd this ⊢
    refine hu _ ⟨by positivity, this⟩ x ⟨by linarith [hx.1], by linarith [hx.2]⟩ ?_
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm]
    calc _ ≤ ε / (2 * (k + 1)) * (k + 1) := by gcongr
      _ < ε := by field_simp; linarith

lemma swap (a g : ℕ → ℂ) (n : ℕ) :
    ∑ r ∈ Finset.Icc 1 n, (∑ d ∈ r.divisors, a d) * g r
      = ∑' d : ℕ, a d * ∑ m ∈ Finset.range (n / d), g (d * (m + 1)) := by
  have key : ∀ d N : ℕ, ∑ m ∈ Finset.range (N / d), g (d * (m + 1))
      = ∑ r ∈ Finset.Icc 1 N, if d ∣ r then g r else 0 := by
    intro d N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ← ih, Nat.succ_div]
      split_ifs with h
      · rw [Finset.sum_range_succ, ← Nat.succ_div_of_dvd h, Nat.mul_div_cancel' h]
      · simp
  have mem : ∀ r ∈ Finset.Icc 1 n, ∀ d, d ∣ r → d ∈ Finset.Icc 1 n := fun r hr d h => by
    rw [Finset.mem_Icc] at hr ⊢
    exact ⟨Nat.pos_of_dvd_of_pos h hr.1, (Nat.le_of_dvd hr.1 h).trans hr.2⟩
  rw [tsum_eq_sum (s := Finset.Icc 1 n) fun d hd => by
    rw [key, Finset.sum_eq_zero fun r hr => if_neg fun h => hd (mem r hr d h), mul_zero]]
  simp_rw [key, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [← Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr (Finset.ext fun d => ?_) fun _ _ => rfl
  have : r ≠ 0 := by simp at hr; omega
  rw [Nat.mem_divisors, Finset.mem_filter]
  exact ⟨fun h => ⟨mem r hr d h.1, h.1⟩, fun h => ⟨h.2, this⟩⟩

lemma inner_cont {a : ℕ → ℂ} (ha : Summable (fun r : ℕ => ‖a r / r‖)) {f : ℝ → ℂ}
    (hf : Continuous f) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun p : ℕ × ℝ => ∑ r ∈ Finset.Icc 1 p.1, (∑ d ∈ r.divisors, a d) * f (p.2 * r) * p.2)
      (Fk k) (𝓝 ((∫ x in (0 : ℝ)..k, f x) * ∑' r : ℕ, a r / r)) := by
  have h1 : ∀ p : ℕ × ℝ,
      ∑ r ∈ Finset.Icc 1 p.1, (∑ d ∈ r.divisors, a d) * f (p.2 * r) * p.2
      = ∑' d : ℕ, a d / d * ((d * p.2 : ℝ) * ∑ m ∈ Finset.range (p.1 / d), f (d * p.2 * (m + 1 : ℕ))) := by
    intro p
    rw [← Finset.sum_mul, swap a fun r => f (p.2 * r), ← tsum_mul_right]
    refine tsum_congr fun d => ?_
    rcases d.eq_zero_or_pos with rfl | h
    · simp
    have : (d : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    simp only [show ∀ m : ℕ, p.2 * ((d * (m + 1) : ℕ) : ℝ) = d * p.2 * (m + 1 : ℕ) from
      fun _ => by push_cast; ring]
    push_cast
    field_simp
  simp_rw [h1]
  rw [mul_comm (∫ x in (0 : ℝ)..k, f x), ← tsum_mul_right]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuousOn (s := Set.Icc 0 (k + 1)))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, by linarith⟩)
  refine tendsto_tsum_of_dominated_convergence (bound := fun d : ℕ => ‖a d / d‖ * (M * (k + 1)))
    (ha.mul_right _) (fun d => ?_) ?_
  · rcases d.eq_zero_or_pos with rfl | h
    · simp
    refine (riemann (N := fun p : ℕ × ℝ => p.1 / d) (η := fun p : ℕ × ℝ => d * p.2) hk
      (by simpa using (Fk_snd k).const_mul (d : ℝ)) ((Fk_pos hk).mono fun p hp => by positivity)
      ?_ hf).const_mul _
    have := ((tendsto_nat_floor_mul_div_atTop (a := (d : ℝ)⁻¹) (by positivity)).comp
      (tendsto_natCast_atTop_atTop.comp (Fk_fst k))).mul ((Fk_mul k).const_mul (d : ℝ))
    rw [inv_mul_cancel_left₀ (by positivity)] at this
    refine this.congr' ?_
    filter_upwards [(Fk_fst k).eventually_ne_atTop 0] with p hp
    have : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
    simp [inv_mul_eq_div, Nat.floor_div_eq_div]
    field_simp
  · filter_upwards [Fk_pos hk, (Fk_mul k).eventually (gt_mem_nhds (lt_add_one k))] with p h1 h2 d
    have hle : ((p.1 / d : ℕ) : ℝ) * (d * p.2) ≤ k + 1 := by
      have : ((p.1 / d : ℕ) : ℝ) * d ≤ p.1 := by exact_mod_cast Nat.div_mul_le_self p.1 d
      nlinarith
    have hS : ‖∑ m ∈ Finset.range (p.1 / d), f (d * p.2 * (m + 1 : ℕ))‖ ≤ (p.1 / d : ℕ) * M := by
      refine (norm_sum_le_of_le _ (n := fun _ => M) fun m hm => hM _ ⟨by positivity, ?_⟩).trans_eq (by simp)
      have : ((m + 1 : ℕ) : ℝ) ≤ (p.1 / d : ℕ) := by exact_mod_cast Finset.mem_range.1 hm
      exact le_trans (by rw [mul_comm]; gcongr) hle
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ d * p.2)]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hS (by positivity)).trans ?_) (norm_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hle hM0]

/-! ### the counterexample -/

noncomputable def gg (n : ℕ) : C(OnePoint ℕ, ℂ) →L[ℂ] ℂ :=
  (1 / (n : ℂ)) • ∑ d ∈ n.divisors, (d : ℂ) •
    (ContinuousMap.evalCLM ℂ (d : OnePoint ℕ) - ContinuousMap.evalCLM ℂ ((d - 1 : ℕ) : OnePoint ℕ))

lemma gg_apply (n : ℕ) (u : C(OnePoint ℕ, ℂ)) :
    gg n u = (∑ d ∈ n.divisors, (d : ℂ) * (u d - u (d - 1 : ℕ))) / n := by
  simp [gg]
  ring

noncomputable def ind (n : ℕ) : C(OnePoint ℕ, ℂ) :=
  OnePoint.continuousMapMkNat (fun d => if d ∈ n.divisors then 1 else 0) 0 <|
    tendsto_const_nhds.congr' <| (eventually_gt_atTop n).mono fun _ h =>
      (if_neg fun hd => h.not_ge (Nat.divisor_le hd)).symm

lemma ind_apply (n d : ℕ) : ind n d = if d ∈ n.divisors then 1 else 0 := rfl

lemma unbounded (C : ℝ) : ∃ n : ℕ, Odd n ∧ C < ∑ d ∈ n.divisors, (1 / d : ℝ) := by
  obtain ⟨m, hm⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
    (2 * C)).exists
  have hodd : Odd (∏ i ∈ Finset.range m, (2 * i + 1)) :=
    Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one fun i _ => odd_two_mul_add_one i
  refine ⟨_, hodd, ?_⟩
  have h1 : ∑ i ∈ Finset.range m, (1 / ((2 * i + 1 : ℕ) : ℝ))
      ≤ ∑ d ∈ (∏ i ∈ Finset.range m, (2 * i + 1)).divisors, (1 / d : ℝ) := by
    rw [← Finset.sum_image (s := Finset.range m) (g := fun i => 2 * i + 1)
      (f := fun d : ℕ => (1 / d : ℝ)) (by intro x _ y _ h; simpa using h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 fun i hi =>
      Nat.mem_divisors.2 ⟨Finset.dvd_prod_of_mem _ hi, hodd.pos.ne'⟩) fun _ _ _ => by positivity
  have h2 : ∑ i ∈ Finset.range m, 1 / ((i : ℝ) + 1)
      ≤ ∑ i ∈ Finset.range m, 2 * (1 / ((2 * i + 1 : ℕ) : ℝ)) := Finset.sum_le_sum fun i _ => by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    linarith
  rw [← Finset.mul_sum] at h2
  linarith

lemma exists_bad : ∃ u : C(OnePoint ℕ, ℂ), ¬ Tendsto (fun n => gg n u) atTop (𝓝 0) := by
  by_contra! hcon
  obtain ⟨C, hC⟩ := banach_steinhaus (g := gg) fun u => by
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (hcon u)).exists_norm_le
    exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
  obtain ⟨n, hn, h⟩ := unbounded C
  have h1 := (gg n).le_of_opNorm_le_of_le (hC n) (b := 1) (x := ind n)
    ((ContinuousMap.norm_le _ zero_le_one).2 fun x => by
      induction x using OnePoint.rec with
      | infty => simp [show ind n OnePoint.infty = 0 from rfl]
      | coe d => rw [ind_apply]; split_ifs <;> simp)
  have h2 : gg n (ind n) = ((∑ d ∈ n.divisors, (1 / d : ℝ) : ℝ) : ℂ) := by
    have h3 : ∑ d ∈ n.divisors, (d : ℂ) * (ind n d - ind n (d - 1 : ℕ))
        = ∑ d ∈ n.divisors, (d : ℂ) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have h4 : d - 1 ∉ n.divisors := fun h => by
        have ⟨x, hx⟩ := hn.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
        have ⟨y, hy⟩ := hn.of_dvd_nat (Nat.dvd_of_mem_divisors h)
        omega
      simp [ind_apply, hd, h4]
    rw [gg_apply, h3, Finset.sum_div, Complex.ofReal_sum,
      ← Nat.sum_div_divisors n fun d => ((1 / d : ℝ) : ℂ)]
    refine Finset.sum_congr rfl fun d hd => ?_
    have : (d : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    simp [Nat.cast_div (Nat.dvd_of_mem_divisors hd) this]
  rw [h2, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
  linarith

lemma div_tendsto {c : ℕ → ℂ} {f : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (hfk : f k ≠ 0) {I : ℂ}
    (h : Tendsto (fun p : ℕ × ℝ => ∑ r ∈ Finset.Icc 1 p.1, c r * f (p.2 * r) * p.2) (Fk k) (𝓝 I)) :
    Tendsto (fun n : ℕ => c n / n) atTop (𝓝 0) := by
  have h1 := ((h.comp ((tendsto_phi k 0).comp (tendsto_add_atTop_nat 1))).sub
    (h.comp (tendsto_phi k 1))).div_const (f k * k)
  rw [sub_self, zero_div] at h1
  refine (tendsto_add_atTop_iff_nat 1).1 (h1.congr fun n => ?_)
  have : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  simp [Finset.sum_Icc_succ_top, div_mul_cancel₀ _ this]
  field_simp

lemma part1 (a : ℕ → ℂ) (f : ℝ → ℂ) (C : ℂ) (hf : HasImproperIntegral f C)
    (ha : Summable (fun r : ℕ => ‖a r / r‖)) :
    IteratedLimit (divisorSum a) f (C * ∑' r : ℕ, a r / r) := by
  refine ⟨fun k => (∫ x in (0 : ℝ)..k, f x) * ∑' r : ℕ, a r / r, fun k hk => ?_,
    hf.2.mul_const _⟩
  have h := inner_cont ha (hf.1.comp_continuous (f := fun x : ℝ => max x 0) (by fun_prop)
    fun x => le_max_right x 0) hk
  rw [intervalIntegral.integral_congr (g := f) fun x hx => ?_] at h
  · refine h.congr' ((Fk_pos hk).mono fun p hp => Finset.sum_congr rfl fun r _ => ?_)
    simp only [Function.comp_apply, max_eq_left (mul_nonneg hp.le (Nat.cast_nonneg r))]
    rfl
  · rw [Set.uIcc_of_le hk.le] at hx
    exact congrArg f (max_eq_left hx.1)

lemma part2 : ∃ a : ℕ → ℂ,
      (∃ A : ℂ, Tendsto (fun n : ℕ => ∑ r ∈ Finset.Icc 1 n, a r / r) atTop (𝓝 A)) ∧
      ∀ f : ℝ → ℂ, ContinuousOn f (Set.Ici 0) → ∀ k > 0, f k ≠ 0 →
        ¬ ∃ I : ℂ, InnerLimit (divisorSum a) f k I := by
  obtain ⟨u, hu⟩ := exists_bad
  refine ⟨fun d => d * (u d - u (d - 1 : ℕ)), ⟨_,
    (((OnePoint.continuous_iff_from_nat u).1 (map_continuous u)).sub_const (u (0 : ℕ))).congr fun n => ?_⟩, ?_⟩
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ← ih, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 n.succ_ne_zero)]
      simp
  · rintro f _ k hk hfk ⟨I, hI⟩
    refine hu ((div_tendsto hk hfk hI).congr fun n => ?_)
    rw [gg_apply]; rfl

lemma uniq {c : ℕ → ℂ} {f : ℝ → ℂ} {L L' : ℂ} (h : IteratedLimit c f L)
    (h' : IteratedLimit c f L') : L = L' := by
  obtain ⟨I, h1, h2⟩ := h
  obtain ⟨J, h3, h4⟩ := h'
  exact tendsto_nhds_unique (h2.congr' <| (eventually_gt_atTop 0).mono fun k hk =>
    tendsto_nhds_unique (l := Fk k) (h1 k hk) (h3 k hk)) h4

lemma part3 (a : ℕ → ℂ) (f : ℝ → ℂ) (C : ℂ) (hf : HasImproperIntegral f C) (s : ℂ)
    (hs : LSeriesSummable a s) :
    IteratedLimit (divisorSum fun r => a r * (r : ℂ) ^ (1 - s)) f (C * LSeries a s) := by
  have key : (fun r : ℕ => a r * (r : ℂ) ^ (1 - s) / r) = LSeries.term a s := by
    funext r
    rcases eq_or_ne r 0 with rfl | h
    · simp
    rw [LSeries.term_of_ne_zero h, Complex.cpow_sub _ _ (Nat.cast_ne_zero.2 h), Complex.cpow_one]
    field_simp
  have h : Summable fun r : ℕ => a r * (r : ℂ) ^ (1 - s) / r := key ▸ hs
  rw [LSeries, ← key]
  exact part1 _ f C hf h.norm

end OMA.P_mo_239166_c2

open OMA.P_mo_239166_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_239166_c2.main := by
  refine ⟨part1, part2, fun a f C σ hf hs => ⟨fun s h => part3 a f C hf s (hs s h), fun hC U _ _ => ?_⟩⟩
  constructor
  · rintro ⟨F, hF, h⟩
    refine ⟨fun s => C⁻¹ * F s, fun s hsU => analyticAt_const.mul (hF s hsU), fun s h1 => ?_⟩
    simp [uniq (h s h1) (part3 a f C hf s (hs s h1)), hC]
  · rintro ⟨G, hG, h⟩
    refine ⟨fun s => C * G s, fun s hsU => analyticAt_const.mul (hG s hsU), fun s h1 => ?_⟩
    simp only [h s h1]
    exact part3 a f C hf s (hs s h1)
