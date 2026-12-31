import OMAStatements.S_mo_250339_c2

namespace OMA.P_mo_250339_c2

open Filter Topology OMA.S_mo_250339_c2

lemma geom_tail_bound {a b : ℝ} (ha : 0 < a) (hb : 1 < b) {N : ℕ} (hN : a < b ^ (2 ^ N)) :
    let s : ℕ → ℝ := fun i => a ^ i * (1 / b) ^ (2 ^ i)
    let r : ℝ := a / b ^ (2 ^ N)
    0 < r ∧ r < 1 ∧
      ∀ k : ℕ, s (N + k) ≤ s N * r ^ k := by
  intro s r
  have hbN_pos : 0 < b ^ (2 ^ N) := pow_pos (by linarith) _
  have hr_pos : 0 < r := div_pos ha hbN_pos
  have hr_lt : r < 1 := (div_lt_one hbN_pos).mpr hN
  refine ⟨hr_pos, hr_lt, ?_⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : s (N + (k + 1)) = s (N + k) * (a / b ^ (2 ^ (N + k))) := by
      dsimp only [s]
      rw [show N + (k + 1) = (N + k) + 1 by omega, pow_succ, pow_succ]
      simp only [one_div, inv_pow]
      have hpow : b ^ (2 ^ (N + k) * 2) = b ^ (2 ^ (N + k)) * b ^ (2 ^ (N + k)) := by
        rw [show 2 ^ (N + k) * 2 = 2 ^ (N + k) + 2 ^ (N + k) by omega, pow_add]
      rw [hpow]
      have hnz : b ^ (2 ^ (N + k)) ≠ 0 := (pow_pos (by linarith) _).ne'
      field_simp [hnz]
    have hratio : a / b ^ (2 ^ (N + k)) ≤ r := by
      dsimp only [r]
      refine div_le_div_of_nonneg_left ha.le hbN_pos ?_
      exact pow_le_pow_right₀ hb.le (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right N k))
    have hsnn : 0 ≤ s (N + k) := by dsimp only [s]; positivity
    calc s (N + (k + 1))
        = s (N + k) * (a / b ^ (2 ^ (N + k))) := hstep
      _ ≤ s (N + k) * r := mul_le_mul_of_nonneg_left hratio hsnn
      _ ≤ (s N * r ^ k) * r := mul_le_mul_of_nonneg_right ih hr_pos.le
      _ = s N * r ^ (k + 1) := by rw [pow_succ, mul_assoc]

lemma exists_cutoff {a b : ℝ} (hb : 1 < b) : ∃ N : ℕ, a < b ^ (2 ^ N) := by
  have ht1 : Tendsto (fun n : ℕ => b ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hb
  have ht2 : Tendsto (fun N : ℕ => (2 ^ N : ℕ)) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℕ))
  have ht : Tendsto (fun N : ℕ => b ^ (2 ^ N)) atTop atTop := ht1.comp ht2
  exact (ht.eventually_gt_atTop a).exists

lemma summable_real_of_one_lt {a b : ℝ} (ha : 0 < a) (hb : 1 < b) :
    Summable (fun i : ℕ => a ^ i * (1 / b) ^ (2 ^ i)) := by
  obtain ⟨N, hN⟩ := exists_cutoff (a := a) hb
  obtain ⟨hr0, hr1, hbd⟩ := geom_tail_bound ha hb hN
  have hgeom : Summable (fun k : ℕ => (a ^ N * (1 / b) ^ (2 ^ N)) * (a / b ^ (2 ^ N)) ^ k) := by
    exact (summable_geometric_of_lt_one hr0.le hr1).mul_left _
  have htail : Summable (fun k : ℕ => a ^ (N + k) * (1 / b) ^ (2 ^ (N + k))) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hbd hgeom
  rw [← summable_nat_add_iff N]
  simpa [add_comm] using htail

lemma summable_complex_lacunary {a : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => (a : ℂ) ^ n * z ^ (2 ^ n)) := by
  by_cases ha0 : a = 0
  · subst ha0
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have : n ≠ 0 := Finset.notMem_singleton.mp hn
    simp [this]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    by_cases hz0 : z = 0
    · subst hz0
      refine summable_of_ne_finset_zero (s := ∅) fun n _ => ?_
      simp
    · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hreal : Summable (fun n : ℕ => a ^ n * (1 / (‖z‖⁻¹)) ^ (2 ^ n)) :=
        summable_real_of_one_lt ha_pos (one_lt_inv₀ hzn |>.mpr hz)
      refine Summable.of_norm ?_
      refine hreal.congr fun n => ?_
      simp [norm_pow, abs_of_nonneg ha]

lemma lacunary_func_eq {a : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : ‖z‖ < 1) :
    lacunary a z = z + (a : ℂ) * lacunary a (z ^ 2) := by
  have hs := summable_complex_lacunary ha hz
  unfold lacunary
  rw [hs.tsum_eq_zero_add]
  congr 1
  · simp
  · rw [← tsum_mul_left]
    congr 1
    funext n
    rw [pow_succ', pow_succ', pow_mul]
    ring

lemma lacunary_radial_blowup {a : ℝ} (ha : 1 ≤ a) {ζ : ℂ} {k : ℕ} (hζ : ζ ^ (2 ^ k) = 1) :
    Tendsto (fun r : ℝ => ‖lacunary a ((r : ℂ) * ζ)‖) (𝓝[<] 1) atTop := by
  have hζ_norm : ‖ζ‖ = 1 := by
    have h1 : ‖ζ‖ ^ (2 ^ k) = 1 := by rw [← norm_pow, hζ, norm_one]
    have hpos : 2 ^ k ≠ 0 := by positivity
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_one₀ (norm_nonneg ζ) hlt hpos).ne h1
    · exact (one_lt_pow₀ hgt hpos).ne' h1
  rw [tendsto_atTop]
  intro M
  let K : ℝ := ∑ n ∈ Finset.range k, a ^ n
  let L : ℕ := Nat.ceil (2 * (max M 0 + K)) + 1
  have hpow_cont : Tendsto (fun r : ℝ => r ^ (2 ^ (k + L))) (𝓝[<] 1) (𝓝 1) := by
    have := (continuous_pow (2 ^ (k + L)) : Continuous fun r : ℝ => r ^ (2 ^ (k + L))).tendsto (1 : ℝ)
    simpa using this.mono_left nhdsWithin_le_nhds
  have hev_lb : ∀ᶠ r : ℝ in 𝓝[<] 1, (1 / 2 : ℝ) < r ^ (2 ^ (k + L)) :=
    hpow_cont.eventually (Ioi_mem_nhds (by norm_num))
  have hev_pos : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r :=
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hev_lb, hev_pos, self_mem_nhdsWithin] with r hr_lb hr0 hr1
  have hrz_norm : ‖(r : ℂ) * ζ‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, hζ_norm, mul_one]
  have hrz_lt : ‖(r : ℂ) * ζ‖ < 1 := by rwa [hrz_norm]
  have hs := summable_complex_lacunary (by linarith : 0 ≤ a) hrz_lt
  have hsplit : lacunary a ((r : ℂ) * ζ) =
      (∑ n ∈ Finset.range k, (a : ℂ) ^ n * ((r : ℂ) * ζ) ^ (2 ^ n)) +
      ∑' n : ℕ, (a : ℂ) ^ (n + k) * ((r : ℂ) * ζ) ^ (2 ^ (n + k)) := by
    unfold lacunary
    exact (hs.sum_add_tsum_nat_add k).symm
  have hhead_le : ‖∑ n ∈ Finset.range k, (a : ℂ) ^ n * ((r : ℂ) * ζ) ^ (2 ^ n)‖ ≤ K := by
    calc ‖∑ n ∈ Finset.range k, (a : ℂ) ^ n * ((r : ℂ) * ζ) ^ (2 ^ n)‖
        ≤ ∑ n ∈ Finset.range k, ‖(a : ℂ) ^ n * ((r : ℂ) * ζ) ^ (2 ^ n)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range k, a ^ n := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (by linarith : 0 ≤ a), hrz_norm]
          have : r ^ (2 ^ n) ≤ 1 := pow_le_one₀ hr0.le hr1.le
          exact mul_le_of_le_one_right (pow_nonneg (by linarith) _) this
  have htail_eq : ∑' n : ℕ, (a : ℂ) ^ (n + k) * ((r : ℂ) * ζ) ^ (2 ^ (n + k)) =
      ((∑' n : ℕ, a ^ (n + k) * r ^ (2 ^ (n + k))) : ℝ) := by
    rw [Complex.ofReal_tsum]
    congr 1; funext n
    rw [mul_pow, show 2 ^ (n + k) = 2 ^ k * 2 ^ n by rw [pow_add, mul_comm], pow_mul ζ, hζ, one_pow, mul_one]
    push_cast; rfl
  have htail_summ : Summable (fun n : ℕ => a ^ (n + k) * r ^ (2 ^ (n + k))) := by
    have := summable_real_of_one_lt (by linarith : 0 < a) (one_lt_inv₀ hr0 |>.mpr hr1)
    rw [← summable_nat_add_iff k] at this
    refine this.congr fun n => ?_
    simp
  have htail_ge : (L : ℝ) * (1 / 2) ≤ ∑' n : ℕ, a ^ (n + k) * r ^ (2 ^ (n + k)) := by
    have h1 := htail_summ.sum_le_tsum (Finset.range L) (fun n _ => by positivity)
    have h2 : (L : ℝ) * (1 / 2) ≤ ∑ n ∈ Finset.range L, a ^ (n + k) * r ^ (2 ^ (n + k)) := by
      have hterm : ∀ n ∈ Finset.range L, (1 / 2 : ℝ) ≤ a ^ (n + k) * r ^ (2 ^ (n + k)) := by
        intro n hn
        have hnL : n + k ≤ k + L := by have := Finset.mem_range.mp hn; omega
        have hpow_le : r ^ (2 ^ (k + L)) ≤ r ^ (2 ^ (n + k)) :=
          pow_le_pow_of_le_one hr0.le hr1.le (Nat.pow_le_pow_right (by norm_num) hnL)
        have ha_ge : 1 ≤ a ^ (n + k) := one_le_pow₀ ha
        calc (1 / 2 : ℝ) ≤ r ^ (2 ^ (k + L)) := hr_lb.le
          _ ≤ r ^ (2 ^ (n + k)) := hpow_le
          _ = 1 * r ^ (2 ^ (n + k)) := (one_mul _).symm
          _ ≤ a ^ (n + k) * r ^ (2 ^ (n + k)) := mul_le_mul_of_nonneg_right ha_ge (pow_nonneg hr0.le _)
      have hsum := Finset.sum_le_sum hterm
      simpa [mul_comm] using hsum
    exact h2.trans h1
  have htail_norm : (L : ℝ) * (1 / 2) ≤
      ‖∑' n : ℕ, (a : ℂ) ^ (n + k) * ((r : ℂ) * ζ) ^ (2 ^ (n + k))‖ := by
    rw [htail_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact htail_ge
  have hM_le : M + K ≤ (L : ℝ) * (1 / 2) := by
    have hceil : 2 * (max M 0 + K) ≤ (Nat.ceil (2 * (max M 0 + K)) : ℝ) := Nat.le_ceil _
    have hL_eq : (L : ℝ) = (Nat.ceil (2 * (max M 0 + K)) : ℝ) + 1 := by dsimp [L]; push_cast; ring
    linarith [le_max_left M 0]
  rw [hsplit]
  have htri : ‖∑' n : ℕ, (a : ℂ) ^ (n + k) * ((r : ℂ) * ζ) ^ (2 ^ (n + k))‖ -
      ‖∑ n ∈ Finset.range k, (a : ℂ) ^ n * ((r : ℂ) * ζ) ^ (2 ^ n)‖ ≤
      ‖(∑ n ∈ Finset.range k, (a : ℂ) ^ n * ((r : ℂ) * ζ) ^ (2 ^ n)) +
        ∑' n : ℕ, (a : ℂ) ^ (n + k) * ((r : ℂ) * ζ) ^ (2 ^ (n + k))‖ := by
    have := norm_add_le
      ((∑ n ∈ Finset.range k, (a : ℂ) ^ n * ((r : ℂ) * ζ) ^ (2 ^ n)) +
        ∑' n : ℕ, (a : ℂ) ^ (n + k) * ((r : ℂ) * ζ) ^ (2 ^ (n + k)))
      (-(∑ n ∈ Finset.range k, (a : ℂ) ^ n * ((r : ℂ) * ζ) ^ (2 ^ n)))
    rw [show (∑ n ∈ Finset.range k, (a : ℂ) ^ n * ((r : ℂ) * ζ) ^ (2 ^ n)) +
          (∑' n : ℕ, (a : ℂ) ^ (n + k) * ((r : ℂ) * ζ) ^ (2 ^ (n + k))) +
          -(∑ n ∈ Finset.range k, (a : ℂ) ^ n * ((r : ℂ) * ζ) ^ (2 ^ n)) =
          ∑' n : ℕ, (a : ℂ) ^ (n + k) * ((r : ℂ) * ζ) ^ (2 ^ (n + k)) by ring, norm_neg] at this
    linarith
  linarith

end OMA.P_mo_250339_c2

theorem OMA.solution : type_of% @OMA.S_mo_250339_c2.main := by
  open Filter Topology OMA.S_mo_250339_c2 OMA.P_mo_250339_c2 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Clause 1: exact summability iff 1 < b
    intro a b ha hb
    constructor
    · intro hs
      by_contra hnb
      have hb1 : b ≤ 1 := le_of_not_gt hnb
      have ht := hs.tendsto_atTop_zero
      have hge1 : ∀ i : ℕ, 1 ≤ a ^ i * (1 / b) ^ (2 ^ i) := fun i =>
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha.le) (one_le_pow₀ ((one_le_div hb).mpr hb1))
      have hev := ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
      obtain ⟨i, hi⟩ := hev.exists
      linarith [hge1 i, show a ^ i * (1 / b) ^ (2 ^ i) < 1 from hi]
    · exact summable_real_of_one_lt (by linarith)
  · -- Clause 2: sharp geometric tail bounds
    intro a b ha hb s
    have hs : Summable s := summable_real_of_one_lt (by linarith) hb
    refine ⟨?_, ?_⟩
    · intro N hN r
      obtain ⟨hr0, hr1, hbd⟩ := geom_tail_bound (by linarith) hb hN
      have hsplit : ∑' i, s i = (∑ i ∈ Finset.range N, s i) + ∑' k : ℕ, s (k + N) :=
        (hs.sum_add_tsum_nat_add N).symm
      have htail_s : Summable (fun k : ℕ => s (k + N)) := (summable_nat_add_iff N).mpr hs
      have hlb : s N ≤ ∑' k : ℕ, s (k + N) := by
        simpa using htail_s.le_tsum 0 (fun k _ => by dsimp only [s]; positivity)
      have hgeom : Summable (fun k : ℕ => s N * r ^ k) :=
        (summable_geometric_of_lt_one hr0.le hr1).mul_left (s N)
      have hub : ∑' k : ℕ, s (k + N) ≤ s N / (1 - r) := by
        calc ∑' k : ℕ, s (k + N)
            ≤ ∑' k : ℕ, s N * r ^ k :=
              htail_s.tsum_le_tsum (fun k => by rw [add_comm]; exact hbd k) hgeom
          _ = s N * ∑' k : ℕ, r ^ k := tsum_mul_left
          _ = s N * (1 - r)⁻¹ := by rw [tsum_geometric_of_lt_one hr0.le hr1]
          _ = s N / (1 - r) := by rw [div_eq_mul_inv]
      refine ⟨hr0, hr1, ?_, ?_⟩
      · rw [hsplit]; exact add_le_add le_rfl hlb
      · rw [hsplit]; exact add_le_add le_rfl hub
    · intro ε hε
      obtain ⟨N₀, hN₀⟩ := exists_cutoff (a := a) hb
      obtain ⟨hr0, hr1, hbd⟩ := geom_tail_bound (by linarith) hb hN₀
      have ht_tail : Tendsto (fun N : ℕ => (∑' i, s i) - ∑ i ∈ Finset.range N, s i) atTop (𝓝 0) := by
        have := (tendsto_const_nhds (x := ∑' i, s i)).sub hs.hasSum.tendsto_sum_nat
        simpa using this
      have h1 : ∀ᶠ N : ℕ in atTop, N₀ ≤ N := eventually_ge_atTop N₀
      have h2 : ∀ᶠ N : ℕ in atTop, (∑' i, s i) - ∑ i ∈ Finset.range N, s i < ε :=
        ht_tail.eventually (Iio_mem_nhds hε)
      obtain ⟨N, hNN₀, hlt⟩ := (h1.and h2).exists
      refine ⟨N, ?_, hlt⟩
      exact lt_of_lt_of_le hN₀ (pow_le_pow_right₀ hb.le (Nat.pow_le_pow_right (by norm_num) hNN₀))
  · -- Clause 3: N = 0 corollary for 1 < a < b
    intro a b ha hab
    have hb : 1 < b := ha.trans hab
    have hs : Summable (fun i : ℕ => a ^ i * (1 / b) ^ (2 ^ i)) := summable_real_of_one_lt (by linarith) hb
    have hN0 : a < b ^ (2 ^ 0) := by simpa using hab
    obtain ⟨hr0, hr1, hbd⟩ := geom_tail_bound (by linarith) hb hN0
    have hlb : 1 / b ≤ ∑' i : ℕ, a ^ i * (1 / b) ^ (2 ^ i) := by
      have := hs.le_tsum 0 (fun i _ => by positivity)
      simpa using this
    have hr0' : 0 < a / b := by simpa using hr0
    have hr1' : a / b < 1 := by simpa using hr1
    have hgeom : Summable (fun k : ℕ => (1 / b) * (a / b) ^ k) :=
      (summable_geometric_of_lt_one hr0'.le hr1').mul_left (1 / b)
    have hub : (∑' i : ℕ, a ^ i * (1 / b) ^ (2 ^ i)) ≤ 1 / (b - a) := by
      calc ∑' i : ℕ, a ^ i * (1 / b) ^ (2 ^ i)
          ≤ ∑' i : ℕ, (1 / b) * (a / b) ^ i :=
            hs.tsum_le_tsum (fun k => by simpa using hbd k) hgeom
        _ = (1 / b) * (1 - a / b)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hr0'.le hr1']
        _ = 1 / (b - a) := by
            have hbz : b ≠ 0 := by linarith
            have hbaz : b - a ≠ 0 := by linarith
            field_simp [hbz, hbaz]
    exact ⟨hlb, hub⟩
  · -- Clause 4: complex lacunary series & natural boundary
    intro a ha
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      exact ⟨summable_complex_lacunary (by linarith) hz, lacunary_func_eq (by linarith) hz⟩
    · intro ζ ⟨k, hζ⟩
      exact lacunary_radial_blowup ha hζ
    · intro θ₀ δ hδ ⟨F, hagree, hcont⟩
      -- Pick a dyadic rational m / 2^k with 2 * π * m / 2^k ∈ (θ₀ - δ, θ₀ + δ)
      obtain ⟨k, hk⟩ := exists_nat_gt (2 * Real.pi / δ)
      have h2k_gt : 2 * Real.pi / δ < (2 ^ k : ℝ) := by
        have : (k : ℝ) < (2 ^ k : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
        linarith
      have hstep_pos : 0 < 2 * Real.pi / (2 ^ k : ℝ) := by positivity
      have hstep_lt : 2 * Real.pi / (2 ^ k : ℝ) < δ := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 ^ k : ℝ))]
        have := (div_lt_iff₀ hδ).mp h2k_gt
        linarith
      let t : ℝ := θ₀ * (2 ^ k : ℝ) / (2 * Real.pi)
      let m : ℤ := ⌊t⌋ + 1
      let θ : ℝ := 2 * Real.pi * (m : ℝ) / (2 ^ k : ℝ)
      have hθ_in : |θ - θ₀| < δ := by
        have hfl1 : (m : ℝ) - 1 ≤ t := by dsimp [m]; push_cast; linarith [Int.floor_le t]
        have hfl2 : t < (m : ℝ) := by dsimp [m]; push_cast; linarith [Int.lt_floor_add_one t]
        have hlo : θ₀ < θ := by
          have hpos : 0 < 2 * Real.pi / (2 ^ k : ℝ) := by positivity
          have ht0 : θ₀ = t * (2 * Real.pi / (2 ^ k : ℝ)) := by
            dsimp [t]; field_simp [Real.pi_ne_zero, (by positivity : (2 ^ k : ℝ) ≠ 0)]
          have hθ_eq : θ = (m : ℝ) * (2 * Real.pi / (2 ^ k : ℝ)) := by dsimp [θ]; ring
          rw [ht0, hθ_eq]
          exact mul_lt_mul_of_pos_right hfl2 hpos
        have hhi : θ ≤ θ₀ + 2 * Real.pi / (2 ^ k : ℝ) := by
          have : θ₀ = t * (2 * Real.pi / (2 ^ k : ℝ)) := by
            dsimp [t]; field_simp [Real.pi_ne_zero, (by positivity : (2 ^ k : ℝ) ≠ 0)]
          have : θ = (m : ℝ) * (2 * Real.pi / (2 ^ k : ℝ)) := by dsimp [θ]; ring
          nlinarith
        rw [abs_lt]; constructor <;> linarith
      let ζ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
      have hζ_root : ζ ^ (2 ^ k) = 1 := by
        dsimp [ζ]
        rw [← Complex.exp_nat_mul]
        have heq : (2 ^ k : ℕ) * (Complex.I * (θ : ℂ)) = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          dsimp [θ]; push_cast
          have h2kc : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
          field_simp [h2kc]
        rw [heq]
        exact Complex.exp_int_mul_two_pi_mul_I m
      have hblow := lacunary_radial_blowup ha hζ_root
      have hlim_F : Tendsto (fun r : ℝ => ‖F ((r : ℂ) * ζ)‖) (𝓝[<] 1) (𝓝 ‖F ζ‖) := by
        have hpath : Tendsto (fun r : ℝ => (r : ℂ) * ζ) (𝓝[<] 1) (𝓝 ζ) := by
          have hc : Continuous (fun r : ℝ => (r : ℂ) * ζ) := Complex.continuous_ofReal.mul continuous_const
          simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
        exact (hcont θ hθ_in |>.norm).tendsto.comp hpath
      have hlim_lac : Tendsto (fun r : ℝ => ‖lacunary a ((r : ℂ) * ζ)‖) (𝓝[<] 1) (𝓝 ‖F ζ‖) := by
        refine hlim_F.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with r hr0 hr1
        have hnorm : ‖(r : ℂ) * ζ‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
              show ‖ζ‖ = 1 by dsimp [ζ]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I], mul_one]
          exact hr1
        rw [hagree _ hnorm]
      have hlt_bd := hlim_lac.eventually (Iio_mem_nhds (lt_add_one ‖F ζ‖))
      have hgt_bd := hblow.eventually_ge_atTop (‖F ζ‖ + 1)
      obtain ⟨r, hr1, hr2⟩ := (hlt_bd.and hgt_bd).exists
      linarith
