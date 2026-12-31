import OMAStatements.S_mo_405950_c2
import Mathlib

/-! Proof of mo-405950-c2, with `a = q / π`. When `e = f = 1`, `‖a‖ = 1`; compactness of the unit
ball gives a power `u = a ^ n` close to `1`, and comparing a Laurent fit at `u` and at `1` contradicts
`‖π ^ n - 1‖ = 1`. Otherwise `0 < ‖a‖ ≤ ‖π‖ < 1`: a pole fit times `x ^ m` is a power series whose
lowest nonzero coefficient forces `π = a ^ t` with `t = 1`; and the series `G` with coefficients
`h j / (a⁻¹ ^ j - π)`, where `∑ h j z ^ j` is Euler's product `∏ (1 - a ^ k z)`, satisfies
`G (a⁻¹ ^ (i + 1)) = π * G (a⁻¹ ^ i)` and `G 1 ≠ 0`. The extra lemma `finite_fit` (Lagrange interpolation) is
not claimed; see its docstring. -/
namespace OMA.P_mo_405950_c2
open OMA.S_mo_405950_c2 Filter Topology

variable {K : Type*} [NormedField K]

lemma power_pole {a b : K} (h : power a b) : pole a b := by
  obtain ⟨c, hc⟩ := h
  exact ⟨0, c, 0, fun i => ⟨b ^ i, hc i, by simp⟩⟩

lemma pole_laurent {a b : K} (h : pole a b) : laurent a b := by
  obtain ⟨m, c, d, hc⟩ := h
  refine ⟨c, fun j => if j < m then d j else 0, fun i => ?_⟩
  obtain ⟨u, hu, hub⟩ := hc i
  refine ⟨u, ∑ j ∈ Finset.range m, d j * ((a ^ i)⁻¹) ^ (j + 1), hu, ?_, hub⟩
  have : HasSum (fun j => (if j < m then d j else 0) * ((a ^ i)⁻¹) ^ (j + 1))
      (∑ j ∈ Finset.range m, (if j < m then d j else 0) * ((a ^ i)⁻¹) ^ (j + 1)) :=
    hasSum_sum_of_ne_finset_zero (by
      intro j hj; simp only [Finset.mem_range] at hj; simp [hj])
  convert this using 1
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj; simp [hj]

lemma ie_laurent {a b : K} (h : inverseEntire a b) : laurent a b := by
  obtain ⟨c, -, hc⟩ := h
  refine ⟨fun j => if j = 0 then c 0 else 0, fun j => c (j + 1), fun i => ?_⟩
  have h1 := (hasSum_nat_add_iff' 1).mpr (hc i)
  refine ⟨c 0, b ^ i - c 0, ?_, ?_, by ring⟩
  · have : (fun j => (if j = 0 then c 0 else 0) * (a ^ i) ^ j) = fun j => if j = 0 then c 0 else 0 := by
      funext j; split_ifs with hj <;> simp [hj]
    rw [this]; exact hasSum_ite_eq 0 (c 0)
  · simpa using h1

lemma power_self (a : K) : power a a := by
  refine ⟨fun j => if j = 1 then 1 else 0, fun i => ?_⟩
  have : (fun j => (if j = 1 then (1 : K) else 0) * (a ^ i) ^ j) = fun j => if j = 1 then a ^ i else 0 := by
    funext j; split_ifs with hj <;> simp [hj]
  rw [this]; exact hasSum_ite_eq 1 (a ^ i)

section ultra
variable [IsUltrametricDist K]

lemma norm_le_of_hasSum {g : ℕ → K} {s : K} (h : HasSum g s) {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ j, ‖g j‖ ≤ M) : ‖s‖ ≤ M := by
  rw [← h.tsum_eq]; exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hM hg

lemma norm_one_sub {x : K} (hx : ‖x‖ < 1) : ‖1 - x‖ = 1 := by
  have : ‖(1 : K) + -x‖ = max ‖(1 : K)‖ ‖-x‖ :=
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, norm_one]; exact hx.ne')
  rw [sub_eq_add_neg, this, norm_neg, norm_one]; exact max_eq_left hx.le

lemma norm_sub_small {x y : K} (h : ‖y‖ < ‖x‖) : ‖x - y‖ = ‖x‖ := by
  have : ‖x + -y‖ = max ‖x‖ ‖-y‖ :=
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact h.ne')
  rw [sub_eq_add_neg, this, norm_neg]; exact max_eq_left h.le

lemma norm_pow_sub_one_le {u : K} (hu : ‖u‖ = 1) (l : ℕ) : ‖u ^ l - 1‖ ≤ ‖u - 1‖ := by
  induction l with
  | zero => simp
  | succ l ih =>
    have : u ^ (l + 1) - 1 = u ^ l * (u - 1) + (u ^ l - 1) := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
    rw [norm_mul, norm_pow, hu, one_pow, one_mul]

lemma bdd_of_hasSum_one {c : ℕ → K} {u : K} (h : HasSum c u) : ∃ M, 0 ≤ M ∧ ∀ j, ‖c j‖ ≤ M := by
  have ht : Tendsto (fun j => ‖c j‖) atTop (𝓝 0) := by
    simpa using (h.summable.tendsto_atTop_zero).norm
  obtain ⟨M, hM⟩ := ht.bddAbove_range
  refine ⟨max M 0, le_max_right _ _, fun j => (hM ⟨j, rfl⟩).trans (le_max_left _ _)⟩

lemma close_powers [ProperSpace K] {a : K} (ha : ‖a‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ ‖a ^ n - 1‖ < δ := by
  have hmem : ∀ n, a ^ n ∈ Metric.closedBall (0 : K) 1 := fun n => by
    simp [norm_pow, ha]
  obtain ⟨x, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : K) 1).tendsto_subseq hmem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq δ hδ
  have h1 := hN (N + 1) (by omega)
  have hlt : φ N < φ (N + 1) := hφ (by omega)
  refine ⟨φ (N + 1) - φ N, by omega, ?_⟩
  rw [dist_eq_norm] at h1
  have : (fun n => a ^ n) ∘ φ = fun n => a ^ φ n := rfl
  simp only [Function.comp] at h1
  have e : a ^ φ (N + 1) - a ^ φ N = a ^ φ N * (a ^ (φ (N + 1) - φ N) - 1) := by
    rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hlt.le, mul_one]
  rw [e, norm_mul, norm_pow, ha, one_pow, one_mul] at h1
  exact h1

lemma unit_no_laurent [ProperSpace K] {a b : K} (ha : ‖a‖ = 1) (hb : ‖b‖ < 1) :
    ¬ laurent a b := by
  rintro ⟨c, d, hfit⟩
  obtain ⟨u0, v0, hu0, hv0, h0⟩ := hfit 0
  simp only [pow_zero, one_pow, mul_one, inv_one] at hu0 hv0 h0
  obtain ⟨M1, hM1, hc⟩ := bdd_of_hasSum_one hu0
  obtain ⟨M2, hM2, hd⟩ := bdd_of_hasSum_one hv0
  set M := max M1 M2
  have hM : 0 ≤ M := le_max_of_le_left hM1
  obtain ⟨n, hn, hclose⟩ := close_powers ha (δ := 1 / (M + 1)) (by positivity)
  set w := a ^ n
  have hw : ‖w‖ = 1 := by simp [w, norm_pow, ha]
  have hw' : ‖w⁻¹‖ = 1 := by rw [norm_inv, hw, inv_one]
  have hwi : ‖w⁻¹ - 1‖ = ‖w - 1‖ := by
    have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; exact zero_ne_one hw
    have : w⁻¹ - 1 = -(w - 1) / w := by field_simp; ring
    rw [this, norm_div, norm_neg, hw, div_one]
  obtain ⟨u, v, hu, hv, huv⟩ := hfit n
  have hU : HasSum (fun j => c j * (w ^ j - 1)) (u - u0) := by
    have e : (fun j => c j * (w ^ j - 1)) = fun j => c j * (a ^ n) ^ j - c j := by
      funext j; ring
    rw [e]; exact hu.sub hu0
  have hV : HasSum (fun j => d j * ((w⁻¹) ^ (j + 1) - 1)) (v - v0) := by
    have e : (fun j => d j * ((w⁻¹) ^ (j + 1) - 1)) = fun j => d j * (a ^ n)⁻¹ ^ (j + 1) - d j := by
      funext j; ring
    rw [e]; exact hv.sub hv0
  set δ := ‖w - 1‖
  have bU : ‖u - u0‖ ≤ M * δ := norm_le_of_hasSum hU (by positivity) fun j => by
    rw [norm_mul]
    exact mul_le_mul ((hc j).trans (le_max_left _ _)) (norm_pow_sub_one_le hw j)
      (norm_nonneg _) hM
  have bV : ‖v - v0‖ ≤ M * δ := norm_le_of_hasSum hV (by positivity) fun j => by
    rw [norm_mul]
    exact mul_le_mul ((hd j).trans (le_max_right _ _))
      ((norm_pow_sub_one_le hw' (j + 1)).trans hwi.le) (norm_nonneg _) hM
  have hsum : (u - u0) + (v - v0) = b ^ n - 1 := by rw [← h0, ← huv]; ring
  have hlt : M * δ < 1 := by
    have hδ0 : 0 ≤ δ := norm_nonneg _
    calc M * δ ≤ (M + 1) * δ := by nlinarith
      _ < (M + 1) * (1 / (M + 1)) := by
          exact mul_lt_mul_of_pos_left hclose (by linarith)
      _ = 1 := by field_simp
  have h1 : ‖b ^ n - 1‖ = 1 := by
    rw [norm_sub_rev, norm_one_sub]
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hb hn.ne'
  have := (IsUltrametricDist.norm_add_le_max (u - u0) (v - v0)).trans (max_le bU bV)
  rw [hsum, h1] at this
  linarith

/-- Coefficients of `x ^ m * f x` for a series with finite principal part. -/
def E (m : ℕ) (c d : ℕ → K) (n : ℕ) : K := if n < m then d (m - 1 - n) else c (n - m)

omit [IsUltrametricDist K] in
lemma pole_series {x : K} (hx : x ≠ 0) (m : ℕ) (c d : ℕ → K) {u y : K}
    (hu : HasSum (fun j => c j * x ^ j) u)
    (hy : u + ∑ j ∈ Finset.range m, d j * (x⁻¹) ^ (j + 1) = y) :
    HasSum (fun n => E m c d n * x ^ n) (x ^ m * y) := by
  refine (hasSum_nat_add_iff' m).mp ?_
  have h1 : (fun n => E m c d (n + m) * x ^ (n + m)) = fun n => x ^ m * (c n * x ^ n) := by
    funext n; simp only [E, show ¬ (n + m < m) by omega, if_false, Nat.add_sub_cancel]; ring
  rw [h1]
  have h2 : ∑ n ∈ Finset.range m, E m c d n * x ^ n
      = ∑ j ∈ Finset.range m, d j * x ^ (m - 1 - j) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    simp only [E, show m - 1 - j < m by omega, if_true]
    congr 2 <;> omega
  have h3 : ∀ j ∈ Finset.range m, x ^ m * (d j * (x⁻¹) ^ (j + 1)) = d j * x ^ (m - 1 - j) := by
    intro j hj
    simp only [Finset.mem_range] at hj
    have : x ^ m = x ^ (m - 1 - j) * x ^ (j + 1) := by rw [← pow_add]; congr 1; omega
    rw [this, inv_pow]; field_simp
  have hval : x ^ m * y - ∑ n ∈ Finset.range m, E m c d n * x ^ n = x ^ m * u := by
    rw [h2, ← hy, mul_add, Finset.mul_sum, Finset.sum_congr rfl h3]; ring
  rw [hval]; exact hu.mul_left (x ^ m)

lemma tail_limit {a : K} (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1) {Ecf : ℕ → K} {M : ℝ} (hM : 0 ≤ M)
    (hE : ∀ n, ‖Ecf n‖ ≤ M) {G : ℕ → K} (hG : ∀ i, HasSum (fun n => Ecf n * (a ^ i) ^ n) (G i))
    (k : ℕ) (hk : ∀ n < k, Ecf n = 0) :
    Tendsto (fun i => G i / (a ^ i) ^ k) atTop (𝓝 (Ecf k)) := by
  have key : ∀ i, ‖G i / (a ^ i) ^ k - Ecf k‖ ≤ M * ‖a‖ ^ i := by
    intro i
    set x := a ^ i
    have hx0 : x ≠ 0 := pow_ne_zero _ ha0
    have hx1 : ‖x‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha1.le
    have h1 := (hasSum_nat_add_iff' k).mpr (hG i)
    rw [Finset.sum_eq_zero (fun n hn => by rw [hk n (Finset.mem_range.mp hn), zero_mul]),
      sub_zero] at h1
    have h2 : HasSum (fun n => Ecf (n + k) * x ^ n) (G i / x ^ k) := by
      have := h1.div_const (x ^ k)
      have e : (fun n => Ecf (n + k) * x ^ n)
          = fun n => Ecf (n + k) * (a ^ i) ^ (n + k) / x ^ k := by
        funext n; rw [pow_add]; field_simp; rfl
      rw [e]; exact this
    have h3 := (hasSum_nat_add_iff' 1).mpr h2
    simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_zero, mul_one] at h3
    refine norm_le_of_hasSum h3 (by positivity) fun n => ?_
    rw [norm_mul, norm_pow]
    have : ‖x‖ ^ (n + 1) ≤ ‖x‖ := by
      rw [pow_succ]; exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx1)
    calc ‖Ecf (n + 1 + k)‖ * ‖x‖ ^ (n + 1) ≤ M * ‖x‖ :=
          mul_le_mul (hE _) this (by positivity) hM
      _ = M * ‖a‖ ^ i := by rw [norm_pow]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun i => norm_nonneg _) key ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg a) ha1).const_mul M

omit [IsUltrametricDist K] in
lemma eq_one_of_tendsto_pow {z L : K} (hL : L ≠ 0) (h : Tendsto (fun i => z ^ i) atTop (𝓝 L)) :
    z = 1 := by
  have h1 : Tendsto (fun i => z ^ (i + 1)) atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 1).mpr h
  have h2 : Tendsto (fun i => z ^ (i + 1)) atTop (𝓝 (z * L)) := by
    simpa [pow_succ, mul_comm] using h.const_mul z
  have := tendsto_nhds_unique h2 h1
  exact mul_right_cancel₀ hL (this.trans (one_mul L).symm)

lemma pole_eq {a b : K} (ha0 : 0 < ‖a‖) (hab : ‖a‖ ≤ ‖b‖) (hb1 : ‖b‖ < 1) (h : pole a b) :
    a = b := by
  obtain ⟨m, c, d, hfit⟩ := h
  have ha0' : a ≠ 0 := norm_pos_iff.mp ha0
  have ha1 : ‖a‖ < 1 := hab.trans_lt hb1
  choose u hu hub using hfit
  have hG : ∀ i, HasSum (fun n => E m c d n * (a ^ i) ^ n) ((a ^ i) ^ m * b ^ i) := fun i =>
    pole_series (pow_ne_zero _ ha0') m c d (hu i) (hub i)
  have hG0 := hG 0
  simp only [pow_zero, one_pow, mul_one] at hG0
  obtain ⟨M, hM, hE⟩ := bdd_of_hasSum_one hG0
  have hex : ∃ n, E m c d n ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have : HasSum (fun n => E m c d n) 0 := by simp only [hcon]; exact hasSum_zero
    exact one_ne_zero (hG0.unique this)
  classical
  set k := Nat.find hex
  have hk : ∀ n < k, E m c d n = 0 := fun n hn => by
    have := Nat.find_min hex hn; push_neg at this; exact this
  have hEk : E m c d k ≠ 0 := Nat.find_spec hex
  have hlim := tail_limit ha0' ha1 hM hE hG k hk
  set z := a ^ m * b / a ^ k
  have hz : (fun i => (a ^ i) ^ m * b ^ i / (a ^ i) ^ k) = fun i => z ^ i := by
    funext i; simp only [z, div_pow, mul_pow, ← pow_mul, mul_comm i]
  rw [hz] at hlim
  by_cases hkm : k ≤ m
  · have hzn : ‖z‖ < 1 := by
      have hak : 0 < ‖a‖ ^ k := pow_pos ha0 _
      have : ‖z‖ = ‖a‖ ^ m * ‖b‖ / ‖a‖ ^ k := by
        simp only [z, norm_div, norm_mul, norm_pow]
      rw [this, div_lt_one hak]
      calc ‖a‖ ^ m * ‖b‖ ≤ ‖a‖ ^ k * ‖b‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) ha1.le hkm)
              (norm_nonneg _)
        _ < ‖a‖ ^ k * 1 := mul_lt_mul_of_pos_left hb1 hak
        _ = ‖a‖ ^ k := mul_one _
    have h0 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hzn
    exact absurd (tendsto_nhds_unique hlim h0) hEk
  · push_neg at hkm
    have hz1 := eq_one_of_tendsto_pow hEk hlim
    have hbt : b = a ^ (k - m) := by
      have : a ^ m * b = a ^ k := by
        have hak : a ^ k ≠ 0 := pow_ne_zero _ ha0'
        simp only [z] at hz1; rwa [div_eq_one_iff_eq hak] at hz1
      rw [show k = m + (k - m) by omega, pow_add] at this
      exact mul_left_cancel₀ (pow_ne_zero _ ha0') this
    by_cases ht : k - m = 1
    · rw [hbt, ht, pow_one]
    · exfalso
      have h2 : 2 ≤ k - m := by omega
      have : ‖b‖ ≤ ‖a‖ ^ 2 := by
        rw [hbt, norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg _) ha1.le h2
      have : ‖a‖ ^ 2 < ‖a‖ := by nlinarith
      linarith

section complete
variable [CompleteSpace K]

/-- Coefficients of Euler's product `∏ (1 - a ^ k z)`. -/
def h (a : K) : ℕ → K
  | 0 => 1
  | j + 1 => -(a ^ j * h a j) / (1 - a ^ (j + 1))

lemma norm_h_succ {a : K} (ha1 : ‖a‖ < 1) (j : ℕ) : ‖h a (j + 1)‖ = ‖a‖ ^ j * ‖h a j‖ := by
  have : ‖a ^ (j + 1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ha1 (by omega)
  simp only [h, norm_div, norm_neg, norm_mul, norm_pow, norm_one_sub this, div_one]

lemma norm_h_le {a : K} (ha1 : ‖a‖ < 1) (j : ℕ) : ‖h a j‖ ≤ 1 := by
  induction j with
  | zero => simp [h]
  | succ j ih =>
    rw [norm_h_succ ha1]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) ha1.le) (norm_nonneg _) ih

lemma ratio_summable {f : ℕ → K} {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (hf : ∀ j, ‖f (j + 1)‖ ≤ ρ j * ‖f j‖) : Summable f := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  have : ∀ᶠ j in atTop, ρ j ≤ 1 / 2 := (hρ.eventually (ge_mem_nhds (by norm_num)))
  filter_upwards [this] with j hj
  exact (hf j).trans (mul_le_mul_of_nonneg_right hj (norm_nonneg _))

lemma h_summable {a : K} (ha1 : ‖a‖ < 1) (z : K) : Summable fun j => h a j * z ^ j := by
  refine ratio_summable (ρ := fun j => ‖a‖ ^ j * ‖z‖) ?_ fun j => ?_
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg a) ha1).mul_const ‖z‖
  · rw [norm_mul, norm_mul, norm_h_succ ha1, norm_pow, norm_pow, pow_succ]
    apply le_of_eq; ring

lemma H_eq {a : K} (ha1 : ‖a‖ < 1) (z : K) :
    (∑' j, h a j * z ^ j) = (1 - z) * ∑' j, h a j * (a * z) ^ j := by
  have hz := (h_summable ha1 z).hasSum
  have haz := (h_summable ha1 (a * z)).hasSum
  have hd := hz.sub haz
  have h1 := (hasSum_nat_add_iff' 1).mpr hd
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, sub_self, sub_zero] at h1
  have h2 : HasSum (fun j => -z * (h a j * (a * z) ^ j)) (-z * ∑' j, h a j * (a * z) ^ j) :=
    haz.mul_left (-z)
  have e : (fun j => h a (j + 1) * z ^ (j + 1) - h a (j + 1) * (a * z) ^ (j + 1))
      = fun j => -z * (h a j * (a * z) ^ j) := by
    funext j
    have hne : (1 : K) - a ^ (j + 1) ≠ 0 := by
      intro h0
      have hn : ‖a ^ (j + 1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ha1 (by omega)
      have h1 := norm_one_sub hn
      rw [h0, norm_zero] at h1; exact zero_ne_one h1
    simp only [h]
    field_simp
    ring
  rw [e] at h1
  have := h1.unique h2
  linear_combination this

/-- Coefficients of the auxiliary series `G` with `G (z / a) - b G z = H z`. -/
def cG (a b : K) (j : ℕ) : K := h a j / ((a⁻¹) ^ j - b)

lemma norm_den {a b : K} (ha0 : 0 < ‖a‖) (ha1 : ‖a‖ < 1) (hb1 : ‖b‖ < 1) (j : ℕ) :
    ‖(a⁻¹) ^ j - b‖ = (‖a‖⁻¹) ^ j := by
  have h1 : 1 ≤ (‖a‖⁻¹) ^ j := one_le_pow₀ (one_le_inv₀ ha0 |>.mpr ha1.le)
  rw [norm_sub_small] <;> rw [norm_pow, norm_inv]
  linarith

lemma norm_cG {a b : K} (ha0 : 0 < ‖a‖) (ha1 : ‖a‖ < 1) (hb1 : ‖b‖ < 1) (j : ℕ) :
    ‖cG a b j‖ = ‖h a j‖ * ‖a‖ ^ j := by
  rw [cG, norm_div, norm_den ha0 ha1 hb1, inv_pow, div_inv_eq_mul]

lemma cG_summable {a b : K} (ha0 : 0 < ‖a‖) (ha1 : ‖a‖ < 1) (hb1 : ‖b‖ < 1) (z : K) :
    Summable fun j => cG a b j * z ^ j := by
  refine ratio_summable (ρ := fun j => ‖a‖ ^ (j + 1) * ‖z‖) ?_ fun j => ?_
  · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg a) ha1).mul_const ‖z‖
    have := (tendsto_add_atTop_iff_nat 1).mpr this
    simpa using this
  · rw [norm_mul, norm_mul, norm_cG ha0 ha1 hb1, norm_cG ha0 ha1 hb1, norm_h_succ ha1,
      norm_pow, norm_pow]
    apply le_of_eq; ring

lemma G_step {a b : K} (ha0 : 0 < ‖a‖) (ha1 : ‖a‖ < 1) (hb1 : ‖b‖ < 1) (z : K) :
    (∑' j, cG a b j * (a⁻¹ * z) ^ j) - b * (∑' j, cG a b j * z ^ j) = ∑' j, h a j * z ^ j := by
  have h1 := (cG_summable ha0 ha1 hb1 (a⁻¹ * z)).hasSum.sub
    ((cG_summable ha0 ha1 hb1 z).hasSum.mul_left b)
  have e : (fun j => cG a b j * (a⁻¹ * z) ^ j - b * (cG a b j * z ^ j)) = fun j => h a j * z ^ j := by
    funext j
    have hne : (a⁻¹) ^ j - b ≠ 0 := by
      intro h0; have := norm_den ha0 ha1 hb1 j; rw [h0, norm_zero] at this
      exact (pow_pos (inv_pos.mpr ha0) j).ne' this.symm
    simp only [cG, mul_pow, div_eq_mul_inv]
    rw [show h a j * ((a⁻¹) ^ j - b)⁻¹ * ((a⁻¹) ^ j * z ^ j) - b * (h a j * ((a⁻¹) ^ j - b)⁻¹ * z ^ j)
        = h a j * z ^ j * (((a⁻¹) ^ j - b) * ((a⁻¹) ^ j - b)⁻¹) by ring, mul_inv_cancel₀ hne, mul_one]
  rw [e] at h1
  exact h1.unique (h_summable ha1 z).hasSum

lemma H_zero {a : K} (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1) (i : ℕ) :
    (∑' j, h a j * ((a⁻¹) ^ i) ^ j) = 0 := by
  induction i with
  | zero => rw [H_eq ha1]; simp
  | succ i ih =>
    rw [H_eq ha1, show a * (a⁻¹) ^ (i + 1) = (a⁻¹) ^ i by
      rw [pow_succ]; field_simp, ih, mul_zero]

lemma G_values {a b : K} (ha0 : 0 < ‖a‖) (ha1 : ‖a‖ < 1) (hb1 : ‖b‖ < 1) (i : ℕ) :
    (∑' j, cG a b j * ((a⁻¹) ^ i) ^ j) = b ^ i * ∑' j, cG a b j * (1 : K) ^ j := by
  have ha0' : a ≠ 0 := norm_pos_iff.mp ha0
  induction i with
  | zero => simp
  | succ i ih =>
    have := G_step ha0 ha1 hb1 ((a⁻¹) ^ i)
    rw [H_zero ha0' ha1, sub_eq_zero, ← pow_succ', ih] at this
    rw [this, pow_succ]; ring

lemma G_one_ne {a b : K} (ha0 : 0 < ‖a‖) (ha1 : ‖a‖ < 1) (hb1 : ‖b‖ < 1) :
    (∑' j, cG a b j * (1 : K) ^ j) ≠ 0 := by
  intro h0
  have hs := (cG_summable ha0 ha1 hb1 1).hasSum
  rw [h0] at hs
  have h1 := (hasSum_nat_add_iff' 1).mpr hs
  simp only [Finset.range_one, Finset.sum_singleton, one_pow, mul_one, zero_sub] at h1
  have b1 := norm_le_of_hasSum h1 (norm_nonneg a) fun j => by
    rw [norm_cG ha0 ha1 hb1, norm_h_succ ha1]
    calc ‖a‖ ^ j * ‖h a j‖ * ‖a‖ ^ (j + 1) ≤ 1 * 1 * ‖a‖ := by
          gcongr
          · exact pow_le_one₀ (norm_nonneg _) ha1.le
          · exact norm_h_le ha1 j
          · exact pow_le_of_le_one (norm_nonneg _) ha1.le (by omega)
      _ = ‖a‖ := by ring
  have hc0 : ‖cG a b 0‖ = 1 := by
    rw [norm_cG ha0 ha1 hb1]; simp [h]
  rw [norm_neg, hc0] at b1
  linarith

lemma ie_exists {a b : K} (ha0 : 0 < ‖a‖) (ha1 : ‖a‖ < 1) (hb1 : ‖b‖ < 1) :
    inverseEntire a b := by
  set G1 := ∑' j, cG a b j * (1 : K) ^ j
  have hG1 := G_one_ne ha0 ha1 hb1
  refine ⟨fun j => cG a b j / G1, fun z => ?_, fun i => ?_⟩
  · have := (cG_summable ha0 ha1 hb1 z).div_const G1
    convert this using 2 with j; ring
  · have := ((cG_summable ha0 ha1 hb1 ((a⁻¹) ^ i)).hasSum).div_const G1
    rw [G_values ha0 ha1 hb1, mul_div_assoc, div_self hG1, mul_one] at this
    rw [← inv_pow]
    convert this using 2 with j; ring

end complete

/-- A polynomial taking `a ^ i` to `b ^ i` for `0 ≤ i ≤ N`. -/
def finiteFit (a b : K) (N : ℕ) : Prop :=
  ∃ P : Polynomial K, ∀ i : ℕ, i ≤ N → P.eval (a ^ i) = b ^ i

omit [IsUltrametricDist K] in
/-- The relaxed finite question of the source, NOT claimed by this edition and not in its theorem:
it is the first conjunct of the parent statement `mo-405950`, proved upstream by AndrewG179
(pull request 174539, 2026-12-01). Kept here only as a remark for readers. -/
lemma finite_fit {a b : K} (ha0 : a ≠ 0) (hb1 : ‖b‖ < 1) (N : ℕ) :
    finiteFit a b N ↔ ∀ j : ℕ, 0 < j → j ≤ N → a ^ j ≠ 1 := by
  constructor
  · rintro ⟨P, hP⟩ j hj hjN hpow
    have h1 := hP j hjN
    have h0 := hP 0 (Nat.zero_le _)
    rw [hpow] at h1; rw [pow_zero, pow_zero] at h0
    rw [h0] at h1
    have : ‖b‖ ^ j = 1 := by rw [← norm_pow, ← h1, norm_one]
    exact (pow_lt_one₀ (norm_nonneg _) hb1 hj.ne').ne this
  · intro hne
    classical
    refine ⟨Lagrange.interpolate (Finset.range (N + 1)) (fun i => a ^ i) (fun i => b ^ i),
      fun i hi => ?_⟩
    refine Lagrange.eval_interpolate_at_node _ ?_ (Finset.mem_range.mpr (by omega))
    intro i hi k hk hik
    simp only [Finset.coe_range, Set.mem_Iio] at hi hk
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with h | h
    · apply hne (k - i) (by omega) (by omega)
      have : a ^ k = a ^ i * a ^ (k - i) := by rw [← pow_add]; congr 1; omega
      rw [this] at hik
      exact (mul_eq_left₀ (pow_ne_zero _ ha0)).mp hik.symm
    · apply hne (i - k) (by omega) (by omega)
      have : a ^ i = a ^ k * a ^ (i - k) := by rw [← pow_add]; congr 1; omega
      rw [this] at hik
      exact (mul_eq_left₀ (pow_ne_zero _ ha0)).mp hik

end ultra

theorem main_stmt :
    ∀ (K : Type) [NormedField K] [CompleteSpace K] [ProperSpace K] [IsUltrametricDist K]
      (p e f : ℕ) (π : K), p.Prime → 1 ≤ e → 1 ≤ f → 0 < ‖π‖ → ‖π‖ < 1 →
      ‖(p : K)‖ = ‖π‖ ^ e →
      (power (((p ^ f : ℕ) : K) / π) π ↔ ((p ^ f : ℕ) : K) = π ^ 2) ∧
      (pole (((p ^ f : ℕ) : K) / π) π ↔ ((p ^ f : ℕ) : K) = π ^ 2) ∧
      (laurent (((p ^ f : ℕ) : K) / π) π ↔ ¬ (e = 1 ∧ f = 1)) ∧
      (inverseEntire (((p ^ f : ℕ) : K) / π) π ↔ ¬ (e = 1 ∧ f = 1)) := by
  intro K _ _ _ _ p e f π _ he hf hπ0 hπ1 hpn
  set q : K := ((p ^ f : ℕ) : K) with hqdef
  set a : K := q / π with hadef
  have hπ0' : π ≠ 0 := norm_pos_iff.mp hπ0
  have hef : 1 ≤ e * f := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hq : ‖q‖ = ‖π‖ ^ (e * f) := by
    rw [hqdef, Nat.cast_pow, norm_pow, hpn, pow_mul]
  have ha : ‖a‖ = ‖π‖ ^ (e * f - 1) := by
    rw [hadef, norm_div, hq, show e * f = (e * f - 1) + 1 by omega, pow_succ]
    field_simp
    congr 1
  have ha0 : 0 < ‖a‖ := by rw [ha]; exact pow_pos hπ0 _
  have ha0' : a ≠ 0 := norm_pos_iff.mp ha0
  have hqa : q = π ^ 2 ↔ a = π := by
    rw [hadef, div_eq_iff hπ0', pow_two]
  by_cases hu : e = 1 ∧ f = 1
  · obtain ⟨rfl, rfl⟩ := hu
    have ha1 : ‖a‖ = 1 := by rw [ha]; simp
    have hnl := unit_no_laurent ha1 hπ1
    have hq2 : q ≠ π ^ 2 := by
      intro h2
      have : ‖π‖ = ‖π‖ ^ 2 := by rw [← norm_pow, ← h2, hq]; simp
      nlinarith
    refine ⟨⟨fun h => absurd (pole_laurent (power_pole h)) hnl, fun h => absurd h hq2⟩,
      ⟨fun h => absurd (pole_laurent h) hnl, fun h => absurd h hq2⟩,
      ⟨fun h => absurd h hnl, fun h => absurd ⟨rfl, rfl⟩ h⟩,
      ⟨fun h => absurd (ie_laurent h) hnl, fun h => absurd ⟨rfl, rfl⟩ h⟩⟩
  · have hef2 : 2 ≤ e * f := by
      by_contra hlt
      have : e * f = 1 := by omega
      exact hu ⟨Nat.eq_one_of_mul_eq_one_right this, Nat.eq_one_of_mul_eq_one_left this⟩
    have hab : ‖a‖ ≤ ‖π‖ := by
      rw [ha]; exact pow_le_of_le_one (norm_nonneg _) hπ1.le (by omega)
    have ha1 : ‖a‖ < 1 := hab.trans_lt hπ1
    have hie := ie_exists ha0 ha1 hπ1
    refine ⟨⟨fun h => hqa.mpr (pole_eq ha0 hab hπ1 (power_pole h)),
        fun h => (hqa.mp h) ▸ power_self a⟩,
      ⟨fun h => hqa.mpr (pole_eq ha0 hab hπ1 h),
        fun h => power_pole ((hqa.mp h) ▸ power_self a)⟩,
      ⟨fun _ => hu, fun _ => ie_laurent hie⟩, ⟨fun _ => hu, fun _ => hie⟩⟩

end OMA.P_mo_405950_c2

theorem OMA.solution : type_of% @OMA.S_mo_405950_c2.main :=
  OMA.P_mo_405950_c2.main_stmt
