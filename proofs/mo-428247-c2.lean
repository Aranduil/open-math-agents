import OMAStatements.S_mo_428247_c2
import Mathlib

namespace OMA.P_mo_428247_c2

open MeasureTheory Filter Topology
open OMA.S_mo_428247_c2

/-! ## Part A: translates of a nonzero one-sided sequence are dense in `ℓ²(ℤ)` -/

abbrev H := lp (fun _ : ℤ => ℝ) 2

/-- shift of a square-summable two-sided sequence -/
noncomputable def sh (k : ℤ) : H →ₗ[ℝ] H where
  toFun f := ⟨fun n => f (n - k), by
    have hf := lp.memℓp f
    show Memℓp (fun n => f (n - k)) 2
    rw [memℓp_gen_iff (by norm_num)] at hf ⊢
    exact ((Equiv.subRight k).summable_iff (f := fun i => ‖f i‖ ^ (2 : ENNReal).toReal)).2 hf⟩
  map_add' f g := by ext n; rfl
  map_smul' c f := by ext n; rfl

lemma sh_apply (k : ℤ) (f : H) (n : ℤ) : sh k f n = f (n - k) := rfl

lemma inner_sh (k : ℤ) (f g : H) : inner ℝ (sh k f) (sh k g) = inner ℝ f g := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact (Equiv.subRight k).tsum_eq (fun i => inner ℝ (f i) (g i))

lemma sh_sh (k l : ℤ) (f : H) : sh k (sh l f) = sh (k + l) f := by
  ext n
  simp only [sh_apply]
  rw [show n - k - l = n - (k + l) by ring]

lemma sh_zero (f : H) : sh 0 f = f := by
  ext n
  simp [sh_apply]

lemma norm_sh (k : ℤ) (f : H) : ‖sh k f‖ = ‖f‖ := by
  have h1 : ‖sh k f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_sh]
  nlinarith [norm_nonneg (sh k f), norm_nonneg f, sq_nonneg (‖sh k f‖ - ‖f‖),
    sq_nonneg (‖sh k f‖ + ‖f‖)]

noncomputable def shI (k : ℤ) : H →ₗᵢ[ℝ] H := ⟨sh k, norm_sh k⟩

lemma shI_apply (k : ℤ) (f : H) : shI k f = sh k f := rfl

noncomputable def d0 : H := lp.single 2 (0 : ℤ) (1 : ℝ)

lemma inner_d0 (f : H) : inner ℝ d0 f = f 0 := by
  unfold d0
  rw [lp.inner_single_left]
  simp

lemma norm_d0 : ‖d0‖ = 1 := by
  unfold d0
  rw [lp.norm_single (by norm_num)]
  simp

/-- the closed span of the translates `sh k b`, `k ∈ S` -/
noncomputable def cs (b : H) (S : Set ℤ) : Submodule ℝ H :=
  (Submodule.span ℝ ((fun k => sh k b) '' S)).topologicalClosure

lemma cs_mono (b : H) {S T : Set ℤ} (h : S ⊆ T) : cs b S ≤ cs b T :=
  Submodule.topologicalClosure_mono (Submodule.span_mono (Set.image_mono h))

lemma mem_cs (b : H) {S : Set ℤ} {k : ℤ} (h : k ∈ S) : sh k b ∈ cs b S :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, h, rfl⟩)

lemma sh_mem_cs (b : H) (S T : Set ℤ) (m : ℤ) (h : ∀ k ∈ S, m + k ∈ T) (x : H)
    (hx : x ∈ cs b S) : sh m x ∈ cs b T := by
  have hle : cs b S ≤ (cs b T).comap (shI m).toContinuousLinearMap.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · rw [Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      show sh m (sh k b) ∈ cs b T
      rw [sh_sh]
      exact mem_cs b (h k hk)
    · exact (Submodule.isClosed_topologicalClosure _).preimage
        (shI m).toContinuousLinearMap.continuous
  exact hle hx

/-- Key lemma: if `b` vanishes on negative indices and `b 0 ≠ 0`, the unit vector at `0`
lies in the closed span of all translates of `b`. -/
lemma d0_mem (b : H) (hneg : ∀ n : ℤ, n < 0 → b n = 0) (h0 : b 0 ≠ 0) :
    d0 ∈ cs b Set.univ := by
  classical
  set N1 : Submodule ℝ H := cs b {k | 1 ≤ k} with hN1
  have hN1closed : IsClosed (N1 : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace N1 := hN1closed.completeSpace_coe
  obtain ⟨y, hy, φ, hφ, hbφ⟩ := Submodule.exists_add_mem_mem_orthogonal (K := N1) b
  have hφdef : φ = b - y := by rw [hbφ]; abel
  -- elements of N1 vanish at 0
  have hy0 : ∀ x ∈ N1, x 0 = 0 := by
    have hle : N1 ≤ LinearMap.ker ((innerSL ℝ d0 : H →L[ℝ] ℝ) : H →ₗ[ℝ] ℝ) := by
      apply Submodule.topologicalClosure_minimal
      · rw [Submodule.span_le]
        rintro _ ⟨k, hk, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
          innerSL_apply_apply]
        rw [inner_d0, sh_apply]
        exact hneg _ (by have : (1 : ℤ) ≤ k := hk; omega)
      · exact ContinuousLinearMap.isClosed_ker _
    intro x hx
    have := hle hx
    simpa [inner_d0] using this
  have hφ0 : φ 0 = b 0 := by
    have : φ 0 = b 0 - y 0 := by rw [hφdef]; rfl
    rw [this, hy0 y hy, sub_zero]
  have hφne : φ ≠ 0 := by
    intro h
    apply h0
    rw [← hφ0, h]
    rfl
  set c : ℝ := ‖φ‖ ^ 2 with hc
  have hcpos : 0 < c := by positivity
  -- φ lies in the closed span of nonnegative translates
  have hφN : φ ∈ cs b {k | 0 ≤ k} := by
    rw [hφdef]
    apply Submodule.sub_mem
    · have := mem_cs b (S := {k | 0 ≤ k}) (k := 0) (show (0 : ℤ) ≤ 0 from le_refl _)
      rwa [sh_zero] at this
    · exact cs_mono b (fun k (hk : 1 ≤ k) => show (0 : ℤ) ≤ k by omega) hy
  -- orthogonality of translates
  have horth1 : ∀ n : ℤ, 1 ≤ n → inner ℝ φ (sh n φ) = 0 := by
    intro n hn
    have hmem : sh n φ ∈ N1 :=
      sh_mem_cs b {k | 0 ≤ k} {k | 1 ≤ k} n
        (fun k (hk : 0 ≤ k) => show (1 : ℤ) ≤ n + k by omega) φ hφN
    have := hφ (sh n φ) hmem
    rw [real_inner_comm]
    exact this
  have horth : ∀ m n : ℤ, inner ℝ (sh m φ) (sh n φ) = if m = n then c else 0 := by
    intro m n
    by_cases hmn : m = n
    · subst hmn
      rw [inner_sh, if_pos rfl, real_inner_self_eq_norm_sq]
    · rw [if_neg hmn]
      rcases lt_or_gt_of_ne hmn with h | h
      · have e : sh n φ = sh m (sh (n - m) φ) := by rw [sh_sh, show m + (n - m) = n by ring]
        rw [e, inner_sh]
        exact horth1 _ (by omega)
      · have e : sh m φ = sh n (sh (m - n) φ) := by rw [sh_sh, show n + (m - n) = m by ring]
        rw [e, inner_sh, real_inner_comm]
        exact horth1 _ (by omega)
  -- translates of φ lie in the full closed span
  have hmemK : ∀ m : ℤ, sh m φ ∈ cs b Set.univ := fun m =>
    sh_mem_cs b {k | 0 ≤ k} Set.univ m (fun _ _ => Set.mem_univ _) φ hφN
  -- the sum of squares of φ
  have hsum : HasSum (fun m : ℤ => φ (-m) ^ 2) c := by
    have h1 : HasSum (fun m : ℤ => φ m ^ 2) c := by
      have hs : Summable (fun m : ℤ => inner ℝ (φ m) (φ m)) := lp.summable_inner φ φ
      have := hs.hasSum
      rw [← lp.inner_eq_tsum, real_inner_self_eq_norm_sq] at this
      convert this using 2 with m
      simp [pow_two]
    exact (Equiv.neg ℤ).hasSum_iff.2 h1
  -- approximants
  have hK : IsClosed ((cs b Set.univ : Submodule ℝ H) : Set H) :=
    Submodule.isClosed_topologicalClosure _
  have hcl : d0 ∈ closure ((cs b Set.univ : Submodule ℝ H) : Set H) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hlt : c - c * ε ^ 2 < c := by nlinarith [sq_pos_of_pos hε]
    obtain ⟨F, hF⟩ := (hsum.eventually (lt_mem_nhds hlt)).exists
    set S : ℝ := ∑ m ∈ F, φ (-m) ^ 2 with hS
    set T : H := ∑ m ∈ F, φ (-m) • sh m φ with hT
    have hT0 : T 0 = S := by
      rw [hT, lp.coeFn_sum, Finset.sum_apply, hS]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [lp.coeFn_smul, Pi.smul_apply, sh_apply, zero_sub, smul_eq_mul, pow_two]
    have hTT : inner ℝ T T = c * S := by
      rw [hT, sum_inner]
      rw [hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [inner_sum]
      have : ∀ n ∈ F, inner ℝ (φ (-m) • sh m φ) (φ (-n) • sh n φ)
          = if m = n then c * φ (-m) ^ 2 else 0 := by
        intro n _
        rw [real_inner_smul_left, real_inner_smul_right, horth]
        split_ifs with h
        · subst h; ring
        · simp
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq, if_pos hm]
    have hTmem : c⁻¹ • T ∈ cs b Set.univ := by
      apply Submodule.smul_mem
      rw [hT]
      exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (hmemK m)
    refine ⟨c⁻¹ • T, hTmem, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖d0 - c⁻¹ • T‖ ^ 2 = 1 - S / c := by
      rw [norm_sub_sq_real, norm_d0, real_inner_smul_right, inner_d0, hT0, norm_smul,
        mul_pow, ← real_inner_self_eq_norm_sq T, hTT, Real.norm_eq_abs, sq_abs]
      field_simp
      ring
    have hlt2 : ‖d0 - c⁻¹ • T‖ ^ 2 < ε ^ 2 := by
      rw [hsq]
      have : c - c * ε ^ 2 < S := hF
      rw [sub_lt_comm, lt_div_iff₀ hcpos]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt2
  rwa [hK.closure_eq] at hcl

/-- the sequence on `ℤ` that extends `a` by zero -/
noncomputable def ext (a : ℕ → ℝ) (ha : Summable fun j => a j ^ 2) : H :=
  ⟨fun m : ℤ => if 0 ≤ m then a m.toNat else 0, by
    show Memℓp (fun m : ℤ => if 0 ≤ m then a m.toNat else 0) 2
    rw [memℓp_gen_iff (by norm_num)]
    have h0 : ∀ x : ℤ, x ∉ Set.range (Nat.cast : ℕ → ℤ) →
        ‖(if 0 ≤ x then a x.toNat else 0 : ℝ)‖ ^ (2 : ENNReal).toReal = 0 := by
      intro x hx
      have : ¬ 0 ≤ x := fun h => hx ⟨x.toNat, Int.toNat_of_nonneg h⟩
      simp [this]
    refine (Nat.cast_injective.summable_iff h0).1 ?_
    convert ha using 2 with j
    simp⟩

lemma ext_apply (a : ℕ → ℝ) (ha : Summable fun j => a j ^ 2) (m : ℤ) :
    ext a ha m = if 0 ≤ m then a m.toNat else 0 := rfl

/-- truncation -/
noncomputable def tr (a : ℕ → ℝ) (n : ℕ) : H :=
  ∑ j ∈ Finset.range n, lp.single 2 (j : ℤ) (a j)

lemma tr_apply (a : ℕ → ℝ) (n : ℕ) (m : ℤ) :
    tr a n m = ∑ j ∈ Finset.range n, if m = (j : ℤ) then a j else 0 := by
  unfold tr
  rw [lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lp.single_apply, Pi.single_apply]

lemma tr_tendsto (a : ℕ → ℝ) (ha : Summable fun j => a j ^ 2) :
    Tendsto (fun n => tr a n) atTop (𝓝 (ext a ha)) := by
  classical
  have h1 := lp.hasSum_single (p := 2) (by norm_num) (ext a ha)
  have h0 : ∀ x : ℤ, x ∉ Set.range (Nat.cast : ℕ → ℤ) →
      (lp.single 2 x (ext a ha x) : H) = 0 := by
    intro x hx
    have : ¬ 0 ≤ x := fun h => hx ⟨x.toNat, Int.toNat_of_nonneg h⟩
    rw [ext_apply, if_neg this]
    exact lp.single_zero _ _
  have h2 := ((Nat.cast_injective.hasSum_iff h0).2 h1).tendsto_sum_nat
  convert h2 using 2 with n
  unfold tr
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [ext_apply]

/-- Approximation lemma in plain terms. -/
theorem approx (a : ℕ → ℝ) (ha : Summable fun j => a j ^ 2) (hne : ∃ j, a j ≠ 0)
    (η : ℝ) (hη : 0 < η) :
    ∃ (F : Finset ℤ) (p : ℤ → ℝ) (n₀ : ℕ), ∀ n, n₀ ≤ n → ∀ G : Finset ℤ,
      ∑ m ∈ G, (∑ k ∈ F, p k * (∑ j ∈ Finset.range n, if m - k = (j : ℤ) then a j else 0)
        - if m = 0 then 1 else 0) ^ 2 ≤ η := by
  classical
  set m₀ : ℕ := Nat.find hne with hm₀
  have hm₀ne : a m₀ ≠ 0 := Nat.find_spec hne
  have hm₀min : ∀ j, j < m₀ → a j = 0 := fun j hj => by
    by_contra h
    exact Nat.find_min hne hj h
  set â : H := ext a ha with hâ
  set b : H := sh (-(m₀ : ℤ)) â with hb
  have hbneg : ∀ n : ℤ, n < 0 → b n = 0 := by
    intro n hn
    rw [hb, sh_apply, hâ, ext_apply]
    split_ifs with h
    · apply hm₀min
      omega
    · rfl
  have hb0 : b 0 ≠ 0 := by
    rw [hb, sh_apply, hâ, ext_apply]
    simpa using hm₀ne
  have hd := d0_mem b hbneg hb0
  set η₁ : ℝ := min 1 η / 2 with hη₁
  have hη₁pos : 0 < η₁ := by rw [hη₁]; positivity
  have hd' : d0 ∈ closure ((Submodule.span ℝ ((fun k => sh k b) '' Set.univ) : Submodule ℝ H) : Set H) := by
    have := hd
    unfold cs at this
    rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at this
  rw [Metric.mem_closure_iff] at hd'
  obtain ⟨x, hx, hdx⟩ := hd' η₁ hη₁pos
  rw [SetLike.mem_coe, Finsupp.mem_span_image_iff_linearCombination] at hx
  obtain ⟨l, -, hl⟩ := hx
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hl
  have hx2 : x = ∑ k ∈ l.support, l k • sh (k - m₀) â := by
    rw [← hl]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hb, sh_sh, sub_eq_add_neg]
  set P : ℝ := ∑ k ∈ l.support, |l k| with hP
  have hPnn : 0 ≤ P := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hev : ∀ᶠ n in atTop, dist (tr a n) â < η₁ / (P + 1) :=
    (tr_tendsto a ha) (Metric.ball_mem_nhds _ (by positivity))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  refine ⟨l.support.map (Equiv.subRight (m₀ : ℤ)).toEmbedding, fun k => l (k + m₀), n₀, ?_⟩
  intro n hn G
  set w : H := (∑ k ∈ l.support, l k • sh (k - m₀) (tr a n)) - d0 with hw
  have hwnorm : ‖w‖ ≤ 2 * η₁ := by
    have e : w = (x - d0) + ∑ k ∈ l.support, l k • sh (k - m₀) (tr a n - â) := by
      rw [hw, hx2]
      simp only [map_sub, smul_sub, Finset.sum_sub_distrib]
      abel
    rw [e]
    have h1 : ‖x - d0‖ < η₁ := by rw [← dist_eq_norm, dist_comm]; exact hdx
    have h2 : ‖∑ k ∈ l.support, l k • sh (k - m₀) (tr a n - â)‖ ≤ P * (η₁ / (P + 1)) := by
      rw [hP, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_smul, norm_sh, Real.norm_eq_abs]
      have := hn₀ n hn
      rw [dist_eq_norm] at this
      exact mul_le_mul_of_nonneg_left this.le (abs_nonneg _)
    have h3 : P * (η₁ / (P + 1)) ≤ η₁ := by
      rw [mul_div_assoc']
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc ‖x - d0 + ∑ k ∈ l.support, l k • sh (k - m₀) (tr a n - â)‖
        ≤ ‖x - d0‖ + ‖∑ k ∈ l.support, l k • sh (k - m₀) (tr a n - â)‖ := norm_add_le _ _
      _ ≤ 2 * η₁ := by linarith
  have hcoord : ∀ m : ℤ, w m = ∑ k ∈ l.support.map (Equiv.subRight (m₀ : ℤ)).toEmbedding,
      l (k + m₀) * (∑ j ∈ Finset.range n, if m - k = (j : ℤ) then a j else 0)
        - if m = 0 then 1 else 0 := by
    intro m
    rw [hw, Finset.sum_map]
    have hd0 : d0 m = if m = 0 then 1 else 0 := by
      unfold d0
      rw [lp.single_apply, Pi.single_apply]
    show (∑ k ∈ l.support, l k • sh (k - m₀) (tr a n)) m - d0 m = _
    rw [hd0, lp.coeFn_sum, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lp.coeFn_smul, Pi.smul_apply, sh_apply, tr_apply, smul_eq_mul]
    simp
  have hsumle := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) w G
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hsumle
  calc ∑ m ∈ G, (∑ k ∈ l.support.map (Equiv.subRight (m₀ : ℤ)).toEmbedding,
        l (k + m₀) * (∑ j ∈ Finset.range n, if m - k = (j : ℤ) then a j else 0)
          - if m = 0 then 1 else 0) ^ 2
      = ∑ m ∈ G, (w m) ^ 2 := Finset.sum_congr rfl fun m _ => by rw [hcoord m]
    _ ≤ ‖w‖ ^ 2 := hsumle
    _ ≤ (2 * η₁) ^ 2 := by gcongr
    _ ≤ η := by
        rw [hη₁]
        have h1 : min 1 η ≤ 1 := min_le_left _ _
        have h2 : min 1 η ≤ η := min_le_right _ _
        have h3 : 0 < min 1 η := lt_min one_pos hη
        nlinarith

/-! ## Part B: probability -/

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

lemma stat_fintype (X : ℤ → Ω → ℝ) (hX : stationary μ X) (hXm : ∀ t, AEMeasurable (X t) μ)
    (ι : Type) [Fintype ι] (times : ι → ℤ) (shift : ℤ) :
    Measure.map (fun ω (i : ι) => X (times i + shift) ω) μ =
      Measure.map (fun ω (i : ι) => X (times i) ω) μ := by
  classical
  set e := Fintype.equivFin ι with he
  set R : (Fin (Fintype.card ι) → ℝ) → (ι → ℝ) := fun g i => g (e i) with hRdef
  have hR : Measurable R := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have h1 : (fun ω (i : ι) => X (times i + shift) ω)
      = R ∘ (fun ω q => X (times (e.symm q) + shift) ω) := by
    funext ω i
    simp [R]
  have h0 : (fun ω (i : ι) => X (times i) ω) = R ∘ (fun ω q => X (times (e.symm q)) ω) := by
    funext ω i
    simp [R]
  have hm1 : AEMeasurable (fun ω (q : Fin (Fintype.card ι)) => X (times (e.symm q) + shift) ω) μ :=
    aemeasurable_pi_lambda _ fun q => hXm _
  have hm0 : AEMeasurable (fun ω (q : Fin (Fintype.card ι)) => X (times (e.symm q)) ω) μ :=
    aemeasurable_pi_lambda _ fun q => hXm _
  rw [h1, h0, ← AEMeasurable.map_map_of_aemeasurable hR.aemeasurable hm1,
    ← AEMeasurable.map_map_of_aemeasurable hR.aemeasurable hm0,
    hX _ (fun q => times (e.symm q)) shift]

lemma stat_comb (X : ℤ → Ω → ℝ) (hX : stationary μ X) (hXm : ∀ t, AEMeasurable (X t) μ)
    (κ : Type) (J : Finset κ) (c : κ → ℝ) (τ : κ → ℤ) :
    stationary μ (fun t ω => ∑ i ∈ J, c i * X (t - τ i) ω) := by
  classical
  intro n times shift
  set G : (Fin n × J → ℝ) → (Fin n → ℝ) := fun g i => ∑ k : J, c k * g (i, k) with hGdef
  have hG : Measurable G := measurable_pi_lambda _ fun i =>
    Finset.measurable_sum _ fun k _ => (measurable_pi_apply _).const_mul _
  have h1 : (fun ω (i : Fin n) => ∑ k ∈ J, c k * X (times i + shift - τ k) ω)
      = G ∘ (fun ω (q : Fin n × J) => X ((times q.1 - τ q.2) + shift) ω) := by
    funext ω i
    simp only [G, Function.comp]
    rw [← Finset.sum_coe_sort J]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show times i + shift - τ k = times i - τ k + shift by ring]
  have h0 : (fun ω (i : Fin n) => ∑ k ∈ J, c k * X (times i - τ k) ω)
      = G ∘ (fun ω (q : Fin n × J) => X (times q.1 - τ q.2) ω) := by
    funext ω i
    simp only [G, Function.comp]
    rw [← Finset.sum_coe_sort J]
  have hm1 : AEMeasurable (fun ω (q : Fin n × J) => X ((times q.1 - τ q.2) + shift) ω) μ :=
    aemeasurable_pi_lambda _ fun q => hXm _
  have hm0 : AEMeasurable (fun ω (q : Fin n × J) => X (times q.1 - τ q.2) ω) μ :=
    aemeasurable_pi_lambda _ fun q => hXm _
  have h := stat_fintype X hX hXm (Fin n × J) (fun q => times q.1 - τ q.2) shift
  show Measure.map (fun ω (i : Fin n) => ∑ k ∈ J, c k * X (times i + shift - τ k) ω) μ
    = Measure.map (fun ω (i : Fin n) => ∑ k ∈ J, c k * X (times i - τ k) ω) μ
  rw [h1, h0, ← AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hm1,
    ← AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hm0, h]

/-- Summable mean-square errors give almost sure convergence. -/
lemma ae_tendsto_of_sq (g : ℕ → Ω → ℝ) (hg : ∀ M, AEMeasurable (g M) μ)
    (hint : ∀ M, Integrable (fun ω => g M ω ^ 2) μ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ M, ∫ ω, g M ω ^ 2 ∂μ ≤ B * (1 / 2) ^ M) :
    ∀ᵐ ω ∂μ, Tendsto (fun M => g M ω) atTop (𝓝 0) := by
  have hmeas : ∀ M, AEMeasurable (fun ω => ENNReal.ofReal (g M ω ^ 2)) μ :=
    fun M => ((hg M).pow_const 2).ennreal_ofReal
  have hsm : Summable fun M : ℕ => B * (1 / 2 : ℝ) ^ M := summable_geometric_two.mul_left B
  have h1 : ∫⁻ ω, ∑' M, ENNReal.ofReal (g M ω ^ 2) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum hmeas]
    have hle : ∑' M, ∫⁻ ω, ENNReal.ofReal (g M ω ^ 2) ∂μ
        ≤ ∑' M : ℕ, ENNReal.ofReal (B * (1 / 2) ^ M) := by
      refine ENNReal.tsum_le_tsum fun M => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hint M)
        (Eventually.of_forall fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hb M)
    refine ne_top_of_le_ne_top ?_ hle
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun M => by positivity) hsm]
    exact ENNReal.ofReal_ne_top
  have h2 := ae_lt_top' (AEMeasurable.tsum hmeas) h1
  filter_upwards [h2] with ω hω
  have h3 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h4 : Tendsto (fun M => g M ω ^ 2) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
    refine this.congr fun M => ?_
    simp [ENNReal.toReal_ofReal (sq_nonneg _)]
  have h5 : Tendsto (fun M => |g M ω|) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h4
    rw [Real.sqrt_zero] at this
    refine this.congr fun M => ?_
    simp [Real.sqrt_sq_eq_abs]
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h5

lemma stat_limit [IsProbabilityMeasure μ] (Z : ℕ → ℤ → Ω → ℝ) (W : ℤ → Ω → ℝ)
    (hZ : ∀ M, stationary μ (Z M)) (hZm : ∀ M t, AEMeasurable (Z M t) μ)
    (hWm : ∀ t, AEMeasurable (W t) μ)
    (hint : ∀ M t, Integrable (fun ω => (Z M t ω - W t ω) ^ 2) μ)
    (hlim : ∀ t, Tendsto (fun M => ∫ ω, (Z M t ω - W t ω) ^ 2 ∂μ) atTop (𝓝 0)) :
    stationary μ W := by
  intro n times shift
  have key : ∀ (tm : Fin n → ℤ) (f : BoundedContinuousFunction (Fin n → ℝ) ℝ),
      Tendsto (fun M => ∫ ω, f (fun i => Z M (tm i) ω) ∂μ) atTop
        (𝓝 (∫ ω, f (fun i => W (tm i) ω) ∂μ)) := by
    intro tm f
    apply tendsto_of_subseq_tendsto
    intro ns hns
    set E : ℕ → ℝ := fun M => ∑ i, ∫ ω, (Z M (tm i) ω - W (tm i) ω) ^ 2 ∂μ with hE
    have hEt : Tendsto E atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ => hlim (tm i)
      simpa using this
    have hex : ∀ k : ℕ, ∃ m, E (ns m) ≤ (1 / 2 : ℝ) ^ k := fun k =>
      ((hEt.comp hns).eventually (ge_mem_nhds (by positivity))).exists
    choose ms hms using hex
    refine ⟨ms, ?_⟩
    have hae : ∀ i, ∀ᵐ ω ∂μ,
        Tendsto (fun k => Z (ns (ms k)) (tm i) ω - W (tm i) ω) atTop (𝓝 0) := by
      intro i
      refine ae_tendsto_of_sq (fun k ω => Z (ns (ms k)) (tm i) ω - W (tm i) ω)
        (fun k => (hZm _ _).sub (hWm _)) (fun k => hint _ _) 1 zero_le_one fun k => ?_
      rw [one_mul]
      refine le_trans ?_ (hms k)
      exact Finset.single_le_sum
        (f := fun i => ∫ ω, (Z (ns (ms k)) (tm i) ω - W (tm i) ω) ^ 2 ∂μ)
        (fun i _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) ?_ (integrable_const _) ?_ ?_
    · intro k
      exact (f.continuous.measurable.comp_aemeasurable
        (aemeasurable_pi_lambda _ fun i => hZm _ _)).aestronglyMeasurable
    · intro k
      exact Eventually.of_forall fun ω => f.norm_coe_le_norm _
    · filter_upwards [ae_all_iff.2 hae] with ω hω
      refine (f.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
      have := (hω i).add_const (W (tm i) ω)
      simpa using this
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (aemeasurable_pi_lambda _ fun i => hWm _) f.continuous.aestronglyMeasurable,
    integral_map (aemeasurable_pi_lambda _ fun i => hWm _) f.continuous.aestronglyMeasurable]
  refine tendsto_nhds_unique (key (fun i => times i + shift) f) ?_
  have hM : ∀ M, ∫ ω, f (fun i => Z M (times i + shift) ω) ∂μ
      = ∫ ω, f (fun i => Z M (times i) ω) ∂μ := by
    intro M
    rw [← integral_map (φ := fun ω i => Z M (times i + shift) ω)
        (aemeasurable_pi_lambda _ fun i => hZm M _) f.continuous.aestronglyMeasurable,
      hZ M n times shift,
      integral_map (aemeasurable_pi_lambda _ fun i => hZm M _) f.continuous.aestronglyMeasurable]
  simp_rw [hM]
  exact key times f

/-- Mean square of a finite combination of uncorrelated variables. -/
lemma int_sq_comb (e : ℤ → Ω → ℝ) (hm : ∀ t, Measurable (e t))
    (hint : ∀ t, Integrable (fun ω => e t ω ^ 2) μ)
    (horth : ∀ s t, s ≠ t → (∫ ω, e s ω * e t ω ∂μ) = 0)
    (κ : Type) (J : Finset κ) (c : κ → ℝ) (τ : κ → ℤ) (hinj : Set.InjOn τ J) :
    Integrable (fun ω => (∑ i ∈ J, c i * e (τ i) ω) ^ 2) μ ∧
      ∫ ω, (∑ i ∈ J, c i * e (τ i) ω) ^ 2 ∂μ = ∑ i ∈ J, c i ^ 2 * ∫ ω, e (τ i) ω ^ 2 ∂μ := by
  classical
  have hL : ∀ u, MemLp (e u) 2 μ := fun u =>
    (memLp_two_iff_integrable_sq (hm u).aestronglyMeasurable).2 (hint u)
  have hprod : ∀ u v, Integrable (fun ω => e u ω * e v ω) μ := fun u v =>
    (hL u).integrable_mul (hL v)
  have hexp : ∀ ω, (∑ i ∈ J, c i * e (τ i) ω) ^ 2
      = ∑ i ∈ J, ∑ i' ∈ J, (c i * c i') * (e (τ i) ω * e (τ i') ω) := by
    intro ω
    rw [pow_two, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  have hi : ∀ i i', Integrable (fun ω => (c i * c i') * (e (τ i) ω * e (τ i') ω)) μ :=
    fun i i' => (hprod _ _).const_mul _
  constructor
  · simp_rw [hexp]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ => hi i i'
  · simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ => hi i i']
    refine Finset.sum_congr rfl fun i hiJ => ?_
    rw [integral_finsetSum _ fun i' _ => hi i i']
    rw [Finset.sum_eq_single i]
    · rw [integral_const_mul]
      congr 1
      · ring
      · exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
    · intro i' hi' hne
      rw [integral_const_mul, horth _ _ (fun h => hne (hinj hi' hiJ h.symm)), mul_zero]
    · intro h
      exact absurd hiJ h

section main

variable (a : ℕ → ℝ) (e X : ℤ → Ω → ℝ)
  (hm : ∀ t, Measurable (e t)) (hint : ∀ t, Integrable (fun ω => e t ω ^ 2) μ)
  (horth : ∀ s t, s ≠ t → (∫ ω, e s ω * e t ω ∂μ) = 0)
  (hXm : ∀ t, Measurable (X t)) (hXint : ∀ t, Integrable (fun ω => X t ω ^ 2) μ)

/-- partial sums -/
def P (a : ℕ → ℝ) (e : ℤ → Ω → ℝ) (n : ℕ) (t : ℤ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range n, a j * e (t - (j : ℤ)) ω

include hm in
lemma P_meas (n : ℕ) (t : ℤ) : Measurable (P a e n t) :=
  Finset.measurable_sum _ fun _ _ => (hm _).const_mul _

include hm hint horth in
lemma P_int (n : ℕ) (t : ℤ) :
    Integrable (fun ω => P a e n t ω ^ 2) μ ∧
      ∫ ω, P a e n t ω ^ 2 ∂μ
        = ∑ j ∈ Finset.range n, a j ^ 2 * ∫ ω, e (t - (j : ℤ)) ω ^ 2 ∂μ :=
  int_sq_comb e hm hint horth ℕ (Finset.range n) a (fun j => t - (j : ℤ))
    (fun _ _ _ _ h => by simpa using h)

/-- square-integrability of a difference of two square-integrable functions -/
lemma int_sq_sub (f g : Ω → ℝ) (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hf2 : Integrable (fun ω => f ω ^ 2) μ) (hg2 : Integrable (fun ω => g ω ^ 2) μ) :
    Integrable (fun ω => (f ω - g ω) ^ 2) μ := by
  have h1 := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hf2
  have h2 := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 hg2
  exact (memLp_two_iff_integrable_sq (hf.sub hg).aestronglyMeasurable).1 (h1.sub h2)

include hm hint horth hXm hXint in
lemma XP_int (t : ℤ) (n : ℕ) : Integrable (fun ω => (X t ω - P a e n t ω) ^ 2) μ :=
  int_sq_sub (X t) (P a e n t) (hXm t).aemeasurable (P_meas a e hm n t).aemeasurable
    (hXint t) (P_int a e hm hint horth n t).1

include hm hint horth hXm hXint in
/-- under stationarity of `X` and `a ≠ 0` the variances are bounded -/
lemma var_bdd
    (hlim : ∀ t : ℤ, Tendsto (fun n : ℕ => ∫ ω, (X t ω - P a e n t ω) ^ 2 ∂μ) atTop (𝓝 0))
    (hne : ∃ j, a j ≠ 0) (hX : stationary μ X) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℤ, ∫ ω, e u ω ^ 2 ∂μ ≤ B := by
  classical
  obtain ⟨m₀, hm₀⟩ := hne
  set V : ℝ := ∫ ω, X 0 ω ^ 2 ∂μ with hV
  have hVt : ∀ t : ℤ, ∫ ω, X t ω ^ 2 ∂μ = V := by
    intro t
    have h := hX 1 (fun _ => 0) t
    have hg : Measurable (fun x : Fin 1 → ℝ => x 0 ^ 2) := (measurable_pi_apply 0).pow_const 2
    have h1 := integral_map (μ := μ) (φ := fun ω (_ : Fin 1) => X (0 + t) ω)
      (aemeasurable_pi_lambda _ fun _ => (hXm _).aemeasurable) hg.aestronglyMeasurable
    have h2 := integral_map (μ := μ) (φ := fun ω (_ : Fin 1) => X 0 ω)
      (aemeasurable_pi_lambda _ fun _ => (hXm _).aemeasurable) hg.aestronglyMeasurable
    rw [h] at h1
    rw [h1] at h2
    simpa using h2
  have hV0 : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have ha2 : 0 < a m₀ ^ 2 := by positivity
  refine ⟨(2 + 2 * V) / a m₀ ^ 2, by positivity, fun u => ?_⟩
  set t : ℤ := u + m₀ with ht
  obtain ⟨n, hn1, hn2⟩ := (((hlim t).eventually (ge_mem_nhds (zero_lt_one))).and
    (eventually_gt_atTop m₀)).exists
  have hXP := XP_int a e X hm hint horth hXm hXint t n
  have hP := P_int a e hm hint horth n t
  have hpt : ∀ ω, P a e n t ω ^ 2 ≤ 2 * (X t ω - P a e n t ω) ^ 2 + 2 * X t ω ^ 2 := by
    intro ω
    nlinarith [sq_nonneg (2 * X t ω - P a e n t ω)]
  have hle : ∫ ω, P a e n t ω ^ 2 ∂μ ≤ 2 * 1 + 2 * V := by
    calc ∫ ω, P a e n t ω ^ 2 ∂μ
        ≤ ∫ ω, (2 * (X t ω - P a e n t ω) ^ 2 + 2 * X t ω ^ 2) ∂μ :=
          integral_mono hP.1 ((hXP.const_mul 2).add ((hXint t).const_mul 2)) hpt
      _ = 2 * ∫ ω, (X t ω - P a e n t ω) ^ 2 ∂μ + 2 * ∫ ω, X t ω ^ 2 ∂μ := by
          rw [integral_add (hXP.const_mul 2) ((hXint t).const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ 2 * 1 + 2 * V := by
          rw [hVt t]
          linarith
  have hsingle : a m₀ ^ 2 * ∫ ω, e (t - (m₀ : ℤ)) ω ^ 2 ∂μ ≤ ∫ ω, P a e n t ω ^ 2 ∂μ := by
    rw [hP.2]
    exact Finset.single_le_sum (f := fun j : ℕ => a j ^ 2 * ∫ ω, e (t - (j : ℤ)) ω ^ 2 ∂μ)
      (fun j _ => mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
      (Finset.mem_range.2 hn2)
  have hu : t - (m₀ : ℤ) = u := by rw [ht]; ring
  rw [hu] at hsingle
  rw [le_div_iff₀ ha2]
  linarith

include hm hint horth in
/-- mean-square error of a two-sided finite filter of the partial sums against an innovation -/
lemma filter_err_P (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ u : ℤ, ∫ ω, e u ω ^ 2 ∂μ ≤ B)
    (F : Finset ℤ) (p : ℤ → ℝ) (n₀ : ℕ) (η : ℝ)
    (hA : ∀ n, n₀ ≤ n → ∀ G : Finset ℤ,
      ∑ m ∈ G, (∑ k ∈ F, p k * (∑ j ∈ Finset.range n, if m - k = (j : ℤ) then a j else 0)
        - if m = 0 then 1 else 0) ^ 2 ≤ η) (t : ℤ) (n : ℕ) (hn : n₀ ≤ n) :
    Integrable (fun ω => (∑ k ∈ F, p k * P a e n (t - k) ω - e t ω) ^ 2) μ ∧
      ∫ ω, (∑ k ∈ F, p k * P a e n (t - k) ω - e t ω) ^ 2 ∂μ ≤ B * η := by
  classical
  set G : Finset ℤ := (F ×ˢ Finset.range n).image (fun q => q.1 + (q.2 : ℤ)) ∪ {0} with hG
  set z : ℤ → ℝ := fun m =>
    ∑ k ∈ F, p k * (∑ j ∈ Finset.range n, if m - k = (j : ℤ) then a j else 0)
      - if m = 0 then 1 else 0 with hz
  have h0G : (0 : ℤ) ∈ G := by rw [hG]; simp
  have hkjG : ∀ k ∈ F, ∀ j ∈ Finset.range n, k + (j : ℤ) ∈ G := by
    intro k hk j hj
    rw [hG]
    apply Finset.mem_union_left
    exact Finset.mem_image.2 ⟨(k, j), Finset.mem_product.2 ⟨hk, hj⟩, rfl⟩
  have hid : ∀ ω, ∑ k ∈ F, p k * P a e n (t - k) ω - e t ω = ∑ m ∈ G, z m * e (t - m) ω := by
    intro ω
    have hsecond : ∑ m ∈ G, (if m = 0 then (1 : ℝ) else 0) * e (t - m) ω = e t ω := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro m _ hm0
        simp [hm0]
      · intro h
        exact absurd h0G h
    have hfirst : ∑ m ∈ G,
        (∑ k ∈ F, p k * (∑ j ∈ Finset.range n, if m - k = (j : ℤ) then a j else 0))
          * e (t - m) ω = ∑ k ∈ F, p k * P a e n (t - k) ω := by
      have e1 : ∀ m, (∑ k ∈ F, p k * (∑ j ∈ Finset.range n, if m - k = (j : ℤ) then a j else 0))
          * e (t - m) ω
          = ∑ k ∈ F, ∑ j ∈ Finset.range n,
              p k * (if m - k = (j : ℤ) then a j else 0) * e (t - m) ω := by
        intro m
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [e1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.sum_comm]
      unfold P
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.sum_eq_single (k + (j : ℤ))]
      · rw [if_pos (by ring), show t - (k + (j : ℤ)) = t - k - (j : ℤ) by ring]
        ring
      · intro m _ hmne
        rw [if_neg (fun h => hmne (by omega))]
        ring
      · intro h
        exact absurd (hkjG k hk j hj) h
    simp only [hz, sub_mul, Finset.sum_sub_distrib]
    rw [hfirst, hsecond]
  have h := int_sq_comb e hm hint horth ℤ G z (fun m => t - m)
    (fun i _ j _ h => by simpa using h)
  simp_rw [hid]
  refine ⟨h.1, ?_⟩
  rw [h.2]
  calc ∑ m ∈ G, z m ^ 2 * ∫ ω, e (t - m) ω ^ 2 ∂μ
      ≤ ∑ m ∈ G, z m ^ 2 * B :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hB _) (sq_nonneg _)
    _ = B * ∑ m ∈ G, z m ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    _ ≤ B * η := mul_le_mul_of_nonneg_left (hA n hn G) hB0

include hm hint horth hXm hXint in
/-- mean-square error of a two-sided finite filter of `X` against an innovation -/
lemma filter_err
    (hlim : ∀ t : ℤ, Tendsto (fun n : ℕ => ∫ ω, (X t ω - P a e n t ω) ^ 2 ∂μ) atTop (𝓝 0))
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ u : ℤ, ∫ ω, e u ω ^ 2 ∂μ ≤ B)
    (F : Finset ℤ) (p : ℤ → ℝ) (n₀ : ℕ) (η : ℝ) (hη : 0 < η)
    (hA : ∀ n, n₀ ≤ n → ∀ G : Finset ℤ,
      ∑ m ∈ G, (∑ k ∈ F, p k * (∑ j ∈ Finset.range n, if m - k = (j : ℤ) then a j else 0)
        - if m = 0 then 1 else 0) ^ 2 ≤ η) (t : ℤ) :
    Integrable (fun ω => (∑ k ∈ F, p k * X (t - k) ω - e t ω) ^ 2) μ ∧
      ∫ ω, (∑ k ∈ F, p k * X (t - k) ω - e t ω) ^ 2 ∂μ ≤ (2 * B + 2) * η := by
  classical
  set D : ℕ → ℝ := fun n => ∑ k ∈ F, (F.card : ℝ) * p k ^ 2 *
    ∫ ω, (X (t - k) ω - P a e n (t - k) ω) ^ 2 ∂μ with hD
  have hDt : Tendsto D atTop (𝓝 0) := by
    have := tendsto_finsetSum F fun k _ => ((hlim (t - k)).const_mul ((F.card : ℝ) * p k ^ 2))
    simpa using this
  obtain ⟨n, hn1, hn2⟩ := ((hDt.eventually (ge_mem_nhds hη)).and (eventually_ge_atTop n₀)).exists
  have hu := filter_err_P a e hm hint horth B hB0 hB F p n₀ η hA t n hn2
  have hXP := fun k => XP_int a e X hm hint horth hXm hXint (t - k) n
  have hvpt : ∀ ω, (∑ k ∈ F, p k * (X (t - k) ω - P a e n (t - k) ω)) ^ 2
      ≤ ∑ k ∈ F, (F.card : ℝ) * p k ^ 2 * (X (t - k) ω - P a e n (t - k) ω) ^ 2 := by
    intro ω
    have := sq_sum_le_card_mul_sum_sq (s := F)
      (f := fun k => p k * (X (t - k) ω - P a e n (t - k) ω))
    rw [Finset.mul_sum] at this
    exact this.trans (le_of_eq (Finset.sum_congr rfl fun k _ => by ring))
  have hvsum_int : Integrable (fun ω => ∑ k ∈ F, (F.card : ℝ) * p k ^ 2 *
      (X (t - k) ω - P a e n (t - k) ω) ^ 2) μ :=
    integrable_finsetSum _ fun k _ => (hXP k).const_mul _
  have hYm : AEMeasurable (fun ω => ∑ k ∈ F, p k * X (t - k) ω) μ :=
    (Finset.measurable_sum F fun k _ => (hXm (t - k)).const_mul (p k)).aemeasurable
  have hY2 : Integrable (fun ω => (∑ k ∈ F, p k * X (t - k) ω) ^ 2) μ := by
    refine Integrable.mono' (g := fun ω => ∑ k ∈ F, (F.card : ℝ) * p k ^ 2 * X (t - k) ω ^ 2)
      (integrable_finsetSum _ fun k _ => (hXint _).const_mul _)
      (hYm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := sq_sum_le_card_mul_sum_sq (s := F) (f := fun k => p k * X (t - k) ω)
    rw [Finset.mul_sum] at this
    exact this.trans (le_of_eq (Finset.sum_congr rfl fun k _ => by ring))
  have hint1 : Integrable (fun ω => (∑ k ∈ F, p k * X (t - k) ω - e t ω) ^ 2) μ :=
    int_sq_sub _ (e t) hYm (hm t).aemeasurable hY2 (hint t)
  refine ⟨hint1, ?_⟩
  have hpt : ∀ ω, (∑ k ∈ F, p k * X (t - k) ω - e t ω) ^ 2
      ≤ 2 * (∑ k ∈ F, p k * P a e n (t - k) ω - e t ω) ^ 2
        + 2 * ∑ k ∈ F, (F.card : ℝ) * p k ^ 2 * (X (t - k) ω - P a e n (t - k) ω) ^ 2 := by
    intro ω
    have h1 : ∑ k ∈ F, p k * X (t - k) ω - e t ω
        = (∑ k ∈ F, p k * P a e n (t - k) ω - e t ω)
          + ∑ k ∈ F, p k * (X (t - k) ω - P a e n (t - k) ω) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [h1]
    have h3 := hvpt ω
    nlinarith [sq_nonneg ((∑ k ∈ F, p k * P a e n (t - k) ω - e t ω)
      - ∑ k ∈ F, p k * (X (t - k) ω - P a e n (t - k) ω))]
  calc ∫ ω, (∑ k ∈ F, p k * X (t - k) ω - e t ω) ^ 2 ∂μ
      ≤ ∫ ω, (2 * (∑ k ∈ F, p k * P a e n (t - k) ω - e t ω) ^ 2
        + 2 * ∑ k ∈ F, (F.card : ℝ) * p k ^ 2 * (X (t - k) ω - P a e n (t - k) ω) ^ 2) ∂μ :=
        integral_mono hint1 ((hu.1.const_mul 2).add (hvsum_int.const_mul 2)) hpt
    _ = 2 * ∫ ω, (∑ k ∈ F, p k * P a e n (t - k) ω - e t ω) ^ 2 ∂μ + 2 * D n := by
        rw [integral_add (hu.1.const_mul 2) (hvsum_int.const_mul 2), integral_const_mul,
          integral_const_mul, integral_finsetSum _ fun k _ => (hXP k).const_mul _]
        simp only [hD, integral_const_mul]
    _ ≤ (2 * B + 2) * η := by
        have := hu.2
        nlinarith

include hm hint horth hXm hXint in
theorem converse [IsProbabilityMeasure μ]
    (hlim : ∀ t : ℤ, Tendsto (fun n : ℕ => ∫ ω, (X t ω - P a e n t ω) ^ 2 ∂μ) atTop (𝓝 0))
    (ha : Summable fun j => a j ^ 2) (hne : ∃ j, a j ≠ 0)
    (hX : stationary μ X) : stationary μ e := by
  classical
  obtain ⟨B, hB0, hB⟩ := var_bdd a e X hm hint horth hXm hXint hlim hne hX
  have hex : ∀ M : ℕ, ∃ (F : Finset ℤ) (p : ℤ → ℝ) (n₀ : ℕ), ∀ n, n₀ ≤ n → ∀ G : Finset ℤ,
      ∑ m ∈ G, (∑ k ∈ F, p k * (∑ j ∈ Finset.range n, if m - k = (j : ℤ) then a j else 0)
        - if m = 0 then 1 else 0) ^ 2 ≤ (1 / 2 : ℝ) ^ M :=
    fun M => approx a ha hne ((1 / 2 : ℝ) ^ M) (by positivity)
  choose F p n₀ hA using hex
  set Z : ℕ → ℤ → Ω → ℝ := fun M t ω => ∑ k ∈ F M, p M k * X (t - k) ω with hZ
  have hZstat : ∀ M, stationary μ (Z M) := fun M =>
    stat_comb X hX (fun t => (hXm t).aemeasurable) ℤ (F M) (p M) (fun k => k)
  have hZm : ∀ M t, AEMeasurable (Z M t) μ := fun M t =>
    (Finset.measurable_sum (F M) fun k _ => (hXm (t - k)).const_mul (p M k)).aemeasurable
  have herr := fun M t => filter_err a e X hm hint horth hXm hXint hlim B hB0 hB (F M) (p M)
    (n₀ M) ((1 / 2 : ℝ) ^ M) (by positivity) (hA M) t
  refine stat_limit Z e hZstat hZm (fun t => (hm t).aemeasurable) (fun M t => (herr M t).1)
    fun t => ?_
  have hgeo : Tendsto (fun M : ℕ => (2 * B + 2) * (1 / 2 : ℝ) ^ M) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * B + 2)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeo
    (fun M => integral_nonneg fun _ => sq_nonneg _) (fun M => (herr M t).2)

include hm hint horth hXm hXint in
theorem forward [IsProbabilityMeasure μ]
    (hlim : ∀ t : ℤ, Tendsto (fun n : ℕ => ∫ ω, (X t ω - P a e n t ω) ^ 2 ∂μ) atTop (𝓝 0))
    (he : stationary μ e) : stationary μ X := by
  have hZstat : ∀ n, stationary μ (P a e n) := fun n =>
    stat_comb e he (fun t => (hm t).aemeasurable) ℕ (Finset.range n) a (fun j => (j : ℤ))
  refine stat_limit (P a e) X hZstat (fun n t => (P_meas a e hm n t).aemeasurable)
    (fun t => (hXm t).aemeasurable) (fun n t => ?_) fun t => ?_
  · have := XP_int a e X hm hint horth hXm hXint t n
    refine this.congr (Eventually.of_forall fun ω => ?_)
    show (X t ω - P a e n t ω) ^ 2 = (P a e n t ω - X t ω) ^ 2
    ring
  · refine (hlim t).congr fun n => ?_
    exact integral_congr_ae (Eventually.of_forall fun ω => by
      show (X t ω - P a e n t ω) ^ 2 = (P a e n t ω - X t ω) ^ 2
      ring)

end main

theorem main_proof : type_of% @OMA.S_mo_428247_c2.main := by
  intro Ω _ μ hμ a e X ha hne hm hint _ horth hXm hXint hlim
  have := hμ
  exact ⟨converse a e X hm hint horth hXm hXint hlim ha hne,
    forward a e X hm hint horth hXm hXint hlim⟩

end OMA.P_mo_428247_c2

theorem OMA.solution : type_of% @OMA.S_mo_428247_c2.main := OMA.P_mo_428247_c2.main_proof
