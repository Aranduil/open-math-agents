import OMAStatements.S_mo_337832_c2
import Mathlib

/-!
Proof of the corrected edition. For the left inverse take `x = a⋆a` and a cut-off `χ` equal to
`1` near `0`; with `z = χ(x)` one has `z = (1 - b a) z + b (a z)` and `‖a z‖² = ‖z x z‖`, so
`z` lies within `1/2` of `𝒥_k`, and then `z^n` within `2^{-n}`. A function `ψ` with `ψ χ = ψ`
gives `ψ(x) = ψ(x) z^n`, hence `ψ(x)` is in the closure of `𝒥_k`, so in `𝒥_k`; and
`h(x) a⋆ a = 1 - ψ(x)`. The right inverse uses `a a⋆` in the same way.
-/

namespace OMA.P_mo_337832_c2

variable {𝒜 : Type} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]

/-- Cut-off: `1` on `t ≤ e`, `0` on `t ≥ 2e`. -/
noncomputable def chi (e t : ℝ) : ℝ := max 0 (min 1 (2 - t / e))

/-- `1 - t / max t e`, which vanishes for `t ≥ e`. -/
noncomputable def psi (e t : ℝ) : ℝ := 1 - t / max t e

/-- A bounded inverse of `t` away from `0`. -/
noncomputable def hinv (e t : ℝ) : ℝ := 1 / max t e

lemma chi_cont (e : ℝ) : Continuous (chi e) := by
  unfold chi; fun_prop

lemma max_pos' {e : ℝ} (he : 0 < e) (t : ℝ) : max t e ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le he (le_max_right _ _))

lemma psi_cont {e : ℝ} (he : 0 < e) : Continuous (psi e) := by
  unfold psi
  exact continuous_const.sub
    (continuous_id.div (continuous_id.max continuous_const) (max_pos' he))

lemma hinv_cont {e : ℝ} (he : 0 < e) : Continuous (hinv e) := by
  unfold hinv
  exact continuous_const.div (continuous_id.max continuous_const) (max_pos' he)

lemma chi_bound {e : ℝ} (he : 0 < e) {t : ℝ} (ht : 0 ≤ t) :
    ‖chi e t * t * chi e t‖ ≤ 2 * e := by
  have h0 : 0 ≤ chi e t := le_max_left _ _
  have h1 : chi e t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rcases le_or_gt t (2 * e) with h | h
  · have hc : chi e t * chi e t ≤ 1 := by nlinarith
    calc chi e t * t * chi e t = (chi e t * chi e t) * t := by ring
      _ ≤ 1 * t := mul_le_mul_of_nonneg_right hc ht
      _ ≤ 2 * e := by linarith
  · have hneg : 2 - t / e ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ he]; linarith
    have hz : chi e t = 0 := max_eq_left (min_le_of_right_le hneg)
    rw [hz]; linarith

lemma psi_chi {e : ℝ} (he : 0 < e) {t : ℝ} : psi e t * chi e t = psi e t := by
  rcases le_or_gt t e with h | h
  · have h2 : 1 ≤ 2 - t / e := by
      have : t / e ≤ 1 := (div_le_one he).2 h
      linarith
    have hc : chi e t = 1 := by
      unfold chi; rw [min_eq_left h2, max_eq_right zero_le_one]
    rw [hc, mul_one]
  · have hp : psi e t = 0 := by
      unfold psi
      rw [max_eq_left h.le, div_self (ne_of_gt (lt_trans he h)), sub_self]
    rw [hp, zero_mul]

lemma hinv_mul (e t : ℝ) : hinv e t * t = 1 - psi e t := by
  unfold hinv psi; ring

lemma mul_hinv (e t : ℝ) : t * hinv e t = 1 - psi e t := by
  unfold hinv psi; ring

/-- `‖χ(x) x χ(x)‖ ≤ 2e` for `x ≥ 0`. -/
lemma est {e : ℝ} (he : 0 < e) (x : 𝒜) (hx : 0 ≤ x) :
    ‖cfc (chi e) x * x * cfc (chi e) x‖ ≤ 2 * e := by
  have hc := (chi_cont e).continuousOn (s := spectrum ℝ x)
  have hcid : ContinuousOn (fun t => chi e t * t) (spectrum ℝ x) :=
    ((chi_cont e).mul continuous_id).continuousOn
  have heq : cfc (chi e) x * x * cfc (chi e) x = cfc (fun t => chi e t * t * chi e t) x := by
    rw [cfc_mul (fun t => chi e t * t) (chi e) x hcid hc,
      cfc_mul (chi e) (fun t => t) x hc continuousOn_id, cfc_id' ℝ x]
  rw [heq]
  exact norm_cfc_le (by linarith) fun t ht => chi_bound he (spectrum_nonneg_of_nonneg hx ht)

/-- If `χ(x)` is within `1/2` of a closed ideal, then `ψ(x)` lies in it. -/
lemma core (J : TwoSidedIdeal 𝒜) (hJ : IsClosed (J : Set 𝒜)) {e : ℝ} (he : 0 < e) (x : 𝒜)
    (hx : 0 ≤ x) (hz : ∃ j ∈ J, ‖cfc (chi e) x - j‖ ≤ 1 / 2) : cfc (psi e) x ∈ J := by
  set z := cfc (chi e) x with hzdef
  set w := cfc (psi e) x with hwdef
  have hwz : w * z = w := by
    rw [hwdef, hzdef, ← cfc_mul (psi e) (chi e) x (psi_cont he).continuousOn
      (chi_cont e).continuousOn]
    exact cfc_congr fun t _ => psi_chi he
  have hwpow : ∀ n : ℕ, w * z ^ n = w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, ih, hwz]
  have hpow : ∀ n : ℕ, ∃ j ∈ J, ‖z ^ (n + 1) - j‖ ≤ (1 / 2) ^ (n + 1) := by
    intro n
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      obtain ⟨j1, hj1, h1⟩ := ih
      obtain ⟨j2, hj2, h2⟩ := hz
      refine ⟨j1 * z + (z ^ (n + 1) - j1) * j2,
        J.add_mem (J.mul_mem_right _ _ hj1) (J.mul_mem_left _ _ hj2), ?_⟩
      have hid : z ^ (n + 1 + 1) - (j1 * z + (z ^ (n + 1) - j1) * j2) =
          (z ^ (n + 1) - j1) * (z - j2) := by
        rw [pow_succ z (n + 1)]; noncomm_ring
      rw [hid]
      calc ‖(z ^ (n + 1) - j1) * (z - j2)‖ ≤ ‖z ^ (n + 1) - j1‖ * ‖z - j2‖ := norm_mul_le _ _
        _ ≤ (1 / 2) ^ (n + 1) * (1 / 2) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = (1 / 2) ^ (n + 1 + 1) := by ring
  suffices hcl : w ∈ closure (J : Set 𝒜) by rwa [hJ.closure_eq] at hcl
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hq : 0 < ε / (‖w‖ + 1) := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hq (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨j, hj, hjn⟩ := hpow n
  refine ⟨w * j, J.mul_mem_left _ _ hj, ?_⟩
  have hle : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
  have hlt : (‖w‖ + 1) * (1 / 2 : ℝ) ^ n < ε := by
    rw [lt_div_iff₀ (by positivity)] at hn; linarith
  rw [dist_eq_norm]
  calc ‖w - w * j‖ = ‖w * (z ^ (n + 1) - j)‖ := by
        rw [mul_sub, hwpow]
    _ ≤ ‖w‖ * ‖z ^ (n + 1) - j‖ := norm_mul_le _ _
    _ ≤ ‖w‖ * (1 / 2) ^ (n + 1) := mul_le_mul_of_nonneg_left hjn (norm_nonneg _)
    _ ≤ (‖w‖ + 1) * (1 / 2) ^ n := by
        have : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
        nlinarith [norm_nonneg w]
    _ < ε := hlt

lemma half_bound {u v M e : ℝ} (hu : 0 ≤ u) (huM : u ≤ M) (hv : 0 ≤ v) (hve : v * v ≤ 2 * e)
    (hMe : M ^ 2 * (2 * e) ≤ 1 / 4) : u * v ≤ 1 / 2 := by
  have hM : 0 ≤ M := hu.trans huM
  have h1 : (u * v) ^ 2 ≤ 1 / 4 := by
    have : u ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hu huM 2
    calc (u * v) ^ 2 = u ^ 2 * (v * v) := by ring
      _ ≤ M ^ 2 * (2 * e) := mul_le_mul this hve (by positivity) (by positivity)
      _ ≤ 1 / 4 := hMe
  nlinarith [mul_nonneg hu hv]

/-- A left inverse modulo `J`, built from `a` and `e` only. -/
lemma left_inv (J : TwoSidedIdeal 𝒜) (hJ : IsClosed (J : Set 𝒜)) {a b : 𝒜} {M e : ℝ}
    (he : 0 < e) (hMe : M ^ 2 * (2 * e) ≤ 1 / 4) (hb : ‖b‖ ≤ M) (hba : b * a - 1 ∈ J) :
    cfc (hinv e) (star a * a) * star a * a - 1 ∈ J := by
  set x := star a * a with hxdef
  have hx : 0 ≤ x := star_mul_self_nonneg a
  have hw : cfc (psi e) x ∈ J := by
    refine core J hJ he x hx ⟨-((b * a - 1) * cfc (chi e) x),
      J.neg_mem (J.mul_mem_right _ _ hba), ?_⟩
    set z := cfc (chi e) x
    have hzs : star z = z := (cfc_predicate (chi e) x).star_eq
    have hid : z - -((b * a - 1) * z) = b * (a * z) := by noncomm_ring
    rw [hid]
    have haz : ‖a * z‖ * ‖a * z‖ ≤ 2 * e := by
      rw [← CStarRing.norm_star_mul_self, star_mul, hzs]
      have : z * star a * (a * z) = z * x * z := by rw [hxdef]; noncomm_ring
      rw [this]; exact est he x hx
    calc ‖b * (a * z)‖ ≤ ‖b‖ * ‖a * z‖ := norm_mul_le _ _
      _ ≤ 1 / 2 := half_bound (norm_nonneg _) hb (norm_nonneg _) haz hMe
  have heq : cfc (hinv e) x * star a * a = 1 - cfc (psi e) x := by
    rw [mul_assoc, ← hxdef]
    have hm := cfc_mul (hinv e) (fun t => t) x (hinv_cont he).continuousOn continuousOn_id
    rw [cfc_id' ℝ x] at hm
    rw [← hm]
    rw [show (fun t => hinv e t * t) = fun t => 1 - psi e t from funext (hinv_mul e)]
    rw [cfc_sub (fun _ => (1 : ℝ)) (psi e) x continuousOn_const (psi_cont he).continuousOn,
      cfc_const_one ℝ x]
  rw [heq, sub_sub_cancel_left]
  exact J.neg_mem hw

/-- A right inverse modulo `J`, built from `a` and `e` only. -/
lemma right_inv (J : TwoSidedIdeal 𝒜) (hJ : IsClosed (J : Set 𝒜)) {a b : 𝒜} {M e : ℝ}
    (he : 0 < e) (hMe : M ^ 2 * (2 * e) ≤ 1 / 4) (hb : ‖b‖ ≤ M) (hab : a * b - 1 ∈ J) :
    a * (star a * cfc (hinv e) (a * star a)) - 1 ∈ J := by
  set x := a * star a with hxdef
  have hx : 0 ≤ x := mul_star_self_nonneg a
  have hw : cfc (psi e) x ∈ J := by
    refine core J hJ he x hx ⟨-(cfc (chi e) x * (a * b - 1)),
      J.neg_mem (J.mul_mem_left _ _ hab), ?_⟩
    set z := cfc (chi e) x
    have hzs : star z = z := (cfc_predicate (chi e) x).star_eq
    have hid : z - -(z * (a * b - 1)) = (z * a) * b := by noncomm_ring
    rw [hid]
    have hza : ‖z * a‖ * ‖z * a‖ ≤ 2 * e := by
      rw [← CStarRing.norm_self_mul_star, star_mul, hzs]
      have : z * a * (star a * z) = z * x * z := by rw [hxdef]; noncomm_ring
      rw [this]; exact est he x hx
    calc ‖z * a * b‖ ≤ ‖z * a‖ * ‖b‖ := norm_mul_le _ _
      _ = ‖b‖ * ‖z * a‖ := mul_comm _ _
      _ ≤ 1 / 2 := half_bound (norm_nonneg _) hb (norm_nonneg _) hza hMe
  have heq : a * (star a * cfc (hinv e) x) = 1 - cfc (psi e) x := by
    rw [← mul_assoc, ← hxdef]
    have hm := cfc_mul (fun t => t) (hinv e) x continuousOn_id (hinv_cont he).continuousOn
    rw [cfc_id' ℝ x] at hm
    rw [← hm]
    rw [show (fun t => t * hinv e t) = fun t => 1 - psi e t from funext (mul_hinv e)]
    rw [cfc_sub (fun _ => (1 : ℝ)) (psi e) x continuousOn_const (psi_cont he).continuousOn,
      cfc_const_one ℝ x]
  rw [heq, sub_sub_cancel_left]
  exact J.neg_mem hw

theorem part_one (𝒜 : Type) [CStarAlgebra 𝒜] (S : Type) (J : S → TwoSidedIdeal 𝒜)
    (hJ : ∀ k, IsClosed (J k : Set 𝒜)) (a : 𝒜) :
    (∃ b : 𝒜, ∀ k, a * b - 1 ∈ J k ∧ b * a - 1 ∈ J k) ↔
      ∃ M : ℝ, ∀ k, ∃ b : 𝒜, ‖b‖ ≤ M ∧ a * b - 1 ∈ J k ∧ b * a - 1 ∈ J k := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨‖b‖, fun k => ⟨b, le_rfl, hb k⟩⟩
  · rintro ⟨M, hM⟩
    let _ := CStarAlgebra.spectralOrder 𝒜
    have := CStarAlgebra.spectralOrderedRing 𝒜
    have hpos : 0 < M ^ 2 + 1 := by positivity
    set e : ℝ := 1 / (8 * (M ^ 2 + 1)) with hedef
    have he : 0 < e := by positivity
    have hMe : M ^ 2 * (2 * e) ≤ 1 / 4 := by
      have h1 : M ^ 2 * (2 * e) = (M ^ 2 / (M ^ 2 + 1)) / 4 := by
        rw [hedef]; field_simp; ring
      have h2 : M ^ 2 / (M ^ 2 + 1) ≤ 1 := (div_le_one hpos).2 (by linarith)
      rw [h1]; linarith
    set c := cfc (hinv e) (star a * a) * star a
    set d := star a * cfc (hinv e) (a * star a)
    refine ⟨c, fun k => ?_⟩
    obtain ⟨b, hbM, hab, hba⟩ := hM k
    have hc : c * a - 1 ∈ J k := left_inv (J k) (hJ k) he hMe hbM hba
    have hd : a * d - 1 ∈ J k := right_inv (J k) (hJ k) he hMe hbM hab
    refine ⟨?_, hc⟩
    have hid : a * c - 1 = -(a * c * (a * d - 1)) + a * (c * a - 1) * d + (a * d - 1) := by
      noncomm_ring
    rw [hid]
    exact (J k).add_mem ((J k).add_mem ((J k).neg_mem ((J k).mul_mem_left _ _ hd))
      ((J k).mul_mem_right _ _ ((J k).mul_mem_left _ _ hc))) hd

/-- Evaluation at `k` as a ring homomorphism. -/
noncomputable def evk (k : ℕ) : BoundedContinuousFunction ℕ ℂ →+* ℂ where
  toFun f := f k
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The ideal of sequences vanishing at `k`. -/
noncomputable def Jk (k : ℕ) : TwoSidedIdeal (BoundedContinuousFunction ℕ ℂ) :=
  TwoSidedIdeal.ker (evk k)

lemma mem_Jk (k : ℕ) (f : BoundedContinuousFunction ℕ ℂ) : f ∈ Jk k ↔ f k = 0 :=
  TwoSidedIdeal.mem_ker (evk k)

lemma norm_succ (k : ℕ) : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
  rw [show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
  push_cast; ring

lemma ne_succ (k : ℕ) : (k : ℂ) + 1 ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero k

/-- The sequence `1 / (k + 1)`. -/
noncomputable def seq : BoundedContinuousFunction ℕ ℂ :=
  BoundedContinuousFunction.mkOfDiscrete (fun k : ℕ => 1 / ((k : ℂ) + 1)) 2 (by
    intro x y
    have hb : ∀ k : ℕ, ‖1 / ((k : ℂ) + 1)‖ ≤ 1 := by
      intro k
      rw [norm_div, norm_one, norm_succ]
      exact (div_le_one (by positivity)).2 (by linarith [k.cast_nonneg (α := ℝ)])
    calc dist _ _ ≤ ‖1 / ((x : ℂ) + 1)‖ + ‖1 / ((y : ℂ) + 1)‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 := by linarith [hb x, hb y])

lemma seq_apply (k : ℕ) : seq k = 1 / ((k : ℂ) + 1) := rfl

theorem part_two : ∃ (J : ℕ → TwoSidedIdeal (BoundedContinuousFunction ℕ ℂ))
    (a : BoundedContinuousFunction ℕ ℂ),
      (∀ k, IsClosed (J k : Set (BoundedContinuousFunction ℕ ℂ))) ∧ (∀ k f, f ∈ J k ↔ f k = 0) ∧
      (∀ k, a k = 1 / ((k : ℂ) + 1)) ∧
      (∀ k, ∃ b : BoundedContinuousFunction ℕ ℂ, a * b - 1 ∈ J k ∧ b * a - 1 ∈ J k) ∧
      ¬ ∃ b : BoundedContinuousFunction ℕ ℂ, ∀ k, a * b - 1 ∈ J k ∧ b * a - 1 ∈ J k := by
  refine ⟨Jk, seq, ?_, mem_Jk, seq_apply, ?_, ?_⟩
  · intro k
    have : (Jk k : Set (BoundedContinuousFunction ℕ ℂ)) = {f | f k = 0} := by
      ext f; exact mem_Jk k f
    rw [this]
    exact isClosed_eq ((continuous_apply k).comp BoundedContinuousFunction.continuous_coe) continuous_const
  · intro k
    refine ⟨BoundedContinuousFunction.const ℕ ((k : ℂ) + 1), ?_, ?_⟩
    · rw [mem_Jk]
      simp only [BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_mul,
        BoundedContinuousFunction.coe_one, Pi.sub_apply, Pi.mul_apply, Pi.one_apply, seq_apply,
        BoundedContinuousFunction.const_apply]
      field_simp [ne_succ k]; ring
    · rw [mem_Jk]
      simp only [BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_mul,
        BoundedContinuousFunction.coe_one, Pi.sub_apply, Pi.mul_apply, Pi.one_apply, seq_apply,
        BoundedContinuousFunction.const_apply]
      field_simp [ne_succ k]; ring
  · rintro ⟨b, hb⟩
    set k := ⌈‖b‖⌉₊
    have h := (mem_Jk k _).1 (hb k).1
    simp only [BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_mul,
      BoundedContinuousFunction.coe_one, Pi.sub_apply, Pi.mul_apply, Pi.one_apply,
      seq_apply] at h
    have hbk : b k = (k : ℂ) + 1 := by
      field_simp [ne_succ k] at h
      linear_combination h
    have h1 := BoundedContinuousFunction.norm_coe_le_norm b k
    rw [hbk, norm_succ] at h1
    have h2 : ‖b‖ ≤ (k : ℝ) := Nat.le_ceil _
    linarith

/-! Part 3: bounded continuous functions on `ℂ`, holomorphic on the unit disc. -/

/-- The bounded continuous functions on `ℂ` that are holomorphic on the open unit disc. -/
noncomputable def Dsc : Subalgebra ℂ (BoundedContinuousFunction ℂ ℂ) where
  carrier := {f | DifferentiableOn ℂ f (Metric.ball 0 1)}
  mul_mem' {f g} hf hg := by
    change DifferentiableOn ℂ (fun z => f z * g z) _
    exact hf.mul hg
  add_mem' {f g} hf hg := by
    change DifferentiableOn ℂ (fun z => f z + g z) _
    exact hf.add hg
  algebraMap_mem' c := by
    change DifferentiableOn ℂ (fun _ => c) _
    exact differentiableOn_const c

lemma Dsc_closed : IsClosed (Dsc : Set (BoundedContinuousFunction ℂ ℂ)) := by
  refine IsSeqClosed.isClosed ?_
  intro F f hF hlim
  have hu := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly).1 hlim
  exact hu.tendstoUniformlyOn.tendstoLocallyUniformlyOn.differentiableOn
    (Filter.Eventually.of_forall hF) Metric.isOpen_ball

instance : CompleteSpace Dsc :=
  completeSpace_coe_iff_isComplete.2 Dsc_closed.isComplete

/-- Evaluation at `w` on `Dsc`. -/
noncomputable def evD (w : ℂ) : Dsc →+* ℂ where
  toFun f := (f : BoundedContinuousFunction ℂ ℂ) w
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma evD_cont (w : ℂ) : Continuous (evD w) :=
  ((continuous_apply w).comp BoundedContinuousFunction.continuous_coe).comp continuous_subtype_val

lemma max_ne (z : ℂ) : ((max 1 ‖z‖ : ℝ) : ℂ) ≠ 0 := by
  have : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  exact_mod_cast this.ne'

lemma zfun_cont : Continuous fun z : ℂ => z / ((max 1 ‖z‖ : ℝ) : ℂ) :=
  continuous_id.div (Complex.continuous_ofReal.comp (continuous_const.max continuous_norm)) max_ne

lemma zfun_norm (z : ℂ) : ‖z / ((max 1 ‖z‖ : ℝ) : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact (div_le_one (lt_of_lt_of_le one_pos (le_max_left _ _))).2 (le_max_right _ _)

lemma zfun_eq {z : ℂ} (hz : ‖z‖ ≤ 1) : z / ((max 1 ‖z‖ : ℝ) : ℂ) = z := by
  rw [max_eq_left hz]; simp

/-- `z` on the closed disc, `z / |z|` outside. -/
noncomputable def zb : BoundedContinuousFunction ℂ ℂ :=
  BoundedContinuousFunction.mkOfBound ⟨_, zfun_cont⟩ 2 (by
    intro x y
    calc dist _ _ ≤ ‖x / ((max 1 ‖x‖ : ℝ) : ℂ)‖ + ‖y / ((max 1 ‖y‖ : ℝ) : ℂ)‖ :=
          dist_le_norm_add_norm _ _
      _ ≤ 2 := by linarith [zfun_norm x, zfun_norm y])

lemma zb_apply (z : ℂ) : zb z = z / ((max 1 ‖z‖ : ℝ) : ℂ) := rfl

lemma zb_mem : zb ∈ Dsc := by
  change DifferentiableOn ℂ zb _
  refine differentiableOn_id.congr fun z hz => ?_
  rw [zb_apply, zfun_eq (le_of_lt (by simpa using hz))]; rfl

theorem part_three : ∃ (𝔅 : Type) (_ : NormedCommRing 𝔅) (_ : NormedAlgebra ℂ 𝔅)
    (_ : CompleteSpace 𝔅) (S : Type) (J : S → TwoSidedIdeal 𝔅) (a : 𝔅),
      (∀ k, IsClosed (J k : Set 𝔅)) ∧
      (∀ k, ∃ b : 𝔅, ‖b‖ ≤ 1 ∧ a * b - 1 ∈ J k ∧ b * a - 1 ∈ J k) ∧
      ¬ ∃ b : 𝔅, ∀ k, a * b - 1 ∈ J k ∧ b * a - 1 ∈ J k := by
  refine ⟨Dsc, inferInstance, inferInstance, inferInstance, Metric.sphere (0 : ℂ) 1,
    fun w => TwoSidedIdeal.ker (evD w.1), ⟨zb, zb_mem⟩, ?_, ?_, ?_⟩
  · intro w
    have : ((TwoSidedIdeal.ker (evD w.1) : TwoSidedIdeal Dsc) : Set Dsc) = {f | evD w.1 f = 0} := by
      ext f; exact TwoSidedIdeal.mem_ker _
    rw [this]
    exact isClosed_eq (evD_cont w.1) continuous_const
  · intro w
    have hw : ‖w.1‖ = 1 := by simpa using w.2
    have hcj : w.1 * (starRingEnd ℂ) w.1 = 1 := by
      rw [Complex.mul_conj', hw]; simp
    let b : Dsc := ⟨BoundedContinuousFunction.const ℂ ((starRingEnd ℂ) w.1),
      differentiableOn_const _⟩
    have hval : evD w.1 (⟨zb, zb_mem⟩ : Dsc) = w.1 := by
      change zb w.1 = w.1
      rw [zb_apply, zfun_eq hw.le]
    have hbv : evD w.1 b = (starRingEnd ℂ) w.1 := rfl
    refine ⟨b, ?_, ?_, ?_⟩
    · change ‖BoundedContinuousFunction.const ℂ ((starRingEnd ℂ) w.1)‖ ≤ 1
      rw [BoundedContinuousFunction.norm_const_eq, Complex.norm_conj, hw]
    · rw [TwoSidedIdeal.mem_ker, map_sub, map_mul, map_one, hval, hbv, hcj, sub_self]
    · rw [TwoSidedIdeal.mem_ker, map_sub, map_mul, map_one, hval, hbv, mul_comm, hcj, sub_self]
  · rintro ⟨b, hb⟩
    set g : ℂ → ℂ := fun z => zb z * (b : BoundedContinuousFunction ℂ ℂ) z - 1 with hg
    have hgD : DifferentiableOn ℂ g (Metric.ball 0 1) :=
      (zb_mem.mul b.2).sub (differentiableOn_const 1)
    have hgc : Continuous g := (zb.continuous.mul b.1.continuous).sub continuous_const
    have hd : DiffContOnCl ℂ g (Metric.ball 0 1) := ⟨hgD, hgc.continuousOn⟩
    have hC : ∀ z ∈ frontier (Metric.ball (0 : ℂ) 1), ‖g z‖ ≤ 0 := by
      intro z hz
      rw [frontier_ball (0 : ℂ) one_ne_zero] at hz
      have h := (hb ⟨z, hz⟩).1
      rw [TwoSidedIdeal.mem_ker, map_sub, map_mul, map_one] at h
      have : g z = 0 := h
      rw [this, norm_zero]
    have h0 := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd hC
      (subset_closure (Metric.mem_ball_self one_pos))
    have hg0 : g 0 = -1 := by
      simp [hg, zb_apply]
    rw [hg0] at h0
    norm_num at h0

end OMA.P_mo_337832_c2

open OMA.P_mo_337832_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_337832_c2.main := ⟨part_one, part_two, part_three⟩
