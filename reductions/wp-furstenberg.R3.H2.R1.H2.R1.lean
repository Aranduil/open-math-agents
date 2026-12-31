import OMAReductions.R_wp_furstenberg_R3_H2_R1
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
Ergodic-spectral reduction of `wp-furstenberg.R3.H2.R1.H2` (the non-`×2`-ergodic,
individually `×3`-ergodic singular atomless non-Rajchman branch of Furstenberg's
`×2 ×3` conjecture).

Unconditionally proves:
1. Reduction to `0 < ε < 1` (since `‖fourier m x‖ = 1`).
2. Exact finite-cycle `×3`-orbit decomposition: any strictly `×2`-invariant measurable
   set `A` with `0 < μ A < 1` that is `×3`-return-dichotomous (every `×3^n`-preimage
   either meets `A` in measure zero or equals `A` a.e.) generates a minimal period
   `q ≥ 2` such that the normalized restriction `ν := q • μ.restrict A` is a
   `×2`-invariant, `×3^q`-ergodic, atomless, singular probability measure whose
   shifts `(mulBy (3^r))_* ν` (`r < q`) are pairwise mutually singular and satisfy
   `∫ fourier m dμ = (1/q) ∑_{r<q} ∫ fourier (m * 3^r) dν`.
3. Dichotomy on the `×2`-invariant `σ`-algebra `I₂` and on unimodular
   `×3`-eigenfunctions in `I₂` (with zero nonzero moments `∫ (f x)^m dμ = 0` when
   the eigenvalue is not a root of unity, and exact `q`-cycle decomposition via
   `q`-th roots of unity otherwise).

Splits `wp-furstenberg.R3.H2.R1.H2` into four mutually disjoint classes:
- `H1`: `I₂` contains a `×2`-ergodic atom (reduces to a `q ≥ 2` cycle of
  `×2`-ergodic, `×3^q`-ergodic components `ν`, eliminating `μ`).
- `H2`: `I₂` is atomless and carries a root-of-unity `×3`-eigenfunction (reduces to
  a `q ≥ 2` cycle of `×2`-invariant, `I₂`-atomless, `×3^q`-ergodic components `ν`,
  eliminating `μ`).
- `H3`: `I₂` is atomless and carries an irrational `×3`-eigenfunction (with zero
  nonzero moments, so `f_* μ` is Haar measure on the unit circle).
- `H4`: `I₂` is atomless and carries no non-constant unimodular `×3`-eigenfunction
  (i.e. `×3` is weakly mixing on `I₂`).
-/

namespace OMA.R_wp_furstenberg_R3_H2_R1_H2_R1

noncomputable section

open MeasureTheory Set Filter OMA.S_wp_furstenberg

/-- Finite-cycle `×2`-ergodic case: `μ` decomposes as `(1/q) ∑_{r<q} (mulBy (3^r))_* ν`
with `q ≥ 2` and pairwise mutually singular shifts of a `×2`-ergodic, `×3^q`-ergodic,
atomless, singular probability measure `ν`. -/
def H1 : Prop :=
  ∀ (q : ℕ), 2 ≤ q →
  ∀ ν : Measure Circle1, IsProbabilityMeasure ν →
    MeasurePreserving (mulBy 2) ν ν → MeasurePreserving (mulBy (3 ^ q)) ν ν →
    Ergodic (mulBy 2) ν → Ergodic (mulBy (3 ^ q)) ν →
    (∀ i j : ℕ, i < j → j < q →
      Measure.map (mulBy (3 ^ i)) ν ⟂ₘ Measure.map (mulBy (3 ^ j)) ν) →
    (∀ x : Circle1, ν {x} = 0) → ν ⟂ₘ volume →
    ∀ k : ℕ, 0 < k → ¬ (2 ∣ k) → ¬ (3 ∣ k) →
    ¬ Filter.Tendsto (fun d : ℕ =>
      (1 / (q : ℂ)) * ∑ r ∈ Finset.range q,
        ∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * 3 ^ r * (3 ^ d - 2 ^ d)) x ∂ν)
      Filter.atTop (nhds 0) →
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ L : ℕ, 1 ≤ L →
      ∃ a : ℕ, ∀ d : ℕ, a < d → d ≤ a + L →
        ((1 / (q : ℂ)) * ∑ r ∈ Finset.range q,
          ∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * 3 ^ r * (3 ^ d - 2 ^ d)) x ∂ν).re ≤ ε

/-- Atomless `I₂` with a root-of-unity `×3`-eigenfunction: `μ` decomposes as
`(1/q) ∑_{r<q} (mulBy (3^r))_* ν` (`q ≥ 2`) where `ν` is `×2`-invariant with atomless
`×2`-invariant `σ`-algebra, `×3^q`-ergodic, atomless, singular, and shifts are
pairwise mutually singular. -/
def H2 : Prop :=
  ∀ (q : ℕ), 2 ≤ q →
  ∀ ν : Measure Circle1, IsProbabilityMeasure ν →
    MeasurePreserving (mulBy 2) ν ν → MeasurePreserving (mulBy (3 ^ q)) ν ν →
    ¬ Ergodic (mulBy 2) ν →
    (∀ A : Set Circle1, MeasurableSet A → mulBy 2 ⁻¹' A = A → 0 < ν A →
      ∃ B : Set Circle1, MeasurableSet B ∧ B ⊆ A ∧ mulBy 2 ⁻¹' B = B ∧ 0 < ν B ∧ ν B < ν A) →
    Ergodic (mulBy (3 ^ q)) ν →
    (∀ i j : ℕ, i < j → j < q →
      Measure.map (mulBy (3 ^ i)) ν ⟂ₘ Measure.map (mulBy (3 ^ j)) ν) →
    (∀ x : Circle1, ν {x} = 0) → ν ⟂ₘ volume →
    ∀ k : ℕ, 0 < k → ¬ (2 ∣ k) → ¬ (3 ∣ k) →
    ¬ Filter.Tendsto (fun d : ℕ =>
      (1 / (q : ℂ)) * ∑ r ∈ Finset.range q,
        ∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * 3 ^ r * (3 ^ d - 2 ^ d)) x ∂ν)
      Filter.atTop (nhds 0) →
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ L : ℕ, 1 ≤ L →
      ∃ a : ℕ, ∀ d : ℕ, a < d → d ≤ a + L →
        ((1 / (q : ℂ)) * ∑ r ∈ Finset.range q,
          ∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * 3 ^ r * (3 ^ d - 2 ^ d)) x ∂ν).re ≤ ε

/-- Atomless `I₂` with an irrational-rotation factor for `×3`: there is a strictly
`×2`-invariant unimodular measurable `f` with `f ∘ mulBy 3 =ᵐ[μ] c • f`, `c` not a
root of unity, and zero nonzero moments `∫ (f x)^m ∂μ = 0`. -/
def H3 : Prop :=
  ∀ μ : Measure Circle1, IsProbabilityMeasure μ →
    MeasurePreserving (mulBy 2) μ μ → MeasurePreserving (mulBy 3) μ μ →
    ¬ Ergodic (mulBy 2) μ → Ergodic (mulBy 3) μ →
    (∀ A : Set Circle1, MeasurableSet A → mulBy 2 ⁻¹' A = A → 0 < μ A →
      ∃ B : Set Circle1, MeasurableSet B ∧ B ⊆ A ∧ mulBy 2 ⁻¹' B = B ∧ 0 < μ B ∧ μ B < μ A) →
    (∃ (f : Circle1 → ℂ) (c : ℂ), Measurable f ∧ ‖c‖ = 1 ∧ (∀ n : ℕ, 0 < n → c ^ n ≠ 1) ∧
      (∀ᵐ x ∂μ, ‖f x‖ = 1) ∧ (∀ x : Circle1, f (mulBy 2 x) = f x) ∧
      (f ∘ mulBy 3 =ᵐ[μ] fun x => c * f x) ∧
      (∀ m : ℤ, m ≠ 0 → (∫ x : Circle1, (f x) ^ m ∂μ) = 0)) →
    (∀ x : Circle1, μ {x} = 0) → μ ⟂ₘ volume →
    ∀ k : ℕ, 0 < k → ¬ (2 ∣ k) → ¬ (3 ∣ k) →
    ¬ Filter.Tendsto (fun d : ℕ =>
      ∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ)
      Filter.atTop (nhds 0) →
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ L : ℕ, 1 ≤ L →
      ∃ a : ℕ, ∀ d : ℕ, a < d → d ≤ a + L →
        (∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ).re ≤ ε

/-- Atomless `I₂` with no non-constant unimodular `×3`-eigenfunction on `I₂`. -/
def H4 : Prop :=
  ∀ μ : Measure Circle1, IsProbabilityMeasure μ →
    MeasurePreserving (mulBy 2) μ μ → MeasurePreserving (mulBy 3) μ μ →
    ¬ Ergodic (mulBy 2) μ → Ergodic (mulBy 3) μ →
    (∀ A : Set Circle1, MeasurableSet A → mulBy 2 ⁻¹' A = A → 0 < μ A →
      ∃ B : Set Circle1, MeasurableSet B ∧ B ⊆ A ∧ mulBy 2 ⁻¹' B = B ∧ 0 < μ B ∧ μ B < μ A) →
    (∀ (f : Circle1 → ℂ) (c : ℂ), Measurable f → ‖c‖ = 1 →
      (∀ᵐ x ∂μ, ‖f x‖ = 1) → (∀ x : Circle1, f (mulBy 2 x) = f x) →
      (f ∘ mulBy 3 =ᵐ[μ] fun x => c * f x) → c = 1) →
    (∀ x : Circle1, μ {x} = 0) → μ ⟂ₘ volume →
    ∀ k : ℕ, 0 < k → ¬ (2 ∣ k) → ¬ (3 ∣ k) →
    ¬ Filter.Tendsto (fun d : ℕ =>
      ∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ)
      Filter.atTop (nhds 0) →
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ L : ℕ, 1 ≤ L →
      ∃ a : ℕ, ∀ d : ℕ, a < d → d ≤ a + L →
        (∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ).re ≤ ε

section Helpers

private lemma mulBy_one : mulBy 1 = id := by
  ext x
  simp [mulBy]

private lemma mulBy_comm (a b : ℕ) (x : Circle1) :
    mulBy a (mulBy b x) = mulBy b (mulBy a x) := by
  simp only [mulBy, smul_smul]
  rw [Nat.mul_comm]

private lemma mulBy_iterate (m r : ℕ) : (mulBy m)^[r] = mulBy (m ^ r) := by
  induction r with
  | zero =>
    ext x
    simp [mulBy]
  | succ r ih =>
    ext x
    rw [Function.iterate_succ_apply', ih]
    simp only [mulBy, smul_smul, pow_succ']

private lemma measurePreserving_mulBy_pow {μ : Measure Circle1} {m : ℕ}
    (hm : MeasurePreserving (mulBy m) μ μ) (r : ℕ) :
    MeasurePreserving (mulBy (m ^ r)) μ μ := by
  rw [← mulBy_iterate]
  exact hm.iterate r

private lemma fourier_mulBy (m : ℤ) (r : ℕ) (x : Circle1) :
    fourier (T := (1 : ℝ)) m (mulBy r x) = fourier (T := (1 : ℝ)) (m * (r : ℤ)) x := by
  simp only [mulBy, fourier_apply, mul_smul, natCast_zsmul]

private lemma re_integral_fourier_le_one (μ : Measure Circle1) [IsProbabilityMeasure μ] (m : ℤ) :
    (∫ x : Circle1, fourier (T := (1 : ℝ)) m x ∂μ).re ≤ 1 := by
  have h1 : (∫ x : Circle1, fourier (T := (1 : ℝ)) m x ∂μ).re ≤
      ‖∫ x : Circle1, fourier (T := (1 : ℝ)) m x ∂μ‖ := Complex.re_le_norm _
  have h2 : ‖∫ x : Circle1, fourier (T := (1 : ℝ)) m x ∂μ‖ ≤
      ∫ x : Circle1, ‖fourier (T := (1 : ℝ)) m x‖ ∂μ := norm_integral_le_integral_norm _
  have h3 : (∫ x : Circle1, ‖fourier (T := (1 : ℝ)) m x‖ ∂μ) = 1 := by
    have hpt : (fun x : Circle1 => ‖fourier (T := (1 : ℝ)) m x‖) = fun _ => (1 : ℝ) := by
      ext x
      rw [fourier_apply]
      exact mem_sphere_zero_iff_norm.mp (AddCircle.toCircle (m • x)).2
    rw [hpt]
    simp
  linarith

private lemma ennreal_eq_zero_of_add_eq {a b : ENNReal} (ha : a ≠ ⊤) (h : a + b = a) : b = 0 := by
  have h' : a + b = a + 0 := by simpa [add_zero] using h
  exact (ENNReal.add_right_inj ha).mp h'

private lemma ae_eq_univ_of_compl_zero {μ : Measure Circle1} {s : Set Circle1} (hs : μ sᶜ = 0) :
    s =ᵐ[μ] (Set.univ : Set Circle1) := by
  have h : ∀ᵐ x ∂μ, x ∈ s := by
    rw [ae_iff]
    exact hs
  filter_upwards [h] with x hx
  exact propext ⟨fun _ => trivial, fun _ => hx⟩

private lemma ae_eq_set_union {μ : Measure Circle1} {s₁ t₁ s₂ t₂ : Set Circle1}
    (h1 : s₁ =ᵐ[μ] t₁) (h2 : s₂ =ᵐ[μ] t₂) :
    ((s₁ ∪ s₂ : Set Circle1)) =ᵐ[μ] ((t₁ ∪ t₂ : Set Circle1)) := by
  filter_upwards [h1, h2] with x hx1 hx2
  exact propext (or_congr (iff_of_eq hx1) (iff_of_eq hx2))

private lemma ae_eq_set_inter {μ : Measure Circle1} {s₁ t₁ s₂ t₂ : Set Circle1}
    (h1 : s₁ =ᵐ[μ] t₁) (h2 : s₂ =ᵐ[μ] t₂) :
    ((s₁ ∩ s₂ : Set Circle1)) =ᵐ[μ] ((t₁ ∩ t₂ : Set Circle1)) := by
  filter_upwards [h1, h2] with x hx1 hx2
  exact propext (and_congr (iff_of_eq hx1) (iff_of_eq hx2))

private lemma measure_eq_zero_of_ae_notMem {μ : Measure Circle1} {s : Set Circle1}
    (h : ∀ᵐ x ∂μ, x ∉ s) : μ s = 0 := by
  have h' : μ {a | ¬ a ∉ s} = 0 := ae_iff.mp h
  have heq : {a | ¬ a ∉ s} = s := by ext a; simp
  rwa [heq] at h'

private lemma measurable_mulBy (m : ℕ) : Measurable (mulBy m) :=
  continuous_nsmul m |>.measurable

private lemma eq_ae_of_inter_eq {μ : Measure Circle1} {s t : Set Circle1}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hfin : μ s ≠ ⊤) (heq : μ s = μ t) (hinter : μ (s ∩ t) = μ s) :
    s =ᵐ[μ] t := by
  have h1 : μ (s \ t) = 0 := by
    have hsplit : μ (s ∩ t) + μ (s \ t) = μ s := measure_inter_add_sdiff s ht
    rw [hinter] at hsplit
    exact ennreal_eq_zero_of_add_eq hfin hsplit
  have h2 : μ (t \ s) = 0 := by
    have hsplit : μ (t ∩ s) + μ (t \ s) = μ t := measure_inter_add_sdiff t hs
    rw [Set.inter_comm, hinter, heq] at hsplit
    exact ennreal_eq_zero_of_add_eq (heq ▸ hfin) hsplit
  have ha1 : ∀ᵐ x ∂μ, x ∉ s \ t := by
    rw [ae_iff]; exact by convert h1 using 2; ext x; simp
  have ha2 : ∀ᵐ x ∂μ, x ∉ t \ s := by
    rw [ae_iff]; exact by convert h2 using 2; ext x; simp
  filter_upwards [ha1, ha2] with x hx1 hx2
  exact propext ⟨fun hsx => by_contra fun htx => hx1 ⟨hsx, htx⟩,
    fun htx => by_contra fun hsx => hx2 ⟨htx, hsx⟩⟩

private lemma preimage_mulBy_pow_ae {μ : Measure Circle1}
    (h₃ : MeasurePreserving (mulBy 3) μ μ)
    {s t : Set Circle1} (h : s =ᵐ[μ] t) (r : ℕ) :
    mulBy (3 ^ r) ⁻¹' s =ᵐ[μ] mulBy (3 ^ r) ⁻¹' t := by
  have ha := (measurePreserving_mulBy_pow h₃ r).quasiMeasurePreserving.ae h
  filter_upwards [ha] with x hx
  exact hx

private lemma fourier_sum_measure_eq {μ ν : Measure Circle1} [IsProbabilityMeasure ν]
    {q : ℕ} (_hq : 0 < q)
    (hsum : ∀ s : Set Circle1, MeasurableSet s →
      μ s = (1 / (q : ENNReal)) * ∑ r ∈ Finset.range q, Measure.map (mulBy (3 ^ r)) ν s)
    (m : ℤ) :
    (∫ x : Circle1, fourier (T := (1 : ℝ)) m x ∂μ) =
      (1 / (q : ℂ)) * ∑ r ∈ Finset.range q,
        ∫ x : Circle1, fourier (T := (1 : ℝ)) (m * 3 ^ r) x ∂ν := by
  let S : Measure Circle1 := Finset.sum (Finset.range q) (fun r => Measure.map (mulBy (3 ^ r)) ν)
  have hS_eval : ∀ s : Set Circle1, MeasurableSet s →
      S s = ∑ r ∈ Finset.range q, Measure.map (mulBy (3 ^ r)) ν s := by
    intro s _
    simp [S]
  have hμ_eq : μ = (1 / (q : ENNReal)) • S := by
    ext s hs
    rw [hsum s hs, Measure.smul_apply, smul_eq_mul, hS_eval s hs]
  have hint_r : ∀ r : ℕ, Integrable (fourier (T := (1 : ℝ)) m) (Measure.map (mulBy (3 ^ r)) ν) := by
    intro r
    have : IsProbabilityMeasure (Measure.map (mulBy (3 ^ r)) ν) :=
      Measure.isProbabilityMeasure_map (measurable_mulBy (3 ^ r)).aemeasurable
    exact (fourier (T := (1 : ℝ)) m).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_fin : ∀ (s : Finset ℕ),
      Integrable (fourier (T := (1 : ℝ)) m) (s.sum fun r => Measure.map (mulBy (3 ^ r)) ν) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons b s' _ ih' =>
      rw [Finset.sum_cons]
      exact (hint_r b).add_measure ih'
  have hint_sum : ∀ (t : Finset ℕ),
      (∫ x : Circle1, fourier (T := (1 : ℝ)) m x ∂(t.sum fun r => Measure.map (mulBy (3 ^ r)) ν)) =
        ∑ r ∈ t, ∫ x : Circle1, fourier (T := (1 : ℝ)) m x ∂(Measure.map (mulBy (3 ^ r)) ν) := by
    intro t
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, integral_add_measure (hint_r a) (hint_fin s), ih]
  rw [hμ_eq, integral_smul_measure, hint_sum]
  have htoReal : ((1 / (q : ENNReal)).toReal : ℂ) = 1 / (q : ℂ) := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.ofReal_inv,
      Complex.ofReal_natCast, one_div]
  rw [Complex.real_smul, htoReal]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_map (measurable_mulBy (3 ^ r)).aemeasurable
    (fourier (T := (1 : ℝ)) m).continuous.aestronglyMeasurable]
  congr 1
  ext x
  rw [fourier_mulBy]
  simp

private lemma cyclic_decomp {μ : Measure Circle1} [IsProbabilityMeasure μ]
    (h₂ : MeasurePreserving (mulBy 2) μ μ)
    (h₃ : MeasurePreserving (mulBy 3) μ μ)
    (he₃ : Ergodic (mulBy 3) μ)
    (hatom : ∀ x : Circle1, μ {x} = 0)
    (hsing : μ ⟂ₘ volume)
    {A : Set Circle1} (hA : MeasurableSet A) (hA2 : mulBy 2 ⁻¹' A = A)
    (hApos : 0 < μ A) (hAlt : μ A < 1)
    (hdich : ∀ n : ℕ, 0 < n →
      μ (A ∩ mulBy (3 ^ n) ⁻¹' A) = 0 ∨ mulBy (3 ^ n) ⁻¹' A =ᵐ[μ] A) :
    ∃ (q : ℕ) (ν : Measure Circle1),
      2 ≤ q ∧
      IsProbabilityMeasure ν ∧
      (ν = (q : ENNReal) • μ.restrict A) ∧
      MeasurePreserving (mulBy 2) ν ν ∧
      MeasurePreserving (mulBy (3 ^ q)) ν ν ∧
      Ergodic (mulBy (3 ^ q)) ν ∧
      (∀ i j : ℕ, i < j → j < q →
        Measure.map (mulBy (3 ^ i)) ν ⟂ₘ Measure.map (mulBy (3 ^ j)) ν) ∧
      (∀ x : Circle1, ν {x} = 0) ∧
      ν ⟂ₘ volume ∧
      (∀ m : ℤ, (∫ x : Circle1, fourier (T := (1 : ℝ)) m x ∂μ) =
        (1 / (q : ℂ)) * ∑ r ∈ Finset.range q,
          ∫ x : Circle1, fourier (T := (1 : ℝ)) (m * 3 ^ r) x ∂ν) := by
  have hex_ret : ∃ n : ℕ, 0 < n ∧ mulBy (3 ^ n) ⁻¹' A =ᵐ[μ] A := by
    by_contra hno
    push Not at hno
    have hdisj : ∀ i j : ℕ, i < j →
        μ (mulBy (3 ^ i) ⁻¹' A ∩ mulBy (3 ^ j) ⁻¹' A) = 0 := by
      intro i j hij
      have heq : mulBy (3 ^ i) ⁻¹' A ∩ mulBy (3 ^ j) ⁻¹' A =
          mulBy (3 ^ i) ⁻¹' (A ∩ mulBy (3 ^ (j - i)) ⁻¹' A) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, mulBy, smul_smul]
        have : 3 ^ (j - i) * 3 ^ i = 3 ^ j := by rw [← pow_add, Nat.sub_add_cancel hij.le]
        rw [this]
      rw [heq, (measurePreserving_mulBy_pow h₃ i).measure_preimage
        (hA.inter (hA.preimage (measurable_mulBy _))).nullMeasurableSet]
      exact (hdich (j - i) (by omega)).resolve_right (hno (j - i) (by omega))
    have hpair : Pairwise (Function.onFun (AEDisjoint μ) fun i : ℕ => mulBy (3 ^ i) ⁻¹' A) := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hdisj i j hlt
      · change μ (mulBy (3 ^ i) ⁻¹' A ∩ mulBy (3 ^ j) ⁻¹' A) = 0
        rw [Set.inter_comm]
        exact hdisj j i hgt
    have hsum_le : (∑' i : ℕ, μ (mulBy (3 ^ i) ⁻¹' A)) ≤ μ Set.univ := by
      rw [← measure_iUnion₀ hpair (fun i => (hA.preimage (measurable_mulBy _)).nullMeasurableSet)]
      exact measure_mono (Set.subset_univ _)
    have hconst : ∀ i : ℕ, μ (mulBy (3 ^ i) ⁻¹' A) = μ A := fun i =>
      (measurePreserving_mulBy_pow h₃ i).measure_preimage hA.nullMeasurableSet
    simp_rw [hconst, measure_univ] at hsum_le
    have htop : (∑' _ : ℕ, μ A) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hApos.ne'
    rw [htop] at hsum_le
    exact not_lt.mpr hsum_le ENNReal.one_lt_top
  classical
  let q : ℕ := Nat.find hex_ret
  have hq_spec : 0 < q ∧ mulBy (3 ^ q) ⁻¹' A =ᵐ[μ] A := Nat.find_spec hex_ret
  have hq_pos : 0 < q := hq_spec.1
  have hq_ret : mulBy (3 ^ q) ⁻¹' A =ᵐ[μ] A := hq_spec.2
  have hq_min : ∀ n : ℕ, 0 < n → n < q → ¬ (mulBy (3 ^ n) ⁻¹' A =ᵐ[μ] A) := by
    intro n hn1 hn2 hret
    exact Nat.find_min hex_ret hn2 ⟨hn1, hret⟩
  have hq_ge2 : 2 ≤ q := by
    by_contra hlt
    have hq1 : q = 1 := by omega
    rw [hq1, pow_one] at hq_ret
    rcases he₃.quasiErgodic.ae_empty_or_univ₀ hA.nullMeasurableSet hq_ret with hemp | huniv
    · have : μ A = 0 := by simpa using measure_congr hemp
      exact hApos.ne' this
    · have : μ A = 1 := by simpa [measure_univ] using measure_congr huniv
      exact hAlt.ne this
  have hdisj_lt : ∀ i j : ℕ, i < j → j < q →
      μ (mulBy (3 ^ i) ⁻¹' A ∩ mulBy (3 ^ j) ⁻¹' A) = 0 := by
    intro i j hij hjq
    have heq : mulBy (3 ^ i) ⁻¹' A ∩ mulBy (3 ^ j) ⁻¹' A =
        mulBy (3 ^ i) ⁻¹' (A ∩ mulBy (3 ^ (j - i)) ⁻¹' A) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, mulBy, smul_smul]
      have : 3 ^ (j - i) * 3 ^ i = 3 ^ j := by rw [← pow_add, Nat.sub_add_cancel hij.le]
      rw [this]
    rw [heq, (measurePreserving_mulBy_pow h₃ i).measure_preimage
      (hA.inter (hA.preimage (measurable_mulBy _))).nullMeasurableSet]
    exact (hdich (j - i) (by omega)).resolve_right (hq_min (j - i) (by omega) (by omega))
  let U : Set Circle1 := ⋃ j ∈ Finset.range q, mulBy (3 ^ j) ⁻¹' A
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion _ fun j _ => hA.preimage (measurable_mulBy _)
  have hU_inv : mulBy 3 ⁻¹' U =ᵐ[μ] U := by
    have hpre : mulBy 3 ⁻¹' U = ⋃ j ∈ Finset.range q, mulBy (3 ^ (j + 1)) ⁻¹' A := by
      ext x
      simp only [U, Set.mem_preimage, Set.mem_iUnion, Finset.mem_range, mulBy, smul_smul, pow_succ]
    have hleft : mulBy 3 ⁻¹' U =
        (mulBy (3 ^ q) ⁻¹' A) ∪ ⋃ j ∈ (Finset.range q).erase 0, mulBy (3 ^ j) ⁻¹' A := by
      rw [hpre]
      ext x
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union, Finset.mem_erase, Set.mem_preimage]
      constructor
      · rintro ⟨j, hj, hxj⟩
        by_cases hlast : j + 1 = q
        · left; rwa [hlast] at hxj
        · right; exact ⟨j + 1, ⟨by omega, by omega⟩, hxj⟩
      · rintro (hxq | ⟨j, ⟨hj0, hjq⟩, hxj⟩)
        · refine ⟨q - 1, by omega, ?_⟩
          rwa [Nat.sub_add_cancel (by omega)]
        · refine ⟨j - 1, by omega, ?_⟩
          rwa [Nat.sub_add_cancel (by omega)]
    have hright : U = A ∪ ⋃ j ∈ (Finset.range q).erase 0, mulBy (3 ^ j) ⁻¹' A := by
      ext x
      simp only [U, Set.mem_iUnion, Finset.mem_range, Set.mem_union, Finset.mem_erase, Set.mem_preimage]
      constructor
      · rintro ⟨j, hj, hxj⟩
        by_cases hj0 : j = 0
        · left; simpa [hj0, mulBy] using hxj
        · right; exact ⟨j, ⟨hj0, hj⟩, hxj⟩
      · rintro (hx0 | ⟨j, ⟨_, hjq⟩, hxj⟩)
        · exact ⟨0, by omega, by simpa [mulBy] using hx0⟩
        · exact ⟨j, hjq, hxj⟩
    rw [hleft, hright]
    exact ae_eq_set_union hq_ret (EventuallyEq.refl _ _)
  have hU_full : μ U = 1 := by
    rcases he₃.quasiErgodic.ae_empty_or_univ₀ hU_meas.nullMeasurableSet hU_inv with hemp | huniv
    · have h0 : μ U = 0 := by simpa using measure_congr hemp
      have hle : μ A ≤ μ U := measure_mono fun x hx => by
        simp only [U, Set.mem_iUnion, Finset.mem_range]
        exact ⟨0, hq_pos, by simpa [mulBy] using hx⟩
      exact absurd (le_antisymm (hle.trans h0.le) bot_le) hApos.ne'
    · simpa [measure_univ] using measure_congr huniv
  have hpair_fin : (↑(Finset.range q) : Set ℕ).Pairwise
      (Function.onFun (AEDisjoint μ) fun j : ℕ => mulBy (3 ^ j) ⁻¹' A) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hdisj_lt i j hlt hj
    · change μ (mulBy (3 ^ i) ⁻¹' A ∩ mulBy (3 ^ j) ⁻¹' A) = 0
      rw [Set.inter_comm]
      exact hdisj_lt j i hgt hi
  have hμU_sum : μ U = ∑ j ∈ Finset.range q, μ (mulBy (3 ^ j) ⁻¹' A) := by
    exact measure_biUnion_finset₀ hpair_fin fun j _ => (hA.preimage (measurable_mulBy _)).nullMeasurableSet
  have hqμA : (q : ENNReal) * μ A = 1 := by
    have hconst : ∀ j ∈ Finset.range q, μ (mulBy (3 ^ j) ⁻¹' A) = μ A := fun j _ =>
      (measurePreserving_mulBy_pow h₃ j).measure_preimage hA.nullMeasurableSet
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hμU_sum
    exact hμU_sum.symm.trans hU_full
  let ν : Measure Circle1 := (q : ENNReal) • μ.restrict A
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact hqμA
  have : IsProbabilityMeasure ν := hν_prob
  have hν_mp2 : MeasurePreserving (mulBy 2) ν ν := by
    refine ⟨measurable_mulBy 2, ?_⟩
    ext s hs
    rw [Measure.map_apply (measurable_mulBy 2) hs]
    simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs,
      Measure.restrict_apply (hs.preimage (measurable_mulBy 2))]
    congr 1
    have heq : mulBy 2 ⁻¹' s ∩ A = mulBy 2 ⁻¹' (s ∩ A) := by
      rw [Set.preimage_inter, hA2]
    rw [heq]
    exact h₂.measure_preimage (hs.inter hA).nullMeasurableSet
  have hν_mp3q : MeasurePreserving (mulBy (3 ^ q)) ν ν := by
    refine ⟨measurable_mulBy (3 ^ q), ?_⟩
    ext s hs
    rw [Measure.map_apply (measurable_mulBy (3 ^ q)) hs]
    simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs,
      Measure.restrict_apply (hs.preimage (measurable_mulBy (3 ^ q)))]
    congr 1
    have hcongr : (mulBy (3 ^ q) ⁻¹' s ∩ A : Set Circle1) =ᵐ[μ] mulBy (3 ^ q) ⁻¹' (s ∩ A) := by
      rw [Set.preimage_inter]
      exact ae_eq_set_inter (EventuallyEq.refl _ _) hq_ret.symm
    rw [measure_congr hcongr]
    exact (measurePreserving_mulBy_pow h₃ q).measure_preimage (hs.inter hA).nullMeasurableSet
  have hν_erg3q : Ergodic (mulBy (3 ^ q)) ν := by
    refine ⟨hν_mp3q, ⟨fun B hB hBinv => ?_⟩⟩
    let BA : Set Circle1 := B ∩ A
    let C : Set Circle1 := ⋃ j ∈ Finset.range q, mulBy (3 ^ j) ⁻¹' BA
    have hC_meas : MeasurableSet C :=
      Finset.measurableSet_biUnion _ fun j _ => (hB.inter hA).preimage (measurable_mulBy _)
    have hBA_ret : mulBy (3 ^ q) ⁻¹' BA =ᵐ[μ] BA := by
      filter_upwards [hq_ret] with x hx
      have hx' : (mulBy (3 ^ q) x ∈ A) = (x ∈ A) := hx
      have hB' : (mulBy (3 ^ q) x ∈ B) = (x ∈ B) := propext (Set.ext_iff.mp hBinv x)
      exact propext (by
        show (mulBy (3 ^ q) x ∈ B ∧ mulBy (3 ^ q) x ∈ A) ↔ (x ∈ B ∧ x ∈ A)
        rw [hB', hx'])
    have hC_inv : mulBy 3 ⁻¹' C =ᵐ[μ] C := by
      have hpre : mulBy 3 ⁻¹' C = ⋃ j ∈ Finset.range q, mulBy (3 ^ (j + 1)) ⁻¹' BA := by
        ext x
        simp only [C, Set.mem_preimage, Set.mem_iUnion, Finset.mem_range, mulBy, smul_smul, pow_succ]
      have hleft : mulBy 3 ⁻¹' C =
          mulBy (3 ^ q) ⁻¹' BA ∪ ⋃ j ∈ (Finset.range q).erase 0, mulBy (3 ^ j) ⁻¹' BA := by
        rw [hpre]
        ext x
        simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union, Finset.mem_erase, Set.mem_preimage]
        constructor
        · rintro ⟨j, hj, hxj⟩
          by_cases hlast : j + 1 = q
          · left; rwa [hlast] at hxj
          · right; exact ⟨j + 1, ⟨by omega, by omega⟩, hxj⟩
        · rintro (hxq | ⟨j, ⟨hj0, hjq⟩, hxj⟩)
          · refine ⟨q - 1, by omega, ?_⟩
            rwa [Nat.sub_add_cancel (by omega)]
          · refine ⟨j - 1, by omega, ?_⟩
            rwa [Nat.sub_add_cancel (by omega)]
      have hright : C = BA ∪ ⋃ j ∈ (Finset.range q).erase 0, mulBy (3 ^ j) ⁻¹' BA := by
        ext x
        simp only [C, Set.mem_iUnion, Finset.mem_range, Set.mem_union, Finset.mem_erase, Set.mem_preimage]
        constructor
        · rintro ⟨j, hj, hxj⟩
          by_cases hj0 : j = 0
          · left; simpa [hj0, mulBy] using hxj
          · right; exact ⟨j, ⟨hj0, hj⟩, hxj⟩
        · rintro (hx0 | ⟨j, ⟨_, hjq⟩, hxj⟩)
          · exact ⟨0, by omega, by simpa [mulBy] using hx0⟩
          · exact ⟨j, hjq, hxj⟩
      rw [hleft, hright]
      exact ae_eq_set_union hBA_ret (EventuallyEq.refl _ _)
    rw [eventuallyConst_set']
    rcases he₃.quasiErgodic.ae_empty_or_univ₀ hC_meas.nullMeasurableSet hC_inv with hemp | huniv
    · left
      have hC0 : μ C = 0 := by simpa using measure_congr hemp
      have hsub : B ∩ A ⊆ C := fun x hx => by
        simp only [C, Set.mem_iUnion, Finset.mem_range]
        exact ⟨0, hq_pos, by simpa [BA, mulBy] using hx⟩
      have h0 : μ (B ∩ A) = 0 := le_antisymm ((measure_mono hsub).trans hC0.le) bot_le
      have hν0 : ν B = 0 := by
        simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB, h0, mul_zero]
      exact ae_eq_empty.mpr hν0
    · right
      have hCc0 : μ Cᶜ = 0 := by
        have h1 : μ C = 1 := by simpa [measure_univ] using measure_congr huniv
        have hsp : μ C + μ Cᶜ = μ Set.univ := measure_add_measure_compl hC_meas
        rw [h1, measure_univ] at hsp
        exact ennreal_eq_zero_of_add_eq ENNReal.one_ne_top hsp
      have hdiff_sub : A \ B ⊆ Cᶜ ∪ ⋃ j ∈ (Finset.range q).erase 0, (A ∩ mulBy (3 ^ j) ⁻¹' A) := by
        intro x ⟨hxA, hxB⟩
        by_cases hxC : x ∈ C
        · right
          simp only [C, BA, Set.mem_iUnion, Finset.mem_range, Set.mem_preimage, Set.mem_inter_iff] at hxC
          obtain ⟨j, hjq, _, hxjA⟩ := hxC
          have hj0 : j ≠ 0 := by
            intro h0
            subst h0
            simp only [pow_zero, mulBy, one_smul] at *
            exact hxB (by assumption)
          simp only [Set.mem_iUnion, Finset.mem_erase, Finset.mem_range, Set.mem_inter_iff,
            Set.mem_preimage]
          exact ⟨j, ⟨hj0, hjq⟩, hxA, hxjA⟩
        · exact Or.inl hxC
      have hunion0 : μ (⋃ j ∈ (Finset.range q).erase 0, (A ∩ mulBy (3 ^ j) ⁻¹' A)) = 0 := by
        apply measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr
        intro j hj
        rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_range] at hj
        have := hdisj_lt 0 j (by omega) hj.2
        rwa [pow_zero, mulBy_one, Set.preimage_id] at this
      have hAB0 : μ (A \ B) = 0 :=
        le_antisymm ((measure_mono hdiff_sub).trans
          ((measure_union_le _ _).trans (by rw [hCc0, hunion0, add_zero]))) bot_le
      have hνc0 : ν Bᶜ = 0 := by
        simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB.compl]
        rw [show Bᶜ ∩ A = A \ B by ext x; simp [and_comm], hAB0, mul_zero]
      exact ae_eq_univ_of_compl_zero hνc0
  have hν_sing_shifts : ∀ i j : ℕ, i < j → j < q →
      Measure.map (mulBy (3 ^ i)) ν ⟂ₘ Measure.map (mulBy (3 ^ j)) ν := by
    intro i j hij hjq
    let s : ℕ := if i = 0 then 0 else q - i
    have hsi : (s + i = 0) ∨ (s + i = q) := by
      dsimp only [s]
      split_ifs <;> omega
    let S : Set Circle1 := mulBy (3 ^ s) ⁻¹' A
    have hS_meas : MeasurableSet S := hA.preimage (measurable_mulBy _)
    refine ⟨Sᶜ, hS_meas.compl, ?_, ?_⟩
    · rw [Measure.map_apply (measurable_mulBy (3 ^ i)) hS_meas.compl]
      simp only [ν, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply (hS_meas.compl.preimage (measurable_mulBy (3 ^ i)))]
      have hpre : mulBy (3 ^ i) ⁻¹' Sᶜ ∩ A = (mulBy (3 ^ (s + i)) ⁻¹' A)ᶜ ∩ A := by
        ext x
        simp only [S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, mulBy, smul_smul,
          pow_add]
      rw [hpre]
      have hret_si : mulBy (3 ^ (s + i)) ⁻¹' A =ᵐ[μ] A := by
        rcases hsi with h0 | hqeq
        · rw [h0, pow_zero, mulBy_one, Set.preimage_id]
          exact EventuallyEq.refl _ _
        · rw [hqeq]; exact hq_ret
      have hzero : μ ((mulBy (3 ^ (s + i)) ⁻¹' A)ᶜ ∩ A) = 0 := by
        apply measure_eq_zero_of_ae_notMem
        filter_upwards [hret_si] with x hx hmem
        exact hmem.1 (hx.mpr hmem.2)
      rw [hzero, mul_zero]
    · rw [compl_compl, Measure.map_apply (measurable_mulBy (3 ^ j)) hS_meas]
      simp only [ν, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply (hS_meas.preimage (measurable_mulBy (3 ^ j)))]
      have hpre : mulBy (3 ^ j) ⁻¹' S ∩ A = mulBy (3 ^ (s + j)) ⁻¹' A ∩ A := by
        ext x
        simp only [S, Set.mem_inter_iff, Set.mem_preimage, mulBy, smul_smul, pow_add]
      rw [hpre]
      have hzero : μ (mulBy (3 ^ (s + j)) ⁻¹' A ∩ A) = 0 := by
        by_cases hlt : s + j < q
        · have := hdisj_lt 0 (s + j) (by omega) hlt
          rw [pow_zero, mulBy_one, Set.preimage_id, Set.inter_comm] at this
          exact this
        · have hdiff : s + j = q + (j - i) := by
            dsimp only [s] at hlt ⊢
            split_ifs at hlt ⊢ with hi0
            · omega
            · omega
          have hcongr : ((mulBy (3 ^ (s + j)) ⁻¹' A ∩ A) : Set Circle1) =ᵐ[μ]
              ((mulBy (3 ^ (j - i)) ⁻¹' A ∩ A) : Set Circle1) := by
            rw [hdiff]
            have heq : mulBy (3 ^ (q + (j - i))) ⁻¹' A =
                mulBy (3 ^ (j - i)) ⁻¹' (mulBy (3 ^ q) ⁻¹' A) := by
              ext x
              simp only [Set.mem_preimage, mulBy, smul_smul, pow_add]
            rw [heq]
            exact ae_eq_set_inter (preimage_mulBy_pow_ae h₃ hq_ret (j - i)) (EventuallyEq.refl _ _)
          rw [measure_congr hcongr]
          have := hdisj_lt 0 (j - i) (by omega) (by omega)
          rw [pow_zero, mulBy_one, Set.preimage_id, Set.inter_comm] at this
          exact this
      rw [hzero, mul_zero]
  have hν_atom : ∀ x : Circle1, ν {x} = 0 := by
    intro x
    simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton x)]
    have h0 : μ ({x} ∩ A) = 0 := le_antisymm ((measure_mono Set.inter_subset_left).trans (hatom x).le) bot_le
    rw [h0, mul_zero]
  have hν_sing : ν ⟂ₘ volume := by
    obtain ⟨E, hE, hμE, hvolE⟩ := hsing
    refine ⟨E, hE, ?_, hvolE⟩
    simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hE]
    have h0 : μ (E ∩ A) = 0 := le_antisymm ((measure_mono Set.inter_subset_left).trans hμE.le) bot_le
    rw [h0, mul_zero]
  have hsum_eq : ∀ s : Set Circle1, MeasurableSet s →
      μ s = (1 / (q : ENNReal)) * ∑ r ∈ Finset.range q, Measure.map (mulBy (3 ^ r)) ν s := by
    intro s hs
    have hq_ne0 : (q : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    have hq_top : (q : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top q
    have hterm : ∀ r ∈ Finset.range q,
        Measure.map (mulBy (3 ^ r)) ν s =
          (q : ENNReal) * μ (s ∩ mulBy (3 ^ (if r = 0 then 0 else q - r)) ⁻¹' A) := by
      intro r hr
      rw [Finset.mem_range] at hr
      rw [Measure.map_apply (measurable_mulBy (3 ^ r)) hs]
      simp only [ν, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply (hs.preimage (measurable_mulBy (3 ^ r)))]
      congr 1
      by_cases hr0 : r = 0
      · subst hr0
        rw [if_pos rfl, pow_zero, mulBy_one, Set.preimage_id]
        simp [Set.inter_comm]
      · rw [if_neg hr0]
        have hcongr : (mulBy (3 ^ r) ⁻¹' s ∩ A : Set Circle1) =ᵐ[μ]
            mulBy (3 ^ r) ⁻¹' (s ∩ mulBy (3 ^ (q - r)) ⁻¹' A) := by
          rw [Set.preimage_inter]
          have hpow : mulBy (3 ^ r) ⁻¹' (mulBy (3 ^ (q - r)) ⁻¹' A) = mulBy (3 ^ q) ⁻¹' A := by
            ext x
            simp only [Set.mem_preimage, mulBy, smul_smul, ← pow_add]
            rw [Nat.sub_add_cancel hr.le]
          rw [hpow]
          exact ae_eq_set_inter (EventuallyEq.refl _ _) hq_ret.symm
        rw [measure_congr hcongr]
        exact (measurePreserving_mulBy_pow h₃ r).measure_preimage
          (hs.inter (hA.preimage (measurable_mulBy _))).nullMeasurableSet
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc, one_div,
      ENNReal.inv_mul_cancel hq_ne0 hq_top, one_mul]
    have hbij : (∑ r ∈ Finset.range q, μ (s ∩ mulBy (3 ^ (if r = 0 then 0 else q - r)) ⁻¹' A)) =
        ∑ j ∈ Finset.range q, μ (s ∩ mulBy (3 ^ j) ⁻¹' A) := by
      refine Finset.sum_bij (fun r _ => if r = 0 then 0 else q - r) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_range] at hr ⊢
        split_ifs <;> omega
      · intro r₁ hr₁ r₂ hr₂ heq
        rw [Finset.mem_range] at hr₁ hr₂
        split_ifs at heq <;> omega
      · intro j hj
        rw [Finset.mem_range] at hj
        by_cases hj0 : j = 0
        · exact ⟨0, Finset.mem_range.mpr hq_pos, by simp [hj0]⟩
        · exact ⟨q - j, Finset.mem_range.mpr (by omega), by
            rw [if_neg (by omega)]; omega⟩
      · intro r _; rfl
    rw [hbij]
    have hpair_s : (↑(Finset.range q) : Set ℕ).Pairwise
        (Function.onFun (AEDisjoint μ) fun j : ℕ => s ∩ mulBy (3 ^ j) ⁻¹' A) := by
      intro i hi j hj hij
      have hd := hpair_fin hi hj hij
      have hsub : (s ∩ mulBy (3 ^ i) ⁻¹' A) ∩ (s ∩ mulBy (3 ^ j) ⁻¹' A) ⊆
          mulBy (3 ^ i) ⁻¹' A ∩ mulBy (3 ^ j) ⁻¹' A := fun x hx => ⟨hx.1.2, hx.2.2⟩
      exact le_antisymm ((measure_mono hsub).trans hd.le) bot_le
    rw [← measure_biUnion_finset₀ hpair_s
      (fun j _ => (hs.inter (hA.preimage (measurable_mulBy _))).nullMeasurableSet)]
    have hset : (⋃ j ∈ Finset.range q, (s ∩ mulBy (3 ^ j) ⁻¹' A)) = s ∩ U := by
      ext x
      simp [U]
    rw [hset]
    have hUc : μ Uᶜ = 0 := by
      have hsp : μ U + μ Uᶜ = μ Set.univ := measure_add_measure_compl hU_meas
      rw [hU_full, measure_univ] at hsp
      exact ennreal_eq_zero_of_add_eq ENNReal.one_ne_top hsp
    have hdiff0 : μ (s \ U) = 0 :=
      le_antisymm ((measure_mono fun x hx => hx.2).trans hUc.le) bot_le
    rw [← measure_inter_add_sdiff s hU_meas, hdiff0, add_zero]
  have hfour := fourier_sum_measure_eq hq_pos hsum_eq
  exact ⟨q, ν, hq_ge2, hν_prob, rfl, hν_mp2, hν_mp3q, hν_erg3q, hν_sing_shifts, hν_atom, hν_sing, hfour⟩

private lemma exists_root_of_pow_eq_one {w : ℂ} (hw : ‖w‖ = 1) {q : ℕ} (hq : 0 < q) :
    ∃ ω : ℂ, ω ^ q = w ∧ ‖ω‖ = 1 := by
  let θ : ℝ := Complex.arg w
  let ω : ℂ := Complex.exp (↑(θ / (q : ℝ)) * Complex.I)
  refine ⟨ω, ?_, ?_⟩
  · simp only [ω, ← Complex.exp_nat_mul]
    have hmul : (q : ℂ) * (↑(θ / (q : ℝ)) * Complex.I) = (θ : ℂ) * Complex.I := by
      have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      push_cast
      field_simp [hqR, hqC]
    rw [hmul]
    have := Complex.norm_mul_exp_arg_mul_I w
    rw [hw, Complex.ofReal_one, one_mul] at this
    exact this
  · simp only [ω]
    exact Complex.norm_exp_ofReal_mul_I (θ / (q : ℝ))

private lemma eq_pow_of_pow_eq_one {c z : ℂ} {q : ℕ} (hq : 0 < q)
    (hcq : c ^ q = 1) (hmin : ∀ n : ℕ, 0 < n → n < q → c ^ n ≠ 1) (hzq : z ^ q = 1) :
    ∃ j : ℕ, j < q ∧ z = c ^ j := by
  have hdist : Function.Injective (fun j : Fin q => c ^ (j : ℕ)) := by
    intro i j hij
    by_contra hne
    have hne' : (i : ℕ) ≠ (j : ℕ) := fun h => hne (Fin.ext h)
    have hc0 : c ≠ 0 := fun h0 => by
      rw [h0, zero_pow hq.ne'] at hcq
      exact zero_ne_one hcq
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hdvd : c ^ ((j : ℕ) - (i : ℕ)) = 1 := by
        have h1 : c ^ (i : ℕ) * c ^ ((j : ℕ) - (i : ℕ)) = c ^ (i : ℕ) * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one]
          exact hij.symm
        exact mul_left_cancel₀ (pow_ne_zero _ hc0) h1
      exact hmin ((j : ℕ) - (i : ℕ)) (by omega) (by omega) hdvd
    · have hdvd : c ^ ((i : ℕ) - (j : ℕ)) = 1 := by
        have h1 : c ^ (j : ℕ) * c ^ ((i : ℕ) - (j : ℕ)) = c ^ (j : ℕ) * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hgt.le, mul_one]
          exact hij
        exact mul_left_cancel₀ (pow_ne_zero _ hc0) h1
      exact hmin ((i : ℕ) - (j : ℕ)) (by omega) (by omega) hdvd
  let P : Polynomial ℂ := Polynomial.X ^ q - 1
  have hP_ne : P ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial ℂ => p.coeff q) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_one,
      hq.ne', ↓reduceIte, sub_zero, Polynomial.coeff_zero] at this
    exact one_ne_zero this
  let S : Finset ℂ := Finset.univ.image (fun j : Fin q => c ^ (j : ℕ))
  have hScard : S.card = q := by
    rw [Finset.card_image_of_injective _ hdist, Finset.card_univ, Fintype.card_fin]
  have hSsub : S.val ⊆ P.roots := by
    intro w hw
    have hw' : w ∈ S := hw
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hw'
    obtain ⟨j, rfl⟩ := hw'
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [← pow_mul, Nat.mul_comm, pow_mul, hcq, one_pow, sub_self]
  have hroots_card : P.roots.card ≤ q := by
    have hdeg : P.natDegree ≤ q := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp
    exact (Polynomial.card_roots' P).trans hdeg
  have hS_eq : S.val = P.roots := by
    apply Multiset.eq_of_le_of_card_le
    · exact (Multiset.le_iff_subset S.nodup).mpr hSsub
    · rw [← Finset.card_def, hScard]
      exact hroots_card
  have hz_root : z ∈ P.roots := by
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp [P, hzq]
  rw [← hS_eq] at hz_root
  have hzS : z ∈ S := hz_root
  simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hzS
  obtain ⟨j, hj⟩ := hzS
  exact ⟨j.1, j.2, hj.symm⟩

private lemma zero_moments_of_not_root_of_unity {μ : Measure Circle1} [IsProbabilityMeasure μ]
    (h₃ : MeasurePreserving (mulBy 3) μ μ)
    {f : Circle1 → ℂ} {c : ℂ} (hf : Measurable f) (_hc : ‖c‖ = 1)
    (hnot : ∀ n : ℕ, 0 < n → c ^ n ≠ 1)
    (_hnorm : ∀ᵐ x ∂μ, ‖f x‖ = 1)
    (heig : f ∘ mulBy 3 =ᵐ[μ] fun x => c * f x) :
    ∀ m : ℤ, m ≠ 0 → (∫ x : Circle1, (f x) ^ m ∂μ) = 0 := by
  intro m hm
  have hcm_ne : c ^ m ≠ 1 := by
    by_contra h1
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · have hpos : 0 < (-m).toNat := by omega
      have : c ^ (-m).toNat = 1 := by
        have hz : (↑(-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
        have h1' : c ^ (↑(-m).toNat : ℤ) = 1 := by rw [hz, zpow_neg, h1, inv_one]
        rwa [zpow_natCast] at h1'
      exact hnot (-m).toNat hpos this
    · have hpos : 0 < m.toNat := by omega
      have : c ^ m.toNat = 1 := by
        have hz : (↑m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
        have h1' : c ^ (↑m.toNat : ℤ) = 1 := by rwa [hz]
        rwa [zpow_natCast] at h1'
      exact hnot m.toNat hpos this
  have hcomp_eq : (fun x : Circle1 => (f (mulBy 3 x)) ^ m) =ᵐ[μ]
      fun x : Circle1 => c ^ m * (f x) ^ m := by
    filter_upwards [heig] with x hx
    rw [show f (mulBy 3 x) = c * f x from hx, mul_zpow]
  have hinv : (∫ x : Circle1, (f x) ^ m ∂μ) = ∫ x : Circle1, (f (mulBy 3 x)) ^ m ∂μ := by
    have h := integral_map (μ := μ) (measurable_mulBy 3).aemeasurable
      (hf.pow_const m).aestronglyMeasurable
    rw [h₃.map_eq] at h
    exact h
  have hmul : (∫ x : Circle1, (f x) ^ m ∂μ) = c ^ m * ∫ x : Circle1, (f x) ^ m ∂μ := by
    calc (∫ x : Circle1, (f x) ^ m ∂μ)
        = ∫ x : Circle1, (f (mulBy 3 x)) ^ m ∂μ := hinv
      _ = ∫ x : Circle1, c ^ m * (f x) ^ m ∂μ := integral_congr_ae hcomp_eq
      _ = c ^ m * ∫ x : Circle1, (f x) ^ m ∂μ := integral_const_mul _ _
  have hzero : (1 - c ^ m) * (∫ x : Circle1, (f x) ^ m ∂μ) = 0 := by
    linear_combination hmul
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (Ne.symm hcm_ne))

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_furstenberg_R3_H2_R1.H2 := by
  intro h1 h2 h3 h4 μ hprob h₂ h₃ hne₂ he₃ hatom hsing k hk0 hk2 hk3 hnt ε hε L hL
  have : IsProbabilityMeasure μ := hprob
  by_cases hε1 : 1 ≤ ε
  · exact ⟨0, fun d _ _ => (re_integral_fourier_le_one μ _).trans hε1⟩
  have hεlt : ε < 1 := lt_of_not_ge hε1
  by_cases hI2atom : ∃ A : Set Circle1, MeasurableSet A ∧ mulBy 2 ⁻¹' A = A ∧
      0 < μ A ∧ μ A < 1 ∧
      ∀ B : Set Circle1, MeasurableSet B → B ⊆ A → mulBy 2 ⁻¹' B = B → μ B = 0 ∨ μ B = μ A
  · obtain ⟨A, hA, hA2, hApos, hAlt, hAmin⟩ := hI2atom
    have hdich : ∀ n : ℕ, 0 < n →
        μ (A ∩ mulBy (3 ^ n) ⁻¹' A) = 0 ∨ mulBy (3 ^ n) ⁻¹' A =ᵐ[μ] A := by
      intro n _
      let B : Set Circle1 := A ∩ mulBy (3 ^ n) ⁻¹' A
      have hB_meas : MeasurableSet B := hA.inter (hA.preimage (measurable_mulBy _))
      have hB2 : mulBy 2 ⁻¹' B = B := by
        ext x
        simp only [B, Set.mem_preimage, Set.mem_inter_iff]
        rw [← Set.mem_preimage, hA2, show mulBy (3 ^ n) (mulBy 2 x) = mulBy 2 (mulBy (3 ^ n) x)
          from mulBy_comm (3 ^ n) 2 x, ← Set.mem_preimage, hA2]
      rcases hAmin B hB_meas Set.inter_subset_left hB2 with h0 | heq
      · exact Or.inl h0
      · right
        have hmeq : μ A = μ (mulBy (3 ^ n) ⁻¹' A) :=
          ((measurePreserving_mulBy_pow h₃ n).measure_preimage hA.nullMeasurableSet).symm
        exact (eq_ae_of_inter_eq hA (hA.preimage (measurable_mulBy _))
          (measure_ne_top μ A) hmeq heq).symm
    obtain ⟨q, ν, hq2, hνprob, hνeq, hνmp2, hνmp3q, hνerg3q, hνsing_s, hνatom, hνsing, hfour⟩ :=
      cyclic_decomp h₂ h₃ he₃ hatom hsing hA hA2 hApos hAlt hdich
    have hνerg2 : Ergodic (mulBy 2) ν := by
      refine ⟨hνmp2, ⟨fun B hB hB2 => ?_⟩⟩
      have hBA_meas : MeasurableSet (B ∩ A) := hB.inter hA
      have hBA2 : mulBy 2 ⁻¹' (B ∩ A) = B ∩ A := by rw [Set.preimage_inter, hB2, hA2]
      rw [eventuallyConst_set']
      rcases hAmin (B ∩ A) hBA_meas Set.inter_subset_right hBA2 with h0 | heq
      · left
        apply ae_eq_empty.mpr
        rw [hνeq, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB, h0, mul_zero]
      · right
        have hsp : μ (B ∩ A) + μ (A \ B) = μ A := by
          rw [Set.inter_comm]
          exact measure_inter_add_sdiff A hB
        rw [heq] at hsp
        have hAB0 : μ (A \ B) = 0 := ennreal_eq_zero_of_add_eq (measure_ne_top μ A) hsp
        have hνc0 : ν Bᶜ = 0 := by
          rw [hνeq, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB.compl,
            show Bᶜ ∩ A = A \ B by ext x; simp [and_comm], hAB0, mul_zero]
        exact ae_eq_univ_of_compl_zero hνc0
    have hfeq : ∀ d : ℕ,
        (∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ) =
        (1 / (q : ℂ)) * ∑ r ∈ Finset.range q,
          ∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * 3 ^ r * (3 ^ d - 2 ^ d)) x ∂ν := by
      intro d
      rw [hfour ((k : ℤ) * (3 ^ d - 2 ^ d))]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      ext x
      congr 1
      ring
    have hnt' : ¬ Filter.Tendsto (fun d : ℕ =>
        (1 / (q : ℂ)) * ∑ r ∈ Finset.range q,
          ∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * 3 ^ r * (3 ^ d - 2 ^ d)) x ∂ν)
        Filter.atTop (nhds 0) := by
      simpa only [← hfeq] using hnt
    obtain ⟨a, ha⟩ := h1 q hq2 ν hνprob hνmp2 hνmp3q hνerg2 hνerg3q hνsing_s hνatom hνsing
      k hk0 hk2 hk3 hnt' ε hε hεlt L hL
    exact ⟨a, fun d hd1 hd2 => by rw [hfeq d]; exact ha d hd1 hd2⟩
  · have hI2atomless : ∀ A : Set Circle1, MeasurableSet A → mulBy 2 ⁻¹' A = A → 0 < μ A →
        ∃ B : Set Circle1, MeasurableSet B ∧ B ⊆ A ∧ mulBy 2 ⁻¹' B = B ∧ 0 < μ B ∧ μ B < μ A := by
      intro A hA hA2 hApos
      by_cases hA1 : μ A < 1
      · by_contra hno
        push Not at hno
        refine hI2atom ⟨A, hA, hA2, hApos, hA1, fun B hB hBA hB2 => ?_⟩
        by_cases hB0 : μ B = 0
        · exact Or.inl hB0
        · right
          have hle : μ B ≤ μ A := measure_mono hBA
          exact le_antisymm hle (hno B hB hBA hB2 (pos_iff_ne_zero.mpr hB0))
      · have hA_eq1 : μ A = 1 := le_antisymm prob_le_one (le_of_not_gt hA1)
        have hex0 : ∃ S : Set Circle1, MeasurableSet S ∧ mulBy 2 ⁻¹' S = S ∧ μ S ≠ 0 ∧ μ Sᶜ ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hne₂
          refine ⟨h₂, ⟨fun S hS hS2 => ?_⟩⟩
          rw [eventuallyConst_set']
          by_cases h0 : μ S = 0
          · exact Or.inl (ae_eq_empty.mpr h0)
          · exact Or.inr (ae_eq_univ_of_compl_zero (hall S hS hS2 h0))
        obtain ⟨S, hS, hS2, hS0, hSc0⟩ := hex0
        refine ⟨A ∩ S, hA.inter hS, Set.inter_subset_left, by rw [Set.preimage_inter, hA2, hS2], ?_, ?_⟩
        · have hAc0 : μ Aᶜ = 0 := by
            have hsp : μ A + μ Aᶜ = μ Set.univ := measure_add_measure_compl hA
            rw [hA_eq1, measure_univ] at hsp
            exact ennreal_eq_zero_of_add_eq ENNReal.one_ne_top hsp
          have hdiff0 : μ (S \ A) = 0 :=
            le_antisymm ((measure_mono fun x hx => hx.2).trans hAc0.le) bot_le
          have hSA_eq : μ (A ∩ S) = μ S := by
            rw [Set.inter_comm]
            have hsp : μ (S ∩ A) + μ (S \ A) = μ S := measure_inter_add_sdiff S hA
            rw [hdiff0, add_zero] at hsp
            exact hsp
          rw [hSA_eq]
          exact pos_iff_ne_zero.mpr hS0
        · rw [hA_eq1]
          have hSlt1 : μ S < 1 := by
            have hsp : μ S + μ Sᶜ = μ Set.univ := measure_add_measure_compl hS
            rw [measure_univ] at hsp
            have hne1 : μ S ≠ 1 := by
              intro h1
              rw [h1] at hsp
              exact hSc0 (ennreal_eq_zero_of_add_eq ENNReal.one_ne_top hsp)
            exact lt_of_le_of_ne prob_le_one hne1
          exact (measure_mono Set.inter_subset_right).trans_lt hSlt1
    by_cases heig : ∃ (f : Circle1 → ℂ) (c : ℂ), Measurable f ∧ ‖c‖ = 1 ∧ c ≠ 1 ∧
        (∀ᵐ x ∂μ, ‖f x‖ = 1) ∧ (∀ x : Circle1, f (mulBy 2 x) = f x) ∧
        (f ∘ mulBy 3 =ᵐ[μ] fun x => c * f x)
    · obtain ⟨f, c, hf_meas, hc_norm, hc_ne1, hf_norm, hf_inv2, hf_eig3⟩ := heig
      by_cases hroot : ∃ n : ℕ, 0 < n ∧ c ^ n = 1
      · classical
        let q : ℕ := Nat.find hroot
        have hq_spec : 0 < q ∧ c ^ q = 1 := Nat.find_spec hroot
        have hq_pos : 0 < q := hq_spec.1
        have hcq : c ^ q = 1 := hq_spec.2
        have hq_min : ∀ n : ℕ, 0 < n → n < q → c ^ n ≠ 1 := fun n hn1 hn2 h =>
          Nat.find_min hroot hn2 ⟨hn1, h⟩
        have hq_ge2 : 2 ≤ q := by
          by_contra hlt
          have hq1 : q = 1 := by omega
          rw [hq1, pow_one] at hcq
          exact hc_ne1 hcq
        have hfq_inv3 : (fun x : Circle1 => (f x) ^ q) ∘ mulBy 3 =ᵐ[μ] fun x => (f x) ^ q := by
          filter_upwards [hf_eig3] with x hx
          change (f (mulBy 3 x)) ^ q = (f x) ^ q
          rw [show f (mulBy 3 x) = c * f x from hx, mul_pow, hcq, one_mul]
        obtain ⟨w, hw_ae⟩ := he₃.ae_eq_const_of_ae_eq_comp_ae
          (hf_meas.pow_const q).aestronglyMeasurable hfq_inv3
        have hw_norm : ‖w‖ = 1 := by
          have hex : ∃ x, (f x) ^ q = w ∧ ‖f x‖ = 1 := by
            have h := hw_ae.and hf_norm
            exact h.exists
          obtain ⟨x, hx1, hx2⟩ := hex
          rw [← hx1, norm_pow, hx2, one_pow]
        obtain ⟨ω, hωq, hωnorm⟩ := exists_root_of_pow_eq_one hw_norm hq_pos
        let g : Circle1 → ℂ := fun x => ω⁻¹ * f x
        have hg_meas : Measurable g := measurable_const.mul hf_meas
        have hg_inv2 : ∀ x : Circle1, g (mulBy 2 x) = g x := fun x => by simp [g, hf_inv2 x]
        have hg_eig3 : ∀ r : ℕ, g ∘ mulBy (3 ^ r) =ᵐ[μ] fun x => c ^ r * g x := by
          intro r
          induction r with
          | zero =>
            filter_upwards with x
            simp [mulBy]
          | succ r ih =>
            have hcomp : g ∘ mulBy 3 =ᵐ[μ] fun x => c * g x := by
              filter_upwards [hf_eig3] with x hx
              change ω⁻¹ * f (mulBy 3 x) = c * (ω⁻¹ * f x)
              rw [show f (mulBy 3 x) = c * f x from hx]
              ring
            have hsh := (measurePreserving_mulBy_pow h₃ r).quasiMeasurePreserving.ae hcomp
            filter_upwards [ih, hsh] with x hx1 hx2
            change g (mulBy (3 ^ (r + 1)) x) = c ^ (r + 1) * g x
            have hmul : mulBy (3 ^ (r + 1)) x = mulBy 3 (mulBy (3 ^ r) x) := by
              simp only [mulBy, smul_smul, pow_succ']
            rw [hmul, show g (mulBy 3 (mulBy (3 ^ r) x)) = c * g (mulBy (3 ^ r) x) from hx2,
              show g (mulBy (3 ^ r) x) = c ^ r * g x from hx1, pow_succ']
            ring
        have hgq_ae : ∀ᵐ x ∂μ, (g x) ^ q = 1 := by
          have hω0 : ω ≠ 0 := fun h0 => by rw [h0, norm_zero] at hωnorm; norm_num at hωnorm
          filter_upwards [hw_ae] with x hx
          simp only [g, mul_pow, inv_pow, hωq]
          change w⁻¹ * (f x) ^ q = 1
          rw [hx]
          exact inv_mul_cancel₀ (hωq ▸ pow_ne_zero q hω0)
        have hpos_j : ∃ j : ℕ, j < q ∧ 0 < μ {x : Circle1 | g x = c ^ j} := by
          have hcov : {x : Circle1 | (g x) ^ q = 1} ⊆ ⋃ j ∈ Finset.range q, {x : Circle1 | g x = c ^ j} := by
            intro x hx
            obtain ⟨j, hjq, hxj⟩ := eq_pow_of_pow_eq_one hq_pos hcq hq_min hx
            simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
            exact ⟨j, hjq, hxj⟩
          have h1 : μ {x : Circle1 | (g x) ^ q = 1} = 1 := by
            rw [← measure_univ (μ := μ)]
            exact measure_congr (ae_eq_univ.mpr hgq_ae)
          by_contra hno
          push Not at hno
          have hun0 : μ (⋃ j ∈ Finset.range q, {x : Circle1 | g x = c ^ j}) = 0 := by
            apply (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr
            intro j hj
            exact le_antisymm (hno j (Finset.mem_range.mp hj)) bot_le
          have : (1 : ENNReal) ≤ 0 := by rw [← h1, ← hun0]; exact measure_mono hcov
          exact not_lt.mpr this zero_lt_one
        obtain ⟨j₀, hj₀lt, hj₀pos⟩ := hpos_j
        let A : Set Circle1 := {x : Circle1 | g x = c ^ j₀}
        have hA_meas : MeasurableSet A := measurableSet_eq_fun hg_meas measurable_const
        have hA2 : mulBy 2 ⁻¹' A = A := by
          ext x
          simp only [A, Set.mem_preimage, Set.mem_ofPred_eq, hg_inv2 x]
        have hA_disj : ∀ n : ℕ, 0 < n →
            μ (A ∩ mulBy (3 ^ n) ⁻¹' A) = 0 ∨ mulBy (3 ^ n) ⁻¹' A =ᵐ[μ] A := by
          intro n _
          by_cases hcn : c ^ n = 1
          · right
            filter_upwards [hg_eig3 n] with x hx
            have hx' : g (mulBy (3 ^ n) x) = c ^ n * g x := hx
            rw [hcn, one_mul] at hx'
            exact propext (by
              show x ∈ mulBy (3 ^ n) ⁻¹' A ↔ x ∈ A
              change g (mulBy (3 ^ n) x) = c ^ j₀ ↔ g x = c ^ j₀
              rw [hx'])
          · left
            apply measure_eq_zero_of_ae_notMem
            filter_upwards [hg_eig3 n] with x hx ⟨hx1, hx2⟩
            change g (mulBy (3 ^ n) x) = c ^ j₀ at hx2
            rw [show g (mulBy (3 ^ n) x) = c ^ n * g x from hx,
              show g x = c ^ j₀ from hx1] at hx2
            have hc0 : c ≠ 0 := fun h0 => by rw [h0, norm_zero] at hc_norm; norm_num at hc_norm
            exact hcn (mul_right_cancel₀ (pow_ne_zero j₀ hc0) (by simpa only [one_mul] using hx2))
        have hAlt : μ A < 1 := by
          have hdisj1 : μ (A ∩ mulBy 3 ⁻¹' A) = 0 := by
            have h := hA_disj 1 (by omega)
            rw [pow_one] at h
            refine h.resolve_right ?_
            intro hret
            have : c ^ 1 = 1 := by
              have hboth1 : ∀ᵐ x ∂μ, g (mulBy 3 x) = c * g x := by
                have h1 := hg_eig3 1
                filter_upwards [h1] with x hx
                simpa using hx
              have hboth2 : ∀ᵐ x ∂μ, x ∈ A → mulBy 3 x ∈ A :=
                hret.symm.mono fun x hx hA' => hx.mp hA'
              have hex_x : ∃ x, x ∈ A ∧ g (mulBy 3 x) = c * g x ∧ mulBy 3 x ∈ A := by
                by_contra hno
                push Not at hno
                have hA0 : ∀ᵐ x ∂μ, x ∉ A := by
                  filter_upwards [hboth1, hboth2] with x hx1 hx2 hxA
                  exact hno x hxA hx1 (hx2 hxA)
                exact hj₀pos.ne' (measure_eq_zero_of_ae_notMem hA0)
              obtain ⟨x, hxA, hx1, hx2⟩ := hex_x
              change g (mulBy 3 x) = c ^ j₀ at hx2
              rw [hx1, show g x = c ^ j₀ from hxA] at hx2
              have hc0 : c ≠ 0 := fun h0 => by rw [h0, norm_zero] at hc_norm; norm_num at hc_norm
              have : c * c ^ j₀ = 1 * c ^ j₀ := by simpa only [one_mul] using hx2
              simpa using mul_right_cancel₀ (pow_ne_zero j₀ hc0) this
            exact hc_ne1 (by simpa using this)
          have hle : μ A + μ (mulBy 3 ⁻¹' A) ≤ 1 := by
            have h1 : μ (A ∪ mulBy 3 ⁻¹' A) = μ A + μ (mulBy 3 ⁻¹' A) := by
              have hsp : μ (A ∪ mulBy 3 ⁻¹' A) + μ (A ∩ mulBy 3 ⁻¹' A) =
                  μ A + μ (mulBy 3 ⁻¹' A) :=
                measure_union_add_inter A (hA_meas.preimage (measurable_mulBy 3))
              rw [hdisj1, add_zero] at hsp
              exact hsp
            rw [← h1]
            exact prob_le_one
          rw [h₃.measure_preimage hA_meas.nullMeasurableSet] at hle
          by_contra hge
          have h1 : μ A = 1 := le_antisymm prob_le_one (le_of_not_gt hge)
          rw [h1] at hle
          norm_num at hle
        obtain ⟨q', ν, hq'2, hνprob, hνeq, hνmp2, hνmp3q, hνerg3q, hνsing_s, hνatom, hνsing, hfour⟩ :=
          cyclic_decomp h₂ h₃ he₃ hatom hsing hA_meas hA2 hj₀pos hAlt hA_disj
        have hν_atomless : ∀ B : Set Circle1, MeasurableSet B → mulBy 2 ⁻¹' B = B → 0 < ν B →
            ∃ C : Set Circle1, MeasurableSet C ∧ C ⊆ B ∧ mulBy 2 ⁻¹' C = C ∧ 0 < ν C ∧ ν C < ν B := by
          intro B hB hB2 hBpos
          have hBA_pos : 0 < μ (B ∩ A) := by
            rw [hνeq, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB] at hBpos
            by_contra hle
            have h0 : μ (B ∩ A) = 0 := le_antisymm (le_of_not_gt hle) bot_le
            rw [h0, mul_zero] at hBpos
            exact lt_irrefl 0 hBpos
          obtain ⟨C, hC_meas, hCBA, hC2, hCpos, hClt⟩ :=
            hI2atomless (B ∩ A) (hB.inter hA_meas) (by rw [Set.preimage_inter, hB2, hA2]) hBA_pos
          have hCA : C ⊆ A := hCBA.trans Set.inter_subset_right
          have hCB : C ⊆ B := hCBA.trans Set.inter_subset_left
          have hq'0 : (q' : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hq'top : (q' : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top q'
          refine ⟨C, hC_meas, hCB, hC2, ?_, ?_⟩
          · rw [hνeq, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hC_meas,
              Set.inter_eq_left.mpr hCA]
            exact ENNReal.mul_pos hq'0 hCpos.ne'
          · rw [hνeq, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hC_meas,
              Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB,
              Set.inter_eq_left.mpr hCA]
            exact ENNReal.mul_lt_mul_right hq'0 hq'top hClt
        have hν_ne2 : ¬ Ergodic (mulBy 2) ν := by
          intro herg2
          obtain ⟨C, hC, _, hC2, hCpos, hClt⟩ :=
            hν_atomless Set.univ MeasurableSet.univ rfl (by
              have := hνprob
              simp [measure_univ])
          rcases herg2.ae_empty_or_univ hC hC2 with hemp | huniv
          · exact hCpos.ne' (by simpa using measure_congr hemp)
          · have := hνprob
            exact hClt.ne (by simpa [measure_univ] using measure_congr huniv)
        have hfeq : ∀ d : ℕ,
            (∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ) =
            (1 / (q' : ℂ)) * ∑ r ∈ Finset.range q',
              ∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * 3 ^ r * (3 ^ d - 2 ^ d)) x ∂ν := by
          intro d
          rw [hfour ((k : ℤ) * (3 ^ d - 2 ^ d))]
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          congr 1
          ext x
          congr 1
          ring
        have hnt' : ¬ Filter.Tendsto (fun d : ℕ =>
            (1 / (q' : ℂ)) * ∑ r ∈ Finset.range q',
              ∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * 3 ^ r * (3 ^ d - 2 ^ d)) x ∂ν)
            Filter.atTop (nhds 0) := by
          simpa only [← hfeq] using hnt
        obtain ⟨a, ha⟩ := h2 q' hq'2 ν hνprob hνmp2 hνmp3q hν_ne2 hν_atomless hνerg3q
          hνsing_s hνatom hνsing k hk0 hk2 hk3 hnt' ε hε hεlt L hL
        exact ⟨a, fun d hd1 hd2 => by rw [hfeq d]; exact ha d hd1 hd2⟩
      · push Not at hroot
        have hmom := zero_moments_of_not_root_of_unity h₃ hf_meas hc_norm hroot hf_norm hf_eig3
        exact h3 μ hprob h₂ h₃ hne₂ he₃ hI2atomless
          ⟨f, c, hf_meas, hc_norm, hroot, hf_norm, hf_inv2, hf_eig3, hmom⟩
          hatom hsing k hk0 hk2 hk3 hnt ε hε hεlt L hL
    · push Not at heig
      have hnoeig : ∀ (f : Circle1 → ℂ) (c : ℂ), Measurable f → ‖c‖ = 1 →
          (∀ᵐ x ∂μ, ‖f x‖ = 1) → (∀ x : Circle1, f (mulBy 2 x) = f x) →
          (f ∘ mulBy 3 =ᵐ[μ] fun x => c * f x) → c = 1 := by
        intro f c hf hc hn h2' h3'
        by_contra hne1
        exact heig f c hf hc hne1 hn h2' h3'
      exact h4 μ hprob h₂ h₃ hne₂ he₃ hI2atomless hnoeig hatom hsing k hk0 hk2 hk3 hnt ε hε hεlt L hL

end

end OMA.R_wp_furstenberg_R3_H2_R1_H2_R1
