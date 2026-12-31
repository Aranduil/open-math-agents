import OMAStatements.S_arxiv_2610_23504_c2
import Mathlib

namespace OMA.WA

open OMA.S_arxiv_2610_23504_c2 MeasureTheory Filter Topology

/-! ### Sums over patterns -/

/-- Expectation over the patterns inside `s`. -/
noncomputable def Ep {N : ℕ} (α : ℝ) (s : Finset (Fin N)) (g : Finset (Fin N) → ℝ) : ℝ :=
  ∑ T ∈ s.powerset, α ^ T.card * (1 - α) ^ (s.card - T.card) * g T

theorem Ep_insert {N : ℕ} (α : ℝ) (s : Finset (Fin N)) (i : Fin N) (hi : i ∉ s)
    (g : Finset (Fin N) → ℝ) :
    Ep α (insert i s) g = (1 - α) * Ep α s g + α * Ep α s (fun T => g (insert i T)) := by
  unfold Ep
  rw [Finset.sum_powerset_insert hi, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun T hT => ?_
    have hT' := Finset.mem_powerset.1 hT
    have h1 := Finset.card_le_card hT'
    rw [Finset.card_insert_of_notMem hi, show s.card + 1 - T.card = (s.card - T.card) + 1 by omega,
      pow_succ]
    ring
  · refine Finset.sum_congr rfl fun T hT => ?_
    have hT' := Finset.mem_powerset.1 hT
    have h2 : i ∉ T := fun h => hi (hT' h)
    rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem h2,
      show s.card + 1 - (T.card + 1) = s.card - T.card by omega, pow_succ]
    ring

theorem Ep_congr {N : ℕ} (α : ℝ) (s : Finset (Fin N)) {g h : Finset (Fin N) → ℝ}
    (H : ∀ T, T ⊆ s → g T = h T) : Ep α s g = Ep α s h := by
  unfold Ep
  exact Finset.sum_congr rfl fun T hT => by rw [H T (Finset.mem_powerset.1 hT)]

theorem Ep_step {N : ℕ} (α : ℝ) (s : Finset (Fin N)) (i : Fin N) (hi : i ∉ s)
    {g g₁ g₂ : Finset (Fin N) → ℝ} (h₁ : ∀ T, T ⊆ s → g T = g₁ T)
    (h₂ : ∀ T, T ⊆ s → g (insert i T) = g₂ T) :
    Ep α (insert i s) g = (1 - α) * Ep α s g₁ + α * Ep α s g₂ := by
  rw [Ep_insert α s i hi, Ep_congr α s h₁, Ep_congr α s h₂]

theorem Ep_add {N : ℕ} (α : ℝ) (s : Finset (Fin N)) (g h : Finset (Fin N) → ℝ) :
    Ep α s (fun T => g T + h T) = Ep α s g + Ep α s h := by
  unfold Ep
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun T _ => by ring

theorem Ep_smul {N : ℕ} (α : ℝ) (s : Finset (Fin N)) (c : ℝ) (g : Finset (Fin N) → ℝ) :
    Ep α s (fun T => c * g T) = c * Ep α s g := by
  unfold Ep
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ => by ring

theorem Ep_one {N : ℕ} (α : ℝ) (s : Finset (Fin N)) : Ep α s (fun _ => 1) = 1 := by
  unfold Ep
  have := Finset.sum_pow_mul_eq_add_pow α (1 - α) s
  simp only [mul_one]
  rw [this]; simp

theorem Ep_const {N : ℕ} (α : ℝ) (s : Finset (Fin N)) (c : ℝ) : Ep α s (fun _ => c) = c := by
  have := Ep_smul α s c (fun _ => 1)
  rw [Ep_one] at this
  simpa using this

theorem Ep_univ {N : ℕ} (α : ℝ) (g : Finset (Fin N) → ℝ) :
    Ep α Finset.univ g = ∑ T, prob α T * g T := by
  unfold Ep prob
  rw [Finset.powerset_univ]
  simp

theorem prob_sum {N : ℕ} (α : ℝ) : ∑ T : Finset (Fin N), prob α T = 1 := by
  have := Ep_univ (N := N) α (fun _ => 1)
  rw [Ep_one] at this
  simpa using this.symm

theorem prob_pos {N : ℕ} {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (T : Finset (Fin N)) :
    0 < prob α T := by
  have : 0 < 1 - α := by linarith
  unfold prob; positivity

/-- The centred sum `∑ i ∈ s, a i * (1_{i ∈ T} - α)`. -/
noncomputable def Z {N : ℕ} (α : ℝ) (s : Finset (Fin N)) (a : Fin N → ℝ) (T : Finset (Fin N)) : ℝ :=
  (∑ i ∈ T, a i) - α * ∑ i ∈ s, a i

theorem Z_out {N : ℕ} (α : ℝ) (s : Finset (Fin N)) (a : Fin N → ℝ) (i : Fin N) (hi : i ∉ s)
    (T : Finset (Fin N)) : Z α (insert i s) a T = Z α s a T - α * a i := by
  unfold Z; rw [Finset.sum_insert hi]; ring

theorem Z_in {N : ℕ} (α : ℝ) (s : Finset (Fin N)) (a : Fin N → ℝ) (i : Fin N) (hi : i ∉ s)
    (T : Finset (Fin N)) (hT : T ⊆ s) :
    Z α (insert i s) a (insert i T) = Z α s a T + (1 - α) * a i := by
  unfold Z; rw [Finset.sum_insert hi, Finset.sum_insert (fun h => hi (hT h))]; ring

theorem Ep_Z {N : ℕ} (α : ℝ) (a : Fin N → ℝ) (s : Finset (Fin N)) : Ep α s (Z α s a) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp [Ep, Z]
  | insert i s hi ih =>
    rw [Ep_step α s i hi (fun T _ => Z_out α s a i hi T) (fun T hT => Z_in α s a i hi T hT)]
    have e1 : Ep α s (fun T => Z α s a T - α * a i) = - (α * a i) := by
      have := Ep_add α s (Z α s a) (fun _ => -(α * a i))
      rw [Ep_const, ih] at this
      rw [← zero_add (-(α * a i)), ← this]
      rfl
    have e2 : Ep α s (fun T => Z α s a T + (1 - α) * a i) = (1 - α) * a i := by
      rw [Ep_add α s (Z α s a) (fun _ => (1 - α) * a i), Ep_const, ih, zero_add]
    rw [e1, e2]; ring

theorem Ep_Z2 {N : ℕ} (α : ℝ) (a b : Fin N → ℝ) (s : Finset (Fin N)) :
    Ep α s (fun T => Z α s a T * Z α s b T) = α * (1 - α) * ∑ i ∈ s, a i * b i := by
  induction s using Finset.induction_on with
  | empty => simp [Ep, Z]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Ep_step α s i hi
      (fun T _ => by rw [Z_out α s a i hi T, Z_out α s b i hi T])
      (fun T hT => by rw [Z_in α s a i hi T hT, Z_in α s b i hi T hT])]
    have key : ∀ p q : ℝ, Ep α s (fun T => (Z α s a T + p) * (Z α s b T + q)) =
        α * (1 - α) * ∑ i ∈ s, a i * b i + p * q := by
      intro p q
      have : (fun T => (Z α s a T + p) * (Z α s b T + q)) = fun T =>
          Z α s a T * Z α s b T + (q * Z α s a T + (p * Z α s b T + p * q)) := by funext T; ring
      rw [this, Ep_add, Ep_add, Ep_add, Ep_smul, Ep_smul, Ep_const, ih, Ep_Z, Ep_Z]; ring
    have k1 := key (-(α * a i)) (-(α * b i))
    have k2 := key ((1 - α) * a i) ((1 - α) * b i)
    simp only [← sub_eq_add_neg] at k1
    rw [k1, k2]; ring

theorem Ep_Z3 {N : ℕ} (α : ℝ) (a b : Fin N → ℝ) (s : Finset (Fin N)) :
    Ep α s (fun T => Z α s a T ^ 2 * Z α s b T) =
      α * (1 - α) * (1 - 2 * α) * ∑ i ∈ s, a i ^ 2 * b i := by
  induction s using Finset.induction_on with
  | empty => simp [Ep, Z]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Ep_step α s i hi
      (fun T _ => by rw [Z_out α s a i hi T, Z_out α s b i hi T])
      (fun T hT => by rw [Z_in α s a i hi T hT, Z_in α s b i hi T hT])]
    have key : ∀ p q : ℝ, Ep α s (fun T => (Z α s a T + p) ^ 2 * (Z α s b T + q)) =
        α * (1 - α) * (1 - 2 * α) * (∑ i ∈ s, a i ^ 2 * b i) +
          (q * (α * (1 - α) * ∑ i ∈ s, a i * a i) + 2 * p * (α * (1 - α) * ∑ i ∈ s, a i * b i))
          + p ^ 2 * q := by
      intro p q
      have : (fun T => (Z α s a T + p) ^ 2 * (Z α s b T + q)) = fun T =>
          Z α s a T ^ 2 * Z α s b T + (q * (Z α s a T * Z α s a T) +
            (2 * p * (Z α s a T * Z α s b T) + (2 * p * q * Z α s a T +
              (p ^ 2 * Z α s b T + p ^ 2 * q)))) := by funext T; ring
      rw [this, Ep_add, Ep_add, Ep_add, Ep_add, Ep_add, Ep_smul, Ep_smul, Ep_smul, Ep_smul,
        Ep_const, ih, Ep_Z, Ep_Z, Ep_Z2, Ep_Z2]; ring
    have k1 := key (-(α * a i)) (-(α * b i))
    have k2 := key ((1 - α) * a i) ((1 - α) * b i)
    simp only [← sub_eq_add_neg] at k1
    rw [k1, k2]; ring

theorem Ep_Z4 {N : ℕ} {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (a : Fin N → ℝ) (s : Finset (Fin N)) :
    Ep α s (fun T => Z α s a T ^ 4) ≤ 3 * (∑ i ∈ s, a i ^ 2) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [Ep, Z]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Ep_step α s i hi (fun T _ => by rw [Z_out α s a i hi T])
      (fun T hT => by rw [Z_in α s a i hi T hT])]
    have key : ∀ p : ℝ, Ep α s (fun T => (Z α s a T + p) ^ 4) =
        Ep α s (fun T => Z α s a T ^ 4) + 4 * p * Ep α s (fun T => Z α s a T ^ 2 * Z α s a T) +
          6 * p ^ 2 * (α * (1 - α) * ∑ i ∈ s, a i * a i) + p ^ 4 := by
      intro p
      have : (fun T => (Z α s a T + p) ^ 4) = fun T =>
          Z α s a T ^ 4 + (4 * p * (Z α s a T ^ 2 * Z α s a T) +
            (6 * p ^ 2 * (Z α s a T * Z α s a T) + (4 * p ^ 3 * Z α s a T + p ^ 4))) := by
        funext T; ring
      rw [this, Ep_add, Ep_add, Ep_add, Ep_add, Ep_smul, Ep_smul, Ep_smul, Ep_const, Ep_Z, Ep_Z2]
      ring
    have k1 := key (-(α * a i))
    have k2 := key ((1 - α) * a i)
    simp only [← sub_eq_add_neg] at k1
    rw [k1, k2]
    set Q := Ep α s (fun T => Z α s a T ^ 4)
    set A := ∑ i ∈ s, a i ^ 2 with hA
    have hA' : ∑ i ∈ s, a i * a i = A := Finset.sum_congr rfl fun i _ => by ring
    rw [hA']
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg _
    have e1 : 0 ≤ α * (1 - α) := by nlinarith
    have e2 : α * (1 - α) ≤ 1 / 4 := by nlinarith [sq_nonneg (α - 1 / 2)]
    set v := α * (1 - α) with hv
    have e3 : (1 - α) * (-(α * a i)) ^ 4 + α * ((1 - α) * a i) ^ 4 = v * (1 - 3 * v) * a i ^ 4 := by
      rw [hv]; ring
    have e4 : v * (1 - 3 * v) * a i ^ 4 ≤ 1 * a i ^ 4 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith
    have e5 : 6 * v ^ 2 * a i ^ 2 * A ≤ 6 * 1 * a i ^ 2 * A := by
      have : v ^ 2 ≤ 1 := by nlinarith
      have h3 : 0 ≤ a i ^ 2 * A := by positivity
      nlinarith
    have e6 : (1 - α) * (Q + 4 * -(α * a i) * Ep α s (fun T => Z α s a T ^ 2 * Z α s a T) +
        6 * (-(α * a i)) ^ 2 * (v * A) + (-(α * a i)) ^ 4) +
        α * (Q + 4 * ((1 - α) * a i) * Ep α s (fun T => Z α s a T ^ 2 * Z α s a T) +
        6 * ((1 - α) * a i) ^ 2 * (v * A) + ((1 - α) * a i) ^ 4) =
        Q + 6 * v ^ 2 * a i ^ 2 * A + ((1 - α) * (-(α * a i)) ^ 4 + α * ((1 - α) * a i) ^ 4) := by
      rw [hv]; ring
    rw [e6, e3]
    nlinarith [sq_nonneg (a i ^ 2)]

/-! ### Basic quantities -/

section basic

variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ}
  {β : Fin N → ℝ} {r : Fin N → Ω → ℝ}

theorem E_const (g : Finset (Fin N) → ℝ) : E α μ (fun T _ => g T) = Ep α Finset.univ g := by
  rw [Ep_univ]; unfold E; simp

theorem Ep_lin (a : Fin N → ℝ) : Ep α Finset.univ (fun T => ∑ i ∈ T, a i) = α * ∑ i, a i := by
  have : (fun T : Finset (Fin N) => ∑ i ∈ T, a i) = fun T => Z α Finset.univ a T + α * ∑ i, a i := by
    funext T; unfold Z; ring
  rw [this, Ep_add, Ep_Z, Ep_const, zero_add]

theorem mS_eq (hβ : Weights β) : mS α β μ = α := by
  unfold mS
  rw [E_const]
  exact (Ep_lin β).trans (by rw [hβ.sum, mul_one])

theorem int_R (hr : ∀ i, Integrable (r i) μ) (T : Finset (Fin N)) :
    ∫ ω, R β r T ω ∂μ = ∑ i ∈ T, β i * ∫ ω, r i ω ∂μ := by
  unfold R
  rw [integral_finsetSum _ fun i _ => (hr i).const_mul _]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

theorem mR_eq (hr : ∀ i, Integrable (r i) μ) : mR α β μ r = α * mr β μ r := by
  unfold mR E mr
  rw [← Ep_lin, Ep_univ]
  exact Finset.sum_congr rfl fun T _ => by rw [int_R hr]

theorem Z_S (hβ : Weights β) (T : Finset (Fin N)) : Z α Finset.univ β T = S β T - α := by
  unfold Z S; rw [hβ.sum, mul_one]

theorem var_S (hβ : Weights β) :
    Var α μ (fun T _ => S β T) = α * (1 - α) * ∑ i, β i ^ 2 := by
  have h : E α μ (fun T _ => S β T) = α := mS_eq hβ
  unfold Var
  rw [h, E_const (fun T => (S β T - α) ^ 2)]
  have := Ep_Z2 α β β Finset.univ
  simp only [Z_S hβ, ← sq] at this
  exact this

theorem rho_sq (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) :
    rho α β μ ^ 2 = (1 - α) / α * ∑ i, β i ^ 2 := by
  have h3 : 0 ≤ ∑ i, β i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 : 0 < 1 - α := by linarith
  unfold rho
  rw [mS_eq hβ, var_S hβ, div_pow, Real.sq_sqrt (by positivity)]
  field_simp

theorem rho_nonneg (h0 : 0 < α) (hβ : Weights β) : 0 ≤ rho α β μ := by
  unfold rho; rw [mS_eq hβ]; positivity

theorem S_pos (hβ : Weights β) {T : Finset (Fin N)} (hT : T ≠ ∅) : 0 < S β T :=
  Finset.sum_pos (fun i _ => hβ.pos i) (Finset.nonempty_iff_ne_empty.2 hT)

theorem S_empty : S β ∅ = 0 := by simp [S]

theorem S_univ (hβ : Weights β) : S β Finset.univ = 1 := hβ.sum

theorem S_le (hβ : Weights β) (T : Finset (Fin N)) : S β T ≤ 1 := by
  rw [← hβ.sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun i _ _ => (hβ.pos i).le

theorem S_eq_one (hβ : Weights β) {T : Finset (Fin N)} (hT : 1 ≤ S β T) : T = Finset.univ := by
  by_contra h
  obtain ⟨i, hi⟩ : ∃ i, i ∉ T := by
    by_contra h'
    push Not at h'
    exact h (Finset.eq_univ_iff_forall.2 h')
  have h2 : S β (insert i T) ≤ 1 := S_le hβ _
  have h3 : S β (insert i T) = β i + S β T := Finset.sum_insert hi
  linarith [hβ.pos i]

theorem univ_ne (hβ : Weights β) : (Finset.univ : Finset (Fin N)) ≠ ∅ := by
  intro h
  have := S_univ hβ
  rw [h, S_empty] at this
  norm_num at this

/-- `-(S - α)/α`, the ratio of the geometric series. -/
noncomputable def y (α : ℝ) (β : Fin N → ℝ) (T : Finset (Fin N)) : ℝ := -((S β T - α) / α)

theorem geomP (h0 : 0 < α) {s : ℝ} (hs : s ≠ 0) (c : ℝ) (k : ℕ) :
    ∑ n ∈ Finset.range (k + 1), (-1) ^ n * (c * (s - α) ^ n) / α ^ (n + 1) =
      c / s * (1 - (-((s - α) / α)) ^ (k + 1)) := by
  have h : ∀ n, (-1) ^ n * (c * (s - α) ^ n) / α ^ (n + 1) = c / α * (-((s - α) / α)) ^ n := by
    intro n
    rw [neg_pow ((s - α) / α), div_pow, pow_succ]
    field_simp
  simp only [h]
  rw [← Finset.mul_sum, geom_sum_eq]
  · have e : -((s - α) / α) - 1 = -(s / α) := by field_simp; ring
    rw [e]
    field_simp
    ring
  · intro h2
    have : s / α = 0 := by
      have e : s / α = 1 - -((s - α) / α) := by field_simp; ring
      rw [e, h2, sub_self]
    rcases div_eq_zero_iff.1 this with h3 | h3
    · exact hs h3
    · exact h0.ne' h3

theorem P_empty (h0 : 0 < α) (hβ : Weights β) (hr : ∀ i, Integrable (r i) μ) (a b : ℕ) (ω : Ω) :
    P α β μ r a b ∅ ω = ((b : ℝ) - a) * mr β μ r := by
  unfold P
  rw [mS_eq hβ, mR_eq hr, S_empty, show R β r ∅ ω = 0 by simp [R]]
  have h : ∀ c : ℝ, ∀ n : ℕ, (-1 : ℝ) ^ n * (c * (0 - α) ^ n) / α ^ (n + 1) = c / α := by
    intro c n
    have : ((-1 : ℝ) ^ n) * (0 - α) ^ n = α ^ n := by rw [← mul_pow]; simp
    rw [mul_left_comm, this, pow_succ]
    field_simp
  simp only [h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem P_ne (h0 : 0 < α) (hβ : Weights β) (hr : ∀ i, Integrable (r i) μ) (a b : ℕ)
    {T : Finset (Fin N)} (hT : T ≠ ∅) (ω : Ω) :
    P α β μ r a b T ω = R β r T ω / S β T - (y α β T ^ (a + 1) * (R β r T ω - α * mr β μ r) +
      y α β T ^ (b + 1) * (α * mr β μ r)) / S β T := by
  unfold P
  rw [mS_eq hβ, mR_eq hr, geomP h0 (S_pos hβ hT).ne', geomP h0 (S_pos hβ hT).ne']
  unfold y
  ring

end basic

/-! ### Variances of affine functions of `R` -/

section quad

variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ}
  {β : Fin N → ℝ} {r : Fin N → Ω → ℝ}

theorem memLp_R (hr : ∀ i, MemLp (r i) 2 μ) (T : Finset (Fin N)) : MemLp (R β r T) 2 μ := by
  have := memLp_finset_sum T (f := fun i ω => β i * r i ω) fun i _ => (hr i).const_mul (β i)
  exact this

/-- The variance as a quadratic polynomial. -/
noncomputable def Q (α : ℝ) (β : Fin N → ℝ) (μ : Measure Ω) (r : Fin N → Ω → ℝ)
    (p : (Finset (Fin N) → ℝ) × (Finset (Fin N) → ℝ)) : ℝ :=
  ∑ T, prob α T * (p.1 T ^ 2 * ∫ ω, R β r T ω ^ 2 ∂μ + 2 * p.1 T * p.2 T * ∫ ω, R β r T ω ∂μ
    + p.2 T ^ 2) - (∑ T, prob α T * (p.1 T * ∫ ω, R β r T ω ∂μ + p.2 T)) ^ 2

theorem Q_cont : Continuous (Q α β μ r) := by
  unfold Q; fun_prop

theorem Q_par (p q : (Finset (Fin N) → ℝ) × (Finset (Fin N) → ℝ)) :
    Q α β μ r (p + q) + Q α β μ r (p - q) = 2 * Q α β μ r p + 2 * Q α β μ r q := by
  have key : ∀ (A B C D A' B' C' D' : ℝ), A + B = 2 * C + 2 * D → A' = C' + D' → B' = C' - D' →
      (A - A' ^ 2) + (B - B' ^ 2) = 2 * (C - C' ^ 2) + 2 * (D - D' ^ 2) := by
    intro A B C D A' B' C' D' h1 h2 h3; subst h2 h3; linear_combination h1
  unfold Q
  apply key
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.sub_apply]
    ring
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
    ring

theorem Var_aff (hr : ∀ i, MemLp (r i) 2 μ) {g : Finset (Fin N) → Ω → ℝ}
    (p : (Finset (Fin N) → ℝ) × (Finset (Fin N) → ℝ))
    (h : ∀ T, ∀ᵐ ω ∂μ, g T ω = p.1 T * R β r T ω + p.2 T) : Var α μ g = Q α β μ r p := by
  have i1 : ∀ T, Integrable (R β r T) μ := fun T => (memLp_R hr T).integrable (by norm_num)
  have i2 : ∀ T, Integrable (fun ω => R β r T ω ^ 2) μ := fun T => (memLp_R hr T).integrable_sq
  have e1 : ∀ T, ∫ ω, g T ω ∂μ = p.1 T * ∫ ω, R β r T ω ∂μ + p.2 T := by
    intro T
    rw [integral_congr_ae (h T), integral_add ((i1 T).const_mul _) (integrable_const _),
      integral_const_mul]
    simp
  have e2 : ∀ T c, ∫ ω, (g T ω - c) ^ 2 ∂μ = p.1 T ^ 2 * ∫ ω, R β r T ω ^ 2 ∂μ +
      2 * p.1 T * (p.2 T - c) * ∫ ω, R β r T ω ∂μ + (p.2 T - c) ^ 2 := by
    intro T c
    have : (fun ω => (g T ω - c) ^ 2) =ᵐ[μ] fun ω => p.1 T ^ 2 * R β r T ω ^ 2 +
        2 * p.1 T * (p.2 T - c) * R β r T ω + (p.2 T - c) ^ 2 := by
      filter_upwards [h T] with ω hω
      rw [hω]; ring
    have j1 : Integrable (fun ω => p.1 T ^ 2 * R β r T ω ^ 2) μ := (i2 T).const_mul _
    have j2 : Integrable (fun ω => 2 * p.1 T * (p.2 T - c) * R β r T ω) μ := (i1 T).const_mul _
    have j3 : Integrable (fun ω => p.1 T ^ 2 * R β r T ω ^ 2 +
        2 * p.1 T * (p.2 T - c) * R β r T ω) μ := j1.add j2
    rw [integral_congr_ae this, integral_add j3 (integrable_const _), integral_add j1 j2,
      integral_const_mul, integral_const_mul]
    simp
  have e3 : E α μ g = ∑ T, prob α T * (p.1 T * ∫ ω, R β r T ω ∂μ + p.2 T) := by
    unfold E; exact Finset.sum_congr rfl fun T _ => by rw [e1]
  unfold Var
  rw [e3]
  unfold Q E
  set m := ∑ T, prob α T * (p.1 T * ∫ ω, R β r T ω ∂μ + p.2 T) with hm
  simp only [e2]
  have e4 : ∀ T, prob α T * (p.1 T ^ 2 * ∫ ω, R β r T ω ^ 2 ∂μ +
      2 * p.1 T * (p.2 T - m) * ∫ ω, R β r T ω ∂μ + (p.2 T - m) ^ 2) =
      prob α T * (p.1 T ^ 2 * ∫ ω, R β r T ω ^ 2 ∂μ + 2 * p.1 T * p.2 T * ∫ ω, R β r T ω ∂μ
        + p.2 T ^ 2) - 2 * m * (prob α T * (p.1 T * ∫ ω, R β r T ω ∂μ + p.2 T)) +
        m ^ 2 * prob α T := by intro T; ring
  simp only [e4]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hm,
    prob_sum]
  ring

/-- Variances of affine functions converge when the coefficients do. -/
theorem tendsto_Var {ι : Type} {l : Filter ι} (hr : ∀ i, MemLp (r i) 2 μ)
    {g : ι → Finset (Fin N) → Ω → ℝ} (u v : ι → Finset (Fin N) → ℝ) (u' v' : Finset (Fin N) → ℝ)
    (h : ∀ n T, ∀ᵐ ω ∂μ, g n T ω = u n T * R β r T ω + v n T)
    (hu : ∀ T, Tendsto (fun n => u n T) l (𝓝 (u' T)))
    (hv : ∀ T, Tendsto (fun n => v n T) l (𝓝 (v' T))) :
    Tendsto (fun n => Var α μ (g n)) l (𝓝 (Q α β μ r (u', v'))) := by
  have e : (fun n => Var α μ (g n)) = fun n => Q α β μ r (u n, v n) := by
    funext n; exact Var_aff hr (u n, v n) (h n)
  rw [e]
  exact (Q_cont.tendsto _).comp ((tendsto_pi_nhds.2 hu).prodMk_nhds (tendsto_pi_nhds.2 hv))

theorem Var_lower (h0 : 0 < α) (h1 : α < 1) {g : Finset (Fin N) → Ω → ℝ} {e : ℝ}
    {T₀ : Finset (Fin N)} (hT : T₀ ≠ ∅) (he : ∀ ω, g ∅ ω = e) (hg : MemLp (g T₀) 2 μ) :
    min (prob α (∅ : Finset (Fin N))) (prob α T₀) / 2 * ∫ ω, (g T₀ ω - e) ^ 2 ∂μ ≤ Var α μ g := by
  set c := E α μ g
  set κ := min (prob α (∅ : Finset (Fin N))) (prob α T₀) with hκ
  have w0 := prob_pos h0 h1 (∅ : Finset (Fin N))
  have w1 := prob_pos h0 h1 T₀
  have hκ0 : 0 < κ := lt_min w0 w1
  have k0 : κ ≤ prob α (∅ : Finset (Fin N)) := min_le_left _ _
  have k1 : κ ≤ prob α T₀ := min_le_right _ _
  have i1 : Integrable (fun ω => (g T₀ ω - c) ^ 2) μ := (hg.sub (memLp_const c)).integrable_sq
  have i2 : Integrable (fun ω => (g T₀ ω - e) ^ 2) μ := (hg.sub (memLp_const e)).integrable_sq
  have s1 : prob α (∅ : Finset (Fin N)) * (e - c) ^ 2 + prob α T₀ * ∫ ω, (g T₀ ω - c) ^ 2 ∂μ ≤
      Var α μ g := by
    have s2 : ∑ T ∈ ({∅, T₀} : Finset (Finset (Fin N))), prob α T * ∫ ω, (g T ω - c) ^ 2 ∂μ ≤
        ∑ T, prob α T * ∫ ω, (g T ω - c) ^ 2 ∂μ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun T _ _ =>
        mul_nonneg (prob_pos h0 h1 T).le (integral_nonneg fun _ => sq_nonneg _)
    rw [Finset.sum_pair (Ne.symm hT)] at s2
    simp only [he, integral_const, probReal_univ, one_smul] at s2
    exact s2
  have s3 : ∫ ω, (g T₀ ω - e) ^ 2 ∂μ ≤ 2 * ∫ ω, (g T₀ ω - c) ^ 2 ∂μ + 2 * (e - c) ^ 2 := by
    have : ∫ ω, (2 * (g T₀ ω - c) ^ 2 + 2 * (e - c) ^ 2) ∂μ =
        2 * ∫ ω, (g T₀ ω - c) ^ 2 ∂μ + 2 * (e - c) ^ 2 := by
      rw [integral_add (i1.const_mul _) (integrable_const _), integral_const_mul]; simp
    rw [← this]
    refine integral_mono i2 ((i1.const_mul _).add (integrable_const _)) fun ω => ?_
    simp only
    nlinarith [sq_nonneg (g T₀ ω - c + (e - c))]
  have p1 : 0 ≤ ∫ ω, (g T₀ ω - c) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have m1 := mul_le_mul_of_nonneg_right k0 (sq_nonneg (e - c))
  have m2 := mul_le_mul_of_nonneg_right k1 p1
  have m3 := mul_le_mul_of_nonneg_left s3 hκ0.le
  linarith

/-- `∫ (H - G)² ≥ ∫ G² / 2 - ∫ H²`. -/
theorem int_sub_sq {G H : Ω → ℝ} (hG : MemLp G 2 μ) (hH : MemLp H 2 μ) :
    (∫ ω, G ω ^ 2 ∂μ) / 2 - ∫ ω, H ω ^ 2 ∂μ ≤ ∫ ω, (H ω - G ω) ^ 2 ∂μ := by
  have i1 := hG.integrable_sq
  have i2 := hH.integrable_sq
  have i3 : Integrable (fun ω => (H ω - G ω) ^ 2) μ := (hH.sub hG).integrable_sq
  have : ∫ ω, G ω ^ 2 ∂μ ≤ ∫ ω, (2 * (H ω - G ω) ^ 2 + 2 * H ω ^ 2) ∂μ :=
    integral_mono i1 ((i3.const_mul _).add (i2.const_mul _)) fun ω => by
      simp only
      nlinarith [sq_nonneg (H ω - G ω + H ω)]
  rw [integral_add (i3.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul] at this
  linarith

theorem ae_zero_of_sq {G : Ω → ℝ} (hG : MemLp G 2 μ) (h : ∫ ω, G ω ^ 2 ∂μ ≤ 0) :
    ∀ᵐ ω ∂μ, G ω = 0 := by
  have h2 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (G ω)) hG.integrable_sq).1
    (le_antisymm h (integral_nonneg fun _ => sq_nonneg _))
  filter_upwards [h2] with ω hω
  simpa using hω

end quad

/-! ### Question 1 -/

section q1

variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ}
  {β : Fin N → ℝ} {r : Fin N → Ω → ℝ}

noncomputable def uP (α : ℝ) (β : Fin N → ℝ) (a : ℕ) (T : Finset (Fin N)) : ℝ :=
  if T = ∅ then 0 else (1 - y α β T ^ (a + 1)) / S β T

noncomputable def vP (α : ℝ) (β : Fin N → ℝ) (m : ℝ) (a b : ℕ) (T : Finset (Fin N)) : ℝ :=
  if T = ∅ then ((b : ℝ) - a) * m else (y α β T ^ (a + 1) - y α β T ^ (b + 1)) * (α * m) / S β T

noncomputable def uE (β : Fin N → ℝ) (T : Finset (Fin N)) : ℝ := if T = ∅ then 0 else 1 / S β T

noncomputable def vE (e : ℝ) (T : Finset (Fin N)) : ℝ := if T = ∅ then e else 0

/-- The numerator of the error on the pattern `T`. -/
noncomputable def Y (α : ℝ) (β : Fin N → ℝ) (μ : Measure Ω) (r : Fin N → Ω → ℝ) (i j : ℕ)
    (T : Finset (Fin N)) (ω : Ω) : ℝ :=
  y α β T ^ i * (R β r T ω - α * mr β μ r) + y α β T ^ j * (α * mr β μ r)

theorem int_r (hr : ∀ i, MemLp (r i) 2 μ) (i : Fin N) : Integrable (r i) μ :=
  (hr i).integrable (by norm_num)

theorem P_rep (h0 : 0 < α) (hβ : Weights β) (hr : ∀ i, MemLp (r i) 2 μ) (a b : ℕ)
    (T : Finset (Fin N)) (ω : Ω) :
    P α β μ r a b T ω = uP α β a T * R β r T ω + vP α β (mr β μ r) a b T := by
  unfold uP vP
  split_ifs with h
  · subst h; rw [P_empty h0 hβ (int_r hr)]; ring
  · rw [P_ne h0 hβ (int_r hr) a b h]; ring

theorem est_rep (e : ℝ) (T : Finset (Fin N)) (ω : Ω) :
    est β r (fun _ => e) T ω = uE β T * R β r T ω + vE e T := by
  unfold uE vE est
  split_ifs with h
  · ring
  · ring

theorem Var_est (hr : ∀ i, MemLp (r i) 2 μ) (e : ℝ) :
    Var α μ (est β r fun _ => e) = Q α β μ r (uE β, vE e) :=
  Var_aff hr (uE β, vE e) fun T => ae_of_all _ fun ω => est_rep e T ω

theorem P_Y (h0 : 0 < α) (hβ : Weights β) (hr : ∀ i, MemLp (r i) 2 μ) (n i j : ℕ)
    {T : Finset (Fin N)} (hT : T ≠ ∅) (ω : Ω) :
    P α β μ r (n + i) (n + j) T ω = R β r T ω / S β T - y α β T ^ (n + 1) * (Y α β μ r i j T ω
      / S β T) := by
  rw [P_ne h0 hβ (int_r hr) _ _ hT]
  unfold Y
  ring

theorem y_lt (h0 : 0 < α) {T : Finset (Fin N)} (hS : 0 < S β T) (h : S β T < 2 * α) :
    |y α β T| < 1 := by
  unfold y
  rw [abs_neg, abs_div, abs_of_pos h0, div_lt_one h0, abs_lt]
  constructor <;> linarith

theorem y_gt (h0 : 0 < α) {T : Finset (Fin N)} (h : 2 * α < S β T) : y α β T < -1 := by
  unfold y
  rw [neg_lt_neg_iff, lt_div_iff₀ h0]; linarith

theorem y_le (h0 : 0 < α) {T : Finset (Fin N)} (h : 2 * α ≤ S β T) : y α β T ≤ -1 := by
  unfold y
  rw [neg_le_neg_iff, le_div_iff₀ h0]; linarith

theorem y_eq (h0 : 0 < α) {T : Finset (Fin N)} (h : S β T = 2 * α) : y α β T = -1 := by
  unfold y
  rw [h]; field_simp; ring

theorem memLp_Y (hr : ∀ i, MemLp (r i) 2 μ) (i j : ℕ) (T : Finset (Fin N)) :
    MemLp (Y α β μ r i j T) 2 μ := by
  have := (((memLp_R (β := β) hr T).sub (memLp_const (α * mr β μ r))).const_mul (y α β T ^ i)).add
    (memLp_const (y α β T ^ j * (α * mr β μ r)))
  exact this

theorem memLp_P (h0 : 0 < α) (hβ : Weights β) (hr : ∀ i, MemLp (r i) 2 μ) (a b : ℕ)
    (T : Finset (Fin N)) : MemLp (P α β μ r a b T) 2 μ := by
  have := ((memLp_R (β := β) hr T).const_mul (uP α β a T)).add
    (memLp_const (μ := μ) (vP α β (mr β μ r) a b T))
  exact this.congr_norm ((this.1).congr (ae_of_all _ fun ω => (P_rep h0 hβ hr a b T ω).symm))
    (ae_of_all _ fun ω => by rw [P_rep h0 hβ hr]; rfl)

/-- Divergence to infinity. -/
theorem diverge (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) (hr : ∀ i, MemLp (r i) 2 μ) (i j : ℕ)
    {T : Finset (Fin N)} (hT : 2 * α < S β T) (hY : ¬ ∀ᵐ ω ∂μ, Y α β μ r i j T ω = 0) :
    Tendsto (fun n => V α β μ r (n + i) (n + j)) atTop atTop := by
  have hne : T ≠ ∅ := by rintro rfl; rw [S_empty] at hT; linarith
  have hS := S_pos hβ hne
  set e := ((j : ℝ) - i) * mr β μ r with he
  set I := ∫ ω, Y α β μ r i j T ω ^ 2 ∂μ with hI
  have hI0 : 0 < I := by
    by_contra h
    exact hY (ae_zero_of_sq (memLp_Y hr i j T) (not_lt.1 h))
  have hH : MemLp (fun ω => R β r T ω / S β T - e) 2 μ := by
    have := ((memLp_R (β := β) hr T).const_mul (S β T)⁻¹).sub (memLp_const (μ := μ) e)
    refine this.congr_norm (this.1.congr (ae_of_all _ fun ω => ?_)) (ae_of_all _ fun ω => ?_) <;>
      simp [div_eq_inv_mul]
  set K := ∫ ω, (R β r T ω / S β T - e) ^ 2 ∂μ with hK
  set κ := min (prob α (∅ : Finset (Fin N))) (prob α T) with hκ
  have hκ0 : 0 < κ := lt_min (prob_pos h0 h1 _) (prob_pos h0 h1 _)
  have low : ∀ n, κ / 2 * ((y α β T ^ 2) ^ (n + 1) * (I / S β T ^ 2 / 2) - K) ≤
      V α β μ r (n + i) (n + j) := by
    intro n
    have l1 := Var_lower (g := P α β μ r (n + i) (n + j)) (e := e) h0 h1 hne
      (fun ω => by rw [P_empty h0 hβ (int_r hr), he]; push_cast; ring) (memLp_P h0 hβ hr _ _ T)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) l1
    have hG : MemLp (fun ω => y α β T ^ (n + 1) / S β T * Y α β μ r i j T ω) 2 μ :=
      (memLp_Y hr i j T).const_mul _
    have l2 := int_sub_sq hG hH
    have e1 : ∫ ω, (y α β T ^ (n + 1) / S β T * Y α β μ r i j T ω) ^ 2 ∂μ =
        (y α β T ^ 2) ^ (n + 1) * (I / S β T ^ 2) := by
      simp only [mul_pow]
      rw [integral_const_mul, ← hI, div_pow, ← pow_mul, ← pow_mul, mul_comm (n + 1) 2]
      ring
    have e2 : ∀ ω, P α β μ r (n + i) (n + j) T ω - e =
        (R β r T ω / S β T - e) - y α β T ^ (n + 1) / S β T * Y α β μ r i j T ω := by
      intro ω; rw [P_Y h0 hβ hr n i j hne]; ring
    simp only [e2]
    rw [e1] at l2
    linarith
  refine tendsto_atTop_mono low ?_
  have hy : 1 < y α β T ^ 2 := by nlinarith [y_gt h0 hT]
  have t1 := (tendsto_pow_atTop_atTop_of_one_lt hy).comp (tendsto_add_atTop_nat 1)
  have t2 := (t1.atTop_mul_const (show 0 < I / S β T ^ 2 / 2 by positivity))
  have t3 := (tendsto_atTop_add_const_right _ (-K) t2).const_mul_atTop (half_pos hκ0)
  exact t3

/-- The exact criterion. -/
theorem criterion (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) (hr : ∀ i, MemLp (r i) 2 μ)
    (i j : ℕ) : Converges α β μ r i j ↔
      ∀ T, 2 * α ≤ S β T → ∀ᵐ ω ∂μ, Y α β μ r i j T ω = 0 := by
  set e := ((j : ℝ) - i) * mr β μ r with he
  have small : ∀ T, T ≠ ∅ → S β T < 2 * α → ∀ k, Tendsto (fun n => y α β T ^ (n + k + 1)) atTop
      (𝓝 0) := fun T hT h k =>
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (y_lt h0 (S_pos hβ hT) h)).comp
      ((tendsto_add_atTop_nat 1).comp (tendsto_add_atTop_nat k))
  constructor
  · intro hC
    -- strictly large patterns
    have big : ∀ T, 2 * α < S β T → ∀ᵐ ω ∂μ, Y α β μ r i j T ω = 0 := by
      intro T hT
      by_contra hY
      exact not_tendsto_nhds_of_tendsto_atTop (diverge h0 h1 hβ hr i j hT hY) _ hC
    -- the oscillating part
    let uH : Finset (Fin N) → ℝ := fun T => if S β T = 2 * α then (-1) ^ i / S β T else 0
    let vH : Finset (Fin N) → ℝ := fun T => if S β T = 2 * α then
      ((-1) ^ j - (-1) ^ i) * (α * mr β μ r) / S β T else 0
    have hH : ∀ T, S β T = 2 * α → ∀ ω, uH T * R β r T ω + vH T = Y α β μ r i j T ω / S β T := by
      intro T hT ω
      simp only [uH, vH, if_pos hT, Y, y_eq h0 hT]; ring
    have osc : ∀ s : ℕ, Tendsto (fun n => V α β μ r (2 * n + s + i) (2 * n + s + j)) atTop
        (𝓝 (Q α β μ r (uE β + (-1 : ℝ) ^ s • uH, vE e + (-1 : ℝ) ^ s • vH))) := by
      intro s
      have tt : Tendsto (fun n : ℕ => 2 * n + s) atTop atTop :=
        tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
      refine tendsto_Var (g := fun n => P α β μ r (2 * n + s + i) (2 * n + s + j)) hr
        (fun n T => if S β T < 2 * α then uP α β (2 * n + s + i) T else
          uE β T + (-1 : ℝ) ^ s * uH T)
        (fun n T => if S β T < 2 * α then vP α β (mr β μ r) (2 * n + s + i) (2 * n + s + j) T else
          vE e T + (-1 : ℝ) ^ s * vH T) _ _ ?_ ?_ ?_
      · intro n T
        by_cases hT : S β T < 2 * α
        · simp only [if_pos hT]
          exact ae_of_all _ fun ω => P_rep h0 hβ hr _ _ T ω
        · simp only [if_neg hT]
          have hne : T ≠ ∅ := by rintro rfl; rw [S_empty] at hT; exact hT (by linarith)
          rcases (not_lt.1 hT).lt_or_eq with h | h
          · filter_upwards [big T h] with ω hω
            rw [P_Y h0 hβ hr _ _ _ hne, hω]
            simp only [uH, vH, if_neg h.ne', uE, vE, if_neg hne]
            ring
          · refine ae_of_all _ fun ω => ?_
            have e1 : (uE β T + (-1 : ℝ) ^ s * uH T) * R β r T ω + (vE e T + (-1 : ℝ) ^ s * vH T) =
                (uE β T * R β r T ω + vE e T) + (-1 : ℝ) ^ s * (uH T * R β r T ω + vH T) := by ring
            rw [P_Y h0 hβ hr _ _ _ hne, e1, hH T h.symm, y_eq h0 h.symm]
            simp only [uE, vE, if_neg hne]
            have e2 : (-1 : ℝ) ^ (2 * n + s + 1) = - (-1) ^ s := by
              rw [pow_succ, pow_add, pow_mul]; simp
            rw [e2]; ring
      · intro T
        by_cases hT : S β T < 2 * α
        · simp only [if_pos hT, Pi.add_apply, Pi.smul_apply, smul_eq_mul, uH, if_neg hT.ne]
          unfold uP uE
          split_ifs with h
          · simp
          · have := ((small T h hT i).comp tt).const_sub 1 |>.div_const (S β T)
            simpa using this
        · simp only [if_neg hT]
          exact tendsto_const_nhds
      · intro T
        by_cases hT : S β T < 2 * α
        · simp only [if_pos hT, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vH, if_neg hT.ne]
          unfold vP vE
          split_ifs with h
          · have : ∀ n : ℕ, (((2 * n + s + j : ℕ) : ℝ) - ((2 * n + s + i : ℕ) : ℝ)) * mr β μ r = e := by
              intro n; rw [he]; push_cast; ring
            simp only [this]
            simp
          · have := ((((small T h hT i).comp tt).sub ((small T h hT j).comp tt)).mul_const
              (α * mr β μ r)).div_const (S β T)
            simpa using this
        · simp only [if_neg hT]
          exact tendsto_const_nhds
    have lim : ∀ s : ℕ, Q α β μ r (uE β + (-1 : ℝ) ^ s • uH, vE e + (-1 : ℝ) ^ s • vH) =
        Q α β μ r (uE β, vE e) := by
      intro s
      have tt : Tendsto (fun n : ℕ => 2 * n + s) atTop atTop :=
        tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
      have := hC.comp tt
      rw [Var_est hr] at this
      exact tendsto_nhds_unique (osc s) this
    have par := Q_par (α := α) (β := β) (μ := μ) (r := r) (uE β, vE e) (uH, vH)
    have l0 := lim 0
    have l1 := lim 1
    simp only [pow_zero, one_smul, pow_one, neg_smul, ← sub_eq_add_neg] at l0 l1
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk] at par
    rw [l0, l1] at par
    have hQ : Q α β μ r (uH, vH) = 0 := by linarith
    intro T hT
    rcases hT.lt_or_eq with h | h
    · exact big T h
    · have hne : T ≠ ∅ := by rintro rfl; rw [S_empty] at h; linarith
      have hg : MemLp (fun ω => uH T * R β r T ω + vH T) 2 μ :=
        ((memLp_R (β := β) hr T).const_mul (uH T)).add (memLp_const (vH T))
      have l2 := Var_lower (g := fun T ω => uH T * R β r T ω + vH T) (e := 0) h0 h1 hne
        (fun ω => by
          have : S β ∅ ≠ 2 * α := by rw [S_empty]; linarith
          simp only [uH, vH, if_neg this]; simp) hg
      rw [Var_aff hr (uH, vH) (fun T => ae_of_all _ fun ω => rfl), hQ] at l2
      have hκ0 : 0 < min (prob α (∅ : Finset (Fin N))) (prob α T) :=
        lt_min (prob_pos h0 h1 _) (prob_pos h0 h1 _)
      simp only [sub_zero] at l2
      have l3 : ∫ ω, (uH T * R β r T ω + vH T) ^ 2 ∂μ ≤ 0 := by
        by_contra h'
        push Not at h'
        have := mul_pos (half_pos hκ0) h'
        linarith
      filter_upwards [ae_zero_of_sq hg l3] with ω hω
      rw [hH T h.symm] at hω
      rcases div_eq_zero_iff.1 hω with h3 | h3
      · exact h3
      · exact absurd h3 (S_pos hβ hne).ne'
  · intro hY
    unfold Converges
    rw [Var_est hr]
    refine tendsto_Var (g := fun n => P α β μ r (n + i) (n + j)) hr
      (fun n T => if S β T < 2 * α then uP α β (n + i) T else uE β T)
      (fun n T => if S β T < 2 * α then vP α β (mr β μ r) (n + i) (n + j) T else vE e T) _ _ ?_ ?_ ?_
    · intro n T
      by_cases hT : S β T < 2 * α
      · simp only [if_pos hT]
        exact ae_of_all _ fun ω => P_rep h0 hβ hr _ _ T ω
      · simp only [if_neg hT]
        have hne : T ≠ ∅ := by rintro rfl; rw [S_empty] at hT; exact hT (by linarith)
        filter_upwards [hY T (not_lt.1 hT)] with ω hω
        rw [P_Y h0 hβ hr _ _ _ hne, hω]
        simp only [uE, vE, if_neg hne]
        ring
    · intro T
      by_cases hT : S β T < 2 * α
      · simp only [if_pos hT]
        unfold uP uE
        split_ifs with h
        · simp
        · have := (small T h hT i).const_sub 1 |>.div_const (S β T)
          simpa using this
      · simp only [if_neg hT]
        exact tendsto_const_nhds
    · intro T
      by_cases hT : S β T < 2 * α
      · simp only [if_pos hT]
        unfold vP vE
        split_ifs with h
        · have : ∀ n : ℕ, (((n + j : ℕ) : ℝ) - ((n + i : ℕ) : ℝ)) * mr β μ r = e := by
            intro n; rw [he]; push_cast; ring
          simp only [this]
          exact tendsto_const_nhds
        · have := (((small T h hT i).sub (small T h hT j)).mul_const
            (α * mr β μ r)).div_const (S β T)
          simpa using this
      · simp only [if_neg hT]
        exact tendsto_const_nhds

theorem Y_univ (hβ : Weights β) (i j : ℕ) (ω : Ω) : Y α β μ r i j Finset.univ ω =
    (-((1 - α) / α)) ^ i * ((∑ k, β k * r k ω) - α * mr β μ r) +
      (-((1 - α) / α)) ^ j * (α * mr β μ r) := by
  unfold Y y
  rw [S_univ hβ]; rfl

theorem int_rbar (hr : ∀ i, MemLp (r i) 2 μ) : ∫ ω, ∑ k, β k * r k ω ∂μ = mr β μ r := by
  have := int_R (β := β) (int_r hr) Finset.univ
  exact this

theorem mr_of_const (hr : ∀ i, MemLp (r i) 2 μ) {c : ℝ}
    (h : ∀ᵐ ω ∂μ, ∑ k, β k * r k ω = c) : mr β μ r = c := by
  rw [← int_rbar hr, integral_congr_ae h]; simp

/-- What the identity on the full pattern says. -/
theorem full (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) (hr : ∀ i, MemLp (r i) 2 μ) (i j : ℕ)
    (h : ∀ᵐ ω ∂μ, Y α β μ r i j Finset.univ ω = 0) :
    (∀ᵐ ω ∂μ, ∑ k, β k * r k ω = mr β μ r) ∧
      (mr β μ r = 0 ∨ (-((1 - α) / α)) ^ (i + 1) = (-((1 - α) / α)) ^ j) := by
  set q := -((1 - α) / α) with hq
  have hq0 : q ≠ 0 := by
    rw [hq, neg_ne_zero]; exact (div_pos (by linarith) h0).ne'
  have a1 : ∀ᵐ ω ∂μ, ∑ k, β k * r k ω = α * mr β μ r - q ^ j * (α * mr β μ r) / q ^ i := by
    filter_upwards [h] with ω hω
    rw [Y_univ hβ, ← hq] at hω
    have : q ^ i ≠ 0 := pow_ne_zero _ hq0
    field_simp
    linear_combination hω
  have a2 := mr_of_const hr a1
  refine ⟨?_, ?_⟩
  · filter_upwards [a1] with ω hω
    rw [hω, ← a2]
  · by_cases hm : mr β μ r = 0
    · exact Or.inl hm
    · right
      have h3 : q ^ i ≠ 0 := pow_ne_zero _ hq0
      have h4 : α * q = α - 1 := by rw [hq]; field_simp; ring
      set m := mr β μ r
      have h5 : m * q ^ i = α * m * q ^ i - q ^ j * (α * m) := by
        have : m * q ^ i = (α * m - q ^ j * (α * m) / q ^ i) * q ^ i := congrArg (· * q ^ i) a2
        rw [this, sub_mul, div_mul_cancel₀ _ h3]
      have h6 : (α * m) * (q ^ (i + 1) - q ^ j) = 0 := by
        rw [pow_succ]
        linear_combination m * q ^ i * h4 - h5
      rcases mul_eq_zero.1 h6 with h7 | h7
      · rcases mul_eq_zero.1 h7 with h8 | h8
        · exact absurd h8 h0.ne'
        · exact absurd h8 hm
      · linarith

theorem above (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) (hr : ∀ i, MemLp (r i) 2 μ)
    (h : 1 / 2 < α) (i j : ℕ) : Converges α β μ r i j :=
  (criterion h0 h1 hβ hr i j).2 fun T hT => by have := S_le hβ T; linarith

theorem at_half (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) (hr : ∀ i, MemLp (r i) 2 μ)
    (h : α = 1 / 2) (i j : ℕ) : Converges α β μ r i j ↔ (∀ᵐ ω ∂μ, ∑ k, β k * r k ω = 0) ∨
      (Odd (i + j) ∧ ∀ᵐ ω ∂μ, ∑ k, β k * r k ω = mr β μ r) := by
  rw [criterion h0 h1 hβ hr i j]
  have hq : -((1 - α) / α) = -1 := by rw [h]; norm_num
  constructor
  · intro H
    obtain ⟨b1, b2⟩ := full h0 h1 hβ hr i j (H _ (by rw [S_univ hβ]; linarith))
    rcases b2 with b2 | b2
    · left; rwa [b2] at b1
    · right
      refine ⟨?_, b1⟩
      rw [hq] at b2
      by_contra h3
      rw [Nat.not_odd_iff_even] at h3
      have h4 : (-1 : ℝ) ^ (i + 1) * (-1) ^ j = (-1) ^ j * (-1) ^ j := by rw [b2]
      rw [← pow_add, ← pow_add, Even.neg_one_pow (Even.add_self j),
        show i + 1 + j = i + j + 1 by ring, pow_succ, h3.neg_one_pow] at h4
      norm_num at h4
  · intro H T hT
    rw [S_eq_one hβ (T := T) (by linarith)]
    rcases H with H | ⟨H1, H2⟩
    · have hm := mr_of_const hr H
      filter_upwards [H] with ω hω
      rw [Y_univ hβ, hω, hm]; ring
    · filter_upwards [H2] with ω hω
      rw [Y_univ hβ, hω, hq]
      have : (-1 : ℝ) ^ j = - (-1) ^ i := by
        rw [Nat.odd_add] at H1
        rcases Nat.even_or_odd j with hj | hj
        · rw [hj.neg_one_pow, (H1.2 hj).neg_one_pow]; norm_num
        · have : Even i := by
            by_contra h3
            rw [Nat.not_even_iff_odd] at h3
            exact (Nat.not_even_iff_odd.2 hj) (H1.1 h3)
          rw [hj.neg_one_pow, this.neg_one_pow]
      rw [this, h]; ring

theorem pow_inj_q (h0 : 0 < α) (h : α < 1 / 2) {a b : ℕ}
    (hab : (-((1 - α) / α)) ^ a = (-((1 - α) / α)) ^ b) : a = b := by
  have h2 := congrArg abs hab
  rw [abs_pow, abs_pow, abs_neg] at h2
  have h3 : 1 < |(1 - α) / α| := by
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    rw [lt_div_iff₀ h0]; linarith
  exact pow_right_injective₀ (by linarith) h3.ne' h2

theorem below (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) (hr : ∀ i, MemLp (r i) 2 μ)
    (h : α < 1 / 2) (hb : ∀ k, β k ≤ 1 - 2 * α) (i j : ℕ) : Converges α β μ r i j ↔
      (∀ k, ∀ᵐ ω ∂μ, r k ω = 0) ∨ (j = i + 1 ∧ ∀ k, ∀ᵐ ω ∂μ, r k ω = mr β μ r) := by
  rw [criterion h0 h1 hβ hr i j]
  constructor
  · intro H
    obtain ⟨b1, b2⟩ := full h0 h1 hβ hr i j (H _ (by rw [S_univ hβ]; linarith))
    have hy : ∀ k, y α β (Finset.univ.erase k) ≠ 0 := by
      intro k
      have hS : S β (Finset.univ.erase k) = 1 - β k := by
        have := Finset.add_sum_erase Finset.univ β (Finset.mem_univ k)
        rw [hβ.sum] at this
        unfold S; linarith
      have := y_le h0 (T := Finset.univ.erase k) (by rw [hS]; linarith [hb k])
      linarith
    have hS : ∀ k, S β (Finset.univ.erase k) = 1 - β k := by
      intro k
      have := Finset.add_sum_erase Finset.univ β (Finset.mem_univ k)
      rw [hβ.sum] at this
      unfold S; linarith
    have hR : ∀ k ω, R β r (Finset.univ.erase k) ω = (∑ l, β l * r l ω) - β k * r k ω := by
      intro k ω
      have := Finset.add_sum_erase Finset.univ (fun l => β l * r l ω) (Finset.mem_univ k)
      unfold R; linarith
    rcases b2 with b2 | b2
    · left
      intro k
      filter_upwards [b1, H (Finset.univ.erase k) (by rw [hS]; linarith [hb k])] with ω h2 h3
      unfold Y at h3
      rw [hR, h2, b2] at h3
      have h4 : y α β (Finset.univ.erase k) ^ i * (β k * r k ω) = 0 := by linear_combination -h3
      rcases mul_eq_zero.1 h4 with h5 | h5
      · exact absurd h5 (pow_ne_zero _ (hy k))
      · exact (mul_eq_zero.1 h5).resolve_left (hβ.pos k).ne'
    · right
      have hj : j = i + 1 := (pow_inj_q h0 h b2).symm
      refine ⟨hj, fun k => ?_⟩
      filter_upwards [b1, H (Finset.univ.erase k) (by rw [hS]; linarith [hb k])] with ω h2 h3
      unfold Y at h3
      rw [hR, h2, hj, pow_succ] at h3
      have h6 : y α β (Finset.univ.erase k) * α = α - (1 - β k) := by
        unfold y; rw [hS]; field_simp; ring
      have h4 : y α β (Finset.univ.erase k) ^ i * (β k * (r k ω - mr β μ r)) = 0 := by
        linear_combination -h3 + y α β (Finset.univ.erase k) ^ i * mr β μ r * h6
      rcases mul_eq_zero.1 h4 with h5 | h5
      · exact absurd h5 (pow_ne_zero _ (hy k))
      · have := (mul_eq_zero.1 h5).resolve_left (hβ.pos k).ne'
        linarith
  · intro H T _
    rcases H with H | ⟨H1, H2⟩
    · have hm : mr β μ r = 0 := by
        unfold mr
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [integral_congr_ae (H k)]; simp
      filter_upwards [ae_all_iff.2 H] with ω hω
      unfold Y R
      rw [hm]
      simp [hω]
    · filter_upwards [ae_all_iff.2 H2] with ω hω
      have e1 : R β r T ω = S β T * mr β μ r := by
        unfold R S
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by rw [hω]
      unfold Y
      rw [e1, H1, pow_succ]
      have h6 : y α β T * α = α - S β T := by unfold y; field_simp; ring
      linear_combination y α β T ^ i * mr β μ r * h6

theorem below_div (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) (hr : ∀ i, MemLp (r i) 2 μ)
    (h : α < 1 / 2) (i j : ℕ)
    (H : (¬ ∀ᵐ ω ∂μ, ∑ k, β k * r k ω = mr β μ r) ∨ (j ≠ i + 1 ∧ mr β μ r ≠ 0)) :
    Tendsto (fun n => V α β μ r (n + i) (n + j)) atTop atTop := by
  refine diverge h0 h1 hβ hr i j (T := Finset.univ) (by rw [S_univ hβ]; linarith) fun hY => ?_
  obtain ⟨b1, b2⟩ := full h0 h1 hβ hr i j hY
  rcases H with H | ⟨H1, H2⟩
  · exact H b1
  · rcases b2 with b2 | b2
    · exact H2 b2
    · exact H1 (pow_inj_q h0 h b2).symm

theorem above_ab (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) (hr : ∀ i, MemLp (r i) 2 μ)
    (h : 1 / 2 < α) (a b : ℕ → ℕ) (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    (mr β μ r = 0 → Tendsto (fun n => V α β μ r (a n) (b n)) atTop
        (𝓝 (Var α μ (est β r fun _ => 0)))) ∧
      (mr β μ r ≠ 0 → Tendsto (fun n => |(b n : ℝ) - a n|) atTop atTop →
        Tendsto (fun n => V α β μ r (a n) (b n)) atTop atTop) := by
  have small : ∀ T, T ≠ ∅ → ∀ c : ℕ → ℕ, Tendsto c atTop atTop →
      Tendsto (fun n => y α β T ^ (c n + 1)) atTop (𝓝 0) := fun T hT c hc =>
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (y_lt h0 (S_pos hβ hT)
      (by have := S_le hβ T; linarith))).comp ((tendsto_add_atTop_nat 1).comp hc)
  constructor
  · intro hm
    rw [Var_est hr]
    refine tendsto_Var (g := fun n => P α β μ r (a n) (b n)) hr (fun n => uP α β (a n))
      (fun n => vP α β (mr β μ r) (a n) (b n)) _ _
      (fun n T => ae_of_all _ fun ω => P_rep h0 hβ hr _ _ T ω) ?_ ?_
    · intro T
      unfold uP uE
      split_ifs with hT
      · simp
      · have := (small T hT a ha).const_sub 1 |>.div_const (S β T)
        simpa using this
    · intro T
      unfold vP vE
      rw [hm]
      split_ifs with hT <;> simp
  · intro hm hd
    have hne := univ_ne hβ
    set m := mr β μ r with hmdef
    set κ := min (prob α (∅ : Finset (Fin N))) (prob α (Finset.univ : Finset (Fin N))) with hκ
    have hκ0 : 0 < κ := lt_min (prob_pos h0 h1 _) (prob_pos h0 h1 _)
    -- the second moment on the full pattern stays bounded
    let J : ℕ → ℝ := fun n => ∫ ω, P α β μ r (a n) (b n) Finset.univ ω ^ 2 ∂μ
    have hJ : ∀ n, J n = uP α β (a n) Finset.univ ^ 2 * ∫ ω, R β r Finset.univ ω ^ 2 ∂μ +
        2 * uP α β (a n) Finset.univ * vP α β m (a n) (b n) Finset.univ *
          ∫ ω, R β r Finset.univ ω ∂μ + vP α β m (a n) (b n) Finset.univ ^ 2 := by
      intro n
      have i1 : Integrable (R β r Finset.univ) μ := (memLp_R hr _).integrable (by norm_num)
      have i2 : Integrable (fun ω => R β r Finset.univ ω ^ 2) μ := (memLp_R hr _).integrable_sq
      have j1 := i2.const_mul (uP α β (a n) Finset.univ ^ 2)
      have j2 := i1.const_mul (2 * uP α β (a n) Finset.univ * vP α β m (a n) (b n) Finset.univ)
      have e1 : ∀ ω, P α β μ r (a n) (b n) Finset.univ ω ^ 2 =
          uP α β (a n) Finset.univ ^ 2 * R β r Finset.univ ω ^ 2 +
          2 * uP α β (a n) Finset.univ * vP α β m (a n) (b n) Finset.univ * R β r Finset.univ ω +
            vP α β m (a n) (b n) Finset.univ ^ 2 := by
        intro ω; rw [P_rep h0 hβ hr]; ring
      simp only [J, e1]
      rw [integral_add (j1.add j2 : Integrable (fun ω => _ + _) μ) (integrable_const _),
        integral_add j1 j2, integral_const_mul, integral_const_mul]
      simp
    have tu : Tendsto (fun n => uP α β (a n) Finset.univ) atTop (𝓝 (1 / S β Finset.univ)) := by
      unfold uP
      simp only [if_neg hne]
      have := (small _ hne a ha).const_sub 1 |>.div_const (S β Finset.univ)
      simpa using this
    have tv : Tendsto (fun n => vP α β m (a n) (b n) Finset.univ) atTop (𝓝 0) := by
      unfold vP
      simp only [if_neg hne]
      have := (((small _ hne a ha).sub (small _ hne b hb)).mul_const (α * m)).div_const
        (S β Finset.univ)
      simpa using this
    obtain ⟨B, hB⟩ : ∃ B, ∀ n, J n ≤ B := by
      have t : Tendsto J atTop (𝓝 ((1 / S β Finset.univ) ^ 2 * ∫ ω, R β r Finset.univ ω ^ 2 ∂μ +
          2 * (1 / S β Finset.univ) * 0 * ∫ ω, R β r Finset.univ ω ∂μ + 0 ^ 2)) := by
        rw [show J = _ from funext hJ]
        exact (((tu.pow 2).mul_const _).add (((tu.const_mul 2).mul tv).mul_const _)).add (tv.pow 2)
      obtain ⟨B, hB⟩ := t.bddAbove_range
      exact ⟨B, fun n => hB ⟨n, rfl⟩⟩
    have low : ∀ n, κ / 2 * (|(b n : ℝ) - a n| ^ 2 * (m ^ 2 / 2) - B) ≤
        V α β μ r (a n) (b n) := by
      intro n
      have l1 := Var_lower (g := P α β μ r (a n) (b n)) (e := ((b n : ℝ) - a n) * m) h0 h1 hne
        (fun ω => P_empty h0 hβ (int_r hr) _ _ ω) (memLp_P h0 hβ hr _ _ _)
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) l1
      have l2 := int_sub_sq (μ := μ) (memLp_const (((b n : ℝ) - a n) * m))
        (memLp_P h0 hβ hr (a n) (b n) Finset.univ)
      simp only [integral_const, probReal_univ, one_smul] at l2
      have l3 := hB n
      simp only [J] at l3
      rw [sq_abs]
      nlinarith
    refine tendsto_atTop_mono low ?_
    have t1 := (tendsto_pow_atTop (two_ne_zero)).comp hd
    have t2 := t1.atTop_mul_const (show 0 < m ^ 2 / 2 by positivity)
    exact (tendsto_atTop_add_const_right _ (-B) t2).const_mul_atTop (half_pos hκ0)

theorem ans1 : Question1 := by
  intro N Ω _ μ _ α β r h0 h1 hβ hr
  exact ⟨fun i j => criterion h0 h1 hβ hr i j, fun h i j => above h0 h1 hβ hr h i j,
    fun h i j => at_half h0 h1 hβ hr h i j, fun h hb i j => below h0 h1 hβ hr h hb i j,
    fun h i j H => below_div h0 h1 hβ hr h i j H, fun h a b ha hb => above_ab h0 h1 hβ hr h a b ha hb⟩

end q1

/-! ### Bounded functions -/

section bdd

variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ}
  {β : Fin N → ℝ} {r : Fin N → Ω → ℝ}

/-- Measurable and bounded for each pattern. -/
def Bd (g : Finset (Fin N) → Ω → ℝ) : Prop :=
  ∀ T, Measurable (g T) ∧ ∃ C, ∀ ω, |g T ω| ≤ C

theorem Bd.int {g : Finset (Fin N) → Ω → ℝ} (h : Bd g) (T : Finset (Fin N)) :
    Integrable (g T) μ := by
  obtain ⟨h1, C, h2⟩ := h T
  exact Integrable.of_bound h1.aestronglyMeasurable C (ae_of_all _ h2)

theorem Bd.pat (c : Finset (Fin N) → ℝ) : Bd (Ω := Ω) (fun T _ => c T) :=
  fun T => ⟨measurable_const, |c T|, fun _ => le_rfl⟩

theorem Bd.field {h : Ω → ℝ} (h1 : Measurable h) {C : ℝ} (h2 : ∀ ω, |h ω| ≤ C) :
    Bd (N := N) (fun _ ω => h ω) := fun _ => ⟨h1, C, h2⟩

theorem Bd.add {g h : Finset (Fin N) → Ω → ℝ} (hg : Bd g) (hh : Bd h) :
    Bd (fun T ω => g T ω + h T ω) := by
  intro T
  obtain ⟨a1, A, a2⟩ := hg T
  obtain ⟨b1, B, b2⟩ := hh T
  exact ⟨a1.add b1, A + B, fun ω => (abs_add_le _ _).trans (add_le_add (a2 ω) (b2 ω))⟩

theorem Bd.mul {g h : Finset (Fin N) → Ω → ℝ} (hg : Bd g) (hh : Bd h) :
    Bd (fun T ω => g T ω * h T ω) := by
  intro T
  obtain ⟨a1, A, a2⟩ := hg T
  obtain ⟨b1, B, b2⟩ := hh T
  refine ⟨a1.mul b1, A * B, fun ω => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (a2 ω) (b2 ω) (abs_nonneg _) ((abs_nonneg _).trans (a2 ω))

theorem Bd.smul {g : Finset (Fin N) → Ω → ℝ} (c : ℝ) (hg : Bd g) : Bd (fun T ω => c * g T ω) :=
  (Bd.pat fun _ => c).mul hg

theorem Bd.sub {g h : Finset (Fin N) → Ω → ℝ} (hg : Bd g) (hh : Bd h) :
    Bd (fun T ω => g T ω - h T ω) := by
  have := hg.add (hh.smul (-1))
  simpa [sub_eq_add_neg] using this

theorem Bd.pow {g : Finset (Fin N) → Ω → ℝ} (hg : Bd g) (n : ℕ) : Bd (fun T ω => g T ω ^ n) := by
  induction n with
  | zero => simpa using Bd.pat (Ω := Ω) (fun _ : Finset (Fin N) => (1 : ℝ))
  | succ n ih => simpa [pow_succ] using ih.mul hg

theorem Bd.abs {g : Finset (Fin N) → Ω → ℝ} (hg : Bd g) : Bd (fun T ω => |g T ω|) := by
  intro T
  obtain ⟨a1, A, a2⟩ := hg T
  exact ⟨continuous_abs.measurable.comp a1, A, fun ω => by rw [abs_abs]; exact a2 ω⟩

theorem E_add {g h : Finset (Fin N) → Ω → ℝ} (hg : Bd g) (hh : Bd h) :
    E α μ (fun T ω => g T ω + h T ω) = E α μ g + E α μ h := by
  unfold E
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun T _ => by rw [integral_add (hg.int T) (hh.int T)]; ring

theorem E_smul (c : ℝ) (g : Finset (Fin N) → Ω → ℝ) :
    E α μ (fun T ω => c * g T ω) = c * E α μ g := by
  unfold E
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ => by rw [integral_const_mul]; ring

theorem E_sub {g h : Finset (Fin N) → Ω → ℝ} (hg : Bd g) (hh : Bd h) :
    E α μ (fun T ω => g T ω - h T ω) = E α μ g - E α μ h := by
  unfold E
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun T _ => by rw [integral_sub (hg.int T) (hh.int T)]; ring

theorem E_c (c : ℝ) : E α μ (fun (_ : Finset (Fin N)) (_ : Ω) => c) = c := by
  rw [E_const (fun _ => c), Ep_const]

theorem E_mono (h0 : 0 < α) (h1 : α < 1) {g h : Finset (Fin N) → Ω → ℝ} (hg : Bd g) (hh : Bd h)
    (H : ∀ T ω, g T ω ≤ h T ω) : E α μ g ≤ E α μ h := by
  unfold E
  exact Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left
    (integral_mono (hg.int T) (hh.int T) (H T)) (prob_pos h0 h1 T).le

theorem E_nonneg (h0 : 0 < α) (h1 : α < 1) {g : Finset (Fin N) → Ω → ℝ}
    (H : ∀ T ω, 0 ≤ g T ω) : 0 ≤ E α μ g :=
  Finset.sum_nonneg fun T _ => mul_nonneg (prob_pos h0 h1 T).le (integral_nonneg (H T))

theorem E_abs (h0 : 0 < α) (h1 : α < 1) {g h : Finset (Fin N) → Ω → ℝ} (hg : Bd g) (hh : Bd h)
    (H : ∀ T ω, |g T ω| ≤ h T ω) : |E α μ g| ≤ E α μ h := by
  rw [abs_le]
  constructor
  · have := E_mono (μ := μ) h0 h1 (hh.smul (-1)) hg fun T ω => by linarith [(abs_le.1 (H T ω)).1]
    rw [E_smul] at this; linarith
  · exact E_mono h0 h1 hg hh fun T ω => (abs_le.1 (H T ω)).2

theorem Var_eq {g : Finset (Fin N) → Ω → ℝ} (hg : Bd g) :
    Var α μ g = E α μ (fun T ω => g T ω ^ 2) - E α μ g ^ 2 := by
  unfold Var
  set m := E α μ g with hm
  have : (fun (T : Finset (Fin N)) ω => (g T ω - m) ^ 2) = fun T ω =>
      (g T ω ^ 2 - 2 * m * g T ω) + m ^ 2 := by funext T ω; ring
  rw [this, E_add ((hg.pow 2).sub (hg.smul _)) (Bd.pat fun _ => m ^ 2),
    E_sub (hg.pow 2) (hg.smul _), E_smul, E_c, ← hm]
  ring

theorem Var_le {g : Finset (Fin N) → Ω → ℝ} (hg : Bd g) (c : ℝ) :
    Var α μ g ≤ E α μ (fun T ω => (g T ω - c) ^ 2) := by
  have : (fun (T : Finset (Fin N)) ω => (g T ω - c) ^ 2) = fun T ω =>
      (g T ω ^ 2 - 2 * c * g T ω) + c ^ 2 := by funext T ω; ring
  rw [Var_eq hg, this, E_add ((hg.pow 2).sub (hg.smul _)) (Bd.pat fun _ => c ^ 2),
    E_sub (hg.pow 2) (hg.smul _), E_smul, E_c]
  nlinarith [sq_nonneg (E α μ g - c)]

theorem Var_nonneg (h0 : 0 < α) (h1 : α < 1) (g : Finset (Fin N) → Ω → ℝ) : 0 ≤ Var α μ g :=
  E_nonneg h0 h1 fun _ _ => sq_nonneg _

/-- Cauchy-Schwarz. -/
theorem E_cs (h0 : 0 < α) (h1 : α < 1) {g h : Finset (Fin N) → Ω → ℝ} (hg : Bd g) (hh : Bd h) :
    |E α μ (fun T ω => g T ω * h T ω)| ≤
      √(E α μ fun T ω => g T ω ^ 2) * √(E α μ fun T ω => h T ω ^ 2) := by
  have key : ∀ t : ℝ, 0 ≤ (E α μ fun T ω => h T ω ^ 2) * (t * t) +
      (-(2 * E α μ (fun T ω => g T ω * h T ω))) * t + E α μ fun T ω => g T ω ^ 2 := by
    intro t
    have e : (fun (T : Finset (Fin N)) ω => (g T ω - t * h T ω) ^ 2) = fun T ω =>
        (g T ω ^ 2 - 2 * t * (g T ω * h T ω)) + t * t * h T ω ^ 2 := by funext T ω; ring
    have := E_nonneg (μ := μ) h0 h1 (g := fun (T : Finset (Fin N)) ω => (g T ω - t * h T ω) ^ 2)
      fun _ _ => sq_nonneg _
    rw [e, E_add ((hg.pow 2).sub ((hg.mul hh).smul _)) ((hh.pow 2).smul _),
      E_sub (hg.pow 2) ((hg.mul hh).smul _), E_smul, E_smul] at this
    linarith
  have d := discrim_le_zero key
  unfold discrim at d
  rw [← Real.sqrt_mul (E_nonneg h0 h1 fun _ _ => sq_nonneg _)]
  apply Real.abs_le_sqrt
  nlinarith

theorem Lam_nonneg {Λ : ℝ} {c : Ω → ℝ} (h : Bounded Λ r c) (μ : Measure Ω)
    [IsProbabilityMeasure μ] : 0 ≤ Λ := by
  obtain ⟨ω⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  exact (abs_nonneg _).trans (h.bound' ω)

theorem bd_R {Λ : ℝ} {c : Ω → ℝ} (h : Bounded Λ r c) : Bd (R β r) := by
  intro T
  refine ⟨Finset.measurable_sum T fun i _ => (h.meas i).const_mul (β i), ∑ i ∈ T, |β i| * Λ,
    fun ω => ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h.bound i ω) (abs_nonneg _)

theorem abs_R (hβ : Weights β) {Λ : ℝ} {c : Ω → ℝ} (h : Bounded Λ r c) (T : Finset (Fin N))
    (ω : Ω) : |R β r T ω| ≤ Λ * S β T := by
  unfold R S
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_pos (hβ.pos i), mul_comm]
  exact mul_le_mul_of_nonneg_right (h.bound i ω) (hβ.pos i).le

theorem S_nonneg (hβ : Weights β) (T : Finset (Fin N)) : 0 ≤ S β T :=
  Finset.sum_nonneg fun i _ => (hβ.pos i).le

theorem int_b {Λ : ℝ} {c : Ω → ℝ} (h : Bounded Λ r c) (i : Fin N) : Integrable (r i) μ :=
  Integrable.of_bound (h.meas i).aestronglyMeasurable Λ (ae_of_all _ (h.bound i))

theorem abs_int {Λ : ℝ} {c : Ω → ℝ} (h : Bounded Λ r c) (i : Fin N) : |∫ ω, r i ω ∂μ| ≤ Λ := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := r i) (C := Λ) (ae_of_all _ (h.bound i))
  simpa using this

theorem abs_mr (hβ : Weights β) {Λ : ℝ} {c : Ω → ℝ} (h : Bounded Λ r c) : |mr β μ r| ≤ Λ := by
  unfold mr
  calc |∑ i, β i * ∫ ω, r i ω ∂μ| ≤ ∑ i, β i * Λ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul, abs_of_pos (hβ.pos i)]
        exact mul_le_mul_of_nonneg_left (abs_int h i) (hβ.pos i).le
    _ = Λ := by rw [← Finset.sum_mul, hβ.sum, one_mul]

theorem abs_est (hβ : Weights β) {Λ : ℝ} {c : Ω → ℝ} (h : Bounded Λ r c) (T : Finset (Fin N))
    (ω : Ω) : |est β r c T ω| ≤ Λ := by
  unfold est
  split_ifs with hT
  · exact h.bound' ω
  · rw [abs_div, abs_of_pos (S_pos hβ hT), div_le_iff₀ (S_pos hβ hT)]
    exact abs_R hβ h T ω

theorem bd_est (hβ : Weights β) {Λ : ℝ} {c : Ω → ℝ} (h : Bounded Λ r c) : Bd (est β r c) := by
  intro T
  refine ⟨?_, Λ, abs_est hβ h T⟩
  unfold est
  split_ifs with hT
  · exact h.meas'
  · exact ((bd_R h T).1).div_const _

theorem bd_P {Λ : ℝ} {c : Ω → ℝ} (h : Bounded Λ r c) (a b : ℕ) : Bd (P α β μ r a b) := by
  have key : ∀ (k : ℕ) (g : ℕ → Finset (Fin N) → Ω → ℝ), (∀ n, Bd (g n)) →
      Bd (fun T ω => ∑ n ∈ Finset.range k, g n T ω) := by
    intro k g hg
    induction k with
    | zero => simpa using Bd.pat (Ω := Ω) (fun _ : Finset (Fin N) => (0 : ℝ))
    | succ k ih => simpa [Finset.sum_range_succ] using ih.add (hg k)
  refine (key _ _ fun n => ?_).add (key _ _ fun n => ?_)
  · have := (((bd_R (β := β) h).sub (Bd.pat fun _ => mR α β μ r)).mul
      (Bd.pat fun T => (S β T - mS α β μ) ^ n)).smul ((-1) ^ n / mS α β μ ^ (n + 1))
    convert this using 3
    ring
  · exact Bd.pat fun T => (-1) ^ n * (mR α β μ r * (S β T - mS α β μ) ^ n) / mS α β μ ^ (n + 1)

theorem E_y2 (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) :
    E α μ (fun T _ => y α β T ^ 2) = rho α β μ ^ 2 := by
  have : (fun (T : Finset (Fin N)) (_ : Ω) => y α β T ^ 2) = fun T _ =>
      1 / α ^ 2 * (S β T - α) ^ 2 := by
    funext T _; unfold y; ring
  have h2 : E α μ (fun T _ => S β T) = α := mS_eq hβ
  have h3 : Var α μ (fun T _ => S β T) = E α μ (fun T _ => (S β T - α) ^ 2) := by
    unfold Var; rw [h2]
  rw [this, E_smul, ← h3]
  unfold rho
  rw [mS_eq hβ, div_pow, Real.sq_sqrt (Var_nonneg h0 h1 _)]; ring

end bdd

/-! ### Question 2 -/

section q2

variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ}
  {β : Fin N → ℝ} {r : Fin N → Ω → ℝ}

/-- The variance of `f` against that of `p`. -/
theorem Var_diff {f p : Finset (Fin N) → Ω → ℝ} (hf : Bd f) (hp : Bd p) :
    Var α μ f - Var α μ p = 2 * E α μ (fun T ω => (f T ω - p T ω) * (f T ω - E α μ f)) -
      Var α μ (fun T ω => f T ω - p T ω) := by
  set m := E α μ f with hm
  have e1 : (fun (T : Finset (Fin N)) ω => (f T ω - p T ω) * (f T ω - m)) = fun T ω =>
      (f T ω ^ 2 - f T ω * p T ω) - m * (f T ω - p T ω) := by funext T ω; ring
  have e2 : (fun (T : Finset (Fin N)) ω => (f T ω - p T ω) ^ 2) = fun T ω =>
      (f T ω ^ 2 - 2 * (f T ω * p T ω)) + p T ω ^ 2 := by funext T ω; ring
  rw [Var_eq hf, Var_eq hp, Var_eq (hf.sub hp), e1, e2,
    E_sub ((hf.pow 2).sub (hf.mul hp)) ((hf.sub hp).smul m), E_sub (hf.pow 2) (hf.mul hp), E_smul,
    E_sub hf hp, E_add ((hf.pow 2).sub ((hf.mul hp).smul 2)) (hp.pow 2),
    E_sub (hf.pow 2) ((hf.mul hp).smul 2), E_smul, ← hm]
  ring

theorem two_part {Λ : ℝ} (h0 : 0 < α) (h1 : α < 1) {f p : Finset (Fin N) → Ω → ℝ}
    (hf : Bd f) (hp : Bd p) (hΛ : 0 ≤ Λ) (hfb : ∀ T ω, |f T ω| ≤ Λ) (G : Finset (Fin N) → ℝ)
    (hG : ∀ T, G T = 0 ∨ G T = 1) :
    |Var α μ f - Var α μ p| ≤
      2 * √(Var α μ f) * √(E α μ fun T ω => (f T ω - p T ω) ^ 2 * G T) +
        √(E α μ fun T ω => (f T ω - p T ω) ^ 2 * G T) ^ 2 +
        (4 * Λ * √(E α μ fun T ω => (f T ω - p T ω) ^ 2) +
          √(E α μ fun T ω => (f T ω - p T ω) ^ 4)) * √(E α μ fun T _ => 1 - G T) := by
  have hD := hf.sub hp
  have hGb : Bd (Ω := Ω) (fun T _ => G T) := Bd.pat G
  have hG' : Bd (Ω := Ω) (fun T _ => 1 - G T) := Bd.pat fun T => 1 - G T
  have G2 : ∀ T, G T ^ 2 = G T := fun T => by rcases hG T with h | h <;> rw [h] <;> norm_num
  have G3 : ∀ T, (1 - G T) ^ 2 = 1 - G T := fun T => by
    rcases hG T with h | h <;> rw [h] <;> norm_num
  have G0 : ∀ T, 0 ≤ G T := fun T => by rcases hG T with h | h <;> rw [h] <;> norm_num
  have G1 : ∀ T, 0 ≤ 1 - G T := fun T => by rcases hG T with h | h <;> rw [h] <;> norm_num
  set m := E α μ f with hm
  have hmb : |m| ≤ Λ := by
    have := E_abs (μ := μ) h0 h1 hf (Bd.pat fun _ => Λ) hfb
    rwa [E_c] at this
  have hg : Bd (fun T ω => f T ω - m) := hf.sub (Bd.pat fun _ => m)
  -- the good part of the covariance
  have c1 : |E α μ (fun T ω => ((f T ω - p T ω) * G T) * (f T ω - m))| ≤
      √(E α μ fun T ω => (f T ω - p T ω) ^ 2 * G T) * √(Var α μ f) := by
    have := E_cs (μ := μ) h0 h1 (hD.mul hGb) hg
    simp only [mul_pow, G2] at this
    exact this
  -- the rare part of the covariance
  have c2 : |E α μ (fun T ω => ((f T ω - p T ω) * (f T ω - m)) * (1 - G T))| ≤
      2 * Λ * (√(E α μ fun T ω => (f T ω - p T ω) ^ 2) * √(E α μ fun T _ => 1 - G T)) := by
    have a1 := E_abs (μ := μ) h0 h1 ((hD.mul hg).mul hG')
      ((hD.abs.mul hG').smul (2 * Λ)) fun T ω => by
        rw [abs_mul, abs_mul, abs_of_nonneg (G1 T)]
        have h3 : |f T ω - m| ≤ 2 * Λ := by
          have := abs_sub (f T ω) m; linarith [hfb T ω]
        have h4 : 0 ≤ |f T ω - p T ω| * (1 - G T) := mul_nonneg (abs_nonneg _) (G1 T)
        nlinarith
    rw [E_smul] at a1
    have a2 := E_cs (μ := μ) h0 h1 hD.abs hG'
    simp only [sq_abs, G3] at a2
    refine a1.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans a2) (by positivity))
  have c3 : E α μ (fun T ω => (f T ω - p T ω) * (f T ω - m)) =
      E α μ (fun T ω => ((f T ω - p T ω) * G T) * (f T ω - m)) +
        E α μ (fun T ω => ((f T ω - p T ω) * (f T ω - m)) * (1 - G T)) := by
    rw [← E_add ((hD.mul hGb).mul hg) ((hD.mul hg).mul hG')]
    congr 1; funext T ω; ring
  -- the second moment
  have d1 : E α μ (fun T ω => (f T ω - p T ω) ^ 2) =
      E α μ (fun T ω => (f T ω - p T ω) ^ 2 * G T) +
        E α μ (fun T ω => (f T ω - p T ω) ^ 2 * (1 - G T)) := by
    rw [← E_add ((hD.pow 2).mul hGb) ((hD.pow 2).mul hG')]
    congr 1; funext T ω; ring
  have d2 : E α μ (fun T ω => (f T ω - p T ω) ^ 2 * (1 - G T)) ≤
      √(E α μ fun T ω => (f T ω - p T ω) ^ 4) * √(E α μ fun T _ => 1 - G T) := by
    have := E_cs (μ := μ) h0 h1 (hD.pow 2) hG'
    simp only [G3, ← pow_mul] at this
    exact (le_abs_self _).trans this
  have d3 : √(E α μ fun T ω => (f T ω - p T ω) ^ 2 * G T) ^ 2 =
      E α μ (fun T ω => (f T ω - p T ω) ^ 2 * G T) :=
    Real.sq_sqrt (E_nonneg h0 h1 fun T ω => mul_nonneg (sq_nonneg _) (G0 T))
  have v1 : Var α μ (fun T ω => f T ω - p T ω) ≤ E α μ (fun T ω => (f T ω - p T ω) ^ 2) := by
    have := Var_le (α := α) (μ := μ) hD 0
    simpa using this
  have v0 : 0 ≤ Var α μ (fun T ω => f T ω - p T ω) := Var_nonneg h0 h1 _
  rw [Var_diff hf hp, ← hm, c3, d3]
  rw [abs_le] at c1 c2 ⊢
  constructor <;> nlinarith [c1.1, c1.2, c2.1, c2.2]

/-- The omitted part on a pattern with a report. -/
theorem omitted (h0 : 0 < α) (hβ : Weights β) (hr : ∀ i, Integrable (r i) μ) (c : Ω → ℝ) (a b : ℕ)
    {T : Finset (Fin N)} (hT : T ≠ ∅) (ω : Ω) :
    est β r c T ω - P α β μ r a b T ω = (y α β T ^ (a + 1) * (R β r T ω - α * mr β μ r) +
      y α β T ^ (b + 1) * (α * mr β μ r)) / S β T := by
  rw [P_ne h0 hβ hr a b hT]
  unfold est
  rw [if_neg hT]; ring

theorem ans2 : Question2 := by
  intro N Ω _ μ _ α Λ τ β r c n h0 h1 t0 t1 hβ hB
  have hr : ∀ i, Integrable (r i) μ := int_b hB
  have hΛ := Lam_nonneg hB μ
  have hf := bd_est hβ hB
  have hp : Bd (P α β μ r 0 n) := bd_P hB 0 n
  intro f p good rare δ
  let G : Finset (Fin N) → ℝ := fun T => if |S β T - mS α β μ| ≤ τ * mS α β μ then 1 else 0
  have hG : ∀ T, G T = 0 ∨ G T = 1 := by
    intro T; simp only [G]; split_ifs <;> simp
  have good0 : ∀ T ω, 0 ≤ good T ω := by
    intro T ω
    show (0 : ℝ) ≤ if |S β T - mS α β μ| ≤ τ * mS α β μ then 1 else 0
    split_ifs <;> norm_num
  refine ⟨two_part (μ := μ) h0 h1 hf hp hΛ (abs_est hβ hB) G hG, ?_, ?_⟩
  · have d3 : δ ^ 2 = E α μ (fun T ω => (f T ω - p T ω) ^ 2 * good T ω) := by
      refine Real.sq_sqrt (E_nonneg h0 h1 fun T ω => mul_nonneg (sq_nonneg _) ?_)
      exact good0 T ω
    have hU : Bd (fun T ω => (R β r T ω - mR α β μ r) ^ 2 * (S β T - mS α β μ) ^ 2) :=
      (((bd_R hB).sub (Bd.pat fun _ => mR α β μ r)).pow 2).mul
        (Bd.pat fun T => (S β T - mS α β μ) ^ 2)
    have hW : Bd (Ω := Ω) (fun T _ => ((S β T - mS α β μ) / mS α β μ) ^ (2 * (n + 1))) :=
      Bd.pat fun T => ((S β T - mS α β μ) / mS α β μ) ^ (2 * (n + 1))
    have e : 2 / (mS α β μ ^ 2 * (1 - τ) ^ 2) *
        ((E α μ fun T ω => (R β r T ω - mR α β μ r) ^ 2 * (S β T - mS α β μ) ^ 2) / mS α β μ ^ 2 +
          mR α β μ r ^ 2 * E α μ fun T _ => ((S β T - mS α β μ) / mS α β μ) ^ (2 * (n + 1))) =
        E α μ (fun T ω => 2 / (mS α β μ ^ 2 * (1 - τ) ^ 2) * (1 / mS α β μ ^ 2 *
          ((R β r T ω - mR α β μ r) ^ 2 * (S β T - mS α β μ) ^ 2) +
          mR α β μ r ^ 2 * ((S β T - mS α β μ) / mS α β μ) ^ (2 * (n + 1)))) := by
      rw [E_smul, E_add (hU.smul _) (hW.smul _), E_smul, E_smul]; ring
    rw [d3, e]
    refine E_mono h0 h1 (((hf.sub hp).pow 2).mul (Bd.pat G)) (((hU.smul _).add (hW.smul _)).smul _)
      fun T ω => ?_
    have hτ : 0 < 1 - τ := by linarith
    show (f T ω - p T ω) ^ 2 * (if |S β T - mS α β μ| ≤ τ * mS α β μ then (1 : ℝ) else 0) ≤ _
    simp only [mS_eq (μ := μ) hβ, mR_eq (α := α) (β := β) hr]
    split_ifs with hT
    · have hS : (1 - τ) * α ≤ S β T := by have := (abs_le.1 hT).1; linarith
      have hS0 : 0 < S β T := lt_of_lt_of_le (by positivity) hS
      have hne : T ≠ ∅ := by rintro rfl; rw [S_empty] at hS0; exact lt_irrefl _ hS0
      simp only [f, p]
      rw [omitted h0 hβ hr c 0 n hne]
      set U := R β r T ω - α * mr β μ r
      set M := α * mr β μ r
      have hx : (S β T - α) / α = - y α β T := by unfold y; ring
      have hx2 : (S β T - α) ^ 2 = α ^ 2 * y α β T ^ 2 := by unfold y; field_simp
      rw [hx, hx2, mul_one, zero_add, pow_one, div_pow, neg_pow, pow_mul (-1 : ℝ), neg_one_sq, one_pow,
        one_mul, pow_mul, div_le_iff₀ (by positivity)]
      set t := y α β T
      have k1 : (t * U + t ^ (n + 1) * M) ^ 2 ≤ 2 * (t ^ 2 * U ^ 2 + (t ^ 2) ^ (n + 1) * M ^ 2) := by
        have : (t ^ 2) ^ (n + 1) = (t ^ (n + 1)) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
        rw [this]
        nlinarith [sq_nonneg (t * U - t ^ (n + 1) * M)]
      have k2 : ((1 - τ) * α) ^ 2 ≤ S β T ^ 2 := pow_le_pow_left₀ (by positivity) hS 2
      have k3 : 0 ≤ t ^ 2 * U ^ 2 + (t ^ 2) ^ (n + 1) * M ^ 2 := by positivity
      calc (t * U + t ^ (n + 1) * M) ^ 2 ≤ 2 * (t ^ 2 * U ^ 2 + (t ^ 2) ^ (n + 1) * M ^ 2) := k1
        _ = 2 / (α ^ 2 * (1 - τ) ^ 2) * (t ^ 2 * U ^ 2 + (t ^ 2) ^ (n + 1) * M ^ 2) *
            ((1 - τ) * α) ^ 2 := by field_simp
        _ ≤ 2 / (α ^ 2 * (1 - τ) ^ 2) * (t ^ 2 * U ^ 2 + (t ^ 2) ^ (n + 1) * M ^ 2) * S β T ^ 2 :=
            mul_le_mul_of_nonneg_left k2 (by positivity)
        _ = 2 / (α ^ 2 * (1 - τ) ^ 2) * (1 / α ^ 2 * (U ^ 2 * (α ^ 2 * t ^ 2)) +
            M ^ 2 * (t ^ 2) ^ (n + 1)) * S β T ^ 2 := by field_simp
    · have : 0 ≤ ((S β T - α) / α) ^ (2 * (n + 1)) := by rw [pow_mul]; positivity
      rw [mul_zero]; positivity
  · have hτ : 0 < τ ^ 2 := by positivity
    have e : rho α β μ ^ 2 / τ ^ 2 = E α μ (fun T _ => 1 / τ ^ 2 * y α β T ^ 2) := by
      rw [E_smul, E_y2 h0 h1 hβ]; ring
    rw [e]
    refine E_mono h0 h1 (Bd.pat fun T => 1 - G T) (Bd.pat fun T => 1 / τ ^ 2 * y α β T ^ 2)
      fun T ω => ?_
    show 1 - (if |S β T - mS α β μ| ≤ τ * mS α β μ then (1 : ℝ) else 0) ≤ _
    rw [mS_eq (μ := μ) hβ]
    split_ifs with hT
    · rw [sub_self]; positivity
    · push Not at hT
      have h3 : τ < |y α β T| := by
        unfold y; rw [abs_neg, abs_div, abs_of_pos h0, lt_div_iff₀ h0]; exact hT
      rw [sub_zero, one_div, inv_mul_eq_div, one_le_div hτ, ← sq_abs (y α β T)]
      exact pow_le_pow_left₀ t0.le h3.le 2

end q2

/-! ### Moments -/

section mom

variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ}
  {β : Fin N → ℝ} {r : Fin N → Ω → ℝ}

theorem E_swap {g : Finset (Fin N) → Ω → ℝ} (hg : Bd g) :
    E α μ g = ∫ ω, Ep α Finset.univ (fun T => g T ω) ∂μ := by
  simp only [Ep_univ]
  rw [integral_finsetSum _ fun T _ => (hg.int T).const_mul _]
  unfold E
  exact Finset.sum_congr rfl fun T _ => (integral_const_mul _ _).symm

theorem Ep_mono (h0 : 0 < α) (h1 : α < 1) {g h : Finset (Fin N) → ℝ} (H : ∀ T, g T ≤ h T) :
    Ep α Finset.univ g ≤ Ep α Finset.univ h := by
  rw [Ep_univ, Ep_univ]
  exact Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (H T) (prob_pos h0 h1 T).le

/-- The fluctuation of the complete average. -/
noncomputable def xi (β : Fin N → ℝ) (μ : Measure Ω) (r : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, β i * (r i ω - ∫ x, r i x ∂μ)

/-- The centred weights times the field. -/
noncomputable def bc (β : Fin N → ℝ) (μ : Measure Ω) (r : Fin N → Ω → ℝ) (ω : Ω) (i : Fin N) : ℝ :=
  β i * (r i ω - mr β μ r)

theorem sum_bc (hβ : Weights β) (ω : Ω) : ∑ i, bc β μ r ω i = xi β μ r ω := by
  unfold bc xi
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hβ.sum, one_mul]
  rfl

theorem R_rep (hβ : Weights β) (T : Finset (Fin N)) (ω : Ω) :
    R β r T ω - mr β μ r * S β T = Z α Finset.univ (bc β μ r ω) T + α * xi β μ r ω := by
  unfold Z
  rw [sum_bc hβ]
  unfold bc R S
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

theorem y_rep (h0 : 0 < α) (hβ : Weights β) (T : Finset (Fin N)) :
    y α β T = -(1 / α) * Z α Finset.univ β T := by
  rw [Z_S hβ]; unfold y; ring

variable {Λ : ℝ} {c : Ω → ℝ}

theorem meas_xi (h : Bounded Λ r c) : Measurable (xi β μ r) :=
  Finset.measurable_sum _ fun i _ => ((h.meas i).sub_const _).const_mul _

theorem abs_dev (h : Bounded Λ r c) (i : Fin N) (ω : Ω) : |r i ω - ∫ x, r i x ∂μ| ≤ 2 * Λ := by
  have h1 := abs_sub (r i ω) (∫ x, r i x ∂μ)
  linarith [h.bound i ω, abs_int (μ := μ) h i]

theorem abs_dev' (hβ : Weights β) (h : Bounded Λ r c) (i : Fin N) (ω : Ω) :
    |r i ω - mr β μ r| ≤ 2 * Λ := by
  have h1 := abs_sub (r i ω) (mr β μ r)
  linarith [h.bound i ω, abs_mr (μ := μ) hβ h]

theorem abs_xi (hβ : Weights β) (h : Bounded Λ r c) (ω : Ω) : |xi β μ r ω| ≤ 2 * Λ := by
  unfold xi
  calc |∑ i, β i * (r i ω - ∫ x, r i x ∂μ)| ≤ ∑ i, β i * (2 * Λ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul, abs_of_pos (hβ.pos i)]
        exact mul_le_mul_of_nonneg_left (abs_dev h i ω) (hβ.pos i).le
    _ = 2 * Λ := by rw [← Finset.sum_mul, hβ.sum, one_mul]

theorem bd_xi (hβ : Weights β) (h : Bounded Λ r c) :
    Bd (N := N) (fun _ ω => xi β μ r ω) := Bd.field (meas_xi h) (abs_xi hβ h)

theorem int_bdd {g : Ω → ℝ} (h1 : Measurable g) {C : ℝ} (h2 : ∀ ω, |g ω| ≤ C) : Integrable g μ :=
  Integrable.of_bound h1.aestronglyMeasurable C (ae_of_all _ h2)

theorem meas_dev (h : Bounded Λ r c) (i : Fin N) : Measurable (fun ω => r i ω - ∫ x, r i x ∂μ) :=
  (h.meas i).sub_const _

theorem int_dev2 (h : Bounded Λ r c) (i j : Fin N) :
    Integrable (fun ω => (r i ω - ∫ x, r i x ∂μ) * (r j ω - ∫ x, r j x ∂μ)) μ := by
  refine int_bdd ((meas_dev h i).mul (meas_dev h j)) (C := (2 * Λ) * (2 * Λ)) fun ω => ?_
  rw [abs_mul]
  exact mul_le_mul (abs_dev h i ω) (abs_dev h j ω) (abs_nonneg _)
    ((abs_nonneg _).trans (abs_dev (μ := μ) h i ω))

theorem abs_cov (h : Bounded Λ r c) (i j : Fin N) : |cov μ r i j| ≤ 4 * Λ ^ 2 := by
  unfold cov
  have := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun ω => (r i ω - ∫ x, r i x ∂μ) * (r j ω - ∫ x, r j x ∂μ)) (C := 4 * Λ ^ 2)
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      have := mul_le_mul (abs_dev (μ := μ) h i ω) (abs_dev (μ := μ) h j ω) (abs_nonneg _)
        ((abs_nonneg _).trans (abs_dev (μ := μ) h i ω))
      linarith)
  simpa using this

/-- `∫ ξ (r i - E r i) = ∑ j, β j σ i j`. -/
theorem int_xi_dev (h : Bounded Λ r c) (i : Fin N) :
    ∫ ω, xi β μ r ω * (r i ω - ∫ x, r i x ∂μ) ∂μ = ∑ j, β j * cov μ r i j := by
  have : (fun ω => xi β μ r ω * (r i ω - ∫ x, r i x ∂μ)) = fun ω =>
      ∑ j, β j * ((r i ω - ∫ x, r i x ∂μ) * (r j ω - ∫ x, r j x ∂μ)) := by
    funext ω; unfold xi; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, integral_finsetSum _ fun j _ => (int_dev2 h i j).const_mul _]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

theorem int_dev (h : Bounded Λ r c) (i : Fin N) : ∫ ω, (r i ω - ∫ x, r i x ∂μ) ∂μ = 0 := by
  rw [integral_sub (int_b h i) (integrable_const _)]; simp

theorem int_xi (h : Bounded Λ r c) : ∫ ω, xi β μ r ω ∂μ = 0 := by
  unfold xi
  have j1 : ∀ i, Integrable (fun ω => β i * (r i ω - ∫ x, r i x ∂μ)) μ := fun i =>
    ((int_b h i).sub (integrable_const _)).const_mul _
  rw [integral_finsetSum _ fun i _ => j1 i]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, int_dev h, mul_zero]

theorem int_xi_sq (h : Bounded Λ r c) :
    ∫ ω, xi β μ r ω ^ 2 ∂μ = ∑ i, ∑ j, β i * β j * cov μ r i j := by
  have : (fun ω => xi β μ r ω ^ 2) = fun ω =>
      ∑ i, β i * (xi β μ r ω * (r i ω - ∫ x, r i x ∂μ)) := by
    funext ω
    have e : ∑ i, β i * (xi β μ r ω * (r i ω - ∫ x, r i x ∂μ)) =
        xi β μ r ω * ∑ i, β i * (r i ω - ∫ x, r i x ∂μ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, sq]; rfl
  have hi : ∀ i, Integrable (fun ω => xi β μ r ω * (r i ω - ∫ x, r i x ∂μ)) μ := by
    intro i
    have e : (fun ω => xi β μ r ω * (r i ω - ∫ x, r i x ∂μ)) = fun ω =>
        ∑ j, β j * ((r i ω - ∫ x, r i x ∂μ) * (r j ω - ∫ x, r j x ∂μ)) := by
      funext ω; unfold xi; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    exact integrable_finsetSum _ fun j _ => (int_dev2 h i j).const_mul _
  rw [this, integral_finsetSum _ fun i _ => (hi i).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, int_xi_dev h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem int_bc_sq (h : Bounded Λ r c) (i : Fin N) :
    ∫ ω, (r i ω - mr β μ r) ^ 2 ∂μ = cov μ r i i + ((∫ ω, r i ω ∂μ) - mr β μ r) ^ 2 := by
  set d := (∫ ω, r i ω ∂μ) - mr β μ r with hd
  have : (fun ω => (r i ω - mr β μ r) ^ 2) = fun ω =>
      ((r i ω - ∫ x, r i x ∂μ) * (r i ω - ∫ x, r i x ∂μ) +
        2 * d * (r i ω - ∫ x, r i x ∂μ)) + d ^ 2 := by funext ω; rw [hd]; ring
  have j1 := int_dev2 (μ := μ) h i i
  have j2 : Integrable (fun ω => 2 * d * (r i ω - ∫ x, r i x ∂μ)) μ :=
    ((int_b h i).sub (integrable_const _)).const_mul _
  rw [this, integral_add (j1.add j2 : Integrable (fun ω => _ + _) μ) (integrable_const _),
    integral_add j1 j2, integral_const_mul, int_dev h]
  unfold cov
  simp

theorem int_xi_bc (hβ : Weights β) (h : Bounded Λ r c) (i : Fin N) :
    ∫ ω, xi β μ r ω * (r i ω - mr β μ r) ∂μ = ∑ j, β j * cov μ r i j := by
  set d := (∫ ω, r i ω ∂μ) - mr β μ r with hd
  have : (fun ω => xi β μ r ω * (r i ω - mr β μ r)) = fun ω =>
      xi β μ r ω * (r i ω - ∫ x, r i x ∂μ) + d * xi β μ r ω := by funext ω; rw [hd]; ring
  have j1 : Integrable (fun ω => xi β μ r ω * (r i ω - ∫ x, r i x ∂μ)) μ := by
    refine int_bdd ((meas_xi h).mul (meas_dev h i)) (C := (2 * Λ) * (2 * Λ)) fun ω => ?_
    rw [abs_mul]
    exact mul_le_mul (abs_xi hβ h ω) (abs_dev h i ω) (abs_nonneg _)
      ((abs_nonneg _).trans (abs_xi (μ := μ) hβ h ω))
  have j2 : Integrable (xi β μ r) μ := int_bdd (meas_xi h) (abs_xi hβ h)
  rw [this, integral_add j1 (j2.const_mul _), integral_const_mul, int_xi h, int_xi_dev h]
  ring

/-- The centred numerator `R - m_r S`. -/
noncomputable def R' (β : Fin N → ℝ) (μ : Measure Ω) (r : Fin N → Ω → ℝ) (T : Finset (Fin N))
    (ω : Ω) : ℝ := R β r T ω - mr β μ r * S β T

theorem bd_R' (h : Bounded Λ r c) : Bd (R' β μ r) :=
  (bd_R h).sub (Bd.pat fun T => mr β μ r * S β T)

theorem abs_R' (hβ : Weights β) (h : Bounded Λ r c) (T : Finset (Fin N)) (ω : Ω) :
    |R' β μ r T ω| ≤ 2 * Λ * S β T := by
  unfold R'
  have h1 := abs_sub (R β r T ω) (mr β μ r * S β T)
  have h2 := abs_R hβ h T ω
  rw [abs_mul, abs_of_nonneg (S_nonneg hβ T)] at h1
  have := mul_le_mul_of_nonneg_right (abs_mr (μ := μ) hβ h) (S_nonneg hβ T)
  linarith

theorem E_yR (h0 : 0 < α) (hβ : Weights β) (h : Bounded Λ r c) :
    2 / α ^ 2 * E α μ (fun T ω => y α β T * R' β μ r T ω ^ 2) = lead α β μ r := by
  have hb : Bd (fun T ω => y α β T * R' β μ r T ω ^ 2) :=
    (Bd.pat fun T => y α β T).mul ((bd_R' h).pow 2)
  have e1 : ∀ ω, Ep α Finset.univ (fun T => y α β T * R' β μ r T ω ^ 2) =
      ∑ i, (-((1 - α) * (1 - 2 * α)) * β i ^ 3 * (r i ω - mr β μ r) ^ 2 +
        -(2 * α * (1 - α)) * β i ^ 2 * (xi β μ r ω * (r i ω - mr β μ r))) := by
    intro ω
    have : (fun T => y α β T * R' β μ r T ω ^ 2) = fun T =>
        -(1 / α) * (Z α Finset.univ (bc β μ r ω) T ^ 2 * Z α Finset.univ β T) +
          (-(2 * xi β μ r ω) * (Z α Finset.univ (bc β μ r ω) T * Z α Finset.univ β T) +
            -(α * xi β μ r ω ^ 2) * Z α Finset.univ β T) := by
      funext T
      unfold R'
      rw [R_rep (α := α) hβ, y_rep h0 hβ]
      field_simp
      ring
    rw [this, Ep_add, Ep_add, Ep_smul, Ep_smul, Ep_smul, Ep_Z, Ep_Z2, Ep_Z3, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, mul_zero, add_zero]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> unfold bc <;> field_simp
  have j1 : ∀ i, Integrable (fun ω => (r i ω - mr β μ r) ^ 2) μ := fun i =>
    int_bdd (((h.meas i).sub_const _).pow_const 2) (C := (2 * Λ) ^ 2) fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_dev' hβ h i ω) 2
  have j2 : ∀ i, Integrable (fun ω => xi β μ r ω * (r i ω - mr β μ r)) μ := fun i =>
    int_bdd ((meas_xi h).mul ((h.meas i).sub_const _)) (C := (2 * Λ) * (2 * Λ)) fun ω => by
      rw [abs_mul]
      exact mul_le_mul (abs_xi hβ h ω) (abs_dev' hβ h i ω) (abs_nonneg _)
        ((abs_nonneg _).trans (abs_xi (μ := μ) hβ h ω))
  rw [E_swap hb]
  simp only [e1]
  have j3 : ∀ i, Integrable (fun ω => -((1 - α) * (1 - 2 * α)) * β i ^ 3 * (r i ω - mr β μ r) ^ 2 +
        -(2 * α * (1 - α)) * β i ^ 2 * (xi β μ r ω * (r i ω - mr β μ r))) μ := fun i =>
    ((j1 i).const_mul _).add ((j2 i).const_mul _)
  rw [integral_finsetSum _ fun i _ => j3 i]
  have e2 : ∀ i, ∫ ω, (-((1 - α) * (1 - 2 * α)) * β i ^ 3 * (r i ω - mr β μ r) ^ 2 +
        -(2 * α * (1 - α)) * β i ^ 2 * (xi β μ r ω * (r i ω - mr β μ r))) ∂μ =
      -((1 - α) * (1 - 2 * α)) * (β i ^ 3 * (cov μ r i i + ((∫ ω, r i ω ∂μ) - mr β μ r) ^ 2)) +
        -(2 * α * (1 - α)) * ∑ j, β i ^ 2 * β j * cov μ r i j := by
    intro i
    rw [integral_add ((j1 i).const_mul _) ((j2 i).const_mul _), integral_const_mul,
      integral_const_mul, int_bc_sq h, int_xi_bc hβ h, mul_assoc, mul_assoc, Finset.mul_sum]
    congr 3
    funext j; ring
  simp only [e2]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold lead
  ring

/-! Upper bounds, in terms of `W = ∑ β_i²`. -/

theorem sum_bc_sq (hβ : Weights β) (h : Bounded Λ r c) (ω : Ω) :
    ∑ i, bc β μ r ω i ^ 2 ≤ 4 * Λ ^ 2 * ∑ i, β i ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold bc
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_dev' (μ := μ) hβ h i ω) 2
  rw [sq_abs] at h1
  rw [mul_pow]
  nlinarith [sq_nonneg (β i)]

theorem W_nonneg : 0 ≤ ∑ i, β i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem Exi {K : ℝ} (hβ : Weights β) (h : Bounded Λ r c)
    (hK : ∑ i, ∑ j ∈ Finset.univ.erase i, β i * β j * |cov μ r i j| ≤ K * ∑ i, β i ^ 2) :
    ∫ ω, xi β μ r ω ^ 2 ∂μ ≤ (4 * Λ ^ 2 + K) * ∑ i, β i ^ 2 := by
  rw [int_xi_sq h, add_mul, Finset.mul_sum]
  refine le_trans ?_ (add_le_add_right hK _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  refine add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)
  · have := (le_abs_self _).trans (abs_cov (μ := μ) h i i)
    nlinarith [sq_nonneg (β i)]
  · exact mul_le_mul_of_nonneg_left (le_abs_self _) (mul_pos (hβ.pos i) (hβ.pos j)).le

theorem bd_Z (h : Bounded Λ r c) : Bd (fun T ω => Z α Finset.univ (bc β μ r ω) T) := by
  have h1 : ∀ s : Finset (Fin N), Measurable (fun ω => ∑ i ∈ s, bc β μ r ω i) := fun s =>
    Finset.measurable_sum _ fun i _ => ((h.meas i).sub_const _).const_mul _
  have h2 : ∀ (s : Finset (Fin N)) ω, |∑ i ∈ s, bc β μ r ω i| ≤
      ∑ i ∈ s, |β i| * (Λ + |mr β μ r|) := fun s ω => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    unfold bc
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
    linarith [h.bound i ω]
  have g1 : Bd (fun T ω => ∑ i ∈ T, bc β μ r ω i) := fun T => ⟨h1 T, _, h2 T⟩
  have g2 : Bd (N := N) (fun _ ω => ∑ i, bc β μ r ω i) := Bd.field (h1 _) (h2 _)
  exact g1.sub (g2.smul α)

theorem E_le_of {g : Finset (Fin N) → Ω → ℝ} (hg : Bd g) {C : ℝ}
    (H : ∀ ω, Ep α Finset.univ (fun T => g T ω) ≤ C) : E α μ g ≤ C := by
  rw [E_swap hg]
  have : Integrable (fun ω => Ep α Finset.univ (fun T => g T ω)) μ := by
    simp only [Ep_univ]
    exact integrable_finsetSum _ fun T _ => (hg.int T).const_mul _
  calc _ ≤ ∫ _, C ∂μ := integral_mono this (integrable_const C) H
    _ = C := by simp

theorem E_Z2 (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) (h : Bounded Λ r c) :
    E α μ (fun T ω => Z α Finset.univ (bc β μ r ω) T ^ 2) ≤ 4 * Λ ^ 2 * ∑ i, β i ^ 2 := by
  refine E_le_of ((bd_Z h).pow 2) fun ω => ?_
  have := Ep_Z2 α (bc β μ r ω) (bc β μ r ω) Finset.univ
  simp only [← sq] at this
  rw [this]
  have h2 := sum_bc_sq (μ := μ) hβ h ω
  have h3 : 0 ≤ ∑ i, bc β μ r ω i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 : α * (1 - α) ≤ 1 := by nlinarith
  nlinarith

theorem E_Z4 (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) (h : Bounded Λ r c) :
    E α μ (fun T ω => Z α Finset.univ (bc β μ r ω) T ^ 4) ≤
      48 * Λ ^ 4 * (∑ i, β i ^ 2) ^ 2 := by
  refine E_le_of ((bd_Z h).pow 4) fun ω => (Ep_Z4 h0 h1 _ _).trans ?_
  have := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sum_bc_sq (μ := μ) hβ h ω) 2
  nlinarith

theorem E_y4 (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) :
    E α μ (fun T _ => y α β T ^ 4) ≤ 3 / α ^ 4 * (∑ i, β i ^ 2) ^ 2 := by
  rw [E_const (fun T => y α β T ^ 4)]
  have : (fun T => y α β T ^ 4) = fun T => 1 / α ^ 4 * Z α Finset.univ β T ^ 4 := by
    funext T; rw [y_rep h0 hβ]; ring
  rw [this, Ep_smul]
  have h2 := mul_le_mul_of_nonneg_left (Ep_Z4 h0 h1 β Finset.univ)
    (show 0 ≤ 1 / α ^ 4 by positivity)
  refine h2.trans (le_of_eq (by ring))

theorem E_xi_y {K : ℝ} (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) (h : Bounded Λ r c)
    (hK : ∑ i, ∑ j ∈ Finset.univ.erase i, β i * β j * |cov μ r i j| ≤ K * ∑ i, β i ^ 2) :
    E α μ (fun T ω => xi β μ r ω ^ 2 * y α β T ^ 2) ≤
      (4 * Λ ^ 2 + K) * (1 / α) * (∑ i, β i ^ 2) ^ 2 := by
  have e : E α μ (fun T ω => xi β μ r ω ^ 2 * y α β T ^ 2) =
      (∫ ω, xi β μ r ω ^ 2 ∂μ) * rho α β μ ^ 2 := by
    rw [← E_y2 h0 h1 hβ]
    unfold E
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun T _ => by rw [integral_mul_const]; simp; ring
  rw [e, rho_sq h0 h1 hβ]
  have h2 := Exi hβ h hK
  have h3 : 0 ≤ ∫ ω, xi β μ r ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hW := W_nonneg (β := β)
  have h4 : (1 - α) / α * ∑ i, β i ^ 2 ≤ 1 / α * ∑ i, β i ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ hW
    apply div_le_div_of_nonneg_right _ h0.le
    linarith
  calc _ ≤ (4 * Λ ^ 2 + K) * (∑ i, β i ^ 2) * (1 / α * ∑ i, β i ^ 2) :=
        mul_le_mul h2 h4 (mul_nonneg (div_nonneg (by linarith) h0.le) hW) (h3.trans h2)
    _ = _ := by ring

theorem E_R2 {K : ℝ} (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) (h : Bounded Λ r c)
    (hK : ∑ i, ∑ j ∈ Finset.univ.erase i, β i * β j * |cov μ r i j| ≤ K * ∑ i, β i ^ 2) :
    E α μ (fun T ω => R' β μ r T ω ^ 2) ≤ (16 * Λ ^ 2 + 2 * K) * ∑ i, β i ^ 2 := by
  have b1 := (bd_Z (α := α) (β := β) (μ := μ) h).pow 2
  have b2 := (bd_xi (μ := μ) hβ h).pow 2
  have h2 := E_mono (μ := μ) h0 h1 ((bd_R' (β := β) (μ := μ) h).pow 2) ((b1.smul 2).add (b2.smul 2))
    fun T ω => by
      unfold R'
      rw [R_rep (α := α) hβ]
      set z := Z α Finset.univ (bc β μ r ω) T
      set x := xi β μ r ω
      have : (α * x) ^ 2 ≤ x ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg x) (pow_le_one₀ h0.le h1.le)
      nlinarith [sq_nonneg (z - α * x)]
  rw [E_add (b1.smul 2) (b2.smul 2), E_smul, E_smul] at h2
  have h3 := E_Z2 (μ := μ) h0 h1 hβ h
  have h4 : E α μ (fun (_ : Finset (Fin N)) ω => xi β μ r ω ^ 2) = ∫ ω, xi β μ r ω ^ 2 ∂μ := by
    unfold E; rw [← Finset.sum_mul, prob_sum, one_mul]
  have h5 := Exi hβ h hK
  rw [h4] at h2
  linarith

theorem E_R2y2 {K : ℝ} (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) (h : Bounded Λ r c)
    (hK : ∑ i, ∑ j ∈ Finset.univ.erase i, β i * β j * |cov μ r i j| ≤ K * ∑ i, β i ^ 2) :
    E α μ (fun T ω => R' β μ r T ω ^ 2 * y α β T ^ 2) ≤
      (48 * Λ ^ 4 + 3 / α ^ 4 + 2 * ((4 * Λ ^ 2 + K) * (1 / α))) * (∑ i, β i ^ 2) ^ 2 := by
  have b1 := (bd_Z (α := α) (β := β) (μ := μ) h).pow 4
  have b2 := ((bd_xi (μ := μ) hβ h).pow 2).mul (Bd.pat fun T => y α β T ^ 2)
  have b3 : Bd (Ω := Ω) (fun T _ => y α β T ^ 4) := Bd.pat fun T => y α β T ^ 4
  have h2 := E_mono (μ := μ) h0 h1 (((bd_R' (β := β) (μ := μ) h).pow 2).mul
    (Bd.pat fun T => y α β T ^ 2)) ((b1.add b3).add (b2.smul 2))
    fun T ω => by
      unfold R'
      rw [R_rep (α := α) hβ]
      set z := Z α Finset.univ (bc β μ r ω) T
      set x := xi β μ r ω
      set t := y α β T
      have a1 : (α * x) ^ 2 ≤ x ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg x) (pow_le_one₀ h0.le h1.le)
      have a2 : (z + α * x) ^ 2 ≤ 2 * z ^ 2 + 2 * x ^ 2 := by nlinarith [sq_nonneg (z - α * x)]
      have a3 := mul_le_mul_of_nonneg_right a2 (sq_nonneg t)
      nlinarith [sq_nonneg (z ^ 2 - t ^ 2)]
  rw [E_add (b1.add b3) (b2.smul 2), E_add b1 b3, E_smul] at h2
  have h3 := E_Z4 (μ := μ) h0 h1 hβ h
  have h4 := E_y4 (μ := μ) h0 h1 hβ
  have h5 := E_xi_y h0 h1 hβ h hK
  linarith

end mom

/-! ### Question 3 -/

section q3

variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ}
  {β : Fin N → ℝ} {r : Fin N → Ω → ℝ} {Λ : ℝ} {c : Ω → ℝ}

noncomputable def KP (α Λ : ℝ) (a b : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (a + 1), 2 * Λ / α ^ (n + 1)) + ∑ n ∈ Finset.range (b + 1), Λ / α ^ (n + 1)

theorem KP_nonneg (h0 : 0 < α) (hΛ : 0 ≤ Λ) (a b : ℕ) : 0 ≤ KP α Λ a b := by
  unfold KP
  exact add_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
    (Finset.sum_nonneg fun _ _ => by positivity)

theorem abs_dS (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) (T : Finset (Fin N)) :
    |S β T - α| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [S_le hβ T, S_nonneg hβ T]

theorem abs_y (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) (T : Finset (Fin N)) :
    |y α β T| ≤ 1 / α := by
  unfold y
  rw [abs_neg, abs_div, abs_of_pos h0]
  exact div_le_div_of_nonneg_right (abs_dS h0 h1 hβ T) h0.le

theorem abs_am (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) (h : Bounded Λ r c) :
    |α * mr β μ r| ≤ Λ := by
  rw [abs_mul, abs_of_pos h0]
  have := abs_mr (μ := μ) hβ h
  nlinarith [abs_nonneg (mr β μ r)]

theorem abs_R1 (hβ : Weights β) (h : Bounded Λ r c) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Finset (Fin N)) (ω : Ω) : |R β r T ω| ≤ Λ := by
  have h2 := abs_R hβ h T ω
  have h3 := mul_le_mul_of_nonneg_left (S_le hβ T) (Lam_nonneg h μ)
  linarith

theorem abs_P (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) (h : Bounded Λ r c) (a b : ℕ)
    (T : Finset (Fin N)) (ω : Ω) : |P α β μ r a b T ω| ≤ KP α Λ a b := by
  have hΛ := Lam_nonneg h μ
  have key : ∀ (C x : ℝ) (n : ℕ), |x| ≤ C →
      |(-1) ^ n * (x * (S β T - α) ^ n) / α ^ (n + 1)| ≤ C / α ^ (n + 1) := by
    intro C x n hx
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_pow,
      abs_of_pos (pow_pos h0 _)]
    apply div_le_div_of_nonneg_right _ (pow_pos h0 _).le
    have := pow_le_one₀ (n := n) (abs_nonneg _) (abs_dS h0 h1 hβ T)
    calc |x| * |S β T - α| ^ n ≤ |x| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ ≤ C := by linarith
  have m1 := abs_am (μ := μ) h0 h1 hβ h
  have m2 : |R β r T ω - α * mr β μ r| ≤ 2 * Λ := by
    have := abs_sub (R β r T ω) (α * mr β μ r)
    linarith [abs_R1 hβ h μ T ω]
  unfold P KP
  rw [mS_eq hβ, mR_eq (int_b h)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => key _ _ n m2)
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => key _ _ n m1)

theorem y_big (h0 : 0 < α) {T : Finset (Fin N)} (hT : S β T < α / 2) : 1 / 2 ≤ |y α β T| := by
  refine le_trans ?_ (le_abs_self _)
  unfold y
  rw [← neg_div, le_div_iff₀ h0]; linarith

noncomputable def CD (α Λ : ℝ) (a b : ℕ) : ℝ :=
  6 * Λ / α * (1 / α) ^ (a + b) + 2 * (Λ + KP α Λ a b)

theorem CD_nonneg (h0 : 0 < α) (hΛ : 0 ≤ Λ) (a b : ℕ) : 0 ≤ CD α Λ a b := by
  have := KP_nonneg h0 hΛ a b
  unfold CD; positivity

theorem ne_of_half (h0 : 0 < α) {T : Finset (Fin N)} (hT : α / 2 ≤ S β T) : T ≠ ∅ := by
  rintro rfl; rw [S_empty] at hT; linarith

theorem D_bound (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) (h : Bounded Λ r c) (a b : ℕ)
    (T : Finset (Fin N)) (ω : Ω) :
    |est β r c T ω - P α β μ r a b T ω| ≤ CD α Λ a b * |y α β T| := by
  have hΛ := Lam_nonneg h μ
  have hK := KP_nonneg h0 hΛ a b
  have hY : 1 ≤ 1 / α := by rw [le_div_iff₀ h0]; linarith
  by_cases hT : S β T < α / 2
  · have h2 := y_big h0 hT
    have h3 := (abs_sub (est β r c T ω) (P α β μ r a b T ω)).trans
      (add_le_add (abs_est hβ h T ω) (abs_P h0 h1 hβ h a b T ω))
    have h4 : 0 ≤ 6 * Λ / α * (1 / α) ^ (a + b) * |y α β T| := by positivity
    unfold CD
    nlinarith
  · push Not at hT
    have hne := ne_of_half h0 hT
    have hS := S_pos hβ hne
    rw [omitted h0 hβ (int_b h) c a b hne, abs_div, abs_of_pos hS, div_le_iff₀ hS]
    have m1 := abs_am (μ := μ) h0 h1 hβ h
    have m2 : |R β r T ω - α * mr β μ r| ≤ 2 * Λ := by
      have := abs_sub (R β r T ω) (α * mr β μ r)
      linarith [abs_R1 hβ h μ T ω]
    have pw : ∀ k, k ≤ a + b → |y α β T ^ (k + 1)| ≤ (1 / α) ^ (a + b) * |y α β T| := by
      intro k hk
      rw [abs_pow, pow_succ]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_y h0 h1 hβ T) k).trans
        (pow_le_pow_right₀ hY hk)
    have pa := pw a (by omega)
    have pb := pw b (by omega)
    set z := (1 / α) ^ (a + b) * |y α β T| with hz
    have hz0 : 0 ≤ z := by positivity
    calc _ ≤ z * (2 * Λ) + z * Λ := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]; exact mul_le_mul pa m2 (abs_nonneg _) hz0
          · rw [abs_mul]; exact mul_le_mul pb m1 (abs_nonneg _) hz0
      _ = 6 * Λ / α * z * (α / 2) := by field_simp; ring
      _ ≤ 6 * Λ / α * z * S β T := mul_le_mul_of_nonneg_left hT (by positivity)
      _ ≤ CD α Λ a b * |y α β T| * S β T := by
          refine mul_le_mul_of_nonneg_right ?_ hS.le
          unfold CD
          rw [hz]
          have : 0 ≤ 2 * (Λ + KP α Λ a b) * |y α β T| := by positivity
          linarith

theorem E_absy (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) :
    E α μ (fun T _ => |y α β T|) ≤ rho α β μ := by
  have := E_cs (μ := μ) h0 h1 (Bd.pat fun T => |y α β T|) (Bd.pat fun _ => (1 : ℝ))
  simp only [mul_one, sq_abs, one_pow, E_c, Real.sqrt_one, E_y2 h0 h1 hβ,
    Real.sqrt_sq (rho_nonneg h0 hβ)] at this
  exact (le_abs_self _).trans this

theorem rate1 (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) (h : Bounded Λ r c) (a b : ℕ) :
    |Var α μ (est β r c) - V α β μ r a b| ≤
      2 * (Λ + KP α Λ a b) * CD α Λ a b * rho α β μ := by
  have hΛ := Lam_nonneg h μ
  have hK := KP_nonneg h0 hΛ a b
  have hC := CD_nonneg h0 hΛ a b
  have hf := bd_est hβ h
  have hp := bd_P (α := α) (β := β) (μ := μ) h a b
  set f := est β r c
  set p := P α β μ r a b
  have hy : Bd (Ω := Ω) (fun T _ => |y α β T|) := Bd.pat fun T => |y α β T|
  have e1 : (fun (T : Finset (Fin N)) ω => f T ω ^ 2) = fun T ω =>
      p T ω ^ 2 + (f T ω - p T ω) * (f T ω + p T ω) := by funext T ω; ring
  have hs : ∀ T ω, |f T ω + p T ω| ≤ Λ + KP α Λ a b := fun T ω =>
    (abs_add_le _ _).trans (add_le_add (abs_est hβ h T ω) (abs_P h0 h1 hβ h a b T ω))
  have k1 : |E α μ (fun T ω => (f T ω - p T ω) * (f T ω + p T ω))| ≤
      (Λ + KP α Λ a b) * CD α Λ a b * rho α β μ := by
    have := E_abs (μ := μ) h0 h1 ((hf.sub hp).mul (hf.add hp))
      (hy.smul ((Λ + KP α Λ a b) * CD α Λ a b)) fun T ω => by
        rw [abs_mul]
        calc _ ≤ (CD α Λ a b * |y α β T|) * (Λ + KP α Λ a b) :=
              mul_le_mul (D_bound h0 h1 hβ h a b T ω) (hs T ω) (abs_nonneg _) (by positivity)
          _ = _ := by ring
    rw [E_smul] at this
    exact this.trans (mul_le_mul_of_nonneg_left (E_absy h0 h1 hβ) (by positivity))
  have k2 : |E α μ (fun T ω => f T ω - p T ω)| ≤ CD α Λ a b * rho α β μ := by
    have := E_abs (μ := μ) h0 h1 (hf.sub hp) (hy.smul (CD α Λ a b)) (D_bound h0 h1 hβ h a b)
    rw [E_smul] at this
    exact this.trans (mul_le_mul_of_nonneg_left (E_absy h0 h1 hβ) hC)
  have k3 : |E α μ (fun T ω => f T ω + p T ω)| ≤ Λ + KP α Λ a b := by
    have := E_abs (μ := μ) h0 h1 (hf.add hp) (Bd.pat fun _ => Λ + KP α Λ a b) hs
    rwa [E_c] at this
  have k4 : |E α μ (fun T ω => f T ω - p T ω) * E α μ (fun T ω => f T ω + p T ω)| ≤
      (Λ + KP α Λ a b) * CD α Λ a b * rho α β μ := by
    rw [abs_mul]
    calc _ ≤ (CD α Λ a b * rho α β μ) * (Λ + KP α Λ a b) :=
          mul_le_mul k2 k3 (abs_nonneg _) (mul_nonneg hC (rho_nonneg h0 hβ))
      _ = _ := by ring
  have e2 : Var α μ f - V α β μ r a b = E α μ (fun T ω => (f T ω - p T ω) * (f T ω + p T ω)) -
      E α μ (fun T ω => f T ω - p T ω) * E α μ (fun T ω => f T ω + p T ω) := by
    unfold V
    rw [Var_eq hf, Var_eq hp, e1, E_add (hp.pow 2) ((hf.sub hp).mul (hf.add hp)), E_sub hf hp,
      E_add hf hp]
    ring
  rw [e2]
  have := abs_sub (E α μ (fun T ω => (f T ω - p T ω) * (f T ω + p T ω)))
    (E α μ (fun T ω => f T ω - p T ω) * E α μ (fun T ω => f T ω + p T ω))
  linarith

theorem W_eq (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) :
    ∑ i, β i ^ 2 = α / (1 - α) * rho α β μ ^ 2 := by
  have : 0 < 1 - α := by linarith
  rw [rho_sq h0 h1 hβ]; field_simp

theorem est_R' (hβ : Weights β) (c : Ω → ℝ) {T : Finset (Fin N)} (hT : T ≠ ∅) (ω : Ω) :
    est β r c T ω - mr β μ r = R' β μ r T ω / S β T := by
  unfold est R'
  rw [if_neg hT]
  have := (S_pos hβ hT).ne'
  field_simp

theorem f_bound (h0 : 0 < α) (hβ : Weights β) (h : Bounded Λ r c)
    (T : Finset (Fin N)) (ω : Ω) :
    |est β r c T ω - mr β μ r| ≤ 2 / α * |R' β μ r T ω| + 4 * Λ * |y α β T| := by
  have hΛ := Lam_nonneg h μ
  by_cases hT : S β T < α / 2
  · have h2 := y_big h0 hT
    have h3 := (abs_sub (est β r c T ω) (mr β μ r)).trans
      (add_le_add (abs_est hβ h T ω) (abs_mr (μ := μ) hβ h))
    have h4 : 0 ≤ 2 / α * |R' β μ r T ω| := by positivity
    nlinarith
  · push Not at hT
    have hne := ne_of_half h0 hT
    have hS := S_pos hβ hne
    rw [est_R' hβ c hne, abs_div, abs_of_pos hS]
    have : |R' β μ r T ω| / S β T ≤ 2 / α * |R' β μ r T ω| := by
      rw [div_le_iff₀ hS]
      calc |R' β μ r T ω| = 2 / α * |R' β μ r T ω| * (α / 2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hT (by positivity)
    have h4 : 0 ≤ 4 * Λ * |y α β T| := by positivity
    linarith

theorem var_small {K A B : ℝ} (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) (h : Bounded Λ r c)
    (hK : ∑ i, ∑ j ∈ Finset.univ.erase i, β i * β j * |cov μ r i j| ≤ K * ∑ i, β i ^ 2)
    {g : Finset (Fin N) → Ω → ℝ} (hg : Bd g)
    (H : ∀ T ω, |g T ω - mr β μ r| ≤ A * |R' β μ r T ω| + B * |y α β T|) :
    Var α μ g ≤ (2 * A ^ 2 * ((16 * Λ ^ 2 + 2 * K) * (α / (1 - α))) + 2 * B ^ 2) *
      rho α β μ ^ 2 := by
  have b1 := (bd_R' (β := β) (μ := μ) h).pow 2
  have b2 : Bd (Ω := Ω) (fun T _ => y α β T ^ 2) := Bd.pat fun T => y α β T ^ 2
  have h2 := E_mono (μ := μ) h0 h1 ((hg.sub (Bd.pat fun _ => mr β μ r)).pow 2)
    ((b1.smul (2 * A ^ 2)).add (b2.smul (2 * B ^ 2))) fun T ω => by
      have h3 := pow_le_pow_left₀ (abs_nonneg _) (H T ω) 2
      rw [sq_abs] at h3
      refine h3.trans ?_
      have e1 := sq_abs (R' β μ r T ω)
      have e2 := sq_abs (y α β T)
      nlinarith [sq_nonneg (A * |R' β μ r T ω| - B * |y α β T|)]
  rw [E_add (b1.smul _) (b2.smul _), E_smul, E_smul, E_y2 h0 h1 hβ] at h2
  have h4 := E_R2 h0 h1 hβ h hK
  rw [W_eq (μ := μ) h0 h1 hβ] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * A ^ 2 by positivity)
  have h6 := Var_le (α := α) (μ := μ) hg (mr β μ r)
  linarith

theorem rate2 {K : ℝ} (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) (h : Bounded Λ r c) (a b : ℕ)
    (hK : ∑ i, ∑ j ∈ Finset.univ.erase i, β i * β j * |cov μ r i j| ≤ K * ∑ i, β i ^ 2) :
    |Var α μ (est β r c) - V α β μ r a b| ≤
      ((2 * (2 / α) ^ 2 * ((16 * Λ ^ 2 + 2 * K) * (α / (1 - α))) + 2 * (4 * Λ) ^ 2) +
        (2 * (2 / α) ^ 2 * ((16 * Λ ^ 2 + 2 * K) * (α / (1 - α))) +
          2 * (4 * Λ + CD α Λ a b) ^ 2)) * rho α β μ ^ 2 := by
  have v1 := var_small h0 h1 hβ h hK (bd_est hβ h) (f_bound h0 hβ h)
  have v2 := var_small (A := 2 / α) (B := 4 * Λ + CD α Λ a b) h0 h1 hβ h hK
    (bd_P (α := α) (β := β) (μ := μ) h a b) fun T ω => by
      have d1 := D_bound (μ := μ) h0 h1 hβ h a b T ω
      have d2 := f_bound (μ := μ) h0 hβ h T ω
      have d3 := abs_sub_le (P α β μ r a b T ω) (est β r c T ω) (mr β μ r)
      rw [abs_sub_comm (P α β μ r a b T ω) (est β r c T ω)] at d3
      linarith
  have p1 := Var_nonneg (μ := μ) h0 h1 (est β r c)
  have p2 := Var_nonneg (μ := μ) h0 h1 (P α β μ r a b)
  unfold V
  rw [abs_le]
  constructor <;> linarith

end q3

section q3c

variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ}
  {β : Fin N → ℝ} {r : Fin N → Ω → ℝ} {Λ : ℝ} {c : Ω → ℝ}

theorem P01 (h0 : 0 < α) (hβ : Weights β) (hr : ∀ i, Integrable (r i) μ) (T : Finset (Fin N))
    (ω : Ω) : P α β μ r 0 1 T ω = mr β μ r + 1 / α * R' β μ r T ω := by
  unfold P R'
  rw [mS_eq hβ, mR_eq hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  field_simp
  ring

theorem Var_shift {g : Finset (Fin N) → Ω → ℝ} (hg : Bd g) (m : ℝ) :
    Var α μ g = E α μ (fun T ω => (g T ω - m) ^ 2) - E α μ (fun T ω => g T ω - m) ^ 2 := by
  have : (fun (T : Finset (Fin N)) ω => (g T ω - m) ^ 2) = fun T ω =>
      (g T ω ^ 2 - 2 * m * g T ω) + m ^ 2 := by funext T ω; ring
  rw [Var_eq hg, this, E_add ((hg.pow 2).sub (hg.smul _)) (Bd.pat fun _ => m ^ 2),
    E_sub (hg.pow 2) (hg.smul _), E_smul, E_c, E_sub hg (Bd.pat fun _ => m), E_c]
  ring

theorem E_R'0 (hβ : Weights β) (h : Bounded Λ r c) : E α μ (R' β μ r) = 0 := by
  have e1 : E α μ (R β r) = α * mr β μ r := mR_eq (int_b h)
  have e2 : E α μ (fun T _ => S β T) = α := mS_eq hβ
  have : E α μ (R' β μ r) = E α μ (fun T ω => R β r T ω - mr β μ r * S β T) := rfl
  rw [this, E_sub (bd_R h) ((Bd.pat fun T => S β T).smul _), E_smul, e1, e2]
  ring

theorem Var_P01 (h0 : 0 < α) (hβ : Weights β) (h : Bounded Λ r c) :
    V α β μ r 0 1 = 1 / α ^ 2 * E α μ (fun T ω => R' β μ r T ω ^ 2) := by
  unfold V
  rw [Var_shift (bd_P h 0 1) (mr β μ r)]
  have e : ∀ T ω, P α β μ r 0 1 T ω - mr β μ r = 1 / α * R' β μ r T ω := fun T ω => by
    rw [P01 h0 hβ (int_b h)]; ring
  simp only [e, mul_pow]
  rw [E_smul, E_smul, E_R'0 hβ h]
  ring

noncomputable def c1 (α : ℝ) : ℝ := (3 + 2 / α) * (4 / α ^ 2)
noncomputable def c2 (α Λ : ℝ) : ℝ := 16 * (4 * Λ ^ 2 + 4 * Λ ^ 2 / α ^ 2 + 8 * Λ ^ 2 / α ^ 3)
noncomputable def c3 (α Λ : ℝ) : ℝ := 4 * (2 * Λ + 2 * Λ / α)

theorem R'_le (hβ : Weights β) (h : Bounded Λ r c) (T : Finset (Fin N)) (ω : Ω) :
    |R' β μ r T ω| ≤ 2 * Λ := by
  have h1 := abs_R' (μ := μ) hβ h T ω
  have h2 := mul_le_mul_of_nonneg_left (S_le hβ T) (show 0 ≤ 2 * Λ by linarith [Lam_nonneg h μ])
  linarith

theorem fm_le (hβ : Weights β) (h : Bounded Λ r c) (T : Finset (Fin N)) (ω : Ω) :
    |est β r c T ω - mr β μ r| ≤ 2 * Λ := by
  have := (abs_sub (est β r c T ω) (mr β μ r)).trans
      (add_le_add (abs_est hβ h T ω) (abs_mr (μ := μ) hβ h))
  linarith

/-- The square of the estimator to second order. -/
theorem point2 (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) (h : Bounded Λ r c)
    (T : Finset (Fin N)) (ω : Ω) :
    |(est β r c T ω - mr β μ r) ^ 2 - 1 / α ^ 2 * R' β μ r T ω ^ 2 -
        2 / α ^ 2 * (y α β T * R' β μ r T ω ^ 2)| ≤
      c1 α * (R' β μ r T ω ^ 2 * y α β T ^ 2) + c2 α Λ * y α β T ^ 4 := by
  have hΛ := Lam_nonneg h μ
  have hy := abs_y h0 h1 hβ T
  by_cases hT : S β T < α / 2
  · have h2 := y_big h0 hT
    have a1 := pow_le_pow_left₀ (abs_nonneg _) (fm_le (μ := μ) hβ h T ω) 2
    have a2 := pow_le_pow_left₀ (abs_nonneg _) (R'_le (μ := μ) hβ h T ω) 2
    have a3 : (1 / 2 : ℝ) ^ 4 ≤ y α β T ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) h2 4
      rwa [show |y α β T| ^ 4 = y α β T ^ 4 by rw [← abs_pow]; exact abs_of_nonneg (by positivity)]
        at this
    have p1 : 0 ≤ c1 α * (R' β μ r T ω ^ 2 * y α β T ^ 2) := by unfold c1; positivity
    have b1 : |(est β r c T ω - mr β μ r) ^ 2| ≤ 4 * Λ ^ 2 := by rw [abs_pow]; linarith
    have b2 : |1 / α ^ 2 * R' β μ r T ω ^ 2| ≤ 4 * Λ ^ 2 / α ^ 2 := by
      rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ 1 / α ^ 2)]
      calc _ ≤ 1 / α ^ 2 * (2 * Λ) ^ 2 := mul_le_mul_of_nonneg_left a2 (by positivity)
        _ = _ := by ring
    have b3 : |2 / α ^ 2 * (y α β T * R' β μ r T ω ^ 2)| ≤ 8 * Λ ^ 2 / α ^ 3 := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ 2 / α ^ 2)]
      calc _ ≤ 2 / α ^ 2 * (1 / α * (2 * Λ) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hy a2 (by positivity) (by positivity))
              (by positivity)
        _ = _ := by field_simp; ring
    have b4 := abs_sub ((est β r c T ω - mr β μ r) ^ 2 - 1 / α ^ 2 * R' β μ r T ω ^ 2)
      (2 / α ^ 2 * (y α β T * R' β μ r T ω ^ 2))
    have b5 := abs_sub ((est β r c T ω - mr β μ r) ^ 2) (1 / α ^ 2 * R' β μ r T ω ^ 2)
    have b6 : 4 * Λ ^ 2 + 4 * Λ ^ 2 / α ^ 2 + 8 * Λ ^ 2 / α ^ 3 ≤ c2 α Λ * y α β T ^ 4 := by
      unfold c2
      have : 0 ≤ 4 * Λ ^ 2 + 4 * Λ ^ 2 / α ^ 2 + 8 * Λ ^ 2 / α ^ 3 := by positivity
      nlinarith
    linarith
  · push Not at hT
    have hne := ne_of_half h0 hT
    have hS := S_pos hβ hne
    have p2 : 0 ≤ c2 α Λ * y α β T ^ 4 := by unfold c2; positivity
    have hSy : S β T = α * (1 - y α β T) := by unfold y; field_simp; ring
    rw [est_R' hβ c hne]
    set t := y α β T
    set z := R' β μ r T ω
    have ht : 1 / 2 ≤ 1 - t := by
      rw [hSy] at hT
      by_contra h3
      push Not at h3
      nlinarith
    have e : (z / S β T) ^ 2 - 1 / α ^ 2 * z ^ 2 - 2 / α ^ 2 * (t * z ^ 2) =
        z ^ 2 * t ^ 2 * ((3 - 2 * t) / (α ^ 2 * (1 - t) ^ 2)) := by
      rw [hSy]
      have : (1 - t) ≠ 0 := by linarith
      field_simp
      ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ z ^ 2 * t ^ 2)]
    have b1 : |(3 - 2 * t) / (α ^ 2 * (1 - t) ^ 2)| ≤ c1 α := by
      have hp : 0 < α ^ 2 * (1 - t) ^ 2 := by
        have : 0 < 1 - t := by linarith
        positivity
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
      have b2 : |3 - 2 * t| ≤ 3 + 2 / α := by
        have := abs_sub 3 (2 * t)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          at this
        have e3 : 2 / α = 2 * (1 / α) := by ring
        rw [e3]; linarith
      have b3 : (1 : ℝ) ≤ 4 * (1 - t) ^ 2 := by nlinarith
      have b4 : 0 ≤ 3 + 2 / α := by positivity
      unfold c1
      calc _ ≤ (3 + 2 / α) * 1 := by linarith
        _ ≤ (3 + 2 / α) * (4 * (1 - t) ^ 2) := mul_le_mul_of_nonneg_left b3 b4
        _ = _ := by field_simp
    have := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ z ^ 2 * t ^ 2)
    linarith

/-- The estimator to first order. -/
theorem point1 (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) (h : Bounded Λ r c)
    (T : Finset (Fin N)) (ω : Ω) :
    |(est β r c T ω - mr β μ r) - 1 / α * R' β μ r T ω| ≤
      1 / α * R' β μ r T ω ^ 2 + (1 / α + c3 α Λ) * y α β T ^ 2 := by
  have hΛ := Lam_nonneg h μ
  by_cases hT : S β T < α / 2
  · have h2 := y_big h0 hT
    have a3 : (1 / 2 : ℝ) ^ 2 ≤ y α β T ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) h2 2
      rwa [sq_abs] at this
    have b2 : |1 / α * R' β μ r T ω| ≤ 2 * Λ / α := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / α)]
      calc _ ≤ 1 / α * (2 * Λ) :=
            mul_le_mul_of_nonneg_left (R'_le (μ := μ) hβ h T ω) (by positivity)
        _ = _ := by ring
    have b4 := abs_sub (est β r c T ω - mr β μ r) (1 / α * R' β μ r T ω)
    have b5 := fm_le (μ := μ) hβ h T ω
    have b6 : 2 * Λ + 2 * Λ / α ≤ c3 α Λ * y α β T ^ 2 := by
      unfold c3
      have : 0 ≤ 2 * Λ + 2 * Λ / α := by positivity
      nlinarith
    have p1 : 0 ≤ 1 / α * R' β μ r T ω ^ 2 := by positivity
    have p2 : 0 ≤ 1 / α * y α β T ^ 2 := by positivity
    linarith
  · push Not at hT
    have hne := ne_of_half h0 hT
    have hS := S_pos hβ hne
    have p2 : 0 ≤ c3 α Λ * y α β T ^ 2 := by unfold c3; positivity
    have hSy : S β T = α * (1 - y α β T) := by unfold y; field_simp; ring
    rw [est_R' hβ c hne]
    set t := y α β T
    set z := R' β μ r T ω
    have e : z / S β T - 1 / α * z = z * t / S β T := by
      have : S β T ≠ 0 := hS.ne'
      have h3 : α * (1 - t) ≠ 0 := by rwa [← hSy]
      have h4 : 1 - t ≠ 0 := right_ne_zero_of_mul h3
      rw [hSy]
      field_simp
      ring
    rw [e, abs_div, abs_of_pos hS, div_le_iff₀ hS]
    have b1 : |z * t| ≤ (z ^ 2 + t ^ 2) / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z + t), sq_nonneg (z - t)]
    calc _ ≤ (z ^ 2 + t ^ 2) / 2 := b1
      _ = (1 / α * z ^ 2 + 1 / α * t ^ 2) * (α / 2) := by field_simp
      _ ≤ (1 / α * z ^ 2 + 1 / α * t ^ 2) * S β T :=
          mul_le_mul_of_nonneg_left hT (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hS.le

noncomputable def c22 (α Λ K : ℝ) : ℝ :=
  48 * Λ ^ 4 + 3 / α ^ 4 + 2 * ((4 * Λ ^ 2 + K) * (1 / α))
noncomputable def c4 (α Λ K : ℝ) : ℝ :=
  1 / α * (16 * Λ ^ 2 + 2 * K) + (1 / α + c3 α Λ) * (1 / α)
noncomputable def c0 (α Λ K : ℝ) : ℝ :=
  c1 α * c22 α Λ K + c2 α Λ * (3 / α ^ 4) + c4 α Λ K ^ 2

theorem c0_nonneg {K : ℝ} (h0 : 0 < α) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K) : 0 ≤ c0 α Λ K := by
  unfold c0 c1 c2 c22; positivity

theorem rate3 {K : ℝ} (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) (h : Bounded Λ r c) (hK0 : 0 ≤ K)
    (hK : ∑ i, ∑ j ∈ Finset.univ.erase i, β i * β j * |cov μ r i j| ≤ K * ∑ i, β i ^ 2) :
    |Var α μ (est β r c) - V α β μ r 0 1 - lead α β μ r| ≤ c0 α Λ K * (∑ i, β i ^ 2) ^ 2 := by
  have hΛ := Lam_nonneg h μ
  set W := ∑ i, β i ^ 2 with hW
  have hW0 : 0 ≤ W := W_nonneg
  have bf : Bd (fun T ω => est β r c T ω - mr β μ r) :=
    (bd_est hβ h).sub (Bd.pat fun _ => mr β μ r)
  have bR := bd_R' (β := β) (μ := μ) h
  have by1 : Bd (Ω := Ω) (fun T _ => y α β T) := Bd.pat fun T => y α β T
  have b1 := bf.pow 2
  have b2 := (bR.pow 2).smul (1 / α ^ 2)
  have b3 := (by1.mul (bR.pow 2)).smul (2 / α ^ 2)
  -- second moment
  have s1 := E_abs (μ := μ) h0 h1 ((b1.sub b2).sub b3)
    ((((bR.pow 2).mul (by1.pow 2)).smul (c1 α)).add ((by1.pow 4).smul (c2 α Λ)))
    (point2 h0 h1 hβ h)
  rw [E_sub (b1.sub b2) b3, E_sub b1 b2, E_smul, E_smul, E_yR h0 hβ h,
    E_add (((bR.pow 2).mul (by1.pow 2)).smul _) ((by1.pow 4).smul _), E_smul, E_smul] at s1
  have t1 := mul_le_mul_of_nonneg_left (E_R2y2 h0 h1 hβ h hK) (show 0 ≤ c1 α by unfold c1; positivity)
  have t2 := mul_le_mul_of_nonneg_left (E_y4 (μ := μ) h0 h1 hβ)
    (show 0 ≤ c2 α Λ by unfold c2; positivity)
  -- first moment
  have s2 := E_abs (μ := μ) h0 h1 (bf.sub (bR.smul (1 / α)))
    (((bR.pow 2).smul (1 / α)).add ((by1.pow 2).smul (1 / α + c3 α Λ))) (point1 h0 h1 hβ h)
  rw [E_sub bf (bR.smul _), E_smul, E_R'0 hβ h, mul_zero, sub_zero,
    E_add ((bR.pow 2).smul _) ((by1.pow 2).smul _), E_smul, E_smul, E_y2 h0 h1 hβ,
    rho_sq h0 h1 hβ] at s2
  have t3 := mul_le_mul_of_nonneg_left (E_R2 h0 h1 hβ h hK) (show 0 ≤ 1 / α by positivity)
  have hc3 : 0 ≤ 1 / α + c3 α Λ := by unfold c3; positivity
  have t4 : (1 - α) / α * W ≤ 1 / α * W :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) h0.le) hW0
  have t5 := mul_le_mul_of_nonneg_left t4 hc3
  have s3 : |E α μ (fun T ω => est β r c T ω - mr β μ r)| ≤ c4 α Λ K * W := by
    unfold c4; linarith
  have s4 := pow_le_pow_left₀ (abs_nonneg _) s3 2
  rw [sq_abs] at s4
  have s5 := sq_nonneg (E α μ (fun T ω => est β r c T ω - mr β μ r))
  rw [Var_shift (bd_est hβ h) (mr β μ r), Var_P01 h0 hβ h]
  have e0 : c0 α Λ K * W ^ 2 = c1 α * (c22 α Λ K * W ^ 2) + c2 α Λ * (3 / α ^ 4 * W ^ 2) +
      (c4 α Λ K * W) ^ 2 := by unfold c0; ring
  rw [e0]
  unfold c22
  rw [abs_le] at s1 ⊢
  constructor <;> linarith [s1.1, s1.2]

noncomputable def cL (α Λ K : ℝ) : ℝ := 2 / α ^ 2 * (2 * (4 * Λ ^ 2 + K) + 8 * Λ ^ 2)

theorem W_le (hβ : Weights β) {b : ℝ} (hb : ∀ i, β i ≤ b) : ∑ i, β i ^ 2 ≤ b := by
  calc ∑ i, β i ^ 2 ≤ ∑ i, b * β i := Finset.sum_le_sum fun i _ => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hb i) (hβ.pos i).le
    _ = b := by rw [← Finset.mul_sum, hβ.sum, mul_one]

theorem lead_le {K b : ℝ} (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) (h : Bounded Λ r c)
    (hK0 : 0 ≤ K) (hb : ∀ i, β i ≤ b)
    (hK : ∑ i, ∑ j ∈ Finset.univ.erase i, β i * β j * |cov μ r i j| ≤ K * ∑ i, β i ^ 2) :
    |lead α β μ r| ≤ cL α Λ K * b * ∑ i, β i ^ 2 := by
  have hΛ := Lam_nonneg h μ
  have hW0 : 0 ≤ ∑ i, β i ^ 2 := W_nonneg
  have hb0 : 0 ≤ b := hW0.trans (W_le hβ hb)
  have k1 : |∑ i, ∑ j, β i ^ 2 * β j * cov μ r i j| ≤ b * ((4 * Λ ^ 2 + K) * ∑ i, β i ^ 2) := by
    calc _ ≤ ∑ i, ∑ j, b * (β i * β j * |cov μ r i j|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          have hi := hβ.pos i
          have hj := hβ.pos j
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ β i ^ 2 * β j)]
          have : β i ^ 2 ≤ b * β i := by rw [sq]; exact mul_le_mul_of_nonneg_right (hb i) hi.le
          have h3 : 0 ≤ β j * |cov μ r i j| := by positivity
          nlinarith
      _ = b * ∑ i, (β i * β i * |cov μ r i i| +
            ∑ j ∈ Finset.univ.erase i, β i * β j * |cov μ r i j|) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hb0
          rw [Finset.sum_add_distrib, add_mul]
          refine add_le_add ?_ hK
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have := abs_cov (μ := μ) h i i
          nlinarith [sq_nonneg (β i)]
  have k2 : |∑ i, β i ^ 3 * (cov μ r i i + ((∫ ω, r i ω ∂μ) - mr β μ r) ^ 2)| ≤
      b * (8 * Λ ^ 2 * ∑ i, β i ^ 2) := by
    calc _ ≤ ∑ i, b * (8 * Λ ^ 2 * β i ^ 2) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          have hi := hβ.pos i
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ β i ^ 3)]
          have a1 := abs_cov (μ := μ) h i i
          have a2 : |(∫ ω, r i ω ∂μ) - mr β μ r| ≤ 2 * Λ := by
            have := abs_sub (∫ ω, r i ω ∂μ) (mr β μ r)
            linarith [abs_int (μ := μ) h i, abs_mr (μ := μ) hβ h]
          have a3 := pow_le_pow_left₀ (abs_nonneg _) a2 2
          have a4 := abs_add_le (cov μ r i i) (((∫ ω, r i ω ∂μ) - mr β μ r) ^ 2)
          rw [abs_pow] at a4
          have a5 : β i ^ 3 ≤ b * β i ^ 2 := by
            rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _)
          calc _ ≤ (b * β i ^ 2) * (8 * Λ ^ 2) :=
                mul_le_mul a5 (by linarith) (abs_nonneg _) (by positivity)
            _ = _ := by ring
      _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]
  unfold lead
  set A := ∑ i, ∑ j, β i ^ 2 * β j * cov μ r i j
  set B := ∑ i, β i ^ 3 * (cov μ r i i + ((∫ ω, r i ω ∂μ) - mr β μ r) ^ 2)
  set W := ∑ i, β i ^ 2
  have h1' : 0 < 1 - α := by linarith
  rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * (1 - α) / α ^ 2)]
  have k3 : |2 * α * A + (1 - 2 * α) * B| ≤ 2 * |A| + |B| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * α)]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    · rw [abs_mul]
      have : |1 - 2 * α| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      exact mul_le_of_le_one_left (abs_nonneg _) this
  have k4 : 2 * (1 - α) / α ^ 2 ≤ 2 / α ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  calc _ ≤ 2 / α ^ 2 * (2 * (b * ((4 * Λ ^ 2 + K) * W)) + b * (8 * Λ ^ 2 * W)) :=
        mul_le_mul k4 (by linarith) (abs_nonneg _) (by positivity)
    _ = _ := by unfold cL; ring

theorem uniform_weights (hN : 0 < N) : Weights (fun _ : Fin N => 1 / (N : ℝ)) := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun _ => by positivity, ?_⟩
  simp
  field_simp

theorem W_uniform (hN : 0 < N) : ∑ _i : Fin N, ((1 / (N : ℝ)) ^ 2 : ℝ) = 1 / (N : ℝ) := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  simp
  field_simp

theorem const_field (h0 : 0 < α) (h1 : α < 1) (hβ : Weights β) (a : ℝ) :
    Var α (Measure.dirac ()) (est β (fun _ _ => a) fun _ => a) -
      V α β (Measure.dirac ()) (fun _ _ => a) 0 0 =
        -(a ^ 2 * rho α β (Measure.dirac ()) ^ 2) := by
  have hB : Bounded |a| (fun (_ : Fin N) (_ : Unit) => a) (fun _ => a) :=
    ⟨fun _ => measurable_const, fun _ _ => le_rfl, measurable_const, fun _ => le_rfl⟩
  have hR : ∀ T ω, R β (fun (_ : Fin N) (_ : Unit) => a) T ω = a * S β T := by
    intro T ω; unfold R S; rw [← Finset.sum_mul, mul_comm]
  have e1 : est β (fun (_ : Fin N) (_ : Unit) => a) (fun _ => a) = fun _ _ => a := by
    funext T ω
    unfold est
    split_ifs with hT
    · rfl
    · rw [hR]; exact mul_div_cancel_right₀ _ (S_pos hβ hT).ne'
  have e2 : Var α (Measure.dirac ()) (fun (_ : Finset (Fin N)) (_ : Unit) => a) = 0 := by
    rw [Var_eq (Bd.pat fun _ => a), E_c, E_c, sub_self]
  have e3 : P α β (Measure.dirac ()) (fun (_ : Fin N) (_ : Unit) => a) 0 0 = fun T _ =>
      a / α * S β T := by
    funext T ω
    unfold P
    rw [mS_eq hβ, mR_eq (int_b hB), hR]
    simp
    field_simp
    ring
  unfold V
  rw [e1, e2, e3]
  have b1 : Bd (Ω := Unit) (fun T _ => S β T) := Bd.pat fun T => S β T
  have e4 := var_S (α := α) (μ := Measure.dirac ()) hβ
  rw [Var_eq b1] at e4
  rw [Var_eq (b1.smul (a / α)), rho_sq h0 h1 hβ]
  simp only [mul_pow]
  rw [E_smul, E_smul]
  have : a ^ 2 * ((1 - α) / α * ∑ i, β i ^ 2) = (a / α) ^ 2 * (α * (1 - α) * ∑ i, β i ^ 2) := by
    field_simp
  rw [this, ← e4]
  ring

end q3c

section last

theorem frozen_cov {N : ℕ} (v : Fin N → ℝ) (i j : Fin N) :
    cov (Measure.dirac ()) (fun i (_ : Unit) => v i) i j = 0 := by
  unfold cov; simp

theorem frozen_lead {N : ℕ} (α : ℝ) (β v : Fin N → ℝ) :
    lead α β (Measure.dirac ()) (fun i (_ : Unit) => v i) =
      -(2 * (1 - α) / α ^ 2) * ((1 - 2 * α) * ∑ i, β i ^ 3 * (v i - ∑ j, β j * v j) ^ 2) := by
  unfold lead mr
  simp only [frozen_cov]
  simp

theorem no_rho4 (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (h2 : α ≠ 1 / 2) :
    ¬ ∃ C : ℝ, ∀ (N : ℕ) (β : Fin N → ℝ) (r : Fin N → Unit → ℝ) (c : Unit → ℝ), Weights β →
      Bounded 1 r c → |Var α (Measure.dirac ()) (est β r c) - V α β (Measure.dirac ()) r 0 1| ≤
        C * rho α β (Measure.dirac ()) ^ 4 := by
  rintro ⟨C, hC⟩
  have h1' : 0 < 1 - α := by linarith
  set κ := 2 * (1 - α) / α ^ 2 * |1 - 2 * α| with hκ
  have hκ0 : 0 < κ := by
    have : 0 < |1 - 2 * α| := abs_pos.2 fun h => h2 (by linarith)
    positivity
  set D := c0 α 1 0 + |C| * ((1 - α) / α) ^ 2 with hD
  have hD0 : 0 ≤ D := add_nonneg (c0_nonneg h0 zero_le_one le_rfl) (by positivity)
  obtain ⟨k, hk⟩ := exists_nat_gt (16 * D / κ + 2)
  have hk2 : (2 : ℝ) < k := lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : 16 * D < κ * k := by
    have : 16 * D / κ < k := by linarith
    rw [div_lt_iff₀ hκ0] at this; linarith
  let w : ℝ := (1 - 1 / k) / k ^ 2
  have hinv : 1 / (k : ℝ) < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hk2
  have hinv0 : 0 < 1 / (k : ℝ) := by positivity
  have hw : 0 < w := div_pos (by linarith) (by positivity)
  let β : Fin (k ^ 2 + 1) → ℝ := Fin.cons (1 / k) fun _ => w
  let v : Fin (k ^ 2 + 1) → ℝ := Fin.cons 1 fun _ => 0
  have hβ : Weights β := by
    constructor
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [β] using hinv0
      · simpa [β] using hw
    · rw [Fin.sum_univ_succ]
      simp only [β, Fin.cons_zero, Fin.cons_succ, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, w]
      push_cast
      field_simp
      ring
  have hB : Bounded 1 (fun i (_ : Unit) => v i) (fun _ => 0) := by
    refine ⟨fun _ => measurable_const, fun i _ => ?_, measurable_const, fun _ => by simp⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [v]
    · simp [v]
  have hm : ∑ j, β j * v j = 1 / k := by
    rw [Fin.sum_univ_succ]; simp [β, v]
  have hW : ∑ i, β i ^ 2 ≤ 2 / k ^ 2 := by
    rw [Fin.sum_univ_succ]
    simp only [β, Fin.cons_zero, Fin.cons_succ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, w]
    push_cast
    have e : (1 / (k : ℝ)) ^ 2 + (k : ℝ) ^ 2 * ((1 - 1 / k) / k ^ 2) ^ 2 =
        (1 + (1 - 1 / k) ^ 2) / k ^ 2 := by field_simp
    rw [e]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have hW0 : 0 ≤ ∑ i, β i ^ 2 := W_nonneg
  have hS : 1 / (4 * (k : ℝ) ^ 3) ≤ ∑ i, β i ^ 3 * (v i - ∑ j, β j * v j) ^ 2 := by
    rw [hm]
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => β i ^ 3 * (v i - 1 / k) ^ 2)
      (fun i _ => mul_nonneg (pow_pos (hβ.pos i) 3).le (sq_nonneg _)) (Finset.mem_univ 0))
    simp only [β, v, Fin.cons_zero]
    have a1 : (1 / 2 : ℝ) ^ 2 ≤ (1 - 1 / (k : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    calc 1 / (4 * (k : ℝ) ^ 3) = (1 / k) ^ 3 * (1 / 2) ^ 2 := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a1 (by positivity)
  have hz : ∑ i, ∑ j ∈ Finset.univ.erase i, β i * β j *
      |cov (Measure.dirac ()) (fun i (_ : Unit) => v i) i j| ≤ 0 * ∑ i, β i ^ 2 := by
    simp only [frozen_cov]; simp
  have r1 := rate3 h0 h1 hβ hB le_rfl hz
  have r2 := hC _ β _ _ hβ hB
  have r4 : rho α β (Measure.dirac ()) ^ 4 = ((1 - α) / α) ^ 2 * (∑ i, β i ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, rho_sq h0 h1 hβ]; ring
  rw [r4] at r2
  set W := ∑ i, β i ^ 2
  have r3 : |lead α β (Measure.dirac ()) (fun i (_ : Unit) => v i)| ≤ D * W ^ 2 := by
    have a0 : ∀ x l : ℝ, |l| ≤ |x| + |x - l| := fun x l => by
      have := abs_sub_abs_le_abs_sub l x
      rw [abs_sub_comm l x] at this; linarith
    have a1 := a0 (Var α (Measure.dirac ()) (est β (fun i (_ : Unit) => v i) fun _ => 0) -
        V α β (Measure.dirac ()) (fun i (_ : Unit) => v i) 0 1)
      (lead α β (Measure.dirac ()) (fun i (_ : Unit) => v i))
    have a2 : C * (((1 - α) / α) ^ 2 * W ^ 2) ≤ |C| * (((1 - α) / α) ^ 2 * W ^ 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    rw [hD]; linarith
  rw [frozen_lead, abs_mul, abs_neg, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * (1 - α) / α ^ 2)] at r3
  have r5 : κ * (1 / (4 * (k : ℝ) ^ 3)) ≤ D * W ^ 2 := by
    refine le_trans ?_ r3
    rw [← mul_assoc, ← hκ]
    exact mul_le_mul_of_nonneg_left (hS.trans (le_abs_self _)) hκ0.le
  have r6 : D * W ^ 2 ≤ D * (2 / k ^ 2) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW0 hW 2) hD0
  have r7 : κ * (1 / (4 * (k : ℝ) ^ 3)) ≤ D * (2 / k ^ 2) ^ 2 := r5.trans r6
  have e1 : κ * (1 / (4 * (k : ℝ) ^ 3)) = κ * k / (4 * k ^ 4) := by field_simp
  have e2 : D * (2 / (k : ℝ) ^ 2) ^ 2 = 16 * D / (4 * k ^ 4) := by field_simp; ring
  rw [e1, e2, div_le_div_iff_of_pos_right (by positivity)] at r7
  linarith

theorem absK {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {β : Fin N → ℝ}
    {r : Fin N → Ω → ℝ} {K : ℝ}
    (hK : ∑ i, ∑ j ∈ Finset.univ.erase i, β i * β j * |cov μ r i j| ≤ K * ∑ i, β i ^ 2) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, β i * β j * |cov μ r i j| ≤ |K| * ∑ i, β i ^ 2 :=
  hK.trans (mul_le_mul_of_nonneg_right (le_abs_self K) W_nonneg)

/-- Both bounds for the first-order approximation. -/
theorem first_order (α Λ K : ℝ) (h0 : 0 < α) (h1 : α < 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : ℕ) (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (β : Fin N → ℝ) (r : Fin N → Ω → ℝ) (c : Ω → ℝ),
    Weights β → Bounded Λ r c →
    ∑ i, ∑ j ∈ Finset.univ.erase i, β i * β j * |cov μ r i j| ≤ K * ∑ i, β i ^ 2 →
    |Var α μ (est β r c) - V α β μ r 0 1 - lead α β μ r| ≤ C * rho α β μ ^ 4 ∧
    ∀ b, (∀ i, β i ≤ b) → |Var α μ (est β r c) - V α β μ r 0 1| ≤ C * b * rho α β μ ^ 2 := by
  have h1' : 0 < 1 - α := by linarith
  set q := α / (1 - α) with hq
  have hq0 : 0 < q := div_pos h0 h1'
  have hK0 := abs_nonneg K
  have p1 : 0 ≤ |c0 α Λ (|K|)| * q ^ 2 := by positivity
  have p2 : 0 ≤ (|cL α Λ (|K|)| + |c0 α Λ (|K|)|) * q := by positivity
  refine ⟨|c0 α Λ (|K|)| * q ^ 2 + (|cL α Λ (|K|)| + |c0 α Λ (|K|)|) * q, add_nonneg p1 p2, ?_⟩
  intro N Ω _ μ _ β r c hβ hB hK
  have t := rate3 h0 h1 hβ hB hK0 (absK hK)
  have hW := W_eq (μ := μ) h0 h1 hβ
  have hW0 : 0 ≤ ∑ i, β i ^ 2 := W_nonneg
  rw [← hq] at hW
  have t' : |Var α μ (est β r c) - V α β μ r 0 1 - lead α β μ r| ≤
      |c0 α Λ (|K|)| * (∑ i, β i ^ 2) ^ 2 :=
    t.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  constructor
  · refine t'.trans ?_
    have e : |c0 α Λ (|K|)| * (∑ i, β i ^ 2) ^ 2 = |c0 α Λ (|K|)| * q ^ 2 * rho α β μ ^ 4 := by
      rw [hW]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right p2) (by positivity)
  · intro b hb
    have hWb := W_le hβ hb
    have hb0 := hW0.trans hWb
    have l := lead_le h0 h1 hβ hB hK0 hb (absK hK)
    have l' : |lead α β μ r| ≤ |cL α Λ (|K|)| * b * ∑ i, β i ^ 2 :=
      l.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hb0) hW0)
    have s := abs_add_le (Var α μ (est β r c) - V α β μ r 0 1 - lead α β μ r) (lead α β μ r)
    rw [sub_add_cancel] at s
    have m1 : (∑ i, β i ^ 2) ^ 2 ≤ b * ∑ i, β i ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hWb hW0
    have m2 := mul_le_mul_of_nonneg_left m1 (abs_nonneg (c0 α Λ |K|))
    have e : (|cL α Λ (|K|)| + |c0 α Λ (|K|)|) * q * b * rho α β μ ^ 2 =
        |cL α Λ (|K|)| * b * (∑ i, β i ^ 2) + |c0 α Λ (|K|)| * (b * ∑ i, β i ^ 2) := by
      rw [hW]; ring
    have p3 : 0 ≤ |c0 α Λ (|K|)| * q ^ 2 * (b * rho α β μ ^ 2) := by positivity
    calc _ ≤ (|cL α Λ (|K|)| + |c0 α Λ (|K|)|) * q * b * rho α β μ ^ 2 := by rw [e]; linarith
      _ ≤ _ := by linarith

theorem ans3 : Question3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, no_rho4⟩
  · intro α Λ h0 h1 a b
    exact ⟨_, fun N Ω _ μ _ β r c hβ hB => rate1 h0 h1 hβ hB a b⟩
  · intro α Λ K h0 h1 a b
    exact ⟨_, fun N Ω _ μ _ β r c hβ hB hK => rate2 h0 h1 hβ hB a b hK⟩
  · intro α Λ K h0 h1
    obtain ⟨C, -, hC⟩ := first_order α Λ K h0 h1
    exact ⟨C, hC⟩
  · intro α Λ K h0 h1
    obtain ⟨C, hC0, hC⟩ := first_order α Λ K h0 h1
    have h1' : 0 < 1 - α := by linarith
    refine ⟨C * (α / (1 - α)), ?_⟩
    intro N Ω _ μ _ r c hN hB hK
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hβ := uniform_weights hN
    have hr := rho_sq (μ := μ) h0 h1 hβ
    rw [W_uniform hN] at hr
    have hK' : ∑ i, ∑ j ∈ Finset.univ.erase i, 1 / (N : ℝ) * (1 / (N : ℝ)) * |cov μ r i j| ≤
        K * ∑ _i : Fin N, ((1 / (N : ℝ)) ^ 2 : ℝ) := by
      rw [W_uniform hN]
      simp only [← Finset.mul_sum]
      calc _ ≤ 1 / (N : ℝ) * (1 / (N : ℝ)) * (K * N) :=
            mul_le_mul_of_nonneg_left hK (by positivity)
        _ = _ := by field_simp
    constructor
    · refine ((hC N Ω μ _ r c hβ hB hK').2 (1 / N) fun _ => le_rfl).trans (le_of_eq ?_)
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hr]
      field_simp
    · rw [hr]; field_simp
  · intro α a h0 h1 N β hβ
    exact const_field h0 h1 hβ a

end last

end OMA.WA

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_23504_c2.main := by
  refine ⟨?_, OMA.WA.ans1, OMA.WA.ans2, OMA.WA.ans3⟩
  intro N Ω _ μ _ α β r h0 h1 hβ hr
  exact ⟨OMA.WA.prob_sum α, OMA.WA.mS_eq hβ, OMA.WA.mR_eq hr, OMA.WA.rho_sq h0 h1 hβ⟩
