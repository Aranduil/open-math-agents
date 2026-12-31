import OMAReductions.R_arxiv_2501_12623_R1_H2_R2
import Mathlib


namespace DworkProof

open scoped Classical BigOperators

noncomputable section

/-! ### Section 1: Spectral representations and formal zeta series -/

def HasSpec (N : ℕ → ℚ) : Prop :=
  ∃ A B : Multiset (AlgebraicClosure ℚ), 0 ∉ A ∧ 0 ∉ B ∧
    ∀ m : ℕ, algebraMap ℚ (AlgebraicClosure ℚ) (N m) =
      (A.map (fun a => a ^ (m + 1))).sum - (B.map (fun b => b ^ (m + 1))).sum

lemma hasSpec_zero : HasSpec (fun _ => 0) :=
  ⟨0, 0, by simp, by simp, fun _ => by simp⟩

lemma hasSpec_add {N₁ N₂ : ℕ → ℚ} (h₁ : HasSpec N₁) (h₂ : HasSpec N₂) :
    HasSpec (fun m => N₁ m + N₂ m) := by
  obtain ⟨A₁, B₁, hA₁, hB₁, eq₁⟩ := h₁
  obtain ⟨A₂, B₂, hA₂, hB₂, eq₂⟩ := h₂
  refine ⟨A₁ + A₂, B₁ + B₂, by simp [hA₁, hA₂], by simp [hB₁, hB₂], fun m => ?_⟩
  rw [map_add, eq₁ m, eq₂ m, Multiset.map_add, Multiset.map_add,
    Multiset.sum_add, Multiset.sum_add]
  ring

lemma hasSpec_sum {ι : Type*} (s : Finset ι) (N : ι → ℕ → ℚ)
    (h : ∀ i ∈ s, HasSpec (N i)) :
    HasSpec (fun m => ∑ i ∈ s, N i m) := by
  induction s using Finset.induction_on with
  | empty => simpa using hasSpec_zero
  | @insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have eq : (fun m => ∑ i ∈ insert a s, N i m) = (fun m => N a m + ∑ i ∈ s, N i m) := by
      ext m; exact Finset.sum_insert ha
    rw [eq]
    exact hasSpec_add h1 h2

lemma hasSpec_scale {N : ℕ → ℚ} {c : ℚ} (hc : c ≠ 0)
    (h : HasSpec (fun m => c ^ (m + 1) * N m)) : HasSpec N := by
  obtain ⟨A, B, hA, hB, eq⟩ := h
  let c' : AlgebraicClosure ℚ := algebraMap ℚ (AlgebraicClosure ℚ) c
  have hc' : c' ≠ 0 := (map_ne_zero (algebraMap ℚ (AlgebraicClosure ℚ))).mpr hc
  refine ⟨A.map (fun a => c'⁻¹ * a), B.map (fun b => c'⁻¹ * b), ?_, ?_, fun m => ?_⟩
  · simp only [Multiset.mem_map, not_exists, not_and]
    intro a ha hab
    rcases mul_eq_zero.mp hab with h1 | h2
    · exact inv_ne_zero hc' h1
    · exact hA (h2 ▸ ha)
  · simp only [Multiset.mem_map, not_exists, not_and]
    intro b hb hbb
    rcases mul_eq_zero.mp hbb with h1 | h2
    · exact inv_ne_zero hc' h1
    · exact hB (h2 ▸ hb)
  · have hm := eq m
    rw [map_mul, map_pow] at hm
    have hpow : c' ^ (m + 1) ≠ 0 := pow_ne_zero _ hc'
    have hA' : ((A.map (fun a => c'⁻¹ * a)).map (fun a => a ^ (m + 1))).sum =
        (c' ^ (m + 1))⁻¹ * (A.map (fun a => a ^ (m + 1))).sum := by
      rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
      congr 1; ext a; simp [mul_pow, inv_pow]
    have hB' : ((B.map (fun b => c'⁻¹ * b)).map (fun b => b ^ (m + 1))).sum =
        (c' ^ (m + 1))⁻¹ * (B.map (fun b => b ^ (m + 1))).sum := by
      rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
      congr 1; ext b; simp [mul_pow, inv_pow]
    rw [hA', hB', ← mul_sub, ← hm]
    change algebraMap ℚ (AlgebraicClosure ℚ) (N m) =
      (c' ^ (m + 1))⁻¹ * (c' ^ (m + 1) * algebraMap ℚ (AlgebraicClosure ℚ) (N m))
    rw [← mul_assoc, inv_mul_cancel₀ hpow, one_mul]

/-- Recursive Newton-Girard coefficients of `exp(∑_{m ≥ 0} N(m) / (m+1) * T^(m+1))`. -/
def zetaCoeff {R : Type*} [Field R] [CharZero R] (N : ℕ → R) : ℕ → R
  | 0 => 1
  | n + 1 =>
    (∑ j : Fin (n + 1), N j.val * zetaCoeff N (n - j.val)) / ((n + 1 : ℕ) : R)

def zetaSeries {R : Type*} [Field R] [CharZero R] (N : ℕ → R) : PowerSeries R :=
  PowerSeries.mk (zetaCoeff N)

lemma zetaCoeff_zero {R : Type*} [Field R] [CharZero R] (N : ℕ → R) :
    zetaCoeff N 0 = 1 := by simp [zetaCoeff]

lemma coeff_zetaSeries {R : Type*} [Field R] [CharZero R] (N : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (zetaSeries N) = zetaCoeff N n :=
  PowerSeries.coeff_mk n _

lemma zetaSeries_constantCoeff {R : Type*} [Field R] [CharZero R] (N : ℕ → R) :
    PowerSeries.constantCoeff (zetaSeries N) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zetaSeries, zetaCoeff_zero]

lemma zetaCoeff_congr {R : Type*} [Field R] [CharZero R] {N₁ N₂ : ℕ → R} {M : ℕ}
    (h : ∀ m < M, N₁ m = N₂ m) : ∀ n ≤ M, zetaCoeff N₁ n = zetaCoeff N₂ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero => simp [zetaCoeff]
    | succ k =>
      simp only [zetaCoeff]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [h j.val (by omega), ih (k - j.val) (by omega) (by omega)]

lemma zetaSeries_deriv {R : Type*} [Field R] [CharZero R] (N : ℕ → R) :
    PowerSeries.derivative R (zetaSeries N) = zetaSeries N * PowerSeries.mk N := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_zetaSeries, zetaCoeff]
  have hne : ((n : R) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ hne]
  rw [PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun a b =>
    PowerSeries.coeff a (zetaSeries N) * PowerSeries.coeff b (PowerSeries.mk N))]
  rw [Fin.sum_univ_eq_sum_range (fun j => N j * zetaCoeff N (n - j)) (n + 1)]
  rw [← Finset.sum_range_reflect (fun j => N j * zetaCoeff N (n - j)) (n + 1)]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [coeff_zetaSeries, PowerSeries.coeff_mk, mul_comm]
  have h1 : n + 1 - 1 - k = n - k := by omega
  have h2 : n - (n - k) = k := by omega
  rw [h1, h2]

lemma powerSeries_ode_unique {R : Type*} [Field R] [CharZero R]
    {f g h : PowerSeries R}
    (h0 : PowerSeries.coeff 0 f = PowerSeries.coeff 0 g)
    (hf : PowerSeries.derivative R f = f * h)
    (hg : PowerSeries.derivative R g = g * h) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h0
    | succ k =>
      have hf' := congrArg (PowerSeries.coeff k) hf
      have hg' := congrArg (PowerSeries.coeff k) hg
      rw [PowerSeries.coeff_derivative] at hf' hg'
      have hmul : PowerSeries.coeff k (f * h) = PowerSeries.coeff k (g * h) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun a b =>
          PowerSeries.coeff a f * PowerSeries.coeff b h),
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun a b =>
          PowerSeries.coeff a g * PowerSeries.coeff b h)]
        apply Finset.sum_congr rfl
        intro j hj
        have hlt : j < k + 1 := Finset.mem_range.mp hj
        rw [ih j hlt]
      have hne : ((k : R) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      exact mul_right_cancel₀ hne (hf'.trans (hmul.trans hg'.symm))

lemma zetaSeries_add {R : Type*} [Field R] [CharZero R] (N₁ N₂ : ℕ → R) :
    zetaSeries (fun m => N₁ m + N₂ m) = zetaSeries N₁ * zetaSeries N₂ := by
  apply powerSeries_ode_unique (h := PowerSeries.mk (fun m => N₁ m + N₂ m))
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, zetaSeries_constantCoeff,
      mul_one]
  · exact zetaSeries_deriv _
  · rw [Derivation.leibniz, zetaSeries_deriv, zetaSeries_deriv]
    have hmk : PowerSeries.mk (fun m => N₁ m + N₂ m) =
        PowerSeries.mk N₁ + PowerSeries.mk N₂ := by
      ext n; simp
    rw [hmk, smul_eq_mul, smul_eq_mul]
    ring

lemma zetaSeries_zero {R : Type*} [Field R] [CharZero R] :
    zetaSeries (fun _ : ℕ => (0 : R)) = 1 := by
  apply powerSeries_ode_unique (h := 0)
  · simp [coeff_zetaSeries, zetaCoeff_zero]
  · rw [zetaSeries_deriv]
    have h0 : PowerSeries.mk (fun _ : ℕ => (0 : R)) = 0 := by ext n; simp
    rw [h0, mul_zero]
  · rw [PowerSeries.derivative_one, mul_zero]

lemma zetaSeries_neg_mul {R : Type*} [Field R] [CharZero R] (N : ℕ → R) :
    zetaSeries N * zetaSeries (fun m => -N m) = 1 := by
  rw [← zetaSeries_add]
  have h : (fun m => N m + -N m) = (fun _ => (0 : R)) := by ext m; ring
  rw [h, zetaSeries_zero]

lemma zetaSeries_sum {R ι : Type*} [Field R] [CharZero R] (s : Finset ι) (N : ι → ℕ → R) :
    zetaSeries (fun m => ∑ i ∈ s, N i m) = ∏ i ∈ s, zetaSeries (N i) := by
  induction s using Finset.induction_on with
  | empty => simpa using zetaSeries_zero
  | @insert a s ha ih =>
    have h1 : (fun m => ∑ i ∈ insert a s, N i m) = (fun m => N a m + ∑ i ∈ s, N i m) := by
      ext m; exact Finset.sum_insert ha
    rw [h1, zetaSeries_add, ih, Finset.prod_insert ha]

lemma zetaSeries_nsmul {R : Type*} [Field R] [CharZero R] (k : ℕ) (N : ℕ → R) :
    zetaSeries (fun m => (k : R) * N m) = zetaSeries N ^ k := by
  induction k with
  | zero => simpa using zetaSeries_zero
  | succ k ih =>
    have h1 : (fun m => ((k + 1 : ℕ) : R) * N m) = (fun m => (k : R) * N m + N m) := by
      ext m; push_cast; ring
    rw [h1, zetaSeries_add, ih, pow_succ]

lemma zetaSeries_map {R S : Type*} [Field R] [CharZero R] [Field S] [CharZero S]
    (φ : R →+* S) (N : ℕ → R) :
    PowerSeries.map φ (zetaSeries N) = zetaSeries (fun m => φ (N m)) := by
  ext n
  rw [PowerSeries.coeff_map, coeff_zetaSeries, coeff_zetaSeries]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [zetaCoeff]
    | succ k =>
      simp only [zetaCoeff, map_div₀, map_sum, map_mul, map_natCast]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [ih (k - j.val) (by omega)]

lemma zetaSeries_geom {R : Type*} [Field R] [CharZero R] (c : R) :
    (1 - PowerSeries.C c * PowerSeries.X) * zetaSeries (fun m => c ^ (m + 1)) = 1 := by
  have hcoeff : zetaSeries (fun m => c ^ (m + 1)) = PowerSeries.mk (fun n => c ^ n) := by
    apply powerSeries_ode_unique (h := PowerSeries.mk (fun m => c ^ (m + 1)))
    · simp [coeff_zetaSeries, zetaCoeff_zero]
    · exact zetaSeries_deriv _
    · ext n
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun a b =>
        PowerSeries.coeff a (PowerSeries.mk fun k => c ^ k) *
        PowerSeries.coeff b (PowerSeries.mk fun m => c ^ (m + 1)))]
      have hterm : ∀ j ∈ Finset.range (n + 1),
          PowerSeries.coeff j (PowerSeries.mk (fun k => c ^ k)) *
            PowerSeries.coeff (n - j) (PowerSeries.mk (fun m => c ^ (m + 1))) = c ^ (n + 1) := by
        intro j hj
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← pow_add]
        have hj' := Finset.mem_range.mp hj
        congr 1; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      push_cast; rfl
  rw [hcoeff]
  ext n
  cases n with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_sub, map_one,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, mul_zero, sub_zero, one_mul,
      PowerSeries.constantCoeff_mk, pow_zero]
  | succ k =>
    rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, pow_succ', sub_self, PowerSeries.coeff_one,
      if_neg (Nat.succ_ne_zero k)]

lemma zetaSeries_neg_geom {R : Type*} [Field R] [CharZero R] (c : R) :
    zetaSeries (fun m => -(c ^ (m + 1))) = 1 - PowerSeries.C c * PowerSeries.X := by
  have h1 := zetaSeries_geom c
  have h2 := zetaSeries_neg_mul (fun m => c ^ (m + 1))
  have h3 : (1 - PowerSeries.C c * PowerSeries.X) =
      (1 - PowerSeries.C c * PowerSeries.X) *
        (zetaSeries (fun m => c ^ (m + 1)) * zetaSeries (fun m => -(c ^ (m + 1)))) := by
    rw [h2, mul_one]
  rw [← mul_assoc, h1, one_mul] at h3
  exact h3.symm

lemma zetaSeries_periodic {R : Type*} [Field R] [CharZero R] {d : ℕ} (hd : 0 < d) :
    zetaSeries (fun m => if d ∣ m + 1 then (d : R) else 0) =
      PowerSeries.mk (fun n => if d ∣ n then (1 : R) else 0) := by
  apply powerSeries_ode_unique
    (h := PowerSeries.mk (fun m => if d ∣ m + 1 then (d : R) else 0))
  · simp [coeff_zetaSeries, zetaCoeff_zero]
  · exact zetaSeries_deriv _
  · ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun a b =>
      PowerSeries.coeff a (PowerSeries.mk fun k => if d ∣ k then (1 : R) else 0) *
      PowerSeries.coeff b (PowerSeries.mk fun m => if d ∣ m + 1 then (d : R) else 0))]
    by_cases hdiv : d ∣ n + 1
    · obtain ⟨q, hq⟩ := hdiv
      rw [if_pos ⟨q, hq⟩, one_mul]
      have hterm : ∀ j ∈ Finset.range (n + 1),
          PowerSeries.coeff j (PowerSeries.mk (fun k => if d ∣ k then (1 : R) else 0)) *
          PowerSeries.coeff (n - j) (PowerSeries.mk (fun m => if d ∣ m + 1 then (d : R) else 0)) =
          if d ∣ j then (d : R) else 0 := by
        intro j hj
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        have hj' := Finset.mem_range.mp hj
        by_cases hd1 : d ∣ j
        · have hd2 : d ∣ n - j + 1 := by
            obtain ⟨a, ha⟩ := hd1
            refine ⟨q - a, ?_⟩
            have hle : a ≤ q := by nlinarith
            zify [hle, show j ≤ n by omega] at hq ha ⊢
            linarith
          simp [hd1, hd2]
        · simp [hd1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.range (n + 1)).filter (fun j => d ∣ j)).card = q := by
        have hbij : ((Finset.range (n + 1)).filter (fun j => d ∣ j)) =
            (Finset.range q).image (fun t => d * t) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          constructor
          · rintro ⟨hjn, ⟨a, ha⟩⟩
            refine ⟨a, ?_, ha.symm⟩
            nlinarith
          · rintro ⟨t, ht, rfl⟩
            refine ⟨by nlinarith, ⟨t, rfl⟩⟩
        rw [hbij, Finset.card_image_of_injective]
        · exact Finset.card_range q
        · intro a b hab
          exact Nat.eq_of_mul_eq_mul_left hd hab
      rw [hcard]
      have hq' : (n : R) + 1 = (d : R) * (q : R) := by exact_mod_cast hq
      rw [hq', mul_comm]
    · rw [if_neg hdiv, zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      have hj' := Finset.mem_range.mp hj
      by_cases hd1 : d ∣ j
      · have hd2 : ¬ d ∣ n - j + 1 := by
          intro h2
          apply hdiv
          have : n + 1 = j + (n - j + 1) := by omega
          rw [this]
          exact dvd_add hd1 h2
        simp [hd2]
      · simp [hd1]

lemma zetaSeries_rescale {R : Type*} [Field R] [CharZero R] (c : R) (N : ℕ → R) :
    zetaSeries (fun m => c ^ (m + 1) * N m) = PowerSeries.rescale c (zetaSeries N) := by
  ext n
  rw [coeff_zetaSeries, PowerSeries.coeff_rescale, coeff_zetaSeries]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [zetaCoeff]
    | succ k =>
      simp only [zetaCoeff]
      have hne : ((k + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      rw [mul_div_assoc', Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [ih (k - j.val) (by omega)]
      have hexp : j.val + 1 + (k - j.val) = k + 1 := by omega
      calc
        c ^ (j.val + 1) * N j.val * (c ^ (k - j.val) * zetaCoeff N (k - j.val))
            = c ^ (j.val + 1 + (k - j.val)) * (N j.val * zetaCoeff N (k - j.val)) := by
              rw [pow_add]; ring
        _ = c ^ (k + 1) * (N j.val * zetaCoeff N (k - j.val)) := by rw [hexp]

lemma zetaCoeff_nonneg_le {N₁ N₂ : ℕ → ℚ}
    (h : ∀ m, 0 ≤ N₁ m ∧ N₁ m ≤ N₂ m) :
    ∀ n, 0 ≤ zetaCoeff N₁ n ∧ zetaCoeff N₁ n ≤ zetaCoeff N₂ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [zetaCoeff]
    | succ k =>
      simp only [zetaCoeff]
      have hpos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
      constructor
      · apply div_nonneg _ hpos.le
        apply Finset.sum_nonneg
        intro j _
        exact mul_nonneg (h j.val).1 (ih (k - j.val) (by omega)).1
      · apply div_le_div_of_nonneg_right _ hpos.le
        apply Finset.sum_le_sum
        intro j _
        have h1 := h j.val
        have h2 := ih (k - j.val) (by omega)
        exact mul_le_mul h1.2 h2.2 h2.1 (h1.1.trans h1.2)

lemma zetaCoeff_pow_eq (C : ℚ) (n : ℕ) :
    zetaCoeff (fun m => C ^ (m + 1)) n = C ^ n := by
  have h1 := zetaSeries_geom C
  have h2 : (1 - PowerSeries.C C * PowerSeries.X) * PowerSeries.mk (fun k => C ^ k) = 1 := by
    ext k
    cases k with
    | zero =>
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_sub, map_one,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, mul_zero, sub_zero, one_mul,
        PowerSeries.constantCoeff_mk, pow_zero]
    | succ j =>
      rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, pow_succ', sub_self, PowerSeries.coeff_one,
        if_neg (Nat.succ_ne_zero j)]
  have heq : zetaSeries (fun m => C ^ (m + 1)) = PowerSeries.mk (fun k => C ^ k) := by
    have := congrArg (fun x => zetaSeries (fun m => C ^ (m + 1)) * x) h2
    simp only [mul_one] at this
    rw [← mul_assoc, mul_comm (zetaSeries _), h1, one_mul] at this
    exact this.symm
  have hc := congrArg (PowerSeries.coeff n) heq
  simpa [coeff_zetaSeries] using hc

lemma zetaCoeff_le_pow {N : ℕ → ℚ} {C : ℚ}
    (h : ∀ m, 0 ≤ N m ∧ N m ≤ C ^ (m + 1)) (n : ℕ) :
    0 ≤ zetaCoeff N n ∧ zetaCoeff N n ≤ C ^ n := by
  have h' := zetaCoeff_nonneg_le h n
  rw [zetaCoeff_pow_eq] at h'
  exact h'

lemma zetaCoeff_nat_of_orbits {N : ℕ → ℚ} {a : ℕ → ℕ}
    (h : ∀ m, N m = ∑ d ∈ (m + 1).divisors, (d : ℚ) * (a d : ℚ)) (n : ℕ) :
    ∃ z : ℕ, zetaCoeff N n = (z : ℚ) := by
  let S := Finset.Icc 1 n
  let Ntrunc : ℕ → ℚ := fun m => ∑ d ∈ S, (a d : ℚ) * (if d ∣ m + 1 then (d : ℚ) else 0)
  have hagree : ∀ m < n, N m = Ntrunc m := by
    intro m hm
    rw [h m]
    unfold Ntrunc
    have hsub : (m + 1).divisors ⊆ S := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd.1 (Nat.succ_pos m),
        (Nat.le_of_dvd (Nat.succ_pos m) hd.1).trans hm⟩
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro d hd
      rw [if_pos (Nat.mem_divisors.mp hd).1, mul_comm]
    · intro d hdS hdnot
      have hdpos : 0 < d := (Finset.mem_Icc.mp hdS).1
      have hnd : ¬ d ∣ m + 1 := fun hdvd =>
        hdnot (Nat.mem_divisors.mpr ⟨hdvd, Nat.succ_ne_zero m⟩)
      simp [hnd]
  rw [zetaCoeff_congr hagree n le_rfl, ← coeff_zetaSeries]
  rw [zetaSeries_sum]
  have hprod : (∏ d ∈ S, zetaSeries (fun m => (a d : ℚ) * (if d ∣ m + 1 then (d : ℚ) else 0))) =
      PowerSeries.map (Nat.castRingHom ℚ)
        (∏ d ∈ S, (PowerSeries.mk (fun k => if d ∣ k then (1 : ℕ) else 0)) ^ (a d)) := by
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro d hd
    have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
    rw [zetaSeries_nsmul, zetaSeries_periodic hdpos, map_pow]
    congr 1
    ext k
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs <;> simp
  rw [hprod, PowerSeries.coeff_map]
  exact ⟨_, rfl⟩

/-- Factorization of a polynomial with constant term 1 over an algebraically closed field. -/
lemma poly_eq_prod_one_sub {L : Type*} [Field L] [IsAlgClosed L]
    (P : Polynomial L) (hP0 : P.coeff 0 = 1) :
    0 ∉ P.roots.map (·⁻¹) ∧
    (P : PowerSeries L) =
      (P.roots.map (fun r => (1 - PowerSeries.C r⁻¹ * PowerSeries.X : PowerSeries L))).prod := by
  have hPne : P ≠ 0 := by
    intro h; rw [h, Polynomial.coeff_zero] at hP0; exact zero_ne_one hP0
  have h0not : (0 : L) ∉ P.roots := by
    rw [Polynomial.mem_roots hPne, Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero, hP0]
    exact one_ne_zero
  constructor
  · simp only [Multiset.mem_map, not_exists, not_and]
    intro r hr hr0
    exact h0not (inv_eq_zero.mp hr0 ▸ hr)
  · have hsplit := (IsAlgClosed.splits P).eq_prod_roots
    have hev0 := congrArg (Polynomial.eval 0) hsplit
    rw [← Polynomial.coeff_zero_eq_eval_zero, hP0, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_multiset_prod] at hev0
    have hprod_ne : (P.roots.map (fun r => -r)).prod ≠ 0 := by
      intro h0
      rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
      obtain ⟨r, hr, hr0⟩ := h0
      exact h0not (neg_eq_zero.mp hr0 ▸ hr)
    have hev0' : (1 : L) = P.leadingCoeff * (P.roots.map (fun r => -r)).prod := by
      simpa [Multiset.map_map, Function.comp_def] using hev0
    have hpoly : P = (P.roots.map (fun r => (1 - Polynomial.C r⁻¹ * Polynomial.X : Polynomial L))).prod := by
      have hmul : P * Polynomial.C (P.roots.map (fun r => -r)).prod =
          (P.roots.map (fun r => (1 - Polynomial.C r⁻¹ * Polynomial.X : Polynomial L))).prod *
            Polynomial.C (P.roots.map (fun r => -r)).prod := by
        conv_lhs => arg 1; rw [hsplit]
        rw [mul_assoc, mul_comm (P.roots.map _).prod, ← mul_assoc, ← Polynomial.C_mul, ← hev0',
          Polynomial.C_1, one_mul]
        have hstep : (P.roots.map (fun r => (1 - Polynomial.C r⁻¹ * Polynomial.X : Polynomial L))).prod *
            Polynomial.C (P.roots.map (fun r => -r)).prod =
            (P.roots.map (fun r => (1 - Polynomial.C r⁻¹ * Polynomial.X) * Polynomial.C (-r))).prod := by
          rw [Polynomial.C_eq_algebraMap, map_multiset_prod, Multiset.map_map, ← Multiset.prod_map_mul]
          congr 1
        rw [hstep]
        congr 1
        apply Multiset.map_congr rfl
        intro r hr
        have hr0 : r ≠ 0 := fun h => h0not (h ▸ hr)
        rw [sub_mul, one_mul, mul_assoc, mul_comm Polynomial.X, ← mul_assoc, ← Polynomial.C_mul]
        simp [inv_mul_cancel₀ hr0, sub_eq_add_neg, add_comm]
      exact mul_right_cancel₀ (Polynomial.C_ne_zero.mpr hprod_ne) hmul
    have hcoe : (P : PowerSeries L) = Polynomial.coeToPowerSeries.ringHom
        ((P.roots.map (fun r => (1 - Polynomial.C r⁻¹ * Polynomial.X : Polynomial L))).prod) :=
      congrArg Polynomial.coeToPowerSeries.ringHom hpoly
    rw [hcoe, map_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro r _
    simp [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X]

/-- Rationality of `zetaSeries N` implies `HasSpec N`. -/
lemma hasSpec_of_rational {N : ℕ → ℚ}
    (P Q : Polynomial ℚ) (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1)
    (heq : (Q : PowerSeries ℚ) * zetaSeries N = (P : PowerSeries ℚ)) :
    HasSpec N := by
  let L := AlgebraicClosure ℚ
  let ι : ℚ →+* L := algebraMap ℚ L
  have hP0' : (P.map ι).coeff 0 = 1 := by simp [hP0]
  have hQ0' : (Q.map ι).coeff 0 = 1 := by simp [hQ0]
  obtain ⟨hB0, hPprod⟩ := poly_eq_prod_one_sub (P.map ι) hP0'
  obtain ⟨hA0, hQprod⟩ := poly_eq_prod_one_sub (Q.map ι) hQ0'
  let A : Multiset L := (Q.map ι).roots.map (·⁻¹)
  let B : Multiset L := (P.map ι).roots.map (·⁻¹)
  refine ⟨A, B, hA0, hB0, ?_⟩
  have hmap := congrArg (PowerSeries.map ι) heq
  rw [map_mul, zetaSeries_map] at hmap
  have hPcoe : PowerSeries.map ι (P : PowerSeries ℚ) = ((P.map ι : Polynomial L) : PowerSeries L) := by
    ext n; simp [PowerSeries.coeff_map, Polynomial.coeff_coe]
  have hQcoe : PowerSeries.map ι (Q : PowerSeries ℚ) = ((Q.map ι : Polynomial L) : PowerSeries L) := by
    ext n; simp [PowerSeries.coeff_map, Polynomial.coeff_coe]
  rw [hPcoe, hQcoe, hPprod, hQprod] at hmap
  have hprod_eq (M : Multiset L) :
      (M.map (fun c => (1 - PowerSeries.C c * PowerSeries.X : PowerSeries L))).prod =
        zetaSeries (fun m => -(M.map (fun c => c ^ (m + 1))).sum) := by
    induction M using Multiset.induction_on with
    | empty => simpa using zetaSeries_zero.symm
    | @cons c M ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih]
      rw [← zetaSeries_neg_geom c, ← zetaSeries_add]
      congr 1; ext m; ring
  have hP' : ((P.map ι).roots.map (fun r => (1 - PowerSeries.C r⁻¹ * PowerSeries.X : PowerSeries L))).prod =
      zetaSeries (fun m => -(B.map (fun b => b ^ (m + 1))).sum) := by
    rw [← hprod_eq B, Multiset.map_map]; rfl
  have hQ' : ((Q.map ι).roots.map (fun r => (1 - PowerSeries.C r⁻¹ * PowerSeries.X : PowerSeries L))).prod =
      zetaSeries (fun m => -(A.map (fun a => a ^ (m + 1))).sum) := by
    rw [← hprod_eq A, Multiset.map_map]; rfl
  rw [hP', hQ', ← zetaSeries_add] at hmap
  have hder := congrArg (PowerSeries.derivative L) hmap
  rw [zetaSeries_deriv, zetaSeries_deriv, hmap] at hder
  have hunit : IsUnit (zetaSeries (fun m => -(B.map (fun b => b ^ (m + 1))).sum)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, zetaSeries_constantCoeff]
    exact isUnit_one
  have hmk : PowerSeries.mk (fun m => -(A.map (fun a => a ^ (m + 1))).sum + ι (N m)) =
      PowerSeries.mk (fun m => -(B.map (fun b => b ^ (m + 1))).sum) :=
    hunit.mul_left_cancel hder
  intro m
  have hm := congrArg (PowerSeries.coeff m) hmk
  simp only [PowerSeries.coeff_mk] at hm
  linear_combination hm

/-! ### Section 2: Reduction to the torus and Frobenius orbits -/

private lemma eval₂_aeval_eq {F L σ τ : Type*} [CommSemiring F] [CommSemiring L]
    (φ : F →+* L) (v : τ → L) (g : σ → MvPolynomial τ F) (p : MvPolynomial σ F) :
    MvPolynomial.eval₂ φ v (MvPolynomial.aeval g p) =
      MvPolynomial.eval₂ φ (fun i => MvPolynomial.eval₂ φ v (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp => rw [map_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.aeval_X, MvPolynomial.eval₂_X, hp]

private def ringHomPow {R : Type*} [Semiring R] (f : R →+* R) : ℕ → R →+* R
  | 0 => RingHom.id R
  | n + 1 => f.comp (ringHomPow f n)

private lemma ringHomPow_apply {R : Type*} [Semiring R] (f : R →+* R) (n : ℕ) (x : R) :
    ringHomPow f n x = f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ringHomPow, RingHom.comp_apply, ih, Function.iterate_succ_apply']

lemma mem_rootSet_X_pow_sub_X {F : Type} [Field F] [Fintype F] (m : ℕ) (x : AlgebraicClosure F) :
    x ∈ ((Polynomial.X ^ (Fintype.card F ^ (m + 1)) - Polynomial.X : Polynomial F).rootSet
      (AlgebraicClosure F)) ↔ x ^ (Fintype.card F ^ (m + 1)) = x := by
  have hne : (Polynomial.X ^ (Fintype.card F ^ (m + 1)) - Polynomial.X : Polynomial F) ≠ 0 := by
    intro h0
    have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hdeg : 2 ≤ Fintype.card F ^ (m + 1) := by
      calc 2 ≤ Fintype.card F := hq
        _ = Fintype.card F ^ 1 := (pow_one _).symm
        _ ≤ Fintype.card F ^ (m + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos m)
    have hc := congrArg (fun p : Polynomial F => p.coeff (Fintype.card F ^ (m + 1))) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_zero] at hc
    simp only [↓reduceIte, if_neg (by omega : 1 ≠ Fintype.card F ^ (m + 1)), sub_zero] at hc
    exact one_ne_zero hc
  rw [Polynomial.mem_rootSet_of_ne hne]
  simp only [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_X, sub_eq_zero]

def torusCount {F : Type} [Field F] [Fintype F] {k : ℕ} (f : MvPolynomial (Fin k) F) (m : ℕ) : ℕ :=
  let R := (Polynomial.X ^ (Fintype.card F ^ (m + 1)) - Polynomial.X : Polynomial F)
  (Finset.univ.filter fun x : Fin k → ↥(R.rootSet (AlgebraicClosure F)) =>
    (∀ i, (x i).val ≠ 0) ∧
    MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) (fun i => (x i).val) f ≠ 0).card

/-- Express the affine point count as a sum of torus counts over coordinate supports. -/
lemma affine_eq_sum_torus {F : Type} [Field F] [Fintype F] {n : ℕ}
    (p : MvPolynomial (Fin n) F) (m : ℕ) :
    let R := (Polynomial.X ^ (Fintype.card F ^ (m + 1)) - Polynomial.X : Polynomial F)
    (∑ x : Fin n → ↥(R.rootSet (AlgebraicClosure F)),
      if MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) (fun i => (x i).val) p ≠ 0
      then (1 : ℚ) else 0) =
    ∑ S : Finset (Fin n),
      let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      let fS : MvPolynomial (Fin S.card) F :=
        MvPolynomial.aeval (fun i : Fin n =>
          if h : i ∈ S then MvPolynomial.X (e.symm ⟨i, h⟩) else 0) p
      (torusCount fS m : ℚ) := by
  intro R
  let Ω := ↥(R.rootSet (AlgebraicClosure F))
  have h0mem : (0 : AlgebraicClosure F) ∈ R.rootSet (AlgebraicClosure F) := by
    rw [mem_rootSet_X_pow_sub_X]
    exact zero_pow (pow_ne_zero _ Fintype.card_ne_zero)
  let zeroΩ : Ω := ⟨0, h0mem⟩
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← Nat.cast_sum]
  congr 1
  let supp : (Fin n → Ω) → Finset (Fin n) := fun x => Finset.univ.filter (fun i => (x i).val ≠ 0)
  rw [Finset.card_eq_sum_card_fiberwise (f := supp) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro S _
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let fS : MvPolynomial (Fin S.card) F :=
    MvPolynomial.aeval (fun i : Fin n =>
      if h : i ∈ S then MvPolynomial.X (e.symm ⟨i, h⟩) else 0) p
  change _ = torusCount fS m
  unfold torusCount
  refine Finset.card_bij (fun x _ j => x (e j).val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨hpeval, hsupp⟩ := hx
    have hnz : ∀ j : Fin S.card, (x (e j).val).val ≠ 0 := by
      intro j
      have hj : (e j).val ∈ S := (e j).property
      have hj' : (e j).val ∈ supp x := hsupp.symm ▸ hj
      exact (Finset.mem_filter.mp hj').2
    refine ⟨hnz, ?_⟩
    have hev : MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F))
        (fun j => (x (e j).val).val) fS =
        MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) (fun i => (x i).val) p := by
      dsimp only [fS]
      rw [eval₂_aeval_eq]
      congr 1; funext i
      by_cases hi : i ∈ S
      · simp [hi]
      · rw [dif_neg hi, MvPolynomial.eval₂_zero]
        by_contra hne
        have : i ∈ supp x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne⟩
        exact hi (hsupp ▸ this)
    rwa [hev]
  · intro x₁ hx₁ x₂ hx₂ heq
    have hs₁ : supp x₁ = S := (Finset.mem_filter.mp hx₁).2
    have hs₂ : supp x₂ = S := (Finset.mem_filter.mp hx₂).2
    funext i
    by_cases hi : i ∈ S
    · have h := congrFun heq (e.symm ⟨i, hi⟩)
      simpa using h
    · have h1 : (x₁ i).val = 0 := by
        by_contra hne; exact hi (hs₁ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      have h2 : (x₂ i).val = 0 := by
        by_contra hne; exact hi (hs₂ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      exact Subtype.ext (h1.trans h2.symm)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    let x : Fin n → Ω := fun i => if h : i ∈ S then y (e.symm ⟨i, h⟩) else zeroΩ
    refine ⟨x, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsupp : supp x = S := by
        ext i
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, x]
        by_cases hi : i ∈ S
        · simp [hi, hy.1]
        · simp [hi, zeroΩ]
      have hev : MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) (fun i => (x i).val) p =
          MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) (fun j => (y j).val) fS := by
        dsimp only [fS]
        rw [eval₂_aeval_eq]
        congr 1; funext i
        by_cases hi : i ∈ S
        · simp [hi, x]
        · simp [hi, x, zeroΩ]
      exact ⟨hev ▸ hy.2, hsupp⟩
    · funext j
      simp [x, (e j).property]

/-- Frobenius orbit decomposition of `torusCount`: `torusCount f m = ∑_{d ∣ m+1} d * a_d`. -/
lemma torusCount_orbit_decomp {F : Type} [Field F] [Fintype F] {k : ℕ}
    (f : MvPolynomial (Fin k) F) :
    ∃ a : ℕ → ℕ, ∀ m : ℕ,
      (torusCount f m : ℚ) = ∑ d ∈ (m + 1).divisors, (d : ℚ) * (a d : ℚ) := by
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  -- For any d ≥ 1, define the set of points in V* with exact Frobenius period d.
  let P (d : ℕ) : Finset (Fin k → ↥((Polynomial.X ^ (q ^ d) - Polynomial.X : Polynomial F).rootSet
      (AlgebraicClosure F))) :=
    Finset.univ.filter fun x =>
      (∀ i, (x i).val ≠ 0) ∧
      MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) (fun i => (x i).val) f ≠ 0 ∧
      ∀ e : ℕ, 0 < e → e < d → ¬ (∀ i, (x i).val ^ (q ^ e) = (x i).val)
  -- Helper: Frobenius preserves membership in `P d` and has exact order `d` on `P d`.
  have hchar : ∀ (a : AlgebraicClosure F), (a ^ q) ^ q = a ^ (q ^ 2) := fun a => by
    rw [← pow_mul, sq]
  have hpow_iter : ∀ (r : ℕ) (a : AlgebraicClosure F),
      (fun z : AlgebraicClosure F => z ^ q)^[r] a = a ^ (q ^ r) := by
    intro r
    induction r with
    | zero => intro a; simp
    | succ r ih =>
      intro a
      rw [Function.iterate_succ_apply', ih, ← pow_mul, pow_succ]
  have hdiv_iff : ∀ {d m : ℕ} (x : Fin k → AlgebraicClosure F),
      0 < d → (∀ i, x i ^ (q ^ d) = x i) →
      (∀ e, 0 < e → e < d → ¬ ∀ i, x i ^ (q ^ e) = x i) →
      ((∀ i, x i ^ (q ^ m) = x i) ↔ d ∣ m) := by
    intro d m x hd hxd hmin
    have hmul : ∀ t, ∀ i, x i ^ (q ^ (d * t)) = x i := by
      intro t
      induction t with
      | zero => intro i; simp
      | succ t ih =>
        intro i
        rw [Nat.mul_succ, pow_add, pow_mul, ih i, hxd i]
    constructor
    · intro hxm
      have hrem : ∀ i, x i ^ (q ^ (m % d)) = x i := by
        intro i
        have hdiv := Nat.div_add_mod m d
        have h1 := hxm i
        rw [← hdiv, pow_add, pow_mul, hmul (m / d) i] at h1
        exact h1
      by_contra hnd
      have hpos : 0 < m % d := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
      exact hmin (m % d) hpos (Nat.mod_lt m hd) hrem
    · rintro ⟨t, rfl⟩
      exact hmul t
  -- Show d ∣ (P d).card for every d ≥ 1 via free ZMod d action (Frobenius orbits).
  have hdvd_card : ∀ d : ℕ, 0 < d → d ∣ (P d).card := by
    intro d hd
    let Ωd := ↥((Polynomial.X ^ (q ^ d) - Polynomial.X : Polynomial F).rootSet (AlgebraicClosure F))
    have hmem_d (z : AlgebraicClosure F) :
        z ∈ (Polynomial.X ^ (q ^ d) - Polynomial.X : Polynomial F).rootSet (AlgebraicClosure F) ↔
          z ^ (q ^ d) = z := by
      have h := mem_rootSet_X_pow_sub_X (F := F) (d - 1) z
      simpa [q, Nat.sub_add_cancel hd] using h
    have hφ_mem : ∀ z : Ωd, z.val ^ q ∈ (Polynomial.X ^ (q ^ d) - Polynomial.X : Polynomial F).rootSet
        (AlgebraicClosure F) := by
      intro z
      have hz : z.val ^ (q ^ d) = z.val := (hmem_d z.val).mp z.property
      rw [hmem_d]
      rw [← pow_mul, mul_comm q, pow_mul, hz]
    let φ : (Fin k → Ωd) → (Fin k → Ωd) := fun x i => ⟨(x i).val ^ q, hφ_mem (x i)⟩
    have hφ_iter (r : ℕ) (x : Fin k → Ωd) (i : Fin k) :
        ((φ^[r] x) i).val = (x i).val ^ (q ^ r) := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Function.iterate_succ_apply']
        change ((φ^[r] x) i).val ^ q = _
        rw [ih, ← pow_mul, pow_succ]
    have hφ_pres : ∀ x ∈ P d, φ x ∈ P d := by
      intro x hx
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨hnz, hfev, hmin⟩ := hx
      refine ⟨fun i => pow_ne_zero q (hnz i), ?_, ?_⟩
      · have hq_ring : ∀ a : F, (algebraMap F (AlgebraicClosure F) a) ^ q =
            algebraMap F (AlgebraicClosure F) a := by
          intro a
          rw [← map_pow, FiniteField.pow_card]
        have hfrob : MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F))
            (fun i => (x i).val ^ q) f =
            (MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F))
              (fun i => (x i).val) f) ^ q := by
          let pr := ringChar F
          have : Fact pr.Prime := ⟨CharP.char_is_prime F pr⟩
          obtain ⟨a, _, hqeq⟩ := FiniteField.card F pr
          have : CharP (AlgebraicClosure F) pr :=
            (RingHom.charP_iff_charP (algebraMap F (AlgebraicClosure F)) pr).mp
              (ringChar.charP F)
          have hpow_hom : ∀ z : AlgebraicClosure F,
              (frobenius (AlgebraicClosure F) pr)^[a] z = z ^ q := by
            intro z
            have h1 : ∀ t, (frobenius (AlgebraicClosure F) pr)^[t] z = z ^ (pr ^ t) := by
              intro t
              induction t with
              | zero => simp
              | succ t ih =>
                rw [Function.iterate_succ_apply', ih, frobenius_def, ← pow_mul, pow_succ]
            rw [h1 a, ← hqeq]
          let FqHom : AlgebraicClosure F →+* AlgebraicClosure F :=
            ringHomPow (frobenius (AlgebraicClosure F) pr) a
          have hFq : ∀ z, FqHom z = z ^ q := fun z => by
            rw [ringHomPow_apply, hpow_hom]
          rw [← hFq, MvPolynomial.hom_eval₂]
          have hhom : FqHom.comp (algebraMap F (AlgebraicClosure F)) =
              algebraMap F (AlgebraicClosure F) := by
            ext c; simp [hFq, hq_ring]
          rw [hhom]
          congr 1; funext i; exact (hFq _).symm
        change MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F))
          (fun i => (x i).val ^ q) f ≠ 0
        rw [hfrob]
        exact pow_ne_zero q hfev
      · intro e he hed hfix
        apply hmin e he hed
        intro i
        have h1 := hfix i
        change ((x i).val ^ q) ^ (q ^ e) = (x i).val ^ q at h1
        have h2 : ((x i).val ^ (q ^ e)) ^ q = (x i).val ^ q := by
          rw [← pow_mul, mul_comm, pow_mul]; exact h1
        let pr := ringChar F
        have : Fact pr.Prime := ⟨CharP.char_is_prime F pr⟩
        obtain ⟨a, _, hqeq⟩ := FiniteField.card F pr
        have : CharP (AlgebraicClosure F) pr :=
          (RingHom.charP_iff_charP (algebraMap F (AlgebraicClosure F)) pr).mp
            (ringChar.charP F)
        have hinj : Function.Injective (fun z : AlgebraicClosure F => z ^ q) := by
          have h1' : ∀ t (z : AlgebraicClosure F),
              (frobenius (AlgebraicClosure F) pr)^[t] z = z ^ (pr ^ t) := by
            intro t
            induction t with
            | zero => intro z; simp
            | succ t ih =>
              intro z; rw [Function.iterate_succ_apply', ih, frobenius_def, ← pow_mul, pow_succ]
          have hfun : (fun z : AlgebraicClosure F => z ^ q) =
              (frobenius (AlgebraicClosure F) pr)^[a] := by
            funext z; rw [h1' a z]; dsimp only [q]; rw [hqeq]
          rw [hfun]
          exact (frobenius_inj (AlgebraicClosure F) pr).iterate a
        exact hinj h2
    have hfix_d (w : Fin k → Ωd) : φ^[d] w = w := by
      funext i; apply Subtype.ext; rw [hφ_iter]
      exact (hmem_d (w i).val).mp (w i).property
    have horbit_card : ∀ x ∈ P d, ((Finset.range d).image (fun r => φ^[r] x)).card = d := by
      intro x hx
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range d
      · intro r₁ hr₁ r₂ hr₂ heq
        wlog hle : r₁ ≤ r₂ generalizing r₁ r₂
        · exact (this hr₂ hr₁ heq.symm (le_of_not_ge hle)).symm
        have hr₁' := Finset.mem_range.mp hr₁
        have hr₂' := Finset.mem_range.mp hr₂
        by_contra hne
        have hlt : r₁ < r₂ := lt_of_le_of_ne hle hne
        have hdiff_pos : 0 < r₂ - r₁ := by omega
        have hdiff_lt : r₂ - r₁ < d := by omega
        have hxd : φ^[d] x = x := hfix_d x
        have hfix : φ^[r₂ - r₁] x = x := by
          have h1 := congrArg (φ^[d - r₁]) heq
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : r₁ ≤ d), hxd] at h1
          rw [← Function.iterate_add_apply,
            show d - r₁ + r₂ = (r₂ - r₁) + d by omega, Function.iterate_add_apply, hxd] at h1
          exact h1.symm
        have hmin := (Finset.mem_filter.mp hx).2.2.2
        apply hmin (r₂ - r₁) hdiff_pos hdiff_lt
        intro i
        have := congrArg (fun y : Fin k → Ωd => (y i).val) hfix
        rwa [hφ_iter] at this
    have hdvd_inv : ∀ T : Finset (Fin k → Ωd), T ⊆ P d → (∀ x ∈ T, φ x ∈ T) → d ∣ T.card := by
      intro T
      induction T using Finset.strongInduction with
      | H T ih =>
        intro hTP hTinv
        by_cases hne : T.Nonempty
        · obtain ⟨x, hx⟩ := hne
          let orb := (Finset.range d).image (fun r => φ^[r] x)
          have hiter : ∀ r, φ^[r] x ∈ T := fun r => by
            induction r with
            | zero => simpa using hx
            | succ r ihr => rw [Function.iterate_succ_apply']; exact hTinv _ ihr
          have horb_sub : orb ⊆ T := by
            intro y hy
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy
            exact hiter r
          have hφ_inj_on : Set.InjOn φ (P d : Set (Fin k → Ωd)) := by
            intro u _ v _ huv
            have h1 := congrArg (φ^[d - 1]) huv
            have hsucc (w : Fin k → Ωd) : φ^[d - 1] (φ w) = w := by
              rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hd, hfix_d w]
            rw [hsucc u, hsucc v] at h1
            exact h1
          have hrem_inv : ∀ y ∈ T \ orb, φ y ∈ T \ orb := by
            intro y hy
            obtain ⟨hyT, hyno⟩ := Finset.mem_sdiff.mp hy
            refine Finset.mem_sdiff.mpr ⟨hTinv y hyT, fun hmem => hyno ?_⟩
            obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp hmem
            have hr' := Finset.mem_range.mp hr
            let r' := if r = 0 then d - 1 else r - 1
            have hr'_lt : r' < d := by dsimp [r']; split_ifs <;> omega
            have hy_pre : φ (φ^[r'] x) = φ y := by
              dsimp [r']
              split_ifs with hr0
              · rw [← Function.iterate_succ_apply' φ (d - 1) x, Nat.succ_eq_add_one,
                  Nat.sub_add_cancel hd, hfix_d x, ← hreq, hr0, Function.iterate_zero_apply]
              · rw [← Function.iterate_succ_apply' φ (r - 1) x, Nat.succ_eq_add_one,
                  Nat.sub_add_cancel (by omega : 1 ≤ r), hreq]
            have hpre_mem : φ^[r'] x ∈ orb :=
              Finset.mem_image.mpr ⟨r', Finset.mem_range.mpr hr'_lt, rfl⟩
            have hy_eq : φ^[r'] x = y :=
              hφ_inj_on (hTP (horb_sub hpre_mem)) (hTP hyT) hy_pre
            exact hy_eq ▸ hpre_mem
          have hlt : T \ orb ⊂ T :=
            Finset.sdiff_ssubset horb_sub ⟨x, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hd, rfl⟩⟩
          have hdvd_rem := ih (T \ orb) hlt (Finset.sdiff_subset.trans hTP) hrem_inv
          have hcard_eq : (T \ orb).card + orb.card = T.card := Finset.card_sdiff_add_card_eq_card horb_sub
          rw [← hcard_eq, horbit_card x (hTP hx)]
          exact dvd_add hdvd_rem (dvd_refl d)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          exact dvd_zero d
    exact hdvd_inv (P d) (Finset.Subset.refl _) hφ_pres
  -- Define `a d = (P d).card / d` for `d ≥ 1`, `0` for `d = 0`.
  refine ⟨fun d => if d = 0 then 0 else (P d).card / d, fun m => ?_⟩
  simp only [← Nat.cast_mul, ← Nat.cast_sum]
  congr 1
  -- Partition the torus points at level `m + 1` by their minimal positive period `d ∣ m + 1`.
  let R := (Polynomial.X ^ (q ^ (m + 1)) - Polynomial.X : Polynomial F)
  let Ω := ↥(R.rootSet (AlgebraicClosure F))
  let S := Finset.univ.filter fun x : Fin k → Ω =>
    (∀ i, (x i).val ≠ 0) ∧
    MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) (fun i => (x i).val) f ≠ 0
  change S.card = ∑ d ∈ (m + 1).divisors, d * (if d = 0 then 0 else (P d).card / d)
  let per : (Fin k → Ω) → ℕ := fun x =>
    Nat.find (⟨m + 1, Nat.succ_pos m, fun i => (mem_rootSet_X_pow_sub_X m (x i).val).mp (x i).property⟩ :
      ∃ d, 0 < d ∧ ∀ i, (x i).val ^ (q ^ d) = (x i).val)
  have hper_dvd : ∀ x ∈ S, per x ∈ (m + 1).divisors := by
    intro x _
    have hspec := Nat.find_spec (⟨m + 1, Nat.succ_pos m,
      fun i => (mem_rootSet_X_pow_sub_X m (x i).val).mp (x i).property⟩ :
      ∃ d, 0 < d ∧ ∀ i, (x i).val ^ (q ^ d) = (x i).val)
    have hmin : ∀ e, 0 < e → e < per x → ¬ ∀ i, (x i).val ^ (q ^ e) = (x i).val := by
      intro e he hlt hfix
      exact Nat.find_min _ hlt ⟨he, hfix⟩
    have hdvd := (hdiv_iff (fun i => (x i).val) hspec.1 hspec.2 hmin).mp
      (fun i => (mem_rootSet_X_pow_sub_X m (x i).val).mp (x i).property)
    exact Nat.mem_divisors.mpr ⟨hdvd, Nat.succ_ne_zero m⟩
  change S.card = _
  rw [Finset.card_eq_sum_card_fiberwise hper_dvd]
  apply Finset.sum_congr rfl
  intro d hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hd_dvd : d ∣ m + 1 := (Nat.mem_divisors.mp hd).1
  rw [if_neg hd_pos.ne', Nat.mul_div_cancel' (hdvd_card d hd_pos)]
  have hmem_d' (z : AlgebraicClosure F) :
      z ∈ (Polynomial.X ^ (q ^ d) - Polynomial.X : Polynomial F).rootSet (AlgebraicClosure F) ↔
        z ^ (q ^ d) = z := by
    have h := mem_rootSet_X_pow_sub_X (F := F) (d - 1) z
    simpa [q, Nat.sub_add_cancel hd_pos] using h
  refine Finset.card_bij (fun x hx i => ⟨(x i).val, ?_⟩) ?_ ?_ ?_
  · have hper_eq : per x = d := (Finset.mem_filter.mp hx).2
    have hspec := Nat.find_spec (⟨m + 1, Nat.succ_pos m,
      fun i => (mem_rootSet_X_pow_sub_X m (x i).val).mp (x i).property⟩ :
      ∃ e, 0 < e ∧ ∀ i, (x i).val ^ (q ^ e) = (x i).val)
    rw [hmem_d', ← hper_eq]
    exact hspec.2 i
  · intro x hx
    obtain ⟨hxS, hper_eq⟩ := Finset.mem_filter.mp hx
    obtain ⟨hnz, hfev⟩ := (Finset.mem_filter.mp hxS).2
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hnz, hfev, fun e he hed hfix => ?_⟩
    exact Nat.find_min _ (hper_eq.symm ▸ hed) ⟨he, hfix⟩
  · intro x₁ _ x₂ _ heq
    funext i; apply Subtype.ext
    exact congrArg (fun z : ↥((Polynomial.X ^ (q ^ d) - Polynomial.X : Polynomial F).rootSet
      (AlgebraicClosure F)) => z.val) (congrFun heq i)
  · intro y hy
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨hnz, hfev, hmin⟩ := hy
    have hyd : ∀ i, (y i).val ^ (q ^ d) = (y i).val := fun i => (hmem_d' (y i).val).mp (y i).property
    have hym : ∀ i, (y i).val ^ (q ^ (m + 1)) = (y i).val :=
      (hdiv_iff (fun i => (y i).val) hd_pos hyd hmin).mpr hd_dvd
    let x : Fin k → Ω := fun i => ⟨(y i).val, (mem_rootSet_X_pow_sub_X m (y i).val).mpr (hym i)⟩
    refine ⟨x, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz, hfev⟩, ?_⟩
      apply le_antisymm
      · exact Nat.find_min' _ ⟨hd_pos, hyd⟩
      · by_contra hlt
        have hlt' : per x < d := lt_of_not_ge hlt
        have hspec := Nat.find_spec (⟨m + 1, Nat.succ_pos m,
          fun i => (mem_rootSet_X_pow_sub_X m (x i).val).mp (x i).property⟩ :
          ∃ e, 0 < e ∧ ∀ i, (x i).val ^ (q ^ e) = (x i).val)
        exact hmin (per x) hspec.1 hlt' hspec.2
    · funext i; exact Subtype.ext rfl

lemma torusCount_le {F : Type} [Field F] [Fintype F] {k : ℕ}
    (f : MvPolynomial (Fin k) F) (m : ℕ) :
    torusCount f m ≤ Fintype.card F ^ (k * (m + 1)) := by
  let q := Fintype.card F
  let R := (Polynomial.X ^ (q ^ (m + 1)) - Polynomial.X : Polynomial F)
  have hcardR : Fintype.card ↥(R.rootSet (AlgebraicClosure F)) ≤ q ^ (m + 1) := by
    have hne : R ≠ 0 := by
      intro h0
      have hq : 2 ≤ q := Fintype.one_lt_card
      have hdeg : 2 ≤ q ^ (m + 1) := by
        calc 2 ≤ q := hq
          _ = q ^ 1 := (pow_one _).symm
          _ ≤ q ^ (m + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos m)
      have hc := congrArg (fun p : Polynomial F => p.coeff (q ^ (m + 1))) h0
      simp only [R, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_zero] at hc
      simp only [↓reduceIte, if_neg (by omega : 1 ≠ q ^ (m + 1)), sub_zero] at hc
      exact one_ne_zero hc
    have hdegR : R.natDegree ≤ q ^ (m + 1) := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_X_pow_le _
      · exact (Polynomial.natDegree_X_le).trans
          (Nat.one_le_pow _ _ Fintype.card_pos)
    have hroots : Fintype.card ↥(R.rootSet (AlgebraicClosure F)) =
        (R.map (algebraMap F (AlgebraicClosure F))).roots.toFinset.card := by
      have hset : (R.rootSet (AlgebraicClosure F)) =
          ((R.map (algebraMap F (AlgebraicClosure F))).roots.toFinset : Set (AlgebraicClosure F)) := by
        ext z
        simp [Polynomial.mem_rootSet_of_ne hne, Polynomial.mem_roots (Polynomial.map_ne_zero hne),
          Polynomial.aeval_def, Polynomial.eval_map]
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_coe_finset, ← hset]
      exact (Set.ncard_def _).symm
    rw [hroots]
    calc (R.map (algebraMap F (AlgebraicClosure F))).roots.toFinset.card
        ≤ (R.map (algebraMap F (AlgebraicClosure F))).roots.card := Multiset.toFinset_card_le _
      _ ≤ (R.map (algebraMap F (AlgebraicClosure F))).natDegree := Polynomial.card_roots' _
      _ ≤ R.natDegree := Polynomial.natDegree_map_le
      _ ≤ q ^ (m + 1) := hdegR
  unfold torusCount
  calc (Finset.univ.filter _).card
      ≤ (Finset.univ : Finset (Fin k → ↥(R.rootSet (AlgebraicClosure F)))).card :=
        Finset.card_filter_le _ _
    _ = (Fintype.card ↥(R.rootSet (AlgebraicClosure F))) ^ k := by simp
    _ ≤ (q ^ (m + 1)) ^ k := Nat.pow_le_pow_left hcardR k
    _ = q ^ (k * (m + 1)) := by rw [← pow_mul, mul_comm]

/-! ### Section 3: Kronecker Hankel theorem and abstract Borel-Dwork criterion -/

def hankelMatrix {R : Type*} (z : ℕ → R) (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => z (i.val + j.val)

/-- Determinant of a matrix that is zero above the anti-diagonal and constant `δ` on it. -/
lemma det_anti_lower {R : Type*} [CommRing R] {m : ℕ} (M : Matrix (Fin m) (Fin m) R)
    (δ : R) (hzero : ∀ i j : Fin m, i.val + j.val + 1 < m → M i j = 0)
    (hdiag : ∀ i j : Fin m, i.val + j.val + 1 = m → M i j = δ) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ M.det = (s : R) * δ ^ m := by
  let rev : Equiv.Perm (Fin m) :=
    { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
  have hterm : ∀ σ : Equiv.Perm (Fin m), σ ≠ rev →
      (∏ i : Fin m, M (σ i) i) = 0 := by
    intro σ hne
    suffices ∃ i : Fin m, (σ i).val + i.val + 1 < m by
      obtain ⟨i, hi⟩ := this
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hzero (σ i) i hi)
    by_contra! hall
    apply hne
    have hsum_eq : ∑ i : Fin m, ((σ i).val + i.val + 1) = ∑ _i : Fin m, m := by
      have h1 : ∑ i : Fin m, (σ i).val = ∑ i : Fin m, i.val :=
        Equiv.sum_comp σ (fun i : Fin m => i.val)
      have h2 : ∑ i : Fin m, (Fin.rev i).val = ∑ i : Fin m, i.val :=
        Equiv.sum_comp rev (fun i : Fin m => i.val)
      have h3 : ∑ i : Fin m, ((Fin.rev i).val + i.val + 1) = ∑ _i : Fin m, m := by
        apply Finset.sum_congr rfl; intro i _; simp [Fin.val_rev]; omega
      calc ∑ i : Fin m, ((σ i).val + i.val + 1)
          = (∑ i : Fin m, (σ i).val) + (∑ i : Fin m, i.val) + ∑ _i : Fin m, 1 := by
            simp [Finset.sum_add_distrib]
        _ = (∑ i : Fin m, (Fin.rev i).val) + (∑ i : Fin m, i.val) + ∑ _i : Fin m, 1 := by
            rw [h1, h2]
        _ = ∑ i : Fin m, ((Fin.rev i).val + i.val + 1) := by
            simp [Finset.sum_add_distrib]
        _ = ∑ _i : Fin m, m := h3
    have hpoint : ∀ i ∈ (Finset.univ : Finset (Fin m)), m = (σ i).val + i.val + 1 :=
      (Finset.sum_eq_sum_iff_of_le (fun i _ => hall i)).mp hsum_eq.symm
    ext i
    have hi := hpoint i (Finset.mem_univ i)
    simp only [rev, Equiv.coe_fn_mk, Fin.val_rev]
    omega
  rw [Matrix.det_apply, Finset.sum_eq_single rev]
  · refine ⟨(Equiv.Perm.sign rev : ℤ), ?_, ?_⟩
    · rcases Int.units_eq_one_or (Equiv.Perm.sign rev) with h | h <;> simp [h]
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
    calc ∏ i : Fin m, M (rev i) i = ∏ _i : Fin m, δ := by
          apply Finset.prod_congr rfl
          intro i _
          apply hdiag
          simp [rev, Fin.val_rev]; omega
      _ = δ ^ m := by simp
  · intro σ _ hne
    rw [hterm σ hne, smul_zero]
  · intro h; exact (h (Finset.mem_univ rev)).elim

/-- Kronecker theorem: vanishing of all sufficiently large leading Hankel determinants
implies rationality of the formal power series. -/
lemma rational_of_hankel_zero {z : ℕ → ℚ} {M : ℕ}
    (hH : ∀ m : ℕ, M ≤ m → (hankelMatrix z m).det = 0) :
    ∃ P Q : Polynomial ℚ, Q.coeff 0 = 1 ∧
      (Q : PowerSeries ℚ) * PowerSeries.mk z = (P : PowerSeries ℚ) := by
  have hex : ∃ r : ℕ, r < M + 1 ∧ (hankelMatrix z r).det ≠ 0 :=
    ⟨0, Nat.succ_pos M, by simp [hankelMatrix]⟩
  -- Pick the largest r ≤ M with det(H_r) ≠ 0
  let S := (Finset.range (M + 1)).filter (fun r => (hankelMatrix z r).det ≠ 0)
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos M),
    by simp [hankelMatrix]⟩⟩
  let r := S.max' hSne
  have hr_mem : r ∈ S := Finset.max'_mem S hSne
  have hr_det : (hankelMatrix z r).det ≠ 0 := (Finset.mem_filter.mp hr_mem).2
  have hr_zero : ∀ m : ℕ, r < m → (hankelMatrix z m).det = 0 := by
    intro m hm
    by_cases hle : M ≤ m
    · exact hH m hle
    · by_contra hne
      have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
      exact (not_le_of_gt hm) (Finset.le_max' S m hmS)
  -- Express column r of H_{r+1} as linear combination of columns 0..r-1
  let Hr := hankelMatrix z r
  have : Invertible Hr.det := invertibleOfNonzero hr_det
  let v : Fin r → ℚ := fun i => z (i.val + r)
  let c : Fin r → ℚ := Hr⁻¹.mulVec v
  have hc_base : ∀ i : Fin r, z (i.val + r) = ∑ j : Fin r, c j * z (i.val + j.val) := by
    intro i
    have hmul : Hr.mulVec c = v := by
      dsimp only [c]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Hr (isUnit_iff_ne_zero.mpr hr_det),
        Matrix.one_mulVec]
    have hi := congrFun hmul i
    simp only [Matrix.mulVec, dotProduct, Hr, hankelMatrix, Matrix.of_apply, v] at hi
    rw [← hi]
    apply Finset.sum_congr rfl; intro j _; ring
  have hrec : ∀ n : ℕ, z (n + r) = ∑ j : Fin r, c j * z (n + j.val) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hlt : n < r
      · exact hc_base ⟨n, hlt⟩
      have hrle : r ≤ n := le_of_not_gt hlt
      let δ : ℚ := z (n + r) - ∑ j : Fin r, c j * z (n + j.val)
      suffices hδ : δ = 0 from sub_eq_zero.mp hδ
      let m := n + 1
      have hrm : r < m := by omega
      have hdet0 : (hankelMatrix z m).det = 0 := hr_zero m hrm
      let U : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun t j =>
        if t = j then 1
        else if h : r ≤ j.val ∧ j.val - r ≤ t.val ∧ t.val < j.val then
          -c ⟨t.val - (j.val - r), by omega⟩
        else 0
      have hU_tri : U.BlockTriangular id := by
        intro t j hlt'
        have hlt'' : j.val < t.val := hlt'
        have hne : t ≠ j := fun h => by subst h; omega
        simp only [U, Matrix.of_apply]
        rw [if_neg hne, dif_neg (by omega)]
      have hU_det : U.det = 1 := by
        rw [Matrix.det_of_isUpperTriangular hU_tri]
        apply Finset.prod_eq_one
        intro i _
        simp [U]
      let B := hankelMatrix z m * U
      have hB_det0 : B.det = 0 := by rw [Matrix.det_mul, hdet0, zero_mul]
      have hB_left : ∀ i j : Fin m, j.val < r → B i j = z (i.val + j.val) := by
        intro i j hj
        simp only [B, Matrix.mul_apply, hankelMatrix, U, Matrix.of_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro t _ ht
          rw [if_neg ht, dif_neg (by omega), mul_zero]
        · intro h; exact (h (Finset.mem_univ j)).elim
      have hB_right : ∀ i j : Fin m, r ≤ j.val →
          B i j = z (i.val + j.val) - ∑ t : Fin r, c t * z (i.val + (j.val - r) + t.val) := by
        intro i j hj
        simp only [B, Matrix.mul_apply, hankelMatrix, U, Matrix.of_apply]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        rw [if_pos rfl, mul_one, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        rw [← Finset.sum_subset (Finset.filter_subset (fun a : Fin m => j.val - r ≤ a.val ∧ a.val < j.val)
          (Finset.univ.erase j))]
        · refine Finset.sum_bij (fun a ha => ⟨a.val - (j.val - r), by
            have h := (Finset.mem_filter.mp ha).2; omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a₁ ha₁ a₂ ha₂ heq
            have h1 := (Finset.mem_filter.mp ha₁).2
            have h2 := (Finset.mem_filter.mp ha₂).2
            have hval := congrArg Fin.val heq
            simp only at hval
            exact Fin.ext (by omega)
          · intro t _
            refine ⟨⟨j.val - r + t.val, by omega⟩, ?_, ?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp at this; omega,
                Finset.mem_univ _⟩, by simp, by simp; omega⟩
            · exact Fin.ext (by simp)
          · intro a ha
            have h1 := (Finset.mem_filter.mp ha).2
            have hne : a ≠ j := (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).1
            rw [if_neg hne, dif_pos ⟨hj, h1.1, h1.2⟩]
            have hidx : i.val + a.val = i.val + (j.val - r) + (a.val - (j.val - r)) := by omega
            rw [hidx]; ring
        · intro a ha hnot
          have hne : a ≠ j := (Finset.mem_erase.mp ha).1
          have hcond : ¬ (j.val - r ≤ a.val ∧ a.val < j.val) := fun h =>
            hnot (Finset.mem_filter.mpr ⟨ha, h⟩)
          rw [if_neg hne, dif_neg (fun h => hcond ⟨h.2.1, h.2.2⟩), mul_zero]
      -- Block triangular decomposition of B: top-right block (i < r, r ≤ j) is 0!
      have hB_det_prod : B.det =
          (B.submatrix (Subtype.val : {i : Fin m // i.val < r} → Fin m) Subtype.val).det *
          (B.submatrix (Subtype.val : {i : Fin m // ¬ i.val < r} → Fin m) Subtype.val).det := by
        apply Matrix.twoBlockTriangular_det' B (fun i : Fin m => i.val < r)
        intro i hi j hj
        have hj' : r ≤ j.val := le_of_not_gt hj
        rw [hB_right i j hj']
        have hk : i.val + (j.val - r) < n := by omega
        have heq := ih (i.val + (j.val - r)) hk
        have hidx : i.val + (j.val - r) + r = i.val + j.val := by omega
        rw [hidx] at heq
        exact sub_eq_zero.mpr heq
      rw [hB_det0] at hB_det_prod
      have hblk_true :
          (B.submatrix (Subtype.val : {i : Fin m // i.val < r} → Fin m) Subtype.val).det = Hr.det := by
        let e : Fin r ≃ {i : Fin m // i.val < r} :=
          { toFun := fun i => ⟨⟨i.val, by omega⟩, i.isLt⟩
            invFun := fun i => ⟨i.val.val, i.property⟩
            left_inv := fun i => Fin.ext rfl
            right_inv := fun i => Subtype.ext (Fin.ext rfl) }
        rw [← Matrix.det_reindex_self e.symm]
        congr 1
        ext i j
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, e, Equiv.coe_fn_mk]
        rw [hB_left ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ j.isLt]
        rfl
      have hblk_false : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
          (B.submatrix (Subtype.val : {i : Fin m // ¬ i.val < r} → Fin m) Subtype.val).det =
            (s : ℚ) * δ ^ (m - r) := by
        let e : Fin (m - r) ≃ {i : Fin m // ¬ i.val < r} :=
          { toFun := fun i => ⟨⟨r + i.val, by omega⟩, by simp⟩
            invFun := fun i => ⟨i.val.val - r, by have := i.property; omega⟩
            left_inv := fun i => Fin.ext (by simp)
            right_inv := fun i => Subtype.ext (Fin.ext (by have := i.property; simp; omega)) }
        rw [← Matrix.det_reindex_self e.symm]
        apply det_anti_lower _ δ
        · intro i j hlt'
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, e, Equiv.coe_fn_mk]
          rw [hB_right ⟨r + i.val, by omega⟩ ⟨r + j.val, by omega⟩ (by simp)]
          have hk : r + i.val + (r + j.val - r) < n := by omega
          have heq := ih (r + i.val + (r + j.val - r)) hk
          have hidx : r + i.val + (r + j.val - r) + r = (r + i.val) + (r + j.val) := by omega
          rw [hidx] at heq
          exact sub_eq_zero.mpr heq
        · intro i j heq'
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, e, Equiv.coe_fn_mk]
          rw [hB_right ⟨r + i.val, by omega⟩ ⟨r + j.val, by omega⟩ (by simp)]
          have hidx1 : (r + i.val) + (r + j.val) = n + r := by omega
          have hidx2 : (r + i.val) + (r + j.val - r) = n := by omega
          simp only [hidx1, hidx2]; rfl
      obtain ⟨s, hs, hbf⟩ := hblk_false
      have hsne : (s : ℚ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      rw [hblk_true, hbf] at hB_det_prod
      have hpow0 : δ ^ (m - r) = 0 := by
        rcases mul_eq_zero.mp hB_det_prod.symm with h2 | h2
        · exact (hr_det h2).elim
        · exact (mul_eq_zero.mp h2).resolve_left hsne
      exact eq_zero_of_pow_eq_zero hpow0
  -- Construct Q and P from the recurrence!
  let Q : Polynomial ℚ := 1 - ∑ j : Fin r, Polynomial.C (c j) * Polynomial.X ^ (r - j.val)
  have hQ0 : Q.coeff 0 = 1 := by
    simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hsum0 : ∑ j : Fin r, c j * (if 0 = r - j.val then (1 : ℚ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      rw [if_neg (by omega), mul_zero]
    rw [hsum0, sub_zero]
  let P : Polynomial ℚ := ((Q : PowerSeries ℚ) * PowerSeries.mk z).trunc r
  refine ⟨P, Q, hQ0, ?_⟩
  ext k
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  by_cases hkr : k < r
  · rw [if_pos hkr]
  · rw [if_neg hkr]
    have hrk : r ≤ k := le_of_not_gt hkr
    have hQcoe : (Q : PowerSeries ℚ) =
        1 - ∑ j : Fin r, PowerSeries.C (c j) * PowerSeries.X ^ (r - j.val) := by
      change Polynomial.coeToPowerSeries.ringHom Q = _
      simp only [Q, map_sub, map_one, map_sum, map_mul, map_pow,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
    rw [hQcoe, sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum, PowerSeries.coeff_mk]
    have hterm : ∀ j : Fin r, PowerSeries.coeff k
        (PowerSeries.C (c j) * PowerSeries.X ^ (r - j.val) * PowerSeries.mk z) =
        c j * z (k - (r - j.val)) := by
      intro j
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      rw [if_pos (by omega), PowerSeries.coeff_mk]
    rw [Finset.sum_congr rfl (fun j _ => hterm j)]
    have hrec_k := hrec (k - r)
    rw [Nat.sub_add_cancel hrk] at hrec_k
    rw [hrec_k, sub_eq_zero]
    apply Finset.sum_congr rfl
    intro j _
    congr 2; omega

private lemma two_mul_sum_fin (m : ℕ) : 2 * ∑ i : Fin m, i.val = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel]
    rw [ih]
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma factorial_le_two_pow_sq (m : ℕ) : m.factorial ≤ 2 ^ (m * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ]
    have h1 : m + 1 ≤ 2 ^ (m + 1) := by
      have := Nat.lt_two_pow_self (n := m + 1); omega
    calc (m + 1) * m.factorial
        ≤ 2 ^ (m + 1) * 2 ^ (m * m) := Nat.mul_le_mul h1 ih
      _ = 2 ^ (m + 1 + m * m) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ ((m + 1) * (m + 1)) := Nat.pow_le_pow_right (by omega) (by nlinarith)

private lemma int_sum_natAbs_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma int_prod_natAbs {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]

private lemma hankel_det_natAbs_le {zInt : ℕ → ℤ} {C : ℕ} (hC : 1 ≤ C)
    (hz : ∀ n, (zInt n).natAbs ≤ C ^ n) (m : ℕ) :
    (hankelMatrix zInt m).det.natAbs ≤ (2 * C * C) ^ (m * m) := by
  rw [Matrix.det_apply]
  calc (∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, hankelMatrix zInt m (σ i) i).natAbs
      ≤ ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ • ∏ i : Fin m, hankelMatrix zInt m (σ i) i).natAbs :=
        int_sum_natAbs_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), (C * C) ^ (m * m) := by
        apply Finset.sum_le_sum
        intro σ _
        have hsign : (Equiv.Perm.sign σ • ∏ i : Fin m, hankelMatrix zInt m (σ i) i).natAbs =
            (∏ i : Fin m, hankelMatrix zInt m (σ i) i).natAbs := by
          rw [Units.smul_def, zsmul_eq_mul, Int.natAbs_mul]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, int_prod_natAbs]
        calc ∏ i : Fin m, (zInt ((σ i).val + i.val)).natAbs
            ≤ ∏ i : Fin m, C ^ ((σ i).val + i.val) :=
              Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => hz _)
          _ = C ^ (∑ i : Fin m, ((σ i).val + i.val)) := by rw [Finset.prod_pow_eq_pow_sum]
          _ ≤ C ^ (2 * (m * m)) := by
              apply Nat.pow_le_pow_right hC
              calc ∑ i : Fin m, ((σ i).val + i.val)
                  ≤ ∑ _i : Fin m, (2 * m) := by
                    apply Finset.sum_le_sum; intro i _; omega
                _ = 2 * (m * m) := by simp; ring
          _ = (C * C) ^ (m * m) := by rw [show C * C = C ^ 2 by ring, ← pow_mul]
    _ = m.factorial * (C * C) ^ (m * m) := by
        simp [Fintype.card_perm, Fintype.card_fin]
    _ ≤ 2 ^ (m * m) * (C * C) ^ (m * m) :=
        Nat.mul_le_mul_right _ (factorial_le_two_pow_sq m)
    _ = (2 * C * C) ^ (m * m) := by rw [← mul_pow, mul_assoc]

/-- Abstract Borel-Dwork rationality criterion: if an integer-coefficient power series with
exponentially bounded coefficients is a ratio `E₁ / E₂` of two `v`-entire power series over a
valued field `(K, v)`, then it is rational over `ℚ`. -/
lemma rational_of_entire_ratio {z : ℕ → ℚ} {zInt : ℕ → ℤ}
    (hz_int : ∀ n, z n = (zInt n : ℚ)) (hz0 : z 0 = 1)
    {C : ℕ} (hC : 1 ≤ C) (hz_bound : ∀ n, (zInt n).natAbs ≤ C ^ n)
    {K : Type*} [Field K] [CharZero K] (v : K → WithTop ℤ)
    {p e : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e)
    (hv_zero : v 0 = ⊤) (hv_one : (0 : WithTop ℤ) ≤ v 1)
    (hv_neg : ∀ x, v (-x) = v x)
    (hv_add : ∀ x y, min (v x) (v y) ≤ v (x + y))
    (hv_mul : ∀ x y, v x + v y ≤ v (x * y))
    (hv_int : ∀ (k : ℤ) (r : ℕ), k ≠ 0 → ((e * r : ℕ) : WithTop ℤ) ≤ v (k : K) → p ^ r ≤ k.natAbs)
    (E₁ E₂ : PowerSeries K) (hE2_0 : PowerSeries.coeff 0 E₂ = 1)
    (hE1_entire : ∀ L : ℕ, ∃ B : ℕ, ∀ n : ℕ,
      ((((L * n : ℕ) : ℤ) - (B : ℤ) : ℤ) : WithTop ℤ) ≤ v (PowerSeries.coeff n E₁))
    (hE2_entire : ∀ L : ℕ, ∃ B : ℕ, ∀ n : ℕ,
      ((((L * n : ℕ) : ℤ) - (B : ℤ) : ℤ) : WithTop ℤ) ≤ v (PowerSeries.coeff n E₂))
    (hratio : E₂ * PowerSeries.mk (fun n => (zInt n : K)) = E₁) :
    ∃ P Q : Polynomial ℚ, P.coeff 0 = 1 ∧ Q.coeff 0 = 1 ∧
      (Q : PowerSeries ℚ) * PowerSeries.mk z = (P : PowerSeries ℚ) := by
  have hv_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → K) (b : WithTop ℤ),
      (∀ i ∈ s, b ≤ v (f i)) → b ≤ v (∑ i ∈ s, f i) := by
    intro ι s f b
    induction s using Finset.induction_on with
    | empty => intro _; simp [hv_zero]
    | @insert a s ha ih =>
      intro h
      rw [Finset.sum_insert ha]
      exact (le_min (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))).trans (hv_add _ _)
  have hv_prod : ∀ {ι : Type} (s : Finset ι) (f : ι → K) (g : ι → ℤ),
      (∀ i ∈ s, (g i : WithTop ℤ) ≤ v (f i)) →
      ((∑ i ∈ s, g i : ℤ) : WithTop ℤ) ≤ v (∏ i ∈ s, f i) := by
    intro ι s f g
    induction s using Finset.induction_on with
    | empty => intro _; simpa using hv_one
    | @insert a s ha ih =>
      intro h
      rw [Finset.sum_insert ha, Finset.prod_insert ha, WithTop.coe_add]
      exact (add_le_add (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))).trans (hv_mul _ _)
  have hv_nat : ∀ n : ℕ, (0 : WithTop ℤ) ≤ v (n : K) := by
    intro n
    induction n with
    | zero => simp [hv_zero]
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (le_min ih hv_one).trans (hv_add _ _)
  have hv_int0 : ∀ k : ℤ, (0 : WithTop ℤ) ≤ v (k : K) := by
    intro k
    cases k with
    | ofNat n => simpa using hv_nat n
    | negSucc n =>
      rw [Int.cast_negSucc, hv_neg]
      simpa using hv_nat (n + 1)
  -- Choose k₀ so that 2 * C * C < p ^ k₀, and L = 4 * e * k₀
  let k₀ : ℕ := 2 * C * C + 1
  have hk0_pos : 1 ≤ k₀ := by omega
  have hlt_pow : 2 * C * C < p ^ k₀ := by
    calc 2 * C * C < 2 ^ (2 * C * C) := Nat.lt_two_pow_self
      _ ≤ 2 ^ k₀ := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ p ^ k₀ := Nat.pow_le_pow_left hp k₀
  let L : ℕ := 4 * e * k₀
  obtain ⟨B₁, hB₁⟩ := hE1_entire L
  obtain ⟨B₂, hB₂⟩ := hE2_entire L
  let B : ℕ := max B₁ B₂
  have hE1B : ∀ n : ℕ, ((((L * n : ℕ) : ℤ) - (B : ℤ) : ℤ) : WithTop ℤ) ≤ v (PowerSeries.coeff n E₁) := by
    intro n
    refine le_trans ?_ (hB₁ n)
    exact WithTop.coe_le_coe.mpr (by omega)
  have hE2B : ∀ n : ℕ, ((((L * n : ℕ) : ℤ) - (B : ℤ) : ℤ) : WithTop ℤ) ≤ v (PowerSeries.coeff n E₂) := by
    intro n
    refine le_trans ?_ (hB₂ n)
    exact WithTop.coe_le_coe.mpr (by omega)
  -- Prove Hankel determinants vanish for all m ≥ B + 2
  have hH_zero : ∀ m : ℕ, B + 2 ≤ m → (hankelMatrix z m).det = 0 := by
    intro m hm
    let D : ℤ := (hankelMatrix zInt m).det
    have hDQ : (hankelMatrix z m).det = (D : ℚ) := by
      have hmat : hankelMatrix z m = (Int.castRingHom ℚ).mapMatrix (hankelMatrix zInt m) := by
        ext i j; simp [hankelMatrix, hz_int]
      rw [hmat, ← RingHom.map_det]; rfl
    rw [hDQ]
    suffices hD0 : D = 0 by simp [hD0]
    by_contra hDne
    -- Compute v (D : K) via unitriangular column operation H_K * U
    let HK : Matrix (Fin m) (Fin m) K := hankelMatrix (fun n => (zInt n : K)) m
    have hDK : (D : K) = HK.det := by
      have hmat : HK = (Int.castRingHom K).mapMatrix (hankelMatrix zInt m) := by
        ext i j; simp [HK, hankelMatrix]
      rw [hmat, ← RingHom.map_det]; rfl
    let U : Matrix (Fin m) (Fin m) K := Matrix.of fun t j =>
      if t.val ≤ j.val then PowerSeries.coeff (j.val - t.val) E₂ else 0
    have hU_tri : U.BlockTriangular id := by
      intro t j hlt
      have hlt' : j.val < t.val := hlt
      simp only [U, Matrix.of_apply]
      rw [if_neg (by omega)]
    have hU_det : U.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hU_tri]
      apply Finset.prod_eq_one
      intro i _
      simp [U, hE2_0]
    have hDK' : (D : K) = (HK * U).det := by
      rw [hDK, Matrix.det_mul, hU_det, mul_one]
    -- Show every entry (HK * U) i j has valuation ≥ L * j - B
    have hentry : ∀ i j : Fin m,
        ((((L * j.val : ℕ) : ℤ) - (B : ℤ) : ℤ) : WithTop ℤ) ≤ v ((HK * U) i j) := by
      intro i j
      have hcoeff := congrArg (PowerSeries.coeff (i.val + j.val)) hratio
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun a b =>
          PowerSeries.coeff a E₂ * PowerSeries.coeff b (PowerSeries.mk fun n => (zInt n : K)))] at hcoeff
      -- Split ∑_{s ≤ i + j} b(i + j - s) * z(s) into s < i and i ≤ s ≤ i + j
      have hsplit : ∑ s ∈ Finset.range (i.val + j.val + 1),
          PowerSeries.coeff s E₂ *
            PowerSeries.coeff (i.val + j.val - s) (PowerSeries.mk fun n => (zInt n : K)) =
          (∑ s ∈ Finset.range i.val, PowerSeries.coeff (i.val + j.val - s) E₂ * (zInt s : K)) +
          (HK * U) i j := by
        have hrefl : ∑ x ∈ Finset.range (i.val + j.val + 1),
            PowerSeries.coeff (i.val + j.val - (i.val + j.val + 1 - 1 - x)) E₂ *
              PowerSeries.coeff (i.val + j.val + 1 - 1 - x) (PowerSeries.mk fun n => (zInt n : K)) =
            ∑ s ∈ Finset.range (i.val + j.val + 1),
              PowerSeries.coeff s E₂ *
                PowerSeries.coeff (i.val + j.val - s) (PowerSeries.mk fun n => (zInt n : K)) := by
          apply Finset.sum_congr rfl
          intro x hx
          have hx' := Finset.mem_range.mp hx
          have h1 : i.val + j.val - (i.val + j.val + 1 - 1 - x) = x := by omega
          have h2 : i.val + j.val + 1 - 1 - x = i.val + j.val - x := by omega
          rw [h1, h2]
        rw [← hrefl, Finset.sum_range_reflect (fun s =>
          PowerSeries.coeff (i.val + j.val - s) E₂ *
            PowerSeries.coeff s (PowerSeries.mk fun n => (zInt n : K))) (i.val + j.val + 1)]
        have hrange : Finset.range (i.val + j.val + 1) =
            Finset.range i.val ∪ (Finset.range (j.val + 1)).image (fun t => i.val + t) := by
          ext s
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
          constructor
          · intro hs
            by_cases hsi : s < i.val
            · exact Or.inl hsi
            · exact Or.inr ⟨s - i.val, by omega, by omega⟩
          · rintro (h | ⟨t, ht, rfl⟩) <;> omega
        have hdisj : Disjoint (Finset.range i.val)
            ((Finset.range (j.val + 1)).image (fun t => i.val + t)) := by
          rw [Finset.disjoint_left]
          intro s hs1 hs2
          simp only [Finset.mem_range] at hs1
          simp only [Finset.mem_image, Finset.mem_range] at hs2
          obtain ⟨t, _, rfl⟩ := hs2; omega
        rw [hrange, Finset.sum_union hdisj]
        congr 1
        · apply Finset.sum_congr rfl; intro s _; rw [PowerSeries.coeff_mk]
        · rw [Finset.sum_image (fun a _ b _ hab => by omega)]
          simp only [Matrix.mul_apply, HK, hankelMatrix, U, Matrix.of_apply, mul_ite, mul_zero]
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun t ht => ⟨t, by have := Finset.mem_range.mp ht; omega⟩) ?_ ?_ ?_ ?_
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have := Finset.mem_range.mp ht; omega
          · intro a _ b _ hab; exact congrArg Fin.val hab
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            exact ⟨t.val, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩
          · intro t ht
            have := Finset.mem_range.mp ht
            rw [PowerSeries.coeff_mk]
            have hsub : i.val + j.val - (i.val + t) = j.val - t := by omega
            rw [hsub, mul_comm]
      have hHU_eq : (HK * U) i j = PowerSeries.coeff (i.val + j.val) E₁ +
          -(∑ s ∈ Finset.range i.val, PowerSeries.coeff (i.val + j.val - s) E₂ * (zInt s : K)) := by
        rw [hsplit] at hcoeff
        linear_combination hcoeff
      rw [hHU_eq]
      refine (le_min ?_ ?_).trans (hv_add _ _)
      · refine le_trans ?_ (hE1B (i.val + j.val))
        exact WithTop.coe_le_coe.mpr (by push_cast; nlinarith)
      · rw [hv_neg]
        apply hv_sum
        intro s hs
        have hsi : s < i.val := Finset.mem_range.mp hs
        have hb : ((((L * j.val : ℕ) : ℤ) - (B : ℤ) : ℤ) : WithTop ℤ) ≤
            v (PowerSeries.coeff (i.val + j.val - s) E₂) := by
          refine le_trans ?_ (hE2B (i.val + j.val - s))
          exact WithTop.coe_le_coe.mpr (by
            have hle : j.val ≤ i.val + j.val - s := by omega
            have hmul : L * j.val ≤ L * (i.val + j.val - s) := Nat.mul_le_mul_left L hle
            omega)
        have h0 := hv_int0 (zInt s)
        have hadd := add_le_add hb h0
        rw [add_zero] at hadd
        exact hadd.trans (hv_mul _ _)
    -- Deduce lower bound on v (D : K) via determinant expansion
    have hvalD : ((e * (k₀ * (m * m)) : ℕ) : WithTop ℤ) ≤ v (D : K) := by
      rw [hDK', Matrix.det_apply]
      apply hv_sum
      intro σ _
      have hsign : v (Equiv.Perm.sign σ • ∏ i : Fin m, (HK * U) (σ i) i) =
          v (∏ i : Fin m, (HK * U) (σ i) i) := by
        rw [Units.smul_def, zsmul_eq_mul]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
        · simp [h]
        · simp [h, hv_neg]
      rw [hsign]
      have hprod := hv_prod Finset.univ (fun i : Fin m => (HK * U) (σ i) i)
        (fun i : Fin m => (((L * i.val : ℕ) : ℤ) - (B : ℤ)))
        (fun i _ => hentry (σ i) i)
      refine le_trans ?_ hprod
      apply WithTop.coe_le_coe.mpr
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsum_L : (∑ i : Fin m, ((L * i.val : ℕ) : ℤ)) =
          (2 * e * k₀ : ℤ) * ((m * (m - 1) : ℕ) : ℤ) := by
        have h1 : (∑ i : Fin m, ((L * i.val : ℕ) : ℤ)) = (L : ℤ) * ((∑ i : Fin m, i.val : ℕ) : ℤ) := by
          simp only [Nat.cast_mul, Nat.cast_sum, ← Finset.mul_sum]
        rw [h1]
        have h2 : (2 : ℤ) * ((∑ i : Fin m, i.val : ℕ) : ℤ) = ((m * (m - 1) : ℕ) : ℤ) := by
          exact_mod_cast two_mul_sum_fin m
        have hL : (L : ℤ) = (2 * e * k₀ : ℤ) * 2 := by dsimp [L]; ring
        rw [hL, mul_assoc, h2]
      rw [hsum_L]
      have hm1 : 1 ≤ m := by omega
      have hsub : ((m * (m - 1) : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub hm1, Nat.cast_one]
      rw [hsub]
      simp only [Nat.cast_mul]
      have hmB : (B : ℤ) + 2 ≤ (m : ℤ) := by exact_mod_cast hm
      have he1 : (1 : ℤ) ≤ (e : ℤ) := by exact_mod_cast he
      have hk1 : (1 : ℤ) ≤ (k₀ : ℤ) := by exact_mod_cast hk0_pos
      have hek : (1 : ℤ) ≤ (e : ℤ) * (k₀ : ℤ) := by nlinarith
      have hstep : (2 : ℤ) * (e : ℤ) * (k₀ : ℤ) + (B : ℤ) ≤ (e : ℤ) * (k₀ : ℤ) * (m : ℤ) := by
        nlinarith
      have hm0 : (0 : ℤ) ≤ (m : ℤ) := by positivity
      nlinarith
    -- Contradict Archimedean bound!
    have hlow : p ^ (k₀ * (m * m)) ≤ D.natAbs := hv_int D (k₀ * (m * m)) hDne hvalD
    have hhigh : D.natAbs ≤ (2 * C * C) ^ (m * m) := hankel_det_natAbs_le hC hz_bound m
    have hstrict : (2 * C * C) ^ (m * m) < p ^ (k₀ * (m * m)) := by
      rw [pow_mul p k₀ (m * m)]
      exact Nat.pow_lt_pow_left hlt_pow (by nlinarith)
    omega
  obtain ⟨P, Q, hQ0, hPQ⟩ := rational_of_hankel_zero hH_zero
  have hP0 : P.coeff 0 = 1 := by
    have hc0 := congrArg (PowerSeries.coeff 0) hPQ
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at hc0
    simp only [Polynomial.constantCoeff_coe, PowerSeries.constantCoeff_mk, hQ0, hz0, mul_one] at hc0
    exact hc0.symm
  exact ⟨P, Q, hP0, hQ0, hPQ⟩

end
end DworkProof


namespace DworkPadic

open scoped Classical BigOperators

noncomputable section

/-! ### Section 4: Complete π-adic field over Witt vectors of a perfect field -/

section WittField

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]

abbrev W (p : ℕ) (k : Type*) [CommRing k] := WittVector p k
abbrev K0 (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] := FractionRing (WittVector p k)

omit [PerfectRing k p] in
lemma witt_charZero : CharZero (WittVector p k) := by
  refine ⟨fun a b hab => ?_⟩
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  have hsub : ((b - a : ℕ) : WittVector p k) = 0 := by
    rw [Nat.cast_sub (le_of_lt hlt), hab, sub_self]
  let d := b - a
  have hd0 : d ≠ 0 := by omega
  -- Factor out the highest power of p dividing d
  let r := padicValNat p d
  let u := d / p ^ r
  have hpow_dvd : p ^ r ∣ d := pow_padicValNat_dvd
  have hdu : d = p ^ r * u := (Nat.mul_div_cancel' hpow_dvd).symm
  have hndvd : ¬ p ∣ u := by
    intro hpu
    have hpow1 : p ^ (r + 1) ∣ d := by
      rw [hdu, pow_succ]
      exact mul_dvd_mul_left (p ^ r) hpu
    have hle := padicValNat_dvd_iff_le hd0 |>.mp hpow1
    omega
  have hcast : ((p : WittVector p k) ^ r) * (u : WittVector p k) = 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← hdu]; exact hsub
  have hpne : (p : WittVector p k) ≠ 0 := WittVector.p_nonzero p k
  have hu0 : (u : WittVector p k) = 0 :=
    (mul_eq_zero.mp hcast).resolve_left (pow_ne_zero r hpne)
  have hc0 : (u : k) = 0 := by
    have := congrArg (WittVector.constantCoeff (p := p) (R := k)) hu0
    simpa using this
  exact hndvd ((CharP.cast_eq_zero_iff k p u).mp hc0)

scoped instance instCharZeroWitt : CharZero (WittVector p k) := witt_charZero

/-- The p-adic valuation on `WittVector p k`, valued in `WithTop ℤ`. -/
def valW (x : WittVector p k) : WithTop ℤ :=
  if hx : x = 0 then ⊤
  else ((Classical.choose (WittVector.exists_eq_pow_p_mul x hx) : ℕ) : ℤ)

lemma valW_zero : valW (p := p) (k := k) 0 = ⊤ := by simp [valW]

lemma valW_eq_top_iff (x : WittVector p k) : valW x = ⊤ ↔ x = 0 := by
  unfold valW
  split_ifs with hx
  · simp [hx]
  · simp [hx]

lemma valW_nonneg (x : WittVector p k) : (0 : WithTop ℤ) ≤ valW x := by
  unfold valW
  split_ifs
  · exact le_top
  · exact WithTop.coe_le_coe.mpr (Nat.cast_nonneg _)

lemma valW_eq_of_eq_pow_p_mul {x b : WittVector p k} {m : ℕ}
    (hb : b.coeff 0 ≠ 0) (hx : x = (p : WittVector p k) ^ m * b) :
    valW x = ((m : ℤ) : WithTop ℤ) := by
  have hpne : (p : WittVector p k) ≠ 0 := WittVector.p_nonzero p k
  have hbne : b ≠ 0 := fun h => hb (by simp [h])
  have hxne : x ≠ 0 := by rw [hx]; exact mul_ne_zero (pow_ne_zero m hpne) hbne
  unfold valW
  rw [dif_neg hxne]
  have huniq : ∀ (n m : ℕ) (c b : WittVector p k), c.coeff 0 ≠ 0 → b.coeff 0 ≠ 0 →
      (p : WittVector p k) ^ n * c = (p : WittVector p k) ^ m * b → n = m := by
    intro n m c b hc0 hb0 heq
    by_contra hne
    have hnotunit : ¬ IsUnit (p : WittVector p k) := (WittVector.irreducible p).1
    wlog hlt : n < m generalizing n m c b
    · exact this m n b c hb0 hc0 heq.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    have hcancel : c = (p : WittVector p k) ^ (m - n) * b := by
      have h1 : (p : WittVector p k) ^ n * c = (p : WittVector p k) ^ n * ((p : WittVector p k) ^ (m - n) * b) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]; exact heq
      exact mul_left_cancel₀ (pow_ne_zero n hpne) h1
    have hc_unit : IsUnit c := WittVector.isUnit_of_coeff_zero_ne_zero c hc0
    have hdvd : (p : WittVector p k) ∣ c := by
      rw [hcancel]
      rw [show m - n = (m - n - 1) + 1 by omega, pow_succ]
      exact ⟨(p : WittVector p k) ^ (m - n - 1) * b, by ring⟩
    exact hnotunit (isUnit_of_dvd_unit hdvd hc_unit)
  obtain ⟨c, hc0, hxn⟩ := Classical.choose_spec (WittVector.exists_eq_pow_p_mul x hxne)
  have hEq := huniq (Classical.choose (WittVector.exists_eq_pow_p_mul x hxne)) m c b hc0 hb
    (hxn.symm.trans hx)
  rw [hEq]

lemma valW_one : valW (p := p) (k := k) 1 = 0 := by
  have h := valW_eq_of_eq_pow_p_mul (p := p) (k := k) (x := 1) (b := 1) (m := 0) (by simp) (by simp)
  simpa using h

lemma valW_p : valW (p := p) (k := k) (p : WittVector p k) = 1 := by
  have h := valW_eq_of_eq_pow_p_mul (p := p) (k := k) (x := p) (b := 1) (m := 1) (by simp) (by simp)
  simpa using h

lemma valW_eq_zero_iff (x : WittVector p k) : valW x = 0 ↔ x.coeff 0 ≠ 0 := by
  constructor
  · intro h hx0
    have hmem : x ∈ Ideal.span {(p : WittVector p k)} :=
      (WittVector.mem_span_p_iff_coeff_zero_eq_zero x).mpr hx0
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem
    by_cases hx : x = 0
    · rw [hx, valW_zero] at h; exact WithTop.top_ne_coe h
    · have hu0 : u ≠ 0 := fun h0 => hx (by simp [hu, h0])
      obtain ⟨m, b, hb0, hub⟩ := WittVector.exists_eq_pow_p_mul u hu0
      have hx' : x = (p : WittVector p k) ^ (m + 1) * b := by
        rw [hu, hub, pow_succ']; ring
      rw [valW_eq_of_eq_pow_p_mul hb0 hx'] at h
      have h0 : ((m + 1 : ℕ) : ℤ) = 0 := WithTop.coe_injective h
      omega
  · intro hx0
    have h := valW_eq_of_eq_pow_p_mul (p := p) (k := k) (x := x) (b := x) (m := 0) hx0 (by simp)
    simpa using h

lemma valW_mul (x y : WittVector p k) : valW (x * y) = valW x + valW y := by
  by_cases hx : x = 0
  · subst hx; simp [valW_zero]
  by_cases hy : y = 0
  · subst hy; simp [valW_zero]
  obtain ⟨m, a, ha0, hxa⟩ := WittVector.exists_eq_pow_p_mul x hx
  obtain ⟨n, b, hb0, hyb⟩ := WittVector.exists_eq_pow_p_mul y hy
  have hab0 : (a * b).coeff 0 ≠ 0 := by
    rw [WittVector.mul_coeff_zero]
    exact mul_ne_zero ha0 hb0
  have hxy : x * y = (p : WittVector p k) ^ (m + n) * (a * b) := by
    rw [hxa, hyb, pow_add]; ring
  rw [valW_eq_of_eq_pow_p_mul ha0 hxa, valW_eq_of_eq_pow_p_mul hb0 hyb,
    valW_eq_of_eq_pow_p_mul hab0 hxy, ← WithTop.coe_add]
  norm_cast

lemma valW_neg (x : WittVector p k) : valW (-x) = valW x := by
  rw [show -x = (-1 : WittVector p k) * x by ring, valW_mul]
  have h1 : valW (-1 : WittVector p k) = 0 := by
    rw [valW_eq_zero_iff]
    change (WittVector.constantCoeff (-1 : WittVector p k)) ≠ 0
    rw [map_neg, map_one]
    exact neg_ne_zero.mpr one_ne_zero
  rw [h1, zero_add]

lemma valW_ge_nat_iff (x : WittVector p k) (n : ℕ) :
    ((n : ℤ) : WithTop ℤ) ≤ valW x ↔ ∀ i < n, x.coeff i = 0 := by
  rw [← WittVector.mem_span_p_pow_iff_le_coeff_eq_zero, Ideal.mem_span_singleton]
  constructor
  · intro hle
    by_cases hx : x = 0
    · subst hx; exact dvd_zero _
    · obtain ⟨m, b, hb0, hxb⟩ := WittVector.exists_eq_pow_p_mul x hx
      rw [valW_eq_of_eq_pow_p_mul hb0 hxb] at hle
      have hnm : n ≤ m := by exact_mod_cast WithTop.coe_le_coe.mp hle
      refine ⟨(p : WittVector p k) ^ (m - n) * b, ?_⟩
      rw [hxb, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hnm]
  · rintro ⟨u, rfl⟩
    rw [valW_mul]
    have hp_pow : valW ((p : WittVector p k) ^ n) = ((n : ℤ) : WithTop ℤ) := by
      induction n with
      | zero => simpa using valW_one
      | succ n ih =>
        rw [pow_succ, valW_mul, ih, valW_p, ← WithTop.coe_one, ← WithTop.coe_add]
        norm_cast
    rw [hp_pow]
    have h0 := valW_nonneg u
    calc ((n : ℤ) : WithTop ℤ) = ((n : ℤ) : WithTop ℤ) + 0 := (add_zero _).symm
      _ ≤ ((n : ℤ) : WithTop ℤ) + valW u := add_le_add le_rfl h0

lemma valW_add (x y : WittVector p k) : min (valW x) (valW y) ≤ valW (x + y) := by
  by_cases hx : x = 0
  · subst hx; simp [valW_zero]
  by_cases hy : y = 0
  · subst hy; simp [valW_zero]
  obtain ⟨m, a, ha0, hxa⟩ := WittVector.exists_eq_pow_p_mul x hx
  obtain ⟨n, b, hb0, hyb⟩ := WittVector.exists_eq_pow_p_mul y hy
  rw [valW_eq_of_eq_pow_p_mul ha0 hxa, valW_eq_of_eq_pow_p_mul hb0 hyb]
  have hmin : min (((m : ℤ) : WithTop ℤ)) (((n : ℤ) : WithTop ℤ)) =
      (((min m n : ℕ) : ℤ) : WithTop ℤ) := by
    rcases le_total m n with h | h
    · rw [min_eq_left h, min_eq_left (WithTop.coe_le_coe.mpr (by exact_mod_cast h))]
    · rw [min_eq_right h, min_eq_right (WithTop.coe_le_coe.mpr (by exact_mod_cast h))]
  rw [hmin, valW_ge_nat_iff, ← WittVector.mem_span_p_pow_iff_le_coeff_eq_zero,
    Ideal.mem_span_singleton]
  have hx_dvd : (p : WittVector p k) ^ min m n ∣ x := by
    rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_pow_iff_le_coeff_eq_zero,
      ← valW_ge_nat_iff, valW_eq_of_eq_pow_p_mul ha0 hxa]
    exact WithTop.coe_le_coe.mpr (by exact_mod_cast min_le_left m n)
  have hy_dvd : (p : WittVector p k) ^ min m n ∣ y := by
    rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_pow_iff_le_coeff_eq_zero,
      ← valW_ge_nat_iff, valW_eq_of_eq_pow_p_mul hb0 hyb]
    exact WithTop.coe_le_coe.mpr (by exact_mod_cast min_le_right m n)
  exact dvd_add hx_dvd hy_dvd

lemma valW_nat (n : ℕ) (hn : n ≠ 0) : valW (p := p) (k := k) (n : WittVector p k) =
    ((padicValNat p n : ℤ) : WithTop ℤ) := by
  let r := padicValNat p n
  let u := n / p ^ r
  have hpow_dvd : p ^ r ∣ n := pow_padicValNat_dvd
  have hnu : n = p ^ r * u := (Nat.mul_div_cancel' hpow_dvd).symm
  have hndvd : ¬ p ∣ u := by
    intro hpu
    have hpow1 : p ^ (r + 1) ∣ n := by
      rw [hnu, pow_succ]; exact mul_dvd_mul_left (p ^ r) hpu
    have hle := (padicValNat_dvd_iff_le hn).mp hpow1
    omega
  have hu0 : ((u : WittVector p k)).coeff 0 ≠ 0 := by
    change (WittVector.constantCoeff (u : WittVector p k)) ≠ 0
    simp only [map_natCast]
    exact mt (CharP.cast_eq_zero_iff k p u).mp hndvd
  have hcast : (n : WittVector p k) = (p : WittVector p k) ^ r * (u : WittVector p k) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← hnu]
  exact valW_eq_of_eq_pow_p_mul hu0 hcast

lemma valW_int_bound (m : ℤ) (r : ℕ) (hm : m ≠ 0)
    (hle : ((r : ℤ) : WithTop ℤ) ≤ valW (p := p) (k := k) (m : WittVector p k)) :
    p ^ r ≤ m.natAbs := by
  have habs_ne : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm
  have hval : valW (p := p) (k := k) (m : WittVector p k) =
      valW (p := p) (k := k) (m.natAbs : WittVector p k) := by
    rcases Int.natAbs_eq m with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp [valW_neg]
  rw [hval, valW_nat m.natAbs habs_ne] at hle
  have hrle : r ≤ padicValNat p m.natAbs := by exact_mod_cast WithTop.coe_le_coe.mp hle
  calc p ^ r ≤ p ^ padicValNat p m.natAbs := Nat.pow_le_pow_right hp.out.pos hrle
    _ ≤ m.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero habs_ne) pow_padicValNat_dvd

/-! #### Valuation on `K0 p k = FractionRing (WittVector p k)` -/

omit [PerfectRing k p] in
lemma exists_frac_witt (z : K0 p k) :
    ∃ a b : WittVector p k, b ≠ 0 ∧ z = algebraMap (WittVector p k) (K0 p k) a /
      algebraMap (WittVector p k) (K0 p k) b := by
  obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors (WittVector p k)) z
  refine ⟨a, b.val, mem_nonZeroDivisors_iff_ne_zero.mp b.property, ?_⟩
  have hbne : algebraMap (WittVector p k) (K0 p k) b.val ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (WittVector p k) (K0 p k))).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
  exact eq_div_of_mul_eq hbne hz

def vp (z : K0 p k) : WithTop ℤ :=
  if hz : z = 0 then ⊤
  else
    let h := exists_frac_witt z
    let a := Classical.choose h
    let b := Classical.choose (Classical.choose_spec h)
    let hb : b ≠ 0 := (Classical.choose_spec (Classical.choose_spec h)).1
    let hza : z = algebraMap (WittVector p k) (K0 p k) a / algebraMap (WittVector p k) (K0 p k) b :=
      (Classical.choose_spec (Classical.choose_spec h)).2
    have ha : a ≠ 0 := fun ha0 => hz (by rw [hza, ha0, map_zero, zero_div])
    let m := Classical.choose (WittVector.exists_eq_pow_p_mul a ha)
    let n := Classical.choose (WittVector.exists_eq_pow_p_mul b hb)
    ((m : ℤ) - (n : ℤ) : ℤ)

lemma vp_zero : vp (p := p) (k := k) 0 = ⊤ := by simp [vp]

lemma vp_eq_top_iff (z : K0 p k) : vp z = ⊤ ↔ z = 0 := by
  unfold vp
  split_ifs with hz
  · simp [hz]
  · simp [hz]

lemma vp_div_witt {a b : WittVector p k} (ha : a ≠ 0) (hb : b ≠ 0) :
    vp (algebraMap (WittVector p k) (K0 p k) a / algebraMap (WittVector p k) (K0 p k) b) =
      (((Classical.choose (WittVector.exists_eq_pow_p_mul a ha) : ℕ) : ℤ) -
        ((Classical.choose (WittVector.exists_eq_pow_p_mul b hb) : ℕ) : ℤ) : ℤ) := by
  have hinj := IsFractionRing.injective (WittVector p k) (K0 p k)
  have ha' : algebraMap (WittVector p k) (K0 p k) a ≠ 0 := (map_ne_zero_iff _ hinj).mpr ha
  have hb' : algebraMap (WittVector p k) (K0 p k) b ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb
  have hz : algebraMap (WittVector p k) (K0 p k) a / algebraMap (WittVector p k) (K0 p k) b ≠ 0 :=
    div_ne_zero ha' hb'
  unfold vp
  rw [dif_neg hz]
  dsimp only
  congr 1
  set h := exists_frac_witt (algebraMap (WittVector p k) (K0 p k) a / algebraMap (WittVector p k) (K0 p k) b)
  set a' := Classical.choose h
  set b' := Classical.choose (Classical.choose_spec h)
  have hb'ne : b' ≠ 0 := (Classical.choose_spec (Classical.choose_spec h)).1
  have hza' : algebraMap (WittVector p k) (K0 p k) a / algebraMap (WittVector p k) (K0 p k) b =
      algebraMap (WittVector p k) (K0 p k) a' / algebraMap (WittVector p k) (K0 p k) b' :=
    (Classical.choose_spec (Classical.choose_spec h)).2
  have ha'ne : a' ≠ 0 := fun h0 => hz (by rw [hza', h0, map_zero, zero_div])
  have hb'K : algebraMap (WittVector p k) (K0 p k) b' ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb'ne
  have hcross : a * b' = a' * b := by
    apply hinj
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hb' hb'K).mp hza'
  have hv := congrArg (valW (p := p) (k := k)) hcross
  rw [valW_mul, valW_mul] at hv
  unfold valW at hv
  rw [dif_neg ha, dif_neg hb'ne, dif_neg ha'ne, dif_neg hb,
    ← WithTop.coe_add, ← WithTop.coe_add] at hv
  have hv' := WithTop.coe_injective hv
  omega

lemma vp_ofW (a : WittVector p k) :
    vp (algebraMap (WittVector p k) (K0 p k) a) = valW a := by
  by_cases ha : a = 0
  · subst ha; simp [vp_zero, valW_zero]
  · have h1 : (1 : WittVector p k) ≠ 0 := one_ne_zero
    have h := vp_div_witt ha h1
    rw [map_one, div_one] at h
    rw [h]
    have hv1 : valW (p := p) (k := k) 1 = 0 := valW_one
    unfold valW at hv1 ⊢
    rw [dif_neg h1] at hv1
    rw [dif_neg ha]
    have hm1 : ((Classical.choose (WittVector.exists_eq_pow_p_mul (1 : WittVector p k) h1) : ℕ) : ℤ) = 0 :=
      WithTop.coe_injective hv1
    rw [hm1, sub_zero]

lemma vp_one : vp (p := p) (k := k) 1 = 0 := by
  have := vp_ofW (p := p) (k := k) 1; simpa [valW_one] using this

lemma vp_p : vp (p := p) (k := k) (p : K0 p k) = 1 := by
  have := vp_ofW (p := p) (k := k) (p : WittVector p k); simpa [valW_p] using this

lemma vp_mul (x y : K0 p k) : vp (x * y) = vp x + vp y := by
  by_cases hx : x = 0
  · subst hx; simp [vp_zero]
  by_cases hy : y = 0
  · subst hy; simp [vp_zero]
  obtain ⟨a, b, hb, rfl⟩ := exists_frac_witt x
  obtain ⟨c, d, hd, rfl⟩ := exists_frac_witt y
  have ha : a ≠ 0 := fun h => hx (by simp [h])
  have hc : c ≠ 0 := fun h => hy (by simp [h])
  have hmul : (algebraMap (WittVector p k) (K0 p k) a / algebraMap (WittVector p k) (K0 p k) b) *
      (algebraMap (WittVector p k) (K0 p k) c / algebraMap (WittVector p k) (K0 p k) d) =
      algebraMap (WittVector p k) (K0 p k) (a * c) / algebraMap (WittVector p k) (K0 p k) (b * d) := by
    rw [map_mul, map_mul, div_mul_div_comm]
  rw [hmul, vp_div_witt (mul_ne_zero ha hc) (mul_ne_zero hb hd),
    vp_div_witt ha hb, vp_div_witt hc hd, ← WithTop.coe_add]
  congr 1
  have h1 := valW_mul a c
  have h2 := valW_mul b d
  unfold valW at h1 h2
  rw [dif_neg (mul_ne_zero ha hc), dif_neg ha, dif_neg hc, ← WithTop.coe_add] at h1
  rw [dif_neg (mul_ne_zero hb hd), dif_neg hb, dif_neg hd, ← WithTop.coe_add] at h2
  have h1' := WithTop.coe_injective h1
  have h2' := WithTop.coe_injective h2
  omega

lemma vp_neg (x : K0 p k) : vp (-x) = vp x := by
  rw [show -x = (-1 : K0 p k) * x by ring, vp_mul]
  have h1 : vp (-1 : K0 p k) = 0 := by
    have := vp_ofW (p := p) (k := k) (-1 : WittVector p k)
    simpa [valW_neg, valW_one] using this
  rw [h1, zero_add]

lemma vp_add (x y : K0 p k) : min (vp x) (vp y) ≤ vp (x + y) := by
  obtain ⟨a, b, hb, rfl⟩ := exists_frac_witt x
  obtain ⟨c, d, hd, rfl⟩ := exists_frac_witt y
  have hinj := IsFractionRing.injective (WittVector p k) (K0 p k)
  have hb' : algebraMap (WittVector p k) (K0 p k) b ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb
  have hd' : algebraMap (WittVector p k) (K0 p k) d ≠ 0 := (map_ne_zero_iff _ hinj).mpr hd
  have hbd' : algebraMap (WittVector p k) (K0 p k) (b * d) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb' hd'
  have hadd : algebraMap (WittVector p k) (K0 p k) a / algebraMap (WittVector p k) (K0 p k) b +
      algebraMap (WittVector p k) (K0 p k) c / algebraMap (WittVector p k) (K0 p k) d =
      algebraMap (WittVector p k) (K0 p k) (a * d + c * b) /
      algebraMap (WittVector p k) (K0 p k) (b * d) := by
    rw [div_add_div _ _ hb' hd', ← map_mul, ← map_mul, ← map_add, ← map_mul, mul_comm b c]
  have hstep : min (valW (a * d)) (valW (c * b)) ≤ valW (a * d + c * b) := valW_add _ _
  have hmult_le : ∀ u v : K0 p k, vp u ≤ vp v →
      vp (u / algebraMap (WittVector p k) (K0 p k) (b * d)) ≤
      vp (v / algebraMap (WittVector p k) (K0 p k) (b * d)) := by
    intro u v huv
    rw [div_eq_mul_inv, div_eq_mul_inv, vp_mul, vp_mul]
    exact add_le_add huv le_rfl
  rw [hadd]
  have hx_eq : algebraMap (WittVector p k) (K0 p k) a / algebraMap (WittVector p k) (K0 p k) b =
      algebraMap (WittVector p k) (K0 p k) (a * d) / algebraMap (WittVector p k) (K0 p k) (b * d) := by
    rw [map_mul, map_mul, mul_div_mul_right _ _ hd']
  have hy_eq : algebraMap (WittVector p k) (K0 p k) c / algebraMap (WittVector p k) (K0 p k) d =
      algebraMap (WittVector p k) (K0 p k) (c * b) / algebraMap (WittVector p k) (K0 p k) (b * d) := by
    rw [map_mul, map_mul, mul_comm (algebraMap _ _ b), mul_div_mul_right _ _ hb']
  rw [hx_eq, hy_eq]
  rcases le_total (valW (a * d)) (valW (c * b)) with h | h
  · rw [min_eq_left h] at hstep
    rw [← vp_ofW, ← vp_ofW] at hstep
    exact (min_le_left _ _).trans (hmult_le _ _ hstep)
  · rw [min_eq_right h] at hstep
    rw [← vp_ofW, ← vp_ofW] at hstep
    exact (min_le_right _ _).trans (hmult_le _ _ hstep)

lemma vp_add_eq_left_of_lt {x y : K0 p k} (hlt : vp x < vp y) : vp (x + y) = vp x := by
  apply le_antisymm
  · by_contra hgt
    have hlt' : vp x < vp (x + y) := lt_of_not_ge hgt
    have hx : x = (x + y) + (-y) := by ring
    have hle := vp_add (x + y) (-y)
    rw [← hx, vp_neg] at hle
    exact (not_lt_of_ge hle) (lt_min hlt' hlt)
  · exact (le_min le_rfl hlt.le).trans (vp_add x y)

lemma vp_zpow_p (d : ℤ) : vp (p := p) (k := k) ((p : K0 p k) ^ d) = (d : WithTop ℤ) := by
  have hpne : (p : K0 p k) ≠ 0 := by
    rw [← map_natCast (algebraMap (WittVector p k) (K0 p k))]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (WittVector p k) (K0 p k))).mpr
      (WittVector.p_nonzero p k)
  have hnat : ∀ n : ℕ, vp (p := p) (k := k) ((p : K0 p k) ^ n) = ((n : ℤ) : WithTop ℤ) := by
    intro n
    induction n with
    | zero => simpa using vp_one
    | succ n ih =>
      rw [pow_succ, vp_mul, ih, vp_p, ← WithTop.coe_one, ← WithTop.coe_add]
      norm_cast
  cases d with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc]
    have h1 : vp ((p : K0 p k) ^ (n + 1)) + vp (((p : K0 p k) ^ (n + 1))⁻¹) = 0 := by
      rw [← vp_mul, mul_inv_cancel₀ (pow_ne_zero _ hpne), vp_one]
    rw [hnat (n + 1)] at h1
    cases hv : vp (((p : K0 p k) ^ (n + 1))⁻¹) with
    | top => rw [hv] at h1; exact (WithTop.top_ne_coe h1).elim
    | coe z =>
      rw [hv, ← WithTop.coe_add] at h1
      have hz := WithTop.coe_injective h1
      congr 1
      omega

lemma vp_nonneg_iff (x : K0 p k) :
    (0 : WithTop ℤ) ≤ vp x ↔ ∃ w : WittVector p k, algebraMap (WittVector p k) (K0 p k) w = x := by
  constructor
  · intro hle
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    obtain ⟨a, b, hb, rfl⟩ := exists_frac_witt x
    have ha : a ≠ 0 := fun h => hx (by simp [h])
    obtain ⟨m, u, hu0, hau⟩ := WittVector.exists_eq_pow_p_mul a ha
    obtain ⟨n, v, hv0, hbv⟩ := WittVector.exists_eq_pow_p_mul b hb
    have hvp : vp (algebraMap (WittVector p k) (K0 p k) a / algebraMap (WittVector p k) (K0 p k) b) =
        (((m : ℤ) - (n : ℤ) : ℤ) : WithTop ℤ) := by
      rw [vp_div_witt ha hb]
      have hma : valW a = ((m : ℤ) : WithTop ℤ) := valW_eq_of_eq_pow_p_mul hu0 hau
      have hnb : valW b = ((n : ℤ) : WithTop ℤ) := valW_eq_of_eq_pow_p_mul hv0 hbv
      unfold valW at hma hnb
      rw [dif_neg ha] at hma; rw [dif_neg hb] at hnb
      have hm' := WithTop.coe_injective hma
      have hn' := WithTop.coe_injective hnb
      congr 1; omega
    rw [hvp] at hle
    have hnm : n ≤ m := by
      have := WithTop.coe_le_coe.mp hle; omega
    obtain ⟨v_unit, hv_eq⟩ := WittVector.isUnit_of_coeff_zero_ne_zero v hv0
    refine ⟨(p : WittVector p k) ^ (m - n) * u * ↑v_unit⁻¹, ?_⟩
    have hinj := IsFractionRing.injective (WittVector p k) (K0 p k)
    have hbK : algebraMap (WittVector p k) (K0 p k) b ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb
    rw [eq_div_iff hbK, ← map_mul]
    congr 1
    rw [hau, hbv, ← hv_eq]
    calc (p : WittVector p k) ^ (m - n) * u * ↑v_unit⁻¹ * ((p : WittVector p k) ^ n * ↑v_unit)
        = (p : WittVector p k) ^ (m - n + n) * u * (↑v_unit⁻¹ * ↑v_unit) := by rw [pow_add]; ring
      _ = (p : WittVector p k) ^ m * u := by
          rw [Nat.sub_add_cancel hnm, Units.inv_mul, mul_one]
  · rintro ⟨w, rfl⟩
    rw [vp_ofW]; exact valW_nonneg w

/-! #### Completeness of `WittVector p k` and `K0 p k` -/

def wsum (s : ℕ → WittVector p k)
    (hs : ∀ n : ℕ, ∃ M : ℕ, ∀ m ≥ M, ((n : ℤ) : WithTop ℤ) ≤ valW (s m)) : WittVector p k :=
  WittVector.mk p fun n => (∑ m ∈ Finset.range (Classical.choose (hs (n + 1))), s m).coeff n

lemma valW_finset_sum_ge {ι : Type*} (S : Finset ι) (f : ι → WittVector p k) (b : WithTop ℤ)
    (h : ∀ i ∈ S, b ≤ valW (f i)) : b ≤ valW (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simp [valW_zero]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (le_min (h a (Finset.mem_insert_self a S))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))).trans (valW_add _ _)

lemma wsum_sub_partial (s : ℕ → WittVector p k)
    (hs : ∀ n : ℕ, ∃ M : ℕ, ∀ m ≥ M, ((n : ℤ) : WithTop ℤ) ≤ valW (s m))
    (n N : ℕ) (hN : ∀ m ≥ N, ((n : ℤ) : WithTop ℤ) ≤ valW (s m)) :
    ((n : ℤ) : WithTop ℤ) ≤ valW (wsum s hs - ∑ m ∈ Finset.range N, s m) := by
  rw [valW_ge_nat_iff, ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero]
  intro i hi
  simp only [wsum, WittVector.coeff_mk]
  set M := Classical.choose (hs (i + 1))
  have hM : ∀ m ≥ M, (((i + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ valW (s m) :=
    Classical.choose_spec (hs (i + 1))
  suffices hdiff : (((i + 1 : ℕ) : ℤ) : WithTop ℤ) ≤
      valW ((∑ m ∈ Finset.range M, s m) - (∑ m ∈ Finset.range N, s m)) by
    have hcoeff := (WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero (n := i + 1)).mpr
      ((valW_ge_nat_iff _ _).mp hdiff)
    exact hcoeff i (Nat.lt_succ_self i)
  rcases le_total M N with hMN | hNM
  · have hsub : (∑ m ∈ Finset.range M, s m) - (∑ m ∈ Finset.range N, s m) =
        -(∑ m ∈ Finset.Ico M N, s m) := by
      have := Finset.sum_range_add_sum_Ico s hMN
      linear_combination this
    rw [hsub, valW_neg]
    apply valW_finset_sum_ge
    intro m hm
    exact hM m (Finset.mem_Ico.mp hm).1
  · have hsub : (∑ m ∈ Finset.range M, s m) - (∑ m ∈ Finset.range N, s m) =
        ∑ m ∈ Finset.Ico N M, s m := by
      have := Finset.sum_range_add_sum_Ico s hNM
      linear_combination -this
    rw [hsub]
    apply valW_finset_sum_ge
    intro m hm
    refine le_trans ?_ (hN m (Finset.mem_Ico.mp hm).1)
    exact WithTop.coe_le_coe.mpr (by omega)

lemma k0_exists_lower_bound (s : ℕ → K0 p k)
    (hs : ∀ B : ℤ, ∃ M : ℕ, ∀ m ≥ M, (B : WithTop ℤ) ≤ vp (s m)) :
    ∃ B : ℤ, ∀ m : ℕ, (B : WithTop ℤ) ≤ vp (s m) := by
  obtain ⟨M, hM⟩ := hs 0
  have hfin : ∀ N : ℕ, ∃ B : ℤ, B ≤ 0 ∧ ∀ m < N, (B : WithTop ℤ) ≤ vp (s m) := by
    intro N
    induction N with
    | zero => exact ⟨0, le_rfl, fun m hm => by omega⟩
    | succ N ih =>
      obtain ⟨B, hB0, hBN⟩ := ih
      cases hv : vp (s N) with
      | top =>
        refine ⟨B, hB0, fun m hm => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact hBN m hlt
        · rw [hv]; exact le_top
      | coe z =>
        refine ⟨min B z, (min_le_left _ _).trans hB0, fun m hm => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact (WithTop.coe_le_coe.mpr (min_le_left B z)).trans (hBN m hlt)
        · rw [hv]; exact WithTop.coe_le_coe.mpr (min_le_right B z)
  obtain ⟨B, hB0, hBM⟩ := hfin M
  refine ⟨B, fun m => ?_⟩
  by_cases hm : m < M
  · exact hBM m hm
  · exact (WithTop.coe_le_coe.mpr hB0).trans (hM m (le_of_not_gt hm))

def k0sum (s : ℕ → K0 p k)
    (hs : ∀ B : ℤ, ∃ M : ℕ, ∀ m ≥ M, (B : WithTop ℤ) ≤ vp (s m)) : K0 p k :=
  let B := Classical.choose (k0_exists_lower_bound s hs)
  have hB : ∀ m, (B : WithTop ℤ) ≤ vp (s m) := Classical.choose_spec (k0_exists_lower_bound s hs)
  have hlift : ∀ m, ∃ w : WittVector p k,
      algebraMap (WittVector p k) (K0 p k) w = (p : K0 p k) ^ (-B) * s m := by
    intro m
    rw [← vp_nonneg_iff, vp_mul, vp_zpow_p]
    have hm := hB m
    have hadd := add_le_add (le_rfl : ((-B : ℤ) : WithTop ℤ) ≤ _) (hB m)
    rw [← WithTop.coe_add, neg_add_cancel] at hadd
    exact hadd
  let sw : ℕ → WittVector p k := fun m => Classical.choose (hlift m)
  have hsw : ∀ n : ℕ, ∃ M : ℕ, ∀ m ≥ M, ((n : ℤ) : WithTop ℤ) ≤ valW (sw m) := by
    intro n
    obtain ⟨M, hM⟩ := hs (B + (n : ℤ))
    refine ⟨M, fun m hm => ?_⟩
    rw [← vp_ofW, Classical.choose_spec (hlift m), vp_mul, vp_zpow_p]
    have h1 := add_le_add (le_rfl : ((-B : ℤ) : WithTop ℤ) ≤ _) (hM m hm)
    rw [← WithTop.coe_add] at h1
    simpa using h1
  (p : K0 p k) ^ B * algebraMap (WittVector p k) (K0 p k) (wsum sw hsw)

lemma k0sum_spec (s : ℕ → K0 p k)
    (hs : ∀ B : ℤ, ∃ M : ℕ, ∀ m ≥ M, (B : WithTop ℤ) ≤ vp (s m)) :
    ∀ C : ℤ, ∃ N : ℕ, ∀ M ≥ N, (C : WithTop ℤ) ≤ vp (k0sum s hs - ∑ m ∈ Finset.range M, s m) := by
  have hpne : (p : K0 p k) ≠ 0 := by
    rw [← map_natCast (algebraMap (WittVector p k) (K0 p k))]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (WittVector p k) (K0 p k))).mpr
      (WittVector.p_nonzero p k)
  unfold k0sum
  set B := Classical.choose (k0_exists_lower_bound s hs)
  have hB : ∀ m, (B : WithTop ℤ) ≤ vp (s m) := Classical.choose_spec (k0_exists_lower_bound s hs)
  have hlift : ∀ m, ∃ w : WittVector p k,
      algebraMap (WittVector p k) (K0 p k) w = (p : K0 p k) ^ (-B) * s m := by
    intro m
    rw [← vp_nonneg_iff, vp_mul, vp_zpow_p]
    have hadd := add_le_add (le_rfl : ((-B : ℤ) : WithTop ℤ) ≤ _) (hB m)
    rw [← WithTop.coe_add, neg_add_cancel] at hadd
    exact hadd
  let sw : ℕ → WittVector p k := fun m => Classical.choose (hlift m)
  have hsw_eq : ∀ m, algebraMap (WittVector p k) (K0 p k) (sw m) = (p : K0 p k) ^ (-B) * s m :=
    fun m => Classical.choose_spec (hlift m)
  have hsw : ∀ n : ℕ, ∃ M : ℕ, ∀ m ≥ M, ((n : ℤ) : WithTop ℤ) ≤ valW (sw m) := by
    intro n
    obtain ⟨M, hM⟩ := hs (B + (n : ℤ))
    refine ⟨M, fun m hm => ?_⟩
    rw [← vp_ofW, hsw_eq m, vp_mul, vp_zpow_p]
    have h1 := add_le_add (le_rfl : ((-B : ℤ) : WithTop ℤ) ≤ _) (hM m hm)
    rw [← WithTop.coe_add] at h1
    simpa using h1
  intro C
  let n : ℕ := (C - B).toNat
  obtain ⟨N, hN⟩ := hsw n
  refine ⟨N, fun M hMN => ?_⟩
  have hpart : (p : K0 p k) ^ B * algebraMap (WittVector p k) (K0 p k) (wsum sw hsw) -
      ∑ m ∈ Finset.range M, s m =
      (p : K0 p k) ^ B * algebraMap (WittVector p k) (K0 p k)
        (wsum sw hsw - ∑ m ∈ Finset.range M, sw m) := by
    rw [map_sub, mul_sub, map_sum]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [hsw_eq m, ← mul_assoc, ← zpow_add₀ hpne, add_neg_cancel, zpow_zero, one_mul]
  rw [hpart, vp_mul, vp_zpow_p, vp_ofW]
  have hle := wsum_sub_partial sw hsw n M (fun m hm => hN m (le_trans hMN hm))
  have hadd := add_le_add (le_rfl : (B : WithTop ℤ) ≤ _) hle
  rw [← WithTop.coe_add] at hadd
  refine le_trans ?_ hadd
  exact WithTop.coe_le_coe.mpr (by dsimp [n]; omega)

/-! #### Ramified extension `KExt p k = K0 p k [π] / (π^(p-1) + p)` -/

def piPoly (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] : Polynomial (K0 p k) :=
  Polynomial.X ^ (p - 1) + Polynomial.C (p : K0 p k)

omit [PerfectRing k p] in
lemma piPoly_monic : (piPoly p k).Monic := by
  have hpos : 1 ≤ p - 1 := by have := hp.out.two_le; omega
  unfold piPoly
  rw [Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_X_pow_add_C]
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self, Polynomial.coeff_C, if_neg (by omega), add_zero]

omit [PerfectRing k p] in
lemma piPoly_natDegree : (piPoly p k).natDegree = p - 1 :=
  Polynomial.natDegree_X_pow_add_C

abbrev KExt (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] := AdjoinRoot (piPoly p k)

def piEl : KExt p k := AdjoinRoot.root (piPoly p k)

def ofK0 : K0 p k →+* KExt p k := AdjoinRoot.of (piPoly p k)

def kBasis : Module.Basis (Fin (p - 1)) (K0 p k) (KExt p k) :=
  (AdjoinRoot.powerBasis' (piPoly_monic (p := p) (k := k))).basis.reindex
    (finCongr (piPoly_natDegree (p := p) (k := k)))

omit [PerfectRing k p] in
lemma kBasis_apply (i : Fin (p - 1)) : kBasis (p := p) (k := k) i = piEl ^ i.val := by
  unfold kBasis piEl
  rw [Module.Basis.reindex_apply]
  have h := (AdjoinRoot.powerBasis' (piPoly_monic (p := p) (k := k))).basis_eq_pow
    ((finCongr (piPoly_natDegree (p := p) (k := k))).symm i)
  refine h.trans ?_
  change AdjoinRoot.root (piPoly p k) ^ ((finCongr (piPoly_natDegree (p := p) (k := k))).symm i).val =
    AdjoinRoot.root (piPoly p k) ^ i.val
  congr 1

omit [PerfectRing k p] in
lemma piEl_pow_e : (piEl (p := p) (k := k)) ^ (p - 1) = ofK0 (-(p : K0 p k)) := by
  have h0 : Polynomial.eval₂ (ofK0 (p := p) (k := k)) (piEl (p := p) (k := k)) (piPoly p k) = 0 :=
    AdjoinRoot.eval₂_root (piPoly p k)
  conv at h0 => arg 1; arg 3; unfold piPoly
  rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h0
  rw [map_neg]
  linear_combination h0

def kCoords (a : KExt p k) (i : Fin (p - 1)) : K0 p k :=
  (kBasis (p := p) (k := k)).repr a i

omit [PerfectRing k p] in
lemma kCoords_eq_sum (a : KExt p k) :
    a = ∑ i : Fin (p - 1), ofK0 (kCoords a i) * piEl ^ i.val := by
  conv_lhs => rw [← (kBasis (p := p) (k := k)).sum_repr a]
  apply Finset.sum_congr rfl
  intro i _
  rw [kBasis_apply, Algebra.smul_def]
  rfl

omit [PerfectRing k p] in
lemma kCoords_add (a b : KExt p k) (i : Fin (p - 1)) :
    kCoords (a + b) i = kCoords a i + kCoords b i := by
  simp [kCoords]

omit [PerfectRing k p] in
lemma kCoords_neg (a : KExt p k) (i : Fin (p - 1)) :
    kCoords (-a) i = -kCoords a i := by
  simp [kCoords]

omit [PerfectRing k p] in
lemma kCoords_sub (a b : KExt p k) (i : Fin (p - 1)) :
    kCoords (a - b) i = kCoords a i - kCoords b i := by
  simp [kCoords]

omit [PerfectRing k p] in
lemma kCoords_smul (c : K0 p k) (a : KExt p k) (i : Fin (p - 1)) :
    kCoords (ofK0 c * a) i = c * kCoords a i := by
  have h : ofK0 c * a = c • a := (Algebra.smul_def c a).symm
  rw [h]; simp [kCoords]

omit [PerfectRing k p] in
lemma kCoords_ofK0 (c : K0 p k) (i : Fin (p - 1)) :
    kCoords (ofK0 c) i = if i.val = 0 then c else 0 := by
  have h1 : (1 : KExt p k) = kBasis (p := p) (k := k) ⟨0, by have := hp.out.two_le; omega⟩ := by
    rw [kBasis_apply]; simp
  have hof : ofK0 c = c • kBasis (p := p) (k := k) ⟨0, by have := hp.out.two_le; omega⟩ := by
    rw [← h1, Algebra.smul_def, mul_one]; rfl
  unfold kCoords
  rw [hof, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  by_cases hi : i.val = 0
  · have : (⟨0, by have := hp.out.two_le; omega⟩ : Fin (p - 1)) = i := Fin.ext hi.symm
    rw [if_pos this, if_pos hi, mul_one]
  · have : (⟨0, by have := hp.out.two_le; omega⟩ : Fin (p - 1)) ≠ i := fun h => hi (congrArg Fin.val h).symm
    rw [if_neg this, if_neg hi, mul_zero]

omit [PerfectRing k p] in
lemma kCoords_mul (a b : KExt p k) (r : Fin (p - 1)) :
    kCoords (a * b) r =
      (∑ ij : Fin (p - 1) × Fin (p - 1),
        if ij.1.val + ij.2.val = r.val then kCoords a ij.1 * kCoords b ij.2 else 0) +
      (-(p : K0 p k)) *
      (∑ ij : Fin (p - 1) × Fin (p - 1),
        if ij.1.val + ij.2.val = r.val + (p - 1) then kCoords a ij.1 * kCoords b ij.2 else 0) := by
  have hab : a * b = ∑ ij : Fin (p - 1) × Fin (p - 1),
      (kCoords a ij.1 * kCoords b ij.2) • (piEl (p := p) (k := k) ^ (ij.1.val + ij.2.val)) := by
    conv_lhs => rw [kCoords_eq_sum a, kCoords_eq_sum b]
    rw [Finset.sum_mul, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [Algebra.smul_def, map_mul, pow_add]
    change ofK0 (kCoords a i) * piEl ^ i.val * (ofK0 (kCoords b j) * piEl ^ j.val) =
      ofK0 (kCoords a i) * ofK0 (kCoords b j) * (piEl ^ i.val * piEl ^ j.val)
    ring
  have hpow_repr : ∀ (i j : Fin (p - 1)),
      (kBasis (p := p) (k := k)).repr (piEl ^ (i.val + j.val)) r =
        (if i.val + j.val = r.val then (1 : K0 p k) else 0) +
        (-(p : K0 p k)) * (if i.val + j.val = r.val + (p - 1) then 1 else 0) := by
    intro i j
    have hi := i.isLt; have hj := j.isLt; have hr := r.isLt
    by_cases hlt : i.val + j.val < p - 1
    · have hne2 : i.val + j.val ≠ r.val + (p - 1) := by omega
      rw [if_neg hne2, mul_zero, add_zero]
      have hbas : piEl ^ (i.val + j.val) = kBasis (p := p) (k := k) ⟨i.val + j.val, hlt⟩ := by
        rw [kBasis_apply]
      rw [hbas, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases heq : i.val + j.val = r.val
      · rw [if_pos (Fin.ext heq), if_pos heq]
      · rw [if_neg (fun h => heq (congrArg Fin.val h)), if_neg heq]
    · have hge : p - 1 ≤ i.val + j.val := le_of_not_gt hlt
      have hne1 : i.val + j.val ≠ r.val := by omega
      rw [if_neg hne1, zero_add]
      have hsub_lt : i.val + j.val - (p - 1) < p - 1 := by omega
      have hbas : piEl (p := p) (k := k) ^ (i.val + j.val) =
          (-(p : K0 p k)) • kBasis (p := p) (k := k) ⟨i.val + j.val - (p - 1), hsub_lt⟩ := by
        rw [kBasis_apply, Algebra.smul_def]
        have hexp : i.val + j.val = (p - 1) + (i.val + j.val - (p - 1)) := by omega
        conv_lhs => rw [hexp]
        rw [pow_add, piEl_pow_e]; rfl
      rw [hbas, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      by_cases heq : i.val + j.val = r.val + (p - 1)
      · have hfin : (⟨i.val + j.val - (p - 1), hsub_lt⟩ : Fin (p - 1)) = r := Fin.ext (by dsimp; omega)
        rw [if_pos hfin, if_pos heq]
      · have hfin : (⟨i.val + j.val - (p - 1), hsub_lt⟩ : Fin (p - 1)) ≠ r :=
          fun h => heq (by have := congrArg Fin.val h; dsimp at this; omega)
        rw [if_neg hfin, if_neg heq]
  unfold kCoords
  rw [hab, map_sum, Finsupp.finsetSum_apply]
  simp_rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hpow_repr, mul_add, Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl; intro ij _; split_ifs <;> simp [kCoords]
  · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ij _
    split_ifs
    · simp only [kCoords, mul_one]; ring
    · simp only [mul_zero]

/-- Coordinate valuation `(p - 1) * vp (kCoords a j) + j`. -/
def coordVal (a : KExt p k) (j : Fin (p - 1)) : WithTop ℤ :=
  match vp (kCoords a j) with
  | ⊤ => ⊤
  | (z : ℤ) => ((((p - 1 : ℕ) : ℤ) * z + (j.val : ℤ) : ℤ) : WithTop ℤ)

/-- The π-adic valuation on `KExt p k`, normalized so `vπ piEl = 1`. -/
def vpi (a : KExt p k) : WithTop ℤ :=
  Finset.univ.inf' ⟨⟨0, by have := hp.out.two_le; omega⟩, Finset.mem_univ _⟩ (coordVal a)

lemma vpi_le_coordVal (a : KExt p k) (j : Fin (p - 1)) : vpi a ≤ coordVal a j :=
  Finset.inf'_le _ (Finset.mem_univ j)

lemma le_vpi_iff (a : KExt p k) (b : WithTop ℤ) :
    b ≤ vpi a ↔ ∀ j : Fin (p - 1), b ≤ coordVal a j := by
  constructor
  · intro h j; exact h.trans (vpi_le_coordVal a j)
  · intro h; exact Finset.le_inf' _ _ (fun j _ => h j)

lemma vpi_zero : vpi (p := p) (k := k) 0 = ⊤ := by
  rw [← top_le_iff, le_vpi_iff]
  intro j
  simp [coordVal, kCoords, vp_zero]

lemma vpi_eq_top_iff (a : KExt p k) : vpi a = ⊤ ↔ a = 0 := by
  constructor
  · intro h
    rw [kCoords_eq_sum a]
    apply Finset.sum_eq_zero
    intro j _
    have hj : coordVal a j = ⊤ := top_le_iff.mp (h ▸ vpi_le_coordVal a j)
    have hvp : vp (kCoords a j) = ⊤ := by
      unfold coordVal at hj
      cases hv : vp (kCoords a j) with
      | top => rfl
      | coe z => rw [hv] at hj; exact (WithTop.coe_ne_top hj).elim
    rw [(vp_eq_top_iff _).mp hvp, map_zero, zero_mul]
  · rintro rfl; exact vpi_zero

lemma coordVal_of_eq_top (a : KExt p k) (j : Fin (p - 1)) :
    coordVal a j = ⊤ ↔ kCoords a j = 0 := by
  unfold coordVal
  cases hv : vp (kCoords a j) with
  | top => simp [(vp_eq_top_iff _).mp hv]
  | coe z =>
    have hne : kCoords a j ≠ 0 := fun h => by rw [h, vp_zero] at hv; exact WithTop.top_ne_coe hv
    simp only [hne, iff_false]
    exact WithTop.coe_ne_top

lemma vpi_ofK0 (c : K0 p k) :
    vpi (ofK0 (p := p) (k := k) c) =
      match vp c with
      | ⊤ => ⊤
      | (z : ℤ) => ((((p - 1 : ℕ) : ℤ) * z : ℤ) : WithTop ℤ) := by
  have hepos : 0 < p - 1 := by have := hp.out.two_le; omega
  let j0 : Fin (p - 1) := ⟨0, hepos⟩
  have h0 : coordVal (ofK0 c) j0 = match vp c with
      | ⊤ => ⊤
      | (z : ℤ) => ((((p - 1 : ℕ) : ℤ) * z : ℤ) : WithTop ℤ) := by
    simp [coordVal, kCoords_ofK0, j0]
  rw [← h0]
  apply le_antisymm
  · exact vpi_le_coordVal _ j0
  · rw [le_vpi_iff]
    intro j
    by_cases hj : j.val = 0
    · have : j = j0 := Fin.ext hj; rw [this]
    · have htop : coordVal (ofK0 c) j = ⊤ := by
        rw [coordVal_of_eq_top, kCoords_ofK0, if_neg hj]
      rw [htop]; exact le_top

lemma vpi_one : vpi (p := p) (k := k) 1 = 0 := by
  have h := vpi_ofK0 (p := p) (k := k) 1
  rw [map_one, vp_one, ← WithTop.coe_zero] at h
  simpa using h

lemma vpi_neg (a : KExt p k) : vpi (-a) = vpi a := by
  unfold vpi
  congr 1
  funext j
  simp [coordVal, kCoords_neg, vp_neg]

lemma vpi_add (a b : KExt p k) : min (vpi a) (vpi b) ≤ vpi (a + b) := by
  rw [le_vpi_iff]
  intro j
  let lift : WithTop ℤ → WithTop ℤ := fun w => match w with
    | ⊤ => ⊤
    | (z : ℤ) => ((((p - 1 : ℕ) : ℤ) * z + (j.val : ℤ) : ℤ) : WithTop ℤ)
  have hmono : Monotone lift := by
    intro x y hxy
    cases x with
    | top => rw [top_le_iff.mp hxy]
    | coe zx =>
      cases y with
      | top => exact le_top
      | coe zy =>
        have hle := WithTop.coe_le_coe.mp hxy
        exact WithTop.coe_le_coe.mpr (by nlinarith)
  have ha : min (vpi a) (vpi b) ≤ lift (vp (kCoords a j)) :=
    (min_le_left (vpi a) (vpi b)).trans (vpi_le_coordVal a j)
  have hb : min (vpi a) (vpi b) ≤ lift (vp (kCoords b j)) :=
    (min_le_right (vpi a) (vpi b)).trans (vpi_le_coordVal b j)
  change min (vpi a) (vpi b) ≤ lift (vp (kCoords (a + b) j))
  rw [kCoords_add]
  calc min (vpi a) (vpi b)
      ≤ min (lift (vp (kCoords a j))) (lift (vp (kCoords b j))) := le_min ha hb
    _ = lift (min (vp (kCoords a j)) (vp (kCoords b j))) := (hmono.map_min).symm
    _ ≤ lift (vp (kCoords a j + kCoords b j)) := hmono (vp_add _ _)

lemma vpi_mul (a b : KExt p k) : vpi (a * b) = vpi a + vpi b := by
  by_cases ha : a = 0
  · subst ha; simp [vpi_zero]
  by_cases hb : b = 0
  · subst hb; simp [vpi_zero]
  have hepos : 0 < p - 1 := by have := hp.out.two_le; omega
  -- Unique index achieving minimum coordVal for a and for b
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf'
    ⟨⟨0, hepos⟩, Finset.mem_univ _⟩ (coordVal a)
  obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_inf'
    ⟨⟨0, hepos⟩, Finset.mem_univ _⟩ (coordVal b)
  change vpi a = coordVal a i0 at hi0
  change vpi b = coordVal b j0 at hj0
  have ha_ne : vpi a ≠ ⊤ := mt (vpi_eq_top_iff a).mp ha
  have hb_ne : vpi b ≠ ⊤ := mt (vpi_eq_top_iff b).mp hb
  cases hza : vp (kCoords a i0) with
  | top =>
    exfalso; apply ha_ne; rw [hi0]; simp [coordVal, hza]
  | coe za =>
  cases hzb : vp (kCoords b j0) with
  | top =>
    exfalso; apply hb_ne; rw [hj0]; simp [coordVal, hzb]
  | coe zb =>
  have hval_a : vpi a = ((((p - 1 : ℕ) : ℤ) * za + (i0.val : ℤ) : ℤ) : WithTop ℤ) := by
    rw [hi0]; simp [coordVal, hza]
  have hval_b : vpi b = ((((p - 1 : ℕ) : ℤ) * zb + (j0.val : ℤ) : ℤ) : WithTop ℤ) := by
    rw [hj0]; simp [coordVal, hzb]
  -- Strict inequality for i ≠ i0 and j ≠ j0 (residues mod (p - 1) are distinct!)
  have ha_strict : ∀ i : Fin (p - 1), i ≠ i0 → vpi a < coordVal a i := by
    intro i hne
    apply lt_of_le_of_ne (vpi_le_coordVal a i)
    intro heq
    rw [hval_a] at heq
    unfold coordVal at heq
    cases hvi : vp (kCoords a i) with
    | top => rw [hvi] at heq; exact WithTop.coe_ne_top heq
    | coe zi =>
      rw [hvi] at heq
      have hzinj := WithTop.coe_injective heq
      have hmod : (i0.val : ℤ) % ((p - 1 : ℕ) : ℤ) = (i.val : ℤ) % ((p - 1 : ℕ) : ℤ) := by
        have h1 : (((p - 1 : ℕ) : ℤ) * za + (i0.val : ℤ)) % ((p - 1 : ℕ) : ℤ) =
            (((p - 1 : ℕ) : ℤ) * zi + (i.val : ℤ)) % ((p - 1 : ℕ) : ℤ) := by rw [hzinj]
        simpa [Int.mul_add_emod_self_left] using h1
      rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast i0.isLt),
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast i.isLt)] at hmod
      exact hne (Fin.ext (by omega))
  have hb_strict : ∀ j : Fin (p - 1), j ≠ j0 → vpi b < coordVal b j := by
    intro j hne
    apply lt_of_le_of_ne (vpi_le_coordVal b j)
    intro heq
    rw [hval_b] at heq
    unfold coordVal at heq
    cases hvj : vp (kCoords b j) with
    | top => rw [hvj] at heq; exact WithTop.coe_ne_top heq
    | coe zj =>
      rw [hvj] at heq
      have hzinj := WithTop.coe_injective heq
      have hmod : (j0.val : ℤ) % ((p - 1 : ℕ) : ℤ) = (j.val : ℤ) % ((p - 1 : ℕ) : ℤ) := by
        have h1 : (((p - 1 : ℕ) : ℤ) * zb + (j0.val : ℤ)) % ((p - 1 : ℕ) : ℤ) =
            (((p - 1 : ℕ) : ℤ) * zj + (j.val : ℤ)) % ((p - 1 : ℕ) : ℤ) := by rw [hzinj]
        simpa [Int.mul_add_emod_self_left] using h1
      rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast j0.isLt),
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast j.isLt)] at hmod
      exact hne (Fin.ext (by omega))
  have hvp_pq : ∀ q : ℕ, vp (p := p) (k := k) ((-(p : K0 p k)) ^ q) = ((q : ℤ) : WithTop ℤ) := by
    intro q
    induction q with
    | zero => simpa using vp_one
    | succ q ih =>
      rw [pow_succ, vp_mul, ih, vp_neg, vp_p, ← WithTop.coe_one, ← WithTop.coe_add]
      norm_cast
  -- Helper: valuation bound on each term contributing to coordinate r
  have hterm_val : ∀ (r : Fin (p - 1)) (ij : Fin (p - 1) × Fin (p - 1)) (q : ℕ),
      ij.1.val + ij.2.val = r.val + q * (p - 1) →
      vpi a + vpi b ≤
        match vp ((-(p : K0 p k)) ^ q * (kCoords a ij.1 * kCoords b ij.2)) with
        | ⊤ => ⊤
        | (z : ℤ) => ((((p - 1 : ℕ) : ℤ) * z + (r.val : ℤ) : ℤ) : WithTop ℤ) := by
    intro r ij q hsum
    have h1 := vpi_le_coordVal a ij.1
    have h2 := vpi_le_coordVal b ij.2
    rw [vp_mul, vp_mul, hvp_pq q]
    unfold coordVal at h1 h2
    cases hvi : vp (kCoords a ij.1) with
    | top => simp
    | coe zi =>
    cases hvj : vp (kCoords b ij.2) with
    | top => simp
    | coe zj =>
      rw [hvi] at h1; rw [hvj] at h2
      rw [← WithTop.coe_add, ← WithTop.coe_add]
      have hadd := add_le_add h1 h2
      rw [← WithTop.coe_add] at hadd
      refine hadd.trans (WithTop.coe_le_coe.mpr ?_)
      have hsumZ : (ij.1.val : ℤ) + (ij.2.val : ℤ) = (r.val : ℤ) + (q : ℤ) * ((p - 1 : ℕ) : ℤ) := by
        exact_mod_cast hsum
      linarith
  have hterm_strict : ∀ (r : Fin (p - 1)) (ij : Fin (p - 1) × Fin (p - 1)) (q : ℕ),
      ij.1.val + ij.2.val = r.val + q * (p - 1) → ij ≠ (i0, j0) →
      vpi a + vpi b <
        match vp ((-(p : K0 p k)) ^ q * (kCoords a ij.1 * kCoords b ij.2)) with
        | ⊤ => ⊤
        | (z : ℤ) => ((((p - 1 : ℕ) : ℤ) * z + (r.val : ℤ) : ℤ) : WithTop ℤ) := by
    intro r ij q hsum hne
    have h1 := vpi_le_coordVal a ij.1
    have h2 := vpi_le_coordVal b ij.2
    have hlt_sum : vpi a + vpi b < coordVal a ij.1 + coordVal b ij.2 := by
      by_cases hi : ij.1 = i0
      · have hj : ij.2 ≠ j0 := fun h => hne (Prod.ext hi h)
        have h2' := hb_strict ij.2 hj
        cases hc1 : coordVal a ij.1 with
        | top =>
          rw [hval_a, hval_b, ← WithTop.coe_add, WithTop.top_add]
          exact WithTop.coe_lt_top _
        | coe c1 =>
          rw [hc1] at h1
          cases hc2 : coordVal b ij.2 with
          | top =>
            rw [hval_a, hval_b, ← WithTop.coe_add, WithTop.add_top]
            exact WithTop.coe_lt_top _
          | coe c2 =>
            rw [hc2] at h2'
            have h1' := WithTop.coe_le_coe.mp (hval_a ▸ h1)
            have h2'' := WithTop.coe_lt_coe.mp (hval_b ▸ h2')
            rw [hval_a, hval_b, ← WithTop.coe_add, ← WithTop.coe_add]
            exact WithTop.coe_lt_coe.mpr (by linarith)
      · have h1' := ha_strict ij.1 hi
        cases hc2 : coordVal b ij.2 with
        | top =>
          rw [hval_a, hval_b, ← WithTop.coe_add, WithTop.add_top]
          exact WithTop.coe_lt_top _
        | coe c2 =>
          rw [hc2] at h2
          cases hc1 : coordVal a ij.1 with
          | top =>
            rw [hval_a, hval_b, ← WithTop.coe_add, WithTop.top_add]
            exact WithTop.coe_lt_top _
          | coe c1 =>
            rw [hc1] at h1'
            have h1'' := WithTop.coe_lt_coe.mp (hval_a ▸ h1')
            have h2' := WithTop.coe_le_coe.mp (hval_b ▸ h2)
            rw [hval_a, hval_b, ← WithTop.coe_add, ← WithTop.coe_add]
            exact WithTop.coe_lt_coe.mpr (by linarith)
    rw [vp_mul, vp_mul, hvp_pq q]
    unfold coordVal at hlt_sum
    cases hvi : vp (kCoords a ij.1) with
    | top => rw [hval_a, hval_b, ← WithTop.coe_add]; exact WithTop.coe_lt_top _
    | coe zi =>
    cases hvj : vp (kCoords b ij.2) with
    | top => rw [hval_a, hval_b, ← WithTop.coe_add]; exact WithTop.coe_lt_top _
    | coe zj =>
      rw [hvi, hvj, ← WithTop.coe_add] at hlt_sum
      rw [← WithTop.coe_add, ← WithTop.coe_add]
      dsimp only
      have hsumZ : (ij.1.val : ℤ) + (ij.2.val : ℤ) = (r.val : ℤ) + (q : ℤ) * ((p - 1 : ℕ) : ℤ) := by
        exact_mod_cast hsum
      have heq_rhs : ((((p - 1 : ℕ) : ℤ) * (q + (zi + zj)) + (r.val : ℤ) : ℤ) : WithTop ℤ) =
          ((((p - 1 : ℕ) : ℤ) * zi + (ij.1.val : ℤ) + (((p - 1 : ℕ) : ℤ) * zj + (ij.2.val : ℤ)) : ℤ) : WithTop ℤ) := by
        congr 1; linarith
      rw [heq_rhs]
      exact hlt_sum
  -- Helper: vp bound on sums in K0
  have hvp_sum_ge : ∀ {ι : Type} (S : Finset ι) (f : ι → K0 p k) (B : WithTop ℤ),
      (∀ x ∈ S, B ≤ vp (f x)) → B ≤ vp (∑ x ∈ S, f x) := by
    intro ι S f B
    induction S using Finset.induction_on with
    | empty => intro _; simp [vp_zero]
    | @insert x S hx ih =>
      intro h
      rw [Finset.sum_insert hx]
      exact (le_min (h x (Finset.mem_insert_self x S))
        (ih (fun y hy => h y (Finset.mem_insert_of_mem hy)))).trans (vp_add _ _)
  -- Helper: convert coordVal lower bound to vp lower bound
  let Tval : ℤ := ((p - 1 : ℕ) : ℤ) * za + (i0.val : ℤ) + (((p - 1 : ℕ) : ℤ) * zb + (j0.val : ℤ))
  have hvab_eq : vpi a + vpi b = (Tval : WithTop ℤ) := by
    rw [hval_a, hval_b, ← WithTop.coe_add]
  -- Define the unique winning residue r0 and quotient q0
  let r0 : Fin (p - 1) := ⟨(i0.val + j0.val) % (p - 1), Nat.mod_lt _ hepos⟩
  let q0 : ℕ := (i0.val + j0.val) / (p - 1)
  have hq0_le : q0 = 0 ∨ q0 = 1 := by
    have hi0lt := i0.isLt; have hj0lt := j0.isLt
    have hlt2 : i0.val + j0.val < (p - 1) * 2 := by omega
    have hq2 : q0 < 2 := Nat.div_lt_of_lt_mul hlt2
    cases hq : q0 with
    | zero => exact Or.inl rfl
    | succ m =>
      rw [hq] at hq2
      exact Or.inr (by omega)
  have hr0_sum : i0.val + j0.val = r0.val + q0 * (p - 1) := by
    dsimp [r0, q0]
    have hmd := Nat.mod_add_div (i0.val + j0.val) (p - 1)
    rw [mul_comm (p - 1)] at hmd
    exact hmd.symm
  -- Helper: for any r, rewrite kCoords (a * b) r as a single sum over Fin (p-1) × Fin (p-1)
  let term (r : Fin (p - 1)) (ij : Fin (p - 1) × Fin (p - 1)) : K0 p k :=
    if ij.1.val + ij.2.val = r.val then kCoords a ij.1 * kCoords b ij.2
    else if ij.1.val + ij.2.val = r.val + (p - 1) then
      (-(p : K0 p k)) * (kCoords a ij.1 * kCoords b ij.2)
    else 0
  have hkCoords_sum : ∀ r : Fin (p - 1), kCoords (a * b) r = ∑ ij, term r ij := by
    intro r
    rw [kCoords_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ij _
    dsimp only [term]
    by_cases h1 : ij.1.val + ij.2.val = r.val
    · have h2 : ij.1.val + ij.2.val ≠ r.val + (p - 1) := by omega
      rw [if_pos h1, if_neg h2, if_pos h1, mul_zero, add_zero]
    · by_cases h2 : ij.1.val + ij.2.val = r.val + (p - 1)
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, zero_add]
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, mul_zero, add_zero]
  -- Bound vpi a + vpi b ≤ vpi (a * b)
  apply le_antisymm
  · -- Upper bound: vpi (a * b) ≤ coordVal (a * b) r0 = vpi a + vpi b
    refine (vpi_le_coordVal (a * b) r0).trans ?_
    unfold coordVal
    rw [hkCoords_sum r0, ← Finset.add_sum_erase _ _ (Finset.mem_univ (i0, j0))]
    -- Valuation of the winning term (i0, j0) is exactly za + zb + q0
    have hwin : vp (term r0 (i0, j0)) = ((za + zb + (q0 : ℤ) : ℤ) : WithTop ℤ) := by
      dsimp only [term]
      rcases hq0_le with hq0 | hq0
      · have h1 : i0.val + j0.val = r0.val := by rw [hq0] at hr0_sum; omega
        rw [if_pos h1, vp_mul, hza, hzb, ← WithTop.coe_add]
        simp [hq0]
      · have h2 : i0.val + j0.val = r0.val + (p - 1) := by rw [hq0] at hr0_sum; omega
        have h1 : i0.val + j0.val ≠ r0.val := by omega
        rw [if_neg h1, if_pos h2, vp_mul, vp_neg, vp_p, vp_mul, hza, hzb,
          ← WithTop.coe_one, ← WithTop.coe_add, ← WithTop.coe_add]
        congr 1; rw [hq0]; push_cast; ring
    -- Every other term has strictly larger vp (≥ za + zb + q0 + 1)
    have hrest : (((za + zb + (q0 : ℤ) + 1 : ℤ) : WithTop ℤ)) ≤
        vp (∑ ij ∈ Finset.univ.erase (i0, j0), term r0 ij) := by
      apply hvp_sum_ge
      intro ij hij
      have hne : ij ≠ (i0, j0) := (Finset.mem_erase.mp hij).1
      dsimp only [term]
      split_ifs with h1 h2
      · have hs := hterm_strict r0 ij 0 (by omega) hne
        simp only [pow_zero, one_mul] at hs
        rw [hvab_eq] at hs
        cases hvt : vp (kCoords a ij.1 * kCoords b ij.2) with
        | top => exact le_top
        | coe z =>
          rw [hvt] at hs
          have hltZ := WithTop.coe_lt_coe.mp hs
          apply WithTop.coe_le_coe.mpr
          have hr0Z : (i0.val : ℤ) + (j0.val : ℤ) = (r0.val : ℤ) + (q0 : ℤ) * ((p - 1 : ℕ) : ℤ) := by
            exact_mod_cast hr0_sum
          dsimp [Tval] at hltZ
          nlinarith
      · have hs := hterm_strict r0 ij 1 (by omega) hne
        simp only [pow_one] at hs
        rw [hvab_eq] at hs
        cases hvt : vp (-(p : K0 p k) * (kCoords a ij.1 * kCoords b ij.2)) with
        | top => exact le_top
        | coe z =>
          rw [hvt] at hs
          have hltZ := WithTop.coe_lt_coe.mp hs
          apply WithTop.coe_le_coe.mpr
          have hr0Z : (i0.val : ℤ) + (j0.val : ℤ) = (r0.val : ℤ) + (q0 : ℤ) * ((p - 1 : ℕ) : ℤ) := by
            exact_mod_cast hr0_sum
          dsimp [Tval] at hltZ
          nlinarith
      · rw [vp_zero]; exact le_top
    have hlt_win : vp (term r0 (i0, j0)) < vp (∑ ij ∈ Finset.univ.erase (i0, j0), term r0 ij) := by
      rw [hwin]
      exact (WithTop.coe_lt_coe.mpr (by omega)).trans_le hrest
    have hvp_r0 := vp_add_eq_left_of_lt hlt_win
    rw [hwin] at hvp_r0
    rw [hvp_r0, hvab_eq]
    apply WithTop.coe_le_coe.mpr
    have hr0Z : (i0.val : ℤ) + (j0.val : ℤ) = (r0.val : ℤ) + (q0 : ℤ) * ((p - 1 : ℕ) : ℤ) := by
      exact_mod_cast hr0_sum
    dsimp [Tval]; linarith
  · -- Lower bound: vpi a + vpi b ≤ coordVal (a * b) r for every r
    rw [le_vpi_iff]
    intro r
    rw [hvab_eq]
    unfold coordVal
    rw [hkCoords_sum r]
    let eZ : ℤ := ((p - 1 : ℕ) : ℤ)
    let zr : ℤ := -((-(Tval - (r.val : ℤ))) / eZ)
    have heZpos : (0 : ℤ) < eZ := Nat.cast_pos.mpr hepos
    have hzr_ge : Tval ≤ eZ * zr + (r.val : ℤ) := by
      have hdiv := Int.mul_ediv_add_emod (-(Tval - (r.val : ℤ))) eZ
      have hrem : 0 ≤ (-(Tval - (r.val : ℤ))) % eZ := Int.emod_nonneg _ (ne_of_gt heZpos)
      dsimp only [zr]
      nlinarith
    have hzr_le : ∀ z : ℤ, Tval ≤ eZ * z + (r.val : ℤ) → zr ≤ z := by
      intro z hz
      have hq := Int.le_ediv_of_mul_le heZpos (by linarith : (-z) * eZ ≤ -(Tval - (r.val : ℤ)))
      dsimp only [zr]; omega
    have hsum_zr : (zr : WithTop ℤ) ≤ vp (∑ ij, term r ij) := by
      apply hvp_sum_ge
      intro ij _
      dsimp only [term]
      split_ifs with h1 h2
      · have hle := hterm_val r ij 0 (by omega)
        simp only [pow_zero, one_mul, hvab_eq] at hle
        cases hvt : vp (kCoords a ij.1 * kCoords b ij.2) with
        | top => exact le_top
        | coe z =>
          rw [hvt] at hle
          exact WithTop.coe_le_coe.mpr (hzr_le z (WithTop.coe_le_coe.mp hle))
      · have hle := hterm_val r ij 1 (by omega)
        simp only [pow_one, hvab_eq] at hle
        cases hvt : vp (-(p : K0 p k) * (kCoords a ij.1 * kCoords b ij.2)) with
        | top => exact le_top
        | coe z =>
          rw [hvt] at hle
          exact WithTop.coe_le_coe.mpr (hzr_le z (WithTop.coe_le_coe.mp hle))
      · rw [vp_zero]; exact le_top
    cases hvs : vp (∑ ij, term r ij) with
    | top => exact le_top
    | coe z =>
      rw [hvs] at hsum_zr
      have hzz : zr ≤ z := WithTop.coe_le_coe.mp hsum_zr
      exact WithTop.coe_le_coe.mpr (by dsimp [eZ] at hzr_ge; nlinarith)

lemma vpi_piEl : vpi (piEl (p := p) (k := k)) = 1 := by
  have hepos : 0 < p - 1 := by have := hp.out.two_le; omega
  have hpi_ne : piEl (p := p) (k := k) ≠ 0 := by
    intro h0
    have hpe := piEl_pow_e (p := p) (k := k)
    rw [h0, zero_pow (by omega)] at hpe
    have hv := congrArg (vpi (p := p) (k := k)) hpe
    rw [vpi_zero, map_neg, vpi_neg, vpi_ofK0, vp_p] at hv
    exact WithTop.top_ne_coe hv
  cases hv : vpi (piEl (p := p) (k := k)) with
  | top => exact (hpi_ne ((vpi_eq_top_iff _).mp hv)).elim
  | coe z =>
    have hpow : ∀ n : ℕ, vpi ((piEl (p := p) (k := k)) ^ n) = (((n : ℤ) * z : ℤ) : WithTop ℤ) := by
      intro n
      induction n with
      | zero => simpa using vpi_one
      | succ n ih =>
        rw [pow_succ, vpi_mul, ih, hv, ← WithTop.coe_add]
        congr 1; push_cast; ring
    have hpe := congrArg (vpi (p := p) (k := k)) (piEl_pow_e (p := p) (k := k))
    rw [hpow (p - 1), map_neg, vpi_neg, vpi_ofK0, vp_p] at hpe
    have hz := WithTop.coe_injective hpe
    have heZ : ((p - 1 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (by omega : p - 1 ≠ 0)
    have hz1 : z = 1 := mul_left_cancel₀ heZ (by linarith)
    rw [hz1]; rfl

lemma kExt_isDomain : IsDomain (KExt p k) := by
  have : Nontrivial (KExt p k) := ⟨⟨1, 0, fun h => by
    have := congrArg (vpi (p := p) (k := k)) h
    rw [vpi_one, vpi_zero] at this
    exact WithTop.coe_ne_top this⟩⟩
  have : NoZeroDivisors (KExt p k) := ⟨fun {a b} hab => by
    by_contra h
    push Not at h
    have ha : vpi a ≠ ⊤ := mt (vpi_eq_top_iff a).mp h.1
    have hb : vpi b ≠ ⊤ := mt (vpi_eq_top_iff b).mp h.2
    have hab' := congrArg (vpi (p := p) (k := k)) hab
    rw [vpi_mul, vpi_zero] at hab'
    cases hva : vpi a with
    | top => exact ha hva
    | coe za =>
    cases hvb : vpi b with
    | top => exact hb hvb
    | coe zb =>
      rw [hva, hvb, ← WithTop.coe_add] at hab'
      exact WithTop.coe_ne_top hab'⟩
  exact NoZeroDivisors.to_isDomain (KExt p k)

lemma piPoly_irreducible : Irreducible (piPoly p k) := by
  have : IsDomain (Polynomial (K0 p k) ⧸ Ideal.span {piPoly p k}) := kExt_isDomain
  have hprime : (Ideal.span {piPoly p k}).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime (Ideal.span {piPoly p k})).mp this
  have hne : piPoly p k ≠ 0 := (piPoly_monic (p := p) (k := k)).ne_zero
  exact ((Ideal.span_singleton_prime hne).mp hprime).irreducible

scoped instance instFactIrredPiPoly : Fact (Irreducible (piPoly p k)) := ⟨piPoly_irreducible⟩

lemma kExt_charZero : CharZero (KExt p k) := by
  have hinj : Function.Injective (ofK0 (p := p) (k := k)) := by
    intro x y hxy
    have h := congrArg (fun z => kCoords z ⟨0, by have := hp.out.two_le; omega⟩) hxy
    simpa [kCoords_ofK0] using h
  refine ⟨fun a b hab => ?_⟩
  apply Nat.cast_injective (R := K0 p k)
  apply hinj
  simpa using hab

scoped instance instCharZeroKExt : CharZero (KExt p k) := kExt_charZero

def ofW : WittVector p k →+* KExt p k :=
  (ofK0 (p := p) (k := k)).comp (algebraMap (WittVector p k) (K0 p k))

lemma vpi_ofW (w : WittVector p k) :
    vpi (ofW (p := p) (k := k) w) =
      match valW w with
      | ⊤ => ⊤
      | (z : ℤ) => ((((p - 1 : ℕ) : ℤ) * z : ℤ) : WithTop ℤ) := by
  simp [ofW, vpi_ofK0, vp_ofW]

lemma vpi_ofW_nonneg (w : WittVector p k) : (0 : WithTop ℤ) ≤ vpi (ofW (p := p) (k := k) w) := by
  rw [vpi_ofW]
  have h0 := valW_nonneg w
  cases hv : valW w with
  | top => exact le_top
  | coe z =>
    rw [hv] at h0
    have hz : 0 ≤ z := WithTop.coe_le_coe.mp h0
    exact WithTop.coe_le_coe.mpr (by nlinarith)

lemma vpi_pow (a : KExt p k) (n : ℕ) :
    vpi (a ^ n) =
      match vpi a with
      | ⊤ => if n = 0 then 0 else ⊤
      | (z : ℤ) => (((n : ℤ) * z : ℤ) : WithTop ℤ) := by
  induction n with
  | zero => cases vpi a <;> simp [vpi_one]
  | succ n ih =>
    rw [pow_succ, vpi_mul, ih]
    cases hv : vpi a with
    | top =>
      cases n with
      | zero => simp
      | succ m => simp
    | coe z =>
      rw [← WithTop.coe_add]
      congr 1; push_cast; ring

lemma vpi_piEl_pow (n : ℕ) : vpi ((piEl (p := p) (k := k)) ^ n) = ((n : ℤ) : WithTop ℤ) := by
  rw [vpi_pow, vpi_piEl, ← WithTop.coe_one]
  simp

lemma vpi_nat (n : ℕ) (hn : n ≠ 0) :
    vpi (p := p) (k := k) (n : KExt p k) =
      ((((p - 1 : ℕ) : ℤ) * (padicValNat p n : ℤ) : ℤ) : WithTop ℤ) := by
  have hcast : (n : KExt p k) = ofW (p := p) (k := k) (n : WittVector p k) := by simp [ofW]
  rw [hcast, vpi_ofW, valW_nat n hn]

lemma vpi_p : vpi (p := p) (k := k) (p : KExt p k) = (((p - 1 : ℕ) : ℤ) : WithTop ℤ) := by
  have h := vpi_nat (p := p) (k := k) p hp.out.ne_zero
  rw [padicValNat.self hp.out.one_lt] at h
  simpa using h

lemma vpi_add_eq_left_of_lt {a b : KExt p k} (hlt : vpi a < vpi b) : vpi (a + b) = vpi a := by
  apply le_antisymm
  · by_contra hgt
    have hlt' : vpi a < vpi (a + b) := lt_of_not_ge hgt
    have ha : a = (a + b) + (-b) := by ring
    have hle := vpi_add (a + b) (-b)
    rw [← ha, vpi_neg] at hle
    exact (not_lt_of_ge hle) (lt_min hlt' hlt)
  · exact (le_min le_rfl hlt.le).trans (vpi_add a b)

lemma vpi_inv {a : KExt p k} (ha : a ≠ 0) (z : ℤ) (hv : vpi a = (z : WithTop ℤ)) :
    vpi a⁻¹ = ((-z : ℤ) : WithTop ℤ) := by
  have h1 : vpi a + vpi a⁻¹ = 0 := by
    rw [← vpi_mul, mul_inv_cancel₀ ha, vpi_one]
  rw [hv] at h1
  cases hv' : vpi a⁻¹ with
  | top => rw [hv'] at h1; exact (WithTop.top_ne_coe h1).elim
  | coe w =>
    rw [hv', ← WithTop.coe_add] at h1
    have hw := WithTop.coe_injective h1
    congr 1; omega

lemma vpi_div {a b : KExt p k} (hb : b ≠ 0) (zb : ℤ) (hvb : vpi b = (zb : WithTop ℤ)) :
    vpi (a / b) = vpi a + ((-zb : ℤ) : WithTop ℤ) := by
  rw [div_eq_mul_inv, vpi_mul, vpi_inv hb zb hvb]

lemma vpi_int_bound (m : ℤ) (r : ℕ) (hm : m ≠ 0)
    (hle : (((p - 1) * r : ℕ) : WithTop ℤ) ≤ vpi (p := p) (k := k) (m : KExt p k)) :
    p ^ r ≤ m.natAbs := by
  have hepos : 0 < p - 1 := by have := hp.out.two_le; omega
  have hcast : (m : KExt p k) = ofK0 (algebraMap (WittVector p k) (K0 p k) (m : WittVector p k)) := by
    simp
  rw [hcast, vpi_ofK0, vp_ofW] at hle
  apply valW_int_bound (p := p) (k := k) m r hm
  cases hv : valW (p := p) (k := k) (m : WittVector p k) with
  | top => exact le_top
  | coe z =>
    rw [hv] at hle
    have h1 := WithTop.coe_le_coe.mp hle
    apply WithTop.coe_le_coe.mpr
    have heZ : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by exact_mod_cast hepos
    push_cast at h1
    nlinarith

/-! #### Infinite sums (`ksum`) in `KExt p k` -/

def ksum (s : ℕ → KExt p k)
    (hs : ∀ B : ℤ, ∃ M : ℕ, ∀ m ≥ M, (B : WithTop ℤ) ≤ vpi (s m)) : KExt p k :=
  ∑ j : Fin (p - 1),
    ofK0 (k0sum (fun m => kCoords (s m) j) (fun B => by
      obtain ⟨M, hM⟩ := hs (((p - 1 : ℕ) : ℤ) * B + (j.val : ℤ))
      refine ⟨M, fun m hm => ?_⟩
      have hle := (hM m hm).trans (vpi_le_coordVal (s m) j)
      unfold coordVal at hle
      cases hv : vp (kCoords (s m) j) with
      | top => exact le_top
      | coe z =>
        rw [hv] at hle
        have h1 := WithTop.coe_le_coe.mp hle
        have hepos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by have := hp.out.two_le; omega
        exact WithTop.coe_le_coe.mpr (by nlinarith))) * piEl ^ j.val

lemma ksum_spec (s : ℕ → KExt p k)
    (hs : ∀ B : ℤ, ∃ M : ℕ, ∀ m ≥ M, (B : WithTop ℤ) ≤ vpi (s m)) :
    ∀ C : ℤ, ∃ N : ℕ, ∀ M ≥ N, (C : WithTop ℤ) ≤ vpi (ksum s hs - ∑ m ∈ Finset.range M, s m) := by
  intro C
  have hepos : 0 < p - 1 := by have := hp.out.two_le; omega
  have hcoord_conv : ∀ j : Fin (p - 1), ∀ B : ℤ, ∃ M : ℕ, ∀ m ≥ M,
      (B : WithTop ℤ) ≤ vp (kCoords (s m) j) := by
    intro j B
    obtain ⟨M, hM⟩ := hs (((p - 1 : ℕ) : ℤ) * B + (j.val : ℤ))
    refine ⟨M, fun m hm => ?_⟩
    have hle := (hM m hm).trans (vpi_le_coordVal (s m) j)
    unfold coordVal at hle
    cases hv : vp (kCoords (s m) j) with
    | top => exact le_top
    | coe z =>
      rw [hv] at hle
      have h1 := WithTop.coe_le_coe.mp hle
      have heZ : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by exact_mod_cast hepos
      exact WithTop.coe_le_coe.mpr (by nlinarith)
  have hksum_coord : ∀ j : Fin (p - 1),
      kCoords (ksum s hs) j = k0sum (fun m => kCoords (s m) j) (hcoord_conv j) := by
    intro j
    unfold ksum
    have hrepr : ∀ f : Fin (p - 1) → K0 p k,
        kCoords (∑ i : Fin (p - 1), ofK0 (f i) * piEl ^ i.val) j = f j := by
      intro f
      unfold kCoords
      have hsum : (∑ i : Fin (p - 1), ofK0 (f i) * piEl ^ i.val) =
          ∑ i : Fin (p - 1), f i • kBasis (p := p) (k := k) i := by
        apply Finset.sum_congr rfl; intro i _; rw [kBasis_apply, Algebra.smul_def]; rfl
      rw [hsum, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single j]
      · simp [Module.Basis.repr_self]
      · intro i _ hij; simp [Module.Basis.repr_self, hij]
      · intro h; exact (h (Finset.mem_univ j)).elim
    exact hrepr _
  -- Choose N large enough for all j : Fin (p - 1) simultaneously
  let B0 : ℤ := |C| + 1
  have hjN : ∀ j : Fin (p - 1), ∃ Nj : ℕ, ∀ M ≥ Nj,
      (B0 : WithTop ℤ) ≤ vp (kCoords (ksum s hs) j - ∑ m ∈ Finset.range M, kCoords (s m) j) := by
    intro j
    rw [hksum_coord j]
    exact k0sum_spec (fun m => kCoords (s m) j) (hcoord_conv j) B0
  let N := (Finset.univ : Finset (Fin (p - 1))).sup (fun j => Classical.choose (hjN j))
  refine ⟨N, fun M hMN => ?_⟩
  rw [le_vpi_iff]
  intro j
  have hNj : Classical.choose (hjN j) ≤ M :=
    (Finset.le_sup (f := fun j => Classical.choose (hjN j)) (Finset.mem_univ j)).trans hMN
  have hvpj := Classical.choose_spec (hjN j) M hNj
  have hcoord_sub : kCoords (ksum s hs - ∑ m ∈ Finset.range M, s m) j =
      kCoords (ksum s hs) j - ∑ m ∈ Finset.range M, kCoords (s m) j := by
    rw [kCoords_sub]
    congr 1
    unfold kCoords
    rw [map_sum, Finsupp.finsetSum_apply]
  unfold coordVal
  rw [hcoord_sub]
  cases hv : vp (kCoords (ksum s hs) j - ∑ m ∈ Finset.range M, kCoords (s m) j) with
  | top => exact le_top
  | coe z =>
    rw [hv] at hvpj
    have hz := WithTop.coe_le_coe.mp hvpj
    apply WithTop.coe_le_coe.mpr
    have hCB : C ≤ B0 := (le_abs_self C).trans (by dsimp [B0]; omega)
    have hB0pos : 0 ≤ B0 := by dsimp [B0]; positivity
    have he1 : (1 : ℤ) ≤ ((p - 1 : ℕ) : ℤ) := by exact_mod_cast hepos
    nlinarith

lemma ksum_unique {s : ℕ → KExt p k}
    (hs : ∀ B : ℤ, ∃ M : ℕ, ∀ m ≥ M, (B : WithTop ℤ) ≤ vpi (s m))
    {L : KExt p k}
    (hL : ∀ C : ℤ, ∃ N : ℕ, ∀ M ≥ N, (C : WithTop ℤ) ≤ vpi (L - ∑ m ∈ Finset.range M, s m)) :
    ksum s hs = L := by
  suffices h0 : ksum s hs - L = 0 from sub_eq_zero.mp h0
  rw [← vpi_eq_top_iff]
  by_contra hne
  cases hv : vpi (ksum s hs - L) with
  | top => exact hne hv
  | coe z =>
    obtain ⟨N1, hN1⟩ := ksum_spec s hs (z + 1)
    obtain ⟨N2, hN2⟩ := hL (z + 1)
    let M := max N1 N2
    have h1 := hN1 M (le_max_left _ _)
    have h2 := hN2 M (le_max_right _ _)
    have hdiff : ksum s hs - L =
        (ksum s hs - ∑ m ∈ Finset.range M, s m) + (-(L - ∑ m ∈ Finset.range M, s m)) := by ring
    have hle := (le_min h1 (by rwa [vpi_neg])).trans (vpi_add _ _)
    rw [← hdiff, hv] at hle
    have := WithTop.coe_le_coe.mp hle
    omega

lemma vpi_finset_sum_ge {ι : Type*} (S : Finset ι) (f : ι → KExt p k) (B : WithTop ℤ)
    (h : ∀ i ∈ S, B ≤ vpi (f i)) : B ≤ vpi (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simp [vpi_zero]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (le_min (h a (Finset.mem_insert_self a S))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))).trans (vpi_add _ _)

lemma ksum_val_ge {s : ℕ → KExt p k}
    (hs : ∀ B : ℤ, ∃ M : ℕ, ∀ m ≥ M, (B : WithTop ℤ) ≤ vpi (s m))
    {B : ℤ} (hB : ∀ m : ℕ, (B : WithTop ℤ) ≤ vpi (s m)) :
    (B : WithTop ℤ) ≤ vpi (ksum s hs) := by
  obtain ⟨N, hN⟩ := ksum_spec s hs B
  have h1 := hN N le_rfl
  have h2 : (B : WithTop ℤ) ≤ vpi (∑ m ∈ Finset.range N, s m) :=
    vpi_finset_sum_ge _ _ _ (fun m _ => hB m)
  have heq : ksum s hs = (ksum s hs - ∑ m ∈ Finset.range N, s m) + ∑ m ∈ Finset.range N, s m := by
    ring
  rw [heq]
  exact (le_min h1 h2).trans (vpi_add _ _)

lemma ksum_add {s t : ℕ → KExt p k}
    (hs : ∀ B : ℤ, ∃ M : ℕ, ∀ m ≥ M, (B : WithTop ℤ) ≤ vpi (s m))
    (ht : ∀ B : ℤ, ∃ M : ℕ, ∀ m ≥ M, (B : WithTop ℤ) ≤ vpi (t m))
    (hst : ∀ B : ℤ, ∃ M : ℕ, ∀ m ≥ M, (B : WithTop ℤ) ≤ vpi (s m + t m)) :
    ksum (fun m => s m + t m) hst = ksum s hs + ksum t ht := by
  apply ksum_unique
  intro C
  obtain ⟨N1, hN1⟩ := ksum_spec s hs C
  obtain ⟨N2, hN2⟩ := ksum_spec t ht C
  refine ⟨max N1 N2, fun M hM => ?_⟩
  have h1 := hN1 M (le_trans (le_max_left _ _) hM)
  have h2 := hN2 M (le_trans (le_max_right _ _) hM)
  have heq : ksum s hs + ksum t ht - ∑ m ∈ Finset.range M, (s m + t m) =
      (ksum s hs - ∑ m ∈ Finset.range M, s m) + (ksum t ht - ∑ m ∈ Finset.range M, t m) := by
    rw [Finset.sum_add_distrib]; ring
  rw [heq]
  exact (le_min h1 h2).trans (vpi_add _ _)

lemma ksum_const_mul (c : KExt p k) {s : ℕ → KExt p k}
    (hs : ∀ B : ℤ, ∃ M : ℕ, ∀ m ≥ M, (B : WithTop ℤ) ≤ vpi (s m))
    (hcs : ∀ B : ℤ, ∃ M : ℕ, ∀ m ≥ M, (B : WithTop ℤ) ≤ vpi (c * s m)) :
    ksum (fun m => c * s m) hcs = c * ksum s hs := by
  apply ksum_unique
  intro C
  cases hvc : vpi c with
  | top =>
    have hc0 : c = 0 := (vpi_eq_top_iff c).mp hvc
    refine ⟨0, fun M _ => ?_⟩
    simp [hc0, vpi_zero]
  | coe zc =>
    obtain ⟨N, hN⟩ := ksum_spec s hs (C - zc)
    refine ⟨N, fun M hM => ?_⟩
    have heq : c * ksum s hs - ∑ m ∈ Finset.range M, c * s m =
        c * (ksum s hs - ∑ m ∈ Finset.range M, s m) := by
      rw [← Finset.mul_sum, mul_sub]
    rw [heq, vpi_mul, hvc]
    have h1' := add_le_add (le_rfl : (zc : WithTop ℤ) ≤ _) (hN M hM)
    rw [← WithTop.coe_add] at h1'
    simpa using h1'

lemma ksum_of_fin_supp {s : ℕ → KExt p k} {N : ℕ} (h0 : ∀ m ≥ N, s m = 0)
    (hs : ∀ B : ℤ, ∃ M : ℕ, ∀ m ≥ M, (B : WithTop ℤ) ≤ vpi (s m)) :
    ksum s hs = ∑ m ∈ Finset.range N, s m := by
  apply ksum_unique
  intro C
  refine ⟨N, fun M hM => ?_⟩
  have heq : ∑ m ∈ Finset.range M, s m = ∑ m ∈ Finset.range N, s m := by
    rw [← Finset.sum_range_add_sum_Ico s hM]
    have hzero : ∑ m ∈ Finset.Ico N M, s m = 0 :=
      Finset.sum_eq_zero (fun m hm => h0 m (Finset.mem_Ico.mp hm).1)
    rw [hzero, add_zero]
  rw [heq, sub_self, vpi_zero]
  exact le_top

lemma ksum_cauchy_mul {a b : ℕ → KExt p k}
    (ha : ∀ B : ℤ, ∃ M : ℕ, ∀ m ≥ M, (B : WithTop ℤ) ≤ vpi (a m))
    (hb : ∀ B : ℤ, ∃ M : ℕ, ∀ m ≥ M, (B : WithTop ℤ) ≤ vpi (b m))
    (hc : ∀ B : ℤ, ∃ M : ℕ, ∀ n ≥ M,
      (B : WithTop ℤ) ≤ vpi (∑ i ∈ Finset.range (n + 1), a i * b (n - i))) :
    ksum (fun n => ∑ i ∈ Finset.range (n + 1), a i * b (n - i)) hc = ksum a ha * ksum b hb := by
  -- Global lower bounds on vpi (a m) and vpi (b m)
  have hlow : ∀ (f : ℕ → KExt p k),
      (∀ B : ℤ, ∃ M : ℕ, ∀ m ≥ M, (B : WithTop ℤ) ≤ vpi (f m)) →
      ∃ B0 : ℤ, ∀ m : ℕ, (B0 : WithTop ℤ) ≤ vpi (f m) := by
    intro f hf
    obtain ⟨M, hM⟩ := hf 0
    have hfin : ∀ N : ℕ, ∃ B : ℤ, B ≤ 0 ∧ ∀ m < N, (B : WithTop ℤ) ≤ vpi (f m) := by
      intro N
      induction N with
      | zero => exact ⟨0, le_rfl, fun m hm => by omega⟩
      | succ N ih =>
        obtain ⟨B, hB0, hBN⟩ := ih
        cases hv : vpi (f N) with
        | top =>
          refine ⟨B, hB0, fun m hm => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
          · exact hBN m hlt
          · rw [hv]; exact le_top
        | coe z =>
          refine ⟨min B z, (min_le_left _ _).trans hB0, fun m hm => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
          · exact (WithTop.coe_le_coe.mpr (min_le_left B z)).trans (hBN m hlt)
          · rw [hv]; exact WithTop.coe_le_coe.mpr (min_le_right B z)
    obtain ⟨B, hB0, hBM⟩ := hfin M
    exact ⟨B, fun m => if hm : m < M then hBM m hm else (WithTop.coe_le_coe.mpr hB0).trans (hM m (le_of_not_gt hm))⟩
  obtain ⟨Ba, hBa⟩ := hlow a ha
  obtain ⟨Bb, hBb⟩ := hlow b hb
  have hBa_sum : (Ba : WithTop ℤ) ≤ vpi (ksum a ha) := ksum_val_ge ha hBa
  have hBb_sum : (Bb : WithTop ℤ) ≤ vpi (ksum b hb) := ksum_val_ge hb hBb
  apply ksum_unique
  intro C
  obtain ⟨Na1, hNa1⟩ := ha (C - Bb)
  obtain ⟨Nb1, hNb1⟩ := hb (C - Ba)
  obtain ⟨Na2, hNa2⟩ := ksum_spec a ha (C - Bb)
  obtain ⟨Nb2, hNb2⟩ := ksum_spec b hb (C - Ba)
  let K := max (max Na1 Na2) (max Nb1 Nb2)
  refine ⟨2 * K, fun M hM => ?_⟩
  let A_M := ∑ i ∈ Finset.range M, a i
  let B_M := ∑ j ∈ Finset.range M, b j
  have hsplit : ksum a ha * ksum b hb -
      ∑ n ∈ Finset.range M, ∑ i ∈ Finset.range (n + 1), a i * b (n - i) =
      (ksum a ha - A_M) * ksum b hb + A_M * (ksum b hb - B_M) +
      (A_M * B_M - ∑ n ∈ Finset.range M, ∑ i ∈ Finset.range (n + 1), a i * b (n - i)) := by
    ring
  rw [hsplit]
  -- Bound each of the three pieces by ≥ C
  have h1 : (C : WithTop ℤ) ≤ vpi ((ksum a ha - A_M) * ksum b hb) := by
    rw [vpi_mul]
    have hM' : Na2 ≤ M := by omega
    have hadd := add_le_add (hNa2 M hM') hBb_sum
    rw [← WithTop.coe_add] at hadd
    simpa using hadd
  have h2 : (C : WithTop ℤ) ≤ vpi (A_M * (ksum b hb - B_M)) := by
    rw [vpi_mul]
    have hM' : Nb2 ≤ M := by omega
    have hAM : (Ba : WithTop ℤ) ≤ vpi A_M := vpi_finset_sum_ge _ _ _ (fun i _ => hBa i)
    have hadd := add_le_add hAM (hNb2 M hM')
    rw [← WithTop.coe_add] at hadd
    simpa using hadd
  -- Third piece: A_M * B_M - ∑_{i+j < M} a i * b j = ∑_{i<M, j<M, i+j ≥ M} a i * b j
  have h3_eq : A_M * B_M - ∑ n ∈ Finset.range M, ∑ i ∈ Finset.range (n + 1), a i * b (n - i) =
      ∑ ij ∈ ((Finset.range M ×ˢ Finset.range M).filter (fun ij => M ≤ ij.1 + ij.2)),
        a ij.1 * b ij.2 := by
    have hprod : A_M * B_M = ∑ ij ∈ Finset.range M ×ˢ Finset.range M, a ij.1 * b ij.2 := by
      dsimp only [A_M, B_M]
      rw [Finset.sum_mul_sum, Finset.sum_product]
    have htri : ∑ n ∈ Finset.range M, ∑ i ∈ Finset.range (n + 1), a i * b (n - i) =
        ∑ ij ∈ ((Finset.range M ×ˢ Finset.range M).filter (fun ij => ij.1 + ij.2 < M)),
          a ij.1 * b ij.2 := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_sigma, Finset.mem_range] at hp1 hp2
        have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        dsimp at hfst hsnd
        exact Sigma.ext (by omega) (heq_of_eq hfst)
      · intro ij hij
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
        refine ⟨⟨ij.1 + ij.2, ij.1⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · ext
          · rfl
          · dsimp; omega
      · intro p _; rfl
    rw [hprod, htri]
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range M ×ˢ Finset.range M)
      (fun ij => ij.1 + ij.2 < M) (fun ij => a ij.1 * b ij.2)).symm
    have hnot : (Finset.range M ×ˢ Finset.range M).filter (fun ij => ¬ ij.1 + ij.2 < M) =
        (Finset.range M ×ˢ Finset.range M).filter (fun ij => M ≤ ij.1 + ij.2) := by
      ext ij; simp [not_lt]
    rw [hnot] at hpart
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact hpart)
  have h3 : (C : WithTop ℤ) ≤ vpi (A_M * B_M -
      ∑ n ∈ Finset.range M, ∑ i ∈ Finset.range (n + 1), a i * b (n - i)) := by
    rw [h3_eq]
    apply vpi_finset_sum_ge
    intro ij hij
    have hge : M ≤ ij.1 + ij.2 := (Finset.mem_filter.mp hij).2
    rw [vpi_mul]
    by_cases hi : K ≤ ij.1
    · have hadd := add_le_add (hNa1 ij.1 (by omega)) (hBb ij.2)
      rw [← WithTop.coe_add] at hadd; simpa using hadd
    · have hj : K ≤ ij.2 := by omega
      have hadd := add_le_add (hBa ij.1) (hNb1 ij.2 (by omega))
      rw [← WithTop.coe_add] at hadd; simpa using hadd
  exact (le_min ((le_min h1 h2).trans (vpi_add _ _)) h3).trans (vpi_add _ _)

end WittField

end
end DworkPadic


namespace DworkSplitting

open scoped Classical BigOperators DworkPadic
open DworkProof DworkPadic

noncomputable section

/-! ### Section 5: Artin-Hasse exponential, Dwork splitting function, and additive characters -/

section ArtinHasse

/-- A rational number is p-integral if it can be written as `a / b` with `¬ p ∣ b`. -/
def IsPIntRat (p : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ q = (a : ℚ) / (b : ℚ)

lemma isPIntRat_int (p : ℕ) [hp : Fact p.Prime] (a : ℤ) : IsPIntRat p (a : ℚ) :=
  ⟨a, 1, by
    intro h
    have := Nat.le_of_dvd one_pos h
    have := hp.out.two_le; omega, by simp⟩

lemma isPIntRat_nat (p : ℕ) [hp : Fact p.Prime] (n : ℕ) : IsPIntRat p (n : ℚ) := by
  simpa using isPIntRat_int p (n : ℤ)

lemma isPIntRat_zero (p : ℕ) [hp : Fact p.Prime] : IsPIntRat p 0 := by
  simpa using isPIntRat_int p 0

lemma isPIntRat_one (p : ℕ) [hp : Fact p.Prime] : IsPIntRat p 1 := by
  simpa using isPIntRat_int p 1

lemma isPIntRat_add {p : ℕ} [hp : Fact p.Prime] {x y : ℚ}
    (hx : IsPIntRat p x) (hy : IsPIntRat p y) : IsPIntRat p (x + y) := by
  obtain ⟨a1, b1, hb1, rfl⟩ := hx
  obtain ⟨a2, b2, hb2, rfl⟩ := hy
  have hb1ne : (b1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hb1 (h ▸ dvd_zero p))
  have hb2ne : (b2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hb2 (h ▸ dvd_zero p))
  refine ⟨a1 * b2 + a2 * b1, b1 * b2, ?_, ?_⟩
  · intro h
    rcases hp.out.dvd_mul.mp h with h1 | h2
    · exact hb1 h1
    · exact hb2 h2
  · rw [div_add_div _ _ hb1ne hb2ne]; push_cast; ring

lemma isPIntRat_mul {p : ℕ} [hp : Fact p.Prime] {x y : ℚ}
    (hx : IsPIntRat p x) (hy : IsPIntRat p y) : IsPIntRat p (x * y) := by
  obtain ⟨a1, b1, hb1, rfl⟩ := hx
  obtain ⟨a2, b2, hb2, rfl⟩ := hy
  refine ⟨a1 * a2, b1 * b2, ?_, ?_⟩
  · intro h
    rcases hp.out.dvd_mul.mp h with h1 | h2
    · exact hb1 h1
    · exact hb2 h2
  · push_cast; rw [div_mul_div_comm]

lemma isPIntRat_sum {p : ℕ} [hp : Fact p.Prime] {ι : Type*} (S : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ S, IsPIntRat p (f i)) : IsPIntRat p (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using isPIntRat_zero p
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact isPIntRat_add (hf a (Finset.mem_insert_self a S))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma isPIntRat_series_mul {p : ℕ} [hp : Fact p.Prime] {f g : PowerSeries ℚ}
    (hf : ∀ n, IsPIntRat p (PowerSeries.coeff n f))
    (hg : ∀ n, IsPIntRat p (PowerSeries.coeff n g)) (n : ℕ) :
    IsPIntRat p (PowerSeries.coeff n (f * g)) := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun a b =>
      PowerSeries.coeff a f * PowerSeries.coeff b g)]
  apply isPIntRat_sum
  intro i _
  exact isPIntRat_mul (hf i) (hg (n - i))

lemma isPIntRat_series_prod {p : ℕ} [hp : Fact p.Prime] {ι : Type*} (S : Finset ι)
    (f : ι → PowerSeries ℚ)
    (hf : ∀ i ∈ S, ∀ n, IsPIntRat p (PowerSeries.coeff n (f i))) :
    ∀ n, IsPIntRat p (PowerSeries.coeff n (∏ i ∈ S, f i)) := by
  induction S using Finset.induction_on with
  | empty =>
    intro n
    simp only [Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs
    · exact isPIntRat_one p
    · exact isPIntRat_zero p
  | @insert a S ha ih =>
    intro n
    rw [Finset.prod_insert ha]
    exact isPIntRat_series_mul (hf a (Finset.mem_insert_self a S))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))) n

/-- Rising binomial coefficient `α (α + 1) ... (α + j - 1) / j!`. -/
def risingBinom (α : ℚ) (j : ℕ) : ℚ :=
  (∏ i ∈ Finset.range j, (α + (i : ℚ))) / (j.factorial : ℚ)

lemma risingBinom_zero (α : ℚ) : risingBinom α 0 = 1 := by
  simp [risingBinom]

lemma risingBinom_succ (α : ℚ) (j : ℕ) :
    risingBinom α (j + 1) = risingBinom α j * (α + (j : ℚ)) / ((j + 1 : ℕ) : ℚ) := by
  unfold risingBinom
  rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
  field_simp

lemma risingBinom_hockey_stick (α : ℚ) (q : ℕ) :
    (∑ t ∈ Finset.range (q + 1), risingBinom α t * α) =
      ((q + 1 : ℕ) : ℚ) * risingBinom α (q + 1) := by
  induction q with
  | zero => simp [risingBinom]
  | succ q ih =>
    rw [Finset.sum_range_succ, ih, risingBinom_succ α (q + 1)]
    have hne : ((q + 1 + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    field_simp
    push_cast
    ring

lemma zetaSeries_periodic_scaled {d : ℕ} (hd : 0 < d) (α : ℚ) :
    zetaSeries (fun m => if d ∣ m + 1 then (d : ℚ) * α else 0) =
      PowerSeries.mk (fun k => if d ∣ k then risingBinom α (k / d) else 0) := by
  apply powerSeries_ode_unique
    (h := PowerSeries.mk (fun m => if d ∣ m + 1 then (d : ℚ) * α else 0))
  · simp [coeff_zetaSeries, zetaCoeff_zero, risingBinom_zero]
  · exact zetaSeries_deriv _
  · ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun a b =>
      PowerSeries.coeff a (PowerSeries.mk fun k => if d ∣ k then risingBinom α (k / d) else 0) *
      PowerSeries.coeff b (PowerSeries.mk fun m => if d ∣ m + 1 then (d : ℚ) * α else 0))]
    by_cases hdiv : d ∣ n + 1
    · obtain ⟨q, hq⟩ := hdiv
      have hqpos : 0 < q := by nlinarith
      rw [if_pos ⟨q, hq⟩]
      have hterm : ∀ j ∈ Finset.range (n + 1),
          PowerSeries.coeff j (PowerSeries.mk fun k => if d ∣ k then risingBinom α (k / d) else 0) *
          PowerSeries.coeff (n - j) (PowerSeries.mk fun m => if d ∣ m + 1 then (d : ℚ) * α else 0) =
          if d ∣ j then risingBinom α (j / d) * ((d : ℚ) * α) else 0 := by
        intro j hj
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        have hj' := Finset.mem_range.mp hj
        by_cases hd1 : d ∣ j
        · have hd2 : d ∣ n - j + 1 := by
            obtain ⟨a, ha⟩ := hd1
            refine ⟨q - a, ?_⟩
            have hle : a ≤ q := by nlinarith
            zify [hle, show j ≤ n by omega] at hq ha ⊢
            linarith
          simp [hd1, hd2]
        · simp [hd1]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hbij : (Finset.range (n + 1)).filter (fun j => d ∣ j) =
          (Finset.range q).image (fun t => d * t) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hjn, ⟨a, ha⟩⟩
          exact ⟨a, by nlinarith, ha.symm⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨by nlinarith, ⟨t, rfl⟩⟩
      rw [hbij, Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hd hab)]
      have hdivq : (n + 1) / d = q := by rw [hq, Nat.mul_div_cancel_left q hd]
      rw [hdivq]
      have hsum_eq : ∑ t ∈ Finset.range q, risingBinom α (d * t / d) * ((d : ℚ) * α) =
          (d : ℚ) * ∑ t ∈ Finset.range q, risingBinom α t * α := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        rw [Nat.mul_div_cancel_left t hd]
        ring
      rw [hsum_eq]
      have hq1 : q = (q - 1) + 1 := by omega
      rw [hq1, risingBinom_hockey_stick α (q - 1), ← hq1]
      have hnq : (n : ℚ) + 1 = (d : ℚ) * (q : ℚ) := by exact_mod_cast hq
      rw [hnq]; ring
    · rw [if_neg hdiv, zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      have hj' := Finset.mem_range.mp hj
      by_cases hd1 : d ∣ j
      · have hd2 : ¬ d ∣ n - j + 1 := by
          intro h2
          apply hdiv
          have : n + 1 = j + (n - j + 1) := by omega
          rw [this]
          exact dvd_add hd1 h2
        simp [hd2]
      · simp [hd1]

lemma risingBinom_nat_eq_choose (b j : ℕ) :
    risingBinom (b : ℚ) j =
      if j = 0 then 1 else (((b + j - 1).choose j : ℕ) : ℚ) := by
  cases j with
  | zero => simp [risingBinom]
  | succ j =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, risingBinom]
    have hprod : ∏ i ∈ Finset.range (j + 1), ((b : ℚ) + (i : ℚ)) =
        ((Nat.ascFactorial b (j + 1) : ℕ) : ℚ) := by
      induction j with
      | zero => simp [Nat.ascFactorial]
      | succ k ih =>
        rw [Finset.prod_range_succ, ih]
        conv_rhs => rw [Nat.ascFactorial_succ]
        rw [Nat.cast_mul, Nat.cast_add]
        push_cast; ring
    rw [hprod, Nat.ascFactorial_eq_factorial_mul_choose' b (j + 1), Nat.cast_mul]
    have hfac : ((j + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact mul_div_cancel_left₀ _ hfac

/-- Key integrality lemma: for `p ∤ d`, `risingBinom (a / d) j` is p-integral! -/
lemma isPIntRat_risingBinom {p : ℕ} [hp : Fact p.Prime] (a : ℤ) {d : ℕ} (hd : ¬ p ∣ d) (j : ℕ) :
    IsPIntRat p (risingBinom ((a : ℚ) / (d : ℚ)) j) := by
  have hd0 : d ≠ 0 := fun h => hd (h ▸ dvd_zero p)
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  let s := padicValNat p j.factorial
  let u := j.factorial / p ^ s
  have hfac_eq : j.factorial = p ^ s * u := (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  have hu_ndvd : ¬ p ∣ u := by
    intro hpu
    have h1 : p ^ (s + 1) ∣ j.factorial := by
      rw [hfac_eq, pow_succ]; exact mul_dvd_mul_left (p ^ s) hpu
    have hle := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero j)).mp h1
    omega
  -- Find b : ℕ with p ^ s ∣ (b : ℤ) * d - a using Bezout for Coprime d (p ^ s)
  have hcop : Nat.Coprime d (p ^ s) :=
    (hp.out.coprime_iff_not_dvd.mpr hd).symm.pow_right s
  have hbez : (d : ℤ) * Nat.gcdA d (p ^ s) + ((p ^ s : ℕ) : ℤ) * Nat.gcdB d (p ^ s) = 1 := by
    have := Nat.gcd_eq_gcd_ab d (p ^ s)
    rw [hcop.gcd_eq_one] at this
    exact this.symm
  let bInt : ℤ := a * Nat.gcdA d (p ^ s)
  let M : ℕ := p ^ s
  have hMpos : 0 < M := pow_pos hp.out.pos s
  let b : ℕ := (bInt % (M : ℤ)).toNat
  have hb_mod : ((M : ℤ)) ∣ ((b : ℤ) * (d : ℤ) - a) := by
    have hrem_nonneg : 0 ≤ bInt % (M : ℤ) := Int.emod_nonneg bInt (by positivity)
    have hb_eq : (b : ℤ) = bInt % (M : ℤ) := Int.toNat_of_nonneg hrem_nonneg
    have h1 : (M : ℤ) ∣ (b : ℤ) - bInt := by
      rw [hb_eq]
      refine ⟨-(bInt / (M : ℤ)), ?_⟩
      have := Int.mul_ediv_add_emod bInt (M : ℤ)
      linarith
    have h2 : (M : ℤ) ∣ bInt * (d : ℤ) - a := by
      refine ⟨-a * Nat.gcdB d (p ^ s), ?_⟩
      dsimp only [bInt, M]
      linear_combination a * hbez
    have h3 : (b : ℤ) * (d : ℤ) - a = ((b : ℤ) - bInt) * (d : ℤ) + (bInt * (d : ℤ) - a) := by ring
    rw [h3]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) h2
  -- Product difference is divisible by M = p ^ s in ℤ
  have hprod_dvd : (M : ℤ) ∣
      ((∏ i ∈ Finset.range j, (a + (i : ℤ) * (d : ℤ))) -
       (∏ i ∈ Finset.range j, ((b : ℤ) * (d : ℤ) + (i : ℤ) * (d : ℤ)))) := by
    have haux : ∀ n : ℕ, (M : ℤ) ∣
        ((∏ i ∈ Finset.range n, (a + (i : ℤ) * (d : ℤ))) -
         (∏ i ∈ Finset.range n, ((b : ℤ) * (d : ℤ) + (i : ℤ) * (d : ℤ)))) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        have hstep : (∏ i ∈ Finset.range n, (a + (i : ℤ) * (d : ℤ))) * (a + (n : ℤ) * (d : ℤ)) -
            (∏ i ∈ Finset.range n, ((b : ℤ) * (d : ℤ) + (i : ℤ) * (d : ℤ))) *
              ((b : ℤ) * (d : ℤ) + (n : ℤ) * (d : ℤ)) =
            ((∏ i ∈ Finset.range n, (a + (i : ℤ) * (d : ℤ))) -
             (∏ i ∈ Finset.range n, ((b : ℤ) * (d : ℤ) + (i : ℤ) * (d : ℤ)))) *
              (a + (n : ℤ) * (d : ℤ)) -
            (∏ i ∈ Finset.range n, ((b : ℤ) * (d : ℤ) + (i : ℤ) * (d : ℤ))) *
              ((b : ℤ) * (d : ℤ) - a) := by ring
        rw [hstep]
        exact dvd_sub (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right hb_mod _)
    exact haux j
  obtain ⟨c, hc⟩ := hprod_dvd
  -- Express risingBinom (a / d) j - risingBinom b j = c / (d^j * u)
  have hdiff : risingBinom ((a : ℚ) / (d : ℚ)) j - risingBinom (b : ℚ) j =
      (c : ℚ) / ((d ^ j * u : ℕ) : ℚ) := by
    unfold risingBinom
    have hmul1 : (d : ℚ) ^ j * ∏ i ∈ Finset.range j, ((a : ℚ) / (d : ℚ) + (i : ℚ)) =
        ∏ i ∈ Finset.range j, ((a : ℚ) + (i : ℚ) * (d : ℚ)) := by
      conv_lhs => arg 1; rw [← Finset.card_range j, ← Finset.prod_const]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro i _; field_simp
    have hmul2 : (d : ℚ) ^ j * ∏ i ∈ Finset.range j, ((b : ℚ) + (i : ℚ)) =
        ∏ i ∈ Finset.range j, ((b : ℚ) * (d : ℚ) + (i : ℚ) * (d : ℚ)) := by
      conv_lhs => arg 1; rw [← Finset.card_range j, ← Finset.prod_const]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro i _; ring
    have hcQ : (∏ i ∈ Finset.range j, ((a : ℚ) + (i : ℚ) * (d : ℚ))) -
        (∏ i ∈ Finset.range j, ((b : ℚ) * (d : ℚ) + (i : ℚ) * (d : ℚ))) =
        ((M : ℕ) : ℚ) * (c : ℚ) := by
      have := congrArg (Int.cast : ℤ → ℚ) hc
      simpa using this
    have hu0 : u ≠ 0 := fun h => Nat.factorial_ne_zero j (by rw [hfac_eq, h, mul_zero])
    have hMne : ((M : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hMpos)
    have hune : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu0
    have hdj : (d : ℚ) ^ j ≠ 0 := pow_ne_zero j hdQ
    have hfacQ : (j.factorial : ℚ) = ((M : ℕ) : ℚ) * (u : ℚ) := by
      dsimp only [M]; exact_mod_cast hfac_eq
    have hp1 : ∏ i ∈ Finset.range j, ((a : ℚ) / (d : ℚ) + (i : ℚ)) =
        (∏ i ∈ Finset.range j, ((a : ℚ) + (i : ℚ) * (d : ℚ))) / (d : ℚ) ^ j :=
      eq_div_of_mul_eq hdj (by rw [mul_comm, hmul1])
    have hp2 : ∏ i ∈ Finset.range j, ((b : ℚ) + (i : ℚ)) =
        (∏ i ∈ Finset.range j, ((b : ℚ) * (d : ℚ) + (i : ℚ) * (d : ℚ))) / (d : ℚ) ^ j :=
      eq_div_of_mul_eq hdj (by rw [mul_comm, hmul2])
    set P1 : ℚ := ∏ i ∈ Finset.range j, ((a : ℚ) + (i : ℚ) * (d : ℚ))
    set P2 : ℚ := ∏ i ∈ Finset.range j, ((b : ℚ) * (d : ℚ) + (i : ℚ) * (d : ℚ))
    rw [hp1, hp2, hfacQ, Nat.cast_mul, Nat.cast_pow]
    have hMpow : ((M : ℕ) : ℚ) = (p : ℚ) ^ s := by dsimp only [M]; exact_mod_cast rfl
    rw [hMpow] at hcQ hMne
    rw [Nat.cast_pow d j]
    field_simp
    linear_combination hcQ
  have h1 : IsPIntRat p (risingBinom (b : ℚ) j) := by
    rw [risingBinom_nat_eq_choose]
    split_ifs
    · exact isPIntRat_one p
    · exact isPIntRat_nat p _
  have h2 : IsPIntRat p ((c : ℚ) / ((d ^ j * u : ℕ) : ℚ)) := by
    refine ⟨c, d ^ j * u, ?_, rfl⟩
    intro h
    rcases hp.out.dvd_mul.mp h with h1' | h2'
    · exact hd (hp.out.dvd_of_dvd_pow h1')
    · exact hu_ndvd h2'
  have heq : risingBinom ((a : ℚ) / (d : ℚ)) j =
      risingBinom (b : ℚ) j + (c : ℚ) / ((d ^ j * u : ℕ) : ℚ) := by
    linear_combination hdiff
  rw [heq]
  exact isPIntRat_add h1 h2

/-- The Artin-Hasse exponential `E_p(T) = exp(∑_{r ≥ 0} T^{p^r} / p^r)` in `PowerSeries ℚ`. -/
def artinHasse (p : ℕ) : PowerSeries ℚ :=
  zetaSeries (fun m => if ∃ r : ℕ, m + 1 = p ^ r then (1 : ℚ) else 0)

/-- Artin-Hasse integrality theorem: all coefficients of `E_p(T)` are p-integral rationals! -/
lemma artinHasse_isPIntRat (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    IsPIntRat p (PowerSeries.coeff n (artinHasse p)) := by
  unfold artinHasse
  rw [coeff_zetaSeries]
  let S := (Finset.Icc 1 n).filter (fun d => ¬ p ∣ d)
  let Ntrunc : ℕ → ℚ := fun m =>
    ∑ d ∈ S, (if d ∣ m + 1 then (ArithmeticFunction.moebius d : ℚ) else 0)
  have hagree : ∀ m < n, (if ∃ r : ℕ, m + 1 = p ^ r then (1 : ℚ) else 0) = Ntrunc m := by
    intro m hm
    let t := m + 1
    have ht0 : t ≠ 0 := Nat.succ_ne_zero m
    let r := padicValNat p t
    let u := t / p ^ r
    have htu : t = p ^ r * u := (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
    have hu_pos : 0 < u := by
      by_contra h0
      have : u = 0 := Nat.eq_zero_of_not_pos h0
      rw [this, mul_zero] at htu; exact ht0 htu
    have hu_ndvd : ¬ p ∣ u := by
      intro hpu
      have h1 : p ^ (r + 1) ∣ t := by rw [htu, pow_succ]; exact mul_dvd_mul_left (p ^ r) hpu
      have hle := (padicValNat_dvd_iff_le ht0).mp h1
      omega
    -- Divisors of t in S are precisely divisors of u
    have hfilter_eq : S.filter (fun d => d ∣ t) = u.divisors := by
      ext d
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨⟨hd1, _⟩, hnd⟩, hdt⟩
        refine ⟨?_, ne_of_gt hu_pos⟩
        rw [htu] at hdt
        have hcop : Nat.Coprime d (p ^ r) :=
          (hp.out.coprime_iff_not_dvd.mpr hnd).symm.pow_right r
        exact hcop.dvd_of_dvd_mul_left hdt
      · rintro ⟨hdu, _⟩
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdu hu_pos
        have hdt : d ∣ t := htu ▸ dvd_mul_of_dvd_right hdu _
        have hdle : d ≤ n := (Nat.le_of_dvd (Nat.succ_pos m) hdt).trans hm
        have hnd : ¬ p ∣ d := fun hpd => hu_ndvd (hpd.trans hdu)
        exact ⟨⟨⟨hd_pos, hdle⟩, hnd⟩, hdt⟩
    have hsum_u : Ntrunc m = ∑ d ∈ u.divisors, (ArithmeticFunction.moebius d : ℚ) := by
      unfold Ntrunc
      rw [← Finset.sum_filter, hfilter_eq]
    rw [hsum_u]
    have hmoeb : (∑ d ∈ u.divisors, ArithmeticFunction.moebius d : ℤ) = if u = 1 then 1 else 0 := by
      have h := congrArg (fun f : ArithmeticFunction ℤ => f u) ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
      have hsum : ∑ x ∈ Nat.divisorsAntidiagonal u,
          ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
          ∑ d ∈ u.divisors, ArithmeticFunction.moebius d := by
        rw [Nat.sum_divisorsAntidiagonal (f := fun a b =>
          ArithmeticFunction.moebius a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
        apply Finset.sum_congr rfl
        intro d hd
        have hd0 : u / d ≠ 0 := by
          have hdle : d ≤ u := Nat.le_of_dvd hu_pos (Nat.mem_divisors.mp hd).1
          have hdp : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hu_pos
          exact ne_of_gt (Nat.div_pos hdle hdp)
        simp [ArithmeticFunction.zeta_apply, hd0]
      rw [← hsum, h]
    have hmoebQ : (∑ d ∈ u.divisors, (ArithmeticFunction.moebius d : ℚ)) = if u = 1 then 1 else 0 := by
      have := congrArg (Int.cast : ℤ → ℚ) hmoeb
      simpa using this
    rw [hmoebQ]
    have hiff : (∃ r' : ℕ, m + 1 = p ^ r') ↔ u = 1 := by
      constructor
      · rintro ⟨r', hr'⟩
        have hrr' : r = r' := by
          dsimp only [r, t]; rw [hr']; exact padicValNat.prime_pow r'
        have : p ^ r * u = p ^ r * 1 := by rw [← htu, mul_one, hrr']; exact hr'
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos r) this
      · intro hu1
        exact ⟨r, by change t = p ^ r; rw [htu, hu1, mul_one]⟩
    by_cases h : u = 1
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  rw [zetaCoeff_congr hagree n le_rfl, ← coeff_zetaSeries]
  unfold Ntrunc
  rw [zetaSeries_sum]
  apply isPIntRat_series_prod S _ _ n
  intro d hd k
  have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  have hd_ndvd : ¬ p ∣ d := (Finset.mem_filter.mp hd).2
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd_pos)
  have hfn : (fun m => if d ∣ m + 1 then (ArithmeticFunction.moebius d : ℚ) else 0) =
      (fun m => if d ∣ m + 1 then (d : ℚ) * ((ArithmeticFunction.moebius d : ℚ) / (d : ℚ)) else 0) := by
    ext m; split_ifs <;> field_simp
  rw [hfn, zetaSeries_periodic_scaled hd_pos, PowerSeries.coeff_mk]
  split_ifs
  · exact isPIntRat_risingBinom (ArithmeticFunction.moebius d) hd_ndvd (k / d)
  · exact isPIntRat_zero p

end ArtinHasse

/-! ### Section 5.2: Dwork splitting function θ(T) and θ_a(T) -/

section DworkTheta

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]

lemma vpi_rat_nonneg_of_isPIntRat {q : ℚ} (hq : IsPIntRat p q) :
    (0 : WithTop ℤ) ≤ vpi (p := p) (k := k) (q : KExt p k) := by
  obtain ⟨a, b, hb, rfl⟩ := hq
  have hb0 : b ≠ 0 := fun h => hb (h ▸ dvd_zero p)
  have hbK : (b : KExt p k) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  have hvb : vpi (p := p) (k := k) (b : KExt p k) = 0 := by
    rw [vpi_nat b hb0]
    have hv0 : padicValNat p b = 0 := padicValNat.eq_zero_of_not_dvd hb
    simp [hv0]
  rw [vpi_div hbK 0 hvb]
  simp only [neg_zero, WithTop.coe_zero, add_zero]
  have hcast : (a : KExt p k) = ofW (p := p) (k := k) (a : WittVector p k) := by simp [ofW]
  rw [hcast]
  exact vpi_ofW_nonneg _

/-- Legendre bound `(p - 1) * padicValNat p j! ≤ j - 1` for `j ≥ 1`. -/
lemma legendre_bound (p : ℕ) [hp : Fact p.Prime] :
    ∀ j : ℕ, 1 ≤ j → (p - 1) * padicValNat p j.factorial ≤ j - 1 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases hlt : j < p
    · have hnd : ¬ p ∣ j.factorial := by
        intro hd
        have := hp.out.dvd_factorial.mp hd
        omega
      rw [padicValNat.eq_zero_of_not_dvd hnd, mul_zero]
      exact Nat.zero_le _
    · have hge : p ≤ j := le_of_not_gt hlt
      have hdiv_pos : 1 ≤ j / p := Nat.div_pos hge hp.out.pos
      have hdiv_lt : j / p < j := Nat.div_lt_self (by omega) hp.out.one_lt
      have hrec : padicValNat p j.factorial = j / p + padicValNat p (j / p).factorial := by
        have hstep : ∀ n : ℕ, padicValNat p n.factorial = n / p + padicValNat p (n / p).factorial := by
          intro n
          induction n with
          | zero => simp
          | succ m ihm =>
            rw [Nat.factorial_succ, padicValNat.mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m), ihm]
            by_cases hpd : p ∣ m + 1
            · obtain ⟨q, hq⟩ := hpd
              have hqpos : 1 ≤ q := by nlinarith
              have hdiv1 : (m + 1) / p = q := by rw [hq, Nat.mul_div_cancel_left q hp.out.pos]
              have hdiv2 : m / p = q - 1 := by
                have hm : m = p * (q - 1) + (p - 1) := by
                  have := hp.out.two_le
                  zify [hqpos, show 1 ≤ p by omega] at hq ⊢; nlinarith
                rw [hm, Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt (by have := hp.out.two_le; omega), add_zero]
              rw [hdiv1, hdiv2]
              have hfac : q.factorial = q * (q - 1).factorial := by
                conv_lhs => rw [show q = (q - 1) + 1 by omega]
                rw [Nat.factorial_succ, show q - 1 + 1 = q by omega]
              rw [hfac, padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
              have hvp_m1 : padicValNat p (m + 1) = 1 + padicValNat p q := by
                rw [hq, padicValNat.mul hp.out.ne_zero (by omega), padicValNat.self hp.out.one_lt]
              rw [hvp_m1]
              omega
            · have hdiv_eq : (m + 1) / p = m / p := by
                have hmod := Nat.div_add_mod m p
                have hltp : m % p + 1 < p := by
                  have hle : m % p < p := Nat.mod_lt m hp.out.pos
                  by_contra hge'
                  have heq : m % p + 1 = p := by omega
                  apply hpd
                  refine ⟨m / p + 1, ?_⟩
                  linarith
                have hm1 : m + 1 = p * (m / p) + (m % p + 1) := by linarith
                rw [hm1, Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt hltp, add_zero]
              rw [hdiv_eq, padicValNat.eq_zero_of_not_dvd hpd, zero_add]
        exact hstep j
      rw [hrec, mul_add]
      have hih := ih (j / p) hdiv_lt hdiv_pos
      have hmul_le : p * (j / p) ≤ j := Nat.mul_div_le j p
      have hp2 : 2 ≤ p := hp.out.two_le
      zify [hj, hdiv_pos, show 1 ≤ p by omega] at hih hmul_le ⊢
      nlinarith

/-- Exponential power series `exp(c * T^d) = ∑_{j ≥ 0} (c^j / j!) T^{d*j}` via `zetaSeries`. -/
def expMonomial (c : KExt p k) (d : ℕ) : PowerSeries (KExt p k) :=
  PowerSeries.mk (fun n => if d ∣ n then c ^ (n / d) / ((n / d).factorial : KExt p k) else 0)

lemma zetaSeries_monomial (c : KExt p k) {d : ℕ} (hd : 0 < d) :
    zetaSeries (fun m => if m + 1 = d then (d : KExt p k) * c else 0) = expMonomial c d := by
  apply powerSeries_ode_unique
    (h := PowerSeries.mk (fun m => if m + 1 = d then (d : KExt p k) * c else 0))
  · simp [coeff_zetaSeries, zetaCoeff_zero, expMonomial]
  · exact zetaSeries_deriv _
  · ext n
    rw [PowerSeries.coeff_derivative, expMonomial, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun a b =>
      PowerSeries.coeff a (PowerSeries.mk fun r =>
        if d ∣ r then c ^ (r / d) / ((r / d).factorial : KExt p k) else 0) *
      PowerSeries.coeff b (PowerSeries.mk fun m => if m + 1 = d then (d : KExt p k) * c else 0))]
    by_cases hge : d ≤ n + 1
    · have hsingle : ∑ j ∈ Finset.range (n + 1),
          PowerSeries.coeff j (PowerSeries.mk fun r =>
            if d ∣ r then c ^ (r / d) / ((r / d).factorial : KExt p k) else 0) *
          PowerSeries.coeff (n - j) (PowerSeries.mk fun m => if m + 1 = d then (d : KExt p k) * c else 0) =
          (if d ∣ (n + 1 - d) then
            c ^ ((n + 1 - d) / d) / (((n + 1 - d) / d).factorial : KExt p k) else 0) *
            ((d : KExt p k) * c) := by
        rw [Finset.sum_eq_single (n + 1 - d)]
        · rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
          rw [if_pos (by omega : n - (n + 1 - d) + 1 = d)]
        · intro j hj hne
          have hj' := Finset.mem_range.mp hj
          rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
          rw [if_neg (by omega : ¬ n - j + 1 = d), mul_zero]
        · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
      rw [hsingle]
      by_cases hdiv : d ∣ n + 1
      · obtain ⟨q, hq⟩ := hdiv
        have hqpos : 1 ≤ q := by nlinarith
        have hsub : n + 1 - d = d * (q - 1) := by
          zify [hge, hqpos] at hq ⊢; linarith
        have hdiv_sub : d ∣ n + 1 - d := ⟨q - 1, hsub⟩
        rw [if_pos ⟨q, hq⟩, if_pos hdiv_sub, hq, Nat.mul_div_cancel_left q hd,
          ← hq, hsub, Nat.mul_div_cancel_left (q - 1) hd]
        have hfac : q.factorial = q * (q - 1).factorial := by
          conv_lhs => rw [show q = (q - 1) + 1 by omega]
          rw [Nat.factorial_succ, show q - 1 + 1 = q by omega]
        have hpow : c ^ q = c ^ (q - 1) * c := by
          conv_lhs => rw [show q = (q - 1) + 1 by omega]
          rw [pow_succ]
        have hqK : (q : KExt p k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hfacK : ((q - 1).factorial : KExt p k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hnq : (n : KExt p k) + 1 = (d : KExt p k) * (q : KExt p k) := by exact_mod_cast hq
        rw [hnq, hfac, hpow, Nat.cast_mul]
        field_simp
      · have hndiv_sub : ¬ d ∣ n + 1 - d := by
          intro h2; apply hdiv
          have : n + 1 = (n + 1 - d) + d := by omega
          rw [this]; exact dvd_add h2 (dvd_refl d)
        rw [if_neg hdiv, if_neg hndiv_sub, zero_mul, zero_mul]
    · have hndiv : ¬ d ∣ n + 1 := fun hdvd => hge (Nat.le_of_dvd (Nat.succ_pos n) hdvd)
      rw [if_neg hndiv, zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      have hne : ¬ n - j + 1 = d := by omega
      rw [if_neg hne, mul_zero]

/-- Key arithmetic bound for `r ≥ 2`: `p^r - (p - 1) * r - 1 ≥ p^(r - 2)`. -/
lemma pow_sub_linear_ge (p : ℕ) [hp : Fact p.Prime] :
    ∀ r : ℕ, 2 ≤ r → p ^ (r - 2) + (p - 1) * r + 1 ≤ p ^ r := by
  intro r hr
  have hp2 : 2 ≤ p := hp.out.two_le
  induction r, hr using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero]
    rw [sq]
    zify [show 1 ≤ p by omega]
    nlinarith
  | succ r hr ih =>
    have hstep : p ^ (r + 1 - 2) = p * p ^ (r - 2) := by
      rw [show r + 1 - 2 = (r - 2) + 1 by omega, pow_succ']
    rw [hstep, pow_succ']
    have h1 : p ^ (r - 2) ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos (by omega)
    have h2 : 1 ≤ p ^ (r - 2) := Nat.one_le_pow _ _ hp.out.pos
    have h3 : (p - 1) * (r + 1) = (p - 1) * r + (p - 1) := by ring
    rw [h3]
    -- p * p^r ≥ p * (p^(r-2) + (p-1)*r + 1) = p * p^(r-2) + p*(p-1)*r + p ≥ p*p^(r-2) + (p-1)*r + (p-1) + 1
    nlinarith

/-- Dwork's splitting power series `θ(T) = exp(π (T - T^p))`. -/
def thetaSeries (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p] :
    PowerSeries (KExt p k) :=
  zetaSeries (fun m =>
    if m = 0 then piEl (p := p) (k := k)
    else if m = p - 1 then -(p : KExt p k) * piEl (p := p) (k := k)
    else 0)

lemma thetaSeries_coeff_zero : PowerSeries.coeff 0 (thetaSeries p k) = 1 := by
  rw [thetaSeries, coeff_zetaSeries, zetaCoeff_zero]

lemma thetaSeries_coeff_one : PowerSeries.coeff 1 (thetaSeries p k) = piEl (p := p) (k := k) := by
  rw [thetaSeries, coeff_zetaSeries]
  simp [zetaCoeff]

/-- Key valuation bounds on the coefficients of `θ(T)`:
(1) `p^2 * vπ(λ_n) ≥ n` for all `n`, and
(2) `vπ(λ_n) ≥ 2` for all `n ≥ 2` (and `≥ 0` for all `n`). -/
lemma thetaSeries_coeff_bounds (n : ℕ) :
    ((n : ℤ) : WithTop ℤ) ≤
      (match vpi (PowerSeries.coeff n (thetaSeries p k)) with
       | ⊤ => ⊤
       | (z : ℤ) => ((((p * p : ℕ) : ℤ) * z : ℤ) : WithTop ℤ)) ∧
    (0 : WithTop ℤ) ≤ vpi (PowerSeries.coeff n (thetaSeries p k)) ∧
    (2 ≤ n → (2 : WithTop ℤ) ≤ vpi (PowerSeries.coeff n (thetaSeries p k))) ∧
    (1 ≤ n → (1 : WithTop ℤ) ≤ vpi (PowerSeries.coeff n (thetaSeries p k))) := by
  -- Express θ(T) mod T^{n+1} as E_p(π T) * ∏_{2 ≤ r ≤ n} exp((-π^{p^r}/p^r) T^{p^r})
  let EP : PowerSeries (KExt p k) :=
    PowerSeries.rescale (piEl (p := p) (k := k))
      (PowerSeries.map (Rat.castHom (KExt p k)) (artinHasse p))
  have hEP_zeta : EP = zetaSeries (fun m =>
      if ∃ r : ℕ, m + 1 = p ^ r then (piEl (p := p) (k := k)) ^ (m + 1) else 0) := by
    dsimp only [EP, artinHasse]
    rw [zetaSeries_map, ← zetaSeries_rescale]
    congr 1; ext m; split_ifs <;> simp
  let Rset := Finset.Icc 2 (n + 2)
  let tailProd : PowerSeries (KExt p k) :=
    ∏ r ∈ Rset, expMonomial (-(piEl (p := p) (k := k)) ^ (p ^ r) / ((p ^ r : ℕ) : KExt p k)) (p ^ r)
  -- Show coeff n (thetaSeries p k) = coeff n (EP * tailProd)
  have hcoeff_eq : PowerSeries.coeff n (thetaSeries p k) = PowerSeries.coeff n (EP * tailProd) := by
    have htail_zeta : tailProd = zetaSeries (fun m =>
        ∑ r ∈ Rset, if m + 1 = p ^ r then -(piEl (p := p) (k := k)) ^ (p ^ r) else 0) := by
      rw [zetaSeries_sum]
      apply Finset.prod_congr rfl
      intro r _
      have hpr_pos : 0 < p ^ r := pow_pos hp.out.pos r
      have hpr_ne : ((p ^ r : ℕ) : KExt p k) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hpr_pos)
      rw [← zetaSeries_monomial _ hpr_pos]
      congr 1; ext m
      split_ifs
      · field_simp
      · rfl
    rw [hEP_zeta, htail_zeta, ← zetaSeries_add, thetaSeries, coeff_zetaSeries, coeff_zetaSeries]
    apply zetaCoeff_congr _ n le_rfl
    intro m hm
    have hp2 : 2 ≤ p := hp.out.two_le
    by_cases hpow : ∃ r : ℕ, m + 1 = p ^ r
    · obtain ⟨r, hr⟩ := hpow
      have huniq : ∀ r' : ℕ, m + 1 = p ^ r' → r' = r := by
        intro r' hr'
        exact Nat.pow_right_injective hp.out.one_lt (hr'.symm.trans hr)
      have hex_r : ∃ r' : ℕ, m + 1 = p ^ r' := ⟨r, hr⟩
      simp only [hex_r, ↓reduceIte]
      rcases lt_or_ge r 2 with hr2 | hr2
      · -- r = 0 or r = 1
        have hsum0 : ∑ r' ∈ Rset, (if m + 1 = p ^ r' then -(piEl (p := p) (k := k)) ^ (p ^ r') else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro r' hr'
          have hr'2 : 2 ≤ r' := (Finset.mem_Icc.mp hr').1
          rw [if_neg (fun heq => by have := huniq r' heq; omega)]
        rw [hsum0, add_zero]
        interval_cases r
        · -- r = 0: m + 1 = 1, m = 0
          have hm0 : m = 0 := by simp at hr; omega
          rw [if_pos hm0, hm0, zero_add, pow_one]
        · -- r = 1: m + 1 = p, m = p - 1
          have hmp : m = p - 1 := by simp at hr; omega
          have hmne : m ≠ 0 := by omega
          rw [if_neg hmne, if_pos hmp, hr, pow_one]
          have hpi_p : (piEl (p := p) (k := k)) ^ p = -(p : KExt p k) * piEl (p := p) (k := k) := by
            conv_lhs => arg 2; rw [show p = (p - 1) + 1 by omega]
            rw [pow_succ, piEl_pow_e, map_neg]
            have hcast : ofK0 (p := p) (k := k) (p : K0 p k) = (p : KExt p k) := map_natCast _ p
            rw [hcast]
          exact hpi_p.symm
      · -- r ≥ 2: since p^r = m + 1 ≤ n, we have r ≤ n + 2, so r ∈ Rset!
        have hr_le : r ≤ n + 2 := by
          have : r < p ^ r := Nat.lt_pow_self hp.out.one_lt
          omega
        have hr_mem : r ∈ Rset := Finset.mem_Icc.mpr ⟨hr2, hr_le⟩
        have hsum_r : ∑ r' ∈ Rset, (if m + 1 = p ^ r' then -(piEl (p := p) (k := k)) ^ (p ^ r') else 0) =
            -(piEl (p := p) (k := k)) ^ (p ^ r) := by
          rw [Finset.sum_eq_single r]
          · rw [if_pos hr]
          · intro r' _ hne; rw [if_neg (fun heq => hne (huniq r' heq))]
          · intro hnot; exact (hnot hr_mem).elim
        rw [hsum_r, hr, add_neg_cancel]
        have hpr_gt : p < p ^ r := by
          calc p = p ^ 1 := (pow_one p).symm
            _ < p ^ r := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
        rw [if_neg (by omega), if_neg (by omega)]
    · simp only [hpow, ↓reduceIte]
      have hsum0 : ∑ r' ∈ Rset, (if m + 1 = p ^ r' then -(piEl (p := p) (k := k)) ^ (p ^ r') else 0) = 0 := by
        apply Finset.sum_eq_zero; intro r' _; rw [if_neg (fun heq => hpow ⟨r', heq⟩)]
      rw [hsum0, add_zero]
      have hm0 : m ≠ 0 := fun h => hpow ⟨0, by simp [h]⟩
      have hmp : m ≠ p - 1 := fun h => hpow ⟨1, by rw [pow_one]; omega⟩
      rw [if_neg hm0, if_neg hmp]
  -- Define the good property on power series (closed under multiplication!)
  let Good (f : PowerSeries (KExt p k)) : Prop :=
    ∀ m : ℕ,
      ((m : ℤ) : WithTop ℤ) ≤
        (match vpi (PowerSeries.coeff m f) with
         | ⊤ => ⊤
         | (z : ℤ) => ((((p * p : ℕ) : ℤ) * z : ℤ) : WithTop ℤ)) ∧
      (0 : WithTop ℤ) ≤ vpi (PowerSeries.coeff m f) ∧
      (2 ≤ m → (2 : WithTop ℤ) ≤ vpi (PowerSeries.coeff m f)) ∧
      (1 ≤ m → (1 : WithTop ℤ) ≤ vpi (PowerSeries.coeff m f))
  have hGood_one : Good 1 := by
    intro m
    rw [PowerSeries.coeff_one]
    split_ifs with hm
    · subst hm; simp [vpi_one]
    · simp [vpi_zero]
  have hGood_mul : ∀ {f g : PowerSeries (KExt p k)}, Good f → Good g → Good (f * g) := by
    intro f g hf hg m
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun a b =>
        PowerSeries.coeff a f * PowerSeries.coeff b g)]
    have hmul_b : ∀ a b : ℕ, a + b = m →
        ((m : ℤ) : WithTop ℤ) ≤
          (match vpi (PowerSeries.coeff a f * PowerSeries.coeff b g) with
           | ⊤ => ⊤
           | (z : ℤ) => ((((p * p : ℕ) : ℤ) * z : ℤ) : WithTop ℤ)) ∧
        (0 : WithTop ℤ) ≤ vpi (PowerSeries.coeff a f * PowerSeries.coeff b g) ∧
        (2 ≤ m → (2 : WithTop ℤ) ≤ vpi (PowerSeries.coeff a f * PowerSeries.coeff b g)) ∧
        (1 ≤ m → (1 : WithTop ℤ) ≤ vpi (PowerSeries.coeff a f * PowerSeries.coeff b g)) := by
      intro a b hab
      obtain ⟨ha1, ha0, ha2, ha1'⟩ := hf a
      obtain ⟨hb1, hb0, hb2, hb1'⟩ := hg b
      rw [vpi_mul]
      refine ⟨?_, ?_, ?_, ?_⟩
      · cases hva : vpi (PowerSeries.coeff a f) with
        | top => simp
        | coe za =>
        cases hvb : vpi (PowerSeries.coeff b g) with
        | top => simp
        | coe zb =>
          rw [hva] at ha1; rw [hvb] at hb1
          rw [← WithTop.coe_add]
          have h1 := WithTop.coe_le_coe.mp ha1
          have h2 := WithTop.coe_le_coe.mp hb1
          apply WithTop.coe_le_coe.mpr
          have hmZ : (m : ℤ) = (a : ℤ) + (b : ℤ) := by exact_mod_cast hab.symm
          linarith
      · have hadd := add_le_add ha0 hb0
        simpa using hadd
      · intro hm2
        by_cases ha_ge2 : 2 ≤ a
        · have := add_le_add (ha2 ha_ge2) hb0; simpa using this
        · by_cases hb_ge2 : 2 ≤ b
          · have := add_le_add ha0 (hb2 hb_ge2); simpa using this
          · have ha_1 : 1 ≤ a := by omega
            have hb_1 : 1 ≤ b := by omega
            have hsum := add_le_add (ha1' ha_1) (hb1' hb_1)
            have h2eq : (1 : WithTop ℤ) + (1 : WithTop ℤ) = (2 : WithTop ℤ) := by
              rw [← WithTop.coe_one, ← WithTop.coe_add]; rfl
            rw [h2eq] at hsum
            exact hsum
      · intro hm1
        by_cases ha_1 : 1 ≤ a
        · have := add_le_add (ha1' ha_1) hb0; simpa using this
        · have hb_1 : 1 ≤ b := by omega
          have := add_le_add ha0 (hb1' hb_1); simpa using this
    -- Lift termwise bounds to the sum
    have hsum_v : ∀ B : WithTop ℤ,
        (∀ i ∈ Finset.range (m + 1), B ≤ vpi (PowerSeries.coeff i f * PowerSeries.coeff (m - i) g)) →
        B ≤ vpi (∑ i ∈ Finset.range (m + 1), PowerSeries.coeff i f * PowerSeries.coeff (m - i) g) :=
      fun B h => vpi_finset_sum_ge _ _ B h
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Need p^2 * vpi(sum) ≥ m; since p^2 * z ≥ m ↔ z ≥ ceil(m / p^2)
      let p2 : ℤ := ((p * p : ℕ) : ℤ)
      have hp2pos : 0 < p2 := by have := hp.out.pos; positivity
      let zmin : ℤ := ((m : ℤ) + p2 - 1) / p2
      have hzmin_ge : (m : ℤ) ≤ p2 * zmin := by
        have hdiv := Int.mul_ediv_add_emod ((m : ℤ) + p2 - 1) p2
        have hrem : ((m : ℤ) + p2 - 1) % p2 < p2 := Int.emod_lt_of_pos _ hp2pos
        dsimp only [zmin]; linarith
      have hzmin_le : ∀ z : ℤ, (m : ℤ) ≤ p2 * z → zmin ≤ z := by
        intro z hz
        dsimp only [zmin]
        have hlt : (m : ℤ) + p2 - 1 < p2 * (z + 1) := by linarith
        have := Int.ediv_lt_of_lt_mul hp2pos (by linarith : (m : ℤ) + p2 - 1 < (z + 1) * p2)
        omega
      have hsum_z : (zmin : WithTop ℤ) ≤
          vpi (∑ i ∈ Finset.range (m + 1), PowerSeries.coeff i f * PowerSeries.coeff (m - i) g) := by
        apply hsum_v
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hb := (hmul_b i (m - i) (by omega)).1
        cases hv : vpi (PowerSeries.coeff i f * PowerSeries.coeff (m - i) g) with
        | top => exact le_top
        | coe z =>
          rw [hv] at hb
          exact WithTop.coe_le_coe.mpr (hzmin_le z (WithTop.coe_le_coe.mp hb))
      cases hvs : vpi (∑ i ∈ Finset.range (m + 1), PowerSeries.coeff i f * PowerSeries.coeff (m - i) g) with
      | top => exact le_top
      | coe z =>
        rw [hvs] at hsum_z
        have hz := WithTop.coe_le_coe.mp hsum_z
        exact WithTop.coe_le_coe.mpr (by dsimp only [p2] at hzmin_ge; nlinarith)
    · exact hsum_v 0 (fun i hi => (hmul_b i (m - i) (by have := Finset.mem_range.mp hi; omega)).2.1)
    · intro hm2
      exact hsum_v 2 (fun i hi => (hmul_b i (m - i) (by have := Finset.mem_range.mp hi; omega)).2.2.1 hm2)
    · intro hm1
      exact hsum_v 1 (fun i hi => (hmul_b i (m - i) (by have := Finset.mem_range.mp hi; omega)).2.2.2 hm1)
  -- Show EP is Good
  have hGood_EP : Good EP := by
    intro m
    have hc : PowerSeries.coeff m EP =
        (piEl (p := p) (k := k)) ^ m * ((PowerSeries.coeff m (artinHasse p) : ℚ) : KExt p k) := by
      simp [EP, PowerSeries.coeff_rescale, PowerSeries.coeff_map]
    have hv_ge : ((m : ℤ) : WithTop ℤ) ≤ vpi (PowerSeries.coeff m EP) := by
      rw [hc, vpi_mul, vpi_piEl_pow]
      have h0 := vpi_rat_nonneg_of_isPIntRat (p := p) (k := k) (artinHasse_isPIntRat p m)
      have hadd := add_le_add (le_rfl : ((m : ℤ) : WithTop ℤ) ≤ _) h0
      simpa using hadd
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases hv : vpi (PowerSeries.coeff m EP) with
      | top => exact le_top
      | coe z =>
        rw [hv] at hv_ge
        have hz := WithTop.coe_le_coe.mp hv_ge
        have hp2 : (1 : ℤ) ≤ ((p * p : ℕ) : ℤ) := by
          exact_mod_cast (by have := hp.out.pos; nlinarith : 1 ≤ p * p)
        exact WithTop.coe_le_coe.mpr (by nlinarith)
    · exact (WithTop.coe_le_coe.mpr (Nat.cast_nonneg m)).trans hv_ge
    · intro hm2; exact (WithTop.coe_le_coe.mpr (by exact_mod_cast hm2)).trans hv_ge
    · intro hm1; exact (WithTop.coe_le_coe.mpr (by exact_mod_cast hm1)).trans hv_ge
  -- Show each factor exp((-π^{p^r}/p^r) T^{p^r}) with r ≥ 2 is Good
  have hGood_factor : ∀ r ∈ Rset,
      Good (expMonomial (-(piEl (p := p) (k := k)) ^ (p ^ r) / ((p ^ r : ℕ) : KExt p k)) (p ^ r)) := by
    intro r hr m
    have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    rw [expMonomial, PowerSeries.coeff_mk]
    by_cases hdiv : p ^ r ∣ m
    · rw [if_pos hdiv]
      have hm_eq : m = (m / p ^ r) * p ^ r := (Nat.div_mul_cancel hdiv).symm
      cases hj_eq : m / p ^ r with
      | zero =>
        rw [hj_eq] at hm_eq
        have hm0 : m = 0 := by simpa using hm_eq
        subst hm0
        simp [vpi_one]
      | succ j' =>
        set j := j' + 1
        have hjpos : 1 ≤ j := Nat.succ_pos j'
        have hpr_ne : ((p ^ r : ℕ) : KExt p k) ≠ 0 :=
          Nat.cast_ne_zero.mpr (pow_ne_zero r hp.out.ne_zero)
        have hfac_ne : (j.factorial : KExt p k) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        have hv_pr : vpi (p := p) (k := k) ((p ^ r : ℕ) : KExt p k) =
            ((((p - 1 : ℕ) : ℤ) * (r : ℤ) : ℤ) : WithTop ℤ) := by
          rw [vpi_nat (p ^ r) (pow_ne_zero r hp.out.ne_zero), padicValNat.prime_pow]
        have hv_c : vpi (-(piEl (p := p) (k := k)) ^ (p ^ r) / ((p ^ r : ℕ) : KExt p k)) =
            (((p ^ r : ℕ) : ℤ) - ((p - 1 : ℕ) : ℤ) * (r : ℤ) : ℤ) := by
          rw [vpi_div hpr_ne _ hv_pr, vpi_neg, vpi_piEl_pow, ← WithTop.coe_add]
          rfl
        have hv_fac : vpi (p := p) (k := k) (j.factorial : KExt p k) =
            ((((p - 1 : ℕ) : ℤ) * (padicValNat p j.factorial : ℤ) : ℤ) : WithTop ℤ) :=
          vpi_nat j.factorial (Nat.factorial_ne_zero j)
        have hv_term : vpi ((-(piEl (p := p) (k := k)) ^ (p ^ r) / ((p ^ r : ℕ) : KExt p k)) ^ j /
            (j.factorial : KExt p k)) =
            (((j : ℤ) * (((p ^ r : ℕ) : ℤ) - ((p - 1 : ℕ) : ℤ) * (r : ℤ)) -
              ((p - 1 : ℕ) : ℤ) * (padicValNat p j.factorial : ℤ) : ℤ) : WithTop ℤ) := by
          rw [vpi_div hfac_ne _ hv_fac, vpi_pow, hv_c, ← WithTop.coe_add]
          rfl
        have hleg : ((p - 1 : ℕ) : ℤ) * (padicValNat p j.factorial : ℤ) ≤ (j : ℤ) - 1 := by
          have := legendre_bound p j hjpos
          zify [hjpos] at this ⊢; exact this
        have hpow_ge : ((p ^ (r - 2) : ℕ) : ℤ) + ((p - 1 : ℕ) : ℤ) * (r : ℤ) + 1 ≤ ((p ^ r : ℕ) : ℤ) := by
          exact_mod_cast pow_sub_linear_ge p r hr2
        have hval_low : (j : ℤ) * ((p ^ (r - 2) : ℕ) : ℤ) + 1 ≤
            (j : ℤ) * (((p ^ r : ℕ) : ℤ) - ((p - 1 : ℕ) : ℤ) * (r : ℤ)) -
              ((p - 1 : ℕ) : ℤ) * (padicValNat p j.factorial : ℤ) := by
          nlinarith
        have hpr2_pos : (1 : ℤ) ≤ ((p ^ (r - 2) : ℕ) : ℤ) := by
          exact_mod_cast Nat.one_le_pow (r - 2) p hp.out.pos
        have hjZ : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hjpos
        have hval_ge2 : (2 : ℤ) ≤
            (j : ℤ) * (((p ^ r : ℕ) : ℤ) - ((p - 1 : ℕ) : ℤ) * (r : ℤ)) -
              ((p - 1 : ℕ) : ℤ) * (padicValNat p j.factorial : ℤ) := by
          nlinarith
        have hm_p2 : (m : ℤ) = ((p * p : ℕ) : ℤ) * ((j : ℤ) * ((p ^ (r - 2) : ℕ) : ℤ)) := by
          have h1 : p ^ r = p * p * p ^ (r - 2) := by
            conv_lhs => rw [show r = 2 + (r - 2) by omega]
            rw [pow_add, sq]
          have h2 : m = p * p * (j * p ^ (r - 2)) := by
            rw [hj_eq] at hm_eq
            rw [hm_eq, h1]; ring
          exact_mod_cast h2
        rw [hv_term]
        refine ⟨?_, ?_, fun _ => ?_, fun _ => ?_⟩
        · apply WithTop.coe_le_coe.mpr
          have hp2pos : (0 : ℤ) ≤ ((p * p : ℕ) : ℤ) := by positivity
          nlinarith
        · exact WithTop.coe_le_coe.mpr (by linarith)
        · exact WithTop.coe_le_coe.mpr hval_ge2
        · exact WithTop.coe_le_coe.mpr (by linarith)
    · rw [if_neg hdiv]; simp [vpi_zero]
  -- Combine by induction on Rset
  have hGood_tail : Good tailProd := by
    dsimp only [tailProd]
    have hprod_good : ∀ S : Finset ℕ, S ⊆ Rset →
        Good (∏ r ∈ S, expMonomial (-(piEl (p := p) (k := k)) ^ (p ^ r) / ((p ^ r : ℕ) : KExt p k)) (p ^ r)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simpa using hGood_one
      | @insert r S hr ih =>
        intro hsub
        rw [Finset.prod_insert hr]
        exact hGood_mul (hGood_factor r (hsub (Finset.mem_insert_self r S)))
          (ih ((Finset.subset_insert r S).trans hsub))
    exact hprod_good Rset (Finset.Subset.refl _)
  rw [hcoeff_eq]
  exact hGood_mul hGood_EP hGood_tail n

lemma thetaSeries_coeff_val_ge (n : ℕ) :
    ((n : ℤ) : WithTop ℤ) ≤
      (match vpi (PowerSeries.coeff n (thetaSeries p k)) with
       | ⊤ => ⊤
       | (z : ℤ) => ((((p * p : ℕ) : ℤ) * z : ℤ) : WithTop ℤ)) :=
  (thetaSeries_coeff_bounds n).1

/-- Evaluate a power series `f` at `1` via `ksum`, when its coefficients converge to 0. -/
def evalAtOne (f : PowerSeries (KExt p k))
    (hf : ∀ B : ℤ, ∃ M : ℕ, ∀ n ≥ M, (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n f)) : KExt p k :=
  ksum (fun n => PowerSeries.coeff n f) hf

lemma evalAtOne_congr {f g : PowerSeries (KExt p k)} (hfg : f = g)
    (hf : ∀ B : ℤ, ∃ M : ℕ, ∀ n ≥ M, (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n f))
    (hg : ∀ B : ℤ, ∃ M : ℕ, ∀ n ≥ M, (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n g)) :
    evalAtOne f hf = evalAtOne g hg := by
  subst hfg; rfl

lemma evalAtOne_mul {f g : PowerSeries (KExt p k)}
    (hf : ∀ B : ℤ, ∃ M : ℕ, ∀ n ≥ M, (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n f))
    (hg : ∀ B : ℤ, ∃ M : ℕ, ∀ n ≥ M, (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n g))
    (hfg : ∀ B : ℤ, ∃ M : ℕ, ∀ n ≥ M, (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n (f * g))) :
    evalAtOne (f * g) hfg = evalAtOne f hf * evalAtOne g hg := by
  unfold evalAtOne
  have heq : ∀ n, PowerSeries.coeff n (f * g) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
    intro n
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun a b =>
        PowerSeries.coeff a f * PowerSeries.coeff b g)]
  have hc : ∀ B : ℤ, ∃ M : ℕ, ∀ n ≥ M,
      (B : WithTop ℤ) ≤ vpi (∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g) :=
    fun B => by obtain ⟨M, hM⟩ := hfg B; exact ⟨M, fun n hn => by rw [← heq n]; exact hM n hn⟩
  have h1 : ksum (fun n => PowerSeries.coeff n (f * g)) hfg =
      ksum (fun n => ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g) hc := by
    apply ksum_unique
    intro C
    obtain ⟨N, hN⟩ := ksum_spec (fun n => ∑ i ∈ Finset.range (n + 1),
      PowerSeries.coeff i f * PowerSeries.coeff (n - i) g) hc C
    refine ⟨N, fun M hM => ?_⟩
    simpa [heq] using hN M hM
  rw [h1]
  exact ksum_cauchy_mul hf hg hc

lemma evalAtOne_one :
    evalAtOne (1 : PowerSeries (KExt p k)) (fun _ => ⟨1, fun n hn => by
      rw [PowerSeries.coeff_one, if_neg (by omega), vpi_zero]; exact le_top⟩) = 1 := by
  unfold evalAtOne
  rw [ksum_of_fin_supp (N := 1) (fun n hn => by rw [PowerSeries.coeff_one, if_neg (by omega)])]
  simp

lemma conv_of_linear_val {f : PowerSeries (KExt p k)} {D : ℕ} (hD : 0 < D)
    (hf : ∀ n : ℕ, ((n : ℤ) : WithTop ℤ) ≤
      match vpi (PowerSeries.coeff n f) with
      | ⊤ => ⊤
      | (z : ℤ) => (((D : ℤ) * z : ℤ) : WithTop ℤ)) :
    ∀ B : ℤ, ∃ M : ℕ, ∀ n ≥ M, (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n f) := by
  intro B
  refine ⟨D * (B.toNat + 1), fun n hn => ?_⟩
  have h := hf n
  cases hv : vpi (PowerSeries.coeff n f) with
  | top => exact le_top
  | coe z =>
    rw [hv] at h
    have hz := WithTop.coe_le_coe.mp h
    apply WithTop.coe_le_coe.mpr
    have hDpos : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
    have hnZ : (D : ℤ) * ((B.toNat : ℤ) + 1) ≤ (n : ℤ) := by exact_mod_cast hn
    have hB : B ≤ (B.toNat : ℤ) := Int.self_le_toNat B
    nlinarith

lemma thetaSeries_rescale_conv {t : KExt p k} (ht : (0 : WithTop ℤ) ≤ vpi t) :
    ∀ B : ℤ, ∃ M : ℕ, ∀ n ≥ M,
      (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n (PowerSeries.rescale t (thetaSeries p k))) := by
  apply conv_of_linear_val (D := p * p) (by have := hp.out.pos; positivity)
  intro n
  rw [PowerSeries.coeff_rescale, vpi_mul]
  have htn : (0 : WithTop ℤ) ≤ vpi (t ^ n) := by
    rw [vpi_pow]
    cases hvt : vpi t with
    | top => cases n <;> simp
    | coe zt =>
      rw [hvt] at ht
      have hzt : 0 ≤ zt := WithTop.coe_le_coe.mp ht
      exact WithTop.coe_le_coe.mpr (by nlinarith)
  have hth := thetaSeries_coeff_val_ge (p := p) (k := k) n
  cases hv1 : vpi (t ^ n) with
  | top => simp
  | coe z1 =>
  cases hv2 : vpi (PowerSeries.coeff n (thetaSeries p k)) with
  | top => simp
  | coe z2 =>
    rw [hv1] at htn; rw [hv2] at hth
    rw [← WithTop.coe_add]
    have hz1 : 0 ≤ z1 := WithTop.coe_le_coe.mp htn
    have hz2 : (n : ℤ) ≤ ((p * p : ℕ) : ℤ) * z2 := WithTop.coe_le_coe.mp hth
    exact WithTop.coe_le_coe.mpr (by nlinarith)

/-- Evaluation `θ(t) = ∑ λ_n t^n` for `vπ(t) ≥ 0`. -/
def thetaEval (t : KExt p k) (ht : (0 : WithTop ℤ) ≤ vpi t) : KExt p k :=
  evalAtOne (PowerSeries.rescale t (thetaSeries p k)) (thetaSeries_rescale_conv ht)

lemma expMonomial_conv {c : KExt p k} (hc : (2 : WithTop ℤ) ≤ vpi c) {d : ℕ} (hd : 0 < d) :
    ∀ B : ℤ, ∃ M : ℕ, ∀ n ≥ M, (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n (expMonomial c d)) := by
  apply conv_of_linear_val (D := d) hd
  intro n
  rw [expMonomial, PowerSeries.coeff_mk]
  split_ifs with hdiv
  · have hn_eq : n = d * (n / d) := (Nat.mul_div_cancel' hdiv).symm
    cases hj_eq : n / d with
    | zero =>
      rw [hj_eq] at hn_eq
      have hn0 : n = 0 := by simpa using hn_eq
      subst hn0; simp [vpi_one]
    | succ j' =>
      set j := j' + 1
      rw [hj_eq] at hn_eq
      have hjpos : 1 ≤ j := Nat.succ_pos j'
      have hfac_ne : (j.factorial : KExt p k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hv_fac : vpi (p := p) (k := k) (j.factorial : KExt p k) =
          ((((p - 1 : ℕ) : ℤ) * (padicValNat p j.factorial : ℤ) : ℤ) : WithTop ℤ) :=
        vpi_nat j.factorial (Nat.factorial_ne_zero j)
      rw [vpi_div hfac_ne _ hv_fac, vpi_pow]
      cases hvc : vpi c with
      | top => simp [show j ≠ 0 by omega]
      | coe zc =>
        rw [hvc] at hc
        have hzc : 2 ≤ zc := WithTop.coe_le_coe.mp hc
        have hleg : ((p - 1 : ℕ) : ℤ) * (padicValNat p j.factorial : ℤ) ≤ (j : ℤ) - 1 := by
          have := legendre_bound p j hjpos
          zify [hjpos] at this ⊢; exact this
        rw [← WithTop.coe_add]
        apply WithTop.coe_le_coe.mpr
        have hnZ : (n : ℤ) = (d : ℤ) * (j : ℤ) := by exact_mod_cast hn_eq
        have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
        nlinarith
  · simp [vpi_zero]

lemma evalAtOne_expMonomial_eq {c : KExt p k} (hc : (2 : WithTop ℤ) ≤ vpi c)
    {d : ℕ} (hd : 0 < d) :
    evalAtOne (expMonomial c d) (expMonomial_conv hc hd) =
      evalAtOne (expMonomial c 1) (expMonomial_conv hc one_pos) := by
  unfold evalAtOne
  apply ksum_unique
  intro C
  obtain ⟨N, hN⟩ := ksum_spec (fun n => PowerSeries.coeff n (expMonomial c 1))
    (expMonomial_conv hc one_pos) C
  refine ⟨d * N, fun M hM => ?_⟩
  have hpart : ∑ n ∈ Finset.range M, PowerSeries.coeff n (expMonomial c d) =
      ∑ j ∈ Finset.range ((M + d - 1) / d), PowerSeries.coeff j (expMonomial c 1) := by
    simp only [expMonomial, PowerSeries.coeff_mk, one_dvd, ↓reduceIte, Nat.div_one]
    rw [← Finset.sum_filter]
    have hbij : (Finset.range M).filter (fun n => d ∣ n) =
        (Finset.range ((M + d - 1) / d)).image (fun j => d * j) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hnM, ⟨j, rfl⟩⟩
        refine ⟨j, ?_, rfl⟩
        have hdiv_lt : (j + 1) * d ≤ M + d - 1 := by
          have h1 : d * j = j * d := mul_comm d j
          zify [show 1 ≤ M + d by omega]; nlinarith
        have hle_div : j + 1 ≤ (M + d - 1) / d := (Nat.le_div_iff_mul_le hd).mpr hdiv_lt
        omega
      · rintro ⟨j, hj, rfl⟩
        refine ⟨?_, ⟨j, rfl⟩⟩
        have h1 : (j + 1) * d ≤ ((M + d - 1) / d) * d := Nat.mul_le_mul_right d hj
        have h2 : ((M + d - 1) / d) * d ≤ M + d - 1 := Nat.div_mul_le_self _ _
        have h3 : d * j = j * d := mul_comm d j
        zify [show 1 ≤ M + d by omega] at h1 h2 ⊢; nlinarith
    rw [hbij, Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hd hab)]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.mul_div_cancel_left j hd]
  rw [hpart]
  apply hN ((M + d - 1) / d)
  show N ≤ (M + d - 1) / d
  rw [Nat.le_div_iff_mul_le hd]
  have : d * N = N * d := mul_comm d N
  omega

lemma evalAtOne_expMonomial_mul_neg {c : KExt p k} (hc : (2 : WithTop ℤ) ≤ vpi c)
    {d : ℕ} (hd : 0 < d) :
    evalAtOne (expMonomial c 1) (expMonomial_conv hc one_pos) *
      evalAtOne (expMonomial (-c) d) (expMonomial_conv (by rwa [vpi_neg]) hd) = 1 := by
  have hcneg : (2 : WithTop ℤ) ≤ vpi (-c) := by rwa [vpi_neg]
  rw [evalAtOne_expMonomial_eq hcneg hd]
  have hprod : expMonomial c 1 * expMonomial (-c) 1 = 1 := by
    rw [← zetaSeries_monomial c one_pos, ← zetaSeries_monomial (-c) one_pos, ← zetaSeries_add]
    have h0 : (fun m => (if m + 1 = 1 then ((1 : ℕ) : KExt p k) * c else 0) +
        (if m + 1 = 1 then ((1 : ℕ) : KExt p k) * (-c) else 0)) = (fun _ => 0) := by
      ext m; split_ifs <;> ring
    rw [h0, zetaSeries_zero]
  have hconv1 : ∀ B : ℤ, ∃ M : ℕ, ∀ n ≥ M,
      (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n (expMonomial c 1 * expMonomial (-c) 1)) := by
    rw [hprod]
    intro _; exact ⟨1, fun n hn => by rw [PowerSeries.coeff_one, if_neg (by omega), vpi_zero]; exact le_top⟩
  rw [← evalAtOne_mul _ _ hconv1]
  have heq : evalAtOne (expMonomial c 1 * expMonomial (-c) 1) hconv1 = 1 := by
    unfold evalAtOne
    rw [ksum_of_fin_supp (N := 1) (fun n hn => by rw [hprod, PowerSeries.coeff_one, if_neg (by omega)])]
    simp [hprod]
  exact heq

/-- `θ(1) ≠ 1` because `vπ(θ(1) - 1) = vπ(π) = 1`. -/
lemma thetaEval_one_ne_one :
    thetaEval (p := p) (k := k) 1 (by simp [vpi_one]) ≠ 1 := by
  intro h1
  have hval : vpi (thetaEval (p := p) (k := k) 1 (by simp [vpi_one]) - 1) = 1 := by
    have hsplit : thetaEval (p := p) (k := k) 1 (by simp [vpi_one]) - 1 =
        piEl (p := p) (k := k) +
          (thetaEval (p := p) (k := k) 1 (by simp [vpi_one]) -
            ∑ n ∈ Finset.range 2, PowerSeries.coeff n (PowerSeries.rescale 1 (thetaSeries p k))) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [PowerSeries.coeff_rescale, pow_zero, pow_one, one_mul,
        thetaSeries_coeff_zero, thetaSeries_coeff_one]
      ring
    rw [hsplit]
    have htail : (2 : WithTop ℤ) ≤ vpi (thetaEval (p := p) (k := k) 1 (by simp [vpi_one]) -
        ∑ n ∈ Finset.range 2, PowerSeries.coeff n (PowerSeries.rescale 1 (thetaSeries p k))) := by
      obtain ⟨N, hN⟩ := ksum_spec (fun n => PowerSeries.coeff n (PowerSeries.rescale 1 (thetaSeries p k)))
        (thetaSeries_rescale_conv (by simp [vpi_one])) 2
      let M := max N 2
      have hM := hN M (le_max_left N 2)
      have hdiff : thetaEval (p := p) (k := k) 1 (by simp [vpi_one]) -
          ∑ n ∈ Finset.range 2, PowerSeries.coeff n (PowerSeries.rescale 1 (thetaSeries p k)) =
          (ksum (fun n => PowerSeries.coeff n (PowerSeries.rescale 1 (thetaSeries p k)))
            (thetaSeries_rescale_conv (by simp [vpi_one])) -
            ∑ n ∈ Finset.range M, PowerSeries.coeff n (PowerSeries.rescale 1 (thetaSeries p k))) +
          ∑ n ∈ Finset.Ico 2 M, PowerSeries.coeff n (PowerSeries.rescale 1 (thetaSeries p k)) := by
        unfold thetaEval evalAtOne
        have := Finset.sum_range_add_sum_Ico
          (fun n => PowerSeries.coeff n (PowerSeries.rescale 1 (thetaSeries p k))) (le_max_right N 2)
        linear_combination -this
      rw [hdiff]
      refine (le_min hM ?_).trans (vpi_add _ _)
      apply vpi_finset_sum_ge
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
      simpa [PowerSeries.coeff_rescale] using (thetaSeries_coeff_bounds (p := p) (k := k) n).2.2.1 hn2
    have hlt : vpi (piEl (p := p) (k := k)) <
        vpi (thetaEval (p := p) (k := k) 1 (by simp [vpi_one]) -
          ∑ n ∈ Finset.range 2, PowerSeries.coeff n (PowerSeries.rescale 1 (thetaSeries p k))) := by
      rw [vpi_piEl]
      exact (WithTop.coe_lt_coe.mpr (by omega : (1 : ℤ) < 2)).trans_le htail
    rw [vpi_add_eq_left_of_lt hlt, vpi_piEl]
  rw [h1, sub_self, vpi_zero] at hval
  exact WithTop.top_ne_coe hval

/-- `θ(1)^p = 1`. -/
lemma thetaEval_one_pow_p :
    thetaEval (p := p) (k := k) 1 (by simp [vpi_one]) ^ p = 1 := by
  -- Evaluate θ(T)^p = exp(p π T) * exp(-p π T^p) at T = 1
  have hpow_series : (thetaSeries p k) ^ p =
      expMonomial ((p : KExt p k) * piEl (p := p) (k := k)) 1 *
      expMonomial (-((p : KExt p k) * piEl (p := p) (k := k))) p := by
    rw [thetaSeries, ← zetaSeries_nsmul p,
      ← zetaSeries_monomial _ one_pos, ← zetaSeries_monomial _ hp.out.pos, ← zetaSeries_add]
    congr 1; ext m
    have hp2 : 2 ≤ p := hp.out.two_le
    by_cases hm0 : m = 0
    · subst hm0
      simp only [↓reduceIte, zero_add, show (1 : ℕ) ≠ p by omega, Nat.cast_one, one_mul, add_zero]
    · by_cases hmp : m = p - 1
      · rw [if_neg hm0, if_pos hmp, if_neg (by omega : m + 1 ≠ 1), if_pos (by omega : m + 1 = p)]
        ring
      · rw [if_neg hm0, if_neg hmp, if_neg (by omega : m + 1 ≠ 1), if_neg (by omega : m + 1 ≠ p)]
        ring
  have hc_val : ((2 : ℤ) : WithTop ℤ) ≤ vpi ((p : KExt p k) * piEl (p := p) (k := k)) := by
    rw [vpi_mul, vpi_p, vpi_piEl, ← WithTop.coe_one, ← WithTop.coe_add]
    have hp2 : 2 ≤ p := hp.out.two_le
    exact WithTop.coe_le_coe.mpr (by omega)
  have hconv_pow : ∀ m : ℕ, ∀ B : ℤ, ∃ M : ℕ, ∀ n ≥ M,
      (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n ((thetaSeries p k) ^ m)) := by
    intro m
    induction m with
    | zero =>
      intro _; exact ⟨1, fun n hn => by rw [pow_zero, PowerSeries.coeff_one, if_neg (by omega), vpi_zero]; exact le_top⟩
    | succ m ih =>
      -- Bound directly via Good or Cauchy product convergence
      intro B
      have hconv_th := thetaSeries_rescale_conv (p := p) (k := k) (t := 1) (by simp [vpi_one])
      have hres1 : PowerSeries.rescale (1 : KExt p k) (thetaSeries p k) = thetaSeries p k := by
        ext n; simp
      rw [hres1] at hconv_th
      -- Actually prove a clean general lemma for Cauchy product convergence!
      have hlow : ∀ (f : PowerSeries (KExt p k)),
          (∀ C : ℤ, ∃ M : ℕ, ∀ n ≥ M, (C : WithTop ℤ) ≤ vpi (PowerSeries.coeff n f)) →
          ∃ B0 : ℤ, ∀ n : ℕ, (B0 : WithTop ℤ) ≤ vpi (PowerSeries.coeff n f) := by
        intro f hf
        obtain ⟨M, hM⟩ := hf 0
        have hfin : ∀ N : ℕ, ∃ B0 : ℤ, B0 ≤ 0 ∧ ∀ n < N, (B0 : WithTop ℤ) ≤ vpi (PowerSeries.coeff n f) := by
          intro N
          induction N with
          | zero => exact ⟨0, le_rfl, fun n hn => by omega⟩
          | succ N ihN =>
            obtain ⟨B0, hB0, hBN⟩ := ihN
            cases hv : vpi (PowerSeries.coeff N f) with
            | top =>
              refine ⟨B0, hB0, fun n hn => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
              · exact hBN n hlt
              · rw [hv]; exact le_top
            | coe z =>
              refine ⟨min B0 z, (min_le_left _ _).trans hB0, fun n hn => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
              · exact (WithTop.coe_le_coe.mpr (min_le_left B0 z)).trans (hBN n hlt)
              · rw [hv]; exact WithTop.coe_le_coe.mpr (min_le_right B0 z)
        obtain ⟨B0, hB0, hBM⟩ := hfin M
        exact ⟨B0, fun n => if hn : n < M then hBM n hn else (WithTop.coe_le_coe.mpr hB0).trans (hM n (le_of_not_gt hn))⟩
      obtain ⟨B1, hB1⟩ := hlow ((thetaSeries p k) ^ m) ih
      obtain ⟨B2, hB2⟩ := hlow (thetaSeries p k) hconv_th
      obtain ⟨M1, hM1⟩ := ih (B - B2)
      obtain ⟨M2, hM2⟩ := hconv_th (B - B1)
      refine ⟨M1 + M2, fun n hn => ?_⟩
      rw [pow_succ, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun a b =>
          PowerSeries.coeff a ((thetaSeries p k) ^ m) * PowerSeries.coeff b (thetaSeries p k))]
      apply vpi_finset_sum_ge
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [vpi_mul]
      by_cases hi1 : M1 ≤ i
      · have := add_le_add (hM1 i hi1) (hB2 (n - i))
        rw [← WithTop.coe_add] at this; simpa using this
      · have hi2 : M2 ≤ n - i := by omega
        have := add_le_add (hB1 i) (hM2 (n - i) hi2)
        rw [← WithTop.coe_add] at this; simpa using this
  have hres1 : PowerSeries.rescale (1 : KExt p k) (thetaSeries p k) = thetaSeries p k := by
    ext n; simp
  have heval_pow : ∀ m : ℕ,
      evalAtOne ((thetaSeries p k) ^ m) (hconv_pow m) =
        thetaEval (p := p) (k := k) 1 (by simp [vpi_one]) ^ m := by
    intro m
    induction m with
    | zero =>
      conv_rhs => rw [pow_zero]
      exact (evalAtOne_congr (pow_zero (thetaSeries p k)) (hconv_pow 0) _).trans evalAtOne_one
    | succ m ih =>
      conv_rhs => rw [pow_succ, ← ih]
      have hconv_th : ∀ B : ℤ, ∃ M : ℕ, ∀ n ≥ M,
          (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n (thetaSeries p k)) := by
        simpa [hres1] using thetaSeries_rescale_conv (p := p) (k := k) (t := 1) (by simp [vpi_one])
      have h1 : thetaEval (p := p) (k := k) 1 (by simp [vpi_one]) = evalAtOne (thetaSeries p k) hconv_th :=
        evalAtOne_congr hres1 _ hconv_th
      rw [h1]
      have hcm1 : ∀ B : ℤ, ∃ M : ℕ, ∀ n ≥ M,
          (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n ((thetaSeries p k) ^ m * thetaSeries p k)) := by
        simpa [pow_succ] using hconv_pow (m + 1)
      exact (evalAtOne_congr (pow_succ (thetaSeries p k) m) (hconv_pow (m + 1)) hcm1).trans
        (evalAtOne_mul (hconv_pow m) hconv_th hcm1)
  rw [← heval_pow p]
  have hconv_prod : ∀ B : ℤ, ∃ M : ℕ, ∀ n ≥ M,
      (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n
        (expMonomial ((p : KExt p k) * piEl (p := p) (k := k)) 1 *
         expMonomial (-((p : KExt p k) * piEl (p := p) (k := k))) p)) := by
    rw [← hpow_series]; exact hconv_pow p
  have heq_eval : evalAtOne ((thetaSeries p k) ^ p) (hconv_pow p) =
      evalAtOne (expMonomial ((p : KExt p k) * piEl (p := p) (k := k)) 1 *
        expMonomial (-((p : KExt p k) * piEl (p := p) (k := k))) p) hconv_prod := by
    unfold evalAtOne
    apply ksum_unique
    intro C
    obtain ⟨N, hN⟩ := ksum_spec (fun n => PowerSeries.coeff n
      (expMonomial ((p : KExt p k) * piEl (p := p) (k := k)) 1 *
       expMonomial (-((p : KExt p k) * piEl (p := p) (k := k))) p)) hconv_prod C
    refine ⟨N, fun M hM => ?_⟩
    simpa [hpow_series] using hN M hM
  rw [heq_eval, evalAtOne_mul (expMonomial_conv hc_val one_pos)
    (expMonomial_conv (by rwa [vpi_neg]) hp.out.pos) hconv_prod]
  exact evalAtOne_expMonomial_mul_neg hc_val hp.out.pos

/-! #### Section 5.3: Character identity and additive character orthogonality -/

lemma series_conv_mul {f g : PowerSeries (KExt p k)}
    (hf : ∀ B : ℤ, ∃ M : ℕ, ∀ n ≥ M, (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n f))
    (hg : ∀ B : ℤ, ∃ M : ℕ, ∀ n ≥ M, (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n g)) :
    ∀ B : ℤ, ∃ M : ℕ, ∀ n ≥ M, (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n (f * g)) := by
  have hlow : ∀ (h : PowerSeries (KExt p k)),
      (∀ C : ℤ, ∃ M : ℕ, ∀ n ≥ M, (C : WithTop ℤ) ≤ vpi (PowerSeries.coeff n h)) →
      ∃ B0 : ℤ, ∀ n : ℕ, (B0 : WithTop ℤ) ≤ vpi (PowerSeries.coeff n h) := by
    intro h hh
    obtain ⟨M, hM⟩ := hh 0
    have hfin : ∀ N : ℕ, ∃ B0 : ℤ, B0 ≤ 0 ∧ ∀ n < N, (B0 : WithTop ℤ) ≤ vpi (PowerSeries.coeff n h) := by
      intro N
      induction N with
      | zero => exact ⟨0, le_rfl, fun n hn => by omega⟩
      | succ N ihN =>
        obtain ⟨B0, hB0, hBN⟩ := ihN
        cases hv : vpi (PowerSeries.coeff N h) with
        | top =>
          refine ⟨B0, hB0, fun n hn => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
          · exact hBN n hlt
          · rw [hv]; exact le_top
        | coe z =>
          refine ⟨min B0 z, (min_le_left _ _).trans hB0, fun n hn => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
          · exact (WithTop.coe_le_coe.mpr (min_le_left B0 z)).trans (hBN n hlt)
          · rw [hv]; exact WithTop.coe_le_coe.mpr (min_le_right B0 z)
    obtain ⟨B0, hB0, hBM⟩ := hfin M
    exact ⟨B0, fun n => if hn : n < M then hBM n hn else (WithTop.coe_le_coe.mpr hB0).trans (hM n (le_of_not_gt hn))⟩
  obtain ⟨B1, hB1⟩ := hlow f hf
  obtain ⟨B2, hB2⟩ := hlow g hg
  intro B
  obtain ⟨M1, hM1⟩ := hf (B - B2)
  obtain ⟨M2, hM2⟩ := hg (B - B1)
  refine ⟨M1 + M2, fun n hn => ?_⟩
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun a b =>
      PowerSeries.coeff a f * PowerSeries.coeff b g)]
  apply vpi_finset_sum_ge
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [vpi_mul]
  by_cases hi1 : M1 ≤ i
  · have := add_le_add (hM1 i hi1) (hB2 (n - i))
    rw [← WithTop.coe_add] at this; simpa using this
  · have hi2 : M2 ≤ n - i := by omega
    have := add_le_add (hB1 i) (hM2 (n - i) hi2)
    rw [← WithTop.coe_add] at this; simpa using this

lemma series_conv_prod {ι : Type*} (S : Finset ι) (f : ι → PowerSeries (KExt p k))
    (hf : ∀ i ∈ S, ∀ B : ℤ, ∃ M : ℕ, ∀ n ≥ M, (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n (f i))) :
    ∀ B : ℤ, ∃ M : ℕ, ∀ n ≥ M, (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n (∏ i ∈ S, f i)) := by
  induction S using Finset.induction_on with
  | empty =>
    intro _; exact ⟨1, fun n hn => by rw [Finset.prod_empty, PowerSeries.coeff_one, if_neg (by omega), vpi_zero]; exact le_top⟩
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    exact series_conv_mul (hf a (Finset.mem_insert_self a S))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma evalAtOne_prod {ι : Type*} (S : Finset ι) (f : ι → PowerSeries (KExt p k))
    (hf : ∀ i, ∀ B : ℤ, ∃ M : ℕ, ∀ n ≥ M, (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n (f i))) :
    evalAtOne (∏ i ∈ S, f i) (series_conv_prod S f (fun i _ => hf i)) =
      ∏ i ∈ S, evalAtOne (f i) (hf i) := by
  induction S using Finset.induction_on with
  | empty =>
    conv_rhs => rw [Finset.prod_empty]
    exact (evalAtOne_congr Finset.prod_empty _ _).trans evalAtOne_one
  | @insert a S ha ih =>
    conv_rhs => rw [Finset.prod_insert ha, ← ih]
    exact (evalAtOne_congr (Finset.prod_insert ha) _
      (series_conv_mul (hf a) (series_conv_prod S f (fun i _ => hf i)))).trans
      (evalAtOne_mul (hf a) (series_conv_prod S f (fun i _ => hf i))
        (series_conv_mul (hf a) (series_conv_prod S f (fun i _ => hf i))))

omit [PerfectRing k p] in
private lemma charP_add_pow (x y : k) : (x + y) ^ p = x ^ p + y ^ p := by
  have := map_add (frobenius k p) x y
  simpa [frobenius_def] using this

omit [PerfectRing k p] in
private lemma charP_add_pow_pow (j : ℕ) (x y : k) : (x + y) ^ (p ^ j) = x ^ (p ^ j) + y ^ (p ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, charP_add_pow]

omit [PerfectRing k p] in
private lemma charP_sum_pow {ι : Type*} (S : Finset ι) (f : ι → k) :
    (∑ i ∈ S, f i) ^ p = ∑ i ∈ S, (f i) ^ p := by
  have h := map_sum (frobenius k p) f S
  simp only [frobenius_def] at h
  exact h

/-- Frobenius trace `Tr(x) = ∑_{j < s} x^{p^j}` in `k`. -/
def trFrob (p s : ℕ) (x : k) : k :=
  ∑ j ∈ Finset.range s, x ^ (p ^ j)

omit [PerfectRing k p] in
lemma trFrob_add (s : ℕ) (x y : k) :
    trFrob p s (x + y) = trFrob p s x + trFrob p s y := by
  unfold trFrob
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact charP_add_pow_pow j x y

omit [PerfectRing k p] in
lemma trFrob_pow_p {s : ℕ} (_hs : 1 ≤ s) {x : k} (hx : x ^ (p ^ s) = x) :
    (trFrob p s x) ^ p = trFrob p s x := by
  unfold trFrob
  rw [charP_sum_pow]
  have hshift : ∑ j ∈ Finset.range s, (x ^ (p ^ j)) ^ p =
      ∑ j ∈ Finset.range s, x ^ (p ^ (j + 1)) := by
    apply Finset.sum_congr rfl; intro j _; rw [← pow_mul, pow_succ]
  rw [hshift]
  have h1 := Finset.sum_range_succ' (fun j => x ^ (p ^ j)) s
  have h2 := Finset.sum_range_succ (fun j => x ^ (p ^ j)) s
  rw [pow_zero, pow_one] at h1
  rw [hx] at h2
  linear_combination h2 - h1

omit [PerfectRing k p] in
lemma exists_nat_lt_p_of_pow_p_eq {y : k} (hy : y ^ p = y) :
    ∃ c : ℕ, c < p ∧ (c : k) = y := by
  let P : Polynomial k := Polynomial.X ^ p - Polynomial.X
  have hPne : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial k => f.coeff p) h0
    have hp2 : 2 ≤ p := hp.out.two_le
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_zero, ↓reduceIte, if_neg (by omega : 1 ≠ p), sub_zero] at hc
    exact one_ne_zero hc
  have hPdeg : P.natDegree ≤ p := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le p) ?_)
    exact Polynomial.natDegree_X_le.trans (by have := hp.out.two_le; omega)
  let S : Finset k := (Finset.range p).image (Nat.cast : ℕ → k)
  have hS_card : S.card = p := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    have hdiff : ∀ u v : ℕ, u < p → v < p → (u : k) = (v : k) → u ≤ v → u = v := by
      intro u v hu hv huv hle
      have h0 : ((v - u : ℕ) : k) = 0 := by rw [Nat.cast_sub hle, huv, sub_self]
      have hdvd : p ∣ v - u := (CharP.cast_eq_zero_iff k p (v - u)).mp h0
      have hlt : v - u < p := by omega
      have : v - u = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
    rcases le_total a b with h | h
    · exact hdiff a b ha' hb' hab h
    · exact (hdiff b a hb' ha' hab.symm h).symm
  have hS_sub : S ⊆ P.roots.toFinset := by
    intro z hz
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    clear hc hz
    induction c with
    | zero => simp [zero_pow hp.out.ne_zero]
    | succ c ih =>
      rw [Nat.cast_succ, charP_add_pow, ih, one_pow]
  have hroots_card : P.roots.toFinset.card ≤ p :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hPdeg)
  have hEq : S = P.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hS_sub (by omega)
  have hy_mem : y ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    simp [P, hy]
  rw [← hEq] at hy_mem
  obtain ⟨c, hc, hcy⟩ := Finset.mem_image.mp hy_mem
  exact ⟨c, Finset.mem_range.mp hc, hcy⟩

/-- The Dwork additive character `ψ_s(x) = ∏_{j < s} θ(teich(x)^{p^j})`. -/
def psi (p : ℕ) [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    (s : ℕ) (x : k) : KExt p k :=
  ∏ j ∈ Finset.range s,
    thetaEval (ofW (p := p) (k := k) (WittVector.teichmuller p x) ^ (p ^ j))
      (by
        rw [vpi_pow]
        have h0 := vpi_ofW_nonneg (p := p) (k := k) (WittVector.teichmuller p x)
        cases hv : vpi (ofW (p := p) (k := k) (WittVector.teichmuller p x)) with
        | top => cases (p ^ j) <;> simp
        | coe z =>
          rw [hv] at h0
          have hz : 0 ≤ z := WithTop.coe_le_coe.mp h0
          exact WithTop.coe_le_coe.mpr (by nlinarith))

/-- Dwork's character identity: for `x^{p^s} = x` and `(c : k) = trFrob p s x`,
`psi p s x = θ(1)^c`. -/
lemma psi_eq_pow_trace {s : ℕ} (_hs : 1 ≤ s) {x : k} (hx : x ^ (p ^ s) = x)
    {c : ℕ} (hc : (c : k) = trFrob p s x) :
    psi p s x = thetaEval (p := p) (k := k) 1 (by simp [vpi_one]) ^ c := by
  -- Lift x via Teichmuller to W
  let txW : WittVector p k := WittVector.teichmuller p x
  let tx : KExt p k := ofW (p := p) (k := k) txW
  have htxW_pow : txW ^ (p ^ s) = txW := by
    dsimp only [txW]
    rw [← map_pow, hx]
  have htx_pow : tx ^ (p ^ s) = tx := by
    dsimp only [tx]; rw [← map_pow, htxW_pow]
  -- Sum S_W = ∑_{j < s} txW^{p^j} has constantCoeff = trFrob p s x = (c : k)
  let SW : WittVector p k := ∑ j ∈ Finset.range s, txW ^ (p ^ j)
  have hSW_c0 : (SW - (c : WittVector p k)).coeff 0 = 0 := by
    change WittVector.constantCoeff (SW - (c : WittVector p k)) = 0
    rw [map_sub, map_natCast, map_sum]
    have hsum : ∑ j ∈ Finset.range s, WittVector.constantCoeff (txW ^ (p ^ j)) = trFrob p s x := by
      unfold trFrob
      apply Finset.sum_congr rfl
      intro j _
      rw [map_pow]
      change (txW.coeff 0) ^ (p ^ j) = x ^ (p ^ j)
      rw [WittVector.teichmuller_coeff_zero]
    rw [hsum, hc, sub_self]
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp
    ((WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mpr hSW_c0)
  have hSW_eq : SW = (c : WittVector p k) + (p : WittVector p k) * w := by
    linear_combination hw
  -- Cyclic shift: ∑_{j < s} (tx^{p^j})^p = ∑_{j < s} tx^{p^j}
  have hsum_tx : ∑ j ∈ Finset.range s, tx ^ (p ^ j) =
      (c : KExt p k) + (p : KExt p k) * ofW (p := p) (k := k) w := by
    have := congrArg (ofW (p := p) (k := k)) hSW_eq
    simpa [SW, tx] using this
  have hsum_tx_p : ∑ j ∈ Finset.range s, (tx ^ (p ^ j)) ^ p = ∑ j ∈ Finset.range s, tx ^ (p ^ j) := by
    have hshift : ∑ j ∈ Finset.range s, (tx ^ (p ^ j)) ^ p =
        ∑ j ∈ Finset.range s, tx ^ (p ^ (j + 1)) := by
      apply Finset.sum_congr rfl; intro j _; rw [← pow_mul, pow_succ]
    rw [hshift]
    have h1 := Finset.sum_range_succ' (fun j => tx ^ (p ^ j)) s
    have h2 := Finset.sum_range_succ (fun j => tx ^ (p ^ j)) s
    rw [pow_zero, pow_one] at h1
    rw [htx_pow] at h2
    linear_combination h2 - h1
  -- Power series identity: ∏_{j < s} θ(tx^{p^j} T) = θ(T)^c * exp(p π w T) * exp(-p π w T^p)
  let cExp : KExt p k := (p : KExt p k) * piEl (p := p) (k := k) * ofW (p := p) (k := k) w
  have hseries_eq :
      (∏ j ∈ Finset.range s, PowerSeries.rescale (tx ^ (p ^ j)) (thetaSeries p k)) =
      (thetaSeries p k) ^ c * (expMonomial cExp 1 * expMonomial (-cExp) p) := by
    have h1 : ∀ j : ℕ, PowerSeries.rescale (tx ^ (p ^ j)) (thetaSeries p k) =
        zetaSeries (fun m =>
          if m = 0 then (tx ^ (p ^ j)) * piEl (p := p) (k := k)
          else if m = p - 1 then (tx ^ (p ^ j)) ^ p * (-(p : KExt p k) * piEl (p := p) (k := k))
          else 0) := by
      intro j
      rw [thetaSeries, ← zetaSeries_rescale]
      congr 1; ext m
      split_ifs with hm0 hmp
      · subst hm0; simp
      · have : m + 1 = p := by have := hp.out.two_le; omega
        rw [this]
      · simp
    simp_rw [h1]
    rw [← zetaSeries_sum, thetaSeries, ← zetaSeries_nsmul c,
      ← zetaSeries_monomial cExp one_pos, ← zetaSeries_monomial (-cExp) hp.out.pos,
      ← zetaSeries_add, ← zetaSeries_add]
    congr 1; ext m
    have hp2 : 2 ≤ p := hp.out.two_le
    by_cases hm0 : m = 0
    · subst hm0
      simp only [↓reduceIte, zero_add, Nat.cast_one, one_mul,
        show (1 : ℕ) ≠ p by omega]
      rw [← Finset.sum_mul, hsum_tx]
      dsimp only [cExp]; ring
    · by_cases hmp : m = p - 1
      · rw [if_neg hm0, if_pos hmp, if_neg (by omega : m + 1 ≠ 1), if_pos (by omega : m + 1 = p)]
        have hsum_lhs : ∑ x ∈ Finset.range s,
            (if m = 0 then tx ^ p ^ x * piEl
             else if m = p - 1 then (tx ^ p ^ x) ^ p * (-(p : KExt p k) * piEl) else 0) =
            (∑ x ∈ Finset.range s, (tx ^ p ^ x) ^ p) * (-(p : KExt p k) * piEl) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro x _
          rw [if_neg hm0, if_pos hmp]
        rw [hsum_lhs, hsum_tx_p, hsum_tx]
        dsimp only [cExp]; ring
      · rw [if_neg hm0, if_neg hmp, if_neg (by omega : m + 1 ≠ 1), if_neg (by omega : m + 1 ≠ p)]
        simp [hm0, hmp]
  -- Evaluate both sides at T = 1!
  have hcExp_val : ((2 : ℤ) : WithTop ℤ) ≤ vpi cExp := by
    dsimp only [cExp]
    rw [vpi_mul, vpi_mul, vpi_p, vpi_piEl, ← WithTop.coe_one, ← WithTop.coe_add]
    have hw0 := vpi_ofW_nonneg (p := p) (k := k) w
    have hp2 : 2 ≤ p := hp.out.two_le
    have h2 : ((2 : ℤ) : WithTop ℤ) ≤ ((((p - 1 : ℕ) : ℤ) + 1 : ℤ) : WithTop ℤ) :=
      WithTop.coe_le_coe.mpr (by omega)
    have hadd := add_le_add h2 hw0
    simpa using hadd
  have htx_ge0 : ∀ j : ℕ, (0 : WithTop ℤ) ≤ vpi (tx ^ (p ^ j)) := by
    intro j
    rw [vpi_pow]
    have h0 := vpi_ofW_nonneg (p := p) (k := k) txW
    cases hv : vpi tx with
    | top => cases (p ^ j) <;> simp
    | coe z =>
      rw [hv] at h0
      exact WithTop.coe_le_coe.mpr (by have := WithTop.coe_le_coe.mp h0; nlinarith)
  have hconv_j : ∀ j : ℕ, ∀ B : ℤ, ∃ M : ℕ, ∀ n ≥ M,
      (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n (PowerSeries.rescale (tx ^ (p ^ j)) (thetaSeries p k))) :=
    fun j => thetaSeries_rescale_conv (htx_ge0 j)
  have hres1 : PowerSeries.rescale (1 : KExt p k) (thetaSeries p k) = thetaSeries p k := by
    ext n; simp
  have hconv_th : ∀ B : ℤ, ∃ M : ℕ, ∀ n ≥ M, (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n (thetaSeries p k)) := by
    simpa [hres1] using thetaSeries_rescale_conv (p := p) (k := k) (t := 1) (by simp [vpi_one])
  have hconv_pow : ∀ m : ℕ, ∀ B : ℤ, ∃ M : ℕ, ∀ n ≥ M,
      (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n ((thetaSeries p k) ^ m)) := by
    intro m
    induction m with
    | zero =>
      intro _; exact ⟨1, fun n hn => by rw [pow_zero, PowerSeries.coeff_one, if_neg (by omega), vpi_zero]; exact le_top⟩
    | succ m ih =>
      rw [pow_succ]; exact series_conv_mul ih hconv_th
  have heval_pow : ∀ m : ℕ,
      evalAtOne ((thetaSeries p k) ^ m) (hconv_pow m) =
        thetaEval (p := p) (k := k) 1 (by simp [vpi_one]) ^ m := by
    intro m
    induction m with
    | zero =>
      conv_rhs => rw [pow_zero]
      exact (evalAtOne_congr (pow_zero (thetaSeries p k)) (hconv_pow 0) _).trans evalAtOne_one
    | succ m ih =>
      conv_rhs => rw [pow_succ, ← ih]
      have hth1 : thetaEval (p := p) (k := k) 1 (by simp [vpi_one]) = evalAtOne (thetaSeries p k) hconv_th :=
        evalAtOne_congr hres1 _ hconv_th
      rw [hth1]
      exact (evalAtOne_congr (pow_succ (thetaSeries p k) m) (hconv_pow (m + 1))
        (series_conv_mul (hconv_pow m) hconv_th)).trans
        (evalAtOne_mul (hconv_pow m) hconv_th (series_conv_mul (hconv_pow m) hconv_th))
  have hconv_exp1 := expMonomial_conv hcExp_val one_pos
  have hcExp_neg : ((2 : ℤ) : WithTop ℤ) ≤ vpi (-cExp) := by rwa [vpi_neg]
  have hconv_expp := expMonomial_conv hcExp_neg hp.out.pos
  have hconv_rhs := series_conv_mul (hconv_pow c) (series_conv_mul hconv_exp1 hconv_expp)
  have hprod_eval := evalAtOne_prod (Finset.range s)
    (fun j => PowerSeries.rescale (tx ^ (p ^ j)) (thetaSeries p k)) hconv_j
  have hpsi_eq : psi p s x =
      evalAtOne (∏ j ∈ Finset.range s, PowerSeries.rescale (tx ^ (p ^ j)) (thetaSeries p k))
        (series_conv_prod _ _ (fun j _ => hconv_j j)) := by
    rw [hprod_eval]
    unfold psi thetaEval
    rfl
  rw [hpsi_eq, evalAtOne_congr hseries_eq _ hconv_rhs,
    evalAtOne_mul (hconv_pow c) (series_conv_mul hconv_exp1 hconv_expp) hconv_rhs,
    evalAtOne_mul hconv_exp1 hconv_expp, heval_pow c,
    evalAtOne_expMonomial_mul_neg hcExp_val hp.out.pos, mul_one]

lemma psi_zero (s : ℕ) : psi (p := p) (k := k) s 0 = 1 := by
  unfold psi
  apply Finset.prod_eq_one
  intro j _
  have h0 : ofW (p := p) (k := k) (WittVector.teichmuller p (0 : k)) ^ (p ^ j) = 0 := by
    rw [WittVector.teichmuller_zero, map_zero, zero_pow (pow_ne_zero j hp.out.ne_zero)]
  unfold thetaEval evalAtOne
  rw [ksum_of_fin_supp (N := 1)]
  · simp [PowerSeries.coeff_rescale, thetaSeries_coeff_zero]
  · intro n hn
    rw [PowerSeries.coeff_rescale, h0, zero_pow (by omega), zero_mul]

lemma psi_add {s : ℕ} (hs : 1 ≤ s) {x y : k} (hx : x ^ (p ^ s) = x) (hy : y ^ (p ^ s) = y) :
    psi p s (x + y) = psi p s x * psi p s y := by
  have hxy : (x + y) ^ (p ^ s) = x + y := by
    rw [charP_add_pow_pow s, hx, hy]
  obtain ⟨cx, _, hcx⟩ := exists_nat_lt_p_of_pow_p_eq (trFrob_pow_p hs hx)
  obtain ⟨cy, _, hcy⟩ := exists_nat_lt_p_of_pow_p_eq (trFrob_pow_p hs hy)
  have hcxy : ((cx + cy : ℕ) : k) = trFrob p s (x + y) := by
    rw [trFrob_add, Nat.cast_add, hcx, hcy]
  rw [psi_eq_pow_trace hs hxy hcxy, psi_eq_pow_trace hs hx hcx,
    psi_eq_pow_trace hs hy hcy, pow_add]

lemma thetaEval_one_pow_ne_one {c : ℕ} (hc0 : 0 < c) (hcp : c < p) :
    thetaEval (p := p) (k := k) 1 (by simp [vpi_one]) ^ c ≠ 1 := by
  intro hpow
  let ζ := thetaEval (p := p) (k := k) 1 (by simp [vpi_one])
  have hcop : Nat.Coprime c p := (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hc0 hcp)).symm
  have hbez : (c : ℤ) * Nat.gcdA c p + (p : ℤ) * Nat.gcdB c p = 1 := by
    have := Nat.gcd_eq_gcd_ab c p
    rw [hcop.gcd_eq_one] at this
    push_cast at this; linarith
  have hζne : ζ ≠ 0 := fun h0 => by
    have h1 := thetaEval_one_pow_p (p := p) (k := k)
    change ζ ^ p = 1 at h1
    rw [h0, zero_pow hp.out.ne_zero] at h1
    exact zero_ne_one h1
  have hζ1 : ζ = 1 := by
    have h1 : ζ ^ ((1 : ℤ)) = ζ ^ ((c : ℤ) * Nat.gcdA c p + (p : ℤ) * Nat.gcdB c p) := by
      rw [hbez]
    rw [zpow_one, zpow_add₀ hζne, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast,
      hpow, thetaEval_one_pow_p, one_zpow, one_zpow, mul_one] at h1
    exact h1
  exact thetaEval_one_ne_one hζ1

/-- Additive character orthogonality over `E_s = {x ∈ k | x^{p^s} = x}` when `k` is algebraically closed. -/
lemma sum_psi_eq [IsAlgClosed k] {s : ℕ} (hs : 1 ≤ s)
    (E : Finset k) (hE : ∀ x : k, x ∈ E ↔ x ^ (p ^ s) = x) (a : k) (ha : a ∈ E) :
    (∑ x ∈ E, psi p s (a * x)) = if a = 0 then (E.card : KExt p k) else 0 := by
  have hE_card : E.card = p ^ s := by
    let P : Polynomial k := Polynomial.X ^ (p ^ s) - Polynomial.X
    have hPne : P ≠ 0 := by
      intro h0
      have hps : 2 ≤ p ^ s := calc 2 ≤ p := hp.out.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ s := Nat.pow_le_pow_right hp.out.pos hs
      have hc := congrArg (fun f : Polynomial k => f.coeff (p ^ s)) h0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_zero, ↓reduceIte, if_neg (by omega : 1 ≠ p ^ s), sub_zero] at hc
      exact one_ne_zero hc
    have hPdeg : P.natDegree = p ^ s := by
      have hps : 2 ≤ p ^ s := calc 2 ≤ p := hp.out.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ s := Nat.pow_le_pow_right hp.out.pos hs
      dsimp only [P]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow (p ^ s)
      · rw [Polynomial.natDegree_X_pow]; exact Polynomial.natDegree_X_le.trans_lt (by omega)
    have hPsep : P.Separable := by
      rw [Polynomial.separable_def]
      refine ⟨0, -1, ?_⟩
      have hder : Polynomial.derivative P = -1 := by
        dsimp only [P]
        rw [map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
        have hcast : Polynomial.C ((p ^ s : ℕ) : k) = 0 := by
          rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow (by omega), map_zero]
        rw [hcast, zero_mul, zero_sub]
      rw [hder]; ring
    have hnodup : P.roots.Nodup := Polynomial.nodup_roots hPsep
    have hroots_card : P.roots.card = p ^ s := by
      rw [← hPdeg]; exact (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
    have hE_eq : E = P.roots.toFinset := by
      ext x
      rw [hE, Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
      simp [P, sub_eq_zero]
    rw [hE_eq, Multiset.toFinset_card_of_nodup hnodup, hroots_card]
  by_cases ha0 : a = 0
  · subst ha0
    rw [if_pos rfl]
    simp [psi_zero]
  · rw [if_neg ha0]
    -- Find x0 ∈ E with trFrob p s x0 ≠ 0 (since deg(∑ X^{p^j}) = p^{s-1} < p^s = E.card)
    let T : Polynomial k := ∑ j ∈ Finset.range s, Polynomial.X ^ (p ^ j)
    have hTne : T ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : Polynomial k => f.coeff 1) h0
      simp only [T, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single 0] at hc
      · simp at hc
      · intro j _ hj0
        have hgt : 1 < p ^ j := Nat.one_lt_pow hj0 hp.out.one_lt
        rw [if_neg (by omega)]
      · intro hnot; exact (hnot (Finset.mem_range.mpr hs)).elim
    have hTdeg : T.natDegree ≤ p ^ (s - 1) := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun j hj => ?_⟩
      have hj' := Finset.mem_range.mp hj
      exact (Polynomial.natDegree_X_pow_le _).trans (Nat.pow_le_pow_right hp.out.pos (by omega))
    have hTroots : T.roots.toFinset.card < E.card := by
      calc T.roots.toFinset.card
          ≤ T.roots.card := Multiset.toFinset_card_le _
        _ ≤ T.natDegree := Polynomial.card_roots' T
        _ ≤ p ^ (s - 1) := hTdeg
        _ < p ^ s := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
        _ = E.card := hE_card.symm
    obtain ⟨x0, hx0E, hx0not⟩ : ∃ x0 ∈ E, x0 ∉ T.roots.toFinset :=
      Finset.exists_mem_notMem_of_card_lt_card hTroots
    have hx0_tr : trFrob p s x0 ≠ 0 := by
      intro htr0
      apply hx0not
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hTne, Polynomial.IsRoot.def]
      simpa [T, trFrob, Polynomial.eval_finsetSum] using htr0
    -- Take y = a⁻¹ * x0 ∈ E so a * y = x0 and psi p s (a * y) ≠ 1
    let y : k := a⁻¹ * x0
    have hyE : y ∈ E := by
      rw [hE]
      have ha' := (hE a).mp ha
      have hx0' := (hE x0).mp hx0E
      dsimp only [y]
      rw [mul_pow, inv_pow, ha', hx0']
    have hay : a * y = x0 := by dsimp only [y]; field_simp
    have hpsi_ne1 : psi p s (a * y) ≠ 1 := by
      rw [hay]
      obtain ⟨c, hcp, hceq⟩ := exists_nat_lt_p_of_pow_p_eq (trFrob_pow_p hs ((hE x0).mp hx0E))
      have hc0 : 0 < c := by
        by_contra h0
        have : c = 0 := by omega
        rw [this, Nat.cast_zero] at hceq
        exact hx0_tr hceq.symm
      rw [psi_eq_pow_trace hs ((hE x0).mp hx0E) hceq]
      exact thetaEval_one_pow_ne_one hc0 hcp
    -- Translation invariance of sum over E
    have htrans : psi p s (a * y) * (∑ x ∈ E, psi p s (a * x)) = ∑ x ∈ E, psi p s (a * x) := by
      rw [Finset.mul_sum]
      have hterm : ∀ x ∈ E, psi p s (a * y) * psi p s (a * x) = psi p s (a * (y + x)) := by
        intro x hx
        have hay' : (a * y) ^ (p ^ s) = a * y := by
          rw [mul_pow, (hE a).mp ha, (hE y).mp hyE]
        have hax' : (a * x) ^ (p ^ s) = a * x := by
          rw [mul_pow, (hE a).mp ha, (hE x).mp hx]
        rw [mul_add, psi_add hs hay' hax']
      rw [Finset.sum_congr rfl hterm]
      refine Finset.sum_bij (fun x _ => y + x) ?_ ?_ ?_ ?_
      · intro x hx
        rw [hE, charP_add_pow_pow s, (hE y).mp hyE, (hE x).mp hx]
      · intro x1 _ x2 _ h; exact add_left_cancel h
      · intro z hz
        refine ⟨z - y, ?_, by ring⟩
        rw [hE, sub_eq_add_neg, charP_add_pow_pow s, (hE z).mp hz]
        have hneg : (-y) ^ (p ^ s) = -y := by
          rcases hp.out.eq_two_or_odd with hp2 | hodd
          · have h2 : (2 : k) = 0 := by
              have h := CharP.cast_eq_zero k p
              rw [hp2] at h
              simpa using h
            have hny : -y = y := by
              have : y + y = 0 := by
                calc y + y = (2 : k) * y := by ring
                  _ = 0 := by rw [h2, zero_mul]
              exact eq_neg_of_add_eq_zero_left this |>.symm
            rw [hny, (hE y).mp hyE]
          · have hodd_pow : Odd (p ^ s) := Odd.pow (Nat.odd_iff.mpr hodd)
            rw [Odd.neg_pow hodd_pow, (hE y).mp hyE]
        rw [hneg]
      · intro _ _; rfl
    have hmul0 : (psi p s (a * y) - 1) * (∑ x ∈ E, psi p s (a * x)) = 0 := by
      linear_combination htrans
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hpsi_ne1)

/-- Dwork's `θ_a(T) = ∏_{j < a} θ(T^{p^j})` for `q = p^a`. -/
def thetaA (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p] (a : ℕ) :
    PowerSeries (KExt p k) :=
  ∏ j ∈ Finset.range a,
    PowerSeries.mk (fun n => if p ^ j ∣ n then PowerSeries.coeff (n / p ^ j) (thetaSeries p k) else 0)

lemma thetaA_coeff_zero (a : ℕ) : PowerSeries.coeff 0 (thetaA p k a) = 1 := by
  unfold thetaA
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.prod_range_succ, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ih, one_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    simp [thetaSeries_coeff_zero]

/-- Valuation lower bound on coefficients of `θ_a(T)`: `(p * p^a) * vπ(coeff n θ_a) ≥ n` for `a ≥ 1`. -/
lemma thetaA_coeff_val_ge {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    ((n : ℤ) : WithTop ℤ) ≤
      (match vpi (PowerSeries.coeff n (thetaA p k a)) with
       | ⊤ => ⊤
       | (z : ℤ) => ((((p * p ^ a : ℕ) : ℤ) * z : ℤ) : WithTop ℤ)) := by
  let D : ℕ := p * p ^ a
  have hDpos : 0 < D := by have := hp.out.pos; positivity
  let LinGood (f : PowerSeries (KExt p k)) : Prop :=
    ∀ m : ℕ, ((m : ℤ) : WithTop ℤ) ≤
      match vpi (PowerSeries.coeff m f) with
      | ⊤ => ⊤
      | (z : ℤ) => (((D : ℤ) * z : ℤ) : WithTop ℤ)
  have hLG_one : LinGood 1 := by
    intro m; rw [PowerSeries.coeff_one]; split_ifs with hm
    · subst hm; simp [vpi_one]
    · simp [vpi_zero]
  have hLG_mul : ∀ {f g : PowerSeries (KExt p k)}, LinGood f → LinGood g → LinGood (f * g) := by
    intro f g hf hg m
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun u v =>
        PowerSeries.coeff u f * PowerSeries.coeff v g)]
    have hDZpos : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hDpos
    let zmin : ℤ := ((m : ℤ) + (D : ℤ) - 1) / (D : ℤ)
    have hzmin_ge : (m : ℤ) ≤ (D : ℤ) * zmin := by
      have hdiv := Int.mul_ediv_add_emod ((m : ℤ) + (D : ℤ) - 1) (D : ℤ)
      have hrem : ((m : ℤ) + (D : ℤ) - 1) % (D : ℤ) < (D : ℤ) := Int.emod_lt_of_pos _ hDZpos
      dsimp only [zmin]; linarith
    have hzmin_le : ∀ z : ℤ, (m : ℤ) ≤ (D : ℤ) * z → zmin ≤ z := by
      intro z hz
      dsimp only [zmin]
      have := Int.ediv_lt_of_lt_mul hDZpos (by linarith : (m : ℤ) + (D : ℤ) - 1 < (z + 1) * (D : ℤ))
      omega
    have hsum_z : (zmin : WithTop ℤ) ≤
        vpi (∑ i ∈ Finset.range (m + 1), PowerSeries.coeff i f * PowerSeries.coeff (m - i) g) := by
      apply vpi_finset_sum_ge
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have h1 := hf i
      have h2 := hg (m - i)
      rw [vpi_mul]
      cases hv1 : vpi (PowerSeries.coeff i f) with
      | top => simp
      | coe z1 =>
      cases hv2 : vpi (PowerSeries.coeff (m - i) g) with
      | top => simp
      | coe z2 =>
        rw [hv1] at h1; rw [hv2] at h2
        rw [← WithTop.coe_add]
        have hz1 := WithTop.coe_le_coe.mp h1
        have hz2 := WithTop.coe_le_coe.mp h2
        apply WithTop.coe_le_coe.mpr
        apply hzmin_le
        have hmZ : (m : ℤ) = (i : ℤ) + ((m - i : ℕ) : ℤ) := by exact_mod_cast (by omega : m = i + (m - i))
        linarith
    cases hvs : vpi (∑ i ∈ Finset.range (m + 1), PowerSeries.coeff i f * PowerSeries.coeff (m - i) g) with
    | top => exact le_top
    | coe z =>
      rw [hvs] at hsum_z
      have hz := WithTop.coe_le_coe.mp hsum_z
      exact WithTop.coe_le_coe.mpr (by nlinarith)
  have hLG_fac : ∀ j ∈ Finset.range a,
      LinGood (PowerSeries.mk (fun m =>
        if p ^ j ∣ m then PowerSeries.coeff (m / p ^ j) (thetaSeries p k) else 0)) := by
    intro j hj m
    have hjlt : j < a := Finset.mem_range.mp hj
    rw [PowerSeries.coeff_mk]
    split_ifs with hdiv
    · have hth := thetaSeries_coeff_val_ge (p := p) (k := k) (m / p ^ j)
      have hnn := (thetaSeries_coeff_bounds (p := p) (k := k) (m / p ^ j)).2.1
      cases hv : vpi (PowerSeries.coeff (m / p ^ j) (thetaSeries p k)) with
      | top => exact le_top
      | coe z =>
        rw [hv] at hth hnn
        have hz1 := WithTop.coe_le_coe.mp hth
        have hz0 : 0 ≤ z := WithTop.coe_le_coe.mp hnn
        apply WithTop.coe_le_coe.mpr
        have hpow_le : p ^ j ≤ p ^ (a - 1) := Nat.pow_le_pow_right hp.out.pos (by omega)
        have hD_eq : D = (p * p) * p ^ (a - 1) := by
          dsimp only [D]
          have : p ^ a = p * p ^ (a - 1) := by
            conv_lhs => rw [show a = (a - 1) + 1 by omega]
            rw [pow_succ']
          rw [this]; ring
        have hm_eq : (m : ℤ) = ((p ^ j : ℕ) : ℤ) * ((m / p ^ j : ℕ) : ℤ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdiv).symm
        have hpowZ : ((p ^ j : ℕ) : ℤ) ≤ ((p ^ (a - 1) : ℕ) : ℤ) := by exact_mod_cast hpow_le
        have hDZ : (D : ℤ) = ((p * p : ℕ) : ℤ) * ((p ^ (a - 1) : ℕ) : ℤ) := by exact_mod_cast hD_eq
        have hpj0 : (0 : ℤ) ≤ ((p ^ j : ℕ) : ℤ) := by positivity
        have hp2z : (0 : ℤ) ≤ ((p * p : ℕ) : ℤ) * z := by positivity
        nlinarith
    · simp [vpi_zero]
  have hLG_prod : ∀ S : Finset ℕ, S ⊆ Finset.range a →
      LinGood (∏ j ∈ S, PowerSeries.mk (fun m =>
        if p ^ j ∣ m then PowerSeries.coeff (m / p ^ j) (thetaSeries p k) else 0)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simpa using hLG_one
    | @insert j S hj ih =>
      intro hsub
      rw [Finset.prod_insert hj]
      exact hLG_mul (hLG_fac j (hsub (Finset.mem_insert_self j S)))
        (ih ((Finset.subset_insert j S).trans hsub))
  exact hLG_prod (Finset.range a) (Finset.Subset.refl _) n

/-- Evaluation of `θ_a(t)` equals `∏_{j < a} θ(t^{p^j})` for `vπ(t) ≥ 0`. -/
lemma evalAtOne_thetaA_rescale {a : ℕ} (_ha : 1 ≤ a) {t : KExt p k} (ht : (0 : WithTop ℤ) ≤ vpi t)
    (hconv : ∀ B : ℤ, ∃ M : ℕ, ∀ n ≥ M,
      (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n (PowerSeries.rescale t (thetaA p k a)))) :
    evalAtOne (PowerSeries.rescale t (thetaA p k a)) hconv =
      ∏ j ∈ Finset.range a,
        thetaEval (t ^ (p ^ j)) (by
          rw [vpi_pow]
          cases hv : vpi t with
          | top => cases (p ^ j) <;> simp
          | coe z =>
            rw [hv] at ht
            exact WithTop.coe_le_coe.mpr (by have := WithTop.coe_le_coe.mp ht; nlinarith)) := by
  have hres_prod : PowerSeries.rescale t (thetaA p k a) =
      ∏ j ∈ Finset.range a,
        PowerSeries.mk (fun n =>
          if p ^ j ∣ n then t ^ n * PowerSeries.coeff (n / p ^ j) (thetaSeries p k) else 0) := by
    unfold thetaA
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro j _
    ext n
    simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
    split_ifs <;> ring
  have hconv_fac : ∀ j : ℕ, ∀ B : ℤ, ∃ M : ℕ, ∀ n ≥ M,
      (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n (PowerSeries.mk (fun n =>
        if p ^ j ∣ n then t ^ n * PowerSeries.coeff (n / p ^ j) (thetaSeries p k) else 0))) := by
    intro j B
    apply conv_of_linear_val (D := p * p * p ^ j) (by have := hp.out.pos; positivity)
    intro n
    rw [PowerSeries.coeff_mk]
    split_ifs with hdiv
    · rw [vpi_mul]
      have htn : (0 : WithTop ℤ) ≤ vpi (t ^ n) := by
        rw [vpi_pow]; cases hv : vpi t with
        | top => cases n <;> simp
        | coe z => rw [hv] at ht; exact WithTop.coe_le_coe.mpr (by have := WithTop.coe_le_coe.mp ht; nlinarith)
      have hth := thetaSeries_coeff_val_ge (p := p) (k := k) (n / p ^ j)
      have hnn := (thetaSeries_coeff_bounds (p := p) (k := k) (n / p ^ j)).2.1
      cases hv1 : vpi (t ^ n) with
      | top => simp
      | coe z1 =>
      cases hv2 : vpi (PowerSeries.coeff (n / p ^ j) (thetaSeries p k)) with
      | top => simp
      | coe z2 =>
        rw [hv1] at htn; rw [hv2] at hth hnn
        rw [← WithTop.coe_add]
        have hz1 : 0 ≤ z1 := WithTop.coe_le_coe.mp htn
        have hz2 : 0 ≤ z2 := WithTop.coe_le_coe.mp hnn
        have hz2' := WithTop.coe_le_coe.mp hth
        apply WithTop.coe_le_coe.mpr
        have hn_eq : (n : ℤ) = ((p ^ j : ℕ) : ℤ) * ((n / p ^ j : ℕ) : ℤ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdiv).symm
        have hpj0 : (0 : ℤ) ≤ ((p ^ j : ℕ) : ℤ) := by positivity
        have hp2j : ((p * p * p ^ j : ℕ) : ℤ) = ((p * p : ℕ) : ℤ) * ((p ^ j : ℕ) : ℤ) := by
          push_cast; ring
        rw [hp2j]
        nlinarith
    · simp [vpi_zero]
  rw [evalAtOne_congr hres_prod hconv (series_conv_prod _ _ (fun j _ => hconv_fac j)),
    evalAtOne_prod (Finset.range a) _ hconv_fac]
  apply Finset.prod_congr rfl
  intro j _
  -- Show evalAtOne (mk (if p^j ∣ n then t^n * λ_{n/p^j} else 0)) = thetaEval (t^{p^j})
  unfold evalAtOne thetaEval
  apply ksum_unique
  intro C
  have htj : (0 : WithTop ℤ) ≤ vpi (t ^ (p ^ j)) := by
    rw [vpi_pow]; cases hv : vpi t with
    | top => cases (p ^ j) <;> simp
    | coe z => rw [hv] at ht; exact WithTop.coe_le_coe.mpr (by have := WithTop.coe_le_coe.mp ht; nlinarith)
  obtain ⟨N, hN⟩ := ksum_spec (fun m => PowerSeries.coeff m (PowerSeries.rescale (t ^ (p ^ j)) (thetaSeries p k)))
    (thetaSeries_rescale_conv htj) C
  let d := p ^ j
  have hd : 0 < d := pow_pos hp.out.pos j
  refine ⟨d * N, fun M hM => ?_⟩
  have hpart : ∑ n ∈ Finset.range M,
      PowerSeries.coeff n (PowerSeries.mk (fun n =>
        if d ∣ n then t ^ n * PowerSeries.coeff (n / d) (thetaSeries p k) else 0)) =
      ∑ m ∈ Finset.range ((M + d - 1) / d),
        PowerSeries.coeff m (PowerSeries.rescale (t ^ d) (thetaSeries p k)) := by
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_rescale]
    rw [← Finset.sum_filter]
    have hbij : (Finset.range M).filter (fun n => d ∣ n) =
        (Finset.range ((M + d - 1) / d)).image (fun m => d * m) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hnM, ⟨m, rfl⟩⟩
        refine ⟨m, ?_, rfl⟩
        have hdiv_lt : (m + 1) * d ≤ M + d - 1 := by
          have h1 : d * m = m * d := mul_comm d m
          zify [show 1 ≤ M + d by omega]; nlinarith
        have hle_div : m + 1 ≤ (M + d - 1) / d := (Nat.le_div_iff_mul_le hd).mpr hdiv_lt
        omega
      · rintro ⟨m, hm, rfl⟩
        refine ⟨?_, ⟨m, rfl⟩⟩
        have h1 : (m + 1) * d ≤ ((M + d - 1) / d) * d := Nat.mul_le_mul_right d hm
        have h2 : ((M + d - 1) / d) * d ≤ M + d - 1 := Nat.div_mul_le_self _ _
        have h3 : d * m = m * d := mul_comm d m
        zify [show 1 ≤ M + d by omega] at h1 h2 ⊢; nlinarith
    rw [hbij, Finset.sum_image (fun u _ v _ huv => Nat.eq_of_mul_eq_mul_left hd huv)]
    apply Finset.sum_congr rfl
    intro m _
    rw [Nat.mul_div_cancel_left m hd, pow_mul]
  rw [hpart]
  apply hN ((M + d - 1) / d)
  show N ≤ (M + d - 1) / d
  rw [Nat.le_div_iff_mul_le hd]
  have : d * N = N * d := mul_comm d N
  omega

/-- Product of `θ_a(t^{q^r})` for `r < m + 1` equals `ψ_{a*(m+1)}(x)`! -/
lemma prod_thetaA_eq_psi {a : ℕ} (ha : 1 ≤ a) (m : ℕ) (x : k) :
    let q := p ^ a
    let tx := ofW (p := p) (k := k) (WittVector.teichmuller p x)
    (∏ r ∈ Finset.range (m + 1),
      evalAtOne (PowerSeries.rescale (tx ^ (q ^ r)) (thetaA p k a))
        (conv_of_linear_val (D := p * p ^ a) (by have := hp.out.pos; positivity) (fun n => by
          rw [PowerSeries.coeff_rescale, vpi_mul]
          have htx0 : (0 : WithTop ℤ) ≤ vpi ((tx ^ (q ^ r)) ^ n) := by
            rw [vpi_pow, vpi_pow]
            have h0 := vpi_ofW_nonneg (p := p) (k := k) (WittVector.teichmuller p x)
            cases hv : vpi tx with
            | top => cases (q ^ r) <;> cases n <;> simp
            | coe z =>
              rw [hv] at h0
              have hz : 0 ≤ z := WithTop.coe_le_coe.mp h0
              have h1 : (0 : ℤ) ≤ ((q ^ r : ℕ) : ℤ) * z := mul_nonneg (Nat.cast_nonneg _) hz
              exact WithTop.coe_le_coe.mpr (mul_nonneg (Nat.cast_nonneg n) h1)
          have hth := thetaA_coeff_val_ge (p := p) (k := k) ha n
          cases hv1 : vpi ((tx ^ (q ^ r)) ^ n) with
          | top => simp
          | coe z1 =>
          cases hv2 : vpi (PowerSeries.coeff n (thetaA p k a)) with
          | top => simp
          | coe z2 =>
            rw [hv1] at htx0; rw [hv2] at hth
            rw [← WithTop.coe_add]
            have hz1 : 0 ≤ z1 := WithTop.coe_le_coe.mp htx0
            have hz2 := WithTop.coe_le_coe.mp hth
            exact WithTop.coe_le_coe.mpr (by nlinarith)))) =
    psi p (a * (m + 1)) x := by
  intro q tx
  have htx0 : ∀ r : ℕ, (0 : WithTop ℤ) ≤ vpi (tx ^ (q ^ r)) := fun r => by
    rw [vpi_pow]
    have h0 := vpi_ofW_nonneg (p := p) (k := k) (WittVector.teichmuller p x)
    cases hv : vpi tx with
    | top => cases (q ^ r) <;> simp
    | coe z => rw [hv] at h0; exact WithTop.coe_le_coe.mpr (by have := WithTop.coe_le_coe.mp h0; nlinarith)
  have hprod_eq :
      (∏ r ∈ Finset.range (m + 1),
        evalAtOne (PowerSeries.rescale (tx ^ (q ^ r)) (thetaA p k a))
          (conv_of_linear_val (D := p * p ^ a) (by have := hp.out.pos; positivity) (fun n => by
            rw [PowerSeries.coeff_rescale, vpi_mul]
            have htx0' : (0 : WithTop ℤ) ≤ vpi ((tx ^ (q ^ r)) ^ n) := by
              rw [vpi_pow, vpi_pow]
              have h0 := vpi_ofW_nonneg (p := p) (k := k) (WittVector.teichmuller p x)
              cases hv : vpi tx with
              | top => cases (q ^ r) <;> cases n <;> simp
              | coe z =>
                rw [hv] at h0
                have hz : 0 ≤ z := WithTop.coe_le_coe.mp h0
                have h1 : (0 : ℤ) ≤ ((q ^ r : ℕ) : ℤ) * z := mul_nonneg (Nat.cast_nonneg _) hz
                exact WithTop.coe_le_coe.mpr (mul_nonneg (Nat.cast_nonneg n) h1)
            have hth := thetaA_coeff_val_ge (p := p) (k := k) ha n
            cases hv1 : vpi ((tx ^ (q ^ r)) ^ n) with
            | top => simp
            | coe z1 =>
            cases hv2 : vpi (PowerSeries.coeff n (thetaA p k a)) with
            | top => simp
            | coe z2 =>
              rw [hv1] at htx0'; rw [hv2] at hth
              rw [← WithTop.coe_add]
              have hz1 : 0 ≤ z1 := WithTop.coe_le_coe.mp htx0'
              have hz2 := WithTop.coe_le_coe.mp hth
              exact WithTop.coe_le_coe.mpr (by nlinarith)))) =
      ∏ r ∈ Finset.range (m + 1), ∏ j ∈ Finset.range a,
        thetaEval (tx ^ (p ^ (a * r + j))) (by
          rw [vpi_pow]
          have h0 := vpi_ofW_nonneg (p := p) (k := k) (WittVector.teichmuller p x)
          cases hv : vpi tx with
          | top => cases (p ^ (a * r + j)) <;> simp
          | coe z => rw [hv] at h0; exact WithTop.coe_le_coe.mpr (by have := WithTop.coe_le_coe.mp h0; nlinarith)) := by
    apply Finset.prod_congr rfl
    intro r _
    rw [evalAtOne_thetaA_rescale ha (htx0 r)]
    apply Finset.prod_congr rfl
    intro j _
    congr 1
    dsimp only [q]
    rw [← pow_mul, ← pow_mul, ← pow_add]
  rw [hprod_eq]
  unfold psi
  rw [← Finset.prod_product']
  refine Finset.prod_bij (fun rj _ => a * rj.1 + rj.2) ?_ ?_ ?_ ?_
  · intro rj hrj
    simp only [Finset.mem_product, Finset.mem_range] at hrj
    exact Finset.mem_range.mpr (by nlinarith)
  · intro rj1 hrj1 rj2 hrj2 heq
    simp only [Finset.mem_product, Finset.mem_range] at hrj1 hrj2
    have hdiv1 : (a * rj1.1 + rj1.2) / a = rj1.1 := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrj1.2, add_zero]
    have hdiv2 : (a * rj2.1 + rj2.2) / a = rj2.1 := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrj2.2, add_zero]
    have h1 : rj1.1 = rj2.1 := by rw [← hdiv1, ← hdiv2, heq]
    have h2 : rj1.2 = rj2.2 := by nlinarith
    exact Prod.ext h1 h2
  · intro l hl
    have hl' := Finset.mem_range.mp hl
    refine ⟨(l / a, l % a), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨Nat.div_lt_of_lt_mul (by linarith), Nat.mod_lt l (by omega)⟩
    · exact Nat.div_add_mod l a
  · intro _ _; rfl

end DworkTheta

end
end DworkSplitting


namespace DworkFredholm

open scoped Classical BigOperators DworkPadic
open DworkProof DworkPadic

noncomputable section

/-! ### Section 7: Finite matrix reversed characteristic polynomial and Fredholm determinant -/

section FiniteMatrixIdentity

/-- Reversed characteristic polynomial `det(I - X * A)` as a formal power series. -/
def revCharpoly {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) : PowerSeries R :=
  (Matrix.of fun i j =>
    (if i = j then (1 : PowerSeries R) else 0) - PowerSeries.C (A i j) * PowerSeries.X).det

lemma revCharpoly_map {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι]
    (φ : R →+* S) (A : Matrix ι ι R) :
    PowerSeries.map φ (revCharpoly A) = revCharpoly (φ.mapMatrix A) := by
  unfold revCharpoly
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sub, map_mul,
    PowerSeries.map_C, PowerSeries.map_X]
  split_ifs <;> simp

lemma revCharpoly_conj {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (P Q A : Matrix ι ι R) (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    revCharpoly (P * A * Q) = revCharpoly A := by
  let ιC : R →+* PowerSeries R := PowerSeries.C
  let P' := ιC.mapMatrix P
  let Q' := ιC.mapMatrix Q
  let A' := ιC.mapMatrix A
  have hPQ' : P' * Q' = 1 := by
    dsimp only [P', Q']; rw [← map_mul, hPQ, map_one]
  have hQP' : Q' * P' = 1 := by
    dsimp only [P', Q']; rw [← map_mul, hQP, map_one]
  have hmat : (Matrix.of fun i j =>
      (if i = j then (1 : PowerSeries R) else 0) - PowerSeries.C ((P * A * Q) i j) * PowerSeries.X) =
      P' * (Matrix.of fun i j =>
        (if i = j then (1 : PowerSeries R) else 0) - PowerSeries.C (A i j) * PowerSeries.X) * Q' := by
    have h1 : (Matrix.of fun i j =>
        (if i = j then (1 : PowerSeries R) else 0) - PowerSeries.C (A i j) * PowerSeries.X) =
        (1 : Matrix ι ι (PowerSeries R)) - (PowerSeries.X : PowerSeries R) • A' := by
      ext i j; simp [A', ιC, Matrix.one_apply, smul_eq_mul, mul_comm]
    have h2 : (Matrix.of fun i j =>
        (if i = j then (1 : PowerSeries R) else 0) - PowerSeries.C ((P * A * Q) i j) * PowerSeries.X) =
        (1 : Matrix ι ι (PowerSeries R)) - (PowerSeries.X : PowerSeries R) • (P' * A' * Q') := by
      have hPAQ : ιC.mapMatrix (P * A * Q) = P' * A' * Q' := by
        dsimp only [P', Q', A']; rw [map_mul, map_mul]
      ext i j
      have hij := congrArg (fun M : Matrix ι ι (PowerSeries R) => M i j) hPAQ
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ιC] at hij
      simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul, ← hij, mul_comm PowerSeries.X]
    have h3 : P' * ((1 : Matrix ι ι (PowerSeries R)) - (PowerSeries.X : PowerSeries R) • A') * Q' =
        (1 : Matrix ι ι (PowerSeries R)) - (PowerSeries.X : PowerSeries R) • (P' * A' * Q') := by
      have hsmul : P' * ((PowerSeries.X : PowerSeries R) • A') * Q' =
          (PowerSeries.X : PowerSeries R) • (P' * A' * Q') := by
        apply Matrix.ext; intro i j
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro r _
        apply Finset.sum_congr rfl; intro s _
        ring
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hPQ', hsmul]
    rw [h1, h2, h3]
  unfold revCharpoly
  rw [hmat, Matrix.det_mul, Matrix.det_mul, mul_comm (P'.det * _), ← mul_assoc,
    ← Matrix.det_mul, hQP', Matrix.det_one, one_mul]

lemma revCharpoly_reindex {R ι κ : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (A : Matrix ι ι R) :
    revCharpoly (Matrix.reindex e e A) = revCharpoly A := by
  unfold revCharpoly
  rw [← Matrix.det_reindex_self e]
  congr 1
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

lemma trace_pow_conj {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (P Q A : Matrix ι ι R) (hQP : Q * P = 1) (m : ℕ) :
    ((P * A * Q) ^ (m + 1)).trace = (A ^ (m + 1)).trace := by
  have hpow : ∀ n : ℕ, (P * A * Q) ^ (n + 1) = P * A ^ (n + 1) * Q := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih]
      calc P * A ^ (n + 1) * Q * (P * A * Q)
          = P * A ^ (n + 1) * (Q * P) * A * Q := by simp only [Matrix.mul_assoc]
        _ = P * A ^ (n + 1) * 1 * A * Q := by rw [hQP]
        _ = P * (A ^ (n + 1) * A) * Q := by simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = P * A ^ (n + 2) * Q := by rw [← pow_succ]
  rw [hpow m, Matrix.trace_mul_cycle, hQP, Matrix.one_mul]

/-- Every matrix over an algebraically closed field is similar to an upper-triangular matrix. -/
lemma exists_upperTriangular_similar {L : Type*} [Field L] [IsAlgClosed L] :
    ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) L),
      ∃ (P Q T : Matrix (Fin n) (Fin n) L),
        P * Q = 1 ∧ Q * P = 1 ∧ T = P * B * Q ∧ T.BlockTriangular id := by
  intro n
  induction n with
  | zero =>
    intro B
    exact ⟨1, 1, B, by simp, by simp, by simp, fun i => i.elim0⟩
  | succ n ih =>
    intro B
    -- Find an eigenvalue λ of B via IsAlgClosed.exists_root on B.charpoly
    have hdeg : B.charpoly.degree ≠ 0 := by
      rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root B.charpoly hdeg
    -- det (λ I - B) = 0, so ∃ v ≠ 0 with B *ᵥ v = λ • v
    have hdet0 : (lam • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) L) - B).det = 0 := by
      have h1 : Polynomial.eval lam B.charpoly =
          (lam • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) L) - B).det := by
        rw [Matrix.charpoly]
        change Polynomial.evalRingHom lam B.charmatrix.det = _
        rw [RingHom.map_det]
        congr 1; ext i j
        simp only [Matrix.charmatrix, RingHom.mapMatrix_apply, Matrix.map_apply,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.scalar_apply,
          Matrix.diagonal_apply, Polynomial.coe_evalRingHom, smul_eq_mul, map_sub]
        split_ifs <;> simp
      rw [← h1]
      exact hlam
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hv_eig : B.mulVec v = lam • v := by
      have hsub : (lam • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) L)).mulVec v - B.mulVec v = 0 := by
        rw [← Matrix.sub_mulVec]; exact hv_ker
      rw [Matrix.smul_mulVec, Matrix.one_mulVec] at hsub
      exact (sub_eq_zero.mp hsub).symm
    -- Pick i0 with v i0 ≠ 0, swap 0 and i0 via σ
    have hex_i0 : ∃ i0 : Fin (n + 1), v i0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv_ne (funext h)
    obtain ⟨i0, hi0⟩ := hex_i0
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i0
    let w : Fin (n + 1) → L := fun i => v (σ i)
    have hw0 : w 0 ≠ 0 := by simp [w, σ, hi0]
    let S : Matrix (Fin (n + 1)) (Fin (n + 1)) L := Matrix.of fun i j =>
      if σ j = i then 1 else 0
    let Sinv : Matrix (Fin (n + 1)) (Fin (n + 1)) L := Matrix.of fun i j =>
      if σ i = j then 1 else 0
    have hSSinv : S * Sinv = 1 := by
      ext i j
      simp only [S, Sinv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ⁻¹ i)]
      · simp
      · intro r _ hr
        rw [if_neg (fun h => hr (by rw [← h]; exact (Equiv.symm_apply_apply σ r).symm)), zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hSinvS : Sinv * S = 1 := by
      ext i j
      simp only [S, Sinv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ i)]
      · simp [Equiv.injective σ |>.eq_iff, eq_comm]
      · intro r _ hr; rw [if_neg (Ne.symm hr), zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    let B1 : Matrix (Fin (n + 1)) (Fin (n + 1)) L := Sinv * B * S
    have hw_eig : B1.mulVec w = lam • w := by
      have hSw : S.mulVec w = v := by
        ext i
        simp only [S, Matrix.mulVec, dotProduct, Matrix.of_apply, w]
        rw [Finset.sum_eq_single (σ⁻¹ i)]
        · simp
        · intro j _ hj
          rw [if_neg (fun h => hj (by rw [← h]; exact (Equiv.symm_apply_apply σ j).symm)), zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hSinv_v : Sinv.mulVec v = w := by
        have := congrArg (Sinv.mulVec) hSw
        rw [Matrix.mulVec_mulVec, hSinvS, Matrix.one_mulVec] at this
        exact this.symm
      dsimp only [B1]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hSw, hv_eig, Matrix.mulVec_smul, hSinv_v]
    -- Lower-triangular matrix U with column 0 equal to w and columns j > 0 equal to e_j
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) L := Matrix.of fun i j =>
      if j = 0 then w i else if i = j then 1 else 0
    have hU_det : U.det ≠ 0 := by
      have htri : U.transpose.BlockTriangular id := by
        intro i j hij
        have hlt : j.val < i.val := hij
        have hi0 : i ≠ 0 := fun h => by subst h; simp at hlt
        have hij' : j ≠ i := fun h => by subst h; omega
        simp [U, hi0, hij']
      rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular htri]
      rw [Fin.prod_univ_succ]
      have hrest : ∏ i : Fin n, U.transpose i.succ i.succ = 1 := by
        apply Finset.prod_eq_one; intro i _; simp [U]
      rw [hrest, mul_one]
      simpa [U] using hw0
    have : Invertible U.det := invertibleOfNonzero hU_det
    let Uinv := U⁻¹
    have hUUinv : U * Uinv = 1 := Matrix.mul_nonsing_inv U (isUnit_iff_ne_zero.mpr hU_det)
    have hUinvU : Uinv * U = 1 := Matrix.nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hU_det)
    let B2 : Matrix (Fin (n + 1)) (Fin (n + 1)) L := Uinv * B1 * U
    -- First column of B2 is (lam, 0, ..., 0)!
    have hB2_col0 : ∀ i : Fin (n + 1), B2 i 0 = if i = 0 then lam else 0 := by
      let e0 : Fin (n + 1) → L := fun i => if i = 0 then 1 else 0
      have hUe0 : U.mulVec e0 = w := by
        ext i; simp only [Matrix.mulVec, dotProduct, e0, U, Matrix.of_apply]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact (h (Finset.mem_univ 0)).elim
      have hB2e0 : B2.mulVec e0 = lam • e0 := by
        dsimp only [B2]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUe0, hw_eig,
          Matrix.mulVec_smul, ← hUe0, Matrix.mulVec_mulVec, hUinvU, Matrix.one_mulVec]
      intro i
      have hi := congrFun hB2e0 i
      simp only [Matrix.mulVec, dotProduct, e0, Pi.smul_apply, smul_eq_mul] at hi
      rw [Finset.sum_eq_single 0] at hi
      · simpa using hi
      · intro j _ hj; simp [hj]
      · intro h; exact (h (Finset.mem_univ 0)).elim
    -- Apply IH to bottom-right n × n block of B2
    let B' : Matrix (Fin n) (Fin n) L := Matrix.of fun i j => B2 i.succ j.succ
    obtain ⟨P', Q', T', hPQ', hQP', hT'eq, hT'tri⟩ := ih B'
    -- Lift P', Q' to block-diagonal (n+1) × (n+1) matrices
    let blk (A : Matrix (Fin n) (Fin n) L) : Matrix (Fin (n + 1)) (Fin (n + 1)) L :=
      Matrix.of fun i j =>
        Fin.cons (α := fun _ => L)
          (Fin.cons (α := fun _ => L) (1 : L) (fun _ => 0) j)
          (fun i' => Fin.cons (α := fun _ => L) 0 (fun j' => A i' j') j) i
    let Pblk : Matrix (Fin (n + 1)) (Fin (n + 1)) L := blk P'
    let Qblk : Matrix (Fin (n + 1)) (Fin (n + 1)) L := blk Q'
    have hblk_mul : ∀ (A1 A2 : Matrix (Fin n) (Fin n) L), blk A1 * blk A2 = blk (A1 * A2) := by
      intro A1 A2
      ext i j
      simp only [blk, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_succ]
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp
    have hblk_one : blk (1 : Matrix (Fin n) (Fin n) L) = 1 := by
      ext i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [blk, Matrix.one_apply, eq_comm]
    have hPQblk : Pblk * Qblk = 1 := by dsimp only [Pblk, Qblk]; rw [hblk_mul, hPQ', hblk_one]
    have hQPblk : Qblk * Pblk = 1 := by dsimp only [Pblk, Qblk]; rw [hblk_mul, hQP', hblk_one]
    let P := Pblk * Uinv * Sinv
    let Q := S * U * Qblk
    have hPQ : P * Q = 1 := by
      dsimp only [P, Q]
      calc Pblk * Uinv * Sinv * (S * U * Qblk)
          = Pblk * Uinv * (Sinv * S) * U * Qblk := by simp only [Matrix.mul_assoc]
        _ = Pblk * (Uinv * U) * Qblk := by rw [hSinvS, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Pblk * Qblk := by rw [hUinvU, Matrix.mul_one]
        _ = 1 := hPQblk
    have hQP : Q * P = 1 := by
      dsimp only [P, Q]
      calc S * U * Qblk * (Pblk * Uinv * Sinv)
          = S * U * (Qblk * Pblk) * Uinv * Sinv := by simp only [Matrix.mul_assoc]
        _ = S * (U * Uinv) * Sinv := by rw [hQPblk, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = S * Sinv := by rw [hUUinv, Matrix.mul_one]
        _ = 1 := hSSinv
    let T := P * B * Q
    have hT_eq : T = Pblk * B2 * Qblk := by
      dsimp only [T, P, Q, B2, B1]; simp only [Matrix.mul_assoc]
    have hT_tri : T.BlockTriangular id := by
      intro i j hij
      have hlt : j.val < i.val := hij
      rw [hT_eq]
      cases i using Fin.cases with
      | zero => simp at hlt
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          simp only [Matrix.mul_apply, Fin.sum_univ_succ, Pblk, Qblk, blk, Matrix.of_apply,
            Fin.cons_zero, Fin.cons_succ, mul_zero, zero_mul, add_zero, zero_add,
            Finset.sum_const_zero, mul_one]
          apply Finset.sum_eq_zero; intro r _
          rw [hB2_col0 r.succ, if_neg (Fin.succ_ne_zero r), mul_zero]
        | succ j' =>
          have hij' : j'.val < i'.val := by simp at hlt; omega
          have hbot : (Pblk * B2 * Qblk) i'.succ j'.succ = T' i' j' := by
            rw [hT'eq]
            simp only [Matrix.mul_apply, Fin.sum_univ_succ, Pblk, Qblk, blk, Matrix.of_apply,
              Fin.cons_zero, Fin.cons_succ, zero_mul, mul_zero, zero_add]
            rfl
          rw [hbot]
          exact hT'tri hij'
    exact ⟨P, Q, T, hPQ, hQP, rfl, hT_tri⟩

/-- Fundamental identity: `det(I - X * A) = exp(-∑_{m ≥ 0} Tr(A^{m+1}) X^{m+1} / (m+1))`. -/
lemma revCharpoly_eq_zetaSeries_neg_trace {K ι : Type*} [Field K] [CharZero K]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K) :
    revCharpoly A = zetaSeries (fun m => -((A ^ (m + 1)).trace)) := by
  -- Reindex ι to Fin n
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let A0 : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) K := Matrix.reindex e e A
  have hrev : revCharpoly A = revCharpoly A0 := (revCharpoly_reindex e A).symm
  have htr : ∀ m : ℕ, (A ^ (m + 1)).trace = (A0 ^ (m + 1)).trace := by
    intro m
    have hreindex_mul : ∀ X Y : Matrix ι ι K,
        Matrix.reindex e e X * Matrix.reindex e e Y = Matrix.reindex e e (X * Y) := by
      intro X Y; ext i j
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp e.symm (fun r => X (e.symm i) r * Y r (e.symm j))
    have hpow : A0 ^ (m + 1) = Matrix.reindex e e (A ^ (m + 1)) := by
      dsimp only [A0]
      induction (m + 1) with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, ih, hreindex_mul]
    rw [hpow]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (Equiv.sum_comp e.symm (fun r => (A ^ (m + 1)) r r)).symm
  rw [hrev]
  have hfun : (fun m => -((A ^ (m + 1)).trace)) = (fun m => -((A0 ^ (m + 1)).trace)) := by
    ext m; rw [htr m]
  rw [hfun]
  -- Embed into AlgebraicClosure K
  let L := AlgebraicClosure K
  let φ : K →+* L := algebraMap K L
  have hφ_inj : Function.Injective φ := φ.injective
  suffices hL : PowerSeries.map φ (revCharpoly A0) =
      PowerSeries.map φ (zetaSeries (fun m => -((A0 ^ (m + 1)).trace))) by
    ext n
    apply hφ_inj
    have hn := congrArg (PowerSeries.coeff n) hL
    simpa [PowerSeries.coeff_map] using hn
  rw [revCharpoly_map, zetaSeries_map]
  let B : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) L := φ.mapMatrix A0
  have htr_map : (fun m => φ (-((A0 ^ (m + 1)).trace))) = (fun m => -((B ^ (m + 1)).trace)) := by
    ext m
    rw [map_neg]
    congr 1
    have hpow : φ.mapMatrix (A0 ^ (m + 1)) = B ^ (m + 1) := by
      dsimp only [B]; exact map_pow φ.mapMatrix A0 (m + 1)
    rw [← hpow]
    simp only [Matrix.trace, Matrix.diag_apply, RingHom.mapMatrix_apply, Matrix.map_apply, map_sum]
  rw [htr_map]
  -- Upper-triangularize B over L
  obtain ⟨P, Q, T, hPQ, hQP, hTeq, hTtri⟩ := exists_upperTriangular_similar (Fintype.card ι) B
  rw [← revCharpoly_conj P Q B hPQ hQP, ← hTeq]
  have htr_T : (fun m => -((B ^ (m + 1)).trace)) = (fun m => -((T ^ (m + 1)).trace)) := by
    ext m; rw [hTeq, trace_pow_conj P Q B hQP m]
  rw [htr_T]
  -- For upper-triangular T: revCharpoly T = ∏ i, (1 - C (T i i) * X)
  have hrev_T : revCharpoly T = ∏ i : Fin (Fintype.card ι), (1 - PowerSeries.C (T i i) * PowerSeries.X) := by
    unfold revCharpoly
    have htri' : (Matrix.of fun i j : Fin (Fintype.card ι) =>
        (if i = j then (1 : PowerSeries L) else 0) - PowerSeries.C (T i j) * PowerSeries.X).BlockTriangular id := by
      intro i j hij
      have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
      simp only [Matrix.of_apply, if_neg hne, hTtri hij, map_zero, zero_mul, sub_zero]
    rw [Matrix.det_of_isUpperTriangular htri']
    apply Finset.prod_congr rfl; intro i _; simp
  -- And (T ^ (m + 1)).trace = ∑ i, (T i i) ^ (m + 1)
  have hT_pow_diag : ∀ k : ℕ, (T ^ k).BlockTriangular id ∧ ∀ i, (T ^ k) i i = (T i i) ^ k := by
    intro k
    induction k with
    | zero =>
      refine ⟨Matrix.blockTriangular_one, fun i => by simp⟩
    | succ k ih =>
      obtain ⟨htri_k, hdiag_k⟩ := ih
      refine ⟨?_, ?_⟩
      · rw [pow_succ]; exact htri_k.mul hTtri
      · intro i
        rw [pow_succ, pow_succ, Matrix.mul_apply, ← hdiag_k i]
        rw [Finset.sum_eq_single i]
        · intro r _ hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [htri_k hlt, zero_mul]
          · rw [hTtri hgt, mul_zero]
        · intro h; exact (h (Finset.mem_univ i)).elim
  have htr_diag : (fun m => -((T ^ (m + 1)).trace)) =
      (fun m => ∑ i : Fin (Fintype.card ι), -((T i i) ^ (m + 1))) := by
    ext m
    rw [Matrix.trace, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg Neg.neg ((hT_pow_diag (m + 1)).2 i)
  rw [hrev_T, htr_diag, zetaSeries_sum]
  apply Finset.prod_congr rfl
  intro i _
  exact (zetaSeries_neg_geom (T i i)).symm

/-- Principal minor expansion of `revCharpoly A`:
`coeff r (revCharpoly A) = (-1)^r * ∑_{S ⊆ univ, |S| = r} det (A|_{S × S})`. -/
lemma coeff_revCharpoly {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (r : ℕ) :
    PowerSeries.coeff r (revCharpoly A) =
      (-1 : R) ^ r *
        ∑ S ∈ (Finset.univ : Finset ι).powersetCard r,
          (A.submatrix (Subtype.val : ↥S → ι) Subtype.val).det := by
  unfold revCharpoly
  rw [Matrix.det_apply]
  simp only [Matrix.of_apply]
  -- Expand ∏ i, ((if σ i = i then 1 else 0) + (- C (A (σ i) i) * X)) over subsets S ⊆ univ
  have hexpand : ∀ σ : Equiv.Perm ι,
      (∏ i : ι, ((if σ i = i then (1 : PowerSeries R) else 0) -
        PowerSeries.C (A (σ i) i) * PowerSeries.X)) =
      ∑ S ∈ (Finset.univ : Finset ι).powerset,
        (∏ i ∈ S, (-PowerSeries.C (A (σ i) i) * PowerSeries.X)) *
        (∏ i ∈ Finset.univ \ S, if σ i = i then (1 : PowerSeries R) else 0) := by
    intro σ
    have hsub : ∀ i : ι,
        ((if σ i = i then (1 : PowerSeries R) else 0) - PowerSeries.C (A (σ i) i) * PowerSeries.X) =
        (-PowerSeries.C (A (σ i) i) * PowerSeries.X) +
        (if σ i = i then (1 : PowerSeries R) else 0) := fun i => by ring
    simp_rw [hsub]
    rw [Finset.prod_add]
  simp_rw [hexpand, Finset.smul_sum]
  rw [Finset.sum_comm, map_sum]
  -- Each S with |S| ≠ r contributes 0 to coeff r
  have hterm_S : ∀ S ∈ (Finset.univ : Finset ι).powerset,
      PowerSeries.coeff r (∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ •
        ((∏ i ∈ S, (-PowerSeries.C (A (σ i) i) * PowerSeries.X)) *
         (∏ i ∈ Finset.univ \ S, if σ i = i then (1 : PowerSeries R) else 0))) =
      if S.card = r then
        (-1 : R) ^ r * (A.submatrix (Subtype.val : ↥S → ι) Subtype.val).det
      else 0 := by
    intro S _
    -- Rewrite the product over S as (-1)^|S| * C (∏ i ∈ S, A (σ i) i) * X^|S|
    have hprod_S : ∀ σ : Equiv.Perm ι,
        (∏ i ∈ S, (-PowerSeries.C (A (σ i) i) * PowerSeries.X)) =
        PowerSeries.C ((-1 : R) ^ S.card * ∏ i ∈ S, A (σ i) i) * PowerSeries.X ^ S.card := by
      intro σ
      have h1 : ∀ i ∈ S, (-PowerSeries.C (A (σ i) i) * PowerSeries.X) =
          PowerSeries.C ((-1 : R) * A (σ i) i) * PowerSeries.X := by
        intro i _; rw [map_mul, map_neg, map_one]; ring
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, ← map_prod, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_const]
    -- Product over univ \ S is 1 iff ∀ i ∉ S, σ i = i
    have hprod_compl : ∀ σ : Equiv.Perm ι,
        (∏ i ∈ Finset.univ \ S, if σ i = i then (1 : PowerSeries R) else 0) =
        if ∀ i ∉ S, σ i = i then 1 else 0 := by
      intro σ
      by_cases hfix : ∀ i ∉ S, σ i = i
      · rw [if_pos hfix]
        apply Finset.prod_eq_one; intro i hi
        rw [if_pos (hfix i (Finset.mem_sdiff.mp hi).2)]
      · rw [if_neg hfix]
        push Not at hfix
        obtain ⟨i, hiS, hne⟩ := hfix
        exact Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩) (if_neg hne)
    simp_rw [hprod_S, hprod_compl]
    rw [map_sum]
    by_cases hcard : S.card = r
    · rw [if_pos hcard, hcard]
      -- Each σ contributes: if ∀ i ∉ S, σ i = i then σ.sign • ((-1)^r * ∏ i ∈ S, A (σ i) i) else 0
      have hcoeff_σ : ∀ σ : Equiv.Perm ι,
          PowerSeries.coeff r (Equiv.Perm.sign σ •
            (PowerSeries.C ((-1 : R) ^ r * ∏ i ∈ S, A (σ i) i) * PowerSeries.X ^ r *
              if ∀ i ∉ S, σ i = i then (1 : PowerSeries R) else 0)) =
          if ∀ i ∉ S, σ i = i then
            (-1 : R) ^ r * (Equiv.Perm.sign σ • ∏ i ∈ S, A (σ i) i)
          else 0 := by
        intro σ
        split_ifs with hfix
        · rw [mul_one, Units.smul_def, zsmul_eq_mul, ← mul_assoc, PowerSeries.coeff_mul_X_pow',
            if_pos le_rfl]
          simp only [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
            map_intCast, PowerSeries.constantCoeff_C]
          rw [Units.smul_def, zsmul_eq_mul]; ring
        · rw [mul_zero, smul_zero, map_zero]
      simp_rw [hcoeff_σ]
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      congr 1
      -- Bijection between {σ : Perm ι | ∀ i ∉ S, σ i = i} and Perm ↥S preserving sign!
      rw [Matrix.det_apply]
      have hmem_iff : ∀ (σ : Equiv.Perm ι), (∀ x ∉ S, σ x = x) → ∀ x, σ x ∈ S ↔ x ∈ S := by
        intro σ hfix x
        constructor
        · intro hσx; by_contra hx; rw [hfix x hx] at hσx; exact hx hσx
        · intro hx; by_contra hσx
          have h1 : σ x = x := σ.injective (hfix (σ x) hσx)
          rw [h1] at hσx; exact hσx hx
      refine Finset.sum_bij (fun σ hσ => Equiv.Perm.subtypePerm σ
          (hmem_iff σ (Finset.mem_filter.mp hσ).2)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro σ1 hσ1 σ2 hσ2 heq
        have h1 : ∀ x ∉ S, σ1 x = x := (Finset.mem_filter.mp hσ1).2
        have h2 : ∀ x ∉ S, σ2 x = x := (Finset.mem_filter.mp hσ2).2
        ext x
        by_cases hx : x ∈ S
        · have := congrArg (fun τ : Equiv.Perm ↥S => (τ ⟨x, hx⟩).val) heq
          simpa using this
        · rw [h1 x hx, h2 x hx]
      · intro τ _
        let σ : Equiv.Perm ι := Equiv.Perm.ofSubtype τ
        have hfix : ∀ x ∉ S, σ x = x := fun x hx => Equiv.Perm.ofSubtype_apply_of_not_mem τ hx
        refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩, ?_⟩
        ext ⟨x, hx⟩
        simp [σ]
      · intro σ hσ
        have hfix : ∀ x ∉ S, σ x = x := (Finset.mem_filter.mp hσ).2
        have hsign : Equiv.Perm.sign (Equiv.Perm.subtypePerm σ (hmem_iff σ hfix)) =
            Equiv.Perm.sign σ := by
          have heq_of : Equiv.Perm.ofSubtype (Equiv.Perm.subtypePerm σ (hmem_iff σ hfix)) = σ := by
            ext x
            by_cases hx : x ∈ S
            · simp [Equiv.Perm.ofSubtype_apply_of_mem _ hx]
            · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx, hfix x hx]
          rw [← Equiv.Perm.sign_ofSubtype, heq_of]
        rw [hsign]
        congr 1
        rw [← Finset.prod_coe_sort S]
        rfl
    · rw [if_neg hcard]
      apply Finset.sum_eq_zero
      intro σ _
      split_ifs with hfix
      · rw [mul_one, Units.smul_def, zsmul_eq_mul, ← mul_assoc]
        have h1 : ((Equiv.Perm.sign σ : ℤ) : PowerSeries R) *
            PowerSeries.C ((-1 : R) ^ S.card * ∏ i ∈ S, A (σ i) i) =
            PowerSeries.C ((Equiv.Perm.sign σ : R) * ((-1 : R) ^ S.card * ∏ i ∈ S, A (σ i) i)) := by
          simp [map_mul, map_intCast]
        rw [h1]
        by_cases hle : S.card ≤ r
        · rw [PowerSeries.coeff_mul_X_pow', if_pos hle, PowerSeries.coeff_C, if_neg (by omega)]
        · rw [PowerSeries.coeff_mul_X_pow', if_neg hle]
      · rw [mul_zero, smul_zero, map_zero]
  rw [Finset.sum_congr rfl hterm_S, ← Finset.sum_filter, Finset.mul_sum]
  have hfilter : (Finset.univ : Finset ι).powerset.filter (fun S => S.card = r) =
      (Finset.univ : Finset ι).powersetCard r := by
    ext S; simp [Finset.mem_powersetCard]
  rw [hfilter]

end FiniteMatrixIdentity

/-! ### Section 7.2: Infinite nuclear operator `M`, Fredholm determinant `Δ(T)`, and `Δ = zetaSeries (-TrM)` -/

section FredholmOperator

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]

/-- Weight `|w| = ∑ i, w i` of a multi-index `w : Fin d → ℕ`. -/
def wgt {d : ℕ} (w : Fin d → ℕ) : ℕ := ∑ i : Fin d, w i

/-- Finite ball `{w : Fin d → ℕ | wgt w ≤ N}`. -/
def weightBall (d N : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.range (N + 1))).filter (fun w => wgt w ≤ N)

lemma mem_weightBall {d N : ℕ} {w : Fin d → ℕ} :
    w ∈ weightBall d N ↔ wgt w ≤ N := by
  unfold weightBall
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  intro h i
  have hi : w i ≤ wgt w := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Finite sphere `{w : Fin d → ℕ | wgt w = N}`. -/
def weightSphere (d N : ℕ) : Finset (Fin d → ℕ) :=
  (weightBall d N).filter (fun w => wgt w = N)

lemma mem_weightSphere {d N : ℕ} {w : Fin d → ℕ} :
    w ∈ weightSphere d N ↔ wgt w = N := by
  unfold weightSphere
  simp only [Finset.mem_filter, mem_weightBall, and_iff_right_iff_imp]
  intro h; omega

/-- Dwork operator matrix entry `M_{u, v} = c_{q u - v}` (for `v ≤ q u`, else `0`). -/
def dworkMat {d : ℕ} (q : ℕ) (c : (Fin d → ℕ) → KExt p k) (u v : Fin d → ℕ) : KExt p k :=
  if ∀ i, v i ≤ q * u i then c (fun i => q * u i - v i) else 0

/-- Finite truncation `M_N` of `dworkMat q c` to `weightBall d N`. -/
def dworkMatTrunc {d : ℕ} (q : ℕ) (c : (Fin d → ℕ) → KExt p k) (N : ℕ) :
    Matrix ↥(weightBall d N) ↥(weightBall d N) (KExt p k) :=
  Matrix.of fun u v => dworkMat q c u.val v.val

/-- Cyclic weight identity for any permutation on a finite set `S` of multi-indices:
`D * vpi (det (M|_{S × S})) ≥ (q - 1) * ∑_{u ∈ S} wgt u`. -/
lemma vpi_det_dworkMat_ge {d q D : ℕ} (hq : 2 ≤ q) (hD : 0 < D)
    {c : (Fin d → ℕ) → KExt p k}
    (hc : ∀ w : Fin d → ℕ, ((wgt w : ℤ) : WithTop ℤ) ≤
      match vpi (c w) with
      | ⊤ => ⊤
      | (z : ℤ) => (((D : ℤ) * z : ℤ) : WithTop ℤ))
    (S : Finset (Fin d → ℕ)) :
    ((((q - 1) * ∑ u ∈ S, wgt u : ℕ) : ℤ) : WithTop ℤ) ≤
      match vpi ((Matrix.of fun u v : ↥S => dworkMat q c u.val v.val).det) with
      | ⊤ => ⊤
      | (z : ℤ) => (((D : ℤ) * z : ℤ) : WithTop ℤ) := by
  have hDZpos : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
  let W : ℕ := (q - 1) * ∑ u ∈ S, wgt u
  let zmin : ℤ := ((W : ℤ) + (D : ℤ) - 1) / (D : ℤ)
  have hzmin_ge : (W : ℤ) ≤ (D : ℤ) * zmin := by
    have hdiv := Int.mul_ediv_add_emod ((W : ℤ) + (D : ℤ) - 1) (D : ℤ)
    have hrem : ((W : ℤ) + (D : ℤ) - 1) % (D : ℤ) < (D : ℤ) := Int.emod_lt_of_pos _ hDZpos
    dsimp only [zmin]; linarith
  have hzmin_le : ∀ z : ℤ, (W : ℤ) ≤ (D : ℤ) * z → zmin ≤ z := by
    intro z hz
    dsimp only [zmin]
    have := Int.ediv_lt_of_lt_mul hDZpos (by linarith : (W : ℤ) + (D : ℤ) - 1 < (z + 1) * (D : ℤ))
    omega
  have hdet_zmin : (zmin : WithTop ℤ) ≤
      vpi ((Matrix.of fun u v : ↥S => dworkMat q c u.val v.val).det) := by
    rw [Matrix.det_apply]
    apply vpi_finset_sum_ge
    intro σ _
    simp only [Matrix.of_apply]
    have hsign : vpi (Equiv.Perm.sign σ • ∏ u : ↥S, dworkMat q c (σ u).val u.val) =
        vpi (∏ u : ↥S, dworkMat q c (σ u).val u.val) := by
      rw [Units.smul_def, zsmul_eq_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, vpi_neg]
    rw [hsign]
    by_cases hle : ∀ (u : ↥S) (i : Fin d), u.val i ≤ q * (σ u).val i
    · -- Every factor is c (q * σ(u) - u)
      have hprod_eq : ∏ u : ↥S, dworkMat q c (σ u).val u.val =
          ∏ u : ↥S, c (fun i => q * (σ u).val i - u.val i) := by
        apply Finset.prod_congr rfl; intro u _; simp [dworkMat, hle u]
      rw [hprod_eq]
      -- Compute D * vpi (∏ c(...)) ≥ ∑ wgt(q*σ(u) - u) = W
      have hprod_bound : ∀ (T : Finset ↥S),
          ((∑ u ∈ T, wgt (fun i => q * (σ u).val i - u.val i) : ℕ) : WithTop ℤ) ≤
            match vpi (∏ u ∈ T, c (fun i => q * (σ u).val i - u.val i)) with
            | ⊤ => ⊤
            | (z : ℤ) => (((D : ℤ) * z : ℤ) : WithTop ℤ) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp [vpi_one]
        | @insert a T ha ih =>
          rw [Finset.sum_insert ha, Finset.prod_insert ha, vpi_mul]
          have ha_b := hc (fun i => q * (σ a).val i - a.val i)
          cases hv1 : vpi (c (fun i => q * (σ a).val i - a.val i)) with
          | top => simp
          | coe z1 =>
          cases hv2 : vpi (∏ u ∈ T, c (fun i => q * (σ u).val i - u.val i)) with
          | top => simp
          | coe z2 =>
            rw [hv1] at ha_b; rw [hv2] at ih
            rw [← WithTop.coe_add]
            have h1 := WithTop.coe_le_coe.mp ha_b
            have h2 := WithTop.coe_le_coe.mp ih
            apply WithTop.coe_le_coe.mpr
            rw [Nat.cast_add]; linarith
      have htot := hprod_bound Finset.univ
      -- Prove ∑_{u : S} wgt(q * σ(u) - u) = W = (q - 1) * ∑_{u ∈ S} wgt u
      have hsum_W : ∑ u : ↥S, wgt (fun i => q * (σ u).val i - u.val i) = W := by
        have hstep : ∀ u : ↥S,
            wgt (fun i => q * (σ u).val i - u.val i) + wgt u.val = q * wgt (σ u).val := by
          intro u
          unfold wgt
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; exact Nat.sub_add_cancel (hle u i)
        have hadd : (∑ u : ↥S, wgt (fun i => q * (σ u).val i - u.val i)) + ∑ u : ↥S, wgt u.val =
            q * ∑ u : ↥S, wgt (σ u).val := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun u _ => hstep u)
        have hperm : ∑ u : ↥S, wgt (σ u).val = ∑ u : ↥S, wgt u.val :=
          Equiv.sum_comp σ (fun u : ↥S => wgt u.val)
        have hcoe : ∑ u : ↥S, wgt u.val = ∑ u ∈ S, wgt u := Finset.sum_coe_sort S wgt
        rw [hperm, hcoe] at hadd
        have hsub : (q - 1) * ∑ u ∈ S, wgt u + ∑ u ∈ S, wgt u = q * ∑ u ∈ S, wgt u := by
          have : q = (q - 1) + 1 := by omega
          conv_rhs => rw [this]; rw [add_mul, one_mul]
        dsimp only [W]
        omega
      rw [hsum_W] at htot
      cases hv : vpi (∏ u : ↥S, c (fun i => q * (σ u).val i - u.val i)) with
      | top => exact le_top
      | coe z =>
        rw [hv] at htot
        exact WithTop.coe_le_coe.mpr (hzmin_le z (WithTop.coe_le_coe.mp htot))
    · push Not at hle
      obtain ⟨u, i, hgt⟩ := hle
      have h0 : dworkMat q c (σ u).val u.val = 0 := by
        unfold dworkMat; rw [if_neg]; push Not; exact ⟨i, hgt⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ u) h0, vpi_zero]
      exact le_top
  cases hv : vpi ((Matrix.of fun u v : ↥S => dworkMat q c u.val v.val).det) with
  | top => exact le_top
  | coe z =>
    rw [hv] at hdet_zmin
    have hz := WithTop.coe_le_coe.mp hdet_zmin
    exact WithTop.coe_le_coe.mpr (by nlinarith)

/-- Degree-`r`, weight-`W` contribution to the Fredholm determinant `Δ(T)`. -/
def deltaTerm {d : ℕ} (q : ℕ) (c : (Fin d → ℕ) → KExt p k) (r W : ℕ) : KExt p k :=
  (-1 : KExt p k) ^ r *
    ∑ S ∈ ((weightBall d W).powersetCard r).filter (fun S => (∑ u ∈ S, wgt u) = W),
      (Matrix.of fun u v : ↥S => dworkMat q c u.val v.val).det

lemma deltaTerm_val_ge {d q D : ℕ} (hq : 2 ≤ q) (hD : 0 < D)
    {c : (Fin d → ℕ) → KExt p k}
    (hc : ∀ w : Fin d → ℕ, ((wgt w : ℤ) : WithTop ℤ) ≤
      match vpi (c w) with
      | ⊤ => ⊤
      | (z : ℤ) => (((D : ℤ) * z : ℤ) : WithTop ℤ))
    (r W : ℕ) :
    ((((q - 1) * W : ℕ) : ℤ) : WithTop ℤ) ≤
      match vpi (deltaTerm q c r W) with
      | ⊤ => ⊤
      | (z : ℤ) => (((D : ℤ) * z : ℤ) : WithTop ℤ) := by
  have hDZpos : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
  let M : ℕ := (q - 1) * W
  let zmin : ℤ := ((M : ℤ) + (D : ℤ) - 1) / (D : ℤ)
  have hzmin_ge : (M : ℤ) ≤ (D : ℤ) * zmin := by
    have hdiv := Int.mul_ediv_add_emod ((M : ℤ) + (D : ℤ) - 1) (D : ℤ)
    have hrem : ((M : ℤ) + (D : ℤ) - 1) % (D : ℤ) < (D : ℤ) := Int.emod_lt_of_pos _ hDZpos
    dsimp only [zmin]; linarith
  have hzmin_le : ∀ z : ℤ, (M : ℤ) ≤ (D : ℤ) * z → zmin ≤ z := by
    intro z hz
    dsimp only [zmin]
    have := Int.ediv_lt_of_lt_mul hDZpos (by linarith : (M : ℤ) + (D : ℤ) - 1 < (z + 1) * (D : ℤ))
    omega
  have hge : (zmin : WithTop ℤ) ≤ vpi (deltaTerm q c r W) := by
    unfold deltaTerm
    have hv1 : vpi ((-1 : KExt p k) ^ r) = 0 := by
      rw [vpi_pow, vpi_neg, vpi_one, ← WithTop.coe_zero]; simp
    rw [vpi_mul, hv1, zero_add]
    apply vpi_finset_sum_ge
    intro S hS
    have hSW : ∑ u ∈ S, wgt u = W := (Finset.mem_filter.mp hS).2
    have hdet := vpi_det_dworkMat_ge hq hD hc S
    rw [hSW] at hdet
    cases hv : vpi ((Matrix.of fun u v : ↥S => dworkMat q c u.val v.val).det) with
    | top => exact le_top
    | coe z =>
      rw [hv] at hdet
      exact WithTop.coe_le_coe.mpr (hzmin_le z (WithTop.coe_le_coe.mp hdet))
  cases hv : vpi (deltaTerm q c r W) with
  | top => exact le_top
  | coe z =>
    rw [hv] at hge
    have hz := WithTop.coe_le_coe.mp hge
    exact WithTop.coe_le_coe.mpr (by nlinarith)

lemma deltaTerm_conv {d q D : ℕ} (hq : 2 ≤ q) (hD : 0 < D)
    {c : (Fin d → ℕ) → KExt p k}
    (hc : ∀ w : Fin d → ℕ, ((wgt w : ℤ) : WithTop ℤ) ≤
      match vpi (c w) with
      | ⊤ => ⊤
      | (z : ℤ) => (((D : ℤ) * z : ℤ) : WithTop ℤ))
    (r : ℕ) :
    ∀ B : ℤ, ∃ M : ℕ, ∀ W ≥ M, (B : WithTop ℤ) ≤ vpi (deltaTerm q c r W) := by
  intro B
  refine ⟨D * (B.toNat + 1), fun W hW => ?_⟩
  have h := deltaTerm_val_ge hq hD hc r W
  cases hv : vpi (deltaTerm q c r W) with
  | top => exact le_top
  | coe z =>
    rw [hv] at h
    have hz := WithTop.coe_le_coe.mp h
    have hq1 : 1 ≤ q - 1 := by omega
    have hWle : W ≤ (q - 1) * W := Nat.le_mul_of_pos_left W hq1
    have hWleZ : (W : ℤ) ≤ ((q - 1) * W : ℕ) := by exact_mod_cast hWle
    have hDpos : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
    have hWZ : (D : ℤ) * ((B.toNat : ℤ) + 1) ≤ (W : ℤ) := by exact_mod_cast hW
    have hB : B ≤ (B.toNat : ℤ) := Int.self_le_toNat B
    exact WithTop.coe_le_coe.mpr (by nlinarith)

/-- The Fredholm determinant `Δ(T) = ∑_{r ≥ 0} Δ_r T^r ∈ PowerSeries (KExt p k)`. -/
def fredholmDet {d q D : ℕ} (hq : 2 ≤ q) (hD : 0 < D)
    (c : (Fin d → ℕ) → KExt p k)
    (hc : ∀ w : Fin d → ℕ, ((wgt w : ℤ) : WithTop ℤ) ≤
      match vpi (c w) with
      | ⊤ => ⊤
      | (z : ℤ) => (((D : ℤ) * z : ℤ) : WithTop ℤ)) : PowerSeries (KExt p k) :=
  PowerSeries.mk (fun r => ksum (fun W => deltaTerm q c r W) (deltaTerm_conv hq hD hc r))

lemma fredholmDet_coeff_zero {d q D : ℕ} (hq : 2 ≤ q) (hD : 0 < D)
    (c : (Fin d → ℕ) → KExt p k)
    (hc : ∀ w : Fin d → ℕ, ((wgt w : ℤ) : WithTop ℤ) ≤
      match vpi (c w) with
      | ⊤ => ⊤
      | (z : ℤ) => (((D : ℤ) * z : ℤ) : WithTop ℤ)) :
    PowerSeries.coeff 0 (fredholmDet hq hD c hc) = 1 := by
  unfold fredholmDet
  rw [PowerSeries.coeff_mk, ksum_of_fin_supp (N := 1)]
  · rw [Finset.sum_range_one]
    unfold deltaTerm
    simp only [pow_zero, one_mul, Finset.powersetCard_zero]
    rw [Finset.filter_singleton, if_pos (by simp), Finset.sum_singleton]
    exact Matrix.det_isEmpty
  · intro W hW
    unfold deltaTerm
    simp only [Finset.powersetCard_zero]
    rw [Finset.filter_singleton, if_neg (by simp; omega), Finset.sum_empty, mul_zero]

/-- `Δ(T)` is entire: for every `L : ℕ`, `∃ B : ℕ` with `vπ(Δ_r) ≥ L * r - B` for all `r`! -/
lemma fredholmDet_entire {d q D : ℕ} (hq : 2 ≤ q) (hD : 0 < D)
    (c : (Fin d → ℕ) → KExt p k)
    (hc : ∀ w : Fin d → ℕ, ((wgt w : ℤ) : WithTop ℤ) ≤
      match vpi (c w) with
      | ⊤ => ⊤
      | (z : ℤ) => (((D : ℤ) * z : ℤ) : WithTop ℤ)) :
    ∀ L : ℕ, ∃ B : ℕ, ∀ r : ℕ,
      ((((L * r : ℕ) : ℤ) - (B : ℤ) : ℤ) : WithTop ℤ) ≤
        vpi (PowerSeries.coeff r (fredholmDet hq hD c hc)) := by
  intro L
  let L' : ℕ := D * L
  let A := weightBall d L'
  refine ⟨L * A.card, fun r => ?_⟩
  unfold fredholmDet
  rw [PowerSeries.coeff_mk]
  apply ksum_val_ge
  intro W
  -- Either deltaTerm q c r W = 0 (vpi = ⊤), or there exists S of size r with ∑ wgt = W
  by_cases h0 : deltaTerm q c r W = 0
  · rw [h0, vpi_zero]; exact le_top
  · -- There must exist S ∈ powersetCard r with ∑_{u ∈ S} wgt u = W
    have hne : (((weightBall d W).powersetCard r).filter (fun S => (∑ u ∈ S, wgt u) = W)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply h0; unfold deltaTerm; rw [hempty, Finset.sum_empty, mul_zero]
    obtain ⟨S, hS⟩ := hne
    have hScard : S.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    have hSW : ∑ u ∈ S, wgt u = W := (Finset.mem_filter.mp hS).2
    -- Every u ∈ S \ A has wgt u ≥ L'
    have hW_low : (L' : ℤ) * ((r : ℤ) - (A.card : ℤ)) ≤ (W : ℤ) := by
      have hsub : ∑ u ∈ S \ A, L' ≤ ∑ u ∈ S \ A, wgt u := by
        apply Finset.sum_le_sum
        intro u hu
        have hnotA : u ∉ A := (Finset.mem_sdiff.mp hu).2
        have hgt : L' < wgt u := lt_of_not_ge (fun h => hnotA (mem_weightBall.mpr h))
        omega
      have hleW : ∑ u ∈ S \ A, wgt u ≤ W := by
        rw [← hSW]
        exact Finset.sum_le_sum_of_subset Finset.sdiff_subset
      have hcard_sdiff : r ≤ (S \ A).card + A.card := by
        rw [← hScard]
        calc S.card = (S \ A).card + (S ∩ A).card := (Finset.card_sdiff_add_card_inter S A).symm
          _ ≤ (S \ A).card + A.card := Nat.add_le_add_left (Finset.card_le_card Finset.inter_subset_right) _
      rw [Finset.sum_const, smul_eq_mul] at hsub
      have h1 : (L' : ℤ) * ((S \ A).card : ℤ) ≤ (W : ℤ) := by
        have := hsub.trans hleW
        rw [mul_comm] at this
        exact_mod_cast this
      have h2 : (r : ℤ) - (A.card : ℤ) ≤ ((S \ A).card : ℤ) := by
        have : (r : ℤ) ≤ ((S \ A).card : ℤ) + (A.card : ℤ) := by exact_mod_cast hcard_sdiff
        linarith
      have hL'0 : (0 : ℤ) ≤ (L' : ℤ) := by positivity
      nlinarith
    have hval := deltaTerm_val_ge hq hD hc r W
    cases hv : vpi (deltaTerm q c r W) with
    | top => exact le_top
    | coe z =>
      rw [hv] at hval
      have hz := WithTop.coe_le_coe.mp hval
      have hq1 : 1 ≤ q - 1 := by omega
      have hWle : (W : ℤ) ≤ ((q - 1) * W : ℕ) := by
        exact_mod_cast Nat.le_mul_of_pos_left W hq1
      have hDpos : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
      have hL'Z : (L' : ℤ) = (D : ℤ) * (L : ℤ) := by dsimp only [L']; push_cast; rfl
      rw [hL'Z] at hW_low
      apply WithTop.coe_le_coe.mpr
      push_cast
      nlinarith

/-- Truncation convergence for the Fredholm determinant:
`coeff r (revCharpoly (dworkMatTrunc q c N)) → coeff r (fredholmDet ...)` as `N → ∞`. -/
lemma fredholmDet_trunc_conv {d q D : ℕ} (hq : 2 ≤ q) (hD : 0 < D)
    (c : (Fin d → ℕ) → KExt p k)
    (hc : ∀ w : Fin d → ℕ, ((wgt w : ℤ) : WithTop ℤ) ≤
      match vpi (c w) with
      | ⊤ => ⊤
      | (z : ℤ) => (((D : ℤ) * z : ℤ) : WithTop ℤ))
    (r : ℕ) :
    ∀ C : ℤ, ∃ N0 : ℕ, ∀ N ≥ N0,
      (C : WithTop ℤ) ≤
        vpi (PowerSeries.coeff r (fredholmDet hq hD c hc) -
             PowerSeries.coeff r (revCharpoly (dworkMatTrunc q c N))) := by
  intro C
  obtain ⟨N1, hN1⟩ := ksum_spec (fun W => deltaTerm q c r W) (deltaTerm_conv hq hD hc r) C
  let N2 := D * (C.toNat + 1)
  refine ⟨max N1 N2, fun N hN => ?_⟩
  have h1 := hN1 (N + 1) (by omega)
  -- Express coeff r (revCharpoly (dworkMatTrunc q c N)) via subsets of weightBall d N
  have hrev_eq : PowerSeries.coeff r (revCharpoly (dworkMatTrunc q c N)) =
      (-1 : KExt p k) ^ r *
        ∑ S ∈ (weightBall d N).powersetCard r,
          (Matrix.of fun u v : ↥S => dworkMat q c u.val v.val).det := by
    rw [coeff_revCharpoly]
    congr 1
    refine Finset.sum_bij (fun S _ => S.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powersetCard] at hS ⊢
      refine ⟨fun u hu => ?_, by rw [Finset.card_map, hS.2]⟩
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hu
      exact x.property
    · intro S1 _ S2 _ heq
      ext x
      have hx := congrArg (fun T : Finset (Fin d → ℕ) => x.val ∈ T) heq
      simpa using hx
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      let emb : ↥T ↪ ↥(weightBall d N) :=
        ⟨fun u => ⟨u.val, hT.1 u.property⟩, fun a b h =>
          Subtype.ext (by have := congrArg Subtype.val h; exact this)⟩
      refine ⟨T.attach.map emb, ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, by simp [hT.2]⟩
      · ext x
        simp only [emb, Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk, true_and]
        constructor
        · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact u.property
        · intro hx; exact ⟨⟨x, hT.1 hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
    · intro S _
      let T := S.map ⟨Subtype.val, Subtype.val_injective⟩
      have hmemT : ∀ y : ↥T, y.val ∈ weightBall d N := fun y => by
        obtain ⟨x, _, hxy⟩ := Finset.mem_map.mp y.property
        exact hxy ▸ x.property
      have hmemS : ∀ y : ↥T, (⟨y.val, hmemT y⟩ : ↥(weightBall d N)) ∈ S := fun y => by
        obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.property
        have heq' : (⟨y.val, hmemT y⟩ : ↥(weightBall d N)) = x := Subtype.ext hxy.symm
        rw [heq']; exact hx
      let e : ↥S ≃ ↥T :=
        { toFun := fun x => ⟨x.val.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
          invFun := fun y => ⟨⟨y.val, hmemT y⟩, hmemS y⟩
          left_inv := fun x => Subtype.ext (Subtype.ext rfl)
          right_inv := fun y => Subtype.ext rfl }
      rw [← Matrix.det_reindex_self e]
      congr 1
  -- Split ∑_{S ⊆ ball N, |S| = r} into ∑ W ≤ N and ∑ W > N
  have hpart_ball : (∑ S ∈ (weightBall d N).powersetCard r,
        (Matrix.of fun u v : ↥S => dworkMat q c u.val v.val).det) =
      (∑ W ∈ Finset.range (N + 1),
        ∑ S ∈ ((weightBall d W).powersetCard r).filter (fun S => (∑ u ∈ S, wgt u) = W),
          (Matrix.of fun u v : ↥S => dworkMat q c u.val v.val).det) +
      (∑ S ∈ ((weightBall d N).powersetCard r).filter (fun S => N < ∑ u ∈ S, wgt u),
        (Matrix.of fun u v : ↥S => dworkMat q c u.val v.val).det) := by
    rw [← Finset.sum_filter_add_sum_filter_not ((weightBall d N).powersetCard r)
      (fun S => ∑ u ∈ S, wgt u ≤ N)]
    congr 1
    · rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin d → ℕ) => ∑ u ∈ S, wgt u)
        (t := Finset.range (N + 1)) (fun S hS => Finset.mem_range.mpr (by
          have := (Finset.mem_filter.mp hS).2; omega))]
      apply Finset.sum_congr rfl
      intro W hW
      have hWN : W ≤ N := by have := Finset.mem_range.mp hW; omega
      congr 1
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨⟨_, hcard⟩, _⟩, hSW⟩
        refine ⟨⟨fun u hu => mem_weightBall.mpr ?_, hcard⟩, hSW⟩
        rw [← hSW]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu
      · rintro ⟨⟨hsub, hcard⟩, hSW⟩
        refine ⟨⟨⟨fun u hu => mem_weightBall.mpr ((mem_weightBall.mp (hsub hu)).trans hWN), hcard⟩,
          hSW.symm ▸ hWN⟩, hSW⟩
    · congr 1; ext S; simp [not_le]
  have hdiff : PowerSeries.coeff r (fredholmDet hq hD c hc) -
      PowerSeries.coeff r (revCharpoly (dworkMatTrunc q c N)) =
      (ksum (fun W => deltaTerm q c r W) (deltaTerm_conv hq hD hc r) -
        ∑ W ∈ Finset.range (N + 1), deltaTerm q c r W) +
      (-((-1 : KExt p k) ^ r *
        ∑ S ∈ ((weightBall d N).powersetCard r).filter (fun S => N < ∑ u ∈ S, wgt u),
          (Matrix.of fun u v : ↥S => dworkMat q c u.val v.val).det)) := by
    unfold fredholmDet
    rw [PowerSeries.coeff_mk, hrev_eq, hpart_ball, mul_add]
    have hsum_d : ∑ W ∈ Finset.range (N + 1), deltaTerm q c r W =
        (-1 : KExt p k) ^ r * ∑ W ∈ Finset.range (N + 1),
          ∑ S ∈ ((weightBall d W).powersetCard r).filter (fun S => (∑ u ∈ S, wgt u) = W),
            (Matrix.of fun u v : ↥S => dworkMat q c u.val v.val).det := by
      rw [Finset.mul_sum]; rfl
    rw [hsum_d]; ring
  rw [hdiff]
  refine (le_min h1 ?_).trans (vpi_add _ _)
  rw [vpi_neg, vpi_mul]
  have hv1 : vpi ((-1 : KExt p k) ^ r) = 0 := by
    rw [vpi_pow, vpi_neg, vpi_one, ← WithTop.coe_zero]; simp
  rw [hv1, zero_add]
  apply vpi_finset_sum_ge
  intro S hS
  have hgtN : N < ∑ u ∈ S, wgt u := (Finset.mem_filter.mp hS).2
  have hdet := vpi_det_dworkMat_ge hq hD hc S
  cases hv : vpi ((Matrix.of fun u v : ↥S => dworkMat q c u.val v.val).det) with
  | top => exact le_top
  | coe z =>
    rw [hv] at hdet
    have hz := WithTop.coe_le_coe.mp hdet
    have hq1 : 1 ≤ q - 1 := by omega
    have h1' : N ≤ (q - 1) * ∑ u ∈ S, wgt u := by
      calc N ≤ ∑ u ∈ S, wgt u := le_of_lt hgtN
        _ ≤ (q - 1) * ∑ u ∈ S, wgt u := Nat.le_mul_of_pos_left _ hq1
    have hDpos : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
    have hNZ : (D : ℤ) * ((C.toNat : ℤ) + 1) ≤ (N : ℤ) := by
      have : N2 ≤ N := le_trans (le_max_right N1 N2) hN
      exact_mod_cast this
    have h1Z : (N : ℤ) ≤ (((q - 1) * ∑ u ∈ S, wgt u : ℕ) : ℤ) := by exact_mod_cast h1'
    have hC : C ≤ (C.toNat : ℤ) := Int.self_le_toNat C
    exact WithTop.coe_le_coe.mpr (by nlinarith)

/-! #### Infinite trace `trDworkMat` and convergence of `(dworkMatTrunc q c N)^(m+1).trace` -/

/-- Closed walk product `M(u_1, u_0) * M(u_2, u_1) * ... * M(u_0, u_m)` for `u : Fin (m+1) → (Fin d → ℕ)`. -/
def walkProd {d : ℕ} (q : ℕ) (c : (Fin d → ℕ) → KExt p k) (m : ℕ)
    (u : Fin (m + 1) → (Fin d → ℕ)) : KExt p k :=
  ∏ r : Fin (m + 1), dworkMat q c (u ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩) (u r)

lemma vpi_walkProd_ge {d q D : ℕ} (hq : 2 ≤ q) (_hD : 0 < D)
    {c : (Fin d → ℕ) → KExt p k}
    (hc : ∀ w : Fin d → ℕ, ((wgt w : ℤ) : WithTop ℤ) ≤
      match vpi (c w) with
      | ⊤ => ⊤
      | (z : ℤ) => (((D : ℤ) * z : ℤ) : WithTop ℤ))
    (m : ℕ) (u : Fin (m + 1) → (Fin d → ℕ)) :
    ((((q - 1) * ∑ r : Fin (m + 1), wgt (u r) : ℕ) : ℤ) : WithTop ℤ) ≤
      match vpi (walkProd q c m u) with
      | ⊤ => ⊤
      | (z : ℤ) => (((D : ℤ) * z : ℤ) : WithTop ℤ) := by
  let nxt : Equiv.Perm (Fin (m + 1)) :=
    { toFun := fun r => ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
      invFun := fun r => ⟨(r.val + m) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
      left_inv := fun r => Fin.ext (by
        dsimp only
        have hr := r.isLt
        by_cases h : r.val + 1 < m + 1
        · rw [Nat.mod_eq_of_lt h, show r.val + 1 + m = r.val + (m + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        · have heq : r.val = m := by omega
          rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self m)])
      right_inv := fun r => Fin.ext (by
        dsimp only
        have hr := r.isLt
        by_cases h : r.val = 0
        · rw [h, zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self m), Nat.mod_self]
        · have h1 : r.val + m = (r.val - 1) + (m + 1) := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r.val - 1 < m + 1),
            show r.val - 1 + 1 = r.val by omega, Nat.mod_eq_of_lt hr]) }
  by_cases hle : ∀ (r : Fin (m + 1)) (i : Fin d), u r i ≤ q * u (nxt r) i
  · have hprod_eq : walkProd q c m u =
        ∏ r : Fin (m + 1), c (fun i => q * u (nxt r) i - u r i) := by
      unfold walkProd
      apply Finset.prod_congr rfl; intro r _
      unfold dworkMat
      change (if ∀ i, u r i ≤ q * u (nxt r) i then c (fun i => q * u (nxt r) i - u r i) else 0) = _
      rw [if_pos (hle r)]
    rw [hprod_eq]
    have hprod_bound : ∀ (T : Finset (Fin (m + 1))),
        ((∑ r ∈ T, wgt (fun i => q * u (nxt r) i - u r i) : ℕ) : WithTop ℤ) ≤
          match vpi (∏ r ∈ T, c (fun i => q * u (nxt r) i - u r i)) with
          | ⊤ => ⊤
          | (z : ℤ) => (((D : ℤ) * z : ℤ) : WithTop ℤ) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [vpi_one]
      | @insert a T ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, vpi_mul]
        have ha_b := hc (fun i => q * u (nxt a) i - u a i)
        cases hv1 : vpi (c (fun i => q * u (nxt a) i - u a i)) with
        | top => simp
        | coe z1 =>
        cases hv2 : vpi (∏ r ∈ T, c (fun i => q * u (nxt r) i - u r i)) with
        | top => simp
        | coe z2 =>
          rw [hv1] at ha_b; rw [hv2] at ih
          rw [← WithTop.coe_add]
          have h1 := WithTop.coe_le_coe.mp ha_b
          have h2 := WithTop.coe_le_coe.mp ih
          apply WithTop.coe_le_coe.mpr
          rw [Nat.cast_add]; linarith
    have htot := hprod_bound Finset.univ
    have hsum_W : ∑ r : Fin (m + 1), wgt (fun i => q * u (nxt r) i - u r i) =
        (q - 1) * ∑ r : Fin (m + 1), wgt (u r) := by
      have hstep : ∀ r : Fin (m + 1),
          wgt (fun i => q * u (nxt r) i - u r i) + wgt (u r) = q * wgt (u (nxt r)) := by
        intro r; unfold wgt; rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hle r i))
      have hadd : (∑ r : Fin (m + 1), wgt (fun i => q * u (nxt r) i - u r i)) +
          ∑ r : Fin (m + 1), wgt (u r) = q * ∑ r : Fin (m + 1), wgt (u (nxt r)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun r _ => hstep r)
      have hperm : ∑ r : Fin (m + 1), wgt (u (nxt r)) = ∑ r : Fin (m + 1), wgt (u r) :=
        Equiv.sum_comp nxt (fun r => wgt (u r))
      rw [hperm] at hadd
      have hsub : (q - 1) * ∑ r : Fin (m + 1), wgt (u r) + ∑ r : Fin (m + 1), wgt (u r) =
          q * ∑ r : Fin (m + 1), wgt (u r) := by
        have : q = (q - 1) + 1 := by omega
        conv_rhs => rw [this]; rw [add_mul, one_mul]
      omega
    rwa [hsum_W] at htot
  · push Not at hle
    obtain ⟨r, i, hgt⟩ := hle
    have h0 : dworkMat q c (u ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩) (u r) = 0 := by
      unfold dworkMat; rw [if_neg]; push Not; exact ⟨i, hgt⟩
    unfold walkProd
    rw [Finset.prod_eq_zero (Finset.mem_univ r) h0, vpi_zero]
    exact le_top

/-- Weight-`W` layer of the trace of `M^(m+1)`: sum of `walkProd` over all closed walks with `∑ wgt(u_r) = W`. -/
def trLayer {d : ℕ} (q : ℕ) (c : (Fin d → ℕ) → KExt p k) (m W : ℕ) : KExt p k :=
  ∑ u ∈ (Fintype.piFinset (fun _ : Fin (m + 1) => weightBall d W)).filter
      (fun u => (∑ r : Fin (m + 1), wgt (u r)) = W),
    walkProd q c m u

lemma trLayer_conv {d q D : ℕ} (hq : 2 ≤ q) (hD : 0 < D)
    {c : (Fin d → ℕ) → KExt p k}
    (hc : ∀ w : Fin d → ℕ, ((wgt w : ℤ) : WithTop ℤ) ≤
      match vpi (c w) with
      | ⊤ => ⊤
      | (z : ℤ) => (((D : ℤ) * z : ℤ) : WithTop ℤ))
    (m : ℕ) :
    ∀ B : ℤ, ∃ M : ℕ, ∀ W ≥ M, (B : WithTop ℤ) ≤ vpi (trLayer q c m W) := by
  intro B
  refine ⟨D * (B.toNat + 1), fun W hW => ?_⟩
  unfold trLayer
  apply vpi_finset_sum_ge
  intro u hu
  have hWsum : ∑ r : Fin (m + 1), wgt (u r) = W := (Finset.mem_filter.mp hu).2
  have hval := vpi_walkProd_ge hq hD hc m u
  rw [hWsum] at hval
  cases hv : vpi (walkProd q c m u) with
  | top => exact le_top
  | coe z =>
    rw [hv] at hval
    have hz := WithTop.coe_le_coe.mp hval
    have hq1 : 1 ≤ q - 1 := by omega
    have hWle : (W : ℤ) ≤ (((q - 1) * W : ℕ) : ℤ) := by
      exact_mod_cast Nat.le_mul_of_pos_left W hq1
    have hDpos : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
    have hWZ : (D : ℤ) * ((B.toNat : ℤ) + 1) ≤ (W : ℤ) := by exact_mod_cast hW
    have hB : B ≤ (B.toNat : ℤ) := Int.self_le_toNat B
    exact WithTop.coe_le_coe.mpr (by nlinarith)

/-- Infinite trace `Tr(M^(m+1)) = ∑_{W ≥ 0} trLayer q c m W`. -/
def trDworkMat {d q D : ℕ} (hq : 2 ≤ q) (hD : 0 < D)
    (c : (Fin d → ℕ) → KExt p k)
    (hc : ∀ w : Fin d → ℕ, ((wgt w : ℤ) : WithTop ℤ) ≤
      match vpi (c w) with
      | ⊤ => ⊤
      | (z : ℤ) => (((D : ℤ) * z : ℤ) : WithTop ℤ))
    (m : ℕ) : KExt p k :=
  ksum (fun W => trLayer q c m W) (trLayer_conv hq hD hc m)

/-- Express `((dworkMatTrunc q c N)^(m+1)).trace` as sum of `walkProd` over walks in `weightBall d N`. -/
lemma trace_dworkMatTrunc_eq_walkSum {d : ℕ} (q : ℕ) (c : (Fin d → ℕ) → KExt p k) (N m : ℕ) :
    ((dworkMatTrunc q c N) ^ (m + 1)).trace =
      ∑ u ∈ Fintype.piFinset (fun _ : Fin (m + 1) => weightBall d N), walkProd q c m u := by
  -- First prove matrix power entry formula for any finite matrix A
  have hpow_entry : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (KExt p k))
      (s : ℕ) (a b : ι),
      (A ^ (s + 1)) a b =
        ∑ f : Fin s → ι,
          (∏ t : Fin s,
            A (if h : t.val + 1 < s then f ⟨t.val + 1, h⟩ else a) (f t)) *
          A (if h : 0 < s then f ⟨0, h⟩ else a) b := by
    intro ι _ _ A s
    induction s with
    | zero =>
      intro a b
      simp
    | succ s ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      simp_rw [ih a]
      simp_rw [Finset.sum_mul]
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p1 _ p2 _ heq
        have h0 : p1.1 = p2.1 := by
          have := congrFun heq 0; simpa using this
        have hrest : p1.2 = p2.2 := by
          funext t; have := congrFun heq t.succ; simpa using this
        exact Prod.ext h0 hrest
      · intro g _
        refine ⟨(g 0, fun t => g t.succ), Finset.mem_univ _, ?_⟩
        ext i; cases i using Fin.cases <;> simp
      · intro p _
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Nat.succ_pos, ↓reduceDIte]
        have hprod : ∏ t : Fin s,
            A (if h : t.succ.val + 1 < s + 1 then Fin.cons (α := fun _ => ι) p.1 p.2 ⟨t.succ.val + 1, h⟩ else a)
              (p.2 t) =
            ∏ t : Fin s,
            A (if h : t.val + 1 < s then p.2 ⟨t.val + 1, h⟩ else a) (p.2 t) := by
          apply Finset.prod_congr rfl; intro t _
          by_cases h : t.val + 1 < s
          · have h' : t.succ.val + 1 < s + 1 := by simp; omega
            rw [dif_pos h', dif_pos h]
            have : (⟨t.succ.val + 1, h'⟩ : Fin (s + 1)) = (⟨t.val + 1, h⟩ : Fin s).succ :=
              Fin.ext (by simp)
            rw [this, Fin.cons_succ]
          · have h' : ¬ t.succ.val + 1 < s + 1 := by simp; omega
            rw [dif_neg h', dif_neg h]
        rw [hprod]
        have hzero : (⟨0, Nat.succ_pos s⟩ : Fin (s + 1)) = 0 := rfl
        rw [hzero, Fin.cons_zero]
        by_cases hs : 0 < s
        · have h0' : (0 : Fin (s + 1)).val + 1 < s + 1 := by simp; omega
          rw [dif_pos h0', dif_pos hs]
          have : (⟨(0 : Fin (s + 1)).val + 1, h0'⟩ : Fin (s + 1)) = (⟨0, hs⟩ : Fin s).succ :=
            Fin.ext (by simp)
          rw [this, Fin.cons_succ]
          ring
        · have h0' : ¬ (0 : Fin (s + 1)).val + 1 < s + 1 := by simp; omega
          rw [dif_neg h0', dif_neg hs]
          ring
  -- Apply hpow_entry to A = dworkMatTrunc q c N, sum over a = b
  simp only [Matrix.trace, Matrix.diag_apply]
  simp_rw [hpow_entry (dworkMatTrunc q c N) m]
  rw [← Fintype.sum_prod_type']
  -- Bijection between (a : ball N) × (Fin m → ball N) and Fin (m+1) → ball N
  -- Map (a, f) ↦ u where u 0 = a, u (t+1) = f t
  refine Finset.sum_bij (fun p _ => fun r : Fin (m + 1) =>
      (Fin.cons (α := fun _ => ↥(weightBall d N)) p.1 p.2 r).val) ?_ ?_ ?_ ?_
  · intro p _
    rw [Fintype.mem_piFinset]
    intro r
    exact (Fin.cons (α := fun _ => ↥(weightBall d N)) p.1 p.2 r).property
  · intro p1 _ p2 _ heq
    have h0 : p1.1 = p2.1 := Subtype.ext (by have := congrFun heq 0; simpa using this)
    have hrest : p1.2 = p2.2 := by
      funext t; exact Subtype.ext (by have := congrFun heq t.succ; simpa using this)
    exact Prod.ext h0 hrest
  · intro u hu
    rw [Fintype.mem_piFinset] at hu
    refine ⟨(⟨u 0, hu 0⟩, fun t => ⟨u t.succ, hu t.succ⟩), Finset.mem_univ _, ?_⟩
    funext r
    cases r using Fin.cases <;> simp
  · intro p _
    unfold walkProd
    rw [Fin.prod_univ_succ]
    simp only [dworkMatTrunc, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Fin.val_zero]
    have h0_mod : (⟨(0 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) =
        if h : 0 < m then (⟨0, h⟩ : Fin m).succ else 0 := by
      split_ifs with hm
      · exact Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < m + 1)])
      · have hm0 : m = 0 := by omega
        subst hm0; exact Fin.ext (by simp)
    have hfirst : dworkMat q c (Fin.cons (α := fun _ => ↥(weightBall d N)) p.1 p.2
        ⟨(0 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩).val p.1.val =
        dworkMat q c (if h : 0 < m then p.2 ⟨0, h⟩ else p.1).val p.1.val := by
      rw [h0_mod]
      split_ifs
      · rw [Fin.cons_succ]
      · rw [Fin.cons_zero]
    have hrest : ∏ t : Fin m,
        dworkMat q c (Fin.cons (α := fun _ => ↥(weightBall d N)) p.1 p.2
          ⟨(t.succ.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩).val (p.2 t).val =
        ∏ t : Fin m,
        dworkMat q c (if h : t.val + 1 < m then p.2 ⟨t.val + 1, h⟩ else p.1).val (p.2 t).val := by
      apply Finset.prod_congr rfl; intro t _
      by_cases ht : t.val + 1 < m
      · have hmod : (⟨(t.succ.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) =
            (⟨t.val + 1, ht⟩ : Fin m).succ :=
          Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : t.val + 1 + 1 < m + 1)])
        rw [hmod, dif_pos ht, Fin.cons_succ]
      · have heq : t.val + 1 = m := by omega
        have hmod : (⟨(t.succ.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = 0 :=
          Fin.ext (by simp [heq])
        rw [hmod, dif_neg ht, Fin.cons_zero]
    rw [hfirst, hrest, mul_comm]

/-- Truncation convergence for the trace:
`((dworkMatTrunc q c N)^(m+1)).trace → trDworkMat ... m` as `N → ∞`. -/
lemma trDworkMat_trunc_conv {d q D : ℕ} (hq : 2 ≤ q) (hD : 0 < D)
    (c : (Fin d → ℕ) → KExt p k)
    (hc : ∀ w : Fin d → ℕ, ((wgt w : ℤ) : WithTop ℤ) ≤
      match vpi (c w) with
      | ⊤ => ⊤
      | (z : ℤ) => (((D : ℤ) * z : ℤ) : WithTop ℤ))
    (m : ℕ) :
    ∀ C : ℤ, ∃ N0 : ℕ, ∀ N ≥ N0,
      (C : WithTop ℤ) ≤
        vpi (trDworkMat hq hD c hc m - ((dworkMatTrunc q c N) ^ (m + 1)).trace) := by
  intro C
  obtain ⟨N1, hN1⟩ := ksum_spec (fun W => trLayer q c m W) (trLayer_conv hq hD hc m) C
  let N2 := D * (C.toNat + 1)
  refine ⟨max N1 N2, fun N hN => ?_⟩
  have h1 := hN1 (N + 1) (by omega)
  rw [trace_dworkMatTrunc_eq_walkSum]
  have hpart : (∑ u ∈ Fintype.piFinset (fun _ : Fin (m + 1) => weightBall d N), walkProd q c m u) =
      (∑ W ∈ Finset.range (N + 1), trLayer q c m W) +
      (∑ u ∈ (Fintype.piFinset (fun _ : Fin (m + 1) => weightBall d N)).filter
          (fun u => N < ∑ r : Fin (m + 1), wgt (u r)), walkProd q c m u) := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (Fintype.piFinset (fun _ : Fin (m + 1) => weightBall d N))
      (fun u => ∑ r : Fin (m + 1), wgt (u r) ≤ N)]
    congr 1
    · rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun u : Fin (m + 1) → (Fin d → ℕ) => ∑ r : Fin (m + 1), wgt (u r))
        (t := Finset.range (N + 1)) (fun u hu => Finset.mem_range.mpr (by
          have := (Finset.mem_filter.mp hu).2; omega))]
      apply Finset.sum_congr rfl
      intro W hW
      have hWN : W ≤ N := by have := Finset.mem_range.mp hW; omega
      unfold trLayer
      congr 1
      ext u
      simp only [Finset.mem_filter, Fintype.mem_piFinset, mem_weightBall]
      constructor
      · rintro ⟨⟨_, _⟩, hWsum⟩
        refine ⟨fun r => ?_, hWsum⟩
        rw [← hWsum]
        exact Finset.single_le_sum (f := fun r => wgt (u r)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      · rintro ⟨hle, hWsum⟩
        exact ⟨⟨fun r => (hle r).trans hWN, hWsum.symm ▸ hWN⟩, hWsum⟩
    · congr 1; ext u; simp [not_le]
  have hdiff : trDworkMat hq hD c hc m -
      ∑ u ∈ Fintype.piFinset (fun _ : Fin (m + 1) => weightBall d N), walkProd q c m u =
      (ksum (fun W => trLayer q c m W) (trLayer_conv hq hD hc m) -
        ∑ W ∈ Finset.range (N + 1), trLayer q c m W) +
      -(∑ u ∈ (Fintype.piFinset (fun _ : Fin (m + 1) => weightBall d N)).filter
          (fun u => N < ∑ r : Fin (m + 1), wgt (u r)), walkProd q c m u) := by
    unfold trDworkMat; rw [hpart]; ring
  rw [hdiff]
  refine (le_min h1 ?_).trans (vpi_add _ _)
  rw [vpi_neg]
  apply vpi_finset_sum_ge
  intro u hu
  have hgtN : N < ∑ r : Fin (m + 1), wgt (u r) := (Finset.mem_filter.mp hu).2
  have hval := vpi_walkProd_ge hq hD hc m u
  cases hv : vpi (walkProd q c m u) with
  | top => exact le_top
  | coe z =>
    rw [hv] at hval
    have hz := WithTop.coe_le_coe.mp hval
    have hq1 : 1 ≤ q - 1 := by omega
    have h1' : N ≤ (q - 1) * ∑ r : Fin (m + 1), wgt (u r) :=
      (le_of_lt hgtN).trans (Nat.le_mul_of_pos_left _ hq1)
    have hDpos : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
    have hNZ : (D : ℤ) * ((C.toNat : ℤ) + 1) ≤ (N : ℤ) := by
      have : N2 ≤ N := le_trans (le_max_right N1 N2) hN
      exact_mod_cast this
    have h1Z : (N : ℤ) ≤ (((q - 1) * ∑ r : Fin (m + 1), wgt (u r) : ℕ) : ℤ) := by exact_mod_cast h1'
    have hC : C ≤ (C.toNat : ℤ) := Int.self_le_toNat C
    exact WithTop.coe_le_coe.mpr (by nlinarith)

/-- Main Fredholm identity: `Δ(T) = exp(-∑_{m ≥ 0} Tr(M^{m+1}) T^{m+1} / (m+1))`! -/
lemma fredholmDet_eq_zetaSeries_neg_tr {d q D : ℕ} (hq : 2 ≤ q) (hD : 0 < D)
    (c : (Fin d → ℕ) → KExt p k)
    (hc : ∀ w : Fin d → ℕ, ((wgt w : ℤ) : WithTop ℤ) ≤
      match vpi (c w) with
      | ⊤ => ⊤
      | (z : ℤ) => (((D : ℤ) * z : ℤ) : WithTop ℤ)) :
    fredholmDet hq hD c hc = zetaSeries (fun m => -trDworkMat hq hD c hc m) := by
  -- Prove convergence: zetaCoeff (-Tr(M_N^{·+1})) n → zetaCoeff (-trDworkMat) n
  have hzeta_conv : ∀ n : ℕ, ∀ C : ℤ, ∃ N0 : ℕ, ∀ N ≥ N0,
      (C : WithTop ℤ) ≤
        vpi (zetaCoeff (fun m => -trDworkMat hq hD c hc m) n -
             zetaCoeff (fun m => -((dworkMatTrunc q c N) ^ (m + 1)).trace) n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
        intro C; exact ⟨0, fun _ _ => by simp [zetaCoeff, vpi_zero]⟩
      | succ n =>
        intro C
        -- zetaCoeff N (n+1) = (∑ j : Fin (n+1), N j * zetaCoeff N (n - j)) / (n+1)
        have hn1_ne : ((n + 1 : ℕ) : KExt p k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        have hv_n1 : vpi (p := p) (k := k) ((n + 1 : ℕ) : KExt p k) =
            ((((p - 1 : ℕ) : ℤ) * (padicValNat p (n + 1) : ℤ) : ℤ) : WithTop ℤ) :=
          vpi_nat (n + 1) (Nat.succ_ne_zero n)
        let vn1 : ℤ := ((p - 1 : ℕ) : ℤ) * (padicValNat p (n + 1) : ℤ)
        -- For each j : Fin (n + 1), both factors converge so their product converges!
        have hterm_conv : ∀ j : Fin (n + 1), ∃ Nj : ℕ, ∀ N ≥ Nj,
            ((C + vn1 : ℤ) : WithTop ℤ) ≤
              vpi ((-trDworkMat hq hD c hc j.val) *
                    zetaCoeff (fun m => -trDworkMat hq hD c hc m) (n - j.val) -
                   (-((dworkMatTrunc q c N) ^ (j.val + 1)).trace) *
                    zetaCoeff (fun m => -((dworkMatTrunc q c N) ^ (m + 1)).trace) (n - j.val)) := by
          intro j
          let a := -trDworkMat hq hD c hc j.val
          let b := zetaCoeff (fun m => -trDworkMat hq hD c hc m) (n - j.val)
          let C' := C + vn1
          -- Get lower bounds for vpi a and vpi b
          let Ba : ℤ := match vpi a with | ⊤ => 0 | (z : ℤ) => min z 0
          let Bb : ℤ := match vpi b with | ⊤ => 0 | (z : ℤ) => min z 0
          have hBa : (Ba : WithTop ℤ) ≤ vpi a := by
            dsimp only [Ba]; cases vpi a with
            | top => exact le_top
            | coe z => exact WithTop.coe_le_coe.mpr (min_le_left z 0)
          have hBb : (Bb : WithTop ℤ) ≤ vpi b := by
            dsimp only [Bb]; cases vpi b with
            | top => exact le_top
            | coe z => exact WithTop.coe_le_coe.mpr (min_le_left z 0)
          obtain ⟨N_a1, hNa1⟩ := trDworkMat_trunc_conv hq hD c hc j.val (C' - Bb)
          obtain ⟨N_a2, hNa2⟩ := trDworkMat_trunc_conv hq hD c hc j.val Ba
          obtain ⟨N_b, hNb⟩ := ih (n - j.val) (by omega) (C' - Ba)
          refine ⟨max (max N_a1 N_a2) N_b, fun N hN => ?_⟩
          let aN := -((dworkMatTrunc q c N) ^ (j.val + 1)).trace
          let bN := zetaCoeff (fun m => -((dworkMatTrunc q c N) ^ (m + 1)).trace) (n - j.val)
          have hsplit : a * b - aN * bN = (a - aN) * b + aN * (b - bN) := by ring
          rw [hsplit]
          have hda1 : ((C' - Bb : ℤ) : WithTop ℤ) ≤ vpi (a - aN) := by
            have : a - aN = -(trDworkMat hq hD c hc j.val - ((dworkMatTrunc q c N) ^ (j.val + 1)).trace) := by
              dsimp only [a, aN]; ring
            rw [this, vpi_neg]
            exact hNa1 N (by omega)
          have hda2 : (Ba : WithTop ℤ) ≤ vpi aN := by
            have : aN = a + (trDworkMat hq hD c hc j.val - ((dworkMatTrunc q c N) ^ (j.val + 1)).trace) := by
              dsimp only [a, aN]; ring
            rw [this]
            exact (le_min hBa (hNa2 N (by omega))).trans (vpi_add _ _)
          have hdb : ((C' - Ba : ℤ) : WithTop ℤ) ≤ vpi (b - bN) := hNb N (by omega)
          have h1 : (C' : WithTop ℤ) ≤ vpi ((a - aN) * b) := by
            rw [vpi_mul]
            have := add_le_add hda1 hBb
            rw [← WithTop.coe_add] at this; simpa using this
          have h2 : (C' : WithTop ℤ) ≤ vpi (aN * (b - bN)) := by
            rw [vpi_mul]
            have := add_le_add hda2 hdb
            rw [← WithTop.coe_add] at this; simpa using this
          exact (le_min h1 h2).trans (vpi_add _ _)
        let N0 := (Finset.univ : Finset (Fin (n + 1))).sup (fun j => Classical.choose (hterm_conv j))
        refine ⟨N0, fun N hN => ?_⟩
        simp only [zetaCoeff]
        rw [← sub_div, ← Finset.sum_sub_distrib, vpi_div hn1_ne vn1 hv_n1]
        have hsum_ge : ((C + vn1 : ℤ) : WithTop ℤ) ≤ vpi (∑ j : Fin (n + 1),
            ((-trDworkMat hq hD c hc j.val) *
              zetaCoeff (fun m => -trDworkMat hq hD c hc m) (n - j.val) -
             (-((dworkMatTrunc q c N) ^ (j.val + 1)).trace) *
              zetaCoeff (fun m => -((dworkMatTrunc q c N) ^ (m + 1)).trace) (n - j.val))) := by
          apply vpi_finset_sum_ge
          intro j _
          have hNj : Classical.choose (hterm_conv j) ≤ N :=
            (Finset.le_sup (f := fun j => Classical.choose (hterm_conv j)) (Finset.mem_univ j)).trans hN
          exact Classical.choose_spec (hterm_conv j) N hNj
        have hadd := add_le_add hsum_ge (le_rfl : ((-vn1 : ℤ) : WithTop ℤ) ≤ _)
        rw [← WithTop.coe_add] at hadd
        simpa using hadd
  -- Conclude coeff n (fredholmDet ...) = zetaCoeff (-trDworkMat) n by uniqueness of limits
  ext n
  rw [coeff_zetaSeries]
  suffices h0 : PowerSeries.coeff n (fredholmDet hq hD c hc) -
      zetaCoeff (fun m => -trDworkMat hq hD c hc m) n = 0 from sub_eq_zero.mp h0
  rw [← vpi_eq_top_iff]
  by_contra hne
  cases hv : vpi (PowerSeries.coeff n (fredholmDet hq hD c hc) -
      zetaCoeff (fun m => -trDworkMat hq hD c hc m) n) with
  | top => exact hne hv
  | coe z =>
    obtain ⟨N1, hN1⟩ := fredholmDet_trunc_conv hq hD c hc n (z + 1)
    obtain ⟨N2, hN2⟩ := hzeta_conv n (z + 1)
    let N := max N1 N2
    have h1 := hN1 N (le_max_left _ _)
    have h2 := hN2 N (le_max_right _ _)
    have hfin := congrArg (PowerSeries.coeff n)
      (revCharpoly_eq_zetaSeries_neg_trace (dworkMatTrunc q c N))
    rw [coeff_zetaSeries] at hfin
    have hsplit : PowerSeries.coeff n (fredholmDet hq hD c hc) -
        zetaCoeff (fun m => -trDworkMat hq hD c hc m) n =
        (PowerSeries.coeff n (fredholmDet hq hD c hc) -
          PowerSeries.coeff n (revCharpoly (dworkMatTrunc q c N))) +
        -(zetaCoeff (fun m => -trDworkMat hq hD c hc m) n -
          zetaCoeff (fun m => -((dworkMatTrunc q c N) ^ (m + 1)).trace) n) := by
      rw [hfin]; ring
    have hle := (le_min h1 (by rwa [vpi_neg])).trans (vpi_add _ _)
    rw [← hsplit, hv] at hle
    have := WithTop.coe_le_coe.mp hle
    omega

end FredholmOperator

end
end DworkFredholm


namespace DworkFinal

noncomputable section

open scoped Classical
open DworkProof DworkPadic DworkSplitting DworkFredholm

/-! ## Section 6: Multivariate Splitting Function & Dwork's Trace Formula -/

section MultivariateSplitting

variable {p : ℕ} [hp : Fact p.Prime]
variable {L : Type*} [Field L] [CharP L p] [PerfectRing L p]

/-- Linear `π`-adic valuation growth bound on a multivariate coefficient array. -/
def LinBound {d : ℕ} (D : ℕ) (c : (Fin d → ℕ) → KExt p L) : Prop :=
  ∀ w : Fin d → ℕ, ((wgt w : ℤ) : WithTop ℤ) ≤
    match vpi (c w) with
    | ⊤ => ⊤
    | (z : ℤ) => (((D : ℤ) * z : ℤ) : WithTop ℤ)

lemma linBound_nonneg {d D : ℕ} (hD : 0 < D) {c : (Fin d → ℕ) → KExt p L} (hc : LinBound D c)
    (w : Fin d → ℕ) : (0 : WithTop ℤ) ≤ vpi (c w) := by
  have h := hc w
  cases hv : vpi (c w) with
  | top => exact le_top
  | coe z =>
    rw [hv] at h
    have hz := WithTop.coe_le_coe.mp h
    have hDpos : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
    have hw0 : (0 : ℤ) ≤ (wgt w : ℤ) := Nat.cast_nonneg _
    exact WithTop.coe_le_coe.mpr (by nlinarith)

lemma linBound_mono {d D₁ D₂ : ℕ} (hD1 : 0 < D₁) (hle : D₁ ≤ D₂)
    {c : (Fin d → ℕ) → KExt p L} (hc : LinBound D₁ c) : LinBound D₂ c := by
  intro w
  have h := hc w
  have hnn := linBound_nonneg hD1 hc w
  cases hv : vpi (c w) with
  | top => exact le_top
  | coe z =>
    rw [hv] at h hnn
    have hz := WithTop.coe_le_coe.mp h
    have hz0 : 0 ≤ z := WithTop.coe_le_coe.mp hnn
    have hD : (D₁ : ℤ) ≤ (D₂ : ℤ) := by exact_mod_cast hle
    exact WithTop.coe_le_coe.mpr (by nlinarith)

/-- Coordinatewise box `{u : Fin d → ℕ | ∀ i, u i ≤ w i}`. -/
def mvBox {d : ℕ} (w : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun i : Fin d => Finset.range (w i + 1))

lemma mem_mvBox {d : ℕ} {w u : Fin d → ℕ} : u ∈ mvBox w ↔ ∀ i : Fin d, u i ≤ w i := by
  simp [mvBox, Fintype.mem_piFinset]

/-- Identity array `1` for multivariate Cauchy convolution. -/
def mvOne {d : ℕ} : (Fin d → ℕ) → KExt p L :=
  fun w => if w = 0 then 1 else 0

/-- Multivariate Cauchy product of coefficient arrays. -/
def mvMul {d : ℕ} (a b : (Fin d → ℕ) → KExt p L) : (Fin d → ℕ) → KExt p L :=
  fun w => ∑ u ∈ mvBox w, a u * b (fun i => w i - u i)

/-- Product of a list of multivariate coefficient arrays. -/
def mvProd {d : ℕ} (l : List ((Fin d → ℕ) → KExt p L)) : (Fin d → ℕ) → KExt p L :=
  l.foldr mvMul mvOne

/-- Power shift `c(T^M)` on coefficient arrays. -/
def powShift {d : ℕ} (M : ℕ) (c : (Fin d → ℕ) → KExt p L) : (Fin d → ℕ) → KExt p L :=
  fun w => if ∀ i : Fin d, M ∣ w i then c (fun i => w i / M) else 0

/-- Iterated power-shifted product `∏_{r = 0}^m c(T^{q^r})`. -/
def mvPowProd {d : ℕ} (q : ℕ) (c : (Fin d → ℕ) → KExt p L) : ℕ → (Fin d → ℕ) → KExt p L
  | 0 => c
  | m + 1 => mvMul (mvPowProd q c m) (powShift (q ^ (m + 1)) c)

lemma linBound_mvOne {d D : ℕ} : LinBound (p := p) (L := L) (d := d) D mvOne := by
  intro w
  unfold mvOne
  split_ifs with hw
  · subst hw
    simp [wgt, vpi_one]
  · simp [vpi_zero]

lemma linBound_mvMul {d D : ℕ} (hD : 0 < D) {a b : (Fin d → ℕ) → KExt p L}
    (ha : LinBound D a) (hb : LinBound D b) : LinBound D (mvMul a b) := by
  intro w
  unfold mvMul
  have hDZpos : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
  let zmin : ℤ := ((wgt w : ℤ) + (D : ℤ) - 1) / (D : ℤ)
  have hzmin_ge : (wgt w : ℤ) ≤ (D : ℤ) * zmin := by
    have hdiv := Int.mul_ediv_add_emod ((wgt w : ℤ) + (D : ℤ) - 1) (D : ℤ)
    have hrem : ((wgt w : ℤ) + (D : ℤ) - 1) % (D : ℤ) < (D : ℤ) := Int.emod_lt_of_pos _ hDZpos
    dsimp only [zmin]; linarith
  have hzmin_le : ∀ z : ℤ, (wgt w : ℤ) ≤ (D : ℤ) * z → zmin ≤ z := by
    intro z hz
    dsimp only [zmin]
    have := Int.ediv_lt_of_lt_mul hDZpos
      (by linarith : (wgt w : ℤ) + (D : ℤ) - 1 < (z + 1) * (D : ℤ))
    omega
  have hsum_z : (zmin : WithTop ℤ) ≤ vpi (∑ u ∈ mvBox w, a u * b (fun i => w i - u i)) := by
    apply vpi_finset_sum_ge
    intro u hu
    have hle : ∀ i, u i ≤ w i := mem_mvBox.mp hu
    have hwgt : wgt u + wgt (fun i => w i - u i) = wgt w := by
      unfold wgt
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; exact Nat.add_sub_of_le (hle i)
    have h1 := ha u
    have h2 := hb (fun i => w i - u i)
    rw [vpi_mul]
    cases hv1 : vpi (a u) with
    | top => simp
    | coe z1 =>
    cases hv2 : vpi (b (fun i => w i - u i)) with
    | top => simp
    | coe z2 =>
      rw [hv1] at h1; rw [hv2] at h2
      rw [← WithTop.coe_add]
      have hz1 := WithTop.coe_le_coe.mp h1
      have hz2 := WithTop.coe_le_coe.mp h2
      apply WithTop.coe_le_coe.mpr
      apply hzmin_le
      have hwZ : (wgt u : ℤ) + (wgt (fun i => w i - u i) : ℤ) = (wgt w : ℤ) := by
        exact_mod_cast hwgt
      linarith
  cases hvs : vpi (∑ u ∈ mvBox w, a u * b (fun i => w i - u i)) with
  | top => exact le_top
  | coe z =>
    rw [hvs] at hsum_z
    have hz := WithTop.coe_le_coe.mp hsum_z
    exact WithTop.coe_le_coe.mpr (by nlinarith)

lemma linBound_mvProd {d D : ℕ} (hD : 0 < D) (l : List ((Fin d → ℕ) → KExt p L))
    (hl : ∀ f ∈ l, LinBound D f) : LinBound D (mvProd l) := by
  induction l with
  | nil => simpa [mvProd] using linBound_mvOne
  | cons f l ih =>
    simp only [mvProd, List.foldr_cons]
    exact linBound_mvMul hD (hl f List.mem_cons_self)
      (ih (fun g hg => hl g (List.mem_cons_of_mem f hg)))

lemma linBound_powShift {d D M : ℕ} (_hM : 0 < M) {c : (Fin d → ℕ) → KExt p L}
    (hc : LinBound D c) : LinBound (D * M) (powShift M c) := by
  intro w
  unfold powShift
  split_ifs with hdiv
  · have h1 := hc (fun i => w i / M)
    cases hv : vpi (c (fun i => w i / M)) with
    | top => exact le_top
    | coe z =>
      rw [hv] at h1
      have hz := WithTop.coe_le_coe.mp h1
      have hwgt : wgt w = M * wgt (fun i => w i / M) := by
        unfold wgt
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; exact (Nat.mul_div_cancel' (hdiv i)).symm
      have hwZ : (wgt w : ℤ) = (M : ℤ) * (wgt (fun i => w i / M) : ℤ) := by exact_mod_cast hwgt
      have hM0 : (0 : ℤ) ≤ (M : ℤ) := Nat.cast_nonneg M
      apply WithTop.coe_le_coe.mpr
      push_cast
      nlinarith
  · simp [vpi_zero]

lemma linBound_mvPowProd {d D q : ℕ} (hq : 1 ≤ q) (hD : 0 < D)
    {c : (Fin d → ℕ) → KExt p L} (hc : LinBound D c) (m : ℕ) :
    LinBound (D * q ^ m) (mvPowProd q c m) := by
  induction m with
  | zero => simpa [mvPowProd] using hc
  | succ m ih =>
    simp only [mvPowProd]
    have hD1 : 0 < D * q ^ m := Nat.mul_pos hD (pow_pos (by omega) m)
    have hle : D * q ^ m ≤ D * q ^ (m + 1) :=
      Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by omega) (Nat.le_succ m))
    exact linBound_mvMul (Nat.mul_pos hD (pow_pos (by omega) (m + 1)))
      (linBound_mono hD1 hle ih)
      (linBound_powShift (pow_pos (by omega) (m + 1)) hc)

/-- Diagonal 1-variable power series `∑_{s ≥ 0} (∑_{wgt w = s} c w * ∏ (t i)^{w i}) T^s`. -/
def diagSeries {d : ℕ} (c : (Fin d → ℕ) → KExt p L) (t : Fin d → KExt p L) :
    PowerSeries (KExt p L) :=
  PowerSeries.mk (fun s => ∑ w ∈ weightSphere d s, c w * ∏ i : Fin d, (t i) ^ (w i))

lemma diagSeries_mvOne {d : ℕ} (t : Fin d → KExt p L) :
    diagSeries (mvOne (p := p) (L := L) (d := d)) t = 1 := by
  ext s
  rw [diagSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  split_ifs with hs
  · subst hs
    have hsph : weightSphere d 0 = {0} := by
      ext w
      simp only [mem_weightSphere, Finset.mem_singleton, wgt]
      constructor
      · intro h0; funext i
        have h := Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ i)
        simpa using h
      · rintro rfl; simp
    rw [hsph, Finset.sum_singleton]
    simp [mvOne]
  · apply Finset.sum_eq_zero
    intro w hw
    have hw0 : w ≠ 0 := by
      intro h; subst h; simp [mem_weightSphere, wgt] at hw; exact hs hw.symm
    simp [mvOne, hw0]

lemma diagSeries_mvMul {d : ℕ} (a b : (Fin d → ℕ) → KExt p L) (t : Fin d → KExt p L) :
    diagSeries (mvMul a b) t = diagSeries a t * diagSeries b t := by
  ext s
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun k l =>
      PowerSeries.coeff k (diagSeries a t) * PowerSeries.coeff l (diagSeries b t))]
  simp only [diagSeries, PowerSeries.coeff_mk, mvMul]
  -- Expand both sides as sums over pairs (u, v) with wgt u + wgt v = s
  have hlhs : ∑ w ∈ weightSphere d s,
      (∑ u ∈ mvBox w, a u * b (fun i => w i - u i)) * ∏ i : Fin d, (t i) ^ (w i) =
      ∑ p ∈ (weightSphere d s).sigma (fun w => mvBox w),
        (a p.2 * ∏ i : Fin d, (t i) ^ (p.2 i)) *
        (b (fun i => p.1 i - p.2 i) * ∏ i : Fin d, (t i) ^ (p.1 i - p.2 i)) := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u hu
    have hle := mem_mvBox.mp hu
    have hprod : ∏ i : Fin d, (t i) ^ (w i) =
        (∏ i : Fin d, (t i) ^ (u i)) * (∏ i : Fin d, (t i) ^ (w i - u i)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro i _
      rw [← pow_add, Nat.add_sub_of_le (hle i)]
    rw [hprod]; ring
  have hrhs : ∑ k ∈ Finset.range (s + 1),
      (∑ u ∈ weightSphere d k, a u * ∏ i : Fin d, (t i) ^ (u i)) *
      (∑ v ∈ weightSphere d (s - k), b v * ∏ i : Fin d, (t i) ^ (v i)) =
      ∑ q ∈ (Finset.range (s + 1)).sigma (fun k => weightSphere d k ×ˢ weightSphere d (s - k)),
        (a q.2.1 * ∏ i : Fin d, (t i) ^ (q.2.1 i)) *
        (b q.2.2 * ∏ i : Fin d, (t i) ^ (q.2.2 i)) := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_mul_sum, Finset.sum_product]
  rw [hlhs, hrhs]
  refine Finset.sum_bij
    (fun p _ => (⟨wgt p.2, (p.2, fun i => p.1 i - p.2 i)⟩ :
      Σ _ : ℕ, (Fin d → ℕ) × (Fin d → ℕ))) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, mem_weightSphere, mem_mvBox] at hp
    have hwgt : wgt p.2 + wgt (fun i => p.1 i - p.2 i) = s := by
      rw [← hp.1]; unfold wgt; rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; exact Nat.add_sub_of_le (hp.2 i)
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_weightSphere]
    refine ⟨by omega, trivial, by omega⟩
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_sigma, mem_mvBox] at hp1 hp2
    have h2 : p1.2 = p2.2 := by
      have := congrArg (fun x : Σ _ : ℕ, (Fin d → ℕ) × (Fin d → ℕ) => x.2.1) heq
      exact this
    have hdiff : (fun i => p1.1 i - p1.2 i) = (fun i => p2.1 i - p2.2 i) := by
      have := congrArg (fun x : Σ _ : ℕ, (Fin d → ℕ) × (Fin d → ℕ) => x.2.2) heq
      exact this
    have h1 : p1.1 = p2.1 := by
      funext i
      have hd := congrFun hdiff i
      have h2i := congrFun h2 i
      have hle1 := hp1.2 i; have hle2 := hp2.2 i
      omega
    exact Sigma.ext h1 (heq_of_eq h2)
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_weightSphere] at hq
    obtain ⟨hk, hu, hv⟩ := hq
    let w : Fin d → ℕ := fun i => q.2.1 i + q.2.2 i
    refine ⟨⟨w, q.2.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, mem_weightSphere, mem_mvBox]
      refine ⟨?_, fun i => Nat.le_add_right _ _⟩
      unfold wgt; simp only [w, Finset.sum_add_distrib]
      change wgt q.2.1 + wgt q.2.2 = s
      omega
    · refine Sigma.ext hu ?_
      apply heq_of_eq
      refine Prod.ext rfl ?_
      funext i; dsimp [w]; omega
  · intro _ _; rfl

lemma diagSeries_mvProd {d : ℕ} (l : List ((Fin d → ℕ) → KExt p L)) (t : Fin d → KExt p L) :
    diagSeries (mvProd l) t = (l.map (fun f => diagSeries f t)).prod := by
  induction l with
  | nil => simpa [mvProd] using diagSeries_mvOne t
  | cons f l ih =>
    simp only [mvProd, List.foldr_cons, List.map_cons, List.prod_cons]
    rw [diagSeries_mvMul, ← ih]; rfl

lemma vpi_finset_prod_nonneg {ι : Type*} (S : Finset ι) (f : ι → KExt p L)
    (hf : ∀ i ∈ S, (0 : WithTop ℤ) ≤ vpi (f i)) :
    (0 : WithTop ℤ) ≤ vpi (∏ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simp [vpi_one]
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, vpi_mul]
    have h1 := hf a (Finset.mem_insert_self a S)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd := add_le_add h1 h2
    rwa [add_zero] at hadd

lemma vpi_pow_nonneg {x : KExt p L} (hx : (0 : WithTop ℤ) ≤ vpi x) (n : ℕ) :
    (0 : WithTop ℤ) ≤ vpi (x ^ n) := by
  rw [vpi_pow]
  cases hv : vpi x with
  | top => cases n <;> simp
  | coe z =>
    rw [hv] at hx
    have hz : 0 ≤ z := WithTop.coe_le_coe.mp hx
    exact WithTop.coe_le_coe.mpr (mul_nonneg (Nat.cast_nonneg n) hz)

lemma diagSeries_conv {d D : ℕ} (hD : 0 < D) {c : (Fin d → ℕ) → KExt p L}
    (hc : LinBound D c) {t : Fin d → KExt p L} (ht : ∀ i, (0 : WithTop ℤ) ≤ vpi (t i)) :
    ∀ B : ℤ, ∃ M : ℕ, ∀ s ≥ M, (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff s (diagSeries c t)) := by
  apply conv_of_linear_val hD
  intro s
  rw [diagSeries, PowerSeries.coeff_mk]
  have hDZpos : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
  let zmin : ℤ := ((s : ℤ) + (D : ℤ) - 1) / (D : ℤ)
  have hzmin_ge : (s : ℤ) ≤ (D : ℤ) * zmin := by
    have hdiv := Int.mul_ediv_add_emod ((s : ℤ) + (D : ℤ) - 1) (D : ℤ)
    have hrem : ((s : ℤ) + (D : ℤ) - 1) % (D : ℤ) < (D : ℤ) := Int.emod_lt_of_pos _ hDZpos
    dsimp only [zmin]; linarith
  have hzmin_le : ∀ z : ℤ, (s : ℤ) ≤ (D : ℤ) * z → zmin ≤ z := by
    intro z hz
    dsimp only [zmin]
    have := Int.ediv_lt_of_lt_mul hDZpos
      (by linarith : (s : ℤ) + (D : ℤ) - 1 < (z + 1) * (D : ℤ))
    omega
  have hsum_z : (zmin : WithTop ℤ) ≤
      vpi (∑ w ∈ weightSphere d s, c w * ∏ i : Fin d, (t i) ^ (w i)) := by
    apply vpi_finset_sum_ge
    intro w hw
    have hws : wgt w = s := mem_weightSphere.mp hw
    have h1 := hc w
    rw [hws] at h1
    have h2 : (0 : WithTop ℤ) ≤ vpi (∏ i : Fin d, (t i) ^ (w i)) :=
      vpi_finset_prod_nonneg Finset.univ _ (fun i _ => vpi_pow_nonneg (ht i) (w i))
    rw [vpi_mul]
    cases hv1 : vpi (c w) with
    | top => simp
    | coe z1 =>
    cases hv2 : vpi (∏ i : Fin d, (t i) ^ (w i)) with
    | top => simp
    | coe z2 =>
      rw [hv1] at h1; rw [hv2] at h2
      rw [← WithTop.coe_add]
      have hz1 := WithTop.coe_le_coe.mp h1
      have hz2 : 0 ≤ z2 := WithTop.coe_le_coe.mp h2
      apply WithTop.coe_le_coe.mpr
      apply hzmin_le
      nlinarith
  cases hvs : vpi (∑ w ∈ weightSphere d s, c w * ∏ i : Fin d, (t i) ^ (w i)) with
  | top => exact le_top
  | coe z =>
    rw [hvs] at hsum_z
    have hz := WithTop.coe_le_coe.mp hsum_z
    exact WithTop.coe_le_coe.mpr (by nlinarith)

lemma evalAtOne_diagSeries_mvProd {d D : ℕ} (hD : 0 < D)
    (l : List ((Fin d → ℕ) → KExt p L)) (hl : ∀ f ∈ l, LinBound D f)
    {t : Fin d → KExt p L} (ht : ∀ i, (0 : WithTop ℤ) ≤ vpi (t i)) :
    evalAtOne (diagSeries (mvProd l) t) (diagSeries_conv hD (linBound_mvProd hD l hl) ht) =
      (l.pmap (fun f hf => evalAtOne (diagSeries f t) (diagSeries_conv hD hf ht)) hl).prod := by
  induction l with
  | nil =>
    simp only [List.pmap, List.prod_nil]
    have h1 : diagSeries (mvProd ([] : List ((Fin d → ℕ) → KExt p L))) t = 1 := by
      simpa [mvProd] using diagSeries_mvOne (p := p) (L := L) t
    rw [evalAtOne_congr h1 _ (by
      intro B; refine ⟨1, fun n hn => ?_⟩
      rw [PowerSeries.coeff_one, if_neg (by omega), vpi_zero]; exact le_top)]
    exact evalAtOne_one
  | cons f l ih =>
    simp only [List.pmap, List.prod_cons]
    have hmul : diagSeries (mvProd (f :: l)) t = diagSeries f t * diagSeries (mvProd l) t := by
      simp only [mvProd, List.foldr_cons]; exact diagSeries_mvMul f (mvProd l) t
    have hconv1 := diagSeries_conv hD (hl f List.mem_cons_self) ht
    have hconv2 := diagSeries_conv hD
      (linBound_mvProd hD l (fun g hg => hl g (List.mem_cons_of_mem f hg))) ht
    rw [evalAtOne_congr hmul _ (series_conv_mul hconv1 hconv2),
      evalAtOne_mul hconv1 hconv2, ih (fun g hg => hl g (List.mem_cons_of_mem f hg))]

lemma ksum_congr {s t : ℕ → KExt p L} (h : ∀ n, s n = t n)
    (hs : ∀ B : ℤ, ∃ M : ℕ, ∀ m ≥ M, (B : WithTop ℤ) ≤ vpi (s m))
    (ht : ∀ B : ℤ, ∃ M : ℕ, ∀ m ≥ M, (B : WithTop ℤ) ≤ vpi (t m)) :
    ksum s hs = ksum t ht := by
  have heq : s = t := funext h
  subst heq
  rfl

lemma evalAtOne_mk (s : ℕ → KExt p L)
    (hs : ∀ B : ℤ, ∃ M : ℕ, ∀ m ≥ M, (B : WithTop ℤ) ≤ vpi (s m))
    (hs' : ∀ B : ℤ, ∃ M : ℕ, ∀ m ≥ M,
      (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff m (PowerSeries.mk s))) :
    evalAtOne (PowerSeries.mk s) hs' = ksum s hs :=
  ksum_congr (fun n => PowerSeries.coeff_mk n s) hs' hs

lemma vpi_nat_nonneg (n : ℕ) : (0 : WithTop ℤ) ≤ vpi (p := p) (k := L) (n : KExt p L) := by
  have h : (n : KExt p L) = ofW (p := p) (k := L) (n : WittVector p L) :=
    (map_natCast (ofW (p := p) (k := L)) n).symm
  rw [h]; exact vpi_ofW_nonneg _

/-- Re-indexing `evalAtOne` when `coeff n f = if M ∣ n then coeff (n / M) g else 0`. -/
lemma evalAtOne_dilate {M : ℕ} (hM : 0 < M) {f g : PowerSeries (KExt p L)}
    (hfg : ∀ n : ℕ, PowerSeries.coeff n f = if M ∣ n then PowerSeries.coeff (n / M) g else 0)
    (hf : ∀ B : ℤ, ∃ N : ℕ, ∀ n ≥ N, (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n f))
    (hg : ∀ B : ℤ, ∃ N : ℕ, ∀ n ≥ N, (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n g)) :
    evalAtOne f hf = evalAtOne g hg := by
  unfold evalAtOne
  apply ksum_unique
  intro C
  obtain ⟨N, hN⟩ := ksum_spec (fun m => PowerSeries.coeff m g) hg C
  refine ⟨M * N, fun K hK => ?_⟩
  have hpart : ∑ n ∈ Finset.range K, PowerSeries.coeff n f =
      ∑ m ∈ Finset.range ((K + M - 1) / M), PowerSeries.coeff m g := by
    simp_rw [hfg]
    rw [← Finset.sum_filter]
    have hbij : (Finset.range K).filter (fun n => M ∣ n) =
        (Finset.range ((K + M - 1) / M)).image (fun m => M * m) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hnK, ⟨m, rfl⟩⟩
        refine ⟨m, ?_, rfl⟩
        have hdiv_lt : (m + 1) * M ≤ K + M - 1 := by
          have h1 : M * m = m * M := mul_comm M m
          zify [show 1 ≤ K + M by omega]; nlinarith
        have hle_div : m + 1 ≤ (K + M - 1) / M := (Nat.le_div_iff_mul_le hM).mpr hdiv_lt
        omega
      · rintro ⟨m, hm, rfl⟩
        refine ⟨?_, ⟨m, rfl⟩⟩
        have h1 : (m + 1) * M ≤ ((K + M - 1) / M) * M := Nat.mul_le_mul_right M hm
        have h2 : ((K + M - 1) / M) * M ≤ K + M - 1 := Nat.div_mul_le_self _ _
        have h3 : M * m = m * M := mul_comm M m
        zify [show 1 ≤ K + M by omega] at h1 h2 ⊢; nlinarith
    rw [hbij, Finset.sum_image (fun u _ v _ huv => Nat.eq_of_mul_eq_mul_left hM huv)]
    apply Finset.sum_congr rfl
    intro m _
    rw [Nat.mul_div_cancel_left m hM]
  rw [hpart]
  apply hN ((K + M - 1) / M)
  show N ≤ (K + M - 1) / M
  rw [Nat.le_div_iff_mul_le hM]
  have : M * N = N * M := mul_comm M N
  omega

lemma coeff_diagSeries_powShift {d M : ℕ} (hM : 0 < M)
    (c : (Fin d → ℕ) → KExt p L) (t : Fin d → KExt p L) (s : ℕ) :
    PowerSeries.coeff s (diagSeries (powShift M c) t) =
      if M ∣ s then PowerSeries.coeff (s / M) (diagSeries c (fun i => (t i) ^ M)) else 0 := by
  simp only [diagSeries, PowerSeries.coeff_mk, powShift]
  split_ifs with hMs
  · simp only [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun w _ => fun i => w i / M) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, mem_weightSphere] at hw
      rw [mem_weightSphere]
      have hmul : M * wgt (fun i => w i / M) = s := by
        rw [← hw.1]; unfold wgt; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; exact Nat.mul_div_cancel' (hw.2 i)
      exact Nat.eq_of_mul_eq_mul_left hM (hmul.trans (Nat.mul_div_cancel' hMs).symm)
    · intro w1 hw1 w2 hw2 heq
      have hd1 := (Finset.mem_filter.mp hw1).2
      have hd2 := (Finset.mem_filter.mp hw2).2
      funext i
      rw [← Nat.mul_div_cancel' (hd1 i), ← Nat.mul_div_cancel' (hd2 i), congrFun heq i]
    · intro u hu
      have hus : wgt u = s / M := mem_weightSphere.mp hu
      refine ⟨fun i => M * u i, ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_weightSphere]
        refine ⟨?_, fun i => dvd_mul_right M (u i)⟩
        unfold wgt; rw [← Finset.mul_sum]; change M * wgt u = s
        rw [hus, Nat.mul_div_cancel' hMs]
      · funext i; exact Nat.mul_div_cancel_left (u i) hM
    · intro w hw
      have hdiv := (Finset.mem_filter.mp hw).2
      congr 1
      apply Finset.prod_congr rfl; intro i _
      rw [← pow_mul, Nat.mul_div_cancel' (hdiv i)]
  · apply Finset.sum_eq_zero
    intro w hw
    have hndiv : ¬ (∀ i : Fin d, M ∣ w i) := by
      intro hall
      apply hMs
      rw [← mem_weightSphere.mp hw]
      exact Finset.dvd_sum (fun i _ => hall i)
    rw [if_neg hndiv, zero_mul]

lemma evalAtOne_diagSeries_powShift {d D M : ℕ} (hM : 0 < M) (hD : 0 < D)
    {c : (Fin d → ℕ) → KExt p L} (hc : LinBound D c)
    {t : Fin d → KExt p L} (ht : ∀ i, (0 : WithTop ℤ) ≤ vpi (t i)) :
    evalAtOne (diagSeries (powShift M c) t)
      (diagSeries_conv (Nat.mul_pos hD hM) (linBound_powShift hM hc) ht) =
    evalAtOne (diagSeries c (fun i => (t i) ^ M))
      (diagSeries_conv hD hc (fun i => vpi_pow_nonneg (ht i) M)) :=
  evalAtOne_dilate hM (coeff_diagSeries_powShift hM c t) _ _

lemma evalAtOne_diagSeries_mvPowProd {d D q : ℕ} (hq : 1 ≤ q) (hD : 0 < D)
    {c : (Fin d → ℕ) → KExt p L} (hc : LinBound D c)
    {t : Fin d → KExt p L} (ht : ∀ i, (0 : WithTop ℤ) ≤ vpi (t i)) (m : ℕ) :
    evalAtOne (diagSeries (mvPowProd q c m) t)
      (diagSeries_conv (Nat.mul_pos hD (pow_pos (by omega) m)) (linBound_mvPowProd hq hD hc m) ht) =
    ∏ r ∈ Finset.range (m + 1),
      evalAtOne (diagSeries c (fun i => (t i) ^ (q ^ r)))
        (diagSeries_conv hD hc (fun i => vpi_pow_nonneg (ht i) (q ^ r))) := by
  induction m with
  | zero =>
    rw [Finset.prod_range_one]
    simp only [mvPowProd, pow_zero, pow_one]
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih]
    have hmul : diagSeries (mvPowProd q c (m + 1)) t =
        diagSeries (mvPowProd q c m) t * diagSeries (powShift (q ^ (m + 1)) c) t := by
      simp only [mvPowProd]; exact diagSeries_mvMul _ _ t
    have hc1 := diagSeries_conv (Nat.mul_pos hD (pow_pos (by omega : 0 < q) m))
      (linBound_mvPowProd hq hD hc m) ht
    have hc2 := diagSeries_conv (Nat.mul_pos hD (pow_pos (by omega : 0 < q) (m + 1)))
      (linBound_powShift (pow_pos (by omega : 0 < q) (m + 1)) hc) ht
    rw [evalAtOne_congr hmul _ (series_conv_mul hc1 hc2), evalAtOne_mul hc1 hc2,
      evalAtOne_diagSeries_powShift (pow_pos (by omega : 0 < q) (m + 1)) hD hc ht]

/-- Single-monomial Dwork splitting factor for a monomial `coeff_u * T^u` with `u 0 = 1`. -/
def monomFactor {d : ℕ} (a : ℕ) (coeff_u : L) (u : Fin (d + 1) → ℕ)
    (w : Fin (d + 1) → ℕ) : KExt p L :=
  if w = fun i => w 0 * u i then
    PowerSeries.coeff (w 0)
      (PowerSeries.rescale (ofW (p := p) (k := L) (WittVector.teichmuller p coeff_u))
        (thetaA p L a))
  else 0

lemma linBound_monomFactor {d a G : ℕ} (ha : 1 ≤ a) (coeff_u : L)
    {u : Fin (d + 1) → ℕ} (huG : wgt u ≤ G) :
    LinBound (p * p ^ a * G) (monomFactor (p := p) (L := L) a coeff_u u) := by
  intro w
  unfold monomFactor
  split_ifs with hw
  · rw [PowerSeries.coeff_rescale, vpi_mul]
    have hlam : (0 : WithTop ℤ) ≤
        vpi ((ofW (p := p) (k := L) (WittVector.teichmuller p coeff_u)) ^ (w 0)) :=
      vpi_pow_nonneg (vpi_ofW_nonneg (WittVector.teichmuller p coeff_u)) (w 0)
    have hth := thetaA_coeff_val_ge (p := p) (k := L) ha (w 0)
    have hwgt : wgt w = w 0 * wgt u := by
      conv_lhs => rw [hw]
      unfold wgt; rw [← Finset.mul_sum]
    cases hv1 : vpi ((ofW (p := p) (k := L) (WittVector.teichmuller p coeff_u)) ^ (w 0)) with
    | top => simp
    | coe z1 =>
    cases hv2 : vpi (PowerSeries.coeff (w 0) (thetaA p L a)) with
    | top => simp
    | coe z2 =>
      rw [hv1] at hlam; rw [hv2] at hth
      rw [← WithTop.coe_add]
      have hz1 : 0 ≤ z1 := WithTop.coe_le_coe.mp hlam
      have hz2 := WithTop.coe_le_coe.mp hth
      have hpa : (0 : ℤ) < ((p * p ^ a : ℕ) : ℤ) := by
        have := hp.out.pos; positivity
      have hz2_nn : 0 ≤ z2 := by nlinarith
      have hle : wgt w ≤ w 0 * G := hwgt ▸ Nat.mul_le_mul_left (w 0) huG
      have hleZ : (wgt w : ℤ) ≤ (w 0 : ℤ) * (G : ℤ) := by exact_mod_cast hle
      have hG0 : (0 : ℤ) ≤ (G : ℤ) := Nat.cast_nonneg G
      have hpaZ : ((p * p ^ a * G : ℕ) : ℤ) = ((p * p ^ a : ℕ) : ℤ) * (G : ℤ) := by push_cast; ring
      apply WithTop.coe_le_coe.mpr
      rw [hpaZ]
      nlinarith
  · simp [vpi_zero]

lemma thetaA_rescale_conv {a : ℕ} (ha : 1 ≤ a) {lam : KExt p L} (hlam : (0 : WithTop ℤ) ≤ vpi lam) :
    ∀ B : ℤ, ∃ N : ℕ, ∀ n ≥ N,
      (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n (PowerSeries.rescale lam (thetaA p L a))) :=
  conv_of_linear_val (D := p * p ^ a) (by have := hp.out.pos; positivity) (fun n => by
    rw [PowerSeries.coeff_rescale, vpi_mul]
    have h1 := vpi_pow_nonneg hlam n
    have h2 := thetaA_coeff_val_ge (p := p) (k := L) ha n
    cases hv1 : vpi (lam ^ n) with
    | top => simp
    | coe z1 =>
    cases hv2 : vpi (PowerSeries.coeff n (thetaA p L a)) with
    | top => simp
    | coe z2 =>
      rw [hv1] at h1; rw [hv2] at h2; rw [← WithTop.coe_add]
      have hz1 : 0 ≤ z1 := WithTop.coe_le_coe.mp h1
      have hz2 := WithTop.coe_le_coe.mp h2
      exact WithTop.coe_le_coe.mpr (by nlinarith))

lemma evalAtOne_diagSeries_monomFactor {d a : ℕ} (coeff_u : L)
    {u : Fin (d + 1) → ℕ} (hu0 : u 0 = 1) (t : Fin (d + 1) → KExt p L)
    (hconv1 : ∀ B : ℤ, ∃ N : ℕ, ∀ s ≥ N,
      (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff s
        (diagSeries (monomFactor (p := p) (L := L) a coeff_u u) t)))
    (hconv2 : ∀ B : ℤ, ∃ N : ℕ, ∀ n ≥ N,
      (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n
        (PowerSeries.rescale
          (ofW (p := p) (k := L) (WittVector.teichmuller p coeff_u) *
            ∏ i : Fin (d + 1), (t i) ^ (u i))
          (thetaA p L a)))) :
    evalAtOne (diagSeries (monomFactor (p := p) (L := L) a coeff_u u) t) hconv1 =
    evalAtOne (PowerSeries.rescale
      (ofW (p := p) (k := L) (WittVector.teichmuller p coeff_u) *
        ∏ i : Fin (d + 1), (t i) ^ (u i))
      (thetaA p L a)) hconv2 := by
  have hwu_pos : 0 < wgt u := by
    have hle : u 0 ≤ wgt u := Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
    omega
  apply evalAtOne_dilate hwu_pos
  intro s
  simp only [diagSeries, PowerSeries.coeff_mk, monomFactor]
  split_ifs with hdiv
  · let n : ℕ := s / wgt u
    let w0 : Fin (d + 1) → ℕ := fun i => n * u i
    have hw0_mem : w0 ∈ weightSphere (d + 1) s := by
      rw [mem_weightSphere]; unfold wgt
      simp only [w0, ← Finset.mul_sum]; exact Nat.div_mul_cancel hdiv
    rw [Finset.sum_eq_single w0]
    · have hw00 : w0 0 = n := by simp [w0, hu0]
      have hcond : w0 = fun i => w0 0 * u i := by funext i; simp [w0, hw00]
      rw [if_pos hcond, hw00, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale]
      rw [mul_pow, ← Finset.prod_pow]
      have hprod : ∏ i : Fin (d + 1), (t i) ^ (w0 i) = ∏ i : Fin (d + 1), ((t i) ^ (u i)) ^ n := by
        apply Finset.prod_congr rfl; intro i _
        dsimp only [w0]; rw [mul_comm, pow_mul]
      rw [hprod]; ring
    · intro w hw hne
      have hcond : w ≠ fun i => w 0 * u i := by
        intro heq
        apply hne
        have hs : w 0 * wgt u = s := by
          rw [← mem_weightSphere.mp hw]
          unfold wgt
          conv_rhs => rw [heq]
          rw [← Finset.mul_sum]
        have hn : w 0 = n := by
          dsimp only [n]; rw [← hs, Nat.mul_div_cancel _ hwu_pos]
        funext i; rw [congrFun heq i, hn]
      rw [if_neg hcond, zero_mul]
    · intro hnot; exact (hnot hw0_mem).elim
  · apply Finset.sum_eq_zero
    intro w hw
    have hcond : w ≠ fun i => w 0 * u i := by
      intro heq
      apply hdiv
      rw [← mem_weightSphere.mp hw]; conv_rhs => rw [heq]
      unfold wgt; rw [← Finset.mul_sum]
      exact dvd_mul_left (wgt u) (w 0)
    rw [if_neg hcond, zero_mul]

/-- Finite sums commute with `ksum`. -/
lemma ksum_finset_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (s : ι → ℕ → KExt p L)
    (hs : ∀ i, ∀ B : ℤ, ∃ M : ℕ, ∀ m ≥ M, (B : WithTop ℤ) ≤ vpi (s i m))
    (hsum : ∀ B : ℤ, ∃ M : ℕ, ∀ m ≥ M, (B : WithTop ℤ) ≤ vpi (∑ i ∈ S, s i m)) :
    ksum (fun m => ∑ i ∈ S, s i m) hsum = ∑ i ∈ S, ksum (s i) (hs i) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [ksum_of_fin_supp (N := 0) (fun _ _ => rfl)]
    simp
  | @insert a S ha ih =>
    have hsumS : ∀ B : ℤ, ∃ M : ℕ, ∀ m ≥ M, (B : WithTop ℤ) ≤ vpi (∑ i ∈ S, s i m) := by
      intro B
      let M := S.sup (fun i => Classical.choose (hs i B))
      refine ⟨M, fun m hm => vpi_finset_sum_ge S _ _ (fun i hi => ?_)⟩
      exact Classical.choose_spec (hs i B) m
        ((Finset.le_sup (f := fun i => Classical.choose (hs i B)) hi).trans hm)
    have heq : (fun m => ∑ i ∈ insert a S, s i m) = (fun m => s a m + ∑ i ∈ S, s i m) := by
      funext m; exact Finset.sum_insert ha
    simp_rw [Finset.sum_insert ha]
    rw [← ih hsumS]
    exact ksum_add (hs a) hsumS (by simpa only [Finset.sum_insert ha] using hsum)

/-- `ofW` is injective on `WittVector p L`. -/
lemma ofW_injective : Function.Injective (ofW (p := p) (k := L)) := by
  have h1 : Function.Injective (ofK0 (p := p) (k := L)) := by
    intro x y hxy
    have h := congrArg (fun z => kCoords z ⟨0, by have := hp.out.two_le; omega⟩) hxy
    simpa [kCoords_ofK0] using h
  have h2 : Function.Injective (algebraMap (WittVector p L) (K0 p L)) :=
    IsFractionRing.injective (WittVector p L) (K0 p L)
  exact h1.comp h2

omit [CharP L p] [PerfectRing L p] in
lemma teichmuller_injective : Function.Injective (WittVector.teichmuller p (R := L)) := by
  intro x y hxy
  have h := congrArg (fun w : WittVector p L => w.coeff 0) hxy
  simpa [WittVector.teichmuller_coeff_zero] using h

/-- Multiplicative character orthogonality over `E \ {0}` where `E = {x : L | x^{p^s} = x}`. -/
lemma sum_teichmuller_pow_eq [IsAlgClosed L] {s : ℕ} (hs : 0 < s)
    (E : Finset L) (hE : ∀ x : L, x ∈ E ↔ x ^ (p ^ s) = x) (w : ℕ) :
    ∑ x ∈ E.erase 0, (ofW (p := p) (k := L) (WittVector.teichmuller p x)) ^ w =
      if (p ^ s - 1) ∣ w then (((p ^ s - 1 : ℕ) : KExt p L)) else 0 := by
  have hps_ge : 2 ≤ p ^ s := by
    calc 2 ≤ p := hp.out.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ s := Nat.pow_le_pow_right hp.out.pos hs
  have h0E : (0 : L) ∈ E := (hE 0).mpr (zero_pow (pow_ne_zero s hp.out.ne_zero))
  -- Compute E.card = p^s
  have hE_card : E.card = p ^ s := by
    let P : Polynomial L := Polynomial.X ^ (p ^ s) - Polynomial.X
    have hPne : P ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : Polynomial L => f.coeff (p ^ s)) h0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_zero, ↓reduceIte] at hc
      rw [if_neg (by omega), sub_zero] at hc
      exact one_ne_zero hc
    have hPdeg : P.natDegree = p ^ s := by
      have hlt : (Polynomial.X : Polynomial L).natDegree < (Polynomial.X ^ (p ^ s) : Polynomial L).natDegree := by
        simp only [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hPsep : P.Separable := by
      rw [Polynomial.separable_def]
      refine ⟨0, -1, ?_⟩
      have hder : Polynomial.derivative P = -1 := by
        dsimp only [P]
        rw [map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
        have hcast : Polynomial.C ((p ^ s : ℕ) : L) = 0 := by
          rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow (by omega), map_zero]
        rw [hcast, zero_mul, zero_sub]
      rw [hder]; ring
    have hE_eq : E = P.roots.toFinset := by
      ext x; rw [hE, Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
      simp [P, sub_eq_zero]
    rw [hE_eq, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hPsep),
      ← (IsAlgClosed.splits P).natDegree_eq_card_roots, hPdeg]
  have hEstar_card : (E.erase 0).card = p ^ s - 1 := by
    rw [Finset.card_erase_of_mem h0E, hE_card]
  have hpow_one : ∀ x ∈ E.erase 0, x ^ (p ^ s - 1) = 1 := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hxE : x ^ (p ^ s) = x := (hE x).mp (Finset.mem_erase.mp hx).2
    have h1 : x * x ^ (p ^ s - 1) = x * 1 := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p ^ s), hxE, mul_one]
    exact mul_left_cancel₀ hx0 h1
  split_ifs with hdiv
  · obtain ⟨k, rfl⟩ := hdiv
    have hterm : ∀ x ∈ E.erase 0,
        (ofW (p := p) (k := L) (WittVector.teichmuller p x)) ^ ((p ^ s - 1) * k) = 1 := by
      intro x hx
      rw [← map_pow, ← map_pow, pow_mul, hpow_one x hx, one_pow, map_one, map_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, hEstar_card]
  · let r := w % (p ^ s - 1)
    have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun h0 => hdiv (Nat.dvd_of_mod_eq_zero h0))
    have hr_lt : r < p ^ s - 1 := Nat.mod_lt w (by omega)
    let Q : Polynomial L := Polynomial.X ^ r - 1
    have hQne : Q ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : Polynomial L => f.coeff r) h0
      simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
        Polynomial.coeff_zero, ↓reduceIte, if_neg hr_pos.ne', sub_zero] at hc
      exact one_ne_zero hc
    have hQdeg : Q.natDegree ≤ r := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le r) ?_)
      simp
    have hQroots : Q.roots.toFinset.card < (E.erase 0).card := by
      calc Q.roots.toFinset.card
          ≤ Q.roots.card := Multiset.toFinset_card_le _
        _ ≤ Q.natDegree := Polynomial.card_roots' Q
        _ ≤ r := hQdeg
        _ < p ^ s - 1 := hr_lt
        _ = (E.erase 0).card := hEstar_card.symm
    obtain ⟨x0, hx0E, hx0not⟩ := Finset.exists_mem_notMem_of_card_lt_card hQroots
    have hx0_ne0 : x0 ≠ 0 := (Finset.mem_erase.mp hx0E).1
    have hx0_r : x0 ^ r ≠ 1 := by
      intro h1
      apply hx0not
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot.def]
      simp [Q, h1]
    have hx0_w : x0 ^ w ≠ 1 := by
      have hdm : w = (p ^ s - 1) * (w / (p ^ s - 1)) + r := (Nat.div_add_mod w (p ^ s - 1)).symm
      rw [hdm, pow_add, pow_mul, hpow_one x0 hx0E, one_pow, one_mul]
      exact hx0_r
    have htx0_ne1 : (ofW (p := p) (k := L) (WittVector.teichmuller p x0)) ^ w ≠ 1 := by
      rw [← map_pow, ← map_pow]
      intro h1
      have h2 : ofW (p := p) (k := L) (WittVector.teichmuller p (x0 ^ w)) =
          ofW (p := p) (k := L) (WittVector.teichmuller p (1 : L)) := by
        simpa [map_one] using h1
      exact hx0_w (teichmuller_injective (ofW_injective h2))
    -- Multiplication by x0 permutes E.erase 0
    have hshift : (ofW (p := p) (k := L) (WittVector.teichmuller p x0)) ^ w *
        (∑ x ∈ E.erase 0, (ofW (p := p) (k := L) (WittVector.teichmuller p x)) ^ w) =
        ∑ x ∈ E.erase 0, (ofW (p := p) (k := L) (WittVector.teichmuller p x)) ^ w := by
      rw [Finset.mul_sum]
      have hterm : ∀ x ∈ E.erase 0,
          (ofW (p := p) (k := L) (WittVector.teichmuller p x0)) ^ w *
            (ofW (p := p) (k := L) (WittVector.teichmuller p x)) ^ w =
          (ofW (p := p) (k := L) (WittVector.teichmuller p (x0 * x))) ^ w := by
        intro x _
        rw [← mul_pow, ← map_mul, ← map_mul]
      rw [Finset.sum_congr rfl hterm]
      refine Finset.sum_bij (fun x _ => x0 * x) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_erase] at hx ⊢
        refine ⟨mul_ne_zero hx0_ne0 hx.1, ?_⟩
        rw [hE, mul_pow, (hE x0).mp (Finset.mem_erase.mp hx0E).2, (hE x).mp hx.2]
      · intro x1 _ x2 _ heq; exact mul_left_cancel₀ hx0_ne0 heq
      · intro y hy
        rw [Finset.mem_erase] at hy
        refine ⟨x0⁻¹ * y, ?_, by field_simp⟩
        rw [Finset.mem_erase]
        refine ⟨mul_ne_zero (inv_ne_zero hx0_ne0) hy.1, ?_⟩
        rw [hE, mul_pow, inv_pow, (hE x0).mp (Finset.mem_erase.mp hx0E).2, (hE y).mp hy.2]
      · intro _ _; rfl
    have hmul0 : ((ofW (p := p) (k := L) (WittVector.teichmuller p x0)) ^ w - 1) *
        (∑ x ∈ E.erase 0, (ofW (p := p) (k := L) (WittVector.teichmuller p x)) ^ w) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr htx0_ne1)

/-- Multivariate multiplicative character orthogonality over `(E \ {0})^d`. -/
lemma sum_torus_teichmuller_pow [IsAlgClosed L] {d s : ℕ} (hs : 0 < s)
    (E : Finset L) (hE : ∀ x : L, x ∈ E ↔ x ^ (p ^ s) = x) (w : Fin d → ℕ) :
    ∑ z ∈ Fintype.piFinset (fun _ : Fin d => E.erase 0),
      ∏ i : Fin d, (ofW (p := p) (k := L) (WittVector.teichmuller p (z i))) ^ (w i) =
      if ∀ i : Fin d, (p ^ s - 1) ∣ w i then (((p ^ s - 1 : ℕ) : KExt p L)) ^ d else 0 := by
  have hps :
      ∑ z ∈ Fintype.piFinset (fun _ : Fin d => E.erase 0),
        ∏ i : Fin d, (ofW (p := p) (k := L) (WittVector.teichmuller p (z i))) ^ (w i) =
      ∏ i : Fin d, ∑ x ∈ E.erase 0,
        (ofW (p := p) (k := L) (WittVector.teichmuller p x)) ^ (w i) :=
    (Finset.prod_univ_sum (t := fun _ : Fin d => E.erase 0)
      (f := fun (i : Fin d) (x : L) =>
        (ofW (p := p) (k := L) (WittVector.teichmuller p x)) ^ (w i))).symm
  rw [hps]
  simp_rw [sum_teichmuller_pow_eq hs E hE]
  split_ifs with hall
  · simp [hall]
  · push Not at hall
    obtain ⟨i0, hi0⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (if_neg hi0)

/-- Expansion of `mvPowProd q c m W` as a sum over tuples `w : Fin (m + 1) → Fin d → ℕ`. -/
lemma mvPowProd_apply {d q : ℕ} (hq : 1 ≤ q) (c : (Fin d → ℕ) → KExt p L) :
    ∀ (m : ℕ) (W : Fin d → ℕ),
      mvPowProd q c m W =
        ∑ w ∈ (Fintype.piFinset (fun _ : Fin (m + 1) => weightBall d (wgt W))).filter
            (fun w => ∀ i : Fin d, ∑ r : Fin (m + 1), q ^ r.val * w r i = W i),
          ∏ r : Fin (m + 1), c (w r) := by
  intro m
  induction m with
  | zero =>
    intro W
    simp only [mvPowProd]
    rw [Finset.sum_eq_single (fun _ : Fin 1 => W)]
    · simp
    · intro w hw hne
      have heq := (Finset.mem_filter.mp hw).2
      exfalso; apply hne
      funext r i
      have hr0 : r = 0 := Subsingleton.elim r 0
      subst hr0
      have hi := heq i
      simpa using hi
    · intro hnot
      exfalso; apply hnot
      simp only [Finset.mem_filter, Fintype.mem_piFinset, mem_weightBall]
      refine ⟨fun _ => le_rfl, fun i => by simp⟩
  | succ m ih =>
    intro W
    simp only [mvPowProd, mvMul, powShift]
    have hqpow : 0 < q ^ (m + 1) := pow_pos (by omega) (m + 1)
    simp_rw [ih]
    -- Rewrite each inner sum * (if q^(m+1) ∣ W - U then c((W-U)/q^(m+1)) else 0)
    have hlhs :
        ∑ U ∈ mvBox W,
          (∑ w ∈ (Fintype.piFinset (fun _ : Fin (m + 1) => weightBall d (wgt U))).filter
              (fun w => ∀ i : Fin d, ∑ r : Fin (m + 1), q ^ r.val * w r i = U i),
            ∏ r : Fin (m + 1), c (w r)) *
          (if ∀ i : Fin d, q ^ (m + 1) ∣ W i - U i then c (fun i => (W i - U i) / q ^ (m + 1)) else 0) =
        ∑ p ∈ ((mvBox W).filter (fun U => ∀ i : Fin d, q ^ (m + 1) ∣ W i - U i)).sigma
            (fun U => (Fintype.piFinset (fun _ : Fin (m + 1) => weightBall d (wgt U))).filter
              (fun w => ∀ i : Fin d, ∑ r : Fin (m + 1), q ^ r.val * w r i = U i)),
          (∏ r : Fin (m + 1), c (p.2 r)) * c (fun i => (W i - p.1 i) / q ^ (m + 1)) := by
      rw [Finset.sum_sigma]
      have hfilt : ∑ U ∈ mvBox W,
          (∑ w ∈ (Fintype.piFinset (fun _ : Fin (m + 1) => weightBall d (wgt U))).filter
              (fun w => ∀ i : Fin d, ∑ r : Fin (m + 1), q ^ r.val * w r i = U i),
            ∏ r : Fin (m + 1), c (w r)) *
          (if ∀ i : Fin d, q ^ (m + 1) ∣ W i - U i then c (fun i => (W i - U i) / q ^ (m + 1)) else 0) =
          ∑ U ∈ (mvBox W).filter (fun U => ∀ i : Fin d, q ^ (m + 1) ∣ W i - U i),
          (∑ w ∈ (Fintype.piFinset (fun _ : Fin (m + 1) => weightBall d (wgt U))).filter
              (fun w => ∀ i : Fin d, ∑ r : Fin (m + 1), q ^ r.val * w r i = U i),
            ∏ r : Fin (m + 1), c (w r)) *
          c (fun i => (W i - U i) / q ^ (m + 1)) := by
        simp only [mul_ite, mul_zero]
        rw [← Finset.sum_filter]
      rw [hfilt]
      apply Finset.sum_congr rfl; intro U _
      rw [Finset.sum_mul]
    rw [hlhs]
    refine Finset.sum_bij
      (fun p _ => Fin.snoc (α := fun _ => Fin d → ℕ) p.2 (fun i => (W i - p.1 i) / q ^ (m + 1)))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter, mem_mvBox, Fintype.mem_piFinset,
        mem_weightBall] at hp ⊢
      obtain ⟨⟨hUle, hUdiv⟩, ⟨hwball, hwsum⟩⟩ := hp
      have hUwgt : wgt p.1 ≤ wgt W := Finset.sum_le_sum (fun i _ => hUle i)
      refine ⟨fun r => ?_, fun i => ?_⟩
      · cases r using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last]
          unfold wgt
          calc ∑ i : Fin d, (W i - p.1 i) / q ^ (m + 1)
              ≤ ∑ i : Fin d, (W i - p.1 i) := Finset.sum_le_sum (fun i _ => Nat.div_le_self _ _)
            _ ≤ ∑ i : Fin d, W i := Finset.sum_le_sum (fun i _ => Nat.sub_le _ _)
        | cast r' =>
          simp only [Fin.snoc_castSucc]
          exact (hwball r').trans hUwgt
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]
        rw [hwsum i, Nat.mul_div_cancel' (hUdiv i), Nat.add_sub_of_le (hUle i)]
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_sigma, Finset.mem_filter, mem_mvBox] at hp1 hp2
      have h2 : p1.2 = p2.2 := by
        funext r
        have := congrFun heq r.castSucc
        simpa [Fin.snoc_castSucc] using this
      have h1 : p1.1 = p2.1 := by
        funext i
        rw [← hp1.2.2 i, ← hp2.2.2 i, h2]
      exact Sigma.ext h1 (heq_of_eq h2)
    · intro w hw
      simp only [Finset.mem_filter, Fintype.mem_piFinset, mem_weightBall] at hw
      obtain ⟨_, hwsum⟩ := hw
      let U : Fin d → ℕ := fun i => ∑ r : Fin (m + 1), q ^ r.val * w r.castSucc i
      let w_init : Fin (m + 1) → Fin d → ℕ := fun r => w r.castSucc
      have hWU : ∀ i, U i + q ^ (m + 1) * w (Fin.last (m + 1)) i = W i := by
        intro i
        have := hwsum i
        rw [Fin.sum_univ_castSucc] at this
        simpa [U] using this
      have hUle : ∀ i, U i ≤ W i := fun i => by have := hWU i; omega
      have hsub : ∀ i, W i - U i = q ^ (m + 1) * w (Fin.last (m + 1)) i := fun i => by
        have := hWU i; omega
      refine ⟨⟨U, w_init⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_filter, mem_mvBox, Fintype.mem_piFinset,
          mem_weightBall]
        refine ⟨⟨hUle, fun i => by rw [hsub i]; exact dvd_mul_right _ _⟩, ⟨fun r => ?_, fun i => rfl⟩⟩
        unfold wgt
        apply Finset.sum_le_sum; intro i _
        have h1 : w_init r i ≤ q ^ r.val * w_init r i :=
          Nat.le_mul_of_pos_left _ (pow_pos (by omega) r.val)
        have h2 : q ^ r.val * w_init r i ≤ U i :=
          Finset.single_le_sum (f := fun r' : Fin (m + 1) => q ^ r'.val * w r'.castSucc i)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
        exact h1.trans h2
      · funext r
        cases r using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last]
          funext i; rw [hsub i, Nat.mul_div_cancel_left _ hqpow]
        | cast r' =>
          simp only [Fin.snoc_castSucc]; rfl
    · intro p _
      symm
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Closed-walk bijection: `mvPowProd q c m ((q^{m+1}-1) • u0)` equals the sum of `walkProd q c m u`
over all closed walks `u` starting at `u 0 = u0` inside `weightBall d M` (for `M ≥ q^{m+1} * wgt u0`). -/
lemma mvPowProd_eq_walkSum {d q : ℕ} (hq : 2 ≤ q) (c : (Fin d → ℕ) → KExt p L)
    (m : ℕ) (u0 : Fin d → ℕ) {M : ℕ} (hM : q ^ (m + 1) * wgt u0 ≤ M) :
    mvPowProd q c m (fun i => (q ^ (m + 1) - 1) * u0 i) =
      ∑ u ∈ (Fintype.piFinset (fun _ : Fin (m + 1) => weightBall d M)).filter (fun u => u 0 = u0),
        walkProd q c m u := by
  let Q := q ^ (m + 1)
  have hQ_ge2 : 2 ≤ Q := by
    calc 2 ≤ q := hq
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (m + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos m)
  have hqpos : 0 < q := by omega
  let W : Fin d → ℕ := fun i => (Q - 1) * u0 i
  rw [mvPowProd_apply (by omega : 1 ≤ q) c m W]
  -- Filter RHS to valid walks (where ∀ r i, u r i ≤ q * u ((r+1)%(m+1)) i)
  let validWalks :=
    ((Fintype.piFinset (fun _ : Fin (m + 1) => weightBall d M)).filter (fun u => u 0 = u0)).filter
      (fun u => ∀ r : Fin (m + 1), ∀ i : Fin d,
        u r i ≤ q * u ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ i)
  have hrhs_filt :
      ∑ u ∈ (Fintype.piFinset (fun _ : Fin (m + 1) => weightBall d M)).filter (fun u => u 0 = u0),
        walkProd q c m u =
      ∑ u ∈ validWalks, walkProd q c m u := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro u hu hnot
    have hfail : ¬ ∀ r : Fin (m + 1), ∀ i : Fin d,
        u r i ≤ q * u ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ i :=
      fun h => hnot (Finset.mem_filter.mpr ⟨hu, h⟩)
    push Not at hfail
    obtain ⟨r0, i0, hi0⟩ := hfail
    unfold walkProd
    apply Finset.prod_eq_zero (Finset.mem_univ r0)
    unfold dworkMat
    rw [if_neg (fun hall => not_le.mpr hi0 (hall i0))]
  rw [hrhs_filt]
  symm
  -- Bijection from validWalks to w-tuples summing to W
  refine Finset.sum_bij
    (fun u _ => fun (r : Fin (m + 1)) (i : Fin d) =>
      q * u ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ i - u r i) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [validWalks, Finset.mem_filter, Fintype.mem_piFinset, mem_weightBall] at hu
    obtain ⟨⟨_, hu0⟩, hstep⟩ := hu
    have hsum_eq : ∀ i : Fin d,
        ∑ r : Fin (m + 1),
          q ^ r.val * (q * u ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ i - u r i) =
        W i := by
      intro i
      -- Prove in ℤ via telescoping
      suffices hZ : (∑ r : Fin (m + 1),
          ((q ^ r.val * (q * u ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ i - u r i) : ℕ) : ℤ)) =
          ((W i : ℕ) : ℤ) by
        exact_mod_cast hZ
      have hterm : ∀ r : Fin (m + 1),
          ((q ^ r.val * (q * u ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ i - u r i) : ℕ) : ℤ) =
          (q : ℤ) ^ (r.val + 1) * (u ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ i : ℤ) -
          (q : ℤ) ^ r.val * (u r i : ℤ) := by
        intro r
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (hstep r i), Nat.cast_mul]
        rw [pow_succ]; ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      rw [Fin.sum_univ_castSucc (f := fun r : Fin (m + 1) =>
        (q : ℤ) ^ (r.val + 1) * (u ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ i : ℤ))]
      rw [Fin.sum_univ_succ (f := fun r : Fin (m + 1) => (q : ℤ) ^ r.val * (u r i : ℤ))]
      have hmid : ∑ r : Fin m,
          (q : ℤ) ^ (r.castSucc.val + 1) *
            (u ⟨(r.castSucc.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ i : ℤ) =
          ∑ r : Fin m, (q : ℤ) ^ r.succ.val * (u r.succ i : ℤ) := by
        apply Finset.sum_congr rfl; intro r _
        have hmod : (⟨(r.castSucc.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = r.succ :=
          Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : r.val + 1 < m + 1)])
        rw [hmod]; simp
      have hlast : (⟨((Fin.last m).val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = 0 :=
        Fin.ext (by simp)
      rw [hmid, hlast, hu0]
      simp only [Fin.val_last, Fin.val_zero, pow_zero, one_mul]
      dsimp only [W, Q]
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q ^ (m + 1)), Nat.cast_pow, Nat.cast_one]
      ring
    simp only [Finset.mem_filter, Fintype.mem_piFinset, mem_weightBall]
    refine ⟨fun r => ?_, hsum_eq⟩
    unfold wgt
    apply Finset.sum_le_sum; intro i _
    have h1 : q * u ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ i - u r i ≤
        q ^ r.val * (q * u ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ i - u r i) :=
      Nat.le_mul_of_pos_left _ (pow_pos hqpos r.val)
    have h2 : q ^ r.val * (q * u ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ i - u r i) ≤ W i := by
      rw [← hsum_eq i]
      exact Finset.single_le_sum
        (f := fun t : Fin (m + 1) => q ^ t.val * (q * u ⟨(t.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ i - u t i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    exact h1.trans h2
  · intro u1 hu1 u2 hu2 heq
    simp only [validWalks, Finset.mem_filter] at hu1 hu2
    have hstep1 := hu1.2; have hstep2 := hu2.2
    have h01 := hu1.1.2; have h02 := hu2.1.2
    have hall : ∀ (k : ℕ) (hk : k < m + 1), u1 ⟨k, hk⟩ = u2 ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact h01.trans h02.symm
      | succ k ih =>
        intro hk
        have hk' : k < m + 1 := by omega
        have hprev := ih hk'
        funext i
        have hw := congrFun (congrFun heq ⟨k, hk'⟩) i
        have hmod : (⟨(k + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = ⟨k + 1, hk⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hk)
        dsimp only at hw
        rw [hmod] at hw
        have hs1 := hstep1 ⟨k, hk'⟩ i; rw [hmod] at hs1
        have hs2 := hstep2 ⟨k, hk'⟩ i; rw [hmod] at hs2
        have hp_i := congrFun hprev i
        have hmul : q * u1 ⟨k + 1, hk⟩ i = q * u2 ⟨k + 1, hk⟩ i := by omega
        exact Nat.eq_of_mul_eq_mul_left hqpos hmul
    funext ⟨k, hk⟩; exact hall k hk
  · intro w hw
    simp only [Finset.mem_filter, Fintype.mem_piFinset, mem_weightBall] at hw
    obtain ⟨_, hwsum⟩ := hw
    -- Reconstruct walk u directly: u r i = (u0 i + ∑_{t < r} q^t * w t i) / q^r
    let pref (r : ℕ) (i : Fin d) : ℕ :=
      u0 i + ∑ t ∈ (Finset.univ : Finset (Fin (m + 1))).filter (fun t => t.val < r), q ^ t.val * w t i
    have hsplit_pref : ∀ (r : ℕ) (hr : r ≤ m + 1) (i : Fin d),
        pref r i + ∑ t ∈ (Finset.univ : Finset (Fin (m + 1))).filter (fun t => r ≤ t.val),
          q ^ t.val * w t i = Q * u0 i := by
      intro r _ i
      dsimp only [pref]
      rw [add_assoc]
      have hnot : (Finset.univ : Finset (Fin (m + 1))).filter (fun t => ¬ t.val < r) =
          (Finset.univ : Finset (Fin (m + 1))).filter (fun t => r ≤ t.val) := by
        ext t; simp [not_lt]
      rw [← hnot, Finset.sum_filter_add_sum_filter_not, hwsum i]
      dsimp only [W]
      have h1 : u0 i + (Q - 1) * u0 i = Q * u0 i := by
        zify [show 1 ≤ Q by omega]; ring
      exact h1
    have hdiv_pref : ∀ (r : Fin (m + 1)) (i : Fin d), q ^ r.val ∣ pref r.val i := by
      intro r i
      have hsp := hsplit_pref r.val (by omega) i
      have hQdiv : q ^ r.val ∣ Q * u0 i :=
        dvd_mul_of_dvd_left (pow_dvd_pow q (by omega : r.val ≤ m + 1)) (u0 i)
      have htail : q ^ r.val ∣ ∑ t ∈ (Finset.univ : Finset (Fin (m + 1))).filter (fun t => r.val ≤ t.val),
          q ^ t.val * w t i := by
        apply Finset.dvd_sum; intro t ht
        exact dvd_mul_of_dvd_left (pow_dvd_pow q (Finset.mem_filter.mp ht).2) _
      exact (Nat.dvd_add_left htail).mp (hsp.symm ▸ hQdiv)
    let u : Fin (m + 1) → Fin d → ℕ := fun r i => pref r.val i / q ^ r.val
    have hmul_u : ∀ (r : Fin (m + 1)) (i : Fin d), q ^ r.val * u r i = pref r.val i :=
      fun r i => Nat.mul_div_cancel' (hdiv_pref r i)
    have hu0 : u 0 = u0 := by
      funext i
      simp only [u, pref, Fin.val_zero, pow_zero, Nat.div_one]
      have hzero : ∑ t ∈ (Finset.univ : Finset (Fin (m + 1))).filter (fun t => t.val < (0 : Fin (m + 1)).val),
          q ^ t.val * w t i = 0 :=
        Finset.sum_eq_zero (fun t ht => by have := (Finset.mem_filter.mp ht).2; simp at this)
      simp only [Fin.val_zero] at hzero
      rw [hzero, add_zero]
    have hstep_eq : ∀ (r : Fin (m + 1)) (i : Fin d),
        q * u ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ i = u r i + w r i := by
      intro r i
      by_cases hlt : r.val + 1 < m + 1
      · have hmod : (⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) =
            ⟨r.val + 1, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
        rw [hmod]
        apply Nat.eq_of_mul_eq_mul_left (pow_pos hqpos r.val)
        have hlhs : q ^ r.val * (q * u ⟨r.val + 1, hlt⟩ i) = pref (r.val + 1) i := by
          rw [← mul_assoc, ← pow_succ, hmul_u ⟨r.val + 1, hlt⟩ i]
        have hrhs : q ^ r.val * (u r i + w r i) = pref r.val i + q ^ r.val * w r i := by
          rw [mul_add, hmul_u r i]
        rw [hlhs, hrhs]
        dsimp only [pref]
        rw [add_assoc]; congr 1
        have hfilt : (Finset.univ : Finset (Fin (m + 1))).filter (fun t => t.val < r.val + 1) =
            insert r ((Finset.univ : Finset (Fin (m + 1))).filter (fun t => t.val < r.val)) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro ht
            rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
            · exact Or.inr h
            · exact Or.inl (Fin.ext h)
          · rintro (rfl | h) <;> omega
        rw [hfilt, Finset.sum_insert (by simp), add_comm]
      · have hrm : r.val = m := by omega
        have hmod : (⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = 0 :=
          Fin.ext (by simp [hrm])
        rw [hmod, hu0]
        apply Nat.eq_of_mul_eq_mul_left (pow_pos hqpos r.val)
        have hlhs : q ^ r.val * (q * u0 i) = Q * u0 i := by
          rw [← mul_assoc, ← pow_succ, hrm]
        have hrhs : q ^ r.val * (u r i + w r i) = pref r.val i + q ^ r.val * w r i := by
          rw [mul_add, hmul_u r i]
        rw [hlhs, hrhs, ← hsplit_pref r.val (by omega) i]
        congr 1
        have hsing : (Finset.univ : Finset (Fin (m + 1))).filter (fun t => r.val ≤ t.val) = {r} := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro ht; exact Fin.ext (by omega)
          · rintro rfl; exact le_rfl
        rw [hsing, Finset.sum_singleton]
    refine ⟨u, ?_, ?_⟩
    · simp only [validWalks, Finset.mem_filter, Fintype.mem_piFinset, mem_weightBall]
      refine ⟨⟨fun r => ?_, hu0⟩, fun r i => by rw [hstep_eq r i]; exact Nat.le_add_right _ _⟩
      have hle_i : ∀ i : Fin d, u r i ≤ Q * u0 i := fun i => by
        have h1 : u r i ≤ q ^ r.val * u r i := Nat.le_mul_of_pos_left _ (pow_pos hqpos r.val)
        have h2 : pref r.val i ≤ Q * u0 i := by
          have := hsplit_pref r.val (by omega) i; omega
        exact h1.trans (hmul_u r i ▸ h2)
      calc wgt (u r) ≤ ∑ i : Fin d, Q * u0 i := Finset.sum_le_sum (fun i _ => hle_i i)
        _ = Q * wgt u0 := by unfold wgt; rw [← Finset.mul_sum]
        _ ≤ M := hM
    · funext r i
      rw [hstep_eq r i, Nat.add_sub_cancel_left]
  · intro u hu
    have hstep := (Finset.mem_filter.mp hu).2
    unfold walkProd
    apply Finset.prod_congr rfl; intro r _
    unfold dworkMat
    rw [if_pos (hstep r)]

/-- Grouping equivalence: summing `mvPowProd q c m ((q^{m+1}-1) • u0)` by `wgt u0`
equals `trDworkMat` (which sums closed walks by total walk weight `∑ wgt (u r)`). -/
lemma ksum_mvPowProd_eq_trDworkMat {d q D : ℕ} (hq : 2 ≤ q) (hD : 0 < D)
    {c : (Fin d → ℕ) → KExt p L} (hc : LinBound D c) (m : ℕ)
    (hconv : ∀ B : ℤ, ∃ N : ℕ, ∀ s ≥ N,
      (B : WithTop ℤ) ≤
        vpi (∑ u0 ∈ weightSphere d s, mvPowProd q c m (fun i => (q ^ (m + 1) - 1) * u0 i))) :
    ksum (fun s => ∑ u0 ∈ weightSphere d s, mvPowProd q c m (fun i => (q ^ (m + 1) - 1) * u0 i)) hconv =
      trDworkMat hq hD c hc m := by
  apply ksum_unique
  intro C
  obtain ⟨N1, hN1⟩ := ksum_spec (fun W => trLayer q c m W) (trLayer_conv hq hD hc m) C
  let N2 : ℕ := D * (C.toNat + 1)
  refine ⟨max N1 N2, fun N hN => ?_⟩
  let Q := q ^ (m + 1)
  have hQpos : 0 < Q := pow_pos (by omega) (m + 1)
  let M : ℕ := Q * N
  -- Partial sum A_N = ∑_{wgt u0 < N} mvPowProd ... = ∑_{u ∈ ball M, wgt (u 0) < N} walkProd
  have hAN : ∑ s ∈ Finset.range N,
      ∑ u0 ∈ weightSphere d s, mvPowProd q c m (fun i => (Q - 1) * u0 i) =
      ∑ u ∈ (Fintype.piFinset (fun _ : Fin (m + 1) => weightBall d M)).filter (fun u => wgt (u 0) < N),
        walkProd q c m u := by
    have h1 : ∀ s ∈ Finset.range N,
        ∑ u0 ∈ weightSphere d s, mvPowProd q c m (fun i => (Q - 1) * u0 i) =
        ∑ u0 ∈ weightSphere d s,
          ∑ u ∈ (Fintype.piFinset (fun _ : Fin (m + 1) => weightBall d M)).filter (fun u => u 0 = u0),
            walkProd q c m u := by
      intro s hs
      apply Finset.sum_congr rfl; intro u0 hu0
      have hwu0 : wgt u0 = s := mem_weightSphere.mp hu0
      have hle : Q * wgt u0 ≤ M := by
        rw [hwu0]; exact Nat.mul_le_mul_left Q (le_of_lt (Finset.mem_range.mp hs))
      exact mvPowProd_eq_walkSum hq c m u0 hle
    rw [Finset.sum_congr rfl h1]
    have h2 : ∑ s ∈ Finset.range N, ∑ u0 ∈ weightSphere d s,
        ∑ u ∈ (Fintype.piFinset (fun _ : Fin (m + 1) => weightBall d M)).filter (fun u => u 0 = u0),
          walkProd q c m u =
        ∑ u0 ∈ (weightBall d N).filter (fun u0 => wgt u0 < N),
          ∑ u ∈ (Fintype.piFinset (fun _ : Fin (m + 1) => weightBall d M)).filter (fun u => u 0 = u0),
            walkProd q c m u := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := wgt) (t := Finset.range N)
        (fun u0 hu0 => Finset.mem_range.mpr (Finset.mem_filter.mp hu0).2)]
      apply Finset.sum_congr rfl; intro s hs
      congr 1; ext u0
      simp only [Finset.mem_filter, mem_weightBall, mem_weightSphere]
      have hs' := Finset.mem_range.mp hs
      constructor
      · intro h; refine ⟨⟨by omega, by omega⟩, h⟩
      · rintro ⟨⟨_, _⟩, h⟩; exact h
    rw [h2]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : Fin (m + 1) → Fin d → ℕ => u 0)
      (t := (weightBall d N).filter (fun u0 => wgt u0 < N))]
    · apply Finset.sum_congr rfl; intro u0 hu0
      congr 1; ext u
      simp only [Finset.mem_filter]
      have hu0lt := (Finset.mem_filter.mp hu0).2
      constructor
      · rintro ⟨hmem, heq⟩; exact ⟨⟨hmem, heq ▸ hu0lt⟩, heq⟩
      · rintro ⟨⟨hmem, _⟩, heq⟩; exact ⟨hmem, heq⟩
    · intro u hu
      simp only [Finset.mem_filter, mem_weightBall] at hu ⊢
      exact ⟨le_of_lt hu.2, hu.2⟩
  -- Partial sum B_N = ∑_{W < N} trLayer q c m W = ∑_{u ∈ ball M, ∑ wgt (u r) < N} walkProd
  have hBN : ∑ W ∈ Finset.range N, trLayer q c m W =
      ∑ u ∈ (Fintype.piFinset (fun _ : Fin (m + 1) => weightBall d M)).filter
          (fun u => ∑ r : Fin (m + 1), wgt (u r) < N),
        walkProd q c m u := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun u : Fin (m + 1) → Fin d → ℕ => ∑ r : Fin (m + 1), wgt (u r))
      (t := Finset.range N) (fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)]
    apply Finset.sum_congr rfl; intro W hW
    have hWN : W < N := Finset.mem_range.mp hW
    unfold trLayer
    congr 1; ext u
    simp only [Finset.mem_filter, Fintype.mem_piFinset, mem_weightBall]
    constructor
    · rintro ⟨_, hsum⟩
      refine ⟨⟨fun r => ?_, by omega⟩, hsum⟩
      have h1 : wgt (u r) ≤ W := hsum ▸
        Finset.single_le_sum (f := fun t : Fin (m + 1) => wgt (u t)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      have h2 : W ≤ M := (le_of_lt hWN).trans (Nat.le_mul_of_pos_left N hQpos)
      exact h1.trans h2
    · rintro ⟨⟨_, _⟩, hsum⟩
      refine ⟨fun r => ?_, hsum⟩
      exact hsum ▸
        Finset.single_le_sum (f := fun t : Fin (m + 1) => wgt (u t)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  -- Split trDworkMat - A_N = (trDworkMat - B_N) - (A_N - B_N)
  have hsplit : trDworkMat hq hD c hc m -
      ∑ s ∈ Finset.range N, ∑ u0 ∈ weightSphere d s, mvPowProd q c m (fun i => (Q - 1) * u0 i) =
      (trDworkMat hq hD c hc m - ∑ W ∈ Finset.range N, trLayer q c m W) +
      -(∑ s ∈ Finset.range N, ∑ u0 ∈ weightSphere d s, mvPowProd q c m (fun i => (Q - 1) * u0 i) -
        ∑ W ∈ Finset.range N, trLayer q c m W) := by ring
  rw [hsplit]
  refine (le_min ?_ ?_).trans (vpi_add _ _)
  · exact hN1 N (le_trans (le_max_left N1 N2) hN)
  · rw [vpi_neg, hAN, hBN]
    let S1 := (Fintype.piFinset (fun _ : Fin (m + 1) => weightBall d M)).filter
      (fun u => wgt (u 0) < N)
    let S2 := (Fintype.piFinset (fun _ : Fin (m + 1) => weightBall d M)).filter
      (fun u => ∑ r : Fin (m + 1), wgt (u r) < N)
    have hsub : S2 ⊆ S1 := by
      intro u hu
      simp only [S1, S2, Finset.mem_filter] at hu ⊢
      refine ⟨hu.1, lt_of_le_of_lt ?_ hu.2⟩
      exact Finset.single_le_sum (f := fun r : Fin (m + 1) => wgt (u r))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
    have hdiff : ∑ u ∈ S1, walkProd q c m u - ∑ u ∈ S2, walkProd q c m u =
        ∑ u ∈ S1 \ S2, walkProd q c m u :=
      sub_eq_iff_eq_add.mpr (Finset.sum_sdiff hsub).symm
    rw [hdiff]
    apply vpi_finset_sum_ge
    intro u hu
    have hnot : u ∉ S2 := (Finset.mem_sdiff.mp hu).2
    have hmem : u ∈ Fintype.piFinset (fun _ : Fin (m + 1) => weightBall d M) :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1
    have hgeN : N ≤ ∑ r : Fin (m + 1), wgt (u r) := by
      by_contra hlt
      exact hnot (Finset.mem_filter.mpr ⟨hmem, lt_of_not_ge hlt⟩)
    have hval := vpi_walkProd_ge hq hD hc m u
    cases hv : vpi (walkProd q c m u) with
    | top => exact le_top
    | coe z =>
      rw [hv] at hval
      have hz := WithTop.coe_le_coe.mp hval
      have hq1 : 1 ≤ q - 1 := by omega
      have h1 : N ≤ (q - 1) * ∑ r : Fin (m + 1), wgt (u r) :=
        hgeN.trans (Nat.le_mul_of_pos_left _ hq1)
      have hDpos : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
      have hNZ : (D : ℤ) * ((C.toNat : ℤ) + 1) ≤ (N : ℤ) := by
        have : N2 ≤ N := le_trans (le_max_right N1 N2) hN
        exact_mod_cast this
      have h1Z : (N : ℤ) ≤ (((q - 1) * ∑ r : Fin (m + 1), wgt (u r) : ℕ) : ℤ) := by
        exact_mod_cast h1
      have hC : C ≤ (C.toNat : ℤ) := Int.self_le_toNat C
      exact WithTop.coe_le_coe.mpr (by nlinarith)

end MultivariateSplitting

/-- Any algebraically closed field of prime characteristic `p` is perfect. -/
lemma perfectRing_of_isAlgClosed (L : Type*) [Field L] (p : ℕ) [Fact p.Prime]
    [CharP L p] [IsAlgClosed L] : PerfectRing L p := by
  refine ⟨⟨frobenius_inj L p, fun a => ?_⟩⟩
  let P : Polynomial L := Polynomial.X ^ p - Polynomial.C a
  have hdeg : P.degree ≠ 0 := by
    have hlt : (Polynomial.C a : Polynomial L).natDegree < (Polynomial.X ^ p : Polynomial L).natDegree := by
      simp [Nat.Prime.pos (Fact.out : p.Prime)]
    have hnd : P.natDegree = p := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0, Polynomial.natDegree_zero] at hnd; exact hp0 hnd.symm), hnd]
    exact Nat.cast_ne_zero.mpr hp0
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hdeg
  refine ⟨r, ?_⟩
  rw [Polynomial.IsRoot.def] at hr
  simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero] at hr
  simpa [frobenius_def] using hr

/-- Dwork's Trace Formula for the torus point count `torusCount f m`. -/
lemma dwork_trace_formula {F : Type} [Field F] [Fintype F]
    (p : ℕ) [Fact p.Prime] [CharP F p]
    [CharP (AlgebraicClosure F) p] [PerfectRing (AlgebraicClosure F) p]
    {k : ℕ} (f : MvPolynomial (Fin k) F) :
    let q := Fintype.card F
    have hq : 2 ≤ q := Fintype.one_lt_card
    ∃ (D : ℕ) (hD : 0 < D) (c : (Fin (k + 1) → ℕ) → KExt p (AlgebraicClosure F)) (hc : LinBound D c),
      ∀ m : ℕ,
        ((q ^ (m + 1) : ℕ) : KExt p (AlgebraicClosure F)) *
            (torusCount f m : KExt p (AlgebraicClosure F)) =
          ((q ^ (m + 1) - 1 : ℕ) : KExt p (AlgebraicClosure F)) ^ (k + 1) *
            (1 - trDworkMat hq hD c hc m) := by
  intro q hq
  let L := AlgebraicClosure F
  obtain ⟨aPNat, _, hq_eq⟩ := FiniteField.card F p
  let a : ℕ := aPNat
  have ha : 1 ≤ a := aPNat.pos
  have hqa : q = p ^ a := hq_eq
  have hadd_pow : ∀ (t : ℕ) (x y : L), (x + y) ^ (p ^ t) = x ^ (p ^ t) + y ^ (p ^ t) := by
    intro t
    induction t with
    | zero => intro x y; simp
    | succ t iht =>
      intro x y
      rw [pow_succ, pow_mul, pow_mul, pow_mul, iht]
      have h := map_add (frobenius L p) (x ^ (p ^ t)) (y ^ (p ^ t))
      simpa [frobenius_def] using h
  -- Build g = X 0 * rename Fin.succ f in k + 1 variables
  let g : MvPolynomial (Fin (k + 1)) F := MvPolynomial.X 0 * MvPolynomial.rename Fin.succ f
  have hg_supp0 : ∀ u ∈ g.support, u 0 = 1 := by
    intro u hu
    rw [MvPolynomial.mem_support_iff] at hu
    dsimp only [g] at hu
    rw [MvPolynomial.coeff_mul] at hu
    obtain ⟨x, hxmem, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    have hx1 : x.1 = Finsupp.single 0 1 := by
      have hne1 : MvPolynomial.coeff x.1 (MvPolynomial.X (0 : Fin (k + 1)) : MvPolynomial (Fin (k + 1)) F) ≠ 0 :=
        left_ne_zero_of_mul hxne
      rw [MvPolynomial.coeff_X] at hne1
      by_contra hne
      exact hne1 (if_neg (Ne.symm hne))
    have hx2 : x.2 0 = 0 := by
      have hne2 : MvPolynomial.coeff x.2 (MvPolynomial.rename Fin.succ f) ≠ 0 :=
        right_ne_zero_of_mul hxne
      by_contra hne0
      apply hne2
      apply MvPolynomial.coeff_rename_eq_zero
      intro d hd
      have h0 : (Finsupp.mapDomain Fin.succ d) 0 = 0 :=
        Finsupp.mapDomain_of_notMem_range d 0 (by rintro ⟨j, hj⟩; exact Fin.succ_ne_zero j hj)
      rw [hd] at h0
      exact (hne0 h0).elim
    have hadd : x.1 + x.2 = u := by simpa using hxmem
    have h0 := congrArg (fun m : Fin (k + 1) →₀ ℕ => m 0) hadd
    simp only [Finsupp.add_apply, hx1, Finsupp.single_eq_same, hx2, add_zero] at h0
    exact h0.symm
  -- Choose uniform weight bound G ≥ 1 and D = p * p^a * G > 0
  let G : ℕ := max 1 (g.support.sup (fun u => wgt (fun i => u i)))
  have hGpos : 0 < G := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have huG : ∀ u ∈ g.support, wgt (fun i => u i) ≤ G := fun u hu =>
    (Finset.le_sup (f := fun u : Fin (k + 1) →₀ ℕ => wgt (fun i => u i)) hu).trans (le_max_right _ _)
  let D : ℕ := p * p ^ a * G
  have hD : 0 < D := by
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    positivity
  -- Define c as the multivariate product of monomFactors over g.support.toList
  let fac (u : Fin (k + 1) →₀ ℕ) : (Fin (k + 1) → ℕ) → KExt p L :=
    monomFactor (p := p) (L := L) a (algebraMap F L (MvPolynomial.coeff u g)) (fun i => u i)
  let c : (Fin (k + 1) → ℕ) → KExt p L := mvProd (g.support.toList.map fac)
  have hfac_lb : ∀ u ∈ g.support, LinBound D (fac u) := fun u hu =>
    linBound_monomFactor ha _ (huG u hu)
  have hc : LinBound D c := by
    apply linBound_mvProd hD
    intro h hh
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hh
    exact hfac_lb u (Finset.mem_toList.mp hu)
  refine ⟨D, hD, c, hc, fun m => ?_⟩
  -- Fix m : ℕ; let s = a * (m + 1), Q = q^(m+1) = p^s
  let s : ℕ := a * (m + 1)
  have hs : 0 < s := Nat.mul_pos ha (Nat.succ_pos m)
  let Q : ℕ := q ^ (m + 1)
  have hQ_eq : Q = p ^ s := by dsimp only [Q, s]; rw [hqa, ← pow_mul]
  have hQ_ge2 : 2 ≤ Q := by
    calc 2 ≤ q := hq
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (m + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos m)
  -- Define E = {x : L | x^Q = x} as a Finset L
  let Rpoly : Polynomial F := Polynomial.X ^ Q - Polynomial.X
  let Ppoly : Polynomial L := Polynomial.X ^ Q - Polynomial.X
  have hPne : Ppoly ≠ 0 := by
    intro h0
    have hcQ := congrArg (fun f : Polynomial L => f.coeff Q) h0
    simp only [Ppoly, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_zero, ↓reduceIte, if_neg (by omega : 1 ≠ Q), sub_zero] at hcQ
    exact one_ne_zero hcQ
  let E : Finset L := Ppoly.roots.toFinset
  have hE : ∀ x : L, x ∈ E ↔ x ^ (p ^ s) = x := by
    intro x
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    simp [Ppoly, hQ_eq, sub_eq_zero]
  have hE_Q : ∀ x : L, x ∈ E ↔ x ^ Q = x := fun x => by rw [hE, ← hQ_eq]
  have h0E : (0 : L) ∈ E := (hE_Q 0).mpr (zero_pow (by omega))
  have hE_card : E.card = Q := by
    have hPdeg : Ppoly.natDegree = Q := by
      have hlt : (Polynomial.X : Polynomial L).natDegree < (Polynomial.X ^ Q : Polynomial L).natDegree := by
        simp only [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hPsep : Ppoly.Separable := by
      rw [Polynomial.separable_def]
      refine ⟨0, -1, ?_⟩
      have hder : Polynomial.derivative Ppoly = -1 := by
        dsimp only [Ppoly]
        rw [map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
        have hcast : Polynomial.C ((Q : ℕ) : L) = 0 := by
          rw [hQ_eq, Nat.cast_pow, CharP.cast_eq_zero, zero_pow hs.ne', map_zero]
        rw [hcast, zero_mul, zero_sub]
      rw [hder]; ring
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hPsep),
      ← (IsAlgClosed.splits Ppoly).natDegree_eq_card_roots, hPdeg]
  have hEstar_card : (E.erase 0).card = Q - 1 := by
    rw [Finset.card_erase_of_mem h0E, hE_card]
  -- Define the torus T = (E.erase 0)^(k + 1)
  let Torus : Finset (Fin (k + 1) → L) := Fintype.piFinset (fun _ : Fin (k + 1) => E.erase 0)
  -- Step 1: For every z ∈ Torus, evalAtOne (diagSeries (mvPowProd q c m) (teich ∘ z)) = psi p s (g(z))
  let tOf (z : Fin (k + 1) → L) : Fin (k + 1) → KExt p L :=
    fun i => ofW (p := p) (k := L) (WittVector.teichmuller p (z i))
  have htOf_nn : ∀ z i, (0 : WithTop ℤ) ≤ vpi (tOf z i) := fun z i =>
    vpi_ofW_nonneg (WittVector.teichmuller p (z i))
  have hDpow : 0 < D * q ^ m := Nat.mul_pos hD (pow_pos (by omega) m)
  have heval_psi : ∀ z ∈ Torus,
      evalAtOne (diagSeries (mvPowProd q c m) (tOf z))
        (diagSeries_conv hDpow (linBound_mvPowProd (by omega) hD hc m) (htOf_nn z)) =
      psi p s (MvPolynomial.eval₂ (algebraMap F L) z g) := by
    intro z hz
    have hzE : ∀ i, z i ∈ E := fun i => (Finset.mem_erase.mp (Fintype.mem_piFinset.mp hz i)).2
    rw [evalAtOne_diagSeries_mvPowProd (by omega) hD hc (htOf_nn z) m]
    -- Evaluate diagSeries c at (tOf z)^{q^r} for each r < m + 1
    let termU (u : Fin (k + 1) →₀ ℕ) : L :=
      algebraMap F L (MvPolynomial.coeff u g) * ∏ i : Fin (k + 1), (z i) ^ (u i)
    have hterm_conv : ∀ (u : Fin (k + 1) →₀ ℕ) (r : ℕ),
        ∀ B : ℤ, ∃ N : ℕ, ∀ n ≥ N, (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n
          (PowerSeries.rescale
            ((ofW (p := p) (k := L) (WittVector.teichmuller p (termU u))) ^ (q ^ r))
            (thetaA p L a))) := fun u r =>
      thetaA_rescale_conv ha (vpi_pow_nonneg (vpi_ofW_nonneg (WittVector.teichmuller p (termU u))) (q ^ r))
    have hstep_r : ∀ r ∈ Finset.range (m + 1),
        evalAtOne (diagSeries c (fun i => (tOf z i) ^ (q ^ r)))
          (diagSeries_conv hD hc (fun i => vpi_pow_nonneg (htOf_nn z i) (q ^ r))) =
        ∏ u ∈ g.support,
          evalAtOne
            (PowerSeries.rescale
              ((ofW (p := p) (k := L) (WittVector.teichmuller p (termU u))) ^ (q ^ r))
              (thetaA p L a))
            (hterm_conv u r) := by
      intro r _
      let tr : Fin (k + 1) → KExt p L := fun i => (tOf z i) ^ (q ^ r)
      have htr_nn : ∀ i, (0 : WithTop ℤ) ≤ vpi (tr i) := fun i => vpi_pow_nonneg (htOf_nn z i) (q ^ r)
      have hl : ∀ h ∈ g.support.toList.map fac, LinBound D h := by
        intro h hh; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hh
        exact hfac_lb u (Finset.mem_toList.mp hu)
      change evalAtOne (diagSeries (mvProd (g.support.toList.map fac)) tr) _ = _
      rw [evalAtOne_diagSeries_mvProd hD (g.support.toList.map fac) hl htr_nn]
      rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList g.support, Multiset.map_coe, Multiset.prod_coe]
      have hpmap : ∀ (l : List (Fin (k + 1) →₀ ℕ)) (hsub : ∀ u ∈ l, u ∈ g.support),
          ((l.map fac).pmap
            (fun f' hf' => evalAtOne (diagSeries f' tr) (diagSeries_conv hD hf' htr_nn))
            (fun h hh => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hh; exact hfac_lb u (hsub u hu))).prod =
          (l.map (fun u =>
            evalAtOne
              (PowerSeries.rescale
                ((ofW (p := p) (k := L) (WittVector.teichmuller p (termU u))) ^ (q ^ r))
                (thetaA p L a))
              (hterm_conv u r))).prod := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons u l ih =>
          intro hsub
          simp only [List.map_cons, List.pmap, List.prod_cons]
          refine congrArg₂ (· * ·) ?_ ?_
          · have hu := hsub u List.mem_cons_self
            have hlam_eq :
                ofW (p := p) (k := L) (WittVector.teichmuller p (algebraMap F L (MvPolynomial.coeff u g))) *
                  ∏ i : Fin (k + 1), (tr i) ^ (u i) =
                (ofW (p := p) (k := L) (WittVector.teichmuller p (termU u))) ^ (q ^ r) := by
              have hcoeff_fix : (algebraMap F L (MvPolynomial.coeff u g)) ^ (q ^ r) =
                  algebraMap F L (MvPolynomial.coeff u g) := by
                have hpow_iter : ∀ t : ℕ, (MvPolynomial.coeff u g) ^ (q ^ t) = MvPolynomial.coeff u g := by
                  intro t; induction t with
                  | zero => simp
                  | succ t iht => rw [pow_succ, pow_mul, iht]; exact FiniteField.pow_card _
                rw [← map_pow, hpow_iter r]
              dsimp only [termU]
              rw [map_mul, map_mul, mul_pow]
              refine congrArg₂ (· * ·) ?_ ?_
              · rw [← map_pow, ← map_pow, hcoeff_fix]
              · rw [map_prod, map_prod, ← Finset.prod_pow]
                apply Finset.prod_congr rfl; intro i _
                simp only [tr, tOf, ← pow_mul, map_pow, mul_comm]
            have hlam_nn : (0 : WithTop ℤ) ≤ vpi
                (ofW (p := p) (k := L) (WittVector.teichmuller p (algebraMap F L (MvPolynomial.coeff u g))) *
                  ∏ i : Fin (k + 1), (tr i) ^ (u i)) := by
              rw [hlam_eq]
              exact vpi_pow_nonneg (vpi_ofW_nonneg (WittVector.teichmuller p (termU u))) (q ^ r)
            have h1 := evalAtOne_diagSeries_monomFactor (p := p) (L := L) (a := a)
              (algebraMap F L (MvPolynomial.coeff u g)) (hg_supp0 u hu) tr
              (diagSeries_conv hD (hfac_lb u hu) htr_nn)
              (thetaA_rescale_conv ha hlam_nn)
            exact h1.trans (evalAtOne_congr (congrArg (fun x => PowerSeries.rescale x (thetaA p L a)) hlam_eq) _ _)
          · exact ih (fun v hv => hsub v (List.mem_cons_of_mem u hv))
      exact hpmap g.support.toList (fun u hu => Finset.mem_toList.mp hu)
    rw [Finset.prod_congr rfl hstep_r, Finset.prod_comm]
    -- Inner product over r < m + 1 equals psi p s (termU u) by prod_thetaA_eq_psi!
    have hinner : ∀ u ∈ g.support,
        (∏ r ∈ Finset.range (m + 1),
          evalAtOne
            (PowerSeries.rescale
              ((ofW (p := p) (k := L) (WittVector.teichmuller p (termU u))) ^ (q ^ r))
              (thetaA p L a))
            (hterm_conv u r)) =
        psi p s (termU u) := by
      intro u _
      have hpr := prod_thetaA_eq_psi (p := p) (k := L) ha m (termU u)
      dsimp only at hpr
      rw [← hpr]
      apply Finset.prod_congr rfl; intro r _
      apply evalAtOne_congr
      rw [hqa]
    rw [Finset.prod_congr rfl hinner]
    -- Now ∏_{u ∈ g.support} psi p s (term_u) = psi p s (∑_{u ∈ g.support} term_u) = psi p s (g(z))
    have hterm_E : ∀ u ∈ g.support,
        (algebraMap F L (MvPolynomial.coeff u g) * ∏ i : Fin (k + 1), (z i) ^ (u i)) ^ (p ^ s) =
        algebraMap F L (MvPolynomial.coeff u g) * ∏ i : Fin (k + 1), (z i) ^ (u i) := by
      intro u _
      rw [← hQ_eq, mul_pow, ← Finset.prod_pow]
      congr 1
      · have hpow_iter : ∀ t : ℕ, (MvPolynomial.coeff u g) ^ (q ^ t) = MvPolynomial.coeff u g := by
          intro t; induction t with
          | zero => simp
          | succ t iht => rw [pow_succ, pow_mul, iht]; exact FiniteField.pow_card _
        rw [← map_pow, hpow_iter (m + 1)]
      · apply Finset.prod_congr rfl; intro i _
        rw [← pow_mul, mul_comm, pow_mul, (hE_Q (z i)).mp (hzE i)]
    have hprod_psi : ∀ S : Finset (Fin (k + 1) →₀ ℕ),
        (∀ u ∈ S, (algebraMap F L (MvPolynomial.coeff u g) * ∏ i : Fin (k + 1), (z i) ^ (u i)) ^ (p ^ s) =
          algebraMap F L (MvPolynomial.coeff u g) * ∏ i : Fin (k + 1), (z i) ^ (u i)) →
        (∏ u ∈ S, psi p s (algebraMap F L (MvPolynomial.coeff u g) * ∏ i : Fin (k + 1), (z i) ^ (u i))) =
          psi p s (∑ u ∈ S, algebraMap F L (MvPolynomial.coeff u g) * ∏ i : Fin (k + 1), (z i) ^ (u i)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp [psi_zero]
      | @insert u S hu ih =>
        intro hS
        rw [Finset.prod_insert hu, Finset.sum_insert hu, ih (fun v hv => hS v (Finset.mem_insert_of_mem hv))]
        have hsumE : (∑ v ∈ S, algebraMap F L (MvPolynomial.coeff v g) * ∏ i : Fin (k + 1), (z i) ^ (v i)) ^ (p ^ s) =
            ∑ v ∈ S, algebraMap F L (MvPolynomial.coeff v g) * ∏ i : Fin (k + 1), (z i) ^ (v i) := by
          have hiter : ∀ (T : Finset (Fin (k + 1) →₀ ℕ)) (hT : ∀ v ∈ T,
              (algebraMap F L (MvPolynomial.coeff v g) * ∏ i : Fin (k + 1), (z i) ^ (v i)) ^ (p ^ s) =
              algebraMap F L (MvPolynomial.coeff v g) * ∏ i : Fin (k + 1), (z i) ^ (v i)),
              (∑ v ∈ T, algebraMap F L (MvPolynomial.coeff v g) * ∏ i : Fin (k + 1), (z i) ^ (v i)) ^ (p ^ s) =
              ∑ v ∈ T, algebraMap F L (MvPolynomial.coeff v g) * ∏ i : Fin (k + 1), (z i) ^ (v i) := by
            intro T
            induction T using Finset.induction_on with
            | empty => intro _; simp [zero_pow (pow_ne_zero s (Fact.out : p.Prime).ne_zero)]
            | @insert v T hv ihT =>
              intro hT
              rw [Finset.sum_insert hv, hadd_pow s, hT v (Finset.mem_insert_self v T),
                ihT (fun w hw => hT w (Finset.mem_insert_of_mem hw))]
          exact hiter S (fun v hv => hS v (Finset.mem_insert_of_mem hv))
        exact (psi_add hs (hS u (Finset.mem_insert_self u S)) hsumE).symm
    rw [hprod_psi g.support hterm_E]
    congr 1
    rw [MvPolynomial.eval₂_eq']
  -- Step 2: Compute ∑ z ∈ Torus, psi p s (g(z)) = (Q - 1)^(k+1) - Q * torusCount f m
  have hpoint_side :
      ∑ z ∈ Torus, psi p s (MvPolynomial.eval₂ (algebraMap F L) z g) =
        ((Q - 1 : ℕ) : KExt p L) ^ (k + 1) - ((Q : ℕ) : KExt p L) * (torusCount f m : KExt p L) := by
    let TorusK : Finset (Fin k → L) := Fintype.piFinset (fun _ : Fin k => E.erase 0)
    have hsplit : ∑ z ∈ Torus, psi p s (MvPolynomial.eval₂ (algebraMap F L) z g) =
        ∑ y ∈ TorusK, ∑ x0 ∈ E.erase 0,
          psi p s (x0 * MvPolynomial.eval₂ (algebraMap F L) y f) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun z _ => (fun j : Fin k => z j.succ, z 0)) ?_ ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_product, TorusK, Fintype.mem_piFinset]
        exact ⟨fun j => Fintype.mem_piFinset.mp hz j.succ, Fintype.mem_piFinset.mp hz 0⟩
      · intro z1 _ z2 _ heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        funext i; cases i using Fin.cases with
        | zero => exact h2
        | succ j => exact congrFun h1 j
      · intro p' hp'
        simp only [Finset.mem_product, TorusK, Fintype.mem_piFinset] at hp'
        refine ⟨Fin.cons (α := fun _ => L) p'.2 p'.1, ?_, ?_⟩
        · rw [Fintype.mem_piFinset]; intro i
          cases i using Fin.cases with
          | zero => simpa using hp'.2
          | succ j => simpa using hp'.1 j
        · exact Prod.ext (funext fun j => by simp) (by simp)
      · intro z _
        congr 1
        dsimp only [g]
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_rename]
        rfl
    rw [hsplit]
    -- Inner sum over x0 ∈ E.erase 0 is (if f(y) = 0 then Q - 1 else -1)
    have hinner : ∀ y ∈ TorusK,
        ∑ x0 ∈ E.erase 0, psi p s (x0 * MvPolynomial.eval₂ (algebraMap F L) y f) =
          if MvPolynomial.eval₂ (algebraMap F L) y f = 0 then ((Q - 1 : ℕ) : KExt p L) else -1 := by
      intro y hy
      let a_y := MvPolynomial.eval₂ (algebraMap F L) y f
      have ha_y_E : a_y ∈ E := by
        rw [hE_Q]
        have hf_E : ∀ (p0 : MvPolynomial (Fin k) F),
            (MvPolynomial.eval₂ (algebraMap F L) y p0) ^ Q = MvPolynomial.eval₂ (algebraMap F L) y p0 := by
          intro p0
          induction p0 using MvPolynomial.induction_on with
          | C r =>
            simp only [MvPolynomial.eval₂_C]
            have hpow_iter : ∀ t : ℕ, r ^ (q ^ t) = r := by
              intro t; induction t with
              | zero => simp
              | succ t iht => rw [pow_succ, pow_mul, iht]; exact FiniteField.pow_card _
            rw [← map_pow, hpow_iter (m + 1)]
          | add p1 p2 hp1 hp2 =>
            rw [MvPolynomial.eval₂_add, hQ_eq, hadd_pow s, ← hQ_eq, hp1, hp2]
          | mul_X p1 i hp1 =>
            rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, mul_pow, hp1,
              (hE_Q (y i)).mp (Finset.mem_erase.mp (Fintype.mem_piFinset.mp hy i)).2]
        exact hf_E f
      have hcomm : ∑ x0 ∈ E.erase 0, psi p s (x0 * a_y) =
          (∑ x0 ∈ E, psi p s (a_y * x0)) - psi p s (a_y * 0) := by
        have heq := Finset.add_sum_erase E (fun x0 => psi p s (a_y * x0)) h0E
        have h1 : ∑ x0 ∈ E.erase 0, psi p s (x0 * a_y) = ∑ x0 ∈ E.erase 0, psi p s (a_y * x0) :=
          Finset.sum_congr rfl (fun x0 _ => by rw [mul_comm])
        rw [h1]; linear_combination heq
      rw [hcomm, mul_zero, psi_zero, sum_psi_eq hs E hE a_y ha_y_E]
      split_ifs with h0
      · rw [hE_card, Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one]
      · ring
    rw [Finset.sum_congr rfl hinner]
    -- Count how many y ∈ TorusK have f(y) ≠ 0: this is literally torusCount f m!
    have hcard_nz : (TorusK.filter (fun y => MvPolynomial.eval₂ (algebraMap F L) y f ≠ 0)).card =
        torusCount f m := by
      unfold torusCount
      refine Finset.card_bij
        (fun y hy i => ⟨y i, (mem_rootSet_X_pow_sub_X m (y i)).mpr
          ((hE_Q (y i)).mp (Finset.mem_erase.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hy).1 i)).2)⟩)
        ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact ⟨fun i => (Finset.mem_erase.mp (Fintype.mem_piFinset.mp hy.1 i)).1, hy.2⟩
      · intro y1 _ y2 _ heq
        funext i
        exact congrArg Subtype.val (congrFun heq i)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨fun i => (x i).val, ?_, ?_⟩
        · simp only [Finset.mem_filter, TorusK, Fintype.mem_piFinset, Finset.mem_erase]
          exact ⟨fun i => ⟨hx.1 i, (hE_Q (x i).val).mpr ((mem_rootSet_X_pow_sub_X m (x i).val).mp (x i).property)⟩,
            hx.2⟩
        · funext i; exact Subtype.ext rfl
    have hTorusK_card : TorusK.card = (Q - 1) ^ k := by
      simp [TorusK, Fintype.card_piFinset, hEstar_card]
    -- Split sum into f(y) = 0 and f(y) ≠ 0
    have hsum_split :
        ∑ y ∈ TorusK, (if MvPolynomial.eval₂ (algebraMap F L) y f = 0 then ((Q - 1 : ℕ) : KExt p L) else -1) =
        ((TorusK.filter (fun y => MvPolynomial.eval₂ (algebraMap F L) y f = 0)).card : KExt p L) *
          ((Q - 1 : ℕ) : KExt p L) +
        ((TorusK.filter (fun y => MvPolynomial.eval₂ (algebraMap F L) y f ≠ 0)).card : KExt p L) * (-1) := by
      rw [← Finset.sum_filter_add_sum_filter_not TorusK (fun y => MvPolynomial.eval₂ (algebraMap F L) y f = 0)]
      congr 1
      · rw [Finset.sum_congr rfl (fun y hy => if_pos (Finset.mem_filter.mp hy).2),
          Finset.sum_const, nsmul_eq_mul]
      · rw [Finset.sum_congr rfl (fun y hy => if_neg (Finset.mem_filter.mp hy).2),
          Finset.sum_const, nsmul_eq_mul]
    rw [hsum_split, hcard_nz]
    have hcard_add :
        (TorusK.filter (fun y => MvPolynomial.eval₂ (algebraMap F L) y f = 0)).card +
        torusCount f m = (Q - 1) ^ k := by
      rw [← hcard_nz, ← hTorusK_card]
      simpa [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_filter_add_sum_filter_not TorusK
          (fun y => MvPolynomial.eval₂ (algebraMap F L) y f = 0) (fun _ => (1 : ℕ))
    have hcard_cast :
        ((TorusK.filter (fun y => MvPolynomial.eval₂ (algebraMap F L) y f = 0)).card : KExt p L) =
        ((Q - 1 : ℕ) : KExt p L) ^ k - (torusCount f m : KExt p L) := by
      have h1 : ((TorusK.filter (fun y => MvPolynomial.eval₂ (algebraMap F L) y f = 0)).card : KExt p L) +
          (torusCount f m : KExt p L) = ((Q - 1 : ℕ) : KExt p L) ^ k := by
        exact_mod_cast hcard_add
      linear_combination h1
    rw [hcard_cast, pow_succ]
    have hQsub : ((Q - 1 : ℕ) : KExt p L) + 1 = ((Q : ℕ) : KExt p L) := by
      rw [Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one]; ring
    linear_combination -(torusCount f m : KExt p L) * hQsub
  -- Step 3: Compute ∑ z ∈ Torus, evalAtOne (diagSeries (mvPowProd q c m) (tOf z)) = (Q - 1)^(k+1) * trDworkMat
  have htrace_side :
      ∑ z ∈ Torus, evalAtOne (diagSeries (mvPowProd q c m) (tOf z))
        (diagSeries_conv hDpow (linBound_mvPowProd (by omega) hD hc m) (htOf_nn z)) =
      ((Q - 1 : ℕ) : KExt p L) ^ (k + 1) * trDworkMat hq hD c hc m := by
    let F_m := mvPowProd q c m
    have hFm_lb : LinBound (D * q ^ m) F_m := linBound_mvPowProd (by omega) hD hc m
    have hterm_conv : ∀ z : Fin (k + 1) → L, ∀ B : ℤ, ∃ N : ℕ, ∀ n ≥ N,
        (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n (diagSeries F_m (tOf z))) :=
      fun z => diagSeries_conv hDpow hFm_lb (htOf_nn z)
    have hsum_conv : ∀ B : ℤ, ∃ N : ℕ, ∀ n ≥ N,
        (B : WithTop ℤ) ≤ vpi (∑ z ∈ Torus, PowerSeries.coeff n (diagSeries F_m (tOf z))) := by
      intro B
      let N := Torus.sup (fun z => Classical.choose (hterm_conv z B))
      refine ⟨N, fun n hn => vpi_finset_sum_ge Torus _ _ (fun z hz => ?_)⟩
      exact Classical.choose_spec (hterm_conv z B) n
        ((Finset.le_sup (f := fun z => Classical.choose (hterm_conv z B)) hz).trans hn)
    have hswap : ∑ z ∈ Torus, evalAtOne (diagSeries F_m (tOf z)) (hterm_conv z) =
        ksum (fun n => ∑ z ∈ Torus, PowerSeries.coeff n (diagSeries F_m (tOf z))) hsum_conv :=
      (ksum_finset_sum Torus (fun z n => PowerSeries.coeff n (diagSeries F_m (tOf z)))
        hterm_conv hsum_conv).symm
    rw [hswap]
    -- Evaluate each coefficient ∑ z ∈ Torus, coeff n (diagSeries F_m (tOf z)) by torus orthogonality!
    have hcoeff_orth : ∀ n : ℕ,
        ∑ z ∈ Torus, PowerSeries.coeff n (diagSeries F_m (tOf z)) =
        if (Q - 1) ∣ n then
          ((Q - 1 : ℕ) : KExt p L) ^ (k + 1) *
            ∑ u0 ∈ weightSphere (k + 1) (n / (Q - 1)), F_m (fun i => (Q - 1) * u0 i)
        else 0 := by
      intro n
      simp only [diagSeries, PowerSeries.coeff_mk]
      rw [Finset.sum_comm]
      have hinner_w : ∀ w ∈ weightSphere (k + 1) n,
          ∑ z ∈ Torus, F_m w * ∏ i : Fin (k + 1), (tOf z i) ^ (w i) =
          F_m w * (if ∀ i : Fin (k + 1), (Q - 1) ∣ w i then ((Q - 1 : ℕ) : KExt p L) ^ (k + 1) else 0) := by
        intro w _
        rw [← Finset.mul_sum]
        congr 1
        have h := sum_torus_teichmuller_pow (p := p) (L := L) (d := k + 1) hs E hE w
        simpa [Torus, tOf, hQ_eq] using h
      rw [Finset.sum_congr rfl hinner_w]
      split_ifs with hdiv
      · simp only [mul_ite, mul_zero]
        rw [← Finset.sum_filter, Finset.mul_sum]
        have hQ1 : 0 < Q - 1 := by omega
        refine Finset.sum_bij (fun w _ => fun i => w i / (Q - 1)) ?_ ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, mem_weightSphere] at hw ⊢
          have hmul : (Q - 1) * wgt (fun i => w i / (Q - 1)) = n := by
            rw [← hw.1]; unfold wgt; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _; exact Nat.mul_div_cancel' (hw.2 i)
          exact Nat.eq_of_mul_eq_mul_left hQ1 (hmul.trans (Nat.mul_div_cancel' hdiv).symm)
        · intro w1 hw1 w2 hw2 heq
          have hd1 := (Finset.mem_filter.mp hw1).2
          have hd2 := (Finset.mem_filter.mp hw2).2
          funext i
          rw [← Nat.mul_div_cancel' (hd1 i), ← Nat.mul_div_cancel' (hd2 i), congrFun heq i]
        · intro u0 hu0
          have hu0s : wgt u0 = n / (Q - 1) := mem_weightSphere.mp hu0
          refine ⟨fun i => (Q - 1) * u0 i, ?_, ?_⟩
          · simp only [Finset.mem_filter, mem_weightSphere]
            refine ⟨?_, fun i => dvd_mul_right (Q - 1) (u0 i)⟩
            unfold wgt; rw [← Finset.mul_sum]; change (Q - 1) * wgt u0 = n
            rw [hu0s, Nat.mul_div_cancel' hdiv]
          · funext i; exact Nat.mul_div_cancel_left (u0 i) hQ1
        · intro w hw
          have hd := (Finset.mem_filter.mp hw).2
          rw [mul_comm]
          congr 1; congr 1; funext i; exact (Nat.mul_div_cancel' (hd i)).symm
      · apply Finset.sum_eq_zero
        intro w hw
        have hndiv : ¬ (∀ i : Fin (k + 1), (Q - 1) ∣ w i) := by
          intro hall
          apply hdiv
          rw [← mem_weightSphere.mp hw]
          exact Finset.dvd_sum (fun i _ => hall i)
        rw [if_neg hndiv, mul_zero]
    -- Convergence of ∑ u0 ∈ weightSphere (k+1) s0, F_m ((Q-1) • u0)
    have hu0_conv : ∀ B : ℤ, ∃ N : ℕ, ∀ s0 ≥ N,
        (B : WithTop ℤ) ≤
          vpi (∑ u0 ∈ weightSphere (k + 1) s0, F_m (fun i => (Q - 1) * u0 i)) := by
      intro B
      let D' := D * q ^ m
      refine ⟨D' * (B.toNat + 1), fun s0 hs0 => ?_⟩
      apply vpi_finset_sum_ge
      intro u0 hu0
      have hval := hFm_lb (fun i => (Q - 1) * u0 i)
      have hwgt : wgt (fun i => (Q - 1) * u0 i) = (Q - 1) * s0 := by
        unfold wgt; rw [← Finset.mul_sum]; exact congrArg ((Q - 1) * ·) (mem_weightSphere.mp hu0)
      rw [hwgt] at hval
      cases hv : vpi (F_m (fun i => (Q - 1) * u0 i)) with
      | top => exact le_top
      | coe z =>
        rw [hv] at hval
        have hz := WithTop.coe_le_coe.mp hval
        have hD'pos : (0 : ℤ) < (D' : ℤ) := by exact_mod_cast hDpow
        have h1 : s0 ≤ (Q - 1) * s0 := Nat.le_mul_of_pos_left s0 (by omega)
        have hB : B ≤ (B.toNat : ℤ) := Int.self_le_toNat B
        have hs0Z : (D' : ℤ) * ((B.toNat : ℤ) + 1) ≤ (s0 : ℤ) := by exact_mod_cast hs0
        have h1Z : (s0 : ℤ) ≤ (((Q - 1) * s0 : ℕ) : ℤ) := by exact_mod_cast h1
        exact WithTop.coe_le_coe.mpr (by nlinarith)
    have hmul_conv : ∀ B : ℤ, ∃ N : ℕ, ∀ s0 ≥ N,
        (B : WithTop ℤ) ≤
          vpi (((Q - 1 : ℕ) : KExt p L) ^ (k + 1) *
            ∑ u0 ∈ weightSphere (k + 1) s0, F_m (fun i => (Q - 1) * u0 i)) := by
      intro B
      obtain ⟨N, hN⟩ := hu0_conv B
      refine ⟨N, fun s0 hs0 => ?_⟩
      rw [vpi_mul]
      have hnn : (0 : WithTop ℤ) ≤ vpi (((Q - 1 : ℕ) : KExt p L) ^ (k + 1)) :=
        vpi_pow_nonneg (vpi_nat_nonneg (Q - 1)) (k + 1)
      have hadd := add_le_add hnn (hN s0 hs0)
      rwa [zero_add] at hadd
    -- Apply evalAtOne_dilate with M = Q - 1, then ksum_const_mul, then ksum_mvPowProd_eq_trDworkMat!
    have hsum_conv' : ∀ B : ℤ, ∃ N : ℕ, ∀ n ≥ N,
        (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff n
          (PowerSeries.mk (fun n => ∑ z ∈ Torus, PowerSeries.coeff n (diagSeries F_m (tOf z))))) := by
      intro B; obtain ⟨N, hN⟩ := hsum_conv B
      exact ⟨N, fun n hn => by rw [PowerSeries.coeff_mk]; exact hN n hn⟩
    have hmul_conv' : ∀ B : ℤ, ∃ N : ℕ, ∀ s0 ≥ N,
        (B : WithTop ℤ) ≤ vpi (PowerSeries.coeff s0
          (PowerSeries.mk (fun s0 => ((Q - 1 : ℕ) : KExt p L) ^ (k + 1) *
            ∑ u0 ∈ weightSphere (k + 1) s0, F_m (fun i => (Q - 1) * u0 i)))) := by
      intro B; obtain ⟨N, hN⟩ := hmul_conv B
      exact ⟨N, fun s0 hs0 => by rw [PowerSeries.coeff_mk]; exact hN s0 hs0⟩
    have hdil := evalAtOne_dilate (p := p) (L := L) (M := Q - 1) (by omega)
      (f := PowerSeries.mk (fun n => ∑ z ∈ Torus, PowerSeries.coeff n (diagSeries F_m (tOf z))))
      (g := PowerSeries.mk (fun s0 =>
        ((Q - 1 : ℕ) : KExt p L) ^ (k + 1) *
          ∑ u0 ∈ weightSphere (k + 1) s0, F_m (fun i => (Q - 1) * u0 i)))
      (fun n => by rw [PowerSeries.coeff_mk, hcoeff_orth n]; split_ifs <;> simp [PowerSeries.coeff_mk])
      hsum_conv' hmul_conv'
    have hksum_eq : ksum (fun n => ∑ z ∈ Torus, PowerSeries.coeff n (diagSeries F_m (tOf z))) hsum_conv =
        ksum (fun s0 => ((Q - 1 : ℕ) : KExt p L) ^ (k + 1) *
          ∑ u0 ∈ weightSphere (k + 1) s0, F_m (fun i => (Q - 1) * u0 i)) hmul_conv := by
      rw [← evalAtOne_mk _ hsum_conv hsum_conv', hdil, evalAtOne_mk _ hmul_conv hmul_conv']
    rw [hksum_eq, ksum_const_mul _ hu0_conv hmul_conv,
      ksum_mvPowProd_eq_trDworkMat hq hD hc m hu0_conv]
  -- Combine Step 1, Step 2, Step 3!
  have hcomb : ((Q - 1 : ℕ) : KExt p L) ^ (k + 1) - ((Q : ℕ) : KExt p L) * (torusCount f m : KExt p L) =
      ((Q - 1 : ℕ) : KExt p L) ^ (k + 1) * trDworkMat hq hD c hc m := by
    rw [← hpoint_side, ← htrace_side]
    exact (Finset.sum_congr rfl (fun z hz => heval_psi z hz)).symm
  linear_combination -hcomb

/-! ## Section 8: Entire Ratio, Rationality of Torus Zeta Function, and Dwork's Theorem -/

section EntireSeriesAlgebra

variable {p : ℕ} [hp : Fact p.Prime]
variable {L : Type*} [Field L] [CharP L p] [PerfectRing L p]

/-- `π`-adic entire power series over `KExt p L`. -/
def EntireSeries (f : PowerSeries (KExt p L)) : Prop :=
  ∀ N : ℕ, ∃ B : ℕ, ∀ n : ℕ,
    ((((N * n : ℕ) : ℤ) - (B : ℤ) : ℤ) : WithTop ℤ) ≤ vpi (PowerSeries.coeff n f)

lemma entireSeries_one : EntireSeries (p := p) (L := L) 1 := by
  intro N
  refine ⟨0, fun n => ?_⟩
  rw [PowerSeries.coeff_one]
  split_ifs with hn
  · subst hn; simp [vpi_one]
  · simp [vpi_zero]

lemma entireSeries_one_sub_C_mul_X {c : KExt p L} (hc : (0 : WithTop ℤ) ≤ vpi c) :
    EntireSeries (1 - PowerSeries.C c * PowerSeries.X) := by
  intro N
  refine ⟨N, fun n => ?_⟩
  cases n with
  | zero =>
    rw [map_sub, PowerSeries.coeff_one, if_pos rfl, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_X, mul_zero c, sub_zero, vpi_one]
    exact WithTop.coe_le_coe.mpr (by omega)
  | succ n =>
    cases n with
    | zero =>
      rw [map_sub, PowerSeries.coeff_one, if_neg (by omega), PowerSeries.coeff_C_mul,
        PowerSeries.coeff_one_X, mul_one, zero_sub, vpi_neg]
      have h0 : ((((N * 1 : ℕ) : ℤ) - (N : ℤ) : ℤ) : WithTop ℤ) = 0 := by
        simp
      rw [h0]; exact hc
    | succ n =>
      rw [map_sub, PowerSeries.coeff_one, if_neg (by omega), PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X, if_neg (by omega), mul_zero, sub_zero, vpi_zero]
      exact le_top

lemma entireSeries_rescale {f : PowerSeries (KExt p L)} (hf : EntireSeries f)
    {c : KExt p L} (hc : (0 : WithTop ℤ) ≤ vpi c) :
    EntireSeries (PowerSeries.rescale c f) := by
  intro N
  obtain ⟨B, hB⟩ := hf N
  refine ⟨B, fun n => ?_⟩
  rw [PowerSeries.coeff_rescale, vpi_mul]
  have h1 := vpi_pow_nonneg hc n
  have hadd := add_le_add h1 (hB n)
  rwa [zero_add] at hadd

lemma entireSeries_mul {f g : PowerSeries (KExt p L)}
    (hf : EntireSeries f) (hg : EntireSeries g) :
    EntireSeries (f * g) := by
  intro N
  obtain ⟨B₁, hB₁⟩ := hf N
  obtain ⟨B₂, hB₂⟩ := hg N
  refine ⟨B₁ + B₂, fun n => ?_⟩
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j =>
      PowerSeries.coeff i f * PowerSeries.coeff j g)]
  apply vpi_finset_sum_ge
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [vpi_mul]
  have hadd := add_le_add (hB₁ i) (hB₂ (n - i))
  rw [← WithTop.coe_add] at hadd
  refine le_trans ?_ hadd
  apply WithTop.coe_le_coe.mpr
  have hni : (i : ℤ) + ((n - i : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast Nat.add_sub_of_le hi'
  push_cast
  nlinarith

lemma entireSeries_pow {f : PowerSeries (KExt p L)} (hf : EntireSeries f) (k : ℕ) :
    EntireSeries (f ^ k) := by
  induction k with
  | zero => simpa using entireSeries_one
  | succ k ih => rw [pow_succ]; exact entireSeries_mul ih hf

lemma entireSeries_finset_prod {ι : Type*} (S : Finset ι) (f : ι → PowerSeries (KExt p L))
    (hf : ∀ i ∈ S, EntireSeries (f i)) :
    EntireSeries (∏ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using entireSeries_one
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    exact entireSeries_mul (hf a (Finset.mem_insert_self a S))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

end EntireSeriesAlgebra

/-- Dwork's Rationality Theorem for a hypersurface complement in a torus `(G_m)^k`. -/
lemma torus_hasSpec {F : Type} [Field F] [Fintype F] {k : ℕ} (f : MvPolynomial (Fin k) F) :
    HasSpec (fun m => (torusCount f m : ℚ)) := by
  let p := ringChar F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : CharP F p := ringChar.charP F
  let L := AlgebraicClosure F
  have : CharP L p :=
    (RingHom.charP_iff_charP (algebraMap F L) p).mp (ringChar.charP F)
  have : PerfectRing L p := perfectRing_of_isAlgClosed L p
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
  -- Apply Dwork's trace formula
  obtain ⟨D, hD, c, hc, htrace⟩ := dwork_trace_formula p f
  let d := k + 1
  let tr : ℕ → KExt p L := trDworkMat hq hD c hc
  let Δ : PowerSeries (KExt p L) := fredholmDet hq hD c hc
  have hΔ_eq : Δ = zetaSeries (fun m => -tr m) :=
    fredholmDet_eq_zetaSeries_neg_tr hq hD c hc
  have hΔ_entire : EntireSeries Δ := fredholmDet_entire hq hD c hc
  have hΔ_0 : PowerSeries.coeff 0 Δ = 1 := fredholmDet_coeff_zero hq hD c hc
  -- Split j ∈ {0, ..., d} by parity of d - j
  let S_even := (Finset.range (d + 1)).filter (fun j => Even (d - j))
  let S_odd := (Finset.range (d + 1)).filter (fun j => ¬ Even (d - j))
  let E₁ : PowerSeries (KExt p L) :=
    (∏ j ∈ S_odd, (1 - PowerSeries.C (((q ^ j : ℕ) : KExt p L)) * PowerSeries.X) ^ (d.choose j)) *
    (∏ j ∈ S_even, (PowerSeries.rescale (((q ^ j : ℕ) : KExt p L)) Δ) ^ (d.choose j))
  let E₂ : PowerSeries (KExt p L) :=
    (∏ j ∈ S_even, (1 - PowerSeries.C (((q ^ j : ℕ) : KExt p L)) * PowerSeries.X) ^ (d.choose j)) *
    (∏ j ∈ S_odd, (PowerSeries.rescale (((q ^ j : ℕ) : KExt p L)) Δ) ^ (d.choose j))
  have hE1_entire : EntireSeries E₁ :=
    entireSeries_mul
      (entireSeries_finset_prod _ _ (fun j _ =>
        entireSeries_pow (entireSeries_one_sub_C_mul_X (vpi_nat_nonneg _)) _))
      (entireSeries_finset_prod _ _ (fun j _ =>
        entireSeries_pow (entireSeries_rescale hΔ_entire (vpi_nat_nonneg _)) _))
  have hE2_entire : EntireSeries E₂ :=
    entireSeries_mul
      (entireSeries_finset_prod _ _ (fun j _ =>
        entireSeries_pow (entireSeries_one_sub_C_mul_X (vpi_nat_nonneg _)) _))
      (entireSeries_finset_prod _ _ (fun j _ =>
        entireSeries_pow (entireSeries_rescale hΔ_entire (vpi_nat_nonneg _)) _))
  have hE2_0 : PowerSeries.coeff 0 E₂ = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    dsimp only [E₂]
    rw [map_mul, map_prod, map_prod]
    have h1 : ∏ j ∈ S_even,
        PowerSeries.constantCoeff ((1 - PowerSeries.C (((q ^ j : ℕ) : KExt p L)) * PowerSeries.X) ^ (d.choose j)) = 1 := by
      apply Finset.prod_eq_one; intro j _; simp [map_pow]
    have h2 : ∏ j ∈ S_odd,
        PowerSeries.constantCoeff ((PowerSeries.rescale (((q ^ j : ℕ) : KExt p L)) Δ) ^ (d.choose j)) = 1 := by
      apply Finset.prod_eq_one; intro j _
      rw [map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
        pow_zero, one_mul, hΔ_0, one_pow]
    rw [h1, h2, one_mul]
  -- Express E₁ and E₂ as zetaSeries!
  have hprod_lin : ∀ (S : Finset ℕ),
      ∏ j ∈ S, (1 - PowerSeries.C (((q ^ j : ℕ) : KExt p L)) * PowerSeries.X) ^ (d.choose j) =
      zetaSeries (fun m => -(∑ j ∈ S, (d.choose j : KExt p L) * (((q ^ j : ℕ) : KExt p L) ^ (m + 1)))) := by
    intro S
    have hterm : ∀ j ∈ S,
        (1 - PowerSeries.C (((q ^ j : ℕ) : KExt p L)) * PowerSeries.X) ^ (d.choose j) =
        zetaSeries (fun m => -((d.choose j : KExt p L) * (((q ^ j : ℕ) : KExt p L) ^ (m + 1)))) := by
      intro j _
      rw [← zetaSeries_neg_geom (((q ^ j : ℕ) : KExt p L)), ← zetaSeries_nsmul]
      congr 1; funext m; ring
    rw [Finset.prod_congr rfl hterm, ← zetaSeries_sum]
    congr 1; funext m; rw [Finset.sum_neg_distrib]
  have hprod_Δ : ∀ (S : Finset ℕ),
      ∏ j ∈ S, (PowerSeries.rescale (((q ^ j : ℕ) : KExt p L)) Δ) ^ (d.choose j) =
      zetaSeries (fun m => -(∑ j ∈ S, (d.choose j : KExt p L) * (((q ^ j : ℕ) : KExt p L) ^ (m + 1))) *
        tr m) := by
    intro S
    have hterm : ∀ j ∈ S,
        (PowerSeries.rescale (((q ^ j : ℕ) : KExt p L)) Δ) ^ (d.choose j) =
        zetaSeries (fun m => -((d.choose j : KExt p L) * (((q ^ j : ℕ) : KExt p L) ^ (m + 1))) *
          tr m) := by
      intro j _
      rw [hΔ_eq, ← zetaSeries_rescale, ← zetaSeries_nsmul]
      congr 1; funext m; ring
    rw [Finset.prod_congr rfl hterm, ← zetaSeries_sum]
    congr 1; funext m; rw [← Finset.sum_mul, Finset.sum_neg_distrib]
  -- Scaled count sequence N_scaled m = q^{m+1} * torusCount f m
  let N_scaled : ℕ → ℚ := fun m => (q : ℚ) ^ (m + 1) * (torusCount f m : ℚ)
  -- Show E₂ * zetaSeries (N_scaled in KExt) = E₁
  have hratio_zeta : E₂ * zetaSeries (fun m => algebraMap ℚ (KExt p L) (N_scaled m)) = E₁ := by
    dsimp only [E₁, E₂]
    rw [hprod_lin S_even, hprod_Δ S_odd, hprod_lin S_odd, hprod_Δ S_even,
      ← zetaSeries_add, ← zetaSeries_add, ← zetaSeries_add]
    congr 1; funext m
    -- Binomial expansion of ((q^(m+1) - 1) : KExt p L)^d
    have hbinom : ((q ^ (m + 1) - 1 : ℕ) : KExt p L) ^ d =
        (∑ j ∈ S_even, (d.choose j : KExt p L) * (((q ^ j : ℕ) : KExt p L) ^ (m + 1))) -
        (∑ j ∈ S_odd, (d.choose j : KExt p L) * (((q ^ j : ℕ) : KExt p L) ^ (m + 1))) := by
      have h1 : ((q ^ (m + 1) - 1 : ℕ) : KExt p L) = ((q ^ (m + 1) : ℕ) : KExt p L) + (-1) := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_one]; ring
      rw [h1, add_pow]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (d + 1)) (fun j => Even (d - j))]
      have hpow_swap : ∀ j : ℕ, ((q ^ (m + 1) : ℕ) : KExt p L) ^ j = (((q ^ j : ℕ) : KExt p L) ^ (m + 1)) := by
        intro j; simp only [Nat.cast_pow, ← pow_mul, mul_comm]
      have hev : ∑ j ∈ S_even, ((q ^ (m + 1) : ℕ) : KExt p L) ^ j * (-1 : KExt p L) ^ (d - j) * (d.choose j : KExt p L) =
          ∑ j ∈ S_even, (d.choose j : KExt p L) * (((q ^ j : ℕ) : KExt p L) ^ (m + 1)) := by
        apply Finset.sum_congr rfl; intro j hj
        have hE := (Finset.mem_filter.mp hj).2
        rw [hE.neg_one_pow, hpow_swap j]; ring
      have hodd : ∑ j ∈ S_odd, ((q ^ (m + 1) : ℕ) : KExt p L) ^ j * (-1 : KExt p L) ^ (d - j) * (d.choose j : KExt p L) =
          -(∑ j ∈ S_odd, (d.choose j : KExt p L) * (((q ^ j : ℕ) : KExt p L) ^ (m + 1))) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro j hj
        have hO : Odd (d - j) := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hj).2
        rw [hO.neg_one_pow, hpow_swap j]; ring
      rw [hev, hodd]; ring
    have htr := htrace m
    have hNm : algebraMap ℚ (KExt p L) (N_scaled m) =
        ((q ^ (m + 1) : ℕ) : KExt p L) * (torusCount f m : KExt p L) := by
      dsimp only [N_scaled]
      simp only [map_mul, map_pow, map_natCast, Nat.cast_pow]
    rw [hNm, htr, hbinom]
    ring
  -- Integrality and exponential growth bound on z n = zetaCoeff N_scaled n
  obtain ⟨a_orb, ha_orb⟩ := torusCount_orbit_decomp f
  have hz_nat_ex : ∀ n : ℕ, ∃ cNat : ℕ, zetaCoeff N_scaled n = (cNat : ℚ) := by
    intro n
    have hbase := zetaCoeff_nat_of_orbits ha_orb n
    obtain ⟨c0, hc0⟩ := hbase
    have hres := congrArg (PowerSeries.coeff n)
      (zetaSeries_rescale (q : ℚ) (fun m => (torusCount f m : ℚ)))
    rw [PowerSeries.coeff_rescale, coeff_zetaSeries, coeff_zetaSeries] at hres
    refine ⟨q ^ n * c0, ?_⟩
    change zetaCoeff (fun m => (q : ℚ) ^ (m + 1) * (torusCount f m : ℚ)) n = _
    rw [hres, hc0]
    push_cast; rfl
  let zInt : ℕ → ℤ := fun n => ((Classical.choose (hz_nat_ex n) : ℕ) : ℤ)
  have hz_int : ∀ n : ℕ, zetaCoeff N_scaled n = (zInt n : ℚ) := fun n => by
    dsimp only [zInt]; rw [Int.cast_natCast]; exact Classical.choose_spec (hz_nat_ex n)
  have hz0 : zetaCoeff N_scaled 0 = 1 := zetaCoeff_zero N_scaled
  let C : ℕ := q ^ d
  have hC : 1 ≤ C := Nat.one_le_pow d q (by omega)
  have hz_bound : ∀ n : ℕ, (zInt n).natAbs ≤ C ^ n := by
    intro n
    have hle_N : ∀ m : ℕ, N_scaled m ≤ (C : ℚ) ^ (m + 1) := by
      intro m
      have ht := torusCount_le f m
      dsimp only [N_scaled, C, d]
      have htQ : (torusCount f m : ℚ) ≤ (q : ℚ) ^ (k * (m + 1)) := by exact_mod_cast ht
      calc (q : ℚ) ^ (m + 1) * (torusCount f m : ℚ)
          ≤ (q : ℚ) ^ (m + 1) * (q : ℚ) ^ (k * (m + 1)) :=
            mul_le_mul_of_nonneg_left htQ (by positivity)
        _ = (q : ℚ) ^ (m + 1 + k * (m + 1)) := (pow_add _ _ _).symm
        _ = (q : ℚ) ^ ((k + 1) * (m + 1)) := by congr 1; ring
        _ = ((q ^ (k + 1) : ℕ) : ℚ) ^ (m + 1) := by rw [Nat.cast_pow, ← pow_mul]
    have hle_z := (zetaCoeff_le_pow (N := N_scaled) (C := (C : ℚ))
      (fun m => ⟨by dsimp [N_scaled]; positivity, hle_N m⟩) n).2
    rw [hz_int n] at hle_z
    have hnat : Classical.choose (hz_nat_ex n) ≤ C ^ n := by
      have : ((Classical.choose (hz_nat_ex n) : ℕ) : ℚ) ≤ ((C ^ n : ℕ) : ℚ) := by
        simpa [zInt] using hle_z
      exact_mod_cast this
    simpa [zInt] using hnat
  -- Match PowerSeries.mk (fun n => (zInt n : KExt p L)) with zetaSeries (algebraMap ℚ (KExt p L) ∘ N_scaled)
  have hmk_eq : PowerSeries.mk (fun n => (zInt n : KExt p L)) =
      zetaSeries (fun m => algebraMap ℚ (KExt p L) (N_scaled m)) := by
    rw [← zetaSeries_map (algebraMap ℚ (KExt p L)) N_scaled]
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_map, coeff_zetaSeries, hz_int n, map_intCast]
  have hratio : E₂ * PowerSeries.mk (fun n => (zInt n : KExt p L)) = E₁ := by
    rw [hmk_eq]; exact hratio_zeta
  -- Apply Borel-Dwork Rationality Criterion!
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have he1 : 1 ≤ p - 1 := by omega
  obtain ⟨P, Q, hP0, hQ0, hPQ⟩ := rational_of_entire_ratio
    (z := zetaCoeff N_scaled) (zInt := zInt) hz_int hz0 hC hz_bound
    (K := KExt p L) (v := vpi) hp2 he1
    vpi_zero (by rw [vpi_one]) vpi_neg vpi_add (fun x y => (vpi_mul x y).ge)
    vpi_int_bound E₁ E₂ hE2_0 hE1_entire hE2_entire hratio
  -- Deduce HasSpec N_scaled, then rescale by q to get HasSpec (torusCount f)!
  have hspec_scaled : HasSpec N_scaled := hasSpec_of_rational P Q hP0 hQ0 hPQ
  exact hasSpec_scale hq_pos.ne' hspec_scaled

end
end DworkFinal

/-- Dwork's Rationality Theorem for the nonvanishing locus of a polynomial over a finite field. -/
theorem OMA.solution : OMA.R_arxiv_2501_12623_R1_H2_R2.H1 := by
  classical
  intro F _ _ n p
  have hspec : DworkProof.HasSpec (fun m =>
      let R := (Polynomial.X ^ (Fintype.card F ^ (m + 1)) - Polynomial.X : Polynomial F)
      ∑ x : Fin n → ↥(R.rootSet (AlgebraicClosure F)),
        if MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) (fun i => (x i).val) p ≠ 0
        then (1 : ℚ) else 0) := by
    have heq : (fun m =>
        let R := (Polynomial.X ^ (Fintype.card F ^ (m + 1)) - Polynomial.X : Polynomial F)
        ∑ x : Fin n → ↥(R.rootSet (AlgebraicClosure F)),
          if MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) (fun i => (x i).val) p ≠ 0
          then (1 : ℚ) else 0) =
        fun m => ∑ S : Finset (Fin n),
          let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
          let fS : MvPolynomial (Fin S.card) F :=
            MvPolynomial.aeval (fun i : Fin n =>
              if h : i ∈ S then MvPolynomial.X (e.symm ⟨i, h⟩) else 0) p
          (DworkProof.torusCount fS m : ℚ) := by
      funext m; exact DworkProof.affine_eq_sum_torus p m
    rw [heq]
    exact DworkProof.hasSpec_sum Finset.univ _ (fun S _ => DworkFinal.torus_hasSpec _)
  exact hspec

