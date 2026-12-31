import OMAStatements.S_mo_426472
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
/-!
# Symmetric prime pairs via fixed local factors and a four-prime moment

Z(n) counts positive radii up to log(n)^(2+ε), divided by log(n)^ε.
For the usual singular series the conditional mean of Z given n modulo
the product of the primes up to z is W(z,n) below. A first moment in
fixed progressions suffices to correlate Z against this periodic weight.
The remaining new prime estimate is an upper bound for distinct radii:
Z(n)² - u(n)*Z(n) counts ordered pairs of distinct radii with the
corresponding squared normalization. The diagonal is disposed of
separately. No estimate for an individual center is required.
-/

namespace OMA.R_mo_426472_R1

open Finset Filter Topology

/-- Fixed-modulus first moment. At z=0 this just asks for mean 2.
The version for general fixed z compares the first moment with a
periodic function, with no uniformity in z. -/
def H1 : Prop :=
  RiemannHypothesis → ∀ ε : ℝ, 0 < ε →
  let u := fun n : ℕ => ((Real.log n)^ε)⁻¹
  let R := fun n : ℕ => u n *
    (((Icc 1 n).filter fun r : ℕ => (r : ℝ) ≤ (Real.log n)^((2:ℝ)+ε)
      ∧ (n-r).Prime ∧ (n+r).Prime).card : ℝ)
  let W := fun (z n : ℕ) => (2 : ℝ) *
    ∏ p ∈ (Icc 3 z).filter Nat.Prime,
      if p ∣ n then (p : ℝ) / (p-1) else 1 - 1 / ((p : ℝ)-1)^2
  ∀ z : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
    |(∑ n ∈ Icc 2 N, W z n * R n) - (∑ n ∈ Icc 2 N, (W z n)^2)| ≤ δ*N

/-- Upper bound for the four-prime sum, with no diagonal.
The cutoff on the singular series may depend on the desired error,
but is independent of the length N of the sum. -/
def H2 : Prop :=
  RiemannHypothesis → ∀ ε : ℝ, 0 < ε →
  let u := fun n : ℕ => ((Real.log n)^ε)⁻¹
  let R := fun n : ℕ => u n *
    (((Icc 1 n).filter fun r : ℕ => (r : ℝ) ≤ (Real.log n)^((2:ℝ)+ε)
      ∧ (n-r).Prime ∧ (n+r).Prime).card : ℝ)
  let W := fun (z n : ℕ) => (2 : ℝ) *
    ∏ p ∈ (Icc 3 z).filter Nat.Prime,
      if p ∣ n then (p : ℝ) / (p-1) else 1 - 1 / ((p : ℝ)-1)^2
  ∀ δ : ℝ, 0 < δ → ∃ z : ℕ, ∀ᶠ N : ℕ in atTop,
    (∑ n ∈ Icc 2 N, ((R n)^2 - u n * R n)) ≤
      (∑ n ∈ Icc 2 N, (W z n)^2) + δ*N

/-- A uniform lower bound on every finite singular series. -/
def H3 : Prop :=
  let W := fun (z n : ℕ) => (2 : ℝ) *
    ∏ p ∈ (Icc 3 z).filter Nat.Prime,
      if p ∣ n then (p : ℝ) / (p-1) else 1 - 1 / ((p : ℝ)-1)^2
  ∀ z n : ℕ, 1 ≤ W z n

/-- Removing the repeated-radius term from a normalized second
moment only requires a bounded first moment and vanishing weight. -/
def H4 : Prop :=
  ∀ u R : ℕ → ℝ, Tendsto u atTop (𝓝 0) → (∀ n, 0 ≤ R n) →
    (∀ᶠ N : ℕ in atTop, (∑ n ∈ Icc 2 N, R n) ≤ 3 * (N : ℝ)) →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, (∑ n ∈ Icc 2 N, u n * R n) ≤ δ*N

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_426472.main := by
  intro first four lower diagonal rh _ ε he
  refine ⟨1,one_pos,?_⟩
  classical
  let u := fun n : ℕ => ((Real.log n)^ε)⁻¹
  let R := fun n : ℕ => u n *
    (((Icc 1 n).filter fun r : ℕ => (r : ℝ) ≤ (Real.log n)^((2:ℝ)+ε)
      ∧ (n-r).Prime ∧ (n+r).Prime).card : ℝ)
  let W := fun (z n : ℕ) => (2 : ℝ) *
    ∏ p ∈ (Icc 3 z).filter Nat.Prime,
      if p ∣ n then (p : ℝ) / (p-1) else 1 - 1 / ((p : ℝ)-1)^2
  have hu : Tendsto u atTop (𝓝 0) :=
    ((tendsto_rpow_atTop he).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
  have hR (n : ℕ) : 0 ≤ R n := by
    have hn := Nat.cast_nonneg (α := ℝ) n
    have hl : 0 ≤ Real.log n := by
      rcases n with _|n
      · simp
      · exact Real.log_nonneg (by simp)
    unfold R u
    positivity
  have hb : ∀ᶠ N : ℕ in atTop, (∑ n ∈ Icc 2 N, R n) ≤ 3 * (N : ℝ) := by
    filter_upwards [first rh ε he 0 1 one_pos] with N h
    change |(∑ n ∈ Icc 2 N, W 0 n * R n) - (∑ n ∈ Icc 2 N, (W 0 n)^2)| ≤ 1 * N at h
    have w (n : ℕ) : W 0 n = 2 := by simp [W]
    simp_rw [w, ← Finset.mul_sum, sum_const, nsmul_eq_mul] at h
    have hcard : ((Icc 2 N).card : ℝ) ≤ N := by
      norm_cast
      rw [Nat.card_Icc]
      omega
    linarith [(abs_le.mp h).2, Nat.cast_nonneg (α := ℝ) N]
  rw [Metric.tendsto_nhds]
  intro δ hd
  have hp : 0 < δ/5 := by linarith
  obtain ⟨z,hz⟩ := four rh ε he _ hp
  filter_upwards [first rh ε he z _ hp, hz, diagonal u R hu hR hb _ hp,
    eventually_ge_atTop 2] with N h1 h2 h3 hN
  change |(∑ n ∈ Icc 2 N, W z n * R n) - (∑ n ∈ Icc 2 N, (W z n)^2)| ≤ δ/5*N at h1
  change (∑ n ∈ Icc 2 N, ((R n)^2 - u n * R n)) ≤
    (∑ n ∈ Icc 2 N, (W z n)^2) + δ/5*N at h2
  have err : (∑ n ∈ Icc 2 N, (W z n - R n)^2) ≤ 4*(δ/5*N) := by
    simp_rw [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [sum_sub_distrib] at h2
    linarith [(abs_le.mp h1).1]
  let E := (Icc 2 N).filter fun n : ℕ => 1 * Real.log (n:ℝ) ^ (2 + ε) <
    ((sInf {r : ℕ | r ≤ n ∧ (n-r).Prime ∧ (n+r).Prime} : ℕ) : ℝ)
  have hcard : (E.card : ℝ) ≤ ∑ n ∈ Icc 2 N, (W z n - R n)^2 := by
    calc
      _ = ∑ _n ∈ E, (1:ℝ) := by simp
      _ ≤ ∑ n ∈ E, (W z n - R n)^2 := by
        apply sum_le_sum
        intro n hn
        have hn' := (mem_filter.mp hn).2
        have zero : R n = 0 := by
          have hz' : (Icc 1 n).filter (fun r : ℕ => (r:ℝ) ≤ (Real.log n)^((2:ℝ)+ε)
              ∧ (n-r).Prime ∧ (n+r).Prime) = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro r hr
            obtain ⟨h,hle,hp',hq⟩ := mem_filter.mp hr
            have hx : sInf {t : ℕ | t ≤ n ∧ (n-t).Prime ∧ (n+t).Prime} ≤ r :=
              Nat.sInf_le ⟨(mem_Icc.mp h).2,hp',hq⟩
            have hx' := Nat.cast_le (α := ℝ) |>.mpr hx
            exact (not_lt_of_ge (hx'.trans hle)) (by simpa only [one_mul] using hn')
          simp [R,hz']
        rw [zero,sub_zero]
        have hw : 1 ≤ W z n := lower z n
        nlinarith
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
  change dist ((E.card : ℝ) / N) 0 < δ
  have np : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ np]
  linarith [mul_pos hd np]

end OMA.R_mo_426472_R1
