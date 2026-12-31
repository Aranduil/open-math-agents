import OMAReductions.R_DirichletCharacter_distinct_prop_lt_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split the second-moment upper bound for the tapered Montgomery-Taylor matrix of a primitive
Dirichlet L-function into four modular analytic inputs:
1. `H1`: Riemann-von Mangoldt asymptotic and local zero count for primitive `L(s, χ)`.
2. `H2`: Explicit formula matrix identity `G = D` for `q = 1` (`riemannZeta`) and any `0 < band < 1`.
3. `H3`: Explicit formula matrix identity `G = D` for `1 < q` and any `0 < band < 1`.
4. `H4`: Prime-side second-moment upper bound and zero-side tail bound for all primitive `χ`.
The reflection symmetry and finite matrix trace identity `entrywise A i j = n2⁻¹ * Az i j` are
proved directly inside this reduction. All four steps are proved in this same run.
-/

namespace OMA.R_DirichletCharacter_distinct_prop_lt_R1_H1_R1_H1_R1_H3_R1

open Real Filter ZetaZeros MeasureTheory Set DirichletCharacter
open scoped Classical Matrix ComplexConjugate ArithmeticFunction BigOperators Topology

def H1 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
  let f := χ.LFunction
  (∃ C b : ℝ, ∀ T ≥ b, |(N f T (2 * T) : ℝ) - T / (2 * π) * (log (q * T / (2 * π)) + 2 * log 2 - 1)| ≤ C * log T) ∧
  (∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, (N f t (t + 1) : ℝ) ≤ A * log (|t| + 3))

def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
  q = 1 →
  let f := χ.LFunction
  ∀ band : ℝ, 0 < band → band < 1 →
  ∀ᶠ T : ℝ in atTop,
    let scale := log (T / (2 * π))
    let width := band * scale
    let grid := ⌊T * width / (2 * π)⌋₊
    let g (u : ℝ) := √(cos (√2 * u / scale)) * smoothTransition (width / 2 - |u|)
    let F (z : ℂ) := ∫ u : ℝ, (g u : ℂ) * Complex.exp (Complex.I * z * u)
    let t (i : Fin grid) : ℝ := T + 2 * π * i.val / width
    let r (z : ℂ) := (z - 1 / 2) / Complex.I
    let S := {z : ℂ | f z = 0 ∧ 0 < z.re ∧ z.re < 1}
    let G : Matrix (Fin grid) (Fin grid) ℂ := fun i j =>
      ∑' z : S, (analyticOrderNatAt f z : ℂ) * F (r z - t i) * F (r z - t j)
    let μ (r : ℝ) := 1 / (2 * π) * (Complex.digamma (1 / 4 + Complex.I * r / 2)).re - log π / (2 * π)
    let U (r : ℝ) := let s : ℂ := 1 / 2 + Complex.I * r
      1 / (2 * π * (1 / 4 + r ^ 2)) + 1 / π * (((exp width : ℂ) ^ s - 1) / s).re
    let P (r : ℝ) := -(1 / π) * ∑ n ∈ Finset.Ioc 0 ⌊exp width⌋₊, Λ n / √n * cos (r * log n)
    let ν (r : ℝ) := μ r + U r + P r
    let R (i : Fin grid) (r : ℝ) := (F (r - t i : ℝ)).re
    let D : Matrix (Fin grid) (Fin grid) ℂ := fun i j => ↑(∫ r, R i r * R j r * ν r)
    G = D

def H3 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
  1 < q →
  let f := χ.LFunction
  ∀ band : ℝ, 0 < band → band < 1 →
  ∀ᶠ T : ℝ in atTop,
    let scale := log (T / (2 * π))
    let width := band * scale
    let grid := ⌊T * width / (2 * π)⌋₊
    let g (u : ℝ) := √(cos (√2 * u / scale)) * smoothTransition (width / 2 - |u|)
    let F (z : ℂ) := ∫ u : ℝ, (g u : ℂ) * Complex.exp (Complex.I * z * u)
    let t (i : Fin grid) : ℝ := T + 2 * π * i.val / width
    let r (z : ℂ) := (z - 1 / 2) / Complex.I
    let S := {z : ℂ | f z = 0 ∧ 0 < z.re ∧ z.re < 1}
    let G : Matrix (Fin grid) (Fin grid) ℂ := fun i j =>
      ∑' z : S, (analyticOrderNatAt f z : ℂ) * F (r z - t i) * F (r z - t j)
    let κ : ℕ := if χ.Even then 0 else 1
    let μ (r : ℝ) := 1 / (2 * π) * (log (q / π) + (Complex.digamma (1 / 4 + (κ : ℂ) / 2 + Complex.I * r / 2)).re)
    let P (r : ℝ) := -(1 / π) * (∑ n ∈ Finset.Ioc 0 ⌊exp width⌋₊,
      (Λ n : ℂ) * χ (n : ZMod q) * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * r)).re
    let ν (r : ℝ) := μ r + P r
    let R (i : Fin grid) (r : ℝ) := (F (r - t i : ℝ)).re
    let D : Matrix (Fin grid) (Fin grid) ℂ := fun i j => ↑(∫ r, R i r * R j r * ν r)
    G = D


def H4 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
  let f := χ.LFunction
  ((∃ C b : ℝ, ∀ T ≥ b, |(N f T (2 * T) : ℝ) - T / (2 * π) * (log (q * T / (2 * π)) + 2 * log 2 - 1)| ≤ C * log T) ∧
   (∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, (N f t (t + 1) : ℝ) ≤ A * log (|t| + 3))) →
  ∀ δ : ℝ, 0 < δ → ∀ lower : ℝ, 0 < lower → lower < 1 →
  ∃ band : ℝ, lower < band ∧ band < 1 ∧
  ∀ ε : ℝ, 0 < ε →
  ∀ᶠ T : ℝ in atTop,
    let s := log (T / (2 * π)); let w := band * s; let d := ⌊T * w / (2 * π)⌋₊
    let g u := √(cos (√2 * u / s)) * smoothTransition (w / 2 - |u|)
    let F (z : ℂ) := ∫ u : ℝ, (g u : ℂ) * Complex.exp (Complex.I * z * u)
    let t (i : Fin d) : ℝ := T + 2 * π * i.val / w
    let r (z : ℂ) := (z - 1 / 2) / Complex.I
    let S := {z : ℂ | f z = 0 ∧ 0 < z.re ∧ z.re < 1}
    let J := nontrivialZeros f (T - √T) (2 * T + √T)
    let κ : ℕ := if χ.Even then 0 else 1
    let ν (x : ℝ) := if q = 1 then
      1 / (2 * π) * (Complex.digamma (1 / 4 + Complex.I * x / 2)).re - log π / (2 * π) +
      (1 / (2 * π * (1 / 4 + x ^ 2)) + 1 / π * (((exp w : ℂ) ^ (1 / 2 + Complex.I * x) - 1) / (1 / 2 + Complex.I * x)).re) +
      -(1 / π) * ∑ n ∈ Finset.Ioc 0 ⌊exp w⌋₊, Λ n / √n * cos (x * log n)
    else
      1 / (2 * π) * (log (q / π) + (Complex.digamma (1 / 4 + (κ : ℂ) / 2 + Complex.I * x / 2)).re) +
      -(1 / π) * (∑ n ∈ Finset.Ioc 0 ⌊exp w⌋₊, (Λ n : ℂ) * χ (n : ZMod q) * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * x)).re
    let n2 := w * ∫ u : ℝ, g u ^ 2
    0 < n2 ∧
    (n2⁻¹) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, (∫ x, (F (x - t i : ℝ)).re * (F (x - t j : ℝ)).re * ν x) ^ 2 ≤
      (montgomeryTaylorConst⁻¹ + δ) * N f T (2 * T) ∧
    (n2⁻¹) ^ 2 * ∑ i : Fin d, ∑ j : Fin d,
      ‖(∑' z : S, (analyticOrderNatAt f z : ℂ) * F (r z - t i) * F (r z - t j)) -
        ∑ᶠ z ∈ J, (analyticOrderNatAt f z : ℂ) * F (r z - t i) * F (r z - t j)‖ ^ 2 ≤
      ε * N f T (2 * T)

section Helpers

private lemma tendsto_conj_nhds (w : ℂ) :
    Filter.Tendsto (fun z => conj z) (nhds (conj w)) (nhds w) := by
  have h := (Complex.continuous_conj).tendsto (conj w)
  rwa [Complex.conj_conj] at h

private lemma analyticAt_conj_conj {f : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f w) :
    AnalyticAt ℂ (fun z => conj (f (conj z))) (conj w) := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hf ⊢
  filter_upwards [(tendsto_conj_nhds w).eventually hf] with z hz
  have h2 := hz.conj_conj
  rw [Complex.conj_conj] at h2
  exact h2

theorem analyticOrderAt_conj_conj (f : ℂ → ℂ) (w : ℂ) :
    analyticOrderAt (fun z => conj (f (conj z))) (conj w) = analyticOrderAt f w := by
  by_cases hf : AnalyticAt ℂ f w
  · by_cases htop : analyticOrderAt f w = ⊤
    · rw [htop, analyticOrderAt_eq_top]
      filter_upwards [(tendsto_conj_nhds w).eventually (analyticOrderAt_eq_top.mp htop)] with z hz
      simp [hz]
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hn]
      rw [Eq.comm, hf.analyticOrderAt_eq_natCast] at hn
      obtain ⟨g, hg, hgne, hfg⟩ := hn
      rw [(analyticAt_conj_conj hf).analyticOrderAt_eq_natCast]
      refine ⟨fun z => conj (g (conj z)), analyticAt_conj_conj hg, by simpa using hgne, ?_⟩
      filter_upwards [(tendsto_conj_nhds w).eventually hfg] with z hz
      have : conj (f (conj z)) = conj ((conj z - w) ^ n * g (conj z)) := by rw [hz]; rfl
      rw [this]
      simp only [map_mul, map_pow, map_sub, Complex.conj_conj]
      rfl
  · have hf' : ¬ AnalyticAt ℂ (fun z => conj (f (conj z))) (conj w) := by
      intro hcon
      apply hf
      have h2 := analyticAt_conj_conj hcon
      rw [Complex.conj_conj] at h2
      exact h2.congr (Filter.Eventually.of_forall fun u => by
        simp only [Complex.conj_conj])
    rw [analyticOrderAt_of_not_analyticAt hf, analyticOrderAt_of_not_analyticAt hf']
theorem analyticOrderAt_zeta_conj {w : ℂ} (hw : w ≠ 1) :
    analyticOrderAt riemannZeta (conj w) = analyticOrderAt riemannZeta w := by
  have hne : conj w ≠ 1 := by
    intro h
    have h2 := congrArg (starRingEnd ℂ) h
    simp only [Complex.conj_conj, map_one] at h2
    exact hw h2
  have hcong : (fun z => conj (riemannZeta (conj z))) =ᶠ[nhds (conj w)] riemannZeta := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hne :
      conj w ∈ ({(1 : ℂ)}ᶜ))] with z hz
    rw [riemannZeta_conj, Complex.conj_conj]
  calc analyticOrderAt riemannZeta (conj w)
      = analyticOrderAt (fun z => conj (riemannZeta (conj z))) (conj w) :=
        (analyticOrderAt_congr hcong).symm
    _ = analyticOrderAt riemannZeta w := analyticOrderAt_conj_conj _ _

private lemma analyticOrderAt_zeta_one_sub {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    analyticOrderAt riemannZeta (1 - w) = analyticOrderAt riemannZeta w := by
  let E : ℂ → ℂ := fun s =>
    2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos ((Real.pi : ℂ) * s / 2)
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, not_or]
    exact ⟨two_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero⟩
  have hEne : E w ≠ 0 := by
    have hsne : ∀ m : ℕ, w ≠ -m := fun m h => by
      rw [h] at h0; simp only [Complex.neg_re, Complex.natCast_re] at h0
      exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))) h0
    have hcpow : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero h2pi]; exact Complex.exp_ne_zero _
    have hcos : Complex.cos ((Real.pi : ℂ) * w / 2) ≠ 0 := by
      intro hc; rw [Complex.cos_eq_zero_iff] at hc; obtain ⟨k, hk⟩ := hc
      have hπ : ((Real.pi : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h2 : (Real.pi : ℂ) * w = (Real.pi : ℂ) * (2 * (k : ℂ) + 1) := by linear_combination (2 : ℂ) * hk
      have hs_eq : w = ((2 * k + 1 : ℤ) : ℂ) := by
        rw [mul_left_cancel₀ hπ h2]; push_cast; ring
      rw [hs_eq, Complex.intCast_re] at h0 h1
      have h0' : (0 : ℤ) < 2 * k + 1 := by exact_mod_cast h0
      have h1' : (2 * k + 1 : ℤ) < 1 := by exact_mod_cast h1
      omega
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hcpow) (Complex.Gamma_ne_zero hsne)) hcos
  have hEan : AnalyticAt ℂ E w := by
    have h1a : AnalyticAt ℂ (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) w := by
      rw [Complex.analyticAt_iff_eventually_differentiableAt]
      filter_upwards with z
      exact (differentiableAt_id.neg).const_cpow (Or.inl h2pi)
    have h2a : AnalyticAt ℂ Complex.Gamma w := by
      rw [Complex.analyticAt_iff_eventually_differentiableAt]
      have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen.mem_nhds h0] with z hz
      refine Complex.differentiableAt_Gamma z fun m h => ?_
      rw [h] at hz; simp only [Complex.neg_re, Complex.natCast_re] at hz
      exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))) hz
    have h3a : AnalyticAt ℂ (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2)) w := by
      have hlin : AnalyticAt ℂ (fun z : ℂ => (Real.pi : ℂ) * z / 2) w := by
        apply AnalyticAt.div_const
        exact analyticAt_const.mul analyticAt_id
      exact Complex.analyticAt_cos.comp hlin
    exact ((analyticAt_const.mul h1a).mul h2a).mul h3a
  have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hev : (riemannZeta ∘ (fun z : ℂ => 1 - z)) =ᶠ[nhds w] (E * riemannZeta) := by
    filter_upwards [hopen.mem_nhds ⟨h0, h1⟩] with z hz
    have hzne : ∀ n : ℕ, z ≠ -n := fun n h => by
      rw [h] at hz; simp only [Complex.neg_re, Complex.natCast_re] at hz
      exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))) hz.1
    have hzne1 : z ≠ 1 := fun h => by
      rw [h] at hz; simp only [Complex.one_re] at hz; exact lt_irrefl 1 hz.2
    show riemannZeta (1 - z) = E z * riemannZeta z
    rw [riemannZeta_one_sub hzne hzne1]
  have hg : AnalyticAt ℂ (fun z : ℂ => 1 - z) w := analyticAt_const.sub analyticAt_id
  have hg' : deriv (fun z : ℂ => 1 - z) w ≠ 0 := by rw [deriv_const_sub]; simp
  have hζw : AnalyticAt ℂ riemannZeta w := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    have hne1 : w ≠ 1 := fun h => by rw [h] at h1; simp at h1
    filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hne1 : w ∈ ({(1 : ℂ)}ᶜ))] with z hz
    exact differentiableAt_riemannZeta (by simpa using hz)
  calc analyticOrderAt riemannZeta (1 - w)
      = analyticOrderAt (riemannZeta ∘ (fun z : ℂ => 1 - z)) w := by
        rw [analyticOrderAt_comp_of_deriv_ne_zero hg hg']
    _ = analyticOrderAt (E * riemannZeta) w := analyticOrderAt_congr hev
    _ = analyticOrderAt E w + analyticOrderAt riemannZeta w := analyticOrderAt_mul hEan hζw
    _ = analyticOrderAt riemannZeta w := by rw [hEan.analyticOrderAt_eq_zero.mpr hEne, zero_add]

private lemma zeta_symm {ρ : ℂ} (h0 : riemannZeta ρ = 0) (hr0 : 0 < ρ.re) (hr1 : ρ.re < 1) :
    riemannZeta (1 - conj ρ) = 0 ∧
    analyticOrderNatAt riemannZeta (1 - conj ρ) = analyticOrderNatAt riemannZeta ρ ∧
    1 ≤ analyticOrderNatAt riemannZeta ρ := by
  have hρne : ∀ n : ℕ, ρ ≠ -n := fun n h => by
    rw [h] at hr0; simp only [Complex.neg_re, Complex.natCast_re] at hr0
    exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))) hr0
  have hρne1 : ρ ≠ 1 := fun h => by rw [h] at hr1; simp at hr1
  have h1subne : (1 : ℂ) - ρ ≠ 1 := fun h => by
    have : ρ = 0 := by simpa using congrArg (fun z => (1 : ℂ) - z) h
    rw [this] at hr0; simp at hr0
  have hrefl : (1 : ℂ) - conj ρ = conj (1 - ρ) := by rw [map_sub, map_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hrefl, riemannZeta_conj, riemannZeta_one_sub hρne hρne1, h0]; simp
  · unfold analyticOrderNatAt
    rw [hrefl, analyticOrderAt_zeta_conj h1subne, analyticOrderAt_zeta_one_sub hr0 hr1]
  · have hUopen : IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
    have hUconn : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) := by
      have hconn : IsConnected ({(1 : ℂ)}ᶜ : Set ℂ) :=
        (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ))
      exact hconn.isPreconnected
    have hUan : AnalyticOnNhd ℂ riemannZeta ({(1 : ℂ)}ᶜ : Set ℂ) := by
      intro z hz
      rw [Complex.analyticAt_iff_eventually_differentiableAt]
      filter_upwards [hUopen.mem_nhds hz] with w hw
      exact differentiableAt_riemannZeta (by simpa using hw)
    have h2mem : (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by norm_num
    have hρmem : ρ ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by simpa using hρne1
    have h2ne : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by norm_num)
    have hne0 : analyticOrderAt riemannZeta ρ ≠ 0 :=
      (hUan ρ hρmem).analyticOrderAt_ne_zero.mpr h0
    have hnetop : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
      refine hUan.analyticOrderAt_ne_top_of_isPreconnected hUconn h2mem hρmem ?_
      rw [(hUan 2 h2mem).analyticOrderAt_eq_zero.mpr h2ne]
      exact ENat.zero_ne_top
    unfold analyticOrderNatAt
    rcases h : analyticOrderAt riemannZeta ρ with _ | n
    · exact absurd h hnetop
    · rcases n with _ | n
      · exact absurd h hne0
      · exact Nat.succ_le_succ (Nat.zero_le n)

section SeamLHelpers
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
lemma ne_one_of_primitive (hq : 1 < q) (hprim : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  rw [DirichletCharacter.IsPrimitive, h, conductor_one] at hprim
  omega
omit [NeZero q] in
lemma inv_ne_one (hχ1 : χ ≠ 1) : χ⁻¹ ≠ 1 := by
  simpa [inv_eq_one] using hχ1
lemma LFunction_two_ne_zero (hχ1 : χ ≠ 1) : χ.LFunction 2 ≠ 0 :=
  LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by norm_num)
lemma LFunction_analyticOnNhd (hχ1 : χ ≠ 1) : AnalyticOnNhd ℂ χ.LFunction univ :=
  (differentiable_LFunction hχ1).differentiableOn.analyticOnNhd isOpen_univ
private lemma LFunction_conj_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    conj ((χ⁻¹).LFunction s) = χ.LFunction (conj s) := by
  have hs' : (1 : ℝ) < (conj s).re := by rwa [Complex.conj_re]
  rw [LFunction_eq_LSeries _ hs, LFunction_eq_LSeries _ hs']
  unfold LSeries
  calc (starRingEnd ℂ) (∑' n, LSeries.term (fun x : ℕ => (χ⁻¹) (x : ZMod q)) s n)
      = ∑' n, star (LSeries.term (fun x : ℕ => (χ⁻¹) (x : ZMod q)) s n) := tsum_star
    _ = ∑' n, LSeries.term (fun x : ℕ => χ (x : ZMod q)) ((starRingEnd ℂ) s) n := by
        congr 1
        funext n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [LSeries.term]
        · have harg : ((n : ℂ)).arg ≠ Real.pi := by
            rw [Complex.natCast_arg]
            exact Ne.symm Real.pi_ne_zero
          have hpow : (n : ℂ) ^ (conj s) = conj ((n : ℂ) ^ s) := by
            have h := Complex.cpow_conj (n : ℂ) s harg
            rwa [Complex.conj_natCast] at h
          have hcoef : star ((χ⁻¹) ((n : ℕ) : ZMod q)) = χ ((n : ℕ) : ZMod q) := by
            have h := MulChar.star_apply' χ ((n : ℕ) : ZMod q)
            have h2 := congrArg star h
            rw [star_star] at h2
            exact h2.symm
          simp only [LSeries.term, hn.ne', if_false, star_div₀]
          rw [hcoef]
          simp only [← starRingEnd_apply]
          rw [hpow]
theorem LFunction_conj (hχ1 : χ ≠ 1) (s : ℂ) :
    χ.LFunction (conj s) = conj ((χ⁻¹).LFunction s) := by
  have hL : AnalyticOnNhd ℂ χ.LFunction univ := LFunction_analyticOnNhd hχ1
  have hLt : AnalyticOnNhd ℂ (fun z => conj ((χ⁻¹).LFunction (conj z))) univ := by
    refine DifferentiableOn.analyticOnNhd (fun z _ => ?_) isOpen_univ
    have hd : DifferentiableAt ℂ (χ⁻¹).LFunction (conj z) :=
      (differentiable_LFunction (inv_ne_one hχ1)) _
    have h3 := hd.conj_conj
    rw [Complex.conj_conj] at h3
    exact h3.differentiableWithinAt
  have hagree : χ.LFunction =ᶠ[nhds (2 : ℂ)] (fun z => conj ((χ⁻¹).LFunction (conj z))) := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
    filter_upwards [hopen.mem_nhds h2] with z hz
    rw [LFunction_conj_of_one_lt_re (show (1:ℝ) < ((starRingEnd ℂ) z).re by simpa using hz),
      Complex.conj_conj]
  have heq := hL.eqOn_of_preconnected_of_eventuallyEq hLt isPreconnected_univ
    (mem_univ (2 : ℂ)) hagree
  have := heq (mem_univ (conj s))
  simpa using this
theorem analyticOrderAt_LFunction_conj (hχ1 : χ ≠ 1) (w : ℂ) :
    analyticOrderAt χ.LFunction (conj w) = analyticOrderAt (χ⁻¹).LFunction w := by
  have hcong : (fun z => conj ((χ⁻¹).LFunction (conj z))) =ᶠ[nhds (conj w)] χ.LFunction := by
    filter_upwards with z
    rw [show z = conj (conj z) from (Complex.conj_conj z).symm, LFunction_conj hχ1 (conj z)]
    simp
  calc analyticOrderAt χ.LFunction (conj w)
      = analyticOrderAt (fun z => conj ((χ⁻¹).LFunction (conj z))) (conj w) :=
        (analyticOrderAt_congr hcong).symm
    _ = analyticOrderAt (χ⁻¹).LFunction w := analyticOrderAt_conj_conj _ _
omit [NeZero q] in
lemma gammaFactor_analyticAt {w : ℂ} (h0 : 0 < w.re) :
    AnalyticAt ℂ (gammaFactor χ) w ∧ gammaFactor χ w ≠ 0 := by
  have key : ∀ a : ℂ, 0 < (w + a).re → AnalyticAt ℂ (fun z => Complex.Gammaℝ (z + a)) w ∧
      Complex.Gammaℝ (w + a) ≠ 0 := by
    intro a ha
    constructor
    · have hπ : AnalyticAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-(z + a) / 2)) w := by
        rw [Complex.analyticAt_iff_eventually_differentiableAt]
        filter_upwards with z
        exact (((differentiableAt_id.add_const a).neg).div_const 2).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      have hΓ : AnalyticAt ℂ (fun z : ℂ => Complex.Gamma ((z + a) / 2)) w := by
        rw [Complex.analyticAt_iff_eventually_differentiableAt]
        have hopen : IsOpen {z : ℂ | 0 < (z + a).re} := by
          have : Continuous fun z : ℂ => (z + a).re :=
            Complex.continuous_re.comp (continuous_add_const a)
          exact isOpen_lt continuous_const this
        filter_upwards [hopen.mem_nhds ha] with z hz
        have hd : DifferentiableAt ℂ Complex.Gamma ((z + a) / 2) := by
          refine Complex.differentiableAt_Gamma _ fun m => ?_
          intro h
          have h2 : z + a = -2 * (m : ℂ) := by
            rw [div_eq_iff (two_ne_zero (α := ℂ))] at h
            rw [h]; ring
          have h3 : (z + a).re = -2 * (m : ℝ) := by
            rw [h2]
            simp [Complex.mul_re]
          rw [h3] at hz
          have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith
        exact hd.comp z ((differentiableAt_id.add_const a).div_const 2)
      have := hπ.mul hΓ
      refine this.congr ?_
      filter_upwards with z
      simp [Complex.Gammaℝ_def]
    · exact Complex.Gammaℝ_ne_zero_of_re_pos ha
  rcases χ.even_or_odd with he | ho
  · have h := key 0 (by simpa using h0)
    refine ⟨?_, ?_⟩
    · refine h.1.congr ?_
      filter_upwards with z
      simp [he.gammaFactor_def]
    · simpa [he.gammaFactor_def] using h.2
  · have h := key 1 (by simp only [Complex.add_re, Complex.one_re]; linarith)
    refine ⟨?_, ?_⟩
    · refine h.1.congr ?_
      filter_upwards with z
      simp [ho.gammaFactor_def]
    · simpa [ho.gammaFactor_def] using h.2
lemma completed_eq_gamma_mul_L (hq : 1 < q) {w : ℂ} (h0 : 0 < w.re) :
    completedLFunction χ =ᶠ[nhds w] gammaFactor χ * χ.LFunction := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hopen.mem_nhds h0] with z hz
  have hγ : gammaFactor χ z ≠ 0 := by
    rcases χ.even_or_odd with he | ho
    · simpa [he.gammaFactor_def] using Complex.Gammaℝ_ne_zero_of_re_pos hz
    · have h1 : 0 < (z + 1).re := by
        simp only [Complex.add_re, Complex.one_re]
        linarith [hz]
      simpa [ho.gammaFactor_def] using Complex.Gammaℝ_ne_zero_of_re_pos h1
  have hL := LFunction_eq_completed_div_gammaFactor χ z (Or.inr (by omega : q ≠ 1))
  show completedLFunction χ z = gammaFactor χ z * χ.LFunction z
  rw [hL]
  field_simp
theorem rootNumber_ne_zero (hq : 1 < q) (hprim : χ.IsPrimitive) : rootNumber χ ≠ 0 := by
  intro hW
  have hχ1 := ne_one_of_primitive hq hprim
  have hFE := hprim.completedLFunction_one_sub (-1 : ℂ)
  rw [hW] at hFE
  simp only [mul_zero, zero_mul] at hFE
  have h2 : completedLFunction χ 2 = 0 := by
    have : (1 : ℂ) - (-1) = 2 := by ring
    rwa [this] at hFE
  have hγL := (completed_eq_gamma_mul_L (χ := χ) hq
    (show (0:ℝ) < (2:ℂ).re by norm_num)).self_of_nhds
  rw [h2, Pi.mul_apply] at hγL
  have hγ := (gammaFactor_analyticAt (χ := χ) (show (0:ℝ) < (2:ℂ).re by norm_num)).2
  have hL2 := LFunction_two_ne_zero hχ1
  rcases mul_eq_zero.mp hγL.symm with h | h
  · exact hγ h
  · exact hL2 h
theorem analyticOrderAt_LFunction_one_sub (hq : 1 < q) (hprim : χ.IsPrimitive)
    {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    analyticOrderAt χ.LFunction (1 - w) = analyticOrderAt (χ⁻¹).LFunction w := by
  have hχ1 := ne_one_of_primitive hq hprim
  have hχ1' := inv_ne_one hχ1
  have h0' : 0 < (1 - w).re := by simp [Complex.sub_re]; linarith
  set e : ℂ → ℂ := fun z => (q : ℂ) ^ (z - 1/2) * rootNumber χ with he
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hean : ∀ z : ℂ, AnalyticAt ℂ e z := by
    intro z
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards with x
    exact ((differentiableAt_id.sub_const _).const_cpow (Or.inl hqC)).mul_const _
  have hene : ∀ z : ℂ, e z ≠ 0 := fun z => mul_ne_zero
    (by rw [Complex.cpow_def_of_ne_zero hqC]; exact Complex.exp_ne_zero _)
    (rootNumber_ne_zero hq hprim)
  have hLΛ : ∀ (ψ : DirichletCharacter ℂ q), ψ ≠ 1 → ∀ {z : ℂ}, 0 < z.re →
      analyticOrderAt (completedLFunction ψ) z = analyticOrderAt ψ.LFunction z := by
    intro ψ hψ z hz
    rw [analyticOrderAt_congr (completed_eq_gamma_mul_L (χ := ψ) hq hz)]
    obtain ⟨hγan, hγne⟩ := gammaFactor_analyticAt (χ := ψ) hz
    have hLan : AnalyticAt ℂ ψ.LFunction z := (differentiable_LFunction hψ).analyticAt z
    simp only [analyticOrderAt_mul hγan hLan, hγan.analyticOrderAt_eq_zero.mpr hγne, zero_add]
  have hev : (completedLFunction χ ∘ fun z : ℂ => 1 - z) =ᶠ[nhds w]
      e * completedLFunction χ⁻¹ := by
    filter_upwards with z
    show completedLFunction χ (1 - z) = e z * completedLFunction χ⁻¹ z
    rw [hprim.completedLFunction_one_sub z, he]
  have hg : AnalyticAt ℂ (fun z : ℂ => 1 - z) w := analyticAt_const.sub analyticAt_id
  have hg' : deriv (fun z : ℂ => 1 - z) w ≠ 0 := by
    have : deriv (fun z : ℂ => 1 - z) w = -1 := by
      rw [deriv_const_sub]; simp
    rw [this]; simp
  have hΛan : AnalyticAt ℂ (completedLFunction χ⁻¹) w :=
    (differentiable_completedLFunction hχ1').analyticAt w
  calc analyticOrderAt χ.LFunction (1 - w)
      = analyticOrderAt (completedLFunction χ) (1 - w) := (hLΛ χ hχ1 h0').symm
    _ = analyticOrderAt (completedLFunction χ ∘ fun z : ℂ => 1 - z) w := by
        rw [analyticOrderAt_comp_of_deriv_ne_zero hg hg']
    _ = analyticOrderAt (e * completedLFunction χ⁻¹) w := analyticOrderAt_congr hev
    _ = analyticOrderAt (completedLFunction χ⁻¹) w := by
        simp only [analyticOrderAt_mul (hean w) hΛan,
          (hean w).analyticOrderAt_eq_zero.mpr (hene w), zero_add]
    _ = analyticOrderAt (χ⁻¹).LFunction w := hLΛ χ⁻¹ hχ1' h0

private lemma L_symm (hq : 1 < q) (hprim : χ.IsPrimitive)
    {ρ : ℂ} (h0 : χ.LFunction ρ = 0) (hr0 : 0 < ρ.re) (hr1 : ρ.re < 1) :
    χ.LFunction (1 - conj ρ) = 0 ∧
    analyticOrderNatAt χ.LFunction (1 - conj ρ) = analyticOrderNatAt χ.LFunction ρ ∧
    1 ≤ analyticOrderNatAt χ.LFunction ρ := by
  have hχ1 := ne_one_of_primitive hq hprim
  have hc0 : 0 < (conj ρ).re := by rwa [Complex.conj_re]
  have hc1 : (conj ρ).re < 1 := by rwa [Complex.conj_re]
  refine ⟨?_, ?_, ?_⟩
  · have hLconj : (χ⁻¹).LFunction (conj ρ) = 0 := by
      have := LFunction_conj (inv_ne_one hχ1) ρ
      rw [inv_inv] at this; rw [this, h0, map_zero]
    have hΛ : completedLFunction χ⁻¹ (conj ρ) = 0 := by
      have hγL := (completed_eq_gamma_mul_L (χ := χ⁻¹) hq hc0).self_of_nhds
      rw [hγL, Pi.mul_apply, hLconj, mul_zero]
    have hFE := hprim.completedLFunction_one_sub (conj ρ)
    rw [hΛ, mul_zero] at hFE
    have hre : 0 < (1 - conj ρ).re := by simp [Complex.sub_re]; linarith
    have hγL := (completed_eq_gamma_mul_L (χ := χ) hq hre).self_of_nhds
    rw [hFE, Pi.mul_apply] at hγL
    rcases mul_eq_zero.mp hγL.symm with h | h
    · exact absurd h (gammaFactor_analyticAt (χ := χ) hre).2
    · exact h
  · unfold analyticOrderNatAt
    rw [analyticOrderAt_LFunction_one_sub hq hprim hc0 hc1,
      analyticOrderAt_LFunction_conj (χ := χ⁻¹) (inv_ne_one hχ1) ρ, inv_inv]
  · have han := LFunction_analyticOnNhd hχ1 ρ (mem_univ ρ)
    have hne0 : analyticOrderAt χ.LFunction ρ ≠ 0 := han.analyticOrderAt_ne_zero.mpr h0
    have hnetop : analyticOrderAt χ.LFunction ρ ≠ ⊤ := by
      refine (LFunction_analyticOnNhd hχ1).analyticOrderAt_ne_top_of_isPreconnected
        isPreconnected_univ (mem_univ (2 : ℂ)) (mem_univ ρ) ?_
      rw [(LFunction_analyticOnNhd hχ1 2 (mem_univ _)).analyticOrderAt_eq_zero.mpr
        (LFunction_two_ne_zero hχ1)]
      exact ENat.zero_ne_top
    unfold analyticOrderNatAt
    rcases h : analyticOrderAt χ.LFunction ρ with _ | n
    · exact absurd h hnetop
    · rcases n with _ | n
      · exact absurd h hne0
      · exact Nat.succ_le_succ (Nat.zero_le n)
end SeamLHelpers

private lemma chi_symm {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive)
    {ρ : ℂ} (h0 : χ.LFunction ρ = 0) (hr0 : 0 < ρ.re) (hr1 : ρ.re < 1) :
    χ.LFunction (1 - conj ρ) = 0 ∧
    analyticOrderNatAt χ.LFunction (1 - conj ρ) = analyticOrderNatAt χ.LFunction ρ ∧
    1 ≤ analyticOrderNatAt χ.LFunction ρ := by
  rcases Nat.eq_or_lt_of_le (NeZero.pos q) with hq1 | hqgt
  · subst q
    rw [DirichletCharacter.LFunction_modOne_eq] at h0 ⊢
    exact zeta_symm h0 hr0 hr1
  · exact L_symm hqgt hprim h0 hr0 hr1

private lemma integral_even_exp_cos_sin {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_even : ∀ u, g (-u) = g u) (ω σ : ℝ) :
    let Ival : ℂ := ∫ u : ℝ, (g u : ℂ) * Complex.exp (Complex.I * ((ω : ℂ) - Complex.I * (σ : ℂ)) * (u : ℂ))
    Ival.re = ∫ u : ℝ, g u * Real.cos (ω * u) * Real.cosh (σ * u) ∧
    Ival.im = ∫ u : ℝ, g u * Real.sin (ω * u) * Real.sinh (σ * u) := by
  intro Ival
  have hcf : Continuous (fun u : ℝ => (g u : ℂ) * Complex.exp (Complex.I * ((ω : ℂ) - Complex.I * (σ : ℂ)) * (u : ℂ))) := by
    fun_prop
  have hsf : HasCompactSupport (fun u : ℝ => (g u : ℂ) * Complex.exp (Complex.I * ((ω : ℂ) - Complex.I * (σ : ℂ)) * (u : ℂ))) :=
    (hg_supp.comp_left (Complex.ofReal_zero)).mul_right
  have hint : Integrable (fun u : ℝ => (g u : ℂ) * Complex.exp (Complex.I * ((ω : ℂ) - Complex.I * (σ : ℂ)) * (u : ℂ))) :=
    hcf.integrable_of_hasCompactSupport hsf
  have hexp : ∀ u : ℝ, Complex.exp (Complex.I * ((ω : ℂ) - Complex.I * (σ : ℂ)) * (u : ℂ)) =
      ((Real.exp (σ * u) * Real.cos (ω * u) : ℝ) : ℂ) +
      ((Real.exp (σ * u) * Real.sin (ω * u) : ℝ) : ℂ) * Complex.I := by
    intro u
    have h1 : Complex.I * ((ω : ℂ) - Complex.I * (σ : ℂ)) * (u : ℂ) =
        ((σ * u : ℝ) : ℂ) + ((ω * u : ℝ) : ℂ) * Complex.I := by
      push_cast; linear_combination -(σ * u : ℂ) * Complex.I_sq
    rw [h1, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hre_raw : Ival.re = ∫ u : ℝ, g u * Real.exp (σ * u) * Real.cos (ω * u) := by
    rw [show Ival.re = (Complex.reCLM : ℂ →L[ℝ] ℝ) Ival from rfl,
      ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    change ((g u : ℂ) * Complex.exp (Complex.I * ((ω : ℂ) - Complex.I * (σ : ℂ)) * (u : ℂ))).re = _
    rw [hexp u]; simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, mul_assoc]
  have him_raw : Ival.im = ∫ u : ℝ, g u * Real.exp (σ * u) * Real.sin (ω * u) := by
    rw [show Ival.im = (Complex.imCLM : ℂ →L[ℝ] ℝ) Ival from rfl,
      ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    change ((g u : ℂ) * Complex.exp (Complex.I * ((ω : ℂ) - Complex.I * (σ : ℂ)) * (u : ℂ))).im = _
    rw [hexp u]; simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, mul_one, mul_assoc]
  have hint_c1 : Integrable (fun u : ℝ => g u * Real.exp (σ * u) * Real.cos (ω * u)) :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport ((hg_supp.mul_right).mul_right)
  have hint_c2 : Integrable (fun u : ℝ => g u * Real.exp (-(σ * u)) * Real.cos (ω * u)) :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport ((hg_supp.mul_right).mul_right)
  have hint_s1 : Integrable (fun u : ℝ => g u * Real.exp (σ * u) * Real.sin (ω * u)) :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport ((hg_supp.mul_right).mul_right)
  have hint_s2 : Integrable (fun u : ℝ => -(g u * Real.exp (-(σ * u)) * Real.sin (ω * u))) :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport (((hg_supp.mul_right).mul_right).neg)
  constructor
  · rw [hre_raw]
    have hneg : (∫ u : ℝ, g u * Real.exp (σ * u) * Real.cos (ω * u)) =
        ∫ u : ℝ, g u * Real.exp (-(σ * u)) * Real.cos (ω * u) := by
      rw [← integral_neg_eq_self]; congr 1; ext u; rw [hg_even u, mul_neg, mul_neg, Real.cos_neg]
    have hsum : (∫ u : ℝ, g u * Real.exp (σ * u) * Real.cos (ω * u)) +
        (∫ u : ℝ, g u * Real.exp (-(σ * u)) * Real.cos (ω * u)) =
        2 * ∫ u : ℝ, g u * Real.cos (ω * u) * Real.cosh (σ * u) := by
      rw [← integral_add hint_c1 hint_c2, ← integral_const_mul]
      congr 1; ext u; rw [Real.cosh_eq]; ring
    linarith
  · rw [him_raw]
    have hneg : (∫ u : ℝ, g u * Real.exp (σ * u) * Real.sin (ω * u)) =
        ∫ u : ℝ, -(g u * Real.exp (-(σ * u)) * Real.sin (ω * u)) := by
      rw [← integral_neg_eq_self]; congr 1; ext u; rw [hg_even u, mul_neg, mul_neg, Real.sin_neg]; ring
    have hsum : (∫ u : ℝ, g u * Real.exp (σ * u) * Real.sin (ω * u)) +
        (∫ u : ℝ, -(g u * Real.exp (-(σ * u)) * Real.sin (ω * u))) =
        2 * ∫ u : ℝ, g u * Real.sin (ω * u) * Real.sinh (σ * u) := by
      rw [← integral_add hint_s1 hint_s2, ← integral_const_mul]
      congr 1; ext u; rw [Real.sinh_eq]; ring
    linarith


private lemma F_prod_re_eq {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_even : ∀ u, g (-u) = g u) (z : ℂ) (t₁ t₂ : ℝ) :
    let F (w : ℂ) := ∫ u : ℝ, (g u : ℂ) * Complex.exp (Complex.I * w * (u : ℂ))
    (F ((z - 1 / 2) / Complex.I - (t₁ : ℂ)) * F ((z - 1 / 2) / Complex.I - (t₂ : ℂ))).re =
    (∫ u : ℝ, g u * Real.cos ((z.im - t₁) * u) * Real.cosh ((z.re - 1 / 2) * u)) *
    (∫ u : ℝ, g u * Real.cos ((z.im - t₂) * u) * Real.cosh ((z.re - 1 / 2) * u)) -
    (∫ u : ℝ, g u * Real.sin ((z.im - t₁) * u) * Real.sinh ((z.re - 1 / 2) * u)) *
    (∫ u : ℝ, g u * Real.sin ((z.im - t₂) * u) * Real.sinh ((z.re - 1 / 2) * u)) := by
  intro F
  set I₁ : ℂ := F ((z - 1 / 2) / Complex.I - (t₁ : ℂ))
  set I₂ : ℂ := F ((z - 1 / 2) / Complex.I - (t₂ : ℂ))
  rw [Complex.mul_re]
  have harg (t : ℝ) : (z - 1 / 2) / Complex.I - (t : ℂ) =
      ((z.im - t : ℝ) : ℂ) - Complex.I * ((z.re - 1 / 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [Complex.div_I] <;> ring
  have hI (t : ℝ) : F ((z - 1 / 2) / Complex.I - (t : ℂ)) = ∫ u : ℝ, (g u : ℂ) *
      Complex.exp (Complex.I * (((z.im - t : ℝ) : ℂ) - Complex.I * ((z.re - 1 / 2 : ℝ) : ℂ)) * (u : ℂ)) := by
    simp only [F, harg t]
  obtain ⟨hre₁, him₁⟩ := integral_even_exp_cos_sin hg_cont hg_supp hg_even (z.im - t₁) (z.re - 1 / 2)
  obtain ⟨hre₂, him₂⟩ := integral_even_exp_cos_sin hg_cont hg_supp hg_even (z.im - t₂) (z.re - 1 / 2)
  change I₁.re * I₂.re - I₁.im * I₂.im = _
  rw [show I₁ = _ from hI t₁, show I₂ = _ from hI t₂, hre₁, him₁, hre₂, him₂]

private lemma F_prod_re_reflect {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_even : ∀ u, g (-u) = g u) (z : ℂ) (t₁ t₂ : ℝ) :
    let F (w : ℂ) := ∫ u : ℝ, (g u : ℂ) * Complex.exp (Complex.I * w * (u : ℂ))
    (F (((1 - conj z) - 1 / 2) / Complex.I - (t₁ : ℂ)) * F (((1 - conj z) - 1 / 2) / Complex.I - (t₂ : ℂ))).re =
    (F ((z - 1 / 2) / Complex.I - (t₁ : ℂ)) * F ((z - 1 / 2) / Complex.I - (t₂ : ℂ))).re := by
  intro F
  rw [F_prod_re_eq hg_cont hg_supp hg_even (1 - conj z) t₁ t₂,
    F_prod_re_eq hg_cont hg_supp hg_even z t₁ t₂]
  have hre : (1 - conj z).re - 1 / 2 = -(z.re - 1 / 2) := by simp; ring
  have him : (1 - conj z).im = z.im := by simp
  rw [him, hre]
  have hc (t : ℝ) : (fun u : ℝ => g u * Real.cos ((z.im - t) * u) * Real.cosh (-(z.re - 1 / 2) * u)) =
      fun u : ℝ => g u * Real.cos ((z.im - t) * u) * Real.cosh ((z.re - 1 / 2) * u) := by
    ext u; rw [neg_mul, Real.cosh_neg]
  have hs (t : ℝ) : (fun u : ℝ => g u * Real.sin ((z.im - t) * u) * Real.sinh (-(z.re - 1 / 2) * u)) =
      fun u : ℝ => -(g u * Real.sin ((z.im - t) * u) * Real.sinh ((z.re - 1 / 2) * u)) := by
    ext u; rw [neg_mul, Real.sinh_neg]; ring
  rw [hc t₁, hc t₂, hs t₁, hs t₂, integral_neg, integral_neg, neg_mul_neg]

private lemma trace_Asq_le_sum_Az {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive)
    {band T : ℝ} (hb0 : 0 < band) (hT : 2 * π < T)
    (hn2 : 0 < (band * log (T / (2 * π))) *
      ∫ u : ℝ, (√(cos (√2 * u / log (T / (2 * π)))) * smoothTransition (band * log (T / (2 * π)) / 2 - |u|)) ^ 2)
    (roots fringe : Finset ℂ)
    (hroots : (roots : Set ℂ) = nontrivialZeros χ.LFunction T (2 * T))
    (hfringe : (fringe : Set ℂ) = nontrivialZeros χ.LFunction (T - √T) (2 * T + √T) \ nontrivialZeros χ.LFunction T (2 * T)) :
    let m := analyticOrderNatAt χ.LFunction
    let simple := roots.filter fun z => z.re = 1 / 2 ∧ m z = 1
    let west := roots.filter fun z => 2 ≤ m z ∨ m z = 1 ∧ z.re < 1 / 2
    let east := roots.filter fun z => 2 ≤ m z ∨ m z = 1 ∧ 1 / 2 < z.re
    let rest := (if west.card ≤ east.card then west else east) ∪ fringe
    let scale := log (T / (2 * π))
    let width := band * scale
    let grid := ⌊T * width / (2 * π)⌋₊
    let g := fun u : ℝ => √(cos (√2 * u / scale)) * smoothTransition (width / 2 - |u|)
    let norm := √(width * ∫ u : ℝ, g u ^ 2)
    let freq := fun (i : Fin grid) (z : ℂ) => z.im - (T + 2 * π * i.val / width)
    let wt := fun z : ℂ => √(if z ∈ roots ∧ m z = 1 then 2 else (m z : ℝ))
    let F : Matrix (Fin grid) ↥simple ℂ := fun i z =>
      (((∫ u : ℝ, g u * cos (freq i z.val * u)) / norm : ℝ) : ℂ)
    let W : Matrix (Fin grid) ↥rest ℂ := fun i z =>
      ((wt z.val * (∫ u : ℝ, g u * cos (freq i z.val * u) *
        cosh ((z.val.re - 1 / 2) * u)) / norm : ℝ) : ℂ)
    let V : Matrix (Fin grid) ↥rest ℂ := fun i z =>
      ((wt z.val * (∫ u : ℝ, g u * sin (freq i z.val * u) *
        sinh ((z.val.re - 1 / 2) * u)) / norm : ℝ) : ℂ)
    let A := F * Fᴴ + (W * Wᴴ - V * Vᴴ)
    let Fhat (w : ℂ) := ∫ u : ℝ, (g u : ℂ) * Complex.exp (Complex.I * w * (u : ℂ))
    let t (i : Fin grid) : ℝ := T + 2 * π * i.val / width
    let r (z : ℂ) := (z - 1 / 2) / Complex.I
    let J := nontrivialZeros χ.LFunction (T - √T) (2 * T + √T)
    (A * A).trace.re ≤ ((width * ∫ u : ℝ, g u ^ 2)⁻¹) ^ 2 *
      ∑ i : Fin grid, ∑ j : Fin grid, ‖∑ᶠ z ∈ J, (m z : ℂ) * Fhat (r z - t i) * Fhat (r z - t j)‖ ^ 2 := by
  intro m simple west east rest scale width grid g norm freq wt F W V A Fhat t r J
  have hscale_pos : 0 < scale := Real.log_pos ((one_lt_div (by positivity)).mpr hT)
  have hwidth_pos : 0 < width := mul_pos hb0 hscale_pos
  have hg_even : ∀ u, g (-u) = g u := fun u => by
    simp only [g, mul_neg, neg_div, Real.cos_neg, abs_neg]
  have hg_cont : Continuous g := by
    unfold g
    exact (by fun_prop : Continuous _).mul (Real.smoothTransition.continuous.comp (by fun_prop))
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(width / 2)) (b := width / 2)) fun u hu => ?_
    have hgt : width / 2 < |u| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with hlt | hgt
      · linarith [neg_le_abs u]
      · linarith [le_abs_self u]
    simp [g, Real.smoothTransition.zero_of_nonpos (show width / 2 - |u| ≤ 0 by linarith)]
  have hnorm_sq : norm ^ 2 = width * ∫ u : ℝ, g u ^ 2 := Real.sq_sqrt hn2.le
  let mult2 := roots.filter fun z => 2 ≤ m z
  let west1 := roots.filter fun z => m z = 1 ∧ z.re < 1 / 2
  let east1 := roots.filter fun z => m z = 1 ∧ 1 / 2 < z.re
  have hrefl_invol : ∀ z : ℂ, 1 - conj (1 - conj z) = z := fun z => by apply Complex.ext <;> simp
  have hmem_reflect : ∀ z ∈ west1, 1 - conj z ∈ east1 := by
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    rcases hz with ⟨hzr, hm1, hlt⟩
    have hzr' : z ∈ nontrivialZeros χ.LFunction T (2 * T) := hroots ▸ hzr
    obtain ⟨hL0, hmult, _⟩ := chi_symm hprim hzr'.1 hzr'.2.1 hzr'.2.2.1
    have hrz : 1 - conj z ∈ nontrivialZeros χ.LFunction T (2 * T) :=
      ⟨hL0, by simp; linarith [hzr'.2.2.1], by simp; linarith [hzr'.2.1],
        by simp; exact hzr'.2.2.2.1, by simp; exact hzr'.2.2.2.2⟩
    refine ⟨by exact_mod_cast (hroots.symm ▸ hrz), ?_, by simp; linarith⟩
    exact hmult.trans hm1
  have hmem_reflect_inv : ∀ z ∈ east1, 1 - conj z ∈ west1 := by
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    rcases hz with ⟨hzr, hm1, hgt⟩
    have hzr' : z ∈ nontrivialZeros χ.LFunction T (2 * T) := hroots ▸ hzr
    obtain ⟨hL0, hmult, _⟩ := chi_symm hprim hzr'.1 hzr'.2.1 hzr'.2.2.1
    have hrz : 1 - conj z ∈ nontrivialZeros χ.LFunction T (2 * T) :=
      ⟨hL0, by simp; linarith [hzr'.2.2.1], by simp; linarith [hzr'.2.1],
        by simp; exact hzr'.2.2.2.1, by simp; exact hzr'.2.2.2.2⟩
    refine ⟨by exact_mod_cast (hroots.symm ▸ hrz), ?_, by simp; linarith⟩
    exact hmult.trans hm1
  have hcard_we1 : west1.card = east1.card := by
    refine Finset.card_bij (fun z _ => 1 - conj z) hmem_reflect
      (fun a _ b _ h => by have h' := congrArg (fun w => 1 - conj w) h; rwa [hrefl_invol, hrefl_invol] at h')
      (fun b hb => ⟨1 - conj b, hmem_reflect_inv b hb, hrefl_invol b⟩)
  have hwest_eq : west = mult2 ∪ west1 := by
    ext z; simp only [west, mult2, west1, Finset.mem_union, Finset.mem_filter]; tauto
  have heast_eq : east = mult2 ∪ east1 := by
    ext z; simp only [east, mult2, east1, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj_mw : Disjoint mult2 west1 := by
    rw [Finset.disjoint_left]; intro z h1 h2; rw [Finset.mem_filter] at h1 h2; omega
  have hdisj_me : Disjoint mult2 east1 := by
    rw [Finset.disjoint_left]; intro z h1 h2; rw [Finset.mem_filter] at h1 h2; omega
  have hcard_we : west.card = east.card := by
    rw [hwest_eq, heast_eq, Finset.card_union_of_disjoint hdisj_mw,
      Finset.card_union_of_disjoint hdisj_me, hcard_we1]
  have hrest_eq : rest = west ∪ fringe := by simp only [rest, hcard_we, le_refl, ↓reduceIte]
  have hdisj_rf : Disjoint roots fringe := by
    rw [Finset.disjoint_left]; intro z hzr hzf
    have h1 : z ∈ (roots : Set ℂ) := hzr; have h2 : z ∈ (fringe : Set ℂ) := hzf
    rw [hroots] at h1; rw [hfringe] at h2; exact h2.2 h1
  have hdisj_wf : Disjoint west fringe := hdisj_rf.mono_left (Finset.filter_subset _ _)
  have hroots_union : roots = simple ∪ (mult2 ∪ (west1 ∪ east1)) := by
    ext z; simp only [simple, mult2, west1, east1, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hzr
      have hzr' : z ∈ nontrivialZeros χ.LFunction T (2 * T) := hroots ▸ hzr
      have hm1 : 1 ≤ m z := (chi_symm hprim hzr'.1 hzr'.2.1 hzr'.2.2.1).2.2
      rcases eq_or_lt_of_le hm1 with h1 | h2
      · rcases lt_trichotomy z.re (1 / 2) with hlt | heq | hgt
        · exact Or.inr (Or.inr (Or.inl ⟨hzr, h1.symm, hlt⟩))
        · exact Or.inl ⟨hzr, heq, h1.symm⟩
        · exact Or.inr (Or.inr (Or.inr ⟨hzr, h1.symm, hgt⟩))
      · exact Or.inr (Or.inl ⟨hzr, by omega⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj_we1 : Disjoint west1 east1 := by
    rw [Finset.disjoint_left]; intro z h1 h2; rw [Finset.mem_filter] at h1 h2; linarith
  have hdisj_m_we1 : Disjoint mult2 (west1 ∪ east1) := Finset.disjoint_union_right.mpr ⟨hdisj_mw, hdisj_me⟩
  have hdisj_s_rest : Disjoint simple (mult2 ∪ (west1 ∪ east1)) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    simp only [simple, mult2, west1, east1, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h2 with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
    · omega
    · linarith
    · linarith
  have hJ_eq : ((roots ∪ fringe : Finset ℂ) : Set ℂ) = J := by
    rw [Finset.coe_union, hroots, hfringe]
    have hsub : nontrivialZeros χ.LFunction T (2 * T) ⊆ J := by
      intro z ⟨h0, h1, h2, h3, h4⟩
      exact ⟨h0, h1, h2, by linarith [Real.sqrt_nonneg T], by linarith [Real.sqrt_nonneg T]⟩
    exact Set.union_diff_cancel hsub
  have hA_herm : A.IsHermitian :=
    (Matrix.isHermitian_mul_conjTranspose_self F).add
      ((Matrix.isHermitian_mul_conjTranspose_self W).sub (Matrix.isHermitian_mul_conjTranspose_self V))
  have hA_im : ∀ i j : Fin grid, (A i j).im = 0 := by
    intro i j
    simp only [A, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.add_im, Complex.sub_im, Complex.im_sum]
    have hF0 : (∑ k : ↥simple, (F i k * star (F j k)).im) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        simp only [F, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im]
    have hW0 : (∑ k : ↥rest, (W i k * star (W j k)).im) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        simp only [W, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im]
    have hV0 : (∑ k : ↥rest, (V i k * star (V j k)).im) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        simp only [V, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im]
    rw [hF0, hW0, hV0]
    ring
  have hA_entry : ∀ i j : Fin grid, (A i j).re =
      (width * ∫ u : ℝ, g u ^ 2)⁻¹ *
        (∑ᶠ z ∈ J, (m z : ℂ) * Fhat (r z - t i) * Fhat (r z - t j)).re := by
    intro i j
    have hAij : (A i j).re =
        (∑ z ∈ simple, (∫ u : ℝ, g u * cos (freq i z * u)) * (∫ u : ℝ, g u * cos (freq j z * u)) / norm ^ 2) +
        ∑ z ∈ rest, (wt z ^ 2 *
          ((∫ u : ℝ, g u * cos (freq i z * u) * cosh ((z.re - 1 / 2) * u)) *
           (∫ u : ℝ, g u * cos (freq j z * u) * cosh ((z.re - 1 / 2) * u)) -
           (∫ u : ℝ, g u * sin (freq i z * u) * sinh ((z.re - 1 / 2) * u)) *
           (∫ u : ℝ, g u * sin (freq j z * u) * sinh ((z.re - 1 / 2) * u)))) / norm ^ 2 := by
      simp only [A, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.add_re, Complex.sub_re, Complex.re_sum, ← Finset.sum_sub_distrib]
      have hF_sum : (∑ z : ↥simple, (F i z * star (F j z)).re) =
          ∑ z ∈ simple, (∫ u : ℝ, g u * cos (freq i z * u)) * (∫ u : ℝ, g u * cos (freq j z * u)) / norm ^ 2 := by
        rw [← Finset.sum_attach simple]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [F, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
        ring
      have hWV_sum : (∑ z : ↥rest, ((W i z * star (W j z)).re - (V i z * star (V j z)).re)) =
          ∑ z ∈ rest, (wt z ^ 2 *
            ((∫ u : ℝ, g u * cos (freq i z * u) * cosh ((z.re - 1 / 2) * u)) *
             (∫ u : ℝ, g u * cos (freq j z * u) * cosh ((z.re - 1 / 2) * u)) -
             (∫ u : ℝ, g u * sin (freq i z * u) * sinh ((z.re - 1 / 2) * u)) *
             (∫ u : ℝ, g u * sin (freq j z * u) * sinh ((z.re - 1 / 2) * u)))) / norm ^ 2 := by
        rw [← Finset.sum_attach rest]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [W, V, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
        ring
      rw [hF_sum, hWV_sum]
    rw [hAij, ← hJ_eq, finsum_mem_coe_finset, Complex.re_sum]
    set h : ℂ → ℝ := fun z => (Fhat (r z - (t i : ℂ)) * Fhat (r z - (t j : ℂ))).re
    have hwt_sq : ∀ z : ℂ, wt z ^ 2 = if z ∈ roots ∧ m z = 1 then 2 else (m z : ℝ) := fun z => by
      unfold wt; apply Real.sq_sqrt; split_ifs <;> positivity
    have h1 : (∑ z ∈ simple, (∫ u : ℝ, g u * cos (freq i z * u)) * (∫ u : ℝ, g u * cos (freq j z * u)) / norm ^ 2) =
        (width * ∫ u : ℝ, g u ^ 2)⁻¹ * ∑ z ∈ simple, (m z : ℝ) * h z := by
      rw [hnorm_sq, ← Finset.sum_div, div_eq_inv_mul]
      congr 1; refine Finset.sum_congr rfl fun z hz => ?_
      obtain ⟨_, hre, hm1⟩ := Finset.mem_filter.mp hz
      rw [hm1, Nat.cast_one, one_mul]
      simp only [h, F_prod_re_eq hg_cont hg_supp hg_even z (t i) (t j), hre, sub_self, zero_mul,
        Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero, integral_zero, sub_zero, freq, t, r, Fhat]
    have h2_term : ∀ z : ℂ,
        (wt z ^ 2 *
          ((∫ u : ℝ, g u * cos (freq i z * u) * cosh ((z.re - 1 / 2) * u)) *
           (∫ u : ℝ, g u * cos (freq j z * u) * cosh ((z.re - 1 / 2) * u)) -
           (∫ u : ℝ, g u * sin (freq i z * u) * sinh ((z.re - 1 / 2) * u)) *
           (∫ u : ℝ, g u * sin (freq j z * u) * sinh ((z.re - 1 / 2) * u)))) / norm ^ 2 =
        (width * ∫ u : ℝ, g u ^ 2)⁻¹ * (wt z ^ 2 * h z) := fun z => by
      rw [hnorm_sq, div_eq_inv_mul]; congr 2
      exact (F_prod_re_eq hg_cont hg_supp hg_even z (t i) (t j)).symm
    have h2 : (∑ z ∈ rest, (wt z ^ 2 *
          ((∫ u : ℝ, g u * cos (freq i z * u) * cosh ((z.re - 1 / 2) * u)) *
           (∫ u : ℝ, g u * cos (freq j z * u) * cosh ((z.re - 1 / 2) * u)) -
           (∫ u : ℝ, g u * sin (freq i z * u) * sinh ((z.re - 1 / 2) * u)) *
           (∫ u : ℝ, g u * sin (freq j z * u) * sinh ((z.re - 1 / 2) * u)))) / norm ^ 2) =
        (width * ∫ u : ℝ, g u ^ 2)⁻¹ *
          ((∑ z ∈ mult2, (m z : ℝ) * h z) +
           (∑ z ∈ west1, (m z : ℝ) * h z) +
           (∑ z ∈ east1, (m z : ℝ) * h z) +
           (∑ z ∈ fringe, (m z : ℝ) * h z)) := by
      simp_rw [h2_term, ← Finset.mul_sum]; congr 1
      rw [hrest_eq, Finset.sum_union hdisj_wf, hwest_eq, Finset.sum_union hdisj_mw]
      have hm2 : ∑ z ∈ mult2, wt z ^ 2 * h z = ∑ z ∈ mult2, (m z : ℝ) * h z := by
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [hwt_sq]; have hge : 2 ≤ m z := (Finset.mem_filter.mp hz).2; rw [if_neg (by omega)]
      have hfr : ∑ z ∈ fringe, wt z ^ 2 * h z = ∑ z ∈ fringe, (m z : ℝ) * h z := by
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [hwt_sq]; have hnr : z ∉ roots := Finset.disjoint_right.mp hdisj_rf hz; rw [if_neg (by tauto)]
      have hwe : ∑ z ∈ west1, wt z ^ 2 * h z =
          (∑ z ∈ west1, (m z : ℝ) * h z) + ∑ z ∈ east1, (m z : ℝ) * h z := by
        have hwe_ref : ∑ z ∈ west1, (m z : ℝ) * h z = ∑ z ∈ east1, (m z : ℝ) * h z := by
          refine Finset.sum_bij (fun z _ => 1 - conj z) hmem_reflect
            (fun a _ b _ heq => by have h' := congrArg (fun w => 1 - conj w) heq; rwa [hrefl_invol, hrefl_invol] at h')
            (fun b hb => ⟨1 - conj b, hmem_reflect_inv b hb, hrefl_invol b⟩)
            fun z hz => ?_
          have hzr' : z ∈ nontrivialZeros χ.LFunction T (2 * T) := hroots ▸ (Finset.mem_filter.mp hz).1
          have hmult := (chi_symm hprim hzr'.1 hzr'.2.1 hzr'.2.2.1).2.1
          change (analyticOrderNatAt χ.LFunction z : ℝ) * h z =
            (analyticOrderNatAt χ.LFunction (1 - conj z) : ℝ) * h (1 - conj z)
          rw [hmult]; congr 1; exact (F_prod_re_reflect hg_cont hg_supp hg_even z (t i) (t j)).symm
        rw [← hwe_ref, ← two_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z hz => ?_
        obtain ⟨hzr, hm1, _⟩ := Finset.mem_filter.mp hz
        rw [hwt_sq, if_pos ⟨hzr, hm1⟩, hm1, Nat.cast_one, one_mul]
      rw [hm2, hfr, hwe]; ring
    rw [h1, h2, ← mul_add]; congr 1
    have hsum_rhs : (∑ z ∈ roots ∪ fringe, ((m z : ℂ) * Fhat (r z - (t i : ℂ)) * Fhat (r z - (t j : ℂ))).re) =
        ∑ z ∈ roots ∪ fringe, (m z : ℝ) * h z := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_assoc, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    rw [hsum_rhs, Finset.sum_union hdisj_rf, hroots_union, Finset.sum_union hdisj_s_rest,
      Finset.sum_union hdisj_m_we1, Finset.sum_union hdisj_we1]
    ring
  have htr : (A * A).trace.re = ∑ i : Fin grid, ∑ j : Fin grid, (A i j).re ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hA_herm.apply j i]
    have hconj : star (A i j) = A i j := by
      apply Complex.ext <;> simp [hA_im i j]
    rw [hconj, Complex.mul_re, hA_im i j]
    ring
  rw [htr, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [hA_entry i j, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hre_le : |(∑ᶠ z ∈ J, (m z : ℂ) * Fhat (r z - t i) * Fhat (r z - t j)).re| ≤
      ‖∑ᶠ z ∈ J, (m z : ℂ) * Fhat (r z - t i) * Fhat (r z - t j)‖ := Complex.abs_re_le_norm _
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hre_le 2

private lemma young_norm_sq {a b : ℂ} {η : ℝ} (hη : 0 < η) :
    ‖a‖ ^ 2 ≤ (1 + η) * ‖b‖ ^ 2 + (1 + η⁻¹) * ‖b - a‖ ^ 2 := by
  have htri : ‖a‖ ≤ ‖b‖ + ‖b - a‖ := by
    have h1 : a = b - (b - a) := by ring
    conv_lhs => rw [h1]
    exact norm_sub_le b (b - a)
  have hsq : ‖a‖ ^ 2 ≤ (‖b‖ + ‖b - a‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have haux : 2 * ‖b‖ * ‖b - a‖ ≤ η * ‖b‖ ^ 2 + η⁻¹ * ‖b - a‖ ^ 2 := by
    have h0 : 0 ≤ (η * ‖b‖ - ‖b - a‖) ^ 2 := sq_nonneg _
    have h1 : 2 * η * ‖b‖ * ‖b - a‖ ≤ η ^ 2 * ‖b‖ ^ 2 + ‖b - a‖ ^ 2 := by nlinarith
    have h2 : (2 * η * ‖b‖ * ‖b - a‖) / η ≤ (η ^ 2 * ‖b‖ ^ 2 + ‖b - a‖ ^ 2) / η :=
      div_le_div_of_nonneg_right h1 hη.le
    have h3 : (2 * η * ‖b‖ * ‖b - a‖) / η = 2 * ‖b‖ * ‖b - a‖ := by field_simp [hη.ne']
    have h4 : (η ^ 2 * ‖b‖ ^ 2 + ‖b - a‖ ^ 2) / η = η * ‖b‖ ^ 2 + η⁻¹ * ‖b - a‖ ^ 2 := by
      field_simp [hη.ne']
    linarith
  nlinarith

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_DirichletCharacter_distinct_prop_lt_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 modulus _ χ hχ δ hδ lower hl0 hl1
  have hδ4 : 0 < δ / 4 := by positivity
  let M : ℝ := max montgomeryTaylorConst⁻¹ 0 + δ / 4 + 1
  have hM : 0 < M := by dsimp [M]; linarith [le_max_right montgomeryTaylorConst⁻¹ 0]
  have hMge : montgomeryTaylorConst⁻¹ + δ / 4 ≤ M := by
    dsimp [M]; linarith [le_max_left montgomeryTaylorConst⁻¹ 0]
  let η : ℝ := δ / (4 * M)
  have hη : 0 < η := by dsimp [η]; positivity
  let ε : ℝ := δ / (4 * (1 + η⁻¹))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨band, hbl, hb1, h4band⟩ := h4 modulus χ hχ (h1 modulus χ hχ) (δ / 4) hδ4 lower hl0 hl1
  have hb0 : 0 < band := hl0.trans hbl
  refine ⟨band, hbl, hb1, ?_⟩
  have hηM : η * (montgomeryTaylorConst⁻¹ + δ / 4) ≤ δ / 4 := by
    calc η * (montgomeryTaylorConst⁻¹ + δ / 4) ≤ η * M := mul_le_mul_of_nonneg_left hMge hη.le
      _ = δ / 4 := by dsimp [η]; field_simp [hM.ne']
  have hεη : (1 + η⁻¹) * ε = δ / 4 := by
    dsimp [ε]; field_simp [show (1 + η⁻¹ : ℝ) ≠ 0 by positivity]
  rcases Nat.eq_or_lt_of_le (NeZero.pos modulus) with hq1 | hqgt
  · have hq : modulus = 1 := hq1.symm
    filter_upwards [h2 modulus χ hχ hq band hb0 hb1, h4band ε hε, eventually_gt_atTop (2 * π)]
      with T hGD h4T hT2pi
    intro roots fringe hroots hfringe
    obtain ⟨hn2, hprime, htail⟩ := h4T
    simp only [hq, ↓reduceIte] at hprime
    dsimp only at hprime htail ⊢
    have hstep1 := trace_Asq_le_sum_Az hχ hb0 hT2pi hn2 roots fringe hroots hfringe
    dsimp only at hstep1
    refine hstep1.trans ?_
    set n2 : ℝ := band * log (T / (2 * π)) *
      ∫ u : ℝ, (√(cos (√2 * u / log (T / (2 * π)))) *
        smoothTransition (band * log (T / (2 * π)) / 2 - |u|)) ^ 2
    have hcomb : (n2⁻¹) ^ 2 * ∑ i : Fin ⌊T * (band * log (T / (2 * π))) / (2 * π)⌋₊,
        ∑ j : Fin ⌊T * (band * log (T / (2 * π))) / (2 * π)⌋₊,
          ‖∑ᶠ z ∈ nontrivialZeros χ.LFunction (T - √T) (2 * T + √T),
            (analyticOrderNatAt χ.LFunction z : ℂ) *
              (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) *
                smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (((z - 1 / 2) / Complex.I) -
                  (T + 2 * π * i.val / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ))) *
              (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) *
                smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (((z - 1 / 2) / Complex.I) -
                  (T + 2 * π * j.val / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ)))‖ ^ 2 ≤
        (1 + η) * ((n2⁻¹) ^ 2 * ∑ i : Fin ⌊T * (band * log (T / (2 * π))) / (2 * π)⌋₊,
          ∑ j : Fin ⌊T * (band * log (T / (2 * π))) / (2 * π)⌋₊,
            (∫ x : ℝ,
              (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) *
                smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((x - (T + 2 * π * i.val / (band * log (T / (2 * π)))) : ℝ) : ℂ) * (u : ℂ))).re *
              (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) *
                smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((x - (T + 2 * π * j.val / (band * log (T / (2 * π)))) : ℝ) : ℂ) * (u : ℂ))).re *
              (1 / (2 * π) * (Complex.digamma (1 / 4 + Complex.I * (x : ℂ) / 2)).re - log π / (2 * π) +
                (1 / (2 * π * (1 / 4 + x ^ 2)) + 1 / π * (((exp (band * log (T / (2 * π))) : ℂ) ^ (1 / 2 + Complex.I * (x : ℂ)) - 1) / (1 / 2 + Complex.I * (x : ℂ))).re) +
                -(1 / π) * ∑ n ∈ Finset.Ioc 0 ⌊exp (band * log (T / (2 * π)))⌋₊, Λ n / √n * cos (x * log n))) ^ 2) +
        (1 + η⁻¹) * ((n2⁻¹) ^ 2 * ∑ i : Fin ⌊T * (band * log (T / (2 * π))) / (2 * π)⌋₊,
          ∑ j : Fin ⌊T * (band * log (T / (2 * π))) / (2 * π)⌋₊,
            ‖(∑' z : {z : ℂ | χ.LFunction z = 0 ∧ 0 < z.re ∧ z.re < 1},
              (analyticOrderNatAt χ.LFunction z : ℂ) *
                (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) *
                  smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (((z : ℂ) - 1 / 2) / Complex.I -
                    (T + 2 * π * i.val / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ))) *
                (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) *
                  smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (((z : ℂ) - 1 / 2) / Complex.I -
                    (T + 2 * π * j.val / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ)))) -
              ∑ᶠ z ∈ nontrivialZeros χ.LFunction (T - √T) (2 * T + √T),
                (analyticOrderNatAt χ.LFunction z : ℂ) *
                  (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) *
                    smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
                    Complex.exp (Complex.I * (((z - 1 / 2) / Complex.I) -
                      (T + 2 * π * i.val / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ))) *
                  (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) *
                    smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
                    Complex.exp (Complex.I * (((z - 1 / 2) / Complex.I) -
                      (T + 2 * π * j.val / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ)))‖ ^ 2) := by
      rw [show ∀ a b c s1 s2 : ℝ, a * (c * s1) + b * (c * s2) = c * (a * s1 + b * s2) from fun _ _ _ _ _ => by ring]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hij := congrFun (congrFun hGD i) j
      have hnorm_G : ‖∑' z : {z : ℂ | χ.LFunction z = 0 ∧ 0 < z.re ∧ z.re < 1},
          (analyticOrderNatAt χ.LFunction z : ℂ) *
            (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) *
              smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((z : ℂ) - 1 / 2) / Complex.I -
                (T + 2 * π * i.val / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ))) *
            (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) *
              smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((z : ℂ) - 1 / 2) / Complex.I -
                (T + 2 * π * j.val / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ)))‖ ^ 2 =
          (∫ x : ℝ,
            (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) *
              smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((x - (T + 2 * π * i.val / (band * log (T / (2 * π)))) : ℝ) : ℂ) * (u : ℂ))).re *
            (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) *
              smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((x - (T + 2 * π * j.val / (band * log (T / (2 * π)))) : ℝ) : ℂ) * (u : ℂ))).re *
            (1 / (2 * π) * (Complex.digamma (1 / 4 + Complex.I * (x : ℂ) / 2)).re - log π / (2 * π) +
              (1 / (2 * π * (1 / 4 + x ^ 2)) + 1 / π * (((exp (band * log (T / (2 * π))) : ℂ) ^ (1 / 2 + Complex.I * (x : ℂ)) - 1) / (1 / 2 + Complex.I * (x : ℂ))).re) +
              -(1 / π) * ∑ n ∈ Finset.Ioc 0 ⌊exp (band * log (T / (2 * π)))⌋₊, Λ n / √n * cos (x * log n))) ^ 2 := by
        rw [hij, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [← hnorm_G]
      exact young_norm_sq hη
    refine hcomb.trans ?_
    have hN0 : (0 : ℝ) ≤ (N χ.LFunction T (2 * T) : ℝ) := Nat.cast_nonneg _
    have h1' := mul_le_mul_of_nonneg_left hprime (by positivity : (0 : ℝ) ≤ 1 + η)
    have h2' := mul_le_mul_of_nonneg_left htail (by positivity : (0 : ℝ) ≤ 1 + η⁻¹)
    have h3' : ((1 + η) * (montgomeryTaylorConst⁻¹ + δ / 4) + (1 + η⁻¹) * ε) * (N χ.LFunction T (2 * T) : ℝ) ≤
        (montgomeryTaylorConst⁻¹ + δ) * (N χ.LFunction T (2 * T) : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ hN0
      linarith [hηM, hεη]
    linarith
  · have hqne : modulus ≠ 1 := by omega
    filter_upwards [h3 modulus χ hχ hqgt band hb0 hb1, h4band ε hε, eventually_gt_atTop (2 * π)]
      with T hGD h4T hT2pi
    intro roots fringe hroots hfringe
    obtain ⟨hn2, hprime, htail⟩ := h4T
    simp only [hqne, ↓reduceIte] at hprime
    dsimp only at hprime htail ⊢
    have hstep1 := trace_Asq_le_sum_Az hχ hb0 hT2pi hn2 roots fringe hroots hfringe
    dsimp only at hstep1
    refine hstep1.trans ?_
    set n2 : ℝ := band * log (T / (2 * π)) *
      ∫ u : ℝ, (√(cos (√2 * u / log (T / (2 * π)))) *
        smoothTransition (band * log (T / (2 * π)) / 2 - |u|)) ^ 2
    have hcomb : (n2⁻¹) ^ 2 * ∑ i : Fin ⌊T * (band * log (T / (2 * π))) / (2 * π)⌋₊,
        ∑ j : Fin ⌊T * (band * log (T / (2 * π))) / (2 * π)⌋₊,
          ‖∑ᶠ z ∈ nontrivialZeros χ.LFunction (T - √T) (2 * T + √T),
            (analyticOrderNatAt χ.LFunction z : ℂ) *
              (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) *
                smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (((z - 1 / 2) / Complex.I) -
                  (T + 2 * π * i.val / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ))) *
              (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) *
                smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (((z - 1 / 2) / Complex.I) -
                  (T + 2 * π * j.val / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ)))‖ ^ 2 ≤
        (1 + η) * ((n2⁻¹) ^ 2 * ∑ i : Fin ⌊T * (band * log (T / (2 * π))) / (2 * π)⌋₊,
          ∑ j : Fin ⌊T * (band * log (T / (2 * π))) / (2 * π)⌋₊,
            (∫ x : ℝ,
              (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) *
                smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((x - (T + 2 * π * i.val / (band * log (T / (2 * π)))) : ℝ) : ℂ) * (u : ℂ))).re *
              (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) *
                smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((x - (T + 2 * π * j.val / (band * log (T / (2 * π)))) : ℝ) : ℂ) * (u : ℂ))).re *
              (1 / (2 * π) * (log (modulus / π) + (Complex.digamma (1 / 4 + ((if χ.Even then (0 : ℕ) else 1 : ℕ) : ℂ) / 2 + Complex.I * (x : ℂ) / 2)).re) +
                -(1 / π) * (∑ n ∈ Finset.Ioc 0 ⌊exp (band * log (T / (2 * π)))⌋₊,
                  (Λ n : ℂ) * χ (n : ZMod modulus) * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (x : ℂ))).re)) ^ 2) +
        (1 + η⁻¹) * ((n2⁻¹) ^ 2 * ∑ i : Fin ⌊T * (band * log (T / (2 * π))) / (2 * π)⌋₊,
          ∑ j : Fin ⌊T * (band * log (T / (2 * π))) / (2 * π)⌋₊,
            ‖(∑' z : {z : ℂ | χ.LFunction z = 0 ∧ 0 < z.re ∧ z.re < 1},
              (analyticOrderNatAt χ.LFunction z : ℂ) *
                (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) *
                  smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (((z : ℂ) - 1 / 2) / Complex.I -
                    (T + 2 * π * i.val / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ))) *
                (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) *
                  smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (((z : ℂ) - 1 / 2) / Complex.I -
                    (T + 2 * π * j.val / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ)))) -
              ∑ᶠ z ∈ nontrivialZeros χ.LFunction (T - √T) (2 * T + √T),
                (analyticOrderNatAt χ.LFunction z : ℂ) *
                  (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) *
                    smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
                    Complex.exp (Complex.I * (((z - 1 / 2) / Complex.I) -
                      (T + 2 * π * i.val / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ))) *
                  (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) *
                    smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
                    Complex.exp (Complex.I * (((z - 1 / 2) / Complex.I) -
                      (T + 2 * π * j.val / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ)))‖ ^ 2) := by
      rw [show ∀ a b c s1 s2 : ℝ, a * (c * s1) + b * (c * s2) = c * (a * s1 + b * s2) from fun _ _ _ _ _ => by ring]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hij := congrFun (congrFun hGD i) j
      have hnorm_G : ‖∑' z : {z : ℂ | χ.LFunction z = 0 ∧ 0 < z.re ∧ z.re < 1},
          (analyticOrderNatAt χ.LFunction z : ℂ) *
            (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) *
              smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((z : ℂ) - 1 / 2) / Complex.I -
                (T + 2 * π * i.val / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ))) *
            (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) *
              smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((z : ℂ) - 1 / 2) / Complex.I -
                (T + 2 * π * j.val / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ)))‖ ^ 2 =
          (∫ x : ℝ,
            (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) *
              smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((x - (T + 2 * π * i.val / (band * log (T / (2 * π)))) : ℝ) : ℂ) * (u : ℂ))).re *
            (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) *
              smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((x - (T + 2 * π * j.val / (band * log (T / (2 * π)))) : ℝ) : ℂ) * (u : ℂ))).re *
            (1 / (2 * π) * (log (modulus / π) + (Complex.digamma (1 / 4 + ((if χ.Even then (0 : ℕ) else 1 : ℕ) : ℂ) / 2 + Complex.I * (x : ℂ) / 2)).re) +
              -(1 / π) * (∑ n ∈ Finset.Ioc 0 ⌊exp (band * log (T / (2 * π)))⌋₊,
                (Λ n : ℂ) * χ (n : ZMod modulus) * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (x : ℂ))).re)) ^ 2 := by
        rw [hij, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [← hnorm_G]
      exact young_norm_sq hη
    refine hcomb.trans ?_
    have hN0 : (0 : ℝ) ≤ (N χ.LFunction T (2 * T) : ℝ) := Nat.cast_nonneg _
    have h1' := mul_le_mul_of_nonneg_left hprime (by positivity : (0 : ℝ) ≤ 1 + η)
    have h2' := mul_le_mul_of_nonneg_left htail (by positivity : (0 : ℝ) ≤ 1 + η⁻¹)
    have h3' : ((1 + η) * (montgomeryTaylorConst⁻¹ + δ / 4) + (1 + η⁻¹) * ε) * (N χ.LFunction T (2 * T) : ℝ) ≤
        (montgomeryTaylorConst⁻¹ + δ) * (N χ.LFunction T (2 * T) : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ hN0
      linarith [hηM, hεη]
    linarith

end OMA.R_DirichletCharacter_distinct_prop_lt_R1_H1_R1_H1_R1_H3_R1
