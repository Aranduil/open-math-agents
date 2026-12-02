import Mathlib

/-!
# Translating the mean-square estimate for a nonprincipal character

Source: https://mathoverflow.net/questions/504287
Credit: @Aranduil

The question asks whether the estimate in Montgomery and Vaughan, *Multiplicative
Number Theory II*, Theorem 18.13, remains valid on arbitrary translates. We use
the strict cutoff from the question. The book supplies the logarithmic factor
and assumes the generalized Riemann hypothesis for Dirichlet L-functions. For a
nonprincipal character its corrected sum and the sum below coincide.
-/

namespace OMA.S_mo_504287

open ArithmeticFunction

/-- All zeros in the open critical strip of every Dirichlet L-function lie on the critical line. -/
def dirichletGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

/-- The nonprincipal character is extended by zero on nonunits. The ceiling implements `n < x`
also at integral values of the real cutoff. -/
noncomputable def psi {q : ℕ} (χ : DirichletCharacter ℂ q) (x β : ℝ) : ℂ :=
  ∑ n ∈ Finset.range ⌈x⌉₊, (vonMangoldt n : ℂ) * χ (n : ZMod q) *
    Complex.exp (2 * Real.pi * β * Complex.I) ^ n

/-- One absolute implied constant works for every nonprincipal character and every translated interval. -/
def translatedEstimate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ x : ℝ, 2 ≤ x → ∀ x₀ δ : ℝ, 0 < δ →
      (∫ β in x₀ - δ..x₀ + δ, ‖psi χ x β‖ ^ 2) ≤ C * δ * x * Real.log (q * x) ^ 4


end OMA.S_mo_504287

namespace OMA.S_mo_504287

open ArithmeticFunction Finset Filter
open scoped Topology

noncomputable section

/-- The nonprincipal character of conductor four with complex values. -/
def chiFour : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

theorem chiFour_apply (n : ℕ) :
    chiFour (n : ZMod 4) = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  simp only [chiFour, MulChar.ringHomComp_apply, ZMod.χ₄_nat_eq_if_mod_four]
  split <;> simp_all

theorem chiFour_ne_one : chiFour ≠ 1 := by
  intro h
  have he := congrArg (fun χ : DirichletCharacter ℂ 4 => χ ((3 : ℕ) : ZMod 4)) h
  change chiFour ((3 : ℕ) : ZMod 4) = (1 : DirichletCharacter ℂ 4) ((3 : ℕ) : ZMod 4) at he
  rw [chiFour_apply, MulChar.one_apply ((ZMod.isUnit_iff_coprime 3 4).mpr (by decide))] at he
  norm_num at he

/-- At the center 1/4 the odd summands have exactly the same phase. -/
theorem aligned (n : ℕ) :
    chiFour (n : ZMod 4) * Complex.I ^ n = if n % 2 = 0 then 0 else Complex.I := by
  rw [chiFour_apply]
  by_cases e : n % 2 = 0
  · simp [e]
  have powers : Complex.I ^ n = Complex.I ^ (n % 4) := by
    conv_lhs => rw [← Nat.mod_add_div n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]
  rw [powers]
  rcases (show n % 4 = 1 ∨ n % 4 = 3 by omega) with h | h <;>
    norm_num [e, h, pow_succ, Complex.I_mul_I]

def oddMass (N : ℕ) : ℝ :=
  ∑ n ∈ range N, if n % 2 = 0 then 0 else vonMangoldt n

theorem oddMass_nonneg (N : ℕ) : 0 ≤ oddMass N := by
  exact sum_nonneg fun n _ => by split <;> positivity

theorem quarter (N : ℕ) : psi chiFour N (1/4) = (oddMass N : ℂ) * Complex.I := by
  simp only [psi, Nat.ceil_natCast, oddMass, Complex.ofReal_sum, sum_mul]
  have h : (2 * Real.pi * (1 / 4 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 := by push_cast; ring
  simp only [h, Complex.exp_pi_div_two_mul_I]
  apply sum_congr rfl
  intro n hn
  rw [mul_assoc, aligned]
  split <;> simp_all

theorem even_vonMangoldt_le (n : ℕ) : vonMangoldt (2*n) ≤ Real.log 2 := by
  rw [vonMangoldt_apply, (Nat.minFac_eq_two_iff _).mpr (dvd_mul_right ..)]
  split
  · norm_num
  · positivity

theorem even_loss (n : ℕ) :
    (∑ k ∈ range (2*n+1), vonMangoldt k) - oddMass (2*n+1) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp [oddMass]
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1+1)+1 by omega]
    unfold oddMass at ih ⊢
    simp only [sum_range_succ, Nat.cast_succ] at ih ⊢
    have h₀ : (2*n+1+1)%2=0 := by omega
    have h₁ : (2*n+1)%2≠0 := by omega
    simp only [h₀, if_true, h₁, if_false, add_zero]
    have hl := even_vonMangoldt_le (n+1)
    rw [show 2*(n+1)=2*n+1+1 by omega] at hl
    linarith

theorem oddMass_lower (n : ℕ) :
    (n : ℝ) * Real.log 2 - Real.log (2*n+1) ≤ oddMass (2*n+1) := by
  have mass := Chebyshev.psi_ge (2*n)
  have hs : Icc 0 (2*n) = range (2*n+1) := by ext i; simp
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, hs] at mass
  push_cast at mass
  linarith [even_loss n]

theorem continuous_psi {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) :
    Continuous (psi χ x) := by
  unfold psi
  fun_prop

/-- Taking the radius to zero gives the sharp pointwise consequence of a uniform local integral estimate. -/
theorem pointwise_of_means {f : ℝ → ℝ} (hf : Continuous f) {t M : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → (∫ x in t-δ..t+δ, f x) ≤ δ*M) : 2*f t ≤ M := by
  by_contra! hbad
  let ε := (2*f t - M)/4
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨r, hr, hnear⟩ := Metric.continuousAt_iff.mp hf.continuousAt ε hε
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := t-r/2) (b := t+r/2) (by linarith)
    (f := fun _ => f t-ε) (g := f) (continuous_const.intervalIntegrable ..)
    (hf.intervalIntegrable ..) (fun u hu => by
      have hd : dist u t < r := by
        rw [Real.dist_eq, abs_lt]
        obtain ⟨hl, hh⟩ := hu
        constructor <;> linarith
      have := hnear hd
      rw [Real.dist_eq, abs_lt] at this
      linarith [this.1])
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hm := h (r/2) (by linarith)
  have hc : M/2 < f t-ε := by dsimp [ε]; linarith
  nlinarith [mul_lt_mul_of_pos_left hc hr]

/-- The asserted estimates fail already for the nonprincipal character modulo four at the single center 1/4. -/
theorem no_constant_at_quarter (C : ℝ) (hC : 0 < C) :
    ¬ (∀ x : ℝ, 2 ≤ x → ∀ δ : ℝ, 0 < δ →
      (∫ β in (1/4:ℝ)-δ..(1/4:ℝ)+δ, ‖psi chiFour x β‖ ^ 2) ≤
        C * δ * x * Real.log (4*x)^4) := by
  intro H
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hLin := Real.isLittleO_log_id_atTop.bound (show 0 < L/8 by positivity)
  have hPow := (Real.isLittleO_pow_log_id_atTop (n := 4)).bound
    (show 0 < L^2/(1024*C) by positivity)
  obtain ⟨A, hA⟩ := eventually_atTop.1 hLin
  obtain ⟨B, hB⟩ := eventually_atTop.1 hPow
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max A B) 1)
  have hnA : A < (n : ℝ) := lt_of_le_of_lt ((le_max_left A B).trans (le_max_left ..)) hn
  have hnB : B < (n : ℝ) := lt_of_le_of_lt ((le_max_right A B).trans (le_max_left ..)) hn
  have hn1 : 1 < (n : ℝ) := lt_of_le_of_lt (le_max_right ..) hn
  let x : ℝ := 2*n+1
  have hx : 2 ≤ x := by dsimp [x]; linarith
  have hx3 : x ≤ 3*n := by dsimp [x]; linarith
  have hpos : 0 < x := by linarith
  have hlog := hA x (by dsimp [x]; linarith)
  have hlog4 := hB (4*x) (by dsimp [x]; linarith)
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ x)),
    abs_of_pos hpos] at hlog
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ Real.log (4*x)^4),
    abs_of_pos (by positivity : 0 < 4*x)] at hlog4
  have hmass := oddMass_lower n
  change (n : ℝ) * L - Real.log x ≤ _ at hmass
  have hm : (n : ℝ)*L/2 ≤ oddMass (2*n+1) := by
    nlinarith [mul_le_mul_of_nonneg_left hx3 hL.le]
  have hpoint := pointwise_of_means (f := fun β => ‖psi chiFour x β‖ ^ 2) (t := (1/4 : ℝ)) ((continuous_psi chiFour x).norm.pow 2)
    (M := C*x*Real.log (4*x)^4) (fun δ hδ => by
      convert H x hx δ hδ using 1 <;> ring)
  have hcast : ((2*n+1 : ℕ) : ℝ) = x := by dsimp [x]; push_cast; ring
  change 2 * ‖psi chiFour x (1/4)‖^2 ≤ C*x*Real.log (4*x)^4 at hpoint
  rw [← hcast, quarter, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (oddMass_nonneg _), hcast] at hpoint
  have htop : C * x * Real.log (4*x)^4 ≤ L^2*x^2/256 := by
    calc
      _ ≤ C*x * (L^2/(1024*C) * (4*x)) := mul_le_mul_of_nonneg_left hlog4 (by positivity)
      _ = _ := by field_simp; ring
  have hx2 := pow_le_pow_left₀ hpos.le hx3 2
  have hm2 := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)*L/2) hm 2
  have hnl : 0 < (n:ℝ)^2*L^2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hx2 (sq_nonneg L)]

/-- An unconditional negative answer to the proposed uniform translated estimate. -/
theorem not_translatedEstimate : ¬ translatedEstimate := by
  rintro ⟨C, hC, h⟩
  exact no_constant_at_quarter C hC (fun x hx δ hδ => by
    simpa using h 4 chiFour chiFour_ne_one x hx (1/4) δ hδ)

#print axioms not_translatedEstimate

end
end OMA.S_mo_504287
