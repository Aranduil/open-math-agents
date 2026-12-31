import OMAReductions.R_Erdos402_erdos_402_variants_equality_R1_H2_R1

/-!
Dusart, Estimates of Some Functions Over Primes without R.H., Theorem 5.2.
Finite checkpoints for θ and ψ are separated from the effective PNT tail.
The prime-power comparison uses Mathlib's Costa–Pereira inequality.
-/

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1_H1_R1

/-- A finite integer cover of the low interval. Each block is certified by its two θ values. -/
def H1 : Prop :=
  ∀ k : ℕ, 7713133853 ≤ k → k < 4000000000000 →
    ∃ a b : ℕ, 1 < a ∧ a ≤ k ∧ k < b ∧ b ≤ 4000000000000 ∧
      (b : ℝ) - (1/100 : ℝ)*a/(Real.log b)^2 ≤ Chebyshev.theta a ∧
      Chebyshev.theta (b-1 : ℕ) ≤ (a : ℝ)+(1/100 : ℝ)*a/(Real.log b)^2

/-- A finite integer ψ estimate. The one-unit shift in the logarithm accommodates real floors. -/
def H2 : Prop :=
  ∀ k : ℕ, 4000000000000 ≤ k → Real.log k < 61000 →
    |Chebyshev.psi k - (k:ℝ)| ≤ (0.0092 : ℝ)*k/(Real.log k+1)^2

/-- The independent effective PNT bound beyond the finite calculations. -/
def H3 : Prop :=
  ∀ z : ℝ, Real.exp 61000 ≤ z →
    |Chebyshev.psi z-z| ≤ (0.0093 : ℝ)*z/(Real.log z)^2

/-- A rectangular enclosure for a block of integer theta values implies the strict
real-variable bound throughout the half-open interval. Using log b, even equality
in the two input inequalities causes no loss at an integer inside the block. -/
theorem theta_on_block {a b : ℕ} (ha : 1 < a) {x : ℝ}
    (hx₁ : (a : ℝ) ≤ x) (hx₂ : x < b)
    (lower : (b : ℝ) - (1/100 : ℝ)*a/(Real.log b)^2 ≤ Chebyshev.theta a)
    (upper : Chebyshev.theta (b - 1 : ℕ) ≤ (a : ℝ) + (1/100 : ℝ)*a/(Real.log b)^2) :
    |Chebyshev.theta x - x| < (1/100 : ℝ)*x/(Real.log x)^2 := by
  have a1 : (1 : ℝ) < a := by exact_mod_cast ha
  have xp : 0 < x := by linarith
  have lx : 0 < Real.log x := Real.log_pos (by linarith)
  have logs : Real.log x < Real.log b := Real.log_lt_log xp hx₂
  have den : (Real.log x)^2 < (Real.log b)^2 := pow_lt_pow_left₀ logs lx.le (by decide)
  have delta : (1/100 : ℝ)*a/(Real.log b)^2 < (1/100 : ℝ)*x/(Real.log x)^2 := calc
    (1/100 : ℝ)*a/(Real.log b)^2 < (1/100 : ℝ)*a/(Real.log x)^2 :=
      div_lt_div_of_pos_left (by positivity) (by positivity) den
    _ ≤ _ := div_le_div_of_nonneg_right (by gcongr) (sq_nonneg _)
  have high : ⌊x⌋₊ < b := (Nat.floor_lt xp.le).mpr hx₂
  have hbound : ∀ k l : ℕ, k ≤ l → Chebyshev.theta k ≤ Chebyshev.theta l := by
    intro k l h
    exact Chebyshev.theta_mono (by exact_mod_cast h)
  have lθ : Chebyshev.theta a ≤ Chebyshev.theta x := Chebyshev.theta_mono hx₁
  have uθ : Chebyshev.theta x ≤ Chebyshev.theta (b - 1 : ℕ) := by
    rw [Chebyshev.theta_eq_theta_coe_floor x]
    exact hbound _ _ (by omega)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩



open Real Finset

private lemma exp_base : (1.62145 : ℝ) ≤ exp (29/60) := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (29/60:ℝ)) 6)
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

/-- The normalized expression t^m exp(-jt/60) decreases after 29 for the six terms we use. -/
private lemma term_at_cutoff (m j : ℕ) {t : ℝ} (ht : 29 ≤ t)
    (decay : (m:ℝ)/29 ≤ (j:ℝ)/60) :
    t^m * exp (t*(1-(j:ℝ)/60)) ≤ (29^m / (1.62145:ℝ)^j) * exp t := by
  have tan : t ≤ 29 * exp ((t-29)/29) := by linarith [Real.add_one_le_exp ((t-29)/29)]
  have pow := pow_le_pow_left₀ (by linarith : 0 ≤ t) tan m
  rw [mul_pow, ← Real.exp_nat_mul] at pow
  have rate : (m:ℝ)*((t-29)/29) ≤ ((j:ℝ)/60)*(t-29) := by
    calc _ = (m:ℝ)/29*(t-29) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right decay (sub_nonneg.mpr ht)
  have major := pow.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr rate) (by positivity))
  have beta := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.62145) exp_base j
  rw [← Real.exp_nat_mul] at beta
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (29^m * exp ((j:ℝ)/60*(t-29))) * exp (t*(1-(j:ℝ)/60)) *
          exp ((j:ℝ)*(29/60)) := by gcongr
    _ = _ := by
      rw [mul_assoc (29^m),mul_assoc (29^m),← Real.exp_add,← Real.exp_add]
      congr 2
      ring

private noncomputable def coeff (s : ℝ) (i j : ℕ) :=
  (1.387:ℝ) * (29^2 / (1.62145:ℝ)^i) + 2*s*(29^3 / (1.62145:ℝ)^j)

private lemma psi_root {t s : ℝ} {i j : ℕ} (ht : 29 ≤ t) (hs : 0 ≤ s)
    (hi : 1-(i:ℝ)/60=s) (hj : 1-(j:ℝ)/60=s/2)
    (h2 : (2:ℝ)/29 ≤ (i:ℝ)/60) (h3 : (3:ℝ)/29 ≤ (j:ℝ)/60) :
    Chebyshev.psi (exp (t*s)) * t^2 ≤ coeff s i j * exp t := by
  have log4 : log 4 ≤ (1.387:ℝ) := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have psi := Chebyshev.psi_le (Real.one_le_exp (mul_nonneg (by linarith : 0≤t) hs))
  rw [Real.log_exp,Real.sqrt_eq_rpow,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp] at psi
  have p2 := term_at_cutoff 2 i ht h2
  have p3 := term_at_cutoff 3 j ht h3
  rw [hi] at p2
  rw [hj] at p3
  calc
    _ ≤ (log 4 * exp (t*s) + 2*exp (t*s*(1/2))*(t*s))*t^2 :=
      mul_le_mul_of_nonneg_right psi (sq_nonneg t)
    _ = log 4*(t^2*exp (t*s)) + 2*s*(t^3*exp (t*(s/2))) := by
      rw [show t*s*(1/2)=t*(s/2) by ring]
      ring
    _ ≤ 1.387*((29^2/(1.62145:ℝ)^i)*exp t) + 2*s*((29^3/(1.62145:ℝ)^j)*exp t) := by
      gcongr
    _ = _ := by unfold coeff; ring

/-- For all z ≥ exp 29, prime powers consume at most 0.000603 of the coefficient of
z / log²z in a transfer from ψ to θ. -/
theorem psi_sub_theta_le {z : ℝ} (hz : exp 29 ≤ z) :
    Chebyshev.psi z - Chebyshev.theta z ≤ (0.000603:ℝ)*z/(log z)^2 := by
  have zp := (Real.exp_pos 29).trans_le hz
  let t := log z
  have ht : 29 ≤ t := by simpa [t] using Real.log_le_log (Real.exp_pos 29) hz
  have cp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi z
  simp only [Real.rpow_def_of_pos zp] at cp
  have a := psi_root (s := (2:ℝ)⁻¹) (i := 30) (j := 45) ht (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := psi_root (s := (3:ℝ)⁻¹) (i := 40) (j := 50) ht (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c := psi_root (s := (5:ℝ)⁻¹) (i := 48) (j := 54) ht (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have total := add_le_add (add_le_add a b) c
  apply (le_div_iff₀ (sq_pos_of_pos (by linarith : 0<t))).2
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right cp (sq_nonneg t)
    _ ≤ (coeff 2⁻¹ 30 45 + coeff 3⁻¹ 40 50 + coeff 5⁻¹ 48 54)*exp t := by
      simpa only [add_mul, t] using total
    _ ≤ _ := by
      rw [show exp t = z from Real.exp_log zp]
      apply mul_le_mul_of_nonneg_right _ zp.le
      norm_num [coeff]

private theorem exp29_lt_four_trillion : exp 29 < 4000000000000 := by
  calc
    exp 29 = (exp 1)^29 := by simp
    _ ≤ (2.719:ℝ)^29 := pow_le_pow_left₀ (exp_pos _).le (by linarith only [exp_one_lt_d9]) _
    _ < _ := by norm_num

/-- For log z ≥ 29 a whole unit of floor error costs at most 0.0001 z/log² z. -/
theorem floor_allowance {z : ℝ} (hz : exp 29 ≤ z) :
    1 ≤ (0.0001 : ℝ)*z/(log z)^2 := by
  have zp : 0 < z := (exp_pos _).trans_le hz
  let L := log z
  have hL : 29 ≤ L := by simpa [L] using log_le_log (exp_pos 29) hz
  have Lpos : 0 < L := by linarith
  have power : 403200000 ≤ L^6 :=
    (by norm_num : (403200000:ℝ) ≤ 29^6).trans (pow_le_pow_left₀ (by norm_num) hL 6)
  have ser := Real.pow_div_factorial_le_exp L Lpos.le 8
  norm_num [Nat.factorial] at ser
  rw [show exp L = z from exp_log zp] at ser
  change 1 ≤ 0.0001*z/L^2
  apply (le_div_iff₀ (sq_pos_of_pos Lpos)).2
  nlinarith only [ser, mul_le_mul_of_nonneg_right power (sq_nonneg L)]

/-- A finite ψ estimate at the floor transfers to the real argument with an explicit unit of loss. -/
theorem psi_real_of_integer {z : ℝ} (hz : 4000000000000 ≤ z)
    (integerBound : |Chebyshev.psi ⌊z⌋₊ - (⌊z⌋₊:ℝ)| ≤
      (0.0092:ℝ)*⌊z⌋₊/(log ⌊z⌋₊+1)^2) :
    |Chebyshev.psi z-z| ≤ (0.0093:ℝ)*z/(log z)^2 := by
  let k := ⌊z⌋₊
  have zp : 0 < z := by linarith
  have kl : 4000000000000 ≤ k := Nat.le_floor (by exact_mod_cast hz)
  have kr : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have kp : (0:ℝ) < k := by linarith
  have kz : (k:ℝ) ≤ z := Nat.floor_le zp.le
  have zk : z < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have lz : 0 < log z := log_pos (by linarith)
  have scaled : z ≤ (k:ℝ)*exp 1 := by
    nlinarith only [zk, kr, mul_le_mul_of_nonneg_left exp_one_gt_two.le kp.le]
  have logs := log_le_log zp scaled
  rw [log_mul kp.ne' (exp_pos 1).ne', log_exp] at logs
  have r := div_le_div₀ (by positivity : 0 ≤ (0.0092:ℝ)*z) (mul_le_mul_of_nonneg_left kz (by norm_num : 0 ≤ (0.0092:ℝ)))
    (sq_pos_of_pos lz) (pow_le_pow_left₀ lz.le logs 2)
  have allowance := floor_allowance (exp29_lt_four_trillion.le.trans hz)
  have small : |(k:ℝ)-z| ≤ 1 := by rw [abs_of_nonpos (sub_nonpos.mpr kz)]; linarith
  have htheta := abs_sub_le (Chebyshev.psi k) (k:ℝ) z
  rw [Chebyshev.psi_eq_psi_coe_floor z]
  change |Chebyshev.psi k-z| ≤ _
  change |Chebyshev.psi k-(k:ℝ)| ≤ _ at integerBound
  calc
    _ ≤ 0.0092*z/(log z)^2 + 0.0001*z/(log z)^2 :=
      htheta.trans (add_le_add (integerBound.trans r) (small.trans allowance))
    _ = _ := by ring

/-- The weighted-window application needs only the two ψ inputs, since its entire
interval lies above four trillion. Positivity of the slack gives strict Dusart here. -/
theorem strict_above_four_trillion (middle : H2) (tail : H3) {z : ℝ}
    (onset : 4000000000000 ≤ z) :
    |Chebyshev.theta z-z| < (1/100:ℝ)*z/(log z)^2 := by
  have zp : 0 < z := by linarith
  have at29 := exp29_lt_four_trillion.le.trans onset
  have lz := log_pos (show 1 < z by linarith)
  have hp : |Chebyshev.psi z-z| ≤ (0.0093:ℝ)*z/(log z)^2 := by
    by_cases high : exp 61000 ≤ z
    · exact tail z high
    · apply psi_real_of_integer onset
      have kl : 4000000000000 ≤ ⌊z⌋₊ := Nat.le_floor (by exact_mod_cast onset)
      have kp : (0:ℝ) < ⌊z⌋₊ := by exact_mod_cast (show 0 < ⌊z⌋₊ by omega)
      have lcut : log z < 61000 := by simpa using log_lt_log zp (lt_of_not_ge high)
      exact middle _ kl ((log_le_log kp (Nat.floor_le zp.le)).trans_lt lcut)
  have pp := psi_sub_theta_le at29
  have nonneg := Chebyshev.theta_le_psi z
  have sl : (0.0093:ℝ)*z/(log z)^2 + 0.000603*z/(log z)^2 < 1/100*z/(log z)^2 := by
    rw [←add_div,←add_mul]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by norm_num) zp) (sq_pos_of_pos lz)
  obtain ⟨hmin,hmax⟩ := abs_le.mp hp
  exact abs_lt.mpr ⟨by linarith only [hmin,pp,sl],
    by linarith only [hmax,nonneg,sl,show 0 ≤ 0.000603*z/(log z)^2 by positivity]⟩


theorem main : H1 → H2 → H3 → OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.H1 := by
  intro low middle tail z hz
  have zp : 0 < z := by linarith
  by_cases below : z < 4000000000000
  · have kl : 7713133853 ≤ ⌊z⌋₊ := Nat.le_floor (by exact_mod_cast hz.le)
    have ku : ⌊z⌋₊ < 4000000000000 := (Nat.floor_lt zp.le).2 (by exact_mod_cast below)
    obtain ⟨a,b,ha,hak,hkb,_,hl,hu⟩ := low _ kl ku
    exact theta_on_block ha ((Nat.le_floor_iff zp.le).mp hak) ((Nat.floor_lt zp.le).mp hkb) hl hu
  exact strict_above_four_trillion middle tail (le_of_not_gt below)

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1_H1_R1
