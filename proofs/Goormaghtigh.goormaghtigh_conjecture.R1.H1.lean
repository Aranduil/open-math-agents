import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1
import Mathlib

-- Step Goormaghtigh.goormaghtigh_conjecture.R1.H1.R2.H2: hypothesis H2 of reduction
-- Goormaghtigh.goormaghtigh_conjecture.R1.H1.R2
-- Credit: @JasonSandoz
-- H2 := ∀ x y n : ℕ, 3 ≤ y → y < x → 5 ≤ n → Odd n → y ∣ x * (x + 1) →
--     x ^ 2 + x + 1 = Goormaghtigh.repunit y n →
--     x ^ 2 + x + 1 = 31 ∨ x ^ 2 + x + 1 = 8191
--
-- Desk letters: x is the larger base (3-digit side), y the smaller base
-- (n-digit side), n odd, n ≥ 5. Since y ≥ 3, neither known solution
-- (y, x, n) = (2, 5, 5), (2, 90, 13) can occur, so H2 is proved by
-- deriving a contradiction from the unconditional H1 classification
-- h1_unconditional_geom below: the only solutions of
-- repunit y n = repunit x 3 at odd n ≥ 5, y ≥ 2 are those two.
--
-- Argument (all formalized below, no external hypotheses):
-- * y in [3, 39]: quadratic-order / class-group argument. Prime-power
--   bases by q-adic valuation (stride instances y = 3, 4, 7); composite
--   bases by generated non-principality certificates with Rule A/B kills.
-- * y ≥ 40, n ≥ 15: Bennett-Gherga-Kreso Pade approximation.
-- * n in {5, 7, 9} inline Runge square-squeezing; n = 11, 13 Runge
--   ceiling plus finite kernel checks; y = 2 Ramanujan-Nagell
--   (namespace body adapted from the upstream R1.H1.R2.H1 proof,
--   credit @mjkang-estrella, Apache-2.0).

/- ===== assembly section: bridge (quad_ideal_bridge.lean) ===== -/

/-!
# Quadratic-order bridge for H1 finite bases (5/6 core lemmas proved)

Order `O_a = ℤ[ω_a]`, `ω_a² = r_a·ω_a - s_a`, by parity of `a`:
  a even: ω_a = (1+θ)/2, (r, s) = (1, a(3a-2)/4)
  a odd:  ω_a = θ/2,     (r, s) = (0, (a-1)(3a+1)/4)

Discharged in this file (standard axioms only, zero nlinarith):
  1. `disc_eq`, `disc_neg`
  2. `gamma_identities` (all 6 exact identities, both parities)
  3. `beta_norms` (`N(β₋) = N(β₊) = a^(2k+2)` on a solution)
  4. `units` (`N(ζ) = 1 → ζ = ±1` for all `a ≥ 3`)
  5. `nonprincipal_of_cert` (fixed with `N(μ)·𝔌.N = N(ν)·𝔍.N`; one-way `→`)
  6. `aligned_recurrence` + `aligned_yCoeff_eq_pm_one` (direct hook to `eq_seqC`)

Remaining open layer (in ideal-factorization / spike files):
  - Prime-power `aligned_eq`
  - Composite pattern split + Rule A / Rule B certificate table for `a ∈ [6, 39]`.
-/

namespace GoormaghtighQuadBridge

/-- Element `x + y·ω` of the order `ℤ[ω]`, `ω² = r·ω - s`. -/
structure QuadElt where
  x : ℤ
  y : ℤ
deriving DecidableEq

namespace QuadElt

theorem ext {α β : QuadElt} (hx : α.x = β.x) (hy : α.y = β.y) : α = β := by
  obtain ⟨x1, y1⟩ := α
  obtain ⟨x2, y2⟩ := β
  dsimp only at hx hy
  rw [hx, hy]

def add (α β : QuadElt) : QuadElt := ⟨α.x + β.x, α.y + β.y⟩
def neg (α : QuadElt) : QuadElt := ⟨-α.x, -α.y⟩
def sub (α β : QuadElt) : QuadElt := ⟨α.x - β.x, α.y - β.y⟩
def smul (c : ℤ) (α : QuadElt) : QuadElt := ⟨c * α.x, c * α.y⟩
def mul (r s : ℤ) (α β : QuadElt) : QuadElt :=
  ⟨α.x * β.x - s * α.y * β.y,
   α.x * β.y + α.y * β.x + r * α.y * β.y⟩
/-- Conjugate: `ω ↦ r - ω`. -/
def conj (r : ℤ) (α : QuadElt) : QuadElt := ⟨α.x + r * α.y, -α.y⟩
/-- Norm `N(x + yω) = x² + r·x·y + s·y²`. -/
def norm (r s : ℤ) (α : QuadElt) : ℤ :=
  α.x ^ 2 + r * α.x * α.y + s * α.y ^ 2
/-- Trace `2x + r·y`. -/
def trace (r : ℤ) (α : QuadElt) : ℤ := 2 * α.x + r * α.y

theorem mul_one_right (r s : ℤ) (α : QuadElt) : mul r s α ⟨1, 0⟩ = α := by
  apply QuadElt.ext <;> dsimp [mul] <;> ring

theorem mul_one_left (r s : ℤ) (α : QuadElt) : mul r s ⟨1, 0⟩ α = α := by
  apply QuadElt.ext <;> dsimp [mul] <;> ring

theorem mul_neg_one_left (r s : ℤ) (α : QuadElt) : mul r s ⟨-1, 0⟩ α = neg α := by
  apply QuadElt.ext <;> dsimp [mul, neg] <;> ring

theorem mul_assoc (r s : ℤ) (α β γ : QuadElt) :
    mul r s (mul r s α β) γ = mul r s α (mul r s β γ) := by
  apply QuadElt.ext <;> dsimp [mul] <;> ring

theorem norm_mul (r s : ℤ) (α β : QuadElt) :
    norm r s (mul r s α β) = norm r s α * norm r s β := by
  dsimp [norm, mul]; ring

theorem norm_smul (r s c : ℤ) (α : QuadElt) :
    norm r s (smul c α) = c ^ 2 * norm r s α := by
  dsimp [norm, smul]; ring

theorem mul_conj (r s : ℤ) (α : QuadElt) :
    mul r s α (conj r α) = ⟨norm r s α, 0⟩ := by
  apply QuadElt.ext <;> dsimp [mul, conj, norm] <;> ring

theorem conj_conj (r : ℤ) (α : QuadElt) : conj r (conj r α) = α := by
  apply QuadElt.ext <;> dsimp [conj] <;> ring

theorem norm_conj (r s : ℤ) (α : QuadElt) :
    norm r s (conj r α) = norm r s α := by
  dsimp [norm, conj]; ring

theorem norm_eq_one_of_isUnit {r s : ℤ} {α β : QuadElt}
    (h : mul r s α β = ⟨1, 0⟩) : norm r s α ∣ 1 := by
  have h1 : norm r s α * norm r s β = 1 := by
    rw [← norm_mul, h]; dsimp [norm]; ring
  exact ⟨norm r s β, h1.symm⟩

end QuadElt

/-- Discriminant of the order: `r² - 4s`. -/
def disc (r s : ℤ) : ℤ := r ^ 2 - 4 * s

/-- `4 · norm = trace² - disc · y²`. Positivity workhorse. -/
theorem four_mul_norm (r s : ℤ) (α : QuadElt) :
    4 * QuadElt.norm r s α
      = QuadElt.trace r α ^ 2 - disc r s * α.y ^ 2 := by
  dsimp [QuadElt.norm, QuadElt.trace, disc]; ring

private theorem one_le_sq_of_ne_zero {z : ℤ} (hz : z ≠ 0) : (1 : ℤ) ≤ z ^ 2 := by
  have hsq : z ^ 2 = z * z := by ring
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · have h1 := mul_le_mul_of_nonpos_left (by omega : z ≤ -1) (by omega : z ≤ 0)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (by omega : (1 : ℤ) ≤ z) (by omega : (0 : ℤ) ≤ z)
    linarith

theorem eq_zero_of_sq_add_lt {D x y : ℤ} (hD : D < 0)
    (h : x ^ 2 + (-D) * y ^ 2 < -D) : y = 0 := by
  by_contra hy
  have hy1 : (1 : ℤ) ≤ y ^ 2 := one_le_sq_of_ne_zero hy
  have hmul : -D ≤ (-D) * y ^ 2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hy1 (by omega : (0 : ℤ) ≤ -D)
  linarith [sq_nonneg x, hmul]

theorem norm_pos_of_ne_zero {r s : ℤ} (hD : disc r s < 0)
    {α : QuadElt} (hα : α ≠ ⟨0, 0⟩) : 0 < QuadElt.norm r s α := by
  have h4 := four_mul_norm r s α
  by_cases hy : α.y = 0
  · have hx : α.x ≠ 0 := fun hx0 => hα (by apply QuadElt.ext <;> assumption)
    have hx2 : (1 : ℤ) ≤ α.x ^ 2 := one_le_sq_of_ne_zero hx
    have htr : QuadElt.trace r α = 2 * α.x := by dsimp [QuadElt.trace]; rw [hy]; ring
    have h0 : disc r s * α.y ^ 2 = 0 := by rw [hy]; ring
    have h4x : (2 * α.x) ^ 2 = 4 * α.x ^ 2 := by ring
    rw [htr, h0, h4x] at h4
    linarith
  · have hy2 : (1 : ℤ) ≤ α.y ^ 2 := one_le_sq_of_ne_zero hy
    have hmul : -disc r s ≤ (-disc r s) * α.y ^ 2 := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hy2 (by omega : (0 : ℤ) ≤ -disc r s)
    have hring : QuadElt.trace r α ^ 2 + (-disc r s) * α.y ^ 2
        = QuadElt.trace r α ^ 2 - disc r s * α.y ^ 2 := by ring
    linarith [sq_nonneg (QuadElt.trace r α)]

/-! ## The order `O_a` by parity -/

def rOf (a : ℕ) : ℤ := if Even a then 1 else 0

def sOf (a : ℕ) : ℤ :=
  if Even a then (a : ℤ) * (3 * a - 2) / 4
  else ((a : ℤ) - 1) * (3 * a + 1) / 4

def gammaElt (a b : ℕ) : QuadElt :=
  if Even a then ⟨(a - 1 : ℤ) * b + ((a : ℤ) - 2) / 2, 1⟩
  else ⟨((a : ℤ) - 1) / 2 * (2 * b + 1), 1⟩

def gamma1 (a : ℕ) : QuadElt := gammaElt a 0

theorem gammaElt_y (a b : ℕ) : (gammaElt a b).y = 1 := by
  by_cases he : Even a
  · simp only [gammaElt, if_pos he]
  · simp only [gammaElt, if_neg he]

def alphaBar (a : ℕ) : QuadElt :=
  if Even a then ⟨((a : ℤ) + 2) / 2, -1⟩
  else ⟨((a : ℤ) + 1) / 2, -1⟩

def betaMinus (a b : ℕ) : QuadElt :=
  if Even a then ⟨(a : ℤ) * (b + 2) / 2, -(b : ℤ)⟩
  else ⟨((a : ℤ) * b + 2 * a - b) / 2, -(b : ℤ)⟩

def betaPlus (a b : ℕ) : QuadElt :=
  if Even a then ⟨(a : ℤ) * (b + 2) / 2 - b, (b : ℤ)⟩
  else ⟨((a : ℤ) * b + 2 * a - b) / 2, (b : ℤ)⟩

def powElt (r s : ℤ) (α : QuadElt) : ℕ → QuadElt
  | 0 => ⟨1, 0⟩
  | k + 1 => QuadElt.mul r s (powElt r s α k) α

/-! ## Parity-reduced forms (eliminate all integer divisions) -/

private theorem ediv4_eq {n q : ℤ} (h : n = 4 * q) : n / 4 = q := by omega
private theorem ediv2_eq {n q : ℤ} (h : n = 2 * q) : n / 2 = q := by omega

private theorem sOf_even {a m : ℕ} (he : Even a) (hm : a = m + m) :
    sOf a = (m : ℤ) * (3 * m - 1) := by
  simp only [sOf, if_pos he]
  exact ediv4_eq (by subst hm; push_cast; ring)

private theorem sOf_odd {a m : ℕ} (ho : ¬ Even a) (hm : a = 2 * m + 1) :
    sOf a = (m : ℤ) * (3 * m + 2) := by
  simp only [sOf, if_neg ho]
  exact ediv4_eq (by subst hm; push_cast; ring)

private theorem gammaElt_even {a m : ℕ} (he : Even a) (hm : a = m + m) (b : ℕ) :
    gammaElt a b = ⟨(2 * (m : ℤ) - 1) * b + ((m : ℤ) - 1), 1⟩ := by
  simp only [gammaElt, if_pos he]
  have hdiv : ((a : ℤ) - 2) / 2 = (m : ℤ) - 1 := ediv2_eq (by subst hm; push_cast; ring)
  rw [hdiv]; subst hm; congr 1; push_cast; ring

private theorem gammaElt_odd {a m : ℕ} (ho : ¬ Even a) (hm : a = 2 * m + 1) (b : ℕ) :
    gammaElt a b = ⟨(m : ℤ) * (2 * b + 1), 1⟩ := by
  simp only [gammaElt, if_neg ho]
  have hdiv : ((a : ℤ) - 1) / 2 = (m : ℤ) := ediv2_eq (by subst hm; push_cast; ring)
  rw [hdiv]

private theorem alphaBar_even {a m : ℕ} (he : Even a) (hm : a = m + m) :
    alphaBar a = ⟨(m : ℤ) + 1, -1⟩ := by
  simp only [alphaBar, if_pos he]
  have hdiv : ((a : ℤ) + 2) / 2 = (m : ℤ) + 1 := ediv2_eq (by subst hm; push_cast; ring)
  rw [hdiv]

private theorem alphaBar_odd {a m : ℕ} (ho : ¬ Even a) (hm : a = 2 * m + 1) :
    alphaBar a = ⟨(m : ℤ) + 1, -1⟩ := by
  simp only [alphaBar, if_neg ho]
  have hdiv : ((a : ℤ) + 1) / 2 = (m : ℤ) + 1 := ediv2_eq (by subst hm; push_cast; ring)
  rw [hdiv]

private theorem betaMinus_even {a m : ℕ} (he : Even a) (hm : a = m + m) (b : ℕ) :
    betaMinus a b = ⟨(m : ℤ) * (b + 2), -(b : ℤ)⟩ := by
  simp only [betaMinus, if_pos he]
  have hdiv : (a : ℤ) * (b + 2) / 2 = (m : ℤ) * (b + 2) :=
    ediv2_eq (by subst hm; push_cast; ring)
  rw [hdiv]

private theorem betaMinus_odd {a m : ℕ} (ho : ¬ Even a) (hm : a = 2 * m + 1) (b : ℕ) :
    betaMinus a b = ⟨(m : ℤ) * b + 2 * m + 1, -(b : ℤ)⟩ := by
  simp only [betaMinus, if_neg ho]
  have hdiv : ((a : ℤ) * b + 2 * a - b) / 2 = (m : ℤ) * b + 2 * m + 1 :=
    ediv2_eq (by subst hm; push_cast; ring)
  rw [hdiv]

theorem betaPlus_eq_conj_betaMinus (a b : ℕ) :
    betaPlus a b = QuadElt.conj (rOf a) (betaMinus a b) := by
  by_cases he : Even a
  · simp only [betaPlus, betaMinus, rOf, QuadElt.conj, if_pos he]
    apply QuadElt.ext <;> dsimp <;> ring
  · simp only [betaPlus, betaMinus, rOf, QuadElt.conj, if_neg he]
    apply QuadElt.ext <;> dsimp <;> ring

/-! ## Discharged Bridge Fields (1)–(5) -/

/-- (1) Discriminant identity: `disc (rOf a) (sOf a) = -(a-1)(3a+1)`. -/
theorem disc_eq (a : ℕ) :
    disc (rOf a) (sOf a) = -((a : ℤ) - 1) * (3 * a + 1) := by
  by_cases he : Even a
  · obtain ⟨m, hm⟩ := he
    rw [disc, rOf, if_pos ⟨m, hm⟩, sOf_even ⟨m, hm⟩ hm]
    subst hm; push_cast; ring
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp he
    rw [disc, rOf, if_neg he, sOf_odd he hm]
    subst hm; push_cast; ring

theorem disc_neg {a : ℕ} (ha : 3 ≤ a) : disc (rOf a) (sOf a) < 0 := by
  rw [disc_eq a]
  have ha3 : (3 : ℤ) ≤ a := by exact_mod_cast ha
  have hprod : (2 : ℤ) * 10 ≤ ((a : ℤ) - 1) * (3 * a + 1) :=
    mul_le_mul (by omega) (by omega) (by omega) (by omega)
  linarith

/-- (2) All six exact identities in `O_a`, both parities. -/
theorem gamma_identities (a b : ℕ) :
    QuadElt.norm (rOf a) (sOf a) (gamma1 a) = ((a : ℤ) - 1) * a ∧
    QuadElt.norm (rOf a) (sOf a) (alphaBar a) = (a : ℤ) ^ 2 ∧
    QuadElt.mul (rOf a) (sOf a) (gamma1 a) (gamma1 a)
      = QuadElt.smul (-((a : ℤ) - 1)) (alphaBar a) ∧
    QuadElt.trace (rOf a) (alphaBar a) = (a : ℤ) + 1 ∧
    QuadElt.mul (rOf a) (sOf a) (gammaElt a b)
        (QuadElt.conj (rOf a) (gamma1 a))
      = QuadElt.smul ((a : ℤ) - 1) (betaMinus a b) ∧
    QuadElt.mul (rOf a) (sOf a)
        (QuadElt.conj (rOf a) (gammaElt a b)) (gamma1 a)
      = QuadElt.smul ((a : ℤ) - 1) (betaPlus a b) := by
  by_cases he : Even a
  · obtain ⟨m, hm⟩ := he
    have he' : Even a := ⟨m, hm⟩
    have hr : rOf a = 1 := by simp only [rOf, if_pos he']
    have hs := sOf_even he' hm
    have hg := gammaElt_even he' hm b
    have hg1 : gamma1 a = ⟨(m : ℤ) - 1, 1⟩ := by
      unfold gamma1; rw [gammaElt_even he' hm 0]; exact QuadElt.ext (by dsimp; ring) rfl
    have haB := alphaBar_even he' hm
    have hbm := betaMinus_even he' hm b
    have hbp : betaPlus a b = ⟨(m : ℤ) * (b + 2) - b, (b : ℤ)⟩ := by
      rw [betaPlus_eq_conj_betaMinus, hr, hbm]; apply QuadElt.ext <;> dsimp [QuadElt.conj] <;> ring
    rw [hr, hs, hg, hg1, haB, hbm, hbp]
    subst hm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [QuadElt.norm]; ring
    · dsimp [QuadElt.norm]; ring
    · apply QuadElt.ext <;> dsimp [QuadElt.mul, QuadElt.smul] <;> ring
    · dsimp [QuadElt.trace]; ring
    · apply QuadElt.ext <;> dsimp [QuadElt.mul, QuadElt.conj, QuadElt.smul] <;> ring
    · apply QuadElt.ext <;> dsimp [QuadElt.mul, QuadElt.conj, QuadElt.smul] <;> ring
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp he
    have hr : rOf a = 0 := by simp only [rOf, if_neg he]
    have hs := sOf_odd he hm
    have hg := gammaElt_odd he hm b
    have hg1 : gamma1 a = ⟨(m : ℤ), 1⟩ := by
      unfold gamma1; rw [gammaElt_odd he hm 0]; exact QuadElt.ext (by dsimp; ring) rfl
    have haB := alphaBar_odd he hm
    have hbm := betaMinus_odd he hm b
    have hbp : betaPlus a b = ⟨(m : ℤ) * b + 2 * m + 1, (b : ℤ)⟩ := by
      rw [betaPlus_eq_conj_betaMinus, hr, hbm]; apply QuadElt.ext <;> dsimp [QuadElt.conj] <;> ring
    rw [hr, hs, hg, hg1, haB, hbm, hbp]
    subst hm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [QuadElt.norm]; ring
    · dsimp [QuadElt.norm]; ring
    · apply QuadElt.ext <;> dsimp [QuadElt.mul, QuadElt.smul] <;> ring
    · dsimp [QuadElt.trace]; ring
    · apply QuadElt.ext <;> dsimp [QuadElt.mul, QuadElt.conj, QuadElt.smul] <;> ring
    · apply QuadElt.ext <;> dsimp [QuadElt.mul, QuadElt.conj, QuadElt.smul] <;> ring

theorem trace_gammaElt (a b : ℕ) :
    QuadElt.trace (rOf a) (gammaElt a b) = ((a : ℤ) - 1) * (2 * b + 1) := by
  by_cases he : Even a
  · obtain ⟨m, hm⟩ := he
    rw [rOf, if_pos ⟨m, hm⟩, gammaElt_even ⟨m, hm⟩ hm b]
    dsimp [QuadElt.trace]; subst hm; push_cast; ring
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp he
    rw [rOf, if_neg he, gammaElt_odd he hm b]
    dsimp [QuadElt.trace]; subst hm; push_cast; ring

/-- (3) On a solution, `N(β₋) = N(β₊) = a^(2k+2)`. -/
theorem beta_norms {a : ℕ} (ha : 3 ≤ a) (b k : ℕ)
    (hsol : ((a : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * a + 1)
        = 4 * (a : ℤ) ^ (2 * k + 1)) :
    QuadElt.norm (rOf a) (sOf a) (betaMinus a b) = (a : ℤ) ^ (2 * k + 2) ∧
    QuadElt.norm (rOf a) (sOf a) (betaPlus a b) = (a : ℤ) ^ (2 * k + 2) := by
  have hgy : (gammaElt a b).y = 1 := gammaElt_y a b
  have hN_gamma : QuadElt.norm (rOf a) (sOf a) (gammaElt a b)
      = ((a : ℤ) - 1) * (a : ℤ) ^ (2 * k + 1) := by
    have h4 := four_mul_norm (rOf a) (sOf a) (gammaElt a b)
    rw [trace_gammaElt, disc_eq, hgy] at h4
    have h4' : 4 * QuadElt.norm (rOf a) (sOf a) (gammaElt a b)
        = 4 * (((a : ℤ) - 1) * (a : ℤ) ^ (2 * k + 1)) := by
      linear_combination h4 + ((a : ℤ) - 1) * hsol
    linarith
  have hid := gamma_identities a b
  have hmulN := congrArg (QuadElt.norm (rOf a) (sOf a)) hid.2.2.2.2.1
  rw [QuadElt.norm_mul, QuadElt.norm_conj, hN_gamma, hid.1, QuadElt.norm_smul] at hmulN
  have hpow : (a : ℤ) ^ (2 * k + 2) = (a : ℤ) ^ (2 * k + 1) * (a : ℤ) := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]
  have hbm_eq : ((a : ℤ) - 1) ^ 2 * QuadElt.norm (rOf a) (sOf a) (betaMinus a b)
      = ((a : ℤ) - 1) ^ 2 * (a : ℤ) ^ (2 * k + 2) := by
    linear_combination -hmulN + ((a : ℤ) - 1) ^ 2 * hpow
  have ha1 : ((a : ℤ) - 1) ^ 2 ≠ 0 := by
    have : (2 : ℤ) ≤ (a : ℤ) - 1 := by omega
    exact pow_ne_zero 2 (by omega)
  have hbm : QuadElt.norm (rOf a) (sOf a) (betaMinus a b) = (a : ℤ) ^ (2 * k + 2) :=
    mul_left_cancel₀ ha1 hbm_eq
  refine ⟨hbm, ?_⟩
  rw [betaPlus_eq_conj_betaMinus, QuadElt.norm_conj]
  exact hbm

/-- (4) Units are `{±1}` for all `a ≥ 3` (no exceptional cases). -/
theorem units {a : ℕ} (ha : 3 ≤ a) (ζ : QuadElt)
    (h : QuadElt.norm (rOf a) (sOf a) ζ = 1) :
    ζ = ⟨1, 0⟩ ∨ ζ = ⟨-1, 0⟩ := by
  have ha3 : (3 : ℤ) ≤ a := by exact_mod_cast ha
  have hprod : (2 : ℤ) * 10 ≤ ((a : ℤ) - 1) * (3 * a + 1) :=
    mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have hD : disc (rOf a) (sOf a) < 0 := disc_neg ha
  have h4 := four_mul_norm (rOf a) (sOf a) ζ
  rw [h] at h4
  have hlt : 4 < -disc (rOf a) (sOf a) := by rw [disc_eq a]; linarith
  have hzy : ζ.y = 0 := eq_zero_of_sq_add_lt (x := QuadElt.trace (rOf a) ζ) hD (by
    have hring : QuadElt.trace (rOf a) ζ ^ 2 + (-disc (rOf a) (sOf a)) * ζ.y ^ 2
        = QuadElt.trace (rOf a) ζ ^ 2 - disc (rOf a) (sOf a) * ζ.y ^ 2 := by ring
    linarith)
  have hzx2 : ζ.x ^ 2 = 1 := by
    have hsimp : ζ.x ^ 2 + rOf a * ζ.x * 0 + sOf a * 0 ^ 2 = ζ.x ^ 2 := by ring
    dsimp [QuadElt.norm] at h
    rw [hzy] at h
    linarith
  have hfac : (ζ.x - 1) * (ζ.x + 1) = 0 := by linear_combination hzx2
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; exact QuadElt.ext (by dsimp; omega) hzy
  · right; exact QuadElt.ext (by dsimp; omega) hzy

/-! ## Primitive ideals & (5) fixed certificate non-principality -/

structure IdealCert (r s : ℤ) where
  N : ℕ
  hN : 0 < N
  mem : QuadElt → Prop
  primitive : ∀ m : ℤ, mem ⟨m, 0⟩ → (N : ℤ) ∣ m
  norm_dvd : ∀ α, mem α → (N : ℤ) ∣ QuadElt.norm r s α

def IdealCert.IsPrincipal {r s : ℤ} (𝔍 : IdealCert r s) : Prop :=
  ∃ α : QuadElt, QuadElt.norm r s α = 𝔍.N ∧
    ∀ β, 𝔍.mem β ↔ ∃ γ, β = QuadElt.mul r s α γ

/-- (5) Certificate non-principality (fixed with `hnorm`; one-way `hsub` suffices). -/
theorem nonprincipal_of_cert {a : ℕ} (ha : 3 ≤ a)
    (𝔌 𝔍 : IdealCert (rOf a) (sOf a)) (μ ν : QuadElt)
    (hν : ν ≠ ⟨0, 0⟩)
    (hnorm : QuadElt.norm (rOf a) (sOf a) μ * (𝔌.N : ℤ)
      = QuadElt.norm (rOf a) (sOf a) ν * (𝔍.N : ℤ))
    (hsub : ∀ α, 𝔌.mem α → ∃ τ, 𝔍.mem τ ∧
      QuadElt.mul (rOf a) (sOf a) μ α = QuadElt.mul (rOf a) (sOf a) ν τ)
    (hJ1 : 1 < 𝔍.N)
    (hJlt : 4 * (𝔍.N : ℤ) < ((a : ℤ) - 1) * (3 * a + 1)) :
    ¬ 𝔌.IsPrincipal := by
  intro ⟨η, hηN, hηmem⟩
  have hη_in : 𝔌.mem η := (hηmem η).mpr ⟨⟨1, 0⟩, (QuadElt.mul_one_right _ _ η).symm⟩
  obtain ⟨τ, hτ_in, hmul⟩ := hsub η hη_in
  have hN_mul : QuadElt.norm (rOf a) (sOf a) μ * (𝔌.N : ℤ)
      = QuadElt.norm (rOf a) (sOf a) ν * QuadElt.norm (rOf a) (sOf a) τ := by
    rw [← hηN, ← QuadElt.norm_mul, hmul, QuadElt.norm_mul]
  have hD : disc (rOf a) (sOf a) < 0 := disc_neg ha
  have hν_pos : 0 < QuadElt.norm (rOf a) (sOf a) ν := norm_pos_of_ne_zero hD hν
  have hτN : QuadElt.norm (rOf a) (sOf a) τ = (𝔍.N : ℤ) :=
    mul_left_cancel₀ (by omega : QuadElt.norm (rOf a) (sOf a) ν ≠ 0)
      (by linarith [hnorm, hN_mul])
  have h4 := four_mul_norm (rOf a) (sOf a) τ
  rw [hτN] at h4
  have hlt_disc : 4 * (𝔍.N : ℤ) < -disc (rOf a) (sOf a) := by
    rw [disc_eq a]; linarith
  have hτy : τ.y = 0 := eq_zero_of_sq_add_lt (x := QuadElt.trace (rOf a) τ) hD (by
    have hring : QuadElt.trace (rOf a) τ ^ 2 + (-disc (rOf a) (sOf a)) * τ.y ^ 2
        = QuadElt.trace (rOf a) τ ^ 2 - disc (rOf a) (sOf a) * τ.y ^ 2 := by ring
    linarith)
  have hτ_eq : τ = ⟨τ.x, 0⟩ := QuadElt.ext rfl hτy
  have hτx_sq : τ.x ^ 2 = (𝔍.N : ℤ) := by
    have hsimp : τ.x ^ 2 + rOf a * τ.x * 0 + sOf a * 0 ^ 2 = τ.x ^ 2 := by ring
    dsimp [QuadElt.norm] at hτN
    rw [hτy] at hτN
    linarith
  rw [hτ_eq] at hτ_in
  obtain ⟨q, hq⟩ := 𝔍.primitive τ.x hτ_in
  have hJN_pos : (0 : ℤ) < (𝔍.N : ℤ) := by exact_mod_cast 𝔍.hN
  have h1 : (𝔍.N : ℤ) * ((𝔍.N : ℤ) * q ^ 2) = (𝔍.N : ℤ) * 1 := by
    linear_combination hτx_sq - (τ.x + (𝔍.N : ℤ) * q) * hq
  have h2 : (𝔍.N : ℤ) * q ^ 2 = 1 := mul_left_cancel₀ (by omega) h1
  by_cases hq0 : q = 0
  · rw [hq0] at h2; norm_num at h2
  · have hq2 : (1 : ℤ) ≤ q ^ 2 := one_le_sq_of_ne_zero hq0
    have hJN2 : (2 : ℤ) ≤ (𝔍.N : ℤ) := by exact_mod_cast hJ1
    have hge : (2 : ℤ) * 1 ≤ (𝔍.N : ℤ) * q ^ 2 :=
      mul_le_mul hJN2 hq2 (by omega) (by omega)
    linarith

/-! ## (6) Recurrence hook to `small_bases_3_4_7.lean` and `qadic_aligned.lean` -/

/-- `ω_a`-coefficient of `γ₁ · ᾱ_a^k`. Matches `seqC a k` directly. -/
def yCoeff (a k : ℕ) : ℤ :=
  (QuadElt.mul (rOf a) (sOf a) (gamma1 a)
    (powElt (rOf a) (sOf a) (alphaBar a) k)).y

theorem alphaBar_cayley_hamilton (a : ℕ) :
    QuadElt.mul (rOf a) (sOf a) (alphaBar a) (alphaBar a)
      = QuadElt.sub (QuadElt.smul ((a : ℤ) + 1) (alphaBar a))
          ⟨(a : ℤ) ^ 2, 0⟩ := by
  have hid := gamma_identities a 0
  have htr := hid.2.2.2.1
  have hN := hid.2.1
  dsimp [QuadElt.trace] at htr
  dsimp [QuadElt.norm] at hN
  apply QuadElt.ext <;> dsimp [QuadElt.mul, QuadElt.sub, QuadElt.smul]
  · linear_combination -hN + (alphaBar a).x * htr
  · linear_combination (alphaBar a).y * htr

theorem yCoeff_zero (a : ℕ) : yCoeff a 0 = 1 := by
  unfold yCoeff powElt
  rw [QuadElt.mul_one_right]
  exact gammaElt_y a 0

theorem yCoeff_one (a : ℕ) : yCoeff a 1 = 1 := by
  dsimp only [yCoeff, powElt]
  rw [QuadElt.mul_one_left]
  by_cases he : Even a
  · obtain ⟨m, hm⟩ := he
    have he' : Even a := ⟨m, hm⟩
    have hg1 : gamma1 a = ⟨(m : ℤ) - 1, 1⟩ := by
      unfold gamma1; rw [gammaElt_even he' hm 0]; exact QuadElt.ext (by dsimp; ring) rfl
    rw [rOf, if_pos he', hg1, alphaBar_even he' hm]
    dsimp [QuadElt.mul]; ring
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp he
    have hg1 : gamma1 a = ⟨(m : ℤ), 1⟩ := by
      unfold gamma1; rw [gammaElt_odd he hm 0]; exact QuadElt.ext (by dsimp; ring) rfl
    rw [rOf, if_neg he, hg1, alphaBar_odd he hm]
    dsimp [QuadElt.mul]; ring

theorem yCoeff_succ_succ (a k : ℕ) :
    yCoeff a (k + 2) = ((a : ℤ) + 1) * yCoeff a (k + 1) - (a : ℤ) ^ 2 * yCoeff a k := by
  unfold yCoeff
  set P := QuadElt.mul (rOf a) (sOf a) (gamma1 a)
    (powElt (rOf a) (sOf a) (alphaBar a) k) with hP
  have h1 : QuadElt.mul (rOf a) (sOf a) (gamma1 a)
      (powElt (rOf a) (sOf a) (alphaBar a) (k + 1))
      = QuadElt.mul (rOf a) (sOf a) P (alphaBar a) := by
    dsimp only [powElt]; rw [← QuadElt.mul_assoc, ← hP]
  have h2 : QuadElt.mul (rOf a) (sOf a) (gamma1 a)
      (powElt (rOf a) (sOf a) (alphaBar a) (k + 2))
      = QuadElt.mul (rOf a) (sOf a) P
          (QuadElt.mul (rOf a) (sOf a) (alphaBar a) (alphaBar a)) := by
    dsimp only [powElt]
    rw [← QuadElt.mul_assoc, ← QuadElt.mul_assoc, ← hP, QuadElt.mul_assoc]
  rw [h1, h2, alphaBar_cayley_hamilton a]
  dsimp [QuadElt.mul, QuadElt.sub, QuadElt.smul]; ring

/-- Any aligned solution forces `yCoeff a k = ±1`, feeding directly into `eq_seqC`. -/
theorem aligned_yCoeff_eq_pm_one {a : ℕ} (ha : 3 ≤ a) (b k : ℕ)
    (haligned : ∃ ζ : QuadElt, QuadElt.norm (rOf a) (sOf a) ζ = 1 ∧
      (gammaElt a b = QuadElt.mul (rOf a) (sOf a) ζ
          (QuadElt.mul (rOf a) (sOf a) (gamma1 a)
            (powElt (rOf a) (sOf a) (alphaBar a) k)) ∨
       QuadElt.conj (rOf a) (gammaElt a b)
         = QuadElt.mul (rOf a) (sOf a) ζ
          (QuadElt.mul (rOf a) (sOf a) (gamma1 a)
            (powElt (rOf a) (sOf a) (alphaBar a) k)))) :
    yCoeff a k = 1 ∨ yCoeff a k = -1 := by
  obtain ⟨ζ, hζN, hor⟩ := haligned
  have hcg : (QuadElt.conj (rOf a) (gammaElt a b)).y = -1 := by
    dsimp [QuadElt.conj]; rw [gammaElt_y]
  rcases units ha ζ hζN with rfl | rfl
  · rcases hor with heq | heq
    · rw [QuadElt.mul_one_left] at heq
      left; exact (congrArg QuadElt.y heq).symm.trans (gammaElt_y a b)
    · rw [QuadElt.mul_one_left] at heq
      right; exact (congrArg QuadElt.y heq).symm.trans hcg
  · rcases hor with heq | heq
    · rw [QuadElt.mul_neg_one_left] at heq
      right
      have hy := congrArg QuadElt.y heq
      dsimp only [QuadElt.neg] at hy
      rw [gammaElt_y] at hy; unfold yCoeff; omega
    · rw [QuadElt.mul_neg_one_left] at heq
      left
      have hy := congrArg QuadElt.y heq
      dsimp only [QuadElt.neg] at hy
      rw [hcg] at hy; unfold yCoeff; omega

/-! ## `a = 6` spike data (with direct non-principality proof!) -/

def spikeP2 : IdealCert 1 24 where
  N := 2
  hN := by norm_num
  mem := fun α => 2 ∣ α.x
  primitive := fun m hm => hm
  norm_dvd := by
    intro α ⟨k, hk⟩
    refine ⟨2 * k ^ 2 + k * α.y + 12 * α.y ^ 2, ?_⟩
    dsimp [QuadElt.norm]; rw [hk]; ring

def spikeJ : IdealCert 1 24 where
  N := 16
  hN := by norm_num
  mem := fun α => (16 : ℤ) ∣ α.x - 8 * α.y
  primitive := fun m hm => by simpa using hm
  norm_dvd := by
    intro α ⟨k, hk⟩
    refine ⟨16 * k ^ 2 + 17 * k * α.y + 6 * α.y ^ 2, ?_⟩
    dsimp [QuadElt.norm]
    have hx : α.x = 16 * k + 8 * α.y := by linarith
    rw [hx]; ring

theorem spike_gen_norm : QuadElt.norm 1 24 ⟨8, -3⟩ = 256 := by
  norm_num [QuadElt.norm]

/-- Immediate spike smoke test: `𝔓₂^4` (`spikeJ`) is non-principal in `O_6`. -/
private theorem spikeJ_nonprincipal_aux {r s : ℤ} (hr : r = rOf 6) (hs : s = sOf 6)
    (J : IdealCert r s) (hN : J.N = 16) : ¬ J.IsPrincipal := by
  subst hr; subst hs
  exact nonprincipal_of_cert (a := 6) (by omega) J J ⟨1, 0⟩ ⟨1, 0⟩
    (by decide) rfl (fun α hα => ⟨α, hα, rfl⟩) (by omega) (by omega)

theorem spikeJ_nonprincipal : ¬ spikeJ.IsPrincipal :=
  spikeJ_nonprincipal_aux (by decide) (by decide) spikeJ rfl


end GoormaghtighQuadBridge

/- ===== assembly section: small_bases (small_bases_3_4_7.lean) ===== -/

/- Unconditional p-adic closure of the three remaining small prime/prime-power
   bases a ∈ {3, 4, 7} for H1 (M = 2*k + 1 >= 5, i.e. k >= 2).
   Recurrence: c_0 = 1, c_1 = 1, c_{k+2} = (a + 1) * c_{k+1} - a^2 * c_k.
   Proved via a self-contained 2x2 integer matrix lifting lemma:
     if M = I + p^e * A (p prime, e >= 2) and p ∤ (A * v).1,
     then (M^n * v).1 ≠ v.1 for all n >= 1.
   Instances:
     a = 3: stride r = 4, p = 2, e = 3 (mod 8)
     a = 4: stride r = 3, p = 3, e = 2 (mod 9)
     a = 7: stride r = 4, p = 2, e = 4 (mod 16)
   Zero non-standard axioms, zero nlinarith, zero decide. -/

namespace GoormaghtighSmallBases

/-- Lightweight 2×2 integer matrix to avoid Mathlib Matrix API overhead. -/
structure Mat2 where
  m00 : ℤ
  m01 : ℤ
  m10 : ℤ
  m11 : ℤ

namespace Mat2

theorem ext {A B : Mat2} (h00 : A.m00 = B.m00) (h01 : A.m01 = B.m01)
    (h10 : A.m10 = B.m10) (h11 : A.m11 = B.m11) : A = B := by
  obtain ⟨a00, a01, a10, a11⟩ := A
  obtain ⟨b00, b01, b10, b11⟩ := B
  dsimp only at h00 h01 h10 h11
  rw [h00, h01, h10, h11]

def zero : Mat2 := ⟨0, 0, 0, 0⟩
def one : Mat2 := ⟨1, 0, 0, 1⟩

def add (A B : Mat2) : Mat2 :=
  ⟨A.m00 + B.m00, A.m01 + B.m01, A.m10 + B.m10, A.m11 + B.m11⟩

def mul (A B : Mat2) : Mat2 :=
  ⟨A.m00 * B.m00 + A.m01 * B.m10,
   A.m00 * B.m01 + A.m01 * B.m11,
   A.m10 * B.m00 + A.m11 * B.m10,
   A.m10 * B.m01 + A.m11 * B.m11⟩

def smul (c : ℤ) (A : Mat2) : Mat2 :=
  ⟨c * A.m00, c * A.m01, c * A.m10, c * A.m11⟩

def pow (A : Mat2) : ℕ → Mat2
  | 0 => one
  | n + 1 => mul (pow A n) A

def mulVec (A : Mat2) (v : ℤ × ℤ) : ℤ × ℤ :=
  (A.m00 * v.1 + A.m01 * v.2, A.m10 * v.1 + A.m11 * v.2)

theorem mul_assoc (A B C : Mat2) : mul (mul A B) C = mul A (mul B C) := by
  apply Mat2.ext <;> dsimp [mul] <;> ring

theorem one_mul (A : Mat2) : mul one A = A := by
  apply Mat2.ext <;> dsimp [one, mul] <;> ring

theorem mul_one (A : Mat2) : mul A one = A := by
  apply Mat2.ext <;> dsimp [one, mul] <;> ring

theorem mulVec_one (v : ℤ × ℤ) : mulVec one v = v := by
  ext <;> dsimp [one, mulVec] <;> ring

theorem mulVec_mul (A B : Mat2) (v : ℤ × ℤ) :
    mulVec (mul A B) v = mulVec A (mulVec B v) := by
  ext <;> dsimp [mul, mulVec] <;> ring

theorem pow_succ_comm (A : Mat2) (n : ℕ) :
    mul (pow A n) A = mul A (pow A n) := by
  induction n with
  | zero => simp only [pow, one_mul, mul_one]
  | succ n ih => rw [pow, ih, mul_assoc, ih]

theorem mulVec_pow_succ (A : Mat2) (n : ℕ) (v : ℤ × ℤ) :
    mulVec (pow A (n + 1)) v = mulVec A (mulVec (pow A n) v) := by
  rw [pow, pow_succ_comm, mulVec_mul]

theorem pow_add (A : Mat2) (m n : ℕ) :
    pow A (m + n) = mul (pow A m) (pow A n) := by
  induction n with
  | zero => simp only [Nat.add_zero, pow, mul_one]
  | succ n ih => rw [← Nat.add_assoc, pow, pow, ih, mul_assoc]

theorem pow_mul (A : Mat2) (m n : ℕ) :
    pow A (m * n) = pow (pow A m) n := by
  induction n with
  | zero => simp only [Nat.mul_zero, pow]
  | succ n ih => rw [Nat.mul_succ, pow_add, pow, ih]

theorem pow_three (A : Mat2) : pow A 3 = mul (mul A A) A := by
  change mul (mul (mul one A) A) A = mul (mul A A) A
  rw [one_mul]

theorem pow_four (A : Mat2) : pow A 4 = mul (mul (mul A A) A) A := by
  change mul (mul (mul (mul one A) A) A) A = mul (mul (mul A A) A) A
  rw [one_mul]

/-- Exact second-order expansion `(I + q * A)^m = I + m*q*A + q^2 * B`. -/
theorem pow_one_add_smul (q : ℤ) (A : Mat2) (m : ℕ) :
    ∃ B : Mat2,
      pow (add one (smul q A)) m
        = add (add one (smul ((m : ℤ) * q) A)) (smul (q ^ 2) B) := by
  induction m with
  | zero =>
    refine ⟨zero, ?_⟩
    apply Mat2.ext <;> dsimp [pow, one, zero, add, smul] <;> ring
  | succ m ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨add (add (smul (m : ℤ) (mul A A)) B) (smul q (mul B A)), ?_⟩
    rw [pow, hB]
    apply Mat2.ext <;> dsimp [one, add, mul, smul] <;> ring

/-- Universal p-adic matrix lifting kill (no binomials or padicValNat needed):
    if `M = I + p^e * A` with `p` prime, `e >= 2`, and `p ∤ (A * v).1`,
    then `(M^n * v).1 ≠ v.1` for every `n >= 1`. -/
theorem mulVec_fst_ne_of_one_add_prime_pow {p : ℕ} (hp : Nat.Prime p)
    (v : ℤ × ℤ) :
    ∀ n : ℕ, 1 ≤ n → ∀ e : ℕ, 2 ≤ e → ∀ A : Mat2,
      ¬ ((p : ℤ) ∣ (mulVec A v).1) →
      (mulVec (pow (add one (smul ((p : ℤ) ^ e) A)) n) v).1 ≠ v.1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn e he A hndvd
    by_cases hdiv : p ∣ n
    · obtain ⟨n', rfl⟩ := hdiv
      have hn'1 : 1 ≤ n' := by
        rcases Nat.eq_zero_or_pos n' with rfl | hpos
        · omega
        · exact hpos
      have hn'lt : n' < p * n' := by
        calc n' = 1 * n' := (Nat.one_mul n').symm
          _ < p * n' := Nat.mul_lt_mul_of_pos_right hp.one_lt (by omega)
      obtain ⟨B, hB⟩ := pow_one_add_smul ((p : ℤ) ^ e) A p
      have h1 : (p : ℤ) * (p : ℤ) ^ e = (p : ℤ) ^ (e + 1) := by
        rw [pow_succ, mul_comm]
      have h2 : ((p : ℤ) ^ e) ^ 2 = (p : ℤ) ^ (e + 1) * (p : ℤ) ^ (e - 1) := by
        rw [← _root_.pow_mul, mul_comm e 2]
        have hexp : 2 * e = (e + 1) + (e - 1) := by omega
        rw [hexp, _root_.pow_add]
      set A' : Mat2 := add A (smul ((p : ℤ) ^ (e - 1)) B)
      have hMp : pow (add one (smul ((p : ℤ) ^ e) A)) p
          = add one (smul ((p : ℤ) ^ (e + 1)) A') := by
        rw [hB, h1, h2]
        apply Mat2.ext <;> dsimp [A', one, add, smul] <;> ring
      have hndvd' : ¬ ((p : ℤ) ∣ (mulVec A' v).1) := by
        intro hdvd
        apply hndvd
        have heq : (mulVec A' v).1
            = (mulVec A v).1 + (p : ℤ) ^ (e - 1) * (mulVec B v).1 := by
          dsimp [A', add, smul, mulVec]; ring
        rw [heq] at hdvd
        obtain ⟨k, hk⟩ := hdvd
        have hp_pow : (p : ℤ) ∣ (p : ℤ) ^ (e - 1) :=
          dvd_pow_self (p : ℤ) (by omega)
        obtain ⟨r, hr⟩ := hp_pow
        exact ⟨k - r * (mulVec B v).1, by linear_combination hk - hr * (mulVec B v).1⟩
      rw [pow_mul, hMp]
      exact ih n' hn'lt hn'1 (e + 1) (by omega) A' hndvd'
    · obtain ⟨B, hB⟩ := pow_one_add_smul ((p : ℤ) ^ e) A n
      intro heq
      rw [hB] at heq
      have hzero : (p : ℤ) ^ e *
          ((n : ℤ) * (mulVec A v).1 + (p : ℤ) ^ e * (mulVec B v).1) = 0 := by
        have hsimp : (mulVec (add (add one (smul ((n : ℤ) * (p : ℤ) ^ e) A))
            (smul (((p : ℤ) ^ e) ^ 2) B)) v).1
            = v.1 + (p : ℤ) ^ e *
              ((n : ℤ) * (mulVec A v).1 + (p : ℤ) ^ e * (mulVec B v).1) := by
          dsimp [one, add, smul, mulVec]; ring
        linarith [hsimp, heq]
      have hpe_ne : (p : ℤ) ^ e ≠ 0 :=
        pow_ne_zero e (by exact_mod_cast hp.ne_zero)
      have hsum0 : (n : ℤ) * (mulVec A v).1 + (p : ℤ) ^ e * (mulVec B v).1 = 0 :=
        (mul_eq_zero.mp hzero).resolve_left hpe_ne
      have hp_pow : (p : ℤ) ∣ (p : ℤ) ^ e := dvd_pow_self (p : ℤ) (by omega)
      obtain ⟨r, hr⟩ := hp_pow
      have hp_prod : (p : ℤ) ∣ (n : ℤ) * (mulVec A v).1 :=
        ⟨-(r * (mulVec B v).1), by linear_combination hsum0 - hr * (mulVec B v).1⟩
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hp_int.dvd_or_dvd hp_prod with hpn | hpA
      · exact hdiv (Int.ofNat_dvd.mp hpn)
      · exact hndvd hpA

end Mat2

/-- Recurrence `c_0 = 1, c_1 = 1, c_{k+2} = (a + 1) c_{k+1} - a^2 c_k`
    giving the `θ`-coefficient of `γ_1 * ᾱ_a^k`. -/
def seqC (a : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | k + 2 => (a + 1) * seqC a (k + 1) - a ^ 2 * seqC a k

@[simp] theorem seqC_zero (a : ℤ) : seqC a 0 = 1 := rfl
@[simp] theorem seqC_one (a : ℤ) : seqC a 1 = 1 := rfl
theorem seqC_succ_succ (a : ℤ) (k : ℕ) :
    seqC a (k + 2) = (a + 1) * seqC a (k + 1) - a ^ 2 * seqC a k := rfl

theorem seqC_two (a : ℤ) : seqC a 2 = a + 1 - a ^ 2 := by
  change (a + 1) * seqC a 1 - a ^ 2 * seqC a 0 = a + 1 - a ^ 2
  simp only [seqC_zero, seqC_one]; ring

theorem seqC_three (a : ℤ) : seqC a 3 = (a + 1) * (a + 1 - a ^ 2) - a ^ 2 := by
  change (a + 1) * seqC a 2 - a ^ 2 * seqC a 1 = _
  rw [seqC_two, seqC_one]; ring

/-- Bridge helper: any sequence satisfying the H1 recurrence equals `seqC a`. -/
theorem eq_seqC {a : ℤ} {f : ℕ → ℤ} (h0 : f 0 = 1) (h1 : f 1 = 1)
    (hrec : ∀ k, f (k + 2) = (a + 1) * f (k + 1) - a ^ 2 * f k) (k : ℕ) :
    f k = seqC a k := by
  have hpair : ∀ n, f n = seqC a n ∧ f (n + 1) = seqC a (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec n, seqC_succ_succ, ih.1, ih.2]
  exact (hpair k).1

def companion (a : ℤ) : Mat2 := ⟨0, 1, -(a ^ 2), a + 1⟩

theorem mulVec_companion_pair (a : ℤ) (k : ℕ) :
    Mat2.mulVec (companion a) (seqC a k, seqC a (k + 1))
      = (seqC a (k + 1), seqC a (k + 2)) := by
  ext <;> dsimp [companion, Mat2.mulVec]
  · ring
  · rw [seqC_succ_succ]; ring

theorem mulVec_companion_pow (a : ℤ) (k s : ℕ) :
    Mat2.mulVec (Mat2.pow (companion a) k) (seqC a s, seqC a (s + 1))
      = (seqC a (s + k), seqC a (s + k + 1)) := by
  induction k with
  | zero =>
    simp only [Mat2.pow, Mat2.mulVec_one, Nat.add_zero]
  | succ k ih =>
    rw [Mat2.mulVec_pow_succ, ih, mulVec_companion_pair]
    rfl

theorem seqC_stride (a : ℤ) (r n s : ℕ) :
    seqC a (r * n + s)
      = (Mat2.mulVec (Mat2.pow (Mat2.pow (companion a) r) n)
          (seqC a s, seqC a (s + 1))).1 := by
  rw [← Mat2.pow_mul, mulVec_companion_pow, Nat.add_comm s (r * n)]

theorem seqC_stride_mod {a q : ℤ} {r : ℕ} {A : Mat2}
    (hM : Mat2.pow (companion a) r = Mat2.add Mat2.one (Mat2.smul q A))
    (n s : ℕ) : q ∣ seqC a (r * n + s) - seqC a s := by
  rw [seqC_stride, hM]
  obtain ⟨B, hB⟩ := Mat2.pow_one_add_smul q A n
  rw [hB]
  refine ⟨(n : ℤ) * (Mat2.mulVec A (seqC a s, seqC a (s + 1))).1
      + q * (Mat2.mulVec B (seqC a s, seqC a (s + 1))).1, ?_⟩
  dsimp [Mat2.one, Mat2.add, Mat2.smul, Mat2.mulVec]
  ring

/-- Master stride theorem: kills `seqC a k = ±1` for all `k >= 2`
    given `T_a^r = I + p^e * A` and local mod-`p^e` exclusions. -/
theorem seqC_ne_pm_one_of_stride {a : ℤ} {p e r : ℕ} (hp : Nat.Prime p)
    (he : 2 ≤ e) (hr : 2 ≤ r) (A : Mat2)
    (hM : Mat2.pow (companion a) r = Mat2.add Mat2.one (Mat2.smul ((p : ℤ) ^ e) A))
    (hA0 : ¬ ((p : ℤ) ∣ (Mat2.mulVec A (seqC a 0, seqC a 1)).1))
    (hA1 : ¬ ((p : ℤ) ∣ (Mat2.mulVec A (seqC a 1, seqC a 2)).1))
    (hmod_neg : ∀ s < r, ¬ ((p : ℤ) ^ e ∣ -1 - seqC a s))
    (hmod_pos : ∀ s < r, 2 ≤ s → ¬ ((p : ℤ) ^ e ∣ 1 - seqC a s))
    {k : ℕ} (hk : 2 ≤ k) :
    seqC a k ≠ 1 ∧ seqC a k ≠ -1 := by
  set n := k / r
  set s := k % r
  have hk_eq : r * n + s = k := Nat.div_add_mod k r
  have hs : s < r := Nat.mod_lt k (by omega)
  have hdvd : (p : ℤ) ^ e ∣ seqC a k - seqC a s := by
    rw [← hk_eq]
    exact seqC_stride_mod hM n s
  constructor
  · intro hk1
    by_cases hs2 : 2 ≤ s
    · rw [hk1] at hdvd
      exact hmod_pos s hs hs2 hdvd
    · have hn1 : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with hn0 | hpos
        · rw [hn0, Nat.mul_zero, Nat.zero_add] at hk_eq; omega
        · exact hpos
      have hs01 : s = 0 ∨ s = 1 := by omega
      rcases hs01 with hs0 | hs1
      · have hne := Mat2.mulVec_fst_ne_of_one_add_prime_pow hp
          (seqC a 0, seqC a 1) n hn1 e he A hA0
        rw [← hM, ← seqC_stride a r n 0] at hne
        dsimp only at hne
        rw [seqC_zero, ← hs0, hk_eq] at hne
        exact hne hk1
      · have hne := Mat2.mulVec_fst_ne_of_one_add_prime_pow hp
          (seqC a 1, seqC a 2) n hn1 e he A hA1
        rw [← hM, ← seqC_stride a r n 1] at hne
        dsimp only at hne
        rw [seqC_one, ← hs1, hk_eq] at hne
        exact hne hk1
  · intro hkm1
    rw [hkm1] at hdvd
    exact hmod_neg s hs hdvd

/-- Base a = 3: `c_k ≠ ±1` for all `k >= 2` (stride 4, 2-adic `e = 3`). -/
theorem seqC_three_ne_pm_one {k : ℕ} (hk : 2 ≤ k) :
    seqC 3 k ≠ 1 ∧ seqC 3 k ≠ -1 := by
  refine seqC_ne_pm_one_of_stride Nat.prime_two (e := 3) (r := 4)
    (by omega) (by omega) ⟨-8, -1, 9, -12⟩ ?_ ?_ ?_ ?_ ?_ hk
  · rw [Mat2.pow_four]
    apply Mat2.ext <;> dsimp [Mat2.mul, Mat2.one, Mat2.add, Mat2.smul, companion] <;> norm_num
  · intro ⟨q, hq⟩
    dsimp only [Mat2.mulVec] at hq
    simp only [seqC_zero, seqC_one] at hq
    norm_num at hq; omega
  · intro ⟨q, hq⟩
    dsimp only [Mat2.mulVec] at hq
    simp only [seqC_one, seqC_two] at hq
    norm_num at hq; omega
  · intro s hs ⟨q, hq⟩
    have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;>
      (simp only [seqC_zero, seqC_one, seqC_two, seqC_three] at hq;
       norm_num at hq; omega)
  · intro s hs hs2 ⟨q, hq⟩
    have hcases : s = 2 ∨ s = 3 := by omega
    rcases hcases with rfl | rfl <;>
      (simp only [seqC_two, seqC_three] at hq; norm_num at hq; omega)

/-- Base a = 4: `c_k ≠ ±1` for all `k >= 2` (stride 3, 3-adic `e = 2`). -/
theorem seqC_four_ne_pm_one {k : ℕ} (hk : 2 ≤ k) :
    seqC 4 k ≠ 1 ∧ seqC 4 k ≠ -1 := by
  refine seqC_ne_pm_one_of_stride Nat.prime_three (e := 2) (r := 3)
    (by omega) (by omega) ⟨-9, 1, -16, -4⟩ ?_ ?_ ?_ ?_ ?_ hk
  · rw [Mat2.pow_three]
    apply Mat2.ext <;> dsimp [Mat2.mul, Mat2.one, Mat2.add, Mat2.smul, companion] <;> norm_num
  · intro ⟨q, hq⟩
    dsimp only [Mat2.mulVec] at hq
    simp only [seqC_zero, seqC_one] at hq
    norm_num at hq; omega
  · intro ⟨q, hq⟩
    dsimp only [Mat2.mulVec] at hq
    simp only [seqC_one, seqC_two] at hq
    norm_num at hq; omega
  · intro s hs ⟨q, hq⟩
    have hcases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;>
      (simp only [seqC_zero, seqC_one, seqC_two] at hq; norm_num at hq; omega)
  · intro s hs hs2 ⟨q, hq⟩
    have hcases : s = 2 := by omega
    subst hcases
    simp only [seqC_two] at hq; norm_num at hq; omega

/-- Base a = 7: `c_k ≠ ±1` for all `k >= 2` (stride 4, 2-adic `e = 4`, mod 16). -/
theorem seqC_seven_ne_pm_one {k : ℕ} (hk : 2 ≤ k) :
    seqC 7 k ≠ 1 ∧ seqC 7 k ≠ -1 := by
  refine seqC_ne_pm_one_of_stride Nat.prime_two (e := 4) (r := 4)
    (by omega) (by omega) ⟨-46, -17, 833, -182⟩ ?_ ?_ ?_ ?_ ?_ hk
  · rw [Mat2.pow_four]
    apply Mat2.ext <;> dsimp [Mat2.mul, Mat2.one, Mat2.add, Mat2.smul, companion] <;> norm_num
  · intro ⟨q, hq⟩
    dsimp only [Mat2.mulVec] at hq
    simp only [seqC_zero, seqC_one] at hq
    norm_num at hq; omega
  · intro ⟨q, hq⟩
    dsimp only [Mat2.mulVec] at hq
    simp only [seqC_one, seqC_two] at hq
    norm_num at hq; omega
  · intro s hs ⟨q, hq⟩
    have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;>
      (simp only [seqC_zero, seqC_one, seqC_two, seqC_three] at hq;
       norm_num at hq; omega)
  · intro s hs hs2 ⟨q, hq⟩
    have hcases : s = 2 ∨ s = 3 := by omega
    rcases hcases with rfl | rfl <;>
      (simp only [seqC_two, seqC_three] at hq; norm_num at hq; omega)


end GoormaghtighSmallBases

/- ===== assembly section: hensel (hensel_split_full.lean) ===== -/
-- import quad_ideal_bridge (concatenated in check assemblies)

/-!
# Hensel prime-splitting layer for H1 finite bases — Part 1 of 2

Built directly on `QuadElt` and `IdealCert` from `quad_ideal_bridge.lean` (zero `Ideal`, `IsDedekindDomain`, or `ClassGroup` imports; zero `nlinarith`).

Part 1 proves:
  1. Elementary `QuadElt` & `powElt` ring laws + domain cancellation
  2. Minimal polynomial `polyA`, canonical root `root0 a = (alphaBar a).x`
     with `polyA a (root0 a) = a^2` and `polyDerivA a (root0 a) = a + 1`
  3. Evaluation map `phi c α = α.x + c * α.y`, its four exact `ℤ`-identities,
     multiplicativity (`dvd_phi_mul_of_dvd`, `dvd_phi_pow_of_dvd`), and
     exact divisibility (`dvd_of_phi_both`)
  4. Hensel lift & uniqueness for any divisor `d ∣ a` (`hensel_lift`, `hensel_unique`)
  5. Primitive-element prime dichotomy (`gamma_split_at_prime`, `gamma_split_exclusive`)
  6. `modIdeal` (`IdealCert`), `isPrincipal_of_mem_and_norm`, congruence transfer,
     and `crt_lift`.

Part 2 appends right before `end GoormaghtighHensel`:
  `betaSame`, Master Theorems 1–3 (Aligned Collapse, Order-Divisibility / Rule A,
  Rule B Collapse & Valuation Kill), and the end-to-end `a = 6` smoke test. -/

namespace GoormaghtighHensel

open GoormaghtighQuadBridge

/-! ## 1. Elementary `QuadElt` & `powElt` algebra -/

theorem mul_comm_qe (r s : ℤ) (α β : QuadElt) :
    QuadElt.mul r s α β = QuadElt.mul r s β α := by
  apply QuadElt.ext <;> dsimp [QuadElt.mul] <;> ring

theorem conj_mul_qe (r s : ℤ) (α β : QuadElt) :
    QuadElt.conj r (QuadElt.mul r s α β)
      = QuadElt.mul r s (QuadElt.conj r α) (QuadElt.conj r β) := by
  apply QuadElt.ext <;> dsimp [QuadElt.conj, QuadElt.mul] <;> ring

theorem mul_smul_left (r s c : ℤ) (α β : QuadElt) :
    QuadElt.mul r s (QuadElt.smul c α) β = QuadElt.smul c (QuadElt.mul r s α β) := by
  apply QuadElt.ext <;> dsimp [QuadElt.mul, QuadElt.smul] <;> ring

theorem mul_smul_right (r s c : ℤ) (α β : QuadElt) :
    QuadElt.mul r s α (QuadElt.smul c β) = QuadElt.smul c (QuadElt.mul r s α β) := by
  apply QuadElt.ext <;> dsimp [QuadElt.mul, QuadElt.smul] <;> ring

theorem smul_mul_smul (c1 c2 : ℤ) (α : QuadElt) :
    QuadElt.smul c1 (QuadElt.smul c2 α) = QuadElt.smul (c1 * c2) α := by
  apply QuadElt.ext <;> dsimp [QuadElt.smul] <;> ring

theorem smul_one_eq (α : QuadElt) : QuadElt.smul 1 α = α := by
  apply QuadElt.ext <;> dsimp [QuadElt.smul] <;> ring

theorem smul_eq_mul (r s c : ℤ) (α : QuadElt) :
    QuadElt.smul c α = QuadElt.mul r s ⟨c, 0⟩ α := by
  apply QuadElt.ext <;> dsimp [QuadElt.smul, QuadElt.mul] <;> ring

theorem conj_smul (r c : ℤ) (α : QuadElt) :
    QuadElt.conj r (QuadElt.smul c α) = QuadElt.smul c (QuadElt.conj r α) := by
  apply QuadElt.ext <;> dsimp [QuadElt.conj, QuadElt.smul] <;> ring

theorem smul_cancel {c : ℤ} (hc : c ≠ 0) {α β : QuadElt}
    (h : QuadElt.smul c α = QuadElt.smul c β) : α = β := by
  have hx : c * α.x = c * β.x := congrArg QuadElt.x h
  have hy : c * α.y = c * β.y := congrArg QuadElt.y h
  exact QuadElt.ext (mul_left_cancel₀ hc hx) (mul_left_cancel₀ hc hy)

theorem mul_left_cancel_qe {r s : ℤ} (hD : disc r s < 0)
    {γ α β : QuadElt} (hγ : γ ≠ ⟨0, 0⟩)
    (h : QuadElt.mul r s γ α = QuadElt.mul r s γ β) : α = β := by
  have hNpos : 0 < QuadElt.norm r s γ := norm_pos_of_ne_zero hD hγ
  have h1 := congrArg (QuadElt.mul r s (QuadElt.conj r γ)) h
  rw [← QuadElt.mul_assoc, ← QuadElt.mul_assoc,
      mul_comm_qe r s (QuadElt.conj r γ) γ, QuadElt.mul_conj,
      ← smul_eq_mul, ← smul_eq_mul] at h1
  exact smul_cancel (by omega) h1

theorem powElt_zero (r s : ℤ) (α : QuadElt) : powElt r s α 0 = ⟨1, 0⟩ := rfl

theorem powElt_one (r s : ℤ) (α : QuadElt) : powElt r s α 1 = α :=
  QuadElt.mul_one_left r s α

theorem powElt_add (r s : ℤ) (α : QuadElt) (m n : ℕ) :
    powElt r s α (m + n)
      = QuadElt.mul r s (powElt r s α m) (powElt r s α n) := by
  induction n with
  | zero => simp only [Nat.add_zero, powElt, QuadElt.mul_one_right]
  | succ n ih => rw [← Nat.add_assoc, powElt, powElt, ih, QuadElt.mul_assoc]

theorem powElt_mul (r s : ℤ) (α : QuadElt) (m n : ℕ) :
    powElt r s α (m * n) = powElt r s (powElt r s α m) n := by
  induction n with
  | zero => simp only [Nat.mul_zero, powElt]
  | succ n ih => rw [Nat.mul_succ, powElt_add, powElt, ih]

theorem norm_powElt (r s : ℤ) (α : QuadElt) (n : ℕ) :
    QuadElt.norm r s (powElt r s α n) = (QuadElt.norm r s α) ^ n := by
  induction n with
  | zero => dsimp [powElt, QuadElt.norm]; ring
  | succ n ih => rw [powElt, QuadElt.norm_mul, ih, pow_succ]

theorem conj_powElt (r s : ℤ) (α : QuadElt) (n : ℕ) :
    QuadElt.conj r (powElt r s α n) = powElt r s (QuadElt.conj r α) n := by
  induction n with
  | zero => apply QuadElt.ext <;> dsimp [powElt, QuadElt.conj] <;> ring
  | succ n ih => rw [powElt, powElt, conj_mul_qe, ih]

theorem powElt_mul_distr (r s : ℤ) (α β : QuadElt) (n : ℕ) :
    powElt r s (QuadElt.mul r s α β) n
      = QuadElt.mul r s (powElt r s α n) (powElt r s β n) := by
  induction n with
  | zero => dsimp [powElt]; rw [QuadElt.mul_one_left]
  | succ n ih =>
    rw [powElt, powElt, powElt, ih, QuadElt.mul_assoc, QuadElt.mul_assoc]
    congr 1
    rw [← QuadElt.mul_assoc, mul_comm_qe r s (powElt r s β n) α, QuadElt.mul_assoc]

theorem powElt_smul (r s c : ℤ) (α : QuadElt) (n : ℕ) :
    powElt r s (QuadElt.smul c α) n = QuadElt.smul (c ^ n) (powElt r s α n) := by
  induction n with
  | zero => dsimp [powElt]; rw [pow_zero, smul_one_eq]
  | succ n ih =>
    rw [powElt, powElt, ih, mul_smul_left, mul_smul_right, smul_mul_smul, pow_succ]

/-! ## 2. Minimal polynomial, canonical root `root0`, and evaluation
`phi` -/

/-- Minimal polynomial `f_a(c) = c² - r_a·c + s_a` of `ω_a`. -/
def polyA (a : ℕ) (c : ℤ) : ℤ := c ^ 2 - rOf a * c + sOf a

/-- Derivative `f_a'(c) = 2c - r_a`. -/
def polyDerivA (a : ℕ) (c : ℤ) : ℤ := 2 * c - rOf a

/-- Canonical starting root `c₀ = (ᾱ_a).x = ⌊a/2⌋ + 1`. -/
def root0 (a : ℕ) : ℤ := (alphaBar a).x

/-- Conjugate root `c̄ = r_a - c`. -/
def conjRoot (a : ℕ) (c : ℤ) : ℤ := rOf a - c

/-- Evaluation homomorphism modulo `f_a(c)`: `φ_c(x + y·ω_a) = x +
c·y`. -/
def phi (c : ℤ) (α : QuadElt) : ℤ := α.x + c * α.y

theorem alphaBar_y (a : ℕ) : (alphaBar a).y = -1 := by
  by_cases he : Even a
  · simp only [alphaBar, if_pos he]
  · simp only [alphaBar, if_neg he]

/-- `f_a(c₀) = N(ᾱ_a) = a²`, directly from `gamma_identities`. -/
theorem polyA_root0 (a : ℕ) : polyA a (root0 a) = (a : ℤ) ^ 2 := by
  have hN := (gamma_identities a 0).2.1
  have hy := alphaBar_y a
  dsimp [QuadElt.norm] at hN
  rw [hy] at hN
  dsimp [polyA, root0]
  linear_combination hN

/-- `f_a'(c₀) = Tr(ᾱ_a) = a + 1`, directly from `gamma_identities`. -/
theorem polyDerivA_root0 (a : ℕ) : polyDerivA a (root0 a) = (a : ℤ) + 1 := by
  have htr := (gamma_identities a 0).2.2.2.1
  have hy := alphaBar_y a
  dsimp [QuadElt.trace] at htr
  rw [hy] at htr
  dsimp [polyDerivA, root0]
  linear_combination htr

theorem polyA_conjRoot (a : ℕ) (c : ℤ) : polyA a (conjRoot a c) = polyA a c := by
  dsimp [polyA, conjRoot]; ring

theorem polyDerivA_conjRoot (a : ℕ) (c : ℤ) :
    polyDerivA a (conjRoot a c) = -polyDerivA a c := by
  dsimp [polyDerivA, conjRoot]; ring

theorem conjRoot_conjRoot (a : ℕ) (c : ℤ) : conjRoot a (conjRoot a c) = c := by
  dsimp [conjRoot]; ring

theorem polyA_sub_dvd (a : ℕ) {N c1 c2 : ℤ} (h : N ∣ c1 - c2) :
    N ∣ polyA a c1 - polyA a c2 := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k * (c1 + c2 - rOf a), ?_⟩
  dsimp [polyA]
  linear_combination (c1 + c2 - rOf a) * hk

theorem polyDerivA_sub_dvd (a : ℕ) {N c1 c2 : ℤ} (h : N ∣ c1 - c2) :
    N ∣ polyDerivA a c1 - polyDerivA a c2 := by
  obtain ⟨k, hk⟩ := h
  refine ⟨2 * k, ?_⟩
  dsimp [polyDerivA]
  linear_combination 2 * hk

/-- Identity (1): `φ_c(αβ) = φ_c(α)φ_c(β) - (c² - r·c + s)·α.y·β.y`.
-/
theorem phi_mul (r s c : ℤ) (α β : QuadElt) :
    phi c (QuadElt.mul r s α β)
      = phi c α * phi c β - (c ^ 2 - r * c + s) * α.y * β.y := by
  dsimp [phi, QuadElt.mul]; ring

/-- Identity (2): `N(α) = φ_c(α)·φ_{r-c}(α) + (c² - r·c + s)·α.y²`. -/
theorem norm_eq_phi_mul (r s c : ℤ) (α : QuadElt) :
    QuadElt.norm r s α
      = phi c α * phi (r - c) α + (c ^ 2 - r * c + s) * α.y ^ 2 := by
  dsimp [phi, QuadElt.norm]; ring

/-- Identity (3): `φ_c(ᾱ) = φ_{r-c}(α)`. -/
theorem phi_conj (r c : ℤ) (α : QuadElt) :
    phi c (QuadElt.conj r α) = phi (r - c) α := by
  dsimp [phi, QuadElt.conj]; ring

/-- Identity (4): `φ_c(α) - φ_{r-c}(α) = (2c - r)·α.y`. -/
theorem phi_sub_conj (r c : ℤ) (α : QuadElt) :
    phi c α - phi (r - c) α = (2 * c - r) * α.y := by
  dsimp [phi]; ring

theorem phi_smul (c k : ℤ) (α : QuadElt) :
    phi c (QuadElt.smul k α) = k * phi c α := by
  dsimp [phi, QuadElt.smul]; ring

theorem phi_one (c : ℤ) : phi c ⟨1, 0⟩ = 1 := by
  dsimp [phi]; ring

theorem phi_congr {N c1 c2 : ℤ} (h : N ∣ c1 - c2) (α : QuadElt) :
    N ∣ phi c1 α - phi c2 α := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k * α.y, by dsimp [phi]; linear_combination α.y * hk⟩

theorem dvd_phi_iff_of_congr {N c1 c2 : ℤ} (h : N ∣ c1 - c2) (α : QuadElt) :
    N ∣ phi c1 α ↔ N ∣ phi c2 α := by
  obtain ⟨k, hk⟩ := phi_congr h α
  constructor
  · intro ⟨m, hm⟩
    exact ⟨m - k, by linear_combination -hk + hm⟩
  · intro ⟨m, hm⟩
    exact ⟨m + k, by linear_combination hk + hm⟩

theorem phi_root0_alphaBar (a : ℕ) : phi (root0 a) (alphaBar a) = 0 := by
  dsimp [phi, root0]; rw [alphaBar_y]; ring

theorem phi_root0_gamma1 (a : ℕ) : phi (root0 a) (gamma1 a) = (a : ℤ) := by
  by_cases he : Even a
  · obtain ⟨m, hm⟩ := he
    have he' : Even a := ⟨m, hm⟩
    simp only [phi, root0, gamma1, gammaElt, alphaBar, if_pos he',
      Nat.cast_zero, mul_zero, zero_add, mul_one]
    subst hm; push_cast; omega
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp he
    simp only [phi, root0, gamma1, gammaElt, alphaBar, if_neg he,
      Nat.cast_zero, mul_zero, zero_add, mul_one]
    subst hm; push_cast; omega

/-! ## 3. Multiplicativity of `N ∣ phi c _` and exact divisibility in
`O_a` -/

theorem dvd_of_isCoprime_mul_left {N x y : ℤ} (hcop : IsCoprime N x)
    (h : N ∣ x * y) : N ∣ y := by
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨k, hk⟩ := h
  exact ⟨u * y + v * k, by linear_combination -y * huv + v * hk⟩

theorem dvd_of_isCoprime_mul_right {N x y : ℤ} (hcop : IsCoprime N y)
    (h : N ∣ x * y) : N ∣ x :=
  dvd_of_isCoprime_mul_left hcop (by rw [mul_comm]; exact h)

theorem mul_dvd_of_isCoprime {N1 N2 z : ℤ} (hcop : IsCoprime N1 N2)
    (h1 : N1 ∣ z) (h2 : N2 ∣ z) : N1 * N2 ∣ z := by
  obtain ⟨k1, hk1⟩ := h1
  have h2' : N2 ∣ N1 * k1 := by rw [← hk1]; exact h2
  obtain ⟨k2, hk2⟩ := dvd_of_isCoprime_mul_left hcop.symm h2'
  exact ⟨k2, by rw [hk1, hk2]; ring⟩

theorem isCoprime_of_dvd_sub {N x y : ℤ} (hcop : IsCoprime N x)
    (hsub : N ∣ y - x) : IsCoprime N y := by
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨k, hk⟩ := hsub
  exact ⟨u - v * k, v, by linear_combination huv + v * hk⟩

theorem isCoprime_of_prime_not_dvd {p : ℕ} (hp : Nat.Prime p) {x : ℤ}
    (hndvd : ¬ ((p : ℤ) ∣ x)) : IsCoprime (p : ℤ) x := by
  have hnat : Nat.Coprime p x.natAbs := by
    rw [hp.coprime_iff_not_dvd]
    intro ⟨q, hq⟩
    apply hndvd
    rcases Int.natAbs_eq x with hpos | hneg
    · exact ⟨(q : ℤ), by rw [hpos, hq]; push_cast; ring⟩
    · have hqZ : (x.natAbs : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hq
      exact ⟨-(q : ℤ), by linear_combination hneg - hqZ⟩
  have hcop : IsCoprime (p : ℤ) (x.natAbs : ℤ) := hnat.isCoprime
  obtain ⟨u, v, huv⟩ := hcop
  rcases Int.natAbs_eq x with hpos | hneg
  · exact ⟨u, v, by rw [hpos]; exact huv⟩
  · exact ⟨u, -v, by linear_combination huv - v * hneg⟩

theorem not_dvd_of_isCoprime_prime {p : ℕ} (hp : Nat.Prime p) {x : ℤ}
    (hcop : IsCoprime (p : ℤ) x) : ¬ ((p : ℤ) ∣ x) := by
  intro ⟨k, hk⟩
  obtain ⟨u, v, huv⟩ := hcop
  have h1 : (p : ℤ) ∣ 1 := ⟨u + v * k, by linear_combination -huv + v * hk⟩
  have hle := Int.le_of_dvd (by omega : (0 : ℤ) < 1) h1
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  omega

theorem dvd_phi_mul_of_dvd {a : ℕ} {N1 N2 c : ℤ}
    (hpoly : N1 * N2 ∣ polyA a c) {α β : QuadElt}
    (hα : N1 ∣ phi c α) (hβ : N2 ∣ phi c β) :
    N1 * N2 ∣ phi c (QuadElt.mul (rOf a) (sOf a) α β) := by
  have hEq := phi_mul (rOf a) (sOf a) c α β
  obtain ⟨k1, hk1⟩ := hα
  obtain ⟨k2, hk2⟩ := hβ
  obtain ⟨kp, hkp⟩ := hpoly
  refine ⟨k1 * k2 - kp * α.y * β.y, ?_⟩
  dsimp [polyA] at hkp
  linear_combination hEq + phi c β * hk1 + (N1 * k1) * hk2 - α.y * β.y * hkp

theorem dvd_phi_mul_left {a : ℕ} {N c : ℤ} (hpoly : N ∣ polyA a c)
    {α : QuadElt} (hα : N ∣ phi c α) (β : QuadElt) :
    N ∣ phi c (QuadElt.mul (rOf a) (sOf a) α β) := by
  have h := dvd_phi_mul_of_dvd (a := a) (N1 := N) (N2 := 1) (β := β)
    (by simpa only [mul_one] using hpoly) hα (one_dvd (phi c β))
  simpa only [mul_one] using h

theorem dvd_phi_mul_right {a : ℕ} {N c : ℤ} (hpoly : N ∣ polyA a c)
    (α : QuadElt) {β : QuadElt} (hβ : N ∣ phi c β) :
    N ∣ phi c (QuadElt.mul (rOf a) (sOf a) α β) := by
  rw [mul_comm_qe]
  exact dvd_phi_mul_left hpoly hβ α

theorem dvd_phi_pow_of_dvd {a : ℕ} {N c : ℤ} {α : QuadElt} :
    ∀ n : ℕ, N ^ n ∣ polyA a c → N ∣ phi c α →
      N ^ n ∣ phi c (powElt (rOf a) (sOf a) α n)
  | 0, _, _ => by rw [pow_zero]; exact one_dvd _
  | n + 1, hpoly, hα => by
    rw [pow_succ] at hpoly ⊢
    have hpoly_n : N ^ n ∣ polyA a c := dvd_trans (dvd_mul_right (N ^ n) N) hpoly
    exact dvd_phi_mul_of_dvd hpoly (dvd_phi_pow_of_dvd n hpoly_n hα) hα

/-- Exact divisibility in `O_a`: vanishing under both `φ_c` and
`φ_{c̄}`
    with `IsCoprime N f_a'(c)` forces `N ∣ α` coordinatewise. -/
theorem dvd_of_phi_both {a : ℕ} {N c : ℤ} {α : QuadElt}
    (h1 : N ∣ phi c α) (h2 : N ∣ phi (conjRoot a c) α)
    (hcop : IsCoprime N (polyDerivA a c)) :
    ∃ α' : QuadElt, α = QuadElt.smul N α' := by
  have hdiff : N ∣ polyDerivA a c * α.y := by
    have hsub : N ∣ phi c α - phi (conjRoot a c) α := dvd_sub h1 h2
    rw [conjRoot, phi_sub_conj] at hsub
    exact hsub
  obtain ⟨y', hy'⟩ := dvd_of_isCoprime_mul_left hcop hdiff
  obtain ⟨z, hz⟩ := h1
  refine ⟨⟨z - c * y', y'⟩, QuadElt.ext ?_ ?_⟩
  · dsimp [QuadElt.smul]
    dsimp [phi] at hz
    linear_combination hz - c * hy'
  · dsimp [QuadElt.smul]; exact hy'

/-! ## 4. Hensel lifting and uniqueness for any divisor `d ∣ a` -/

theorem isCoprime_dvd_polyDerivA_root0 {a d : ℕ} (hda : d ∣ a) :
    IsCoprime (d : ℤ) (polyDerivA a (root0 a)) := by
  obtain ⟨q, hq⟩ := hda
  refine ⟨-(q : ℤ), 1, ?_⟩
  rw [polyDerivA_root0, hq]; push_cast; ring

theorem isCoprime_pow_polyDerivA {a d : ℕ} (hda : d ∣ a) {c : ℤ}
    (hcongr : (d : ℤ) ∣ c - root0 a) (n : ℕ) :
    IsCoprime ((d : ℤ) ^ n) (polyDerivA a c) :=
  (isCoprime_of_dvd_sub (isCoprime_dvd_polyDerivA_root0 hda)
    (polyDerivA_sub_dvd a hcongr)).pow_left

private theorem hensel_lift_succ {a d : ℕ} (hda : d ∣ a) :
    ∀ m : ℕ, ∃ c : ℤ, (d : ℤ) ^ (m + 1) ∣ polyA a c ∧ (d : ℤ) ∣ c - root0 a
  | 0 => by
    refine ⟨root0 a, ?_, by rw [sub_self]; exact dvd_zero _⟩
    rw [pow_one, polyA_root0]
    obtain ⟨q, hq⟩ := hda
    exact ⟨(q : ℤ) * (a : ℤ), by rw [hq]; push_cast; ring⟩
  | m + 1 => by
    obtain ⟨c, hc_poly, hc_congr⟩ := hensel_lift_succ hda m
    obtain ⟨q, hq⟩ := hc_poly
    have hcop_d : IsCoprime (d : ℤ) (polyDerivA a c) :=
      isCoprime_of_dvd_sub (isCoprime_dvd_polyDerivA_root0 hda)
        (polyDerivA_sub_dvd a hc_congr)
    obtain ⟨v, u, huv⟩ := hcop_d
    set t : ℤ := (d : ℤ) ^ (m + 1) * (u * q)
    refine ⟨c - t, ?_, ?_⟩
    · refine ⟨q * v + (d : ℤ) ^ m * (u * q) ^ 2, ?_⟩
      have hexp : polyA a (c - t) = polyA a c - t * polyDerivA a c + t ^ 2 := by
        dsimp [polyA, polyDerivA]; ring
      have hpow1 : (d : ℤ) ^ (m + 2) = (d : ℤ) ^ (m + 1) * (d : ℤ) := by
        rw [pow_succ]
      have hpow2 : ((d : ℤ) ^ (m + 1)) ^ 2 = (d : ℤ) ^ (m + 2) * (d : ℤ) ^ m := by
        rw [← pow_mul, mul_comm (m + 1) 2,
            show 2 * (m + 1) = (m + 2) + m by omega, pow_add]
      dsimp only [t] at hexp ⊢
      linear_combination hexp + hq - (d : ℤ) ^ (m + 1) * q * huv
        + (u * q) ^ 2 * hpow2 - q * v * hpow1
    · obtain ⟨k, hk⟩ := hc_congr
      have hd_pow : (d : ℤ) ∣ (d : ℤ) ^ (m + 1) := dvd_pow_self (d : ℤ) (by omega)
      obtain ⟨w, hw⟩ := hd_pow
      refine ⟨k - w * (u * q), ?_⟩
      dsimp only [t]
      linear_combination hk - (u * q) * hw

/-- Hensel lift to arbitrary precision `d^n` for any `d ∣ a` (prime or
composite). -/
theorem hensel_lift {a d : ℕ} (hda : d ∣ a) :
    ∀ n : ℕ, ∃ c : ℤ, (d : ℤ) ^ n ∣ polyA a c ∧ (d : ℤ) ∣ c - root0 a
  | 0 => ⟨root0 a, by rw [pow_zero]; exact one_dvd _, by rw [sub_self]; exact dvd_zero _⟩
  | m + 1 => hensel_lift_succ hda m

/-- Uniqueness of Hensel lifts mod `d^n`: links any lift to concrete
certificate roots. -/
theorem hensel_unique {a d n : ℕ} (hda : d ∣ a) {c1 c2 : ℤ}
    (h1 : (d : ℤ) ^ n ∣ polyA a c1) (h2 : (d : ℤ) ^ n ∣ polyA a c2)
    (hc1 : (d : ℤ) ∣ c1 - root0 a) (hc2 : (d : ℤ) ∣ c2 - root0 a) :
    (d : ℤ) ^ n ∣ c1 - c2 := by
  have hprod : (d : ℤ) ^ n ∣ (c1 - c2) * (c1 + c2 - rOf a) := by
    have hsub : (d : ℤ) ^ n ∣ polyA a c1 - polyA a c2 := dvd_sub h1 h2
    have hfac : polyA a c1 - polyA a c2 = (c1 - c2) * (c1 + c2 - rOf a) := by
      dsimp [polyA]; ring
    rwa [hfac] at hsub
  have hsum_congr : (d : ℤ) ∣ (c1 + c2 - rOf a) - polyDerivA a (root0 a) := by
    have hadd := dvd_add hc1 hc2
    have heq : (c1 - root0 a) + (c2 - root0 a)
        = (c1 + c2 - rOf a) - polyDerivA a (root0 a) := by
      dsimp [polyDerivA]; ring
    rwa [heq] at hadd
  have hcop : IsCoprime ((d : ℤ) ^ n) (c1 + c2 - rOf a) :=
    (isCoprime_of_dvd_sub (isCoprime_dvd_polyDerivA_root0 hda) hsum_congr).pow_left
  exact dvd_of_isCoprime_mul_right hcop hprod

/-! ## 5. Primitive-element prime dichotomy on H1 solutions -/

/-- Norm of `γ_u` on an H1 solution: `N(γ_u) = (a - 1) · a^(2k + 1)`.
-/
theorem norm_gammaElt {a b k : ℕ}
    (hsol : ((a : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * a + 1)
        = 4 * (a : ℤ) ^ (2 * k + 1)) :
    QuadElt.norm (rOf a) (sOf a) (gammaElt a b)
      = ((a : ℤ) - 1) * (a : ℤ) ^ (2 * k + 1) := by
  have h4 := four_mul_norm (rOf a) (sOf a) (gammaElt a b)
  rw [trace_gammaElt, disc_eq, gammaElt_y] at h4
  have h4' : 4 * QuadElt.norm (rOf a) (sOf a) (gammaElt a b)
      = 4 * (((a : ℤ) - 1) * (a : ℤ) ^ (2 * k + 1)) := by
    linear_combination h4 + ((a : ℤ) - 1) * hsol
  linarith

/-- General prime-power split: if `p^n ∣ N(α)`, `p^n ∣ f_a(c)`, and `p
∤ f_a'(c)·α.y`,
    then `p^n` divides either `φ_c(α)` or `φ_{c̄}(α)`. -/
theorem prime_pow_split_of_norm {a p n : ℕ} (hp : Nat.Prime p)
    {α : QuadElt} {c : ℤ}
    (hnorm : (p : ℤ) ^ n ∣ QuadElt.norm (rOf a) (sOf a) α)
    (hpoly : (p : ℤ) ^ n ∣ polyA a c)
    (hndvd_diff : ¬ ((p : ℤ) ∣ polyDerivA a c * α.y)) :
    (p : ℤ) ^ n ∣ phi c α ∨ (p : ℤ) ^ n ∣ phi (conjRoot a c) α := by
  have hprod : (p : ℤ) ^ n ∣ phi c α * phi (conjRoot a c) α := by
    have hEq := norm_eq_phi_mul (rOf a) (sOf a) c α
    obtain ⟨k1, hk1⟩ := hnorm
    obtain ⟨k2, hk2⟩ := hpoly
    refine ⟨k1 - k2 * α.y ^ 2, ?_⟩
    dsimp [polyA, conjRoot] at hk2 ⊢
    linear_combination -hEq + hk1 - α.y ^ 2 * hk2
  by_cases h1 : (p : ℤ) ∣ phi c α
  · left
    have h2 : ¬ ((p : ℤ) ∣ phi (conjRoot a c) α) := by
      intro h2'
      apply hndvd_diff
      have hsub : (p : ℤ) ∣ phi c α - phi (conjRoot a c) α := dvd_sub h1 h2'
      rw [conjRoot, phi_sub_conj] at hsub
      exact hsub
    exact dvd_of_isCoprime_mul_right (isCoprime_of_prime_not_dvd hp h2).pow_left hprod
  · right
    exact dvd_of_isCoprime_mul_left (isCoprime_of_prime_not_dvd hp h1).pow_left hprod

/-- H1 prime dichotomy: for any prime `p` with `p^e ∣ a` (`e ≥ 1`),
    `p^(e*(2k+1))` divides either `φ_c(γ_u)` or `φ_{c̄}(γ_u)`. -/
theorem gamma_split_at_prime {a b k p e : ℕ} (hp : Nat.Prime p)
    (he : 1 ≤ e) (hpe : p ^ e ∣ a)
    (hsol : ((a : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * a + 1)
        = 4 * (a : ℤ) ^ (2 * k + 1))
    {c : ℤ} (hpoly : (p : ℤ) ^ (e * (2 * k + 1)) ∣ polyA a c)
    (hcongr : (p : ℤ) ∣ c - root0 a) :
    (p : ℤ) ^ (e * (2 * k + 1)) ∣ phi c (gammaElt a b) ∨
    (p : ℤ) ^ (e * (2 * k + 1)) ∣ phi (conjRoot a c) (gammaElt a b) := by
  have hpa : p ∣ a := dvd_trans (dvd_pow_self p (by omega)) hpe
  have hcop : IsCoprime (p : ℤ) (polyDerivA a c) :=
    isCoprime_of_dvd_sub (isCoprime_dvd_polyDerivA_root0 hpa)
      (polyDerivA_sub_dvd a hcongr)
  have hndvd : ¬ ((p : ℤ) ∣ polyDerivA a c * (gammaElt a b).y) := by
    rw [gammaElt_y, mul_one]
    exact not_dvd_of_isCoprime_prime hp hcop
  have hnorm : (p : ℤ) ^ (e * (2 * k + 1))
      ∣ QuadElt.norm (rOf a) (sOf a) (gammaElt a b) := by
    rw [norm_gammaElt hsol]
    have hpeZ : (p : ℤ) ^ e ∣ (a : ℤ) := by exact_mod_cast hpe
    have hpow : (p : ℤ) ^ (e * (2 * k + 1)) ∣ (a : ℤ) ^ (2 * k + 1) := by
      rw [pow_mul]
      exact pow_dvd_pow_of_dvd hpeZ (2 * k + 1)
    exact dvd_mul_of_dvd_right hpow _
  exact prime_pow_split_of_norm hp hnorm hpoly hndvd

/-- Mutual exclusivity of the two branches at any prime `p ∣ a`. -/
theorem gamma_split_exclusive {a b p : ℕ} (hp : Nat.Prime p) (hpa : p ∣ a)
    {c : ℤ} (hcongr : (p : ℤ) ∣ c - root0 a) :
    ¬ ((p : ℤ) ∣ phi c (gammaElt a b) ∧ (p : ℤ) ∣ phi (conjRoot a c) (gammaElt a b)) := by
  rintro ⟨h1, h2⟩
  have hcop : IsCoprime (p : ℤ) (polyDerivA a c) :=
    isCoprime_of_dvd_sub (isCoprime_dvd_polyDerivA_root0 hpa)
      (polyDerivA_sub_dvd a hcongr)
  have hsub : (p : ℤ) ∣ phi c (gammaElt a b) - phi (conjRoot a c) (gammaElt a b) :=
    dvd_sub h1 h2
  rw [conjRoot, phi_sub_conj, gammaElt_y, mul_one] at hsub
  exact not_dvd_of_isCoprime_prime hp hcop hsub

/-! ## 6. Modular ideals `modIdeal`, principality witness, and CRT
lift -/

/-- Congruence ideal `{ α ∈ O_a : N ∣ φ_C(α) }` as an `IdealCert`. -/
def modIdeal (a N : ℕ) (hN : 0 < N) (C : ℤ) (hC : (N : ℤ) ∣ polyA a C) :
    IdealCert (rOf a) (sOf a) where
  N := N
  hN := hN
  mem := fun α => (N : ℤ) ∣ phi C α
  primitive := by
    intro m hm
    dsimp [phi] at hm
    simpa only [mul_zero, add_zero] using hm
  norm_dvd := by
    intro α hα
    have hEq := norm_eq_phi_mul (rOf a) (sOf a) C α
    obtain ⟨k1, hk1⟩ := hα
    obtain ⟨k2, hk2⟩ := hC
    refine ⟨k1 * phi (rOf a - C) α + k2 * α.y ^ 2, ?_⟩
    dsimp [polyA] at hk2
    linear_combination hEq + phi (rOf a - C) α * hk1 + α.y ^ 2 * hk2

/-- Any element `η ∈ modIdeal a N hN C hC` of exact norm `N` generates
the ideal. -/
theorem isPrincipal_of_mem_and_norm {a N : ℕ} (hN : 0 < N) {C : ℤ}
    (hC : (N : ℤ) ∣ polyA a C)
    (hcop : IsCoprime (N : ℤ) (polyDerivA a C))
    {η : QuadElt} (hmem : (N : ℤ) ∣ phi C η)
    (hnorm : QuadElt.norm (rOf a) (sOf a) η = (N : ℤ)) :
    (modIdeal a N hN C hC).IsPrincipal := by
  refine ⟨η, hnorm, fun β => ?_⟩
  dsimp only [modIdeal]
  constructor
  · intro hβ
    have h1 : (N : ℤ) ∣ phi C (QuadElt.mul (rOf a) (sOf a) β (QuadElt.conj (rOf a) η)) :=
      dvd_phi_mul_left hC hβ (QuadElt.conj (rOf a) η)
    have h2 : (N : ℤ) ∣ phi (conjRoot a C)
        (QuadElt.mul (rOf a) (sOf a) β (QuadElt.conj (rOf a) η)) := by
      have hCbar : (N : ℤ) ∣ polyA a (conjRoot a C) := by
        rw [polyA_conjRoot]; exact hC
      have hmem_bar : (N : ℤ) ∣ phi (conjRoot a C) (QuadElt.conj (rOf a) η) := by
        rw [phi_conj, show rOf a - conjRoot a C = C by dsimp [conjRoot]; ring]
        exact hmem
      exact dvd_phi_mul_right hCbar β hmem_bar
    obtain ⟨γ, hγ⟩ := dvd_of_phi_both h1 h2 hcop
    have hmul := congrArg (fun x => QuadElt.mul (rOf a) (sOf a) x η) hγ
    rw [QuadElt.mul_assoc, mul_comm_qe (rOf a) (sOf a) (QuadElt.conj (rOf a) η) η,
        QuadElt.mul_conj, hnorm, mul_comm_qe (rOf a) (sOf a) β ⟨(N : ℤ), 0⟩,
        ← smul_eq_mul, mul_smul_left, mul_comm_qe (rOf a) (sOf a) γ η] at hmul
    have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    exact ⟨γ, smul_cancel hN0 hmul⟩
  · rintro ⟨γ, rfl⟩
    exact dvd_phi_mul_left hC hmem γ

/-- Principality of `modIdeal` depends only on `C (mod N)`. -/
theorem isPrincipal_modIdeal_iff_of_congr {a N : ℕ} (hN : 0 < N)
    {C1 C2 : ℤ} (hC1 : (N : ℤ) ∣ polyA a C1) (hC2 : (N : ℤ) ∣ polyA a C2)
    (hcongr : (N : ℤ) ∣ C1 - C2) :
    (modIdeal a N hN C1 hC1).IsPrincipal ↔ (modIdeal a N hN C2 hC2).IsPrincipal := by
  constructor
  · rintro ⟨α, hαN, hαmem⟩
    refine ⟨α, hαN, fun β => ?_⟩
    dsimp only [modIdeal] at hαmem ⊢
    exact (dvd_phi_iff_of_congr hcongr β).symm.trans (hαmem β)
  · rintro ⟨α, hαN, hαmem⟩
    refine ⟨α, hαN, fun β => ?_⟩
    dsimp only [modIdeal] at hαmem ⊢
    exact (dvd_phi_iff_of_congr hcongr β).trans (hαmem β)

/-- CRT combiner for coprime moduli `N1, N2`. -/
theorem crt_lift {a : ℕ} {N1 N2 C1 C2 : ℤ}
    (hcopN : IsCoprime N1 N2)
    (h1 : N1 ∣ polyA a C1) (h2 : N2 ∣ polyA a C2)
    (hcop1 : IsCoprime N1 (polyDerivA a C1))
    (hcop2 : IsCoprime N2 (polyDerivA a C2)) :
    ∃ C : ℤ, N1 * N2 ∣ polyA a C ∧ N1 ∣ C - C1 ∧ N2 ∣ C - C2 ∧
      IsCoprime (N1 * N2) (polyDerivA a C) := by
  have ⟨u, v, huv⟩ := hcopN
  set C : ℤ := C1 * (v * N2) + C2 * (u * N1)
  have hsub1 : N1 ∣ C - C1 :=
    ⟨(C2 - C1) * u, by dsimp only [C]; linear_combination C1 * huv⟩
  have hsub2 : N2 ∣ C - C2 :=
    ⟨(C1 - C2) * v, by dsimp only [C]; linear_combination C2 * huv⟩
  have hpoly1 : N1 ∣ polyA a C := by
    obtain ⟨k1, hk1⟩ := polyA_sub_dvd a hsub1
    obtain ⟨k2, hk2⟩ := h1
    exact ⟨k1 + k2, by linear_combination hk1 + hk2⟩
  have hpoly2 : N2 ∣ polyA a C := by
    obtain ⟨k1, hk1⟩ := polyA_sub_dvd a hsub2
    obtain ⟨k2, hk2⟩ := h2
    exact ⟨k1 + k2, by linear_combination hk1 + hk2⟩
  have hcop1' : IsCoprime N1 (polyDerivA a C) :=
    isCoprime_of_dvd_sub hcop1 (polyDerivA_sub_dvd a hsub1)
  have hcop2' : IsCoprime N2 (polyDerivA a C) :=
    isCoprime_of_dvd_sub hcop2 (polyDerivA_sub_dvd a hsub2)
  exact ⟨C, mul_dvd_of_isCoprime hcopN hpoly1 hpoly2, hsub1, hsub2,
    hcop1'.mul_left hcop2'⟩


/-! ## 7. Algebraic glue: `alphaElt`, trace-conjugate trick, and `ℕ` Bézout -/

/-- Conjugate of `ᾱ_a`: `α_a = conj(ᾱ_a)`, with `N(α_a) = a²` and `α_a·ᾱ_a = a²`. -/
def alphaElt (a : ℕ) : QuadElt := QuadElt.conj (rOf a) (alphaBar a)

theorem norm_alphaElt (a : ℕ) :
    QuadElt.norm (rOf a) (sOf a) (alphaElt a) = (a : ℤ) ^ 2 := by
  rw [alphaElt, QuadElt.norm_conj]
  exact (gamma_identities a 0).2.1

theorem powElt_int (r s c : ℤ) : ∀ n : ℕ, powElt r s ⟨c, 0⟩ n = ⟨c ^ n, 0⟩
  | 0 => by simp [powElt]
  | n + 1 => by
    rw [powElt, powElt_int r s c n]
    apply QuadElt.ext <;> dsimp [QuadElt.mul] <;> ring

theorem mul_alphaElt_alphaBar (a : ℕ) :
    QuadElt.mul (rOf a) (sOf a) (alphaElt a) (alphaBar a) = ⟨(a : ℤ) ^ 2, 0⟩ := by
  rw [alphaElt, mul_comm_qe, QuadElt.mul_conj]
  exact QuadElt.ext (gamma_identities a 0).2.1 rfl

theorem powElt_alphaElt_mul_alphaBar (a k : ℕ) :
    QuadElt.mul (rOf a) (sOf a)
      (powElt (rOf a) (sOf a) (alphaElt a) k)
      (powElt (rOf a) (sOf a) (alphaBar a) k) = ⟨(a : ℤ) ^ (2 * k), 0⟩ := by
  rw [← powElt_mul_distr, mul_alphaElt_alphaBar, powElt_int, ← pow_mul]

theorem powElt_conj_mul_self (r s : ℤ) (α : QuadElt) (n : ℕ) :
    QuadElt.mul r s (powElt r s (QuadElt.conj r α) n) (powElt r s α n)
      = ⟨(QuadElt.norm r s α) ^ n, 0⟩ := by
  rw [← powElt_mul_distr, mul_comm_qe, QuadElt.mul_conj, powElt_int]

theorem isCoprime_sub_one_of_dvd {a d : ℕ} (hda : d ∣ a) :
    IsCoprime ((a : ℤ) - 1) (d : ℤ) := by
  obtain ⟨q, hq⟩ := hda
  refine ⟨-1, (q : ℤ), ?_⟩
  have hqZ : (a : ℤ) = (d : ℤ) * (q : ℤ) := by exact_mod_cast hq
  linear_combination -hqZ

theorem smul_mul_of_isCoprime {N1 N2 : ℤ} {α : QuadElt}
    (hcop : IsCoprime N1 N2)
    (h1 : ∃ β1, α = QuadElt.smul N1 β1)
    (h2 : ∃ β2, α = QuadElt.smul N2 β2) :
    ∃ β, α = QuadElt.smul (N1 * N2) β := by
  obtain ⟨β1, hβ1⟩ := h1
  obtain ⟨β2, hβ2⟩ := h2
  have hx : N1 * N2 ∣ α.x :=
    mul_dvd_of_isCoprime hcop ⟨β1.x, congrArg QuadElt.x hβ1⟩ ⟨β2.x, congrArg QuadElt.x hβ2⟩
  have hy : N1 * N2 ∣ α.y :=
    mul_dvd_of_isCoprime hcop ⟨β1.y, congrArg QuadElt.y hβ1⟩ ⟨β2.y, congrArg QuadElt.y hβ2⟩
  obtain ⟨x', hx'⟩ := hx
  obtain ⟨y', hy'⟩ := hy
  exact ⟨⟨x', y'⟩, QuadElt.ext hx' hy'⟩

theorem smul_of_isCoprime_smul {N M : ℤ} {α : QuadElt}
    (hcop : IsCoprime N M) (h : ∃ β, QuadElt.smul M α = QuadElt.smul N β) :
    ∃ α', α = QuadElt.smul N α' := by
  obtain ⟨β, hβ⟩ := h
  have hx : N ∣ α.x := dvd_of_isCoprime_mul_left hcop ⟨β.x, congrArg QuadElt.x hβ⟩
  have hy : N ∣ α.y := dvd_of_isCoprime_mul_left hcop ⟨β.y, congrArg QuadElt.y hβ⟩
  obtain ⟨x', hx'⟩ := hx
  obtain ⟨y', hy'⟩ := hy
  exact ⟨⟨x', y'⟩, QuadElt.ext hx' hy'⟩

theorem dvd_phi_cancel_smul {N M C : ℤ} {α : QuadElt} (hN : N ≠ 0)
    (h : N * M ∣ phi C (QuadElt.smul N α)) : M ∣ phi C α := by
  rw [phi_smul] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, mul_left_cancel₀ hN (by linear_combination hk)⟩

/-- `γ·α + γ·ᾱ = Tr(α)·γ`, eliminating parity-split `betaSame` formulas. -/
theorem add_mul_conj_eq_smul_trace (r s : ℤ) (γ α : QuadElt) :
    QuadElt.add (QuadElt.mul r s γ α) (QuadElt.mul r s γ (QuadElt.conj r α))
      = QuadElt.smul (QuadElt.trace r α) γ := by
  apply QuadElt.ext <;> dsimp [QuadElt.add, QuadElt.mul, QuadElt.conj, QuadElt.smul, QuadElt.trace] <;> ring

theorem trace_gamma1 (a : ℕ) : QuadElt.trace (rOf a) (gamma1 a) = (a : ℤ) - 1 := by
  unfold gamma1
  rw [trace_gammaElt]
  ring

theorem mul_gamma1_dvd_of_conj {a : ℕ} {γ : QuadElt}
    (h : ∃ β, QuadElt.mul (rOf a) (sOf a) γ (QuadElt.conj (rOf a) (gamma1 a))
      = QuadElt.smul ((a : ℤ) - 1) β) :
    ∃ β', QuadElt.mul (rOf a) (sOf a) γ (gamma1 a) = QuadElt.smul ((a : ℤ) - 1) β' := by
  obtain ⟨β, hβ⟩ := h
  have hsum := add_mul_conj_eq_smul_trace (rOf a) (sOf a) γ (gamma1 a)
  rw [trace_gamma1, hβ] at hsum
  refine ⟨QuadElt.sub γ β, QuadElt.ext ?_ ?_⟩
  · have hx := congrArg QuadElt.x hsum
    dsimp [QuadElt.add, QuadElt.smul, QuadElt.sub] at hx ⊢
    linear_combination hx
  · have hy := congrArg QuadElt.y hsum
    dsimp [QuadElt.add, QuadElt.smul, QuadElt.sub] at hy ⊢
    linear_combination hy

theorem mul_conj_gamma1_of_conj (a b : ℕ) :
    ∃ β, QuadElt.mul (rOf a) (sOf a)
        (QuadElt.conj (rOf a) (gammaElt a b)) (QuadElt.conj (rOf a) (gamma1 a))
      = QuadElt.smul ((a : ℤ) - 1) β := by
  have hsum := add_mul_conj_eq_smul_trace (rOf a) (sOf a)
    (QuadElt.conj (rOf a) (gammaElt a b)) (gamma1 a)
  rw [trace_gamma1, (gamma_identities a b).2.2.2.2.2] at hsum
  refine ⟨QuadElt.sub (QuadElt.conj (rOf a) (gammaElt a b)) (betaPlus a b), QuadElt.ext ?_ ?_⟩
  · have hx := congrArg QuadElt.x hsum
    dsimp [QuadElt.add, QuadElt.smul, QuadElt.sub] at hx ⊢
    linear_combination hx
  · have hy := congrArg QuadElt.y hsum
    dsimp [QuadElt.add, QuadElt.smul, QuadElt.sub] at hy ⊢
    linear_combination hy

theorem dvd_phi_alphaBar_of_sq {a d : ℕ} (hda : d ∣ a) {C : ℤ}
    (hpoly : (d : ℤ) ^ 2 ∣ polyA a C) (hcongr : (d : ℤ) ∣ C - root0 a) :
    (d : ℤ) ^ 2 ∣ phi C (alphaBar a) := by
  have hpoly0 : (d : ℤ) ^ 2 ∣ polyA a (root0 a) := by
    rw [polyA_root0]
    have hdZ : (d : ℤ) ∣ (a : ℤ) := by exact_mod_cast hda
    exact pow_dvd_pow_of_dvd hdZ 2
  have hC2 : (d : ℤ) ^ 2 ∣ C - root0 a :=
    hensel_unique hda hpoly hpoly0 hcongr (by rw [sub_self]; exact dvd_zero _)
  rw [dvd_phi_iff_of_congr hC2, phi_root0_alphaBar]
  exact dvd_zero _

theorem dvd_phi_conj_alphaElt_of_sq {a d : ℕ} (hda : d ∣ a) {C : ℤ}
    (hpoly : (d : ℤ) ^ 2 ∣ polyA a C) (hcongr : (d : ℤ) ∣ C - root0 a) :
    (d : ℤ) ^ 2 ∣ phi (conjRoot a C) (alphaElt a) := by
  rw [alphaElt, phi_conj, show rOf a - conjRoot a C = C by dsimp [conjRoot]; ring]
  exact dvd_phi_alphaBar_of_sq hda hpoly hcongr

theorem dvd_phi_gamma1_of_dvd {a d : ℕ} (hda : d ∣ a) {C : ℤ}
    (hcongr : (d : ℤ) ∣ C - root0 a) : (d : ℤ) ∣ phi C (gamma1 a) := by
  rw [dvd_phi_iff_of_congr hcongr, phi_root0_gamma1]
  exact_mod_cast hda

theorem dvd_phi_conj_gamma1_of_dvd {a d : ℕ} (hda : d ∣ a) {C : ℤ}
    (hcongr : (d : ℤ) ∣ C - root0 a) :
    (d : ℤ) ∣ phi (conjRoot a C) (QuadElt.conj (rOf a) (gamma1 a)) := by
  rw [phi_conj, show rOf a - conjRoot a C = C by dsimp [conjRoot]; ring]
  exact dvd_phi_gamma1_of_dvd hda hcongr

/-- Positive `ℕ` Bézout identity: `gcd M t ∣ s` yields `x ≥ 1, y` with `x * M = y * t + s`. -/
theorem exists_nat_bezout {M t s : ℕ} (hM : 0 < M) (ht : 0 < t) (hs : 1 ≤ s)
    (hdvd : Nat.gcd M t ∣ s) :
    ∃ x y : ℕ, 1 ≤ x ∧ x * M = y * t + s := by
  obtain ⟨q, hq⟩ := hdvd
  have hbez := Nat.gcd_eq_gcd_ab M t
  set u : ℤ := Nat.gcdA M t * (q : ℤ)
  set v : ℤ := Nat.gcdB M t * (q : ℤ)
  have hsZ : (s : ℤ) = (M : ℤ) * u + (t : ℤ) * v := by
    have hqZ : (s : ℤ) = (Nat.gcd M t : ℤ) * (q : ℤ) := by exact_mod_cast hq
    dsimp only [u, v]
    linear_combination hqZ + (q : ℤ) * hbez
  set K : ℤ := (u.natAbs : ℤ) + (v.natAbs : ℤ) + 1
  have hu_le : -(u.natAbs : ℤ) ≤ u := by rcases Int.natAbs_eq u with h | h <;> omega
  have hv_le : v ≤ (v.natAbs : ℤ) := by rcases Int.natAbs_eq v with h | h <;> omega
  have hKt : K ≤ K * (t : ℤ) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (by omega : (1 : ℤ) ≤ t) (by omega : 0 ≤ K)
  have hKM : K ≤ K * (M : ℤ) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (by omega : (1 : ℤ) ≤ M) (by omega : 0 ≤ K)
  have hx_nn : 0 ≤ u + K * (t : ℤ) := by omega
  have hy_nn : 0 ≤ K * (M : ℤ) - v := by omega
  set x : ℕ := (u + K * (t : ℤ)).toNat
  set y : ℕ := (K * (M : ℤ) - v).toNat
  have hxZ : (x : ℤ) = u + K * (t : ℤ) := Int.toNat_of_nonneg hx_nn
  have hyZ : (y : ℤ) = K * (M : ℤ) - v := Int.toNat_of_nonneg hy_nn
  have heqZ : (x : ℤ) * (M : ℤ) = (y : ℤ) * (t : ℤ) + (s : ℤ) := by
    linear_combination (M : ℤ) * hxZ - (t : ℤ) * hyZ - hsZ
  have heq : x * M = y * t + s := by exact_mod_cast heqZ
  have hx1 : 1 ≤ x := by
    rcases Nat.eq_zero_or_pos x with hx0 | hpos
    · rw [hx0, Nat.zero_mul] at heq; omega
    · exact hpos
  exact ⟨x, y, hx1, heq⟩

/-! ## 8. Master Theorem 1: Aligned Collapse (Prime Powers + Composite Pattern 1) -/

/-- Core aligned collapse for either `γ = γ_u` or `γ = conj(γ_u)`. -/
theorem aligned_eq_of_dvd_phi_core {a k : ℕ} (ha : 3 ≤ a) {γ : QuadElt} {C : ℤ}
    (hN : QuadElt.norm (rOf a) (sOf a) γ = ((a : ℤ) - 1) * (a : ℤ) ^ (2 * k + 1))
    (hbeta : ∃ β, QuadElt.mul (rOf a) (sOf a) γ (QuadElt.conj (rOf a) (gamma1 a))
      = QuadElt.smul ((a : ℤ) - 1) β)
    (hpoly : (a : ℤ) ^ (2 * k + 1) ∣ polyA a C)
    (hcongr : (a : ℤ) ∣ C - root0 a)
    (hphi : (a : ℤ) ^ (2 * k + 1) ∣ phi C γ) :
    ∃ ζ : QuadElt, QuadElt.norm (rOf a) (sOf a) ζ = 1 ∧
      γ = QuadElt.mul (rOf a) (sOf a) ζ
        (QuadElt.mul (rOf a) (sOf a) (gamma1 a)
          (powElt (rOf a) (sOf a) (alphaBar a) k)) := by
  have ha0 : (a : ℤ) ≠ 0 := by omega
  have ha2k0 : (a : ℤ) ^ (2 * k) ≠ 0 := pow_ne_zero (2 * k) ha0
  have ha10 : (a : ℤ) - 1 ≠ 0 := by omega
  have hprod0 : ((a : ℤ) - 1) * (a : ℤ) ≠ 0 := mul_ne_zero ha10 ha0
  set P := QuadElt.mul (rOf a) (sOf a) γ (powElt (rOf a) (sOf a) (alphaElt a) k)
  -- Step 1: a^(2k) divides P under both φ_C and φ_{C̄}.
  have hP_pos : (a : ℤ) ^ (2 * k + 1) ∣ phi C P :=
    dvd_phi_mul_left hpoly hphi _
  have hP_pos2k : (a : ℤ) ^ (2 * k) ∣ phi C P :=
    dvd_trans (pow_dvd_pow (a : ℤ) (by omega : 2 * k ≤ 2 * k + 1)) hP_pos
  have hP_neg2k : (a : ℤ) ^ (2 * k) ∣ phi (conjRoot a C) P := by
    cases k with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ k' =>
      have hpoly2 : (a : ℤ) ^ 2 ∣ polyA a C :=
        dvd_trans (pow_dvd_pow (a : ℤ) (by omega : 2 ≤ 2 * (k' + 1) + 1)) hpoly
      have hα := dvd_phi_conj_alphaElt_of_sq (dvd_refl a) hpoly2 hcongr
      have hpoly_bar : ((a : ℤ) ^ 2) ^ (k' + 1) ∣ polyA a (conjRoot a C) := by
        rw [polyA_conjRoot, ← pow_mul]
        exact dvd_trans (pow_dvd_pow (a : ℤ) (by omega : 2 * (k' + 1) ≤ 2 * (k' + 1) + 1)) hpoly
      have hpow : (a : ℤ) ^ (2 * (k' + 1))
          ∣ phi (conjRoot a C) (powElt (rOf a) (sOf a) (alphaElt a) (k' + 1)) := by
        rw [pow_mul]
        exact dvd_phi_pow_of_dvd (k' + 1) hpoly_bar hα
      have hpoly_bar' : (a : ℤ) ^ (2 * (k' + 1)) ∣ polyA a (conjRoot a C) := by
        rwa [← pow_mul] at hpoly_bar
      exact dvd_phi_mul_right hpoly_bar' γ hpow
  obtain ⟨η, hη⟩ := dvd_of_phi_both hP_pos2k hP_neg2k
    (isCoprime_pow_polyDerivA (dvd_refl a) hcongr (2 * k))
  -- Step 2: N(η) = (a - 1) * a and a ∣ phi C η.
  have hη_norm : QuadElt.norm (rOf a) (sOf a) η = ((a : ℤ) - 1) * (a : ℤ) := by
    have h1 := congrArg (QuadElt.norm (rOf a) (sOf a)) hη
    dsimp only [P] at h1
    rw [QuadElt.norm_mul, hN, norm_powElt, norm_alphaElt, QuadElt.norm_smul] at h1
    have hpow_eq : ((a : ℤ) ^ (2 * k)) ^ 2 * QuadElt.norm (rOf a) (sOf a) η
        = ((a : ℤ) ^ (2 * k)) ^ 2 * (((a : ℤ) - 1) * (a : ℤ)) := by
      have hp1 : ((a : ℤ) ^ (2 * k)) ^ 2 * (a : ℤ)
          = (a : ℤ) ^ (2 * k + 1) * ((a : ℤ) ^ 2) ^ k := by
        rw [← pow_mul, ← pow_mul, ← pow_succ, ← pow_add]
        congr 1; omega
      linear_combination -h1 + ((a : ℤ) - 1) * hp1
    exact mul_left_cancel₀ (pow_ne_zero 2 ha2k0) hpow_eq
  have hη_phi : (a : ℤ) ∣ phi C η := by
    rw [hη, show (a : ℤ) ^ (2 * k + 1) = (a : ℤ) ^ (2 * k) * (a : ℤ) by rw [pow_succ]] at hP_pos
    exact dvd_phi_cancel_smul ha2k0 hP_pos
  -- Step 3: (a - 1) * a divides η * conj(γ₁).
  set Q := QuadElt.mul (rOf a) (sOf a) η (QuadElt.conj (rOf a) (gamma1 a))
  have hpoly1 : (a : ℤ) ∣ polyA a C :=
    dvd_trans (dvd_pow_self (a : ℤ) (by omega)) hpoly
  have hQ_a : ∃ w1, Q = QuadElt.smul (a : ℤ) w1 := by
    have h1 : (a : ℤ) ∣ phi C Q := dvd_phi_mul_left hpoly1 hη_phi _
    have h2 : (a : ℤ) ∣ phi (conjRoot a C) Q := by
      have hpoly1_bar : (a : ℤ) ∣ polyA a (conjRoot a C) := by rwa [polyA_conjRoot]
      exact dvd_phi_mul_right hpoly1_bar η (dvd_phi_conj_gamma1_of_dvd (dvd_refl a) hcongr)
    exact dvd_of_phi_both h1 h2
      (by simpa only [pow_one] using isCoprime_pow_polyDerivA (dvd_refl a) hcongr 1)
  have hQ_a1 : ∃ w2, Q = QuadElt.smul ((a : ℤ) - 1) w2 := by
    obtain ⟨β, hβ⟩ := hbeta
    have hmul : QuadElt.smul ((a : ℤ) ^ (2 * k)) Q
        = QuadElt.smul ((a : ℤ) - 1)
            (QuadElt.mul (rOf a) (sOf a) β (powElt (rOf a) (sOf a) (alphaElt a) k)) := by
      dsimp only [Q]
      rw [← mul_smul_left, ← hη]
      dsimp only [P]
      rw [QuadElt.mul_assoc, mul_comm_qe (rOf a) (sOf a)
          (powElt (rOf a) (sOf a) (alphaElt a) k) (QuadElt.conj (rOf a) (gamma1 a)),
          ← QuadElt.mul_assoc, hβ, mul_smul_left]
    exact smul_of_isCoprime_smul (isCoprime_sub_one_of_dvd (dvd_refl a)).pow_right ⟨_, hmul⟩
  obtain ⟨ζ, hζ⟩ := smul_mul_of_isCoprime (isCoprime_sub_one_of_dvd (dvd_refl a)) hQ_a1 hQ_a
  -- Step 4: N(ζ) = 1 and cancel γ₁, α_a^k to recover γ = ζ·γ₁·ᾱ_a^k.
  have hζ_norm : QuadElt.norm (rOf a) (sOf a) ζ = 1 := by
    have h1 := congrArg (QuadElt.norm (rOf a) (sOf a)) hζ
    dsimp only [Q] at h1
    rw [QuadElt.norm_mul, hη_norm, QuadElt.norm_conj,
        (gamma_identities a 0).1, QuadElt.norm_smul] at h1
    have h2 : (((a : ℤ) - 1) * (a : ℤ)) ^ 2 * QuadElt.norm (rOf a) (sOf a) ζ
        = (((a : ℤ) - 1) * (a : ℤ)) ^ 2 * 1 := by linear_combination -h1
    exact mul_left_cancel₀ (pow_ne_zero 2 hprod0) h2
  have hη_eq : η = QuadElt.mul (rOf a) (sOf a) ζ (gamma1 a) := by
    have h1 := congrArg (fun x => QuadElt.mul (rOf a) (sOf a) x (gamma1 a)) hζ
    dsimp only [Q] at h1
    rw [QuadElt.mul_assoc, mul_comm_qe (rOf a) (sOf a) (QuadElt.conj (rOf a) (gamma1 a)) (gamma1 a),
        QuadElt.mul_conj, (gamma_identities a 0).1,
        mul_comm_qe (rOf a) (sOf a) η ⟨((a : ℤ) - 1) * (a : ℤ), 0⟩,
        ← smul_eq_mul, mul_smul_left] at h1
    exact smul_cancel hprod0 h1
  have hγ_eq : γ = QuadElt.mul (rOf a) (sOf a) ζ
      (QuadElt.mul (rOf a) (sOf a) (gamma1 a)
        (powElt (rOf a) (sOf a) (alphaBar a) k)) := by
    have h1 := congrArg (fun x => QuadElt.mul (rOf a) (sOf a) x
      (powElt (rOf a) (sOf a) (alphaBar a) k)) hη
    dsimp only [P] at h1
    rw [QuadElt.mul_assoc, powElt_alphaElt_mul_alphaBar,
        mul_comm_qe (rOf a) (sOf a) γ ⟨(a : ℤ) ^ (2 * k), 0⟩,
        ← smul_eq_mul, mul_smul_left, hη_eq, QuadElt.mul_assoc] at h1
    exact smul_cancel ha2k0 h1
  exact ⟨ζ, hζ_norm, hγ_eq⟩

/-- Master Theorem 1 (`+` branch): `a^(2k+1) ∣ phi C γ_u` implies aligned. -/
theorem aligned_eq_of_dvd_phi_pos {a b k : ℕ} (ha : 3 ≤ a)
    (hsol : ((a : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * a + 1)
        = 4 * (a : ℤ) ^ (2 * k + 1))
    {C : ℤ} (hpoly : (a : ℤ) ^ (2 * k + 1) ∣ polyA a C)
    (hcongr : (a : ℤ) ∣ C - root0 a)
    (hphi : (a : ℤ) ^ (2 * k + 1) ∣ phi C (gammaElt a b)) :
    ∃ ζ : QuadElt, QuadElt.norm (rOf a) (sOf a) ζ = 1 ∧
      gammaElt a b = QuadElt.mul (rOf a) (sOf a) ζ
        (QuadElt.mul (rOf a) (sOf a) (gamma1 a)
          (powElt (rOf a) (sOf a) (alphaBar a) k)) :=
  aligned_eq_of_dvd_phi_core ha (norm_gammaElt hsol)
    ⟨betaMinus a b, (gamma_identities a b).2.2.2.2.1⟩ hpoly hcongr hphi

/-- Master Theorem 1 (`-` branch): `a^(2k+1) ∣ phi (conjRoot a C) γ_u` implies aligned. -/
theorem aligned_eq_of_dvd_phi_neg {a b k : ℕ} (ha : 3 ≤ a)
    (hsol : ((a : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * a + 1)
        = 4 * (a : ℤ) ^ (2 * k + 1))
    {C : ℤ} (hpoly : (a : ℤ) ^ (2 * k + 1) ∣ polyA a C)
    (hcongr : (a : ℤ) ∣ C - root0 a)
    (hphi : (a : ℤ) ^ (2 * k + 1) ∣ phi (conjRoot a C) (gammaElt a b)) :
    ∃ ζ : QuadElt, QuadElt.norm (rOf a) (sOf a) ζ = 1 ∧
      QuadElt.conj (rOf a) (gammaElt a b) = QuadElt.mul (rOf a) (sOf a) ζ
        (QuadElt.mul (rOf a) (sOf a) (gamma1 a)
          (powElt (rOf a) (sOf a) (alphaBar a) k)) := by
  have hN : QuadElt.norm (rOf a) (sOf a) (QuadElt.conj (rOf a) (gammaElt a b))
      = ((a : ℤ) - 1) * (a : ℤ) ^ (2 * k + 1) := by
    rw [QuadElt.norm_conj]; exact norm_gammaElt hsol
  have hphi' : (a : ℤ) ^ (2 * k + 1) ∣ phi C (QuadElt.conj (rOf a) (gammaElt a b)) := by
    rw [phi_conj]; exact hphi
  exact aligned_eq_of_dvd_phi_core ha hN (mul_conj_gamma1_of_conj a b) hpoly hcongr hphi'

/-- Prime-power corollary: every H1 solution at `a = p^e ≥ 3` is unconditionally aligned. -/
theorem aligned_eq_of_prime_power {a b k p e : ℕ} (ha : 3 ≤ a)
    (hp : Nat.Prime p) (he : 1 ≤ e) (hape : a = p ^ e)
    (hsol : ((a : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * a + 1)
        = 4 * (a : ℤ) ^ (2 * k + 1)) :
    ∃ ζ : QuadElt, QuadElt.norm (rOf a) (sOf a) ζ = 1 ∧
      (gammaElt a b = QuadElt.mul (rOf a) (sOf a) ζ
          (QuadElt.mul (rOf a) (sOf a) (gamma1 a)
            (powElt (rOf a) (sOf a) (alphaBar a) k)) ∨
       QuadElt.conj (rOf a) (gammaElt a b)
         = QuadElt.mul (rOf a) (sOf a) ζ
          (QuadElt.mul (rOf a) (sOf a) (gamma1 a)
            (powElt (rOf a) (sOf a) (alphaBar a) k))) := by
  obtain ⟨C, hpoly, hcongr⟩ := hensel_lift (dvd_refl a) (2 * k + 1)
  have hpa : p ∣ a := by
    rw [hape]; exact dvd_pow_self p (by omega)
  have hpe_a : p ^ e ∣ a := by rw [hape]
  have haZ : (a : ℤ) = (p : ℤ) ^ e := by exact_mod_cast hape
  have hpoly_p : (p : ℤ) ^ (e * (2 * k + 1)) ∣ polyA a C := by
    rwa [haZ, ← pow_mul] at hpoly
  have hcongr_p : (p : ℤ) ∣ C - root0 a :=
    dvd_trans (by exact_mod_cast hpa : (p : ℤ) ∣ (a : ℤ)) hcongr
  rcases gamma_split_at_prime hp he hpe_a hsol hpoly_p hcongr_p with hpos | hneg
  · have hpos_a : (a : ℤ) ^ (2 * k + 1) ∣ phi C (gammaElt a b) := by
      rwa [haZ, ← pow_mul]
    obtain ⟨ζ, hζN, hζeq⟩ := aligned_eq_of_dvd_phi_pos ha hsol hpoly hcongr hpos_a
    exact ⟨ζ, hζN, Or.inl hζeq⟩
  · have hneg_a : (a : ℤ) ^ (2 * k + 1) ∣ phi (conjRoot a C) (gammaElt a b) := by
      rwa [haZ, ← pow_mul]
    obtain ⟨ζ, hζN, hζeq⟩ := aligned_eq_of_dvd_phi_neg ha hsol hpoly hcongr hneg_a
    exact ⟨ζ, hζN, Or.inr hζeq⟩

/-! ## 9. Master Theorem 2: Unified Order-Divisibility & Rule A Kill -/

/-- From a non-aligned split `a = A * B` (`A+`, `B-` on `γ`), construct `ρ ∈ 𝔄^(2M)`
    with exact norm `A^(2M)`, `M = 2k + 1`. -/
theorem exists_rho_of_split {a k A B : ℕ} (ha : 3 ≤ a)
    (hAB : a = A * B) (hcopAB : Nat.Coprime A B) {γ : QuadElt} {CA CB : ℤ}
    (hN : QuadElt.norm (rOf a) (sOf a) γ = ((a : ℤ) - 1) * (a : ℤ) ^ (2 * k + 1))
    (hbeta : ∃ β, QuadElt.mul (rOf a) (sOf a) γ (QuadElt.conj (rOf a) (gamma1 a))
      = QuadElt.smul ((a : ℤ) - 1) β)
    (hCA_poly : (A : ℤ) ^ (2 * (2 * k + 1)) ∣ polyA a CA)
    (hCA_congr : (A : ℤ) ∣ CA - root0 a)
    (hCB_poly : (B : ℤ) ^ (2 * k + 2) ∣ polyA a CB)
    (hCB_congr : (B : ℤ) ∣ CB - root0 a)
    (hA : (A : ℤ) ^ (2 * k + 1) ∣ phi CA γ)
    (hB : (B : ℤ) ^ (2 * k + 1) ∣ phi (conjRoot a CB) γ) :
    ∃ ρ : QuadElt,
      QuadElt.norm (rOf a) (sOf a) ρ = (A : ℤ) ^ (2 * (2 * k + 1)) ∧
      (A : ℤ) ^ (2 * (2 * k + 1)) ∣ phi CA ρ := by
  have hAa : A ∣ a := ⟨B, hAB⟩
  have hBa : B ∣ a := ⟨A, by rw [hAB, Nat.mul_comm]⟩
  have hA0 : (A : ℤ) ≠ 0 := by
    intro h0
    have hA_nat : A = 0 := by exact_mod_cast h0
    rw [hA_nat, Nat.zero_mul] at hAB; omega
  have hB0 : (B : ℤ) ≠ 0 := by
    intro h0
    have hB_nat : B = 0 := by exact_mod_cast h0
    rw [hB_nat, Nat.mul_zero] at hAB; omega
  have ha10 : (a : ℤ) - 1 ≠ 0 := by omega
  have haZ : (a : ℤ) = (A : ℤ) * (B : ℤ) := by exact_mod_cast hAB
  have hcopAB_Z : IsCoprime (A : ℤ) (B : ℤ) := hcopAB.isCoprime
  -- Step 1: Norm of β is a^(2k+2), and A ∣ β yielding δ with N(δ) = A^(2k) * B^(2k+2).
  obtain ⟨β, hβ⟩ := hbeta
  have hβ_norm : QuadElt.norm (rOf a) (sOf a) β = (a : ℤ) ^ (2 * k + 2) := by
    have h1 := congrArg (QuadElt.norm (rOf a) (sOf a)) hβ
    rw [QuadElt.norm_mul, hN, QuadElt.norm_conj,
        (gamma_identities a 0).1, QuadElt.norm_smul] at h1
    have hpow : (a : ℤ) ^ (2 * k + 2) = (a : ℤ) ^ (2 * k + 1) * (a : ℤ) := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]
    have h2 : ((a : ℤ) - 1) ^ 2 * QuadElt.norm (rOf a) (sOf a) β
        = ((a : ℤ) - 1) ^ 2 * (a : ℤ) ^ (2 * k + 2) := by
      linear_combination -h1 + ((a : ℤ) - 1) ^ 2 * hpow
    exact mul_left_cancel₀ (pow_ne_zero 2 ha10) h2
  have hCA_polyM : (A : ℤ) ^ (2 * k + 1) ∣ polyA a CA :=
    dvd_trans (pow_dvd_pow (A : ℤ) (by omega : 2 * k + 1 ≤ 2 * (2 * k + 1))) hCA_poly
  have hCA_poly1 : (A : ℤ) ∣ polyA a CA :=
    dvd_trans (dvd_pow_self (A : ℤ) (by omega)) hCA_polyM
  have hβ_A_pos : (A : ℤ) ^ (2 * k + 1) ∣ phi CA β := by
    have h1 : (A : ℤ) ^ (2 * k + 1) ∣ phi CA (QuadElt.smul ((a : ℤ) - 1) β) := by
      rw [← hβ]; exact dvd_phi_mul_left hCA_polyM hA _
    rw [phi_smul] at h1
    exact dvd_of_isCoprime_mul_left (isCoprime_sub_one_of_dvd hAa).symm.pow_left h1
  have hβ_A_neg : (A : ℤ) ∣ phi (conjRoot a CA) β := by
    have hpoly1_bar : (A : ℤ) ∣ polyA a (conjRoot a CA) := by rwa [polyA_conjRoot]
    have h1 : (A : ℤ) ∣ phi (conjRoot a CA) (QuadElt.smul ((a : ℤ) - 1) β) := by
      rw [← hβ]
      exact dvd_phi_mul_right hpoly1_bar γ (dvd_phi_conj_gamma1_of_dvd hAa hCA_congr)
    rw [phi_smul] at h1
    exact dvd_of_isCoprime_mul_left (isCoprime_sub_one_of_dvd hAa).symm h1
  obtain ⟨δ, hδ⟩ := dvd_of_phi_both
    (dvd_trans (dvd_pow_self (A : ℤ) (by omega)) hβ_A_pos)
    hβ_A_neg (by simpa only [pow_one] using isCoprime_pow_polyDerivA hAa hCA_congr 1)
  have hδ_A : (A : ℤ) ^ (2 * k) ∣ phi CA δ := by
    rw [hδ, show (A : ℤ) ^ (2 * k + 1) = (A : ℤ) * (A : ℤ) ^ (2 * k) by
      rw [pow_succ, mul_comm]] at hβ_A_pos
    exact dvd_phi_cancel_smul hA0 hβ_A_pos
  have hδ_B : (B : ℤ) ^ (2 * k + 2) ∣ phi (conjRoot a CB) δ := by
    have hpolyB_bar : (B : ℤ) ^ (2 * k + 1) * (B : ℤ) ∣ polyA a (conjRoot a CB) := by
      rw [polyA_conjRoot, ← pow_succ]; exact hCB_poly
    have h1 : (B : ℤ) ^ (2 * k + 2) ∣ phi (conjRoot a CB) (QuadElt.smul ((a : ℤ) - 1) β) := by
      rw [← hβ, show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]
      exact dvd_phi_mul_of_dvd hpolyB_bar hB (dvd_phi_conj_gamma1_of_dvd hBa hCB_congr)
    rw [hδ, smul_mul_smul, phi_smul] at h1
    have hcop1 : IsCoprime ((B : ℤ) ^ (2 * k + 2)) ((a : ℤ) - 1) :=
      (isCoprime_sub_one_of_dvd hBa).symm.pow_left
    have hcop2 : IsCoprime ((B : ℤ) ^ (2 * k + 2)) (A : ℤ) :=
      hcopAB_Z.symm.pow_left
    exact dvd_of_isCoprime_mul_left (hcop1.mul_right hcop2) h1
  -- Step 2: B^(2k+2) divides δ * ᾱ_a^(k+1), yielding ρ.
  set W := QuadElt.mul (rOf a) (sOf a) δ (powElt (rOf a) (sOf a) (alphaBar a) (k + 1))
  have hW_B_neg : (B : ℤ) ^ (2 * k + 2) ∣ phi (conjRoot a CB) W := by
    have hpolyB_bar : (B : ℤ) ^ (2 * k + 2) ∣ polyA a (conjRoot a CB) := by
      rwa [polyA_conjRoot]
    exact dvd_phi_mul_left hpolyB_bar hδ_B _
  have hW_B_pos : (B : ℤ) ^ (2 * k + 2) ∣ phi CB W := by
    have hpolyB2 : (B : ℤ) ^ 2 ∣ polyA a CB :=
      dvd_trans (pow_dvd_pow (B : ℤ) (by omega : 2 ≤ 2 * k + 2)) hCB_poly
    have hαB := dvd_phi_alphaBar_of_sq hBa hpolyB2 hCB_congr
    have hpoly_pow : ((B : ℤ) ^ 2) ^ (k + 1) ∣ polyA a CB := by
      rw [← pow_mul, show 2 * (k + 1) = 2 * k + 2 by omega]; exact hCB_poly
    have hpow : (B : ℤ) ^ (2 * k + 2)
        ∣ phi CB (powElt (rOf a) (sOf a) (alphaBar a) (k + 1)) := by
      rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]
      exact dvd_phi_pow_of_dvd (k + 1) hpoly_pow hαB
    exact dvd_phi_mul_right hCB_poly δ hpow
  obtain ⟨ρ, hρ⟩ := dvd_of_phi_both hW_B_pos hW_B_neg
    (isCoprime_pow_polyDerivA hBa hCB_congr (2 * k + 2))
  -- Step 3: Check N(ρ) = A^(2M) and A^(2M) ∣ phi CA ρ.
  have hρ_norm : QuadElt.norm (rOf a) (sOf a) ρ = (A : ℤ) ^ (2 * (2 * k + 1)) := by
    have hδ_norm : (A : ℤ) ^ 2 * QuadElt.norm (rOf a) (sOf a) δ
        = (A : ℤ) ^ (2 * k + 2) * (B : ℤ) ^ (2 * k + 2) := by
      have h1 := congrArg (QuadElt.norm (rOf a) (sOf a)) hδ
      rw [hβ_norm, QuadElt.norm_smul, haZ, mul_pow] at h1
      exact h1.symm
    have h1 := congrArg (QuadElt.norm (rOf a) (sOf a)) hρ
    dsimp only [W] at h1
    rw [QuadElt.norm_mul, norm_powElt, (gamma_identities a 0).2.1,
        QuadElt.norm_smul, haZ, mul_pow] at h1
    have hscale : (A : ℤ) ^ 2 * ((B : ℤ) ^ (2 * k + 2)) ^ 2 * QuadElt.norm (rOf a) (sOf a) ρ
        = (A : ℤ) ^ 2 * ((B : ℤ) ^ (2 * k + 2)) ^ 2 * (A : ℤ) ^ (2 * (2 * k + 1)) := by
      have hpA : (A : ℤ) ^ (2 * k + 2) * ((A : ℤ) ^ 2) ^ (k + 1)
          = (A : ℤ) ^ 2 * (A : ℤ) ^ (2 * (2 * k + 1)) := by
        rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
      have hpB : (B : ℤ) ^ (2 * k + 2) * ((B : ℤ) ^ 2) ^ (k + 1)
          = ((B : ℤ) ^ (2 * k + 2)) ^ 2 := by
        rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
      have hmp : ((A : ℤ) ^ 2 * (B : ℤ) ^ 2) ^ (k + 1)
          = ((A : ℤ) ^ 2) ^ (k + 1) * ((B : ℤ) ^ 2) ^ (k + 1) := mul_pow _ _ _
      linear_combination -(A : ℤ) ^ 2 * h1 + ((A : ℤ) ^ 2 * (B : ℤ) ^ 2) ^ (k + 1) * hδ_norm
        + ((B : ℤ) ^ (2 * k + 2)) ^ 2 * hpA
        + (A : ℤ) ^ (2 * k + 2) * ((A : ℤ) ^ 2) ^ (k + 1) * hpB
        + ((A : ℤ) ^ (2 * k + 2) * (B : ℤ) ^ (2 * k + 2)) * hmp
    have hne : (A : ℤ) ^ 2 * ((B : ℤ) ^ (2 * k + 2)) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hA0) (pow_ne_zero 2 (pow_ne_zero _ hB0))
    exact mul_left_cancel₀ hne hscale
  have hρ_phi : (A : ℤ) ^ (2 * (2 * k + 1)) ∣ phi CA ρ := by
    have hpolyA2 : (A : ℤ) ^ 2 ∣ polyA a CA :=
      dvd_trans (pow_dvd_pow (A : ℤ) (by omega : 2 ≤ 2 * (2 * k + 1))) hCA_poly
    have hαA := dvd_phi_alphaBar_of_sq hAa hpolyA2 hCA_congr
    have hpolyA_pow : ((A : ℤ) ^ 2) ^ (k + 1) ∣ polyA a CA := by
      rw [← pow_mul]
      exact dvd_trans (pow_dvd_pow (A : ℤ) (by omega : 2 * (k + 1) ≤ 2 * (2 * k + 1))) hCA_poly
    have hpowA : (A : ℤ) ^ (2 * k + 2)
        ∣ phi CA (powElt (rOf a) (sOf a) (alphaBar a) (k + 1)) := by
      rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]
      exact dvd_phi_pow_of_dvd (k + 1) hpolyA_pow hαA
    have hpoly_prod : (A : ℤ) ^ (2 * k) * (A : ℤ) ^ (2 * k + 2) ∣ polyA a CA := by
      rw [← pow_add, show 2 * k + (2 * k + 2) = 2 * (2 * k + 1) by omega]; exact hCA_poly
    have hW_A : (A : ℤ) ^ (2 * (2 * k + 1)) ∣ phi CA W := by
      rw [show 2 * (2 * k + 1) = 2 * k + (2 * k + 2) by omega, pow_add]
      exact dvd_phi_mul_of_dvd hpoly_prod hδ_A hpowA
    rw [hρ, phi_smul] at hW_A
    exact dvd_of_isCoprime_mul_left (hcopAB_Z.pow_left.pow_right) hW_A
  exact ⟨ρ, hρ_norm, hρ_phi⟩

/-- Master Theorem 2 (Bézout elimination): if `ρ ∈ 𝔄^(2M)` (`N = A^(2M)`),
    `ψ0 ∈ 𝔄^(2t)` (`N = A^(2t)`), and `𝔄^(2s)` is non-principal, then `¬ (gcd M t ∣ s)`. -/
theorem order_dvd_of_nonprincipal {a A M t s : ℕ}
    (hAa : A ∣ a) (hA : 1 ≤ A) (hM : 0 < M) (ht : 0 < t) (hs : 1 ≤ s)
    {ρ ψ0 : QuadElt} {CM Ct Cs : ℤ}
    (hCM_poly : (A : ℤ) ^ (2 * M) ∣ polyA a CM) (hCM_congr : (A : ℤ) ∣ CM - root0 a)
    (hρ_norm : QuadElt.norm (rOf a) (sOf a) ρ = (A : ℤ) ^ (2 * M))
    (hρ_mem : (A : ℤ) ^ (2 * M) ∣ phi CM ρ)
    (hCt_poly : (A : ℤ) ^ (2 * t) ∣ polyA a Ct) (hCt_congr : (A : ℤ) ∣ Ct - root0 a)
    (hψ0_norm : QuadElt.norm (rOf a) (sOf a) ψ0 = (A : ℤ) ^ (2 * t))
    (hψ0_mem : (A : ℤ) ^ (2 * t) ∣ phi Ct ψ0)
    (hCs_poly : (A : ℤ) ^ (2 * s) ∣ polyA a Cs) (hCs_congr : (A : ℤ) ∣ Cs - root0 a)
    (hnp : ¬ (modIdeal a (A ^ (2 * s)) (pow_pos (by omega : 0 < A) (2 * s)) Cs
      (by exact_mod_cast hCs_poly)).IsPrincipal) :
    ¬ (Nat.gcd M t ∣ s) := by
  intro hdvd
  obtain ⟨x, y, hx1, hbez⟩ := exists_nat_bezout hM ht hs hdvd
  have hA0 : (A : ℤ) ≠ 0 := by omega
  obtain ⟨C, hC_poly, hC_congr⟩ := hensel_lift hAa (2 * (x * M))
  have hle_M : 2 * M ≤ 2 * (x * M) := by
    have : M ≤ x * M := Nat.le_mul_of_pos_left M (by omega)
    omega
  have hle_yt : 2 * (y * t) ≤ 2 * (x * M) := by omega
  have hle_s : 2 * s ≤ 2 * (x * M) := by omega
  -- Transfer ρ to C and raise to x.
  have hC_CM : (A : ℤ) ^ (2 * M) ∣ C - CM :=
    hensel_unique hAa (dvd_trans (pow_dvd_pow (A : ℤ) hle_M) hC_poly) hCM_poly hC_congr hCM_congr
  have hρ_C : (A : ℤ) ^ (2 * M) ∣ phi C ρ := (dvd_phi_iff_of_congr hC_CM ρ).mpr hρ_mem
  have hρx : (A : ℤ) ^ (2 * (x * M)) ∣ phi C (powElt (rOf a) (sOf a) ρ x) := by
    have hpoly_x : ((A : ℤ) ^ (2 * M)) ^ x ∣ polyA a C := by
      rw [← pow_mul, show 2 * M * x = 2 * (x * M) by ring]; exact hC_poly
    rw [show 2 * (x * M) = 2 * M * x by ring, pow_mul]
    exact dvd_phi_pow_of_dvd x hpoly_x hρ_C
  -- Transfer conj(ψ0) to conjRoot C and raise to y.
  have hψy : (A : ℤ) ^ (2 * (y * t))
      ∣ phi (conjRoot a C) (powElt (rOf a) (sOf a) (QuadElt.conj (rOf a) ψ0) y) := by
    cases y with
    | zero => rw [Nat.zero_mul, Nat.mul_zero, pow_zero]; exact one_dvd _
    | succ y' =>
      have hle_t : 2 * t ≤ 2 * (x * M) := by
        have : t ≤ (y' + 1) * t := Nat.le_mul_of_pos_left t (by omega)
        omega
      have hC_Ct : (A : ℤ) ^ (2 * t) ∣ C - Ct :=
        hensel_unique hAa (dvd_trans (pow_dvd_pow (A : ℤ) hle_t) hC_poly)
          hCt_poly hC_congr hCt_congr
      have hψ0_C : (A : ℤ) ^ (2 * t) ∣ phi (conjRoot a C) (QuadElt.conj (rOf a) ψ0) := by
        rw [phi_conj, show rOf a - conjRoot a C = C by dsimp [conjRoot]; ring]
        exact (dvd_phi_iff_of_congr hC_Ct ψ0).mpr hψ0_mem
      have hpoly_y : ((A : ℤ) ^ (2 * t)) ^ (y' + 1) ∣ polyA a (conjRoot a C) := by
        rw [polyA_conjRoot, ← pow_mul, show 2 * t * (y' + 1) = 2 * ((y' + 1) * t) by ring]
        exact dvd_trans (pow_dvd_pow (A : ℤ) hle_yt) hC_poly
      rw [show 2 * ((y' + 1) * t) = 2 * t * (y' + 1) by ring, pow_mul]
      exact dvd_phi_pow_of_dvd (y' + 1) hpoly_y hψ0_C
  -- Divide A^(2*y*t) out of W = ρ^x * conj(ψ0)^y.
  set W := QuadElt.mul (rOf a) (sOf a)
    (powElt (rOf a) (sOf a) ρ x) (powElt (rOf a) (sOf a) (QuadElt.conj (rOf a) ψ0) y)
  have hW_pos : (A : ℤ) ^ (2 * (x * M)) ∣ phi C W := dvd_phi_mul_left hC_poly hρx _
  have hW_pos_yt : (A : ℤ) ^ (2 * (y * t)) ∣ phi C W :=
    dvd_trans (pow_dvd_pow (A : ℤ) hle_yt) hW_pos
  have hW_neg_yt : (A : ℤ) ^ (2 * (y * t)) ∣ phi (conjRoot a C) W := by
    have hpoly_yt : (A : ℤ) ^ (2 * (y * t)) ∣ polyA a (conjRoot a C) := by
      rw [polyA_conjRoot]; exact dvd_trans (pow_dvd_pow (A : ℤ) hle_yt) hC_poly
    exact dvd_phi_mul_right hpoly_yt _ hψy
  obtain ⟨η, hη⟩ := dvd_of_phi_both hW_pos_yt hW_neg_yt
    (isCoprime_pow_polyDerivA hAa hC_congr (2 * (y * t)))
  -- N(η) = A^(2s) and A^(2s) ∣ phi C η ⟹ modIdeal Cs is principal, contradiction.
  have hη_norm : QuadElt.norm (rOf a) (sOf a) η = (A : ℤ) ^ (2 * s) := by
    have h1 := congrArg (QuadElt.norm (rOf a) (sOf a)) hη
    dsimp only [W] at h1
    rw [QuadElt.norm_mul, norm_powElt, norm_powElt, QuadElt.norm_conj,
        hρ_norm, hψ0_norm, QuadElt.norm_smul] at h1
    have h2 : ((A : ℤ) ^ (2 * (y * t))) ^ 2 * QuadElt.norm (rOf a) (sOf a) η
        = ((A : ℤ) ^ (2 * (y * t))) ^ 2 * (A : ℤ) ^ (2 * s) := by
      have hp : ((A : ℤ) ^ (2 * M)) ^ x * ((A : ℤ) ^ (2 * t)) ^ y
          = ((A : ℤ) ^ (2 * (y * t))) ^ 2 * (A : ℤ) ^ (2 * s) := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1; linear_combination 2 * hbez
      linear_combination -h1 + hp
    exact mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero _ hA0)) h2
  have hη_phi : (A : ℤ) ^ (2 * s) ∣ phi C η := by
    have hexp : (A : ℤ) ^ (2 * (x * M)) = (A : ℤ) ^ (2 * (y * t)) * (A : ℤ) ^ (2 * s) := by
      rw [← pow_add]; congr 1; omega
    rw [hη, hexp] at hW_pos
    exact dvd_phi_cancel_smul (pow_ne_zero _ hA0) hW_pos
  have hC_poly_s : ((A ^ (2 * s) : ℕ) : ℤ) ∣ polyA a C := by
    push_cast; exact dvd_trans (pow_dvd_pow (A : ℤ) hle_s) hC_poly
  have hcop_s : IsCoprime ((A ^ (2 * s) : ℕ) : ℤ) (polyDerivA a C) := by
    push_cast; exact isCoprime_pow_polyDerivA hAa hC_congr (2 * s)
  have hprin_C := isPrincipal_of_mem_and_norm (a := a) (N := A ^ (2 * s))
    (pow_pos (by omega : 0 < A) (2 * s)) hC_poly_s hcop_s
    (by push_cast; exact hη_phi) (by push_cast; exact hη_norm)
  have hC_Cs : ((A ^ (2 * s) : ℕ) : ℤ) ∣ C - Cs := by
    push_cast
    exact hensel_unique hAa (dvd_trans (pow_dvd_pow (A : ℤ) hle_s) hC_poly)
      hCs_poly hC_congr hCs_congr
  exact hnp ((isPrincipal_modIdeal_iff_of_congr _ _ _ hC_Cs).mp hprin_C)

/-- Rule A kill (core): even order `t = 2 * s` with `𝔄^(2s)` non-principal kills any odd `M`. -/
theorem ruleA_kill_core {a k A B s : ℕ} (ha : 3 ≤ a)
    (hAB : a = A * B) (hcopAB : Nat.Coprime A B) (hA : 1 ≤ A) (hs : 1 ≤ s)
    {γ : QuadElt} {CA CB Ct Cs : ℤ}
    (hN : QuadElt.norm (rOf a) (sOf a) γ = ((a : ℤ) - 1) * (a : ℤ) ^ (2 * k + 1))
    (hbeta : ∃ β, QuadElt.mul (rOf a) (sOf a) γ (QuadElt.conj (rOf a) (gamma1 a))
      = QuadElt.smul ((a : ℤ) - 1) β)
    (hCA_poly : (A : ℤ) ^ (2 * k + 1) ∣ polyA a CA) (hCA_congr : (A : ℤ) ∣ CA - root0 a)
    (hCB_poly : (B : ℤ) ^ (2 * k + 1) ∣ polyA a CB) (hCB_congr : (B : ℤ) ∣ CB - root0 a)
    (hA_mem : (A : ℤ) ^ (2 * k + 1) ∣ phi CA γ)
    (hB_mem : (B : ℤ) ^ (2 * k + 1) ∣ phi (conjRoot a CB) γ)
    {ψ0 : QuadElt}
    (hCt_poly : (A : ℤ) ^ (2 * (2 * s)) ∣ polyA a Ct) (hCt_congr : (A : ℤ) ∣ Ct - root0 a)
    (hψ0_norm : QuadElt.norm (rOf a) (sOf a) ψ0 = (A : ℤ) ^ (2 * (2 * s)))
    (hψ0_mem : (A : ℤ) ^ (2 * (2 * s)) ∣ phi Ct ψ0)
    (hCs_poly : (A : ℤ) ^ (2 * s) ∣ polyA a Cs) (hCs_congr : (A : ℤ) ∣ Cs - root0 a)
    (hnp : ¬ (modIdeal a (A ^ (2 * s)) (pow_pos (by omega : 0 < A) (2 * s)) Cs
      (by exact_mod_cast hCs_poly)).IsPrincipal) :
    False := by
  have hAa : A ∣ a := ⟨B, hAB⟩
  have hBa : B ∣ a := ⟨A, by rw [hAB, Nat.mul_comm]⟩
  obtain ⟨CA', hCA'_poly, hCA'_congr⟩ := hensel_lift hAa (2 * (2 * k + 1))
  obtain ⟨CB', hCB'_poly, hCB'_congr⟩ := hensel_lift hBa (2 * k + 2)
  have hCA'_CA : (A : ℤ) ^ (2 * k + 1) ∣ CA' - CA :=
    hensel_unique hAa (dvd_trans (pow_dvd_pow (A : ℤ) (by omega)) hCA'_poly)
      hCA_poly hCA'_congr hCA_congr
  have hCB'_CB : (B : ℤ) ^ (2 * k + 1) ∣ CB' - CB :=
    hensel_unique hBa (dvd_trans (pow_dvd_pow (B : ℤ) (by omega)) hCB'_poly)
      hCB_poly hCB'_congr hCB_congr
  have hA' : (A : ℤ) ^ (2 * k + 1) ∣ phi CA' γ := (dvd_phi_iff_of_congr hCA'_CA γ).mpr hA_mem
  have hB' : (B : ℤ) ^ (2 * k + 1) ∣ phi (conjRoot a CB') γ := by
    have hbar : (B : ℤ) ^ (2 * k + 1) ∣ conjRoot a CB' - conjRoot a CB := by
      have heq : conjRoot a CB' - conjRoot a CB = -(CB' - CB) := by dsimp [conjRoot]; ring
      rw [heq]; exact dvd_neg.mpr hCB'_CB
    exact (dvd_phi_iff_of_congr hbar γ).mpr hB_mem
  obtain ⟨ρ, hρ_norm, hρ_mem⟩ :=
    exists_rho_of_split ha hAB hcopAB hN hbeta hCA'_poly hCA'_congr hCB'_poly hCB'_congr hA' hB'
  have hndvd := order_dvd_of_nonprincipal (t := 2 * s) hAa hA (by omega) (by omega) hs
    hCA'_poly hCA'_congr hρ_norm hρ_mem hCt_poly hCt_congr hψ0_norm hψ0_mem
    hCs_poly hCs_congr hnp
  apply hndvd
  have hodd_gcd : Nat.Coprime (Nat.gcd (2 * k + 1) (2 * s)) 2 := by
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
    intro h2
    have h2M : 2 ∣ 2 * k + 1 := dvd_trans h2 (Nat.gcd_dvd_left _ _)
    omega
  exact hodd_gcd.dvd_of_dvd_mul_left (Nat.gcd_dvd_right (2 * k + 1) (2 * s))

/-- Rule A kill (`A+`, `B-` orientation on `γ_u`). -/
theorem ruleA_kill_pos {a b k A B s : ℕ} (ha : 3 ≤ a)
    (hAB : a = A * B) (hcopAB : Nat.Coprime A B) (hA : 1 ≤ A) (hs : 1 ≤ s)
    (hsol : ((a : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * a + 1)
        = 4 * (a : ℤ) ^ (2 * k + 1))
    {CA CB Ct Cs : ℤ}
    (hCA_poly : (A : ℤ) ^ (2 * k + 1) ∣ polyA a CA) (hCA_congr : (A : ℤ) ∣ CA - root0 a)
    (hCB_poly : (B : ℤ) ^ (2 * k + 1) ∣ polyA a CB) (hCB_congr : (B : ℤ) ∣ CB - root0 a)
    (hA_mem : (A : ℤ) ^ (2 * k + 1) ∣ phi CA (gammaElt a b))
    (hB_mem : (B : ℤ) ^ (2 * k + 1) ∣ phi (conjRoot a CB) (gammaElt a b))
    {ψ0 : QuadElt}
    (hCt_poly : (A : ℤ) ^ (2 * (2 * s)) ∣ polyA a Ct) (hCt_congr : (A : ℤ) ∣ Ct - root0 a)
    (hψ0_norm : QuadElt.norm (rOf a) (sOf a) ψ0 = (A : ℤ) ^ (2 * (2 * s)))
    (hψ0_mem : (A : ℤ) ^ (2 * (2 * s)) ∣ phi Ct ψ0)
    (hCs_poly : (A : ℤ) ^ (2 * s) ∣ polyA a Cs) (hCs_congr : (A : ℤ) ∣ Cs - root0 a)
    (hnp : ¬ (modIdeal a (A ^ (2 * s)) (pow_pos (by omega : 0 < A) (2 * s)) Cs
      (by exact_mod_cast hCs_poly)).IsPrincipal) :
    False :=
  ruleA_kill_core ha hAB hcopAB hA hs (norm_gammaElt hsol)
    ⟨betaMinus a b, (gamma_identities a b).2.2.2.2.1⟩
    hCA_poly hCA_congr hCB_poly hCB_congr hA_mem hB_mem
    hCt_poly hCt_congr hψ0_norm hψ0_mem hCs_poly hCs_congr hnp

/-- Rule A kill (`A-`, `B+` orientation on `γ_u`, reusing the exact same certificate). -/
theorem ruleA_kill_neg {a b k A B s : ℕ} (ha : 3 ≤ a)
    (hAB : a = A * B) (hcopAB : Nat.Coprime A B) (hA : 1 ≤ A) (hs : 1 ≤ s)
    (hsol : ((a : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * a + 1)
        = 4 * (a : ℤ) ^ (2 * k + 1))
    {CA CB Ct Cs : ℤ}
    (hCA_poly : (A : ℤ) ^ (2 * k + 1) ∣ polyA a CA) (hCA_congr : (A : ℤ) ∣ CA - root0 a)
    (hCB_poly : (B : ℤ) ^ (2 * k + 1) ∣ polyA a CB) (hCB_congr : (B : ℤ) ∣ CB - root0 a)
    (hA_mem : (A : ℤ) ^ (2 * k + 1) ∣ phi (conjRoot a CA) (gammaElt a b))
    (hB_mem : (B : ℤ) ^ (2 * k + 1) ∣ phi CB (gammaElt a b))
    {ψ0 : QuadElt}
    (hCt_poly : (A : ℤ) ^ (2 * (2 * s)) ∣ polyA a Ct) (hCt_congr : (A : ℤ) ∣ Ct - root0 a)
    (hψ0_norm : QuadElt.norm (rOf a) (sOf a) ψ0 = (A : ℤ) ^ (2 * (2 * s)))
    (hψ0_mem : (A : ℤ) ^ (2 * (2 * s)) ∣ phi Ct ψ0)
    (hCs_poly : (A : ℤ) ^ (2 * s) ∣ polyA a Cs) (hCs_congr : (A : ℤ) ∣ Cs - root0 a)
    (hnp : ¬ (modIdeal a (A ^ (2 * s)) (pow_pos (by omega : 0 < A) (2 * s)) Cs
      (by exact_mod_cast hCs_poly)).IsPrincipal) :
    False := by
  have hN : QuadElt.norm (rOf a) (sOf a) (QuadElt.conj (rOf a) (gammaElt a b))
      = ((a : ℤ) - 1) * (a : ℤ) ^ (2 * k + 1) := by
    rw [QuadElt.norm_conj]; exact norm_gammaElt hsol
  have hA' : (A : ℤ) ^ (2 * k + 1) ∣ phi CA (QuadElt.conj (rOf a) (gammaElt a b)) := by
    rw [phi_conj]; exact hA_mem
  have hB' : (B : ℤ) ^ (2 * k + 1)
      ∣ phi (conjRoot a CB) (QuadElt.conj (rOf a) (gammaElt a b)) := by
    rw [phi_conj, show rOf a - conjRoot a CB = CB by dsimp [conjRoot]; ring]; exact hB_mem
  exact ruleA_kill_core ha hAB hcopAB hA hs hN (mul_conj_gamma1_of_conj a b)
    hCA_poly hCA_congr hCB_poly hCB_congr hA' hB'
    hCt_poly hCt_congr hψ0_norm hψ0_mem hCs_poly hCs_congr hnp

/-- Rule B Step 1 (no `padicValNat`): if `q` is prime, `q^e ∣ t`, `t = q * s`,
    and `𝔄^(2s)` is non-principal, then `q^e ∣ M`. -/
theorem order_prime_pow_dvd {a A M t q e s : ℕ}
    (hAa : A ∣ a) (hA : 1 ≤ A) (hM : 0 < M) (hs : 1 ≤ s)
    (hq : Nat.Prime q) (htq : t = q * s) (hqe : q ^ e ∣ t)
    {ρ ψ0 : QuadElt} {CM Ct Cs : ℤ}
    (hCM_poly : (A : ℤ) ^ (2 * M) ∣ polyA a CM) (hCM_congr : (A : ℤ) ∣ CM - root0 a)
    (hρ_norm : QuadElt.norm (rOf a) (sOf a) ρ = (A : ℤ) ^ (2 * M))
    (hρ_mem : (A : ℤ) ^ (2 * M) ∣ phi CM ρ)
    (hCt_poly : (A : ℤ) ^ (2 * t) ∣ polyA a Ct) (hCt_congr : (A : ℤ) ∣ Ct - root0 a)
    (hψ0_norm : QuadElt.norm (rOf a) (sOf a) ψ0 = (A : ℤ) ^ (2 * t))
    (hψ0_mem : (A : ℤ) ^ (2 * t) ∣ phi Ct ψ0)
    (hCs_poly : (A : ℤ) ^ (2 * s) ∣ polyA a Cs) (hCs_congr : (A : ℤ) ∣ Cs - root0 a)
    (hnp : ¬ (modIdeal a (A ^ (2 * s)) (pow_pos (by omega : 0 < A) (2 * s)) Cs
      (by exact_mod_cast hCs_poly)).IsPrincipal) :
    q ^ e ∣ M := by
  have ht_pos : 0 < t := by
    rw [htq]; exact Nat.mul_pos hq.pos (by omega)
  have hndvd := order_dvd_of_nonprincipal hAa hA hM ht_pos hs
    hCM_poly hCM_congr hρ_norm hρ_mem hCt_poly hCt_congr hψ0_norm hψ0_mem
    hCs_poly hCs_congr hnp
  set g := Nat.gcd M t
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_right M t
  have hnot_qu : ¬ (q ∣ u) := by
    intro ⟨u', hu'⟩
    apply hndvd
    refine ⟨u', ?_⟩
    have hq0 : q ≠ 0 := hq.ne_zero
    have heq : q * s = q * (g * u') := by
      calc q * s = t := htq.symm
        _ = g * u := hu
        _ = g * (q * u') := by rw [hu']
        _ = q * (g * u') := by ring
    exact Nat.eq_of_mul_eq_mul_left hq.pos heq
  have hcop : Nat.Coprime (q ^ e) u := (hq.coprime_iff_not_dvd.mpr hnot_qu).pow_left e
  rw [hu] at hqe
  exact dvd_trans (hcop.dvd_of_dvd_mul_right hqe) (Nat.gcd_dvd_left M t)

/-! ## 10. Master Theorem 3: Rule B Collapse & Valuation Kill -/

/-- Rule B collapse (core): once odd `t = 2*t0 + 1` divides `M = t * (2*ℓ + 1)`,
    explicit `Ψ, Φ` satisfy `γ = ζ · Ψ · Φ^ℓ` with `N(ζ) = 1`. -/
theorem ruleB_collapse_core {a k A B t0 ℓ : ℕ} (ha : 3 ≤ a)
    (hAB : a = A * B) (hcopAB : Nat.Coprime A B)
    (hM_eq : 2 * k + 1 = (2 * t0 + 1) * (2 * ℓ + 1))
    {γ ψ0 Ψ Φ : QuadElt} {CA0 CB0 Ct : ℤ}
    (hN : QuadElt.norm (rOf a) (sOf a) γ = ((a : ℤ) - 1) * (a : ℤ) ^ (2 * k + 1))
    (hbeta : ∃ β, QuadElt.mul (rOf a) (sOf a) γ (QuadElt.conj (rOf a) (gamma1 a))
      = QuadElt.smul ((a : ℤ) - 1) β)
    (hCA0_poly : (A : ℤ) ^ (2 * k + 1) ∣ polyA a CA0) (hCA0_congr : (A : ℤ) ∣ CA0 - root0 a)
    (hCB0_poly : (B : ℤ) ^ (2 * k + 1) ∣ polyA a CB0) (hCB0_congr : (B : ℤ) ∣ CB0 - root0 a)
    (hA_mem : (A : ℤ) ^ (2 * k + 1) ∣ phi CA0 γ)
    (hB_mem : (B : ℤ) ^ (2 * k + 1) ∣ phi (conjRoot a CB0) γ)
    (hCt_poly : (A : ℤ) ^ (2 * (2 * t0 + 1)) ∣ polyA a Ct)
    (hCt_congr : (A : ℤ) ∣ Ct - root0 a)
    (hψ0_norm : QuadElt.norm (rOf a) (sOf a) ψ0 = (A : ℤ) ^ (2 * (2 * t0 + 1)))
    (hψ0_mem : (A : ℤ) ^ (2 * (2 * t0 + 1)) ∣ phi Ct ψ0)
    (hΨ_eq : QuadElt.smul ((A : ℤ) ^ (2 * t0 + 1)) Ψ
      = QuadElt.mul (rOf a) (sOf a)
          (QuadElt.mul (rOf a) (sOf a) ψ0 (QuadElt.conj (rOf a) (gamma1 a)))
          (powElt (rOf a) (sOf a) (alphaElt a) t0))
    (hΦ_eq : QuadElt.smul ((A : ℤ) ^ (2 * (2 * t0 + 1))) Φ
      = QuadElt.mul (rOf a) (sOf a)
          (QuadElt.mul (rOf a) (sOf a) ψ0 ψ0)
          (powElt (rOf a) (sOf a) (alphaElt a) (2 * t0 + 1))) :
    ∃ ζ : QuadElt, QuadElt.norm (rOf a) (sOf a) ζ = 1 ∧
      γ = QuadElt.mul (rOf a) (sOf a) ζ
        (QuadElt.mul (rOf a) (sOf a) Ψ (powElt (rOf a) (sOf a) Φ ℓ)) := by
  set t := 2 * t0 + 1
  have ht1 : 1 ≤ t := by omega
  have hM_split : 2 * t * ℓ + t = 2 * k + 1 := by
    dsimp only [t] at hM_eq ⊢; linear_combination -hM_eq
  have hAa : A ∣ a := ⟨B, hAB⟩
  have hBa : B ∣ a := ⟨A, by rw [hAB, Nat.mul_comm]⟩
  have ha0 : (a : ℤ) ≠ 0 := by omega
  have ha10 : (a : ℤ) - 1 ≠ 0 := by omega
  have hA0 : (A : ℤ) ≠ 0 := by
    intro h0; have : A = 0 := by exact_mod_cast h0
    rw [this, Nat.zero_mul] at hAB; omega
  have hB0 : (B : ℤ) ≠ 0 := by
    intro h0; have : B = 0 := by exact_mod_cast h0
    rw [this, Nat.mul_zero] at hAB; omega
  have haZ : (a : ℤ) = (A : ℤ) * (B : ℤ) := by exact_mod_cast hAB
  have hcopAB_Z : IsCoprime (A : ℤ) (B : ℤ) := hcopAB.isCoprime
  -- Step 1: High-precision Hensel lifts CA and CB.
  obtain ⟨CA, hCA_poly, hCA_congr⟩ := hensel_lift hAa (4 * t + (2 * k + 1))
  obtain ⟨CB, hCB_poly, hCB_congr⟩ := hensel_lift hBa (2 * t + (2 * k + 1))
  have hγ_A : (A : ℤ) ^ (2 * k + 1) ∣ phi CA γ := by
    have h := hensel_unique hAa (dvd_trans (pow_dvd_pow (A : ℤ) (by omega)) hCA_poly)
      hCA0_poly hCA_congr hCA0_congr
    exact (dvd_phi_iff_of_congr h γ).mpr hA_mem
  have hγ_B : (B : ℤ) ^ (2 * k + 1) ∣ phi (conjRoot a CB) γ := by
    have h := hensel_unique hBa (dvd_trans (pow_dvd_pow (B : ℤ) (by omega)) hCB_poly)
      hCB0_poly hCB_congr hCB0_congr
    have hbar : (B : ℤ) ^ (2 * k + 1) ∣ conjRoot a CB - conjRoot a CB0 := by
      have heq : conjRoot a CB - conjRoot a CB0 = -(CB - CB0) := by dsimp [conjRoot]; ring
      rw [heq]; exact dvd_neg.mpr h
    exact (dvd_phi_iff_of_congr hbar γ).mpr hB_mem
  have hψ0_CA : (A : ℤ) ^ (2 * t) ∣ phi CA ψ0 := by
    have h := hensel_unique hAa (dvd_trans (pow_dvd_pow (A : ℤ) (by omega)) hCA_poly)
      hCt_poly hCA_congr hCt_congr
    exact (dvd_phi_iff_of_congr h ψ0).mpr hψ0_mem
  -- Step 2: Norms and φ-divisibilities of Φ and Ψ.
  have hΦ_norm : QuadElt.norm (rOf a) (sOf a) Φ = (a : ℤ) ^ (2 * t) := by
    have h1 := congrArg (QuadElt.norm (rOf a) (sOf a)) hΦ_eq
    rw [QuadElt.norm_smul, QuadElt.norm_mul, QuadElt.norm_mul, norm_powElt,
        hψ0_norm, norm_alphaElt] at h1
    have h2 : ((A : ℤ) ^ (2 * t)) ^ 2 * QuadElt.norm (rOf a) (sOf a) Φ
        = ((A : ℤ) ^ (2 * t)) ^ 2 * (a : ℤ) ^ (2 * t) := by
      have hp : (A : ℤ) ^ (2 * t) * (A : ℤ) ^ (2 * t) * ((a : ℤ) ^ 2) ^ t
          = ((A : ℤ) ^ (2 * t)) ^ 2 * (a : ℤ) ^ (2 * t) := by
        rw [← pow_mul]; ring
      linear_combination h1 + hp
    exact mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero _ hA0)) h2
  have hΨ_norm : QuadElt.norm (rOf a) (sOf a) Ψ = ((a : ℤ) - 1) * (a : ℤ) ^ t := by
    have h1 := congrArg (QuadElt.norm (rOf a) (sOf a)) hΨ_eq
    rw [QuadElt.norm_smul, QuadElt.norm_mul, QuadElt.norm_mul, QuadElt.norm_conj,
        norm_powElt, hψ0_norm, (gamma_identities a 0).1, norm_alphaElt] at h1
    have h2 : ((A : ℤ) ^ t) ^ 2 * QuadElt.norm (rOf a) (sOf a) Ψ
        = ((A : ℤ) ^ t) ^ 2 * (((a : ℤ) - 1) * (a : ℤ) ^ t) := by
      have hpA : (A : ℤ) ^ (2 * t) = ((A : ℤ) ^ t) ^ 2 := by rw [← pow_mul, mul_comm]
      have hpa : (a : ℤ) * ((a : ℤ) ^ 2) ^ t0 = (a : ℤ) ^ t := by
        rw [← pow_mul, show t = 2 * t0 + 1 by rfl, pow_succ, mul_comm]
      linear_combination h1 + (((a : ℤ) - 1) * (a : ℤ) * ((a : ℤ) ^ 2) ^ t0) * hpA
        + (((A : ℤ) ^ t) ^ 2 * ((a : ℤ) - 1)) * hpa
    exact mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero _ hA0)) h2
  have hΦ_A : (A : ℤ) ^ (2 * t) ∣ phi CA Φ := by
    have hpoly4t : (A : ℤ) ^ (2 * t) * (A : ℤ) ^ (2 * t) ∣ polyA a CA := by
      rw [← pow_add]
      exact dvd_trans (pow_dvd_pow (A : ℤ) (by omega : 2 * t + 2 * t ≤ 4 * t + (2 * k + 1))) hCA_poly
    have hψ2 : (A : ℤ) ^ (2 * t) * (A : ℤ) ^ (2 * t)
        ∣ phi CA (QuadElt.mul (rOf a) (sOf a) ψ0 ψ0) :=
      dvd_phi_mul_of_dvd hpoly4t hψ0_CA hψ0_CA
    have h1 : (A : ℤ) ^ (2 * t) * (A : ℤ) ^ (2 * t)
        ∣ phi CA (QuadElt.smul ((A : ℤ) ^ (2 * t)) Φ) := by
      rw [hΦ_eq]; exact dvd_phi_mul_left hpoly4t hψ2 _
    exact dvd_phi_cancel_smul (pow_ne_zero _ hA0) h1
  have hB2_alpha : (B : ℤ) ^ 2 ∣ phi (conjRoot a CB) (alphaElt a) :=
    dvd_phi_conj_alphaElt_of_sq hBa
      (dvd_trans (pow_dvd_pow (B : ℤ) (by omega : 2 ≤ 2 * t + (2 * k + 1))) hCB_poly) hCB_congr
  have hΦ_B : (B : ℤ) ^ (2 * t) ∣ phi (conjRoot a CB) Φ := by
    have hpolyB2t : ((B : ℤ) ^ 2) ^ t ∣ polyA a (conjRoot a CB) := by
      rw [polyA_conjRoot, ← pow_mul]
      exact dvd_trans (pow_dvd_pow (B : ℤ) (by omega : 2 * t ≤ 2 * t + (2 * k + 1))) hCB_poly
    have hαt : (B : ℤ) ^ (2 * t)
        ∣ phi (conjRoot a CB) (powElt (rOf a) (sOf a) (alphaElt a) t) := by
      rw [pow_mul]; exact dvd_phi_pow_of_dvd t hpolyB2t hB2_alpha
    have h1 : (B : ℤ) ^ (2 * t) ∣ phi (conjRoot a CB) (QuadElt.smul ((A : ℤ) ^ (2 * t)) Φ) := by
      rw [hΦ_eq]
      exact dvd_phi_mul_right (by rwa [← pow_mul] at hpolyB2t) _ hαt
    rw [phi_smul] at h1
    exact dvd_of_isCoprime_mul_left (hcopAB_Z.symm.pow_left.pow_right) h1
  have hΨ_A : (A : ℤ) ^ t ∣ phi CA Ψ := by
    have hpoly2t : (A : ℤ) ^ (2 * t) ∣ polyA a CA :=
      dvd_trans (pow_dvd_pow (A : ℤ) (by omega : 2 * t ≤ 4 * t + (2 * k + 1))) hCA_poly
    have h1 : (A : ℤ) ^ t * (A : ℤ) ^ t ∣ phi CA (QuadElt.smul ((A : ℤ) ^ t) Ψ) := by
      rw [hΨ_eq, ← pow_add, show t + t = 2 * t by omega]
      exact dvd_phi_mul_left hpoly2t (dvd_phi_mul_left hpoly2t hψ0_CA _) _
    exact dvd_phi_cancel_smul (pow_ne_zero _ hA0) h1
  have hΨ_B : (B : ℤ) ^ t ∣ phi (conjRoot a CB) Ψ := by
    have hpolyB2t0 : ((B : ℤ) ^ 2) ^ t0 ∣ polyA a (conjRoot a CB) := by
      rw [polyA_conjRoot, ← pow_mul]
      exact dvd_trans (pow_dvd_pow (B : ℤ) (by omega : 2 * t0 ≤ 2 * t + (2 * k + 1))) hCB_poly
    have hαt0 : (B : ℤ) ^ (2 * t0)
        ∣ phi (conjRoot a CB) (powElt (rOf a) (sOf a) (alphaElt a) t0) := by
      rw [pow_mul]; exact dvd_phi_pow_of_dvd t0 hpolyB2t0 hB2_alpha
    have hpolyBt : (B : ℤ) * (B : ℤ) ^ (2 * t0) ∣ polyA a (conjRoot a CB) := by
      rw [polyA_conjRoot, show (B : ℤ) * (B : ℤ) ^ (2 * t0) = (B : ℤ) ^ t by
        rw [show t = 2 * t0 + 1 by rfl, pow_succ, mul_comm]]
      exact dvd_trans (pow_dvd_pow (B : ℤ) (by omega : t ≤ 2 * t + (2 * k + 1))) hCB_poly
    have hprod : (B : ℤ) ^ t
        ∣ phi (conjRoot a CB)
            (QuadElt.mul (rOf a) (sOf a) (QuadElt.conj (rOf a) (gamma1 a))
              (powElt (rOf a) (sOf a) (alphaElt a) t0)) := by
      rw [show t = 2 * t0 + 1 by rfl, pow_succ, mul_comm]
      exact dvd_phi_mul_of_dvd hpolyBt (dvd_phi_conj_gamma1_of_dvd hBa hCB_congr) hαt0
    have h1 : (B : ℤ) ^ t ∣ phi (conjRoot a CB) (QuadElt.smul ((A : ℤ) ^ t) Ψ) := by
      rw [hΨ_eq, QuadElt.mul_assoc]
      have hpolyBt' : (B : ℤ) ^ t ∣ polyA a (conjRoot a CB) := by
        rw [show t = 2 * t0 + 1 by rfl, pow_succ, mul_comm]; exact hpolyBt
      exact dvd_phi_mul_right hpolyBt' ψ0 hprod
    rw [phi_smul] at h1
    exact dvd_of_isCoprime_mul_left (hcopAB_Z.symm.pow_left.pow_right) h1
  -- Step 3: a^(2tℓ) divides γ * conj(Φ)^ℓ, giving η with N(η) = (a-1)*a^t.
  set P := QuadElt.mul (rOf a) (sOf a) γ (powElt (rOf a) (sOf a) (QuadElt.conj (rOf a) Φ) ℓ)
  have hle_2tℓ : 2 * t * ℓ ≤ 2 * k + 1 := by omega
  have hP_A : ∃ wA, P = QuadElt.smul ((A : ℤ) ^ (2 * t * ℓ)) wA := by
    have h1 : (A : ℤ) ^ (2 * t * ℓ) ∣ phi CA P :=
      dvd_trans (pow_dvd_pow (A : ℤ) hle_2tℓ)
        (dvd_phi_mul_left (dvd_trans (pow_dvd_pow (A : ℤ) (by omega)) hCA_poly) hγ_A _)
    have hpoly_bar : ((A : ℤ) ^ (2 * t)) ^ ℓ ∣ polyA a (conjRoot a CA) := by
      rw [polyA_conjRoot, ← pow_mul]
      exact dvd_trans (pow_dvd_pow (A : ℤ) (by omega)) hCA_poly
    have hΦbar : (A : ℤ) ^ (2 * t) ∣ phi (conjRoot a CA) (QuadElt.conj (rOf a) Φ) := by
      rw [phi_conj, show rOf a - conjRoot a CA = CA by dsimp [conjRoot]; ring]; exact hΦ_A
    have h2 : (A : ℤ) ^ (2 * t * ℓ) ∣ phi (conjRoot a CA) P := by
      have hpow : (A : ℤ) ^ (2 * t * ℓ)
          ∣ phi (conjRoot a CA) (powElt (rOf a) (sOf a) (QuadElt.conj (rOf a) Φ) ℓ) := by
        rw [pow_mul]; exact dvd_phi_pow_of_dvd ℓ hpoly_bar hΦbar
      exact dvd_phi_mul_right (by rwa [← pow_mul] at hpoly_bar) γ hpow
    exact dvd_of_phi_both h1 h2 (isCoprime_pow_polyDerivA hAa hCA_congr (2 * t * ℓ))
  have hP_B : ∃ wB, P = QuadElt.smul ((B : ℤ) ^ (2 * t * ℓ)) wB := by
    have h1 : (B : ℤ) ^ (2 * t * ℓ) ∣ phi (conjRoot a CB) P :=
      dvd_trans (pow_dvd_pow (B : ℤ) hle_2tℓ)
        (dvd_phi_mul_left (by rw [polyA_conjRoot]; exact dvd_trans (pow_dvd_pow (B : ℤ) (by omega)) hCB_poly) hγ_B _)
    have hpoly_pos : ((B : ℤ) ^ (2 * t)) ^ ℓ ∣ polyA a CB := by
      rw [← pow_mul]; exact dvd_trans (pow_dvd_pow (B : ℤ) (by omega)) hCB_poly
    have hΦbar : (B : ℤ) ^ (2 * t) ∣ phi CB (QuadElt.conj (rOf a) Φ) := by
      rw [phi_conj]; exact hΦ_B
    have h2 : (B : ℤ) ^ (2 * t * ℓ) ∣ phi CB P := by
      have hpow : (B : ℤ) ^ (2 * t * ℓ)
          ∣ phi CB (powElt (rOf a) (sOf a) (QuadElt.conj (rOf a) Φ) ℓ) := by
        rw [pow_mul]; exact dvd_phi_pow_of_dvd ℓ hpoly_pos hΦbar
      exact dvd_phi_mul_right (by rwa [← pow_mul] at hpoly_pos) γ hpow
    exact dvd_of_phi_both h2 h1 (isCoprime_pow_polyDerivA hBa hCB_congr (2 * t * ℓ))
  obtain ⟨η, hη⟩ := smul_mul_of_isCoprime (hcopAB_Z.pow_left.pow_right) hP_A hP_B
  rw [← mul_pow, ← haZ] at hη
  have hη_norm : QuadElt.norm (rOf a) (sOf a) η = ((a : ℤ) - 1) * (a : ℤ) ^ t := by
    have h1 := congrArg (QuadElt.norm (rOf a) (sOf a)) hη
    dsimp only [P] at h1
    rw [QuadElt.norm_mul, hN, norm_powElt, QuadElt.norm_conj, hΦ_norm, QuadElt.norm_smul] at h1
    have h2 : ((a : ℤ) ^ (2 * t * ℓ)) ^ 2 * QuadElt.norm (rOf a) (sOf a) η
        = ((a : ℤ) ^ (2 * t * ℓ)) ^ 2 * (((a : ℤ) - 1) * (a : ℤ) ^ t) := by
      have hp : (a : ℤ) ^ (2 * k + 1) * ((a : ℤ) ^ (2 * t)) ^ ℓ
          = ((a : ℤ) ^ (2 * t * ℓ)) ^ 2 * (a : ℤ) ^ t := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1; omega
      linear_combination -h1 + ((a : ℤ) - 1) * hp
    exact mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero _ ha0)) h2
  have hη_A : (A : ℤ) ^ t ∣ phi CA η := by
    have h1 : (A : ℤ) ^ (2 * k + 1) ∣ phi CA P :=
      dvd_phi_mul_left (dvd_trans (pow_dvd_pow (A : ℤ) (by omega)) hCA_poly) hγ_A _
    rw [hη, haZ, mul_pow, ← hM_split, pow_add, ← smul_mul_smul] at h1
    have h2 := dvd_phi_cancel_smul (pow_ne_zero _ hA0) h1
    rw [phi_smul] at h2
    exact dvd_of_isCoprime_mul_left (hcopAB_Z.pow_left.pow_right) h2
  have hη_B : (B : ℤ) ^ t ∣ phi (conjRoot a CB) η := by
    have h1 : (B : ℤ) ^ (2 * k + 1) ∣ phi (conjRoot a CB) P :=
      dvd_phi_mul_left (by rw [polyA_conjRoot]; exact dvd_trans (pow_dvd_pow (B : ℤ) (by omega)) hCB_poly) hγ_B _
    rw [hη, haZ, mul_pow, mul_comm ((A : ℤ) ^ (2 * t * ℓ)), ← hM_split, pow_add, ← smul_mul_smul] at h1
    have h2 := dvd_phi_cancel_smul (pow_ne_zero _ hB0) h1
    rw [phi_smul] at h2
    exact dvd_of_isCoprime_mul_left (hcopAB_Z.symm.pow_left.pow_right) h2
  -- Step 4: (a - 1) * a^t divides η * conj(Ψ), yielding unit ζ and γ = ζ·Ψ·Φ^ℓ.
  set Q := QuadElt.mul (rOf a) (sOf a) η (QuadElt.conj (rOf a) Ψ)
  have hQ_A : ∃ w1, Q = QuadElt.smul ((A : ℤ) ^ t) w1 := by
    have hpolyAt : (A : ℤ) ^ t ∣ polyA a CA :=
      dvd_trans (pow_dvd_pow (A : ℤ) (by omega : t ≤ 4 * t + (2 * k + 1))) hCA_poly
    have h1 : (A : ℤ) ^ t ∣ phi CA Q := dvd_phi_mul_left hpolyAt hη_A _
    have h2 : (A : ℤ) ^ t ∣ phi (conjRoot a CA) Q := by
      have hΨbar : (A : ℤ) ^ t ∣ phi (conjRoot a CA) (QuadElt.conj (rOf a) Ψ) := by
        rw [phi_conj, show rOf a - conjRoot a CA = CA by dsimp [conjRoot]; ring]; exact hΨ_A
      exact dvd_phi_mul_right (by rwa [polyA_conjRoot]) η hΨbar
    exact dvd_of_phi_both h1 h2 (isCoprime_pow_polyDerivA hAa hCA_congr t)
  have hQ_B : ∃ w2, Q = QuadElt.smul ((B : ℤ) ^ t) w2 := by
    have hpolyBt : (B : ℤ) ^ t ∣ polyA a CB :=
      dvd_trans (pow_dvd_pow (B : ℤ) (by omega : t ≤ 2 * t + (2 * k + 1))) hCB_poly
    have h1 : (B : ℤ) ^ t ∣ phi (conjRoot a CB) Q :=
      dvd_phi_mul_left (by rwa [polyA_conjRoot]) hη_B _
    have h2 : (B : ℤ) ^ t ∣ phi CB Q := by
      have hΨbar : (B : ℤ) ^ t ∣ phi CB (QuadElt.conj (rOf a) Ψ) := by
        rw [phi_conj]; exact hΨ_B
      exact dvd_phi_mul_right hpolyBt η hΨbar
    exact dvd_of_phi_both h2 h1 (isCoprime_pow_polyDerivA hBa hCB_congr t)
  have hQ_at : ∃ w3, Q = QuadElt.smul ((a : ℤ) ^ t) w3 := by
    obtain ⟨w, hw⟩ := smul_mul_of_isCoprime (hcopAB_Z.pow_left.pow_right) hQ_A hQ_B
    rw [← mul_pow, ← haZ] at hw
    exact ⟨w, hw⟩
  have hQ_a1 : ∃ w4, Q = QuadElt.smul ((a : ℤ) - 1) w4 := by
    obtain ⟨β, hβ⟩ := hbeta
    have hη_conjg1 : ∃ β1, QuadElt.mul (rOf a) (sOf a) η (QuadElt.conj (rOf a) (gamma1 a))
        = QuadElt.smul ((a : ℤ) - 1) β1 := by
      have hmul : QuadElt.smul ((a : ℤ) ^ (2 * t * ℓ))
            (QuadElt.mul (rOf a) (sOf a) η (QuadElt.conj (rOf a) (gamma1 a)))
          = QuadElt.smul ((a : ℤ) - 1)
              (QuadElt.mul (rOf a) (sOf a) β
                (powElt (rOf a) (sOf a) (QuadElt.conj (rOf a) Φ) ℓ)) := by
        rw [← mul_smul_left, ← hη]
        dsimp only [P]
        rw [QuadElt.mul_assoc,
            mul_comm_qe (rOf a) (sOf a) (powElt (rOf a) (sOf a) (QuadElt.conj (rOf a) Φ) ℓ)
              (QuadElt.conj (rOf a) (gamma1 a)),
            ← QuadElt.mul_assoc, hβ, mul_smul_left]
      exact smul_of_isCoprime_smul (isCoprime_sub_one_of_dvd (dvd_refl a)).pow_right ⟨_, hmul⟩
    obtain ⟨β2, hβ2⟩ := mul_gamma1_dvd_of_conj hη_conjg1
    have hconjΨ := congrArg (QuadElt.conj (rOf a)) hΨ_eq
    rw [conj_smul, conj_mul_qe, conj_mul_qe, QuadElt.conj_conj] at hconjΨ
    have hmulQ : QuadElt.smul ((A : ℤ) ^ t) Q
        = QuadElt.smul ((a : ℤ) - 1)
            (QuadElt.mul (rOf a) (sOf a) β2
              (QuadElt.mul (rOf a) (sOf a) (QuadElt.conj (rOf a) ψ0)
                (QuadElt.conj (rOf a) (powElt (rOf a) (sOf a) (alphaElt a) t0)))) := by
      dsimp only [Q]
      rw [← mul_smul_right, hconjΨ,
          ← QuadElt.mul_assoc, ← QuadElt.mul_assoc,
          mul_comm_qe (rOf a) (sOf a) (QuadElt.mul (rOf a) (sOf a) η (QuadElt.conj (rOf a) ψ0))
            (gamma1 a),
          ← QuadElt.mul_assoc, mul_comm_qe (rOf a) (sOf a) (gamma1 a) η, hβ2,
          mul_smul_left, mul_smul_left, QuadElt.mul_assoc]
    exact smul_of_isCoprime_smul (isCoprime_sub_one_of_dvd hAa).pow_right ⟨_, hmulQ⟩
  obtain ⟨ζ, hζ⟩ := smul_mul_of_isCoprime
    (isCoprime_sub_one_of_dvd (dvd_refl a)).pow_right hQ_a1 hQ_at
  have hprod0 : ((a : ℤ) - 1) * (a : ℤ) ^ t ≠ 0 := mul_ne_zero ha10 (pow_ne_zero t ha0)
  have hζ_norm : QuadElt.norm (rOf a) (sOf a) ζ = 1 := by
    have h1 := congrArg (QuadElt.norm (rOf a) (sOf a)) hζ
    dsimp only [Q] at h1
    rw [QuadElt.norm_mul, hη_norm, QuadElt.norm_conj, hΨ_norm, QuadElt.norm_smul] at h1
    have h2 : (((a : ℤ) - 1) * (a : ℤ) ^ t) ^ 2 * QuadElt.norm (rOf a) (sOf a) ζ
        = (((a : ℤ) - 1) * (a : ℤ) ^ t) ^ 2 * 1 := by linear_combination -h1
    exact mul_left_cancel₀ (pow_ne_zero 2 hprod0) h2
  have hη_eq : η = QuadElt.mul (rOf a) (sOf a) ζ Ψ := by
    have h1 := congrArg (fun x => QuadElt.mul (rOf a) (sOf a) x Ψ) hζ
    dsimp only [Q] at h1
    rw [QuadElt.mul_assoc, mul_comm_qe (rOf a) (sOf a) (QuadElt.conj (rOf a) Ψ) Ψ,
        QuadElt.mul_conj, hΨ_norm,
        mul_comm_qe (rOf a) (sOf a) η ⟨((a : ℤ) - 1) * (a : ℤ) ^ t, 0⟩,
        ← smul_eq_mul, mul_smul_left] at h1
    exact smul_cancel hprod0 h1
  have hγ_eq : γ = QuadElt.mul (rOf a) (sOf a) ζ
      (QuadElt.mul (rOf a) (sOf a) Ψ (powElt (rOf a) (sOf a) Φ ℓ)) := by
    have h1 := congrArg (fun x => QuadElt.mul (rOf a) (sOf a) x
      (powElt (rOf a) (sOf a) Φ ℓ)) hη
    dsimp only [P] at h1
    rw [QuadElt.mul_assoc, powElt_conj_mul_self, hΦ_norm, ← pow_mul,
        mul_comm_qe (rOf a) (sOf a) γ ⟨(a : ℤ) ^ (2 * t * ℓ), 0⟩,
        ← smul_eq_mul, mul_smul_left, hη_eq, QuadElt.mul_assoc] at h1
    exact smul_cancel (pow_ne_zero _ ha0) h1
  exact ⟨ζ, hζ_norm, hγ_eq⟩

/-- Rule B valuation kill: if `g ≥ 2` divides both `Ψ.y` and `Φ.y`, then
    no solution with `γ = ζ·Ψ·Φ^ℓ` (`N(ζ) = 1`, `γ.y = ±1`) can exist. -/
theorem ruleB_gcd_kill {a ℓ : ℕ} (ha : 3 ≤ a) {γ Ψ Φ ζ : QuadElt} {g : ℤ}
    (hg : 2 ≤ g) (hΨy : g ∣ Ψ.y) (hΦy : g ∣ Φ.y)
    (hγy : γ.y = 1 ∨ γ.y = -1)
    (hζN : QuadElt.norm (rOf a) (sOf a) ζ = 1)
    (heq : γ = QuadElt.mul (rOf a) (sOf a) ζ
      (QuadElt.mul (rOf a) (sOf a) Ψ (powElt (rOf a) (sOf a) Φ ℓ))) :
    False := by
  have hpow_dvd : ∀ n : ℕ, g ∣ (QuadElt.mul (rOf a) (sOf a) Ψ
      (powElt (rOf a) (sOf a) Φ n)).y := by
    intro n
    induction n with
    | zero =>
      dsimp only [powElt]; rw [QuadElt.mul_one_right]; exact hΨy
    | succ n ih =>
      dsimp only [powElt]
      rw [← QuadElt.mul_assoc]
      set R := QuadElt.mul (rOf a) (sOf a) Ψ (powElt (rOf a) (sOf a) Φ n)
      obtain ⟨k1, hk1⟩ := ih
      obtain ⟨k2, hk2⟩ := hΦy
      refine ⟨R.x * k2 + k1 * Φ.x + rOf a * k1 * Φ.y, ?_⟩
      dsimp [QuadElt.mul]
      linear_combination R.x * hk2 + Φ.x * hk1 + rOf a * Φ.y * hk1
  have hgdvd : g ∣ γ.y := by
    rcases units ha ζ hζN with rfl | rfl
    · rw [QuadElt.mul_one_left] at heq
      rw [heq]; exact hpow_dvd ℓ
    · rw [QuadElt.mul_neg_one_left] at heq
      rw [heq]; dsimp only [QuadElt.neg]; exact dvd_neg.mpr (hpow_dvd ℓ)
  have hg1 : g ∣ 1 := by
    rcases hγy with h1 | hm1
    · rwa [h1] at hgdvd
    · rw [hm1] at hgdvd; exact dvd_neg.mp hgdvd
  have hle := Int.le_of_dvd (by omega : (0 : ℤ) < 1) hg1
  omega

/-- An odd divisor of an odd number has an odd quotient. -/
theorem odd_quot_of_dvd_odd {k t0 : ℕ} (hdvd : (2 * t0 + 1) ∣ (2 * k + 1)) :
    ∃ ℓ : ℕ, 2 * k + 1 = (2 * t0 + 1) * (2 * ℓ + 1) := by
  obtain ⟨m, hm⟩ := hdvd
  rcases Nat.even_or_odd m with ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩
  · exfalso
    have heven : 2 * k + 1 = 2 * ((2 * t0 + 1) * ℓ) := by
      rw [hm]; ring
    omega
  · exact ⟨ℓ, hm⟩

/-- Lift `(A+, B-)` on `γ_u` at exponent `M = 2k+1` to `ρ ∈ 𝔄^(2M)` for `order_prime_pow_dvd`. -/
theorem exists_rho_of_sol_pos {a b k A B : ℕ} (ha : 3 ≤ a)
    (hAB : a = A * B) (hcopAB : Nat.Coprime A B)
    (hsol : ((a : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * a + 1)
        = 4 * (a : ℤ) ^ (2 * k + 1))
    {CA CB : ℤ}
    (hCA_poly : (A : ℤ) ^ (2 * k + 1) ∣ polyA a CA) (hCA_congr : (A : ℤ) ∣ CA - root0 a)
    (hCB_poly : (B : ℤ) ^ (2 * k + 1) ∣ polyA a CB) (hCB_congr : (B : ℤ) ∣ CB - root0 a)
    (hA_mem : (A : ℤ) ^ (2 * k + 1) ∣ phi CA (gammaElt a b))
    (hB_mem : (B : ℤ) ^ (2 * k + 1) ∣ phi (conjRoot a CB) (gammaElt a b)) :
    ∃ (CA' : ℤ) (ρ : QuadElt),
      (A : ℤ) ^ (2 * (2 * k + 1)) ∣ polyA a CA' ∧
      (A : ℤ) ∣ CA' - root0 a ∧
      QuadElt.norm (rOf a) (sOf a) ρ = (A : ℤ) ^ (2 * (2 * k + 1)) ∧
      (A : ℤ) ^ (2 * (2 * k + 1)) ∣ phi CA' ρ := by
  have hAa : A ∣ a := ⟨B, hAB⟩
  have hBa : B ∣ a := ⟨A, by rw [hAB, Nat.mul_comm]⟩
  obtain ⟨CA', hCA'_poly, hCA'_congr⟩ := hensel_lift hAa (2 * (2 * k + 1))
  obtain ⟨CB', hCB'_poly, hCB'_congr⟩ := hensel_lift hBa (2 * k + 2)
  have hCA'_CA : (A : ℤ) ^ (2 * k + 1) ∣ CA' - CA :=
    hensel_unique hAa
      (dvd_trans (pow_dvd_pow (A : ℤ) (by omega : 2 * k + 1 ≤ 2 * (2 * k + 1))) hCA'_poly)
      hCA_poly hCA'_congr hCA_congr
  have hCB'_CB : (B : ℤ) ^ (2 * k + 1) ∣ CB' - CB :=
    hensel_unique hBa
      (dvd_trans (pow_dvd_pow (B : ℤ) (by omega : 2 * k + 1 ≤ 2 * k + 2)) hCB'_poly)
      hCB_poly hCB'_congr hCB_congr
  have hA' : (A : ℤ) ^ (2 * k + 1) ∣ phi CA' (gammaElt a b) :=
    (dvd_phi_iff_of_congr hCA'_CA _).mpr hA_mem
  have hB' : (B : ℤ) ^ (2 * k + 1) ∣ phi (conjRoot a CB') (gammaElt a b) := by
    have hbar : (B : ℤ) ^ (2 * k + 1) ∣ conjRoot a CB' - conjRoot a CB := by
      have heq : conjRoot a CB' - conjRoot a CB = -(CB' - CB) := by dsimp [conjRoot]; ring
      rw [heq]; exact dvd_neg.mpr hCB'_CB
    exact (dvd_phi_iff_of_congr hbar _).mpr hB_mem
  obtain ⟨ρ, hρ_norm, hρ_mem⟩ := exists_rho_of_split ha hAB hcopAB (norm_gammaElt hsol)
    ⟨betaMinus a b, (gamma_identities a b).2.2.2.2.1⟩
    hCA'_poly hCA'_congr hCB'_poly hCB'_congr hA' hB'
  exact ⟨CA', ρ, hCA'_poly, hCA'_congr, hρ_norm, hρ_mem⟩

/-- Lift `(A-, B+)` on `γ_u` at exponent `M = 2k+1` to `ρ ∈ 𝔄^(2M)` for `order_prime_pow_dvd`. -/
theorem exists_rho_of_sol_neg {a b k A B : ℕ} (ha : 3 ≤ a)
    (hAB : a = A * B) (hcopAB : Nat.Coprime A B)
    (hsol : ((a : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * a + 1)
        = 4 * (a : ℤ) ^ (2 * k + 1))
    {CA CB : ℤ}
    (hCA_poly : (A : ℤ) ^ (2 * k + 1) ∣ polyA a CA) (hCA_congr : (A : ℤ) ∣ CA - root0 a)
    (hCB_poly : (B : ℤ) ^ (2 * k + 1) ∣ polyA a CB) (hCB_congr : (B : ℤ) ∣ CB - root0 a)
    (hA_mem : (A : ℤ) ^ (2 * k + 1) ∣ phi (conjRoot a CA) (gammaElt a b))
    (hB_mem : (B : ℤ) ^ (2 * k + 1) ∣ phi CB (gammaElt a b)) :
    ∃ (CA' : ℤ) (ρ : QuadElt),
      (A : ℤ) ^ (2 * (2 * k + 1)) ∣ polyA a CA' ∧
      (A : ℤ) ∣ CA' - root0 a ∧
      QuadElt.norm (rOf a) (sOf a) ρ = (A : ℤ) ^ (2 * (2 * k + 1)) ∧
      (A : ℤ) ^ (2 * (2 * k + 1)) ∣ phi CA' ρ := by
  have hAa : A ∣ a := ⟨B, hAB⟩
  have hBa : B ∣ a := ⟨A, by rw [hAB, Nat.mul_comm]⟩
  obtain ⟨CA', hCA'_poly, hCA'_congr⟩ := hensel_lift hAa (2 * (2 * k + 1))
  obtain ⟨CB', hCB'_poly, hCB'_congr⟩ := hensel_lift hBa (2 * k + 2)
  have hCA'_CA : (A : ℤ) ^ (2 * k + 1) ∣ CA' - CA :=
    hensel_unique hAa
      (dvd_trans (pow_dvd_pow (A : ℤ) (by omega : 2 * k + 1 ≤ 2 * (2 * k + 1))) hCA'_poly)
      hCA_poly hCA'_congr hCA_congr
  have hCB'_CB : (B : ℤ) ^ (2 * k + 1) ∣ CB' - CB :=
    hensel_unique hBa
      (dvd_trans (pow_dvd_pow (B : ℤ) (by omega : 2 * k + 1 ≤ 2 * k + 2)) hCB'_poly)
      hCB_poly hCB'_congr hCB_congr
  have hN : QuadElt.norm (rOf a) (sOf a) (QuadElt.conj (rOf a) (gammaElt a b))
      = ((a : ℤ) - 1) * (a : ℤ) ^ (2 * k + 1) := by
    rw [QuadElt.norm_conj]; exact norm_gammaElt hsol
  have hA' : (A : ℤ) ^ (2 * k + 1) ∣ phi CA' (QuadElt.conj (rOf a) (gammaElt a b)) := by
    rw [phi_conj]
    have hbar : (A : ℤ) ^ (2 * k + 1) ∣ conjRoot a CA' - conjRoot a CA := by
      have heq : conjRoot a CA' - conjRoot a CA = -(CA' - CA) := by dsimp [conjRoot]; ring
      rw [heq]; exact dvd_neg.mpr hCA'_CA
    exact (dvd_phi_iff_of_congr hbar _).mpr hA_mem
  have hB' : (B : ℤ) ^ (2 * k + 1)
      ∣ phi (conjRoot a CB') (QuadElt.conj (rOf a) (gammaElt a b)) := by
    rw [phi_conj, show rOf a - conjRoot a CB' = CB' by dsimp [conjRoot]; ring]
    exact (dvd_phi_iff_of_congr hCB'_CB _).mpr hB_mem
  obtain ⟨ρ, hρ_norm, hρ_mem⟩ := exists_rho_of_split ha hAB hcopAB hN
    (mul_conj_gamma1_of_conj a b) hCA'_poly hCA'_congr hCB'_poly hCB'_congr hA' hB'
  exact ⟨CA', ρ, hCA'_poly, hCA'_congr, hρ_norm, hρ_mem⟩

/-- Rule B collapse (`A+`, `B-` orientation on `γ_u`). -/
theorem ruleB_collapse_pos {a b k A B t0 ℓ : ℕ} (ha : 3 ≤ a)
    (hAB : a = A * B) (hcopAB : Nat.Coprime A B)
    (hM_eq : 2 * k + 1 = (2 * t0 + 1) * (2 * ℓ + 1))
    (hsol : ((a : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * a + 1)
        = 4 * (a : ℤ) ^ (2 * k + 1))
    {ψ0 Ψ Φ : QuadElt} {CA0 CB0 Ct : ℤ}
    (hCA0_poly : (A : ℤ) ^ (2 * k + 1) ∣ polyA a CA0) (hCA0_congr : (A : ℤ) ∣ CA0 - root0 a)
    (hCB0_poly : (B : ℤ) ^ (2 * k + 1) ∣ polyA a CB0) (hCB0_congr : (B : ℤ) ∣ CB0 - root0 a)
    (hA_mem : (A : ℤ) ^ (2 * k + 1) ∣ phi CA0 (gammaElt a b))
    (hB_mem : (B : ℤ) ^ (2 * k + 1) ∣ phi (conjRoot a CB0) (gammaElt a b))
    (hCt_poly : (A : ℤ) ^ (2 * (2 * t0 + 1)) ∣ polyA a Ct)
    (hCt_congr : (A : ℤ) ∣ Ct - root0 a)
    (hψ0_norm : QuadElt.norm (rOf a) (sOf a) ψ0 = (A : ℤ) ^ (2 * (2 * t0 + 1)))
    (hψ0_mem : (A : ℤ) ^ (2 * (2 * t0 + 1)) ∣ phi Ct ψ0)
    (hΨ_eq : QuadElt.smul ((A : ℤ) ^ (2 * t0 + 1)) Ψ
      = QuadElt.mul (rOf a) (sOf a)
          (QuadElt.mul (rOf a) (sOf a) ψ0 (QuadElt.conj (rOf a) (gamma1 a)))
          (powElt (rOf a) (sOf a) (alphaElt a) t0))
    (hΦ_eq : QuadElt.smul ((A : ℤ) ^ (2 * (2 * t0 + 1))) Φ
      = QuadElt.mul (rOf a) (sOf a)
          (QuadElt.mul (rOf a) (sOf a) ψ0 ψ0)
          (powElt (rOf a) (sOf a) (alphaElt a) (2 * t0 + 1))) :
    ∃ ζ : QuadElt, QuadElt.norm (rOf a) (sOf a) ζ = 1 ∧
      gammaElt a b = QuadElt.mul (rOf a) (sOf a) ζ
        (QuadElt.mul (rOf a) (sOf a) Ψ (powElt (rOf a) (sOf a) Φ ℓ)) :=
  ruleB_collapse_core ha hAB hcopAB hM_eq (norm_gammaElt hsol)
    ⟨betaMinus a b, (gamma_identities a b).2.2.2.2.1⟩
    hCA0_poly hCA0_congr hCB0_poly hCB0_congr hA_mem hB_mem
    hCt_poly hCt_congr hψ0_norm hψ0_mem hΨ_eq hΦ_eq

/-- Rule B collapse (`A-`, `B+` orientation on `γ_u`, reusing the same certificate). -/
theorem ruleB_collapse_neg {a b k A B t0 ℓ : ℕ} (ha : 3 ≤ a)
    (hAB : a = A * B) (hcopAB : Nat.Coprime A B)
    (hM_eq : 2 * k + 1 = (2 * t0 + 1) * (2 * ℓ + 1))
    (hsol : ((a : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * a + 1)
        = 4 * (a : ℤ) ^ (2 * k + 1))
    {ψ0 Ψ Φ : QuadElt} {CA0 CB0 Ct : ℤ}
    (hCA0_poly : (A : ℤ) ^ (2 * k + 1) ∣ polyA a CA0) (hCA0_congr : (A : ℤ) ∣ CA0 - root0 a)
    (hCB0_poly : (B : ℤ) ^ (2 * k + 1) ∣ polyA a CB0) (hCB0_congr : (B : ℤ) ∣ CB0 - root0 a)
    (hA_mem : (A : ℤ) ^ (2 * k + 1) ∣ phi (conjRoot a CA0) (gammaElt a b))
    (hB_mem : (B : ℤ) ^ (2 * k + 1) ∣ phi CB0 (gammaElt a b))
    (hCt_poly : (A : ℤ) ^ (2 * (2 * t0 + 1)) ∣ polyA a Ct)
    (hCt_congr : (A : ℤ) ∣ Ct - root0 a)
    (hψ0_norm : QuadElt.norm (rOf a) (sOf a) ψ0 = (A : ℤ) ^ (2 * (2 * t0 + 1)))
    (hψ0_mem : (A : ℤ) ^ (2 * (2 * t0 + 1)) ∣ phi Ct ψ0)
    (hΨ_eq : QuadElt.smul ((A : ℤ) ^ (2 * t0 + 1)) Ψ
      = QuadElt.mul (rOf a) (sOf a)
          (QuadElt.mul (rOf a) (sOf a) ψ0 (QuadElt.conj (rOf a) (gamma1 a)))
          (powElt (rOf a) (sOf a) (alphaElt a) t0))
    (hΦ_eq : QuadElt.smul ((A : ℤ) ^ (2 * (2 * t0 + 1))) Φ
      = QuadElt.mul (rOf a) (sOf a)
          (QuadElt.mul (rOf a) (sOf a) ψ0 ψ0)
          (powElt (rOf a) (sOf a) (alphaElt a) (2 * t0 + 1))) :
    ∃ ζ : QuadElt, QuadElt.norm (rOf a) (sOf a) ζ = 1 ∧
      QuadElt.conj (rOf a) (gammaElt a b) = QuadElt.mul (rOf a) (sOf a) ζ
        (QuadElt.mul (rOf a) (sOf a) Ψ (powElt (rOf a) (sOf a) Φ ℓ)) := by
  have hN : QuadElt.norm (rOf a) (sOf a) (QuadElt.conj (rOf a) (gammaElt a b))
      = ((a : ℤ) - 1) * (a : ℤ) ^ (2 * k + 1) := by
    rw [QuadElt.norm_conj]; exact norm_gammaElt hsol
  have hA' : (A : ℤ) ^ (2 * k + 1) ∣ phi CA0 (QuadElt.conj (rOf a) (gammaElt a b)) := by
    rw [phi_conj]; exact hA_mem
  have hB' : (B : ℤ) ^ (2 * k + 1)
      ∣ phi (conjRoot a CB0) (QuadElt.conj (rOf a) (gammaElt a b)) := by
    rw [phi_conj, show rOf a - conjRoot a CB0 = CB0 by dsimp [conjRoot]; ring]; exact hB_mem
  exact ruleB_collapse_core ha hAB hcopAB hM_eq hN (mul_conj_gamma1_of_conj a b)
    hCA0_poly hCA0_congr hCB0_poly hCB0_congr hA' hB'
    hCt_poly hCt_congr hψ0_norm hψ0_mem hΨ_eq hΦ_eq

/-- Rule B direct kill (`A+`, `B-` orientation on `γ_u`). -/
theorem ruleB_kill_pos {a b k A B t0 : ℕ} (ha : 3 ≤ a)
    (hAB : a = A * B) (hcopAB : Nat.Coprime A B)
    (ht_dvd : (2 * t0 + 1) ∣ (2 * k + 1))
    (hsol : ((a : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * a + 1)
        = 4 * (a : ℤ) ^ (2 * k + 1))
    {ψ0 Ψ Φ : QuadElt} {CA0 CB0 Ct g : ℤ}
    (hCA0_poly : (A : ℤ) ^ (2 * k + 1) ∣ polyA a CA0) (hCA0_congr : (A : ℤ) ∣ CA0 - root0 a)
    (hCB0_poly : (B : ℤ) ^ (2 * k + 1) ∣ polyA a CB0) (hCB0_congr : (B : ℤ) ∣ CB0 - root0 a)
    (hA_mem : (A : ℤ) ^ (2 * k + 1) ∣ phi CA0 (gammaElt a b))
    (hB_mem : (B : ℤ) ^ (2 * k + 1) ∣ phi (conjRoot a CB0) (gammaElt a b))
    (hCt_poly : (A : ℤ) ^ (2 * (2 * t0 + 1)) ∣ polyA a Ct)
    (hCt_congr : (A : ℤ) ∣ Ct - root0 a)
    (hψ0_norm : QuadElt.norm (rOf a) (sOf a) ψ0 = (A : ℤ) ^ (2 * (2 * t0 + 1)))
    (hψ0_mem : (A : ℤ) ^ (2 * (2 * t0 + 1)) ∣ phi Ct ψ0)
    (hΨ_eq : QuadElt.smul ((A : ℤ) ^ (2 * t0 + 1)) Ψ
      = QuadElt.mul (rOf a) (sOf a)
          (QuadElt.mul (rOf a) (sOf a) ψ0 (QuadElt.conj (rOf a) (gamma1 a)))
          (powElt (rOf a) (sOf a) (alphaElt a) t0))
    (hΦ_eq : QuadElt.smul ((A : ℤ) ^ (2 * (2 * t0 + 1))) Φ
      = QuadElt.mul (rOf a) (sOf a)
          (QuadElt.mul (rOf a) (sOf a) ψ0 ψ0)
          (powElt (rOf a) (sOf a) (alphaElt a) (2 * t0 + 1)))
    (hg : 2 ≤ g) (hΨy : g ∣ Ψ.y) (hΦy : g ∣ Φ.y) :
    False := by
  obtain ⟨ℓ, hM_eq⟩ := odd_quot_of_dvd_odd ht_dvd
  obtain ⟨ζ, hζN, heq⟩ := ruleB_collapse_pos ha hAB hcopAB hM_eq hsol
    hCA0_poly hCA0_congr hCB0_poly hCB0_congr hA_mem hB_mem
    hCt_poly hCt_congr hψ0_norm hψ0_mem hΨ_eq hΦ_eq
  exact ruleB_gcd_kill ha hg hΨy hΦy (Or.inl (gammaElt_y a b)) hζN heq

/-- Rule B direct kill (`A-`, `B+` orientation on `γ_u`). -/
theorem ruleB_kill_neg {a b k A B t0 : ℕ} (ha : 3 ≤ a)
    (hAB : a = A * B) (hcopAB : Nat.Coprime A B)
    (ht_dvd : (2 * t0 + 1) ∣ (2 * k + 1))
    (hsol : ((a : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * a + 1)
        = 4 * (a : ℤ) ^ (2 * k + 1))
    {ψ0 Ψ Φ : QuadElt} {CA0 CB0 Ct g : ℤ}
    (hCA0_poly : (A : ℤ) ^ (2 * k + 1) ∣ polyA a CA0) (hCA0_congr : (A : ℤ) ∣ CA0 - root0 a)
    (hCB0_poly : (B : ℤ) ^ (2 * k + 1) ∣ polyA a CB0) (hCB0_congr : (B : ℤ) ∣ CB0 - root0 a)
    (hA_mem : (A : ℤ) ^ (2 * k + 1) ∣ phi (conjRoot a CA0) (gammaElt a b))
    (hB_mem : (B : ℤ) ^ (2 * k + 1) ∣ phi CB0 (gammaElt a b))
    (hCt_poly : (A : ℤ) ^ (2 * (2 * t0 + 1)) ∣ polyA a Ct)
    (hCt_congr : (A : ℤ) ∣ Ct - root0 a)
    (hψ0_norm : QuadElt.norm (rOf a) (sOf a) ψ0 = (A : ℤ) ^ (2 * (2 * t0 + 1)))
    (hψ0_mem : (A : ℤ) ^ (2 * (2 * t0 + 1)) ∣ phi Ct ψ0)
    (hΨ_eq : QuadElt.smul ((A : ℤ) ^ (2 * t0 + 1)) Ψ
      = QuadElt.mul (rOf a) (sOf a)
          (QuadElt.mul (rOf a) (sOf a) ψ0 (QuadElt.conj (rOf a) (gamma1 a)))
          (powElt (rOf a) (sOf a) (alphaElt a) t0))
    (hΦ_eq : QuadElt.smul ((A : ℤ) ^ (2 * (2 * t0 + 1))) Φ
      = QuadElt.mul (rOf a) (sOf a)
          (QuadElt.mul (rOf a) (sOf a) ψ0 ψ0)
          (powElt (rOf a) (sOf a) (alphaElt a) (2 * t0 + 1)))
    (hg : 2 ≤ g) (hΨy : g ∣ Ψ.y) (hΦy : g ∣ Φ.y) :
    False := by
  obtain ⟨ℓ, hM_eq⟩ := odd_quot_of_dvd_odd ht_dvd
  obtain ⟨ζ, hζN, heq⟩ := ruleB_collapse_neg ha hAB hcopAB hM_eq hsol
    hCA0_poly hCA0_congr hCB0_poly hCB0_congr hA_mem hB_mem
    hCt_poly hCt_congr hψ0_norm hψ0_mem hΨ_eq hΦ_eq
  have hcg : (QuadElt.conj (rOf a) (gammaElt a b)).y = -1 := by
    dsimp [QuadElt.conj]; rw [gammaElt_y]
  exact ruleB_gcd_kill ha hg hΨy hΦy (Or.inr hcg) hζN heq

/-! ## 11. End-to-end `a = 6` smoke test (Rule A kills both non-aligned splits) -/

private theorem modIdeal_six_16_nonprincipal (hC8 : ((2 ^ (2 * 2) : ℕ) : ℤ) ∣ polyA 6 8) :
    ¬ (modIdeal 6 (2 ^ (2 * 2)) (pow_pos (by omega : 0 < 2) (2 * 2)) 8 hC8).IsPrincipal := by
  intro ⟨α, hαN, hαmem⟩
  dsimp only [modIdeal] at hαmem
  have hr6 : rOf 6 = 1 := by decide
  have hs6 : sOf 6 = 24 := by decide
  rw [hr6, hs6] at hαmem
  apply spikeJ_nonprincipal
  refine ⟨α, by
    show QuadElt.norm (rOf 6) (sOf 6) α
      = ((modIdeal 6 (2 ^ (2 * 2)) (pow_pos (by omega : 0 < 2) (2 * 2)) 8 hC8).N : ℤ)
    exact hαN, fun β => ?_⟩
  have hiff : (16 : ℤ) ∣ β.x - 8 * β.y ↔ ((2 ^ (2 * 2) : ℕ) : ℤ) ∣ phi 8 β := by
    norm_num [phi]
    constructor
    · intro ⟨k, hk⟩; exact ⟨k + β.y, by linear_combination hk⟩
    · intro ⟨k, hk⟩; exact ⟨k - β.y, by linear_combination hk⟩
  exact hiff.trans (hαmem β)

/-- End-to-end `a = 6` integration test: every H1 solution at `a = 6` is aligned
    (both non-aligned splits `(2+, 3-)` and `(2-, 3+)` die via `spikeJ_nonprincipal`). -/
theorem six_implies_aligned (b k : ℕ)
    (hsol : ((6 : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * 6 + 1)
        = 4 * (6 : ℤ) ^ (2 * k + 1)) :
    ∃ ζ : QuadElt, QuadElt.norm (rOf 6) (sOf 6) ζ = 1 ∧
      (gammaElt 6 b = QuadElt.mul (rOf 6) (sOf 6) ζ
          (QuadElt.mul (rOf 6) (sOf 6) (gamma1 6)
            (powElt (rOf 6) (sOf 6) (alphaBar 6) k)) ∨
       QuadElt.conj (rOf 6) (gammaElt 6 b)
         = QuadElt.mul (rOf 6) (sOf 6) ζ
          (QuadElt.mul (rOf 6) (sOf 6) (gamma1 6)
            (powElt (rOf 6) (sOf 6) (alphaBar 6) k))) := by
  set M := 2 * k + 1
  have hr6 : rOf 6 = 1 := by decide
  have hs6 : sOf 6 = 24 := by decide
  have hroot6 : root0 6 = 4 := by decide
  obtain ⟨c2, hc2_poly, hc2_congr⟩ := hensel_lift (a := 6) (d := 2) (by decide) M
  obtain ⟨c3, hc3_poly, hc3_congr⟩ := hensel_lift (a := 6) (d := 3) (by decide) M
  have h2split := gamma_split_at_prime (a := 6) (b := b) (k := k) (p := 2) (e := 1)
    Nat.prime_two (by omega) (by decide) hsol
    (by rwa [Nat.one_mul]) hc2_congr
  have h3split := gamma_split_at_prime (a := 6) (b := b) (k := k) (p := 3) (e := 1)
    Nat.prime_three (by omega) (by decide) hsol
    (by rwa [Nat.one_mul]) hc3_congr
  rw [Nat.one_mul] at h2split h3split
  -- Certificate data for 𝔓₂^8 = (8 - 3ω₆) and 𝔓₂^4 = spikeJ.
  have hCt_poly : (2 : ℤ) ^ (2 * (2 * 2)) ∣ polyA 6 88 := by
    rw [polyA, hr6, hs6]; exact ⟨30, by norm_num⟩
  have hCt_congr : (2 : ℤ) ∣ 88 - root0 6 := by rw [hroot6]; exact ⟨42, by norm_num⟩
  have hψ0_norm : QuadElt.norm (rOf 6) (sOf 6) ⟨8, -3⟩ = (2 : ℤ) ^ (2 * (2 * 2)) := by
    rw [hr6, hs6]; exact spike_gen_norm
  have hψ0_mem : (2 : ℤ) ^ (2 * (2 * 2)) ∣ phi 88 ⟨8, -3⟩ :=
    ⟨-1, by norm_num [phi]⟩
  have hCs_poly : (2 : ℤ) ^ (2 * 2) ∣ polyA 6 8 := by
    rw [polyA, hr6, hs6]; exact ⟨5, by norm_num⟩
  have hCs_congr : (2 : ℤ) ∣ 8 - root0 6 := by rw [hroot6]; exact ⟨2, by norm_num⟩
  have hcop23 : IsCoprime ((2 : ℤ) ^ M) ((3 : ℤ) ^ M) :=
    (by decide : Nat.Coprime 2 3).isCoprime.pow_left.pow_right
  -- Combine c2, c3 via CRT for the two aligned branches.
  obtain ⟨C, hC_poly', hC_c2, hC_c3, _⟩ := crt_lift hcop23 hc2_poly hc3_poly
    (isCoprime_pow_polyDerivA (by decide : 2 ∣ 6) hc2_congr M)
    (isCoprime_pow_polyDerivA (by decide : 3 ∣ 6) hc3_congr M)
  have hC_poly : (6 : ℤ) ^ M ∣ polyA 6 C := by
    have h6 : (6 : ℤ) ^ M = (2 : ℤ) ^ M * (3 : ℤ) ^ M := by
      rw [← mul_pow]; norm_num
    rwa [h6]
  have hC_congr : (6 : ℤ) ∣ C - root0 6 := by
    have h2 : (2 : ℤ) ∣ C - root0 6 := by
      have h1 : (2 : ℤ) ∣ C - c2 := dvd_trans (dvd_pow_self (2 : ℤ) (by omega)) hC_c2
      have := dvd_add h1 hc2_congr
      simpa only [sub_add_sub_cancel] using this
    have h3 : (3 : ℤ) ∣ C - root0 6 := by
      have h1 : (3 : ℤ) ∣ C - c3 := dvd_trans (dvd_pow_self (3 : ℤ) (by omega)) hC_c3
      have := dvd_add h1 hc3_congr
      simpa only [sub_add_sub_cancel] using this
    have h6 : (6 : ℤ) = (2 : ℤ) * (3 : ℤ) := by norm_num
    rw [h6]
    exact mul_dvd_of_isCoprime (by decide : Nat.Coprime 2 3).isCoprime h2 h3
  rcases h2split with h2p | h2n
  · rcases h3split with h3p | h3n
    · -- (2+, 3+): aligned
      have h2C : (2 : ℤ) ^ M ∣ phi C (gammaElt 6 b) := (dvd_phi_iff_of_congr hC_c2 _).mpr h2p
      have h3C : (3 : ℤ) ^ M ∣ phi C (gammaElt 6 b) := (dvd_phi_iff_of_congr hC_c3 _).mpr h3p
      have h6C : (6 : ℤ) ^ M ∣ phi C (gammaElt 6 b) := by
        have h6 : (6 : ℤ) ^ M = (2 : ℤ) ^ M * (3 : ℤ) ^ M := by
          rw [← mul_pow]; norm_num
        rw [h6]; exact mul_dvd_of_isCoprime hcop23 h2C h3C
      obtain ⟨ζ, hζN, hζeq⟩ := aligned_eq_of_dvd_phi_pos (a := 6) (by omega) hsol hC_poly hC_congr h6C
      exact ⟨ζ, hζN, Or.inl hζeq⟩
    · -- (2+, 3-): killed by Rule A
      exact False.elim (ruleA_kill_pos (a := 6) (A := 2) (B := 3) (s := 2)
        (by omega) rfl (by decide) (by omega) (by omega) hsol
        hc2_poly hc2_congr hc3_poly hc3_congr h2p h3n
        hCt_poly hCt_congr hψ0_norm hψ0_mem hCs_poly hCs_congr
        (modIdeal_six_16_nonprincipal _))
  · rcases h3split with h3p | h3n
    · -- (2-, 3+): killed by Rule A
      exact False.elim (ruleA_kill_neg (a := 6) (A := 2) (B := 3) (s := 2)
        (by omega) rfl (by decide) (by omega) (by omega) hsol
        hc2_poly hc2_congr hc3_poly hc3_congr h2n h3p
        hCt_poly hCt_congr hψ0_norm hψ0_mem hCs_poly hCs_congr
        (modIdeal_six_16_nonprincipal _))
    · -- (2-, 3-): aligned
      have hCbar_c2 : (2 : ℤ) ^ M ∣ conjRoot 6 C - conjRoot 6 c2 := by
        have heq : conjRoot 6 C - conjRoot 6 c2 = -(C - c2) := by dsimp [conjRoot]; ring
        rw [heq]; exact dvd_neg.mpr hC_c2
      have hCbar_c3 : (3 : ℤ) ^ M ∣ conjRoot 6 C - conjRoot 6 c3 := by
        have heq : conjRoot 6 C - conjRoot 6 c3 = -(C - c3) := by dsimp [conjRoot]; ring
        rw [heq]; exact dvd_neg.mpr hC_c3
      have h2C : (2 : ℤ) ^ M ∣ phi (conjRoot 6 C) (gammaElt 6 b) :=
        (dvd_phi_iff_of_congr hCbar_c2 _).mpr h2n
      have h3C : (3 : ℤ) ^ M ∣ phi (conjRoot 6 C) (gammaElt 6 b) :=
        (dvd_phi_iff_of_congr hCbar_c3 _).mpr h3n
      have h6C : (6 : ℤ) ^ M ∣ phi (conjRoot 6 C) (gammaElt 6 b) := by
        have h6 : (6 : ℤ) ^ M = (2 : ℤ) ^ M * (3 : ℤ) ^ M := by
          rw [← mul_pow]; norm_num
        rw [h6]; exact mul_dvd_of_isCoprime hcop23 h2C h3C
      obtain ⟨ζ, hζN, hζeq⟩ := aligned_eq_of_dvd_phi_neg (a := 6) (by omega) hsol hC_poly hC_congr h6C
      exact ⟨ζ, hζN, Or.inr hζeq⟩


end GoormaghtighHensel

/- ===== assembly section: qadic (qadic_aligned_jay.lean) ===== -/

/-!
# Generic q-adic kill for aligned H1 solutions & prime-power closure

Zero `sorry`, zero `nlinarith`, zero `padicValNat`, standard axioms only.

Proves:
  1. Binomial-transform identity `seqC a k = ∑ j, C(k, j) * seqU a j`,
     with `(a - 1) ^ ((j + 1) / 2) ∣ seqU a j` for all `j ≥ 1`.
  2. `seqC_ne_pm_one_of_qadic`: kills `seqC a k = ±1` (`k ≥ 2`) whenever
     `q ≥ 5` divides `a - 1`, or `9 ∣ a - 1`, or `4 ∣ a - 1`.
  3. `seqC_ne_pm_one_all` & `aligned_impossible`: combines (2) with
     `small_bases_3_4_7.lean` (`a ∈ {3, 4, 7}`) to kill ALL aligned H1
     solutions for ALL `a ≥ 3` and `k ≥ 2` (`M = 2k + 1 ≥ 5`).
  4. `prime_power_impossible`: unconditionally closes EVERY prime-power
     base `a = p^e ≥ 3` for all odd `M ≥ 5`.
  5. `six_impossible`: end-to-end closure of composite base `a = 6` (`M ≥ 5`).
-/

namespace GoormaghtighQAdic

open GoormaghtighSmallBases
open GoormaghtighQuadBridge
open GoormaghtighHensel

/-! ## 1. Auxiliary sequence `seqU` and binomial-transform identity -/

/-- Auxiliary sequence `u_j = (γ₁ · (ᾱ_a - 1)^j).y`:
    `u_0 = 1`, `u_1 = 0`, `u_{j+2} = (a - 1) u_{j+1} - (a - 1) a u_j`. -/
def seqU (a : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | j + 2 => (a - 1) * seqU a (j + 1) - (a - 1) * a * seqU a j

@[simp] theorem seqU_zero (a : ℤ) : seqU a 0 = 1 := rfl
@[simp] theorem seqU_one (a : ℤ) : seqU a 1 = 0 := rfl
theorem seqU_succ_succ (a : ℤ) (j : ℕ) :
    seqU a (j + 2) = (a - 1) * seqU a (j + 1) - (a - 1) * a * seqU a j := rfl

theorem seqU_two (a : ℤ) : seqU a 2 = -(a - 1) * a := by
  change (a - 1) * seqU a 1 - (a - 1) * a * seqU a 0 = -(a - 1) * a
  simp only [seqU_zero, seqU_one]; ring

/-- Divisibility growth: `(a - 1) ^ ⌈j / 2⌉ ∣ seqU a j` for all `j ≥ 1`. -/
theorem seqU_dvd (a : ℤ) : ∀ j : ℕ, 1 ≤ j → (a - 1) ^ ((j + 1) / 2) ∣ seqU a j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    rcases j with _ | _ | _ | m
    · omega
    · rw [seqU_one]; exact dvd_zero _
    · rw [seqU_two]
      exact ⟨-a, by norm_num; ring⟩
    · rw [seqU_succ_succ]
      have h1 : (a - 1) ^ ((m + 3) / 2) ∣ seqU a (m + 2) := ih (m + 2) (by omega) (by omega)
      have h2 : (a - 1) ^ ((m + 2) / 2) ∣ seqU a (m + 1) := ih (m + 1) (by omega) (by omega)
      have hexp : (m + 4) / 2 = (m + 2) / 2 + 1 := by omega
      rw [hexp, pow_succ, mul_comm ((a - 1) ^ ((m + 2) / 2)) (a - 1)]
      apply dvd_sub
      · exact mul_dvd_mul_left (a - 1) (dvd_trans (pow_dvd_pow (a - 1) (by omega)) h1)
      · rw [mul_assoc]
        exact mul_dvd_mul_left (a - 1) (dvd_mul_of_dvd_right h2 a)

def binomTransform (f : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℤ) * f j

theorem binomTransform_succ (f : ℕ → ℤ) (k : ℕ) :
    binomTransform f (k + 1) = binomTransform (fun j => f j + f (j + 1)) k := by
  unfold binomTransform
  rw [Finset.sum_range_succ']
  have hstep : ∑ j ∈ Finset.range (k + 1), (Nat.choose (k + 1) (j + 1) : ℤ) * f (j + 1)
      = (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℤ) * f (j + 1))
      + (∑ j ∈ Finset.range (k + 1), (Nat.choose k (j + 1) : ℤ) * f (j + 1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.choose_succ_succ]
    push_cast; ring
  have hshift : (∑ j ∈ Finset.range (k + 1), (Nat.choose k (j + 1) : ℤ) * f (j + 1))
      + (Nat.choose (k + 1) 0 : ℤ) * f 0
      = ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℤ) * f j := by
    have h0 : (Nat.choose (k + 1) 0 : ℤ) = (Nat.choose k 0 : ℤ) := by
      simp only [Nat.choose_zero_right]
    rw [h0, ← Finset.sum_range_succ' (fun j => (Nat.choose k j : ℤ) * f j) (k + 1),
        Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
    simp only [Nat.cast_zero, zero_mul, add_zero]
  rw [hstep, add_assoc, hshift, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem seqC_eq_binomTransform (a : ℤ) (k : ℕ) :
    seqC a k = binomTransform (seqU a) k := by
  symm
  refine eq_seqC ?_ ?_ ?_ k
  · simp only [binomTransform, Nat.zero_add, Finset.sum_range_one, Nat.choose_self,
      Nat.cast_one, one_mul, seqU_zero]
  · rw [binomTransform_succ]
    simp only [binomTransform, Nat.zero_add, Finset.sum_range_one, Nat.choose_self,
      Nat.cast_one, one_mul, seqU_zero, seqU_one, add_zero]
  · intro n
    have h1 := binomTransform_succ (seqU a) n
    have h2 := (binomTransform_succ (seqU a) (n + 1)).trans
      (binomTransform_succ (fun j => seqU a j + seqU a (j + 1)) n)
    rw [h2, h1]
    unfold binomTransform
    have hzero :
        (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℤ)
            * ((seqU a j + seqU a (j + 1)) + (seqU a (j + 1) + seqU a (j + 2))))
        - (a + 1) * (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℤ)
            * (seqU a j + seqU a (j + 1)))
        + a ^ 2 * (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℤ) * seqU a j) = 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro j _
      rw [seqU_succ_succ]
      ring
    linarith

theorem seqC_add_two_split (a : ℤ) (m : ℕ) :
    seqC a (m + 2) = 1 - (Nat.choose (m + 2) 2 : ℤ) * (a - 1) * a
      + ∑ i ∈ Finset.range m, (Nat.choose (m + 2) (i + 3) : ℤ) * seqU a (i + 3) := by
  rw [seqC_eq_binomTransform, binomTransform]
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, seqU_zero,
    seqU_one, mul_zero]
  have h2 := seqU_two a
  linear_combination (Nat.choose (m + 2) 2 : ℤ) * h2

/-! ## 2. Elementary binomial and prime-power arithmetic (zero `padicValNat`) -/

private theorem two_mul_choose_two : ∀ m : ℕ, 2 * Nat.choose (m + 2) 2 = (m + 2) * (m + 1)
  | 0 => by decide
  | m + 1 => by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_add, two_mul_choose_two m]
    ring

private theorem succ_mul_choose_eq_self :
    ∀ n r : ℕ, (n + 1) * Nat.choose n r = Nat.choose (n + 1) (r + 1) * (r + 1)
  | 0, 0 => by decide
  | 0, r + 1 => by
    rw [Nat.choose_eq_zero_of_lt (show 0 < r + 1 by omega)]
    simp only [Nat.zero_add, Nat.choose_eq_zero_of_lt (show 1 < r + 1 + 1 by omega),
      zero_mul, mul_zero]
  | n + 1, 0 => by
    simp only [Nat.choose_zero_right, Nat.zero_add, Nat.choose_one_right, mul_one]
  | n + 1, r + 1 => by
    have ih1 := succ_mul_choose_eq_self n r
    have ih2 := succ_mul_choose_eq_self n (r + 1)
    have hsplit : Nat.choose (n + 2) (r + 2)
        = Nat.choose (n + 1) (r + 1) + Nat.choose (n + 1) (r + 2) := Nat.choose_succ_succ _ _
    have hbase : Nat.choose (n + 1) (r + 1)
        = Nat.choose n r + Nat.choose n (r + 1) := Nat.choose_succ_succ _ _
    calc (n + 2) * Nat.choose (n + 1) (r + 1)
        = (n + 1) * Nat.choose n r + (n + 1) * Nat.choose n (r + 1)
          + Nat.choose (n + 1) (r + 1) := by rw [hbase]; ring
      _ = Nat.choose (n + 1) (r + 1) * (r + 1) + Nat.choose (n + 1) (r + 2) * (r + 2)
          + Nat.choose (n + 1) (r + 1) := by rw [ih1, ih2]
      _ = (Nat.choose (n + 1) (r + 1) + Nat.choose (n + 1) (r + 2)) * (r + 2) := by ring
      _ = Nat.choose (n + 2) (r + 2) * (r + 2) := by rw [← hsplit]

private theorem choose_mul_pair (m r : ℕ) :
    (r + 2) * (r + 1) * Nat.choose (m + 2) (r + 2)
      = (m + 2) * (m + 1) * Nat.choose m r := by
  have h1 := succ_mul_choose_eq_self (m + 1) (r + 1)
  have h2 := succ_mul_choose_eq_self m r
  calc (r + 2) * (r + 1) * Nat.choose (m + 2) (r + 2)
      = (Nat.choose (m + 2) (r + 2) * (r + 2)) * (r + 1) := by ring
    _ = ((m + 2) * Nat.choose (m + 1) (r + 1)) * (r + 1) := by rw [← h1]
    _ = (m + 2) * (Nat.choose (m + 1) (r + 1) * (r + 1)) := by ring
    _ = (m + 2) * ((m + 1) * Nat.choose m r) := by rw [← h2]
    _ = (m + 2) * (m + 1) * Nat.choose m r := by ring

theorem exists_prime_pow_mul_not_dvd {p : ℕ} (hp : Nat.Prime p) :
    ∀ n : ℕ, 0 < n → ∃ f m : ℕ, n = p ^ f * m ∧ ¬ (p ∣ m) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hdiv : p ∣ n
    · obtain ⟨n', rfl⟩ := hdiv
      have hn' : 0 < n' := by
        rcases Nat.eq_zero_or_pos n' with rfl | hpos
        · omega
        · exact hpos
      have hlt : n' < p * n' := by
        calc n' = 1 * n' := (Nat.one_mul n').symm
          _ < p * n' := Nat.mul_lt_mul_of_pos_right hp.one_lt hn'
      obtain ⟨f, m, hfm, hndvd⟩ := ih n' hlt hn'
      refine ⟨f + 1, m, ?_, hndvd⟩
      rw [hfm, pow_succ]; ring
    · exact ⟨0, n, by rw [pow_zero, Nat.one_mul], hdiv⟩

theorem le_of_pow_dvd_pow_mul_not_dvd {p e f m : ℕ} (hp : Nat.Prime p)
    (hndvd : ¬ (p ∣ m)) (hdvd : p ^ e ∣ p ^ f * m) : e ≤ f := by
  by_contra hlt
  have hfe : f + 1 ≤ e := by omega
  have h1 : p ^ (f + 1) ∣ p ^ f * m := dvd_trans (pow_dvd_pow p hfe) hdvd
  rw [pow_succ] at h1
  obtain ⟨k, hk⟩ := h1
  have hm : m = p * k := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos f)
    (calc p ^ f * m = p ^ f * p * k := hk
      _ = p ^ f * (p * k) := by ring)
  exact hndvd ⟨k, hm⟩

private theorem pow_dvd_consec_le {p r j : ℕ} (hp : Nat.Prime p) (hj : 3 ≤ j)
    (hdvd : p ^ r ∣ j * (j - 1)) : p ^ r ≤ j := by
  by_cases hqj : p ∣ j
  · have hndvd : ¬ (p ∣ j - 1) := by
      intro hqj1
      obtain ⟨u, hu⟩ := hqj
      obtain ⟨v, hv⟩ := hqj1
      have h1 : p ∣ 1 := ⟨u - v, by
        have huv : p * u - p * v = 1 := by omega
        rw [← Nat.mul_sub_left_distrib] at huv
        exact huv.symm⟩
      have := Nat.le_of_dvd (by omega) h1
      have := hp.two_le
      omega
    have hcop : Nat.Coprime (p ^ r) (j - 1) := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left r
    exact Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right hdvd)
  · have hcop : Nat.Coprime (p ^ r) j := (hp.coprime_iff_not_dvd.mpr hqj).pow_left r
    have hle : p ^ r ≤ j - 1 := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left hdvd)
    omega

private theorem five_pow_ge : ∀ r : ℕ, 1 ≤ r → 2 * r + 3 ≤ 5 ^ r
  | 0, hr => by omega
  | 1, _ => by norm_num
  | r + 2, _ => by
    have ih := five_pow_ge (r + 1) (by omega)
    rw [pow_succ]; omega

private theorem three_pow_ge : ∀ r : ℕ, 2 ≤ r → r + 3 ≤ 3 ^ r
  | 0, hr => by omega
  | 1, hr => by omega
  | 2, _ => by norm_num
  | r + 3, _ => by
    have ih := three_pow_ge (r + 2) (by omega)
    rw [pow_succ]; omega

private theorem two_pow_ge : ∀ r : ℕ, 3 ≤ r → r + 2 ≤ 2 ^ r
  | 0, hr => by omega
  | 1, hr => by omega
  | 2, hr => by omega
  | 3, _ => by norm_num
  | r + 4, _ => by
    have ih := two_pow_ge (r + 3) (by omega)
    rw [pow_succ]; omega

private theorem exp_bound_qadic {q f r j : ℕ} (hq : Nat.Prime q) (hj : 3 ≤ j)
    (hcase : (5 ≤ q ∧ 1 ≤ f) ∨ (q = 3 ∧ 2 ≤ f) ∨ (q = 2 ∧ 2 ≤ f))
    (hr : q ^ r ∣ j * (j - 1)) :
    r + 1 ≤ (if q = 2 then 1 else 0) + f * ((j + 1) / 2 - 1) := by
  have hle_j : q ^ r ≤ j := pow_dvd_consec_le hq hj hr
  have hhalf : 1 ≤ (j + 1) / 2 - 1 := by omega
  rcases hcase with ⟨hq5, hf1⟩ | ⟨rfl, hf2⟩ | ⟨rfl, hf2⟩
  · have hqne2 : ¬ (q = 2) := by omega
    rw [if_neg hqne2, Nat.zero_add]
    have hstep : r + 1 ≤ (j + 1) / 2 - 1 := by
      rcases Nat.eq_zero_or_pos r with rfl | hr1
      · omega
      · have h5r : 5 ^ r ≤ q ^ r := Nat.pow_le_pow_left hq5 r
        have h5 : 2 * r + 3 ≤ 5 ^ r := five_pow_ge r hr1
        omega
    exact le_trans hstep (Nat.le_mul_of_pos_left _ hf1)
  · rw [if_neg (by norm_num), Nat.zero_add]
    have hstep : r + 1 ≤ 2 * ((j + 1) / 2 - 1) := by
      by_cases hr2 : 2 ≤ r
      · have h3 := three_pow_ge r hr2
        omega
      · omega
    exact le_trans hstep (Nat.mul_le_mul_right _ hf2)
  · rw [if_pos rfl]
    have hstep : r ≤ 2 * ((j + 1) / 2 - 1) := by
      by_cases hr3 : 3 ≤ r
      · have h2 := two_pow_ge r hr3
        omega
      · omega
    have hmul : 2 * ((j + 1) / 2 - 1) ≤ f * ((j + 1) / 2 - 1) :=
      Nat.mul_le_mul_right _ hf2
    omega

/-! ## 3. Generic q-adic kill for `seqC a k` -/

/-- `(a - 1) ∣ seqC a k - 1`, immediately killing `seqC a k = -1` for all `a ≥ 4`. -/
theorem seqC_ne_neg_one_of_four_le {a : ℕ} (ha : 4 ≤ a) (k : ℕ) :
    seqC (a : ℤ) k ≠ -1 := by
  intro hm1
  have hdvd : ((a : ℤ) - 1) ∣ seqC (a : ℤ) k - 1 := by
    rw [seqC_eq_binomTransform, binomTransform, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, seqU_zero, add_sub_cancel_right]
    apply Finset.dvd_sum
    intro j _
    have h1 := seqU_dvd (a : ℤ) (j + 1) (by omega)
    have h2 : ((a : ℤ) - 1) ∣ ((a : ℤ) - 1) ^ ((j + 1 + 1) / 2) :=
      dvd_pow_self _ (by omega)
    exact dvd_mul_of_dvd_right (dvd_trans h2 h1) _
  rw [hm1] at hdvd
  have hdvd2 : ((a : ℤ) - 1) ∣ 2 := by
    have hneg : ((a : ℤ) - 1) ∣ -2 := by simpa using hdvd
    exact dvd_neg.mp hneg
  have hle := Int.le_of_dvd (by omega : (0 : ℤ) < 2) hdvd2
  omega

/-- Generic `q`-adic kill for `seqC a k = 1` (`k ≥ 2`) under any of:
    `(q ≥ 5, q ∣ a - 1)`, `(q = 3, 9 ∣ a - 1)`, or `(q = 2, 4 ∣ a - 1)`. -/
theorem seqC_ne_one_of_qadic {a k q e : ℕ} (ha : 4 ≤ a) (hk : 2 ≤ k)
    (hq : Nat.Prime q) (hcase : (5 ≤ q ∧ e = 1) ∨ (q = 3 ∧ e = 2) ∨ (q = 2 ∧ e = 2))
    (hqe : q ^ e ∣ a - 1) :
    seqC (a : ℤ) k ≠ 1 := by
  intro hk1
  set m := k - 2
  have hkm : k = m + 2 := by omega
  rw [hkm] at hk1
  -- Extract exact q-parts of (a - 1) and (m + 2) * (m + 1).
  obtain ⟨f, d', hd_eq, hndvd_d'⟩ := exists_prime_pow_mul_not_dvd hq (a - 1) (by omega)
  have hef : e ≤ f := le_of_pow_dvd_pow_mul_not_dvd hq hndvd_d' (hd_eq ▸ hqe)
  have hcase_f : (5 ≤ q ∧ 1 ≤ f) ∨ (q = 3 ∧ 2 ≤ f) ∨ (q = 2 ∧ 2 ≤ f) := by
    rcases hcase with ⟨h1, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨h1, by omega⟩
    · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
    · exact Or.inr (Or.inr ⟨rfl, by omega⟩)
  obtain ⟨t, w, hw_eq, hndvd_w⟩ :=
    exists_prime_pow_mul_not_dvd hq ((m + 2) * (m + 1)) (Nat.mul_pos (by omega) (by omega))
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hdZ : (a : ℤ) - 1 = (q : ℤ) ^ f * (d' : ℤ) := by
    have hnat : (a - 1 : ℕ) = q ^ f * d' := hd_eq
    have hcast : ((a - 1 : ℕ) : ℤ) = ((q ^ f * d' : ℕ) : ℤ) := congrArg Nat.cast hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ a)] at hcast
    exact hcast
  have hqfd : (q : ℤ) ^ f ∣ (a : ℤ) - 1 := ⟨(d' : ℤ), hdZ⟩
  -- Multiply seqC_add_two_split by 2: leading term equals sum of j >= 3 terms.
  have hsplit := seqC_add_two_split (a : ℤ) m
  rw [hk1] at hsplit
  have h2choose : (2 : ℤ) * (Nat.choose (m + 2) 2 : ℤ)
      = ((m + 2 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ) := by
    exact_mod_cast two_mul_choose_two m
  have hlead_eq : ((m + 2 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ) * ((a : ℤ) - 1) * (a : ℤ)
      = ∑ i ∈ Finset.range m,
          2 * (Nat.choose (m + 2) (i + 3) : ℤ) * seqU (a : ℤ) (i + 3) := by
    have h2s : (2 : ℤ) * (Nat.choose (m + 2) 2 : ℤ) * ((a : ℤ) - 1) * (a : ℤ)
        = (2 : ℤ) * ∑ i ∈ Finset.range m,
            (Nat.choose (m + 2) (i + 3) : ℤ) * seqU (a : ℤ) (i + 3) := by
      linear_combination 2 * hsplit
    rw [h2choose, Finset.mul_sum] at h2s
    refine h2s.trans (Finset.sum_congr rfl fun i _ => by ring)
  -- Every j = i + 3 term in the sum is divisible by q^(t + f + 1).
  have hsum_dvd : (q : ℤ) ^ (t + f + 1)
      ∣ ∑ i ∈ Finset.range m,
          2 * (Nat.choose (m + 2) (i + 3) : ℤ) * seqU (a : ℤ) (i + 3) := by
    apply Finset.dvd_sum
    intro i _
    set j := i + 3
    have hj3 : 3 ≤ j := by omega
    have hj_pred : j - 1 = i + 2 := by omega
    obtain ⟨r, s, hrs, hndvd_s⟩ :=
      exists_prime_pow_mul_not_dvd hq (j * (j - 1)) (Nat.mul_pos (by omega) (by omega))
    have hch : j * (j - 1) * Nat.choose (m + 2) j
        = (m + 2) * (m + 1) * Nat.choose m (i + 1) := by
      rw [hj_pred]; exact choose_mul_pair m (i + 1)
    have hchZ : ((j * (j - 1) : ℕ) : ℤ) * (Nat.choose (m + 2) j : ℤ)
        = (((m + 2) * (m + 1) : ℕ) : ℤ) * (Nat.choose m (i + 1) : ℤ) := by
      exact_mod_cast hch
    have hident : (q : ℤ) ^ r * ((s : ℤ) * (2 * (Nat.choose (m + 2) j : ℤ) * seqU (a : ℤ) j))
        = 2 * (((m + 2) * (m + 1) : ℕ) : ℤ) * seqU (a : ℤ) j * (Nat.choose m (i + 1) : ℤ) := by
      have hrsZ : ((j * (j - 1) : ℕ) : ℤ) = (q : ℤ) ^ r * (s : ℤ) := by exact_mod_cast hrs
      linear_combination 2 * seqU (a : ℤ) j * hchZ
        - 2 * (Nat.choose (m + 2) j : ℤ) * seqU (a : ℤ) j * hrsZ
    set eps : ℕ := if q = 2 then 1 else 0
    have hdvd_2 : (q : ℤ) ^ eps ∣ (2 : ℤ) := by
      by_cases hq2 : q = 2
      · subst hq2; simp only [eps, if_pos rfl, pow_one]; exact dvd_refl _
      · simp only [eps, if_neg hq2, pow_zero]; exact one_dvd _
    have hdvd_m : (q : ℤ) ^ t ∣ (((m + 2) * (m + 1) : ℕ) : ℤ) :=
      ⟨(w : ℤ), by exact_mod_cast hw_eq⟩
    have hdvd_u : (q : ℤ) ^ (f * ((j + 1) / 2)) ∣ seqU (a : ℤ) j := by
      have hu1 := seqU_dvd (a : ℤ) j (by omega)
      have hu2 : ((q : ℤ) ^ f) ^ ((j + 1) / 2) ∣ ((a : ℤ) - 1) ^ ((j + 1) / 2) :=
        pow_dvd_pow_of_dvd hqfd _
      rw [← pow_mul] at hu2
      exact dvd_trans hu2 hu1
    have hdvd_rhs : (q : ℤ) ^ (eps + t + f * ((j + 1) / 2))
        ∣ 2 * (((m + 2) * (m + 1) : ℕ) : ℤ) * seqU (a : ℤ) j * (Nat.choose m (i + 1) : ℤ) := by
      rw [pow_add, pow_add]
      exact dvd_mul_of_dvd_left (mul_dvd_mul (mul_dvd_mul hdvd_2 hdvd_m) hdvd_u) _
    have hexp_le : r + (t + f + 1) ≤ eps + t + f * ((j + 1) / 2) := by
      have hqr : q ^ r ∣ j * (j - 1) := ⟨s, hrs⟩
      have hb := exp_bound_qadic hq hj3 hcase_f hqr
      have hmul_eq : f * ((j + 1) / 2) = f * ((j + 1) / 2 - 1) + f := by
        have h1 : 1 ≤ (j + 1) / 2 := by omega
        calc f * ((j + 1) / 2) = f * (((j + 1) / 2 - 1) + 1) := by congr 1; omega
          _ = f * ((j + 1) / 2 - 1) + f := by ring
      dsimp only [eps]
      omega
    have hdvd_lhs : (q : ℤ) ^ (r + (t + f + 1))
        ∣ (q : ℤ) ^ r * ((s : ℤ) * (2 * (Nat.choose (m + 2) j : ℤ) * seqU (a : ℤ) j)) := by
      rw [hident]
      exact dvd_trans (pow_dvd_pow (q : ℤ) hexp_le) hdvd_rhs
    obtain ⟨c, hc⟩ := hdvd_lhs
    rw [pow_add, mul_assoc] at hc
    have hcancel : (s : ℤ) * (2 * (Nat.choose (m + 2) j : ℤ) * seqU (a : ℤ) j)
        = (q : ℤ) ^ (t + f + 1) * c := by
      apply mul_left_cancel₀ (pow_ne_zero r hq0)
      linear_combination hc
    have hcop_s : IsCoprime ((q : ℤ) ^ (t + f + 1)) (s : ℤ) :=
      (isCoprime_of_prime_not_dvd hq (fun h => hndvd_s (Int.ofNat_dvd.mp h))).pow_left
    exact dvd_of_isCoprime_mul_left hcop_s ⟨c, hcancel⟩
  -- Contradiction: q^(t + f + 1) divides q^(t + f) * (w * d' * a), forcing q ∣ w * d' * a.
  rw [← hlead_eq] at hsum_dvd
  have hlead_fac : ((m + 2 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ) * ((a : ℤ) - 1) * (a : ℤ)
      = (q : ℤ) ^ (t + f) * ((w : ℤ) * (d' : ℤ) * (a : ℤ)) := by
    have hwZ : ((m + 2 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ) = (q : ℤ) ^ t * (w : ℤ) := by
      exact_mod_cast hw_eq
    rw [hwZ, hdZ, pow_add]; ring
  rw [hlead_fac] at hsum_dvd
  obtain ⟨c, hc⟩ := hsum_dvd
  rw [pow_succ, mul_assoc] at hc
  have hq_prod : (q : ℤ) ∣ (w : ℤ) * (d' : ℤ) * (a : ℤ) :=
    ⟨c, by
      apply mul_left_cancel₀ (pow_ne_zero (t + f) hq0)
      linear_combination hc⟩
  have hq_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hndvd_a : ¬ ((q : ℤ) ∣ (a : ℤ)) := by
    intro ⟨u, hu⟩
    have hq_d : (q : ℤ) ∣ (a : ℤ) - 1 :=
      dvd_trans (dvd_pow_self (q : ℤ) (by
        rcases hcase_f with ⟨_, hf⟩ | ⟨_, hf⟩ | ⟨_, hf⟩ <;> omega)) hqfd
    obtain ⟨v, hv⟩ := hq_d
    have h1 : (q : ℤ) ∣ 1 := ⟨u - v, by linear_combination hu - hv⟩
    have hle := Int.le_of_dvd (by omega : (0 : ℤ) < 1) h1
    have hq2 : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq.two_le
    omega
  rcases hq_int.dvd_or_dvd hq_prod with hwd | ha_dvd
  · rcases hq_int.dvd_or_dvd hwd with hw_dvd | hd_dvd
    · exact hndvd_w (Int.ofNat_dvd.mp hw_dvd)
    · exact hndvd_d' (Int.ofNat_dvd.mp hd_dvd)
  · exact hndvd_a ha_dvd

/-! ## 4. Complete classification of `a ≥ 3` & universal aligned closure -/

private theorem exists_two_three_pow :
    ∀ n : ℕ, 1 ≤ n → (∀ q : ℕ, Nat.Prime q → 5 ≤ q → ¬ (q ∣ n)) →
      ∃ r s : ℕ, n = 2 ^ r * 3 ^ s := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hno
    rcases eq_or_lt_of_le hn with rfl | hn2
    · exact ⟨0, 0, by norm_num⟩
    · set p := Nat.minFac n
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hpn : p ∣ n := Nat.minFac_dvd n
      have hlt5 : p < 5 := by
        by_contra hge
        exact hno p hp (by omega) hpn
      obtain ⟨n', hn'eq⟩ := hpn
      have hn'pos : 1 ≤ n' := by
        rcases Nat.eq_zero_or_pos n' with rfl | hpos
        · rw [Nat.mul_zero] at hn'eq; omega
        · exact hpos
      have hn'lt : n' < n := by
        rw [hn'eq]
        calc n' = 1 * n' := (Nat.one_mul n').symm
          _ < p * n' := Nat.mul_lt_mul_of_pos_right hp.one_lt (by omega)
      have hno' : ∀ q : ℕ, Nat.Prime q → 5 ≤ q → ¬ (q ∣ n') :=
        fun q hq hq5 hqn' => hno q hq hq5 (dvd_trans hqn' ⟨p, by rw [hn'eq, mul_comm]⟩)
      obtain ⟨r, s, hrs⟩ := ih n' hn'lt hn'pos hno'
      have hp2 : 2 ≤ p := hp.two_le
      have hpcases : p = 2 ∨ p = 3 ∨ p = 4 := by omega
      rcases hpcases with hp_eq | hp_eq | hp_eq
      · refine ⟨r + 1, s, ?_⟩
        rw [hn'eq, hp_eq, hrs, pow_succ]; ring
      · refine ⟨r, s + 1, ?_⟩
        rw [hn'eq, hp_eq, hrs, pow_succ]; ring
      · rw [hp_eq] at hp; norm_num at hp

theorem exists_qadic_witness {a : ℕ} (ha : 3 ≤ a) (h3 : a ≠ 3) (h4 : a ≠ 4) (h7 : a ≠ 7) :
    (∃ q : ℕ, Nat.Prime q ∧ 5 ≤ q ∧ q ∣ a - 1) ∨
    9 ∣ a - 1 ∨
    4 ∣ a - 1 := by
  by_contra hnone
  have hno5 : ∀ q : ℕ, Nat.Prime q → 5 ≤ q → ¬ (q ∣ a - 1) :=
    fun q hq hq5 hd => hnone (Or.inl ⟨q, hq, hq5, hd⟩)
  have hno9 : ¬ (9 ∣ a - 1) := fun h => hnone (Or.inr (Or.inl h))
  have hno4 : ¬ (4 ∣ a - 1) := fun h => hnone (Or.inr (Or.inr h))
  obtain ⟨r, s, hrs⟩ := exists_two_three_pow (a - 1) (by omega) hno5
  have hr2 : r ≤ 1 := by
    by_contra hr
    apply hno4
    rw [hrs]
    exact dvd_mul_of_dvd_left
      (dvd_trans (by norm_num : (4 : ℕ) ∣ 2 ^ 2) (pow_dvd_pow 2 (by omega : 2 ≤ r))) _
  have hs2 : s ≤ 1 := by
    by_contra hs
    apply hno9
    rw [hrs]
    exact dvd_mul_of_dvd_right
      (dvd_trans (by norm_num : (9 : ℕ) ∣ 3 ^ 2) (pow_dvd_pow 3 (by omega : 2 ≤ s))) _
  have hrc : r = 0 ∨ r = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases hrc with rfl | rfl <;> rcases hsc with rfl | rfl <;> (norm_num at hrs; omega)

/-- Universal recurrence kill: `seqC a k ≠ ±1` for ALL `a ≥ 3` and ALL `k ≥ 2`. -/
theorem seqC_ne_pm_one_all {a k : ℕ} (ha : 3 ≤ a) (hk : 2 ≤ k) :
    seqC (a : ℤ) k ≠ 1 ∧ seqC (a : ℤ) k ≠ -1 := by
  by_cases h3 : a = 3
  · subst h3; exact seqC_three_ne_pm_one hk
  by_cases h4 : a = 4
  · subst h4; exact seqC_four_ne_pm_one hk
  by_cases h7 : a = 7
  · subst h7; exact seqC_seven_ne_pm_one hk
  have ha4 : 4 ≤ a := by omega
  refine ⟨?_, seqC_ne_neg_one_of_four_le ha4 k⟩
  rcases exists_qadic_witness ha h3 h4 h7 with ⟨q, hq, hq5, hqd⟩ | h9 | h4d
  · exact seqC_ne_one_of_qadic ha4 hk hq (Or.inl ⟨hq5, rfl⟩) (by simpa using hqd)
  · exact seqC_ne_one_of_qadic ha4 hk Nat.prime_three (Or.inr (Or.inl ⟨rfl, rfl⟩))
      (by simpa using h9)
  · exact seqC_ne_one_of_qadic ha4 hk Nat.prime_two (Or.inr (Or.inr ⟨rfl, rfl⟩))
      (by simpa using h4d)

/-- Universal aligned-solution kill: no aligned H1 solution exists for any `a ≥ 3`, `k ≥ 2`. -/
theorem aligned_impossible {a b k : ℕ} (ha : 3 ≤ a) (hk : 2 ≤ k)
    (haligned : ∃ ζ : QuadElt, QuadElt.norm (rOf a) (sOf a) ζ = 1 ∧
      (gammaElt a b = QuadElt.mul (rOf a) (sOf a) ζ
          (QuadElt.mul (rOf a) (sOf a) (gamma1 a)
            (powElt (rOf a) (sOf a) (alphaBar a) k)) ∨
       QuadElt.conj (rOf a) (gammaElt a b)
         = QuadElt.mul (rOf a) (sOf a) ζ
          (QuadElt.mul (rOf a) (sOf a) (gamma1 a)
            (powElt (rOf a) (sOf a) (alphaBar a) k)))) :
    False := by
  have hy := aligned_yCoeff_eq_pm_one ha b k haligned
  have heq : yCoeff a k = seqC (a : ℤ) k :=
    eq_seqC (yCoeff_zero a) (yCoeff_one a) (yCoeff_succ_succ a) k
  have hne := seqC_ne_pm_one_all ha hk
  rw [heq] at hy
  rcases hy with h1 | hm1
  · exact hne.1 h1
  · exact hne.2 hm1

/-! ## 5. Prime-power closure (all `a = p^e ≥ 3`) & `a = 6` end-to-end closure -/

/-- Unconditional H1 closure for EVERY prime power `a = p^e ≥ 3` and ALL odd `M = 2k + 1 ≥ 5`. -/
theorem prime_power_impossible {a b k p e : ℕ} (ha : 3 ≤ a) (hk : 2 ≤ k)
    (hp : Nat.Prime p) (he : 1 ≤ e) (hape : a = p ^ e)
    (hsol : ((a : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * a + 1)
        = 4 * (a : ℤ) ^ (2 * k + 1)) :
    False :=
  aligned_impossible ha hk (aligned_eq_of_prime_power ha hp he hape hsol)

/-- End-to-end unconditional H1 closure for composite base `a = 6`, all odd `M = 2k + 1 ≥ 5`. -/
theorem six_impossible {b k : ℕ} (hk : 2 ≤ k)
    (hsol : ((6 : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * 6 + 1)
        = 4 * (6 : ℤ) ^ (2 * k + 1)) :
    False :=
  aligned_impossible (a := 6) (by omega) hk (six_implies_aligned b k hsol)


end GoormaghtighQAdic

/- ===== assembly section: composite_helpers (composite_helpers.lean) ===== -/

/-!
# Composite-base certificate helpers for Track B (`a ∈ [6, 39]`)

Zero `sorry`, zero `nlinarith`, standard axioms only.

Exports:
  1. `nonprincipal_modIdeal_of_reduced`: universal 2-basis-vector Gauss-reduction
     non-principality proof for any `modIdeal a KN hKN CK hCK`.
  2. `two_prime_aligned_of_kill` & `three_prime_aligned_of_kill`: CRT + prime-split
     dispatchers turning non-aligned kills into unconditional `False` via `aligned_impossible`.
  3. `two_prime_ruleA_impossible`: one-shot Rule A closer for 2-prime-power bases.
  4. `two_prime_ruleB_prime_impossible` & `two_prime_ruleB_two_primes_impossible`:
     one-shot Rule B closers for odd prime-power or 2-prime-factor orders `t`.
-/

namespace GoormaghtighCompositeHelpers

open GoormaghtighSmallBases
open GoormaghtighQuadBridge
open GoormaghtighHensel
open GoormaghtighQAdic

/-! ## 1. Universal 2-basis-vector non-principality lemma -/

/-- Universal Gauss-reduction non-principality proof for `modIdeal a KN hKN CK hCK`.
    Only checks the two `ℤ`-basis generators `⟨KN, 0⟩` (via `hμ_mem`) and `⟨-CK, 1⟩`
    (via `hτ2_eq`, `hτ2_mem`) against the reduced primitive ideal `modIdeal a JN _ CJ _`. -/
theorem nonprincipal_modIdeal_of_reduced {a KN JN : ℕ} (ha : 3 ≤ a)
    (hKN : 0 < KN) (hJN1 : 1 < JN)
    (hJNlt : 4 * (JN : ℤ) < ((a : ℤ) - 1) * (3 * a + 1))
    {CK CJ : ℤ} (hCK : (KN : ℤ) ∣ polyA a CK) (hCJ : (JN : ℤ) ∣ polyA a CJ)
    {μ τ2 : QuadElt}
    (hμ_norm : QuadElt.norm (rOf a) (sOf a) μ = (KN : ℤ) * (JN : ℤ))
    (hμ_mem : (JN : ℤ) ∣ phi CJ μ)
    (hτ2_eq : QuadElt.mul (rOf a) (sOf a) μ ⟨-CK, 1⟩ = QuadElt.smul (KN : ℤ) τ2)
    (hτ2_mem : (JN : ℤ) ∣ phi CJ τ2) :
    ¬ (modIdeal a KN hKN CK hCK).IsPrincipal := by
  refine nonprincipal_of_cert ha
    (modIdeal a KN hKN CK hCK) (modIdeal a JN (by omega) CJ hCJ)
    μ ⟨(KN : ℤ), 0⟩ ?_ ?_ ?_ hJN1 hJNlt
  · intro h0
    have hx := congrArg QuadElt.x h0
    dsimp only at hx
    omega
  · dsimp only [modIdeal]
    rw [hμ_norm]
    dsimp [QuadElt.norm]
    ring
  · intro α hα
    dsimp only [modIdeal] at hα ⊢
    obtain ⟨k, hk⟩ := hα
    refine ⟨QuadElt.add (QuadElt.smul k μ) (QuadElt.smul α.y τ2), ?_, ?_⟩
    · have hlin : phi CJ (QuadElt.add (QuadElt.smul k μ) (QuadElt.smul α.y τ2))
          = k * phi CJ μ + α.y * phi CJ τ2 := by
        dsimp [phi, QuadElt.add, QuadElt.smul]; ring
      rw [hlin]
      exact dvd_add (dvd_mul_of_dvd_right hμ_mem k) (dvd_mul_of_dvd_right hτ2_mem α.y)
    · have hτx := congrArg QuadElt.x hτ2_eq
      have hτy := congrArg QuadElt.y hτ2_eq
      dsimp [QuadElt.mul, QuadElt.smul] at hτx hτy
      dsimp [phi] at hk
      apply QuadElt.ext
      · dsimp [QuadElt.mul, QuadElt.add, QuadElt.smul]
        linear_combination μ.x * hk + α.y * hτx
      · dsimp [QuadElt.mul, QuadElt.add, QuadElt.smul]
        linear_combination μ.y * hk + α.y * hτy

/-! ## 2. CRT helper & 2-prime / 3-prime split dispatchers -/

theorem crt_combine_two {a M D1 D2 : ℕ} (hM : 1 ≤ M)
    (hD1 : D1 ∣ a) (hD2 : D2 ∣ a) (hcop : Nat.Coprime D1 D2)
    {c1 c2 : ℤ}
    (hpoly1 : (D1 : ℤ) ^ M ∣ polyA a c1) (hcongr1 : (D1 : ℤ) ∣ c1 - root0 a)
    (hpoly2 : (D2 : ℤ) ^ M ∣ polyA a c2) (hcongr2 : (D2 : ℤ) ∣ c2 - root0 a) :
    ∃ C : ℤ, ((D1 * D2 : ℕ) : ℤ) ^ M ∣ polyA a C ∧
      ((D1 * D2 : ℕ) : ℤ) ∣ C - root0 a ∧
      (D1 : ℤ) ^ M ∣ C - c1 ∧ (D2 : ℤ) ^ M ∣ C - c2 := by
  have hcopZ : IsCoprime (D1 : ℤ) (D2 : ℤ) := hcop.isCoprime
  have hcopM : IsCoprime ((D1 : ℤ) ^ M) ((D2 : ℤ) ^ M) := hcopZ.pow_left.pow_right
  obtain ⟨C, hC_poly, hC_c1, hC_c2, _⟩ := crt_lift hcopM hpoly1 hpoly2
    (isCoprime_pow_polyDerivA hD1 hcongr1 M)
    (isCoprime_pow_polyDerivA hD2 hcongr2 M)
  refine ⟨C, ?_, ?_, hC_c1, hC_c2⟩
  · push_cast; rw [mul_pow]; exact hC_poly
  · have h1 : (D1 : ℤ) ∣ C - root0 a := by
      have h1' : (D1 : ℤ) ∣ C - c1 :=
        dvd_trans (dvd_pow_self (D1 : ℤ) (by omega)) hC_c1
      simpa only [sub_add_sub_cancel] using dvd_add h1' hcongr1
    have h2 : (D2 : ℤ) ∣ C - root0 a := by
      have h2' : (D2 : ℤ) ∣ C - c2 :=
        dvd_trans (dvd_pow_self (D2 : ℤ) (by omega)) hC_c2
      simpa only [sub_add_sub_cancel] using dvd_add h2' hcongr2
    push_cast
    exact mul_dvd_of_isCoprime hcopZ h1 h2

private theorem dvd_phi_conj_transfer {a M : ℕ} {D C c : ℤ} {α : QuadElt}
    (hC : D ^ M ∣ C - c) (h : D ^ M ∣ phi (conjRoot a c) α) :
    D ^ M ∣ phi (conjRoot a C) α := by
  have hbar : D ^ M ∣ conjRoot a C - conjRoot a c := by
    have heq : conjRoot a C - conjRoot a c = -(C - c) := by dsimp [conjRoot]; ring
    rw [heq]; exact dvd_neg.mpr hC
  exact (dvd_phi_iff_of_congr hbar α).mpr h

/-- Universal 2-prime-power dispatcher (`a = p1^e1 * p2^e2`):
    supplying kills for `(A+, B-)` and `(A-, B+)` closes `a` for all `k ≥ 2`. -/
theorem two_prime_aligned_of_kill {a b k p1 e1 p2 e2 : ℕ}
    (ha : 3 ≤ a) (hk : 2 ≤ k)
    (hp1 : Nat.Prime p1) (he1 : 1 ≤ e1)
    (hp2 : Nat.Prime p2) (he2 : 1 ≤ e2)
    (hcop : Nat.Coprime (p1 ^ e1) (p2 ^ e2))
    (ha_eq : a = p1 ^ e1 * p2 ^ e2)
    (hsol : ((a : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * a + 1)
        = 4 * (a : ℤ) ^ (2 * k + 1))
    (hkill_pos : ∀ CA CB : ℤ,
      ((p1 ^ e1 : ℕ) : ℤ) ^ (2 * k + 1) ∣ polyA a CA →
      ((p1 ^ e1 : ℕ) : ℤ) ∣ CA - root0 a →
      ((p2 ^ e2 : ℕ) : ℤ) ^ (2 * k + 1) ∣ polyA a CB →
      ((p2 ^ e2 : ℕ) : ℤ) ∣ CB - root0 a →
      ((p1 ^ e1 : ℕ) : ℤ) ^ (2 * k + 1) ∣ phi CA (gammaElt a b) →
      ((p2 ^ e2 : ℕ) : ℤ) ^ (2 * k + 1) ∣ phi (conjRoot a CB) (gammaElt a b) →
      False)
    (hkill_neg : ∀ CA CB : ℤ,
      ((p1 ^ e1 : ℕ) : ℤ) ^ (2 * k + 1) ∣ polyA a CA →
      ((p1 ^ e1 : ℕ) : ℤ) ∣ CA - root0 a →
      ((p2 ^ e2 : ℕ) : ℤ) ^ (2 * k + 1) ∣ polyA a CB →
      ((p2 ^ e2 : ℕ) : ℤ) ∣ CB - root0 a →
      ((p1 ^ e1 : ℕ) : ℤ) ^ (2 * k + 1) ∣ phi (conjRoot a CA) (gammaElt a b) →
      ((p2 ^ e2 : ℕ) : ℤ) ^ (2 * k + 1) ∣ phi CB (gammaElt a b) →
      False) :
    False := by
  set A := p1 ^ e1
  set B := p2 ^ e2
  set M := 2 * k + 1
  have hAa : A ∣ a := ⟨B, ha_eq⟩
  have hBa : B ∣ a := ⟨A, by rw [ha_eq, Nat.mul_comm]⟩
  obtain ⟨cA, hcA_poly, hcA_congr⟩ := hensel_lift hAa M
  obtain ⟨cB, hcB_poly, hcB_congr⟩ := hensel_lift hBa M
  have hA_cast : (A : ℤ) ^ M = (p1 : ℤ) ^ (e1 * M) := by
    dsimp only [A]; push_cast; rw [← pow_mul]
  have hB_cast : (B : ℤ) ^ M = (p2 : ℤ) ^ (e2 * M) := by
    dsimp only [B]; push_cast; rw [← pow_mul]
  have hAsplit : (A : ℤ) ^ M ∣ phi cA (gammaElt a b) ∨
      (A : ℤ) ^ M ∣ phi (conjRoot a cA) (gammaElt a b) := by
    rw [hA_cast]
    exact gamma_split_at_prime hp1 he1 hAa hsol
      (by rwa [← hA_cast])
      (dvd_trans (by exact_mod_cast dvd_pow_self p1 (by omega)) hcA_congr)
  have hBsplit : (B : ℤ) ^ M ∣ phi cB (gammaElt a b) ∨
      (B : ℤ) ^ M ∣ phi (conjRoot a cB) (gammaElt a b) := by
    rw [hB_cast]
    exact gamma_split_at_prime hp2 he2 hBa hsol
      (by rwa [← hB_cast])
      (dvd_trans (by exact_mod_cast dvd_pow_self p2 (by omega)) hcB_congr)
  obtain ⟨C, hC_poly', hC_congr', hC_cA, hC_cB⟩ :=
    crt_combine_two (by omega) hAa hBa hcop hcA_poly hcA_congr hcB_poly hcB_congr
  have hC_poly : (a : ℤ) ^ M ∣ polyA a C := by nth_rewrite 1 [ha_eq]; exact hC_poly'
  have hC_congr : (a : ℤ) ∣ C - root0 a := by nth_rewrite 1 [ha_eq]; exact hC_congr'
  have hcopM : IsCoprime ((A : ℤ) ^ M) ((B : ℤ) ^ M) := hcop.isCoprime.pow_left.pow_right
  have haM : (a : ℤ) ^ M = (A : ℤ) ^ M * (B : ℤ) ^ M := by
    rw [ha_eq]; push_cast; rw [mul_pow]
  rcases hAsplit with hAp | hAn
  · rcases hBsplit with hBp | hBn
    · have h1 : (A : ℤ) ^ M ∣ phi C (gammaElt a b) := (dvd_phi_iff_of_congr hC_cA _).mpr hAp
      have h2 : (B : ℤ) ^ M ∣ phi C (gammaElt a b) := (dvd_phi_iff_of_congr hC_cB _).mpr hBp
      have ha_phi : (a : ℤ) ^ M ∣ phi C (gammaElt a b) := by
        rw [haM]; exact mul_dvd_of_isCoprime hcopM h1 h2
      obtain ⟨ζ, hζN, hζeq⟩ := aligned_eq_of_dvd_phi_pos ha hsol hC_poly hC_congr ha_phi
      exact aligned_impossible ha hk ⟨ζ, hζN, Or.inl hζeq⟩
    · exact hkill_pos cA cB hcA_poly hcA_congr hcB_poly hcB_congr hAp hBn
  · rcases hBsplit with hBp | hBn
    · exact hkill_neg cA cB hcA_poly hcA_congr hcB_poly hcB_congr hAn hBp
    · have h1 := dvd_phi_conj_transfer hC_cA hAn
      have h2 := dvd_phi_conj_transfer hC_cB hBn
      have ha_phi : (a : ℤ) ^ M ∣ phi (conjRoot a C) (gammaElt a b) := by
        rw [haM]; exact mul_dvd_of_isCoprime hcopM h1 h2
      obtain ⟨ζ, hζN, hζeq⟩ := aligned_eq_of_dvd_phi_neg ha hsol hC_poly hC_congr ha_phi
      exact aligned_impossible ha hk ⟨ζ, hζN, Or.inr hζeq⟩

/-- Universal 3-prime-power dispatcher (`a = p1^e1 * p2^e2 * p3^e3`, used for `a = 30`):
    kills the 3 singleton-vs-pair non-aligned splits (both orientations each). -/
theorem three_prime_aligned_of_kill {a b k p1 e1 p2 e2 p3 e3 : ℕ}
    (ha : 3 ≤ a) (hk : 2 ≤ k)
    (hp1 : Nat.Prime p1) (he1 : 1 ≤ e1)
    (hp2 : Nat.Prime p2) (he2 : 1 ≤ e2)
    (hp3 : Nat.Prime p3) (he3 : 1 ≤ e3)
    (hcop12 : Nat.Coprime (p1 ^ e1) (p2 ^ e2))
    (hcop13 : Nat.Coprime (p1 ^ e1) (p3 ^ e3))
    (hcop23 : Nat.Coprime (p2 ^ e2) (p3 ^ e3))
    (ha_eq : a = p1 ^ e1 * p2 ^ e2 * p3 ^ e3)
    (hsol : ((a : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * a + 1)
        = 4 * (a : ℤ) ^ (2 * k + 1))
    (hkill1_pos : ∀ CA CB : ℤ,
      ((p1 ^ e1 : ℕ) : ℤ) ^ (2 * k + 1) ∣ polyA a CA →
      ((p1 ^ e1 : ℕ) : ℤ) ∣ CA - root0 a →
      ((p2 ^ e2 * p3 ^ e3 : ℕ) : ℤ) ^ (2 * k + 1) ∣ polyA a CB →
      ((p2 ^ e2 * p3 ^ e3 : ℕ) : ℤ) ∣ CB - root0 a →
      ((p1 ^ e1 : ℕ) : ℤ) ^ (2 * k + 1) ∣ phi CA (gammaElt a b) →
      ((p2 ^ e2 * p3 ^ e3 : ℕ) : ℤ) ^ (2 * k + 1) ∣ phi (conjRoot a CB) (gammaElt a b) →
      False)
    (hkill1_neg : ∀ CA CB : ℤ,
      ((p1 ^ e1 : ℕ) : ℤ) ^ (2 * k + 1) ∣ polyA a CA →
      ((p1 ^ e1 : ℕ) : ℤ) ∣ CA - root0 a →
      ((p2 ^ e2 * p3 ^ e3 : ℕ) : ℤ) ^ (2 * k + 1) ∣ polyA a CB →
      ((p2 ^ e2 * p3 ^ e3 : ℕ) : ℤ) ∣ CB - root0 a →
      ((p1 ^ e1 : ℕ) : ℤ) ^ (2 * k + 1) ∣ phi (conjRoot a CA) (gammaElt a b) →
      ((p2 ^ e2 * p3 ^ e3 : ℕ) : ℤ) ^ (2 * k + 1) ∣ phi CB (gammaElt a b) →
      False)
    (hkill2_pos : ∀ CA CB : ℤ,
      ((p2 ^ e2 : ℕ) : ℤ) ^ (2 * k + 1) ∣ polyA a CA →
      ((p2 ^ e2 : ℕ) : ℤ) ∣ CA - root0 a →
      ((p1 ^ e1 * p3 ^ e3 : ℕ) : ℤ) ^ (2 * k + 1) ∣ polyA a CB →
      ((p1 ^ e1 * p3 ^ e3 : ℕ) : ℤ) ∣ CB - root0 a →
      ((p2 ^ e2 : ℕ) : ℤ) ^ (2 * k + 1) ∣ phi CA (gammaElt a b) →
      ((p1 ^ e1 * p3 ^ e3 : ℕ) : ℤ) ^ (2 * k + 1) ∣ phi (conjRoot a CB) (gammaElt a b) →
      False)
    (hkill2_neg : ∀ CA CB : ℤ,
      ((p2 ^ e2 : ℕ) : ℤ) ^ (2 * k + 1) ∣ polyA a CA →
      ((p2 ^ e2 : ℕ) : ℤ) ∣ CA - root0 a →
      ((p1 ^ e1 * p3 ^ e3 : ℕ) : ℤ) ^ (2 * k + 1) ∣ polyA a CB →
      ((p1 ^ e1 * p3 ^ e3 : ℕ) : ℤ) ∣ CB - root0 a →
      ((p2 ^ e2 : ℕ) : ℤ) ^ (2 * k + 1) ∣ phi (conjRoot a CA) (gammaElt a b) →
      ((p1 ^ e1 * p3 ^ e3 : ℕ) : ℤ) ^ (2 * k + 1) ∣ phi CB (gammaElt a b) →
      False)
    (hkill3_pos : ∀ CA CB : ℤ,
      ((p3 ^ e3 : ℕ) : ℤ) ^ (2 * k + 1) ∣ polyA a CA →
      ((p3 ^ e3 : ℕ) : ℤ) ∣ CA - root0 a →
      ((p1 ^ e1 * p2 ^ e2 : ℕ) : ℤ) ^ (2 * k + 1) ∣ polyA a CB →
      ((p1 ^ e1 * p2 ^ e2 : ℕ) : ℤ) ∣ CB - root0 a →
      ((p3 ^ e3 : ℕ) : ℤ) ^ (2 * k + 1) ∣ phi CA (gammaElt a b) →
      ((p1 ^ e1 * p2 ^ e2 : ℕ) : ℤ) ^ (2 * k + 1) ∣ phi (conjRoot a CB) (gammaElt a b) →
      False)
    (hkill3_neg : ∀ CA CB : ℤ,
      ((p3 ^ e3 : ℕ) : ℤ) ^ (2 * k + 1) ∣ polyA a CA →
      ((p3 ^ e3 : ℕ) : ℤ) ∣ CA - root0 a →
      ((p1 ^ e1 * p2 ^ e2 : ℕ) : ℤ) ^ (2 * k + 1) ∣ polyA a CB →
      ((p1 ^ e1 * p2 ^ e2 : ℕ) : ℤ) ∣ CB - root0 a →
      ((p3 ^ e3 : ℕ) : ℤ) ^ (2 * k + 1) ∣ phi (conjRoot a CA) (gammaElt a b) →
      ((p1 ^ e1 * p2 ^ e2 : ℕ) : ℤ) ^ (2 * k + 1) ∣ phi CB (gammaElt a b) →
      False) :
    False := by
  set A1 := p1 ^ e1
  set A2 := p2 ^ e2
  set A3 := p3 ^ e3
  set M := 2 * k + 1
  have h1a : A1 ∣ a := ⟨A2 * A3, by rw [ha_eq]; ring⟩
  have h2a : A2 ∣ a := ⟨A1 * A3, by rw [ha_eq]; ring⟩
  have h3a : A3 ∣ a := ⟨A1 * A2, by rw [ha_eq]; ring⟩
  obtain ⟨c1, hc1_poly, hc1_congr⟩ := hensel_lift h1a M
  obtain ⟨c2, hc2_poly, hc2_congr⟩ := hensel_lift h2a M
  obtain ⟨c3, hc3_poly, hc3_congr⟩ := hensel_lift h3a M
  have h1_cast : (A1 : ℤ) ^ M = (p1 : ℤ) ^ (e1 * M) := by dsimp only [A1]; push_cast; rw [← pow_mul]
  have h2_cast : (A2 : ℤ) ^ M = (p2 : ℤ) ^ (e2 * M) := by dsimp only [A2]; push_cast; rw [← pow_mul]
  have h3_cast : (A3 : ℤ) ^ M = (p3 : ℤ) ^ (e3 * M) := by dsimp only [A3]; push_cast; rw [← pow_mul]
  have h1s : (A1 : ℤ) ^ M ∣ phi c1 (gammaElt a b) ∨
      (A1 : ℤ) ^ M ∣ phi (conjRoot a c1) (gammaElt a b) := by
    rw [h1_cast]
    exact gamma_split_at_prime hp1 he1 h1a hsol (by rwa [← h1_cast])
      (dvd_trans (by exact_mod_cast dvd_pow_self p1 (by omega)) hc1_congr)
  have h2s : (A2 : ℤ) ^ M ∣ phi c2 (gammaElt a b) ∨
      (A2 : ℤ) ^ M ∣ phi (conjRoot a c2) (gammaElt a b) := by
    rw [h2_cast]
    exact gamma_split_at_prime hp2 he2 h2a hsol (by rwa [← h2_cast])
      (dvd_trans (by exact_mod_cast dvd_pow_self p2 (by omega)) hc2_congr)
  have h3s : (A3 : ℤ) ^ M ∣ phi c3 (gammaElt a b) ∨
      (A3 : ℤ) ^ M ∣ phi (conjRoot a c3) (gammaElt a b) := by
    rw [h3_cast]
    exact gamma_split_at_prime hp3 he3 h3a hsol (by rwa [← h3_cast])
      (dvd_trans (by exact_mod_cast dvd_pow_self p3 (by omega)) hc3_congr)
  -- Pairwise CRT lifts for the three singleton-vs-pair splits and total lift.
  obtain ⟨C23, h23_poly, h23_congr, h23_2, h23_3⟩ :=
    crt_combine_two (by omega) h2a h3a hcop23 hc2_poly hc2_congr hc3_poly hc3_congr
  obtain ⟨C13, h13_poly, h13_congr, h13_1, h13_3⟩ :=
    crt_combine_two (by omega) h1a h3a hcop13 hc1_poly hc1_congr hc3_poly hc3_congr
  obtain ⟨C12, h12_poly, h12_congr, h12_1, h12_2⟩ :=
    crt_combine_two (by omega) h1a h2a hcop12 hc1_poly hc1_congr hc2_poly hc2_congr
  have h12a : A1 * A2 ∣ a := ⟨A3, ha_eq⟩
  obtain ⟨C, hC_poly', hC_congr', hC_12, hC_3⟩ :=
    crt_combine_two (by omega) h12a h3a (hcop13.mul_left hcop23)
      h12_poly h12_congr hc3_poly hc3_congr
  have hC_poly : (a : ℤ) ^ M ∣ polyA a C := by nth_rewrite 1 [ha_eq]; exact hC_poly'
  have hC_congr : (a : ℤ) ∣ C - root0 a := by nth_rewrite 1 [ha_eq]; exact hC_congr'
  have hcop12M : IsCoprime ((A1 : ℤ) ^ M) ((A2 : ℤ) ^ M) := hcop12.isCoprime.pow_left.pow_right
  have hcop13M : IsCoprime ((A1 : ℤ) ^ M) ((A3 : ℤ) ^ M) := hcop13.isCoprime.pow_left.pow_right
  have hcop23M : IsCoprime ((A2 : ℤ) ^ M) ((A3 : ℤ) ^ M) := hcop23.isCoprime.pow_left.pow_right
  have hcop12_3M : IsCoprime (((A1 * A2 : ℕ) : ℤ) ^ M) ((A3 : ℤ) ^ M) :=
    (hcop13.mul_left hcop23).isCoprime.pow_left.pow_right
  have hmul_pos := fun {D1 D2 : ℕ} {C12 c1' c2' : ℤ}
      (hcopM : IsCoprime ((D1 : ℤ) ^ M) ((D2 : ℤ) ^ M))
      (h1 : (D1 : ℤ) ^ M ∣ C12 - c1') (h2 : (D2 : ℤ) ^ M ∣ C12 - c2')
      (hm1 : (D1 : ℤ) ^ M ∣ phi c1' (gammaElt a b))
      (hm2 : (D2 : ℤ) ^ M ∣ phi c2' (gammaElt a b)) =>
    show ((D1 * D2 : ℕ) : ℤ) ^ M ∣ phi C12 (gammaElt a b) by
      push_cast; rw [mul_pow]
      exact mul_dvd_of_isCoprime hcopM
        ((dvd_phi_iff_of_congr h1 _).mpr hm1) ((dvd_phi_iff_of_congr h2 _).mpr hm2)
  have hmul_neg := fun {D1 D2 : ℕ} {C12 c1' c2' : ℤ}
      (hcopM : IsCoprime ((D1 : ℤ) ^ M) ((D2 : ℤ) ^ M))
      (h1 : (D1 : ℤ) ^ M ∣ C12 - c1') (h2 : (D2 : ℤ) ^ M ∣ C12 - c2')
      (hm1 : (D1 : ℤ) ^ M ∣ phi (conjRoot a c1') (gammaElt a b))
      (hm2 : (D2 : ℤ) ^ M ∣ phi (conjRoot a c2') (gammaElt a b)) =>
    show ((D1 * D2 : ℕ) : ℤ) ^ M ∣ phi (conjRoot a C12) (gammaElt a b) by
      push_cast; rw [mul_pow]
      exact mul_dvd_of_isCoprime hcopM
        (dvd_phi_conj_transfer h1 hm1) (dvd_phi_conj_transfer h2 hm2)
  rcases h1s with h1p | h1n <;> rcases h2s with h2p | h2n <;> rcases h3s with h3p | h3n
  · -- (+,+,+) aligned
    have h12p := hmul_pos hcop12M h12_1 h12_2 h1p h2p
    have hap : (a : ℤ) ^ M ∣ phi C (gammaElt a b) := by
      nth_rewrite 1 [ha_eq]; exact hmul_pos hcop12_3M hC_12 hC_3 h12p h3p
    obtain ⟨ζ, hζN, hζeq⟩ := aligned_eq_of_dvd_phi_pos ha hsol hC_poly hC_congr hap
    exact aligned_impossible ha hk ⟨ζ, hζN, Or.inl hζeq⟩
  · -- (+,+,-) = (A3-, (A1*A2)+)
    exact hkill3_neg c3 C12 hc3_poly hc3_congr h12_poly h12_congr h3n
      (hmul_pos hcop12M h12_1 h12_2 h1p h2p)
  · -- (+,-,+) = (A2-, (A1*A3)+)
    exact hkill2_neg c2 C13 hc2_poly hc2_congr h13_poly h13_congr h2n
      (hmul_pos hcop13M h13_1 h13_3 h1p h3p)
  · -- (+,-,-) = (A1+, (A2*A3)-)
    exact hkill1_pos c1 C23 hc1_poly hc1_congr h23_poly h23_congr h1p
      (hmul_neg hcop23M h23_2 h23_3 h2n h3n)
  · -- (-,+,+) = (A1-, (A2*A3)+)
    exact hkill1_neg c1 C23 hc1_poly hc1_congr h23_poly h23_congr h1n
      (hmul_pos hcop23M h23_2 h23_3 h2p h3p)
  · -- (-,+,-) = (A2+, (A1*A3)-)
    exact hkill2_pos c2 C13 hc2_poly hc2_congr h13_poly h13_congr h2p
      (hmul_neg hcop13M h13_1 h13_3 h1n h3n)
  · -- (-,-,+) = (A3+, (A1*A2)-)
    exact hkill3_pos c3 C12 hc3_poly hc3_congr h12_poly h12_congr h3p
      (hmul_neg hcop12M h12_1 h12_2 h1n h2n)
  · -- (-,-,-) aligned
    have h12n := hmul_neg hcop12M h12_1 h12_2 h1n h2n
    have han : (a : ℤ) ^ M ∣ phi (conjRoot a C) (gammaElt a b) := by
      nth_rewrite 1 [ha_eq]; exact hmul_neg hcop12_3M hC_12 hC_3 h12n h3n
    obtain ⟨ζ, hζN, hζeq⟩ := aligned_eq_of_dvd_phi_neg ha hsol hC_poly hC_congr han
    exact aligned_impossible ha hk ⟨ζ, hζN, Or.inr hζeq⟩

/-! ## 3. One-shot Rule A and Rule B closers for 2-prime-power bases -/

/-- One-shot Rule A closer for any 2-prime-power base `a = p1^e1 * p2^e2`. -/
theorem two_prime_ruleA_impossible {a b k p1 e1 p2 e2 s JN : ℕ}
    (ha : 3 ≤ a) (hk : 2 ≤ k)
    (hp1 : Nat.Prime p1) (he1 : 1 ≤ e1)
    (hp2 : Nat.Prime p2) (he2 : 1 ≤ e2)
    (hcop : Nat.Coprime (p1 ^ e1) (p2 ^ e2))
    (ha_eq : a = p1 ^ e1 * p2 ^ e2)
    (hs : 1 ≤ s) (hJN1 : 1 < JN)
    (hJNlt : 4 * (JN : ℤ) < ((a : ℤ) - 1) * (3 * a + 1))
    {Ct Cs CJ : ℤ} {ψ0 μ τ2 : QuadElt}
    (hCt_poly : ((p1 ^ e1 : ℕ) : ℤ) ^ (2 * (2 * s)) ∣ polyA a Ct)
    (hCt_congr : ((p1 ^ e1 : ℕ) : ℤ) ∣ Ct - root0 a)
    (hψ0_norm : QuadElt.norm (rOf a) (sOf a) ψ0 = ((p1 ^ e1 : ℕ) : ℤ) ^ (2 * (2 * s)))
    (hψ0_mem : ((p1 ^ e1 : ℕ) : ℤ) ^ (2 * (2 * s)) ∣ phi Ct ψ0)
    (hCs_poly : ((p1 ^ e1 : ℕ) : ℤ) ^ (2 * s) ∣ polyA a Cs)
    (hCs_congr : ((p1 ^ e1 : ℕ) : ℤ) ∣ Cs - root0 a)
    (hCJ_poly : (JN : ℤ) ∣ polyA a CJ)
    (hμ_norm : QuadElt.norm (rOf a) (sOf a) μ = (((p1 ^ e1) ^ (2 * s) : ℕ) : ℤ) * (JN : ℤ))
    (hμ_mem : (JN : ℤ) ∣ phi CJ μ)
    (hτ2_eq : QuadElt.mul (rOf a) (sOf a) μ ⟨-Cs, 1⟩
      = QuadElt.smul (((p1 ^ e1) ^ (2 * s) : ℕ) : ℤ) τ2)
    (hτ2_mem : (JN : ℤ) ∣ phi CJ τ2)
    (hsol : ((a : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * a + 1)
        = 4 * (a : ℤ) ^ (2 * k + 1)) :
    False := by
  have hA1 : 1 ≤ p1 ^ e1 := pow_pos hp1.pos e1
  have hnp : ¬ (modIdeal a ((p1 ^ e1) ^ (2 * s))
      (pow_pos (by omega : 0 < p1 ^ e1) _) Cs (by exact_mod_cast hCs_poly)).IsPrincipal :=
    nonprincipal_modIdeal_of_reduced ha _ hJN1 hJNlt
      (by exact_mod_cast hCs_poly) hCJ_poly hμ_norm hμ_mem hτ2_eq hτ2_mem
  refine two_prime_aligned_of_kill ha hk hp1 he1 hp2 he2 hcop ha_eq hsol ?_ ?_
  · intro CA CB hCA_p hCA_c hCB_p hCB_c hAm hBm
    exact ruleA_kill_pos ha ha_eq hcop hA1 hs hsol
      hCA_p hCA_c hCB_p hCB_c hAm hBm hCt_poly hCt_congr hψ0_norm hψ0_mem
      hCs_poly hCs_congr hnp
  · intro CA CB hCA_p hCA_c hCB_p hCB_c hAm hBm
    exact ruleA_kill_neg ha ha_eq hcop hA1 hs hsol
      hCA_p hCA_c hCB_p hCB_c hAm hBm hCt_poly hCt_congr hψ0_norm hψ0_mem
      hCs_poly hCs_congr hnp

/-- One-shot Rule B closer for a 2-prime-power base when `t = 2*t0 + 1 = q^eq` is an odd prime power. -/
theorem two_prime_ruleB_prime_impossible {a b k p1 e1 p2 e2 t0 q eq s JN : ℕ}
    (ha : 3 ≤ a) (hk : 2 ≤ k)
    (hp1 : Nat.Prime p1) (he1 : 1 ≤ e1)
    (hp2 : Nat.Prime p2) (he2 : 1 ≤ e2)
    (hcop : Nat.Coprime (p1 ^ e1) (p2 ^ e2))
    (ha_eq : a = p1 ^ e1 * p2 ^ e2)
    (hq : Nat.Prime q) (hs : 1 ≤ s)
    (ht_pow : 2 * t0 + 1 = q ^ eq) (ht_fac : 2 * t0 + 1 = q * s)
    (hJN1 : 1 < JN) (hJNlt : 4 * (JN : ℤ) < ((a : ℤ) - 1) * (3 * a + 1))
    {Ct Cs CJ g : ℤ} {ψ0 Ψ Φ μ τ2 : QuadElt}
    (hCt_poly : ((p1 ^ e1 : ℕ) : ℤ) ^ (2 * (2 * t0 + 1)) ∣ polyA a Ct)
    (hCt_congr : ((p1 ^ e1 : ℕ) : ℤ) ∣ Ct - root0 a)
    (hψ0_norm : QuadElt.norm (rOf a) (sOf a) ψ0 = ((p1 ^ e1 : ℕ) : ℤ) ^ (2 * (2 * t0 + 1)))
    (hψ0_mem : ((p1 ^ e1 : ℕ) : ℤ) ^ (2 * (2 * t0 + 1)) ∣ phi Ct ψ0)
    (hCs_poly : ((p1 ^ e1 : ℕ) : ℤ) ^ (2 * s) ∣ polyA a Cs)
    (hCs_congr : ((p1 ^ e1 : ℕ) : ℤ) ∣ Cs - root0 a)
    (hCJ_poly : (JN : ℤ) ∣ polyA a CJ)
    (hμ_norm : QuadElt.norm (rOf a) (sOf a) μ = (((p1 ^ e1) ^ (2 * s) : ℕ) : ℤ) * (JN : ℤ))
    (hμ_mem : (JN : ℤ) ∣ phi CJ μ)
    (hτ2_eq : QuadElt.mul (rOf a) (sOf a) μ ⟨-Cs, 1⟩
      = QuadElt.smul (((p1 ^ e1) ^ (2 * s) : ℕ) : ℤ) τ2)
    (hτ2_mem : (JN : ℤ) ∣ phi CJ τ2)
    (hΨ_eq : QuadElt.smul (((p1 ^ e1 : ℕ) : ℤ) ^ (2 * t0 + 1)) Ψ
      = QuadElt.mul (rOf a) (sOf a)
          (QuadElt.mul (rOf a) (sOf a) ψ0 (QuadElt.conj (rOf a) (gamma1 a)))
          (powElt (rOf a) (sOf a) (alphaElt a) t0))
    (hΦ_eq : QuadElt.smul (((p1 ^ e1 : ℕ) : ℤ) ^ (2 * (2 * t0 + 1))) Φ
      = QuadElt.mul (rOf a) (sOf a)
          (QuadElt.mul (rOf a) (sOf a) ψ0 ψ0)
          (powElt (rOf a) (sOf a) (alphaElt a) (2 * t0 + 1)))
    (hg : 2 ≤ g) (hΨy : g ∣ Ψ.y) (hΦy : g ∣ Φ.y)
    (hsol : ((a : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * a + 1)
        = 4 * (a : ℤ) ^ (2 * k + 1)) :
    False := by
  have hA1 : 1 ≤ p1 ^ e1 := pow_pos hp1.pos e1
  have hAa : p1 ^ e1 ∣ a := ⟨p2 ^ e2, ha_eq⟩
  have hnp : ¬ (modIdeal a ((p1 ^ e1) ^ (2 * s))
      (pow_pos (by omega : 0 < p1 ^ e1) _) Cs (by exact_mod_cast hCs_poly)).IsPrincipal :=
    nonprincipal_modIdeal_of_reduced ha _ hJN1 hJNlt
      (by exact_mod_cast hCs_poly) hCJ_poly hμ_norm hμ_mem hτ2_eq hτ2_mem
  refine two_prime_aligned_of_kill ha hk hp1 he1 hp2 he2 hcop ha_eq hsol ?_ ?_
  · intro CA CB hCA_p hCA_c hCB_p hCB_c hAm hBm
    obtain ⟨CA', ρ, hCA'_p, hCA'_c, hρ_n, hρ_m⟩ :=
      exists_rho_of_sol_pos ha ha_eq hcop hsol hCA_p hCA_c hCB_p hCB_c hAm hBm
    have hq_dvd := order_prime_pow_dvd hAa hA1 (by omega) hs hq ht_fac (by rw [ht_pow])
      hCA'_p hCA'_c hρ_n hρ_m hCt_poly hCt_congr hψ0_norm hψ0_mem hCs_poly hCs_congr hnp
    rw [← ht_pow] at hq_dvd
    exact ruleB_kill_pos ha ha_eq hcop hq_dvd hsol hCA_p hCA_c hCB_p hCB_c hAm hBm
      hCt_poly hCt_congr hψ0_norm hψ0_mem hΨ_eq hΦ_eq hg hΨy hΦy
  · intro CA CB hCA_p hCA_c hCB_p hCB_c hAm hBm
    obtain ⟨CA', ρ, hCA'_p, hCA'_c, hρ_n, hρ_m⟩ :=
      exists_rho_of_sol_neg ha ha_eq hcop hsol hCA_p hCA_c hCB_p hCB_c hAm hBm
    have hq_dvd := order_prime_pow_dvd hAa hA1 (by omega) hs hq ht_fac (by rw [ht_pow])
      hCA'_p hCA'_c hρ_n hρ_m hCt_poly hCt_congr hψ0_norm hψ0_mem hCs_poly hCs_congr hnp
    rw [← ht_pow] at hq_dvd
    exact ruleB_kill_neg ha ha_eq hcop hq_dvd hsol hCA_p hCA_c hCB_p hCB_c hAm hBm
      hCt_poly hCt_congr hψ0_norm hψ0_mem hΨ_eq hΦ_eq hg hΨy hΦy

/-- One-shot Rule B closer for a 2-prime-power base when `t = 2*t0 + 1 = q1^eq1 * q2^eq2`
    has two distinct odd prime-power factors. -/
theorem two_prime_ruleB_two_primes_impossible
    {a b k p1 e1 p2 e2 t0 q1 eq1 s1 JN1 q2 eq2 s2 JN2 : ℕ}
    (ha : 3 ≤ a) (hk : 2 ≤ k)
    (hp1 : Nat.Prime p1) (he1 : 1 ≤ e1)
    (hp2 : Nat.Prime p2) (he2 : 1 ≤ e2)
    (hcop : Nat.Coprime (p1 ^ e1) (p2 ^ e2))
    (ha_eq : a = p1 ^ e1 * p2 ^ e2)
    (hq1 : Nat.Prime q1) (hs1 : 1 ≤ s1) (hq2 : Nat.Prime q2) (hs2 : 1 ≤ s2)
    (hcopq : Nat.Coprime (q1 ^ eq1) (q2 ^ eq2))
    (ht_prod : 2 * t0 + 1 = q1 ^ eq1 * q2 ^ eq2)
    (ht_fac1 : 2 * t0 + 1 = q1 * s1) (ht_fac2 : 2 * t0 + 1 = q2 * s2)
    (hJN1_gt : 1 < JN1) (hJN1_lt : 4 * (JN1 : ℤ) < ((a : ℤ) - 1) * (3 * a + 1))
    (hJN2_gt : 1 < JN2) (hJN2_lt : 4 * (JN2 : ℤ) < ((a : ℤ) - 1) * (3 * a + 1))
    {Ct Cs1 CJ1 Cs2 CJ2 g : ℤ} {ψ0 Ψ Φ μ1 τ12 μ2 τ22 : QuadElt}
    (hCt_poly : ((p1 ^ e1 : ℕ) : ℤ) ^ (2 * (2 * t0 + 1)) ∣ polyA a Ct)
    (hCt_congr : ((p1 ^ e1 : ℕ) : ℤ) ∣ Ct - root0 a)
    (hψ0_norm : QuadElt.norm (rOf a) (sOf a) ψ0 = ((p1 ^ e1 : ℕ) : ℤ) ^ (2 * (2 * t0 + 1)))
    (hψ0_mem : ((p1 ^ e1 : ℕ) : ℤ) ^ (2 * (2 * t0 + 1)) ∣ phi Ct ψ0)
    (hCs1_poly : ((p1 ^ e1 : ℕ) : ℤ) ^ (2 * s1) ∣ polyA a Cs1)
    (hCs1_congr : ((p1 ^ e1 : ℕ) : ℤ) ∣ Cs1 - root0 a)
    (hCJ1_poly : (JN1 : ℤ) ∣ polyA a CJ1)
    (hμ1_norm : QuadElt.norm (rOf a) (sOf a) μ1 = (((p1 ^ e1) ^ (2 * s1) : ℕ) : ℤ) * (JN1 : ℤ))
    (hμ1_mem : (JN1 : ℤ) ∣ phi CJ1 μ1)
    (hτ12_eq : QuadElt.mul (rOf a) (sOf a) μ1 ⟨-Cs1, 1⟩
      = QuadElt.smul (((p1 ^ e1) ^ (2 * s1) : ℕ) : ℤ) τ12)
    (hτ12_mem : (JN1 : ℤ) ∣ phi CJ1 τ12)
    (hCs2_poly : ((p1 ^ e1 : ℕ) : ℤ) ^ (2 * s2) ∣ polyA a Cs2)
    (hCs2_congr : ((p1 ^ e1 : ℕ) : ℤ) ∣ Cs2 - root0 a)
    (hCJ2_poly : (JN2 : ℤ) ∣ polyA a CJ2)
    (hμ2_norm : QuadElt.norm (rOf a) (sOf a) μ2 = (((p1 ^ e1) ^ (2 * s2) : ℕ) : ℤ) * (JN2 : ℤ))
    (hμ2_mem : (JN2 : ℤ) ∣ phi CJ2 μ2)
    (hτ22_eq : QuadElt.mul (rOf a) (sOf a) μ2 ⟨-Cs2, 1⟩
      = QuadElt.smul (((p1 ^ e1) ^ (2 * s2) : ℕ) : ℤ) τ22)
    (hτ22_mem : (JN2 : ℤ) ∣ phi CJ2 τ22)
    (hΨ_eq : QuadElt.smul (((p1 ^ e1 : ℕ) : ℤ) ^ (2 * t0 + 1)) Ψ
      = QuadElt.mul (rOf a) (sOf a)
          (QuadElt.mul (rOf a) (sOf a) ψ0 (QuadElt.conj (rOf a) (gamma1 a)))
          (powElt (rOf a) (sOf a) (alphaElt a) t0))
    (hΦ_eq : QuadElt.smul (((p1 ^ e1 : ℕ) : ℤ) ^ (2 * (2 * t0 + 1))) Φ
      = QuadElt.mul (rOf a) (sOf a)
          (QuadElt.mul (rOf a) (sOf a) ψ0 ψ0)
          (powElt (rOf a) (sOf a) (alphaElt a) (2 * t0 + 1)))
    (hg : 2 ≤ g) (hΨy : g ∣ Ψ.y) (hΦy : g ∣ Φ.y)
    (hsol : ((a : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * a + 1)
        = 4 * (a : ℤ) ^ (2 * k + 1)) :
    False := by
  have hA1 : 1 ≤ p1 ^ e1 := pow_pos hp1.pos e1
  have hAa : p1 ^ e1 ∣ a := ⟨p2 ^ e2, ha_eq⟩
  have hnp1 : ¬ (modIdeal a ((p1 ^ e1) ^ (2 * s1))
      (pow_pos (by omega : 0 < p1 ^ e1) _) Cs1 (by exact_mod_cast hCs1_poly)).IsPrincipal :=
    nonprincipal_modIdeal_of_reduced ha _ hJN1_gt hJN1_lt
      (by exact_mod_cast hCs1_poly) hCJ1_poly hμ1_norm hμ1_mem hτ12_eq hτ12_mem
  have hnp2 : ¬ (modIdeal a ((p1 ^ e1) ^ (2 * s2))
      (pow_pos (by omega : 0 < p1 ^ e1) _) Cs2 (by exact_mod_cast hCs2_poly)).IsPrincipal :=
    nonprincipal_modIdeal_of_reduced ha _ hJN2_gt hJN2_lt
      (by exact_mod_cast hCs2_poly) hCJ2_poly hμ2_norm hμ2_mem hτ22_eq hτ22_mem
  refine two_prime_aligned_of_kill ha hk hp1 he1 hp2 he2 hcop ha_eq hsol ?_ ?_
  · intro CA CB hCA_p hCA_c hCB_p hCB_c hAm hBm
    obtain ⟨CA', ρ, hCA'_p, hCA'_c, hρ_n, hρ_m⟩ :=
      exists_rho_of_sol_pos ha ha_eq hcop hsol hCA_p hCA_c hCB_p hCB_c hAm hBm
    have h1 := order_prime_pow_dvd hAa hA1 (by omega) hs1 hq1 ht_fac1 ⟨q2 ^ eq2, ht_prod⟩
      hCA'_p hCA'_c hρ_n hρ_m hCt_poly hCt_congr hψ0_norm hψ0_mem hCs1_poly hCs1_congr hnp1
    have h2 := order_prime_pow_dvd hAa hA1 (by omega) hs2 hq2 ht_fac2
      ⟨q1 ^ eq1, by rw [ht_prod, Nat.mul_comm]⟩
      hCA'_p hCA'_c hρ_n hρ_m hCt_poly hCt_congr hψ0_norm hψ0_mem hCs2_poly hCs2_congr hnp2
    have ht_dvd : (2 * t0 + 1) ∣ (2 * k + 1) := by
      rw [ht_prod]; exact hcopq.mul_dvd_of_dvd_of_dvd h1 h2
    exact ruleB_kill_pos ha ha_eq hcop ht_dvd hsol hCA_p hCA_c hCB_p hCB_c hAm hBm
      hCt_poly hCt_congr hψ0_norm hψ0_mem hΨ_eq hΦ_eq hg hΨy hΦy
  · intro CA CB hCA_p hCA_c hCB_p hCB_c hAm hBm
    obtain ⟨CA', ρ, hCA'_p, hCA'_c, hρ_n, hρ_m⟩ :=
      exists_rho_of_sol_neg ha ha_eq hcop hsol hCA_p hCA_c hCB_p hCB_c hAm hBm
    have h1 := order_prime_pow_dvd hAa hA1 (by omega) hs1 hq1 ht_fac1 ⟨q2 ^ eq2, ht_prod⟩
      hCA'_p hCA'_c hρ_n hρ_m hCt_poly hCt_congr hψ0_norm hψ0_mem hCs1_poly hCs1_congr hnp1
    have h2 := order_prime_pow_dvd hAa hA1 (by omega) hs2 hq2 ht_fac2
      ⟨q1 ^ eq1, by rw [ht_prod, Nat.mul_comm]⟩
      hCA'_p hCA'_c hρ_n hρ_m hCt_poly hCt_congr hψ0_norm hψ0_mem hCs2_poly hCs2_congr hnp2
    have ht_dvd : (2 * t0 + 1) ∣ (2 * k + 1) := by
      rw [ht_prod]; exact hcopq.mul_dvd_of_dvd_of_dvd h1 h2
    exact ruleB_kill_neg ha ha_eq hcop ht_dvd hsol hCA_p hCA_c hCB_p hCB_c hAm hBm
      hCt_poly hCt_congr hψ0_norm hψ0_mem hΨ_eq hΦ_eq hg hΨy hΦy


end GoormaghtighCompositeHelpers

/- ===== assembly section: composite_certs (composite_certs.lean) ===== -/

/-!
# Auto-generated Track B certificates for all 19 composite bases in [6, 39]
# + complete Track B closure (`3 ≤ a ≤ 39`, odd `M = 2k + 1 ≥ 5`).
-/

namespace GoormaghtighTrackB

open GoormaghtighQuadBridge
open GoormaghtighHensel
open GoormaghtighQAdic
open GoormaghtighCompositeHelpers


theorem base_6_impossible {b k : ℕ} (hk : 2 ≤ k)
    (hsol : ((6 : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * 6 + 1)
        = 4 * (6 : ℤ) ^ (2 * k + 1)) : False := by
  have hr : rOf 6 = 1 := by decide
  have hs : sOf 6 = 24 := by decide
  have hroot : root0 6 = 4 := by decide
  refine two_prime_ruleA_impossible (a := 6) (p1 := 2) (e1 := 1)
    (p2 := 3) (e2 := 1) (s := 2) (JN := 5)
    (Ct := 88) (Cs := 8) (CJ := 3)
    (ψ0 := ⟨8, -3⟩) (μ := ⟨7, 1⟩) (τ2 := ⟨-5, 0⟩)
    (by omega) hk (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide) (by norm_num) (by omega) (by omega) (by omega)
    ⟨30, by rw [polyA, hr, hs]; norm_num⟩
    ⟨42, by rw [hroot]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨-1, by dsimp [phi] <;> norm_num⟩
    ⟨5, by rw [polyA, hr, hs]; norm_num⟩
    ⟨2, by rw [hroot]; norm_num⟩
    ⟨6, by rw [polyA, hr, hs]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨2, by dsimp [phi] <;> norm_num⟩
    (by rw [hr, hs]; apply QuadElt.ext <;> norm_num [QuadElt.mul, QuadElt.smul])
    ⟨-1, by dsimp [phi] <;> norm_num⟩ hsol

theorem base_10_impossible {b k : ℕ} (hk : 2 ≤ k)
    (hsol : ((10 : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * 10 + 1)
        = 4 * (10 : ℤ) ^ (2 * k + 1)) : False := by
  have hr : rOf 10 = 1 := by decide
  have hs : sOf 10 = 70 := by decide
  have hroot : root0 10 = 6 := by decide
  refine two_prime_ruleA_impossible (a := 10) (p1 := 2) (e1 := 1)
    (p2 := 5) (e2 := 1) (s := 3) (JN := 9)
    (Ct := 810) (Cs := 42) (CJ := 5)
    (ψ0 := ⟨-46, -5⟩) (μ := ⟨-23, 1⟩) (τ2 := ⟨14, -1⟩)
    (by omega) hk (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide) (by norm_num) (by omega) (by omega) (by omega)
    ⟨160, by rw [polyA, hr, hs]; norm_num⟩
    ⟨402, by rw [hroot]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨-1, by dsimp [phi] <;> norm_num⟩
    ⟨28, by rw [polyA, hr, hs]; norm_num⟩
    ⟨18, by rw [hroot]; norm_num⟩
    ⟨10, by rw [polyA, hr, hs]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨-2, by dsimp [phi] <;> norm_num⟩
    (by rw [hr, hs]; apply QuadElt.ext <;> norm_num [QuadElt.mul, QuadElt.smul])
    ⟨1, by dsimp [phi] <;> norm_num⟩ hsol

theorem base_12_impossible {b k : ℕ} (hk : 2 ≤ k)
    (hsol : ((12 : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * 12 + 1)
        = 4 * (12 : ℤ) ^ (2 * k + 1)) : False := by
  have hr : rOf 12 = 1 := by decide
  have hs : sOf 12 = 102 := by decide
  have hroot : root0 12 = 7 := by decide
  refine two_prime_ruleA_impossible (a := 12) (p1 := 3) (e1 := 1)
    (p2 := 2) (e2 := 2) (s := 2) (JN := 11)
    (Ct := 4102) (Cs := 52) (CJ := 6)
    (ψ0 := ⟨-11, 8⟩) (μ := ⟨21, 2⟩) (τ2 := ⟨-16, -1⟩)
    (by omega) hk (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide) (by norm_num) (by omega) (by omega) (by omega)
    ⟨2564, by rw [polyA, hr, hs]; norm_num⟩
    ⟨1365, by rw [hroot]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨5, by dsimp [phi] <;> norm_num⟩
    ⟨34, by rw [polyA, hr, hs]; norm_num⟩
    ⟨15, by rw [hroot]; norm_num⟩
    ⟨12, by rw [polyA, hr, hs]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨3, by dsimp [phi] <;> norm_num⟩
    (by rw [hr, hs]; apply QuadElt.ext <;> norm_num [QuadElt.mul, QuadElt.smul])
    ⟨-2, by dsimp [phi] <;> norm_num⟩ hsol

theorem base_14_impossible {b k : ℕ} (hk : 2 ≤ k)
    (hsol : ((14 : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * 14 + 1)
        = 4 * (14 : ℤ) ^ (2 * k + 1)) : False := by
  have hr : rOf 14 = 1 := by decide
  have hs : sOf 14 = 140 := by decide
  have hroot : root0 14 = 8 := by decide
  refine two_prime_ruleA_impossible (a := 14) (p1 := 2) (e1 := 1)
    (p2 := 7) (e2 := 1) (s := 4) (JN := 13)
    (Ct := 59292) (Cs := 156) (CJ := 7)
    (ψ0 := ⟨52, 21⟩) (μ := ⟨-47, 3⟩) (τ2 := ⟨27, -2⟩)
    (by omega) hk (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide) (by norm_num) (by omega) (by omega) (by omega)
    ⟨53642, by rw [polyA, hr, hs]; norm_num⟩
    ⟨29642, by rw [hroot]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨19, by dsimp [phi] <;> norm_num⟩
    ⟨95, by rw [polyA, hr, hs]; norm_num⟩
    ⟨74, by rw [hroot]; norm_num⟩
    ⟨14, by rw [polyA, hr, hs]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨-2, by dsimp [phi] <;> norm_num⟩
    (by rw [hr, hs]; apply QuadElt.ext <;> norm_num [QuadElt.mul, QuadElt.smul])
    ⟨1, by dsimp [phi] <;> norm_num⟩ hsol

theorem base_15_impossible {b k : ℕ} (hk : 2 ≤ k)
    (hsol : ((15 : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * 15 + 1)
        = 4 * (15 : ℤ) ^ (2 * k + 1)) : False := by
  have hr : rOf 15 = 0 := by decide
  have hs : sOf 15 = 161 := by decide
  have hroot : root0 15 = 8 := by decide
  refine two_prime_ruleA_impossible (a := 15) (p1 := 3) (e1 := 1)
    (p2 := 5) (e2 := 1) (s := 2) (JN := 2)
    (Ct := 80) (Cs := 80) (CJ := 1)
    (ψ0 := ⟨80, -1⟩) (μ := ⟨-1, 1⟩) (τ2 := ⟨-1, -1⟩)
    (by omega) hk (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide) (by norm_num) (by omega) (by omega) (by omega)
    ⟨1, by rw [polyA, hr, hs]; norm_num⟩
    ⟨24, by rw [hroot]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨0, by dsimp [phi] <;> norm_num⟩
    ⟨81, by rw [polyA, hr, hs]; norm_num⟩
    ⟨24, by rw [hroot]; norm_num⟩
    ⟨81, by rw [polyA, hr, hs]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨0, by dsimp [phi] <;> norm_num⟩
    (by rw [hr, hs]; apply QuadElt.ext <;> norm_num [QuadElt.mul, QuadElt.smul])
    ⟨-1, by dsimp [phi] <;> norm_num⟩ hsol

theorem base_18_impossible {b k : ℕ} (hk : 2 ≤ k)
    (hsol : ((18 : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * 18 + 1)
        = 4 * (18 : ℤ) ^ (2 * k + 1)) : False := by
  have hr : rOf 18 = 1 := by decide
  have hs : sOf 18 = 234 := by decide
  have hroot : root0 18 = 10 := by decide
  have hg1 : gamma1 18 = ⟨8, 1⟩ := by decide
  have haE : alphaElt 18 = ⟨9, 1⟩ := by decide
  refine two_prime_ruleB_prime_impossible (a := 18) (p1 := 2) (e1 := 1)
    (p2 := 3) (e2 := 2) (t0 := 3) (q := 7) (eq := 1)
    (s := 1) (JN := 4)
    (Ct := 5422) (Cs := 2) (CJ := 2) (g := 4759)
    (ψ0 := ⟨-118, -3⟩) (Ψ := ⟨73890, -4759⟩) (Φ := ⟨-9416538, 40037467⟩)
    (μ := ⟨4, 0⟩) (τ2 := ⟨-2, 1⟩)
    (by omega) hk (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
    (by omega) (by omega)
    ⟨1794, by rw [polyA, hr, hs]; norm_num⟩
    ⟨2706, by rw [hroot]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨-1, by dsimp [phi] <;> norm_num⟩
    ⟨59, by rw [polyA, hr, hs]; norm_num⟩
    ⟨-4, by rw [hroot]; norm_num⟩
    ⟨59, by rw [polyA, hr, hs]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨1, by dsimp [phi] <;> norm_num⟩
    (by rw [hr, hs]; apply QuadElt.ext <;> norm_num [QuadElt.mul, QuadElt.smul])
    ⟨0, by dsimp [phi] <;> norm_num⟩
    (by rw [hr, hs, hg1, haE]; apply QuadElt.ext <;> norm_num [powElt, QuadElt.mul, QuadElt.conj, QuadElt.smul])
    (by rw [hr, hs, haE]; apply QuadElt.ext <;> norm_num [powElt, QuadElt.mul, QuadElt.smul])
    (by omega) ⟨-1, by norm_num⟩ ⟨8413, by norm_num⟩ hsol

theorem base_20_impossible {b k : ℕ} (hk : 2 ≤ k)
    (hsol : ((20 : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * 20 + 1)
        = 4 * (20 : ℤ) ^ (2 * k + 1)) : False := by
  have hr : rOf 20 = 1 := by decide
  have hs : sOf 20 = 290 := by decide
  have hroot : root0 20 = 11 := by decide
  refine two_prime_ruleA_impossible (a := 20) (p1 := 2) (e1 := 2)
    (p2 := 5) (e2 := 1) (s := 2) (JN := 19)
    (Ct := 48059) (Cs := 187) (CJ := 10)
    (ψ0 := ⟨-11, -15⟩) (μ := ⟨-46, -3⟩) (τ2 := ⟨37, 2⟩)
    (by omega) hk (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide) (by norm_num) (by omega) (by omega) (by omega)
    ⟨35242, by rw [polyA, hr, hs]; norm_num⟩
    ⟨12012, by rw [hroot]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨-11, by dsimp [phi] <;> norm_num⟩
    ⟨137, by rw [polyA, hr, hs]; norm_num⟩
    ⟨44, by rw [hroot]; norm_num⟩
    ⟨20, by rw [polyA, hr, hs]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨-4, by dsimp [phi] <;> norm_num⟩
    (by rw [hr, hs]; apply QuadElt.ext <;> norm_num [QuadElt.mul, QuadElt.smul])
    ⟨3, by dsimp [phi] <;> norm_num⟩ hsol

theorem base_21_impossible {b k : ℕ} (hk : 2 ≤ k)
    (hsol : ((21 : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * 21 + 1)
        = 4 * (21 : ℤ) ^ (2 * k + 1)) : False := by
  have hr : rOf 21 = 0 := by decide
  have hs : sOf 21 = 320 := by decide
  have hroot : root0 21 = 11 := by decide
  refine two_prime_ruleA_impossible (a := 21) (p1 := 3) (e1 := 1)
    (p2 := 7) (e2 := 1) (s := 2) (JN := 4)
    (Ct := 6482) (Cs := 2) (CJ := 2)
    (ψ0 := ⟨-79, -1⟩) (μ := ⟨2, 1⟩) (τ2 := ⟨-4, 0⟩)
    (by omega) hk (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide) (by norm_num) (by omega) (by omega) (by omega)
    ⟨6404, by rw [polyA, hr, hs]; norm_num⟩
    ⟨2157, by rw [hroot]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨-1, by dsimp [phi] <;> norm_num⟩
    ⟨4, by rw [polyA, hr, hs]; norm_num⟩
    ⟨-3, by rw [hroot]; norm_num⟩
    ⟨81, by rw [polyA, hr, hs]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨1, by dsimp [phi] <;> norm_num⟩
    (by rw [hr, hs]; apply QuadElt.ext <;> norm_num [QuadElt.mul, QuadElt.smul])
    ⟨-1, by dsimp [phi] <;> norm_num⟩ hsol

theorem base_22_impossible {b k : ℕ} (hk : 2 ≤ k)
    (hsol : ((22 : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * 22 + 1)
        = 4 * (22 : ℤ) ^ (2 * k + 1)) : False := by
  have hr : rOf 22 = 1 := by decide
  have hs : sOf 22 = 352 := by decide
  have hroot : root0 22 = 12 := by decide
  refine two_prime_ruleA_impossible (a := 22) (p1 := 2) (e1 := 1)
    (p2 := 11) (e2 := 1) (s := 3) (JN := 21)
    (Ct := 1376) (Cs := 32) (CJ := 11)
    (ψ0 := ⟨32, -3⟩) (μ := ⟨31, 1⟩) (τ2 := ⟨-21, 0⟩)
    (by omega) hk (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide) (by norm_num) (by omega) (by omega) (by omega)
    ⟨462, by rw [polyA, hr, hs]; norm_num⟩
    ⟨682, by rw [hroot]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨-1, by dsimp [phi] <;> norm_num⟩
    ⟨21, by rw [polyA, hr, hs]; norm_num⟩
    ⟨10, by rw [hroot]; norm_num⟩
    ⟨22, by rw [polyA, hr, hs]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨2, by dsimp [phi] <;> norm_num⟩
    (by rw [hr, hs]; apply QuadElt.ext <;> norm_num [QuadElt.mul, QuadElt.smul])
    ⟨-1, by dsimp [phi] <;> norm_num⟩ hsol

theorem base_24_impossible {b k : ℕ} (hk : 2 ≤ k)
    (hsol : ((24 : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * 24 + 1)
        = 4 * (24 : ℤ) ^ (2 * k + 1)) : False := by
  have hr : rOf 24 = 1 := by decide
  have hs : sOf 24 = 420 := by decide
  have hroot : root0 24 = 13 := by decide
  have hg1 : gamma1 24 = ⟨11, 1⟩ := by decide
  have haE : alphaElt 24 = ⟨12, 1⟩ := by decide
  refine two_prime_ruleB_prime_impossible (a := 24) (p1 := 3) (e1 := 1)
    (p2 := 2) (e2 := 3) (t0 := 6) (q := 13) (eq := 1)
    (s := 1) (JN := 9)
    (Ct := 693373463554) (Cs := 4) (CJ := 4) (g := 199105619)
    (ψ0 := ⟨1588441, 5048⟩) (Ψ := ⟨1975469276, -199105619⟩) (Φ := ⟨554243525951163628, 32478739935197849⟩)
    (μ := ⟨9, 0⟩) (τ2 := ⟨-4, 1⟩)
    (by omega) hk (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
    (by omega) (by omega)
    ⟨189139314358, by rw [polyA, hr, hs]; norm_num⟩
    ⟨231124487847, by rw [hroot]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨1377, by dsimp [phi] <;> norm_num⟩
    ⟨48, by rw [polyA, hr, hs]; norm_num⟩
    ⟨-3, by rw [hroot]; norm_num⟩
    ⟨48, by rw [polyA, hr, hs]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨1, by dsimp [phi] <;> norm_num⟩
    (by rw [hr, hs]; apply QuadElt.ext <;> norm_num [QuadElt.mul, QuadElt.smul])
    ⟨0, by dsimp [phi] <;> norm_num⟩
    (by rw [hr, hs, hg1, haE]; apply QuadElt.ext <;> norm_num [powElt, QuadElt.mul, QuadElt.conj, QuadElt.smul])
    (by rw [hr, hs, haE]; apply QuadElt.ext <;> norm_num [powElt, QuadElt.mul, QuadElt.smul])
    (by omega) ⟨-1, by norm_num⟩ ⟨163123171, by norm_num⟩ hsol

theorem base_26_impossible {b k : ℕ} (hk : 2 ≤ k)
    (hsol : ((26 : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * 26 + 1)
        = 4 * (26 : ℤ) ^ (2 * k + 1)) : False := by
  have hr : rOf 26 = 1 := by decide
  have hs : sOf 26 = 494 := by decide
  have hroot : root0 26 = 14 := by decide
  refine two_prime_ruleA_impossible (a := 26) (p1 := 2) (e1 := 1)
    (p2 := 13) (e2 := 1) (s := 5) (JN := 25)
    (Ct := 549298) (Cs := 434) (CJ := 13)
    (ψ0 := ⟨922, -21⟩) (μ := ⟨41, -7⟩) (τ2 := ⟨-14, 3⟩)
    (by omega) hk (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide) (by norm_num) (by omega) (by omega) (by omega)
    ⟨287750, by rw [polyA, hr, hs]; norm_num⟩
    ⟨274642, by rw [hroot]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨-11, by dsimp [phi] <;> norm_num⟩
    ⟨184, by rw [polyA, hr, hs]; norm_num⟩
    ⟨210, by rw [hroot]; norm_num⟩
    ⟨26, by rw [polyA, hr, hs]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨-2, by dsimp [phi] <;> norm_num⟩
    (by rw [hr, hs]; apply QuadElt.ext <;> norm_num [QuadElt.mul, QuadElt.smul])
    ⟨1, by dsimp [phi] <;> norm_num⟩ hsol

theorem base_28_impossible {b k : ℕ} (hk : 2 ≤ k)
    (hsol : ((28 : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * 28 + 1)
        = 4 * (28 : ℤ) ^ (2 * k + 1)) : False := by
  have hr : rOf 28 = 1 := by decide
  have hs : sOf 28 = 574 := by decide
  have hroot : root0 28 = 15 := by decide
  have hg1 : gamma1 28 = ⟨13, 1⟩ := by decide
  have haE : alphaElt 28 = ⟨14, 1⟩ := by decide
  refine two_prime_ruleB_prime_impossible (a := 28) (p1 := 2) (e1 := 2)
    (p2 := 7) (e2 := 1) (t0 := 4) (q := 3) (eq := 2)
    (s := 3) (JN := 9)
    (Ct := 45350400191) (Cs := 191) (CJ := 8) (g := 318655)
    (ψ0 := ⟨-245909, 4011⟩) (Ψ := ⟨15237761, -318655⟩) (Φ := ⟨-6440919300473, 355912461255⟩)
    (μ := ⟨190, 1⟩) (τ2 := ⟨-9, 0⟩)
    (by omega) hk (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
    (by omega) (by omega)
    ⟨29928324474, by rw [polyA, hr, hs]; norm_num⟩
    ⟨11337600044, by rw [hroot]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨2647, by dsimp [phi] <;> norm_num⟩
    ⟨9, by rw [polyA, hr, hs]; norm_num⟩
    ⟨44, by rw [hroot]; norm_num⟩
    ⟨70, by rw [polyA, hr, hs]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨22, by dsimp [phi] <;> norm_num⟩
    (by rw [hr, hs]; apply QuadElt.ext <;> norm_num [QuadElt.mul, QuadElt.smul])
    ⟨-1, by dsimp [phi] <;> norm_num⟩
    (by rw [hr, hs, hg1, haE]; apply QuadElt.ext <;> norm_num [powElt, QuadElt.mul, QuadElt.conj, QuadElt.smul])
    (by rw [hr, hs, haE]; apply QuadElt.ext <;> norm_num [powElt, QuadElt.mul, QuadElt.smul])
    (by omega) ⟨-1, by norm_num⟩ ⟨1116921, by norm_num⟩ hsol

theorem base_30_impossible {b k : ℕ} (hk : 2 ≤ k)
    (hsol : ((30 : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * 30 + 1)
        = 4 * (30 : ℤ) ^ (2 * k + 1)) : False := by
  have hr : rOf 30 = 1 := by decide
  have hs : sOf 30 = 660 := by decide
  have hroot : root0 30 = 16 := by decide
  have hg1 : gamma1 30 = ⟨14, 1⟩ := by decide
  have haE : alphaElt 30 = ⟨15, 1⟩ := by decide
  refine three_prime_aligned_of_kill (a := 30) (p1 := 2) (e1 := 1) (p2 := 3) (e2 := 1)
    (p3 := 5) (e3 := 1) (by omega) hk (by norm_num) (by omega) (by norm_num) (by omega)
    (by norm_num) (by omega) (by decide) (by decide) (by decide) (by norm_num) hsol
    ?_ ?_ ?_ ?_ ?_ ?_
  ·
    intro CA CB hCA_p hCA_c hCB_p hCB_c hAm hBm
    have hnp : ¬ (modIdeal 30 (2 ^ (2 * 8)) (pow_pos (by omega : 0 < 2) _) 17316
        (by exact_mod_cast (⟨4575, by rw [polyA, hr, hs]; norm_num⟩ : (2 : ℤ) ^ (2 * 8) ∣ polyA 30 17316))).IsPrincipal :=
      nonprincipal_modIdeal_of_reduced (a := 30) (KN := 2 ^ (2 * 8)) (JN := 29) (CK := 17316) (CJ := 15)
        (μ := ⟨191, 53⟩) (τ2 := ⟨-51, -14⟩) (by omega) _ (by omega) (by omega)
        (by exact_mod_cast (⟨4575, by rw [polyA, hr, hs]; norm_num⟩ : (2 : ℤ) ^ (2 * 8) ∣ polyA 30 17316))
        ⟨30, by rw [polyA, hr, hs]; norm_num⟩
        (by rw [hr, hs]; norm_num [QuadElt.norm])
        ⟨34, by dsimp [phi] <;> norm_num⟩
        (by rw [hr, hs]; apply QuadElt.ext <;> norm_num [QuadElt.mul, QuadElt.smul])
        ⟨-9, by dsimp [phi] <;> norm_num⟩
    exact ruleA_kill_pos (a := 30) (A := 2) (B := 15) (s := 8)
      (by omega) (by norm_num) (by decide) (by omega) (by omega) hsol
      hCA_p hCA_c hCB_p hCB_c hAm hBm (ψ0 := ⟨61876, 795⟩) (Ct := 3814146980) (Cs := 17316)
      ⟨3387154355, by rw [polyA, hr, hs]; norm_num⟩
      ⟨1907073482, by rw [hroot]; norm_num⟩
      (by rw [hr, hs]; norm_num [QuadElt.norm])
      ⟨706, by dsimp [phi] <;> norm_num⟩
      ⟨4575, by rw [polyA, hr, hs]; norm_num⟩
      ⟨8650, by rw [hroot]; norm_num⟩ hnp
  ·
    intro CA CB hCA_p hCA_c hCB_p hCB_c hAm hBm
    have hnp : ¬ (modIdeal 30 (2 ^ (2 * 8)) (pow_pos (by omega : 0 < 2) _) 17316
        (by exact_mod_cast (⟨4575, by rw [polyA, hr, hs]; norm_num⟩ : (2 : ℤ) ^ (2 * 8) ∣ polyA 30 17316))).IsPrincipal :=
      nonprincipal_modIdeal_of_reduced (a := 30) (KN := 2 ^ (2 * 8)) (JN := 29) (CK := 17316) (CJ := 15)
        (μ := ⟨191, 53⟩) (τ2 := ⟨-51, -14⟩) (by omega) _ (by omega) (by omega)
        (by exact_mod_cast (⟨4575, by rw [polyA, hr, hs]; norm_num⟩ : (2 : ℤ) ^ (2 * 8) ∣ polyA 30 17316))
        ⟨30, by rw [polyA, hr, hs]; norm_num⟩
        (by rw [hr, hs]; norm_num [QuadElt.norm])
        ⟨34, by dsimp [phi] <;> norm_num⟩
        (by rw [hr, hs]; apply QuadElt.ext <;> norm_num [QuadElt.mul, QuadElt.smul])
        ⟨-9, by dsimp [phi] <;> norm_num⟩
    exact ruleA_kill_neg (a := 30) (A := 2) (B := 15) (s := 8)
      (by omega) (by norm_num) (by decide) (by omega) (by omega) hsol
      hCA_p hCA_c hCB_p hCB_c hAm hBm (ψ0 := ⟨61876, 795⟩) (Ct := 3814146980) (Cs := 17316)
      ⟨3387154355, by rw [polyA, hr, hs]; norm_num⟩
      ⟨1907073482, by rw [hroot]; norm_num⟩
      (by rw [hr, hs]; norm_num [QuadElt.norm])
      ⟨706, by dsimp [phi] <;> norm_num⟩
      ⟨4575, by rw [polyA, hr, hs]; norm_num⟩
      ⟨8650, by rw [hroot]; norm_num⟩ hnp
  ·
    intro CA CB hCA_p hCA_c hCB_p hCB_c hAm hBm
    have hnp : ¬ (modIdeal 30 (3 ^ (2 * 8)) (pow_pos (by omega : 0 < 3) _) 31321438
        (by exact_mod_cast (⟨22789946, by rw [polyA, hr, hs]; norm_num⟩ : (3 : ℤ) ^ (2 * 8) ∣ polyA 30 31321438))).IsPrincipal :=
      nonprincipal_modIdeal_of_reduced (a := 30) (KN := 3 ^ (2 * 8)) (JN := 29) (CK := 31321438) (CJ := 15)
        (μ := ⟨34521, 268⟩) (τ2 := ⟨-25118, -195⟩) (by omega) _ (by omega) (by omega)
        (by exact_mod_cast (⟨22789946, by rw [polyA, hr, hs]; norm_num⟩ : (3 : ℤ) ^ (2 * 8) ∣ polyA 30 31321438))
        ⟨30, by rw [polyA, hr, hs]; norm_num⟩
        (by rw [hr, hs]; norm_num [QuadElt.norm])
        ⟨1329, by dsimp [phi] <;> norm_num⟩
        (by rw [hr, hs]; apply QuadElt.ext <;> norm_num [QuadElt.mul, QuadElt.smul])
        ⟨-967, by dsimp [phi] <;> norm_num⟩
    exact ruleA_kill_pos (a := 30) (A := 3) (B := 10) (s := 8)
      (by omega) (by norm_num) (by decide) (by omega) (by omega) hsol
      hCA_p hCA_c hCB_p hCB_c hAm hBm (ψ0 := ⟨40098989, -640520⟩) (Ct := 753830206128385) (Cs := 31321438)
      ⟨306666912260500, by rw [polyA, hr, hs]; norm_num⟩
      ⟨251276735376123, by rw [hroot]; norm_num⟩
      (by rw [hr, hs]; norm_num [QuadElt.norm])
      ⟨-260571, by dsimp [phi] <;> norm_num⟩
      ⟨22789946, by rw [polyA, hr, hs]; norm_num⟩
      ⟨10440474, by rw [hroot]; norm_num⟩ hnp
  ·
    intro CA CB hCA_p hCA_c hCB_p hCB_c hAm hBm
    have hnp : ¬ (modIdeal 30 (3 ^ (2 * 8)) (pow_pos (by omega : 0 < 3) _) 31321438
        (by exact_mod_cast (⟨22789946, by rw [polyA, hr, hs]; norm_num⟩ : (3 : ℤ) ^ (2 * 8) ∣ polyA 30 31321438))).IsPrincipal :=
      nonprincipal_modIdeal_of_reduced (a := 30) (KN := 3 ^ (2 * 8)) (JN := 29) (CK := 31321438) (CJ := 15)
        (μ := ⟨34521, 268⟩) (τ2 := ⟨-25118, -195⟩) (by omega) _ (by omega) (by omega)
        (by exact_mod_cast (⟨22789946, by rw [polyA, hr, hs]; norm_num⟩ : (3 : ℤ) ^ (2 * 8) ∣ polyA 30 31321438))
        ⟨30, by rw [polyA, hr, hs]; norm_num⟩
        (by rw [hr, hs]; norm_num [QuadElt.norm])
        ⟨1329, by dsimp [phi] <;> norm_num⟩
        (by rw [hr, hs]; apply QuadElt.ext <;> norm_num [QuadElt.mul, QuadElt.smul])
        ⟨-967, by dsimp [phi] <;> norm_num⟩
    exact ruleA_kill_neg (a := 30) (A := 3) (B := 10) (s := 8)
      (by omega) (by norm_num) (by decide) (by omega) (by omega) hsol
      hCA_p hCA_c hCB_p hCB_c hAm hBm (ψ0 := ⟨40098989, -640520⟩) (Ct := 753830206128385) (Cs := 31321438)
      ⟨306666912260500, by rw [polyA, hr, hs]; norm_num⟩
      ⟨251276735376123, by rw [hroot]; norm_num⟩
      (by rw [hr, hs]; norm_num [QuadElt.norm])
      ⟨-260571, by dsimp [phi] <;> norm_num⟩
      ⟨22789946, by rw [polyA, hr, hs]; norm_num⟩
      ⟨10440474, by rw [hroot]; norm_num⟩ hnp
  ·
    intro CA CB hCA_p hCA_c hCB_p hCB_c hAm hBm
    have hnp : ¬ (modIdeal 30 (5 ^ (2 * 2)) (pow_pos (by omega : 0 < 5) _) 491
        (by exact_mod_cast (⟨386, by rw [polyA, hr, hs]; norm_num⟩ : (5 : ℤ) ^ (2 * 2) ∣ polyA 30 491))).IsPrincipal :=
      nonprincipal_modIdeal_of_reduced (a := 30) (KN := 5 ^ (2 * 2)) (JN := 29) (CK := 491) (CJ := 15)
        (μ := ⟨-85, -4⟩) (τ2 := ⟨71, 3⟩) (by omega) _ (by omega) (by omega)
        (by exact_mod_cast (⟨386, by rw [polyA, hr, hs]; norm_num⟩ : (5 : ℤ) ^ (2 * 2) ∣ polyA 30 491))
        ⟨30, by rw [polyA, hr, hs]; norm_num⟩
        (by rw [hr, hs]; norm_num [QuadElt.norm])
        ⟨-5, by dsimp [phi] <;> norm_num⟩
        (by rw [hr, hs]; apply QuadElt.ext <;> norm_num [QuadElt.mul, QuadElt.smul])
        ⟨4, by dsimp [phi] <;> norm_num⟩
    exact ruleA_kill_pos (a := 30) (A := 5) (B := 6) (s := 2)
      (by omega) (by norm_num) (by decide) (by omega) (by omega) hsol
      hCA_p hCA_c hCB_p hCB_c hAm hBm (ψ0 := ⟨-91, -24⟩) (Ct := 309241) (Cs := 491)
      ⟨244812, by rw [polyA, hr, hs]; norm_num⟩
      ⟨61845, by rw [hroot]; norm_num⟩
      (by rw [hr, hs]; norm_num [QuadElt.norm])
      ⟨-19, by dsimp [phi] <;> norm_num⟩
      ⟨386, by rw [polyA, hr, hs]; norm_num⟩
      ⟨95, by rw [hroot]; norm_num⟩ hnp
  ·
    intro CA CB hCA_p hCA_c hCB_p hCB_c hAm hBm
    have hnp : ¬ (modIdeal 30 (5 ^ (2 * 2)) (pow_pos (by omega : 0 < 5) _) 491
        (by exact_mod_cast (⟨386, by rw [polyA, hr, hs]; norm_num⟩ : (5 : ℤ) ^ (2 * 2) ∣ polyA 30 491))).IsPrincipal :=
      nonprincipal_modIdeal_of_reduced (a := 30) (KN := 5 ^ (2 * 2)) (JN := 29) (CK := 491) (CJ := 15)
        (μ := ⟨-85, -4⟩) (τ2 := ⟨71, 3⟩) (by omega) _ (by omega) (by omega)
        (by exact_mod_cast (⟨386, by rw [polyA, hr, hs]; norm_num⟩ : (5 : ℤ) ^ (2 * 2) ∣ polyA 30 491))
        ⟨30, by rw [polyA, hr, hs]; norm_num⟩
        (by rw [hr, hs]; norm_num [QuadElt.norm])
        ⟨-5, by dsimp [phi] <;> norm_num⟩
        (by rw [hr, hs]; apply QuadElt.ext <;> norm_num [QuadElt.mul, QuadElt.smul])
        ⟨4, by dsimp [phi] <;> norm_num⟩
    exact ruleA_kill_neg (a := 30) (A := 5) (B := 6) (s := 2)
      (by omega) (by norm_num) (by decide) (by omega) (by omega) hsol
      hCA_p hCA_c hCB_p hCB_c hAm hBm (ψ0 := ⟨-91, -24⟩) (Ct := 309241) (Cs := 491)
      ⟨244812, by rw [polyA, hr, hs]; norm_num⟩
      ⟨61845, by rw [hroot]; norm_num⟩
      (by rw [hr, hs]; norm_num [QuadElt.norm])
      ⟨-19, by dsimp [phi] <;> norm_num⟩
      ⟨386, by rw [polyA, hr, hs]; norm_num⟩
      ⟨95, by rw [hroot]; norm_num⟩ hnp

theorem base_33_impossible {b k : ℕ} (hk : 2 ≤ k)
    (hsol : ((33 : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * 33 + 1)
        = 4 * (33 : ℤ) ^ (2 * k + 1)) : False := by
  have hr : rOf 33 = 0 := by decide
  have hs : sOf 33 = 800 := by decide
  have hroot : root0 33 = 17 := by decide
  refine two_prime_ruleA_impossible (a := 33) (p1 := 3) (e1 := 1)
    (p2 := 11) (e2 := 1) (s := 3) (JN := 4)
    (Ct := 231047) (Cs := 683) (CJ := 2)
    (ψ0 := ⟨329, 23⟩) (μ := ⟨-46, 1⟩) (τ2 := ⟨42, -1⟩)
    (by omega) hk (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide) (by norm_num) (by omega) (by omega) (by omega)
    ⟨100449, by rw [polyA, hr, hs]; norm_num⟩
    ⟨77010, by rw [hroot]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨10, by dsimp [phi] <;> norm_num⟩
    ⟨641, by rw [polyA, hr, hs]; norm_num⟩
    ⟨222, by rw [hroot]; norm_num⟩
    ⟨201, by rw [polyA, hr, hs]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨-11, by dsimp [phi] <;> norm_num⟩
    (by rw [hr, hs]; apply QuadElt.ext <;> norm_num [QuadElt.mul, QuadElt.smul])
    ⟨10, by dsimp [phi] <;> norm_num⟩ hsol

theorem base_34_impossible {b k : ℕ} (hk : 2 ≤ k)
    (hsol : ((34 : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * 34 + 1)
        = 4 * (34 : ℤ) ^ (2 * k + 1)) : False := by
  have hr : rOf 34 = 1 := by decide
  have hs : sOf 34 = 850 := by decide
  have hroot : root0 34 = 18 := by decide
  refine two_prime_ruleA_impossible (a := 34) (p1 := 2) (e1 := 1)
    (p2 := 17) (e2 := 1) (s := 5) (JN := 33)
    (Ct := 95414) (Cs := 182) (CJ := 17)
    (ψ0 := ⟨978, -11⟩) (μ := ⟨181, 1⟩) (τ2 := ⟨-33, 0⟩)
    (by omega) hk (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide) (by norm_num) (by omega) (by omega) (by omega)
    ⟨8682, by rw [polyA, hr, hs]; norm_num⟩
    ⟨47698, by rw [hroot]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨-1, by dsimp [phi] <;> norm_num⟩
    ⟨33, by rw [polyA, hr, hs]; norm_num⟩
    ⟨82, by rw [hroot]; norm_num⟩
    ⟨34, by rw [polyA, hr, hs]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨6, by dsimp [phi] <;> norm_num⟩
    (by rw [hr, hs]; apply QuadElt.ext <;> norm_num [QuadElt.mul, QuadElt.smul])
    ⟨-1, by dsimp [phi] <;> norm_num⟩ hsol

theorem base_35_impossible {b k : ℕ} (hk : 2 ≤ k)
    (hsol : ((35 : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * 35 + 1)
        = 4 * (35 : ℤ) ^ (2 * k + 1)) : False := by
  have hr : rOf 35 = 0 := by decide
  have hs : sOf 35 = 901 := by decide
  have hroot : root0 35 = 18 := by decide
  refine two_prime_ruleA_impossible (a := 35) (p1 := 5) (e1 := 1)
    (p2 := 7) (e2 := 1) (s := 3) (JN := 17)
    (Ct := 39534168) (Cs := 2918) (CJ := 0)
    (ψ0 := ⟨11511, -352⟩) (μ := ⟨187, -16⟩) (τ2 := ⟨-34, 3⟩)
    (by omega) hk (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide) (by norm_num) (by omega) (by omega) (by omega)
    ⟨6401845, by rw [polyA, hr, hs]; norm_num⟩
    ⟨7906830, by rw [hroot]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨-57, by dsimp [phi] <;> norm_num⟩
    ⟨545, by rw [polyA, hr, hs]; norm_num⟩
    ⟨580, by rw [hroot]; norm_num⟩
    ⟨53, by rw [polyA, hr, hs]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨11, by dsimp [phi] <;> norm_num⟩
    (by rw [hr, hs]; apply QuadElt.ext <;> norm_num [QuadElt.mul, QuadElt.smul])
    ⟨-2, by dsimp [phi] <;> norm_num⟩ hsol

theorem base_36_impossible {b k : ℕ} (hk : 2 ≤ k)
    (hsol : ((36 : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * 36 + 1)
        = 4 * (36 : ℤ) ^ (2 * k + 1)) : False := by
  have hr : rOf 36 = 1 := by decide
  have hs : sOf 36 = 954 := by decide
  have hroot : root0 36 = 19 := by decide
  have hg1 : gamma1 36 = ⟨17, 1⟩ := by decide
  have haE : alphaElt 36 = ⟨18, 1⟩ := by decide
  refine two_prime_ruleB_prime_impossible (a := 36) (p1 := 2) (e1 := 2)
    (p2 := 3) (e2 := 2) (t0 := 3) (q := 7) (eq := 1)
    (s := 1) (JN := 16)
    (Ct := 20229955) (Cs := 3) (CJ := 3) (g := 52079)
    (ψ0 := ⟨-12619, 345⟩) (Ψ := ⟨-368883, -52079⟩) (Φ := ⟨70039581435, -1175266793⟩)
    (μ := ⟨16, 0⟩) (τ2 := ⟨-3, 1⟩)
    (by omega) hk (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
    (by omega) (by omega)
    ⟨1524579, by rw [polyA, hr, hs]; norm_num⟩
    ⟨5057484, by rw [hroot]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨26, by dsimp [phi] <;> norm_num⟩
    ⟨60, by rw [polyA, hr, hs]; norm_num⟩
    ⟨-4, by rw [hroot]; norm_num⟩
    ⟨60, by rw [polyA, hr, hs]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨1, by dsimp [phi] <;> norm_num⟩
    (by rw [hr, hs]; apply QuadElt.ext <;> norm_num [QuadElt.mul, QuadElt.smul])
    ⟨0, by dsimp [phi] <;> norm_num⟩
    (by rw [hr, hs, hg1, haE]; apply QuadElt.ext <;> norm_num [powElt, QuadElt.mul, QuadElt.conj, QuadElt.smul])
    (by rw [hr, hs, haE]; apply QuadElt.ext <;> norm_num [powElt, QuadElt.mul, QuadElt.smul])
    (by omega) ⟨-1, by norm_num⟩ ⟨-22567, by norm_num⟩ hsol

theorem base_38_impossible {b k : ℕ} (hk : 2 ≤ k)
    (hsol : ((38 : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * 38 + 1)
        = 4 * (38 : ℤ) ^ (2 * k + 1)) : False := by
  have hr : rOf 38 = 1 := by decide
  have hs : sOf 38 = 1064 := by decide
  have hroot : root0 38 = 20 := by decide
  have hg1 : gamma1 38 = ⟨18, 1⟩ := by decide
  have haE : alphaElt 38 = ⟨19, 1⟩ := by decide
  refine two_prime_ruleB_prime_impossible (a := 38) (p1 := 2) (e1 := 1)
    (p2 := 19) (e2 := 1) (t0 := 4) (q := 3) (eq := 2)
    (s := 3) (JN := 26)
    (Ct := 233064) (Cs := 40) (CJ := 25) (g := 1505899)
    (ψ0 := ⟨-424, 9⟩) (Ψ := ⟨61586296, -1505899⟩) (Φ := ⟨-37297438424696, 4951831116811⟩)
    (μ := ⟨-25, 1⟩) (τ2 := ⟨-1, -1⟩)
    (by omega) hk (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
    (by omega) (by omega)
    ⟨207209, by rw [polyA, hr, hs]; norm_num⟩
    ⟨116522, by rw [hroot]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨8, by dsimp [phi] <;> norm_num⟩
    ⟨41, by rw [polyA, hr, hs]; norm_num⟩
    ⟨10, by rw [hroot]; norm_num⟩
    ⟨64, by rw [polyA, hr, hs]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨0, by dsimp [phi] <;> norm_num⟩
    (by rw [hr, hs]; apply QuadElt.ext <;> norm_num [QuadElt.mul, QuadElt.smul])
    ⟨-1, by dsimp [phi] <;> norm_num⟩
    (by rw [hr, hs, hg1, haE]; apply QuadElt.ext <;> norm_num [powElt, QuadElt.mul, QuadElt.conj, QuadElt.smul])
    (by rw [hr, hs, haE]; apply QuadElt.ext <;> norm_num [powElt, QuadElt.mul, QuadElt.smul])
    (by omega) ⟨-1, by norm_num⟩ ⟨3288289, by norm_num⟩ hsol

theorem base_39_impossible {b k : ℕ} (hk : 2 ≤ k)
    (hsol : ((39 : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * 39 + 1)
        = 4 * (39 : ℤ) ^ (2 * k + 1)) : False := by
  have hr : rOf 39 = 0 := by decide
  have hs : sOf 39 = 1121 := by decide
  have hroot : root0 39 = 20 := by decide
  have hg1 : gamma1 39 = ⟨19, 1⟩ := by decide
  have haE : alphaElt 39 = ⟨20, 1⟩ := by decide
  refine two_prime_ruleB_prime_impossible (a := 39) (p1 := 3) (e1 := 1)
    (p2 := 13) (e2 := 1) (t0 := 5) (q := 11) (eq := 1)
    (s := 1) (JN := 9)
    (Ct := 23042933849) (Cs := 2) (CJ := 2) (g := 11106071)
    (ψ0 := ⟨-84635, 4648⟩) (Ψ := ⟨3453376939, -11106071⟩) (Φ := ⟨-310198493352107020, 2018602603910351⟩)
    (μ := ⟨9, 0⟩) (τ2 := ⟨-2, 1⟩)
    (by omega) hk (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
    (by omega) (by omega)
    ⟨16920295458, by rw [polyA, hr, hs]; norm_num⟩
    ⟨7680977943, by rw [hroot]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨3413, by dsimp [phi] <;> norm_num⟩
    ⟨125, by rw [polyA, hr, hs]; norm_num⟩
    ⟨-6, by rw [hroot]; norm_num⟩
    ⟨125, by rw [polyA, hr, hs]; norm_num⟩
    (by rw [hr, hs]; norm_num [QuadElt.norm])
    ⟨1, by dsimp [phi] <;> norm_num⟩
    (by rw [hr, hs]; apply QuadElt.ext <;> norm_num [QuadElt.mul, QuadElt.smul])
    ⟨0, by dsimp [phi] <;> norm_num⟩
    (by rw [hr, hs, hg1, haE]; apply QuadElt.ext <;> norm_num [powElt, QuadElt.mul, QuadElt.conj, QuadElt.smul])
    (by rw [hr, hs, haE]; apply QuadElt.ext <;> norm_num [powElt, QuadElt.mul, QuadElt.smul])
    (by omega) ⟨-1, by norm_num⟩ ⟨181756681, by norm_num⟩ hsol

/-- Complete unconditional Track B closure: no H1 solution for `3 ≤ a ≤ 39`, odd `M ≥ 5`. -/
theorem trackB_closed {a b k : ℕ} (ha3 : 3 ≤ a) (ha39 : a ≤ 39) (hk : 2 ≤ k)
    (hsol : ((a : ℤ) - 1) * (2 * b + 1) ^ 2 + (3 * a + 1)
        = 4 * (a : ℤ) ^ (2 * k + 1)) : False := by
  interval_cases a
  · exact prime_power_impossible (a := 3) (p := 3) (e := 1) (by omega) hk (by norm_num) (by omega) (by norm_num) hsol
  · exact prime_power_impossible (a := 4) (p := 2) (e := 2) (by omega) hk (by norm_num) (by omega) (by norm_num) hsol
  · exact prime_power_impossible (a := 5) (p := 5) (e := 1) (by omega) hk (by norm_num) (by omega) (by norm_num) hsol
  · exact base_6_impossible hk hsol
  · exact prime_power_impossible (a := 7) (p := 7) (e := 1) (by omega) hk (by norm_num) (by omega) (by norm_num) hsol
  · exact prime_power_impossible (a := 8) (p := 2) (e := 3) (by omega) hk (by norm_num) (by omega) (by norm_num) hsol
  · exact prime_power_impossible (a := 9) (p := 3) (e := 2) (by omega) hk (by norm_num) (by omega) (by norm_num) hsol
  · exact base_10_impossible hk hsol
  · exact prime_power_impossible (a := 11) (p := 11) (e := 1) (by omega) hk (by norm_num) (by omega) (by norm_num) hsol
  · exact base_12_impossible hk hsol
  · exact prime_power_impossible (a := 13) (p := 13) (e := 1) (by omega) hk (by norm_num) (by omega) (by norm_num) hsol
  · exact base_14_impossible hk hsol
  · exact base_15_impossible hk hsol
  · exact prime_power_impossible (a := 16) (p := 2) (e := 4) (by omega) hk (by norm_num) (by omega) (by norm_num) hsol
  · exact prime_power_impossible (a := 17) (p := 17) (e := 1) (by omega) hk (by norm_num) (by omega) (by norm_num) hsol
  · exact base_18_impossible hk hsol
  · exact prime_power_impossible (a := 19) (p := 19) (e := 1) (by omega) hk (by norm_num) (by omega) (by norm_num) hsol
  · exact base_20_impossible hk hsol
  · exact base_21_impossible hk hsol
  · exact base_22_impossible hk hsol
  · exact prime_power_impossible (a := 23) (p := 23) (e := 1) (by omega) hk (by norm_num) (by omega) (by norm_num) hsol
  · exact base_24_impossible hk hsol
  · exact prime_power_impossible (a := 25) (p := 5) (e := 2) (by omega) hk (by norm_num) (by omega) (by norm_num) hsol
  · exact base_26_impossible hk hsol
  · exact prime_power_impossible (a := 27) (p := 3) (e := 3) (by omega) hk (by norm_num) (by omega) (by norm_num) hsol
  · exact base_28_impossible hk hsol
  · exact prime_power_impossible (a := 29) (p := 29) (e := 1) (by omega) hk (by norm_num) (by omega) (by norm_num) hsol
  · exact base_30_impossible hk hsol
  · exact prime_power_impossible (a := 31) (p := 31) (e := 1) (by omega) hk (by norm_num) (by omega) (by norm_num) hsol
  · exact prime_power_impossible (a := 32) (p := 2) (e := 5) (by omega) hk (by norm_num) (by omega) (by norm_num) hsol
  · exact base_33_impossible hk hsol
  · exact base_34_impossible hk hsol
  · exact base_35_impossible hk hsol
  · exact base_36_impossible hk hsol
  · exact prime_power_impossible (a := 37) (p := 37) (e := 1) (by omega) hk (by norm_num) (by omega) (by norm_num) hsol
  · exact base_38_impossible hk hsol
  · exact base_39_impossible hk hsol


end GoormaghtighTrackB

/- ===== assembly section: bgk1 (bgk1-jay.lean) ===== -/

/- Round 13 BGK d=2 engine, Module A + determinant/lower-bound skeleton.
   H1: R_M(a) = b^2+b+1, M = 2*m0+1 odd, a smaller base.
   P = 2*a^m0, Q = 2*b+1, alpha = sqrt((a-1)/a), Lambda = P - alpha*Q.
   Proved: Pell identity a*(2*a^m0)^2 - (a-1)*(2*b+1)^2 = 3*a+1,
   conjugate identity, 0 < Lambda <= 2/a^m0, Q <= 3*a^m0, and conditional
   lower bound (1/2)*a^(2*m0) <= |Q1| under either:
     (1) Even t with non-proportionality 2*Q1 != t*(2*b+1), or
     (2) Odd Q1 with 4 | t.
   Modules B/D supply the divisibility/non-vanishing and delta bounds. -/

namespace GoormaghtighBGK

def repunit (base digits : ℕ) : ℕ := ∑ i ∈ Finset.range digits, base ^ i

theorem repunit_three (y : ℕ) : repunit y 3 = y ^ 2 + y + 1 := by
  simp only [repunit, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem sub_one_mul_repunit_add_one {b : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    (b - 1) * repunit b n + 1 = b ^ n := by
  have h := geom_sum_mul_add (b - 1) n
  rw [Nat.sub_add_cancel hb] at h
  rw [mul_comm]
  exact h

/-- Pell identity from an H1 solution: `a*(2*a^m0)^2 - (a-1)*(2*b+1)^2 = 3*a+1`. -/
theorem pell_identity {a b m0 : ℕ} (ha : 2 ≤ a)
    (h : repunit a (2 * m0 + 1) = repunit b 3) :
    (a : ℤ) * (2 * (a : ℤ) ^ m0) ^ 2 - ((a : ℤ) - 1) * (2 * (b : ℤ) + 1) ^ 2
      = 3 * (a : ℤ) + 1 := by
  have hgeom := sub_one_mul_repunit_add_one (by omega : 1 ≤ a) (2 * m0 + 1)
  rw [h, repunit_three] at hgeom
  have hZ : ((a : ℤ) - 1) * ((b : ℤ) ^ 2 + b + 1) + 1
      = (a : ℤ) ^ (2 * m0 + 1) := by
    have hcast := congrArg (fun n : ℕ => (n : ℤ)) hgeom
    push_cast [Nat.cast_sub (by omega : 1 ≤ a)] at hcast
    exact hcast
  have hpow : (a : ℤ) ^ (2 * m0 + 1) = (a : ℤ) * ((a : ℤ) ^ m0) ^ 2 := by
    rw [pow_succ, mul_comm 2 m0, pow_mul]
    ring
  linear_combination -4 * hZ - 4 * hpow

/-- Module A: `0 < Lambda <= 2 / a^m0` and `Q <= 3 * a^m0` over `ℝ`. -/
theorem lambda_bounds {a b m0 : ℕ} (ha : 2 ≤ a)
    (h : repunit a (2 * m0 + 1) = repunit b 3) :
    let P : ℝ := 2 * (a : ℝ) ^ m0
    let Q : ℝ := 2 * (b : ℝ) + 1
    let alpha : ℝ := Real.sqrt ((a - 1 : ℝ) / a)
    0 < P - alpha * Q ∧ P - alpha * Q ≤ 2 / (a : ℝ) ^ m0
      ∧ Q ≤ 3 * (a : ℝ) ^ m0 := by
  intro P Q alpha
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0 : ℝ) < a := by linarith
  have ha1 : (0 : ℝ) < a - 1 := by linarith
  have hP : 0 < P := by dsimp only [P]; positivity
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hα2 : alpha ^ 2 = (a - 1 : ℝ) / a := by
    dsimp only [alpha]
    rw [Real.sq_sqrt]
    positivity
  have hα0 : 0 ≤ alpha := Real.sqrt_nonneg _
  have hpell := pell_identity ha h
  have hpellR : (a : ℝ) * P ^ 2 - (a - 1 : ℝ) * Q ^ 2 = 3 * a + 1 := by
    have hcast : (((a : ℤ) * (2 * (a : ℤ) ^ m0) ^ 2
        - ((a : ℤ) - 1) * (2 * (b : ℤ) + 1) ^ 2 : ℤ) : ℝ)
        = ((3 * (a : ℤ) + 1 : ℤ) : ℝ) := congrArg Int.cast hpell
    push_cast at hcast
    simpa only [P, Q] using hcast
  -- Conjugate product: (P - alpha Q)(P + alpha Q) = (3a+1)/a.
  have hconj : (P - alpha * Q) * (P + alpha * Q) = (3 * a + 1) / a := by
    have hdiff : (P - alpha * Q) * (P + alpha * Q)
        = P ^ 2 - alpha ^ 2 * Q ^ 2 := by ring
    rw [hdiff, hα2]
    have hane : (a : ℝ) ≠ 0 := ha0.ne'
    field_simp [hane]
    linear_combination hpellR
  have hsum : 0 < P + alpha * Q := by positivity
  have hpos : 0 < P - alpha * Q := by
    by_contra hc
    push Not at hc
    have : (P - alpha * Q) * (P + alpha * Q) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc hsum.le
    rw [hconj] at this
    have : (0 : ℝ) < (3 * a + 1) / a := by positivity
    linarith
  have hle : P - alpha * Q ≤ 2 / (a : ℝ) ^ m0 := by
    have hmul : (P - alpha * Q) * (P + alpha * Q)
        ≤ (2 / (a : ℝ) ^ m0) * (P + alpha * Q) := by
      rw [hconj]
      have h1 : (3 * (a : ℝ) + 1) / a ≤ 4 := by
        rw [div_le_iff₀ ha0]
        linarith
      have h2 : (4 : ℝ) ≤ (2 / (a : ℝ) ^ m0) * (P + alpha * Q) := by
        have hpow : (0 : ℝ) < (a : ℝ) ^ m0 := by positivity
        have hP' : P = 2 * (a : ℝ) ^ m0 := rfl
        rw [hP', div_mul_eq_mul_div, le_div_iff₀ hpow]
        linarith [mul_nonneg hα0 hQ.le]
      linarith
    exact le_of_mul_le_mul_right hmul hsum
  have hQle : Q ≤ 3 * (a : ℝ) ^ m0 := by
    -- (a-1)*Q^2 = a*P^2 - (3a+1) <= 4*a*a^(2m0) <= 9*(a-1)*a^(2m0) for a >= 2.
    have hP2 : P ^ 2 = 4 * ((a : ℝ) ^ m0) ^ 2 := by dsimp only [P]; ring
    have h1 : (a - 1 : ℝ) * Q ^ 2 ≤ 4 * (a : ℝ) * ((a : ℝ) ^ m0) ^ 2 := by
      have h3 : (a - 1 : ℝ) * Q ^ 2
          = 4 * (a : ℝ) * ((a : ℝ) ^ m0) ^ 2 - (3 * a + 1) := by
        linear_combination -hpellR + (a : ℝ) * hP2
      linarith
    have h2 : 4 * (a : ℝ) * ((a : ℝ) ^ m0) ^ 2
        ≤ (a - 1 : ℝ) * (3 * (a : ℝ) ^ m0) ^ 2 := by
      have h5a : (0 : ℝ) ≤ 5 * a - 9 := by linarith
      have hdiff : (a - 1 : ℝ) * (3 * (a : ℝ) ^ m0) ^ 2
          - 4 * (a : ℝ) * ((a : ℝ) ^ m0) ^ 2
          = (5 * a - 9) * ((a : ℝ) ^ m0) ^ 2 := by ring
      have hnn : (0 : ℝ) ≤ (5 * a - 9) * ((a : ℝ) ^ m0) ^ 2 :=
        mul_nonneg h5a (sq_nonneg _)
      linarith
    have hQ2 : Q ^ 2 ≤ (3 * (a : ℝ) ^ m0) ^ 2 :=
      le_of_mul_le_mul_left (le_trans h1 h2) ha1
    have hsumQ : 0 < Q + 3 * (a : ℝ) ^ m0 := by linarith
    by_contra hc
    push Not at hc
    have hprod : 0 < (Q - 3 * (a : ℝ) ^ m0) * (Q + 3 * (a : ℝ) ^ m0) :=
      mul_pos (sub_pos.mpr hc) hsumQ
    linarith
  exact ⟨hpos, hle, hQle⟩

/-- Determinant lower bound skeleton (non-proportionality contract).
    If `C0P1 = a^m0 * t` with `Even t`, `2*Q1 != t*(2*b+1)`, and `|delta| <= 1/6`,
    then `(1/2) * a^(2*m0) <= |Q1|`. -/
theorem q1_lower_bound {a b m0 : ℕ} (ha : 2 ≤ a)
    (h : repunit a (2 * m0 + 1) = repunit b 3)
    (Q1 C0P1 : ℤ)
    (hC0 : ∃ t : ℤ, C0P1 = (a : ℤ) ^ m0 * t ∧ Even t
      ∧ 2 * Q1 ≠ t * (2 * (b : ℤ) + 1))
    (hdelta : |(C0P1 : ℝ) - Real.sqrt ((a - 1 : ℝ) / a) * Q1| ≤ 1 / 6) :
    (1 / 2 : ℝ) * (a : ℝ) ^ (2 * m0) ≤ |(Q1 : ℝ)| := by
  obtain ⟨hpos, hle, hQle⟩ := lambda_bounds ha h
  set P : ℝ := 2 * (a : ℝ) ^ m0 with hPdef
  set Q : ℝ := 2 * (b : ℝ) + 1 with hQdef
  set alpha : ℝ := Real.sqrt ((a - 1 : ℝ) / a) with hαdef
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hpow : (0 : ℝ) < (a : ℝ) ^ m0 := by positivity
  have hQpos : (0 : ℝ) < Q := by rw [hQdef]; positivity
  obtain ⟨t, ht, ⟨u, hu⟩, hne_eq⟩ := hC0
  -- Bracket 2*Q1 - t*(2b+1) is a nonzero even integer, so |bracket| >= 2.
  have hdvd2 : (2 : ℤ) ∣ 2 * Q1 - t * (2 * (b : ℤ) + 1) := by
    use Q1 - u * (2 * (b : ℤ) + 1)
    rw [hu]; ring
  have hbracket_abs : (2 : ℝ) ≤ |2 * (Q1 : ℝ) - (t : ℝ) * Q| := by
    have habs : (2 : ℤ) ≤ |2 * Q1 - t * (2 * (b : ℤ) + 1)| := by
      obtain ⟨k, hk⟩ := hdvd2
      have hk0 : k ≠ 0 :=
        fun h0 => hne_eq (sub_eq_zero.mp (by rw [hk, h0, mul_zero]))
      rcases lt_or_gt_of_ne hk0 with hlt | hgt
      · rw [hk, abs_of_neg (by omega)]; omega
      · rw [hk, abs_of_pos (by omega)]; omega
    have hcast : ((|2 * Q1 - t * (2 * (b : ℤ) + 1)| : ℤ) : ℝ)
        = |2 * (Q1 : ℝ) - (t : ℝ) * Q| := by
      rw [Int.cast_abs]; congr 1; rw [hQdef]; push_cast; ring
    have hreal : (2 : ℝ) ≤ ((|2 * Q1 - t * (2 * (b : ℤ) + 1)| : ℤ) : ℝ) := by
      exact_mod_cast habs
    rwa [hcast] at hreal
  -- Lambda*Q1 - delta*Q = P*Q1 - C0P1*Q = a^m0 * (2*Q1 - t*Q), abs >= 2*a^m0.
  have hdet : |(P - alpha * Q) * (Q1 : ℝ)
      - ((C0P1 : ℝ) - alpha * (Q1 : ℝ)) * Q| ≥ 2 * (a : ℝ) ^ m0 := by
    have heq : (P - alpha * Q) * (Q1 : ℝ)
        - ((C0P1 : ℝ) - alpha * (Q1 : ℝ)) * Q
        = (a : ℝ) ^ m0 * (2 * (Q1 : ℝ) - (t : ℝ) * Q) := by
      have hC0R : (C0P1 : ℝ) = (a : ℝ) ^ m0 * (t : ℝ) := by exact_mod_cast ht
      rw [hC0R, hPdef]
      ring
    rw [heq, abs_mul, abs_of_pos hpow]
    linarith [mul_le_mul_of_nonneg_left hbracket_abs hpow.le]
  -- Triangle: Lambda*|Q1| >= 2*a^m0 - |delta|*Q >= (3/2)*a^m0.
  have htri : (3 / 2 : ℝ) * (a : ℝ) ^ m0 ≤ (P - alpha * Q) * |(Q1 : ℝ)| := by
    have h1 : |(P - alpha * Q) * (Q1 : ℝ)
        - ((C0P1 : ℝ) - alpha * (Q1 : ℝ)) * Q|
        ≤ |(P - alpha * Q) * (Q1 : ℝ)|
          + |((C0P1 : ℝ) - alpha * (Q1 : ℝ)) * Q| :=
      abs_sub _ _
    have h2 : |((C0P1 : ℝ) - alpha * (Q1 : ℝ)) * Q|
        ≤ (1 / 6) * (3 * (a : ℝ) ^ m0) := by
      rw [abs_mul, abs_of_pos hQpos]
      linarith [mul_le_mul_of_nonneg_right hdelta hQpos.le, hQle]
    have h3 : |(P - alpha * Q) * (Q1 : ℝ)| = (P - alpha * Q) * |(Q1 : ℝ)| := by
      rw [abs_mul, abs_of_pos hpos]
    linarith [hdet, h1, h2, h3]
  -- (1/2)*a^(2*m0)*Lambda <= a^m0 <= (3/2)*a^m0 <= |Q1|*Lambda, cancel Lambda > 0.
  have hmul : (1 / 2 : ℝ) * (a : ℝ) ^ (2 * m0) * (P - alpha * Q)
      ≤ |(Q1 : ℝ)| * (P - alpha * Q) := by
    have hleft : (1 / 2 : ℝ) * (a : ℝ) ^ (2 * m0) * (P - alpha * Q)
        ≤ (a : ℝ) ^ m0 := by
      have hpow2 : (a : ℝ) ^ (2 * m0) = ((a : ℝ) ^ m0) ^ 2 := by
        rw [mul_comm 2 m0, pow_mul]
      rw [hpow2]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) * ((a : ℝ) ^ m0) ^ 2 := by positivity
      calc (1 / 2 : ℝ) * ((a : ℝ) ^ m0) ^ 2 * (P - alpha * Q)
          ≤ (1 / 2 : ℝ) * ((a : ℝ) ^ m0) ^ 2 * (2 / (a : ℝ) ^ m0) :=
            mul_le_mul_of_nonneg_left hle hnn
        _ = (a : ℝ) ^ m0 := by
            have hne : (a : ℝ) ^ m0 ≠ 0 := hpow.ne'
            field_simp [hne]
    have hright : (3 / 2 : ℝ) * (a : ℝ) ^ m0 ≤ |(Q1 : ℝ)| * (P - alpha * Q) := by
      rw [mul_comm |(Q1 : ℝ)| (P - alpha * Q)]
      exact htri
    linarith [hleft, hright, hpow]
  exact le_of_mul_le_mul_right hmul hpos

/-- Corollary (mod-4 contract): if `Odd Q1` and `4 | t`, non-vanishing is free. -/
theorem q1_lower_bound_of_four_dvd {a b m0 : ℕ} (ha : 2 ≤ a)
    (h : repunit a (2 * m0 + 1) = repunit b 3)
    (Q1 C0P1 : ℤ) (hQ1odd : Odd Q1)
    (hC0 : ∃ t : ℤ, C0P1 = (a : ℤ) ^ m0 * t ∧ (4 : ℤ) ∣ t)
    (hdelta : |(C0P1 : ℝ) - Real.sqrt ((a - 1 : ℝ) / a) * Q1| ≤ 1 / 6) :
    (1 / 2 : ℝ) * (a : ℝ) ^ (2 * m0) ≤ |(Q1 : ℝ)| := by
  obtain ⟨t, ht, ⟨w, rfl⟩⟩ := hC0
  refine q1_lower_bound ha h Q1 C0P1 ⟨4 * w, ht, ⟨2 * w, by ring⟩, ?_⟩ hdelta
  intro heq
  obtain ⟨v, rfl⟩ := hQ1odd
  have hlin : 2 * (2 * v + 1) = 4 * (w * (2 * (b : ℤ) + 1)) := by
    rw [heq]; ring
  omega


end GoormaghtighBGK

/- ===== assembly section: bgk2 (bgk2_jay.lean) ===== -/

/-!
# BGK d = 2 Engine — Module B: Padé Construction, Parity, Pfaff Bound & Integral Remainder

Locked to `floor`: `m1Of m0 = 59 * m0 / 200`, `m2Of m0 = m1Of m0 + m0`.
Zero `sorry`, zero `nlinarith`, zero `padicValNat`, zero `Gamma`/`Beta`,
zero power series; standard axioms only.

Exports for `bgk3.lean` / `bgk4.lean`:
  1. `v2Fact`, `Cm2`, `Cm2_le_half_four_pow` (`2 * Cm2 m2 ≤ 4 ^ m2` for `1 ≤ m2`)
  2. `Q1Int`, `tInt`, `C0P1Int`:
     - `odd_Q1Int`: `Odd (Q1Int a m1 m2)` unconditionally
     - `two_pow_dvd_tInt`, `four_dvd_tInt`: `4 ∣ tInt a m1 m2` for `m1 + 2 ≤ m2`
     - `pos_Q1Int`, `Q1Int_upper_bound`: all-positive Pfaff upper bound
  3. `delta_eq_integral` & `delta_abs_le_beta_bound`: exact integral representation
     and elementary Beta upper bound on `|C0P1Int - √((a-1)/a) * Q1Int|`
  4. `bgk_contradiction_of_bounds`: one-shot bridge into `q1_lower_bound_of_four_dvd`
     from `bgk1-jay.lean`.
-/

namespace GoormaghtighBGK2

open GoormaghtighBGK

/-- Locked `floor` schedule `m1 = ⌊59 * m0 / 200⌋`, `m2 = m1 + m0`. -/
def m1Of (m0 : ℕ) : ℕ := 59 * m0 / 200
def m2Of (m0 : ℕ) : ℕ := m1Of m0 + m0

/-! ## 1. Self-contained 2-adic factorial split (zero `padicValNat`) -/

def v2Nat : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then v2Nat ((n + 1) / 2) + 1 else 0

def oddPart : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then oddPart ((n + 1) / 2) else n + 1

theorem two_pow_v2Nat_mul_oddPart : ∀ n : ℕ, 2 ^ v2Nat n * oddPart n = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [v2Nat, oddPart]
    | succ m =>
      unfold v2Nat oddPart
      by_cases h2 : (m + 1) % 2 = 0
      · simp only [if_pos h2]
        have hlt : (m + 1) / 2 < m + 1 := by omega
        have hih := ih ((m + 1) / 2) hlt
        calc 2 ^ (v2Nat ((m + 1) / 2) + 1) * oddPart ((m + 1) / 2)
            = 2 * (2 ^ v2Nat ((m + 1) / 2) * oddPart ((m + 1) / 2)) := by
              rw [pow_succ]; ring
          _ = 2 * ((m + 1) / 2) := by rw [hih]
          _ = m + 1 := by omega
      · simp only [if_neg h2, pow_zero, Nat.one_mul]

theorem odd_oddPart : ∀ n : ℕ, 1 ≤ n → Odd (oddPart n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero => omega
    | succ m =>
      unfold oddPart
      by_cases h2 : (m + 1) % 2 = 0
      · simp only [if_pos h2]
        exact ih ((m + 1) / 2) (by omega) (by omega)
      · simp only [if_neg h2]
        exact ⟨m / 2, by omega⟩

theorem v2Nat_two_mul_succ (k : ℕ) : v2Nat (2 * k + 2) = v2Nat (k + 1) + 1 := by
  conv_lhs => unfold v2Nat
  have hmod : (2 * k + 2) % 2 = 0 := by omega
  have hdiv : (2 * k + 2) / 2 = k + 1 := by omega
  simp only [if_pos hmod, hdiv]

theorem v2Nat_odd_succ (k : ℕ) : v2Nat (2 * k + 1) = 0 := by
  conv_lhs => unfold v2Nat
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  simp only [if_neg hmod]

def v2Fact : ℕ → ℕ
  | 0 => 0
  | n + 1 => v2Fact n + v2Nat (n + 1)

def oddFact : ℕ → ℕ
  | 0 => 1
  | n + 1 => oddFact n * oddPart (n + 1)

theorem two_pow_v2Fact_mul_oddFact : ∀ n : ℕ, 2 ^ v2Fact n * oddFact n = n.factorial
  | 0 => by simp [v2Fact, oddFact]
  | n + 1 => by
    rw [v2Fact, oddFact, pow_add, Nat.factorial_succ]
    calc 2 ^ v2Fact n * 2 ^ v2Nat (n + 1) * (oddFact n * oddPart (n + 1))
        = (2 ^ v2Nat (n + 1) * oddPart (n + 1)) * (2 ^ v2Fact n * oddFact n) := by ring
      _ = (n + 1) * n.factorial := by
          rw [two_pow_v2Nat_mul_oddPart, two_pow_v2Fact_mul_oddFact n]

theorem odd_oddFact : ∀ n : ℕ, Odd (oddFact n)
  | 0 => ⟨0, by decide⟩
  | n + 1 => (odd_oddFact n).mul (odd_oddPart (n + 1) (by omega))

theorem oddFact_pos (n : ℕ) : 0 < oddFact n := by
  obtain ⟨k, hk⟩ := odd_oddFact n
  omega

theorem v2Fact_mono {a b : ℕ} (h : a ≤ b) : v2Fact a ≤ v2Fact b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · have := ih (by omega)
      rw [v2Fact]; omega

theorem v2Fact_two_mul : ∀ k : ℕ, v2Fact (2 * k) = v2Fact k + k
  | 0 => by simp [v2Fact]
  | k + 1 => by
    have h1 : v2Fact (2 * (k + 1)) = v2Fact (2 * k + 1) + v2Nat (2 * k + 2) := rfl
    have h2 : v2Fact (2 * k + 1) = v2Fact (2 * k) + v2Nat (2 * k + 1) := rfl
    rw [h1, h2, v2Nat_odd_succ, v2Nat_two_mul_succ, v2Fact_two_mul k, v2Fact]
    omega

theorem v2Fact_lt : ∀ n : ℕ, 1 ≤ n → v2Fact n < n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : 1 ≤ k := by omega
      have h2k : k + k = 2 * k := by omega
      rw [h2k, v2Fact_two_mul]
      have := ih k (by omega) hk
      omega
    · cases k with
      | zero => simp [v2Fact, v2Nat]
      | succ k' =>
        have h1 : v2Fact (2 * (k' + 1) + 1) = v2Fact (2 * (k' + 1)) + v2Nat (2 * (k' + 1) + 1) := rfl
        rw [h1, v2Nat_odd_succ, Nat.add_zero]
        have := ih (2 * (k' + 1)) (by omega) (by omega)
        omega

/-- Exact denominator clearing factor `C(m2, 2) = 2^(m2 + v2(m2!))`. -/
def Cm2 (m2 : ℕ) : ℕ := 2 ^ (m2 + v2Fact m2)

theorem Cm2_pos (m2 : ℕ) : 0 < Cm2 m2 := pow_pos (by omega : 0 < 2) _

/-- Uniform tail bound: `2 * C(m2, 2) ≤ 4 ^ m2` for all `m2 ≥ 1`. -/
theorem Cm2_le_half_four_pow {m2 : ℕ} (hm2 : 1 ≤ m2) : 2 * Cm2 m2 ≤ 4 ^ m2 := by
  have hv : v2Fact m2 + 1 ≤ m2 := v2Fact_lt m2 hm2
  have h1 : 2 * Cm2 m2 = 2 ^ (m2 + v2Fact m2 + 1) := by
    unfold Cm2; rw [pow_succ, mul_comm]
  have h2 : 4 ^ m2 = 2 ^ (2 * m2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [h1, h2]
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-! ## 2. Pascal integrality of `oddProd n j / oddFact j` -/

/-- Odd falling product `(2n - 1)(2n - 3)...(2n + 1 - 2j)`. -/
def oddProd (n j : ℕ) : ℤ :=
  ∏ i ∈ Finset.range j, (2 * (n : ℤ) - 1 - 2 * (i : ℤ))

theorem oddProd_zero (n : ℕ) : oddProd n 0 = 1 := rfl

theorem oddProd_succ (n j : ℕ) :
    oddProd n (j + 1) = oddProd n j * (2 * (n : ℤ) - 1 - 2 * (j : ℤ)) := by
  unfold oddProd
  rw [Finset.prod_range_succ]

theorem oddProd_succ_left (n j : ℕ) :
    oddProd (n + 1) (j + 1) = (2 * (n : ℤ) + 1) * oddProd n j := by
  unfold oddProd
  rw [Finset.prod_range_succ']
  have h0 : 2 * ((n + 1 : ℕ) : ℤ) - 1 - 2 * ((0 : ℕ) : ℤ) = 2 * (n : ℤ) + 1 := by
    push_cast; ring
  rw [h0, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  push_cast; ring

theorem odd_oddProd (n j : ℕ) : Odd (oddProd n j) := by
  induction j with
  | zero => exact ⟨0, by norm_num [oddProd]⟩
  | succ j ih =>
    rw [oddProd_succ]
    exact ih.mul ⟨(n : ℤ) - 1 - (j : ℤ), by ring⟩

theorem pos_oddProd {m2 j : ℕ} (hj : j ≤ m2) : 0 < oddProd (m2 + 1) j := by
  induction j with
  | zero => norm_num [oddProd]
  | succ j ih =>
    rw [oddProd_succ]
    have h1 := ih (by omega)
    have h2 : (0 : ℤ) < 2 * ((m2 + 1 : ℕ) : ℤ) - 1 - 2 * (j : ℤ) := by
      push_cast; omega
    exact mul_pos h1 h2

private theorem central_binom_succ (j : ℕ) :
    (j + 1) * Nat.choose (2 * (j + 1)) (j + 1) = 2 * (2 * j + 1) * Nat.choose (2 * j) j := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show j + 1 ≤ 2 * (j + 1) by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
  have hsub1 : 2 * (j + 1) - (j + 1) = j + 1 := by omega
  have hsub2 : 2 * j - j = j := by omega
  rw [hsub1] at h1
  rw [hsub2] at h2
  have hfac : (2 * (j + 1)).factorial = 2 * (j + 1) * (2 * j + 1) * (2 * j).factorial := by
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hlhs : ((j + 1) * Nat.choose (2 * (j + 1)) (j + 1)) * (j.factorial * j.factorial * (j + 1))
      = (2 * (2 * j + 1) * Nat.choose (2 * j) j) * (j.factorial * j.factorial * (j + 1)) := by
    calc ((j + 1) * Nat.choose (2 * (j + 1)) (j + 1)) * (j.factorial * j.factorial * (j + 1))
        = Nat.choose (2 * (j + 1)) (j + 1) * ((j + 1) * j.factorial) * ((j + 1) * j.factorial) := by
          ring
      _ = (2 * (j + 1)).factorial := by
          rw [← Nat.factorial_succ]; exact h1
      _ = 2 * (j + 1) * (2 * j + 1) * (2 * j).factorial := hfac
      _ = 2 * (j + 1) * (2 * j + 1) * (Nat.choose (2 * j) j * j.factorial * j.factorial) := by
          rw [← h2]
      _ = (2 * (2 * j + 1) * Nat.choose (2 * j) j) * (j.factorial * j.factorial * (j + 1)) := by
          ring
  have hpos : 0 < j.factorial * j.factorial * (j + 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos j)) (by omega)
  exact Nat.eq_of_mul_eq_mul_right hpos hlhs

/-- Auxiliary Pascal integer table representing `4^j * binom(n - 1/2, j)`. -/
def HRec : ℕ → ℕ → ℤ
  | 0, j => (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ)
  | _ + 1, 0 => 1
  | n + 1, j + 1 => HRec n (j + 1) + 4 * HRec n j

theorem fact_mul_HRec : ∀ n j : ℕ, (j.factorial : ℤ) * HRec n j = (2 : ℤ) ^ j * oddProd n j
  | 0, j => by
    induction j with
    | zero => simp [HRec, oddProd]
    | succ j ih =>
      rw [Nat.factorial_succ, oddProd_succ]
      have hcb : ((j + 1 : ℕ) : ℤ) * (Nat.choose (2 * (j + 1)) (j + 1) : ℤ)
          = 2 * (2 * (j : ℤ) + 1) * (Nat.choose (2 * j) j : ℤ) := by
        exact_mod_cast central_binom_succ j
      dsimp only [HRec] at ih ⊢
      push_cast
      calc ((j : ℤ) + 1) * (j.factorial : ℤ) * ((-1 : ℤ) ^ (j + 1) * (Nat.choose (2 * (j + 1)) (j + 1) : ℤ))
          = (j.factorial : ℤ) * (-1 : ℤ) ^ (j + 1) * (((j + 1 : ℕ) : ℤ) * (Nat.choose (2 * (j + 1)) (j + 1) : ℤ)) := by
            push_cast; ring
        _ = (j.factorial : ℤ) * (-1 : ℤ) ^ (j + 1) * (2 * (2 * (j : ℤ) + 1) * (Nat.choose (2 * j) j : ℤ)) := by
            rw [hcb]
        _ = ((j.factorial : ℤ) * ((-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ))) * (-2 * (2 * (j : ℤ) + 1)) := by
            rw [pow_succ]; ring
        _ = ((2 : ℤ) ^ j * oddProd 0 j) * (-2 * (2 * (j : ℤ) + 1)) := by rw [ih]
        _ = (2 : ℤ) ^ (j + 1) * (oddProd 0 j * (2 * (0 : ℤ) - 1 - 2 * (j : ℤ))) := by
            rw [pow_succ]; ring
  | n + 1, 0 => by simp [HRec, oddProd]
  | n + 1, j + 1 => by
    have ih1 := fact_mul_HRec n (j + 1)
    have ih2 := fact_mul_HRec n j
    dsimp only [HRec]
    rw [mul_add, ih1, Nat.factorial_succ]
    have hterm : (((j + 1) * j.factorial : ℕ) : ℤ) * (4 * HRec n j)
        = (2 : ℤ) ^ (j + 1) * (2 * ((j : ℤ) + 1) * oddProd n j) := by
      push_cast
      calc ((j : ℤ) + 1) * (j.factorial : ℤ) * (4 * HRec n j)
          = 4 * ((j : ℤ) + 1) * ((j.factorial : ℤ) * HRec n j) := by ring
        _ = 4 * ((j : ℤ) + 1) * ((2 : ℤ) ^ j * oddProd n j) := by rw [ih2]
        _ = (2 : ℤ) ^ (j + 1) * (2 * ((j : ℤ) + 1) * oddProd n j) := by rw [pow_succ]; ring
    rw [hterm, ← mul_add, oddProd_succ, oddProd_succ_left]
    ring

theorem oddFact_dvd_oddProd (n j : ℕ) : (oddFact j : ℤ) ∣ oddProd n j := by
  have h1 := fact_mul_HRec n j
  rw [← two_pow_v2Fact_mul_oddFact j] at h1
  push_cast at h1
  have hdvd : (oddFact j : ℤ) ∣ (2 : ℤ) ^ j * oddProd n j :=
    ⟨(2 : ℤ) ^ v2Fact j * HRec n j, by linear_combination -h1⟩
  have hcop : IsCoprime (oddFact j : ℤ) ((2 : ℤ) ^ j) := by
    obtain ⟨k, hk⟩ := odd_oddFact j
    have hcop2 : IsCoprime (oddFact j : ℤ) (2 : ℤ) :=
      ⟨1, -(k : ℤ), by
        have hkZ : (oddFact j : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
        linarith⟩
    exact hcop2.pow_right
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨q, hq⟩ := hdvd
  exact ⟨u * oddProd n j + v * q, by linear_combination -oddProd n j * huv + v * hq⟩

/-- Exact odd integer quotient `oddProd n j / oddFact j`. -/
def Ucoeff (n j : ℕ) : ℤ := oddProd n j / (oddFact j : ℤ)

theorem oddFact_mul_Ucoeff (n j : ℕ) : (oddFact j : ℤ) * Ucoeff n j = oddProd n j :=
  Int.mul_ediv_cancel' (oddFact_dvd_oddProd n j)

theorem odd_Ucoeff (n j : ℕ) : Odd (Ucoeff n j) := by
  have h := odd_oddProd n j
  rw [← oddFact_mul_Ucoeff n j] at h
  by_contra hnot
  rw [Int.not_odd_iff_even] at hnot
  obtain ⟨u, hu⟩ := hnot
  obtain ⟨v, hv⟩ := h
  have hthis : (oddFact j : ℤ) * (u + u) = 2 * v + 1 := by rw [← hu, hv]
  obtain ⟨w, hw⟩ : Even ((oddFact j : ℤ) * (u + u)) := ⟨(oddFact j : ℤ) * u, by ring⟩
  omega

theorem pos_Ucoeff {m2 j : ℕ} (hj : j ≤ m2) : 0 < Ucoeff (m2 + 1) j := by
  have hpos := pos_oddProd hj
  rw [← oddFact_mul_Ucoeff] at hpos
  have hof : (0 : ℤ) < (oddFact j : ℤ) := by exact_mod_cast oddFact_pos j
  exact pos_of_mul_pos_right hpos hof.le

theorem Ucoeff_eq_div_real (n j : ℕ) :
    (Ucoeff n j : ℝ) = (oddProd n j : ℝ) / (oddFact j : ℝ) := by
  have h : ((oddFact j : ℤ) : ℝ) * (Ucoeff n j : ℝ) = (oddProd n j : ℝ) := by
    exact_mod_cast oddFact_mul_Ucoeff n j
  have hne : (oddFact j : ℝ) ≠ 0 := by exact_mod_cast (oddFact_pos j).ne'
  exact eq_div_of_mul_eq hne (by simpa only [Int.cast_natCast, mul_comm] using h)

/-! ## 3. Exact integer approximants `Q1Int`, `tInt`, `C0P1Int`, parity & Pfaff bound -/

/-- Exact integer denominator `Q1 = C(m2, 2) * a^m2 * Q(1/a)` directly in all-positive Pfaff form. -/
def Q1Int (a m1 m2 : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (m2 + 1),
    (2 : ℤ) ^ (k + (v2Fact m2 - v2Fact (m2 - k)))
    * (Nat.choose (m1 + k) m1 : ℤ)
    * Ucoeff (m2 + 1) (m2 - k)
    * ((a : ℤ) - 1) ^ k

/-- Exact integer quotient `t = C(m2, 2) * a^m1 * P(1/a)`. -/
def tInt (a m1 m2 : ℕ) : ℤ :=
  ∑ d ∈ Finset.range (m1 + 1),
    (-1 : ℤ) ^ d
    * (2 : ℤ) ^ ((m2 - d) + (v2Fact m2 - v2Fact d))
    * (Nat.choose (m1 + m2 - d) m2 : ℤ)
    * Ucoeff (m2 + 1) d
    * (a : ℤ) ^ (m1 - d)

/-- Exact integer numerator `C0P1 = a^(m2 - m1) * tInt`. -/
def C0P1Int (a m1 m2 : ℕ) : ℤ := (a : ℤ) ^ (m2 - m1) * tInt a m1 m2

/-- Unconditional parity: `Q1Int` is ALWAYS odd for every `a, m1, m2`. -/
theorem odd_Q1Int (a m1 m2 : ℕ) : Odd (Q1Int a m1 m2) := by
  unfold Q1Int
  rw [Finset.sum_range_succ']
  have hrest_even : (2 : ℤ) ∣ ∑ k ∈ Finset.range m2,
      (2 : ℤ) ^ ((k + 1) + (v2Fact m2 - v2Fact (m2 - (k + 1))))
      * (Nat.choose (m1 + (k + 1)) m1 : ℤ)
      * Ucoeff (m2 + 1) (m2 - (k + 1))
      * ((a : ℤ) - 1) ^ (k + 1) := by
    apply Finset.dvd_sum
    intro k _
    have h2 : (2 : ℤ) ∣ (2 : ℤ) ^ ((k + 1) + (v2Fact m2 - v2Fact (m2 - (k + 1)))) :=
      dvd_pow_self (2 : ℤ) (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _) _
  obtain ⟨r, hr⟩ := hrest_even
  have h0 : (2 : ℤ) ^ (0 + (v2Fact m2 - v2Fact (m2 - 0)))
      * (Nat.choose (m1 + 0) m1 : ℤ)
      * Ucoeff (m2 + 1) (m2 - 0)
      * ((a : ℤ) - 1) ^ 0 = Ucoeff (m2 + 1) m2 := by
    simp only [Nat.sub_zero, Nat.sub_self, Nat.add_zero, pow_zero, Nat.choose_self,
      Nat.cast_one, one_mul, mul_one]
  obtain ⟨u, hu⟩ := odd_Ucoeff (m2 + 1) m2
  rw [hr, h0, hu]
  exact ⟨r + u, by ring⟩

/-- Exact 2-power divisibility: `2^(m2 - m1) ∣ tInt a m1 m2`. -/
theorem two_pow_dvd_tInt (a : ℕ) {m1 m2 : ℕ} (h : m1 ≤ m2) :
    (2 : ℤ) ^ (m2 - m1) ∣ tInt a m1 m2 := by
  unfold tInt
  apply Finset.dvd_sum
  intro d hd
  have hd_le : d ≤ m1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have hexp : m2 - m1 ≤ (m2 - d) + (v2Fact m2 - v2Fact d) := by omega
  have hpow : (2 : ℤ) ^ (m2 - m1) ∣ (2 : ℤ) ^ ((m2 - d) + (v2Fact m2 - v2Fact d)) :=
    pow_dvd_pow (2 : ℤ) hexp
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right hpow _) _) _) _

/-- Mod-4 contract for `bgk1-jay.lean`: `4 ∣ tInt a m1 m2` whenever `m1 + 2 ≤ m2`. -/
theorem four_dvd_tInt (a : ℕ) {m1 m2 : ℕ} (h : m1 + 2 ≤ m2) :
    (4 : ℤ) ∣ tInt a m1 m2 := by
  have h1 := two_pow_dvd_tInt a (by omega : m1 ≤ m2)
  have h4 : (4 : ℤ) ∣ (2 : ℤ) ^ (m2 - m1) := by
    simpa [show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num] using
      pow_dvd_pow (2 : ℤ) (by omega : 2 ≤ m2 - m1)
  exact dvd_trans h4 h1

/-- Strict positivity of `Q1Int` for all `a ≥ 2` (every Pfaff term is positive). -/
theorem pos_Q1Int {a : ℕ} (ha : 2 ≤ a) (m1 m2 : ℕ) : 0 < Q1Int a m1 m2 := by
  unfold Q1Int
  apply Finset.sum_pos
  · intro k hk
    have hk_le : k ≤ m2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : (0 : ℤ) < (2 : ℤ) ^ (k + (v2Fact m2 - v2Fact (m2 - k))) :=
      pow_pos (by omega) _
    have h2 : (0 : ℤ) < (Nat.choose (m1 + k) m1 : ℤ) := by
      exact_mod_cast Nat.choose_pos (by omega : m1 ≤ m1 + k)
    have h3 : 0 < Ucoeff (m2 + 1) (m2 - k) := pos_Ucoeff (by omega)
    have h4 : (0 : ℤ) < ((a : ℤ) - 1) ^ k := pow_pos (by omega) k
    exact mul_pos (mul_pos (mul_pos h1 h2) h3) h4
  · exact ⟨0, Finset.mem_range.mpr (by omega)⟩

private theorem oddProd_le_two_pow_fact_choose (m2 : ℕ) :
    ∀ j : ℕ, j ≤ m2 →
      oddProd (m2 + 1) j ≤ (2 : ℤ) ^ j * (j.factorial : ℤ) * (Nat.choose (m2 + 1) j : ℤ) := by
  intro j
  induction j with
  | zero => intro _; simp [oddProd]
  | succ j ih =>
    intro hj
    rw [oddProd_succ]
    have h1 := ih (by omega)
    have hpos : 0 ≤ oddProd (m2 + 1) j := (pos_oddProd (by omega)).le
    have hfac_le : 2 * ((m2 + 1 : ℕ) : ℤ) - 1 - 2 * (j : ℤ)
        ≤ 2 * (((m2 + 1 - j : ℕ) : ℤ)) := by
      have : (j : ℤ) ≤ (m2 + 1 : ℤ) := by omega
      push_cast [Nat.cast_sub (by omega : j ≤ m2 + 1)]
      omega
    have hstep : oddProd (m2 + 1) j * (2 * ((m2 + 1 : ℕ) : ℤ) - 1 - 2 * (j : ℤ))
        ≤ ((2 : ℤ) ^ j * (j.factorial : ℤ) * (Nat.choose (m2 + 1) j : ℤ))
          * (2 * ((m2 + 1 - j : ℕ) : ℤ)) :=
      mul_le_mul h1 hfac_le (by push_cast; omega)
        (mul_nonneg (mul_nonneg (pow_nonneg (by omega) _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    have hch : Nat.choose (m2 + 1) (j + 1) * (j + 1) = Nat.choose (m2 + 1) j * (m2 + 1 - j) := by
      have ha := Nat.choose_mul_factorial_mul_factorial (show j + 1 ≤ m2 + 1 by omega)
      have hb := Nat.choose_mul_factorial_mul_factorial (show j ≤ m2 + 1 by omega)
      have hsub : m2 + 1 - j = (m2 + 1 - (j + 1)) + 1 := by omega
      have hpos_f : 0 < j.factorial * (m2 + 1 - (j + 1)).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      apply Nat.eq_of_mul_eq_mul_right hpos_f
      calc Nat.choose (m2 + 1) (j + 1) * (j + 1) * (j.factorial * (m2 + 1 - (j + 1)).factorial)
          = Nat.choose (m2 + 1) (j + 1) * ((j + 1) * j.factorial) * (m2 + 1 - (j + 1)).factorial := by
            ring
        _ = (m2 + 1).factorial := by rw [← Nat.factorial_succ]; exact ha
        _ = Nat.choose (m2 + 1) j * j.factorial * (m2 + 1 - j).factorial := hb.symm
        _ = Nat.choose (m2 + 1) j * j.factorial * ((m2 + 1 - j) * (m2 + 1 - (j + 1)).factorial) := by
            rw [hsub, Nat.factorial_succ]
        _ = Nat.choose (m2 + 1) j * (m2 + 1 - j) * (j.factorial * (m2 + 1 - (j + 1)).factorial) := by
            ring
    have hchZ : (Nat.choose (m2 + 1) (j + 1) : ℤ) * ((j : ℤ) + 1)
        = (Nat.choose (m2 + 1) j : ℤ) * ((m2 + 1 - j : ℕ) : ℤ) := by exact_mod_cast hch
    have hrhs : ((2 : ℤ) ^ j * (j.factorial : ℤ) * (Nat.choose (m2 + 1) j : ℤ))
          * (2 * ((m2 + 1 - j : ℕ) : ℤ))
        = (2 : ℤ) ^ (j + 1) * (((j + 1).factorial : ℕ) : ℤ) * (Nat.choose (m2 + 1) (j + 1) : ℤ) := by
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      linear_combination (2 : ℤ) ^ j * 2 * (j.factorial : ℤ) * (-hchZ)
    linarith

/-- All-positive Pfaff upper bound: `Q1Int ≤ C(m2, 2) * a^m2 * (a/(a-1)) * C(m1+m2, m1)`. -/
theorem Q1Int_upper_bound {a : ℕ} (ha : 2 ≤ a) (m1 m2 : ℕ) :
    (Q1Int a m1 m2 : ℝ)
      ≤ (Cm2 m2 : ℝ) * (a : ℝ) ^ m2 * ((a : ℝ) / ((a : ℝ) - 1))
        * (Nat.choose (m1 + m2) m1 : ℝ) := by
  have ha1_pos : (0 : ℝ) < (a : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  -- Step 1: Bound each Pfaff term in ℤ via oddProd ≤ 2^j * j! * C(m2 + 1, j).
  have hsum_le : Q1Int a m1 m2
      ≤ (Cm2 m2 : ℤ) * (Nat.choose (m1 + m2) m1 : ℤ)
        * ∑ k ∈ Finset.range (m2 + 1),
            (Nat.choose (m2 + 1) (k + 1) : ℤ) * ((a : ℤ) - 1) ^ k := by
    unfold Q1Int
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hk_le : k ≤ m2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    set j := m2 - k
    have hj_le : j ≤ m2 := by omega
    have hch_symm : Nat.choose (m2 + 1) j = Nat.choose (m2 + 1) (k + 1) := by
      rw [show j = (m2 + 1) - (k + 1) by omega]
      exact Nat.choose_symm (by omega)
    have hU_le : (2 : ℤ) ^ (k + (v2Fact m2 - v2Fact j)) * Ucoeff (m2 + 1) j
        ≤ (Cm2 m2 : ℤ) * (Nat.choose (m2 + 1) (k + 1) : ℤ) := by
      have hof_pos : (0 : ℤ) < (oddFact j : ℤ) := by exact_mod_cast oddFact_pos j
      have hprod := oddProd_le_two_pow_fact_choose m2 j hj_le
      rw [← oddFact_mul_Ucoeff, ← two_pow_v2Fact_mul_oddFact j, hch_symm] at hprod
      have hv_le : v2Fact j ≤ v2Fact m2 := v2Fact_mono hj_le
      have hpow_eq : (2 : ℤ) ^ (k + (v2Fact m2 - v2Fact j)) * ((2 : ℤ) ^ j * (2 : ℤ) ^ v2Fact j)
          = (Cm2 m2 : ℤ) := by
        unfold Cm2; push_cast
        rw [← pow_add, ← pow_add]; congr 1; omega
      have h1 : (oddFact j : ℤ) * ((2 : ℤ) ^ (k + (v2Fact m2 - v2Fact j)) * Ucoeff (m2 + 1) j)
          ≤ (oddFact j : ℤ) * ((Cm2 m2 : ℤ) * (Nat.choose (m2 + 1) (k + 1) : ℤ)) := by
        have hmul := mul_le_mul_of_nonneg_left hprod
          (pow_nonneg (by omega : (0 : ℤ) ≤ 2) (k + (v2Fact m2 - v2Fact j)))
        push_cast at hmul
        calc (oddFact j : ℤ) * ((2 : ℤ) ^ (k + (v2Fact m2 - v2Fact j)) * Ucoeff (m2 + 1) j)
            = (2 : ℤ) ^ (k + (v2Fact m2 - v2Fact j)) * ((oddFact j : ℤ) * Ucoeff (m2 + 1) j) := by ring
          _ ≤ (2 : ℤ) ^ (k + (v2Fact m2 - v2Fact j)) *
              ((2 : ℤ) ^ j * ((2 : ℤ) ^ v2Fact j * (oddFact j : ℤ)) * (Nat.choose (m2 + 1) (k + 1) : ℤ)) := hmul
          _ = (oddFact j : ℤ) *
              (((2 : ℤ) ^ (k + (v2Fact m2 - v2Fact j)) * ((2 : ℤ) ^ j * (2 : ℤ) ^ v2Fact j))
                * (Nat.choose (m2 + 1) (k + 1) : ℤ)) := by ring
          _ = (oddFact j : ℤ) * ((Cm2 m2 : ℤ) * (Nat.choose (m2 + 1) (k + 1) : ℤ)) := by rw [hpow_eq]
      exact le_of_mul_le_mul_left h1 hof_pos
    have hch_mono : (Nat.choose (m1 + k) m1 : ℤ) ≤ (Nat.choose (m1 + m2) m1 : ℤ) := by
      exact_mod_cast Nat.choose_le_choose m1 (by omega : m1 + k ≤ m1 + m2)
    have hterm1 : (2 : ℤ) ^ (k + (v2Fact m2 - v2Fact j)) * Ucoeff (m2 + 1) j
        * (Nat.choose (m1 + k) m1 : ℤ)
        ≤ (Cm2 m2 : ℤ) * (Nat.choose (m2 + 1) (k + 1) : ℤ) * (Nat.choose (m1 + m2) m1 : ℤ) :=
      mul_le_mul hU_le hch_mono (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have ha_nn : (0 : ℤ) ≤ ((a : ℤ) - 1) ^ k := pow_nonneg (by omega) k
    calc (2 : ℤ) ^ (k + (v2Fact m2 - v2Fact j)) * (Nat.choose (m1 + k) m1 : ℤ)
          * Ucoeff (m2 + 1) j * ((a : ℤ) - 1) ^ k
        = ((2 : ℤ) ^ (k + (v2Fact m2 - v2Fact j)) * Ucoeff (m2 + 1) j
            * (Nat.choose (m1 + k) m1 : ℤ)) * ((a : ℤ) - 1) ^ k := by ring
      _ ≤ ((Cm2 m2 : ℤ) * (Nat.choose (m2 + 1) (k + 1) : ℤ) * (Nat.choose (m1 + m2) m1 : ℤ))
            * ((a : ℤ) - 1) ^ k := mul_le_mul_of_nonneg_right hterm1 ha_nn
      _ = (Cm2 m2 : ℤ) * (Nat.choose (m1 + m2) m1 : ℤ)
            * ((Nat.choose (m2 + 1) (k + 1) : ℤ) * ((a : ℤ) - 1) ^ k) := by ring
  -- Step 2: Binomial theorem gives (a - 1) * ∑ C(m2+1, k+1) (a-1)^k ≤ a^(m2+1).
  have hbinom : ((a : ℤ) - 1) * (∑ k ∈ Finset.range (m2 + 1),
        (Nat.choose (m2 + 1) (k + 1) : ℤ) * ((a : ℤ) - 1) ^ k) ≤ (a : ℤ) ^ (m2 + 1) := by
    have hadd := add_pow ((a : ℤ) - 1) 1 (m2 + 1)
    have hsimp : ((a : ℤ) - 1) + 1 = (a : ℤ) := by ring
    rw [hsimp, Finset.sum_range_succ'] at hadd
    simp only [one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, pow_zero] at hadd
    have hmul : ((a : ℤ) - 1) * (∑ k ∈ Finset.range (m2 + 1),
          (Nat.choose (m2 + 1) (k + 1) : ℤ) * ((a : ℤ) - 1) ^ k)
        = ∑ k ∈ Finset.range (m2 + 1),
          ((a : ℤ) - 1) ^ (k + 1) * (Nat.choose (m2 + 1) (k + 1) : ℤ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_succ]; ring
    linarith
  have hQ_mul : ((a : ℤ) - 1) * Q1Int a m1 m2
      ≤ (Cm2 m2 : ℤ) * (Nat.choose (m1 + m2) m1 : ℤ) * (a : ℤ) ^ (m2 + 1) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_le (by omega : (0 : ℤ) ≤ (a : ℤ) - 1)
    have h2 := mul_le_mul_of_nonneg_left hbinom
      (mul_nonneg (Nat.cast_nonneg (Cm2 m2)) (Nat.cast_nonneg (Nat.choose (m1 + m2) m1)))
    linarith
  have hQ_mulR : ((a : ℝ) - 1) * (Q1Int a m1 m2 : ℝ)
      ≤ (Cm2 m2 : ℝ) * (Nat.choose (m1 + m2) m1 : ℝ) * (a : ℝ) ^ (m2 + 1) := by
    exact_mod_cast hQ_mul
  rw [show (Cm2 m2 : ℝ) * (a : ℝ) ^ m2 * ((a : ℝ) / ((a : ℝ) - 1)) * (Nat.choose (m1 + m2) m1 : ℝ)
      = ((Cm2 m2 : ℝ) * (Nat.choose (m1 + m2) m1 : ℝ) * (a : ℝ) ^ (m2 + 1)) / ((a : ℝ) - 1) by
    rw [pow_succ]; ring]
  exact (le_div_iff₀ ha1_pos).mpr (by linarith)

/-! ## 4. Exact IBP Master Theorem & Integral Remainder Identity -/

/-- Rising factorial `(α)_n = α (α + 1) ... (α + n - 1)`. -/
def rising (α : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => rising α n * (α + (n : ℝ))

theorem rising_zero (α : ℝ) : rising α 0 = 1 := rfl

theorem rising_succ_left (α : ℝ) : ∀ n : ℕ, rising α (n + 1) = α * rising (α + 1) n
  | 0 => by simp [rising]
  | n + 1 => by
    rw [rising, rising_succ_left α n, rising]
    push_cast; ring

theorem rising_pos {α : ℝ} (hα : 0 < α) : ∀ n : ℕ, 0 < rising α n
  | 0 => by norm_num [rising]
  | n + 1 => mul_pos (rising_pos hα n) (by positivity)

/-- Half-integer `M + 1/2`, never an integer so `rising (halfInt M) n ≠ 0` always. -/
noncomputable def halfInt (M : ℤ) : ℝ := ((2 * M + 1 : ℤ) : ℝ) / 2

theorem halfInt_add_one (M : ℤ) : halfInt M + 1 = halfInt (M + 1) := by
  unfold halfInt; push_cast; ring

theorem halfInt_add_nat_ne_zero (M : ℤ) (k : ℕ) : halfInt M + (k : ℝ) ≠ 0 := by
  unfold halfInt
  intro h
  have h2 : ((2 * M + 1 + 2 * (k : ℤ) : ℤ) : ℝ) = 0 := by
    push_cast at h ⊢; linarith
  have hZ : 2 * M + 1 + 2 * (k : ℤ) = 0 := by exact_mod_cast h2
  omega

theorem rising_halfInt_ne_zero (M : ℤ) : ∀ n : ℕ, rising (halfInt M) n ≠ 0
  | 0 => by norm_num [rising]
  | n + 1 => mul_ne_zero (rising_halfInt_ne_zero M n) (halfInt_add_nat_ne_zero M n)

theorem rising_halfInt_split (m1 : ℕ) :
    ∀ r : ℕ, rising (halfInt (-(m1 : ℤ))) (m1 + r + 1)
      = (-1 : ℝ) ^ m1 * rising (1 / 2) m1 * rising (1 / 2) (r + 1) := by
  induction m1 with
  | zero =>
    intro r
    have h0 : halfInt 0 = (1 / 2 : ℝ) := by unfold halfInt; norm_num
    simp only [Nat.cast_zero, neg_zero, h0, Nat.zero_add, pow_zero, rising, one_mul]
  | succ m1 ih =>
    intro r
    rw [show (m1 + 1) + r + 1 = (m1 + r + 1) + 1 by omega, rising_succ_left]
    have hstep : halfInt (-((m1 + 1 : ℕ) : ℤ)) + 1 = halfInt (-(m1 : ℤ)) := by
      rw [halfInt_add_one]; congr 1; push_cast; omega
    have hneg : halfInt (-((m1 + 1 : ℕ) : ℤ)) = -((1 / 2 : ℝ) + (m1 : ℝ)) := by
      unfold halfInt; push_cast; ring
    rw [hstep, ih r, hneg, pow_succ]
    simp only [rising]
    push_cast; ring

theorem rising_half_mul_oddProd (m2 : ℕ) :
    ∀ j : ℕ, j ≤ m2 →
      rising (1 / 2) (m2 + 1)
        = rising (1 / 2) (m2 - j + 1) * (oddProd (m2 + 1) j : ℝ) / (2 : ℝ) ^ j := by
  intro j
  induction j with
  | zero => intro _; simp [oddProd]
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have hsub : m2 - j + 1 = (m2 - (j + 1) + 1) + 1 := by omega
    have hris : rising (1 / 2 : ℝ) (m2 - (j + 1) + 1 + 1)
        = rising (1 / 2) (m2 - (j + 1) + 1) * (1 / 2 + ((m2 - (j + 1) + 1 : ℕ) : ℝ)) := rfl
    rw [hsub, hris] at h1
    have hfac : ((1 / 2 : ℝ) + ((m2 - (j + 1) + 1 : ℕ) : ℝ))
        = (2 * ((m2 + 1 : ℕ) : ℝ) - 1 - 2 * (j : ℝ)) / 2 := by
      push_cast [Nat.cast_sub (by omega : j + 1 ≤ m2)]
      ring
    rw [hfac] at h1
    rw [h1, oddProd_succ, pow_succ]
    push_cast; ring

/-- `t = 0` boundary sum of `I(p, q, α, z)`. -/
noncomputable def ibpA (p q : ℕ) (α z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (p + 1),
    (-1 : ℝ) ^ j * (Nat.choose p j : ℝ) * ((q + j).factorial : ℝ)
    / (z ^ (q + j + 1) * rising (α + 1) (q + j + 1))

/-- `t = 1` boundary sum of `I(p, q, α, z)`. -/
noncomputable def ibpB (p q : ℕ) (α z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (q + 1),
    (Nat.choose q k : ℝ) * ((p + k).factorial : ℝ) * (1 - z) ^ (α + (p + k + 1 : ℝ))
    / (z ^ (p + k + 1) * rising (α + 1) (p + k + 1))

private theorem hasDerivAt_one_sub_mul_rpow {z t α : ℝ} (hu : 0 < 1 - z * t) :
    HasDerivAt (fun x : ℝ => (1 - z * x) ^ (α + 1))
      ((α + 1) * (1 - z * t) ^ α * (-z)) t := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - z * x) (-z) t := by
    have h := ((hasDerivAt_id t).const_mul z).const_sub (1 : ℝ)
    simpa using h
  have h2 := (Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl hu.ne')).comp t h1
  have h2' : HasDerivAt (fun x : ℝ => (1 - z * x) ^ (α + 1))
      ((α + 1) * (1 - z * t) ^ (α + 1 - 1) * (-z)) t := h2
  rwa [add_sub_cancel_right] at h2'

private theorem continuousOn_integrand {z α : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (p q : ℕ) :
    ContinuousOn (fun t : ℝ => t ^ q * (1 - t) ^ p * (1 - z * t) ^ α) (Set.uIcc 0 1) := by
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have h1 : ContinuousOn (fun t : ℝ => t ^ q * (1 - t) ^ p) (Set.Icc 0 1) :=
    ((continuous_pow q).mul ((continuous_const.sub continuous_id).pow p)).continuousOn
  have h2 : ContinuousOn (fun t : ℝ => (1 - z * t) ^ α) (Set.Icc 0 1) := by
    refine ContinuousOn.rpow_const ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn) ?_
    intro t ht
    left
    have : z * t ≤ z := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hz0.le
    linarith
  exact h1.mul h2

private theorem choose_succ_mul_fact (n k : ℕ) :
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  rw [mul_comm]
  exact (Nat.add_one_mul_choose_eq n k).symm

private theorem ibpA_zero_succ (q : ℕ) {α z : ℝ} (hz : z ≠ 0) (hα : α + 1 ≠ 0) :
    ibpA 0 (q + 1) α z = ((q + 1 : ℝ) / (z * (α + 1))) * ibpA 0 q (α + 1) z := by
  unfold ibpA
  simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, Nat.choose_self, Nat.cast_one, one_mul,
    Nat.add_zero]
  rw [Nat.factorial_succ, pow_succ, rising_succ_left (α + 1) (q + 1)]
  push_cast; field_simp

private theorem ibpB_zero_succ (q : ℕ) {α z : ℝ} (hz : z ≠ 0) (hα : α + 1 ≠ 0) :
    ibpB 0 (q + 1) α z
      = (1 - z) ^ (α + 1) / (z * (α + 1))
        + ((q + 1 : ℝ) / (z * (α + 1))) * ibpB 0 q (α + 1) z := by
  unfold ibpB
  rw [Finset.sum_range_succ', Finset.mul_sum]
  rw [add_comm]
  congr 1
  · simp only [Nat.choose_zero_right, Nat.cast_one, Nat.zero_add, Nat.factorial_zero, one_mul,
      pow_one, rising, Nat.cast_zero, add_zero, zero_add]
  · apply Finset.sum_congr rfl
    intro k _
    have hch : ((k + 1 : ℕ) : ℝ) * (Nat.choose (q + 1) (k + 1) : ℝ)
        = ((q + 1 : ℕ) : ℝ) * (Nat.choose q k : ℝ) := by
      exact_mod_cast choose_succ_mul_fact q k
    have hfac : ((0 + (k + 1)).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * ((0 + k).factorial : ℝ) := by
      simp only [Nat.zero_add, Nat.factorial_succ]; push_cast; ring
    have hexp : α + (((0 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) + 1)
        = (α + 1) + (((0 : ℕ) : ℝ) + (k : ℝ) + 1) := by
      push_cast; ring
    rw [hfac, hexp, show 0 + (k + 1) + 1 = (0 + k + 1) + 1 by omega,
        pow_succ, rising_succ_left (α + 1) (0 + k + 1)]
    have hnum : (Nat.choose (q + 1) (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) * ((0 + k).factorial : ℝ))
        = ((q + 1 : ℕ) : ℝ) * (Nat.choose q k : ℝ) * ((0 + k).factorial : ℝ) := by
      linear_combination ((0 + k).factorial : ℝ) * hch
    rw [hnum]
    push_cast; field_simp

private theorem ibpA_succ_zero (p : ℕ) {α z : ℝ} (hz : z ≠ 0) (hα : α + 1 ≠ 0) :
    ibpA (p + 1) 0 α z
      = 1 / (z * (α + 1)) - ((p + 1 : ℝ) / (z * (α + 1))) * ibpA p 0 (α + 1) z := by
  unfold ibpA
  rw [Finset.sum_range_succ', Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm]
  congr 1
  · simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.zero_add, Nat.factorial_zero,
      one_mul, pow_one, rising, Nat.cast_zero, add_zero]
  · apply Finset.sum_congr rfl
    intro j _
    have hch : ((j + 1 : ℕ) : ℝ) * (Nat.choose (p + 1) (j + 1) : ℝ)
        = ((p + 1 : ℕ) : ℝ) * (Nat.choose p j : ℝ) := by
      exact_mod_cast choose_succ_mul_fact p j
    have hfac : ((0 + (j + 1)).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * ((0 + j).factorial : ℝ) := by
      simp only [Nat.zero_add, Nat.factorial_succ]; push_cast; ring
    rw [hfac, show 0 + (j + 1) + 1 = (0 + j + 1) + 1 by omega,
        pow_succ (-1 : ℝ) j, pow_succ z _, rising_succ_left (α + 1) (0 + j + 1)]
    have hnum : (Nat.choose (p + 1) (j + 1) : ℝ) * (((j + 1 : ℕ) : ℝ) * ((0 + j).factorial : ℝ))
        = ((p + 1 : ℕ) : ℝ) * (Nat.choose p j : ℝ) * ((0 + j).factorial : ℝ) := by
      linear_combination ((0 + j).factorial : ℝ) * hch
    calc (-1 : ℝ) ^ j * (-1) * (Nat.choose (p + 1) (j + 1) : ℝ)
          * (((j + 1 : ℕ) : ℝ) * ((0 + j).factorial : ℝ))
          / (z ^ (0 + j + 1) * z * ((α + 1) * rising (α + 1 + 1) (0 + j + 1)))
        = (-1 : ℝ) ^ j * (-1) * ((Nat.choose (p + 1) (j + 1) : ℝ)
          * (((j + 1 : ℕ) : ℝ) * ((0 + j).factorial : ℝ)))
          / (z ^ (0 + j + 1) * z * ((α + 1) * rising (α + 1 + 1) (0 + j + 1))) := by ring
      _ = (-1 : ℝ) ^ j * (-1) * (((p + 1 : ℕ) : ℝ) * (Nat.choose p j : ℝ) * ((0 + j).factorial : ℝ))
          / (z ^ (0 + j + 1) * z * ((α + 1) * rising (α + 1 + 1) (0 + j + 1))) := by rw [hnum]
      _ = -(((p + 1 : ℝ) / (z * (α + 1)))
          * ((-1 : ℝ) ^ j * (Nat.choose p j : ℝ) * ((0 + j).factorial : ℝ)
            / (z ^ (0 + j + 1) * rising (α + 1 + 1) (0 + j + 1)))) := by push_cast; field_simp

private theorem ibpB_succ_zero (p : ℕ) {α z : ℝ} (hz : z ≠ 0) (hα : α + 1 ≠ 0) :
    ibpB (p + 1) 0 α z = ((p + 1 : ℝ) / (z * (α + 1))) * ibpB p 0 (α + 1) z := by
  unfold ibpB
  simp only [Nat.zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_mul, Nat.add_zero]
  have hexp : α + (((p + 1 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) + 1)
      = (α + 1) + ((p : ℝ) + ((0 : ℕ) : ℝ) + 1) := by
    push_cast; ring
  rw [Nat.factorial_succ, hexp, pow_succ z _, rising_succ_left (α + 1) (p + 1)]
  push_cast; field_simp

private theorem ibpA_succ_succ (p q : ℕ) {α z : ℝ} (hz : z ≠ 0) (hα : α + 1 ≠ 0) :
    ibpA (p + 1) (q + 1) α z
      = ((q + 1 : ℝ) / (z * (α + 1))) * ibpA (p + 1) q (α + 1) z
        - ((p + 1 : ℝ) / (z * (α + 1))) * ibpA p (q + 1) (α + 1) z := by
  have h0 : (-1 : ℝ) ^ 0 * (Nat.choose (p + 1) 0 : ℝ) * ((q + 1 + 0).factorial : ℝ)
      / (z ^ (q + 1 + 0 + 1) * rising (α + 1) (q + 1 + 0 + 1))
      = ((q + 1 : ℝ) / (z * (α + 1))) *
        ((-1 : ℝ) ^ 0 * (Nat.choose (p + 1) 0 : ℝ) * ((q + 0).factorial : ℝ)
        / (z ^ (q + 0 + 1) * rising (α + 1 + 1) (q + 0 + 1))) := by
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.add_zero]
    rw [Nat.factorial_succ, pow_succ z _, rising_succ_left (α + 1) (q + 1)]
    push_cast; field_simp
  have hrest : (∑ j ∈ Finset.range (p + 1),
        (-1 : ℝ) ^ (j + 1) * (Nat.choose (p + 1) (j + 1) : ℝ) * ((q + 1 + (j + 1)).factorial : ℝ)
        / (z ^ (q + 1 + (j + 1) + 1) * rising (α + 1) (q + 1 + (j + 1) + 1)))
      = (∑ j ∈ Finset.range (p + 1), ((q + 1 : ℝ) / (z * (α + 1))) *
          ((-1 : ℝ) ^ (j + 1) * (Nat.choose (p + 1) (j + 1) : ℝ) * ((q + (j + 1)).factorial : ℝ)
          / (z ^ (q + (j + 1) + 1) * rising (α + 1 + 1) (q + (j + 1) + 1))))
        - (∑ j ∈ Finset.range (p + 1), ((p + 1 : ℝ) / (z * (α + 1))) *
          ((-1 : ℝ) ^ j * (Nat.choose p j : ℝ) * ((q + 1 + j).factorial : ℝ)
          / (z ^ (q + 1 + j + 1) * rising (α + 1 + 1) (q + 1 + j + 1)))) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hch : ((j + 1 : ℕ) : ℝ) * (Nat.choose (p + 1) (j + 1) : ℝ)
        = ((p + 1 : ℕ) : ℝ) * (Nat.choose p j : ℝ) := by
      exact_mod_cast choose_succ_mul_fact p j
    have heq_idx : q + 1 + j = q + (j + 1) := by omega
    rw [show q + 1 + (j + 1) = (q + (j + 1)) + 1 by omega,
        Nat.factorial_succ, pow_succ z _, rising_succ_left (α + 1) (q + (j + 1) + 1),
        heq_idx, pow_succ (-1 : ℝ) j]
    push_cast
    have hnum : (Nat.choose (p + 1) (j + 1) : ℝ) * (((q : ℝ) + ((j : ℝ) + 1) + 1) * ((q + (j + 1)).factorial : ℝ))
        = ((q : ℝ) + 1) * (Nat.choose (p + 1) (j + 1) : ℝ) * ((q + (j + 1)).factorial : ℝ)
          + ((p : ℝ) + 1) * (Nat.choose p j : ℝ) * ((q + (j + 1)).factorial : ℝ) := by
      have hch' : ((j : ℝ) + 1) * (Nat.choose (p + 1) (j + 1) : ℝ)
          = ((p : ℝ) + 1) * (Nat.choose p j : ℝ) := by exact_mod_cast hch
      linear_combination ((q + (j + 1)).factorial : ℝ) * hch'
    calc (-1 : ℝ) ^ j * (-1) * (Nat.choose (p + 1) (j + 1) : ℝ)
          * (((q : ℝ) + ((j : ℝ) + 1) + 1) * ((q + (j + 1)).factorial : ℝ))
          / (z ^ (q + (j + 1) + 1) * z * ((α + 1) * rising (α + 1 + 1) (q + (j + 1) + 1)))
        = (-1 : ℝ) ^ j * (-1) * ((Nat.choose (p + 1) (j + 1) : ℝ)
          * (((q : ℝ) + ((j : ℝ) + 1) + 1) * ((q + (j + 1)).factorial : ℝ)))
          / (z ^ (q + (j + 1) + 1) * z * ((α + 1) * rising (α + 1 + 1) (q + (j + 1) + 1))) := by ring
      _ = (-1 : ℝ) ^ j * (-1) * (((q : ℝ) + 1) * (Nat.choose (p + 1) (j + 1) : ℝ) * ((q + (j + 1)).factorial : ℝ)
          + ((p : ℝ) + 1) * (Nat.choose p j : ℝ) * ((q + (j + 1)).factorial : ℝ))
          / (z ^ (q + (j + 1) + 1) * z * ((α + 1) * rising (α + 1 + 1) (q + (j + 1) + 1))) := by rw [hnum]
      _ = ((q : ℝ) + 1) / (z * (α + 1)) *
            ((-1 : ℝ) ^ j * (-1) * (Nat.choose (p + 1) (j + 1) : ℝ) * ((q + (j + 1)).factorial : ℝ)
            / (z ^ (q + (j + 1) + 1) * rising (α + 1 + 1) (q + (j + 1) + 1)))
          - ((p : ℝ) + 1) / (z * (α + 1)) *
            ((-1 : ℝ) ^ j * (Nat.choose p j : ℝ) * ((q + (j + 1)).factorial : ℝ)
            / (z ^ (q + (j + 1) + 1) * rising (α + 1 + 1) (q + (j + 1) + 1))) := by
            field_simp; ring
  have hL : ibpA (p + 1) (q + 1) α z
      = (-1 : ℝ) ^ 0 * (Nat.choose (p + 1) 0 : ℝ) * ((q + 1 + 0).factorial : ℝ)
          / (z ^ (q + 1 + 0 + 1) * rising (α + 1) (q + 1 + 0 + 1))
        + ∑ j ∈ Finset.range (p + 1),
            (-1 : ℝ) ^ (j + 1) * (Nat.choose (p + 1) (j + 1) : ℝ)
              * ((q + 1 + (j + 1)).factorial : ℝ)
            / (z ^ (q + 1 + (j + 1) + 1) * rising (α + 1) (q + 1 + (j + 1) + 1)) := by
    unfold ibpA
    rw [Finset.sum_range_succ' _ (p + 1)]
    ring
  have hRq : ibpA (p + 1) q (α + 1) z
      = (-1 : ℝ) ^ 0 * (Nat.choose (p + 1) 0 : ℝ) * ((q + 0).factorial : ℝ)
          / (z ^ (q + 0 + 1) * rising (α + 1 + 1) (q + 0 + 1))
        + ∑ j ∈ Finset.range (p + 1),
            (-1 : ℝ) ^ (j + 1) * (Nat.choose (p + 1) (j + 1) : ℝ)
              * ((q + (j + 1)).factorial : ℝ)
            / (z ^ (q + (j + 1) + 1) * rising (α + 1 + 1) (q + (j + 1) + 1)) := by
    unfold ibpA
    rw [Finset.sum_range_succ' _ (p + 1)]
    ring
  have hRp : ibpA p (q + 1) (α + 1) z
      = ∑ j ∈ Finset.range (p + 1),
          (-1 : ℝ) ^ j * (Nat.choose p j : ℝ) * ((q + 1 + j).factorial : ℝ)
          / (z ^ (q + 1 + j + 1) * rising (α + 1 + 1) (q + 1 + j + 1)) := rfl
  rw [hL, hRq, hRp, mul_add (((q : ℝ) + 1) / (z * (α + 1))), Finset.mul_sum, Finset.mul_sum]
  linear_combination h0 + hrest

private theorem ibpB_succ_succ (p q : ℕ) {α z : ℝ} (hz : z ≠ 0) (hα : α + 1 ≠ 0) :
    ibpB (p + 1) (q + 1) α z
      = ((q + 1 : ℝ) / (z * (α + 1))) * ibpB (p + 1) q (α + 1) z
        + ((p + 1 : ℝ) / (z * (α + 1))) * ibpB p (q + 1) (α + 1) z := by
  have h0 : (Nat.choose (q + 1) 0 : ℝ) * ((p + 1 + 0).factorial : ℝ)
        * (1 - z) ^ (α + ((p + 1 + 0 + 1 : ℕ) : ℝ))
      / (z ^ (p + 1 + 0 + 1) * rising (α + 1) (p + 1 + 0 + 1))
      = ((p + 1 : ℝ) / (z * (α + 1))) *
        ((Nat.choose (q + 1) 0 : ℝ) * ((p + 0).factorial : ℝ)
        * (1 - z) ^ (α + 1 + ((p + 0 + 1 : ℕ) : ℝ))
        / (z ^ (p + 0 + 1) * rising (α + 1 + 1) (p + 0 + 1))) := by
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.add_zero]
    have hexp : α + ((p + 1 + 1 : ℕ) : ℝ) = α + 1 + ((p + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [Nat.factorial_succ, hexp, pow_succ z _, rising_succ_left (α + 1) (p + 1)]
    push_cast; field_simp
  have hrest : (∑ k ∈ Finset.range (q + 1),
        (Nat.choose (q + 1) (k + 1) : ℝ) * ((p + 1 + (k + 1)).factorial : ℝ)
        * (1 - z) ^ (α + ((p + 1 + (k + 1) + 1 : ℕ) : ℝ))
        / (z ^ (p + 1 + (k + 1) + 1) * rising (α + 1) (p + 1 + (k + 1) + 1)))
      = (∑ k ∈ Finset.range (q + 1), ((q + 1 : ℝ) / (z * (α + 1))) *
          ((Nat.choose q k : ℝ) * ((p + 1 + k).factorial : ℝ)
          * (1 - z) ^ (α + 1 + ((p + 1 + k + 1 : ℕ) : ℝ))
          / (z ^ (p + 1 + k + 1) * rising (α + 1 + 1) (p + 1 + k + 1))))
        + (∑ k ∈ Finset.range (q + 1), ((p + 1 : ℝ) / (z * (α + 1))) *
          ((Nat.choose (q + 1) (k + 1) : ℝ) * ((p + (k + 1)).factorial : ℝ)
          * (1 - z) ^ (α + 1 + ((p + (k + 1) + 1 : ℕ) : ℝ))
          / (z ^ (p + (k + 1) + 1) * rising (α + 1 + 1) (p + (k + 1) + 1)))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hch : ((k + 1 : ℕ) : ℝ) * (Nat.choose (q + 1) (k + 1) : ℝ)
        = ((q + 1 : ℕ) : ℝ) * (Nat.choose q k : ℝ) := by
      exact_mod_cast choose_succ_mul_fact q k
    have heq_idx : p + 1 + k = p + (k + 1) := by omega
    have hexp : α + ((p + 1 + (k + 1) + 1 : ℕ) : ℝ) = α + 1 + ((p + (k + 1) + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp, heq_idx, show p + 1 + (k + 1) = (p + (k + 1)) + 1 by omega,
        Nat.factorial_succ, pow_succ z _, rising_succ_left (α + 1) (p + (k + 1) + 1)]
    push_cast
    have hnum : (Nat.choose (q + 1) (k + 1) : ℝ) * (((p : ℝ) + ((k : ℝ) + 1) + 1) * ((p + (k + 1)).factorial : ℝ))
        = ((q : ℝ) + 1) * (Nat.choose q k : ℝ) * ((p + (k + 1)).factorial : ℝ)
          + ((p : ℝ) + 1) * (Nat.choose (q + 1) (k + 1) : ℝ) * ((p + (k + 1)).factorial : ℝ) := by
      have hch' : ((k : ℝ) + 1) * (Nat.choose (q + 1) (k + 1) : ℝ)
          = ((q : ℝ) + 1) * (Nat.choose q k : ℝ) := by exact_mod_cast hch
      linear_combination ((p + (k + 1)).factorial : ℝ) * hch'
    set E := (1 - z) ^ (α + 1 + ((p : ℝ) + ((k : ℝ) + 1) + 1))
    calc (Nat.choose (q + 1) (k + 1) : ℝ)
          * (((p : ℝ) + ((k : ℝ) + 1) + 1) * ((p + (k + 1)).factorial : ℝ)) * E
          / (z ^ (p + (k + 1) + 1) * z * ((α + 1) * rising (α + 1 + 1) (p + (k + 1) + 1)))
        = (((q : ℝ) + 1) * (Nat.choose q k : ℝ) * ((p + (k + 1)).factorial : ℝ)
          + ((p : ℝ) + 1) * (Nat.choose (q + 1) (k + 1) : ℝ) * ((p + (k + 1)).factorial : ℝ)) * E
          / (z ^ (p + (k + 1) + 1) * z * ((α + 1) * rising (α + 1 + 1) (p + (k + 1) + 1))) := by
            rw [hnum]
      _ = ((q : ℝ) + 1) / (z * (α + 1)) *
            ((Nat.choose q k : ℝ) * ((p + (k + 1)).factorial : ℝ) * E
            / (z ^ (p + (k + 1) + 1) * rising (α + 1 + 1) (p + (k + 1) + 1)))
          + ((p : ℝ) + 1) / (z * (α + 1)) *
            ((Nat.choose (q + 1) (k + 1) : ℝ) * ((p + (k + 1)).factorial : ℝ) * E
            / (z ^ (p + (k + 1) + 1) * rising (α + 1 + 1) (p + (k + 1) + 1))) := by field_simp
  have hL : ibpB (p + 1) (q + 1) α z
      = (Nat.choose (q + 1) 0 : ℝ) * ((p + 1 + 0).factorial : ℝ)
          * (1 - z) ^ (α + (((p + 1 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) + 1))
          / (z ^ (p + 1 + 0 + 1) * rising (α + 1) (p + 1 + 0 + 1))
        + ∑ k ∈ Finset.range (q + 1),
            (Nat.choose (q + 1) (k + 1) : ℝ) * ((p + 1 + (k + 1)).factorial : ℝ)
              * (1 - z) ^ (α + (((p + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) + 1))
            / (z ^ (p + 1 + (k + 1) + 1) * rising (α + 1) (p + 1 + (k + 1) + 1)) := by
    unfold ibpB
    rw [Finset.sum_range_succ' _ (q + 1)]
    push_cast; ring
  have hRq : ibpB (p + 1) q (α + 1) z
      = ∑ k ∈ Finset.range (q + 1),
          (Nat.choose q k : ℝ) * ((p + 1 + k).factorial : ℝ)
            * (1 - z) ^ (α + 1 + (((p + 1 : ℕ) : ℝ) + (k : ℝ) + 1))
          / (z ^ (p + 1 + k + 1) * rising (α + 1 + 1) (p + 1 + k + 1)) := rfl
  have hRp : ibpB p (q + 1) (α + 1) z
      = (Nat.choose (q + 1) 0 : ℝ) * ((p + 0).factorial : ℝ)
          * (1 - z) ^ (α + 1 + ((p : ℝ) + ((0 : ℕ) : ℝ) + 1))
          / (z ^ (p + 0 + 1) * rising (α + 1 + 1) (p + 0 + 1))
        + ∑ k ∈ Finset.range (q + 1),
            (Nat.choose (q + 1) (k + 1) : ℝ) * ((p + (k + 1)).factorial : ℝ)
              * (1 - z) ^ (α + 1 + ((p : ℝ) + ((k + 1 : ℕ) : ℝ) + 1))
            / (z ^ (p + (k + 1) + 1) * rising (α + 1 + 1) (p + (k + 1) + 1)) := by
    unfold ibpB
    rw [Finset.sum_range_succ' _ (q + 1)]
    push_cast; ring
  rw [hL, hRq, hRp, mul_add (((p : ℝ) + 1) / (z * (α + 1))), Finset.mul_sum, Finset.mul_sum]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at h0 hrest ⊢
  linear_combination h0 + hrest

/-- Master IBP Closed-Form Theorem for all `p, q : ℕ`, half-integer `α = halfInt M`, `0 < z < 1`. -/
theorem integral_ibp_closed {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    ∀ n p q : ℕ, p + q = n → ∀ M : ℤ,
      ∫ t in (0 : ℝ)..1, t ^ q * (1 - t) ^ p * (1 - z * t) ^ (halfInt M)
        = ibpA p q (halfInt M) z - (-1 : ℝ) ^ p * ibpB p q (halfInt M) z := by
  intro n
  induction n with
  | zero =>
    intro p q hpq M
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp; subst hq
    have hα : halfInt M + 1 ≠ 0 := by
      rw [halfInt_add_one]; exact halfInt_add_nat_ne_zero (M + 1) 0 |> (by simpa using ·)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1)
      (f := fun t => (1 - z * t) ^ (halfInt M + 1))
      (f' := fun t => (halfInt M + 1) * (1 - z * t) ^ (halfInt M) * (-z))
      (fun t ht => by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        have hu : 0 < 1 - z * t := by
          have : z * t ≤ z := by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hz0.le
          linarith
        exact hasDerivAt_one_sub_mul_rpow hu)
      (by
        have hc := continuousOn_integrand hz0 hz1 0 0 (α := halfInt M)
        have hc' : ContinuousOn (fun t : ℝ => (halfInt M + 1) * (1 - z * t) ^ halfInt M * (-z))
            (Set.uIcc 0 1) := by
          have h0 : ContinuousOn (fun t : ℝ => (1 - z * t) ^ halfInt M) (Set.uIcc 0 1) := by
            simpa only [pow_zero, one_mul] using hc
          exact (continuousOn_const.mul h0).mul continuousOn_const
        exact hc'.intervalIntegrable)
    have hmul : ∫ t in (0 : ℝ)..1, (halfInt M + 1) * (1 - z * t) ^ halfInt M * (-z)
        = (-(z * (halfInt M + 1))) * ∫ t in (0 : ℝ)..1, (1 - z * t) ^ halfInt M := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext t; ring
    rw [hmul] at hftc
    simp only [mul_one, mul_zero, sub_zero, Real.one_rpow] at hftc
    have hI : ∫ t in (0 : ℝ)..1, (1 - z * t) ^ halfInt M
        = (1 - (1 - z) ^ (halfInt M + 1)) / (z * (halfInt M + 1)) := by
      have hne : z * (halfInt M + 1) ≠ 0 := mul_ne_zero hz0.ne' hα
      apply eq_div_of_mul_eq hne
      linarith
    have hA0 : ibpA 0 0 (halfInt M) z = 1 / (z * (halfInt M + 1)) := by
      simp [ibpA, rising]
    have hB0 : ibpB 0 0 (halfInt M) z
        = (1 - z) ^ (halfInt M + 1) / (z * (halfInt M + 1)) := by
      simp [ibpB, rising]
    simp only [pow_zero, one_mul]
    rw [hI, hA0, hB0]; field_simp
  | succ n ih =>
    intro p q hpq M
    have hα : halfInt M + 1 ≠ 0 := by
      rw [halfInt_add_one]; simpa using halfInt_add_nat_ne_zero (M + 1) 0
    have hne : z * (halfInt M + 1) ≠ 0 := mul_ne_zero hz0.ne' hα
    -- Common FTC on F(t) = t^q * (1 - t)^p * (1 - z * t)^(α + 1)
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q' =>
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := (0 : ℝ)) (b := 1)
          (f := fun t => t ^ (q' + 1) * (1 - z * t) ^ (halfInt M + 1))
          (f' := fun t => ((q' + 1 : ℝ) * t ^ q') * (1 - z * t) ^ (halfInt M + 1)
              + t ^ (q' + 1) * ((halfInt M + 1) * (1 - z * t) ^ halfInt M * (-z)))
          (fun t ht => by
            rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
            have hu : 0 < 1 - z * t := by
              have : z * t ≤ z := by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hz0.le
              linarith
            have hd1 : HasDerivAt (fun x : ℝ => x ^ (q' + 1)) ((q' + 1 : ℝ) * t ^ q') t := by
              simpa using hasDerivAt_pow (q' + 1) t
            exact hd1.mul (hasDerivAt_one_sub_mul_rpow hu))
          (by
            have hc1 : ContinuousOn (fun t : ℝ => ((q' + 1 : ℝ) * t ^ q') * (1 - z * t) ^ (halfInt M + 1))
                (Set.uIcc 0 1) := by
              have h := continuousOn_integrand hz0 hz1 0 q' (α := halfInt M + 1)
              have h' : ContinuousOn (fun t : ℝ => t ^ q' * (1 - z * t) ^ (halfInt M + 1)) (Set.uIcc 0 1) := by
                simpa only [pow_zero, mul_one] using h
              refine ContinuousOn.congr ((continuousOn_const (c := ((q' : ℝ) + 1))).mul h') ?_
              intro t _
              simp only [Pi.mul_apply]; ring
            have hc2 : ContinuousOn (fun t : ℝ => t ^ (q' + 1) * ((halfInt M + 1) * (1 - z * t) ^ halfInt M * (-z)))
                (Set.uIcc 0 1) := by
              have h := continuousOn_integrand hz0 hz1 0 (q' + 1) (α := halfInt M)
              have h' : ContinuousOn (fun t : ℝ => t ^ (q' + 1) * (1 - z * t) ^ halfInt M) (Set.uIcc 0 1) := by
                simpa only [pow_zero, mul_one] using h
              have heq : (fun t : ℝ => t ^ (q' + 1) * ((halfInt M + 1) * (1 - z * t) ^ halfInt M * (-z)))
                  = (fun t : ℝ => ((halfInt M + 1) * (-z)) * (t ^ (q' + 1) * (1 - z * t) ^ halfInt M)) := by
                ext t; ring
              rw [heq]; exact continuousOn_const.mul h'
            exact (hc1.add hc2).intervalIntegrable)
        have hint1 : IntervalIntegrable (fun t : ℝ => ((q' + 1 : ℝ) * t ^ q') * (1 - z * t) ^ (halfInt M + 1))
            MeasureTheory.volume 0 1 := by
          have h := continuousOn_integrand hz0 hz1 0 q' (α := halfInt M + 1)
          have h' : ContinuousOn (fun t : ℝ => t ^ q' * (1 - z * t) ^ (halfInt M + 1)) (Set.uIcc 0 1) := by
            simpa only [pow_zero, mul_one] using h
          exact (ContinuousOn.congr ((continuousOn_const (c := ((q' : ℝ) + 1))).mul h')
            (fun t _ => by simp only [Pi.mul_apply]; ring)).intervalIntegrable
        have hint2 : IntervalIntegrable (fun t : ℝ => t ^ (q' + 1) * ((halfInt M + 1) * (1 - z * t) ^ halfInt M * (-z)))
            MeasureTheory.volume 0 1 := by
          have h := continuousOn_integrand hz0 hz1 0 (q' + 1) (α := halfInt M)
          have h' : ContinuousOn (fun t : ℝ => t ^ (q' + 1) * (1 - z * t) ^ halfInt M) (Set.uIcc 0 1) := by
            simpa only [pow_zero, mul_one] using h
          have heq : (fun t : ℝ => t ^ (q' + 1) * ((halfInt M + 1) * (1 - z * t) ^ halfInt M * (-z)))
              = (fun t : ℝ => ((halfInt M + 1) * (-z)) * (t ^ (q' + 1) * (1 - z * t) ^ halfInt M)) := by
            ext t; ring
          rw [heq]; exact (continuousOn_const.mul h').intervalIntegrable
        rw [intervalIntegral.integral_add hint1 hint2] at hftc
        have hI1 : ∫ t in (0 : ℝ)..1, ((q' + 1 : ℝ) * t ^ q') * (1 - z * t) ^ (halfInt M + 1)
            = (q' + 1 : ℝ) * ∫ t in (0 : ℝ)..1, t ^ q' * (1 - t) ^ 0 * (1 - z * t) ^ (halfInt (M + 1)) := by
          rw [← intervalIntegral.integral_const_mul]
          congr 1; ext t; rw [pow_zero, mul_one, halfInt_add_one]; ring
        have hI2 : ∫ t in (0 : ℝ)..1, t ^ (q' + 1) * ((halfInt M + 1) * (1 - z * t) ^ halfInt M * (-z))
            = (-(z * (halfInt M + 1))) * ∫ t in (0 : ℝ)..1, t ^ (q' + 1) * (1 - t) ^ 0 * (1 - z * t) ^ halfInt M := by
          rw [← intervalIntegral.integral_const_mul]
          congr 1; ext t; rw [pow_zero, mul_one]; ring
        rw [hI1, hI2] at hftc
        simp only [one_pow, one_mul, mul_one, zero_pow (Nat.succ_ne_zero q'), zero_mul, sub_zero] at hftc
        have hstep : ∫ t in (0 : ℝ)..1, t ^ (q' + 1) * (1 - t) ^ 0 * (1 - z * t) ^ halfInt M
            = -(1 - z) ^ (halfInt M + 1) / (z * (halfInt M + 1))
              + ((q' + 1 : ℝ) / (z * (halfInt M + 1)))
                * ∫ t in (0 : ℝ)..1, t ^ q' * (1 - t) ^ 0 * (1 - z * t) ^ halfInt (M + 1) := by
          apply mul_left_cancel₀ hne
          simp only [pow_zero, mul_one] at hftc ⊢
          field_simp; linarith
        rw [hstep, ih 0 q' (by omega) (M + 1), ← halfInt_add_one M,
            ibpA_zero_succ q' hz0.ne' hα, ibpB_zero_succ q' hz0.ne' hα]
        simp only [pow_zero, one_mul]; ring
    | succ p' =>
      cases q with
      | zero =>
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := (0 : ℝ)) (b := 1)
          (f := fun t => (1 - t) ^ (p' + 1) * (1 - z * t) ^ (halfInt M + 1))
          (f' := fun t => (-(p' + 1 : ℝ) * (1 - t) ^ p') * (1 - z * t) ^ (halfInt M + 1)
              + (1 - t) ^ (p' + 1) * ((halfInt M + 1) * (1 - z * t) ^ halfInt M * (-z)))
          (fun t ht => by
            rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
            have hu : 0 < 1 - z * t := by
              have : z * t ≤ z := by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hz0.le
              linarith
            have hd1 : HasDerivAt (fun x : ℝ => (1 - x) ^ (p' + 1))
                (-(p' + 1 : ℝ) * (1 - t) ^ p') t := by
              have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
                simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
              have hc := (hasDerivAt_pow (p' + 1) (1 - t)).comp t hsub
              exact hc.congr_deriv (by push_cast; ring)
            exact hd1.mul (hasDerivAt_one_sub_mul_rpow hu))
          (by
            have hc1 : ContinuousOn (fun t : ℝ => (-(p' + 1 : ℝ) * (1 - t) ^ p') * (1 - z * t) ^ (halfInt M + 1))
                (Set.uIcc 0 1) := by
              have h := continuousOn_integrand hz0 hz1 p' 0 (α := halfInt M + 1)
              have h' : ContinuousOn (fun t : ℝ => (1 - t) ^ p' * (1 - z * t) ^ (halfInt M + 1)) (Set.uIcc 0 1) := by
                simpa only [pow_zero, one_mul] using h
              refine ContinuousOn.congr ((continuousOn_const (c := (-((p' : ℝ) + 1)))).mul h') ?_
              intro t _
              simp only [Pi.mul_apply]; ring
            have hc2 : ContinuousOn (fun t : ℝ => (1 - t) ^ (p' + 1) * ((halfInt M + 1) * (1 - z * t) ^ halfInt M * (-z)))
                (Set.uIcc 0 1) := by
              have h := continuousOn_integrand hz0 hz1 (p' + 1) 0 (α := halfInt M)
              have h' : ContinuousOn (fun t : ℝ => (1 - t) ^ (p' + 1) * (1 - z * t) ^ halfInt M) (Set.uIcc 0 1) := by
                simpa only [pow_zero, one_mul] using h
              have heq : (fun t : ℝ => (1 - t) ^ (p' + 1) * ((halfInt M + 1) * (1 - z * t) ^ halfInt M * (-z)))
                  = (fun t : ℝ => ((halfInt M + 1) * (-z)) * ((1 - t) ^ (p' + 1) * (1 - z * t) ^ halfInt M)) := by
                ext t; ring
              rw [heq]; exact continuousOn_const.mul h'
            exact (hc1.add hc2).intervalIntegrable)
        have hint1 : IntervalIntegrable (fun t : ℝ => (-(p' + 1 : ℝ) * (1 - t) ^ p') * (1 - z * t) ^ (halfInt M + 1))
            MeasureTheory.volume 0 1 := by
          have h := continuousOn_integrand hz0 hz1 p' 0 (α := halfInt M + 1)
          have h' : ContinuousOn (fun t : ℝ => (1 - t) ^ p' * (1 - z * t) ^ (halfInt M + 1)) (Set.uIcc 0 1) := by
            simpa only [pow_zero, one_mul] using h
          exact (ContinuousOn.congr ((continuousOn_const (c := (-((p' : ℝ) + 1)))).mul h')
            (fun t _ => by simp only [Pi.mul_apply]; ring)).intervalIntegrable
        have hint2 : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (p' + 1) * ((halfInt M + 1) * (1 - z * t) ^ halfInt M * (-z)))
            MeasureTheory.volume 0 1 := by
          have h := continuousOn_integrand hz0 hz1 (p' + 1) 0 (α := halfInt M)
          have h' : ContinuousOn (fun t : ℝ => (1 - t) ^ (p' + 1) * (1 - z * t) ^ halfInt M) (Set.uIcc 0 1) := by
            simpa only [pow_zero, one_mul] using h
          have heq : (fun t : ℝ => (1 - t) ^ (p' + 1) * ((halfInt M + 1) * (1 - z * t) ^ halfInt M * (-z)))
              = (fun t : ℝ => ((halfInt M + 1) * (-z)) * ((1 - t) ^ (p' + 1) * (1 - z * t) ^ halfInt M)) := by
            ext t; ring
          rw [heq]; exact (continuousOn_const.mul h').intervalIntegrable
        rw [intervalIntegral.integral_add hint1 hint2] at hftc
        have hI1 : ∫ t in (0 : ℝ)..1, (-(p' + 1 : ℝ) * (1 - t) ^ p') * (1 - z * t) ^ (halfInt M + 1)
            = -(p' + 1 : ℝ) * ∫ t in (0 : ℝ)..1, t ^ 0 * (1 - t) ^ p' * (1 - z * t) ^ halfInt (M + 1) := by
          rw [← intervalIntegral.integral_const_mul]
          congr 1; ext t; rw [pow_zero, one_mul, halfInt_add_one]; ring
        have hI2 : ∫ t in (0 : ℝ)..1, (1 - t) ^ (p' + 1) * ((halfInt M + 1) * (1 - z * t) ^ halfInt M * (-z))
            = (-(z * (halfInt M + 1))) * ∫ t in (0 : ℝ)..1, t ^ 0 * (1 - t) ^ (p' + 1) * (1 - z * t) ^ halfInt M := by
          rw [← intervalIntegral.integral_const_mul]
          congr 1; ext t; rw [pow_zero, one_mul]; ring
        rw [hI1, hI2] at hftc
        simp only [sub_self, zero_pow (Nat.succ_ne_zero p'), zero_mul, sub_zero, one_pow, mul_zero,
          Real.one_rpow, one_mul, zero_sub] at hftc
        have hstep : ∫ t in (0 : ℝ)..1, t ^ 0 * (1 - t) ^ (p' + 1) * (1 - z * t) ^ halfInt M
            = 1 / (z * (halfInt M + 1))
              - ((p' + 1 : ℝ) / (z * (halfInt M + 1)))
                * ∫ t in (0 : ℝ)..1, t ^ 0 * (1 - t) ^ p' * (1 - z * t) ^ halfInt (M + 1) := by
          apply mul_left_cancel₀ hne
          simp only [pow_zero, one_mul] at hftc ⊢
          field_simp; linarith
        rw [hstep, ih p' 0 (by omega) (M + 1), ← halfInt_add_one M,
            ibpA_succ_zero p' hz0.ne' hα, ibpB_succ_zero p' hz0.ne' hα, pow_succ (-1 : ℝ) p']
        ring
      | succ q' =>
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := (0 : ℝ)) (b := 1)
          (f := fun t => (t ^ (q' + 1) * (1 - t) ^ (p' + 1)) * (1 - z * t) ^ (halfInt M + 1))
          (f' := fun t => (((q' + 1 : ℝ) * t ^ q') * (1 - t) ^ (p' + 1)
                + t ^ (q' + 1) * (-(p' + 1 : ℝ) * (1 - t) ^ p')) * (1 - z * t) ^ (halfInt M + 1)
              + (t ^ (q' + 1) * (1 - t) ^ (p' + 1)) * ((halfInt M + 1) * (1 - z * t) ^ halfInt M * (-z)))
          (fun t ht => by
            rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
            have hu : 0 < 1 - z * t := by
              have : z * t ≤ z := by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hz0.le
              linarith
            have hdq : HasDerivAt (fun x : ℝ => x ^ (q' + 1)) ((q' + 1 : ℝ) * t ^ q') t := by
              simpa using hasDerivAt_pow (q' + 1) t
            have hdp : HasDerivAt (fun x : ℝ => (1 - x) ^ (p' + 1))
                (-(p' + 1 : ℝ) * (1 - t) ^ p') t := by
              have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
                simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
              have hc := (hasDerivAt_pow (p' + 1) (1 - t)).comp t hsub
              exact hc.congr_deriv (by push_cast; ring)
            exact (hdq.mul hdp).mul (hasDerivAt_one_sub_mul_rpow hu))
          (by
            have h1 := ((continuousOn_const (c := ((q' : ℝ) + 1))).mul (continuousOn_integrand hz0 hz1 (p' + 1) q' (α := halfInt M + 1)))
            have h2 := ((continuousOn_const (c := (-((p' : ℝ) + 1)))).mul (continuousOn_integrand hz0 hz1 p' (q' + 1) (α := halfInt M + 1)))
            have h3 := ((continuousOn_const (c := ((halfInt M + 1) * (-z)))).mul (continuousOn_integrand hz0 hz1 (p' + 1) (q' + 1) (α := halfInt M)))
            have hsum := ((h1.add h2).add h3)
            refine (ContinuousOn.congr hsum ?_).intervalIntegrable
            intro t _
            simp only [Pi.add_apply, Pi.mul_apply]; ring)
        have hintA : IntervalIntegrable (fun t : ℝ => (q' + 1 : ℝ) * (t ^ q' * (1 - t) ^ (p' + 1) * (1 - z * t) ^ (halfInt M + 1)))
            MeasureTheory.volume 0 1 :=
          (continuousOn_const.mul (continuousOn_integrand hz0 hz1 (p' + 1) q' (α := halfInt M + 1))).intervalIntegrable
        have hintB : IntervalIntegrable (fun t : ℝ => (-(p' + 1 : ℝ)) * (t ^ (q' + 1) * (1 - t) ^ p' * (1 - z * t) ^ (halfInt M + 1)))
            MeasureTheory.volume 0 1 :=
          (continuousOn_const.mul (continuousOn_integrand hz0 hz1 p' (q' + 1) (α := halfInt M + 1))).intervalIntegrable
        have hintC : IntervalIntegrable (fun t : ℝ => (-(z * (halfInt M + 1))) * (t ^ (q' + 1) * (1 - t) ^ (p' + 1) * (1 - z * t) ^ halfInt M))
            MeasureTheory.volume 0 1 :=
          (continuousOn_const.mul (continuousOn_integrand hz0 hz1 (p' + 1) (q' + 1) (α := halfInt M))).intervalIntegrable
        have hsplit : ∫ t in (0 : ℝ)..1,
            ((((q' + 1 : ℝ) * t ^ q') * (1 - t) ^ (p' + 1)
                + t ^ (q' + 1) * (-(p' + 1 : ℝ) * (1 - t) ^ p')) * (1 - z * t) ^ (halfInt M + 1)
              + (t ^ (q' + 1) * (1 - t) ^ (p' + 1)) * ((halfInt M + 1) * (1 - z * t) ^ halfInt M * (-z)))
            = (q' + 1 : ℝ) * (∫ t in (0 : ℝ)..1, t ^ q' * (1 - t) ^ (p' + 1) * (1 - z * t) ^ halfInt (M + 1))
              - (p' + 1 : ℝ) * (∫ t in (0 : ℝ)..1, t ^ (q' + 1) * (1 - t) ^ p' * (1 - z * t) ^ halfInt (M + 1))
              - (z * (halfInt M + 1)) * (∫ t in (0 : ℝ)..1, t ^ (q' + 1) * (1 - t) ^ (p' + 1) * (1 - z * t) ^ halfInt M) := by
          have hrew : (fun t : ℝ => ((((q' + 1 : ℝ) * t ^ q') * (1 - t) ^ (p' + 1)
                  + t ^ (q' + 1) * (-(p' + 1 : ℝ) * (1 - t) ^ p')) * (1 - z * t) ^ (halfInt M + 1)
                + (t ^ (q' + 1) * (1 - t) ^ (p' + 1)) * ((halfInt M + 1) * (1 - z * t) ^ halfInt M * (-z))))
              = fun t => ((q' + 1 : ℝ) * (t ^ q' * (1 - t) ^ (p' + 1) * (1 - z * t) ^ (halfInt M + 1))
                + (-(p' + 1 : ℝ)) * (t ^ (q' + 1) * (1 - t) ^ p' * (1 - z * t) ^ (halfInt M + 1)))
                + (-(z * (halfInt M + 1))) * (t ^ (q' + 1) * (1 - t) ^ (p' + 1) * (1 - z * t) ^ halfInt M) := by
            ext t; ring
          rw [hrew, intervalIntegral.integral_add (hintA.add hintB) hintC,
              intervalIntegral.integral_add hintA hintB,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const_mul, halfInt_add_one]
          ring
        rw [hsplit] at hftc
        simp only [sub_self, zero_pow (Nat.succ_ne_zero p'), zero_pow (Nat.succ_ne_zero q'),
          mul_zero, zero_mul, sub_zero] at hftc
        have hstep : ∫ t in (0 : ℝ)..1, t ^ (q' + 1) * (1 - t) ^ (p' + 1) * (1 - z * t) ^ halfInt M
            = ((q' + 1 : ℝ) / (z * (halfInt M + 1)))
                * (∫ t in (0 : ℝ)..1, t ^ q' * (1 - t) ^ (p' + 1) * (1 - z * t) ^ halfInt (M + 1))
              - ((p' + 1 : ℝ) / (z * (halfInt M + 1)))
                * (∫ t in (0 : ℝ)..1, t ^ (q' + 1) * (1 - t) ^ p' * (1 - z * t) ^ halfInt (M + 1)) := by
          apply mul_left_cancel₀ hne
          field_simp; linarith
        rw [hstep, ih (p' + 1) q' (by omega) (M + 1), ih p' (q' + 1) (by omega) (M + 1),
            ← halfInt_add_one M, ibpA_succ_succ p' q' hz0.ne' hα,
            ibpB_succ_succ p' q' hz0.ne' hα, pow_succ (-1 : ℝ) p']
        ring

/-- Exact prefactor `K(m1, m2) = ((1/2)_{m1} / m1!) * ((1/2)_{m2+1} / m2!)`. -/
noncomputable def Kconst (m1 m2 : ℕ) : ℝ :=
  (rising (1 / 2) m1 / (m1.factorial : ℝ)) * (rising (1 / 2) (m2 + 1) / (m2.factorial : ℝ))

theorem Kconst_pos (m1 m2 : ℕ) : 0 < Kconst m1 m2 := by
  unfold Kconst
  exact mul_pos
    (div_pos (rising_pos (by norm_num) m1) (by exact_mod_cast Nat.factorial_pos m1))
    (div_pos (rising_pos (by norm_num) (m2 + 1)) (by exact_mod_cast Nat.factorial_pos m2))

private theorem choose_fact_A (m1 m2 d : ℕ) (hd : d ≤ m1) :
    (Nat.choose m1 (m1 - d) : ℝ) * ((m1 + m2 - d).factorial : ℝ) * (d.factorial : ℝ)
      = (m1.factorial : ℝ) * (m2.factorial : ℝ) * (Nat.choose (m1 + m2 - d) m2 : ℝ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show m1 - d ≤ m1 by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show m2 ≤ m1 + m2 - d by omega)
  have hsub1 : m1 - (m1 - d) = d := by omega
  have hsub2 : m1 + m2 - d - m2 = m1 - d := by omega
  rw [hsub1] at h1
  rw [hsub2] at h2
  have hnat : Nat.choose m1 (m1 - d) * (m1 + m2 - d).factorial * d.factorial * (m1 - d).factorial
      = m1.factorial * m2.factorial * Nat.choose (m1 + m2 - d) m2 * (m1 - d).factorial := by
    calc Nat.choose m1 (m1 - d) * (m1 + m2 - d).factorial * d.factorial * (m1 - d).factorial
        = (Nat.choose m1 (m1 - d) * (m1 - d).factorial * d.factorial) * (m1 + m2 - d).factorial := by ring
      _ = m1.factorial * (Nat.choose (m1 + m2 - d) m2 * m2.factorial * (m1 - d).factorial) := by
          rw [h1, ← h2]
      _ = m1.factorial * m2.factorial * Nat.choose (m1 + m2 - d) m2 * (m1 - d).factorial := by ring
  exact_mod_cast Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (m1 - d)) hnat

private theorem choose_fact_B (m1 m2 k : ℕ) (hk : k ≤ m2) :
    (Nat.choose m2 k : ℝ) * ((m1 + k).factorial : ℝ) * ((m2 - k).factorial : ℝ)
      = (m1.factorial : ℝ) * (m2.factorial : ℝ) * (Nat.choose (m1 + k) m1 : ℝ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hk
  have h2 := Nat.choose_mul_factorial_mul_factorial (show m1 ≤ m1 + k by omega)
  have hsub : m1 + k - m1 = k := by omega
  rw [hsub] at h2
  have hnat : Nat.choose m2 k * (m1 + k).factorial * (m2 - k).factorial * k.factorial
      = m1.factorial * m2.factorial * Nat.choose (m1 + k) m1 * k.factorial := by
    calc Nat.choose m2 k * (m1 + k).factorial * (m2 - k).factorial * k.factorial
        = (Nat.choose m2 k * k.factorial * (m2 - k).factorial) * (m1 + k).factorial := by ring
      _ = m2.factorial * (Nat.choose (m1 + k) m1 * m1.factorial * k.factorial) := by
          rw [h1, ← h2]
      _ = m1.factorial * m2.factorial * Nat.choose (m1 + k) m1 * k.factorial := by ring
  exact_mod_cast Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) hnat

/-- Exact integral representation of the BGK remainder `δ = C0P1Int - √((a-1)/a) * Q1Int`. -/
theorem delta_eq_integral {a m1 m2 : ℕ} (ha : 2 ≤ a) (hm : m1 ≤ m2) :
    (C0P1Int a m1 m2 : ℝ) - Real.sqrt ((a - 1 : ℝ) / a) * (Q1Int a m1 m2 : ℝ)
      = (Cm2 m2 : ℝ) * Kconst m1 m2 / (a : ℝ) ^ (m1 + 1)
        * ∫ t in (0 : ℝ)..1,
            t ^ m2 * (1 - t) ^ m1 * (1 - t / (a : ℝ)) ^ (-(m1 : ℝ) - 1 / 2) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have ha1_pos : (0 : ℝ) < (a : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  set z : ℝ := 1 / (a : ℝ)
  have hz0 : 0 < z := one_div_pos.mpr ha_pos
  have hz1 : z < 1 := by
    dsimp only [z]; rw [div_lt_one ha_pos]; exact_mod_cast (by omega : 1 < a)
  have hhalf_eq : halfInt (-(m1 : ℤ) - 1) = -(m1 : ℝ) - 1 / 2 := by
    unfold halfInt; push_cast; ring
  have hhalf_succ : halfInt (-(m1 : ℤ) - 1) + 1 = halfInt (-(m1 : ℤ)) := by
    rw [halfInt_add_one]; congr 1; omega
  have hibp := integral_ibp_closed hz0 hz1 (m1 + m2) m1 m2 rfl (-(m1 : ℤ) - 1)
  have hint_eq : (∫ t in (0 : ℝ)..1, t ^ m2 * (1 - t) ^ m1 * (1 - t / (a : ℝ)) ^ (-(m1 : ℝ) - 1 / 2))
      = ∫ t in (0 : ℝ)..1, t ^ m2 * (1 - t) ^ m1 * (1 - z * t) ^ halfInt (-(m1 : ℤ) - 1) := by
    congr 1; ext t; rw [hhalf_eq]; dsimp only [z]; rw [one_div_mul_eq_div]
  rw [hint_eq, hibp, mul_sub]
  -- Match A-term with C0P1Int:
  have hA_eq : ((Cm2 m2 : ℝ) * Kconst m1 m2 / (a : ℝ) ^ (m1 + 1)) * ibpA m1 m2 (halfInt (-(m1 : ℤ) - 1)) z
      = (C0P1Int a m1 m2 : ℝ) := by
    unfold C0P1Int tInt ibpA Kconst
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro d hd
    have hd_le : d ≤ m1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have hidx : m1 + 1 - 1 - d = m1 - d := by omega
    rw [hidx, hhalf_succ]
    have hm_idx : m2 + (m1 - d) + 1 = m1 + (m2 - d) + 1 := by omega
    have hm_idx2 : m2 + (m1 - d) = m1 + m2 - d := by omega
    rw [hm_idx, hm_idx2, rising_halfInt_split m1 (m2 - d),
        rising_half_mul_oddProd m2 d (by omega)]
    have hch := choose_fact_A m1 m2 d hd_le
    have hU := Ucoeff_eq_div_real (m2 + 1) d
    have hfac_d : (d.factorial : ℝ) = (2 : ℝ) ^ v2Fact d * (oddFact d : ℝ) := by
      exact_mod_cast (two_pow_v2Fact_mul_oddFact d).symm
    have hCm2 : (Cm2 m2 : ℝ) = (2 : ℝ) ^ ((m2 - d) + (v2Fact m2 - v2Fact d))
        * (2 : ℝ) ^ d * (2 : ℝ) ^ v2Fact d := by
      unfold Cm2; push_cast
      have hv := v2Fact_mono (show d ≤ m2 by omega)
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hpow_z : z ^ (m1 + (m2 - d) + 1) = 1 / (a : ℝ) ^ (m1 + (m2 - d) + 1) := by
      dsimp only [z]; rw [one_div_pow]
    have hpow_a : (a : ℝ) ^ (m1 + (m2 - d) + 1)
        = (a : ℝ) ^ (m1 + 1) * (a : ℝ) ^ (m2 - m1) * (a : ℝ) ^ (m1 - d) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hsign : (-1 : ℝ) ^ (m1 - d) = (-1 : ℝ) ^ m1 * (-1 : ℝ) ^ d := by
      have : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
      have h1 : (-1 : ℝ) ^ (m1 - d) * (-1 : ℝ) ^ d = (-1 : ℝ) ^ m1 := by
        rw [← pow_add, Nat.sub_add_cancel hd_le]
      linear_combination (-1 : ℝ) ^ d * h1 - (-1 : ℝ) ^ (m1 - d) * this
    have hr1 : rising (1 / 2) m1 ≠ 0 := (rising_pos (by norm_num) m1).ne'
    have hr2 : rising (1 / 2) (m2 - d + 1) ≠ 0 := (rising_pos (by norm_num) _).ne'
    have hf1 : (m1.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m1).ne'
    have hf2 : (m2.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m2).ne'
    have hfd : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
    have hof : (oddFact d : ℝ) ≠ 0 := by exact_mod_cast (oddFact_pos d).ne'
    have hpm1 : (-1 : ℝ) ^ m1 ≠ 0 := pow_ne_zero m1 (by norm_num)
    have hp2d : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
    have hp2v : (2 : ℝ) ^ v2Fact d ≠ 0 := pow_ne_zero _ (by norm_num)
    have hpa1 : (a : ℝ) ^ (m1 + 1) ≠ 0 := pow_ne_zero _ ha_pos.ne'
    rw [hpow_z, hpow_a, hsign, hU, hCm2]
    field_simp
    linear_combination
      (oddProd (m2 + 1) d : ℝ) * hch
      - ((oddProd (m2 + 1) d : ℝ)
        * (Nat.choose m1 (m1 - d) : ℝ) * ((m1 + m2 - d).factorial : ℝ)) * hfac_d
  -- Match B-term with √((a-1)/a) * Q1Int:
  have hB_eq : ((Cm2 m2 : ℝ) * Kconst m1 m2 / (a : ℝ) ^ (m1 + 1))
        * ((-1 : ℝ) ^ m1 * ibpB m1 m2 (halfInt (-(m1 : ℤ) - 1)) z)
      = Real.sqrt ((a - 1 : ℝ) / a) * (Q1Int a m1 m2 : ℝ) := by
    unfold Q1Int ibpB Kconst
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk_le : k ≤ m2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    set j := m2 - k
    have hj_le : j ≤ m2 := by omega
    rw [hhalf_succ, rising_halfInt_split m1 k,
        show k = m2 - j by omega, rising_half_mul_oddProd m2 j hj_le]
    have hch := choose_fact_B m1 m2 k hk_le
    have hU := Ucoeff_eq_div_real (m2 + 1) j
    have hfac_j : (j.factorial : ℝ) = (2 : ℝ) ^ v2Fact j * (oddFact j : ℝ) := by
      exact_mod_cast (two_pow_v2Fact_mul_oddFact j).symm
    have hCm2 : (Cm2 m2 : ℝ) = (2 : ℝ) ^ (k + (v2Fact m2 - v2Fact j))
        * (2 : ℝ) ^ j * (2 : ℝ) ^ v2Fact j := by
      unfold Cm2; push_cast
      have hv := v2Fact_mono hj_le
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h1mz : 1 - z = ((a : ℝ) - 1) / (a : ℝ) := by
      dsimp only [z]; field_simp
    have h1mz_pos : 0 < 1 - z := by rw [h1mz]; exact div_pos ha1_pos ha_pos
    have hrpow_k : (1 - z) ^ (halfInt (-(m1 : ℤ) - 1) + ((m1 : ℝ) + (k : ℝ) + 1))
        = Real.sqrt ((a - 1 : ℝ) / a) * (((a : ℝ) - 1) ^ k / (a : ℝ) ^ k) := by
      have hexp : halfInt (-(m1 : ℤ) - 1) + ((m1 : ℝ) + (k : ℝ) + 1) = (1 / 2 : ℝ) + (k : ℝ) := by
        rw [hhalf_eq]; push_cast; ring
      rw [hexp, Real.rpow_add h1mz_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow, h1mz, div_pow]
    have hpow_z : z ^ (m1 + k + 1) = 1 / (a : ℝ) ^ (m1 + k + 1) := by
      dsimp only [z]; rw [one_div_pow]
    have hpow_a : (a : ℝ) ^ (m1 + k + 1) = (a : ℝ) ^ (m1 + 1) * (a : ℝ) ^ k := by
      rw [← pow_add]; congr 1; omega
    have hr1 : rising (1 / 2) m1 ≠ 0 := (rising_pos (by norm_num) m1).ne'
    have hr2 : rising (1 / 2) (m2 - j + 1) ≠ 0 := (rising_pos (by norm_num) _).ne'
    have hf1 : (m1.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m1).ne'
    have hf2 : (m2.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m2).ne'
    have hfj : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
    have hof : (oddFact j : ℝ) ≠ 0 := by exact_mod_cast (oddFact_pos j).ne'
    have hpm1 : (-1 : ℝ) ^ m1 ≠ 0 := pow_ne_zero m1 (by norm_num)
    have hp2j : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    have hp2v : (2 : ℝ) ^ v2Fact j ≠ 0 := pow_ne_zero _ (by norm_num)
    have hpa1 : (a : ℝ) ^ (m1 + 1) ≠ 0 := pow_ne_zero _ ha_pos.ne'
    have hpak : (a : ℝ) ^ k ≠ 0 := pow_ne_zero _ ha_pos.ne'
    rw [show m2 - j = k by omega] at hr2 ⊢
    rw [hrpow_k, hpow_z, hpow_a, hU, hCm2]
    have hch' : (Nat.choose m2 k : ℝ) * ((m1 + k).factorial : ℝ) * (j.factorial : ℝ)
        = (m1.factorial : ℝ) * (m2.factorial : ℝ) * (Nat.choose (m1 + k) m1 : ℝ) := hch
    have hkey : (Nat.choose m2 k : ℝ) * ((m1 + k).factorial : ℝ)
          * (2 : ℝ) ^ v2Fact j * (oddFact j : ℝ)
        = (m1.factorial : ℝ) * (m2.factorial : ℝ) * (Nat.choose (m1 + k) m1 : ℝ) := by
      linear_combination hch'
        - (Nat.choose m2 k : ℝ) * ((m1 + k).factorial : ℝ) * hfac_j
    linear_combination (norm := field_simp)
      (Real.sqrt (((a : ℝ) - 1) / (a : ℝ)) * (2 : ℝ) ^ (k + (v2Fact m2 - v2Fact j))
        * (oddProd (m2 + 1) j : ℝ) * ((a : ℝ) - 1) ^ k
        / ((m1.factorial : ℝ) * (m2.factorial : ℝ) * (oddFact j : ℝ))) * hkey
    ring
  rw [hA_eq, hB_eq]

/-! ## 5. Beta Integral Bound & One-Shot Bridge to `bgk1-jay.lean` -/

/-- Exact integer Beta integral via elementary FTC (zero `Gamma`/`Beta` imports). -/
theorem integral_beta_nat : ∀ p q : ℕ,
    ∫ t in (0 : ℝ)..1, t ^ q * (1 - t) ^ p
      = (p.factorial : ℝ) * (q.factorial : ℝ) / ((p + q + 1).factorial : ℝ)
  | 0, q => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1)
      (f := fun t => t ^ (q + 1) / (q + 1 : ℝ))
      (f' := fun t => t ^ q)
      (fun t _ => by
        have h := (hasDerivAt_pow (q + 1) t).div_const (q + 1 : ℝ)
        have hne : (q + 1 : ℝ) ≠ 0 := by positivity
        exact h.congr_deriv (by
          simp only [Nat.add_sub_cancel]
          push_cast
          exact mul_div_cancel_left₀ _ hne))
      ((continuous_pow q).continuousOn.intervalIntegrable)
    simp only [pow_zero, mul_one, hftc, one_pow, zero_pow (Nat.succ_ne_zero q), zero_div, sub_zero,
      Nat.zero_add, Nat.factorial_zero, Nat.cast_one, Nat.factorial_succ]
    push_cast
    have hq : (q.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos q).ne'
    have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  | p + 1, q => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1)
      (f := fun t => t ^ (q + 1) * (1 - t) ^ (p + 1))
      (f' := fun t => (q + 1 : ℝ) * (t ^ q * (1 - t) ^ (p + 1))
          + (-(p + 1 : ℝ)) * (t ^ (q + 1) * (1 - t) ^ p))
      (fun t _ => by
        have hdq : HasDerivAt (fun x : ℝ => x ^ (q + 1)) ((q + 1 : ℝ) * t ^ q) t := by
          simpa using hasDerivAt_pow (q + 1) t
        have hdp : HasDerivAt (fun x : ℝ => (1 - x) ^ (p + 1)) (-(p + 1 : ℝ) * (1 - t) ^ p) t := by
          have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
            simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
          have hc := (hasDerivAt_pow (p + 1) (1 - t)).comp t hsub
          exact hc.congr_deriv (by push_cast; ring)
        exact (hdq.mul hdp).congr_deriv (by ring))
      (((continuous_const.mul ((continuous_pow q).mul ((continuous_const.sub continuous_id).pow (p + 1)))).add
        (continuous_const.mul ((continuous_pow (q + 1)).mul ((continuous_const.sub continuous_id).pow p)))).continuousOn.intervalIntegrable)
    have h1 : IntervalIntegrable (fun t : ℝ => (q + 1 : ℝ) * (t ^ q * (1 - t) ^ (p + 1)))
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul ((continuous_pow q).mul ((continuous_const.sub continuous_id).pow (p + 1)))).continuousOn.intervalIntegrable
    have h2 : IntervalIntegrable (fun t : ℝ => (-(p + 1 : ℝ)) * (t ^ (q + 1) * (1 - t) ^ p))
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul ((continuous_pow (q + 1)).mul ((continuous_const.sub continuous_id).pow p))).continuousOn.intervalIntegrable
    rw [intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
    simp only [sub_self, zero_pow (Nat.succ_ne_zero p), zero_pow (Nat.succ_ne_zero q),
      mul_zero, zero_mul, sub_zero] at hftc
    have hih := integral_beta_nat p (q + 1)
    rw [show p + (q + 1) + 1 = p + 1 + q + 1 by omega] at hih
    have hq1 : (q + 1 : ℝ) ≠ 0 := by positivity
    have hstep : ∫ t in (0 : ℝ)..1, t ^ q * (1 - t) ^ (p + 1)
        = ((p + 1 : ℝ) / (q + 1 : ℝ)) * ∫ t in (0 : ℝ)..1, t ^ (q + 1) * (1 - t) ^ p := by
      apply mul_left_cancel₀ hq1
      field_simp; linarith
    rw [hstep, hih, Nat.factorial_succ p, Nat.factorial_succ q]
    push_cast; field_simp

/-- Closed-form Beta upper bound on `|δ|` exported to `bgk3.lean` and `bgk4.lean`. -/
noncomputable def deltaBetaBound (a m1 m2 : ℕ) : ℝ :=
  (Cm2 m2 : ℝ) * Kconst m1 m2
    * ((m1.factorial : ℝ) * (m2.factorial : ℝ) / ((m1 + m2 + 1).factorial : ℝ))
    * ((a : ℝ) / ((a : ℝ) - 1)) ^ m1 * Real.sqrt ((a : ℝ) / ((a : ℝ) - 1))
    / (a : ℝ) ^ (m1 + 1)

theorem delta_abs_le_beta_bound {a m1 m2 : ℕ} (ha : 2 ≤ a) (hm : m1 ≤ m2) :
    |(C0P1Int a m1 m2 : ℝ) - Real.sqrt ((a - 1 : ℝ) / a) * (Q1Int a m1 m2 : ℝ)|
      ≤ deltaBetaBound a m1 m2 := by
  rw [delta_eq_integral ha hm]
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have ha1_pos : (0 : ℝ) < (a : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  have hz0 : (0 : ℝ) < 1 / (a : ℝ) := one_div_pos.mpr ha_pos
  have hz1 : (1 : ℝ) / (a : ℝ) < 1 := by
    rw [div_lt_one ha_pos]; exact_mod_cast (by omega : 1 < a)
  have hpref_pos : 0 < (Cm2 m2 : ℝ) * Kconst m1 m2 / (a : ℝ) ^ (m1 + 1) :=
    div_pos (mul_pos (by exact_mod_cast Cm2_pos m2) (Kconst_pos m1 m2)) (pow_pos ha_pos _)
  set M_bd : ℝ := ((a : ℝ) / ((a : ℝ) - 1)) ^ m1 * Real.sqrt ((a : ℝ) / ((a : ℝ) - 1))
  have hM_eq : (1 - 1 / (a : ℝ)) ^ (-(m1 : ℝ) - 1 / 2) = M_bd := by
    have hbase : 1 - 1 / (a : ℝ) = ((a : ℝ) - 1) / (a : ℝ) := by field_simp
    have hpos_b : 0 < ((a : ℝ) - 1) / (a : ℝ) := div_pos ha1_pos ha_pos
    rw [hbase, show -(m1 : ℝ) - 1 / 2 = -((m1 : ℝ) + 1 / 2) by ring,
        Real.rpow_neg hpos_b.le, Real.rpow_add hpos_b, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    have hinv : (((a : ℝ) - 1) / (a : ℝ))⁻¹ = (a : ℝ) / ((a : ℝ) - 1) := inv_div _ _
    rw [mul_inv, ← inv_pow, ← Real.sqrt_inv, hinv]
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..1,
      t ^ m2 * (1 - t) ^ m1 * (1 - t / (a : ℝ)) ^ (-(m1 : ℝ) - 1 / 2) := by
    apply intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1)
    intro t ht
    have h1 : 0 ≤ t ^ m2 := pow_nonneg ht.1 m2
    have h2 : 0 ≤ (1 - t) ^ m1 := pow_nonneg (by linarith [ht.2]) m1
    have h3 : 0 ≤ (1 - t / (a : ℝ)) ^ (-(m1 : ℝ) - 1 / 2) := by
      apply Real.rpow_nonneg
      have : t / (a : ℝ) ≤ 1 / (a : ℝ) := div_le_div_of_nonneg_right ht.2 ha_pos.le
      linarith
    exact mul_nonneg (mul_nonneg h1 h2) h3
  have hint_le : (∫ t in (0 : ℝ)..1,
        t ^ m2 * (1 - t) ^ m1 * (1 - t / (a : ℝ)) ^ (-(m1 : ℝ) - 1 / 2))
      ≤ M_bd * ((m1.factorial : ℝ) * (m2.factorial : ℝ) / ((m1 + m2 + 1).factorial : ℝ)) := by
    rw [← integral_beta_nat m1 m2, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    · have hc := continuousOn_integrand hz0 hz1 m1 m2 (α := -(m1 : ℝ) - 1 / 2)
      have hc' : ContinuousOn (fun t : ℝ => t ^ m2 * (1 - t) ^ m1 * (1 - t / (a : ℝ)) ^ (-(m1 : ℝ) - 1 / 2))
          (Set.uIcc 0 1) := by
        refine hc.congr (fun t _ => ?_)
        show t ^ m2 * (1 - t) ^ m1 * (1 - t / (a : ℝ)) ^ (-(m1 : ℝ) - 1 / 2)
          = t ^ m2 * (1 - t) ^ m1 * (1 - 1 / (a : ℝ) * t) ^ (-(m1 : ℝ) - 1 / 2)
        rw [one_div_mul_eq_div]
      exact hc'.intervalIntegrable
    · exact (continuous_const.mul ((continuous_pow m2).mul ((continuous_const.sub continuous_id).pow m1))).continuousOn.intervalIntegrable
    · intro t ht
      have h1 : 0 ≤ t ^ m2 * (1 - t) ^ m1 :=
        mul_nonneg (pow_nonneg ht.1 m2) (pow_nonneg (by linarith [ht.2]) m1)
      have hsub_le : 1 - 1 / (a : ℝ) ≤ 1 - t / (a : ℝ) := by
        have : t / (a : ℝ) ≤ 1 / (a : ℝ) := div_le_div_of_nonneg_right ht.2 ha_pos.le
        linarith
      have hbase_pos : 0 < 1 - 1 / (a : ℝ) := by linarith
      have hrpow_le : (1 - t / (a : ℝ)) ^ (-(m1 : ℝ) - 1 / 2) ≤ M_bd := by
        rw [← hM_eq]
        exact Real.rpow_le_rpow_of_nonpos hbase_pos hsub_le
          (by have hnn : (0 : ℝ) ≤ (m1 : ℝ) := Nat.cast_nonneg m1; linarith)
      calc t ^ m2 * (1 - t) ^ m1 * (1 - t / (a : ℝ)) ^ (-(m1 : ℝ) - 1 / 2)
          ≤ t ^ m2 * (1 - t) ^ m1 * M_bd := mul_le_mul_of_nonneg_left hrpow_le h1
        _ = M_bd * (t ^ m2 * (1 - t) ^ m1) := by ring
  rw [abs_of_nonneg (mul_nonneg hpref_pos.le hint_nn)]
  unfold deltaBetaBound
  calc (Cm2 m2 : ℝ) * Kconst m1 m2 / (a : ℝ) ^ (m1 + 1)
        * ∫ t in (0 : ℝ)..1, t ^ m2 * (1 - t) ^ m1 * (1 - t / (a : ℝ)) ^ (-(m1 : ℝ) - 1 / 2)
      ≤ (Cm2 m2 : ℝ) * Kconst m1 m2 / (a : ℝ) ^ (m1 + 1)
        * (M_bd * ((m1.factorial : ℝ) * (m2.factorial : ℝ) / ((m1 + m2 + 1).factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left hint_le hpref_pos.le
    _ = (Cm2 m2 : ℝ) * Kconst m1 m2
        * ((m1.factorial : ℝ) * (m2.factorial : ℝ) / ((m1 + m2 + 1).factorial : ℝ))
        * ((a : ℝ) / ((a : ℝ) - 1)) ^ m1 * Real.sqrt ((a : ℝ) / ((a : ℝ) - 1))
        / (a : ℝ) ^ (m1 + 1) := by dsimp only [M_bd]; ring

/-- One-shot bridge into `bgk1-jay.lean`: numeric `deltaBetaBound ≤ 1/6` and
    Pfaff `Q1` upper bound `< (1/2) * a^(2*m0)` immediately kill an H1 solution. -/
theorem bgk_contradiction_of_bounds {a b m0 : ℕ} (ha : 2 ≤ a) (hm0 : 2 ≤ m0)
    (hsol : repunit a (2 * m0 + 1) = repunit b 3)
    (hdelta_bd : deltaBetaBound a (m1Of m0) (m2Of m0) ≤ 1 / 6)
    (hQ_bd : (Cm2 (m2Of m0) : ℝ) * (a : ℝ) ^ (m2Of m0) * ((a : ℝ) / ((a : ℝ) - 1))
        * (Nat.choose (m1Of m0 + m2Of m0) (m1Of m0) : ℝ)
      < (1 / 2 : ℝ) * (a : ℝ) ^ (2 * m0)) :
    False := by
  set m1 := m1Of m0
  set m2 := m2Of m0
  have hm_diff : m2 - m1 = m0 := by dsimp only [m2, m2Of]; omega
  have hm_le : m1 ≤ m2 := by dsimp only [m2, m2Of]; omega
  have hlb := q1_lower_bound_of_four_dvd ha hsol (Q1Int a m1 m2) (C0P1Int a m1 m2)
    (odd_Q1Int a m1 m2)
    ⟨tInt a m1 m2, by unfold C0P1Int; rw [hm_diff], four_dvd_tInt a (by omega)⟩
    (le_trans (delta_abs_le_beta_bound ha hm_le) hdelta_bd)
  have hQpos : (0 : ℝ) < (Q1Int a m1 m2 : ℝ) := by exact_mod_cast pos_Q1Int ha m1 m2
  rw [abs_of_pos hQpos] at hlb
  have hub := Q1Int_upper_bound ha m1 m2
  linarith


end GoormaghtighBGK2

/- ===== assembly section: bgk3 (bgk3_jay.lean) ===== -/

/-!
# BGK d = 2 Engine — Module D/E (Analytic Bounds & Step-17 Tail Reduction)

Zero `sorry`, zero `nlinarith`, zero `Real.log`/`Real.exp`, standard axioms only.

Proves:
  1. `Q_bound_all`: `hQ_bd` for ALL `a ≥ 40` and ALL `m0 ≥ 7` (no finite table).
  2. `deltaCoarse`, `deltaBetaBound_le_coarse`: `a ≥ 40` monotonicity + `Cm2 ≤ 4^m2 / 2`.
  3. `deltaCoarse_step_1_1` & `deltaCoarse_step_17`: exact 27-slot rational contraction
     `deltaCoarse (m1Of (m0 + 17)) (m2Of (m0 + 17)) ≤ deltaCoarse (m1Of m0) (m2Of m0)`
     for ALL `m0 ≥ 24`.
  4. `deltaCoarse_le_one_sixth_of_nat_check` & `delta_bound_of_table`: reduces
     `deltaBetaBound a (m1Of m0) (m2Of m0) ≤ 1/6` for ALL `a ≥ 40, m0 ≥ 7` to a
     34-integer pure `ℕ` check (`m0 ∈ [7, 40]`) discharged in `bgk4.lean`.
-/

namespace GoormaghtighBGK3

open GoormaghtighBGK
open GoormaghtighBGK2

/-! ## 1. Universal `Q1` upper bound (`a ≥ 40`, `m0 ≥ 7`, zero table) -/

private theorem choose_le_inv_pow {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (p q : ℕ) :
    (Nat.choose (p + q) p : ℝ) ≤ (1 / x) ^ p * (1 / (1 - x)) ^ q := by
  have h1x : 0 < 1 - x := by linarith
  have hbin := add_pow x (1 - x) (p + q)
  have hsum_eq : (x + (1 - x)) ^ (p + q) = 1 := by ring_nf
  rw [hsum_eq] at hbin
  have hterm_le : x ^ p * (1 - x) ^ q * (Nat.choose (p + q) p : ℝ) ≤ 1 := by
    have hmem : p ∈ Finset.range (p + q + 1) := Finset.mem_range.mpr (by omega)
    have hsub := Finset.single_le_sum
      (f := fun m => x ^ m * (1 - x) ^ (p + q - m) * (Nat.choose (p + q) m : ℝ))
      (fun m _ => mul_nonneg (mul_nonneg (pow_nonneg hx0.le m) (pow_nonneg h1x.le _))
        (Nat.cast_nonneg _))
      hmem
    rw [Nat.add_sub_cancel_left] at hsub
    exact hsub.trans (le_of_eq hbin.symm)
  have hpos : 0 < x ^ p * (1 - x) ^ q := mul_pos (pow_pos hx0 p) (pow_pos h1x q)
  have hdiv := (le_div_iff₀' hpos).mpr (by linarith : (x ^ p * (1 - x) ^ q) * (Nat.choose (p + q) p : ℝ) ≤ 1)
  have hrhs : 1 / (x ^ p * (1 - x) ^ q) = (1 / x) ^ p * (1 / (1 - x)) ^ q := by
    rw [one_div_pow, one_div_pow]; ring
  rwa [hrhs] at hdiv

private theorem div_sub_one_antitone {a : ℕ} (ha : 40 ≤ a) :
    (a : ℝ) / ((a : ℝ) - 1) ≤ 40 / 39 := by
  have haR : (40 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by linarith
  rw [div_le_div_iff₀ ha1 (by norm_num : (0 : ℝ) < 39)]
  linarith

/-- Unconditional `Q1` upper bound for ALL `a ≥ 40` and ALL `m0 ≥ 7`. -/
theorem Q_bound_all {a m0 : ℕ} (ha : 40 ≤ a) (hm0 : 7 ≤ m0) :
    (Cm2 (m2Of m0) : ℝ) * (a : ℝ) ^ (m2Of m0) * ((a : ℝ) / ((a : ℝ) - 1))
        * (Nat.choose (m1Of m0 + m2Of m0) (m1Of m0) : ℝ)
      < (1 / 2 : ℝ) * (a : ℝ) ^ (2 * m0) := by
  set m1 := m1Of m0
  set m2 := m2Of m0
  have hm2_eq : m2 = m1 + m0 := rfl
  have h10m1 : 10 * m1 ≤ 3 * m0 := by dsimp only [m1, m1Of]; omega
  have hm1_lt : m1 < m0 := by omega
  have haR : (40 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
  have hCm2 : 2 * (Cm2 m2 : ℝ) ≤ (4 : ℝ) ^ m2 := by
    exact_mod_cast Cm2_le_half_four_pow (by omega : 1 ≤ m2)
  have hchoose := choose_le_inv_pow (x := (3 / 16 : ℝ)) (by norm_num) (by norm_num) m1 m2
  have hinv1 : (1 / (3 / 16 : ℝ)) = 16 / 3 := by norm_num
  have hinv2 : (1 / (1 - (3 / 16 : ℝ))) = 16 / 13 := by norm_num
  rw [hinv1, hinv2] at hchoose
  -- Reduce to showing (40/39) * (8/65)^m0 * (40960/39)^m1 < 1.
  set b0 : ℝ := 8 / 65
  set b1 : ℝ := 40960 / 39
  have hratio_lt : (40 / 39 : ℝ) * b0 ^ m0 * b1 ^ m1 < 1 := by
    have hpow10 : ((40 / 39 : ℝ) * b0 ^ m0 * b1 ^ m1) ^ 10 < 1 ^ 10 := by
      have hrew : ((40 / 39 : ℝ) * b0 ^ m0 * b1 ^ m1) ^ 10
          = (40 / 39 : ℝ) ^ 10 * (b0 ^ 10) ^ m0 * b1 ^ (10 * m1) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm m0 10, pow_mul, mul_comm m1 10]
      rw [hrew, one_pow]
      have hb1_le : b1 ^ (10 * m1) ≤ (b1 ^ 3) ^ m0 := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by dsimp only [b1]; norm_num) h10m1
      have hrho_eq : (b0 ^ 10) ^ m0 * (b1 ^ 3) ^ m0 = (b0 ^ 10 * b1 ^ 3) ^ m0 := by
        rw [← mul_pow]
      have hrho_lt1 : b0 ^ 10 * b1 ^ 3 ≤ 1 := by dsimp only [b0, b1]; norm_num
      have hrho_nn : 0 ≤ b0 ^ 10 * b1 ^ 3 := by dsimp only [b0, b1]; positivity
      have hpow_mono : (b0 ^ 10 * b1 ^ 3) ^ m0 ≤ (b0 ^ 10 * b1 ^ 3) ^ 4 :=
        pow_le_pow_of_le_one hrho_nn hrho_lt1 (by omega : 4 ≤ m0)
      have hnum : (40 / 39 : ℝ) ^ 10 * (b0 ^ 10 * b1 ^ 3) ^ 4 < 1 := by
        dsimp only [b0, b1]; norm_num
      have hstep1 : (40 / 39 : ℝ) ^ 10 * (b0 ^ 10) ^ m0 * b1 ^ (10 * m1)
          ≤ (40 / 39 : ℝ) ^ 10 * ((b0 ^ 10) ^ m0 * (b1 ^ 3) ^ m0) := by
        have hnn : 0 ≤ (40 / 39 : ℝ) ^ 10 * (b0 ^ 10) ^ m0 := by dsimp only [b0]; positivity
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hb1_le (by dsimp only [b0]; positivity))
          (by positivity)
      rw [hrho_eq] at hstep1
      have hstep2 : (40 / 39 : ℝ) ^ 10 * (b0 ^ 10 * b1 ^ 3) ^ m0
          ≤ (40 / 39 : ℝ) ^ 10 * (b0 ^ 10 * b1 ^ 3) ^ 4 :=
        mul_le_mul_of_nonneg_left hpow_mono (by positivity)
      linarith
    have hnn : 0 ≤ (40 / 39 : ℝ) * b0 ^ m0 * b1 ^ m1 := by dsimp only [b0, b1]; positivity
    by_contra hge
    push Not at hge
    have h1 : (1 : ℝ) ^ 10 ≤ ((40 / 39 : ℝ) * b0 ^ m0 * b1 ^ m1) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) hge 10
    linarith
  have h40_le_a : (40 : ℝ) ^ (m0 - m1) ≤ (a : ℝ) ^ (m0 - m1) :=
    pow_le_pow_left₀ (by norm_num) haR _
  have hprod_lt : 2 * (Cm2 m2 : ℝ) * ((a : ℝ) / ((a : ℝ) - 1)) * (Nat.choose (m1 + m2) m1 : ℝ)
      < (a : ℝ) ^ (m0 - m1) := by
    have h1 : 2 * (Cm2 m2 : ℝ) * ((a : ℝ) / ((a : ℝ) - 1)) * (Nat.choose (m1 + m2) m1 : ℝ)
        ≤ (4 : ℝ) ^ m2 * (40 / 39 : ℝ) * ((16 / 3 : ℝ) ^ m1 * (16 / 13 : ℝ) ^ m2) := by
      have ha_frac := div_sub_one_antitone ha
      have h1a : 2 * (Cm2 m2 : ℝ) * ((a : ℝ) / ((a : ℝ) - 1)) ≤ (4 : ℝ) ^ m2 * (40 / 39 : ℝ) :=
        mul_le_mul hCm2 ha_frac (div_nonneg (Nat.cast_nonneg a) (by linarith)) (by positivity)
      exact mul_le_mul h1a hchoose (Nat.cast_nonneg _) (by positivity)
    have h2 : (4 : ℝ) ^ m2 * (40 / 39 : ℝ) * ((16 / 3 : ℝ) ^ m1 * (16 / 13 : ℝ) ^ m2)
        = (40 : ℝ) ^ (m0 - m1) * ((40 / 39 : ℝ) * b0 ^ m0 * b1 ^ m1) := by
      rw [hm2_eq, pow_add (4 : ℝ), pow_add (16 / 13 : ℝ)]
      have h40_split : (40 : ℝ) ^ m0 = (40 : ℝ) ^ (m0 - m1) * (40 : ℝ) ^ m1 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hne40 : (40 : ℝ) ^ m1 ≠ 0 := pow_ne_zero m1 (by norm_num)
      have hb0_pow : b0 ^ m0 = (4 : ℝ) ^ m0 * (16 / 13 : ℝ) ^ m0 / (40 : ℝ) ^ m0 := by
        dsimp only [b0]; rw [← mul_pow, ← div_pow]; congr 1; norm_num
      have hb1_pow : b1 ^ m1 = (4 : ℝ) ^ m1 * (16 / 3 : ℝ) ^ m1 * (16 / 13 : ℝ) ^ m1 * (40 : ℝ) ^ m1 := by
        dsimp only [b1]; rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; norm_num
      rw [hb0_pow, hb1_pow, h40_split]
      field_simp
    have h3 : (40 : ℝ) ^ (m0 - m1) * ((40 / 39 : ℝ) * b0 ^ m0 * b1 ^ m1)
        < (40 : ℝ) ^ (m0 - m1) * 1 :=
      mul_lt_mul_of_pos_left hratio_lt (by positivity)
    linarith
  have ha_pow_eq : (a : ℝ) ^ (2 * m0) = (a : ℝ) ^ m2 * (a : ℝ) ^ (m0 - m1) := by
    rw [← pow_add]; congr 1; omega
  have hmul := mul_lt_mul_of_pos_left hprod_lt (pow_pos ha_pos m2)
  rw [← ha_pow_eq] at hmul
  linarith

/-! ## 2. Coarse `δ` upper bound, `a ≥ 40` monotonicity, and step-(1,1) contraction -/

/-- Coarse `δ` upper bound at `a = 40` (replaces `Cm2 m2` by `4^m2 / 2`). -/
noncomputable def deltaCoarse (m1 m2 : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (4 : ℝ) ^ m2
    * rising (1 / 2) m1 * rising (1 / 2) (m2 + 1)
    / ((m1 + m2 + 1).factorial : ℝ)
    * (40 / 39 : ℝ) ^ m1 * Real.sqrt (40 / 39)
    / (40 : ℝ) ^ (m1 + 1)

theorem deltaCoarse_pos (m1 m2 : ℕ) : 0 < deltaCoarse m1 m2 := by
  unfold deltaCoarse
  have h1 : 0 < rising (1 / 2) m1 := rising_pos (by norm_num) m1
  have h2 : 0 < rising (1 / 2) (m2 + 1) := rising_pos (by norm_num) (m2 + 1)
  have h3 : (0 : ℝ) < ((m1 + m2 + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  positivity

theorem deltaBetaBound_le_coarse {a m1 m2 : ℕ} (ha : 40 ≤ a) (hm2 : 1 ≤ m2) :
    deltaBetaBound a m1 m2 ≤ deltaCoarse m1 m2 := by
  unfold deltaBetaBound deltaCoarse Kconst
  have haR : (40 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
  have ha1_pos : (0 : ℝ) < (a : ℝ) - 1 := by linarith
  have hfrac : (a : ℝ) / ((a : ℝ) - 1) ≤ 40 / 39 := div_sub_one_antitone ha
  have hpow_frac : ((a : ℝ) / ((a : ℝ) - 1)) ^ m1 ≤ (40 / 39 : ℝ) ^ m1 :=
    pow_le_pow_left₀ (div_pos ha_pos ha1_pos).le hfrac m1
  have hsqrt_frac : Real.sqrt ((a : ℝ) / ((a : ℝ) - 1)) ≤ Real.sqrt (40 / 39) :=
    Real.sqrt_le_sqrt hfrac
  have hinv_a : 1 / (a : ℝ) ^ (m1 + 1) ≤ 1 / (40 : ℝ) ^ (m1 + 1) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) haR (m1 + 1))
  have hCm2 : (Cm2 m2 : ℝ) ≤ (1 / 2 : ℝ) * (4 : ℝ) ^ m2 := by
    have h : 2 * (Cm2 m2 : ℝ) ≤ (4 : ℝ) ^ m2 := by exact_mod_cast Cm2_le_half_four_pow hm2
    linarith
  have hcancel : (rising (1 / 2) m1 / (m1.factorial : ℝ)
        * (rising (1 / 2) (m2 + 1) / (m2.factorial : ℝ)))
        * ((m1.factorial : ℝ) * (m2.factorial : ℝ) / ((m1 + m2 + 1).factorial : ℝ))
      = rising (1 / 2) m1 * rising (1 / 2) (m2 + 1) / ((m1 + m2 + 1).factorial : ℝ) := by
    have hf1 : (m1.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m1).ne'
    have hf2 : (m2.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m2).ne'
    field_simp
  rw [mul_assoc (Cm2 m2 : ℝ), hcancel]
  have hC_nn : 0 ≤ rising (1 / 2) m1 * rising (1 / 2) (m2 + 1) / ((m1 + m2 + 1).factorial : ℝ) :=
    div_nonneg (mul_nonneg (rising_pos (by norm_num) _).le (rising_pos (by norm_num) _).le)
      (Nat.cast_nonneg _)
  have h1 : (Cm2 m2 : ℝ) * (rising (1 / 2) m1 * rising (1 / 2) (m2 + 1) / ((m1 + m2 + 1).factorial : ℝ))
      ≤ ((1 / 2 : ℝ) * (4 : ℝ) ^ m2) * (rising (1 / 2) m1 * rising (1 / 2) (m2 + 1) / ((m1 + m2 + 1).factorial : ℝ)) :=
    mul_le_mul_of_nonneg_right hCm2 hC_nn
  have h2 : ((a : ℝ) / ((a : ℝ) - 1)) ^ m1 * Real.sqrt ((a : ℝ) / ((a : ℝ) - 1))
      ≤ (40 / 39 : ℝ) ^ m1 * Real.sqrt (40 / 39) :=
    mul_le_mul hpow_frac hsqrt_frac (Real.sqrt_nonneg _) (by positivity)
  have h3 : (Cm2 m2 : ℝ) * (rising (1 / 2) m1 * rising (1 / 2) (m2 + 1) / ((m1 + m2 + 1).factorial : ℝ))
        * (((a : ℝ) / ((a : ℝ) - 1)) ^ m1 * Real.sqrt ((a : ℝ) / ((a : ℝ) - 1)))
      ≤ ((1 / 2 : ℝ) * (4 : ℝ) ^ m2) * (rising (1 / 2) m1 * rising (1 / 2) (m2 + 1) / ((m1 + m2 + 1).factorial : ℝ))
        * ((40 / 39 : ℝ) ^ m1 * Real.sqrt (40 / 39)) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have h4 := mul_le_mul h3 hinv_a (by positivity) (by positivity)
  have hlhs : (Cm2 m2 : ℝ) * (rising (1 / 2) m1 * rising (1 / 2) (m2 + 1) / ((m1 + m2 + 1).factorial : ℝ))
        * (((a : ℝ) / ((a : ℝ) - 1)) ^ m1 * Real.sqrt ((a : ℝ) / ((a : ℝ) - 1)))
        * (1 / (a : ℝ) ^ (m1 + 1))
      = (Cm2 m2 : ℝ) * (rising (1 / 2) m1 * rising (1 / 2) (m2 + 1) / ((m1 + m2 + 1).factorial : ℝ))
        * ((a : ℝ) / ((a : ℝ) - 1)) ^ m1 * Real.sqrt ((a : ℝ) / ((a : ℝ) - 1))
        / (a : ℝ) ^ (m1 + 1) := by ring
  have hrhs : ((1 / 2 : ℝ) * (4 : ℝ) ^ m2) * (rising (1 / 2) m1 * rising (1 / 2) (m2 + 1) / ((m1 + m2 + 1).factorial : ℝ))
        * ((40 / 39 : ℝ) ^ m1 * Real.sqrt (40 / 39)) * (1 / (40 : ℝ) ^ (m1 + 1))
      = (1 / 2 : ℝ) * (4 : ℝ) ^ m2 * rising (1 / 2) m1 * rising (1 / 2) (m2 + 1)
        / ((m1 + m2 + 1).factorial : ℝ) * (40 / 39 : ℝ) ^ m1 * Real.sqrt (40 / 39)
        / (40 : ℝ) ^ (m1 + 1) := by ring
  linarith

/-- Unconditional step-(1,1) contraction: `deltaCoarse (m1 + 1) (m2 + 1) ≤ deltaCoarse m1 m2`. -/
theorem deltaCoarse_step_1_1 (m1 m2 : ℕ) :
    deltaCoarse (m1 + 1) (m2 + 1) ≤ deltaCoarse m1 m2 := by
  have hratio : deltaCoarse (m1 + 1) (m2 + 1)
      = deltaCoarse m1 m2
        * ((4 / 39 : ℝ) * (((1 / 2 : ℝ) + (m1 : ℝ)) / ((m1 + m2 + 2 : ℕ) : ℝ))
          * (((1 / 2 : ℝ) + ((m2 + 1 : ℕ) : ℝ)) / ((m1 + m2 + 3 : ℕ) : ℝ))) := by
    unfold deltaCoarse
    have hr1 : rising (1 / 2) (m1 + 1)
        = rising (1 / 2) m1 * ((1 / 2 : ℝ) + (m1 : ℝ)) := rfl
    have hr2 : rising (1 / 2) ((m2 + 1) + 1)
        = rising (1 / 2) (m2 + 1) * ((1 / 2 : ℝ) + ((m2 + 1 : ℕ) : ℝ)) := rfl
    rw [show (m1 + 1) + (m2 + 1) + 1 = ((m1 + m2 + 1) + 1) + 1 by omega,
        Nat.factorial_succ, Nat.factorial_succ,
        pow_succ (4 : ℝ), pow_succ (40 / 39 : ℝ), pow_succ (40 : ℝ) (m1 + 1),
        hr1, hr2]
    have hf : ((m1 + m2 + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have h2 : ((m1 + m2 + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have h3 : ((m1 + m2 + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    have h40 : (40 : ℝ) ^ (m1 + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast; field_simp; ring
  rw [hratio]
  have hf1 : ((1 / 2 : ℝ) + (m1 : ℝ)) / ((m1 + m2 + 2 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; push_cast; linarith
  have hf2 : ((1 / 2 : ℝ) + ((m2 + 1 : ℕ) : ℝ)) / ((m1 + m2 + 3 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; push_cast; linarith
  have hprod_le : (4 / 39 : ℝ) * (((1 / 2 : ℝ) + (m1 : ℝ)) / ((m1 + m2 + 2 : ℕ) : ℝ))
      * (((1 / 2 : ℝ) + ((m2 + 1 : ℕ) : ℝ)) / ((m1 + m2 + 3 : ℕ) : ℝ)) ≤ 1 := by
    have h1 : (4 / 39 : ℝ) * (((1 / 2 : ℝ) + (m1 : ℝ)) / ((m1 + m2 + 2 : ℕ) : ℝ)) ≤ 4 / 39 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hf1 (by norm_num : (0 : ℝ) ≤ 4 / 39)
    have h2 : (4 / 39 : ℝ) * (((1 / 2 : ℝ) + (m1 : ℝ)) / ((m1 + m2 + 2 : ℕ) : ℝ))
        * (((1 / 2 : ℝ) + ((m2 + 1 : ℕ) : ℝ)) / ((m1 + m2 + 3 : ℕ) : ℝ)) ≤ 4 / 39 := by
      simpa only [mul_one] using mul_le_mul h1 hf2 (by positivity) (by norm_num)
    linarith
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod_le (deltaCoarse_pos m1 m2).le

/-! ## 3. Exact 27-slot step-17 contraction (`m0 ≥ 24`) -/

private theorem rising_add (α : ℝ) (n : ℕ) :
    ∀ k : ℕ, rising α (n + k) = rising α n * ∏ i ∈ Finset.range k, (α + (n : ℝ) + (i : ℝ))
  | 0 => by simp
  | k + 1 => by
    rw [← Nat.add_assoc, rising, rising_add α n k, Finset.prod_range_succ]
    push_cast; ring

private theorem factorial_add (n : ℕ) :
    ∀ k : ℕ, ((n + k).factorial : ℝ)
      = (n.factorial : ℝ) * ∏ i ∈ Finset.range k, ((n : ℝ) + 1 + (i : ℝ))
  | 0 => by simp
  | k + 1 => by
    rw [← Nat.add_assoc, Nat.factorial_succ, Finset.prod_range_succ]
    push_cast
    rw [factorial_add n k]
    ring

private theorem list_prod_le_const_mul {l : List (ℕ × ℕ)} {f g : ℕ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ p ∈ l, 0 ≤ f p.1 ∧ f p.1 ≤ c * g p.2) :
    (l.map (fun p => f p.1)).prod ≤ c ^ l.length * (l.map (fun p => g p.2)).prod := by
  induction l with
  | nil => simp
  | cons p t ih =>
    have hp := h p (by simp)
    have ht := ih (fun q hq => h q (by simp [hq]))
    have hnn : 0 ≤ (t.map (fun q => f q.1)).prod := by
      apply List.prod_nonneg
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      exact (h q (by simp [hq])).1
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [pow_succ']
    calc f p.1 * (t.map (fun q => f q.1)).prod
        ≤ (c * g p.2) * (c ^ t.length * (t.map (fun q => g q.2)).prod) :=
          mul_le_mul hp.2 ht hnn (le_trans hp.1 hp.2)
      _ = c * c ^ t.length * (g p.2 * (t.map (fun q => g q.2)).prod) := by ring

private def pairsA : List (ℕ × ℕ) := [(0, 4), (1, 9), (2, 15), (3, 20), (4, 25)]

private def pairsB : List (ℕ × ℕ) :=
  [(0, 0), (1, 1), (2, 2), (3, 3), (4, 5), (5, 6), (6, 7), (7, 8),
   (8, 10), (9, 11), (10, 12), (11, 13), (12, 14), (13, 16), (14, 17),
   (15, 18), (16, 19), (17, 21), (18, 22), (19, 23), (20, 24), (21, 26)]

private theorem pairsA_bound : ∀ p ∈ pairsA, 318 * p.1 + 41 ≤ 59 * p.2 := by decide
private theorem pairsB_bound : ∀ p ∈ pairsB, 318 * p.1 ≤ 259 * p.2 + 190 := by decide

private theorem prod_range_5_eq (f : ℕ → ℝ) :
    ∏ i ∈ Finset.range 5, f i = (pairsA.map (fun p => f p.1)).prod := by
  simp only [pairsA, Finset.prod_range_succ, Finset.prod_range_zero, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring

private theorem prod_range_22_eq (f : ℕ → ℝ) :
    ∏ j ∈ Finset.range 22, f j = (pairsB.map (fun p => f p.1)).prod := by
  simp only [pairsB, Finset.prod_range_succ, Finset.prod_range_zero, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring

private theorem prod_range_27_split (g : ℕ → ℝ) :
    (pairsA.map (fun p => g p.2)).prod * (pairsB.map (fun p => g p.2)).prod
      = ∏ k ∈ Finset.range 27, g k := by
  simp only [pairsA, pairsB, Finset.prod_range_succ, Finset.prod_range_zero, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil]
  ring

/-- 27-slot rational contraction: `deltaCoarse (m1 + 5) (m2 + 22) ≤ deltaCoarse m1 m2` for `m0 ≥ 24`. -/
theorem deltaCoarse_step_17 {m0 : ℕ} (hm0 : 24 ≤ m0) :
    deltaCoarse (m1Of m0 + 5) (m2Of m0 + 22) ≤ deltaCoarse (m1Of m0) (m2Of m0) := by
  set m1 := m1Of m0
  set m2 := m2Of m0
  have hm2_eq : m2 = m1 + m0 := rfl
  have hm1_le : 200 * m1 ≤ 59 * m0 := by dsimp only [m1, m1Of]; omega
  have hm1_ge : 59 * m0 ≤ 200 * m1 + 199 := by dsimp only [m1, m1Of]; omega
  have hN_ge : 39 ≤ m1 + m2 + 2 := by dsimp only [m1, m2, m1Of, m2Of]; omega
  set fA : ℕ → ℝ := fun i => (1 / 2 : ℝ) + (m1 : ℝ) + (i : ℝ)
  set fB : ℕ → ℝ := fun j => (1 / 2 : ℝ) + ((m2 + 1 : ℕ) : ℝ) + (j : ℝ)
  set gD : ℕ → ℝ := fun k => ((m1 + m2 + 1 : ℕ) : ℝ) + 1 + (k : ℝ)
  have hA := list_prod_le_const_mul (l := pairsA) (f := fA) (g := gD) (c := (59 / 318 : ℝ))
    (by norm_num) (fun p hp => by
      have hslot : (318 * (p.1 : ℝ) + 41) ≤ 59 * (p.2 : ℝ) := by
        exact_mod_cast pairsA_bound p hp
      have hm1R : 200 * (m1 : ℝ) ≤ 59 * (m0 : ℝ) := by exact_mod_cast hm1_le
      have hm2R : (m2 : ℝ) = (m1 : ℝ) + (m0 : ℝ) := by exact_mod_cast hm2_eq
      refine ⟨by dsimp only [fA]; positivity, ?_⟩
      dsimp only [fA, gD]; push_cast; linarith)
  have hB := list_prod_le_const_mul (l := pairsB) (f := fB) (g := gD) (c := (268 / 318 : ℝ))
    (by norm_num) (fun p hp => by
      have hslot : 318 * (p.1 : ℝ) ≤ 259 * (p.2 : ℝ) + 190 := by
        exact_mod_cast pairsB_bound p hp
      have hm1R : 59 * (m0 : ℝ) ≤ 200 * (m1 : ℝ) + 199 := by exact_mod_cast hm1_ge
      have hm2R : (m2 : ℝ) = (m1 : ℝ) + (m0 : ℝ) := by exact_mod_cast hm2_eq
      have hNR : (39 : ℝ) ≤ (m1 : ℝ) + (m2 : ℝ) + 2 := by exact_mod_cast hN_ge
      refine ⟨by dsimp only [fB]; positivity, ?_⟩
      dsimp only [fB, gD]; push_cast; linarith)
  have hA_nn : 0 ≤ (pairsA.map (fun p => fA p.1)).prod := by
    rw [← prod_range_5_eq]; exact Finset.prod_nonneg (fun i _ => by dsimp only [fA]; positivity)
  have hB_nn : 0 ≤ (pairsB.map (fun p => fB p.1)).prod := by
    rw [← prod_range_22_eq]; exact Finset.prod_nonneg (fun j _ => by dsimp only [fB]; positivity)
  have hprod_le : (∏ i ∈ Finset.range 5, fA i) * (∏ j ∈ Finset.range 22, fB j)
      ≤ (59 / 318 : ℝ) ^ 5 * (268 / 318 : ℝ) ^ 22 * (∏ k ∈ Finset.range 27, gD k) := by
    rw [prod_range_5_eq, prod_range_22_eq, ← prod_range_27_split]
    have hmul := mul_le_mul hA hB hB_nn (le_trans hA_nn hA)
    have hlenA : pairsA.length = 5 := rfl
    have hlenB : pairsB.length = 22 := rfl
    rw [hlenA, hlenB] at hmul
    linarith
  have hconst_le : ((4 : ℝ) ^ 22 / (39 : ℝ) ^ 5) * ((59 / 318 : ℝ) ^ 5 * (268 / 318 : ℝ) ^ 22) ≤ 1 := by
    norm_num
  have hD_pos : 0 < ∏ k ∈ Finset.range 27, gD k :=
    Finset.prod_pos (fun k _ => by dsimp only [gD]; positivity)
  have hratio_eq : deltaCoarse (m1 + 5) (m2 + 22)
      = deltaCoarse m1 m2
        * (((4 : ℝ) ^ 22 / (39 : ℝ) ^ 5)
          * ((∏ i ∈ Finset.range 5, fA i) * (∏ j ∈ Finset.range 22, fB j)
            / (∏ k ∈ Finset.range 27, gD k))) := by
    unfold deltaCoarse
    rw [show (m1 + 5) + (m2 + 22) + 1 = (m1 + m2 + 1) + 27 by omega,
        show (m2 + 22) + 1 = (m2 + 1) + 22 by omega,
        show (m1 + 5) + 1 = (m1 + 1) + 5 by omega,
        rising_add (1 / 2) m1 5, rising_add (1 / 2) (m2 + 1) 22,
        factorial_add (m1 + m2 + 1) 27,
        pow_add (4 : ℝ) m2 22, pow_add (40 / 39 : ℝ) m1 5, pow_add (40 : ℝ) (m1 + 1) 5]
    have hf : ((m1 + m2 + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hD_ne : (∏ k ∈ Finset.range 27, gD k) ≠ 0 := hD_pos.ne'
    have h40 : (40 : ℝ) ^ (m1 + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    dsimp only [fA, fB, gD]
    field_simp <;> ring
  rw [hratio_eq]
  have hdiv_le : (∏ i ∈ Finset.range 5, fA i) * (∏ j ∈ Finset.range 22, fB j)
      / (∏ k ∈ Finset.range 27, gD k)
      ≤ (59 / 318 : ℝ) ^ 5 * (268 / 318 : ℝ) ^ 22 :=
    (div_le_iff₀ hD_pos).mpr hprod_le
  have hfac_le : ((4 : ℝ) ^ 22 / (39 : ℝ) ^ 5)
      * ((∏ i ∈ Finset.range 5, fA i) * (∏ j ∈ Finset.range 22, fB j)
        / (∏ k ∈ Finset.range 27, gD k)) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hdiv_le (by positivity)) hconst_le
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hfac_le (deltaCoarse_pos m1 m2).le

/-- Combined `m0 ↦ m0 + 17` contraction for ALL `m0 ≥ 24`. -/
theorem deltaCoarse_step_m0_17 {m0 : ℕ} (hm0 : 24 ≤ m0) :
    deltaCoarse (m1Of (m0 + 17)) (m2Of (m0 + 17)) ≤ deltaCoarse (m1Of m0) (m2Of m0) := by
  have hcases : m1Of (m0 + 17) = m1Of m0 + 5 ∨ m1Of (m0 + 17) = m1Of m0 + 6 := by
    unfold m1Of; omega
  rcases hcases with h5 | h6
  · have hm2 : m2Of (m0 + 17) = m2Of m0 + 22 := by unfold m2Of; omega
    rw [h5, hm2]
    exact deltaCoarse_step_17 hm0
  · have hm2 : m2Of (m0 + 17) = (m2Of m0 + 22) + 1 := by unfold m2Of; omega
    rw [h6, hm2, show m1Of m0 + 6 = (m1Of m0 + 5) + 1 by omega]
    exact le_trans (deltaCoarse_step_1_1 _ _) (deltaCoarse_step_17 hm0)

/-! ## 4. Exact `ℕ` check reduction for `m0 ∈ [7, 40]` & tail induction -/

/-- Odd double factorial `(2n - 1)!!` in `ℕ`. -/
def oddDoubleFact : ℕ → ℕ
  | 0 => 1
  | n + 1 => oddDoubleFact n * (2 * n + 1)

theorem rising_half_eq_oddDoubleFact :
    ∀ n : ℕ, rising (1 / 2) n = (oddDoubleFact n : ℝ) / (2 : ℝ) ^ n
  | 0 => by simp [rising, oddDoubleFact]
  | n + 1 => by
    rw [rising, oddDoubleFact, rising_half_eq_oddDoubleFact n, pow_succ]
    push_cast; ring

/-- Pure `ℕ` predicate implying `deltaCoarse (m1Of m0) (m2Of m0) ≤ 1 / 6`. -/
def deltaNatCheck (m0 : ℕ) : Bool :=
  let m1 := m1Of m0
  let m2 := m2Of m0
  decide (9 * (2 ^ (m0 - 1) * oddDoubleFact m1 * oddDoubleFact (m2 + 1)) ^ 2
    ≤ 39 * 40 * ((m1 + m2 + 1).factorial * 39 ^ m1) ^ 2)

theorem deltaCoarse_le_one_sixth_of_nat_check {m0 : ℕ} (hm0 : 2 ≤ m0)
    (hchk : deltaNatCheck m0 = true) :
    deltaCoarse (m1Of m0) (m2Of m0) ≤ 1 / 6 := by
  set m1 := m1Of m0
  set m2 := m2Of m0
  have hm2_eq : m2 = m1 + m0 := rfl
  have hnat : 9 * (2 ^ (m0 - 1) * oddDoubleFact m1 * oddDoubleFact (m2 + 1)) ^ 2
      ≤ 39 * 40 * ((m1 + m2 + 1).factorial * 39 ^ m1) ^ 2 :=
    of_decide_eq_true hchk
  have hnatR : (9 : ℝ) * ((2 : ℝ) ^ (m0 - 1) * (oddDoubleFact m1 : ℝ) * (oddDoubleFact (m2 + 1) : ℝ)) ^ 2
      ≤ 39 * 40 * (((m1 + m2 + 1).factorial : ℝ) * (39 : ℝ) ^ m1) ^ 2 := by
    exact_mod_cast hnat
  have hsq : (6 * deltaCoarse m1 m2) ^ 2 ≤ 1 := by
    have hrew : (6 * deltaCoarse m1 m2) ^ 2
        = (9 * ((2 : ℝ) ^ (m0 - 1) * (oddDoubleFact m1 : ℝ) * (oddDoubleFact (m2 + 1) : ℝ)) ^ 2)
          / (39 * 40 * (((m1 + m2 + 1).factorial : ℝ) * (39 : ℝ) ^ m1) ^ 2) := by
      unfold deltaCoarse
      rw [rising_half_eq_oddDoubleFact m1, rising_half_eq_oddDoubleFact (m2 + 1)]
      have h4_eq : (4 : ℝ) ^ m2 = (2 : ℝ) ^ (2 * m2) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      have h2_split : (2 : ℝ) ^ (2 * m2)
          = (2 : ℝ) ^ (m0 - 1) * (2 : ℝ) ^ m1 * (2 : ℝ) ^ (m2 + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have h40_split : (40 : ℝ) ^ (m1 + 1) = (40 : ℝ) ^ m1 * 40 := by rw [pow_succ]
      have hsqrt_sq : (Real.sqrt (40 / 39)) ^ 2 = 40 / 39 := Real.sq_sqrt (by norm_num)
      have hf : ((m1 + m2 + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have hp2a : (2 : ℝ) ^ m1 ≠ 0 := pow_ne_zero _ (by norm_num)
      have hp2b : (2 : ℝ) ^ (m2 + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hp39 : (39 : ℝ) ^ m1 ≠ 0 := pow_ne_zero _ (by norm_num)
      have hp40 : (40 : ℝ) ^ m1 ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [h4_eq, h2_split, h40_split, div_pow]
      have hsq_expand : (6 * ((1 / 2 : ℝ)
            * ((2 : ℝ) ^ (m0 - 1) * (2 : ℝ) ^ m1 * (2 : ℝ) ^ (m2 + 1))
            * ((oddDoubleFact m1 : ℝ) / (2 : ℝ) ^ m1)
            * ((oddDoubleFact (m2 + 1) : ℝ) / (2 : ℝ) ^ (m2 + 1))
            / ((m1 + m2 + 1).factorial : ℝ)
            * ((40 : ℝ) ^ m1 / (39 : ℝ) ^ m1) * Real.sqrt (40 / 39)
            / ((40 : ℝ) ^ m1 * 40))) ^ 2
          = (6 * ((1 / 2 : ℝ)
            * ((2 : ℝ) ^ (m0 - 1) * (2 : ℝ) ^ m1 * (2 : ℝ) ^ (m2 + 1))
            * ((oddDoubleFact m1 : ℝ) / (2 : ℝ) ^ m1)
            * ((oddDoubleFact (m2 + 1) : ℝ) / (2 : ℝ) ^ (m2 + 1))
            / ((m1 + m2 + 1).factorial : ℝ)
            * ((40 : ℝ) ^ m1 / (39 : ℝ) ^ m1)
            / ((40 : ℝ) ^ m1 * 40))) ^ 2 * (Real.sqrt (40 / 39)) ^ 2 := by ring
      rw [hsq_expand, hsqrt_sq]
      field_simp; ring
    rw [hrew, div_le_one (by positivity)]
    exact hnatR
  have hpos : 0 < deltaCoarse m1 m2 := deltaCoarse_pos m1 m2
  by_contra hgt
  push Not at hgt
  have h1 : (1 : ℝ) < 6 * deltaCoarse m1 m2 := by linarith
  have h2 : (1 : ℝ) * 1 < (6 * deltaCoarse m1 m2) * (6 * deltaCoarse m1 m2) :=
    mul_lt_mul'' h1 h1 (by norm_num) (by norm_num)
  have hsq_eq : (6 * deltaCoarse m1 m2) ^ 2 = (6 * deltaCoarse m1 m2) * (6 * deltaCoarse m1 m2) := by
    ring
  linarith

/-- Master tail induction: checking `deltaNatCheck m0 = true` on `m0 ∈ [7, 40]`
    proves `deltaBetaBound a (m1Of m0) (m2Of m0) ≤ 1 / 6` for ALL `a ≥ 40, m0 ≥ 7`. -/
theorem delta_bound_of_table
    (htable : ∀ m0 : ℕ, 7 ≤ m0 → m0 ≤ 40 → deltaNatCheck m0 = true)
    {a m0 : ℕ} (ha : 40 ≤ a) (hm0 : 7 ≤ m0) :
    deltaBetaBound a (m1Of m0) (m2Of m0) ≤ 1 / 6 := by
  have hcoarse : ∀ n : ℕ, 7 ≤ n → deltaCoarse (m1Of n) (m2Of n) ≤ 1 / 6 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hle : n ≤ 40
      · exact deltaCoarse_le_one_sixth_of_nat_check (by omega) (htable n hn hle)
      · have hprev_ge : 24 ≤ n - 17 := by omega
        have hstep := deltaCoarse_step_m0_17 hprev_ge
        rw [Nat.sub_add_cancel (by omega : 17 ≤ n)] at hstep
        exact le_trans hstep (ih (n - 17) (by omega) (by omega))
  exact le_trans (deltaBetaBound_le_coarse ha (by unfold m2Of; omega)) (hcoarse m0 hm0)


end GoormaghtighBGK3

/- ===== assembly section: bgk4 (bgk4_jay.lean) ===== -/

/-!
# BGK d = 2 Engine — Module E Table (`m0 ∈ [7, 40]`) & Complete Track A Closure

Zero `sorry`, zero `nlinarith`, standard axioms only.

Closes H1 unconditionally for ALL `a ≥ 40` and ALL odd `M = 2*m0 + 1 ≥ 15` (`m0 ≥ 7`).
-/

namespace GoormaghtighBGK4

open GoormaghtighBGK
open GoormaghtighBGK2
open GoormaghtighBGK3

/-- Decidable check of the 34-integer base table `m0 ∈ [7, 40]`. -/
theorem delta_table_7_40 : ∀ m0 : ℕ, 7 ≤ m0 → m0 ≤ 40 → deltaNatCheck m0 = true := by
  intro m0 h7 h40
  interval_cases m0 <;> decide

/-- Complete `|δ| ≤ 1/6` bound for ALL `a ≥ 40` and ALL `m0 ≥ 7`. -/
theorem delta_bound_all {a m0 : ℕ} (ha : 40 ≤ a) (hm0 : 7 ≤ m0) :
    deltaBetaBound a (m1Of m0) (m2Of m0) ≤ 1 / 6 :=
  delta_bound_of_table delta_table_7_40 ha hm0

/-- Complete unconditional Track A closure:
    no H1 solution `repunit a (2*m0 + 1) = repunit b 3` exists for `a ≥ 40`, `m0 ≥ 7`. -/
theorem trackA_closed {a b m0 : ℕ} (ha : 40 ≤ a) (hm0 : 7 ≤ m0)
    (hsol : repunit a (2 * m0 + 1) = repunit b 3) : False :=
  bgk_contradiction_of_bounds (by omega) (by omega) hsol
    (delta_bound_all ha hm0) (Q_bound_all ha hm0)


end GoormaghtighBGK4

/- ===== assembly section: h1_complete (h1_complete_jay.lean) ===== -/

/-!
# Complete Unconditional Closure of Goormaghtigh H1 (Odd Exponent `M ≥ 5`)

Zero `sorry`, zero `nlinarith`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Stitches:
  - Track A (`bgk4.lean`):            `a ≥ 40`, odd `M = 2*m0 + 1 ≥ 15` (`m0 ≥ 7`)
  - Track B (`composite_certs.lean`): `3 ≤ a ≤ 39`, odd `M = 2*m0 + 1 ≥ 5` (`m0 ≥ 2`)
  - Inline Runge (`M = 5, 7, 9`):     `a ≥ 40`, `m0 ∈ {2, 3, 4}`
  - Track C on main (`TrackCMain`):   `a = 2` (Ramanujan–Nagell), `M = 11` (`runge2`),
                                      `M = 13` (forces `a = 2, b = 90`).
-/

namespace GoormaghtighH1Complete

open GoormaghtighBGK
open GoormaghtighBGK4
open GoormaghtighTrackB

/-! ## 1. Algebraic bridges between repunit, geometric, and Track B quadratic forms -/

/-- Exact equivalence between `repunit a M = repunit b 3` and `(a - 1) * (b^2 + b + 1) + 1 = a^M`. -/
theorem repunit_eq_iff_geom {a b M : ℕ} (ha : 2 ≤ a) :
    repunit a M = repunit b 3 ↔ (a - 1) * (b ^ 2 + b + 1) + 1 = a ^ M := by
  have hgeom := sub_one_mul_repunit_add_one (by omega : 1 ≤ a) M
  rw [repunit_three]
  constructor
  · intro h; rwa [← h]
  · intro h
    have hmul : (a - 1) * repunit a M = (a - 1) * (b ^ 2 + b + 1) := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < a - 1) hmul

/-- Bridge from `bgk1-jay.lean`'s `repunit` form to Track B's quadratic-order equation. -/
theorem repunit_eq_to_quad_eq {a b m0 : ℕ} (ha : 2 ≤ a)
    (hsol : repunit a (2 * m0 + 1) = repunit b 3) :
    ((a : ℤ) - 1) * (2 * (b : ℤ) + 1) ^ 2 + (3 * (a : ℤ) + 1)
      = 4 * (a : ℤ) ^ (2 * m0 + 1) := by
  have hpell := pell_identity ha hsol
  have hpow : (a : ℤ) * (2 * (a : ℤ) ^ m0) ^ 2 = 4 * (a : ℤ) ^ (2 * m0 + 1) := by
    rw [show (2 * m0 + 1) = m0 + m0 + 1 by omega,
      pow_succ (a : ℤ) (m0 + m0), pow_add]; ring
  linear_combination -hpell + hpow

/-! ## 2. Inline Runge squeezes for `M ∈ {5, 7, 9}` (`a ≥ 40`, zero `nlinarith`) -/

private theorem no_sq_between {L X : ℤ} (hL : 0 ≤ L) (hX : 0 ≤ X)
    (hlo : L ^ 2 < X ^ 2) (hhi : X ^ 2 < (L + 1) ^ 2) : False := by
  have h1 : L < X := by
    by_contra hle
    have hmul := mul_le_mul (by omega : X ≤ L) (by omega : X ≤ L) hX hL
    have hX2 : X ^ 2 = X * X := by ring
    have hL2 : L ^ 2 = L * L := by ring
    linarith
  have h2 : X < L + 1 := by
    by_contra hge
    have hmul := mul_le_mul (by omega : L + 1 ≤ X) (by omega : L + 1 ≤ X) (by omega) hX
    have hX2 : X ^ 2 = X * X := by ring
    have hL12 : (L + 1) ^ 2 = (L + 1) * (L + 1) := by ring
    linarith
  omega

/-- `M = 5` (`m0 = 2`): impossible for all `a ≥ 3`. -/
theorem m0_two_impossible {a b : ℕ} (ha : 3 ≤ a)
    (hsol : repunit a 5 = repunit b 3) : False := by
  have hexp : a ^ 4 + a ^ 3 + a ^ 2 + a + 1 = b ^ 2 + b + 1 := by
    have h5 : repunit a 5 = a ^ 4 + a ^ 3 + a ^ 2 + a + 1 := by
      simp only [repunit, Finset.sum_range_succ, Finset.sum_range_zero]; ring
    rwa [h5, repunit_three] at hsol
  have hZ : (2 * (b : ℤ) + 1) ^ 2
      = 4 * ((a : ℤ) ^ 4 + (a : ℤ) ^ 3 + (a : ℤ) ^ 2 + (a : ℤ)) + 1 := by
    have hc : ((a ^ 4 + a ^ 3 + a ^ 2 + a + 1 : ℕ) : ℤ) = ((b ^ 2 + b + 1 : ℕ) : ℤ) :=
      congrArg Nat.cast hexp
    push_cast at hc
    linear_combination -4 * hc
  set u : ℤ := (a : ℤ) - 3
  have hu : 0 ≤ u := by dsimp only [u]; omega
  have ha_eq : (a : ℤ) = u + 3 := by dsimp only [u]; omega
  set L : ℤ := 2 * (a : ℤ) ^ 2 + (a : ℤ)
  have hlo : L ^ 2 < (2 * (b : ℤ) + 1) ^ 2 := by
    have hdiff : (2 * (b : ℤ) + 1) ^ 2 - L ^ 2 = 3 * (a : ℤ) ^ 2 + 4 * (a : ℤ) + 1 := by
      dsimp only [L]; linear_combination hZ
    have hpos : (0 : ℤ) < 3 * (a : ℤ) ^ 2 + 4 * (a : ℤ) + 1 := by positivity
    linarith
  have hhi : (2 * (b : ℤ) + 1) ^ 2 < (L + 1) ^ 2 := by
    have hdiff : (L + 1) ^ 2 - (2 * (b : ℤ) + 1) ^ 2 = u ^ 2 + 4 * u + 3 := by
      dsimp only [L]; rw [hZ, ha_eq]; ring
    have hpos : (0 : ℤ) < u ^ 2 + 4 * u + 3 := by positivity
    linarith
  exact no_sq_between (by dsimp only [L]; positivity) (by positivity) hlo hhi

/-- `M = 7` (`m0 = 3`): impossible for all `a ≥ 40` (holds for all `a ≥ 6`). -/
theorem m0_three_impossible {a b : ℕ} (ha : 40 ≤ a)
    (hsol : repunit a 7 = repunit b 3) : False := by
  have hexp : a ^ 6 + a ^ 5 + a ^ 4 + a ^ 3 + a ^ 2 + a + 1 = b ^ 2 + b + 1 := by
    have h7 : repunit a 7 = a ^ 6 + a ^ 5 + a ^ 4 + a ^ 3 + a ^ 2 + a + 1 := by
      simp only [repunit, Finset.sum_range_succ, Finset.sum_range_zero]; ring
    rwa [h7, repunit_three] at hsol
  have hZ : (8 * (2 * (b : ℤ) + 1)) ^ 2
      = 64 * (4 * ((a : ℤ) ^ 6 + (a : ℤ) ^ 5 + (a : ℤ) ^ 4
          + (a : ℤ) ^ 3 + (a : ℤ) ^ 2 + (a : ℤ)) + 1) := by
    have hc : ((a ^ 6 + a ^ 5 + a ^ 4 + a ^ 3 + a ^ 2 + a + 1 : ℕ) : ℤ)
        = ((b ^ 2 + b + 1 : ℕ) : ℤ) := congrArg Nat.cast hexp
    push_cast at hc
    linear_combination -256 * hc
  set u : ℤ := (a : ℤ) - 40
  have hu : 0 ≤ u := by dsimp only [u]; omega
  have ha_eq : (a : ℤ) = u + 40 := by dsimp only [u]; omega
  set L : ℤ := 16 * (a : ℤ) ^ 3 + 8 * (a : ℤ) ^ 2 + 6 * (a : ℤ) + 5
  have hlo : L ^ 2 < (8 * (2 * (b : ℤ) + 1)) ^ 2 := by
    have hdiff : (8 * (2 * (b : ℤ) + 1)) ^ 2 - L ^ 2
        = 140 * (a : ℤ) ^ 2 + 196 * (a : ℤ) + 39 := by
      dsimp only [L]; linear_combination hZ
    have hpos : (0 : ℤ) < 140 * (a : ℤ) ^ 2 + 196 * (a : ℤ) + 39 := by positivity
    linarith
  have hhi : (8 * (2 * (b : ℤ) + 1)) ^ 2 < (L + 1) ^ 2 := by
    have hdiff : (L + 1) ^ 2 - (8 * (2 * (b : ℤ) + 1)) ^ 2
        = 32 * u ^ 3 + 3716 * u ^ 2 + 143496 * u + 1842212 := by
      dsimp only [L]; rw [hZ, ha_eq]; ring
    have hpos : (0 : ℤ) < 32 * u ^ 3 + 3716 * u ^ 2 + 143496 * u + 1842212 := by positivity
    linarith
  exact no_sq_between (by dsimp only [L]; positivity) (by positivity) hlo hhi

/-- `M = 9` (`m0 = 4`): impossible for all `a ≥ 40` (holds for all `a ≥ 33`). -/
theorem m0_four_impossible {a b : ℕ} (ha : 40 ≤ a)
    (hsol : repunit a 9 = repunit b 3) : False := by
  have hexp : a ^ 8 + a ^ 7 + a ^ 6 + a ^ 5 + a ^ 4 + a ^ 3 + a ^ 2 + a + 1
      = b ^ 2 + b + 1 := by
    have h9 : repunit a 9 = a ^ 8 + a ^ 7 + a ^ 6 + a ^ 5 + a ^ 4 + a ^ 3 + a ^ 2 + a + 1 := by
      simp only [repunit, Finset.sum_range_succ, Finset.sum_range_zero]; ring
    rwa [h9, repunit_three] at hsol
  have hZ : (64 * (2 * (b : ℤ) + 1)) ^ 2
      = 4096 * (4 * ((a : ℤ) ^ 8 + (a : ℤ) ^ 7 + (a : ℤ) ^ 6 + (a : ℤ) ^ 5
          + (a : ℤ) ^ 4 + (a : ℤ) ^ 3 + (a : ℤ) ^ 2 + (a : ℤ)) + 1) := by
    have hc : ((a ^ 8 + a ^ 7 + a ^ 6 + a ^ 5 + a ^ 4 + a ^ 3 + a ^ 2 + a + 1 : ℕ) : ℤ)
        = ((b ^ 2 + b + 1 : ℕ) : ℤ) := congrArg Nat.cast hexp
    push_cast at hc
    linear_combination -16384 * hc
  set u : ℤ := (a : ℤ) - 40
  have hu : 0 ≤ u := by dsimp only [u]; omega
  have ha_eq : (a : ℤ) = u + 40 := by dsimp only [u]; omega
  set L : ℤ := 128 * (a : ℤ) ^ 4 + 64 * (a : ℤ) ^ 3 + 48 * (a : ℤ) ^ 2 + 40 * (a : ℤ) + 35
  have hlo : L ^ 2 < (64 * (2 * (b : ℤ) + 1)) ^ 2 := by
    have hdiff : (64 * (2 * (b : ℤ) + 1)) ^ 2 - L ^ 2
        = 8064 * (a : ℤ) ^ 3 + 11424 * (a : ℤ) ^ 2 + 13584 * (a : ℤ) + 2871 := by
      dsimp only [L]; linear_combination hZ
    have hpos : (0 : ℤ) < 8064 * (a : ℤ) ^ 3 + 11424 * (a : ℤ) ^ 2 + 13584 * (a : ℤ) + 2871 := by
      positivity
    linarith
  have hhi : (64 * (2 * (b : ℤ) + 1)) ^ 2 < (L + 1) ^ 2 := by
    have hdiff : (L + 1) ^ 2 - (64 * (2 * (b : ℤ) + 1)) ^ 2
        = 256 * u ^ 4 + 33024 * u ^ 3 + 1493952 * u ^ 2 + 26523456 * u + 128788240 := by
      dsimp only [L]; rw [hZ, ha_eq]; ring
    have hpos : (0 : ℤ) < 256 * u ^ 4 + 33024 * u ^ 3 + 1493952 * u ^ 2
        + 26523456 * u + 128788240 := by positivity
    linarith
  exact no_sq_between (by dsimp only [L]; positivity) (by positivity) hlo hhi

/-! ## 3. Three-field plug-in for Track C theorems already closed on `main` -/

/-- Exact 3-theorem interface for the Track C files already verified on `main`:
    - `base_two`: Ramanujan–Nagell (484-line file on `main`)
    - `exp_11`:   `M = 11` (`runge2.lean` on `main`)
    - `exp_13`:   `M = 13` (on `main`, forcing `(a, b) = (2, 90)`) -/
structure TrackCMain : Prop where
  base_two : ∀ {b m0 : ℕ}, 2 ≤ m0 →
    repunit 2 (2 * m0 + 1) = repunit b 3 →
    (b = 5 ∧ m0 = 2) ∨ (b = 90 ∧ m0 = 6)
  exp_11 : ∀ {a b : ℕ}, 40 ≤ a → repunit a 11 = repunit b 3 → False
  exp_13 : ∀ {a b : ℕ}, 40 ≤ a → repunit a 13 = repunit b 3 → False

/-! ## 4. Complete H1 Closure -/

/-- Unconditional H1 closure for all `a ≥ 3` and all odd `M = 2*m0 + 1 ≥ 5`
    (depends only on Track A, Track B, inline Runge `M ∈ {5,7,9}`, and `exp_11`/`exp_13`). -/
theorem h1_no_solutions_ge_three (hC : TrackCMain) {a b m0 : ℕ}
    (ha : 3 ≤ a) (hm0 : 2 ≤ m0)
    (hsol : repunit a (2 * m0 + 1) = repunit b 3) : False := by
  by_cases ha39 : a ≤ 39
  · exact trackB_closed ha ha39 hm0 (repunit_eq_to_quad_eq (by omega) hsol)
  · have ha40 : 40 ≤ a := by omega
    by_cases hm7 : 7 ≤ m0
    · exact trackA_closed ha40 hm7 hsol
    · have hm_cases : m0 = 2 ∨ m0 = 3 ∨ m0 = 4 ∨ m0 = 5 ∨ m0 = 6 := by omega
      rcases hm_cases with rfl | rfl | rfl | rfl | rfl
      · exact m0_two_impossible ha hsol
      · exact m0_three_impossible ha40 hsol
      · exact m0_four_impossible ha40 hsol
      · exact hC.exp_11 ha40 hsol
      · exact hC.exp_13 ha40 hsol

/-- **Goormaghtigh Conjecture — H1 Complete (Odd Exponent `M = 2*m0 + 1 ≥ 5`)**:
    For all `a ≥ 2`, `b : ℕ`, and `m0 ≥ 2`, the only solutions to
    `repunit a (2 * m0 + 1) = repunit b 3` are `(2, 5, 5)` (`N = 31`) and `(2, 90, 13)` (`N = 8191`). -/
theorem h1_complete (hC : TrackCMain) {a b m0 : ℕ}
    (ha : 2 ≤ a) (hm0 : 2 ≤ m0)
    (hsol : repunit a (2 * m0 + 1) = repunit b 3) :
    (a = 2 ∧ b = 5 ∧ m0 = 2) ∨ (a = 2 ∧ b = 90 ∧ m0 = 6) := by
  by_cases ha2 : a = 2
  · subst ha2
    rcases hC.base_two hm0 hsol with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl, rfl⟩
  · exact False.elim (h1_no_solutions_ge_three hC (by omega) hm0 hsol)

/-- Geometric-equation form matching `(a - 1) * (b^2 + b + 1) + 1 = a ^ M` for odd `M ≥ 5`. -/
theorem h1_complete_geom (hC : TrackCMain) {a b M : ℕ}
    (ha : 2 ≤ a) (hM5 : 5 ≤ M) (hModd : Odd M)
    (hsol : (a - 1) * (b ^ 2 + b + 1) + 1 = a ^ M) :
    (a = 2 ∧ b = 5 ∧ M = 5) ∨ (a = 2 ∧ b = 90 ∧ M = 13) := by
  obtain ⟨m0, rfl⟩ := hModd
  have hrep : repunit a (2 * m0 + 1) = repunit b 3 := (repunit_eq_iff_geom ha).mpr hsol
  rcases h1_complete hC ha (by omega) hrep with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl, rfl⟩


end GoormaghtighH1Complete


/- Runge chunks 1-2 (scratch; coordinator sequences checks).
   Chunk 1 contents below, then chunk 2 coefficient work.
   Contents: the central-binomial convolution identity
     sum over j in range (r+1) of C(2j,j) * C(2r-2j, r-j) = 4^r
   proved via Ring.choose at -1/2 and Chu-Vandermonde (Ring.add_choose_eq),
   the integer-scaled Runge approximant Q_k for the uniform odd-length
   squeeze at n = 3, m = 2k+1, its leading-term lower bound, the abstract
   consecutive-squares squeeze interface, and the Nat.sqrt finite-check
   interface.  Coefficient bounds for
   D_k(x) = L_k^2 * R_k(x) - Q_k(x)^2, the per-k ceiling, and
   m in {9, 11, 13} completeness are chunk 2, further below. -/

namespace GoormaghtighRunge

open Finset Polynomial

/-- Recurrence for the generalized binomial coefficient:
    `(j+1) * choose r (j+1) = (r - j) * choose r j`, from the
    descending Pochhammer characterization.  Risk point 1 of this chunk:
    the smeval simp set and the cast shape of the factorial factor. -/
theorem ringChoose_succ_mul (r : ℚ) (j : ℕ) :
    ((j : ℚ) + 1) * Ring.choose r (j + 1) = (r - j) * Ring.choose r j := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose r (j + 1)
  have h0 := Ring.descPochhammer_eq_factorial_smul_choose r j
  rw [descPochhammer_succ_right, smeval_mul, smeval_sub, smeval_X,
    smeval_natCast, h0] at h1
  rw [Nat.factorial_succ] at h1
  simp only [nsmul_eq_mul, pow_zero, mul_one] at h1
  apply mul_left_cancel₀ (a := ((j.factorial : ℕ) : ℚ))
    (by exact_mod_cast Nat.factorial_ne_zero j)
  push_cast
  push_cast at h1
  linear_combination -h1

/-- Multiplied-out form of `Ring.choose (-1/2) j = (-1)^j * C(2j,j) / 4^j`,
    avoiding division.  Induction via `ringChoose_succ_mul` and
    `Nat.succ_mul_centralBinom_succ`. -/
theorem four_pow_mul_ringChoose_neg_half (j : ℕ) :
    (4 : ℚ) ^ j * Ring.choose (-1 / 2 : ℚ) j
      = (-1 : ℚ) ^ j * (Nat.centralBinom j : ℚ) := by
  induction j with
  | zero => simp [Ring.choose_zero_right]
  | succ j ih =>
    have hrec := ringChoose_succ_mul (-1 / 2 : ℚ) j
    have hC : ((j : ℚ) + 1) * (Nat.centralBinom (j + 1) : ℚ)
        = 2 * (2 * (j : ℚ) + 1) * (Nat.centralBinom j : ℚ) := by
      have h := Nat.succ_mul_centralBinom_succ j
      have h' : (((j + 1) * Nat.centralBinom (j + 1) : ℕ) : ℚ)
          = ((2 * (2 * j + 1) * Nat.centralBinom j : ℕ) : ℚ) := by
        exact_mod_cast h
      push_cast at h'
      linear_combination h'
    apply mul_left_cancel₀ (a := ((j : ℚ) + 1)) (by positivity)
    rw [pow_succ, pow_succ]
    linear_combination (4 : ℚ) ^ (j + 1) * hrec
      - (2 * (2 * (j : ℚ) + 1)) * ih + ((-1 : ℚ) ^ j) * hC

/-- `Ring.choose (-1) r = (-1)^r`, via `Ring.choose_neg` and
    `Ring.choose_natCast`.  Risk point 2: the `Int.negOnePow` simp normal
    form and the `1 + r - 1` reduction. -/
theorem ringChoose_neg_one (r : ℕ) :
    Ring.choose (-1 : ℚ) r = (-1 : ℚ) ^ r := by
  have h := Ring.choose_neg (1 : ℚ) r
  rw [show (-(1 : ℚ)) = -1 by ring] at h
  rw [h]
  have hchoose : Ring.choose (1 + (r : ℚ) - 1) r = 1 := by
    rw [show (1 : ℚ) + r - 1 = (r : ℚ) by ring, Ring.choose_natCast]
    simp
  rw [hchoose]
  simp [Units.smul_def, Int.cast_negOnePow]

/-- The key convolution identity, range form:
    `sum over j in range (r+1) of C(2j,j) * C(2(r-j), r-j) = 4^r`.
    Proof: Chu-Vandermonde at r = s = -1/2, multiplied by 4^r, using
    `four_pow_mul_ringChoose_neg_half` termwise on the antidiagonal. -/
theorem centralBinom_convolution (r : ℕ) :
    ∑ j ∈ Finset.range (r + 1),
        Nat.centralBinom j * Nat.centralBinom (r - j) = 4 ^ r := by
  have hvand := Ring.add_choose_eq (r := (-1 / 2 : ℚ)) (s := (-1 / 2 : ℚ)) r
    (Commute.all _ _)
  rw [show (-1 / 2 : ℚ) + (-1 / 2) = -1 by ring, ringChoose_neg_one] at hvand
  have hterm : ∀ ij : ℕ × ℕ, ij ∈ antidiagonal r →
      (4 : ℚ) ^ r * (Ring.choose (-1 / 2 : ℚ) ij.1
          * Ring.choose (-1 / 2 : ℚ) ij.2)
        = (-1 : ℚ) ^ r
          * ((Nat.centralBinom ij.1 : ℚ) * (Nat.centralBinom ij.2 : ℚ)) := by
    intro ij hij
    have hijr : ij.1 + ij.2 = r := mem_antidiagonal.mp hij
    have h1 := four_pow_mul_ringChoose_neg_half ij.1
    have h2 := four_pow_mul_ringChoose_neg_half ij.2
    calc (4 : ℚ) ^ r * (Ring.choose (-1 / 2 : ℚ) ij.1
            * Ring.choose (-1 / 2 : ℚ) ij.2)
        = ((4 : ℚ) ^ ij.1 * Ring.choose (-1 / 2 : ℚ) ij.1)
            * ((4 : ℚ) ^ ij.2 * Ring.choose (-1 / 2 : ℚ) ij.2) := by
          rw [← hijr, pow_add]; ring
      _ = ((-1 : ℚ) ^ ij.1 * (Nat.centralBinom ij.1 : ℚ))
            * ((-1 : ℚ) ^ ij.2 * (Nat.centralBinom ij.2 : ℚ)) := by
          rw [h1, h2]
      _ = (-1 : ℚ) ^ r
            * ((Nat.centralBinom ij.1 : ℚ)
              * (Nat.centralBinom ij.2 : ℚ)) := by
          rw [← hijr, pow_add]; ring
  have hscaled : (4 : ℚ) ^ r * (-1 : ℚ) ^ r
      = (-1 : ℚ) ^ r
        * ∑ ij ∈ antidiagonal r,
            (Nat.centralBinom ij.1 : ℚ) * (Nat.centralBinom ij.2 : ℚ) := by
    conv_lhs => rw [hvand, Finset.mul_sum]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hterm
  have hcancel : (4 : ℚ) ^ r
      = ∑ ij ∈ antidiagonal r,
          (Nat.centralBinom ij.1 : ℚ) * (Nat.centralBinom ij.2 : ℚ) := by
    apply mul_left_cancel₀ (a := (-1 : ℚ) ^ r)
      (pow_ne_zero r (by norm_num))
    rw [mul_comm ((-1 : ℚ) ^ r) ((4 : ℚ) ^ r)]
    exact hscaled
  have hnat : (4 : ℚ) ^ r
      = ((∑ j ∈ Finset.range (r + 1),
            Nat.centralBinom j * Nat.centralBinom (r - j) : ℕ) : ℚ) := by
    rw [hcancel, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (Nat.centralBinom i : ℚ) * (Nat.centralBinom j : ℚ)) r]
    push_cast
    rfl
  have hfin : 4 ^ r
      = ∑ j ∈ Finset.range (r + 1),
          Nat.centralBinom j * Nat.centralBinom (r - j) := by
    exact_mod_cast hnat
  exact hfin.symm

/-- Uniform integer scaling.  For k at least 1, `rungeL k = 2^(2k-1)` and
    `rungeQ k x = rungeL k * (c_0 x^k + ... + c_k)` where
    `c_j = 2 * C(2j,j) / 4^j`; the coefficient of `x^(k-j)` is the integer
    `2^(2(k-j)) * C(2j,j)`.  This trades Jay's sharper popcount scaling
    `M_k = 2^(2k-3-s2(k-1))` (with its fractional last term) for a uniform
    formula with no floor, no theta, and no popcount; the resulting
    squeeze threshold is `x > 2^(2k-1)` instead of `x > 2^(2k-1-s2(k))`. -/
def rungeL (k : ℕ) : ℕ := 2 ^ (2 * k - 1)

def rungeQ (k x : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1),
    2 ^ (2 * (k - j)) * Nat.centralBinom j * x ^ (k - j)

/-- The discriminant polynomial value `R_k(x) = 4 * R_{2k+1}(x) - 3`,
    so that `R_{2k+1}(x) = R_3(y)` gives `(2y+1)^2 = R_k(x)`.
    Stated over the integers to keep the `-3` honest. -/
def rungeR (k : ℕ) (x : ℤ) : ℤ :=
  4 * (∑ i ∈ Finset.range (2 * k + 1), x ^ i) - 3

/-- Leading-term lower bound: `2^(2k) * x^k ≤ rungeQ k x`, i.e.
    `2 * rungeL k * x^k ≤ rungeQ k x` for k at least 1.  This is the
    bound the upper squeeze consumes. -/
theorem rungeQ_lower (k x : ℕ) :
    2 ^ (2 * k) * x ^ k ≤ rungeQ k x := by
  have h := Finset.single_le_sum
    (f := fun j => 2 ^ (2 * (k - j)) * Nat.centralBinom j * x ^ (k - j))
    (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos k))
  simpa [rungeQ] using h

/-- No square strictly between consecutive squares, integer form.
    (Same helper as chunk1; duplicated so this file is self-contained.) -/
theorem no_square_between {a t : ℤ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (h1 : a ^ 2 < t ^ 2) (h2 : t ^ 2 < (a + 1) ^ 2) : False := by
  have hlt1 : a < t := by
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_le_mul hcon hcon ht ha]
  have hlt2 : t < a + 1 := by
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_le_mul hcon hcon (by linarith) ht]
  omega

/-- Abstract squeeze interface.  The coefficient work (next chunk) must
    supply, for the given k and all sufficiently large x, the two bounds
    `hlo` and `hhi` with `a = rungeQ k x` and `t = rungeL k * (2y+1)`;
    this lemma is then the whole finish.  Keeping the interface abstract
    means the coefficient chunk and the finite-check chunk can be
    developed and checked independently. -/
theorem squeeze_false {a t : ℤ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hlo : a ^ 2 < t ^ 2) (hhi : t ^ 2 < (a + 1) ^ 2) : False :=
  no_square_between ha ht hlo hhi

/-- Finite-check interface, square test: a natural number whose
    `Nat.sqrt` does not square back to it is not a square.  For concrete
    numerals the hypothesis is `decide`-checkable with kernel Nat literal
    arithmetic; whether a whole `List.range` of such tests is feasible in
    one `decide` is a benchmark question for the check budget, not
    assumed here. -/
theorem no_sq_of_sqrt_sq_ne {N : ℕ} (h : Nat.sqrt N ^ 2 ≠ N) :
    ¬ ∃ t : ℕ, t ^ 2 = N := by
  rintro ⟨t, ht⟩
  apply h
  rw [← ht, Nat.sqrt_eq']

/-- Finite-check interface, range form: if every discriminant value
    `discr x` for `x` below the bound `B` fails the square test, then no
    solution with `x < B` exists.  The hypothesis is stated over
    `List.range B` so that, for concrete `B` and `discr`, it is a single
    decidable proposition; the alternative is `interval_cases` plus one
    square test per case. -/
theorem no_solution_below {discr : ℕ → ℕ} {B : ℕ}
    (hcheck : ∀ x ∈ List.range B, Nat.sqrt (discr x) ^ 2 ≠ discr x)
    {x y : ℕ} (hx : x < B) (h : (2 * y + 1) ^ 2 = discr x) : False :=
  no_sq_of_sqrt_sq_ne (hcheck x (List.mem_range.mpr hx)) ⟨2 * y + 1, h⟩

/-- Recovery of the k = 2 approximant in the uniform scaling:
    `rungeQ 2 x = 16 x^2 + 8 x + 6`, `rungeL 2 = 8`.  Compare Jay's
    scaling at k = 2: M = 1, P = 2x^2 + x, theta = 3/4, threshold x ≤ 4.
    The uniform scaling gives threshold x > 8 from the crude coefficient
    bound, x ≥ 5 from the exact gap `D = 160x + 28 < 2Q + 1`; either way
    chunk1's direct squeeze is sharper for k = 2, and this file does not
    reprove case35. -/
theorem rungeQ_two (x : ℕ) : rungeQ 2 x = 16 * x ^ 2 + 8 * x + 6 := by
  have h42 : Nat.choose 4 2 = 6 := by decide
  simp [rungeQ, Finset.sum_range_succ, Nat.centralBinom, h42]

theorem rungeL_two : rungeL 2 = 8 := by norm_num [rungeL]

/-- Recovery at k = 3: `rungeQ 3 x = 64 x^3 + 32 x^2 + 24 x + 20`,
    `rungeL 3 = 32`.  Jay's scaling: M = 4, P = 16x^3 + 8x^2 + 6x + 5
    (exactly chunk1's case37 polynomial, which is `rungeQ 3 x / 4`),
    theta = 1/2, threshold x ≤ 8. -/
theorem rungeQ_three (x : ℕ) :
    rungeQ 3 x = 64 * x ^ 3 + 32 * x ^ 2 + 24 * x + 20 := by
  have h42 : Nat.choose 4 2 = 6 := by decide
  have h63 : Nat.choose 6 3 = 20 := by decide
  simp [rungeQ, Finset.sum_range_succ, Nat.centralBinom, h42, h63]

theorem rungeL_three : rungeL 3 = 32 := by norm_num [rungeL]

/-- Natural-number discriminant `4 * R_{2k+1}(x) - 3` (truncated
    subtraction is harmless: the sum is at least 1).  This is the
    quantity the finite check square-tests. -/
def discrOdd (k x : ℕ) : ℕ :=
  4 * (∑ i ∈ Finset.range (2 * k + 1), x ^ i) - 3

/-- The m = 13 finite check, exactly as benchmarked by the coordinator:
    `x` ranges over `[3, 512]` only.  The endpoint x = 2 is excluded
    because it is the genuine solution 8191 (`discrOdd 6 2 = 181^2`);
    x above 512 is excluded by Jay's squeeze threshold
    `x < 1 + M_6 / (1 - theta_6) = 513`.  The hypothesis is one decidable
    proposition over `List.Ico 3 513`, to be discharged by a single
    kernel `decide` if the benchmark allows, or by the modular
    prefilter interface below if it does not. -/
theorem no_solution_m13_of_check
    (hcheck : ∀ x ∈ Finset.Icc 3 512,
      Nat.sqrt (discrOdd 6 x) ^ 2 ≠ discrOdd 6 x)
    {x y : ℕ} (hx3 : 3 ≤ x) (hx512 : x ≤ 512)
    (h : (2 * y + 1) ^ 2 = discrOdd 6 x) : False :=
  no_sq_of_sqrt_sq_ne
    (hcheck x (Finset.mem_Icc.mpr ⟨hx3, hx512⟩)) ⟨2 * y + 1, h⟩

/-- Modular prefilter interface: if `N mod m` avoids every quadratic
    residue mod `m` (the list `S`, whose completeness for concrete `m`
    is itself a small `decide`), then `N` is not a square.  Note, from
    direct computation: moduli 3, 5, 7, 11, 13 and every power of 2
    filter out nothing for `discrOdd 6 x` (the discriminant is
    1 mod 8, hence a square mod 2^n, and a residue mod p for p ≤ 13);
    moduli 17, 19, 23, 29 together cut the 510 values of x in [3, 512]
    down to 80 survivors needing the square test.  Whether the
    prefilter is worth its extraction lemmas depends on the plain
    `decide` benchmark. -/
theorem no_sq_of_mod_not_mem {N m : ℕ} {S : List ℕ} (hm : 0 < m)
    (hqr : ∀ s : ℕ, s < m → (s ^ 2) % m ∈ S) (hN : N % m ∉ S) :
    ¬ ∃ t : ℕ, t ^ 2 = N := by
  rintro ⟨t, ht⟩
  apply hN
  rw [← ht, Nat.pow_mod]
  exact hqr (t % m) (Nat.mod_lt t hm)


/- Runge chunk 2: coefficient trichotomy for the defect
     D_k(x) = L_k^2 * R_k(x) - Q_k(x)^2
   in the uniform scaling of chunk 1, the per-k ceiling
   x at most L_k = 2^(2k-1) for solutions of R_{2k+1}(x) = R_3(y)
   with k at least 2 and x at least 2, and completeness for
   m in {9, 11, 13} by finite square tests.  The ceiling is per
   fixed k only; no bound uniform in k is claimed or implied.
   The hypothesis 2 at most k is load-bearing throughout: at
   k = 1 the defect is identically zero and the ceiling is false,
   and at k = 0 the exponent 2k-1 truncates. -/

theorem rungeL_pos (k : ℕ) : 0 < rungeL k := by
  unfold rungeL
  positivity

/-- `4 * L_k^2 = 2^(4k)` for k at least 1. -/
theorem four_mul_rungeL_sq {k : ℕ} (hk : 1 ≤ k) :
    4 * rungeL k ^ 2 = 2 ^ (4 * k) := by
  unfold rungeL
  calc 4 * (2 ^ (2 * k - 1)) ^ 2 = 2 ^ (2 + (2 * k - 1) * 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    _ = 2 ^ (4 * k) := by
        rw [show 2 + (2 * k - 1) * 2 = 4 * k by omega]

/-- `2^(2k) = 2 * L_k` for k at least 1: the leading coefficient of
    `rungeQ k x` is `2 * L_k`. -/
theorem two_pow_two_mul_eq {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (2 * k) = 2 * rungeL k := by
  have h : (2 : ℕ) ^ ((2 * k - 1) + 1) = 2 * 2 ^ (2 * k - 1) :=
    pow_succ' 2 (2 * k - 1)
  rw [show (2 * k - 1) + 1 = 2 * k by omega] at h
  unfold rungeL
  exact h

/-- `C(2k,k) < L_k = 2^(2k-1)` for k at least 2, by induction from
    `Nat.succ_mul_centralBinom_succ`.  This is the positivity of the
    constant defect coefficient `e_0 = L_k^2 - C(2k,k)^2`. -/
theorem centralBinom_lt_rungeL {k : ℕ} (hk : 2 ≤ k) :
    Nat.centralBinom k < rungeL k := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    have hLsucc : rungeL (k + 1) = 4 * rungeL k := by
      unfold rungeL
      rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, pow_add]
      ring
    have hrec := Nat.succ_mul_centralBinom_succ k
    have hLpos : (0 : ℤ) < rungeL k := by exact_mod_cast rungeL_pos k
    have ihZ : (Nat.centralBinom k : ℤ) < rungeL k := by exact_mod_cast ih
    have hrecZ : ((k : ℤ) + 1) * (Nat.centralBinom (k + 1) : ℤ)
        = 2 * (2 * (k : ℤ) + 1) * (Nat.centralBinom k : ℤ) := by
      have h := congrArg (fun n : ℕ => (n : ℤ)) hrec
      push_cast at h
      linear_combination h
    have hmul : ((k : ℤ) + 1) * (Nat.centralBinom (k + 1) : ℤ)
        < ((k : ℤ) + 1) * (4 * (rungeL k : ℤ)) := by
      have hgap : (0 : ℤ) < (4 * (k : ℤ) + 2)
          * ((rungeL k : ℤ) - (Nat.centralBinom k : ℤ)) :=
        mul_pos (by positivity) (by linarith)
      nlinarith [hrecZ, hgap, hLpos]
    have hlt : (Nat.centralBinom (k + 1) : ℤ) < 4 * (rungeL k : ℤ) :=
      lt_of_mul_lt_mul_left hmul (by positivity)
    rw [hLsucc]
    exact_mod_cast hlt

/-- Truncated central-binomial convolution: the sub-sum of
    `sum over u of C_u * C_{r-u}` keeping only terms with both
    indices at most k.  For r at most k nothing is truncated and
    the sum is `4^r` by `centralBinom_convolution`; for r above k
    the u = 0 term is missing, so the sum is strictly below `4^r`,
    and for r at most 2k the u = k term survives, so it is
    positive.  This trichotomy is the whole coefficient argument. -/
def truncConv (k r : ℕ) : ℕ :=
  ∑ u ∈ Finset.range (r + 1),
    if u ≤ k ∧ r - u ≤ k then Nat.centralBinom u * Nat.centralBinom (r - u)
    else 0

theorem truncConv_eq_of_le {k r : ℕ} (hr : r ≤ k) :
    truncConv k r = 4 ^ r := by
  unfold truncConv
  rw [← centralBinom_convolution r]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.mem_range] at hu
  rw [if_pos ⟨by omega, by omega⟩]

theorem truncConv_lt_of_lt {k r : ℕ} (hr : k < r) :
    truncConv k r < 4 ^ r := by
  unfold truncConv
  rw [← centralBinom_convolution r]
  apply Finset.sum_lt_sum
  · intro u _
    split_ifs with h
    · exact le_rfl
    · exact Nat.zero_le _
  · refine ⟨0, Finset.mem_range.mpr (Nat.succ_pos r), ?_⟩
    rw [if_neg (by omega : ¬ ((0 : ℕ) ≤ k ∧ r - 0 ≤ k))]
    have hpos : 0 < Nat.centralBinom 0 * Nat.centralBinom (r - 0) :=
      mul_pos (Nat.centralBinom_pos 0) (Nat.centralBinom_pos (r - 0))
    exact hpos

theorem truncConv_pos {k r : ℕ} (h1 : k < r) (h2 : r ≤ 2 * k) :
    0 < truncConv k r := by
  unfold truncConv
  have hterm : (if k ≤ k ∧ r - k ≤ k
        then Nat.centralBinom k * Nat.centralBinom (r - k) else 0)
      ≤ ∑ u ∈ Finset.range (r + 1),
        if u ≤ k ∧ r - u ≤ k
        then Nat.centralBinom u * Nat.centralBinom (r - u) else 0 :=
    Finset.single_le_sum
      (f := fun u => if u ≤ k ∧ r - u ≤ k
        then Nat.centralBinom u * Nat.centralBinom (r - u) else 0)
      (s := Finset.range (r + 1))
      (fun u _ => Nat.zero_le _)
      (Finset.mem_range.mpr (show k < r + 1 by omega))
  rw [if_pos ⟨le_rfl, by omega⟩] at hterm
  exact lt_of_lt_of_le
    (mul_pos (Nat.centralBinom_pos k) (Nat.centralBinom_pos (r - k))) hterm

/-- The truncated convolution as a sum over its effective index
    interval, with the truncation condition discharged. -/
theorem truncConv_eq_Icc (k r : ℕ) :
    truncConv k r
      = ∑ u ∈ Finset.Icc (r - k) (min k r),
          Nat.centralBinom u * Nat.centralBinom (r - u) := by
  unfold truncConv
  symm
  calc ∑ u ∈ Finset.Icc (r - k) (min k r),
          Nat.centralBinom u * Nat.centralBinom (r - u)
      = ∑ u ∈ Finset.Icc (r - k) (min k r),
          if u ≤ k ∧ r - u ≤ k
          then Nat.centralBinom u * Nat.centralBinom (r - u) else 0 := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [Finset.mem_Icc] at hu
        rw [if_pos ⟨by omega, by omega⟩]
    _ = ∑ u ∈ Finset.range (r + 1),
          if u ≤ k ∧ r - u ≤ k
          then Nat.centralBinom u * Nat.centralBinom (r - u) else 0 := by
        apply Finset.sum_subset
        · intro u hu
          rw [Finset.mem_Icc] at hu
          exact Finset.mem_range.mpr (by omega)
        · intro u hu hnot
          rw [Finset.mem_range] at hu
          rw [Finset.mem_Icc] at hnot
          rw [if_neg]
          rintro ⟨h1, h2⟩
          exact hnot ⟨by omega, by omega⟩

/-- At r = 2k only the u = k term survives truncation. -/
theorem truncConv_two_mul (k : ℕ) :
    truncConv k (2 * k) = Nat.centralBinom k ^ 2 := by
  rw [truncConv_eq_Icc, show 2 * k - k = k by omega,
    show min k (2 * k) = k by omega, Finset.Icc_self, Finset.sum_singleton,
    show 2 * k - k = k by omega, pow_two]

/-- The coefficient of `x^a` in `rungeQ k x`, ascending form:
    `2^(2a) * C(2(k-a), k-a)` for a at most k, else 0. -/
def qcoeff (k a : ℕ) : ℕ :=
  if a ≤ k then 2 ^ (2 * a) * Nat.centralBinom (k - a) else 0

/-- The Runge approximant as a polynomial over the integers. -/
noncomputable def Qpoly (k : ℕ) : ℤ[X] :=
  ∑ a ∈ Finset.range (k + 1), monomial a (qcoeff k a : ℤ)

/-- The discriminant polynomial `R_k = 4 * sum_{i at most 2k} X^i - 3`. -/
noncomputable def Rpoly (k : ℕ) : ℤ[X] :=
  C 4 * (∑ i ∈ Finset.range (2 * k + 1), monomial i (1 : ℤ)) - C 3

/-- The defect polynomial `L_k^2 * R_k - Q_k^2`. -/
noncomputable def Dpoly (k : ℕ) : ℤ[X] :=
  C ((rungeL k : ℤ) ^ 2) * Rpoly k - Qpoly k ^ 2

theorem coeff_Qpoly (k a : ℕ) :
    (Qpoly k).coeff a = (qcoeff k a : ℤ) := by
  unfold Qpoly
  rw [finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  by_cases ha : a ≤ k
  · rw [if_pos (by omega : a < k + 1)]
  · rw [if_neg (by omega : ¬ a < k + 1)]
    unfold qcoeff
    rw [if_neg ha]
    simp

theorem coeff_Rpoly (k n : ℕ) :
    (Rpoly k).coeff n
      = if n = 0 then 1 else if n ≤ 2 * k then 4 else 0 := by
  unfold Rpoly
  rw [coeff_sub, coeff_C_mul, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range,
    coeff_C]
  split_ifs <;> omega

/-- Reindexing step: the a-indexed convolution appearing in the
    square of `Qpoly` equals the u-indexed truncated convolution
    with r = 2k - i, via u = k - a on the effective interval.
    This is the one bijection in the coefficient argument. -/
theorem conv_reindex {k i : ℕ} (hi : i ≤ 2 * k) :
    (∑ a ∈ Finset.range (i + 1),
        if a ≤ k ∧ i - a ≤ k
        then Nat.centralBinom (k - a) * Nat.centralBinom (k - (i - a))
        else 0)
      = truncConv k (2 * k - i) := by
  set r := 2 * k - i with hr
  have hLHS : (∑ a ∈ Finset.range (i + 1),
        if a ≤ k ∧ i - a ≤ k
        then Nat.centralBinom (k - a) * Nat.centralBinom (k - (i - a))
        else 0)
      = ∑ a ∈ Finset.Icc (i - k) (min i k),
          Nat.centralBinom (k - a) * Nat.centralBinom (k - (i - a)) := by
    symm
    calc ∑ a ∈ Finset.Icc (i - k) (min i k),
            Nat.centralBinom (k - a) * Nat.centralBinom (k - (i - a))
        = ∑ a ∈ Finset.Icc (i - k) (min i k),
            if a ≤ k ∧ i - a ≤ k
            then Nat.centralBinom (k - a) * Nat.centralBinom (k - (i - a))
            else 0 := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.mem_Icc] at ha
          rw [if_pos ⟨by omega, by omega⟩]
      _ = ∑ a ∈ Finset.range (i + 1),
            if a ≤ k ∧ i - a ≤ k
            then Nat.centralBinom (k - a) * Nat.centralBinom (k - (i - a))
            else 0 := by
          apply Finset.sum_subset
          · intro a ha
            rw [Finset.mem_Icc] at ha
            exact Finset.mem_range.mpr (by omega)
          · intro a ha hnot
            rw [Finset.mem_range] at ha
            rw [Finset.mem_Icc] at hnot
            rw [if_neg]
            rintro ⟨h1, h2⟩
            exact hnot ⟨by omega, by omega⟩
  rw [hLHS, truncConv_eq_Icc]
  have himage : (Finset.Icc (i - k) (min i k)).image (fun a => k - a)
      = Finset.Icc (r - k) (min k r) := by
    ext u
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
      constructor <;> omega
    · rintro ⟨hu1, hu2⟩
      exact ⟨k - u, ⟨by omega, by omega⟩, by omega⟩
  have hinj : ∀ a ∈ Finset.Icc (i - k) (min i k),
      ∀ b ∈ Finset.Icc (i - k) (min i k), k - a = k - b → a = b := by
    intro a ha b hb hab
    rw [Finset.mem_Icc] at ha hb
    omega
  calc ∑ a ∈ Finset.Icc (i - k) (min i k),
          Nat.centralBinom (k - a) * Nat.centralBinom (k - (i - a))
      = ∑ a ∈ Finset.Icc (i - k) (min i k),
          Nat.centralBinom (k - a) * Nat.centralBinom (r - (k - a)) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mem_Icc] at ha
        rw [show k - (i - a) = r - (k - a) by omega]
    _ = ∑ u ∈ (Finset.Icc (i - k) (min i k)).image (fun a => k - a),
          Nat.centralBinom u * Nat.centralBinom (r - u) :=
        (Finset.sum_image (g := fun a => k - a)
          (f := fun u => Nat.centralBinom u * Nat.centralBinom (r - u))
          (s := Finset.Icc (i - k) (min i k))
          (fun a ha b hb hab => hinj a (by simpa using ha) b (by simpa using hb) hab)).symm
    _ = ∑ u ∈ Finset.Icc (r - k) (min k r),
          Nat.centralBinom u * Nat.centralBinom (r - u) := by
        rw [himage]

/-- Coefficient of `Q_k^2` at i at most 2k: `2^(2i)` times the
    truncated convolution at r = 2k - i. -/
theorem coeff_Qpoly_sq {k i : ℕ} (hi : i ≤ 2 * k) :
    (Qpoly k ^ 2).coeff i
      = (2 : ℤ) ^ (2 * i) * (truncConv k (2 * k - i) : ℤ) := by
  have h1 : (Qpoly k ^ 2).coeff i
      = ∑ a ∈ Finset.range (i + 1),
          (Qpoly k).coeff a * (Qpoly k).coeff (i - a) := by
    rw [pow_two, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => (Qpoly k).coeff a * (Qpoly k).coeff b) i]
  rw [h1, ← conv_reindex hi, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mem_range] at ha
  rw [coeff_Qpoly, coeff_Qpoly]
  by_cases hcond : a ≤ k ∧ i - a ≤ k
  · rw [if_pos hcond]
    unfold qcoeff
    rw [if_pos hcond.1, if_pos hcond.2]
    push_cast
    have hexp : (2 : ℤ) ^ (2 * a) * (2 : ℤ) ^ (2 * (i - a))
        = (2 : ℤ) ^ (2 * i) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination
      (Nat.centralBinom (k - a) : ℤ)
        * (Nat.centralBinom (k - (i - a)) : ℤ) * hexp
  · simp only [if_neg hcond, Nat.cast_zero, mul_zero]
    unfold qcoeff
    by_cases ha1 : a ≤ k
    · rw [if_pos ha1, if_neg (fun h2 => hcond ⟨ha1, h2⟩)]
      simp
    · rw [if_neg ha1]
      simp

/-- Coefficient of `Q_k^2` above degree 2k vanishes. -/
theorem coeff_Qpoly_sq_eq_zero {k i : ℕ} (hi : 2 * k < i) :
    (Qpoly k ^ 2).coeff i = 0 := by
  rw [pow_two, coeff_mul]
  apply Finset.sum_eq_zero
  intro ab hab
  have hab : ab.1 + ab.2 = i := mem_antidiagonal.mp hab
  rw [coeff_Qpoly, coeff_Qpoly]
  unfold qcoeff
  by_cases h1 : ab.1 ≤ k
  · rw [if_pos h1, if_neg (by omega : ¬ ab.2 ≤ k)]
    simp
  · rw [if_neg h1]
    simp

/-- Defect coefficients: `e_0 = L_k^2 - C(2k,k)^2` and, for i at
    least 1, `e_i = 2^(4k) - 2^(2i) * truncConv k (2k-i)`, the
    latter being `4 * L_k^2` minus the `Q_k^2` coefficient. -/
def rungeE (k i : ℕ) : ℕ :=
  if i = 0 then rungeL k ^ 2 - Nat.centralBinom k ^ 2
  else 2 ^ (4 * k) - 2 ^ (2 * i) * truncConv k (2 * k - i)

/-- For i below k the `Q_k^2` coefficient is strictly below
    `2^(4k) = 4 * L_k^2`: truncation at r = 2k - i above k loses
    the u = 0 term. -/
theorem two_pow_mul_truncConv_lt {k i : ℕ} (hi : i < k) :
    2 ^ (2 * i) * truncConv k (2 * k - i) < 2 ^ (4 * k) := by
  have htrunc : truncConv k (2 * k - i) < 4 ^ (2 * k - i) :=
    truncConv_lt_of_lt (by omega)
  have hmul : 2 ^ (2 * i) * truncConv k (2 * k - i)
      < 2 ^ (2 * i) * 4 ^ (2 * k - i) :=
    mul_lt_mul_of_pos_left htrunc (by positivity)
  refine lt_of_lt_of_eq hmul ?_
  rw [show (4 : ℕ) ^ (2 * k - i) = 2 ^ (2 * (2 * k - i)) by
    rw [pow_mul]; norm_num, ← pow_add]
  congr 1
  omega

/-- Trichotomy, lower part: every defect coefficient below degree
    k is positive, for k at least 2.  At i = 0 this is
    `C(2k,k) < L_k`; for 1 at most i below k it is the strict
    truncation inequality. -/
theorem rungeE_pos {k i : ℕ} (hk : 2 ≤ k) (hi : i < k) :
    0 < rungeE k i := by
  unfold rungeE
  by_cases hi0 : i = 0
  · rw [if_pos hi0]
    apply Nat.sub_pos_of_lt
    exact pow_lt_pow_left₀ (centralBinom_lt_rungeL hk) (Nat.zero_le _) (by norm_num)
  · rw [if_neg hi0]
    exact Nat.sub_pos_of_lt (two_pow_mul_truncConv_lt hi)

/-- Trichotomy, upper part: every defect coefficient below degree
    k is strictly below `4 * L_k^2`, for k at least 2.  At i = 0
    the coefficient is below `L_k^2`; for i at least 1 the
    subtracted convolution term is positive. -/
theorem rungeE_lt {k i : ℕ} (hk : 2 ≤ k) (hi : i < k) :
    rungeE k i < 4 * rungeL k ^ 2 := by
  have hLpos := rungeL_pos k
  unfold rungeE
  by_cases hi0 : i = 0
  · rw [if_pos hi0]
    have h1 : rungeL k ^ 2 - Nat.centralBinom k ^ 2 < rungeL k ^ 2 :=
      Nat.sub_lt (pow_pos hLpos 2)
        (pow_pos (Nat.centralBinom_pos k) 2)
    have h2 : rungeL k ^ 2 < 4 * rungeL k ^ 2 := by
      have hpos : 0 < rungeL k ^ 2 := pow_pos hLpos 2
      omega
    exact lt_trans h1 h2
  · rw [if_neg hi0, four_mul_rungeL_sq (by omega : 1 ≤ k)]
    apply Nat.sub_lt (by positivity)
    apply mul_pos (by positivity)
    exact truncConv_pos (by omega) (by omega)

/-- Coefficient trichotomy assembled: for k at least 2 the defect
    polynomial is exactly the sum of its below-degree-k terms.
    Coefficients at i in [k, 2k] vanish because the convolution
    there is untruncated and equals `4^(2k-i)`, making the
    `Q_k^2` coefficient exactly `2^(4k) = 4 * L_k^2`; coefficients
    above 2k vanish by degree. -/
theorem Dpoly_eq_sum {k : ℕ} (hk : 2 ≤ k) :
    Dpoly k = ∑ i ∈ Finset.range k, monomial i (rungeE k i : ℤ) := by
  ext n
  have hcoeffD : (Dpoly k).coeff n
      = (rungeL k : ℤ) ^ 2 * (Rpoly k).coeff n - (Qpoly k ^ 2).coeff n := by
    unfold Dpoly
    rw [coeff_sub, coeff_C_mul]
  have hcoeffRHS : (∑ i ∈ Finset.range k, monomial i (rungeE k i : ℤ)).coeff n
      = if n < k then (rungeE k n : ℤ) else 0 := by
    rw [finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  rw [hcoeffD, hcoeffRHS, coeff_Rpoly]
  by_cases hn : n < k
  · rw [if_pos hn]
    by_cases hn0 : n = 0
    · subst hn0
      rw [if_pos rfl, coeff_Qpoly_sq (by omega : 0 ≤ 2 * k)]
      simp only [mul_one, mul_zero, pow_zero, one_mul, Nat.sub_zero]
      rw [truncConv_two_mul]
      unfold rungeE
      rw [if_pos rfl]
      have hle : Nat.centralBinom k ^ 2 ≤ rungeL k ^ 2 :=
        le_of_lt (pow_lt_pow_left₀ (centralBinom_lt_rungeL hk)
          (Nat.zero_le _) (by norm_num))
      rw [Nat.cast_sub hle]
      push_cast
      ring
    · rw [if_neg hn0, if_pos (by omega : n ≤ 2 * k),
        coeff_Qpoly_sq (by omega : n ≤ 2 * k)]
      unfold rungeE
      rw [if_neg hn0]
      have hle : 2 ^ (2 * n) * truncConv k (2 * k - n) ≤ 2 ^ (4 * k) :=
        le_of_lt (two_pow_mul_truncConv_lt hn)
      rw [Nat.cast_sub hle]
      push_cast
      have h4 : (4 : ℤ) * (rungeL k : ℤ) ^ 2 = (2 : ℤ) ^ (4 * k) := by
        have h := four_mul_rungeL_sq (show 1 ≤ k by omega)
        have h' := congrArg (fun m : ℕ => (m : ℤ)) h
        push_cast at h'
        linear_combination h'
      linarith [h4]
  · rw [if_neg hn]
    by_cases hn2 : n ≤ 2 * k
    · have hn0 : n ≠ 0 := by omega
      rw [if_neg hn0, if_pos hn2, coeff_Qpoly_sq hn2,
        truncConv_eq_of_le (by omega : 2 * k - n ≤ k)]
      have hpow : (2 : ℤ) ^ (2 * n) * ((4 ^ (2 * k - n) : ℕ) : ℤ)
          = (2 : ℤ) ^ (4 * k) := by
        push_cast
        rw [show (4 : ℤ) ^ (2 * k - n) = (2 : ℤ) ^ (2 * (2 * k - n)) by
          rw [pow_mul]; norm_num, ← pow_add]
        congr 1
        omega
      have h4 : (4 : ℤ) * (rungeL k : ℤ) ^ 2 = (2 : ℤ) ^ (4 * k) := by
        have h := four_mul_rungeL_sq (show 1 ≤ k by omega)
        have h' := congrArg (fun m : ℕ => (m : ℤ)) h
        push_cast at h'
        linear_combination h'
      rw [hpow]
      linarith [h4]
    · have hn0 : n ≠ 0 := by omega
      rw [if_neg hn0, if_neg hn2, coeff_Qpoly_sq_eq_zero (by omega)]
      simp

/-- Evaluation of `Qpoly` recovers `rungeQ`, by reflecting the
    ascending sum to the descending definition of chunk 1. -/
theorem eval_Qpoly (k x : ℕ) :
    (Qpoly k).eval (x : ℤ) = (rungeQ k x : ℤ) := by
  have hnat : rungeQ k x
      = ∑ a ∈ Finset.range (k + 1),
          2 ^ (2 * a) * Nat.centralBinom (k - a) * x ^ a := by
    unfold rungeQ
    rw [← Finset.sum_range_reflect
      (fun a => 2 ^ (2 * a) * Nat.centralBinom (k - a) * x ^ a) (k + 1)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega]
  unfold Qpoly
  rw [hnat]
  push_cast
  rw [eval_finsetSum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mem_range] at ha
  unfold qcoeff
  rw [if_pos (by omega : a ≤ k)]
  simp only [eval_monomial]
  push_cast
  ring

theorem eval_Rpoly (k x : ℕ) :
    (Rpoly k).eval (x : ℤ) = rungeR k (x : ℤ) := by
  unfold Rpoly rungeR
  simp [eval_finsetSum, eval_monomial]

/-- The defect value `D_k(x) = L_k^2 * R_k(x) - Q_k(x)^2`. -/
def rungeD (k x : ℕ) : ℤ :=
  (rungeL k : ℤ) ^ 2 * rungeR k (x : ℤ) - (rungeQ k x : ℤ) ^ 2

theorem rungeD_eq_sum {k : ℕ} (hk : 2 ≤ k) (x : ℕ) :
    rungeD k x
      = ∑ i ∈ Finset.range k, (rungeE k i : ℤ) * (x : ℤ) ^ i := by
  have h := congrArg (fun p : ℤ[X] => p.eval (x : ℤ)) (Dpoly_eq_sum hk)
  simp only [Dpoly, eval_sub, eval_mul, eval_pow, eval_C, eval_Rpoly,
    eval_Qpoly, eval_finsetSum, eval_monomial] at h
  unfold rungeD
  exact h

/-- Lower squeeze: `Q_k(x)^2 < L_k^2 * R_k(x)` for k at least 2
    and x at least 1, since every defect coefficient below degree
    k is positive and the i = 1 term is present. -/
theorem rungeD_pos {k x : ℕ} (hk : 2 ≤ k) (hx : 1 ≤ x) :
    0 < rungeD k x := by
  rw [rungeD_eq_sum hk]
  have hterm : (rungeE k 1 : ℤ) * (x : ℤ) ^ 1
      ≤ ∑ i ∈ Finset.range k, (rungeE k i : ℤ) * (x : ℤ) ^ i :=
    Finset.single_le_sum
      (f := fun i => (rungeE k i : ℤ) * (x : ℤ) ^ i)
      (s := Finset.range k)
      (fun i _ => mul_nonneg (by exact_mod_cast Nat.zero_le _)
        (by positivity))
      (Finset.mem_range.mpr (show 1 < k by omega))
  have hpos : (0 : ℤ) < (rungeE k 1 : ℤ) * (x : ℤ) ^ 1 := by
    apply mul_pos
    · exact_mod_cast rungeE_pos hk (by omega)
    · simp only [pow_one]
      exact_mod_cast hx
  exact lt_of_lt_of_le hpos hterm

/-- Upper squeeze: `D_k(x) < 2 * Q_k(x) + 1` once x exceeds the
    uniform threshold `L_k = 2^(2k-1)`, for k at least 2.  Proof:
    each defect coefficient is below `4 * L_k^2`, so
    `D_k(x) < 4 * L_k^2 * sum_{i below k} x^i`; with `L_k` at most
    `x - 1` the geometric sum bound gives at most
    `4 * L_k * (x^k - 1)`, below `4 * L_k * x^k`, which is at most
    `2 * Q_k(x)` by the leading-term bound.  One strict step is
    kept at each end; in fact there is slack, but the threshold
    stated is exactly what this coefficient bound gives. -/
theorem rungeD_lt {k x : ℕ} (hk : 2 ≤ k) (hx : rungeL k < x) :
    rungeD k x < 2 * (rungeQ k x : ℤ) + 1 := by
  have hLpos : (0 : ℤ) < rungeL k := by exact_mod_cast rungeL_pos k
  have hxZ : (rungeL k : ℤ) < x := by exact_mod_cast hx
  rw [rungeD_eq_sum hk]
  have hDlt : (∑ i ∈ Finset.range k, (rungeE k i : ℤ) * (x : ℤ) ^ i)
      < 4 * (rungeL k : ℤ) ^ 2 * ∑ i ∈ Finset.range k, (x : ℤ) ^ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro i hi
      rw [Finset.mem_range] at hi
      have hei : (rungeE k i : ℤ) ≤ 4 * (rungeL k : ℤ) ^ 2 := by
        have h := le_of_lt (rungeE_lt hk hi)
        have h' : ((rungeE k i : ℕ) : ℤ) ≤ ((4 * rungeL k ^ 2 : ℕ) : ℤ) := by
          exact_mod_cast h
        push_cast at h'
        linarith [h']
      exact mul_le_mul_of_nonneg_right hei (by positivity)
    · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [pow_zero, mul_one]
      have h := rungeE_lt hk (show 0 < k by omega)
      have h' : ((rungeE k 0 : ℕ) : ℤ) < ((4 * rungeL k ^ 2 : ℕ) : ℤ) := by
        exact_mod_cast h
      push_cast at h'
      linarith [h']
  have hSnn : (0 : ℤ) ≤ ∑ i ∈ Finset.range k, (x : ℤ) ^ i :=
    Finset.sum_nonneg (fun i _ => by positivity)
  have hgeom : (∑ i ∈ Finset.range k, (x : ℤ) ^ i) * ((x : ℤ) - 1)
      = (x : ℤ) ^ k - 1 := geom_sum_mul (x : ℤ) k
  have hLS : (rungeL k : ℤ) * ∑ i ∈ Finset.range k, (x : ℤ) ^ i
      ≤ (x : ℤ) ^ k - 1 := by
    calc (rungeL k : ℤ) * ∑ i ∈ Finset.range k, (x : ℤ) ^ i
        ≤ ((x : ℤ) - 1) * ∑ i ∈ Finset.range k, (x : ℤ) ^ i :=
          mul_le_mul_of_nonneg_right (by linarith) hSnn
      _ = (x : ℤ) ^ k - 1 := by
          rw [mul_comm]; exact hgeom
  have hQ : 2 * (rungeL k : ℤ) * (x : ℤ) ^ k ≤ (rungeQ k x : ℤ) := by
    have h := rungeQ_lower k x
    rw [two_pow_two_mul_eq (by omega : 1 ≤ k)] at h
    have h' : (((2 * rungeL k) * x ^ k : ℕ) : ℤ) ≤ (rungeQ k x : ℤ) := by
      exact_mod_cast h
    push_cast at h'
    linarith [h']
  have hstep : 4 * (rungeL k : ℤ) ^ 2 * ∑ i ∈ Finset.range k, (x : ℤ) ^ i
      ≤ 4 * (rungeL k : ℤ) * ((x : ℤ) ^ k - 1) := by
    have h := mul_le_mul_of_nonneg_left hLS
      (show (0 : ℤ) ≤ 4 * (rungeL k : ℤ) by linarith)
    linarith [h]
  linarith [hDlt, hstep, hQ, hLpos]

/-- Repunit, as in chunk 1 and upstream: sum of the first
    `digits` powers of `base`. -/
def repunit (base digits : ℕ) : ℕ :=
  ∑ i ∈ Finset.range digits, base ^ i

theorem repunit_three (y : ℕ) : repunit y 3 = y ^ 2 + y + 1 := by
  simp only [repunit, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- Completing the square over the integers:
    `R_{2k+1}(x) = R_3(y)` gives `(2y+1)^2 = R_k(x)`. -/
theorem sq_eq_rungeR_of_repunit {k x y : ℕ}
    (h : repunit x (2 * k + 1) = repunit y 3) :
    (2 * (y : ℤ) + 1) ^ 2 = rungeR k (x : ℤ) := by
  have hsum : (∑ i ∈ Finset.range (2 * k + 1), (x : ℤ) ^ i)
      = (y : ℤ) ^ 2 + (y : ℤ) + 1 := by
    have h' := congrArg (fun n : ℕ => (n : ℤ)) h
    rw [repunit_three] at h'
    unfold repunit at h'
    push_cast at h'
    linear_combination h'
  unfold rungeR
  linear_combination -4 * hsum

/-- Completing the square over the naturals:
    `R_{2k+1}(x) = R_3(y)` gives `(2y+1)^2 = discrOdd k x`, the
    form the finite square test consumes. -/
theorem sq_eq_discrOdd_of_repunit {k x y : ℕ}
    (h : repunit x (2 * k + 1) = repunit y 3) :
    (2 * y + 1) ^ 2 = discrOdd k x := by
  have hsum : (∑ i ∈ Finset.range (2 * k + 1), x ^ i)
      = y ^ 2 + y + 1 := by
    have h' := h
    rw [repunit_three] at h'
    unfold repunit at h'
    exact h'
  have h4 : 4 * (∑ i ∈ Finset.range (2 * k + 1), x ^ i)
      = (2 * y + 1) ^ 2 + 3 := by
    rw [hsum]; ring
  unfold discrOdd
  omega

/-- Per-k ceiling, uniform scaling: for k at least 2, a solution
    of `R_{2k+1}(x) = R_3(y)` with x at least 2 has
    `x at most L_k = 2^(2k-1)`.  Above the threshold the integer
    `L_k * (2y+1)` would lie strictly between the consecutive
    integers `Q_k(x)` and `Q_k(x) + 1` after squaring.  No bound
    uniform in k is asserted. -/
theorem runge_ceiling {k x y : ℕ} (hk : 2 ≤ k) (hx : 2 ≤ x)
    (h : repunit x (2 * k + 1) = repunit y 3) :
    x ≤ rungeL k := by
  by_contra hcon
  have hxL : rungeL k < x := lt_of_not_ge hcon
  have hsq := sq_eq_rungeR_of_repunit h
  have ht2 : ((rungeL k : ℤ) * (2 * (y : ℤ) + 1)) ^ 2
      = (rungeL k : ℤ) ^ 2 * rungeR k (x : ℤ) := by
    rw [← hsq]; ring
  have hDpos := rungeD_pos hk (by omega : 1 ≤ x)
  have hDlt := rungeD_lt hk hxL
  unfold rungeD at hDpos hDlt
  apply squeeze_false (a := (rungeQ k x : ℤ))
    (t := (rungeL k : ℤ) * (2 * (y : ℤ) + 1))
  · positivity
  · have hLpos : (0 : ℤ) ≤ rungeL k := by exact_mod_cast Nat.zero_le _
    have hypos : (0 : ℤ) ≤ 2 * (y : ℤ) + 1 := by positivity
    exact mul_nonneg hLpos hypos
  · linarith [ht2, hDpos]
  · have hexpand : ((rungeQ k x : ℤ) + 1) ^ 2
        = (rungeQ k x : ℤ) ^ 2 + 2 * (rungeQ k x : ℤ) + 1 := by ring
    linarith [ht2, hDlt, hexpand]

/-- Finite-check interface at fixed k: ceiling plus a square test
    over x in [2, B], where B is any bound at least `L_k`, rules
    out all solutions with x at least 2. -/
theorem no_solution_of_check {k B : ℕ} (hk : 2 ≤ k) (hB : rungeL k ≤ B)
    (hcheck : ∀ x ∈ Finset.Icc 2 B,
      Nat.sqrt (discrOdd k x) ^ 2 ≠ discrOdd k x)
    {x y : ℕ} (hx : 2 ≤ x)
    (h : repunit x (2 * k + 1) = repunit y 3) : False := by
  have hxB : x ≤ B := le_trans (runge_ceiling hk hx h) hB
  exact no_sq_of_sqrt_sq_ne
    (hcheck x (Finset.mem_Icc.mpr ⟨hx, hxB⟩))
    ⟨2 * y + 1, sq_eq_discrOdd_of_repunit h⟩

/-- The m = 13 interface in uniform scaling: ceiling
    `x at most L_6 = 2048`, square test over [3, 2048], and the
    surviving x = 2 case is the classification `x = 2, y = 90`
    (the number 8191), not a no-solution statement.  This replaces
    the chunk 1 interface, whose range [3, 512] came from the
    sharper popcount scaling and is not available here. -/
theorem case313_of_check
    (hcheck : ∀ x ∈ Finset.Icc 3 2048,
      Nat.sqrt (discrOdd 6 x) ^ 2 ≠ discrOdd 6 x)
    {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y)
    (h : repunit x 13 = repunit y 3) : x = 2 ∧ y = 90 := by
  have h13 : (13 : ℕ) = 2 * 6 + 1 := by norm_num
  rw [h13] at h
  have hxle : x ≤ 2048 := by
    have hceil := runge_ceiling (k := 6) (by norm_num) hx h
    have hL : rungeL 6 = 2048 := by norm_num [rungeL]
    omega
  by_cases hx2 : x = 2
  · subst hx2
    have hdisc : (2 * y + 1) ^ 2 = discrOdd 6 2 :=
      sq_eq_discrOdd_of_repunit h
    have hval : discrOdd 6 2 = 181 ^ 2 := by decide +kernel
    have hsqrt := congrArg Nat.sqrt (hdisc.trans hval)
    rw [Nat.sqrt_eq', Nat.sqrt_eq'] at hsqrt
    exact ⟨rfl, by omega⟩
  · exfalso
    exact no_sq_of_sqrt_sq_ne
      (hcheck x (Finset.mem_Icc.mpr ⟨by omega, hxle⟩))
      ⟨2 * y + 1, sq_eq_discrOdd_of_repunit h⟩

/- Finite square tests, isolated at the end of the file so that
   the kernel computation is easy to split out if it proves slow.
   Ranges are exactly the uniform ceilings: m = 9 (k = 4) needs
   x in [2, 128], m = 11 (k = 5) needs x in [2, 512], and
   m = 13 (k = 6) needs x in [3, 2048] with x = 2 the genuine
   solution.  Kernel decision over x only, as benchmarked for the
   smaller m = 13 range in bench13.lean. -/

set_option maxRecDepth 10000 in
theorem check_m9 :
    ∀ x ∈ Finset.Icc 2 128,
      Nat.sqrt (discrOdd 4 x) ^ 2 ≠ discrOdd 4 x := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem check_m11 :
    ∀ x ∈ Finset.Icc 2 512,
      Nat.sqrt (discrOdd 5 x) ^ 2 ≠ discrOdd 5 x := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem check_m13 :
    ∀ x ∈ Finset.Icc 3 2048,
      Nat.sqrt (discrOdd 6 x) ^ 2 ≠ discrOdd 6 x := by
  decide +kernel

/-- m = 9 completeness: `R_9(x) = R_3(y)` has no solutions with
    x, y at least 2. -/
theorem case39 : ∀ x y : ℕ, 2 ≤ x → 2 ≤ y →
    repunit x 9 = repunit y 3 → False := by
  intro x y hx hy h
  have h9 : (9 : ℕ) = 2 * 4 + 1 := by norm_num
  rw [h9] at h
  exact no_solution_of_check (k := 4) (B := 128) (by norm_num)
    (by norm_num [rungeL]) check_m9 hx h

/-- m = 11 completeness: `R_11(x) = R_3(y)` has no solutions with
    x, y at least 2. -/
theorem case311 : ∀ x y : ℕ, 2 ≤ x → 2 ≤ y →
    repunit x 11 = repunit y 3 → False := by
  intro x y hx hy h
  have h11 : (11 : ℕ) = 2 * 5 + 1 := by norm_num
  rw [h11] at h
  exact no_solution_of_check (k := 5) (B := 512) (by norm_num)
    (by norm_num [rungeL]) check_m11 hx h

/-- m = 13 completeness: `R_13(x) = R_3(y)` with x, y at least 2
    forces `x = 2, y = 90`, the number 8191. -/
theorem case313 : ∀ x y : ℕ, 2 ≤ x → 2 ≤ y →
    repunit x 13 = repunit y 3 → x = 2 ∧ y = 90 :=
  fun x y hx hy h => case313_of_check check_m13 hx hy h


end GoormaghtighRunge

namespace OMArnGoormaghtighR1H1R2H1

open Finset

/-- `ω ^ j = (AB j).1 + (AB j).2 * ω` for `ω = (1 + √-7)/2`, which satisfies `ω ^ 2 = ω - 2`. -/
def AB : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | j + 1 => (-2 * (AB j).2, (AB j).1 + (AB j).2)

/-- The rational coordinate of `ω ^ j`. -/
def A (j : ℕ) : ℤ := (AB j).1

/-- The `ω`-coordinate of `ω ^ j`. -/
def B (j : ℕ) : ℤ := (AB j).2

theorem A_zero : A 0 = 1 := rfl

theorem B_zero : B 0 = 0 := rfl

theorem A_succ (j : ℕ) : A (j + 1) = -2 * B j := rfl

theorem B_succ (j : ℕ) : B (j + 1) = A j + B j := rfl

theorem B_two_step (j : ℕ) : B (j + 2) = -2 * B j + B (j + 1) := by
  rw [show j + 2 = (j + 1) + 1 by ring, B_succ, A_succ]

/-- Descent: a primitive element `x + yω` of norm `2^j` is `±ω^j` or `±conj(ω)^j`, where
`conj(ω)^j = (A j + B j) - B j ω`. -/
theorem descent (j : ℕ) : ∀ x y : ℤ, x ^ 2 + x * y + 2 * y ^ 2 = 2 ^ j → (x % 2 = 1 ∨ y % 2 = 1) →
    (x = A j ∧ y = B j) ∨ (x = -A j ∧ y = -B j) ∨ (x = A j + B j ∧ y = -B j) ∨
      (x = -(A j + B j) ∧ y = B j) := by
  induction j with
  | zero =>
    intro x y h _
    have hy1 : y < 1 := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
    have hy2 : -1 < y := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
    have hy : y = 0 := by omega
    subst hy
    have hx : (x - 1) * (x + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hx with hx | hx
    · left
      rw [A_zero, B_zero]
      constructor <;> omega
    · right; left
      rw [A_zero, B_zero]
      constructor <;> omega
  | succ j ih =>
    intro x y h hodd
    have h' : x ^ 2 + x * y + 2 * y ^ 2 = 2 * 2 ^ j := by rw [h]; ring
    have hev : Even (x * (x + y)) := ⟨2 ^ j - y ^ 2, by linear_combination h'⟩
    rcases Int.even_mul.mp hev with ⟨c, hc⟩ | ⟨d, hd⟩
    · -- `x = 2c`, so `x + yω = ω (u + vω)` with `u = y + c`, `v = -c`
      have hN : (y + c) ^ 2 + (y + c) * (-c) + 2 * (-c) ^ 2 = 2 ^ j := by
        have h2 : 2 * ((y + c) ^ 2 + (y + c) * (-c) + 2 * (-c) ^ 2) = 2 * 2 ^ j := by
          rw [← h', hc]; ring
        linarith
      have hodd' : (y + c) % 2 = 1 ∨ (-c) % 2 = 1 := by omega
      rcases ih (y + c) (-c) hN hodd' with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · left
        rw [A_succ, B_succ]
        constructor <;> omega
      · right; left
        rw [A_succ, B_succ]
        constructor <;> omega
      · cases j with
        | zero =>
          left
          simp only [A_succ, B_succ, A_zero, B_zero] at hu hv ⊢
          constructor <;> omega
        | succ j =>
          exfalso
          rw [A_succ] at hu
          omega
      · cases j with
        | zero =>
          right; left
          simp only [A_succ, B_succ, A_zero, B_zero] at hu hv ⊢
          constructor <;> omega
        | succ j =>
          exfalso
          rw [A_succ] at hu
          omega
    · -- `x + y = 2d`, so `x + yω = conj(ω) (u + vω)` with `u = -y`, `v = d`
      have hN : (-y) ^ 2 + (-y) * d + 2 * d ^ 2 = 2 ^ j := by
        have h2 : 2 * ((-y) ^ 2 + (-y) * d + 2 * d ^ 2) = 2 * 2 ^ j := by
          rw [← h']
          have hx : x = d + d - y := by linarith
          rw [hx]; ring
        linarith
      have hodd' : (-y) % 2 = 1 ∨ d % 2 = 1 := by omega
      rcases ih (-y) d hN hodd' with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · cases j with
        | zero =>
          right; right; left
          simp only [A_succ, B_succ, A_zero, B_zero] at hu hv ⊢
          constructor <;> omega
        | succ j =>
          exfalso
          rw [A_succ] at hu
          omega
      · cases j with
        | zero =>
          right; right; right
          simp only [A_succ, B_succ, A_zero, B_zero] at hu hv ⊢
          constructor <;> omega
        | succ j =>
          exfalso
          rw [A_succ] at hu
          omega
      · right; right; left
        rw [A_succ, B_succ]
        constructor <;> omega
      · right; right; right
        rw [A_succ, B_succ]
        constructor <;> omega

/-- Modulo 4, `B` alternates between `1` (even index) and `3` (odd index) from index 2 on. -/
theorem B_mod (i : ℕ) : B (2 * i + 2) % 4 = 1 ∧ B (2 * i + 2 + 1) % 4 = 3 := by
  induction i with
  | zero => exact ⟨by decide, by decide⟩
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 : B (2 * (i + 1) + 2) = -2 * B (2 * i + 2) + B (2 * i + 2 + 1) := by
      rw [show 2 * (i + 1) + 2 = 2 * i + 2 + 2 by ring]
      exact B_two_step _
    have e2 : B (2 * (i + 1) + 2 + 1) = -2 * B (2 * i + 2 + 1) + B (2 * (i + 1) + 2) := by
      rw [show 2 * (i + 1) + 2 + 1 = 2 * i + 2 + 1 + 2 by ring, B_two_step,
        show 2 * i + 2 + 1 + 1 = 2 * (i + 1) + 2 by ring]
    rw [e2, e1]
    constructor <;> omega

/-- The odd-index part of the binomial expansion of `(1 + √-7)^k`. -/
def fS (j : ℕ) : ℤ := if j % 2 = 1 then (-7) ^ (j / 2) else 0

/-- The even-index part of the binomial expansion of `(1 + √-7)^k`. -/
def fT (j : ℕ) : ℤ := if j % 2 = 0 then (-7) ^ (j / 2) else 0

/-- `(1 + √-7)^k = T k + S k √-7`. -/
def S (k : ℕ) : ℤ := ∑ j ∈ range (k + 1), (k.choose j : ℤ) * fS j

/-- `(1 + √-7)^k = T k + S k √-7`. -/
def T (k : ℕ) : ℤ := ∑ j ∈ range (k + 1), (k.choose j : ℤ) * fT j

theorem fS_succ (j : ℕ) : fS (j + 1) = fT j := by
  unfold fS fT
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · rw [if_pos (by omega), if_pos (by omega), show (2 * i + 1) / 2 = i by omega,
      show 2 * i / 2 = i by omega]
  · rw [if_neg (by omega), if_neg (by omega)]

theorem fT_succ (j : ℕ) : fT (j + 1) = -7 * fS j := by
  unfold fS fT
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · rw [if_neg (by omega), if_neg (by omega)]
    ring
  · rw [if_pos (by omega), if_pos (by omega), show (2 * i + 1 + 1) / 2 = i + 1 by omega,
      show (2 * i + 1) / 2 = i by omega, pow_succ]
    ring

/-- Pascal's rule for weighted binomial sums. -/
theorem pascal (f : ℕ → ℤ) (k : ℕ) :
    ∑ j ∈ range (k + 1 + 1), ((k + 1).choose j : ℤ) * f j =
      ∑ j ∈ range (k + 1), (k.choose j : ℤ) * f j +
        ∑ j ∈ range (k + 1), (k.choose j : ℤ) * f (j + 1) := by
  rw [sum_range_succ' _ (k + 1)]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib, Nat.choose_zero_right,
    Nat.cast_one, one_mul]
  have hlast : ((k.choose (k + 1) : ℕ) : ℤ) = 0 := by
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have e := sum_range_succ' (fun j => (k.choose j : ℤ) * f j) (k + 1)
  have e2 := sum_range_succ (fun j => (k.choose j : ℤ) * f j) (k + 1)
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul] at e
  simp only [hlast, zero_mul, add_zero] at e2
  linarith

theorem S_succ (k : ℕ) : S (k + 1) = S k + T k := by
  unfold S T
  rw [pascal]
  congr 1
  exact sum_congr rfl (fun j _ => by rw [fS_succ])

theorem T_succ (k : ℕ) : T (k + 1) = T k - 7 * S k := by
  unfold S T
  rw [pascal, sub_eq_add_neg, mul_sum, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl (fun j _ => by rw [fT_succ]; ring)

/-- `(1 + √-7)^k = 2^k ω^k`, read in coordinates. -/
theorem ST (k : ℕ) : T k - S k = 2 ^ k * A k ∧ 2 * S k = 2 ^ k * B k := by
  induction k with
  | zero => exact ⟨by decide, by decide⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [S_succ, T_succ, A_succ, B_succ, pow_succ]
    constructor
    · linear_combination (-4 : ℤ) * h2
    · linear_combination 2 * h1 + 2 * h2

/-- `k - k0` divides `j! (C(k,j) - C(k0,j))`: both are values of one integer polynomial. -/
theorem choose_diff (k k0 j : ℕ) :
    ((k : ℤ) - (k0 : ℤ)) ∣ (j.factorial : ℤ) * ((k.choose j : ℤ) - (k0.choose j : ℤ)) := by
  have h := Polynomial.sub_dvd_eval_sub (k : ℤ) (k0 : ℤ) (descPochhammer ℤ j)
  rw [descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
  push_cast at h
  rwa [mul_sub]

/-- If `7^v` divides `(2i+1)! E` with `i ≥ 1`, then `7^(v+1)` divides `(-7)^i E`, because
`v_7((2i+1)!) ≤ i - 1`. -/
theorem seven_gain (v i : ℕ) (E : ℤ) (hi : 1 ≤ i)
    (h : (7 : ℤ) ^ v ∣ ((2 * i + 1).factorial : ℤ) * E) : (7 : ℤ) ^ (v + 1) ∣ (-7) ^ i * E := by
  have := Fact.mk (show Nat.Prime 7 by norm_num)
  by_cases hE : E = 0
  · simp [hE]
  have hF : ((2 * i + 1).factorial : ℤ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h' := (padicValInt_dvd_iff (p := 7) v (((2 * i + 1).factorial : ℤ) * E)).mp
    (by exact_mod_cast h)
  rcases h' with h0 | hle
  · exact absurd h0 (mul_ne_zero hF hE)
  rw [padicValInt.mul hF hE, padicValInt.of_nat] at hle
  have hfac : 6 * padicValNat 7 (2 * i + 1).factorial ≤ 2 * i + 1 := by
    have := sub_one_mul_padicValNat_factorial (p := 7) (2 * i + 1)
    omega
  have hne : ((-7 : ℤ) ^ i) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h7i : padicValInt 7 ((-7 : ℤ) ^ i) = i := by
    rw [padicValInt, Int.natAbs_pow]
    simp
  have goal := (padicValInt_dvd_iff (p := 7) (v + 1) ((-7 : ℤ) ^ i * E)).mpr
    (Or.inr (by rw [padicValInt.mul hne hE, h7i]; omega))
  exact_mod_cast goal

/-- `7^(v+1)` divides `8^(7^v) - 1`. -/
theorem eight_pow (v : ℕ) : (7 : ℤ) ^ (v + 1) ∣ 8 ^ (7 ^ v) - 1 := by
  induction v with
  | zero => norm_num
  | succ v ih =>
    obtain ⟨q, hq⟩ := ih
    have hy0 : (8 : ℤ) ^ (7 ^ v) = 1 + 7 ^ (v + 1) * q := by linarith
    have hy : (8 : ℤ) ^ (7 ^ (v + 1)) = ((8 : ℤ) ^ (7 ^ v)) ^ 7 := by
      rw [← pow_mul, ← pow_succ]
    rw [hy, hy0]
    exact ⟨q * (1 + 3 * (7 ^ (v + 1) * q) + 5 * (7 ^ (v + 1) * q) ^ 2 + 5 * (7 ^ (v + 1) * q) ^ 3 +
      3 * (7 ^ (v + 1) * q) ^ 4 + (7 ^ (v + 1) * q) ^ 5 + 7 ^ (6 * v + 5) * q ^ 6), by ring⟩

/-- Two solutions of `B k = -1` in one residue class modulo 3 coincide. -/
theorem no_two (k0 k : ℕ) (hlt : k0 < k) (h3 : 3 ∣ k - k0) (hb0 : B k0 = -1) (hb : B k = -1) :
    False := by
  have := Fact.mk (show Nat.Prime 7 by norm_num)
  obtain ⟨s, hs⟩ := h3
  have hD0 : k - k0 ≠ 0 := by omega
  have hnd : ¬ 7 ^ (padicValNat 7 (k - k0) + 1) ∣ k - k0 := pow_succ_padicValNat_not_dvd hD0
  have hdD : 7 ^ padicValNat 7 (k - k0) ∣ k - k0 := pow_padicValNat_dvd
  set v := padicValNat 7 (k - k0) with hv
  have hds : 7 ^ v ∣ s := by
    have h3s : 7 ^ v ∣ 3 * s := hs ▸ hdD
    exact (Nat.Coprime.pow_left v (by norm_num : Nat.Coprime 7 3)).dvd_of_dvd_mul_left h3s
  have hDZ : ((k : ℤ) - (k0 : ℤ)) = ((k - k0 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hlt.le]
  -- `7^(v+1)` divides `S k - S k0`
  have hA : (7 : ℤ) ^ (v + 1) ∣ S k - S k0 := by
    have e1 : 2 * (S k - S k0) = -(2 ^ k0 * (8 ^ s - 1)) := by
      have h1 := (ST k).2
      have h2 := (ST k0).2
      rw [hb] at h1
      rw [hb0] at h2
      have hk : k = k0 + 3 * s := by omega
      have hpow : (2 : ℤ) ^ k = 2 ^ k0 * 8 ^ s := by
        rw [hk, pow_add, pow_mul]
        norm_num
      linear_combination h1 - h2 - hpow
    have h8 : (7 : ℤ) ^ (v + 1) ∣ 8 ^ s - 1 := by
      obtain ⟨t, ht⟩ := hds
      rw [ht, pow_mul]
      have := sub_dvd_pow_sub_pow ((8 : ℤ) ^ 7 ^ v) 1 t
      rw [one_pow] at this
      exact dvd_trans (eight_pow v) this
    have h2X : (7 : ℤ) ^ (v + 1) ∣ 2 * (S k - S k0) := by
      rw [e1]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right h8 _)
    have hcop : IsCoprime ((7 : ℤ) ^ (v + 1)) 2 :=
      IsCoprime.pow_left ⟨1, -3, by norm_num⟩
    exact hcop.dvd_of_dvd_mul_left h2X
  -- `S k - S k0 ≡ k - k0` modulo `7^(v+1)`
  have hB : (7 : ℤ) ^ (v + 1) ∣ (S k - S k0) - ((k - k0 : ℕ) : ℤ) := by
    have hext : S k0 = ∑ j ∈ range (k + 1), (k0.choose j : ℤ) * fS j := by
      unfold S
      apply sum_subset
      · intro j hj
        simp only [mem_range] at hj ⊢
        omega
      · intro j hj hj'
        simp only [mem_range] at hj hj'
        rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
    have hsum : S k - S k0 =
        ∑ j ∈ range (k + 1), ((k.choose j : ℤ) - (k0.choose j : ℤ)) * fS j := by
      rw [hext]
      unfold S
      rw [← sum_sub_distrib]
      exact sum_congr rfl (fun j _ => by ring)
    have h1mem : 1 ∈ range (k + 1) := by
      simp only [mem_range]
      omega
    rw [hsum, ← add_sum_erase _ _ h1mem]
    have hf1 : fS 1 = 1 := by decide
    rw [hf1, Nat.choose_one_right, Nat.choose_one_right, mul_one, hDZ, add_sub_cancel_left]
    apply dvd_sum
    intro j hj
    rw [mem_erase] at hj
    unfold fS
    split_ifs with hodd
    · have hj2 : j = 2 * (j / 2) + 1 := by omega
      have hi : 1 ≤ j / 2 := by omega
      have hdiv : (7 : ℤ) ^ v ∣ ((2 * (j / 2) + 1).factorial : ℤ) *
          ((k.choose j : ℤ) - (k0.choose j : ℤ)) := by
        rw [← hj2]
        have h7 : ((7 ^ v : ℕ) : ℤ) ∣ ((k - k0 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hdD
        push_cast at h7
        have hc := choose_diff k k0 j
        rw [hDZ] at hc
        exact dvd_trans h7 hc
      rw [mul_comm]
      exact seven_gain v (j / 2) _ hi hdiv
    · simp
  have hD : (7 : ℤ) ^ (v + 1) ∣ ((k - k0 : ℕ) : ℤ) := by
    have := dvd_sub hA hB
    simpa using this
  exact hnd (by exact_mod_cast hD)

/-- The solutions of `B k = -1` are `3`, `5` and `13`. -/
theorem B_neg_one (k : ℕ) (h : B k = -1) : k = 3 ∨ k = 5 ∨ k = 13 := by
  have hB3 : B 3 = -1 := by decide
  have hB5 : B 5 = -1 := by decide
  have hB13 : B 13 = -1 := by decide
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h0 | h1 | h2
  · rcases lt_trichotomy k 3 with hlt | heq | hgt
    · interval_cases k <;> first | omega | (revert h; decide)
    · exact Or.inl heq
    · exact (no_two 3 k hgt (by omega) hB3 h).elim
  · rcases lt_trichotomy k 13 with hlt | heq | hgt
    · interval_cases k <;> first | omega | (revert h; decide)
    · exact Or.inr (Or.inr heq)
    · exact (no_two 13 k hgt (by omega) hB13 h).elim
  · rcases lt_trichotomy k 5 with hlt | heq | hgt
    · interval_cases k <;> first | omega | (revert h; decide)
    · exact Or.inr (Or.inl heq)
    · exact (no_two 5 k hgt (by omega) hB5 h).elim

/-- The Ramanujan-Nagell theorem: `x^2 + 7 = 2^n` only for `x = 1, 3, 5, 11, 181`. -/
theorem ramanujan_nagell (x n : ℕ) (h : x ^ 2 + 7 = 2 ^ n) :
    x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 11 ∨ x = 181 := by
  rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hM : x ^ 2 + 7 = (2 ^ q) ^ 2 := by rw [h, ← pow_mul]; ring_nf
    have hpos : 0 < 2 ^ q := by positivity
    generalize 2 ^ q = M at hM hpos
    have hxM : x < M := by nlinarith
    have hx3 : x ≤ 3 := by nlinarith
    have hM4 : M ≤ 4 := by nlinarith
    interval_cases x <;> interval_cases M <;> simp_all
  · rcases Nat.even_or_odd' x with ⟨c, rfl | rfl⟩
    · exfalso
      have e : (2 * c) ^ 2 + 7 = 2 * (2 * c ^ 2 + 3) + 1 := by ring
      have e2 : (2 : ℕ) ^ (2 * q + 1) = 2 * 2 ^ (2 * q) := by ring
      rw [e, e2] at h
      omega
    · rcases q with _ | r
      · exfalso
        norm_num at h
        omega
      · have hk : (c : ℤ) ^ 2 + c * 1 + 2 * 1 ^ 2 = 2 ^ (2 * r + 1) := by
          have hz : ((2 * c + 1 : ℕ) : ℤ) ^ 2 + 7 = ((2 : ℕ) : ℤ) ^ (2 * (r + 1) + 1) := by
            exact_mod_cast h
          push_cast at hz
          have e : (2 : ℤ) ^ (2 * (r + 1) + 1) = 4 * 2 ^ (2 * r + 1) := by ring
          rw [e] at hz
          have h4 : 4 * ((c : ℤ) ^ 2 + c * 1 + 2 * 1 ^ 2) = 4 * 2 ^ (2 * r + 1) := by
            linear_combination hz
          linarith
        have hd := descent (2 * r + 1) (c : ℤ) 1 hk (Or.inr (by norm_num))
        have hB : B (2 * r + 1) = 1 ∨ B (2 * r + 1) = -1 := by
          rcases hd with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
        rcases r with _ | r
        · -- `n = 3`
          left
          have : c = 0 := by norm_num at h; nlinarith
          omega
        · have hm := (B_mod r).2
          rw [show 2 * (r + 1) + 1 = 2 * r + 2 + 1 by ring] at hB
          have hBm : B (2 * r + 2 + 1) = -1 := by omega
          rcases B_neg_one _ hBm with h3 | h5 | h13
          · have hr : r = 0 := by omega
            subst hr
            norm_num at h
            right; right; left
            have h1 : 2 * c + 1 ≤ 5 := by nlinarith
            have h2 : 5 ≤ 2 * c + 1 := by nlinarith
            omega
          · have hr : r = 1 := by omega
            subst hr
            norm_num at h
            right; right; right; left
            have h1 : 2 * c + 1 ≤ 11 := by nlinarith
            have h2 : 11 ≤ 2 * c + 1 := by nlinarith
            omega
          · have hr : r = 5 := by omega
            subst hr
            norm_num at h
            right; right; right; right
            have h1 : 2 * c + 1 ≤ 181 := by nlinarith
            have h2 : 181 ≤ 2 * c + 1 := by nlinarith
            omega


end OMArnGoormaghtighR1H1R2H1

namespace GoormaghtighTrackCWiring

open GoormaghtighBGK
open GoormaghtighH1Complete

/-- A solution at `a ≥ 40` forces `b ≥ 2`, as `case311`/`case313`
    require: `repunit b 3 = b^2 + b + 1 ≤ 3` for `b ≤ 1`, while
    `repunit a M ≥ a^2 ≥ 1600` for `M ≥ 3`. -/
private theorem two_le_b_of_solution {a b M : ℕ} (ha : 40 ≤ a)
    (hM : 3 ≤ M) (hsol : repunit a M = repunit b 3) : 2 ≤ b := by
  by_contra hb
  have hb1 : b ≤ 1 := by omega
  have hge : a ^ 2 ≤ repunit a M := by
    unfold repunit
    exact Finset.single_le_sum (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega : 2 < M))
  have ha2 : 1600 ≤ a ^ 2 := by
    calc (1600 : ℕ) = 40 ^ 2 := by norm_num
      _ ≤ a ^ 2 := Nat.pow_le_pow_left ha 2
  rw [hsol, repunit_three] at hge
  interval_cases b <;> omega

/-- The `TrackCMain` instance. Field sources:
    - `base_two`: `OMArnGoormaghtighR1H1R2H1.ramanujan_nagell`
      (upstream, on main): `x^2 + 7 = 2^n` only for
      `x ∈ {1, 3, 5, 11, 181}`.
    - `exp_11`: `GoormaghtighRunge.case311` (runge2.lean, checked):
      `∀ x y, 2 ≤ x → 2 ≤ y → repunit x 11 = repunit y 3 → False`.
    - `exp_13`: `GoormaghtighRunge.case313` (runge2.lean, checked):
      `∀ x y, 2 ≤ x → 2 ≤ y → repunit x 13 = repunit y 3 → x = 2 ∧ y = 90`. -/
def trackCMain_inst : TrackCMain where
  base_two := by
    intro b m0 hm0 hsol
    have h2rep : repunit 2 (2 * m0 + 1) = 2 ^ (2 * m0 + 1) - 1 := by
      have h := sub_one_mul_repunit_add_one (b := 2) (by norm_num) (2 * m0 + 1)
      omega
    have hP : 1 ≤ 2 ^ (2 * m0 + 1) := Nat.one_le_pow _ _ (by norm_num)
    have heq : b ^ 2 + b + 2 = 2 ^ (2 * m0 + 1) := by
      rw [repunit_three] at hsol
      omega
    have hRN : (2 * b + 1) ^ 2 + 7 = 2 ^ (2 * m0 + 3) := by
      calc (2 * b + 1) ^ 2 + 7 = 4 * (b ^ 2 + b + 2) := by ring
        _ = 4 * 2 ^ (2 * m0 + 1) := by rw [← heq]
        _ = 2 ^ (2 * m0 + 3) := by
            rw [show 2 * m0 + 3 = (2 * m0 + 1) + 2 by omega, pow_add]; ring
    have hP32 : 32 ≤ 2 ^ (2 * m0 + 1) := by
      calc (32 : ℕ) = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ (2 * m0 + 1) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
    rcases OMArnGoormaghtighR1H1R2H1.ramanujan_nagell (2 * b + 1)
        (2 * m0 + 3) hRN with h | h | h | h | h
    · -- b = 0: b^2 + b + 2 = 2 < 32, contradiction.
      have hb0 : b = 0 := by omega
      subst hb0
      norm_num at heq
      omega
    · -- b = 1: b^2 + b + 2 = 4 < 32, contradiction.
      have hb1 : b = 1 := by omega
      subst hb1
      norm_num at heq
      omega
    · -- b = 2: b^2 + b + 2 = 8 < 32, contradiction.
      have hb2 : b = 2 := by omega
      subst hb2
      norm_num at heq
      omega
    · -- b = 5: 2^(2*m0+1) = 32 = 2^5, so m0 = 2.
      left
      have hb5 : b = 5 := by omega
      subst hb5
      norm_num at heq
      have h32 : (2 : ℕ) ^ (2 * m0 + 1) = 2 ^ 5 := by omega
      have := Nat.pow_right_injective (by norm_num) h32
      exact ⟨rfl, by omega⟩
    · -- b = 90: 2^(2*m0+1) = 8192 = 2^13, so m0 = 6.
      right
      have hb90 : b = 90 := by omega
      subst hb90
      norm_num at heq
      have h8192 : (2 : ℕ) ^ (2 * m0 + 1) = 2 ^ 13 := by omega
      have := Nat.pow_right_injective (by norm_num) h8192
      exact ⟨rfl, by omega⟩
  exp_11 := by
    intro a b ha hsol
    have hb : 2 ≤ b := two_le_b_of_solution ha (by norm_num) hsol
    -- Definitional equality of the two repunit definitions.
    have hsol' : GoormaghtighRunge.repunit a 11
        = GoormaghtighRunge.repunit b 3 := hsol
    exact GoormaghtighRunge.case311 a b (by omega) hb hsol'
  exp_13 := by
    intro a b ha hsol
    have hb : 2 ≤ b := two_le_b_of_solution ha (by norm_num) hsol
    have hsol' : GoormaghtighRunge.repunit a 13
        = GoormaghtighRunge.repunit b 3 := hsol
    have h := GoormaghtighRunge.case313 a b (by omega) hb hsol'
    exact absurd h.1 (by omega)

/-- H1 unconditional (once the assembled file checks): the only
    solutions at odd `M = 2*m0 + 1 ≥ 5` are `(2, 5, 5)` and
    `(2, 90, 13)`. -/
theorem h1_unconditional {a b m0 : ℕ}
    (ha : 2 ≤ a) (hm0 : 2 ≤ m0)
    (hsol : repunit a (2 * m0 + 1) = repunit b 3) :
    (a = 2 ∧ b = 5 ∧ m0 = 2) ∨ (a = 2 ∧ b = 90 ∧ m0 = 6) :=
  h1_complete trackCMain_inst ha hm0 hsol

theorem h1_unconditional_geom {a b M : ℕ}
    (ha : 2 ≤ a) (hM5 : 5 ≤ M) (hModd : Odd M)
    (hsol : (a - 1) * (b ^ 2 + b + 1) + 1 = a ^ M) :
    (a = 2 ∧ b = 5 ∧ M = 5) ∨ (a = 2 ∧ b = 90 ∧ M = 13) :=
  h1_complete_geom trackCMain_inst ha hM5 hModd hsol


end GoormaghtighTrackCWiring

theorem OMA.solution :
    OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1.H1 := by
  intro x y n hx hy hxy hn3 hodd heq
  have hx3 : Goormaghtigh.repunit x 3 = x ^ 2 + x + 1 := by
    simp [Goormaghtigh.repunit, Finset.sum_range_succ]; ring
  by_cases hn5 : 5 ≤ n
  · have hgeom : (y - 1) * (x ^ 2 + x + 1) + 1 = y ^ n := by
      have h := GoormaghtighBGK.sub_one_mul_repunit_add_one (b := y) (by omega) n
      have e : GoormaghtighBGK.repunit y n = Goormaghtigh.repunit y n := rfl
      rw [e, ← heq, hx3] at h
      omega
    rcases GoormaghtighTrackCWiring.h1_unconditional_geom
        (a := y) (b := x) (M := n) hy hn5 hodd hgeom with
      ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
    · left; rw [hx3]; norm_num
    · right; rw [hx3]; norm_num
  · have hn3_eq : n = 3 := by obtain ⟨k, rfl⟩ := hodd; omega
    subst hn3_eq
    have hy3 : Goormaghtigh.repunit y 3 = y ^ 2 + y + 1 := by
      simp [Goormaghtigh.repunit, Finset.sum_range_succ]; ring
    rw [hx3, hy3] at heq
    rcases lt_or_gt_of_ne hxy with h1 | h2
    · have : x ^ 2 < y ^ 2 := Nat.pow_lt_pow_left h1 (by omega)
      omega
    · have : y ^ 2 < x ^ 2 := Nat.pow_lt_pow_left h2 (by omega)
      omega
