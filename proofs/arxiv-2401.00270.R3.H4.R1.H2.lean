import OMAReductions.R_arxiv_2401_00270_R3_H4_R1
import Mathlib

/- 
改编自 Félix Doublet 发起的 bcc-primes（OpenAI Codex，GPT-6），版本 e5375e40。
包含 Scott D. Hughes 的 chowla-shifted-primes-lean v1.0.0 的改编。
Copyright 2026 Scott D. Hughes. Apache License 2.0.
https://github.com/FelixDou/bcc-primes
合并数学依赖，裁剪无关结论，适配 Lean 4.33.1。
-/
/- 相关声明选取自以下 Apache-2.0 项目，已合并、裁剪并针对 Lean 4.33.1 改写。
   Félix Doublet, bcc-primes (9e5ff64).
   Copyright 2026 Scott D. Hughes, chowla-shifted-primes-lean v1.0.0.
   Copyright 2026 Steve Hubbard, GoldbachLean. Copyright the PrimeNumberTheoremAnd
   project contributors, including Abby J. Goldberg, Mario Carneiro, Heather Macbeth
   and Michael Stoll. Dirichlet L 函数非零性的表述取自 grh-compact,
   Copyright 2026 Anthropic, PBC. -/
noncomputable section
open scoped Classical

/- MsDefs -/
section
namespace ArcsMS
open Complex Finset
def SWIK : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 2 < q → χ.IsPrimitive →
    ∀ x : ℝ, 2 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, χ n * ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤
        C * Real.sqrt q * x * Real.log x ^ (-A)
def MuPNT : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ C * x * Real.log x ^ (-A)
def MsttBody : Prop :=
  ∀ α A : ℝ, 0 < α → α ≤ 1 → 0 < A → ∃ K X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ A →
    ∀ t : ℝ, |t| ≤ X → ∀ a b : ℝ, X ^ α ≤ a → b ≤ 2 * X ^ α →
      ‖∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊,
          ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l / (l : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
        K * X ^ (α / 2) * Real.log X ^ (-A)
end ArcsMS
end

/- MsPlan -/
section
namespace ArcsMSPlan
open ArcsMS Complex Finset
def PrimRed : Prop :=
  SWIK → MuPNT → ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n‖ ≤
        C * x * Real.log x ^ (-A)
end ArcsMSPlan
end

/- MsCore -/
section
namespace ArcsMSCore
open ArcsMS Complex Finset
noncomputable def wt (h x : ℝ) : ℝ :=
  if 0 < x then (max (1 + h - x) 0 - max (1 - x) 0) / h else 0
noncomputable def ker (h : ℝ) (s : ℂ) : ℂ :=
  (((1 + h : ℝ) : ℂ) ^ (s + 1) - 1) / ((h : ℂ) * s * (s + 1))
noncomputable def mc {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n * (n : ℂ) ^ (-((t : ℂ) * I))
noncomputable def pre {q : ℕ} (χ : DirichletCharacter ℂ q) (t y : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊y⌋₊, mc χ t n
noncomputable def smo {q : ℕ} (χ : DirichletCharacter ℂ q) (t h y : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊(1 + h) * y⌋₊, mc χ t n * ((wt h ((n : ℝ) / y) : ℝ) : ℂ)
noncomputable def invL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (s : ℂ) : ℂ :=
  (DirichletCharacter.LFunction χ (s + (t : ℂ) * I))⁻¹
noncomputable def invZ (s : ℂ) : ℂ :=
  Function.update (fun s : ℂ => (riemannZeta s)⁻¹) 1 0 s
noncomputable def FG (G : ℂ → ℂ) (h y : ℝ) (s : ℂ) : ℂ := G s * (y : ℂ) ^ s * ker h s
noncomputable def vertG (G : ℂ → ℂ) (σ h y T : ℝ) : ℂ :=
  ∫ v in -T..T, FG G h y ((σ : ℂ) + (v : ℂ) * I)
noncomputable def horizG (G : ℂ → ℂ) (σ₁ α h y T : ℝ) : ℂ :=
  (∫ x in σ₁..α, FG G h y ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
    ∫ x in σ₁..α, FG G h y ((x : ℂ) + (T : ℂ) * I)
noncomputable def dlt (q : ℕ) (X : ℝ) : ℝ :=
  1 / (Real.log X ^ (5/6:ℝ))
noncomputable def hp (A X : ℝ) : ℝ := Real.log X ^ (-A)
noncomputable def Tp (A C1 X : ℝ) : ℝ := Real.log X ^ (2 * A + C1 + 1)
noncomputable def T1p (A C1 X : ℝ) : ℝ := Real.log X ^ (2 * A + C1 + 2)
noncomputable def alp (y : ℝ) : ℝ := 1 + 1 / Real.log y
noncomputable def sig1 (q : ℕ) (X : ℝ) : ℝ := 1 - dlt q X / 4
noncomputable def err (h T α σ₁ B y : ℝ) : ℝ :=
  (h * y + 1) + 32 * (1 + 1 / (α - 1)) * y ^ α / (h * T) +
    1 / (2 * Real.pi) * (16 * Real.pi * B * y ^ σ₁ / h +
      32 * (α - σ₁) * B * y ^ α / (h * (1 + T ^ 2)))
def InvLAt (A C1 C X0 : ℝ) : Prop :=
  ∀ X : ℝ, X0 ≤ X → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q : ℝ) ≤ Real.log X ^ A →
    ∀ σ τ : ℝ, 1 - dlt q X / 4 ≤ σ → 11 ≤ |τ| → |τ| ≤ 2 * X →
      DirichletCharacter.LFunction χ ((σ : ℂ) + (τ : ℂ) * I) ≠ 0 ∧
      ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + (τ : ℂ) * I))⁻¹‖ ≤ C * Real.log X ^ C1
noncomputable def Hq (q : ℕ) (X : ℝ) : ℝ := Real.log ((q : ℝ) + 2) + Real.log (3 * X)
end ArcsMSCore
end

/- MsInvLParts -/
section
namespace ArcsMSInvL
open ArcsMS ArcsMSCore Complex
def FarRight : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), 1 < s.re →
    DirichletCharacter.LFunction χ s ≠ 0 ∧
    ‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤ 1 + 1 / (s.re - 1)
end ArcsMSInvL
end
/- FarRight740 -/
section
namespace FarRight740
open ArcsMS ArcsMSCore Complex LSeries
open scoped ArithmeticFunction.Moebius
set_option maxHeartbeats 1500000 in
lemma zeta_real_le {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ) ≤ 1 + 1 / (σ - 1) := by
  have h := ZetaAsymptotics.zeta_limit_aux1 hσ
  have hT : 0 ≤ ZetaAsymptotics.termTSum σ :=
    tsum_nonneg (fun n => ZetaAsymptotics.term_nonneg (n + 1) σ)
  have : 0 ≤ σ * ZetaAsymptotics.termTSum σ := mul_nonneg (by linarith) hT
  linarith
set_option maxHeartbeats 1500000 in
lemma norm_coeff_le {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) n‖ ≤ 1 := by
  simp only [Pi.mul_apply, norm_mul]
  have ha : ‖χ n‖ ≤ 1 := χ.norm_le_one n
  have hb : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  calc ‖χ n‖ * ‖((μ n : ℤ) : ℂ)‖ ≤ 1 * 1 :=
        mul_le_mul ha hb (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1
set_option maxHeartbeats 1500000 in
lemma norm_term_le_rpow {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : 0 < s.re) (n : ℕ) :
    ‖term ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s n‖ ≤ 1 / (n : ℝ) ^ s.re := by
  rw [norm_term_eq]
  split_ifs with hn
  · subst hn
    simp [Real.zero_rpow hs.ne']
  · have hpos : 0 < (n : ℝ) ^ s.re :=
      Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) _
    exact div_le_div_of_nonneg_right (norm_coeff_le χ n) hpos.le
set_option maxHeartbeats 1500000 in
theorem main : ArcsMSInvL.FarRight := by
  intro q _ χ s hs
  have hL : DirichletCharacter.LFunction χ s = LSeries (fun n : ℕ ↦ (χ n : ℂ)) s :=
    DirichletCharacter.LFunction_eq_LSeries χ hs
  have hmul : LSeries (fun n : ℕ ↦ (χ n : ℂ)) s * LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s = 1 := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hne : LSeries (fun n : ℕ ↦ (χ n : ℂ)) s ≠ 0 := DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ hs
  refine ⟨hL ▸ hne, ?_⟩
  have hinv : (LSeries (fun n : ℕ ↦ (χ n : ℂ)) s)⁻¹ = LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s := inv_eq_of_mul_eq_one_right hmul
  rw [hL, hinv]
  have hsum : LSeriesSummable ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s :=
    DirichletCharacter.LSeriesSummable_mul χ (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  have hsumN : Summable (fun n : ℕ => ‖term ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s n‖) := Summable.norm hsum
  have hsumR : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s.re) :=
    Real.summable_one_div_nat_rpow.mpr hs
  have hre0 : s.re ≠ 0 := by linarith
  calc ‖LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s‖ = ‖∑' n, term ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s n‖ := rfl
    _ ≤ ∑' n, ‖term ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s n‖ := norm_tsum_le_tsum_norm hsumN
    _ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ s.re :=
        hsumN.tsum_le_tsum (norm_term_le_rpow χ s (by linarith)) hsumR
    _ = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s.re := by
        rw [hsumR.tsum_eq_zero_add]
        simp [Real.zero_rpow hre0]
    _ ≤ 1 + 1 / (s.re - 1) := zeta_real_le hs
end FarRight740
end

/- MsChain -/
section
namespace ArcsMSChain
open ArcsMS ArcsMSCore Complex Finset
def SmoothErrMC : Prop :=
  ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t h y : ℝ), 0 < h → 0 < y →
    ‖pre χ t y - smo χ t h y‖ ≤ h * y + 1
def MellinW : Prop :=
  ∀ (h : ℝ) (s : ℂ), 0 < h → 0 < s.re → HasMellin (fun x : ℝ => ((wt h x : ℝ) : ℂ)) s (ker h s)
def KernelDom : Prop :=
  ∀ h σ t : ℝ, 0 < h → h ≤ 1 → 3 / 4 ≤ σ → σ ≤ 2 →
    ‖ker h ((σ : ℂ) + (t : ℂ) * I)‖ ≤ 16 / (h * (1 + t ^ 2))
def ExactMC : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t α h y : ℝ),
    1 < α → α ≤ 2 → 0 < h → h ≤ 1 → 0 < y →
      smo χ t h y = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ v : ℝ, FG (invL χ t) h y ((α : ℂ) + (v : ℂ) * I)
def RightLineMC : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t α : ℝ), 1 < α →
    Continuous (fun v : ℝ => invL χ t ((α : ℂ) + (v : ℂ) * I)) ∧
    ∀ v : ℝ, ‖invL χ t ((α : ℂ) + (v : ℂ) * I)‖ ≤ 1 + 1 / (α - 1)
def TruncG : Prop :=
  ∀ (G : ℂ → ℂ) (α h y T M : ℝ), 3 / 4 ≤ α → α ≤ 2 → 0 < h → h ≤ 1 → 0 < y → 0 < T →
    Continuous (fun v : ℝ => G ((α : ℂ) + (v : ℂ) * I)) →
    (∀ v : ℝ, ‖G ((α : ℂ) + (v : ℂ) * I)‖ ≤ M) →
    ‖((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ v : ℝ, FG G h y ((α : ℂ) + (v : ℂ) * I)) -
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * vertG G α h y T‖ ≤ 32 * M * y ^ α / (h * T)
def ShiftG : Prop :=
  ∀ (G : ℂ → ℂ) (σ₁ α h y T : ℝ), 0 < σ₁ → σ₁ ≤ α → 0 < h → 0 < y → 0 ≤ T →
    DifferentiableOn ℂ G (Set.uIcc σ₁ α ×ℂ Set.uIcc (-T) T) →
      vertG G α h y T = vertG G σ₁ h y T + I * horizG G σ₁ α h y T
def HoloInvL : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (R : Set ℂ),
    (∀ s ∈ R, (s + (t : ℂ) * I ≠ 1 ∨ χ ≠ 1) ∧
      DirichletCharacter.LFunction χ (s + (t : ℂ) * I) ≠ 0) →
    DifferentiableOn ℂ (invL χ t) R
def LeftBoundG : Prop :=
  ∀ (G : ℂ → ℂ) (σ h y T B : ℝ), 3 / 4 ≤ σ → σ ≤ 2 → 0 < h → h ≤ 1 → 0 < y → 0 ≤ T →
    (∀ v : ℝ, -T ≤ v → v ≤ T → ‖G ((σ : ℂ) + (v : ℂ) * I)‖ ≤ B) →
      ‖vertG G σ h y T‖ ≤ 16 * Real.pi * B * y ^ σ / h
def HorizBoundG : Prop :=
  ∀ (G : ℂ → ℂ) (σ₁ α h y T B : ℝ), 3 / 4 ≤ σ₁ → σ₁ ≤ α → α ≤ 2 → 0 < h → h ≤ 1 → 1 ≤ y →
    (∀ x : ℝ, σ₁ ≤ x → x ≤ α →
      ‖G ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ B ∧ ‖G ((x : ℂ) + (T : ℂ) * I)‖ ≤ B) →
      ‖horizG G σ₁ α h y T‖ ≤ 32 * (α - σ₁) * B * y ^ α / (h * (1 + T ^ 2))
def ParamsMS : Prop :=
  ∀ A α0 C1 C : ℝ, 0 < A → 0 < α0 → α0 ≤ 1 → 0 ≤ C1 → 0 ≤ C →
    ∃ K X1 : ℝ, ∀ X : ℝ, X1 ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ A →
    ∀ y : ℝ, X ^ α0 / 2 ≤ y → y ≤ 2 * X ^ α0 →
      3 ≤ X ∧ 2 ≤ X ^ α0 ∧ 1 ≤ y ∧ 0 < hp A X ∧ hp A X ≤ 1 ∧ 0 < Tp A C1 X ∧ Tp A C1 X ≤ X ∧
      Tp A C1 X + 11 ≤ T1p A C1 X ∧ 1 < alp y ∧ alp y ≤ 2 ∧ 3 / 4 ≤ sig1 q X ∧ sig1 q X < 1 ∧
      err (hp A X) (Tp A C1 X) (alp y) (sig1 q X) (C * Real.log X ^ C1) y ≤
        K * y * Real.log X ^ (-A)
def CoreMC : Prop :=
  ∀ A α0 C1 C X0 : ℝ, 0 < A → 0 < α0 → α0 ≤ 1 → 0 ≤ C1 → 0 ≤ C → InvLAt A C1 C X0 →
    ∃ K X1 : ℝ, ∀ X : ℝ, X1 ≤ X → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      (q : ℝ) ≤ Real.log X ^ A → ∀ t : ℝ, T1p A C1 X < |t| → |t| ≤ X →
      ∀ y : ℝ, X ^ α0 / 2 ≤ y → y ≤ 2 * X ^ α0 → ‖pre χ t y‖ ≤ K * y * Real.log X ^ (-A)
def PartSumHalf : Prop :=
  ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t N K E : ℝ), 2 ≤ N → 0 ≤ K → 0 ≤ E →
    (∀ u : ℝ, N / 2 ≤ u → u ≤ 2 * N → ‖pre χ t u‖ ≤ K * u * E) →
    ∀ a b : ℝ, N ≤ a → b ≤ 2 * N →
      ‖∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊, ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l /
          (l : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ 3 * K * N ^ (1 / 2 : ℝ) * E
def SmallT : Prop :=
  SWIK → MuPNT → ∀ A α0 E : ℝ, 0 < A → 0 < α0 → α0 ≤ 1 → 0 ≤ E →
    ∃ K X1 : ℝ, ∀ X : ℝ, X1 ≤ X → ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q →
      (q : ℝ) ≤ Real.log X ^ A → ∀ t : ℝ, |t| ≤ Real.log X ^ E →
      ∀ y : ℝ, X ^ α0 / 2 ≤ y → y ≤ 2 * X ^ α0 → ‖pre χ t y‖ ≤ K * y * Real.log X ^ (-A)
def ExactMu : Prop :=
  ∀ (χ : DirichletCharacter ℂ 1) (α h y : ℝ), 1 < α → α ≤ 2 → 0 < h → h ≤ 1 → 0 < y →
    smo χ 0 h y = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ v : ℝ, FG invZ h y ((α : ℂ) + (v : ℂ) * I)
def RightLineZ : Prop :=
  ∀ α : ℝ, 1 < α → Continuous (fun v : ℝ => invZ ((α : ℂ) + (v : ℂ) * I)) ∧
    ∀ v : ℝ, ‖invZ ((α : ℂ) + (v : ℂ) * I)‖ ≤ 1 + 1 / (α - 1)
def ShiftMu : Prop :=
  ∀ (σ₁ α h y T : ℝ), 0 < σ₁ → σ₁ ≤ α → 0 < h → 0 < y → 0 ≤ T →
    (∀ s ∈ (Set.uIcc σ₁ α ×ℂ Set.uIcc (-T) T), s ≠ 1 → riemannZeta s ≠ 0) →
      vertG invZ α h y T = vertG invZ σ₁ h y T + I * horizG invZ σ₁ α h y T
def BoxZeta : Prop :=
  ∃ δ0 : ℝ, 0 < δ0 ∧ δ0 ≤ 1 / 2 ∧ ∃ C0 : ℝ, ∀ s : ℂ, 1 - δ0 ≤ s.re → s.re ≤ 2 → |s.im| ≤ 11 →
    (s ≠ 1 → riemannZeta s ≠ 0) ∧ ‖invZ s‖ ≤ C0
def SplitMu : Prop :=
  ∀ A C1 C X0 δ0 C0 : ℝ, InvLAt A C1 C X0 →
    (∀ s : ℂ, 1 - δ0 ≤ s.re → s.re ≤ 2 → |s.im| ≤ 11 →
      (s ≠ 1 → riemannZeta s ≠ 0) ∧ ‖invZ s‖ ≤ C0) →
    ∀ X : ℝ, X0 ≤ X → 1 ≤ Real.log X ^ A → ∀ σ₁ α T : ℝ, 1 - δ0 ≤ σ₁ → 1 - dlt 1 X / 4 ≤ σ₁ →
      σ₁ ≤ α → α ≤ 2 → 0 ≤ T → T ≤ 2 * X →
      ∀ s ∈ (Set.uIcc σ₁ α ×ℂ Set.uIcc (-T) T),
        (s ≠ 1 → riemannZeta s ≠ 0) ∧ ‖invZ s‖ ≤ max C0 (C * Real.log X ^ C1)
def ParamsMu : Prop :=
  ∀ A C1 C δ0 C0 : ℝ, 0 < A → 0 ≤ C1 → 0 ≤ C → 0 < δ0 → 0 ≤ C0 →
    ∃ K X1 : ℝ, ∀ X : ℝ, X1 ≤ X →
      3 ≤ X ∧ 1 ≤ Real.log X ^ A ∧ 0 < hp A X ∧ hp A X ≤ 1 ∧ 0 < Tp A C1 X ∧ Tp A C1 X ≤ X ∧
      1 < alp X ∧ alp X ≤ 2 ∧ 3 / 4 ≤ sig1 1 X ∧ 1 - δ0 ≤ sig1 1 X ∧ sig1 1 X < 1 ∧
      err (hp A X) (Tp A C1 X) (alp X) (sig1 1 X) (max C0 (C * Real.log X ^ C1)) X ≤
        K * X * Real.log X ^ (-A)
def MuCore : Prop :=
  ∀ A C1 C X0 : ℝ, 0 < A → 0 ≤ C1 → 0 ≤ C → InvLAt A C1 C X0 → BoxZeta →
    ∃ K X1 : ℝ, ∀ x : ℝ, X1 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ K * x * Real.log x ^ (-A)
def MuAssembly : Prop :=
  ∀ A K X1 : ℝ, 0 < A →
    (∀ x : ℝ, X1 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ K * x * Real.log x ^ (-A)) →
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ C * x * Real.log x ^ (-A)
end ArcsMSChain
end

/- CoreCompRv752 -/
section
namespace CoreCompRv752
open ArcsMS ArcsMSCore ArcsMSChain Complex
set_option maxHeartbeats 1500000 in
theorem assemble (P S c Va Vs H : ℂ) (r e1 e3 e5 e6 : ℝ) (hc : ‖c‖ = r)
    (h1 : ‖P - S‖ ≤ e1) (h3 : ‖S - c * Va‖ ≤ e3) (h4 : Va = Vs + I * H)
    (h5 : ‖Vs‖ ≤ e5) (h6 : ‖H‖ ≤ e6) :
    ‖P‖ ≤ e1 + e3 + r * (e5 + e6) := by
  have hr : 0 ≤ r := hc ▸ norm_nonneg c
  have decomp : P = (P - S) + (S - c * Va) + c * (Vs + I * H) := by rw [← h4]; ring
  have hVH : ‖Vs + I * H‖ ≤ e5 + e6 := by
    calc ‖Vs + I * H‖ ≤ ‖Vs‖ + ‖I * H‖ := norm_add_le _ _
      _ = ‖Vs‖ + ‖H‖ := by rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ e5 + e6 := add_le_add h5 h6
  calc ‖P‖ = ‖(P - S) + (S - c * Va) + c * (Vs + I * H)‖ := by rw [← decomp]
    _ ≤ ‖(P - S) + (S - c * Va)‖ + ‖c * (Vs + I * H)‖ := norm_add_le _ _
    _ ≤ (‖P - S‖ + ‖S - c * Va‖) + ‖c * (Vs + I * H)‖ := by
        gcongr; exact norm_add_le _ _
    _ = ‖P - S‖ + ‖S - c * Va‖ + r * ‖Vs + I * H‖ := by rw [norm_mul, hc]
    _ ≤ e1 + e3 + r * (e5 + e6) := by
        gcongr
set_option maxHeartbeats 1500000 in
theorem coreMC_of (hSm : SmoothErrMC) (hEx : ExactMC) (hRL : RightLineMC) (hTr : TruncG)
    (hSh : ShiftG) (hHo : HoloInvL) (hLB : LeftBoundG) (hHB : HorizBoundG) (hPa : ParamsMS) :
    CoreMC := by
  intro A α0 C1 C X0 hA hα0 hα01 hC1 hC hInv
  obtain ⟨K, XP, hP⟩ := hPa A α0 C1 C hA hα0 hα01 hC1 hC
  refine ⟨K, max X0 XP, ?_⟩
  intro X hX q hqNZ χ hq t ht1 ht2 y hy1 hy2
  have hX0 : X0 ≤ X := le_trans (le_max_left _ _) hX
  have hXP : XP ≤ X := le_trans (le_max_right _ _) hX
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  obtain ⟨_hX3, _hXa, hy1', hh0, hh1, hT0, hTX, hTT1, hα1, hα2, hσ34, hσ1, herr⟩ :=
    hP X hXP q hq1 hq y hy1 hy2
  have hy0 : 0 < y := by linarith
  have hσα : sig1 q X ≤ alp y := by linarith
  have hσpos : 0 < sig1 q X := by linarith

  have height : ∀ v : ℝ, |v| ≤ Tp A C1 X → 11 ≤ |v + t| ∧ |v + t| ≤ 2 * X := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := abs_le.mp hv
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0] at ht1 ht2
      have hpos : 0 ≤ v + t := by linarith
      rw [abs_of_nonneg hpos]
      constructor <;> linarith
    · rw [abs_of_neg ht0] at ht1 ht2
      have hneg : v + t ≤ 0 := by linarith
      rw [abs_of_nonpos hneg]
      constructor <;> linarith

  have bnd : ∀ u v : ℝ, sig1 q X ≤ u → |v| ≤ Tp A C1 X →
      ‖invL χ t ((u : ℂ) + (v : ℂ) * I)‖ ≤ C * Real.log X ^ C1 := by
    intro u v hu hv
    obtain ⟨hlo, hhi⟩ := height v hv
    have key := hInv X hX0 q χ hq u (v + t) hu hlo hhi
    have e : (u : ℂ) + (v : ℂ) * I + (t : ℂ) * I = (u : ℂ) + ((v + t : ℝ) : ℂ) * I := by
      push_cast; ring
    unfold invL
    rw [e]
    exact key.2

  have hRect : ∀ s ∈ (Set.uIcc (sig1 q X) (alp y) ×ℂ Set.uIcc (-(Tp A C1 X)) (Tp A C1 X)),
      sig1 q X ≤ s.re ∧ |s.im| ≤ Tp A C1 X := by
    intro s hs
    rw [Complex.mem_reProdIm, Set.uIcc_of_le hσα, Set.uIcc_of_le (by linarith)] at hs
    exact ⟨hs.1.1, abs_le.mpr hs.2⟩

  have hDiff : DifferentiableOn ℂ (invL χ t)
      (Set.uIcc (sig1 q X) (alp y) ×ℂ Set.uIcc (-(Tp A C1 X)) (Tp A C1 X)) := by
    apply hHo q χ t
    intro s hs
    obtain ⟨hre, him⟩ := hRect s hs
    obtain ⟨hlo, hhi⟩ := height s.im him
    have key := hInv X hX0 q χ hq s.re (s.im + t) hre hlo hhi
    have e : s + (t : ℂ) * I = (s.re : ℂ) + ((s.im + t : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [e]
    refine ⟨Or.inl ?_, key.1⟩
    intro h1
    have h2 : s.im + t = 0 := by
      have h3 := congrArg Complex.im h1
      simpa using h3
    rw [h2, abs_zero] at hlo
    norm_num at hlo

  obtain ⟨hcont, hM⟩ := hRL q χ t (alp y) hα1
  have e1 := hSm q χ t (hp A X) y hh0 hy0
  have e2 := hEx q χ t (alp y) (hp A X) y hα1 hα2 hh0 hh1 hy0
  have e3 := hTr (invL χ t) (alp y) (hp A X) y (Tp A C1 X) (1 + 1 / (alp y - 1))
    (by linarith) hα2 hh0 hh1 hy0 hT0 hcont hM
  have e4 := hSh (invL χ t) (sig1 q X) (alp y) (hp A X) y (Tp A C1 X) hσpos hσα hh0 hy0 hT0.le hDiff
  have e5 := hLB (invL χ t) (sig1 q X) (hp A X) y (Tp A C1 X) (C * Real.log X ^ C1)
    hσ34 (by linarith) hh0 hh1 hy0 hT0.le
    (fun v hv1 hv2 => bnd (sig1 q X) v le_rfl (abs_le.mpr ⟨hv1, hv2⟩))
  have e6 := hHB (invL χ t) (sig1 q X) (alp y) (hp A X) y (Tp A C1 X) (C * Real.log X ^ C1)
    hσ34 hσα hα2 hh0 hh1 hy1'
    (fun x hx1 _ => ⟨bnd x (-(Tp A C1 X)) hx1 (by rw [abs_neg, abs_of_pos hT0]),
                     bnd x (Tp A C1 X) hx1 (by rw [abs_of_pos hT0])⟩)
  rw [← e2] at e3
  have hc : ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

  have hfin : ‖pre χ t y‖ ≤
      err (hp A X) (Tp A C1 X) (alp y) (sig1 q X) (C * Real.log X ^ C1) y :=
    assemble _ _ _ _ _ _ _ _ _ _ _ hc e1 e3 e4 e5 e6

  exact hfin.trans herr
end CoreCompRv752
end

/- ExactMC748 -/
section
open MeasureTheory Complex Filter Set
open scoped Topology
namespace ExactMC748
open ArcsMSCore ArcsMSChain
set_option maxHeartbeats 1500000 in
lemma mc_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ‖mc χ t n‖ ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h1 : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have h2 : ‖χ n‖ ≤ 1 := DirichletCharacter.norm_le_one χ n
  have h3 : ‖(n : ℂ) ^ (-((t : ℂ) * I))‖ = 1 := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos hn']
    simp
  unfold mc
  rw [norm_mul, norm_mul, h3, mul_one]
  calc ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ * ‖χ n‖ ≤ 1 * 1 :=
        mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 1 := by norm_num
set_option maxHeartbeats 1500000 in
lemma mc_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (mc χ t) s = (DirichletCharacter.LFunction χ (s + (t : ℂ) * I))⁻¹ := by
  have hs' : 1 < (s + (t : ℂ) * I).re := by simpa using hs
  have hcongr : LSeries (mc χ t) s =
      LSeries ((fun n : ℕ => χ n) * (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)))
        (s + (t : ℂ) * I) := by
    unfold LSeries
    congr 1
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      unfold mc
      rw [Complex.cpow_add _ _ hn0, Complex.cpow_neg]
      simp only [Pi.mul_apply]
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
  have key := DirichletCharacter.LSeries.mul_mu_eq_one χ hs'
  rw [hcongr, DirichletCharacter.LFunction_eq_LSeries χ hs']
  exact eq_inv_of_mul_eq_one_right key
set_option maxHeartbeats 1500000 in
lemma wt_cont {h x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun x : ℝ => (wt h x : ℂ)) x := by
  have hc : Continuous (fun x : ℝ =>
      (((max (1 + h - x) 0 - max (1 - x) 0) / h : ℝ) : ℂ)) := by
    fun_prop
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx] with z hz
  simp [wt, hz]
set_option maxHeartbeats 1500000 in
lemma ker_cont {h a : ℝ} (hh : 0 < h) (ha : 0 < a) :
    Continuous (fun t : ℝ => ker h ((a : ℂ) + (t : ℂ) * I)) := by
  unfold ArcsMSCore.ker
  apply Continuous.div
  · apply Continuous.sub _ continuous_const
    apply Continuous.const_cpow (by fun_prop)
    left
    exact_mod_cast (show 1 + h ≠ 0 by linarith)
  · fun_prop
  · intro t
    apply mul_ne_zero
    · apply mul_ne_zero
      · exact_mod_cast hh.ne'
      · intro e
        have := congrArg Complex.re e
        simp at this
        linarith
    · intro e
      have := congrArg Complex.re e
      simp at this
      linarith
set_option maxHeartbeats 1500000 in
lemma ker_int (hd : KernelDom) {h a : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (ha : 3/4 ≤ a) (ha2 : a ≤ 2) :
    Integrable (fun t : ℝ => ker h ((a : ℂ) + (t : ℂ) * I)) := by
  apply ((integrable_inv_one_add_sq.const_mul (16 / h))).mono'
    (ker_cont hh (by linarith)).aestronglyMeasurable
  filter_upwards [] with t
  convert hd h a t hh hh1 ha ha2 using 1 <;>
    simp [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]
set_option maxHeartbeats 1500000 in
lemma wt_inversion (hm : MellinW) (hd : KernelDom) {h a x : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (ha : 3/4 ≤ a) (ha2 : a ≤ 2) (hx : 0 < x) :
    (wt h x : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, (x : ℂ) ^ (-((a : ℂ) + (t : ℂ) * I)) *
        ker h ((a : ℂ) + (t : ℂ) * I) := by
  have ha0 : 0 < a := by linarith
  have htrans : ∀ t : ℝ,
      mellin (fun x : ℝ => (wt h x : ℂ)) ((a : ℂ) + (t : ℂ) * I) =
        ker h ((a : ℂ) + (t : ℂ) * I) := by
    intro t
    exact (hm h _ hh (by simpa using ha0)).2
  have hv : VerticalIntegrable (mellin (fun x : ℝ => (wt h x : ℂ))) a := by
    unfold VerticalIntegrable
    simp_rw [htrans]
    exact ker_int hd hh hh1 ha ha2
  have hi := mellinInv_mellin_eq a (fun x : ℝ => (wt h x : ℂ)) hx
    (hm h a hh (by simpa using ha0)).1 hv (wt_cont hx)
  rw [mellinInv] at hi
  simp_rw [htrans, smul_eq_mul, Complex.real_smul] at hi
  exact hi.symm
set_option maxHeartbeats 1500000 in
lemma cpow_scale {n y : ℝ} (hn : 0 < n) (hy : 0 < y) (s : ℂ) :
    ((n / y : ℝ) : ℂ) ^ (-s) = (y : ℂ) ^ s / (n : ℂ) ^ s := by
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hn.le hy.le,
    Complex.cpow_neg, Complex.cpow_neg]
  simp [div_eq_mul_inv, mul_comm]
set_option maxHeartbeats 1500000 in
lemma wt_vanish {h x : ℝ} (hh : 0 < h) (hx : 1 + h ≤ x) : wt h x = 0 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  simp [wt, hx0, max_eq_right (sub_nonpos.mpr hx),
    max_eq_right (sub_nonpos.mpr hx1)]
noncomputable def term {q : ℕ} (χ : DirichletCharacter ℂ q) (t h a y : ℝ) (n : ℕ) (v : ℝ) : ℂ :=
  mc χ t (n + 1) * (1 / ((n + 1 : ℕ) : ℂ) ^ ((a : ℂ) + (v : ℂ) * I)) *
    (y : ℂ) ^ ((a : ℂ) + (v : ℂ) * I) * ker h ((a : ℂ) + (v : ℂ) * I)
set_option maxHeartbeats 1500000 in
lemma term_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {h a y : ℝ} (hy : 0 < y)
    (n : ℕ) (v : ℝ) :
    ‖term χ t h a y n v‖ ≤ (1 / ((n : ℝ) + 1) ^ a * y ^ a) *
      ‖ker h ((a : ℂ) + (v : ℂ) * I)‖ := by
  have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold term
  rw [norm_mul, norm_mul, norm_mul, norm_div, norm_one]
  have e1 : ‖((n + 1 : ℕ) : ℂ) ^ ((a : ℂ) + (v : ℂ) * I)‖ = ((n : ℝ) + 1) ^ a := by
    rw [show ((n + 1 : ℕ) : ℂ) = ((((n : ℝ) + 1 : ℝ)) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp
  have e2 : ‖(y : ℂ) ^ ((a : ℂ) + (v : ℂ) * I)‖ = y ^ a := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
    simp
  rw [e1, e2]
  have hm := mc_norm_le χ t (Nat.succ_ne_zero n)
  have hk := norm_nonneg (ker h ((a : ℂ) + (v : ℂ) * I))
  have hp : 0 ≤ 1 / ((n : ℝ) + 1) ^ a := by positivity
  have hyp : 0 ≤ y ^ a := by positivity
  calc ‖mc χ t (n + 1)‖ * (1 / ((n : ℝ) + 1) ^ a) * y ^ a * ‖ker h ((a : ℂ) + (v : ℂ) * I)‖
      ≤ 1 * (1 / ((n : ℝ) + 1) ^ a) * y ^ a * ‖ker h ((a : ℂ) + (v : ℂ) * I)‖ := by gcongr
    _ = (1 / ((n : ℝ) + 1) ^ a * y ^ a) * ‖ker h ((a : ℂ) + (v : ℂ) * I)‖ := by ring
set_option maxHeartbeats 1500000 in
lemma term_cont {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {h a y : ℝ} (hh : 0 < h)
    (ha : 0 < a) (hy : 0 < y) (n : ℕ) : Continuous (term χ t h a y n) := by
  unfold term
  apply Continuous.mul _ (ker_cont hh ha)
  apply Continuous.mul
  · apply Continuous.mul continuous_const
    apply Continuous.div continuous_const
    · apply Continuous.const_cpow (by fun_prop)
      exact Or.inl (by exact_mod_cast Nat.succ_ne_zero n)
    · intro v
      exact cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Nat.succ_ne_zero n))
  · apply Continuous.const_cpow (by fun_prop)
    exact Or.inl (by exact_mod_cast hy.ne')
set_option maxHeartbeats 1500000 in
lemma term_int (hd : KernelDom) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {h a y : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (ha : 3/4 ≤ a) (ha2 : a ≤ 2) (hy : 0 < y) (n : ℕ) :
    Integrable (term χ t h a y n) := by
  apply ((ker_int hd hh hh1 ha ha2).norm.const_mul (1 / ((n : ℝ) + 1) ^ a * y ^ a)).mono'
    (term_cont χ t hh (by linarith) hy n).aestronglyMeasurable
  filter_upwards [] with v
  exact term_norm_le χ t hy n v
set_option maxHeartbeats 1500000 in
lemma term_summable (hd : KernelDom) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {h a y : ℝ}
    (ha : 1 < a) (ha2 : a ≤ 2) (hh : 0 < h) (hh1 : h ≤ 1) (hy : 0 < y) :
    Summable (fun n : ℕ => ∫ v : ℝ, ‖term χ t h a y n v‖) := by
  have hp : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ a) := by
    have := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ a) 1).2
      (Real.summable_one_div_nat_rpow.mpr ha)
    simpa using this
  have hK := (ker_int hd hh hh1 (by linarith : (3 : ℝ) / 4 ≤ a) ha2).norm
  refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun v => norm_nonneg _))
    (fun n => ?_) ((hp.mul_right (y ^ a)).mul_right
      (∫ v : ℝ, ‖ker h ((a : ℂ) + (v : ℂ) * I)‖))
  calc ∫ v : ℝ, ‖term χ t h a y n v‖
      ≤ ∫ v : ℝ, (1 / ((n : ℝ) + 1) ^ a * y ^ a) * ‖ker h ((a : ℂ) + (v : ℂ) * I)‖ := by
        apply integral_mono_of_nonneg (ae_of_all _ (fun v => norm_nonneg _)) (hK.const_mul _)
        exact ae_of_all _ (fun v => term_norm_le χ t hy n v)
    _ = (1 / ((n : ℝ) + 1) ^ a * y ^ a) * ∫ v : ℝ, ‖ker h ((a : ℂ) + (v : ℂ) * I)‖ :=
        integral_const_mul _ _
set_option maxHeartbeats 1500000 in
lemma term_tsum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) {h a y : ℝ}
    (ha : 1 < a) (v : ℝ) :
    (∑' n : ℕ, term χ t h a y n v) = FG (invL χ t) h y ((a : ℂ) + (v : ℂ) * I) := by
  have hs : 1 < ((a : ℂ) + (v : ℂ) * I).re := by simpa using ha
  unfold term FG invL
  rw [tsum_mul_right, tsum_mul_right, ← mc_LSeries χ t hs]
  congr 2
  have hsum : LSeriesSummable (mc χ t) ((a : ℂ) + (v : ℂ) * I) :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n hn => mc_norm_le χ t hn) hs
  rw [LSeries, hsum.tsum_eq_zero_add, LSeries.term_zero, zero_add]
  congr 1
  ext n
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
  ring
set_option maxHeartbeats 1500000 in
lemma single_inversion (hm : MellinW) (hd : KernelDom) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {h a y : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (ha : 3/4 ≤ a) (ha2 : a ≤ 2) (hy : 0 < y)
    (n : ℕ) :
    mc χ t (n + 1) * (wt h (((n + 1 : ℕ) : ℝ) / y) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ v : ℝ, term χ t h a y n v := by
  have hx : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [wt_inversion hm hd hh hh1 ha ha2 (div_pos hx hy)]
  rw [mul_left_comm]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with v
  unfold term
  rw [cpow_scale hx hy]
  push_cast
  ring
set_option maxHeartbeats 1500000 in
lemma smo_eq_tsum {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {h y : ℝ} (hh : 0 < h)
    (hy : 0 < y) :
    smo χ t h y = ∑' n : ℕ, mc χ t (n + 1) * (wt h (((n + 1 : ℕ) : ℝ) / y) : ℂ) := by
  rw [tsum_eq_sum (s := Finset.range ⌊(1 + h) * y⌋₊)]
  · unfold smo
    symm
    convert Finset.sum_Ico_add' (fun n : ℕ => mc χ t n *
      (wt h ((n : ℝ) / y) : ℂ)) 0 ⌊(1 + h) * y⌋₊ 1 using 1 <;>
      simp [Nat.Ico_zero_eq_range, Finset.Ico_add_one_right_eq_Icc]
  · intro n hn
    have hfloor : ⌊(1 + h) * y⌋₊ < n + 1 := by
      simp only [Finset.mem_range, not_lt] at hn
      omega
    have hb : (1 + h) * y < ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.floor_lt (show 0 ≤ (1 + h) * y by positivity)).1 hfloor
    have hz : wt h (((n + 1 : ℕ) : ℝ) / y) = 0 :=
      wt_vanish hh ((le_div_iff₀ hy).mpr hb.le)
    rw [hz, Complex.ofReal_zero, mul_zero]
set_option maxHeartbeats 1500000 in
theorem exact_mc (hm : MellinW) (hd : KernelDom) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t a h y : ℝ) (ha : 1 < a) (ha2 : a ≤ 2) (hh : 0 < h) (hh1 : h ≤ 1) (hy : 0 < y) :
    smo χ t h y = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ v : ℝ, FG (invL χ t) h y ((a : ℂ) + (v : ℂ) * I) := by
  have ha34 : (3 : ℝ) / 4 ≤ a := by linarith
  rw [smo_eq_tsum χ t hh hy]
  simp_rw [single_inversion hm hd χ t hh hh1 ha34 ha2 hy]
  rw [tsum_mul_left]
  congr 1
  rw [integral_tsum_of_summable_integral_norm
    (fun n => term_int hd χ t hh hh1 ha34 ha2 hy n)
    (term_summable hd χ t ha ha2 hh hh1 hy)]
  apply integral_congr_ae
  filter_upwards [] with v
  exact term_tsum χ t ha v
set_option maxHeartbeats 1500000 in
theorem main (hm : MellinW) (hd : KernelDom) : ExactMC := by
  intro q _ χ t a h y ha ha2 hh hh1 hy
  exact exact_mc hm hd χ t a h y ha ha2 hh hh1 hy
end ExactMC748
end

/- ExactMu748 -/
section
open MeasureTheory Complex
namespace ExactMu748
open ArcsMSCore ArcsMSChain
set_option maxHeartbeats 1500000 in
lemma FG_modOne (χ : DirichletCharacter ℂ 1) (h y : ℝ) {s : ℂ} (hs : s ≠ 1) :
    FG (invL χ 0) h y s = FG invZ h y s := by
  unfold FG invL invZ
  rw [Function.update_of_ne hs, DirichletCharacter.LFunction_modOne_eq]
  simp
set_option maxHeartbeats 1500000 in
theorem main (hE : ExactMC) : ExactMu := by
  intro χ α h y ha ha2 hh hh1 hy
  rw [hE 1 χ 0 α h y ha ha2 hh hh1 hy]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with v
  apply FG_modOne χ h y
  intro e
  have hre := congrArg Complex.re e
  simp at hre
  linarith
end ExactMu748
end

/- HoloInvL747 -/
section
namespace MSInvHol747
open ArcsMSCore ArcsMSChain Complex Set
set_option maxHeartbeats 1500000 in
theorem holoInvL : HoloInvL := by
  intro q _ χ t R hR s hs
  have hpole := (hR s hs).1
  have hnz := (hR s hs).2
  have dL := DirichletCharacter.differentiableAt_LFunction χ (s + (t : ℂ) * I) hpole
  have dtrans : DifferentiableAt ℂ (fun z : ℂ => z + (t : ℂ) * I) s :=
    differentiableAt_id.add (differentiableAt_const _)
  exact ((dL.inv hnz).comp s dtrans).differentiableWithinAt
end MSInvHol747
end

/- ContourTools746 -/
section
namespace ArcsMSContour746
open Complex ArcsMSCore ArcsMSChain
set_option maxHeartbeats 1500000 in
theorem norm_fg_le (hK : KernelDom) {G : ℂ → ℂ} {h y σ t B : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hσ : 3 / 4 ≤ σ) (hσ2 : σ ≤ 2)
    (hy : 0 < y) (hB : ‖G ((σ : ℂ) + (t : ℂ) * I)‖ ≤ B) :
    ‖FG G h y ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      B * y ^ σ * (16 / (h * (1 + t ^ 2))) := by
  have hp : ‖(y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)‖ = y ^ σ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
    simp
  unfold FG
  rw [norm_mul, norm_mul, hp]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hy.le _))
    (hK h σ t hh hh1 hσ hσ2) (norm_nonneg _)
    (mul_nonneg ((norm_nonneg _).trans hB) (Real.rpow_nonneg hy.le _))
end ArcsMSContour746
end

/- HorizBound746 -/
section
namespace ArcsMSHoriz746
open Complex ArcsMSCore ArcsMSChain
set_option maxHeartbeats 1500000 in
theorem main (hK : KernelDom) : HorizBoundG := by
  intro G s1 al h y T B hs1 hsa hal hh hh1 hy hB
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB s1 le_rfl hsa).1
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hden : 0 ≤ 16 / (h * (1 + T ^ 2)) := by positivity
  have hpoint : ∀ (t : ℝ), t ^ 2 = T ^ 2 →
      (∀ x, s1 ≤ x → x ≤ al → ‖G ((x : ℂ) + (t : ℂ) * I)‖ ≤ B) →
      ∀ x ∈ Set.uIoc s1 al,
        ‖FG G h y ((x : ℂ) + (t : ℂ) * I)‖ ≤
          B * y ^ al * (16 / (h * (1 + T ^ 2))) := by
    intro t ht hBt x hx
    rw [Set.uIoc_of_le hsa] at hx
    have hb := ArcsMSContour746.norm_fg_le hK hh hh1 (hs1.trans hx.1.le)
      (hx.2.trans hal) hy0 (hBt x hx.1.le hx.2)
    rw [ht] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy hx.2) hB0) hden)
  have hm := intervalIntegral.norm_integral_le_of_norm_le_const
    (hpoint (-T) (by ring) (fun x hx hxa => (hB x hx hxa).1))
  have hp := intervalIntegral.norm_integral_le_of_norm_le_const
    (hpoint T rfl (fun x hx hxa => (hB x hx hxa).2))
  rw [abs_of_nonneg (sub_nonneg.mpr hsa)] at hm hp
  unfold horizG
  calc
    _ ≤ ‖∫ x in s1..al, FG G h y ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖ +
        ‖∫ x in s1..al, FG G h y ((x : ℂ) + (T : ℂ) * I)‖ := norm_sub_le _ _
    _ ≤ (B * y ^ al * (16 / (h * (1 + T ^ 2)))) * (al - s1) +
        (B * y ^ al * (16 / (h * (1 + T ^ 2)))) * (al - s1) := add_le_add hm hp
    _ = 32 * (al - s1) * B * y ^ al / (h * (1 + T ^ 2)) := by ring
end ArcsMSHoriz746
end

/- KernelDomMS745 -/
section
namespace ArcsMSC3KD745
open Complex ArcsMSCore
set_option maxHeartbeats 1500000 in
lemma vline_sq (σ t : ℝ) :
    ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2 = σ ^ 2 + t ^ 2 := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, pow_two]
set_option maxHeartbeats 1500000 in
lemma vline_succ_sq (σ t : ℝ) :
    ‖((σ : ℂ) + (t : ℂ) * I) + 1‖ ^ 2 = (σ + 1) ^ 2 + t ^ 2 := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, pow_two]
set_option maxHeartbeats 1500000 in
lemma den_ge (σ t : ℝ) (hσ : 3 / 4 ≤ σ) :
    (9 / 16 : ℝ) * (1 + t ^ 2) ≤
      ‖(σ : ℂ) + (t : ℂ) * I‖ * ‖((σ : ℂ) + (t : ℂ) * I) + 1‖ := by
  have e1 := vline_sq σ t
  have e2 := vline_succ_sq σ t
  have hle : ‖(σ : ℂ) + (t : ℂ) * I‖ ≤ ‖((σ : ℂ) + (t : ℂ) * I) + 1‖ := by
    nlinarith [norm_nonneg ((σ : ℂ) + (t : ℂ) * I),
      norm_nonneg (((σ : ℂ) + (t : ℂ) * I) + 1)]
  have hsq : ‖(σ : ℂ) + (t : ℂ) * I‖ * ‖(σ : ℂ) + (t : ℂ) * I‖ ≤
      ‖(σ : ℂ) + (t : ℂ) * I‖ * ‖((σ : ℂ) + (t : ℂ) * I) + 1‖ :=
    mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  have hσ2 : (9 / 16 : ℝ) ≤ σ ^ 2 := by nlinarith
  nlinarith [sq_nonneg t]
set_option maxHeartbeats 1500000 in
lemma num_le (h σ t : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (hσ : σ ≤ 2) :
    ‖((1 + h : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * I) + 1) - 1‖ ≤ 9 := by
  have hpos : 0 < 1 + h := by linarith
  have hone : 1 ≤ 1 + h := by linarith
  have hrp : (1 + h) ^ (σ + 1) ≤ 8 := by
    calc
      (1 + h) ^ (σ + 1) ≤ (1 + h) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hone (by linarith)
      _ = (1 + h) ^ (3 : ℕ) := Real.rpow_natCast _ _
      _ ≤ (2 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ hpos.le (by linarith) _
      _ = 8 := by norm_num
  calc
    ‖((1 + h : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * I) + 1) - 1‖ ≤
        ‖((1 + h : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * I) + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = (1 + h) ^ (σ + 1) + 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      simp
    _ ≤ 9 := by linarith
set_option maxHeartbeats 1500000 in
theorem kernelDom : ArcsMSChain.KernelDom := by
  intro h σ t hh hh1 hσ hσ2
  have hD := den_ge σ t hσ
  have hN := num_le h σ t hh hh1 hσ2
  have h1t : 0 < 1 + t ^ 2 := by positivity
  have hD0 : 0 < ‖(σ : ℂ) + (t : ℂ) * I‖ * ‖((σ : ℂ) + (t : ℂ) * I) + 1‖ := by linarith
  have hhD : 0 < h * (‖(σ : ℂ) + (t : ℂ) * I‖ * ‖((σ : ℂ) + (t : ℂ) * I) + 1‖) :=
    mul_pos hh hD0
  rw [ArcsMSCore.ker, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hh, mul_assoc]
  apply (div_le_iff₀ hhD).2
  apply le_trans hN
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos hh h1t)).2
  nlinarith [mul_le_mul_of_nonneg_left hD hh.le]
end ArcsMSC3KD745
end

/- LeftBound746 -/
section
namespace ArcsMSLeft746
open Complex ArcsMSCore ArcsMSChain MeasureTheory
set_option maxHeartbeats 1500000 in
theorem main (hK : KernelDom) : LeftBoundG := by
  intro G σ h y T B hσ hσ2 hh hh1 hy hT hB
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by linarith) hT)
  let A : ℝ := 16 * B * y ^ σ / h
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hc : Continuous (fun t : ℝ => A * (1 / (1 + t ^ 2))) := by
    apply Continuous.mul continuous_const
    exact continuous_const.div (continuous_const.add (continuous_id.pow 2))
      (fun t => by positivity)
  have hpoint : ∀ t ∈ Set.Ioc (-T) T,
      ‖FG G h y ((σ : ℂ) + (t : ℂ) * I)‖ ≤ A * (1 / (1 + t ^ 2)) := by
    intro t ht
    have hb := ArcsMSContour746.norm_fg_le hK hh hh1 hσ hσ2 hy
      (hB t ht.1.le ht.2)
    convert hb using 1
    dsimp [A]
    field_simp
  have hatan : Real.arctan T - Real.arctan (-T) ≤ Real.pi := by
    have hp := Real.arctan_lt_pi_div_two T
    have hm := Real.neg_pi_div_two_lt_arctan (-T)
    linarith
  unfold vertG
  calc
    _ ≤ ∫ t in -T..T, A * (1 / (1 + t ^ 2)) :=
      intervalIntegral.norm_integral_le_of_norm_le (by linarith)
        (Filter.Eventually.of_forall hpoint) (hc.intervalIntegrable _ _)
    _ = A * (Real.arctan T - Real.arctan (-T)) := by
      rw [intervalIntegral.integral_const_mul, integral_one_div_one_add_sq]
    _ ≤ A * Real.pi := mul_le_mul_of_nonneg_left hatan hA
    _ = 16 * Real.pi * B * y ^ σ / h := by dsimp [A]; ring
end ArcsMSLeft746
end

/- MellinWMS745 -/
section
namespace ArcsMSC2MW745
open Complex ArcsMSCore Set
noncomputable def ramp (x : ℝ) : ℂ :=
  (Ioc (0 : ℝ) 1).indicator (fun u : ℝ => 1 - (u : ℂ)) x
set_option maxHeartbeats 1500000 in
lemma ramp_mellin (s : ℂ) (hs : 0 < s.re) :
    HasMellin ramp s (1 / s - 1 / (s + 1)) := by
  have hA := hasMellin_one_Ioc hs
  have hB := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simpa using (by linarith : 0 < s.re + 1))
  have hC := hasMellin_sub hA.1 hB.1
  rw [hA.2, hB.2] at hC
  simpa only [ramp, cpow_one, ← indicator_sub] using! hC
set_option maxHeartbeats 1500000 in
lemma ramp_dil_mellin (a : ℝ) (ha : 0 < a) (s : ℂ) (hs : 0 < s.re) :
    HasMellin (fun x : ℝ => ramp (a⁻¹ * x)) s ((a : ℂ) ^ s * (1 / s - 1 / (s + 1))) := by
  have hr := ramp_mellin s hs
  refine ⟨(MellinConvergent.comp_mul_left (inv_pos.mpr ha)).2 hr.1, ?_⟩
  rw [mellin_comp_mul_left ramp s (inv_pos.mpr ha), hr.2]
  simp only [Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg ha.le,
    Complex.cpow_neg, inv_inv, smul_eq_mul]
set_option maxHeartbeats 1500000 in
lemma ramp_eq (x : ℝ) :
    ramp x = if 0 < x then (max (1 - x) 0 : ℝ) else 0 := by
  by_cases hx : 0 < x
  · by_cases hx1 : x ≤ 1
    · simp [ramp, mem_Ioc, hx, hx1]
    · have hneg : 1 - x ≤ 0 := by linarith
      simp [ramp, mem_Ioc, hx, hx1, max_eq_right hneg]
  · simp [ramp, mem_Ioc, hx]
set_option maxHeartbeats 1500000 in
lemma ramp_dil_eq (a x : ℝ) (ha : 0 < a) :
    (a : ℂ) * ramp (a⁻¹ * x) = if 0 < x then (max (a - x) 0 : ℝ) else 0 := by
  rw [ramp_eq]
  have hiff : 0 < a⁻¹ * x ↔ 0 < x := mul_pos_iff_of_pos_left (inv_pos.mpr ha)
  simp only [hiff]
  split_ifs with hx
  · rw [← Complex.ofReal_mul]
    congr 1
    rw [mul_max_of_nonneg _ _ ha.le, mul_zero]
    congr 1
    field_simp
  · simp
set_option maxHeartbeats 1500000 in
lemma wt_split (h : ℝ) (hh : 0 < h) :
    (fun x : ℝ => (wt h x : ℂ)) =
      (fun x : ℝ => (h : ℂ)⁻¹ * (((1 + h : ℝ) : ℂ) * ramp ((1 + h)⁻¹ * x) - ramp x)) := by
  funext x
  rw [ramp_dil_eq (1 + h) x (by linarith), ramp_eq]
  unfold wt
  split_ifs with hx
  · push_cast
    ring
  · simp
set_option maxHeartbeats 1500000 in
theorem mellinW : ArcsMSChain.MellinW := by
  intro h s hh hs
  have ha : 0 < 1 + h := by linarith
  have hr := ramp_mellin s hs
  have hrd := ramp_dil_mellin (1 + h) ha s hs
  have hsc := hasMellin_const_smul hrd.1 (((1 + h : ℝ) : ℂ))
  rw [hrd.2] at hsc
  have hdf := hasMellin_sub hsc.1 hr.1
  rw [hsc.2, hr.2] at hdf
  have hfin := hasMellin_const_smul hdf.1 ((h : ℂ)⁻¹)
  rw [hdf.2] at hfin
  simp only [smul_eq_mul] at hfin
  rw [← wt_split h hh] at hfin
  convert hfin using 1
  have hs0 : s ≠ 0 := by
    intro he
    simp [he] at hs
  have hs1 : s + 1 ≠ 0 := by
    intro he
    have hre := congrArg Complex.re he
    simp at hre
    linarith
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have ha0 : ((1 + h : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  unfold ArcsMSCore.ker
  rw [Complex.cpow_add s 1 ha0, Complex.cpow_one]
  field_simp
  ring
end ArcsMSC2MW745
end

/- MsttAssembly750 -/
section
namespace MsttAssembly750
open ArcsMS ArcsMSCore ArcsMSChain Complex
set_option maxHeartbeats 1500000 in
theorem invLAt_pos {A C1 C X0 : ℝ} (H : InvLAt A C1 C X0) :
    InvLAt A (max C1 0) (max C 1) (max X0 3) := by
  intro X hX q hq0 χ hq σ τ h1 h2 h3
  have hX0 : X0 ≤ X := le_trans (le_max_left _ _) hX
  have hX3 : (3 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨hne, hb⟩ := H X hX0 q χ hq σ τ h1 h2 h3
  refine ⟨hne, le_trans hb ?_⟩
  have hL1 : 1 ≤ Real.log X := by
    have he : Real.exp 1 ≤ X := le_trans (le_of_lt Real.exp_one_lt_d9) (by linarith)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 1) he
  have hpow : Real.log X ^ C1 ≤ Real.log X ^ (max C1 0) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hpos : 0 < Real.log X ^ C1 := Real.rpow_pos_of_pos (by linarith) _
  have hpos' : 0 < Real.log X ^ (max C1 0) := Real.rpow_pos_of_pos (by linarith) _
  rcases le_or_gt 0 C with hC | hC
  · calc C * Real.log X ^ C1 ≤ C * Real.log X ^ (max C1 0) := mul_le_mul_of_nonneg_left hpow hC
      _ ≤ max C 1 * Real.log X ^ (max C1 0) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hpos'.le
  · have hneg : C * Real.log X ^ C1 < 0 := mul_neg_of_neg_of_pos hC hpos
    have hnn : 0 ≤ max C 1 * Real.log X ^ (max C1 0) :=
      mul_nonneg (le_trans zero_le_one (le_max_right _ _)) hpos'.le
    linarith
end MsttAssembly750
end

/- MuAnalytic749 -/
section
open Complex Set Metric ArcsMSCore ArcsMSChain
namespace MuAnalytic749
set_option maxHeartbeats 1500000 in
theorem invZ_eq :
    invZ =
      fun s => (s - 1) / DirichletCharacter.LFunctionTrivChar₁ 1 s := by
  change Function.update (fun s : ℂ => (riemannZeta s)⁻¹) 1 0 = _
  ext s
  rcases eq_or_ne s 1 with rfl | hs
  · simp
  · rw [Function.update_of_ne hs]
    simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs]
    have hL : DirichletCharacter.LFunctionTrivChar 1 s = riemannZeta s := by
      simp [DirichletCharacter.LFunctionTrivChar]
    rw [hL]
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    rw [div_mul_eq_div_div, div_self hs1, one_div]
set_option maxHeartbeats 1500000 in
lemma g_eq {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = (s - 1) * riemannZeta s := by
  simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs]
  have hL : DirichletCharacter.LFunctionTrivChar 1 s = riemannZeta s := by
    simp [DirichletCharacter.LFunctionTrivChar]
  rw [hL]
set_option maxHeartbeats 1500000 in
lemma g_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s ≠ 0 := by
  by_cases h1 : s = 1
  · subst h1
    exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
  · rw [g_eq h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_le_re hs)
set_option maxHeartbeats 1500000 in
theorem boxZeta : BoxZeta := by
  have hgc : Continuous (DirichletCharacter.LFunctionTrivChar₁ 1) :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).continuous
  have hKc : IsCompact ((fun τ : ℝ => (1 : ℂ) + (τ : ℂ) * I) '' Icc (-11) 11) :=
    isCompact_Icc.image (by fun_prop)
  have hU : IsOpen {s : ℂ | DirichletCharacter.LFunctionTrivChar₁ 1 s ≠ 0} :=
    isOpen_ne_fun hgc continuous_const
  have hKU : (fun τ : ℝ => (1 : ℂ) + (τ : ℂ) * I) '' Icc (-11) 11 ⊆
      {s : ℂ | DirichletCharacter.LFunctionTrivChar₁ 1 s ≠ 0} := by
    rintro _ ⟨τ, -, rfl⟩
    apply g_ne_zero_of_one_le_re
    simp
  obtain ⟨δ, hδ, hδU⟩ := hKc.exists_cthickening_subset_open hU hKU
  have hδ0pos : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  have hδ0le : min δ (1 / 2) ≤ δ := min_le_left _ _
  have hδ0half : min δ (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hgbox : ∀ s : ℂ, 1 - min δ (1 / 2) ≤ s.re → |s.im| ≤ 11 →
      DirichletCharacter.LFunctionTrivChar₁ 1 s ≠ 0 := by
    intro s h1 h2
    by_cases hre : 1 ≤ s.re
    · exact g_ne_zero_of_one_le_re hre
    · push_neg at hre
      have hmem : (1 : ℂ) + (s.im : ℂ) * I ∈
          (fun τ : ℝ => (1 : ℂ) + (τ : ℂ) * I) '' Icc (-11) 11 := ⟨s.im, abs_le.mp h2, rfl⟩
      have hdist : dist s ((1 : ℂ) + (s.im : ℂ) * I) ≤ δ := by
        have e : s - ((1 : ℂ) + (s.im : ℂ) * I) = ((s.re - 1 : ℝ) : ℂ) := by
          apply Complex.ext <;> simp
        rw [Complex.dist_eq, e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        linarith
      exact hδU (Metric.mem_cthickening_of_dist_le _ _ _ _ hmem hdist)
  have hBc : IsCompact ((fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) ''
      (Icc (1 - min δ (1 / 2)) 2 ×ˢ Icc (-11) 11)) :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hBg : ∀ s ∈ (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) ''
      (Icc (1 - min δ (1 / 2)) 2 ×ˢ Icc (-11) 11),
      DirichletCharacter.LFunctionTrivChar₁ 1 s ≠ 0 := by
    rintro _ ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, rfl⟩
    apply hgbox
    · simpa using hx1
    · simpa using abs_le.mpr ⟨hy1, hy2⟩
  have hcont : ContinuousOn (fun s : ℂ => (s - 1) / DirichletCharacter.LFunctionTrivChar₁ 1 s)
      ((fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) ''
        (Icc (1 - min δ (1 / 2)) 2 ×ˢ Icc (-11) 11)) :=
    ContinuousOn.div (by fun_prop) hgc.continuousOn hBg
  obtain ⟨C0, hC0⟩ := hBc.exists_bound_of_continuousOn hcont
  refine ⟨min δ (1 / 2), hδ0pos, hδ0half, C0, fun s h1 h2 h3 => ⟨fun hs1 hz => ?_, ?_⟩⟩
  · have := hgbox s h1 h3
    rw [g_eq hs1, hz, mul_zero] at this
    exact this rfl
  · have hsB : s ∈ (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) ''
        (Icc (1 - min δ (1 / 2)) 2 ×ˢ Icc (-11) 11) :=
      ⟨(s.re, s.im), ⟨⟨h1, h2⟩, abs_le.mp h3⟩, Complex.re_add_im s⟩
    rw [invZ_eq]
    exact hC0 s hsB
set_option maxHeartbeats 1500000 in
theorem invZ_differentiableAt {s : ℂ} (hs : s = 1 ∨ riemannZeta s ≠ 0) :
    DifferentiableAt ℂ invZ s := by
  rw [invZ_eq]
  apply DifferentiableAt.div (by fun_prop)
    ((DirichletCharacter.differentiable_LFunctionTrivChar₁ 1) s)
  by_cases h1 : s = 1
  · subst h1
    exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
  · rw [g_eq h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (hs.resolve_left h1)
set_option maxHeartbeats 1500000 in
theorem shiftMu (hShift : ShiftG) : ShiftMu := by
  intro σ₁ α h y T hσ hσα hh hy hT hzero
  apply hShift invZ σ₁ α h y T hσ hσα hh hy hT
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  apply invZ_differentiableAt
  by_cases h1 : s = 1
  · exact Or.inl h1
  · exact Or.inr (hzero s hs h1)
end MuAnalytic749
end

/- MuAssembly749 -/
section
open Complex Finset ArcsMSChain
namespace MuAssembly749
set_option maxHeartbeats 1500000 in
lemma mu_abs_sum_le {x : ℝ} (hx : 0 ≤ x) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ x := by
  calc
    |∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤
        ∑ n ∈ Icc 1 ⌊x⌋₊, |((ArithmeticFunction.moebius n : ℤ) : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
    _ = (⌊x⌋₊ : ℝ) := by simp
    _ ≤ x := Nat.floor_le hx
set_option maxHeartbeats 1500000 in
lemma norm_complex_sum (x : ℝ) :
    ‖∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ =
      |∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| := by
  have hcast : (∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ)) =
      ((∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]
set_option maxHeartbeats 1500000 in
theorem assembly_nonneg (A K X1 : ℝ) (hA : 0 ≤ A)
    (hbound : ∀ x : ℝ, X1 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤
        K * x * Real.log x ^ (-A)) :
    ∀ x : ℝ, 2 ≤ x →
      |∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤
        max K (Real.log (max X1 2) ^ A) * x * Real.log x ^ (-A) := by
  intro x hx
  have hxpos : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hweight : 0 ≤ Real.log x ^ (-A) := (Real.rpow_pos_of_pos hlogpos _).le
  by_cases hlarge : X1 ≤ x
  · rw [← norm_complex_sum]
    exact (hbound x hlarge).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hxpos.le) hweight)
  · have hxm : x ≤ max X1 2 := (le_of_not_ge hlarge).trans (le_max_left _ _)
    have hlogs : Real.log x ≤ Real.log (max X1 2) := Real.log_le_log hxpos hxm
    have hp : Real.log x ^ A ≤ Real.log (max X1 2) ^ A :=
      Real.rpow_le_rpow hlogpos.le hlogs hA
    have hcancel : Real.log x ^ A * Real.log x ^ (-A) = 1 := by
      rw [← Real.rpow_add hlogpos]
      simp
    have hone : 1 ≤ max K (Real.log (max X1 2) ^ A) * Real.log x ^ (-A) := by
      rw [← hcancel]
      exact mul_le_mul_of_nonneg_right (hp.trans (le_max_right _ _)) hweight
    calc
      |∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ x :=
        mu_abs_sum_le hxpos.le
      _ ≤ x * (max K (Real.log (max X1 2) ^ A) * Real.log x ^ (-A)) := by
        simpa using mul_le_mul_of_nonneg_left hone hxpos.le
      _ = max K (Real.log (max X1 2) ^ A) * x * Real.log x ^ (-A) := by ring
set_option maxHeartbeats 1500000 in
theorem muAssembly : MuAssembly := by
  intro A K X1 hA hbound
  exact ⟨max K (Real.log (max X1 2) ^ A), assembly_nonneg A K X1 hA.le hbound⟩
end MuAssembly749
end

/- MuCore755 -/
section
namespace MuCore755
open ArcsMS ArcsMSCore ArcsMSChain Complex Finset
set_option maxHeartbeats 1500000 in
theorem main (hSmooth : SmoothErrMC) (hExact : ExactMu) (hRight : RightLineZ)
    (hTrunc : TruncG) (hShift : ShiftMu) (hLeft : LeftBoundG) (hHoriz : HorizBoundG)
    (hSplit : SplitMu) (hParams : ParamsMu) : MuCore := by
  intro A C1 C X0 hA hC1 hC hInv hBox
  obtain ⟨δ0, hδ, hδhalf, C0, hbox⟩ := hBox
  have hC0 : 0 ≤ C0 := (norm_nonneg (invZ 1)).trans
    (hbox 1 (by simp; linarith) (by norm_num) (by norm_num)).2
  obtain ⟨K, XP, HP⟩ := hParams A C1 C δ0 C0 hA hC1 hC hδ hC0
  refine ⟨K, max X0 XP, ?_⟩
  intro X hX
  have hXX0 : X0 ≤ X := (le_max_left _ _).trans hX
  have hXXP : XP ≤ X := (le_max_right _ _).trans hX
  obtain ⟨hX3,hq,hh,hh1,hT,hTX,ha,ha2,hs,hsδ,hs1,herr⟩ := HP X hXXP
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hsa : sig1 1 X ≤ alp X := by linarith
  have hT0 : 0 ≤ Tp A C1 X := hT.le
  have hrect := hSplit A C1 C X0 δ0 C0 hInv hbox X hXX0 hq
    (sig1 1 X) (alp X) (Tp A C1 X) hsδ (le_refl _) hsa ha2 hT0 (by linarith)
  have memrect (u v : ℝ) (hu : sig1 1 X ≤ u) (hua : u ≤ alp X)
      (hv : -Tp A C1 X ≤ v) (hvT : v ≤ Tp A C1 X) :
      (u:ℂ)+(v:ℂ)*I ∈ Set.uIcc (sig1 1 X) (alp X) ×ℂ
        Set.uIcc (-Tp A C1 X) (Tp A C1 X) := by
    rw [Complex.mem_reProdIm, Set.uIcc_of_le hsa,
      Set.uIcc_of_le (by linarith : -Tp A C1 X ≤ Tp A C1 X)]
    simpa only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      zero_mul, sub_self, add_zero, add_im, mul_im, mul_one, zero_add] using
      (show u ∈ Set.Icc (sig1 1 X) (alp X) ∧
        v ∈ Set.Icc (-Tp A C1 X) (Tp A C1 X) from ⟨⟨hu,hua⟩,⟨hv,hvT⟩⟩)
  have hshift := hShift (sig1 1 X) (alp X) (hp A X) X (Tp A C1 X)
    (by linarith) hsa hh hX0 hT0 (fun s hs => (hrect s hs).1)
  let B := max C0 (C*Real.log X^C1)
  have hleft := hLeft invZ (sig1 1 X) (hp A X) X (Tp A C1 X) B
    hs (by linarith) hh hh1 hX0 hT0 (fun v hv hvT =>
      (hrect _ (memrect _ _ (le_refl _) hsa hv hvT)).2)
  have hhoriz := hHoriz invZ (sig1 1 X) (alp X) (hp A X) X (Tp A C1 X) B
    hs hsa ha2 hh hh1 hX1 (fun u hu hua => ⟨
      (hrect _ (memrect u _ hu hua (le_refl _) (by linarith))).2,
      (hrect _ (memrect u _ hu hua (by linarith) (le_refl _))).2⟩)
  obtain ⟨hcont,hbound⟩ := hRight (alp X) ha
  have htrunc := hTrunc invZ (alp X) (hp A X) X (Tp A C1 X)
    (1+1/(alp X-1)) (by linarith) ha2 hh hh1 hX0 hT hcont hbound
  let χ : DirichletCharacter ℂ 1 := 1
  have hexact := hExact χ (alp X) (hp A X) X ha ha2 hh hh1 hX0
  rw [← hexact] at htrunc
  have hsmooth := hSmooth 1 χ 0 (hp A X) X hh hX0
  have hc : 0 ≤ 1/(2*Real.pi) := by positivity
  have hnorm : ‖((1/(2*Real.pi):ℝ):ℂ)‖ = 1/(2*Real.pi) := Complex.norm_of_nonneg hc
  have hside : ‖((1/(2*Real.pi):ℝ):ℂ)*vertG invZ (alp X) (hp A X) X (Tp A C1 X)‖ ≤
      1/(2*Real.pi)*(16*Real.pi*B*X^(sig1 1 X)/(hp A X)+
        32*(alp X-sig1 1 X)*B*X^(alp X)/(hp A X*(1+(Tp A C1 X)^2))) := by
    rw [norm_mul, hnorm, hshift]
    calc
      _ ≤ 1/(2*Real.pi)*(‖vertG invZ (sig1 1 X) (hp A X) X (Tp A C1 X)‖+
        ‖I*horizG invZ (sig1 1 X) (alp X) (hp A X) X (Tp A C1 X)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hc
      _ = 1/(2*Real.pi)*(‖vertG invZ (sig1 1 X) (hp A X) X (Tp A C1 X)‖+
        ‖horizG invZ (sig1 1 X) (alp X) (hp A X) X (Tp A C1 X)‖) := by
          rw [norm_mul, norm_I, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hleft hhoriz) hc
  have hpre : ‖pre χ 0 X‖ ≤ err (hp A X) (Tp A C1 X) (alp X) (sig1 1 X) B X := by
    calc
      ‖pre χ 0 X‖ ≤ ‖pre χ 0 X-smo χ 0 (hp A X) X‖+‖smo χ 0 (hp A X) X‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ (hp A X*X+1)+‖smo χ 0 (hp A X) X‖ := add_le_add hsmooth (le_refl _)
      _ ≤ (hp A X*X+1)+
          (‖smo χ 0 (hp A X) X-((1/(2*Real.pi):ℝ):ℂ)*vertG invZ (alp X) (hp A X) X (Tp A C1 X)‖+
           ‖((1/(2*Real.pi):ℝ):ℂ)*vertG invZ (alp X) (hp A X) X (Tp A C1 X)‖) :=
        add_le_add (le_refl _) (norm_le_norm_sub_add _ _)
      _ ≤ _ := by dsimp [err]; linarith
  have hχ (n : ℕ) : χ (n : ZMod 1) = 1 := by
    have hn : (n : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [hn, map_one]
  have hpre_eq : pre χ 0 X = ∑ n ∈ Icc 1 ⌊X⌋₊, ((ArithmeticFunction.moebius n:ℤ):ℂ) := by
    apply Finset.sum_congr rfl
    intro n hn
    simp only [mc, ofReal_zero, zero_mul, neg_zero, cpow_zero, mul_one, hχ]
  rw [← hpre_eq]
  exact hpre.trans herr
end MuCore755
end

/- MuParamsBounds755 -/
section
namespace MuParams755
open ArcsMSCore ArcsMSChain Filter Asymptotics
set_option maxHeartbeats 1500000 in
lemma pow_mul (x a b : ℝ) (hx : 0 < x) : x ^ a * x ^ b = x ^ (a+b) :=
  (Real.rpow_add hx a b).symm
set_option maxHeartbeats 1500000 in
lemma denominator_bounds (L : ℝ) (hL : 3 ≤ L) :
    let D := L^(5/6:ℝ)
    L ^ (2/3:ℝ) ≤ D ∧ D ≤ 300 * L ^ (5/6:ℝ) := by
  exact ⟨Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num),
    le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) (by norm_num)⟩
set_option maxHeartbeats 1500000 in
lemma log_power_eventually (b : ℝ) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, b * Real.log L ≤ L^(1/6:ℝ)/1200 := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/6)).bound
    (by positivity : (0:ℝ)<1/(1200*b))
  filter_upwards [h, eventually_ge_atTop (1:ℝ)] with L h hL
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ L) _)] at h
  have hb0 : b ≠ 0 := ne_of_gt hb
  calc
    b * Real.log L ≤ b * (1/(1200*b)*L^(1/6:ℝ)) := mul_le_mul_of_nonneg_left h hb.le
    _ = L^(1/6:ℝ)/1200 := by field_simp
set_option maxHeartbeats 1500000 in
lemma shifted_power_eventually (b : ℝ) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop,
      (Real.exp L) ^ (sig1 1 (Real.exp L)) ≤ Real.exp L * L ^ (-b) := by
  filter_upwards [log_power_eventually b hb, eventually_ge_atTop (3:ℝ)] with L hsmall hL
  let D := L^(5/6:ℝ)
  obtain ⟨hDl,hDu⟩ := denominator_bounds L hL
  change L^(2/3:ℝ) ≤ D at hDl
  change D ≤ 300*L^(5/6:ℝ) at hDu
  have hL0 : 0 < L := by linarith
  have hD0 : 0 < D := lt_of_lt_of_le (Real.rpow_pos_of_pos hL0 _) hDl
  have hd : dlt 1 (Real.exp L) = 1/D := by
    simp [dlt, D]
  have hsave : b*Real.log L ≤ L/(4*D) := by
    apply (le_div_iff₀ (by positivity : 0<4*D)).2
    calc
      b*Real.log L*(4*D) ≤ (L^(1/6:ℝ)/1200)*(4*(300*L^(5/6:ℝ))) := by
        gcongr
      _ = L := by
        rw [show (5/6:ℝ)=1-1/6 by norm_num, Real.rpow_sub hL0, Real.rpow_one]
        field_simp <;> ring
  rw [Real.rpow_def_of_pos (Real.exp_pos L), Real.log_exp,
    Real.rpow_def_of_pos hL0, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  dsimp [sig1]
  rw [hd]
  calc
    L * (1 - 1 / D / 4) = L - L/(4*D) := by ring
    _ ≤ L - b*Real.log L := by linarith
    _ = L + Real.log L * -b := by ring
end MuParams755
end

/- MuParamsError755 -/
section
namespace MuParams755
open ArcsMSCore ArcsMSChain Filter Asymptotics
set_option maxHeartbeats 1500000 in
lemma error_bound (A C1 C C0 L : ℝ) (hA : 0 < A) (hC1 : 0 ≤ C1)
    (hC : 0 ≤ C) (hC0 : 0 ≤ C0) (hL : 3 ≤ L)
    (hsmall : L^A ≤ Real.exp L)
    (hsig : 3/4 ≤ sig1 1 (Real.exp L))
    (hsig1 : sig1 1 (Real.exp L) < 1)
    (hsave : (Real.exp L)^(sig1 1 (Real.exp L)) ≤
      Real.exp L * L^(-(2*A+C1+1))) :
    err (hp A (Real.exp L)) (Tp A C1 (Real.exp L)) (alp (Real.exp L))
      (sig1 1 (Real.exp L)) (max C0 (C * Real.log (Real.exp L)^C1)) (Real.exp L) ≤
      (194 + (16*Real.pi+192)*(C+C0)) * Real.exp L * Real.log (Real.exp L)^(-A) := by
  let X := Real.exp L
  let h := L^(-A)
  let T := L^(2*A+C1+1)
  let a := 1+1/L
  let s := sig1 1 X
  let B := max C0 (C*L^C1)
  let Q := C+C0
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hX0 : 0 < X := Real.exp_pos _
  have hh0 : 0 < h := Real.rpow_pos_of_pos hL0 _
  have hT0 : 0 < T := Real.rpow_pos_of_pos hL0 _
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have ha : 1 < a := by
    have : 0 < 1/L := by positivity
    dsimp [a]; linarith
  have ha2 : a ≤ 2 := by
    have hd : 1/L ≤ 1 := (div_le_iff₀ hL0).2 (by simpa using hL1)
    dsimp [a]; linarith
  have hs : 0 ≤ s := by dsimp [s,X]; linarith
  have has : 0 ≤ a-s := by dsimp [s,X]; linarith
  have has2 : a-s ≤ 2 := by linarith
  have hB0 : 0 ≤ B := le_trans hC0 (le_max_left _ _)
  have hB : B ≤ Q*L^C1 := by
    have hpow := Real.one_le_rpow hL1 hC1
    apply max_le
    · dsimp [Q]
      nlinarith [Real.rpow_pos_of_pos hL0 C1]
    · dsimp [Q]
      nlinarith [Real.rpow_pos_of_pos hL0 C1]
  have hXa : X^a ≤ 3*X := by
    have heq : X^a = X*Real.exp 1 := by
      dsimp [X,a]
      rw [Real.rpow_def_of_pos (Real.exp_pos L), Real.log_exp]
      rw [show L*(1+1/L)=L+1 by field_simp]
      exact Real.exp_add _ _
    rw [heq]
    have := Real.exp_one_lt_d9
    nlinarith
  have hM : 1+1/(a-1) ≤ 2*L := by
    have heq : 1/(a-1)=L := by dsimp [a]; field_simp <;> ring
    rw [heq]; linarith
  have hXh : 1 ≤ X*h := by
    dsimp [h]
    rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hL0 A)).2 (by dsimp [X]; simpa using hsmall)
  have hhT : h*h*T = L^(C1+1) := by
    dsimp [h,T]
    rw [pow_mul L _ _ hL0, pow_mul L _ _ hL0]
    congr 1; ring
  have hhTl : L ≤ h*h*T := by
    rw [hhT]
    calc
      L = L^(1:ℝ) := (Real.rpow_one L).symm
      _ ≤ L^(C1+1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have et : 32*(1+1/(a-1))*X^a/(h*T) ≤ 192*X*h := by
    apply (div_le_iff₀ (mul_pos hh0 hT0)).2
    calc
      _ ≤ 32*(2*L)*(3*X) := by gcongr
      _ = 192*X*L := by ring
      _ ≤ 192*X*(h*h*T) := mul_le_mul_of_nonneg_left hhTl (by positivity)
      _ = _ := by ring
  have hleftpow : (Q*L^C1)*(X*L^(-(2*A+C1+1)))/h ≤ Q*X*h := by
    have heq : L^C1*L^(-(2*A+C1+1))/h = h/L := by
      dsimp [h]
      rw [pow_mul L _ _ hL0, ← Real.rpow_sub hL0]
      calc
        _ = L^(-A-1) := by congr 1; ring
        _ = L^(-A)/L := by rw [Real.rpow_sub hL0, Real.rpow_one]
    calc
      _ = Q*X*(L^C1*L^(-(2*A+C1+1))/h) := by ring
      _ = Q*X*(h/L) := by rw [heq]
      _ ≤ Q*X*h := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (div_le_iff₀ hL0).2 (by nlinarith)
  have el : 16*Real.pi*B*X^s/h ≤ 16*Real.pi*Q*X*h := by
    calc
      _ ≤ 16*Real.pi*(Q*L^C1)*(X*L^(-(2*A+C1+1)))/h := by
        gcongr
      _ = 16*Real.pi*((Q*L^C1)*(X*L^(-(2*A+C1+1)))/h) := by ring
      _ ≤ 16*Real.pi*(Q*X*h) := mul_le_mul_of_nonneg_left hleftpow (by positivity)
      _ = _ := by ring
  have hden : L^C1 ≤ h*h*T^2 := by
    have heq : h*h*T^2 = L^(2*A+2*C1+2) := by
      dsimp [h,T]
      rw [← Real.rpow_natCast T 2]
      dsimp [T]
      rw [← Real.rpow_mul hL0.le, pow_mul L _ _ hL0, pow_mul L _ _ hL0]
      congr 1; ring
    rw [heq]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have eh : 32*(a-s)*B*X^a/(h*(1+T^2)) ≤ 192*Q*X*h := by
    apply (div_le_iff₀ (by positivity : 0<h*(1+T^2))).2
    calc
      _ ≤ 32*2*(Q*L^C1)*(3*X) := by gcongr
      _ = 192*Q*X*L^C1 := by ring
      _ ≤ 192*Q*X*(h*h*T^2) := mul_le_mul_of_nonneg_left hden (by positivity)
      _ ≤ 192*Q*X*(h*h*(1+T^2)) := by gcongr; nlinarith
      _ = _ := by ring
  have hc : 0 ≤ 1/(2*Real.pi) := by positivity
  have hc1 : 1/(2*Real.pi) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*Real.pi)).2
    have := Real.pi_gt_three; linarith
  have es : h*X+1 ≤ 2*X*h := by linarith
  simp only [err, hp, Tp, alp, Real.log_exp]
  change (h*X+1)+32*(1+1/(a-1))*X^a/(h*T)+
    1/(2*Real.pi)*(16*Real.pi*B*X^s/h+32*(a-s)*B*X^a/(h*(1+T^2))) ≤
      (194+(16*Real.pi+192)*Q)*X*h
  calc
    _ ≤ 2*X*h + 192*X*h + 1/(2*Real.pi)*(16*Real.pi*Q*X*h+192*Q*X*h) := by gcongr
    _ ≤ 2*X*h + 192*X*h + 1*(16*Real.pi*Q*X*h+192*Q*X*h) := by gcongr
    _ = _ := by ring
end MuParams755
end

/- MuParams755 -/
section
namespace MuParams755
open ArcsMSCore ArcsMSChain Filter Asymptotics
set_option maxHeartbeats 1500000 in
theorem main : ParamsMu := by
  intro A C1 C δ0 C0 hA hC1 hC hδ hC0
  have hb : 0 < 2*A+C1+1 := by linarith
  have hT := (isLittleO_rpow_exp_atTop (2*A+C1+1)).bound (by norm_num : (0:ℝ)<1)
  have hh := (isLittleO_rpow_exp_atTop A).bound (by norm_num : (0:ℝ)<1)
  have hδlarge := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).eventually_ge_atTop
    (1/(4*δ0))
  have hev : ∀ᶠ L : ℝ in atTop,
      3 ≤ Real.exp L ∧ 1 ≤ Real.log (Real.exp L)^A ∧
      0 < hp A (Real.exp L) ∧ hp A (Real.exp L) ≤ 1 ∧
      0 < Tp A C1 (Real.exp L) ∧ Tp A C1 (Real.exp L) ≤ Real.exp L ∧
      1 < alp (Real.exp L) ∧ alp (Real.exp L) ≤ 2 ∧
      3/4 ≤ sig1 1 (Real.exp L) ∧ 1-δ0 ≤ sig1 1 (Real.exp L) ∧ sig1 1 (Real.exp L) < 1 ∧
      err (hp A (Real.exp L)) (Tp A C1 (Real.exp L)) (alp (Real.exp L))
        (sig1 1 (Real.exp L)) (max C0 (C*Real.log (Real.exp L)^C1)) (Real.exp L) ≤
        (194+(16*Real.pi+192)*(C+C0))*Real.exp L*Real.log (Real.exp L)^(-A) := by
    filter_upwards [hT, hh, hδlarge, shifted_power_eventually (2*A+C1+1) hb,
      eventually_ge_atTop (3:ℝ)] with L hT hh hδlarge hsave hL
    have hL0 : 0 < L := by linarith
    have hL1 : 1 ≤ L := by linarith
    have hT' : L^(2*A+C1+1) ≤ Real.exp L := by
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.rpow_pos_of_pos hL0 _), one_mul] using hT
    have hh' : L^A ≤ Real.exp L := by
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.rpow_pos_of_pos hL0 _), one_mul] using hh
    let D := L^(5/6:ℝ)
    have hDl : L^(2/3:ℝ) ≤ D := (denominator_bounds L hL).1
    have hD1 : 1 ≤ D := (Real.one_le_rpow hL1 (by norm_num)).trans hDl
    have hD0 : 0 < D := by linarith
    have hd : dlt 1 (Real.exp L) = 1/D := by
      simp [dlt, D]
    have hdpos : 0 < dlt 1 (Real.exp L) := by rw [hd]; positivity
    have hd1 : dlt 1 (Real.exp L) ≤ 1 := by
      rw [hd]; exact (div_le_iff₀ hD0).2 (by simpa using hD1)
    have hdd : dlt 1 (Real.exp L)/4 ≤ δ0 := by
      rw [hd]
      have hbd : 1/(4*δ0) ≤ D := hδlarge.trans hDl
      have hprod := (div_le_iff₀ (by positivity : 0<4*δ0)).mp hbd
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<4)).2
      apply (div_le_iff₀ hD0).2
      nlinarith
    have hs : 3/4 ≤ sig1 1 (Real.exp L) := by dsimp [sig1]; linarith
    have hsδ : 1-δ0 ≤ sig1 1 (Real.exp L) := by dsimp [sig1]; linarith
    have hs1 : sig1 1 (Real.exp L) < 1 := by dsimp [sig1]; linarith
    have ha1 : 1 < alp (Real.exp L) := by
      simp only [alp,Real.log_exp]
      have : 0 < 1/L := by positivity
      linarith
    have ha2 : alp (Real.exp L) ≤ 2 := by
      simp only [alp,Real.log_exp]
      have hd : 1/L ≤ 1 := (div_le_iff₀ hL0).2 (by simpa using hL1)
      linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ha1, ha2, hs, hsδ, hs1,
      error_bound A C1 C C0 L hA hC1 hC hC0 hL hh' hs hs1 hsave⟩
    · have := Real.add_one_le_exp L; linarith
    · simpa only [Real.log_exp] using Real.one_le_rpow hL1 hA.le
    · simpa only [hp,Real.log_exp] using Real.rpow_pos_of_pos hL0 (-A)
    · simpa only [hp,Real.log_exp] using Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith : -A≤0)
    · simpa only [Tp,Real.log_exp] using Real.rpow_pos_of_pos hL0 (2*A+C1+1)
    · simpa only [Tp,Real.log_exp] using hT'
  obtain ⟨L0,HL⟩ := eventually_atTop.mp hev
  refine ⟨194+(16*Real.pi+192)*(C+C0), Real.exp L0, ?_⟩
  intro X hX
  have hx0 : 0 < X := (Real.exp_pos L0).trans_le hX
  have hlog : L0 ≤ Real.log X := by
    calc
      L0 = Real.log (Real.exp L0) := (Real.log_exp L0).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos L0) hX
  simpa only [Real.exp_log hx0] using HL (Real.log X) hlog
end MuParams755
end

/- Params758Bounds -/
section
namespace ArcsMSParams758
open ArcsMSCore ArcsMSChain Filter Asymptotics
set_option maxHeartbeats 1500000 in
lemma log_small (r c : ℝ) (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, Real.log L ≤ c * L^r := by
  have H := (isLittleO_log_rpow_atTop hr).bound hc
  filter_upwards [H, eventually_ge_atTop (1:ℝ)] with L h hL
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ L) _)] using h
set_option maxHeartbeats 1500000 in
lemma denominator (A L : ℝ) (q : ℕ) (hA : 0 ≤ A) (hL : 3 ≤ L)
    (hq : 1 ≤ q) (hqL : (q:ℝ) ≤ L^A) :
    let D := L^(5/6:ℝ)
    1 ≤ D ∧ D ≤ 300*(A+1)*L^(5/6:ℝ) := by
  exact ⟨Real.one_le_rpow (by linarith) (by norm_num),
    le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) (by linarith)⟩
set_option maxHeartbeats 1500000 in
lemma log_y_bounds (a L y : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hL : 3 ≤ L) (haL : 4 ≤ a*L)
    (hylo : (Real.exp L)^a/2 ≤ y) (hyhi : y ≤ 2*(Real.exp L)^a) :
    0 < y ∧ 1 ≤ Real.log y ∧ a*L/2 ≤ Real.log y ∧ Real.log y ≤ 2*L := by
  have hxp : 0 < (Real.exp L)^a := Real.rpow_pos_of_pos (Real.exp_pos L) _
  have hyp : 0 < y := lt_of_lt_of_le (by positivity) hylo
  have hl2 : Real.log 2 ≤ 1 := by
    have H := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at H ⊢
    exact H
  have hlo := Real.log_le_log (show 0 < (Real.exp L)^a/2 by positivity) hylo
  rw [Real.log_div (ne_of_gt hxp) (by norm_num), Real.log_rpow (Real.exp_pos L),
    Real.log_exp] at hlo
  have hhi := Real.log_le_log hyp hyhi
  rw [Real.log_mul (by norm_num) hxp.ne', Real.log_rpow (Real.exp_pos L),
    Real.log_exp] at hhi
  have haLu : a*L ≤ L := by nlinarith
  exact ⟨hyp, by linarith, by linarith, by linarith⟩
set_option maxHeartbeats 1500000 in
lemma uniform_saving (A a b : ℝ) (hA : 0 < A) (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ L^A →
      ∀ y : ℝ, (Real.exp L)^a/2 ≤ y → y ≤ 2*(Real.exp L)^a →
        3/4 ≤ sig1 q (Real.exp L) ∧ sig1 q (Real.exp L) < 1 ∧
        y^(sig1 q (Real.exp L)) ≤ y*L^(-b) := by
  let M := 300*(A+1)
  have hMp : 0 < M := by dsimp [M]; positivity
  have hs := log_small (1/6) (a/(8*M*b)) (by norm_num) (by positivity)
  filter_upwards [hs, eventually_ge_atTop (3:ℝ), eventually_ge_atTop (4/a)]
    with L hlog hL haL
  intro q hq hqL y hylo hyhi
  have hLp : 0 < L := by linarith
  have haL' : 4 ≤ a*L := by
    have := (div_le_iff₀ ha).mp haL
    nlinarith
  obtain ⟨hyp, hly1, hlylo, hlyhi⟩ := log_y_bounds a L y ha ha1 hL haL' hylo hyhi
  let D := L^(5/6:ℝ)
  obtain ⟨hD1,hDup⟩ := denominator A L q hA.le hL hq hqL
  change 1 ≤ D at hD1
  change D ≤ M*L^(5/6:ℝ) at hDup
  have hDp : 0 < D := by linarith
  have hd : dlt q (Real.exp L) = 1/D := by
    simp [dlt, D]
  have hdpos : 0 < dlt q (Real.exp L) := by rw [hd]; positivity
  have hd1 : dlt q (Real.exp L) ≤ 1 := by
    rw [hd]; exact (div_le_iff₀ hDp).2 (by simpa using hD1)
  refine ⟨by dsimp [sig1]; linarith, by dsimp [sig1]; linarith, ?_⟩
  have hsave : b*Real.log L ≤ Real.log y/(4*D) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*D)).2
    calc
      b*Real.log L*(4*D) ≤ b*(a/(8*M*b)*L^(1/6:ℝ))*(4*(M*L^(5/6:ℝ))) := by
        gcongr
      _ = a*L/2 := by
        rw [show (5/6:ℝ)=1-1/6 by norm_num, Real.rpow_sub hLp, Real.rpow_one]
        field_simp <;> ring
      _ ≤ Real.log y := hlylo
  rw [Real.rpow_def_of_pos hyp, Real.rpow_def_of_pos hLp,
    ← Real.exp_log hyp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [Real.log_exp]
  dsimp [sig1]
  rw [hd]
  calc
    Real.log y * (1-1/D/4) = Real.log y - Real.log y/(4*D) := by ring
    _ ≤ Real.log y - b*Real.log L := by linarith
    _ = Real.log y + Real.log L * -b := by ring
end ArcsMSParams758
end

/- Params758Error -/
section
namespace ArcsMSParams758
open ArcsMSCore ArcsMSChain Filter Asymptotics
set_option maxHeartbeats 1500000 in
lemma error_estimate (A C1 C L y s : ℝ) (hA : 0 < A) (hC1 : 0 ≤ C1)
    (hC : 0 ≤ C) (hL : 3 ≤ L) (hyp : 0 < y)
    (hly : 1 ≤ Real.log y) (hlyu : Real.log y ≤ 2*L)
    (hybig : L^A ≤ y) (hs : 3/4 ≤ s) (hs1 : s < 1)
    (hshift : y^s ≤ y*L^(-(2*A+C1))) :
    err (L^(-A)) (L^(2*A+C1+1)) (alp y) s (C*L^C1) y ≤
      (290+(16*Real.pi+192)*C)*y*L^(-A) := by
  let h := L^(-A)
  let T := L^(2*A+C1+1)
  let a := alp y
  have hLp : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hh : 0 < h := Real.rpow_pos_of_pos hLp _
  have ht : 0 < T := Real.rpow_pos_of_pos hLp _
  have hlog : 0 < Real.log y := by linarith
  have hya : y^a ≤ 3*y := by
    have heq : y^a = y*Real.exp 1 := by
      dsimp [a, alp]
      rw [Real.rpow_def_of_pos hyp, show Real.log y*(1+1/Real.log y)=Real.log y+1 by field_simp]
      rw [Real.exp_add, Real.exp_log hyp]
    rw [heq]
    have he := Real.exp_one_lt_d9
    nlinarith
  have ha1 : 1 < a := by
    have : 0 < 1/Real.log y := by positivity
    dsimp [a,alp]; linarith
  have ha2 : a ≤ 2 := by
    have : 1/Real.log y ≤ 1 := (div_le_iff₀ hlog).2 (by simpa using hly)
    dsimp [a,alp]; linarith
  have has0 : 0 ≤ a-s := by linarith
  have has2 : a-s ≤ 2 := by linarith
  have hM : 1+1/(a-1) ≤ 3*L := by
    have heq : 1/(a-1)=Real.log y := by dsimp [a,alp]; field_simp <;> ring
    rw [heq]; linarith
  have hhT : h*h*T = L^(C1+1) := by
    dsimp [h,T]
    rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
    congr 1; ring
  have hden : L ≤ h*h*T := by
    rw [hhT]
    calc
      L = L^(1:ℝ) := (Real.rpow_one L).symm
      _ ≤ L^(C1+1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hbig : 1 ≤ y*h := by
    dsimp [h]
    rw [Real.rpow_neg hLp.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hLp A)).2 (by simpa using hybig)
  have trunc : 32*(1+1/(a-1))*y^a/(h*T) ≤ 288*y*h := by
    apply (div_le_iff₀ (mul_pos hh ht)).2
    calc
      _ ≤ 32*(3*L)*(3*y) := by gcongr
      _ = 288*y*L := by ring
      _ ≤ 288*y*(h*h*T) := by gcongr
      _ = _ := by ring
  have hlcancel : L^C1 * L^(-(2*A+C1)) / h = h := by
    dsimp [h]
    rw [← Real.rpow_add hLp, ← Real.rpow_sub hLp]
    congr 1; ring
  have left : 16*Real.pi*(C*L^C1)*y^s/h ≤ 16*Real.pi*C*y*h := by
    calc
      _ ≤ 16*Real.pi*(C*L^C1)*(y*L^(-(2*A+C1)))/h := by gcongr
      _ = 16*Real.pi*C*y*(L^C1*L^(-(2*A+C1))/h) := by ring
      _ = _ := by rw [hlcancel]
  have hden2 : L^C1 ≤ h*h*(1+T^2) := by
    have heq : h*h*T^2 = L^(2*A+2*C1+2) := by
      dsimp [h,T]
      rw [← Real.rpow_natCast (L^(2*A+C1+1)) 2, ← Real.rpow_mul hLp.le]
      rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
      congr 1; ring
    calc
      _ ≤ L^(2*A+2*C1+2) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ = h*h*T^2 := heq.symm
      _ ≤ h*h*(1+T^2) := by nlinarith [sq_nonneg h]
  have horiz : 32*(a-s)*(C*L^C1)*y^a/(h*(1+T^2)) ≤ 192*C*y*h := by
    apply (div_le_iff₀ (by positivity : 0<h*(1+T^2))).2
    calc
      _ ≤ 32*2*(C*L^C1)*(3*y) := by gcongr
      _ = 192*C*y*L^C1 := by ring
      _ ≤ 192*C*y*(h*h*(1+T^2)) := by gcongr
      _ = _ := by ring
  have hpi : 0 ≤ 1/(2*Real.pi) := by positivity
  have hpi1 : 1/(2*Real.pi) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).2
    have := Real.pi_gt_three; linarith
  have hside : 0 ≤ 16*Real.pi*C*y*h+192*C*y*h := by positivity
  change (h*y+1)+32*(1+1/(a-1))*y^a/(h*T)+
    1/(2*Real.pi)*(16*Real.pi*(C*L^C1)*y^s/h+
      32*(a-s)*(C*L^C1)*y^a/(h*(1+T^2))) ≤ (290+(16*Real.pi+192)*C)*y*h
  calc
    _ ≤ 2*y*h+288*y*h+1/(2*Real.pi)*(16*Real.pi*C*y*h+192*C*y*h) := by
      gcongr
      linarith
    _ ≤ 2*y*h+288*y*h+1*(16*Real.pi*C*y*h+192*C*y*h) := by gcongr
    _ = _ := by ring
end ArcsMSParams758
end

/- Params758 -/
section
namespace ArcsMSParams758
open ArcsMSCore ArcsMSChain Filter Asymptotics
set_option maxHeartbeats 1500000 in
theorem main : ParamsMS := by
  intro A a C1 C hA ha ha1 hC1 hC
  let K := 290+(16*Real.pi+192)*C
  have hb : 0 < 2*A+C1 := by linarith
  have ht := (isLittleO_rpow_exp_atTop (2*A+C1+1)).bound (show (0:ℝ)<1 by norm_num)
  have hg := log_small 1 (a/(2*A)) (by norm_num) (by positivity)
  have ev : ∀ᶠ L : ℝ in atTop, ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ L^A →
      ∀ y : ℝ, (Real.exp L)^a/2 ≤ y → y ≤ 2*(Real.exp L)^a →
      3 ≤ Real.exp L ∧ 2 ≤ (Real.exp L)^a ∧ 1 ≤ y ∧
      0 < hp A (Real.exp L) ∧ hp A (Real.exp L) ≤ 1 ∧
      0 < Tp A C1 (Real.exp L) ∧ Tp A C1 (Real.exp L) ≤ Real.exp L ∧
      Tp A C1 (Real.exp L)+11 ≤ T1p A C1 (Real.exp L) ∧
      1 < alp y ∧ alp y ≤ 2 ∧
      3/4 ≤ sig1 q (Real.exp L) ∧ sig1 q (Real.exp L) < 1 ∧
      err (hp A (Real.exp L)) (Tp A C1 (Real.exp L)) (alp y)
        (sig1 q (Real.exp L)) (C*L^C1) y ≤ K*y*L^(-A) := by
    filter_upwards [ht, hg, uniform_saving A a (2*A+C1) hA ha ha1 hb,
      eventually_ge_atTop (12:ℝ), eventually_ge_atTop (4/a)]
      with L hT hg hsave hL haL
    intro q hq hqL y hylo hyhi
    have hL3 : 3 ≤ L := by linarith
    have hLp : 0 < L := by linarith
    have hL1 : 1 ≤ L := by linarith
    have haL' : 4 ≤ a*L := by
      have := (div_le_iff₀ ha).mp haL
      nlinarith
    obtain ⟨hyp, hly1, hlylo, hlyhi⟩ := log_y_bounds a L y ha ha1 hL3 haL' hylo hyhi
    have hlyp : 0 < Real.log y := by linarith
    obtain ⟨hs,hs1,hshift⟩ := hsave q hq hqL y hylo hyhi
    have hT' : L^(2*A+C1+1) ≤ Real.exp L := by
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.rpow_pos_of_pos hLp _), one_mul] using hT
    have hAlog : A*Real.log L ≤ a*L/2 := by
      rw [Real.rpow_one] at hg
      calc
        A*Real.log L ≤ A*(a/(2*A)*L) := mul_le_mul_of_nonneg_left hg hA.le
        _ = a*L/2 := by field_simp <;> ring
    have hl2 : Real.log 2 ≤ 1 := by
      have H := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
      norm_num at H ⊢
      exact H
    have hbig : L^A ≤ (Real.exp L)^a/2 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
      have H : Real.log L*A+Real.log 2 ≤ L*a := by nlinarith
      have Hexp := Real.exp_le_exp.mpr H
      rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2)] at Hexp
      simpa only [Real.rpow_def_of_pos hLp, Real.rpow_def_of_pos (Real.exp_pos L),
        Real.log_exp] using Hexp
    have hXpow : 2 ≤ (Real.exp L)^a := by
      rw [Real.rpow_def_of_pos (Real.exp_pos L), Real.log_exp]
      have := Real.add_one_le_exp (L*a)
      nlinarith
    have hTone : 1 ≤ Tp A C1 (Real.exp L) := by
      simpa only [Tp,Real.log_exp] using Real.one_le_rpow hL1 (by linarith : 0 ≤ 2*A+C1+1)
    have hheight : Tp A C1 (Real.exp L)+11 ≤ T1p A C1 (Real.exp L) := by
      have hEq : T1p A C1 (Real.exp L) = Tp A C1 (Real.exp L)*L := by
        simp only [Tp,T1p,Real.log_exp]
        rw [show 2*A+C1+2=(2*A+C1+1)+1 by ring, Real.rpow_add hLp, Real.rpow_one]
      rw [hEq]
      nlinarith
    have ha1' : 1 < alp y := by
      have : 0 < 1/Real.log y := by positivity
      dsimp [alp]; linarith
    have ha2' : alp y ≤ 2 := by
      have : 1/Real.log y ≤ 1 := (div_le_iff₀ hlyp).2 (by simpa using hly1)
      dsimp [alp]; linarith
    refine ⟨?_, hXpow, ?_, ?_, ?_, ?_, ?_, hheight, ha1', ha2', hs, hs1, ?_⟩
    · have := Real.add_one_le_exp L; linarith
    · linarith
    · simpa only [hp,Real.log_exp] using Real.rpow_pos_of_pos hLp (-A)
    · simpa only [hp,Real.log_exp] using
        Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith : -A ≤ 0)
    · simpa only [Tp,Real.log_exp] using Real.rpow_pos_of_pos hLp (2*A+C1+1)
    · simpa only [Tp,Real.log_exp] using hT'
    · simpa only [hp,Tp,Real.log_exp] using
        error_estimate A C1 C L y (sig1 q (Real.exp L)) hA hC1 hC hL3 hyp hly1 hlyhi
          (hbig.trans hylo) hs hs1 hshift
  obtain ⟨L0, HL⟩ := eventually_atTop.mp ev
  refine ⟨K, Real.exp L0, ?_⟩
  intro X hX q hq hqL y hylo hyhi
  have hXp : 0 < X := (Real.exp_pos L0).trans_le hX
  have hlog : L0 ≤ Real.log X := by
    calc
      L0 = Real.log (Real.exp L0) := (Real.log_exp L0).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos L0) hX
  have H := HL (Real.log X) hlog q hq hqL y
  simpa only [Real.exp_log hXp] using H (by simpa only [Real.exp_log hXp] using hylo)
    (by simpa only [Real.exp_log hXp] using hyhi)
end ArcsMSParams758
end

/- HalfAbel750 -/
section
namespace HalfAbel750
open Finset Complex
set_option maxHeartbeats 1500000 in
theorem weighted_diff {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    0 ≤ 1 / Real.sqrt x - 1 / Real.sqrt y ∧
    x * (1 / Real.sqrt x - 1 / Real.sqrt y) ≤ Real.sqrt y - Real.sqrt x := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.2 (hx.trans_le hxy)
  have hsxy : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
  have hd : 0 ≤ Real.sqrt y - Real.sqrt x := sub_nonneg.2 hsxy
  constructor
  · exact sub_nonneg.2 ((one_div_le_one_div hsy hsx).2 hsxy)
  · have hi : x * (1 / Real.sqrt x - 1 / Real.sqrt y) =
        (Real.sqrt x / Real.sqrt y) * (Real.sqrt y - Real.sqrt x) := by
      field_simp
      nlinarith [Real.sq_sqrt hx.le]
    rw [hi]
    exact mul_le_of_le_one_left hd ((div_le_one hsy).2 hsxy)
set_option maxHeartbeats 1500000 in
theorem inv_sqrt_mul {x : ℝ} (hx : 0 < x) : (1 / Real.sqrt x) * x = Real.sqrt x := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  apply (mul_left_cancel₀ hsx.ne')
  field_simp
  nlinarith [Real.sq_sqrt hx.le]
set_option maxHeartbeats 1500000 in
theorem norm_abel (c : ℕ → ℂ) (m n : ℕ) (R : ℝ) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hR : 0 ≤ R)
    (hp : ∀ i : ℕ, m - 1 ≤ i → i ≤ n → ‖∑ j ∈ range (i + 1), c j‖ ≤ R * i) :
    ‖∑ i ∈ Ico m (n + 1), (1 / Real.sqrt i) • c i‖ ≤ 2 * R * Real.sqrt n := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hw : ∀ i : ℕ, 0 ≤ 1 / Real.sqrt i := fun i => by positivity
  have he : m - 1 + 1 = m := by omega
  rw [sum_Ico_by_parts (fun i : ℕ => 1 / Real.sqrt i) c (by omega : m < n + 1)]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have htop : ‖(1 / Real.sqrt n) • ∑ i ∈ range (n + 1), c i‖ ≤ R * Real.sqrt n := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw n)]
    calc (1 / Real.sqrt n) * ‖∑ i ∈ range (n + 1), c i‖
      ≤ (1 / Real.sqrt n) * (R * n) := mul_le_mul_of_nonneg_left (hp n (by omega) le_rfl) (hw n)
      _ = R * Real.sqrt n := by rw [mul_left_comm, inv_sqrt_mul hn]
  have hbot : ‖(1 / Real.sqrt m) • ∑ i ∈ range m, c i‖ ≤ R * Real.sqrt m := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw m)]
    calc (1 / Real.sqrt m) * ‖∑ i ∈ range m, c i‖
      ≤ (1 / Real.sqrt m) * (R * (m - 1 : ℕ)) :=
        mul_le_mul_of_nonneg_left (by simpa only [he] using hp (m - 1) le_rfl (by omega)) (hw m)
      _ ≤ (1 / Real.sqrt m) * (R * m) := by gcongr; exact_mod_cast Nat.sub_le m 1
      _ = R * Real.sqrt m := by rw [mul_left_comm, inv_sqrt_mul hm']
  have hdiff : ‖∑ i ∈ Ico m n, ((1 / Real.sqrt (i + 1) - 1 / Real.sqrt i) •
      ∑ j ∈ range (i + 1), c j)‖ ≤ R * (Real.sqrt n - Real.sqrt m) := by
    calc _ ≤ ∑ i ∈ Ico m n, ‖(1 / Real.sqrt (i + 1) - 1 / Real.sqrt i) •
          ∑ j ∈ range (i + 1), c j‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Ico m n, R * (Real.sqrt (i + 1) - Real.sqrt i) := by
        apply sum_le_sum
        intro i hi
        have him : m ≤ i := (mem_Ico.1 hi).1
        have hin : i < n := (mem_Ico.1 hi).2
        have hip : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
        obtain ⟨hpos, hle⟩ := weighted_diff hip (show (i : ℝ) ≤ i + 1 by linarith)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by simpa using neg_nonpos.2 hpos)]
        calc _ = (1 / Real.sqrt i - 1 / Real.sqrt (i + 1)) * ‖∑ j ∈ range (i + 1), c j‖ := by ring
          _ ≤ (1 / Real.sqrt i - 1 / Real.sqrt (i + 1)) * (R * i) :=
            mul_le_mul_of_nonneg_left (hp i (by omega) (by omega)) hpos
          _ ≤ R * (Real.sqrt (i + 1) - Real.sqrt i) := by nlinarith [mul_le_mul_of_nonneg_left hle hR]
      _ = R * (Real.sqrt n - Real.sqrt m) := by
        rw [← mul_sum]
        congr 1
        simpa only [Nat.cast_add, Nat.cast_one] using sum_Ico_sub (fun i : ℕ => Real.sqrt (i : ℝ)) hmn
  calc _ ≤ ‖(1 / Real.sqrt n) • ∑ i ∈ range (n + 1), c i‖ +
          ‖(1 / Real.sqrt m) • ∑ i ∈ range m, c i‖ +
          ‖∑ i ∈ Ico m n, (1 / Real.sqrt (i + 1) - 1 / Real.sqrt i) •
            ∑ j ∈ range (i + 1), c j‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ 2 * R * Real.sqrt n := by linarith
end HalfAbel750
end

/- PartSumHalf750 -/
section
namespace PartSumHalf750
open Finset Complex ArcsMS ArcsMSCore ArcsMSChain
set_option maxHeartbeats 1500000 in
theorem term_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (l : ℕ) (hl : 0 < l) :
    ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l /
      (l : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) =
    (1 / Real.sqrt l) • mc χ t l := by
  have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hl)
  have hs : (Real.sqrt l : ℂ) = (l : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg l)]
    push_cast
    rfl
  rw [Complex.real_smul, mc]
  push_cast
  rw [hs, Complex.cpow_add _ _ hl0, Complex.cpow_neg]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring
set_option maxHeartbeats 1500000 in
theorem prefix_nat {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (i : ℕ) :
    pre χ t (i : ℝ) = ∑ j ∈ range (i + 1), mc χ t j := by
  have hset : Icc 1 i = Ico 1 (i + 1) := by ext j; simp
  simp only [pre, Nat.floor_natCast]
  rw [hset, sum_Ico_eq_sub _ (by omega : 1 ≤ i + 1)]
  simp [mc]
set_option maxHeartbeats 1500000 in
theorem main : PartSumHalf := by
  intro q χ t N K E hN hK hE hp a b ha hb
  have hN0 : 0 ≤ N := by linarith
  have hR : 0 ≤ K * E := mul_nonneg hK hE
  have hright : 0 ≤ 3 * K * N ^ (1 / 2 : ℝ) * E := by positivity
  have hmR : N ≤ (⌈a⌉₊ : ℝ) := ha.trans (Nat.le_ceil a)
  have hm : 2 ≤ ⌈a⌉₊ := by exact_mod_cast (show (2 : ℝ) ≤ (⌈a⌉₊ : ℝ) by linarith)
  by_cases hb0 : 0 ≤ b
  · by_cases hmn : ⌈a⌉₊ ≤ ⌊b⌋₊
    · have hnR : (⌊b⌋₊ : ℝ) ≤ 2 * N := (Nat.floor_le hb0).trans hb
      have hlow : N / 2 ≤ ((⌈a⌉₊ - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ ⌈a⌉₊)]
        norm_num
        linarith
      have hprefix : ∀ i : ℕ, ⌈a⌉₊ - 1 ≤ i → i ≤ ⌊b⌋₊ →
          ‖∑ j ∈ range (i + 1), mc χ t j‖ ≤ (K * E) * i := by
        intro i hi hi2
        rw [← prefix_nat]
        have h := hp (i : ℝ) (hlow.trans (Nat.cast_le.mpr hi)) ((Nat.cast_le.mpr hi2).trans hnR)
        convert h using 1 <;> ring
      have H := HalfAbel750.norm_abel (mc χ t) ⌈a⌉₊ ⌊b⌋₊ (K * E) (by omega) hmn hR hprefix
      have hset : Icc ⌈a⌉₊ ⌊b⌋₊ = Ico ⌈a⌉₊ (⌊b⌋₊ + 1) := by ext j; simp
      have heq : (∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊,
          ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l /
            (l : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
          ∑ l ∈ Ico ⌈a⌉₊ (⌊b⌋₊ + 1), (1 / Real.sqrt l) • mc χ t l := by
        rw [← hset]
        apply sum_congr rfl
        intro l hl
        exact term_eq χ t l (by have := (mem_Icc.1 hl).1; omega)
      rw [heq]
      have hsN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg N
      have hs : 2 * Real.sqrt (⌊b⌋₊ : ℝ) ≤ 3 * Real.sqrt N := by
        have hs0 := Real.sqrt_nonneg (⌊b⌋₊ : ℝ)
        have hs1 := Real.sq_sqrt (Nat.cast_nonneg ⌊b⌋₊ : (0 : ℝ) ≤ ⌊b⌋₊)
        have hs2 := Real.sq_sqrt hN0
        nlinarith
      calc _ ≤ 2 * (K * E) * Real.sqrt ⌊b⌋₊ := H
        _ ≤ 3 * K * N ^ (1 / 2 : ℝ) * E := by
          rw [← Real.sqrt_eq_rpow]
          nlinarith [mul_le_mul_of_nonneg_left hs hR]
    · rw [Icc_eq_empty_of_lt (by omega : ⌊b⌋₊ < ⌈a⌉₊), sum_empty, norm_zero]
      exact hright
  · rw [Nat.floor_of_nonpos (le_of_not_ge hb0), Icc_eq_empty_of_lt (by omega : 0 < ⌈a⌉₊), sum_empty, norm_zero]
    exact hright
end PartSumHalf750
end

/- Probe732 -/
section
namespace PrimProbe732
open Finset ArithmeticFunction

noncomputable def supp (q : ℕ) : ArithmeticFunction ℂ :=
  toArithmeticFunction (fun n => if ∀ p ∈ n.primeFactors, p ∣ q then 1 else 0)
set_option maxHeartbeats 1500000 in
lemma supp_at {q n : ℕ} (hn : n ≠ 0) :
    supp q n = if ∀ p ∈ n.primeFactors, p ∣ q then 1 else 0 := by
  simp [supp, toArithmeticFunction, hn]
set_option maxHeartbeats 1500000 in
lemma supp_mult (q : ℕ) : (supp q).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨?_, ?_⟩
  · simp [supp, toArithmeticFunction]
  · intro m n hm hn hmn
    simp only [supp_at hm, supp_at hn, supp_at (mul_ne_zero hm hn),
      Nat.primeFactors_mul hm hn, forall_mem_union]
    split_ifs <;> simp_all
set_option maxHeartbeats 1500000 in
lemma supp_pow (q p k : ℕ) (hp : p.Prime) :
    supp q (p ^ k) = if k = 0 ∨ p ∣ q then 1 else 0 := by
  cases k with
  | zero => simp [supp, toArithmeticFunction]
  | succ k =>
    simp [supp_at (pow_ne_zero _ hp.ne_zero), Nat.primeFactors_pow_succ,
      hp.primeFactors]
set_option maxHeartbeats 1500000 in
lemma mu_supp_pow (q p k : ℕ) (hp : p.Prime) :
    ((moebius : ArithmeticFunction ℂ) * supp q) (p ^ (k+1)) =
      supp q (p ^ (k+1)) - supp q (p ^ k) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => (moebius : ArithmeticFunction ℂ) a * supp q b),
    Nat.sum_divisors_prime_pow hp]
  let f : ℕ → ℂ := fun i => (moebius : ArithmeticFunction ℂ) (p^i) *
    supp q (p^(k+1) / p^i)
  change ∑ i ∈ range (k+1+1), f i = _
  have hsmall : ∑ i ∈ range (k+1+1), f i = ∑ i ∈ range 2, f i := by
    symm
    apply sum_subset (range_mono (by omega))
    intro i hi hi₂
    have hii : 2 ≤ i := by simp only [mem_range] at hi₂; omega
    simp [f, ArithmeticFunction.moebius_apply_prime_pow hp (by omega : i ≠ 0),
      show i ≠ 1 by omega]
  rw [hsmall]
  simp only [sum_range_succ, sum_range_zero, zero_add, f, pow_zero,
    ArithmeticFunction.intCoe_apply, moebius_apply_one, Int.cast_one, one_mul,
    Nat.div_one, pow_one, moebius_apply_prime hp, Int.cast_neg, neg_mul]
  rw [show p^(k+1) / p = p^k by rw [pow_succ, Nat.mul_div_left _ hp.pos]]
  ring
set_option maxHeartbeats 1500000 in
lemma mu_supp (q : ℕ) :
    (moebius : ArithmeticFunction ℂ) * supp q =
      (moebius : ArithmeticFunction ℂ).pmul
        (toArithmeticFunction ((1 : DirichletCharacter ℂ q) ·)) := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (isMultiplicative_moebius.intCast.mul (supp_mult q)) _
    (isMultiplicative_moebius.intCast.pmul
      (DirichletCharacter.isMultiplicative_toArithmeticFunction _))).mpr
  intro p k hp
  cases k with
  | zero =>
    simp only [pow_zero, ArithmeticFunction.mul_apply_one, ArithmeticFunction.pmul_apply]
    simp [supp, toArithmeticFunction]
  | succ k =>
    rw [mu_supp_pow q p k hp, supp_pow q p (k+1) hp, supp_pow q p k hp]
    rw [ArithmeticFunction.pmul_apply, ← DirichletCharacter.apply_eq_toArithmeticFunction_apply _ (pow_ne_zero _ hp.ne_zero), ArithmeticFunction.intCoe_apply]
    by_cases hd : p ∣ q
    · have hz : (1 : DirichletCharacter ℂ q) (p ^ (k+1) : ℕ) = 0 := by
        apply MulChar.map_nonunit
        rw [ZMod.isUnit_iff_coprime]
        intro hc
        exact (hp.coprime_iff_not_dvd.mp ((Nat.coprime_pow_left_iff (by omega : 0 < k+1) p q).mp hc)) hd
      rw [hz, mul_zero]
      simp only [hd, or_true, ite_true, sub_self]
    · have hc : (p^(k+1)).Coprime q := (hp.coprime_iff_not_dvd.mpr hd).pow_left _
      have ho : (1 : DirichletCharacter ℂ q) (p ^ (k+1) : ℕ) = 1 :=
        MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hc)
      rw [ho, mul_one, moebius_apply_prime_pow hp (by omega : k+1 ≠ 0)]
      cases k <;> simp [hd]
set_option maxHeartbeats 1500000 in
lemma primitive_times_principal {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    χ.primitiveCharacter n * (1 : DirichletCharacter ℂ q) n = χ n := by
  by_cases hc : n.Coprime q
  · have hi : IsCoprime (n : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
    have he := χ.primitiveCharacter_apply_of_isCoprime hi
    simpa [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hc)] using he
  · have hnu : ¬ IsUnit (n : ZMod q) := by simpa only [ZMod.isUnit_iff_coprime] using hc
    rw [MulChar.map_nonunit _ hnu, MulChar.map_nonunit _ hnu, mul_zero]
set_option maxHeartbeats 1500000 in
lemma convolution (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ((moebius n : ℤ) : ℂ) * χ n =
      ∑ ak ∈ n.divisorsAntidiagonal,
        (if ∀ p ∈ ak.1.primeFactors, p ∣ q then χ.primitiveCharacter ak.1 else 0) *
          (((moebius ak.2 : ℤ) : ℂ) * χ.primitiveCharacter ak.2) := by
  have hc := congrArg (fun f : ArithmeticFunction ℂ => f n) (mu_supp q)
  by_cases hn : n = 0
  · subst n; simp
  have hprod : ∀ ak ∈ n.divisorsAntidiagonal,
      χ.primitiveCharacter ak.1 * χ.primitiveCharacter ak.2 = χ.primitiveCharacter n := by
    intro ak hak
    rw [← map_mul, ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hak).1]
  rw [← primitive_times_principal χ n]
  calc
    ((moebius n : ℤ) : ℂ) * (χ.primitiveCharacter n * (1 : DirichletCharacter ℂ q) n) =
        χ.primitiveCharacter n * (((moebius : ArithmeticFunction ℂ) * supp q) n) := by
      rw [hc, ArithmeticFunction.pmul_apply]; simp [toArithmeticFunction, hn]; ring
    _ = ∑ ak ∈ n.divisorsAntidiagonal,
        (if ∀ p ∈ ak.1.primeFactors, p ∣ q then χ.primitiveCharacter ak.1 else 0) *
          (((moebius ak.2 : ℤ) : ℂ) * χ.primitiveCharacter ak.2) := by
      rw [mul_comm (moebius : ArithmeticFunction ℂ) (supp q), mul_apply, mul_sum]
      apply sum_congr rfl
      intro ak hak
      rw [supp_at (Nat.ne_zero_of_mem_divisorsAntidiagonal hak).1]
      by_cases hs : ∀ p ∈ ak.1.primeFactors, p ∣ q
      · simp only [if_pos hs, one_mul, ArithmeticFunction.intCoe_apply]
        rw [← hprod ak hak]; ring
      · simp only [if_neg hs, mul_zero, zero_mul]
end PrimProbe732
end

/- Prefix732 -/
section
namespace PrimProbe732
open Finset
set_option maxHeartbeats 1500000 in
lemma convolution_prefix_nat (N : ℕ) (F : ℕ → ℕ → ℂ) :
    ∑ n ∈ Icc 1 N, ∑ ak ∈ n.divisorsAntidiagonal, F ak.1 ak.2 =
      ∑ a ∈ Icc 1 N, ∑ k ∈ Icc 1 (N / a), F a k := by
  rw [sum_sigma', sum_sigma']
  apply sum_bij (fun z _ => ⟨z.2.1, z.2.2⟩)
  · intro z hz
    obtain ⟨hzN, hzdiv⟩ := mem_sigma.mp hz
    obtain ⟨heq, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hzdiv
    obtain ⟨ha, hk⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hzdiv
    have ha1 : 1 ≤ z.2.1 := Nat.one_le_iff_ne_zero.mpr ha
    have hk1 : 1 ≤ z.2.2 := Nat.one_le_iff_ne_zero.mpr hk
    apply mem_sigma.mpr
    constructor
    · apply mem_Icc.mpr
      exact ⟨ha1, (Nat.le_mul_of_pos_right _ hk1).trans (heq ▸ (mem_Icc.mp hzN).2)⟩
    · apply mem_Icc.mpr
      exact ⟨hk1, (Nat.le_div_iff_mul_le ha1).mpr (by simpa [mul_comm, heq] using (mem_Icc.mp hzN).2)⟩
  · intro z hz w hw heq
    have hp : z.2 = w.2 := by
      have hfst := congrArg Sigma.fst heq
      have hsnd := congrArg (fun z : (_ : ℕ) × ℕ => z.2) heq
      exact Prod.ext hfst hsnd
    have hzprod := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hz).2).1
    have hwprod := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hw).2).1
    have hn : z.1 = w.1 := by rw [← hzprod, ← hwprod, hp]
    exact Sigma.ext hn (heq_of_eq hp)
  · intro z hz
    obtain ⟨ha, hk⟩ := mem_sigma.mp hz
    have ha1 := (mem_Icc.mp ha).1
    have hk1 := (mem_Icc.mp hk).1
    have hprod : z.1 * z.2 ≤ N := by
      have := (Nat.le_div_iff_mul_le ha1).mp (mem_Icc.mp hk).2
      simpa [mul_comm] using this
    refine ⟨⟨z.1*z.2, (z.1,z.2)⟩, ?_, rfl⟩
    apply mem_sigma.mpr
    constructor
    · exact mem_Icc.mpr ⟨Nat.mul_pos ha1 hk1, hprod⟩
    · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_of_gt (Nat.mul_pos ha1 hk1)⟩
  · intro z hz; rfl
set_option maxHeartbeats 1500000 in
lemma summatory (q : ℕ) (χ : DirichletCharacter ℂ q) (x : ℝ) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n =
      ∑ a ∈ Icc 1 ⌊x⌋₊,
        (if ∀ p ∈ a.primeFactors, p ∣ q then χ.primitiveCharacter a else 0) *
          ∑ k ∈ Icc 1 ⌊x/(a:ℝ)⌋₊,
            ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ.primitiveCharacter k := by
  simp_rw [convolution q χ]
  rw [convolution_prefix_nat _ (fun a k => (if ∀ p ∈ a.primeFactors, p ∣ q then χ.primitiveCharacter a else 0) * (((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ.primitiveCharacter k))]
  apply sum_congr rfl
  intro a ha
  rw [Nat.floor_div_natCast, mul_sum]
end PrimProbe732
end

/- Primitive732 -/
section
namespace PrimProbe732
open Finset
set_option maxHeartbeats 1500000 in
lemma char_two (χ : DirichletCharacter ℂ 2) : χ = 1 := by
  apply MulChar.ext
  intro u
  have hu : u = 1 := by
    apply Units.ext
    have hne : (u : ZMod 2) ≠ 0 := Units.ne_zero u
    generalize heq : (u : ZMod 2) = v at *
    fin_cases v
    · exact (hne rfl).elim
    · rfl
  subst u
  simp
set_option maxHeartbeats 1500000 in
lemma no_primitive_two (χ : DirichletCharacter ℂ 2) : ¬ χ.IsPrimitive := by
  rw [char_two χ, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one]
  norm_num
set_option maxHeartbeats 1500000 in
lemma primitive_bound (hs : ArcsMS.SWIK) (hm : ArcsMS.MuPNT) :
    ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 ≤ K ∧
      ∀ (d : ℕ) (ψ : DirichletCharacter ℂ d), 1 ≤ d → ψ.IsPrimitive →
        ∀ y : ℝ, 2 ≤ y →
        ‖∑ n ∈ Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * ψ n‖ ≤
          K * Real.sqrt d * y * Real.log y ^ (-B) := by
  intro B hB
  obtain ⟨Cs, hCs⟩ := hs B hB
  obtain ⟨Cm, hCm⟩ := hm B hB
  let K := max 0 (max Cs Cm)
  have hK : 0 ≤ K := le_max_left _ _
  have hsK : Cs ≤ K := (le_max_left Cs Cm).trans (le_max_right _ _)
  have hmK : Cm ≤ K := (le_max_right Cs Cm).trans (le_max_right _ _)
  refine ⟨K, hK, ?_⟩
  intro d ψ hd hp y hy
  have hy0 : 0 ≤ y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  have hpow : 0 ≤ Real.log y ^ (-B) := Real.rpow_nonneg hlog.le _
  by_cases hd1 : d = 1
  · subst d
    have hψ : ∀ n : ℕ, ψ n = 1 := fun n => congrFun DirichletCharacter.modOne_eq_one n
    simp_rw [hψ, mul_one]
    have hcast : (∑ n ∈ Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ)) =
        ((∑ n ∈ Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)) : ℂ) := by
      push_cast; rfl
    rw [hcast, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    simpa using (hCm y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmK hy0) hpow)
  · have hd2 : d ≠ 2 := by
      intro h; subst d; exact no_primitive_two ψ hp
    have hd3 : 2 < d := by omega
    have hh := hCs d ψ hd3 hp y hy
    simp_rw [mul_comm (ψ _) _] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsK (Real.sqrt_nonneg _)) hy0) hpow)
end PrimProbe732
end

/- Mass732 -/
section
namespace PrimProbe732
open Finset
noncomputable def halfWeight : ℕ →* ℝ where
  toFun n := (Real.sqrt n)⁻¹
  map_one' := by simp
  map_mul' m n := by rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv_rev, mul_comm]
set_option maxHeartbeats 1500000 in
lemma halfWeight_small {p : ℕ} (hp : p.Prime) : ‖halfWeight p‖ < 1 := by
  change ‖(Real.sqrt p)⁻¹‖ < 1
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    inv_lt_one₀ (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos))]
  have ht := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1)
    (by exact_mod_cast hp.one_lt : (1:ℝ) < p)
  simpa using ht
set_option maxHeartbeats 1500000 in
lemma half_factor_le {p : ℕ} (hp : p.Prime) :
    (1 - halfWeight p)⁻¹ ≤ (p:ℝ)^2 := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hs : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  have hs2 := Real.sq_sqrt (show (0:ℝ) ≤ p by positivity)
  have hslo : (4/3:ℝ) ≤ Real.sqrt p := by nlinarith
  have hsp : 0 < Real.sqrt p := by linarith
  have hinv : (Real.sqrt p)⁻¹ ≤ (3/4:ℝ) := (inv_le_iff_one_le_mul₀ hsp).mpr (by linarith)
  change (1 - (Real.sqrt p)⁻¹)⁻¹ ≤ (p:ℝ)^2
  have hden : 0 < 1 - (Real.sqrt p)⁻¹ := by linarith
  have hfour : (1 - (Real.sqrt p)⁻¹)⁻¹ ≤ 4 := (inv_le_iff_one_le_mul₀ hden).mpr (by linarith)
  exact hfour.trans (by nlinarith)
set_option maxHeartbeats 1500000 in
lemma half_product (q : ℕ) (hq : 0 < q) :
    ∏ p ∈ q.primeFactors with p.Prime, (1 - halfWeight p)⁻¹ ≤ (q:ℝ)^2 := by
  have hf : q.primeFactors.filter Nat.Prime = q.primeFactors := by
    apply filter_eq_self.mpr
    intro p hp; exact Nat.prime_of_mem_primeFactors hp
  rw [hf]
  calc
    ∏ p ∈ q.primeFactors, (1-halfWeight p)⁻¹ ≤ ∏ p ∈ q.primeFactors, (p:ℝ)^2 := by
      apply prod_le_prod
      · intro p hp
        apply inv_nonneg.mpr
        have hh := halfWeight_small (Nat.prime_of_mem_primeFactors hp)
        have hval : halfWeight p ≤ ‖halfWeight p‖ := le_abs_self _
        linarith
      · intro p hp; exact half_factor_le (Nat.prime_of_mem_primeFactors hp)
    _ = (∏ p ∈ q.primeFactors, (p:ℝ))^2 := by rw [prod_pow]
    _ ≤ (q:ℝ)^2 := by
      have hn := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
      have hr : (∏ p ∈ q.primeFactors, (p:ℝ)) ≤ (q:ℝ) := by
        rw [← Nat.cast_prod]
        exact_mod_cast hn
      have hnon : 0 ≤ ∏ p ∈ q.primeFactors, (p:ℝ) := prod_nonneg (fun _ _ => Nat.cast_nonneg _)
      nlinarith
set_option maxHeartbeats 1500000 in
lemma half_mass (q : ℕ) (hq : 0 < q) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p ∣ q) :
    ∑ n ∈ s, (Real.sqrt n)⁻¹ ≤ (q:ℝ)^2 := by
  classical
  have hmem : ∀ n ∈ s, n ∈ Nat.factoredNumbers q.primeFactors := by
    intro n hn
    apply Nat.mem_factoredNumbers_of_primeFactors_subset (hs n hn).1
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, (hs n hn).2 p hp, Nat.ne_of_gt hq⟩
  let t : Finset (Nat.factoredNumbers q.primeFactors) :=
    s.attach.image (fun n => ⟨n.1, hmem n.1 n.2⟩)
  have he : ∑ n ∈ s, (Real.sqrt n)⁻¹ = ∑ n ∈ t, halfWeight n := by
    dsimp [t]
    rw [sum_image]
    · exact (sum_attach s (fun n => (Real.sqrt n)⁻¹)).symm
    · intro a ha b hb hab; exact Subtype.ext (congrArg (fun z : Nat.factoredNumbers q.primeFactors => (z : ℕ)) hab)
  rw [he]
  have hsum := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := halfWeight) halfWeight_small q.primeFactors).2
  apply le_trans _ (half_product q hq)
  exact sum_le_hasSum t (fun n _ => inv_nonneg.mpr (Real.sqrt_nonneg _)) hsum
end PrimProbe732
end

/- Estimate732 -/
section
namespace PrimProbe732
open Finset
set_option maxHeartbeats 1500000 in
lemma sum_trivial (q : ℕ) (hq : 0 < q) (χ : DirichletCharacter ℂ q) (y : ℝ) (hy : 0 ≤ y) :
    ‖∑ n ∈ Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n‖ ≤ y := by
  letI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  calc
    ‖∑ n ∈ Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n‖ ≤
        ∑ n ∈ Icc 1 ⌊y⌋₊, (1:ℝ) := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro n hn
      rw [norm_mul, Complex.norm_intCast]
      have hmu : |((ArithmeticFunction.moebius n : ℤ):ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
      exact mul_le_one₀ hmu (norm_nonneg _) (χ.norm_le_one _)
    _ = ⌊y⌋₊ := by simp
    _ ≤ y := Nat.floor_le hy
set_option maxHeartbeats 1500000 in
lemma reciprocal_mass (q : ℕ) (hq : 0 < q) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p ∣ q) :
    ∑ n ∈ s, (n:ℝ)⁻¹ ≤ (q:ℝ)^2 := by
  apply le_trans _ (half_mass q hq s hs)
  apply sum_le_sum
  intro n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (hs n hn).1
  have hn0 : (0:ℝ) < n := by linarith
  apply (inv_le_inv₀ hn0 (Real.sqrt_pos.mpr hn0)).mpr
  apply (Real.sqrt_le_left hn0.le).mpr
  nlinarith
set_option maxHeartbeats 1500000 in
lemma reciprocal_tail (q : ℕ) (hq : 0 < q) (s : Finset ℕ) (x : ℝ) (hx : 0 < x)
    (hs : ∀ n ∈ s, n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p ∣ q)
    (hlarge : ∀ n ∈ s, Real.sqrt x < n) :
    ∑ n ∈ s, (n:ℝ)⁻¹ ≤ (Real.sqrt (Real.sqrt x))⁻¹ * (q:ℝ)^2 := by
  calc
    ∑ n ∈ s, (n:ℝ)⁻¹ ≤ ∑ n ∈ s, (Real.sqrt (Real.sqrt x))⁻¹ * (Real.sqrt n)⁻¹ := by
      apply sum_le_sum
      intro n hn
      have hn0 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (hs n hn).1
      have hs0 := Real.sqrt_pos.mpr hn0
      have he : (n:ℝ)⁻¹ = (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hn0.le]
      rw [he]
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hs0.le)
      apply (inv_le_inv₀ hs0 (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx))).mpr
      exact Real.sqrt_le_sqrt (hlarge n hn).le
    _ = (Real.sqrt (Real.sqrt x))⁻¹ * ∑ n ∈ s, (Real.sqrt n)⁻¹ := (mul_sum ..).symm
    _ ≤ (Real.sqrt (Real.sqrt x))⁻¹ * (q:ℝ)^2 :=
      mul_le_mul_of_nonneg_left (half_mass q hq s hs) (by positivity)
end PrimProbe732
end

/- Coarse732 -/
section
namespace PrimProbe732
open Finset
noncomputable def sumChi {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n
set_option maxHeartbeats 1500000 in
lemma coarse (B K : ℝ) (hB : 0 < B) (hK : 0 ≤ K)
    (hinput : ∀ (d : ℕ) (ψ : DirichletCharacter ℂ d), 1 ≤ d → ψ.IsPrimitive →
      ∀ y : ℝ, 2 ≤ y → ‖sumChi ψ y‖ ≤ K * Real.sqrt d * y * Real.log y ^ (-B))
    (q : ℕ) (hq : 0 < q) (χ : DirichletCharacter ℂ q) (x : ℝ) (hx : 4 ≤ x) :
    ‖sumChi χ x‖ ≤
      (K * (q:ℝ) * x * (Real.log x / 2) ^ (-B) +
        x * (Real.sqrt (Real.sqrt x))⁻¹) * (q:ℝ)^2 := by
  classical
  letI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hd : 0 < χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hdq : χ.conductor ≤ q := Nat.le_of_dvd hq χ.conductor_dvd_level
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hsq : Real.sqrt χ.conductor ≤ (q:ℝ) := by
    have hdqr : (χ.conductor:ℝ) ≤ (q:ℝ) := by exact_mod_cast hdq
    apply (Real.sqrt_le_sqrt hdqr).trans
    exact (Real.sqrt_le_left (show (0:ℝ) ≤ q by positivity)).mpr (by nlinarith)
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx2 : (2:ℝ) ≤ Real.sqrt x := by
    have := Real.sqrt_le_sqrt hx
    norm_num at this ⊢
    exact this
  have hsxsq := Real.sq_sqrt hx0.le
  let s := (Icc 1 ⌊x⌋₊).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, p ∣ q)
  let C := K * (q:ℝ) * x * (Real.log x / 2)^(-B)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsup : ∀ a ∈ s, a ≠ 0 ∧ ∀ p ∈ a.primeFactors, p ∣ q := by
    intro a ha
    obtain ⟨ha,hp⟩ := mem_filter.mp ha
    exact ⟨Nat.ne_of_gt (mem_Icc.mp ha).1,hp⟩
  have heq : sumChi χ x = ∑ a ∈ s, χ.primitiveCharacter a * sumChi χ.primitiveCharacter (x/a) := by
    rw [sumChi, summatory]
    simp only [s, sum_filter, sumChi]
    apply sum_congr rfl
    intro a ha
    split_ifs <;> simp
  have hsmall : ∀ a ∈ s, (a:ℝ) ≤ Real.sqrt x →
      ‖χ.primitiveCharacter a * sumChi χ.primitiveCharacter (x/a)‖ ≤ C * (a:ℝ)⁻¹ := by
    intro a ha has
    have ha0 : (0:ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero (hsup a ha).1
    have hy : Real.sqrt x ≤ x / (a:ℝ) := by
      apply (le_div_iff₀ ha0).mpr
      nlinarith [mul_le_mul_of_nonneg_left has hsx.le]
    have hy2 : 2 ≤ x/(a:ℝ) := hsx2.trans hy
    have hly : Real.log x / 2 ≤ Real.log (x/(a:ℝ)) := by
      rw [← Real.log_sqrt hx0.le]
      exact Real.log_le_log hsx hy
    have hpow : Real.log (x/(a:ℝ))^(-B) ≤ (Real.log x/2)^(-B) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hly (by linarith)
    have hh := hinput χ.conductor χ.primitiveCharacter hd χ.primitiveCharacter_isPrimitive (x/a) hy2
    calc
      ‖χ.primitiveCharacter a * sumChi χ.primitiveCharacter (x/a)‖ ≤
          ‖sumChi χ.primitiveCharacter (x/a)‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (χ.primitiveCharacter.norm_le_one _)
      _ ≤ K * Real.sqrt χ.conductor * (x/(a:ℝ)) * Real.log (x/(a:ℝ))^(-B) := hh
      _ ≤ K * (q:ℝ) * (x/(a:ℝ)) * (Real.log x/2)^(-B) := by
        gcongr
        exact Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
      _ = C * (a:ℝ)⁻¹ := by dsimp [C]; ring
  have hlarge : ∀ a ∈ s,
      ‖χ.primitiveCharacter a * sumChi χ.primitiveCharacter (x/a)‖ ≤ x * (a:ℝ)⁻¹ := by
    intro a ha
    have ha0 : (0:ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero (hsup a ha).1
    calc
      ‖χ.primitiveCharacter a * sumChi χ.primitiveCharacter (x/a)‖ ≤
          ‖sumChi χ.primitiveCharacter (x/a)‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (χ.primitiveCharacter.norm_le_one _)
      _ ≤ x/(a:ℝ) := sum_trivial _ hd _ _ (by positivity)
      _ = x * (a:ℝ)⁻¹ := div_eq_mul_inv ..
  have hm1 : ∑ a ∈ s.filter (fun a : ℕ => (a:ℝ) ≤ Real.sqrt x), (a:ℝ)⁻¹ ≤ (q:ℝ)^2 :=
    reciprocal_mass q hq _ (fun a ha => hsup a (mem_filter.mp ha).1)
  have hm2 : ∑ a ∈ s.filter (fun a : ℕ => ¬(a:ℝ) ≤ Real.sqrt x), (a:ℝ)⁻¹ ≤
      (Real.sqrt (Real.sqrt x))⁻¹ * (q:ℝ)^2 :=
    reciprocal_tail q hq _ x hx0 (fun a ha => hsup a (mem_filter.mp ha).1)
      (fun a ha => lt_of_not_ge (mem_filter.mp ha).2)
  rw [heq]
  calc
    ‖∑ a ∈ s, χ.primitiveCharacter a * sumChi χ.primitiveCharacter (x/a)‖ ≤
        ∑ a ∈ s, if (a:ℝ) ≤ Real.sqrt x then C*(a:ℝ)⁻¹ else x*(a:ℝ)⁻¹ := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro a ha
      split_ifs with h
      · exact hsmall a ha h
      · exact hlarge a ha
    _ = C * (∑ a ∈ s.filter (fun a : ℕ => (a:ℝ) ≤ Real.sqrt x), (a:ℝ)⁻¹) +
        x * (∑ a ∈ s.filter (fun a : ℕ => ¬(a:ℝ) ≤ Real.sqrt x), (a:ℝ)⁻¹) := by
      rw [sum_ite, mul_sum, mul_sum]
    _ ≤ C * (q:ℝ)^2 + x * ((Real.sqrt (Real.sqrt x))⁻¹ * (q:ℝ)^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hm1 hC) (mul_le_mul_of_nonneg_left hm2 hx0.le)
    _ = _ := by dsimp [C]; ring
end PrimProbe732
end

/- Scalars732 -/
section
namespace PrimProbe732
set_option maxHeartbeats 1500000 in
lemma quarter_root (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt x) = x ^ (1/4:ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num
set_option maxHeartbeats 1500000 in
lemma log_power_bound (A x : ℝ) (hA : 0 < A) (hx : 1 ≤ x) :
    Real.log x ^ (3*A) ≤ (12*A)^(3*A) * x^(1/4:ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  have h12 : 0 < 12*A := by positivity
  have hh := Real.log_le_rpow_div hx0 (inv_pos.mpr h12)
  rw [div_inv_eq_mul] at hh
  calc
    Real.log x ^ (3*A) ≤ (x^((12*A)⁻¹) * (12*A))^(3*A) :=
      Real.rpow_le_rpow (Real.log_nonneg hx) hh (by positivity)
    _ = (12*A)^(3*A) * x^(1/4:ℝ) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hx0 _) h12.le, ← Real.rpow_mul hx0]
      have hexp : (12*A)⁻¹ * (3*A) = (1/4:ℝ) := by field_simp; ring
      rw [hexp, mul_comm]
set_option maxHeartbeats 1500000 in
lemma log_scale (L B : ℝ) (hL : 0 < L) :
    (L/2)^(-B) = (2:ℝ)^B * L^(-B) := by
  rw [Real.div_rpow hL.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    div_inv_eq_mul, mul_comm]
set_option maxHeartbeats 1500000 in
lemma log_qpow (A L : ℝ) (hL : 0 < L) (q k : ℕ) (hq : (q:ℝ) ≤ L^A) :
    (q:ℝ)^k ≤ L^((k:ℝ)*A) := by
  calc
    (q:ℝ)^k ≤ (L^A)^k := by gcongr
    _ = L^((k:ℝ)*A) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]; congr 1; ring
set_option maxHeartbeats 1500000 in
lemma small_scalar (A K x : ℝ) (q : ℕ) (hA : 0 < A) (hK : 0 ≤ K)
    (hx : 2 ≤ x) (hq : (q:ℝ) ≤ Real.log x ^ A) :
    K * (q:ℝ) * x * (Real.log x/2)^(-(4*A)) * (q:ℝ)^2 ≤
      (K * (2:ℝ)^(4*A)) * x * Real.log x ^ (-A) := by
  have hx0 : 0 ≤ x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  rw [log_scale _ _ hL]
  calc
    K * (q:ℝ) * x * ((2:ℝ)^(4*A) * Real.log x^(-(4*A))) * (q:ℝ)^2 =
        K * (2:ℝ)^(4*A) * x * ((q:ℝ)^3 * Real.log x^(-(4*A))) := by ring
    _ ≤ K * (2:ℝ)^(4*A) * x * (Real.log x^(3*A) * Real.log x^(-(4*A))) := by
      have hp := log_qpow A (Real.log x) hL q 3 hq
      norm_num only [Nat.cast_ofNat] at hp
      gcongr
    _ = (K * (2:ℝ)^(4*A)) * x * Real.log x^(-A) := by
      rw [← Real.rpow_add hL]
      ring_nf
set_option maxHeartbeats 1500000 in
lemma tail_scalar (A x : ℝ) (q : ℕ) (hA : 0 < A)
    (hx : 2 ≤ x) (hq : (q:ℝ) ≤ Real.log x ^ A) :
    x * (Real.sqrt (Real.sqrt x))⁻¹ * (q:ℝ)^2 ≤
      (12*A)^(3*A) * x * Real.log x ^ (-A) := by
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hroot : 0 < x^(1/4:ℝ) := Real.rpow_pos_of_pos hx0 _
  have hp := log_qpow A (Real.log x) hL q 2 hq
  norm_num only [Nat.cast_ofNat] at hp
  have hh := log_power_bound A x hA (by linarith)
  have hid : Real.log x^(2*A) = Real.log x^(3*A) * Real.log x^(-A) := by
    rw [← Real.rpow_add hL]; congr 1; ring
  rw [quarter_root x hx0.le]
  calc
    x * (x^(1/4:ℝ))⁻¹ * (q:ℝ)^2 ≤ x * (x^(1/4:ℝ))⁻¹ * Real.log x^(2*A) := by gcongr
    _ = x * (x^(1/4:ℝ))⁻¹ * (Real.log x^(3*A) * Real.log x^(-A)) := by rw [hid]
    _ ≤ x * (x^(1/4:ℝ))⁻¹ * (((12*A)^(3*A) * x^(1/4:ℝ)) * Real.log x^(-A)) := by
      gcongr
    _ = (12*A)^(3*A) * x * Real.log x^(-A) := by field_simp
set_option maxHeartbeats 1500000 in
lemma small_endpoint (A x : ℝ) (hA : 0 < A) (hx : 2 ≤ x) (hx4 : x ≤ 4) :
    1 ≤ Real.log 4 ^ A * Real.log x ^ (-A) := by
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hp : Real.log x ^ A ≤ Real.log 4 ^ A :=
    Real.rpow_le_rpow hL.le (Real.log_le_log (by linarith) hx4) hA.le
  rw [Real.rpow_neg hL.le]
  exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hL A)).mpr (by simpa using hp)
end PrimProbe732
end

/- PrimRed732 -/
section
namespace PrimProbe732
set_option maxHeartbeats 1500000 in
theorem main : ArcsMSPlan.PrimRed := by
  intro hs hm A hA
  obtain ⟨K, hK, hinput⟩ := primitive_bound hs hm (4*A) (by positivity)
  let c₀ := Real.log 4 ^ A
  let c₁ := K * (2:ℝ)^(4*A)
  let c₂ := (12*A)^(3*A)
  have hc₀ : 0 ≤ c₀ := Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; positivity
  refine ⟨c₀+c₁+c₂, ?_⟩
  intro x hx q χ hq hql
  change ‖sumChi χ x‖ ≤ (c₀+c₁+c₂)*x*Real.log x^(-A)
  have hx0 : 0 ≤ x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hpow : 0 ≤ Real.log x^(-A) := Real.rpow_nonneg hlog.le _
  by_cases hx4 : 4 ≤ x
  · have hh := coarse (4*A) K (by positivity) hK hinput q hq χ x hx4
    calc
      ‖sumChi χ x‖ ≤
          (K*(q:ℝ)*x*(Real.log x/2)^(-(4*A)) + x*(Real.sqrt (Real.sqrt x))⁻¹)*(q:ℝ)^2 := hh
      _ ≤ c₁*x*Real.log x^(-A) + c₂*x*Real.log x^(-A) := by
        rw [add_mul]
        exact add_le_add (small_scalar A K x q hA hK hx hql) (tail_scalar A x q hA hx hql)
      _ = (c₁+c₂)*x*Real.log x^(-A) := by ring
      _ ≤ (c₀+c₁+c₂)*x*Real.log x^(-A) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hx0) hpow
  · calc
      ‖sumChi χ x‖ ≤ x := sum_trivial q hq χ x hx0
      _ ≤ c₀*x*Real.log x^(-A) := by
        have hsmall := small_endpoint A x hA hx (le_of_not_ge hx4)
        dsimp [c₀]
        nlinarith [mul_le_mul_of_nonneg_left hsmall hx0]
      _ ≤ (c₀+c₁+c₂)*x*Real.log x^(-A) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hx0) hpow
end PrimProbe732
end

/- RevSplit743 -/
section
namespace RevSplit743
open ArcsMS ArcsMSCore ArcsMSChain Complex
set_option maxHeartbeats 1500000 in
theorem splitMu : ArcsMSChain.SplitMu := by
  unfold ArcsMSChain.SplitMu
  intro A C1 C X0 δ0 C0 hInv hBox X hX hLA σ₁ α T hd0 hdl hσα hα2 hT0 hT2X s hs
  unfold InvLAt at hInv
  rw [Complex.mem_reProdIm, Set.uIcc_of_le hσα, Set.uIcc_of_le (by linarith : -T ≤ T)] at hs
  obtain ⟨⟨hre1, hre2⟩, ⟨him1, him2⟩⟩ := hs
  have habs : |s.im| ≤ T := abs_le.mpr ⟨him1, him2⟩
  by_cases h11 : |s.im| ≤ 11
  · obtain ⟨hz, hb⟩ := hBox s (by linarith) (by linarith) h11
    exact ⟨hz, le_trans hb (le_max_left _ _)⟩
  · replace h11 : 11 < |s.im| := not_le.mp h11
    have hq : ((1 : ℕ) : ℝ) ≤ Real.log X ^ A := by rw [Nat.cast_one]; exact hLA
    obtain ⟨hL, hLb⟩ := hInv X hX 1 (1 : DirichletCharacter ℂ 1) hq s.re s.im (by linarith) h11.le
      (by linarith)
    rw [Complex.re_add_im, DirichletCharacter.LFunction_modOne_eq] at hL hLb
    have hs1 : s ≠ 1 := by
      rintro rfl
      norm_num at h11
    refine ⟨fun _ => hL, ?_⟩
    have hinv : invZ s = (riemannZeta s)⁻¹ := by
      rw [invZ, Function.update_of_ne hs1]
    rw [hinv]
    exact le_trans hLb (le_max_right _ _)
end RevSplit743
end

/- RightLineMC747 -/
section
namespace MSRight747
open ArcsMSCore ArcsMSChain ArcsMSInvL Complex Set
set_option maxHeartbeats 1500000 in
theorem rightLineMC (hfar : FarRight) : RightLineMC := by
  intro q _ χ t α hα
  have hre (v : ℝ) : (((α : ℂ) + (v : ℂ) * I) + (t : ℂ) * I).re = α := by simp
  have hgt (v : ℝ) : 1 < (((α : ℂ) + (v : ℂ) * I) + (t : ℂ) * I).re := by
    rw [hre]
    exact hα
  constructor
  · rw [continuous_iff_continuousAt]
    intro v
    have hne : ((α : ℂ) + (v : ℂ) * I) + (t : ℂ) * I ≠ 1 := by
      intro he
      have he' := congrArg Complex.re he
      simp only [hre, one_re] at he'
      linarith
    have dL := DirichletCharacter.differentiableAt_LFunction χ
      (((α : ℂ) + (v : ℂ) * I) + (t : ℂ) * I) (Or.inl hne)
    have hnz := (hfar q χ _ (hgt v)).1
    have dc : ContinuousAt (fun z : ℂ => (DirichletCharacter.LFunction χ z)⁻¹)
        (((α : ℂ) + (v : ℂ) * I) + (t : ℂ) * I) :=
      (dL.inv hnz).continuousAt
    have dl : ContinuousAt
        (fun w : ℝ => ((α : ℂ) + (w : ℂ) * I) + (t : ℂ) * I) v := by fun_prop
    have cc : ContinuousAt (fun w : ℝ =>
        (DirichletCharacter.LFunction χ
          (((α : ℂ) + (w : ℂ) * I) + (t : ℂ) * I))⁻¹) v :=
      ContinuousAt.comp
        (g := fun z : ℂ => (DirichletCharacter.LFunction χ z)⁻¹)
        (f := fun w : ℝ => ((α : ℂ) + (w : ℂ) * I) + (t : ℂ) * I) dc dl
    exact cc
  · intro v
    simpa only [invL, hre] using (hfar q χ _ (hgt v)).2
end MSRight747
end

/- RightLineZ748 -/
section
open Complex
namespace RightLineZ748
open ArcsMSCore ArcsMSChain ArcsMSInvL
set_option maxHeartbeats 1500000 in
theorem main (hF : FarRight) : RightLineZ := by
  intro α hα
  have hs : ∀ v : ℝ, 1 < ((α : ℂ) + (v : ℂ) * I).re := by
    intro v
    simpa using hα
  have hne1 : ∀ v : ℝ, ((α : ℂ) + (v : ℂ) * I) ≠ 1 := by
    intro v e
    have hre := congrArg Complex.re e
    simp at hre
    linarith
  have heq : ∀ v : ℝ, invZ ((α : ℂ) + (v : ℂ) * I) = (riemannZeta ((α : ℂ) + (v : ℂ) * I))⁻¹ := by
    intro v
    rw [invZ, Function.update_of_ne (hne1 v)]
  refine ⟨?_, ?_⟩
  · have hfun : (fun v : ℝ => invZ ((α : ℂ) + (v : ℂ) * I)) =
        fun v : ℝ => (riemannZeta ((α : ℂ) + (v : ℂ) * I))⁻¹ := funext heq
    rw [hfun]
    have hlin : Continuous (fun v : ℝ => (α : ℂ) + (v : ℂ) * I) := by fun_prop
    have hz : Continuous (fun v : ℝ => riemannZeta ((α : ℂ) + (v : ℂ) * I)) := by
      rw [continuous_iff_continuousAt]
      intro v
      exact ContinuousAt.comp (f := fun v : ℝ => (α : ℂ) + (v : ℂ) * I) (g := riemannZeta)
        (differentiableAt_riemannZeta (hne1 v)).continuousAt hlin.continuousAt
    exact hz.inv₀ (fun v => riemannZeta_ne_zero_of_one_lt_re (hs v))
  · intro v
    rw [heq v]
    obtain ⟨_, hb⟩ := hF 1 (1 : DirichletCharacter ℂ 1) ((α : ℂ) + (v : ℂ) * I) (hs v)
    rw [DirichletCharacter.LFunction_modOne_eq] at hb
    simpa using hb
end RightLineZ748
end

/- ShiftG747 -/
section
namespace MSShift747
open ArcsMSCore ArcsMSChain Complex Set
set_option maxHeartbeats 1500000 in
theorem differentiableAt_weight (h y : ℝ) (hh : 0 < h) (hy : 0 < y)
    (s : ℂ) (hs0 : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ => (y : ℂ) ^ z * ker h z) s := by
  have hs : s ≠ 0 := by
    intro he
    rw [he] at hs0
    simp at hs0
  have hs1 : s + 1 ≠ 0 := by
    intro he
    have hre := congrArg Complex.re he
    simp at hre
    linarith
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hbase : ((1 + h : ℝ) : ℂ) ≠ 0 := by
    have hb : (1 + h : ℝ) ≠ 0 := by linarith
    exact_mod_cast hb
  have dy : DifferentiableAt ℂ (fun z : ℂ => (y : ℂ) ^ z) s :=
    differentiableAt_id.const_cpow (Or.inl hy')
  have dn : DifferentiableAt ℂ
      (fun z : ℂ => ((1 + h : ℝ) : ℂ) ^ (z + 1) - 1) s :=
    ((differentiableAt_id.add (differentiableAt_const 1)).const_cpow
      (Or.inl hbase)).sub (differentiableAt_const 1)
  have dd : DifferentiableAt ℂ (fun z : ℂ => (h : ℂ) * z * (z + 1)) s := by
    fun_prop
  have dk : DifferentiableAt ℂ (ker h) s := by
    unfold ker
    exact dn.div dd (mul_ne_zero (mul_ne_zero hh' hs) hs1)
  exact dy.mul dk
set_option maxHeartbeats 1500000 in
theorem shiftG : ShiftG := by
  intro G σ₁ α h y T hσ₁ hσα hh hy hT hG
  have hrect : DifferentiableOn ℂ (FG G h y)
      (Set.uIcc (⟨σ₁, -T⟩ : ℂ).re (⟨α, T⟩ : ℂ).re ×ℂ
        Set.uIcc (⟨σ₁, -T⟩ : ℂ).im (⟨α, T⟩ : ℂ).im) := by
    intro s hs
    have hsG : s ∈ (Set.uIcc σ₁ α ×ℂ Set.uIcc (-T) T) := hs
    have hre := (mem_reProdIm.mp hsG).1
    rw [uIcc_of_le hσα] at hre
    have dw := differentiableAt_weight h y hh hy s (by linarith [hre.1])
    have dg : DifferentiableWithinAt ℂ
        (fun z : ℂ => G z * ((y : ℂ) ^ z * ker h z))
        (Set.uIcc σ₁ α ×ℂ Set.uIcc (-T) T) s :=
      (hG s hsG).mul dw.differentiableWithinAt
    change DifferentiableWithinAt ℂ
      (fun z : ℂ => G z * (y : ℂ) ^ z * ker h z) _ s
    simpa only [mul_assoc] using dg
  have key := integral_boundary_rect_eq_zero_of_differentiableOn
    (FG G h y) ⟨σ₁, -T⟩ ⟨α, T⟩ hrect
  dsimp only at key
  simp only [smul_eq_mul] at key
  unfold vertG horizG
  linear_combination (-I) * key +
    ((∫ v in -T..T, FG G h y ((α : ℂ) + (v : ℂ) * I)) -
      ∫ v in -T..T, FG G h y ((σ₁ : ℂ) + (v : ℂ) * I)) * Complex.I_sq
end MSShift747
end

/- SmallTAbel754 -/
section
namespace SmallT754
open Complex Finset MeasureTheory
set_option maxHeartbeats 1500000 in
lemma phase_deriv (t u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun v : ℝ => (v : ℂ)^(-((t:ℂ)*I)))
      (-((t:ℂ)*I) * (u:ℂ)^(-((t:ℂ)*I)-1)) u := by
  exact (Complex.hasStrictDerivAt_cpow_const (c := -((t:ℂ)*I))
    (by simpa using hu : (u:ℂ) ∈ Complex.slitPlane)).hasDerivAt.comp_ofReal
set_option maxHeartbeats 1500000 in
lemma phase_norm (t u : ℝ) (hu : 0 < u) :
    ‖(u:ℂ)^(-((t:ℂ)*I))‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]
  simp
set_option maxHeartbeats 1500000 in
lemma phase_deriv_norm (t u : ℝ) (hu : 0 < u) :
    ‖deriv (fun v : ℝ => (v:ℂ)^(-((t:ℂ)*I))) u‖ = |t| / u := by
  rw [(phase_deriv t u hu).deriv, norm_mul, norm_neg, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
    Complex.norm_cpow_eq_rpow_re_of_pos hu]
  simp [Real.rpow_neg_one, div_eq_mul_inv]
set_option maxHeartbeats 1500000 in
lemma phase_deriv_integrable (t U y : ℝ) (hU : 0 < U) :
    IntegrableOn (deriv (fun v : ℝ => (v:ℂ)^(-((t:ℂ)*I)))) (Set.Icc U y) := by
  have hc : ContinuousOn (fun u : ℝ => -((t:ℂ)*I) * (u:ℂ)^(-((t:ℂ)*I)-1))
      (Set.Icc U y) := by
    apply continuousOn_const.mul
    intro u hu
    exact (Complex.continuousAt_ofReal_cpow_const u _
      (Or.inr (ne_of_gt (hU.trans_le hu.1)))).continuousWithinAt
  exact (hc.integrableOn_Icc).congr_fun (fun u hu => (phase_deriv t u (hU.trans_le hu.1)).deriv.symm)
    measurableSet_Icc
set_option maxHeartbeats 1500000 in
lemma sum_Icc_zero (c : ℕ → ℂ) (hc : c 0 = 0) (n : ℕ) :
    ∑ k ∈ Icc 0 n, c k = ∑ k ∈ Icc 1 n, c k := by
  rw [Icc_eq_cons_Ioc (Nat.zero_le n), sum_cons, hc, zero_add,
    ← Icc_add_one_left_eq_Ioc]
  rfl
set_option maxHeartbeats 1500000 in
lemma trivial_sum (c : ℕ → ℂ) (hc : ∀ n, 1 ≤ n → ‖c n‖ ≤ 1)
    (y : ℝ) (hy : 0 ≤ y) : ‖∑ n ∈ Icc 1 ⌊y⌋₊, c n‖ ≤ y := by
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊y⌋₊, (1:ℝ) := (norm_sum_le _ _).trans
      (sum_le_sum fun n hn => hc n (mem_Icc.mp hn).1)
    _ = (⌊y⌋₊:ℝ) := by simp
    _ ≤ y := Nat.floor_le hy
set_option maxHeartbeats 1500000 in
lemma abel_bound (c : ℕ → ℂ) (hc0 : c 0 = 0)
    (hc : ∀ n, 1 ≤ n → ‖c n‖ ≤ 1) (t U y D : ℝ)
    (hU : 0 < U) (hUy : U ≤ y) (hD : 0 ≤ D)
    (hprefix : ∀ u : ℝ, U ≤ u → u ≤ y →
      ‖∑ n ∈ Icc 1 ⌊u⌋₊, c n‖ ≤ D * u) :
    ‖∑ n ∈ Icc 1 ⌊y⌋₊, c n * (n:ℂ)^(-((t:ℂ)*I))‖ ≤
      2 * U + (1 + |t|) * D * y := by
  let f : ℝ → ℂ := fun u => (u:ℂ)^(-((t:ℂ)*I))
  have hn : ∀ u, 0 < u → ‖f u‖ = 1 := phase_norm t
  have hab := sum_mul_eq_sub_sub_integral_mul c hU.le hUy
    (fun u hu => (phase_deriv t u (hU.trans_le hu.1)).differentiableAt)
    (phase_deriv_integrable t U y hU)
  simp_rw [sum_Icc_zero c hc0] at hab
  have hsplit : (∑ n ∈ Icc 1 ⌊y⌋₊, c n * f n) =
      (∑ n ∈ Icc 1 ⌊U⌋₊, c n * f n) + ∑ n ∈ Ioc ⌊U⌋₊ ⌊y⌋₊, f n * c n := by
    simp_rw [mul_comm (f _) (c _)]
    have hs : Icc 1 ⌊y⌋₊ = Icc 1 ⌊U⌋₊ ∪ Ioc ⌊U⌋₊ ⌊y⌋₊ := by
      ext n
      have := Nat.floor_le_floor hUy
      simp only [mem_Icc, mem_union, mem_Ioc]
      omega
    rw [hs, sum_union]
    exact disjoint_left.mpr (by intro n hn hm; simp only [mem_Icc, mem_Ioc] at *; omega)
  have hlow : ‖∑ n ∈ Icc 1 ⌊U⌋₊, c n * f n‖ ≤ U := by
    apply trivial_sum _ _ U hU.le
    intro n hn1
    rw [norm_mul, hn n (by exact_mod_cast (show 0 < n by omega)), mul_one]
    exact hc n hn1
  have hboundary : ‖f U * ∑ n ∈ Icc 1 ⌊U⌋₊, c n‖ ≤ U := by
    rw [norm_mul, hn U hU, one_mul]
    exact trivial_sum c hc U hU.le
  have htop : ‖f y * ∑ n ∈ Icc 1 ⌊y⌋₊, c n‖ ≤ D*y := by
    rw [norm_mul, hn y (hU.trans_le hUy), one_mul]
    exact hprefix y hUy le_rfl
  have hint : ‖∫ u in Set.Ioc U y, deriv f u * ∑ n ∈ Icc 1 ⌊u⌋₊, c n‖ ≤
      (y-U) * (|t| *D) := by
    have hb : ∀ u ∈ Set.Ioc U y, ‖deriv f u * ∑ n ∈ Icc 1 ⌊u⌋₊, c n‖ ≤ |t| *D := by
      intro u hu
      have hu0 := hU.trans hu.1
      rw [norm_mul, phase_deriv_norm t u hu0]
      calc
        |t|/u * ‖∑ n ∈ Icc 1 ⌊u⌋₊, c n‖ ≤ |t|/u * (D*u) :=
          mul_le_mul_of_nonneg_left (hprefix u hu.1.le hu.2) (by positivity)
        _ = |t| *D := by field_simp
    have hi := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (measure_Ioc_lt_top : volume (Set.Ioc U y) < ⊤) hb
    simpa only [Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hUy), mul_comm] using hi
  change ‖∑ n ∈ Icc 1 ⌊y⌋₊, c n * f n‖ ≤ _
  rw [hsplit, hab]
  calc
    _ ≤ ‖∑ n ∈ Icc 1 ⌊U⌋₊, c n * f n‖ +
        (‖f y * ∑ n ∈ Icc 1 ⌊y⌋₊, c n‖ +
          ‖f U * ∑ n ∈ Icc 1 ⌊U⌋₊, c n‖ +
          ‖∫ u in Set.Ioc U y, deriv f u * ∑ n ∈ Icc 1 ⌊u⌋₊, c n‖) := by
      apply (norm_add_le _ _).trans
      apply add_le_add le_rfl
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ U + (D*y + U + (y-U)*(|t| *D)) := by gcongr
    _ ≤ 2*U + (1+|t|)*D*y := by nlinarith [mul_nonneg hU.le (mul_nonneg (abs_nonneg t) hD)]
end SmallT754
end

/- SmallTScalars754 -/
section
namespace SmallT754
set_option maxHeartbeats 1500000 in
lemma log_power_bound (A c X : ℝ) (hA : 0 < A) (hc : 0 < c) (hX : 1 ≤ X) :
    Real.log X ^ A ≤ (A / c)^A * X^c := by
  have hX0 : 0 ≤ X := by linarith
  have hh := Real.log_le_rpow_div hX0 (div_pos hc hA)
  calc
    Real.log X ^ A ≤ (X^(c/A) / (c/A))^A :=
      Real.rpow_le_rpow (Real.log_nonneg hX) hh hA.le
    _ = (A/c)^A * X^c := by
      rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hX0 _) (by positivity),
        ← Real.rpow_mul hX0]
      have he : c/A*A = c := by field_simp
      have hi : (c/A)⁻¹ = A/c := by field_simp
      rw [he, hi, mul_comm]
set_option maxHeartbeats 1500000 in
lemma modulus_transfer (A E c L : ℝ) (hc : 0 < c) (hL : 1 ≤ L)
    (hE : 0 ≤ E) (hlarge : c^(-(A+E+1)) ≤ L) :
    L^A ≤ (c*L)^(A+E+1) := by
  have hL0 : 0 < L := by linarith
  have hp : c^(-(A+E+1)) ≤ L^(E+1) := by
    exact hlarge.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hL (show (1:ℝ) ≤ E+1 by linarith))
  have hmul := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hc.le (A+E+1))
  have hi : c^(A+E+1) * c^(-(A+E+1)) = 1 := by
    rw [← Real.rpow_add hc]; simp
  rw [hi] at hmul
  have hfinal := mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hL0.le A)
  calc
    L^A = L^A*1 := by ring
    _ ≤ L^A*(c^(A+E+1)*L^(E+1)) := hfinal
    _ = (c*L)^(A+E+1) := by
      rw [Real.mul_rpow hc.le hL0.le]
      calc
        L^A * (c^(A+E+1)*L^(E+1)) = c^(A+E+1) * (L^A*L^(E+1)) := by ring
        _ = _ := by rw [← Real.rpow_add hL0]; congr 2; ring
set_option maxHeartbeats 1500000 in
lemma low_scalar (A c X y : ℝ) (hA : 0 < A) (hc : 0 < c) (hX : 1 < X)
    (hy : X^(2*c)/2 ≤ y) :
    2*X^c ≤ (4*(A/c)^A) * y * Real.log X^(-A) := by
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos hX
  have hU : 0 < X^c := Real.rpow_pos_of_pos hX0 c
  have hp := log_power_bound A c X hA hc hX.le
  have he : X^(2*c) = X^c * X^c := by rw [← Real.rpow_add hX0]; congr 1; ring
  rw [he] at hy
  have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*X^c by positivity)
  have hk : 0 ≤ (A/c)^A := by positivity
  have hbig : 2*X^c * Real.log X^A ≤ (4*(A/c)^A)*y := by
    nlinarith [mul_le_mul_of_nonneg_left hy hk]
  have hout := mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hL.le (-A))
  have hid : Real.log X^A * Real.log X^(-A) = 1 := by rw [← Real.rpow_add hL]; simp
  simpa only [mul_assoc, hid, mul_one] using hout
set_option maxHeartbeats 1500000 in
lemma high_scalar (A E H L y t : ℝ) (hE : 0 ≤ E) (hH : 0 ≤ H)
    (hL : 1 ≤ L) (hy : 0 ≤ y) (ht : |t| ≤ L^E) :
    (1+|t|) * (H * L^(-(A+E+1))) * y ≤ (2*H) * y * L^(-A) := by
  have hL0 : 0 < L := by linarith
  have hone : 1 ≤ L^E := Real.one_le_rpow hL hE
  have htt : 1+|t| ≤ 2*L^E := by linarith
  have hp : L^(-A-1) ≤ L^(-A) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  calc
    (1+|t|) * (H * L^(-(A+E+1))) * y ≤ (2*L^E)*(H*L^(-(A+E+1)))*y := by gcongr
    _ = (2*H)*y*L^(-A-1) := by
      calc
        _ = (2*H)*y*(L^E*L^(-(A+E+1))) := by ring
        _ = _ := by rw [← Real.rpow_add hL0]; congr 1; ring
    _ ≤ _ := by gcongr
end SmallT754
end

/- SmallT754 -/
section
namespace SmallT754
open ArcsMS ArcsMSCore ArcsMSChain Finset Complex Filter
set_option maxHeartbeats 1500000 in
theorem smallT_strong (hprim : ArcsMSPlan.PrimRed) :
    SWIK → MuPNT → ∀ A α E : ℝ, 0 < A → 0 < α → 0 ≤ E →
      ∃ K X1 : ℝ, ∀ X : ℝ, X1 ≤ X → ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
        1 ≤ q → (q : ℝ) ≤ Real.log X^A → ∀ t : ℝ, |t| ≤ Real.log X^E →
          ∀ y : ℝ, X^α/2 ≤ y → ‖pre χ t y‖ ≤ K*y*Real.log X^(-A) := by
  intro hsw hmu A α E hA hα hE
  let B : ℝ := A+E+1
  let c : ℝ := α/2
  have hB : 0 < B := by dsimp [B]; linarith
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨C, hC⟩ := hprim hsw hmu B hB
  let H : ℝ := max C 0 * c^(-B)
  have hH : 0 ≤ H := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hc.le _)
  have hevent : ∀ᶠ X : ℝ in atTop,
      2 ≤ X ∧ 1 ≤ Real.log X ∧ c^(-B) ≤ Real.log X ∧ 2 ≤ X^c := by
    filter_upwards [eventually_ge_atTop (2:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
      Real.tendsto_log_atTop.eventually_ge_atTop (c^(-B)),
      (tendsto_rpow_atTop hc).eventually_ge_atTop 2] with X hX hL hlarge hU
    exact ⟨hX,hL,hlarge,hU⟩
  obtain ⟨X1,hX1⟩ := eventually_atTop.mp hevent
  refine ⟨4*(A/c)^A + 2*H, X1, ?_⟩
  intro X hX q χ hq hqL t ht y hy
  obtain ⟨hX2,hL1,hlarge,hU2⟩ := hX1 X hX
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := by linarith
  have hU : 0 < X^c := Real.rpow_pos_of_pos hX0 c
  have hpow : X^α = X^c * X^c := by
    rw [← Real.rpow_add hX0]
    congr 1
    dsimp [c]
    ring
  have hUy : X^c ≤ y := by rw [hpow] at hy; nlinarith
  have hy0 : 0 ≤ y := (hU.trans_le hUy).le
  have hlogU : Real.log (X^c) = c * Real.log X := by
    rw [Real.log_rpow hX0]
  have hmod := modulus_transfer A E c (Real.log X) hc hL1 hE hlarge
  let a : ℕ → ℂ := fun n => ((ArithmeticFunction.moebius n : ℤ):ℂ) * χ n
  have ha0 : a 0 = 0 := by simp [a]
  haveI : NeZero q := ⟨by omega⟩
  have ha : ∀ n, 1 ≤ n → ‖a n‖ ≤ 1 := by
    intro n hn
    dsimp [a]
    rw [norm_mul, Complex.norm_intCast]
    have hm : |((ArithmeticFunction.moebius n : ℤ):ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    exact (mul_le_mul hm (χ.norm_le_one _) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hp : ∀ u : ℝ, X^c ≤ u → u ≤ y →
      ‖∑ n ∈ Icc 1 ⌊u⌋₊, a n‖ ≤ (H * Real.log X^(-B)) * u := by
    intro u hu huy
    have hu2 : 2 ≤ u := hU2.trans hu
    have hu0 : 0 < u := by linarith
    have hlogu : c*Real.log X ≤ Real.log u := by
      rw [← hlogU]
      exact Real.log_le_log hU hu
    have hqu : (q:ℝ) ≤ Real.log u^B := hqL.trans (hmod.trans
      (Real.rpow_le_rpow (mul_nonneg hc.le hL.le) hlogu hB.le))
    have hb := hC u hu2 q χ hq hqu
    have hneg := Real.rpow_le_rpow_of_nonpos (mul_pos hc hL) hlogu (neg_nonpos.mpr hB.le)
    calc
      ‖∑ n ∈ Icc 1 ⌊u⌋₊, a n‖ ≤ C*u*Real.log u^(-B) := hb
      _ ≤ max C 0*u*Real.log u^(-B) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C 0) hu0.le)
        (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
      _ ≤ max C 0*u*(c*Real.log X)^(-B) := by gcongr
      _ = (H*Real.log X^(-B))*u := by
        rw [Real.mul_rpow hc.le hL.le]
        dsimp [H]
        ring
  have hab := abel_bound a ha0 ha t (X^c) y (H*Real.log X^(-B)) hU hUy
    (mul_nonneg hH (Real.rpow_nonneg hL.le _)) hp
  change ‖pre χ t y‖ ≤ _ at hab
  have hlo := low_scalar A c X y hA hc (by linarith) (by
    convert hy using 2
    dsimp [c]
    congr 2
    ring)
  have hhi := high_scalar A E H (Real.log X) y t hE hH hL1 hy0 ht
  calc
    ‖pre χ t y‖ ≤ 2*X^c + (1+|t|)*(H*Real.log X^(-B))*y := hab
    _ ≤ (4*(A/c)^A)*y*Real.log X^(-A) + (2*H)*y*Real.log X^(-A) :=
      add_le_add hlo hhi
    _ = _ := by ring
set_option maxHeartbeats 1500000 in
theorem smallT (hprim : ArcsMSPlan.PrimRed) : ArcsMSChain.SmallT := by
  intro hsw hmu A α E hA hα _hα1 hE
  obtain ⟨K,X1,h⟩ := smallT_strong hprim hsw hmu A α E hA hα hE
  exact ⟨K,X1,fun X hX q χ hq hqL t ht y hy _hyupper => h X hX q χ hq hqL t ht y hy⟩
end SmallT754
end

/- SmoothErrMS745 -/
section
namespace ArcsMSC1SE745
open Complex ArcsMSCore
set_option maxHeartbeats 1500000 in
lemma wt_eq_one {h x : ℝ} (hh : 0 < h) (hx : 0 < x) (hx1 : x ≤ 1) : wt h x = 1 := by
  rw [wt, if_pos hx, max_eq_left (by linarith : 0 ≤ 1 + h - x),
    max_eq_left (by linarith : 0 ≤ 1 - x)]
  have hdiff : 1 + h - x - (1 - x) = h := by ring
  rw [hdiff, div_self hh.ne']
set_option maxHeartbeats 1500000 in
lemma wt_mem_unit {h : ℝ} (hh : 0 < h) (x : ℝ) : 0 ≤ wt h x ∧ wt h x ≤ 1 := by
  by_cases hx : 0 < x
  · by_cases hx1 : x ≤ 1
    · rw [wt_eq_one hh hx hx1]
      exact ⟨by norm_num, le_rfl⟩
    · rw [wt, if_pos hx, max_eq_right (by linarith : 1 - x ≤ 0), sub_zero]
      exact ⟨div_nonneg (le_max_right _ _) hh.le,
        (div_le_one hh).2 (max_le (by linarith) hh.le)⟩
  · simp [wt, hx]
set_option maxHeartbeats 1500000 in
lemma mc_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖mc χ t n‖ ≤ 1 := by
  have hmu : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hchi : ‖χ n‖ ≤ 1 := DirichletCharacter.norm_le_one χ n
  have hph : ‖(n : ℂ) ^ (-((t : ℂ) * I))‖ = 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hn]
    simp
  rw [mc, norm_mul, norm_mul, hph, mul_one]
  calc ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ * ‖χ n‖ ≤ 1 * 1 :=
        mul_le_mul hmu hchi (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1
set_option maxHeartbeats 1500000 in
lemma floor_le_floor {h y : ℝ} (hh : 0 ≤ h) (hy : 0 ≤ y) : ⌊y⌋₊ ≤ ⌊(1 + h) * y⌋₊ :=
  Nat.floor_mono (by nlinarith)
set_option maxHeartbeats 1500000 in
lemma tail_card_lt {h y : ℝ} (hh : 0 ≤ h) (hy : 0 ≤ y) :
    ((⌊(1 + h) * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) < h * y + 1 := by
  rw [Nat.cast_sub (floor_le_floor hh hy)]
  have hup := Nat.floor_le (by positivity : 0 ≤ (1 + h) * y)
  have hlow := Nat.lt_floor_add_one y
  nlinarith
set_option maxHeartbeats 1500000 in
lemma smo_split {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {h y : ℝ} (hh : 0 < h) (hy : 0 < y) :
    smo χ t h y = pre χ t y +
      ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊(1 + h) * y⌋₊, mc χ t n * ((wt h ((n : ℝ) / y) : ℝ) : ℂ) := by
  have hfl := floor_le_floor hh.le hy.le
  have hU : Finset.Icc 1 ⌊(1 + h) * y⌋₊ =
      Finset.Icc 1 ⌊y⌋₊ ∪ Finset.Ioc ⌊y⌋₊ ⌊(1 + h) * y⌋₊ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hD : Disjoint (Finset.Icc 1 ⌊y⌋₊) (Finset.Ioc ⌊y⌋₊ ⌊(1 + h) * y⌋₊) := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hn hm
    omega
  unfold smo
  rw [hU, Finset.sum_union hD]
  congr 1
  unfold pre
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hn1, hny⟩ := Finset.mem_Icc.mp hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hny' : (n : ℝ) ≤ y := (Nat.cast_le.mpr hny).trans (Nat.floor_le hy.le)
  rw [wt_eq_one hh (div_pos hn0 hy) ((div_le_one hy).2 hny')]
  simp
set_option maxHeartbeats 1500000 in
theorem smoothErr_card {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {h y : ℝ} (hh : 0 < h)
    (hy : 0 < y) :
    ‖pre χ t y - smo χ t h y‖ ≤ ((⌊(1 + h) * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) := by
  rw [smo_split χ t hh hy, sub_add_cancel_left, norm_neg]
  calc
    _ ≤ ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊(1 + h) * y⌋₊, ‖mc χ t n * ((wt h ((n : ℝ) / y) : ℝ) : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ioc ⌊y⌋₊ ⌊(1 + h) * y⌋₊, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hn).1
      have hw := wt_mem_unit hh ((n : ℝ) / y)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw.1]
      calc ‖mc χ t n‖ * wt h ((n : ℝ) / y) ≤ 1 * 1 :=
            mul_le_mul (mc_norm_le χ t hn0) hw.2 hw.1 zero_le_one
        _ = 1 := one_mul 1
    _ = ((⌊(1 + h) * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) := by simp
set_option maxHeartbeats 1500000 in
theorem smoothErrMC : ArcsMSChain.SmoothErrMC := by
  intro q χ t h y hh hy
  exact ((smoothErr_card χ t hh hy).trans_lt (tail_card_lt hh.le hy.le)).le
end ArcsMSC1SE745
end

/- Trunc746 -/
section
namespace ArcsMSTrunc746
open ArcsMSCore ArcsMSChain Complex MeasureTheory
set_option maxHeartbeats 1500000 in
lemma pi_sub_arctan_le {T : ℝ} (hT : 0 < T) : Real.pi - 2 * Real.arctan T ≤ 2 / T := by
  have h1 : Real.pi - 2 * Real.arctan T = 2 * Real.arctan T⁻¹ := by
    rw [Real.arctan_inv_of_pos hT]; ring
  have h2 : Real.arctan T⁻¹ ≤ T⁻¹ := by
    have hpos : 0 < Real.arctan T⁻¹ := Real.arctan_pos.mpr (inv_pos.mpr hT)
    have := Real.lt_tan hpos (Real.arctan_lt_pi_div_two _)
    rw [Real.tan_arctan] at this
    exact this.le
  rw [h1, div_eq_mul_inv]
  linarith
set_option maxHeartbeats 1500000 in
lemma integral_compl_inv_one_add_sq {T : ℝ} (hT : 0 < T) :
    ∫ t in (Set.Ioc (-T) T)ᶜ, (1 + t ^ 2)⁻¹ = Real.pi - 2 * Real.arctan T := by
  have hS : ∫ t in Set.Ioc (-T) T, (1 + t ^ 2)⁻¹ = 2 * Real.arctan T := by
    rw [← intervalIntegral.integral_of_le (by linarith), integral_inv_one_add_sq,
      Real.arctan_neg]
    ring
  have := integral_add_compl (measurableSet_Ioc (a := -T) (b := T)) integrable_inv_one_add_sq
  rw [integral_univ_inv_one_add_sq, hS] at this
  linarith
set_option maxHeartbeats 1500000 in
theorem main (hK : KernelDom) : TruncG := by
  intro G α h y T M hα1 hα2 hh0 hh1 hy hT hGcont hGbound
  have hM : 0 ≤ M := (norm_nonneg _).trans (hGbound 0)
  set C : ℝ := M * y ^ α * (16 / h) with hC
  have hCnn : 0 ≤ C := by positivity
  set f : ℝ → ℂ := fun t => FG G h y ((α : ℂ) + (t : ℂ) * I) with hf
  have hbound : ∀ t : ℝ, ‖f t‖ ≤ C * (1 + t ^ 2)⁻¹ := by
    intro t
    have hb := ArcsMSContour746.norm_fg_le hK hh0 hh1 hα1 hα2 hy (hGbound t)
    have h16 : 16 / (h * (1 + t ^ 2)) = (16 / h) * (1 + t ^ 2)⁻¹ := by
      field_simp
    calc
      ‖f t‖ ≤ M * y ^ α * (16 / (h * (1 + t ^ 2))) := hb
      _ = C * (1 + t ^ 2)⁻¹ := by rw [h16, hC]; ring
  have hcont : Continuous f := by
    have hlin : Continuous (fun t : ℝ => (α : ℂ) + (t : ℂ) * I) := by fun_prop
    have hy' : Continuous (fun t : ℝ => (y : ℂ) ^ ((α : ℂ) + (t : ℂ) * I)) :=
      hlin.const_cpow (Or.inl (by exact_mod_cast hy.ne'))
    have hk : Continuous (fun t : ℝ => ker h ((α : ℂ) + (t : ℂ) * I)) := by
      unfold ker
      apply Continuous.div
      · have hb : (((1 + h : ℝ)) : ℂ) ≠ 0 := by
          have : (0 : ℝ) < 1 + h := by linarith
          exact_mod_cast this.ne'
        exact ((hlin.add continuous_const).const_cpow (Or.inl hb)).sub continuous_const
      · fun_prop
      · intro t
        have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh0.ne'
        have hs0 : (α : ℂ) + (t : ℂ) * I ≠ 0 := by
          intro heq
          have := congrArg Complex.re heq
          simp at this
          linarith
        have hs1 : (α : ℂ) + (t : ℂ) * I + 1 ≠ 0 := by
          intro heq
          have := congrArg Complex.re heq
          simp at this
          linarith
        exact mul_ne_zero (mul_ne_zero hh' hs0) hs1
    exact (hGcont.mul hy').mul hk
  have hg : Integrable (fun t : ℝ => C * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul C
  have hint : Integrable f :=
    hg.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  have hsplit : (∫ t : ℝ, f t) - vertG G α h y T =
      ∫ t in (Set.Ioc (-T) T)ᶜ, f t := by
    have hv : vertG G α h y T = ∫ t in Set.Ioc (-T) T, f t := by
      unfold vertG
      rw [intervalIntegral.integral_of_le (by linarith)]
    rw [hv, ← integral_add_compl measurableSet_Ioc hint]
    ring
  have htail : ‖∫ t in (Set.Ioc (-T) T)ᶜ, f t‖ ≤ C * (Real.pi - 2 * Real.arctan T) := by
    calc
      ‖∫ t in (Set.Ioc (-T) T)ᶜ, f t‖ ≤
          ∫ t in (Set.Ioc (-T) T)ᶜ, C * (1 + t ^ 2)⁻¹ :=
        norm_integral_le_of_norm_le hg.integrableOn (Filter.Eventually.of_forall hbound)
      _ = C * (Real.pi - 2 * Real.arctan T) := by
        rw [integral_const_mul, integral_compl_inv_one_add_sq hT]
  have harc := pi_sub_arctan_le hT
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfac : (1 / (2 * Real.pi)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  rw [← mul_sub, norm_mul, hsplit]
  have hn : ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hn]
  have hT2 : C * (Real.pi - 2 * Real.arctan T) ≤ C * (2 / T) :=
    mul_le_mul_of_nonneg_left harc hCnn
  have hfinal : C * (2 / T) = 32 * M * y ^ α / (h * T) := by
    rw [hC]
    field_simp
    ring
  calc
    1 / (2 * Real.pi) * ‖∫ t in (Set.Ioc (-T) T)ᶜ, f t‖
        ≤ 1 * ‖∫ t in (Set.Ioc (-T) T)ᶜ, f t‖ :=
      mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
    _ ≤ C * (2 / T) := by rw [one_mul]; linarith
    _ = 32 * M * y ^ α / (h * T) := hfinal
end ArcsMSTrunc746
end

/- AuditMS -/
section
namespace AuditMS
set_option maxHeartbeats 1500000 in
theorem n71 : ArcsMSInvL.FarRight := FarRight740.main
set_option maxHeartbeats 1500000 in
theorem n24 : ArcsMSPlan.PrimRed := PrimProbe732.main
set_option maxHeartbeats 1500000 in
theorem n72 : ArcsMSChain.SmallT := SmallT754.smallT n24
set_option maxHeartbeats 1500000 in
theorem n52 : ArcsMSChain.SmoothErrMC := ArcsMSC1SE745.smoothErrMC
set_option maxHeartbeats 1500000 in
theorem n53 : ArcsMSChain.MellinW := ArcsMSC2MW745.mellinW
set_option maxHeartbeats 1500000 in
theorem n54 : ArcsMSChain.KernelDom := ArcsMSC3KD745.kernelDom
set_option maxHeartbeats 1500000 in
theorem n55 : ArcsMSChain.ExactMC := ExactMC748.main n53 n54
set_option maxHeartbeats 1500000 in
theorem n56 : ArcsMSChain.RightLineMC := MSRight747.rightLineMC n71
set_option maxHeartbeats 1500000 in
theorem n57 : ArcsMSChain.TruncG := ArcsMSTrunc746.main n54
set_option maxHeartbeats 1500000 in
theorem n58 : ArcsMSChain.ShiftG := MSShift747.shiftG
set_option maxHeartbeats 1500000 in
theorem n59 : ArcsMSChain.HoloInvL := MSInvHol747.holoInvL
set_option maxHeartbeats 1500000 in
theorem n61 : ArcsMSChain.LeftBoundG := ArcsMSLeft746.main n54
set_option maxHeartbeats 1500000 in
theorem n63 : ArcsMSChain.HorizBoundG := ArcsMSHoriz746.main n54
set_option maxHeartbeats 1500000 in
theorem n65 : ArcsMSChain.ParamsMS := ArcsMSParams758.main
set_option maxHeartbeats 1500000 in
theorem n68 : ArcsMSChain.CoreMC := CoreCompRv752.coreMC_of n52 n55 n56 n57 n58 n59 n61 n63 n65
set_option maxHeartbeats 1500000 in
theorem n70 : ArcsMSChain.PartSumHalf := PartSumHalf750.main
set_option maxHeartbeats 1500000 in
theorem n81 : ArcsMSChain.BoxZeta := MuAnalytic749.boxZeta
set_option maxHeartbeats 1500000 in
theorem n76 : ArcsMSChain.ExactMu := ExactMu748.main n55
set_option maxHeartbeats 1500000 in
theorem n78 : ArcsMSChain.RightLineZ := RightLineZ748.main n71
set_option maxHeartbeats 1500000 in
theorem n80 : ArcsMSChain.ShiftMu := MuAnalytic749.shiftMu n58
set_option maxHeartbeats 1500000 in
theorem n82 : ArcsMSChain.SplitMu := RevSplit743.splitMu
set_option maxHeartbeats 1500000 in
theorem n83 : ArcsMSChain.ParamsMu := MuParams755.main
set_option maxHeartbeats 1500000 in
theorem n79 : ArcsMSChain.MuCore := MuCore755.main n52 n76 n78 n57 n80 n61 n63 n82 n83
set_option maxHeartbeats 1500000 in
theorem n77 : ArcsMSChain.MuAssembly := MuAssembly749.muAssembly
end AuditMS
end

namespace BCC.Growth
open Complex ArcsMSCore
def StrongInv (A C X0 : ℝ) : Prop :=
  ∀ X : ℝ, X0 ≤ X → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q : ℝ) ≤ Real.log X ^ A →
    ∀ σ τ : ℝ, sig1 q X ≤ σ → (χ ≠ 1 ∨ 3 ≤ |τ|) → |τ| ≤ 2 * X →
      DirichletCharacter.LFunction χ ((σ : ℂ) + (τ : ℂ) * I) ≠ 0 ∧
      ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + (τ : ℂ) * I))⁻¹‖ ≤ C * Real.log X ^ (3*A+5)
def InverseBound : Prop := ∀ A : ℝ, 0 < A → ∃ C X0 : ℝ, 0 ≤ C ∧ StrongInv A C X0
set_option maxHeartbeats 1500000 in
theorem invAt (hGRH : BCC.Growth.InverseBound) (A : ℝ) (hA : 0 < A) :
    ∃ C X0 : ℝ, 0 ≤ C ∧ InvLAt A (3*A+5) C X0 := by
  obtain ⟨C,X0,hC,h⟩ := hGRH A hA
  refine ⟨C,X0,hC,?_⟩
  intro X hx q hq0 χ hq σ τ hs ht ht'
  exact h X hx q χ hq σ τ hs (Or.inr (by linarith)) ht'
end BCC.Growth
/- BCCMobius -/
section
namespace BCC.Mobius
open ArcsMS ArcsMSCore ArcsMSChain Complex Finset
set_option maxHeartbeats 1500000 in
theorem mu (h : BCC.Growth.InverseBound) : ArcsMS.MuPNT := by
  intro A hA
  obtain ⟨C,X0,hC,H⟩ := Growth.invAt h A hA
  obtain ⟨K,X1,hb⟩ := AuditMS.n79 A (3*A+5) C X0 hA (by linarith) hC H AuditMS.n81
  exact AuditMS.n77 A K X1 hA hb
set_option maxHeartbeats 1500000 in
theorem nonprincipal (hgrh : BCC.Growth.InverseBound) (A : ℝ) (hA : 0 < A) :
    ∃ K X1 : ℝ, ∀ X : ℝ, X1 ≤ X → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → (q : ℝ) ≤ Real.log X ^ A → ‖pre χ 0 X‖ ≤ K * X * Real.log X ^ (-A) := by
  obtain ⟨C,X0,hC,hInv⟩ := hgrh A hA
  let C1 : ℝ := 3*A+5
  obtain ⟨K,XP,hP⟩ := AuditMS.n65 A 1 C1 C hA zero_lt_one le_rfl (by dsimp [C1]; linarith) hC
  refine ⟨K,max X0 (max XP 3),?_⟩
  intro X hX q hqNZ χ hχ hq
  obtain ⟨hX0,h⟩ := max_le_iff.mp hX
  obtain ⟨hXP,h3⟩ := max_le_iff.mp h
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  let t : ℝ := 0
  let y : ℝ := X
  obtain ⟨_hX3, _hXa, hy1', hh0, hh1, hT0, hTX, _hTT1, hα1, hα2, hσ34, hσ1, herr⟩ :=
    hP X hXP q hq1 hq y (by rw [Real.rpow_one]; dsimp [y]; linarith)
      (by rw [Real.rpow_one]; dsimp [y]; linarith)
  have hy0 : 0 < y := by linarith
  have hσα : sig1 q X ≤ alp y := by linarith
  have hσpos : 0 < sig1 q X := by linarith
  have height : ∀ v : ℝ, |v| ≤ Tp A C1 X → |v + t| ≤ 2 * X := by
    intro v hv
    rw [show t = 0 by rfl,add_zero]
    linarith

  have bnd : ∀ u v : ℝ, sig1 q X ≤ u → |v| ≤ Tp A C1 X →
      ‖invL χ t ((u : ℂ) + (v : ℂ) * I)‖ ≤ C * Real.log X ^ C1 := by
    intro u v hu hv
    have hhi := height v hv
    have key := hInv X hX0 q χ hq u (v + t) hu (.inl hχ) hhi
    have e : (u : ℂ) + (v : ℂ) * I + (t : ℂ) * I = (u : ℂ) + ((v + t : ℝ) : ℂ) * I := by
      push_cast; ring
    unfold invL
    rw [e]
    exact key.2

  have hRect : ∀ s ∈ (Set.uIcc (sig1 q X) (alp y) ×ℂ Set.uIcc (-(Tp A C1 X)) (Tp A C1 X)),
      sig1 q X ≤ s.re ∧ |s.im| ≤ Tp A C1 X := by
    intro s hs
    rw [Complex.mem_reProdIm, Set.uIcc_of_le hσα, Set.uIcc_of_le (by linarith)] at hs
    exact ⟨hs.1.1, abs_le.mpr hs.2⟩

  have hDiff : DifferentiableOn ℂ (invL χ t)
      (Set.uIcc (sig1 q X) (alp y) ×ℂ Set.uIcc (-(Tp A C1 X)) (Tp A C1 X)) := by
    apply AuditMS.n59 q χ t
    intro s hs
    obtain ⟨hre, him⟩ := hRect s hs
    have hhi := height s.im him
    have key := hInv X hX0 q χ hq s.re (s.im + t) hre (.inl hχ) hhi
    have e : s + (t : ℂ) * I = (s.re : ℂ) + ((s.im + t : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [e]
    exact ⟨Or.inr hχ,key.1⟩

  obtain ⟨hcont, hM⟩ := AuditMS.n56 q χ t (alp y) hα1
  have e1 := AuditMS.n52 q χ t (hp A X) y hh0 hy0
  have e2 := AuditMS.n55 q χ t (alp y) (hp A X) y hα1 hα2 hh0 hh1 hy0
  have e3 := AuditMS.n57 (invL χ t) (alp y) (hp A X) y (Tp A C1 X) (1 + 1 / (alp y - 1))
    (by linarith) hα2 hh0 hh1 hy0 hT0 hcont hM
  have e4 := AuditMS.n58 (invL χ t) (sig1 q X) (alp y) (hp A X) y (Tp A C1 X) hσpos hσα hh0 hy0 hT0.le hDiff
  have e5 := AuditMS.n61 (invL χ t) (sig1 q X) (hp A X) y (Tp A C1 X) (C * Real.log X ^ C1)
    hσ34 (by linarith) hh0 hh1 hy0 hT0.le
    (fun v hv1 hv2 => bnd (sig1 q X) v le_rfl (abs_le.mpr ⟨hv1, hv2⟩))
  have e6 := AuditMS.n63 (invL χ t) (sig1 q X) (alp y) (hp A X) y (Tp A C1 X) (C * Real.log X ^ C1)
    hσ34 hσα hα2 hh0 hh1 hy1'
    (fun x hx1 _ => ⟨bnd x (-(Tp A C1 X)) hx1 (by rw [abs_neg, abs_of_pos hT0]),
                     bnd x (Tp A C1 X) hx1 (by rw [abs_of_pos hT0])⟩)
  rw [← e2] at e3
  have hc : ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

  have hfin : ‖pre χ t y‖ ≤
      err (hp A X) (Tp A C1 X) (alp y) (sig1 q X) (C * Real.log X ^ C1) y :=
    CoreCompRv752.assemble _ _ _ _ _ _ _ _ _ _ _ hc e1 e3 e4 e5 e6

  exact hfin.trans herr
set_option maxHeartbeats 1500000 in
theorem primitive (h : BCC.Growth.InverseBound) : ArcsMS.SWIK := by
  intro A hA
  obtain ⟨K,X1,H⟩ := nonprincipal h (A+A) (by linarith)
  let M := max X1 (Real.exp 1)
  let C := max (max K 1) (Real.log M ^ A)
  refine ⟨C,?_⟩
  intro q χ hq hp x hx
  have : NeZero q := ⟨by omega⟩
  have hχ : χ ≠ 1 := by
    intro heq
    rw [heq, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hp
    omega
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hs : 1 ≤ Real.sqrt q := by simpa using Real.sqrt_le_sqrt hq'
  have hK : K ≤ C := (le_max_left ..).trans (le_max_left ..)
  have hC : 1 ≤ C := (le_max_right ..).trans (le_max_left ..)
  have hC' : 0 ≤ C := by linarith
  have hCs : C ≤ C * Real.sqrt q := le_mul_of_one_le_right hC' hs
  have hxp : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have eq : (∑ n ∈ Icc 1 ⌊x⌋₊, χ n * ((ArithmeticFunction.moebius n : ℤ) : ℂ)) =
      pre χ 0 x := by
    simp only [pre,mc,ofReal_zero,zero_mul,neg_zero,cpow_zero,mul_one]
    exact sum_congr rfl (fun i _ => mul_comm _ _)
  rw [eq]
  have trivial : Real.log x ^ A ≤ C * Real.sqrt q →
      ‖pre χ 0 x‖ ≤ C * Real.sqrt q * x * Real.log x ^ (-A) := by
    intro hlx
    have htr : ‖pre χ 0 x‖ ≤ x := by
      simp only [pre,mc,ofReal_zero,zero_mul,neg_zero,cpow_zero,mul_one]
      exact PrimProbe732.sum_trivial q (by omega) χ x hxp.le
    refine htr.trans ?_
    rw [Real.rpow_neg hl.le,← div_eq_mul_inv, le_div_iff₀ (by positivity),mul_comm x]
    exact mul_le_mul_of_nonneg_right hlx hxp.le
  rcases le_or_gt M x with hm | hm
  · rcases le_or_gt (q:ℝ) (Real.log x ^ (A+A)) with hqsmall | hqbig
    · have hl1 : 1 ≤ Real.log x := by
        have he := Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hm)
        rwa [Real.log_exp] at he
      refine (H x ((le_max_left ..).trans hm) q χ hχ hqsmall).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hK.trans hCs) hxp.le)
        (Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)) (by positivity) (by positivity)
    · apply trivial
      rw [Real.rpow_add hl, ← sq] at hqbig
      exact (Real.le_sqrt_of_sq_le hqbig.le).trans (le_mul_of_one_le_left (by positivity) hC)
  · exact trivial ((Real.rpow_le_rpow hl.le (Real.log_le_log hxp hm.le) hA.le).trans
      ((le_max_right ..).trans hCs))
set_option maxHeartbeats 1500000 in
theorem mstt (h : BCC.Growth.InverseBound) : ArcsMS.MsttBody := by
  intro α A hα hα1 hA
  obtain ⟨C,X0,hC,HI⟩ := Growth.invAt h A hA
  let C1 : ℝ := 3*A+5
  have hSW := primitive h
  have hMu := mu h
  obtain ⟨KC, XC, HC⟩ := AuditMS.n68 A α (max C1 0) (max C 1) (max X0 3)
    hA hα hα1 (le_max_right _ _) (le_trans zero_le_one (le_max_right _ _))
    (MsttAssembly750.invLAt_pos HI)
  obtain ⟨KS, XS, HS⟩ := AuditMS.n72 hSW hMu A α (2 * A + max C1 0 + 2)
    hA hα hα1 (by positivity)
  let K : ℝ := max (max KC KS) 0
  refine ⟨3 * K, max (max XC XS) (max 3 (Real.exp (Real.log 2 / α))), ?_⟩
  intro X hX q χ hq0 hq t ht a b ha hb
  have hXC : XC ≤ X := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hX
  have hXS : XS ≤ X := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hX
  have hX3 : (3 : ℝ) ≤ X := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hX
  have hXe : Real.exp (Real.log 2 / α) ≤ X :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans hX
  have hXp : 0 < X := by linarith
  have hN : (2 : ℝ) ≤ X ^ α := by
    rw [Real.rpow_def_of_pos hXp]
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log X * α) := Real.exp_le_exp.mpr (by
        have hl := Real.log_le_log (Real.exp_pos _) hXe
        rw [Real.log_exp] at hl
        have := (div_le_iff₀ hα).mp hl
        nlinarith)
  have hE : 0 ≤ Real.log X ^ (-A) := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hK0 : 0 ≤ K := le_max_right _ _
  have hKC : KC ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKS : KS ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hpref : ∀ u : ℝ, X ^ α / 2 ≤ u → u ≤ 2 * X ^ α →
      ‖pre χ t u‖ ≤ K * u * Real.log X ^ (-A) := by
    intro u hu hu2
    have hu0 : 0 ≤ u := by linarith
    rcases le_or_gt |t| (T1p A (max C1 0) X) with hsmall | hlarge
    · exact (HS X hXS q χ hq0 hq t hsmall u hu hu2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKS hu0) hE)
    · have : NeZero q := ⟨by omega⟩
      exact (HC X hXC q χ hq t hlarge ht u hu hu2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC hu0) hE)
  have H := AuditMS.n70 q χ t (X ^ α) K (Real.log X ^ (-A)) hN hK0 hE hpref a b ha hb
  have heq : (X ^ α) ^ (1 / 2 : ℝ) = X ^ (α / 2) := by
    rw [← Real.rpow_mul hXp.le]
    congr 1
    ring
  simpa only [heq, mul_assoc] using H
end BCC.Mobius
end

end
namespace MuAnalytic749
open Complex Set Metric ArcsMSCore
set_option maxHeartbeats 1500000 in
theorem wideBox (T : ℝ) : 
  ∃ δ0 : ℝ, 0 < δ0 ∧ δ0 ≤ 1 / 2 ∧ ∃ C0 : ℝ, ∀ s : ℂ, 1 - δ0 ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
    (s ≠ 1 → riemannZeta s ≠ 0) ∧ ‖invZ s‖ ≤ C0
 := by
  have hgc : Continuous (DirichletCharacter.LFunctionTrivChar₁ 1) :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).continuous
  have hKc : IsCompact ((fun τ : ℝ => (1 : ℂ) + (τ : ℂ) * I) '' Icc (-T) T) :=
    isCompact_Icc.image (by fun_prop)
  have hU : IsOpen {s : ℂ | DirichletCharacter.LFunctionTrivChar₁ 1 s ≠ 0} :=
    isOpen_ne_fun hgc continuous_const
  have hKU : (fun τ : ℝ => (1 : ℂ) + (τ : ℂ) * I) '' Icc (-T) T ⊆
      {s : ℂ | DirichletCharacter.LFunctionTrivChar₁ 1 s ≠ 0} := by
    rintro _ ⟨τ, -, rfl⟩
    apply g_ne_zero_of_one_le_re
    simp
  obtain ⟨δ, hδ, hδU⟩ := hKc.exists_cthickening_subset_open hU hKU
  have hδ0pos : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  have hδ0le : min δ (1 / 2) ≤ δ := min_le_left _ _
  have hδ0half : min δ (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hgbox : ∀ s : ℂ, 1 - min δ (1 / 2) ≤ s.re → |s.im| ≤ T →
      DirichletCharacter.LFunctionTrivChar₁ 1 s ≠ 0 := by
    intro s h1 h2
    by_cases hre : 1 ≤ s.re
    · exact g_ne_zero_of_one_le_re hre
    · push_neg at hre
      have hmem : (1 : ℂ) + (s.im : ℂ) * I ∈
          (fun τ : ℝ => (1 : ℂ) + (τ : ℂ) * I) '' Icc (-T) T := ⟨s.im, abs_le.mp h2, rfl⟩
      have hdist : dist s ((1 : ℂ) + (s.im : ℂ) * I) ≤ δ := by
        have e : s - ((1 : ℂ) + (s.im : ℂ) * I) = ((s.re - 1 : ℝ) : ℂ) := by
          apply Complex.ext <;> simp
        rw [Complex.dist_eq, e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        linarith
      exact hδU (Metric.mem_cthickening_of_dist_le _ _ _ _ hmem hdist)
  have hBc : IsCompact ((fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) ''
      (Icc (1 - min δ (1 / 2)) 2 ×ˢ Icc (-T) T)) :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hBg : ∀ s ∈ (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) ''
      (Icc (1 - min δ (1 / 2)) 2 ×ˢ Icc (-T) T),
      DirichletCharacter.LFunctionTrivChar₁ 1 s ≠ 0 := by
    rintro _ ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, rfl⟩
    apply hgbox
    · simpa using hx1
    · simpa using abs_le.mpr ⟨hy1, hy2⟩
  have hcont : ContinuousOn (fun s : ℂ => (s - 1) / DirichletCharacter.LFunctionTrivChar₁ 1 s)
      ((fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) ''
        (Icc (1 - min δ (1 / 2)) 2 ×ˢ Icc (-T) T)) :=
    ContinuousOn.div (by fun_prop) hgc.continuousOn hBg
  obtain ⟨C0, hC0⟩ := hBc.exists_bound_of_continuousOn hcont
  refine ⟨min δ (1 / 2), hδ0pos, hδ0half, C0, fun s h1 h2 h3 => ⟨fun hs1 hz => ?_, ?_⟩⟩
  · have := hgbox s h1 h3
    rw [g_eq hs1, hz, mul_zero] at this
    exact this rfl
  · have hsB : s ∈ (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) ''
        (Icc (1 - min δ (1 / 2)) 2 ×ˢ Icc (-T) T) :=
      ⟨(s.re, s.im), ⟨⟨h1, h2⟩, abs_le.mp h3⟩, Complex.re_add_im s⟩
    rw [invZ_eq]
    exact hC0 s hsB
end MuAnalytic749
/- 基于 OpenAI 的 Ordinary two-point correlations of multiplicative functions
   (openai/math, 0364b3e06d1c3b91010358658966a9ae79491f15, Apache 2.0)
   及其所用的 PrimeNumberTheoremAnd、StrongPNT 中的引理，经裁剪和适配。 -/
namespace OAI
namespace TwoPointCorrelations
open Complex ArithmeticFunction
open scoped BigOperators Classical ArithmeticFunction.Moebius
variable {q : ℕ} [NeZero q]
omit [NeZero q] in
lemma mrtCharacter_twisted_moebius_norm (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖χ (n : ZMod q) * ((μ n : ℤ) : ℂ)‖ ≤ 1 := by
  rw [norm_mul]
  have hμ : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (show |μ n| ≤ 1 from abs_moebius_le_one)
  exact (mul_le_mul (χ.norm_le_one _) hμ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
end TwoPointCorrelations
end OAI
namespace Erdos970
lemma real_part_of_diff (M : ℝ) (w : ℂ) : (2 * M - w).re = 2 * M - w.re := by
  simp [Complex.sub_re]
lemma real_part_of_diffz (M : ℝ) (f_z : ℂ) : (2 * M - f_z).re = 2 * M - f_z.re := real_part_of_diff M f_z
lemma inequality_reversal (x M : ℝ) (hxM : x ≤ M) : 2 * M - x ≥ M := by linarith
lemma real_part_lower_bound (w : ℂ) (M : ℝ) (_hM : M > 0) (h : w.re ≤ M) : 2 * M - w.re ≥ M := by apply inequality_reversal w.re M h
lemma real_part_lower_bound3 (w : ℂ) (M : ℝ) (hM : M > 0) (h : w.re ≤ M) : (2 * M - w).re > 0 := by
  rw [real_part_of_diffz]
  apply lt_of_le_of_lt'
  apply real_part_lower_bound
  exact hM
  exact h
  exact hM
lemma nonzero_if_real_part_positive (w : ℂ) (hw_re_pos : w.re > 0) : w ≠ 0 := by
  by_contra h
  rw [h] at hw_re_pos
  exact lt_irrefl 0 hw_re_pos
lemma lem_real_part_lower_bound4 (w : ℂ) (M : ℝ) (hM : M > 0) (h : w.re ≤ M) : (2 * M - w) ≠ 0 := by
  apply nonzero_if_real_part_positive
  exact real_part_lower_bound3 w M hM h
lemma lem_abspos (z : ℂ) : z ≠ 0 → norm z > 0 := by
  intro h_ne_zero
  apply Real.sqrt_pos.mpr
  exact Complex.normSq_pos.mpr h_ne_zero
lemma lem_real_part_lower_bound5 (w : ℂ) (M : ℝ) (hM : M > 0) (h : w.re ≤ M) : norm (2 * M - w) > 0 := by
  apply lem_abspos
  exact lem_real_part_lower_bound4 w M hM h
lemma lem_wReIm (w : ℂ) : w = w.re + Complex.I * w.im := by
  apply Complex.ext
  simp
  simp
lemma lem_modulus_sq_ReImw (M : ℝ) (w : ℂ) : norm (2 * M - w) ^ 2 - norm w ^ 2 = 4 * M * (M - w.re) := by
  simp_rw [Complex.sq_norm]
  simp_rw [Complex.normSq_apply]
  simp [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring
lemma lem_modulus_sq_identity (M : ℝ) (w : ℂ) : norm (2 * M - w) ^ 2 - norm w ^ 2 = 4 * M * (M - w.re) := lem_modulus_sq_ReImw M w
lemma lem_nonnegative_product (M x : ℝ) (hM : M > 0) (hxM : x ≤ M) : 4 * M * (M - x) ≥ 0 := by
  have h_four_M_nonneg : 4 * M ≥ 0 := by linarith [hM]
  have h_diff_nonneg : M - x ≥ 0 := by linarith [hxM]
  apply mul_nonneg h_four_M_nonneg h_diff_nonneg
lemma lem_nonnegative_product2 (M : ℝ) (w : ℂ) (hM : M > 0) (hw_re_le_M : w.re ≤ M) : 4 * M * (M - w.re) ≥ 0 := by
  apply lem_nonnegative_product
  exact hM
  exact hw_re_le_M
lemma lem_nonnegative_product3 (M : ℝ) (w : ℂ) (hM : M > 0) (hw_re_le_M : w.re ≤ M) : norm (2 * M - w) ^ 2 - norm w ^ 2 ≥ 0 := by
  rw [lem_modulus_sq_identity]
  apply lem_nonnegative_product2
  exact hM
  exact hw_re_le_M
lemma lem_nonnegative_product4 (M : ℝ) (w : ℂ) (hM : M > 0) (hw_re_le_M : w.re ≤ M) : norm (2 * M - w) ^ 2 ≥ norm w ^ 2 := by
  have h := lem_nonnegative_product3 M w hM hw_re_le_M
  linarith
lemma lem_nonnegative_product5 (M : ℝ) (w : ℂ) (hM : M > 0) (hw_re_le_M : w.re ≤ M) : norm (2 * M - w) ≥ norm w := by
  have h_sq_ge : ‖2 * M - w‖ ^ 2 ≥ ‖w‖ ^ 2 := by
    apply lem_nonnegative_product4 M w hM hw_re_le_M
  rw [ge_iff_le] at h_sq_ge                                                
  apply (sq_le_sq₀ (norm_nonneg w) (norm_nonneg (2 * M - w))).mp
  exact h_sq_ge
lemma lem_nonnegative_product6 (M : ℝ) (w : ℂ) (hM : M > 0) (hw_re_le_M : w.re ≤ M) : norm w ≤ norm (2 * M - w) := by apply lem_nonnegative_product5 M w hM hw_re_le_M
lemma lem_ineqmultr (a b c : ℝ) (hc : c > 0) (_ha : 0 ≤ a) (hab : a ≤ b) : a / c ≤ b / c := by
  apply div_le_div_of_nonneg_right
  exact hab
  linarith [hc]
lemma lem_ineqmultrbb (a b : ℝ) (hb : b > 0) (ha : 0 ≤ a) (hab : a ≤ b) : a / b ≤ 1 := by
  have h := lem_ineqmultr a b b hb ha hab
  rw [div_self (ne_of_gt hb)] at h
  exact h
lemma lem_nonnegative_product7 (M : ℝ) (w : ℂ) (_hM : M > 0) (h_abs_diff_pos : norm (2 * M - w) > 0) (h_abs_le_abs_diff : norm w ≤ norm (2 * M - w)) : norm w / norm (2 * M - w) ≤ 1 := by
  have h_abs_w_nonneg : 0 ≤ ‖w‖ := norm_nonneg w
  apply lem_ineqmultrbb
  exact h_abs_diff_pos
  exact h_abs_w_nonneg
  exact h_abs_le_abs_diff
lemma lem_nonnegative_product8 (M : ℝ) (w : ℂ) (hM : M > 0) (hw_re_le_M : w.re ≤ M) (h_abs_le_abs_diff : norm w ≤
norm (2 * M - w)) : norm w / norm (2 * M - w) ≤ 1 := by
  apply lem_nonnegative_product7 M w
  exact hM
  apply lem_real_part_lower_bound5 w M hM hw_re_le_M
  exact h_abs_le_abs_diff
lemma lem_nonnegative_product9 (M : ℝ) (w : ℂ) (hM : M > 0) (hw_re_le_M : w.re ≤ M) : norm w / norm (2 * M - w) ≤ 1 := by
  apply lem_nonnegative_product8
  exact hM
  exact hw_re_le_M
  apply lem_nonnegative_product6
  exact hM
  exact hw_re_le_M
lemma lem_triangle_ineq (N G : ℂ) : norm (N + G) ≤ norm N + norm G := by
  exact norm_add_le N G
lemma lem_triangleineqminus (N F : ℂ) : norm (N - F) ≤ norm N + norm F := by
  rw [sub_eq_add_neg]
  calc
    ‖N + (-F)‖ ≤ ‖N‖ + ‖-F‖ := by apply lem_triangle_ineq
    _ = ‖N‖ + ‖F‖ := by rw [norm_neg]
lemma lem_rtriangle (r : ℝ) (N F : ℂ) (hr : r > 0) : r * norm (N - F) ≤ r * (norm N + norm F) := by
  apply mul_le_mul_of_nonneg_left
  apply lem_triangleineqminus
  linarith
lemma rtriangle2 (r : ℝ) (N F : ℂ) (hr : r > 0) : r * norm (N - F) ≤ r * norm N + r * norm F := by
  have h := lem_rtriangle r N F hr
  linarith [h]
lemma lem_rtriangle3 (r R : ℝ) (N F : ℂ) (hr : r > 0) (_hR : r < R) (h : R * norm F ≤ r * norm (N - F)) : R * norm F ≤ r * norm N + r * norm F := by
  calc
    R * norm F ≤ r * norm (N - F) := by exact h
    _ ≤ r * norm N + r * norm F := by apply rtriangle2 r N F hr
lemma lem_rtriangle4 (r R : ℝ) (N F : ℂ) (hr : 0 < r) (hR : r < R) (h_hyp : R * norm F ≤ r * norm (N - F)) : (R - r) * norm F ≤ r * norm N := by
  have h_result_from_lem3 : R * norm F ≤ r * norm N + r * norm F := by
    apply lem_rtriangle3 r R N F hr hR h_hyp
  linarith [h_result_from_lem3]
lemma lem_rtriangle5 (r R M : ℝ) (F : ℂ) (hr : 0 < r) (hrR : r < R) (hM : M > 0)
    (h_hyp : R * norm F ≤ r * norm (2 * M - F)) :
(R - r) * norm F ≤ 2 * M * r := by
  have h1 : (R - r) * norm F ≤ r * norm (2 * M : ℂ) :=
    lem_rtriangle4 r R (2 * M : ℂ) F hr hrR h_hyp
  have h2 : norm (2 * M : ℂ) = 2 * M := by
    have h_pos : (2 * M : ℝ) > 0 := by linarith [hM]
    convert! Complex.norm_of_nonneg (le_of_lt h_pos) using 1
    norm_cast
  rw [h2] at h1
  rw [mul_comm r (2 * M)] at h1
  exact h1
lemma lem_RrFpos (r R : ℝ) (F : ℂ) (_hr : 0 < r) (hrR : r < R) : (R - r) * norm F ≥ 0 := by
  have h_R_minus_r_nonneg : R - r ≥ 0 := by linarith [hrR]
  have h_abs_F_nonneg : 0 ≤ norm F := by apply norm_nonneg
  apply mul_nonneg h_R_minus_r_nonneg h_abs_F_nonneg
lemma lem_rtriangle6 (r R M : ℝ) (F : ℂ) (hr : 0 < r) (hrR : r < R) (_hM : M > 0)
    (h_hyp : (R - r) * norm F ≤ 2 * M * r) :
norm F ≤ (2 * M * r) / (R - r) := by
  have h_R_minus_r_pos : R - r > 0 := by linarith [hrR]
  have h_numerator_nonneg : 0 ≤ (R - r) * ‖F‖ := by apply lem_RrFpos r R F hr hrR
  have h_ineq_with_denominators : ( (R - r) * ‖F‖ ) / (R - r) ≤ (2 * M * r) / (R - r) := by
    apply lem_ineqmultr
    exact h_R_minus_r_pos          
    exact h_numerator_nonneg          
    exact h_hyp          
  rw [mul_div_cancel_left₀ (‖F‖) (ne_of_gt h_R_minus_r_pos)] at h_ineq_with_denominators
  exact h_ineq_with_denominators
lemma lem_rtriangle7 (r R M : ℝ) (F : ℂ)
    (hr : 0 < r) (hrR : r < R) (hM : M > 0)
    (h_hyp : R * norm F ≤ r * norm (2 * M - F)) :
norm F ≤ (2 * M * r) / (R - r) := by
  have h_step1 := lem_rtriangle5 r R M F hr hrR hM h_hyp
  apply lem_rtriangle6 r R M F hr hrR hM h_step1
def ballDR (R : ℝ) : Set ℂ := Metric.ball (0 : ℂ) R
theorem analyticWithinAt_to_analyticAt_aux {f : ℂ → ℂ} {S : Set ℂ} {z : ℂ} (_hS : S ∈ nhds z)
  (p : FormalMultilinearSeries ℂ ℂ ℂ) (r : ENNReal) (_h_conv_on_inter : r ≤ p.radius) (_hr_pos : 0 < r)
  (hasSumt : ∀ {y : ℂ}, z + y ∈ insert z S → y ∈ Metric.eball 0 r → HasSum (fun n => (p n) fun _x => y) (f (z + y)))
  (ε : ℝ) (hε_pos : ε > 0) (h_ball_subset_S : Metric.ball z ε ⊆ S) :
  let r' := min r (ENNReal.ofReal ε);
  ∀ {y : ℂ}, y ∈ Metric.eball 0 r' → HasSum (fun n => (p n) fun _x => y) (f (z + y)) := by
  intro r' y hy
  apply hasSumt
  ·                            
    right                                              
    apply h_ball_subset_S
    rw [Metric.mem_ball]
    simp
    have : y ∈ Metric.eball 0 (ENNReal.ofReal ε) := by
      apply Metric.eball_subset_eball (min_le_right r (ENNReal.ofReal ε)) hy
    have ε_nn : ENNReal.ofReal ε = ↑(ε.toNNReal) := by
      simp [ENNReal.ofReal]
    rw [ε_nn] at this
    rw [@Metric.eball_coe] at this
    simpa [Metric.mem_ball, dist_self_add_right, Real.toNNReal_of_nonneg hε_pos.le]
  ·                              
    exact Metric.eball_subset_eball (min_le_left r (ENNReal.ofReal ε)) hy
theorem analyticWithinAt_to_analyticAt {f : ℂ → ℂ} {S : Set ℂ} {z : ℂ}
    (hS : S ∈ nhds z) (h : AnalyticWithinAt ℂ f S z) : AnalyticAt ℂ f z := by
  rcases h with ⟨p, hp⟩
  use p
  rcases hp with ⟨r, h_conv_on_inter, hr_pos⟩
  rcases Metric.mem_nhds_iff.mp hS with ⟨ε, hε_pos, h_ball_subset_S⟩
  let r' := min r (ENNReal.ofReal ε)
  use r'
  constructor
  · exact inf_le_of_left_le h_conv_on_inter
  ·
    exact lt_min hr_pos (ENNReal.ofReal_pos.mpr hε_pos)
  rename_i hasSumt
  exact analyticWithinAt_to_analyticAt_aux hS p r h_conv_on_inter hr_pos hasSumt ε hε_pos h_ball_subset_S
lemma lem_1zanalDR (R : ℝ) (_hR_pos : 0 < R) :
    AnalyticOn ℂ (fun z ↦ z⁻¹) {z : ℂ | norm z ≤ R ∧ z ≠ 0} := by
  apply AnalyticOn.mono (analyticOn_inv)
  intro z hz
  exact hz.2
lemma lem_analprod {T : Set ℂ} {f1 f2 : ℂ → ℂ} (hf1 : AnalyticOn ℂ f1 T) (hf2 : AnalyticOn ℂ f2 T) :
    AnalyticOn ℂ (f1 * f2) T := by
  exact hf1.mul hf2
lemma lem_fzzTanal {R : ℝ} (hR_pos : 0 < R) (f : ℂ → ℂ)
    (hf : AnalyticOn ℂ f (Metric.closedBall 0 R)) :
    AnalyticOn ℂ (fun z ↦ f z / z) {z : ℂ | norm z ≤ R ∧ z ≠ 0} := by
  rw [show (fun z ↦ f z / z) = (fun z ↦ f z) * (fun z ↦ z⁻¹) by ext; simp [div_eq_mul_inv]]
  let T := {z : ℂ | norm z ≤ R ∧ z ≠ 0}
  have hf_on_T : AnalyticOn ℂ f T := hf.mono (?_)
  have h_inv_on_T : AnalyticOn ℂ (fun z ↦ z⁻¹) T := lem_1zanalDR R hR_pos
  exact lem_analprod hf_on_T h_inv_on_T
  intro z hz
  have hT : T = {z | norm z ≤ R ∧ z ≠ 0} := rfl
  rw [hT] at hz
  simp only [Set.mem_ofPred_eq] at hz
  simp only [Metric.mem_closedBall]
  simp only [dist_zero_right]
  exact hz.1
lemma lem_AnalOntoWithin {V : Set ℂ} {h : ℂ → ℂ} (hh : AnalyticOn ℂ h V) (z : ℂ) (hz : z ∈ V) :
    AnalyticWithinAt ℂ h V z := by
  exact hh z hz
lemma lem_DR0T {R : ℝ} (hR : 0 < R) :
    Metric.closedBall 0 R = {0} ∪ {z : ℂ | norm z ≤ R ∧ z ≠ 0} := by
  ext z
  simp [Metric.closedBall, dist_zero_right]
  by_cases hz : z = 0
  · simp [hz, hR.le]
  · simp [hz]
lemma lem_analWWWithin {R : ℝ} (hR_pos : 0 < R) (h : ℂ → ℂ) :
    (AnalyticWithinAt ℂ h (Metric.closedBall 0 R) 0) →
    (∀ z ∈ {z : ℂ | norm z ≤ R ∧ z ≠ 0}, AnalyticWithinAt ℂ h (Metric.closedBall 0 R) z) →
    (∀ z ∈ Metric.closedBall 0 R, AnalyticWithinAt ℂ h (Metric.closedBall 0 R) z) := by
  intro h0 hT z hz
  rw [lem_DR0T hR_pos] at hz
  cases' hz with hz hz
  · simp at hz
    rw [hz]
    exact h0
  · exact hT z hz
lemma lem_analWWithinAtOn (R : ℝ) (hR_pos : 0 < R) (h : ℂ → ℂ)
    (h_at_0 : AnalyticWithinAt ℂ h (Metric.closedBall 0 R) 0)
    (h_at_T : ∀ z ∈ {z : ℂ | norm z ≤ R ∧ z ≠ 0}, AnalyticWithinAt ℂ h (Metric.closedBall 0 R) z) :
    AnalyticOn ℂ h (Metric.closedBall 0 R) := by
  exact lem_analWWWithin hR_pos h h_at_0 h_at_T
lemma lem_AnalAttoWithin {h : ℂ → ℂ} {s : Set ℂ} (hh : AnalyticAt ℂ h 0) :
    AnalyticWithinAt ℂ h s 0 := by
  exact hh.analyticWithinAt
lemma analyticWithinAt_punctured_to_closedBall {R : ℝ} (_hR : 0 < R) {h : ℂ → ℂ} {z : ℂ} (hz : z ∈ {w : ℂ | norm w ≤ R ∧ w ≠ 0}) (h_within : AnalyticWithinAt ℂ h {w : ℂ | norm w ≤ R ∧ w ≠ 0} z) : AnalyticWithinAt ℂ h (Metric.closedBall 0 R) z := by
  apply AnalyticWithinAt.mono_of_mem_nhdsWithin h_within
  have hz_ne_zero : z ≠ 0 := hz.2
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  use Metric.ball z (‖z‖ / 2)
  constructor
  ·                                      
    exact Metric.ball_mem_nhds z (half_pos (norm_pos_iff.mpr hz_ne_zero))
  ·                                                                                       
    intro w hw
    constructor
    ·                   
      have w_in_closedball : w ∈ Metric.closedBall 0 R := hw.2
      simp only [Metric.mem_closedBall, dist_zero_right] at w_in_closedball
      simp [w_in_closedball]
    ·              
      intro hw_eq_zero
      have w_in_ball : w ∈ Metric.ball z (‖z‖ / 2) := hw.1
      rw [hw_eq_zero] at w_in_ball
      simp only [Metric.mem_ball] at w_in_ball
      rw [dist_comm] at w_in_ball
      simp at w_in_ball
      have pos_norm : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne_zero
      linarith [pos_norm]
lemma lem_analAtOnOn {R : ℝ} (hR_pos : 0 < R) (h : ℂ → ℂ) :
    AnalyticAt ℂ h 0 →
    AnalyticOn ℂ h {z : ℂ | norm z ≤ R ∧ z ≠ 0} →
    AnalyticOn ℂ h (Metric.closedBall 0 R) := by
  intro h_at_0 h_on_punctured
  apply lem_analWWithinAtOn R hR_pos h
  · exact lem_AnalAttoWithin h_at_0
  · intro z hz
    have h_within_punctured : AnalyticWithinAt ℂ h {w : ℂ | norm w ≤ R ∧ w ≠ 0} z :=
      lem_AnalOntoWithin h_on_punctured z hz
    exact analyticWithinAt_punctured_to_closedBall hR_pos hz h_within_punctured
lemma lem_orderne0 (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0) :
    analyticOrderAt f 0 ≠ 0 := by exact (AnalyticAt.analyticOrderAt_ne_zero hf).mpr hf0
lemma lem_ordernetop (f : ℂ → ℂ) (_hf : AnalyticAt ℂ f 0) (hf_ne_zero : ¬(∀ᶠ z in nhds 0, f z = 0)) :
    analyticOrderAt f 0 ≠ ⊤ := by
  intro h
  rw [analyticOrderAt_eq_top] at h
  exact hf_ne_zero h
lemma lem_ordernatcast (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (n : ℕ) (hn : analyticOrderAt f 0 = n) :
    ∃ (g : ℂ → ℂ), AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧ ∀ᶠ (z : ℂ) in nhds 0, f z = z ^ n * g z := by
  rw [AnalyticAt.analyticOrderAt_eq_natCast] at hn
  · convert! hn
    aesop
  · exact hf
lemma lem_ordernatcast1 (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (n : ℕ) (hn : analyticOrderAt f 0 = n) (hn_ne_zero : n ≠ 0) :
    ∃ (h : ℂ → ℂ), AnalyticAt ℂ h 0 ∧ ∀ᶠ z in nhds 0, f z = z * h z := by
  rcases lem_ordernatcast f hf n hn with ⟨g, hg_analytic, _, hf_eq_g⟩
  use fun z ↦ z ^ (n - 1) * g z
  constructor
  ·                                                    
    exact (analyticAt_id.pow (n - 1)).mul hg_analytic
  ·                        
    filter_upwards [hf_eq_g] with z h_eq
    rw [h_eq]
    ring_nf
    rw [← pow_succ' z (n - 1), Nat.sub_add_cancel (Nat.pos_of_ne_zero hn_ne_zero)]
lemma lem_ordernatcast2_old (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0)
    (h_not_eventually_zero : ¬ (∀ᶠ z in nhds 0, f z = 0)) :
    ∃ (h : ℂ → ℂ), AnalyticAt ℂ h 0 ∧ ∀ᶠ z in nhds 0, f z = z * h z := by
  let n₀ := analyticOrderAt f 0
  have hn_ne_top : n₀ ≠ ⊤ := lem_ordernetop f hf h_not_eventually_zero
  lift n₀ to ℕ using hn_ne_top with n hn_eq
  have hn_ne_zero : n ≠ 0 := by
    intro hn_zero
    rw [hn_zero] at hn_eq
    have t := (lem_orderne0 f hf hf0)
    have : n₀ = analyticOrderAt f 0 := rfl
    rw [←this] at t
    exact t (id (Eq.symm hn_eq))
  exact lem_ordernatcast1 f hf n (by aesop) hn_ne_zero
lemma lem_ordernatcast2 {R : ℝ} (hR_pos : 0 < R) (f : ℂ → ℂ) (hf0 : f 0 = 0)
    (hf : AnalyticOn ℂ f (Metric.closedBall 0 R)) :
    AnalyticAt ℂ (fun z ↦ if z = 0 then (fderiv ℂ f 0) 1 else f z / z) 0 := by
  have hS : Metric.closedBall 0 R ∈ nhds (0 : ℂ) := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℂ) hR_pos) ?subset
    exact Metric.ball_subset_closedBall
  have hf_within : AnalyticWithinAt ℂ f (Metric.closedBall 0 R) 0 := hf 0 (by
    simp [Metric.mem_closedBall, hR_pos.le])
  have hf_at0 : AnalyticAt ℂ f 0 := analyticWithinAt_to_analyticAt hS hf_within
  let g : ℂ → ℂ := fun z ↦ if z = 0 then (fderiv ℂ f 0) 1 else f z / z
  by_cases hEZ : (∀ᶠ z in nhds (0 : ℂ), f z = 0)
  ·                                                                                          
    have hU : {z : ℂ | f z = 0} ∈ nhds (0 : ℂ) := by simpa only [Filter.Eventually] using hEZ
    have hf_eq_zero : f =ᶠ[nhds (0 : ℂ)] (fun _ : ℂ => 0) := by
      refine (Filter.eventuallyEq_iff_exists_mem).2 ?_
      exact ⟨{z | f z = 0}, hU, by intro z hz; simpa [Set.mem_ofPred_eq] using hz⟩
    have h_fderiv_zero : (fderiv ℂ f 0) = 0 := by
      simpa using (Filter.EventuallyEq.fderiv_eq hf_eq_zero)
    have h_g_zero_on_U : ∀ z ∈ {z : ℂ | f z = 0}, g z = 0 := by
      intro z hzU
      by_cases hz0 : z = 0
      ·                                  
        simp [g, hz0, h_fderiv_zero]
      ·                                  
        have : f z = 0 := by simpa [Set.mem_ofPred_eq] using hzU
        simp [g, hz0, this]
    have h_const0_within : AnalyticWithinAt ℂ (fun _ : ℂ => (0 : ℂ)) {z : ℂ | f z = 0} 0 :=
      analyticAt_const.analyticWithinAt
    have h_g_within : AnalyticWithinAt ℂ g {z : ℂ | f z = 0} 0 := by
      apply h_const0_within.congr
      intro z hz
      by_cases hz0 : z = 0
      ·        
        simp [g, hz0, h_fderiv_zero]
      ·             
        have : f z = 0 := by simpa [Set.mem_ofPred_eq] using hz
        simp [g, hz0, this]
      simp [g, h_fderiv_zero]
    exact analyticWithinAt_to_analyticAt hU h_g_within
  ·                                                                
    have h_notEZ : ¬ (∀ᶠ z in nhds (0 : ℂ), f z = 0) := hEZ
    rcases lem_ordernatcast2_old f hf_at0 hf0 h_notEZ with ⟨h0, h0_at0, hfac_ev⟩
    have hV : {z : ℂ | f z = z * h0 z} ∈ nhds (0 : ℂ) := by simpa only [Filter.Eventually] using hfac_ev
    have h_eq_nhds : f =ᶠ[nhds (0 : ℂ)] (fun z => z * h0 z) :=
      (Filter.eventuallyEq_iff_exists_mem).2 ⟨{z : ℂ | f z = z * h0 z}, hV, by
        intro z hz; simpa [Set.mem_ofPred_eq] using hz⟩
    have h_fderiv_prod : fderiv ℂ f 0 = fderiv ℂ (fun z => z * h0 z) 0 :=
      Filter.EventuallyEq.fderiv_eq h_eq_nhds
    have h_diff_id : DifferentiableAt ℂ (fun z : ℂ => z) 0 := differentiableAt_id
    have h_diff_h0 : DifferentiableAt ℂ h0 0 := h0_at0.differentiableAt
    have h_val0 : (fderiv ℂ f 0) 1 = h0 0 := by
      rw [h_fderiv_prod]
      rw [fderiv_fun_mul' h_diff_id h_diff_h0]
      simp only [add_apply, smul_apply]
      rw [fderiv_fun_id]
      simp only [ContinuousLinearMap.id_apply]
      simp only [zero_smul, zero_add]
      simp
    have h_geq_h0_on_V : ∀ z ∈ {z : ℂ | f z = z * h0 z}, g z = h0 z := by
      intro z hzU
      by_cases hz0 : z = 0
      ·        
        simpa [g, hz0] using h_val0
      ·                                    
        have : f z = z * h0 z := by simpa [Set.mem_ofPred_eq] using hzU
        simp only [g, if_neg hz0, this]
        exact mul_div_cancel_left₀ (h0 z) hz0
    have h0_within : AnalyticWithinAt ℂ h0 {z : ℂ | f z = z * h0 z} 0 := h0_at0.analyticWithinAt
    have hg_within : AnalyticWithinAt ℂ g {z : ℂ | f z = z * h0 z} 0 := by
      apply AnalyticWithinAt.congr h0_within
      intro z hz
      exact h_geq_h0_on_V z hz
      have h_0_in_V : (0 : ℂ) ∈ {z : ℂ | f z = z * h0 z} := by
        simp [hf0]
      exact h_geq_h0_on_V 0 h_0_in_V
    exact analyticWithinAt_to_analyticAt hV hg_within
lemma lem_ballDR (R : ℝ) (hR : R > 0) : closure (ballDR R) = Metric.closedBall (0 : ℂ) R := by
  unfold ballDR
  exact closure_ball 0 (ne_of_gt hR)
lemma lem_inDR (R : ℝ) (hR : R > 0) (w : ℂ) (hw : w ∈ closure (ballDR R)) : norm w ≤ R := by
  rw [lem_ballDR R hR] at hw
  rw [Metric.mem_closedBall] at hw
  rw [Complex.dist_eq] at hw
  simp at hw
  exact hw
lemma lem_notinDR (R : ℝ) (_hR : R > 0) (w : ℂ) (hw : w ∉ ballDR R) : norm w ≥ R := by
  unfold ballDR at hw
  rw [Metric.mem_ball] at hw
  push Not at hw
  rw [Complex.dist_eq] at hw
  simp at hw
  exact hw
lemma lem_legeR (R : ℝ) (_hR : R > 0) (w : ℂ) (hw1 : norm w ≤ R) (hw2 : norm w ≥ R) : norm w = R := by
  linarith
lemma lem_circleDR (R : ℝ) (hR : R > 0) (w : ℂ) (hw1 : w ∈ closure (ballDR R)) (hw2 : w ∉ ballDR R) : norm w = R := by
  have h1 : norm w ≤ R := lem_inDR R hR w hw1
  have h2 : norm w ≥ R := lem_notinDR R hR w hw2
  exact lem_legeR R hR w h1 h2
lemma lem_Rself (R : ℝ) (hR : R > 0) : |R| = R := by
  rw [abs_eq_self]
  linarith
lemma lem_Rself2 (R : ℝ) (hR : R > 0) : |R| ≤ R := by
  rw [lem_Rself R hR]
lemma lem_Rself3 (R : ℝ) (hR : R > 0) : (R : ℂ) ∈ closure (ballDR R) := by
  rw [lem_ballDR R hR]
  rw [Metric.mem_closedBall]
  simp
  exact lem_Rself2 R hR
lemma lem_DRcompact (R : ℝ) (hR : R > 0) : IsCompact (closure (ballDR R)) := by
  rw [lem_ballDR R hR]
  apply Metric.isCompact_of_isClosed_isBounded
  · exact Metric.isClosed_closedBall
  · exact Metric.isBounded_closedBall
lemma lem_ExtrValThm {K : Set ℂ} (hK : IsCompact K) (hK_nonempty : K.Nonempty) (g : K → ℂ) (hg : Continuous g) :
∃ v : K, ∀ z : K, norm (g z) ≤ norm (g v) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : Nonempty K := hK_nonempty.to_subtype
  let f : K → ℝ := fun z => norm (g z)
  have hf_cont : Continuous f := continuous_norm.comp hg
  obtain ⟨v, hv_mem, hv_max⟩ := IsCompact.exists_isMaxOn isCompact_univ Set.univ_nonempty hf_cont.continuousOn
  use v
  intro z
  exact hv_max (Set.mem_univ z)
lemma lem_ExtrValThmDR (R : ℝ) (hR : R > 0) (g : closure (ballDR R) → ℂ) (hg : Continuous g) :
∃ v : closure (ballDR R), ∀ z : closure (ballDR R), norm (g z) ≤ norm (g v) := by
  have hK_compact : IsCompact (closure (ballDR R)) := lem_DRcompact R hR
  have hK_nonempty : (closure (ballDR R)).Nonempty := by
    rw [lem_ballDR R hR]
    rw [Metric.nonempty_closedBall]
    linarith
  exact lem_ExtrValThm hK_compact hK_nonempty g hg
lemma lem_AnalCont {R : ℝ} (_hR : R > 0) (H : ℂ → ℂ) (h_analytic : AnalyticOn ℂ H (closure (ballDR R))) :
Continuous (H ∘ (Subtype.val : closure (ballDR R) → ℂ)) := by
  have h_cont_on : ContinuousOn H (closure (ballDR R)) := AnalyticOn.continuousOn h_analytic
  have h_val_cont : Continuous (Subtype.val : closure (ballDR R) → ℂ) := continuous_subtype_val
  exact ContinuousOn.comp_continuous h_cont_on h_val_cont (fun _ => Subtype.mem _)
lemma lem_ExtrValThmh {R : ℝ} (hR : R > 0) (h : ℂ → ℂ) (h_analytic : AnalyticOn ℂ h (closure (ballDR R))) :
∃ u : closure (ballDR R), ∀ z : closure (ballDR R), norm (h u) ≥ norm (h z) := by
  have hg_continuous : Continuous (h ∘ Subtype.val : closure (ballDR R) → ℂ) :=
    lem_AnalCont hR h h_analytic
  obtain ⟨v, hv⟩ := lem_ExtrValThmDR R hR (h ∘ Subtype.val) hg_continuous
  use v
  intro z
  have : norm ((h ∘ Subtype.val) z) ≤ norm ((h ∘ Subtype.val) v) := hv z
  simp [Function.comp] at this
  exact this
lemma lem_MaxModP (R : ℝ) (_hR : R > 0) (h : ℂ → ℂ) (h_analytic : AnalyticOn ℂ h (closure (ballDR R))) (w : ℂ) (hw_in_DR : w ∈ ballDR R) (hw_max : ∀ z ∈ ballDR R, norm (h z) ≤ norm (h w)) : ∀ z ∈ closure (ballDR R), norm (h z) = norm (h w) := by
  have h_preconnected : IsPreconnected (ballDR R) := by
    unfold ballDR
    apply Convex.isPreconnected
    exact convex_ball (0 : ℂ) R
  have h_open : IsOpen (ballDR R) := by
    unfold ballDR
    exact Metric.isOpen_ball
  have h_diff_cont : DiffContOnCl ℂ h (ballDR R) := by
    constructor
    ·                                   
      apply AnalyticOn.differentiableOn
      exact h_analytic.mono subset_closure
    ·                                         
      exact AnalyticOn.continuousOn h_analytic
  have h_max_on : IsMaxOn (norm ∘ h) (ballDR R) w := by
    intro z hz
    change ‖h z‖ ≤ ‖h w‖
    exact hw_max z hz
  have h_eq := Complex.norm_eqOn_closure_of_isPreconnected_of_isMaxOn h_preconnected h_open h_diff_cont hw_in_DR h_max_on
  intro z hz
  have norm_eq := h_eq hz
  simp only [Function.comp_apply, Function.const_apply] at norm_eq
  convert! norm_eq
lemma lem_MaxModR (R : ℝ) (hR : R > 0) (h : ℂ → ℂ) (h_analytic : AnalyticOn ℂ h (closure (ballDR R))) (w : ℂ) (hw_in_DR : w ∈ ballDR R) (hw_max : ∀ z ∈ ballDR R, norm (h z) ≤ norm (h w)) : norm (h R) = norm (h w) := by
  have h_const : ∀ z ∈ closure (ballDR R), norm (h z) = norm (h w) :=
    lem_MaxModP R hR h h_analytic w hw_in_DR hw_max
  have hR_in_closure : (R : ℂ) ∈ closure (ballDR R) := lem_Rself3 R hR
  exact h_const (R : ℂ) hR_in_closure
lemma lem_MaxModRR (R : ℝ) (hR : R > 0) (h : ℂ → ℂ) (h_analytic : AnalyticOn ℂ h (closure (ballDR R)))
  (w : ℂ) (hw_in_DR : w ∈ ballDR R) (hw_max : ∀ z ∈ ballDR R, norm (h z) ≤ norm (h w)) :
∀ z ∈ closure (ballDR R), norm (h R) ≥ norm (h z) := by
  intro z hz
  have h1 := lem_MaxModP R hR h h_analytic w hw_in_DR hw_max z hz
  have h2 := lem_MaxModR R hR h h_analytic w hw_in_DR hw_max
  rw [h2, h1]
theorem lem_MaxModv2 (R : ℝ) (hR : R > 0) (h : ℂ → ℂ) (h_analytic : AnalyticOn ℂ h (closure (ballDR R))) :
∃ v : closure (ballDR R), norm (v : ℂ) = R ∧ ∀ z : closure (ballDR R), norm (h (v : ℂ)) ≥ norm (h (z : ℂ)) := by
  obtain ⟨u, hu⟩ := lem_ExtrValThmh hR h h_analytic
  if h_case : (u : ℂ) ∈ ballDR R then
    have hR_in_closure : (R : ℂ) ∈ closure (ballDR R) := lem_Rself3 R hR
    let v : closure (ballDR R) := ⟨R, hR_in_closure⟩
    use v
    constructor
    ·                
      have v_eq : (v : ℂ) = (R : ℂ) := rfl
      rw [v_eq]
      have : norm (R : ℂ) = abs R := by
        simp [Complex.norm_real]
      rw [this, lem_Rself R hR]
    ·                                                     
      intro z
      have hw_max : ∀ w ∈ ballDR R, norm (h w) ≤ norm (h (u : ℂ)) := by
        intro w hw
        have hw_closure : w ∈ closure (ballDR R) := subset_closure hw
        let w_sub : closure (ballDR R) := ⟨w, hw_closure⟩
        exact hu w_sub
      have h_result := lem_MaxModRR R hR h h_analytic (u : ℂ) h_case hw_max
      have v_eq : (v : ℂ) = (R : ℂ) := rfl
      rw [v_eq]
      exact h_result (z : ℂ) (Subtype.mem z)
  else
    use u
    constructor
    ·                                   
      exact lem_circleDR R hR (u : ℂ) (Subtype.mem u) h_case
    ·                                                                  
      exact hu
theorem lem_MaxModv3 (R : ℝ) (hR : R > 0) (h : ℂ → ℂ) (h_analytic : AnalyticOn ℂ h (closure (ballDR R))) :
∃ v : ℂ, norm v = R ∧ ∀ z : ℂ, z ∈ closure (ballDR R) → norm (h v) ≥ norm (h z) := by
  obtain ⟨v_sub, hv_abs, hv_max⟩ := lem_MaxModv2 R hR h h_analytic
  let v := (v_sub : ℂ)
  use v
  constructor
  ·                
    exact hv_abs
  ·                            
    intro z hz
    have hz_sub : z ∈ closure (ballDR R) := hz
    let z_sub : closure (ballDR R) := ⟨z, hz_sub⟩
    have := hv_max z_sub
    simp at this
    exact this
lemma lem_MaxModv4 (R B : ℝ) (hR : R > 0) (_hB : B ≥ 0)
  (h : ℂ → ℂ) (h_analytic : AnalyticOn ℂ h (closure (ballDR R)))
  (h_boundary_bound : ∀ z : ℂ, norm z = R → norm (h z) ≤ B) :
∃ v : ℂ, norm v = R ∧ (∀ w : ℂ, w ∈ closure (ballDR R) → norm (h v) ≥ norm (h w)) ∧ norm (h v) ≤ B := by
  obtain ⟨v, hv_abs, hv_max⟩ := lem_MaxModv3 R hR h h_analytic
  use v
  constructor
  ·           
    exact hv_abs
  constructor
  ·                                                  
    exact hv_max
  ·                                                  
    apply h_boundary_bound
    exact hv_abs
lemma lem_HardMMP (R B : ℝ) (hR : R > 0) (hB : B ≥ 0)
  (h : ℂ → ℂ) (h_analytic : AnalyticOn ℂ h (closure (ballDR R)))
  (h_boundary_bound : ∀ z : ℂ, norm z = R → norm (h z) ≤ B) :
∀ w : ℂ, w ∈ closure (ballDR R) → norm (h w) ≤ B := by
  intro w hw
  obtain ⟨v, hv_abs, hv_max, hv_bound⟩ := lem_MaxModv4 R B hR hB h h_analytic h_boundary_bound
  have h1 : norm (h w) ≤ norm (h v) := hv_max w hw
  have h2 : norm (h v) ≤ B := hv_bound
  linarith [h1, h2]
lemma lem_EasyMMP (R B : ℝ) (hR : R > 0) (_hB : B ≥ 0)
  (h : ℂ → ℂ) (_h_analytic : AnalyticOn ℂ h (closure (ballDR R)))
  (h_closure_bound : ∀ w : ℂ, w ∈ closure (ballDR R) → norm (h w) ≤ B) :
∀ z : ℂ, norm z = R → norm (h z) ≤ B := by
  intro z hz
  apply h_closure_bound z
  rw [lem_ballDR R hR]
  rw [Metric.mem_closedBall]
  rw [Complex.dist_eq]
  simp
  have : ‖z‖ = R := hz
  linarith
theorem lem_MMP (R B : ℝ) (hR : R > 0) (hB : B ≥ 0) (h : ℂ → ℂ) (h_analytic : AnalyticOn ℂ h (closure (ballDR R))) :
(∀ z : ℂ, z ∈ closure (ballDR R) → norm (h z) ≤ B) ↔ (∀ z : ℂ, norm z = R → norm (h z) ≤ B) := by
  constructor
  ·                                                     
    intro h_closure_bound
    exact lem_EasyMMP R B hR hB h h_analytic h_closure_bound
  ·                                                      
    intro h_boundary_bound
    exact lem_HardMMP R B hR hB h h_analytic h_boundary_bound
lemma lem_denominator_nonzero (R M : ℝ) (_hR : R > 0) (hM : M > 0)
  (f : ℂ → ℂ) (_h_analytic : AnalyticOn ℂ f (closure (ballDR R)))
  (h_re_bound : ∀ z : ℂ, z ∈ closure (ballDR R) → Complex.re (f z) ≤ M) :
∀ z : ℂ, z ∈ closure (ballDR R) → (2 * M - f z) ≠ 0 := by
  intro z hz
  apply lem_real_part_lower_bound4 (f z) M hM
  exact h_re_bound z hz
lemma lem_f_vs_2M_minus_f (R M : ℝ) (_hR : R > 0) (hM : M > 0)
  (f : ℂ → ℂ) (_h_analytic : AnalyticOn ℂ f (closure (ballDR R)))
  (h_re_bound : ∀ z : ℂ, z ∈ closure (ballDR R) → Complex.re (f z) ≤ M) :
∀ z : ℂ, z ∈ closure (ballDR R) → norm (f z) / norm (2 * M - f z) ≤ 1 := by
  intro z hz
  apply lem_nonnegative_product9 M (f z) hM
  exact h_re_bound z hz
lemma lem_removable_singularity (R : ℝ) (hR : R > 0) (f : ℂ → ℂ)
  (h_analytic : AnalyticOn ℂ f (closure (ballDR R))) (h_zero : f 0 = 0) :
AnalyticOn ℂ (fun z ↦ if z = 0 then (fderiv ℂ f 0) 1 else f z / z) (closure (ballDR R)) := by
  rw [lem_ballDR R hR] at h_analytic ⊢
  let g : ℂ → ℂ := fun z ↦ if z = 0 then (fderiv ℂ f 0) 1 else f z / z
  apply lem_analAtOnOn hR g
  ·                                
    exact lem_ordernatcast2 hR f h_zero h_analytic
  ·                                                         
    have f_on_closedball : AnalyticOn ℂ f (Metric.closedBall 0 R) := h_analytic
    have quotient_analytic : AnalyticOn ℂ (fun z ↦ f z / z) {z : ℂ | ‖z‖ ≤ R ∧ z ≠ 0} :=
      lem_fzzTanal hR f f_on_closedball
    apply AnalyticOn.congr quotient_analytic
    intro z hz
    simp [g, if_neg hz.2]
lemma lem_quotient_analytic {R : ℝ} (_hR : R > 0) (h1 h2 : ℂ → ℂ)
  (h_analytic1 : AnalyticOn ℂ h1 (closure (ballDR R)))
  (h_analytic2 : AnalyticOn ℂ h2 (closure (ballDR R)))
  (h_nonzero : ∀ z ∈ closure (ballDR R), h2 z ≠ 0) :
AnalyticOn ℂ (fun z ↦ h1 z / h2 z) (closure (ballDR R)) := by
  exact AnalyticOn.div h_analytic1 h_analytic2 h_nonzero
noncomputable def f_M (R M : ℝ) (_hR : R > 0) (_hM : M > 0)
    (f : ℂ → ℂ)
    (_h_analytic : AnalyticOn ℂ f (closure (ballDR R)))
    (_h_zero : f 0 = 0)
    (_h_re_bound : ∀ z : ℂ, z ∈ closure (ballDR R) → Complex.re (f z) ≤ M) :
ℂ → ℂ := fun z ↦ (if z = 0 then (fderiv ℂ f 0) 1 else f z / z) / (2 * M - f z)
lemma lem_g_analytic (R M : ℝ) (hR : R > 0) (hM : M > 0)
    (f : ℂ → ℂ)
    (h_analytic : AnalyticOn ℂ f (closure (ballDR R)))
    (h_zero : f 0 = 0)
    (h_re_bound : ∀ z : ℂ, z ∈ closure (ballDR R) → Complex.re (f z) ≤ M) :
AnalyticOn ℂ (f_M R M hR hM f h_analytic h_zero h_re_bound) (closure (ballDR R)) := by
  let h₁ : ℂ → ℂ := fun z ↦ if z = 0 then (fderiv ℂ f 0) 1 else f z / z
  let h₂ : ℂ → ℂ := fun z ↦ 2 * M - f z
  have h_eq : f_M R M hR hM f h_analytic h_zero h_re_bound = fun z ↦ h₁ z / h₂ z := by
    ext z
    unfold f_M h₁ h₂
    simp
  rw [h_eq]
  apply lem_quotient_analytic hR
  · exact lem_removable_singularity R hR f h_analytic h_zero
  · have h₂_analytic : AnalyticOn ℂ h₂ (closure (ballDR R)) := by
      unfold h₂
      apply AnalyticOn.sub
      · exact analyticOn_const
      · exact h_analytic
    exact h₂_analytic
  · intro z hz
    unfold h₂
    exact lem_denominator_nonzero R M hR hM f h_analytic h_re_bound z hz
lemma lem_absab (a b : ℂ) (_hb : b ≠ 0) : norm (a / b) = norm a / norm b := by
  exact IsAbsoluteValue.abv_div norm a b
lemma lem_g_on_boundaryz (R M : ℝ) (hR : R > 0) (hM : M > 0)
    (f : ℂ → ℂ)
    (h_analytic : AnalyticOn ℂ f (closure (ballDR R)))
    (h_zero : f 0 = 0)
    (h_re_bound : ∀ z : ℂ, z ∈ closure (ballDR R) → Complex.re (f z) ≤ M)
    (z : ℂ) (hz_in_closure : z ∈ closure (ballDR R)) (hz_nonzero : z ≠ 0) :
  norm (f_M R M hR hM f h_analytic h_zero h_re_bound z) =
norm (f z / z) / norm (2 * M - f z) := by
  unfold f_M
  simp only [if_neg hz_nonzero]
  have h_nonzero : (2 * M - f z) ≠ 0 := lem_denominator_nonzero R M hR hM f h_analytic h_re_bound z hz_in_closure
  exact lem_absab (f z / z) (2 * M - f z) h_nonzero
lemma lem_fzzR (R : ℝ) (hR : R > 0) (z w : ℂ) (hz : norm z = R) : norm (w / z) = norm w / R := by
  have hz_nonzero : z ≠ 0 := by
    intro h_eq
    rw [h_eq] at hz
    simp at hz
    linarith [hz, hR]
  rw [lem_absab w z hz_nonzero]
  rw [hz]
lemma lem_g_on_boundary (R M : ℝ) (hR : R > 0) (hM : M > 0)
    (f : ℂ → ℂ)
    (h_analytic : AnalyticOn ℂ f (closure (ballDR R)))
    (h_zero : f 0 = 0)
    (h_re_bound : ∀ z : ℂ, z ∈ closure (ballDR R) → Complex.re (f z) ≤ M)
    (z : ℂ) (hz_on_boundary : norm z = R) :
  norm (f_M R M hR hM f h_analytic h_zero h_re_bound z) =
(norm (f z) / R) / norm (2 * M - f z) := by
  have hz_nonzero : z ≠ 0 := by
    intro h_eq
    rw [h_eq] at hz_on_boundary
    simp at hz_on_boundary
    linarith [hz_on_boundary, hR]
  have hz_in_closure : z ∈ closure (ballDR R) := by
    rw [lem_ballDR R hR]
    rw [Metric.mem_closedBall]
    rw [Complex.dist_eq]
    simp
    convert! le_of_eq hz_on_boundary
  have h1 : norm (f_M R M hR hM f h_analytic h_zero h_re_bound z) =
    norm (f z / z) / norm (2 * M - f z) :=
    lem_g_on_boundaryz R M hR hM f h_analytic h_zero h_re_bound z hz_in_closure hz_nonzero
  have h2 : norm (f z / z) = norm (f z) / R :=
    lem_fzzR R hR z (f z) hz_on_boundary
  rw [h1, h2]
lemma lem_f_vs_2M_minus_fR (R M : ℝ) (hR : R > 0) (hM : M > 0)
    (f : ℂ → ℂ)
    (h_analytic : AnalyticOn ℂ f (closure (ballDR R)))
    (_h_zero : f 0 = 0)
    (h_re_bound : ∀ z : ℂ, z ∈ closure (ballDR R) → Complex.re (f z) ≤ M)
    (z : ℂ) (hz_in_closure : z ∈ closure (ballDR R)) :
(norm (f z) / R) / norm (2 * M - f z) ≤ 1 / R := by
  have h1 : norm (f z) / norm (2 * M - f z) ≤ 1 :=
    lem_f_vs_2M_minus_f R M hR hM f h_analytic h_re_bound z hz_in_closure
  rw [div_div]
  rw [mul_comm R]
  rw [← div_div]
  exact div_le_div_of_nonneg_right h1 (le_of_lt hR)
lemma lem_g_boundary_bound0 (R M : ℝ) (hR : R > 0) (hM : M > 0)
    (f : ℂ → ℂ)
    (h_analytic : AnalyticOn ℂ f (closure (ballDR R)))
    (h_zero : f 0 = 0)
    (h_re_bound : ∀ z : ℂ, z ∈ closure (ballDR R) → Complex.re (f z) ≤ M)
    (z : ℂ) (hz_on_boundary : norm z = R) :
norm (f_M R M hR hM f h_analytic h_zero h_re_bound z) ≤ 1 / R := by
  have hz_in_closure : z ∈ closure (ballDR R) := by
    rw [lem_ballDR R hR]
    rw [Metric.mem_closedBall]
    rw [Complex.dist_eq]
    simp
    convert! le_of_eq hz_on_boundary
  rw [lem_g_on_boundary R M hR hM f h_analytic h_zero h_re_bound z hz_on_boundary]
  exact lem_f_vs_2M_minus_fR R M hR hM f h_analytic h_zero h_re_bound z hz_in_closure
lemma lem_g_interior_bound (R M : ℝ) (hR : R > 0) (hM : M > 0)
    (f : ℂ → ℂ)
    (h_analytic : AnalyticOn ℂ f (closure (ballDR R)))
    (h_zero : f 0 = 0)
    (h_re_bound : ∀ z : ℂ, z ∈ closure (ballDR R) → Complex.re (f z) ≤ M) :
∀ z : ℂ, z ∈ closure (ballDR R) → norm (f_M R M hR hM f h_analytic h_zero h_re_bound z) ≤ 1 / R := by
  have hB : (1 / R : ℝ) ≥ 0 := div_nonneg zero_le_one (le_of_lt hR)
  have h_g_analytic : AnalyticOn ℂ (f_M R M hR hM f h_analytic h_zero h_re_bound) (closure (ballDR R)) :=
    lem_g_analytic R M hR hM f h_analytic h_zero h_re_bound
  apply (lem_MMP R (1 / R) hR hB (f_M R M hR hM f h_analytic h_zero h_re_bound) h_g_analytic).mpr
  intro z hz_boundary
  exact lem_g_boundary_bound0 R M hR hM f h_analytic h_zero h_re_bound z hz_boundary
lemma lem_g_at_r (R M : ℝ) (hR : R > 0) (hM : M > 0)
    (f : ℂ → ℂ)
    (h_analytic : AnalyticOn ℂ f (closure (ballDR R)))
    (h_zero : f 0 = 0)
    (h_re_bound : ∀ z : ℂ, z ∈ closure (ballDR R) → Complex.re (f z) ≤ M)
    (r : ℝ) (hr_pos : r > 0) (hr_lt_R : r < R)
    (z : ℂ) (hz_on_boundary : norm z = r) :
  norm (f_M R M hR hM f h_analytic h_zero h_re_bound z) =
(norm (f z) / r) / norm (2 * M - f z) := by
  have hz_nonzero : z ≠ 0 := by
    intro h_eq
    rw [h_eq] at hz_on_boundary
    simp at hz_on_boundary
    linarith [hz_on_boundary, hr_pos]
  have hz_in_closure : z ∈ closure (ballDR R) := by
    rw [lem_ballDR R hR]
    rw [Metric.mem_closedBall]
    rw [Complex.dist_eq]
    simp
    linarith [hz_on_boundary, hr_lt_R]
  have h1 : norm (f_M R M hR hM f h_analytic h_zero h_re_bound z) =
    norm (f z / z) / norm (2 * M - f z) :=
    lem_g_on_boundaryz R M hR hM f h_analytic h_zero h_re_bound z hz_in_closure hz_nonzero
  have h2 : norm (f z / z) = norm (f z) / r :=
    lem_fzzR r hr_pos z (f z) hz_on_boundary
  rw [h1, h2]
lemma lem_g_at_rR (R M : ℝ) (hR : R > 0) (hM : M > 0)
    (f : ℂ → ℂ)
    (h_analytic : AnalyticOn ℂ f (closure (ballDR R)))
    (h_zero : f 0 = 0)
    (h_re_bound : ∀ z : ℂ, z ∈ closure (ballDR R) → Complex.re (f z) ≤ M)
    (r : ℝ) (hr_pos : r > 0) (hr_lt_R : r < R)
    (z : ℂ) (hz_on_boundary : norm z = r) :
(norm (f z) / r) / norm (2 * M - f z) ≤ 1 / R := by
  have hz_in_closure : z ∈ closure (ballDR R) := by
    rw [lem_ballDR R hR]
    rw [Metric.mem_closedBall]
    rw [Complex.dist_eq]
    simp
    linarith [hz_on_boundary, hr_lt_R]
  have h_bound : norm (f_M R M hR hM f h_analytic h_zero h_re_bound z) ≤ 1 / R :=
    lem_g_interior_bound R M hR hM f h_analytic h_zero h_re_bound z hz_in_closure
  have h_eq : norm (f_M R M hR hM f h_analytic h_zero h_re_bound z) =
    (norm (f z) / r) / norm (2 * M - f z) :=
    lem_g_at_r R M hR hM f h_analytic h_zero h_re_bound r hr_pos hr_lt_R z hz_on_boundary
  rw [← h_eq]
  exact h_bound
lemma lem_fracs (a b r R : ℝ) (ha : a > 0) (hb : b > 0) (hr : r > 0) (hR : R > 0)
(h_le : (a / r) / b ≤ 1 / R) : R * a ≤ r * b := by
  have h1 : (a / r) / b = a / (r * b) := by
    field_simp
  rw [h1] at h_le
  have h_pos_rb : 0 < r * b := mul_pos hr hb
  rw [div_le_div_iff₀ h_pos_rb hR] at h_le
  simp only [one_mul] at h_le
  linarith
lemma lem_nonneg_product_with_real_abs (r M : ℝ) (hr : r > 0) (hM : M > 0) : 0 ≤ r * (2 * |M|) := by
  have h_abs_eq : |M| = M := abs_of_pos hM
  rw [h_abs_eq]
  have h_two_M_pos : (2 : ℝ) * M > 0 := by
    apply mul_pos
    norm_num
    exact hM
  apply mul_nonneg
  linarith [hr]
  linarith [h_two_M_pos]
lemma lem_f_bound_rearranged (R M : ℝ) (hR : R > 0) (hM : M > 0)
    (f : ℂ → ℂ)
    (h_analytic : AnalyticOn ℂ f (closure (ballDR R)))
    (h_zero : f 0 = 0)
    (h_re_bound : ∀ z : ℂ, z ∈ closure (ballDR R) → Complex.re (f z) ≤ M)
    (r : ℝ) (hr_pos : r > 0) (hr_lt_R : r < R)
    (z : ℂ) (hz_on_boundary : norm z = r) :
R * norm (f z) ≤ r * norm (2 * M - f z) := by
  have hz_in_closure : z ∈ closure (ballDR R) := by
    rw [lem_ballDR R hR]
    rw [Metric.mem_closedBall]
    rw [Complex.dist_eq]
    simp
    linarith [hz_on_boundary, hr_lt_R]
  have h_ineq : (norm (f z) / r) / norm (2 * M - f z) ≤ 1 / R :=
    lem_g_at_rR R M hR hM f h_analytic h_zero h_re_bound r hr_pos hr_lt_R z hz_on_boundary
  have h_denom_nonzero : (2 * M - f z) ≠ 0 :=
    lem_denominator_nonzero R M hR hM f h_analytic h_re_bound z hz_in_closure
  have h_denom_pos : norm (2 * M - f z) > 0 :=
    lem_abspos (2 * M - f z) h_denom_nonzero
  by_cases h_case : f z = 0
  ·                                                      
    rw [h_case]
    simp [mul_zero]
    exact lem_nonneg_product_with_real_abs r M hr_pos hM
  ·                                    
    have h_num_pos : norm (f z) > 0 :=
      lem_abspos (f z) h_case
    exact lem_fracs (norm (f z)) (norm (2 * M - f z)) r R
           h_num_pos h_denom_pos hr_pos hR h_ineq
lemma lem_final_bound_on_circle0 (R M : ℝ) (hR : R > 0) (hM : M > 0)
    (f : ℂ → ℂ) (h_analytic : AnalyticOn ℂ f (closure (ballDR R)))
    (h_zero : f 0 = 0)
    (h_re_bound : ∀ z : ℂ, z ∈ closure (ballDR R) → Complex.re (f z) ≤ M)
    (r : ℝ) (hr_pos : r > 0) (hr_lt_R : r < R)
    (z : ℂ) (hz_on_boundary : norm z = r) :
norm (f z) ≤ (2 * r / (R - r)) * M := by
  have h_ineq : R * norm (f z) ≤ r * norm (2 * M - f z) :=
    lem_f_bound_rearranged R M hR hM f h_analytic h_zero h_re_bound r hr_pos hr_lt_R z hz_on_boundary
  have h_bound : norm (f z) ≤ (2 * M * r) / (R - r) :=
    lem_rtriangle7 r R M (f z) hr_pos hr_lt_R hM h_ineq
  have h_rearrange : (2 * M * r) / (R - r) = (2 * r / (R - r)) * M := by
    field_simp
  rw [← h_rearrange]
  exact h_bound
lemma lem_final_bound_on_circle (R M : ℝ) (hR : R > 0) (hM : M > 0)
    (f : ℂ → ℂ) (h_analytic : AnalyticOn ℂ f (closure (ballDR R)))
    (h_zero : f 0 = 0)
    (h_re_bound : ∀ z : ℂ, z ∈ closure (ballDR R) → Complex.re (f z) ≤ M)
    (r : ℝ) (hr_pos : r > 0) (hr_lt_R : r < R)
    (z : ℂ) (hz_on_boundary : norm z = r) :
norm (f z) ≤ (2 * r / (R - r)) * M := by
  exact lem_final_bound_on_circle0 R M hR hM f h_analytic h_zero h_re_bound r hr_pos hr_lt_R z hz_on_boundary
lemma lem_BCI (R M : ℝ) (hR : R > 0) (hM : M > 0)
    (f : ℂ → ℂ)
    (h_analytic : AnalyticOn ℂ f (closure (ballDR R)))
    (h_zero : f 0 = 0)
    (h_re_bound : ∀ z : ℂ, z ∈ closure (ballDR R) → Complex.re (f z) ≤ M)
    (r : ℝ) (hr_pos : r > 0) (hr_lt_R : r < R)
    (z : ℂ) (hz_in_ball : norm z ≤ r) :
norm (f z) ≤ (2 * r / (R - r)) * M := by
  let B := (2 * r / (R - r)) * M
  have hB : B ≥ 0 := by
    unfold B
    apply mul_nonneg
    · apply div_nonneg
      · apply mul_nonneg
        · norm_num
        · linarith [hr_pos]
      · linarith [hr_lt_R]
    · linarith [hM]
  have h_analytic_r : AnalyticOn ℂ f (closure (ballDR r)) := by
    apply AnalyticOn.mono h_analytic
    apply closure_mono
    unfold ballDR
    exact Metric.ball_subset_ball (le_of_lt hr_lt_R)
  have hz_in_closure_r : z ∈ closure (ballDR r) := by
    rw [lem_ballDR r hr_pos]
    rw [Metric.mem_closedBall]
    rw [Complex.dist_eq]
    simp
    exact hz_in_ball
  have h_boundary : ∀ w : ℂ, norm w = r → norm (f w) ≤ B := by
    intro w hw_boundary
    exact lem_final_bound_on_circle R M hR hM f h_analytic h_zero h_re_bound r hr_pos hr_lt_R w hw_boundary
  have h_closure := (lem_MMP r B hr_pos hB f h_analytic_r).mpr h_boundary
  exact h_closure z hz_in_closure_r
theorem thm_BorelCaratheodoryI (R M : ℝ) (hR : R > 0) (hM : M > 0)
    (f : ℂ → ℂ)
    (h_analytic : AnalyticOn ℂ f (closure (ballDR R)))
    (h_zero : f 0 = 0)
    (h_re_bound : ∀ z : ℂ, z ∈ closure (ballDR R) → Complex.re (f z) ≤ M)
    (r : ℝ) (hr_pos : r > 0) (hr_lt_R : r < R) :
sSup ((norm ∘ f) '' (closure (ballDR r))) ≤ (2 * r / (R - r)) * M := by
  apply Real.sSup_le
  ·                                                                                                      
    intro x hx
    obtain ⟨z, hz_in_closure, hx_eq⟩ := hx
    rw [← hx_eq]
    have hz_bound : norm z ≤ r := by
      rw [lem_ballDR r hr_pos] at hz_in_closure
      rw [Metric.mem_closedBall] at hz_in_closure
      rw [Complex.dist_eq] at hz_in_closure
      simp at hz_in_closure
      exact hz_in_closure
    exact lem_BCI R M hR hM f h_analytic h_zero h_re_bound r hr_pos hr_lt_R z hz_bound
  ·                                       
    apply mul_nonneg
    · apply div_nonneg
      · apply mul_nonneg
        · norm_num
        · linarith [hr_pos]
      · linarith [hr_lt_R]
    · linarith [hM]
def I := Complex.I
lemma cauchy_formula_deriv {f : ℂ → ℂ} {R_analytic r_z r_int : ℝ}
    (hf_domain : ∃ U, IsOpen U ∧ Metric.closedBall 0 R_analytic ⊆ U ∧ DifferentiableOn ℂ f U)
    (_h_r_z_pos : 0 < r_z)
    (h_r_z_lt_r_int : r_z < r_int)
    (h_r_int_lt_R_analytic : r_int < R_analytic)
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 r_z) :
deriv f z = (1 / (2 * Real.pi * I)) • ∮ w in C(0, r_int), (w - z)⁻¹ ^ 2 • f w := by
  obtain ⟨U', hU'_open, h_subset, hf_diff_U'⟩ := hf_domain
  have hz_in_ball : z ∈ Metric.ball (0 : ℂ) r_int := by
    apply Metric.mem_ball.mpr
    have h1 : ‖z - 0‖ ≤ r_z := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hz
    simp only [sub_zero] at h1
    have h2 : ‖z‖ < r_int := lt_of_le_of_lt h1 h_r_z_lt_r_int
    rwa [dist_eq_norm, sub_zero]
  set U := Metric.ball (0 : ℂ) R_analytic
  have hc_subset : Metric.closedBall (0 : ℂ) r_int ⊆ U := by
    apply Metric.closedBall_subset_ball
    exact h_r_int_lt_R_analytic
  have hf_on_U : DifferentiableOn ℂ f U := by
    apply DifferentiableOn.mono hf_diff_U'
    calc U = Metric.ball 0 R_analytic := rfl
         _ ⊆ Metric.closedBall 0 R_analytic := Metric.ball_subset_closedBall
         _ ⊆ U' := h_subset
  have cauchy_eq := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
    Metric.isOpen_ball hc_subset hf_on_U hz_in_ball
  rw [← cauchy_eq]
  congr 2
  ·                                         
    simp only [one_div]
    rfl
  ·                                               
    ext w
    rw [← inv_pow]
lemma circleMap_zero_eq_exp (r : ℝ) (t : ℝ) : circleMap 0 r t = r * Complex.exp (I * t) := by
  rw [circleMap]
  simp only [zero_add]
  congr 2
  rw [mul_comm (t : ℂ) Complex.I]
  rfl
lemma deriv_ofReal_eq_one (t : ℝ) : deriv Complex.ofReal t = 1 := by
  have h : deriv Complex.ofReal t = Complex.ofReal 1 := by
    rw [show Complex.ofReal = ⇑Complex.ofRealCLM from rfl]
    exact ContinuousLinearMap.deriv Complex.ofRealCLM
  rw [h]
  simp only [Complex.ofReal_one]
lemma differentiableAt_ofReal (t : ℝ) : DifferentiableAt ℝ Complex.ofReal t := by
  rw [show Complex.ofReal = ⇑Complex.ofRealCLM from rfl]
  apply ContinuousLinearMap.differentiableAt
lemma lem_dw_dt_real {r_int : ℝ} (t : ℝ) :
deriv (fun (t' : ℝ) => r_int * Complex.exp (I * t')) t = I * r_int * Complex.exp (I * t) := by
  rw [deriv_const_mul]
  rw [deriv_cexp]
  rw [deriv_const_mul]
  rw [deriv_ofReal_eq_one]
  ring
  · exact differentiableAt_ofReal t
  · exact (differentiableAt_const I).mul (differentiableAt_ofReal t)
  · exact DifferentiableAt.cexp ((differentiableAt_const I).mul (differentiableAt_ofReal t))
lemma deriv_circleMap_zero (r : ℝ) (t : ℝ) : deriv (circleMap 0 r) t = I * r * Complex.exp (I * t) := by
  have h : circleMap 0 r = fun (t' : ℝ) => r * Complex.exp (I * t') := by
    ext t'
    exact circleMap_zero_eq_exp r t'
  rw [h]
  exact lem_dw_dt_real t
lemma lem_CIF_deriv_param {f : ℂ → ℂ} {R_analytic r_z r_int : ℝ}
    (hf_domain : ∃ U, IsOpen U ∧ Metric.closedBall 0 R_analytic ⊆ U ∧ DifferentiableOn ℂ f U)
    (h_r_z_pos : 0 < r_z)
    (h_r_z_lt_r_int : r_z < r_int)
    (h_r_int_lt_R_analytic : r_int < R_analytic)
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 r_z) :
    deriv f z = (1 / (2 * Real.pi * I)) * (∫ (t : ℝ) in Set.Icc 0 (2 * Real.pi),
(I * r_int * Complex.exp (I * t) * ((r_int * Complex.exp (I * t)) - z)⁻¹ ^ 2) * f (r_int * Complex.exp (I * t))) := by
  rw [cauchy_formula_deriv hf_domain h_r_z_pos h_r_z_lt_r_int h_r_int_lt_R_analytic hz]
  rw [circleIntegral_def_Icc]
  rw [smul_eq_mul]
  simp only [circleMap_zero_eq_exp, deriv_circleMap_zero]
  congr 2
  ext t
  simp only [smul_eq_mul]
  ring
lemma complex_coeff_I_cancel : (1 : ℂ) / (2 * Real.pi * I) * I = 1 / (2 * Real.pi) := by
  field_simp [I, Complex.I_ne_zero, Real.pi_pos.ne']
lemma factor_I_from_integrand (f : ℂ → ℂ) (r_int : ℝ) (z : ℂ) :
  ∫ (t : ℝ) in Set.Icc 0 (2 * Real.pi), I * ↑r_int * Complex.exp (I * ↑t) * (↑r_int * Complex.exp (I * ↑t) - z)⁻¹ ^ 2 * f (↑r_int * Complex.exp (I * ↑t)) =
  I * ∫ (t : ℝ) in Set.Icc 0 (2 * Real.pi), ↑r_int * Complex.exp (I * ↑t) * (↑r_int * Complex.exp (I * ↑t) - z)⁻¹ ^ 2 * f (↑r_int * Complex.exp (I * ↑t)) := by
  have h : ∫ (t : ℝ) in Set.Icc 0 (2 * Real.pi), I * ↑r_int * Complex.exp (I * ↑t) * (↑r_int * Complex.exp (I * ↑t) - z)⁻¹ ^ 2 * f (↑r_int * Complex.exp (I * ↑t)) =
           ∫ (t : ℝ) in Set.Icc 0 (2 * Real.pi), I • (↑r_int * Complex.exp (I * ↑t) * (↑r_int * Complex.exp (I * ↑t) - z)⁻¹ ^ 2 * f (↑r_int * Complex.exp (I * ↑t))) := by
    congr 1
    ext t
    rw [smul_eq_mul]
    ring
  rw [h]
  rw [MeasureTheory.integral_smul]
  rw [smul_eq_mul]
lemma integrand_transform_div (f : ℂ → ℂ) (r_int : ℝ) (z : ℂ) (t : ℝ) :
  ↑r_int * Complex.exp (I * ↑t) * (↑r_int * Complex.exp (I * ↑t) - z)⁻¹ ^ 2 * f (↑r_int * Complex.exp (I * ↑t)) =
  ↑r_int * Complex.exp (I * ↑t) * f (↑r_int * Complex.exp (I * ↑t)) / (↑r_int * Complex.exp (I * ↑t) - z) ^ 2 := by
  rw [inv_pow]
  rw [← div_eq_mul_inv]
  ring
lemma lem_CIF_deriv_simplified {f : ℂ → ℂ} {R_analytic r_z r_int : ℝ}
    (hf_domain : ∃ U, IsOpen U ∧ Metric.closedBall 0 R_analytic ⊆ U ∧ DifferentiableOn ℂ f U)
    (h_r_z_pos : 0 < r_z)
    (h_r_z_lt_r_int : r_z < r_int)
    (h_r_int_lt_R_analytic : r_int < R_analytic)
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 r_z) :
    deriv f z = (1 / (2 * Real.pi)) * (∫ (t : ℝ) in Set.Icc 0 (2 * Real.pi),
(r_int * Complex.exp (I * t) * f (r_int * Complex.exp (I * t))) / ((r_int * Complex.exp (I * t)) - z) ^ 2) := by
  rw [lem_CIF_deriv_param hf_domain h_r_z_pos h_r_z_lt_r_int h_r_int_lt_R_analytic hz]
  rw [factor_I_from_integrand f r_int z]
  rw [← mul_assoc, complex_coeff_I_cancel]
  congr 2
  funext t
  rw [integrand_transform_div f r_int z t]
lemma lem_modulus_of_f_prime0 {f : ℂ → ℂ} {R_analytic r_z r_int : ℝ}
    (hf_domain : ∃ U, IsOpen U ∧ Metric.closedBall 0 R_analytic ⊆ U ∧ DifferentiableOn ℂ f U)
    (h_r_z_pos : 0 < r_z)
    (h_r_z_lt_r_int : r_z < r_int)
    (h_r_int_lt_R_analytic : r_int < R_analytic)
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 r_z) :
    norm (deriv f z) = norm ((1 / (2 * Real.pi)) * (∫ (t : ℝ) in Set.Icc 0 (2 * Real.pi),
(r_int * Complex.exp (I * t) * f (r_int * Complex.exp (I * t))) / ((r_int * Complex.exp (I * t)) - z) ^ 2)) := by
  rw [lem_CIF_deriv_simplified hf_domain h_r_z_pos h_r_z_lt_r_int h_r_int_lt_R_analytic hz]
lemma one_div_two_pi_pos : (1 : ℝ) / (2 * Real.pi) > 0 := by
  have h_pi_pos : Real.pi > 0 := Real.pi_pos
  have h_2pi_pos : 2 * Real.pi > 0 := by
    apply mul_pos
    · norm_num
    · exact h_pi_pos
  apply div_pos
  · norm_num
  · exact h_2pi_pos
lemma abs_integral_le_integral_abs {a b : ℝ} {g : ℝ → ℂ} (_hab : a ≤ b) : norm (∫ (t : ℝ) in Set.Icc a b, g t) ≤ ∫ (t : ℝ) in Set.Icc a b, norm (g t) := by
  exact MeasureTheory.norm_integral_le_integral_norm g
lemma complex_abs_mul (a b : ℂ) : norm (a * b) = norm a * norm b :=
  Complex.norm_mul a b
lemma complex_abs_ofReal_nonneg (r : ℝ) (hr : r ≥ 0) : norm (↑r : ℂ) = r := by
  have h1 : norm (↑r * 1) = r * norm (1 : ℂ) := by simp; assumption
  simp only [mul_one] at h1
  have h2 : norm (1 : ℂ) = 1 := by simp
  rw [h2] at h1
  simp only [mul_one] at h1
  simp
  assumption
lemma abs_one_div_two_pi_complex : norm (1 / (2 * ↑Real.pi : ℂ)) = 1 / (2 * Real.pi) := by
  have h_eq : (1 / (2 * ↑Real.pi) : ℂ) = ↑(1 / (2 * Real.pi) : ℝ) := by
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [h_eq]
  have h_nonneg : (1 / (2 * Real.pi) : ℝ) ≥ 0 := by
    apply div_nonneg
    · norm_num
    · apply mul_nonneg
      · norm_num
      · exact le_of_lt Real.pi_pos
  exact complex_abs_ofReal_nonneg (1 / (2 * Real.pi)) h_nonneg
lemma lem_integral_modulus_inequality {r_int : ℝ} {z : ℂ} {f : ℂ → ℂ} :
norm ((1 / (2 * Real.pi)) * (∫ (t : ℝ) in Set.Icc 0 (2 * Real.pi), (r_int * Complex.exp (I * t) * f (r_int * Complex.exp (I * t))) / ((r_int * Complex.exp (I * t)) - z) ^ 2)) ≤ (1 / (2 * Real.pi)) * (∫ (t : ℝ) in Set.Icc 0 (2 * Real.pi), norm ((r_int * Complex.exp (I * t) * f (r_int * Complex.exp (I * t))) / ((r_int * Complex.exp (I * t)) - z) ^ 2)) := by
  rw [complex_abs_mul]
  rw [abs_one_div_two_pi_complex]
  apply mul_le_mul_of_nonneg_left
  ·                                                                  
    have h_2pi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by
      apply mul_nonneg
      · norm_num
      · exact le_of_lt Real.pi_pos
    exact abs_integral_le_integral_abs h_2pi_nonneg
  · exact le_of_lt one_div_two_pi_pos
lemma lem_modulus_of_f_prime {f : ℂ → ℂ} {R_analytic r_z r_int : ℝ}
    (hf_domain : ∃ U, IsOpen U ∧ Metric.closedBall 0 R_analytic ⊆ U ∧ DifferentiableOn ℂ f U)
    (h_r_z_pos : 0 < r_z)
    (h_r_z_lt_r_int : r_z < r_int)
    (h_r_int_lt_R_analytic : r_int < R_analytic)
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 r_z) :
    norm (deriv f z) ≤ (1 / (2 * Real.pi)) * (∫ (t : ℝ) in Set.Icc 0 (2 * Real.pi),
norm ((r_int * Complex.exp (I * t) * f (r_int * Complex.exp (I * t))) / ((r_int * Complex.exp (I * t)) - z) ^ 2)) := by
  rw [lem_modulus_of_f_prime0 hf_domain h_r_z_pos h_r_z_lt_r_int h_r_int_lt_R_analytic hz]
  exact lem_integral_modulus_inequality
lemma lem_modulus_of_integrand_product2 {f : ℂ → ℂ} {R_analytic r_z r_int : ℝ} (t : ℝ)
    (_hf_domain : ∃ U, IsOpen U ∧ Metric.closedBall 0 R_analytic ⊆ U ∧ DifferentiableOn ℂ f U)
    (_h_r_z_pos : 0 < r_z)
    (_h_r_z_lt_r_int : r_z < r_int)
    (_h_r_int_lt_R_analytic : r_int < R_analytic) :
    norm (f (r_int * Complex.exp (I * t)) * (r_int * Complex.exp (I * t))) =
norm (f (r_int * Complex.exp (I * t))) * norm (r_int * Complex.exp (I * t)) := by
  rw [norm_mul]
lemma lem_modeit (t : ℝ) : norm (Complex.exp (I * t)) = Real.exp (Complex.re (I * t)) := by
  exact Complex.norm_exp (I * t)
lemma lem_Reit0 (t : ℝ) : Complex.re (I * t) = 0 := by
  unfold I
  rw [Complex.mul_re]
  rw [Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring
lemma lem_e01 : Real.exp 0 = 1 := by
  exact Real.exp_zero
lemma lem_modulus_of_e_it_is_one (t : ℝ) : norm (Complex.exp (I * t)) = 1 := by
  rw [lem_modeit]
  rw [lem_Reit0]
  rw [lem_e01]
lemma lem_modulus_of_ae_it {a t : ℝ} (ha : 0 < a) : norm (a * Complex.exp (I * t)) = a := by
  rw [norm_mul, lem_modulus_of_e_it_is_one, mul_one, Complex.norm_real]
  exact abs_of_pos ha
lemma lem_modulus_of_integrand_product3 {f : ℂ → ℂ} {R_analytic r_z r_int : ℝ} (t : ℝ)
    (hf_domain : ∃ U, IsOpen U ∧ Metric.closedBall 0 R_analytic ⊆ U ∧ DifferentiableOn ℂ f U)
    (h_r_z_pos : 0 < r_z)
    (h_r_z_lt_r_int : r_z < r_int)
    (h_r_int_lt_R_analytic : r_int < R_analytic) :
norm (f (r_int * Complex.exp (I * t)) * (r_int * Complex.exp (I * t))) = r_int * norm (f (r_int * Complex.exp (I * t))) := by
  rw [lem_modulus_of_integrand_product2 t hf_domain h_r_z_pos h_r_z_lt_r_int h_r_int_lt_R_analytic]
  have h_r_int_pos : 0 < r_int := lt_trans h_r_z_pos h_r_z_lt_r_int
  rw [lem_modulus_of_ae_it h_r_int_pos]
  ring
lemma lem_modulus_wz (w z : ℂ) : norm ((w - z) ^ 2) = (norm (w - z)) ^ 2 := by
  exact Complex.norm_pow (w - z) 2
lemma lem_reverse_triangle (w z : ℂ) : norm w - norm z ≤ norm (w - z) := by
  exact norm_sub_norm_le w z
lemma lem_reverse_triangle3 {R_analytic r_z r_int : ℝ} {t : ℝ} {z : ℂ}
    (h_r_z_pos : 0 < r_z)
    (h_r_z_lt_r_int : r_z < r_int)
    (_h_r_int_lt_R_analytic : r_int < R_analytic) :
r_int - norm z ≤ norm (r_int * Complex.exp (I * t) - z) := by
  have h_mod : norm (r_int * Complex.exp (I * t)) = r_int := by
    have h_r_int_pos : 0 < r_int := lt_trans h_r_z_pos h_r_z_lt_r_int
    exact lem_modulus_of_ae_it h_r_int_pos
  have h_triangle := lem_reverse_triangle (r_int * Complex.exp (I * t)) z
  rw [h_mod] at h_triangle
  exact h_triangle
lemma lem_zrr1 {R_analytic r_z r_int : ℝ}
    (_h_r_z_pos : 0 < r_z)
    (h_r_z_lt_r_int : r_z < r_int)
    (_h_r_int_lt_R_analytic : r_int < R_analytic)
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 r_z) :
0 < r_int - norm z := by
  have h1 : dist z 0 ≤ r_z := Metric.mem_closedBall.mp hz
  have h2 : dist z 0 = ‖z‖ := by
    rw [dist_eq_norm, sub_zero]
  have h3 : ‖z‖ ≤ r_z := by rwa [← h2]
  have h4 : norm z = ‖z‖ := rfl
  have h5 : norm z ≤ r_z := by rwa [h4]
  have h6 : norm z < r_int := lt_of_le_of_lt h5 h_r_z_lt_r_int
  linarith
lemma lem_zrr2 {R_analytic r_z r_int : ℝ} {t : ℝ} {z : ℂ}
    (h_r_z_pos : 0 < r_z)
    (h_r_z_lt_r_int : r_z < r_int)
    (h_r_int_lt_R_analytic : r_int < R_analytic)
    (hz : z ∈ Metric.closedBall 0 r_z) :
r_int - r_z ≤ norm (r_int * Complex.exp (I * t) - z) := by
  have h1 : norm z ≤ r_z := by
    have h_dist : dist z 0 ≤ r_z := Metric.mem_closedBall.mp hz
    rw [dist_eq_norm, sub_zero] at h_dist
    exact h_dist
  have h2 : r_int - r_z ≤ r_int - norm z := by linarith [h1]
  have h3 := @lem_reverse_triangle3 R_analytic r_z r_int t z h_r_z_pos h_r_z_lt_r_int h_r_int_lt_R_analytic
  exact le_trans h2 h3
lemma lem_zrr3 {R_analytic r_z r_int : ℝ} {t : ℝ} {z : ℂ}
    (h_r_z_pos : 0 < r_z)
    (h_r_z_lt_r_int : r_z < r_int)
    (h_r_int_lt_R_analytic : r_int < R_analytic)
    (hz : z ∈ Metric.closedBall 0 r_z) :
(r_int - r_z) ^ 2 ≤ norm (r_int * Complex.exp (I * t) - z) ^ 2 := by
  have h_ineq := @lem_zrr2 R_analytic r_z r_int t z h_r_z_pos h_r_z_lt_r_int h_r_int_lt_R_analytic hz
  have h_nonneg_left : 0 ≤ r_int - r_z := by linarith [h_r_z_lt_r_int]
  have h_nonneg_right : 0 ≤ norm (r_int * Complex.exp (I * t) - z) := norm_nonneg _
  have h_sq := mul_self_le_mul_self h_nonneg_left h_ineq
  rw [pow_two, pow_two]
  exact h_sq
lemma lem_reverse_triangle4 {R_analytic r_z r_int : ℝ} {t : ℝ} {z : ℂ}
    (h_r_z_pos : 0 < r_z)
    (h_r_z_lt_r_int : r_z < r_int)
    (h_r_int_lt_R_analytic : r_int < R_analytic)
    (hz : z ∈ Metric.closedBall 0 r_z) :
0 < norm (r_int * Complex.exp (I * t) - z) := by
  have h1 := lem_zrr1 h_r_z_pos h_r_z_lt_r_int h_r_int_lt_R_analytic hz
  have h2 := @lem_reverse_triangle3 R_analytic r_z r_int t z h_r_z_pos h_r_z_lt_r_int h_r_int_lt_R_analytic
  exact lt_of_lt_of_le h1 h2
lemma lem_wposneq0 (w : ℂ) : norm w > 0 → w ≠ 0 := by
  intro h
  by_contra h_eq_zero
  have h_abs_zero : norm w = 0 := by
    rw [h_eq_zero]
    simp
  rw [h_abs_zero] at h
  exact lt_irrefl 0 h
lemma lem_reverse_triangle5 {R_analytic r_z r_int : ℝ} (t : ℝ)
    (h_r_z_pos : 0 < r_z)
    (h_r_z_lt_r_int : r_z < r_int)
    (h_r_int_lt_R_analytic : r_int < R_analytic)
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 r_z) :
r_int * Complex.exp (I * t) - z ≠ 0 := by
  have h_pos := @lem_reverse_triangle4 R_analytic r_z r_int t z h_r_z_pos h_r_z_lt_r_int h_r_int_lt_R_analytic hz
  exact lem_wposneq0 (r_int * Complex.exp (I * t) - z) h_pos
lemma lem_reverse_triangle6 {R_analytic r_z r_int : ℝ} (t : ℝ)
    (h_r_z_pos : 0 < r_z)
    (h_r_z_lt_r_int : r_z < r_int)
    (h_r_int_lt_R_analytic : r_int < R_analytic)
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 r_z) :
(r_int * Complex.exp (I * t) - z) ^ 2 ≠ 0 := by
  have h_ne_zero := lem_reverse_triangle5 t h_r_z_pos h_r_z_lt_r_int h_r_int_lt_R_analytic hz
  exact pow_ne_zero 2 h_ne_zero
lemma lem_absdiv {a b : ℂ} (_hb : b ≠ 0) : norm (a / b) = norm a / norm b := by
  exact norm_div a b
lemma lem_modulus_of_integrand_product {f : ℂ → ℂ} {R_analytic r_z r_int : ℝ} (t : ℝ)
    (_hf_domain : ∃ U, IsOpen U ∧ Metric.closedBall 0 R_analytic ⊆ U ∧ DifferentiableOn ℂ f U)
    (h_r_z_pos : 0 < r_z)
    (h_r_z_lt_r_int : r_z < r_int)
    (h_r_int_lt_R_analytic : r_int < R_analytic)
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 r_z) :
    norm ((f (r_int * Complex.exp (I * t)) * (r_int * Complex.exp (I * t))) / ((r_int * Complex.exp (I * t)) - z) ^ 2) =
norm (f (r_int * Complex.exp (I * t)) * (r_int * Complex.exp (I * t))) / norm ((r_int * Complex.exp (I * t)) - z) ^ 2 := by
  have h_neq_zero : r_int * Complex.exp (I * t) - z ≠ 0 :=
    lem_reverse_triangle5 t h_r_z_pos h_r_z_lt_r_int h_r_int_lt_R_analytic hz
  have h_sq_neq_zero : (r_int * Complex.exp (I * t) - z) ^ 2 ≠ 0 := by
    rw [pow_two]
    exact mul_self_ne_zero.mpr h_neq_zero
  rw [lem_absdiv h_sq_neq_zero]
  rw [lem_modulus_wz]
lemma lem_modulus_of_product {f : ℂ → ℂ} {R_analytic r_z r_int : ℝ} (t : ℝ)
    (hf_domain : ∃ U, IsOpen U ∧ Metric.closedBall 0 R_analytic ⊆ U ∧ DifferentiableOn ℂ f U)
    (h_r_z_pos : 0 < r_z)
    (h_r_z_lt_r_int : r_z < r_int)
    (h_r_int_lt_R_analytic : r_int < R_analytic)
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 r_z) :
    norm ((f (r_int * Complex.exp (I * t)) * (r_int * Complex.exp (I * t))) / ((r_int * Complex.exp (I * t)) - z) ^ 2) =
(r_int * norm (f (r_int * Complex.exp (I * t)))) / norm ((r_int * Complex.exp (I * t)) - z) ^ 2 := by
  rw [lem_modulus_of_integrand_product t hf_domain h_r_z_pos h_r_z_lt_r_int h_r_int_lt_R_analytic hz]
  rw [lem_modulus_of_integrand_product3 t hf_domain h_r_z_pos h_r_z_lt_r_int h_r_int_lt_R_analytic]
lemma lem_modulus_of_product4 {f : ℂ → ℂ} {R_analytic r_z r_int : ℝ} (t : ℝ)
    (hf_domain : ∃ U, IsOpen U ∧ Metric.closedBall 0 R_analytic ⊆ U ∧ DifferentiableOn ℂ f U)
    (h_r_z_pos : 0 < r_z)
    (h_r_z_lt_r_int : r_z < r_int)
    (h_r_int_lt_R_analytic : r_int < R_analytic)
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 r_z) :
    norm ((f (r_int * Complex.exp (I * t)) * (r_int * Complex.exp (I * t))) / ((r_int * Complex.exp (I * t)) - z) ^ 2) ≤
(r_int * norm (f (r_int * Complex.exp (I * t)))) / ((r_int - r_z) ^ 2) := by
  rw [lem_modulus_of_product t hf_domain h_r_z_pos h_r_z_lt_r_int h_r_int_lt_R_analytic hz]
  have h_ineq := @lem_zrr3 R_analytic r_z r_int t z h_r_z_pos h_r_z_lt_r_int h_r_int_lt_R_analytic hz
  apply div_le_div_of_nonneg_left
  ·                            
    apply mul_nonneg
    · linarith [h_r_z_pos, h_r_z_lt_r_int]
    · exact norm_nonneg _
  ·                                           
    apply pow_pos
    linarith [h_r_z_lt_r_int]
  ·                                                              
    exact h_ineq
lemma lem_bound_on_f_at_r_prime {M R_analytic r_int : ℝ}
    (hM_pos : 0 < M)
    (hR_analytic_pos : 0 < R_analytic)
    (hr_int_pos : 0 < r_int)
    (hr_int_lt_R_analytic : r_int < R_analytic)
    (f : ℂ → ℂ)
    (hf_domain : ∃ U, IsOpen U ∧ Metric.closedBall 0 R_analytic ⊆ U ∧ DifferentiableOn ℂ f U)
    (hf0 : f 0 = 0)
    (hRe_f_le_M : ∀ z ∈ Metric.closedBall 0 R_analytic, (f z).re ≤ M)
    (t : ℝ) :
norm (f (r_int * Complex.exp (I * t))) ≤ (2 * r_int * M) / (R_analytic - r_int) := by
  obtain ⟨U, hU_open, h_subset, hf_diff_U⟩ := hf_domain
  let z₀ := r_int * Complex.exp (I * t)
  have h_sSup_bound := thm_BorelCaratheodoryI R_analytic M hR_analytic_pos hM_pos f
    (by
      have h_analytic_U : AnalyticOn ℂ f U := hf_diff_U.analyticOn hU_open
      rw [ballDR]
      convert! h_analytic_U.mono h_subset
      apply closure_ball
      linarith
      )
    hf0
    (by rwa [lem_ballDR R_analytic hR_analytic_pos])                         
    r_int hr_int_pos hr_int_lt_R_analytic
  have hz₀_in_ball : z₀ ∈ Metric.closedBall 0 r_int := by
    rw [Metric.mem_closedBall]
    simp only [dist_eq_norm, sub_zero]
    have h_norm : ‖r_int * Complex.exp (I * t)‖ = r_int := by
      rw [norm_mul]
      have h1 : ‖(r_int : ℂ)‖ = r_int := by
        rw [Complex.norm_real]
        exact abs_of_pos hr_int_pos
      have h2 : ‖Complex.exp (I * ↑t)‖ = 1 := by
        exact lem_modulus_of_e_it_is_one t
      rw [h1, h2]
      ring
    rw [h_norm]
  have hz₀_in_closure : z₀ ∈ closure (ballDR r_int) := by
    rw [lem_ballDR r_int hr_int_pos]
    exact hz₀_in_ball
  have h_in_image : norm (f z₀) ∈ (norm ∘ f) '' (closure (ballDR r_int)) := by
    use z₀, hz₀_in_closure
    rfl
  have h_le_sSup : norm (f z₀) ≤ sSup ((norm ∘ f) '' (closure (ballDR r_int))) := by
    apply le_csSup
    · use (2 * r_int / (R_analytic - r_int)) * M
      intros x hx
      obtain ⟨w, hw_in, hx_eq⟩ := hx
      rw [← hx_eq]
      have hw_in_closed : w ∈ Metric.closedBall 0 r_int := by
        rwa [← lem_ballDR r_int hr_int_pos]
      have hw_in_R : w ∈ Metric.closedBall 0 R_analytic := by
        have h_subset : Metric.closedBall (0 : ℂ) r_int ⊆ Metric.closedBall 0 R_analytic := by
          apply Metric.closedBall_subset_closedBall
          linarith [hr_int_lt_R_analytic]
        exact h_subset hw_in_closed
      exact lem_BCI R_analytic M hR_analytic_pos hM_pos f
        (by
          rw [ballDR]
          have h_analytic_U : AnalyticOn ℂ f U := hf_diff_U.analyticOn hU_open
          convert! h_analytic_U.mono h_subset
          apply closure_ball
          linarith)
        hf0
        (by rwa [lem_ballDR R_analytic hR_analytic_pos])
        r_int hr_int_pos hr_int_lt_R_analytic w
        (by aesop)
    · exact h_in_image
  calc norm (f z₀)
    ≤ sSup ((norm ∘ f) '' (closure (ballDR r_int))) := h_le_sSup
    _ ≤ (2 * r_int / (R_analytic - r_int)) * M := h_sSup_bound
    _ = (2 * r_int * M) / (R_analytic - r_int) := by ring
lemma lem_bound_on_integrand_modulus {f : ℂ → ℂ} {M R_analytic r_z r_int : ℝ}
    (hM_pos : 0 < M)
    (hR_analytic_pos : 0 < R_analytic)
    (h_r_z_pos : 0 < r_z)
    (h_r_z_lt_r_int : r_z < r_int)
    (h_r_int_lt_R_analytic : r_int < R_analytic)
    (hf_domain : ∃ U, IsOpen U ∧ Metric.closedBall 0 R_analytic ⊆ U ∧ DifferentiableOn ℂ f U)
    (hf0 : f 0 = 0)
    (hRe_f_le_M : ∀ w ∈ Metric.closedBall 0 R_analytic, (f w).re ≤ M)
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 r_z)
    (t : ℝ) :
norm ((f (r_int * Complex.exp (I * t)) * (r_int * Complex.exp (I * t))) / ((r_int * Complex.exp (I * t)) - z) ^ 2) ≤ (2 * r_int ^ 2 * M) / ((R_analytic - r_int) * (r_int - r_z) ^ 2) := by
  have h1 := lem_modulus_of_product4 t hf_domain h_r_z_pos h_r_z_lt_r_int h_r_int_lt_R_analytic hz
  have h2 := lem_bound_on_f_at_r_prime hM_pos hR_analytic_pos (lt_trans h_r_z_pos h_r_z_lt_r_int) h_r_int_lt_R_analytic f hf_domain hf0 hRe_f_le_M t
  have h_r_int_pos : 0 < r_int := lt_trans h_r_z_pos h_r_z_lt_r_int
  have h_denom_nonneg : 0 ≤ (r_int - r_z) ^ 2 := by
    apply sq_nonneg
  have h3 : (r_int * norm (f (r_int * Complex.exp (I * t)))) / (r_int - r_z) ^ 2 ≤
            (r_int * (2 * r_int * M / (R_analytic - r_int))) / (r_int - r_z) ^ 2 := by
    apply div_le_div_of_nonneg_right _ h_denom_nonneg
    apply mul_le_mul_of_nonneg_left h2
    linarith [h_r_int_pos]
  have h4 : (r_int * (2 * r_int * M / (R_analytic - r_int))) / (r_int - r_z) ^ 2 =
            (2 * r_int ^ 2 * M) / ((R_analytic - r_int) * (r_int - r_z) ^ 2) := by
    have h_R_sub_r_pos : 0 < R_analytic - r_int := by linarith [h_r_int_lt_R_analytic]
    have h_r_sub_r_pos : 0 < r_int - r_z := by linarith [h_r_z_lt_r_int]
    field_simp [ne_of_gt h_R_sub_r_pos, ne_of_gt (pow_pos h_r_sub_r_pos 2)]
  rw [h4] at h3
  exact le_trans h1 h3
lemma lem_integral_inequality_aux {g : ℝ → ℝ} {C a b : ℝ} (hab : a ≤ b)
    (h_integrable : IntervalIntegrable g MeasureTheory.volume a b)
    (h_bound : ∀ t ∈ Set.Icc a b, g t ≤ C) :
∫ t in a..b, g t ≤ ∫ _t in a..b, C := by
  have h_const_integrable : IntervalIntegrable (fun _ => C) MeasureTheory.volume a b :=
    intervalIntegrable_const
  have h_pointwise : ∀ x ∈ Set.Icc a b, g x ≤ (fun _ => C) x := by
    intro x hx
    simp
    exact h_bound x hx
  exact intervalIntegral.integral_mono_on hab h_integrable h_const_integrable h_pointwise
lemma lem_integral_inequality {g : ℝ → ℝ} {C a b : ℝ} (hab : a ≤ b)
    (h_integrable : IntervalIntegrable g MeasureTheory.volume a b)
    (h_bound : ∀ t ∈ Set.Icc a b, g t ≤ C) :
∫ t in Set.Icc a b, g t ≤ ∫ _t in Set.Icc a b, C := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab]
  exact lem_integral_inequality_aux hab h_integrable h_bound
lemma continuous_real_parameterization (r : ℝ) : Continuous (fun t : ℝ => r * Complex.exp (I * t)) := by
  have h1 : Continuous (fun t : ℝ => (t : ℂ)) := Complex.continuous_ofReal
  have h2 : Continuous (fun z : ℂ => I * z) := by
    apply Continuous.mul
    · exact continuous_const
    · exact continuous_id
  have h3 : Continuous Complex.exp := Complex.continuous_exp
  have h4 : Continuous (fun z : ℂ => (r : ℂ) * z) := by
    apply Continuous.mul
    · exact continuous_const
    · exact continuous_id
  apply Continuous.comp h4
  apply Continuous.comp h3
  apply Continuous.comp h2
  exact h1
lemma continuous_f_parameterized {f : ℂ → ℂ} {R r : ℝ}     (hf_domain : ∃ U, IsOpen U ∧ Metric.closedBall 0 R ⊆ U ∧ DifferentiableOn ℂ f U)
 (hr_pos : 0 < r) (hr_lt_R : r < R) : Continuous (fun t : ℝ => f (r * Complex.exp (I * t))) := by
  obtain ⟨U', hU'_open, h_subset, hf_diff_U'⟩ := hf_domain
  have hf_cont : ContinuousOn f (Metric.closedBall 0 R) := by
    have hf_on_closed : DifferentiableOn ℂ f (Metric.closedBall 0 R) :=
      hf_diff_U'.mono h_subset
    exact DifferentiableOn.continuousOn hf_on_closed
  have hparam_cont : Continuous (fun t : ℝ => r * Complex.exp (I * t)) := continuous_real_parameterization r
  have hparam_range : ∀ t : ℝ, r * Complex.exp (I * t) ∈ Metric.closedBall 0 R := by
    intro t
    rw [Metric.mem_closedBall, dist_zero_right]
    change norm (r * Complex.exp (I * t)) ≤ R
    rw [lem_modulus_of_ae_it hr_pos]
    exact le_of_lt hr_lt_R
  have hcomp_on : ContinuousOn (fun t : ℝ => f (r * Complex.exp (I * t))) Set.univ := by
    apply ContinuousOn.comp hf_cont (Continuous.continuousOn hparam_cont)
    intro t _
    exact hparam_range t
  exact continuousOn_univ.mp hcomp_on
lemma continuous_denominator_parameterized (r : ℝ) (z : ℂ) : Continuous (fun t : ℝ => (r * Complex.exp (I * t) - z) ^ 2) := by
  have h1 : Continuous (fun t : ℝ => r * Complex.exp (I * t) - z) := by
    apply Continuous.sub
    ·                                                                                 
      exact continuous_real_parameterization r
    ·                                           
      exact continuous_const
  have h2 : Continuous (fun x : ℂ => x ^ 2) := continuous_pow 2
  exact Continuous.comp h2 h1
lemma interval_integrable_cauchy_integrand {f : ℂ → ℂ} {R_analytic r_z r_int : ℝ} {z : ℂ}
    (hf_domain : ∃ U, IsOpen U ∧ Metric.closedBall 0 R_analytic ⊆ U ∧ DifferentiableOn ℂ f U)
    (h_r_z_pos : 0 < r_z)
    (h_r_z_lt_r_int : r_z < r_int)
    (h_r_int_lt_R_analytic : r_int < R_analytic)
    (hz : z ∈ Metric.closedBall 0 r_z) :
IntervalIntegrable (fun t => norm ((r_int * Complex.exp (I * t) * f (r_int * Complex.exp (I * t))) / ((r_int * Complex.exp (I * t)) - z) ^ 2)) MeasureTheory.volume 0 (2 * Real.pi) := by
  apply Continuous.intervalIntegrable
  apply Continuous.comp continuous_norm
  apply Continuous.div₀
  · apply Continuous.mul
    · exact continuous_real_parameterization r_int
    · have h_r_int_pos : 0 < r_int := lt_trans h_r_z_pos h_r_z_lt_r_int
      exact continuous_f_parameterized hf_domain h_r_int_pos h_r_int_lt_R_analytic
  · exact continuous_denominator_parameterized r_int z
  · intro t
    exact lem_reverse_triangle6 t h_r_z_pos h_r_z_lt_r_int h_r_int_lt_R_analytic hz
lemma integral_const_over_interval (C : ℝ) :
∫ _t in Set.Icc 0 (2 * Real.pi), C = (2 * Real.pi) * C := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  have h_le : (0 : ℝ) ≤ 2 * Real.pi := by
    apply mul_nonneg
    · norm_num
    · exact Real.pi_pos.le
  rw [← intervalIntegral.integral_of_le h_le]
  rw [intervalIntegral.integral_const]
  simp [sub_zero, smul_eq_mul]
lemma lem_f_prime_bound_by_integral_of_constant {f : ℂ → ℂ} {M R_analytic r_z r_int : ℝ}
    (hM_pos : 0 < M)
    (hR_analytic_pos : 0 < R_analytic)
    (h_r_z_pos : 0 < r_z)
    (h_r_z_lt_r_int : r_z < r_int)
    (h_r_int_lt_R_analytic : r_int < R_analytic)
    (hf_domain : ∃ U, IsOpen U ∧ Metric.closedBall 0 R_analytic ⊆ U ∧ DifferentiableOn ℂ f U)
    (hf0 : f 0 = 0)
    (hRe_f_le_M : ∀ w ∈ Metric.closedBall 0 R_analytic, (f w).re ≤ M)
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 r_z) :
norm (deriv f z) ≤ (2 * r_int ^ 2 * M) / ((R_analytic - r_int) * (r_int - r_z) ^ 2) := by
  have h1 := lem_modulus_of_f_prime hf_domain h_r_z_pos h_r_z_lt_r_int h_r_int_lt_R_analytic hz
  set C := (2 * r_int ^ 2 * M) / ((R_analytic - r_int) * (r_int - r_z) ^ 2)
  have h_bound : ∀ t ∈ Set.Icc 0 (2 * Real.pi),
    norm ((f (r_int * Complex.exp (I * t)) * (r_int * Complex.exp (I * t))) / ((r_int * Complex.exp (I * t)) - z) ^ 2) ≤ C := by
    intro t ht
    exact lem_bound_on_integrand_modulus hM_pos hR_analytic_pos h_r_z_pos h_r_z_lt_r_int h_r_int_lt_R_analytic hf_domain hf0 hRe_f_le_M hz t
  have h_eq : ∀ t, norm ((r_int * Complex.exp (I * t) * f (r_int * Complex.exp (I * t))) / ((r_int * Complex.exp (I * t)) - z) ^ 2) =
    norm ((f (r_int * Complex.exp (I * t)) * (r_int * Complex.exp (I * t))) / ((r_int * Complex.exp (I * t)) - z) ^ 2) := by
    intro t
    congr 2
    ring
  have h_bound_h1 : ∀ t ∈ Set.Icc 0 (2 * Real.pi),
    norm ((r_int * Complex.exp (I * t) * f (r_int * Complex.exp (I * t))) / ((r_int * Complex.exp (I * t)) - z) ^ 2) ≤ C := by
    intro t ht
    rw [h_eq]
    exact h_bound t ht
  have h_integrable : IntervalIntegrable (fun t => norm ((r_int * Complex.exp (I * t) * f (r_int * Complex.exp (I * t))) / ((r_int * Complex.exp (I * t)) - z) ^ 2)) MeasureTheory.volume 0 (2 * Real.pi) := by
    exact interval_integrable_cauchy_integrand hf_domain h_r_z_pos h_r_z_lt_r_int h_r_int_lt_R_analytic hz
  have h2 := lem_integral_inequality ?_ h_integrable h_bound_h1
  have h_const_integral : ∫ t in Set.Icc 0 (2 * Real.pi), C = (2 * Real.pi) * C := by
    exact integral_const_over_interval C
  rw [h_const_integral] at h2
  have h3 : (1 / (2 * Real.pi)) * (∫ (t : ℝ) in Set.Icc 0 (2 * Real.pi),
    norm ((r_int * Complex.exp (I * t) * f (r_int * Complex.exp (I * t))) / ((r_int * Complex.exp (I * t)) - z) ^ 2)) ≤
    (1 / (2 * Real.pi)) * (2 * Real.pi * C) := by
    apply mul_le_mul_of_nonneg_left h2
    apply div_nonneg
    · norm_num
    · linarith [Real.pi_pos]
  have h4 : (1 / (2 * Real.pi)) * (2 * Real.pi * C) = C := by
    have h_pi_ne_zero : (2 : ℝ) * Real.pi ≠ 0 := ne_of_gt (by linarith [Real.pi_pos])
    field_simp [h_pi_ne_zero]
  rw [h4] at h3
  exact le_trans h1 h3
  simp [Real.pi_nonneg]
lemma lem_f_prime_bound {f : ℂ → ℂ} {M R_analytic r_z r_int : ℝ}
    (hM_pos : 0 < M)
    (hR_analytic_pos : 0 < R_analytic)
    (h_r_z_pos : 0 < r_z)
    (h_r_z_lt_r_int : r_z < r_int)
    (h_r_int_lt_R_analytic : r_int < R_analytic)
    (hf_domain : ∃ U, IsOpen U ∧ Metric.closedBall 0 R_analytic ⊆ U ∧ DifferentiableOn ℂ f U)
    (hf0 : f 0 = 0)
    (hRe_f_le_M : ∀ w ∈ Metric.closedBall 0 R_analytic, (f w).re ≤ M)
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 r_z) :
norm (deriv f z) ≤ (2 * r_int ^ 2 * M) / ((R_analytic - r_int) * (r_int - r_z) ^ 2) := by
  exact lem_f_prime_bound_by_integral_of_constant hM_pos hR_analytic_pos h_r_z_pos h_r_z_lt_r_int h_r_int_lt_R_analytic hf_domain hf0 hRe_f_le_M hz
lemma lem_r_prime_lt_R {r R : ℝ}
    (_h_r_pos : 0 < r)
    (h_r_lt_R : r < R) :
(r + R) / 2 < R := by
  rw [add_div_two_lt_right]
  exact h_r_lt_R
lemma lem_r_prime_is_intermediate {r R : ℝ}
    (h_r_pos : 0 < r)
    (h_r_lt_R : r < R) :
r < (r + R) / 2 ∧ (r + R) / 2 < R := by
  constructor
  ·                         
    rw [left_lt_add_div_two]
    exact h_r_lt_R
  ·                         
    exact lem_r_prime_lt_R h_r_pos h_r_lt_R
lemma lem_calc_R_minus_r_prime {r R : ℝ}
    (_h_r_pos : 0 < r)
    (_h_r_lt_R : r < R) :
R - ((r + R) / 2) = (R - r) / 2 := by
  field_simp; ring
lemma lem_calc_denominator_specific {r R : ℝ}
    (h_r_pos : 0 < r)
    (h_r_lt_R : r < R) :
(R - ((r + R) / 2)) * (((r + R) / 2) - r) ^ 2 = ((R - r) ^ 3) / 8 := by
  rw [lem_calc_R_minus_r_prime h_r_pos h_r_lt_R]
  have h_calc : ((r + R) / 2) - r = (R - r) / 2 := by
    field_simp; ring
  rw [h_calc]
  ring
lemma lem_calc_numerator_specific {M r R : ℝ}
    (_hM_pos : 0 < M)
    (_hr_pos : 0 < r)
    (_hr_lt_R : r < R) :
2 * (((r + R) / 2) ^ 2) * M = ((R + r) ^ 2 * M) / 2 := by
  ring
lemma lem_frac_simplify {M r R : ℝ}
    (hM_pos : 0 < M)
    (hr_pos : 0 < r)
    (hr_lt_R : r < R) :
    let r_prime := (r + R) / 2
(2 * (r_prime ^ 2) * M) / ((R - r_prime) * (r_prime - r) ^ 2) = (((R + r) ^ 2 * M) / 2) / (((R - r) ^ 3) / 8) := by
  dsimp only
  have h_num := lem_calc_numerator_specific hM_pos hr_pos hr_lt_R
  have h_denom := lem_calc_denominator_specific hr_pos hr_lt_R
  rw [← h_num, ← h_denom]
lemma lem_frac_simplify2 {M r R : ℝ}
    (hM_pos : 0 < M)
    (_hr_pos : 0 < r)
    (hr_lt_R : r < R) :
((R + r) ^ 2 * M / 2) / ((R - r) ^ 3 / 8) = (4 * (R + r) ^ 2 * M) / ((R - r) ^ 3) := by
  have h_two_ne_zero : (2 : ℝ) ≠ 0 := by norm_num
  have h_eight_ne_zero : (8 : ℝ) ≠ 0 := by norm_num
  have h_R_minus_r_ne_zero : R - r ≠ 0 := by linarith [hr_lt_R]
  have h_R_minus_r_pow_ne_zero : (R - r) ^ 3 ≠ 0 := by
    apply pow_ne_zero
    exact h_R_minus_r_ne_zero
  field_simp [h_two_ne_zero, h_eight_ne_zero, h_R_minus_r_pow_ne_zero]; ring
lemma lem_frac_simplify3 {M r R : ℝ}
    (hM_pos : 0 < M)
    (hr_pos : 0 < r)
    (hr_lt_R : r < R) :
    let r_prime := (r + R) / 2
(2 * (r_prime ^ 2) * M) / ((R - r_prime) * (r_prime - r) ^ 2) = (4 * (R + r) ^ 2 * M) / ((R - r) ^ 3) := by
  dsimp only
  have h1 := lem_frac_simplify hM_pos hr_pos hr_lt_R
  have h2 := lem_frac_simplify2 hM_pos hr_pos hr_lt_R
  rw [h1, h2]
lemma lem_ineq_R_plus_r_lt_2R {r R : ℝ} (h_r_lt_R : r < R) :
R + r < 2 * R := by
  rw [two_mul]
  linarith [h_r_lt_R]
lemma lem_R_plus_r_is_positive {r R : ℝ}
    (hr_pos : 0 < r)
    (hr_lt_R : r < R) :
0 < R + r := by
  have hR_pos : 0 < R := lt_trans hr_pos hr_lt_R
  exact add_pos hR_pos hr_pos
lemma lem_square_inequality_strict {a b : ℝ}
    (h_a_pos : 0 < a)
    (h_a_lt_b : a < b) :
a ^ 2 < b ^ 2 := by
  have h_a_nonneg : 0 ≤ a := le_of_lt h_a_pos
  have h_b_pos : 0 < b := lt_trans h_a_pos h_a_lt_b
  have h_b_nonneg : 0 ≤ b := le_of_lt h_b_pos
  have h_squares := mul_self_lt_mul_self_iff h_a_nonneg h_b_nonneg
  have h_mult : a * a < b * b := h_squares.mp h_a_lt_b
  rw [← pow_two, ← pow_two] at h_mult
  exact h_mult
lemma lem_2R_sq_is_4R_sq {R : ℝ} (_hR_pos : 0 < R) : (2 * R) ^ 2 = 4 * R ^ 2 := by
  ring
lemma lem_ineq_R_plus_r_sq {r R : ℝ}
    (hr_pos : 0 < r)
    (hr_lt_R : r < R) :
(R + r) ^ 2 < 4 * R ^ 2 := by
  have h1 := lem_ineq_R_plus_r_lt_2R hr_lt_R
  have h2 := lem_R_plus_r_is_positive hr_pos hr_lt_R
  have h3 := lem_square_inequality_strict h2 h1
  have hR_pos : 0 < R := lt_trans hr_pos hr_lt_R
  have h4 := lem_2R_sq_is_4R_sq hR_pos
  rw [h4] at h3
  exact h3
lemma lem_ineq_R_plus_r_sqM {M r R : ℝ}
    (hM_pos : 0 < M)
    (hr_pos : 0 < r)
    (hr_lt_R : r < R) :
4 * (R + r) ^ 2 * M < 16 * R ^ 2 * M := by
  have h_ineq := lem_ineq_R_plus_r_sq hr_pos hr_lt_R
  have h_4M_pos : 0 < 4 * M := by
    apply mul_pos
    · norm_num
    · exact hM_pos
  have h_mult := mul_lt_mul_of_pos_right h_ineq h_4M_pos
  nlinarith [h_mult]
lemma lem_simplify_final_bound {M r R : ℝ}
    (hM_pos : 0 < M)
    (hr_pos : 0 < r)
    (hr_lt_R : r < R) :
(4 * (R + r) ^ 2 * M) / ((R - r) ^ 3) < (16 * R ^ 2 * M) / ((R - r) ^ 3) := by
  have h_num_ineq := lem_ineq_R_plus_r_sqM hM_pos hr_pos hr_lt_R
  have h_denom_pos : 0 < (R - r) ^ 3 := by
    apply pow_pos
    linarith [hr_lt_R]
  exact div_lt_div_of_pos_right h_num_ineq h_denom_pos
lemma lem_bound_after_substitution {M r R : ℝ}
    (hM_pos : 0 < M)
    (hr_pos : 0 < r)
    (hr_lt_R : r < R) :
    let r_prime := (r + R) / 2
(2 * (r_prime ^ 2) * M) / ((R - r_prime) * (r_prime - r) ^ 2) ≤ (16 * R ^ 2 * M) / ((R - r) ^ 3) := by
  dsimp only
  have h1 := lem_frac_simplify3 hM_pos hr_pos hr_lt_R
  dsimp only at h1
  rw [h1]
  have h2 := lem_simplify_final_bound hM_pos hr_pos hr_lt_R
  exact le_of_lt h2
theorem borel_caratheodory_II {f : ℂ → ℂ} {R M r : ℝ}
    (hR_pos : 0 < R)
    (hM_pos : 0 < M)
    (hr_pos : 0 < r)
    (hr_lt_R : r < R)
    (hf_domain : ∃ U, IsOpen U ∧ Metric.closedBall 0 R ⊆ U ∧ DifferentiableOn ℂ f U)
    (hf0 : f 0 = 0)
    (hRe_f_le_M : ∀ w ∈ Metric.closedBall 0 R, (f w).re ≤ M)
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 r) :
norm (deriv f z) ≤ (16 * M * R ^ 2) / ((R - r) ^ 3) := by
  set r_prime := (r + R) / 2
  have h_intermediate := lem_r_prime_is_intermediate hr_pos hr_lt_R
  have h_r_lt_r_prime := h_intermediate.1
  have h_r_prime_lt_R := h_intermediate.2
  have h_bound := lem_f_prime_bound hM_pos hR_pos hr_pos h_r_lt_r_prime h_r_prime_lt_R hf_domain hf0 hRe_f_le_M hz
  have h_final := lem_bound_after_substitution hM_pos hr_pos hr_lt_R
  have h_combined : norm (deriv f z) ≤ (16 * R ^ 2 * M) / ((R - r) ^ 3) := by
    exact le_trans h_bound h_final
  convert! h_combined using 1
  ring
open Complex MeasureTheory intervalIntegral
open scoped Interval
noncomputable def If_taxicab
    {r1 R R0: ℝ}
    (_hr1_pos : 0 < r1) (_hr1_lt_R : r1 < R) (_hR_lt_R0 : R < R0) (_hR0_lt_one : R0 < 1)
    (f : ℂ → ℂ)
    (_hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R)) :
    (Metric.closedBall (0 : ℂ) r1) → ℂ :=
  fun z =>
    (∫ t in (0 : ℝ)..z.1.re, f (t : ℂ))
    + Complex.I * (∫ τ in (0 : ℝ)..z.1.im, f ((z.1.re : ℂ) + Complex.I * τ))
lemma def_If_z_plus_h
    {r1 R R0 : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R : r1 < R) (hR_lt_R0 : R < R0) (hR0_lt_one : R0 < 1)
    {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
    {z h : ℂ}
    (_hz : z ∈ Metric.closedBall (0 : ℂ) r1)
    (hzh : z + h ∈ Metric.closedBall (0 : ℂ) r1) :
    If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z + h, hzh⟩
      = (∫ t in (0 : ℝ)..(z + h).re, f (t : ℂ))
        + Complex.I * (∫ τ in (0 : ℝ)..(z + h).im, f (( (z + h).re : ℂ) + Complex.I * τ)) := by
  rfl
lemma def_If_z
    {r1 R R0 : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R : r1 < R) (hR_lt_R0 : R < R0) (hR0_lt_one : R0 < 1)
    {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
    {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) r1) :
    If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z, hz⟩
      = (∫ t in (0 : ℝ)..z.re, f (t : ℂ))
        + Complex.I * (∫ τ in (0 : ℝ)..z.im, f ((z.re : ℂ) + Complex.I * τ)) := by
  rfl
lemma def_If_w
    {r1 R R0 : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R : r1 < R) (hR_lt_R0 : R < R0) (hR0_lt_one : R0 < 1)
    {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
    {z h : ℂ}
    (_hz : z ∈ Metric.closedBall (0 : ℂ) r1)
    (_hzh : z + h ∈ Metric.closedBall (0 : ℂ) r1)
    (hw : ((z + h).re : ℂ) + Complex.I * z.im ∈ Metric.closedBall (0 : ℂ) r1) :
    let w : ℂ := ((z + h).re : ℂ) + Complex.I * z.im
    If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨w, hw⟩
      = (∫ t in (0 : ℝ)..(z + h).re, f (t : ℂ))
        + Complex.I * (∫ τ in (0 : ℝ)..z.im, f (((z + h).re : ℂ) + Complex.I * τ)) := by
  simp [If_taxicab]
lemma continuous_vertical_line (a : ℂ) :
  Continuous (fun τ : ℝ => ((a.re : ℂ) + Complex.I * (τ : ℂ))) := by
  have hconst : Continuous (fun _ : ℝ => (a.re : ℂ)) := continuous_const
  have hmul : Continuous (fun τ : ℝ => (Complex.I : ℂ) * (τ : ℂ)) :=
    continuous_const.mul Complex.continuous_ofReal
  convert! hconst.add hmul using 1
lemma norm_re_add_I_mul_le_norm (a : ℂ) {τ : ℝ} (hτ : |τ| ≤ |a.im|) :
  ‖((a.re : ℂ) + Complex.I * (τ : ℂ))‖ ≤ ‖a‖ := by
  set z1 : ℂ := ((a.re : ℂ) + Complex.I * (τ : ℂ)) with hz1
  have hsq_z1 : ‖z1‖ ^ 2 = z1.re ^ 2 + z1.im ^ 2 := by
    have hx : ‖z1‖ ^ 2 - z1.re ^ 2 = z1.im ^ 2 := Complex.sq_norm_sub_sq_re z1
    have hx' := congrArg (fun t : ℝ => t + z1.re ^ 2) hx
    have : ‖z1‖ ^ 2 = z1.im ^ 2 + z1.re ^ 2 := by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hx'
    simpa [add_comm] using this
  have hsq_a : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    have hx : ‖a‖ ^ 2 - a.re ^ 2 = a.im ^ 2 := Complex.sq_norm_sub_sq_re a
    have hx' := congrArg (fun t : ℝ => t + a.re ^ 2) hx
    have : ‖a‖ ^ 2 = a.im ^ 2 + a.re ^ 2 := by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hx'
    simpa [add_comm] using this
  have hz1_re : z1.re = a.re := by
    simp [hz1, mul_comm]
  have hz1_im : z1.im = τ := by
    simp [hz1, mul_comm]
  have hτ_sq : τ ^ 2 ≤ a.im ^ 2 := by
    simpa using (sq_le_sq.mpr hτ)
  have hsq_le : ‖z1‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    have : a.re ^ 2 + τ ^ 2 ≤ a.re ^ 2 + a.im ^ 2 := add_le_add_right hτ_sq _
    simpa [hsq_z1, hz1_re, hz1_im, hsq_a] using this
  have hnonneg : 0 ≤ ‖a‖ := norm_nonneg _
  exact le_of_sq_le_sq hsq_le hnonneg
lemma closedBall_mono_center0 {r1 R : ℝ} (h : r1 ≤ R) :
  Metric.closedBall (0 : ℂ) r1 ⊆ Metric.closedBall (0 : ℂ) R := by
  intro z hz
  have hz' : dist z (0 : ℂ) ≤ r1 := (Metric.mem_closedBall.mp hz)
  exact Metric.mem_closedBall.mpr (le_trans hz' h)
lemma abs_le_abs_of_mem_uIcc_zero {b t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) b) : |t| ≤ |b| := by
  classical
  by_cases hb : 0 ≤ b
  ·                                  
    have ht' : t ∈ Set.Icc (0 : ℝ) b := by
      simpa [Set.uIcc_of_le hb] using ht
    have ht0 : 0 ≤ t := ht'.1
    have htb : t ≤ b := ht'.2
    have htabs : |t| = t := abs_of_nonneg ht0
    have hbabs : |b| = b := abs_of_nonneg hb
    simpa [htabs, hbabs] using htb
  ·                                  
    have ht' : t ∈ Set.Icc b 0 := by
      simpa [Set.uIcc_of_not_le hb] using ht
    have hb_le : b ≤ 0 := le_trans ht'.1 ht'.2
    have ht_le0 : t ≤ 0 := ht'.2
    have hbabs : |b| = -b := abs_of_nonpos hb_le
    have htabs : |t| = -t := abs_of_nonpos ht_le0
    have hneg : -t ≤ -b := neg_le_neg ht'.1
    simpa [htabs, hbabs] using hneg
lemma vertical_intervalIntegrable_of_mem_ball
    {r1 R R0 : ℝ}
    (_hr1_pos : 0 < r1) (hr1_lt_R : r1 < R) (_hR_lt_R0 : R < R0) (_hR0_lt_one : R0 < 1)
    {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
    {a : ℂ}
    (ha : a ∈ Metric.closedBall (0 : ℂ) r1) :
    IntervalIntegrable (fun τ : ℝ => f (((a.re : ℂ)) + Complex.I * τ)) volume (0 : ℝ) a.im := by
  classical
  have hf_cont : ContinuousOn f (Metric.closedBall (0 : ℂ) R) := hf.continuousOn
  let g : ℝ → ℂ := fun τ => ((a.re : ℂ) + Complex.I * (τ : ℂ))
  have hg_cont : ContinuousOn g (Set.uIcc (0 : ℝ) a.im) := by
    simpa [g] using (continuous_vertical_line a).continuousOn
  have hg_maps : Set.MapsTo g (Set.uIcc (0 : ℝ) a.im) (Metric.closedBall (0 : ℂ) R) := by
    intro τ hτ
    have hτabs : |τ| ≤ |a.im| := abs_le_abs_of_mem_uIcc_zero hτ
    have hnorm_le_a : ‖g τ‖ ≤ ‖a‖ := by
      simpa [g] using norm_re_add_I_mul_le_norm a hτabs
    have ha_norm : ‖a‖ ≤ r1 := by
      have : dist a (0 : ℂ) ≤ r1 := (Metric.mem_closedBall.mp ha)
      simpa [dist_eq_norm] using this
    have hnorm_le_r1 : ‖g τ‖ ≤ r1 := le_trans hnorm_le_a ha_norm
    have hg_mem_r1 : g τ ∈ Metric.closedBall (0 : ℂ) r1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm_le_r1
    exact (closedBall_mono_center0 (le_of_lt hr1_lt_R)) hg_mem_r1
  have hcomp : ContinuousOn (fun τ : ℝ => f (g τ)) (Set.uIcc (0 : ℝ) a.im) := by
    convert (ContinuousOn.comp (hg := hf_cont) (hf := hg_cont) (h := hg_maps)) using 1; rfl
  have hInt : IntervalIntegrable (fun τ : ℝ => f (g τ)) volume (0 : ℝ) a.im :=
    ContinuousOn.intervalIntegrable (u := fun τ : ℝ => f (g τ)) (a := 0) (b := a.im) hcomp
  simpa [g] using hInt
lemma helper_im_of_w (z h : ℂ) : (((((z + h).re : ℂ) + Complex.I * z.im)).im) = z.im := by
  simp [Complex.add_im]
lemma helper_mul_sub_complex (x y : ℂ) : Complex.I * x - Complex.I * y = Complex.I * (x - y) := by
  simp [mul_sub]
lemma helper_re_of_w (z h : ℂ) : (((((z + h).re : ℂ) + Complex.I * z.im)).re) = (z + h).re := by
  simp
lemma diff_If_zh_w
    {r1 R R0 : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R : r1 < R) (hR_lt_R0 : R < R0) (hR0_lt_one : R0 < 1)
    {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
    {z h : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) r1)
    (hzh : z + h ∈ Metric.closedBall (0 : ℂ) r1)
    (hw : ((z + h).re : ℂ) + Complex.I * z.im ∈ Metric.closedBall (0 : ℂ) r1) :
    let w : ℂ := ((z + h).re : ℂ) + Complex.I * z.im
    If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z + h, hzh⟩
      - If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨w, hw⟩
      = Complex.I * (∫ τ in z.im..(z + h).im, f (((z + h).re : ℂ) + Complex.I * τ)) := by
  classical
  intro w
  let g : ℝ → ℂ := fun τ => f (((z + h).re : ℂ) + Complex.I * τ)
  have hInt1 : IntervalIntegrable g volume (0 : ℝ) ((z + h).im) := by
    simpa [g] using
      (vertical_intervalIntegrable_of_mem_ball hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one hf (a := z + h) hzh)
  have hInt2 : IntervalIntegrable g volume (0 : ℝ) (z.im) := by
    have hInt2' :
        IntervalIntegrable
          (fun τ : ℝ => f (((( (((z + h).re : ℂ) + Complex.I * z.im)).re : ℂ)) + Complex.I * τ))
          volume (0 : ℝ) (((((z + h).re : ℂ) + Complex.I * z.im)).im) :=
      vertical_intervalIntegrable_of_mem_ball hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one hf
        (a := (((z + h).re : ℂ) + Complex.I * z.im)) hw
    simpa [g, helper_re_of_w z h, helper_im_of_w z h] using hInt2'
  have hinterval :
      ((∫ τ in (0 : ℝ)..(z + h).im, g τ) - ∫ τ in (0 : ℝ)..z.im, g τ)
      = ∫ τ in z.im..(z + h).im, g τ :=
    intervalIntegral.integral_interval_sub_left (μ := volume) (f := g) hInt1 hInt2
  have h1 :
      If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z + h, hzh⟩
        = (∫ t in (0 : ℝ)..(z + h).re, f (t : ℂ))
          + Complex.I * (∫ τ in (0 : ℝ)..(z + h).im, g τ) := by
    have hzph := def_If_z_plus_h hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one hf (z := z) (h := h) hz hzh
    simpa [g] using hzph
  have h2 :
      If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨w, hw⟩
        = (∫ t in (0 : ℝ)..(z + h).re, f (t : ℂ))
          + Complex.I * (∫ τ in (0 : ℝ)..z.im, g τ) := by
    have hwdef := def_If_w hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one hf hz hzh hw
    simpa [g, w] using hwdef
  calc
    If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z + h, hzh⟩
        - If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨w, hw⟩
        = ((∫ t in (0 : ℝ)..(z + h).re, f (t : ℂ))
            + Complex.I * (∫ τ in (0 : ℝ)..(z + h).im, g τ))
          - ((∫ t in (0 : ℝ)..(z + h).re, f (t : ℂ))
            + Complex.I * (∫ τ in (0 : ℝ)..z.im, g τ)) := by
      simp [h1, h2]
    _ = (Complex.I * (∫ τ in (0 : ℝ)..(z + h).im, g τ))
          - (Complex.I * (∫ τ in (0 : ℝ)..z.im, g τ)) := by
      simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    _ = Complex.I *
          ((∫ τ in (0 : ℝ)..(z + h).im, g τ)
            - (∫ τ in (0 : ℝ)..z.im, g τ)) := by
      simp [helper_mul_sub_complex]
    _ = Complex.I * (∫ τ in z.im..(z + h).im, g τ) := by
      simpa using congrArg (fun t => Complex.I * t) hinterval
    _ = Complex.I * (∫ τ in z.im..(z + h).im,
          f (((z + h).re : ℂ) + Complex.I * τ)) := by
      simp [g]
lemma diff_If_w_z_initial_form
  {r1 R R0 : ℝ}
  (hr1_pos : 0 < r1) (hr1_lt_R : r1 < R) (hR_lt_R0 : R < R0) (hR0_lt_one : R0 < 1)
  {f : ℂ → ℂ}
  (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
  {z h : ℂ}
  (hz : z ∈ Metric.closedBall (0 : ℂ) r1)
  (hzh : z + h ∈ Metric.closedBall (0 : ℂ) r1)
  (hw : ((z + h).re : ℂ) + Complex.I * z.im ∈ Metric.closedBall (0 : ℂ) r1) :
  let w : ℂ := ((z + h).re : ℂ) + Complex.I * z.im
  (If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨w, hw⟩ - If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z, hz⟩)
    = (∫ t in z.re..w.re, f (t : ℂ))
      + Complex.I * (∫ τ in (0 : ℝ)..z.im, (f (w.re + Complex.I * τ) - f (z.re + Complex.I * τ))) := by
  intro w
  rw [def_If_w hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one hf hz hzh hw]
  rw [def_If_z hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one hf hz]
  have hw_re : w.re = (z + h).re := by simp [w]
  have hw_im : w.im = z.im := by simp [w]
  have step1 :
    ((∫ t in (0 : ℝ)..(z + h).re, f (t : ℂ))
        + Complex.I * (∫ τ in (0 : ℝ)..z.im, f (((z + h).re : ℂ) + Complex.I * τ)))
      - ((∫ t in (0 : ℝ)..z.re, f (t : ℂ))
        + Complex.I * (∫ τ in (0 : ℝ)..z.im, f ((z.re : ℂ) + Complex.I * τ)))
    = (∫ t in (0 : ℝ)..(z + h).re, f (t : ℂ)) - (∫ t in (0 : ℝ)..z.re, f (t : ℂ))
      + Complex.I * ((∫ τ in (0 : ℝ)..z.im, f (((z + h).re : ℂ) + Complex.I * τ))
        - (∫ τ in (0 : ℝ)..z.im, f ((z.re : ℂ) + Complex.I * τ))) := by ring
  rw [step1]
  have horizontal_integrable_zh : IntervalIntegrable (fun t : ℝ => f (t : ℂ)) volume (0 : ℝ) (z + h).re := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.comp hf.continuousOn Complex.continuous_ofReal.continuousOn
    intro t ht
    simp [Metric.mem_closedBall, dist_eq_norm, Complex.norm_real]
    have : ‖z + h‖ ≤ r1 := by simp [← dist_zero_right]; exact Metric.mem_closedBall.mp hzh
    have : |(z + h).re| ≤ ‖z + h‖ := Complex.abs_re_le_norm (z + h)
    have : |t| ≤ |(z + h).re| := abs_le_abs_of_mem_uIcc_zero ht
    linarith [le_of_lt hr1_lt_R]
  have horizontal_integrable_z : IntervalIntegrable (fun t : ℝ => f (t : ℂ)) volume (0 : ℝ) z.re := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.comp hf.continuousOn Complex.continuous_ofReal.continuousOn
    intro t ht
    simp [Metric.mem_closedBall, dist_eq_norm, Complex.norm_real]
    have : ‖z‖ ≤ r1 := by simp [← dist_zero_right]; exact Metric.mem_closedBall.mp hz
    have : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    have : |t| ≤ |z.re| := abs_le_abs_of_mem_uIcc_zero ht
    linarith [le_of_lt hr1_lt_R]
  have horizontal_eq :
    (∫ t in (0 : ℝ)..(z + h).re, f (t : ℂ)) - (∫ t in (0 : ℝ)..z.re, f (t : ℂ))
    = ∫ t in z.re..(z + h).re, f (t : ℂ) := by
    rw [← intervalIntegral.integral_interval_sub_left horizontal_integrable_zh horizontal_integrable_z]
  have vertical_integrable_zh : IntervalIntegrable (fun τ : ℝ => f (((z + h).re : ℂ) + Complex.I * τ)) volume (0 : ℝ) z.im := by
    rw [← hw_re, ← hw_im]
    exact vertical_intervalIntegrable_of_mem_ball hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one hf hw
  have vertical_integrable_z : IntervalIntegrable (fun τ : ℝ => f ((z.re : ℂ) + Complex.I * τ)) volume (0 : ℝ) z.im :=
    vertical_intervalIntegrable_of_mem_ball hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one hf hz
  have vertical_eq :
    (∫ τ in (0 : ℝ)..z.im, f (((z + h).re : ℂ) + Complex.I * τ))
      - (∫ τ in (0 : ℝ)..z.im, f ((z.re : ℂ) + Complex.I * τ))
    = ∫ τ in (0 : ℝ)..z.im, (f (((z + h).re : ℂ) + Complex.I * τ) - f ((z.re : ℂ) + Complex.I * τ)) := by
    rw [← intervalIntegral.integral_sub vertical_integrable_zh vertical_integrable_z]
  rw [horizontal_eq, vertical_eq, hw_re]
lemma algebraic_rearrangement_four_terms (a b c d : ℂ) :
    a - b + c - d = 0 → c - d = b - a := by
  intro h
  calc c - d
    = (a - b + c - d) - (a - b) := by ring
    _ = 0 - (a - b) := by rw [h]
    _ = -(a - b) := by ring
    _ = b - a := by ring
lemma real_between_as_convex_combination (b₁ b₂ t : ℝ)
  (h : (b₁ ≤ t ∧ t ≤ b₂) ∨ (b₂ ≤ t ∧ t ≤ b₁)) :
  ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ t = (1 - lam) * b₁ + lam * b₂ := by
  cases' le_total b₁ b₂ with h₁ h₂
  case inl =>
    have ht : b₁ ≤ t ∧ t ≤ b₂ := by
      cases' h with h_left h_right
      · exact h_left
      ·                                                                           
        exact ⟨le_trans h₁ h_right.1, le_trans h_right.2 h₁⟩
    by_cases heq : b₁ = b₂
    ·                                              
      use 0
      constructor
      · norm_num
      constructor
      · norm_num
      · rw [heq] at ht ⊢
        have : t = b₂ := le_antisymm ht.2 ht.1
        rw [this]
        ring
    ·                            
      have hlt : b₁ < b₂ := lt_of_le_of_ne h₁ heq
      let lam := (t - b₁) / (b₂ - b₁)
      use lam
      constructor
      ·           
        apply div_nonneg
        · linarith [ht.1]
        · linarith [hlt]
      constructor
      ·                              
        rw [div_le_iff₀]
        · linarith [ht.2]                                         
        · linarith [hlt]                 
      ·                                 
        unfold lam
        have h_nonzero : b₂ - b₁ ≠ 0 := ne_of_gt (sub_pos.2 hlt)
        field_simp [h_nonzero]; ring
  case inr =>
    have ht : b₂ ≤ t ∧ t ≤ b₁ := by
      cases' h with h_left h_right
      ·                                                                           
        exact ⟨le_trans h₂ h_left.1, le_trans h_left.2 h₂⟩
      · exact h_right
    by_cases heq : b₁ = b₂
    ·                                              
      use 0
      constructor
      · norm_num
      constructor
      · norm_num
      · rw [← heq] at ht ⊢
        have : t = b₁ := le_antisymm ht.2 ht.1
        rw [this, heq]
        ring
    ·                            
      have hlt : b₂ < b₁ := lt_of_le_of_ne h₂ (Ne.symm heq)
      let lam := (b₁ - t) / (b₁ - b₂)
      use lam
      constructor
      ·           
        apply div_nonneg
        · linarith [ht.2]                           
        · linarith [hlt]                 
      constructor
      ·                              
        rw [div_le_iff₀]
        · linarith [ht.1]                                         
        · linarith [hlt]                 
      ·                                 
        unfold lam
        have h_nonzero : b₁ - b₂ ≠ 0 := ne_of_gt (sub_pos.2 hlt)
        field_simp [h_nonzero]; ring
lemma convex_combination_mem_segment {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) (t : ℝ)
  (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
  (1 - t) • x + t • y ∈ segment ℝ x y := by
  use (1 - t), t
  constructor
  ·             
    linarith [h₁]
  constructor
  ·         
    exact h₀
  constructor
  ·                   
    ring
  ·                                             
    rfl
lemma vertical_line_in_segment (a : ℂ) (b₁ b₂ t : ℝ)
  (h : (b₁ ≤ t ∧ t ≤ b₂) ∨ (b₂ ≤ t ∧ t ≤ b₁)) :
  a + Complex.I * t ∈ segment ℝ (a + Complex.I * b₁) (a + Complex.I * b₂) := by
  obtain ⟨lam, h_lam_nonneg, h_lam_le_one, h_t_eq⟩ := real_between_as_convex_combination b₁ b₂ t h
  have h_convex : a + Complex.I * t = (1 - lam) • (a + Complex.I * b₁) + lam • (a + Complex.I * b₂) := by
    simp only [Complex.real_smul]
    rw [h_t_eq]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    rw [mul_add]
    ring
  rw [h_convex]
  exact convex_combination_mem_segment (a + Complex.I * b₁) (a + Complex.I * b₂) lam h_lam_nonneg h_lam_le_one
lemma horizontal_line_in_segment (a : ℝ) (b₁ b₂ t : ℝ)
  (h : (b₁ ≤ t ∧ t ≤ b₂) ∨ (b₂ ≤ t ∧ t ≤ b₁)) :
  (t : ℂ) + Complex.I * a ∈ segment ℝ ((b₁ : ℂ) + Complex.I * a) ((b₂ : ℂ) + Complex.I * a) := by
  obtain ⟨lam, h_lam_nonneg, h_lam_le_one, h_t_eq⟩ := real_between_as_convex_combination b₁ b₂ t h
  have h_convex : (t : ℂ) + Complex.I * a
      = (1 - lam) • ((b₁ : ℂ) + Complex.I * a) + lam • ((b₂ : ℂ) + Complex.I * a) := by
    simp only [Complex.real_smul]
    rw [h_t_eq]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  simpa [h_convex] using
    (convex_combination_mem_segment ((b₁ : ℂ) + Complex.I * a) ((b₂ : ℂ) + Complex.I * a) lam h_lam_nonneg h_lam_le_one)
lemma intervalIntegrable_of_continuousOn_range (f : ℂ → ℂ) (g : ℝ → ℂ) (a b : ℝ) (S : Set ℂ)
  (hf : ContinuousOn f S) (hg : Continuous g)
  (hrange : ∀ t ∈ Set.uIcc a b, g t ∈ S) :
  IntervalIntegrable (f ∘ g) volume a b := by
  have h_comp : ContinuousOn (f ∘ g) (Set.uIcc a b) := by
    apply ContinuousOn.comp hf (hg.continuousOn) hrange
  exact h_comp.intervalIntegrable
lemma intervalIntegrable_of_analyticOnNhd_of_endpoints_in_smaller_ball
  {r1 R : ℝ} (hr1_lt_R : r1 < R) {f : ℂ → ℂ}
  (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
  {a : ℂ} {b₁ b₂ : ℝ}
  (h₁ : ‖a + Complex.I * b₁‖ ≤ r1) (h₂ : ‖a + Complex.I * b₂‖ ≤ r1) :
  IntervalIntegrable (fun t => f (a + Complex.I * t)) volume b₁ b₂ := by
  apply intervalIntegrable_of_continuousOn_range f (fun t => a + Complex.I * ↑t) b₁ b₂ (Metric.closedBall (0 : ℂ) R)
  ·                                                                              
    exact AnalyticOnNhd.continuousOn hf
  ·                                               
    exact Continuous.add continuous_const (Continuous.mul continuous_const continuous_ofReal)
  ·                                                         
    intro t ht
    have h_in_r1 : ‖a + Complex.I * ↑t‖ ≤ r1 := by
      have h_segment : a + Complex.I * ↑t ∈ segment ℝ (a + Complex.I * b₁) (a + Complex.I * b₂) := by
        apply vertical_line_in_segment
        exact Set.mem_uIcc.mp ht
      have h₁_mem : a + Complex.I * b₁ ∈ Metric.closedBall (0 : ℂ) r1 := by
        rwa [Metric.mem_closedBall, dist_zero_right]
      have h₂_mem : a + Complex.I * b₂ ∈ Metric.closedBall (0 : ℂ) r1 := by
        rwa [Metric.mem_closedBall, dist_zero_right]
      have h_subset := (convex_closedBall (0 : ℂ) r1).segment_subset h₁_mem h₂_mem
      have h_in_ball := h_subset h_segment
      rwa [Metric.mem_closedBall, dist_zero_right] at h_in_ball
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans h_in_r1 (le_of_lt hr1_lt_R)
lemma cauchy_for_rectangles
    {r1 R R0 : ℝ}
    (_hr1_pos : 0 < r1) (hr1_lt_R : r1 < R) (_hR_lt_R0 : R < R0) (_hR0_lt_one : R0 < 1)
    {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
    {z w : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) r1)
    (hw : w ∈ Metric.closedBall (0 : ℂ) r1)
    (hzw : ((w.re : ℂ) + Complex.I * z.im) ∈ Metric.closedBall (0 : ℂ) r1)
    (hwz : ((z.re : ℂ) + Complex.I * w.im) ∈ Metric.closedBall (0 : ℂ) r1) :
    (∫ x in z.re..w.re, f ((x : ℂ) + Complex.I * (z.im)))
    - (∫ x in z.re..w.re, f ((x : ℂ) + Complex.I * (w.im)))
    + Complex.I * (∫ y in z.im..w.im, f ((w.re : ℂ) + Complex.I * y))
    - Complex.I * (∫ y in z.im..w.im, f ((z.re : ℂ) + Complex.I * y)) = 0 := by
  classical
  have hA : ((z.re : ℂ) + Complex.I * z.im) ∈ Metric.closedBall (0 : ℂ) r1 := by
    have hz_eq : z = (z.re : ℂ) + Complex.I * z.im := by
      exact (lem_wReIm z)
    rwa [← hz_eq]
  have hC : ((w.re : ℂ) + Complex.I * w.im) ∈ Metric.closedBall (0 : ℂ) r1 := by
    have hw_eq : w = (w.re : ℂ) + Complex.I * w.im := by
      exact (lem_wReIm w)
    rwa [← hw_eq]
  have h_left_in_ball : ∀ y ∈ Set.uIcc z.im w.im,
      ((z.re : ℂ) + Complex.I * (y : ℂ)) ∈ Metric.closedBall (0 : ℂ) r1 := by
    intro y hy
    have hseg : (z.re : ℂ) + Complex.I * (y : ℂ)
        ∈ segment ℝ ((z.re : ℂ) + Complex.I * z.im) ((z.re : ℂ) + Complex.I * w.im) := by
      simpa using vertical_line_in_segment (a := (z.re : ℂ)) (b₁ := z.im) (b₂ := w.im) (t := y)
        (h := Set.mem_uIcc.mp hy)
    exact (convex_closedBall (0 : ℂ) r1).segment_subset hA hwz hseg
  have h_right_in_ball : ∀ y ∈ Set.uIcc z.im w.im,
      ((w.re : ℂ) + Complex.I * (y : ℂ)) ∈ Metric.closedBall (0 : ℂ) r1 := by
    intro y hy
    have hseg : (w.re : ℂ) + Complex.I * (y : ℂ)
        ∈ segment ℝ ((w.re : ℂ) + Complex.I * z.im) ((w.re : ℂ) + Complex.I * w.im) := by
      simpa using vertical_line_in_segment (a := (w.re : ℂ)) (b₁ := z.im) (b₂ := w.im) (t := y)
        (h := Set.mem_uIcc.mp hy)
    exact (convex_closedBall (0 : ℂ) r1).segment_subset hzw hC hseg
  have h_point_in_ball : ∀ x ∈ Set.uIcc z.re w.re, ∀ y ∈ Set.uIcc z.im w.im,
      ((x : ℂ) + Complex.I * (y : ℂ)) ∈ Metric.closedBall (0 : ℂ) r1 := by
    intro x hx y hy
    have hL : ((z.re : ℂ) + Complex.I * (y : ℂ)) ∈ Metric.closedBall (0 : ℂ) r1 := h_left_in_ball y hy
    have hR' : ((w.re : ℂ) + Complex.I * (y : ℂ)) ∈ Metric.closedBall (0 : ℂ) r1 := h_right_in_ball y hy
    obtain ⟨lam, hlam0, hlam1, hx_eq⟩ := real_between_as_convex_combination z.re w.re x (Set.mem_uIcc.mp hx)
    have hseg_horiz : (x : ℂ) + Complex.I * (y : ℂ)
        ∈ segment ℝ ((z.re : ℂ) + Complex.I * (y : ℂ)) ((w.re : ℂ) + Complex.I * (y : ℂ)) := by
      have : (x : ℂ) + Complex.I * (y : ℂ)
          = (1 - lam) • ((z.re : ℂ) + Complex.I * (y : ℂ)) + lam • ((w.re : ℂ) + Complex.I * (y : ℂ)) := by
        simp only [Complex.real_smul]
        rw [hx_eq]
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      simpa [this] using
        (convex_combination_mem_segment ((z.re : ℂ) + Complex.I * (y : ℂ)) ((w.re : ℂ) + Complex.I * (y : ℂ)) lam hlam0 hlam1)
    exact (convex_closedBall (0 : ℂ) r1).segment_subset hL hR' hseg_horiz
  set S := ([[z.re, w.re]] ×ℂ [[z.im, w.im]])
  have hS_subset_r1 : S ⊆ Metric.closedBall (0 : ℂ) r1 := by
    intro p hp
    have hx : p.re ∈ [[z.re, w.re]] := hp.1
    have hy : p.im ∈ [[z.im, w.im]] := hp.2
    have : ((p.re : ℂ) + Complex.I * (p.im : ℂ)) ∈ Metric.closedBall (0 : ℂ) r1 :=
      h_point_in_ball p.re hx p.im hy
    have hp_eq : p = (p.re : ℂ) + Complex.I * (p.im : ℂ) := lem_wReIm p
    rwa [hp_eq]
  have hS_subset_R : S ⊆ Metric.closedBall (0 : ℂ) R :=
    fun p hp => (closedBall_mono_center0 (le_of_lt hr1_lt_R)) (hS_subset_r1 hp)
  have Hdiff : DifferentiableOn ℂ f S := by
    intro p hp
    have hpR : p ∈ Metric.closedBall (0 : ℂ) R := hS_subset_R hp
    exact (hf p hpR).differentiableAt.differentiableWithinAt
  simpa [smul_eq_mul, mul_comm] using
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w Hdiff
lemma cauchy_for_horizontal_strip
    {r1 R R0 : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R : r1 < R) (hR_lt_R0 : R < R0) (hR0_lt_one : R0 < 1)
    {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
    {z h : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) r1)
    (hzh : z + h ∈ Metric.closedBall (0 : ℂ) r1)
    (hw : ((z + h).re : ℂ) + Complex.I * z.im ∈ Metric.closedBall (0 : ℂ) r1) :
    (∫ t in z.re..(z + h).re, f (t : ℂ))
    - (∫ t in z.re..(z + h).re, f (t + Complex.I * z.im))
    + Complex.I * (∫ τ in (0 : ℝ)..z.im, f (((z + h).re : ℂ) + Complex.I * τ))
    - Complex.I * (∫ τ in (0 : ℝ)..z.im, f ((z.re : ℂ) + Complex.I * τ)) = 0 := by
  let z₀ : ℂ := (z.re : ℂ)
  let w₀ : ℂ := (z + h).re + Complex.I * z.im
  have hz₀ : z₀ ∈ Metric.closedBall (0 : ℂ) r1 := by
    have hz_norm : ‖z‖ ≤ r1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hzre_le : ‖(z.re : ℂ)‖ ≤ ‖z‖ := by
      rw [Complex.norm_real]
      exact Complex.abs_re_le_norm z
    have : ‖z₀‖ ≤ r1 := le_trans hzre_le hz_norm
    simpa [z₀, Metric.mem_closedBall, dist_eq_norm] using this
  have hw₀ : w₀ ∈ Metric.closedBall (0 : ℂ) r1 := hw
  have hzw : ((w₀.re : ℂ) + Complex.I * z₀.im) ∈ Metric.closedBall (0 : ℂ) r1 := by
    have h1 : ((w₀.re : ℂ) + Complex.I * z₀.im) = ((z + h).re : ℂ) := by
      simp [w₀, z₀, Complex.ofReal_im, mul_zero, add_zero]
    rw [h1]
    have h2 : ‖((z + h).re : ℂ)‖ ≤ ‖z + h‖ := by
      rw [Complex.norm_real]
      exact Complex.abs_re_le_norm (z + h)
    have h3 : ‖z + h‖ ≤ r1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hzh
    simpa [Metric.mem_closedBall, dist_eq_norm] using le_trans h2 h3
  have hwz : ((z₀.re : ℂ) + Complex.I * w₀.im) ∈ Metric.closedBall (0 : ℂ) r1 := by
    have h1 : ((z₀.re : ℂ) + Complex.I * w₀.im) = z := by
      simp [z₀, w₀, Complex.ofReal_re]
      exact (lem_wReIm z).symm
    rw [h1]
    exact hz
  have H := cauchy_for_rectangles (r1:=r1) (R:=R) (R0:=R0) hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one hf hz₀ hw₀ hzw hwz
  rw [(show z₀.re = z.re by simp [z₀])] at H
  rw [(show z₀.im = (0 : ℝ) by simp [z₀])] at H
  rw [(show w₀.re = (z + h).re by simp [w₀])] at H
  rw [(show w₀.im = z.im by simp [w₀])] at H
  convert! H using 1
  simp only [Complex.ofReal_zero, mul_zero, add_zero]
lemma integrability_from_cauchy_horizontal_strip
    {r1 R R0 : ℝ} (_hr1_pos : 0 < r1) (hr1_lt_R : r1 < R) (_hR_lt_R0 : R < R0) (_hR0_lt_one : R0 < 1)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
    {z h : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r1) (hzh : z + h ∈ Metric.closedBall (0 : ℂ) r1)
    (hw : ((z + h).re : ℂ) + Complex.I * z.im ∈ Metric.closedBall (0 : ℂ) r1) :
    IntervalIntegrable (fun τ => f (((z + h).re : ℂ) + Complex.I * τ)) volume (0 : ℝ) z.im ∧
    IntervalIntegrable (fun τ => f ((z.re : ℂ) + Complex.I * τ)) volume (0 : ℝ) z.im := by
  constructor
  ·                                                         
    apply intervalIntegrable_of_analyticOnNhd_of_endpoints_in_smaller_ball hr1_lt_R hf
    ·                                           
      simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.norm_real]
      rw [Metric.mem_closedBall, dist_zero_right] at hzh
      exact le_trans (Complex.abs_re_le_norm (z + h)) hzh
    ·                                              
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      exact hw
  ·                                                    
    apply intervalIntegrable_of_analyticOnNhd_of_endpoints_in_smaller_ball hr1_lt_R hf
    ·                                     
      simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.norm_real]
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      exact le_trans (Complex.abs_re_le_norm z) hz
    ·                                        
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [← lem_wReIm z]
      exact hz
lemma cauchy_rearrangement_step1
    {r1 R R0 : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R : r1 < R) (hR_lt_R0 : R < R0) (hR0_lt_one : R0 < 1)
    {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
    {z h : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) r1)
    (hzh : z + h ∈ Metric.closedBall (0 : ℂ) r1)
    (hw : ((z + h).re : ℂ) + Complex.I * z.im ∈ Metric.closedBall (0 : ℂ) r1) :
    Complex.I * (∫ τ in (0 : ℝ)..z.im, (f (((z + h).re : ℂ) + Complex.I * τ) - f ((z.re : ℂ) + Complex.I * τ)))
      = (∫ t in z.re..(z + h).re, f (t + Complex.I * z.im)) - (∫ t in z.re..(z + h).re, f (t : ℂ)) := by
  have H := cauchy_for_horizontal_strip hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one hf hz hzh hw
  have integrable := integrability_from_cauchy_horizontal_strip hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one hf hz hzh hw
  have rearrange := algebraic_rearrangement_four_terms
    (∫ t in z.re..(z + h).re, f (t : ℂ))
    (∫ t in z.re..(z + h).re, f (t + Complex.I * z.im))
    (Complex.I * (∫ τ in (0 : ℝ)..z.im, f (((z + h).re : ℂ) + Complex.I * τ)))
    (Complex.I * (∫ τ in (0 : ℝ)..z.im, f ((z.re : ℂ) + Complex.I * τ)))
    H
  have vertical_linearity :
    Complex.I * (∫ τ in (0 : ℝ)..z.im, f (((z + h).re : ℂ) + Complex.I * τ))
    - Complex.I * (∫ τ in (0 : ℝ)..z.im, f ((z.re : ℂ) + Complex.I * τ))
    = Complex.I * (∫ τ in (0 : ℝ)..z.im, (f (((z + h).re : ℂ) + Complex.I * τ) - f ((z.re : ℂ) + Complex.I * τ))) := by
    rw [← mul_sub]
    rw [← intervalIntegral.integral_sub integrable.1 integrable.2]
  rw [← vertical_linearity]
  exact rearrange
lemma diff_If_w_z
    {r1 R R0 : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R : r1 < R) (hR_lt_R0 : R < R0) (hR0_lt_one : R0 < 1)
    {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
    {z h : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) r1)
    (hzh : z + h ∈ Metric.closedBall (0 : ℂ) r1)
    (hw : ((z + h).re : ℂ) + Complex.I * z.im ∈ Metric.closedBall (0 : ℂ) r1) :
    let w : ℂ := ((z + h).re : ℂ) + Complex.I * z.im
    If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨w, hw⟩
      - If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z, hz⟩
      = (∫ t in z.re..(z + h).re, f (t + Complex.I * z.im)) := by
  have initial_form := diff_If_w_z_initial_form hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one hf hz hzh hw
  have rearrange_step := cauchy_rearrangement_step1 hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one hf hz hzh hw
  have w_re_eq : (((z + h).re : ℂ) + Complex.I * z.im).re = (z + h).re := by
    simp [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
  simp_rw [initial_form, w_re_eq, rearrange_step]
  ring
lemma If_difference_is_L_path_integral
    {r1 R R0 : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R : r1 < R) (hR_lt_R0 : R < R0) (hR0_lt_one : R0 < 1)
    {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
    {z h : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) r1)
    (hzh : z + h ∈ Metric.closedBall (0 : ℂ) r1)
    (hw : ((z + h).re : ℂ) + Complex.I * z.im ∈ Metric.closedBall (0 : ℂ) r1) :
    (If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z + h, hzh⟩
     - If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z, hz⟩)
    = (∫ t in z.re..(z + h).re, f (t + Complex.I * z.im))
      + Complex.I * (∫ τ in z.im..(z + h).im, f (((z + h).re : ℂ) + Complex.I * τ)) := by
  let w : ℂ := ((z + h).re : ℂ) + Complex.I * z.im
  calc If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z + h, hzh⟩
       - If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z, hz⟩
     = (If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z + h, hzh⟩
        - If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨w, hw⟩)
       + (If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨w, hw⟩
          - If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z, hz⟩) := by ring
     _ = Complex.I * (∫ τ in z.im..(z + h).im, f (((z + h).re : ℂ) + Complex.I * τ))
       + (∫ t in z.re..(z + h).re, f (t + Complex.I * z.im)) := by
       rw [diff_If_zh_w hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one hf hz hzh hw,
           diff_If_w_z hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one hf hz hzh hw]
     _ = (∫ t in z.re..(z + h).re, f (t + Complex.I * z.im))
       + Complex.I * (∫ τ in z.im..(z + h).im, f (((z + h).re : ℂ) + Complex.I * τ)) := by ring
lemma If_diff_add_sub_identity
    {r1 R R0 : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R : r1 < R) (hR_lt_R0 : R < R0) (hR0_lt_one : R0 < 1)
    {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
    {z h : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) r1)
    (hzh : z + h ∈ Metric.closedBall (0 : ℂ) r1)
    (hw : ((z + h).re : ℂ) + Complex.I * z.im ∈ Metric.closedBall (0 : ℂ) r1) :
    (If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z + h, hzh⟩
     - If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z, hz⟩)
    =
    (∫ t in z.re..(z + h).re, (f (t + Complex.I * z.im) - f z) + f z)
    + Complex.I * (∫ τ in z.im..(z + h).im, (f (((z + h).re : ℂ) + Complex.I * τ) - f z) + f z) := by
  have H :=
    If_difference_is_L_path_integral (hr1_pos) (hr1_lt_R) (hR_lt_R0) (hR0_lt_one) hf hz hzh hw
  simpa [add_comm, add_left_comm, add_assoc, sub_eq_add_neg] using H
lemma intervalIntegrable_of_analyticOnNhd_of_horizontal_endpoints_in_smaller_ball
  {r1 R : ℝ} (hr1_lt_R : r1 < R) {f : ℂ → ℂ}
  (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
  {im_part : ℝ} {a b : ℝ}
  (h₁ : ‖(a : ℂ) + Complex.I * im_part‖ ≤ r1) (h₂ : ‖(b : ℂ) + Complex.I * im_part‖ ≤ r1) :
  IntervalIntegrable (fun t => f ((t : ℂ) + Complex.I * im_part)) volume a b := by
  apply intervalIntegrable_of_continuousOn_range f (fun t => (t : ℂ) + Complex.I * im_part) a b (Metric.closedBall (0 : ℂ) R)
  ·                                                                              
    exact AnalyticOnNhd.continuousOn hf
  ·                                                                     
    exact Continuous.add continuous_ofReal continuous_const
  ·                                                         
    intro t ht
    have h_in_r1 : ‖(t : ℂ) + Complex.I * im_part‖ ≤ r1 := by
      have h_segment : (t : ℂ) + Complex.I * im_part ∈ segment ℝ ((a : ℂ) + Complex.I * im_part) ((b : ℂ) + Complex.I * im_part) := by
        obtain ⟨lam, h_lam_nonneg, h_lam_le_one, h_t_eq⟩ := real_between_as_convex_combination a b t (Set.mem_uIcc.mp ht)
        have h_convex : (t : ℂ) + Complex.I * im_part = (1 - lam) • ((a : ℂ) + Complex.I * im_part) + lam • ((b : ℂ) + Complex.I * im_part) := by
          simp only [Complex.real_smul]
          rw [h_t_eq]
          simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
          ring
        rw [h_convex]
        exact convex_combination_mem_segment ((a : ℂ) + Complex.I * im_part) ((b : ℂ) + Complex.I * im_part) lam h_lam_nonneg h_lam_le_one
      have h₁_mem : (a : ℂ) + Complex.I * im_part ∈ Metric.closedBall (0 : ℂ) r1 := by
        rwa [Metric.mem_closedBall, dist_zero_right]
      have h₂_mem : (b : ℂ) + Complex.I * im_part ∈ Metric.closedBall (0 : ℂ) r1 := by
        rwa [Metric.mem_closedBall, dist_zero_right]
      have h_subset := (convex_closedBall (0 : ℂ) r1).segment_subset h₁_mem h₂_mem
      have h_in_ball := h_subset h_segment
      rwa [Metric.mem_closedBall, dist_zero_right] at h_in_ball
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans h_in_r1 (le_of_lt hr1_lt_R)
lemma If_diff_linearity
    {r1 R R0 : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R : r1 < R) (hR_lt_R0 : R < R0) (hR0_lt_one : R0 < 1)
    {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
    {z h : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) r1)
    (hzh : z + h ∈ Metric.closedBall (0 : ℂ) r1)
    (hw : ((z + h).re : ℂ) + Complex.I * z.im ∈ Metric.closedBall (0 : ℂ) r1) :
    (If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z + h, hzh⟩
     - If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z, hz⟩)
    =
    ((∫ t in z.re..(z + h).re, (f (t + Complex.I * z.im) - f z))
     + (∫ _t in z.re..(z + h).re, f z))
    + Complex.I *
      ((∫ τ in z.im..(z + h).im, (f (((z + h).re : ℂ) + Complex.I * τ) - f z))
       + (∫ _τ in z.im..(z + h).im, f z)) := by
  have H := If_diff_add_sub_identity hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one hf hz hzh hw
  have hz_norm : ‖z‖ ≤ r1 := by rwa [Metric.mem_closedBall, dist_zero_right] at hz
  have hzh_norm : ‖z + h‖ ≤ r1 := by rwa [Metric.mem_closedBall, dist_zero_right] at hzh
  have hw_norm : ‖((z + h).re : ℂ) + Complex.I * z.im‖ ≤ r1 := by
    rwa [Metric.mem_closedBall, dist_zero_right] at hw
  have h_z_eq : z = (z.re : ℂ) + Complex.I * z.im := lem_wReIm z
  have h_zh_eq : z + h = ((z + h).re : ℂ) + Complex.I * (z + h).im := lem_wReIm (z + h)
  have hz_endpoint : ‖(z.re : ℂ) + Complex.I * z.im‖ ≤ r1 := by rwa [← h_z_eq]
  have h_horiz_integrable := intervalIntegrable_of_analyticOnNhd_of_horizontal_endpoints_in_smaller_ball
    hr1_lt_R hf hz_endpoint hw_norm
  have hzh_endpoint : ‖((z + h).re : ℂ) + Complex.I * (z + h).im‖ ≤ r1 := by rwa [← h_zh_eq]
  have h_vert_integrable := intervalIntegrable_of_analyticOnNhd_of_endpoints_in_smaller_ball
    hr1_lt_R hf hw_norm hzh_endpoint
  have h_const_horiz : IntervalIntegrable (fun _ => f z) volume z.re (z + h).re := intervalIntegrable_const
  have h_const_vert : IntervalIntegrable (fun _ => f z) volume z.im (z + h).im := intervalIntegrable_const
  have h_diff_horiz : IntervalIntegrable (fun t => f (t + Complex.I * z.im) - f z) volume z.re (z + h).re :=
    IntervalIntegrable.sub h_horiz_integrable h_const_horiz
  have h_diff_vert : IntervalIntegrable (fun τ => f (((z + h).re : ℂ) + Complex.I * τ) - f z) volume z.im (z + h).im :=
    IntervalIntegrable.sub h_vert_integrable h_const_vert
  have h1 : ∫ t in z.re..(z + h).re, ((f (t + Complex.I * z.im) - f z) + f z) =
           (∫ t in z.re..(z + h).re, (f (t + Complex.I * z.im) - f z)) + (∫ t in z.re..(z + h).re, f z) :=
    intervalIntegral.integral_add h_diff_horiz h_const_horiz
  have h2 : ∫ τ in z.im..(z + h).im, ((f (((z + h).re : ℂ) + Complex.I * τ) - f z) + f z) =
           (∫ τ in z.im..(z + h).im, (f (((z + h).re : ℂ) + Complex.I * τ) - f z)) + (∫ τ in z.im..(z + h).im, f z) :=
    intervalIntegral.integral_add h_diff_vert h_const_vert
  rw [H, h1, h2, mul_add]
lemma integral_of_constant_over_L_path
    {r1 R R0 : ℝ}
    (_hr1_pos : 0 < r1) (_hr1_lt_R : r1 < R) (_hR_lt_R0 : R < R0) (_hR0_lt_one : R0 < 1)
    {f : ℂ → ℂ}
    (_hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
    {z h : ℂ}
    (_hz : z ∈ Metric.closedBall (0 : ℂ) r1)
    (_hzh : z + h ∈ Metric.closedBall (0 : ℂ) r1) :
    (∫ _t in z.re..(z + h).re, f z) + Complex.I * (∫ _τ in z.im..(z + h).im, f z)
      = f z * h := by
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const]
  rw [Complex.add_re, Complex.add_im]
  simp only [add_sub_cancel_left]
  rw [Complex.real_smul, Complex.real_smul]
  rw [← mul_assoc]
  rw [← add_mul]
  rw [mul_comm Complex.I (↑h.im)]
  rw [Complex.re_add_im h]
  rw [mul_comm]
noncomputable def Err
    {r1 R R0 : ℝ}
    (_hr1_pos : 0 < r1) (_hr1_lt_R : r1 < R) (_hR_lt_R0 : R < R0) (_hR0_lt_one : R0 < 1)
    (f : ℂ → ℂ)
    (_hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
    (z h : ℂ) : ℂ :=
  (∫ t in z.re..(z + h).re, (f (t + Complex.I * z.im) - f z))
  + Complex.I * (∫ τ in z.im..(z + h).im, (f (((z + h).re : ℂ) + Complex.I * τ) - f z))
lemma If_diff_decomposition_final
    {r1 R R0 : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R : r1 < R) (hR_lt_R0 : R < R0) (hR0_lt_one : R0 < 1)
    {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
    {z h : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) r1)
    (hzh : z + h ∈ Metric.closedBall (0 : ℂ) r1)
    (hw : ((z + h).re : ℂ) + Complex.I * z.im ∈ Metric.closedBall (0 : ℂ) r1) :
    (If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z + h, hzh⟩
     - If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z, hz⟩)
    = f z * h
      + Err hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf z h := by
  have H :=
    If_diff_linearity (hr1_pos) (hr1_lt_R) (hR_lt_R0) (hR0_lt_one)
      (f := f) (hf := hf)
      (z := z) (h := h)
      (hz := hz) (hzh := hzh) (hw := hw)
  let A : ℂ := ∫ t in z.re..(z + h).re, f (t + Complex.I * z.im) - f z
  let B : ℂ := ∫ t in z.re..(z + h).re, f z
  let C : ℂ := ∫ τ in z.im..(z + h).im, f (((z + h).re : ℂ) + Complex.I * τ) - f z
  let D : ℂ := ∫ τ in z.im..(z + h).im, f z
  have hH' : (If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z + h, hzh⟩
     - If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z, hz⟩)
     = (A + B) + Complex.I * (C + D) := by
    simpa [A, B, C, D, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using H
  have hsplit : (A + B) + Complex.I * (C + D)
      = (A + Complex.I * C) + (B + Complex.I * D) := by ring
  have hH'' : (If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z + h, hzh⟩
     - If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z, hz⟩)
     = (A + Complex.I * C) + (B + Complex.I * D) := by
    simpa [hsplit] using hH'
  have hBD : (B + Complex.I * D) = f z * h := by
    simpa [B, D] using
      integral_of_constant_over_L_path (r1:=r1) (R:=R) (R0:=R0) hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one hf hz hzh
  have hH''' : (If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z + h, hzh⟩
     - If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z, hz⟩)
     = (A + Complex.I * C) + f z * h := by
    simpa [hBD] using hH''
  have hH4 : (If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z + h, hzh⟩
     - If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z, hz⟩)
     = Err hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf z h + f z * h := by
    simpa [Err, A, C, add_comm, add_left_comm, add_assoc] using hH'''
  simpa [Err, add_comm, add_left_comm, add_assoc] using hH4
noncomputable def S_horiz (z h : ℂ) (f : ℂ → ℂ) : ℝ :=
  sSup {r | ∃ t ∈ Set.uIcc z.re (z + h).re,
        r = ‖f (t + Complex.I * z.im) - f z‖}
noncomputable def S_vert (z h : ℂ) (f : ℂ → ℂ) : ℝ :=
  sSup {r | ∃ τ ∈ Set.uIcc z.im (z + h).im,
        r = ‖f (((z + h).re : ℂ) + Complex.I * τ) - f z‖}
noncomputable def S_max (z h : ℂ) (f : ℂ → ℂ) : ℝ :=
  max (S_horiz z h f) (S_vert z h f)
lemma bound_on_Err
    {r1 R R0 : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R : r1 < R) (hR_lt_R0 : R < R0) (hR0_lt_one : R0 < 1)
    {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
    {z h : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) r1)
  (hzh : z + h ∈ Metric.closedBall (0 : ℂ) r1)
  (hw : ((z + h).re : ℂ) + Complex.I * z.im ∈ Metric.closedBall (0 : ℂ) r1) :
  ‖Err hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf z h‖
      ≤ |h.re| * S_max z h f + |h.im| * S_max z h f := by
  unfold Err
  have hsplit :
      ‖(∫ t in z.re..(z + h).re, (f (t + Complex.I * z.im) - f z))
        + Complex.I * (∫ τ in z.im..(z + h).im, (f (((z + h).re : ℂ) + Complex.I * τ) - f z))‖
      ≤ ‖∫ t in z.re..(z + h).re, (f (t + Complex.I * z.im) - f z)‖
        + ‖Complex.I * (∫ τ in z.im..(z + h).im, (f (((z + h).re : ℂ) + Complex.I * τ) - f z))‖ :=
    norm_add_le _ _
  have hI : ‖Complex.I‖ = (1 : ℝ) := by simp
  have hvertnorm :
      ‖Complex.I * (∫ τ in z.im..(z + h).im, (f (((z + h).re : ℂ) + Complex.I * τ) - f z))‖
        = ‖∫ τ in z.im..(z + h).im, (f (((z + h).re : ℂ) + Complex.I * τ) - f z)‖ := by
    simp [hI, one_mul]
  set SH : Set ℝ := {r | ∃ t ∈ Set.uIcc z.re (z + h).re,
      r = ‖f (t + Complex.I * z.im) - f z‖}
  have hbdd_SH : BddAbove SH := by
    classical
    have hK : IsCompact (Set.uIcc z.re (z + h).re) := isCompact_uIcc
    let γ : ℝ → ℂ := fun t => (t : ℂ) + Complex.I * z.im
    have hγ_cont : Continuous γ := by
      convert! (Complex.continuous_ofReal.add (continuous_const (y := Complex.I * (z.im : ℂ)))) using 1
    have hz_mem : ((z.re : ℂ) + Complex.I * z.im) ∈ Metric.closedBall (0 : ℂ) r1 := by
      simp only [Metric.mem_closedBall, dist_zero_right]
      rw [show (z.re : ℂ) + Complex.I * z.im = z.re + z.im * Complex.I by ring]
      rw [Complex.re_add_im]
      rwa [Metric.mem_closedBall, dist_zero_right] at hz
    have hw_mem : (((z + h).re : ℂ) + Complex.I * z.im) ∈ Metric.closedBall (0 : ℂ) r1 := by
      simpa [Metric.mem_closedBall, Complex.dist_eq, sub_zero] using hw
    have hseg_subset :
        (γ '' Set.uIcc z.re (z + h).re) ⊆ Metric.closedBall (0 : ℂ) r1 := by
      intro w hwim
      rcases hwim with ⟨t, ht, rfl⟩
      have hseg : ((t : ℂ) + Complex.I * z.im)
          ∈ segment ℝ ((z.re : ℂ) + Complex.I * z.im)
                          (((z + h).re : ℂ) + Complex.I * z.im) := by
        have := horizontal_line_in_segment (a := z.im) (b₁ := z.re) (b₂ := (z + h).re)
          (t := t) (by simpa [Set.mem_uIcc] using ht)
        simpa using this
      have hz_in : ((z.re : ℂ) + Complex.I * z.im) ∈ Metric.closedBall (0 : ℂ) r1 := hz_mem
      have hw_in : (((z + h).re : ℂ) + Complex.I * z.im) ∈ Metric.closedBall (0 : ℂ) r1 := hw_mem
      have hsubset := (convex_closedBall (0 : ℂ) r1).segment_subset hz_in hw_in
      have hw' := hsubset hseg
      simpa [Metric.mem_closedBall, dist_zero_right] using hw'
    have hf_cont : ContinuousOn f (Metric.closedBall (0 : ℂ) R) := hf.continuousOn
    have hmaps : Set.MapsTo γ (Set.uIcc z.re (z + h).re) (Metric.closedBall (0 : ℂ) R) := by
      intro t ht
      have himg_r1 : γ t ∈ Metric.closedBall (0 : ℂ) r1 := by
        exact hseg_subset (Set.mem_image_of_mem _ ht)
      exact (closedBall_mono_center0 (le_of_lt hr1_lt_R)) himg_r1
    have hcont_on : ContinuousOn (fun t => f (γ t)) (Set.uIcc z.re (z + h).re) := by
      convert (ContinuousOn.comp (hf_cont) (hγ_cont.continuousOn) hmaps) using 1; rfl
    have hψ : Continuous (fun w : ℂ => ‖w - f z‖) :=
      (continuous_id.sub continuous_const).norm
    have hR_cont : ContinuousOn (fun t => ‖f (γ t) - f z‖) (Set.uIcc z.re (z + h).re) := by
      have h_cont_sub : ContinuousOn (fun t => f (γ t) - f z) (Set.uIcc z.re (z + h).re) :=
        hcont_on.sub continuousOn_const
      exact h_cont_sub.norm
    have himage_compact : IsCompact ((fun t => ‖f (γ t) - f z‖) '' Set.uIcc z.re (z + h).re) :=
      IsCompact.image_of_continuousOn hK hR_cont
    have hSH_eq : SH = (fun t => ‖f (γ t) - f z‖) '' Set.uIcc z.re (z + h).re := by
      ext r; constructor
      · intro hr; rcases hr with ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
      · intro hr; rcases hr with ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
    have : BddAbove ((fun t => ‖f (γ t) - f z‖) '' Set.uIcc z.re (z + h).re) :=
      himage_compact.bddAbove
    simpa [hSH_eq] using this
  set SV : Set ℝ := {r | ∃ τ ∈ Set.uIcc z.im (z + h).im,
      r = ‖f (((z + h).re : ℂ) + Complex.I * τ) - f z‖}
  have hbdd_SV : BddAbove SV := by
    classical
    have hK : IsCompact (Set.uIcc z.im (z + h).im) := isCompact_uIcc
    let γv : ℝ → ℂ := fun τ => ((z + h).re : ℂ) + Complex.I * τ
    have hγv_cont : Continuous γv := by
      have hmul : Continuous (fun τ : ℝ => Complex.I * (τ : ℂ)) := by
        exact continuous_const.mul Complex.continuous_ofReal
      simp only [γv]
      exact continuous_const.add hmul
    have hw_mem' : (((z + h).re : ℂ) + Complex.I * z.im) ∈ Metric.closedBall (0 : ℂ) r1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hzh_mem : (((z + h).re : ℂ) + Complex.I * (z + h).im) ∈ Metric.closedBall (0 : ℂ) r1 := by
      simp only [Metric.mem_closedBall, dist_zero_right]
      rw [show ((z + h).re : ℂ) + Complex.I * (z + h).im = (z + h).re + (z + h).im * Complex.I by ring]
      rw [Complex.re_add_im]
      rwa [Metric.mem_closedBall, dist_zero_right] at hzh
    have hseg_subset :
        (γv '' Set.uIcc z.im (z + h).im) ⊆ Metric.closedBall (0 : ℂ) r1 := by
      intro w hwim; rcases hwim with ⟨τ, hτ, rfl⟩
      have hseg : (((z + h).re : ℂ) + Complex.I * τ)
          ∈ segment ℝ (((z + h).re : ℂ) + Complex.I * z.im)
                          (((z + h).re : ℂ) + Complex.I * (z + h).im) := by
        have := vertical_line_in_segment (((z + h).re : ℂ)) (b₁ := z.im) (b₂ := (z + h).im) (t := τ)
          (by simpa [Set.mem_uIcc] using hτ)
        simpa using this
      have hz_in := hw_mem'
      have hw_in := hzh_mem
      have hsubset := (convex_closedBall (0 : ℂ) r1).segment_subset hz_in hw_in
      have hw' := hsubset hseg
      simp only [Metric.mem_closedBall, dist_zero_right] at hw'
      rwa [Metric.mem_closedBall, dist_zero_right]
    have hmaps : Set.MapsTo γv (Set.uIcc z.im (z + h).im) (Metric.closedBall (0 : ℂ) R) := by
      intro τ hτ; have : γv τ ∈ Metric.closedBall (0 : ℂ) r1 := hseg_subset (Set.mem_image_of_mem _ hτ)
      exact (closedBall_mono_center0 (le_of_lt hr1_lt_R)) this
    have hf_cont : ContinuousOn f (Metric.closedBall (0 : ℂ) R) := hf.continuousOn
    have hcont_on : ContinuousOn (fun τ => f (γv τ)) (Set.uIcc z.im (z + h).im) := by
      convert (ContinuousOn.comp (hf_cont) (hγv_cont.continuousOn) hmaps) using 1; rfl
    have hψ : Continuous (fun w : ℂ => ‖w - f z‖) :=
      (continuous_id.sub continuous_const).norm
    have hR_cont : ContinuousOn (fun τ => ‖f (γv τ) - f z‖) (Set.uIcc z.im (z + h).im) := by
      have h1 : ContinuousOn (fun τ => f (γv τ) - f z) (Set.uIcc z.im (z + h).im) := by
        exact hcont_on.sub continuousOn_const
      exact h1.norm
    have himage_compact : IsCompact ((fun τ => ‖f (γv τ) - f z‖) '' Set.uIcc z.im (z + h).im) :=
      IsCompact.image_of_continuousOn hK hR_cont
    have hSV_eq : SV = (fun τ => ‖f (γv τ) - f z‖) '' Set.uIcc z.im (z + h).im := by
      ext r; constructor
      · intro hr; rcases hr with ⟨τ, hτ, rfl⟩; exact ⟨τ, hτ, rfl⟩
      · intro hr; rcases hr with ⟨τ, hτ, rfl⟩; exact ⟨τ, hτ, rfl⟩
    have : BddAbove ((fun τ => ‖f (γv τ) - f z‖) '' Set.uIcc z.im (z + h).im) :=
      himage_compact.bddAbove
    simpa [hSV_eq] using this
  have hC_horiz : ∀ t ∈ Set.uIcc z.re (z + h).re,
      ‖(f (t + Complex.I * z.im) - f z)‖ ≤ S_horiz z h f := by
    intro t ht
    have hx : ‖f (t + Complex.I * z.im) - f z‖ ∈ SH := ⟨t, ht, rfl⟩
    have : S_horiz z h f = sSup SH := rfl
    simpa [this] using (le_csSup hbdd_SH hx)
  have hC_vert : ∀ τ ∈ Set.uIcc z.im (z + h).im,
      ‖(f (((z + h).re : ℂ) + Complex.I * τ) - f z)‖ ≤ S_vert z h f := by
    intro τ hτ
    have hx : ‖f (((z + h).re : ℂ) + Complex.I * τ) - f z‖ ∈ SV := ⟨τ, hτ, rfl⟩
    have : S_vert z h f = sSup SV := rfl
    simpa [this] using (le_csSup hbdd_SV hx)
  have hH : ‖∫ t in z.re..(z + h).re, (f (t + Complex.I * z.im) - f z)‖
            ≤ |(z + h).re - z.re| * S_horiz z h f := by
    have h_bound : ∀ t, t ∈ [[z.re, (z + h).re]] → ‖f (↑t + Complex.I * ↑z.im) - f z‖ ≤ S_horiz z h f := by
      intro t ht; exact hC_horiz t ht
    have h_int : ∀ t ∈ Ι z.re (z + h).re, ‖f (↑t + Complex.I * ↑z.im) - f z‖ ≤ S_horiz z h f := by
      intro t ht
      have ht_uIcc : t ∈ Set.uIcc z.re (z + h).re := by
        exact Set.uIoc_subset_uIcc ht
      exact h_bound t ht_uIcc
    have := intervalIntegral.norm_integral_le_of_norm_le_const h_int
    convert! this using 1
    ring
  have hV : ‖∫ τ in z.im..(z + h).im, (f (((z + h).re : ℂ) + Complex.I * τ) - f z)‖
            ≤ |(z + h).im - z.im| * S_vert z h f := by
    have h_bound : ∀ τ, τ ∈ [[z.im, (z + h).im]] → ‖f (↑(z + h).re + Complex.I * ↑τ) - f z‖ ≤ S_vert z h f := by
      intro τ hτ; exact hC_vert τ hτ
    have h_int : ∀ τ ∈ Ι z.im (z + h).im, ‖f (↑(z + h).re + Complex.I * ↑τ) - f z‖ ≤ S_vert z h f := by
      intro τ hτ
      have hτ_uIcc : τ ∈ Set.uIcc z.im (z + h).im := by
        exact Set.uIoc_subset_uIcc hτ
      exact h_bound τ hτ_uIcc
    have := intervalIntegral.norm_integral_le_of_norm_le_const h_int
    rwa [mul_comm] at this
  have hre' : (z + h).re - z.re = h.re := by
    simp [Complex.add_re]
  have him' : (z + h).im - z.im = h.im := by
    simp [Complex.add_im]
  have hre : |(z + h).re - z.re| = |h.re| := by simp
  have him : |(z + h).im - z.im| = |h.im| := by simp
  have hH' : ‖∫ t in z.re..(z + h).re, (f (t + Complex.I * z.im) - f z)‖
                ≤ |h.re| * S_max z h f := by
    have : S_horiz z h f ≤ S_max z h f := by exact le_max_left _ _
    have hH_rewritten : ‖∫ t in z.re..(z + h).re, (f (t + Complex.I * z.im) - f z)‖ ≤ |h.re| * S_horiz z h f := by
      rwa [hre] at hH
    have h_bound := mul_le_mul_of_nonneg_left this (abs_nonneg (h.re))
    exact le_trans hH_rewritten h_bound
  have hV' : ‖∫ τ in z.im..(z + h).im, (f (((z + h).re : ℂ) + Complex.I * τ) - f z)‖
                ≤ |h.im| * S_max z h f := by
    have : S_vert z h f ≤ S_max z h f := by exact le_max_right _ _
    have hV_rewritten : ‖∫ τ in z.im..(z + h).im, (f (((z + h).re : ℂ) + Complex.I * τ) - f z)‖ ≤ |h.im| * S_vert z h f := by
      rwa [him] at hV
    have h_bound := mul_le_mul_of_nonneg_left this (abs_nonneg (h.im))
    exact le_trans hV_rewritten h_bound
  have :=
    calc
      ‖(∫ t in z.re..(z + h).re, (f (t + Complex.I * z.im) - f z))
        + Complex.I * (∫ τ in z.im..(z + h).im, (f (((z + h).re : ℂ) + Complex.I * τ) - f z))‖
          ≤ ‖∫ t in z.re..(z + h).re, (f (t + Complex.I * z.im) - f z)‖
            + ‖Complex.I * (∫ τ in z.im..(z + h).im, (f (((z + h).re : ℂ) + Complex.I * τ) - f z))‖ := hsplit
      _ = ‖∫ t in z.re..(z + h).re, (f (t + Complex.I * z.im) - f z)‖
            + ‖∫ τ in z.im..(z + h).im, (f (((z + h).re : ℂ) + Complex.I * τ) - f z)‖ := by simp
      _ ≤ |h.re| * S_max z h f + |h.im| * S_max z h f := add_le_add hH' hV'
  simpa [Err] using this
lemma S_horiz_nonneg (z h : ℂ) (f : ℂ → ℂ) : 0 ≤ S_horiz z h f := by
  unfold S_horiz
  apply Real.sSup_nonneg
  intro r hr; rcases hr with ⟨t, ht, rfl⟩; exact norm_nonneg _
lemma S_max_nonneg (z h : ℂ) (f : ℂ → ℂ) : 0 ≤ S_max z h f := by
  unfold S_max
  have h1 : 0 ≤ S_horiz z h f := S_horiz_nonneg z h f
  exact le_trans h1 (le_max_left _ _)
lemma bound_on_Err_ratio
    {r1 R R0 : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R : r1 < R) (hR_lt_R0 : R < R0) (hR0_lt_one : R0 < 1)
    {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
    {z h : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) r1)
    (hzh : z + h ∈ Metric.closedBall (0 : ℂ) r1)
    (hw : ((z + h).re : ℂ) + Complex.I * z.im ∈ Metric.closedBall (0 : ℂ) r1)
    (hh : h ≠ 0) :
    ‖Err hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf z h / h‖ ≤ 2 * S_max z h f := by
  have h_abs_eq : ‖Err hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf z h / h‖ = ‖Err hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf z h / h‖ := rfl
  have h1 := bound_on_Err hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one hf hz hzh hw
  rw [← add_mul] at h1
  have h_norm_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have h2 : ‖Err hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf z h‖ / ‖h‖ ≤
            (|h.re| + |h.im|) * S_max z h f / ‖h‖ := by
    exact div_le_div_of_nonneg_right h1 (le_of_lt h_norm_pos)
  rw [← norm_div] at h2
  have h2' : ‖Err hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf z h / h‖ ≤
             (|h.re| + |h.im|) / ‖h‖ * S_max z h f := by
    rw [← div_mul_eq_mul_div] at h2
    exact h2
  have h3 : |h.re| + |h.im| ≤ 2 * ‖h‖ := by
    calc |h.re| + |h.im|
      ≤ ‖h‖ + ‖h‖ := add_le_add (Complex.abs_re_le_norm h) (Complex.abs_im_le_norm h)
      _ = 2 * ‖h‖ := by ring
  have h4 : (|h.re| + |h.im|) / ‖h‖ ≤ 2 := by
    rw [div_le_iff₀ h_norm_pos]
    exact h3
  calc ‖Err hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf z h / h‖
    ≤ (|h.re| + |h.im|) / ‖h‖ * S_max z h f := h2'
    _ ≤ 2 * S_max z h f := mul_le_mul_of_nonneg_right h4 (S_max_nonneg z h f)
open Filter Topology
lemma abs_horizontal_diff_eq_abs_real (z : ℂ) (t : ℝ) : ‖(t : ℂ) + Complex.I * z.im - z‖ = |t - z.re| := by
  have h : (t : ℂ) + Complex.I * z.im - z = (t - z.re : ℂ) := by
    apply Complex.ext_iff.mpr
    constructor
    ·                                      
      simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
                 Complex.I_re, Complex.I_im, Complex.ofReal_im]
      ring
    ·                                       
      simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
                 Complex.I_re, Complex.I_im, Complex.ofReal_re]
      ring
  rw [h]
  rw [← Complex.ofReal_sub]
  rw [Complex.norm_real, Real.norm_eq_abs]
lemma abs_sub_le_of_mem_uIcc (a b t : ℝ) (ht : t ∈ Set.uIcc a b) : |t - a| ≤ |b - a| ∧ |b - t| ≤ |b - a| := by
  have h1 : a ≤ b ∨ b ≤ a := le_total a b
  rcases h1 with hle | hle
  ·                             
    have ht' : t ∈ Set.Icc a b := by simpa [Set.uIcc_of_le hle] using ht
    have h_bounds : a ≤ t ∧ t ≤ b := by simpa using ht'
    constructor
    · have h_ta : |t - a| = t - a := by simp [abs_of_nonneg (sub_nonneg.mpr h_bounds.left)]
      have h_ba : |b - a| = b - a := by simp [abs_of_nonneg (sub_nonneg.mpr hle)]
      rw [h_ta, h_ba]
      exact sub_le_sub_right h_bounds.right a
    · have h_bt : |b - t| = b - t := by simp [abs_of_nonneg (sub_nonneg.mpr h_bounds.right)]
      have h_ba : |b - a| = b - a := by simp [abs_of_nonneg (sub_nonneg.mpr hle)]
      rw [h_bt, h_ba]
      exact sub_le_sub_left h_bounds.left b
  ·                         
    have ht' : t ∈ Set.Icc b a := by
      rw [Set.uIcc_comm] at ht
      simpa [Set.uIcc_of_le hle] using ht
    have h_bounds : b ≤ t ∧ t ≤ a := by simpa using ht'
    constructor
    · have h_ta : |t - a| = a - t := by simp [abs_of_nonpos (sub_nonpos.mpr h_bounds.right)]
      have h_ba : |b - a| = a - b := by simp [abs_of_nonpos (sub_nonpos.mpr hle)]
      rw [h_ta, h_ba]
      exact sub_le_sub_left h_bounds.left a
    · have h_bt : |b - t| = t - b := by
        rw [abs_of_nonpos (sub_nonpos.mpr h_bounds.left)]
        ring
      have h_ba : |b - a| = a - b := by simp [abs_of_nonpos (sub_nonpos.mpr hle)]
      rw [h_bt, h_ba]
      exact sub_le_sub_right h_bounds.right b
lemma norm_ofReal (x : ℝ) : ‖(x : ℂ)‖ = |x| := by
  simp [Complex.norm_real, Real.norm_eq_abs]
lemma abs_vertical_core (z h : ℂ) (τ : ℝ) : ‖(h.re : ℝ) + Complex.I * (τ - z.im)‖ ≤ |h.re| + |τ - z.im| := by
  have h1 : ‖(h.re : ℝ) + Complex.I * (τ - z.im)‖ ≤ |((h.re : ℝ) + Complex.I * (τ - z.im)).re| + |((h.re : ℝ) + Complex.I * (τ - z.im)).im| := by
    apply Complex.norm_le_abs_re_add_abs_im
  have h2 : ((h.re : ℝ) + Complex.I * (τ - z.im)).re = h.re := by simp
  have h3 : ((h.re : ℝ) + Complex.I * (τ - z.im)).im = τ - z.im := by simp
  rw [h2, h3] at h1
  exact h1
lemma abs_im_le_norm (z : ℂ) : |z.im| ≤ ‖z‖ := by
  exact Complex.abs_im_le_norm z
lemma mem_closedBall_mono_radius {z : ℂ} {r R : ℝ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) (h : r ≤ R) : z ∈ Metric.closedBall (0 : ℂ) R := by
  simpa [Metric.mem_closedBall, Complex.dist_eq, sub_zero] using le_trans (by simpa [Metric.mem_closedBall, Complex.dist_eq, sub_zero] using hz) h
lemma tendsto_of_nonneg_local_bound {g : ℂ → ℝ}
  (h_nonneg : ∀ h, 0 ≤ g h)
  (h_loc : ∀ ε > 0, ∃ δ > 0, ∀ h, ‖h‖ < δ → g h ≤ ε) :
  Tendsto g (𝓝 (0:ℂ)) (𝓝 (0:ℝ)) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  have hε_half : (0 : ℝ) < ε / 2 := by linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := h_loc (ε / 2) hε_half
  use δ
  exact ⟨hδ_pos, fun h hh_dist => by
    rw [Real.dist_eq, sub_zero]
    rw [abs_of_nonneg (h_nonneg h)]
    have : g h ≤ ε / 2 := hδ h (by rwa [Complex.dist_eq, sub_zero] at hh_dist)
    linarith⟩
lemma sum_abs_le_two_mul {x y A : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ A) : |x| + |y| ≤ (2:ℝ) * A := by
  have := add_le_add hx hy
  simpa [two_mul] using this
lemma two_norm_lt_of_norm_lt_half {h : ℂ} {δ : ℝ} (_hpos : 0 < δ) (hbound : ‖h‖ < δ/2) : (2:ℝ) * ‖h‖ < δ := by
  have := mul_lt_mul_of_pos_left hbound (by norm_num : (0:ℝ) < 2)
  simpa [two_mul, add_halves] using this
lemma limit_of_S_is_zero
    {r1 R R0 : ℝ}
  (_hr1_pos : 0 < r1) (hr1_lt_R : r1 < R) (_hR_lt_R0 : R < R0) (_hR0_lt_one : R0 < 1)
    {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
    {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) r1) :
    Tendsto (fun h => S_max z h f) (𝓝 0) (𝓝 0) := by
  have f_cont_at_z : ContinuousAt f z := by
    have hz_in_R : z ∈ Metric.closedBall (0 : ℂ) R :=
      mem_closedBall_mono_radius hz (le_of_lt hr1_lt_R)
    exact (hf z hz_in_R).continuousAt
  apply tendsto_of_nonneg_local_bound
  ·                                  
    exact fun h => S_max_nonneg z h f
  ·                                                                   
    intro ε hε_pos
    rw [Metric.continuousAt_iff] at f_cont_at_z
    obtain ⟨δ₁, hδ₁_pos, hf_bound⟩ := f_cont_at_z ε hε_pos
    use δ₁ / 2
    constructor
    · exact half_pos hδ₁_pos
    · intro h hh_norm
      unfold S_max
      apply max_le
      · unfold S_horiz
        apply Real.sSup_le
        ·                                        
          intro r hr
          obtain ⟨t, ht, rfl⟩ := hr
          have key_dist : dist ((t : ℂ) + Complex.I * z.im) z < δ₁ := by
            rw [dist_eq]
            have eq_transform : ‖(t : ℂ) + Complex.I * z.im - z‖ = |t - z.re| := abs_horizontal_diff_eq_abs_real z t
            simp [eq_transform]
            have t_bound : |t - z.re| ≤ |(z + h).re - z.re| := (abs_sub_le_of_mem_uIcc z.re (z + h).re t ht).1
            have re_diff_le : |(z + h).re - z.re| ≤ ‖h‖ := by
              simpa [Complex.add_re, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using (Complex.abs_re_le_norm h)
            have h_bound : ‖h‖ < δ₁ / 2 := hh_norm
            calc |t - z.re|
              _ ≤ |(z + h).re - z.re| := t_bound
              _ ≤ ‖h‖ := re_diff_le
              _ < δ₁ / 2 := h_bound
              _ < δ₁ := by linarith
          have f_dist := hf_bound key_dist
          rw [dist_eq] at f_dist
          exact le_of_lt f_dist
        ·              
          exact le_of_lt hε_pos
      · unfold S_vert
        apply Real.sSup_le
        ·                                        
          intro r hr
          obtain ⟨τ, hτ, rfl⟩ := hr
          have key_dist : dist (((z + h).re : ℂ) + Complex.I * τ) z < δ₁ := by
            rw [dist_eq]
            have h_eq : (((z + h).re : ℂ) + Complex.I * τ - z) = (h.re : ℝ) + Complex.I * (τ - z.im) := by
              apply Complex.ext_iff.mpr
              constructor
              · simp [Complex.add_re, Complex.sub_re]
              · simp [Complex.add_im, Complex.sub_im]
            rw [h_eq]
            have τ_bound0 : |τ - z.im| ≤ |(z + h).im - z.im| := (abs_sub_le_of_mem_uIcc z.im (z + h).im τ hτ).1
            have im_diff_eq : |(z + h).im - z.im| = |h.im| := by
              simp [Complex.add_im, sub_eq_add_neg, add_assoc]
            have τ_bound : |τ - z.im| ≤ |h.im| := by simpa [im_diff_eq] using τ_bound0
            have vertical_bound : ‖(h.re : ℝ) + Complex.I * (τ - z.im)‖ ≤ |h.re| + |τ - z.im| :=
              abs_vertical_core z h τ
            have sum_bound : |h.re| + |τ - z.im| ≤ |h.re| + |h.im| := by
              exact add_le_add_right τ_bound _
            have norm_bound := sum_abs_le_two_mul (Complex.abs_re_le_norm h) (Complex.abs_im_le_norm h)
            have h_bound : ‖h‖ < δ₁ / 2 := hh_norm
            have final_bound := two_norm_lt_of_norm_lt_half hδ₁_pos h_bound
            calc ‖(h.re : ℝ) + Complex.I * (τ - z.im)‖
              _ ≤ |h.re| + |τ - z.im| := vertical_bound
              _ ≤ |h.re| + |h.im| := sum_bound
              _ ≤ (2 : ℝ) * ‖h‖ := norm_bound
              _ < δ₁ := final_bound
          have f_dist := hf_bound key_dist
          rw [dist_eq] at f_dist
          exact le_of_lt f_dist
        ·              
          exact le_of_lt hε_pos
lemma eventually_corner_and_sum_in_closedBall {z : ℂ} {R' : ℝ}
  (hz : ‖z‖ < R') :
  ∀ᶠ h in 𝓝 (0:ℂ),
    (z + h) ∈ Metric.closedBall (0 : ℂ) R' ∧
    (((z + h).re : ℂ) + Complex.I * z.im) ∈ Metric.closedBall (0 : ℂ) R' := by
  have hρ_pos : 0 < R' - ‖z‖ := sub_pos.mpr hz
  have h_small : ∀ᶠ h in 𝓝 (0:ℂ), h ∈ Metric.ball (0 : ℂ) (R' - ‖z‖) :=
    Metric.ball_mem_nhds (0 : ℂ) hρ_pos
  refine h_small.mono ?_
  intro h hhball
  have hnorm_lt : ‖h‖ < R' - ‖z‖ := by
    simpa [Metric.mem_ball, Complex.dist_eq, sub_zero] using hhball
  have hsum_lt : ‖z‖ + ‖h‖ < R' := by
    have htemp : ‖z‖ + ‖h‖ < ‖z‖ + (R' - ‖z‖) := add_lt_add_right hnorm_lt _
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using htemp
  have hzph_le : ‖z + h‖ ≤ R' :=
    le_of_lt (lt_of_le_of_lt (norm_add_le _ _) hsum_lt)
  have hzph_mem : (z + h) ∈ Metric.closedBall (0 : ℂ) R' := by
    simpa [Metric.mem_closedBall, Complex.dist_eq, sub_zero] using hzph_le
  let w : ℂ := ((z + h).re : ℂ) + Complex.I * z.im
  have tri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
    have := norm_add_le (w - z) z
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  let t : ℝ := (z + h).re
  have hwz_eq : w - z = (t : ℂ) + Complex.I * z.im - z := by
    simp [w, t, sub_eq_add_neg, add_assoc]
  have eq_transform : ‖(t : ℂ) + Complex.I * z.im - z‖ = |t - z.re| :=
    abs_horizontal_diff_eq_abs_real z t
  have t_sub_re : t - z.re = h.re := by
    simp [t, Complex.add_re, sub_eq_add_neg, add_assoc]
  have hwz_abs2 : ‖w - z‖ = |h.re| := by
    simpa [hwz_eq, t_sub_re] using eq_transform
  have hwz_le : ‖w - z‖ ≤ ‖h‖ := by
    simpa [hwz_abs2] using (Complex.abs_re_le_norm h)
  have hw_le'' : ‖w‖ ≤ ‖h‖ + ‖z‖ := by
    exact le_trans tri (add_le_add_left hwz_le _)
  have hw_lt : ‖w‖ < R' := by
    have : ‖h‖ + ‖z‖ < R' := by simpa [add_comm] using hsum_lt
    exact lt_of_le_of_lt hw_le'' this
  have hw_mem : w ∈ Metric.closedBall (0 : ℂ) R' := by
    simpa [w, Metric.mem_closedBall, Complex.dist_eq, sub_zero] using (le_of_lt hw_lt)
  exact And.intro hzph_mem hw_mem
lemma limit_of_Err_ratio_is_zero
    {r1 R R0 : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R : r1 < R) (hR_lt_R0 : R < R0) (hR0_lt_one : R0 < 1)
    {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
    {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) r1) :
    Tendsto (fun h => Err hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf z h / h) (𝓝 0) (𝓝 0) := by
  set g : ℂ → ℂ := fun h => Err hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf z h / h
  have hS : Tendsto (fun h => S_max z h f) (𝓝 0) (𝓝 0) :=
    limit_of_S_is_zero (r1:=r1) (R:=R) (R0:=R0) hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one hf hz
  have h_upper : Tendsto (fun h => |(2 : ℝ) * S_max z h f|) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous fun x : ℝ => |(2 : ℝ) * x| :=
      (continuous_const.mul continuous_id).abs
    have h0 := hcont.tendsto (0 : ℝ)
    simpa only [Function.comp_def, mul_zero, abs_zero] using h0.comp hS
  have h_lower_nonneg : ∀ᶠ h in 𝓝 0, 0 ≤ ‖g h‖ :=
    Filter.Eventually.of_forall (fun _ => by simpa [g] using (norm_nonneg (g _)))
  let δ : ℝ := (R - r1) / 2
  have hδ_pos : 0 < δ := by
    have : 0 < R - r1 := sub_pos.mpr hr1_lt_R
    simpa [δ] using half_pos this
  let R' : ℝ := r1 + δ
  have hR'_pos : 0 < R' := by
    have : 0 < r1 + δ := add_pos_of_pos_of_nonneg hr1_pos (le_of_lt hδ_pos)
    simpa [R'] using this
  have hR'_lt_R : R' < R := by
    have hδlt : δ < R - r1 := by
      simpa [δ] using (half_lt_self (sub_pos.mpr hr1_lt_R))
    have : r1 + δ < r1 + (R - r1) := add_lt_add_right hδlt r1
    simpa [R', sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  have hz_le_r1 : ‖z‖ ≤ r1 := by
    simpa [Metric.mem_closedBall, Complex.dist_eq, sub_zero] using hz
  have hz' : z ∈ Metric.closedBall (0 : ℂ) R' := by
    have hr1_le_R' : r1 ≤ R' := by
      have : 0 ≤ δ := le_of_lt hδ_pos
      simpa [R'] using (le_add_of_nonneg_right this : r1 ≤ r1 + δ)
    have : ‖z‖ ≤ R' := le_trans hz_le_r1 hr1_le_R'
    simpa [Metric.mem_closedBall, Complex.dist_eq, sub_zero] using this
  have h_event : ∀ᶠ h in 𝓝 0, ‖g h‖ ≤ |(2 : ℝ) * S_max z h f| := by
    have hcorner := eventually_corner_and_sum_in_closedBall (z:=z) (R':=R') (hz := by
      have : ‖z‖ ≤ r1 := hz_le_r1
      exact lt_of_le_of_lt this (by simpa [R'] using (lt_add_of_pos_right r1 hδ_pos)))
    refine hcorner.mono ?_
    intro h hh
    have hzh' : z + h ∈ Metric.closedBall (0 : ℂ) R' := hh.1
    have hw' : ((z + h).re : ℂ) + Complex.I * z.im ∈ Metric.closedBall (0 : ℂ) R' := hh.2
    by_cases hh0 : h = 0
    · have : 0 ≤ |(2 : ℝ) * S_max z h f| := abs_nonneg _
      simp [g, hh0, div_zero, norm_zero]
    ·                                        
      have hb :=
        bound_on_Err_ratio (r1:=R') (R:=R) (R0:=R0)
          hR'_pos hR'_lt_R hR_lt_R0 hR0_lt_one hf (z:=z) (h:=h) hz' hzh' hw' hh0
      have hb' : ‖g h‖ ≤ 2 * S_max z h f := by
        simpa [g, norm, Err] using hb
      exact le_trans hb' (le_abs_self ((2 : ℝ) * S_max z h f))
  have h_norm_tendsto : Tendsto (fun h => ‖g h‖) (𝓝 0) (𝓝 0) := by
    refine Filter.Tendsto.squeeze' tendsto_const_nhds h_upper h_lower_nonneg h_event
  have h_dist_tendsto : Tendsto (fun h => dist (g h) 0) (𝓝 0) (𝓝 0) := by
    simpa [dist_eq_norm] using h_norm_tendsto
  simpa [g] using (tendsto_iff_dist_tendsto_zero).2 h_dist_tendsto
open Classical
noncomputable def If_ext
    {r1 R R0 : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R : r1 < R) (hR_lt_R0 : R < R0) (hR0_lt_one : R0 < 1)
    (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R)) : ℂ → ℂ :=
  fun w =>
    if h : w ∈ Metric.closedBall (0 : ℂ) r1 then
      If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨w, h⟩
    else
      0
lemma If_ext_eq_taxicab_of_mem {r1 R R0 : ℝ} (hr1_pos : 0 < r1) (hr1_lt_R : r1 < R) (hR_lt_R0 : R < R0) (hR0_lt_one : R0 < 1)
    (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
    {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) r1) :
    If_ext hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf w
      = If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨w, hw⟩ := by
  classical
  simp [If_ext, hw]
lemma If_taxicab_param_invariance {r1₁ r1₂ R R0 : ℝ}
    (hr1₁_pos : 0 < r1₁) (hr1₁_lt_R : r1₁ < R) (hR_lt_R0 : R < R0) (hR0_lt_one : R0 < 1)
    (hr1₂_pos : 0 < r1₂) (hr1₂_lt_R : r1₂ < R)
    {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
    {w : ℂ}
    (hw₁ : w ∈ Metric.closedBall (0 : ℂ) r1₁)
    (hw₂ : w ∈ Metric.closedBall (0 : ℂ) r1₂) :
    If_taxicab hr1₁_pos hr1₁_lt_R hR_lt_R0 hR0_lt_one f hf ⟨w, hw₁⟩
    = If_taxicab hr1₂_pos hr1₂_lt_R hR_lt_R0 hR0_lt_one f hf ⟨w, hw₂⟩ := by
  simp [If_taxicab]
lemma eventually_decomposition_for_ext
  {R' R R0 : ℝ} (hR'_pos : 0 < R') (hR'_lt_R : R' < R) (hR_lt_R0 : R < R0) (hR0_lt_one : R0 < 1)
  {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
  (z : ℂ) (hz : ‖z‖ < R') :
  ∀ᶠ h in 𝓝 (0:ℂ),
    let g := If_ext hR'_pos hR'_lt_R hR_lt_R0 hR0_lt_one f hf
    g (z + h) - g z = f z * h + Err hR'_pos hR'_lt_R hR_lt_R0 hR0_lt_one f hf z h := by
  have h_event := eventually_corner_and_sum_in_closedBall (z:=z) (R':=R') hz
  refine h_event.mono ?_
  intro h hh
  let g := If_ext hR'_pos hR'_lt_R hR_lt_R0 hR0_lt_one f hf
  have hz' : z ∈ Metric.closedBall (0 : ℂ) R' := by
    have : ‖z‖ ≤ R' := le_of_lt hz
    simpa [Metric.mem_closedBall, Complex.dist_eq, sub_zero] using this
  have hgzh : g (z + h)
      = If_taxicab hR'_pos hR'_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z + h, hh.1⟩ := by
    simpa [g] using
      If_ext_eq_taxicab_of_mem (r1:=R') (R:=R) (R0:=R0) hR'_pos hR'_lt_R hR_lt_R0 hR0_lt_one f hf (w:=z + h) hh.1
  have hgz : g z
      = If_taxicab hR'_pos hR'_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z, hz'⟩ := by
    simpa [g] using
      If_ext_eq_taxicab_of_mem (r1:=R') (R:=R) (R0:=R0) hR'_pos hR'_lt_R hR_lt_R0 hR0_lt_one f hf (w:=z) hz'
  have H :=
    If_diff_decomposition_final (r1:=R') (R:=R) (R0:=R0)
      hR'_pos hR'_lt_R hR_lt_R0 hR0_lt_one (f:=f) (hf:=hf)
      (z:=z) (h:=h)
      (hz:=hz') (hzh:=hh.1) (hw:=hh.2)
  calc
    g (z + h) - g z
        = If_taxicab hR'_pos hR'_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z + h, hh.1⟩
          - If_taxicab hR'_pos hR'_lt_R hR_lt_R0 hR0_lt_one f hf ⟨z, hz'⟩ := by
            simp [hgzh, hgz]
    _ = f z * h + Err hR'_pos hR'_lt_R hR_lt_R0 hR0_lt_one f hf z h := by
      simpa using H
lemma tendsto_Err_ratio_radius (R' R R0 : ℝ) (hR'_pos : 0 < R') (hR'_lt_R : R' < R) (hR_lt_R0 : R < R0) (hR0_lt_one : R0 < 1)
  {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
  {z : ℂ} (hz : ‖z‖ < R') :
  Tendsto (fun h => Err hR'_pos hR'_lt_R hR_lt_R0 hR0_lt_one f hf z h / h) (𝓝 0) (𝓝 0) := by
  have hz' : z ∈ Metric.closedBall (0 : ℂ) R' := by
    have : ‖z‖ ≤ R' := le_of_lt hz
    simpa [Metric.mem_closedBall, Complex.dist_eq, sub_zero] using this
  simpa using
    (limit_of_Err_ratio_is_zero (r1:=R') (R:=R) (R0:=R0)
      hR'_pos hR'_lt_R hR_lt_R0 hR0_lt_one hf (z:=z) (hz:=hz'))
lemma hasDerivWithinAt_congr_eqOn {f g : ℂ → ℂ} {s : Set ℂ} {z f' : ℂ}
  (hEq : Set.EqOn f g s) (hz : z ∈ s) :
  HasDerivWithinAt g f' s z → HasDerivWithinAt f f' s z := by
  intro hg
  have hfg : ∀ x ∈ s, f x = g x := fun x hx => hEq hx
  simpa using (HasDerivWithinAt.congr_of_mem (h := hg) (hs := hfg) (hx := hz))
lemma differentiableOn_of_hasDerivWithinAt {f : ℂ → ℂ} {s : Set ℂ} {F : ℂ → ℂ}
  (h : ∀ z ∈ s, HasDerivWithinAt f (F z) s z) : DifferentiableOn ℂ f s := by
  intro z hz
  exact (h z hz).differentiableWithinAt
lemma If_ext_agree_on_smallBall {r1 R' R R0 : ℝ}
  (hr1_pos : 0 < r1) (hR'_pos : 0 < R') (hr1_lt_R : r1 < R) (hR'_lt_R : R' < R) (hr1_lt_R' : r1 < R') (hR_lt_R0 : R < R0) (hR0_lt_one : R0 < 1)
  {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R)) :
  Set.EqOn (If_ext hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf)
           (If_ext hR'_pos hR'_lt_R hR_lt_R0 hR0_lt_one f hf)
           (Metric.closedBall (0 : ℂ) r1) := by
  intro w hw
  have hw' : w ∈ Metric.closedBall (0 : ℂ) R' :=
    mem_closedBall_mono_radius (z:=w) (r:=r1) (R:=R') hw (le_of_lt hr1_lt_R')
  have hleft :
      If_ext hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf w
        = If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨w, hw⟩ := by
    simpa using
      (If_ext_eq_taxicab_of_mem (r1:=r1) (R:=R) (R0:=R0)
        hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf (w:=w) hw)
  have hright :
      If_ext hR'_pos hR'_lt_R hR_lt_R0 hR0_lt_one f hf w
        = If_taxicab hR'_pos hR'_lt_R hR_lt_R0 hR0_lt_one f hf ⟨w, hw'⟩ := by
    simpa using
      (If_ext_eq_taxicab_of_mem (r1:=R') (R:=R) (R0:=R0)
        hR'_pos hR'_lt_R hR_lt_R0 hR0_lt_one f hf (w:=w) hw')
  have hparam :=
    If_taxicab_param_invariance (r1₁:=r1) (r1₂:=R') (R:=R) (R0:=R0)
      hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one hR'_pos hR'_lt_R hf (w:=w) hw hw'
  calc
    If_ext hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf w
        = If_taxicab hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf ⟨w, hw⟩ := hleft
    _ = If_taxicab hR'_pos hR'_lt_R hR_lt_R0 hR0_lt_one f hf ⟨w, hw'⟩ := hparam
    _ = If_ext hR'_pos hR'_lt_R hR_lt_R0 hR0_lt_one f hf w := by
          simpa using hright.symm
lemma hasDerivAt_of_local_decomposition' (g : ℂ → ℂ) (z F : ℂ)
  (Err_func : ℂ → ℂ)
  (hdecomp : ∀ᶠ h in 𝓝 (0:ℂ), g (z + h) - g z = F * h + Err_func h)
  (hErr : Tendsto (fun h => Err_func h / h) (𝓝 (0:ℂ)) (𝓝 (0:ℂ))) :
  HasDerivAt g F z := by
  have hdecomp_within : ∀ᶠ h in 𝓝[≠] (0:ℂ), g (z + h) - g z = F * h + Err_func h :=
    (hdecomp.filter_mono (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 (0:ℂ)))
  have h_ne0 : ∀ᶠ h in 𝓝[≠] (0:ℂ), h ≠ 0 := by
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := ({0}ᶜ : Set ℂ))] with h hh
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hh
  have h_eq_slope : ∀ᶠ h in 𝓝[≠] (0:ℂ),
      h⁻¹ • (g (z + h) - g z) = F + Err_func h / h := by
    refine (hdecomp_within.and h_ne0).mono ?_
    intro h hh
    rcases hh with ⟨hEq, hne⟩
    have H0 : h⁻¹ • (g (z + h) - g z) = h⁻¹ • (F * h + Err_func h) := by
      simpa using congrArg (fun x => h⁻¹ • x) hEq
    have h1 : h⁻¹ * (F * h) = F := by
      have hne' : h ≠ 0 := hne
      calc
        h⁻¹ * (F * h) = F * (h⁻¹ * h) := by
          ac_rfl
        _ = F * 1 := by simp [hne']
        _ = F := by simp
    have h2 : h⁻¹ * Err_func h = Err_func h / h := by
      simp [div_eq_mul_inv, mul_comm]
    calc
      h⁻¹ • (g (z + h) - g z)
          = h⁻¹ • (F * h + Err_func h) := H0
      _ = h⁻¹ * (F * h + Err_func h) := by simp [smul_eq_mul]
      _ = h⁻¹ * (F * h) + h⁻¹ * (Err_func h) := by simp [mul_add]
      _ = F + Err_func h / h := by simp [h1, h2]
  have hErr_within : Tendsto (fun h => Err_func h / h) (𝓝[≠] (0:ℂ)) (𝓝 (0:ℂ)) :=
    hErr.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 (0:ℂ))
  have h_const : Tendsto (fun _ : ℂ => F) (𝓝[≠] (0:ℂ)) (𝓝 F) := tendsto_const_nhds
  have h_sum : Tendsto (fun h => F + Err_func h / h) (𝓝[≠] (0:ℂ)) (𝓝 (F + 0)) :=
    h_const.add hErr_within
  have h_target : Tendsto (fun h => h⁻¹ • (g (z + h) - g z)) (𝓝[≠] (0:ℂ)) (𝓝 F) := by
    have := (Filter.tendsto_congr' h_eq_slope).2 h_sum
    simpa [zero_add] using this
  exact (hasDerivAt_iff_tendsto_slope_zero).2 h_target
lemma uniqueDiffWithinAt_convex_complex {s : Set ℂ} (hconv : Convex ℝ s)
    (hs : (interior s).Nonempty) {x : ℂ} (hx : x ∈ closure s) :
    UniqueDiffWithinAt ℂ s x := by
  have hR : UniqueDiffWithinAt ℝ s x :=
    uniqueDiffWithinAt_convex (E := ℂ) (conv := hconv) (hs := hs) (x := x) (hx := hx)
  have dR : Dense ((Submodule.span ℝ (tangentConeAt ℝ s x) : Submodule ℝ ℂ) : Set ℂ) := by
    simpa using (hR.dense_tangentConeAt)
  have h_tc_subset : tangentConeAt ℝ s x ⊆ tangentConeAt ℂ s x :=
    tangentConeAt_mono_field
  set TC : Set ℂ := tangentConeAt ℂ s x
  set Sℂ : Submodule ℂ ℂ := Submodule.span ℂ TC
  set Sℝ : Submodule ℝ ℂ := Sℂ.restrictScalars ℝ
  have h_span_le : (Submodule.span ℝ (tangentConeAt ℝ s x) : Submodule ℝ ℂ) ≤ Sℝ := by
    refine Submodule.span_le.mpr ?_
    intro v hv
    have hv' : v ∈ TC := h_tc_subset hv
    have : v ∈ Sℂ := Submodule.subset_span hv'
    simpa [Sℝ] using this
  have hsubset_sets :
      ((Submodule.span ℝ (tangentConeAt ℝ s x) : Submodule ℝ ℂ) : Set ℂ)
        ⊆ ((Sℂ : Submodule ℂ ℂ) : Set ℂ) := by
    intro z hz
    have hz' : z ∈ Sℝ := h_span_le hz
    simpa [Sℝ] using hz'
  have dC : Dense ((Sℂ : Submodule ℂ ℂ) : Set ℂ) := dR.mono hsubset_sets
  exact ⟨dC, hx⟩
lemma interior_closedBall_nonempty_of_pos {R : ℝ} (hR_pos : 0 < R) :
    (interior (Metric.closedBall (0 : ℂ) R)).Nonempty := by
  have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    simpa [Metric.mem_ball, Complex.dist_eq, sub_zero] using hR_pos
  have hsub : Metric.ball (0 : ℂ) R ⊆ interior (Metric.closedBall (0 : ℂ) R) :=
    Metric.ball_subset_interior_closedBall
  exact ⟨0, hsub h0mem⟩
lemma mem_closure_of_mem_closedBall {R : ℝ} {z : ℂ}
  (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
  z ∈ closure (Metric.closedBall (0 : ℂ) R) := by
  exact subset_closure hz
lemma uniqueDiffWithinAt_closedBall_complex_of_mem {R : ℝ} {z : ℂ}
  (hR_pos : 0 < R) (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
  UniqueDiffWithinAt ℂ (Metric.closedBall (0 : ℂ) R) z :=
by
  have hconv : Convex ℝ (Metric.closedBall (0 : ℂ) R) :=
    convex_closedBall (0 : ℂ) R
  have hnonempty : (interior (Metric.closedBall (0 : ℂ) R)).Nonempty :=
    interior_closedBall_nonempty_of_pos (R := R) hR_pos
  have hz_cl : z ∈ closure (Metric.closedBall (0 : ℂ) R) :=
    mem_closure_of_mem_closedBall (R := R) (z := z) hz
  exact uniqueDiffWithinAt_convex_complex hconv hnonempty hz_cl
lemma If_is_differentiable_on
    {r1 R R0 : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R : r1 < R) (hR_lt_R0 : R < R0) (hR0_lt_one : R0 < 1)
    {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R)) :
    DifferentiableOn ℂ (If_ext hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf) (Metric.closedBall (0 : ℂ) r1)
    ∧
    ∀ z ∈ Metric.closedBall (0 : ℂ) r1,
      derivWithin (If_ext hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf) (Metric.closedBall (0 : ℂ) r1) z = f z := by
  set s : Set ℂ := Metric.closedBall (0 : ℂ) r1
  have hHasDerivWithinAt : ∀ z ∈ s,
      HasDerivWithinAt (If_ext hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf) (f z) s z := by
    intro z hz
    let δ : ℝ := (R - r1) / 2
    have hδ_pos : 0 < δ := by
      have : 0 < R - r1 := sub_pos.mpr hr1_lt_R
      simpa [δ] using half_pos this
    let R' : ℝ := r1 + δ
    have hR'_pos : 0 < R' := by
      have : 0 < r1 + δ := add_pos_of_pos_of_nonneg hr1_pos (le_of_lt hδ_pos)
      simpa [R'] using this
    have hR'_lt_R : R' < R := by
      have hδlt : δ < R - r1 := by
        have : 0 < R - r1 := sub_pos.mpr hr1_lt_R
        simpa [δ] using (half_lt_self this)
      have : r1 + δ < r1 + (R - r1) := add_lt_add_right hδlt r1
      simpa [R', sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
    have hr1_lt_R' : r1 < R' := by
      have : r1 < r1 + δ := by simpa [add_comm, add_left_comm, add_assoc, R', δ] using (lt_of_le_of_lt (le_of_eq rfl) (add_lt_add_right hδ_pos r1))
      simpa [R'] using this
    have hz_le_r1 : ‖z‖ ≤ r1 := by
      simpa [s, Metric.mem_closedBall, Complex.dist_eq, sub_zero] using hz
    have hz_lt_R' : ‖z‖ < R' := lt_of_le_of_lt hz_le_r1 (by simpa [R'] using (lt_add_of_pos_right r1 hδ_pos))
    let g := If_ext hR'_pos hR'_lt_R hR_lt_R0 hR0_lt_one f hf
    have hdecomp := eventually_decomposition_for_ext (R':=R') (R:=R) (R0:=R0) hR'_pos hR'_lt_R hR_lt_R0 hR0_lt_one hf z hz_lt_R'
    have hErr := tendsto_Err_ratio_radius (R':=R') (R:=R) (R0:=R0) hR'_pos hR'_lt_R hR_lt_R0 hR0_lt_one hf hz_lt_R'
    have hDerivAt_g : HasDerivAt g (f z) z :=
      hasDerivAt_of_local_decomposition' (g := g) (z := z) (F := f z)
        (Err_func := fun h => Err hR'_pos hR'_lt_R hR_lt_R0 hR0_lt_one f hf z h)
        (hdecomp := by
          simpa [g] using hdecomp)
        (hErr := by
          simpa using hErr)
    have hWithin_g : HasDerivWithinAt g (f z) s z := hDerivAt_g.hasDerivWithinAt
    have hEq : Set.EqOn (If_ext hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf)
                        (If_ext hR'_pos hR'_lt_R hR_lt_R0 hR0_lt_one f hf)
                        s :=
      If_ext_agree_on_smallBall (r1:=r1) (R':=R') (R:=R) (R0:=R0)
        hr1_pos hR'_pos hr1_lt_R hR'_lt_R hr1_lt_R' hR_lt_R0 hR0_lt_one hf
    exact hasDerivWithinAt_congr_eqOn (f := If_ext hr1_pos hr1_lt_R hR_lt_R0 hR0_lt_one f hf)
      (g := g) (s := s) (z := z) (f' := f z) hEq hz hWithin_g
  refine And.intro ?hdiff ?hderiv
  ·                                                                            
    apply differentiableOn_of_hasDerivWithinAt
    intro z hz
    exact hHasDerivWithinAt z hz
  ·                                   
    intro z hz
    have hUD : UniqueDiffWithinAt ℂ s z :=
      uniqueDiffWithinAt_closedBall_complex_of_mem (R := r1) hr1_pos (z := z) (hz := by simpa [s] using hz)
    have hD := hHasDerivWithinAt z hz
    simpa using hD.derivWithin hUD
open scoped Topology
theorem AnalyticOnNhd.mono_closedBall {B : ℂ → ℂ} {R : ℝ} (R' : ℝ)
    (hB : AnalyticOnNhd ℂ B (Metric.closedBall 0 R)) (hR' : R' < R) :
    AnalyticOnNhd ℂ B (Metric.closedBall 0 R') := by
  exact hB.mono (Metric.closedBall_subset_closedBall (le_of_lt hR'))
lemma I_is_antiderivative
    {r1 R' R : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R' : r1 < R') (hR'_lt_R : R' < R) (hR_lt_one : R < 1)
    {B : ℂ → ℂ}
    (hB : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) R))
    (hB_ne_zero : ∀ z ∈ Metric.closedBall (0 : ℂ) R', B z ≠ 0) :
    ∃ J : ℂ → ℂ, AnalyticOnNhd ℂ J (Metric.closedBall (0 : ℂ) r1) ∧
      J 0 = 0 ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) r1, deriv J z = deriv B z / B z := by
  classical
  have hB_on_R' : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) R') :=
    AnalyticOnNhd.mono_closedBall R' hB hR'_lt_R
  have hderiv_on_R' : AnalyticOnNhd ℂ (deriv B) (Metric.closedBall (0 : ℂ) R') :=
    AnalyticOnNhd.deriv hB_on_R'
  let L : ℂ → ℂ := fun z => deriv B z / B z
  have hL_on_R' : AnalyticOnNhd ℂ L (Metric.closedBall (0 : ℂ) R') := by
    simpa [L] using AnalyticOnNhd.div hderiv_on_R' hB_on_R' hB_ne_zero
  let δ : ℝ := (R' - r1) / 2
  have hδ_pos : 0 < δ := by
    have : 0 < R' - r1 := sub_pos.mpr hr1_lt_R'
    simpa [δ] using half_pos this
  let R_mid : ℝ := r1 + δ
  have hR_mid_pos : 0 < R_mid := by
    have : 0 < r1 + δ := add_pos_of_pos_of_nonneg hr1_pos (le_of_lt hδ_pos)
    simpa [R_mid] using this
  have hr1_lt_R_mid : r1 < R_mid := by
    have : 0 < δ := hδ_pos
    simpa [R_mid] using (lt_add_of_pos_right r1 this)
  have hR_mid_lt_R' : R_mid < R' := by
    have hδlt : δ < R' - r1 := by
      simpa [δ] using (half_lt_self (sub_pos.mpr hr1_lt_R'))
    have : r1 + δ < r1 + (R' - r1) := add_lt_add_right hδlt r1
    simpa [R_mid, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  let J : ℂ → ℂ :=
    If_ext (r1 := R_mid) (R := R') (R0 := R) hR_mid_pos hR_mid_lt_R' hR'_lt_R hR_lt_one L hL_on_R'
  have hIf :=
    (If_is_differentiable_on (r1 := R_mid) (R := R') (R0 := R)
      hR_mid_pos hR_mid_lt_R' hR'_lt_R hR_lt_one (f := L) hL_on_R')
  have hDiffOn_mid : DifferentiableOn ℂ J (Metric.closedBall (0 : ℂ) R_mid) := by
    simpa [J] using hIf.1
  have hDiffOn_ball_R_mid : DifferentiableOn ℂ J (Metric.ball (0 : ℂ) R_mid) :=
    hDiffOn_mid.mono Metric.ball_subset_closedBall
  have hJ_analyticOnNhd : AnalyticOnNhd ℂ J (Metric.closedBall (0 : ℂ) r1) := by
    intro z hz
    have hz_le : dist z (0 : ℂ) ≤ r1 := by
      simpa [Metric.mem_closedBall] using hz
    have hz_lt : dist z (0 : ℂ) < R_mid := lt_of_le_of_lt hz_le hr1_lt_R_mid
    have hz_ball : z ∈ Metric.ball (0 : ℂ) R_mid := by simpa [Metric.mem_ball] using hz_lt
    exact (DifferentiableOn.analyticAt (s := Metric.ball (0 : ℂ) R_mid)
      (f := J) hDiffOn_ball_R_mid (Metric.isOpen_ball.mem_nhds hz_ball))
  have h0_in_mid : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) R_mid := by
    simpa [Metric.mem_closedBall, dist_self] using (le_of_lt hR_mid_pos)
  have hJ0 : J 0 = 0 := by
    simp [J, If_ext, If_taxicab, h0_in_mid]
  have hderiv_eq : ∀ z ∈ Metric.closedBall (0 : ℂ) r1, deriv J z = L z := by
    intro z hz
    have hz_le : dist z (0 : ℂ) ≤ r1 := by simpa [Metric.mem_closedBall] using hz
    have hz_lt : dist z (0 : ℂ) < R_mid := lt_of_le_of_lt hz_le hr1_lt_R_mid
    have hz_ball : z ∈ Metric.ball (0 : ℂ) R_mid := by simpa [Metric.mem_ball] using hz_lt
    have hz_cb_mid : z ∈ Metric.closedBall (0 : ℂ) R_mid := Metric.ball_subset_closedBall hz_ball
    have h_cb_nhds : Metric.closedBall (0 : ℂ) R_mid ∈ 𝓝 z :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz_ball) Metric.ball_subset_closedBall
    have hDW_eq_L : derivWithin J (Metric.closedBall (0 : ℂ) R_mid) z = L z := by
      simpa [J] using hIf.2 z hz_cb_mid
    have hHasWithin : HasDerivWithinAt J (derivWithin J (Metric.closedBall (0 : ℂ) R_mid) z)
        (Metric.closedBall (0 : ℂ) R_mid) z :=
      (hDiffOn_mid z hz_cb_mid).hasDerivWithinAt
    have hHasWithinL : HasDerivWithinAt J (L z) (Metric.closedBall (0 : ℂ) R_mid) z := by
      simpa [hDW_eq_L]
        using hHasWithin
    have hHasDerivAt : HasDerivAt J (L z) z :=
      HasDerivWithinAt.hasDerivAt hHasWithinL h_cb_nhds
    simpa using hHasDerivAt.deriv
  refine ⟨J, hJ_analyticOnNhd, hJ0, ?_⟩
  intro z hz
  simpa [L] using hderiv_eq z hz
noncomputable def H_auxiliary
    {r1 R' R : ℝ}
    (_hr1_pos : 0 < r1) (_hr1_lt_R' : r1 < R') (_hR'_lt_R : R' < R) (_hR_lt_one : R < 1)
    {B : ℂ → ℂ}
    (_hB : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) R))
    (_hB_ne_zero : ∀ z ∈ Metric.closedBall (0 : ℂ) R', B z ≠ 0)
    (J : ℂ → ℂ) : ℂ → ℂ :=
  fun z => Complex.exp (J z) / B z
lemma H_at_zero
    {r1 R' R : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R' : r1 < R') (hR'_lt_R : R' < R) (hR_lt_one : R < 1)
    {B : ℂ → ℂ}
    (hB : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) R))
    (hB_ne_zero : ∀ z ∈ Metric.closedBall (0 : ℂ) R', B z ≠ 0)
    {J : ℂ → ℂ}
    (_hJ : AnalyticOnNhd ℂ J (Metric.closedBall (0 : ℂ) r1))
    (hJ_zero : J 0 = 0)
    (_hJ_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) r1, deriv J z = deriv B z / B z) :
    H_auxiliary hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero J 0 = 1 / B 0 := by
  simp [H_auxiliary, hJ_zero]
lemma log_deriv_id
    {r1 R' R : ℝ}
    (_hr1_pos : 0 < r1) (hr1_lt_R' : r1 < R') (_hR'_lt_R : R' < R) (_hR_lt_one : R < 1)
    {B : ℂ → ℂ}
    (_hB : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) R))
    (hB_ne_zero : ∀ z ∈ Metric.closedBall (0 : ℂ) R', B z ≠ 0)
    {J : ℂ → ℂ}
    (_hJ : AnalyticOnNhd ℂ J (Metric.closedBall (0 : ℂ) r1))
    (_hJ_zero : J 0 = 0)
    (hJ_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) r1, deriv J z = deriv B z / B z) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r1, deriv J z * B z = deriv B z := by
  intro z hz
  have hzR : z ∈ Metric.closedBall (0 : ℂ) R' := by
    have hzR' : dist z (0 : ℂ) ≤ r1 := hz
    have hR'_le : r1 ≤ R' := le_of_lt (hr1_lt_R')
    have hzR'' : dist z (0 : ℂ) ≤ R' := le_trans hzR' hR'_le
    simpa using hzR''
  have hBnz : B z ≠ 0 := hB_ne_zero z hzR
  have hJd := hJ_deriv z hz
  have hmult := congrArg (fun t => t * B z) hJd
  have hR2 : (deriv B z / B z) * B z = deriv B z * B z / B z := by
    simpa using (div_mul_eq_mul_div (deriv B z) (B z) (B z))
  have hmult' : deriv J z * B z = deriv B z * B z / B z := by
    simpa [hR2] using hmult
  have hdiv' : deriv B z * B z / B z = deriv B z := by
    field_simp [hBnz]
  calc
    deriv J z * B z = deriv B z * B z / B z := hmult'
    _ = deriv B z := by simpa using hdiv'
lemma log_deriv_identity
    {r1 R' R : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R' : r1 < R') (hR'_lt_R : R' < R) (hR_lt_one : R < 1)
    {B : ℂ → ℂ}
    (hB : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) R))
    (hB_ne_zero : ∀ z ∈ Metric.closedBall (0 : ℂ) R', B z ≠ 0)
    {J : ℂ → ℂ}
    (hJ : AnalyticOnNhd ℂ J (Metric.closedBall (0 : ℂ) r1))
    (hJ_zero : J 0 = 0)
    (hJ_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) r1, deriv J z = deriv B z / B z) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r1, deriv J z * B z - deriv B z = 0 := by
  intro z hz
  have h_eq := log_deriv_id hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero hJ hJ_zero hJ_deriv z hz
  rw [h_eq]
  simp
lemma H_derivative_quotient_rule
    {r1 R' R : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R' : r1 < R') (hR'_lt_R : R' < R) (hR_lt_one : R < 1)
    {B : ℂ → ℂ}
    (hB : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) R))
    (hB_ne_zero : ∀ z ∈ Metric.closedBall (0 : ℂ) R', B z ≠ 0)
    {J : ℂ → ℂ}
    (hJ : AnalyticOnNhd ℂ J (Metric.closedBall (0 : ℂ) r1))
    (_hJ_zero : J 0 = 0)
    (_hJ_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) r1, deriv J z = deriv B z / B z) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r1,
      deriv (H_auxiliary hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero J) z =
      (deriv (fun w => Complex.exp (J w)) z * B z - deriv B z * Complex.exp (J z)) / (B z)^2 := by
  intro z hz
  have hzR : z ∈ Metric.closedBall (0 : ℂ) R' := by
    have hzR' : dist z (0 : ℂ) ≤ r1 := hz
    have hR_le : r1 ≤ R' := le_of_lt (hr1_lt_R')
    have hzR'' : dist z (0 : ℂ) ≤ R' := le_trans hzR' hR_le
    simpa using hzR''
  have hB_nz : B z ≠ 0 := hB_ne_zero z hzR
  have hB' : AnalyticOnNhd ℂ B (Metric.closedBall 0 R') := by
    apply AnalyticOnNhd.mono_closedBall R' hB
    assumption
  have hB_diff : DifferentiableAt ℂ B z := (hB' z hzR).differentiableAt
  have hJ_diff : DifferentiableAt ℂ J z := (hJ z hz).differentiableAt
  have hF_diff : DifferentiableAt ℂ (fun w => Complex.exp (J w)) z := hJ_diff.cexp
  have h := deriv_div (hc := hF_diff) (hd := hB_diff) (hx := hB_nz)
  unfold H_auxiliary
  simpa only [Pi.div_def, mul_comm] using h
lemma exp_I_derivative_chain_rule
    {r1 R' R : ℝ}
    (_hr1_pos : 0 < r1) (_hr1_lt_R' : r1 < R') (_hR'_lt_R : R' < R) (_hR_lt_one : R < 1)
    {B : ℂ → ℂ}
    (_hB : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) R))
    (_hB_ne_zero : ∀ z ∈ Metric.closedBall (0 : ℂ) R', B z ≠ 0)
    {J : ℂ → ℂ}
    (hJ : AnalyticOnNhd ℂ J (Metric.closedBall (0 : ℂ) r1))
    (_hJ_zero : J 0 = 0)
    (_hJ_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) r1, deriv J z = deriv B z / B z) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r1,
      deriv (fun w => Complex.exp (J w)) z = deriv J z * Complex.exp (J z) := by
  intro z hz
  have hJ_diff : DifferentiableAt ℂ J z := (hJ z hz).differentiableAt
  have hJ_has : HasDerivAt J (deriv J z) z := hJ_diff.hasDerivAt
  have hcomp := (Complex.hasDerivAt_exp (J z)).comp z hJ_has
  simpa only [Function.comp_def, mul_comm] using hcomp.deriv
lemma H_derivative_calc
    {r1 R' R : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R' : r1 < R') (hR'_lt_R : R' < R) (hR_lt_one : R < 1)
    {B : ℂ → ℂ}
    (hB : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) R))
    (hB_ne_zero : ∀ z ∈ Metric.closedBall (0 : ℂ) R', B z ≠ 0)
    {J : ℂ → ℂ}
    (hJ : AnalyticOnNhd ℂ J (Metric.closedBall (0 : ℂ) r1))
    (hJ_zero : J 0 = 0)
    (hJ_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) r1, deriv J z = deriv B z / B z) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r1,
      deriv (H_auxiliary hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero J) z =
      (deriv J z * B z - deriv B z) * Complex.exp (J z) / (B z)^2 := by
  intro z hz
  have hquot := H_derivative_quotient_rule hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero hJ hJ_zero hJ_deriv z hz
  have hchain := exp_I_derivative_chain_rule hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero hJ hJ_zero hJ_deriv z hz
  rw [hquot, hchain]
  have h1 : deriv J z * Complex.exp (J z) * B z - deriv B z * Complex.exp (J z) =
           Complex.exp (J z) * (deriv J z * B z - deriv B z) := by ring
  rw [h1]
  ring
lemma H_derivative_is_zero
    {r1 R' R : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R' : r1 < R') (hR'_lt_R : R' < R) (hR_lt_one : R < 1)
    {B : ℂ → ℂ}
    (hB : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) R))
    (hB_ne_zero : ∀ z ∈ Metric.closedBall (0 : ℂ) R', B z ≠ 0)
    {J : ℂ → ℂ}
    (hJ : AnalyticOnNhd ℂ J (Metric.closedBall (0 : ℂ) r1))
    (hJ_zero : J 0 = 0)
    (hJ_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) r1, deriv J z = deriv B z / B z) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r1,
      deriv (H_auxiliary hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero J) z = 0 := by
  intro z hz
  have hcalc :=
    H_derivative_calc hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero hJ hJ_zero hJ_deriv z hz
  have hident :=
    log_deriv_identity hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero hJ hJ_zero hJ_deriv z hz
  simpa [hident] using hcalc
lemma zero_mem_closedBall_zero_radius {r1 : ℝ} (hr1 : 0 ≤ r1) : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) r1 := by
  simpa [Metric.mem_closedBall, dist_eq_norm] using hr1
lemma H_deriv_zero_on_closedBall
    {r1 R' R : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R' : r1 < R') (hR'_lt_R : R' < R) (hR_lt_one : R < 1)
    {B : ℂ → ℂ}
    (hB : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) R))
    (hB_ne_zero : ∀ z ∈ Metric.closedBall (0 : ℂ) R', B z ≠ 0)
    {J : ℂ → ℂ}
    (hJ : AnalyticOnNhd ℂ J (Metric.closedBall (0 : ℂ) r1))
    (hJ_zero : J 0 = 0)
    (hJ_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) r1, deriv J z = deriv B z / B z) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r1,
      deriv (H_auxiliary hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero J) z = 0 := by
  simpa using
    (H_derivative_is_zero hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero hJ hJ_zero hJ_deriv)
lemma H_auxiliary_differentiableOn_closedBall
    {r1 R' R : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R' : r1 < R') (hR'_lt_R : R' < R) (hR_lt_one : R < 1)
    {B : ℂ → ℂ}
    (hB : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) R))
    (hB_ne_zero : ∀ z ∈ Metric.closedBall (0 : ℂ) R', B z ≠ 0)
    {J : ℂ → ℂ}
    (hJ : AnalyticOnNhd ℂ J (Metric.closedBall (0 : ℂ) r1)) :
    DifferentiableOn ℂ (H_auxiliary hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero J)
      (Metric.closedBall (0 : ℂ) r1) :=
by
  have hsubset : Metric.closedBall (0 : ℂ) r1 ⊆ Metric.closedBall (0 : ℂ) R := by
    intro z hz
    have hz' : dist z (0 : ℂ) ≤ r1 := by
      simpa [Metric.mem_closedBall] using hz
    have hle : r1 ≤ R := le_of_lt (lt_trans hr1_lt_R' hR'_lt_R)
    have : dist z (0 : ℂ) ≤ R := le_trans hz' hle
    simpa [Metric.mem_closedBall] using this
  have hJ_diff : DifferentiableOn ℂ J (Metric.closedBall (0 : ℂ) r1) :=
    hJ.differentiableOn
  have hB_diff_r1 : DifferentiableOn ℂ B (Metric.closedBall (0 : ℂ) r1) :=
    (hB.differentiableOn).mono hsubset
  have hExp_diff : DifferentiableOn ℂ Complex.exp (Set.univ : Set ℂ) :=
    (Complex.differentiable_exp.differentiableOn)
  have hExp_comp : DifferentiableOn ℂ (fun z => Complex.exp (J z)) (Metric.closedBall (0 : ℂ) r1) := by
    refine hExp_diff.comp hJ_diff ?_
    intro x hx; simp
  have hB_ne_zero_r1 : ∀ z ∈ Metric.closedBall (0 : ℂ) r1, B z ≠ 0 := by
    intro z hz; exact hB_ne_zero z (by
    have x : Metric.closedBall 0 r1 ⊆ Metric.closedBall 0 R' := Metric.closedBall_subset_closedBall (le_of_lt hr1_lt_R')
    simp
    simp at hz
    linarith
    )
  have hdiv : DifferentiableOn ℂ (fun z => Complex.exp (J z) / B z)
      (Metric.closedBall (0 : ℂ) r1) :=
    hExp_comp.div hB_diff_r1 hB_ne_zero_r1
  unfold H_auxiliary
  exact hdiv
lemma hasDerivAt_H_auxiliary_zero_on_closedBall
    {r1 R' R : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R' : r1 < R') (hR'_lt_R : R' < R) (hR_lt_one : R < 1)
    {B : ℂ → ℂ}
    (hB : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) R))
    (hB_ne_zero : ∀ z ∈ Metric.closedBall (0 : ℂ) R', B z ≠ 0)
    {J : ℂ → ℂ}
    (hJ : AnalyticOnNhd ℂ J (Metric.closedBall (0 : ℂ) r1))
    (hJ_zero : J 0 = 0)
    (hJ_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) r1, deriv J z = deriv B z / B z) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r1,
      HasDerivAt (H_auxiliary hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero J) 0 z := by
  intro z hz
  have hzR : z ∈ Metric.closedBall (0 : ℂ) R' := by
    have hzR' : dist z (0 : ℂ) ≤ r1 := by
      simpa [Metric.mem_closedBall] using hz
    have hR_le : r1 ≤ R' := le_of_lt (hr1_lt_R')
    have hzR'' : dist z (0 : ℂ) ≤ R' := le_trans hzR' hR_le
    simpa [Metric.mem_closedBall] using hzR''
  have hBnz : B z ≠ 0 := hB_ne_zero z (hzR)
  have hJ_anal : AnalyticAt ℂ J z := hJ z hz
  have hExp_diff_at_Jz : DifferentiableAt ℂ Complex.exp (J z) :=
    Complex.differentiableAt_exp
  have hc_diff : DifferentiableAt ℂ (fun w => Complex.exp (J w)) z :=
    hExp_diff_at_Jz.comp z hJ_anal.differentiableAt
  have hB' : AnalyticOnNhd ℂ B (Metric.closedBall 0 R') := by
    apply AnalyticOnNhd.mono_closedBall R' hB
    assumption
  have hd_diff : DifferentiableAt ℂ B z := (hB' z hzR).differentiableAt
  have hH_diff : DifferentiableAt ℂ (H_auxiliary hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero J) z := by
    unfold H_auxiliary
    convert! hc_diff.div hd_diff hBnz using 1
  have hH_has : HasDerivAt (H_auxiliary hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero J)
      (deriv (H_auxiliary hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero J) z) z :=
    hH_diff.hasDerivAt
  have hderiv0 : deriv (H_auxiliary hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero J) z = 0 :=
    H_deriv_zero_on_closedBall hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero hJ hJ_zero hJ_deriv z hz
  simpa [hderiv0] using hH_has
lemma fderivWithin_eq_zero_of_derivWithin_eq_zero {s : Set ℂ} {f : ℂ → ℂ} {x : ℂ}
    (_hdiff : DifferentiableWithinAt ℂ f s x)
    (hderiv : derivWithin f s x = 0) :
    fderivWithin ℂ f s x = 0 := by
  rw [← toSpanSingleton_derivWithin, hderiv]
  simp
lemma hasDerivWithinAt_of_hasDerivAt {f : ℂ → ℂ} {s : Set ℂ} {x : ℂ}
    (h : HasDerivAt f 0 x) : HasDerivWithinAt f 0 s x := by
  simpa using h.hasDerivWithinAt
lemma H_auxiliary_fderivWithin_zero_on_closedBall
    {r1 R' R : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R' : r1 < R') (hR'_lt_R : R' < R) (hR_lt_one : R < 1)
    {B : ℂ → ℂ}
    (hB : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) R))
    (hB_ne_zero : ∀ z ∈ Metric.closedBall (0 : ℂ) R', B z ≠ 0)
    {J : ℂ → ℂ}
    (hJ : AnalyticOnNhd ℂ J (Metric.closedBall (0 : ℂ) r1))
    (hJ_zero : J 0 = 0)
    (hJ_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) r1, deriv J z = deriv B z / B z) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r1,
      fderivWithin ℂ (H_auxiliary hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero J)
        (Metric.closedBall (0 : ℂ) r1) z = 0 :=
by
  intro z hz
  have hHasAt :=
    hasDerivAt_H_auxiliary_zero_on_closedBall hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero
      hJ hJ_zero hJ_deriv z hz
  have hHasWithin :
      HasDerivWithinAt (H_auxiliary hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero J) 0
        (Metric.closedBall (0 : ℂ) r1) z :=
    hasDerivWithinAt_of_hasDerivAt hHasAt
  have hdiff : DifferentiableWithinAt ℂ
      (H_auxiliary hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero J)
      (Metric.closedBall (0 : ℂ) r1) z :=
    hHasWithin.differentiableWithinAt
  classical
  have hderivWithin0 :
      derivWithin (H_auxiliary hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero J)
        (Metric.closedBall (0 : ℂ) r1) z = 0 := by
    by_cases hUDc : UniqueDiffWithinAt ℂ (Metric.closedBall (0 : ℂ) r1) z
    · simpa using hHasWithin.derivWithin hUDc
    · simpa using
        (derivWithin_zero_of_not_uniqueDiffWithinAt
          (𝕜 := ℂ)
          (f := H_auxiliary hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero J)
          (s := Metric.closedBall (0 : ℂ) r1) (x := z) hUDc)
  exact fderivWithin_eq_zero_of_derivWithin_eq_zero hdiff hderivWithin0
lemma H_is_constant
    {r1 R' R : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R' : r1 < R') (hR'_lt_R : R' < R) (hR_lt_one : R < 1)
    {B : ℂ → ℂ}
    (hB : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) R))
    (hB_ne_zero : ∀ z ∈ Metric.closedBall (0 : ℂ) R', B z ≠ 0)
    {J : ℂ → ℂ}
    (hJ : AnalyticOnNhd ℂ J (Metric.closedBall (0 : ℂ) r1))
    (hJ_zero : J 0 = 0)
    (hJ_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) r1, deriv J z = deriv B z / B z) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r1,
      H_auxiliary hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero J z =
      H_auxiliary hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero J 0 := by
  intro z hz
  have hs : Convex ℝ (Metric.closedBall (0 : ℂ) r1) := by
    simpa using (convex_closedBall (0 : ℂ) r1)
  have hdiff : DifferentiableOn ℂ (H_auxiliary hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero J)
      (Metric.closedBall (0 : ℂ) r1) :=
    H_auxiliary_differentiableOn_closedBall hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero hJ
  have hfderiv0 : ∀ x ∈ Metric.closedBall (0 : ℂ) r1,
      fderivWithin ℂ (H_auxiliary hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero J)
        (Metric.closedBall (0 : ℂ) r1) x = 0 :=
    H_auxiliary_fderivWithin_zero_on_closedBall hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero hJ hJ_zero hJ_deriv
  have h0mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) r1 :=
    zero_mem_closedBall_zero_radius (le_of_lt hr1_pos)
  have hbound : ∀ x ∈ Metric.closedBall (0 : ℂ) r1,
      ‖fderivWithin ℂ (H_auxiliary hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero J)
          (Metric.closedBall (0 : ℂ) r1) x‖ ≤ 0 := by
    intro x hx
    simp [hfderiv0 x hx]
  have hineq :=
    Convex.norm_image_sub_le_of_norm_fderivWithin_le (𝕜 := ℂ)
      (f := H_auxiliary hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero J)
      (s := Metric.closedBall (0 : ℂ) r1) (x := (0 : ℂ)) (y := z)
      hdiff hbound hs h0mem hz
  have hzero : H_auxiliary hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero J z -
      H_auxiliary hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero J 0 = 0 := by
    have : ‖H_auxiliary hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero J z -
        H_auxiliary hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero J 0‖ ≤ 0 := by
      simpa using hineq
    simpa [norm_le_zero_iff] using this
  simpa [sub_eq_add_neg] using sub_eq_zero.mp hzero
lemma H_is_one
    {r1 R' R : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R' : r1 < R') (hR'_lt_R : R' < R) (hR_lt_one : R < 1)
    {B : ℂ → ℂ}
    (hB : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) R))
    (hB_ne_zero : ∀ z ∈ Metric.closedBall (0 : ℂ) R', B z ≠ 0)
    {J : ℂ → ℂ}
    (hJ : AnalyticOnNhd ℂ J (Metric.closedBall (0 : ℂ) r1))
    (hJ_zero : J 0 = 0)
    (hJ_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) r1, deriv J z = deriv B z / B z) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r1,
      H_auxiliary hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero J z = 1 / B 0 := by
  intro z hz
  have hconst := H_is_constant hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero hJ hJ_zero hJ_deriv z hz
  have h0 := H_at_zero hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero hJ hJ_zero hJ_deriv
  simpa [h0] using hconst
lemma analytic_log_exists
    {r1 R' R : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R' : r1 < R') (hR'_lt_R : R' < R) (hR_lt_one : R < 1)
    {B : ℂ → ℂ}
    (hB : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) R))
    (hB_ne_zero : ∀ z ∈ Metric.closedBall (0 : ℂ) R', B z ≠ 0)
    {J : ℂ → ℂ}
    (hJ : AnalyticOnNhd ℂ J (Metric.closedBall (0 : ℂ) r1))
    (hJ_zero : J 0 = 0)
    (hJ_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) r1, deriv J z = deriv B z / B z) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r1, B z = B 0 * Complex.exp (J z) := by
  intro z hz
  have hH_const := H_is_one hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero hJ hJ_zero hJ_deriv z hz
  unfold H_auxiliary at hH_const
  have hzR : z ∈ Metric.closedBall (0 : ℂ) R' := by
    have hzR' : dist z (0 : ℂ) ≤ r1 := hz
    have hR_le : r1 ≤ R := le_of_lt (lt_trans hr1_lt_R' hR'_lt_R)
    exact le_trans hzR' (by linarith)
  have hBnz : B z ≠ 0 := hB_ne_zero z hzR
  have hR_pos : 0 < R := lt_trans (lt_trans hr1_pos hr1_lt_R') hR'_lt_R
  have hB0nz : B 0 ≠ 0 := hB_ne_zero 0 (by
    simp [Metric.closedBall, dist_zero_right]
    exact le_of_lt (by linarith))
  have heq : Complex.exp (J z) * B 0 = B z := by
    field_simp [hBnz, hB0nz] at hH_const
    exact hH_const
  rw [← heq, mul_comm]
lemma modulus_of_exp_I
    {r1 R' R : ℝ}
    (_hr1_pos : 0 < r1) (_hr1_lt_R' : r1 < R') (_hR'_lt_R : R' < R) (_hR_lt_one : R < 1)
    {B : ℂ → ℂ}
    (_hB : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) R))
    (_hB_ne_zero : ∀ z ∈ Metric.closedBall (0 : ℂ) R', B z ≠ 0)
    {J : ℂ → ℂ}
    (_hJ : AnalyticOnNhd ℂ J (Metric.closedBall (0 : ℂ) r1))
    (_hJ_zero : J 0 = 0)
    (_hJ_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) r1, deriv J z = deriv B z / B z) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r1,
      norm (Complex.exp (J z)) = Real.exp (Complex.re (J z)) := by
  intro z hz
  exact Complex.norm_exp (J z)
lemma modulus_of_B_product_form
    {r1 R' R : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R' : r1 < R') (hR'_lt_R : R' < R) (hR_lt_one : R < 1)
    {B : ℂ → ℂ}
    (hB : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) R))
    (hB_ne_zero : ∀ z ∈ Metric.closedBall (0 : ℂ) R', B z ≠ 0)
    {J : ℂ → ℂ}
    (hJ : AnalyticOnNhd ℂ J (Metric.closedBall (0 : ℂ) r1))
    (hJ_zero : J 0 = 0)
    (hJ_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) r1, deriv J z = deriv B z / B z) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r1,
      norm (B z) = norm (B 0) * norm (Complex.exp (J z)) := by
  intro z hz
  have hBform := analytic_log_exists hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero hJ hJ_zero hJ_deriv z hz
  simpa [norm_mul] using (congrArg norm hBform)
lemma modulus_of_exp_log
    {r1 R' R : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R' : r1 < R') (hR'_lt_R : R' < R) (hR_lt_one : R < 1)
    {B : ℂ → ℂ}
    (hB : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) R))
    (hB_ne_zero : ∀ z ∈ Metric.closedBall (0 : ℂ) R', B z ≠ 0)
    {J : ℂ → ℂ}
    (hJ : AnalyticOnNhd ℂ J (Metric.closedBall (0 : ℂ) r1))
    (hJ_zero : J 0 = 0)
    (hJ_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) r1, deriv J z = deriv B z / B z) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r1,
      norm (B z) = norm (B 0) * Real.exp (Complex.re (J z)) := by
  intro z hz
  rw [modulus_of_B_product_form hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero hJ hJ_zero hJ_deriv z hz]
  rw [modulus_of_exp_I hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero hJ hJ_zero hJ_deriv z hz]
lemma log_modulus_as_sum
    {r1 R' R : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R' : r1 < R') (hR'_lt_R : R' < R) (hR_lt_one : R < 1)
    {B : ℂ → ℂ}
    (hB : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) R))
    (hB_ne_zero : ∀ z ∈ Metric.closedBall (0 : ℂ) R', B z ≠ 0)
    {J : ℂ → ℂ}
    (hJ : AnalyticOnNhd ℂ J (Metric.closedBall (0 : ℂ) r1))
    (hJ_zero : J 0 = 0)
    (hJ_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) r1, deriv J z = deriv B z / B z) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r1,
      Real.log (norm (B z)) =
      Real.log (norm (B 0)) + Real.log (Real.exp (Complex.re (J z))) := by
  intro z hz
  have h_eq := modulus_of_exp_log hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero hJ hJ_zero hJ_deriv z hz
  rw [h_eq, Real.log_mul]
  ·                       
    simp
    apply hB_ne_zero
    rw [Metric.mem_closedBall, dist_self]
    linarith
  ·                                        
    exact Real.exp_ne_zero _
lemma real_log_of_modulus_difference
    {r1 R' R : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R' : r1 < R') (hR'_lt_R : R' < R) (hR_lt_one : R < 1)
    {B : ℂ → ℂ}
    (hB : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) R))
    (hB_ne_zero : ∀ z ∈ Metric.closedBall (0 : ℂ) R', B z ≠ 0)
    {J : ℂ → ℂ}
    (hJ : AnalyticOnNhd ℂ J (Metric.closedBall (0 : ℂ) r1))
    (hJ_zero : J 0 = 0)
    (hJ_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) r1, deriv J z = deriv B z / B z) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r1,
      Real.log (norm (B z)) - Real.log (norm (B 0)) = Complex.re (J z) := by
  intro z hz
  have h_sum := log_modulus_as_sum hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero hJ hJ_zero hJ_deriv z hz
  rw [h_sum]
  rw [Real.log_exp]
  ring
theorem log_of_analytic
    {r1 R' R : ℝ}
    (hr1_pos : 0 < r1) (hr1_lt_R' : r1 < R') (hR'_lt_R : R' < R) (hR_lt_one : R < 1)
    {B : ℂ → ℂ}
    (hB : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) R))
    (hB_ne_zero : ∀ z ∈ Metric.closedBall (0 : ℂ) R', B z ≠ 0) :
    ∃ J_B : ℂ → ℂ,
      AnalyticOnNhd ℂ J_B (Metric.closedBall (0 : ℂ) r1) ∧
      J_B 0 = 0 ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) r1, deriv J_B z = deriv B z / B z) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) r1,
        Real.log (norm (B z)) - Real.log (norm (B 0)) = Complex.re (J_B z)) := by
  have hB_ne_zero_R' : ∀ z ∈ Metric.closedBall (0 : ℂ) R', B z ≠ 0 := hB_ne_zero
  obtain ⟨J_B, hJ, hJ0, hJderiv⟩ :=
    I_is_antiderivative hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero_R'
  refine ⟨J_B, hJ, hJ0, hJderiv, ?_⟩
  intro z hz
  simpa using
    (real_log_of_modulus_difference hr1_pos hr1_lt_R' hR'_lt_R hR_lt_one hB hB_ne_zero hJ hJ0 hJderiv z hz)
end Erdos970
namespace Erdos970
lemma DRinD1 (R : ℝ) (_hR : 0 < R) (hR' : R < 1) :
    Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) 1 := by
  exact Metric.closedBall_subset_ball hR'
def zerosetKfR (R : ℝ) (_hR : 0 < R) (f : ℂ → ℂ) : Set ℂ :=
  {ρ : ℂ | ρ ∈ Metric.closedBall (0 : ℂ) R ∧ f ρ = 0}
lemma lemKinDR (R : ℝ) (hR : 0 < R) (f : ℂ → ℂ) :
    zerosetKfR R hR f ⊆ Metric.closedBall (0 : ℂ) R := by
  intro ρ hρ
  rw [zerosetKfR] at hρ
  exact hρ.1
lemma lemKRinK1 (R : ℝ) (hR : 0 < R) (hR' : R < 1) (f : ℂ → ℂ) :
    zerosetKfR R hR f ⊆ {ρ : ℂ | ρ ∈ Metric.ball (0 : ℂ) 1 ∧ f ρ = 0} := by
  intro ρ hρ
  simp only [zerosetKfR, Set.mem_ofPred_eq] at hρ ⊢
  constructor
  · exact DRinD1 R hR hR' hρ.1
  · exact hρ.2
lemma lem_bolzano_weierstrass {D : Set ℂ} (hD : IsCompact D) {Z : Set ℂ} (hZ_inf : Z.Infinite) (hZ_sub_D : Z ⊆ D) :
    ∃ ρ₀ ∈ D, AccPt ρ₀ (Filter.principal Z) :=
  Set.Infinite.exists_accPt_of_subset_isCompact hZ_inf hD hZ_sub_D
lemma lem_zeros_have_limit_point (R : ℝ) (hR : 0 < R) (f : ℂ → ℂ) (h_Kf_inf : Set.Infinite (zerosetKfR R hR f)) :
    ∃ ρ₀ ∈ Metric.closedBall (0 : ℂ) R, AccPt ρ₀ (Filter.principal (zerosetKfR R hR f)) := by
  apply lem_bolzano_weierstrass
  ·                                                
    rw [← lem_ballDR R hR]
    exact lem_DRcompact R hR
  · exact h_Kf_inf
  · exact lemKinDR R hR f
open Filter Metric Set Bornology Function
lemma lem_identity_theorem (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (ρ₀ : ℂ) (hρ₀_in_D1 : ρ₀ ∈ Metric.ball (0 : ℂ) 1)
    (h_acc : AccPt ρ₀ (Filter.principal ({ρ : ℂ | ρ ∈ Metric.ball (0 : ℂ) 1 ∧ f ρ = 0}))) :
    EqOn f 0 (Metric.ball (0 : ℂ) 1) := by
  have h_subset : Metric.ball (0 : ℂ) 1 ⊆ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall
  have hf_open : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) := AnalyticOnNhd.mono hf h_subset
  have h_conn : IsConnected (Metric.ball (0 : ℂ) 1) := Metric.isConnected_ball (by norm_num : (0 : ℝ) < 1)
  have h_preconn : IsPreconnected (Metric.ball (0 : ℂ) 1) := h_conn.isPreconnected
  have h_zeros_subset : {ρ : ℂ | ρ ∈ Metric.ball (0 : ℂ) 1 ∧ f ρ = 0} ⊆ {z | f z = 0} := by
    intro z hz
    exact hz.2
  have h_acc_zero : AccPt ρ₀ (Filter.principal ({z | f z = 0})) := by
    exact AccPt.mono h_acc (principal_mono.2 h_zeros_subset)
  have h_closure : ρ₀ ∈ closure ({z | f z = 0} \ {ρ₀}) := by
    have h_cluster : ClusterPt ρ₀ (Filter.principal ({z | f z = 0} \ {ρ₀})) :=
      (accPt_principal_iff_clusterPt).mp h_acc_zero
    exact (mem_closure_iff_clusterPt).2 h_cluster
  exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_mem_closure hf_open h_preconn hρ₀_in_D1 h_closure
lemma lem_identity_theoremR (R : ℝ) (hR : 0 < R) (hR' : R < 1)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (ρ₀ : ℂ) (hρ₀_in_DR : ρ₀ ∈ Metric.closedBall (0 : ℂ) R)
    (h_acc : AccPt ρ₀ (Filter.principal ({ρ : ℂ | ρ ∈ Metric.ball (0 : ℂ) 1 ∧ f ρ = 0}))) :
    EqOn f 0 (Metric.ball (0 : ℂ) 1) := by
  have hρ₀_in_D1 : ρ₀ ∈ Metric.ball (0 : ℂ) 1 := DRinD1 R hR hR' hρ₀_in_DR
  exact lem_identity_theorem f hf ρ₀ hρ₀_in_D1 h_acc
lemma lem_identity_theoremKR (R : ℝ) (hR : 0 < R) (hR' : R < 1)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (h_exists_rho0 : ∃ ρ₀ ∈ Metric.closedBall (0 : ℂ) R, AccPt ρ₀ (Filter.principal (zerosetKfR R hR f))) :
    EqOn f 0 (Metric.ball (0 : ℂ) 1) := by
  obtain ⟨ρ₀, hρ₀_in_R, h_acc⟩ := h_exists_rho0
  apply lem_identity_theoremR R hR hR' f hf ρ₀ hρ₀_in_R
  exact AccPt.mono h_acc (principal_mono.2 (lemKRinK1 R hR hR' f))
lemma lem_identity_infiniteKR (R : ℝ) (hR : 0 < R) (hR' : R < 1)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (h_Kf_inf : Set.Infinite (zerosetKfR R hR f)) :
    EqOn f 0 (Metric.ball (0 : ℂ) 1) := by
  have h_exists_rho0 := lem_zeros_have_limit_point R hR f h_Kf_inf
  exact lem_identity_theoremKR R hR hR' f hf h_exists_rho0
lemma lem_Contra_finiteKR (R : ℝ) (hR : 0 < R) (hR' : R < 1)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (h_exists_nonzero : ∃ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0) :
    Set.Finite (zerosetKfR R hR f) := by
  by_contra h_not_finite
  have h_Kf_inf : Set.Infinite (zerosetKfR R hR f) := h_not_finite
  have h_eq_zero := lem_identity_infiniteKR R hR hR' f hf h_Kf_inf
  obtain ⟨z, hz_in_ball, hz_nonzero⟩ := h_exists_nonzero
  have h_f_z_zero : f z = 0 := h_eq_zero hz_in_ball
  exact hz_nonzero h_f_z_zero
open Classical
lemma lem_frho_zero (R R1 : ℝ)
    (hR1_pos : 0 < R1)
    (_hR1_lt_R : R1 < R)
    (f : ℂ → ℂ)
    (_h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (ρ : ℂ) (h_rho_in_KfR1 : ρ ∈ zerosetKfR R1 (by linarith) f) :
    f ρ = 0 := h_rho_in_KfR1.2
lemma lem_m_rho_is_nat (R R1 : ℝ) (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R) (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (hR_lt_1 : R < 1) :
    ∀ (ρ : ℂ) (_h_rho_in_KfR1 : ρ ∈ zerosetKfR R1 (by linarith) f),
    analyticOrderAt f ρ ≠ ⊤ := by
  intro ρ h_rho_in_KfR1
  have hρ_closed_R1 : ρ ∈ Metric.closedBall (0 : ℂ) R1 := h_rho_in_KfR1.1
  have hR1_le_R : R1 ≤ R := by linarith
  have hR1_lt_one : R1 < 1 := by linarith
  have hρ_ball1 : ρ ∈ Metric.ball (0 : ℂ) 1 := by
    have hdist_le : dist ρ (0 : ℂ) ≤ R1 := (Metric.mem_closedBall.mp hρ_closed_R1)
    have hdist_lt : dist ρ (0 : ℂ) < 1 := by linarith
    simpa [Metric.mem_ball] using hdist_lt
  have hf_at_ρ : AnalyticAt ℂ f ρ := by
    have hsubset : Metric.closedBall (0 : ℂ) R1 ⊆ Metric.closedBall (0 : ℂ) 1 :=
      Metric.closedBall_subset_closedBall (le_of_lt hR1_lt_one)
    have hρ_closed1 : ρ ∈ Metric.closedBall (0 : ℂ) 1 := hsubset hρ_closed_R1
    exact h_f_analytic ρ hρ_closed1
  by_contra htop
  have h_eventually_zero : ∀ᶠ z in nhds ρ, f z = 0 := by
    have h_equiv : (analyticOrderAt f ρ = ⊤ ↔ ∀ᶠ z in nhds ρ, f z = 0) := by
      simp [analyticOrderAt, hf_at_ρ]
    exact h_equiv.mp (by simpa using htop)
  have hf_on_ball : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have hz' : z ∈ Metric.closedBall (0 : ℂ) 1 :=
      (Metric.ball_subset_closedBall : Metric.ball (0 : ℂ) 1 ⊆ Metric.closedBall (0 : ℂ) 1) hz
    exact h_f_analytic z hz'
  have h_preconn : IsPreconnected (Metric.ball (0 : ℂ) 1) :=
    (Metric.isConnected_ball (by exact (zero_lt_one : (0 : ℝ) < 1))).isPreconnected
  have h_eqOn_zero : Set.EqOn f 0 (Metric.ball (0 : ℂ) 1) :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hf_on_ball h_preconn hρ_ball1
      h_eventually_zero
  have h0_in_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    simp [Metric.mem_ball]
  have : f 0 = 0 := by
    have h := h_eqOn_zero h0_in_ball
    simpa [Pi.zero_apply] using h
  exact h_f_nonzero_at_zero this
lemma analyticOrderAt_ge_one_of_zero (f : ℂ → ℂ) (z : ℂ) (hf : AnalyticAt ℂ f z) (hz : f z = 0) (hfinite : analyticOrderAt f z ≠ ⊤) : analyticOrderAt f z ≥ 1 := by
  have h_order_ne_zero : analyticOrderAt f z ≠ 0 := by
    intro h_order_zero
    have h_f_ne_zero : f z ≠ 0 := by
      rw [← AnalyticAt.analyticOrderAt_eq_zero hf]
      exact h_order_zero
    exact h_f_ne_zero hz
  cases' h : analyticOrderAt f z with n
  ·                                 
    rw [h] at hfinite
    exact False.elim (hfinite rfl)
  ·                                                 
    rw [h] at h_order_ne_zero
    have n_ne_zero : n ≠ 0 := by
      intro n_zero
      rw [n_zero, Nat.cast_zero] at h_order_ne_zero
      exact h_order_ne_zero rfl
    have n_ge_one : n ≥ 1 := Nat.one_le_iff_ne_zero.mpr n_ne_zero
    exact Nat.cast_le.mpr n_ge_one
lemma lem_m_rho_ge_1 (R R1 : ℝ) (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R) (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (hR_lt_1 : R < 1) :
    ∀ (ρ : ℂ) (_h_rho_in_KfR1 : ρ ∈ zerosetKfR R1 (by linarith) f),
    analyticOrderAt f ρ ≥ 1 := by
  intro ρ h_rho_in_KfR1
  have h_f_rho_zero : f ρ = 0 := lem_frho_zero R R1 hR1_pos hR1_lt_R f h_f_analytic ρ h_rho_in_KfR1
  have h_order_finite : analyticOrderAt f ρ ≠ ⊤ := lem_m_rho_is_nat R R1 hR1_pos hR1_lt_R f h_f_analytic h_f_nonzero_at_zero hR_lt_1 ρ h_rho_in_KfR1
  have h_f_analytic_at_rho : AnalyticAt ℂ f ρ := by
    apply h_f_analytic
    have h_R1_lt_1 : R1 < 1 := by linarith
    have h_rho_in_R1 : ρ ∈ Metric.closedBall 0 R1 := h_rho_in_KfR1.1
    exact Metric.closedBall_subset_closedBall (le_of_lt h_R1_lt_1) h_rho_in_R1
  exact analyticOrderAt_ge_one_of_zero f ρ h_f_analytic_at_rho h_f_rho_zero h_order_finite
noncomputable def Cf
    (R R1 : ℝ)
    (hR1_pos : 0 < R1)
    (_hR1_lt_R : R1 < R)
    (_hR_lt_1 : R < 1)
    (f : ℂ → ℂ)
    (_h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (_h_f_nonzero_at_zero : f 0 ≠ 0)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))                                                        
    (z : ℂ) : ℂ :=
  if hz : z ∈ zerosetKfR R1 (by linarith) f then
    h_σ z z / ∏ ρ ∈ (h_finite_zeros.toFinset.erase z), (z - ρ) ^ (analyticOrderAt f ρ).toNat
  else
    f z / ∏ ρ ∈ h_finite_zeros.toFinset, (z - ρ) ^ (analyticOrderAt f ρ).toNat
lemma lem_denomAnalAt (S : Finset ℂ) (n : ℂ → ℕ)
    (_hn_pos : ∀ s ∈ S, 0 < n s) (w : ℂ) (hw : w ∉ S) :
    AnalyticAt ℂ (fun z => ∏ s ∈ S, (z - s) ^ (n s)) w ∧
    (∏ s ∈ S, (w - s) ^ (n s)) ≠ 0 := by
  constructor
  ·                          
    let f : ℂ → ℂ → ℂ := fun s z => (z - s) ^ (n s)
    have h_each_analytic : ∀ s ∈ S, AnalyticAt ℂ (f s) w := by
      intro s hs
      simp only [f]
      have h_sub : AnalyticAt ℂ (fun z => z - s) w := by
        exact AnalyticAt.sub analyticAt_id analyticAt_const
      exact h_sub.pow (n s)
    have h_prod := Finset.analyticAt_prod S h_each_analytic
    convert! h_prod using 1
    first | rfl | (ext z; simp [f])
  ·                                
    apply Finset.prod_ne_zero_iff.mpr
    intro s hs
    apply pow_ne_zero
    intro h_eq
    have h_w_eq_s : w = s := by
      rwa [← sub_eq_zero]
    rw [h_w_eq_s] at hw
    exact hw hs
lemma lem_ratioAnalAt (w : ℂ) (R R1 : ℝ) (_hR1_lt_R : R1 < R) (_hR_lt_1 : R < 1)
    (h : ℂ → ℂ) (hh : AnalyticAt ℂ h w)
    (S : Finset ℂ) (_hS : ↑S ⊆ Metric.closedBall (0 : ℂ) R1) (n : ℂ → ℕ)
    (hn_pos : ∀ s ∈ S, 0 < n s)
    (hw : w ∈ Metric.closedBall (0 : ℂ) 1 \ ↑S) :
    AnalyticAt ℂ (fun z => h z / ∏ s ∈ S, (z - s) ^ (n s)) w := by
  classical
  have hden := lem_denomAnalAt (S := S) (n := n)
      (_hn_pos := hn_pos) (w := w)
      (hw := by simpa using hw.2)
  exact AnalyticAt.div hh hden.1 hden.2
lemma lem_analytic_zero_factor (R R1 : ℝ) (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (f : ℂ → ℂ) (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (σ : ℂ) (hσ : σ ∈ zerosetKfR R1 (by linarith) f) :
    ∃ h_σ : ℂ → ℂ, AnalyticAt ℂ h_σ σ ∧ h_σ σ ≠ 0 ∧
    ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ z := by
  classical
  have hσ_closed_R1 : σ ∈ Metric.closedBall (0 : ℂ) R1 := hσ.1
  have hR1_le_R : R1 ≤ R := by linarith
  have hR1_lt_one : R1 < 1 := by linarith
  have hσ_closed1 : σ ∈ Metric.closedBall (0 : ℂ) 1 :=
    (Metric.closedBall_subset_closedBall (le_of_lt hR1_lt_one)) hσ_closed_R1
  have hfσ : AnalyticAt ℂ f σ := h_f_analytic σ hσ_closed1
  have h_order_finite : analyticOrderAt f σ ≠ ⊤ :=
    lem_m_rho_is_nat R R1 hR1_pos hR1_lt_R f h_f_analytic h_f_nonzero_at_zero hR_lt_1 σ hσ
  rcases (hfσ.analyticOrderAt_ne_top).mp h_order_finite with ⟨g, hgσ, hgσ_ne, h_eq⟩
  have h_eq' : ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * g z := by
    refine h_eq.mono ?_
    intro z hz
    simpa [smul_eq_mul, analyticOrderNatAt] using hz
  exact ⟨g, hgσ, hgσ_ne, h_eq'⟩
lemma lem_Cf_analytic_off_K
    {R R1 : ℝ} {hR1_pos : 0 < R1} {hR1_lt_R : R1 < R} {hR_lt_1 : R < 1}
    {f : ℂ → ℂ}
    {h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z}
    {h_f_nonzero_at_zero : f 0 ≠ 0}
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (_h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
    (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) R \ zerosetKfR R1 (by linarith) f) :
    AnalyticAt ℂ (Cf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ) z := by
  have h_ratio_analytic : AnalyticAt ℂ (fun w => f w / ∏ ρ ∈ h_finite_zeros.toFinset, (w - ρ) ^ (analyticOrderAt f ρ).toNat) z := by
    apply lem_ratioAnalAt z R R1 hR1_lt_R hR_lt_1 f
    · apply h_f_analytic
      exact Metric.closedBall_subset_closedBall (le_of_lt hR_lt_1) hz.1
    · intro ρ hρ
      have h_mem : ρ ∈ zerosetKfR R1 (by linarith) f := h_finite_zeros.mem_toFinset.mp hρ
      exact h_mem.1
    · intro s hs
      have h_s_in_zeros : s ∈ zerosetKfR R1 (by linarith) f := h_finite_zeros.mem_toFinset.mp hs
      have h_order_ge_1 := lem_m_rho_ge_1 R R1 hR1_pos hR1_lt_R f h_f_analytic h_f_nonzero_at_zero hR_lt_1 s h_s_in_zeros
      have h_order_finite := lem_m_rho_is_nat R R1 hR1_pos hR1_lt_R f h_f_analytic h_f_nonzero_at_zero hR_lt_1 s h_s_in_zeros
      cases' h_cases : analyticOrderAt f s with n
      ·                    
        rw [h_cases] at h_order_finite
        exact False.elim (h_order_finite rfl)
      ·                               
        have n_ge_1 : n ≥ 1 := by
          rw [h_cases] at h_order_ge_1
          exact Nat.cast_le.mp h_order_ge_1
        simp
        exact Nat.pos_iff_ne_zero.mpr (ne_of_gt n_ge_1)
    · constructor
      · exact Metric.closedBall_subset_closedBall (le_of_lt hR_lt_1) hz.1
      ·                                     
        intro h_z_in_finset
        have h_z_in_zeros : z ∈ zerosetKfR R1 (by linarith) f := h_finite_zeros.mem_toFinset.mp h_z_in_finset
        exact hz.2 h_z_in_zeros
  have h_eventually_eq : (fun w => f w / ∏ ρ ∈ h_finite_zeros.toFinset, (w - ρ) ^ (analyticOrderAt f ρ).toNat) =ᶠ[nhds z]
    (fun w => Cf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ w) := by
    have hz_not_in : z ∉ zerosetKfR R1 (by linarith) f := hz.2
    have h_open : IsOpen (Set.compl (zerosetKfR R1 (by linarith) f)) := h_finite_zeros.isClosed.isOpen_compl
    apply Filter.eventually_of_mem (h_open.mem_nhds hz_not_in)
    intro w hw_not_in_compl
    have hw_not_in_zeros : w ∉ zerosetKfR R1 (by linarith) f := hw_not_in_compl
    show f w / ∏ ρ ∈ h_finite_zeros.toFinset, (w - ρ) ^ (analyticOrderAt f ρ).toNat =
         Cf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ w
    rw [Cf, dif_neg hw_not_in_zeros]
  exact h_ratio_analytic.congr h_eventually_eq
lemma lem_Cf_at_sigma_onK
    {R R1 : ℝ} {hR1_pos : 0 < R1} {hR1_lt_R : R1 < R} {hR_lt_1 : R < 1}
    {f : ℂ → ℂ}
    {h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z}
    {h_f_nonzero_at_zero : f 0 ≠ 0}
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (_h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
    (σ : ℂ) (hσ : σ ∈ zerosetKfR R1 (by linarith) f) :
    ∀ᶠ z in nhds σ, z = σ →
      Cf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ z =
      h_σ z z / ∏ ρ ∈ (h_finite_zeros.toFinset.erase σ), (z - ρ) ^ (analyticOrderAt f ρ).toNat := by
  refine Filter.Eventually.of_forall ?_
  intro z hz
  subst hz
  simp [Cf, hσ]
lemma lem_Cf_at_sigma_offK0
    {R R1 : ℝ} {hR1_pos : 0 < R1} {hR1_lt_R : R1 < R} {hR_lt_1 : R < 1}
    {f : ℂ → ℂ}
    {h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z}
    {h_f_nonzero_at_zero : f 0 ≠ 0}
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
    (σ : ℂ) (hσ : σ ∈ zerosetKfR R1 (by linarith) f) :
    ∀ᶠ z in nhds σ, z ≠ σ →
      Cf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ z =
      (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z /
      ∏ ρ ∈ h_finite_zeros.toFinset, (z - ρ) ^ (analyticOrderAt f ρ).toNat := by
  obtain ⟨h_σ_analytic, h_σ_ne_zero, h_f_eq⟩ := h_σ_spec σ hσ
  have h_σ_eventually_nonzero : ∀ᶠ z in nhds σ, h_σ σ z ≠ 0 := by
    have h_cont : ContinuousAt (h_σ σ) σ := h_σ_analytic.continuousAt
    exact h_cont.eventually_ne h_σ_ne_zero
  have h_f_eventually_nonzero : ∀ᶠ z in nhds σ, z ≠ σ → f z ≠ 0 := by
    filter_upwards [h_f_eq, h_σ_eventually_nonzero] with z h_fz_eq h_σz_nonzero
    intro hz_ne
    rw [h_fz_eq]
    apply mul_ne_zero
    · apply pow_ne_zero
      exact sub_ne_zero.mpr hz_ne
    · exact h_σz_nonzero
  have h_eventually_not_in_zeroset : ∀ᶠ z in nhds σ, z ≠ σ → z ∉ zerosetKfR R1 (by linarith) f := by
    filter_upwards [h_f_eventually_nonzero] with z h_fz_nonzero
    intro hz_ne hz_in_zeroset
    exact h_fz_nonzero hz_ne hz_in_zeroset.2
  filter_upwards [h_f_eq, h_eventually_not_in_zeroset] with z h_fz_eq h_not_in_zeroset
  intro hz_ne
  have hz_not_in_K : z ∉ zerosetKfR R1 (by linarith) f := h_not_in_zeroset hz_ne
  unfold Cf
  simp [hz_not_in_K, h_fz_eq]
lemma lem_prod_no_sigma1
    {R R1 : ℝ} {hR1_pos : 0 < R1} {_hR1_lt_R : R1 < R} {_hR_lt_1 : R < 1}
    {f : ℂ → ℂ} {_h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z} {_h_f_nonzero_at_zero : f 0 ≠ 0}
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (σ : ℂ) (hσ : σ ∈ zerosetKfR R1 (by linarith) f) (z : ℂ) :
    ∏ ρ ∈ h_finite_zeros.toFinset, (z - ρ) ^ (analyticOrderAt f ρ).toNat =
    (z - σ) ^ (analyticOrderAt f σ).toNat *
    ∏ ρ ∈ (h_finite_zeros.toFinset.erase σ), (z - ρ) ^ (analyticOrderAt f ρ).toNat := by
  classical
  have hmem : σ ∈ h_finite_zeros.toFinset :=
    (Set.Finite.mem_toFinset (hs := h_finite_zeros)).2 hσ
  simpa using
    (Finset.mul_prod_erase (s := h_finite_zeros.toFinset)
      (f := fun ρ => (z - ρ) ^ (analyticOrderAt f ρ).toNat) (a := σ) hmem).symm
lemma lem_Cf_at_sigma_offK
    {R R1 : ℝ} {hR1_pos : 0 < R1} {hR1_lt_R : R1 < R} {hR_lt_1 : R < 1}
    {f : ℂ → ℂ}
    {h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z}
    {h_f_nonzero_at_zero : f 0 ≠ 0}
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
    (σ : ℂ) (hσ : σ ∈ zerosetKfR R1 (by linarith) f) :
    ∀ᶠ z in nhds σ, z ≠ σ →
      Cf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ z =
      h_σ σ z / ∏ ρ ∈ (h_finite_zeros.toFinset.erase σ), (z - ρ) ^ (analyticOrderAt f ρ).toNat := by
  have h_cf_form := @lem_Cf_at_sigma_offK0 R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ h_σ_spec σ hσ
  filter_upwards [h_cf_form] with z h_cf_z
  intro hz_ne_sigma
  rw [h_cf_z hz_ne_sigma]
  have h_prod_decomp := @lem_prod_no_sigma1 R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros σ hσ z
  rw [h_prod_decomp]
  apply mul_div_mul_left
  apply pow_ne_zero
  exact sub_ne_zero.mpr hz_ne_sigma
lemma lem_Cf_at_sigma
    {R R1 : ℝ} {hR1_pos : 0 < R1} {hR1_lt_R : R1 < R} {hR_lt_1 : R < 1}
    {f : ℂ → ℂ}
    {h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z}
    {h_f_nonzero_at_zero : f 0 ≠ 0}
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
    (σ : ℂ) (hσ : σ ∈ zerosetKfR R1 (by linarith) f) :
    ∀ᶠ z in nhds σ,
      Cf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ z =
      h_σ σ z / ∏ ρ ∈ (h_finite_zeros.toFinset.erase σ), (z - ρ) ^ (analyticOrderAt f ρ).toNat := by
  have h_on := @lem_Cf_at_sigma_onK R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ h_σ_spec σ hσ
  have h_off := @lem_Cf_at_sigma_offK R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ h_σ_spec σ hσ
  filter_upwards [h_on, h_off] with z hz_on hz_off
  by_cases h : z = σ
  ·                                                                
    have eq_result := hz_on h
    rw [h] at eq_result ⊢
    exact eq_result
  ·                                  
    exact hz_off h
lemma lem_h_ratio_anal
    {R R1 : ℝ} {hR1_pos : 0 < R1} {hR1_lt_R : R1 < R} {hR_lt_1 : R < 1}
    {f : ℂ → ℂ}
    {h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z}
    {h_f_nonzero_at_zero : f 0 ≠ 0}
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (σ : ℂ) (_hσ : σ ∈ zerosetKfR R1 (by linarith) f)
    (g : ℂ → ℂ) (hg_analytic : AnalyticAt ℂ g σ) :
    AnalyticAt ℂ
      (fun z => g z / ∏ ρ ∈ (h_finite_zeros.toFinset.erase σ),
        (z - ρ) ^ (analyticOrderAt f ρ).toNat) σ := by
  have hden := lem_denomAnalAt (S := h_finite_zeros.toFinset.erase σ)
    (n := fun ρ => (analyticOrderAt f ρ).toNat)
    (_hn_pos := by
      intro s hs
      have h_s_in_zeros : s ∈ zerosetKfR R1 (by linarith) f := by
        have h_mem_erase : s ∈ h_finite_zeros.toFinset.erase σ := hs
        have h_mem_orig : s ∈ h_finite_zeros.toFinset := Finset.mem_of_mem_erase h_mem_erase
        exact h_finite_zeros.mem_toFinset.mp h_mem_orig
      have h_order_ge_1 := lem_m_rho_ge_1 R R1 hR1_pos hR1_lt_R f h_f_analytic h_f_nonzero_at_zero hR_lt_1 s h_s_in_zeros
      have h_order_finite := lem_m_rho_is_nat R R1 hR1_pos hR1_lt_R f h_f_analytic h_f_nonzero_at_zero hR_lt_1 s h_s_in_zeros
      cases' h_cases : analyticOrderAt f s with n
      ·                    
        rw [h_cases] at h_order_finite
        exact False.elim (h_order_finite rfl)
      ·                               
        have n_ge_1 : n ≥ 1 := by
          rw [h_cases] at h_order_ge_1
          exact Nat.cast_le.mp h_order_ge_1
        simp
        exact Nat.pos_iff_ne_zero.mpr (ne_of_gt n_ge_1))
    (w := σ)
    (hw := by
      simp [Finset.mem_erase])
  exact AnalyticAt.div hg_analytic hden.1 hden.2
lemma lem_Cf_analytic_at_K
    {R R1 : ℝ} {hR1_pos : 0 < R1} {hR1_lt_R : R1 < R} {hR_lt_1 : R < 1}
    {f : ℂ → ℂ}
    {h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z}
    {h_f_nonzero_at_zero : f 0 ≠ 0}
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
    (σ : ℂ) (hσ : σ ∈ zerosetKfR R1 (by linarith) f) :
    AnalyticAt ℂ (Cf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ) σ := by
  have h_eventually_eq := @lem_Cf_at_sigma R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ h_σ_spec σ hσ
  obtain ⟨h_σ_analytic, _, _⟩ := h_σ_spec σ hσ
  have h_ratio_analytic := @lem_h_ratio_anal R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros σ hσ (h_σ σ) h_σ_analytic
  have h_rev_eq : (fun z => h_σ σ z / ∏ ρ ∈ (h_finite_zeros.toFinset.erase σ), (z - ρ) ^ (analyticOrderAt f ρ).toNat) =ᶠ[nhds σ]
                  (Cf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ) := by
    filter_upwards [h_eventually_eq] with z h_z
    exact h_z.symm
  exact AnalyticAt.congr h_ratio_analytic h_rev_eq
lemma lem_f_nonzero_off_K
    {R R1 : ℝ} {hR1_pos : 0 < R1} {_hR1_lt_R : R1 < R} {_hR_lt_1 : R < 1}
    {f : ℂ → ℂ} {_h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z} {_h_f_nonzero_at_zero : f 0 ≠ 0}
    (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) R1 \ zerosetKfR R1 (by linarith) f) :
    f z ≠ 0 := by
  exact fun h => hz.2 ⟨hz.1, h⟩
lemma lem_Cf_nonzero_off_K
    {R R1 : ℝ} {hR1_pos : 0 < R1} {hR1_lt_R : R1 < R} {hR_lt_1 : R < 1}
    {f : ℂ → ℂ}
    {h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z}
    {h_f_nonzero_at_zero : f 0 ≠ 0}
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (_h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
    (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) R1 \ zerosetKfR R1 (by linarith) f) :
    Cf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ z ≠ 0 := by
  have hz_not_in : z ∉ zerosetKfR R1 (by linarith) f := hz.2
  have h_cf_eq : Cf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ z =
    f z / ∏ ρ ∈ h_finite_zeros.toFinset, (z - ρ) ^ (analyticOrderAt f ρ).toNat := by
    unfold Cf
    simp [hz_not_in]
  rw [h_cf_eq]
  apply div_ne_zero
  · apply @lem_f_nonzero_off_K R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero z hz
  · apply Finset.prod_ne_zero_iff.mpr
    intro ρ hρ
    apply pow_ne_zero
    intro h_eq
    have hz_eq_rho : z = ρ := by
      rwa [sub_eq_zero] at h_eq
    have hρ_in : ρ ∈ zerosetKfR R1 (by linarith) f := h_finite_zeros.mem_toFinset.mp hρ
    rw [hz_eq_rho] at hz_not_in
    exact hz_not_in hρ_in
lemma lem_Cf_nonzero_on_K
    {R R1 : ℝ} {hR1_pos : 0 < R1} {hR1_lt_R : R1 < R} {hR_lt_1 : R < 1}
    {f : ℂ → ℂ}
    {h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z}
    {h_f_nonzero_at_zero : f 0 ≠ 0}
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
    (σ : ℂ) (hσ : σ ∈ zerosetKfR R1 (by linarith) f) :
    Cf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ σ ≠ 0 := by
  have hnum : h_σ σ σ ≠ 0 := (h_σ_spec σ hσ).2.1
  have hden :
      (∏ ρ ∈ (h_finite_zeros.toFinset.erase σ),
        (σ - ρ) ^ (analyticOrderAt f ρ).toNat) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro ρ hρmem
    have hρ_ne_σ : ρ ≠ σ := (Finset.mem_erase.mp hρmem).1
    have hσ_ne_ρ : σ ≠ ρ := hρ_ne_σ.symm
    exact pow_ne_zero _ (sub_ne_zero.mpr hσ_ne_ρ)
  have :
      h_σ σ σ /
          ∏ ρ ∈ (h_finite_zeros.toFinset.erase σ),
            (σ - ρ) ^ (analyticOrderAt f ρ).toNat ≠
        0 := by
    exact div_ne_zero hnum hden
  simpa [Cf, hσ] using this
lemma lem_Cf_never_zero
    {R R1 : ℝ} {hR1_pos : 0 < R1} {hR1_lt_R : R1 < R} {hR_lt_1 : R < 1}
    {f : ℂ → ℂ}
    {h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z}
    {h_f_nonzero_at_zero : f 0 ≠ 0}
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
    (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) R1) :
    Cf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ z ≠ 0 := by
  by_cases h : z ∈ zerosetKfR R1 (by linarith) f
  ·                                           
    exact lem_Cf_nonzero_on_K h_finite_zeros h_σ h_σ_spec z h
  ·                                           
    have hz_diff : z ∈ Metric.closedBall (0 : ℂ) R1 \ zerosetKfR R1 (by linarith) f := ⟨hz, h⟩
    exact lem_Cf_nonzero_off_K h_finite_zeros h_σ h_σ_spec z hz_diff
noncomputable def Bf
    (R R1 : ℝ)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (z : ℂ) : ℂ :=
  Cf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ z *
  ∏ ρ ∈ h_finite_zeros.toFinset,
    ((R : ℂ) - star ρ * z / (R : ℂ)) ^ (analyticOrderAt f ρ).toNat
theorem lem_rho_in_disk_R1
    (R R1 : ℝ)
    (hR1_pos : 0 < R1)
    (_hR1_lt_R : R1 < R)
    (f : ℂ → ℂ)
    (ρ : ℂ) (h_rho_in_KfR1 : ρ ∈ zerosetKfR R1 (by linarith) f) :
    norm ρ ≤ R1 := by
  have h_in_ball : ρ ∈ Metric.closedBall (0 : ℂ) R1 := h_rho_in_KfR1.1
  rw [Metric.mem_closedBall, Complex.dist_eq] at h_in_ball
  simp only [sub_zero] at h_in_ball
  exact h_in_ball
theorem lem_zero_not_in_Kf (R R1 : ℝ)
  (hR1_pos : 0 < R1)
  (_hR1_lt_R : R1 < R)
  (f : ℂ → ℂ)
  (_h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z) :
    f 0 ≠ 0 → 0 ∉ zerosetKfR R1 (by linarith) f := by
  intro h_f_zero_ne_zero h_zero_in_KfR1
  have h_f_zero_eq_zero : f 0 = 0 := h_zero_in_KfR1.2
  exact h_f_zero_ne_zero h_f_zero_eq_zero
lemma lem_rho_ne_zero (R R1 : ℝ)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0) :
    ∀ ρ ∈ zerosetKfR R1 (by linarith) f, ρ ≠ 0 := by
  intro ρ h_ρ_in_zeros h_ρ_eq_zero
  rw [h_ρ_eq_zero] at h_ρ_in_zeros
  have h_zero_not_in : 0 ∉ zerosetKfR R1 (by linarith) f :=
    lem_zero_not_in_Kf R R1 hR1_pos hR1_lt_R f h_f_analytic h_f_nonzero_at_zero
  exact h_zero_not_in h_ρ_in_zeros
lemma lem_mod_pos_iff_ne_zero (z : ℂ) : z ≠ 0 → norm z > 0 :=
  lem_abspos z
theorem lem_mod_rho_pos
    (R R1 : ℝ)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0) :
    ∀ (ρ : ℂ), ρ ∈ zerosetKfR R1 (by linarith) f → norm ρ > 0 := by
  intro ρ h_ρ_in_zeros
  have h_ρ_ne_zero : ρ ≠ 0 :=
    lem_rho_ne_zero R R1 hR1_pos hR1_lt_R f h_f_analytic h_f_nonzero_at_zero ρ h_ρ_in_zeros
  exact lem_mod_pos_iff_ne_zero ρ h_ρ_ne_zero
lemma lem_inv_mono_decr (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : 1 / x ≥ 1 / y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  exact one_div_le_one_div_of_le hx hxy
lemma lem_inv_mod_rho_ge_inv_R1 (R R1 : ℝ) (hR1_pos : 0 < R1)
(hR1_lt_R : R1 < R) (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (ρ : ℂ) (h_rho_in_KfR1 : ρ ∈ zerosetKfR R1 (by linarith) f) :
    1 / norm ρ ≥ 1 / R1 := by
  have h_abs_ρ_le_R1 : norm ρ ≤ R1 :=
    lem_rho_in_disk_R1 R R1 hR1_pos hR1_lt_R f ρ h_rho_in_KfR1
  have h_abs_ρ_pos : norm ρ > 0 :=
    lem_mod_rho_pos R R1 hR1_pos hR1_lt_R f h_f_analytic h_f_nonzero_at_zero ρ h_rho_in_KfR1
  have h_R1_pos : R1 > 0 := by
    linarith
  exact lem_inv_mono_decr (norm ρ) R1 h_abs_ρ_pos h_abs_ρ_le_R1
theorem lem_R_div_mod_rho_ge_R_div_R1 (R R1 : ℝ) (hR1_pos : 0 < R1)
(hR1_lt_R : R1 < R) (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0) (ρ : ℂ)
    (h_rho_in_KfR1 : ρ ∈ zerosetKfR R1 (by linarith) f) :
    R / norm ρ ≥ R / R1 := by
  have h_inv_ineq : 1 / norm ρ ≥ 1 / R1 :=
    lem_inv_mod_rho_ge_inv_R1 R R1 hR1_pos hR1_lt_R f h_f_analytic h_f_nonzero_at_zero ρ h_rho_in_KfR1
  have h_R_div_abs_ρ_eq : R * (1 / norm ρ) = R / norm ρ := by ring
  have h_R_div_R1_eq : R * (1 / R1) = R / R1 := by ring
  rw [← h_R_div_abs_ρ_eq, ← h_R_div_R1_eq]
  exact mul_le_mul_of_nonneg_left h_inv_ineq (by linarith)
theorem lem_R_div_mod_rho_ge_R_over_R1 (R R1 : ℝ) (hR1_pos : 0 < R1)
(hR1_lt_R : R1 < R) (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0) (ρ : ℂ)
    (h_rho_in_KfR1 : ρ ∈ zerosetKfR R1 (by linarith) f) :
    R / norm ρ ≥ (R/R1 : ℝ) := by
  have h_ineq1 : R / norm ρ ≥ R / R1 :=
    lem_R_div_mod_rho_ge_R_div_R1 R R1 hR1_pos hR1_lt_R f h_f_analytic h_f_nonzero_at_zero ρ h_rho_in_KfR1
  linarith
theorem lem_mod_of_prod2 {ι : Type*} (K : Finset ι) (w : ι → ℂ) :
    ‖∏ ρ ∈ K, w ρ‖ = ∏ ρ ∈ K, ‖w ρ‖ := by
  classical
  refine Finset.induction_on K ?h0 ?hstep
  · simp
  · intro a s ha ih
    simp [Finset.prod_insert ha, ih]
lemma lem_mod_Bf_is_prod_mod (R R1 : ℝ)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (_h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
    (z : ℂ)
    (hz : z ∉ zerosetKfR R1 (by linarith) f) :
  ‖Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ z‖ =
    ‖f z‖ * ∏ ρ ∈ h_finite_zeros.toFinset,
      ‖(((R : ℂ) - z * star ρ / (R : ℂ)) / (z - ρ)) ^ (analyticOrderAt f ρ).toNat‖ := by
  unfold Bf
  rw [norm_mul]
  rw [lem_mod_of_prod2]
  have hCf : Cf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ z =
    f z / ∏ ρ ∈ h_finite_zeros.toFinset, (z - ρ) ^ (analyticOrderAt f ρ).toNat := by
    unfold Cf
    simp only [hz, ↓reduceDIte]
  rw [hCf, norm_div]
  rw [lem_mod_of_prod2]
  rw [div_mul_eq_mul_div]
  rw [mul_div_assoc]
  rw [← Finset.prod_div_distrib]
  congr 2
  ext ρ
  rw [← norm_div, ← div_pow]
  congr 2
  ring
lemma lem_abs_pow (w : ℂ) (n : ℕ) : ‖w ^ n‖ = ‖w‖ ^ n := by
  simp
lemma lem_mod_Bf_prod_mod (R R1 : ℝ) (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
  (z : ℂ)
  (hz : z ∉ zerosetKfR R1 (by linarith) f) :
  ‖Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ z‖ =
    ‖f z‖ * ∏ ρ ∈ h_finite_zeros.toFinset,
      ‖(((R : ℂ) - z * star ρ / (R : ℂ)) / (z - ρ))‖ ^ (analyticOrderAt f ρ).toNat := by
  have h1 := lem_mod_Bf_is_prod_mod R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ h_σ_spec z hz
  rw [h1]
  congr 2
  ext ρ
  rw [lem_abs_pow]
lemma lem_mod_Bf_at_0 (R R1 : ℝ)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1) (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z) :
    ‖Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ 0‖ =
    ‖f 0‖ * ∏ ρ ∈ h_finite_zeros.toFinset,
      ‖((R : ℂ) / (-ρ))‖ ^ (analyticOrderAt f ρ).toNat := by
  have hz0 : 0 ∉ zerosetKfR R1 (by linarith) f :=
    lem_zero_not_in_Kf R R1 hR1_pos hR1_lt_R f h_f_analytic h_f_nonzero_at_zero
  rw [lem_mod_Bf_prod_mod R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ h_σ_spec 0 hz0]
  congr 2
  ext ρ
  congr 1
  simp only [zero_mul, zero_div, sub_zero, zero_sub]
lemma lem_mod_div_ (w1 w2 : ℂ) (_hw2_ne_zero : w2 ≠ 0) : ‖w1 / w2‖ = ‖w1‖ / ‖w2‖ := by
  simp
lemma lem_mod_div_and_neg (R : ℝ) (hR_pos : 0 < R) (ρ : ℂ) (h_rho_ne_zero : ρ ≠ 0) :
  ‖(R : ℂ) / (-ρ)‖ = R / ‖ρ‖ := by
  have hden : (-ρ) ≠ 0 := by simpa using neg_ne_zero.mpr h_rho_ne_zero
  have hdiv := lem_mod_div_ (R : ℂ) (-ρ) hden
  calc
    ‖(R : ℂ) / (-ρ)‖ = ‖(R : ℂ)‖ / ‖-ρ‖ := hdiv
    _ = ‖(R : ℂ)‖ / ‖ρ‖ := by simp [norm_neg]
    _ = |R| / ‖ρ‖ := by simp
    _ = R / ‖ρ‖ := by simp [abs_of_pos hR_pos]
theorem lem_mod_Bf_at_0_eval  (R R1 : ℝ)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1) (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z) :
    ‖Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ 0‖ =
    ‖f 0‖ * ∏ ρ ∈ h_finite_zeros.toFinset,
      (R / ‖ρ‖) ^ (analyticOrderAt f ρ).toNat := by
  rw [lem_mod_Bf_at_0 R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ h_σ_spec]
  congr 1
  apply Finset.prod_congr rfl
  intro ρ hρ
  have h_ρ_ne_zero : ρ ≠ 0 := by
    have h_ρ_in_zeros : ρ ∈ zerosetKfR R1 (by linarith) f := by
      exact (Set.Finite.mem_toFinset h_finite_zeros).mp hρ
    exact lem_rho_ne_zero R R1 hR1_pos hR1_lt_R f h_f_analytic h_f_nonzero_at_zero ρ h_ρ_in_zeros
  rw [lem_mod_div_and_neg R (by linarith) ρ h_ρ_ne_zero]
theorem lem_mod_Bf_at_0_as_ratio  (R R1 : ℝ)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1) (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z) :
    ‖Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ 0‖ =
    ‖f 0‖ * ∏ ρ ∈ h_finite_zeros.toFinset,
      (R / ‖ρ‖) ^ (analyticOrderAt f ρ).toNat := by
  exact lem_mod_Bf_at_0_eval R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ h_σ_spec
lemma lem_prod_ineq {ι : Type*} (K : Finset ι) (a b : ι → ℝ)
    (h_nonneg : ∀ ρ ∈ K, 0 ≤ a ρ) (h_le : ∀ ρ ∈ K, a ρ ≤ b ρ) :
    ∏ ρ ∈ K, a ρ ≤ ∏ ρ ∈ K, b ρ := by
  exact Finset.prod_le_prod h_nonneg h_le
lemma lem_mod_lower_bound_1 (R R1 : ℝ) (hR1_pos : 0 < R1)
(hR1_lt_R : R1 < R) (f : ℂ → ℂ)
    (_h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (_hf0_eq_one : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (_hR_lt_1 : R < 1) :
    ∏ ρ ∈ h_finite_zeros.toFinset,
      (R/R1 : ℝ) ^ (analyticOrderAt f ρ).toNat ≥ 1 := by
  classical
  set K := h_finite_zeros.toFinset
  have h_base_ge_1 : (1 : ℝ) < (R/R1 : ℝ) := by exact (one_lt_div hR1_pos).mpr hR1_lt_R
  have h :=
    lem_prod_ineq K (fun _ : ℂ => (1 : ℝ))
      (fun ρ : ℂ => (R/R1 : ℝ) ^ (analyticOrderAt f ρ).toNat)
      (by intro ρ hρ; norm_num)
      (by
        intro ρ hρ
        simpa using (one_le_pow₀ (by linarith [h_base_ge_1])))
  simpa [K] using h
theorem lem_mod_Bf_at_0_ge_1 (R R1 : ℝ) (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (hf0_eq_one : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z) :
    ‖Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ 0‖ ≥ 1 := by
  have R_over_R1_nonneg : 1 < R / R1 := by exact (one_lt_div hR1_pos).mpr hR1_lt_R
  have R_over_R1_nonneg : 0 ≤ R / R1 := by linarith
  have h_f_nonzero_at_zero : f 0 ≠ 0 := by
    rw [hf0_eq_one]; norm_num
  rw [lem_mod_Bf_at_0_as_ratio R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros]
  rw [hf0_eq_one, norm_one, one_mul]
  have h_prod_ge : ∏ ρ ∈ h_finite_zeros.toFinset, (R / ‖ρ‖) ^ (analyticOrderAt f ρ).toNat ≥
                   ∏ ρ ∈ h_finite_zeros.toFinset, (R/R1 : ℝ) ^ (analyticOrderAt f ρ).toNat := by
    apply Finset.prod_le_prod
    · intro ρ hρ
      apply pow_nonneg
      apply R_over_R1_nonneg
    · intro ρ hρ
      have h_ρ_in_zeros : ρ ∈ zerosetKfR R1 (by linarith) f := by
        exact (Set.Finite.mem_toFinset h_finite_zeros).mp hρ
      have h_ratio_ge : R / ‖ρ‖ ≥ (R/R1 : ℝ) := by
        have h_norm_abs_eq : ‖ρ‖ = norm ρ := by rfl
        rw [h_norm_abs_eq]
        exact lem_R_div_mod_rho_ge_R_over_R1 R R1 hR1_pos hR1_lt_R f h_f_analytic h_f_nonzero_at_zero ρ h_ρ_in_zeros
      have h_3_2_pos : (1 : ℝ) < (R/R1 : ℝ) := by exact (one_lt_div hR1_pos).mpr hR1_lt_R
      have h_3_2_pos : (0 : ℝ) < (R/R1 : ℝ) := by linarith
      have h_ratio_pos : (0 : ℝ) ≤ R / ‖ρ‖ := by
        linarith [h_ratio_ge]
      exact pow_le_pow_left₀ R_over_R1_nonneg h_ratio_ge (analyticOrderAt f ρ).toNat
  have h_3_2_prod_ge_1 : ∏ ρ ∈ h_finite_zeros.toFinset, (R/R1 : ℝ) ^ (analyticOrderAt f ρ).toNat ≥ 1 :=
    lem_mod_lower_bound_1 R R1 hR1_pos hR1_lt_R f h_f_analytic hf0_eq_one h_finite_zeros hR_lt_1
  exact le_trans h_3_2_prod_ge_1 h_prod_ge
  assumption
lemma lem_finset_prod_analyticAt {α : Type*} {S : Finset α} {g : α → ℂ → ℂ} (w : ℂ) :
  (∀ a ∈ S, AnalyticAt ℂ (g a) w) → AnalyticAt ℂ (fun z => ∏ a ∈ S, g a z) w := by
  intro h
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact analyticAt_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    apply AnalyticAt.fun_mul
    ·                        
      apply h
      exact Finset.mem_insert_self a s
    ·                                                           
      apply ih
      intro b hb
      apply h
      exact Finset.mem_insert_of_mem hb
theorem lem_Bf_is_analytic (R R1 : ℝ) (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1) (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z) :
    AnalyticOnNhd ℂ (Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ) (Metric.closedBall (0 : ℂ) R) := by
  intro z hz
  have h_blaschke_linear : ∀ ρ ∈ h_finite_zeros.toFinset,
    AnalyticAt ℂ (fun w => (R : ℂ) - star ρ * w / (R : ℂ)) z := by
    intro ρ hρ
    have h_eq : (fun w : ℂ => (R : ℂ) - star ρ * w / (R : ℂ)) =
                (fun w : ℂ => (R : ℂ) + (-(star ρ) / (R : ℂ)) * w) := by
      funext w
      field_simp
      ring
    rw [h_eq]
    exact analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have h_powers : ∀ ρ ∈ h_finite_zeros.toFinset,
    AnalyticAt ℂ (fun w => ((R : ℂ) - star ρ * w / (R : ℂ)) ^ (analyticOrderAt f ρ).toNat) z := by
    intro ρ hρ
    exact (h_blaschke_linear ρ hρ).fun_pow _
  have h_product : AnalyticAt ℂ (fun w => ∏ ρ ∈ h_finite_zeros.toFinset,
      ((R : ℂ) - star ρ * w / (R : ℂ)) ^ (analyticOrderAt f ρ).toNat) z := by
    apply lem_finset_prod_analyticAt z
    intro ρ hρ
    apply h_powers
    exact hρ
  by_cases hz_in : z ∈ zerosetKfR R1 (by linarith) f
  ·                                                                                 
    have h_cf_at_sigma := @lem_Cf_analytic_at_K R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ h_σ_spec z hz_in
    exact AnalyticAt.fun_mul h_cf_at_sigma h_product
  ·                                                    
    have hz_in_compl : z ∈ Metric.closedBall (0 : ℂ) R \ zerosetKfR R1 (by linarith) f := by
      constructor
      · exact hz
      · exact hz_in
    have h_cf_off := @lem_Cf_analytic_off_K R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ h_σ_spec z hz_in_compl
    exact AnalyticAt.fun_mul h_cf_off h_product
lemma complex_mul_star_eq_norm_sq (z : ℂ) : z * star z = (‖z‖ ^ 2 : ℂ) := by
  rw [Complex.star_def]
  exact Complex.mul_conj' z
lemma lem_mod_Bf_eq_mod_f_on_boundary (R R1 : ℝ)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z) :
    ∀ z : ℂ, ‖z‖ = R →
      ‖Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ z‖ = ‖f z‖ := by
  intro z hz
  have hz_not_in : z ∉ zerosetKfR R1 (by linarith) f := by
    intro h_in
    have h_norm_le_R1 : ‖z‖ ≤ R1 := by simpa [sub_zero] using (h_in.1 : z ∈ Metric.closedBall (0 : ℂ) R1)
    have h_norm_eq_R : ‖z‖ = R := by simpa using hz
    linarith [h_norm_le_R1, h_norm_eq_R, hR1_lt_R]
  rw [lem_mod_Bf_prod_mod R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ h_σ_spec z hz_not_in]
  have h_each_factor_one : ∀ ρ ∈ h_finite_zeros.toFinset, ‖(((R : ℂ) - z * star ρ / (R : ℂ)) / (z - ρ))‖ = 1 := by
    intro ρ hρ
    have z_ne_rho : z ≠ ρ := by
      intro h_eq
      have rho_in_zeros : ρ ∈ zerosetKfR R1 (by linarith) f := (Set.Finite.mem_toFinset h_finite_zeros).mp hρ
      have rho_bound : ‖ρ‖ ≤ R1 := by
        have h_in_ball : ρ ∈ Metric.closedBall (0 : ℂ) R1 := rho_in_zeros.1
        rw [Metric.mem_closedBall, Complex.dist_eq] at h_in_ball
        simpa using h_in_ball
      have R1_lt_R : R1 < R := by linarith
      rw [← h_eq, hz] at rho_bound
      linarith [R1_lt_R]
    rw [Complex.norm_div]
    have z_conj_eq : z * star z = (R ^ 2 : ℂ) := by
      rw [complex_mul_star_eq_norm_sq z, hz, pow_two]
    have num_rewrite : (R : ℂ) - z * star ρ / (R : ℂ) = ((R : ℂ)^2 - z * star ρ) / (R : ℂ) := by
      have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast (hR1_pos.trans hR1_lt_R).ne'
      field_simp [hRne]
    rw [num_rewrite, Complex.norm_div]
    have factor_eq : (R : ℂ)^2 - z * star ρ = z * star (z - ρ) := by
      rw [← z_conj_eq, star_sub]
      ring
    rw [factor_eq, Complex.norm_mul, norm_star, ←hz]
    have hRpos : 0 < R := hR1_pos.trans hR1_lt_R
    have hnorm_denom : ‖z - ρ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr z_ne_rho)
    simp [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos, hnorm_denom, hRpos.ne']
  have h_prod_one : ∏ ρ ∈ h_finite_zeros.toFinset, ‖(((R : ℂ) - z * star ρ / (R : ℂ)) / (z - ρ))‖ ^ (analyticOrderAt f ρ).toNat = 1 := by
    rw [← Finset.prod_congr rfl (fun ρ hρ => by rw [h_each_factor_one ρ hρ, one_pow])]
    rw [Finset.prod_const_one]
  rw [h_prod_one, mul_one]
lemma lem_Bf_bounded_on_boundary (B R R1 : ℝ) (_hB : 1 < B)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1) (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
    (hf_le_B : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B) :
    ∀ z : ℂ, ‖z‖ = R →
      ‖Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ z‖ ≤ B := by
  intro z hz
  have hz_le : ‖z‖ ≤ R := le_of_eq hz
  have h_eq :=
    lem_mod_Bf_eq_mod_f_on_boundary R R1 (by linarith) hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ h_σ_spec z hz
  simpa [h_eq] using hf_le_B z hz_le
lemma mem_closedBall_of_norm_le {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) : z ∈ Metric.closedBall (0 : ℂ) R := by
  have : dist z (0 : ℂ) ≤ R := by simpa [Complex.dist_eq, sub_zero] using hz
  simpa [Metric.closedBall] using this
lemma closure_ball_eq_closedBall_center (R : ℝ) (hR : 0 < R) :
  closure (Metric.ball (0 : ℂ) R) = Metric.closedBall (0 : ℂ) R := by
  simpa using (closure_ball (x := (0 : ℂ)) (r := R) (ne_of_gt hR))
lemma lem_max_mod_principle_for_Bf (B R : ℝ) (hB : 1 < B) (hR_pos : 0 < R)
    (fB : ℂ → ℂ)
    (h_analytic : AnalyticOnNhd ℂ fB (Metric.closedBall (0 : ℂ) R))
  (h_bd_boundary : ∀ z : ℂ, ‖z‖ = R → ‖fB z‖ ≤ B) :
  ∀ z : ℂ, ‖z‖ ≤ R → ‖fB z‖ ≤ B := by
  intro z hz
  have hB0 : 0 ≤ B := le_of_lt (lt_trans zero_lt_one hB)
  have h_an_on_closure : AnalyticOn ℂ fB (closure (ballDR R)) := by
    simpa [ballDR, closure_ball_eq_closedBall_center R hR_pos] using h_analytic.analyticOn
  have h_le :=
    lem_HardMMP R B hR_pos hB0 fB h_an_on_closure (by
      intro z hzR; exact h_bd_boundary z hzR)
  have hz_cl : z ∈ closure (ballDR R) := by
    have hz_closed : z ∈ Metric.closedBall (0 : ℂ) R := mem_closedBall_of_norm_le hz
    simpa [ballDR, closure_ball_eq_closedBall_center R hR_pos] using hz_closed
  exact h_le z hz_cl
lemma lem_Bf_bounded_in_disk_from_boundary (B R R1 : ℝ)
    (hB : 1 < B)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1) (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
    (h_bd_boundary : ∀ z : ℂ, ‖z‖ = R →
      ‖Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ z‖ ≤ B) :
    ∀ z : ℂ, ‖z‖ ≤ R →
      ‖Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ z‖ ≤ B := by
  have hA := lem_Bf_is_analytic R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ h_σ_spec
  exact lem_max_mod_principle_for_Bf B R hB (by linarith)
    (Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ) hA h_bd_boundary
lemma lem_Bf_bounded_in_disk_from_f (B R R1 : ℝ)
    (hB : 1 < B)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1) (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
    (hf_le_B : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B) :
    ∀ z : ℂ, ‖z‖ ≤ R →
      ‖Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ z‖ ≤ B := by
  intro z hz
  have h_bd_boundary : ∀ z : ℂ, ‖z‖ = R →
      ‖Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ z‖ ≤ B :=
    lem_Bf_bounded_on_boundary B R R1 hB hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ h_σ_spec hf_le_B
  exact (lem_Bf_bounded_in_disk_from_boundary B R R1 hB hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ h_σ_spec h_bd_boundary) z hz
lemma lem_Bf_at_0_le_M (B R R1 : ℝ) (hB : 1 < B)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
    (hf_le_B : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B) :
  ‖Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ 0‖ ≤ B := by
  have h :=
    lem_Bf_bounded_in_disk_from_f B R R1 hB hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ h_σ_spec hf_le_B
  have h0 : ‖(0 : ℂ)‖ ≤ R := by simpa using (le_of_lt (by linarith))
  simpa using h 0 h0
lemma lem_combine_bounds_on_Bf0 (B R R1 : ℝ) (_hB : 1 < B)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (hf0_eq_one : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
    (hBf0 : ‖Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ 0‖ ≤ B) :
    (R / R1 : ℝ) ^ (∑ ρ ∈ h_finite_zeros.toFinset, (analyticOrderAt f ρ).toNat : ℝ) ≤ B := by
  classical
  set K := h_finite_zeros.toFinset
  have hf0_ne0 : f 0 ≠ 0 := by simp [hf0_eq_one]
  have hf0_norm : ‖f 0‖ = 1 := by simp [hf0_eq_one]
  have h_eval0 :=
    lem_mod_Bf_at_0_eval R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic hf0_ne0 h_finite_zeros h_σ h_σ_spec
  have h_eval_prod :
      ‖Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ 0‖
        = ∏ ρ ∈ K, (R / ‖ρ‖) ^ (analyticOrderAt f ρ).toNat := by
    rw [h_eval0, hf0_norm, one_mul]
  have h_base_ge : ∀ ρ ∈ K, R / ‖ρ‖ ≥ (R/R1 : ℝ) := by
    intro ρ hρK
    have hρ_in : ρ ∈ zerosetKfR R1 (by linarith) f := by simpa [K] using hρK
    simpa using
      (lem_R_div_mod_rho_ge_R_over_R1 R R1 hR1_pos hR1_lt_R f h_f_analytic hf0_ne0 ρ hρ_in)
  have R_over_R1_nonneg : 0 ≤ R/R1 := by
    have : 0 ≤ R := by linarith
    apply div_nonneg (by assumption) (le_of_lt hR1_pos)
  have h_prod_le :
      ∏ ρ ∈ K, (R/R1 : ℝ) ^ (analyticOrderAt f ρ).toNat
        ≤ ∏ ρ ∈ K, (R / ‖ρ‖) ^ (analyticOrderAt f ρ).toNat := by
    refine lem_prod_ineq K
      (fun ρ => (R/R1 : ℝ) ^ (analyticOrderAt f ρ).toNat)
      (fun ρ => (R / ‖ρ‖) ^ (analyticOrderAt f ρ).toNat)
      ?h_nonneg ?h_le
    · intro ρ hρK; exact pow_nonneg (R_over_R1_nonneg) _
    · intro ρ hρK
      exact pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ R / R1) (h_base_ge ρ hρK) _
  have h_prod_le_B :
      ∏ ρ ∈ K, (R / R1: ℝ) ^ (analyticOrderAt f ρ).toNat ≤ B := by
    have h_right : ∏ ρ ∈ K, (R / ‖ρ‖) ^ (analyticOrderAt f ρ).toNat =
        ‖Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ 0‖ := by
      simp [h_eval_prod]
    exact le_trans h_prod_le (by simpa [h_right] using hBf0)
  have h_prod_pow_sum :
      (∏ ρ ∈ K, (R/R1 : ℝ) ^ (analyticOrderAt f ρ).toNat)
        = (R/R1 : ℝ) ^ (∑ ρ ∈ K, (analyticOrderAt f ρ).toNat) := by
    simpa using
      (Finset.prod_pow_eq_pow_sum K (fun ρ => (analyticOrderAt f ρ).toNat) (R/R1 : ℝ))
  have h_natPow : (R / R1 : ℝ) ^ (∑ ρ ∈ K, (analyticOrderAt f ρ).toNat) ≤ B := by
    simpa [h_prod_pow_sum] using h_prod_le_B
  set S : ℕ := ∑ ρ ∈ K, (analyticOrderAt f ρ).toNat
  have h_natPowS : (R / R1 : ℝ) ^ S ≤ B := by simpa [S] using h_natPow
  have h_rpowS : (R / R1 : ℝ) ^ (S : ℝ) ≤ B := by
    simpa [(Real.rpow_natCast (R / R1 : ℝ) S)] using h_natPowS
  have h_cast_sum : (S : ℝ)
      = (∑ ρ ∈ K, ((analyticOrderAt f ρ).toNat : ℝ)) := by
    simp [S]
  have : (R / R1 : ℝ) ^ (∑ ρ ∈ K, ((analyticOrderAt f ρ).toNat : ℝ)) ≤ B := by
    simpa [h_cast_sum] using h_rpowS
  simpa [K] using this
lemma lem_jensen_inequality_form (B R R1 : ℝ) (hB : 1 < B)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (hf0_eq_one : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
    (hf_le_B : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B) :
    (R / R1 : ℝ) ^ (∑ ρ ∈ h_finite_zeros.toFinset, (analyticOrderAt f ρ).toNat : ℝ) ≤ B := by
  have hf0_ne0 : f 0 ≠ 0 := by
    rw [hf0_eq_one]; norm_num
  have hBf0 :=
    lem_Bf_at_0_le_M B R R1 hB hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic hf0_ne0 h_finite_zeros h_σ h_σ_spec hf_le_B
  let K := h_finite_zeros.toFinset
  have hres := lem_combine_bounds_on_Bf0 B R R1 hB hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero hf0_eq_one h_finite_zeros h_σ h_σ_spec hBf0
  simpa using hres
lemma lem_log_mono_inc {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : Real.log x ≤ Real.log y := by
  exact Real.log_le_log hx hxy
lemma lem_jensen_log_form (B R R1 : ℝ) (hB : 1 < B)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (hf0_eq_one : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
    (hf_le_B : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B) :
    (∑ ρ ∈ h_finite_zeros.toFinset, ((analyticOrderAt f ρ).toNat : ℝ)) * Real.log (R / R1) ≤ Real.log B := by
  set S : ℝ := ∑ ρ ∈ h_finite_zeros.toFinset, ((analyticOrderAt f ρ).toNat : ℝ)
  have hpow_le : (R / R1 : ℝ) ^ S ≤ B := by
    simpa [S] using
      (lem_jensen_inequality_form B R R1 hB hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero hf0_eq_one h_finite_zeros h_σ h_σ_spec hf_le_B)
  have hbase_pos : 1 < (R / R1 : ℝ) := by exact (one_lt_div hR1_pos).mpr hR1_lt_R
  have hbase_pos' : 0 < (R / R1 : ℝ) := by
    have : 0 < R := by linarith
    linarith
  have hxpos : 0 < (R / R1 : ℝ) ^ S := by
    simpa [S] using Real.rpow_pos_of_pos hbase_pos' S
  have hlog_le : Real.log ((R / R1 : ℝ) ^ S) ≤ Real.log B :=
    lem_log_mono_inc hxpos hpow_le
  have hlog_rpow : Real.log ((R / R1 : ℝ) ^ S) = S * Real.log (R / R1) := by
    simpa using (Real.log_rpow hbase_pos' S)
  simpa [S, hlog_rpow] using hlog_le
lemma lem_sum_m_rho_bound (B R R1 : ℝ) (hB : 1 < B)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (hf0_eq_one : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (hf_le_B : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B)
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z) :
    (∑ ρ ∈ h_finite_zeros.toFinset, ((analyticOrderAt f ρ).toNat : ℝ)) ≤ (1/Real.log (R/R1)) * Real.log B := by
  have h_div_log : (∑ ρ ∈ h_finite_zeros.toFinset, ((analyticOrderAt f ρ).toNat : ℝ)) * Real.log (R/R1) ≤ Real.log B := by
    apply lem_jensen_log_form B R R1 hB hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero hf0_eq_one h_finite_zeros h_σ h_σ_spec hf_le_B
  have log_pos' : R/R1 > 1 := by exact (one_lt_div hR1_pos).mpr hR1_lt_R
  have log_pos : Real.log (R/R1) > 0 := by exact Real.log_pos log_pos'
  calc
    ∑ ρ ∈ h_finite_zeros.toFinset, ↑(analyticOrderAt f ρ).toNat
    _ = 1 / Real.log (R / R1) * (Real.log (R / R1) * (∑ ρ ∈ h_finite_zeros.toFinset, ↑(analyticOrderAt f ρ).toNat)) := by
      field_simp [ne_of_gt log_pos]
    _ ≤ 1 / Real.log (R / R1) * Real.log B := by
      gcongr
      rw [mul_comm]
      exact h_div_log
variable {R R1 r B : ℝ} {f : ℂ → ℂ} {h_σ : ℂ → (ℂ → ℂ)}
variable (hr_pos : 0 < r) (hr_lt_R1 : r < R1) (hR1_lt_R : R1 < R) (hR_lt_1 : R < 1)
variable (hR1_pos : 0 < R1)
variable (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
variable (h_f_zero : f 0 = 1)
variable (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
variable (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
lemma f_zero_ne_zero (h_f_zero : f 0 = 1) : f 0 ≠ 0 := by
  rw [h_f_zero]; simp
lemma Bf_is_analytic_on_disk
    (R R1 : ℝ)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_zero : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z) :
    AnalyticOnNhd ℂ (Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ) (Metric.closedBall (0 : ℂ) R) :=
    let hspec := h_σ_spec
    lem_Bf_is_analytic R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero)
      h_finite_zeros h_σ hspec
lemma lem_Bf_eq_prod_Cf
    (R R1 : ℝ)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (_h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z) :
    ∀ z, Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ z =
      (∏ ρ ∈ h_finite_zeros.toFinset,
        ((R : ℂ) - star ρ * z / (R : ℂ)) ^ (analyticOrderAt f ρ).toNat) *
      (Cf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero_at_zero h_finite_zeros h_σ z) := by
  intro z
  rw [Bf]
  ring
lemma lem_num_prod_never_zero_all
    (R R1 : ℝ)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (_hR_lt_1 : R < 1)
    (f : ℂ → ℂ)
    (_h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (_h_f_nonzero_at_zero : f 0 ≠ 0)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (_h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) R1,
      (∏ ρ ∈ h_finite_zeros.toFinset,
        ((R : ℂ) - star ρ * z / (R : ℂ)) ^ (analyticOrderAt f ρ).toNat) ≠ 0 := by
  intro z hz
  apply Finset.prod_ne_zero_iff.mpr
  intro ρ hρ
  apply pow_ne_zero
  have hρ_mem : ρ ∈ zerosetKfR R1 (by linarith) f := by
    rwa [Set.Finite.mem_toFinset h_finite_zeros] at hρ
  have hρ_bound : ‖ρ‖ ≤ R1 := by
    rw [zerosetKfR] at hρ_mem; simp at hρ_mem; exact hρ_mem.1
  have hz_bound : ‖z‖ ≤ R1 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hz; exact hz
  have hR_pos : (0 : ℝ) < R := lt_trans hR1_pos hR1_lt_R
  have key_positive : (0 : ℝ) < R - R1 * R1 / R := by
    have h1 : R1 * R1 < R * R := by
      apply mul_self_lt_mul_self (le_of_lt hR1_pos) hR1_lt_R
    have h2 : R1 * R1 / R < R := by
      rw [div_lt_iff₀ hR_pos]
      exact h1
    linarith [h2]
  suffices h : (0 : ℝ) < ‖(R : ℂ) - star ρ * z / (R : ℂ)‖ by
    exact norm_pos_iff.mp h
  have triangle_ineq : ‖(R : ℂ) - star ρ * z / (R : ℂ)‖ ≥ ‖(R : ℂ)‖ - ‖star ρ * z / (R : ℂ)‖ :=
    norm_sub_norm_le _ _
  have R_norm_eq : ‖(R : ℂ)‖ = R := by
    rw [Complex.norm_of_nonneg (le_of_lt hR_pos)]
  have product_bound : ‖star ρ * z / (R : ℂ)‖ ≤ R1 * R1 / R := by
    rw [norm_div, norm_mul, norm_star, R_norm_eq]
    have mult_bound : ‖ρ‖ * ‖z‖ ≤ R1 * R1 := by
      exact mul_le_mul hρ_bound hz_bound (norm_nonneg _) (le_of_lt hR1_pos)
    have : ‖ρ‖ * ‖z‖ / R ≤ R1 * R1 / R := by
      exact div_le_div_of_nonneg_right mult_bound (le_of_lt hR_pos)
    exact this
  rw [R_norm_eq] at triangle_ineq
  linarith [triangle_ineq, product_bound, key_positive]
lemma Bf_never_zero
    (R R1 : ℝ)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_zero : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) R1, Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ z ≠ 0 := by
  intro z hz
  rw [lem_Bf_eq_prod_Cf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ h_σ_spec]
  apply mul_ne_zero
  ·                                                                                  
    exact lem_num_prod_never_zero_all R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ h_σ_spec z hz
  ·                                                       
    exact lem_Cf_never_zero h_finite_zeros h_σ h_σ_spec z hz
noncomputable def Lf : ℂ → ℂ :=
  let B_f := Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ
  Classical.choose (log_of_analytic
    (r1 := r) (R' := R1) (R := R)
    hr_pos hr_lt_R1 hR1_lt_R hR_lt_1
    (B := B_f)
    (hB := Bf_is_analytic_on_disk R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_zero h_finite_zeros h_σ h_σ_spec)
    (hB_ne_zero := by
      intro z hz
      have h_num_ne_zero : B_f z ≠ 0 :=
        Bf_never_zero R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_zero h_finite_zeros h_σ h_σ_spec z hz
      assumption
    )
)
lemma Lf_is_analytic
    (r R R1 : ℝ)
    (hr_pos : 0 < r)
    (hr_lt_R1 : r < R1)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_zero : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z) :
    AnalyticOnNhd ℂ (Lf hr_pos hr_lt_R1 hR1_lt_R hR_lt_1 hR1_pos h_f_analytic h_f_zero h_finite_zeros h_σ_spec)
                     (Metric.closedBall (0 : ℂ) r) := by
  unfold Lf
  exact (Classical.choose_spec (log_of_analytic
    (r1 := r) (R' := R1) (R := R)
    hr_pos hr_lt_R1 hR1_lt_R hR_lt_1
    (B := Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ)
    (hB := Bf_is_analytic_on_disk R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_zero h_finite_zeros h_σ h_σ_spec)
    (hB_ne_zero := by
      intro z hz
      exact Bf_never_zero R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_zero h_finite_zeros h_σ h_σ_spec z hz
    )
  )).1
lemma Lf_at_0_is_0
    (r R R1 : ℝ)
    (hr_pos : 0 < r)
    (hr_lt_R1 : r < R1)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_zero : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z) :
    Lf hr_pos hr_lt_R1 hR1_lt_R hR_lt_1 hR1_pos h_f_analytic h_f_zero h_finite_zeros h_σ_spec 0 = 0 := by
  unfold Lf
  let B_f := Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ
  let log_exists := log_of_analytic
    (r1 := r) (R' := R1) (R := R)
    hr_pos hr_lt_R1 hR1_lt_R hR_lt_1
    (B := B_f)
    (hB := Bf_is_analytic_on_disk R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_zero h_finite_zeros h_σ h_σ_spec)
    (hB_ne_zero := by
      intro z hz
      have h_num_ne_zero : B_f z ≠ 0 :=
        Bf_never_zero R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_zero h_finite_zeros h_σ h_σ_spec z hz
      assumption
    )
  exact (Classical.choose_spec log_exists).2.1
lemma lem_BCII {L : ℂ → ℂ} {r M r₁ : ℝ}
    (hr_pos : 0 < r)
    (hM_pos : 0 < M)
    (hr₁_pos : 0 < r₁)
    (hr₁_lt_r : r₁  < r)
    (hL_domain : ∃ U, IsOpen U ∧ Metric.closedBall 0 r ⊆ U ∧ DifferentiableOn ℂ L U)
    (hL0 : L 0 = 0)
    (hre_L_le_M : ∀ w ∈ Metric.closedBall 0 r, (L w).re ≤ M)
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 r₁) :
norm (deriv L z) ≤ (16 * M * r ^ 2) / ((r - r₁) ^ 3) := by
  apply borel_caratheodory_II hr_pos hM_pos hr₁_pos hr₁_lt_r hL_domain hL0 hre_L_le_M hz
lemma re_Lf_as_diff_of_log_mods
    (r R R1 : ℝ)
    (hr_pos : 0 < r)
    (hr_lt_R1 : r < R1)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_zero : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r,
      Complex.re (Lf hr_pos hr_lt_R1 hR1_lt_R hR_lt_1 hR1_pos h_f_analytic h_f_zero h_finite_zeros h_σ_spec z) =
      Real.log (norm (Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ z)) -
      Real.log (norm (Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ 0)) := by
  intro z hz
  let B_f := Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ
  have h_Bf_analytic : AnalyticOnNhd ℂ B_f (Metric.closedBall (0 : ℂ) R) :=
    Bf_is_analytic_on_disk R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_zero h_finite_zeros h_σ h_σ_spec
  have h_Bf_ne_zero : ∀ w ∈ Metric.closedBall (0 : ℂ) R1, B_f w ≠ 0 := by
    intro w hw
    exact Bf_never_zero R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_zero h_finite_zeros h_σ h_σ_spec w hw
  have h_log_exists := log_of_analytic hr_pos hr_lt_R1 hR1_lt_R hR_lt_1 h_Bf_analytic h_Bf_ne_zero
  have h_choose_spec := Classical.choose_spec h_log_exists
  have h_Lf_def : Lf hr_pos hr_lt_R1 hR1_lt_R hR_lt_1 hR1_pos h_f_analytic h_f_zero h_finite_zeros h_σ_spec = Classical.choose h_log_exists := by
    unfold Lf
    simp only [B_f]
  rw [h_Lf_def]
  exact (h_choose_spec.2.2.2 z hz).symm
lemma log_Bf_le_log_B
    (B R R1 : ℝ)
    (_hB : 1 < B)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_zero : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (_h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
    (h_Bf_pos : ∀ z, norm z ≤ R1 →
                0 < norm (Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ z))
    (h_Bf_bound : ∀ z, norm z ≤ R1 →
                  norm (Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ z) ≤ B) :
    ∀ z, norm z ≤ R1 →
      Real.log (norm (Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ z)) ≤ Real.log B := by
  intro z hz
  apply Real.log_le_log
  · exact h_Bf_pos z hz
  · exact h_Bf_bound z hz
lemma log_Bf_le_log_B2
    (B R R1 : ℝ)
    (hB : 1 < B)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_zero : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
    (h_Bf_bound : ∀ z, ‖z‖ ≤ R →
                  ‖Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ z‖ ≤ B) :
    ∀ z, ‖z‖ ≤ R1 →
      Real.log (‖Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ z‖) ≤ Real.log B := by
  apply log_Bf_le_log_B B R R1 hB hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_zero h_finite_zeros h_σ h_σ_spec
  ·                                                  
    intro z hz
    have hz_mem : z ∈ Metric.closedBall (0 : ℂ) R1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hz
    have hBf_ne_zero := Bf_never_zero R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_zero h_finite_zeros h_σ h_σ_spec z hz_mem
    exact norm_pos_iff.mpr hBf_ne_zero
  ·                                                    
    intro z hz
    have hz_le_R : ‖z‖ ≤ R := by linarith [hz, hR1_lt_R]
    exact h_Bf_bound z hz_le_R
lemma log_Bf_le_log_B3
    (B R R1 : ℝ)
    (hB : 1 < B)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_zero : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
    (h_f_bound : ∀ z, norm z ≤ R → norm (f z) ≤ B) :
    ∀ z, norm z ≤ R1 →
      Real.log (norm (Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ z)) ≤ Real.log B := by
  apply log_Bf_le_log_B2 B R R1 hB hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_zero h_finite_zeros h_σ h_σ_spec
  apply lem_Bf_bounded_in_disk_from_f B R R1 hB hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ h_σ_spec
  exact h_f_bound
lemma log_Bf0_ge_0
    (R R1 : ℝ)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_zero : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z) :
    0 ≤ Real.log (‖Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ 0‖) := by
  have h_pos : 0 < (1 : ℝ) := by norm_num
  have h_Bf_ge_1 : 1 ≤ ‖Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ 0‖ :=
    lem_mod_Bf_at_0_ge_1 R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_f_zero h_finite_zeros h_σ h_σ_spec
  have h_log_mono := lem_log_mono_inc h_pos h_Bf_ge_1
  rw [Real.log_one] at h_log_mono
  exact h_log_mono
lemma re_Lf_le_log_B
    (B r R R1 : ℝ)
    (hB : 1 < B)
    (hr_pos : 0 < r)
    (hr_lt_R1 : r < R1)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_zero : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
    (h_f_bound : ∀ z, norm z ≤ R → norm (f z) ≤ B) :
    ∀ z, norm z ≤ r →
      Complex.re (Lf hr_pos hr_lt_R1 hR1_lt_R hR_lt_1 hR1_pos h_f_analytic h_f_zero h_finite_zeros h_σ_spec z) ≤ Real.log B := by
  intro z hz
  rw [re_Lf_as_diff_of_log_mods r R R1 hr_pos hr_lt_R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_zero h_finite_zeros h_σ h_σ_spec z]
  ·                                           
    have hz_apply_BC_to_Lfle_R1 : ‖z‖ ≤ R1 := by linarith [hz, hr_lt_R1]
    have h1 := log_Bf_le_log_B3 B R R1 hB hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_zero h_finite_zeros h_σ h_σ_spec h_f_bound z hz_apply_BC_to_Lfle_R1
    have h2 := log_Bf0_ge_0 R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_zero h_finite_zeros h_σ h_σ_spec
    linarith
  ·                                            
    exact Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hz)
lemma apply_BC_to_Lf
    (B r1 r R R1 : ℝ)
    (hB : 1 < B)
    (hr1_pos : 0 < r1)
    (hr1_lt_r : r1 < r)
    (hr_lt_R1 : r < R1)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_zero : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
    (h_f_bound : ∀ z, norm z ≤ R → norm (f z) ≤ B) :
    ∀ z, norm z ≤ r1 →
      norm (deriv (Lf (lt_trans hr1_pos hr1_lt_r : 0 < r) hr_lt_R1 hR1_lt_R hR_lt_1 hR1_pos h_f_analytic h_f_zero h_finite_zeros h_σ_spec) z) ≤
      (16 * Real.log B * r^2) / (r - r1)^3 := by
  classical
  intro z hz
  have hr_pos : 0 < r := lt_trans hr1_pos hr1_lt_r
  let L := Lf hr_pos hr_lt_R1 hR1_lt_R hR_lt_1 hR1_pos h_f_analytic h_f_zero h_finite_zeros h_σ_spec
  have h_analytic_nhd :=
    Lf_is_analytic r R R1 hr_pos hr_lt_R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_zero h_finite_zeros h_σ h_σ_spec
  let U : Set ℂ :=
    { y | ∃ x ∈ Metric.closedBall (0 : ℂ) r, ∃ s : ℝ, 0 < s ∧ y ∈ Metric.ball x s ∧
        AnalyticOnNhd ℂ L (Metric.ball x s) }
  have hU_open : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro y hy
    rcases hy with ⟨x, hxCB, s, hs_pos, hyin, hAnaBall⟩
    have hnhds : Metric.ball x s ∈ nhds y := (Metric.isOpen_ball.mem_nhds hyin)
    exact Filter.mem_of_superset hnhds (by intro z hz; exact ⟨x, hxCB, s, hs_pos, hz, hAnaBall⟩)
  have hCB_subset : Metric.closedBall (0 : ℂ) r ⊆ U := by
    intro x hx
    have hAt : AnalyticAt ℂ L x := h_analytic_nhd x hx
    rcases AnalyticAt.exists_ball_analyticOnNhd hAt with ⟨s, hs_pos, hAnaBall⟩
    have hx_in_ball : x ∈ Metric.ball x s := by
      simpa [Metric.mem_ball, dist_self] using hs_pos
    exact ⟨x, hx, s, hs_pos, hx_in_ball, hAnaBall⟩
  have hDiffU : DifferentiableOn ℂ L U := by
    intro y hy
    rcases hy with ⟨x, hxCB, s, hs_pos, hy_in, hAnaBall⟩
    have hAt : AnalyticAt ℂ L y := hAnaBall y hy_in
    exact (AnalyticAt.differentiableAt hAt).differentiableWithinAt
  have hL_domain : ∃ U, IsOpen U ∧ Metric.closedBall 0 r ⊆ U ∧ DifferentiableOn ℂ L U :=
    ⟨U, hU_open, hCB_subset, hDiffU⟩
  have hL0 : L 0 = 0 := by
    simpa [L] using (Lf_at_0_is_0 r R R1 hr_pos hr_lt_R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_zero h_finite_zeros h_σ h_σ_spec)
  have hre_L_le_M : ∀ w ∈ Metric.closedBall 0 r, (L w).re ≤ Real.log B := by
    intro w hw
    have hw' : norm w ≤ r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw
    exact re_Lf_le_log_B B r R R1 hB hr_pos hr_lt_R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_zero h_finite_zeros h_σ h_σ_spec h_f_bound w hw'
  have hz' : z ∈ Metric.closedBall 0 r1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hBC :=
    lem_BCII hr_pos (Real.log_pos hB) hr1_pos hr1_lt_r hL_domain hL0 hre_L_le_M hz'
  simpa [L] using hBC
lemma logDerivconst {a : ℂ} {g : ℂ → ℂ} (ha : a ≠ 0) :
    ∀ z, logDeriv (fun w ↦ a * g w) z = logDeriv g z := by
  intro z
  exact logDeriv_const_mul z a ha
lemma Lf_deriv_is_logBf_deriv (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) R1 \ zerosetKfR R1 (by linarith) f,
      logDeriv (fun w ↦ Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ w /
                           Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ 0) z =
      logDeriv (fun w ↦ Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ w) z := by
  intro z _
  have h_eq : (fun w ↦ Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ w /
                       Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ 0) =
              (fun w ↦ (Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ 0)⁻¹ *
                       Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ w) := by
    ext w
    rw [div_eq_mul_inv]
    ring
  rw [h_eq]
  have h0_in_ball : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) R1 := by
    simp [Metric.mem_closedBall]
    exact le_of_lt hR1_pos
  have h_Bf0_ne_zero := Bf_never_zero R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_zero h_finite_zeros h_σ h_σ_spec 0 h0_in_ball
  have h_inv_ne_zero : (Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ 0)⁻¹ ≠ 0 :=
    inv_ne_zero h_Bf0_ne_zero
  exact logDerivconst h_inv_ne_zero z
lemma deriv_over_fun_is_logDeriv {g : ℂ → ℂ} : ∀ z, deriv g z / g z = logDeriv g z := by
  intro z
  rfl
lemma logDerivmul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z)
    (hf_ne : f z ≠ 0) (hg_ne : g z ≠ 0) :
    logDeriv (fun w ↦ f w * g w) z = logDeriv f z + logDeriv g z := by
  exact logDeriv_mul z hf_ne hg_ne hf hg
lemma logDerivprod {K : Finset ℂ} {g : ℂ → ℂ → ℂ} {z : ℂ}
    (hg_diff : ∀ ρ ∈ K, DifferentiableAt ℂ (g ρ) z)
    (hg_ne : ∀ ρ ∈ K, g ρ z ≠ 0) :
    logDeriv (fun w ↦ ∏ ρ ∈ K, g ρ w) z = ∑ ρ ∈ K, logDeriv (g ρ) z := by
  simpa only [Finset.prod_fn] using logDeriv_prod hg_ne hg_diff
lemma logDerivdiv {h g : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z)
    (hh_ne : h z ≠ 0) (hg_ne : g z ≠ 0) :
    logDeriv (fun w ↦ h w / g w) z = logDeriv h z - logDeriv g z := by
  exact logDeriv_div z hh_ne hg_ne hh hg
lemma logDerivfunpow {g : ℂ → ℂ} {z : ℂ} {m : ℕ}
    (hg : DifferentiableAt ℂ g z) :
    logDeriv (fun w ↦ (g w) ^ m) z = m * logDeriv g z := by
  exact logDeriv_fun_pow hg m
lemma z_minus_rho_diff_nonzero {R R1 : ℝ} {f : ℂ → ℂ}
    (hR1_pos : 0 < R1) (_hR1_lt_R : R1 < R) (_hR_lt_1 : R < 1)
    (_h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (_h_f_zero : f 0 = 1)
    (_h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite) :
    ∀ ρ ∈ zerosetKfR R1 (by linarith) f,
    ∀ z ∈ Metric.closedBall (0 : ℂ) R1 \ zerosetKfR R1 (by linarith) f,
    z - ρ ≠ 0 ∧ DifferentiableAt ℂ (fun w ↦ w - ρ) z := by
  intro ρ hρ z hz
  have hz_pair := (Set.mem_sdiff z).1 hz
  have hz_ball : z ∈ Metric.closedBall (0 : ℂ) R1 := hz_pair.1
  have hz_notK : z ∉ zerosetKfR R1 (by linarith) f := hz_pair.2
  have hz_ne_rho : z ≠ ρ := by
    intro h_eq
    exact hz_notK (by simpa [h_eq] using hρ)
  have h_nonzero : z - ρ ≠ 0 := sub_ne_zero.mpr hz_ne_rho
  have hdiff : DifferentiableAt ℂ (fun w => w) z := differentiableAt_fun_id
  have hdiff_sub : DifferentiableAt ℂ (fun w => w - ρ) z := hdiff.sub_const ρ
  exact ⟨h_nonzero, hdiff_sub⟩
lemma blaschke_num_diff_nonzero {R R1 : ℝ} {f : ℂ → ℂ}
    (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R) (_hR_lt_1 : R < 1)
    (_h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (_h_f_zero : f 0 = 1)
    (_h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite) :
    ∀ ρ ∈ zerosetKfR R1 (by linarith) f,
    ∀ z ∈ Metric.closedBall (0 : ℂ) R,
    R - (star ρ) * z / R ≠ 0 ∧ DifferentiableAt ℂ (fun w ↦ R - (star ρ) * w / R) z := by
  intro ρ hρ z hz
  constructor
  · intro hzero
    have hRne : (R : ℂ) ≠ 0 := by
      simpa using (Complex.ofReal_ne_zero.mpr (ne_of_gt (hR1_pos.trans hR1_lt_R)))
    have heq : (R : ℂ) = (star ρ) * z / (R : ℂ) := sub_eq_zero.mp hzero
    have hmul := congrArg (fun t : ℂ => t * (R : ℂ)) heq
    have heq_mul : (R : ℂ) * (R : ℂ) = (star ρ) * z := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, hRne] using hmul
    have hnorm_eq : ‖(R : ℂ)‖ * ‖(R : ℂ)‖ = ‖ρ‖ * ‖z‖ := by
      simpa [Complex.norm_mul, Complex.norm_conj] using congrArg (fun t : ℂ => ‖t‖) heq_mul
    have hz_norm_le : ‖z‖ ≤ R := by
      have hz' : dist z (0 : ℂ) ≤ R := (Metric.mem_closedBall.mp hz)
      simpa [dist_eq_norm] using hz'
    have hrho_norm_le : ‖ρ‖ ≤ R1 := by
      rcases hρ with ⟨hρ_ball, _hρ_zero⟩
      have : dist ρ (0 : ℂ) ≤ R1 := (Metric.mem_closedBall.mp hρ_ball)
      simpa [dist_eq_norm] using this
    have hz_nonneg : 0 ≤ ‖z‖ := by simp
    have hR1_nonneg : 0 ≤ R1 := le_of_lt hR1_pos
    have hle : ‖ρ‖ * ‖z‖ ≤ R1 * R := by
      have h1 : ‖ρ‖ * ‖z‖ ≤ R1 * ‖z‖ := mul_le_mul_of_nonneg_right hrho_norm_le hz_nonneg
      have h2 : R1 * ‖z‖ ≤ R1 * R := mul_le_mul_of_nonneg_left hz_norm_le hR1_nonneg
      exact le_trans h1 h2
    have hnorm_R : ‖(R : ℂ)‖ = R := by
      have h1 : ‖(R : ℂ)‖ = |R| := by simp
      simp [abs_of_pos (hR1_pos.trans hR1_lt_R)]
    have : R * R = ‖ρ‖ * ‖z‖ := by simpa [hnorm_R] using hnorm_eq
    have hle' : R * R ≤ R1 * R := by simpa [this] using hle
    have hposR : 0 < R := hR1_pos.trans hR1_lt_R
    have hposRR : 0 < R * R := by nlinarith [hposR]
    have hlt : R1 * R < R * R := by
      exact mul_lt_mul_of_pos_right hR1_lt_R hposR
    exact (lt_irrefl _ (lt_of_le_of_lt hle' hlt))
  ·                                      
    have h_const : DifferentiableAt ℂ (fun _ : ℂ => (R : ℂ)) z := by
      simp
    have h_id : DifferentiableAt ℂ (fun w : ℂ => w) z := by
      simp
    have h_mul : DifferentiableAt ℂ (fun w : ℂ => (star ρ) * w) z := by
      simpa using h_id.const_mul (star ρ)
    have h_div : DifferentiableAt ℂ (fun w : ℂ => (star ρ) * w / (R : ℂ)) z := by
      simpa [div_eq_mul_inv] using h_mul.mul_const ((R : ℂ)⁻¹)
    simpa using h_const.sub h_div
lemma blaschke_frac_diff_nonzero {R R1 : ℝ} {f : ℂ → ℂ}
    (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R) (hR_lt_1 : R < 1)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_zero : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite) :
    ∀ ρ ∈ zerosetKfR R1 (by linarith) f,
    ∀ z ∈ Metric.closedBall (0 : ℂ) R1 \ zerosetKfR R1 (by linarith) f,
    (R - (star ρ) * z / R) / (z - ρ) ≠ 0 ∧
    DifferentiableAt ℂ (fun w ↦ (R - (star ρ) * w / R) / (w - ρ)) z := by
  intro ρ hρ z hz
  have hden := z_minus_rho_diff_nonzero (R:=R) (R1:=R1) (f:=f) hR1_pos hR1_lt_R hR_lt_1 h_f_analytic h_f_zero h_finite_zeros ρ hρ z hz
  have hden_ne : z - ρ ≠ 0 := hden.1
  have hden_diff : DifferentiableAt ℂ (fun w ↦ w - ρ) z := hden.2
  have hz_in_small : z ∈ Metric.closedBall (0 : ℂ) R1 ∧
      z ∉ zerosetKfR R1 (by linarith) f := by
    simpa [Set.mem_sdiff] using hz
  have hz_small : z ∈ Metric.closedBall (0 : ℂ) R1 := hz_in_small.1
  have hz_dist_le_small : dist z (0 : ℂ) ≤ R1 := by
    simpa [Metric.mem_closedBall] using hz_small
  have hRle : R ≤ 1 := le_of_lt hR_lt_1
  have hR1_le_R : R1 ≤ R := le_of_lt hR1_lt_R
  have hR1_le_1 : R1 ≤ 1 := le_trans hR1_le_R hRle
  have hz_ball1 : z ∈ Metric.closedBall (0 : ℂ) 1 := by
    have hz_le1 : dist z (0 : ℂ) ≤ 1 := le_trans hz_dist_le_small hR1_le_1
    simpa [Metric.mem_closedBall] using hz_le1
  have hz_ballR : z ∈ Metric.closedBall (0 : ℂ) R := by
    have hz_le_R : dist z (0 : ℂ) ≤ R := le_trans hz_dist_le_small (le_of_lt hR1_lt_R)
    simpa [Metric.mem_closedBall] using hz_le_R
  have hnum := blaschke_num_diff_nonzero (R:=R) (R1:=R1) (f:=f) hR1_pos hR1_lt_R hR_lt_1 h_f_analytic h_f_zero h_finite_zeros ρ hρ z hz_ballR
  have hnum_ne : R - (star ρ) * z / R ≠ 0 := hnum.1
  have hnum_diff : DifferentiableAt ℂ (fun w ↦ R - (star ρ) * w / R) z := hnum.2
  refine And.intro ?_ ?_
  · intro h
    have h' : (R - (star ρ) * z / R) * (z - ρ)⁻¹ = 0 := by
      simpa [div_eq_mul_inv] using h
    rcases mul_eq_zero.mp h' with hnum0 | hinv0
    · exact hnum_ne hnum0
    · exact hden_ne (inv_eq_zero.mp hinv0)
  · exact hnum_diff.div hden_diff hden_ne
lemma blaschke_pow_diff_nonzero {R R1 : ℝ} {f : ℂ → ℂ}
    (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R) (hR_lt_1 : R < 1)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_zero : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite) :
    ∀ ρ ∈ zerosetKfR R1 (by linarith) f,
    ∀ z ∈ Metric.closedBall (0 : ℂ) R1 \ zerosetKfR R1 (by linarith) f,
    ((R - (star ρ) * z / R) / (z - ρ)) ^ (analyticOrderAt f ρ).toNat ≠ 0 ∧
    DifferentiableAt ℂ (fun w ↦ ((R - (star ρ) * w / R) / (w - ρ)) ^ (analyticOrderAt f ρ).toNat) z := by
  intro ρ hρ z hz
  have hfrac :=
    blaschke_frac_diff_nonzero (R := R) (R1 := R1) (f := f) hR1_pos hR1_lt_R hR_lt_1 h_f_analytic h_f_zero h_finite_zeros
      ρ hρ z hz
  rcases hfrac with ⟨hne, hdiff⟩
  constructor
  · exact pow_ne_zero _ hne
  · convert! hdiff.pow ((analyticOrderAt f ρ).toNat) using 1
lemma blaschke_prod_diff_nonzero {R R1 : ℝ} {f : ℂ → ℂ}
    (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R) (hR_lt_1 : R < 1)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_zero : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) R1 \ zerosetKfR R1 (by linarith) f,
    (∏ ρ ∈ h_finite_zeros.toFinset, ((R - (star ρ) * z / R) / (z - ρ)) ^ (analyticOrderAt f ρ).toNat) ≠ 0 ∧
    DifferentiableAt ℂ (fun w ↦ ∏ ρ ∈ h_finite_zeros.toFinset,
                        ((R - (star ρ) * w / R) / (w - ρ)) ^ (analyticOrderAt f ρ).toNat) z := by
  intro z hz
  classical
  constructor
  ·                                
    have hne_each : ∀ ρ ∈ h_finite_zeros.toFinset,
        ((R - (star ρ) * z / R) / (z - ρ)) ^ (analyticOrderAt f ρ).toNat ≠ 0 := by
      intro ρ hρ
      have hρ' : ρ ∈ zerosetKfR R1 (by linarith) f :=
        (h_finite_zeros.mem_toFinset).1 hρ
      have hpair :=
        blaschke_pow_diff_nonzero (R := R) (R1 := R1) (f := f)
          hR1_pos hR1_lt_R hR_lt_1 h_f_analytic h_f_zero h_finite_zeros ρ hρ' z hz
      exact hpair.1
    exact (Finset.prod_ne_zero_iff).2 hne_each
  ·                                    
    have hdiff_each : ∀ ρ ∈ h_finite_zeros.toFinset,
        DifferentiableAt ℂ
          (fun w ↦ ((R - (star ρ) * w / R) / (w - ρ)) ^ (analyticOrderAt f ρ).toNat) z := by
      intro ρ hρ
      have hρ' : ρ ∈ zerosetKfR R1 (by linarith) f :=
        (h_finite_zeros.mem_toFinset).1 hρ
      have hpair :=
        blaschke_pow_diff_nonzero (R := R) (R1 := R1) (f := f)
          hR1_pos hR1_lt_R hR_lt_1 h_f_analytic h_f_zero h_finite_zeros ρ hρ' z hz
      exact hpair.2
    have hdiff :=
      (DifferentiableAt.finsetProd (u := h_finite_zeros.toFinset)
        (f := fun ρ => fun w ↦ ((R - (star ρ) * w / R) / (w - ρ)) ^ (analyticOrderAt f ρ).toNat)
        (x := z) hdiff_each)
    have hfun_eq :
        (fun w ↦ ∏ ρ ∈ h_finite_zeros.toFinset,
            ((R - (star ρ) * w / R) / (w - ρ)) ^ (analyticOrderAt f ρ).toNat)
        =
        (∏ ρ ∈ h_finite_zeros.toFinset,
            (fun w ↦ ((R - (star ρ) * w / R) / (w - ρ)) ^ (analyticOrderAt f ρ).toNat)) := by
      funext w
      simp [Finset.prod_apply]
    exact hfun_eq.symm ▸ hdiff
lemma f_diff_nonzero_outside_Kf {R R1 : ℝ} {f : ℂ → ℂ}
    (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (_h_f_zero : f 0 = 1)
    (_h_finite_zeros : (zerosetKfR R1 (by linarith ) f).Finite) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) R1 \ zerosetKfR R1 (by linarith) f,
    f z ≠ 0 ∧ DifferentiableAt ℂ f z := by
  intro z hz
  have hz' : z ∈ Metric.closedBall (0 : ℂ) R1 ∧
      z ∉ zerosetKfR R1 (by linarith) f := by
    simpa [Set.mem_sdiff] using hz
  have hz_in_R1 : z ∈ Metric.closedBall (0 : ℂ) R1 := hz'.1
  have hz_notin : z ∉ zerosetKfR R1 (by linarith) f := hz'.2
  have hz_nonzero : f z ≠ 0 := by
    intro hfz
    exact hz_notin ⟨hz_in_R1, hfz⟩
  have hR1_lt_1 : R1 < 1 := by linarith
  have hsubset1 :
      Metric.closedBall (0 : ℂ) R1 ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball hR1_lt_1
  have hz_in_ball1 : z ∈ Metric.ball (0 : ℂ) 1 := hsubset1 hz_in_R1
  have hz_in_1 : z ∈ Metric.closedBall (0 : ℂ) 1 :=
    Metric.ball_subset_closedBall hz_in_ball1
  have hAna : AnalyticAt ℂ f z := h_f_analytic z hz_in_1
  have hDiff : DifferentiableAt ℂ f z := hAna.differentiableAt
  exact ⟨hz_nonzero, hDiff⟩
lemma logDeriv_fprod_is_sum {R R1 : ℝ} {f : ℂ → ℂ}
    (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_zero : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) R1 \ zerosetKfR R1 (by linarith) f,
    logDeriv (fun w ↦ f w * ∏ ρ ∈ h_finite_zeros.toFinset,
             ((R - (star ρ) * w / R) / (w - ρ)) ^ (analyticOrderAt f ρ).toNat) z =
    logDeriv f z + logDeriv (fun w ↦ ∏ ρ ∈ h_finite_zeros.toFinset,
                            ((R - (star ρ) * w / R) / (w - ρ)) ^ (analyticOrderAt f ρ).toNat) z := by
  intro z hz
  have hf' := f_diff_nonzero_outside_Kf (R:=R) (R1:=R1) (f:=f) hR1_pos hR1_lt_R hR_lt_1 h_f_analytic h_f_zero h_finite_zeros z hz
  rcases hf' with ⟨hf_ne, hf_diff⟩
  have hg' := blaschke_prod_diff_nonzero (R:=R) (R1:=R1) (f:=f) hR1_pos hR1_lt_R hR_lt_1 h_f_analytic h_f_zero h_finite_zeros z hz
  rcases hg' with ⟨hg_ne, hg_diff⟩
  simpa using
    (logDerivmul (f:=f) (g:=fun w ↦ ∏ ρ ∈ h_finite_zeros.toFinset,
        ((R - (star ρ) * w / R) / (w - ρ)) ^ (analyticOrderAt f ρ).toNat) (z:=z)
      hf_diff hg_diff hf_ne hg_ne)
lemma div_mul_eq_mul_mul_inv_fun {α} (f A B : α → ℂ) :
  (fun w => (f w / A w) * B w) = (fun w => f w * (B w * (A w)⁻¹)) := by
  funext w
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]
lemma prod_num_mul_inv_den_eq_prod_ratio_fun_mem
  (K : Finset ℂ) (N D : ℂ → ℂ → ℂ) (m : ℂ → ℕ) :
  (fun w ↦ (∏ ρ ∈ K, (N ρ w) ^ (m ρ)) * (∏ ρ ∈ K, (D ρ w) ^ (m ρ))⁻¹)
  = (fun w ↦ ∏ ρ ∈ K, ((N ρ w / D ρ w) ^ (m ρ))) := by
  funext w
  classical
  calc
    (∏ ρ ∈ K, (N ρ w) ^ (m ρ)) * (∏ ρ ∈ K, (D ρ w) ^ (m ρ))⁻¹
        = (∏ ρ ∈ K, (N ρ w) ^ (m ρ)) / (∏ ρ ∈ K, (D ρ w) ^ (m ρ)) := by
          simp [div_eq_mul_inv]
    _ = ∏ ρ ∈ K, ((N ρ w) ^ (m ρ) / (D ρ w) ^ (m ρ)) := by
          simp
    _ = ∏ ρ ∈ K, ((N ρ w / D ρ w) ^ (m ρ)) := by
          refine Finset.prod_congr rfl ?_
          intro ρ hρ
          have hpow_div :
              (N ρ w / D ρ w) ^ (m ρ)
                = (N ρ w) ^ (m ρ) / (D ρ w) ^ (m ρ) := by
            calc
              (N ρ w / D ρ w) ^ (m ρ)
                  = (N ρ w * (D ρ w)⁻¹) ^ (m ρ) := by
                        simp [div_eq_mul_inv]
              _ = (N ρ w) ^ (m ρ) * ((D ρ w)⁻¹) ^ (m ρ) := by
                        simpa using (mul_pow (N ρ w) ((D ρ w)⁻¹) (m ρ))
              _ = (N ρ w) ^ (m ρ) * ((D ρ w) ^ (m ρ))⁻¹ := by
                        simp
              _ = (N ρ w) ^ (m ρ) / (D ρ w) ^ (m ρ) := by
                        simp [div_eq_mul_inv]
          simpa using hpow_div.symm
lemma logDeriv_congr_of_eventuallyEq {f g : ℂ → ℂ} {z : ℂ}
  (hfg : f =ᶠ[nhds z] g) : logDeriv f z = logDeriv g z := by
  have hval : f z = g z := Filter.EventuallyEq.eq_of_nhds hfg
  have hderiv_eq_ev : deriv f =ᶠ[nhds z] deriv g := hfg.deriv
  have hderiv : deriv f z = deriv g z := Filter.EventuallyEq.eq_of_nhds hderiv_eq_ev
  have hf := deriv_over_fun_is_logDeriv (g := f) z
  have hg := deriv_over_fun_is_logDeriv (g := g) z
  simp [hf.symm, hg.symm, hval, hderiv]
lemma logDeriv_Bf_is_sum :
    ∀ z ∈ Metric.closedBall (0 : ℂ) R1 \
          zerosetKfR R1 (by linarith) f,
    logDeriv (Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ) z =
    logDeriv f z +
      logDeriv
        (fun w ↦
          ∏ ρ ∈ h_finite_zeros.toFinset,
            ((R - (star ρ) * w / R) / (w - ρ)) ^ (analyticOrderAt f ρ).toNat) z := by
  classical
  intro z hz
  set K : Finset ℂ := h_finite_zeros.toFinset
  let A : ℂ → ℂ := fun w => ∏ ρ ∈ K, (w - ρ) ^ (analyticOrderAt f ρ).toNat
  let BN : ℂ → ℂ := fun w => ∏ ρ ∈ K, (R - (star ρ) * w / R) ^ (analyticOrderAt f ρ).toNat
  let RatProd : ℂ → ℂ :=
    fun w => ∏ ρ ∈ K, ((R - (star ρ) * w / R) / (w - ρ)) ^ (analyticOrderAt f ρ).toNat
  set S : Set ℂ := zerosetKfR R1 (by linarith) f
  have hS_fin : S.Finite := h_finite_zeros
  have hU_open : IsOpen Sᶜ := hS_fin.isClosed.isOpen_compl
  have hz_notin : z ∉ S := by
    rcases hz with ⟨_, hnotin⟩; exact hnotin
  have hzU : z ∈ Sᶜ := by simpa [Set.mem_compl] using hz_notin
  have hU_mem : Sᶜ ∈ nhds z := hU_open.mem_nhds hzU
  have h_ev :
      (fun w ↦ Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ w)
        =ᶠ[nhds z]
      (fun w ↦ f w * RatProd w) := by
    refine Filter.eventually_of_mem hU_mem ?_
    intro w hwU
    have hw_notin : w ∉ S := by simpa [Set.mem_compl] using hwU
    have hBf_w :
        Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ w
          = Cf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ w * BN w := by
      simp [Bf, BN, K]
    have hCf_w :
        Cf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ w
          = f w / A w := by
      simp [Cf, S, A, K, hw_notin]
    have h_eq1 := div_mul_eq_mul_mul_inv_fun (f := f) (A := A) (B := BN)
    have h_eq1_w : (f w / A w) * BN w = f w * (BN w * (A w)⁻¹) := by
      simpa using congrArg (fun g : (ℂ → ℂ) => g w) h_eq1
    have h_eq2 :=
      prod_num_mul_inv_den_eq_prod_ratio_fun_mem
        (K := K)
        (N := fun ρ w ↦ (R - (star ρ) * w / R))
        (D := fun ρ w ↦ (w - ρ))
        (m := fun ρ ↦ (analyticOrderAt f ρ).toNat)
    have h_eq2_w : BN w * (A w)⁻¹ = RatProd w := by
      simpa [BN, A, RatProd] using congrArg (fun g : (ℂ → ℂ) => g w) h_eq2
    calc
      Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ w
          = (f w / A w) * BN w := by simpa [hCf_w] using hBf_w
      _ = f w * (BN w * (A w)⁻¹) := h_eq1_w
      _ = f w * RatProd w := by simp [h_eq2_w]
  have hlog_congr := logDeriv_congr_of_eventuallyEq (f := fun w ↦
      Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ w)
      (g := fun w ↦ f w * RatProd w) (z := z) h_ev
  have hsum :=
    (logDeriv_fprod_is_sum (R:=R) (R1:=R1) (f:=f)
      hR1_pos hR1_lt_R hR_lt_1 h_f_analytic h_f_zero h_finite_zeros z hz)
  simpa [RatProd, K] using hlog_congr.trans hsum
lemma logDeriv_def_as_frac {f : ℂ → ℂ} {z : ℂ}
    (_hf : DifferentiableAt ℂ f z) (_hf_ne : f z ≠ 0) :
    logDeriv f z = deriv f z / f z := by
  simp [logDeriv]
theorem ball_containment {r R1 : ℝ} (_hr_pos : 0 < r) (hr_lt_R1 : r < R1) (z : ℂ) (hz : z ∈ Metric.closedBall 0 r) : z ∈ Metric.closedBall 0 R1 := by
  simp at *
  exact le_trans hz (le_of_lt hr_lt_R1)
theorem in_r_minus_kf {R1 r : ℝ} {f : ℂ → ℂ}
  (hr_pos : 0 < r)
  (hr_lt_R1 : r < R1)
  (z : ℂ)
  (hz : z ∈ Metric.closedBall 0 r \ zerosetKfR R1 (by linarith) f) :
   z ∈ Metric.closedBall 0 R1 \ zerosetKfR R1 (by linarith) f := by
  obtain ⟨h1, h2⟩ := hz
  have : z ∈ Metric.closedBall 0 R1 := by
    apply ball_containment hr_pos hr_lt_R1 z h1
  constructor <;> assumption
lemma Lf_deriv_step1 :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r \ zerosetKfR R1 (by linarith) f,
    deriv (Lf hr_pos hr_lt_R1 hR1_lt_R hR_lt_1 hR1_pos h_f_analytic h_f_zero h_finite_zeros h_σ_spec) z =
    deriv f z / f z + logDeriv (fun w ↦ ∏ ρ ∈ h_finite_zeros.toFinset,
                                ((R - (star ρ) * w / R) / (w - ρ)) ^ (analyticOrderAt f ρ).toNat) z := by
  intro z hz
  have hz' : z ∈ Metric.closedBall (0 : ℂ) r ∧ z ∉ zerosetKfR R1 (by linarith) f := by
    simpa [Set.mem_sdiff] using hz
  have hz_ball : z ∈ Metric.closedBall (0 : ℂ) r := hz'.1
  have hLf :=
    (Lf_deriv_is_logBf_deriv hr_pos hr_lt_R1 hR1_lt_R hR_lt_1 hR1_pos h_f_analytic h_f_zero h_finite_zeros h_σ_spec
      z (in_r_minus_kf hr_pos hr_lt_R1 _ hz)).symm
  have hsum :
      logDeriv (fun w ↦
        Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero)
          h_finite_zeros h_σ w) z =
      logDeriv f z +
        logDeriv (fun w ↦ ∏ ρ ∈ h_finite_zeros.toFinset,
            ((R - (star ρ) * w / R) / (w - ρ)) ^ (analyticOrderAt f ρ).toNat) z := by
    have h :=
      (logDeriv_Bf_is_sum (R := R) (R1 := R1) (r := r) (f := f) (h_σ := h_σ)
        hr_pos hr_lt_R1 hR1_lt_R hR_lt_1 hR1_pos h_f_analytic h_f_zero h_finite_zeros) z (in_r_minus_kf hr_pos hr_lt_R1 _ hz)
    simpa using h
  obtain ⟨hf_ne, hfdiff⟩ :=
    f_diff_nonzero_outside_Kf (R := R) (R1 := R1) (f := f)
      hR1_pos hR1_lt_R hR_lt_1 h_f_analytic h_f_zero h_finite_zeros z (in_r_minus_kf hr_pos hr_lt_R1 _ hz)
  have hfrac : logDeriv f z = deriv f z / f z :=
    logDeriv_def_as_frac (f := f) (z := z) hfdiff hf_ne
  have hLf_eq_logDerivBf :
      deriv (Lf hr_pos hr_lt_R1 hR1_lt_R hR_lt_1 hR1_pos h_f_analytic h_f_zero h_finite_zeros h_σ_spec) z =
      logDeriv (fun w ↦
        Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero)
          h_finite_zeros h_σ w) z := by
    have hz_in_r : z ∈ Metric.closedBall (0 : ℂ) r := hz_ball
    let B_f : ℂ → ℂ :=
      fun w => Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero) h_finite_zeros h_σ w
    let log_exists := log_of_analytic
      (r1 := r) (R' := R1) (R := R)
      hr_pos hr_lt_R1 hR1_lt_R hR_lt_1
      (B := B_f)
      (hB := Bf_is_analytic_on_disk R R1 hR1_pos hR1_lt_R hR_lt_1
                f h_f_analytic h_f_zero h_finite_zeros h_σ h_σ_spec)
      (hB_ne_zero := by
        intro w hw
        exact Bf_never_zero R R1 hR1_pos hR1_lt_R hR_lt_1
          f h_f_analytic h_f_zero h_finite_zeros h_σ h_σ_spec w hw)
    have hderiv_all : ∀ w ∈ Metric.closedBall (0 : ℂ) r,
        deriv (Classical.choose log_exists) w = deriv B_f w / B_f w :=
      (Classical.choose_spec log_exists).2.2.1
    have hderiv_Lf :
        deriv (Lf hr_pos hr_lt_R1 hR1_lt_R hR_lt_1 hR1_pos
                    h_f_analytic h_f_zero h_finite_zeros h_σ_spec) z
          = deriv B_f z / B_f z := by
      unfold Lf
      simpa using hderiv_all z hz_in_r
    have h_as_log : deriv B_f z / B_f z = logDeriv B_f z :=
      deriv_over_fun_is_logDeriv (g := B_f) z
    simpa [B_f] using hderiv_Lf.trans h_as_log
  calc
    deriv (Lf hr_pos hr_lt_R1 hR1_lt_R hR_lt_1 hR1_pos h_f_analytic h_f_zero h_finite_zeros h_σ_spec) z
        = logDeriv (fun w ↦
            Bf R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic (f_zero_ne_zero h_f_zero)
              h_finite_zeros h_σ w) z := hLf_eq_logDerivBf
    _ = logDeriv f z +
          logDeriv (fun w ↦ ∏ ρ ∈ h_finite_zeros.toFinset,
              ((R - (star ρ) * w / R) / (w - ρ)) ^ (analyticOrderAt f ρ).toNat) z := hsum
    _ = deriv f z / f z +
          logDeriv (fun w ↦ ∏ ρ ∈ h_finite_zeros.toFinset,
              ((R - (star ρ) * w / R) / (w - ρ)) ^ (analyticOrderAt f ρ).toNat) z := by
            simp [hfrac]
lemma logDeriv_prod_is_sum {R R1 : ℝ} {f : ℂ → ℂ}
    (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R) (hR_lt_1 : R < 1)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_zero : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) R1 \ zerosetKfR R1 (by linarith) f,
    logDeriv (fun w ↦ ∏ ρ ∈ h_finite_zeros.toFinset,
             ((R - (star ρ) * w / R) / (w - ρ)) ^ (analyticOrderAt f ρ).toNat) z =
    ∑ ρ ∈ h_finite_zeros.toFinset, logDeriv (fun w ↦
              ((R - (star ρ) * w / R) / (w - ρ)) ^ (analyticOrderAt f ρ).toNat) z := by
  intro z hz
  have hdiff : ∀ ρ ∈ h_finite_zeros.toFinset,
      DifferentiableAt ℂ (fun w ↦ ((R - (star ρ) * w / R) / (w - ρ)) ^ (analyticOrderAt f ρ).toNat) z := by
    intro ρ hρ
    have hρmem : ρ ∈ zerosetKfR R1 (by linarith) f :=
      (h_finite_zeros.mem_toFinset).mp hρ
    have h := blaschke_pow_diff_nonzero (R:=R) (R1:=R1) (f:=f) hR1_pos hR1_lt_R hR_lt_1 h_f_analytic h_f_zero h_finite_zeros ρ hρmem z hz
    exact h.2
  have hne : ∀ ρ ∈ h_finite_zeros.toFinset,
      ((R - (star ρ) * z / R) / (z - ρ)) ^ (analyticOrderAt f ρ).toNat ≠ 0 := by
    intro ρ hρ
    have hρmem : ρ ∈ zerosetKfR R1 (by linarith) f :=
      (h_finite_zeros.mem_toFinset).mp hρ
    have h := blaschke_pow_diff_nonzero (R:=R) (R1:=R1) (f:=f) hR1_pos hR1_lt_R hR_lt_1 h_f_analytic h_f_zero h_finite_zeros ρ hρmem z hz
    exact h.1
  simpa using
    (logDerivprod (K := h_finite_zeros.toFinset)
      (g := fun ρ w ↦ ((R - (star ρ) * w / R) / (w - ρ)) ^ (analyticOrderAt f ρ).toNat)
      (z := z) hdiff hne)
lemma logDeriv_power_is_mul {R R1 : ℝ} {f : ℂ → ℂ}
    (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R) (hR_lt_1 : R < 1)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_zero : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) R1 \ zerosetKfR R1 (by linarith) f,
    ∀ ρ ∈ h_finite_zeros.toFinset,
    logDeriv (fun w ↦ ((R - (star ρ) * w / R) / (w - ρ)) ^ (analyticOrderAt f ρ).toNat) z =
    (analyticOrderAt f ρ).toNat * logDeriv (fun w ↦ (R - (star ρ) * w / R) / (w - ρ)) z := by
  intro z hz ρ hρFin
  have hρmem : ρ ∈ zerosetKfR R1 (by linarith) f := by
    simpa using (h_finite_zeros.mem_toFinset.mp hρFin)
  have hfrac :=
    blaschke_frac_diff_nonzero (R := R) (R1 := R1) (f := f) hR1_pos hR1_lt_R hR_lt_1 h_f_analytic h_f_zero h_finite_zeros
      ρ hρmem z hz
  rcases hfrac with ⟨_hneq, hdiff⟩
  simpa using
    (logDerivfunpow (g := fun w ↦ (R - (star ρ) * w / R) / (w - ρ)) (z := z)
      (m := (analyticOrderAt f ρ).toNat) hdiff)
lemma logDeriv_prod_is_sum_mul {R R1 : ℝ} {f : ℂ → ℂ}
    (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R) (hR_lt_1 : R < 1)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_zero : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) R1 \ zerosetKfR R1 (by linarith) f,
    logDeriv (fun w ↦ ∏ ρ ∈ h_finite_zeros.toFinset,
             ((R - (star ρ) * w / R) / (w - ρ)) ^ (analyticOrderAt f ρ).toNat) z =
    ∑ ρ ∈ h_finite_zeros.toFinset, (analyticOrderAt f ρ).toNat *
                                    logDeriv (fun w ↦ (R - (star ρ) * w / R) / (w - ρ)) z := by
  intro z hz
  classical
  have hsum :=
    logDeriv_prod_is_sum (R := R) (R1 := R1) (f := f) hR1_pos hR1_lt_R hR_lt_1 h_f_analytic h_f_zero h_finite_zeros z hz
  refine hsum.trans ?_
  refine Finset.sum_congr rfl ?_
  intro ρ hρ
  exact
    logDeriv_power_is_mul (R := R) (R1 := R1) (f := f) hR1_pos hR1_lt_R hR_lt_1 h_f_analytic h_f_zero h_finite_zeros z hz ρ hρ
lemma Lf_deriv_step2 :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r \ zerosetKfR R1 (by linarith) f,
    deriv (Lf hr_pos hr_lt_R1 hR1_lt_R hR_lt_1 hR1_pos h_f_analytic h_f_zero h_finite_zeros h_σ_spec) z =
    deriv f z / f z + ∑ ρ ∈ h_finite_zeros.toFinset, (analyticOrderAt f ρ).toNat *
                                                       logDeriv (fun w ↦ (R - (star ρ) * w / R) / (w - ρ)) z := by
  intro z hz
  classical
  have h1 :=
    Lf_deriv_step1 hr_pos hr_lt_R1 hR1_lt_R hR_lt_1 hR1_pos h_f_analytic h_f_zero h_finite_zeros h_σ_spec z hz
  have hsum :=
    logDeriv_prod_is_sum_mul (R:=R) (R1:=R1) (f:=f) hR1_pos hR1_lt_R hR_lt_1 h_f_analytic h_f_zero h_finite_zeros z (in_r_minus_kf hr_pos hr_lt_R1 _ hz)
  have h2 := congrArg (fun t => deriv f z / f z + t) hsum
  exact h1.trans h2
lemma logDeriv_Blaschke_is_diff {R R1 : ℝ} {f : ℂ → ℂ}
    (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R) (hR_lt_1 : R < 1)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_zero : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) R1 \ zerosetKfR R1 (by linarith) f,
    ∀ ρ ∈ h_finite_zeros.toFinset,
    logDeriv (fun w ↦ (R - (star ρ) * w / R) / (w - ρ)) z =
    logDeriv (fun w ↦ R - (star ρ) * w / R) z - logDeriv (fun w ↦ w - ρ) z := by
  intro z hz ρ hρ
  have hρ_set : ρ ∈ zerosetKfR R1 (by linarith) f := by
    exact (Set.Finite.mem_toFinset (hs := h_finite_zeros) (a := ρ)).mp hρ
  rcases hz with ⟨hz_in, hz_notin⟩
  have hden := z_minus_rho_diff_nonzero hR1_pos hR1_lt_R hR_lt_1 h_f_analytic h_f_zero h_finite_zeros
      ρ hρ_set z ⟨hz_in, hz_notin⟩
  rcases hden with ⟨hden_nz, hden_diff⟩
  have hz_le : ‖z‖ ≤ R1 := by
    simpa [Metric.closedBall, dist_eq_norm] using hz_in
  have hle1 : R1 < 1 := by linarith [hR1_lt_R, hR_lt_1]
  have hz_in1 : z ∈ Metric.closedBall (0 : ℂ) 1 := by
    have : ‖z‖ ≤ 1 := le_of_lt (hz_le.trans_lt hle1)
    simpa [Metric.closedBall, dist_eq_norm] using this
  have hz_inR : z ∈ Metric.closedBall (0 : ℂ) R := by
    have hz_le_R : ‖z‖ ≤ R := by
      calc ‖z‖ ≤ R1 := hz_le
      _ ≤  R := le_of_lt hR1_lt_R
    simpa [Metric.closedBall, dist_eq_norm] using hz_le_R
  have hnum := blaschke_num_diff_nonzero hR1_pos hR1_lt_R hR_lt_1 h_f_analytic h_f_zero h_finite_zeros
      ρ hρ_set z hz_inR
  rcases hnum with ⟨hnum_nz, hnum_diff⟩
  simpa using
    (logDerivdiv (hh := hnum_diff) (hg := hden_diff) (hh_ne := hnum_nz) (hg_ne := hden_nz))
lemma logDeriv_linear {a b : ℂ} {z : ℂ} (_ha : a ≠ 0) (_hz : z ≠ -b/a) :
    logDeriv (fun w ↦ a * w + b) z = a / (a * z + b) := by
  have h_id : HasDerivAt (fun w : ℂ => w) (1 : ℂ) z := hasDerivAt_id _
  have h_mul' : HasDerivAt (fun w : ℂ => a * w) a z := by
    simpa [one_mul] using (h_id.const_mul a)
  have h_deriv_mul : deriv (fun w : ℂ => a * w) z = a := h_mul'.deriv
  simp [logDeriv]
lemma logDeriv_denominator {ρ : ℂ} {z : ℂ} (hz : z ≠ ρ) :
    logDeriv (fun w ↦ w - ρ) z = 1 / (z - ρ) := by
  have h :=
    logDeriv_linear (a := (1 : ℂ)) (b := -ρ) (z := z)
      (_ha := by simp)
      (_hz := by simpa using hz)
  simpa [one_mul, sub_eq_add_neg] using h
lemma logDeriv_numerator_pre {R : ℝ} {ρ : ℂ} {z : ℂ} :
    logDeriv (fun w ↦ R - (star ρ) * w / R) z = -(star ρ) / R / (R - (star ρ) * z / R) := by
  classical
  let a : ℂ := -(star ρ) / (R : ℂ)
  let b : ℂ := (R : ℂ)
  have hlin : (fun w : ℂ ↦ (R : ℂ) - (star ρ) * w / (R : ℂ)) = (fun w : ℂ ↦ b + a * w) := by
    funext w
    simp [a, b, sub_eq_add_neg, div_eq_mul_inv, mul_comm, mul_left_comm]
  have hderiv_add : deriv (fun w : ℂ => b + a * w) z =
      deriv (fun _ : ℂ => b) z + deriv (fun y : ℂ => a * y) z := by
    simp
  have hderiv_ab : deriv (fun w : ℂ => b + a * w) z = a := by
    simp [deriv_const, mul_comm]
  simp [logDeriv, sub_eq_add_neg, div_eq_mul_inv,
         mul_comm, mul_left_comm, mul_assoc, add_comm]
lemma star_ne_zero_of_ne_zero {ρ : ℂ} (hρ : ρ ≠ 0) : star ρ ≠ 0 := by
  intro h
  have : ρ = 0 := (star_eq_zero).1 h
  exact hρ this
lemma field_identity_general {K : Type*} [Field K] {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (_hden : a - c*b/a ≠ 0) : (-(b/a)) / (a - c*b/a) = (1 : K) / (c - a^2/b) := by
  have hmul : (-(a / b) : K) ≠ 0 := by
    have hdiv_ne : a / b ≠ 0 := div_ne_zero ha hb
    exact neg_ne_zero.mpr hdiv_ne
  have hnum : (-(b/a) * (-(a/b))) = (1 : K) := by
    calc
      (-(b/a) * (-(a/b))) = (b/a) * (a/b) := by simp
      _ = (b * a⁻¹) * (a * b⁻¹) := by simp [div_eq_mul_inv]
      _ = b * (a⁻¹ * (a * b⁻¹)) := by simp [mul_assoc]
      _ = b * ((a⁻¹ * a) * b⁻¹) := by simp [mul_assoc]
      _ = b * (1 * b⁻¹) := by simp [ha]
      _ = b * b⁻¹ := by simp
      _ = 1 := by simp [hb]
  have hOne : (b/a) * (a/b) = (1 : K) := by
    calc
      (b/a) * (a/b) = (b * a⁻¹) * (a * b⁻¹) := by simp [div_eq_mul_inv]
      _ = b * (a⁻¹ * (a * b⁻¹)) := by simp [mul_assoc]
      _ = b * ((a⁻¹ * a) * b⁻¹) := by simp [mul_assoc]
      _ = b * (1 * b⁻¹) := by simp [ha]
      _ = b * b⁻¹ := by simp
      _ = 1 := by simp [hb]
  have haab : a * (a / b) = a^2 / b := by
    simp [div_eq_mul_inv, pow_two, mul_assoc]
  have hcbab : (c * b / a) * (a / b) = c := by
    calc
      (c * b / a) * (a / b) = (c * (b / a)) * (a / b) := by simp [div_eq_mul_inv, mul_assoc]
      _ = c * ((b / a) * (a / b)) := by simp [mul_assoc]
      _ = c * 1 := by simp [hOne]
      _ = c := by simp
  have hdenom : ((a - c*b/a) * (-(a/b))) = c - a^2 / b := by
    calc
      ((a - c*b/a) * (-(a/b))) = -((a - c*b/a) * (a / b)) := by simp [mul_neg]
      _ = -(a * (a / b) - (c * b / a) * (a / b)) := by simp [sub_mul]
      _ = (c * b / a) * (a / b) - a * (a / b) := by simp [neg_sub]
      _ = c - a^2 / b := by simp [hcbab, haab]
  calc
    (-(b/a)) / (a - c*b/a)
        = (-(b/a) * (-(a/b))) / ((a - c*b/a) * (-(a/b))) := by
          simpa using
            (mul_div_mul_right (a := (-(b / a))) (b := (a - c * b / a)) (c := (-(a / b))) hmul).symm
    _ = 1 / ((a - c*b/a) * (-(a/b))) := by simp [hnum]
    _ = 1 / (c - a^2/b) := by simp [hdenom]
lemma complex_identity_from_field {R : ℝ} {ρ z : ℂ} (hR : R ≠ 0) (hρ : ρ ≠ 0) (hden : (R:ℂ) - (star ρ) * z / R ≠ 0) : (-(star ρ) / (R:ℂ)) / ((R:ℂ) - (star ρ) * z / R) = (1 : ℂ) / (z - (R:ℂ)^2 / (star ρ)) := by
  have ha : (R : ℂ) ≠ 0 := by simpa using (Complex.ofReal_ne_zero.mpr hR)
  have hb : star ρ ≠ 0 := star_ne_zero_of_ne_zero hρ
  have hden' : (R : ℂ) - z * (star ρ) / (R : ℂ) ≠ 0 := by
    simpa [mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using hden
  have h := field_identity_general (K := ℂ) (a := (R : ℂ)) (b := star ρ) (c := z) ha hb hden'
  simpa [mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using h
lemma logDeriv_numerator_rearranged {R : ℝ} {ρ z : ℂ} (hR : R ≠ 0) (hrho : ρ ≠ 0) (h_denom_ne_zero : (R : ℂ) - (star ρ) * z / R ≠ 0) : -(star ρ) / R / ((R : ℂ) - (star ρ) * z / R) = 1 / (z - (R : ℂ)^2 / (star ρ)) := by
  simpa using (complex_identity_from_field (R:=R) (ρ:=ρ) (z:=z) (hR:=hR) (hρ:=hrho) (hden:=h_denom_ne_zero))
lemma logDeriv_numerator {R : ℝ} {ρ : ℂ} {z : ℂ}
    (hR : R ≠ 0)
    (hrho : ρ ≠ 0)
    (h_denom_ne_zero : (R : ℂ) - (star ρ) * z / R ≠ 0):
    logDeriv (fun w ↦ R - (star ρ) * w / R) z = 1 / (z - R^2 / (star ρ)) := by
  rw [logDeriv_numerator_pre, logDeriv_numerator_rearranged]
  <;> assumption
lemma logDeriv_Blaschke_is_diff_frac {R R1 : ℝ} {f : ℂ → ℂ}
     (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R) (hR_lt_1 : R < 1) (h_f_zero : f 0 = 1)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite) :
    ∀ ρ ∈ h_finite_zeros.toFinset,
    ∀ z ∈ Metric.closedBall (0 : ℂ) R1 \ zerosetKfR R1 (by linarith) f , logDeriv (fun w ↦ (R - (star ρ) * w / R) / (w - ρ)) z =
         1 / (z - R^2 / (star ρ)) - 1 / (z - ρ) := by
  intro ρ hρ z hz
  have h_div := logDeriv_Blaschke_is_diff (R := R) (R1 := R1) (f := f) hR1_pos hR1_lt_R hR_lt_1 h_f_analytic h_f_zero h_finite_zeros z hz ρ hρ
  have hρ_mem : ρ ∈ zerosetKfR R1 (by linarith) f := by
    exact (h_finite_zeros.mem_toFinset).mp hρ
  have hρ_ne_zero : ρ ≠ 0 := by
    intro h_eq
    have : f 0 = 0 := by simpa [h_eq] using hρ_mem.2
    exact (zero_ne_one : (0 : ℂ) ≠ 1) (this.symm.trans h_f_zero)
  have hR_ne_zero : R ≠ 0 := ne_of_gt (hR1_pos.trans hR1_lt_R)
  have h_denom_ne_zero : (R : ℂ) - (star ρ) * z / R ≠ 0 := by
    have hz_ball : z ∈ Metric.closedBall (0 : ℂ) R := by
      have hle : R1 < R := hR1_lt_R
      apply Metric.closedBall_subset_closedBall (le_of_lt hle)
      exact hz.1
    have h := blaschke_num_diff_nonzero hR1_pos hR1_lt_R hR_lt_1 h_f_analytic h_f_zero h_finite_zeros ρ hρ_mem z hz_ball
    exact h.1
  have h_num := logDeriv_numerator hR_ne_zero hρ_ne_zero h_denom_ne_zero
  have hz_ne_rho : z ≠ ρ := by
    intro h_eq
    exact hz.2 (by simpa [h_eq] using hρ_mem)
  have h_den := logDeriv_denominator hz_ne_rho
  rw [h_div, h_num, h_den]
lemma Lf_deriv_step3 :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r \ zerosetKfR R1 (by linarith) f,
    deriv (Lf hr_pos hr_lt_R1 hR1_lt_R hR_lt_1 hR1_pos h_f_analytic h_f_zero h_finite_zeros h_σ_spec) z =
    deriv f z / f z + ∑ ρ ∈ h_finite_zeros.toFinset, (analyticOrderAt f ρ).toNat * (1 / (z - R^2 / (star ρ)) - 1 / (z - ρ)) := by
  intro z hz
  rw [Lf_deriv_step2 hr_pos hr_lt_R1 hR1_lt_R hR_lt_1 hR1_pos h_f_analytic h_f_zero h_finite_zeros h_σ_spec z hz]
  congr 1
  apply Finset.sum_congr rfl
  intro ρ hρ
  congr 1
  exact logDeriv_Blaschke_is_diff_frac hR1_pos hR1_lt_R hR_lt_1 h_f_zero h_f_analytic h_finite_zeros ρ hρ z (in_r_minus_kf hr_pos hr_lt_R1 _ hz)
lemma sum_rearranged {R R1 : ℝ} {f : ℂ → ℂ}
    (hR1_pos : 0 < R1) (_hR1_lt_R : R1 < R) (_hR_lt_1 : R < 1)
    (_h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (_h_f_zero : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r \ zerosetKfR R1 (by linarith) f,
    ∑ ρ ∈ h_finite_zeros.toFinset, (analyticOrderAt f ρ).toNat *
                                    (1 / (z - R^2 / (star ρ)) - 1 / (z - ρ)) =
    ∑ ρ ∈ h_finite_zeros.toFinset, (analyticOrderAt f ρ).toNat / (z - R^2 / (star ρ)) -
    ∑ ρ ∈ h_finite_zeros.toFinset, (analyticOrderAt f ρ).toNat / (z - ρ) := by
  intro z hz
  rw [← Finset.sum_sub_distrib]
  congr 1
  ext ρ
  rw [mul_sub, mul_one_div, mul_one_div]
lemma Lf_deriv_final_formula :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r \ zerosetKfR R1 (by linarith) f,
    deriv (Lf hr_pos hr_lt_R1 hR1_lt_R hR_lt_1 hR1_pos h_f_analytic h_f_zero h_finite_zeros h_σ_spec) z =
    deriv f z / f z - ∑ ρ ∈ h_finite_zeros.toFinset, (analyticOrderAt f ρ).toNat / (z - ρ) +
                      ∑ ρ ∈ h_finite_zeros.toFinset, (analyticOrderAt f ρ).toNat / (z - R^2 / (star ρ)) := by
  intro z hz
  rw [Lf_deriv_step3 hr_pos hr_lt_R1 hR1_lt_R hR_lt_1 hR1_pos h_f_analytic h_f_zero h_finite_zeros h_σ_spec z hz]
  rw [sum_rearranged hR1_pos hR1_lt_R hR_lt_1 h_f_analytic h_f_zero h_finite_zeros z hz]
  ring
lemma rearrange_Lf_deriv :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r \ zerosetKfR R1 (by linarith) f,
    deriv f z / f z - ∑ ρ ∈ h_finite_zeros.toFinset, (analyticOrderAt f ρ).toNat / (z - ρ) =
    deriv (Lf hr_pos hr_lt_R1 hR1_lt_R hR_lt_1 hR1_pos h_f_analytic h_f_zero h_finite_zeros h_σ_spec) z -
    ∑ ρ ∈ h_finite_zeros.toFinset, (analyticOrderAt f ρ).toNat / (z - R^2 / (star ρ)) := by
  intro z hz
  have h_final := Lf_deriv_final_formula hr_pos hr_lt_R1 hR1_lt_R hR_lt_1 hR1_pos h_f_analytic h_f_zero h_finite_zeros h_σ_spec z hz
  rw [h_final]
  ring
lemma target_inequality_setup :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r \ zerosetKfR R1 (by linarith) f,
  ‖deriv f z / f z - ∑ ρ ∈ h_finite_zeros.toFinset, (analyticOrderAt f ρ).toNat / (z - ρ)‖ ≤
  ‖deriv (Lf hr_pos hr_lt_R1 hR1_lt_R hR_lt_1 hR1_pos h_f_analytic h_f_zero h_finite_zeros h_σ_spec) z‖ +
  ‖∑ ρ ∈ h_finite_zeros.toFinset, (analyticOrderAt f ρ).toNat / (z - R^2 / (star ρ))‖ := by
  intro z hz
  have hrearr := rearrange_Lf_deriv hr_pos hr_lt_R1 hR1_lt_R hR_lt_1 hR1_pos h_f_analytic h_f_zero h_finite_zeros h_σ_spec z hz
  rw [hrearr]
  exact norm_sub_le _ _
lemma norm_div_eq (a b : ℂ) (_hb : b ≠ 0) : ‖a / b‖ = ‖a‖ / ‖b‖ := by
  calc
    ‖a / b‖ = ‖a * b⁻¹‖ := by simp [div_eq_mul_inv]
    _ = ‖a‖ * ‖b⁻¹‖ := norm_mul _ _
    _ = ‖a‖ * ‖b‖⁻¹ := by simp [norm_inv]
    _ = ‖a‖ / ‖b‖ := by simp [div_eq_mul_inv]
lemma norm_Rsq_div_conj (R : ℝ) (ρ : ℂ) (hρ : ρ ≠ 0) : ‖((R^2 : ℂ) / (star ρ))‖ = (R^2 : ℝ) / ‖ρ‖ := by
  have hb : star ρ ≠ 0 := by
    intro h
    have h' := congrArg star h
    have : ρ = 0 := by simpa [star_star] using h'
    exact hρ this
  have hnormR : ‖(R^2 : ℂ)‖ = (R^2 : ℝ) := by
    have h := (RCLike.norm_ofReal (K:=ℂ) (R^2))
    simp
  calc
    ‖((R^2 : ℂ) / (star ρ))‖
        = ‖(R^2 : ℂ)‖ / ‖star ρ‖ := norm_div_eq _ _ hb
    _ = (R^2 : ℝ) / ‖ρ‖ := by
      simp [hnormR]
lemma zerosetKfR_subset_closedBall {R1 : ℝ} (hR1 : 0 < R1) {f : ℂ → ℂ} :
  zerosetKfR R1 hR1 f ⊆ Metric.closedBall (0 : ℂ) R1 := by
  intro ρ hρ
  have hmem : ρ ∈ Metric.closedBall (0 : ℂ) R1 ∧ f ρ = 0 := by
    simpa [zerosetKfR] using hρ
  exact hmem.left
lemma mem_zerosetKfR_ne_zero_of_f0_eq_one {R1 : ℝ} (hR1 : 0 < R1) {f : ℂ → ℂ}
  (hf0 : f 0 = 1) {ρ : ℂ} (hρ : ρ ∈ zerosetKfR R1 hR1 f) : ρ ≠ 0 := by
  intro hρ0
  have hmem : ρ ∈ Metric.closedBall (0 : ℂ) R1 ∧ f ρ = 0 := by
    simpa [zerosetKfR] using hρ
  have hzero : f 0 = 0 := by simpa [hρ0] using hmem.right
  have h10 : (1 : ℂ) ≠ 0 := one_ne_zero
  exact h10 (by simp [hf0] at hzero)
lemma norm_sub_ge_norm_sub (x y : ℂ) : ‖x - y‖ ≥ ‖y‖ - ‖x‖ := by
  have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
    simpa [sub_eq_add_neg, add_comm] using norm_add_le (y - x) x
  have h' : ‖y‖ - ‖x‖ ≤ ‖y - x‖ := (sub_le_iff_le_add).mpr htri
  have hsymm : ‖y - x‖ = ‖x - y‖ := by
    simpa [sub_eq_add_neg, add_comm] using (norm_neg (x - y))
  simpa [hsymm] using h'
lemma mem_zerosetKfR_norm_le {R1 : ℝ} (hR1 : 0 < R1) {f : ℂ → ℂ} {ρ : ℂ}
  (hρ : ρ ∈ zerosetKfR R1 hR1 f) : ‖ρ‖ ≤ R1 := by
  have hmem : ρ ∈ Metric.closedBall (0 : ℂ) R1 :=
    (zerosetKfR_subset_closedBall (R1 := R1) hR1 (f := f)) hρ
  have hdist : dist ρ (0 : ℂ) ≤ R1 := by
    simpa [Metric.mem_closedBall] using hmem
  simpa [dist_eq_norm, sub_zero] using hdist
lemma lem_sum_bound_step2 {R R1: ℝ} {f : ℂ → ℂ}
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (_hR_lt_1 : R < 1)
    (_h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_zero : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) R1 \ zerosetKfR R1 (by linarith) f,
      (∑ ρ ∈ h_finite_zeros.toFinset,
          ((analyticOrderAt f ρ).toNat : ℝ) / ‖z - (R^2 : ℂ) / (star ρ)‖)
        ≤ (1/(R^2/R1 - R1)) *
          (∑ ρ ∈ h_finite_zeros.toFinset, ((analyticOrderAt f ρ).toNat : ℝ)) := by
  classical
  intro z hz
  rcases hz with ⟨hzball, _hznotin⟩
  have hz_norm : ‖z‖ ≤ R1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hzball
  set S := h_finite_zeros.toFinset
  have hS_spec : ∀ {ρ : ℂ}, ρ ∈ S → ρ ∈ zerosetKfR R1 (by linarith) f := by
    intro ρ hρ
    have hiff := (Set.Finite.mem_toFinset (hs := h_finite_zeros) : ρ ∈ S ↔ ρ ∈ zerosetKfR R1 (by linarith) f)
    exact (Iff.mp hiff) hρ
  have hsum_le :
      (∑ ρ ∈ S, ((analyticOrderAt f ρ).toNat : ℝ) / ‖z - (R^2 : ℂ) / (star ρ)‖)
        ≤ ∑ ρ ∈ S, (1/(R^2/R1 - R1)) * ((analyticOrderAt f ρ).toNat : ℝ) := by
    refine Finset.sum_le_sum ?termwise
    intro ρ hρS
    have hρmem : ρ ∈ zerosetKfR R1 (by linarith) f := hS_spec hρS
    have hρ_ne : ρ ≠ 0 :=
      mem_zerosetKfR_ne_zero_of_f0_eq_one (R1 := R1) (hR1 := by linarith)
        (f := f) h_f_zero hρmem
    have hρ_norm : ‖ρ‖ ≤ R1 := mem_zerosetKfR_norm_le (R1 := R1)
      (hR1 := by linarith) (f := f) hρmem
    have hpt : 1 / ‖z - (R^2 : ℂ) / (star ρ)‖ ≤ 1/(R^2/R1 - R1) := by
      have h_Rsq_norm : ‖((R^2 : ℂ) / (star ρ))‖ = (R^2 : ℝ) / ‖ρ‖ :=
        norm_Rsq_div_conj R ρ hρ_ne
      have h_lower_bound : ‖z - (R^2 : ℂ) / (star ρ)‖ ≥ ‖((R^2 : ℂ) / (star ρ))‖ - ‖z‖ :=
        norm_sub_ge_norm_sub z ((R^2 : ℂ) / (star ρ))
      have hρ_pos : 0 < ‖ρ‖ := by
        simpa [norm_pos_iff] using hρ_ne
      have h_Rsq_bound : R^2/R1 ≤ ‖((R^2 : ℂ) / (star ρ))‖ := by
        rw [h_Rsq_norm]
        exact div_le_div_of_nonneg_left (sq_nonneg R) hρ_pos hρ_norm
      have h_combined : R^2/R1 - R1 ≤ ‖z - (R^2 : ℂ) / (star ρ)‖ := by
        calc R^2/R1 - R1
        _ ≤ ‖((R^2 : ℂ) / (star ρ))‖ - R1 := by linarith [h_Rsq_bound]
        _ ≤ ‖((R^2 : ℂ) / (star ρ))‖ - ‖z‖ := by linarith [hz_norm]
        _ ≤ ‖z - (R^2 : ℂ) / (star ρ)‖ := h_lower_bound
      have h_pos_denom : 0 < R^2/R1 - R1 := by
        have h_R_pos : 0 < R := by linarith [hR1_pos, hR1_lt_R]
        have h_Rsq_pos : 0 < R^2 := sq_pos_of_pos h_R_pos
        calc R^2/R1 - R1
        _ = (R^2 - R1*R1)/R1 := by field_simp
        _ = (R - R1)*(R + R1)/R1 := by ring
        _ > 0 := by
          apply div_pos
          · apply mul_pos
            · linarith [hR1_lt_R]
            · linarith [hR1_pos, hR1_lt_R]
          · exact hR1_pos
      have h_pos_norm : 0 < ‖z - (R^2 : ℂ) / (star ρ)‖ := by
        apply lt_of_lt_of_le h_pos_denom h_combined
      have h_reciprocal : 1 / ‖z - (R^2 : ℂ) / (star ρ)‖ ≤ 1 / (R^2/R1 - R1) := by
        apply div_le_div_of_nonneg_left
        · norm_num
        · exact h_pos_denom
        · exact h_combined
      exact h_reciprocal
    have hmnonneg : 0 ≤ ((analyticOrderAt f ρ).toNat : ℝ) := by
      exact_mod_cast (Nat.zero_le (analyticOrderAt f ρ).toNat)
    have hmul := mul_le_mul_of_nonneg_left hpt hmnonneg
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmul
  rw [← Finset.mul_sum] at hsum_le
  exact hsum_le
lemma sq_div_sub_pos (a b : ℝ) (ha_pos : 0 < a) (hab : a < b) : 0 < b^2/a - a := by
  rw [sub_pos]
  rw [lt_div_iff₀ ha_pos]
  rw [← pow_two]
  have ha_nonneg : 0 ≤ a := le_of_lt ha_pos
  apply pow_lt_pow_left₀ hab ha_nonneg
  norm_num
lemma final_sum_bound {R R1 B : ℝ} {f : ℂ → ℂ}
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (hB : 1 < B)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_zero : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_f_bounded : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f z‖ ≤ B) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) R1 \ zerosetKfR R1 (by linarith) f,
    ‖∑ ρ ∈ h_finite_zeros.toFinset, (analyticOrderAt f ρ).toNat / (z - R^2 / (star ρ))‖ ≤
    1/((R^2/R1 - R1) * Real.log (R/R1)) * Real.log B := by
  intro z hz
  have h_norm_bound := norm_sum_le h_finite_zeros.toFinset (fun ρ => (analyticOrderAt f ρ).toNat / (z - R^2 / (star ρ)))
  have h_sum_eq : ∑ ρ ∈ h_finite_zeros.toFinset, ‖(analyticOrderAt f ρ).toNat / (z - R^2 / (star ρ))‖ =
    ∑ ρ ∈ h_finite_zeros.toFinset, ((analyticOrderAt f ρ).toNat : ℝ) / ‖z - R^2 / (star ρ)‖ := by
    apply Finset.sum_congr rfl
    intro ρ hρ
    rw [norm_div, Complex.norm_natCast]
  have h_step2 := lem_sum_bound_step2 hR1_pos hR1_lt_R hR_lt_1 h_f_analytic h_f_zero h_finite_zeros z hz
  have h_f_nonzero : f 0 ≠ 0 := by rw [h_f_zero]; norm_num
  have h_f_bounded_alt : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B := by
    intro w hw
    exact h_f_bounded w (Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hw))
  have h_exists : ∀ σ : ℂ, ∃ g : ℂ → ℂ,
      AnalyticAt ℂ g σ ∧ g σ ≠ 0 ∧
      (σ ∈ zerosetKfR R1 (by linarith) f →
        ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * g z) := by
    intro σ
    by_cases hσ : σ ∈ zerosetKfR R1 (by linarith) f
    ·                                             
      have hex := lem_analytic_zero_factor R R1 hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero σ hσ
      obtain ⟨g, hg_at, hg_ne, h_eq⟩ := hex
      exact ⟨g, hg_at, hg_ne, fun _ => h_eq⟩
    ·                                            
      refine ⟨fun _ => 1, ?_, ?_, ?_⟩
      · exact analyticAt_const
      · norm_num
      · intro h_contra
        contradiction
  let h_σ : ℂ → (ℂ → ℂ) := fun σ => Classical.choose (h_exists σ)
  have h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z := by
    intro σ hσ
    have spec := Classical.choose_spec (h_exists σ)
    exact ⟨spec.1, spec.2.1, spec.2.2 hσ⟩
  have h_sum_bound := lem_sum_m_rho_bound B R R1 hB hR1_pos hR1_lt_R hR_lt_1 f h_f_analytic h_f_nonzero h_f_zero h_finite_zeros h_σ h_f_bounded_alt h_σ_spec
  have h_pos : 0 < R^2/R1 - R1 := sq_div_sub_pos R1 R hR1_pos hR1_lt_R
  have h_ratio_gt_one : 1 < R/R1 := by
    rw [one_lt_div_iff]
    left
    exact ⟨hR1_pos, hR1_lt_R⟩
  have h_log_pos : 0 < Real.log (R/R1) := Real.log_pos h_ratio_gt_one
  calc ‖∑ ρ ∈ h_finite_zeros.toFinset, (analyticOrderAt f ρ).toNat / (z - R^2 / (star ρ))‖
    ≤ ∑ ρ ∈ h_finite_zeros.toFinset, ‖(analyticOrderAt f ρ).toNat / (z - R^2 / (star ρ))‖ := h_norm_bound
    _ = ∑ ρ ∈ h_finite_zeros.toFinset, ((analyticOrderAt f ρ).toNat : ℝ) / ‖z - R^2 / (star ρ)‖ := h_sum_eq
    _ ≤ (1/(R^2/R1 - R1)) * (∑ ρ ∈ h_finite_zeros.toFinset, ((analyticOrderAt f ρ).toNat : ℝ)) := h_step2
    _ ≤ (1/(R^2/R1 - R1)) * ((1/Real.log (R/R1)) * Real.log B) := by
              apply mul_le_mul_of_nonneg_left h_sum_bound (div_nonneg zero_le_one (le_of_lt h_pos))
    _ = 1/((R^2/R1 - R1) * Real.log (R/R1)) * Real.log B := by
      field_simp [ne_of_gt h_pos, ne_of_gt h_log_pos]
lemma final_inequality
    (B : ℝ) (hB : 1 < B) (r1 r R R1 : ℝ) (hr1pos : 0 < r1) (hr1_lt_r : r1 < r) (hr_lt_R1 : r < R1)
    (hR1_lt_R : R1 < R) (hR_lt_1 : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic :
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_zero : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ_spec :
      ∀ σ ∈ zerosetKfR R1 (by linarith) f,
        AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
        ∀ᶠ z in nhds σ,
          f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
    (h_f_bounded : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f z‖ ≤ B) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r1 \ zerosetKfR R1 (by linarith) f,
        ‖(deriv f z / f z
          - ∑ ρ ∈ h_finite_zeros.toFinset, (analyticOrderAt f ρ).toNat / (z - ρ))‖
      ≤
      16 * r^2 / ((r - r1)^3) * Real.log B
        + 1 / ((R^2 / R1 - R1) * Real.log (R / R1)) * Real.log B := by
  intro z hz
  have hr_pos : 0 < r := by linarith [hr1pos, hr1_lt_r]
  have hR1_pos : 0 < R1 := by linarith [hr_pos, hr_lt_R1]
  have hz_in_r : z ∈ Metric.closedBall (0 : ℂ) r \ zerosetKfR R1 (by linarith) f := by
    constructor
    · apply Metric.closedBall_subset_closedBall (le_of_lt hr1_lt_r)
      exact hz.1
    · exact hz.2
  have hineq :=
    target_inequality_setup hr_pos hr_lt_R1 hR1_lt_R hR_lt_1 hR1_pos h_f_analytic h_f_zero h_finite_zeros h_σ_spec z hz_in_r
  have hz_in_R1 : z ∈ Metric.closedBall (0 : ℂ) R1 \ zerosetKfR R1 (by linarith) f := by
    constructor
    · apply Metric.closedBall_subset_closedBall
      exact le_of_lt (lt_trans hr1_lt_r hr_lt_R1)
      exact hz.1
    · exact hz.2
  have hsum :=
    final_sum_bound hR1_pos hR1_lt_R hR_lt_1 hB h_f_analytic h_f_zero h_finite_zeros h_f_bounded z hz_in_R1
  have hz_le_r1 : ‖z‖ ≤ r1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz.1
  have hz_abs : ‖z‖ ≤ r1 := hz_le_r1
  have h_BC := apply_BC_to_Lf
    (B := B) (r1 := r1) (r := r) (R := R) (R1 := R1)
    (hB := hB) (hr1_pos := hr1pos) (hr1_lt_r := hr1_lt_r) (hr_lt_R1 := hr_lt_R1)
    (hR1_pos := hR1_pos) (hR1_lt_R := hR1_lt_R) (hR_lt_1 := hR_lt_1)
    (f := f) (h_f_analytic := h_f_analytic) (h_f_zero := h_f_zero)
    (h_finite_zeros := h_finite_zeros) (h_σ := h_σ) (h_σ_spec := h_σ_spec)
    (h_f_bound := fun w hw => h_f_bounded w (Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hw)))
    z hz_abs
  have hLf : ‖deriv (Lf hr_pos hr_lt_R1 hR1_lt_R hR_lt_1 hR1_pos h_f_analytic h_f_zero h_finite_zeros h_σ_spec) z‖ ≤
             16 * r^2 / ((r - r1)^3) * Real.log B := by
    convert! h_BC using 1
    ring
  exact le_trans hineq (add_le_add hLf hsum)
lemma final_ineq1
    (B : ℝ) (hB : 1 < B) (r1 r R R1 : ℝ) (hr1pos : 0 < r1) (hr1_lt_r : r1 < r) (hr_lt_R1 : r < R1)
    (hR1_lt_R : R1 < R) (hR : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_zero : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
    (h_f_bounded : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f z‖ ≤ B) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r1 \ zerosetKfR R1 (by linarith) f,
    ‖(deriv f z / f z) - ∑ ρ ∈ h_finite_zeros.toFinset,
                 (analyticOrderAt f ρ).toNat / (z - ρ)‖ ≤
    (16 * r^2 / ((r - r1)^3) +
    1 / ((R^2 / R1 - R1) * Real.log (R / R1))) * Real.log B := by
  intro z hz
  have h_bound : ‖(deriv f z / f z) - ∑ ρ ∈ h_finite_zeros.toFinset, (analyticOrderAt f ρ).toNat / (z - ρ)‖ ≤
      16 * r^2 / ((r - r1)^3) * Real.log B + 1 / ((R^2 / R1 - R1) * Real.log (R / R1)) * Real.log B := by
    apply final_inequality <;> assumption
  rw [← add_mul] at h_bound
  exact h_bound
end Erdos970
namespace OAI
namespace TwoPointCorrelations
open Complex Filter
open scoped BigOperators Classical Topology
variable {q : ℕ} [NeZero q]
noncomputable def mrtCharacterLogDerivativeConstant : ℝ :=
  16 * (4 / 5 : ℝ) ^ 2 / ((4 / 5 : ℝ) - 3 / 4) ^ 3 +
    1 / (((15 / 16 : ℝ) ^ 2 / (7 / 8) - 7 / 8) * Real.log ((15 / 16 : ℝ) / (7 / 8)))
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
lemma mrtCharacterLogDerivativeConstant_pos : 0 < mrtCharacterLogDerivativeConstant := by
  have hl : 0 < Real.log ((15/16:ℝ)/(7/8)) := Real.log_pos (by norm_num)
  unfold mrtCharacterLogDerivativeConstant
  positivity
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Filter
open scoped BigOperators Classical Topology
noncomputable def mrtDiskZeros (f : ℂ → ℂ) : Set ℂ :=
  Erdos970.zerosetKfR (7 / 8) (by norm_num) f
lemma mrtDiskZeros_finite (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) : (mrtDiskZeros f).Finite := by
  apply Erdos970.lem_Contra_finiteKR (7 / 8) (by norm_num) (by norm_num) f hf
  exact ⟨0, by simp, by rw [h0]; exact one_ne_zero⟩
private lemma mrt_disk_factorization (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) :
    ∃ g : ℂ → ℂ → ℂ, ∀ ρ ∈ mrtDiskZeros f,
      AnalyticAt ℂ (g ρ) ρ ∧ g ρ ρ ≠ 0 ∧
        ∀ᶠ w in 𝓝 ρ, f w = (w - ρ) ^ (analyticOrderAt f ρ).toNat * g ρ w := by
  have hfactor : ∀ ρ : ℂ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
      (ρ ∈ mrtDiskZeros f →
        ∀ᶠ w in 𝓝 ρ, f w = (w - ρ) ^ (analyticOrderAt f ρ).toNat * g w) := by
    intro ρ
    by_cases hρ : ρ ∈ mrtDiskZeros f
    · obtain ⟨g, hg, hgne, heq⟩ := Erdos970.lem_analytic_zero_factor
        (15 / 16) (7 / 8) (by norm_num) (by norm_num) (by norm_num) f hf
        (by rw [h0]; exact one_ne_zero) ρ hρ
      exact ⟨g, hg, hgne, fun _ => heq⟩
    · exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, fun h => (hρ h).elim⟩
  exact ⟨fun ρ => Classical.choose (hfactor ρ), fun ρ hρ =>
    ⟨(Classical.choose_spec (hfactor ρ)).1,
      (Classical.choose_spec (hfactor ρ)).2.1,
      (Classical.choose_spec (hfactor ρ)).2.2 hρ⟩⟩
theorem mrt_disk_logderiv (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) {B : ℝ} (hB : 0 < B)
    (hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16), ‖f z‖ ≤ Real.exp B)
    {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) (hn : f z ≠ 0) :
    ‖deriv f z / f z -
      ∑ ρ ∈ (mrtDiskZeros_finite f hf h0).toFinset,
        (analyticOrderAt f ρ).toNat / (z - ρ)‖ ≤
      mrtCharacterLogDerivativeConstant * B := by
  obtain ⟨g, hg⟩ := mrt_disk_factorization f hf h0
  have hz' : z ∈ Metric.closedBall (0 : ℂ) (3 / 4 : ℝ) \
      Erdos970.zerosetKfR (7 / 8) (by norm_num) f :=
    ⟨by simpa using hz, fun h => hn h.2⟩
  have h := Erdos970.final_ineq1 (Real.exp B) (Real.one_lt_exp_iff.mpr hB)
    (3 / 4) (4 / 5) (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    f hf h0 (mrtDiskZeros_finite f hf h0) hg hbound z hz'
  simpa only [mrtDiskZeros, Real.log_exp, mrtCharacterLogDerivativeConstant] using h
theorem mrt_disk_zero_count (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) {B : ℝ} (hB : 0 < B)
    (hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16), ‖f z‖ ≤ Real.exp B) :
    (∑ ρ ∈ (mrtDiskZeros_finite f hf h0).toFinset,
      ((analyticOrderAt f ρ).toNat : ℝ)) ≤
      (1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) * B := by
  obtain ⟨g, hg⟩ := mrt_disk_factorization f hf h0
  have h := Erdos970.lem_sum_m_rho_bound (Real.exp B) (15 / 16) (7 / 8)
    (Real.one_lt_exp_iff.mpr hB) (by norm_num) (by norm_num) (by norm_num) f hf
    (by rw [h0]; exact one_ne_zero) h0 (mrtDiskZeros_finite f hf h0) g (fun z hz => hbound z (by simpa using hz)) hg
  simpa only [mrtDiskZeros, Real.log_exp] using h
theorem mrt_disk_logderiv_norm (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) {B : ℝ} (hB : 0 < B)
    (hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16), ‖f z‖ ≤ Real.exp B)
    {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) (hn : f z ≠ 0)
    {η : ℝ} (hη : 0 < η)
    (hd : ∀ ρ ∈ mrtDiskZeros f, η ≤ ‖z - ρ‖) :
    ‖deriv f z / f z‖ ≤
      (mrtCharacterLogDerivativeConstant +
        (1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) / η) * B := by
  let S := (mrtDiskZeros_finite f hf h0).toFinset
  let m : ℂ → ℕ := fun ρ => (analyticOrderAt f ρ).toNat
  have hs : ‖∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ)‖ ≤ (∑ ρ ∈ S, (m ρ : ℝ)) / η := by
    calc
      _ ≤ ∑ ρ ∈ S, ‖(m ρ : ℂ) / (z - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ S, (m ρ : ℝ) / η := by
        apply Finset.sum_le_sum
        intro ρ hρ
        rw [norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hη
          (hd ρ ((mrtDiskZeros_finite f hf h0).mem_toFinset.mp hρ))
      _ = _ := by rw [Finset.sum_div]
  have hc := div_le_div_of_nonneg_right (mrt_disk_zero_count f hf h0 hB hbound) hη.le
  have he := mrt_disk_logderiv f hf h0 hB hbound hz hn
  have ht := norm_add_le
    (deriv f z / f z - ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ))
    (∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ))
  rw [sub_add_cancel] at ht
  calc
    _ ≤ mrtCharacterLogDerivativeConstant * B +
        ((1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) * B) / η :=
      ht.trans (add_le_add he (hs.trans hc))
    _ = _ := by ring
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Filter
open scoped BigOperators Classical Topology
variable {q : ℕ} [NeZero q]
noncomputable def mrtMovingPoint (r t : ℝ) (z : ℂ) : ℂ :=
  ((1 + 2 * r : ℝ) : ℂ) + Complex.I * (t : ℂ) + ((3 * r : ℝ) : ℂ) * z
noncomputable def mrtMovingLFunction (χ : DirichletCharacter ℂ q) (r t : ℝ)
    (z : ℂ) : ℂ :=
  DirichletCharacter.LFunction χ (mrtMovingPoint r t z) /
    DirichletCharacter.LFunction χ (mrtMovingPoint r t 0)
lemma mrt_moving_point_ne_one {r t : ℝ} (hr : 0 < r) (ht : 3 * r < |t|)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : mrtMovingPoint r t z ≠ 1 := by
  intro he
  have him := congrArg Complex.im he
  have him' : t + 3 * r * z.im = 0 := by
    simpa [mrtMovingPoint, Complex.mul_im] using him
  have hzi := (Complex.abs_im_le_norm z).trans hz
  have heq : t = -(3 * r * z.im) := by linarith
  rw [heq, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 3 * r)] at ht
  nlinarith
lemma mrt_moving_point_center_ne_zero (χ : DirichletCharacter ℂ q)
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    DirichletCharacter.LFunction χ (mrtMovingPoint r t 0) ≠ 0 := by
  apply χ.LFunction_ne_zero_of_one_le_re
  · right
    intro h
    have hh := congrArg Complex.re h
    simp [mrtMovingPoint] at hh
    linarith
  · simp [mrtMovingPoint]
    linarith
lemma mrt_moving_LFunction_zero (χ : DirichletCharacter ℂ q)
    {r : ℝ} (hr : 0 < r) (t : ℝ) : mrtMovingLFunction χ r t 0 = 1 :=
  div_self (mrt_moving_point_center_ne_zero χ hr t)
lemma mrt_moving_LFunction_analytic (χ : DirichletCharacter ℂ q)
    {r t : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ (mrtMovingLFunction χ r t) z := by
  intro z hz
  have hn := mrt_moving_point_ne_one hr ht (by simpa using hz)
  have hd : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) ({1}ᶜ : Set ℂ) := by
    intro w hw
    exact (χ.differentiableAt_LFunction w (Or.inl hw)).differentiableWithinAt
  have ha := hd.analyticAt (isOpen_compl_singleton.mem_nhds hn)
  have hp : AnalyticAt ℂ (mrtMovingPoint r t) z := by
    apply Differentiable.analyticAt
    unfold mrtMovingPoint
    fun_prop
  exact (ha.comp hp).div_const
lemma mrt_moving_LFunction_growth (χ : DirichletCharacter ℂ q)
    {r t A V B : ℝ}
    (hA : 0 ≤ A)
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
      ‖DirichletCharacter.LFunction χ (mrtMovingPoint r t z)‖ ≤ A)
    (hi : ‖(DirichletCharacter.LFunction χ (mrtMovingPoint r t 0))⁻¹‖ ≤ V)
    (hB : A * V ≤ Real.exp B) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
      ‖mrtMovingLFunction χ r t z‖ ≤ Real.exp B := by
  intro z hz
  unfold mrtMovingLFunction
  rw [div_eq_mul_inv, norm_mul]
  exact (mul_le_mul (hg z hz) hi (norm_nonneg _) hA).trans hB
lemma mrt_moving_LFunction_deriv (χ : DirichletCharacter ℂ q)
    {r t : ℝ} (hr : 0 < r) (ht : 3 * r < |t|)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    deriv (mrtMovingLFunction χ r t) z =
      (deriv (DirichletCharacter.LFunction χ) (mrtMovingPoint r t z) *
        ((3 * r : ℝ) : ℂ)) /
        DirichletCharacter.LFunction χ (mrtMovingPoint r t 0) := by
  have hp : HasDerivAt (mrtMovingPoint r t) ((3 * r : ℝ) : ℂ) z := by
    exact (hasDerivAt_const_mul ((3 * r : ℝ) : ℂ)).const_add
      (((1 + 2 * r : ℝ) : ℂ) + Complex.I * (t : ℂ))
  have hn := mrt_moving_point_ne_one hr ht hz
  exact (((χ.differentiableAt_LFunction _ (Or.inl hn)).hasDerivAt.comp z hp).div_const
    (DirichletCharacter.LFunction χ (mrtMovingPoint r t 0))).deriv
lemma mrt_moving_logderiv_eq (χ : DirichletCharacter ℂ q)
    {r t : ℝ} (hr : 0 < r) (ht : 3 * r < |t|)
    {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hn : DirichletCharacter.LFunction χ (mrtMovingPoint r t z) ≠ 0) :
    deriv (mrtMovingLFunction χ r t) z / mrtMovingLFunction χ r t z =
      ((3 * r : ℝ) : ℂ) *
        (deriv (DirichletCharacter.LFunction χ) (mrtMovingPoint r t z) /
          DirichletCharacter.LFunction χ (mrtMovingPoint r t z)) := by
  rw [mrt_moving_LFunction_deriv χ hr ht hz]
  unfold mrtMovingLFunction
  field_simp [hn, mrt_moving_point_center_ne_zero χ hr t]
theorem mrt_moving_logderiv_norm (χ : DirichletCharacter ℂ q)
    {r t B η : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) (hB : 0 < B)
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
      ‖mrtMovingLFunction χ r t z‖ ≤ Real.exp B)
    {z : ℂ} (hz : ‖z‖ ≤ 3 / 4)
    (hn : DirichletCharacter.LFunction χ (mrtMovingPoint r t z) ≠ 0)
    (hη : 0 < η)
    (hd : ∀ ρ ∈ mrtDiskZeros (mrtMovingLFunction χ r t), η ≤ ‖z - ρ‖) :
    ‖deriv (DirichletCharacter.LFunction χ) (mrtMovingPoint r t z) /
      DirichletCharacter.LFunction χ (mrtMovingPoint r t z)‖ ≤
      ((mrtCharacterLogDerivativeConstant +
        (1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) / η) * B) / (3 * r) := by
  have hf := mrt_moving_LFunction_analytic χ hr ht
  have h0 := mrt_moving_LFunction_zero χ hr t
  have hfn : mrtMovingLFunction χ r t z ≠ 0 :=
    div_ne_zero hn (mrt_moving_point_center_ne_zero χ hr t)
  have hh := mrt_disk_logderiv_norm _ hf h0 hB hg hz hfn hη hd
  rw [mrt_moving_logderiv_eq χ hr ht (hz.trans (by norm_num)) hn, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 3 * r)] at hh
  exact (le_div_iff₀ (by positivity : 0 < 3 * r)).mpr (by nlinarith only [hh])
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex ArithmeticFunction Filter
open scoped BigOperators Classical Topology ArithmeticFunction.Moebius
variable {q : ℕ} [NeZero q]
lemma mrt_character_inverse_real_majorant (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    ‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤
      ∑' n : ℕ, 1 / (n : ℝ) ^ s.re := by
  have hm := χ.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  have hb : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s.re) := by
    have hh := (LSeriesSummable_one_iff.mpr
      (show 1 < (s.re : ℂ).re by simpa using hs)).norm
    convert! hh using 1
    funext n
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0
    · simp [hn, Real.zero_rpow (show s.re ≠ 0 by linarith)]
    · simp [hn]
  have heq := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hne := χ.LSeries_ne_zero_of_one_lt_re hs
  have hi : (LSeries (fun n => χ (n : ZMod q)) s)⁻¹ =
      LSeries (fun n => χ (n : ZMod q) * ((μ n : ℤ) : ℂ)) s := by
    apply mul_left_cancel₀ hne
    simpa only [mul_inv_cancel₀ hne, Pi.mul_def] using heq.symm
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs, hi]
  calc
    _ ≤ ∑' n : ℕ, ‖LSeries.term
        (fun n => χ (n : ZMod q) * ((μ n : ℤ) : ℂ)) s n‖ :=
      norm_tsum_le_tsum_norm hm.norm
    _ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ s.re := by
      apply Summable.tsum_le_tsum (fun n => ?_) hm.norm hb
      rw [LSeries.norm_term_eq]
      split_ifs with hn
      · exact div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      · exact div_le_div_of_nonneg_right (mrtCharacter_twisted_moebius_norm χ n)
          (Real.rpow_nonneg n.cast_nonneg _)
theorem mrt_moving_center_inverse : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧
    ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ (q : ℕ) [NeZero q],
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
        ‖(DirichletCharacter.LFunction χ (mrtMovingPoint r t 0))⁻¹‖ ≤ 1 / r := by
  have he := tendsto_sub_mul_tsum_nat_rpow.eventually
    (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  obtain ⟨ε, hε, hlocal⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨min (ε / 4) (1 / 4), lt_min (by positivity) (by norm_num), min_le_right _ _, ?_⟩
  intro r hr hrr q _ χ t
  have hrε : r ≤ ε / 4 := hrr.trans (min_le_left _ _)
  have hnear : (1 + 2 * r : ℝ) ∈ Metric.ball 1 ε := by
    rw [Metric.mem_ball, Real.dist_eq, show 1 + 2 * r - 1 = 2 * r by ring,
      abs_of_pos (by positivity : 0 < 2 * r)]
    linarith
  have hright : 1 + 2 * r ∈ Set.Ioi (1 : ℝ) := by simp; linarith
  have ht := hlocal ⟨hnear, hright⟩
  have hs : 1 < (mrtMovingPoint r t 0).re := by simp [mrtMovingPoint]; linarith
  have hb := mrt_character_inverse_real_majorant χ hs
  have hre : (mrtMovingPoint r t 0).re = 1 + 2 * r := by simp [mrtMovingPoint]
  rw [hre] at hb
  apply hb.trans
  apply (le_div_iff₀ hr).mpr
  change (1 + 2 * r - 1) * (∑' n : ℕ, 1 / (n : ℝ) ^ (1 + 2 * r)) < 2 at ht
  have ht' : 2 * r * (∑' n : ℕ, 1 / (n : ℝ) ^ (1 + 2 * r)) < 2 := by
    simpa only [show 1 + 2 * r - 1 = 2 * r by ring] using ht
  nlinarith only [ht']
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Finset HurwitzZeta
open scoped Classical
noncomputable def mrtVKLog (t : ℝ) : ℝ := Real.log (|t| + 3)
noncomputable def mrtVKRadius (t : ℝ) : ℝ := (mrtVKLog t) ^ (-(2 / 3 : ℝ))
noncomputable def mrtHurwitzFirstTerm (a : ℝ) (s : ℂ) : ℂ :=
  if a = 0 then 0 else (a : ℂ) ^ (-s)
def MRTWeakHurwitzGrowthInput : Prop :=
  ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ t : ℝ, T ≤ |t| →
    ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ s : ℂ,
      1 - mrtVKRadius t ≤ s.re → s.re ≤ 1 + 5 * mrtVKRadius t →
      |s.im - t| ≤ 3 * mrtVKRadius t →
        ‖hurwitzZeta (a : UnitAddCircle) s - mrtHurwitzFirstTerm a s‖ ≤ (mrtVKLog t) ^ C
lemma mrt_hurwitz_first_term_bound {q : ℕ} [NeZero q] (j : ZMod q)
    {s : ℂ} (hs : s.re ≤ 2) :
    ‖mrtHurwitzFirstTerm ((j.val : ℝ) / q) s‖ ≤ (q : ℝ) ^ 2 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have ha : (j.val : ℝ) / q ≤ 1 := by
    exact (div_le_one hq).mpr (by exact_mod_cast (ZMod.val_lt j).le)
  by_cases hj : j.val = 0
  · simp [mrtHurwitzFirstTerm, hj]
  have hjp : (0 : ℝ) < j.val := by exact_mod_cast Nat.pos_of_ne_zero hj
  have ha0 : 0 < (j.val : ℝ) / q := div_pos hjp hq
  have hlo : 1 / (q : ℝ) ≤ (j.val : ℝ) / q :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj) hq.le
  rw [mrtHurwitzFirstTerm, if_neg ha0.ne', Complex.norm_cpow_eq_rpow_re_of_pos ha0,
    Complex.neg_re]
  calc
    _ ≤ ((j.val : ℝ) / q) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge ha0 ha (by linarith)
    _ ≤ (1 / (q : ℝ)) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by norm_num)
    _ = (q : ℝ) ^ 2 := by norm_num [Real.rpow_neg (by positivity : 0 ≤ 1 / (q : ℝ)),
      Real.rpow_two, one_div]
theorem mrt_character_of_hurwitz_growth {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} {A : ℝ}
    (hσ : 0 ≤ s.re) (hσ2 : s.re ≤ 2)
    (hh : ∀ a ∈ Set.Icc (0 : ℝ) 1,
      ‖hurwitzZeta (a : UnitAddCircle) s - mrtHurwitzFirstTerm a s‖ ≤ A) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (q : ℝ) * ((q : ℝ) ^ 2 + A) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hb (j : ZMod q) :
      ‖hurwitzZeta (ZMod.toAddCircle j) s‖ ≤ (q : ℝ) ^ 2 + A := by
    have ha : (j.val : ℝ) / q ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < q)).mpr
        (by exact_mod_cast (ZMod.val_lt j).le)⟩
    have he := norm_add_le
      (hurwitzZeta (((j.val : ℝ) / (q : ℝ)) : UnitAddCircle) s -
        mrtHurwitzFirstTerm ((j.val : ℝ) / q) s)
      (mrtHurwitzFirstTerm ((j.val : ℝ) / q) s)
    rw [sub_add_cancel] at he
    rw [ZMod.toAddCircle_apply]
    exact he.trans (by linarith [hh _ ha, mrt_hurwitz_first_term_bound j hσ2])
  have hpow : ‖(q : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos
      (by positivity : (0 : ℝ) < q), Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos hq (by linarith)
  unfold DirichletCharacter.LFunction ZMod.LFunction
  rw [norm_mul]
  calc
    _ ≤ 1 * ‖∑ j : ZMod q, χ j * hurwitzZeta (ZMod.toAddCircle j) s‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ ∑ j : ZMod q, ‖χ j * hurwitzZeta (ZMod.toAddCircle j) s‖ := by
      simpa only [one_mul] using norm_sum_le (Finset.univ) _
    _ ≤ ∑ _j : ZMod q, ((q : ℝ) ^ 2 + A) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      calc
        _ ≤ 1 * ((q : ℝ) ^ 2 + A) := mul_le_mul (χ.norm_le_one _) (hb j)
          (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    _ = (q : ℝ) * ((q : ℝ) ^ 2 + A) := by simp [mul_add]
lemma mrt_moving_point_region {r t : ℝ} (hr : 0 ≤ r)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - r ≤ (mrtMovingPoint r t z).re ∧
      (mrtMovingPoint r t z).re ≤ 1 + 5 * r ∧
      |(mrtMovingPoint r t z).im - t| ≤ 3 * r := by
  have hre := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
  have him := (Complex.abs_im_le_norm z).trans hz
  simp only [mrtMovingPoint, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, mul_zero, sub_zero,
    Complex.add_im, Complex.mul_im, zero_add]
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  rw [add_sub_cancel_left, add_zero, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * r)]
  nlinarith
end TwoPointCorrelations
end OAI
namespace Erdos970
open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
namespace trunc
end trunc
namespace W1
end W1
namespace W21
variable {f : W21}
noncomputable def norm (f : ℝ → ℂ) : ℝ :=
    (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)
lemma norm_nonneg {f : ℝ → ℂ} : 0 ≤ norm f :=
  add_nonneg (integral_nonneg (fun t => by simp))
    (mul_nonneg (by positivity) (integral_nonneg (fun t => by simp)))
end W21
end Erdos970
namespace Erdos970
open _root_.Complex BigOperators Nat Classical Real Topology Filter
open _root_.Set MeasureTheory intervalIntegral Asymptotics
open scoped Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}
abbrev HolomorphicOn (f : ℂ → E) (s : Set ℂ) : Prop :=
    DifferentiableOn ℂ f s
theorem existsDifferentiableOn_of_bddAbove [CompleteSpace E]
    {s : Set ℂ} {c : ℂ} (hc : s ∈ nhds c)
    (hd : HolomorphicOn f (s \ {c}))
    (hb : BddAbove (norm ∘ f '' (s \ {c}))) :
    ∃ (g : ℂ → E),
      HolomorphicOn g s ∧ Set.EqOn f g (s \ {c}) :=
  ⟨Function.update f c (limUnder (𝓝[{c}ᶜ] c) f),
    differentiableOn_update_limUnder_of_bddAbove hc hd hb,
    fun z hz ↦ if h : z = c then (hz.2 h).elim
      else by simp [h]⟩
lemma IsBigO_to_BddAbove {f : ℂ → ℂ} {p : ℂ}
    (f_near_p : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    ∃ U ∈ 𝓝 p, BddAbove (norm ∘ f '' (U \ {p})) := by
  simp only [isBigO_iff, Pi.one_apply, one_mem, CStarRing.norm_of_mem_unitary, mul_one] at f_near_p
  obtain ⟨c, hc⟩ := f_near_p
  dsimp [Filter.Eventually, nhdsWithin] at hc
  rw [mem_inf_principal'] at hc
  obtain ⟨U, hU, ⟨U_is_open, p_in_U⟩⟩ := mem_nhds_iff.mp hc
  use U
  constructor
  · exact IsOpen.mem_nhds U_is_open p_in_U
  · refine bddAbove_def.mpr ?_
    use c
    intro y hy
    simp only [Function.comp_apply, mem_image, Set.mem_sdiff, mem_singleton_iff] at hy
    obtain ⟨x, ⟨x_in_U, x_not_p⟩, fxy⟩ := hy
    rw [← fxy]
    simpa [x_not_p] using hU x_in_U
end Erdos970
namespace Erdos970
open _root_.Complex Topology Filter Interval _root_.Set Asymptotics
theorem ResidueOfTendsTo {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (hU : U ∈ 𝓝 p)
    (hf : HolomorphicOn f (U \ {p}))
    {A : ℂ}
    (h_limit : Tendsto (fun s ↦ (s - p) * f s) (𝓝[≠] p) (𝓝 A)) :
    ∃ V ∈ 𝓝 p,
    BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (V \ {p})) := by
  have h_event : ∀ᶠ s in 𝓝[≠] p, ‖(s - p) * f s - A‖ < 1 := by
    simp_rw [← dist_eq_norm_sub]
    exact h_limit.eventually (Metric.ball_mem_nhds _ (by norm_num))
  have h_event_nhds :
      ∀ᶠ s in 𝓝 p, s ≠ p → ‖(s - p) * f s - A‖ < 1 := by
    exact (eventually_nhdsWithin_iff).1 h_event
  rcases (eventually_nhds_iff.1 h_event_nhds) with ⟨V₀, hV₀_mem, hV₀_prop⟩
  have h_bound :
      ∀ s, s ∈ V₀ \ {p} → ‖(s - p) * f s‖ ≤ ‖A‖ + 1 := by
    intro s hs
    rcases hs with ⟨hV₀, hsne⟩
    calc ‖(s - p) * f s‖ = ‖((s - p) * f s - A) + A‖ := by
          ring_nf
        _ ≤ ‖(s - p) * f s - A‖ + ‖A‖ := norm_add_le ((s - p) * f s - A) A
        _ ≤ 1 + ‖A‖ := add_le_add_left (le_of_lt (hV₀_mem s hV₀ hsne)) ‖A‖
        _ = ‖A‖ + 1 := add_comm 1 ‖A‖
  have h_bdd :
      BddAbove (norm ∘ (fun s ↦ (s - p) * f s) '' (V₀ \ {p})) := by
    refine ⟨‖A‖ + 1, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact h_bound s hs
  set W : Set ℂ := V₀ ∩ U with hW_def
  have hW_mem : (W : Set ℂ) ∈ 𝓝 p := inter_mem (IsOpen.mem_nhds hV₀_prop.1 hV₀_prop.2) hU
  have h_subset_V₀ : (W \ {p}) ⊆ (V₀ \ {p}) := by
    intro z hz; exact ⟨hz.1.1, hz.2⟩
  have h_prod_holo : HolomorphicOn (fun z ↦ (z - p) * f z) (W \ {p}) := by
    have h_id : HolomorphicOn (fun z : ℂ ↦ z - p) (W \ {p}) :=
      Differentiable.differentiableOn (Differentiable.sub_const differentiable_fun_id p)
    have hfW : HolomorphicOn f (W \ {p}) := by
      apply hf.mono
      exact Set.sdiff_subset_sdiff_left inter_subset_right
    simpa using! h_id.mul hfW
  have h_bdd_W : BddAbove (norm ∘ (fun s ↦ (s - p) * f s) '' (W \ {p})) :=
    h_bdd.mono (image_mono h_subset_V₀)
  obtain ⟨g, hg_holo, hg_eq⟩ :=
    existsDifferentiableOn_of_bddAbove hW_mem h_prod_holo h_bdd_W
  have h_event_eq :
      (fun z ↦ g z) =ᶠ[𝓝[≠] p] fun z ↦ (z - p) * f z := by
    have hW_diff_mem : (W \ {p} : Set ℂ) ∈ 𝓝[≠] p :=
      sdiff_mem_nhdsWithin_compl hW_mem {p}
    exact (hg_eq.eventuallyEq_of_mem hW_diff_mem).symm
  have h_tendsto_gA : Tendsto g (𝓝[≠] p) (𝓝 A) :=
      h_limit.congr' (id (EventuallyEq.symm h_event_eq))
  have hpW : p ∈ W := by
    exact mem_of_mem_nhds hW_mem
  have h_cont_g : ContinuousAt g p := by
    apply (hg_holo.continuousOn.continuousWithinAt hpW).continuousAt hW_mem
  have h_tendsto_gp : Tendsto g (𝓝[≠] p) (𝓝 (g p)) :=
    h_cont_g.tendsto.mono_left inf_le_left
  have g_p_eq : g p = A :=
    tendsto_nhds_unique' (NormedField.nhdsNE_neBot p) h_tendsto_gp h_tendsto_gA
  let q : ℂ → ℂ := fun z ↦ (g z - A) / (z - p)
  have h_deriv : HasDerivAt g (deriv g p) p := by
    exact DifferentiableOn.hasDerivAt hg_holo hW_mem
  have h_q_limit : Tendsto q (𝓝[≠] p) (𝓝 (deriv g p)) := by
    rw [hasDerivAt_iff_tendsto_slope] at h_deriv
    unfold slope at h_deriv
    simp only [vsub_eq_sub, smul_eq_mul, inv_mul_eq_div, g_p_eq] at h_deriv
    exact h_deriv
  have h_event_q : ∀ᶠ z in 𝓝[≠] p, ‖q z - deriv g p‖ < 1 := by
    simp_rw [← dist_eq_norm_sub]
    exact h_q_limit.eventually (Metric.ball_mem_nhds _ (by norm_num))
  have h_event_q_nhds : ∀ᶠ z in 𝓝 p, z ≠ p → ‖q z - deriv g p‖ < 1 := by
    simpa using (eventually_nhdsWithin_iff).1 h_event_q
  rcases (eventually_nhds_iff.1 h_event_q_nhds) with
    ⟨V₁, hV₁_mem, hV₁_prop⟩
  have h_q_bound :
      ∀ z, z ∈ V₁ \ {p} → ‖q z‖ ≤ ‖deriv g p‖ + 1 := by
    intro z hz
    rcases hz with ⟨hV₁, hz_ne⟩
    calc ‖q z‖ = ‖(q z - deriv g p) + (deriv g p)‖ := by
          ring_nf
        _ ≤ ‖q z - deriv g p‖ + ‖deriv g p‖ := norm_add_le (q z - deriv g p) (deriv g p)
        _ ≤ 1 + ‖deriv g p‖  := add_le_add_left (le_of_lt (hV₁_mem z hV₁ hz_ne)) ‖deriv g p‖
        _ = ‖deriv g p‖ + 1 := add_comm 1 ‖deriv g p‖
  have h_eq_diff :
      EqOn (fun z ↦ f z - A * (z - p)⁻¹) q (W \ {p}) := by
    intro z hz
    simp only
    have hz_ne : (z - p) ≠ 0 := sub_ne_zero.mpr hz.2
    have hgz : g z = (z - p) * f z := by
      exact id (EqOn.symm hg_eq) hz
    simp only [hgz, q]
    field_simp
  apply IsBigO_to_BddAbove
  rw [isBigO_iff]
  use ‖deriv g p‖ + 1
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [IsOpen.mem_nhds hV₁_prop.1 hV₁_prop.2, hW_mem] with z hV₁ hW z_ne_p
  specialize h_eq_diff ⟨ hW, z_ne_p⟩
  simp only [Pi.sub_apply, Pi.one_apply, one_mem, CStarRing.norm_of_mem_unitary,
    mul_one] at h_eq_diff ⊢
  rw [h_eq_diff]
  exact h_q_bound _ ⟨hV₁, z_ne_p⟩
theorem riemannZetaResidue :
    ∃ U ∈ 𝓝 1, BddAbove (norm ∘ (riemannZeta - (fun s ↦ (s - 1)⁻¹)) '' (U \ {1})) := by
  have zeta_holc : HolomorphicOn riemannZeta (univ \ {1}) := by
    intro y hy
    exact DifferentiableAt.differentiableWithinAt <| differentiableAt_riemannZeta hy.2
  convert! ResidueOfTendsTo univ_mem zeta_holc riemannZeta_residue_one using 6
  simp
theorem deriv_eqOn_of_eqOn_punctured (f g : ℂ → ℂ) (U : Set ℂ) (p : ℂ)
    (hU_open : IsOpen U)
    (h_eq : EqOn f g (U \ {p})) :
    EqOn (deriv f) (deriv g) (U \ {p}) := by
  intro x hx
  apply EventuallyEq.deriv_eq
  filter_upwards [IsOpen.mem_nhds (hU_open.sdiff isClosed_singleton) hx] with t ht using h_eq ht
theorem analytic_deriv_bounded_near_point
    (f : ℂ → ℂ) {U : Set ℂ} {p : ℂ} (hU : IsOpen U) (hp : p ∈ U) (hf : HolomorphicOn f U) :
    (deriv f) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
  have U_in_filter : U ∈ 𝓝 p := by
    exact IsOpen.mem_nhds hU hp
  have T := (analyticOn_iff_differentiableOn hU).mpr hf
  have T2 : ContDiffOn ℂ 1 f U :=
      DifferentiableOn.contDiffOn hf hU
  have T3 : ContinuousOn (fun x ↦ ((deriv f) x)) U := by
    apply T2.continuousOn_deriv_of_isOpen hU (by simp)
  have T4 := T3.continuousAt U_in_filter
  have T5 : (deriv f) =O[𝓝 p] (1 : ℂ → ℂ) :=
    T4.norm.isBoundedUnder_le.isBigO_one ℂ
  exact Asymptotics.IsBigO.mono T5 inf_le_left
theorem derivative_const_plus_product {g : ℂ → ℂ} (A p x : ℂ) (hg : DifferentiableAt ℂ g x) :
    deriv ((fun _ ↦ A) + g * fun s ↦ s - p) x = deriv g x * (x - p) + g x := by
  rw [deriv_add (by fun_prop) (by fun_prop), deriv_const, deriv_mul hg (by fun_prop)]
  simp
lemma deriv_inv_sub {x p : ℂ} (hp : x ≠ p) :
  deriv (fun z => (z - p)⁻¹) x =  -((x - p) ^ 2)⁻¹ := by
  rw [deriv_fun_inv'' (by fun_prop) (by grind)]
  simp
  field
theorem deriv_f_minus_A_inv_sub_clean (f : ℂ → ℂ) (A x p : ℂ)
    (hf : DifferentiableAt ℂ f x) (hp : x ≠ p) :
    deriv (f  - (fun z ↦ A * (z - p)⁻¹)) x = deriv f x + A * ((x - p) ^ 2)⁻¹ := by
  have h1 : DifferentiableAt ℂ (fun z => (z - p)⁻¹) x := by
    fun_prop (disch := grind)
  rw [deriv_sub hf (h1.const_mul A), deriv_const_mul A h1, deriv_inv_sub hp]
  ring
theorem nonZeroOfBddAbove {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (U_in_nhds : U ∈ 𝓝 p) {A : ℂ} (A_ne_zero : A ≠ 0)
    (f_near_p : BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (U \ {p}))) :
    ∃ V ∈ 𝓝 p, IsOpen V ∧ ∀ s ∈ V \ {p}, f s ≠ 0 := by
  have h_decomp : ∀ s, f s = (f s - A * (s - p)⁻¹) + A * (s - p)⁻¹ := by
    intro s
    ring
  obtain ⟨M, hM⟩ := f_near_p
  have A_norm_pos : 0 < ‖A‖ := norm_pos_iff.mpr A_ne_zero
  let δ := ‖A‖ / (‖M‖ + 1)
  have δ_pos : 0 < δ := by
    refine div_pos A_norm_pos (add_pos_of_nonneg_of_pos (norm_nonneg M) one_pos)
  obtain ⟨V, hV_open, hV_mem, hV_sub⟩ : ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∩ Metric.ball p δ := by
    obtain ⟨W, hW_sub, hW_open, hW_mem⟩ := mem_nhds_iff.mp U_in_nhds
    let V := W ∩ Metric.ball p δ
    have VNp : V ∈ 𝓝 p := (𝓝 p).inter_mem (IsOpen.mem_nhds hW_open hW_mem)
      (Metric.ball_mem_nhds p δ_pos)
    exact ⟨V, IsOpen.inter hW_open Metric.isOpen_ball, mem_of_mem_nhds VNp,
      inter_subset_inter_left _ hW_sub⟩
  use V, mem_nhds_iff.mpr ⟨V, subset_refl V, hV_open, hV_mem⟩, hV_open
  intro s hs
  have hs_in_U : s ∈ U := hV_sub hs.1 |>.1
  have hs_near_p : dist s p < δ := hV_sub hs.1 |>.2
  have hs_ne_p : s ≠ p := hs.2
  rw [h_decomp s]
  have bound_first : ‖f s - A * (s - p)⁻¹‖ ≤ M := by
    apply hM
    exact ⟨s, ⟨hs_in_U, hs_ne_p⟩, rfl⟩
  have large_second : ‖M‖ + 1 < ‖A * (s - p)⁻¹‖ := by
    rw [norm_mul, norm_inv, ← div_eq_mul_inv]
    rw [lt_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs_ne_p))]
    rw [mul_comm, ← lt_div_iff₀ (add_pos_of_nonneg_of_pos (norm_nonneg M) one_pos)]
    rw [dist_eq_norm_sub] at hs_near_p
    exact hs_near_p
  by_contra h_zero
  rw [add_eq_zero_iff_eq_neg] at h_zero
  rw [h_zero, norm_neg] at bound_first
  have : ‖M‖ + 1 < ‖M‖ := (lt_of_lt_of_le (lt_of_lt_of_le large_second bound_first)
    (Real.le_norm_self M))
  norm_num at this
theorem logDerivResidue' {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (U_is_open : IsOpen U)
    (non_zero : ∀ x ∈ U \ {p}, f x ≠ 0)
    (holc : HolomorphicOn f (U \ {p}))
    (U_in_nhds : U ∈ 𝓝 p) {A : ℂ} (A_ne_zero : A ≠ 0)
    (f_near_p : BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (U \ {p}))) :
    (deriv f * f⁻¹ + (fun s ↦ (s - p)⁻¹)) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
  have simpleHolo : HolomorphicOn (fun s ↦ A / (s - p)) (U \ {p}) := by
    apply DifferentiableOn.mono (t := {p}ᶜ)
    · apply DifferentiableOn.div
      · exact differentiableOn_const _
      · exact DifferentiableOn.sub differentiableOn_id (differentiableOn_const _)
      · exact fun x hx => by rw [sub_ne_zero]; exact hx
    · rintro s ⟨_, hs⟩ ; exact hs
  have f_minus_pole_is_holomorphic : HolomorphicOn (f - (fun s ↦ A * (s - p)⁻¹)) (U \ {p}) := by
    exact (DifferentiableOn.sub_iff_right holc).mpr simpleHolo
  let ⟨g, ⟨g_is_holomorphic, g_is_f_minus_pole⟩⟩ := existsDifferentiableOn_of_bddAbove
    U_in_nhds f_minus_pole_is_holomorphic f_near_p
  let h := (fun _ ↦ A) + g * (fun (s : ℂ) ↦ (s - p))
  have linear_is_holomorphic : HolomorphicOn (fun (s : ℂ ) ↦ (s - p)) U := by
    exact DifferentiableOn.sub_const differentiableOn_id p
  have h_is_holomorphic : HolomorphicOn h U := by
    have T := DifferentiableOn.mul g_is_holomorphic linear_is_holomorphic
    exact DifferentiableOn.const_add A T
  have h_continuous : ContinuousOn h U :=
    by exact DifferentiableOn.continuousOn h_is_holomorphic
  have deriv_h_identity : ∀x ∈ (U \ {p}), (deriv h) x = f x + (deriv f x) * (x - p) := by
    intro x x_in_u_not_p
    have x_in_u : x ∈ U := by exact Set.mem_of_mem_sdiff x_in_u_not_p
    have x_not_p : x ≠ p := by
      exact ((Set.mem_sdiff x).mp x_in_u_not_p).2
    have weird : U ∈ 𝓝 x := by
      exact IsOpen.mem_nhds (U_is_open) (x_in_u)
    rw [derivative_const_plus_product, ← g_is_f_minus_pole x_in_u_not_p,
      ← deriv_eqOn_of_eqOn_punctured _ _ U p U_is_open g_is_f_minus_pole x_in_u_not_p,
      deriv_f_minus_A_inv_sub_clean]
    · simp only [Pi.sub_apply]
      have := sub_ne_zero_of_ne x_not_p
      field_simp
      ring
    · apply holc.differentiableAt
      exact Filter.inter_mem weird <| compl_singleton_mem_nhds x_not_p
    · exact x_not_p
    · exact g_is_holomorphic.differentiableAt weird
  have h_identity : ∀x ∈ (U \ {p}), h x = (f x) * (x - p)  := by
    intro x x_in_u_not_p
    have hyp_x_not_p : x ≠ p := by
      exact ((Set.mem_sdiff x).mp x_in_u_not_p).2
    simp only [h, Pi.add_apply, Pi.mul_apply]
    rw [← g_is_f_minus_pole x_in_u_not_p]
    simp only [Pi.sub_apply]
    field [sub_ne_zero.mpr hyp_x_not_p]
  have log_deriv_f_plus_pole_equal_log_deriv_h :
      EqOn (deriv f * f⁻¹ + fun s ↦ (s - p)⁻¹) ((deriv h) * h⁻¹) (U \ {p}) := by
    simp only [Set.mem_sdiff, mem_singleton_iff, ne_eq, and_imp, Function.comp_apply, Pi.sub_apply,
      DifferentiableOn.sub_iff_right, differentiableOn_const, DifferentiableOn.fun_sub_iff_left,
      holc] at *
    intro x hyp_x
    have x_not_p : x ≠ p := by
      exact ((Set.mem_sdiff x).mp hyp_x).2
    have x_in_u : x ∈ U := by exact Set.mem_of_mem_sdiff hyp_x
    simp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply]
    rw [deriv_h_identity _ x_in_u x_not_p, h_identity _ x_in_u x_not_p]
    field [sub_ne_zero.mpr x_not_p, non_zero x (x_in_u) x_not_p]
  have h_inv_bounded :
      h⁻¹ =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
    have : ContinuousAt h⁻¹ p := by
      apply ContinuousOn.continuousAt h_continuous U_in_nhds |>.inv₀
      simp [h, A_ne_zero]
    exact Asymptotics.IsBigO.mono (this.norm.isBoundedUnder_le.isBigO_one ℂ) inf_le_left
  have h_deriv_bounded :
        (deriv h) =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
          analytic_deriv_bounded_near_point h U_is_open
            (by exact mem_of_mem_nhds U_in_nhds) h_is_holomorphic
  have h_log_deriv_bounded :
    ((deriv h) * h⁻¹) =O[𝓝[≠] p] (1 : ℂ → ℂ)  := by
      have T := Asymptotics.IsBigO.mul h_deriv_bounded h_inv_bounded
      exact IsBigO.of_const_mul_right T
  have u_not_p_in_filter : U \ {p} ∈ 𝓝[≠] p := by
    exact sdiff_mem_nhdsWithin_compl U_in_nhds {p}
  have T := Set.EqOn.eventuallyEq_of_mem log_deriv_f_plus_pole_equal_log_deriv_h u_not_p_in_filter
  exact EventuallyEq.trans_isBigO T h_log_deriv_bounded
theorem logDerivResidue {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (non_zero : ∀ x ∈ U \ {p}, f x ≠ 0)
    (holc : HolomorphicOn f (U \ {p}))
    (U_in_nhds : U ∈ 𝓝 p) {A : ℂ} (A_ne_zero : A ≠ 0)
    (f_near_p : BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (U \ {p}))) :
    (deriv f * f⁻¹ + (fun s ↦ (s - p)⁻¹)) =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
    by
      let ⟨U', ⟨a,b,c⟩⟩ := mem_nhds_iff.mp U_in_nhds
      have W : (U' \ {p}) ⊆ U' := by
        exact Set.sdiff_subset
      have T : (U' \ {p}) ⊆ (U \ {p}) := by
        exact Set.sdiff_subset_sdiff a (subset_refl _)
      refine logDerivResidue' b ?_ ?_ (IsOpen.mem_nhds b c) A_ne_zero ?_
      · intro x hyp_x
        exact non_zero x <| T hyp_x
      · exact DifferentiableOn.mono holc T
      · exact (f_near_p.mono (image_mono (Set.sdiff_subset_sdiff a (subset_refl _))))
lemma BddAbove_to_IsBigO {f : ℂ → ℂ} {p : ℂ}
    {U : Set ℂ} (hU : U ∈ 𝓝 p) (bdd : BddAbove (norm ∘ f '' (U \ {p}))) :
    f =O[𝓝[≠] p] (1 : ℂ → ℂ)  := by
  dsimp [BddAbove, upperBounds] at bdd
  rcases bdd with ⟨C, hC⟩
  have h : ∀ x ∈ U \ {p}, ‖f x‖ ≤ C := by
    intro x hx
    have fx_is_norm : ‖f x‖ ∈ norm ∘ f ''(U \ {p}) := by
      exact ⟨x, hx, rfl⟩
    exact hC fx_is_norm
  rw [Asymptotics.isBigO_iff]
  use C
  rw [eventually_nhdsWithin_iff]
  simp only [Set.mem_sdiff, mem_singleton_iff, and_imp, mem_compl_iff, Pi.one_apply, one_mem,
    CStarRing.norm_of_mem_unitary, mul_one] at h ⊢
  filter_upwards [hU] using h
theorem logDerivResidue'' {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (non_zero : ∀ x ∈ U \ {p}, f x ≠ 0)
    (holc : HolomorphicOn f (U \ {p}))
    (U_in_nhds : U ∈ 𝓝 p) {A : ℂ} (A_ne_zero : A ≠ 0)
    (f_near_p : BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (U \ {p}))) :
    ∃ V ∈ 𝓝 p, BddAbove (norm ∘ (deriv f * f⁻¹ + (fun s ↦ (s - p)⁻¹)) '' (V \ {p})) := by
  apply IsBigO_to_BddAbove
  exact logDerivResidue non_zero holc U_in_nhds A_ne_zero f_near_p
theorem riemannZetaLogDerivResidue :
    ∃ U ∈ 𝓝 1, BddAbove (norm ∘ (-((deriv riemannZeta) / riemannZeta) - (fun s ↦ (s - 1)⁻¹)) '' (U \ {1})) := by
  obtain ⟨U,U_in_nhds, hU⟩ := riemannZetaResidue
  have hU' : BddAbove (norm ∘ (riemannZeta - fun s ↦ 1 * (s - 1)⁻¹) '' (U \ {1})) := by
    simp only [Function.comp_apply, Pi.sub_apply, one_mul] at hU ⊢
    exact hU
  obtain ⟨V,V_in_nhds, V_is_open, hV⟩ := nonZeroOfBddAbove U_in_nhds one_ne_zero hU'
  let W := V ∩ interior U
  have hW : ∀ s ∈ W \ {1}, riemannZeta s ≠ 0 := by
    intro s hs
    have s_in_V_diff : s ∈ V \ {1} := ⟨hs.1.1, hs.2⟩
    exact hV s s_in_V_diff
  have ζ_holc: HolomorphicOn riemannZeta (W \ {1}) := by
    intro y hy
    simp only [Set.mem_sdiff, mem_singleton_iff] at hy
    refine DifferentiableAt.differentiableWithinAt ?_
    apply differentiableAt_riemannZeta hy.2
  have W_in_nhds : W ∈ 𝓝 1 := by
    refine inter_mem V_in_nhds ?_
    exact interior_mem_nhds.mpr U_in_nhds
  have := logDerivResidue'' hW ζ_holc W_in_nhds one_ne_zero
  have HW : BddAbove (norm ∘ (riemannZeta - fun s ↦ (s - 1)⁻¹) '' (W \ {1})) := by
    obtain ⟨c, hc⟩ := bddAbove_def.mp hU
    apply bddAbove_def.mpr
    use c
    rintro y ⟨x, x_in_W, fxy⟩
    apply hc
    exact ⟨x, ⟨interior_subset x_in_W.1.2, x_in_W.2⟩, fxy⟩
  simp only [one_mul] at this
  have aux: ∀ a, ‖-(deriv riemannZeta a / riemannZeta a) - (a - 1)⁻¹‖ = ‖(deriv riemannZeta a / riemannZeta a) + (a - 1)⁻¹‖ := by
    intro a
    calc ‖-(deriv riemannZeta a / riemannZeta a) - (a - 1)⁻¹‖
         = ‖-((deriv riemannZeta a / riemannZeta a) + (a - 1)⁻¹)‖ := by ring_nf
       _ = ‖(deriv riemannZeta a / riemannZeta a) + (a - 1)⁻¹‖ := by rw [norm_neg]
  simp only [Function.comp_apply, Pi.sub_apply] at hU
  simp only [Function.comp_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, aux]
  apply this HW
theorem riemannZetaLogDerivResidueBigO :
    (-(deriv riemannZeta) / riemannZeta - fun z ↦ (z - 1)⁻¹) =O[nhdsWithin 1 {1}ᶜ] (1 : ℂ → ℂ) := by
  obtain ⟨U, hU, bdd⟩ := riemannZetaLogDerivResidue
  convert! BddAbove_to_IsBigO hU bdd using 2
  rw [neg_div]
open ArithmeticFunction (vonMangoldt)
end Erdos970
namespace OAI
namespace TwoPointCorrelations
open Complex
open scoped Classical
noncomputable def mrtVKWeight (q : ℕ) (t : ℝ) : ℝ :=
  1 + Real.log (q : ℝ) + Real.log (mrtVKLog t)
lemma mrt_moving_growth_budget {x H C : ℝ} (hx : 1 ≤ x) (hH : 1 ≤ H) (hC : 0 < C) :
    x * (x ^ 2 + H ^ C) * H ^ (2 / 3 : ℝ) ≤
      Real.exp ((C + 4) * (1 + Real.log x + Real.log H)) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hHC : 1 ≤ H ^ C := Real.one_le_rpow hH hC.le
  have hx3 : x ≤ x ^ 3 := by
    have hm := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x * (x + 1) by positivity)
    nlinarith only [hm]
  have hx30 : 0 ≤ x ^ 3 := pow_nonneg hx0.le _
  have ha : x * (x ^ 2 + H ^ C) ≤ 2 * x ^ 3 * H ^ C := by
    have ha1 := mul_le_mul_of_nonneg_left hHC hx30
    have ha2 := mul_le_mul_of_nonneg_right hx3 (Real.rpow_nonneg hH0.le C)
    nlinarith only [ha1, ha2]
  have hxpow : x ^ 3 ≤ x ^ (C + 4) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num
    linarith
  have hHpow : H ^ (C + 2 / 3) ≤ H ^ (C + 4) :=
    Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  have hE : 2 ≤ Real.exp (C + 4) := by linarith [Real.add_one_le_exp (C + 4)]
  have he : Real.exp ((C + 4) * (1 + Real.log x + Real.log H)) =
      Real.exp (C + 4) * x ^ (C + 4) * H ^ (C + 4) := by
    rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hH0,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ (2 * x ^ 3 * H ^ C) * H ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hH0.le _)
    _ = 2 * x ^ 3 * H ^ (C + 2 / 3) := by rw [Real.rpow_add hH0]; ring
    _ ≤ Real.exp (C + 4) * x ^ (C + 4) * H ^ (C + 4) := by
      exact mul_le_mul (mul_le_mul hE hxpow hx30 (Real.exp_nonneg _)) hHpow
        (Real.rpow_nonneg hH0.le _) (by positivity)
    _ = _ := he.symm
lemma mrt_VKWeight_ge_one {q : ℕ} [NeZero q] {t : ℝ} (hH : 1 ≤ mrtVKLog t) :
    1 ≤ mrtVKWeight q t := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  unfold mrtVKWeight
  linarith [Real.log_nonneg hq, Real.log_nonneg hH]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex
open scoped Classical
lemma mrt_VKLog_pos (t : ℝ) : 0 < mrtVKLog t :=
  Real.log_pos (by linarith [abs_nonneg t])
lemma mrt_VKLog_double (t : ℝ) : mrtVKLog t ≤ mrtVKLog (2 * t) := by
  apply Real.log_le_log (by positivity : 0 < |t| + 3)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_nonneg t]
lemma mrt_VKRadius_double (t : ℝ) : mrtVKRadius (2 * t) ≤ mrtVKRadius t := by
  exact Real.rpow_le_rpow_of_nonpos (mrt_VKLog_pos t) (mrt_VKLog_double t) (by norm_num)
lemma mrt_moving_shifted_region {r R v t : ℝ} (hr : 0 ≤ r) (hR : r ≤ R)
    (hshift : 3 * r + |v - t| ≤ 3 * R) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - R ≤ (mrtMovingPoint r v z).re ∧
      (mrtMovingPoint r v z).re ≤ 1 + 5 * R ∧
      |(mrtMovingPoint r v z).im - t| ≤ 3 * R := by
  have hreg := mrt_moving_point_region (t := v) hr hz
  refine ⟨by linarith [hreg.1], by linarith [hreg.2.1], ?_⟩
  calc
    _ = |((mrtMovingPoint r v z).im - v) + (v - t)| := by congr 1; ring
    _ ≤ |(mrtMovingPoint r v z).im - v| + |v - t| := abs_add_le _ _
    _ ≤ 3 * r + |v - t| := add_le_add_left hreg.2.2 _
    _ ≤ _ := hshift
theorem MRTWeakHurwitzGrowthInput.local_disks (h : MRTWeakHurwitzGrowthInput) :
    ∃ D T r₀ : ℝ, 1 ≤ D ∧ 0 < T ∧ 0 < r₀ ∧ r₀ ≤ 1 / 5 ∧
      ∀ t : ℝ, T ≤ |t| → 1 ≤ mrtVKLog (2 * t) →
        mrtVKRadius (2 * t) / 16 ≤ r₀ →
        ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q),
        ∀ v : ℝ, |v - t| ≤ 3 * (mrtVKRadius (2 * t) / 16) →
          (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
            ‖mrtMovingLFunction χ (mrtVKRadius (2 * t) / 16) v z‖ ≤
              Real.exp (D * mrtVKWeight q (2 * t))) ∧
          (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
            ‖mrtMovingLFunction (χ ^ 2) (mrtVKRadius (2 * t) / 16) (2 * v) z‖ ≤
              Real.exp (D * mrtVKWeight q (2 * t))) := by
  obtain ⟨C, T, hC, hT, hg⟩ := h
  obtain ⟨r₀, hr₀, _, hi⟩ := mrt_moving_center_inverse
  have hl16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  refine ⟨C + 4 + Real.log 16, T, min r₀ (1 / 5), by linarith, hT,
    lt_min hr₀ (by norm_num), min_le_right _ _, ?_⟩
  intro t ht hH hr q _ χ v hv
  let H := mrtVKLog (2 * t)
  let r := mrtVKRadius (2 * t) / 16
  let A := (q : ℝ) * ((q : ℝ) ^ 2 + H ^ C)
  have hH0 : 0 < H := mrt_VKLog_pos (2 * t)
  have hrp : 0 < r := div_pos (Real.rpow_pos_of_pos hH0 _) (by norm_num)
  have hrsmall : r ≤ 1 / 5 := hr.trans (min_le_right _ _)
  have hrR2 : r ≤ mrtVKRadius (2 * t) := by
    have hR : 0 < mrtVKRadius (2 * t) := Real.rpow_pos_of_pos hH0 _
    dsimp [r]
    linarith
  have hrR : r ≤ mrtVKRadius t := hrR2.trans (mrt_VKRadius_double t)
  have ht2 : T ≤ |2 * t| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg t]
  have hraw (ψ : DirichletCharacter ℂ q) (w u : ℝ)
      (hu : T ≤ |u|) (hru : r ≤ mrtVKRadius u)
      (hshift : 3 * r + |w - u| ≤ 3 * mrtVKRadius u)
      (hHu : mrtVKLog u ≤ H) :
      ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
        ‖DirichletCharacter.LFunction ψ (mrtMovingPoint r w z)‖ ≤ A := by
    intro z hz
    have hzn : ‖z‖ ≤ 1 := by
      have hh : ‖z‖ ≤ 15 / 16 := by simpa using hz
      linarith
    have hreg := mrt_moving_shifted_region hrp.le hru hshift hzn
    have hown := mrt_moving_point_region (t := w) hrp.le hzn
    apply mrt_character_of_hurwitz_growth ψ (by linarith [hown.1])
      (by linarith [hown.2.1])
    intro a ha
    exact (hg u hu a ha _ hreg.1 hreg.2.1 hreg.2.2).trans
      (Real.rpow_le_rpow (mrt_VKLog_pos u).le hHu hC.le)
  have hraw1 := hraw χ v t ht hrR (by
    change |v - t| ≤ 3 * r at hv
    have hRR := mrt_VKRadius_double t
    have heR : 16 * r = mrtVKRadius (2 * t) := by dsimp [r]; ring
    nlinarith) (mrt_VKLog_double t)
  have hshift2 : 3 * r + |2 * v - 2 * t| ≤ 3 * mrtVKRadius (2 * t) := by
    have he : 2 * v - 2 * t = 2 * (v - t) := by ring
    rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    change |v - t| ≤ 3 * r at hv
    have heR : 16 * r = mrtVKRadius (2 * t) := by dsimp [r]; ring
    nlinarith
  have hraw2 := hraw (χ ^ 2) (2 * v) (2 * t) ht2 hrR2 hshift2 le_rfl
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hw : 1 ≤ mrtVKWeight q (2 * t) := mrt_VKWeight_ge_one hH
  have hbudget := mrt_moving_growth_budget hq hH hC
  have hrinv : r⁻¹ = 16 * H ^ (2 / 3 : ℝ) := by
    change (mrtVKRadius (2 * t) / 16)⁻¹ = _
    rw [inv_div, div_eq_mul_inv, mrtVKRadius, Real.rpow_neg hH0.le, inv_inv]
  have hprod : A * (1 / r) ≤
      Real.exp ((C + 4 + Real.log 16) * mrtVKWeight q (2 * t)) := by
    rw [one_div, hrinv]
    calc
      _ = 16 * ((q : ℝ) * ((q : ℝ) ^ 2 + H ^ C) * H ^ (2 / 3 : ℝ)) := by dsimp [A]; ring
      _ ≤ 16 * Real.exp ((C + 4) * mrtVKWeight q (2 * t)) := by
        exact mul_le_mul_of_nonneg_left hbudget (by norm_num)
      _ = Real.exp (Real.log 16 + (C + 4) * mrtVKWeight q (2 * t)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 16)]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hl16 (sub_nonneg.mpr hw)])
  constructor
  · exact mrt_moving_LFunction_growth χ (by dsimp [A]; positivity) hraw1
      (hi r hrp (hr.trans (min_le_left _ _)) q χ v) hprod
  · exact mrt_moving_LFunction_growth (χ ^ 2) (by dsimp [A]; positivity) hraw2
      (hi r hrp (hr.trans (min_le_left _ _)) q (χ ^ 2) (2 * v)) hprod
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Finset
open scoped BigOperators Classical
variable {q : ℕ} [NeZero q]
noncomputable def mrtMovingRealPoint (r σ : ℝ) : ℂ :=
  (((σ - 1 - 2 * r) / (3 * r) : ℝ) : ℂ)
lemma mrt_moving_real_point {r : ℝ} (hr : 0 < r) (t σ : ℝ) :
    mrtMovingPoint r t (mrtMovingRealPoint r σ) = (σ : ℂ) + Complex.I * (t : ℂ) := by
  unfold mrtMovingPoint mrtMovingRealPoint
  push_cast
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp [hrC]
  ring
lemma mrt_moving_real_point_norm {r σ : ℝ} (hr : 0 < r)
    (hσ : 1 - r / 4 ≤ σ) (hσ2 : σ ≤ 1 + r) :
    ‖mrtMovingRealPoint r σ‖ ≤ 3 / 4 := by
  rw [mrtMovingRealPoint, Complex.norm_real, Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < 3 * r)).mpr
    nlinarith
  · apply (div_le_iff₀ (by positivity : 0 < 3 * r)).mpr
    nlinarith
lemma mrt_moving_zero_physical (χ : DirichletCharacter ℂ q)
    {r t : ℝ} (hr : 0 < r) {ρ : ℂ}
    (hρ : ρ ∈ mrtDiskZeros (mrtMovingLFunction χ r t)) :
    DirichletCharacter.LFunction χ (mrtMovingPoint r t ρ) = 0 := by
  exact (div_eq_zero_iff.mp hρ.2).resolve_right (mrt_moving_point_center_ne_zero χ hr t)
lemma mrt_moving_zero_re (χ : DirichletCharacter ℂ q)
    {r t : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) {ρ : ℂ}
    (hρ : ρ ∈ mrtDiskZeros (mrtMovingLFunction χ r t)) : ρ.re < -(2 / 3 : ℝ) := by
  have hρn : ‖ρ‖ ≤ 7 / 8 := by simpa using hρ.1
  have hn := mrt_moving_point_ne_one hr ht (hρn.trans (by norm_num))
  have hzero := mrt_moving_zero_physical χ hr hρ
  by_contra! hh
  have hσ : 1 ≤ (mrtMovingPoint r t ρ).re := by
    simp only [mrtMovingPoint, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
    nlinarith
  exact χ.LFunction_ne_zero_of_one_le_re (Or.inr hn) hσ hzero
lemma mrt_moving_zero_term_nonneg (χ : DirichletCharacter ℂ q)
    {r t σ : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) (hσ : 1 < σ)
    {ρ : ℂ} (hρ : ρ ∈ mrtDiskZeros (mrtMovingLFunction χ r t)) :
    0 ≤ (((analyticOrderAt (mrtMovingLFunction χ r t) ρ).toNat : ℂ) /
      (mrtMovingRealPoint r σ - ρ)).re := by
  have hh := mrt_moving_zero_re χ hr ht hρ
  have hd : 0 ≤ (mrtMovingRealPoint r σ - ρ).re := by
    simp only [Complex.sub_re, mrtMovingRealPoint, Complex.ofReal_re]
    have hfrac : -(2 / 3 : ℝ) ≤ (σ - 1 - 2 * r) / (3 * r) := by
      apply (le_div_iff₀ (by positivity : 0 < 3 * r)).mpr
      nlinarith
    linarith
  rw [Complex.div_re]
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hd) (Complex.normSq_nonneg _)
theorem mrt_moving_neg_logderiv (χ : DirichletCharacter ℂ q)
    {r t B σ : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) (hB : 0 < B)
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
      ‖mrtMovingLFunction χ r t z‖ ≤ Real.exp B)
    (hσ : 1 < σ) (hσ2 : σ ≤ 1 + r) :
    (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
        mrtCharacterLogDerivativeConstant * B / (3 * r) := by
  let f := mrtMovingLFunction χ r t
  have hf := mrt_moving_LFunction_analytic χ hr ht
  have h0 := mrt_moving_LFunction_zero χ hr t
  have hz := mrt_moving_real_point_norm hr (by linarith) hσ2
  have hn : DirichletCharacter.LFunction χ (mrtMovingPoint r t (mrtMovingRealPoint r σ)) ≠ 0 := by
    rw [mrt_moving_real_point hr]
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
      intro he; have hre := congrArg Complex.re he; simp at hre; linarith)) (by simpa using hσ.le)
  have hfn : f (mrtMovingRealPoint r σ) ≠ 0 :=
    div_ne_zero hn (mrt_moving_point_center_ne_zero χ hr t)
  have he := mrt_disk_logderiv f hf h0 hB hg hz hfn
  have hlow := (abs_le.mp ((Complex.abs_re_le_norm _).trans he)).1
  have hs : 0 ≤ ∑ ρ ∈ (mrtDiskZeros_finite f hf h0).toFinset,
      (((analyticOrderAt f ρ).toNat : ℂ) / (mrtMovingRealPoint r σ - ρ)).re := by
    apply sum_nonneg
    intro ρ hρ
    exact mrt_moving_zero_term_nonneg χ hr ht hσ
      ((mrtDiskZeros_finite f hf h0).mem_toFinset.mp hρ)
  rw [Complex.sub_re, Complex.re_sum] at hlow
  rw [mrt_moving_logderiv_eq χ hr ht (hz.trans (by norm_num)) hn,
    mrt_moving_real_point hr] at hlow
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hlow
  simp only [neg_div, Complex.neg_re]
  apply (le_div_iff₀ (by positivity : 0 < 3 * r)).mpr
  nlinarith only [hlow, hs]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Finset
open scoped BigOperators Classical
lemma mrt_disk_zero_multiplicity (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) {ρ : ℂ} (hρ : ρ ∈ mrtDiskZeros f) :
    1 ≤ (analyticOrderAt f ρ).toNat := by
  have hfinite := Erdos970.lem_m_rho_is_nat (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) f hf (by rw [h0]; exact one_ne_zero)
    (by norm_num) ρ hρ
  have hpos := Erdos970.lem_m_rho_ge_1 (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) f hf (by rw [h0]; exact one_ne_zero)
    (by norm_num) ρ hρ
  simpa using ENat.toNat_le_toNat hpos hfinite
variable {q : ℕ} [NeZero q]
lemma mrt_moving_real_zero_mem (χ : DirichletCharacter ℂ q)
    {r t β : ℝ} (hr : 0 < r) (hβ : 1 - r / 4 ≤ β) (hβ1 : β ≤ 1)
    (hz : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    mrtMovingRealPoint r β ∈ mrtDiskZeros (mrtMovingLFunction χ r t) := by
  refine ⟨?_, ?_⟩
  · have hn := mrt_moving_real_point_norm hr hβ (show β ≤ 1 + r by linarith)
    simpa using hn.trans (by norm_num : (3 / 4 : ℝ) ≤ 7 / 8)
  · change DirichletCharacter.LFunction χ
      (mrtMovingPoint r t (mrtMovingRealPoint r β)) / _ = 0
    rw [mrt_moving_real_point hr, hz, zero_div]
lemma mrt_moving_selected_zero_sum (χ : DirichletCharacter ℂ q)
    {r t σ β : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) (hσ : 1 < σ)
    (hβ : 1 - r / 4 ≤ β) (hβ1 : β ≤ 1)
    (hz : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    (3 * r) / (σ - β) ≤
      ∑ ρ ∈ (mrtDiskZeros_finite (mrtMovingLFunction χ r t)
        (mrt_moving_LFunction_analytic χ hr ht) (mrt_moving_LFunction_zero χ hr t)).toFinset,
        (((analyticOrderAt (mrtMovingLFunction χ r t) ρ).toNat : ℂ) /
          (mrtMovingRealPoint r σ - ρ)).re := by
  let f := mrtMovingLFunction χ r t
  have hf := mrt_moving_LFunction_analytic χ hr ht
  have h0 := mrt_moving_LFunction_zero χ hr t
  let w := mrtMovingRealPoint r β
  have hw : w ∈ mrtDiskZeros f := mrt_moving_real_zero_mem χ hr hβ hβ1 hz
  have hm := mrt_disk_zero_multiplicity f hf h0 hw
  have hd : 0 < σ - β := by linarith
  have h3 : 0 < 3 * r := by positivity
  have hdiff : mrtMovingRealPoint r σ - w = (((σ - β) / (3 * r) : ℝ) : ℂ) := by
    dsimp [w, mrtMovingRealPoint]
    push_cast
    ring
  have hterm : (3 * r) / (σ - β) ≤
      (((analyticOrderAt f w).toNat : ℂ) / (mrtMovingRealPoint r σ - w)).re := by
    rw [hdiff]
    change (3 * r) / (σ - β) ≤
      ((((analyticOrderAt f w).toNat : ℝ) : ℂ) / (((σ - β) / (3 * r) : ℝ) : ℂ)).re
    rw [← Complex.ofReal_div, Complex.ofReal_re]
    calc
      _ = 1 / ((σ - β) / (3 * r)) := by field_simp [hr.ne', hd.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hm) (div_pos hd h3).le
  exact hterm.trans (single_le_sum
    (fun ρ hρ => mrt_moving_zero_term_nonneg χ hr ht hσ
      ((mrtDiskZeros_finite f hf h0).mem_toFinset.mp hρ))
    ((mrtDiskZeros_finite f hf h0).mem_toFinset.mpr hw))
theorem mrt_moving_neg_logderiv_of_zero (χ : DirichletCharacter ℂ q)
    {r t B σ β : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) (hB : 0 < B)
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
      ‖mrtMovingLFunction χ r t z‖ ≤ Real.exp B)
    (hσ : 1 < σ) (hσ2 : σ ≤ 1 + r)
    (hβ : 1 - r / 4 ≤ β) (hβ1 : β ≤ 1)
    (hz : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
        mrtCharacterLogDerivativeConstant * B / (3 * r) - 1 / (σ - β) := by
  let f := mrtMovingLFunction χ r t
  have hf := mrt_moving_LFunction_analytic χ hr ht
  have h0 := mrt_moving_LFunction_zero χ hr t
  have hzn := mrt_moving_real_point_norm hr (by linarith) hσ2
  have hn : DirichletCharacter.LFunction χ (mrtMovingPoint r t (mrtMovingRealPoint r σ)) ≠ 0 := by
    rw [mrt_moving_real_point hr]
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
      intro he; have hre := congrArg Complex.re he; simp at hre; linarith)) (by simpa using hσ.le)
  have hfn : f (mrtMovingRealPoint r σ) ≠ 0 :=
    div_ne_zero hn (mrt_moving_point_center_ne_zero χ hr t)
  have he := mrt_disk_logderiv f hf h0 hB hg hzn hfn
  have hlow := (abs_le.mp ((Complex.abs_re_le_norm _).trans he)).1
  have hs := mrt_moving_selected_zero_sum χ hr ht hσ hβ hβ1 hz
  rw [Complex.sub_re, Complex.re_sum] at hlow
  rw [mrt_moving_logderiv_eq χ hr ht (hzn.trans (by norm_num)) hn,
    mrt_moving_real_point hr] at hlow
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hlow
  simp only [neg_div, Complex.neg_re]
  have h3 : 0 < 3 * r := by positivity
  have hdist : σ - β ≠ 0 := ne_of_gt (by linarith)
  have heq : mrtCharacterLogDerivativeConstant * B / (3 * r) - 1 / (σ - β) =
      (mrtCharacterLogDerivativeConstant * B - (3 * r) / (σ - β)) / (3 * r) := by
    field_simp [hr.ne', hdist]
  rw [heq]
  apply (le_div_iff₀ h3).mpr
  nlinarith only [hlow, hs]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex ArithmeticFunction
open scoped BigOperators Classical
variable {q : ℕ}
noncomputable def mrtCharacterMangoldtTwist (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)
lemma mrtCharacter_three_four_one_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  have hn : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have := sq_le_sq₀ (norm_nonneg z) zero_le_one |>.mpr hz
    simpa only [Complex.sq_norm, Complex.normSq_apply, ← sq, one_pow] using this
  have hs := sq_nonneg (z.re + 1)
  simp only [pow_two, Complex.mul_re]
  nlinarith
lemma mrtCharacter_phase_norm (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    ‖(n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  simp
lemma mrtCharacter_twisted_phase_norm (χ : DirichletCharacter ℂ q)
    (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    ‖χ (n : ZMod q) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤ 1 := by
  rw [norm_mul, mrtCharacter_phase_norm n hn t, mul_one]
  exact χ.norm_le_one _
lemma mrtCharacter_real_mangoldt_term (σ : ℝ) (n : ℕ) (hn : n ≠ 0) :
    LSeries.term (fun m => (vonMangoldt m : ℂ)) (σ : ℂ) n =
      ((vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
    ← Complex.ofReal_neg, ← Complex.ofReal_natCast,
    ← Complex.ofReal_cpow n.cast_nonneg, Complex.ofReal_mul]
lemma mrtCharacter_twisted_mangoldt_term (χ : DirichletCharacter ℂ q)
    (σ t : ℝ) (n : ℕ) (hn : n ≠ 0) :
    LSeries.term (mrtCharacterMangoldtTwist χ) ((σ : ℂ) + Complex.I * (t : ℂ)) n =
      ((vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
        (χ (n : ZMod q) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, neg_add,
    Complex.cpow_add _ _ (by exact_mod_cast hn)]
  rw [← Complex.ofReal_neg, ← Complex.ofReal_natCast,
    ← Complex.ofReal_cpow n.cast_nonneg]
  simp only [mrtCharacterMangoldtTwist, Complex.ofReal_mul]
  ring
lemma mrtCharacter_double_phase (χ : DirichletCharacter ℂ q) (n : ℕ) (t : ℝ) :
    (χ ^ 2) (n : ZMod q) * (n : ℂ) ^ (-(Complex.I * ((2 * t : ℝ) : ℂ))) =
      (χ (n : ZMod q) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ 2 := by
  rw [χ.pow_apply' (by decide : 2 ≠ 0)]
  rw [show -(Complex.I * ((2 * t : ℝ) : ℂ)) =
      (2 : ℕ) * (-(Complex.I * (t : ℂ))) by push_cast; ring,
    Complex.cpow_nat_mul, mul_pow]
lemma mrtCharacter_mangoldt_term_positivity (χ : DirichletCharacter ℂ q)
    (σ t : ℝ) (n : ℕ) :
    0 ≤ 3 * (LSeries.term (fun m => (vonMangoldt m : ℂ)) (σ : ℂ) n).re +
      4 * (LSeries.term (mrtCharacterMangoldtTwist χ)
        ((σ : ℂ) + Complex.I * (t : ℂ)) n).re +
      (LSeries.term (mrtCharacterMangoldtTwist (χ ^ 2))
        ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero, Complex.zero_re, mul_zero, add_zero, le_refl]
  rw [mrtCharacter_real_mangoldt_term σ n hn,
    mrtCharacter_twisted_mangoldt_term χ σ t n hn,
    mrtCharacter_twisted_mangoldt_term (χ ^ 2) σ (2 * t) n hn,
    mrtCharacter_double_phase]
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hpoly := mrtCharacter_three_four_one_nonneg (mrtCharacter_twisted_phase_norm χ n hn t)
  simp only [Complex.mul_re] at hpoly
  have ha : 0 ≤ vonMangoldt n * (n : ℝ) ^ (-σ) :=
    mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg n.cast_nonneg _)
  nlinarith [mul_nonneg ha hpoly]
theorem mrtCharacter_mangoldt_series_positivity (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (LSeries (fun m => (vonMangoldt m : ℂ)) (σ : ℂ)).re +
      4 * (LSeries (mrtCharacterMangoldtTwist χ) ((σ : ℂ) + Complex.I * (t : ℂ))).re +
      (LSeries (mrtCharacterMangoldtTwist (χ ^ 2))
        ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ))).re := by
  have hs0 : 1 < (σ : ℂ).re := hσ
  have hs1 : 1 < ((σ : ℂ) + Complex.I * (t : ℂ)).re := by simpa using hσ
  have hs2 : 1 < ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)).re := by simpa using hσ
  have h0 := Complex.hasSum_re (LSeriesSummable_vonMangoldt hs0).LSeriesHasSum
  have h1 := Complex.hasSum_re (χ.LSeriesSummable_twist_vonMangoldt hs1).LSeriesHasSum
  have h2 := Complex.hasSum_re ((χ ^ 2).LSeriesSummable_twist_vonMangoldt hs2).LSeriesHasSum
  exact (((h0.mul_left 3).add (h1.mul_left 4)).add h2).nonneg
    (mrtCharacter_mangoldt_term_positivity χ σ t)
lemma mrtCharacter_twisted_series_logderiv [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (mrtCharacterMangoldtTwist χ) s =
      -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s := by
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact χ.LSeries_twist_vonMangoldt_eq hs
theorem mrtCharacter_logderiv_positivity [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
      4 * (-deriv (DirichletCharacter.LFunction χ)
        ((σ : ℂ) + Complex.I * (t : ℂ)) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re +
      (-deriv (DirichletCharacter.LFunction (χ ^ 2))
        ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) /
        DirichletCharacter.LFunction (χ ^ 2)
          ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ))).re := by
  have h := mrtCharacter_mangoldt_series_positivity χ hσ t
  rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσ,
    mrtCharacter_twisted_series_logderiv χ (by simpa using hσ),
    mrtCharacter_twisted_series_logderiv (χ ^ 2) (by simpa using hσ)] at h
  exact h
end TwoPointCorrelations
end OAI
namespace Erdos970
open scoped BigOperators Topology
open Real _root_.Set Filter Topology MeasureTheory
open scoped BigOperators Topology
open Metric _root_.Set Filter Asymptotics BigOperators
noncomputable def logDerivZeta (s : ℂ) : ℂ := deriv riemannZeta s / riemannZeta s
end Erdos970
namespace Erdos970
open _root_.Complex Topology Filter Interval _root_.Set Asymptotics
lemma Z0bound_aux :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) (fun (delta : ℝ) => -((deriv riemannZeta) / riemannZeta) ((1 : ℂ) + delta) - (1 / (delta : ℂ))) (fun _ => (1 : ℂ)) := by
  let F := fun s : ℂ => -((deriv riemannZeta) / riemannZeta) s - (s - 1)⁻¹
  have h_F_bigO : F =O[𝓝[≠] 1] (1 : ℂ → ℂ) := by
    have h_fun_eq : F = (-(deriv riemannZeta) / riemannZeta - fun z ↦ (z - 1)⁻¹) := by
      ext s
      simp only [F, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, neg_div]
    rw [h_fun_eq]
    exact riemannZetaLogDerivResidueBigO
  let u := fun (delta : ℝ) => (1 : ℂ) + delta
  have h_tendsto : Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (𝓝[≠] 1) := by
    apply tendsto_inf.mpr
    constructor
    ·                                     
      have h_cont : Continuous u := continuous_const.add continuous_ofReal
      have h_tendsto_nhds : Tendsto u (𝓝 0) (𝓝 (u 0)) := h_cont.continuousAt.tendsto
      simp only [u, Complex.ofReal_zero, add_zero] at h_tendsto_nhds
      exact h_tendsto_nhds.mono_left nhdsWithin_le_nhds
    ·                                                  
      simp
      filter_upwards [self_mem_nhdsWithin] with delta h_delta_pos
      simp only [u]
      refine add_ne_left.mpr ?_
      rw [Complex.ofReal_ne_zero]
      exact ne_of_gt h_delta_pos
  have h_comp := h_F_bigO.comp_tendsto h_tendsto
  convert! h_comp using 1
  ext delta
  simp only [F, u, Function.comp_apply, Pi.div_apply]
  rw [inv_eq_one_div]
  aesop
  all_goals rfl
lemma Z0bound :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) (fun (delta : ℝ) => -logDerivZeta ((1 : ℂ) + delta) - (1 / (delta : ℂ))) (fun _ => (1 : ℂ)) := Z0bound_aux
end Erdos970
namespace Erdos970
lemma Z0boundRe :
Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) (fun (delta : ℝ) => (- (logDerivZeta ((1 : ℂ) + delta))).re - (1 / delta)) (fun _ => (1 : ℝ)) := by
  have h := Z0bound
  have h_eq : (fun (delta : ℝ) => (- (logDerivZeta ((1 : ℂ) + delta))).re - (1 / delta)) =
              (fun (delta : ℝ) => (-logDerivZeta ((1 : ℂ) + delta) - (1 / (delta : ℂ))).re) := by
    ext delta
    rw [Complex.sub_re, Complex.neg_re]
    have : (1 / (delta : ℂ)).re = 1 / delta := by
      rw [Complex.div_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im]
      simp [Complex.normSq_ofReal]
    rw [this]
  rw [h_eq]
  rw [Asymptotics.isBigO_iff] at h ⊢
  obtain ⟨c, hc⟩ := h
  use c
  filter_upwards [hc] with delta h_delta
  have : ‖(1 : ℂ)‖ = (1 : ℝ) := by simp
  rw [this] at h_delta
  have : ‖(1 : ℝ)‖ = (1 : ℝ) := by simp
  rw [this]
  exact le_trans (Complex.abs_re_le_norm _) h_delta
lemma uniform_bound_Z0 : ∃ δ0 > 0, ∃ C0 ≥ 0, ∀ δ : ℝ, 0 < δ → δ < δ0 → (- (logDerivZeta ((1 : ℂ) + δ))).re ≤ 1 / δ + C0 := by
  let f : ℝ → ℝ := fun δ => (- (logDerivZeta ((1 : ℂ) + δ))).re - (1 / δ)
  have hO := Z0boundRe
  rcases (Asymptotics.isBigO_iff).1 hO with ⟨c, hc⟩
  have h1norm : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), ‖f δ‖ ≤ c := by
    have : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), ‖f δ‖ ≤ c * ‖(1 : ℝ)‖ := hc
    refine this.mono ?_
    intro δ hδ
    simpa using (by simpa using hδ)
  rcases (Filter.eventually_iff_exists_mem).1 h1norm with ⟨S, hS_in, hS_bound⟩
  rcases (mem_nhdsGT_iff_exists_Ioc_subset).1 hS_in with ⟨δ0, hδ0pos, hIoc_sub_S⟩
  refine ⟨δ0, hδ0pos, max c 0, le_max_right _ _, ?_⟩
  intro δ hδpos hδlt
  have hδ_in_S : δ ∈ S := hIoc_sub_S ⟨hδpos, le_of_lt hδlt⟩
  have hnorm_le_c : ‖f δ‖ ≤ c := hS_bound δ hδ_in_S
  have hnorm_le_C0 : ‖f δ‖ ≤ max c 0 := le_trans hnorm_le_c (le_max_left _ _)
  have h_upper : f δ ≤ max c 0 := by
    have : |f δ| ≤ max c 0 := by simpa [Real.norm_eq_abs] using hnorm_le_C0
    exact (abs_le.mp this).2
  have := (sub_le_iff_le_add).1 h_upper
  simpa [f, add_comm] using this
open _root_.Set Function Filter _root_.Complex _root_.Real
end Erdos970
namespace OAI
namespace TwoPointCorrelations
open Complex
open scoped Classical
lemma mrt_character_zero_free_arithmetic {D H delta eps : ℝ}
    (hD : 0 < D) (hH : 0 < H) (hd : delta = 1 / (10 * D * H))
    (he : 0 ≤ eps) (heu : eps ≤ delta / 4) :
    3 / delta + D * H - 4 / (delta + eps) < 0 := by
  have hdp : 0 < delta := by rw [hd]; positivity
  have hde : 0 < delta + eps := by linarith
  have hinv : 16 / (5 * delta) ≤ 4 / (delta + eps) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 5 * delta) hde).mpr
    nlinarith
  have heq : 3 / delta + D * H - 16 / (5 * delta) = -(D * H) := by
    rw [hd]
    field_simp [hD.ne', hH.ne']
    ring
  have hle : 3 / delta + D * H - 4 / (delta + eps) ≤
      3 / delta + D * H - 16 / (5 * delta) := by linarith
  rw [heq] at hle
  exact hle.trans_lt (neg_neg_of_pos (mul_pos hD hH))
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex
open scoped Classical
theorem mrt_moving_zero_free : ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q),
    ∀ (r t B β : ℝ), 0 < r → r ≤ r₀ → 3 * r < |t| → 1 ≤ B →
      (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
        ‖mrtMovingLFunction χ r t z‖ ≤ Real.exp B) →
      (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
        ‖mrtMovingLFunction (χ ^ 2) r (2 * t) z‖ ≤ Real.exp B) →
      1 - c * r / B ≤ β →
        DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
  obtain ⟨δ₀, hδ₀, Z, hZ, hzeta⟩ := Erdos970.uniform_bound_Z0
  let D := 3 * Z + (5 / 3 : ℝ) * mrtCharacterLogDerivativeConstant + 2
  have hC := mrtCharacterLogDerivativeConstant_pos
  have hD1 : 1 < D := by dsimp [D]; nlinarith
  have hD : 0 < D := zero_lt_one.trans hD1
  refine ⟨1 / (40 * D), min δ₀ 1, by positivity, lt_min hδ₀ zero_lt_one, ?_⟩
  intro q _ χ r t B β hr hrr ht hB hg hg2 hβ hz
  have hr1 : r ≤ 1 := hrr.trans (min_le_right _ _)
  have hrδ : r ≤ δ₀ := hrr.trans (min_le_left _ _)
  have hBp : 0 < B := zero_lt_one.trans_le hB
  let δ := r / (10 * D * B)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδr : δ ≤ r / 10 := by
    dsimp [δ]
    apply (div_le_div_iff₀ (by positivity : 0 < 10 * D * B) (by norm_num : (0 : ℝ) < 10)).mpr
    have hDB : 1 ≤ D * B := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hD1.le) (sub_nonneg.mpr hB)]
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hDB)]
  have hδsmall : δ < δ₀ := by linarith
  have hδ1 : δ < 1 := by linarith
  have ht2 : 3 * r < |2 * t| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg t]
  have hβ1 : β < 1 := by
    by_contra! h
    have hn : (β : ℂ) + Complex.I * (t : ℂ) ≠ 1 := by
      intro he
      have him := congrArg Complex.im he
      simp at him
      have htp : 0 < |t| := by linarith
      simp [him] at htp
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inr hn) (by simpa using h) hz
  let ε := 1 - β
  have hε : 0 ≤ ε := by dsimp [ε]; linarith
  have heq : (1 / (40 * D)) * r / B = δ / 4 := by dsimp [δ]; field_simp; ring
  rw [heq] at hβ
  have hεu : ε ≤ δ / 4 := by dsimp [ε]; linarith
  have hβr : 1 - r / 4 ≤ β := by linarith
  have hc := mrt_moving_neg_logderiv_of_zero χ hr ht hBp hg
    (σ := 1 + δ) (by linarith) (by linarith) hβr hβ1.le hz
  have hs := mrt_moving_neg_logderiv (χ ^ 2) hr ht2 hBp hg2
    (σ := 1 + δ) (by linarith) (by linarith)
  have hz0 := hzeta δ hδ hδsmall
  have hp := mrtCharacter_logderiv_positivity χ (σ := 1 + δ) (by linarith) t
  have hpoint : ((1 + δ : ℝ) : ℂ) = (1 : ℂ) + (δ : ℂ) := by push_cast; rfl
  simp only [Erdos970.logDerivZeta, ← neg_div] at hz0
  rw [← hpoint] at hz0
  have hdist : 1 + δ - β = δ + ε := by dsimp [ε]; ring
  rw [hdist] at hc
  have hBr : 1 ≤ B / r := (le_div_iff₀ hr).mpr (by linarith)
  have hcost : 3 * Z + 5 * (mrtCharacterLogDerivativeConstant * B / (3 * r)) ≤
      D * (B / r) := by
    have hZbr := mul_le_mul_of_nonneg_left hBr (show 0 ≤ 3 * Z by positivity)
    have hid : 5 * (mrtCharacterLogDerivativeConstant * B / (3 * r)) =
        ((5 / 3 : ℝ) * mrtCharacterLogDerivativeConstant) * (B / r) := by ring
    rw [hid]
    dsimp [D]
    nlinarith [div_nonneg hBp.le hr.le]
  have hpos : 0 ≤ 3 / δ + D * (B / r) - 4 / (δ + ε) := by
    have hm := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hz0 (by norm_num : (0 : ℝ) ≤ 3))
        (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 4))) hs
    have he : 3 * (1 / δ + Z) +
        4 * (mrtCharacterLogDerivativeConstant * B / (3 * r) - 1 / (δ + ε)) +
        mrtCharacterLogDerivativeConstant * B / (3 * r) =
        3 / δ + (3 * Z + 5 * (mrtCharacterLogDerivativeConstant * B / (3 * r))) -
          4 / (δ + ε) := by ring
    rw [he] at hm
    linarith only [hp.trans hm, hcost]
  have hδeq : δ = 1 / (10 * D * (B / r)) := by dsimp [δ]; field_simp
  exact (not_lt_of_ge hpos)
    (mrt_character_zero_free_arithmetic hD (div_pos hBp hr) hδeq hε hεu)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex
open scoped Classical
theorem mrt_moving_strip_logderiv : ∃ c K r₀ : ℝ, 0 < c ∧ 0 < K ∧ 0 < r₀ ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q),
    ∀ (r t B σ : ℝ), 0 < r → r ≤ r₀ → 6 * r < |t| → 1 ≤ B →
      (∀ v : ℝ, |v - t| ≤ 3 * r →
        (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
          ‖mrtMovingLFunction χ r v z‖ ≤ Real.exp B) ∧
        (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
          ‖mrtMovingLFunction (χ ^ 2) r (2 * v) z‖ ≤ Real.exp B)) →
      1 - c * r / B ≤ σ → σ ≤ 1 + r →
        DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ)) ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ K * B ^ 2 / r := by
  obtain ⟨c₀, r₀, hc₀, hr₀, hstrip⟩ := mrt_moving_zero_free
  let d := min c₀ (1 / 2)
  let P := 1 / Real.log ((15 / 16 : ℝ) / (7 / 8))
  let K := mrtCharacterLogDerivativeConstant / 3 + 2 * P / d
  have hd : 0 < d := lt_min hc₀ (by norm_num)
  have hdc : d ≤ c₀ := min_le_left _ _
  have hdhalf : d ≤ 1 / 2 := min_le_right _ _
  have hP : 0 < P := by dsimp [P]; exact one_div_pos.mpr (Real.log_pos (by norm_num))
  have hK : 0 < K := by
    dsimp [K]
    exact add_pos (div_pos mrtCharacterLogDerivativeConstant_pos (by norm_num)) (by positivity)
  refine ⟨d / 2, K, r₀, by positivity, hK, hr₀, ?_⟩
  intro q _ χ r t B σ hr hrr ht hB hg hσ hσ2
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have ht3 : 3 * r < |t| := by linarith
  have hlocal := hg t (by simpa using (show 0 ≤ 3 * r by positivity))
  have hdelt : (d / 2) * r / B = (d * r / B) / 2 := by ring
  have hdcost : d * r / B ≤ c₀ * r / B :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdc hr.le) hBp.le
  have hdz : 0 ≤ d * r / B := by positivity
  have hn : DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
    apply hstrip q χ r t B σ hr hrr ht3 hB hlocal.1 hlocal.2
    rw [hdelt] at hσ
    linarith
  have hrad : (d / 2) * r / B ≤ r / 4 := by
    have hnumer : (d / 2) * r ≤ r / 4 := by nlinarith
    exact (div_le_div_of_nonneg_right hnumer hBp.le).trans
      (div_le_self (by positivity) hB)
  have hz := mrt_moving_real_point_norm hr (by linarith) hσ2
  have hn' : DirichletCharacter.LFunction χ (mrtMovingPoint r t (mrtMovingRealPoint r σ)) ≠ 0 := by
    rwa [mrt_moving_real_point hr]
  have hsep : ∀ ρ ∈ mrtDiskZeros (mrtMovingLFunction χ r t),
      d / (6 * B) ≤ ‖mrtMovingRealPoint r σ - ρ‖ := by
    intro ρ hρ
    have hρn : ‖ρ‖ ≤ 7 / 8 := by simpa using hρ.1
    let v := (mrtMovingPoint r t ρ).im
    have hv : |v - t| ≤ 3 * r := by
      have hi := (Complex.abs_im_le_norm ρ).trans (hρn.trans (by norm_num : (7 / 8 : ℝ) ≤ 1))
      have he : v - t = 3 * r * ρ.im := by
        dsimp [v, mrtMovingPoint]
        simp only [Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, mul_zero, zero_add, add_zero]
        ring
      rw [he, abs_mul, abs_of_pos (by positivity : 0 < 3 * r)]
      nlinarith
    have hvt : 3 * r < |v| := by
      have hh := abs_add_le (t - v) v
      rw [sub_add_cancel, abs_sub_comm] at hh
      linarith
    have hβ : (mrtMovingPoint r t ρ).re < 1 - c₀ * r / B := by
      by_contra! hh
      have he : (((mrtMovingPoint r t ρ).re : ℝ) : ℂ) + Complex.I * (v : ℂ) =
          mrtMovingPoint r t ρ := by dsimp [v]; apply Complex.ext <;> simp
      apply hstrip q χ r v B (mrtMovingPoint r t ρ).re hr hrr hvt hB
        (hg v hv).1 (hg v hv).2 hh
      rw [he]
      exact mrt_moving_zero_physical χ hr hρ
    have hgap : (d * r / B) / 2 ≤ σ - (mrtMovingPoint r t ρ).re := by
      rw [hdelt] at hσ
      linarith
    have hre : (mrtMovingRealPoint r σ - ρ).re =
        (σ - (mrtMovingPoint r t ρ).re) / (3 * r) := by
      simp only [Complex.sub_re, mrtMovingRealPoint, Complex.ofReal_re, mrtMovingPoint,
        Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        zero_mul, mul_zero, sub_zero]
      field_simp
      ring
    calc
      _ = ((d * r / B) / 2) / (3 * r) := by field_simp; norm_num
      _ ≤ (σ - (mrtMovingPoint r t ρ).re) / (3 * r) :=
        div_le_div_of_nonneg_right hgap (by positivity)
      _ = (mrtMovingRealPoint r σ - ρ).re := hre.symm
      _ ≤ |(mrtMovingRealPoint r σ - ρ).re| := le_abs_self _
      _ ≤ _ := Complex.abs_re_le_norm _
  have hh := mrt_moving_logderiv_norm χ hr ht3 hBp hlocal.1 hz hn'
    (show 0 < d / (6 * B) by positivity) hsep
  rw [mrt_moving_real_point hr] at hh
  refine ⟨hn, hh.trans ?_⟩
  change ((mrtCharacterLogDerivativeConstant + P / (d / (6 * B))) * B) / (3 * r) ≤ _
  have hmul : mrtCharacterLogDerivativeConstant * B ≤ mrtCharacterLogDerivativeConstant * B ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith : B ≤ B ^ 2) mrtCharacterLogDerivativeConstant_pos.le
  have heq : P / (d / (6 * B)) = 6 * P * B / d := by field_simp
  rw [heq]
  have halg : (mrtCharacterLogDerivativeConstant + 6 * P * B / d) * B / (3 * r) =
      (mrtCharacterLogDerivativeConstant * B / 3 + (2 * P / d) * B ^ 2) / r := by ring
  rw [halg]
  apply div_le_div_of_nonneg_right _ hr.le
  dsimp [K]
  nlinarith only [hmul]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Filter
open scoped Classical Topology
theorem MRTWeakHurwitzGrowthInput.strip_logderiv (h : MRTWeakHurwitzGrowthInput) :
    ∃ c C T : ℝ, 0 < c ∧ 0 < C ∧ 0 < T ∧ ∀ (q : ℕ) [NeZero q],
      ∀ (χ : DirichletCharacter ℂ q) (t σ : ℝ), T ≤ |t| →
      1 - c * mrtVKRadius (2 * t) / mrtVKWeight q (2 * t) ≤ σ →
      σ ≤ 1 + mrtVKRadius (2 * t) / 16 →
        DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ)) ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤
            C * (mrtVKWeight q (2 * t)) ^ 2 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) := by
  obtain ⟨D, T, r₁, hD, hT, hr₁, _, hg⟩ := h.local_disks
  obtain ⟨c, K, r₂, hc, hK, hr₂, hb⟩ := mrt_moving_strip_logderiv
  have hrzero : Tendsto (fun x : ℝ => x ^ (-(2 / 3 : ℝ)) / 16) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).div_const 16
  have hrsmall := hrzero.eventually (gt_mem_nhds (lt_min hr₁ hr₂))
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.mp hrsmall
  let T₀ := max T (max 7 (Real.exp (max H₀ 1)))
  have hT₀ : 0 < T₀ := hT.trans_le (le_max_left _ _)
  refine ⟨c / (16 * D), 16 * K * D ^ 2, T₀, by positivity, by positivity, hT₀, ?_⟩
  intro q _ χ t σ ht hσ hσr
  have htT : T ≤ |t| := (le_max_left _ _).trans ht
  have ht7 : 7 ≤ |t| := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have htE : Real.exp (max H₀ 1) ≤ |t| :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have hHmax : max H₀ 1 ≤ mrtVKLog (2 * t) := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < |2 * t| + 3)).mpr
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hH : 1 ≤ mrtVKLog (2 * t) := (le_max_right _ _).trans hHmax
  have hsmall := hH₀ _ ((le_max_left _ _).trans hHmax)
  have hr1 : mrtVKRadius (2 * t) / 16 ≤ r₁ := (le_of_lt hsmall).trans (min_le_left _ _)
  have hr2 : mrtVKRadius (2 * t) / 16 ≤ r₂ := (le_of_lt hsmall).trans (min_le_right _ _)
  let r := mrtVKRadius (2 * t) / 16
  have hH0 : 0 < mrtVKLog (2 * t) := mrt_VKLog_pos (2 * t)
  have hr : 0 < r := div_pos (Real.rpow_pos_of_pos hH0 _) (by norm_num)
  have hrle : r ≤ 1 / 16 := by
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 16)
    exact Real.rpow_le_one_of_one_le_of_nonpos hH (by norm_num)
  have hheight : 6 * r < |t| := by linarith
  have hw : 1 ≤ mrtVKWeight q (2 * t) := mrt_VKWeight_ge_one hH
  have hbudget : 1 ≤ D * mrtVKWeight q (2 * t) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr hw)]
  have hgrowth := hg t htT hH hr1 q χ
  have hh := hb q χ r t (D * mrtVKWeight q (2 * t)) σ hr hr2 hheight hbudget
    hgrowth (by
      convert! hσ using 1
      dsimp [r]
      congr 1
      ring) hσr
  have hrinv : r⁻¹ = 16 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) := by
    dsimp [r]
    rw [inv_div, div_eq_mul_inv, mrtVKRadius, Real.rpow_neg hH0.le, inv_inv]
  refine ⟨hh.1, hh.2.trans ?_⟩
  apply le_of_eq
  rw [div_eq_mul_inv, hrinv]
  ring
end TwoPointCorrelations
end OAI

/- Siegel–Walfisz 部分从 openai/math，OAI.NumberTheory.PrimeGaps
(3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0) 改编。
沿用 open-math-agents 的 Erdos5.erdos_5.variants.hildebrand_maier.R1.H1.R1.H1.R1.H1
与 Erdos5.erdos_5.variants.banks_freiberg_maynard.R3.H1 中的移植。 -/
section
open ArithmeticFunction renaming vonMangoldt → 𝒜,moebius → 𝒞,zeta → 𝒲,vonMangoldt_nonneg → 𝒸,LSeriesSummable_mul → 𝓂,mul_apply → 𝓛,LSeries_mul' → 𝓧,pmul_apply → 𝓭,abs_moebius_le_one → 𝓱,vonMangoldt_sum → 𝓵,log → 𝓸,vonMangoldt_le_log → 𝔗,zeta_apply_ne → 𝔛,intCoe_apply → 𝔞,vonMangoldt_ne_zero_iff → 𝕹,vonMangoldt_mul_zeta → 𝕺,pmul_comm → 𝕻,one_apply → 𝕼,natCoe_apply → 𝕽,mul_zeta_apply → 𝕾,coe_mul_zeta_apply → 𝕿,coe_moebius_mul_coe_zeta → 𝖀,add_apply → 𝖁
open Complex renaming norm_real → 𝒴,re_le_norm → 𝓁,ofReal_re → 𝓃,norm_cpow_eq_rpow_re_of_pos → 𝓈,abs_im_le_norm → 𝓏,re → 𝓒,ofReal_im → 𝓘,ofReal_natCast → 𝓙,mul_im → 𝓪,sub_re → 𝓮,mul_re → 𝓯,ofReal_sub → 𝓲,ofReal_one → 𝓳,add_im → 𝓶,I_re → 𝓹,I_im → 𝓺,continuous_ofReal → 𝓽,add_re → 𝔄,real_smul → 𝔅,norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le → 𝔊,neg_re → 𝔒,norm_deriv_le_of_forall_mem_sphere_norm_le → 𝔓,continuous_re → 𝔤,ofReal_div → 𝔬,norm_le_abs_re_add_abs_im → 𝔮,cpow_one → 𝔱,cpow_add → 𝔲,one_im → 𝔾,normSq_eq_norm_sq → 𝕁,ext → 𝕏,ofReal_ofNat → 𝕓,norm_natCast → 𝕔,cpow_neg_one → 𝕕,ofReal_sum → 𝕞,ofReal_mul → 𝕟,norm_conj → 𝕣,mul_conj → 𝕪,one_re → 𝕶,sub_im → 𝖜,smul_im → 𝖝,re_add_im → 𝖞,reCLM → 𝖟,pos_iff → Ā,ofReal_pow → ā,ofReal_neg → Ă,ofReal_cpow → ă,ofReal_add → Ą,ofRealCLM → ą,norm_intCast → Ć,norm_exp_I_mul_ofReal_sub_one → ć,norm_exp → Ĉ,norm_I → ĉ,nonneg_iff → Ċ,ne_zero_of_re_pos → ċ,mul_cpow_ofReal_nonneg → Č,le_def → č,im → Ď,hasSum_taylorSeries_on_ball → ď,exp_two_pi_mul_I → Đ,exp_nat_mul → đ,exp_int_mul → Ē,exp_conj → ē,exp_add → Ĕ,exp → ĕ,differentiableOn_dslope → Ė,cpow_neg → ė,cpow_ne_zero_iff → Ę,continuousAt_ofReal_cpow_const → ę,conj_ofReal → Ě,conj_I → ě,abs_re_le_norm → Ĝ
open Finset renaming sum_congr → 𝒦,Icc → 𝒪,sum_le_sum → 𝒬,range → 𝒰,mem_Icc → 𝒳,Ioc → 𝒵,sum_le_sum_of_subset_of_nonneg → 𝒶,mem_filter → 𝒹,mul_sum → 𝒽,univ → 𝓀,mem_sigma → 𝓆,sum_add_distrib → 𝓊,sum_nonneg → 𝓐,mem_Ioc → 𝓑,mem_range → 𝓔,sum_mul → 𝓚,sum_filter → 𝓡,mem_Ico → 𝓰,sum_image → 𝓻,insert_Icc_add_one_left_eq_Icc → 𝓾,sum_comm → 𝔁,sum_eq_zero → 𝔂,mem_univ → 𝔏,sum_const → 𝔙,image_subset_iff → 𝔚,sum_sub_distrib → 𝔡,sum_div → 𝔧,filter_subset → 𝔨,Ico → 𝔭,sum_subset → 𝔰,sum_sigma → 𝔴,mem_image → 𝔵,mem_of_mem_erase → 𝕌,sum_range_succ → 𝕐,card_filter_le → 𝕒,sum_erase_add → 𝕘,disjoint_left → 𝕙,sum_product → 𝕡,mem_product → 𝕢,sum_sigma' → 𝕨,mem_insert → 𝕩,sum_union → 𝕯,mem_union → 𝕰,mem_erase → 𝕱,card_univ → 𝕲,sum_bij → 𝕸,sup_le → 𝖅,univ_eq_empty → ğ,sum_sq_le_sum_mul_sum_of_sq_le_mul → Ġ,sum_range_sub → ġ,sum_range_by_parts → Ģ,sum_mul_sq_le_sq_mul_sq → ģ,sum_ite_eq' → Ĥ,sum_filter_add_sum_filter_not → ĥ,sum_empty → Ħ,sum_cons → ħ,sum_apply → Ĩ,sum_Ioc_consecutive → ĩ,sum_Ico_consecutive → Ī,range_mono → ī,prod_nonneg → Ĭ,mem_insert_self → ĭ,mem_insert_of_mem → Į,le_sup → į,induction_on → İ,cons_induction → ı,card_range → Ĳ,card_le_card → ĳ,abs_sum_le_sum_abs → Ĵ,Icc_self → ĵ
open Fintype renaming card → 𝕆,sum_sigma → 𝕠,sum_of_injective → 𝖚,sum_bijective → 𝖛
open Function renaming update_of_ne → 𝓴,Injective → 𝕗,comp_def → 𝖙
open Int renaming cast_natCast → 𝔀,one_le_abs → 𝖍,cast_zero → 𝖏,cast_sub → 𝖓,cast_mul → 𝖔
open NNReal renaming coe_le_coe → 𝔈,mk → 𝖒,coe_nonneg → ĝ,coe_mk → Ğ
open Nat renaming cast_nonneg → 𝒯,mem_divisors → 𝒻,lt_floor_add_one → 𝓋,mem_divisorsAntidiagonal → 𝓓,Coprime → 𝓗,totient_pos → 𝓜,floor_le → 𝓩,pos_of_ne_zero → 𝓫,floor_natCast → 𝓷,zero_le → 𝓿,div_le_self → 𝔃,pos_of_dvd_of_pos → 𝔍,le_of_dvd → 𝔎,add_le_add_right → 𝔐,cast_one → 𝔖,div_mul_cancel → 𝔘,card_eq_fintype_card → 𝔜,le_floor_iff → 𝔣,one_le_iff_ne_zero → 𝔦,le_div_iff_mul_le → 𝔩,cast_zero → 𝔯,cast_mul → 𝔸,add_sub_of_le → 𝔹,le_ceil → 𝕀,floor_mono → 𝕄,range_succ_eq_Icc_zero → 𝕊,strong_induction_on → 𝕖,cast_pow → 𝕚,le_succ → 𝕤,div_pos → 𝕥,pow_le_pow_left → 𝕫,mul_div_cancel' → 𝕬,div_le_div_left → 𝕭,ceil_lt_add_one → 𝕮,log_mono_right → 𝕴,add_sub_cancel → 𝕵,dvd_prime_pow → 𝕷,cast_ne_zero → 𝖄,mul_le_mul → 𝖋,cast_ofNat → 𝖌,succ_pos → 𝖐,card_Icc → 𝖑,sub_lt → 𝖖,sub_le → 𝖗
open Rat renaming cast_natCast → 𝔢,cast_sum → 𝔶,cast_inv → 𝔷
open Real renaming log → 𝒢,sqrt → 𝒥,rpow_le_rpow_of_exponent_le → 𝒩,norm_eq_abs → 𝒱,rpow_add → 𝒷,sqrt_nonneg → 𝒾,rpow_nonneg → 𝒿,rpow_neg → 𝓅,rpow_pos_of_pos → 𝓉,sq_sqrt → 𝓌,one_le_rpow → 𝓍,rpow_one → 𝓎,mul_rpow → 𝓠,sqrt_le_sqrt → 𝓢,sqrt_eq_rpow → 𝓣,rpow_le_rpow → 𝓥,log_le_log → 𝓦,rpow_le_rpow_of_nonpos → 𝓨,rpow_mul_natCast → 𝓬,rpow_def_of_pos → 𝓼,rpow_natCast → 𝔉,log_nonneg → 𝔑,log_pos → 𝔔,exp → 𝔟,log_pow → 𝔥,pi_pos → 𝔪,sqrt_le_left → 𝔳,rpow_zero → 𝕂,log_le_sub_one_of_pos → 𝕃,sqrt_mul → 𝕍,rpow_mul → 𝕎,exp_le_exp → 𝖃,sqrt_pos → 𝖈,rpow_two → 𝖉,rpow_sub → 𝖊,sqrt_sq → 𝖎,tendsto_log_atTop → Ň,summable_nat_rpow → ň,rpow_neg_one → ŉ,rpow_le_one_of_one_le_of_nonpos → Ŋ,pi_gt_three → ŋ,one_rpow → Ō,natLog_le_logb → ō,mul_abs_le_abs_sin → Ŏ,logb → ŏ,log_zero → Ő,log_two_gt_d9 → ő,log_exp → Œ,inv_rpow → œ,fourier_iteratedDeriv → Ŕ,fourierInv_eq_fourier_neg → ŕ,fourierChar → Ŗ,exp_pos → ŗ,exp_log → Ř,exp_add → ř,div_rpow → Ś
open Set renaming uIcc_of_le → 𝔫,InjOn → 𝖂,mem_Ioc → 𝖕,uIcc → 𝖘
open ZMod renaming stdAddChar → 𝓇,isUnit_iff_coprime → 𝓖,stdAddChar_apply → 𝕛,natCast_zmod_val → 𝕝,stdAddChar_coe → 𝕧,inv_coe_unit → 𝕳,dft → 𝖇,val_zero → ķ,val_lt → ĸ,val_injective → Ĺ,unitOfCoprime → ĺ,toCircle → Ļ,natCast_self → ļ,natCast_eq_natCast_iff' → Ľ,finEquiv → ľ,dft_mul_const → Ŀ,dft_dft → ŀ,dft_comp_neg → Ł,dft_apply → ł,coe_unitOfCoprime → Ń,cast_natCast → ń,LSeriesSummable_of_one_lt_re → Ņ


/-! Bombieri–Vinogradov, step H1 of reduction Erdos5.erdos_5.variants.hildebrand_maier.R1.H1.R1.H1.R1.
Proof adapted from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6,
OAI.NumberTheory.PrimeGaps (Apache-2.0; theorem OAI.LargePrimeGaps.bombieriVinogradov via
Siegel–Walfisz). Declarations outside the kernel closure of that theorem were removed. -/

-- OrthantIntegrals
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def divisorMultiplicity (k n : ℕ) : ℕ := (𝒲 ^ k) n
theorem divisorMultiplicity_succ (k n : ℕ) :
    divisorMultiplicity (k+1) n = ∑ d ∈ n.divisors, divisorMultiplicity k d := by
  simp only [divisorMultiplicity, pow_succ, 𝕾 ]
theorem reciprocal_divisor_sum_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (Q : ℕ) :
    (∑ q ∈ 𝒪 1 Q, (∑ d ∈ q.divisors, f d) / (q : ℝ)) ≤
      (∑ d ∈ 𝒪 1 Q, f d / (d : ℝ)) * (harmonic Q : ℝ) := by
  classical
  let s := (𝒪 1 Q).sigma fun q => q.divisors
  let t := (𝒪 1 Q) ×ˢ (𝒪 1 Q)
  let e : (a : ℕ) × ℕ → ℕ × ℕ := fun x => (x.2, x.1/x.2)
  have he_mem : ∀ x ∈ s, e x ∈ t := by
    rintro ⟨q,d⟩ hx
    obtain ⟨hq, hd⟩ := 𝓆.mp hx
    obtain ⟨hq1,hqQ⟩ := 𝒳.mp hq
    obtain ⟨hdq,hq0⟩ := 𝒻.mp hd
    have hd0 : 0 < d := 𝔍 hdq hq1
    have hdle : d ≤ q := 𝔎 hq1 hdq
    have hdivpos : 0 < q/d := 𝕥 hdle hd0
    exact 𝕢.mpr ⟨𝒳.mpr ⟨hd0, hdle.trans hqQ⟩,
      𝒳.mpr ⟨hdivpos, (𝔃 q d).trans hqQ⟩⟩
  have he_inj : 𝖂 e s := by
    rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
    obtain ⟨hq,hd⟩ := 𝓆.mp hx
    obtain ⟨hq',hd'⟩ := 𝓆.mp hy
    have hed : d = d' := congrArg Prod.fst he
    have heq : q/d = q'/d' := congrArg Prod.snd he
    have hdq : d ∣ q := (𝒻.mp hd).1
    have hdq' : d' ∣ q' := (𝒻.mp hd').1
    have hqq : q = q' := by
      rw [← 𝔘 hdq, ← 𝔘 hdq', heq, hed]
    subst d'
    subst q'
    rfl
  have hsum : (∑ q ∈ 𝒪 1 Q, (∑ d ∈ q.divisors, f d) / (q : ℝ)) =
      ∑ x ∈ s, f (e x).1 / (e x).1 / (e x).2 := by
    dsimp only [s]
    rw [𝔴 ]
    apply 𝒦 rfl
    intro q hq
    rw [𝔧 ]
    apply 𝒦 rfl
    intro d hd
    have hdq := (𝒻.mp hd).1
    dsimp only [e]
    rw [div_div, ← 𝔸 , 𝕬 hdq]
  rw [hsum]
  calc
    _ = ∑ x ∈ s.image e, f x.1 / (x.1 : ℝ) / (x.2 : ℝ) := by
      rw [𝓻 he_inj]
    _ ≤ ∑ x ∈ t, f x.1 / (x.1 : ℝ) / (x.2 : ℝ) :=
      𝒶 (𝔚.mpr he_mem)
        (fun x _ _ => div_nonneg (div_nonneg (hf _) (𝒯 _)) (𝒯 _))
    _ = _ := by
      simp only [t, 𝕡 , div_eq_mul_inv, 𝓚 , 𝒽 ,
        harmonic_eq_sum_Icc, 𝔶 , 𝔷 , 𝔢 ]
      rw [𝔁 ]
theorem sum_divisorMultiplicity_reciprocal_le (k Q : ℕ) :
    (∑ q ∈ 𝒪 1 Q, (divisorMultiplicity k q : ℝ) / (q : ℝ)) ≤
      (harmonic Q : ℝ) ^ k := by
  induction k with
  | zero =>
    by_cases hQ : Q = 0
    · subst Q; simp
    · have hQ1 : 1 ≤ Q := 𝔦.mpr hQ
      simp [divisorMultiplicity, 𝕼 , ite_div, hQ1]
  | succ k ih =>
    have h := reciprocal_divisor_sum_le (fun n => (divisorMultiplicity k n : ℝ))
      (fun n => 𝒯 _) Q
    simp only [divisorMultiplicity_succ, Nat.cast_sum] at ⊢
    apply h.trans
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ih (by
      simp only [harmonic_eq_sum_Icc, 𝔶 , 𝔷 , 𝔢 ]
      exact 𝓐 fun _ _ => inv_nonneg.mpr (𝒯 _))
noncomputable def residueSlice (f : ℕ → ℝ) (L U q c : ℕ) : ℝ :=
  ∑ n ∈ (𝒵 L U).filter (fun n => n % q = c), f n
noncomputable def residuePrefix (f : ℕ → ℝ) (Y q c : ℕ) : ℝ :=
  residueSlice f 0 Y q c
end LargePrimeGaps
end OAI
-- MangoldtBounds
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def endpointError (x : ℝ) (q : ℕ) : NNReal :=
  (𝒰 q).sup fun c => if 𝓗 c q then
    𝖒 (|residuePrefix 𝒜 ⌊x⌋₊ q c - x/q.totient|)
      (abs_nonneg _) else 0
theorem endpointClassError_le (X : ℕ) {q c : ℕ} (hc : c < q) (hcop : 𝓗 c q) :
    |residuePrefix 𝒜 X q c - (X:ℝ)/q.totient| ≤
      (endpointError X q : ℝ) := by
  have h := į (f := fun c => if 𝓗 c q then
    𝖒 (|residuePrefix 𝒜 ⌊(X:ℝ)⌋₊ q c -
      (X:ℝ)/q.totient|) (abs_nonneg _) else 0) (𝓔.mpr hc)
  have hr := 𝔈.mpr h
  simpa only [if_pos hcop, Ğ , 𝓷 , endpointError] using hr
def BombieriVinogradov : Prop :=
  ∀ A : ℝ, 0 < A → ∃ b : ℝ, 0 < b ∧ ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
    ∀ x : ℝ, x₀ ≤ x →
      (∑ q ∈ 𝒪 1 ⌊x^(1/2:ℝ) * (𝒢 x)^(-b)⌋₊,
        (endpointError x q : ℝ)) ≤ M*x*(𝒢 x)^(-A)
theorem harmonic_le_twice_log {Q X : ℕ} (hQX : Q ≤ X) (hL : 1 ≤ 𝒢 (X:ℝ)) :
    (harmonic Q : ℝ) ≤ 2 * 𝒢 (X:ℝ) := by
  have hmono : (harmonic Q : ℝ) ≤ (harmonic X : ℝ) := by
    simp only [harmonic, 𝔶 , 𝔷 , 𝔢 ]
    exact 𝒶 (ī hQX) (by intros; positivity)
  have hh := harmonic_le_one_add_log X
  linarith
end LargePrimeGaps
end OAI
-- CharacterErrors
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
noncomputable def primeCharacterPrefix (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n∈𝒵 0 ⌊x⌋₊, χ (n:ZMod q)*(𝒜 n:ℂ)
noncomputable def primeCharacterError (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  primeCharacterPrefix x χ-if χ=1 then (x:ℂ) else 0
theorem character_prefix_orthogonality (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : 𝓗 c q) :
    ∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterPrefix x χ=
      (q.totient:ℂ)*(residuePrefix 𝒜 ⌊x⌋₊ q c:ℂ) := by
  classical
  have : NeZero q := ⟨ne_of_gt hq⟩
  have hu : IsUnit (c:ZMod q) := (𝓖 c q).mpr hcop
  have he (n : ℕ) : (c:ZMod q)=(n:ZMod q) ↔ n%q=c := by
    rw [Ľ ,Nat.mod_eq_of_lt hc]
    exact eq_comm
  unfold primeCharacterPrefix
  simp_rw [𝒽 ,←mul_assoc]
  rw [𝔁 ]
  simp_rw [←𝓚 ,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,he]
  simp only [residuePrefix,residueSlice,𝕞 ,𝓡 ,𝒽 ]
  apply 𝒦 rfl
  intro n _
  split_ifs <;> simp
theorem character_error_orthogonality (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : 𝓗 c q) :
    ∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterError x χ=
      (q.totient:ℂ)*((residuePrefix 𝒜 ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ) := by
  classical
  have : NeZero q := ⟨ne_of_gt hq⟩
  have hu : IsUnit (c:ZMod q) := (𝓖 c q).mpr hcop
  have huinv : IsUnit (c:ZMod q)⁻¹ := by
    obtain ⟨u,hu⟩ := hu
    rw [←hu,𝕳 ]
    exact (u⁻¹).isUnit
  have ht : (q.totient:ℂ)≠0 := by exact_mod_cast ne_of_gt (𝓜.mpr hq)
  simp only [primeCharacterError,mul_sub,𝔡 ]
  rw [character_prefix_orthogonality x hq hc hcop]
  simp only [mul_ite,mul_zero,Ĥ ,𝔏 ,↓reduceIte,MulChar.one_apply huinv,one_mul]
  push_cast
  field_simp
theorem endpointClassError_le_character_sum (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : 𝓗 c q) :
    |residuePrefix 𝒜 ⌊x⌋₊ q c-x/q.totient|≤
      (∑ χ : DirichletCharacter ℂ q, ‖primeCharacterError x χ‖)/(q.totient:ℝ) := by
  have hphi : (0:ℝ)<q.totient := by exact_mod_cast 𝓜.mpr hq
  apply (le_div_iff₀ hphi).mpr
  have hh := character_error_orthogonality x hq hc hcop
  calc
    _ = ‖(q.totient:ℂ)*((residuePrefix 𝒜 ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ)‖ := by
      rw [norm_mul,𝕔 ,𝒴 ,𝒱 ,mul_comm]
    _ = ‖∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterError x χ‖ := congrArg norm hh.symm
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖χ (c:ZMod q)⁻¹*primeCharacterError x χ‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply 𝒬 
      intro χ _
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
noncomputable def characterMeanError (x : ℝ) (q : ℕ) : ℝ :=
  (∑ χ : DirichletCharacter ℂ q, ‖primeCharacterError x χ‖)/(q.totient:ℝ)
theorem characterMeanError_nonneg (x : ℝ) (q : ℕ) : 0≤characterMeanError x q := by
  unfold characterMeanError
  positivity
theorem endpointError_le_characterMeanError (x : ℝ) {q : ℕ} (hq : 0<q) :
    (endpointError x q:ℝ)≤characterMeanError x q := by
  change (endpointError x q:ℝ)≤(⟨characterMeanError x q,characterMeanError_nonneg x q⟩:NNReal)
  apply 𝔈.mpr 
  apply 𝖅 
  intro c hc
  split_ifs with hcop
  · exact 𝔈.mp (endpointClassError_le_character_sum x hq (𝓔.mp hc) hcop)
  · exact bot_le
theorem vonMangoldt_noncoprime_sum_le (X : ℕ) {q : ℕ} (hq : 0<q) :
    (∑ n∈(𝒵 0 X).filter (fun n => ¬𝓗 n q),
      𝒜 n)≤(Nat.log 2 X:ℝ)*𝒢 q := by
  classical
  let S := (𝒵 0 X).filter (fun n => ¬𝓗 n q ∧ 𝒜 n≠0)
  have he : (∑ n∈(𝒵 0 X).filter (fun n => ¬𝓗 n q),
      𝒜 n)=∑ n∈S,𝒜 n := by
    simp only [S,𝓡 ]
    apply 𝒦 rfl
    intro n _
    by_cases hcop : 𝓗 n q <;> by_cases hn : 𝒜 n=0 <;> simp [hcop,hn]
  rw [he]
  have hsub : S⊆(q^(Nat.log 2 X)).divisors := by
    intro n hn
    obtain ⟨hnI,hnq,hnv⟩ := 𝒹.mp hn
    obtain ⟨p,k,hp,_hk,hpkn⟩ := 𝕹.mp hnv
    have hp' : p.Prime := Nat.prime_iff.mpr hp
    have hdp : p∣q := by
      by_contra hd
      have hc := (hp'.coprime_iff_not_dvd).mpr hd
      exact hnq (hpkn ▸ hc.pow_left k)
    have hkX : k≤Nat.log 2 X := by
      apply Nat.le_log_of_pow_le (by norm_num : 1<2)
      calc
        2^k≤p^k := 𝕫 hp'.two_le k
        _ = n := hpkn
        _ ≤ X := (𝓑.mp hnI).2
    apply 𝒻.mpr 
    refine ⟨?_,pow_ne_zero _ (ne_of_gt hq)⟩
    rw [←hpkn]
    exact (pow_dvd_pow_of_dvd hdp k).trans (pow_dvd_pow q hkX)
  calc
    _ ≤ ∑ n∈(q^(Nat.log 2 X)).divisors,𝒜 n :=
      𝒶 hsub (fun _ _ _ => 𝒸 )
    _ = 𝒢 ((q^(Nat.log 2 X):ℕ):ℝ) := 𝓵 
    _ = _ := by rw [𝕚 ,𝔥 ]
theorem primitiveCharacter_eq_one_iff {q : ℕ} (hq : 0<q) (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter=1 ↔ χ=1 := by
  have : NeZero q := ⟨ne_of_gt hq⟩
  constructor
  · intro h
    rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
  · rintro rfl
    exact DirichletCharacter.primitiveCharacter_one
theorem primeCharacterPrefix_primitive_difference (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterPrefix x χ-primeCharacterPrefix x χ.primitiveCharacter‖≤
      (Nat.log 2 ⌊x⌋₊:ℝ)*𝒢 q := by
  have hsame (n : ℕ) (hn : 𝓗 n q) :
      χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q) := by
    simpa only [𝔀 ] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
  have hzero (n : ℕ) (hn : ¬𝓗 n q) : χ (n:ZMod q)=0 :=
    χ.map_nonunit (fun h => hn ((𝓖 n q).mp h))
  calc
    _ = ‖∑ n∈𝒵 0 ⌊x⌋₊,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
        (𝒜 n:ℂ)‖ := by
      congr 1
      simp only [primeCharacterPrefix,sub_mul,𝔡 ]
    _ ≤ ∑ n∈𝒵 0 ⌊x⌋₊,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
        (𝒜 n:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n∈(𝒵 0 ⌊x⌋₊).filter (fun n => ¬𝓗 n q),𝒜 n := by
      rw [𝓡 ]
      apply 𝒬 
      intro n _
      by_cases hn : 𝓗 n q
      · simp [hn,hsame n hn]
      · simp only [if_pos hn,hzero n hn,zero_sub,norm_mul,norm_neg,𝒴 ,𝒱 ,
          abs_of_nonneg 𝒸 ]
        exact mul_le_of_le_one_left 𝒸 
          (χ.primitiveCharacter.norm_le_one _)
    _ ≤ _ := vonMangoldt_noncoprime_sum_le _ hq
theorem primeCharacterError_primitive_difference (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter‖≤
      (Nat.log 2 ⌊x⌋₊:ℝ)*𝒢 q := by
  have he : primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter=
      primeCharacterPrefix x χ-primeCharacterPrefix x χ.primitiveCharacter := by
    simp only [primeCharacterError,primitiveCharacter_eq_one_iff hq χ]
    ring
  rw [he]
  exact primeCharacterPrefix_primitive_difference x hq χ
theorem primeCharacterError_le_primitive (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterError x χ‖≤‖primeCharacterError x χ.primitiveCharacter‖+
      (Nat.log 2 ⌊x⌋₊:ℝ)*𝒢 q := by
  have hn := norm_add_le (primeCharacterError x χ.primitiveCharacter)
    (primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter)
  rw [add_sub_cancel] at hn
  exact hn.trans (add_le_add_right (primeCharacterError_primitive_difference x hq χ) _)
theorem characterMeanError_le_primitive_average (x : ℝ) {q : ℕ} (hq : 0<q) :
    characterMeanError x q≤
      (∑ χ : DirichletCharacter ℂ q,‖primeCharacterError x χ.primitiveCharacter‖)/(q.totient:ℝ)+
      (Nat.log 2 ⌊x⌋₊:ℝ)*𝒢 q := by
  have : NeZero q := ⟨ne_of_gt hq⟩
  have hphi : (0:ℝ)<q.totient := by exact_mod_cast 𝓜.mpr hq
  have hcard : 𝕆 (DirichletCharacter ℂ q)=q.totient := by
    simpa only [𝔜 ] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  unfold characterMeanError
  calc
    _ ≤ (∑ χ : DirichletCharacter ℂ q,(‖primeCharacterError x χ.primitiveCharacter‖+
        (Nat.log 2 ⌊x⌋₊:ℝ)*𝒢 q))/(q.totient:ℝ) :=
      div_le_div_of_nonneg_right (𝒬 (fun χ _ => primeCharacterError_le_primitive x hq χ)) hphi.le
    _ = _ := by
      rw [𝓊 ,𝔙 ,𝕲 ,hcard,nsmul_eq_mul,add_div]
      congr 1
      exact mul_div_cancel_left₀ _ hphi.ne'
noncomputable def primitiveErrorMass (x : ℝ) (d : ℕ) : ℝ :=
  ∑ χ∈(𝓀 : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
    ‖primeCharacterError x χ‖
theorem primitiveErrorMass_nonneg (x : ℝ) (d : ℕ) : 0≤primitiveErrorMass x d := by
  unfold primitiveErrorMass
  positivity
theorem induced_primitive_sum_le (x : ℝ) {q : ℕ} (hq : 0<q) :
    (∑ χ : DirichletCharacter ℂ q,‖primeCharacterError x χ.primitiveCharacter‖)≤
      ∑ d∈q.divisors,primitiveErrorMass x d := by
  classical
  let i : DirichletCharacter ℂ q → Sigma (DirichletCharacter ℂ) :=
    fun χ => ⟨χ.conductor,χ.primitiveCharacter⟩
  let lift : Sigma (DirichletCharacter ℂ) → DirichletCharacter ℂ q :=
    fun p => if h : p.1∣q then DirichletCharacter.changeLevel h p.2 else 1
  have hleft (χ : DirichletCharacter ℂ q) : lift (i χ)=χ := by
    dsimp [lift,i]
    rw [dif_pos χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter]
  have hi : 𝕗 i := by
    intro χ ψ h
    simpa only [hleft] using congrArg lift h
  let S := q.divisors.sigma (fun d =>
    (𝓀 : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive)
  have hsub : 𝓀.image i⊆S := by
    intro p hp
    obtain ⟨χ,_,rfl⟩ := 𝔵.mp hp
    exact 𝓆.mpr ⟨𝒻.mpr ⟨χ.conductor_dvd_level,ne_of_gt hq⟩,
      𝒹.mpr ⟨𝔏 _,χ.primitiveCharacter_isPrimitive⟩⟩
  calc
    _ = ∑ p∈𝓀.image i,‖primeCharacterError x p.2‖ := by
      rw [𝓻 (fun _ _ _ _ h => hi h)]
    _ ≤ ∑ p∈S,‖primeCharacterError x p.2‖ :=
      𝒶 hsub (fun _ _ _ => norm_nonneg _)
    _ = _ := by rw [𝔴 ]; rfl
theorem endpointError_le_primitive_conductors (x : ℝ) {q : ℕ} (hq : 0<q) :
    (endpointError x q:ℝ)≤(∑ d∈q.divisors,primitiveErrorMass x d)/(q.totient:ℝ)+
      (Nat.log 2 ⌊x⌋₊:ℝ)*𝒢 q := by
  apply (endpointError_le_characterMeanError x hq).trans
  apply (characterMeanError_le_primitive_average x hq).trans
  exact add_le_add_left (div_le_div_of_nonneg_right (induced_primitive_sum_le x hq) (𝒯 _)) _
theorem nat_le_card_divisors_mul_totient (q : ℕ) : q≤q.divisors.card*q.totient := by
  calc
    q = ∑ d∈q.divisors,d.totient := (Nat.sum_totient q).symm
    _ ≤ ∑ _d∈q.divisors,q.totient := by
      apply 𝒬 
      intro d hd
      exact 𝔎 (𝓜.mpr (𝓫 (𝒻.mp hd).2))
        (Nat.totient_dvd_of_dvd (𝒻.mp hd).1)
    _ = _ := by simp
theorem divisorMultiplicity_two (q : ℕ) : divisorMultiplicity 2 q=q.divisors.card := by
  rw [show 2=1+1 from rfl,divisorMultiplicity_succ]
  calc
    _ = ∑ _d∈q.divisors,1 := by
      apply 𝒦 rfl
      intro d hd
      simp [divisorMultiplicity,𝔛 
        (𝔍 (𝒻.mp hd).1 (𝓫 (𝒻.mp hd).2)).ne']
    _ = _ := by simp
theorem sum_totient_reciprocal_le (Q : ℕ) :
    (∑ q∈𝒪 1 Q,(1:ℝ)/(q.totient:ℝ))≤(harmonic Q:ℝ)^2 := by
  apply le_trans (𝒬 (g:=fun q => (divisorMultiplicity 2 q:ℝ)/(q:ℝ)) ?_)
    (sum_divisorMultiplicity_reciprocal_le 2 Q)
  intro q hq
  have hq0 : (0:ℝ)<q := by exact_mod_cast (𝒳.mp hq).1
  have hp : (0:ℝ)<q.totient := by exact_mod_cast 𝓜.mpr (𝒳.mp hq).1
  rw [divisorMultiplicity_two,div_le_div_iff₀ hp hq0,one_mul]
  exact_mod_cast nat_le_card_divisors_mul_totient q
theorem reciprocal_totient_divisor_sum_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (Q : ℕ) :
    (∑ q ∈ 𝒪 1 Q, (∑ d ∈ q.divisors, f d) / (q.totient : ℝ)) ≤
      (∑ d ∈ 𝒪 1 Q, f d / (d.totient : ℝ)) * (harmonic Q : ℝ)^2 := by
  classical
  let s := (𝒪 1 Q).sigma fun q => q.divisors
  let t := (𝒪 1 Q) ×ˢ (𝒪 1 Q)
  let e : (a : ℕ) × ℕ → ℕ × ℕ := fun x => (x.2, x.1/x.2)
  have he_mem : ∀ x ∈ s, e x ∈ t := by
    rintro ⟨q,d⟩ hx
    obtain ⟨hq, hd⟩ := 𝓆.mp hx
    obtain ⟨hq1,hqQ⟩ := 𝒳.mp hq
    obtain ⟨hdq,hq0⟩ := 𝒻.mp hd
    have hd0 : 0 < d := 𝔍 hdq hq1
    have hdle : d ≤ q := 𝔎 hq1 hdq
    have hdivpos : 0 < q/d := 𝕥 hdle hd0
    exact 𝕢.mpr ⟨𝒳.mpr ⟨hd0, hdle.trans hqQ⟩,
      𝒳.mpr ⟨hdivpos, (𝔃 q d).trans hqQ⟩⟩
  have he_inj : 𝖂 e s := by
    rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
    obtain ⟨hq,hd⟩ := 𝓆.mp hx
    obtain ⟨hq',hd'⟩ := 𝓆.mp hy
    have hed : d = d' := congrArg Prod.fst he
    have heq : q/d = q'/d' := congrArg Prod.snd he
    have hdq : d ∣ q := (𝒻.mp hd).1
    have hdq' : d' ∣ q' := (𝒻.mp hd').1
    have hqq : q = q' := by
      rw [← 𝔘 hdq, ← 𝔘 hdq', heq, hed]
    subst d'
    subst q'
    rfl
  have hsum : (∑ q ∈ 𝒪 1 Q, (∑ d ∈ q.divisors, f d) / (q.totient : ℝ)) ≤
      ∑ x ∈ s, f (e x).1 / (e x).1.totient / (e x).2.totient := by
    dsimp only [s]
    rw [𝔴 ]
    apply 𝒬 
    intro q hq
    rw [𝔧 ]
    apply 𝒬 
    intro d hd
    have hdq := (𝒻.mp hd).1
    have hq0 : 0<q := (𝒳.mp hq).1
    have hd0 : 0<d := 𝔍 hdq hq0
    have hk0 : 0<q/d := 𝕥 (𝔎 hq0 hdq) hd0
    have ht : (d.totient:ℝ)*(q/d).totient≤q.totient := by
      have hh := Nat.totient_super_multiplicative d (q/d)
      rw [𝕬 hdq] at hh
      exact_mod_cast hh
    dsimp only [e]
    rw [div_div]
    exact div_le_div_of_nonneg_left (hf d) (mul_pos
      (by exact_mod_cast 𝓜.mpr hd0) (by exact_mod_cast 𝓜.mpr hk0)) ht
  apply hsum.trans
  calc
    _ = ∑ x ∈ s.image e, f x.1 / (x.1.totient : ℝ) / (x.2.totient : ℝ) := by
      rw [𝓻 he_inj]
    _ ≤ ∑ x ∈ t, f x.1 / (x.1.totient : ℝ) / (x.2.totient : ℝ) :=
      𝒶 (𝔚.mpr he_mem)
        (fun x _ _ => div_nonneg (div_nonneg (hf _) (𝒯 _)) (𝒯 _))
    _ = (∑ d∈𝒪 1 Q,f d/(d.totient:ℝ))*(∑ k∈𝒪 1 Q,(1:ℝ)/k.totient) := by
      simp only [t,𝕡 ,div_eq_mul_inv,one_mul,𝓚 ,𝒽 ]
      rw [𝔁 ]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_totient_reciprocal_le Q)
      (𝓐 (fun _ _ => div_nonneg (hf _) (𝒯 _)))
theorem endpointErrors_le_primitive_weighted_sum (x : ℝ) (Q : ℕ) :
    (∑ q∈𝒪 1 Q,(endpointError x q:ℝ))≤
      (∑ d∈𝒪 1 Q,primitiveErrorMass x d/(d.totient:ℝ))*(harmonic Q:ℝ)^2+
      (Q:ℝ)*(Nat.log 2 ⌊x⌋₊:ℝ)*𝒢 Q := by
  calc
    _ ≤ ∑ q∈𝒪 1 Q,((∑ d∈q.divisors,primitiveErrorMass x d)/(q.totient:ℝ)+
        (Nat.log 2 ⌊x⌋₊:ℝ)*𝒢 q) :=
      𝒬 (fun q hq => endpointError_le_primitive_conductors x (𝒳.mp hq).1)
    _ = (∑ q∈𝒪 1 Q,(∑ d∈q.divisors,primitiveErrorMass x d)/(q.totient:ℝ))+
        ∑ q∈𝒪 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*𝒢 q := 𝓊 
    _ ≤ _ := by
      apply add_le_add (reciprocal_totient_divisor_sum_le _ (primitiveErrorMass_nonneg x) Q)
      calc
        _ ≤ ∑ _q∈𝒪 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*𝒢 Q := by
          apply 𝒬 
          intro q hq
          exact mul_le_mul_of_nonneg_left (𝓦 
            (by exact_mod_cast (𝒳.mp hq).1) (by exact_mod_cast (𝒳.mp hq).2))
            (𝒯 _)
        _ = _ := by simp [mul_assoc]
noncomputable def arithmeticCutoff (T : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n≤T then f n else 0,by simp⟩
@[simp] theorem arithmeticCutoff_apply (T n : ℕ) (f : ArithmeticFunction ℝ) :
    arithmeticCutoff T f n=if n≤T then f n else 0 := rfl
theorem vaughan_identity (U V : ℕ) :
    𝒜 =
      arithmeticCutoff U 𝒜 +
      arithmeticCutoff V (𝒞 :ArithmeticFunction ℝ)*𝓸 -
      arithmeticCutoff V (𝒞 :ArithmeticFunction ℝ)*
        arithmeticCutoff U 𝒜 *(𝒲 :ArithmeticFunction ℝ)+
      ((𝒞 :ArithmeticFunction ℝ)-arithmeticCutoff V 𝒞 )*
        (𝒜 -arithmeticCutoff U 𝒜 )*
        (𝒲 :ArithmeticFunction ℝ) := by
  rw [←𝕺 ]
  have hmu : (𝒞 :ArithmeticFunction ℝ)*𝒲 =1 :=
    𝖀 
  linear_combination
    (arithmeticCutoff U 𝒜 -𝒜 )*hmu
noncomputable def vaughanSecondCoefficient (U : ℕ) : ArithmeticFunction ℝ :=
  (𝒜 -arithmeticCutoff U 𝒜 )*
    (𝒲 :ArithmeticFunction ℝ)
theorem vaughanSecondCoefficient_eq (U n : ℕ) :
    vaughanSecondCoefficient U n=
      ∑ d∈n.divisors,if U<d then 𝒜 d else 0 := by
  rw [vaughanSecondCoefficient,𝕿 ]
  apply 𝒦 rfl
  intro d _
  change 𝒜 d-(if d≤U then 𝒜 d else 0)=_
  by_cases hd : d≤U
  · simp [hd,not_lt_of_ge hd]
  · simp [hd,lt_of_not_ge hd]
theorem vaughanSecondCoefficient_nonneg (U n : ℕ) :
    0≤vaughanSecondCoefficient U n := by
  rw [vaughanSecondCoefficient_eq]
  exact 𝓐 (fun _ _ => by split_ifs <;> positivity)
theorem vaughanSecondCoefficient_le_log (U n : ℕ) :
    vaughanSecondCoefficient U n≤𝒢 n := by
  rw [vaughanSecondCoefficient_eq,←𝓵 ]
  apply 𝒬 
  intro d _
  split_ifs
  · rfl
  · exact 𝒸 
theorem vaughanSecondCoefficient_zero_of_le {U n : ℕ} (hn : n≤U) :
    vaughanSecondCoefficient U n=0 := by
  rw [vaughanSecondCoefficient_eq]
  apply 𝔂 
  intro d hd
  have hdle := 𝔎 (𝓫 (𝒻.mp hd).2)
    (𝒻.mp hd).1
  exact if_neg (by omega)
end LargePrimeGaps
end OAI
-- AdditiveSieve
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
theorem symmetric_kernel_quadratic_le {ι : Type*} (s : Finset ι) (a : ι→ℝ)
    (w : ι→ι→ℝ) (hw : ∀ i∈s,∀ j∈s,0≤w i j)
    (hs : ∀ i∈s,∀ j∈s,w i j=w j i) :
    (∑ i∈s,∑ j∈s,a i*a j*w i j)≤∑ i∈s,a i^2*(∑ j∈s,w i j) := by
  have hh : (∑ i∈s,∑ j∈s,a i*a j*w i j)≤
      ∑ i∈s,∑ j∈s,(a i^2*w i j+a j^2*w i j)/2 := by
    apply 𝒬 
    intro i hi
    apply 𝒬 
    intro j hj
    have h := mul_nonneg (sq_nonneg (a i-a j)) (hw i hi j hj)
    nlinarith
  have hswap : (∑ i∈s,∑ j∈s,a j^2*w i j)=(∑ i∈s,∑ j∈s,a i^2*w i j) := by
    rw [𝔁 ]
    apply 𝒦 rfl
    intro i hi
    apply 𝒦 rfl
    intro j hj
    rw [hs j hj i hi]
  calc
    _ ≤ _ := hh
    _ = _ := by
      simp_rw [←𝔧 ,𝓊 ]
      rw [hswap]
      simp only [𝒽 ]
      ring
theorem norm_sum_smul_sq_le_gram {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (v : ι→E) (c : ι→ℂ) :
    ‖∑ i∈s,c i • v i‖^2≤∑ i∈s,‖c i‖^2*(∑ j∈s,‖inner ℂ (v i) (v j)‖) := by
  calc
    _ = ∑ i∈s,∑ j∈s,(conj (c i)*(c j*inner ℂ (v i) (v j))).re := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
      simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,𝒽 ,map_sum]
      rw [𝔁 ]
      apply 𝒦 rfl
      intro i _
      apply 𝒦 rfl
      intro j _
      change (c j * (conj (c i) * inner ℂ (v i) (v j))).re = _
      congr 1
      ring
    _ ≤ ∑ i∈s,∑ j∈s,‖c i‖*‖c j‖*‖inner ℂ (v i) (v j)‖ := by
      apply 𝒬 
      intro i _
      apply 𝒬 
      intro j _
      simpa only [norm_mul,𝕣 ,mul_assoc] using
        𝓁 (conj (c i)*(c j*inner ℂ (v i) (v j)))
    _ ≤ _ := symmetric_kernel_quadratic_le s (fun i => ‖c i‖)
      (fun i j => ‖inner ℂ (v i) (v j)‖) (fun _ _ _ _ => norm_nonneg _)
      (fun i _ j _ => by rw [←inner_conj_symm,𝕣 ])
theorem gram_large_sieve {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (v : ι→E) {B : ℝ} (hB : 0≤B)
    (hrows : ∀ i∈s,(∑ j∈s,‖inner ℂ (v i) (v j)‖)≤B) (x : E) :
    (∑ i∈s,‖inner ℂ (v i) x‖^2)≤B*‖x‖^2 := by
  let c : ι→ℂ := fun i => inner ℂ (v i) x
  let y : E := ∑ i∈s,c i • v i
  let A : ℝ := ∑ i∈s,‖c i‖^2
  have hA : 0≤A := 𝓐 (fun _ _ => sq_nonneg _)
  have hy : ‖y‖^2≤B*A := by
    apply (norm_sum_smul_sq_le_gram s v c).trans
    calc
      _ ≤ ∑ i∈s,‖c i‖^2*B := 𝒬 
        (fun i hi => mul_le_mul_of_nonneg_left (hrows i hi) (sq_nonneg _))
      _ = B*A := by rw [←𝓚 ,mul_comm]
  have hxy : inner ℂ x y=(A:ℂ) := by
    simp only [y,inner_sum,inner_smul_right,A,𝕞 ]
    apply 𝒦 rfl
    intro i _
    change inner ℂ (v i) x * inner ℂ x (v i)=_
    rw [←inner_conj_symm x (v i)]
    simpa only [𝕁 ,c] using 𝕪 (inner ℂ (v i) x)
  have hn := norm_inner_le_norm (𝕜:=ℂ) x y
  rw [hxy,𝒴 ,𝒱 ,abs_of_nonneg hA] at hn
  have hn2 : A^2≤‖x‖^2*‖y‖^2 := by
    nlinarith [norm_nonneg x,norm_nonneg y]
  have hprod := mul_le_mul_of_nonneg_left hy (sq_nonneg ‖x‖)
  change A≤B*‖x‖^2
  by_cases hA0 : A=0
  · rw [hA0]
    exact mul_nonneg hB (sq_nonneg _)
  · apply le_of_mul_le_mul_right (a := A) ?_ (lt_of_le_of_ne hA (Ne.symm hA0))
    calc
      A*A = A^2 := by ring
      _ ≤ _ := hn2.trans hprod
      _ = (B*‖x‖^2)*A := by ring
noncomputable def bvExp (x : ℝ) : ℂ := ĕ (Complex.I*(2*Real.pi*x:ℝ))
@[simp] theorem bvExp_zero : bvExp 0=1 := by simp [bvExp]
@[simp] theorem norm_bvExp (x : ℝ) : ‖bvExp x‖=1 := by simp [bvExp,Ĉ ]
theorem bvExp_add (x y : ℝ) : bvExp (x+y)=bvExp x*bvExp y := by
  unfold bvExp
  rw [←Ĕ ]
  congr 1
  push_cast
  ring
theorem conj_bvExp (x : ℝ) : conj (bvExp x)=bvExp (-x) := by
  unfold bvExp
  rw [←ē ]
  congr 1
  simp only [map_mul, ě , Ě ]
  push_cast
  ring
theorem bvExp_nat_mul (n : ℕ) (x : ℝ) : bvExp ((n:ℝ)*x)=bvExp x^n := by
  unfold bvExp
  rw [←đ ]
  congr 1
  push_cast
  ring
theorem bvExp_sub_one_lower {x : ℝ} (hx : |x|≤1/2) :
    4*|x|≤‖bvExp x-1‖ := by
  rw [bvExp,ć ]
  have hs : |Real.pi*x|≤Real.pi/2 := by
    rw [abs_mul,abs_of_pos 𝔪 ]
    nlinarith [𝔪 ]
  have h := Ŏ hs
  rw [abs_mul,abs_of_pos 𝔪 ] at h
  have hpi : Real.pi≠0 := ne_of_gt 𝔪 
  have he : 2/Real.pi*(Real.pi*|x|)=2*|x| := by field_simp
  rw [he] at h
  have hid : 2*Real.pi*x/2=Real.pi*x := by ring
  rw [hid,𝒱 ,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith
theorem exponential_sum_bound (N : ℕ) {x : ℝ} (hx : |x|≤1/2) (hx0 : x≠0) :
    ‖∑ n∈𝒰 N,bvExp ((n:ℝ)*x)‖≤1/(2*|x|) := by
  have ha : 0 < |x| := abs_pos.mpr hx0
  have hden := bvExp_sub_one_lower hx
  have hn : 0<‖bvExp x-1‖ := lt_of_lt_of_le (by positivity : 0<4*|x|) hden
  have he := geom_sum_mul (bvExp x) N
  have hnorm := congrArg norm he
  rw [norm_mul] at hnorm
  have hu : ‖bvExp x^N-1‖≤2 := by
    calc
      _ ≤ ‖bvExp x^N‖+‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow]; norm_num
  have htimes : ‖∑ n∈𝒰 N,bvExp x^n‖*(4*|x|)≤2 := by
    exact (mul_le_mul_of_nonneg_left hden (norm_nonneg _)).trans (hnorm.trans_le hu)
  simp_rw [bvExp_nat_mul]
  apply (le_div_iff₀ (by positivity : (0:ℝ)<2*|x|)).mpr
  nlinarith
theorem reciprocal_sum_le_harmonic {ι : Type*} (s : Finset ι) (t : ι→ℝ) (D : ℕ)
    (ht : ∀ i∈s,1≤t i ∧ t i≤D)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→1≤|t i-t j|) :
    (∑ i∈s,1/t i)≤(harmonic D:ℝ) := by
  classical
  let r : ι→ℕ := fun i => ⌊t i⌋₊
  have hr : ∀ i∈s,r i∈𝒪 1 D := by
    intro i hi
    exact 𝒳.mpr ⟨Nat.le_floor (by simpa using (ht i hi).1),
      Nat.floor_le_of_le (ht i hi).2⟩
  have hinj : 𝖂 r s := by
    intro i hi j hj he
    by_contra hij
    have h := hsep i hi j hj hij
    have hil := 𝓩 (le_trans (by norm_num : (0:ℝ)≤1) (ht i hi).1)
    have hjl := 𝓩 (le_trans (by norm_num : (0:ℝ)≤1) (ht j hj).1)
    have hiu := 𝓋 (t i)
    have hju := 𝓋 (t j)
    change ⌊t i⌋₊=⌊t j⌋₊ at he
    rw [he] at hil hiu
    rcases le_abs.mp h with h|h <;> linarith
  calc
    _ ≤ ∑ i∈s,1/(r i:ℝ) := by
      apply 𝒬 
      intro i hi
      apply one_div_le_one_div_of_le
      · exact_mod_cast (𝒳.mp (hr i hi)).1
      · exact 𝓩 (le_trans (by norm_num : (0:ℝ)≤1) (ht i hi).1)
    _ = ∑ k∈s.image r,1/(k:ℝ) := (𝓻 (f := fun k : ℕ => (1:ℝ)/k) hinj).symm
    _ ≤ ∑ k∈𝒪 1 D,1/(k:ℝ) :=
      𝒶 (𝔚.mpr hr)
        (fun _ _ _ => by positivity)
    _ = _ := by simp [harmonic_eq_sum_Icc]
theorem reciprocal_sum_le_scaled_harmonic {ι : Type*} (s : Finset ι) (t : ι→ℝ)
    {D : ℕ} (hD : 0<D) (ht : ∀ i∈s,1/(D:ℝ)≤t i ∧ t i≤1)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→1/(D:ℝ)≤|t i-t j|) :
    (∑ i∈s,1/t i)≤(D:ℝ)*(harmonic D:ℝ) := by
  have hDr : 0<(D:ℝ) := by exact_mod_cast hD
  have hh := reciprocal_sum_le_harmonic s (fun i => (D:ℝ)*t i) D
    (fun i hi => ⟨by have h := mul_le_mul_of_nonneg_left (ht i hi).1 hDr.le
                     field_simp at h
                     nlinarith,
      by nlinarith [(ht i hi).2]⟩)
    (fun i hi j hj hij => by
      rw [←mul_sub,abs_mul,abs_of_pos hDr]
      have h := (div_le_iff₀ hDr).mp (hsep i hi j hj hij)
      nlinarith)
  have hm := mul_le_mul_of_nonneg_left hh hDr.le
  rw [𝒽 ] at hm
  calc
    _ = ∑ i∈s,(D:ℝ)*(1/((D:ℝ)*t i)) := by
      apply 𝒦 rfl
      intro i _
      field_simp
    _ ≤ _ := hm
@[simp] theorem bvExp_int (m : ℤ) : bvExp m=1 := by
  unfold bvExp
  have he : Complex.I * ((2*Real.pi*(m:ℝ):ℝ):ℂ)=(m:ℂ)*(2*Real.pi*Complex.I) := by
    push_cast
    ring
  rw [he,Ē ,Đ ,one_zpow]
theorem bvExp_sub_int (x : ℝ) (m : ℤ) : bvExp (x-m)=bvExp x := by
  rw [sub_eq_add_neg,bvExp_add]
  have h : bvExp (-(m:ℝ))=1 := by simpa using bvExp_int (-m)
  rw [h,mul_one]
noncomputable def bvCentered (x : ℝ) : ℝ := x-(⌊x+1/2⌋:ℤ)
theorem abs_bvCentered_le (x : ℝ) : |bvCentered x|≤1/2 := by
  have hl := Int.floor_le (x+1/2)
  have hu := Int.lt_floor_add_one (x+1/2)
  dsimp [bvCentered]
  exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem bvExp_centered (x : ℝ) : bvExp (bvCentered x)=bvExp x := bvExp_sub_int _ _
theorem exponential_sum_centered (N : ℕ) (x : ℝ) :
    (∑ n∈𝒰 N,bvExp ((n:ℝ)*bvCentered x))=
      ∑ n∈𝒰 N,bvExp ((n:ℝ)*x) := by
  simp_rw [bvExp_nat_mul,bvExp_centered]
theorem centered_difference_separated {ι : Type*} (s : Finset ι) (θ : ι→ℝ) {D : ℕ}
    (hsep : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
    (a : ℝ) {i j : ι} (hi : i∈s) (hj : j∈s) (hij : i≠j) :
    1/(D:ℝ)≤|bvCentered (θ i-a)-bvCentered (θ j-a)| := by
  have h := hsep i hi j hj hij (⌊θ i-a+1/2⌋-⌊θ j-a+1/2⌋)
  dsimp [bvCentered]
  convert h using 2
  push_cast
  ring
theorem exponential_kernel_row_bound {ι : Type*} (s : Finset ι) (θ : ι→ℝ)
    {D : ℕ} (hD : 0<D)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
    (N : ℕ) {i : ι} (hi : i∈s) :
    (∑ j∈s,‖∑ n∈𝒰 N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
      (N:ℝ)+(D:ℝ)*(harmonic D:ℝ) := by
  classical
  let t := s.erase i
  let r := fun j => bvCentered (θ j-θ i)
  have hDr : 0<(D:ℝ) := by exact_mod_cast hD
  have hr : ∀ j∈t,1/(D:ℝ)≤|r j| := by
    intro j hj
    rcases 𝕱.mp hj with ⟨hji,hjs⟩
    exact hsep j hjs i hi hji ⌊θ j-θ i+1/2⌋
  have hn : ∀ j∈t,r j≠0 := by
    intro j hj hj0
    have h := hr j hj
    rw [hj0,abs_zero] at h
    exact (not_le_of_gt (one_div_pos.mpr hDr)) h
  have hpair : ∀ j∈t,∀ k∈t,j≠k→1/(D:ℝ)≤|r j-r k| := by
    intro j hj k hk hjk
    exact centered_difference_separated s θ hsep (θ i)
      (𝕌 hj) (𝕌 hk) hjk
  have hhalf : ∀ b:Bool,
      (∑ j∈t.filter (fun j => decide (0≤r j)=b),1/|r j|)≤(D:ℝ)*(harmonic D:ℝ) := by
    intro b
    apply reciprocal_sum_le_scaled_harmonic _ _ hD
    · intro j hj
      exact ⟨hr j ((𝒹.mp hj).1),(abs_bvCentered_le _).trans (by norm_num)⟩
    · intro j hj k hk hjk
      have h := hpair j ((𝒹.mp hj).1) k ((𝒹.mp hk).1) hjk
      have hjb := (𝒹.mp hj).2
      have hkb := (𝒹.mp hk).2
      cases b <;> simp only [decide_eq_false_iff_not,decide_eq_true_eq,not_le] at hjb hkb
      · simpa only [abs_of_neg hjb,abs_of_neg hkb,neg_sub_neg,abs_sub_comm] using h
      · simpa only [abs_of_nonneg hjb,abs_of_nonneg hkb] using h
  have hrec : (∑ j∈t,1/|r j|)≤2*(D:ℝ)*(harmonic D:ℝ) := by
    have hp := hhalf true
    have hm := hhalf false
    simp only [decide_eq_true_eq,decide_eq_false_iff_not] at hp hm
    have he := ĥ t (fun j => 0≤r j) (fun j => 1/|r j|)
    linarith
  have hoff : (∑ j∈t,‖∑ n∈𝒰 N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
      (D:ℝ)*(harmonic D:ℝ) := by
    calc
      _ ≤ ∑ j∈t,1/(2*|r j|) := by
        apply 𝒬 
        intro j hj
        rw [←exponential_sum_centered]
        exact exponential_sum_bound N (abs_bvCentered_le _) (hn j hj)
      _ = (∑ j∈t,1/|r j|)/2 := by
        rw [𝔧 ]
        apply 𝒦 rfl
        intro j _
        ring
      _ ≤ _ := by linarith
  rw [←𝕘 _ _ hi]
  have hd : ‖∑ n∈𝒰 N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ) := by simp
  rw [hd]
  linarith
noncomputable def bvExponentialVector (N : ℕ) (θ : ℝ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun n => bvExp (-((n:ℕ):ℝ)*θ))
theorem inner_bvExponentialVector (N : ℕ) (θ η : ℝ) :
    inner ℂ (bvExponentialVector N θ) (bvExponentialVector N η)=
      ∑ n∈𝒰 N,bvExp ((n:ℝ)*(θ-η)) := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,bvExponentialVector]
  simp_rw [mul_comm (bvExp _)]
  simp_rw [conj_bvExp,←bvExp_add]
  have he : ∀ n:Fin N,-(-((n:ℕ):ℝ)*θ)+(-((n:ℕ):ℝ)*η)=((n:ℕ):ℝ)*(θ-η) := by
    intro n
    ring
  simp_rw [he]
  exact Fin.sum_univ_eq_sum_range (fun n : ℕ => bvExp ((n:ℝ)*(θ-η))) N
theorem inner_bvExponentialVector_coefficients (N : ℕ) (θ : ℝ) (a : Fin N→ℂ) :
    inner ℂ (bvExponentialVector N θ) (WithLp.toLp 2 a)=
      ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ) := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,bvExponentialVector]
  apply 𝒦 rfl
  intro n _
  rw [conj_bvExp]
  congr 2
  ring
theorem additive_large_sieve {ι : Type*} (s : Finset ι) (θ : ι→ℝ)
    {D : ℕ} (hD : 0<D)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
    (N : ℕ) (a : Fin N→ℂ) :
    (∑ i∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ i)‖^2)≤
      ((N:ℝ)+(D:ℝ)*(harmonic D:ℝ))*(∑ n:Fin N,‖a n‖^2) := by
  have hH : 0≤(harmonic D:ℝ) := by
    rw [harmonic_eq_sum_Icc,𝔶 ]
    exact 𝓐 (fun _ _ => by simp only [𝔷 ,𝔢 ]; positivity)
  have hB : 0≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ) := by positivity
  have hr : ∀ i∈s,(∑ j∈s,‖inner ℂ (bvExponentialVector N (θ i))
      (bvExponentialVector N (θ j))‖)≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ) := by
    intro i hi
    simp_rw [inner_bvExponentialVector]
    have hh := exponential_kernel_row_bound s (fun i => -θ i) hD
      (fun j hj k hk hjk m => by
        have h := hsep j hj k hk hjk (-m)
        have he : -θ j- -θ k-(m:ℝ)=-(θ j-θ k-(-m:ℤ)) := by
          push_cast
          ring
        rw [he,abs_neg]
        exact h) N hi
    convert hh using 1
    apply 𝒦 rfl
    intro j _
    congr 1
    apply 𝒦 rfl
    intro n _
    congr 1
    ring
  have h := gram_large_sieve s (fun i => bvExponentialVector N (θ i)) hB hr (WithLp.toLp 2 a)
  simpa only [inner_bvExponentialVector_coefficients,EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp] using h
theorem rat_abs_lower (r : ℚ) (hr : r≠0) : 1/(r.den:ℝ)≤|(r:ℝ)| := by
  have hn : r.num≠0 := fun h => hr (Rat.zero_of_num_zero h)
  have ha : (1:ℝ)≤|(r.num:ℝ)| := by
    exact_mod_cast 𝖍 hn
  rw [Rat.cast_def,abs_div,abs_of_pos (by exact_mod_cast r.den_pos : (0:ℝ)<r.den)]
  exact div_le_div_of_nonneg_right ha (𝒯 _)
theorem rational_frequency_separation {r t : ℚ} {Q : ℕ}
    (hr : 0≤r ∧ r<1) (ht : 0≤t ∧ t<1) (hrt : r≠t)
    (hrQ : r.den≤Q) (htQ : t.den≤Q) (m : ℤ) :
    1/((Q^2:ℕ):ℝ)≤|(r:ℝ)-(t:ℝ)-m| := by
  have hu0 : r-t-(m:ℚ)≠0 := by
    intro he
    have hm0 : m=0 := by
      have hlo : (-1:ℚ)<(m:ℚ) := by linarith [hr.1,ht.2]
      have hup : (m:ℚ)<1 := by linarith [ht.1,hr.2]
      have h1 : (-1:ℤ) < m := by exact_mod_cast hlo
      have h2 : m<1 := by exact_mod_cast hup
      omega
    simp only [hm0,𝖏 ,sub_zero,sub_eq_zero] at he
    exact hrt he
  have hd : (r-t-(m:ℚ)).den≤Q^2 := by
    rw [Rat.sub_intCast_den]
    calc
      _ ≤ r.den*t.den := 𝔎 (Nat.mul_pos r.den_pos t.den_pos) (Rat.sub_den_dvd _ _)
      _ ≤ Q*Q := 𝖋 hrQ htQ
      _ = _ := by ring
  have hl := rat_abs_lower (r-t-(m:ℚ)) hu0
  push_cast at hl
  exact (one_div_le_one_div_of_le
    (by exact_mod_cast (r-t-(m:ℚ)).den_pos : (0:ℝ)<(r-t-(m:ℚ)).den)
    (by exact_mod_cast hd)).trans hl
theorem rational_additive_large_sieve (s : Finset ℚ) {Q : ℕ} (hQ : 0<Q)
    (hs : ∀ r∈s,0≤r ∧ r<1 ∧ r.den≤Q) (N : ℕ) (a : Fin N→ℂ) :
    (∑ r∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2)≤
      ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2) := by
  have h := additive_large_sieve s (fun r => (r:ℝ)) (pow_pos hQ 2)
    (fun r hr t ht hrt m => rational_frequency_separation
      ⟨(hs r hr).1,(hs r hr).2.1⟩ ⟨(hs t ht).1,(hs t ht).2.1⟩ hrt
      (hs r hr).2.2 (hs t ht).2.2 m) N a
  simpa only [𝕚 ] using h
end LargePrimeGaps
end OAI
-- MultiplicativeSieve
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
theorem conj_stdAddChar {q : ℕ} [NeZero q] (a : ZMod q) :
    conj (𝓇 a)=𝓇 (-a) := by
  rw [𝕛 ,𝕛 ,AddChar.map_neg_eq_inv]
  exact Circle.coe_inv_eq_conj (Ļ a) |>.symm
theorem conj_gaussSum_eq_dft_inverse {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    conj (gaussSum χ 𝓇 )=𝖇 (χ⁻¹ : DirichletCharacter ℂ q) 1 := by
  simp only [gaussSum,map_sum,map_mul,ł ,smul_eq_mul,mul_one]
  apply 𝒦 rfl
  intro a _
  rw [conj_stdAddChar]
  have h : conj (χ a)=(χ⁻¹) a := MulChar.star_apply' χ a
  rw [h,mul_comm]
theorem primitive_gauss_mul_conjugate {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) :
    gaussSum χ 𝓇 *conj (gaussSum χ 𝓇 )=(q:ℂ) := by
  have hf : 𝖇 χ=(fun k => χ⁻¹ (-k)*gaussSum χ 𝓇 ) := by
    funext k
    exact hχ.fourierTransform_eq_inv_mul_gaussSum k
  have hh := congrFun (ŀ χ) (-1)
  rw [hf,Ŀ ,Ł ] at hh
  change 𝖇 (χ⁻¹ : DirichletCharacter ℂ q) (-(-1))*gaussSum χ 𝓇 =_ at hh
  simp only [neg_neg,map_one,smul_eq_mul,mul_one] at hh
  rw [conj_gaussSum_eq_dft_inverse,mul_comm]
  exact hh
theorem primitive_gauss_norm_sq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : ‖gaussSum χ 𝓇‖ ^2=(q:ℝ) := by
  have h := primitive_gauss_mul_conjugate hχ
  rw [𝕪 ,𝕁 ] at h
  exact_mod_cast h
noncomputable def characterUnitVector {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    EuclideanSpace ℂ (DirichletCharacter ℂ q) := WithLp.toLp 2 (fun χ => χ u)
theorem conj_character_unit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
    conj (χ u)=χ (u.val⁻¹) := by
  change star (χ (u:ZMod q))=_
  rw [MulChar.star_apply',MulChar.inv_apply,Ring.inverse_unit,𝕳 ]
theorem inner_characterUnitVector {q : ℕ} [NeZero q] (u v : (ZMod q)ˣ) :
    inner ℂ (characterUnitVector u) (characterUnitVector v)=if u=v then (q.totient:ℂ) else 0 := by
  classical
  simp only [PiLp.inner_apply,RCLike.inner_apply,characterUnitVector]
  simp_rw [conj_character_unit]
  have he : (∑ χ : DirichletCharacter ℂ q,χ v*χ (u.val⁻¹))=
      ∑ χ : DirichletCharacter ℂ q,χ (u.val⁻¹)*χ v := by
    apply 𝒦 rfl
    intro χ _
    rw [mul_comm]
  rw [he,DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
  simp only [Units.val_inj]
theorem character_transform_bound {q : ℕ} [NeZero q] (f : (ZMod q)ˣ→ℂ) :
    (∑ χ : DirichletCharacter ℂ q,‖∑ u : (ZMod q)ˣ, f u*χ u‖^2)≤
      (q.totient:ℝ)*(∑ u : (ZMod q)ˣ,‖f u‖^2) := by
  classical
  have hv : ∀ u : (ZMod q)ˣ,(∑ v : (ZMod q)ˣ,
      ‖inner ℂ (characterUnitVector u) (characterUnitVector v)‖)=(q.totient:ℝ) := by
    intro u
    simp only [inner_characterUnitVector]
    simp_rw [apply_ite norm]
    simp
  have h := norm_sum_smul_sq_le_gram 𝓀 (fun u : (ZMod q)ˣ => characterUnitVector u) f
  simp_rw [hv] at h
  rw [←𝓚 ,mul_comm] at h
  rw [EuclideanSpace.norm_sq_eq] at h
  simpa only [WithLp.ofLp_sum,WithLp.ofLp_smul,characterUnitVector,Ĩ ,Pi.smul_apply,
    smul_eq_mul] using h
noncomputable def sequenceCharacterSum {q N : ℕ} (a : Fin N→ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n:Fin N,a n*χ ((n:ℕ):ZMod q)
noncomputable def modularFourierSum {q N : ℕ} [NeZero q] (a : Fin N→ℂ) (u : ZMod q) : ℂ :=
  ∑ n:Fin N,a n*𝓇 (((n:ℕ):ZMod q)*u)
theorem primitive_inverse {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    (χ⁻¹).IsPrimitive := by
  change (χ⁻¹).conductor=q
  rw [DirichletCharacter.conductor_inv]
  exact hχ
theorem multiply_sum_units {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (f : ZMod q→ℂ) :
    (∑ x:ZMod q,χ x*f x)=∑ u:(ZMod q)ˣ,χ u*f u := by
  symm
  apply 𝖚 Units.val Units.val_injective
  · intro x hx
    have hu : ¬IsUnit x := by
      rintro ⟨u,rfl⟩
      exact hx ⟨u,rfl⟩
    rw [MulChar.map_nonunit _ hu,zero_mul]
  · intro u
    rfl
theorem primitive_character_gauss_expansion {q N : ℕ} [NeZero q]
    (a : Fin N→ℂ) {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    gaussSum (χ⁻¹) 𝓇 *sequenceCharacterSum a χ=
      ∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u := by
  have hg (n:Fin N) := gaussSum_mulShift_of_isPrimitive 𝓇 
    (primitive_inverse hχ) (((n:ℕ):ZMod q))
  simp only [inv_inv] at hg
  unfold sequenceCharacterSum
  rw [𝒽 ]
  calc
    _ = ∑ n:Fin N,a n*gaussSum (χ⁻¹) (𝓇.mulShift (((n:ℕ):ZMod q))) := by
      apply 𝒦 rfl
      intro n _
      rw [hg]
      ring
    _ = ∑ x:ZMod q,(χ⁻¹) x*modularFourierSum a x := by
      simp only [gaussSum,AddChar.mulShift_apply,𝒽 ,modularFourierSum]
      rw [𝔁 ]
      apply 𝒦 rfl
      intro x _
      apply 𝒦 rfl
      intro n _
      ring
    _ = ∑ u:(ZMod q)ˣ,(χ⁻¹) u*modularFourierSum (q:=q) a (u:ZMod q) := multiply_sum_units _ _
    _ = _ := by
      apply 𝒦 rfl
      intro u _
      rw [mul_comm]
theorem primitive_character_energy_le {q N : ℕ} [NeZero q] (a : Fin N→ℂ) :
    (q:ℝ)/(q.totient:ℝ)*
        (∑ χ∈(𝓀 : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖sequenceCharacterSum a χ‖^2)≤
      ∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) a (u:ZMod q)‖^2 := by
  classical
  have hφ : (0:ℝ)<q.totient := by exact_mod_cast 𝓜.mpr (NeZero.pos q)
  have hs : (q:ℝ)*
        (∑ χ∈(𝓀 : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖sequenceCharacterSum a χ‖^2)≤
      (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) a (u:ZMod q)‖^2) := by
    rw [𝒽 ]
    calc
      _ = ∑ χ∈(𝓀 : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2 := by
        apply 𝒦 rfl
        intro χ hχ
        have hp := (𝒹.mp hχ).2
        have h := congrArg (fun z:ℂ => ‖z‖^2) (primitive_character_gauss_expansion a hp)
        rwa [norm_mul,mul_pow,primitive_gauss_norm_sq (primitive_inverse hp)] at h
      _ ≤ ∑ χ:DirichletCharacter ℂ q,‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2 :=
        𝒶 (𝔨 _ _) (fun _ _ _ => sq_nonneg _)
      _ = ∑ χ:DirichletCharacter ℂ q,‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*χ u‖^2 := by
        exact 𝖛 (fun χ : DirichletCharacter ℂ q => χ⁻¹)
          inv_involutive.bijective _ _ (fun _ => rfl)
      _ ≤ _ := character_transform_bound _
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hφ).mpr (by simpa only [mul_comm] using hs)
noncomputable def unitFrequency {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) : ℚ := (u.val.val:ℚ)/q
theorem unitFrequency_den {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) : (unitFrequency u).den=q := by
  have hc : 𝓗 u.val.val q := (𝓖 _ _).mp
    (by simpa only [𝕝 ] using u.isUnit)
  have he : unitFrequency u=Rat.divInt (u.val.val:ℤ) (q:ℤ) := by
    rw [Rat.divInt_eq_div]
    simp only [unitFrequency,𝔀 ]
  rw [he,Rat.den_divInt]
  simp only [if_neg (Int.natCast_ne_zero.mpr (NeZero.ne q)), Int.natAbs_natCast,
    Int.gcd_natCast_natCast,hc.symm.gcd_eq_one,Nat.div_one]
theorem unitFrequency_bounds {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    0≤unitFrequency u ∧ unitFrequency u<1 := by
  have hq : (0:ℚ)<q := by exact_mod_cast NeZero.pos q
  exact ⟨div_nonneg (𝒯 _) hq.le,(div_lt_one hq).mpr (by exact_mod_cast ĸ u.val)⟩
noncomputable def fareyFrequency {Q : ℕ} (x : Σ q:Fin Q,(ZMod (q.val+1))ˣ) : ℚ := unitFrequency x.2
theorem fareyFrequency_injective (Q : ℕ) :
    𝕗 (fareyFrequency (Q:=Q)) := by
  rintro ⟨q,u⟩ ⟨r,v⟩ he
  have hd := congrArg Rat.den he
  simp only [fareyFrequency,unitFrequency_den] at hd
  have hqr : q=r := Fin.ext (by omega)
  subst r
  have hv : u=v := by
    apply Units.val_injective
    apply Ĺ 
    change (u.val.val:ℚ)/(q.val+1:ℕ)=(v.val.val:ℚ)/(q.val+1:ℕ) at he
    have hq : ((q.val+1:ℕ):ℚ)≠0 := by positivity
    have he' := (div_left_inj' hq).mp he
    exact_mod_cast he'
  subst v
  rfl
theorem modularFourierSum_eq_bvExp {q N : ℕ} [NeZero q] (a : Fin N→ℂ) (u : (ZMod q)ˣ) :
    modularFourierSum (q:=q) a (u:ZMod q)=
      ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(unitFrequency u:ℝ)) := by
  unfold modularFourierSum
  apply 𝒦 rfl
  intro n _
  congr 1
  have he : (((n:ℕ)*u.val.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*(u:ZMod q) := by simp
  rw [←he]
  have hh := 𝕧 (N:=q) (((n:ℕ)*u.val.val:ℕ):ℤ)
  simp only [𝔀 ] at hh
  rw [hh]
  unfold bvExp unitFrequency
  push_cast
  congr 1
  ring
theorem multiplicative_large_sieve (Q N : ℕ) (a : Fin N→ℂ) :
    (∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
      (∑ χ∈(𝓀 : Finset (DirichletCharacter ℂ (q.val+1))).filter (fun χ => χ.IsPrimitive),
        ‖sequenceCharacterSum a χ‖^2))≤
      ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2) := by
  classical
  by_cases hQ : Q=0
  · subst Q
    simp only [ğ ,Ħ ,𝔯 ,zero_pow (by decide : 2≠0),
      zero_mul,add_zero]
    positivity
  have hQpos : 0<Q := 𝓫 hQ
  let s : Finset ℚ := 𝓀.image (fareyFrequency (Q:=Q))
  have hs : ∀ r∈s,0≤r ∧ r<1 ∧ r.den≤Q := by
    intro r hr
    obtain ⟨⟨q,u⟩,_,rfl⟩ := 𝔵.mp hr
    exact ⟨(unitFrequency_bounds u).1,(unitFrequency_bounds u).2,by
      rw [fareyFrequency,unitFrequency_den]
      omega⟩
  calc
    _ ≤ ∑ q:Fin Q,∑ u:(ZMod (q.val+1))ˣ,‖modularFourierSum (q:=q.val+1) a (u:ZMod (q.val+1))‖^2 :=
      𝒬 (fun _ _ => primitive_character_energy_le a)
    _ = ∑ r∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2 := by
      dsimp only [s]
      rw [𝓻 (fareyFrequency_injective Q).injOn,𝕠 ]
      apply 𝒦 rfl
      intro q _
      apply 𝒦 rfl
      intro u _
      rw [modularFourierSum_eq_bvExp]
      rfl
    _ ≤ _ := rational_additive_large_sieve s hQpos hs N a
theorem weighted_sum_mul_sq_le {ι : Type*} (s : Finset ι) (w f g : ι→ℝ)
    (hw : ∀ i∈s,0≤w i) :
    (∑ i∈s,w i*(f i*g i))^2≤(∑ i∈s,w i*f i^2)*(∑ i∈s,w i*g i^2) := by
  apply Ġ 
  · intro i hi
    exact mul_nonneg (hw i hi) (sq_nonneg _)
  · intro i hi
    exact mul_nonneg (hw i hi) (sq_nonneg _)
  · intro i _
    exact le_of_eq (by ring)
noncomputable def primitiveCharacterMean (Q : ℕ)
    (f : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) : ℝ :=
  ∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
    ∑ χ∈(𝓀 : Finset (DirichletCharacter ℂ (q.val+1))).filter (fun χ=>χ.IsPrimitive),f q χ
theorem primitiveCharacterMean_nonneg {Q : ℕ}
    (f : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ)
    (hf : ∀ q χ,0≤f q χ) : 0≤primitiveCharacterMean Q f := by
  apply 𝓐 
  intro q _
  exact mul_nonneg (by positivity) (𝓐 (fun χ _ => hf q χ))
theorem primitiveCharacterMean_cauchy {Q : ℕ}
    (f g : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) :
    (primitiveCharacterMean Q (fun q χ=>f q χ*g q χ))^2≤
      primitiveCharacterMean Q (fun q χ=>f q χ^2)*
      primitiveCharacterMean Q (fun q χ=>g q χ^2) := by
  classical
  let w : (Σ q:Fin Q,DirichletCharacter ℂ (q.val+1))→ℝ := fun x =>
    if x.2.IsPrimitive then ((x.1.val+1:ℕ):ℝ)/((x.1.val+1).totient:ℝ) else 0
  have hw (x : Σ q:Fin Q,DirichletCharacter ℂ (q.val+1)) : 0≤w x := by
    dsimp [w]
    split <;> positivity
  have hsum (a : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) :
      (∑ x : Σ q:Fin Q,DirichletCharacter ℂ (q.val+1),w x*a x.1 x.2)=
        primitiveCharacterMean Q a := by
    rw [𝕠 ]
    unfold primitiveCharacterMean
    apply 𝒦 rfl
    intro q _
    rw [𝒽 ,𝓡 ]
    apply 𝒦 rfl
    intro χ _
    dsimp [w]
    split <;> simp_all
  have h:=weighted_sum_mul_sq_le 𝓀 w (fun x=>f x.1 x.2) (fun x=>g x.1 x.2)
    (fun x _ => hw x)
  rw [←hsum (fun q χ=>f q χ*g q χ),←hsum (fun q χ=>f q χ^2),
    ←hsum (fun q χ=>g q χ^2)]
  exact h
theorem bilinear_multiplicative_large_sieve (Q M N : ℕ) (a : Fin M→ℂ) (b : Fin N→ℂ) :
    (primitiveCharacterMean Q (fun _ χ=>‖sequenceCharacterSum a χ*sequenceCharacterSum b χ‖))^2≤
      (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
      (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)) := by
  have h:=primitiveCharacterMean_cauchy (Q:=Q)
    (fun _ χ=>‖sequenceCharacterSum a χ‖) (fun _ χ=>‖sequenceCharacterSum b χ‖)
  simp only [norm_mul]
  exact h.trans (mul_le_mul (multiplicative_large_sieve Q M a) (multiplicative_large_sieve Q N b)
    (primitiveCharacterMean_nonneg _ (fun _ _ => sq_nonneg _))
    ((primitiveCharacterMean_nonneg _ (fun _ _ => sq_nonneg _)).trans (multiplicative_large_sieve Q M a)))
theorem exponential_kernel_offdiagonal_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (θ : ι→ℝ)
    {D : ℕ} (hD : 0<D)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
    (N : ℕ) {i : ι} (hi : i∈s) :
    (∑ j∈s.erase i,‖∑ n∈𝒰 N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
      (D:ℝ)*(harmonic D:ℝ) := by
  have h:=exponential_kernel_row_bound s θ hD hsep N hi
  rw [←𝕘 _ _ hi] at h
  have hd : ‖∑ n∈𝒰 N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ) := by simp
  rw [hd] at h
  linarith
theorem residue_frequency_separation {q : ℕ} [NeZero q] {a b : ZMod q}
    (hab : a≠b) (m : ℤ) :
    1/(q:ℝ)≤|(a.val:ℝ)/q-(b.val:ℝ)/q-m| := by
  have hz : (a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)≠0 := by
    intro he
    have h:=congrArg (fun t:ℤ => (t:ZMod q)) he
    simp only [𝖓 ,𝔀 ,𝖔 ,ļ ,mul_zero,
      sub_zero,𝖏 ,𝕝 ] at h
    exact hab (sub_eq_zero.mp h)
  have hnum : (1:ℝ)≤|(((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℝ)| := by
    exact_mod_cast 𝖍 hz
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have he : (a.val:ℝ)/q-(b.val:ℝ)/q-m=
      ((((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℤ):ℝ)/(q:ℝ) := by
    push_cast
    field_simp
  rw [he,abs_div,abs_of_pos hq]
  simpa only [𝖓 ,𝖔 ,𝔀 ] using
    div_le_div_of_nonneg_right hnum hq.le
theorem modularFourierSum_one {q N : ℕ} [NeZero q] (u : ZMod q) :
    modularFourierSum (q:=q) (fun _:Fin N=>1) u=
      ∑ n∈𝒰 N,bvExp ((n:ℝ)*((u.val:ℝ)/q)) := by
  unfold modularFourierSum
  rw [←Fin.sum_univ_eq_sum_range]
  apply 𝒦 rfl
  intro n _
  rw [one_mul]
  have he : (((n:ℕ)*u.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*u := by simp
  rw [←he]
  have hh:=𝕧 (N:=q) (((n:ℕ)*u.val:ℕ):ℤ)
  simp only [𝔀 ] at hh
  rw [hh]
  unfold bvExp
  push_cast
  congr 1
  ring
theorem primitive_polya_vinogradov {q : ℕ} (hq : 1<q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (N : ℕ) :
    ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤𝒥 q*(harmonic q:ℝ) := by
  classical
  let : NeZero q := ⟨by omega⟩
  let : Fact (1<q) := ⟨hq⟩
  let θ : ZMod q→ℝ := fun x=>(x.val:ℝ)/q
  let f : ZMod q→ℝ := fun u=>‖∑ n∈𝒰 N,bvExp ((n:ℝ)*θ u)‖
  have hr : (∑ u∈(𝓀 : Finset (ZMod q)).erase 0,f u)≤(q:ℝ)*(harmonic q:ℝ) := by
    have h:=exponential_kernel_offdiagonal_bound 𝓀 θ (by omega : 0<q)
      (fun _ _ _ _ hne m => residue_frequency_separation hne m) N (𝔏 (0:ZMod q))
    simpa only [θ,ķ ,𝔯 ,zero_div,sub_zero,f] using h
  have hu : 𝓀.image (fun u:(ZMod q)ˣ=>(u:ZMod q))⊆(𝓀 : Finset (ZMod q)).erase 0 := by
    intro x hx
    obtain ⟨u,_,rfl⟩:=𝔵.mp hx
    exact 𝕱.mpr ⟨Units.ne_zero u,𝔏 _⟩
  have hg:=primitive_character_gauss_expansion (fun _:Fin N=>1) hχ
  have hnorm : ‖gaussSum (χ⁻¹) 𝓇‖ *
      ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤(q:ℝ)*(harmonic q:ℝ) := by
    calc
      _ = ‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖ := by
        simpa only [norm_mul,sequenceCharacterSum,one_mul] using congrArg norm hg
      _ ≤ ∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖ := norm_sum_le _ _
      _ ≤ ∑ u:(ZMod q)ˣ,f (u:ZMod q) := by
        apply 𝒬 
        intro u _
        rw [norm_mul,modularFourierSum_one]
        exact mul_le_of_le_one_right (norm_nonneg _) ((χ⁻¹).norm_le_one _)
      _ = ∑ x∈𝓀.image (fun u:(ZMod q)ˣ=>(u:ZMod q)),f x := by
        rw [𝓻 Units.val_injective.injOn]
      _ ≤ ∑ x∈(𝓀 : Finset (ZMod q)).erase 0,f x :=
        𝒶 hu (fun _ _ _ => norm_nonneg _)
      _ ≤ _ := hr
  have hgn : ‖gaussSum (χ⁻¹) 𝓇‖ =𝒥 q := by
    have hs:=primitive_gauss_norm_sq (primitive_inverse hχ)
    rw [←hs,𝖎 (norm_nonneg _)]
  rw [hgn] at hnorm
  have hsq : (𝒥 (q:ℝ))^2=(q:ℝ) := 𝓌 (𝒯 _)
  have hpos : 0<𝒥 (q:ℝ) := 𝖈.mpr (by exact_mod_cast (show 0<q by omega))
  have he : (q:ℝ)*(harmonic q:ℝ)=𝒥 q*(𝒥 q*(harmonic q:ℝ)) := by
    calc
      _ = (𝒥 (q:ℝ))^2*(harmonic q:ℝ) := by rw [hsq]
      _ = _ := by ring
  rw [he] at hnorm
  exact (mul_le_mul_iff_right₀ hpos).mp hnorm
end LargePrimeGaps
end OAI
-- VaughanIdentity
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
theorem monotone_weighted_prefix_bound (g : ℕ→ℂ) (w : ℕ→ℝ) (hw : Monotone w)
    (hw0 : 0≤w 0) {B : ℝ} (hB : 0≤B) (N : ℕ)
    (hg : ∀ n≤N,‖∑ i∈𝒰 n,g i‖≤B) :
    ‖∑ i∈𝒰 N,(w i:ℂ)*g i‖≤2*w (N-1)*B := by
  have hwpos (n : ℕ) : 0≤w n := hw0.trans (hw (𝓿 n))
  have hd (n : ℕ) : 0≤w (n+1)-w n := sub_nonneg.mpr (hw (by omega))
  have he:=Ģ w g N
  simp only [𝔅 ] at he
  rw [he]
  calc
    _ ≤ ‖(w (N-1):ℂ)*(∑ i∈𝒰 N,g i)‖+
        ‖∑ i∈𝒰 (N-1),((w (i+1)-w i:ℝ):ℂ)*(∑ j∈𝒰 (i+1),g j)‖ := norm_sub_le _ _
    _ ≤ w (N-1)*B+(∑ i∈𝒰 (N-1),(w (i+1)-w i)*B) := by
      apply add_le_add
      · rw [norm_mul,𝒴 ,𝒱 ,abs_of_nonneg (hwpos _)]
        exact mul_le_mul_of_nonneg_left (hg N le_rfl) (hwpos _)
      · refine (norm_sum_le _ _).trans (𝒬 ?_)
        intro i hi
        rw [norm_mul,𝒴 ,𝒱 ,abs_of_nonneg (hd _)]
        exact mul_le_mul_of_nonneg_left (hg (i+1) (by have h:=𝓔.mp hi; omega)) (hd _)
    _ = w (N-1)*B+(w (N-1)-w 0)*B := by
      rw [←𝓚 ,ġ ]
    _ ≤ _ := by nlinarith
theorem log_nat_monotone : Monotone (fun n:ℕ=>𝒢 n) := by
  intro n m hnm
  by_cases hn : n=0
  · subst n
    simp only [𝔯 ,Ő ]
    by_cases hm : m=0
    · simp [hm]
    · exact 𝔑 (by exact_mod_cast 𝔦.mpr hm)
  · exact 𝓦 (by exact_mod_cast 𝓫 hn) (by exact_mod_cast hnm)
theorem primitive_log_character_bound {q : ℕ} (hq : 1<q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (N : ℕ) :
    ‖∑ n∈𝒰 N,(𝒢 n:ℂ)*χ (n:ZMod q)‖≤
      2*𝒢 N*(𝒥 q*(harmonic q:ℝ)) := by
  have hH : 0≤(harmonic q:ℝ) := by exact_mod_cast (harmonic_pos (by omega : q≠0)).le
  have hB : 0≤𝒥 q*(harmonic q:ℝ) := mul_nonneg (𝒾 _) hH
  have h:=monotone_weighted_prefix_bound (fun n=>χ (n:ZMod q)) (fun n:ℕ=>𝒢 n)
    log_nat_monotone (by simp) hB N (fun n _ => by
      rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) n]
      exact primitive_polya_vinogradov hq hχ n)
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_nat_monotone (𝖗 N 1)) (by norm_num)) hB)
theorem primitive_typeI_log_bound {q : ℕ} (hq : 1<q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (X D : ℕ) (a : ℕ→ℂ) :
    ‖∑ d∈𝒪 1 D,a d*χ (d:ZMod q)*
      (∑ n∈𝒰 (X/d+1),(𝒢 n:ℂ)*χ (n:ZMod q))‖≤
      (∑ d∈𝒪 1 D,‖a d‖)*
        (2*𝒢 (X+1:ℕ)*(𝒥 q*(harmonic q:ℝ))) := by
  calc
    _ ≤ ∑ d∈𝒪 1 D,‖a d*χ (d:ZMod q)*
      (∑ n∈𝒰 (X/d+1),(𝒢 n:ℂ)*χ (n:ZMod q))‖ := norm_sum_le _ _
    _ ≤ ∑ d∈𝒪 1 D,‖a d‖*(2*𝒢 (X+1:ℕ)*(𝒥 q*(harmonic q:ℝ))) := by
      apply 𝒬 
      intro d _
      rw [norm_mul,norm_mul]
      apply mul_le_mul
      · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
      · exact (primitive_log_character_bound hq hχ _).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (log_nat_monotone (𝔐 (𝔃 X d) 1)) (by norm_num))
            (mul_nonneg (𝒾 _) (by exact_mod_cast (harmonic_pos (by omega : q≠0)).le)))
      · exact norm_nonneg _
      · exact norm_nonneg _
    _ = _ := by rw [𝓚 ]
theorem primitive_typeI_bound {q : ℕ} (hq : 1<q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (X D : ℕ) (a : ℕ→ℂ) :
    ‖∑ d∈𝒪 1 D,a d*χ (d:ZMod q)*
      (∑ n∈𝒰 (X/d+1),χ (n:ZMod q))‖≤
      (∑ d∈𝒪 1 D,‖a d‖)*(𝒥 q*(harmonic q:ℝ)) := by
  calc
    _ ≤ ∑ d∈𝒪 1 D,‖a d*χ (d:ZMod q)*
      (∑ n∈𝒰 (X/d+1),χ (n:ZMod q))‖ := norm_sum_le _ _
    _ ≤ ∑ d∈𝒪 1 D,‖a d‖*(𝒥 q*(harmonic q:ℝ)) := by
      apply 𝒬 
      intro d _
      rw [norm_mul,norm_mul]
      apply mul_le_mul
      · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
      · rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) (X/d+1)]
        exact primitive_polya_vinogradov hq hχ (X/d+1)
      · exact norm_nonneg _
      · exact norm_nonneg _
    _ = _ := by rw [𝓚 ]
noncomputable def sequenceSize {N : ℕ} (a : Fin N→ℂ) : ℝ :=
  𝒥 (∑ n:Fin N,‖a n‖^2)
theorem sequenceSize_nonneg {N : ℕ} (a : Fin N→ℂ) : 0 ≤ sequenceSize a := 𝒾 _
theorem sequenceSize_sq {N : ℕ} (a : Fin N→ℂ) :
    sequenceSize a^2=∑ n:Fin N,‖a n‖^2 := 𝓌 (𝓐 (fun _ _=>sq_nonneg _))
noncomputable def sequenceMask {N : ℕ} (p : Fin N→Prop) (a : Fin N→ℂ) : Fin N→ℂ :=
  fun n=>if p n then a n else 0
theorem sequenceMask_size_le {N : ℕ} (p : Fin N→Prop) (a : Fin N→ℂ) :
    sequenceSize (sequenceMask p a) ≤ sequenceSize a := by
  apply 𝓢 
  apply 𝒬 
  intro n _
  dsimp [sequenceMask]
  split <;> simp
theorem sequenceMask_size_partition {N : ℕ} (p : Fin N→Prop) (a : Fin N→ℂ) :
    sequenceSize (sequenceMask p a)^2+sequenceSize (sequenceMask (fun n=>¬p n) a)^2=
      sequenceSize a^2 := by
  rw [sequenceSize_sq,sequenceSize_sq,sequenceSize_sq,←𝓊 ]
  apply 𝒦 rfl
  intro n _
  by_cases h:p n <;> simp [sequenceMask,h]
theorem sequenceMask_cauchy {M N : ℕ} (p : Fin M→Prop) (r : Fin N→Prop)
    (a : Fin M→ℂ) (b : Fin N→ℂ) :
    sequenceSize (sequenceMask p a)*sequenceSize (sequenceMask r b)+
      sequenceSize (sequenceMask (fun m=>¬p m) a)*sequenceSize (sequenceMask (fun n=>¬r n) b) ≤
      sequenceSize a*sequenceSize b := by
  have h:=ģ (𝓀 : Finset Bool)
    (fun z=>if z then sequenceSize (sequenceMask p a) else sequenceSize (sequenceMask (fun m=>¬p m) a))
    (fun z=>if z then sequenceSize (sequenceMask r b) else sequenceSize (sequenceMask (fun n=>¬r n) b))
  simp at h
  rw [sequenceMask_size_partition,sequenceMask_size_partition,←mul_pow] at h
  exact (sq_le_sq₀ (add_nonneg (mul_nonneg (sequenceSize_nonneg _) (sequenceSize_nonneg _))
    (mul_nonneg (sequenceSize_nonneg _) (sequenceSize_nonneg _))) (mul_nonneg (sequenceSize_nonneg a) (sequenceSize_nonneg b))).mp h
noncomputable def sieveBilinearConstant (Q M N : ℕ) : ℝ :=
  𝒥 ((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*
    𝒥 ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))
theorem sieveBilinearConstant_nonneg (Q M N : ℕ) : 0 ≤ sieveBilinearConstant Q M N := by
  unfold sieveBilinearConstant
  positivity
theorem bilinear_primitive_mean_le (Q M N : ℕ) (a : Fin M→ℂ) (b : Fin N→ℂ) :
    primitiveCharacterMean Q (fun _ χ=>‖sequenceCharacterSum a χ*sequenceCharacterSum b χ‖) ≤
      sieveBilinearConstant Q M N*sequenceSize a*sequenceSize b := by
  have h:=bilinear_multiplicative_large_sieve Q M N a b
  have hH : 0 ≤ (harmonic (Q^2):ℝ) := by
    by_cases hh:Q=0
    · simp [hh]
    · exact_mod_cast (harmonic_pos (pow_ne_zero 2 hh)).le
  have hM : 0 ≤ (M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ) := by positivity
  have hN : 0 ≤ (N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ) := by positivity
  have he : (sieveBilinearConstant Q M N*sequenceSize a*sequenceSize b)^2=
      (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
      (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)) := by
    rw [mul_pow,mul_pow,sequenceSize_sq,sequenceSize_sq]
    unfold sieveBilinearConstant
    rw [mul_pow,𝓌 hM,𝓌 hN]
    ring
  rw [←he] at h
  exact (sq_le_sq₀ (primitiveCharacterMean_nonneg _ (fun _ _=>norm_nonneg _))
    (mul_nonneg (mul_nonneg (sieveBilinearConstant_nonneg _ _ _) (sequenceSize_nonneg _))
      (sequenceSize_nonneg _))).mp h
theorem primitiveCharacterMean_mono {Q : ℕ}
    {f g : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ}
    (h : ∀ q χ,f q χ ≤ g q χ) : primitiveCharacterMean Q f ≤ primitiveCharacterMean Q g := by
  apply 𝒬 
  intro q _
  exact mul_le_mul_of_nonneg_left (𝒬 (fun χ _=>h q χ)) (by positivity)
theorem primitiveCharacterMean_add {Q : ℕ}
    (f g : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) :
    primitiveCharacterMean Q (fun q χ=>f q χ+g q χ)=
      primitiveCharacterMean Q f+primitiveCharacterMean Q g := by
  simp only [primitiveCharacterMean,𝓊 ,mul_add]
noncomputable def triangularCharacterSum {q M N : ℕ} (a : Fin M→ℂ) (b : Fin N→ℂ)
    (t : Fin M→ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ m:Fin M,∑ n:Fin N,if n.val<t m then a m*b n*χ (m.val:ZMod q)*χ (n.val:ZMod q) else 0
theorem triangularCharacterSum_split {q M N : ℕ} (a : Fin M→ℂ) (b : Fin N→ℂ)
    (t : Fin M→ℕ) (χ : DirichletCharacter ℂ q) (H : ℕ) :
    triangularCharacterSum a b t χ=
      triangularCharacterSum (sequenceMask (fun m=>t m ≤ H) a) (sequenceMask (fun n=>n.val<H) b) t χ+
      sequenceCharacterSum (sequenceMask (fun m=>¬t m ≤ H) a) χ*
        sequenceCharacterSum (sequenceMask (fun n=>n.val<H) b) χ+
      triangularCharacterSum (sequenceMask (fun m=>¬t m ≤ H) a) (sequenceMask (fun n=>¬n.val<H) b) t χ := by
  unfold triangularCharacterSum sequenceCharacterSum
  rw [𝓚 ]
  simp only [𝒽 ,←𝓊 ]
  apply 𝒦 rfl
  intro m _
  apply 𝒦 rfl
  intro n _
  by_cases hm:t m ≤ H <;> by_cases hn:n.val<H <;> by_cases ht:n.val<t m <;>
    simp [sequenceMask,hm,hn,ht] <;> (try omega) ; ring
theorem triangularCharacterSum_single {q M N L : ℕ} (a : Fin M→ℂ) (b : Fin N→ℂ)
    (t : Fin M→ℕ) (χ : DirichletCharacter ℂ q) (hb : ∀ n,b n≠0→n.val=L) :
    triangularCharacterSum a b t χ=
      sequenceCharacterSum (sequenceMask (fun m=>L<t m) a) χ*sequenceCharacterSum b χ := by
  unfold triangularCharacterSum sequenceCharacterSum
  rw [𝓚 ]
  simp only [𝒽 ]
  apply 𝒦 rfl
  intro m _
  apply 𝒦 rfl
  intro n _
  by_cases hn:b n=0
  · simp [hn,sequenceMask]
  · have he:=hb n hn
    by_cases ht:L<t m <;> simp [sequenceMask,he,ht] ; ring
theorem triangular_primitive_mean_dyadic (Q M N k L : ℕ) (a : Fin M→ℂ) (b : Fin N→ℂ)
    (t : Fin M→ℕ) (hb : ∀ n,b n≠0→L ≤ n.val ∧ n.val<L+2^k) :
    primitiveCharacterMean Q (fun _ χ=>‖triangularCharacterSum a b t χ‖) ≤
      ((k:ℝ)+1)*sieveBilinearConstant Q M N*sequenceSize a*sequenceSize b := by
  induction k generalizing L a b with
  | zero =>
    have he (q:Fin Q) (χ : DirichletCharacter ℂ (q.val+1)) :=
      triangularCharacterSum_single a b t χ (fun n hn=>by have h:=hb n hn; simpa using (by omega : n.val=L))
    simp only [he,𝔯 ,zero_add,one_mul]
    exact (bilinear_primitive_mean_le Q M N _ _).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sequenceMask_size_le _ _) (sieveBilinearConstant_nonneg _ _ _))
        (sequenceSize_nonneg _))
  | succ k ih =>
    let H:=L+2^k
    let p : Fin M→Prop := fun m=>t m ≤ H
    let r : Fin N→Prop := fun n=>n.val<H
    let a₀:=sequenceMask p a
    let a₁:=sequenceMask (fun m=>¬p m) a
    let b₀:=sequenceMask r b
    let b₁:=sequenceMask (fun n=>¬r n) b
    have hb₀ : ∀ n,b₀ n≠0→L ≤ n.val ∧ n.val<L+2^k := by
      intro n hn
      have hn' : b n≠0 ∧ n.val<H := by
        dsimp [b₀,sequenceMask,r] at hn
        split at hn <;> simp_all
      exact ⟨(hb n hn'.1).1,hn'.2⟩
    have hb₁ : ∀ n,b₁ n≠0→H ≤ n.val ∧ n.val<H+2^k := by
      intro n hn
      have hn' : b n≠0 ∧ ¬n.val<H := by
        dsimp [b₁,sequenceMask,r] at hn
        split at hn <;> simp_all
      have h:=hb n hn'.1
      simp only [pow_succ] at h
      dsimp [H]
      omega
    have hsplit := primitiveCharacterMean_mono (Q:=Q)
      (f:=fun _ χ=>‖triangularCharacterSum a b t χ‖)
      (g:=fun _ χ=>‖triangularCharacterSum a₀ b₀ t χ‖+
        ‖sequenceCharacterSum a₁ χ*sequenceCharacterSum b₀ χ‖+
        ‖triangularCharacterSum a₁ b₁ t χ‖) (fun _ χ=>by
          rw [triangularCharacterSum_split a b t χ H]
          exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
    rw [primitiveCharacterMean_add,primitiveCharacterMean_add] at hsplit
    have h0:=ih L a₀ b₀ hb₀
    have h1:=ih H a₁ b₁ hb₁
    have hR:=bilinear_primitive_mean_le Q M N a₁ b₀
    have hpair:=sequenceMask_cauchy p r a b
    have hcross : sequenceSize a₁*sequenceSize b₀ ≤ sequenceSize a*sequenceSize b :=
      mul_le_mul (sequenceMask_size_le _ _) (sequenceMask_size_le _ _)
        (sequenceSize_nonneg _) (sequenceSize_nonneg _)
    have hC:=sieveBilinearConstant_nonneg Q M N
    have hk : 0 ≤ (k:ℝ)+1 := by positivity
    have hp:=mul_le_mul_of_nonneg_left hpair (mul_nonneg hk hC)
    have hc:=mul_le_mul_of_nonneg_left hcross hC
    change sequenceSize a₀*sequenceSize b₀+sequenceSize a₁*sequenceSize b₁ ≤ _ at hpair
    change ((k:ℝ)+1)*sieveBilinearConstant Q M N*
      (sequenceSize a₀*sequenceSize b₀+sequenceSize a₁*sequenceSize b₁) ≤ _ at hp
    push_cast
    nlinarith only [hsplit,h0,h1,hR,hp,hc]
theorem triangular_primitive_mean_le (Q M N k : ℕ) (hk : N ≤ 2^k)
    (a : Fin M→ℂ) (b : Fin N→ℂ) (t : Fin M→ℕ) :
    primitiveCharacterMean Q (fun _ χ=>‖triangularCharacterSum a b t χ‖) ≤
      ((k:ℝ)+1)*sieveBilinearConstant Q M N*sequenceSize a*sequenceSize b := by
  apply triangular_primitive_mean_dyadic Q M N k 0 a b t
  intro n _
  exact ⟨𝓿 _,by simpa only [zero_add] using n.isLt.trans_le hk⟩
theorem sum_divisorsAntidiagonal_hyperbola (X : ℕ) (F : ℕ→ℕ→ℂ) :
    (∑ n∈𝒪 1 X,∑ p∈n.divisorsAntidiagonal,F p.1 p.2)=
      ∑ d∈𝒪 1 X,∑ m∈𝒪 1 (X/d),F d m := by
  rw [𝕨 ,𝕨 ]
  apply 𝕸 (fun x _ => (⟨x.2.1,x.2.2⟩ : (d:ℕ)×ℕ))
  · rintro ⟨n,d,m⟩ hx
    obtain ⟨hn,hdm⟩:=𝓆.mp hx
    obtain ⟨hn1,hnX⟩:=𝒳.mp hn
    obtain ⟨hdm,hn0⟩:=𝓓.mp hdm
    dsimp only at hn1 hnX hdm hn0
    have hd : 0 < d := by
      by_contra hh
      have he : d=0 := by omega
      simp only [he,zero_mul] at hdm
      omega
    have hm : 0 < m := by
      by_contra hh
      have he : m=0 := by omega
      simp only [he,mul_zero] at hdm
      omega
    exact 𝓆.mpr ⟨𝒳.mpr ⟨hd,by nlinarith⟩,
      𝒳.mpr ⟨hm,(𝔩 hd).mpr (by nlinarith)⟩⟩
  · rintro ⟨n,d,m⟩ hx ⟨n',d',m'⟩ hy he
    have hv:(d,m)=(d',m'):=by simpa using congrArg (fun x:(d:ℕ)×ℕ=>(x.1,x.2)) he
    have hd:d=d':=congrArg Prod.fst hv
    have hm:m=m':=congrArg Prod.snd hv
    have hn: d*m = n := (𝓓.mp (𝓆.mp hx).2).1
    have hn': d'*m' = n' := (𝓓.mp (𝓆.mp hy).2).1
    subst d'; subst m'
    have hnn:n=n':=hn.symm.trans hn'
    cases hnn; rfl
  · rintro ⟨d,m⟩ hy
    obtain ⟨hd,hm⟩:=𝓆.mp hy
    obtain ⟨hd1,hdX⟩:=𝒳.mp hd
    obtain ⟨hm1,hmX⟩:=𝒳.mp hm
    refine ⟨⟨d*m,(d,m)⟩,?_,rfl⟩
    exact 𝓆.mpr ⟨𝒳.mpr ⟨by nlinarith,
      by have h: m*d ≤ X:=(𝔩 hd1).mp hmX; nlinarith⟩,
      𝓓.mpr ⟨rfl,by positivity⟩⟩
  · intro x _; rfl
noncomputable def arithmeticCharacterSum {q : ℕ} (X : ℕ) (f : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n∈𝒪 1 X,(f n:ℂ)*χ (n:ZMod q)
theorem arithmeticCharacterSum_convolution {q : ℕ} (X : ℕ)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f*g) χ=
      ∑ d∈𝒪 1 X,(f d:ℂ)*χ (d:ZMod q)*
        (∑ m∈𝒪 1 (X/d),(g m:ℂ)*χ (m:ZMod q)) := by
  unfold arithmeticCharacterSum
  calc
    _ = ∑ n∈𝒪 1 X,∑ p∈n.divisorsAntidiagonal,
        (f p.1:ℂ)*χ (p.1:ZMod q)*((g p.2:ℂ)*χ (p.2:ZMod q)) := by
      apply 𝒦 rfl
      intro n _
      rw [𝓛 ]
      push_cast
      rw [𝓚 ]
      apply 𝒦 rfl
      intro p hp
      have he: p.1*p.2=n := (𝓓.mp hp).1
      rw [←he,𝔸 ,map_mul]
      ring
    _ = _ := by
      rw [sum_divisorsAntidiagonal_hyperbola X (fun d m=>(f d:ℂ)*χ (d:ZMod q)*((g m:ℂ)*χ (m:ZMod q)))]
      simp only [𝒽 ,mul_assoc]
@[simp] theorem arithmeticCharacterSum_add {q : ℕ} (X : ℕ)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f+g) χ=arithmeticCharacterSum X f χ+arithmeticCharacterSum X g χ := by
  simp [arithmeticCharacterSum,𝖁 ,add_mul,𝓊 ]
@[simp] theorem arithmeticCharacterSum_sub {q : ℕ} (X : ℕ)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f-g) χ=arithmeticCharacterSum X f χ-arithmeticCharacterSum X g χ := by
  unfold arithmeticCharacterSum
  rw [←𝔡 ]
  apply 𝒦 rfl
  intro n _
  change ((f n-g n:ℝ):ℂ)*χ (n:ZMod q)=_
  push_cast
  ring
theorem vaughan_character_identity {q : ℕ} (X U V : ℕ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X 𝒜 χ=
      arithmeticCharacterSum X (arithmeticCutoff U 𝒜 ) χ+
      arithmeticCharacterSum X (arithmeticCutoff V 𝒞 *𝓸 ) χ-
      arithmeticCharacterSum X (arithmeticCutoff V 𝒞 *
        arithmeticCutoff U 𝒜 *𝒲 ) χ+
      arithmeticCharacterSum X ((𝒞 -arithmeticCutoff V 𝒞 )*
        vaughanSecondCoefficient U) χ := by
  have h:=congrArg (fun f=>arithmeticCharacterSum X f χ) (vaughan_identity U V)
  simpa only [arithmeticCharacterSum_add,arithmeticCharacterSum_sub,vaughanSecondCoefficient,mul_assoc] using h
end LargePrimeGaps
end OAI
-- VaughanBounds
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
theorem sequenceSize_le_of_norm_le {N : ℕ} (a : Fin N→ℂ) {A : ℝ}
    (hA : 0 ≤ A) (ha : ∀ n,‖a n‖ ≤ A) : sequenceSize a ≤ 𝒥 N*A := by
  have hh : sequenceSize a^2 ≤ (N:ℝ)*A^2 := by
    rw [sequenceSize_sq]
    calc
      _ ≤ ∑ _n:Fin N,A^2 := 𝒬 (fun n _=>pow_le_pow_left₀ (norm_nonneg _) (ha n) 2)
      _ = _ := by simp
  have hs : (𝒥 (N:ℝ))^2=(N:ℝ) := 𝓌 (𝒯 _)
  apply (sq_le_sq₀ (sequenceSize_nonneg _) (mul_nonneg (𝒾 _) hA)).mp
  simpa only [mul_pow,hs] using hh
noncomputable def vaughanFirstSequence (V M : ℕ) : Fin M→ℂ :=
  fun m=>if V < m.val then (𝒞 m.val:ℂ) else 0
noncomputable def vaughanSecondSequence (U N : ℕ) : Fin N→ℂ :=
  fun n=>(vaughanSecondCoefficient U n.val:ℂ)
theorem vaughanFirstSequence_norm_le (V M : ℕ) (m : Fin M) :
    ‖vaughanFirstSequence V M m‖ ≤ 1 := by
  unfold vaughanFirstSequence
  split_ifs
  · rw [Ć ]
    exact_mod_cast (𝓱 (n:=m.val))
  · simp
theorem vaughanFirstSequence_size_le (V M : ℕ) :
    sequenceSize (vaughanFirstSequence V M) ≤ 𝒥 M := by
  simpa only [mul_one] using sequenceSize_le_of_norm_le (vaughanFirstSequence V M)
    zero_le_one (vaughanFirstSequence_norm_le V M)
theorem vaughanSecondSequence_norm_le (U N : ℕ) (n : Fin N) :
    ‖vaughanSecondSequence U N n‖ ≤ 𝒢 N := by
  rw [vaughanSecondSequence,𝒴 ,𝒱 ,
    abs_of_nonneg (vaughanSecondCoefficient_nonneg _ _)]
  exact (vaughanSecondCoefficient_le_log _ _).trans (log_nat_monotone n.isLt.le)
theorem vaughanSecondSequence_size_le (U N : ℕ) :
    sequenceSize (vaughanSecondSequence U N) ≤ 𝒥 N*𝒢 N := by
  apply sequenceSize_le_of_norm_le _ _ (vaughanSecondSequence_norm_le U N)
  simpa using log_nat_monotone (𝓿 N)
theorem vaughan_typeII_block_mean (Q X U V M N k : ℕ) (hk : N ≤ 2^k)
    (p : Fin M→Prop) (r : Fin N→Prop) :
    primitiveCharacterMean Q (fun _ χ=>‖triangularCharacterSum
      (sequenceMask p (vaughanFirstSequence V M))
      (sequenceMask r (vaughanSecondSequence U N)) (fun m=>X/m.val+1) χ‖) ≤
      ((k:ℝ)+1)*sieveBilinearConstant Q M N*𝒥 M*(𝒥 N*𝒢 N) := by
  have h:=triangular_primitive_mean_le Q M N k hk
    (sequenceMask p (vaughanFirstSequence V M))
    (sequenceMask r (vaughanSecondSequence U N)) (fun m=>X/m.val+1)
  apply h.trans
  have hC : 0 ≤ ((k:ℝ)+1)*sieveBilinearConstant Q M N :=
    mul_nonneg (by positivity) (sieveBilinearConstant_nonneg _ _ _)
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left
      ((sequenceMask_size_le _ _).trans (vaughanFirstSequence_size_le _ _)) hC
  · exact (sequenceMask_size_le _ _).trans (vaughanSecondSequence_size_le _ _)
  · exact sequenceSize_nonneg _
  · exact mul_nonneg hC (𝒾 _)
theorem sum_Icc_one_eq_range_of_zero {E : Type*} [AddCommMonoid E]
    (F : ℕ→E) (hF : F 0=0) (N : ℕ) :
    (∑ n∈𝒪 1 N,F n)=∑ n∈𝒰 (N+1),F n := by
  apply 𝔰 
  · intro n hn
    have h:=𝒳.mp hn
    exact 𝓔.mpr (by omega)
  · intro n hn hn'
    have h:=𝓔.mp hn
    have hh:¬(1 ≤ n ∧ n ≤ N):=by simpa using hn'
    have he:n=0:=by omega
    simpa [he] using hF
theorem sum_range_filter_prefix {E : Type*} [AddCommMonoid E]
    (F : ℕ→E) {N K : ℕ} (hK : K ≤ N) :
    (∑ n∈𝒰 (N+1),if n<K+1 then F n else 0)=
      ∑ n∈𝒰 (K+1),F n := by
  rw [←𝓡 ]
  congr 1
  ext n
  simp only [𝒹 ,𝓔 ]
  omega
theorem arithmeticCharacterSum_convolution_triangular {q : ℕ} (X : ℕ)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f*g) χ=
      triangularCharacterSum (fun m:Fin (X+1)=>(f m.val:ℂ))
        (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ := by
  rw [arithmeticCharacterSum_convolution]
  rw [sum_Icc_one_eq_range_of_zero (fun d=>(f d:ℂ)*χ (d:ZMod q)*
    (∑ m∈𝒪 1 (X/d),(g m:ℂ)*χ (m:ZMod q))) (by simp)]
  have he : triangularCharacterSum (fun m:Fin (X+1)=>(f m.val:ℂ))
      (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ=
      ∑ m∈𝒰 (X+1),∑ n∈𝒰 (X+1),
        if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0 := by
    unfold triangularCharacterSum
    trans ∑ m:Fin (X+1),∑ n∈𝒰 (X+1),
      if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
    · apply 𝒦 rfl
      intro m _
      exact Fin.sum_univ_eq_sum_range (fun n:ℕ=>
        if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) _
    · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈𝒰 (X+1),
        if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
  rw [he]
  apply 𝒦 rfl
  intro m _
  rw [sum_Icc_one_eq_range_of_zero (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
  rw [←sum_range_filter_prefix (fun n=>(g n:ℂ)*χ (n:ZMod q)) (𝔃 X m)]
  rw [𝒽 ]
  apply 𝒦 rfl
  intro n _
  split_ifs <;> ring
theorem vaughan_typeII_exact {q : ℕ} (X U V : ℕ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X
      ((𝒞 -arithmeticCutoff V 𝒞 )*
        vaughanSecondCoefficient U) χ=
      triangularCharacterSum (vaughanFirstSequence V (X+1))
        (vaughanSecondSequence U (X+1)) (fun m=>X/m.val+1) χ := by
  rw [arithmeticCharacterSum_convolution_triangular]
  congr 1
  funext m
  change (((𝒞 m.val:ℝ)-
    (if m.val ≤ V then (𝒞 m.val:ℝ) else 0):ℝ):ℂ)=_
  by_cases hm:m.val ≤ V
  · simp [vaughanFirstSequence,hm,not_lt_of_ge hm]
  · simp [vaughanFirstSequence,hm,lt_of_not_ge hm]
noncomputable def arithmeticL1 (X : ℕ) (f : ArithmeticFunction ℝ) : ℝ :=
  ∑ n∈𝒪 1 X,|f n|
theorem arithmeticCharacterSum_le_l1 {q : ℕ} (X : ℕ)
    (f : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    ‖arithmeticCharacterSum X f χ‖ ≤ arithmeticL1 X f := by
  apply (norm_sum_le _ _).trans
  apply 𝒬 
  intro n _
  rw [norm_mul,𝒴 ,𝒱 ]
  exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)
theorem arithmeticL1_cutoff_le (X D : ℕ) (f : ArithmeticFunction ℝ) {A : ℝ}
    (hA : 0 ≤ A) (hf : ∀ n∈𝒪 1 D,|f n| ≤ A) :
    arithmeticL1 X (arithmeticCutoff D f) ≤ (D:ℝ)*A := by
  have he : arithmeticL1 X (arithmeticCutoff D f)=
      ∑ n∈(𝒪 1 X).filter (fun n=>n ≤ D),|f n| := by
    simp only [arithmeticL1,arithmeticCutoff_apply,𝓡 ]
    apply 𝒦 rfl
    intro n _
    split_ifs <;> simp
  rw [he]
  have hs : (𝒪 1 X).filter (fun n=>n ≤ D) ⊆ 𝒪 1 D := by
    intro n hn
    obtain ⟨hn,hnD⟩:=𝒹.mp hn
    exact 𝒳.mpr ⟨(𝒳.mp hn).1,hnD⟩
  calc
    _ ≤ ∑ _n∈(𝒪 1 X).filter (fun n=>n ≤ D),A :=
      𝒬 (fun n hn=>hf n (hs hn))
    _ = (((𝒪 1 X).filter (fun n=>n ≤ D)).card:ℝ)*A := by simp
    _ ≤ (D:ℝ)*A := by
      apply mul_le_mul_of_nonneg_right _ hA
      exact_mod_cast (by simpa using ĳ hs)
theorem arithmeticCharacterSum_log_convolution_bound {q : ℕ} (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (X : ℕ) (f : ArithmeticFunction ℝ) :
    ‖arithmeticCharacterSum X (f*𝓸 ) χ‖ ≤
      arithmeticL1 X f*(2*𝒢 (X+1:ℕ)*(𝒥 q*(harmonic q:ℝ))) := by
  rw [arithmeticCharacterSum_convolution]
  have he (d : ℕ) : (∑ n∈𝒪 1 (X/d),
      (𝓸 n:ℂ)*χ (n:ZMod q))=
      ∑ n∈𝒰 (X/d+1),(𝒢 n:ℂ)*χ (n:ZMod q) := by
    exact sum_Icc_one_eq_range_of_zero _ (by simp) _
  simp only [he]
  have h:=primitive_typeI_log_bound hq hχ X X (fun d=>(f d:ℂ))
  simpa only [arithmeticL1,𝒴 ,𝒱 ] using h
theorem arithmeticCharacterSum_zeta_convolution_bound {q : ℕ} (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (X : ℕ) (f : ArithmeticFunction ℝ) :
    ‖arithmeticCharacterSum X (f*(𝒲 :ArithmeticFunction ℝ)) χ‖ ≤
      arithmeticL1 X f*(𝒥 q*(harmonic q:ℝ)) := by
  rw [arithmeticCharacterSum_convolution]
  have he (d : ℕ) : (∑ n∈𝒪 1 (X/d),
      ((𝒲 :ArithmeticFunction ℝ) n:ℂ)*χ (n:ZMod q))=
      ∑ n∈𝒰 (X/d+1),χ (n:ZMod q) := by
    trans ∑ n∈𝒪 1 (X/d),χ (n:ZMod q)
    · apply 𝒦 rfl
      intro n hn
      have hn0:n≠0:=by have h:=(𝒳.mp hn).1; omega
      simp [𝕽 ,𝔛 hn0]
    · exact sum_Icc_one_eq_range_of_zero _ (by simpa using χ.map_zero' (by omega)) _
  simp only [he]
  have h:=primitive_typeI_bound hq hχ X X (fun d=>(f d:ℂ))
  simpa only [arithmeticL1,𝒴 ,𝒱 ] using h
theorem arithmeticCutoff_mul_support (U V n : ℕ) (f g : ArithmeticFunction ℝ)
    (hn : U*V < n) : (arithmeticCutoff U f*arithmeticCutoff V g) n=0 := by
  rw [𝓛 ]
  apply 𝔂 
  intro p hp
  have he:p.1*p.2=n:=(𝓓.mp hp).1
  by_cases h1:p.1 ≤ U
  · by_cases h2:p.2 ≤ V
    · have h:=𝖋 h1 h2
      omega
    · simp [arithmeticCutoff_apply,h2]
  · simp [arithmeticCutoff_apply,h1]
theorem vaughanShortCoefficient_abs_le (U V n : ℕ) :
    |(arithmeticCutoff V (𝒞 :ArithmeticFunction ℝ)*
      arithmeticCutoff U 𝒜 ) n| ≤ 𝒢 n := by
  rw [𝓛 ]
  calc
    _ ≤ ∑ p∈n.divisorsAntidiagonal,
        |arithmeticCutoff V (𝒞 :ArithmeticFunction ℝ) p.1*
          arithmeticCutoff U 𝒜 p.2| := Ĵ _ _
    _ ≤ ∑ p∈n.divisorsAntidiagonal,𝒜 p.2 := by
      apply 𝒬 
      intro p _
      rw [abs_mul]
      have hm: |arithmeticCutoff V (𝒞 :ArithmeticFunction ℝ) p.1| ≤ 1 := by
        rw [arithmeticCutoff_apply]
        split_ifs
        · rw [𝔞 ]
          exact_mod_cast (𝓱 (n:=p.1))
        · simp
      have hl: |arithmeticCutoff U 𝒜 p.2| ≤
          𝒜 p.2 := by
        rw [arithmeticCutoff_apply]
        split_ifs
        · exact (abs_of_nonneg 𝒸 ).le
        · simp
      exact (mul_le_mul hm hl (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by
      rw [Nat.sum_divisorsAntidiagonal' (fun _ d=>𝒜 d),
        𝓵 ]
theorem arithmeticCutoff_eq_of_support (D : ℕ) (f : ArithmeticFunction ℝ)
    (hf : ∀ n,D<n→f n=0) : arithmeticCutoff D f=f := by
  ext n
  by_cases hn:n ≤ D
  · simp [arithmeticCutoff_apply,hn]
  · simp [arithmeticCutoff_apply,hn,hf n (lt_of_not_ge hn)]
theorem vonMangoldt_cutoff_l1 (X U : ℕ) :
    arithmeticL1 X (arithmeticCutoff U 𝒜 ) ≤ (U:ℝ)*𝒢 U := by
  apply arithmeticL1_cutoff_le
  · simpa using log_nat_monotone (𝓿 U)
  · intro n hn
    rw [abs_of_nonneg 𝒸 ]
    exact 𝔗.trans (log_nat_monotone (𝒳.mp hn).2)
theorem moebius_cutoff_l1 (X V : ℕ) :
    arithmeticL1 X (arithmeticCutoff V (𝒞 :ArithmeticFunction ℝ)) ≤ V := by
  have h:=arithmeticL1_cutoff_le X V (𝒞 :ArithmeticFunction ℝ)
    zero_le_one (fun n _=>by
      rw [𝔞 ]
      exact_mod_cast (𝓱 (n:=n)))
  simpa only [mul_one] using h
theorem vaughanShortCoefficient_l1 (X U V : ℕ) :
    arithmeticL1 X (arithmeticCutoff V (𝒞 :ArithmeticFunction ℝ)*
      arithmeticCutoff U 𝒜 ) ≤ (V*U:ℕ)*𝒢 (V*U:ℕ) := by
  let f:=arithmeticCutoff V (𝒞 :ArithmeticFunction ℝ)*
    arithmeticCutoff U 𝒜 
  have he : arithmeticCutoff (V*U) f=f :=
    arithmeticCutoff_eq_of_support _ _ (fun n hn=>arithmeticCutoff_mul_support V U n _ _ hn)
  change arithmeticL1 X f ≤ _
  rw [←he]
  apply arithmeticL1_cutoff_le
  · simpa using log_nat_monotone (𝓿 (V*U))
  · intro n hn
    exact (vaughanShortCoefficient_abs_le U V n).trans (log_nat_monotone (𝒳.mp hn).2)
theorem primitive_vaughan_bound {q : ℕ} (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (X U V : ℕ) :
    ‖arithmeticCharacterSum X 𝒜 χ‖ ≤
      (U:ℝ)*𝒢 U+
      (V:ℝ)*(2*𝒢 (X+1:ℕ)*(𝒥 q*(harmonic q:ℝ)))+
      ((V*U:ℕ)*𝒢 (V*U:ℕ))*(𝒥 q*(harmonic q:ℝ))+
      ‖triangularCharacterSum (vaughanFirstSequence V (X+1))
        (vaughanSecondSequence U (X+1)) (fun m=>X/m.val+1) χ‖ := by
  have hH : 0 ≤ (harmonic q:ℝ) := by exact_mod_cast (harmonic_pos (by omega : q≠0)).le
  have hK : 0 ≤ 𝒥 q*(harmonic q:ℝ) := mul_nonneg (𝒾 _) hH
  have hL : 0 ≤ (2:ℝ)*𝒢 (X+1:ℕ)*(𝒥 q*(harmonic q:ℝ)) :=
    mul_nonneg (mul_nonneg (by norm_num) (𝔑 (by exact_mod_cast (show 1 ≤ X+1 by omega)))) hK
  have h0 := (arithmeticCharacterSum_le_l1 X (arithmeticCutoff U 𝒜 ) χ).trans
    (vonMangoldt_cutoff_l1 X U)
  have h1 := (arithmeticCharacterSum_log_convolution_bound hq hχ X
    (arithmeticCutoff V (𝒞 :ArithmeticFunction ℝ))).trans
      (mul_le_mul_of_nonneg_right (moebius_cutoff_l1 X V) hL)
  have h2 := (arithmeticCharacterSum_zeta_convolution_bound hq hχ X
    (arithmeticCutoff V (𝒞 :ArithmeticFunction ℝ)*
      arithmeticCutoff U 𝒜 )).trans
      (mul_le_mul_of_nonneg_right (vaughanShortCoefficient_l1 X U V) hK)
  rw [vaughan_character_identity,vaughan_typeII_exact]
  apply le_trans (norm_add_le _ _)
  apply add_le_add _ le_rfl
  apply le_trans (norm_sub_le _ _)
  apply add_le_add _ h2
  exact (norm_add_le _ _).trans (add_le_add h0 h1)
noncomputable def hyperbolaBlock {q : ℕ} (X D E : ℕ)
    (a b : ℕ→ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ m∈𝔭 D E,a m*χ (m:ZMod q)*
    (∑ n∈𝒰 (X/m+1),b n*χ (n:ZMod q))
theorem hyperbolaBlock_eq_triangle {q : ℕ} (X D E : ℕ) (hD : 0 < D)
    (a b : ℕ→ℂ) (χ : DirichletCharacter ℂ q) :
    hyperbolaBlock X D E a b χ=
      triangularCharacterSum (sequenceMask (fun m:Fin E=>D ≤ m.val) (fun m=>a m.val))
        (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ := by
  classical
  have hf : (𝒰 E).filter (fun m=>D ≤ m)=𝔭 D E := by
    ext m
    simp only [𝒹 ,𝓔 ,𝓰 ]
    omega
  have he : triangularCharacterSum
      (sequenceMask (fun m:Fin E=>D ≤ m.val) (fun m=>a m.val))
      (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ=
      ∑ m∈𝒰 E,∑ n∈𝒰 (X/D+1),
        if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0 := by
    unfold triangularCharacterSum sequenceMask
    trans ∑ m:Fin E,∑ n∈𝒰 (X/D+1),
      if n < X/m.val+1 then (if D ≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
    · apply 𝒦 rfl
      intro m _
      by_cases hm:D ≤ m.val <;>
        simpa only [hm,ite_true,ite_false] using
          (Fin.sum_univ_eq_sum_range (fun n:ℕ=>
            if n < X/m.val+1 then (if D ≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) (X/D+1))
    · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈𝒰 (X/D+1),
        if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
  rw [he]
  unfold hyperbolaBlock
  rw [←hf,𝓡 ]
  apply 𝒦 rfl
  intro m _
  by_cases hm:D ≤ m
  · simp only [hm,ite_true]
    rw [←sum_range_filter_prefix (fun n=>b n*χ (n:ZMod q)) (𝕭 hm hD)]
    rw [𝒽 ]
    apply 𝒦 rfl
    intro n _
    split_ifs <;> ring
  · simp [hm]
theorem sum_Ico_one_pow_two {A : Type*} [AddCommMonoid A] (F : ℕ→A) (k : ℕ) :
    (∑ m∈𝔭 1 (2^k),F m)=
      ∑ j∈𝒰 k,∑ m∈𝔭 (2^j) (2^(j+1)),F m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [𝕐 ,←ih,Ī ]
    · exact one_le_pow₀ (by omega)
    · exact pow_le_pow_right₀ (by omega) (𝕤 k)
theorem vaughan_hyperbolaBlock_mean (Q X U V D E k : ℕ) (hD : 0 < D)
    (hk : X/D+1 ≤ 2^k) :
    primitiveCharacterMean Q (fun _ χ=>‖hyperbolaBlock X D E
      (fun m=>if V < m then (𝒞 m:ℂ) else 0)
      (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ‖) ≤
      ((k:ℝ)+1)*sieveBilinearConstant Q E (X/D+1)*𝒥 E*
        (𝒥 ((X/D+1:ℕ):ℝ)*𝒢 ((X/D+1:ℕ):ℝ)) := by
  have h:=vaughan_typeII_block_mean Q X U V E (X/D+1) k hk
    (fun m=>D ≤ m.val) (fun _=>True)
  have hr : sequenceMask (fun _ : Fin (X/D+1)=>True)
      (vaughanSecondSequence U (X/D+1))=vaughanSecondSequence U (X/D+1) := by
    funext n
    simp [sequenceMask]
  rw [hr] at h
  have he : (fun (_q : Fin Q) (χ : DirichletCharacter ℂ (_q.val+1))=>‖hyperbolaBlock X D E
      (fun m=>if V < m then (𝒞 m:ℂ) else 0)
      (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ‖)=
      (fun (_q : Fin Q) (χ : DirichletCharacter ℂ (_q.val+1))=>‖triangularCharacterSum
        (sequenceMask (fun m:Fin E=>D ≤ m.val) (vaughanFirstSequence V E))
        (vaughanSecondSequence U (X/D+1)) (fun m=>X/m.val+1) χ‖) := by
    funext q χ
    rw [hyperbolaBlock_eq_triangle X D E hD]
    rfl
  rw [he]
  exact h
theorem hyperbolaBlock_extend {q : ℕ} (X E : ℕ) (hE : X+1 ≤ E)
    (a b : ℕ→ℂ) (hb : b 0=0) (χ : DirichletCharacter ℂ q) :
    hyperbolaBlock X 1 (X+1) a b χ=hyperbolaBlock X 1 E a b χ := by
  unfold hyperbolaBlock
  apply 𝔰 
  · intro m hm
    exact 𝓰.mpr ⟨(𝓰.mp hm).1,
      ((𝓰.mp hm).2).trans_le hE⟩
  · intro m hm hm'
    have hx : X < m := by
      have h:=𝓰.mp hm
      have hh : ¬(1 ≤ m ∧ m < X+1) := by simpa only [𝓰 ] using hm'
      omega
    simp [Nat.div_eq_of_lt hx,hb]
theorem arithmeticCharacterSum_convolution_dyadic {q : ℕ} (X k : ℕ)
    (hk : X+1 ≤ 2^k) (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f*g) χ=
      ∑ j∈𝒰 k,hyperbolaBlock X (2^j) (2^(j+1))
        (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ := by
  rw [arithmeticCharacterSum_convolution]
  have he : (∑ m∈𝒪 1 X,(f m:ℂ)*χ (m:ZMod q)*
      ∑ n∈𝒪 1 (X/m),(g n:ℂ)*χ (n:ZMod q))=
      hyperbolaBlock X 1 (X+1) (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ := by
    unfold hyperbolaBlock
    rw [show 𝔭 1 (X+1)=𝒪 1 X by ext m; simp]
    apply 𝒦 rfl
    intro m _
    rw [sum_Icc_one_eq_range_of_zero (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
  rw [he,hyperbolaBlock_extend X (2^k) hk _ _ (by simp)]
  exact sum_Ico_one_pow_two _ k
theorem vaughan_typeII_dyadic {q : ℕ} (X U V k : ℕ) (hk : X+1 ≤ 2^k)
    (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X
      ((𝒞 -arithmeticCutoff V 𝒞 )*
        vaughanSecondCoefficient U) χ=
      ∑ j∈𝒰 k,hyperbolaBlock X (2^j) (2^(j+1))
        (fun m=>if V < m then (𝒞 m:ℂ) else 0)
        (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ := by
  rw [arithmeticCharacterSum_convolution_dyadic X k hk]
  have hf : (fun m=>(((𝒞 -
        arithmeticCutoff V 𝒞 ):ArithmeticFunction ℝ) m:ℂ))=
      (fun m=>if V < m then (𝒞 m:ℂ) else 0) := by
    funext m
    change (((𝒞 m:ℝ)-
      (if m ≤ V then (𝒞 m:ℝ) else 0):ℝ):ℂ)=_
    by_cases hm:m ≤ V
    · simp [hm,not_lt_of_ge hm]
    · simp [hm,lt_of_not_ge hm]
  rw [hf]
end LargePrimeGaps
end OAI
-- DyadicMeans
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
theorem primitiveCharacterMean_sum {ι : Type*} (Q : ℕ) (s : Finset ι)
    (f : ι→(q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) :
    primitiveCharacterMean Q (fun q χ=>∑ i∈s,f i q χ)=
      ∑ i∈s,primitiveCharacterMean Q (f i) := by
  induction s using ı with
  | empty => simp [primitiveCharacterMean]
  | cons a s ha ih =>
    simp only [ħ ,primitiveCharacterMean_add,ih]
theorem vaughan_hyperbolaBlock_zero_left {q : ℕ} (X U V D E : ℕ)
    (hE : E ≤ V+1) (χ : DirichletCharacter ℂ q) :
    hyperbolaBlock X D E
      (fun m=>if V < m then (𝒞 m:ℂ) else 0)
      (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ=0 := by
  apply 𝔂 
  intro m hm
  have h:=𝓰.mp hm
  have hn:¬V < m:=by omega
  simp [hn]
theorem vaughan_hyperbolaBlock_zero_right {q : ℕ} (X U V D E : ℕ)
    (hD : 0 < D) (hU : X/D ≤ U) (χ : DirichletCharacter ℂ q) :
    hyperbolaBlock X D E
      (fun m=>if V < m then (𝒞 m:ℂ) else 0)
      (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ=0 := by
  apply 𝔂 
  intro m hm
  have hmD: D ≤ m:=(𝓰.mp hm).1
  have hnU:X/m ≤ U:=(𝕭 hmD hD).trans hU
  have hz:(∑ n∈𝒰 (X/m+1),(vaughanSecondCoefficient U n:ℂ)*χ (n:ZMod q))=0 := by
    apply 𝔂 
    intro n hn
    have hnle:n ≤ U:=by have h:=𝓔.mp hn; omega
    simp [vaughanSecondCoefficient_zero_of_le hnle]
  rw [hz,mul_zero]
theorem vaughan_typeII_active_dyadic {q : ℕ} (X U V k : ℕ) (hk : X+1 ≤ 2^k)
    (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X
      ((𝒞 -arithmeticCutoff V 𝒞 )*
        vaughanSecondCoefficient U) χ=
      ∑ j∈(𝒰 k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
        hyperbolaBlock X (2^j) (2^(j+1))
          (fun m=>if V < m then (𝒞 m:ℂ) else 0)
          (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ := by
  rw [vaughan_typeII_dyadic X U V k hk]
  symm
  apply 𝔰 (𝔨 _ _)
  intro j hj hj'
  have hneg:¬(V+1 < 2^(j+1) ∧ U < X/2^j) := by
    simpa only [𝒹 ,hj,true_and] using hj'
  by_cases hl:V+1 < 2^(j+1)
  · exact vaughan_hyperbolaBlock_zero_right X U V (2^j) (2^(j+1))
      (pow_pos (by omega) _) (by omega) χ
  · exact vaughan_hyperbolaBlock_zero_left X U V (2^j) (2^(j+1)) (by omega) χ
theorem vaughan_typeII_active_mean (Q X U V k : ℕ) (hk : X+1 ≤ 2^k) :
    primitiveCharacterMean Q (fun _ χ=>‖arithmeticCharacterSum X
      ((𝒞 -arithmeticCutoff V 𝒞 )*
        vaughanSecondCoefficient U) χ‖) ≤
      ∑ j∈(𝒰 k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
        ((k:ℝ)+1)*sieveBilinearConstant Q (2^(j+1)) (X/2^j+1)*
          𝒥 ((2^(j+1):ℕ):ℝ)*
            (𝒥 ((X/2^j+1:ℕ):ℝ)*𝒢 ((X/2^j+1:ℕ):ℝ)) := by
  have h:=primitiveCharacterMean_mono (Q:=Q)
    (f:=fun _ χ=>‖arithmeticCharacterSum X
      ((𝒞 -arithmeticCutoff V 𝒞 )*
        vaughanSecondCoefficient U) χ‖)
    (g:=fun _ χ=>∑ j∈(𝒰 k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
      ‖hyperbolaBlock X (2^j) (2^(j+1))
        (fun m=>if V < m then (𝒞 m:ℂ) else 0)
        (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ‖) (fun _ χ=>by
          rw [vaughan_typeII_active_dyadic X U V k hk]
          exact norm_sum_le _ _)
  rw [primitiveCharacterMean_sum] at h
  apply h.trans
  apply 𝒬 
  intro j _
  exact vaughan_hyperbolaBlock_mean Q X U V (2^j) (2^(j+1)) k
    (pow_pos (by omega) _) ((𝔐 (𝔃 _ _) 1).trans hk)
theorem sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    𝒥 (a+b) ≤ 𝒥 a+𝒥 b := by
  apply (sq_le_sq₀ (𝒾 _) (add_nonneg (𝒾 _) (𝒾 _))).mp
  rw [𝓌 (add_nonneg ha hb)]
  nlinarith [𝓌 ha,𝓌 hb,𝒾 a,𝒾 b]
theorem sqrt_bilinear_expansion {m n z : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hz : 0 ≤ z) :
    (𝒥 (m+z)*𝒥 (n+z))*𝒥 m*𝒥 n ≤
      m*n+𝒥 z*(m*𝒥 n+n*𝒥 m)+z*𝒥 m*𝒥 n := by
  have h:=mul_le_mul (sqrt_add_le_sqrt_add_sqrt hm hz) (sqrt_add_le_sqrt_add_sqrt hn hz)
    (𝒾 _) (by positivity : 0 ≤ 𝒥 m+𝒥 z)
  calc
    _ ≤ ((𝒥 m+𝒥 z)*(𝒥 n+𝒥 z))*𝒥 m*𝒥 n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (𝒾 _)) (𝒾 _)
    _ = (𝒥 m)^2*(𝒥 n)^2+
        𝒥 z*((𝒥 m)^2*𝒥 n+(𝒥 n)^2*𝒥 m)+
        (𝒥 z)^2*𝒥 m*𝒥 n := by ring
    _ = _ := by rw [𝓌 hm,𝓌 hn,𝓌 hz]
theorem sqrt_product_le_twice {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hab : a*b ≤ 4*x) :
    𝒥 a*𝒥 b ≤ 2*𝒥 x := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,𝓌 ha,𝓌 hb,𝓌 hx]
  norm_num
  exact hab
theorem sqrt_bilinear_hyperbolic_bound {m n x t z : ℝ}
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hx : 0 ≤ x) (ht : 0 < t) (hz : 0 ≤ z)
    (hmn : m*n ≤ 4*x) (hmt : m*t ≤ 4*x) (hnt : n*t ≤ 4*x) :
    (𝒥 (m+z)*𝒥 (n+z))*𝒥 m*𝒥 n ≤
      4*x+𝒥 z*(8*x/𝒥 t)+z*(2*𝒥 x) := by
  have hmn' := sqrt_product_le_twice hm hn hx hmn
  have hmt' := sqrt_product_le_twice hm ht.le hx hmt
  have hnt' := sqrt_product_le_twice hn ht.le hx hnt
  have hcross : (m*𝒥 n+n*𝒥 m)*𝒥 t ≤ 8*x := by
    calc
      _ = (𝒥 m*𝒥 n)*
          (𝒥 m*𝒥 t+𝒥 n*𝒥 t) := by
        calc
          _ = ((𝒥 m)^2*𝒥 n+(𝒥 n)^2*𝒥 m)*𝒥 t := by
            rw [𝓌 hm,𝓌 hn]
          _ = _ := by ring
      _ ≤ (2*𝒥 x)*(4*𝒥 x) :=
        mul_le_mul hmn' (by linarith) (by positivity) (by positivity)
      _ = _ := by nlinarith [𝓌 hx]
  have hc : m*𝒥 n+n*𝒥 m ≤ 8*x/𝒥 t :=
    (le_div_iff₀ (𝖈.mpr ht)).mpr hcross
  apply (sqrt_bilinear_expansion hm hn hz).trans
  simpa only [mul_assoc] using
    (add_le_add (add_le_add hmn (mul_le_mul_of_nonneg_left hc (𝒾 _)))
      (mul_le_mul_of_nonneg_left hmn' hz))
theorem vaughan_active_dimensions (X T j : ℕ)
    (hleft : T+1 < 2^(j+1)) (hright : T < X/2^j) :
    (2^(j+1))*(X/2^j+1) ≤ 4*X ∧
    (2^(j+1))*(T+1) ≤ 4*X ∧ (X/2^j+1)*(T+1) ≤ 4*X := by
  have hD : 0 < 2^j := pow_pos (by omega) _
  have hprod : (T+1)*2^j ≤ X := (𝔩 hD).mp (by omega)
  have hX : 2^j ≤ X := by nlinarith
  have hdiv := Nat.div_mul_le_self X (2^j)
  have hpow : 2^(j+1)=2*2^j := by rw [pow_succ]; omega
  have harea : (2^(j+1))*(X/2^j+1) ≤ 4*X := by rw [hpow]; nlinarith
  refine ⟨harea,?_,?_⟩
  · rw [hpow]
    nlinarith
  · exact (Nat.mul_le_mul_left (X/2^j+1) hleft.le).trans (by simpa only [Nat.mul_comm] using harea)
noncomputable def vaughanBilinearBound (Q X T : ℕ) : ℝ :=
  let z:ℝ:=(Q:ℝ)^2*(harmonic (Q^2):ℝ)
  4*(X:ℝ)+𝒥 z*(8*(X:ℝ)/𝒥 (T+1:ℕ))+z*(2*𝒥 X)
theorem harmonic_real_nonneg (n : ℕ) : 0 ≤ (harmonic n:ℝ) := by
  by_cases hn:n=0
  · simp [hn]
  · exact_mod_cast (harmonic_pos hn).le
theorem vaughanBilinearBound_nonneg (Q X T : ℕ) : 0 ≤ vaughanBilinearBound Q X T := by
  have hh:=harmonic_real_nonneg (Q^2)
  unfold vaughanBilinearBound
  positivity
theorem vaughan_active_bilinear_bound (Q X T j : ℕ)
    (hleft : T+1 < 2^(j+1)) (hright : T < X/2^j) :
    sieveBilinearConstant Q (2^(j+1)) (X/2^j+1)*
      𝒥 ((2^(j+1):ℕ):ℝ)*𝒥 ((X/2^j+1:ℕ):ℝ) ≤
        vaughanBilinearBound Q X T := by
  obtain ⟨hmn,hmt,hnt⟩:=vaughan_active_dimensions X T j hleft hright
  apply sqrt_bilinear_hyperbolic_bound (𝒯 _) (𝒯 _)
    (𝒯 _) (by positivity) (mul_nonneg (sq_nonneg _) (harmonic_real_nonneg _))
  · exact_mod_cast hmn
  · exact_mod_cast hmt
  · exact_mod_cast hnt
theorem vaughan_typeII_equal_cutoff_mean (Q X T k : ℕ) (hk : X+1 ≤ 2^k) :
    primitiveCharacterMean Q (fun _ χ=>‖arithmeticCharacterSum X
      ((𝒞 -arithmeticCutoff T 𝒞 )*
        vaughanSecondCoefficient T) χ‖) ≤
      (k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q X T*𝒢 (X+1:ℕ) := by
  apply (vaughan_typeII_active_mean Q X T T k hk).trans
  let K:=((k:ℝ)+1)*vaughanBilinearBound Q X T*𝒢 (X+1:ℕ)
  have hK : 0 ≤ K := mul_nonneg
    (mul_nonneg (by positivity) (vaughanBilinearBound_nonneg _ _ _))
      (𝔑 (by exact_mod_cast (show 1 ≤ X+1 by omega)))
  apply le_trans (b:=∑ _j∈(𝒰 k).filter (fun j=>T+1 < 2^(j+1) ∧ T < X/2^j),K)
  · apply 𝒬 
    intro j hj
    obtain ⟨hl,hr⟩ := (𝒹.mp hj).2
    have hb:=vaughan_active_bilinear_bound Q X T j hl hr
    have hlog : 𝒢 ((X/2^j+1:ℕ):ℝ) ≤ 𝒢 (X+1:ℕ) :=
      log_nat_monotone (𝔐 (𝔃 _ _) 1)
    have hlog0 : 0 ≤ 𝒢 ((X/2^j+1:ℕ):ℝ) :=
      𝔑 (by exact_mod_cast (show 1 ≤ X/2^j+1 by omega))
    calc
      _ = ((k:ℝ)+1)*(sieveBilinearConstant Q (2^(j+1)) (X/2^j+1)*
          𝒥 ((2^(j+1):ℕ):ℝ)*𝒥 ((X/2^j+1:ℕ):ℝ))*
            𝒢 ((X/2^j+1:ℕ):ℝ) := by ring
      _ ≤ K := mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) hlog hlog0
        (mul_nonneg (by positivity) (vaughanBilinearBound_nonneg _ _ _))
  · rw [𝔙 ,nsmul_eq_mul]
    have hc : (((𝒰 k).filter (fun j=>T+1 < 2^(j+1) ∧ T < X/2^j)).card:ℝ) ≤ k := by
      exact_mod_cast (𝕒 (𝒰 k) _).trans_eq (Ĳ k)
    exact (mul_le_mul_of_nonneg_right hc hK).trans_eq (by dsimp [K]; ring)
theorem primitiveCharacterMean_mono_primitive {Q : ℕ}
    {f g : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ}
    (h : ∀ q χ,χ.IsPrimitive→f q χ ≤ g q χ) :
    primitiveCharacterMean Q f ≤ primitiveCharacterMean Q g := by
  apply 𝒬 
  intro q _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply 𝒬 
  intro χ hχ
  exact h q χ (𝒹.mp hχ).2
theorem primitiveCharacterMean_constant_le (Q : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    primitiveCharacterMean Q (fun _ _=>A) ≤ (Q:ℝ)^2*A := by
  classical
  calc
    _ ≤ ∑ _q:Fin Q,(Q:ℝ)*A := by
      apply 𝒬 
      intro q _
      let d:=q.val+1
      have hd:0 < d:=by dsimp [d]; omega
      let : NeZero d:=⟨by omega⟩
      have hphi:0 < (d.totient:ℝ):=by exact_mod_cast 𝓜.mpr hd
      have hcard:𝕆 (DirichletCharacter ℂ d)=d.totient := by
        simpa only [𝔜 ] using
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
      have hnum:(((𝓀 : Finset (DirichletCharacter ℂ d)).filter
          DirichletCharacter.IsPrimitive).card:ℝ) ≤ d.totient := by
        exact_mod_cast (𝕒 (𝓀 : Finset (DirichletCharacter ℂ d)) _).trans_eq
          (by rw [𝕲 ,hcard])
      change (d:ℝ)/d.totient*(∑ _χ∈(𝓀 : Finset (DirichletCharacter ℂ d)).filter
        DirichletCharacter.IsPrimitive,A) ≤ _
      rw [𝔙 ,nsmul_eq_mul]
      calc
        _ ≤ (d:ℝ)/d.totient*((d.totient:ℝ)*A) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnum hA) (by positivity)
        _ = (d:ℝ)*A := by field_simp
        _ ≤ (Q:ℝ)*A := mul_le_mul_of_nonneg_right (by exact_mod_cast (show d ≤ Q by dsimp [d]; omega)) hA
    _ = _ := by simp; ring
noncomputable def vaughanShortBound (Q X T : ℕ) : ℝ :=
  let K:=𝒥 Q*(1+𝒢 Q)
  (T:ℝ)*𝒢 T+(T:ℝ)*(2*𝒢 (X+1:ℕ)*K)+
    ((T*T:ℕ)*𝒢 (T*T:ℕ))*K
theorem log_nat_nonneg (n : ℕ) : 0 ≤ 𝒢 (n:ℝ) := by
  simpa using log_nat_monotone (𝓿 n)
theorem vaughanShortBound_nonneg (Q X T : ℕ) : 0 ≤ vaughanShortBound Q X T := by
  have hQ:=log_nat_nonneg Q
  have hT:=log_nat_nonneg T
  have hX:=log_nat_nonneg (X+1)
  have hTT:=log_nat_nonneg (T*T)
  unfold vaughanShortBound
  positivity
theorem polya_constant_le {q Q : ℕ} (hqQ : q ≤ Q) :
    𝒥 q*(harmonic q:ℝ) ≤ 𝒥 Q*(1+𝒢 Q) := by
  apply mul_le_mul (𝓢 (by exact_mod_cast hqQ))
    ((harmonic_le_one_add_log q).trans (add_le_add le_rfl (log_nat_monotone hqQ)))
    (harmonic_real_nonneg _) (𝒾 _)
theorem primitive_vaughan_bound_uniform {q Q : ℕ} (hq : 1 < q) (hqQ : q ≤ Q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (X T : ℕ) :
    ‖arithmeticCharacterSum X 𝒜 χ‖ ≤
      vaughanShortBound Q X T+
      ‖arithmeticCharacterSum X
        ((𝒞 -arithmeticCutoff T 𝒞 )*
          vaughanSecondCoefficient T) χ‖ := by
  rw [vaughan_typeII_exact]
  apply (primitive_vaughan_bound hq hχ X T T).trans
  apply add_le_add_left
  unfold vaughanShortBound
  apply add_le_add
  · apply add_le_add_right
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (polya_constant_le hqQ)
      (mul_nonneg (by norm_num) (log_nat_nonneg _))) (𝒯 _)
  · exact mul_le_mul_of_nonneg_left (polya_constant_le hqQ)
      (mul_nonneg (𝒯 _) (log_nat_nonneg _))
theorem finite_vaughan_primitive_mean (Q X T k : ℕ) (hk : X+1 ≤ 2^k) :
    primitiveCharacterMean Q (fun q χ=>if 1 < q.val+1 then
      ‖arithmeticCharacterSum X 𝒜 χ‖ else 0) ≤
      (Q:ℝ)^2*vaughanShortBound Q X T+
        (k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q X T*𝒢 (X+1:ℕ) := by
  have h:=primitiveCharacterMean_mono_primitive (Q:=Q)
    (f:=fun q χ=>if 1 < q.val+1 then ‖arithmeticCharacterSum X 𝒜 χ‖ else 0)
    (g:=fun _ χ=>vaughanShortBound Q X T+
      ‖arithmeticCharacterSum X
        ((𝒞 -arithmeticCutoff T 𝒞 )*
          vaughanSecondCoefficient T) χ‖) (fun q χ hχ=>by
      by_cases hq:1 < q.val+1
      · rw [if_pos hq]
        exact primitive_vaughan_bound_uniform hq (by omega) hχ X T
      · rw [if_neg hq]
        exact add_nonneg (vaughanShortBound_nonneg _ _ _) (norm_nonneg _))
  rw [primitiveCharacterMean_add] at h
  exact h.trans (add_le_add (primitiveCharacterMean_constant_le _ (vaughanShortBound_nonneg _ _ _))
    (vaughan_typeII_equal_cutoff_mean Q X T k hk))
theorem primitive_ne_one {q : ℕ} (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  let : NeZero q:=⟨by omega⟩
  intro he
  have hc:=hχ
  rw [DirichletCharacter.isPrimitive_def,he,DirichletCharacter.conductor_one] at hc
  omega
theorem primeCharacterPrefix_nat {q : ℕ} (X : ℕ) (χ : DirichletCharacter ℂ q) :
    primeCharacterPrefix (X:ℝ) χ=arithmeticCharacterSum X 𝒜 χ := by
  have he : 𝒵 0 X=𝒪 1 X := by ext n; simp; omega
  simp only [primeCharacterPrefix,arithmeticCharacterSum,𝓷 ,he,mul_comm]
theorem primitiveErrorMass_eq_vonMangoldt_sum (X : ℕ) {q : ℕ} (hq : 1 < q) :
    primitiveErrorMass (X:ℝ) q=
      ∑ χ∈(𝓀 : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
        ‖arithmeticCharacterSum X 𝒜 χ‖ := by
  apply 𝒦 rfl
  intro χ hχ
  rw [primeCharacterError,if_neg (primitive_ne_one hq (𝒹.mp hχ).2),
    sub_zero,primeCharacterPrefix_nat]
theorem sum_Icc_one_eq_sum_fin {A : Type*} [AddCommMonoid A] (F : ℕ→A) (Q : ℕ) :
    (∑ d∈𝒪 1 Q,F d)=∑ q:Fin Q,F (q.val+1) := by
  classical
  apply 𝕸 (fun d hd=>(⟨d-1,by have h:=𝒳.mp hd; omega⟩:Fin Q))
  · intro d hd
    exact 𝔏 _
  · intro a ha b hb he
    have hh:=congrArg Fin.val he
    have h1:=𝒳.mp ha
    have h2:=𝒳.mp hb
    dsimp at hh
    omega
  · intro q _
    refine ⟨q.val+1,𝒳.mpr ⟨by omega,by omega⟩,?_⟩
    apply Fin.ext
    simp
  · intro d hd
    have h:=𝒳.mp hd
    simp only [show d-1+1=d by omega]
theorem conductor_interval_error_le_vaughan (Q X T k R : ℕ) (hR : 1 ≤ R)
    (hk : X+1 ≤ 2^k) :
    (R:ℝ)*(∑ d∈𝒵 R Q,primitiveErrorMass (X:ℝ) d/(d.totient:ℝ)) ≤
      (Q:ℝ)^2*vaughanShortBound Q X T+
        (k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q X T*𝒢 (X+1:ℕ) := by
  have hf : (𝒪 1 Q).filter (fun d=>R < d)=𝒵 R Q := by
    ext d
    simp only [𝒹 ,𝒳 ,𝓑 ]
    omega
  have he : (∑ d∈𝒵 R Q,primitiveErrorMass (X:ℝ) d/(d.totient:ℝ))=
      ∑ q:Fin Q,if R < q.val+1 then primitiveErrorMass (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ) else 0 := by
    rw [←hf,𝓡 ,sum_Icc_one_eq_sum_fin]
  rw [he,𝒽 ]
  apply le_trans (b:=primitiveCharacterMean Q (fun q χ=>if 1 < q.val+1 then
    ‖arithmeticCharacterSum X 𝒜 χ‖ else 0))
  · apply 𝒬 
    intro q _
    by_cases hq:R < q.val+1
    · have hq1:1 < q.val+1:=by omega
      simp only [if_pos hq,if_pos hq1]
      rw [←primitiveErrorMass_eq_vonMangoldt_sum X hq1]
      have hrq:(R:ℝ) ≤ q.val+1:=by exact_mod_cast hq.le
      calc
        _ ≤ ((q.val+1:ℕ):ℝ)*(primitiveErrorMass (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hq.le)
            (div_nonneg (primitiveErrorMass_nonneg _ _) (𝒯 _))
        _ = _ := by ring
    · simp only [if_neg hq,mul_zero]
      apply mul_nonneg (by positivity)
      apply 𝓐 
      intro χ _
      split_ifs <;> positivity
  · exact finite_vaughan_primitive_mean Q X T k hk
theorem vaughanShortBound_mono {Q P : ℕ} (hQP : Q ≤ P) (X T : ℕ) :
    vaughanShortBound Q X T ≤ vaughanShortBound P X T := by
  have hK : 𝒥 Q*(1+𝒢 Q) ≤ 𝒥 P*(1+𝒢 P) :=
    mul_le_mul (𝓢 (by exact_mod_cast hQP))
      (add_le_add le_rfl (log_nat_monotone hQP))
      (by have h:=log_nat_nonneg Q; positivity) (𝒾 _)
  unfold vaughanShortBound
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK
      (mul_nonneg (by norm_num) (log_nat_nonneg _))) (𝒯 _)))
    (mul_le_mul_of_nonneg_left hK (mul_nonneg (𝒯 _) (log_nat_nonneg _)))
noncomputable def conductorHarmonicBound (Q : ℕ) : ℝ := 1+𝒢 (Q^2:ℕ)
theorem conductorHarmonicBound_pos (Q : ℕ) : 0 < conductorHarmonicBound Q := by
  unfold conductorHarmonicBound
  have h:=log_nat_nonneg (Q^2)
  linarith
theorem conductor_harmonic_le {q Q : ℕ} (hqQ : q ≤ Q) :
    (harmonic (q^2):ℝ) ≤ conductorHarmonicBound Q := by
  exact (harmonic_le_one_add_log _).trans
    (add_le_add le_rfl (log_nat_monotone (𝕫 hqQ 2)))
noncomputable def highConductorBlockBound (Q X T R k : ℕ) : ℝ :=
  2*(Q:ℝ)*vaughanShortBound Q X T+
    ((k:ℝ)*((k:ℝ)+1)*𝒢 (X+1:ℕ))*
      (4*(X:ℝ)/(R:ℝ)+16*𝒥 (conductorHarmonicBound Q)*(X:ℝ)/𝒥 (T+1:ℕ)+
        4*(Q:ℝ)*conductorHarmonicBound Q*𝒥 X)
theorem highConductorBlockBound_nonneg (Q X T R k : ℕ) :
    0 ≤ highConductorBlockBound Q X T R k := by
  have hs:=vaughanShortBound_nonneg Q X T
  have hh:=(conductorHarmonicBound_pos Q).le
  have hl:=log_nat_nonneg (X+1)
  unfold highConductorBlockBound
  positivity
theorem vaughanBilinearBound_doubling (Q X T D : ℕ) (hD : 1 ≤ D) (hQ : 2*D ≤ Q) :
    vaughanBilinearBound (2*D) X T ≤ (D:ℝ)*
      (4*(X:ℝ)/(D:ℝ)+16*𝒥 (conductorHarmonicBound Q)*(X:ℝ)/𝒥 (T+1:ℕ)+
        4*(Q:ℝ)*conductorHarmonicBound Q*𝒥 X) := by
  let H:=conductorHarmonicBound Q
  have hH : 0 ≤ H := (conductorHarmonicBound_pos Q).le
  have hDr : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hQr : 2*(D:ℝ) ≤ Q := by exact_mod_cast hQ
  have hz : ((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ) ≤ ((2*D:ℕ):ℝ)^2*H :=
    mul_le_mul_of_nonneg_left (conductor_harmonic_le hQ) (sq_nonneg _)
  have hs : 𝒥 (((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)) ≤
      ((2*D:ℕ):ℝ)*𝒥 H := by
    apply (𝓢 hz).trans_eq
    rw [𝕍 (sq_nonneg _),𝖎 (𝒯 _)]
  have htail : (((2*D:ℕ):ℝ)^2*H)*(2*𝒥 X) ≤
      (D:ℝ)*(4*(Q:ℝ)*H*𝒥 X) := by
    calc
      _ = (2*(D:ℝ))*(4*(D:ℝ)*H*𝒥 X) := by push_cast; ring
      _ ≤ (Q:ℝ)*(4*(D:ℝ)*H*𝒥 X) :=
        mul_le_mul_of_nonneg_right hQr (by positivity)
      _ = _ := by ring
  unfold vaughanBilinearBound
  calc
    _ ≤ 4*(X:ℝ)+(((2*D:ℕ):ℝ)*𝒥 H)*(8*(X:ℝ)/𝒥 (T+1:ℕ))+
        ((((2*D:ℕ):ℝ)^2*H)*(2*𝒥 X)) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs (by positivity)))
        (mul_le_mul_of_nonneg_right hz (by positivity))
    _ ≤ 4*(X:ℝ)+(((2*D:ℕ):ℝ)*𝒥 H)*(8*(X:ℝ)/𝒥 (T+1:ℕ))+
        (D:ℝ)*(4*(Q:ℝ)*H*𝒥 X) := add_le_add le_rfl htail
    _ = _ := by
      change _=(D:ℝ)*(4*(X:ℝ)/(D:ℝ)+16*𝒥 H*(X:ℝ)/𝒥 (T+1:ℕ)+
        4*(Q:ℝ)*H*𝒥 X)
      push_cast
      field_simp
      ring
end LargePrimeGaps
end OAI
-- ConductorBounds
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
theorem conductor_doubling_error_le (Q X T k D : ℕ) (hD : 1 ≤ D)
    (hQ : 2*D ≤ Q) (hk : X+1 ≤ 2^k) :
    (∑ d∈𝒵 D (2*D),primitiveErrorMass (X:ℝ) d/(d.totient:ℝ)) ≤
      highConductorBlockBound Q X T D k := by
  have hDr : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hdq : ((2*D:ℕ):ℝ) ≤ Q := by exact_mod_cast hQ
  have hsq : (((2*D:ℕ):ℝ)^2) ≤ ((2*D:ℕ):ℝ)*(Q:ℝ) := by
    nlinarith [show (0:ℝ) ≤ ((2*D:ℕ):ℝ) from 𝒯 _]
  have hshort : (((2*D:ℕ):ℝ)^2)*vaughanShortBound (2*D) X T ≤
      (D:ℝ)*(2*(Q:ℝ)*vaughanShortBound Q X T) := by
    calc
      _ ≤ (((2*D:ℕ):ℝ)^2)*vaughanShortBound Q X T :=
        mul_le_mul_of_nonneg_left (vaughanShortBound_mono hQ X T) (sq_nonneg _)
      _ ≤ (((2*D:ℕ):ℝ)*(Q:ℝ))*vaughanShortBound Q X T :=
        mul_le_mul_of_nonneg_right hsq (vaughanShortBound_nonneg _ _ _)
      _ = _ := by push_cast; ring
  have hbilin:=vaughanBilinearBound_doubling Q X T D hD hQ
  have hC : 0 ≤ (k:ℝ)*((k:ℝ)+1)*𝒢 (X+1:ℕ) := by
    have h:=log_nat_nonneg (X+1)
    positivity
  have h:=(conductor_interval_error_le_vaughan (2*D) X T k D hD hk).trans
    (add_le_add hshort (by
      convert mul_le_mul_of_nonneg_left hbilin hC using 1
      ring))
  apply (mul_le_mul_iff_right₀ hDr).mp
  convert h using 1
  unfold highConductorBlockBound
  ring
theorem highConductorBlockBound_antitone_radius (Q X T k : ℕ) {R D : ℕ}
    (hR : 1 ≤ R) (hRD : R ≤ D) :
    highConductorBlockBound Q X T D k ≤ highConductorBlockBound Q X T R k := by
  have hdiv : 4*(X:ℝ)/(D:ℝ) ≤ 4*(X:ℝ)/(R:ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (show 0 < R by omega))
      (by exact_mod_cast hRD)
  have hC : 0 ≤ (k:ℝ)*((k:ℝ)+1)*𝒢 (X+1:ℕ) := by
    have h:=log_nat_nonneg (X+1)
    positivity
  unfold highConductorBlockBound
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hdiv le_rfl) le_rfl) hC)
theorem sum_Ioc_dyadic {A : Type*} [AddCommMonoid A] (F : ℕ→A) (r n : ℕ) :
    (∑ d∈𝒵 (2^r) (2^(r+n)),F d)=
      ∑ j∈𝒰 n,∑ d∈𝒵 (2^(r+j)) (2^(r+j+1)),F d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [𝕐 ,←ih]
    exact (ĩ F (show 2^r ≤ 2^(r+n) from
      pow_le_pow_right₀ (by omega) (by omega))
      (show 2^(r+n) ≤ 2^(r+n+1) from pow_le_pow_right₀ (by omega) (by omega))).symm
theorem high_conductor_error_le (X T k r n : ℕ) (hk : X+1 ≤ 2^k) :
    (∑ d∈𝒵 (2^r) (2^(r+n)),primitiveErrorMass (X:ℝ) d/(d.totient:ℝ)) ≤
      (n:ℝ)*highConductorBlockBound (2^(r+n)) X T (2^r) k := by
  rw [sum_Ioc_dyadic]
  calc
    _ ≤ ∑ _j∈𝒰 n,highConductorBlockBound (2^(r+n)) X T (2^r) k := by
      apply 𝒬 
      intro j hj
      have hjn:=𝓔.mp hj
      have hD : 1 ≤ 2^(r+j) := one_le_pow₀ (by omega)
      have hpow : 2^(r+j+1)=2*2^(r+j) := by rw [pow_succ]; omega
      rw [hpow]
      apply (conductor_doubling_error_le (2^(r+n)) X T k (2^(r+j)) hD ?_ hk).trans
      · exact highConductorBlockBound_antitone_radius _ _ _ _ (one_le_pow₀ (by omega))
          (pow_le_pow_right₀ (by omega) (by omega))
      · rw [←hpow]
        exact pow_le_pow_right₀ (by omega) (by omega)
    _ = _ := by simp
theorem endpoint_errors_finite_vaughan_reduction (X T k r n : ℕ) (hk : X+1 ≤ 2^k) :
    (∑ q∈𝒪 1 (2^(r+n)),(endpointError (X:ℝ) q:ℝ)) ≤
      ((∑ d∈𝒪 1 (2^r),primitiveErrorMass (X:ℝ) d/(d.totient:ℝ))+
        (n:ℝ)*highConductorBlockBound (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
      ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*𝒢 (2^(r+n):ℕ) := by
  have hR : 2^r ≤ 2^(r+n) := pow_le_pow_right₀ (by omega) (by omega)
  have hRpos : 1 ≤ 2^r := one_le_pow₀ (by omega)
  have he : 𝒪 1 (2^(r+n))=𝒪 1 (2^r)∪𝒵 (2^r) (2^(r+n)) := by
    ext d
    simp only [𝒳 ,𝕰 ,𝓑 ]
    omega
  have hd : Disjoint (𝒪 1 (2^r)) (𝒵 (2^r) (2^(r+n))) := by
    apply 𝕙.mpr 
    intro d h1 h2
    have h1':=𝒳.mp h1
    have h2':=𝓑.mp h2
    omega
  have h:=endpointErrors_le_primitive_weighted_sum (X:ℝ) (2^(r+n))
  simp only [𝓷 ] at h
  apply h.trans
  rw [he,𝕯 hd]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (high_conductor_error_le X T k r n hk)) (sq_nonneg _)) le_rfl
theorem endpoint_errors_finite_vaughan_reduction_of_le (X T k r n Q : ℕ)
    (hk : X+1 ≤ 2^k) (hQ : Q ≤ 2^(r+n)) :
    (∑ q∈𝒪 1 Q,(endpointError (X:ℝ) q:ℝ)) ≤
      ((∑ d∈𝒪 1 (2^r),primitiveErrorMass (X:ℝ) d/(d.totient:ℝ))+
        (n:ℝ)*highConductorBlockBound (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
      ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*𝒢 (2^(r+n):ℕ) := by
  apply le_trans ?_ (endpoint_errors_finite_vaughan_reduction X T k r n hk)
  apply 𝒶 
  · intro q hq
    have h:=𝒳.mp hq
    exact 𝒳.mpr ⟨h.1,h.2.trans hQ⟩
  · intro q _ _
    exact ĝ _
theorem endpointError_le_floor (x : ℝ) (q : ℕ) :
    (endpointError x q:ℝ) ≤ (endpointError (⌊x⌋₊:ℝ) q:ℝ)+
      |x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ) := by
  have hb : 0 ≤ (endpointError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ) := by
    positivity
  change (endpointError x q:ℝ) ≤
    ((⟨(endpointError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ),hb⟩:NNReal):ℝ)
  apply 𝔈.mpr 
  apply 𝖅 
  intro c hc
  split_ifs with hcop
  · apply 𝔈.mp 
    change |residuePrefix 𝒜 ⌊x⌋₊ q c-x/q.totient| ≤ _
    calc
      _ ≤ |residuePrefix 𝒜 ⌊x⌋₊ q c-(⌊x⌋₊:ℝ)/q.totient|+
          |(⌊x⌋₊:ℝ)/q.totient-x/q.totient| := abs_sub_le _ _ _
      _ ≤ (endpointError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ) := by
        apply add_le_add (endpointClassError_le ⌊x⌋₊ (𝓔.mp hc) hcop)
        rw [←sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ q.totient from 𝒯 _),abs_sub_comm]
  · exact bot_le
theorem sum_endpointError_le_floor (x : ℝ) (Q : ℕ) :
    (∑ q∈𝒪 1 Q,(endpointError x q:ℝ)) ≤
      (∑ q∈𝒪 1 Q,(endpointError (⌊x⌋₊:ℝ) q:ℝ))+
        |x-(⌊x⌋₊:ℝ)| *(harmonic Q:ℝ)^2 := by
  apply (𝒬 (fun q _ => endpointError_le_floor x q)).trans
  rw [𝓊 ]
  apply add_le_add le_rfl
  calc
    _ = |x-(⌊x⌋₊:ℝ)| *(∑ q∈𝒪 1 Q,(1:ℝ)/(q.totient:ℝ)) := by
      rw [𝒽 ]
      apply 𝒦 rfl
      intro q _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_totient_reciprocal_le Q) (abs_nonneg _)
theorem sum_endpointError_le_floor_add_harmonic {x : ℝ} (hx : 0 ≤ x) (Q : ℕ) :
    (∑ q∈𝒪 1 Q,(endpointError x q:ℝ)) ≤
      (∑ q∈𝒪 1 Q,(endpointError (⌊x⌋₊:ℝ) q:ℝ))+(harmonic Q:ℝ)^2 := by
  apply (sum_endpointError_le_floor x Q).trans
  apply add_le_add le_rfl
  have h1 : 0 ≤ x-(⌊x⌋₊:ℝ) := sub_nonneg.mpr (𝓩 hx)
  have h2 : |x-(⌊x⌋₊:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg h1]
    have h:=𝓋 x
    linarith
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h2 (sq_nonneg (harmonic Q:ℝ))
open Filter Topology
def SiegelWalfisz : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (𝒢 x)^B →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖primeCharacterError x χ‖ ≤ M*x*(𝒢 x)^(-A)
theorem primitiveErrorMass_div_le {x M : ℝ} (hM : 0 ≤ M) {d : ℕ} (hd : 0 < d)
    (h : ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → ‖primeCharacterError x χ‖ ≤ M) :
    primitiveErrorMass x d/(d.totient:ℝ) ≤ M := by
  classical
  let : NeZero d := ⟨by omega⟩
  have hphi : 0 < (d.totient:ℝ) := by exact_mod_cast 𝓜.mpr hd
  have hcard : 𝕆 (DirichletCharacter ℂ d) = d.totient := by
    simpa only [𝔜 ] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
  apply (div_le_iff₀ hphi).mpr
  calc
    _ ≤ ∑ _χ ∈ (𝓀 : Finset (DirichletCharacter ℂ d)).filter
        DirichletCharacter.IsPrimitive, M := by
      exact 𝒬 (fun χ hχ => h χ (𝒹.mp hχ).2)
    _ ≤ ∑ _χ : DirichletCharacter ℂ d, M :=
      𝒶 (𝔨 _ _) (fun _ _ _ => hM)
    _ = _ := by simp [hcard, mul_comm]
theorem small_conductor_mass_le {x M : ℝ} (hM : 0 ≤ M) (R : ℕ)
    (h : ∀ d : ℕ, 0 < d → d ≤ R → ∀ χ : DirichletCharacter ℂ d,
      χ.IsPrimitive → ‖primeCharacterError x χ‖ ≤ M) :
    (∑ d ∈ 𝒪 1 R, primitiveErrorMass x d/(d.totient:ℝ)) ≤ (R:ℝ)*M := by
  calc
    _ ≤ ∑ _d ∈ 𝒪 1 R, M := by
      apply 𝒬 
      intro d hd
      obtain ⟨hd0, hdR⟩ := 𝒳.mp hd
      exact primitiveErrorMass_div_le hM (by omega) (h d (by omega) hdR)
    _ = _ := by simp
noncomputable def dyadicExponent (x : ℝ) : ℕ := Nat.log 2 ⌊x⌋₊+1
theorem dyadicExponent_mono : Monotone dyadicExponent := by
  intro x y hxy
  exact 𝔐 (𝕴 (𝕄 hxy)) 1
theorem dyadicUpper_bounds {x : ℝ} (hx : 1 ≤ x) :
    x < ((2^(dyadicExponent x):ℕ):ℝ) ∧ ((2^(dyadicExponent x):ℕ):ℝ) ≤ 2*x := by
  have hf : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hlo := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊x⌋₊
  have hup := Nat.pow_log_le_self 2 (by omega : ⌊x⌋₊ ≠ 0)
  constructor
  · apply (𝓋 x).trans_le
    exact_mod_cast hlo
  · unfold dyadicExponent
    rw [pow_succ]
    push_cast
    have hh : ((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ) ≤ x :=
      (by exact_mod_cast hup : ((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ) ≤ ⌊x⌋₊).trans
        (𝓩 (by linarith))
    push_cast at hh
    nlinarith
theorem log_add_one_le_twice {X : ℕ} (hX : 2 ≤ X) :
    𝒢 (X+1:ℕ) ≤ 2*𝒢 (X:ℝ) := by
  have hx : (2:ℝ) ≤ X := by exact_mod_cast hX
  calc
    _ ≤ 𝒢 ((X:ℝ)^2) := 𝓦 (by positivity) (by push_cast; nlinarith)
    _ = _ := by rw [𝔥 ]; ring
theorem vaughanBinaryExponent_bounds {X : ℕ} (hX : 2 ≤ X) (hL : 1 ≤ 𝒢 (X:ℝ)) :
    X+1 ≤ 2^(dyadicExponent (X+1:ℕ)) ∧
      (dyadicExponent (X+1:ℕ):ℝ) ≤ 6*𝒢 (X:ℝ) := by
  constructor
  · exact_mod_cast (dyadicUpper_bounds (show (1:ℝ) ≤ (X+1:ℕ) by exact_mod_cast (by omega : 1 ≤ X+1))).1.le
  · rw [dyadicExponent, 𝓷 ]
    push_cast
    have hn := ō (X+1) 2
    have hl2 : (1:ℝ)/2 ≤ 𝒢 2 := by linarith [ő ]
    have hd : 𝒢 (X+1:ℕ)/𝒢 2 ≤ 4*𝒢 (X:ℝ) := by
      apply (div_le_iff₀ (𝔔 (by norm_num : (1:ℝ)<2))).mpr
      have h := log_add_one_le_twice hX
      nlinarith
    norm_num only [ŏ , 𝖌 ] at hn
    linarith
theorem vaughanShortBound_power_le {Q X T : ℕ} (hX : 2 ≤ X)
    (hL : 1 ≤ 𝒢 (X:ℝ)) (hQX : Q ≤ X)
    (hQ : (Q:ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ))
    (hT : (T:ℝ) ≤ (X:ℝ)^(1/16:ℝ)) :
    vaughanShortBound Q X T ≤ 32*(X:ℝ)^(3/8:ℝ)*(𝒢 (X:ℝ))^2 := by
  let x : ℝ := X
  let L : ℝ := 𝒢 x
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 1 ≤ X)
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hL0 : 0 ≤ L := by dsimp [L,x]; linarith
  have htX : (T:ℝ) ≤ x := hT.trans (by
    simpa only [𝓎 ] using 𝒩 hx1
      (by norm_num : (1/16:ℝ) ≤ 1))
  have htL : 𝒢 (T:ℝ) ≤ L := log_nat_monotone (by change (T:ℝ) ≤ (X:ℝ) at htX; exact_mod_cast htX)
  have hqL : 𝒢 (Q:ℝ) ≤ L := log_nat_monotone hQX
  have hxxL : 𝒢 (X+1:ℕ) ≤ 2*L := log_add_one_le_twice hX
  have hqroot : 𝒥 Q ≤ 2*x^(1/4:ℝ) := by
    apply (𝓢 hQ).trans_eq
    rw [𝕍 (by norm_num : (0:ℝ) ≤ 4), 𝓣 ,
      𝓣 , ←𝕎 hx.le]
    norm_num
  have hK : 𝒥 Q*(1+𝒢 Q) ≤ 4*x^(1/4:ℝ)*L := by
    calc
      _ ≤ (2*x^(1/4:ℝ))*(2*L) := mul_le_mul hqroot (by dsimp [L,x] at *; linarith)
        (by have hh:=log_nat_nonneg Q; linarith) (by positivity)
      _ = _ := by ring
  have ht2 : ((T*T:ℕ):ℝ) ≤ x^(1/8:ℝ) := by
    calc
      _ = (T:ℝ)^2 := by push_cast; ring
      _ ≤ (x^(1/16:ℝ))^2 := pow_le_pow_left₀ (𝒯 T) hT 2
      _ = _ := by rw [←𝔉 ,←𝕎 hx.le]; norm_num
  have httL : 𝒢 (T*T:ℕ) ≤ 2*L := by
    calc
      _ = 2*𝒢 (T:ℝ) := by rw [𝔸 , ←pow_two,𝔥 ]; norm_num
      _ ≤ _ := by linarith
  have he1 : x^(1/16:ℝ) ≤ x^(3/8:ℝ) :=
    𝒩 hx1 (by norm_num)
  have he2 : x^(5/16:ℝ) ≤ x^(3/8:ℝ) :=
    𝒩 hx1 (by norm_num)
  have h1 : (T:ℝ)*𝒢 T ≤ x^(3/8:ℝ)*L^2 := by
    calc
      _ ≤ x^(3/8:ℝ)*L := mul_le_mul (hT.trans he1) htL (log_nat_nonneg _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [L,x] at *; nlinarith) (by positivity)
  have h2 : (T:ℝ)*(2*𝒢 (X+1:ℕ)*(𝒥 Q*(1+𝒢 Q))) ≤
      16*x^(3/8:ℝ)*L^2 := by
    calc
      _ ≤ x^(1/16:ℝ)*(2*(2*L)*(4*x^(1/4:ℝ)*L)) := by gcongr
      _ = 16*x^(5/16:ℝ)*L^2 := by
        rw [show (5/16:ℝ)=1/16+1/4 by norm_num,𝒷 hx]; ring
      _ ≤ _ := by gcongr
  have h3 : (((T*T:ℕ):ℝ)*𝒢 (T*T:ℕ))*(𝒥 Q*(1+𝒢 Q)) ≤
      8*x^(3/8:ℝ)*L^2 := by
    calc
      _ ≤ (x^(1/8:ℝ)*(2*L))*(4*x^(1/4:ℝ)*L) := by gcongr
      _ = _ := by rw [show (3/8:ℝ)=1/8+1/4 by norm_num,𝒷 hx]; ring
  unfold vaughanShortBound
  dsimp only
  change _ ≤ 32*x^(3/8:ℝ)*L^2
  nlinarith [mul_nonneg (𝒿 hx.le (3/8:ℝ)) (sq_nonneg L)]
theorem conductorHarmonicBound_le {Q X : ℕ} (hQ : Q ≤ X)
    (hL : 1 ≤ 𝒢 (X:ℝ)) :
    conductorHarmonicBound Q ≤ 3*𝒢 (X:ℝ) := by
  unfold conductorHarmonicBound
  rw [𝕚 ,𝔥 ]
  have h := log_nat_monotone hQ
  norm_num only [𝖌 ]
  linarith
theorem sqrt_conductorHarmonicBound_le {Q X : ℕ} (hQ : Q ≤ X)
    (hL : 1 ≤ 𝒢 (X:ℝ)) :
    𝒥 (conductorHarmonicBound Q) ≤ 2*𝒢 (X:ℝ) := by
  apply (𝓢 (conductorHarmonicBound_le hQ hL)).trans
  apply (𝔳 (by linarith)).mpr
  nlinarith
theorem rpow_absorption {x L a b c : ℝ} (hx : 0 < x) (hL : 0 < L)
    (h : L^a ≤ x^b) : x^(1-b)*L^c ≤ x*L^(c-a) := by
  calc
    _ = (x^(1-b)*L^(c-a))*L^a := by
      rw [mul_assoc,←𝒷 hL,sub_add_cancel]
    _ ≤ (x^(1-b)*L^(c-a))*x^b :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [mul_right_comm,←𝒷 hx,sub_add_cancel,𝓎 ]
theorem rpow_absorption_of_exponents {x L a b a' b' c : ℝ}
    (hx : 1 ≤ x) (hL : 1 ≤ L) (h : L^a ≤ x^b) (ha : a' ≤ a) (hb : b ≤ b') :
    x^(1-b')*L^c ≤ x*L^(c-a') :=
  rpow_absorption (lt_of_lt_of_le zero_lt_one hx) (lt_of_lt_of_le zero_lt_one hL)
    ((𝒩 hL ha).trans
      (h.trans (𝒩 hx hb)))
theorem eventually_log_rpow_le_rpow (a : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, (𝒢 x)^a ≤ x^s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop (1:ℝ)] with x h hx
  simpa only [𝒱 , abs_of_nonneg (𝒿 (𝔑 hx) _),
    abs_of_nonneg (𝒿 (by linarith : 0≤x) _),one_mul] using h
theorem highConductorBlockBound_log_le {Q X T R k : ℕ} {A : ℝ}
    (hA : 0 < A) (hX : 2 ≤ X) (hL : 1 ≤ 𝒢 (X:ℝ)) (hQX : Q ≤ X)
    (hQ : (Q:ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ)*(𝒢 (X:ℝ))^(-A-10))
    (hR : (𝒢 (X:ℝ))^(A+10) ≤ (R:ℝ))
    (hk : (k:ℝ) ≤ 6*𝒢 (X:ℝ))
    (hT : (T:ℝ) ≤ (X:ℝ)^(1/16:ℝ))
    (hTroot : (X:ℝ)^(1/32:ℝ) ≤ 𝒥 (T+1:ℕ))
    (hpower : (𝒢 (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ)) :
    highConductorBlockBound Q X T R k ≤
      8000*(X:ℝ)*(𝒢 (X:ℝ))^(-A-3) := by
  let x : ℝ := X
  let L : ℝ := 𝒢 x
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 1 ≤ X)
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hL1 : 1 ≤ L := hL
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hneg : L^(-A-10) ≤ 1 := by
    simpa only [𝕂 ] using 𝒩 hL1
      (show -A-10 ≤ 0 by linarith)
  have hQweak : (Q:ℝ) ≤ 4*x^(1/2:ℝ) := by
    apply hQ.trans
    exact (mul_le_mul_of_nonneg_left hneg (by positivity)).trans_eq (mul_one _)
  have hsnonneg := vaughanShortBound_nonneg Q X T
  have hHnonneg := (conductorHarmonicBound_pos Q).le
  have hshort := vaughanShortBound_power_le hX hL hQX hQweak hT
  have hshortAbs : x^(7/8:ℝ)*L^2 ≤ x*L^(-A-3) := by
    convert rpow_absorption_of_exponents (c:=2) hx1 hL1 hpower
      (show A+5 ≤ A+10 by linarith) (show (1/32:ℝ) ≤ 1/8 by norm_num) using 1 <;> norm_num
    all_goals ring_nf
    all_goals simp
  have hshortTotal : 2*(Q:ℝ)*vaughanShortBound Q X T ≤ 256*x*L^(-A-3) := by
    calc
      _ ≤ 2*(4*x^(1/2:ℝ))*(32*x^(3/8:ℝ)*L^2) := by gcongr
      _ = 256*(x^(7/8:ℝ)*L^2) := by
        rw [show (7/8:ℝ)=1/2+3/8 by norm_num, 𝒷 hx]; ring
      _ ≤ _ := by nlinarith [hshortAbs]
  have hcoef : (k:ℝ)*((k:ℝ)+1)*𝒢 (X+1:ℕ) ≤ 84*L^3 := by
    calc
      _ ≤ (6*L)*(7*L)*(2*L) := by
        gcongr
        · dsimp [L,x] at *; linarith
        · exact log_add_one_le_twice hX
      _ = _ := by ring
  have hRpos : 0 < (R:ℝ) := (𝓉 hL0 _).trans_le hR
  have hb1 : 4*x/(R:ℝ) ≤ 4*x*L^(-A-6) := by
    calc
      _ ≤ 4*x/L^(A+10) := div_le_div_of_nonneg_left (by positivity)
        (𝓉 hL0 _) hR
      _ = 4*x*L^(-A-10) := by
        rw [show -A-10=-(A+10) by ring,𝓅 hL0.le,div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (𝒩 hL1 (by linarith)) (by positivity)
  have habs2 : x^(31/32:ℝ)*L ≤ x*L^(-A-6) := by
    convert rpow_absorption_of_exponents (c:=1) hx1 hL1 hpower
      (show A+7 ≤ A+10 by linarith) (le_refl (1/32:ℝ)) using 1 <;> norm_num
    all_goals ring_nf
    all_goals simp
  have hb2 : 16*𝒥 (conductorHarmonicBound Q)*x/𝒥 (T+1:ℕ) ≤
      32*x*L^(-A-6) := by
    calc
      _ ≤ 16*(2*L)*x/x^(1/32:ℝ) := by
        apply div_le_div₀ (by positivity) ?_ (𝓉 hx _) hTroot
        gcongr
        exact sqrt_conductorHarmonicBound_le hQX hL
      _ = 32*(x^(31/32:ℝ)*L) := by
        rw [show (31/32:ℝ)=1-1/32 by norm_num,𝖊 hx,𝓎 ]
        ring
      _ ≤ _ := by nlinarith [habs2]
  have hb3 : 4*(Q:ℝ)*conductorHarmonicBound Q*𝒥 X ≤ 48*x*L^(-A-6) := by
    calc
      _ ≤ 4*(4*x^(1/2:ℝ)*L^(-A-10))*(3*L)*x^(1/2:ℝ) := by
        rw [𝓣 ]
        gcongr
        exact conductorHarmonicBound_le hQX hL
      _ = 48*x*L^(-A-9) := by
        rw [show -A-9=(-A-10)+1 by ring,𝒷 hL0,𝓎 ]
        have hh : x^(1/2:ℝ)*x^(1/2:ℝ)=x := by rw [←𝒷 hx]; norm_num
        calc
          _ = 48*(x^(1/2:ℝ)*x^(1/2:ℝ))*(L^(-A-10)*L) := by ring
          _ = _ := by rw [hh]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (𝒩 hL1 (by linarith)) (by positivity)
  have hbracket := add_le_add (add_le_add hb1 hb2) hb3
  have hlarge : ((k:ℝ)*((k:ℝ)+1)*𝒢 (X+1:ℕ))*
      (4*x/(R:ℝ)+16*𝒥 (conductorHarmonicBound Q)*x/𝒥 (T+1:ℕ)+
        4*(Q:ℝ)*conductorHarmonicBound Q*𝒥 X) ≤ 7056*x*L^(-A-3) := by
    calc
      _ ≤ (84*L^3)*(84*x*L^(-A-6)) := by
        apply mul_le_mul hcoef (by linarith [hbracket]) (by positivity) (by positivity)
      _ = _ := by
        rw [show -A-3=(-A-6)+3 by ring,𝒷 hL0]
        norm_num
        ring
  unfold highConductorBlockBound
  change _ ≤ 8000*x*L^(-A-3)
  nlinarith [mul_pos hx (𝓉 hL0 (-A-3))]
end LargePrimeGaps
end OAI
-- LogParameters
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
theorem exists_vaughan_log_parameters {A : ℝ} (hA : 0 < A) {X : ℕ}
    (hX : 16 ≤ X) (hL : 2 ≤ 𝒢 (X:ℝ))
    (hpower : (𝒢 (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ)) :
    ∃ T k r n : ℕ,
      X+1 ≤ 2^k ∧
      2*(X:ℝ)^(1/2:ℝ)*(𝒢 (X:ℝ))^(-A-10) ≤ ((2^(r+n):ℕ):ℝ) ∧
      2^(r+n) ≤ X ∧
      ((2^(r+n):ℕ):ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ)*(𝒢 (X:ℝ))^(-A-10) ∧
      (𝒢 (X:ℝ))^(A+10) ≤ ((2^r:ℕ):ℝ) ∧
      ((2^r:ℕ):ℝ) ≤ 2*(𝒢 (X:ℝ))^(A+10) ∧
      (n:ℝ) ≤ 6*𝒢 (X:ℝ) ∧
      (k:ℝ) ≤ 6*𝒢 (X:ℝ) ∧
      (T:ℝ) ≤ (X:ℝ)^(1/16:ℝ) ∧
      (X:ℝ)^(1/32:ℝ) ≤ 𝒥 (T+1:ℕ) := by
  let x : ℝ := X
  let L : ℝ := 𝒢 x
  let B : ℝ := A+10
  let y : ℝ := 2*x^(1/2:ℝ)*L^(-B)
  let T : ℕ := ⌊x^(1/16:ℝ)⌋₊
  let k : ℕ := dyadicExponent (X+1:ℕ)
  let r : ℕ := dyadicExponent (L^B)
  let m : ℕ := dyadicExponent y
  have hx16 : (16:ℝ) ≤ x := by dsimp [x]; exact_mod_cast hX
  have hx1 : 1 ≤ x := by linarith
  have hx : 0 < x := by linarith
  have hL1 : 1 ≤ L := by dsimp [L,x]; linarith
  have hL0 : 0 < L := by linarith
  have hB : 0 < B := by dsimp [B]; linarith
  have hLB : 1 ≤ L^B := 𝓍 hL1 hB.le
  have hneg : L^(-B) ≤ 1 := by
    simpa only [𝕂 ] using 𝒩 hL1 (neg_nonpos.mpr hB.le)
  have hLL : L^B*L^B ≤ x^(1/2:ℝ) := by
    calc
      _ ≤ x^(1/32:ℝ)*x^(1/32:ℝ) := mul_le_mul hpower hpower (by positivity) (by positivity)
      _ = x^(1/16:ℝ) := by rw [←𝒷 hx]; norm_num
      _ ≤ _ := 𝒩 hx1 (by norm_num)
  have heB : -B = -A-10 := by dsimp [B]; ring
  have hyeq : y = 2*(X:ℝ)^(1/2:ℝ)*(𝒢 (X:ℝ))^(-A-10) := by
    simp only [y,heB,L,x]
  have hLy : L^B ≤ y := by
    have he : L^B*L^(-B)=1 := by rw [←𝒷 hL0]; simp
    calc
      _ = (L^B*L^B)*L^(-B) := by rw [mul_assoc,he,mul_one]
      _ ≤ x^(1/2:ℝ)*L^(-B) := mul_le_mul_of_nonneg_right hLL (by positivity)
      _ ≤ y := by dsimp [y]; nlinarith [mul_nonneg (𝒿 hx.le (1/2:ℝ)) (𝒿 hL0.le (-B))]
  have hy1 : 1 ≤ y := hLB.trans hLy
  have hry : r ≤ m := dyadicExponent_mono hLy
  have hrbounds := dyadicUpper_bounds hLB
  have hmbounds := dyadicUpper_bounds hy1
  have hsqrt : 4*x^(1/2:ℝ) ≤ x := by
    rw [←𝓣 ]
    have hs : 𝒥 x ≤ x/4 := by
      apply (𝔳 (by positivity)).mpr
      nlinarith
    linarith
  have hymX : 2*y ≤ x := by
    calc
      _ = 4*x^(1/2:ℝ)*L^(-B) := by dsimp [y]; ring
      _ ≤ 4*x^(1/2:ℝ) := (mul_le_mul_of_nonneg_left hneg (by positivity)).trans_eq (mul_one _)
      _ ≤ _ := hsqrt
  have hmX : 2^m ≤ X := by
    have hh : ((2^m:ℕ):ℝ) ≤ (X:ℝ) := hmbounds.2.trans hymX
    exact_mod_cast hh
  have hymk : y ≤ (X+1:ℕ) := by
    have hy0 : 0 ≤ y := by positivity
    have hyx : y ≤ x := by linarith
    push_cast
    change y ≤ x+1
    linarith
  have hmk : m ≤ k := dyadicExponent_mono hymk
  have hkbounds := vaughanBinaryExponent_bounds (show 2 ≤ X by omega) (show 1 ≤ 𝒢 (X:ℝ) by linarith)
  have hrnm : r+(m-r)=m := 𝔹 hry
  refine ⟨T,k,r,m-r,hkbounds.1,?_,?_,?_,?_,?_,?_,hkbounds.2,?_,?_⟩
  · rw [hrnm,←hyeq]
    exact hmbounds.1.le
  · simpa only [hrnm] using hmX
  · rw [hrnm]
    calc
      _ ≤ 2*y := hmbounds.2
      _ = _ := by rw [hyeq]; ring
  · exact hrbounds.1.le
  · exact hrbounds.2
  · exact (by exact_mod_cast (𝖗 m r).trans hmk : ((m-r:ℕ):ℝ) ≤ k).trans hkbounds.2
  · exact 𝓩 (𝒿 hx.le _)
  · have ht := (𝓋 (x^(1/16:ℝ))).le
    have hh := 𝓢 ht
    change 𝒥 (x^(1/16:ℝ)) ≤ 𝒥 ((T:ℝ)+1) at hh
    rw [𝓣 ,←𝕎 hx.le] at hh
    norm_num at hh
    simpa only [Nat.cast_add,𝔖 ] using hh
theorem endpoint_errors_nat_log_bound {A M : ℝ} (hA : 0 < A) (hM : 0 ≤ M)
    {X Q : ℕ} (hX : 16 ≤ X) (hL : 2 ≤ 𝒢 (X:ℝ))
    (hpower : (𝒢 (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ))
    (hQ : (Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*(𝒢 (X:ℝ))^(-A-10))
    (hsmall : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (𝒢 (X:ℝ))^(A+11) →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖primeCharacterError (X:ℝ) χ‖ ≤ M*(X:ℝ)*(𝒢 (X:ℝ))^(-2*A-14)) :
    (∑ q∈𝒪 1 Q,(endpointError (X:ℝ) q:ℝ)) ≤
      (8*M+192024)*(X:ℝ)*(𝒢 (X:ℝ))^(-A) := by
  obtain ⟨T,k,r,n,hk,hcover,hPX,hP,hRlo,hRhi,hn,hkL,hT,hTroot⟩ :=
    exists_vaughan_log_parameters hA hX hL hpower
  let P : ℕ := 2^(r+n)
  let R : ℕ := 2^r
  let x : ℝ := X
  let L : ℝ := 𝒢 x
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 1 ≤ X)
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hL1 : 1 ≤ L := by dsimp [L,x]; linarith
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hQP : Q ≤ P := by
    change Q ≤ 2^(r+n)
    exact_mod_cast hQ.trans hcover
  have hH : (harmonic P:ℝ) ≤ 2*L := harmonic_le_twice_log hPX hL1
  have hH2 : (harmonic P:ℝ)^2 ≤ 4*L^2 := by nlinarith [harmonic_real_nonneg P]
  have hsmallR : (∑ d∈𝒪 1 R,primitiveErrorMass x d/(d.totient:ℝ)) ≤
      (R:ℝ)*(M*x*L^(-2*A-14)) := by
    apply small_conductor_mass_le (by positivity)
    intro d hd hdR χ hχ
    apply hsmall d hd ?_ χ hχ
    calc
      (d:ℝ) ≤ R := by exact_mod_cast hdR
      _ ≤ 2*L^(A+10) := hRhi
      _ ≤ L*L^(A+10) := mul_le_mul_of_nonneg_right hL (by positivity)
      _ = L^(A+11) := by rw [show A+11=1+(A+10) by ring,𝒷 hL0 1 (A+10),𝓎 ]
  have hsmallTotal : (∑ d∈𝒪 1 R,primitiveErrorMass x d/(d.totient:ℝ)) *
      (harmonic P:ℝ)^2 ≤ 8*M*x*L^(-A) := by
    calc
      _ ≤ (2*L^(A+10)*(M*x*L^(-2*A-14)))*(4*L^2) := by
        apply mul_le_mul (hsmallR.trans (mul_le_mul_of_nonneg_right hRhi (by positivity))) hH2
          (sq_nonneg _) (by positivity)
      _ = 8*M*x*L^(-A-2) := by
        conv_rhs => rw [show -A-2=(A+10)+(-2*A-14)+2 by ring,
          𝒷 hL0,𝒷 hL0,𝖉 ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (𝒩 hL1 (by linarith)) (by positivity)
  have hhi := highConductorBlockBound_log_le hA (show 2 ≤ X by omega) hL1 hPX
    hP hRlo hkL hT hTroot hpower
  have hhighTotal : ((n:ℝ)*highConductorBlockBound P X T R k)*(harmonic P:ℝ)^2 ≤
      192000*x*L^(-A) := by
    calc
      _ ≤ ((6*L)*(8000*x*L^(-A-3)))*(4*L^2) := by
        apply mul_le_mul (mul_le_mul hn hhi (highConductorBlockBound_nonneg _ _ _ _ _) (by positivity))
          hH2 (sq_nonneg _) (by positivity)
      _ = _ := by
        conv_rhs => rw [show -A=(-A-3)+1+2 by ring,𝒷 hL0,𝒷 hL0,
          𝓎 ,𝖉 ]
        ring
  have hlog2 : (Nat.log 2 X:ℝ) ≤ 6*L := by
    have hmono : Nat.log 2 X ≤ dyadicExponent (X+1:ℕ) := by
      unfold dyadicExponent
      rw [𝓷 ]
      exact (𝕴 (𝕤 X)).trans (𝕤 _)
    exact (by exact_mod_cast hmono : (Nat.log 2 X:ℝ) ≤ (dyadicExponent (X+1:ℕ):ℝ)).trans
      (vaughanBinaryExponent_bounds (show 2 ≤ X by omega) hL1).2
  have hlogP : 𝒢 (P:ℝ) ≤ L := log_nat_monotone hPX
  have hcost : (P:ℝ)*(Nat.log 2 X:ℝ)*𝒢 P ≤ 24*x*L^(-A) := by
    calc
      _ ≤ (4*x^(1/2:ℝ)*L^(-A-10))*(6*L)*L := by
        gcongr
      _ = 24*x^(1/2:ℝ)*L^(-A-8) := by
        rw [show -A-8=(-A-10)+1+1 by ring,𝒷 hL0,𝒷 hL0,𝓎 ]
        ring
      _ ≤ _ := by
        have hsx : x^(1/2:ℝ) ≤ x := by
          simpa only [𝓎 ] using (𝒩 hx1
            (by norm_num : (1/2:ℝ) ≤ 1))
        apply mul_le_mul (mul_le_mul_of_nonneg_left hsx (by norm_num : (0:ℝ) ≤ 24))
          (𝒩 hL1 (by linarith)) (by positivity) (by positivity)
  have hfinite := endpoint_errors_finite_vaughan_reduction_of_le X T k r n Q hk hQP
  apply hfinite.trans
  change ((∑ d∈𝒪 1 R,primitiveErrorMass x d/(d.totient:ℝ))+
    (n:ℝ)*highConductorBlockBound P X T R k)*(harmonic P:ℝ)^2+
      (P:ℝ)*(Nat.log 2 X:ℝ)*𝒢 P ≤ (8*M+192024)*x*L^(-A)
  rw [add_mul]
  nlinarith [hsmallTotal,hhighTotal,hcost]
theorem endpoint_errors_real_log_bound {A M x : ℝ} (hA : 0 < A) (hM : 0 ≤ M)
    (hx : 0 ≤ x) (hX : 16 ≤ ⌊x⌋₊) (hL : 2 ≤ 𝒢 (⌊x⌋₊:ℝ))
    (hpower : (𝒢 (⌊x⌋₊:ℝ))^(A+10) ≤ (⌊x⌋₊:ℝ)^(1/32:ℝ))
    (hsmall : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (𝒢 (⌊x⌋₊:ℝ))^(A+11) →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖primeCharacterError (⌊x⌋₊:ℝ) χ‖ ≤ M*(⌊x⌋₊:ℝ)*(𝒢 (⌊x⌋₊:ℝ))^(-2*A-14)) :
    (∑ q∈𝒪 1 ⌊x^(1/2:ℝ)*(𝒢 x)^(-(A+10))⌋₊,(endpointError x q:ℝ)) ≤
      ((8*M+192028)*(2:ℝ)^A)*x*(𝒢 x)^(-A) := by
  let X : ℕ := ⌊x⌋₊
  let Q : ℕ := ⌊x^(1/2:ℝ)*(𝒢 x)^(-(A+10))⌋₊
  let L : ℝ := 𝒢 (X:ℝ)
  have hX16 : (16:ℝ) ≤ X := by
    change (16:ℝ) ≤ (⌊x⌋₊:ℝ)
    exact_mod_cast hX
  have hX1 : (1:ℝ) ≤ X := by linarith
  have hX0 : (0:ℝ) < X := by linarith
  have hfloor : (X:ℝ) ≤ x := 𝓩 hx
  have hceil : x < (X:ℝ)+1 := 𝓋 x
  have hL1 : 1 ≤ L := by dsimp [L,X]; linarith
  have hL0 : 0 < L := by linarith
  have hloglo : L ≤ 𝒢 x := 𝓦 hX0 hfloor
  have hlogx0 : 0 < 𝒢 x := hL0.trans_le hloglo
  have hloghi : 𝒢 x ≤ 2*L :=
    calc
      _ ≤ 𝒢 (X+1:ℕ) := 𝓦 (hX0.trans_le hfloor) (by push_cast; linarith)
      _ ≤ _ := log_add_one_le_twice (by omega)
  have hroot : x^(1/2:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ) := by
    rw [←𝓣 ,←𝓣 ]
    calc
      _ ≤ 𝒥 (4*(X:ℝ)) := 𝓢 (by linarith)
      _ = _ := by rw [𝕍 (by norm_num : (0:ℝ) ≤ 4)]; norm_num
  have hQ : (Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*L^(-A-10) := by
    calc
      _ ≤ x^(1/2:ℝ)*(𝒢 x)^(-(A+10)) := 𝓩 (by positivity)
      _ ≤ (2*(X:ℝ)^(1/2:ℝ))*L^(-(A+10)) := mul_le_mul hroot
        (𝓨 hL0 hloglo (by linarith)) (by positivity) (by positivity)
      _ = _ := by congr 1; congr 1; ring
  have hneg : L^(-A-10) ≤ 1 := by
    simpa only [𝕂 ] using 𝒩 hL1
      (show -A-10 ≤ 0 by linarith)
  have hQX : Q ≤ X := by
    have hrootsmall : 2*(X:ℝ)^(1/2:ℝ) ≤ X := by
      rw [←𝓣 ]
      have hs : 𝒥 (X:ℝ) ≤ (X:ℝ)/2 := by
        apply (𝔳 (by positivity)).mpr
        nlinarith
      linarith
    have hh₁ : 2*(X:ℝ)^(1/2:ℝ)*L^(-A-10) ≤ 2*(X:ℝ)^(1/2:ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hneg
        (by positivity : 0 ≤ 2*(X:ℝ)^(1/2:ℝ))
    have hh : (Q:ℝ) ≤ X := hQ.trans (hh₁.trans hrootsmall)
    exact_mod_cast hh
  have hnat := endpoint_errors_nat_log_bound hA hM hX hL hpower hQ hsmall
  have hH : (harmonic Q:ℝ) ≤ 2*L := harmonic_le_twice_log hQX hL1
  have habs : L^2 ≤ (X:ℝ)*L^(-A) := by
    convert rpow_absorption_of_exponents (c:=2) hX1 hL1 hpower
      (show A+2 ≤ A+10 by linarith) (show (1/32:ℝ) ≤ 1 by norm_num) using 1 <;> norm_num
  have htotal : (∑ q∈𝒪 1 Q,(endpointError x q:ℝ)) ≤
      (8*M+192028)*(X:ℝ)*L^(-A) := by
    have hh := sum_endpointError_le_floor_add_harmonic hx Q
    have hH2 : (harmonic Q:ℝ)^2 ≤ 4*L^2 := by nlinarith [harmonic_real_nonneg Q]
    nlinarith [hnat,hh,habs,hH2]
  have hlogscale : L^(-A) ≤ (2:ℝ)^A*(𝒢 x)^(-A) := by
    calc
      _ ≤ (𝒢 x/2)^(-A) := 𝓨 (by linarith)
        (by linarith) (by linarith)
      _ = _ := by
        rw [Ś (by linarith : 0 ≤ 𝒢 x) (by norm_num : (0:ℝ) ≤ 2),
          𝓅 (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul]
        ring
  apply htotal.trans
  calc
    _ ≤ (8*M+192028)*x*((2:ℝ)^A*(𝒢 x)^(-A)) := by gcongr
    _ = _ := by ring
theorem bombieriVinogradov_of_siegelWalfisz (hs : SiegelWalfisz) : BombieriVinogradov := by
  intro A hA
  obtain ⟨M,hM,x₀,hx₀,hSW⟩ := hs (2*A+14) (A+11) (by linarith) (by linarith)
  refine ⟨A+10,by linarith,(8*M+192028)*(2:ℝ)^A,by positivity,?_⟩
  have hf : Tendsto (fun x : ℝ => (⌊x⌋₊:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  have he : ∀ᶠ x : ℝ in atTop,
      (∑ q∈𝒪 1 ⌊x^(1/2:ℝ)*(𝒢 x)^(-(A+10))⌋₊,(endpointError x q:ℝ)) ≤
        ((8*M+192028)*(2:ℝ)^A)*x*(𝒢 x)^(-A) := by
    filter_upwards [eventually_ge_atTop (0:ℝ),
      tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (16:ℕ)),
      (Ň.comp hf).eventually_ge_atTop 2,
      hf.eventually_ge_atTop x₀,
      hf.eventually (eventually_log_rpow_le_rpow (A+10) (by norm_num : (0:ℝ)<1/32))]
      with x hx hX hL hxsw hp
    apply endpoint_errors_real_log_bound hA hM.le hx hX hL hp
    intro d hd hdL χ hχ
    convert hSW (⌊x⌋₊:ℝ) hxsw d hd hdL χ hχ using 1
    congr 1
    congr 1
    ring
  obtain ⟨z,hz⟩ := eventually_atTop.mp he
  refine ⟨max z 2,by linarith [le_max_right z (2:ℝ)],?_⟩
  intro x hx
  exact hz x ((le_max_left z (2:ℝ)).trans hx)
open Complex Filter Topology
noncomputable def poleRemovedL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q else χ.LFunction
noncomputable def primeLogDerivativeRegular {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -deriv (poleRemovedL χ) s / poleRemovedL χ s
theorem poleRemovedL_differentiable {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : Differentiable ℂ (poleRemovedL χ) := by
  unfold poleRemovedL
  split_ifs with hχ
  · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  · exact DirichletCharacter.differentiable_LFunction hχ
theorem poleRemovedL_ne_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 ≤ s.re) :
    poleRemovedL χ s ≠ 0 := by
  unfold poleRemovedL
  split_ifs with hχ
  · rcases eq_or_ne s 1 with rfl | hs1
    · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
    · rw [DirichletCharacter.LFunctionTrivChar₁, 𝓴 hs1]
      refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
theorem primeLogDerivativeRegular_analyticAt {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : poleRemovedL χ s ≠ 0) :
    AnalyticAt ℂ (primeLogDerivativeRegular χ) s := by
  have h := (poleRemovedL_differentiable χ).analyticAt s
  exact h.deriv.neg.div h hs
theorem primeLogDerivativeRegular_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    primeLogDerivativeRegular χ s =
      LSeries (fun n : ℕ => χ (n : ZMod q) * (𝒜 n : ℂ)) s -
        (if χ = 1 then 1 / (s - 1) else 0) := by
  have hs1 : s ≠ 1 := by intro h; simp [h] at hs
  have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  change LSeries (fun n : ℕ => χ (n : ZMod q) * (𝒜 n : ℂ)) s =
    -deriv (LSeries (fun n : ℕ => χ (n : ZMod q))) s /
      LSeries (fun n : ℕ => χ (n : ZMod q)) s at hL
  rw [hL, ← DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
  by_cases hχ : χ = 1
  · subst χ
    have hn := DirichletCharacter.LFunction_ne_zero_of_one_le_re
      (1 : DirichletCharacter ℂ q) (.inr hs1) hs.le
    simp only [primeLogDerivativeRegular, poleRemovedL, ↓reduceIte]
    rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1,
      DirichletCharacter.LFunctionTrivChar₁, 𝓴 hs1]
    change -((s-1)*deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) s +
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s) /
      ((s-1)*DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s) = _
    field_simp
    ring
  · simp [primeLogDerivativeRegular, poleRemovedL, hχ]
end LargePrimeGaps
end OAI
-- DirichletGrowth
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
noncomputable def discrepancyTail (A : ℝ → ℂ) (u : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi u, A t * (t:ℂ)^(-(s+1))
lemma discrepancyTail_integrable {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (hD : 0 ≤ D)
    (hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t => A t * (t:ℂ)^(-(s+1))) (Ioi u) := by
  have hp : (-(s+1)).re < -1 := by simp only [neg_re,add_re,one_re]; linarith
  have hi := (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
  have hm := (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
  refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, 𝒱 , abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)
lemma discrepancyTail_norm_le {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (_hD : 0 ≤ D)
    (_hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    ‖discrepancyTail A u s‖ ≤ D * u^(-s.re)/s.re := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu).const_mul D
  calc
    _ ≤ ∫ t in Ioi u, D*t^(-s.re-1) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
      simp only [neg_re,add_re,one_re,neg_add_rev]
      have he : -1 + -s.re = -s.re-1 := by ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (hbound t ht) (𝒿 (hu.trans ht).le _)
    _ = _ := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu]
      ring_nf
lemma discrepancyTail_eq_mellin {A : ℝ → ℂ} {u : ℝ} (hu : 0 ≤ u) (s : ℂ) :
    discrepancyTail A u s = mellin ((Ioi u).indicator A) (-s) := by
  rw [mellin]
  simp_rw [←Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  have he : Ioi u ∩ Ioi 0 = Ioi u := Set.inter_eq_left.mpr (fun t ht => hu.trans_lt ht)
  rw [he]
  unfold discrepancyTail
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  ring
lemma discrepancyTail_differentiableAt {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (hD : 0 ≤ D)
    (hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (discrepancyTail A u) s := by
  let B := (Ioi u).indicator A
  have hm : Measurable B := hA.indicator measurableSet_Ioi
  have hb : ∀ t, ‖B t‖ ≤ D := by
    intro t
    by_cases ht : u < t
    · simpa [B,ht] using hbound t ht
    · simpa [B,ht] using hD
  have hloc : LocallyIntegrableOn B (Ioi 0) :=
    ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
      (.of_forall (fun t => (hb t).trans (le_abs_self D)))).locallyIntegrableOn _
  have htop : B =O[atTop] (fun t : ℝ => t^(-(0:ℝ))) := by
    refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
    intro t
    simpa using hb t
  have hbot : B =O[𝓝[>] 0] (fun t : ℝ => t^(-(-s.re-1))) := by
    refine isBigO_iff.mpr ⟨0,?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
    simp [B,not_lt.mpr ht.le]
  have hd := mellin_differentiableAt_of_isBigO_rpow hloc htop
    (by simpa using hs : (-s).re < 0) hbot (by simp : -s.re-1 < (-s).re)
  have he : discrepancyTail A u = fun z => mellin B (-z) := funext (discrepancyTail_eq_mellin hu.le)
  rw [he]
  exact hd.comp s differentiableAt_id.neg
open Finset
lemma periodic_sum_norm_le {f : ℕ → ℂ} {q : ℕ} (hq : 0 < q)
    (hp : ∀ n, f (q+n) = f n) (hz : ∑ n ∈ range q, f n = 0)
    (hb : ∀ n, ‖f n‖ ≤ 1) (N : ℕ) : ‖∑ n ∈ range N, f n‖ ≤ q := by
  induction N using 𝕖 with
  | h N ih =>
    by_cases hN : N < q
    · calc
        _ ≤ ∑ n ∈ range N, ‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ range N, (1:ℝ) := sum_le_sum (fun n _ => hb n)
        _ = N := by simp
        _ ≤ q := by exact_mod_cast hN.le
    · have he : q+(N-q) = N := 𝔹 (not_lt.mp hN)
      rw [←he, sum_range_add, hz, zero_add]
      simp_rw [hp]
      exact ih _ (𝖖 (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
lemma char_sum_range_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : ∑ n ∈ range q, χ (n : ZMod q) = 0 := by
  rw [←Fin.sum_univ_eq_sum_range]
  have he := (ľ q).toEquiv.sum_comp χ
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    have hz := he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
    change (∑ i : Fin (q+1), χ i) = 0 at hz
    calc
      _ = ∑ i : Fin (q+1), χ (i : Fin (q+1)) := by
        apply 𝒦 rfl
        intro i hi
        congr 1
        exact Fin.cast_val_eq_self i
      _ = 0 := hz
lemma char_sum_Icc_norm_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (N : ℕ) : ‖∑ n ∈ Icc 1 N, χ (n : ZMod q)‖ ≤ q+1 := by
  have hr := periodic_sum_norm_le (NeZero.pos q)
    (f := fun n => χ (n : ZMod q)) (by intro n; simp)
    (char_sum_range_zero hχ) (fun n => χ.norm_le_one _) (N+1)
  have he : ∑ n ∈ range (N+1), χ (n : ZMod q) =
      χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q) := by
    rw [𝕊 , ←𝓾 (𝓿 N)]
    simp
  rw [he] at hr
  calc
    _ = ‖(χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q)) - χ 0‖ := by congr 1; ring
    _ ≤ ‖χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q)‖ + ‖χ 0‖ := norm_sub_le _ _
    _ ≤ q+1 := add_le_add hr (χ.norm_le_one _)
noncomputable def seriesDiscrepancy (f : ℕ → ℂ) (c : ℂ) (t : ℝ) : ℂ :=
  (∑ n ∈ Icc 1 ⌊t⌋₊, f n) - c*t
lemma measurable_seriesDiscrepancy (f : ℕ → ℂ) (c : ℂ) :
    Measurable (seriesDiscrepancy f c) := by
  exact ((measurable_of_countable (fun N : ℕ => ∑ n ∈ Icc 1 N, f n)).comp
    Nat.measurable_floor).sub (measurable_const.mul 𝓽.measurable )
noncomputable def regularSeries (f : ℕ → ℂ) (c : ℂ) (s : ℂ) : ℂ :=
  c+s*discrepancyTail (seriesDiscrepancy f c) 1 s
lemma regularSeries_differentiableAt {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (regularSeries f c) s := by
  exact (differentiableAt_const c).add (differentiableAt_id.mul
    (discrepancyTail_differentiableAt zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs))
lemma regularSeries_eq_LSeries_sub {f : ℕ → ℂ} {c : ℂ} {D : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ 1) (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 1 < s.re) :
    regularSeries f c s = LSeries f s - c/(s-1) := by
  have hO : (fun n => ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)) := by
    refine isBigO_iff.mpr ⟨1, .of_forall (fun n => ?_)⟩
    simp only [𝓎 , one_mul, 𝒱 ]
    rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
    calc
      _ ≤ ∑ _k ∈ Icc 1 n, (1:ℝ) := sum_le_sum (fun n _ => hf n)
      _ ≤ |(n:ℝ)| := by simp
  rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
  have hiA := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb
    (zero_lt_one.trans hs)
  have hi := integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one
  have he (t : ℝ) (ht : 1 < t) :
      (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t:ℂ)^(-(s+1)) =
      seriesDiscrepancy f c t * (t:ℂ)^(-(s+1)) + c*(t:ℂ)^(-s) := by
    have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
    have ht1 : (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s) := by
      nth_rw 1 [←𝔱 (t:ℂ)]
      rw [←𝔲 _ _ ht0]
      congr 1
      ring
    dsimp [seriesDiscrepancy]
    rw [sub_mul, mul_assoc c, ht1]
    ring
  have hs0 : s-1 ≠ 0 := by intro h; have := congrArg 𝓒 h; simp at this; linarith
  have hv : ∫ t in Ioi (1:ℝ), (t:ℂ)^(-s) = 1/(s-1) := by
    rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one]
    simp only [ofReal_one, one_cpow]
    have he : -s+1 = -(s-1) := by ring
    rw [he, neg_div_neg_eq]
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    integral_add hiA (hi.const_mul c), integral_const_mul, hv]
  dsimp [regularSeries,discrepancyTail]
  field_simp [hs0]
  ring
lemma sum_Icc_zero_eq {f : ℕ → ℂ} (hf : f 0 = 0) (N : ℕ) :
    ∑ k ∈ Icc 0 N, f k = ∑ k ∈ Icc 1 N, f k := by
  rw [←𝓾 (𝓿 N)]
  simp [hf]
lemma weighted_sum_abel {f : ℕ → ℂ} (hf : f 0 = 0) {N : ℕ} (hN : 1 ≤ N)
    {s : ℂ} (hs : 0 < s.re) :
    ∑ n ∈ Icc 1 N, f n * (n:ℂ)^(-s) =
      (∑ n ∈ Icc 1 N, f n)*(N:ℂ)^(-s) +
        s*∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1)) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hs0 : s ≠ 0 := ċ hs
  have hd (t:ℝ) (ht : t ∈ Set.Icc 1 (N:ℝ)) :
      HasDerivAt (fun t : ℝ => (t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t := by
    rw [show -(s+1) = -s-1 by ring]
    exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr hs0)
  have hcont : ContinuousOn (fun t : ℝ => (-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)) := by
    intro t ht
    exact (continuousAt_const.mul (ę _ _
      (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
  have hi : IntegrableOn (deriv (fun t:ℝ => (t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
  have ha := sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht => (hd t (by simpa using ht)).differentiableAt) (by simpa using hi)
  have he : (insert 1 (𝒵 1 N) : Finset ℕ) = 𝒪 1 N := by
    ext k
    simp only [𝕩 ,𝓑 ,𝒳 ]
    omega
  have hint : (∫ t in Set.Ioc (1:ℝ) (N:ℝ),
      deriv (fun t:ℝ => (t:ℂ)^(-s)) t * ∑ k ∈ Icc 0 ⌊t⌋₊, f k) =
      (-s)*∫ t in (1:ℝ)..N, (∑ k ∈ Icc 1 ⌊t⌋₊, f k)*(t:ℂ)^(-(s+1)) := by
    rw [intervalIntegral.integral_of_le hNR, ←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,sum_Icc_zero_eq hf]
    ring
  simp only [𝔖 , 𝓙 , 𝓳 ] at ha
  rw [hint] at ha
  simp only [one_cpow,one_mul,sum_Icc_zero_eq hf,ĵ ,sum_singleton] at ha
  conv_lhs => rw [←he,sum_insert (by simp)]
  simp only [𝔖 ,one_cpow,mul_one]
  simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
  rw [ha]
  ring
lemma cpow_sub_eq_mul_intervalIntegral {N : ℝ} (hN : 1 ≤ N) (s : ℂ) :
    (N:ℂ)^(1-s)-1 = (1-s)*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
  by_cases hs : s = 1
  · subst s
    simp
  · have hn : (0:ℝ) ∉ 𝖘 1 N := by rw [𝔫 hN]; simp
    rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
    simp only [𝓳 ,one_cpow]
    have he : -s+1 = 1-s := by ring
    rw [he]
    field_simp
lemma regularSeries_cutoff {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hf : f 0 = 0)
    (hD : 0 ≤ D) (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D)
    {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    regularSeries f c s = (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) -
      seriesDiscrepancy f c N * (N:ℂ)^(-s) +
      s*discrepancyTail (seriesDiscrepancy f c) N s -
      c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (N:ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
  have hi := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs
  have htail := intervalIntegral.integral_Ioi_sub_Ioi hi hNR
  have hp : ∀ t ∈ Set.Icc (1:ℝ) (N:ℝ),
      (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s) := by
    intro t ht
    have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
    nth_rw 1 [←𝔱 (t:ℂ)]
    rw [←𝔲 _ _ ht0]
    congr 1
    ring
  have hip : IntervalIntegrable (fun t:ℝ => (t:ℂ)^(-s)) volume 1 N :=
    intervalIntegral.intervalIntegrable_cpow (.inr (by rw [𝔫 hNR]; simp))
  have hiA : IntervalIntegrable (fun t:ℝ => seriesDiscrepancy f c t*(t:ℂ)^(-(s+1))) volume 1 N :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
  have hint : (∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1))) =
      (∫ t in (1:ℝ)..N, seriesDiscrepancy f c t*(t:ℂ)^(-(s+1))) +
        c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
    rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_add hiA (hip.const_mul c)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [𝔫 hNR] at ht
    dsimp [seriesDiscrepancy]
    rw [sub_mul,mul_assoc c,hp t ht]
    ring
  have hab := weighted_sum_abel hf hN hs
  rw [hint, ←htail] at hab
  have hpow : (N:ℂ)*(N:ℂ)^(-s) = (N:ℂ)^(1-s) := by
    nth_rw 1 [←𝔱 (N:ℂ)]
    rw [←𝔲 _ _ hn0]
    congr 1
  have hc := cpow_sub_eq_mul_intervalIntegral hNR s
  simp only [𝓙 ] at hc
  dsimp [regularSeries,discrepancyTail]
  rw [hab]
  simp only [seriesDiscrepancy,𝓷 ,𝓙 ]
  rw [sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
  ring
lemma sum_cpow_norm_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {ε : ℝ} (hε : 0 < ε)
    {s : ℂ} (hs : 1-ε ≤ s.re) {N : ℕ} (_hN : 1 ≤ N) :
    ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ ≤
      (∑' n : ℕ, (n:ℝ)^(-1-ε)) * (N:ℝ)^(2*ε) := by
  have hsumm : Summable (fun n : ℕ => (n:ℝ)^(-1-ε)) :=
    ň.mpr (by linarith)
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ‖f n*(n:ℂ)^(-s)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε) := by
      apply sum_le_sum
      intro n hn
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      have hnN : (n:ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hn).2
      have hn0 := zero_lt_one.trans_le hn1
      rw [norm_mul]
      have hn0C : (n:ℂ) = ((n:ℝ):ℂ) := by simp
      rw [hn0C,𝓈 hn0,𝔒 ]
      calc
        _ ≤ (n:ℝ)^(-s.re) := by
          simpa using mul_le_mul_of_nonneg_right (hf n) (𝒿 hn0.le (-s.re))
        _ ≤ (n:ℝ)^(-1+ε) := 𝒩 hn1 (by linarith)
        _ = (n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε) := by rw [←𝒷 hn0]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (𝓥 hn0.le hnN (by positivity))
          (𝒿 hn0.le _)
    _ = (∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε) := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hsumm.sum_le_tsum _ (fun n _ => 𝒿 n.cast_nonneg _))
      (𝒿 N.cast_nonneg _)
lemma norm_intervalIntegral_cpow_le {ε N : ℝ} (hε : 0 < ε) (hN : 1 ≤ N)
    {s : ℂ} (hs : 1-ε ≤ s.re) :
    ‖∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ N^ε/ε := by
  have hn : (0:ℝ) ∉ 𝖘 1 N := by rw [𝔫 hN]; simp
  calc
    _ ≤ ∫ t in (1:ℝ)..N, t^(-1+ε) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hN
        (.of_forall (fun t ht => ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
      rw [𝓈 (zero_lt_one.trans ht.1),𝔒 ]
      exact 𝒩 ht.1.le (by linarith)
    _ = (N^ε-1)/ε := by
      rw [integral_rpow (.inl (by linarith : -1 < -1+ε))]
      have he : -1+ε+1 = ε := by ring
      simp [he]
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hε.le
lemma regularSeries_norm_cutoff {f : ℕ → ℂ} {c : ℂ} {D ε : ℝ}
    (hf0 : f 0 = 0) (hf : ∀ n, ‖f n‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hD : 0 ≤ D)
    (hb : ∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D)
    (hε : 0 < ε) (hε1 : ε ≤ 1/2) {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 1-ε ≤ s.re) (hNs : D*(1+‖s‖) ≤ N) :
    ‖regularSeries f c s‖ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNP := zero_lt_one.trans_le hNR
  have hs0 : 0 < s.re := by linarith
  have hhalf : 1/2 ≤ s.re := by linarith
  have htail := discrepancyTail_norm_le hNP hD (measurable_seriesDiscrepancy f c)
    (fun t ht => hb t (hNR.trans ht.le)) hs0
  have hboundary : ‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ ≤ D*(N:ℝ)^(-s.re) := by
    rw [norm_mul, ←𝓙 N, 𝓈 hNP,𝔒 ]
    exact mul_le_mul_of_nonneg_right (hb _ hNR) (𝒿 hNP.le _)
  have hsmall : ‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
      ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖ ≤ 2*(N:ℝ)^ε := by
    have ht : D*(N:ℝ)^(-s.re)/s.re ≤ 2*D*(N:ℝ)^(-s.re) := by
      apply (div_le_iff₀ hs0).mpr
      have hn := 𝒿 hNP.le (-s.re)
      nlinarith [mul_nonneg hD hn,mul_nonneg (mul_nonneg hD hn) (sub_nonneg.mpr hhalf)]
    have he : (N:ℝ)*(N:ℝ)^(-s.re) ≤ (N:ℝ)^ε := by
      nth_rw 1 [←𝓎 (N:ℝ)]
      rw [←𝒷 hNP]
      apply 𝒩 hNR
      linarith
    calc
      _ ≤ D*(N:ℝ)^(-s.re) + ‖s‖*(2*D*(N:ℝ)^(-s.re)) := by
        nth_rw 2 [norm_mul]
        exact add_le_add hboundary (mul_le_mul_of_nonneg_left (htail.trans ht) (norm_nonneg s))
      _ ≤ 2*(N:ℝ)*(N:ℝ)^(-s.re) := by
        have hcoeff : D+2*‖s‖*D ≤ 2*(N:ℝ) := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hcoeff) (𝒿 hNP.le (-s.re))]
      _ ≤ _ := by nlinarith [he]
  have hi : ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ (N:ℝ)^ε/ε := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans (by
      simpa using norm_intervalIntegral_cpow_le hε hNR hs)
  have hp : (N:ℝ)^ε ≤ (N:ℝ)^(2*ε) := 𝒩 hNR (by linarith)
  rw [regularSeries_cutoff hf0 hD (fun t ht => hb t ht.le) hN hs0]
  calc
    _ ≤ ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ +
        (‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
        ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖) +
        ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := by
      calc
        _ ≤ ‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) - seriesDiscrepancy f c N * (N:ℂ)^(-s) +
             s*discrepancyTail (seriesDiscrepancy f c) N s‖ +
             ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := norm_sub_le _ _
        _ ≤ (‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) - seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
             ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖) +
             ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ _ := by
          have htri := norm_sub_le (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) (seriesDiscrepancy f c N * (N:ℂ)^(-s))
          linarith
    _ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^ε+(N:ℝ)^ε/ε := add_le_add (add_le_add (sum_cpow_norm_le hf hε hs hN) hsmall) hi
    _ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε := by
        linarith [div_le_div_of_nonneg_right hp hε.le]
    _ = _ := by ring
lemma regularSeries_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℕ → ℂ) (c : ℂ) (D : ℝ),
      f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
      (∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D) →
      ∀ s : ℂ, 1-ε ≤ s.re →
      ‖regularSeries f c s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε) := by
  let K₀ := (∑' n : ℕ, (n:ℝ)^(-1-ε))+2+1/ε
  have hK₀ : 0 < K₀ := by
    have ht : 0 ≤ ∑' n : ℕ, (n:ℝ)^(-1-ε) := tsum_nonneg (fun n => 𝒿 n.cast_nonneg _)
    dsimp [K₀]
    positivity
  refine ⟨K₀*2^(2*ε), by positivity, ?_⟩
  intro f c D hf0 hf hc hD hb s hs
  let B := (D+1)*(‖s‖+2)
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [norm_nonneg s]
  let N := ⌈B⌉₊
  have hBN : B ≤ (N:ℝ) := 𝕀 B
  have hN : 1 ≤ N := by exact_mod_cast (hB.trans hBN)
  have hN2 : (N:ℝ) ≤ 2*B := by
    have := 𝕮 (zero_lt_one.trans_le hB).le
    change (N:ℝ) < B+1 at this
    linarith
  have hcut := regularSeries_norm_cutoff hf0 hf hc hD hb hε hε1 hN hs
    (show D*(1+‖s‖) ≤ (N:ℝ) from (by dsimp [B] at hBN; nlinarith [norm_nonneg s]))
  calc
    _ ≤ K₀*(N:ℝ)^(2*ε) := hcut
    _ ≤ K₀*(2*B)^(2*ε) := mul_le_mul_of_nonneg_left
      (𝓥 N.cast_nonneg hN2 (by positivity)) hK₀.le
    _ = _ := by rw [𝓠 (by norm_num) (by linarith : 0 ≤ B)]; ring
def positiveCoefficients (f : ℕ → ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else f n
lemma positiveCoefficients_zero (f : ℕ → ℂ) : positiveCoefficients f 0 = 0 := by simp [positiveCoefficients]
lemma positiveCoefficients_norm_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (n : ℕ) :
    ‖positiveCoefficients f n‖ ≤ 1 := by
  by_cases hn : n=0 <;> simp [positiveCoefficients,hn,hf]
lemma sum_positiveCoefficients (f : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, positiveCoefficients f n = ∑ n ∈ Icc 1 N, f n := by
  apply sum_congr rfl
  intro n hn
  simp [positiveCoefficients,show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
lemma LSeries_positiveCoefficients (f : ℕ → ℂ) (s : ℂ) :
    LSeries (positiveCoefficients f) s = LSeries f s := by
  apply LSeries_congr
  intro n hn
  simp [positiveCoefficients,hn]
lemma discrepancy_character_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (t : ℝ) :
    ‖seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) 0 t‖ ≤ q+1 := by
  simpa [seriesDiscrepancy,sum_positiveCoefficients] using char_sum_Icc_norm_le hχ ⌊t⌋₊
lemma discrepancy_constant_bound {t : ℝ} (ht : 1 ≤ t) :
    ‖seriesDiscrepancy (positiveCoefficients (fun _ => 1)) 1 t‖ ≤ 1 := by
  simp only [seriesDiscrepancy,sum_positiveCoefficients,𝔙 ,nsmul_eq_mul,
    mul_one,𝖑 ,𝕵 ,one_mul]
  rw [←𝓙 ,←𝓲 ,𝒴 ,𝒱 ]
  have ht0 := (show (0:ℝ) ≤ t by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr (𝓩 ht0))]
  have := 𝓋 t
  linarith
lemma regularSeries_character_eq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) 0 s = χ.LFunction s := by
  let f := positiveCoefficients (fun n => χ (n : ZMod q))
  have hfrac : AnalyticOnNhd ℂ (regularSeries f 0) {s : ℂ | 0 < s.re} := by
    apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
    intro s hs
    exact (regularSeries_differentiableAt (by positivity : (0:ℝ) ≤ q+1)
      (fun t _ => discrepancy_character_bound hχ t) hs).differentiableWithinAt
  have hL : AnalyticOnNhd ℂ χ.LFunction {s : ℂ | 0 < s.re} :=
    fun s _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt s
  have he : regularSeries f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))] with z hz
    rw [regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
      (by positivity : (0:ℝ) ≤ q+1) (fun t _ => discrepancy_character_bound hχ t) hz]
    simp only [zero_div,sub_zero]
    rw [LSeries_positiveCoefficients,DirichletCharacter.LFunction_eq_LSeries χ hz]
  exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s:ℂ | 0<s.re} by norm_num) he hs
lemma LFunction_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1-ε ≤ s.re →
      ‖χ.LFunction s‖ ≤ K*((q+2)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := regularSeries_norm_small_power hε hε1
  refine ⟨K,hK,fun q _ χ hχ s hs => ?_⟩
  have he := h _ 0 (q+1) (positiveCoefficients_zero _) (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
    (by simp) (by positivity) (fun t _ => discrepancy_character_bound hχ t) s hs
  rw [regularSeries_character_eq hχ (by linarith)] at he
  convert he using 1
  congr 3
  ring
lemma regularSeries_deriv_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℕ → ℂ) (c : ℂ) (D : ℝ),
      f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
      (∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D) →
      ∀ s : ℂ, 1-ε/2 ≤ s.re →
      ‖deriv (regularSeries f c) s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := regularSeries_norm_small_power hε hε1
  refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
  intro f c D hf0 hf hc hD hb s hs
  have hε2 : 0 < ε/2 := by positivity
  have hre (z:ℂ) (hz : dist z s ≤ ε/2) : 1-ε ≤ z.re := by
    have hd := 𝓁 (s-z)
    rw [𝓮 ,←dist_eq_norm,dist_comm] at hd
    linarith
  have hd : DiffContOnCl ℂ (regularSeries f c) (Metric.ball s (ε/2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hε2.ne']
    intro z hz
    exact (regularSeries_differentiableAt hD (fun t ht => hb t ht.le) (by
      have := hre z (Metric.mem_closedBall.mp hz)
      linarith)).differentiableWithinAt
  have hbnd (z:ℂ) (hz : z ∈ Metric.sphere s (ε/2)) :
      ‖regularSeries f c z‖ ≤ K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε) := by
    have hdist := Metric.mem_sphere.mp hz
    have hzR := hre z hdist.le
    have hnorm : ‖z‖+2 ≤ 2*(‖s‖+2) := by
      have : ‖z‖ ≤ dist z s + ‖s‖ := by simpa [dist_eq_norm] using norm_add_le (z-s) s
      rw [hdist] at this
      nlinarith [norm_nonneg s]
    calc
      _ ≤ K*((D+1)*(‖z‖+2))^(2*ε) := h f c D hf0 hf hc hD hb z hzR
      _ ≤ K*(2*((D+1)*(‖s‖+2)))^(2*ε) := mul_le_mul_of_nonneg_left
        (𝓥 (by positivity) (by nlinarith) (by positivity)) hK.le
      _ = _ := by rw [𝓠 (by positivity) (by positivity)]; ring
  have hder := 𝔓 hε2 hd hbnd
  convert hder using 1
  ring
end LargePrimeGaps
end OAI
-- TaylorBounds
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
open Finset
open Complex Filter Topology Finset
lemma power_series_tail_bound {a : ℕ → ℝ} {M r z : ℝ} (_hM : 0 ≤ M)
    (hr : 0 < r) (hz : 0 ≤ z) (hzr : z < r)
    (hb : ∀ n, |a n| ≤ M/r^n) (N : ℕ) :
    |∑' n : ℕ, a (n+N)*z^(n+N)| ≤ M*(z/r)^N/(1-z/r) := by
  have hρ : 0 ≤ z/r := div_nonneg hz hr.le
  have hρ1 : z/r < 1 := (div_lt_one hr).mpr hzr
  have hg := (summable_geometric_of_lt_one hρ hρ1).mul_left (M*(z/r)^N)
  have hbound (n : ℕ) : ‖a (n+N)*z^(n+N)‖ ≤ (M*(z/r)^N)*(z/r)^n := by
    rw [𝒱 ,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
    calc
      _ ≤ (M/r^(n+N))*z^(n+N) := mul_le_mul_of_nonneg_right (hb _) (pow_nonneg hz _)
      _ = M*(z/r)^(n+N) := by rw [div_pow]; ring
      _ = _ := by rw [pow_add]; ring
  have hn := hg.of_nonneg_of_le (fun n => norm_nonneg _) hbound
  calc
    _ = ‖∑' n : ℕ, a (n+N)*z^(n+N)‖ := (𝒱 _).symm
    _ ≤ ∑' n : ℕ, ‖a (n+N)*z^(n+N)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, (M*(z/r)^N)*(z/r)^n := hn.tsum_le_tsum hbound hg
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ hρ1]; rfl
lemma residue_lower_bound_of_taylor {a : ℕ → ℝ} {R M r z : ℝ} {N : ℕ}
    (hM : 0 ≤ M) (hr : 0 < r) (hz : 1 < z) (hzr : z < r)
    (hb : ∀ n, |a n| ≤ M/r^n) (ha0 : 1-R ≤ a 0)
    (ha : ∀ n, -R ≤ a n) (hN : 1 ≤ N)
    (hvalue : (∑' n : ℕ, a n*z^n) ≤ R/(z-1))
    (htail : M*(z/r)^N/(1-z/r) ≤ 1/2) :
    (z-1)/2 ≤ R*z^N := by
  have heach : ∀ n, (if n=0 then 1 else (0:ℝ)) - R*z^n ≤ a n*z^n := by
    intro n
    by_cases hn : n=0
    · simpa [hn] using ha0
    · simp only [hn,↓reduceIte,zero_sub]
      nlinarith [mul_le_mul_of_nonneg_right (ha n) (pow_nonneg (zero_lt_one.trans hz).le n)]
  have hsum := 𝒬 (s := range N) (fun n _ => heach n)
  have hzero : (∑ n ∈ range N, if n=0 then 1 else (0:ℝ)) = 1 := by
    simp [show 0 < N by omega]
  rw [sum_sub_distrib,hzero,←mul_sum] at hsum
  have htail' := power_series_tail_bound hM hr (zero_lt_one.trans hz).le hzr hb N
  have ht : -(1/2:ℝ) ≤ ∑' n : ℕ, a (n+N)*z^(n+N) := by
    have := (abs_le.mp (htail'.trans htail)).1
    linarith
  have hs : Summable (fun n : ℕ => a n*z^n) := by
    have hρ : 0 ≤ z/r := by positivity
    have hρ1 : z/r < 1 := (div_lt_one hr).mpr hzr
    apply ((summable_geometric_of_lt_one hρ hρ1).mul_left M).of_norm_bounded
    intro n
    rw [𝒱 ,abs_mul,abs_of_nonneg (pow_nonneg (zero_lt_one.trans hz).le _)]
    calc
      _ ≤ (M/r^n)*z^n := mul_le_mul_of_nonneg_right (hb _) (pow_nonneg (zero_lt_one.trans hz).le _)
      _ = M*(z/r)^n := by rw [div_mul_eq_mul_div,div_pow]; ring
  have hdecomp := hs.sum_add_tsum_nat_add N
  have hm : 1/2 ≤ R/(z-1)+R*(∑ n ∈ range N, z^n) := by linarith
  have hgeom := geom_sum_mul z N
  have hv := (le_div_iff₀ (sub_pos.mpr hz)).mp
    (show (1/2:ℝ) ≤ (R+R*(∑ n ∈ range N, z^n)*(z-1))/(z-1) from by
      rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
      exact hm)
  have hid : R+R*(∑ n ∈ range N, z^n)*(z-1) = R*z^N := by
    rw [mul_assoc R, hgeom]
    ring
  rw [hid] at hv
  linarith
noncomputable def signedTaylorCoeff (H : ℂ → ℂ) (n : ℕ) : ℝ :=
  (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re
lemma signedTaylorCoeff_hasSum {H : ℂ → ℂ} {r z : ℝ}
    (hf : DifferentiableOn ℂ H (Metric.ball 2 r)) (hz : |z| < r) :
    HasSum (fun n => signedTaylorCoeff H n*z^n) (H ((2-z:ℝ):ℂ)).re := by
  have hmem : ((2-z:ℝ):ℂ) ∈ Metric.ball (2:ℂ) r := by
    rw [Metric.mem_ball,dist_eq_norm]
    have he : ((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ) := by push_cast; ring
    simpa [he,𝒴 ,𝒱 ] using hz
  have hs := (ď hf hmem).map 𝖟 𝔤 
  change HasSum (fun n => ((n.factorial:ℂ)⁻¹ *
    ((((2-z:ℝ):ℂ)-2)^n * iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
  convert hs using 1
  funext n
  dsimp [signedTaylorCoeff]
  have he : ((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ) := by push_cast; ring
  rw [he, show (-(z:ℂ))^n = (-1:ℂ)^n * (z:ℂ)^n by rw [←mul_pow]; congr 1; ring]
  have hmul : (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2) =
      ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n := by ring
  rw [hmul]
  simp only [←ā ,𝓯 ,𝓃 ,𝓘 ,
    mul_zero,sub_zero]
lemma signedTaylorCoeff_norm_bound {H : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ H (Metric.ball 2 r))
    (hb : ∀ s ∈ Metric.sphere 2 r, ‖H s‖ ≤ M) (n : ℕ) :
    |signedTaylorCoeff H n| ≤ M/r^n := by
  have hder := 𝔊 n hr hf hb
  have hfact : (n.factorial:ℝ) ≠ 0 := by positivity
  calc
    _ ≤ ‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖ := Ĝ _
    _ = (n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖ := by simp [norm_pow]
    _ ≤ (n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n) := by gcongr
    _ = _ := by field_simp
lemma signedTaylorCoeff_pole (R : ℝ) (n : ℕ) :
    signedTaylorCoeff (fun s : ℂ => (R:ℂ)/(s-1)) n = R := by
  unfold signedTaylorCoeff
  simp only [div_eq_mul_inv,iteratedDeriv_const_mul_field]
  have hi : iteratedDeriv n (fun s : ℂ => (s-1)⁻¹) 2 = (-1:ℂ)^n*n.factorial := by
    rw [iteratedDeriv_eq_iterate]
    simpa only [one_mul,one_pow, show (2:ℂ)-1=1 by norm_num, one_zpow,mul_one] using
      congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2
  rw [hi]
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hp : (-1:ℂ)^n*(-1:ℂ)^n = 1 := by rw [←mul_pow]; simp
  have he : (-1:ℂ)^n*(n.factorial:ℂ)⁻¹*((R:ℂ)*((-1:ℂ)^n*n.factorial)) = R := by
    calc
      _ = ((-1:ℂ)^n*(-1:ℂ)^n)*(R:ℂ)*((n.factorial:ℂ)⁻¹*n.factorial) := by ring
      _ = _ := by rw [hp,inv_mul_cancel₀ hf]; ring
  rw [he,𝓃 ]
lemma signedTaylorCoeff_sub {F G : ℂ → ℂ} (hF : AnalyticAt ℂ F 2)
    (hG : AnalyticAt ℂ G 2) (n : ℕ) :
    signedTaylorCoeff (fun s => F s-G s) n = signedTaylorCoeff F n-signedTaylorCoeff G n := by
  unfold signedTaylorCoeff
  have hd := iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
  change iteratedDeriv n (fun s => F s-G s) 2 = _ at hd
  rw [hd,mul_sub,𝓮 ]
open scoped ComplexOrder in
lemma signedTaylorCoeff_LSeries_nonneg {a : ℕ → ℂ} (ha : ∀ n, 0 ≤ a n)
    (hc : LSeries.abscissaOfAbsConv a < (2:ℝ)) (n : ℕ) :
    0 ≤ signedTaylorCoeff (LSeries a) n := by
  have h := LSeries.iteratedDeriv_alternating ha hc n
  have hf : (0:ℝ) ≤ (n.factorial:ℝ)⁻¹ := by positivity
  have hr := (Ċ.mp h).1
  unfold signedTaylorCoeff
  have he : (-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2 =
      (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2) := by ring
  rw [he]
  simpa using mul_nonneg hf hr
open scoped ComplexOrder in
lemma LSeries_two_re_ge_one {a : ℕ → ℂ} (ha : ∀ n, 0 ≤ a n)
    (ha1 : 1 ≤ a 1) (hc : LSeries.abscissaOfAbsConv a < (2:ℝ)) :
    1 ≤ (LSeries a 2).re := by
  have hs : LSeriesSummable a 2 := LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
  have hl := hs.le_tsum 1 (fun n _ => LSeries.term_nonneg (ha n) 2)
  have hterm : LSeries.term a 2 1 = a 1 := by simp
  rw [hterm] at hl
  exact (č.mp (ha1.trans hl)).1
open scoped ComplexOrder in
lemma signedTaylorCoeff_regular_nonneg {H : ℂ → ℂ} {a : ℕ → ℂ} {R : ℝ}
    (ha : ∀ n, 0 ≤ a n) (ha1 : 1 ≤ a 1)
    (hc : LSeries.abscissaOfAbsConv a < (2:ℝ))
    (he : H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-(R:ℂ)/(s-1)) :
    1-R ≤ (H 2).re ∧ ∀ n, -R ≤ signedTaylorCoeff H n := by
  have hL : AnalyticAt ℂ (LSeries a) 2 := LSeries_analyticOnNhd a 2 (by simpa using hc)
  have hP : AnalyticAt ℂ (fun s : ℂ => (R:ℂ)/(s-1)) 2 :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
  constructor
  · rw [he.self_of_nhds]
    have h := LSeries_two_re_ge_one ha ha1 hc
    simp only [show (2:ℂ)-1=1 by norm_num,div_one,𝓮 ,𝓃 ]
    linarith
  · intro n
    unfold signedTaylorCoeff
    rw [he.iteratedDeriv_eq]
    change -R ≤ signedTaylorCoeff (fun s => LSeries a s-(R:ℂ)/(s-1)) n
    rw [signedTaylorCoeff_sub hL hP,signedTaylorCoeff_pole]
    linarith [signedTaylorCoeff_LSeries_nonneg ha hc n]
lemma residue_polynomial_lower {a : ℕ → ℝ} {R A Q z ε : ℝ}
    (hA : 0 ≤ A) (hQ : 2 ≤ Q) (hQA : 12*A ≤ Q)
    (hz : 1 < z) (hz1 : z ≤ 5/4) (hzε : 60*(z-1) ≤ ε)
    (hb : ∀ n, |a n| ≤ (A*Q^4)/(3/2)^n)
    (ha0 : 1-R ≤ a 0) (ha : ∀ n, -R ≤ a n)
    (hv : (∑' n : ℕ, a n*z^n) ≤ R/(z-1)) :
    ((z-1)/(2*z))*Q^(-ε) ≤ R := by
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hlogQ : 0 < 𝒢 Q := 𝔔 (by linarith)
  have hz0 : 0 < z := by linarith
  have hlogz : 0 < 𝒢 z := 𝔔 hz
  let N : ℕ := ⌈60*𝒢 Q⌉₊
  have hNlo : 60*𝒢 Q ≤ (N:ℝ) := 𝕀 _
  have hNhi : (N:ℝ) < 60*𝒢 Q+1 := 𝕮 (by positivity)
  have hN : 1 ≤ N := by
    have : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hNlo
    exact_mod_cast (show 1 ≤ N from 𝔦.mpr (by exact_mod_cast this.ne'))
  have hρ : 0 ≤ z/(3/2) := by positivity
  have hρ1 : z/(3/2) ≤ 5/6 := by linarith
  have hlogρ : 𝒢 (5/6:ℝ) ≤ -(1/6:ℝ) := by
    have := 𝕃 (by norm_num : (0:ℝ) < 5/6)
    linarith
  have hdecay : (z/(3/2))^N ≤ Q^(-10:ℝ) := by
    calc
      _ ≤ (5/6:ℝ)^N := pow_le_pow_left₀ hρ hρ1 N
      _ = 𝔟 (𝒢 (5/6:ℝ)*(N:ℝ)) := by
        rw [←𝔉 ,𝓼 (by norm_num : (0:ℝ) < 5/6)]
      _ ≤ 𝔟 (𝒢 Q*(-10)) := by
        apply 𝖃.mpr 
        have hN0 : (0:ℝ) ≤ N := 𝒯 N
        nlinarith [mul_le_mul_of_nonneg_right hlogρ hN0]
      _ = _ := (𝓼 hQ0 _).symm
  have htail : (A*Q^4)*(z/(3/2))^N/(1-z/(3/2)) ≤ 1/2 := by
    have hden : 0 < 1-z/(3/2) := by linarith
    have hpow : Q^4*Q^(-10:ℝ) ≤ Q⁻¹ := by
      calc
        _ = Q^(-6:ℝ) := by
          rw [←𝔉 ,←𝒷 hQ0]
          norm_num
        _ ≤ Q^(-1:ℝ) := 𝒩 hQ1 (by norm_num)
        _ = Q⁻¹ := ŉ Q
    have hp : (A*Q^4)*(z/(3/2))^N ≤ A/Q := by
      calc
        _ ≤ (A*Q^4)*Q^(-10:ℝ) := mul_le_mul_of_nonneg_left hdecay (by positivity)
        _ ≤ A*Q⁻¹ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow hA
        _ = _ := by rw [div_eq_mul_inv]
    have hAQ : A/Q ≤ 1/12 := (div_le_iff₀ hQ0).mpr (by linarith)
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hres := residue_lower_bound_of_taylor (by positivity : (0:ℝ) ≤ A*Q^4)
    (by norm_num : (0:ℝ) < 3/2) hz (by linarith : z < 3/2) hb ha0 ha hN hv htail
  have hzpow : z^N ≤ z*Q^ε := by
    have hlogz' : 60*𝒢 z ≤ ε := by
      have := 𝕃 hz0
      linarith
    calc
      _ = 𝔟 (𝒢 z*(N:ℝ)) := by rw [←𝔉 ,𝓼 hz0]
      _ ≤ 𝔟 (𝒢 z+(𝒢 Q)*ε) := by
        apply 𝖃.mpr 
        have h1 := mul_le_mul_of_nonneg_left hNhi.le hlogz.le
        have h2 := mul_le_mul_of_nonneg_left hlogz' hlogQ.le
        nlinarith
      _ = _ := by rw [ř ,Ř hz0,𝓼 hQ0]
  have hR : 0 ≤ R := by
    by_contra! h
    have := mul_neg_of_neg_of_pos h (pow_pos hz0 N)
    linarith
  have hres' : (z-1)/2 ≤ R*(z*Q^ε) := hres.trans (mul_le_mul_of_nonneg_left hzpow hR)
  rw [𝓅 hQ0.le,←div_eq_mul_inv]
  apply (div_le_iff₀ (𝓉 hQ0 ε)).mpr
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*z)).mpr
  nlinarith
open Complex Filter Topology Finset Set MeasureTheory
noncomputable def zetaRegular : ℂ → ℂ :=
  regularSeries (positiveCoefficients (fun _ => 1)) 1
lemma zetaRegular_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ zetaRegular s :=
  regularSeries_differentiableAt zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hs
lemma zetaRegular_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    zetaRegular s = riemannZeta s-1/(s-1) := by
  rw [zetaRegular,regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (by simp))
    zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hs,LSeries_positiveCoefficients]
  rw [show (fun _ : ℕ => (1:ℂ)) = 1 from rfl,LSeries_one_eq_riemannZeta hs]
lemma poleRemovedZeta_eq {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = (s-1)*zetaRegular s+1 := by
  have hF : AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) {s : ℂ | 0 < s.re} :=
    fun z _ => (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
  have hG : AnalyticOnNhd ℂ (fun s : ℂ => (s-1)*zetaRegular s+1) {s : ℂ | 0 < s.re} := by
    apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
    intro z hz
    exact (((differentiableAt_id.sub_const 1).mul (zetaRegular_differentiableAt hz)).add_const 1).differentiableWithinAt
  have he : DirichletCharacter.LFunctionTrivChar₁ 1 =ᶠ[𝓝 (2:ℂ)]
      fun s : ℂ => (s-1)*zetaRegular s+1 := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))] with z hz
    have hz1 : z ≠ 1 := by intro h; simp [h] at hz
    rw [DirichletCharacter.LFunctionTrivChar₁,𝓴 hz1,
      DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq,
      zetaRegular_eq_of_one_lt_re hz]
    field_simp
    ring
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num) he hs
lemma zetaRegular_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    zetaRegular s = riemannZeta s-1/(s-1) := by
  have h := poleRemovedZeta_eq hs
  rw [DirichletCharacter.LFunctionTrivChar₁,𝓴 hs1,
    DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq] at h
  have hn : s-1 ≠ 0 := sub_ne_zero.mpr hs1
  apply (mul_left_cancel₀ hn)
  rw [mul_sub,mul_div_cancel₀ _ hn]
  linear_combination -h
lemma regularSeries_norm_simple {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    ‖regularSeries f c s‖ ≤ ‖c‖+‖s‖*D/s.re := by
  have h := discrepancyTail_norm_le zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs
  simp only [Ō ,mul_one] at h
  calc
    _ ≤ ‖c‖+‖s*discrepancyTail (seriesDiscrepancy f c) 1 s‖ := norm_add_le _ _
    _ ≤ ‖c‖+‖s‖*(D/s.re) := by rw [norm_mul]; gcongr
    _ = _ := by ring
lemma closedBall_two_re_norm {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    (1/4:ℝ) ≤ s.re ∧ ‖s‖ ≤ 4 := by
  have hd := Metric.mem_closedBall.mp hs
  have hr := 𝓁 ((2:ℂ)-s)
  rw [𝓮 ,←dist_eq_norm,dist_comm] at hr
  have hn : ‖s‖ ≤ dist s 2+‖(2:ℂ)‖ := by simpa [dist_eq_norm] using norm_add_le (s-2) (2:ℂ)
  norm_num at hr hn
  constructor <;> linarith
lemma zetaRegular_norm_le_seventeen {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖zetaRegular s‖ ≤ 17 := by
  obtain ⟨hre,hnorm⟩ := closedBall_two_re_norm hs
  have hp : 0 < s.re := by linarith
  have h := regularSeries_norm_simple zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hp
  change ‖zetaRegular s‖ ≤ _ at h
  norm_num at h
  have hq : ‖s‖/s.re ≤ 16 := (div_le_iff₀ hp).mpr (by linarith)
  linarith
lemma LFunction_norm_polynomial {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖χ.LFunction s‖ ≤ 16*((q:ℝ)+1) := by
  obtain ⟨hre,hnorm⟩ := closedBall_two_re_norm hs
  have hp : 0 < s.re := by linarith
  have hb := regularSeries_norm_simple (by positivity : (0:ℝ) ≤ q+1)
    (fun t _ => discrepancy_character_bound hχ t) hp
  rw [regularSeries_character_eq hχ hp] at hb
  simp only [norm_zero,zero_add] at hb
  apply hb.trans
  apply (div_le_iff₀ hp).mpr
  nlinarith [𝒯 (α:=ℝ) q]
noncomputable def regularizedZetaProduct (P : ℂ → ℂ) (s : ℂ) : ℂ :=
  zetaRegular s*P s+dslope P 1 s
lemma regularizedZetaProduct_differentiableOn {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0 < s.re}) :
    DifferentiableOn ℂ (regularizedZetaProduct P) {s : ℂ | 0 < s.re} := by
  have hs : {s : ℂ | 0 < s.re} ∈ 𝓝 (1:ℂ) :=
    (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
  have hd := (Ė hs).mpr hP
  have hz : DifferentiableOn ℂ zetaRegular {s : ℂ | 0 < s.re} :=
    fun s hs => (zetaRegular_differentiableAt hs).differentiableWithinAt
  exact (hz.mul hP).add hd
lemma regularizedZetaProduct_eq {P : ℂ → ℂ} {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    regularizedZetaProduct P s = riemannZeta s*P s-P 1/(s-1) := by
  rw [regularizedZetaProduct,zetaRegular_eq hs hs1,dslope_of_ne P hs1,slope_def_field]
  ring
lemma regularizedZetaProduct_bound {P : ℂ → ℂ} {B : ℝ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0 < s.re}) (_hB : 0 ≤ B)
    (hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ), ‖P s‖ ≤ B) :
    DiffContOnCl ℂ (regularizedZetaProduct P) (Metric.ball 2 (3/2:ℝ)) ∧
      ∀ s ∈ Metric.closedBall (2:ℂ) (3/2:ℝ), ‖regularizedZetaProduct P s‖ ≤ 21*B := by
  have hsRe (s : ℂ) (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) : 0 < s.re := by
    have := (closedBall_two_re_norm hs).1
    linarith
  have hder (s : ℂ) (hs : s ∈ Metric.closedBall 2 (3/2:ℝ)) : ‖deriv P s‖ ≤ 4*B := by
    have hsub : Metric.closedBall s (1/4:ℝ) ⊆ Metric.closedBall (2:ℂ) (7/4:ℝ) := by
      intro z hz
      have hdist := dist_triangle z s (2:ℂ)
      have hz' := Metric.mem_closedBall.mp hz
      have hs' := Metric.mem_closedBall.mp hs
      apply Metric.mem_closedBall.mpr
      linarith
    have hdiff : DiffContOnCl ℂ P (Metric.ball s (1/4:ℝ)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by norm_num : (1/4:ℝ) ≠ 0)]
      exact hP.mono (fun z hz => hsRe z (hsub hz))
    have h := 𝔓 (by norm_num : (0:ℝ) < 1/4)
      hdiff (fun z hz => hb z (hsub (Metric.sphere_subset_closedBall hz)))
    convert h using 1; ring
  have hone : (1:ℂ) ∈ Metric.closedBall (2:ℂ) (3/2:ℝ) := by
    norm_num [Metric.mem_closedBall,dist_eq_norm]
  have hdslope (s : ℂ) (hs : s ∈ Metric.closedBall 2 (3/2:ℝ)) : ‖dslope P 1 s‖ ≤ 4*B := by
    by_cases hs1 : s = 1
    · subst s
      simpa only [dslope_same] using hder 1 hone
    · rw [dslope_of_ne P hs1,slope_def_field,norm_div]
      have hd := (convex_closedBall (2:ℂ) (3/2:ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => (hP z (hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz))).differentiableAt
          ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
            (hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz)))) hder hone hs
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))).mpr hd
  constructor
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num : (3/2:ℝ) ≠ 0)]
    exact (regularizedZetaProduct_differentiableOn hP).mono
      (fun z hz => hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz))
  · intro s hs
    have hs' := Metric.closedBall_subset_closedBall (by norm_num : (3/2:ℝ) ≤ 7/4) hs
    calc
      _ ≤ ‖zetaRegular s*P s‖+‖dslope P 1 s‖ := norm_add_le _ _
      _ ≤ 17*B+4*B := by rw [norm_mul]; gcongr; exact zetaRegular_norm_le_seventeen hs'; exact hb s hs'; exact hdslope s hs
      _ = _ := by ring
open Complex Finset ArithmeticFunction
open scoped ComplexOrder
def PrimePowerEq (p : ℕ) (f g : ArithmeticFunction ℂ) : Prop :=
  ∀ k : ℕ, f (p^k) = g (p^k)
lemma PrimePowerEq.refl (p : ℕ) (f : ArithmeticFunction ℂ) : PrimePowerEq p f f := fun _ => rfl
lemma PrimePowerEq.mul {p : ℕ} (hp : p.Prime) {f f' g g' : ArithmeticFunction ℂ}
    (hf : PrimePowerEq p f f') (hg : PrimePowerEq p g g') : PrimePowerEq p (f*g) (f'*g') := by
  intro k
  simp only [𝓛 ]
  apply 𝒦 rfl
  intro x hx
  obtain ⟨i,hi,hxi⟩ := (𝕷 hp).mp (𝒻.mp 
    (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
  obtain ⟨j,hj,hxj⟩ := (𝕷 hp).mp (𝒻.mp 
    (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
  rw [hxi,hxj,hf,hg]
lemma primePower_zeta {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (𝒲 : ArithmeticFunction ℂ) (p^k) = 1 := by
  simp [hp.ne_zero]
lemma primePower_one {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (1 : ArithmeticFunction ℂ) (p^k) = (0:ℂ)^k := by
  cases k with
  | zero => simp
  | succ k =>
    have hn : p^(k+1) ≠ 1 := by
      have h : 1 < p^(k+1) := one_lt_pow₀ hp.one_lt (by omega)
      omega
    simp [hp.ne_one]
lemma primePower_character {q p : ℕ} (χ : DirichletCharacter ℂ q) (hp : p.Prime) (k : ℕ) :
    toArithmeticFunction (χ ·) (p^k) = χ (p : ZMod q)^k := by
  simp [toArithmeticFunction,hp.ne_zero]
lemma arithmetic_convolution_nonneg {f g : ArithmeticFunction ℂ}
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (n : ℕ) : 0 ≤ (f*g) n := by
  rw [𝓛 ]
  exact 𝓐 (fun x _ => mul_nonneg (hf x.1) (hg x.2))
noncomputable def biquadraticCoefficients {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) : ArithmeticFunction ℂ :=
  𝒲 * toArithmeticFunction (χ ·) * toArithmeticFunction (ψ ·) *
    (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))
lemma biquadraticCoefficients_multiplicative {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :
    (biquadraticCoefficients χ ψ).IsMultiplicative := by
  exact ((isMultiplicative_zeta.natCast.mul (DirichletCharacter.isMultiplicative_toArithmeticFunction χ)).mul
    (DirichletCharacter.isMultiplicative_toArithmeticFunction ψ)).mul
    ((DirichletCharacter.isMultiplicative_toArithmeticFunction χ).pmul (DirichletCharacter.isMultiplicative_toArithmeticFunction ψ))
lemma biquadraticCoefficients_comm {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :
    biquadraticCoefficients χ ψ = biquadraticCoefficients ψ χ := by
  unfold biquadraticCoefficients
  rw [𝕻 ]
  ring
lemma biquadratic_prime_zero {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = 0) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) ψ.zetaMul := by
  have hf : PrimePowerEq p (toArithmeticFunction (χ ·)) 1 := by
    intro k
    rw [primePower_character χ hp, hχ,primePower_one hp]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1 := by
    intro k
    rw [𝓭 ,primePower_character χ hp,primePower_character ψ hp,
      hχ,←mul_pow,zero_mul,primePower_one hp]
  have h := ((PrimePowerEq.refl p (𝒲 : ArithmeticFunction ℂ)).mul hp hf).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
  simpa only [mul_one,biquadraticCoefficients,DirichletCharacter.zetaMul] using h
lemma biquadratic_prime_one {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = 1) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) (ψ.zetaMul*ψ.zetaMul) := by
  have hf : PrimePowerEq p (toArithmeticFunction (χ ·)) 𝒲 := by
    intro k
    rw [primePower_character χ hp,hχ,one_pow,primePower_zeta hp]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
      (toArithmeticFunction (ψ ·)) := by
    intro k
    rw [𝓭 ,primePower_character χ hp,hχ,one_pow,one_mul]
  have h := ((PrimePowerEq.refl p (𝒲 : ArithmeticFunction ℂ)).mul hp hf).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
  have he : (𝒲 : ArithmeticFunction ℂ)*𝒲 *
      toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·) = ψ.zetaMul*ψ.zetaMul := by
    unfold DirichletCharacter.zetaMul
    ring
  simpa only [he,biquadraticCoefficients] using h
lemma biquadratic_prime_neg_one {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = -1) (hψ : ψ (p : ZMod r) = -1) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) (χ.zetaMul*χ.zetaMul) := by
  have hg : PrimePowerEq p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)) := by
    intro k
    rw [primePower_character ψ hp,primePower_character χ hp,hχ,hψ]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
      𝒲 := by
    intro k
    rw [𝓭 ,primePower_character χ hp,primePower_character ψ hp,
      hχ,hψ,←mul_pow,neg_mul_neg,one_mul,one_pow,primePower_zeta hp]
  have h := ((PrimePowerEq.refl p (𝒲 : ArithmeticFunction ℂ)).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
  have he : (𝒲 : ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
      toArithmeticFunction (χ ·)*𝒲 = χ.zetaMul*χ.zetaMul := by
    unfold DirichletCharacter.zetaMul
    ring
  simpa only [he,biquadraticCoefficients] using h
lemma biquadraticCoefficients_nonneg {q r : ℕ} {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ^2=1) (hψ : ψ^2=1) (n : ℕ) :
    0 ≤ biquadraticCoefficients χ ψ n := by
  have hp (p : ℕ) (hp : p.Prime) (k : ℕ) : 0 ≤ biquadraticCoefficients χ ψ (p^k) := by
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q) with h0|h1|hm
    · rw [biquadratic_prime_zero χ ψ hp h0 k]
      exact DirichletCharacter.zetaMul_nonneg hψ _
    · rw [biquadratic_prime_one χ ψ hp h1 k]
      exact arithmetic_convolution_nonneg (DirichletCharacter.zetaMul_nonneg hψ)
        (DirichletCharacter.zetaMul_nonneg hψ) _
    · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ (p:ZMod r) with h0|h1|hm'
      · rw [biquadraticCoefficients_comm χ ψ,biquadratic_prime_zero ψ χ hp h0 k]
        exact DirichletCharacter.zetaMul_nonneg hχ _
      · rw [biquadraticCoefficients_comm χ ψ,biquadratic_prime_one ψ χ hp h1 k]
        exact arithmetic_convolution_nonneg (DirichletCharacter.zetaMul_nonneg hχ)
          (DirichletCharacter.zetaMul_nonneg hχ) _
      · rw [biquadratic_prime_neg_one χ ψ hp hm hm' k]
        exact arithmetic_convolution_nonneg (DirichletCharacter.zetaMul_nonneg hχ)
          (DirichletCharacter.zetaMul_nonneg hχ) _
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  · simpa only [(biquadraticCoefficients_multiplicative χ ψ).multiplicative_factorization _ hn,
      Finsupp.prod, Nat.support_factorization] using
      Ĭ (fun p hp' => hp p (Nat.prime_of_mem_primeFactors hp') _)
end LargePrimeGaps
end OAI
-- SiegelBounds
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma quadratic_character_im {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ^2=1)
    (a : ZMod q) : (χ a).im = 0 := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h <;> simp [h]
lemma regularSeries_im_zero {f : ℕ → ℂ} {c : ℂ} {D : ℝ}
    (hf : ∀ n, (f n).im=0) (hc : c.im=0) (hD : 0 ≤ D)
    (hb : ∀ t, 1<t → ‖seriesDiscrepancy f c t‖ ≤ D) {x : ℝ} (hx : 0<x) :
    (regularSeries f c x).im=0 := by
  have hi := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb
    (show 0<(x:ℂ).re from hx)
  have he : (discrepancyTail (seriesDiscrepancy f c) 1 x).im=0 := by
    unfold discrepancyTail
    change RCLike.im (∫ t in Ioi (1:ℝ), seriesDiscrepancy f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
    rw [←integral_im hi]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : ((t:ℂ)^(-((x:ℂ)+1))).im=0 := by
      rw [show -((x:ℂ)+1)= (-(x+1):ℝ) by push_cast; rfl,
        ←ă (by exact (zero_lt_one.trans ht).le : 0≤t)]
      rfl
    change (seriesDiscrepancy f c t * (t:ℂ)^(-((x:ℂ)+1))).im=0
    rw [𝓪 ,hp,mul_zero,zero_add]
    have hz : (seriesDiscrepancy f c t).im=0 := by simp [seriesDiscrepancy,𝓪 ,hc,hf]
    rw [hz,zero_mul]
  simp [regularSeries,𝓪 ,hc,he]
lemma quadratic_LFunction_im {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) (hχ2 : χ^2=1) {x : ℝ} (hx : 0<x) : (χ.LFunction x).im=0 := by
  rw [←regularSeries_character_eq hχ hx]
  apply regularSeries_im_zero _ (by simp) (by positivity : (0:ℝ)≤q+1)
    (fun t _ => discrepancy_character_bound hχ t) hx
  intro n
  simp only [positiveCoefficients]
  split_ifs <;> simp [quadratic_character_im hχ2]
lemma LSeries_character_summable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (toArithmeticFunction (fun n : ℕ => χ (n : ZMod q))) s := by
  apply (LSeriesSummable_congr _ (fun h => (χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
  exact Ņ χ hs
lemma LSeries_character_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    LSeries (toArithmeticFunction (fun n : ℕ => χ (n : ZMod q))) s = χ.LFunction s := by
  rw [χ.LFunction_eq_LSeries hs]
  exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
lemma LSeries_zeta_complex_eq {s : ℂ} (hs : 1<s.re) :
    LSeries (𝒲 : ArithmeticFunction ℂ) s=riemannZeta s := by
  rw [←LSeries_one_eq_riemannZeta hs]
  apply LSeries_congr
  intro n hn
  simp [hn]
lemma LSeries_zetaMul_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) : LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s := by
  have hz : LSeriesSummable (𝒲 : ArithmeticFunction ℂ) s := by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
    intro n hn
    simp [hn]
  rw [DirichletCharacter.zetaMul,𝓧 hz
    (LSeries_character_summable χ hs),LSeries_character_eq χ hs,LSeries_zeta_complex_eq hs]
open scoped ComplexOrder in
lemma quadratic_LFunction_re_pos_of_one_lt {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ2 : χ^2=1) {x : ℝ} (hx : 1<x) :
    0<(χ.LFunction x).re := by
  have hp := LSeries.positive (DirichletCharacter.zetaMul_nonneg hχ2)
    (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
    (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs => χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)<x by exact_mod_cast hx))
  rw [LSeries_zetaMul_eq χ hx] at hp
  have hr := (Ā.mp hp).1
  rw [𝓯 ,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
  exact (mul_pos_iff.mp hr).resolve_right (fun h => (riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2
lemma quadratic_LFunction_re_pos_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) (hχ2 : χ^2=1) : 0<(χ.LFunction 1).re := by
  have hc : Continuous (fun x : ℝ => (χ.LFunction x).re) :=
    𝔤.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      𝓽 )
  have hn : 0≤(χ.LFunction 1).re := by
    apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => (χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (quadratic_LFunction_re_pos_of_one_lt hχ2 hx).le
  refine lt_of_le_of_ne hn ?_
  intro he
  apply DirichletCharacter.LFunction_apply_one_ne_zero hχ
  apply 𝕏 
  · simpa using he.symm
  · simpa using quadratic_LFunction_im hχ hχ2 (x:=1) zero_lt_one
lemma quadratic_LFunction_re_pos_of_no_root {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ≠1) (hχ2 : χ^2=1)
    {β : ℝ} (hβ : 0<β) (hβ1 : β≤1)
    (hz : ∀ x ∈ Set.Icc β 1, χ.LFunction x≠0) : 0<(χ.LFunction β).re := by
  by_contra! hn
  have hc : Continuous (fun x : ℝ => (χ.LFunction x).re) :=
    𝔤.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      𝓽 )
  obtain ⟨x,hx,hxe⟩ := intermediate_value_Icc hβ1 hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
      ⟨hn,(quadratic_LFunction_re_pos_one hχ hχ2).le⟩)
  apply hz x hx
  apply 𝕏 
  · simpa using hxe
  · simpa using quadratic_LFunction_im hχ hχ2 (hβ.trans_le hx.1)
end
section
open Complex Finset ArithmeticFunction
noncomputable def productCharacter {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) : DirichletCharacter ℂ (q*r) :=
  χ.changeLevel (dvd_mul_right q r) * ψ.changeLevel (dvd_mul_left r q)
lemma changeLevel_natCast {q m : ℕ} (χ : DirichletCharacter ℂ q) (hqm : q∣m)
    {n : ℕ} (hn : n.Coprime m) :
    χ.changeLevel hqm (n : ZMod m)=χ (n : ZMod q) := by
  have h := χ.changeLevel_eq_cast_of_dvd hqm (ĺ n hn)
  simp only [Ń ] at h
  rw [ń hqm] at h
  exact h
lemma productCharacter_apply {q r n : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) : productCharacter χ ψ (n : ZMod (q*r))=
      χ (n : ZMod q)*ψ (n : ZMod r) := by
  by_cases hn : n.Coprime (q*r)
  · simp only [productCharacter,MulChar.mul_apply,changeLevel_natCast _ _ hn]
  · rw [MulChar.map_nonunit _ (by rwa [𝓖 ])]
    by_cases hq : n.Coprime q
    · have hr : ¬n.Coprime r := fun hr => hn (hq.mul_right hr)
      rw [ψ.map_nonunit (by rwa [𝓖 ]),mul_zero]
    · rw [χ.map_nonunit (by rwa [𝓖 ]),zero_mul]
lemma productCharacter_quadratic {q r : ℕ} {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ^2=1) (hψ : ψ^2=1) :
    (productCharacter χ ψ)^2=1 := by
  simp [productCharacter,mul_pow,←map_pow,hχ,hψ]
lemma productCharacter_ne_one_of_levels_ne {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (hψ2 : ψ^2=1) (hqr : q≠r) :
    productCharacter χ ψ≠1 := by
  intro h
  have h2 : (ψ.changeLevel (dvd_mul_left r q))^2=1 := by rw [←map_pow,hψ2,map_one]
  have he : χ.changeLevel (dvd_mul_right q r) = ψ.changeLevel (dvd_mul_left r q) := by
    calc
      _ = (χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q))*
          ψ.changeLevel (dvd_mul_left r q) := by rw [mul_assoc,←pow_two,h2,mul_one]
      _ = _ := by rw [show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)=1 from h,one_mul]
  have hc := congrArg DirichletCharacter.conductor he
  rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
    hχ,hψ] at hc
  exact hqr hc
lemma productCharacter_toArithmeticFunction {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) :
    toArithmeticFunction (productCharacter χ ψ ·)=
      (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)) := by
  ext n
  by_cases hn : n=0
  · simp [hn]
  · rw [𝓭 ]
    simp [toArithmeticFunction,hn,productCharacter_apply]
end
section
open Complex Filter Topology Set MeasureTheory Finset
open scoped ComplexOrder in
lemma zeta_product_residue_lower {P : ℂ → ℂ} {a : ℕ → ℂ} {A B Q β ε : ℝ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0<s.re})
    (hB : 0≤B) (hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ), ‖P s‖≤B)
    (hA : 0≤A) (hQ : 2≤Q) (hQA : 12*A≤Q) (hBQ : 21*B≤A*Q^4)
    (hβ : 3/4≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (ha : ∀ n, 0≤a n) (ha1 : 1≤a 1) (haC : LSeries.abscissaOfAbsConv a≤1)
    (haP : ∀ s : ℂ, 1<s.re → LSeries a s=riemannZeta s*P s)
    (hvalue : (riemannZeta β*P β).re≤0) (hreal : (P 1).im=0) :
    ((1-β)/(2*(2-β)))*Q^(-ε)≤(P 1).re := by
  let H := regularizedZetaProduct P
  have hR : P 1=((P 1).re:ℂ) := by apply 𝕏 <;> simp [hreal]
  obtain ⟨hf,hbound⟩ := regularizedZetaProduct_bound hP hB hb
  have he : H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-((P 1).re:ℂ)/(s-1) := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1:ℝ)<(2:ℂ).re))] with s hs
    have hs1 : s≠1 := by intro h; simp [h] at hs
    rw [show H s=regularizedZetaProduct P s from rfl,regularizedZetaProduct_eq (by linarith) hs1,
      ←haP s hs,hR]
    simp only [𝓃 ]
  have hac : LSeries.abscissaOfAbsConv a<(2:ℝ) := haC.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
  obtain ⟨ha0,han⟩ := signedTaylorCoeff_regular_nonneg ha ha1 hac he
  have hz : 1<2-β := by linarith
  have hz0 : 0<2-β := by linarith
  have hzr : 2-β<(3/2:ℝ) := by linarith
  have hv : (∑' n : ℕ, signedTaylorCoeff H n*(2-β)^n)≤(P 1).re/((2-β)-1) := by
    rw [(signedTaylorCoeff_hasSum hf.differentiableOn (by rwa [abs_of_pos hz0])).tsum_eq]
    have hβ0 : 0<β := by linarith
    have hβne : (β:ℂ)≠1 := by intro h; have := congrArg 𝓒 h; simp at this; linarith
    rw [show (2-(2-β):ℝ)=β by ring]
    change (regularizedZetaProduct P β).re≤_
    rw [regularizedZetaProduct_eq hβ0 hβne,𝓮 ,hR,
      ←𝓳 ,←𝓲 ,←𝔬 ,𝓃 ]
    have hid : (P 1).re/(β-1) = -(P 1).re/((2-β)-1) := by
      rw [show β-1 = -((2-β)-1) by ring,div_neg,neg_div]
    simp only [𝓳 ,𝓃 ]
    rw [hid,neg_div,sub_neg_eq_add]
    exact add_le_of_nonpos_left hvalue
  have hn (n : ℕ) : |signedTaylorCoeff H n|≤(A*Q^4)/(3/2)^n := by
    apply (signedTaylorCoeff_norm_bound (by norm_num : (0:ℝ)<3/2) hf
      (fun s hs => (hbound s (Metric.sphere_subset_closedBall hs)).trans hBQ) n)
  have hr := residue_polynomial_lower (ε:=ε) hA hQ hQA hz (by linarith) (by linarith) hn
    (by simpa [signedTaylorCoeff] using ha0) han hv
  convert hr using 1
  congr 2
  ring
lemma zeta_re_neg_near_one {β : ℝ} (hβ : 99/100≤β) (hβ1 : β<1) :
    (riemannZeta β).re<0 := by
  have hβ0 : 0<β := by linarith
  have hβne : (β:ℂ)≠1 := by intro h; have := congrArg 𝓒 h; simp at this; linarith
  have hmem : (β:ℂ) ∈ Metric.closedBall 2 (7/4:ℝ) := by
    rw [Metric.mem_closedBall,dist_eq_norm,←𝕓 ,←𝓲 ,
      𝒴 ,𝒱 ,abs_of_neg (by linarith : β-2<0)]
    linarith
  have hb := (𝓁 (zetaRegular β)).trans (zetaRegular_norm_le_seventeen hmem)
  rw [zetaRegular_eq hβ0 hβne,𝓮 ,←𝓳 ,
    ←𝓲 ,←𝔬 ,𝓃 ] at hb
  have hd : 1/(β-1)≤-100 := (div_le_iff_of_neg (by linarith : β-1<0)).mpr (by linarith)
  linarith
end
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma LSeries_zeta_complex_summable {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (𝒲 : ArithmeticFunction ℂ) s := by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
  intro n hn
  simp [hn]
lemma biquadraticCoefficients_summable {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (biquadraticCoefficients χ ψ) s := by
  rw [biquadraticCoefficients,←productCharacter_toArithmeticFunction]
  exact 𝓂 
    (𝓂 
      (𝓂 (LSeries_zeta_complex_summable hs) (LSeries_character_summable χ hs))
      (LSeries_character_summable ψ hs)) (LSeries_character_summable (productCharacter χ ψ) hs)
lemma LSeries_biquadratic_eq {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1<s.re) :
    LSeries (biquadraticCoefficients χ ψ) s=
      riemannZeta s*(χ.LFunction s*ψ.LFunction s*(productCharacter χ ψ).LFunction s) := by
  have hz := LSeries_zeta_complex_summable hs
  have hχ := LSeries_character_summable χ hs
  have hψ := LSeries_character_summable ψ hs
  have hp := LSeries_character_summable (productCharacter χ ψ) hs
  rw [biquadraticCoefficients,←productCharacter_toArithmeticFunction,
    𝓧 (𝓂 (𝓂 hz hχ) hψ) hp,
    𝓧 (𝓂 hz hχ) hψ,
    𝓧 hz hχ,LSeries_zeta_complex_eq hs,
    LSeries_character_eq χ hs,LSeries_character_eq ψ hs,
    LSeries_character_eq (productCharacter χ ψ) hs]
  ring
lemma quadratic_residue_lower_of_no_root {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ≠1) (hχ2 : χ^2=1)
    {β ε : ℝ} (hβ : 99/100≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (hq : (4032:ℝ)≤q+1) (hz : ∀ x ∈ Set.Icc β 1, χ.LFunction x≠0) :
    ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  have hQ : (2:ℝ)≤q+1 := by linarith
  have hpow : (q:ℝ)+1≤((q:ℝ)+1)^4 := le_self_pow₀ (by linarith) (by norm_num)
  have hv : (riemannZeta β*χ.LFunction β).re≤0 := by
    rw [𝓯 ,quadratic_LFunction_im hχ hχ2 (by linarith),mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (zeta_re_neg_near_one hβ hβ1).le
      (quadratic_LFunction_re_pos_of_no_root hχ hχ2 (by linarith) hβ1.le hz).le
  apply le_trans _ (𝓁 _)
  apply zeta_product_residue_lower (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn (by positivity)
    (fun s hs => LFunction_norm_polynomial hχ hs) (by norm_num) hQ
    (by norm_num; exact hq) (by nlinarith) (by linarith) hβ1 hβε
    (DirichletCharacter.zetaMul_nonneg hχ2)
    (by simp only [χ.isMultiplicative_zetaMul.map_one,le_refl])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs => χ.LSeriesSummable_zetaMul hs))
    (fun s hs => LSeries_zetaMul_eq χ hs) hv
    (by simpa using quadratic_LFunction_im hχ hχ2 (x:=1) zero_lt_one)
lemma biquadratic_norm_bound {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ≠1) (hψ : ψ≠1) (hp : productCharacter χ ψ≠1)
    {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖χ.LFunction s*ψ.LFunction s*(productCharacter χ ψ).LFunction s‖≤
      16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2 := by
  have hq0 : (0:ℝ)≤q := 𝒯 q
  have hr0 : (0:ℝ)≤r := 𝒯 r
  have hp' := LFunction_norm_polynomial hp hs
  simp only [𝔸 ] at hp'
  calc
    _ ≤ (16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)) := by
      simp only [norm_mul]
      gcongr
      · exact LFunction_norm_polynomial hχ hs
      · exact LFunction_norm_polynomial hψ hs
    _ ≤ _ := by nlinarith [mul_nonneg hq0 hr0]
lemma biquadratic_residue_lower_of_root {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ≠1) (hχ2 : χ^2=1) (hψ : ψ≠1) (hψ2 : ψ^2=1)
    (hp : productCharacter ψ χ≠1) {β ε : ℝ}
    (hβ : 3/4≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (hq : (12*(21*16^3*((r:ℝ)+1)^2))≤q+1) (hq1 : (2:ℝ)≤q+1)
    (hz : ψ.LFunction β=0) :
    ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤
      ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productCharacter ψ χ).LFunction 1‖ := by
  let P := fun s => ψ.LFunction s*χ.LFunction s*(productCharacter ψ χ).LFunction s
  have hd : Differentiable ℂ P :=
    ((DirichletCharacter.differentiable_LFunction hψ).mul
      (DirichletCharacter.differentiable_LFunction hχ)).mul
      (DirichletCharacter.differentiable_LFunction hp)
  have hpow : ((q:ℝ)+1)^2≤((q:ℝ)+1)^4 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ),
      ‖P s‖≤16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2 := fun s hs => biquadratic_norm_bound hψ hχ hp hs
  have hiψ : (ψ.LFunction 1).im=0 := by simpa using quadratic_LFunction_im hψ hψ2 (x:=1) zero_lt_one
  have hiχ : (χ.LFunction 1).im=0 := by simpa using quadratic_LFunction_im hχ hχ2 (x:=1) zero_lt_one
  have hip : ((productCharacter ψ χ).LFunction 1).im=0 := by
    simpa using quadratic_LFunction_im hp (productCharacter_quadratic hψ2 hχ2) (x:=1) zero_lt_one
  have hreal : (P 1).im=0 := by simp [P,𝓪 ,hiψ,hiχ,hip]
  have hR := zeta_product_residue_lower (P:=P) (a:=biquadraticCoefficients ψ χ)
    (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
    hd.differentiableOn (by positivity) hb (by positivity) hq1 hq
    (by nlinarith [mul_le_mul_of_nonneg_left hpow (by positivity : (0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
    hβ hβ1 hβε (biquadraticCoefficients_nonneg hψ2 hχ2)
    (by simp only [(biquadraticCoefficients_multiplicative ψ χ).map_one,le_refl])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs => biquadraticCoefficients_summable ψ χ hs))
    (fun s hs => LSeries_biquadratic_eq ψ χ hs) (by simp [P,hz]) hreal
  have := hR.trans (𝓁 (P 1))
  simpa only [P,norm_mul] using this
lemma quadratic_siegel_eventual {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c Q₀ : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → χ^2=1 → Q₀≤(q:ℝ)+1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  classical
  let β₀ : ℝ := 1-ε/240
  have hβ₀ : 99/100≤β₀ := by dsimp [β₀]; linarith
  have hβ₀1 : β₀<1 := by dsimp [β₀]; linarith
  by_cases hex : ∃ r : ℕ, ∃ ψ : DirichletCharacter ℂ (r+1),
      ψ.IsPrimitive ∧ ψ≠1 ∧ ψ^2=1 ∧ ∃ β ∈ Set.Icc β₀ 1, ψ.LFunction β=0
  · obtain ⟨r,ψ,hψprim,hψ,hψ2,β,hβI,hzero⟩ := hex
    have hβ1 : β<1 := lt_of_le_of_ne hβI.2 (by
      intro he
      apply DirichletCharacter.LFunction_apply_one_ne_zero hψ
      simpa [he] using hzero)
    have hβ : 99/100≤β := hβ₀.trans hβI.1
    have hβε : 60*(1-β)≤ε/2 := by dsimp [β₀] at hβI; linarith [hβI.1]
    obtain ⟨K,hK,hgrowth⟩ := LFunction_norm_small_power (by linarith : 0<ε/4)
      (by linarith : ε/4≤1/2)
    let D : ℝ := 3*((r:ℝ)+3)
    let U : ℝ := ‖ψ.LFunction 1‖*K*D^(ε/2)
    have hD : 0<D := by dsimp [D]; positivity
    have hU : 0<U := by
      exact mul_pos (mul_pos (norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero hψ)) hK)
        (𝓉 hD _)
    let c : ℝ := (1-β)/(2*(2-β))/U
    have hc : 0<c := div_pos (div_pos (by linarith) (by linarith)) hU
    refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
    intro q _ χ hχprim hχ hχ2 hq
    have hq1 : (2:ℝ)≤q+1 := by have := (le_max_right _ _).trans hq; have : (0:ℝ)≤r := 𝒯 r; linarith
    have hqr : r+1≠q := by
      have hr := (le_max_right _ _).trans hq
      intro he
      rw [←he] at hr
      push_cast at hr
      linarith
    have hp : productCharacter ψ χ≠1 :=
      productCharacter_ne_one_of_levels_ne hψprim hχprim hχ2 hqr
    have hl := biquadratic_residue_lower_of_root hχ hχ2 hψ hψ2 hp
      (by linarith) hβ1 hβε ((le_max_left _ _).trans hq) hq1 hzero
    have hb := hgrowth ((r+1)*q) (productCharacter ψ χ) hp 1 (by simp; linarith)
    have hQ0 : 0<(q:ℝ)+1 := by positivity
    have he : 2*(ε/4)=ε/2 := by ring
    rw [he] at hb
    have hbase : (((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1) := by push_cast; nlinarith [𝒯 (α:=ℝ) q,𝒯 (α:=ℝ) r]
    have hb' : ‖(productCharacter ψ χ).LFunction 1‖≤K*D^(ε/2)*((q:ℝ)+1)^(ε/2) := by
      apply hb.trans
      simp only [norm_one]
      calc
        K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2) ≤ K*(D*((q:ℝ)+1))^(ε/2) := by
          apply mul_le_mul_of_nonneg_left _ hK.le
          apply 𝓥 (by positivity) _ (by linarith)
          dsimp [D]
          nlinarith
        _ = _ := by rw [𝓠 hD.le hQ0.le]; ring
    have hupper : ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productCharacter ψ χ).LFunction 1‖≤
        U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖ := by
      calc
        _ ≤ ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)) := by gcongr
        _ = _ := by dsimp [U]; ring
    have hlow := hl.trans hupper
    have hQp : 0<((q:ℝ)+1)^(ε/2) := 𝓉 hQ0 _
    have hexp : ((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)) := by
      rw [←𝒷 hQ0]; congr 1; ring
    have hfinal : U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) ≤
        U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)) := by
      calc
        U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) =
            ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-(ε/2)) := by
          rw [mul_assoc c,hexp]
          dsimp [c]
          field_simp
        _ ≤ U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)) := by simpa only [mul_assoc,mul_left_comm,mul_comm] using hlow
    exact (mul_le_mul_iff_left₀ hQp).mp ((mul_le_mul_iff_right₀ hU).mp hfinal)
  · refine ⟨(1-β₀)/(2*(2-β₀)),4032,div_pos (by linarith) (by linarith),?_⟩
    intro q hq χ hχprim hχ hχ2 hqbig
    apply quadratic_residue_lower_of_no_root hχ hχ2 hβ₀ hβ₀1
      (by dsimp [β₀]; linarith) hqbig
    intro x hx hz
    apply hex
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => exact ⟨q,χ,hχprim,hχ,hχ2,x,hx,hz⟩
lemma finite_positive_lower {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i∈S,0<f i) : ∃ c : ℝ, 0<c ∧ ∀ i∈S,c≤f i := by
  classical
  induction S using İ with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨c,hc,hcb⟩ := ih (fun i hi => hf i (Į hi))
    refine ⟨min c (f a),lt_min hc (hf a (ĭ _ _)),?_⟩
    intro i hi
    rcases 𝕩.mp hi with rfl|hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hcb i hi)
lemma LFunction_one_finite_lower (N : ℕ) :
    ∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      q≤N → χ≠1 → c≤‖χ.LFunction 1‖ := by
  classical
  induction N with
  | zero => exact ⟨1,zero_lt_one,fun q _ χ hq _ => (NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
  | succ N ih =>
    obtain ⟨c,hc,hcb⟩ := ih
    obtain ⟨d,hd,hdb⟩ := finite_positive_lower
      ((𝓀 : Finset (DirichletCharacter ℂ (N+1))).filter (·≠1))
      (fun χ => ‖χ.LFunction 1‖) (fun χ hχ =>
        norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero (𝒹.mp hχ).2))
    refine ⟨min c d,lt_min hc hd,?_⟩
    intro q _ χ hq hχ
    rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
    · exact (min_le_right _ _).trans (hdb χ (by simp [hχ]))
    · exact (min_le_left _ _).trans (hcb q χ hq hχ)
theorem quadratic_siegel {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → χ^2=1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  obtain ⟨c,Q₀,hc,hcb⟩ := quadratic_siegel_eventual hε hε1
  obtain ⟨d,hd,hdb⟩ := LFunction_one_finite_lower ⌈Q₀⌉₊
  refine ⟨min c d,lt_min hc hd,?_⟩
  intro q _ χ hχp hχ hχ2
  by_cases hq : Q₀≤(q:ℝ)+1
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (𝒿 (by positivity) _)).trans
      (hcb q χ hχp hχ hχ2 hq)
  · have hqn : q≤⌈Q₀⌉₊ := by
      have := 𝕀 Q₀
      have : (q:ℝ)≤(⌈Q₀⌉₊:ℝ) := by linarith
      exact_mod_cast this
    have hp : ((q:ℝ)+1)^(-ε)≤1 := Ŋ (by have := 𝒯 (α:=ℝ) q; linarith) (by linarith)
    exact (mul_le_of_le_one_right (le_of_lt (lt_min hc hd)) hp).trans
      ((min_le_right _ _).trans (hdb q χ hqn hχ))
end LargePrimeGaps
end OAI
-- ZeroFreeBounds
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset
lemma periodic_sum_norm_le_mul {f : ℕ → ℂ} {q : ℕ} {D : ℝ} (hq : 0<q) (hD : 0≤D)
    (hp : ∀ n,f (q+n)=f n) (hz : ∑ n∈range q,f n=0)
    (hb : ∀ n,‖f n‖≤D) (N : ℕ) : ‖∑ n∈range N,f n‖≤q*D := by
  induction N using 𝕖 with
  | h N ih =>
    by_cases hN : N<q
    · calc
        _ ≤ ∑ n∈range N,‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n∈range N,D := sum_le_sum (fun n _ => hb n)
        _ = N*D := by simp
        _ ≤ q*D := mul_le_mul_of_nonneg_right (by exact_mod_cast hN.le) hD
    · have he : q+(N-q)=N := 𝔹 (not_lt.mp hN)
      rw [←he,sum_range_add,hz,zero_add]
      simp_rw [hp]
      exact ih _ (𝖖 (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
noncomputable def characterMean {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  (∑ n∈range q,χ (n : ZMod q))/(q:ℂ)
lemma characterMean_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖characterMean χ‖≤1 := by
  rw [characterMean,norm_div,𝕔 ]
  apply (div_le_one (by exact_mod_cast NeZero.pos q : (0:ℝ)<q)).mpr
  calc
    _ ≤ ∑ n∈range q,‖χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈range q,(1:ℝ) := sum_le_sum (fun n _ => χ.norm_le_one _)
    _ = q := by simp
lemma characterMean_eq_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ≠1) :
    characterMean χ=0 := by simp [characterMean,char_sum_range_zero hχ]
lemma discrepancy_characterMean_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : 1≤t) :
    ‖seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ) t‖≤2*q+3 := by
  let c := characterMean χ
  have hc : ‖c‖≤1 := characterMean_norm_le χ
  have hb (n : ℕ) : ‖χ (n : ZMod q)-c‖≤2 := (norm_sub_le _ _).trans (by linarith [χ.norm_le_one (n : ZMod q)])
  have hz : ∑ n∈range q,(χ (n : ZMod q)-c)=0 := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    dsimp [c,characterMean]
    have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
    field_simp
    ring
  have hr := periodic_sum_norm_le_mul (NeZero.pos q) (by norm_num : (0:ℝ)≤2)
    (f:=fun n => χ (n : ZMod q)-c) (by intro n; simp) hz hb (⌊t⌋₊+1)
  have he : ∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c) =
      χ (0 : ZMod q)-c+ ∑ n∈Icc 1 ⌊t⌋₊,(χ (n : ZMod q)-c) := by
    rw [𝕊 ,←𝓾 (𝓿 ⌊t⌋₊)]
    simp
    ring
  have ht0 : 0≤t := by linarith
  have hfloor : ‖(⌊t⌋₊:ℂ)-(t:ℂ)‖≤1 := by
    rw [←𝓙 ,←𝓲 ,𝒴 ,𝒱 ,
      abs_of_nonpos (sub_nonpos.mpr (𝓩 ht0))]
    have := 𝓋 t
    linarith
  have heq : seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) c t =
      (∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)) := by
    rw [he]
    simp only [seriesDiscrepancy,sum_positiveCoefficients,sum_sub_distrib,sum_const,𝖑 ,
      𝕵 ,nsmul_eq_mul]
    ring
  rw [heq]
  calc
    _ ≤ ‖∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:ℂ)-(t:ℂ))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (q:ℝ)*2+2+1 := by
      gcongr
      · simpa using hb 0
      · rw [norm_mul]; exact (mul_le_mul hc hfloor (norm_nonneg _) zero_le_one).trans_eq (by ring)
    _ = _ := by ring
lemma LFunction_regularSeries_characterMean {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    χ.LFunction s = regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ) s+
      characterMean χ/(s-1) := by
  rw [regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
    (by positivity : (0:ℝ)≤2*q+3) (fun t ht => discrepancy_characterMean_bound χ ht.le) hs,
    sub_add_cancel,LSeries_positiveCoefficients,←χ.LFunction_eq_LSeries hs]
lemma LFunction_deriv_norm_small_power {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/2) :
    ∃ K : ℝ,0<K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),χ≠1 →
      ∀ s : ℂ,1-ε/2 ≤ s.re → ‖deriv χ.LFunction s‖≤K*((q+2)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := regularSeries_deriv_norm_small_power hε hε1
  refine ⟨K,hK,?_⟩
  intro q _ χ hχ s hs
  have he : regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) 0 =ᶠ[𝓝 s] χ.LFunction := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds (by linarith : 0<s.re))] with z hz
    exact regularSeries_character_eq hχ hz
  rw [←he.deriv_eq]
  have hb := h _ 0 (q+1) (positiveCoefficients_zero _) (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
    (by simp) (by positivity) (fun t _ => discrepancy_character_bound hχ t) s hs
  convert hb using 1
  congr 3
  ring
noncomputable def characterRegular {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ)
lemma character_line_bounds {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/2) :
    ∃ K : ℝ,1≤K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      (∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
        ‖characterRegular χ s‖≤K*((q+2)*(|t|+2))^(2*ε)) ∧
      (χ≠1 → ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
        ‖deriv χ.LFunction s‖≤K*((q+2)*(|t|+2))^(2*ε)) := by
  obtain ⟨K₀,hK₀,h₀⟩ := regularSeries_norm_small_power hε hε1
  obtain ⟨K₁,hK₁,h₁⟩ := LFunction_deriv_norm_small_power hε hε1
  let K := 1+K₀*8^(2*ε)+K₁*4^(2*ε)
  have hp₀ : 0≤K₀*8^(2*ε) := by positivity
  have hp₁ : 0≤K₁*4^(2*ε) := by positivity
  have hK : 1≤K := by dsimp [K]; linarith
  refine ⟨K,hK,?_⟩
  intro q _ χ t
  have hq : (0:ℝ)≤q := 𝒯 q
  have ht : 0≤|t| := abs_nonneg t
  have hp : 0≤((q:ℝ)+2)*(|t|+2) := by positivity
  have he : 0≤2*ε := by positivity
  constructor
  · intro s hs hn
    have hb := h₀ _ (characterMean χ) (2*q+3) (positiveCoefficients_zero _)
      (positiveCoefficients_norm_le (fun n => χ.norm_le_one _)) (characterMean_norm_le χ)
      (by positivity) (fun t ht => discrepancy_characterMean_bound χ ht) s (by linarith)
    change ‖characterRegular χ s‖≤_ at hb
    have hb' : (2*q+3+1)*(‖s‖+2)≤8*(((q:ℝ)+2)*(|t|+2)) := by
      nlinarith [mul_nonneg (show (0:ℝ)≤2*q+4 by positivity) (sub_nonneg.mpr hn)]
    calc
      _ ≤ K₀*((2*q+3+1)*(‖s‖+2))^(2*ε) := hb
      _ ≤ K₀*(8*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
        mul_le_mul_of_nonneg_left (𝓥 (by positivity) hb' he) hK₀.le
      _ = (K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε) := by rw [𝓠 (by norm_num) hp]; ring
      _ ≤ _ := by gcongr; dsimp [K]; linarith
  · intro hχ s hs hn
    have hb := h₁ q χ hχ s (by linarith)
    have hb' : (q+2)*(‖s‖+2)≤4*(((q:ℝ)+2)*(|t|+2)) := by
      nlinarith [mul_nonneg (show (0:ℝ)≤q+2 by positivity) (sub_nonneg.mpr hn)]
    calc
      _ ≤ K₁*((q+2)*(‖s‖+2))^(2*ε) := hb
      _ ≤ K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
        mul_le_mul_of_nonneg_left (𝓥 (by positivity) hb' he) hK₁.le
      _ = (K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε) := by rw [𝓠 (by norm_num) hp]; ring
      _ ≤ _ := by gcongr; dsimp [K]; linarith
lemma line_growth_lipschitz {f : ℂ → ℂ} {t D : ℝ} (hf : Differentiable ℂ f)
    (hb : ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv f s‖≤D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re)
    (hzn : ‖z‖+2≤4*(|t|+2)) (hwn : ‖w‖+2≤4*(|t|+2)) :
    ‖f z-f w‖≤D*‖z-w‖ := by
  let S := {s : ℂ | 1 ≤ s.re} ∩ Metric.closedBall 0 (4*(|t|+2)-2)
  have hS : Convex ℝ S := (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z _ => hf z) ?_ hS
      ⟨hw,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
      ⟨hz,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
  intro s hs
  exact hb s hs.1 (by have := hs.2; simp only [Metric.mem_closedBall,dist_zero_right] at this; linarith)
end
lemma three_four_one_lower {a D E : ℝ} (ha : 0≤a) (hD : 1≤D) (hE : 1≤E)
    (h : ∀ δ : ℝ,0<δ → δ≤1 → 1≤(2*D/δ)^3*(a+D*δ)^4*E) :
    1/(256*D^6*E)≤a := by
  have hD0 : 0<D := by linarith
  have hE0 : 0<E := by linarith
  let δ := 1/(256*D^7*E)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδ1 : δ≤1 := by
    have hp : (1:ℝ)≤D^7 := one_le_pow₀ hD
    have hp' : (1:ℝ)≤D^7*E := one_le_mul_of_one_le_of_one_le hp hE
    dsimp [δ]
    apply (div_le_one (by positivity)).mpr
    linarith
  have he : 1/(256*D^6*E)=D*δ := by dsimp [δ]; field_simp
  rw [he]
  by_contra! han
  have hb : a+D*δ≤2*D*δ := by linarith
  have hh := h δ hδ hδ1
  have hu : (2*D/δ)^3*(a+D*δ)^4*E≤(2*D/δ)^3*(2*D*δ)^4*E := by gcongr
  have hv : (2*D/δ)^3*(2*D*δ)^4*E=1/2 := by dsimp [δ]; field_simp; norm_num
  rw [hv] at hu
  linarith
open Complex Filter Topology Finset
lemma line_sample_norm {δ t u : ℝ} (hδ : 0≤δ) (hδ1 : δ≤1) (hu : |u|≤2*|t|) :
    ‖(1:ℂ)+δ+I*u‖+2≤4*(|t|+2) := by
  have h := 𝔮 ((1:ℂ)+δ+I*u)
  simp only [𝔄 ,𝕶 ,𝓃 ,𝓯 ,𝓹 ,
    𝓺 ,𝓘 ,mul_zero,zero_mul,sub_self,add_zero,𝓶 ,
    𝔾 ,𝓪 ,one_mul,zero_add] at h
  rw [abs_of_nonneg (by linarith : (0:ℝ)≤1+δ)] at h
  linarith [abs_nonneg t]
lemma LFunction_norm_le_regular_add_pole {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    ‖χ.LFunction s‖≤‖characterRegular χ s‖+1/‖s-1‖ := by
  rw [LFunction_regularSeries_characterMean χ hs]
  apply (norm_add_le _ _).trans
  dsimp [characterRegular]
  apply add_le_add le_rfl
  rw [norm_div]
  exact div_le_div_of_nonneg_right (characterMean_norm_le χ) (norm_nonneg _)
lemma characterRegular_eq_nonprincipal {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {s : ℂ} (hs : 0<s.re) : characterRegular χ s=χ.LFunction s := by
  rw [characterRegular,characterMean_eq_zero hχ,regularSeries_character_eq hχ hs]
lemma nonprincipal_line_lower_aux {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {t c K P : ℝ} (hc : 0<c) (_hc1 : c≤1) (hK : 1≤K) (hP : 1≤P)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
    (hsi : χ^2=1 → c/P≤‖χ.LFunction 1‖) :
    min (c/2) (1/(256*K^6*(K+K/c)))/P^8≤‖χ.LFunction (1+I*t)‖ := by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  have hhc : 0<K+K/c := by positivity
  have hKP : 1≤K*P := one_le_mul_of_one_le_of_one_le hK hP
  have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2) := by
    simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
  have hn1 : ‖(1:ℂ)‖+2≤4*(|t|+2) := by norm_num; linarith [abs_nonneg t]
  by_cases hsmall : χ^2=1 ∧ |t|≤c/(2*K*P^2)
  · have hdiff := line_growth_lipschitz (DirichletCharacter.differentiable_LFunction hχ) hd
      (z:=1) (w:=1+I*t) (by simp) (by simp) hn1 hn0
    have hnorm : ‖(1:ℂ)-(1+I*t)‖=|t| := by
      rw [show (1:ℂ)-(1+I*t)=-(I*t) by ring,norm_neg,norm_mul,ĉ ,one_mul,
        𝒴 ,𝒱 ]
    rw [hnorm] at hdiff
    have hdiff' : ‖χ.LFunction 1-χ.LFunction (1+I*t)‖≤c/(2*P) := by
      calc
        _ ≤ K*P*|t| := hdiff
        _ ≤ K*P*(c/(2*K*P^2)) := mul_le_mul_of_nonneg_left hsmall.2 (by positivity)
        _ = _ := by field_simp
    have hval : c/(2*P)≤‖χ.LFunction (1+I*t)‖ := by
      have htri := norm_add_le (χ.LFunction 1-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
      rw [sub_add_cancel] at htri
      have he : c/P=2*(c/(2*P)) := by ring
      have hsi' := hsi hsmall.1
      rw [he] at hsi'
      linarith
    have hP8 : P≤P^8 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤8 by norm_num)
    calc
      _ ≤ (c/2)/P^8 := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (c/2)/P := div_le_div_of_nonneg_left (by positivity) hP0 hP8
      _ = c/(2*P) := by ring
      _ ≤ _ := hval
  · have hLo : 1/(256*(K*P)^6*((K+K/c)*P^2))≤‖χ.LFunction (1+I*t)‖ := by
      apply three_four_one_lower (norm_nonneg _) hKP
        (one_le_mul_of_one_le_of_one_le (by linarith [div_pos hK0 hc]) (one_le_pow₀ hP))
      intro δ hδ hδ1
      have hrδ : ((1:ℂ)+δ+I*t).re=1+δ := by simp
      have hrδ2 : ((1:ℂ)+δ+2*I*t).re=1+δ := by simp
      have hnδ := line_sample_norm hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
      have hnδ2 : ‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2) := by
        simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
          line_sample_norm hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
      have hL0 : ‖DirichletCharacter.LFunctionTrivChar q (1+δ)‖≤2*(K*P)/δ := by
        have hn : ‖(1:ℂ)+δ‖+2≤4*(|t|+2) := by
          simpa using line_sample_norm hδ.le hδ1 (t:=t) (u:=0) (by simp)
        have hreg := hr (1:DirichletCharacter ℂ q) (1+δ) (by simp; linarith) hn
        have hp := LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ q)
          (s:=1+δ) (by simp; linarith)
        have hden : ‖(1:ℂ)+δ-1‖=δ := by simp [𝒴 ,𝒱 ,abs_of_pos hδ]
        rw [hden] at hp
        change ‖DirichletCharacter.LFunction (1:DirichletCharacter ℂ q) (1+δ)‖≤_
        apply (hp.trans (add_le_add hreg le_rfl)).trans
        apply (le_div_iff₀ hδ).mpr
        have hd : (K*P)*δ≤K*P := mul_le_of_le_one_right (by positivity) hδ1
        field_simp
        nlinarith
      have hLχ : ‖χ.LFunction (1+δ+I*t)‖≤‖χ.LFunction (1+I*t)‖+(K*P)*δ := by
        have hl := line_growth_lipschitz (DirichletCharacter.differentiable_LFunction hχ) hd
          (z:=1+δ+I*t) (w:=1+I*t) (by simp; linarith) (by simp) hnδ hn0
        have hden : ‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ := by
          rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,𝒴 ,𝒱 ,abs_of_pos hδ]
        rw [hden] at hl
        have ht := norm_add_le (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
        rw [sub_add_cancel] at ht
        linarith
      have hL2 : ‖(χ^2).LFunction (1+δ+2*I*t)‖≤(K+K/c)*P^2 := by
        by_cases hχ2 : χ^2=1
        · have ht : c/(2*K*P^2)< |t| := lt_of_not_ge (fun ht => hsmall ⟨hχ2,ht⟩)
          have ht0 : 0< |t| := (by positivity : 0<c/(2*K*P^2)).trans ht
          have hp := LFunction_norm_le_regular_add_pole (χ^2) (s:=1+δ+2*I*t) (by rw [hrδ2]; linarith)
          have hn : 2*|t|≤‖(1:ℂ)+δ+2*I*t-1‖ := by
            have h := 𝓏 ((1:ℂ)+δ+2*I*t-1)
            simpa [abs_mul] using h
          have hfrac : 1/‖(1:ℂ)+δ+2*I*t-1‖≤K*P^2/c := by
            apply (div_le_div_of_nonneg_left zero_le_one (by positivity : 0<2*|t|) hn).trans
            apply (div_le_iff₀ (by positivity : 0<2*|t|)).mpr
            have ht' := (div_lt_iff₀ (by positivity : 0<2*K*P^2)).mp ht
            rw [div_mul_eq_mul_div]
            apply (le_div_iff₀ hc).mpr
            nlinarith
          have hreg := hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
          have hP2 : P≤P^2 := by nlinarith
          have h := hp.trans (add_le_add hreg hfrac)
          apply h.trans
          calc
            K*P+K*P^2/c ≤ K*P^2+K*P^2/c := add_le_add (mul_le_mul_of_nonneg_left hP2 hK0.le) le_rfl
            _ = _ := by ring
        · have hreg := hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
          rw [characterRegular_eq_nonprincipal hχ2 (by rw [hrδ2]; linarith)] at hreg
          have hP2 : P≤P^2 := by nlinarith
          exact hreg.trans (by nlinarith [mul_le_mul_of_nonneg_left hP2 hK0.le,div_pos hK0 hc])
      have hprod := χ.norm_LFunction_product_ge_one hδ t
      simp only [norm_mul,norm_pow] at hprod
      exact hprod.trans (by gcongr)
    calc
      _ ≤ (1/(256*K^6*(K+K/c)))/P^8 := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1/(256*(K*P)^6*((K+K/c)*P^2)) := by field_simp
      _ ≤ _ := hLo
lemma nonprincipal_line_lower {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ t : ℝ,
        c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (1+I*t)‖ := by
  obtain ⟨K,hK,hgrowth⟩ := character_line_bounds (by linarith : 0<ε/16) (by linarith : ε/16≤1/2)
  obtain ⟨c₀,hc₀,hsiegel⟩ := quadratic_siegel (by linarith : 0<ε/8) (by linarith : ε/8≤1)
  let c := min c₀ 1
  have hc : 0<c := lt_min hc₀ zero_lt_one
  have hc1 : c≤1 := min_le_right _ _
  let d := min (c/2) (1/(256*K^6*(K+K/c)))
  have hK0 : 0<K := by linarith
  have hd : 0<d := by dsimp [d]; positivity
  refine ⟨d,hd,?_⟩
  intro q _ χ hχp hχ t
  let X : ℝ := ((q:ℝ)+2)*(|t|+2)
  let P : ℝ := X^(ε/8)
  have hX : 1≤X := by dsimp [X]; nlinarith [𝒯 (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := 𝓍 hX (by positivity)
  have he : 2*(ε/16)=ε/8 := by ring
  have hsi : χ^2=1 → c/P≤‖χ.LFunction 1‖ := by
    intro hχ2
    have hq : (q:ℝ)+1≤X := by dsimp [X]; nlinarith [𝒯 (α:=ℝ) q,abs_nonneg t]
    calc
      c/P = c*X^(-(ε/8)) := by rw [𝓅 hX0.le]; rfl
      _ ≤ c₀*((q:ℝ)+1)^(-(ε/8)) := by
        apply mul_le_mul (min_le_left _ _) (𝓨 (by positivity) hq (by linarith))
          (𝒿 hX0.le _) hc₀.le
      _ ≤ _ := hsiegel q χ hχp hχ hχ2
  have hh := nonprincipal_line_lower_aux hχ hc hc1 hK hP
    (fun ψ s hs hn => by simpa only [he] using (hgrowth q ψ t).1 s hs hn)
    (fun s hs hn => by simpa only [he] using (hgrowth q χ t).2 hχ s hs hn) hsi
  have hP8 : P^8=X^ε := by
    dsimp [P]
    rw [←𝓬 hX0.le]
    congr 1
    norm_num
  change d/P^8≤_ at hh
  rw [hP8] at hh
  change d*X^(-ε)≤_
  simpa only [𝓅 hX0.le,div_eq_mul_inv] using hh
lemma character_interior_lower {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t K P δ : ℝ} (hK : 1≤K) (hP : 1≤P) (hδ : 0<δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P) :
    δ/(2*K*P)≤‖χ.LFunction (1+δ+I*t)‖ := by
  have hKP : 1≤K*P := one_le_mul_of_one_le_of_one_le hK hP
  have hKP0 : 0<K*P := by linarith
  have hb (ψ : DirichletCharacter ℂ q) (u : ℝ) (hu : |u|≤2*|t|) :
      ‖ψ.LFunction (1+δ+I*u)‖≤2*K*P/δ := by
    have hp := LFunction_norm_le_regular_add_pole ψ (s:=1+δ+I*u) (by simp; linarith)
    have hn : δ≤‖(1:ℂ)+δ+I*u-1‖ := by
      simpa using 𝓁 ((1:ℂ)+δ+I*u-1)
    have hreg := hr ψ (1+δ+I*u) (by simp; linarith) (line_sample_norm hδ.le hδ1 hu)
    have hfrac := div_le_div_of_nonneg_left zero_le_one hδ hn
    apply (hp.trans (add_le_add hreg hfrac)).trans
    apply (le_div_iff₀ hδ).mpr
    have hd := mul_le_of_le_one_right hKP0.le hδ1
    have he : (K*P+1/δ)*δ=K*P*δ+1 := by field_simp
    rw [he]
    nlinarith
  have h0 : ‖DirichletCharacter.LFunctionTrivChar q (1+δ)‖≤2*K*P/δ := by
    simpa using hb (1:DirichletCharacter ℂ q) 0 (by simp)
  have h2 : ‖(χ^2).LFunction (1+δ+2*I*t)‖≤2*K*P/δ := by
    simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using hb (χ^2) (2*t) (by rw [abs_mul]; norm_num)
  have hh := χ.norm_LFunction_product_ge_one hδ t
  simp only [norm_mul,norm_pow] at hh
  have hu : 1≤(2*K*P/δ)^3*‖χ.LFunction (1+δ+I*t)‖^4*(2*K*P/δ) := hh.trans (by gcongr)
  have hp : (1:ℝ)^4≤((2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖)^4 := by convert hu using 1 <;> ring
  have hv := le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ)≠0) (by positivity) hp
  apply (div_le_iff₀ (by positivity : 0<2*K*P)).mpr
  have he : (2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖=(‖χ.LFunction (1+δ+I*t)‖*(2*K*P))/δ := by ring
  rw [he] at hv
  simpa only [one_mul] using (le_div_iff₀ hδ).mp hv
lemma nonprincipal_strip_lower_aux {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {t c K P δ : ℝ} (hc : 0<c) (hK : 1≤K) (hP : 1≤P)
    (hδ : 0≤δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
    (hl : c/P≤‖χ.LFunction (1+I*t)‖) :
    (c/(4*K^2))/P^3≤‖χ.LFunction (1+δ+I*t)‖ := by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  by_cases hnear : δ≤c/(2*K*P^2)
  · have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2) := by
      simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := line_sample_norm hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hdif := line_growth_lipschitz (DirichletCharacter.differentiable_LFunction hχ) hd
      (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) hn0 hnδ
    have hnorm : ‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ := by
      rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,𝒴 ,𝒱 ,abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)‖≤c/(2*P) := by
      apply hdif.trans
      calc
        K*P*δ ≤ K*P*(c/(2*K*P^2)) := mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = _ := by field_simp
    have htri := norm_add_le (χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)) (χ.LFunction (1+δ+I*t))
    rw [sub_add_cancel] at htri
    have hva : c/(2*P)≤‖χ.LFunction (1+δ+I*t)‖ := by
      have he : c/P=2*(c/(2*P)) := by ring
      rw [he] at hl
      linarith
    apply le_trans ?_ hva
    rw [div_div]
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    have hP3 : P≤P^3 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
    have hK2 : 1≤K^2 := one_le_pow₀ hK
    nlinarith [mul_le_mul_of_nonneg_left hP3 (show (0:ℝ)≤4*K^2 by positivity)]
  · have hδ0 : 0<δ := (by positivity : 0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
    apply le_trans ?_ (character_interior_lower χ hK hP hδ0 hδ1 hr)
    calc
      (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P) := by field_simp; norm_num
      _ ≤ δ/(2*K*P) := div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)
lemma nonprincipal_strip_lower {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ σ t : ℝ, 1≤σ → σ≤2 →
        c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖ := by
  obtain ⟨K,hK,hg⟩ := character_line_bounds (by linarith : 0<ε/6) (by linarith : ε/6≤1/2)
  obtain ⟨c,hc,hl⟩ := nonprincipal_line_lower (by linarith : 0<ε/3) (by linarith : ε/3≤1)
  have hK0 : 0<K := by linarith
  refine ⟨c/(4*K^2),by positivity,?_⟩
  intro q _ χ hχp hχ σ t hσ hσ2
  let X : ℝ := ((q:ℝ)+2)*(|t|+2)
  let P : ℝ := X^(ε/3)
  have hX : 1≤X := by dsimp [X]; nlinarith [𝒯 (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := 𝓍 hX (by positivity)
  have he : 2*(ε/6)=ε/3 := by ring
  have hl' : c/P≤‖χ.LFunction (1+I*t)‖ := by
    have hh := hl q χ hχp hχ t
    change c*X^(-(ε/3))≤_ at hh
    change c/X^(ε/3)≤_
    simpa only [𝓅 hX0.le,div_eq_mul_inv] using hh
  have hb := nonprincipal_strip_lower_aux hχ hc hK hP (δ:=σ-1) (by linarith) (by linarith)
    (fun ψ s hs hn => by simpa only [he] using (hg q ψ t).1 s hs hn)
    (fun s hs hn => by simpa only [he] using (hg q χ t).2 hχ s hs hn) hl'
  have hP3 : P^3=X^ε := by dsimp [P]; rw [←𝓬 hX0.le]; congr 1; norm_num
  rw [hP3] at hb
  have hs : (1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t := by push_cast; ring
  rw [hs] at hb
  change (c/(4*K^2))*X^(-ε)≤_
  simpa only [𝓅 hX0.le,div_eq_mul_inv] using hb
end LargePrimeGaps
end OAI
-- PrincipalGrowth
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
lemma zetaRegular_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℂ, 1-ε/2 ≤ s.re →
      ‖zetaRegular s‖ ≤ K*(‖s‖+2)^(2*ε) ∧
      ‖deriv zetaRegular s‖ ≤ K*(‖s‖+2)^(2*ε) := by
  obtain ⟨K₀,hK₀,h₀⟩ := regularSeries_norm_small_power hε hε1
  obtain ⟨K₁,hK₁,h₁⟩ := regularSeries_deriv_norm_small_power hε hε1
  let K := 1+(K₀+K₁)*2^(2*ε)
  have hK : 1 ≤ K := by dsimp [K]; linarith [show 0 < (K₀+K₁)*2^(2*ε) by positivity]
  refine ⟨K,hK,?_⟩
  intro s hs
  have hb₀ := h₀ _ 1 1 (positiveCoefficients_zero _) (positiveCoefficients_norm_le (by simp))
    (by simp) zero_le_one (fun t ht => discrepancy_constant_bound ht) s (by linarith)
  have hb₁ := h₁ _ 1 1 (positiveCoefficients_zero _) (positiveCoefficients_norm_le (by simp))
    (by simp) zero_le_one (fun t ht => discrepancy_constant_bound ht) s hs
  change ‖zetaRegular s‖ ≤ _ at hb₀
  change ‖deriv zetaRegular s‖ ≤ _ at hb₁
  norm_num only [one_add_one_eq_two] at hb₀ hb₁
  rw [𝓠 (by norm_num) (by positivity)] at hb₀ hb₁
  constructor
  · apply hb₀.trans
    have hc : K₀*2^(2*ε) ≤ K := by dsimp [K]; nlinarith [𝓉 (by norm_num : (0:ℝ)<2) (2*ε)]
    calc
      _ = (K₀*2^(2*ε))*(‖s‖+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  · apply hb₁.trans
    have hc : K₁*2^(2*ε) ≤ K := by dsimp [K]; nlinarith [𝓉 (by norm_num : (0:ℝ)<2) (2*ε)]
    calc
      _ = (K₁*2^(2*ε))*(‖s‖+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
lemma zeta_deriv_eq_regular {s : ℂ} (hs : 0 < s.re) (hs1 : s≠1) :
    deriv riemannZeta s = deriv zetaRegular s-1/(s-1)^2 := by
  have he : riemannZeta =ᶠ[𝓝 s] fun z => zetaRegular z+1/(z-1) := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs),
      eventually_ne_nhds hs1] with z hz hz1
    rw [zetaRegular_eq hz hz1,sub_add_cancel]
  rw [he.deriv_eq]
  have hd := (hasDerivAt_const s (1:ℂ)).div ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr hs1)
  have hh := (zetaRegular_differentiableAt hs).hasDerivAt.add hd
  simpa only [Pi.add_def, Pi.div_def, id_eq, zero_mul, one_mul, zero_sub, neg_div, sub_eq_add_neg, zero_add] using hh.deriv
lemma horizontal_growth_lipschitz {f : ℂ → ℂ} {t D : ℝ}
    (hf : ∀ s : ℂ, 1 ≤ s.re → s.im=t → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv f s‖ ≤ D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re) (hzt : z.im=t) (hwt : w.im=t)
    (hzn : ‖z‖+2 ≤ 4*(|t|+2)) (hwn : ‖w‖+2 ≤ 4*(|t|+2)) :
    ‖f z-f w‖ ≤ D*‖z-w‖ := by
  let S := ({s : ℂ | 1 ≤ s.re} ∩ {s : ℂ | s.im=t}) ∩ Metric.closedBall 0 (4*(|t|+2)-2)
  have hi : Convex ℝ {s : ℂ | s.im=t} := convex_hyperplane (.mk 𝓶 𝖝 ) t
  have hS : Convex ℝ S := ((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z hz => hf z hz.1.1 hz.1.2) ?_ hS
    ⟨⟨hw,hwt⟩,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
    ⟨⟨hz,hzt⟩,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
  intro s hs
  exact hb s hs.1.1 hs.1.2 (by have := hs.2; simp only [Metric.mem_closedBall,dist_zero_right] at this; linarith)
lemma zeta_high_line_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ, 1 ≤ |t| →
      (∀ ψ : DirichletCharacter ℂ 1, ∀ s : ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
        ‖characterRegular ψ s‖ ≤ K*(|t|+2)^(2*ε)) ∧
      (∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) →
        ‖deriv riemannZeta s‖ ≤ K*(|t|+2)^(2*ε)) := by
  obtain ⟨K₀,hK₀,h₀⟩ := character_line_bounds hε hε1
  obtain ⟨K₁,hK₁,h₁⟩ := zetaRegular_bounds hε hε1
  let K := K₀*3^(2*ε)+K₁*4^(2*ε)+1
  have hK₀' : 0 < K₀ := by linarith
  have hK₁' : 0 < K₁ := by linarith
  have hK : 1 ≤ K := by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity, show 0 < K₁*4^(2*ε) by positivity]
  refine ⟨K,hK,?_⟩
  intro t ht
  have hP : 1 ≤ (|t|+2)^(2*ε) := 𝓍 (by linarith [abs_nonneg t]) (by positivity)
  constructor
  · intro ψ s hs hn
    have hb := (h₀ 1 ψ t).1 s hs hn
    norm_num only [𝔖 ,show (1:ℝ)+2=3 by norm_num] at hb
    rw [𝓠 (by norm_num) (by positivity)] at hb
    apply hb.trans
    have hc : K₀*3^(2*ε) ≤ K := by dsimp [K]; linarith [show 0 < K₁*4^(2*ε) by positivity]
    convert mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (|t|+2)^(2*ε)) using 1
    ring
  · intro s hs him hn
    have hs1 : s≠1 := by intro h; simp [h] at him; rw [←him] at ht; norm_num at ht
    have hd := (h₁ s (by linarith)).2
    have hden : 1 ≤ ‖s-1‖ := by
      have h := 𝓏 (s-1)
      simp only [𝖜 ,𝔾 ,sub_zero,him] at h
      exact ht.trans h
    have hfrac : ‖(1:ℂ)/(s-1)^2‖ ≤ 1 := by
      simp only [norm_div,norm_one,norm_pow]
      exact div_le_one_of_le₀ (one_le_pow₀ hden) (by positivity)
    rw [zeta_deriv_eq_regular (by linarith) hs1]
    apply (norm_sub_le _ _).trans
    have hnorm := 𝓥 (by positivity : 0 ≤ ‖s‖+2) hn (by positivity : 0 ≤ 2*ε)
    rw [𝓠 (by norm_num) (by positivity)] at hnorm
    have hc : K₁*4^(2*ε)+1 ≤ K := by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity]
    calc
      _ ≤ K₁*(‖s‖+2)^(2*ε)+1 := add_le_add hd hfrac
      _ ≤ (K₁*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε) := by nlinarith
      _ = (K₁*4^(2*ε)+1)*(|t|+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
lemma zeta_high_line_lower_aux {t K P : ℝ} (ht : 1 ≤ |t|) (hK : 1 ≤ K) (hP : 1 ≤ P)
    (hr : ∀ ψ : DirichletCharacter ℂ 1, ∀ s : ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
      ‖characterRegular ψ s‖ ≤ K*P)
    (hd : ∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv riemannZeta s‖ ≤ K*P) :
    (1/(512*K^7))/P^7 ≤ ‖riemannZeta (1+I*t)‖ := by
  have hK0 : 0 < K := by linarith
  have hP0 : 0 < P := by linarith
  have hKP : 1 ≤ K*P := one_le_mul_of_one_le_of_one_le hK hP
  have hh : 1/(256*(K*P)^6*(2*K*P)) ≤ ‖riemannZeta (1+I*t)‖ := by
    apply three_four_one_lower (norm_nonneg _) hKP (by linarith)
    intro δ hδ hδ1
    have hn0 : ‖(1:ℂ)+I*t‖+2 ≤ 4*(|t|+2) := by
      simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := line_sample_norm hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hL0 : ‖DirichletCharacter.LFunctionTrivChar 1 (1+δ)‖ ≤ 2*(K*P)/δ := by
      have hn : ‖(1:ℂ)+δ‖+2 ≤ 4*(|t|+2) := by
        simpa using line_sample_norm hδ.le hδ1 (t:=t) (u:=0) (by simp)
      have hreg := hr 1 (1+δ) (by simp; linarith) hn
      have hp := LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ 1)
        (s:=1+δ) (by simp; linarith)
      have hden : ‖(1:ℂ)+δ-1‖=δ := by simp [𝒴 ,𝒱 ,abs_of_pos hδ]
      rw [hden] at hp
      change ‖DirichletCharacter.LFunction (1:DirichletCharacter ℂ 1) (1+δ)‖ ≤ _
      apply (hp.trans (add_le_add hreg le_rfl)).trans
      apply (le_div_iff₀ hδ).mpr
      have hd := mul_le_of_le_one_right (by positivity : 0 ≤ K*P) hδ1
      field_simp
      nlinarith
    have hL1 : ‖riemannZeta (1+δ+I*t)‖ ≤ ‖riemannZeta (1+I*t)‖+(K*P)*δ := by
      have hf (s : ℂ) (_hs : 1 ≤ s.re) (him : s.im=t) : DifferentiableAt ℂ riemannZeta s := by
        apply differentiableAt_riemannZeta
        intro hs
        simp [hs] at him
        rw [←him] at ht
        norm_num at ht
      have hl := horizontal_growth_lipschitz hf hd (z:=1+δ+I*t) (w:=1+I*t)
        (by simp; linarith) (by simp) (by simp) (by simp) hnδ hn0
      have hden : ‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ := by
        rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,𝒴 ,𝒱 ,abs_of_pos hδ]
      rw [hden] at hl
      have hh := norm_add_le (riemannZeta (1+δ+I*t)-riemannZeta (1+I*t)) (riemannZeta (1+I*t))
      rw [sub_add_cancel] at hh
      linarith
    have hL2 : ‖riemannZeta (1+δ+2*I*t)‖ ≤ 2*K*P := by
      have hn : ‖(1:ℂ)+δ+2*I*t‖+2 ≤ 4*(|t|+2) := by
        simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
          line_sample_norm hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
      have hp := LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ 1)
        (s:=1+δ+2*I*t) (by simp; linarith)
      rw [DirichletCharacter.LFunction_modOne_eq] at hp
      have hreg := hr 1 (1+δ+2*I*t) (by simp; linarith) hn
      have hden : 1 ≤ ‖(1:ℂ)+δ+2*I*t-1‖ := by
        have hb := 𝓏 ((1:ℂ)+δ+2*I*t-1)
        simp [abs_mul] at hb
        linarith
      have hfrac : 1/‖(1:ℂ)+δ+2*I*t-1‖ ≤ 1 := div_le_one_of_le₀ hden (norm_nonneg _)
      linarith
    have hprod := (1:DirichletCharacter ℂ 1).norm_LFunction_product_ge_one hδ t
    simp only [one_pow,DirichletCharacter.LFunction_modOne_eq,norm_mul,norm_pow] at hprod
    have hL0' : ‖riemannZeta (1+δ)‖ ≤ 2*(K*P)/δ := by
      simpa only [DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq] using hL0
    exact hprod.trans (by gcongr)
  convert hh using 1
  field_simp
  ring
lemma zeta_high_line_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ |t| →
      c*(|t|+2)^(-ε) ≤ ‖riemannZeta (1+I*t)‖ := by
  obtain ⟨K,hK,hg⟩ := zeta_high_line_bounds (by linarith : 0 < ε/14) (by linarith : ε/14 ≤ 1/2)
  have hK0 : 0 < K := by linarith
  refine ⟨1/(512*K^7),by positivity,?_⟩
  intro t ht
  let P : ℝ := (|t|+2)^(ε/7)
  have hP : 1 ≤ P := 𝓍 (by linarith [abs_nonneg t]) (by positivity)
  have he : 2*(ε/14)=ε/7 := by ring
  have hh := zeta_high_line_lower_aux ht hK hP
    (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
    (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn)
  have hP7 : P^7=(|t|+2)^ε := by
    dsimp [P]
    rw [←𝓬 (by positivity : 0 ≤ |t|+2)]
    congr 1
    norm_num
  rw [hP7] at hh
  simpa only [𝓅 (by positivity : 0 ≤ |t|+2),div_eq_mul_inv] using hh
lemma zeta_high_strip_lower_aux {t c K P δ : ℝ} (ht : 1 ≤ |t|) (hc : 0<c) (hK : 1≤K) (hP : 1≤P)
    (hδ : 0≤δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ 1,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1 ≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv riemannZeta s‖≤K*P)
    (hl : c/P≤‖riemannZeta (1+I*t)‖) :
    (c/(4*K^2))/P^3≤‖riemannZeta (1+δ+I*t)‖ := by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  by_cases hnear : δ≤c/(2*K*P^2)
  · have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2) := by
      simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := line_sample_norm hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hf (s : ℂ) (_hs : 1 ≤ s.re) (him : s.im=t) : DifferentiableAt ℂ riemannZeta s := by
      apply differentiableAt_riemannZeta
      intro hs
      simp [hs] at him
      rw [←him] at ht
      norm_num at ht
    have hdif := horizontal_growth_lipschitz hf hd
      (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) (by simp) (by simp) hn0 hnδ
    have hnorm : ‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ := by
      rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,𝒴 ,𝒱 ,abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)‖≤c/(2*P) := by
      apply hdif.trans
      calc
        K*P*δ ≤ K*P*(c/(2*K*P^2)) := mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = _ := by field_simp
    have htri := norm_add_le (riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)) (riemannZeta (1+δ+I*t))
    rw [sub_add_cancel] at htri
    have hva : c/(2*P)≤‖riemannZeta (1+δ+I*t)‖ := by
      have he : c/P=2*(c/(2*P)) := by ring
      rw [he] at hl
      linarith
    apply le_trans ?_ hva
    rw [div_div]
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    have hP3 : P≤P^3 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
    have hK2 : 1≤K^2 := one_le_pow₀ hK
    nlinarith [mul_le_mul_of_nonneg_left hP3 (show (0:ℝ)≤4*K^2 by positivity)]
  · have hδ0 : 0<δ := (by positivity : 0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
    have hInt := character_interior_lower (1:DirichletCharacter ℂ 1) hK hP hδ0 hδ1 hr
    rw [DirichletCharacter.LFunction_modOne_eq] at hInt
    apply le_trans ?_ hInt
    calc
      (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P) := by field_simp; norm_num
      _ ≤ δ/(2*K*P) := div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)
lemma zeta_high_strip_lower {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c ∧ ∀ σ t : ℝ, 1≤σ → σ≤2 → 1 ≤ |t| →
        c*(|t|+2)^(-ε)≤‖riemannZeta (σ+I*t)‖ := by
  obtain ⟨K,hK,hg⟩ := zeta_high_line_bounds (by linarith : 0<ε/6) (by linarith : ε/6≤1/2)
  obtain ⟨c,hc,hl⟩ := zeta_high_line_lower (by linarith : 0<ε/3) (by linarith : ε/3≤1)
  have hK0 : 0<K := by linarith
  refine ⟨c/(4*K^2),by positivity,?_⟩
  intro σ t hσ hσ2 ht
  let X : ℝ := (|t|+2)
  let P : ℝ := X^(ε/3)
  have hX : 1≤X := by dsimp [X]; linarith [abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := 𝓍 hX (by positivity)
  have he : 2*(ε/6)=ε/3 := by ring
  have hl' : c/P≤‖riemannZeta (1+I*t)‖ := by
    have hh := hl t ht
    change c*X^(-(ε/3))≤_ at hh
    change c/X^(ε/3)≤_
    simpa only [𝓅 hX0.le,div_eq_mul_inv] using hh
  have hb := zeta_high_strip_lower_aux ht hc hK hP (δ:=σ-1) (by linarith) (by linarith)
    (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
    (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn) hl'
  have hP3 : P^3=X^ε := by dsimp [P]; rw [←𝓬 hX0.le]; congr 1; norm_num
  rw [hP3] at hb
  have hs : (1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t := by push_cast; ring
  rw [hs] at hb
  change (c/(4*K^2))*X^(-ε)≤_
  simpa only [𝓅 hX0.le,div_eq_mul_inv] using hb
lemma principal_deriv_eq_regular {s : ℂ} (hs : 0 < s.re) :
    deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) s = zetaRegular s+(s-1)*deriv zetaRegular s := by
  have he : poleRemovedL (1:DirichletCharacter ℂ 1) =ᶠ[𝓝 s] (fun z => (z-1)*zetaRegular z+1) := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with z hz
    simpa only [poleRemovedL,ite_true] using poleRemovedZeta_eq hz
  have hh := (((hasDerivAt_id s).sub_const 1).mul (zetaRegular_differentiableAt hs).hasDerivAt).add_const 1
  rw [he.deriv_eq]
  simpa only [id_eq,one_mul,Pi.mul_apply] using hh.deriv
lemma principal_deriv_growth {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, 1-ε/4 ≤ s.re →
      ‖deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) s‖ ≤ K*(‖s‖+2)*(‖s‖+2)^ε := by
  obtain ⟨K,hK,hb⟩ := zetaRegular_bounds (by linarith : 0 < ε/2) (by linarith : ε/2 ≤ 1/2)
  have hK0 : 0 < K := by linarith
  refine ⟨K,hK0,?_⟩
  intro s hs
  obtain ⟨hl,hd⟩ := hb s (by linarith)
  rw [show 2*(ε/2)=ε by ring] at hl hd
  rw [principal_deriv_eq_regular (by linarith)]
  have hn : ‖s-1‖ ≤ ‖s‖+1 := by simpa using norm_sub_le s 1
  calc
    _ ≤ ‖zetaRegular s‖+‖s-1‖*‖deriv zetaRegular s‖ := by
      apply (norm_add_le _ _).trans_eq
      rw [norm_mul]
    _ ≤ K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε) := by gcongr
    _ = _ := by ring
lemma principal_strip_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      c*(|t|+2)/((|t|+2)^ε) ≤ ‖poleRemovedL (1:DirichletCharacter ℂ 1) (σ+I*t)‖ := by
  obtain ⟨c₀,hc₀,hl⟩ := zeta_high_strip_lower hε hε1
  let F := poleRemovedL (1:DirichletCharacter ℂ 1)
  let S : Set ℂ := (fun p : ℝ×ℝ => (p.1:ℂ)+I*p.2) '' (Set.Icc 1 2 ×ˢ Set.Icc (-1) 1)
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hmem (z : ℂ) : z∈S ↔ 1 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1 := by
    constructor
    · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
      simpa [abs_le,and_assoc] using And.intro hu hv
    · rintro ⟨h₁,h₂,h₃⟩
      refine ⟨(z.re,z.im),⟨⟨h₁,h₂⟩,abs_le.mp h₃⟩,?_⟩
      simpa only [mul_comm] using 𝖞 z
  have hc : ContinuousOn (fun z => (F z)⁻¹) S := by
    intro z hz
    exact (((poleRemovedL_differentiable 1).continuous.continuousAt).inv₀
      (poleRemovedL_ne_zero 1 ((hmem z).mp hz).1)).continuousWithinAt
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn hc
  let D := max M 1
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let c := min (c₀/3) (1/(3*D))
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  intro σ t hσ hσ2
  let z : ℂ := (σ:ℂ)+I*t
  have hz : 1 ≤ z.re := by simpa [z] using hσ
  have hT : 1 ≤ |t|+2 := by linarith [abs_nonneg t]
  have hP : 1 ≤ (|t|+2)^ε := 𝓍 hT hε.le
  by_cases ht : 1 ≤ |t|
  · have hz1 : z≠1 := by intro hh; have hi := congrArg Ď hh; simp [z] at hi; simp [hi] at ht; norm_num at ht
    have he : F z=(z-1)*riemannZeta z := by
      simp only [F,poleRemovedL,ite_true,DirichletCharacter.LFunctionTrivChar₁,𝓴 hz1,
        DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq]
    have hnorm : (|t|+2)/3 ≤ ‖z-1‖ := by
      have hi := 𝓏 (z-1)
      simp [z] at hi
      linarith
    have hlow := hl σ t hσ hσ2 ht
    rw [𝓅 (by positivity : 0 ≤ |t|+2),←div_eq_mul_inv] at hlow
    change c*(|t|+2)/( |t|+2)^ε ≤ ‖F z‖
    rw [he,norm_mul]
    calc
      _ ≤ (c₀/3)*(|t|+2)/(|t|+2)^ε := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (by positivity)
      _ = ((|t|+2)/3)*(c₀/(|t|+2)^ε) := by ring
      _ ≤ _ := mul_le_mul hnorm hlow (by positivity) (norm_nonneg _)
  · have ht1 : |t| ≤ 1 := le_of_not_ge ht
    have hzS : z∈S := (hmem z).mpr ⟨hz,by simpa [z] using hσ2,by simpa [z] using ht1⟩
    have hb := (hM z hzS).trans (le_max_left M 1)
    have hn : 0 < ‖F z‖ := norm_pos_iff.mpr (poleRemovedL_ne_zero 1 hz)
    rw [norm_inv,inv_eq_one_div] at hb
    have hlow : 1/D ≤ ‖F z‖ := by
      apply (div_le_iff₀ hD).mpr
      have hh := (div_le_iff₀ hn).mp hb
      nlinarith
    change c*(|t|+2)/(|t|+2)^ε ≤ ‖F z‖
    apply le_trans ?_ hlow
    calc
      _ ≤ c*(|t|+2) := div_le_self (by positivity) hP
      _ ≤ (1/(3*D))*3 := mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
      _ = 1/D := by ring
end LargePrimeGaps
end OAI
-- RieszBounds
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
noncomputable def logRiesz (f : ℂ → ℂ) (s : ℂ) : ℂ := (-deriv f s / f s)/(s*(s+1))
lemma near_line_denominator {z w : ℂ} {r : ℝ} (hz : 1 ≤ z.re) (hr : r ≤ 1/4)
    (hw : w∈Metric.closedBall z r) :
    w≠0 ∧ w+1≠0 ∧ (|z.im|+2)^2 ≤ 16*‖w‖*‖w+1‖ := by
  have hd : ‖w-z‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hre := 𝓁 (z-w)
  rw [𝓮 ,norm_sub_rev] at hre
  have hwre : 3/4 ≤ w.re := by linarith
  have hw0 : w≠0 := by intro h; simp [h] at hwre; norm_num at hwre
  have hw1 : w+1≠0 := by
    intro h
    have := congrArg 𝓒 h
    simp at this
    linarith
  have hna : 3/4 ≤ ‖w‖ := hwre.trans (𝓁 w)
  have hnb : 3/4 ≤ ‖w+1‖ := by
    have h := 𝓁 (w+1)
    simp only [𝔄 ,𝕶 ] at h
    linarith
  have ha : |z.im| ≤ ‖w‖+r := by
    have ht := norm_add_le (z-w) w
    rw [sub_add_cancel,norm_sub_rev] at ht
    linarith [𝓏 z]
  have hb : |z.im| ≤ ‖w+1‖+r := by
    have ht := norm_add_le (z-w) (w+1)
    rw [show z-w+(w+1)=z+1 by ring,norm_sub_rev] at ht
    have hi := 𝓏 (z+1)
    simp only [𝓶 ,𝔾 ,add_zero] at hi
    linarith
  have ha' : |z.im|+2 ≤ 4*‖w‖ := by linarith
  have hb' : |z.im|+2 ≤ 4*‖w+1‖ := by linarith
  refine ⟨hw0,hw1,?_⟩
  have hp := mul_le_mul ha' hb' (by positivity : 0 ≤ |z.im|+2) (by positivity : 0 ≤ 4*‖w‖)
  nlinarith
lemma logRiesz_local {f : ℂ → ℂ} {z : ℂ} {r m M : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1/4) (hm : 0 < m) (hM : 0 ≤ M) (hz : 1 ≤ z.re)
    (hf : ∀ w∈Metric.closedBall z r,AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z r,‖deriv f w‖ ≤ M)
    (hl : m ≤ ‖f z‖) (hMr : M*r ≤ m/2) :
    (∀ w∈Metric.closedBall z r,f w≠0) ∧
      DiffContOnCl ℂ (logRiesz f) (Metric.ball z r) ∧
      ∀ w∈Metric.closedBall z r,‖logRiesz f w‖ ≤ (32*M/m)/(|z.im|+2)^2 := by
  have hmem : z∈Metric.closedBall z r := Metric.mem_closedBall_self hr.le
  have hlo (w : ℂ) (hw : w∈Metric.closedBall z r) : m/2 ≤ ‖f w‖ := by
    have hd := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hf w hw).differentiableAt) hb (convex_closedBall z r) hw hmem
    have hdist : ‖z-w‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hw
    have hd' := hd.trans (mul_le_mul_of_nonneg_left hdist hM)
    have ht := norm_add_le (f z-f w) (f w)
    rw [sub_add_cancel] at ht
    linarith
  have hne (w : ℂ) (hw : w∈Metric.closedBall z r) : f w≠0 := by
    exact norm_pos_iff.mp ((by positivity : 0 < m/2).trans_le (hlo w hw))
  refine ⟨hne,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro w hw
    obtain ⟨hw0,hw1,_⟩ := near_line_denominator hz hr1 hw
    exact (((hf w hw).deriv.neg.div (hf w hw) (hne w hw)).div
      (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hw0 hw1)).differentiableWithinAt
  · intro w hw
    obtain ⟨hw0,hw1,hden⟩ := near_line_denominator hz hr1 hw
    have hnorm : 0 < ‖w‖*‖w+1‖ := mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hw1)
    have hb₀ : ‖deriv f w‖/‖f w‖ ≤ 2*M/m := by
      apply (div_le_div₀ hM (hb w hw) (by positivity : 0 < m/2) (hlo w hw)).trans_eq
      ring
    have hb₁ : 1/(‖w‖*‖w+1‖) ≤ 16/(|z.im|+2)^2 := by
      apply (div_le_div_iff₀ hnorm (by positivity)).mpr
      nlinarith
    simp only [logRiesz,norm_div,norm_neg,norm_mul]
    calc
      _ = (‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)) := by ring
      _ ≤ (2*M/m)*(16/(|z.im|+2)^2) := mul_le_mul hb₀ hb₁ (by positivity) (by positivity)
      _ = _ := by ring
lemma logRiesz_iteratedDeriv_bound {f : ℂ → ℂ} {z : ℂ} {r m M : ℝ}
    (n : ℕ) (hr : 0 < r) (hr1 : r ≤ 1/4) (hm : 0 < m) (hM : 0 ≤ M) (hz : 1 ≤ z.re)
    (hf : ∀ w∈Metric.closedBall z r,AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z r,‖deriv f w‖ ≤ M)
    (hl : m ≤ ‖f z‖) (hMr : M*r ≤ m/2) :
    ‖iteratedDeriv n (logRiesz f) z‖ ≤ (n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n := by
  have hh := logRiesz_local hr hr1 hm hM hz hf hb hl hMr
  exact 𝔊 n hr hh.2.1
    (fun w hw => hh.2.2 w (Metric.sphere_subset_closedBall hw))
lemma logRiesz_power_bound {f : ℂ → ℂ} {z : ℂ} {P W c K d : ℝ} (n : ℕ)
    (hP : 1 ≤ P) (hW : 0 < W) (hc : 0 < c) (hK : 0 < K) (hd : 0 < d)
    (hd1 : d ≤ 1/4) (hKd : K*d ≤ c/2) (hz : 1 ≤ z.re)
    (hf : ∀ w∈Metric.closedBall z (d/P^2), AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z (d/P^2), ‖deriv f w‖ ≤ K*W*P)
    (hl : c*W/P ≤ ‖f z‖) :
    ‖iteratedDeriv n (logRiesz f) z‖ ≤
      ((n.factorial:ℝ)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2 := by
  have hP0 : 0 < P := by linarith
  have hr1 : d/P^2 ≤ 1/4 := by
    apply (div_le_self hd.le (one_le_pow₀ hP)).trans hd1
  have hMr : (K*W*P)*(d/P^2) ≤ (c*W/P)/2 := by
    calc
      _ = (K*d)*W/P := by field_simp
      _ ≤ (c/2)*W/P := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKd hW.le) hP0.le
      _ = _ := by ring
  have hh := logRiesz_iteratedDeriv_bound n (by positivity : 0 < d/P^2) hr1
    (by positivity : 0 < c*W/P) (by positivity : 0 ≤ K*W*P) hz hf hb hl hMr
  apply hh.trans_eq
  rw [div_pow,pow_add,pow_mul]
  field_simp
lemma near_strip_geometry {σ t d P η : ℝ} (hσ : 1 ≤ σ) (hσ2 : σ ≤ 2)
    (hP : 1 ≤ P) (hd : 0 ≤ d) (hd1 : d ≤ 1/4) (hdη : d ≤ η/4)
    {w : ℂ} (hw : w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2)) :
    1-η/4 ≤ w.re ∧ ‖w‖+2 ≤ 3*(|t|+2) := by
  have hr : d/P^2 ≤ d := div_le_self hd (one_le_pow₀ hP)
  have hdist : ‖w-((σ:ℂ)+I*t)‖ ≤ d/P^2 := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hre := 𝓁 (((σ:ℂ)+I*t)-w)
  simp only [𝓮 ,𝔄 ,𝓃 ,𝓯 ,
    𝓹 ,𝓺 ,𝓘 ,mul_zero,zero_mul,sub_self,add_zero,norm_sub_rev] at hre
  have hnorm := norm_add_le (w-((σ:ℂ)+I*t)) ((σ:ℂ)+I*t)
  rw [sub_add_cancel] at hnorm
  have hnz := 𝔮 ((σ:ℂ)+I*t)
  simp only [𝔄 ,𝓶 ,𝓃 ,𝓘 ,
    𝓯 ,𝓪 ,𝓹 ,𝓺 ,zero_mul,mul_zero,
    one_mul,sub_self,zero_add,add_zero,abs_of_nonneg (by linarith : 0 ≤ σ)] at hnz
  constructor <;> linarith [abs_nonneg t]

set_option maxHeartbeats 1900000 in
theorem small_ball {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ d B : ℝ, 0 < d ∧ 0 < B ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ t : ℝ,
      let P := (((q:ℝ)+2)*(|t|+2))^ε
      ∀ w ∈ Metric.closedBall ((1:ℂ)+I*t) (d/P^2),
        χ.LFunction w ≠ 0 ∧ ‖(χ.LFunction w)⁻¹‖ ≤ B*P := by
  obtain ⟨c,hc,hl⟩ := nonprincipal_strip_lower hε hε1
  obtain ⟨K₀,hK₀,hb⟩ := LFunction_deriv_norm_small_power (by linarith : 0 < ε/2) (by linarith : ε/2 ≤ 1/2)
  let K := K₀*3^ε
  have hK : 0 < K := by dsimp [K]; positivity
  let d := min (min (1/4) (ε/4)) (c/(2*K))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε/4 := (min_le_left _ _).trans (min_le_right _ _)
  have hKd : K*d ≤ c/2 := by
    have h := min_le_right (min (1/4) (ε/4)) (c/(2*K))
    change d ≤ c/(2*K) at h
    have hh := mul_le_mul_of_nonneg_left h hK.le
    have he : K*(c/(2*K))=c/2 := by field_simp
    rwa [he] at hh

  refine ⟨d,2/c,hd,by positivity,?_⟩
  intro q _ χ hχp hχ t
  let σ : ℝ := 1
  have hσ : 1 ≤ σ := le_rfl
  have hσ2 : σ ≤ 2 := by norm_num [σ]
  let X : ℝ := ((q:ℝ)+2)*(|t|+2)
  let P : ℝ := X^ε
  have hX : 1 ≤ X := by dsimp [X]; nlinarith [𝒯 (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0 < X := by linarith
  have hP : 1 ≤ P := 𝓍 hX hε.le
  have hlow : c*1/P ≤ ‖χ.LFunction (σ+I*t)‖ := by
    have h := hl q χ hχp hχ σ t hσ hσ2
    change c*X^(-ε) ≤ _ at h
    simpa only [mul_one,𝓅 hX0.le,div_eq_mul_inv] using h
  have hbound : ∀ w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2), ‖deriv χ.LFunction w‖ ≤ K*1*P := by
    intro w hw
    obtain ⟨hre,hnorm⟩ := near_strip_geometry hσ hσ2 hP hd.le hd1 hdε hw
    have h := hb q χ hχ w (by linarith)
    rw [show 2*(ε/2)=ε by ring] at h
    have hn : ((q:ℝ)+2)*(‖w‖+2) ≤ 3*X := by
      dsimp [X]
      nlinarith [mul_nonneg (show (0:ℝ) ≤ q+2 by positivity) (sub_nonneg.mpr hnorm)]
    calc
      _ ≤ K₀*((q+2)*(‖w‖+2))^ε := h
      _ ≤ K₀*(3*X)^ε := mul_le_mul_of_nonneg_left (𝓥 (by positivity) hn hε.le) hK₀.le
      _ = K*1*P := by rw [𝓠 (by norm_num) hX0.le]; dsimp [K,P]; ring

  let z := (σ:ℂ)+I*t
  let r := d/P^2
  have hp : 0 < P := by linarith
  have hr : 0 < r := by unfold r; positivity
  have hf : ∀ w∈Metric.closedBall z r,AnalyticAt ℂ χ.LFunction w :=
    fun w _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt w
  have hmem : z∈Metric.closedBall z r := Metric.mem_closedBall_self hr.le
  have hM : 0 ≤ K*1*P := by positivity
  have hMr : K*1*P*r ≤ (c*1/P)/2 := by unfold r; field_simp; linarith
  have hlo (w : ℂ) (hw : w∈Metric.closedBall z r) : (c*1/P)/2 ≤ ‖χ.LFunction w‖ := by
    have he := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hf w hw).differentiableAt) hbound (convex_closedBall z r) hw hmem
    have hdist : ‖z-w‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hw
    have he' := he.trans (mul_le_mul_of_nonneg_left hdist hM)
    have ht := norm_add_le (χ.LFunction z-χ.LFunction w) (χ.LFunction w)
    rw [sub_add_cancel] at ht
    change c*1/P ≤ ‖χ.LFunction z‖ at hlow
    linarith
  intro P' w hw
  have hm := hlo w (by simpa [z,r,P,X,σ] using hw)
  have hpw := lt_of_lt_of_le (by positivity : 0 < (c*1/P)/2) hm
  refine ⟨norm_pos_iff.mp hpw,?_⟩
  change ‖(χ.LFunction w)⁻¹‖ ≤ 2/c*P
  rw [norm_inv,← one_div,div_le_iff₀ hpw]
  field_simp at hm ⊢
  linarith
end LargePrimeGaps
end OAI
end
namespace Bounds
open Complex Finset DirichletCharacter
set_option maxHeartbeats 1000000 in
theorem factor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (hs : 1/2 ≤ s.re) {p : ℕ} (hp : p.Prime) :
    1 - χ p * (p:ℂ)^(-s) ≠ 0 ∧ ‖(1 - χ p * (p:ℂ)^(-s))⁻¹‖ ≤ (p:ℝ)^2 := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have hb : ‖χ p * (p:ℂ)^(-s)‖ ≤ 3/4 := by
    rw [norm_mul,← Complex.ofReal_natCast p,Complex.norm_cpow_eq_rpow_re_of_pos hp0,neg_re]
    apply le_trans (mul_le_of_le_one_left (by positivity) (χ.norm_le_one _))
    apply le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ p)
      (neg_le_neg hs))
    rw [Real.rpow_neg hp0.le,← Real.sqrt_eq_rpow,← one_div,
      div_le_iff₀ (Real.sqrt_pos_of_pos hp0)]
    nlinarith [Real.sq_sqrt hp0.le,Real.sqrt_nonneg (p:ℝ)]
  have hl : 1/4 ≤ ‖1 - χ p * (p:ℂ)^(-s)‖ := by
    linarith [norm_sub_norm_le (1:ℂ) (χ p * (p:ℂ)^(-s)),norm_one (α:=ℂ)]
  have hpos := (by norm_num : (0:ℝ)<1/4).trans_le hl
  refine ⟨norm_pos_iff.mp hpos,?_⟩
  rw [norm_inv,← one_div,div_le_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (p:ℝ))]
set_option maxHeartbeats 1200000 in
theorem primitive_lift {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) [NeZero χ.conductor] (s : ℂ) {B : ℝ}
    (hs : 1/2 ≤ s.re) (hne : χ ≠ 1 ∨ s ≠ 1)
    (h : χ.primitiveCharacter.LFunction s ≠ 0 ∧ ‖(χ.primitiveCharacter.LFunction s)⁻¹‖ ≤ B) :
    χ.LFunction s ≠ 0 ∧ ‖(χ.LFunction s)⁻¹‖ ≤ B*(q:ℝ)^2 := by
  have hne' : χ.primitiveCharacter ≠ 1 ∨ s ≠ 1 := hne.imp_left (fun g he =>
    g (by simpa only [χ.changeLevel_primitiveCharacter] using
      (changeLevel_eq_one_iff χ.conductor_dvd_level).mpr he))
  have he := LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter hne'
  rw [χ.changeLevel_primitiveCharacter] at he
  rw [he]
  refine ⟨mul_ne_zero h.1 (prod_ne_zero_iff.mpr fun p hp =>
    (factor χ.primitiveCharacter s hs (Nat.prime_of_mem_primeFactors hp)).1),?_⟩
  rw [mul_inv, norm_mul, ← Finset.prod_inv_distrib, norm_prod]
  apply mul_le_mul h.2 _ (by positivity) ((norm_nonneg _).trans h.2)
  calc
    _ ≤ ∏ p ∈ q.primeFactors, (p:ℝ)^2 := Finset.prod_le_prod
      (fun _ _ => norm_nonneg _) (fun p hp =>
        (factor χ.primitiveCharacter s hs (Nat.prime_of_mem_primeFactors hp)).2)
    _ ≤ _ := by
      rw [Finset.prod_pow, ← Nat.cast_prod]
      gcongr
      exact Nat.le_of_dvd (NeZero.pos _) (Nat.prod_primeFactors_dvd _)
end Bounds

namespace Bounds
open Complex Filter
open scoped Topology
set_option maxHeartbeats 1300000 in
lemma variation (f : ℂ → ℂ) (D t : ℝ) (hD : 0 < D)
    (h : ∀ σ : ℝ, 1 - 1/D/4 ≤ σ → σ ≤ 1 + 1/D/4 →
      let z := (σ:ℂ)+I*t
      f z ≠ 0 ∧ DifferentiableAt ℂ f z ∧ ‖deriv f z / f z‖ ≤ D)
    (h0 : ‖(f ((1:ℂ)+((1/D/4:ℝ):ℂ)+I*t))⁻¹‖ ≤ 1+4*D)
    (σ : ℝ) (hs : 1 - 1/D/4 ≤ σ) (hs' : σ ≤ 1 + 1/D/4) :
    f (σ+I*t) ≠ 0 ∧ ‖(f (σ+I*t))⁻¹‖ ≤ 2*(1+4*D) := by
  let r := 1/D/4
  have hr : 0 < r := by unfold r; positivity
  let E := Set.Icc (1-r) (1+r)
  let z (x : ℝ) := (x:ℂ)+I*t
  let S := z '' E
  have hz : σ ∈ E := ⟨hs,hs'⟩
  have hs0 : z σ ∈ S := ⟨σ,hz,rfl⟩
  have hed : z (1+r) ∈ S := ⟨1+r,⟨by linarith,le_rfl⟩,rfl⟩
  have hc : IsCompact S := isCompact_Icc.image (by unfold z; fun_prop)
  have hv : Convex ℝ S := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ u v hu hw huv
    refine ⟨u*a+v*b,convex_Icc _ _ ha hb hu hw huv,?_⟩
    have huv' : (u:ℂ)+v=1 := by exact_mod_cast huv
    unfold z
    simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
    linear_combination -I*(t:ℂ)*huv'
  have hd : ∀ w ∈ S, DifferentiableAt ℂ f w := by
    rintro _ ⟨x,hx,rfl⟩
    exact (h x hx.1 hx.2).2.1
  obtain ⟨w,hw,hwmax⟩ := hc.exists_isMaxOn ⟨_,hs0⟩
    (show ContinuousOn (fun u => ‖f u‖) S from fun u hu =>
      (hd u hu).continuousAt.norm.continuousWithinAt)
  have hb : ∀ v ∈ S, ‖deriv f v‖ ≤ D * ‖f w‖ := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨hn,_,hg⟩ := h x hx.1 hx.2
    rw [norm_div] at hg
    exact ((div_le_iff₀ (norm_pos_iff.mpr hn)).mp hg).trans
      (mul_le_mul_of_nonneg_left (hwmax (show z x ∈ S from ⟨x,hx,rfl⟩)) hD.le)
  have he := Convex.norm_image_sub_le_of_norm_deriv_le hd hb hv hs0 hw
  have hdist : ‖w-z σ‖ ≤ 2*r := by
    obtain ⟨x,hx,rfl⟩ := hw
    unfold z
    rw [add_sub_add_right_eq_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hx.1,hz.2],by linarith [hx.2,hz.1]⟩
  have hmul : D * ‖f w‖ * (2*r) = ‖f w‖ / 2 := by unfold r; field_simp; ring
  have he' := he.trans (mul_le_mul_of_nonneg_left hdist
    (mul_nonneg hD.le (norm_nonneg _)))
  rw [hmul] at he'
  have hadd := norm_add_le (f w-f (z σ)) (f (z σ))
  rw [sub_add_cancel] at hadd
  have hend : ‖f (z (1+r))‖ ≤ ‖f w‖ := hwmax hed
  have hn := (h σ hs hs').1
  have hne := (h (1+r) (by change 1-r ≤ _; linarith) le_rfl).1
  have hinv : ‖(f (z (1+r)))⁻¹‖ ≤ 1+4*D := by simpa only [z,r,ofReal_add,ofReal_one] using h0
  refine ⟨hn,?_⟩
  change ‖(f (z σ))⁻¹‖ ≤ _
  rw [norm_inv, ← one_div,div_le_iff₀ (norm_pos_iff.mpr hn)]
  rw [norm_inv, ← one_div,div_le_iff₀ (norm_pos_iff.mpr hne)] at hinv
  nlinarith [mul_le_mul_of_nonneg_left (show ‖f (z (1+r))‖ ≤ 2*‖f (z σ)‖ by linarith)
    (by positivity : 0 ≤ 1+4*D)]
end Bounds

namespace Bounds
open Complex OAI.TwoPointCorrelations Filter
open scoped Topology
lemma slow (P : ℝ) (hP : 0 < P) :
    ∀ᶠ L : ℝ in atTop, P*(Real.log L)^2 ≤ L^(1/6:ℝ) := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/6)).bound
      (show 0 < 1/P by positivity), eventually_ge_atTop (1:ℝ)] with L h hL
  have hlog := Real.log_nonneg hL
  have hLp : 0 < L := by linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), Real.rpow_ofNat] at h
  rwa [one_div,← div_eq_inv_mul,le_div_iff₀ hP,mul_comm] at h
set_option maxHeartbeats 2000000 in
lemma scale {q : ℕ} [NeZero q] {A c C X L t : ℝ}
    (hA : 0 < A) (hc : 0 < c) (hC : 0 < C) (hX : 7 ≤ X)
    (hl : L = Real.log X) (hL : 1 ≤ L) (hll : 1 ≤ Real.log L)
    (hq : (q:ℝ) ≤ L^A) (ht : |t| ≤ 2*X) (ht' : Real.exp 1 ≤ |t|)
    (hg : (2*(C+4+1/c)*(A+3)^2)*(Real.log L)^2 ≤ L^(1/6:ℝ)) :
    let H := mrtVKLog (2*t)
    let W := mrtVKWeight q (2*t)
    let D := L^(5/6:ℝ)
    1/D/4 ≤ c*mrtVKRadius (2*t)/W ∧ 1/D/4 ≤ mrtVKRadius (2*t)/16 ∧
      C*W^2*H^(2/3:ℝ) ≤ D := by
  let H := mrtVKLog (2*t)
  let W := mrtVKWeight q (2*t)
  let D := L^(5/6:ℝ)
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < X := by linarith
  have hH : 1 ≤ H := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos _)
    rw [abs_mul]; norm_num; linarith [abs_nonneg t]
  have hHl : H ≤ 2*L := by
    rw [hl, two_mul,← Real.log_mul hx0.ne' hx0.ne']
    apply Real.log_le_log (by positivity)
    rw [abs_mul]; norm_num; nlinarith
  have hw : 1 ≤ W := mrt_VKWeight_ge_one hH
  have hw0 : 0 < W := by linarith
  have hw' : W ≤ (A+3)*Real.log L := by
    have hq0 : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
    have hqa := Real.log_le_log hq0 hq
    rw [Real.log_rpow hL0] at hqa
    have ha := Real.log_le_log (by linarith : 0 < H) hHl
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hL0.ne'] at ha
    change 1 + Real.log q + Real.log H ≤ _
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hp : H^(2/3:ℝ) ≤ 2*L^(2/3:ℝ) := by
    apply le_trans (Real.rpow_le_rpow (by linarith : 0 ≤ H) hHl (by norm_num : (0:ℝ) ≤ 2/3))
    rw [Real.mul_rpow (by norm_num) hL0.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num)
      (by norm_num)) (by positivity)
  have hH0 : 0 < H := by linarith
  have hd : 0 < D := by unfold D; positivity
  have hb : (C+4+1/c)*W^2*H^(2/3:ℝ) ≤ D := by
    calc
      _ ≤ (C+4+1/c)*((A+3)*Real.log L)^2*(2*L^(2/3:ℝ)) := by gcongr
      _ = (2*(C+4+1/c)*(A+3)^2*(Real.log L)^2)*L^(2/3:ℝ) := by ring
      _ ≤ L^(1/6:ℝ)*L^(2/3:ℝ) := by gcongr
      _ = D := by rw [← Real.rpow_add hL0]; norm_num [D]
  have hk : 4*H^(2/3:ℝ) ≤ D := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hb
    exact (show 4 ≤ C+4+1/c by linarith [one_div_pos.mpr hc]).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hw))
  have hkw : (1/c)*W*H^(2/3:ℝ) ≤ D := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hb
    exact mul_le_mul (by linarith) (by nlinarith) hw0.le (by positivity)
  change 1/D/4 ≤ c*H^(-(2/3:ℝ))/W ∧ 1/D/4 ≤ H^(-(2/3:ℝ))/16 ∧ C*W^2*H^(2/3:ℝ) ≤ D
  rw [Real.rpow_neg hH0.le]
  refine ⟨?_,?_,?_⟩
  · field_simp at hkw ⊢
    nlinarith
  · field_simp
    linarith
  · apply le_trans _ hb
    gcongr
    linarith [one_div_pos.mpr hc]
end Bounds
namespace Bounds
open Complex OAI.TwoPointCorrelations Filter
lemma high (h : MRTWeakHurwitzGrowthInput) (A : ℝ) (hA : 0 < A) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ Real.log X ^ A →
      ∀ t : ℝ, T ≤ |t| → |t| ≤ 2*X →
      let D := Real.log X ^ (5/6:ℝ)
      ∀ σ : ℝ, 1 - 1/D/4 ≤ σ → σ ≤ 1 + 1/D/4 →
      χ.LFunction (σ+I*t) ≠ 0 ∧ ‖(χ.LFunction (σ+I*t))⁻¹‖ ≤ 2*(1+4*D) := by
  obtain ⟨c,C,T,hc,hC,hT,hv⟩ := h.strip_logderiv
  refine ⟨max (Real.exp 1) T, (Real.one_le_exp_iff.mpr zero_le_one).trans (le_max_left _ _),?_⟩
  filter_upwards [eventually_ge_atTop (7:ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 1),
    Real.tendsto_log_atTop.eventually (slow (2*(C+4+1/c)*(A+3)^2) (by positivity))]
    with X hX hL hll hg
  intro q hq0 χ hq t ht htx D σ hs hs'
  have hL0 : 0 < Real.log X := by linarith
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨hu,hl,hb⟩ := scale hA hc hC hX rfl hL hll hq htx ((max_le_iff.mp ht).1) hg
  apply variation (χ.LFunction) D t hd _ _ σ hs hs'
  · intro y hy hy'
    have hm := hv q χ t y (max_le_iff.mp ht).2 ((sub_le_sub_left hu 1).trans hy)
      (hy'.trans (add_le_add_right hl 1))
    have hn : (y:ℂ)+I*t ≠ 1 := by
      intro he
      have he' := congrArg Complex.im he
      simp at he'
      linarith [(max_le_iff.mp ht).2, abs_eq_zero.mpr he']
    exact ⟨hm.1,χ.differentiableAt_LFunction _ (.inl hn),hm.2.trans hb⟩
  · let w := (1:ℂ)+((1/D/4:ℝ):ℂ)+I*t
    have he : w.re = 1+1/D/4 := by simp [w]
    apply (FarRight740.main q χ w (by rw [he]; exact lt_add_of_pos_right _ (by positivity))).2.trans
    rw [he,add_sub_cancel_left]
    apply le_of_eq
    field_simp
end Bounds

namespace Bounds
open Complex Filter DirichletCharacter ArcsMSCore
set_option maxHeartbeats 2700000 in
lemma compact (A T : ℝ) (hA : 0 < A) (hT : 1 ≤ T) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ L^A →
      ∀ t : ℝ, (χ ≠ 1 ∨ 3 ≤ |t|) → |t| ≤ T →
      let D := L ^ (5/6:ℝ)
      ∀ σ : ℝ, 1 - 1/D/4 ≤ σ → σ ≤ 1 + 1/D/4 →
      χ.LFunction (σ+I*t) ≠ 0 ∧ ‖(χ.LFunction (σ+I*t))⁻¹‖ ≤ B*L*(q:ℝ)^2 := by
  let ε := 1/(8*(A+1))
  have hε : 0 < ε := by unfold ε; positivity
  have hε1 : ε ≤ 1 := (div_le_one (by positivity : (0:ℝ)<8*(A+1))).mpr (by linarith)
  obtain ⟨d,K,hd,hK,hb⟩ := OAI.LargePrimeGaps.small_ball hε hε1
  obtain ⟨δ,hδ,_,C,hz⟩ := MuAnalytic749.wideBox T
  let B := max C K
  have hB : 0 < B := hK.trans_le (le_max_right _ _)
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (3*(T+2)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<5/6)).eventually (eventually_ge_atTop (1/δ)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<7/12)).eventually (eventually_ge_atTop (1/d))]
    with L hL hLT hLδ hLd
  intro q hq0 χ hq t hχ ht D σ hs hs'
  have hD : 1 ≤ D := Real.one_le_rpow hL (by norm_num)
  have hd0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hr : 1/D/4 ≤ 1/4 := by gcongr; exact one_div_le_one_div_of_le zero_lt_one hD |>.trans (by norm_num)
  have hrδ : 1/D/4 ≤ δ := by
    have hg : 1/δ ≤ D := hLδ
    have : 1/D ≤ δ := (div_le_iff₀ hd0).mpr (by
      rw [mul_comm]; exact (div_le_iff₀ hδ).mp hg)
    linarith
  let s : ℂ := σ+I*t
  have hre : s.re = σ := by simp [s]
  have him : s.im = t := by simp [s]
  have hor : χ ≠ 1 ∨ s ≠ 1 := hχ.imp_right fun h he => by
    have : t = 0 := by rw [← him,he]; simp
    norm_num [this] at h
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  apply primitive_lift χ s (by linarith) hor
  have hprim := χ.primitiveCharacter_isPrimitive
  by_cases he : χ.primitiveCharacter = 1
  · have he' : χ = 1 := by
      simpa only [χ.changeLevel_primitiveCharacter] using
        (changeLevel_eq_one_iff χ.conductor_dvd_level).mpr he
    have hneq := hor.resolve_left (not_not.mpr he')
    have hcon : χ.conductor = 1 := by rw [he',conductor_one]
    have hval : χ.primitiveCharacter.LFunction s = riemannZeta s := by
      rw [he]
      have haux (n : ℕ) [NeZero n] (hn : n = 1) :
          (1:DirichletCharacter ℂ n).LFunction s = riemannZeta s := by
        subst n
        simp
      exact haux _ hcon
    rw [hval]
    obtain ⟨hn,hb'⟩ := hz s (by linarith) (by linarith) (by rwa [him])
    rw [invZ, Function.update_of_ne hneq] at hb'
    exact ⟨hn hneq,hb'.trans ((le_max_left _ _).trans (le_mul_of_one_le_right hB.le hL))⟩
  · let X := ((χ.conductor:ℝ)+2)*(|t|+2)
    let P := X^ε
    have hx : 0 < X := by unfold X; positivity
    have hp : 0 < P := by unfold P; positivity
    have hx' : X ≤ L^(A+1) := by
      have hc : (χ.conductor:ℝ) ≤ (q:ℝ) :=
        by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
      have hla := Real.one_le_rpow hL hA.le
      rw [Real.rpow_add hL0,Real.rpow_one]
      calc
        X ≤ (3*L^A)*(T+2) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        _ = L^A*(3*(T+2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hLT (by positivity)
    have hp' : P ≤ L^(1/8:ℝ) := by
      apply le_trans (Real.rpow_le_rpow hx.le hx' hε.le)
      rw [← Real.rpow_mul hL0.le,show (A+1)*ε = 1/8 by unfold ε; field_simp]
    have hrp : 1/D/4 ≤ d/P^2 := by
      have hsq : P^2 ≤ L^(1/4:ℝ) := by
        apply le_trans (pow_le_pow_left₀ hp.le hp' 2)
        rw [← Real.rpow_natCast,← Real.rpow_mul hL0.le]
        norm_num
      have hd' : 1 ≤ L^(7/12:ℝ)*d := (div_le_iff₀ hd).mp hLd
      have heq : L^(1/4:ℝ)*L^(7/12:ℝ) = D := by
        rw [← Real.rpow_add hL0]; norm_num [D]
      have hprod := mul_le_mul_of_nonneg_left hd' (Real.rpow_nonneg hL0.le (1/4:ℝ))
      rw [← mul_assoc,heq,mul_one] at hprod
      field_simp
      nlinarith
    have hw : s ∈ Metric.closedBall ((1:ℂ)+I*t) (d/P^2) := by
      rw [Metric.mem_closedBall,dist_eq_norm]
      dsimp [s]
      rw [add_sub_add_right_eq_sub, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    obtain ⟨hn,hb'⟩ := hb χ.conductor χ.primitiveCharacter hprim he t s hw
    exact ⟨hn,hb'.trans (mul_le_mul (le_max_right _ _)
      (hp'.trans (Real.rpow_le_self_of_one_le hL (by norm_num))) hp.le hB.le)⟩
end Bounds

namespace Bounds
open Filter Complex OAI.TwoPointCorrelations ArcsMSCore
set_option maxHeartbeats 1400000 in
theorem inverse (h : MRTWeakHurwitzGrowthInput) : BCC.Growth.InverseBound := by
  intro A hA
  obtain ⟨T,hT,hhigh⟩ := high h A hA
  obtain ⟨B,hB,hlow⟩ := compact A T hA hT
  have he : ∀ᶠ X : ℝ in atTop,
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ Real.log X ^ A →
      ∀ σ t : ℝ, sig1 q X ≤ σ → (χ ≠ 1 ∨ 3 ≤ |t|) → |t| ≤ 2*X →
      χ.LFunction (σ+t*I) ≠ 0 ∧ ‖(χ.LFunction (σ+t*I))⁻¹‖ ≤
        (B+10)*Real.log X ^ (3*A+5) := by
    filter_upwards [hhigh,Real.tendsto_log_atTop.eventually hlow,
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with X hv hb hL
    intro q hq0 χ hq σ t hs hχ ht
    let L := Real.log X
    let D := L^(5/6:ℝ)
    have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
    have hd : 0 < D := by unfold D; positivity
    have hmax : 2*(1+4*D) ≤ (B+10)*L^(3*A+5) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (show L ≤ L^(3*A+5) by exact Real.self_le_rpow_of_one_le hL (by linarith))
        (by positivity : 0 ≤ B+10))
      have hdL : D ≤ L := Real.rpow_le_self_of_one_le hL (by norm_num)
      nlinarith
    rw [mul_comm (t:ℂ) I]
    rcases le_or_gt σ (1+1/D/4) with hy|hy
    · rcases le_total T |t| with hm|hm
      · exact (hv q χ hq t hm ht σ hs hy).imp_right (fun g => g.trans hmax)
      · refine (hb q χ hq t hχ hm σ hs hy).imp_right (fun g => g.trans ?_)
        calc
          _ ≤ B*L*(L^A)^2 := by gcongr
          _ = B*L^(1+A*2) := by
            rw [Real.rpow_add hL0,Real.rpow_one,Real.rpow_mul hL0.le,Real.rpow_ofNat,mul_assoc]
          _ ≤ _ := mul_le_mul (by linarith)
            (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) (by positivity) (by positivity)
    · let s := (σ:ℂ)+I*t
      have hr : s.re = σ := by simp [s]
      have hr' : 1 < σ := by linarith [show 0 < 1/D/4 by positivity]
      obtain ⟨hn,hb'⟩ := FarRight740.main q χ s (by rwa [hr])
      refine ⟨hn,hb'.trans (le_trans ?_ hmax)⟩
      rw [hr]
      have he : 1/(σ-1) ≤ 4*D := by
        apply le_trans (one_div_le_one_div_of_le (by positivity : 0 < 1/D/4)
          (show 1/D/4 ≤ σ-1 by linarith))
        exact le_of_eq (by field_simp)
      linarith
  obtain ⟨X0,hX⟩ := eventually_atTop.mp he
  exact ⟨B+10,X0,by positivity,hX⟩
end Bounds


theorem OMA.solution : OMA.R_arxiv_2401_00270_R3_H4_R1.H2 := by
  intro h
  have inv := Bounds.inverse h
  exact ⟨BCC.Mobius.mstt inv,BCC.Mobius.mu inv⟩
