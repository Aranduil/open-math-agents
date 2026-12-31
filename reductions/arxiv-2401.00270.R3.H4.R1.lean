import OMAReductions.R_arxiv_2401_00270_R3
import Mathlib

/- 
改编自 Félix Doublet 发起的 bcc-primes（OpenAI Codex，GPT-6），版本 e5375e40。
包含 Scott D. Hughes 的 chowla-shifted-primes-lean v1.0.0 的改编。
Copyright 2026 Scott D. Hughes. Apache License 2.0.
https://github.com/FelixDou/bcc-primes
合并数学依赖，裁剪无关结论，适配 Lean 4.33.1。
-/
namespace OMA.R_arxiv_2401_00270_R3_H4_R1
open Finset HurwitzZeta
private noncomputable def mrtVKLog (t : ℝ) : ℝ := Real.log (|t| + 3)
private noncomputable def mrtVKRadius (t : ℝ) : ℝ := (mrtVKLog t) ^ (-(2 / 3 : ℝ))
private noncomputable def mrtHurwitzFirstTerm (a : ℝ) (s : ℂ) : ℂ :=
  if a = 0 then 0 else (a : ℂ) ^ (-s)
private def MRTWeakHurwitzGrowthInput : Prop :=
  ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ t : ℝ, T ≤ |t| →
    ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ s : ℂ,
      1 - mrtVKRadius t ≤ s.re → s.re ≤ 1 + 5 * mrtVKRadius t →
      |s.im - t| ≤ 3 * mrtVKRadius t →
        ‖hurwitzZeta (a : UnitAddCircle) s - mrtHurwitzFirstTerm a s‖ ≤ (mrtVKLog t) ^ C
private def ZAt (δ C0 c C x0 : ℝ) : Prop :=
  ∀ x : ℝ, x0 ≤ x → ∀ N u a b : ℝ, x ^ δ ≤ N → 1 ≤ |u| → |u| ≤ x ^ C0 → N ≤ a → b ≤ 2 * N →
    ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, (n : ℂ) ^ ((u : ℂ) * Complex.I)‖ ≤ C * (N / |u| + N ^ (1 - c))
private def ZBody : Prop :=
  ∀ δ C0 : ℝ, 0 < δ → 0 < C0 → ∃ c C x0 : ℝ, 0 < c ∧ ZAt δ C0 c C x0
open Complex in
private def MsttBody : Prop :=
  ∀ α A : ℝ, 0 < α → α ≤ 1 → 0 < A → ∃ K X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ A →
    ∀ t : ℝ, |t| ≤ X → ∀ a b : ℝ, X ^ α ≤ a → b ≤ 2 * X ^ α →
      ‖∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊,
          ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l / (l : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
        K * X ^ (α / 2) * Real.log X ^ (-A)
private def MuPNT : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ C * x * Real.log x ^ (-A)

/-- 对数相位的指数和估计和 Hurwitz ζ 函数在窄带内的增长界。 -/
def H1 : Prop := ZBody ∧ MRTWeakHurwitzGrowthInput
/-- 用窄带估计和 Siegel 界处理 Möbius 和。 -/
def H2 : Prop := MRTWeakHurwitzGrowthInput → MsttBody ∧ MuPNT
theorem main : H1 → H2 → OMA.R_arxiv_2401_00270_R3.H4 := fun h g => ⟨h.1,g h.2⟩
end OMA.R_arxiv_2401_00270_R3_H4_R1
