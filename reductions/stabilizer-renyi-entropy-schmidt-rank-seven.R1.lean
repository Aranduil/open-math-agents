import OMAStatements.S_stabilizer_renyi_entropy_schmidt_rank_seven
import Mathlib

namespace OMA.R_stabilizer_renyi_entropy_schmidt_rank_seven_R1

open OMA.S_stabilizer_renyi_entropy_schmidt_rank_seven
open scoped ComplexConjugate

/-- 对 Schmidt 展开作四阶矩配对。此步不要求局部矩阵酉，也不要求谱归一化。 -/
def H1 : Prop :=
  ∀ (a b : ℕ) (μ : Fin 7 → ℝ), (∀ i, 0 < μ i) →
    ∀ (U : Matrix (Fin a → Bool) (Fin a → Bool) ℂ)
      (V : Matrix (Fin b → Bool) (Fin b → Bool) ℂ),
    2 * stabilizerPurity (applyLocalUnitary U V (psiCB a b μ)) ≤
      stabilizerPurity (applyLocalUnitary U (fun x y => conj (U x y)) (psiCB a a μ)) +
      stabilizerPurity (applyLocalUnitary V (fun x y => conj (V x y)) (psiCB b b μ))

/-- 计算基参考值等于谱不变量加上七个异或为零的四元组的贡献。 -/
def H2 : Prop :=
  ∀ (a b : ℕ), 3 ≤ a → 3 ≤ b → ∀ μ : Fin 7 → ℝ,
    stabilizerPurity (psiCB a b μ) =
    7 * ((μ 0) ^ 4 + (μ 1) ^ 4 + (μ 2) ^ 4 + (μ 3) ^ 4 + (μ 4) ^ 4 + (μ 5) ^ 4 + (μ 6) ^ 4) ^ 2 -
    6 * ((μ 0) ^ 8 + (μ 1) ^ 8 + (μ 2) ^ 8 + (μ 3) ^ 8 + (μ 4) ^ 8 + (μ 5) ^ 8 + (μ 6) ^ 8) +
    168 * ((μ 0) ^ 2 * (μ 1) ^ 2 * (μ 2) ^ 2 * (μ 3) ^ 2 +
    (μ 0) ^ 2 * (μ 1) ^ 2 * (μ 4) ^ 2 * (μ 5) ^ 2 +
    (μ 0) ^ 2 * (μ 2) ^ 2 * (μ 4) ^ 2 * (μ 6) ^ 2 +
    (μ 0) ^ 2 * (μ 3) ^ 2 * (μ 5) ^ 2 * (μ 6) ^ 2 +
    (μ 1) ^ 2 * (μ 2) ^ 2 * (μ 5) ^ 2 * (μ 6) ^ 2 +
    (μ 1) ^ 2 * (μ 3) ^ 2 * (μ 4) ^ 2 * (μ 6) ^ 2 +
    (μ 2) ^ 2 * (μ 3) ^ 2 * (μ 4) ^ 2 * (μ 5) ^ 2)

/-- 对单个寄存器，求酉阵与其共轭配对后的纯度上界。 -/
def H3 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ μ : Fin 7 → ℝ, (∀ i, 0 < μ i) →
    (∀ i j, i ≤ j → μ j ≤ μ i) → (∑ i, μ i ^ 2 = 1) →
    ∀ U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ, IsUnitary U →
    stabilizerPurity (applyLocalUnitary U (fun x y => conj (U x y)) (psiCB n n μ)) ≤
    7 * ((μ 0) ^ 4 + (μ 1) ^ 4 + (μ 2) ^ 4 + (μ 3) ^ 4 + (μ 4) ^ 4 + (μ 5) ^ 4 + (μ 6) ^ 4) ^ 2 -
    6 * ((μ 0) ^ 8 + (μ 1) ^ 8 + (μ 2) ^ 8 + (μ 3) ^ 8 + (μ 4) ^ 8 + (μ 5) ^ 8 + (μ 6) ^ 8) +
    168 * ((μ 0) ^ 2 * (μ 1) ^ 2 * (μ 2) ^ 2 * (μ 3) ^ 2 +
    (μ 0) ^ 2 * (μ 1) ^ 2 * (μ 4) ^ 2 * (μ 5) ^ 2 +
    (μ 0) ^ 2 * (μ 2) ^ 2 * (μ 4) ^ 2 * (μ 6) ^ 2 +
    (μ 0) ^ 2 * (μ 3) ^ 2 * (μ 5) ^ 2 * (μ 6) ^ 2 +
    (μ 1) ^ 2 * (μ 2) ^ 2 * (μ 5) ^ 2 * (μ 6) ^ 2 +
    (μ 1) ^ 2 * (μ 3) ^ 2 * (μ 4) ^ 2 * (μ 6) ^ 2 +
    (μ 2) ^ 2 * (μ 3) ^ 2 * (μ 4) ^ 2 * (μ 5) ^ 2)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_stabilizer_renyi_entropy_schmidt_rank_seven.main := by
  intro hpair hcb hbound a b ha hb μ hμ hs hn U V hU hV
  have hu := (hbound a ha μ hμ hs hn U hU).trans_eq (hcb a b ha hb μ).symm
  have hv := (hbound b hb μ hμ hs hn V hV).trans_eq (hcb a b ha hb μ).symm
  have h := (hpair a b μ hμ U V).trans (add_le_add hu hv)
  rw [← two_mul] at h
  exact le_of_mul_le_mul_left h (by norm_num)

end OMA.R_stabilizer_renyi_entropy_schmidt_rank_seven_R1
