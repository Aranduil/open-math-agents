import OMAStatements.S_wp_skolem_problem
import Mathlib

/-!
将非退化幂和的零点估计、递推数列的有限搜索界、原始递归性分开。
L 使特征根间的有限阶比值在各个同余类中消失。
-/
open Polynomial OMA.S_wp_skolem_problem
namespace OMA.R_wp_skolem_problem_R2

def H1 : Prop :=
  ∀ (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (N H r m s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
    let L := (2 * N ^ 4).factorial
    E.IsSolution u → E.charPoly.coeff 0 ≠ 0 → (∀ i, |E.coeffs i| ≤ H) →
    (∀ i < E.order, |u i| ≤ H) → E.order ≤ N → r < L →
    Function.Injective β → (∀ i, β i ≠ 0) → (∀ i, Q i ≠ 0) →
    (∀ j : ℕ, (u (L * j + r) : ℂ) = ∑ i, (Q i).eval (j : ℂ) * β i ^ j) →
    (∀ i j, IsOfFinOrder (β i / β j) → i = j) →
    2 ^ (2 ^ (2 ^ (2 ^ (N + 119)))) * (H + 1) ^ (2 * N * L) ≤ m →
    u (L * m + r) = 0 → ∀ i, (Q i).IsRoot (m : ℂ)

def H2 : Prop :=
  (∀ (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (N H r m s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
    let L := (2 * N ^ 4).factorial
    E.IsSolution u → E.charPoly.coeff 0 ≠ 0 → (∀ i, |E.coeffs i| ≤ H) →
    (∀ i < E.order, |u i| ≤ H) → E.order ≤ N → r < L →
    Function.Injective β → (∀ i, β i ≠ 0) → (∀ i, Q i ≠ 0) →
    (∀ j : ℕ, (u (L * j + r) : ℂ) = ∑ i, (Q i).eval (j : ℂ) * β i ^ j) →
    (∀ i j, IsOfFinOrder (β i / β j) → i = j) →
    2 ^ (2 ^ (2 ^ (2 ^ (N + 119)))) * (H + 1) ^ (2 * N * L) ≤ m →
    u (L * m + r) = 0 → ∀ i, (Q i).IsRoot (m : ℂ)) →
  ∀ p : List ℤ × List ℤ, (∃ n : ℕ, seqOf p n = 0) →
    let k := p.1.length
    let H := ((p.1 ++ p.2).map Int.natAbs).sum
    let L := (2 * k ^ 4).factorial
    let B := (H + 1) ^ (2 * k * L)
    let C := 2 ^ (2 ^ (2 ^ (2 ^ (k + 119)))) * B + k.factorial * B + (2 * k + 1)
    ∃ n ≤ L * C + k, seqOf p n = 0

def H3 : Prop :=
  PrimrecPred fun p : List ℤ × List ℤ =>
    let k := p.1.length
    let H := ((p.1 ++ p.2).map Int.natAbs).sum
    let L := (2 * k ^ 4).factorial
    let B := (H + 1) ^ (2 * k * L)
    let C := 2 ^ (2 ^ (2 ^ (2 ^ (k + 119)))) * B + k.factorial * B + (2 * k + 1)
    ∃ n ≤ L * C + k, seqOf p n = 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_skolem_problem.main := by
  intro roots cutoff search
  apply PrimrecPred.computablePred
  exact PrimrecPred.of_eq search fun p => ⟨fun ⟨n, _, hn⟩ => ⟨n, hn⟩, cutoff roots p⟩

end OMA.R_wp_skolem_problem_R2
