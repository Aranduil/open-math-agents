import OMAReductions.R_wp_skolem_problem_R2
import Mathlib

/-!
通过合流 Vandermonde 矩阵给多项式系数统一清分母。
再将非平凡关系除以一项，对剩余的项应用单位方程估计，按项数下降。
最后用判别式和非挠元高度的界，归约到显式的有效子空间定理。
H1 对应 https://github.com/lsernau/abc-lean/blob/main/src/Theorems/Subspace.lean 的 Theorems.schmidt_subspace_effective。
Copyright 2026 Anthropic, PBC. Apache-2.0.
-/
open Polynomial IntermediateField Module NumberField Height
namespace OMA.R_wp_skolem_problem_R2_H1_R1

def H1 : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {d n R : ℕ},
    finrank ℚ K = d → ∀ (F : Finset (Fin n → K)), F.card = R → ∀ {η : ℝ},
    (∀ a ∈ F, logHeight (Fin.cons 1 a : Fin (n+1) → K) / d ≤ η) →
    ∀ (S : Finset (FinitePlace K))
      (L : InfinitePlace K → Fin n → Fin n → K) (M : FinitePlace K → Fin n → Fin n → K),
    (∀ w i, L w i ∈ F) → (∀ v ∈ S, ∀ i, M v i ∈ F) →
    (∀ w, LinearIndependent K (L w)) → (∀ v ∈ S, LinearIndependent K (M v)) →
    ∀ (t : ℕ) {x : Fin n → K}, x ≠ 0 → ∀ {H : ℝ}, mulHeight x ≤ H →
    (∏ w : InfinitePlace K, ∏ i, (w (L w i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
      ∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ x) / ⨆ j, v (x j) ≤ H ^ (-(n + 1 / (t+1)) : ℝ) →
    2 ^ ((16*(n+R+1))^(3*n+37)*(t+1)^4*(Nat.log 2 ((d+1)*(t+1))+1)^3) *
      (1+η+Real.log |(discr K : ℝ)|+(∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal))/d)
      ≤ Real.log H / d →
    ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ logHeight y / d ≤ 4^n*(n+1)^2*(1+η)

def H2 : Prop :=
  (∀ (N m s : ℕ) (b a : Fin s → ℂ), s ≤ N → 2 ^ (2 ^ (2 ^ (2 ^ (N + 119)))) ≤ m →
    (∀ i, b i ≠ 0) → (∀ i j, IsOfFinOrder (b i / b j) → i = j) →
    (∀ i, IsIntegral ℤ (b i) ∧ finrank ℚ ℚ⟮b i⟯ ≤ N) →
    (∀ i, a i ∈ Algebra.adjoin ℤ (Set.range b)) →
    (∀ (φ : ℂ →+* ℂ) i, ‖φ (b i)‖ ≤ m ∧
      ‖φ (a i)‖ ≤ N * (N.factorial * ((m : ℝ) ^ N * m ^ N) ^ N * m ^ N)) →
    ∑ i, a i * b i ^ m = 0 → ∀ i, a i = 0) →
  ∀ (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (N H r m s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
    let L := (2 * N ^ 4).factorial
    E.IsSolution u → E.charPoly.coeff 0 ≠ 0 → (∀ i, |E.coeffs i| ≤ H) →
    (∀ i < E.order, |u i| ≤ H) → E.order ≤ N → r < L →
    Function.Injective β → (∀ i, β i ≠ 0) → (∀ i, Q i ≠ 0) →
    (∀ j : ℕ, (u (L * j + r) : ℂ) = ∑ i, (Q i).eval (j : ℂ) * β i ^ j) →
    (∀ i j, IsOfFinOrder (β i / β j) → i = j) →
    2 ^ (2 ^ (2 ^ (2 ^ (N + 119)))) * (H + 1) ^ (2 * N * L) ≤ m →
    u (L * m + r) = 0 → ∀ i, (Q i).IsRoot (m : ℂ)

def H3 : Prop :=
  (∀ (N m : ℕ), 1 ≤ N → 2 ^ (2 ^ (2 ^ (2 ^ (N + 119)))) ≤ m →
    ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ N ^ N →
    (∃ T : Set K, adjoin ℚ T = ⊤ ∧ ∀ t ∈ T, IsIntegral ℤ t ∧ ∀ φ : K →+* ℂ, ‖φ t‖ ≤ m) →
    let C : ℝ := ↑(2 ^ (2 ^ (2 ^ (N + 20))) : ℕ)
    let B : ℝ := N * (N.factorial * ((m : ℝ) ^ N * m ^ N) ^ N * m ^ N)
    ∀ (ι : Type) [Fintype ι], Fintype.card ι < N → ∀ (b c : ι → K),
    (∀ i, b i ≠ 0) → (∀ i, ¬IsOfFinOrder (b i)) → (∀ i, c i ≠ 0) →
    let h := Height.logHeight (fun o : Option ι => o.elim 1 c)
    1 + h ≤ C ^ N * (1 + finrank ℚ K * Real.log B) →
    ∑ i, c i * b i ^ m = -1 →
    ∃ z : ι → K, z ≠ 0 ∧ ∑ i, z i * b i ^ m = 0 ∧ 1 + Height.logHeight z ≤ C * (1 + h)) →
  ∀ (N m s : ℕ) (b a : Fin s → ℂ), s ≤ N → 2 ^ (2 ^ (2 ^ (2 ^ (N + 119)))) ≤ m →
    (∀ i, b i ≠ 0) → (∀ i j, IsOfFinOrder (b i / b j) → i = j) →
    (∀ i, IsIntegral ℤ (b i) ∧ finrank ℚ ℚ⟮b i⟯ ≤ N) →
    (∀ i, a i ∈ Algebra.adjoin ℤ (Set.range b)) →
    (∀ (φ : ℂ →+* ℂ) i, ‖φ (b i)‖ ≤ m ∧
      ‖φ (a i)‖ ≤ N * (N.factorial * ((m : ℝ) ^ N * m ^ N) ^ N * m ^ N)) →
    ∑ i, a i * b i ^ m = 0 → ∀ i, a i = 0

def H4 : Prop :=
  (∀ {K : Type} [Field K] [NumberField K] {d n R : ℕ},
    finrank ℚ K = d → ∀ (F : Finset (Fin n → K)), F.card = R → ∀ {η : ℝ},
    (∀ a ∈ F, logHeight (Fin.cons 1 a : Fin (n+1) → K) / d ≤ η) →
    ∀ (S : Finset (FinitePlace K))
      (L : InfinitePlace K → Fin n → Fin n → K) (M : FinitePlace K → Fin n → Fin n → K),
    (∀ w i, L w i ∈ F) → (∀ v ∈ S, ∀ i, M v i ∈ F) →
    (∀ w, LinearIndependent K (L w)) → (∀ v ∈ S, LinearIndependent K (M v)) →
    ∀ (t : ℕ) {x : Fin n → K}, x ≠ 0 → ∀ {H : ℝ}, mulHeight x ≤ H →
    (∏ w : InfinitePlace K, ∏ i, (w (L w i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
      ∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ x) / ⨆ j, v (x j) ≤ H ^ (-(n + 1 / (t+1)) : ℝ) →
    2 ^ ((16*(n+R+1))^(3*n+37)*(t+1)^4*(Nat.log 2 ((d+1)*(t+1))+1)^3) *
      (1+η+Real.log |(discr K : ℝ)|+(∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal))/d)
      ≤ Real.log H / d →
    ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ logHeight y / d ≤ 4^n*(n+1)^2*(1+η)) →
  ∀ (N m : ℕ), 1 ≤ N → 2 ^ (2 ^ (2 ^ (2 ^ (N + 119)))) ≤ m →
    ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ N ^ N →
    (∃ T : Set K, adjoin ℚ T = ⊤ ∧ ∀ t ∈ T, IsIntegral ℤ t ∧ ∀ φ : K →+* ℂ, ‖φ t‖ ≤ m) →
    let C : ℝ := ↑(2 ^ (2 ^ (2 ^ (N + 20))) : ℕ)
    let B : ℝ := N * (N.factorial * ((m : ℝ) ^ N * m ^ N) ^ N * m ^ N)
    ∀ (ι : Type) [Fintype ι], Fintype.card ι < N → ∀ (b c : ι → K),
    (∀ i, b i ≠ 0) → (∀ i, ¬IsOfFinOrder (b i)) → (∀ i, c i ≠ 0) →
    let h := Height.logHeight (fun o : Option ι => o.elim 1 c)
    1 + h ≤ C ^ N * (1 + finrank ℚ K * Real.log B) →
    ∑ i, c i * b i ^ m = -1 →
    ∃ z : ι → K, z ≠ 0 ∧ ∑ i, z i * b i ^ m = 0 ∧ 1 + Height.logHeight z ≤ C * (1 + h)

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_skolem_problem_R2.H1 :=
  fun schmidt transfer descent bounds => transfer (descent (bounds schmidt))

end OMA.R_wp_skolem_problem_R2_H1_R1
