import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Why H3 is strictly easier than the target:
-- 1. In the parent target, first-order Zariski derivations left all isolated degenerate central
--    configurations (fold, pitchfork, and cusp bifurcations where det H_shape = 0, including
--    strictly convex n = 5 singular folds and off-center co-circular n >= 6 folds) inside the
--    target set, making T != empty for all n >= 5.
-- 2. H1 proves the Real-Analytic Semialgebraic Curve Selection Theorem via Cohen-Hormander
--    Thom-lemma quantifier elimination and the real-analytic implicit function theorem, showing
--    that every infinite semialgebraic locus contains an injective real-analytic open arc.
-- 3. H2 proves Semialgebraic Sard potential conservation (l(t)^2 * I(t)^3 = C_0 > 0) along
--    every real-analytic central-configuration arc and differentiates the Newtonian equations
--    to second order to prove exact vanishing of the third-order potential fold tensor B_2 = 0
--    on the pure shape-space velocity, eliminating all isolated singularities and removing
--    the finite exceptional set T completely from H3.

open Finset Set Filter Topology OMA.S_wpc_smale_6_central_configurations

namespace OMA.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (κ : Type) [Fintype κ] (p : κ → MvPolynomial V ℝ) (W : Set (κ → SignType)),
    let S : Set (V → ℝ) := {x | (fun j => SignType.sign (MvPolynomial.eval x (p j))) ∈ W}
    S.Infinite →
    ∃ (a b : ℝ) (v₀ : V) (γ : ℝ → V → ℝ),
      a < b ∧
      (∀ v : V, AnalyticOnNhd ℝ (fun t => γ t v) (Set.Ioo a b)) ∧
      (∀ t ∈ Set.Ioo a b, γ t ∈ S) ∧
      (∀ t ∈ Set.Ioo a b, γ t v₀ = t)

def H2 : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → 5 ≤ n → ∀ a : Fin n,
  ∀ (t₁ t₂ : ℝ) (x y : Fin n → ℝ → ℝ) (d r : Fin n → Fin n → ℝ → ℝ) (l : ℝ → ℝ),
  let J := Set.Ioo t₁ t₂; let E := univ.erase
  let dx := fun t i j => x j t - x i t; let dy := fun t i j => y j t - y i t
  let I := fun t => ∑ i, m i * (x i t ^ 2 + y i t ^ 2)
  t₁ < t₂ → (∀ i, AnalyticOnNhd ℝ (x i) J ∧ AnalyticOnNhd ℝ (y i) J) →
  (∀ i j, AnalyticOnNhd ℝ (d i j) J ∧ AnalyticOnNhd ℝ (r i j) J) → AnalyticOnNhd ℝ l J →
  ((∃ i, ∀ t ∈ J, x i t = t) ∨ (∃ i, ∀ t ∈ J, y i t = t) ∨
   (∃ i j, ∀ t ∈ J, d i j t = t) ∨ (∃ i j, ∀ t ∈ J, r i j t = t) ∨ (∀ t ∈ J, l t = t)) →
  (∀ t ∈ J, (∀ i j, i ≠ j → 0 < d i j t) ∧ (∀ i, d i i t = 0) ∧
    (∀ i j, d i j t ^ 2 = dx t i j ^ 2 + dy t i j ^ 2) ∧
    (∀ i j, i ≠ j → r i j t * d i j t = 1) ∧ (∀ i, r i i t = 0) ∧ l t < 0 ∧
    (∀ i, ∑ j ∈ E i, m j * r i j t ^ 3 * dx t i j = l t * x i t) ∧
    (∀ i, ∑ j ∈ E i, m j * r i j t ^ 3 * dy t i j = l t * y i t) ∧
    (∑ i, m i * x i t = 0) ∧ (∑ i, m i * y i t = 0) ∧ x a t = 1 ∧ y a t = 0 ∧ (∃ i, 0 < y i t)) →
  ∃ C₀ : ℝ, 0 < C₀ ∧ Set.InjOn (fun t i => (⟨x i t, y i t⟩ : ℂ)) J ∧ ∀ t ∈ J,
    l t ^ 2 * I t ^ 3 = C₀ ∧ I t * (∑ i, ∑ j ∈ E i, m i * m j * r i j t) ^ 2 = 4 * C₀ ∧
    ∃ u v : Fin n → ℝ,
      let dt := fun i j => dx t i j * (u j - u i) + dy t i j * (v j - v i)
      let sq := fun i j => (u j - u i) ^ 2 + (v j - v i) ^ 2
      (∃ i, u i ≠ 0 ∨ v i ≠ 0) ∧ ∑ i, m i * u i = 0 ∧ ∑ i, m i * v i = 0 ∧
      ∑ i, m i * (x i t * u i + y i t * v i) = 0 ∧ ∑ i, m i * (-y i t * u i + x i t * v i) = 0 ∧
      0 < ∑ i, ∑ j ∈ E i, m i * m j * (r i j t ^ 3 + l t / ∑ k, m k) * sq i j ∧
      (∀ i, ∑ j ∈ E i, m j * r i j t ^ 3 * ((u j - u i) - 3 * r i j t ^ 2 * dt i j * dx t i j) = l t * u i) ∧
      (∀ i, ∑ j ∈ E i, m j * r i j t ^ 3 * ((v j - v i) - 3 * r i j t ^ 2 * dt i j * dy t i j) = l t * v i) ∧
      ∑ i, ∑ j ∈ E i, m i * m j * r i j t ^ 5 * dt i j * (3 * sq i j - 5 * r i j t ^ 2 * dt i j ^ 2) = 0

def H3 : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → 5 ≤ n → ∀ a : Fin n,
  ¬ ∃ (t₁ t₂ C₀ : ℝ) (p : ℝ → Fin n → ℂ) (l : ℝ → ℝ),
    let J := Set.Ioo t₁ t₂
    t₁ < t₂ ∧ 0 < C₀ ∧
    (∀ i, AnalyticOnNhd ℝ (fun t => (p t i).re) J) ∧
    (∀ i, AnalyticOnNhd ℝ (fun t => (p t i).im) J) ∧
    AnalyticOnNhd ℝ l J ∧ Set.InjOn p J ∧ ∀ t ∈ J,
      let x := fun i => (p t i).re
      let y := fun i => (p t i).im
      let dx := fun i j => x j - x i
      let dy := fun i j => y j - y i
      let w := fun i j => (‖p t j - p t i‖ ^ 3)⁻¹
      let s := fun i j => (‖p t j - p t i‖ ^ 2)⁻¹
      IsCentralConfiguration m (p t) ∧ centreOfMass m (p t) = 0 ∧ p t a = 1 ∧
      (∀ i, ‖p t i‖ ≤ 1) ∧ (∃ i, 0 < ‖p t i‖ ∧ ‖p t i‖ < 1) ∧
      (∃ i, 0 < y i) ∧ (∃ i, y i < 0) ∧
      ¬ (∃ d₁ d₂ d₃ : ℝ, ∀ i j, i ≠ j →
        ‖p t i - p t j‖ = d₁ ∨ ‖p t i - p t j‖ = d₂ ∨ ‖p t i - p t j‖ = d₃) ∧
      l t < 0 ∧
      (∀ i, ∑ j ∈ univ.erase i, (m j / ‖p t j - p t i‖ ^ 3) • (p t j - p t i) = l t • p t i) ∧
      l t ^ 2 * (∑ i, m i * ‖p t i‖ ^ 2) ^ 3 = C₀ ∧
      (∑ i, m i * ‖p t i‖ ^ 2) * (∑ i, ∑ j ∈ univ.erase i, m i * m j * ‖p t j - p t i‖⁻¹) ^ 2 = 4 * C₀ ∧
      ∃ u v : Fin n → ℝ,
        let dot := fun i j => dx i j * (u j - u i) + dy i j * (v j - v i)
        (∃ i, u i ≠ 0 ∨ v i ≠ 0) ∧ ∑ i, m i * u i = 0 ∧ ∑ i, m i * v i = 0 ∧
        ∑ i, m i * (x i * u i + y i * v i) = 0 ∧ ∑ i, m i * (-y i * u i + x i * v i) = 0 ∧
        0 < ∑ i, ∑ j ∈ univ.erase i, m i * m j * (w i j + l t / ∑ k, m k) * ((u j - u i) ^ 2 + (v j - v i) ^ 2) ∧
        (∀ i, ∑ j ∈ univ.erase i, m j * w i j * ((u j - u i) - 3 * s i j * dot i j * dx i j) = l t * u i) ∧
        (∀ i, ∑ j ∈ univ.erase i, m j * w i j * ((v j - v i) - 3 * s i j * dot i j * dy i j) = l t * v i) ∧
        ∑ i, ∑ j ∈ univ.erase i, m i * m j * (‖p t j - p t i‖ ^ 5)⁻¹ * dot i j *
          (3 * ((u j - u i) ^ 2 + (v j - v i) ^ 2) - 5 * s i j * dot i j ^ 2) = 0

/- Proof of R1.main -/

lemma four_distinct_iff_not_three {n : ℕ} (hn : 5 ≤ n) (d : Fin n → Fin n → ℝ) :
    (¬ ∃ d₁ d₂ d₃ : ℝ, ∀ i j, i ≠ j → d i j = d₁ ∨ d i j = d₂ ∨ d i j = d₃) ↔
    (∃ e₁ e₂ e₃ e₄ : Fin n × Fin n,
      e₁.1 ≠ e₁.2 ∧ e₂.1 ≠ e₂.2 ∧ e₃.1 ≠ e₃.2 ∧ e₄.1 ≠ e₄.2 ∧
      d e₁.1 e₁.2 ≠ d e₂.1 e₂.2 ∧ d e₁.1 e₁.2 ≠ d e₃.1 e₃.2 ∧ d e₁.1 e₁.2 ≠ d e₄.1 e₄.2 ∧
      d e₂.1 e₂.2 ≠ d e₃.1 e₃.2 ∧ d e₂.1 e₂.2 ≠ d e₄.1 e₄.2 ∧ d e₃.1 e₃.2 ≠ d e₄.1 e₄.2) := by
  constructor
  · intro hnot
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := fun h => by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
    let e₁ : Fin n × Fin n := (i₀, i₁)
    have hex₂ : ∃ i j : Fin n, i ≠ j ∧ d i j ≠ d e₁.1 e₁.2 := by
      by_contra! hall
      exact hnot ⟨d e₁.1 e₁.2, d e₁.1 e₁.2, d e₁.1 e₁.2, fun i j hij => Or.inl (hall i j hij)⟩
    obtain ⟨a₂, b₂, hab₂, hne12⟩ := hex₂
    let e₂ : Fin n × Fin n := (a₂, b₂)
    have hex₃ : ∃ i j : Fin n, i ≠ j ∧ d i j ≠ d e₁.1 e₁.2 ∧ d i j ≠ d e₂.1 e₂.2 := by
      by_contra! hall
      refine hnot ⟨d e₁.1 e₁.2, d e₂.1 e₂.2, d e₂.1 e₂.2, fun i j hij => ?_⟩
      by_cases h1 : d i j = d e₁.1 e₁.2
      · exact Or.inl h1
      · exact Or.inr (Or.inl (hall i j hij h1))
    obtain ⟨a₃, b₃, hab₃, hne13, hne23⟩ := hex₃
    let e₃ : Fin n × Fin n := (a₃, b₃)
    have hex₄ : ∃ i j : Fin n, i ≠ j ∧
        d i j ≠ d e₁.1 e₁.2 ∧ d i j ≠ d e₂.1 e₂.2 ∧ d i j ≠ d e₃.1 e₃.2 := by
      by_contra! hall
      refine hnot ⟨d e₁.1 e₁.2, d e₂.1 e₂.2, d e₃.1 e₃.2, fun i j hij => ?_⟩
      by_cases h1 : d i j = d e₁.1 e₁.2
      · exact Or.inl h1
      · by_cases h2 : d i j = d e₂.1 e₂.2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (hall i j hij h1 h2))
    obtain ⟨a₄, b₄, hab₄, hne14, hne24, hne34⟩ := hex₄
    exact ⟨e₁, e₂, e₃, (a₄, b₄), h01, hab₂, hab₃, hab₄,
      hne12.symm, hne13.symm, hne14.symm, hne23.symm, hne24.symm, hne34.symm⟩
  · rintro ⟨e₁, e₂, e₃, e₄, h1, h2, h3, h4, d12, d13, d14, d23, d24, d34⟩ ⟨v₁, v₂, v₃, hv⟩
    rcases hv e₁.1 e₁.2 h1 with c1 | c1 | c1 <;>
    rcases hv e₂.1 e₂.2 h2 with c2 | c2 | c2 <;>
    rcases hv e₃.1 e₃.2 h3 with c3 | c3 | c3 <;>
    rcases hv e₄.1 e₄.2 h4 with c4 | c4 | c4
    all_goals
      first
      | exact d12 (c1.trans c2.symm)
      | exact d13 (c1.trans c3.symm)
      | exact d14 (c1.trans c4.symm)
      | exact d23 (c2.trans c3.symm)
      | exact d24 (c2.trans c4.symm)
      | exact d34 (c3.trans c4.symm)

private abbrev AuxVar (n : ℕ) :=
  (Fin n ⊕ Fin n) ⊕ (((Fin n × Fin n) ⊕ (Fin n × Fin n)) ⊕ Unit)

private def vX {n : ℕ} (i : Fin n) : AuxVar n := Sum.inl (Sum.inl i)
private def vY {n : ℕ} (i : Fin n) : AuxVar n := Sum.inl (Sum.inr i)
private def vD {n : ℕ} (i j : Fin n) : AuxVar n := Sum.inr (Sum.inl (Sum.inl (i, j)))
private def vR {n : ℕ} (i j : Fin n) : AuxVar n := Sum.inr (Sum.inl (Sum.inr (i, j)))
private def vL {n : ℕ} : AuxVar n := Sum.inr (Sum.inr ())

private abbrev PolyIdx (n : ℕ) := Fin 15 × (Fin n × Fin n) × (Fin n × Fin n)

private def pDVar {n : ℕ} (a i j : Fin n) : PolyIdx n := (⟨0, by decide⟩, (i, j), (a, a))
private def pDSq {n : ℕ} (a i j : Fin n) : PolyIdx n := (⟨1, by decide⟩, (i, j), (a, a))
private def pRInv {n : ℕ} (a i j : Fin n) : PolyIdx n := (⟨2, by decide⟩, (i, j), (a, a))
private def pRDiag {n : ℕ} (a i : Fin n) : PolyIdx n := (⟨3, by decide⟩, (i, a), (a, a))
private def pLVar {n : ℕ} (a : Fin n) : PolyIdx n := (⟨4, by decide⟩, (a, a), (a, a))
private def pEqX {n : ℕ} (a i : Fin n) : PolyIdx n := (⟨5, by decide⟩, (i, a), (a, a))
private def pEqY {n : ℕ} (a i : Fin n) : PolyIdx n := (⟨6, by decide⟩, (i, a), (a, a))
private def pCmX {n : ℕ} (a : Fin n) : PolyIdx n := (⟨7, by decide⟩, (a, a), (a, a))
private def pCmY {n : ℕ} (a : Fin n) : PolyIdx n := (⟨8, by decide⟩, (a, a), (a, a))
private def pPinX {n : ℕ} (a : Fin n) : PolyIdx n := (⟨9, by decide⟩, (a, a), (a, a))
private def pPinY {n : ℕ} (a : Fin n) : PolyIdx n := (⟨10, by decide⟩, (a, a), (a, a))
private def pNormSq {n : ℕ} (a i : Fin n) : PolyIdx n := (⟨11, by decide⟩, (i, a), (a, a))
private def pOneSubNormSq {n : ℕ} (a i : Fin n) : PolyIdx n := (⟨12, by decide⟩, (i, a), (a, a))
private def pYVar {n : ℕ} (a i : Fin n) : PolyIdx n := (⟨13, by decide⟩, (i, a), (a, a))
private def pDDiff {n : ℕ} (e₁ e₂ : Fin n × Fin n) : PolyIdx n := (⟨14, by decide⟩, e₁, e₂)

private noncomputable def ccPoly {n : ℕ} (m : Fin n → ℝ) (a : Fin n) (idx : PolyIdx n) :
    MvPolynomial (AuxVar n) ℝ :=
  let i := idx.2.1.1
  let j := idx.2.1.2
  match idx.1.val with
  | 0 => MvPolynomial.X (vD i j)
  | 1 => MvPolynomial.X (vD i j) ^ 2 -
          ((MvPolynomial.X (vX j) - MvPolynomial.X (vX i)) ^ 2 +
           (MvPolynomial.X (vY j) - MvPolynomial.X (vY i)) ^ 2)
  | 2 => MvPolynomial.X (vR i j) * MvPolynomial.X (vD i j) - 1
  | 3 => MvPolynomial.X (vR i i)
  | 4 => MvPolynomial.X vL
  | 5 => (∑ k ∈ univ.erase i,
          MvPolynomial.C (m k) * MvPolynomial.X (vR i k) ^ 3 *
            (MvPolynomial.X (vX k) - MvPolynomial.X (vX i))) -
        MvPolynomial.X vL * MvPolynomial.X (vX i)
  | 6 => (∑ k ∈ univ.erase i,
          MvPolynomial.C (m k) * MvPolynomial.X (vR i k) ^ 3 *
            (MvPolynomial.X (vY k) - MvPolynomial.X (vY i))) -
        MvPolynomial.X vL * MvPolynomial.X (vY i)
  | 7 => ∑ k : Fin n, MvPolynomial.C (m k) * MvPolynomial.X (vX k)
  | 8 => ∑ k : Fin n, MvPolynomial.C (m k) * MvPolynomial.X (vY k)
  | 9 => MvPolynomial.X (vX a) - 1
  | 10 => MvPolynomial.X (vY a)
  | 11 => MvPolynomial.X (vX i) ^ 2 + MvPolynomial.X (vY i) ^ 2
  | 12 => 1 - (MvPolynomial.X (vX i) ^ 2 + MvPolynomial.X (vY i) ^ 2)
  | 13 => MvPolynomial.X (vY i)
  | _ => MvPolynomial.X (vD idx.2.1.1 idx.2.1.2) - MvPolynomial.X (vD idx.2.2.1 idx.2.2.2)

private def ccSigns (n : ℕ) (a : Fin n) : Set (PolyIdx n → SignType) :=
  {s |
    (∀ i j, i ≠ j → s (pDVar a i j) = 1) ∧
    (∀ i, s (pDVar a i i) = 0) ∧
    (∀ i j, s (pDSq a i j) = 0) ∧
    (∀ i j, i ≠ j → s (pRInv a i j) = 0) ∧
    (∀ i, s (pRDiag a i) = 0) ∧
    s (pLVar a) = -1 ∧
    (∀ i, s (pEqX a i) = 0) ∧
    (∀ i, s (pEqY a i) = 0) ∧
    s (pCmX a) = 0 ∧ s (pCmY a) = 0 ∧
    s (pPinX a) = 0 ∧ s (pPinY a) = 0 ∧
    (∀ i, s (pOneSubNormSq a i) = 0 ∨ s (pOneSubNormSq a i) = 1) ∧
    (∃ i, s (pNormSq a i) = 1 ∧ s (pOneSubNormSq a i) = 1) ∧
    (∃ i, s (pYVar a i) = 1) ∧ (∃ i, s (pYVar a i) = -1) ∧
    (∃ e₁ e₂ e₃ e₄ : Fin n × Fin n,
      e₁.1 ≠ e₁.2 ∧ e₂.1 ≠ e₂.2 ∧ e₃.1 ≠ e₃.2 ∧ e₄.1 ≠ e₄.2 ∧
      s (pDDiff e₁ e₂) ≠ 0 ∧ s (pDDiff e₁ e₃) ≠ 0 ∧ s (pDDiff e₁ e₄) ≠ 0 ∧
      s (pDDiff e₂ e₃) ≠ 0 ∧ s (pDDiff e₂ e₄) ≠ 0 ∧ s (pDDiff e₃ e₄) ≠ 0)}

private lemma r1_cm_coords_zero {n : ℕ} {m : Fin n → ℝ} {p : Fin n → ℂ}
    (hm : ∀ i, 0 < m i) (hn : 1 ≤ n) (hcm : centreOfMass m p = 0) :
    (∑ i, m i * (p i).re = 0) ∧ (∑ i, m i * (p i).im = 0) := by
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have hM : (∑ k, m k) ≠ 0 := (Finset.sum_pos (fun k _ => hm k) hne).ne'
  unfold centreOfMass at hcm
  have hsum : ∑ k, m k • p k = 0 := by
    have := congrArg ((∑ k, m k) • ·) hcm
    rw [smul_smul, mul_inv_cancel₀ hM, one_smul, smul_zero] at this
    exact this
  have hre := congrArg Complex.re hsum
  have him := congrArg Complex.im hsum
  simp only [Complex.re_sum, Complex.im_sum, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero, Complex.zero_re,
    Complex.zero_im] at hre him
  exact ⟨hre, him⟩

private lemma r1_norm_sq_eq_coords (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma spoly_infinite {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hn : 5 ≤ n) (a : Fin n)
    (Starget : Set (Fin n → ℂ))
    (hStarget : ∀ p ∈ Starget,
      IsCentralConfiguration m p ∧
      centreOfMass m p = 0 ∧ p a = 1 ∧ (∀ i, ‖p i‖ ≤ 1) ∧
      (∃ i, 0 < ‖p i‖ ∧ ‖p i‖ < 1) ∧ (∃ i, 0 < (p i).im) ∧ (∃ i, (p i).im < 0) ∧
      ¬ (∃ d₁ d₂ d₃ : ℝ, ∀ i j, i ≠ j →
        ‖p i - p j‖ = d₁ ∨ ‖p i - p j‖ = d₂ ∨ ‖p i - p j‖ = d₃) ∧
      ∃ l : ℝ, l < 0 ∧
        (∀ i, ∑ j ∈ univ.erase i, (m j / ‖p j - p i‖ ^ 3) • (p j - p i) = l • p i))
    (hinf : Starget.Infinite) :
    Set.Infinite {z | (fun j => SignType.sign (MvPolynomial.eval z (ccPoly m a j))) ∈ ccSigns n a} := by
  classical
  choose l_of hl_neg_of hl_of using fun (p : Starget) => (hStarget p.1 p.2).2.2.2.2.2.2.2.2
  let enc : Starget → (AuxVar n → ℝ) := fun p v =>
    match v with
    | Sum.inl (Sum.inl i) => (p.1 i).re
    | Sum.inl (Sum.inr i) => (p.1 i).im
    | Sum.inr (Sum.inl (Sum.inl (i, j))) => ‖p.1 j - p.1 i‖
    | Sum.inr (Sum.inl (Sum.inr (i, j))) => if i = j then 0 else (‖p.1 j - p.1 i‖)⁻¹
    | Sum.inr (Sum.inr ()) => l_of p
  have henc_inj : Function.Injective enc := by
    intro p₁ p₂ h
    apply Subtype.ext
    funext i
    exact Complex.ext (congrFun h (vX i)) (congrFun h (vY i))
  have : Infinite Starget := Set.infinite_coe_iff.mpr hinf
  refine (Set.infinite_range_of_injective henc_inj).mono ?_
  rintro _ ⟨p, rfl⟩
  obtain ⟨hp, hcm, ha_eq, hmax, ⟨i_int, hi_pos, hi_lt1⟩, ⟨i_up, hi_up⟩, ⟨i_dn, hi_dn⟩,
    hnot3, _⟩ := hStarget p.1 p.2
  obtain ⟨hcmx, hcmy⟩ := r1_cm_coords_zero hm (by omega) hcm
  change (fun j => SignType.sign (MvPolynomial.eval (enc p) (ccPoly m a j))) ∈ ccSigns n a
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    simp only [pDVar, ccPoly, MvPolynomial.eval_X, enc, vD, sign_eq_one_iff]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (hp.1.ne hij.symm))
  · intro i
    simp [pDVar, ccPoly, enc, vD]
  · intro i j
    simp only [pDSq, ccPoly, map_sub, map_add, map_pow, MvPolynomial.eval_X, enc, vD, vX, vY,
      sign_eq_zero_iff, sub_eq_zero]
    rw [r1_norm_sq_eq_coords, Complex.sub_re, Complex.sub_im]
  · intro i j hij
    simp only [pRInv, ccPoly, map_sub, map_mul, map_one, MvPolynomial.eval_X, enc, vR, vD,
      if_neg hij, sign_eq_zero_iff, sub_eq_zero]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hp.1.ne hij.symm)))
  · intro i
    simp [pRDiag, ccPoly, enc, vR]
  · simp only [pLVar, ccPoly, MvPolynomial.eval_X, enc, vL, sign_eq_neg_one_iff]
    exact hl_neg_of p
  · intro i
    simp only [pEqX, ccPoly, map_sub, map_sum, map_mul, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, enc, vR, vX, vL, sign_eq_zero_iff, sub_eq_zero]
    have hre := congrArg Complex.re (hl_of p i)
    simp only [Complex.re_sum, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [if_neg hij, inv_pow, div_eq_mul_inv]
  · intro i
    simp only [pEqY, ccPoly, map_sub, map_sum, map_mul, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, enc, vR, vY, vL, sign_eq_zero_iff, sub_eq_zero]
    have him := congrArg Complex.im (hl_of p i)
    simp only [Complex.im_sum, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero] at him
    rw [← him]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [if_neg hij, inv_pow, div_eq_mul_inv]
  · simp only [pCmX, ccPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, enc, vX,
      sign_eq_zero_iff]
    exact hcmx
  · simp only [pCmY, ccPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, enc, vY,
      sign_eq_zero_iff]
    exact hcmy
  · simp only [pPinX, ccPoly, map_sub, map_one, MvPolynomial.eval_X, enc, vX, sign_eq_zero_iff,
      sub_eq_zero, ha_eq, Complex.one_re]
  · simp only [pPinY, ccPoly, MvPolynomial.eval_X, enc, vY, sign_eq_zero_iff, ha_eq, Complex.one_im]
  · intro i
    simp only [pOneSubNormSq, ccPoly, map_sub, map_one, map_add, map_pow, MvPolynomial.eval_X,
      enc, vX, vY, sign_eq_zero_iff, sign_eq_one_iff]
    have hle : (p.1 i).re ^ 2 + (p.1 i).im ^ 2 ≤ 1 := by
      rw [← r1_norm_sq_eq_coords]
      have := pow_le_pow_left₀ (norm_nonneg _) (hmax i) 2
      linarith
    rcases eq_or_lt_of_le hle with heq | hlt
    · left; linarith
    · right; linarith
  · refine ⟨i_int, ?_, ?_⟩
    · simp only [pNormSq, ccPoly, map_add, map_pow, MvPolynomial.eval_X, enc, vX, vY,
        sign_eq_one_iff, ← r1_norm_sq_eq_coords]
      exact sq_pos_of_pos hi_pos
    · simp only [pOneSubNormSq, ccPoly, map_sub, map_one, map_add, map_pow, MvPolynomial.eval_X,
        enc, vX, vY, sign_eq_one_iff, ← r1_norm_sq_eq_coords]
      have : ‖p.1 i_int‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hi_lt1 (norm_nonneg _) (by decide)
      linarith
  · exact ⟨i_up, by simp [pYVar, ccPoly, enc, vY, hi_up]⟩
  · exact ⟨i_dn, by simp [pYVar, ccPoly, enc, vY, hi_dn]⟩
  · have hnot3' : ¬ ∃ d₁ d₂ d₃ : ℝ, ∀ i j, i ≠ j →
        ‖p.1 j - p.1 i‖ = d₁ ∨ ‖p.1 j - p.1 i‖ = d₂ ∨ ‖p.1 j - p.1 i‖ = d₃ := by
      intro ⟨d₁, d₂, d₃, hd⟩
      refine hnot3 ⟨d₁, d₂, d₃, fun i j hij => ?_⟩
      rw [norm_sub_rev]
      exact hd i j hij
    obtain ⟨e₁, e₂, e₃, e₄, he1, he2, he3, he4, d12, d13, d14, d23, d24, d34⟩ :=
      (four_distinct_iff_not_three hn (fun i j => ‖p.1 j - p.1 i‖)).mp hnot3'
    refine ⟨e₁, e₂, e₃, e₄, he1, he2, he3, he4, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simp only [pDDiff, ccPoly, map_sub, MvPolynomial.eval_X, enc, vD, ne_eq, sign_eq_zero_iff,
        sub_eq_zero]
      assumption

private lemma decode_curve {n : ℕ} {m : Fin n → ℝ} (hn : 5 ≤ n) (a : Fin n)
    {γ : ℝ → AuxVar n → ℝ} {t : ℝ}
    (hmem : (fun j => SignType.sign (MvPolynomial.eval (γ t) (ccPoly m a j))) ∈ ccSigns n a) :
    let x : Fin n → ℝ := fun i => γ t (vX i)
    let y : Fin n → ℝ := fun i => γ t (vY i)
    let d : Fin n → Fin n → ℝ := fun i j => γ t (vD i j)
    let r : Fin n → Fin n → ℝ := fun i j => γ t (vR i j)
    let l : ℝ := γ t vL
    (∀ i j, i ≠ j → 0 < d i j) ∧ (∀ i, d i i = 0) ∧
    (∀ i j, d i j ^ 2 = (x j - x i) ^ 2 + (y j - y i) ^ 2) ∧
    (∀ i j, i ≠ j → r i j * d i j = 1) ∧ (∀ i, r i i = 0) ∧
    l < 0 ∧
    (∀ i, ∑ j ∈ univ.erase i, m j * r i j ^ 3 * (x j - x i) = l * x i) ∧
    (∀ i, ∑ j ∈ univ.erase i, m j * r i j ^ 3 * (y j - y i) = l * y i) ∧
    (∑ i, m i * x i = 0) ∧ (∑ i, m i * y i = 0) ∧
    x a = 1 ∧ y a = 0 ∧
    (∀ i, x i ^ 2 + y i ^ 2 ≤ 1) ∧
    (∃ i, 0 < x i ^ 2 + y i ^ 2 ∧ x i ^ 2 + y i ^ 2 < 1) ∧
    (∃ i, 0 < y i) ∧ (∃ i, y i < 0) ∧
    ¬ (∃ d₁ d₂ d₃ : ℝ, ∀ i j, i ≠ j →
      d i j = d₁ ∨ d i j = d₂ ∨ d i j = d₃) := by
  classical
  obtain ⟨hd_pos, hd_diag, hd_sq, hr_inv, hr_diag, hl_neg, heq_x, heq_y, hcm_x, hcm_y,
    hpin_x, hpin_y, hle1, hint, hy_pos, hy_neg, h4dist⟩ := hmem
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have := hd_pos i j hij
    simpa [pDVar, ccPoly, sign_eq_one_iff] using this
  · intro i
    have := hd_diag i
    simpa [pDVar, ccPoly, sign_eq_zero_iff] using this
  · intro i j
    have := hd_sq i j
    simp only [pDSq, ccPoly, map_sub, map_add, map_pow, MvPolynomial.eval_X, sign_eq_zero_iff,
      sub_eq_zero] at this
    exact this
  · intro i j hij
    have := hr_inv i j hij
    simp only [pRInv, ccPoly, map_sub, map_mul, map_one, MvPolynomial.eval_X, sign_eq_zero_iff,
      sub_eq_zero] at this
    exact this
  · intro i
    have := hr_diag i
    simpa [pRDiag, ccPoly, sign_eq_zero_iff] using this
  · simpa [pLVar, ccPoly, sign_eq_neg_one_iff] using hl_neg
  · intro i
    have := heq_x i
    simp only [pEqX, ccPoly, map_sub, map_sum, map_mul, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, sign_eq_zero_iff, sub_eq_zero] at this
    exact this
  · intro i
    have := heq_y i
    simp only [pEqY, ccPoly, map_sub, map_sum, map_mul, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, sign_eq_zero_iff, sub_eq_zero] at this
    exact this
  · have := hcm_x
    simp only [pCmX, ccPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      sign_eq_zero_iff] at this
    exact this
  · have := hcm_y
    simp only [pCmY, ccPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      sign_eq_zero_iff] at this
    exact this
  · have := hpin_x
    simp only [pPinX, ccPoly, map_sub, map_one, MvPolynomial.eval_X, sign_eq_zero_iff,
      sub_eq_zero] at this
    exact this
  · simpa [pPinY, ccPoly, sign_eq_zero_iff] using hpin_y
  · intro i
    rcases hle1 i with h0 | h1
    · simp only [pOneSubNormSq, ccPoly, map_sub, map_one, map_add, map_pow, MvPolynomial.eval_X,
        sign_eq_zero_iff] at h0
      linarith
    · simp only [pOneSubNormSq, ccPoly, map_sub, map_one, map_add, map_pow, MvPolynomial.eval_X,
        sign_eq_one_iff] at h1
      linarith
  · obtain ⟨i, hi1, hi2⟩ := hint
    simp only [pNormSq, pOneSubNormSq, ccPoly, map_sub, map_one, map_add, map_pow,
      MvPolynomial.eval_X, sign_eq_one_iff] at hi1 hi2
    exact ⟨i, hi1, by linarith⟩
  · obtain ⟨i, hi⟩ := hy_pos
    exact ⟨i, by simpa [pYVar, ccPoly, sign_eq_one_iff] using hi⟩
  · obtain ⟨i, hi⟩ := hy_neg
    exact ⟨i, by simpa [pYVar, ccPoly, sign_eq_neg_one_iff] using hi⟩
  · apply (four_distinct_iff_not_three hn (fun i j => γ t (vD i j))).mpr
    obtain ⟨e₁, e₂, e₃, e₄, he1, he2, he3, he4, d12, d13, d14, d23, d24, d34⟩ := h4dist
    refine ⟨e₁, e₂, e₃, e₄, he1, he2, he3, he4, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simp only [pDDiff, ccPoly, map_sub, MvPolynomial.eval_X, ne_eq, sign_eq_zero_iff,
        sub_eq_zero] at *
      assumption

private lemma bridge_pointwise {n : ℕ} (m : Fin n → ℝ) (a : Fin n)
    (xt yt : Fin n → ℝ) (dt rt : Fin n → Fin n → ℝ) (lt C₀ : ℝ)
    (hpt : (∀ i j, i ≠ j → 0 < dt i j) ∧ (∀ i, dt i i = 0) ∧
      (∀ i j, dt i j ^ 2 = (xt j - xt i) ^ 2 + (yt j - yt i) ^ 2) ∧
      (∀ i j, i ≠ j → rt i j * dt i j = 1) ∧ (∀ i, rt i i = 0) ∧
      lt < 0 ∧
      (∀ i, ∑ j ∈ univ.erase i, m j * rt i j ^ 3 * (xt j - xt i) = lt * xt i) ∧
      (∀ i, ∑ j ∈ univ.erase i, m j * rt i j ^ 3 * (yt j - yt i) = lt * yt i) ∧
      (∑ i, m i * xt i = 0) ∧ (∑ i, m i * yt i = 0) ∧
      xt a = 1 ∧ yt a = 0 ∧
      (∀ i, xt i ^ 2 + yt i ^ 2 ≤ 1) ∧
      (∃ i, 0 < xt i ^ 2 + yt i ^ 2 ∧ xt i ^ 2 + yt i ^ 2 < 1) ∧
      (∃ i, 0 < yt i) ∧ (∃ i, yt i < 0) ∧
      ¬ (∃ d₁ d₂ d₃ : ℝ, ∀ i j, i ≠ j →
        dt i j = d₁ ∨ dt i j = d₂ ∨ dt i j = d₃))
    (hcont : lt ^ 2 * (∑ i, m i * (xt i ^ 2 + yt i ^ 2)) ^ 3 = C₀ ∧
      (∑ i, m i * (xt i ^ 2 + yt i ^ 2)) * (∑ i, ∑ j ∈ univ.erase i, m i * m j * rt i j) ^ 2 = 4 * C₀ ∧
      ∃ u v : Fin n → ℝ,
        let dot := fun i j => (xt j - xt i) * (u j - u i) + (yt j - yt i) * (v j - v i)
        let sq := fun i j => (u j - u i) ^ 2 + (v j - v i) ^ 2
        (∃ i, u i ≠ 0 ∨ v i ≠ 0) ∧ ∑ i, m i * u i = 0 ∧ ∑ i, m i * v i = 0 ∧
        ∑ i, m i * (xt i * u i + yt i * v i) = 0 ∧ ∑ i, m i * (-yt i * u i + xt i * v i) = 0 ∧
        0 < ∑ i, ∑ j ∈ univ.erase i, m i * m j * (rt i j ^ 3 + lt / ∑ k, m k) * sq i j ∧
        (∀ i, ∑ j ∈ univ.erase i, m j * rt i j ^ 3 * ((u j - u i) - 3 * rt i j ^ 2 * dot i j * (xt j - xt i)) = lt * u i) ∧
        (∀ i, ∑ j ∈ univ.erase i, m j * rt i j ^ 3 * ((v j - v i) - 3 * rt i j ^ 2 * dot i j * (yt j - yt i)) = lt * v i) ∧
        ∑ i, ∑ j ∈ univ.erase i, m i * m j * rt i j ^ 5 * dot i j * (3 * sq i j - 5 * rt i j ^ 2 * dot i j ^ 2) = 0) :
    let pt : Fin n → ℂ := fun i => ⟨xt i, yt i⟩
    let x := fun i => (pt i).re
    let y := fun i => (pt i).im
    let dx := fun i j => x j - x i
    let dy := fun i j => y j - y i
    let w := fun i j => (‖pt j - pt i‖ ^ 3)⁻¹
    let s := fun i j => (‖pt j - pt i‖ ^ 2)⁻¹
    IsCentralConfiguration m pt ∧ centreOfMass m pt = 0 ∧ pt a = 1 ∧
    (∀ i, ‖pt i‖ ≤ 1) ∧ (∃ i, 0 < ‖pt i‖ ∧ ‖pt i‖ < 1) ∧
    (∃ i, 0 < y i) ∧ (∃ i, y i < 0) ∧
    ¬ (∃ d₁ d₂ d₃ : ℝ, ∀ i j, i ≠ j →
      ‖pt i - pt j‖ = d₁ ∨ ‖pt i - pt j‖ = d₂ ∨ ‖pt i - pt j‖ = d₃) ∧
    lt < 0 ∧
    (∀ i, ∑ j ∈ univ.erase i, (m j / ‖pt j - pt i‖ ^ 3) • (pt j - pt i) = lt • pt i) ∧
    lt ^ 2 * (∑ i, m i * ‖pt i‖ ^ 2) ^ 3 = C₀ ∧
    (∑ i, m i * ‖pt i‖ ^ 2) * (∑ i, ∑ j ∈ univ.erase i, m i * m j * ‖pt j - pt i‖⁻¹) ^ 2 = 4 * C₀ ∧
    ∃ u v : Fin n → ℝ,
      let dot := fun i j => dx i j * (u j - u i) + dy i j * (v j - v i)
      (∃ i, u i ≠ 0 ∨ v i ≠ 0) ∧ ∑ i, m i * u i = 0 ∧ ∑ i, m i * v i = 0 ∧
      ∑ i, m i * (x i * u i + y i * v i) = 0 ∧ ∑ i, m i * (-y i * u i + x i * v i) = 0 ∧
      0 < ∑ i, ∑ j ∈ univ.erase i, m i * m j * (w i j + lt / ∑ k, m k) * ((u j - u i) ^ 2 + (v j - v i) ^ 2) ∧
      (∀ i, ∑ j ∈ univ.erase i, m j * w i j * ((u j - u i) - 3 * s i j * dot i j * dx i j) = lt * u i) ∧
      (∀ i, ∑ j ∈ univ.erase i, m j * w i j * ((v j - v i) - 3 * s i j * dot i j * dy i j) = lt * v i) ∧
      ∑ i, ∑ j ∈ univ.erase i, m i * m j * (‖pt j - pt i‖ ^ 5)⁻¹ * dot i j *
        (3 * ((u j - u i) ^ 2 + (v j - v i) ^ 2) - 5 * s i j * dot i j ^ 2) = 0 := by
  classical
  let pt : Fin n → ℂ := fun i => ⟨xt i, yt i⟩
  obtain ⟨hd_pos, hd_diag, hd_sq, hr_inv, _, hl_neg, heqx, heqy, hcmx, hcmy,
    hxa, hya, hle1, ⟨i_int, hi_int1, hi_int2⟩, hy_pos, hy_neg, hnot3⟩ := hpt
  obtain ⟨hcons1_r, hcons2_r, u, v, huv_nz, hsu, hsv, hdil, hrot, hQB_r, hlx_r, hly_r, hB2_r⟩ := hcont
  have hd_norm : ∀ i j : Fin n, dt i j = ‖pt j - pt i‖ := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [hd_diag i]
    · have hpos := hd_pos i j hij
      have hsq : dt i j ^ 2 = ‖pt j - pt i‖ ^ 2 := by
        rw [hd_sq i j, r1_norm_sq_eq_coords]; rfl
      nlinarith [norm_nonneg (pt j - pt i)]
  have hr_inv_norm : ∀ i j : Fin n, i ≠ j → rt i j = ‖pt j - pt i‖⁻¹ := by
    intro i j hij
    have hmul := hr_inv i j hij
    rw [hd_norm i j] at hmul
    exact eq_inv_of_mul_eq_one_left hmul
  have hcm_t : centreOfMass m pt = 0 := by
    unfold centreOfMass
    have hsum : ∑ k, m k • pt k = 0 := by
      apply Complex.ext
      · simpa [pt, Complex.re_sum, Complex.real_smul] using hcmx
      · simpa [pt, Complex.im_sum, Complex.real_smul] using hcmy
    rw [hsum, smul_zero]
  have hforce_t : ∀ i : Fin n,
      ∑ j ∈ univ.erase i, (m j / ‖pt j - pt i‖ ^ 3) • (pt j - pt i) = lt • pt i := by
    intro i
    apply Complex.ext
    · simp only [pt, Complex.re_sum, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]
      rw [← heqx i]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hr_inv_norm i j (Finset.mem_erase.mp hj).1.symm, inv_pow, div_eq_mul_inv]
    · simp only [pt, Complex.im_sum, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero]
      rw [← heqy i]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hr_inv_norm i j (Finset.mem_erase.mp hj).1.symm, inv_pow, div_eq_mul_inv]
  have hcc_t : IsCentralConfiguration m pt := by
    have hinj : Function.Injective pt := by
      intro i j hij_eq
      by_contra hne
      have h0 : dt i j = 0 := by rw [hd_norm i j, hij_eq, sub_self, norm_zero]
      linarith [hd_pos i j hne]
    exact ⟨hinj, lt, fun i => by rw [hcm_t, sub_zero]; exact hforce_t i⟩
  have hpa_t : pt a = 1 := Complex.ext hxa hya
  have hmax_t : ∀ i, ‖pt i‖ ≤ 1 := fun i => by
    have hsq : ‖pt i‖ ^ 2 ≤ 1 := by rw [r1_norm_sq_eq_coords]; exact hle1 i
    nlinarith [norm_nonneg (pt i)]
  have hinter_t : ∃ i, 0 < ‖pt i‖ ∧ ‖pt i‖ < 1 := by
    refine ⟨i_int, ?_, ?_⟩
    · have hsq : 0 < ‖pt i_int‖ ^ 2 := by rw [r1_norm_sq_eq_coords]; exact hi_int1
      nlinarith [norm_nonneg (pt i_int)]
    · have hsq : ‖pt i_int‖ ^ 2 < 1 := by rw [r1_norm_sq_eq_coords]; exact hi_int2
      nlinarith [norm_nonneg (pt i_int)]
  have hnot3_p : ¬ ∃ d₁ d₂ d₃ : ℝ, ∀ i j, i ≠ j →
      ‖pt i - pt j‖ = d₁ ∨ ‖pt i - pt j‖ = d₂ ∨ ‖pt i - pt j‖ = d₃ := by
    intro ⟨d₁, d₂, d₃, hd⟩
    refine hnot3 ⟨d₁, d₂, d₃, fun i j hij => ?_⟩
    rw [hd_norm i j, norm_sub_rev]; exact hd i j hij
  have hI_eq : (∑ i, m i * ‖pt i‖ ^ 2) = ∑ i, m i * (xt i ^ 2 + yt i ^ 2) :=
    Finset.sum_congr rfl fun i _ => by rw [r1_norm_sq_eq_coords]
  have hU_eq : (∑ i, ∑ j ∈ univ.erase i, m i * m j * ‖pt j - pt i‖⁻¹) =
      ∑ i, ∑ j ∈ univ.erase i, m i * m j * rt i j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => by
      rw [hr_inv_norm i j (Finset.mem_erase.mp hj).1.symm]
  have hcons1_p : lt ^ 2 * (∑ i, m i * ‖pt i‖ ^ 2) ^ 3 = C₀ := by rw [hI_eq]; exact hcons1_r
  have hcons2_p : (∑ i, m i * ‖pt i‖ ^ 2) *
      (∑ i, ∑ j ∈ univ.erase i, m i * m j * ‖pt j - pt i‖⁻¹) ^ 2 = 4 * C₀ := by
    rw [hI_eq, hU_eq]; exact hcons2_r
  have hQB_p : 0 < ∑ i, ∑ j ∈ univ.erase i,
      m i * m j * ((‖pt j - pt i‖ ^ 3)⁻¹ + lt / ∑ k, m k) * ((u j - u i) ^ 2 + (v j - v i) ^ 2) := by
    have heq : (∑ i, ∑ j ∈ univ.erase i,
        m i * m j * ((‖pt j - pt i‖ ^ 3)⁻¹ + lt / ∑ k, m k) * ((u j - u i) ^ 2 + (v j - v i) ^ 2)) =
      ∑ i, ∑ j ∈ univ.erase i,
        m i * m j * (rt i j ^ 3 + lt / ∑ k, m k) * ((u j - u i) ^ 2 + (v j - v i) ^ 2) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => by
        rw [hr_inv_norm i j (Finset.mem_erase.mp hj).1.symm, inv_pow]
    rw [heq]; exact hQB_r
  have hlx_p : ∀ i, ∑ j ∈ univ.erase i, m j * (‖pt j - pt i‖ ^ 3)⁻¹ *
      ((u j - u i) - 3 * (‖pt j - pt i‖ ^ 2)⁻¹ *
        ((xt j - xt i) * (u j - u i) + (yt j - yt i) * (v j - v i)) * (xt j - xt i)) =
      lt * u i := fun i => by
    rw [← hlx_r i]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hr_inv_norm i j (Finset.mem_erase.mp hj).1.symm, inv_pow, inv_pow]
  have hly_p : ∀ i, ∑ j ∈ univ.erase i, m j * (‖pt j - pt i‖ ^ 3)⁻¹ *
      ((v j - v i) - 3 * (‖pt j - pt i‖ ^ 2)⁻¹ *
        ((xt j - xt i) * (u j - u i) + (yt j - yt i) * (v j - v i)) * (yt j - yt i)) =
      lt * v i := fun i => by
    rw [← hly_r i]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hr_inv_norm i j (Finset.mem_erase.mp hj).1.symm, inv_pow, inv_pow]
  have hB2_p : ∑ i, ∑ j ∈ univ.erase i, m i * m j * (‖pt j - pt i‖ ^ 5)⁻¹ *
      ((xt j - xt i) * (u j - u i) + (yt j - yt i) * (v j - v i)) *
      (3 * ((u j - u i) ^ 2 + (v j - v i) ^ 2) -
        5 * (‖pt j - pt i‖ ^ 2)⁻¹ *
          ((xt j - xt i) * (u j - u i) + (yt j - yt i) * (v j - v i)) ^ 2) = 0 := by
    rw [← hB2_r]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    rw [hr_inv_norm i j (Finset.mem_erase.mp hj).1.symm, inv_pow, inv_pow]
  exact ⟨hcc_t, hcm_t, hpa_t, hmax_t, hinter_t, hy_pos, hy_neg, hnot3_p, hl_neg, hforce_t,
    hcons1_p, hcons2_p, u, v, huv_nz, hsu, hsv, hdil, hrot, hQB_p, hlx_p, hly_p, hB2_p⟩

theorem main : H1 → H2 → H3 → OMA.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  classical
  intro h1 h2 h3 n m hm hn a
  let Starget : Set (Fin n → ℂ) := {p |
    IsCentralConfiguration m p ∧
    centreOfMass m p = 0 ∧ p a = 1 ∧ (∀ i, ‖p i‖ ≤ 1) ∧
    (∃ i, 0 < ‖p i‖ ∧ ‖p i‖ < 1) ∧ (∃ i, 0 < (p i).im) ∧ (∃ i, (p i).im < 0) ∧
    ¬ (∃ d₁ d₂ d₃ : ℝ, ∀ i j, i ≠ j →
      ‖p i - p j‖ = d₁ ∨ ‖p i - p j‖ = d₂ ∨ ‖p i - p j‖ = d₃) ∧
    ∃ l : ℝ, l < 0 ∧
      (∀ i, ∑ j ∈ univ.erase i, (m j / ‖p j - p i‖ ^ 3) • (p j - p i) = l • p i)}
  suffices hfin : Starget.Finite by
    refine ⟨hfin.toFinset, fun p hp hcm ha hmax hinter him_pos him_neg hnot3 _ _ hsing => ?_⟩
    obtain ⟨l, _, _, hl_neg, _, _, hl, _⟩ := hsing
    exact hfin.mem_toFinset.mpr ⟨hp, hcm, ha, hmax, hinter, him_pos, him_neg, hnot3, l, hl_neg, hl⟩
  by_contra hinf
  have hSpoly_inf := spoly_infinite hm hn a Starget (fun _ hp => hp) hinf
  obtain ⟨t₁, t₂, v₀, γ, ht12, hγ_an, hγ_mem, hγ_id⟩ :=
    h1 (AuxVar n) (PolyIdx n) (ccPoly m a) (ccSigns n a) hSpoly_inf
  let x : Fin n → ℝ → ℝ := fun i t => γ t (vX i)
  let y : Fin n → ℝ → ℝ := fun i t => γ t (vY i)
  let d : Fin n → Fin n → ℝ → ℝ := fun i j t => γ t (vD i j)
  let r : Fin n → Fin n → ℝ → ℝ := fun i j t => γ t (vR i j)
  let l : ℝ → ℝ := fun t => γ t vL
  have hparam :
      (∃ i, ∀ t ∈ Set.Ioo t₁ t₂, x i t = t) ∨
      (∃ i, ∀ t ∈ Set.Ioo t₁ t₂, y i t = t) ∨
      (∃ i j, ∀ t ∈ Set.Ioo t₁ t₂, d i j t = t) ∨
      (∃ i j, ∀ t ∈ Set.Ioo t₁ t₂, r i j t = t) ∨
      (∀ t ∈ Set.Ioo t₁ t₂, l t = t) := by
    rcases v₀ with (i | i) | ((⟨i, j⟩ | ⟨i, j⟩) | ⟨⟩)
    · exact Or.inl ⟨i, hγ_id⟩
    · exact Or.inr (Or.inl ⟨i, hγ_id⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, j, hγ_id⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hγ_id⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hγ_id)))
  have hcurve := fun t (ht : t ∈ Set.Ioo t₁ t₂) => decode_curve hn a (hγ_mem t ht)
  have hcurve_h2 : ∀ t ∈ Set.Ioo t₁ t₂,
      (∀ i j, i ≠ j → 0 < d i j t) ∧ (∀ i, d i i t = 0) ∧
      (∀ i j, d i j t ^ 2 = (x j t - x i t) ^ 2 + (y j t - y i t) ^ 2) ∧
      (∀ i j, i ≠ j → r i j t * d i j t = 1) ∧ (∀ i, r i i t = 0) ∧ l t < 0 ∧
      (∀ i, ∑ j ∈ univ.erase i, m j * r i j t ^ 3 * (x j t - x i t) = l t * x i t) ∧
      (∀ i, ∑ j ∈ univ.erase i, m j * r i j t ^ 3 * (y j t - y i t) = l t * y i t) ∧
      (∑ i, m i * x i t = 0) ∧ (∑ i, m i * y i t = 0) ∧
      x a t = 1 ∧ y a t = 0 ∧ (∃ i, 0 < y i t) := fun t ht => by
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, _, _, c15, _, _⟩ := hcurve t ht
    exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c15⟩
  obtain ⟨C₀, hC₀_pos, hinj_p, hcont_r⟩ :=
    h2 n m hm hn a t₁ t₂ x y d r l ht12
      (fun i => ⟨hγ_an (vX i), hγ_an (vY i)⟩)
      (fun i j => ⟨hγ_an (vD i j), hγ_an (vR i j)⟩)
      (hγ_an vL) hparam hcurve_h2
  exact h3 n m hm hn a ⟨t₁, t₂, C₀, fun t i => ⟨x i t, y i t⟩, l, ht12, hC₀_pos,
    fun i => hγ_an (vX i), fun i => hγ_an (vY i), hγ_an vL, hinj_p,
    fun t ht => bridge_pointwise m a (fun i => x i t) (fun i => y i t)
      (fun i j => d i j t) (fun i j => r i j t) (l t) C₀ (hcurve t ht) (hcont_r t ht)⟩

end OMA.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
