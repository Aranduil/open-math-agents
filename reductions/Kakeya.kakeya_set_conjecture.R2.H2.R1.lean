import OMAReductions.R_Kakeya_kakeya_set_conjecture_R2
import Mathlib

/- 由 OpenAI 的 openai/math (0364b3e), Apache-2.0 修改，合并依赖并适配此处的 Mathlib。 -/
open MeasureTheory
open scoped ContDiff ENNReal

namespace OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1

/- 最佳常数可取无穷。严格上界恰好对应一个可行的有限常数。 -/
theorem bestConstant (P : ℝ → Prop) :
    ∃! c : ℝ≥0∞, ∀ d : ℝ≥0∞, c < d ↔ ∃ C : ℝ, ENNReal.ofReal C < d ∧ P C := by
  let c := ⨅ t : {C : ℝ // P C}, ENNReal.ofReal t.val
  have h (d : ℝ≥0∞) : c < d ↔ ∃ C : ℝ, ENNReal.ofReal C < d ∧ P C := by
    unfold c
    rw [iInf_lt_iff]
    constructor
    · rintro ⟨⟨C,hC⟩,hlt⟩
      exact ⟨C,hlt,hC⟩
    · rintro ⟨C,hlt,hC⟩
      exact ⟨⟨C,hC⟩,hlt⟩
  refine ⟨c,h,fun b hb => le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)⟩
  · intro hcb
    exact lt_irrefl b ((hb b).mpr ((h b).mp hcb))
  · intro hbc
    exact lt_irrefl c ((h c).mpr ((hb c).mp hbc))

theorem sectorConstant (n : ℕ) (K : Set (EuclideanSpace ℝ (Option (Fin (n+1))))) (A : ℝ) :
  let m := n+2
  let E := EuclideanSpace ℝ (Fin m)
  let T := UnitAddTorus (Fin m)
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  let w := fun k : Fin m → ℤ => (2*Real.pi/100) • (WithLp.toLp 2 (fun i => (k i : ℝ)) : E)
  let u := fun (φ : E → ℂ) (h : ℝ) (g : T → ℂ) (t : ℝ) (x : T) => ∑' k : Fin m → ℤ,
    Complex.exp (-Complex.I * ((t*‖w k‖ : ℝ) : ℂ)) * φ (h • w k) *
      UnitAddTorus.mFourierCoeff g k * UnitAddTorus.mFourier k x
  let μ := (volume.restrict (Set.Icc (1 : ℝ) 2)).prod (volume : Measure T)
  let V := EuclideanSpace ℝ (Option (Fin (n+1)))
  let s := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSuccEquiv (n+1)).symm).symm
  let k := fun y : V => (y none + ‖y‖)/Real.sqrt 2
  let v := fun y : V => (k y)⁻¹ • (WithLp.toLp 2 (fun i => (y (some i) : ℂ)) : EuclideanSpace ℂ (Fin (n+1)))
  let p := 2*(((n:ℝ)+2)/(n+1))
  let estimate := fun C : ℝ => ∃ D b : ℝ, 0 < C ∧ 1 ≤ D ∧ 0 < b ∧ b ≤ 1 ∧
  ∀ h : ℝ, 0 < h → h ≤ b → ∀ (R : E ≃ₗᵢ[ℝ] E) (φ : E → ℂ), HasCompactSupport φ →
  (∀ x ∈ tsupport φ, s (R x) ∈ K) →
  (∀ x ∈ tsupport φ, Real.sqrt (D*(1+Real.log h⁻¹))*‖v (s (R x))‖ ≤ A) →
  ∀ g : T → ℂ, eLpNorm (fun z : ℝ × T => u φ h g z.1 z.2) (.ofReal p) μ ^ p ≤
    ENNReal.ofReal (C*(1+Real.log h⁻¹)^(p*(3*((n:ℝ)+5)/2))) *
    (eLpNorm (u φ h g 0) ⊤ volume ^ (p-2) * eLpNorm (u φ h g 0) 2 volume ^ (2:ℝ))
  ∃! c : ℝ≥0∞, ∀ d : ℝ≥0∞, c < d ↔ ∃ C : ℝ, ENNReal.ofReal C < d ∧ estimate C := by
  exact bestConstant _

def H1 : Prop :=
  ∀ n : ℕ,
  let V := EuclideanSpace ℝ (Option (Fin (n+1)))
  let s := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSuccEquiv (n+1)).symm).symm
  let k := fun y : V => (y none + ‖y‖)/Real.sqrt 2
  let v := fun y : V => (k y)⁻¹ • (WithLp.toLp 2 (fun i => (y (some i) : ℂ)) : EuclideanSpace ℂ (Fin (n+1)))
  ∀ {K : Set V}, IsCompact K → (∀ y ∈ K, 0 < k y) → (∀ y ∈ K, ‖v y‖ ≤ 1/40) →
  ∀ {A : ℝ}, 0 ≤ A → (sectorConstant n K A).exists.choose < ⊤

def H2 : Prop :=
  (∀ n : ℕ,
  let V := EuclideanSpace ℝ (Option (Fin (n+1)))
  let s := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSuccEquiv (n+1)).symm).symm
  let k := fun y : V => (y none + ‖y‖)/Real.sqrt 2
  let v := fun y : V => (k y)⁻¹ • (WithLp.toLp 2 (fun i => (y (some i) : ℂ)) : EuclideanSpace ℂ (Fin (n+1)))
  ∀ {K : Set V}, IsCompact K → (∀ y ∈ K, 0 < k y) → (∀ y ∈ K, ‖v y‖ ≤ 1/40) →
  ∀ {A : ℝ}, 0 ≤ A → (sectorConstant n K A).exists.choose < ⊤) →
  let E := fun n : ℕ => EuclideanSpace ℝ (Fin n)
  ∀ n : ℕ, 2 ≤ n →
  let F := fun (f : E n → ℂ) (ξ : E n) => ∫ x, Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * f x
  let G := fun (g : E n → ℂ) (x : E n) => (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
    ∫ ξ, Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * g ξ
  let μ := (volume : Measure (E n)).prod (volume.restrict (Set.Icc (1 : ℝ) 2))
  ∀ p ε : ℝ, 2 ≤ p → (0 < ε ∨ (p = 2 ∧ ε = 0)) → ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (E n) ℂ,
    let q := ENNReal.ofReal p
    let s := max 0 (((n : ℝ) - 1) / 2 - n / p) + ε
    let v := G (fun ξ => ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • F f ξ)
    let u := fun z : E n × ℝ => G (fun ξ => Complex.exp (-Complex.I * (z.2 * ‖ξ‖ : ℝ)) * F f ξ) z.1
    MemLp v q volume ∧ MemLp u q μ ∧ eLpNorm u q μ ≤ ENNReal.ofReal C * eLpNorm v q volume

def H3 : Prop :=
  (let E := fun n : ℕ => EuclideanSpace ℝ (Fin n)
  ∀ n : ℕ, 2 ≤ n →
  let F := fun (f : E n → ℂ) (ξ : E n) => ∫ x, Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * f x
  let G := fun (g : E n → ℂ) (x : E n) => (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
    ∫ ξ, Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * g ξ
  let μ := (volume : Measure (E n)).prod (volume.restrict (Set.Icc (1 : ℝ) 2))
  ∀ p ε : ℝ, 2 ≤ p → (0 < ε ∨ (p = 2 ∧ ε = 0)) → ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (E n) ℂ,
    let q := ENNReal.ofReal p
    let s := max 0 (((n : ℝ) - 1) / 2 - n / p) + ε
    let v := G (fun ξ => ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • F f ξ)
    let u := fun z : E n × ℝ => G (fun ξ => Complex.exp (-Complex.I * (z.2 * ‖ξ‖ : ℝ)) * F f ξ) z.1
    MemLp v q volume ∧ MemLp u q μ ∧ eLpNorm u q μ ≤ ENNReal.ofReal C * eLpNorm v q volume) →
  ∀ n : ℕ, 2 ≤ n →
  let E := EuclideanSpace ℝ (Fin n)
  let μ := (volume : Measure E).toSphere.map Subtype.val
  ∀ a : ℝ≥0∞, 1 < a → ∀ b : ℝ, 2 * (n : ℝ) / (n - 1) < b →
    ((n : ℝ) + 1) / ((n : ℝ) - 1) * (if a = ⊤ then 1 else a.toReal / (a.toReal - 1)) < b →
    ∃ C : ℝ, 0 < C ∧ ∀ g : E → ℂ, MemLp g a μ →
      let u := fun x : E => ∫ ξ, Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * g ξ ∂μ
      MemLp u (ENNReal.ofReal b) ∧
        eLpNorm u (ENNReal.ofReal b) volume ≤ ENNReal.ofReal C * eLpNorm g a μ

def H4 : Prop :=
  (∀ n : ℕ, 2 ≤ n →
  let E := EuclideanSpace ℝ (Fin n)
  let μ := (volume : Measure E).toSphere.map Subtype.val
  ∀ a : ℝ≥0∞, 1 < a → ∀ b : ℝ, 2 * (n : ℝ) / (n - 1) < b →
    ((n : ℝ) + 1) / ((n : ℝ) - 1) * (if a = ⊤ then 1 else a.toReal / (a.toReal - 1)) < b →
    ∃ C : ℝ, 0 < C ∧ ∀ g : E → ℂ, MemLp g a μ →
      let u := fun x : E => ∫ ξ, Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * g ξ ∂μ
      MemLp u (ENNReal.ofReal b) ∧
        eLpNorm u (ENNReal.ofReal b) volume ≤ ENNReal.ofReal C * eLpNorm g a μ) →
  ∀ n : ℕ, 2 ≤ n → ∀ S : Set (EuclideanSpace ℝ (Fin n)), Kakeya.IsKakeya S → dimH S = n

theorem main : H1 → H2 → H3 → H4 → OMA.R_Kakeya_kakeya_set_conjecture_R2.H2 := by
  intro ha hb hc hd N
  refine ⟨max N 2, le_max_left _ _, ?_⟩
  intro S hS
  exact (hd (hc (hb ha)) (max N 2) (le_max_right _ _) S hS).ge

end OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1
