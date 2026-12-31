import OMAReductions.R_mo_232291_R1
import Mathlib

namespace OMA.R_mo_232291_R1_H1_R1

open Filter Topology

/-- Renorming step (Lin–Lei–Sheng, `CoolRmal/norm-attainment`, Apache-2.0): any
infinite-dimensional separable reflexive real Banach space with the scalar-plus-compact property,
a scalar trace in the projective tensor product, and equivalent weakly UKK / weak-star UKK norms
admits an equivalent norm where every bounded operator attains its norm. -/
def H1 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X],
    ¬ FiniteDimensional ℝ X →
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) →
    (∀ T : X →L[ℝ] X, ∃ (c : ℝ) (K : X →L[ℝ] X),
      IsCompactOperator K ∧ T = c • ContinuousLinearMap.id ℝ X + K) →
    (∃ z ∈ (Submodule.span ℝ (Set.range fun p : X × StrongDual ℝ X =>
        p.2.comp (ContinuousLinearMap.apply ℝ X p.1))).topologicalClosure,
      z (ContinuousLinearMap.id ℝ X) = 1 ∧ ∀ K : X →L[ℝ] X, IsCompactOperator K → z K = 0) →
    (∃ ν : Seminorm ℝ X, (∃ C : ℝ, ∀ x, ‖x‖ ≤ ν x ∧ ν x ≤ C * ‖x‖) ∧
      ∀ s > 0, ∃ ρ > 0, ∀ (u : ℕ → X) u₀,
        (∀ f : StrongDual ℝ X, Tendsto (fun n => f (u n)) atTop (𝓝 (f u₀))) →
        (∀ n, ν (u n) ≤ 1) → (∀ n, s ≤ ν (u n - u₀)) → ν u₀ ≤ 1 - ρ) →
    (∃ ν : Seminorm ℝ (StrongDual ℝ X), (∃ C : ℝ, ∀ x, ‖x‖ ≤ ν x ∧ ν x ≤ C * ‖x‖) ∧
      ∀ s > 0, ∃ ρ > 0, ∀ (u : ℕ → StrongDual ℝ X) u₀,
        (∀ x : X, Tendsto (fun n => u n x) atTop (𝓝 (u₀ x))) →
        (∀ n, ν (u n) ≤ 1) → (∀ n, s ≤ ν (u n - u₀)) → ν u₀ ≤ 1 - ρ) →
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : X ≃L[ℝ] Y),
      ∀ T : Y →L[ℝ] Y, ∃ y : Y, ‖y‖ = 1 ∧ ‖T y‖ = ‖T‖

/-- Construction step: given the Walsh row-correlation data and the countable norming reflexivity
criterion, there exists an infinite-dimensional separable real Banach space satisfying the
hypotheses of `H1`. -/
def H2 : Prop :=
  (∃ T:ℕ, ∀ t₀≥T, ∃ (p:∀ t, Fin (8*4^t)→Fin (4^t)→ℝ) (q:∀ t, Fin (8*4^t)→Fin (4^(t+1))→ℝ),
    (∀ t i c, p t i c^2=1/4^t) ∧ (∀ t i c, q t i c^2=1/4^(t+1)) ∧
    (∀ t c c', ∑ i, p t i c*p t i c'=if c=c' then 8 else 0) ∧
    (∀ t c c', ∑ i, q t i c*q t i c'=if c=c' then 2 else 0) ∧
    (∀ t c c', ∑ i, p t i c*q t i c'=0) ∧
    (∀ t≥t₀, ∀ i i', i≠i'→|∑ c, p t i c*p t i' c|≤((4:ℝ)^t)^(-(1/4:ℝ))) ∧
    (∀ t≥t₀, ∀ i i', i≠i'→|∑ c, q t i c*q t i' c|≤((4:ℝ)^(t+1))^(-(1/4:ℝ))) ∧
    (∀ t≥t₀, ∀ i i', |∑ c, p (t+1) i c*q t i' c|≤((4:ℝ)^(t+1))^(-(1/4:ℝ)))) →
  (∀ (X:Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (V:Set (StrongDual ℝ X)),
    V.Countable → (∀ v∈V, ‖v‖≤1) → (∀ x ε, 0<ε→∃ v∈V, ‖x‖-ε≤‖v x‖) →
    (∀ u:ℕ→StrongDual ℝ X, (∀ n, u n∈V)→∃ (φ:ℕ→ℕ) (f:StrongDual ℝ X), StrictMono φ ∧
      ∀ Φ:StrongDual ℝ (StrongDual ℝ X), Tendsto (fun n=>Φ (u (φ n))) atTop (𝓝 (Φ f))) →
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) →
  ∃ (X:Type) (_:NormedAddCommGroup X) (_:NormedSpace ℝ X),
    CompleteSpace X ∧ TopologicalSpace.SeparableSpace X ∧ ¬FiniteDimensional ℝ X ∧
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) ∧
    (∀ T:X→L[ℝ] X, ∃ (c:ℝ) (K:X→L[ℝ] X), IsCompactOperator K ∧ T=c•ContinuousLinearMap.id ℝ X+K) ∧
    (∃ z∈(Submodule.span ℝ (Set.range fun p:X×StrongDual ℝ X=>
        p.2.comp (ContinuousLinearMap.apply ℝ X p.1))).topologicalClosure,
      z (ContinuousLinearMap.id ℝ X)=1 ∧ ∀ K:X→L[ℝ] X, IsCompactOperator K→z K=0) ∧
    (∃ ν:Seminorm ℝ X, (∃ C:ℝ, ∀ x, ‖x‖≤ν x∧ν x≤C*‖x‖) ∧
      ∀ s>0, ∃ ρ>0, ∀ (u:ℕ→X) u₀, (∀ f:StrongDual ℝ X, Tendsto (fun n=>f (u n)) atTop (𝓝 (f u₀)))→
        (∀ n, ν (u n)≤1)→(∀ n, s≤ν (u n-u₀))→ν u₀≤1-ρ) ∧
    (∃ ν:Seminorm ℝ (StrongDual ℝ X), (∃ C:ℝ, ∀ x, ‖x‖≤ν x∧ν x≤C*‖x‖) ∧
      ∀ s>0, ∃ ρ>0, ∀ (u:ℕ→StrongDual ℝ X) u₀, (∀ x:X, Tendsto (fun n=>u n x) atTop (𝓝 (u₀ x)))→
        (∀ n, ν (u n)≤1)→(∀ n, s≤ν (u n-u₀))→ν u₀≤1-ρ)

/-- Existence of Walsh row-correlation data on all sufficiently high levels. -/
def H3 : Prop :=
  ∃ T : ℕ, ∀ t₀ ≥ T,
    ∃ (p : ∀ t, Fin (8*4^t) → Fin (4^t) → ℝ) (q : ∀ t, Fin (8*4^t) → Fin (4^(t+1)) → ℝ),
    (∀ t i c, p t i c^2 = 1/4^t) ∧ (∀ t i c, q t i c^2 = 1/4^(t+1)) ∧
    (∀ t c c', ∑ i, p t i c * p t i c' = if c = c' then 8 else 0) ∧
    (∀ t c c', ∑ i, q t i c * q t i c' = if c = c' then 2 else 0) ∧
    (∀ t c c', ∑ i, p t i c * q t i c' = 0) ∧
    (∀ t ≥ t₀, ∀ i i', i ≠ i' → |∑ c, p t i c * p t i' c| ≤ ((4:ℝ)^t)^(-(1/4:ℝ))) ∧
    (∀ t ≥ t₀, ∀ i i', i ≠ i' → |∑ c, q t i c * q t i' c| ≤ ((4:ℝ)^(t+1))^(-(1/4:ℝ))) ∧
    (∀ t ≥ t₀, ∀ i i', |∑ c, p (t+1) i c * q t i' c| ≤ ((4:ℝ)^(t+1))^(-(1/4:ℝ)))

/-- Reflexivity criterion: a separable real Banach space normed by a countable set of norm-at-most-
one functionals whose sequences have weakly convergent subsequences in the dual is reflexive. -/
def H4 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (V : Set (StrongDual ℝ X)),
    V.Countable → (∀ v ∈ V, ‖v‖ ≤ 1) → (∀ x ε, 0 < ε → ∃ v ∈ V, ‖x‖ - ε ≤ ‖v x‖) →
    (∀ u : ℕ → StrongDual ℝ X, (∀ n, u n ∈ V) →
      ∃ (φ : ℕ → ℕ) (f : StrongDual ℝ X), StrictMono φ ∧
      ∀ Φ : StrongDual ℝ (StrongDual ℝ X), Tendsto (fun n => Φ (u (φ n))) atTop (𝓝 (Φ f))) →
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_232291_R1.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨X, normX, spaceX, hcompX, hsepX, hinfX, hrefl, hsc, htr, huk1, huk2⟩ := h2 h3 h4
  let : NormedAddCommGroup X := normX
  let : NormedSpace ℝ X := spaceX
  have : CompleteSpace X := hcompX
  have : TopologicalSpace.SeparableSpace X := hsepX
  obtain ⟨Y, normY, spaceY, e, hY⟩ := h1 X hinfX hrefl hsc htr huk1 huk2
  let : NormedAddCommGroup Y := normY
  let : NormedSpace ℝ Y := spaceY
  have hcompY : CompleteSpace Y := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
    have hcu : CauchySeq (fun n => e.symm (u n)) :=
      e.symm.lipschitz.uniformContinuous.comp_cauchySeq hu
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcu
    refine ⟨e x, ?_⟩
    have := (e.continuous.tendsto x).comp hx
    simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using this
  have hinfY : ¬ FiniteDimensional ℝ Y := fun h => by
    have := h
    exact hinfX e.symm.toLinearEquiv.finiteDimensional
  obtain ⟨u, hu, _⟩ := hY 0
  have : Nontrivial Y := ⟨⟨u, 0, fun h => by simp [h] at hu⟩⟩
  refine Or.inl ⟨Y, normY, spaceY, hcompY, hinfY, ?_, fun T _ => ?_⟩
  · exact OMA.R_mo_232291_R1.scalar_attainment_of_endomorphisms hY
  · obtain ⟨y, hy, he⟩ := hY T
    exact OMA.R_mo_232291_R1.normingFunctional_of_attains T hy he

end OMA.R_mo_232291_R1_H1_R1

section

/-!
# mo-232291.R1.H1.R1.H1 — Renorming theorem for norm-attaining operators

Adapted from Yongxi Lin, Yuhao Lei, and Jiayuan Sheng's Lean 4 formalization
`CoolRmal/norm-attainment` (Palomar Archive snapshot `e6dc4905242d`, December 2026):
https://github.com/PalomarArchive/CoolRmal--norm-attainment--e6dc4905242d

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Modifications from upstream (Lean 4.37.0-rc2 -> 4.33.1, module flattening):
- Stripped Lean 4.37 module keywords; added 4 `dite_eq_`/`ite_eq_` compat lemmas.
- Applied 18 minor Mathlib 4.33.1 API renamings (`continuous_subtype_val`, `WeakBilin.eval_continuous`, `UniformEquiv.isUniformEmbedding`, etc.).
- Added standalone wrapper proving `H1`.
-/

private theorem dite_eq_leftPart0 {α : Sort*} {c : Prop} [h : Decidable c] {t : c → α} {e : ¬c → α} (hc : c) :
    dite c t e = t hc := dif_pos hc
private theorem dite_eq_rightPart0 {α : Sort*} {c : Prop} [h : Decidable c] {t : c → α} {e : ¬c → α} (hc : ¬c) :
    dite c t e = e hc := dif_neg hc
private theorem ite_eq_leftPart0 {α : Sort*} {c : Prop} [h : Decidable c] {t e : α} (hc : c) :
    ite c t e = t := if_pos hc
private theorem ite_eq_rightPart0 {α : Sort*} {c : Prop} [h : Decidable c] {t e : α} (hc : ¬c) :
    ite c t e = e := if_neg hc
section
noncomputable section
open Filter Topology
namespace NormAttainmentPart0
variable (𝕜 : Type*) [RCLike 𝕜]
def IsReflexive (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)
def WeakTendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (u : ℕ → E) (x : E) :
    Prop :=
  ∀ f : StrongDual 𝕜 E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))
variable {𝕜}
def WeakStarTendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (u : ℕ → StrongDual 𝕜 E) (f : StrongDual 𝕜 E) : Prop :=
  ∀ x : E, Tendsto (fun n => u n x) atTop (𝓝 (f x))
def ev {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (x : X) (f : StrongDual 𝕜 X) :
    StrongDual 𝕜 (X →L[𝕜] X) :=
  f.comp (ContinuousLinearMap.apply 𝕜 X x)
variable (𝕜)
def projTensor (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    Submodule 𝕜 (StrongDual 𝕜 (X →L[𝕜] X)) :=
  (Submodule.span 𝕜 (Set.range fun p : X × StrongDual 𝕜 X => ev p.1 p.2)).topologicalClosure
def HasScalarTrace (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∃ z ∈ projTensor 𝕜 X, z (ContinuousLinearMap.id 𝕜 X) = 1 ∧
    ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0
def IsScalarPlusCompact (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ T : X →L[𝕜] X, ∃ (c : 𝕜) (K : X →L[𝕜] X),
    IsCompactOperator K ∧ T = c • ContinuousLinearMap.id 𝕜 X + K
variable {𝕜}
def IsUKK {E : Type*} [AddCommGroup E] (ν : E → ℝ) (conv : (ℕ → E) → E → Prop) : Prop :=
  ∀ s > 0, ∃ ρ > 0, ∀ (u : ℕ → E) (u₀ : E), conv u u₀ → (∀ n, ν (u n) ≤ 1) →
    (∀ n, s ≤ ν (u n - u₀)) → ν u₀ ≤ 1 - ρ
variable (𝕜)
def HasEquivUKKNorm (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (conv : (ℕ → E) → E → Prop) : Prop :=
  ∃ ν : Seminorm 𝕜 E, (∃ C : ℝ, ∀ x, ‖x‖ ≤ ν x ∧ ν x ≤ C * ‖x‖) ∧ IsUKK ν conv
end NormAttainmentPart0
end
section
noncomputable section
open Filter Topology
namespace NormAttainmentPart0
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
abbrev L2 (𝕜 : Type*) [RCLike 𝕜] : Type _ := lp (fun _ : ℕ => 𝕜) 2
variable (𝕜 X) in
theorem exists_separating_seq [TopologicalSpace.SeparableSpace X] :
    ∃ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) ∧ ∀ x, (∀ n, f n x = 0) → x = 0 := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq X
  choose f hf1 hfu using fun n => exists_dual_vector'' 𝕜 (u n)
  refine ⟨f, hf1, fun x hx => ?_⟩
  by_contra hx0
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  obtain ⟨n, hn⟩ := hu.exists_dist_lt x (show 0 < ‖x‖ / 3 by positivity)
  rw [dist_eq_norm] at hn
  have h1 : ‖f n (u n)‖ = ‖u n‖ := by rw [hfu n, RCLike.norm_ofReal, abs_norm]
  have h2 : ‖f n (x - u n)‖ ≤ ‖x - u n‖ := by
    calc ‖f n (x - u n)‖ ≤ ‖f n‖ * ‖x - u n‖ := (f n).le_opNorm _
      _ ≤ 1 * ‖x - u n‖ := mul_le_mul_of_nonneg_right (hf1 n) (norm_nonneg _)
      _ = ‖x - u n‖ := one_mul _
  have h3 : f n (u n) = -f n (x - u n) := by rw [map_sub, hx n]; ring
  have h4 : ‖u n‖ ≤ ‖x - u n‖ := by rw [← h1, h3, norm_neg]; exact h2
  have h5 : ‖x‖ ≤ ‖x - u n‖ + ‖u n‖ := by
    calc ‖x‖ = ‖(x - u n) + u n‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - u n‖ + ‖u n‖ := norm_add_le _ _
  linarith
namespace EmbPart0
variable (f : ℕ → StrongDual 𝕜 X)
def term (n : ℕ) : X →L[𝕜] L2 𝕜 :=
  (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) •
    (ContinuousLinearMap.toSpanSingleton 𝕜 (lp.single 2 n (1 : 𝕜))).comp (f n)
theorem term_apply (n : ℕ) (x : X) :
    term f n x = ((((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) * f n x) • lp.single 2 n (1 : 𝕜) := by
  rw [term, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_smul]
theorem norm_term_le (hf : ∀ n, ‖f n‖ ≤ 1) (n : ℕ) : ‖term f n‖ ≤ (1 / 2 : ℝ) ^ n := by
  have h1 : ‖ContinuousLinearMap.toSpanSingleton 𝕜
      (lp.single (E := fun _ : ℕ => 𝕜) 2 n (1 : 𝕜))‖ = 1 := by
    rw [ContinuousLinearMap.norm_toSpanSingleton, lp.norm_single (by norm_num), norm_one]
  have h2 : ‖(ContinuousLinearMap.toSpanSingleton 𝕜
      (lp.single (E := fun _ : ℕ => 𝕜) 2 n (1 : 𝕜))).comp (f n)‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by rw [h1, one_mul]; exact hf n)
  rw [term, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) h2
theorem summable_term (hf : ∀ n, ‖f n‖ ≤ 1) : Summable (term f) :=
  Summable.of_norm_bounded summable_geometric_two (norm_term_le f hf)
theorem isCompactOperator_term (n : ℕ) : IsCompactOperator (term f n) := by
  have h : IsCompactOperator ((ContinuousLinearMap.toSpanSingleton 𝕜
      (lp.single (E := fun _ : ℕ => 𝕜) 2 n (1 : 𝕜))) ∘ (f n)) :=
    (isCompactOperator_of_locallyCompactSpace_dom (f n)).clm_comp _
  exact h.smul ((((1 / 2 : ℝ) ^ n : ℝ) : 𝕜))
def emb : X →L[𝕜] L2 𝕜 := ∑' n, term f n
theorem isCompactOperator_emb (hf : ∀ n, ‖f n‖ ≤ 1) : IsCompactOperator (emb f) := by
  refine isCompactOperator_of_tendsto (summable_term f hf).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun N => ?_)
  induction N with
  | zero =>
    rw [Finset.sum_range_zero]
    exact isCompactOperator_zero
  | succ N ih =>
    rw [Finset.sum_range_succ]
    exact ih.add (isCompactOperator_term f N)
theorem emb_apply_coord (hf : ∀ n, ‖f n‖ ≤ 1) (x : X) (m : ℕ) :
    (emb f x : ℕ → 𝕜) m = (((1 / 2 : ℝ) ^ m : ℝ) : 𝕜) * f m x := by
  set Φ : (X →L[𝕜] L2 𝕜) →L[𝕜] 𝕜 :=
    (lp.evalCLM 𝕜 (fun _ : ℕ => 𝕜) 2 m).comp (ContinuousLinearMap.apply 𝕜 (L2 𝕜) x) with hΦ
  have hΦapp : ∀ A : X →L[𝕜] L2 𝕜, Φ A = (A x : ℕ → 𝕜) m := fun A => rfl
  have h1 := Φ.hasSum (summable_term f hf).hasSum
  have h2 : HasSum (fun n => Φ (term f n)) ((((1 / 2 : ℝ) ^ m : ℝ) : 𝕜) * f m x) := by
    convert hasSum_ite_eq m ((((1 / 2 : ℝ) ^ m : ℝ) : 𝕜) * f m x) using 1
    funext n
    rw [hΦapp, term_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul]
    rcases eq_or_ne n m with rfl | h
    · simp
    · simp [h, Ne.symm h]
  rw [← hΦapp]
  exact h1.unique h2
theorem injective_emb (hf : ∀ n, ‖f n‖ ≤ 1) (hsep : ∀ x, (∀ n, f n x = 0) → x = 0) :
    Function.Injective (emb f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine hsep x fun n => ?_
  have h := emb_apply_coord f hf x n
  rw [hx] at h
  have h0 : ((0 : L2 𝕜) : ℕ → 𝕜) n = 0 := rfl
  rw [h0] at h
  have hc : (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) ≠ 0 := by
    rw [Ne, RCLike.ofReal_eq_zero]
    positivity
  exact (mul_eq_zero.1 h.symm).resolve_left hc
end EmbPart0
variable (𝕜 X) in
theorem exists_compact_injective_l2 [TopologicalSpace.SeparableSpace X] :
    ∃ J : X →L[𝕜] L2 𝕜, IsCompactOperator J ∧ Function.Injective J := by
  obtain ⟨f, hf, hsep⟩ := exists_separating_seq 𝕜 X
  exact ⟨EmbPart0.emb f, EmbPart0.isCompactOperator_emb f hf, EmbPart0.injective_emb f hf hsep⟩
example : InnerProductSpace 𝕜 (L2 𝕜) := inferInstance
end NormAttainmentPart0
end
section
noncomputable section
open Filter Topology
namespace NormAttainmentPart0
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
theorem WeakTendsto.unique {u : ℕ → E} {x y : E} (hx : WeakTendsto 𝕜 u x)
    (hy : WeakTendsto 𝕜 u y) : x = y :=
  (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).2 fun f => tendsto_nhds_unique (hx f) (hy f)
theorem weakTendsto_of_tendsto {u : ℕ → E} {x : E} (h : Tendsto u atTop (𝓝 x)) :
    WeakTendsto 𝕜 u x :=
  fun f => (f.continuous.tendsto x).comp h
theorem WeakTendsto.comp_tendsto {u : ℕ → E} {x : E} (h : WeakTendsto 𝕜 u x) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : WeakTendsto 𝕜 (u ∘ φ) x :=
  fun f => (h f).comp hφ
theorem WeakTendsto.comp_strictMono {u : ℕ → E} {x : E} (h : WeakTendsto 𝕜 u x) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : WeakTendsto 𝕜 (u ∘ φ) x :=
  h.comp_tendsto hφ.tendsto_atTop
theorem norm_inclusionInDoubleDual (x : E) :
    ‖NormedSpace.inclusionInDoubleDual 𝕜 E x‖ = ‖x‖ :=
  (NormedSpace.inclusionInDoubleDualLi 𝕜).norm_map x
theorem WeakTendsto.exists_norm_le {u : ℕ → E} {x : E} (h : WeakTendsto 𝕜 u x) :
    ∃ C, ∀ n, ‖u n‖ ≤ C := by
  have hb : ∀ f : StrongDual 𝕜 E,
      ∃ C, ∀ n, ‖NormedSpace.inclusionInDoubleDual 𝕜 E (u n) f‖ ≤ C := fun f => by
    obtain ⟨C, hC⟩ := (h f).norm.bddAbove_range
    exact ⟨C, fun n => hC ⟨n, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hb
  exact ⟨C, fun n => by simpa only [norm_inclusionInDoubleDual] using hC n⟩
theorem WeakTendsto.norm_le_of_eventually_le {u : ℕ → E} {x : E} (h : WeakTendsto 𝕜 u x)
    {C : ℝ} (hC : ∀ᶠ n in atTop, ‖u n‖ ≤ C) : ‖x‖ ≤ C := by
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' 𝕜 x
  have hlim : Tendsto (fun n => ‖g (u n)‖) atTop (𝓝 ‖x‖) := by
    simpa [hgx] using (h g).norm
  refine le_of_tendsto hlim (hC.mono fun n hn => ?_)
  calc ‖g (u n)‖ ≤ ‖g‖ * ‖u n‖ := g.le_opNorm _
    _ ≤ 1 * ‖u n‖ := by gcongr
    _ ≤ C := by simpa using hn
theorem tendsto_of_isCompactOperator_of_weakTendsto {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {K : E →L[𝕜] F} (hK : IsCompactOperator K) {u : ℕ → E} {x : E}
    (h : WeakTendsto 𝕜 u x) : Tendsto (fun n => K (u n)) atTop (𝓝 (K x)) := by
  obtain ⟨C, hC⟩ := h.exists_norm_le
  obtain ⟨L, hL, hKL⟩ := hK.image_closedBall_subset_compact C
  have hmem : ∀ n, K (u n) ∈ L := fun n =>
    hKL ⟨u n, mem_closedBall_zero_iff.2 (hC n), rfl⟩
  have hw : WeakTendsto 𝕜 (fun n => K (u n)) (K x) := fun g => h (g.comp K)
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨y, -, ψ, hψ, hy⟩ := hL.tendsto_subseq fun n => hmem (ns n)
  have hyx : y = K x :=
    (weakTendsto_of_tendsto hy).unique ((hw.comp_tendsto hns).comp_strictMono hψ)
  exact ⟨ψ, hyx ▸ hy⟩
theorem weakTendsto_of_weakStarTendsto (hE : IsReflexive 𝕜 E) {u : ℕ → StrongDual 𝕜 E}
    {f : StrongDual 𝕜 E} (h : WeakStarTendsto u f) : WeakTendsto 𝕜 u f := by
  intro Φ
  obtain ⟨x, rfl⟩ := hE Φ
  exact h x
theorem exists_weakStarTendsto_subseq [TopologicalSpace.SeparableSpace E]
    {u : ℕ → StrongDual 𝕜 E} {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (f : StrongDual 𝕜 E), StrictMono φ ∧ WeakStarTendsto (u ∘ φ) f ∧
      ‖f‖ ≤ C := by
  obtain ⟨f, hf, φ, hφ, hlim⟩ := WeakDual.isSeqCompact_closedBall 𝕜 E (0 : StrongDual 𝕜 E) C
    (x := fun n => StrongDual.toWeakDual (u n)) fun n => by simpa using hu n
  refine ⟨φ, WeakDual.toStrongDual f, hφ, fun x => ?_, by simpa using hf⟩
  exact ((WeakBilin.eval_continuous (topDualPairing 𝕜 E) x).tendsto f).comp hlim
theorem exists_dual_forall_mem_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F)) {z : F} (hz : z ∉ S) :
    ∃ f : StrongDual 𝕜 F, (∀ y ∈ S, f y = 0) ∧ f z ≠ 0 := by
  have : IsClosed (S : Set F) := hS
  have hz' : S.mkQ z ≠ 0 := by simpa [Submodule.Quotient.mk_eq_zero] using hz
  obtain ⟨g, hg⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) hz'
  refine ⟨g.comp S.mkQL, fun y hy => ?_, hg⟩
  simp [(Submodule.Quotient.mk_eq_zero S).2 hy]
theorem separableSpace_of_separableSpace_dual {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [TopologicalSpace.SeparableSpace (StrongDual 𝕜 F)] :
    TopologicalSpace.SeparableSpace F := by
  obtain ⟨φ, hφ⟩ := TopologicalSpace.exists_dense_seq (StrongDual 𝕜 F)
  have hy : ∀ n, ∃ y : F, ‖y‖ ≤ 1 ∧ ‖φ n‖ / 2 ≤ ‖φ n y‖ := by
    intro n
    rcases eq_or_ne (φ n) 0 with h0 | h0
    · exact ⟨0, by simp, by simp [h0]⟩
    · obtain ⟨y, hy1, hy2⟩ := (φ n).exists_lt_apply_of_lt_opNorm
        (half_lt_self (norm_pos_iff.2 h0))
      exact ⟨y, hy1.le, hy2.le⟩
  choose y hy1 hy2 using hy
  let S := (Submodule.span 𝕜 (Set.range y)).topologicalClosure
  have hS : ∀ z, z ∈ S := by
    intro z
    by_contra hz
    obtain ⟨g, hgS, hgz⟩ :=
      exists_dual_forall_mem_eq_zero (Submodule.isClosed_topologicalClosure _) hz
    have hg : 0 < ‖g‖ := norm_pos_iff.2 fun h => hgz (by simp [h])
    obtain ⟨n, hn⟩ := hφ.exists_dist_lt g (by positivity : 0 < ‖g‖ / 4)
    rw [dist_eq_norm] at hn
    have hgy : g (y n) = 0 :=
      hgS _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩))
    have h1 : ‖φ n (y n)‖ ≤ ‖g‖ / 4 := by
      calc ‖φ n (y n)‖ = ‖(g - φ n) (y n)‖ := by simp [hgy]
        _ ≤ ‖g - φ n‖ * ‖y n‖ := (g - φ n).le_opNorm _
        _ ≤ ‖g‖ / 4 * 1 := by gcongr; exact hy1 n
        _ = ‖g‖ / 4 := by ring
    have h2 : ‖g‖ - ‖φ n‖ ≤ ‖g - φ n‖ := norm_sub_norm_le g (φ n)
    linarith [hy2 n]
  have hsep : TopologicalSpace.IsSeparable (S : Set F) := by
    rw [Submodule.topologicalClosure_coe]
    exact (TopologicalSpace.IsSeparable.span (R := 𝕜)
      (Set.countable_range y).isSeparable).closure
  rw [← TopologicalSpace.isSeparable_univ_iff]
  convert hsep
  exact (Set.eq_univ_of_forall hS).symm
theorem separableSpace_dual_of_isReflexive [TopologicalSpace.SeparableSpace E]
    (hE : IsReflexive 𝕜 E) : TopologicalSpace.SeparableSpace (StrongDual 𝕜 E) := by
  have : TopologicalSpace.SeparableSpace (StrongDual 𝕜 (StrongDual 𝕜 E)) :=
    hE.denseRange.separableSpace (NormedSpace.inclusionInDoubleDual 𝕜 E).continuous
  exact separableSpace_of_separableSpace_dual (𝕜 := 𝕜)
theorem exists_weakTendsto_subseq [TopologicalSpace.SeparableSpace E] (hE : IsReflexive 𝕜 E)
    {u : ℕ → E} {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (x : E), StrictMono φ ∧ WeakTendsto 𝕜 (u ∘ φ) x ∧ ‖x‖ ≤ C := by
  have := separableSpace_dual_of_isReflexive hE
  obtain ⟨φ, Φ, hφ, hlim, hΦ⟩ := exists_weakStarTendsto_subseq (E := StrongDual 𝕜 E)
    (u := fun n => NormedSpace.inclusionInDoubleDual 𝕜 E (u n)) (C := C)
    fun n => by rw [norm_inclusionInDoubleDual]; exact hu n
  obtain ⟨x, rfl⟩ := hE Φ
  exact ⟨φ, x, hφ, fun f => hlim f, by rwa [norm_inclusionInDoubleDual] at hΦ⟩
theorem IsReflexive.dual (hE : IsReflexive 𝕜 E) : IsReflexive 𝕜 (StrongDual 𝕜 E) := by
  intro Φ
  refine ⟨Φ.comp (NormedSpace.inclusionInDoubleDual 𝕜 E), ?_⟩
  ext Ψ
  obtain ⟨x, rfl⟩ := hE Ψ
  rfl
theorem IsReflexive.of_dual [CompleteSpace E] (h : IsReflexive 𝕜 (StrongDual 𝕜 E)) :
    IsReflexive 𝕜 E := by
  intro Ψ₀
  by_contra hΨ₀
  push Not at hΨ₀
  set J := NormedSpace.inclusionInDoubleDual 𝕜 E
  let S : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) :=
    LinearMap.range (J : E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E))
  have hz : Ψ₀ ∉ S := by
    rintro ⟨x, hx⟩
    exact hΨ₀ x hx
  obtain ⟨Θ, hΘS, hΘ⟩ := @exists_dual_forall_mem_eq_zero 𝕜 _ (StrongDual 𝕜 (StrongDual 𝕜 E)) _ _
    S (NormedSpace.inclusionInDoubleDualLi 𝕜).isometry.isUniformInducing.isComplete_range.isClosed
    Ψ₀ hz
  obtain ⟨f, rfl⟩ := h Θ
  have hf : f = 0 := by
    ext x
    simpa [J] using hΘS (J x) ⟨x, rfl⟩
  exact hΘ (by simp [hf])
theorem exists_unit_weakTendsto_zero [TopologicalSpace.SeparableSpace E] (hE : IsReflexive 𝕜 E)
    (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ u : ℕ → E, (∀ n, ‖u n‖ = 1) ∧ WeakTendsto 𝕜 u 0 := by
  obtain ⟨R, f, -, hfR, hsep⟩ := exists_seq_norm_le_one_le_norm_sub (𝕜 := 𝕜) hinf
  obtain ⟨φ, x, hφ, hx, -⟩ := exists_weakTendsto_subseq hE hfR
  set d : ℕ → E := fun n => f (φ (n + 1)) - f (φ n)
  have hd1 : ∀ n, 1 ≤ ‖d n‖ := fun n => hsep (hφ.injective.ne (Nat.succ_ne_self n))
  have hd0 : ∀ n, d n ≠ 0 := fun n h => by
    have := hd1 n
    rw [h, norm_zero] at this
    linarith
  have hdw : ∀ g : StrongDual 𝕜 E, Tendsto (fun n => g (d n)) atTop (𝓝 0) := by
    intro g
    have h1 : Tendsto (fun n => g (f (φ (n + 1)))) atTop (𝓝 (g x)) :=
      (hx g).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => g (f (φ n))) atTop (𝓝 (g x)) := hx g
    simpa [d] using h1.sub h2
  refine ⟨fun n => (‖d n‖⁻¹ : 𝕜) • d n, fun n => norm_smul_inv_norm (hd0 n), fun g => ?_⟩
  rw [map_zero]
  refine squeeze_zero_norm (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 (hdw g))
  rw [map_smul, smul_eq_mul, norm_mul]
  have hle : ‖(‖d n‖⁻¹ : 𝕜)‖ ≤ 1 := by
    rw [norm_inv, RCLike.norm_ofReal, abs_norm]
    exact inv_le_one_of_one_le₀ (hd1 n)
  calc ‖(‖d n‖⁻¹ : 𝕜)‖ * ‖g (d n)‖ ≤ 1 * ‖g (d n)‖ := by gcongr
    _ = ‖g (d n)‖ := one_mul _
theorem exists_convexCombination_norm_lt {u : ℕ → E} (h : WeakTendsto 𝕜 u 0) (N : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (s : Finset ℕ) (w : ℕ → ℝ), (∀ n ∈ s, N ≤ n) ∧ (∀ n ∈ s, 0 ≤ w n) ∧
      ∑ n ∈ s, w n = 1 ∧ ‖∑ n ∈ s, ((w n : ℝ) : 𝕜) • u n‖ < ε := by
  let _ : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  have _ : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
  by_contra hcon
  push Not at hcon
  set v : ℕ → E := fun k => u (k + N)
  have hdisj : Disjoint (Metric.ball (0 : E) ε) (convexHull ℝ (Set.range v)) := by
    rw [Set.disjoint_left]
    intro y hy hyA
    rw [convexHull_range_eq_exists_affineCombination] at hyA
    obtain ⟨s, w, hw0, hw1, rfl⟩ := hyA
    rw [Finset.affineCombination_eq_linear_combination s v w hw1, mem_ball_zero_iff] at hy
    have key := hcon (s.map (addRightEmbedding N)) (fun n => w (n - N))
      (by simp) (by simpa using hw0) (by simpa using hw1)
    simp only [Finset.sum_map, addRightEmbedding_apply, add_tsub_cancel_right] at key
    simp only [v, RCLike.real_smul_eq_coe_smul (K := 𝕜)] at hy
    linarith
  obtain ⟨g, c, hg1, hg2⟩ := RCLike.geometric_hahn_banach_open (𝕜 := 𝕜) (convex_ball 0 ε)
    Metric.isOpen_ball (convex_convexHull ℝ _) hdisj
  have hc : 0 < c := by simpa using hg1 0 (Metric.mem_ball_self hε)
  have hle : ∀ k, c ≤ RCLike.re (g (u (k + N))) := fun k =>
    hg2 _ (subset_convexHull ℝ _ ⟨k, rfl⟩)
  have hlim : Tendsto (fun k => RCLike.re (g (u (k + N)))) atTop (𝓝 0) := by
    have := (RCLike.continuous_re.tendsto _).comp ((h g).comp (tendsto_add_atTop_nat N))
    simpa [Function.comp_def] using this
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hc)).exists
  exact absurd (hle k) (not_le.2 hk)
theorem isCompact_closedBall_weakSpace (hE : IsReflexive 𝕜 E) :
    IsCompact (toWeakSpace 𝕜 E '' Metric.closedBall (0 : E) 1) := by
  have hK := WeakDual.isCompact_closedBall (𝕜 := 𝕜) (E := StrongDual 𝕜 E) 0 1
  have hrange : WeakDual.toStrongDual ⁻¹' Metric.closedBall
      (0 : StrongDual 𝕜 (StrongDual 𝕜 E)) 1 ⊆
        Set.range (NormedSpace.inclusionInDoubleDualWeak 𝕜 E) := by
    intro Φ _
    obtain ⟨x, hx⟩ := hE (WeakDual.toStrongDual Φ)
    exact ⟨toWeakSpace 𝕜 E x, hx⟩
  have hc := (NormedSpace.isEmbedding_inclusionInDoubleDualWeak 𝕜 E).isInducing.isCompact_preimage'
    hK hrange
  have key : ∀ w : WeakSpace 𝕜 E,
      ‖WeakDual.toStrongDual (NormedSpace.inclusionInDoubleDualWeak 𝕜 E w)‖ =
        ‖(toWeakSpace 𝕜 E).symm w‖ :=
    fun w => norm_inclusionInDoubleDual ((toWeakSpace 𝕜 E).symm w)
  convert hc using 1
  ext w
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, Set.mem_image]
  rw [key]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hw
    exact ⟨(toWeakSpace 𝕜 E).symm w, hw, by simp⟩
end NormAttainmentPart0
end
section
noncomputable section
open Filter Topology
namespace NormAttainmentPart0
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
section Weak
variable {u v : ℕ → E} {x y : E}
theorem WeakTendsto.const (x : E) : WeakTendsto 𝕜 (fun _ : ℕ => x) x :=
  fun _ => tendsto_const_nhds
theorem WeakTendsto.add (hu : WeakTendsto 𝕜 u x) (hv : WeakTendsto 𝕜 v y) :
    WeakTendsto 𝕜 (fun n => u n + v n) (x + y) := fun f => by
  simpa only [map_add] using (hu f).add (hv f)
theorem WeakTendsto.neg (hu : WeakTendsto 𝕜 u x) : WeakTendsto 𝕜 (fun n => -u n) (-x) :=
  fun f => by simpa only [map_neg] using (hu f).neg
theorem WeakTendsto.sub (hu : WeakTendsto 𝕜 u x) (hv : WeakTendsto 𝕜 v y) :
    WeakTendsto 𝕜 (fun n => u n - v n) (x - y) := fun f => by
  simpa only [map_sub] using (hu f).sub (hv f)
theorem WeakTendsto.smul {c : ℕ → 𝕜} {c₀ : 𝕜} (hc : Tendsto c atTop (𝓝 c₀))
    (hu : WeakTendsto 𝕜 u x) : WeakTendsto 𝕜 (fun n => c n • u n) (c₀ • x) := fun f => by
  simpa only [map_smul, smul_eq_mul] using hc.mul (hu f)
theorem WeakTendsto.const_smul (hu : WeakTendsto 𝕜 u x) (c : 𝕜) :
    WeakTendsto 𝕜 (fun n => c • u n) (c • x) :=
  hu.smul tendsto_const_nhds
theorem WeakTendsto.smul_zero_of_bounded {c : ℕ → 𝕜} {A : ℝ} (hc : ∀ n, ‖c n‖ ≤ A)
    (hu : WeakTendsto 𝕜 u 0) : WeakTendsto 𝕜 (fun n => c n • u n) 0 := fun f => by
  have h := hu f
  rw [map_zero] at h ⊢
  simp only [map_smul, smul_eq_mul]
  exact isBoundedUnder_le_mul_tendsto_zero ⟨A, eventually_map.2 (Eventually.of_forall hc)⟩ h
theorem WeakTendsto.map {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F)
    (hu : WeakTendsto 𝕜 u x) : WeakTendsto 𝕜 (fun n => T (u n)) (T x) :=
  fun f => hu (f.comp T)
theorem weakTendsto_sub_iff : WeakTendsto 𝕜 u x ↔ WeakTendsto 𝕜 (fun n => u n - x) 0 := by
  constructor
  · intro h
    simpa using h.sub (WeakTendsto.const x)
  · intro h
    simpa using h.add (WeakTendsto.const x)
theorem WeakTendsto.shift (hu : WeakTendsto 𝕜 u x) (k : ℕ) :
    WeakTendsto 𝕜 (fun n => u (n + k)) x :=
  fun f => (tendsto_add_atTop_iff_nat (f := fun n => f (u n)) k).2 (hu f)
theorem WeakTendsto.of_tendsto_of_eq {u : ℕ → E} {x : E} (h : Tendsto u atTop (𝓝 x)) :
    WeakTendsto 𝕜 u x :=
  weakTendsto_of_tendsto h
end Weak
section WeakStar
variable {u v : ℕ → StrongDual 𝕜 E} {f g : StrongDual 𝕜 E}
theorem WeakStarTendsto.const (f : StrongDual 𝕜 E) : WeakStarTendsto (fun _ : ℕ => f) f :=
  fun _ => tendsto_const_nhds
theorem WeakStarTendsto.add (hu : WeakStarTendsto u f) (hv : WeakStarTendsto v g) :
    WeakStarTendsto (fun n => u n + v n) (f + g) := fun x => by
  simpa using (hu x).add (hv x)
theorem WeakStarTendsto.sub (hu : WeakStarTendsto u f) (hv : WeakStarTendsto v g) :
    WeakStarTendsto (fun n => u n - v n) (f - g) := fun x => by
  simpa using (hu x).sub (hv x)
theorem WeakStarTendsto.smul {c : ℕ → 𝕜} {c₀ : 𝕜} (hc : Tendsto c atTop (𝓝 c₀))
    (hu : WeakStarTendsto u f) : WeakStarTendsto (fun n => c n • u n) (c₀ • f) := fun x => by
  simpa using hc.mul (hu x)
theorem WeakStarTendsto.const_smul (hu : WeakStarTendsto u f) (c : 𝕜) :
    WeakStarTendsto (fun n => c • u n) (c • f) :=
  hu.smul tendsto_const_nhds
theorem WeakStarTendsto.comp_strictMono (hu : WeakStarTendsto u f) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : WeakStarTendsto (u ∘ φ) f :=
  fun x => (hu x).comp hφ.tendsto_atTop
theorem WeakStarTendsto.shift (hu : WeakStarTendsto u f) (k : ℕ) :
    WeakStarTendsto (fun n => u (n + k)) f :=
  fun x => (tendsto_add_atTop_iff_nat (f := fun n => u n x) k).2 (hu x)
theorem WeakStarTendsto.comp_right (hu : WeakStarTendsto u f) (T : E →L[𝕜] E) :
    WeakStarTendsto (fun n => (u n).comp T) (f.comp T) :=
  fun x => hu (T x)
end WeakStar
theorem Submodule.mem_of_weakTendsto (F : Submodule 𝕜 E) (hF : IsClosed (F : Set E))
    {u : ℕ → E} {x : E} (hu : ∀ n, u n ∈ F) (h : WeakTendsto 𝕜 u x) : x ∈ F := by
  by_contra hx
  have : IsClosed (F : Set E) := hF
  have hne : (F.mkQL x : E ⧸ F) ≠ 0 := by
    rw [Submodule.mkQL_apply, Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    exact hx
  obtain ⟨g, hg⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) hne
  have hlim := h (g.comp F.mkQL)
  have h0 : ∀ n, (g.comp F.mkQL) (u n) = 0 := fun n => by
    rw [ContinuousLinearMap.comp_apply, Submodule.mkQL_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero F).2 (hu n), map_zero]
  simp only [h0] at hlim
  exact hg (tendsto_nhds_unique hlim tendsto_const_nhds)
end NormAttainmentPart0
end
section
noncomputable section
open Filter Topology
namespace NormAttainmentPart0
structure EquivNormPart0 (𝕜 : Type*) [RCLike 𝕜] (E : Type*) [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] where
  toSeminorm : Seminorm 𝕜 E
  exists_bounds' : ∃ c C : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ toSeminorm x ∧ toSeminorm x ≤ C * ‖x‖
namespace EquivNormPart0
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
instance : FunLike (EquivNormPart0 𝕜 E) E ℝ where
  coe N := N.toSeminorm
  coe_injective N M h := by
    cases N; cases M; congr; exact DFunLike.coe_injective h
instance : SeminormClass (EquivNormPart0 𝕜 E) 𝕜 E where
  map_zero N := map_zero N.toSeminorm
  map_add_le_add N := map_add_le_add N.toSeminorm
  map_neg_eq_map N := map_neg_eq_map N.toSeminorm
  map_smul_eq_mul N := map_smul_eq_mul N.toSeminorm
theorem ext {N M : EquivNormPart0 𝕜 E} (h : ∀ x, N x = M x) : N = M := DFunLike.ext _ _ h
@[simp] theorem coe_toSeminorm (N : EquivNormPart0 𝕜 E) : ⇑N.toSeminorm = N := rfl
def ofBounds (p : Seminorm 𝕜 E) (c C : ℝ) (hc : 0 < c) (h₁ : ∀ x, c * ‖x‖ ≤ p x)
    (h₂ : ∀ x, p x ≤ C * ‖x‖) : EquivNormPart0 𝕜 E :=
  ⟨p, c, C, hc, fun x => ⟨h₁ x, h₂ x⟩⟩
@[simp] theorem ofBounds_apply (p : Seminorm 𝕜 E) (c C : ℝ) (hc : 0 < c)
    (h₁ : ∀ x, c * ‖x‖ ≤ p x) (h₂ : ∀ x, p x ≤ C * ‖x‖) (x : E) :
    ofBounds p c C hc h₁ h₂ x = p x := rfl
variable (𝕜 E) in
def ref : EquivNormPart0 𝕜 E :=
  ofBounds (normSeminorm 𝕜 E) 1 1 one_pos (fun x => by simp) (fun x => by simp)
@[simp] theorem ref_apply (x : E) : ref 𝕜 E x = ‖x‖ := rfl
variable (N : EquivNormPart0 𝕜 E)
def lower : ℝ := N.exists_bounds'.choose
def upper : ℝ := max 1 N.exists_bounds'.choose_spec.choose
theorem lower_pos : 0 < N.lower := N.exists_bounds'.choose_spec.choose_spec.1
theorem upper_pos : 0 < N.upper := lt_of_lt_of_le one_pos (le_max_left _ _)
theorem lower_mul_le (x : E) : N.lower * ‖x‖ ≤ N x :=
  (N.exists_bounds'.choose_spec.choose_spec.2 x).1
theorem le_upper_mul (x : E) : N x ≤ N.upper * ‖x‖ :=
  (N.exists_bounds'.choose_spec.choose_spec.2 x).2.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x))
theorem norm_le_mul (x : E) : ‖x‖ ≤ N.lower⁻¹ * N x := by
  rw [le_inv_mul_iff₀ N.lower_pos]
  exact N.lower_mul_le x
theorem nonneg (x : E) : 0 ≤ N x := apply_nonneg N x
theorem eq_zero_iff {x : E} : N x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  have := N.lower_mul_le x
  rw [h] at this
  exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right this N.lower_pos)
    (norm_nonneg x))
theorem pos_of_ne_zero {x : E} (hx : x ≠ 0) : 0 < N x :=
  lt_of_le_of_ne (N.nonneg x) (fun h => hx (N.eq_zero_iff.1 h.symm))
theorem apply_ofReal_smul {r : ℝ} (hr : 0 ≤ r) (x : E) : N ((r : 𝕜) • x) = r * N x := by
  rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_nonneg hr]
theorem map_sub_rev (x y : E) : N (x - y) = N (y - x) := by
  rw [← map_neg_eq_map N, neg_sub]
theorem abs_sub_le (x y : E) : |N x - N y| ≤ N (x - y) := by
  rw [abs_sub_le_iff]
  constructor
  · simpa using map_add_le_add N (x - y) y
  · have := map_add_le_add N (y - x) x
    rw [sub_add_cancel, N.map_sub_rev] at this
    linarith
def Space (_N : EquivNormPart0 𝕜 E) : Type _ := E
instance : AddCommGroup N.Space := inferInstanceAs (AddCommGroup E)
instance : Module 𝕜 N.Space := inferInstanceAs (Module 𝕜 E)
def toAddGroupNorm : AddGroupNorm N.Space where
  toFun := N
  map_zero' := map_zero N
  add_le' := map_add_le_add N
  neg' := map_neg_eq_map N
  eq_zero_of_map_eq_zero' _ h := N.eq_zero_iff.1 h
instance : NormedAddCommGroup N.Space := N.toAddGroupNorm.toNormedAddCommGroup
instance : NormedSpace 𝕜 N.Space where
  norm_smul_le a x := (map_smul_eq_mul N a x).le
def equivₗ : E ≃ₗ[𝕜] N.Space where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
def equiv : E ≃L[𝕜] N.Space :=
  N.equivₗ.toContinuousLinearEquivOfBounds N.upper N.lower⁻¹ (fun x => N.le_upper_mul x)
    (fun x => N.norm_le_mul x)
@[simp] theorem norm_equiv (x : E) : ‖N.equiv x‖ = N x := rfl
@[simp] theorem apply_equiv_symm (y : N.Space) : N (N.equiv.symm y) = ‖y‖ := rfl
@[simp] theorem equiv_symm_equiv (x : E) : N.equiv.symm (N.equiv x) = x := rfl
@[simp] theorem equiv_equiv_symm (y : N.Space) : N.equiv (N.equiv.symm y) = y := rfl
theorem continuous : Continuous N := continuous_norm.comp N.equiv.continuous
instance [CompleteSpace E] : CompleteSpace N.Space :=
  (completeSpace_congr (e := N.equiv.toEquiv)
    (UniformEquiv.isUniformEmbedding
      ⟨N.equiv.toEquiv, N.equiv.toContinuousLinearMap.uniformContinuous,
        N.equiv.symm.toContinuousLinearMap.uniformContinuous⟩)).mp inferInstance
theorem tendsto_zero_of_tendsto_zero {u : ℕ → E} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => N (u n)) atTop (𝓝 0) := by
  have := (N.continuous.tendsto 0).comp hu
  rw [map_zero] at this
  exact this
theorem tendsto_of_tendsto {u : ℕ → E} {x : E} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => N (u n)) atTop (𝓝 (N x)) :=
  (N.continuous.tendsto x).comp hu
theorem le_of_weakTendsto {u : ℕ → E} {x : E} (h : WeakTendsto 𝕜 u x) {C : ℝ}
    (hC : ∀ᶠ n in atTop, N (u n) ≤ C) : N x ≤ C := by
  have h' : WeakTendsto 𝕜 (fun n => N.equiv (u n)) (N.equiv x) :=
    h.map N.equiv.toContinuousLinearMap
  exact h'.norm_le_of_eventually_le hC
theorem le_of_weakTendsto_of_tendsto {u : ℕ → E} {x : E} (h : WeakTendsto 𝕜 u x) {a : ℝ}
    (ha : Tendsto (fun n => N (u n)) atTop (𝓝 a)) : N x ≤ a := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have : N x ≤ a + ε / 2 :=
    N.le_of_weakTendsto h ((ha.eventually (gt_mem_nhds (by linarith : a < a + ε / 2))).mono
      fun _ h => h.le)
  linarith
end EquivNormPart0
end NormAttainmentPart0
end
section
noncomputable section
open Filter Topology Real
namespace NormAttainmentPart0
theorem abs_log_sub_log_le_iff {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |log a - log b| ≤ t ↔ a ≤ exp t * b ∧ b ≤ exp t * a := by
  rw [abs_sub_le_iff]
  have h1 : log a - log b ≤ t ↔ a ≤ exp t * b := by
    rw [sub_le_iff_le_add, ← log_exp t, ← log_mul (exp_pos t).ne' hb.ne',
      log_le_log_iff ha (mul_pos (exp_pos t) hb), log_exp]
  have h2 : log b - log a ≤ t ↔ b ≤ exp t * a := by
    rw [sub_le_iff_le_add, ← log_exp t, ← log_mul (exp_pos t).ne' ha.ne',
      log_le_log_iff hb (mul_pos (exp_pos t) ha), log_exp]
  rw [h1, h2]
namespace EquivNormPart0
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
theorem ratio_mem (N : EquivNormPart0 𝕜 E) {x : E} (hx : x ≠ 0) :
    N.lower ≤ N x / ‖x‖ ∧ N x / ‖x‖ ≤ N.upper := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  exact ⟨(le_div_iff₀ hn).2 (N.lower_mul_le x), (div_le_iff₀ hn).2 (N.le_upper_mul x)⟩
theorem ratio_pos (N : EquivNormPart0 𝕜 E) {x : E} (hx : x ≠ 0) : 0 < N x / ‖x‖ :=
  div_pos (N.pos_of_ne_zero hx) (norm_pos_iff.2 hx)
def logRatio (N : EquivNormPart0 𝕜 E) : BoundedContinuousFunction {x : E // x ≠ 0} ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => log (N x / ‖(x : E)‖))
    (by
      refine continuousOn_log.comp_continuous
        ((N.continuous.comp continuous_subtype_val).div
          (continuous_norm.comp continuous_subtype_val) fun x => norm_ne_zero_iff.2 x.2)
        fun x => ?_
      exact (N.ratio_pos x.2).ne')
    (max |log N.lower| |log N.upper|)
    (by
      intro x
      have h := N.ratio_mem x.2
      rw [Real.norm_eq_abs, abs_le]
      have h1 := log_le_log N.lower_pos h.1
      have h2 := log_le_log (N.ratio_pos x.2) h.2
      constructor
      · have := neg_abs_le (log N.lower)
        have := le_max_left |log N.lower| |log N.upper|
        linarith
      · have := le_abs_self (log N.upper)
        have := le_max_right |log N.lower| |log N.upper|
        linarith)
theorem logRatio_apply (N : EquivNormPart0 𝕜 E) (x : {x : E // x ≠ 0}) :
    N.logRatio x = log (N x / ‖(x : E)‖) := rfl
theorem logRatio_injective : Function.Injective (logRatio : EquivNormPart0 𝕜 E → _) := by
  intro N M h
  apply EquivNormPart0.ext; intro x
  by_cases hx : x = 0
  · simp [hx]
  have := congrArg (fun g => g ⟨x, hx⟩) h
  simp only [logRatio_apply] at this
  have h' := log_injOn_pos (Set.mem_Ioi.2 (N.ratio_pos hx)) (Set.mem_Ioi.2 (M.ratio_pos hx)) this
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  field_simp at h'
  exact h'
instance : MetricSpace (EquivNormPart0 𝕜 E) :=
  MetricSpace.induced logRatio logRatio_injective inferInstance
theorem dist_def (N M : EquivNormPart0 𝕜 E) : dist N M = dist N.logRatio M.logRatio := rfl
theorem isometry_logRatio : Isometry (logRatio : EquivNormPart0 𝕜 E → _) :=
  Isometry.of_dist_eq fun _ _ => rfl
theorem dist_le_iff {N M : EquivNormPart0 𝕜 E} {t : ℝ} (ht : 0 ≤ t) :
    dist N M ≤ t ↔ ∀ x, N x ≤ exp t * M x ∧ M x ≤ exp t * N x := by
  rw [dist_def, BoundedContinuousFunction.dist_le ht]
  constructor
  · intro h x
    by_cases hx : x = 0
    · simp [hx]
    have := h ⟨x, hx⟩
    rw [Real.dist_eq, logRatio_apply, logRatio_apply,
      log_div (N.pos_of_ne_zero hx).ne' (norm_ne_zero_iff.2 hx),
      log_div (M.pos_of_ne_zero hx).ne' (norm_ne_zero_iff.2 hx), sub_sub_sub_cancel_right] at this
    exact (abs_log_sub_log_le_iff (N.pos_of_ne_zero hx) (M.pos_of_ne_zero hx)).1 this
  · intro h x
    rw [Real.dist_eq, logRatio_apply, logRatio_apply,
      log_div (N.pos_of_ne_zero x.2).ne' (norm_ne_zero_iff.2 x.2),
      log_div (M.pos_of_ne_zero x.2).ne' (norm_ne_zero_iff.2 x.2), sub_sub_sub_cancel_right]
    exact (abs_log_sub_log_le_iff (N.pos_of_ne_zero x.2) (M.pos_of_ne_zero x.2)).2 (h x)
theorem le_exp_dist_mul (N M : EquivNormPart0 𝕜 E) (x : E) : N x ≤ exp (dist N M) * M x :=
  ((dist_le_iff dist_nonneg).1 le_rfl x).1
theorem le_exp_mul_of_dist_le {N M : EquivNormPart0 𝕜 E} {t : ℝ} (h : dist N M ≤ t) (x : E) :
    N x ≤ exp t * M x :=
  (N.le_exp_dist_mul M x).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.2 h) (M.nonneg x))
theorem le_exp_mul_of_dist_le' {N M : EquivNormPart0 𝕜 E} {t : ℝ} (h : dist N M ≤ t) (x : E) :
    M x ≤ exp t * N x :=
  le_exp_mul_of_dist_le (by rwa [dist_comm]) x
theorem le_exp_mul_of_dist_lt {N M : EquivNormPart0 𝕜 E} {t : ℝ} (h : dist N M < t) (x : E) :
    N x ≤ exp t * M x :=
  le_exp_mul_of_dist_le h.le x
theorem le_exp_mul_of_dist_lt' {N M : EquivNormPart0 𝕜 E} {t : ℝ} (h : dist N M < t) (x : E) :
    M x ≤ exp t * N x :=
  le_exp_mul_of_dist_le' h.le x
theorem dist_le_log_of_le {N M : EquivNormPart0 𝕜 E} {K : ℝ} (hK : 1 ≤ K) (h₁ : ∀ x, M x ≤ N x)
    (h₂ : ∀ x, N x ≤ K * M x) : dist N M ≤ log K := by
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  rw [dist_le_iff (log_nonneg hK), exp_log hK0]
  intro x
  refine ⟨h₂ x, (h₁ x).trans ?_⟩
  exact le_mul_of_one_le_left (N.nonneg x) hK
theorem isClosed_range_logRatio : IsClosed (Set.range (logRatio : EquivNormPart0 𝕜 E → _)) := by
  classical
  refine isClosed_of_closure_subset fun g hg => ?_
  obtain ⟨Ns, hNs, hlim⟩ := mem_closure_iff_seq_limit.1 hg
  choose N hN using hNs
  set p : E → ℝ := fun x => if hx : x = 0 then 0 else ‖x‖ * exp (g ⟨x, hx⟩) with hp
  have hpt : ∀ x, Tendsto (fun n => N n x) atTop (𝓝 (p x)) := by
    intro x
    by_cases hx : x = 0
    · simp [hp, hx]
    have h1 : Tendsto (fun n => Ns n ⟨x, hx⟩) atTop (𝓝 (g ⟨x, hx⟩)) :=
      ((BoundedContinuousFunction.lipschitz_eval_const
        (⟨x, hx⟩ : {x : E // x ≠ 0})).continuous.tendsto g).comp hlim
    have h2 : Tendsto (fun n => ‖x‖ * exp (Ns n ⟨x, hx⟩)) atTop (𝓝 (‖x‖ * exp (g ⟨x, hx⟩))) :=
      ((continuous_exp.tendsto _).comp h1).const_mul _
    have h3 : ∀ n, ‖x‖ * exp (Ns n ⟨x, hx⟩) = N n x := by
      intro n
      rw [← hN n, logRatio_apply, exp_log ((N n).ratio_pos hx)]
      field_simp
    simp only [h3] at h2
    simpa [hp, hx] using h2
  have hadd : ∀ x y, p (x + y) ≤ p x + p y := fun x y =>
    le_of_tendsto_of_tendsto' (hpt (x + y)) ((hpt x).add (hpt y))
      fun n => map_add_le_add (N n) x y
  have hsmul : ∀ (a : 𝕜) (x : E), p (a • x) = ‖a‖ * p x := fun a x =>
    tendsto_nhds_unique (hpt (a • x)) (by
      simpa only [map_smul_eq_mul] using (hpt x).const_mul ‖a‖)
  let P : Seminorm 𝕜 E := Seminorm.of p hadd hsmul
  have hP : ∀ x, P x = p x := fun x => rfl
  have hbound : ∀ x (hx : x ≠ 0), |g ⟨x, hx⟩| ≤ ‖g‖ := fun x hx => by
    simpa [Real.norm_eq_abs] using g.norm_coe_le_norm ⟨x, hx⟩
  have hlow : ∀ x, exp (-‖g‖) * ‖x‖ ≤ P x := by
    intro x
    by_cases hx : x = 0
    · simp [P, hp, hx]
    rw [hP]
    simp only [hp, hx, dite_false]
    rw [mul_comm]
    have h1 := neg_abs_le (g ⟨x, hx⟩)
    have h2 := hbound x hx
    have h3 : -‖g‖ ≤ g ⟨x, hx⟩ := by linarith
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 h3) (norm_nonneg x)
  have hup : ∀ x, P x ≤ exp ‖g‖ * ‖x‖ := by
    intro x
    by_cases hx : x = 0
    · simp [P, hp, hx]
    rw [hP]
    simp only [hp, hx, dite_false]
    have h1 := le_abs_self (g ⟨x, hx⟩)
    have h2 := hbound x hx
    have h3 : g ⟨x, hx⟩ ≤ ‖g‖ := by linarith
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.2 h3) (norm_nonneg x)
  refine ⟨ofBounds P _ _ (exp_pos _) hlow hup, ?_⟩
  ext x
  rw [logRatio_apply, ofBounds_apply, hP]
  simp only [hp, x.2, dite_false]
  have hn : ‖(x : E)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
  rw [mul_div_assoc, mul_div_cancel₀ _ hn, log_exp]
instance : CompleteSpace (EquivNormPart0 𝕜 E) :=
  (completeSpace_iff_isComplete_range isometry_logRatio.isUniformInducing).2
    isClosed_range_logRatio.isComplete
example : BaireSpace (EquivNormPart0 𝕜 E) := inferInstance
theorem le_two_mul_of_dist_ref_lt_log_two {N : EquivNormPart0 𝕜 E} (h : dist N (ref 𝕜 E) < log 2)
    (x : E) : N x ≤ 2 * ‖x‖ ∧ ‖x‖ ≤ 2 * N x := by
  have h1 := le_exp_mul_of_dist_lt h x
  have h2 := le_exp_mul_of_dist_lt' h x
  rw [exp_log two_pos, ref_apply] at h1 h2
  exact ⟨h1, h2⟩
end EquivNormPart0
end NormAttainmentPart0
end
section
noncomputable section
open Filter Topology Real
namespace NormAttainmentPart0
namespace EquivNormPart0
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable (N : EquivNormPart0 𝕜 E)
def dualEquiv : StrongDual 𝕜 E ≃L[𝕜] StrongDual 𝕜 N.Space :=
  N.equiv.arrowCongr (ContinuousLinearEquiv.refl 𝕜 𝕜)
@[simp] theorem dualEquiv_apply (f : StrongDual 𝕜 E) (y : N.Space) :
    N.dualEquiv f y = f (N.equiv.symm y) := rfl
theorem norm_dualEquiv_le (f : StrongDual 𝕜 E) : ‖N.dualEquiv f‖ ≤ N.lower⁻¹ * ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (inv_nonneg.2 N.lower_pos.le) (norm_nonneg f)) fun y => ?_
  show ‖f (N.equiv.symm y)‖ ≤ _
  calc ‖f (N.equiv.symm y)‖ ≤ ‖f‖ * ‖N.equiv.symm y‖ := f.le_opNorm _
    _ ≤ ‖f‖ * (N.lower⁻¹ * N (N.equiv.symm y)) :=
      mul_le_mul_of_nonneg_left (N.norm_le_mul _) (norm_nonneg _)
    _ = N.lower⁻¹ * ‖f‖ * ‖y‖ := by rw [apply_equiv_symm]; ring
theorem norm_apply_le_norm_dualEquiv_mul (f : StrongDual 𝕜 E) (x : E) :
    ‖f x‖ ≤ ‖N.dualEquiv f‖ * N x := by
  have := (N.dualEquiv f).le_opNorm (N.equiv x)
  simpa using this
theorem inv_upper_mul_le_norm_dualEquiv (f : StrongDual 𝕜 E) :
    N.upper⁻¹ * ‖f‖ ≤ ‖N.dualEquiv f‖ := by
  rw [inv_mul_le_iff₀ N.upper_pos]
  refine ContinuousLinearMap.opNorm_le_bound _ (by have := N.upper_pos; positivity) fun x => ?_
  calc ‖f x‖ ≤ ‖N.dualEquiv f‖ * N x := N.norm_apply_le_norm_dualEquiv_mul f x
    _ ≤ ‖N.dualEquiv f‖ * (N.upper * ‖x‖) :=
      mul_le_mul_of_nonneg_left (N.le_upper_mul x) (norm_nonneg _)
    _ = N.upper * ‖N.dualEquiv f‖ * ‖x‖ := by ring
def dual : EquivNormPart0 𝕜 (StrongDual 𝕜 E) :=
  ofBounds ((normSeminorm 𝕜 (StrongDual 𝕜 N.Space)).comp N.dualEquiv.toLinearMap)
    N.upper⁻¹ N.lower⁻¹ (inv_pos.2 N.upper_pos)
    (fun f => N.inv_upper_mul_le_norm_dualEquiv f) (fun f => N.norm_dualEquiv_le f)
theorem dual_apply (f : StrongDual 𝕜 E) : N.dual f = ‖N.dualEquiv f‖ := rfl
theorem norm_apply_le_dual_mul (f : StrongDual 𝕜 E) (x : E) : ‖f x‖ ≤ N.dual f * N x :=
  N.norm_apply_le_norm_dualEquiv_mul f x
theorem dual_le {f : StrongDual 𝕜 E} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, ‖f x‖ ≤ c * N x) :
    N.dual f ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc fun y => by
    show ‖f (N.equiv.symm y)‖ ≤ _
    simpa using h (N.equiv.symm y)
theorem dual_le_iff {f : StrongDual 𝕜 E} {c : ℝ} (hc : 0 ≤ c) :
    N.dual f ≤ c ↔ ∀ x, ‖f x‖ ≤ c * N x :=
  ⟨fun h x => (N.norm_apply_le_dual_mul f x).trans
    (mul_le_mul_of_nonneg_right h (N.nonneg x)), N.dual_le hc⟩
theorem exists_dual_le_one (x : E) : ∃ f : StrongDual 𝕜 E, N.dual f ≤ 1 ∧ f x = N x := by
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' 𝕜 (N.equiv x)
  refine ⟨N.dualEquiv.symm g, ?_, ?_⟩
  · rw [dual_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact hg
  · rw [norm_equiv] at hgx
    exact hgx
theorem exists_dual_eq_one {x : E} (hx : x ≠ 0) :
    ∃ f : StrongDual 𝕜 E, N.dual f = 1 ∧ f x = N x := by
  obtain ⟨f, hf, hfx⟩ := N.exists_dual_le_one x
  refine ⟨f, le_antisymm hf ?_, hfx⟩
  have h := N.norm_apply_le_dual_mul f x
  rw [hfx, RCLike.norm_ofReal, abs_of_nonneg (N.nonneg x)] at h
  have hpos := N.pos_of_ne_zero hx
  nlinarith
theorem dual_dual_apply (x : E) :
    N.dual.dual (NormedSpace.inclusionInDoubleDual 𝕜 E x) = N x := by
  apply le_antisymm
  · refine N.dual.dual_le (N.nonneg x) fun f => ?_
    rw [NormedSpace.dual_def, mul_comm]
    exact N.norm_apply_le_dual_mul f x
  · obtain ⟨f, hf, hfx⟩ := N.exists_dual_le_one x
    have h := N.dual.norm_apply_le_dual_mul (NormedSpace.inclusionInDoubleDual 𝕜 E x) f
    rw [NormedSpace.dual_def, hfx, RCLike.norm_ofReal, abs_of_nonneg (N.nonneg x)] at h
    calc N x ≤ N.dual.dual _ * N.dual f := h
      _ ≤ N.dual.dual _ * 1 := mul_le_mul_of_nonneg_left hf (apply_nonneg _ _)
      _ = _ := mul_one _
theorem dual_le_of_le {N M : EquivNormPart0 𝕜 E} {K : ℝ} (hK : 0 ≤ K) (h : ∀ x, N x ≤ K * M x)
    (f : StrongDual 𝕜 E) : M.dual f ≤ K * N.dual f :=
  M.dual_le (mul_nonneg hK (apply_nonneg _ _)) fun x =>
    calc ‖f x‖ ≤ N.dual f * N x := N.norm_apply_le_dual_mul f x
      _ ≤ N.dual f * (K * M x) := mul_le_mul_of_nonneg_left (h x) (apply_nonneg _ _)
      _ = K * N.dual f * M x := by ring
theorem dist_dual_le (N M : EquivNormPart0 𝕜 E) : dist N.dual M.dual ≤ dist N M := by
  rw [dist_le_iff dist_nonneg]
  intro f
  exact ⟨dual_le_of_le (exp_pos _).le (fun x => le_exp_mul_of_dist_le' le_rfl x) f,
    dual_le_of_le (exp_pos _).le (fun x => le_exp_mul_of_dist_le le_rfl x) f⟩
theorem dist_dual (N M : EquivNormPart0 𝕜 E) : dist N.dual M.dual = dist N M := by
  refine le_antisymm (dist_dual_le N M) ?_
  have h := dist_dual_le N.dual M.dual
  rw [dist_le_iff dist_nonneg]
  intro x
  have h1 := le_exp_mul_of_dist_le h (NormedSpace.inclusionInDoubleDual 𝕜 E x)
  have h2 := le_exp_mul_of_dist_le' h (NormedSpace.inclusionInDoubleDual 𝕜 E x)
  rw [dual_dual_apply, dual_dual_apply] at h1 h2
  exact ⟨h1, h2⟩
def predual (Q : EquivNormPart0 𝕜 (StrongDual 𝕜 E)) : EquivNormPart0 𝕜 E :=
  ofBounds (Q.dual.toSeminorm.comp (NormedSpace.inclusionInDoubleDual 𝕜 E).toLinearMap)
    Q.dual.lower Q.dual.upper Q.dual.lower_pos
    (fun x => by
      have h := Q.dual.lower_mul_le (NormedSpace.inclusionInDoubleDual 𝕜 E x)
      have h' : ‖NormedSpace.inclusionInDoubleDual 𝕜 E x‖ = ‖x‖ :=
        (NormedSpace.inclusionInDoubleDualLi (E := E) 𝕜).norm_map x
      rw [h'] at h
      exact h)
    (fun x => by
      have h := Q.dual.le_upper_mul (NormedSpace.inclusionInDoubleDual 𝕜 E x)
      have h' : ‖NormedSpace.inclusionInDoubleDual 𝕜 E x‖ = ‖x‖ :=
        (NormedSpace.inclusionInDoubleDualLi (E := E) 𝕜).norm_map x
      rw [h'] at h
      exact h)
theorem predual_apply (Q : EquivNormPart0 𝕜 (StrongDual 𝕜 E)) (x : E) :
    Q.predual x = Q.dual (NormedSpace.inclusionInDoubleDual 𝕜 E x) := rfl
@[simp] theorem dual_predual : N.dual.predual = N := by
  apply EquivNormPart0.ext; intro x
  rw [predual_apply, dual_dual_apply]
theorem predual_dual (hE : IsReflexive 𝕜 E) (Q : EquivNormPart0 𝕜 (StrongDual 𝕜 E)) :
    Q.predual.dual = Q := by
  apply EquivNormPart0.ext; intro f
  apply le_antisymm
  · refine Q.predual.dual_le (Q.nonneg f) fun x => ?_
    rw [predual_apply, mul_comm]
    have h := Q.norm_apply_le_dual_mul (NormedSpace.inclusionInDoubleDual 𝕜 E x) f
    rw [NormedSpace.dual_def] at h
    exact h
  · obtain ⟨Φ, hΦ, hΦf⟩ := Q.exists_dual_le_one f
    obtain ⟨x, rfl⟩ := hE Φ
    have h := Q.predual.norm_apply_le_dual_mul f x
    rw [← NormedSpace.dual_def 𝕜 E x f, hΦf, RCLike.norm_ofReal, abs_of_nonneg (Q.nonneg f)] at h
    calc Q f ≤ Q.predual.dual f * Q.predual x := h
      _ ≤ Q.predual.dual f * 1 :=
        mul_le_mul_of_nonneg_left (by rw [predual_apply]; exact hΦ) (apply_nonneg _ _)
      _ = _ := mul_one _
theorem dual_surjective (hE : IsReflexive 𝕜 E) :
    Function.Surjective (dual : EquivNormPart0 𝕜 E → EquivNormPart0 𝕜 (StrongDual 𝕜 E)) :=
  fun Q => ⟨Q.predual, predual_dual hE Q⟩
theorem dist_predual (hE : IsReflexive 𝕜 E) (Q Q' : EquivNormPart0 𝕜 (StrongDual 𝕜 E)) :
    dist Q.predual Q'.predual = dist Q Q' := by
  rw [← dist_dual, predual_dual hE, predual_dual hE]
def conj : (E →L[𝕜] E) ≃A[𝕜] (N.Space →L[𝕜] N.Space) :=
  N.equiv.conjContinuousAlgEquiv
@[simp] theorem conj_apply_apply (T : E →L[𝕜] E) (y : N.Space) :
    N.conj T y = N.equiv (T (N.equiv.symm y)) := rfl
theorem conj_apply_equiv (T : E →L[𝕜] E) (x : E) : N.conj T (N.equiv x) = N.equiv (T x) := rfl
def opNorm (T : E →L[𝕜] E) : ℝ := ‖N.conj T‖
theorem opNorm_def (T : E →L[𝕜] E) : N.opNorm T = ‖N.conj T‖ := rfl
theorem opNorm_nonneg (T : E →L[𝕜] E) : 0 ≤ N.opNorm T := norm_nonneg _
theorem le_opNorm (T : E →L[𝕜] E) (x : E) : N (T x) ≤ N.opNorm T * N x :=
  (N.conj T).le_opNorm (N.equiv x)
theorem opNorm_le {T : E →L[𝕜] E} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, N (T x) ≤ c * N x) :
    N.opNorm T ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc fun y => h (N.equiv.symm y)
theorem opNorm_le_iff {T : E →L[𝕜] E} {c : ℝ} (hc : 0 ≤ c) :
    N.opNorm T ≤ c ↔ ∀ x, N (T x) ≤ c * N x :=
  ⟨fun h x => (N.le_opNorm T x).trans (mul_le_mul_of_nonneg_right h (N.nonneg x)),
    N.opNorm_le hc⟩
theorem opNorm_mul_le (S T : E →L[𝕜] E) : N.opNorm (S * T) ≤ N.opNorm S * N.opNorm T := by
  rw [opNorm_def, map_mul]
  exact norm_mul_le _ _
theorem opNorm_comp_le (S T : E →L[𝕜] E) : N.opNorm (S.comp T) ≤ N.opNorm S * N.opNorm T :=
  N.opNorm_mul_le S T
theorem opNorm_add_le (S T : E →L[𝕜] E) : N.opNorm (S + T) ≤ N.opNorm S + N.opNorm T := by
  rw [opNorm_def, map_add]
  exact norm_add_le _ _
theorem opNorm_sub_le (S T : E →L[𝕜] E) : N.opNorm (S - T) ≤ N.opNorm S + N.opNorm T := by
  rw [opNorm_def, map_sub]
  exact norm_sub_le _ _
theorem opNorm_smul (c : 𝕜) (T : E →L[𝕜] E) : N.opNorm (c • T) = ‖c‖ * N.opNorm T := by
  rw [opNorm_def, map_smul, norm_smul]
  rfl
theorem opNorm_one_le : N.opNorm (1 : E →L[𝕜] E) ≤ 1 := by
  rw [opNorm_def, map_one]
  exact ContinuousLinearMap.norm_id_le
theorem opNorm_pow_le_one {T : E →L[𝕜] E} (hT : N.opNorm T ≤ 1) (n : ℕ) :
    N.opNorm (T ^ n) ≤ 1 := by
  induction n with
  | zero => simpa using N.opNorm_one_le
  | succ n ih =>
    rw [pow_succ]
    calc N.opNorm (T ^ n * T) ≤ N.opNorm (T ^ n) * N.opNorm T := N.opNorm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul ih hT (N.opNorm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
theorem norm_le_opNorm_mul (T : E →L[𝕜] E) : ‖T‖ ≤ N.upper * N.lower⁻¹ * N.opNorm T := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (by have := N.upper_pos; have := N.lower_pos; have := N.opNorm_nonneg T; positivity)
    fun x => ?_
  calc ‖T x‖ ≤ N.lower⁻¹ * N (T x) := N.norm_le_mul _
    _ ≤ N.lower⁻¹ * (N.opNorm T * N x) :=
      mul_le_mul_of_nonneg_left (N.le_opNorm T x) (inv_nonneg.2 N.lower_pos.le)
    _ ≤ N.lower⁻¹ * (N.opNorm T * (N.upper * ‖x‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (N.le_upper_mul x)
        (N.opNorm_nonneg T)) (inv_nonneg.2 N.lower_pos.le)
    _ = N.upper * N.lower⁻¹ * N.opNorm T * ‖x‖ := by ring
theorem opNorm_le_norm_mul (T : E →L[𝕜] E) : N.opNorm T ≤ N.upper * N.lower⁻¹ * ‖T‖ := by
  refine N.opNorm_le
    (by have := N.upper_pos; have := N.lower_pos; positivity) fun x => ?_
  calc N (T x) ≤ N.upper * ‖T x‖ := N.le_upper_mul _
    _ ≤ N.upper * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) N.upper_pos.le
    _ ≤ N.upper * (‖T‖ * (N.lower⁻¹ * N x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (N.norm_le_mul x) (norm_nonneg T))
        N.upper_pos.le
    _ = N.upper * N.lower⁻¹ * ‖T‖ * N x := by ring
theorem exists_lt_apply {T : E →L[𝕜] E} {r : ℝ} (hr : r < N.opNorm T) :
    ∃ x, N x ≤ 1 ∧ r < N (T x) := by
  by_contra h
  simp only [not_exists, not_and, not_lt] at h
  have hr0 : 0 ≤ r := by
    have := h 0 (by simp)
    simpa using this
  refine absurd (N.opNorm_le hr0 fun x => ?_) (not_le.2 hr)
  by_cases hx : x = 0
  · simp [hx]
  have hpos := N.pos_of_ne_zero hx
  have := h ((((N x)⁻¹ : ℝ) : 𝕜) • x) (by
    rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hpos),
      inv_mul_cancel₀ hpos.ne'])
  rw [map_smul, map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hpos)] at this
  rw [inv_mul_le_iff₀ hpos] at this
  linarith
theorem dual_comp_le (f : StrongDual 𝕜 E) (T : E →L[𝕜] E) :
    N.dual (f.comp T) ≤ N.dual f * N.opNorm T :=
  N.dual_le (mul_nonneg (apply_nonneg _ _) (N.opNorm_nonneg T)) fun x =>
    calc ‖f (T x)‖ ≤ N.dual f * N (T x) := N.norm_apply_le_dual_mul f (T x)
      _ ≤ N.dual f * (N.opNorm T * N x) :=
        mul_le_mul_of_nonneg_left (N.le_opNorm T x) (apply_nonneg _ _)
      _ = N.dual f * N.opNorm T * N x := by ring
theorem exists_dual_comp_gt {T : E →L[𝕜] E} {r : ℝ} (hr : r < N.opNorm T) :
    ∃ f : StrongDual 𝕜 E, N.dual f ≤ 1 ∧ r < N.dual (f.comp T) := by
  obtain ⟨x, hx, hTx⟩ := N.exists_lt_apply hr
  obtain ⟨f, hf, hfx⟩ := N.exists_dual_le_one (T x)
  refine ⟨f, hf, lt_of_lt_of_le hTx ?_⟩
  have h := N.norm_apply_le_dual_mul (f.comp T) x
  rw [ContinuousLinearMap.comp_apply, hfx, RCLike.norm_ofReal,
    abs_of_nonneg (N.nonneg _)] at h
  calc N (T x) ≤ N.dual (f.comp T) * N x := h
    _ ≤ N.dual (f.comp T) * 1 := mul_le_mul_of_nonneg_left hx (apply_nonneg _ _)
    _ = _ := mul_one _
def IsAttaining (T : E →L[𝕜] E) : Prop := ∃ x, N x = 1 ∧ N (T x) = N.opNorm T
theorem isCompactOperator_conj {K : E →L[𝕜] E} (hK : IsCompactOperator K) :
    IsCompactOperator (N.conj K) := by
  have : ⇑(N.conj K) = ⇑(N.equiv : E →L[𝕜] N.Space) ∘ (K ∘ ⇑(N.equiv.symm :
      N.Space →L[𝕜] E)) := rfl
  rw [this]
  exact (hK.comp_clm _).clm_comp _
theorem conj_symm_apply_apply (T : N.Space →L[𝕜] N.Space) (x : E) :
    N.conj.symm T x = N.equiv.symm (T (N.equiv x)) := rfl
theorem opNorm_conj_symm (T : N.Space →L[𝕜] N.Space) : N.opNorm (N.conj.symm T) = ‖T‖ := by
  rw [opNorm_def]
  simp
theorem dual_le_of_weakStarTendsto {u : ℕ → StrongDual 𝕜 E} {f : StrongDual 𝕜 E}
    (h : WeakStarTendsto u f) {C : ℝ} (hC : ∀ᶠ n in atTop, N.dual (u n) ≤ C) :
    N.dual f ≤ C := by
  have hC0 : 0 ≤ C := by
    obtain ⟨n, hn⟩ := hC.exists
    exact (apply_nonneg _ _).trans hn
  refine N.dual_le hC0 fun x => ?_
  have h1 : Tendsto (fun n => ‖u n x‖) atTop (𝓝 ‖f x‖) := (h x).norm
  refine le_of_tendsto h1 (hC.mono fun n hn => ?_)
  exact (N.norm_apply_le_dual_mul (u n) x).trans (mul_le_mul_of_nonneg_right hn (N.nonneg x))
theorem dual_le_of_weakStarTendsto_of_tendsto {u : ℕ → StrongDual 𝕜 E} {f : StrongDual 𝕜 E}
    (h : WeakStarTendsto u f) {a : ℝ} (ha : Tendsto (fun n => N.dual (u n)) atTop (𝓝 a)) :
    N.dual f ≤ a := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have : N.dual f ≤ a + ε / 2 :=
    N.dual_le_of_weakStarTendsto h
      ((ha.eventually (gt_mem_nhds (by linarith : a < a + ε / 2))).mono fun _ h => h.le)
  linarith
theorem exists_apply_eq_dual (hE : IsReflexive 𝕜 E) (f : StrongDual 𝕜 E) :
    ∃ x, N x ≤ 1 ∧ f x = N.dual f := by
  obtain ⟨Φ, hΦ, hΦf⟩ := N.dual.exists_dual_le_one f
  obtain ⟨x, rfl⟩ := hE Φ
  refine ⟨x, ?_, ?_⟩
  · rw [← dual_dual_apply]
    exact hΦ
  · rw [← NormedSpace.dual_def 𝕜 E x f]
    exact hΦf
end EquivNormPart0
end NormAttainmentPart0
end
section
noncomputable section
open Filter Topology Real
namespace NormAttainmentPart0
variable {𝕜 : Type*} [RCLike 𝕜]
structure IsSeqConv (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    (conv : (ℕ → E) → E → Prop) : Prop where
  comp_strictMono : ∀ {u : ℕ → E} {x : E} {φ : ℕ → ℕ}, StrictMono φ → conv u x → conv (u ∘ φ) x
  smul : ∀ {u : ℕ → E} {x : E} (c : 𝕜), conv u x → conv (fun n => c • u n) (c • x)
def IsLSCAlong {E : Type*} (ν : E → ℝ) (conv : (ℕ → E) → E → Prop) : Prop :=
  ∀ (u : ℕ → E) (x : E) (a : ℝ), conv u x → Tendsto (fun n => ν (u n)) atTop (𝓝 a) → ν x ≤ a
def UKKAt {E : Type*} [Sub E] (ν : E → ℝ) (conv : (ℕ → E) → E → Prop) (s : ℝ) : Prop :=
  ∃ ρ > 0, ∀ (u : ℕ → E) (u₀ : E), conv u u₀ → (∀ n, ν (u n) ≤ 1) →
    (∀ n, s ≤ ν (u n - u₀)) → ν u₀ ≤ 1 - ρ
section General
variable {E : Type*} [AddCommGroup E] {ν : E → ℝ} {conv : (ℕ → E) → E → Prop}
theorem UKKAt.mono {s t : ℝ} (h : UKKAt ν conv s) (hst : s ≤ t) : UKKAt ν conv t := by
  obtain ⟨ρ, hρ, h⟩ := h
  exact ⟨ρ, hρ, fun u u₀ hu h1 h2 => h u u₀ hu h1 fun n => hst.trans (h2 n)⟩
theorem isUKK_iff_forall_ukkAt : IsUKK ν conv ↔ ∀ s > 0, UKKAt ν conv s := Iff.rfl
theorem isUKK_of_forall_nat (h : ∀ n : ℕ, UKKAt ν conv (1 / (n + 1))) : IsUKK ν conv := by
  intro s hs
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hs
  exact (h n).mono hn.le
end General
section Instances
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
theorem isSeqConv_weakTendsto : IsSeqConv 𝕜 (WeakTendsto 𝕜 : (ℕ → E) → E → Prop) where
  comp_strictMono hφ h := h.comp_strictMono hφ
  smul c h := h.const_smul c
theorem isSeqConv_weakStarTendsto :
    IsSeqConv 𝕜 (WeakStarTendsto : (ℕ → StrongDual 𝕜 E) → StrongDual 𝕜 E → Prop) where
  comp_strictMono hφ h := h.comp_strictMono hφ
  smul c h := h.const_smul c
theorem EquivNormPart0.isLSCAlong_weakTendsto (N : EquivNormPart0 𝕜 E) : IsLSCAlong N (WeakTendsto 𝕜) :=
  fun _ _ _ h ha => N.le_of_weakTendsto_of_tendsto h ha
theorem EquivNormPart0.isLSCAlong_dual (N : EquivNormPart0 𝕜 E) : IsLSCAlong N.dual WeakStarTendsto :=
  fun _ _ _ h ha => N.dual_le_of_weakStarTendsto_of_tendsto h ha
theorem EquivNormPart0.isLSCAlong_weakStarTendsto (hE : IsReflexive 𝕜 E)
    (Q : EquivNormPart0 𝕜 (StrongDual 𝕜 E)) : IsLSCAlong Q WeakStarTendsto := by
  have h := Q.predual.isLSCAlong_dual
  rwa [EquivNormPart0.predual_dual hE] at h
end Instances
theorem exists_pos_exp_le {K : ℝ} (hK : 1 < K) : ∃ t > 0, exp t ≤ K :=
  ⟨log K, log_pos hK, (exp_log (by linarith)).le⟩
namespace EquivNormPart0
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
theorem UKKAt.nhds {N : EquivNormPart0 𝕜 E} {conv : (ℕ → E) → E → Prop} (hconv : IsSeqConv 𝕜 conv)
    {s : ℝ} (h : UKKAt N conv (s / 2)) :
    ∃ t > 0, ∀ M : EquivNormPart0 𝕜 E, dist M N < t → UKKAt M conv s := by
  obtain ⟨ρ, hρ, hN⟩ := h
  set ρ' := min ρ (1 / 2) with hρ'def
  have hρ'0 : 0 < ρ' := lt_min hρ (by norm_num)
  have hρ'1 : ρ' ≤ 1 / 2 := min_le_right _ _
  have hρ'ρ : ρ' ≤ ρ := min_le_left _ _
  have hK : 1 < min 2 ((1 - ρ' / 2) / (1 - ρ')) := by
    refine lt_min (by norm_num) ?_
    rw [lt_div_iff₀ (by linarith)]
    linarith
  obtain ⟨t₀, ht₀, hexp⟩ := exists_pos_exp_le hK
  refine ⟨t₀ / 2, by positivity, fun M hM => ⟨ρ' / 2, by positivity, fun u u₀ hu hu1 hus => ?_⟩⟩
  set t := t₀ / 2 with htdef
  have h2t : exp t * exp t = exp t₀ := by rw [← exp_add]; congr 1; ring
  have hNM : ∀ x, N x ≤ exp t * M x := fun x => le_exp_mul_of_dist_lt' hM x
  have hMN : ∀ x, M x ≤ exp t * N x := fun x => le_exp_mul_of_dist_lt hM x
  have het : 0 < exp (-t) := exp_pos _
  have hinv : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
  set c : 𝕜 := ((exp (-t) : ℝ) : 𝕜)
  have key := hN (fun n => c • u n) (c • u₀) (hconv.smul c hu) (fun n => ?_) (fun n => ?_)
  · rw [N.apply_ofReal_smul het.le] at key
    have h1 : M u₀ ≤ exp t₀ * (1 - ρ) := by
      calc M u₀ ≤ exp t * N u₀ := hMN u₀
        _ = exp t * exp t * (exp (-t) * N u₀) := by
          rw [← mul_assoc, mul_assoc (exp t) (exp t) (exp (-t)), mul_comm (exp t) (exp (-t)),
            hinv, mul_one]
        _ ≤ exp t * exp t * (1 - ρ) :=
          mul_le_mul_of_nonneg_left key (by positivity)
        _ = exp t₀ * (1 - ρ) := by rw [h2t]
    have h2 : exp t₀ * (1 - ρ) ≤ exp t₀ * (1 - ρ') :=
      mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    have h3 : exp t₀ * (1 - ρ') ≤ (1 - ρ' / 2) / (1 - ρ') * (1 - ρ') :=
      mul_le_mul_of_nonneg_right (hexp.trans (min_le_right _ _)) (by linarith)
    rw [div_mul_cancel₀ _ (by linarith)] at h3
    linarith
  · rw [N.apply_ofReal_smul het.le]
    calc exp (-t) * N (u n) ≤ exp (-t) * (exp t * M (u n)) :=
          mul_le_mul_of_nonneg_left (hNM _) het.le
      _ = M (u n) := by rw [← mul_assoc, hinv, one_mul]
      _ ≤ 1 := hu1 n
  · rw [← smul_sub, N.apply_ofReal_smul het.le]
    have h1 : M (u n - u₀) ≤ exp t * N (u n - u₀) := hMN _
    have h2 : s ≤ exp t * N (u n - u₀) := (hus n).trans h1
    have h3 : exp t₀ ≤ 2 := hexp.trans (min_le_left _ _)
    have h4 : s ≤ exp t * exp t * (exp (-t) * N (u n - u₀)) := by
      calc s ≤ exp t * N (u n - u₀) := h2
        _ = exp t * (exp (-t) * exp t) * N (u n - u₀) := by rw [hinv, mul_one]
        _ = exp t * exp t * (exp (-t) * N (u n - u₀)) := by ring
    rw [h2t] at h4
    have h5 : 0 ≤ exp (-t) * N (u n - u₀) := mul_nonneg het.le (N.nonneg _)
    nlinarith
theorem sqrt_add_sq_add_sq_le (a b c d : ℝ) :
    √((a + b) ^ 2 + (c + d) ^ 2) ≤ √(a ^ 2 + c ^ 2) + √(b ^ 2 + d ^ 2) := by
  rw [sqrt_le_left (by positivity)]
  have h1 := sq_sqrt (show 0 ≤ a ^ 2 + c ^ 2 by positivity)
  have h2 := sq_sqrt (show 0 ≤ b ^ 2 + d ^ 2 by positivity)
  have h3 : a * b + c * d ≤ √(a ^ 2 + c ^ 2) * √(b ^ 2 + d ^ 2) := by
    rw [← sqrt_mul (by positivity)]
    refine le_trans (le_abs_self _) (abs_le_sqrt ?_)
    nlinarith [sq_nonneg (a * d - b * c)]
  nlinarith
def smulSeminorm (η : ℝ) (hη : 0 ≤ η) (p : Seminorm 𝕜 E) : Seminorm 𝕜 E :=
  Seminorm.of (fun x => η * p x)
    (fun x y => by
      have := map_add_le_add p x y
      nlinarith)
    (fun a x => by
      simp only [map_smul_eq_mul]
      ring)
@[simp] theorem smulSeminorm_apply (η : ℝ) (hη : 0 ≤ η) (p : Seminorm 𝕜 E) (x : E) :
    smulSeminorm η hη p x = η * p x := rfl
variable (N : EquivNormPart0 𝕜 E)
def addSq (q : Seminorm 𝕜 E) (C : ℝ) (hq : ∀ x, q x ≤ C * ‖x‖) : EquivNormPart0 𝕜 E :=
  ofBounds
    (Seminorm.of (fun x => √(N x ^ 2 + q x ^ 2))
      (fun x y => by
        refine le_trans (sqrt_le_sqrt ?_) (sqrt_add_sq_add_sq_le _ _ _ _)
        have h1 := map_add_le_add N x y
        have h2 := map_add_le_add q x y
        have h3 := N.nonneg (x + y)
        have h4 := apply_nonneg q (x + y)
        nlinarith)
      (fun a x => by
        simp only [map_smul_eq_mul]
        rw [show (‖a‖ * N x) ^ 2 + (‖a‖ * q x) ^ 2 = ‖a‖ ^ 2 * (N x ^ 2 + q x ^ 2) by ring,
          sqrt_mul (by positivity), sqrt_sq (norm_nonneg a)]))
    N.lower (√(N.upper ^ 2 + C ^ 2)) N.lower_pos
    (fun x => by
      show N.lower * ‖x‖ ≤ √(N x ^ 2 + q x ^ 2)
      refine (N.lower_mul_le x).trans ?_
      rw [le_sqrt (N.nonneg x) (by positivity)]
      nlinarith [sq_nonneg (q x)])
    (fun x => by
      show √(N x ^ 2 + q x ^ 2) ≤ √(N.upper ^ 2 + C ^ 2) * ‖x‖
      have hqx := apply_nonneg q x
      have h1 := N.le_upper_mul x
      have h2 := hq x
      have h3 := N.nonneg x
      have hx := norm_nonneg x
      rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt (by positivity)]
      have h4 : N x ^ 2 ≤ (N.upper * ‖x‖) ^ 2 := pow_le_pow_left₀ h3 h1 2
      have h5 : q x ^ 2 ≤ (C * ‖x‖) ^ 2 := pow_le_pow_left₀ hqx h2 2
      nlinarith)
theorem addSq_apply (q : Seminorm 𝕜 E) (C : ℝ) (hq : ∀ x, q x ≤ C * ‖x‖) (x : E) :
    N.addSq q C hq x = √(N x ^ 2 + q x ^ 2) := rfl
theorem addSq_sq (q : Seminorm 𝕜 E) (C : ℝ) (hq : ∀ x, q x ≤ C * ‖x‖) (x : E) :
    N.addSq q C hq x ^ 2 = N x ^ 2 + q x ^ 2 := by
  rw [addSq_apply, sq_sqrt (by positivity)]
theorem le_addSq (q : Seminorm 𝕜 E) (C : ℝ) (hq : ∀ x, q x ≤ C * ‖x‖) (x : E) :
    N x ≤ N.addSq q C hq x := by
  rw [addSq_apply, le_sqrt (N.nonneg x) (by positivity)]
  nlinarith [sq_nonneg (q x)]
theorem apply_le_addSq (q : Seminorm 𝕜 E) (C : ℝ) (hq : ∀ x, q x ≤ C * ‖x‖) (x : E) :
    q x ≤ N.addSq q C hq x := by
  rw [addSq_apply, le_sqrt (apply_nonneg q x) (by positivity)]
  nlinarith [sq_nonneg (N x)]
theorem addSq_le_add (q : Seminorm 𝕜 E) (C : ℝ) (hq : ∀ x, q x ≤ C * ‖x‖) (x : E) :
    N.addSq q C hq x ≤ N x + q x := by
  rw [addSq_apply, sqrt_le_left (add_nonneg (N.nonneg x) (apply_nonneg q x))]
  nlinarith [N.nonneg x, apply_nonneg q x]
theorem dist_addSq_le (q : Seminorm 𝕜 E) (C : ℝ) (hq : ∀ x, q x ≤ C * ‖x‖) {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ x, q x ≤ K * N x) : dist (N.addSq q C hq) N ≤ K := by
  refine (dist_le_log_of_le (K := 1 + K) (by linarith) (N.le_addSq q C hq) fun x => ?_).trans ?_
  · calc N.addSq q C hq x ≤ N x + q x := N.addSq_le_add q C hq x
      _ ≤ N x + K * N x := by linarith [h x]
      _ = (1 + K) * N x := by ring
  · have := log_le_sub_one_of_pos (show 0 < 1 + K by linarith)
    linarith
theorem isUKK_addSq {conv : (ℕ → E) → E → Prop} (hconv : IsSeqConv 𝕜 conv) (ν : EquivNormPart0 𝕜 E)
    (hN : IsLSCAlong N conv) (hν : IsLSCAlong ν conv) (hνU : IsUKK ν conv) {η : ℝ} (hη : 0 < η)
    (C : ℝ) (hq : ∀ x, smulSeminorm η hη.le ν.toSeminorm x ≤ C * ‖x‖) :
    IsUKK (N.addSq (smulSeminorm η hη.le ν.toSeminorm) C hq) conv := by
  intro s hs
  set q := smulSeminorm η hη.le ν.toSeminorm with hqdef
  set N' := N.addSq q C hq with hN'def
  have hqx : ∀ x, q x = η * ν x := fun x => rfl
  set C₀ := N.upper * ν.lower⁻¹ with hC₀
  have hC₀pos : 0 < C₀ := mul_pos N.upper_pos (inv_pos.2 ν.lower_pos)
  have hNν : ∀ x, N x ≤ C₀ * ν x := fun x => by
    calc N x ≤ N.upper * ‖x‖ := N.le_upper_mul x
      _ ≤ N.upper * (ν.lower⁻¹ * ν x) :=
        mul_le_mul_of_nonneg_left (ν.norm_le_mul x) N.upper_pos.le
      _ = C₀ * ν x := by ring
  set K := C₀ + η with hK
  have hKpos : 0 < K := by positivity
  have hN'ν : ∀ x, N' x ≤ K * ν x := fun x => by
    calc N' x ≤ N x + q x := N.addSq_le_add q C hq x
      _ ≤ C₀ * ν x + η * ν x := by rw [hqx]; linarith [hNν x]
      _ = K * ν x := by ring
  set s' := s / K with hs'
  have hs'pos : 0 < s' := div_pos hs hKpos
  set B := η⁻¹ with hB
  have hBpos : 0 < B := inv_pos.2 hη
  obtain ⟨ρ₀, hρ₀, hν0⟩ := hνU (s' / (B + 1)) (by positivity)
  set r := min ρ₀ 1 with hr
  have hr0 : 0 < r := lt_min hρ₀ one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hrρ : r ≤ ρ₀ := min_le_left _ _
  set g := η ^ 2 * (s' / 2) ^ 2 * r with hg
  have hgpos : 0 < g := by positivity
  refine ⟨min g 1 / 2, by positivity, fun u u₀ hu hu1 hus => ?_⟩
  have hνu : ∀ n, ν (u n) ≤ B := fun n => by
    have h1 : q (u n) ≤ 1 := (N.apply_le_addSq q C hq (u n)).trans (hu1 n)
    rw [hqx] at h1
    rw [hB, ← one_div, le_div_iff₀ hη]
    linarith
  have hNu : ∀ n, N (u n) ≤ 1 := fun n => (N.le_addSq q C hq (u n)).trans (hu1 n)
  have hsep : ∀ n, s' ≤ ν (u n - u₀) := fun n => by
    rw [hs', div_le_iff₀ hKpos, mul_comm]
    exact (hus n).trans (hN'ν _)
  obtain ⟨p, -, φ, hφ, hp⟩ := tendsto_subseq_of_bounded
    (x := fun n => (N (u n), ν (u n)))
    ((Metric.isBounded_Icc (0 : ℝ) 1).prod (Metric.isBounded_Icc (0 : ℝ) B))
    (fun n => ⟨⟨N.nonneg _, hNu n⟩, ⟨ν.nonneg _, hνu n⟩⟩)
  set α := p.1 with hαdef
  set β := p.2 with hβdef
  have hα : Tendsto (fun n => N (u (φ n))) atTop (𝓝 α) :=
    (continuous_fst.tendsto p).comp hp
  have hβ : Tendsto (fun n => ν (u (φ n))) atTop (𝓝 β) :=
    (continuous_snd.tendsto p).comp hp
  have hconvφ : conv (u ∘ φ) u₀ := hconv.comp_strictMono hφ hu
  have hNu₀ : N u₀ ≤ α := hN _ _ _ hconvφ hα
  have hνu₀ : ν u₀ ≤ β := hν _ _ _ hconvφ hβ
  have hβB : β ≤ B := le_of_tendsto' hβ fun n => hνu _
  have hα0 : 0 ≤ α := ge_of_tendsto' hα fun n => N.nonneg _
  have hβ0 : 0 ≤ β := ge_of_tendsto' hβ fun n => ν.nonneg _
  have hαβ : α ^ 2 + η ^ 2 * β ^ 2 ≤ 1 := by
    have : Tendsto (fun n => N (u (φ n)) ^ 2 + η ^ 2 * ν (u (φ n)) ^ 2) atTop
        (𝓝 (α ^ 2 + η ^ 2 * β ^ 2)) := (hα.pow 2).add ((hβ.pow 2).const_mul _)
    refine le_of_tendsto' this fun n => ?_
    have h1 := N.addSq_sq q C hq (u (φ n))
    rw [hqx] at h1
    have h2 := hu1 (φ n)
    have h3 : N' (u (φ n)) ^ 2 ≤ 1 := by
      have := N'.nonneg (u (φ n))
      nlinarith
    have h4 : (η * ν (u (φ n))) ^ 2 = η ^ 2 * ν (u (φ n)) ^ 2 := by ring
    linarith
  have hβs : s' ≤ 2 * β := by
    have : Tendsto (fun n => ν (u (φ n)) + β) atTop (𝓝 (β + β)) := hβ.add_const β
    have h := ge_of_tendsto' this fun n =>
      (hsep (φ n)).trans ((map_sub_le_add ν _ _).trans (by linarith [hνu₀]))
    linarith
  have hdrop : ν u₀ ≤ β * (1 - r) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ := min ε 1 with hδ
    have hδ0 : 0 < δ := lt_min hε one_pos
    have hδ1 : δ ≤ 1 := min_le_right _ _
    have hδε : δ ≤ ε := min_le_left _ _
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
      (hβ.eventually (ge_mem_nhds (show β < β + δ by linarith)))
    set ψ : ℕ → ℕ := fun n => φ (n + n₀) with hψdef
    have hψ : StrictMono ψ := hφ.comp fun a b hab => Nat.add_lt_add_right hab n₀
    have hβδ : 0 < β + δ := by linarith
    set c : 𝕜 := (((β + δ)⁻¹ : ℝ) : 𝕜) with hc
    have hconvw := hconv.smul c (hconv.comp_strictMono hψ hu)
    have key := hν0 (fun n => c • (u ∘ ψ) n) (c • u₀) hconvw (fun n => ?_) (fun n => ?_)
    · rw [ν.apply_ofReal_smul (inv_nonneg.2 hβδ.le), inv_mul_le_iff₀ hβδ] at key
      have h1 : ν u₀ ≤ (β + δ) * (1 - r) := by
        refine key.trans (mul_le_mul_of_nonneg_left (by linarith) hβδ.le)
      nlinarith
    · rw [ν.apply_ofReal_smul (inv_nonneg.2 hβδ.le), inv_mul_le_iff₀ hβδ, mul_one]
      exact hn₀ _ (Nat.le_add_left _ _)
    · rw [← smul_sub, ν.apply_ofReal_smul (inv_nonneg.2 hβδ.le), div_le_iff₀ (by positivity)]
      have h2 : β + δ ≤ B + 1 := by linarith
      have h3 : s' ≤ ν (u (ψ n) - u₀) := hsep (ψ n)
      have h4 : 0 ≤ ν (u (ψ n) - u₀) := ν.nonneg _
      calc s' ≤ ν (u (ψ n) - u₀) := h3
        _ = (β + δ)⁻¹ * ν (u (ψ n) - u₀) * (β + δ) := by field_simp
        _ ≤ (β + δ)⁻¹ * ν (u (ψ n) - u₀) * (B + 1) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  have hfinal : N' u₀ ^ 2 ≤ 1 - g := by
    have h1 := N.addSq_sq q C hq u₀
    rw [hqx] at h1
    have hνu₀0 := ν.nonneg u₀
    have h2 : ν u₀ ^ 2 ≤ (β * (1 - r)) ^ 2 := pow_le_pow_left₀ hνu₀0 hdrop 2
    have h3 : (1 - r) ^ 2 ≤ 1 - r := by nlinarith
    have h4 : (s' / 2) ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h5 : N u₀ ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (N.nonneg u₀) hNu₀ 2
    have h6 : η ^ 2 * ν u₀ ^ 2 ≤ η ^ 2 * (β ^ 2 * (1 - r)) := by
      have : (β * (1 - r)) ^ 2 = β ^ 2 * (1 - r) ^ 2 := by ring
      rw [this] at h2
      exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg β)))
        (sq_nonneg η)
    have h7 : η ^ 2 * ((s' / 2) ^ 2 * r) ≤ η ^ 2 * (β ^ 2 * r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hr0.le) (sq_nonneg η)
    rw [h1, hg]
    nlinarith
  have hN'0 := N'.nonneg u₀
  by_cases hg1 : g ≤ 1
  · rw [min_eq_left hg1]
    nlinarith [sq_nonneg (g / 2)]
  · rw [not_le] at hg1
    nlinarith
end EquivNormPart0
end NormAttainmentPart0
end
section
noncomputable section
open Filter Topology Real
namespace NormAttainmentPart0
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
def RotAt (N : E → ℝ) (J : E →L[𝕜] H) (s : ℝ) : Prop :=
  ∃ ρ > 0, ∀ v w, N v ≤ 1 → N w ≤ 1 → s ≤ ‖J (v - w)‖ → N (v + w) ≤ 2 - ρ
theorem RotAt.mono {N : E → ℝ} {J : E →L[𝕜] H} {s t : ℝ} (h : RotAt N J s) (hst : s ≤ t) :
    RotAt N J t := by
  obtain ⟨ρ, hρ, h⟩ := h
  exact ⟨ρ, hρ, fun v w hv hw hvw => h v w hv hw (hst.trans hvw)⟩
namespace EquivNormPart0
def IsRotund (N : EquivNormPart0 𝕜 E) (J : E →L[𝕜] H) : Prop := ∀ s > 0, RotAt N J s
theorem isRotund_of_forall_nat {N : EquivNormPart0 𝕜 E} {J : E →L[𝕜] H}
    (h : ∀ n : ℕ, RotAt N J (1 / (n + 1))) : N.IsRotund J := by
  intro s hs
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hs
  exact (h n).mono hn.le
theorem IsRotund.tendsto_zero {N : EquivNormPart0 𝕜 E} {J : E →L[𝕜] H} (h : N.IsRotund J)
    {v w : ℕ → E} (hv : ∀ ε > 0, ∀ᶠ i in atTop, N (v i) ≤ 1 + ε)
    (hw : ∀ ε > 0, ∀ᶠ i in atTop, N (w i) ≤ 1 + ε)
    (hvw : Tendsto (fun i => N (v i + w i)) atTop (𝓝 2)) :
    Tendsto (fun i => J (v i - w i)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro s hs
  obtain ⟨ρ, hρ, hrot⟩ := h (s / 2) (by positivity)
  set ρ' := min ρ 1 with hρ'
  have hρ'0 : 0 < ρ' := lt_min hρ one_pos
  have hρ'1 : ρ' ≤ 1 := min_le_right _ _
  set ε := min 1 (ρ' / 8) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hερ : ε ≤ ρ' / 8 := min_le_right _ _
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 ((hv ε hε0).and (hw ε hε0))
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1
    (hvw.eventually (lt_mem_nhds (show 2 - ρ' / 2 < 2 by linarith)))
  refine ⟨max n₁ n₂, fun i hi => ?_⟩
  rw [dist_zero_right]
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨hvi, hwi⟩ := hn₁ i (le_of_max_le_left hi)
  have hvwi := hn₂ i (le_of_max_le_right hi)
  have h1ε : 0 < 1 + ε := by linarith
  set c : 𝕜 := (((1 + ε)⁻¹ : ℝ) : 𝕜)
  have hc0 : (0 : ℝ) ≤ (1 + ε)⁻¹ := inv_nonneg.2 h1ε.le
  have key := hrot (c • v i) (c • w i)
    (by rw [N.apply_ofReal_smul hc0, inv_mul_le_iff₀ h1ε, mul_one]; exact hvi)
    (by rw [N.apply_ofReal_smul hc0, inv_mul_le_iff₀ h1ε, mul_one]; exact hwi)
    (by
      rw [← smul_sub, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hc0]
      rw [le_inv_mul_iff₀ h1ε]
      nlinarith [norm_nonneg (J (v i - w i))])
  rw [← smul_add, N.apply_ofReal_smul hc0, inv_mul_le_iff₀ h1ε] at key
  have : (1 + ε) * (2 - ρ) ≤ (1 + ε) * (2 - ρ') :=
    mul_le_mul_of_nonneg_left (by linarith [min_le_left ρ 1]) h1ε.le
  nlinarith
theorem RotAt.nhds {N : EquivNormPart0 𝕜 E} {J : E →L[𝕜] H} {s : ℝ} (h : RotAt N J (s / 2)) :
    ∃ t > 0, ∀ M : EquivNormPart0 𝕜 E, dist M N < t → RotAt M J s := by
  obtain ⟨ρ, hρ, hN⟩ := h
  set ρ' := min ρ 1 with hρ'def
  have hρ'0 : 0 < ρ' := lt_min hρ one_pos
  have hρ'1 : ρ' ≤ 1 := min_le_right _ _
  have hρ'ρ : ρ' ≤ ρ := min_le_left _ _
  have hK : 1 < min 2 ((2 - ρ' / 2) / (2 - ρ')) := by
    refine lt_min (by norm_num) ?_
    rw [lt_div_iff₀ (by linarith)]
    linarith
  obtain ⟨t₀, ht₀, hexp⟩ := exists_pos_exp_le hK
  refine ⟨t₀ / 2, by positivity, fun M hM => ⟨ρ' / 2, by positivity, fun v w hv hw hvw => ?_⟩⟩
  set t := t₀ / 2 with htdef
  have h2t : exp t * exp t = exp t₀ := by rw [← exp_add]; congr 1; ring
  have hNM : ∀ x, N x ≤ exp t * M x := fun x => le_exp_mul_of_dist_lt' hM x
  have hMN : ∀ x, M x ≤ exp t * N x := fun x => le_exp_mul_of_dist_lt hM x
  have het : 0 < exp (-t) := exp_pos _
  have hinv : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
  have hexpt : exp t ≤ 2 := by
    have : exp t ≤ exp t₀ := exp_le_exp.2 (by linarith)
    linarith [hexp.trans (min_le_left _ _)]
  set c : 𝕜 := ((exp (-t) : ℝ) : 𝕜)
  have hsc : ∀ x, N (c • x) ≤ 1 → N (c • x) = exp (-t) * N x := fun x _ =>
    N.apply_ofReal_smul het.le x
  have hv' : N (c • v) ≤ 1 := by
    rw [N.apply_ofReal_smul het.le]
    calc exp (-t) * N v ≤ exp (-t) * (exp t * M v) := mul_le_mul_of_nonneg_left (hNM _) het.le
      _ = M v := by rw [← mul_assoc, hinv, one_mul]
      _ ≤ 1 := hv
  have hw' : N (c • w) ≤ 1 := by
    rw [N.apply_ofReal_smul het.le]
    calc exp (-t) * N w ≤ exp (-t) * (exp t * M w) := mul_le_mul_of_nonneg_left (hNM _) het.le
      _ = M w := by rw [← mul_assoc, hinv, one_mul]
      _ ≤ 1 := hw
  have hsep : s / 2 ≤ ‖J (c • v - c • w)‖ := by
    rw [← smul_sub, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg het.le]
    have h1 : s ≤ exp t * (exp (-t) * ‖J (v - w)‖) := by
      rw [← mul_assoc, mul_comm (exp t), hinv, one_mul]; exact hvw
    nlinarith [mul_nonneg het.le (norm_nonneg (J (v - w)))]
  have key := hN _ _ hv' hw' hsep
  rw [← smul_add, N.apply_ofReal_smul het.le] at key
  have h1 : M (v + w) ≤ exp t₀ * (2 - ρ) := by
    calc M (v + w) ≤ exp t * N (v + w) := hMN _
      _ = exp t * exp t * (exp (-t) * N (v + w)) := by
        rw [← mul_assoc, mul_assoc (exp t) (exp t) (exp (-t)), mul_comm (exp t) (exp (-t)),
          hinv, mul_one]
      _ ≤ exp t * exp t * (2 - ρ) := mul_le_mul_of_nonneg_left key (by positivity)
      _ = exp t₀ * (2 - ρ) := by rw [h2t]
  have h2 : exp t₀ * (2 - ρ) ≤ exp t₀ * (2 - ρ') :=
    mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  have h3 : exp t₀ * (2 - ρ') ≤ (2 - ρ' / 2) / (2 - ρ') * (2 - ρ') :=
    mul_le_mul_of_nonneg_right (hexp.trans (min_le_right _ _)) (by linarith)
  rw [div_mul_cancel₀ _ (by linarith)] at h3
  linarith
def jSeminorm (J : E →L[𝕜] H) : Seminorm 𝕜 E := (normSeminorm 𝕜 H).comp J.toLinearMap
@[simp] theorem jSeminorm_apply (J : E →L[𝕜] H) (x : E) : jSeminorm J x = ‖J x‖ := rfl
theorem rotAt_addSq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (N : EquivNormPart0 𝕜 E) (J : E →L[𝕜] H) {η : ℝ} (hη : 0 < η) (C : ℝ)
    (hq : ∀ x, smulSeminorm η hη.le (jSeminorm J) x ≤ C * ‖x‖) {s : ℝ} (hs : 0 < s) :
    RotAt (N.addSq (smulSeminorm η hη.le (jSeminorm J)) C hq) J s := by
  set N' := N.addSq (smulSeminorm η hη.le (jSeminorm J)) C hq with hN'
  set g := η ^ 2 * s ^ 2 with hg
  have hg0 : 0 < g := by positivity
  refine ⟨min g 4 / 4, by positivity, fun v w hv hw hvw => ?_⟩
  have hsq : ∀ x, N' x ^ 2 = N x ^ 2 + η ^ 2 * ‖J x‖ ^ 2 := fun x => by
    rw [hN', addSq_sq, smulSeminorm_apply, jSeminorm_apply]
    ring
  have hpar := parallelogram_law_with_norm 𝕜 (J v) (J w)
  have hNvw : N (v + w) ^ 2 ≤ 2 * N v ^ 2 + 2 * N w ^ 2 := by
    have h1 := map_add_le_add N v w
    have h2 := N.nonneg (v + w)
    nlinarith [sq_nonneg (N v - N w)]
  have hJ : ‖J (v + w)‖ ^ 2 = 2 * ‖J v‖ ^ 2 + 2 * ‖J w‖ ^ 2 - ‖J (v - w)‖ ^ 2 := by
    rw [map_add, map_sub]
    nlinarith
  have hv2 : N' v ^ 2 ≤ 1 := by nlinarith [N'.nonneg v]
  have hw2 : N' w ^ 2 ≤ 1 := by nlinarith [N'.nonneg w]
  have hs2 : s ^ 2 ≤ ‖J (v - w)‖ ^ 2 := pow_le_pow_left₀ hs.le hvw 2
  have hmain : N' (v + w) ^ 2 ≤ 4 - g := by
    rw [hsq (v + w), hJ, hg]
    rw [hsq v] at hv2
    rw [hsq w] at hw2
    nlinarith [mul_le_mul_of_nonneg_left hs2 (sq_nonneg η)]
  have h0 := N'.nonneg (v + w)
  by_cases hg4 : g ≤ 4
  · rw [min_eq_left hg4]
    nlinarith [sq_nonneg (g / 4)]
  · rw [not_le] at hg4
    nlinarith
end EquivNormPart0
theorem dense_interior_of {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {P : EquivNormPart0 𝕜 X → Prop}
    (hP : ∀ (N₀ : EquivNormPart0 𝕜 X) (ε : ℝ), 0 < ε →
      ∃ N', dist N' N₀ < ε ∧ ∃ t > 0, ∀ M, dist M N' < t → P M) :
    Dense (interior {N | P N}) := by
  rw [Metric.dense_iff]
  intro N₀ r hr
  obtain ⟨N', hN', t, ht, hP'⟩ := hP N₀ r hr
  refine ⟨N', Metric.mem_ball.2 hN', ?_⟩
  rw [mem_interior]
  exact ⟨Metric.ball N' t, fun M hM => hP' M (Metric.mem_ball.1 hM), Metric.isOpen_ball,
    Metric.mem_ball_self ht⟩
def EquivNormPart0.ofHasEquivUKKNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (ν : Seminorm 𝕜 X) (h : ∃ C : ℝ, ∀ x, ‖x‖ ≤ ν x ∧ ν x ≤ C * ‖x‖) : EquivNormPart0 𝕜 X :=
  EquivNormPart0.ofBounds ν 1 h.choose one_pos (fun x => by simpa using (h.choose_spec x).1)
    (fun x => (h.choose_spec x).2)
theorem exists_ukk_equivNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {conv : (ℕ → X) → X → Prop} (h : HasEquivUKKNorm 𝕜 X conv) :
    ∃ ν : EquivNormPart0 𝕜 X, IsUKK ν conv := by
  obtain ⟨ν, hν, hU⟩ := h
  exact ⟨EquivNormPart0.ofHasEquivUKKNorm ν hν, hU⟩
section Generic
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
theorem exists_isUKK_near (ν : EquivNormPart0 𝕜 X) (hν : IsUKK ν (WeakTendsto 𝕜))
    (N₀ : EquivNormPart0 𝕜 X) {ε : ℝ} (hε : 0 < ε) :
    ∃ N' : EquivNormPart0 𝕜 X, dist N' N₀ < ε ∧ IsUKK N' (WeakTendsto 𝕜) := by
  set K₀ := ν.upper * N₀.lower⁻¹ with hK₀def
  have hK₀ : 0 < K₀ := mul_pos ν.upper_pos (inv_pos.2 N₀.lower_pos)
  set η := ε / (2 * K₀) with hη
  have hη0 : 0 < η := by positivity
  have hq : ∀ x, EquivNormPart0.smulSeminorm η hη0.le ν.toSeminorm x ≤ (η * ν.upper) * ‖x‖ :=
    fun x => by
      rw [EquivNormPart0.smulSeminorm_apply, EquivNormPart0.coe_toSeminorm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ν.le_upper_mul x) hη0.le
  refine ⟨N₀.addSq _ _ hq, ?_, N₀.isUKK_addSq isSeqConv_weakTendsto ν
    N₀.isLSCAlong_weakTendsto ν.isLSCAlong_weakTendsto hν hη0 _ hq⟩
  refine lt_of_le_of_lt (N₀.dist_addSq_le _ _ hq (K := η * K₀) (by positivity) fun x => ?_) ?_
  · rw [EquivNormPart0.smulSeminorm_apply, EquivNormPart0.coe_toSeminorm, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hη0.le
    calc ν x ≤ ν.upper * ‖x‖ := ν.le_upper_mul x
      _ ≤ ν.upper * (N₀.lower⁻¹ * N₀ x) :=
        mul_le_mul_of_nonneg_left (N₀.norm_le_mul x) ν.upper_pos.le
      _ = K₀ * N₀ x := by ring
  · have : η * K₀ = ε / 2 := by rw [hη]; field_simp
    linarith
theorem exists_dual_isUKK_near (hX : IsReflexive 𝕜 X) (ν : EquivNormPart0 𝕜 (StrongDual 𝕜 X))
    (hν : IsUKK ν WeakStarTendsto) (N₀ : EquivNormPart0 𝕜 X) {ε : ℝ} (hε : 0 < ε) :
    ∃ N' : EquivNormPart0 𝕜 X, dist N' N₀ < ε ∧ IsUKK N'.dual WeakStarTendsto := by
  set N₁ := N₀.dual
  set K₀ := ν.upper * N₁.lower⁻¹ with hK₀def
  have hK₀ : 0 < K₀ := mul_pos ν.upper_pos (inv_pos.2 N₁.lower_pos)
  set η := ε / (2 * K₀) with hη
  have hη0 : 0 < η := by positivity
  have hq : ∀ x, EquivNormPart0.smulSeminorm η hη0.le ν.toSeminorm x ≤ (η * ν.upper) * ‖x‖ :=
    fun x => by
      rw [EquivNormPart0.smulSeminorm_apply, EquivNormPart0.coe_toSeminorm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ν.le_upper_mul x) hη0.le
  set Q := N₁.addSq _ _ hq with hQ
  have hQU : IsUKK Q WeakStarTendsto :=
    N₁.isUKK_addSq isSeqConv_weakStarTendsto ν N₀.isLSCAlong_dual
      (EquivNormPart0.isLSCAlong_weakStarTendsto hX ν) hν hη0 _ hq
  refine ⟨Q.predual, ?_, by rw [EquivNormPart0.predual_dual hX]; exact hQU⟩
  rw [← EquivNormPart0.dist_dual, EquivNormPart0.predual_dual hX]
  refine lt_of_le_of_lt (N₁.dist_addSq_le _ _ hq (K := η * K₀) (by positivity) fun f => ?_) ?_
  · rw [EquivNormPart0.smulSeminorm_apply, EquivNormPart0.coe_toSeminorm, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hη0.le
    calc ν f ≤ ν.upper * ‖f‖ := ν.le_upper_mul f
      _ ≤ ν.upper * (N₁.lower⁻¹ * N₁ f) :=
        mul_le_mul_of_nonneg_left (N₁.norm_le_mul f) ν.upper_pos.le
      _ = K₀ * N₁ f := by ring
  · have : η * K₀ = ε / 2 := by rw [hη]; field_simp
    linarith
theorem exists_isRotund_near {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (J : X →L[𝕜] H) (N₀ : EquivNormPart0 𝕜 X) {ε : ℝ} (hε : 0 < ε) :
    ∃ N' : EquivNormPart0 𝕜 X, dist N' N₀ < ε ∧ N'.IsRotund J := by
  set K₀ := ‖J‖ * N₀.lower⁻¹ + 1 with hK₀def
  have hK₀ : 0 < K₀ := by have := N₀.lower_pos; positivity
  set η := ε / (2 * K₀) with hη
  have hη0 : 0 < η := by positivity
  have hq : ∀ x, EquivNormPart0.smulSeminorm η hη0.le (EquivNormPart0.jSeminorm J) x ≤
      (η * ‖J‖) * ‖x‖ := fun x => by
    rw [EquivNormPart0.smulSeminorm_apply, EquivNormPart0.jSeminorm_apply, mul_assoc]
    exact mul_le_mul_of_nonneg_left (J.le_opNorm x) hη0.le
  refine ⟨N₀.addSq _ _ hq, ?_, fun s hs => EquivNormPart0.rotAt_addSq N₀ J hη0 _ hq hs⟩
  refine lt_of_le_of_lt (N₀.dist_addSq_le _ _ hq (K := η * K₀) (by positivity) fun x => ?_) ?_
  · rw [EquivNormPart0.smulSeminorm_apply, EquivNormPart0.jSeminorm_apply, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hη0.le
    have h0 := N₀.nonneg x
    calc ‖J x‖ ≤ ‖J‖ * ‖x‖ := J.le_opNorm x
      _ ≤ ‖J‖ * (N₀.lower⁻¹ * N₀ x) :=
        mul_le_mul_of_nonneg_left (N₀.norm_le_mul x) (norm_nonneg J)
      _ ≤ K₀ * N₀ x := by rw [hK₀def]; nlinarith
  · have : η * K₀ = ε / 2 := by rw [hη]; field_simp
    linarith
theorem exists_generic (hX : IsReflexive 𝕜 X) (h₁ : HasEquivUKKNorm 𝕜 X (WeakTendsto 𝕜))
    (h₂ : HasEquivUKKNorm 𝕜 (StrongDual 𝕜 X) WeakStarTendsto)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (J : X →L[𝕜] H) :
    ∃ U : ℕ → Set (EquivNormPart0 𝕜 X), (∀ n, IsOpen (U n)) ∧ (∀ n, Dense (U n)) ∧
      ∀ N : EquivNormPart0 𝕜 X, (∀ n, N ∈ U n) →
        IsUKK N (WeakTendsto 𝕜) ∧ IsUKK N.dual WeakStarTendsto ∧ N.IsRotund J := by
  obtain ⟨ν₁, hν₁⟩ := exists_ukk_equivNorm h₁
  obtain ⟨ν₂, hν₂⟩ := exists_ukk_equivNorm h₂
  set A : ℕ → Set (EquivNormPart0 𝕜 X) := fun n => interior {N | UKKAt N (WeakTendsto 𝕜) (1 / (n + 1))}
  set B : ℕ → Set (EquivNormPart0 𝕜 X) := fun n =>
    interior {N | UKKAt N.dual WeakStarTendsto (1 / (n + 1))}
  set C : ℕ → Set (EquivNormPart0 𝕜 X) := fun n => interior {N | RotAt N J (1 / (n + 1))}
  have hA : ∀ n, Dense (A n) := fun n => dense_interior_of fun N₀ ε hε => by
    obtain ⟨N', hN', hU⟩ := exists_isUKK_near ν₁ hν₁ N₀ hε
    obtain ⟨t, ht, hnhds⟩ := EquivNormPart0.UKKAt.nhds isSeqConv_weakTendsto
      (hU (1 / (n + 1) / 2) (by positivity))
    exact ⟨N', hN', t, ht, hnhds⟩
  have hB : ∀ n, Dense (B n) := fun n => dense_interior_of fun N₀ ε hε => by
    obtain ⟨N', hN', hU⟩ := exists_dual_isUKK_near hX ν₂ hν₂ N₀ hε
    obtain ⟨t, ht, hnhds⟩ := EquivNormPart0.UKKAt.nhds isSeqConv_weakStarTendsto
      (hU (1 / (n + 1) / 2) (by positivity))
    refine ⟨N', hN', t, ht, fun M hM => hnhds M.dual ?_⟩
    rwa [EquivNormPart0.dist_dual]
  have hC : ∀ n, Dense (C n) := fun n => dense_interior_of fun N₀ ε hε => by
    obtain ⟨N', hN', hR⟩ := exists_isRotund_near J N₀ hε
    obtain ⟨t, ht, hnhds⟩ := EquivNormPart0.RotAt.nhds (hR (1 / (n + 1) / 2) (by positivity))
    exact ⟨N', hN', t, ht, hnhds⟩
  refine ⟨fun n => A n ∩ B n ∩ C n, fun n => (isOpen_interior.inter isOpen_interior).inter
    isOpen_interior, fun n => ((hA n).inter_of_isOpen_left (hB n) isOpen_interior).inter_of_isOpen_left
    (hC n) (isOpen_interior.inter isOpen_interior), fun N hN => ⟨?_, ?_, ?_⟩⟩
  · exact isUKK_of_forall_nat fun n => by
      have hs : interior {M : EquivNormPart0 𝕜 X | UKKAt M (WeakTendsto 𝕜) (1 / (n + 1))} ⊆
          {M : EquivNormPart0 𝕜 X | UKKAt M (WeakTendsto 𝕜) (1 / (n + 1))} := interior_subset
      exact hs (hN n).1.1
  · exact isUKK_of_forall_nat fun n => by
      have hs : interior {M : EquivNormPart0 𝕜 X | UKKAt M.dual WeakStarTendsto (1 / (n + 1))} ⊆
          {M : EquivNormPart0 𝕜 X | UKKAt M.dual WeakStarTendsto (1 / (n + 1))} := interior_subset
      exact hs (hN n).1.2
  · exact EquivNormPart0.isRotund_of_forall_nat fun n => by
      have hs : interior {M : EquivNormPart0 𝕜 X | RotAt M J (1 / (n + 1))} ⊆
          {M : EquivNormPart0 𝕜 X | RotAt M J (1 / (n + 1))} := interior_subset
      exact hs (hN n).2
end Generic
end NormAttainmentPart0
end
section
noncomputable section
open Filter Topology Finset
namespace NormAttainmentPart0
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
def cesaro (S : X →L[𝕜] X) (n : ℕ) : X →L[𝕜] X :=
  ((n : 𝕜) + 1)⁻¹ • ∑ k ∈ range (n + 1), S ^ k
def cesaroAux (S : X →L[𝕜] X) (n : ℕ) : X →L[𝕜] X :=
  ((n : 𝕜) + 1)⁻¹ • ∑ k ∈ range (n + 1), ∑ j ∈ range k, S ^ j
variable {S : X →L[𝕜] X}
theorem natCast_add_one_ne_zero (n : ℕ) : ((n : 𝕜) + 1) ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero n
theorem one_sub_cesaro (n : ℕ) : 1 - cesaro S n = (1 - S) * cesaroAux S n := by
  rw [cesaroAux, mul_smul_comm, Finset.mul_sum]
  simp_rw [mul_neg_geom_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub, cesaro]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul 𝕜, Nat.cast_add, Nat.cast_one, inv_smul_smul₀
    (natCast_add_one_ne_zero n)]
theorem one_sub_mul_cesaro (n : ℕ) :
    (1 - S) * cesaro S n = ((n : 𝕜) + 1)⁻¹ • (1 - S ^ (n + 1)) := by
  rw [cesaro, mul_smul_comm, mul_neg_geom_sum]
theorem cesaro_mul_one_sub (n : ℕ) :
    cesaro S n * (1 - S) = ((n : 𝕜) + 1)⁻¹ • (1 - S ^ (n + 1)) := by
  rw [cesaro, smul_mul_assoc, geom_sum_mul_neg]
theorem norm_cesaro_le {C : ℝ} (hS : ∀ k, ‖S ^ k‖ ≤ C) (n : ℕ) : ‖cesaro S n‖ ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hS 0)
  rw [cesaro, norm_smul, norm_inv]
  have h1 : ‖∑ k ∈ range (n + 1), S ^ k‖ ≤ (n + 1) * C := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => hS k).trans ?_
    simp
  have h2 : ‖((n : 𝕜) + 1)‖ = n + 1 := by
    rw [show ((n : 𝕜) + 1) = ((n + 1 : ℕ) : 𝕜) by push_cast; ring, RCLike.norm_natCast]
    push_cast; ring
  rw [h2]
  have h3 : (0 : ℝ) < n + 1 := by positivity
  rw [inv_mul_le_iff₀ h3]
  exact h1
theorem cesaro_apply_of_fixed {x : X} (hx : S x = x) (n : ℕ) : cesaro S n x = x := by
  have hk : ∀ k : ℕ, (S ^ k) x = x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_apply_eq_comp, hx, ih]
  rw [cesaro, smul_apply, _root_.sum_apply]
  simp_rw [hk]
  rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul 𝕜, Nat.cast_add,
    Nat.cast_one, inv_smul_smul₀ (natCast_add_one_ne_zero n)]
theorem tendsto_inv_natCast_add_one_smul {C : ℝ} (hS : ∀ k, ‖S ^ k‖ ≤ C) (y : X) :
    Tendsto (fun n : ℕ => ((n : 𝕜) + 1)⁻¹ • (y - (S ^ (n + 1)) y)) atTop (𝓝 0) := by
  have hb : ∀ n : ℕ, ‖y - (S ^ (n + 1)) y‖ ≤ ‖y‖ + C * ‖y‖ := fun n =>
    (norm_sub_le _ _).trans (add_le_add le_rfl ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hS _) (norm_nonneg _))))
  have h0 : Tendsto (fun n : ℕ => ((n : 𝕜) + 1)⁻¹) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := 𝕜)
    simpa [one_div] using this
  exact h0.zero_smul_isBoundedUnder_le ⟨‖y‖ + C * ‖y‖, eventually_map.2 (Eventually.of_forall hb)⟩
theorem tendsto_cesaro_one_sub {C : ℝ} (hS : ∀ k, ‖S ^ k‖ ≤ C) (y : X) :
    Tendsto (fun n => cesaro S n ((1 - S) y)) atTop (𝓝 0) := by
  have : ∀ n, cesaro S n ((1 - S) y) = ((n : 𝕜) + 1)⁻¹ • (y - (S ^ (n + 1)) y) := fun n => by
    rw [← mul_apply_eq_comp, cesaro_mul_one_sub]
    simp
  simp_rw [this]
  exact tendsto_inv_natCast_add_one_smul hS y
theorem tendsto_cesaro_of_mem_closure {C : ℝ} (hS : ∀ k, ‖S ^ k‖ ≤ C) {w : X}
    (hw : w ∈ (LinearMap.range (((1 : X →L[𝕜] X) - S : X →L[𝕜] X) : X →ₗ[𝕜] X)).topologicalClosure) :
    Tendsto (fun n => cesaro S n w) atTop (𝓝 0) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hS 0)
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hw
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨v, hv, hwv⟩ := hw (ε / (2 * (C + 1))) (by positivity)
  obtain ⟨y, rfl⟩ := hv
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 (tendsto_cesaro_one_sub hS y) (ε / 2) (by positivity)
  refine ⟨N₀, fun n hn => ?_⟩
  have h1 := hN₀ n hn
  rw [dist_zero_right] at h1 ⊢
  have h2 : ‖cesaro S n (w - (1 - S) y)‖ ≤ C * ‖w - (1 - S) y‖ :=
    ((cesaro S n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm_cesaro_le hS n)
      (norm_nonneg _))
  rw [dist_eq_norm] at hwv
  have h3 : C * ‖w - (1 - S) y‖ ≤ C * (ε / (2 * (C + 1))) :=
    mul_le_mul_of_nonneg_left hwv.le hC
  have h4 : C * (ε / (2 * (C + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc ‖cesaro S n w‖ = ‖cesaro S n (w - (1 - S) y) + cesaro S n ((1 - S) y)‖ := by
        rw [← map_add, sub_add_cancel]
    _ ≤ ‖cesaro S n (w - (1 - S) y)‖ + ‖cesaro S n ((1 - S) y)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := by
        have := h2.trans (h3.trans h4)
        linarith
    _ = ε := by ring
theorem exists_fixed_tendsto_cesaro [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    {C : ℝ} (hS : ∀ k, ‖S ^ k‖ ≤ C) (x : X) :
    ∃ y, S y = y ∧ Tendsto (fun n => cesaro S n x) atTop (𝓝 y) := by
  have hb : ∀ n, ‖cesaro S n x‖ ≤ C * ‖x‖ := fun n =>
    ((cesaro S n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (norm_cesaro_le hS n)
      (norm_nonneg _))
  obtain ⟨φ, y, hφ, hy, -⟩ := exists_weakTendsto_subseq hX hb
  have hfix : S y = y := by
    have h1 : WeakTendsto 𝕜 (fun n => ((1 : X →L[𝕜] X) - S) (cesaro S (φ n) x))
        (((1 : X →L[𝕜] X) - S) y) :=
      WeakTendsto.map ((1 : X →L[𝕜] X) - S) hy
    have h2 : Tendsto (fun n => ((1 : X →L[𝕜] X) - S) (cesaro S (φ n) x)) atTop (𝓝 0) := by
      have : ∀ n, ((1 : X →L[𝕜] X) - S) (cesaro S n x) =
          ((n : 𝕜) + 1)⁻¹ • (x - (S ^ (n + 1)) x) := by
        intro n
        rw [← mul_apply_eq_comp, one_sub_mul_cesaro]
        simp
      simp_rw [this]
      exact (tendsto_inv_natCast_add_one_smul hS x).comp hφ.tendsto_atTop
    have h3 := h1.unique (weakTendsto_of_tendsto h2)
    have : y - S y = 0 := by simpa using h3
    exact (sub_eq_zero.1 this).symm
  set F := (LinearMap.range (((1 : X →L[𝕜] X) - S : X →L[𝕜] X) : X →ₗ[𝕜] X)).topologicalClosure with hF
  have hxy : x - y ∈ F := by
    refine Submodule.mem_of_weakTendsto F (Submodule.isClosed_topologicalClosure _)
      (u := fun n => x - cesaro S (φ n) x) (fun n => ?_) ((WeakTendsto.const x).sub hy)
    refine Submodule.le_topologicalClosure _ ⟨cesaroAux S (φ n) x, ?_⟩
    show ((1 : X →L[𝕜] X) - S) (cesaroAux S (φ n) x) = x - cesaro S (φ n) x
    rw [← mul_apply_eq_comp, ← one_sub_cesaro]
    rfl
  refine ⟨y, hfix, ?_⟩
  have h := tendsto_cesaro_of_mem_closure hS hxy
  have : ∀ n, cesaro S n x = y + cesaro S n (x - y) := fun n => by
    rw [map_sub, cesaro_apply_of_fixed hfix]
    abel
  simp_rw [this]
  simpa using tendsto_const_nhds.add h
theorem tendsto_apply_of_mem_projTensor {A : ℕ → X →L[𝕜] X} {P : X →L[𝕜] X} {C : ℝ}
    (hA : ∀ n, ‖A n‖ ≤ C) (hAP : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (P x)))
    {w : StrongDual 𝕜 (X →L[𝕜] X)} (hw : w ∈ projTensor 𝕜 X) :
    Tendsto (fun n => w (A n)) atTop (𝓝 (w P)) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hA 0)
  let V : Submodule 𝕜 (StrongDual 𝕜 (X →L[𝕜] X)) :=
    { carrier := {w | Tendsto (fun n => w (A n)) atTop (𝓝 (w P))}
      add_mem' := fun {a b} ha hb => by
        simpa only [Set.mem_ofPred_eq, add_apply] using
          (show Tendsto _ _ _ from ha).add (show Tendsto _ _ _ from hb)
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        simpa only [Set.mem_ofPred_eq, smul_apply, smul_eq_mul] using
          (show Tendsto _ _ _ from ha).const_mul c }
  have hV : IsClosed (V : Set (StrongDual 𝕜 (X →L[𝕜] X))) := by
    have heq : Equicontinuous (fun n (w : StrongDual 𝕜 (X →L[𝕜] X)) => w (A n)) := by
      refine Metric.equicontinuous_of_continuity_modulus (fun t => C * t) ?_
        (fun n (w : StrongDual 𝕜 (X →L[𝕜] X)) => w (A n)) ?_
      · simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul C
      · intro a b n
        calc dist (a (A n)) (b (A n)) = ‖(a - b) (A n)‖ := by rw [dist_eq_norm]; rfl
          _ ≤ ‖a - b‖ * ‖A n‖ := (a - b).le_opNorm _
          _ ≤ ‖a - b‖ * C := mul_le_mul_of_nonneg_left (hA n) (a - b).opNorm_nonneg
          _ = C * dist a b := by rw [mul_comm]; congr 1; exact (dist_eq_norm a b).symm
    exact Equicontinuous.isClosed_setOfPred_tendsto heq
      ((ContinuousLinearMap.apply 𝕜 𝕜 P).continuous)
  have hle : projTensor 𝕜 X ≤ V := by
    refine Submodule.topologicalClosure_minimal _ ?_ hV
    rw [Submodule.span_le]
    rintro _ ⟨⟨x, f⟩, rfl⟩
    show Tendsto (fun n => f (A n x)) atTop (𝓝 (f (P x)))
    exact (f.continuous.tendsto _).comp (hAP x)
  exact hle hw
theorem isCompactOperator_cesaro_sub_one {S : X →L[𝕜] X}
    (hS : IsCompactOperator ((S - 1 : X →L[𝕜] X))) (n : ℕ) :
    IsCompactOperator ((cesaro S n - 1 : X →L[𝕜] X)) := by
  have : cesaro S n - 1 = (S - 1) * cesaroAux S n := by
    rw [← neg_sub, one_sub_cesaro, ← neg_mul, neg_sub]
  rw [this]
  exact hS.comp_clm _
theorem exists_fixed_of_isCompactOperator [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hX : IsReflexive 𝕜 X) (hz : HasScalarTrace 𝕜 X) {S : X →L[𝕜] X} {C : ℝ}
    (hS : ∀ k, ‖S ^ k‖ ≤ C) (hSK : IsCompactOperator ((S - 1 : X →L[𝕜] X))) :
    ∃ x, x ≠ 0 ∧ S x = x := by
  choose P hPfix hP using exists_fixed_tendsto_cesaro hX hS
  have hlim : Tendsto (fun n x => cesaro S n x) atTop (𝓝 P) := tendsto_pi_nhds.2 hP
  let Pl : X →L[𝕜] X := continuousLinearMapOfTendsto (fun n => cesaro S n) hlim
  have hPl : ∀ x, Pl x = P x := fun x => rfl
  obtain ⟨z, hzmem, hz1, hzK⟩ := hz
  have hzA : ∀ n, z (cesaro S n) = 1 := by
    intro n
    have h1 := hzK _ (isCompactOperator_cesaro_sub_one hSK n)
    rw [map_sub] at h1
    have h2 : z 1 = 1 := hz1
    rw [h2, sub_eq_zero] at h1
    exact h1
  have hzP : z Pl = 1 := by
    have h := tendsto_apply_of_mem_projTensor (norm_cesaro_le hS)
      (P := Pl) (fun x => by rw [hPl]; exact hP x) hzmem
    simp_rw [hzA] at h
    exact tendsto_nhds_unique tendsto_const_nhds h |>.symm
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, Pl x₀ ≠ 0 := by
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    have : Pl = 0 := ContinuousLinearMap.ext h
    rw [this, map_zero] at hzP
    exact zero_ne_one hzP
  exact ⟨Pl x₀, hx₀, hPfix x₀⟩
theorem exists_eigenvector_of_opNorm_le [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hX : IsReflexive 𝕜 X) (hz : HasScalarTrace 𝕜 X) (N : EquivNormPart0 𝕜 X) {c : 𝕜} (hc : c ≠ 0)
    {K : X →L[𝕜] X} (hK : IsCompactOperator K)
    (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ ‖c‖) :
    ∃ x, x ≠ 0 ∧ (c • ContinuousLinearMap.id 𝕜 X + K) x = c • x := by
  set S : X →L[𝕜] X := c⁻¹ • (c • ContinuousLinearMap.id 𝕜 X + K) with hSdef
  have hS1 : N.opNorm S ≤ 1 := by
    rw [hSdef, EquivNormPart0.opNorm_smul, norm_inv]
    calc ‖c‖⁻¹ * N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ ‖c‖⁻¹ * ‖c‖ :=
          mul_le_mul_of_nonneg_left hT (inv_nonneg.2 (norm_nonneg c))
      _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 hc)
  have hpow : ∀ k, ‖S ^ k‖ ≤ N.upper * N.lower⁻¹ * 1 := fun k =>
    (N.norm_le_opNorm_mul _).trans (mul_le_mul_of_nonneg_left (N.opNorm_pow_le_one hS1 k)
      (by have := N.upper_pos; have := N.lower_pos; positivity))
  have hSK : IsCompactOperator ((S - 1 : X →L[𝕜] X)) := by
    have : S - 1 = c⁻¹ • K := by
      rw [hSdef, smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]
      ext x
      simp
    rw [this]
    exact hK.smul c⁻¹
  obtain ⟨x, hx, hSx⟩ := exists_fixed_of_isCompactOperator hX hz hpow hSK
  refine ⟨x, hx, ?_⟩
  have : c⁻¹ • (c • ContinuousLinearMap.id 𝕜 X + K) x = x := hSx
  calc (c • ContinuousLinearMap.id 𝕜 X + K) x
      = c • (c⁻¹ • (c • ContinuousLinearMap.id 𝕜 X + K) x) := by
        rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    _ = c • x := by rw [this]
theorem norm_le_opNorm [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    (hinf : ¬ FiniteDimensional 𝕜 X) (N : EquivNormPart0 𝕜 X) (c : 𝕜) {K : X →L[𝕜] X}
    (hK : IsCompactOperator K) : ‖c‖ ≤ N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) := by
  obtain ⟨u, hu1, hu0⟩ := exists_unit_weakTendsto_zero hX hinf
  have hNu : ∀ n, N.lower ≤ N (u n) := fun n => by
    simpa [hu1 n] using N.lower_mul_le (u n)
  have hNpos : ∀ n, 0 < N (u n) := fun n => lt_of_lt_of_le N.lower_pos (hNu n)
  set v : ℕ → X := fun n => (((N (u n))⁻¹ : ℝ) : 𝕜) • u n with hv
  have hNv : ∀ n, N (v n) = 1 := fun n => by
    rw [hv, map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 (hNpos n)),
      inv_mul_cancel₀ (hNpos n).ne']
  have hv0 : WeakTendsto 𝕜 v 0 := by
    refine hu0.smul_zero_of_bounded (A := N.lower⁻¹) fun n => ?_
    rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.2 (hNpos n))]
    exact inv_anti₀ N.lower_pos (hNu n)
  have hKv : Tendsto (fun n => N (K (v n))) atTop (𝓝 0) := by
    have := tendsto_of_isCompactOperator_of_weakTendsto hK hv0
    rw [map_zero] at this
    exact N.tendsto_zero_of_tendsto_zero this
  have hle : ∀ n, ‖c‖ - N (K (v n)) ≤ N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) := by
    intro n
    have h1 := N.le_opNorm (c • ContinuousLinearMap.id 𝕜 X + K) (v n)
    rw [hNv, mul_one] at h1
    have h2 : (c • ContinuousLinearMap.id 𝕜 X + K) (v n) = c • v n + K (v n) := by simp
    have h3 := N.abs_sub_le (c • v n + K (v n)) (c • v n)
    rw [add_sub_cancel_left, map_smul_eq_mul, hNv, mul_one] at h3
    have h4 := (abs_le.1 h3).1
    rw [h2] at h1
    linarith
  have := tendsto_const_nhds (x := ‖c‖) |>.sub hKv
  rw [sub_zero] at this
  exact le_of_tendsto' this hle
end NormAttainmentPart0
end
section
noncomputable section
open Filter Topology
namespace NormAttainmentPart0
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
theorem exists_ne_zero_of_not_finiteDimensional (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ x : E, x ≠ 0 := by
  by_contra h
  simp only [ne_eq, not_exists, not_not] at h
  have : Subsingleton E := ⟨fun a b => (h a).trans (h b).symm⟩
  exact hinf inferInstance
namespace EquivNormPart0
structure IsBadFor (J : E →L[𝕜] H) (b a₀ : ℝ) (M : EquivNormPart0 𝕜 E) (c : 𝕜) (K : E →L[𝕜] E) :
    Prop where
  isCompactOperator : IsCompactOperator K
  opNorm_eq : M.opNorm (c • ContinuousLinearMap.id 𝕜 E + K) = 1
  norm_le : ‖c‖ ≤ 1 - 4 * b
  sep : ∀ t : 𝕜, ‖t‖ = 1 → ∀ y : E, ‖y‖ ≤ 4 → b ≤ ‖K y‖ →
    a₀ ≤ ‖J ((c • ContinuousLinearMap.id 𝕜 E + K) y - t • y)‖
  bad : ∃ (f : ℕ → StrongDual 𝕜 E) (f₀ : StrongDual 𝕜 E), (∀ i, M.dual (f i) ≤ 1) ∧
    WeakStarTendsto f f₀ ∧ M.dual f₀ ≤ 1 - b ∧
    Tendsto (fun i => M.dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 E + K))) atTop (𝓝 1)
def IsBad (J : E →L[𝕜] H) (b a₀ : ℝ) (M : EquivNormPart0 𝕜 E) : Prop :=
  ∃ (c : 𝕜) (K : E →L[𝕜] E), M.IsBadFor J b a₀ c K
variable (N : EquivNormPart0 𝕜 E)
theorem isAttaining_of_apply_eq_smul {T : E →L[𝕜] E} (hT : N.opNorm T = 1) {y : E} {t : 𝕜}
    (hy : y ≠ 0) (ht : ‖t‖ = 1) (hTy : T y = t • y) : N.IsAttaining T := by
  have hNy : 0 < N y := N.pos_of_ne_zero hy
  have hinv : (0 : ℝ) ≤ (N y)⁻¹ := inv_nonneg.2 hNy.le
  refine ⟨(((N y)⁻¹ : ℝ) : 𝕜) • y, ?_, ?_⟩
  · rw [N.apply_ofReal_smul hinv, inv_mul_cancel₀ hNy.ne']
  · rw [map_smul, hTy, smul_comm, map_smul_eq_mul, N.apply_ofReal_smul hinv, ht, one_mul,
      inv_mul_cancel₀ hNy.ne', hT]
theorem isAttaining_of_dual_comp (hE : IsReflexive 𝕜 E) {T : E →L[𝕜] E} (hT : N.opNorm T = 1)
    {g : StrongDual 𝕜 E} (hg : N.dual g ≤ 1) (hgT : 1 ≤ N.dual (g.comp T)) :
    N.IsAttaining T := by
  obtain ⟨x, hx, hgx⟩ := N.exists_apply_eq_dual hE (g.comp T)
  have h1 : 1 ≤ N (T x) := by
    have h := N.norm_apply_le_dual_mul g (T x)
    have e : g (T x) = (g.comp T) x := rfl
    rw [e, hgx, RCLike.norm_ofReal, abs_of_nonneg (N.dual.nonneg _)] at h
    nlinarith [N.nonneg (T x)]
  have h2 : N (T x) ≤ N x := by
    have := N.le_opNorm T x
    rwa [hT, one_mul] at this
  refine ⟨x, le_antisymm hx (h1.trans h2), ?_⟩
  rw [hT]
  exact le_antisymm (h2.trans hx) h1
theorem IsAttaining.of_smul {N : EquivNormPart0 𝕜 E} {T : E →L[𝕜] E} {r : ℝ} (hr : 0 < r)
    (h : N.IsAttaining ((r : 𝕜) • T)) : N.IsAttaining T := by
  obtain ⟨x, hx, hTx⟩ := h
  refine ⟨x, hx, ?_⟩
  rw [N.opNorm_smul, RCLike.norm_ofReal, abs_of_pos hr, smul_apply,
    N.apply_ofReal_smul hr.le] at hTx
  exact mul_left_cancel₀ hr.ne' hTx
theorem dual_lt_one_of_not_isAttaining (hE : IsReflexive 𝕜 E)
    (hN : IsUKK N.dual WeakStarTendsto) {T : E →L[𝕜] E} (hT : N.opNorm T = 1)
    (hna : ¬ N.IsAttaining T) {g : ℕ → StrongDual 𝕜 E} {g₀ : StrongDual 𝕜 E}
    (hg : ∀ n, N.dual (g n) ≤ 1) (hgT : Tendsto (fun n => N.dual ((g n).comp T)) atTop (𝓝 1))
    (hconv : WeakStarTendsto g g₀) : N.dual g₀ < 1 := by
  have hg₀ : N.dual g₀ ≤ 1 := N.dual_le_of_weakStarTendsto hconv (Eventually.of_forall hg)
  by_contra hlt
  have hfreq : ∀ n : ℕ, ∃ᶠ k in atTop, N.dual (g k - g₀) < 1 / (n + 1) := by
    intro n
    obtain ⟨ρ, hρ, hU⟩ := hN (1 / (n + 1)) Nat.one_div_pos_of_nat
    rw [Filter.frequently_atTop]
    intro k₀
    by_contra hk
    simp only [not_exists, not_and, not_lt] at hk
    have := hU (fun k => g (k + k₀)) g₀ (hconv.shift k₀) (fun k => hg _)
      (fun k => hk _ (Nat.le_add_left _ _))
    linarith
  obtain ⟨φ, hφ, hφg⟩ := Filter.extraction_forall_of_frequently hfreq
  have hlim : 1 ≤ N.dual (g₀.comp T) := by
    have hA : Tendsto (fun n => N.dual ((g (φ n)).comp T)) atTop (𝓝 1) :=
      hgT.comp hφ.tendsto_atTop
    have hB : Tendsto (fun n : ℕ => N.dual (g₀.comp T) + 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (N.dual (g₀.comp T))) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine le_of_tendsto_of_tendsto' hA hB fun n => ?_
    have e : (g (φ n)).comp T = g₀.comp T + (g (φ n) - g₀).comp T := by
      ext x
      simp
    have h1 := N.dual_comp_le (g (φ n) - g₀) T
    rw [hT, mul_one] at h1
    calc N.dual ((g (φ n)).comp T) ≤ N.dual (g₀.comp T) + N.dual ((g (φ n) - g₀).comp T) := by
          rw [e]; exact map_add_le_add _ _ _
      _ ≤ N.dual (g₀.comp T) + 1 / (n + 1) := by linarith [hφg n]
  exact hna (N.isAttaining_of_dual_comp hE hT hg₀ hlim)
theorem exists_sep [TopologicalSpace.SeparableSpace E] (hE : IsReflexive 𝕜 E)
    {J : E →L[𝕜] H} (hJc : IsCompactOperator J) (hJi : Function.Injective J)
    {T K : E →L[𝕜] E} (hK : IsCompactOperator K) (hT : N.opNorm T = 1)
    (hna : ¬ N.IsAttaining T) {b : ℝ} (hb : 0 < b) :
    ∃ a₀ > 0, ∀ t : 𝕜, ‖t‖ = 1 → ∀ y : E, ‖y‖ ≤ 4 → b ≤ ‖K y‖ →
      a₀ ≤ ‖J (T y - t • y)‖ := by
  by_contra hcon
  have h : ∀ n : ℕ, ∃ t : 𝕜, ‖t‖ = 1 ∧ ∃ y : E, ‖y‖ ≤ 4 ∧ b ≤ ‖K y‖ ∧
      ‖J (T y - t • y)‖ < 1 / (n + 1) := by
    intro n
    by_contra hn
    apply hcon
    refine ⟨1 / (n + 1), Nat.one_div_pos_of_nat, fun t ht y hy hKy => ?_⟩
    by_contra hlt
    exact hn ⟨t, ht, y, hy, hKy, lt_of_not_ge hlt⟩
  choose t ht y hy hKy hJ using h
  obtain ⟨φ₁, y₀, hφ₁, hy₀, -⟩ := exists_weakTendsto_subseq hE hy
  obtain ⟨t₀, ht₀mem, φ₂, hφ₂, ht₀⟩ := tendsto_subseq_of_bounded (x := t ∘ φ₁)
    (Metric.isBounded_sphere (x := (0 : 𝕜)) (r := 1)) (fun n => by simp [ht])
  set ψ := φ₁ ∘ φ₂ with hψdef
  have hψ : StrictMono ψ := hφ₁.comp hφ₂
  have hyψ : WeakTendsto 𝕜 (fun n => y (ψ n)) y₀ := hy₀.comp_strictMono hφ₂
  have htψ : Tendsto (fun n => t (ψ n)) atTop (𝓝 t₀) := ht₀
  have ht₀1 : ‖t₀‖ = 1 := by
    rw [Metric.isClosed_sphere.closure_eq] at ht₀mem
    simpa using ht₀mem
  have hKy₀ : b ≤ ‖K y₀‖ :=
    ge_of_tendsto (tendsto_of_isCompactOperator_of_weakTendsto hK hyψ).norm
      (Eventually.of_forall fun n => hKy _)
  have hy₀0 : y₀ ≠ 0 := by
    rintro rfl
    rw [map_zero, norm_zero] at hKy₀
    linarith
  have hw : WeakTendsto 𝕜 (fun n => T (y (ψ n)) - t (ψ n) • y (ψ n)) (T y₀ - t₀ • y₀) :=
    (hyψ.map T).sub (hyψ.smul htψ)
  have hJlim := tendsto_of_isCompactOperator_of_weakTendsto hJc hw
  have hJ0 : Tendsto (fun n => J (T (y (ψ n)) - t (ψ n) • y (ψ n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => (hJ (ψ n)).le.trans (Nat.one_div_le_one_div (hψ.id_le n)))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have h0 : J (T y₀ - t₀ • y₀) = 0 := tendsto_nhds_unique hJlim hJ0
  have hTy₀ : T y₀ = t₀ • y₀ := sub_eq_zero.1 (hJi (h0.trans (map_zero J).symm))
  exact hna (N.isAttaining_of_apply_eq_smul hT hy₀0 ht₀1 hTy₀)
section Reduction
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [TopologicalSpace.SeparableSpace X]
theorem isAttaining_of_forall_not_isBad_aux (hinf : ¬ FiniteDimensional 𝕜 X)
    (hX : IsReflexive 𝕜 X) (hz : HasScalarTrace 𝕜 X) {J : X →L[𝕜] H}
    (hJc : IsCompactOperator J) (hJi : Function.Injective J) (N : EquivNormPart0 𝕜 X)
    (hN : IsUKK N.dual WeakStarTendsto)
    (hbad : ∀ j k : ℕ, ¬ N.IsBad J (1 / (j + 11)) (1 / (k + 1))) {c : 𝕜} {K : X →L[𝕜] X}
    (hK : IsCompactOperator K) (h1 : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) = 1) :
    N.IsAttaining (c • ContinuousLinearMap.id 𝕜 X + K) := by
  set T := c • ContinuousLinearMap.id 𝕜 X + K with hTdef
  have hc1 : ‖c‖ ≤ 1 := h1 ▸ norm_le_opNorm hX hinf N c hK
  by_contra hna
  have hc1' : ‖c‖ < 1 := by
    rcases hc1.lt_or_eq with h | h
    · exact h
    exfalso
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at h
    obtain ⟨x, hx0, hx⟩ := exists_eigenvector_of_opNorm_le hX hz N hc0 hK (by rw [h1, h])
    exact hna (N.isAttaining_of_apply_eq_smul h1 hx0 h hx)
  have hmax : ∀ n : ℕ, ∃ g : StrongDual 𝕜 X, N.dual g ≤ 1 ∧
      1 - 1 / ((n : ℝ) + 1) < N.dual (g.comp T) := fun n =>
    N.exists_dual_comp_gt (by rw [h1]; linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)])
  choose g hg1 hgT using hmax
  have hgT' : Tendsto (fun n => N.dual ((g n).comp T)) atTop (𝓝 1) := by
    have hlow : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n => (hgT n).le) fun n => ?_
    have := N.dual_comp_le (g n) T
    rw [h1, mul_one] at this
    exact this.trans (hg1 n)
  have hgb : ∀ n, ‖g n‖ ≤ N.dual.lower⁻¹ := fun n => by
    have h := N.dual.norm_le_mul (g n)
    have h' : N.dual.lower⁻¹ * N.dual (g n) ≤ N.dual.lower⁻¹ :=
      mul_le_of_le_one_right (inv_nonneg.2 N.dual.lower_pos.le) (hg1 n)
    exact h.trans h'
  obtain ⟨φ, g₀, hφ, hconv, -⟩ := exists_weakStarTendsto_subseq hgb
  have hf1 : ∀ i, N.dual ((g ∘ φ) i) ≤ 1 := fun i => hg1 _
  have hfT : Tendsto (fun i => N.dual (((g ∘ φ) i).comp T)) atTop (𝓝 1) :=
    hgT'.comp hφ.tendsto_atTop
  have hg₀ : N.dual g₀ < 1 := N.dual_lt_one_of_not_isAttaining hX hN h1 hna hf1 hfT hconv
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt
    (show 0 < min ((1 - ‖c‖) / 4) (1 - N.dual g₀) from lt_min (by linarith) (by linarith))
  have hbj : (1 : ℝ) / ((j : ℝ) + 11) ≤ 1 / ((j : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hb0 : (0 : ℝ) < 1 / ((j : ℝ) + 11) := by positivity
  have hb1 : (1 : ℝ) / ((j : ℝ) + 11) < (1 - ‖c‖) / 4 :=
    hbj.trans_lt (hj.trans_le (min_le_left _ _))
  have hb2 : (1 : ℝ) / ((j : ℝ) + 11) < 1 - N.dual g₀ :=
    hbj.trans_lt (hj.trans_le (min_le_right _ _))
  obtain ⟨a₀, ha₀, hsep⟩ := N.exists_sep hX hJc hJi hK h1 hna hb0
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt ha₀
  refine hbad j k ⟨c, K, ⟨hK, h1, by linarith, fun t ht y hy hKy => ?_, ?_⟩⟩
  · exact hk.le.trans (hsep t ht y hy hKy)
  · exact ⟨g ∘ φ, g₀, hf1, hconv, by linarith, hfT⟩
theorem isAttaining_of_forall_not_isBad (hinf : ¬ FiniteDimensional 𝕜 X)
    (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X) (hz : HasScalarTrace 𝕜 X)
    {J : X →L[𝕜] H} (hJc : IsCompactOperator J) (hJi : Function.Injective J)
    (N : EquivNormPart0 𝕜 X) (hN : IsUKK N.dual WeakStarTendsto)
    (hbad : ∀ j k : ℕ, ¬ N.IsBad J (1 / (j + 11)) (1 / (k + 1))) (T : X →L[𝕜] X) :
    N.IsAttaining T := by
  rcases (N.opNorm_nonneg T).lt_or_eq with hr | hr
  · set r := N.opNorm T with hrdef
    set S : X →L[𝕜] X := ((r⁻¹ : ℝ) : 𝕜) • T with hS
    have hS1 : N.opNorm S = 1 := by
      rw [hS, N.opNorm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hr), inv_mul_cancel₀ hr.ne']
    obtain ⟨c, K, hK, hSK⟩ := hT S
    have hSa : N.IsAttaining S := by
      rw [hSK] at hS1 ⊢
      exact N.isAttaining_of_forall_not_isBad_aux hinf hX hz hJc hJi hN hbad hK hS1
    refine IsAttaining.of_smul (inv_pos.2 hr) hSa
  · obtain ⟨x, hx⟩ := exists_ne_zero_of_not_finiteDimensional hinf
    have hNx : 0 < N x := N.pos_of_ne_zero hx
    have hinv : (0 : ℝ) ≤ (N x)⁻¹ := inv_nonneg.2 hNx.le
    refine ⟨(((N x)⁻¹ : ℝ) : 𝕜) • x, ?_, ?_⟩
    · rw [N.apply_ofReal_smul hinv, inv_mul_cancel₀ hNx.ne']
    · refine le_antisymm ?_ (hr ▸ N.nonneg _)
      have := N.le_opNorm T ((((N x)⁻¹ : ℝ) : 𝕜) • x)
      rw [← hr, zero_mul] at this
      rw [← hr]
      exact this
end Reduction
end EquivNormPart0
end NormAttainmentPart0
end
section
noncomputable section
open Filter Topology
namespace NormAttainmentPart0
structure ParamPart0 (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] where
  x : X
  f : StrongDual 𝕜 X
  a : 𝕜
namespace ParamPart0
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
def c (p : ParamPart0 𝕜 X) : 𝕜 := p.a - p.f p.x
def W (z : StrongDual 𝕜 (X →L[𝕜] X)) (p : ParamPart0 𝕜 X) : StrongDual 𝕜 (X →L[𝕜] X) :=
  ev p.x p.f + p.c • z
variable (N : EquivNormPart0 𝕜 X)
def D (p q : ParamPart0 𝕜 X) : ℝ := N (p.x - q.x) + N.dual (p.f - q.f) + ‖p.a - q.a‖
def H (p : ParamPart0 𝕜 X) : ℝ := 1 - (N p.x + N.dual p.f) / 20
def A (δ : ℝ) (p : ParamPart0 𝕜 X) : ℝ := 1 + δ * H N p
def IsParam (p : ParamPart0 𝕜 X) : Prop :=
  ∃ (y : ℕ → X) (g : ℕ → StrongDual 𝕜 X), (∀ i, N (y i) ≤ 1) ∧ (∀ i, N.dual (g i) ≤ 1) ∧
    WeakTendsto 𝕜 y p.x ∧ WeakStarTendsto g p.f ∧ Tendsto (fun i => g i (y i)) atTop (𝓝 p.a)
def IsGood (ρ : ℝ) (p : ParamPart0 𝕜 X) : Prop :=
  IsParam N p ∧ N p.x ≤ 1 - ρ ∧ N.dual p.f ≤ 1 - ρ ∧ ‖p.a‖ ≤ 1 - ρ ∧ ρ ≤ ‖p.c‖
def Conv (p : ℕ → ParamPart0 𝕜 X) (q : ParamPart0 𝕜 X) : Prop :=
  WeakTendsto 𝕜 (fun i => (p i).x) q.x ∧ WeakStarTendsto (fun i => (p i).f) q.f ∧
    Tendsto (fun i => (p i).a) atTop (𝓝 q.a)
variable {N}
theorem W_apply (z : StrongDual 𝕜 (X →L[𝕜] X)) (p : ParamPart0 𝕜 X) (T : X →L[𝕜] X) :
    p.W z T = p.f (T p.x) + p.c * z T := rfl
theorem W_apply_smul_add {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1) {K : X →L[𝕜] X} (hzK : z K = 0) (p : ParamPart0 𝕜 X)
    (c : 𝕜) : p.W z (c • ContinuousLinearMap.id 𝕜 X + K) = c * p.a + p.f (K p.x) := by
  rw [W_apply, map_add, map_smul, hz1, hzK, smul_eq_mul, mul_one, add_zero]
  simp only [ParamPart0.c, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul, smul_eq_mul]
  ring
theorem IsParam.zero : IsParam N (⟨0, 0, 0⟩ : ParamPart0 𝕜 X) := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => by simp, fun _ => by simp,
    WeakTendsto.const 0, WeakStarTendsto.const 0, ?_⟩
  simp
theorem IsParam.bounds {p : ParamPart0 𝕜 X} (h : IsParam N p) :
    N p.x ≤ 1 ∧ N.dual p.f ≤ 1 ∧ ‖p.a‖ ≤ 1 := by
  obtain ⟨y, g, hy, hg, hyx, hgf, ha⟩ := h
  refine ⟨N.le_of_weakTendsto hyx (Eventually.of_forall hy),
    N.dual_le_of_weakStarTendsto hgf (Eventually.of_forall hg), ?_⟩
  refine le_of_tendsto ha.norm (Eventually.of_forall fun i => ?_)
  have h1 := N.norm_apply_le_dual_mul (g i) (y i)
  have h2 : N.dual (g i) * N (y i) ≤ 1 * 1 :=
    mul_le_mul (hg i) (hy i) (N.nonneg _) zero_le_one
  linarith
theorem IsGood.isParam {ρ : ℝ} {p : ParamPart0 𝕜 X} (h : IsGood N ρ p) : IsParam N p := h.1
theorem D_comm (p q : ParamPart0 𝕜 X) : D N p q = D N q p := by
  rw [D, D, N.map_sub_rev, N.dual.map_sub_rev, norm_sub_rev]
theorem D_nonneg (p q : ParamPart0 𝕜 X) : 0 ≤ D N p q := by
  have := N.nonneg (p.x - q.x)
  have := N.dual.nonneg (p.f - q.f)
  have := norm_nonneg (p.a - q.a)
  rw [D]
  linarith
theorem D_triangle (p q r : ParamPart0 𝕜 X) : D N p r ≤ D N p q + D N q r := by
  have h1 : N (p.x - r.x) ≤ N (p.x - q.x) + N (q.x - r.x) := by
    rw [← sub_add_sub_cancel p.x q.x r.x]
    exact map_add_le_add N _ _
  have h2 : N.dual (p.f - r.f) ≤ N.dual (p.f - q.f) + N.dual (q.f - r.f) := by
    rw [← sub_add_sub_cancel p.f q.f r.f]
    exact map_add_le_add N.dual _ _
  have h3 : ‖p.a - r.a‖ ≤ ‖p.a - q.a‖ + ‖q.a - r.a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  simp only [D]
  linarith
theorem exists_conv_subseq [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    {p : ℕ → ParamPart0 𝕜 X} {C : ℝ} (hx : ∀ i, N (p i).x ≤ C) (hf : ∀ i, N.dual (p i).f ≤ C)
    (ha : ∀ i, ‖(p i).a‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (q : ParamPart0 𝕜 X), StrictMono φ ∧ Conv (p ∘ φ) q := by
  have h1 : ∀ i, ‖(p i).x‖ ≤ N.lower⁻¹ * C := fun i =>
    (N.norm_le_mul _).trans (mul_le_mul_of_nonneg_left (hx i) (inv_nonneg.2 N.lower_pos.le))
  obtain ⟨φ₁, x, hφ₁, hx₁, -⟩ := exists_weakTendsto_subseq hX h1
  have h2 : ∀ i, ‖(p (φ₁ i)).f‖ ≤ N.dual.lower⁻¹ * C := fun i =>
    (N.dual.norm_le_mul _).trans
      (mul_le_mul_of_nonneg_left (hf _) (inv_nonneg.2 N.dual.lower_pos.le))
  obtain ⟨φ₂, f, hφ₂, hf₂, -⟩ := exists_weakStarTendsto_subseq h2
  have h3 : ∀ i, (p (φ₁ (φ₂ i))).a ∈ Metric.closedBall (0 : 𝕜) C := fun i => by
    simpa using ha _
  obtain ⟨a, -, φ₃, hφ₃, ha₃⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall h3
  exact ⟨φ₁ ∘ φ₂ ∘ φ₃, ⟨x, f, a⟩, hφ₁.comp (hφ₂.comp hφ₃),
    (hx₁.comp_strictMono hφ₂).comp_strictMono hφ₃, hf₂.comp_strictMono hφ₃, ha₃⟩
omit [NormedSpace 𝕜 X] in
theorem tendsto_of_denseRange_of_lipschitz {E : Type*} [PseudoMetricSpace E] {F : ℕ → E → 𝕜}
    {G : E → 𝕜} {L : ℝ} (hF : ∀ i x y, ‖F i x - F i y‖ ≤ L * dist x y)
    (hG : ∀ x y, ‖G x - G y‖ ≤ L * dist x y) {w : ℕ → E} (hw : DenseRange w)
    (h : ∀ m, Tendsto (fun i => F i (w m)) atTop (𝓝 (G (w m)))) (x : E) :
    Tendsto (fun i => F i x) atTop (𝓝 (G x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hL : 0 < 3 * (|L| + 1) := by positivity
  obtain ⟨m, hm⟩ := hw.exists_dist_lt x (div_pos hε hL)
  obtain ⟨I, hI⟩ := Metric.tendsto_atTop.1 (h m) (ε / 3) (by positivity)
  refine ⟨I, fun i hi => ?_⟩
  have h1 := hF i x (w m)
  have h2 := hG (w m) x
  have h3 := hI i hi
  rw [dist_eq_norm] at h3 ⊢
  have hd : L * dist x (w m) ≤ ε / 3 := by
    calc L * dist x (w m) ≤ |L| * dist x (w m) :=
          mul_le_mul_of_nonneg_right (le_abs_self L) dist_nonneg
      _ ≤ (|L| + 1) * (ε / (3 * (|L| + 1))) :=
          mul_le_mul (by linarith) hm.le dist_nonneg (by positivity)
      _ = ε / 3 := by field_simp
  have hd' : L * dist (w m) x ≤ ε / 3 := by rwa [dist_comm]
  calc ‖F i x - G x‖ = ‖(F i x - F i (w m)) + (F i (w m) - G (w m)) + (G (w m) - G x)‖ := by
        congr 1; ring
    _ ≤ ‖F i x - F i (w m)‖ + ‖F i (w m) - G (w m)‖ + ‖G (w m) - G x‖ := norm_add₃_le
    _ < ε := by linarith
omit [NormedSpace 𝕜 X] in
theorem tendsto_of_dist_le_one_div {u v : ℕ → 𝕜} {a : 𝕜}
    (h : ∀ᶠ i in atTop, dist (u i) (v i) ≤ 1 / ((i : ℝ) + 1)) (hv : Tendsto v atTop (𝓝 a)) :
    Tendsto u atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero] at hv ⊢
  have h0 : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1) + dist (v i) a) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add hv
  refine squeeze_zero' (Eventually.of_forall fun i => dist_nonneg) (h.mono fun i hi => ?_) h0
  linarith [dist_triangle (u i) (v i) a]
theorem IsParam.of_conv [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    {p : ℕ → ParamPart0 𝕜 X} {q : ParamPart0 𝕜 X} (hp : ∀ i, IsParam N (p i)) (hpq : Conv p q) :
    IsParam N q := by
  have : TopologicalSpace.SeparableSpace (StrongDual 𝕜 X) :=
    separableSpace_dual_of_isReflexive hX
  obtain ⟨φ, hφ⟩ := TopologicalSpace.exists_dense_seq (StrongDual 𝕜 X)
  obtain ⟨w, hw⟩ := TopologicalSpace.exists_dense_seq X
  choose y g hy hg hyx hgf ha using hp
  have hk : ∀ i, ∃ k, (∀ m ∈ Finset.range (i + 1),
      dist (φ m (y i k)) (φ m (p i).x) ≤ 1 / ((i : ℝ) + 1) ∧
        dist (g i k (w m)) ((p i).f (w m)) ≤ 1 / ((i : ℝ) + 1)) ∧
      dist (g i k (y i k)) (p i).a ≤ 1 / ((i : ℝ) + 1) := by
    intro i
    have hpos : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    have h1 : ∀ᶠ k in atTop, ∀ m ∈ Finset.range (i + 1),
        dist (φ m (y i k)) (φ m (p i).x) ≤ 1 / ((i : ℝ) + 1) ∧
          dist (g i k (w m)) ((p i).f (w m)) ≤ 1 / ((i : ℝ) + 1) := by
      rw [Filter.eventually_all_finset]
      intro m _
      exact ((hyx i (φ m)).eventually (Metric.closedBall_mem_nhds _ hpos)).and
        ((hgf i (w m)).eventually (Metric.closedBall_mem_nhds _ hpos))
    exact (h1.and ((ha i).eventually (Metric.closedBall_mem_nhds _ hpos))).exists
  choose k hk using hk
  obtain ⟨hqx, hqf, hqa⟩ := hpq
  have hmem : ∀ m, ∀ᶠ i in atTop, m ∈ Finset.range (i + 1) := fun m =>
    eventually_atTop.2 ⟨m, fun i hi => Finset.mem_range.2 (by omega)⟩
  refine ⟨fun i => y i (k i), fun i => g i (k i), fun i => hy i _, fun i => hg i _, ?_, ?_, ?_⟩
  ·
    have hB : ∀ i, ‖y i (k i)‖ ≤ N.lower⁻¹ := fun i => by
      simpa using (N.norm_le_mul (y i (k i))).trans
        (mul_le_mul_of_nonneg_left (hy i _) (inv_nonneg.2 N.lower_pos.le))
    intro ψ
    refine tendsto_of_denseRange_of_lipschitz (F := fun i ψ => ψ (y i (k i)))
      (G := fun ψ => ψ q.x) (L := max N.lower⁻¹ ‖q.x‖) (fun i ψ₁ ψ₂ => ?_) (fun ψ₁ ψ₂ => ?_) hφ
      (fun m => ?_) ψ
    · rw [← sub_apply, dist_eq_norm, mul_comm]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left ((hB i).trans (le_max_left _ _)) (norm_nonneg _))
    · rw [← sub_apply, dist_eq_norm, mul_comm]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
    · exact tendsto_of_dist_le_one_div ((hmem m).mono fun i hi => ((hk i).1 m hi).1) (hqx (φ m))
  ·
    have hB : ∀ i, ‖g i (k i)‖ ≤ N.dual.lower⁻¹ := fun i => by
      simpa using (N.dual.norm_le_mul (g i (k i))).trans
        (mul_le_mul_of_nonneg_left (hg i _) (inv_nonneg.2 N.dual.lower_pos.le))
    intro v
    refine tendsto_of_denseRange_of_lipschitz (F := fun i v => g i (k i) v)
      (G := fun v => q.f v) (L := max N.dual.lower⁻¹ ‖q.f‖) (fun i v₁ v₂ => ?_)
      (fun v₁ v₂ => ?_) hw (fun m => ?_) v
    · rw [← map_sub, dist_eq_norm]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((hB i).trans (le_max_left _ _)) (norm_nonneg _))
    · rw [← map_sub, dist_eq_norm]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    · exact tendsto_of_dist_le_one_div ((hmem m).mono fun i hi => ((hk i).1 m hi).2) (hqf (w m))
  · exact tendsto_of_dist_le_one_div (Eventually.of_forall fun i => (hk i).2) hqa
theorem tendsto_apply_compact {g : ℕ → StrongDual 𝕜 X} {f : StrongDual 𝕜 X} {B : ℝ}
    (hg : ∀ i, N.dual (g i) ≤ B) (hgf : WeakStarTendsto g f) {K : X →L[𝕜] X}
    (hK : IsCompactOperator K) {y : ℕ → X} {x : X} (hyx : WeakTendsto 𝕜 y x) :
    Tendsto (fun i => g i (K (y i))) atTop (𝓝 (f (K x))) := by
  have hKy := tendsto_of_isCompactOperator_of_weakTendsto hK hyx
  have hN : Tendsto (fun i => N (K (y i) - K x)) atTop (𝓝 0) :=
    N.tendsto_zero_of_tendsto_zero (tendsto_sub_nhds_zero_iff.2 hKy)
  have h1 : Tendsto (fun i => g i (K (y i)) - g i (K x)) atTop (𝓝 0) := by
    have := hN.const_mul B
    rw [mul_zero] at this
    refine squeeze_zero_norm (fun i => ?_) this
    rw [← map_sub]
    exact (N.norm_apply_le_dual_mul _ _).trans (mul_le_mul_of_nonneg_right (hg i) (N.nonneg _))
  have h2 := h1.add (hgf (K x))
  simp only [sub_add_cancel, zero_add] at h2
  exact h2
theorem tendsto_apply_of_defining (hT : IsScalarPlusCompact 𝕜 X)
    {z : StrongDual 𝕜 (X →L[𝕜] X)} (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {p : ParamPart0 𝕜 X}
    {y : ℕ → X} {g : ℕ → StrongDual 𝕜 X} (hg : ∀ i, N.dual (g i) ≤ 1)
    (hyx : WeakTendsto 𝕜 y p.x) (hgf : WeakStarTendsto g p.f)
    (ha : Tendsto (fun i => g i (y i)) atTop (𝓝 p.a)) (T : X →L[𝕜] X) :
    Tendsto (fun i => g i (T (y i))) atTop (𝓝 (p.W z T)) := by
  obtain ⟨c, K, hK, rfl⟩ := hT T
  rw [W_apply_smul_add hz1 (hzK K hK)]
  refine ((ha.const_mul c).add (tendsto_apply_compact hg hgf hK hyx)).congr fun i => ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
    smul_eq_mul]
theorem tendsto_W_of_conv (hT : IsScalarPlusCompact 𝕜 X)
    {z : StrongDual 𝕜 (X →L[𝕜] X)} (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {p : ℕ → ParamPart0 𝕜 X}
    {q : ParamPart0 𝕜 X} (hf : ∀ i, N.dual (p i).f ≤ 1) (hpq : Conv p q) (T : X →L[𝕜] X) :
    Tendsto (fun i => (p i).W z T) atTop (𝓝 (q.W z T)) := by
  obtain ⟨hx, hfc, ha⟩ := hpq
  obtain ⟨c, K, hK, rfl⟩ := hT T
  simp only [W_apply_smul_add hz1 (hzK K hK)]
  exact (ha.const_mul c).add (tendsto_apply_compact hf hfc hK hx)
theorem norm_c_sub_le {p q : ParamPart0 𝕜 X} (hpf : N.dual p.f ≤ 1) (hqx : N q.x ≤ 1) :
    ‖p.c - q.c‖ ≤ D N p q := by
  have h1 : ‖p.f (p.x - q.x)‖ ≤ N (p.x - q.x) :=
    calc _ ≤ N.dual p.f * N (p.x - q.x) := N.norm_apply_le_dual_mul _ _
      _ ≤ 1 * N (p.x - q.x) := mul_le_mul_of_nonneg_right hpf (N.nonneg _)
      _ = _ := one_mul _
  have h2 : ‖(p.f - q.f) q.x‖ ≤ N.dual (p.f - q.f) :=
    calc _ ≤ N.dual (p.f - q.f) * N q.x := N.norm_apply_le_dual_mul _ _
      _ ≤ N.dual (p.f - q.f) * 1 := mul_le_mul_of_nonneg_left hqx (N.dual.nonneg _)
      _ = _ := mul_one _
  have heq : p.c - q.c = (p.a - q.a) - (p.f (p.x - q.x) + (p.f - q.f) q.x) := by
    simp only [c, map_sub, sub_apply]
    ring
  rw [heq, D]
  calc _ ≤ ‖p.a - q.a‖ + (‖p.f (p.x - q.x)‖ + ‖(p.f - q.f) q.x‖) :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ _ := by linarith
theorem norm_W_sub_le {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T) {p q : ParamPart0 𝕜 X} (hpf : N.dual p.f ≤ 1)
    (hqx : N q.x ≤ 1) (T : X →L[𝕜] X) :
    ‖p.W z T - q.W z T‖ ≤ 2 * D N p q * N.opNorm T := by
  have hT := N.opNorm_nonneg T
  have h1 : ‖p.f (T (p.x - q.x))‖ ≤ N.opNorm T * N (p.x - q.x) :=
    calc _ ≤ N.dual p.f * N (T (p.x - q.x)) := N.norm_apply_le_dual_mul _ _
      _ ≤ 1 * (N.opNorm T * N (p.x - q.x)) :=
          mul_le_mul hpf (N.le_opNorm _ _) (N.nonneg _) zero_le_one
      _ = _ := one_mul _
  have h2 : ‖(p.f - q.f) (T q.x)‖ ≤ N.dual (p.f - q.f) * N.opNorm T :=
    calc _ ≤ N.dual (p.f - q.f) * N (T q.x) := N.norm_apply_le_dual_mul _ _
      _ ≤ N.dual (p.f - q.f) * (N.opNorm T * 1) :=
          mul_le_mul_of_nonneg_left ((N.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left hqx hT)) (N.dual.nonneg _)
      _ = _ := by ring
  have h3 : ‖(p.c - q.c) * z T‖ ≤ D N p q * N.opNorm T := by
    rw [norm_mul]
    exact mul_le_mul (norm_c_sub_le hpf hqx) (hz T) (norm_nonneg _) (D_nonneg _ _)
  have heq : p.W z T - q.W z T =
      p.f (T (p.x - q.x)) + (p.f - q.f) (T q.x) + (p.c - q.c) * z T := by
    simp only [W_apply, map_sub, sub_apply]
    ring
  have hD : N (p.x - q.x) + N.dual (p.f - q.f) ≤ D N p q := by
    rw [D]
    linarith [norm_nonneg (p.a - q.a)]
  rw [heq]
  calc _ ≤ ‖p.f (T (p.x - q.x))‖ + ‖(p.f - q.f) (T q.x)‖ + ‖(p.c - q.c) * z T‖ :=
        norm_add₃_le
    _ ≤ N.opNorm T * N (p.x - q.x) + N.dual (p.f - q.f) * N.opNorm T +
        D N p q * N.opNorm T := by gcongr
    _ ≤ 2 * D N p q * N.opNorm T := by nlinarith [mul_le_mul_of_nonneg_left hD hT]
theorem abs_H_sub_le (p q : ParamPart0 𝕜 X) : |H N p - H N q| ≤ D N p q / 20 := by
  have h1 := abs_le.1 (N.abs_sub_le p.x q.x)
  have h2 := abs_le.1 (N.dual.abs_sub_le p.f q.f)
  have h3 := norm_nonneg (p.a - q.a)
  simp only [H, D]
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
theorem H_mem {p : ParamPart0 𝕜 X} (hx : N p.x ≤ 1) (hf : N.dual p.f ≤ 1) :
    9 / 10 ≤ H N p ∧ H N p ≤ 1 := by
  have := N.nonneg p.x
  have := N.dual.nonneg p.f
  constructor <;> · rw [H]; linarith
theorem A_mem {δ : ℝ} (hδ : 0 ≤ δ) {p : ParamPart0 𝕜 X} (hx : N p.x ≤ 1) (hf : N.dual p.f ≤ 1) :
    1 + 9 / 10 * δ ≤ A N δ p ∧ A N δ p ≤ 1 + δ := by
  obtain ⟨h1, h2⟩ := H_mem hx hf
  constructor <;> · rw [A]; nlinarith
end ParamPart0
end NormAttainmentPart0
end
section
noncomputable section
open Filter Topology Real Bornology Metric
open scoped ComplexOrder Pointwise
namespace NormAttainmentPart0
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
section SeminormClass
variable {F : Type*} [FunLike F E ℝ] [SeminormClass F 𝕜 E]
theorem absConvex_setOf_le (p : F) (c : ℝ) : AbsConvex 𝕜 {x | p x ≤ c} := by
  refine ⟨fun a ha y hy => ?_, fun x hx y hy a b ha hb hab => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hy
    show p (a • z) ≤ c
    rw [map_smul_eq_mul]
    exact (mul_le_of_le_one_left (apply_nonneg p z) ha).trans hz
  · have h1 : ‖a‖ + ‖b‖ = 1 := by
      have : ((‖a‖ + ‖b‖ : ℝ) : 𝕜) = 1 := by
        rw [RCLike.ofReal_add, RCLike.norm_of_nonneg' ha, RCLike.norm_of_nonneg' hb, hab]
      exact_mod_cast this
    show p (a • x + b • y) ≤ c
    calc p (a • x + b • y) ≤ p (a • x) + p (b • y) := map_add_le_add p _ _
      _ = ‖a‖ * p x + ‖b‖ * p y := by rw [map_smul_eq_mul, map_smul_eq_mul]
      _ ≤ ‖a‖ * c + ‖b‖ * c := by
        gcongr
        · exact hx
        · exact hy
      _ = c := by rw [← add_mul, h1, one_mul]
theorem closedAbsConvexHull_subset_setOf_le {p : F} (hp : Continuous p) {S : Set E} {c : ℝ}
    (h : ∀ s ∈ S, p s ≤ c) : closedAbsConvexHull 𝕜 S ⊆ {x | p x ≤ c} :=
  closedAbsConvexHull_min h (absConvex_setOf_le p c) (isClosed_le hp continuous_const)
end SeminormClass
variable {S : Set E}
theorem closedAbsConvexHull_subset_setOf_norm_apply_le (f : StrongDual 𝕜 E) {c : ℝ}
    (h : ∀ s ∈ S, ‖f s‖ ≤ c) : closedAbsConvexHull 𝕜 S ⊆ {x | ‖f x‖ ≤ c} :=
  closedAbsConvexHull_subset_setOf_le (p := (normSeminorm 𝕜 𝕜).comp f.toLinearMap)
    (continuous_norm.comp f.continuous) h
theorem nonempty_of_closedAbsConvexHull_mem_nhds (h : closedAbsConvexHull 𝕜 S ∈ 𝓝 (0 : E)) :
    S.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  have h1 : closedAbsConvexHull 𝕜 (∅ : Set E) ⊆ ∅ :=
    closedAbsConvexHull_min subset_rfl AbsConvex.empty isClosed_empty
  exact h1 (mem_of_mem_nhds h)
theorem closedAbsConvexHull_mem_nhds_of_mem_nhds (h : S ∈ 𝓝 (0 : E)) :
    closedAbsConvexHull 𝕜 S ∈ 𝓝 (0 : E) :=
  mem_of_superset h subset_closedAbsConvexHull
theorem gauge_eq_sInf_ofReal_smul {X : Type*} [AddCommGroup X] [Module 𝕜 X] [Module ℝ X]
    [IsScalarTower ℝ 𝕜 X] (s : Set X) (x : X) :
    gauge s x = sInf {r : ℝ | 0 < r ∧ x ∈ (r : 𝕜) • s} := by
  have hs : ∀ r : ℝ, ((r : 𝕜) • s : Set X) = r • s := fun r => by
    ext y
    simp only [Set.mem_smul_set, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  simp only [gauge_def, hs]
  rfl
namespace EquivNormPart0
theorem apply_le_div_mul_of_forall_le {F : Type*} [FunLike F E ℝ] [SeminormClass F 𝕜 E] (p : F)
    (M : EquivNormPart0 𝕜 E) {t c : ℝ} (ht : 0 < t) (h : ∀ x, M x ≤ t → p x ≤ c) (x : E) :
    p x ≤ c / t * M x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hM := M.pos_of_ne_zero hx
  have key := h (((t / M x : ℝ) : 𝕜) • x) (by
    rw [M.apply_ofReal_smul (div_nonneg ht.le hM.le), div_mul_cancel₀ _ hM.ne'])
  rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (div_pos ht hM), div_mul_eq_mul_div,
    div_le_iff₀ hM] at key
  rw [div_mul_eq_mul_div, le_div_iff₀ ht]
  linarith
theorem setOf_le_mem_nhds (N : EquivNormPart0 𝕜 E) {t : ℝ} (ht : 0 < t) :
    {x | N x ≤ t} ∈ 𝓝 (0 : E) :=
  (N.continuous.tendsto 0).eventually_le_const (by rwa [map_zero])
theorem isBounded_of_forall_le (N : EquivNormPart0 𝕜 E) {t : ℝ} (h : ∀ s ∈ S, N s ≤ t) :
    IsBounded S :=
  isBounded_iff_forall_norm_le.2 ⟨N.lower⁻¹ * t, fun s hs =>
    (N.norm_le_mul s).trans (mul_le_mul_of_nonneg_left (h s hs) (inv_nonneg.2 N.lower_pos.le))⟩
theorem closedAbsConvexHull_mem_nhds_of_forall_le (N : EquivNormPart0 𝕜 E) {a : ℝ} (ha : 0 < a)
    (h : ∀ x, N x ≤ a → x ∈ closedAbsConvexHull 𝕜 S) : closedAbsConvexHull 𝕜 S ∈ 𝓝 (0 : E) :=
  mem_of_superset (N.setOf_le_mem_nhds ha) h
theorem closedAbsConvexHull_setOf_le_one_union_mem_nhds (N : EquivNormPart0 𝕜 E) (T : Set E) :
    closedAbsConvexHull 𝕜 ({x | N x ≤ 1} ∪ T) ∈ 𝓝 (0 : E) :=
  closedAbsConvexHull_mem_nhds_of_mem_nhds
    (mem_of_superset (N.setOf_le_mem_nhds one_pos) Set.subset_union_left)
theorem isBounded_setOf_le_one_union (N : EquivNormPart0 𝕜 E) {T : Set E} {c : ℝ}
    (hT : ∀ s ∈ T, N s ≤ c) : IsBounded ({x | N x ≤ 1} ∪ T) :=
  N.isBounded_of_forall_le (t := max 1 c) fun s hs => by
    rcases hs with hs | hs
    · exact le_trans hs (le_max_left _ _)
    · exact (hT s hs).trans (le_max_right _ _)
section RealScalars
variable [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
theorem convex_closedAbsConvexHull_real (S : Set E) : Convex ℝ (closedAbsConvexHull 𝕜 S) :=
  convex_RCLike_iff_convex_real.1 (absConvex_convexClosedHull (𝕜 := 𝕜)).2
def gaugeHull (S : Set E) (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S) :
    EquivNormPart0 𝕜 E where
  toSeminorm := gaugeSeminorm (𝕜 := 𝕜) (absConvex_convexClosedHull (𝕜 := 𝕜)).1
    (convex_closedAbsConvexHull_real S) (absorbent_nhds_zero h0)
  exists_bounds' := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h0
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
    have hR1 : 0 < max R 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hsub : closedAbsConvexHull 𝕜 S ⊆ closedBall 0 (max R 1) := by
      intro x hx
      have := closedAbsConvexHull_subset_setOf_le (p := normSeminorm 𝕜 E) continuous_norm
        (fun s hs => (hR s hs).trans (le_max_left R 1)) hx
      simpa using this
    refine ⟨(max R 1)⁻¹, r⁻¹, inv_pos.2 hR1, fun x => ⟨?_, ?_⟩⟩
    · have := le_gauge_of_subset_closedBall (absorbent_nhds_zero h0) hR1.le hsub (x := x)
      rw [inv_mul_eq_div]
      exact this
    · have := mul_gauge_le_norm hball (x := x)
      rw [inv_mul_eq_div, le_div_iff₀ hr, mul_comm]
      exact this
theorem gaugeHull_apply (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S) (x : E) :
    gaugeHull S h0 hb x = gauge (closedAbsConvexHull 𝕜 S) x := rfl
theorem gaugeHull_le_one_iff (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S) {x : E} :
    gaugeHull S h0 hb x ≤ 1 ↔ x ∈ closedAbsConvexHull 𝕜 S := by
  rw [gaugeHull_apply, gauge_le_one_iff_mem_closure (convex_closedAbsConvexHull_real S) h0,
    isClosed_closedAbsConvexHull.closure_eq]
end RealScalars
variable (𝕜) in
open scoped Classical in
def ofSet (S : Set E) : EquivNormPart0 𝕜 E :=
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  haveI : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  if h : closedAbsConvexHull 𝕜 S ∈ 𝓝 0 ∧ IsBounded S then gaugeHull S h.1 h.2 else ref 𝕜 E
theorem ofSet_eq_ref_of_not (h : ¬(closedAbsConvexHull 𝕜 S ∈ 𝓝 0 ∧ IsBounded S)) :
    ofSet 𝕜 S = ref 𝕜 E := by
  classical
  rw [ofSet, dite_eq_rightPart0 h]
theorem ofSet_apply_eq_sInf (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S) (x : E) :
    ofSet 𝕜 S x = sInf {r : ℝ | 0 < r ∧ x ∈ (r : 𝕜) • closedAbsConvexHull 𝕜 S} := by
  classical
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  rw [ofSet, dite_eq_leftPart0 ⟨h0, hb⟩, gaugeHull_apply]
  exact gauge_eq_sInf_ofReal_smul _ x
theorem ofSet_apply_eq_gauge [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S) (x : E) :
    ofSet 𝕜 S x = gauge (closedAbsConvexHull 𝕜 S) x := by
  rw [ofSet_apply_eq_sInf h0 hb, gauge_eq_sInf_ofReal_smul (𝕜 := 𝕜)]
theorem ofSet_le_one_iff (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S) {x : E} :
    ofSet 𝕜 S x ≤ 1 ↔ x ∈ closedAbsConvexHull 𝕜 S := by
  classical
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  rw [ofSet, dite_eq_leftPart0 ⟨h0, hb⟩]
  exact gaugeHull_le_one_iff h0 hb
theorem ofSet_le_one_iff_mem_closure (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S)
    {x : E} : ofSet 𝕜 S x ≤ 1 ↔ x ∈ closure (absConvexHull 𝕜 S) := by
  rw [← closedAbsConvexHull_eq_closure_absConvexHull]
  exact ofSet_le_one_iff h0 hb
theorem ofSet_le_one_of_mem (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S) {x : E}
    (hx : x ∈ S) : ofSet 𝕜 S x ≤ 1 :=
  (ofSet_le_one_iff h0 hb).2 (subset_closedAbsConvexHull hx)
theorem ofSet_le_iff_mem_smul (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S) {x : E}
    {t : ℝ} (ht : 0 < t) : ofSet 𝕜 S x ≤ t ↔ x ∈ (t : 𝕜) • closedAbsConvexHull 𝕜 S := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (RCLike.ofReal_ne_zero.2 ht.ne'),
    ← ofSet_le_one_iff h0 hb, ← RCLike.ofReal_inv,
    (ofSet 𝕜 S).apply_ofReal_smul (inv_nonneg.2 ht.le), inv_mul_le_iff₀ ht, mul_one]
theorem dual_ofSet_le_iff (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S)
    {f : StrongDual 𝕜 E} {c : ℝ} (hc : 0 ≤ c) :
    (ofSet 𝕜 S).dual f ≤ c ↔ ∀ s ∈ S, ‖f s‖ ≤ c := by
  refine ⟨fun h s hs => ?_, fun h => (ofSet 𝕜 S).dual_le hc fun x => ?_⟩
  · calc ‖f s‖ ≤ (ofSet 𝕜 S).dual f * ofSet 𝕜 S s := (ofSet 𝕜 S).norm_apply_le_dual_mul f s
      _ ≤ c * 1 := mul_le_mul h (ofSet_le_one_of_mem h0 hb hs) (apply_nonneg _ _) hc
      _ = c := mul_one c
  · have := apply_le_div_mul_of_forall_le ((normSeminorm 𝕜 𝕜).comp f.toLinearMap) (ofSet 𝕜 S)
      one_pos (c := c) (fun y hy => closedAbsConvexHull_subset_setOf_norm_apply_le f h
        ((ofSet_le_one_iff h0 hb).1 hy)) x
    rwa [div_one] at this
theorem dual_ofSet_le_one_iff_mem_polar (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S)
    {f : StrongDual 𝕜 E} : (ofSet 𝕜 S).dual f ≤ 1 ↔ f ∈ StrongDual.polar 𝕜 S := by
  rw [dual_ofSet_le_iff h0 hb zero_le_one, StrongDual.mem_polar_iff]
theorem norm_apply_le_dual_ofSet (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S)
    (f : StrongDual 𝕜 E) {s : E} (hs : s ∈ S) : ‖f s‖ ≤ (ofSet 𝕜 S).dual f :=
  (dual_ofSet_le_iff h0 hb (apply_nonneg _ _)).1 le_rfl s hs
theorem dual_ofSet_eq_iSup (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S)
    (f : StrongDual 𝕜 E) : (ofSet 𝕜 S).dual f = ⨆ s : S, ‖f s‖ := by
  refine le_antisymm ?_
    (Real.iSup_le (fun s => norm_apply_le_dual_ofSet h0 hb f s.2) (apply_nonneg _ _))
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
  have hbdd : BddAbove (Set.range fun s : S => ‖f s‖) := ⟨‖f‖ * R, by
    rintro _ ⟨s, rfl⟩
    exact (f.le_opNorm s).trans (mul_le_mul_of_nonneg_left (hR s s.2) (norm_nonneg f))⟩
  exact (dual_ofSet_le_iff h0 hb (Real.iSup_nonneg fun _ => norm_nonneg _)).2 fun s hs =>
    le_ciSup hbdd (⟨s, hs⟩ : S)
theorem exists_lt_norm_apply_of_lt_dual_ofSet (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0)
    (hb : IsBounded S) {f : StrongDual 𝕜 E} {t : ℝ} (h : t < (ofSet 𝕜 S).dual f) :
    ∃ s ∈ S, t < ‖f s‖ := by
  by_contra hcon
  push Not at hcon
  rcases lt_or_ge t 0 with ht | ht
  · obtain ⟨s, hs⟩ := nonempty_of_closedAbsConvexHull_mem_nhds h0
    exact absurd (hcon s hs) (not_le.2 (ht.trans_le (norm_nonneg _)))
  · exact absurd ((dual_ofSet_le_iff h0 hb ht).2 hcon) (not_le.2 h)
theorem ofSet_le_iff_forall (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S) {x : E}
    {t : ℝ} : ofSet 𝕜 S x ≤ t ↔ ∀ f : StrongDual 𝕜 E, (∀ s ∈ S, ‖f s‖ ≤ 1) → ‖f x‖ ≤ t := by
  refine ⟨fun hx f hf => ?_, fun h => ?_⟩
  · calc ‖f x‖ ≤ (ofSet 𝕜 S).dual f * ofSet 𝕜 S x := (ofSet 𝕜 S).norm_apply_le_dual_mul f x
      _ ≤ 1 * t := mul_le_mul ((dual_ofSet_le_iff h0 hb zero_le_one).2 hf) hx
          (apply_nonneg _ _) zero_le_one
      _ = t := one_mul t
  · obtain ⟨f, hf, hfx⟩ := (ofSet 𝕜 S).exists_dual_le_one x
    have := h f ((dual_ofSet_le_iff h0 hb zero_le_one).1 hf)
    rwa [hfx, RCLike.norm_ofReal, abs_of_nonneg (apply_nonneg _ _)] at this
theorem mem_closedAbsConvexHull_iff_forall (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0)
    (hb : IsBounded S) {x : E} :
    x ∈ closedAbsConvexHull 𝕜 S ↔ ∀ f : StrongDual 𝕜 E, (∀ s ∈ S, ‖f s‖ ≤ 1) → ‖f x‖ ≤ 1 := by
  rw [← ofSet_le_one_iff h0 hb, ofSet_le_iff_forall h0 hb]
theorem ofSet_le_of_subset {T : Set E} (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded T)
    (hST : S ⊆ T) (x : E) : ofSet 𝕜 T x ≤ ofSet 𝕜 S x := by
  have hmono := (closedAbsConvexHull 𝕜).monotone hST
  have h0T : closedAbsConvexHull 𝕜 T ∈ 𝓝 0 := mem_of_superset h0 hmono
  have := apply_le_div_mul_of_forall_le (ofSet 𝕜 T) (ofSet 𝕜 S) one_pos (c := 1)
    (fun y hy => (ofSet_le_one_iff h0T hb).2 (hmono ((ofSet_le_one_iff h0 (hb.subset hST)).1 hy)))
    x
  rwa [div_one, one_mul] at this
theorem le_mul_ofSet (N : EquivNormPart0 𝕜 E) (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) {b : ℝ}
    (hS : ∀ s ∈ S, N s ≤ b) (x : E) : N x ≤ b * ofSet 𝕜 S x := by
  have hb := N.isBounded_of_forall_le hS
  have := apply_le_div_mul_of_forall_le N (ofSet 𝕜 S) one_pos (c := b) (fun y hy =>
    closedAbsConvexHull_subset_setOf_le N.continuous hS ((ofSet_le_one_iff h0 hb).1 hy)) x
  rwa [div_one] at this
theorem ofSet_le_inv_mul (N : EquivNormPart0 𝕜 E) {a : ℝ} (ha : 0 < a)
    (hK : ∀ x, N x ≤ a → x ∈ closedAbsConvexHull 𝕜 S) (hb : IsBounded S) (x : E) :
    ofSet 𝕜 S x ≤ a⁻¹ * N x := by
  have h0 := N.closedAbsConvexHull_mem_nhds_of_forall_le ha hK
  have := apply_le_div_mul_of_forall_le (ofSet 𝕜 S) N ha (c := 1)
    (fun y hy => (ofSet_le_one_iff h0 hb).2 (hK y hy)) x
  rwa [one_div] at this
theorem div_le_ofSet (N : EquivNormPart0 𝕜 E) (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) {b : ℝ}
    (hb0 : 0 < b) (hS : ∀ s ∈ S, N s ≤ b) (x : E) : N x / b ≤ ofSet 𝕜 S x := by
  rw [div_le_iff₀ hb0, mul_comm]
  exact le_mul_ofSet N h0 hS x
theorem ofSet_le_div (N : EquivNormPart0 𝕜 E) {a : ℝ} (ha : 0 < a)
    (hK : ∀ x, N x ≤ a → x ∈ closedAbsConvexHull 𝕜 S) (hb : IsBounded S) (x : E) :
    ofSet 𝕜 S x ≤ N x / a := by
  rw [div_eq_inv_mul]
  exact ofSet_le_inv_mul N ha hK hb x
theorem dist_ofSet_le (N : EquivNormPart0 𝕜 E) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hS : ∀ s ∈ S, N s ≤ b) (hK : ∀ x, N x ≤ a → x ∈ closedAbsConvexHull 𝕜 S) :
    dist (ofSet 𝕜 S) N ≤ max (log b) (-log a) := by
  have hb0 : 0 < b := ha.trans_le hab
  have hb := N.isBounded_of_forall_le hS
  have h0 := N.closedAbsConvexHull_mem_nhds_of_forall_le ha hK
  have ht : 0 ≤ max (log b) (-log a) := by
    rcases le_total 1 b with h | h
    · exact (log_nonneg h).trans (le_max_left _ _)
    · exact (neg_nonneg.2 (log_nonpos ha.le (hab.trans h))).trans (le_max_right _ _)
  have hainv : a⁻¹ = exp (-log a) := by rw [exp_neg, exp_log ha]
  rw [dist_le_iff ht]
  intro x
  constructor
  · calc ofSet 𝕜 S x ≤ a⁻¹ * N x := ofSet_le_inv_mul N ha hK hb x
      _ ≤ exp (max (log b) (-log a)) * N x := by
        refine mul_le_mul_of_nonneg_right ?_ (N.nonneg x)
        rw [hainv]
        exact exp_le_exp.2 (le_max_right _ _)
  · calc N x ≤ b * ofSet 𝕜 S x := le_mul_ofSet N h0 hS x
      _ ≤ exp (max (log b) (-log a)) * ofSet 𝕜 S x :=
        mul_le_mul_of_nonneg_right
          ((exp_log hb0).symm.le.trans (exp_le_exp.2 (le_max_left _ _))) (apply_nonneg _ _)
theorem dist_ofSet_le_log (N : EquivNormPart0 𝕜 E) {c : ℝ} (hc : 1 ≤ c) (hS : ∀ s ∈ S, N s ≤ c)
    (hK : ∀ x, N x ≤ c⁻¹ → x ∈ closedAbsConvexHull 𝕜 S) : dist (ofSet 𝕜 S) N ≤ log c := by
  have hc0 : 0 < c := one_pos.trans_le hc
  have := dist_ofSet_le N (inv_pos.2 hc0) ((inv_le_one_of_one_le₀ hc).trans hc) hS hK
  rwa [log_inv, neg_neg, max_self] at this
theorem ofSet_setOf_le_one (N : EquivNormPart0 𝕜 E) : ofSet 𝕜 {x | N x ≤ 1} = N := by
  have h := dist_ofSet_le_log (S := {x | N x ≤ 1}) N le_rfl (fun s hs => hs)
    (fun x hx => subset_closedAbsConvexHull (by rwa [inv_one] at hx))
  rw [log_one] at h
  exact dist_le_zero.1 h
theorem norm_le_mul_ofSet (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) {R : ℝ}
    (hR : ∀ s ∈ S, ‖s‖ ≤ R) (x : E) : ‖x‖ ≤ R * ofSet 𝕜 S x :=
  le_mul_ofSet (ref 𝕜 E) h0 hR x
theorem norm_div_le_ofSet (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) {R : ℝ} (hR0 : 0 < R)
    (hR : ∀ s ∈ S, ‖s‖ ≤ R) (x : E) : ‖x‖ / R ≤ ofSet 𝕜 S x :=
  div_le_ofSet (ref 𝕜 E) h0 hR0 hR x
theorem ofSet_le_inv_mul_norm {r : ℝ} (hr : 0 < r)
    (hball : ball (0 : E) r ⊆ closedAbsConvexHull 𝕜 S) (hb : IsBounded S) (x : E) :
    ofSet 𝕜 S x ≤ r⁻¹ * ‖x‖ := by
  have hcb : closedBall (0 : E) r ⊆ closedAbsConvexHull 𝕜 S := by
    let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    rw [← closure_ball (0 : E) hr.ne']
    exact closure_minimal hball isClosed_closedAbsConvexHull
  exact ofSet_le_inv_mul (ref 𝕜 E) hr (fun y hy => hcb (mem_closedBall_zero_iff.2 hy)) hb x
theorem ofSet_le_norm_div {r : ℝ} (hr : 0 < r)
    (hball : ball (0 : E) r ⊆ closedAbsConvexHull 𝕜 S) (hb : IsBounded S) (x : E) :
    ofSet 𝕜 S x ≤ ‖x‖ / r := by
  rw [div_eq_inv_mul]
  exact ofSet_le_inv_mul_norm hr hball hb x
variable (N : EquivNormPart0 𝕜 E)
def perturbSet (V : Set (StrongDual 𝕜 E)) (U : Set E) : Set E :=
  {x | N x ≤ 1 ∧ ∀ g ∈ V, ‖g x‖ ≤ 1} ∪ U
theorem mem_perturbSet {V : Set (StrongDual 𝕜 E)} {U : Set E} {x : E} :
    x ∈ N.perturbSet V U ↔ (N x ≤ 1 ∧ ∀ g ∈ V, ‖g x‖ ≤ 1) ∨ x ∈ U := Iff.rfl
def perturb (V : Set (StrongDual 𝕜 E)) (U : Set E) : EquivNormPart0 𝕜 E :=
  ofSet 𝕜 (N.perturbSet V U)
variable {N} {V : Set (StrongDual 𝕜 E)} {U : Set E} {cV cU : ℝ}
theorem perturb_def : N.perturb V U = ofSet 𝕜 (N.perturbSet V U) := rfl
theorem closedAbsConvexHull_perturbSet_mem_nhds (hV : ∀ g ∈ V, N.dual g ≤ cV) :
    closedAbsConvexHull 𝕜 (N.perturbSet V U) ∈ 𝓝 (0 : E) := by
  have hc : 0 < max 1 cV := one_pos.trans_le (le_max_left _ _)
  refine closedAbsConvexHull_mem_nhds_of_mem_nhds
    (mem_of_superset (N.setOf_le_mem_nhds (inv_pos.2 hc)) fun x hx => Or.inl ⟨?_, fun g hg => ?_⟩)
  · exact le_trans hx (inv_le_one_of_one_le₀ (le_max_left _ _))
  · calc ‖g x‖ ≤ N.dual g * N x := N.norm_apply_le_dual_mul g x
      _ ≤ max 1 cV * (max 1 cV)⁻¹ :=
        mul_le_mul ((hV g hg).trans (le_max_right _ _)) hx (N.nonneg x) hc.le
      _ = 1 := mul_inv_cancel₀ hc.ne'
theorem isBounded_perturbSet (hU : ∀ u ∈ U, N u ≤ cU) : IsBounded (N.perturbSet V U) :=
  N.isBounded_of_forall_le (t := max 1 cU) fun x hx => by
    rcases hx with hx | hx
    · exact hx.1.trans (le_max_left _ _)
    · exact (hU x hx).trans (le_max_right _ _)
theorem perturb_le_one_iff (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU) {x : E} :
    N.perturb V U x ≤ 1 ↔ x ∈ closedAbsConvexHull 𝕜 (N.perturbSet V U) :=
  ofSet_le_one_iff (closedAbsConvexHull_perturbSet_mem_nhds hV) (isBounded_perturbSet hU)
theorem perturb_le_one_of_mem (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU) {x : E}
    (hx : x ∈ N.perturbSet V U) : N.perturb V U x ≤ 1 :=
  ofSet_le_one_of_mem (closedAbsConvexHull_perturbSet_mem_nhds hV) (isBounded_perturbSet hU) hx
theorem perturb_le_one_of_mem_left (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU)
    {x : E} (hx : N x ≤ 1) (hg : ∀ g ∈ V, ‖g x‖ ≤ 1) : N.perturb V U x ≤ 1 :=
  perturb_le_one_of_mem hV hU (Or.inl ⟨hx, hg⟩)
theorem perturb_le_one_of_mem_right (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU)
    {u : E} (hu : u ∈ U) : N.perturb V U u ≤ 1 :=
  perturb_le_one_of_mem hV hU (Or.inr hu)
theorem perturb_le_of_le (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU) {x : E}
    {t : ℝ} (ht : 0 ≤ t) (hx : N x ≤ t) (hg : ∀ g ∈ V, ‖g x‖ ≤ t) : N.perturb V U x ≤ t := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [N.eq_zero_iff.1 (le_antisymm hx (N.nonneg x)), map_zero]
  have h1 := perturb_le_one_of_mem_left (x := ((t⁻¹ : ℝ) : 𝕜) • x) hV hU
    (by rw [N.apply_ofReal_smul (inv_nonneg.2 ht.le), inv_mul_le_iff₀ ht, mul_one]; exact hx)
    (fun g hgV => by
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 ht),
        inv_mul_le_iff₀ ht, mul_one]
      exact hg g hgV)
  rwa [(N.perturb V U).apply_ofReal_smul (inv_nonneg.2 ht.le), inv_mul_le_iff₀ ht,
    mul_one] at h1
theorem lt_or_exists_lt_of_lt_perturb (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU)
    {x : E} {t : ℝ} (h : t < N.perturb V U x) : t < N x ∨ ∃ g ∈ V, t < ‖g x‖ := by
  by_contra hcon
  push Not at hcon
  exact absurd (perturb_le_of_le hV hU ((N.nonneg x).trans hcon.1) hcon.1 hcon.2) (not_le.2 h)
theorem perturb_le_mul {c : ℝ} (hV : ∀ g ∈ V, N.dual g ≤ c) (hU : ∀ u ∈ U, N u ≤ cU)
    (hc : 1 ≤ c) (x : E) : N.perturb V U x ≤ c * N x := by
  refine perturb_le_of_le hV hU (mul_nonneg (zero_le_one.trans hc) (N.nonneg x))
    (le_mul_of_one_le_left (N.nonneg x) hc) fun g hg => ?_
  exact (N.norm_apply_le_dual_mul g x).trans (mul_le_mul_of_nonneg_right (hV g hg) (N.nonneg x))
theorem le_mul_perturb {c : ℝ} (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ c)
    (hc : 1 ≤ c) (x : E) : N x ≤ c * N.perturb V U x :=
  le_mul_ofSet N (closedAbsConvexHull_perturbSet_mem_nhds hV) (fun s hs => by
    rcases hs with hs | hs
    · exact hs.1.trans hc
    · exact hU s hs) x
theorem dist_perturb_le {c : ℝ} (hV : ∀ g ∈ V, N.dual g ≤ c) (hU : ∀ u ∈ U, N u ≤ c)
    (hc : 1 ≤ c) : dist (N.perturb V U) N ≤ log c := by
  rw [dist_le_iff (log_nonneg hc), exp_log (one_pos.trans_le hc)]
  exact fun x => ⟨perturb_le_mul hV hU hc x, le_mul_perturb hV hU hc x⟩
theorem dual_perturb_le_iff (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU)
    {f : StrongDual 𝕜 E} {t : ℝ} (ht : 0 ≤ t) :
    (N.perturb V U).dual f ≤ t ↔
      (∀ x, N x ≤ 1 → (∀ g ∈ V, ‖g x‖ ≤ 1) → ‖f x‖ ≤ t) ∧ ∀ u ∈ U, ‖f u‖ ≤ t := by
  rw [perturb, dual_ofSet_le_iff (closedAbsConvexHull_perturbSet_mem_nhds hV)
    (isBounded_perturbSet hU) ht]
  constructor
  · intro h
    exact ⟨fun x hx hg => h x (Or.inl ⟨hx, hg⟩), fun u hu => h u (Or.inr hu)⟩
  · rintro ⟨h1, h2⟩ s (hs | hs)
    · exact h1 s hs.1 hs.2
    · exact h2 s hs
theorem dual_perturb_eq_iSup (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU)
    (f : StrongDual 𝕜 E) : (N.perturb V U).dual f = ⨆ s : N.perturbSet V U, ‖f s‖ :=
  dual_ofSet_eq_iSup (closedAbsConvexHull_perturbSet_mem_nhds hV) (isBounded_perturbSet hU) f
theorem dual_perturb_le (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU)
    {f : StrongDual 𝕜 E} {t : ℝ} (hf : N.dual f ≤ t) (hfU : ∀ u ∈ U, ‖f u‖ ≤ t) :
    (N.perturb V U).dual f ≤ t := by
  have ht : 0 ≤ t := (apply_nonneg _ _).trans hf
  refine (dual_perturb_le_iff hV hU ht).2 ⟨fun x hx _ => ?_, hfU⟩
  calc ‖f x‖ ≤ N.dual f * N x := N.norm_apply_le_dual_mul f x
    _ ≤ t * 1 := mul_le_mul hf hx (N.nonneg x) ht
    _ = t := mul_one t
theorem dual_perturb_le_one_of_mem (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU)
    {g : StrongDual 𝕜 E} (hg : g ∈ V) (hgU : ∀ u ∈ U, ‖g u‖ ≤ 1) :
    (N.perturb V U).dual g ≤ 1 :=
  (dual_perturb_le_iff hV hU zero_le_one).2 ⟨fun _ _ hx => hx g hg, hgU⟩
theorem exists_lt_of_lt_dual_perturb (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU)
    {f : StrongDual 𝕜 E} {t : ℝ} (h : t < (N.perturb V U).dual f) :
    (∃ x, N x ≤ 1 ∧ (∀ g ∈ V, ‖g x‖ ≤ 1) ∧ t < ‖f x‖) ∨ ∃ u ∈ U, t < ‖f u‖ := by
  obtain ⟨s, hs, hts⟩ := exists_lt_norm_apply_of_lt_dual_ofSet
    (closedAbsConvexHull_perturbSet_mem_nhds hV) (isBounded_perturbSet hU) h
  rcases hs with hs | hs
  · exact Or.inl ⟨s, hs.1, hs.2, hts⟩
  · exact Or.inr ⟨s, hs, hts⟩
theorem ofSet_union_le_dual_perturb (hE : IsReflexive 𝕜 E) (hV : ∀ g ∈ V, N.dual g ≤ cV)
    (hU : ∀ u ∈ U, N u ≤ cU) (f : StrongDual 𝕜 E) :
    ofSet 𝕜 ({φ | N.dual φ ≤ 1} ∪ V) f ≤ (N.perturb V U).dual f := by
  set Q := ofSet 𝕜 ({φ : StrongDual 𝕜 E | N.dual φ ≤ 1} ∪ V)
  have hgen : ∀ x, ∀ φ ∈ ({φ : StrongDual 𝕜 E | N.dual φ ≤ 1} ∪ V), ‖φ x‖ ≤ Q.predual x := by
    intro x φ hφ
    have h1 := Q.norm_apply_le_dual_mul (NormedSpace.inclusionInDoubleDual 𝕜 E x) φ
    rw [NormedSpace.dual_def] at h1
    calc ‖φ x‖ ≤ Q.dual (NormedSpace.inclusionInDoubleDual 𝕜 E x) * Q φ := h1
      _ ≤ Q.dual (NormedSpace.inclusionInDoubleDual 𝕜 E x) * 1 :=
        mul_le_mul_of_nonneg_left (ofSet_le_one_of_mem
          (N.dual.closedAbsConvexHull_setOf_le_one_union_mem_nhds V)
          (N.dual.isBounded_setOf_le_one_union hV) hφ) (apply_nonneg _ _)
      _ = Q.predual x := by rw [mul_one, predual_apply]
  have key : ∀ x, N.perturb V U x ≤ 1 * Q.predual x := by
    intro x
    rw [one_mul]
    refine perturb_le_of_le hV hU (apply_nonneg _ _) ?_ fun g hg => hgen x g (Or.inr hg)
    obtain ⟨φ, hφ, hφx⟩ := N.exists_dual_le_one x
    have := hgen x φ (Or.inl hφ)
    rwa [hφx, RCLike.norm_ofReal, abs_of_nonneg (N.nonneg x)] at this
  have := dual_le_of_le zero_le_one key f
  rwa [predual_dual hE, one_mul] at this
theorem mem_closedAbsConvexHull_of_dual_perturb_le_one (hE : IsReflexive 𝕜 E)
    (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU) {f : StrongDual 𝕜 E}
    (hf : (N.perturb V U).dual f ≤ 1) :
    f ∈ closedAbsConvexHull 𝕜 ({φ : StrongDual 𝕜 E | N.dual φ ≤ 1} ∪ V) :=
  (ofSet_le_one_iff (N.dual.closedAbsConvexHull_setOf_le_one_union_mem_nhds V)
    (N.dual.isBounded_setOf_le_one_union hV)).1 ((ofSet_union_le_dual_perturb hE hV hU f).trans hf)
end EquivNormPart0
end NormAttainmentPart0
end
section
noncomputable section
open Filter Topology
namespace NormAttainmentPart0
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
structure Choice (θ s ρ δ γ r κ d η ξ : ℝ) : Prop where
  θ_pos : 0 < θ
  θ_le : θ ≤ 1 / 4
  s_pos : 0 < s
  s_le : s ≤ θ / 4
  ρ_pos : 0 < ρ
  ρ_le : ρ ≤ θ / 2
  δ_pos : 0 < δ
  δ_le : δ ≤ ρ * θ * s / 1000
  γ_pos : 0 < γ
  sqrt_γ_le : Real.sqrt γ ≤ δ * ρ / 1000
  r_pos : 0 < r
  r_le : r ≤ γ * ρ ^ 2 / 1000
  κ_pos : 0 < κ
  κ_le : κ ≤ 1 / 100
  d_pos : 0 < d
  d_le : d ≤ δ * κ * γ * ρ ^ 2 / 10000
  η_pos : 0 < η
  η_le : η ≤ δ * κ * γ * ρ ^ 2 / 10000
  ξ_pos : 0 < ξ
  ξ_le : ξ ≤ δ * κ * γ * ρ ^ 2 / 10000
theorem Choice.one_le_C {θ s ρ δ γ r κ d η ξ : ℝ} (hC : Choice θ s ρ δ γ r κ d η ξ) :
    1 ≤ 1 + 11 / 10 * δ := by
  linarith [hC.δ_pos]
theorem ParamPart0.norm_c_le_two {N : EquivNormPart0 𝕜 X} {p : ParamPart0 𝕜 X} (hp : p.IsParam N) :
    ‖p.c‖ ≤ 2 := by
  obtain ⟨hx, hf, ha⟩ := hp.bounds
  have h1 : ‖p.f p.x‖ ≤ 1 := (N.norm_apply_le_dual_mul _ _).trans
    ((mul_le_mul hf hx (N.nonneg _) zero_le_one).trans (le_of_eq (one_mul 1)))
  exact (norm_sub_le _ _).trans (by linarith)
theorem Choice.small {θ s ρ δ γ r κ d η ξ : ℝ} (hC : Choice θ s ρ δ γ r κ d η ξ) :
    ρ ≤ 1 / 8 ∧ 64000 * δ ≤ ρ ∧ Real.sqrt γ ≤ δ * ρ / 1000 ∧ γ ≤ Real.sqrt γ ∧
      r ≤ ρ * Real.sqrt γ / 1000 ∧ γ ≤ ρ * Real.sqrt γ / 1000 ∧
      η ≤ ρ * Real.sqrt γ / 1000 := by
  have hθ1 := hC.θ_le
  have hs := hC.s_pos
  have hs1 := hC.s_le
  have hρ := hC.ρ_pos
  have hρ1 := hC.ρ_le
  have hδ := hC.δ_pos
  have hδ1 := hC.δ_le
  have hγ := hC.γ_pos
  have hsq := hC.sqrt_γ_le
  have hr1 := hC.r_le
  have hκ := hC.κ_pos
  have hκ1 := hC.κ_le
  have hη1 := hC.η_le
  have hρ8 : ρ ≤ 1 / 8 := by linarith [hC.θ_pos]
  have hδρ : 64000 * δ ≤ ρ := by
    have h1 : ρ * θ * s ≤ ρ * (1 / 4) * (1 / 16) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hθ1 hρ.le) (by linarith) hs.le (by positivity)
    linarith
  have hδ1' : δ ≤ 1 := by linarith
  have hsq0 := Real.sqrt_nonneg γ
  have hss := Real.mul_self_sqrt hγ.le
  have hsq1 : Real.sqrt γ ≤ 1 := by nlinarith
  have hγsq : γ ≤ Real.sqrt γ := by nlinarith
  have hρρ : ρ ^ 2 ≤ ρ := by nlinarith
  refine ⟨hρ8, hδρ, hsq, hγsq, ?_, ?_, ?_⟩
  · have h2 : γ * ρ ^ 2 ≤ Real.sqrt γ * ρ := mul_le_mul hγsq hρρ (by positivity) hsq0
    linarith
  · have h3 : Real.sqrt γ * Real.sqrt γ ≤ Real.sqrt γ * (δ * ρ / 1000) :=
      mul_le_mul_of_nonneg_left hsq hsq0
    have h4 : Real.sqrt γ * (δ * ρ / 1000) ≤ Real.sqrt γ * (1 * ρ / 1000) :=
      mul_le_mul_of_nonneg_left (by gcongr) hsq0
    linarith
  · have h5 : δ * κ * γ * ρ ^ 2 ≤ 1 * 1 * Real.sqrt γ * ρ :=
      mul_le_mul (mul_le_mul (mul_le_mul hδ1' (by linarith) hκ.le zero_le_one) hγsq hγ.le
        (by norm_num)) hρρ (by positivity) (by positivity)
    nlinarith
structure PartitionPart0 (N : EquivNormPart0 𝕜 X) (ρ r d : ℝ) where
  active : ℕ → ℕ → Prop
  rep : ℕ → ℕ → ParamPart0 𝕜 X
  base : ℕ → ParamPart0 𝕜 X
  rep_isParam : ∀ n m, (rep n m).IsParam N
  base_isParam : ∀ n, (base n).IsParam N
  exists_active : ∀ p : ParamPart0 𝕜 X, p.IsGood N ρ → ∃ n m, active n m ∧ ParamPart0.D N p (rep n m) < d
  rep_good : ∀ n m, active n m → (rep n m).IsGood N ρ
  base_good : ∀ n m, active n m → (base n).IsGood N ρ
  D_rep_base : ∀ n m, active n m → ParamPart0.D N (rep n m) (base n) < r
  escape : ∀ q : ParamPart0 𝕜 X, ∃ n₀, ∀ n m, active n m → n₀ ≤ n → r / 4 ≤ ParamPart0.D N (rep n m) q
namespace PartitionPart0
variable {N : EquivNormPart0 𝕜 X} {ρ r d : ℝ} (P : PartitionPart0 N ρ r d)
def β (γ : ℝ) (n m : ℕ) : 𝕜 := ((1 - γ : ℝ) : 𝕜) * (P.rep n m).c / (P.base n).c
theorem rep_sub_base {n m : ℕ} (h : P.active n m) :
    N ((P.rep n m).x - (P.base n).x) < r ∧ N.dual ((P.rep n m).f - (P.base n).f) < r ∧
      ‖(P.rep n m).c - (P.base n).c‖ < r := by
  have hD := P.D_rep_base n m h
  have hc := ParamPart0.norm_c_sub_le (P.rep_isParam n m).bounds.2.1 (P.base_isParam n).bounds.1
  have h1 := N.nonneg ((P.rep n m).x - (P.base n).x)
  have h2 := N.dual.nonneg ((P.rep n m).f - (P.base n).f)
  have h3 := norm_nonneg ((P.rep n m).a - (P.base n).a)
  refine ⟨?_, ?_, hc.trans_lt hD⟩ <;> · rw [ParamPart0.D] at hD; linarith
theorem base_c_ne_zero (hρ : 0 < ρ) {n m : ℕ} (h : P.active n m) : (P.base n).c ≠ 0 :=
  norm_pos_iff.1 (hρ.trans_le (P.base_good n m h).2.2.2.2)
theorem β_mul_base_c (hρ : 0 < ρ) (γ : ℝ) {n m : ℕ} (h : P.active n m) :
    P.β γ n m * (P.base n).c = ((1 - γ : ℝ) : 𝕜) * (P.rep n m).c :=
  div_mul_cancel₀ _ (P.base_c_ne_zero hρ h)
theorem norm_β_sub_one_le (hρ : 0 < ρ) {γ : ℝ} (hγ : 0 ≤ γ) {n m : ℕ} (h : P.active n m) :
    ‖P.β γ n m - 1‖ ≤ (r + 2 * γ) / ρ := by
  have hne := P.base_c_ne_zero hρ h
  have heq : P.β γ n m - 1 =
      (((P.rep n m).c - (P.base n).c) - (γ : 𝕜) * (P.rep n m).c) / (P.base n).c := by
    rw [PartitionPart0.β]
    field_simp
    push_cast
    ring
  have hnum : ‖((P.rep n m).c - (P.base n).c) - (γ : 𝕜) * (P.rep n m).c‖ ≤ r + 2 * γ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hγ]
    have := (P.rep_sub_base h).2.2
    have := ParamPart0.norm_c_le_two (P.rep_isParam n m)
    nlinarith
  rw [heq, norm_div]
  have hr : 0 ≤ r + 2 * γ := by
    have := (P.rep_sub_base h).2.2
    linarith [norm_nonneg ((P.rep n m).c - (P.base n).c)]
  exact div_le_div₀ hr hnum hρ (P.base_good n m h).2.2.2.2
theorem norm_β_sub_one_le_of_choice {θ s δ γ κ η ξ : ℝ} (hC : Choice θ s ρ δ γ r κ d η ξ)
    {n m : ℕ} (h : P.active n m) : ‖P.β γ n m - 1‖ ≤ 3 * Real.sqrt γ / 1000 := by
  obtain ⟨-, -, -, -, hr, hγ, -⟩ := hC.small
  refine (P.norm_β_sub_one_le hC.ρ_pos hC.γ_pos.le h).trans ?_
  rw [div_le_iff₀ hC.ρ_pos]
  linarith
theorem norm_β_le_two {θ s δ γ κ η ξ : ℝ} (hC : Choice θ s ρ δ γ r κ d η ξ) {n m : ℕ}
    (h : P.active n m) : ‖P.β γ n m‖ ≤ 2 := by
  have h1 := P.norm_β_sub_one_le_of_choice hC h
  have h2 : ‖P.β γ n m‖ ≤ ‖P.β γ n m - 1‖ + 1 := by
    simpa using norm_add_le (P.β γ n m - 1) 1
  obtain ⟨hρ8, hδρ, hsq, -⟩ := hC.small
  have := hC.δ_pos
  have : δ * ρ ≤ 1 := by nlinarith
  linarith
end PartitionPart0
structure FamiliesPart0 (N : EquivNormPart0 𝕜 X) (z : StrongDual 𝕜 (X →L[𝕜] X)) {ρ r d : ℝ}
    (P : PartitionPart0 N ρ r d) (η : ℝ) where
  R : ℕ → Finset ℕ
  u : ℕ → ℕ → X
  v : ℕ → ℕ → StrongDual 𝕜 X
  Ra : ℕ → ℕ → Finset ℕ
  wa : ℕ → ℕ → ℕ → ℝ
  Q : ℕ → ℕ → Finset ℕ
  wc : ℕ → ℕ → ℕ → ℝ
  e : ℕ → ℕ → ℕ → X
  e' : ℕ → ℕ → ℕ → StrongDual 𝕜 X
  norm_base_add_u : ∀ n, ∀ k ∈ R n, N ((P.base n).x + u n k) ≤ 1
  dual_base_add_v : ∀ n, ∀ k ∈ R n, N.dual ((P.base n).f + v n k) ≤ 1
  v_u_diag : ∀ n, ∀ k ∈ R n, ‖v n k (u n k) - (P.base n).c‖ ≤ η
  v_u_ne : ∀ n, ∀ k ∈ R n, ∀ n', ∀ k' ∈ R n', (n, k) ≠ (n', k') → ‖v n' k' (u n k)‖ ≤ η
  base_f_u : ∀ n, ∀ k ∈ R n, ∀ n' ≤ n, ‖(P.base n').f (u n k)‖ ≤ η
  v_base_x : ∀ n, ∀ k ∈ R n, ∀ n' ≤ n, ‖v n k (P.base n').x‖ ≤ η
  u_weak : ∀ φ : StrongDual 𝕜 X, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ k ∈ R n, ‖φ (u n k)‖ ≤ ε
  v_weakStar : ∀ w : X, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ k ∈ R n, ‖v n k w‖ ≤ ε
  Ra_subset : ∀ n m, Ra n m ⊆ R n
  wa_nonneg : ∀ n m k, 0 ≤ wa n m k
  wa_sum : ∀ n m, ∑ k ∈ Ra n m, wa n m k = 1
  rep_f_u : ∀ n m, ∀ k ∈ Ra n m, ‖(P.rep n m).f (u n k)‖ ≤ η
  v_rep_x : ∀ n m, ∀ k ∈ Ra n m, ‖v n k (P.rep n m).x‖ ≤ η
  mazur_u : ∀ n m, N (∑ k ∈ Ra n m, ((wa n m k : ℝ) : 𝕜) • u n k) ≤ η
  mazur_v : ∀ n m, N.dual (∑ k ∈ Ra n m, ((wa n m k : ℝ) : 𝕜) • v n k) ≤ η
  mazur_uv : ∀ n m (T : X →L[𝕜] X),
    ‖∑ k ∈ Ra n m, ((wa n m k : ℝ) : 𝕜) * v n k (T (u n k)) - (P.base n).c * z T‖ ≤
      η * N.opNorm T
  wc_nonneg : ∀ n m j, 0 ≤ wc n m j
  wc_sum : ∀ n m, ∑ j ∈ Q n m, wc n m j = 1
  norm_e : ∀ n m, ∀ j ∈ Q n m, N (e n m j) ≤ 3
  dual_e' : ∀ n m, ∀ j ∈ Q n m, N.dual (e' n m j) ≤ 3
  e'_e : ∀ n m, ∀ j ∈ Q n m, e' n m j (e n m j) = 1
  code_mazur : ∀ n m (T : X →L[𝕜] X),
    ‖∑ j ∈ Q n m, ((wc n m j : ℝ) : 𝕜) * e' n m j (T (e n m j)) - z T‖ ≤ η * N.opNorm T
  e'_e_ne : ∀ n m, ∀ j ∈ Q n m, ∀ n' m', ∀ j' ∈ Q n' m', (n, m, j) ≠ (n', m', j') →
    ‖e' n' m' j' (e n m j)‖ ≤ η
  code_base : ∀ n m, ∀ j ∈ Q n m, ‖e' n m j (P.base n).x‖ ≤ η ∧ ‖(P.base n).f (e n m j)‖ ≤ η
  code_res : ∀ n m, ∀ j ∈ Q n m, ∀ k ∈ R n, ‖e' n m j (u n k)‖ ≤ η ∧ ‖v n k (e n m j)‖ ≤ η
  code_rep : ∀ n m, ∀ j ∈ Q n m, ‖e' n m j (P.rep n m).x‖ ≤ η ∧ ‖(P.rep n m).f (e n m j)‖ ≤ η
  e_weak : ∀ φ : StrongDual 𝕜 X, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ m, ∀ j ∈ Q n m, ‖φ (e n m j)‖ ≤ ε
  e'_weakStar : ∀ w : X, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ m, ∀ j ∈ Q n m, ‖e' n m j w‖ ≤ ε
structure LiftPart0 where
  n : ℕ
  m : ℕ
  k : ℕ
  j : ℕ
  σ : Bool
  deriving DecidableEq
namespace LiftPart0
def sgn (γ : ℝ) (ℓ : LiftPart0) : ℝ := if ℓ.σ then Real.sqrt γ else -Real.sqrt γ
def coef (γ : ℝ) (ℓ ℓ' : LiftPart0) : ℝ :=
  (if ℓ.k = ℓ'.k then 1 - γ else 0) +
    (if ℓ.m = ℓ'.m ∧ ℓ.j = ℓ'.j then (if ℓ.σ = ℓ'.σ then γ else -γ) else 0)
theorem abs_sgn (γ : ℝ) (ℓ : LiftPart0) : |ℓ.sgn γ| = Real.sqrt γ := by
  unfold sgn
  split_ifs
  · exact abs_of_nonneg (Real.sqrt_nonneg γ)
  · rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg γ)]
theorem norm_sgn (γ : ℝ) (ℓ : LiftPart0) : ‖((ℓ.sgn γ : ℝ) : 𝕜)‖ = Real.sqrt γ := by
  rw [RCLike.norm_ofReal, abs_sgn]
theorem sgn_mul_self {γ : ℝ} (hγ : 0 ≤ γ) (ℓ : LiftPart0) : ℓ.sgn γ * ℓ.sgn γ = γ := by
  unfold sgn
  split_ifs <;> simp [Real.mul_self_sqrt hγ]
end LiftPart0
namespace FamiliesPart0
variable {N : EquivNormPart0 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)} {ρ r d η : ℝ}
  {P : PartitionPart0 N ρ r d} (F : FamiliesPart0 N z P η)
def Valid (ℓ : LiftPart0) : Prop := P.active ℓ.n ℓ.m ∧ ℓ.k ∈ F.Ra ℓ.n ℓ.m ∧ ℓ.j ∈ F.Q ℓ.n ℓ.m
def Y (δ γ : ℝ) (ℓ : LiftPart0) : X :=
  ((ParamPart0.A N δ (P.rep ℓ.n ℓ.m) : ℝ) : 𝕜) •
    ((P.rep ℓ.n ℓ.m).x + F.u ℓ.n ℓ.k + ((ℓ.sgn γ : ℝ) : 𝕜) • F.e ℓ.n ℓ.m ℓ.j)
def G (δ γ : ℝ) (ℓ : LiftPart0) : StrongDual 𝕜 X :=
  ((ParamPart0.A N δ (P.rep ℓ.n ℓ.m) : ℝ) : 𝕜) •
    ((P.rep ℓ.n ℓ.m).f + P.β γ ℓ.n ℓ.m • F.v ℓ.n ℓ.k +
      (((ℓ.sgn γ : ℝ) : 𝕜) * (P.rep ℓ.n ℓ.m).c) • F.e' ℓ.n ℓ.m ℓ.j)
def U (δ γ : ℝ) : Set X := {y | ∃ ℓ, F.Valid ℓ ∧ F.Y δ γ ℓ = y}
def V (δ γ : ℝ) : Set (StrongDual 𝕜 X) := {g | ∃ ℓ, F.Valid ℓ ∧ F.G δ γ ℓ = g}
def newNorm (δ γ : ℝ) : EquivNormPart0 𝕜 X := N.perturb (F.V δ γ) (F.U δ γ)
variable {θ s δ γ κ ξ : ℝ}
theorem norm_u_le {n k : ℕ} (hk : k ∈ F.R n) : N (F.u n k) ≤ 2 := by
  have h := F.norm_base_add_u n k hk
  have h' : N (F.u n k) ≤ N ((P.base n).x + F.u n k) + N (P.base n).x := by
    simpa using map_sub_le_add N ((P.base n).x + F.u n k) (P.base n).x
  linarith [(P.base_isParam n).bounds.1]
theorem dual_v_le {n k : ℕ} (hk : k ∈ F.R n) : N.dual (F.v n k) ≤ 2 := by
  have h := F.dual_base_add_v n k hk
  have h' : N.dual (F.v n k) ≤ N.dual ((P.base n).f + F.v n k) + N.dual (P.base n).f := by
    simpa using map_sub_le_add N.dual ((P.base n).f + F.v n k) (P.base n).f
  linarith [(P.base_isParam n).bounds.2.1]
theorem norm_rep_add_u_le {n m k : ℕ} (h : P.active n m) (hk : k ∈ F.R n) :
    N ((P.rep n m).x + F.u n k) ≤ 1 + r := by
  have h1 := F.norm_base_add_u n k hk
  have h2 := (P.rep_sub_base h).1
  have heq : (P.rep n m).x + F.u n k =
      ((P.base n).x + F.u n k) + ((P.rep n m).x - (P.base n).x) := by abel
  rw [heq]
  exact (map_add_le_add N _ _).trans (by linarith)
theorem dual_rep_add_β_le {n m k : ℕ} (h : P.active n m) (hk : k ∈ F.R n) (γ : ℝ) :
    N.dual ((P.rep n m).f + P.β γ n m • F.v n k) ≤ 1 + r + 2 * ‖P.β γ n m - 1‖ := by
  have h1 := F.dual_base_add_v n k hk
  have h2 := (P.rep_sub_base h).2.1
  have h3 := F.dual_v_le hk
  have heq : (P.rep n m).f + P.β γ n m • F.v n k = ((P.base n).f + F.v n k) +
      ((P.rep n m).f - (P.base n).f) + (P.β γ n m - 1) • F.v n k := by
    ext x
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  rw [heq]
  refine (map_add_le_add _ _ _).trans ?_
  refine (add_le_add (map_add_le_add _ _ _) le_rfl).trans ?_
  rw [map_smul_eq_mul]
  nlinarith [norm_nonneg (P.β γ n m - 1)]
theorem norm_Y_le (hC : Choice θ s ρ δ γ r κ d η ξ) {ℓ : LiftPart0} (hℓ : F.Valid ℓ) :
    N (F.Y δ γ ℓ) ≤ 1 + 11 / 10 * δ := by
  obtain ⟨hact, hk, hj⟩ := hℓ
  obtain ⟨hρ8, hδρ, hsq, hγsq, hr, hγ, hη⟩ := hC.small
  have hδ := hC.δ_pos
  have hb := (P.rep_isParam ℓ.n ℓ.m).bounds
  obtain ⟨hA1, hA⟩ := ParamPart0.A_mem hδ.le hb.1 hb.2.1
  have hA0 : 0 ≤ ParamPart0.A N δ (P.rep ℓ.n ℓ.m) := by linarith
  have hxu := F.norm_rep_add_u_le hact (F.Ra_subset _ _ hk)
  have he : N (((ℓ.sgn γ : ℝ) : 𝕜) • F.e ℓ.n ℓ.m ℓ.j) ≤ Real.sqrt γ * 3 := by
    rw [map_smul_eq_mul, LiftPart0.norm_sgn]
    exact mul_le_mul_of_nonneg_left (F.norm_e _ _ _ hj) (Real.sqrt_nonneg _)
  have hin := (map_add_le_add N _ _).trans (add_le_add hxu he)
  have hsq0 := Real.sqrt_nonneg γ
  have h1 : ρ * Real.sqrt γ ≤ 1 / 8 * Real.sqrt γ := mul_le_mul_of_nonneg_right hρ8 hsq0
  have h2 : δ * ρ ≤ δ * (1 / 8) := mul_le_mul_of_nonneg_left hρ8 hδ.le
  have hsmall : 1 + r + Real.sqrt γ * 3 ≤ 1 + δ / 20 := by linarith
  rw [FamiliesPart0.Y, N.apply_ofReal_smul hA0]
  refine (mul_le_mul hA (hin.trans hsmall) (N.nonneg _) (by linarith)).trans ?_
  nlinarith
theorem dual_G_le (hC : Choice θ s ρ δ γ r κ d η ξ) {ℓ : LiftPart0} (hℓ : F.Valid ℓ) :
    N.dual (F.G δ γ ℓ) ≤ 1 + 11 / 10 * δ := by
  obtain ⟨hact, hk, hj⟩ := hℓ
  obtain ⟨hρ8, hδρ, hsq, hγsq, hr, hγ, hη⟩ := hC.small
  have hδ := hC.δ_pos
  have hb := (P.rep_isParam ℓ.n ℓ.m).bounds
  obtain ⟨hA1, hA⟩ := ParamPart0.A_mem hδ.le hb.1 hb.2.1
  have hA0 : 0 ≤ ParamPart0.A N δ (P.rep ℓ.n ℓ.m) := by linarith
  have hfv := F.dual_rep_add_β_le hact (F.Ra_subset _ _ hk) γ
  have hβ := P.norm_β_sub_one_le_of_choice hC hact
  have hsq0 := Real.sqrt_nonneg γ
  have he : N.dual ((((ℓ.sgn γ : ℝ) : 𝕜) * (P.rep ℓ.n ℓ.m).c) • F.e' ℓ.n ℓ.m ℓ.j) ≤
      Real.sqrt γ * 2 * 3 := by
    rw [map_smul_eq_mul, norm_mul, LiftPart0.norm_sgn]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (ParamPart0.norm_c_le_two (P.rep_isParam _ _))
      hsq0) (F.dual_e' _ _ _ hj) (N.dual.nonneg _) (by positivity)
  have hin := (map_add_le_add N.dual _ _).trans (add_le_add hfv he)
  have h1 : ρ * Real.sqrt γ ≤ 1 / 8 * Real.sqrt γ := mul_le_mul_of_nonneg_right hρ8 hsq0
  have h2 : δ * ρ ≤ δ * (1 / 8) := mul_le_mul_of_nonneg_left hρ8 hδ.le
  have hsmall : 1 + r + 2 * ‖P.β γ ℓ.n ℓ.m - 1‖ + Real.sqrt γ * 2 * 3 ≤ 1 + δ / 20 := by
    linarith
  rw [FamiliesPart0.G, N.dual.apply_ofReal_smul hA0]
  refine (mul_le_mul hA (hin.trans hsmall) (N.dual.nonneg _) (by linarith)).trans ?_
  nlinarith
theorem norm_main_le (hρ : 0 < ρ) (hγ0 : 0 ≤ γ) (hr1 : r ≤ 1) {b₁ : ℝ} {ℓ ℓ' : LiftPart0}
    (hℓ : F.Valid ℓ) (hℓ' : F.Valid ℓ') (hβ : ‖P.β γ ℓ'.n ℓ'.m‖ ≤ 2)
    (hβ1 : ‖P.β γ ℓ'.n ℓ'.m - 1‖ ≤ b₁) :
    ‖((P.rep ℓ'.n ℓ'.m).f + P.β γ ℓ'.n ℓ'.m • F.v ℓ'.n ℓ'.k)
        ((P.rep ℓ.n ℓ.m).x + F.u ℓ.n ℓ.k)‖ ≤ 1 - ρ + 8 * r + 2 * γ + 5 * η + 4 * b₁ := by
  obtain ⟨n, m, k, j, σ⟩ := ℓ
  obtain ⟨n', m', k', j', σ'⟩ := ℓ'
  obtain ⟨hact, hk, -⟩ := hℓ
  obtain ⟨hact', hk', -⟩ := hℓ'
  dsimp only at hact hk hact' hk' hβ hβ1 ⊢
  have hkR := F.Ra_subset _ _ hk
  have hkR' := F.Ra_subset _ _ hk'
  have hgood' := P.rep_good n' m' hact'
  obtain ⟨hx, -, -⟩ := P.rep_sub_base hact
  obtain ⟨-, hf', -⟩ := P.rep_sub_base hact'
  have hu := F.norm_u_le hkR
  have hv' := F.dual_v_le hkR'
  have hf'1 : N.dual (P.rep n' m').f ≤ 1 - ρ := hgood'.2.2.1
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (F.v_u_diag n k hkR)
  have hb₁ : 0 ≤ b₁ := (norm_nonneg _).trans hβ1
  have hr0 : 0 ≤ r := (N.nonneg _).trans hx.le
  have key : ∀ (φ : StrongDual 𝕜 X) (w : X) {a b : ℝ}, N.dual φ ≤ a → N w ≤ b →
      ‖φ w‖ ≤ a * b := fun φ w a b ha hb => (N.norm_apply_le_dual_mul φ w).trans
    (mul_le_mul ha hb (N.nonneg _) ((N.dual.nonneg _).trans ha))
  have hβmul : ∀ {t : 𝕜} {b : ℝ}, ‖t‖ ≤ b → ‖P.β γ n' m' * t‖ ≤ 2 * b := fun ht => by
    rw [norm_mul]
    exact mul_le_mul hβ ht (norm_nonneg _) zero_le_two
  have hfu : n' ≤ n → ‖(P.rep n' m').f (F.u n k)‖ ≤ η + 2 * r := fun hle => by
    have h1 := F.base_f_u n k hkR n' hle
    have h2 := key ((P.rep n' m').f - (P.base n').f) (F.u n k) hf'.le hu
    have h3 : (P.rep n' m').f (F.u n k) =
        (P.base n').f (F.u n k) + ((P.rep n' m').f - (P.base n').f) (F.u n k) := by
      rw [sub_apply]
      ring
    rw [h3]
    exact (norm_add_le _ _).trans (by linarith)
  have hvx : n ≤ n' → ‖F.v n' k' (P.rep n m).x‖ ≤ η + 2 * r := fun hle => by
    have h1 := F.v_base_x n' k' hkR' n hle
    have h2 := key (F.v n' k') ((P.rep n m).x - (P.base n).x) hv' hx.le
    have h3 : F.v n' k' (P.rep n m).x =
        F.v n' k' (P.base n).x + F.v n' k' ((P.rep n m).x - (P.base n).x) := by
      rw [map_sub]
      ring
    rw [h3]
    exact (norm_add_le _ _).trans (by linarith)
  have hvu : (n, k) ≠ (n', k') → ‖P.β γ n' m' * F.v n' k' (F.u n k)‖ ≤ 2 * η := fun hne =>
    hβmul (F.v_u_ne n k hkR n' k' hkR' hne)
  have hexp : ((P.rep n' m').f + P.β γ n' m' • F.v n' k') ((P.rep n m).x + F.u n k) =
      ((P.rep n' m').f (P.rep n m).x + (P.rep n' m').f (F.u n k)) +
        P.β γ n' m' * F.v n' k' (P.rep n m).x + P.β γ n' m' * F.v n' k' (F.u n k) := by
    simp only [add_apply, smul_apply, map_add, smul_eq_mul]
    ring
  rcases lt_trichotomy n n' with hlt | rfl | hgt
  ·
    have h1 : ‖(P.rep n' m').f (P.rep n m).x + (P.rep n' m').f (F.u n k)‖ ≤
        (1 - ρ) * (1 + r) := by
      rw [← map_add]
      exact key _ _ hf'1 (F.norm_rep_add_u_le hact hkR)
    have h2 := hβmul (hvx hlt.le)
    have h3 := hvu fun h => hlt.ne (congrArg Prod.fst h)
    rw [hexp]
    refine norm_add₃_le.trans ?_
    nlinarith [mul_nonneg hρ.le hr0]
  ·
    have hfx : ‖(P.rep n m').f (F.u n k)‖ ≤ η + 2 * r := hfu le_rfl
    have h2 := hβmul (hvx le_rfl)
    rcases eq_or_ne k k' with rfl | hkk
    ·
      obtain ⟨hx', -, -⟩ := P.rep_sub_base hact'
      have hxx : N ((P.rep n m).x - (P.rep n m').x) ≤ 2 * r := by
        have heq : (P.rep n m).x - (P.rep n m').x =
            ((P.rep n m).x - (P.base n).x) - ((P.rep n m').x - (P.base n).x) := by abel
        rw [heq]
        exact (map_sub_le_add N _ _).trans (by linarith)
      have hT1 : ‖(P.rep n m').f (P.rep n m).x + ((1 - γ : ℝ) : 𝕜) * (P.rep n m').c‖ ≤
          1 - ρ + 2 * γ + 2 * r := by
        have heq : (P.rep n m').f (P.rep n m).x + ((1 - γ : ℝ) : 𝕜) * (P.rep n m').c =
            (P.rep n m').a - (γ : 𝕜) * (P.rep n m').c +
              (P.rep n m').f ((P.rep n m).x - (P.rep n m').x) := by
          simp only [ParamPart0.c, map_sub]
          push_cast
          ring
        have h1 := key (P.rep n m').f _ (hf'1.trans (by linarith : 1 - ρ ≤ 1)) hxx
        have h3 : ‖(γ : 𝕜) * (P.rep n m').c‖ ≤ γ * 2 := by
          rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hγ0]
          exact mul_le_mul_of_nonneg_left (ParamPart0.norm_c_le_two (P.rep_isParam _ _)) hγ0
        rw [heq]
        refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
        linarith [hgood'.2.2.2.1]
      have hT4 : ‖P.β γ n m' * F.v n k (F.u n k) - ((1 - γ : ℝ) : 𝕜) * (P.rep n m').c‖ ≤
          2 * η := by
        rw [← P.β_mul_base_c hρ γ hact', ← mul_sub]
        exact hβmul (F.v_u_diag n k hkR)
      have heq : ((P.rep n m').f (P.rep n m).x + (P.rep n m').f (F.u n k)) +
          P.β γ n m' * F.v n k (P.rep n m).x + P.β γ n m' * F.v n k (F.u n k) =
          ((P.rep n m').f (P.rep n m).x + ((1 - γ : ℝ) : 𝕜) * (P.rep n m').c) +
            (P.rep n m').f (F.u n k) + P.β γ n m' * F.v n k (P.rep n m).x +
            (P.β γ n m' * F.v n k (F.u n k) - ((1 - γ : ℝ) : 𝕜) * (P.rep n m').c) := by ring
      rw [hexp, heq]
      refine (norm_add_le _ _).trans ((add_le_add norm_add₃_le le_rfl).trans ?_)
      linarith
    ·
      have h1 : ‖(P.rep n m').f (P.rep n m).x‖ ≤ (1 - ρ) * 1 :=
        key _ _ hf'1 (P.rep_isParam n m).bounds.1
      have h3 := hvu fun h => hkk (congrArg Prod.snd h)
      rw [hexp]
      refine (norm_add_le _ _).trans ((add_le_add norm_add₃_le le_rfl).trans ?_)
      linarith
  ·
    have hxn : N (P.rep n m).x ≤ 1 - ρ + r := by
      have h0 := (P.base_good n m hact).2.1
      have heq : (P.rep n m).x = (P.base n).x + ((P.rep n m).x - (P.base n).x) := by abel
      rw [heq]
      exact (map_add_le_add N _ _).trans (by linarith)
    have hg := F.dual_rep_add_β_le hact' hkR' γ
    have h1 := key _ _ (hg.trans (by linarith : 1 + r + 2 * ‖P.β γ n' m' - 1‖ ≤
      1 + r + 2 * b₁)) hxn
    have h2 := hfu hgt.le
    have h3 := hvu fun h => hgt.ne' (congrArg Prod.fst h)
    have heq : ((P.rep n' m').f (P.rep n m).x + (P.rep n' m').f (F.u n k)) +
        P.β γ n' m' * F.v n' k' (P.rep n m).x + P.β γ n' m' * F.v n' k' (F.u n k) =
        ((P.rep n' m').f + P.β γ n' m' • F.v n' k') (P.rep n m).x +
          (P.rep n' m').f (F.u n k) + P.β γ n' m' * F.v n' k' (F.u n k) := by
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hexp, heq]
    refine norm_add₃_le.trans ?_
    have h4 : (r + 2 * b₁) * (1 - ρ + r) ≤ (r + 2 * b₁) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
theorem norm_G_Y_le_one (hC : Choice θ s ρ δ γ r κ d η ξ) {ℓ ℓ' : LiftPart0} (hℓ : F.Valid ℓ)
    (hℓ' : F.Valid ℓ') : ‖F.G δ γ ℓ' (F.Y δ γ ℓ)‖ ≤ 1 := by
  obtain ⟨hρ8, hδρ, hsq, hγsq, hr, hγ, hη⟩ := hC.small
  have hρ := hC.ρ_pos
  have hδ := hC.δ_pos
  have hγ0 := hC.γ_pos.le
  have hsq0 := Real.sqrt_nonneg γ
  have hρs : ρ * Real.sqrt γ ≤ 1 / 8 * Real.sqrt γ := mul_le_mul_of_nonneg_right hρ8 hsq0
  have hδs : δ * ρ ≤ δ * (1 / 8) := mul_le_mul_of_nonneg_left hρ8 hδ.le
  have hsq1 : Real.sqrt γ ≤ 1 := by nlinarith
  have hr1 : r ≤ 1 := by nlinarith
  have hss := Real.mul_self_sqrt hγ0
  obtain ⟨hact, hk, hj⟩ := hℓ
  obtain ⟨hact', hk', hj'⟩ := hℓ'
  have hβ := P.norm_β_le_two hC hact'
  have hβ1 := P.norm_β_sub_one_le_of_choice hC hact'
  have hmain := F.norm_main_le hρ hγ0 hr1 ⟨hact, hk, hj⟩ ⟨hact', hk', hj'⟩ hβ hβ1
  have hb := (P.rep_isParam ℓ.n ℓ.m).bounds
  have hb' := (P.rep_isParam ℓ'.n ℓ'.m).bounds
  obtain ⟨hA1, hA⟩ := ParamPart0.A_mem hδ.le hb.1 hb.2.1
  obtain ⟨hA1', hA'⟩ := ParamPart0.A_mem hδ.le hb'.1 hb'.2.1
  have hA0 : 0 ≤ ParamPart0.A N δ (P.rep ℓ.n ℓ.m) := by linarith
  have hA0' : 0 ≤ ParamPart0.A N δ (P.rep ℓ'.n ℓ'.m) := by linarith
  have key : ∀ (φ : StrongDual 𝕜 X) (w : X) {a b : ℝ}, N.dual φ ≤ a → N w ≤ b →
      ‖φ w‖ ≤ a * b := fun φ w a b ha hb => (N.norm_apply_le_dual_mul φ w).trans
    (mul_le_mul ha hb (N.nonneg _) ((N.dual.nonneg _).trans ha))
  have ht : N (((ℓ.sgn γ : ℝ) : 𝕜) • F.e ℓ.n ℓ.m ℓ.j) ≤ Real.sqrt γ * 3 := by
    rw [map_smul_eq_mul, LiftPart0.norm_sgn]
    exact mul_le_mul_of_nonneg_left (F.norm_e _ _ _ hj) hsq0
  have hw : N.dual ((((ℓ'.sgn γ : ℝ) : 𝕜) * (P.rep ℓ'.n ℓ'.m).c) • F.e' ℓ'.n ℓ'.m ℓ'.j) ≤
      Real.sqrt γ * 2 * 3 := by
    rw [map_smul_eq_mul, norm_mul, LiftPart0.norm_sgn]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (ParamPart0.norm_c_le_two (P.rep_isParam _ _))
      hsq0) (F.dual_e' _ _ _ hj') (N.dual.nonneg _) (by positivity)
  have hg : N.dual ((P.rep ℓ'.n ℓ'.m).f + P.β γ ℓ'.n ℓ'.m • F.v ℓ'.n ℓ'.k) ≤ 2 :=
    (F.dual_rep_add_β_le hact' (F.Ra_subset _ _ hk') γ).trans (by linarith)
  have hxu := F.norm_rep_add_u_le hact (F.Ra_subset _ _ hk)
  have h2 := key _ _ hg ht
  have h3 := key _ _ hw hxu
  have h4 := key _ _ hw ht
  have hGY : F.G δ γ ℓ' (F.Y δ γ ℓ) =
      ((ParamPart0.A N δ (P.rep ℓ'.n ℓ'.m) : ℝ) : 𝕜) * (((ParamPart0.A N δ (P.rep ℓ.n ℓ.m) : ℝ) : 𝕜) *
        (((P.rep ℓ'.n ℓ'.m).f + P.β γ ℓ'.n ℓ'.m • F.v ℓ'.n ℓ'.k)
            ((P.rep ℓ.n ℓ.m).x + F.u ℓ.n ℓ.k) +
          ((P.rep ℓ'.n ℓ'.m).f + P.β γ ℓ'.n ℓ'.m • F.v ℓ'.n ℓ'.k)
            (((ℓ.sgn γ : ℝ) : 𝕜) • F.e ℓ.n ℓ.m ℓ.j) +
          ((((ℓ'.sgn γ : ℝ) : 𝕜) * (P.rep ℓ'.n ℓ'.m).c) • F.e' ℓ'.n ℓ'.m ℓ'.j)
            ((P.rep ℓ.n ℓ.m).x + F.u ℓ.n ℓ.k) +
          ((((ℓ'.sgn γ : ℝ) : 𝕜) * (P.rep ℓ'.n ℓ'.m).c) • F.e' ℓ'.n ℓ'.m ℓ'.j)
            (((ℓ.sgn γ : ℝ) : 𝕜) • F.e ℓ.n ℓ.m ℓ.j))) := by
    simp only [FamiliesPart0.G, FamiliesPart0.Y, smul_apply, map_smul, add_apply, map_add, smul_eq_mul]
    ring
  rw [hGY, norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg hA0,
    abs_of_nonneg hA0']
  have hX := (norm_add_le _ _).trans (add_le_add norm_add₃_le le_rfl) |>.trans
    (add_le_add (add_le_add (add_le_add hmain h2) h3) h4)
  have hX' : 1 - ρ + 8 * r + 2 * γ + 5 * η + 4 * (3 * Real.sqrt γ / 1000) +
      2 * (Real.sqrt γ * 3) + Real.sqrt γ * 2 * 3 * (1 + r) +
      Real.sqrt γ * 2 * 3 * (Real.sqrt γ * 3) ≤ 1 - ρ + δ / 40 := by
    nlinarith
  have h5 := mul_le_mul hA (hX.trans hX') (norm_nonneg _) (by linarith)
  have h6 := mul_le_mul hA' h5 (by positivity) (by linarith)
  refine h6.trans ?_
  nlinarith [mul_pos hδ hδ, mul_pos hδ hρ]
theorem forall_V_le (hC : Choice θ s ρ δ γ r κ d η ξ) :
    ∀ g ∈ F.V δ γ, N.dual g ≤ 1 + 11 / 10 * δ := by
  rintro g ⟨ℓ, hℓ, rfl⟩
  exact F.dual_G_le hC hℓ
theorem forall_U_le (hC : Choice θ s ρ δ γ r κ d η ξ) :
    ∀ y ∈ F.U δ γ, N y ≤ 1 + 11 / 10 * δ := by
  rintro y ⟨ℓ, hℓ, rfl⟩
  exact F.norm_Y_le hC hℓ
theorem newNorm_Y_le_one (hC : Choice θ s ρ δ γ r κ d η ξ) {ℓ : LiftPart0} (hℓ : F.Valid ℓ) :
    F.newNorm δ γ (F.Y δ γ ℓ) ≤ 1 :=
  EquivNormPart0.perturb_le_one_of_mem_right (F.forall_V_le hC) (F.forall_U_le hC) ⟨ℓ, hℓ, rfl⟩
theorem dual_newNorm_G_le_one (hC : Choice θ s ρ δ γ r κ d η ξ) {ℓ : LiftPart0} (hℓ : F.Valid ℓ) :
    (F.newNorm δ γ).dual (F.G δ γ ℓ) ≤ 1 :=
  EquivNormPart0.dual_perturb_le_one_of_mem (F.forall_V_le hC) (F.forall_U_le hC) ⟨ℓ, hℓ, rfl⟩
    (by
      rintro _ ⟨ℓ', hℓ', rfl⟩
      exact F.norm_G_Y_le_one hC hℓ' hℓ)
theorem newNorm_le (hC : Choice θ s ρ δ γ r κ d η ξ) (x : X) :
    F.newNorm δ γ x ≤ (1 + 11 / 10 * δ) * N x :=
  EquivNormPart0.perturb_le_mul (F.forall_V_le hC) (F.forall_U_le hC) hC.one_le_C x
theorem le_newNorm (hC : Choice θ s ρ δ γ r κ d η ξ) (x : X) :
    N x ≤ (1 + 11 / 10 * δ) * F.newNorm δ γ x :=
  EquivNormPart0.le_mul_perturb (F.forall_V_le hC) (F.forall_U_le hC) hC.one_le_C x
theorem dist_newNorm_le (hC : Choice θ s ρ δ γ r κ d η ξ) :
    dist (F.newNorm δ γ) N ≤ Real.log (1 + 11 / 10 * δ) :=
  EquivNormPart0.dist_perturb_le (F.forall_V_le hC) (F.forall_U_le hC) hC.one_le_C
theorem lt_or_exists_lt_of_lt_newNorm (hC : Choice θ s ρ δ γ r κ d η ξ) {x : X} {t : ℝ}
    (h : t < F.newNorm δ γ x) : t < N x ∨ ∃ g ∈ F.V δ γ, t < ‖g x‖ :=
  EquivNormPart0.lt_or_exists_lt_of_lt_perturb (F.forall_V_le hC) (F.forall_U_le hC) h
theorem exists_lt_of_lt_dual_newNorm (hC : Choice θ s ρ δ γ r κ d η ξ)
    {f : StrongDual 𝕜 X} {t : ℝ} (h : t < (F.newNorm δ γ).dual f) :
    (∃ x, N x ≤ 1 ∧ (∀ g ∈ F.V δ γ, ‖g x‖ ≤ 1) ∧ t < ‖f x‖) ∨ ∃ u ∈ F.U δ γ, t < ‖f u‖ :=
  EquivNormPart0.exists_lt_of_lt_dual_perturb (F.forall_V_le hC) (F.forall_U_le hC) h
end FamiliesPart0
end NormAttainmentPart0
end
section
noncomputable section
open Filter Topology
namespace NormAttainmentPart0
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
theorem EquivNormPart0.dual_le_of_forall_le (N : EquivNormPart0 𝕜 X) {f : StrongDual 𝕜 X} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ x, N x ≤ 1 → ‖f x‖ ≤ c) : N.dual f ≤ c := by
  refine N.dual_le hc fun x => ?_
  have := EquivNormPart0.apply_le_div_mul_of_forall_le ((normSeminorm 𝕜 𝕜).comp f.toLinearMap) N
    one_pos (fun x hx => by simpa using h x hx) x
  simpa using this
theorem tendsto_zero_of_forall_eventually_norm_le {E : Type*} [SeminormedAddCommGroup E]
    {a : ℕ → E} (h : ∀ ε > 0, ∀ᶠ i in atTop, ‖a i‖ ≤ ε) : Tendsto a atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le (norm_nonneg _),
    fun a ha => ?_⟩
  exact (h (a / 2) (by linarith)).mono fun i hi => by linarith
theorem tendsto_dual_comp_of_isCompactOperator (N : EquivNormPart0 𝕜 X) {K : X →L[𝕜] X}
    (hK : IsCompactOperator K) {g : ℕ → StrongDual 𝕜 X} {C : ℝ} (hg : ∀ i, N.dual (g i) ≤ C)
    (hg0 : WeakStarTendsto g 0) : Tendsto (fun i => N.dual ((g i).comp K)) atTop (𝓝 0) := by
  obtain ⟨L, hL, hKL⟩ := hK.image_closedBall_subset_compact N.lower⁻¹
  set B := N.dual.lower⁻¹ * C with hBdef
  have hgB : ∀ i, ‖g i‖ ≤ B := fun i => (N.dual.norm_le_mul _).trans
    (mul_le_mul_of_nonneg_left (hg i) (inv_nonneg.2 N.dual.lower_pos.le))
  have hB : 0 ≤ B := (norm_nonneg _).trans (hgB 0)
  refine tendsto_zero_of_forall_eventually_norm_le fun ε hε => ?_
  have he : 0 < ε / (2 * (B + 1)) := by positivity
  obtain ⟨t, -, htf, hcover⟩ := finite_cover_balls_of_compact hL he
  have hev : ∀ᶠ i in atTop, ∀ y ∈ t, ‖g i y‖ ≤ ε / 2 := by
    refine (Filter.eventually_all_finite htf).2 fun y _ => ?_
    have h0 := (hg0 y).norm
    simp only [zero_apply, norm_zero] at h0
    exact (h0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))).mono fun i hi => hi.le
  refine hev.mono fun i hi => ?_
  rw [Real.norm_of_nonneg (N.dual.nonneg _)]
  have hBe : B * (ε / (2 * (B + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine N.dual_le_of_forall_le hε.le fun x hx => ?_
  have hxB : x ∈ Metric.closedBall (0 : X) N.lower⁻¹ := by
    rw [mem_closedBall_zero_iff]
    exact (N.norm_le_mul x).trans (by
      simpa using mul_le_mul_of_nonneg_left hx (inv_nonneg.2 N.lower_pos.le))
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcover (hKL ⟨x, hxB, rfl⟩))
  rw [Metric.mem_ball, dist_eq_norm] at hxy
  have h1 : ‖g i (K x - y)‖ ≤ B * (ε / (2 * (B + 1))) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hgB i) hxy.le (norm_nonneg _) hB)
  have h2 : ‖g i (K x)‖ ≤ ‖g i y‖ + ‖g i (K x - y)‖ := by
    rw [map_sub]
    simpa using norm_le_insert' (g i (K x)) (g i y)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  linarith [hi y hy]
namespace FamiliesPart0
theorem norm_add₈_le {E : Type*} [SeminormedAddCommGroup E] (a b c d e f g h : E) :
    ‖a + b + c + d + e + f + g + h‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ + ‖h‖ := by
  have h1 := norm_add_le (a + b + c + d + e + f + g) h
  have h2 := norm_add_le (a + b + c + d + e + f) g
  have h3 := norm_add_le (a + b + c + d + e) f
  have h4 := norm_add_le (a + b + c + d) e
  have h5 := norm_add_le (a + b + c) d
  have h6 := norm_add_le (a + b) c
  have h7 := norm_add_le a b
  linarith
theorem LiftPart0.sgn_mul_sgn {γ : ℝ} (hγ : 0 ≤ γ) (ℓ ℓ' : LiftPart0) :
    ℓ.sgn γ * ℓ'.sgn γ = if ℓ.σ = ℓ'.σ then γ else -γ := by
  obtain ⟨_, _, _, _, _ | _⟩ := ℓ <;> obtain ⟨_, _, _, _, _ | _⟩ := ℓ' <;>
    simp [LiftPart0.sgn, Real.mul_self_sqrt hγ]
theorem LiftPart0.abs_coef_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (ℓ ℓ' : LiftPart0) :
    |ℓ.coef γ ℓ'| ≤ 1 := by
  unfold LiftPart0.coef
  rw [abs_le]
  split_ifs <;> constructor <;> linarith
theorem sum_ofReal_mul_const_add {ι : Type*} (t : Finset ι) (w : ι → ℝ)
    (hw : ∑ j ∈ t, w j = 1) (C : 𝕜) (D : ι → 𝕜) :
    ∑ j ∈ t, ((w j : ℝ) : 𝕜) * (C + D j) = C + ∑ j ∈ t, ((w j : ℝ) : 𝕜) * D j := by
  have h : ∑ j ∈ t, ((w j : ℝ) : 𝕜) = 1 := by
    rw [← RCLike.ofReal_sum, hw, RCLike.ofReal_one]
  rw [Finset.sum_congr rfl fun j _ => mul_add (((w j : ℝ) : 𝕜)) C (D j),
    Finset.sum_add_distrib, ← Finset.sum_mul, h, one_mul]
theorem sum_ofReal_mul_add_const {ι : Type*} (t : Finset ι) (w : ι → ℝ)
    (hw : ∑ j ∈ t, w j = 1) (C : 𝕜) (D : ι → 𝕜) :
    ∑ j ∈ t, ((w j : ℝ) : 𝕜) * (D j + C) = ∑ j ∈ t, ((w j : ℝ) : 𝕜) * D j + C := by
  rw [Finset.sum_congr rfl fun j _ => by rw [add_comm (D j) C], sum_ofReal_mul_const_add t w hw,
    add_comm]
theorem norm_sum_ofReal_mul_le {ι : Type*} (t : Finset ι) (w : ι → ℝ)
    (hw0 : ∀ j ∈ t, 0 ≤ w j) (hw : ∑ j ∈ t, w j = 1) (Z : ι → 𝕜) {B : ℝ}
    (hZ : ∀ j ∈ t, ‖Z j‖ ≤ B) : ‖∑ j ∈ t, ((w j : ℝ) : 𝕜) * Z j‖ ≤ B := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ t, ‖((w j : ℝ) : 𝕜) * Z j‖ ≤ ∑ j ∈ t, w j * B :=
        Finset.sum_le_sum fun j hj => by
          rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hw0 j hj)]
          exact mul_le_mul_of_nonneg_left (hZ j hj) (hw0 j hj)
    _ = B := by rw [← Finset.sum_mul, hw, one_mul]
theorem sum_ofReal_mul_apply {ι : Type*} (t : Finset ι) (w : ι → ℝ) (hw : ∑ k ∈ t, w k = 1)
    (f : StrongDual 𝕜 X) (β : 𝕜) (v : ι → StrongDual 𝕜 X) (x : X) (u : ι → X)
    (T : X →L[𝕜] X) :
    ∑ k ∈ t, ((w k : ℝ) : 𝕜) * (f + β • v k) (T (x + u k)) =
      f (T x) + f (T (∑ k ∈ t, ((w k : ℝ) : 𝕜) • u k)) +
        β * (∑ k ∈ t, ((w k : ℝ) : 𝕜) • v k) (T x) +
        β * ∑ k ∈ t, ((w k : ℝ) : 𝕜) * v k (T (u k)) := by
  have h : ∑ k ∈ t, ((w k : ℝ) : 𝕜) = 1 := by
    rw [← RCLike.ofReal_sum, hw, RCLike.ofReal_one]
  calc ∑ k ∈ t, ((w k : ℝ) : 𝕜) * (f + β • v k) (T (x + u k))
      = ∑ k ∈ t, (((w k : ℝ) : 𝕜) * f (T x) + ((w k : ℝ) : 𝕜) * f (T (u k)) +
          β * (((w k : ℝ) : 𝕜) * v k (T x)) + β * (((w k : ℝ) : 𝕜) * v k (T (u k)))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [add_apply, smul_apply, map_add, smul_eq_mul]
        ring
    _ = (∑ k ∈ t, ((w k : ℝ) : 𝕜)) * f (T x) + ∑ k ∈ t, ((w k : ℝ) : 𝕜) * f (T (u k)) +
          β * ∑ k ∈ t, ((w k : ℝ) : 𝕜) * v k (T x) +
          β * ∑ k ∈ t, ((w k : ℝ) : 𝕜) * v k (T (u k)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    _ = _ := by
        rw [h, one_mul]
        simp only [map_sum, map_smul, smul_eq_mul, sum_apply, smul_apply]
variable {N : EquivNormPart0 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)} {ρ r d η : ℝ}
  {P : PartitionPart0 N ρ r d} (F : FamiliesPart0 N z P η) {θ s δ γ κ ξ : ℝ}
theorem G_apply_Y (δ γ : ℝ) (ℓ : LiftPart0) (T : X →L[𝕜] X) :
    F.G δ γ ℓ (T (F.Y δ γ ℓ)) = ((ParamPart0.A N δ (P.rep ℓ.n ℓ.m) : ℝ) : 𝕜) ^ 2 *
      (((P.rep ℓ.n ℓ.m).f + P.β γ ℓ.n ℓ.m • F.v ℓ.n ℓ.k) (T ((P.rep ℓ.n ℓ.m).x + F.u ℓ.n ℓ.k)) +
        ((ℓ.sgn γ : ℝ) : 𝕜) * (((P.rep ℓ.n ℓ.m).f + P.β γ ℓ.n ℓ.m • F.v ℓ.n ℓ.k)
            (T (F.e ℓ.n ℓ.m ℓ.j)) +
          (P.rep ℓ.n ℓ.m).c * F.e' ℓ.n ℓ.m ℓ.j (T ((P.rep ℓ.n ℓ.m).x + F.u ℓ.n ℓ.k))) +
        ((ℓ.sgn γ : ℝ) : 𝕜) ^ 2 * ((P.rep ℓ.n ℓ.m).c * F.e' ℓ.n ℓ.m ℓ.j (T (F.e ℓ.n ℓ.m ℓ.j)))) := by
  simp only [FamiliesPart0.G, FamiliesPart0.Y, smul_apply, map_smul, map_add, add_apply, smul_eq_mul]
  ring
theorem tendsto_K_terms {K : X →L[𝕜] X} (hK : IsCompactOperator K) {ℓ : ℕ → LiftPart0}
    (hℓ : ∀ i, F.Valid (ℓ i)) (hn : Tendsto (fun i => (ℓ i).n) atTop atTop) :
    Tendsto (fun i => N (K (F.u (ℓ i).n (ℓ i).k))) atTop (𝓝 0) ∧
      Tendsto (fun i => N (K (F.e (ℓ i).n (ℓ i).m (ℓ i).j))) atTop (𝓝 0) ∧
      Tendsto (fun i => N.dual ((F.v (ℓ i).n (ℓ i).k).comp K)) atTop (𝓝 0) ∧
      Tendsto (fun i => N.dual ((F.e' (ℓ i).n (ℓ i).m (ℓ i).j).comp K)) atTop (𝓝 0) := by
  have hk : ∀ i, (ℓ i).k ∈ F.R (ℓ i).n := fun i => F.Ra_subset _ _ (hℓ i).2.1
  have hb := fun n => (P.base_isParam n).bounds
  have hu : ∀ i, N (F.u (ℓ i).n (ℓ i).k) ≤ 2 := fun i => by
    have h := F.norm_base_add_u _ _ (hk i)
    have h' : N (F.u (ℓ i).n (ℓ i).k) ≤ N ((P.base (ℓ i).n).x + F.u (ℓ i).n (ℓ i).k) +
        N (P.base (ℓ i).n).x := by
      simpa using map_sub_le_add N ((P.base (ℓ i).n).x + F.u (ℓ i).n (ℓ i).k)
        (P.base (ℓ i).n).x
    linarith [(hb (ℓ i).n).1]
  have hv : ∀ i, N.dual (F.v (ℓ i).n (ℓ i).k) ≤ 2 := fun i => by
    have h := F.dual_base_add_v _ _ (hk i)
    have h' : N.dual (F.v (ℓ i).n (ℓ i).k) ≤ N.dual ((P.base (ℓ i).n).f + F.v (ℓ i).n (ℓ i).k) +
        N.dual (P.base (ℓ i).n).f := by
      simpa using map_sub_le_add N.dual ((P.base (ℓ i).n).f + F.v (ℓ i).n (ℓ i).k)
        (P.base (ℓ i).n).f
    linarith [(hb (ℓ i).n).2.1]
  have hev : ∀ n₀, ∀ᶠ i in atTop, n₀ ≤ (ℓ i).n := fun n₀ => hn.eventually_ge_atTop n₀
  have hwu : WeakTendsto 𝕜 (fun i => F.u (ℓ i).n (ℓ i).k) 0 := fun φ => by
    rw [map_zero]
    refine tendsto_zero_of_forall_eventually_norm_le fun ε hε => ?_
    obtain ⟨n₀, hn₀⟩ := F.u_weak φ ε hε
    exact (hev n₀).mono fun i hi => hn₀ _ hi _ (hk i)
  have hwe : WeakTendsto 𝕜 (fun i => F.e (ℓ i).n (ℓ i).m (ℓ i).j) 0 := fun φ => by
    rw [map_zero]
    refine tendsto_zero_of_forall_eventually_norm_le fun ε hε => ?_
    obtain ⟨n₀, hn₀⟩ := F.e_weak φ ε hε
    exact (hev n₀).mono fun i hi => hn₀ _ hi _ _ (hℓ i).2.2
  have hwv : WeakStarTendsto (fun i => F.v (ℓ i).n (ℓ i).k) 0 := fun w => by
    rw [zero_apply]
    refine tendsto_zero_of_forall_eventually_norm_le fun ε hε => ?_
    obtain ⟨n₀, hn₀⟩ := F.v_weakStar w ε hε
    exact (hev n₀).mono fun i hi => hn₀ _ hi _ (hk i)
  have hwe' : WeakStarTendsto (fun i => F.e' (ℓ i).n (ℓ i).m (ℓ i).j) 0 := fun w => by
    rw [zero_apply]
    refine tendsto_zero_of_forall_eventually_norm_le fun ε hε => ?_
    obtain ⟨n₀, hn₀⟩ := F.e'_weakStar w ε hε
    exact (hev n₀).mono fun i hi => hn₀ _ hi _ _ (hℓ i).2.2
  have hKu := tendsto_of_isCompactOperator_of_weakTendsto hK hwu
  have hKe := tendsto_of_isCompactOperator_of_weakTendsto hK hwe
  rw [map_zero] at hKu hKe
  exact ⟨N.tendsto_zero_of_tendsto_zero hKu, N.tendsto_zero_of_tendsto_zero hKe,
    tendsto_dual_comp_of_isCompactOperator N hK hv hwv,
    tendsto_dual_comp_of_isCompactOperator N hK (fun i => F.dual_e' _ _ _ (hℓ i).2.2) hwe'⟩
theorem gain (hC : Choice θ s ρ δ γ r κ d η ξ) (hzN : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T)
    (M' : EquivNormPart0 𝕜 X) (hY : ∀ ℓ, F.Valid ℓ → M' (F.Y δ γ ℓ) ≤ 1)
    (hG : ∀ ℓ, F.Valid ℓ → M'.dual (F.G δ γ ℓ) ≤ 1) {p : ParamPart0 𝕜 X} (hp : p.IsGood N ρ)
    (T : X →L[𝕜] X) :
    ‖p.W z T‖ ≤ (ParamPart0.A N δ p ^ 2)⁻¹ * M'.opNorm T +
      (6 * η / ρ + 3 * d) * (N.opNorm T + M'.opNorm T) := by
  obtain ⟨hρ8, hδρ, hsq, hγsq, hr, hγ, hη⟩ := hC.small
  have hρ := hC.ρ_pos
  have hδ := hC.δ_pos
  have hγ0 := hC.γ_pos.le
  have hd := hC.d_pos
  have hη0 := hC.η_pos
  have hTN := N.opNorm_nonneg T
  have hTM := M'.opNorm_nonneg T
  obtain ⟨n, m, hact, hD⟩ := P.exists_active p hp
  have hqb := (P.rep_isParam n m).bounds
  have hpb := hp.isParam.bounds
  have hβ := P.norm_β_le_two hC hact
  obtain ⟨hA1, hA⟩ := ParamPart0.A_mem hδ.le hqb.1 hqb.2.1
  obtain ⟨hA1p, hAp⟩ := ParamPart0.A_mem hδ.le hpb.1 hpb.2.1
  have hM : ∀ ℓ, F.Valid ℓ → ‖F.G δ γ ℓ (T (F.Y δ γ ℓ))‖ ≤ M'.opNorm T := fun ℓ hℓ =>
    (M'.norm_apply_le_dual_mul _ _).trans <| by
      calc M'.dual (F.G δ γ ℓ) * M' (T (F.Y δ γ ℓ)) ≤ 1 * (M'.opNorm T * 1) :=
            mul_le_mul (hG ℓ hℓ) ((M'.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_left (hY ℓ hℓ) hTM)) (M'.nonneg _) zero_le_one
        _ = _ := by ring
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = ParamPart0.A N δ (P.rep n m) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → 𝕜, ∀ k, g k =
      ((P.rep n m).f + P.β γ n m • F.v n k) (T ((P.rep n m).x + F.u n k)) := ⟨_, fun _ => rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℕ → 𝕜, ∀ j, Ψ j = F.e' n m j (T (F.e n m j)) := ⟨_, fun _ => rfl⟩
  have hpair : ∀ k j, F.G δ γ ⟨n, m, k, j, true⟩ (T (F.Y δ γ ⟨n, m, k, j, true⟩)) +
      F.G δ γ ⟨n, m, k, j, false⟩ (T (F.Y δ γ ⟨n, m, k, j, false⟩)) =
      2 * ((A : 𝕜) ^ 2 * g k + (A : 𝕜) ^ 2 * ((γ : 𝕜) * ((P.rep n m).c * Ψ j))) := by
    intro k j
    have h1 : ((LiftPart0.sgn γ ⟨n, m, k, j, true⟩ : ℝ) : 𝕜) = ((Real.sqrt γ : ℝ) : 𝕜) := by
      simp [LiftPart0.sgn]
    have h2 : ((LiftPart0.sgn γ ⟨n, m, k, j, false⟩ : ℝ) : 𝕜) = -((Real.sqrt γ : ℝ) : 𝕜) := by
      simp [LiftPart0.sgn]
    have hs : ((Real.sqrt γ : ℝ) : 𝕜) ^ 2 = (γ : 𝕜) := by
      rw [← RCLike.ofReal_pow, Real.sq_sqrt hγ0]
    rw [F.G_apply_Y, F.G_apply_Y, h1, h2, hg, hΨ, hAdef]
    linear_combination (2 * ((ParamPart0.A N δ (P.rep n m) : ℝ) : 𝕜) ^ 2 *
      ((P.rep n m).c * F.e' n m j (T (F.e n m j)))) * hs
  have hΦ : ∀ k ∈ F.Ra n m, ∀ j ∈ F.Q n m,
      ‖(A : 𝕜) ^ 2 * g k + (A : 𝕜) ^ 2 * ((γ : 𝕜) * ((P.rep n m).c * Ψ j))‖ ≤ M'.opNorm T := by
    intro k hk j hj
    have h1 := hM _ (show F.Valid ⟨n, m, k, j, true⟩ from ⟨hact, hk, hj⟩)
    have h2 := hM _ (show F.Valid ⟨n, m, k, j, false⟩ from ⟨hact, hk, hj⟩)
    have h3 : ‖(2 : 𝕜) * ((A : 𝕜) ^ 2 * g k + (A : 𝕜) ^ 2 * ((γ : 𝕜) * ((P.rep n m).c * Ψ j)))‖
        ≤ 2 * M'.opNorm T := by
      rw [← hpair]
      exact (norm_add_le _ _).trans (by linarith)
    rw [norm_mul, RCLike.norm_two] at h3
    linarith
  have hSnorm : ‖∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) * ∑ j ∈ F.Q n m,
      ((F.wc n m j : ℝ) : 𝕜) * ((A : 𝕜) ^ 2 * g k +
        (A : 𝕜) ^ 2 * ((γ : 𝕜) * ((P.rep n m).c * Ψ j)))‖ ≤ M'.opNorm T :=
    norm_sum_ofReal_mul_le _ _ (fun k _ => F.wa_nonneg n m k) (F.wa_sum n m) _ fun k hk =>
      norm_sum_ofReal_mul_le _ _ (fun j _ => F.wc_nonneg n m j) (F.wc_sum n m) _ fun j hj =>
        hΦ k hk j hj
  have hSval : ∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) * ∑ j ∈ F.Q n m,
      ((F.wc n m j : ℝ) : 𝕜) * ((A : 𝕜) ^ 2 * g k +
        (A : 𝕜) ^ 2 * ((γ : 𝕜) * ((P.rep n m).c * Ψ j))) =
      (A : 𝕜) ^ 2 * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) * g k +
        (γ : 𝕜) * ((P.rep n m).c * ∑ j ∈ F.Q n m, ((F.wc n m j : ℝ) : 𝕜) * Ψ j)) := by
    simp only [sum_ofReal_mul_const_add _ _ (F.wc_sum n m)]
    rw [sum_ofReal_mul_add_const _ _ (F.wa_sum n m), mul_add, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  have hgsum := sum_ofReal_mul_apply (F.Ra n m) (F.wa n m) (F.wa_sum n m) (P.rep n m).f
    (P.β γ n m) (F.v n) (P.rep n m).x (F.u n) T
  simp only [← hg] at hgsum
  have he1 : ‖(P.rep n m).f (T (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.u n k))‖ ≤
      η * N.opNorm T :=
    calc _ ≤ N.dual (P.rep n m).f * N (T (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.u n k)) :=
          N.norm_apply_le_dual_mul _ _
      _ ≤ 1 * (N.opNorm T * η) :=
          mul_le_mul hqb.2.1 ((N.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (F.mazur_u n m) hTN)) (N.nonneg _) zero_le_one
      _ = _ := by ring
  have he2 : ‖P.β γ n m * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.v n k)
      (T (P.rep n m).x)‖ ≤ 2 * (η * N.opNorm T) := by
    rw [norm_mul]
    refine mul_le_mul hβ ?_ (norm_nonneg _) zero_le_two
    calc _ ≤ N.dual (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.v n k) * N (T (P.rep n m).x) :=
          N.norm_apply_le_dual_mul _ _
      _ ≤ η * (N.opNorm T * 1) :=
          mul_le_mul (F.mazur_v n m) ((N.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left hqb.1 hTN)) (N.nonneg _) hη0.le
      _ = _ := by ring
  have he3 : ‖P.β γ n m * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) * F.v n k (T (F.u n k)) -
      (P.base n).c * z T)‖ ≤ 2 * (η * N.opNorm T) := by
    rw [norm_mul]
    exact mul_le_mul hβ (F.mazur_uv n m T) (norm_nonneg _) zero_le_two
  have he4 : ‖(γ : 𝕜) * ((P.rep n m).c *
      (∑ j ∈ F.Q n m, ((F.wc n m j : ℝ) : 𝕜) * Ψ j - z T))‖ ≤ γ * (2 * (η * N.opNorm T)) := by
    rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hγ0]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (ParamPart0.norm_c_le_two (P.rep_isParam n m)) ?_
      (norm_nonneg _) zero_le_two) hγ0
    simp only [hΨ]
    exact F.code_mazur n m T
  have hβc := P.β_mul_base_c hρ γ hact
  push_cast at hβc
  have hid : (A : 𝕜) ^ 2 * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) * g k +
      (γ : 𝕜) * ((P.rep n m).c * ∑ j ∈ F.Q n m, ((F.wc n m j : ℝ) : 𝕜) * Ψ j)) =
      (A : 𝕜) ^ 2 * ((P.rep n m).W z T +
        ((P.rep n m).f (T (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.u n k)) +
          P.β γ n m * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.v n k) (T (P.rep n m).x) +
          P.β γ n m * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) * F.v n k (T (F.u n k)) -
            (P.base n).c * z T) +
          (γ : 𝕜) * ((P.rep n m).c *
            (∑ j ∈ F.Q n m, ((F.wc n m j : ℝ) : 𝕜) * Ψ j - z T)))) := by
    rw [hgsum, ParamPart0.W_apply]
    linear_combination ((A : 𝕜) ^ 2 * z T) * hβc
  rw [hSval, hid, norm_mul, norm_pow, RCLike.norm_ofReal] at hSnorm
  have hA0 : 0 < A := by rw [hAdef]; linarith
  rw [abs_of_pos hA0, ← le_inv_mul_iff₀ (by positivity)] at hSnorm
  have hδ1 : δ ≤ 1 := by linarith
  have hρ1 : ρ ≤ 1 := by linarith
  have hδρ1 : δ * ρ ≤ 1 * 1 := mul_le_mul hδ1 hρ1 hρ.le zero_le_one
  have hγ2 : γ * (2 * (η * N.opNorm T)) ≤ 1 / 2 * (2 * (η * N.opNorm T)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hWq : ‖(P.rep n m).W z T‖ ≤ (A ^ 2)⁻¹ * M'.opNorm T + 6 * (η * N.opNorm T) := by
    have h1 := norm_sub_le ((P.rep n m).W z T +
        ((P.rep n m).f (T (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.u n k)) +
          P.β γ n m * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.v n k) (T (P.rep n m).x) +
          P.β γ n m * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) * F.v n k (T (F.u n k)) -
            (P.base n).c * z T) +
          (γ : 𝕜) * ((P.rep n m).c *
            (∑ j ∈ F.Q n m, ((F.wc n m j : ℝ) : 𝕜) * Ψ j - z T))))
      ((P.rep n m).f (T (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.u n k)) +
          P.β γ n m * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.v n k) (T (P.rep n m).x) +
          P.β γ n m * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) * F.v n k (T (F.u n k)) -
            (P.base n).c * z T) +
          (γ : 𝕜) * ((P.rep n m).c *
            (∑ j ∈ F.Q n m, ((F.wc n m j : ℝ) : 𝕜) * Ψ j - z T)))
    rw [add_sub_cancel_right] at h1
    have h2 := (norm_add_le _ _).trans (add_le_add norm_add₃_le le_rfl) |>.trans
      (add_le_add (add_le_add (add_le_add he1 he2) he3) he4)
    linarith
  have hWpq := ParamPart0.norm_W_sub_le hzN hpb.2.1 hqb.1 (p := p) (q := P.rep n m) T
  have hWpq' : ‖p.W z T - (P.rep n m).W z T‖ ≤ 2 * d * N.opNorm T :=
    hWpq.trans (mul_le_mul_of_nonneg_right (by linarith) hTN)
  have hsplit : ‖p.W z T‖ ≤ ‖(P.rep n m).W z T‖ + ‖p.W z T - (P.rep n m).W z T‖ := by
    simpa using norm_add_le ((P.rep n m).W z T) (p.W z T - (P.rep n m).W z T)
  have hinv : (A ^ 2)⁻¹ ≤ (ParamPart0.A N δ p ^ 2)⁻¹ + d := by
    have hab : |ParamPart0.A N δ p - A| ≤ δ * (d / 20) := by
      rw [hAdef, ParamPart0.A, ParamPart0.A, show 1 + δ * ParamPart0.H N p - (1 + δ * ParamPart0.H N (P.rep n m)) =
        δ * (ParamPart0.H N p - ParamPart0.H N (P.rep n m)) by ring, abs_mul, abs_of_pos hδ]
      exact mul_le_mul_of_nonneg_left ((ParamPart0.abs_H_sub_le p _).trans (by linarith)) hδ.le
    have hA1' : 1 ≤ A := by rw [hAdef]; linarith
    have hAp1 : 1 ≤ ParamPart0.A N δ p := by linarith
    rw [← sub_le_iff_le_add', inv_sub_inv (by positivity) (by positivity),
      div_le_iff₀ (by positivity)]
    have h1 := abs_le.1 hab
    have h2 : 1 ≤ A ^ 2 * ParamPart0.A N δ p ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA1') (one_le_pow₀ hAp1)
    have h3 : ParamPart0.A N δ p ^ 2 - A ^ 2 ≤ δ * (d / 20) * (ParamPart0.A N δ p + A) := by
      have : ParamPart0.A N δ p ^ 2 - A ^ 2 = (ParamPart0.A N δ p - A) * (ParamPart0.A N δ p + A) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right h1.2 (by linarith)
    have h4 : δ * (d / 20) * (ParamPart0.A N δ p + A) ≤ 1 * (d / 20) * 4 := by
      have hA2 : A ≤ 1 + δ := by rw [hAdef]; exact hA
      exact mul_le_mul (mul_le_mul_of_nonneg_right hδ1 (by positivity)) (by linarith)
        (by linarith) (by positivity)
    exact (h3.trans (h4.trans (by linarith))).trans (le_mul_of_one_le_right hd.le h2)
  have h6 : 6 * η ≤ 6 * η / ρ := by
    rw [le_div_iff₀ hρ]
    exact mul_le_of_le_one_right (by positivity) hρ1
  have h7 := mul_le_mul_of_nonneg_right hinv hTM
  have h8 := mul_le_mul_of_nonneg_right h6 hTN
  have h9 : 0 ≤ 6 * η / ρ * M'.opNorm T := mul_nonneg (by positivity) hTM
  have h10 := mul_nonneg hd.le hTM
  have h11 := mul_nonneg hd.le hTN
  linarith
theorem compare (hC : Choice θ s ρ δ γ r κ d η ξ) (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {ℓ ℓ' : LiftPart0} (hℓ : F.Valid ℓ)
    (hℓ' : F.Valid ℓ') (hn : ℓ.n = ℓ'.n) {c : 𝕜} {K : X →L[𝕜] X} (hK : IsCompactOperator K)
    (hc : ‖c‖ ≤ 1) (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ 2) {p : ParamPart0 𝕜 X}
    (hp : p = P.rep ℓ.n ℓ.m ∨ p = P.rep ℓ'.n ℓ'.m) :
    ‖F.G δ γ ℓ' ((c • ContinuousLinearMap.id 𝕜 X + K) (F.Y δ γ ℓ)) -
        ((ParamPart0.A N δ (P.rep ℓ.n ℓ.m) * ParamPart0.A N δ (P.rep ℓ'.n ℓ'.m) : ℝ) : 𝕜) *
          (((ℓ.coef γ ℓ' : ℝ) : 𝕜) * p.W z (c • ContinuousLinearMap.id 𝕜 X + K) +
            ((1 - ℓ.coef γ ℓ' : ℝ) : 𝕜) * p.f ((c • ContinuousLinearMap.id 𝕜 X + K) p.x))‖ ≤
      ParamPart0.A N δ (P.rep ℓ.n ℓ.m) * ParamPart0.A N δ (P.rep ℓ'.n ℓ'.m) *
        (14 * η / ρ + (if ℓ.m = ℓ'.m then 0 else 21 * r / ρ) +
          10 / ρ * (N (K (F.u ℓ.n ℓ.k)) + N (K (F.e ℓ.n ℓ.m ℓ.j)) +
            N.dual ((F.v ℓ'.n ℓ'.k).comp K) + N.dual ((F.e' ℓ'.n ℓ'.m ℓ'.j).comp K))) := by
  obtain ⟨n, m, k, j, σ⟩ := ℓ
  obtain ⟨n', m', k', j', σ'⟩ := ℓ'
  obtain ⟨hact, hk, hj⟩ := hℓ
  obtain ⟨hact', hk', hj'⟩ := hℓ'
  dsimp only at hn hact hk hj hact' hk' hj' hp ⊢
  subst hn
  obtain ⟨hρ8, hδρ, hsq, hγsq, hr, hγ, hη⟩ := hC.small
  have hρ := hC.ρ_pos
  have hδ := hC.δ_pos
  have hγ0 := hC.γ_pos.le
  have hη0 := hC.η_pos.le
  have hr0 := hC.r_pos.le
  have hsq0 := Real.sqrt_nonneg γ
  have hδ1 : δ ≤ 1 := by linarith
  have hρ1 : ρ ≤ 1 := by linarith
  have hδρ1 : δ * ρ ≤ 1 * 1 := mul_le_mul hδ1 hρ1 hρ.le zero_le_one
  have hsq1 : Real.sqrt γ ≤ 1 / 1000 := by linarith
  have hγ1 : γ ≤ 1 / 2 := by linarith
  have hkR := F.Ra_subset _ _ hk
  have hkR' := F.Ra_subset _ _ hk'
  have hu := F.norm_u_le hkR
  have hv' := F.dual_v_le hkR'
  have he := F.norm_e _ _ _ hj
  have he' := F.dual_e' _ _ _ hj'
  have hqb := (P.rep_isParam n m).bounds
  have hqb' := (P.rep_isParam n m').bounds
  have hc' := ParamPart0.norm_c_le_two (P.rep_isParam n m')
  have hβ' := P.norm_β_le_two hC hact'
  have key : ∀ (φ : StrongDual 𝕜 X) (y : X) {a b : ℝ}, N.dual φ ≤ a → N y ≤ b →
      ‖φ y‖ ≤ a * b := fun φ y a b ha hb => (N.norm_apply_le_dual_mul φ y).trans
    (mul_le_mul ha hb (N.nonneg _) ((N.dual.nonneg _).trans ha))
  set T := c • ContinuousLinearMap.id 𝕜 X + K with hTdef
  have hzT : z T = c := by
    rw [hTdef, map_add, map_smul, hz1, hzK K hK, smul_eq_mul, mul_one, add_zero]
  have hTy : ∀ y, N (T y) ≤ 2 * N y := fun y =>
    (N.le_opNorm T y).trans (mul_le_mul_of_nonneg_right hT (N.nonneg _))
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀ : ℝ, κ₀ = LiftPart0.coef γ ⟨n, m, k, j, σ⟩ ⟨n, m', k', j', σ'⟩ :=
    ⟨_, rfl⟩
  rw [← hκ₀]
  have hκabs : ‖((κ₀ : ℝ) : 𝕜)‖ ≤ 1 := by
    rw [RCLike.norm_ofReal, hκ₀]
    exact LiftPart0.abs_coef_le hγ0 (by linarith) _ _
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : 𝕜, s₁ = ((LiftPart0.sgn γ ⟨n, m, k, j, σ⟩ : ℝ) : 𝕜) := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s₂ : 𝕜, s₂ = ((LiftPart0.sgn γ ⟨n, m', k', j', σ'⟩ : ℝ) : 𝕜) := ⟨_, rfl⟩
  have hns₁ : ‖s₁‖ ≤ 1 / 1000 := by rw [hs₁, LiftPart0.norm_sgn]; linarith
  have hns₂ : ‖s₂‖ ≤ 1 / 1000 := by rw [hs₂, LiftPart0.norm_sgn]; linarith
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = if m = m' then 0 else r := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by rw [hεdef]; split_ifs <;> linarith
  obtain ⟨E9, hE9⟩ : ∃ E9 : 𝕜, E9 = (P.rep n m').f (T (P.rep n m).x) +
      (κ₀ : 𝕜) * (P.rep n m').c * c - (p.f (T p.x) + (κ₀ : 𝕜) * p.c * c) := ⟨_, rfl⟩
  have hεb : ‖(P.rep n m').f (F.u n k)‖ ≤ η + 2 * ε ∧
      ‖(P.rep n m').f (F.e n m j)‖ ≤ η + 3 * ε ∧
      ‖F.v n k' (P.rep n m).x‖ ≤ η + 2 * ε ∧ ‖F.e' n m' j' (P.rep n m).x‖ ≤ η + 3 * ε ∧
      ‖E9‖ ≤ 6 * ε := by
    by_cases hm : m = m'
    · subst m'
      rw [ite_eq_leftPart0 rfl] at hεdef
      subst ε
      refine ⟨by simpa using F.rep_f_u n m k hk, by simpa using (F.code_rep n m j hj).2,
        by simpa using F.v_rep_x n m k' hk', by simpa using (F.code_rep n m j' hj').1, ?_⟩
      rw [hE9]
      rcases hp with rfl | rfl <;> simp
    · rw [ite_eq_rightPart0 hm] at hεdef
      subst ε
      obtain ⟨hx, hf, hc₀⟩ := P.rep_sub_base hact
      obtain ⟨hx', hf', hc₀'⟩ := P.rep_sub_base hact'
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have h1 := F.base_f_u n k hkR n le_rfl
        have h2 := key ((P.rep n m').f - (P.base n).f) (F.u n k) hf'.le hu
        have h3 : (P.rep n m').f (F.u n k) =
            (P.base n).f (F.u n k) + ((P.rep n m').f - (P.base n).f) (F.u n k) := by
          rw [sub_apply]
          ring
        rw [h3]
        exact (norm_add_le _ _).trans (by linarith)
      · have h1 := (F.code_base n m j hj).2
        have h2 := key ((P.rep n m').f - (P.base n).f) (F.e n m j) hf'.le he
        have h3 : (P.rep n m').f (F.e n m j) =
            (P.base n).f (F.e n m j) + ((P.rep n m').f - (P.base n).f) (F.e n m j) := by
          rw [sub_apply]
          ring
        rw [h3]
        exact (norm_add_le _ _).trans (by linarith)
      · have h1 := F.v_base_x n k' hkR' n le_rfl
        have h2 := key (F.v n k') ((P.rep n m).x - (P.base n).x) hv' hx.le
        have h3 : F.v n k' (P.rep n m).x =
            F.v n k' (P.base n).x + F.v n k' ((P.rep n m).x - (P.base n).x) := by
          rw [map_sub]
          ring
        rw [h3]
        exact (norm_add_le _ _).trans (by linarith)
      · have h1 := (F.code_base n m' j' hj').1
        have h2 := key (F.e' n m' j') ((P.rep n m).x - (P.base n).x) he' hx.le
        have h3 : F.e' n m' j' (P.rep n m).x =
            F.e' n m' j' (P.base n).x + F.e' n m' j' ((P.rep n m).x - (P.base n).x) := by
          rw [map_sub]
          ring
        rw [h3]
        exact (norm_add_le _ _).trans (by linarith)
      · rw [hE9]
        rcases hp with rfl | rfl
        · have hff : N.dual ((P.rep n m').f - (P.rep n m).f) ≤ 2 * r := by
            have heq : (P.rep n m').f - (P.rep n m).f =
                ((P.rep n m').f - (P.base n).f) - ((P.rep n m).f - (P.base n).f) := by abel
            rw [heq]
            exact (map_sub_le_add _ _ _).trans (by linarith)
          have hcc : ‖(P.rep n m').c - (P.rep n m).c‖ ≤ 2 * r := by
            have heq : (P.rep n m').c - (P.rep n m).c =
                ((P.rep n m').c - (P.base n).c) - ((P.rep n m).c - (P.base n).c) := by abel
            rw [heq]
            exact (norm_sub_le _ _).trans (by linarith)
          have h1 := key _ (T (P.rep n m).x) hff ((hTy _).trans
            (by linarith [hqb.1] : 2 * N (P.rep n m).x ≤ 2 * 1))
          have heq : (P.rep n m').f (T (P.rep n m).x) + (κ₀ : 𝕜) * (P.rep n m').c * c -
              ((P.rep n m).f (T (P.rep n m).x) + (κ₀ : 𝕜) * (P.rep n m).c * c) =
              ((P.rep n m').f - (P.rep n m).f) (T (P.rep n m).x) +
                (κ₀ : 𝕜) * c * ((P.rep n m').c - (P.rep n m).c) := by
            rw [sub_apply]
            ring
          have h2 : ‖(κ₀ : 𝕜) * c * ((P.rep n m').c - (P.rep n m).c)‖ ≤ 1 * 1 * (2 * r) := by
            rw [norm_mul, norm_mul]
            exact mul_le_mul (mul_le_mul hκabs hc (norm_nonneg _) zero_le_one) hcc
              (norm_nonneg _) (by norm_num)
          rw [heq]
          refine (norm_add_le _ _).trans ?_
          linarith
        · have hxx : N ((P.rep n m).x - (P.rep n m').x) ≤ 2 * r := by
            have heq : (P.rep n m).x - (P.rep n m').x =
                ((P.rep n m).x - (P.base n).x) - ((P.rep n m').x - (P.base n).x) := by abel
            rw [heq]
            exact (map_sub_le_add _ _ _).trans (by linarith)
          have heq : (P.rep n m').f (T (P.rep n m).x) + (κ₀ : 𝕜) * (P.rep n m').c * c -
              ((P.rep n m').f (T (P.rep n m').x) + (κ₀ : 𝕜) * (P.rep n m').c * c) =
              (P.rep n m').f (T ((P.rep n m).x - (P.rep n m').x)) := by
            rw [map_sub, map_sub]
            ring
          rw [heq]
          have h1 := key _ _ hqb'.2.1 ((hTy _).trans
            (by linarith : 2 * N ((P.rep n m).x - (P.rep n m').x) ≤ 2 * (2 * r)))
          linarith
  obtain ⟨Ek, hEk⟩ : ∃ Ek : 𝕜, Ek =
      ((P.rep n m').f + P.β γ n m' • F.v n k' + (s₂ * (P.rep n m').c) • F.e' n m' j')
        (K (F.u n k)) +
      s₁ * ((P.rep n m').f + P.β γ n m' • F.v n k' + (s₂ * (P.rep n m').c) • F.e' n m' j')
        (K (F.e n m j)) +
      P.β γ n m' * ((F.v n k').comp K) (P.rep n m).x +
      s₂ * (P.rep n m').c * ((F.e' n m' j').comp K) (P.rep n m).x := ⟨_, rfl⟩
  have hg' : N.dual ((P.rep n m').f + P.β γ n m' • F.v n k' +
      (s₂ * (P.rep n m').c) • F.e' n m' j') ≤ 3 := by
    have h1 := F.dual_rep_add_β_le hact' hkR' γ
    have h2 := P.norm_β_sub_one_le_of_choice hC hact'
    have h3 : N.dual ((s₂ * (P.rep n m').c) • F.e' n m' j') ≤ 1 / 1000 * 2 * 3 := by
      rw [map_smul_eq_mul, norm_mul]
      exact mul_le_mul (mul_le_mul hns₂ hc' (norm_nonneg _) (by norm_num)) he' (N.dual.nonneg _)
        (by norm_num)
    have h4 := map_add_le_add N.dual ((P.rep n m').f + P.β γ n m' • F.v n k')
      ((s₂ * (P.rep n m').c) • F.e' n m' j')
    have h5 : r ≤ 1 / 1000 := by nlinarith
    linarith
  have hEkb : ‖Ek‖ ≤ 3 * N (K (F.u n k)) + 3 * N (K (F.e n m j)) +
      2 * N.dual ((F.v n k').comp K) + 2 * N.dual ((F.e' n m' j').comp K) := by
    have h1 := key _ (K (F.u n k)) hg' le_rfl
    have h2 : ‖s₁ * ((P.rep n m').f + P.β γ n m' • F.v n k' +
        (s₂ * (P.rep n m').c) • F.e' n m' j') (K (F.e n m j))‖ ≤ 1 * (3 * N (K (F.e n m j))) := by
      rw [norm_mul]
      exact mul_le_mul (by linarith) (key _ _ hg' le_rfl) (norm_nonneg _) zero_le_one
    have h3 : ‖P.β γ n m' * ((F.v n k').comp K) (P.rep n m).x‖ ≤
        2 * (N.dual ((F.v n k').comp K) * 1) := by
      rw [norm_mul]
      exact mul_le_mul hβ' (key _ _ le_rfl hqb.1) (norm_nonneg _) zero_le_two
    have h4 : ‖s₂ * (P.rep n m').c * ((F.e' n m' j').comp K) (P.rep n m).x‖ ≤
        1 * 2 * (N.dual ((F.e' n m' j').comp K) * 1) := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (by linarith) hc' (norm_nonneg _) zero_le_one)
        (key _ _ le_rfl hqb.1) (norm_nonneg _) (by norm_num)
    rw [hEk]
    refine (norm_add_le _ _).trans ((add_le_add norm_add₃_le le_rfl).trans ?_)
    linarith
  obtain ⟨Ep, hEp⟩ : ∃ Ep : 𝕜, Ep =
      ((P.rep n m').f + P.β γ n m' • F.v n k' + (s₂ * (P.rep n m').c) • F.e' n m' j')
        ((P.rep n m).x + F.u n k + s₁ • F.e n m j) -
      (P.rep n m').f (P.rep n m).x - (κ₀ : 𝕜) * (P.rep n m').c := ⟨_, rfl⟩
  have hκdec : (κ₀ : 𝕜) * (P.rep n m').c =
      (if k = k' then ((1 - γ : ℝ) : 𝕜) * (P.rep n m').c else 0) +
        (if m = m' ∧ j = j' then s₁ * s₂ * (P.rep n m').c else 0) := by
    have hss := LiftPart0.sgn_mul_sgn hγ0 ⟨n, m, k, j, σ⟩ ⟨n, m', k', j', σ'⟩
    dsimp only at hss
    rw [hκ₀, hs₁, hs₂, ← RCLike.ofReal_mul, hss]
    simp only [LiftPart0.coef]
    split_ifs <;> push_cast <;> ring
  have hEpdec : Ep = (P.rep n m').f (F.u n k) + s₁ * (P.rep n m').f (F.e n m j) +
      P.β γ n m' * F.v n k' (P.rep n m).x +
      (P.β γ n m' * F.v n k' (F.u n k) -
        (if k = k' then ((1 - γ : ℝ) : 𝕜) * (P.rep n m').c else 0)) +
      s₁ * (P.β γ n m' * F.v n k' (F.e n m j)) +
      s₂ * (P.rep n m').c * F.e' n m' j' (P.rep n m).x +
      s₂ * (P.rep n m').c * F.e' n m' j' (F.u n k) +
      (s₁ * s₂ * (P.rep n m').c * F.e' n m' j' (F.e n m j) -
        (if m = m' ∧ j = j' then s₁ * s₂ * (P.rep n m').c else 0)) := by
    rw [hEp, hκdec]
    simp only [add_apply, smul_apply, map_add, map_smul, smul_eq_mul]
    ring
  have hD2 : ‖s₁ * (P.rep n m').f (F.e n m j)‖ ≤ 1 * (η + 3 * ε) := by
    rw [norm_mul]
    exact mul_le_mul (by linarith) hεb.2.1 (norm_nonneg _) zero_le_one
  have hD3 : ‖P.β γ n m' * F.v n k' (P.rep n m).x‖ ≤ 2 * (η + 2 * ε) := by
    rw [norm_mul]
    exact mul_le_mul hβ' hεb.2.2.1 (norm_nonneg _) zero_le_two
  have hD4 : ‖P.β γ n m' * F.v n k' (F.u n k) -
      (if k = k' then ((1 - γ : ℝ) : 𝕜) * (P.rep n m').c else 0)‖ ≤ 2 * η := by
    by_cases hkk : k = k'
    · subst k'
      rw [ite_eq_leftPart0 rfl, ← P.β_mul_base_c hρ γ hact', ← mul_sub, norm_mul]
      exact mul_le_mul hβ' (F.v_u_diag n k hkR) (norm_nonneg _) zero_le_two
    · rw [ite_eq_rightPart0 hkk, sub_zero, norm_mul]
      exact mul_le_mul hβ' (F.v_u_ne n k hkR n k' hkR' (by simpa using hkk)) (norm_nonneg _)
        zero_le_two
  have hD5 : ‖s₁ * (P.β γ n m' * F.v n k' (F.e n m j))‖ ≤ 1 * (2 * η) := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (by linarith) (mul_le_mul hβ' (F.code_res n m j hj k' hkR').2
      (norm_nonneg _) zero_le_two) (by positivity) zero_le_one
  have hD6 : ‖s₂ * (P.rep n m').c * F.e' n m' j' (P.rep n m).x‖ ≤ 1 * 2 * (η + 3 * ε) := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (by linarith) hc' (norm_nonneg _) zero_le_one) hεb.2.2.2.1
      (norm_nonneg _) (by norm_num)
  have hD7 : ‖s₂ * (P.rep n m').c * F.e' n m' j' (F.u n k)‖ ≤ 1 * 2 * η := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (by linarith) hc' (norm_nonneg _) zero_le_one)
      (F.code_res n m' j' hj' k hkR).1 (norm_nonneg _) (by norm_num)
  have hD8 : ‖s₁ * s₂ * (P.rep n m').c * F.e' n m' j' (F.e n m j) -
      (if m = m' ∧ j = j' then s₁ * s₂ * (P.rep n m').c else 0)‖ ≤ 1 * 1 * 2 * η := by
    by_cases hmj : m = m' ∧ j = j'
    · rw [ite_eq_leftPart0 hmj]
      obtain ⟨rfl, rfl⟩ := hmj
      rw [F.e'_e _ _ _ hj, mul_one, sub_self, norm_zero]
      positivity
    · rw [ite_eq_rightPart0 hmj, sub_zero, norm_mul, norm_mul, norm_mul]
      have hne : (n, m, j) ≠ (n, m', j') := by
        intro h
        simp only [Prod.mk.injEq] at h
        exact hmj ⟨h.2.1, h.2.2⟩
      exact mul_le_mul (mul_le_mul (mul_le_mul (by linarith) (by linarith) (norm_nonneg _)
        zero_le_one) hc' (norm_nonneg _) (by norm_num)) (F.e'_e_ne n m j hj n m' j' hj' hne)
        (norm_nonneg _) (by norm_num)
  have hEpb : ‖Ep‖ ≤ 14 * η + 15 * ε := by
    rw [hEpdec]
    refine (norm_add₈_le _ _ _ _ _ _ _ _).trans ?_
    linarith [hεb.1]
  have hA0 : 0 ≤ ParamPart0.A N δ (P.rep n m) := by
    linarith [(ParamPart0.A_mem hδ.le hqb.1 hqb.2.1).1]
  have hA0' : 0 ≤ ParamPart0.A N δ (P.rep n m') := by
    linarith [(ParamPart0.A_mem hδ.le hqb'.1 hqb'.2.1).1]
  calc _ = ‖((ParamPart0.A N δ (P.rep n m) * ParamPart0.A N δ (P.rep n m') : ℝ) : 𝕜) *
        (c * Ep + Ek + E9)‖ := by
        congr 1
        rw [hEp, hEk, hE9, ParamPart0.W_apply, hzT, hs₁, hs₂]
        simp only [FamiliesPart0.G, FamiliesPart0.Y, hTdef, add_apply, smul_apply,
          ContinuousLinearMap.id_apply, map_add, map_smul, smul_eq_mul,
          ContinuousLinearMap.comp_apply]
        push_cast
        ring
    _ ≤ _ := by
        rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (mul_nonneg hA0 hA0')]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hA0 hA0')
        have h1 : ‖c * Ep‖ ≤ 14 * η + 15 * ε := by
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hEpb
        have h2 : 14 * η ≤ 14 * η / ρ := by
          rw [le_div_iff₀ hρ]
          exact mul_le_of_le_one_right (by positivity) hρ1
        have h3 : 21 * ε ≤ if m = m' then 0 else 21 * r / ρ := by
          rw [hεdef]
          split_ifs
          · simp
          · rw [le_div_iff₀ hρ]
            exact mul_le_of_le_one_right (by positivity) hρ1
        have hKs : 0 ≤ N (K (F.u n k)) + N (K (F.e n m j)) +
            N.dual ((F.v n k').comp K) + N.dual ((F.e' n m' j').comp K) :=
          add_nonneg (add_nonneg (add_nonneg (N.nonneg _) (N.nonneg _)) (N.dual.nonneg _))
            (N.dual.nonneg _)
        have h4 : 3 ≤ 10 / ρ := by
          rw [le_div_iff₀ hρ]
          linarith
        have h5 := mul_le_mul_of_nonneg_right h4 hKs
        have h6 := N.nonneg (K (F.u n k))
        have h7 := N.nonneg (K (F.e n m j))
        have h8 := N.dual.nonneg ((F.v n k').comp K)
        have h9 := N.dual.nonneg ((F.e' n m' j').comp K)
        refine norm_add₃_le.trans ?_
        linarith [hεb.2.2.2.2]
end FamiliesPart0
end NormAttainmentPart0
end
section
noncomputable section
open Filter Topology
namespace NormAttainmentPart0
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
def SepCond (J : X →L[𝕜] H) (b a₀ : ℝ) (c : 𝕜) (K : X →L[𝕜] X) : Prop :=
  ∀ t : 𝕜, ‖t‖ = 1 → ∀ y : X, ‖y‖ ≤ 4 → b ≤ ‖K y‖ →
    a₀ ≤ ‖J ((c • ContinuousLinearMap.id 𝕜 X + K) y - t • y)‖
def LocalTest₁ (N : EquivNormPart0 𝕜 X) (b θ s : ℝ) : Prop :=
  ∀ (c : 𝕜) (K : X →L[𝕜] X), IsCompactOperator K → ‖c‖ ≤ 1 →
    N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ 1 + s →
    ∀ (y : ℕ → X) (g : ℕ → StrongDual 𝕜 X) (y₀ : X) (g₀ : StrongDual 𝕜 X),
      (∀ i, N (y i) ≤ 1) → (∀ i, N.dual (g i) ≤ 1) → WeakTendsto 𝕜 y y₀ →
      WeakStarTendsto g g₀ → N.dual g₀ ≤ 1 - b / 2 →
      (∀ i, 1 - s ≤ ‖g i ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖) → N y₀ ≤ 1 - 4 * θ
def LocalTest₂ (N : EquivNormPart0 𝕜 X) (J : X →L[𝕜] H) (z : StrongDual 𝕜 (X →L[𝕜] X))
    (b a₀ θ s ρ : ℝ) : Prop :=
  ∀ (c : 𝕜) (K : X →L[𝕜] X), IsCompactOperator K → ‖c‖ ≤ 1 - 4 * b → SepCond J b a₀ c K →
    N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ 1 + s →
    ∀ p : ParamPart0 𝕜 X, p.IsParam N → N p.x ≤ 1 - θ →
      1 - s ≤ ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ → p.IsGood N ρ
theorem LocalTest₁.mono {N : EquivNormPart0 𝕜 X} {b θ s s' : ℝ} (h : LocalTest₁ N b θ s)
    (hs : s' ≤ s) : LocalTest₁ N b θ s' :=
  fun c K hK hc hT y g y₀ g₀ hy hg hyy hgg hg₀ hl =>
    h c K hK hc (hT.trans (by linarith)) y g y₀ g₀ hy hg hyy hgg hg₀
      fun i => le_trans (by linarith) (hl i)
theorem exists_localTest₁ (N : EquivNormPart0 𝕜 X) (hN₁ : IsUKK N (WeakTendsto 𝕜)) {b : ℝ}
    (hb : 0 < b) : ∃ θ > 0, θ ≤ 1 / 4 ∧ ∀ s, 0 ≤ s → s ≤ b / 12 → LocalTest₁ N b θ s := by
  obtain ⟨ρ, hρ, hU⟩ := hN₁ (b / 4) (by positivity)
  refine ⟨min ρ 1 / 4, by positivity, by have := min_le_right ρ 1; linarith, ?_⟩
  intro s hs0 hsb c K _ _ hT y g y₀ g₀ hy hg hyy hgg hg₀ hl
  set T := c • ContinuousLinearMap.id 𝕜 X + K with hTdef
  have hy₀ : N y₀ ≤ 1 := N.le_of_weakTendsto hyy (Eventually.of_forall hy)
  have hgT : ‖g₀ (T y₀)‖ ≤ (1 - b / 2) * (1 + s) :=
    calc ‖g₀ (T y₀)‖ ≤ N.dual g₀ * N (T y₀) := N.norm_apply_le_dual_mul _ _
      _ ≤ (1 - b / 2) * ((1 + s) * 1) :=
          mul_le_mul hg₀ ((N.le_opNorm _ _).trans (mul_le_mul hT hy₀ (N.nonneg _)
            (by linarith))) (N.nonneg _) ((N.dual.nonneg _).trans hg₀)
      _ = _ := by ring
  have hev : ∀ᶠ i in atTop, ‖g i (T y₀)‖ < ‖g₀ (T y₀)‖ + b / 24 :=
    (hgg (T y₀)).norm.eventually (gt_mem_nhds (by linarith))
  have hsep : ∀ᶠ i in atTop, b / 4 ≤ N (y i - y₀) := hev.mono fun i hi => by
    have h1 : ‖g i (T (y i))‖ ≤ ‖g i (T y₀)‖ + (1 + s) * N (y i - y₀) := by
      have : g i (T (y i)) = g i (T y₀) + g i (T (y i - y₀)) := by
        rw [map_sub, map_sub]
        ring
      rw [this]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      calc ‖g i (T (y i - y₀))‖ ≤ N.dual (g i) * N (T (y i - y₀)) :=
            N.norm_apply_le_dual_mul _ _
        _ ≤ 1 * ((1 + s) * N (y i - y₀)) :=
            mul_le_mul (hg i) ((N.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hT (N.nonneg _))) (N.nonneg _) zero_le_one
        _ = _ := one_mul _
    have h2 := hl i
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon (show 0 < 1 + s by linarith), mul_nonneg hb.le hs0]
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hsep
  have h := hU (fun i => y (i + i₀)) y₀ (hyy.shift i₀) (fun i => hy _)
    (fun i => hi₀ _ (Nat.le_add_left _ _))
  have : min ρ 1 ≤ ρ := min_le_left _ _
  linarith
theorem localTest₂_c {N : EquivNormPart0 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {θ s : ℝ} (hs₀ : 0 ≤ s)
    (hs : s ≤ θ / 4) {c : 𝕜} {K : X →L[𝕜] X} (hK : IsCompactOperator K) (hc : ‖c‖ ≤ 1)
    (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ 1 + s) {p : ParamPart0 𝕜 X}
    (hp : p.IsParam N) (hpx : N p.x ≤ 1 - θ)
    (hW : 1 - s ≤ ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖) : θ / 2 ≤ ‖p.c‖ := by
  obtain ⟨-, hpf1, -⟩ := hp.bounds
  have hθ : 0 ≤ 1 - θ := (N.nonneg _).trans hpx
  have hzT : z (c • ContinuousLinearMap.id 𝕜 X + K) = c := by
    rw [map_add, map_smul, hz1, hzK K hK, smul_eq_mul, mul_one, add_zero]
  have h1 : ‖p.f ((c • ContinuousLinearMap.id 𝕜 X + K) p.x)‖ ≤ (1 + s) * (1 - θ) :=
    calc _ ≤ N.dual p.f * N ((c • ContinuousLinearMap.id 𝕜 X + K) p.x) :=
          N.norm_apply_le_dual_mul _ _
      _ ≤ 1 * ((1 + s) * (1 - θ)) :=
          mul_le_mul hpf1 ((N.le_opNorm _ _).trans (mul_le_mul hT hpx (N.nonneg _)
            (by linarith))) (N.nonneg _) zero_le_one
      _ = _ := one_mul _
  have h2 : ‖p.c * c‖ ≤ ‖p.c‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hc
  have h3 : ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ ≤ (1 + s) * (1 - θ) + ‖p.c‖ := by
    rw [ParamPart0.W_apply, hzT]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  nlinarith [mul_nonneg hs₀ (show 0 ≤ θ by linarith)]
theorem localTest₂_f {N : EquivNormPart0 𝕜 X} (hN₂ : IsUKK N.dual WeakStarTendsto) {θ : ℝ}
    (hθ : 0 < θ) :
    ∃ ρ₂ > 0, ∀ p : ParamPart0 𝕜 X, p.IsParam N → θ / 2 ≤ ‖p.c‖ → N.dual p.f ≤ 1 - ρ₂ := by
  obtain ⟨ρ₂, hρ₂, hU⟩ := hN₂ (θ / 4) (by positivity)
  refine ⟨ρ₂, hρ₂, fun p hp hc => ?_⟩
  obtain ⟨y, g, hy, hg, hyx, hgf, ha⟩ := hp
  have hlim : Tendsto (fun i => (g i - p.f) (y i)) atTop (𝓝 p.c) := by
    have := ha.sub (hyx p.f)
    simpa [ParamPart0.c, sub_apply] using this
  have hev : ∀ᶠ i in atTop, θ / 4 ≤ N.dual (g i - p.f) := by
    have h1 := hlim.norm.eventually (lt_mem_nhds (show θ / 4 < ‖p.c‖ by linarith))
    refine h1.mono fun i hi => ?_
    have h2 := N.norm_apply_le_dual_mul (g i - p.f) (y i)
    have h3 : N.dual (g i - p.f) * N (y i) ≤ N.dual (g i - p.f) :=
      mul_le_of_le_one_right (N.dual.nonneg _) (hy i)
    linarith
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hev
  exact hU (fun i => g (i + i₀)) p.f (hgf.shift i₀) (fun i => hg _)
    (fun i => hi₀ _ (Nat.le_add_left _ _))
theorem exists_norm_one_norm_mul_add_eq (α β : 𝕜) :
    ∃ t : 𝕜, ‖t‖ = 1 ∧ ‖t * α + β‖ = ‖α‖ + ‖β‖ := by
  rcases eq_or_ne α 0 with rfl | hα
  · exact ⟨1, norm_one, by simp⟩
  rcases eq_or_ne β 0 with rfl | hβ
  · exact ⟨1, norm_one, by simp⟩
  have ha : 0 < ‖α‖ := norm_pos_iff.2 hα
  have hb : 0 < ‖β‖ := norm_pos_iff.2 hβ
  have ha' : ((‖α‖ : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : ((‖β‖ : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hb.ne'
  refine ⟨β * (‖α‖ : 𝕜) / (α * (‖β‖ : 𝕜)), ?_, ?_⟩
  · rw [norm_div, norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_norm,
      abs_norm, mul_comm ‖β‖, div_self (by positivity)]
  · have h : β * (‖α‖ : 𝕜) / (α * (‖β‖ : 𝕜)) * α + β = ((1 + ‖α‖ / ‖β‖ : ℝ) : 𝕜) * β := by
      push_cast
      field_simp
      ring
    rw [h, norm_mul, RCLike.norm_ofReal, abs_of_pos (by positivity)]
    field_simp
    ring
theorem localTest₂_a {N : EquivNormPart0 𝕜 X} {J : X →L[𝕜] H} (hN₃ : N.IsRotund J)
    (hN₀ : dist N (EquivNormPart0.ref 𝕜 X) < Real.log 2) {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {b a₀ : ℝ} (hb : 0 < b)
    (ha₀ : 0 < a₀) :
    ∃ ρ₃ > 0, ∀ s, 0 ≤ s → s ≤ b → s ≤ ρ₃ / 8 → s ≤ 1 →
      ∀ (c : 𝕜) (K : X →L[𝕜] X), IsCompactOperator K → ‖c‖ ≤ 1 - 4 * b →
        SepCond J b a₀ c K → N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ 1 + s →
        ∀ p : ParamPart0 𝕜 X, p.IsParam N →
          1 - s ≤ ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ → ‖p.a‖ ≤ 1 - ρ₃ / 2 := by
  obtain ⟨ρ₃, hρ₃, hR⟩ := hN₃ (a₀ / 2) (by positivity)
  refine ⟨ρ₃, hρ₃, fun s hs0 hsb hsρ hs1 c K hK hc hsep hT p hp hW => ?_⟩
  obtain ⟨y, g, hy, hg, hyx, hgf, ha⟩ := hp
  set T := c • ContinuousLinearMap.id 𝕜 X + K with hTdef
  have hlimT : Tendsto (fun i => g i (T (y i))) atTop (𝓝 (p.W z T)) := by
    rw [hTdef, ParamPart0.W_apply_smul_add hz1 (hzK K hK)]
    refine ((ha.const_mul c).add (ParamPart0.tendsto_apply_compact hg hgf hK hyx)).congr fun i => ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
      smul_eq_mul]
  have href := fun x => EquivNormPart0.le_two_mul_of_dist_ref_lt_log_two hN₀ x
  have key : ∀ ε, 0 < ε → ε ≤ b / 2 → ‖p.a‖ ≤ 1 - ρ₃ + 3 * s + 2 * ε := by
    intro ε hε hεb
    have h1 := ha.norm.eventually (lt_mem_nhds (show ‖p.a‖ - ε < ‖p.a‖ by linarith))
    have h2 := hlimT.norm.eventually (lt_mem_nhds (show 1 - s - ε < ‖p.W z T‖ by linarith))
    obtain ⟨i, hi1, hi2⟩ := (h1.and h2).exists
    obtain ⟨t, ht1, ht⟩ := exists_norm_one_norm_mul_add_eq (g i (y i)) (g i (T (y i)))
    have hs' : 0 < 1 + s := by linarith
    have hTy : N (T (y i)) ≤ 1 + s := (N.le_opNorm _ _).trans
      ((mul_le_mul hT (hy i) (N.nonneg _) hs'.le).trans (le_of_eq (mul_one _)))
    have hβ : ‖g i (T (y i))‖ ≤ N (T (y i)) :=
      (N.norm_apply_le_dual_mul _ _).trans (mul_le_of_le_one_left (N.nonneg _) (hg i))
    have hy4 : ‖y i‖ ≤ 4 := by linarith [(href (y i)).2, hy i]
    have hKy : b ≤ ‖K (y i)‖ := by
      have hsplit : T (y i) = K (y i) + c • y i := by
        simp only [hTdef, add_apply, smul_apply, ContinuousLinearMap.id_apply]
        exact add_comm _ _
      have h3 : N (T (y i)) ≤ N (K (y i)) + ‖c‖ * N (y i) := by
        rw [hsplit, ← map_smul_eq_mul N c (y i)]
        exact map_add_le_add N _ _
      have h4 : ‖c‖ * N (y i) ≤ 1 - 4 * b :=
        (mul_le_of_le_one_right (norm_nonneg _) (hy i)).trans hc
      linarith [(href (K (y i))).1]
    have hJ := hsep t ht1 (y i) hy4 hKy
    set r : ℝ := (1 + s)⁻¹ with hrdef
    have hr0 : 0 < r := inv_pos.2 hs'
    have hr2 : 1 / 2 ≤ r := by
      rw [hrdef, one_div]
      exact inv_anti₀ hs' (by linarith)
    have hv : N ((r : 𝕜) • T (y i)) ≤ 1 := by
      rw [N.apply_ofReal_smul hr0.le, hrdef, inv_mul_le_iff₀ hs', mul_one]
      exact hTy
    have hw : N ((r : 𝕜) • (t • y i)) ≤ 1 := by
      rw [N.apply_ofReal_smul hr0.le, map_smul_eq_mul, ht1, one_mul, hrdef, inv_mul_le_iff₀ hs',
        mul_one]
      linarith [hy i]
    have hvw : a₀ / 2 ≤ ‖J ((r : 𝕜) • T (y i) - (r : 𝕜) • (t • y i))‖ := by
      rw [← smul_sub, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hr0]
      nlinarith [mul_le_mul_of_nonneg_left hJ hr0.le, mul_le_mul_of_nonneg_right hr2 ha₀.le]
    have hrot := hR _ _ hv hw hvw
    have hlow : r * (‖g i (y i)‖ + ‖g i (T (y i))‖) ≤
        N ((r : 𝕜) • T (y i) + (r : 𝕜) • (t • y i)) := by
      have hg' : g i ((r : 𝕜) • T (y i) + (r : 𝕜) • (t • y i)) =
          (r : 𝕜) * (t * g i (y i) + g i (T (y i))) := by
        simp only [map_add, map_smul, smul_eq_mul]
        ring
      calc r * (‖g i (y i)‖ + ‖g i (T (y i))‖) =
            ‖g i ((r : 𝕜) • T (y i) + (r : 𝕜) • (t • y i))‖ := by
            rw [hg', norm_mul, RCLike.norm_ofReal, abs_of_pos hr0, ht]
        _ ≤ N.dual (g i) * N ((r : 𝕜) • T (y i) + (r : 𝕜) • (t • y i)) :=
            N.norm_apply_le_dual_mul _ _
        _ ≤ 1 * N ((r : 𝕜) • T (y i) + (r : 𝕜) • (t • y i)) :=
            mul_le_mul_of_nonneg_right (hg i) (N.nonneg _)
        _ = _ := one_mul _
    have hfin : ‖g i (y i)‖ + ‖g i (T (y i))‖ ≤ (1 + s) * (2 - ρ₃) := by
      have := hlow.trans hrot
      rwa [hrdef, inv_mul_le_iff₀ hs'] at this
    nlinarith [mul_nonneg hs0 hρ₃.le]
  have hmain : ‖p.a‖ ≤ 1 - ρ₃ + 3 * s := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := key (min (ε / 2) (b / 2)) (lt_min (by linarith) (by linarith)) (min_le_right _ _)
    have : min (ε / 2) (b / 2) ≤ ε / 2 := min_le_left _ _
    linarith
  linarith
theorem exists_localTest₂ {N : EquivNormPart0 𝕜 X} {J : X →L[𝕜] H}
    (hN₂ : IsUKK N.dual WeakStarTendsto) (hN₃ : N.IsRotund J)
    (hN₀ : dist N (EquivNormPart0.ref 𝕜 X) < Real.log 2) {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {b a₀ θ : ℝ} (hb : 0 < b)
    (ha₀ : 0 < a₀) (hθ : 0 < θ) :
    ∃ s > 0, s ≤ b / 12 ∧ s ≤ θ / 4 ∧ ∃ ρ > 0, ρ ≤ θ / 2 ∧ LocalTest₂ N J z b a₀ θ s ρ := by
  obtain ⟨ρ₂, hρ₂, hf⟩ := localTest₂_f (N := N) hN₂ hθ
  obtain ⟨ρ₃, hρ₃, ha⟩ := localTest₂_a hN₃ hN₀ hz1 hzK hb ha₀
  set s := min (min (b / 12) (θ / 4)) (min (ρ₃ / 8) 1) with hsdef
  have hs₁ : s ≤ b / 12 := (min_le_left _ _).trans (min_le_left _ _)
  have hs₂ : s ≤ θ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hs₃ : s ≤ ρ₃ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hs₄ : s ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hs₀ : 0 < s := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity)
    one_pos)
  set ρ := min (min (θ / 2) ρ₂) (ρ₃ / 2) with hρdef
  have hρ₁ : ρ ≤ θ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ₂' : ρ ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hρ₃' : ρ ≤ ρ₃ / 2 := min_le_right _ _
  have hρ₀ : 0 < ρ := lt_min (lt_min (by positivity) hρ₂) (by positivity)
  refine ⟨s, hs₀, hs₁, hs₂, ρ, hρ₀, hρ₁, fun c K hK hc hsep hT p hp hpx hW => ?_⟩
  have hc1 : ‖c‖ ≤ 1 := hc.trans (by linarith)
  have hcp : θ / 2 ≤ ‖p.c‖ := localTest₂_c hz1 hzK hs₀.le hs₂ hK hc1 hT hp hpx hW
  have hfp := hf p hp hcp
  have hap := ha s hs₀.le (by linarith) hs₃ hs₄ c K hK hc hsep hT p hp hW
  refine ⟨hp, by linarith, by linarith, by linarith, by linarith⟩
end NormAttainmentPart0
end
section
noncomputable section
open Filter Topology
namespace NormAttainmentPart0
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
def Drop (N : EquivNormPart0 𝕜 X) (r κ : ℝ) : Prop :=
  ∀ (p : ℕ → ParamPart0 𝕜 X) (q : ParamPart0 𝕜 X), (∀ i, N (p i).x ≤ 1) → (∀ i, N.dual (p i).f ≤ 1) →
    ParamPart0.Conv p q → (∀ i, r / 4 ≤ ParamPart0.D N (p i) q) →
    ∀ ε > 0, ∀ᶠ i in atTop, ParamPart0.H N (p i) ≤ ParamPart0.H N q - κ + ε
theorem Drop.mono {N : EquivNormPart0 𝕜 X} {r κ κ' : ℝ} (h : Drop N r κ) (hκ : κ' ≤ κ) :
    Drop N r κ' := fun p q hx hf hpq hD ε hε =>
  (h p q hx hf hpq hD ε hε).mono fun _ hi => by linarith
theorem le_sub_of_ukk_drop {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (ν : EquivNormPart0 𝕜 E) {conv : (ℕ → E) → E → Prop}
    (hsmul : ∀ {u : ℕ → E} {x : E} (c : 𝕜), conv u x → conv (fun n => c • u n) (c • x))
    (hshift : ∀ {u : ℕ → E} {x : E} (k : ℕ), conv u x → conv (fun n => u (n + k)) x)
    (hlsc : ∀ {u : ℕ → E} {x : E} {C : ℝ}, conv u x → (∀ᶠ n in atTop, ν (u n) ≤ C) → ν x ≤ C)
    {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (hU : ∀ (u : ℕ → E) (u₀ : E), conv u u₀ → (∀ n, ν (u n) ≤ 1) →
      (∀ n, σ / 2 ≤ ν (u n - u₀)) → ν u₀ ≤ 1 - ρ)
    {u : ℕ → E} {u₀ : E} {L : ℝ} (hu : conv u u₀)
    (hL : Tendsto (fun n => ν (u n)) atTop (𝓝 L)) (hL1 : L ≤ 1)
    (hsep : ∀ n, σ ≤ ν (u n - u₀)) : ν u₀ ≤ L - σ / 2 * ρ := by
  have hle : ν u₀ ≤ L := by
    refine le_of_forall_pos_le_add fun η hη => hlsc hu ?_
    exact (hL.eventually (gt_mem_nhds (by linarith : L < L + η))).mono fun n hn => hn.le
  have hLσ : σ / 2 ≤ L := by
    have h1 : ∀ n, σ ≤ ν (u n) + ν u₀ := fun n => (hsep n).trans (map_sub_le_add ν _ _)
    have h2 : σ ≤ L + ν u₀ := ge_of_tendsto (hL.add_const (ν u₀)) (Eventually.of_forall h1)
    linarith
  have key : ∀ η, 0 < η → η ≤ 1 → ν u₀ ≤ (L + η) * (1 - ρ) := by
    intro η hη hη1
    have hLη : 0 < L + η := by linarith
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hL.eventually (gt_mem_nhds (by linarith : L < L + η)))
    set c : ℝ := (L + η)⁻¹ with hcdef
    have hc0 : 0 < c := inv_pos.2 hLη
    have h := hU (fun n => (c : 𝕜) • u (n + k)) ((c : 𝕜) • u₀) (hsmul _ (hshift k hu))
      (fun n => by
        rw [ν.apply_ofReal_smul hc0.le, hcdef, inv_mul_le_iff₀ hLη, mul_one]
        exact (hk (n + k) (Nat.le_add_left _ _)).le)
      (fun n => by
        rw [← smul_sub, ν.apply_ofReal_smul hc0.le, hcdef, le_inv_mul_iff₀ hLη]
        nlinarith [hsep (n + k), mul_le_mul_of_nonneg_right (show L + η ≤ 2 by linarith) hσ.le])
    rwa [ν.apply_ofReal_smul hc0.le, hcdef, inv_mul_le_iff₀ hLη] at h
  have hlim : ν u₀ ≤ L * (1 - ρ) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := key (min ε 1) (lt_min hε one_pos) (min_le_right _ _)
    have h1 : min ε 1 ≤ ε := min_le_left _ _
    nlinarith [mul_nonneg (le_of_lt (lt_min hε one_pos)) hρ.le]
  nlinarith [mul_nonneg (sub_nonneg.2 hLσ) hρ.le]
theorem exists_drop (N : EquivNormPart0 𝕜 X) (hN₁ : IsUKK N (WeakTendsto 𝕜))
    (hN₂ : IsUKK N.dual WeakStarTendsto) {r : ℝ} (hr : 0 < r) : ∃ κ > 0, Drop N r κ := by
  obtain ⟨ρ₁, hρ₁, hU₁⟩ := hN₁ (r / 12 / 2) (by positivity)
  obtain ⟨ρ₂, hρ₂, hU₂⟩ := hN₂ (r / 12 / 2) (by positivity)
  have hmin₁ : min ρ₁ ρ₂ ≤ ρ₁ := min_le_left _ _
  have hmin₂ : min ρ₁ ρ₂ ≤ ρ₂ := min_le_right _ _
  refine ⟨r / 480 * min ρ₁ ρ₂, by positivity, ?_⟩
  intro p q hx hf hpq hD ε hε
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop hcon
  obtain ⟨hqx, hqf, hqa⟩ := hpq
  have hev : ∀ᶠ i in atTop, r / 12 ≤ N ((p (φ i)).x - q.x) ∨
      r / 12 ≤ N.dual ((p (φ i)).f - q.f) := by
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 (hqa.comp hφ.tendsto_atTop)).eventually
      (gt_mem_nhds (show (0 : ℝ) < r / 12 by positivity))
    refine h1.mono fun i hi => ?_
    by_contra hcon'
    push Not at hcon'
    have h2 := hD (φ i)
    simp only [ParamPart0.D] at h2
    simp only [Function.comp] at hi
    linarith [hcon'.1, hcon'.2]
  have hH : ∀ i, N (p (φ i)).x + N.dual (p (φ i)).f <
      N q.x + N.dual q.f + 20 * (r / 480 * min ρ₁ ρ₂) - 20 * ε := fun i => by
    have h := hφP i
    simp only [ParamPart0.H, not_le] at h
    linarith
  rcases frequently_or_distrib.1 hev.frequently with hA | hB
  ·
    obtain ⟨ψ, hψ, hψP⟩ := extraction_of_frequently_atTop hA
    have hmem : ∀ i, N (p (φ (ψ i))).x ∈ Set.Icc (0 : ℝ) 1 := fun i =>
      ⟨N.nonneg _, hx _⟩
    obtain ⟨L, -, χ, hχ, hL⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc 0 1) hmem
    have hL1 : L ≤ 1 := le_of_tendsto' hL fun i => hx _
    have hux : WeakTendsto 𝕜 (fun i => (p (φ (ψ (χ i)))).x) q.x :=
      ((hqx.comp_strictMono hφ).comp_strictMono hψ).comp_strictMono hχ
    have hdrop := le_sub_of_ukk_drop N (conv := WeakTendsto 𝕜) (fun c h => h.const_smul c)
      (fun k h => h.shift k) (fun h hC => N.le_of_weakTendsto h hC) (by positivity) hρ₁ hU₁
      hux hL hL1 (fun i => hψP (χ i))
    have hfx : WeakStarTendsto (fun i => (p (φ (ψ (χ i)))).f) q.f :=
      ((hqf.comp_strictMono hφ).comp_strictMono hψ).comp_strictMono hχ
    have hev2 : ∀ᶠ i in atTop, N.dual (p (φ (ψ (χ i)))).f ≤
        N q.x + N.dual q.f + 20 * (r / 480 * min ρ₁ ρ₂) - 10 * ε - L := by
      refine (hL.eventually (lt_mem_nhds (show L - 10 * ε < L by linarith))).mono fun i hi => ?_
      have := hH (ψ (χ i))
      simp only [Function.comp] at hi
      linarith
    have := N.dual_le_of_weakStarTendsto hfx hev2
    nlinarith
  ·
    obtain ⟨ψ, hψ, hψP⟩ := extraction_of_frequently_atTop hB
    have hmem : ∀ i, N.dual (p (φ (ψ i))).f ∈ Set.Icc (0 : ℝ) 1 := fun i =>
      ⟨N.dual.nonneg _, hf _⟩
    obtain ⟨L, -, χ, hχ, hL⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc 0 1) hmem
    have hL1 : L ≤ 1 := le_of_tendsto' hL fun i => hf _
    have huf : WeakStarTendsto (fun i => (p (φ (ψ (χ i)))).f) q.f :=
      ((hqf.comp_strictMono hφ).comp_strictMono hψ).comp_strictMono hχ
    have hdrop := le_sub_of_ukk_drop N.dual (conv := WeakStarTendsto)
      (fun c h => h.const_smul c) (fun k h => h.shift k)
      (fun h hC => N.dual_le_of_weakStarTendsto h hC) (by positivity) hρ₂ hU₂ huf hL hL1
      (fun i => hψP (χ i))
    have hxx : WeakTendsto 𝕜 (fun i => (p (φ (ψ (χ i)))).x) q.x :=
      ((hqx.comp_strictMono hφ).comp_strictMono hψ).comp_strictMono hχ
    have hev2 : ∀ᶠ i in atTop, N (p (φ (ψ (χ i)))).x ≤
        N q.x + N.dual q.f + 20 * (r / 480 * min ρ₁ ρ₂) - 10 * ε - L := by
      refine (hL.eventually (lt_mem_nhds (show L - 10 * ε < L by linarith))).mono fun i hi => ?_
      have := hH (ψ (χ i))
      simp only [Function.comp] at hi
      linarith
    have := N.le_of_weakTendsto hxx hev2
    nlinarith
end NormAttainmentPart0
end
section
noncomputable section
namespace NormAttainmentPart0
namespace ExclusionPart0
variable {θ s ρ δ γ r κ d η ξ : ℝ}
theorem exp_neg_ge (ξ : ℝ) : 1 - 2 * ξ ≤ Real.exp (-(2 * ξ)) := by
  linarith [Real.add_one_le_exp (-(2 * ξ))]
section Basic
variable (hC : Choice θ s ρ δ γ r κ d η ξ)
include hC
theorem ρ_le_eighth : ρ ≤ 1 / 8 := by linarith [hC.ρ_le, hC.θ_le]
theorem s_le_sixteenth : s ≤ 1 / 16 := by linarith [hC.s_le, hC.θ_le]
theorem δ_le_ρ : δ ≤ ρ / 1000 := by
  have h1 : θ * s ≤ 1 := by nlinarith [hC.θ_pos, hC.s_pos, hC.θ_le, hC.s_le]
  have h2 : ρ * θ * s ≤ ρ := by nlinarith [hC.ρ_pos]
  linarith [hC.δ_le]
theorem δ_le_s : δ ≤ s / 1000 := by
  have hρ := ρ_le_eighth hC
  have h1 : ρ * θ ≤ 1 := by nlinarith [hC.θ_pos, hC.ρ_pos, hC.θ_le]
  have h2 : ρ * θ * s ≤ s := by nlinarith [hC.s_pos]
  linarith [hC.δ_le]
theorem δ_le_θ : δ ≤ θ / 1000 := by
  have hρ := ρ_le_eighth hC
  have hs := s_le_sixteenth hC
  have h1 : ρ * s ≤ 1 := by nlinarith [hC.s_pos, hC.ρ_pos]
  have h2 : ρ * θ * s ≤ θ := by nlinarith [hC.θ_pos]
  linarith [hC.δ_le]
theorem δ_le : δ ≤ 1 / 1000 := by
  have := δ_le_ρ hC
  have := ρ_le_eighth hC
  linarith
theorem sqrt_γ_le : Real.sqrt γ ≤ δ / 1000 := by
  have := hC.sqrt_γ_le
  have := ρ_le_eighth hC
  nlinarith [hC.δ_pos, hC.ρ_pos]
theorem sqrt_γ_div_le : Real.sqrt γ / ρ ≤ δ / 1000 := by
  rw [div_le_iff₀ hC.ρ_pos]
  linarith [hC.sqrt_γ_le]
theorem γ_le_sqrt : γ ≤ Real.sqrt γ := by
  have h1 := Real.sq_sqrt hC.γ_pos.le
  have h2 : Real.sqrt γ ≤ 1 := by linarith [sqrt_γ_le hC, δ_le hC]
  nlinarith [Real.sqrt_nonneg γ]
theorem γ_le : γ ≤ δ / 1000 := (γ_le_sqrt hC).trans (sqrt_γ_le hC)
theorem r_div_le : r / ρ ≤ γ * ρ / 1000 := by
  rw [div_le_iff₀ hC.ρ_pos]
  have := hC.r_le
  nlinarith
theorem r_le : r ≤ δ / 10 ^ 6 := by
  have h1 := hC.r_le
  have h2 := γ_le hC
  have h3 := ρ_le_eighth hC
  have h5 : ρ ^ 2 ≤ 1 := by nlinarith [hC.ρ_pos]
  have h4 : γ * ρ ^ 2 ≤ γ := mul_le_of_le_one_right hC.γ_pos.le h5
  linarith
theorem bound_le : δ * κ * γ * ρ ^ 2 / 10000 ≤ δ / 10 ^ 6 := by
  have h1 := hC.κ_le
  have h2 : γ ≤ 1 := by linarith [γ_le hC, δ_le hC]
  have h3 := ρ_le_eighth hC
  have h4 : γ * ρ ^ 2 ≤ 1 := by nlinarith [hC.γ_pos, hC.ρ_pos]
  have h5 : κ * (γ * ρ ^ 2) ≤ 1 / 100 := by nlinarith [hC.κ_pos, hC.γ_pos, hC.ρ_pos]
  have h6 : δ * (κ * (γ * ρ ^ 2)) ≤ δ / 100 := by nlinarith [hC.δ_pos]
  have : δ * κ * γ * ρ ^ 2 = δ * (κ * (γ * ρ ^ 2)) := by ring
  rw [this]
  linarith
theorem ξ_le : ξ ≤ δ / 10 ^ 6 := hC.ξ_le.trans (bound_le hC)
theorem η_le : η ≤ δ / 10 ^ 6 := hC.η_le.trans (bound_le hC)
theorem d_le : d ≤ δ / 10 ^ 6 := hC.d_le.trans (bound_le hC)
theorem η_div_le : η / ρ ≤ δ * κ * γ * ρ / 10000 := by
  rw [div_le_iff₀ hC.ρ_pos]
  have := hC.η_le
  nlinarith
theorem η_div_le' : η / ρ ≤ δ / 10 ^ 6 := by
  refine (η_div_le hC).trans ?_
  have h1 := hC.κ_le
  have h2 : γ ≤ 1 := by linarith [γ_le hC, δ_le hC]
  have h3 := ρ_le_eighth hC
  have h4 : γ * ρ ≤ 1 := by nlinarith [hC.γ_pos, hC.ρ_pos]
  have h5 : κ * (γ * ρ) ≤ 1 / 100 := by nlinarith [hC.κ_pos, hC.γ_pos, hC.ρ_pos]
  have h6 : δ * (κ * (γ * ρ)) ≤ δ / 100 := by nlinarith [hC.δ_pos]
  have : δ * κ * γ * ρ = δ * (κ * (γ * ρ)) := by ring
  rw [this]
  linarith
theorem exp_le : Real.exp (2 * ξ) ≤ 1 + 4 * ξ := by
  have hξ := hC.ξ_pos
  have hξ' : ξ ≤ 1 / 8 := by linarith [ξ_le hC, δ_le hC]
  have h1 := exp_neg_ge ξ
  have h2 : Real.exp (2 * ξ) * Real.exp (-(2 * ξ)) = 1 := by
    rw [← Real.exp_add]
    simp
  have h3 : 0 < Real.exp (2 * ξ) := Real.exp_pos _
  have h4 : Real.exp (2 * ξ) * (1 - 2 * ξ) ≤ 1 := by nlinarith
  nlinarith
theorem one_le_exp : 1 ≤ Real.exp (2 * ξ) := by
  have := Real.add_one_le_exp (2 * ξ)
  linarith [hC.ξ_pos]
theorem exp_neg_le_one : Real.exp (-(2 * ξ)) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  linarith [hC.ξ_pos]
theorem C_sq_le : (1 + 11 / 10 * δ) ^ 2 ≤ 1 + 3 * δ := by
  have := δ_le hC
  nlinarith [hC.δ_pos]
theorem τ_le : (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) ≤ 1 + 4 * δ := by
  have h1 := C_sq_le hC
  have h2 := exp_le hC
  have h3 := ξ_le hC
  have h4 := δ_le hC
  have h5 := hC.δ_pos
  have h6 : (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) ≤ (1 + 3 * δ) * (1 + 4 * ξ) :=
    mul_le_mul h1 h2 (Real.exp_pos _).le (by linarith)
  nlinarith [hC.ξ_pos]
theorem one_le_τ : 1 ≤ (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) := by
  have h1 : 1 ≤ (1 + 11 / 10 * δ) ^ 2 := by nlinarith [hC.δ_pos]
  have h2 := one_le_exp hC
  nlinarith
theorem C_mul_τ_le :
    (1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) ≤ 1 + 6 * δ := by
  have h1 := τ_le hC
  have h4 := δ_le hC
  have h5 := hC.δ_pos
  have h6 : (1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) ≤
      (1 + 11 / 10 * δ) * (1 + 4 * δ) := mul_le_mul_of_nonneg_left h1 (by linarith)
  nlinarith
end Basic
section Old
variable (hC : Choice θ s ρ δ γ r κ d η ξ)
include hC
theorem τ_le_one_add : (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) ≤ 1 + s := by
  linarith [τ_le hC, δ_le_s hC, hC.s_pos]
theorem selection_lt : (1 + 11 / 10 * δ) ^ 2 * Real.exp ξ * (1 - s) < Real.exp (-ξ) := by
  have h1 := C_sq_le hC
  have h2 := exp_neg_ge ξ
  have h3 := δ_le_s hC
  have h4 := ξ_le hC
  have hs := s_le_sixteenth hC
  have h5 : (1 + 11 / 10 * δ) ^ 2 * (1 - s) < Real.exp (-(2 * ξ)) := by
    have : (1 + 11 / 10 * δ) ^ 2 * (1 - s) ≤ (1 + 3 * δ) * (1 - s) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    nlinarith [hC.s_pos, hC.δ_pos, hC.ξ_pos]
  calc (1 + 11 / 10 * δ) ^ 2 * Real.exp ξ * (1 - s)
      = (1 + 11 / 10 * δ) ^ 2 * (1 - s) * Real.exp ξ := by ring
    _ < Real.exp (-(2 * ξ)) * Real.exp ξ := mul_lt_mul_of_pos_right h5 (Real.exp_pos ξ)
    _ = Real.exp (-ξ) := by rw [← Real.exp_add]; ring_nf
theorem selection_le : (1 + 11 / 10 * δ) * (1 - 4 * θ) ≤ 1 - 3 * θ := by
  have := δ_le_θ hC
  nlinarith [hC.δ_pos, hC.θ_le, hC.θ_pos]
theorem old_le : 1 - s ≤ (1 + 11 / 10 * δ)⁻¹ * Real.exp (-(2 * ξ)) := by
  rw [le_inv_mul_iff₀ (by linarith [hC.δ_pos])]
  have := exp_neg_ge ξ
  have := δ_le_s hC
  have := ξ_le hC
  nlinarith [hC.δ_pos, hC.s_pos]
theorem old_lt :
    ((1 + 9 / 10 * δ) ^ 2)⁻¹ * Real.exp (2 * ξ) +
        (6 * η / ρ + 3 * d) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)) <
      (1 + 11 / 10 * δ)⁻¹ * Real.exp (-(2 * ξ)) := by
  have hδ := hC.δ_pos
  have hδ1 := δ_le hC
  have hE := exp_le hC
  have he := exp_neg_ge ξ
  have hξ := ξ_le hC
  have hξ0 := hC.ξ_pos
  have hsq : δ ^ 2 ≤ δ / 1000 := by nlinarith
  have hcube : δ ^ 3 ≤ δ / 10 ^ 6 := by nlinarith
  have hinv1 : ((1 + 9 / 10 * δ) ^ 2)⁻¹ ≤ 1 - 17 / 10 * δ := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have : (1 - 17 / 10 * δ) * (1 + 9 / 10 * δ) ^ 2 =
        1 + δ / 10 - 9 / 4 * δ ^ 2 - 1377 / 1000 * δ ^ 3 := by ring
    rw [this]
    linarith
  have hinv2 : 1 - 11 / 10 * δ ≤ (1 + 11 / 10 * δ)⁻¹ := by
    have := (le_inv_mul_iff₀ (show (0 : ℝ) < 1 + 11 / 10 * δ by linarith)
      (a := 1 - 11 / 10 * δ) (b := 1)).2 (by nlinarith)
    rwa [mul_one] at this
  have h1 : ((1 + 9 / 10 * δ) ^ 2)⁻¹ * Real.exp (2 * ξ) ≤ (1 - 17 / 10 * δ) * (1 + 4 * ξ) :=
    mul_le_mul hinv1 hE (Real.exp_pos _).le (by linarith)
  have h2 : (1 - 11 / 10 * δ) * (1 - 2 * ξ) ≤ (1 + 11 / 10 * δ)⁻¹ * Real.exp (-(2 * ξ)) :=
    mul_le_mul hinv2 he (by linarith) (inv_nonneg.2 (by linarith))
  have h3 : 6 * η / ρ + 3 * d ≤ 9 * δ / 10 ^ 6 := by
    have := η_div_le' hC
    have := d_le hC
    have : 6 * η / ρ = 6 * (η / ρ) := by ring
    linarith
  have h4 : (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ) ≤ 3 := by
    linarith [τ_le hC]
  have h5 : 0 ≤ 6 * η / ρ + 3 * d := by
    have := hC.η_pos
    have := hC.d_pos
    have := hC.ρ_pos
    positivity
  have h6 : (6 * η / ρ + 3 * d) *
      ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)) ≤ 9 * δ / 10 ^ 6 * 3 :=
    mul_le_mul h3 h4 (by positivity) (by positivity)
  nlinarith
end Old
section New
variable (hC : Choice θ s ρ δ γ r κ d η ξ)
include hC
theorem bound_le_γρ : δ * κ * γ * ρ ^ 2 / 10000 ≤ γ * ρ / 10 ^ 8 := by
  have h1 := hC.κ_le
  have h2 := δ_le hC
  have h3 := ρ_le_eighth hC
  have h4 : δ * κ * ρ ≤ 1 / 10 ^ 4 := by
    have : δ * κ ≤ 1 / 1000 * (1 / 100) :=
      mul_le_mul h2 h1 hC.κ_pos.le (by norm_num)
    nlinarith [hC.ρ_pos, mul_pos hC.δ_pos hC.κ_pos]
  have : δ * κ * γ * ρ ^ 2 = (γ * ρ) * (δ * κ * ρ) := by ring
  rw [this]
  have := mul_le_mul_of_nonneg_left h4 (mul_pos hC.γ_pos hC.ρ_pos).le
  linarith
theorem η_div_le_γρ : η / ρ ≤ γ * ρ / 10 ^ 8 := by
  refine (η_div_le hC).trans ?_
  have h1 := hC.κ_le
  have h2 := δ_le hC
  have h4 : δ * κ ≤ 1 / 10 ^ 4 := by
    have : δ * κ ≤ 1 / 1000 * (1 / 100) :=
      mul_le_mul h2 h1 hC.κ_pos.le (by norm_num)
    linarith
  have : δ * κ * γ * ρ = (γ * ρ) * (δ * κ) := by ring
  rw [this]
  have := mul_le_mul_of_nonneg_left h4 (mul_pos hC.γ_pos hC.ρ_pos).le
  linarith
theorem bound_le_δκ : δ * κ * γ * ρ ^ 2 / 10000 ≤ δ * κ / 10000 := by
  have h2 : γ ≤ 1 := by linarith [γ_le hC, δ_le hC]
  have h3 := ρ_le_eighth hC
  have h4 : γ * ρ ^ 2 ≤ 1 := by nlinarith [hC.γ_pos, hC.ρ_pos]
  have : δ * κ * γ * ρ ^ 2 = (δ * κ) * (γ * ρ ^ 2) := by ring
  rw [this]
  have := mul_le_mul_of_nonneg_left h4 (mul_pos hC.δ_pos hC.κ_pos).le
  linarith
theorem η_div_le_δκ : η / ρ ≤ δ * κ / 10000 := by
  refine (η_div_le hC).trans ?_
  have h2 : γ ≤ 1 := by linarith [γ_le hC, δ_le hC]
  have h3 := ρ_le_eighth hC
  have h4 : γ * ρ ≤ 1 := by nlinarith [hC.γ_pos, hC.ρ_pos]
  have : δ * κ * γ * ρ = (δ * κ) * (γ * ρ) := by ring
  rw [this]
  have := mul_le_mul_of_nonneg_left h4 (mul_pos hC.δ_pos hC.κ_pos).le
  linarith
theorem bdd_lt :
    (1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) *
      (1 - 3 * θ + 2 * ((1 + δ) * (r + 3 * Real.sqrt γ) + δ))) < Real.exp (-(2 * ξ)) := by
  have hCτ := C_mul_τ_le hC
  have hδθ := δ_le_θ hC
  have hr := r_le hC
  have hr0 := hC.r_pos
  have hsq := sqrt_γ_le hC
  have hsq0 := Real.sqrt_nonneg γ
  have hδ := hC.δ_pos
  have hδ1 := δ_le hC
  have hθ := hC.θ_le
  have hθ0 := hC.θ_pos
  have hξ := ξ_le hC
  have he := exp_neg_ge ξ
  have hR : (1 + δ) * (r + 3 * Real.sqrt γ) ≤ 2 * (δ / 10 ^ 6 + 3 * (δ / 1000)) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  have hR0 : 0 ≤ (1 + δ) * (r + 3 * Real.sqrt γ) := by positivity
  have hX0 : 0 ≤ 1 - 3 * θ + 2 * ((1 + δ) * (r + 3 * Real.sqrt γ) + δ) := by linarith
  have hX : 1 - 3 * θ + 2 * ((1 + δ) * (r + 3 * Real.sqrt γ) + δ) ≤ 1 - 2 * θ := by linarith
  calc (1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) *
        (1 - 3 * θ + 2 * ((1 + δ) * (r + 3 * Real.sqrt γ) + δ)))
      = (1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) *
        (1 - 3 * θ + 2 * ((1 + δ) * (r + 3 * Real.sqrt γ) + δ)) := by ring
    _ ≤ (1 + 6 * δ) * (1 - 2 * θ) := mul_le_mul hCτ hX hX0 (by linarith)
    _ < Real.exp (-(2 * ξ)) := by nlinarith
theorem lt_lt :
    (1 + δ) * ((1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) * (1 - ρ) +
      (1 + δ) * (η + 2 * r + 2 / ρ * η + 12 * Real.sqrt γ) +
        3 * Real.sqrt γ * ((1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)))) <
      Real.exp (-(2 * ξ)) := by
  have hCτ := C_mul_τ_le hC
  have hCτ0 : 0 ≤ (1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) := by
    have := hC.δ_pos
    positivity
  have hδ := hC.δ_pos
  have hδ1 := δ_le hC
  have hδρ := δ_le_ρ hC
  have hρ := hC.ρ_pos
  have hρ1 := ρ_le_eighth hC
  have hη := η_le hC
  have hηρ := η_div_le' hC
  have hr := r_le hC
  have hsq := sqrt_γ_le hC
  have hsq0 := Real.sqrt_nonneg γ
  have hξ := ξ_le hC
  have he := exp_neg_ge ξ
  have hsmall : η + 2 * r + 2 / ρ * η + 12 * Real.sqrt γ ≤ δ / 50 := by
    have : 2 / ρ * η = 2 * (η / ρ) := by ring
    linarith
  have hsmall0 : 0 ≤ η + 2 * r + 2 / ρ * η + 12 * Real.sqrt γ := by
    have := hC.η_pos
    have := hC.r_pos
    positivity
  have i1 : (1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) * (1 - ρ) ≤
      (1 + 6 * δ) * (1 - ρ) := mul_le_mul_of_nonneg_right hCτ (by linarith)
  have i2 : (1 + δ) * (η + 2 * r + 2 / ρ * η + 12 * Real.sqrt γ) ≤ 2 * (δ / 50) :=
    mul_le_mul (by linarith) hsmall hsmall0 (by norm_num)
  have i3 : 3 * Real.sqrt γ * ((1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ))) ≤
      3 * (δ / 1000) * 2 := mul_le_mul (by linarith) (by linarith) hCτ0 (by positivity)
  have hIn : (1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) * (1 - ρ) +
      (1 + δ) * (η + 2 * r + 2 / ρ * η + 12 * Real.sqrt γ) +
        3 * Real.sqrt γ * ((1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ))) ≤
      1 - ρ + 7 * δ := by nlinarith
  calc _ ≤ (1 + δ) * (1 - ρ + 7 * δ) := mul_le_mul_of_nonneg_left hIn (by linarith)
    _ < Real.exp (-(2 * ξ)) := by nlinarith
theorem gt_lt :
    (1 + δ) * ((1 - ρ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) * (1 + 11 / 10 * δ)) +
      2 / ρ * ((1 + δ) * (2 * η + 2 * r + 6 * Real.sqrt γ)) +
        6 * Real.sqrt γ * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) * (1 + 11 / 10 * δ))) <
      Real.exp (-(2 * ξ)) := by
  have hCτ' := C_mul_τ_le hC
  have hCτ : (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) * (1 + 11 / 10 * δ) ≤ 1 + 6 * δ := by
    linarith [mul_comm ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) (1 + 11 / 10 * δ)]
  have hCτ0 : 0 ≤ (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) * (1 + 11 / 10 * δ) := by
    have := hC.δ_pos
    positivity
  have hδ := hC.δ_pos
  have hδ1 := δ_le hC
  have hδρ := δ_le_ρ hC
  have hρ := hC.ρ_pos
  have hρ1 := ρ_le_eighth hC
  have hηρ := η_div_le' hC
  have hrρ := r_div_le hC
  have hγ := γ_le hC
  have hsqρ := sqrt_γ_div_le hC
  have hsq := sqrt_γ_le hC
  have hsq0 := Real.sqrt_nonneg γ
  have hξ := ξ_le hC
  have he := exp_neg_ge ξ
  have hγρ : γ * ρ / 1000 ≤ δ / 10 ^ 6 := by
    have : γ * ρ ≤ γ := mul_le_of_le_one_right hC.γ_pos.le (by linarith)
    linarith
  have hsmall : 2 / ρ * ((1 + δ) * (2 * η + 2 * r + 6 * Real.sqrt γ)) ≤ δ / 40 := by
    have e1 : 2 / ρ * ((1 + δ) * (2 * η + 2 * r + 6 * Real.sqrt γ)) =
        (1 + δ) * (2 * (2 * (η / ρ) + 2 * (r / ρ) + 6 * (Real.sqrt γ / ρ))) := by
      field_simp
    rw [e1]
    have h0 : 0 ≤ 2 * (2 * (η / ρ) + 2 * (r / ρ) + 6 * (Real.sqrt γ / ρ)) := by
      have := hC.η_pos
      have := hC.r_pos
      positivity
    have h1 : 2 * (2 * (η / ρ) + 2 * (r / ρ) + 6 * (Real.sqrt γ / ρ)) ≤ δ / 80 := by linarith
    calc _ ≤ 2 * (δ / 80) := mul_le_mul (by linarith) h1 h0 (by norm_num)
      _ = δ / 40 := by ring
  have i1 : (1 - ρ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) * (1 + 11 / 10 * δ)) ≤
      (1 - ρ) * (1 + 6 * δ) := mul_le_mul_of_nonneg_left hCτ (by linarith)
  have i3 : 6 * Real.sqrt γ * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) * (1 + 11 / 10 * δ)) ≤
      6 * (δ / 1000) * 2 := mul_le_mul (by linarith) (by linarith) hCτ0 (by positivity)
  have hIn : (1 - ρ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) * (1 + 11 / 10 * δ)) +
      2 / ρ * ((1 + δ) * (2 * η + 2 * r + 6 * Real.sqrt γ)) +
        6 * Real.sqrt γ * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) * (1 + 11 / 10 * δ)) ≤
      1 - ρ + 7 * δ := by nlinarith
  calc _ ≤ (1 + δ) * (1 - ρ + 7 * δ) := mul_le_mul_of_nonneg_left hIn (by linarith)
    _ < Real.exp (-(2 * ξ)) := by nlinarith
theorem sq_mul_τ_le :
    (1 + δ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) ≤ 1 + 8 * δ := by
  have hτ := τ_le hC
  have hδ := hC.δ_pos
  have hδ1 := δ_le hC
  have h1 : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by nlinarith
  have h2 : (1 + δ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) ≤
      (1 + 3 * δ) * (1 + 4 * δ) := mul_le_mul h1 hτ (by positivity) (by linarith)
  nlinarith
theorem ne_lt :
    (1 + δ) ^ 2 * (3 * γ * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) +
      (1 + γ) * (1 - ρ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) + 14 * η / ρ +
        21 * r / ρ) < Real.exp (-(2 * ξ)) := by
  have hτ := τ_le hC
  have hτ1 := one_le_τ hC
  have hδ := hC.δ_pos
  have hδ1 := δ_le hC
  have hδρ := δ_le_ρ hC
  have hρ := hC.ρ_pos
  have hρ1 := ρ_le_eighth hC
  have hηρ := η_div_le' hC
  have hrρ := r_div_le hC
  have hγ := γ_le hC
  have hγ0 := hC.γ_pos
  have hξ := ξ_le hC
  have he := exp_neg_ge ξ
  have hγρ : γ * ρ / 1000 ≤ δ / 10 ^ 6 := by
    have : γ * ρ ≤ γ := mul_le_of_le_one_right hC.γ_pos.le (by linarith)
    linarith
  have h1 : 3 * γ + (1 + γ) * (1 - ρ) ^ 2 ≤ 1 - ρ + 4 * γ := by nlinarith
  have h2 : 0 ≤ 3 * γ + (1 + γ) * (1 - ρ) ^ 2 := by positivity
  have h3 : ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) * (3 * γ + (1 + γ) * (1 - ρ) ^ 2) ≤
      (1 + 4 * δ) * (1 - ρ + 4 * γ) := mul_le_mul hτ h1 h2 (by linarith)
  have h4 : 14 * η / ρ + 21 * r / ρ ≤ δ / 1000 := by
    have : 14 * η / ρ + 21 * r / ρ = 14 * (η / ρ) + 21 * (r / ρ) := by ring
    linarith
  have hIn : 3 * γ * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) +
      (1 + γ) * (1 - ρ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) + 14 * η / ρ +
        21 * r / ρ ≤ 1 - ρ + 6 * δ := by nlinarith
  have h5 : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by nlinarith
  have hIn0 : 0 ≤ 1 - ρ + 6 * δ := by linarith
  calc _ ≤ (1 + 3 * δ) * (1 - ρ + 6 * δ) := mul_le_mul h5 hIn (by
        have := hC.η_pos
        have := hC.r_pos
        have := one_le_τ hC
        positivity) (by linarith)
    _ < Real.exp (-(2 * ξ)) := by nlinarith
theorem pos_le {t : ℝ} (ht1 : 1 - 2 * γ ≤ t) (ht2 : t ≤ 1 - γ) :
    t * (Real.exp (2 * ξ) + (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
        ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)))) +
      (1 - t) * ((1 + δ) ^ 2 * ((1 - ρ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)))) +
      (1 + δ) ^ 2 * (14 * η / ρ + 21 * r / ρ) ≤
    Real.exp (2 * ξ) - γ * ρ + (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
        ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ))) +
      (1 + δ) ^ 2 * (14 * η / ρ + 21 * r / ρ) := by
  have hE := one_le_exp hC
  have hδ := hC.δ_pos
  have hδρ := δ_le_ρ hC
  have hρ := hC.ρ_pos
  have hρ1 := ρ_le_eighth hC
  have hγ := γ_le hC
  have hδ1 := δ_le hC
  have hγ0 := hC.γ_pos
  have hQ1 : 0 ≤ (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
      ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ))) := by
    have := hC.η_pos
    have := hC.d_pos
    positivity
  have hQ2 : (1 + δ) ^ 2 * ((1 - ρ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ))) ≤
      1 - ρ := by
    have h1 := sq_mul_τ_le hC
    have h2 : (1 + δ) ^ 2 * ((1 - ρ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ))) =
        ((1 + δ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ))) * (1 - ρ) ^ 2 := by ring
    rw [h2]
    have h3 : ((1 + δ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ))) * (1 - ρ) ^ 2 ≤
        (1 + 8 * δ) * (1 - ρ) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have h4 : (1 + 8 * δ) * (1 - ρ) ≤ 1 := by nlinarith
    nlinarith
  have ht0 : 0 ≤ t := by linarith
  have ht1' : t ≤ 1 := by linarith
  have i1 : t * (Real.exp (2 * ξ) + (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
        ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)))) ≤
      t * Real.exp (2 * ξ) + (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
        ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ))) := by
    nlinarith
  have i2 : (1 - t) * ((1 + δ) ^ 2 * ((1 - ρ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 *
      Real.exp (2 * ξ)))) ≤ (1 - t) * (1 - ρ) := mul_le_mul_of_nonneg_left hQ2 (by linarith)
  have i3 : t * Real.exp (2 * ξ) + (1 - t) * (1 - ρ) ≤ Real.exp (2 * ξ) - γ * ρ := by
    nlinarith
  linarith
theorem pos_lt :
    Real.exp (2 * ξ) - γ * ρ + (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
        ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ))) +
      (1 + δ) ^ 2 * (14 * η / ρ + 21 * r / ρ) < Real.exp (-(2 * ξ)) := by
  have hE := exp_le hC
  have he := exp_neg_ge ξ
  have hδ := hC.δ_pos
  have hδ1 := δ_le hC
  have hγρ0 : 0 < γ * ρ := mul_pos hC.γ_pos hC.ρ_pos
  have hb := bound_le_γρ hC
  have hηρ := η_div_le_γρ hC
  have hrρ := r_div_le hC
  have hd : d ≤ γ * ρ / 10 ^ 8 := hC.d_le.trans hb
  have hξ : ξ ≤ γ * ρ / 10 ^ 8 := hC.ξ_le.trans hb
  have hτE : (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ) ≤ 3 := by
    have := τ_le hC
    have := ξ_le hC
    linarith
  have h1 : (1 + δ) ^ 2 ≤ 2 := by nlinarith
  have h2 : 6 * η / ρ + 3 * d ≤ 9 * (γ * ρ / 10 ^ 8) := by
    have : 6 * η / ρ = 6 * (η / ρ) := by ring
    linarith
  have h20 : 0 ≤ 6 * η / ρ + 3 * d := by
    have := hC.η_pos
    have := hC.d_pos
    have := hC.ρ_pos
    positivity
  have h3 : (6 * η / ρ + 3 * d) *
      ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)) ≤
      9 * (γ * ρ / 10 ^ 8) * 3 := mul_le_mul h2 hτE (by positivity) (by positivity)
  have h4 : (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
      ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ))) ≤
      2 * (9 * (γ * ρ / 10 ^ 8) * 3) := mul_le_mul h1 h3 (by positivity) (by norm_num)
  have h5 : 14 * η / ρ + 21 * r / ρ ≤ 14 * (γ * ρ / 10 ^ 8) + 21 * (γ * ρ / 1000) := by
    have : 14 * η / ρ + 21 * r / ρ = 14 * (η / ρ) + 21 * (r / ρ) := by ring
    linarith
  have h50 : 0 ≤ 14 * η / ρ + 21 * r / ρ := by
    have := hC.η_pos
    have := hC.r_pos
    have := hC.ρ_pos
    positivity
  have h6 : (1 + δ) ^ 2 * (14 * η / ρ + 21 * r / ρ) ≤
      2 * (14 * (γ * ρ / 10 ^ 8) + 21 * (γ * ρ / 1000)) :=
    mul_le_mul h1 h5 h50 (by norm_num)
  linarith
theorem zero_le {W : ℝ} (h : Real.exp (-(2 * ξ)) ≤ (1 + δ) ^ 2 * (W + 14 * η / ρ)) :
    1 - s ≤ W := by
  by_contra hW
  push Not at hW
  have he := exp_neg_ge ξ
  have hδ := hC.δ_pos
  have hδ1 := δ_le hC
  have hδs := δ_le_s hC
  have hηρ := η_div_le' hC
  have hξ := ξ_le hC
  have hs := s_le_sixteenth hC
  have h1 : (1 + δ) ^ 2 * (W + 14 * η / ρ) < (1 + δ) ^ 2 * (1 - s + 14 * η / ρ) :=
    mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have h2 : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by nlinarith
  have h3 : 14 * η / ρ ≤ 14 * (δ / 10 ^ 6) := by
    have : 14 * η / ρ = 14 * (η / ρ) := by ring
    linarith
  have h30 : 0 ≤ 14 * η / ρ := by
    have := hC.η_pos
    have := hC.ρ_pos
    positivity
  have h4 : (1 + δ) ^ 2 * (1 - s + 14 * η / ρ) ≤ (1 + 3 * δ) * (1 - s + 14 * (δ / 10 ^ 6)) :=
    mul_le_mul h2 (by linarith) (by linarith) (by linarith)
  nlinarith
set_option maxHeartbeats 1200000 in
theorem zero_false {A Ā W : ℝ} (hA1 : 1 + 9 / 10 * δ ≤ A) (hA2 : A ≤ 1 + δ) (hĀ1 : 1 ≤ Ā)
    (hĀ : Ā ≤ A - δ * κ) (hW0 : 0 ≤ W)
    (hW : W ≤ (A ^ 2)⁻¹ * Real.exp (2 * ξ) + (6 * η / ρ + 3 * d) *
      ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)))
    (he : Real.exp (-(2 * ξ)) ≤ Ā ^ 2 * (W + 14 * η / ρ)) : False := by
  have hE := exp_le hC
  have he' := exp_neg_ge ξ
  have hδ := hC.δ_pos
  have hδ1 := δ_le hC
  have hκ := hC.κ_pos
  have hκ1 := hC.κ_le
  have hδκ : 0 < δ * κ := mul_pos hδ hκ
  have hδκ1 : δ * κ ≤ 1 / 1000 := by nlinarith
  have hb := bound_le_δκ hC
  have hηρ := η_div_le_δκ hC
  have hd : d ≤ δ * κ / 10000 := hC.d_le.trans hb
  have hξ : ξ ≤ δ * κ / 10000 := hC.ξ_le.trans hb
  have hA0 : 0 < A := by linarith
  have hτE : (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ) ≤ 3 := by
    have := τ_le hC
    have := ξ_le hC
    linarith
  set err := (6 * η / ρ + 3 * d) *
    ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)) with herrdef
  have herr : err ≤ (6 * (δ * κ / 10000) + 3 * (δ * κ / 10000)) * 3 := by
    have h1 : 6 * η / ρ + 3 * d ≤ 6 * (δ * κ / 10000) + 3 * (δ * κ / 10000) := by
      have : 6 * η / ρ = 6 * (η / ρ) := by ring
      linarith
    have h0 : 0 ≤ 6 * η / ρ + 3 * d := by
      have := hC.η_pos
      have := hC.d_pos
      have := hC.ρ_pos
      positivity
    exact mul_le_mul h1 hτE (by positivity) (by positivity)
  have herr0 : 0 ≤ err := by
    have := hC.η_pos
    have := hC.d_pos
    have := hC.ρ_pos
    rw [herrdef]
    positivity
  have h14 : 0 ≤ 14 * η / ρ := by
    have := hC.η_pos
    have := hC.ρ_pos
    positivity
  have h14' : 14 * η / ρ ≤ 14 * (δ * κ / 10000) := by
    rw [mul_div_assoc]
    linarith
  have hpos : 0 ≤ 2 * A - A ^ 2 / 2 - δ * κ := by nlinarith
  have hsq : (A - δ * κ) ^ 2 ≤ (1 - δ * κ / 2) * A ^ 2 := by
    nlinarith [mul_nonneg hδκ.le hpos]
  have hsq' : (A - δ * κ) ^ 2 * (A ^ 2)⁻¹ ≤ 1 - δ * κ / 2 := by
    have := mul_le_mul_of_nonneg_right hsq (inv_nonneg.2 (sq_nonneg A))
    calc (A - δ * κ) ^ 2 * (A ^ 2)⁻¹ ≤ (1 - δ * κ / 2) * A ^ 2 * (A ^ 2)⁻¹ := this
      _ = 1 - δ * κ / 2 := by rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hĀsq : Ā ^ 2 ≤ (A - δ * κ) ^ 2 := pow_le_pow_left₀ (by linarith) hĀ 2
  have hAδκ : (A - δ * κ) ^ 2 ≤ 2 := by nlinarith
  have h1 : Ā ^ 2 * (W + 14 * η / ρ) ≤ (A - δ * κ) ^ 2 * (W + 14 * η / ρ) :=
    mul_le_mul_of_nonneg_right hĀsq (by linarith)
  have h2 : (A - δ * κ) ^ 2 * (W + 14 * η / ρ) ≤
      (A - δ * κ) ^ 2 * ((A ^ 2)⁻¹ * Real.exp (2 * ξ) + err + 14 * η / ρ) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have h3 : (A - δ * κ) ^ 2 * ((A ^ 2)⁻¹ * Real.exp (2 * ξ) + err + 14 * η / ρ) =
      ((A - δ * κ) ^ 2 * (A ^ 2)⁻¹) * Real.exp (2 * ξ) +
        (A - δ * κ) ^ 2 * (err + 14 * η / ρ) := by ring
  have h4 : ((A - δ * κ) ^ 2 * (A ^ 2)⁻¹) * Real.exp (2 * ξ) ≤
      (1 - δ * κ / 2) * Real.exp (2 * ξ) :=
    mul_le_mul_of_nonneg_right hsq' (Real.exp_pos _).le
  have h5 : (A - δ * κ) ^ 2 * (err + 14 * η / ρ) ≤ 2 * (err + 14 * η / ρ) :=
    mul_le_mul_of_nonneg_right hAδκ (by linarith)
  have h6 : (1 - δ * κ / 2) * Real.exp (2 * ξ) ≤ (1 - δ * κ / 2) * (1 + 4 * ξ) :=
    mul_le_mul_of_nonneg_left hE (by linarith)
  have h7 : (1 - δ * κ / 2) * (1 + 4 * ξ) ≤ 1 + 4 * ξ - δ * κ / 2 := by
    nlinarith [mul_nonneg hδκ.le hC.ξ_pos.le]
  have hfin : Real.exp (-(2 * ξ)) ≤ 1 + 4 * ξ - δ * κ / 2 + 2 * (err + 14 * η / ρ) := by
    linarith
  linarith
end New
end ExclusionPart0
end NormAttainmentPart0
end
section
noncomputable section
open Filter Topology
namespace NormAttainmentPart0
namespace ExclusionPart0
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
theorem norm_c_le {N : EquivNormPart0 𝕜 X} {p : ParamPart0 𝕜 X} (hp : p.IsParam N) : ‖p.c‖ ≤ 2 := by
  obtain ⟨hx, hf, ha⟩ := hp.bounds
  have h1 := N.norm_apply_le_dual_mul p.f p.x
  have h2 : N.dual p.f * N p.x ≤ 1 := by nlinarith [N.nonneg p.x, N.dual.nonneg p.f]
  calc ‖p.c‖ = ‖p.a - p.f p.x‖ := rfl
    _ ≤ ‖p.a‖ + ‖p.f p.x‖ := norm_sub_le _ _
    _ ≤ 2 := by linarith
theorem norm_apply_apply_le (N : EquivNormPart0 𝕜 X) (f : StrongDual 𝕜 X) (T : X →L[𝕜] X) (x : X) :
    ‖f (T x)‖ ≤ N.dual f * (N.opNorm T * N x) :=
  (N.norm_apply_le_dual_mul f (T x)).trans
    (mul_le_mul_of_nonneg_left (N.le_opNorm T x) (N.dual.nonneg f))
theorem norm_W_le {N : EquivNormPart0 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hzN : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T) {p : ParamPart0 𝕜 X} (hp : p.IsParam N)
    (T : X →L[𝕜] X) : ‖p.W z T‖ ≤ 3 * N.opNorm T := by
  obtain ⟨hx, hf, -⟩ := hp.bounds
  have hT := N.opNorm_nonneg T
  have h1 : ‖p.f (T p.x)‖ ≤ N.opNorm T :=
    (norm_apply_apply_le N p.f T p.x).trans (by
      have : N.opNorm T * N p.x ≤ N.opNorm T := mul_le_of_le_one_right hT hx
      nlinarith [N.dual.nonneg p.f, N.nonneg p.x, mul_nonneg hT (N.nonneg p.x)])
  have h2 : ‖p.c * z T‖ ≤ 2 * N.opNorm T := by
    rw [norm_mul]
    exact mul_le_mul (norm_c_le hp) (hzN T) (norm_nonneg _) zero_le_two
  rw [ParamPart0.W_apply]
  calc ‖p.f (T p.x) + p.c * z T‖ ≤ ‖p.f (T p.x)‖ + ‖p.c * z T‖ := norm_add_le _ _
    _ ≤ 3 * N.opNorm T := by linarith
theorem apply_smul_id_add (c : 𝕜) (K : X →L[𝕜] X) (x : X) :
    (c • ContinuousLinearMap.id 𝕜 X + K) x = c • x + K x := by
  simp
theorem norm_apply_T_le {c : 𝕜} (hc : ‖c‖ ≤ 1) (K : X →L[𝕜] X) (g : StrongDual 𝕜 X) (x : X) :
    ‖g ((c • ContinuousLinearMap.id 𝕜 X + K) x)‖ ≤ ‖g x‖ + ‖g (K x)‖ := by
  rw [apply_smul_id_add, map_add, map_smul, smul_eq_mul]
  calc ‖c * g x + g (K x)‖ ≤ ‖c * g x‖ + ‖g (K x)‖ := norm_add_le _ _
    _ ≤ ‖g x‖ + ‖g (K x)‖ := by
      rw [norm_mul]
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) hc
variable {N : EquivNormPart0 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)} {ρ r d η : ℝ}
  {P : PartitionPart0 N ρ r d} (F : FamiliesPart0 N z P η)
theorem norm_u_le {n k : ℕ} (hk : k ∈ F.R n) : N (F.u n k) ≤ 2 := by
  have h := F.norm_base_add_u n k hk
  have h' : N (F.u n k) ≤ N ((P.base n).x + F.u n k) + N (P.base n).x := by
    simpa using map_sub_le_add N ((P.base n).x + F.u n k) (P.base n).x
  linarith [(P.base_isParam n).bounds.1]
theorem dual_v_le {n k : ℕ} (hk : k ∈ F.R n) : N.dual (F.v n k) ≤ 2 := by
  have h := F.dual_base_add_v n k hk
  have h' : N.dual (F.v n k) ≤ N.dual ((P.base n).f + F.v n k) + N.dual (P.base n).f := by
    simpa using map_sub_le_add N.dual ((P.base n).f + F.v n k) (P.base n).f
  linarith [(P.base_isParam n).bounds.2.1]
omit F in
theorem norm_rep_x_sub_lt {n m : ℕ} (h : P.active n m) :
    N ((P.rep n m).x - (P.base n).x) < r := by
  have := P.D_rep_base n m h
  rw [ParamPart0.D] at this
  linarith [N.dual.nonneg ((P.rep n m).f - (P.base n).f),
    norm_nonneg ((P.rep n m).a - (P.base n).a)]
omit F in
theorem dual_rep_f_sub_lt {n m : ℕ} (h : P.active n m) :
    N.dual ((P.rep n m).f - (P.base n).f) < r := by
  have := P.D_rep_base n m h
  rw [ParamPart0.D] at this
  linarith [N.nonneg ((P.rep n m).x - (P.base n).x),
    norm_nonneg ((P.rep n m).a - (P.base n).a)]
omit F in
theorem norm_β_le (hρ : 0 < ρ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {n m : ℕ}
    (h : P.active n m) : ‖P.β γ n m‖ ≤ 2 / ρ := by
  have hc := norm_c_le (P.rep_isParam n m)
  have hcb := (P.base_good n m h).2.2.2.2
  rw [PartitionPart0.β, norm_div, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by linarith),
    div_le_div_iff₀ (by linarith) hρ]
  have h1 : (1 - γ) * ‖(P.rep n m).c‖ ≤ 2 := by nlinarith [norm_nonneg (P.rep n m).c]
  nlinarith [norm_nonneg (P.rep n m).c]
theorem norm_sgn (γ : ℝ) (ℓ : LiftPart0) : ‖((ℓ.sgn γ : ℝ) : 𝕜)‖ = Real.sqrt γ := by
  rw [RCLike.norm_ofReal, LiftPart0.sgn]
  split_ifs <;> simp [abs_of_nonneg (Real.sqrt_nonneg γ)]
omit F in
theorem A_rep_mem {δ : ℝ} (hδ : 0 ≤ δ) (n m : ℕ) :
    1 + 9 / 10 * δ ≤ ParamPart0.A N δ (P.rep n m) ∧ ParamPart0.A N δ (P.rep n m) ≤ 1 + δ :=
  ParamPart0.A_mem hδ (P.rep_isParam n m).bounds.1 (P.rep_isParam n m).bounds.2.1
omit F in
theorem A_rep_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (n m : ℕ) : 0 ≤ ParamPart0.A N δ (P.rep n m) := by
  linarith [(A_rep_mem (P := P) hδ n m).1]
theorem apply_Y (δ γ : ℝ) (ℓ : LiftPart0) (g : StrongDual 𝕜 X) :
    g (F.Y δ γ ℓ) = ((ParamPart0.A N δ (P.rep ℓ.n ℓ.m) : ℝ) : 𝕜) *
      (g (P.rep ℓ.n ℓ.m).x + g (F.u ℓ.n ℓ.k) + ((ℓ.sgn γ : ℝ) : 𝕜) * g (F.e ℓ.n ℓ.m ℓ.j)) := by
  simp only [FamiliesPart0.Y, map_smul, map_add, smul_eq_mul]
theorem G_apply (δ γ : ℝ) (ℓ : LiftPart0) (y : X) :
    F.G δ γ ℓ y = ((ParamPart0.A N δ (P.rep ℓ.n ℓ.m) : ℝ) : 𝕜) *
      ((P.rep ℓ.n ℓ.m).f y + P.β γ ℓ.n ℓ.m * F.v ℓ.n ℓ.k y +
        ((ℓ.sgn γ : ℝ) : 𝕜) * (P.rep ℓ.n ℓ.m).c * F.e' ℓ.n ℓ.m ℓ.j y) := by
  simp only [FamiliesPart0.G, smul_apply, add_apply,
    smul_eq_mul]
theorem norm_apply_Y_le {δ : ℝ} (hδ : 0 ≤ δ) (γ : ℝ) (ℓ : LiftPart0) (g : StrongDual 𝕜 X) :
    ‖g (F.Y δ γ ℓ)‖ ≤ ParamPart0.A N δ (P.rep ℓ.n ℓ.m) *
      (‖g (P.rep ℓ.n ℓ.m).x‖ + ‖g (F.u ℓ.n ℓ.k)‖ + Real.sqrt γ * ‖g (F.e ℓ.n ℓ.m ℓ.j)‖) := by
  have hA := A_rep_nonneg (P := P) hδ ℓ.n ℓ.m
  rw [apply_Y, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hA]
  refine mul_le_mul_of_nonneg_left ?_ hA
  calc _ ≤ ‖g (P.rep ℓ.n ℓ.m).x‖ + ‖g (F.u ℓ.n ℓ.k)‖ +
        ‖((ℓ.sgn γ : ℝ) : 𝕜) * g (F.e ℓ.n ℓ.m ℓ.j)‖ := norm_add₃_le
    _ = _ := by rw [norm_mul, norm_sgn]
theorem norm_G_apply_le {δ : ℝ} (hδ : 0 ≤ δ) (γ : ℝ) (ℓ : LiftPart0) (y : X) :
    ‖F.G δ γ ℓ y‖ ≤ ParamPart0.A N δ (P.rep ℓ.n ℓ.m) *
      (‖(P.rep ℓ.n ℓ.m).f y‖ + ‖P.β γ ℓ.n ℓ.m‖ * ‖F.v ℓ.n ℓ.k y‖ +
        Real.sqrt γ * ‖(P.rep ℓ.n ℓ.m).c‖ * ‖F.e' ℓ.n ℓ.m ℓ.j y‖) := by
  have hA := A_rep_nonneg (P := P) hδ ℓ.n ℓ.m
  rw [G_apply, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hA]
  refine mul_le_mul_of_nonneg_left ?_ hA
  calc _ ≤ ‖(P.rep ℓ.n ℓ.m).f y‖ + ‖P.β γ ℓ.n ℓ.m * F.v ℓ.n ℓ.k y‖ +
        ‖((ℓ.sgn γ : ℝ) : 𝕜) * (P.rep ℓ.n ℓ.m).c * F.e' ℓ.n ℓ.m ℓ.j y‖ := norm_add₃_le
    _ = _ := by rw [norm_mul, norm_mul, norm_mul, norm_sgn]
theorem weakTendsto_u {ℓ : ℕ → LiftPart0} (hℓ : ∀ i, F.Valid (ℓ i))
    (hn : Tendsto (fun i => (ℓ i).n) atTop atTop) :
    WeakTendsto 𝕜 (fun i => F.u (ℓ i).n (ℓ i).k) 0 := fun φ => by
  rw [map_zero]
  refine tendsto_zero_of_forall_eventually_norm_le fun ε hε => ?_
  obtain ⟨n₀, hn₀⟩ := F.u_weak φ ε hε
  exact (hn.eventually_ge_atTop n₀).mono fun i hi => hn₀ _ hi _ (F.Ra_subset _ _ (hℓ i).2.1)
theorem weakTendsto_e {ℓ : ℕ → LiftPart0} (hℓ : ∀ i, F.Valid (ℓ i))
    (hn : Tendsto (fun i => (ℓ i).n) atTop atTop) :
    WeakTendsto 𝕜 (fun i => F.e (ℓ i).n (ℓ i).m (ℓ i).j) 0 := fun φ => by
  rw [map_zero]
  refine tendsto_zero_of_forall_eventually_norm_le fun ε hε => ?_
  obtain ⟨n₀, hn₀⟩ := F.e_weak φ ε hε
  exact (hn.eventually_ge_atTop n₀).mono fun i hi => hn₀ _ hi _ _ (hℓ i).2.2
end ExclusionPart0
end NormAttainmentPart0
end
section
noncomputable section
open Filter Topology
namespace NormAttainmentPart0
namespace ExclusionPart0
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {N : EquivNormPart0 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)} {ρ r d η : ℝ}
  {P : PartitionPart0 N ρ r d} (F : FamiliesPart0 N z P η) {θ s δ γ κ ξ : ℝ}
theorem norm_Y_sub_le (hC : Choice θ s ρ δ γ r κ d η ξ) {ℓ : LiftPart0} (hℓ : F.Valid ℓ) :
    N (F.Y δ γ ℓ - ((P.base ℓ.n).x + F.u ℓ.n ℓ.k)) ≤ (1 + δ) * (r + 3 * Real.sqrt γ) + δ := by
  have hδ := hC.δ_pos.le
  have hA := A_rep_mem (P := P) hδ ℓ.n ℓ.m
  have hA0 := A_rep_nonneg (P := P) hδ ℓ.n ℓ.m
  set A := ParamPart0.A N δ (P.rep ℓ.n ℓ.m) with hAdef
  have hk : ℓ.k ∈ F.R ℓ.n := F.Ra_subset _ _ hℓ.2.1
  have heq : F.Y δ γ ℓ - ((P.base ℓ.n).x + F.u ℓ.n ℓ.k) =
      (A : 𝕜) • ((P.rep ℓ.n ℓ.m).x - (P.base ℓ.n).x) +
        ((A : 𝕜) * ((ℓ.sgn γ : ℝ) : 𝕜)) • F.e ℓ.n ℓ.m ℓ.j +
          ((A - 1 : ℝ) : 𝕜) • ((P.base ℓ.n).x + F.u ℓ.n ℓ.k) := by
    simp only [FamiliesPart0.Y, ← hAdef]
    push_cast
    simp only [smul_add, smul_sub, sub_smul, one_smul, mul_smul]
    abel
  rw [heq]
  have h1 : N ((A : 𝕜) • ((P.rep ℓ.n ℓ.m).x - (P.base ℓ.n).x)) ≤ (1 + δ) * r := by
    rw [N.apply_ofReal_smul hA0]
    exact mul_le_mul hA.2 (norm_rep_x_sub_lt hℓ.1).le (N.nonneg _) (by linarith)
  have h2 : N (((A : 𝕜) * ((ℓ.sgn γ : ℝ) : 𝕜)) • F.e ℓ.n ℓ.m ℓ.j) ≤
      (1 + δ) * (3 * Real.sqrt γ) := by
    rw [map_smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hA0, norm_sgn]
    have := F.norm_e _ _ _ hℓ.2.2
    have hs := Real.sqrt_nonneg γ
    calc A * Real.sqrt γ * N (F.e ℓ.n ℓ.m ℓ.j) ≤ (1 + δ) * Real.sqrt γ * 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hA.2 hs) this (N.nonneg _) (by positivity)
      _ = _ := by ring
  have h3 : N (((A - 1 : ℝ) : 𝕜) • ((P.base ℓ.n).x + F.u ℓ.n ℓ.k)) ≤ δ := by
    rw [N.apply_ofReal_smul (by linarith)]
    have := F.norm_base_add_u _ _ hk
    calc (A - 1) * N ((P.base ℓ.n).x + F.u ℓ.n ℓ.k) ≤ δ * 1 :=
          mul_le_mul (by linarith) this (N.nonneg _) hδ
      _ = δ := mul_one δ
  calc _ ≤ N ((A : 𝕜) • ((P.rep ℓ.n ℓ.m).x - (P.base ℓ.n).x) +
          ((A : 𝕜) * ((ℓ.sgn γ : ℝ) : 𝕜)) • F.e ℓ.n ℓ.m ℓ.j) +
        N (((A - 1 : ℝ) : 𝕜) • ((P.base ℓ.n).x + F.u ℓ.n ℓ.k)) := map_add_le_add N _ _
    _ ≤ N ((A : 𝕜) • ((P.rep ℓ.n ℓ.m).x - (P.base ℓ.n).x)) +
          N (((A : 𝕜) * ((ℓ.sgn γ : ℝ) : 𝕜)) • F.e ℓ.n ℓ.m ℓ.j) +
        N (((A - 1 : ℝ) : 𝕜) • ((P.base ℓ.n).x + F.u ℓ.n ℓ.k)) := by
          gcongr
          exact map_add_le_add N _ _
    _ ≤ _ := by linarith
theorem norm_G_T_Y_le_of_lt (hC : Choice θ s ρ δ γ r κ d η ξ) {c : 𝕜} (hc : ‖c‖ ≤ 1)
    {K : X →L[𝕜] X} {τ : ℝ} (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ τ)
    {ℓ ℓ' : LiftPart0} (hℓ : F.Valid ℓ) (hℓ' : F.Valid ℓ') (hlt : ℓ'.n < ℓ.n) :
    ‖F.G δ γ ℓ' ((c • ContinuousLinearMap.id 𝕜 X + K) (F.Y δ γ ℓ))‖ ≤
      (1 + δ) * ((1 + 11 / 10 * δ) * τ * (1 - ρ) +
        (1 + δ) * (η + 2 * r + 2 / ρ * η + 12 * Real.sqrt γ) +
          3 * Real.sqrt γ * ((1 + 11 / 10 * δ) * τ)) +
      (1 + δ) * ((1 + 11 / 10 * δ) * N (K (F.u ℓ.n ℓ.k))) := by
  set T := c • ContinuousLinearMap.id 𝕜 X + K with hTdef
  set g := F.G δ γ ℓ' with hgdef
  have hδ := hC.δ_pos.le
  have hρ := hC.ρ_pos
  have hγ0 := hC.γ_pos.le
  have hγ1 : γ ≤ 1 := by linarith [γ_le hC, δ_le hC]
  have hτ : 0 ≤ τ := (N.opNorm_nonneg _).trans hT
  have hg : N.dual g ≤ 1 + 11 / 10 * δ := F.dual_G_le hC hℓ'
  have hA := A_rep_mem (P := P) hδ ℓ.n ℓ.m
  have hA' := A_rep_mem (P := P) hδ ℓ'.n ℓ'.m
  have hgood := P.rep_good _ _ hℓ.1
  have hk : ℓ.k ∈ F.R ℓ.n := F.Ra_subset _ _ hℓ.2.1
  have hk' : ℓ'.k ∈ F.R ℓ'.n := F.Ra_subset _ _ hℓ'.2.1
  have hsq := Real.sqrt_nonneg γ
  have h0 := norm_apply_Y_le F hδ γ ℓ (g.comp T)
  simp only [ContinuousLinearMap.comp_apply] at h0
  have h1 : ‖g (T (P.rep ℓ.n ℓ.m).x)‖ ≤ (1 + 11 / 10 * δ) * τ * (1 - ρ) := by
    refine (norm_apply_apply_le N g T _).trans ?_
    have : N.opNorm T * N (P.rep ℓ.n ℓ.m).x ≤ τ * (1 - ρ) :=
      mul_le_mul hT hgood.2.1 (N.nonneg _) hτ
    calc _ ≤ (1 + 11 / 10 * δ) * (τ * (1 - ρ)) :=
          mul_le_mul hg this (mul_nonneg (N.opNorm_nonneg _) (N.nonneg _)) (by linarith)
      _ = _ := by ring
  have h3 : ‖g (T (F.e ℓ.n ℓ.m ℓ.j))‖ ≤ (1 + 11 / 10 * δ) * τ * 3 := by
    refine (norm_apply_apply_le N g T _).trans ?_
    have : N.opNorm T * N (F.e ℓ.n ℓ.m ℓ.j) ≤ τ * 3 :=
      mul_le_mul hT (F.norm_e _ _ _ hℓ.2.2) (N.nonneg _) hτ
    calc _ ≤ (1 + 11 / 10 * δ) * (τ * 3) :=
          mul_le_mul hg this (mul_nonneg (N.opNorm_nonneg _) (N.nonneg _)) (by linarith)
      _ = _ := by ring
  have h2 : ‖g (T (F.u ℓ.n ℓ.k))‖ ≤
      ‖g (F.u ℓ.n ℓ.k)‖ + (1 + 11 / 10 * δ) * N (K (F.u ℓ.n ℓ.k)) := by
    refine (norm_apply_T_le hc K g _).trans (add_le_add le_rfl ?_)
    exact (N.norm_apply_le_dual_mul _ _).trans (mul_le_mul_of_nonneg_right hg (N.nonneg _))
  have h4 : ‖g (F.u ℓ.n ℓ.k)‖ ≤ (1 + δ) * (η + 2 * r + 2 / ρ * η + 12 * Real.sqrt γ) := by
    refine (norm_G_apply_le F hδ γ ℓ' _).trans ?_
    have hf : ‖(P.rep ℓ'.n ℓ'.m).f (F.u ℓ.n ℓ.k)‖ ≤ η + 2 * r := by
      have e1 : (P.rep ℓ'.n ℓ'.m).f (F.u ℓ.n ℓ.k) = (P.base ℓ'.n).f (F.u ℓ.n ℓ.k) +
          ((P.rep ℓ'.n ℓ'.m).f - (P.base ℓ'.n).f) (F.u ℓ.n ℓ.k) := by simp
      rw [e1]
      have i1 := F.base_f_u ℓ.n ℓ.k hk ℓ'.n hlt.le
      have i2 := N.norm_apply_le_dual_mul ((P.rep ℓ'.n ℓ'.m).f - (P.base ℓ'.n).f)
        (F.u ℓ.n ℓ.k)
      have i5 : N.dual ((P.rep ℓ'.n ℓ'.m).f - (P.base ℓ'.n).f) * N (F.u ℓ.n ℓ.k) ≤ r * 2 :=
        mul_le_mul (dual_rep_f_sub_lt hℓ'.1).le (norm_u_le F hk) (N.nonneg _) hC.r_pos.le
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ η + 2 * r := by linarith
    have hv : ‖F.v ℓ'.n ℓ'.k (F.u ℓ.n ℓ.k)‖ ≤ η :=
      F.v_u_ne ℓ.n ℓ.k hk ℓ'.n ℓ'.k hk' (fun h => by simp only [Prod.mk.injEq] at h; omega)
    have he' : ‖F.e' ℓ'.n ℓ'.m ℓ'.j (F.u ℓ.n ℓ.k)‖ ≤ 6 := by
      refine (N.norm_apply_le_dual_mul _ _).trans ?_
      have := mul_le_mul (F.dual_e' _ _ _ hℓ'.2.2) (norm_u_le F hk) (N.nonneg _) (by norm_num)
      linarith
    have i6 : ‖P.β γ ℓ'.n ℓ'.m‖ * ‖F.v ℓ'.n ℓ'.k (F.u ℓ.n ℓ.k)‖ ≤ 2 / ρ * η :=
      mul_le_mul (norm_β_le hρ hγ0 hγ1 hℓ'.1) hv (norm_nonneg _) (by positivity)
    have i7 : Real.sqrt γ * ‖(P.rep ℓ'.n ℓ'.m).c‖ * ‖F.e' ℓ'.n ℓ'.m ℓ'.j (F.u ℓ.n ℓ.k)‖ ≤
        Real.sqrt γ * 2 * 6 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (norm_c_le (P.rep_isParam _ _)) hsq) he'
        (norm_nonneg _) (by positivity)
    exact mul_le_mul hA'.2 (by linarith) (by positivity) (by linarith)
  have i8 := mul_le_mul_of_nonneg_left h3 hsq
  calc _ ≤ _ := h0
    _ ≤ (1 + δ) * ((1 + 11 / 10 * δ) * τ * (1 - ρ) +
          ((1 + δ) * (η + 2 * r + 2 / ρ * η + 12 * Real.sqrt γ) +
            (1 + 11 / 10 * δ) * N (K (F.u ℓ.n ℓ.k))) +
          Real.sqrt γ * ((1 + 11 / 10 * δ) * τ * 3)) :=
        mul_le_mul hA.2 (by linarith) (by positivity) (by linarith)
    _ = _ := by ring
theorem norm_G_T_Y_le_of_gt (hC : Choice θ s ρ δ γ r κ d η ξ) {c : 𝕜} (hc : ‖c‖ ≤ 1)
    {K : X →L[𝕜] X} {τ : ℝ} (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ τ)
    {ℓ ℓ' : LiftPart0} (hℓ : F.Valid ℓ) (hℓ' : F.Valid ℓ') (hgt : ℓ.n < ℓ'.n) :
    ‖F.G δ γ ℓ' ((c • ContinuousLinearMap.id 𝕜 X + K) (F.Y δ γ ℓ))‖ ≤
      (1 + δ) * ((1 - ρ) * (τ * (1 + 11 / 10 * δ)) +
        2 / ρ * ((1 + δ) * (2 * η + 2 * r + 6 * Real.sqrt γ)) +
          6 * Real.sqrt γ * (τ * (1 + 11 / 10 * δ))) +
      (1 + δ) * (2 / ρ * ((1 + 11 / 10 * δ) * N.dual ((F.v ℓ'.n ℓ'.k).comp K))) := by
  set T := c • ContinuousLinearMap.id 𝕜 X + K with hTdef
  set y := F.Y δ γ ℓ with hydef
  have hδ := hC.δ_pos.le
  have hρ := hC.ρ_pos
  have hγ0 := hC.γ_pos.le
  have hγ1 : γ ≤ 1 := by linarith [γ_le hC, δ_le hC]
  have hτ : 0 ≤ τ := (N.opNorm_nonneg _).trans hT
  have hA := A_rep_mem (P := P) hδ ℓ.n ℓ.m
  have hA' := A_rep_mem (P := P) hδ ℓ'.n ℓ'.m
  have hgood' := P.rep_good _ _ hℓ'.1
  have hk : ℓ.k ∈ F.R ℓ.n := F.Ra_subset _ _ hℓ.2.1
  have hk' : ℓ'.k ∈ F.R ℓ'.n := F.Ra_subset _ _ hℓ'.2.1
  have hsq := Real.sqrt_nonneg γ
  have hy : N y ≤ 1 + 11 / 10 * δ := F.norm_Y_le hC hℓ
  have hTy : N (T y) ≤ τ * (1 + 11 / 10 * δ) :=
    (N.le_opNorm T y).trans (mul_le_mul hT hy (N.nonneg _) hτ)
  have h0 := norm_G_apply_le F hδ γ ℓ' (T y)
  have h1 : ‖(P.rep ℓ'.n ℓ'.m).f (T y)‖ ≤ (1 - ρ) * (τ * (1 + 11 / 10 * δ)) :=
    (N.norm_apply_le_dual_mul _ _).trans
      (mul_le_mul hgood'.2.2.1 hTy (N.nonneg _) (by linarith [ρ_le_eighth hC]))
  have h2 : ‖F.v ℓ'.n ℓ'.k (T y)‖ ≤
      ‖F.v ℓ'.n ℓ'.k y‖ + (1 + 11 / 10 * δ) * N.dual ((F.v ℓ'.n ℓ'.k).comp K) := by
    refine (norm_apply_T_le hc K _ y).trans (add_le_add le_rfl ?_)
    have := N.norm_apply_le_dual_mul ((F.v ℓ'.n ℓ'.k).comp K) y
    simp only [ContinuousLinearMap.comp_apply] at this
    calc _ ≤ _ := this
      _ ≤ N.dual ((F.v ℓ'.n ℓ'.k).comp K) * (1 + 11 / 10 * δ) :=
          mul_le_mul_of_nonneg_left hy (N.dual.nonneg _)
      _ = _ := by ring
  have h3 : ‖F.v ℓ'.n ℓ'.k y‖ ≤ (1 + δ) * (2 * η + 2 * r + 6 * Real.sqrt γ) := by
    refine (norm_apply_Y_le F hδ γ ℓ _).trans ?_
    have hx : ‖F.v ℓ'.n ℓ'.k (P.rep ℓ.n ℓ.m).x‖ ≤ η + 2 * r := by
      have e1 : F.v ℓ'.n ℓ'.k (P.rep ℓ.n ℓ.m).x = F.v ℓ'.n ℓ'.k (P.base ℓ.n).x +
          F.v ℓ'.n ℓ'.k ((P.rep ℓ.n ℓ.m).x - (P.base ℓ.n).x) := by
        rw [map_sub]
        ring
      rw [e1]
      have i1 := F.v_base_x ℓ'.n ℓ'.k hk' ℓ.n hgt.le
      have i2 := N.norm_apply_le_dual_mul (F.v ℓ'.n ℓ'.k) ((P.rep ℓ.n ℓ.m).x - (P.base ℓ.n).x)
      have i5 : N.dual (F.v ℓ'.n ℓ'.k) * N ((P.rep ℓ.n ℓ.m).x - (P.base ℓ.n).x) ≤ 2 * r :=
        mul_le_mul (dual_v_le F hk') (norm_rep_x_sub_lt hℓ.1).le (N.nonneg _) (by norm_num)
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ η + 2 * r := by linarith
    have hu : ‖F.v ℓ'.n ℓ'.k (F.u ℓ.n ℓ.k)‖ ≤ η :=
      F.v_u_ne ℓ.n ℓ.k hk ℓ'.n ℓ'.k hk' (fun h => by simp only [Prod.mk.injEq] at h; omega)
    have he : ‖F.v ℓ'.n ℓ'.k (F.e ℓ.n ℓ.m ℓ.j)‖ ≤ 6 := by
      refine (N.norm_apply_le_dual_mul _ _).trans ?_
      have := mul_le_mul (dual_v_le F hk') (F.norm_e _ _ _ hℓ.2.2) (N.nonneg _) (by norm_num)
      linarith
    have i6 := mul_le_mul_of_nonneg_left he hsq
    exact mul_le_mul hA.2 (by linarith) (by positivity) (by linarith)
  have h4 : ‖F.e' ℓ'.n ℓ'.m ℓ'.j (T y)‖ ≤ 3 * (τ * (1 + 11 / 10 * δ)) :=
    (N.norm_apply_le_dual_mul _ _).trans
      (mul_le_mul (F.dual_e' _ _ _ hℓ'.2.2) hTy (N.nonneg _) (by norm_num))
  have i7 : ‖P.β γ ℓ'.n ℓ'.m‖ * ‖F.v ℓ'.n ℓ'.k (T y)‖ ≤
      2 / ρ * ((1 + δ) * (2 * η + 2 * r + 6 * Real.sqrt γ) +
        (1 + 11 / 10 * δ) * N.dual ((F.v ℓ'.n ℓ'.k).comp K)) :=
    mul_le_mul (norm_β_le hρ hγ0 hγ1 hℓ'.1) (by linarith) (norm_nonneg _) (by positivity)
  have i8 : Real.sqrt γ * ‖(P.rep ℓ'.n ℓ'.m).c‖ * ‖F.e' ℓ'.n ℓ'.m ℓ'.j (T y)‖ ≤
      Real.sqrt γ * 2 * (3 * (τ * (1 + 11 / 10 * δ))) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (norm_c_le (P.rep_isParam _ _)) hsq) h4
      (norm_nonneg _) (by positivity)
  calc _ ≤ _ := h0
    _ ≤ (1 + δ) * ((1 - ρ) * (τ * (1 + 11 / 10 * δ)) +
          2 / ρ * ((1 + δ) * (2 * η + 2 * r + 6 * Real.sqrt γ) +
            (1 + 11 / 10 * δ) * N.dual ((F.v ℓ'.n ℓ'.k).comp K)) +
          Real.sqrt γ * 2 * (3 * (τ * (1 + 11 / 10 * δ)))) :=
        mul_le_mul hA'.2 (by linarith) (by positivity) (by linarith)
    _ = _ := by ring
def Kterms (K : X →L[𝕜] X) (ℓ ℓ' : LiftPart0) : ℝ :=
  N (K (F.u ℓ.n ℓ.k)) + N (K (F.e ℓ.n ℓ.m ℓ.j)) + N.dual ((F.v ℓ'.n ℓ'.k).comp K) +
    N.dual ((F.e' ℓ'.n ℓ'.m ℓ'.j).comp K)
theorem Kterms_nonneg (K : X →L[𝕜] X) (ℓ ℓ' : LiftPart0) : 0 ≤ Kterms F K ℓ ℓ' := by
  have := N.nonneg (K (F.u ℓ.n ℓ.k))
  have := N.nonneg (K (F.e ℓ.n ℓ.m ℓ.j))
  have := N.dual.nonneg ((F.v ℓ'.n ℓ'.k).comp K)
  have := N.dual.nonneg ((F.e' ℓ'.n ℓ'.m ℓ'.j).comp K)
  rw [Kterms]
  linarith
theorem tendsto_Kterms {K : X →L[𝕜] X} (hK : IsCompactOperator K) {ℓ ℓ' : ℕ → LiftPart0}
    (hℓ : ∀ i, F.Valid (ℓ i)) (hℓ' : ∀ i, F.Valid (ℓ' i))
    (hn : Tendsto (fun i => (ℓ i).n) atTop atTop) (hn' : Tendsto (fun i => (ℓ' i).n) atTop atTop) :
    Tendsto (fun i => Kterms F K (ℓ i) (ℓ' i)) atTop (𝓝 0) := by
  obtain ⟨h1, h2, -, -⟩ := F.tendsto_K_terms hK hℓ hn
  obtain ⟨-, -, h3, h4⟩ := F.tendsto_K_terms hK hℓ' hn'
  have := ((h1.add h2).add h3).add h4
  simp only [add_zero] at this
  exact this
theorem coef_self (γ : ℝ) (ℓ : LiftPart0) : ℓ.coef γ ℓ = 1 := by
  simp [LiftPart0.coef]
theorem abs_coef_le_of_ne {γ : ℝ} (hγ : 0 ≤ γ) {ℓ ℓ' : LiftPart0} (hk : ℓ.k ≠ ℓ'.k) :
    |ℓ.coef γ ℓ'| ≤ γ := by
  rw [LiftPart0.coef, ite_eq_rightPart0 hk, zero_add]
  split_ifs <;> simp [abs_of_nonneg hγ, hγ]
theorem coef_mem_of_ne {γ : ℝ} (hγ : 0 ≤ γ) {ℓ ℓ' : LiftPart0} (hn : ℓ.n = ℓ'.n) (hk : ℓ.k = ℓ'.k)
    (hne : ℓ ≠ ℓ') : 1 - 2 * γ ≤ ℓ.coef γ ℓ' ∧ ℓ.coef γ ℓ' ≤ 1 - γ := by
  rw [LiftPart0.coef, ite_eq_leftPart0 hk]
  by_cases hmj : ℓ.m = ℓ'.m ∧ ℓ.j = ℓ'.j
  · rw [ite_eq_leftPart0 hmj]
    have hσ : ℓ.σ ≠ ℓ'.σ := by
      intro hσ
      apply hne
      obtain ⟨n, m, k, j, σ⟩ := ℓ
      obtain ⟨n', m', k', j', σ'⟩ := ℓ'
      simp only at hn hk hmj hσ
      obtain ⟨rfl, rfl⟩ := hmj
      subst hn hk hσ
      rfl
    rw [ite_eq_rightPart0 hσ]
    constructor <;> linarith
  · rw [ite_eq_rightPart0 hmj]
    constructor <;> linarith
theorem norm_G_T_Y_le_of_compare (hC : Choice θ s ρ δ γ r κ d η ξ)
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {ℓ ℓ' : LiftPart0} (hℓ : F.Valid ℓ)
    (hℓ' : F.Valid ℓ') (hn : ℓ.n = ℓ'.n) {c : 𝕜} {K : X →L[𝕜] X} (hK : IsCompactOperator K)
    (hc : ‖c‖ ≤ 1) (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ 2) {p : ParamPart0 𝕜 X}
    (hp : p = P.rep ℓ.n ℓ.m ∨ p = P.rep ℓ'.n ℓ'.m) :
    ‖F.G δ γ ℓ' ((c • ContinuousLinearMap.id 𝕜 X + K) (F.Y δ γ ℓ))‖ ≤
      ParamPart0.A N δ (P.rep ℓ.n ℓ.m) * ParamPart0.A N δ (P.rep ℓ'.n ℓ'.m) *
        (|ℓ.coef γ ℓ'| * ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ +
          |1 - ℓ.coef γ ℓ'| * ‖p.f ((c • ContinuousLinearMap.id 𝕜 X + K) p.x)‖) +
      ParamPart0.A N δ (P.rep ℓ.n ℓ.m) * ParamPart0.A N δ (P.rep ℓ'.n ℓ'.m) *
        (14 * η / ρ + (if ℓ.m = ℓ'.m then 0 else 21 * r / ρ) + 10 / ρ * Kterms F K ℓ ℓ') := by
  have hδ := hC.δ_pos.le
  have hAA : 0 ≤ ParamPart0.A N δ (P.rep ℓ.n ℓ.m) * ParamPart0.A N δ (P.rep ℓ'.n ℓ'.m) :=
    mul_nonneg (A_rep_nonneg hδ _ _) (A_rep_nonneg hδ _ _)
  have h := F.compare hC hz1 hzK hℓ hℓ' hn hK hc hT hp
  refine (norm_le_insert' _ _).trans (add_le_add ?_ h)
  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hAA]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (le_of_eq ?_)) hAA
  rw [norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
omit F in
theorem ite_le (hC : Choice θ s ρ δ γ r κ d η ξ) (P : Prop) [Decidable P] :
    0 ≤ (if P then (0 : ℝ) else 21 * r / ρ) ∧ (if P then (0 : ℝ) else 21 * r / ρ) ≤ 21 * r / ρ := by
  have := hC.r_pos
  have := hC.ρ_pos
  have h : 0 ≤ 21 * r / ρ := by positivity
  split_ifs
  · exact ⟨le_rfl, h⟩
  · exact ⟨h, le_rfl⟩
omit F in
theorem norm_f_T_x_le (hC : Choice θ s ρ δ γ r κ d η ξ) {T : X →L[𝕜] X} {τ : ℝ}
    (hT : N.opNorm T ≤ τ) {p : ParamPart0 𝕜 X} (hp : p.IsGood N ρ) :
    ‖p.f (T p.x)‖ ≤ (1 - ρ) ^ 2 * τ := by
  have hτ0 : 0 ≤ τ := (N.opNorm_nonneg _).trans hT
  refine (norm_apply_apply_le N _ T _).trans ?_
  have h1 : N.opNorm T * N p.x ≤ τ * (1 - ρ) := mul_le_mul hT hp.2.1 (N.nonneg _) hτ0
  have h2 := mul_le_mul hp.2.2.1 h1 (mul_nonneg (N.opNorm_nonneg _) (N.nonneg _))
    (by linarith [ρ_le_eighth hC])
  calc _ ≤ (1 - ρ) * (τ * (1 - ρ)) := h2
    _ = _ := by ring
theorem norm_G_T_Y_le_of_ne (hC : Choice θ s ρ δ γ r κ d η ξ)
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0)
    (hzN : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T) {ℓ ℓ' : LiftPart0} (hℓ : F.Valid ℓ)
    (hℓ' : F.Valid ℓ') (hn : ℓ.n = ℓ'.n) (hk : ℓ.k ≠ ℓ'.k) {c : 𝕜} {K : X →L[𝕜] X}
    (hK : IsCompactOperator K) (hc : ‖c‖ ≤ 1) {τ : ℝ}
    (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ τ) (hτ : τ ≤ 2) :
    ‖F.G δ γ ℓ' ((c • ContinuousLinearMap.id 𝕜 X + K) (F.Y δ γ ℓ))‖ ≤
      (1 + δ) ^ 2 * (3 * γ * τ + (1 + γ) * (1 - ρ) ^ 2 * τ + 14 * η / ρ + 21 * r / ρ) +
      (1 + δ) ^ 2 * (10 / ρ * Kterms F K ℓ ℓ') := by
  have hδ := hC.δ_pos.le
  have hρ := hC.ρ_pos
  have hγ0 := hC.γ_pos.le
  have hτ0 : 0 ≤ τ := (N.opNorm_nonneg _).trans hT
  have h := norm_G_T_Y_le_of_compare F hC hz1 hzK hℓ hℓ' hn hK hc (hT.trans hτ)
    (p := P.rep ℓ.n ℓ.m) (Or.inl rfl)
  have hA := A_rep_mem (P := P) hδ ℓ.n ℓ.m
  have hA' := A_rep_mem (P := P) hδ ℓ'.n ℓ'.m
  have hAA : ParamPart0.A N δ (P.rep ℓ.n ℓ.m) * ParamPart0.A N δ (P.rep ℓ'.n ℓ'.m) ≤ (1 + δ) ^ 2 := by
    rw [sq]
    exact mul_le_mul hA.2 hA'.2 (by linarith) (by linarith)
  have hcoef := abs_coef_le_of_ne hγ0 hk (ℓ := ℓ) (ℓ' := ℓ')
  have h1coef : |1 - ℓ.coef γ ℓ'| ≤ 1 + γ := by
    rw [abs_le] at hcoef ⊢
    constructor <;> linarith
  have hW := (norm_W_le hzN (P.rep_isParam ℓ.n ℓ.m) (c • ContinuousLinearMap.id 𝕜 X + K)).trans
    (mul_le_mul_of_nonneg_left hT (by norm_num : (0 : ℝ) ≤ 3))
  have hf := norm_f_T_x_le hC hT (P.rep_good _ _ hℓ.1)
  have i1 := mul_le_mul hcoef hW (norm_nonneg _) hγ0
  have i2 := mul_le_mul h1coef hf (norm_nonneg _) (by linarith)
  have i3 := mul_le_mul hAA (add_le_add i1 i2) (by positivity) (by positivity)
  have hite := ite_le hC (ℓ.m = ℓ'.m)
  have hKt := Kterms_nonneg F K ℓ ℓ'
  have i4 := mul_le_mul hAA
    (by linarith : 14 * η / ρ + (if ℓ.m = ℓ'.m then 0 else 21 * r / ρ) +
      10 / ρ * Kterms F K ℓ ℓ' ≤ 14 * η / ρ + 21 * r / ρ + 10 / ρ * Kterms F K ℓ ℓ')
    (by
      have h14 : 0 ≤ 14 * η / ρ := by have := hC.η_pos; positivity
      have h10 : 0 ≤ 10 / ρ * Kterms F K ℓ ℓ' := mul_nonneg (by positivity) hKt
      linarith [hite.1]) (by positivity)
  calc _ ≤ _ := h
    _ ≤ _ := add_le_add i3 i4
    _ = _ := by ring
theorem norm_G_T_Y_le_of_pos (hC : Choice θ s ρ δ γ r κ d η ξ)
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0)
    (hzN : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T) {ℓ ℓ' : LiftPart0} (hℓ : F.Valid ℓ)
    (hℓ' : F.Valid ℓ') (hn : ℓ.n = ℓ'.n) (hk : ℓ.k = ℓ'.k) (hne : ℓ ≠ ℓ') {c : 𝕜}
    {K : X →L[𝕜] X} (hK : IsCompactOperator K) (hc : ‖c‖ ≤ 1)
    (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤
      (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ))
    (hT' : (F.newNorm δ γ).opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ Real.exp (2 * ξ)) :
    ‖F.G δ γ ℓ' ((c • ContinuousLinearMap.id 𝕜 X + K) (F.Y δ γ ℓ))‖ ≤
      Real.exp (2 * ξ) - γ * ρ + (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
        ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ))) +
      (1 + δ) ^ 2 * (14 * η / ρ + 21 * r / ρ) + (1 + δ) ^ 2 * (10 / ρ * Kterms F K ℓ ℓ') := by
  have hδ := hC.δ_pos.le
  have hρ := hC.ρ_pos
  have hγ0 := hC.γ_pos.le
  have hγ1 := γ_le hC
  have hδ1 := δ_le hC
  have hE0 := (Real.exp_pos (2 * ξ)).le
  have hτ0 : 0 ≤ (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) := by positivity
  have hτ2 : (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) ≤ 2 := by
    have := τ_le hC
    linarith
  obtain ⟨ht1, ht2⟩ := coef_mem_of_ne hγ0 hn hk hne
  obtain ⟨p, hp, hpA⟩ : ∃ p, (p = P.rep ℓ.n ℓ.m ∨ p = P.rep ℓ'.n ℓ'.m) ∧
      ParamPart0.A N δ (P.rep ℓ.n ℓ.m) * ParamPart0.A N δ (P.rep ℓ'.n ℓ'.m) ≤ ParamPart0.A N δ p ^ 2 := by
    have h0 := A_rep_nonneg (P := P) hδ ℓ.n ℓ.m
    have h0' := A_rep_nonneg (P := P) hδ ℓ'.n ℓ'.m
    rcases le_total (ParamPart0.A N δ (P.rep ℓ'.n ℓ'.m)) (ParamPart0.A N δ (P.rep ℓ.n ℓ.m)) with h | h
    · exact ⟨_, Or.inl rfl, by rw [sq]; exact mul_le_mul_of_nonneg_left h h0⟩
    · exact ⟨_, Or.inr rfl, by rw [sq]; exact mul_le_mul_of_nonneg_right h h0'⟩
  have hpgood : p.IsGood N ρ := by
    rcases hp with rfl | rfl
    · exact P.rep_good _ _ hℓ.1
    · exact P.rep_good _ _ hℓ'.1
  have hpA' : 1 + 9 / 10 * δ ≤ ParamPart0.A N δ p ∧ ParamPart0.A N δ p ≤ 1 + δ := by
    rcases hp with rfl | rfl <;> exact A_rep_mem hδ _ _
  have hA2 : ParamPart0.A N δ p ^ 2 ≤ (1 + δ) ^ 2 := pow_le_pow_left₀ (by linarith) hpA'.2 2
  have hA20 : 0 < ParamPart0.A N δ p ^ 2 := by
    have : 0 < ParamPart0.A N δ p := by linarith
    positivity
  have h := norm_G_T_Y_le_of_compare F hC hz1 hzK hℓ hℓ' hn hK hc (hT.trans hτ2) hp
  rw [abs_of_nonneg (by linarith : 0 ≤ ℓ.coef γ ℓ'),
    abs_of_nonneg (by linarith : 0 ≤ 1 - ℓ.coef γ ℓ')] at h
  have hW := F.gain hC hzN (F.newNorm δ γ) (fun ℓ hℓ => F.newNorm_Y_le_one hC hℓ)
    (fun ℓ hℓ => F.dual_newNorm_G_le_one hC hℓ) hpgood (c • ContinuousLinearMap.id 𝕜 X + K)
  have herr0 : 0 ≤ 6 * η / ρ + 3 * d := by
    have := hC.η_pos
    have := hC.d_pos
    positivity
  have hW' : ParamPart0.A N δ p ^ 2 * ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ ≤
      Real.exp (2 * ξ) + (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
        ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ))) := by
    have i1 : (ParamPart0.A N δ p ^ 2)⁻¹ * (F.newNorm δ γ).opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤
        (ParamPart0.A N δ p ^ 2)⁻¹ * Real.exp (2 * ξ) :=
      mul_le_mul_of_nonneg_left hT' (inv_nonneg.2 hA20.le)
    have i2 : (6 * η / ρ + 3 * d) * (N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) +
        (F.newNorm δ γ).opNorm (c • ContinuousLinearMap.id 𝕜 X + K)) ≤
        (6 * η / ρ + 3 * d) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hT hT') herr0
    have i3 := mul_le_mul_of_nonneg_left (hW.trans (add_le_add i1 i2)) hA20.le
    have i4 : ParamPart0.A N δ p ^ 2 * ((ParamPart0.A N δ p ^ 2)⁻¹ * Real.exp (2 * ξ)) =
        Real.exp (2 * ξ) := by
      rw [← mul_assoc, mul_inv_cancel₀ hA20.ne', one_mul]
    have i5 := mul_le_mul_of_nonneg_right hA2 (mul_nonneg herr0 (by positivity :
      (0 : ℝ) ≤ (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)))
    rw [mul_add, i4] at i3
    linarith
  have hf := norm_f_T_x_le hC hT hpgood
  set t := ℓ.coef γ ℓ' with htdef
  have hAA0 : 0 ≤ ParamPart0.A N δ (P.rep ℓ.n ℓ.m) * ParamPart0.A N δ (P.rep ℓ'.n ℓ'.m) :=
    mul_nonneg (A_rep_nonneg hδ _ _) (A_rep_nonneg hδ _ _)
  have hAA := hpA.trans hA2
  have j1 : ParamPart0.A N δ (P.rep ℓ.n ℓ.m) * ParamPart0.A N δ (P.rep ℓ'.n ℓ'.m) *
      (t * ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖) ≤
      t * (Real.exp (2 * ξ) + (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
        ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)))) := by
    have := mul_le_mul_of_nonneg_right hpA
      (norm_nonneg (p.W z (c • ContinuousLinearMap.id 𝕜 X + K)))
    have := mul_le_mul_of_nonneg_left (this.trans hW') (by linarith : 0 ≤ t)
    calc _ = t * (ParamPart0.A N δ (P.rep ℓ.n ℓ.m) * ParamPart0.A N δ (P.rep ℓ'.n ℓ'.m) *
          ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖) := by ring
      _ ≤ _ := this
  have j2 : ParamPart0.A N δ (P.rep ℓ.n ℓ.m) * ParamPart0.A N δ (P.rep ℓ'.n ℓ'.m) *
      ((1 - t) * ‖p.f ((c • ContinuousLinearMap.id 𝕜 X + K) p.x)‖) ≤
      (1 - t) * ((1 + δ) ^ 2 * ((1 - ρ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)))) := by
    have := mul_le_mul hAA hf (norm_nonneg _) (by positivity)
    have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 1 - t)
    calc _ = (1 - t) * (ParamPart0.A N δ (P.rep ℓ.n ℓ.m) * ParamPart0.A N δ (P.rep ℓ'.n ℓ'.m) *
          ‖p.f ((c • ContinuousLinearMap.id 𝕜 X + K) p.x)‖) := by ring
      _ ≤ _ := this
  have hite := ite_le hC (ℓ.m = ℓ'.m)
  have hKt := Kterms_nonneg F K ℓ ℓ'
  have j3 := mul_le_mul hAA
    (by linarith : 14 * η / ρ + (if ℓ.m = ℓ'.m then 0 else 21 * r / ρ) +
      10 / ρ * Kterms F K ℓ ℓ' ≤ 14 * η / ρ + 21 * r / ρ + 10 / ρ * Kterms F K ℓ ℓ')
    (by
      have h14 : 0 ≤ 14 * η / ρ := by have := hC.η_pos; positivity
      have h10 : 0 ≤ 10 / ρ * Kterms F K ℓ ℓ' := mul_nonneg (by positivity) hKt
      linarith [hite.1]) (by positivity)
  have hpos := pos_le hC ht1 ht2
  have j4 : ParamPart0.A N δ (P.rep ℓ.n ℓ.m) * ParamPart0.A N δ (P.rep ℓ'.n ℓ'.m) *
      (t * ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ +
        (1 - t) * ‖p.f ((c • ContinuousLinearMap.id 𝕜 X + K) p.x)‖) =
      ParamPart0.A N δ (P.rep ℓ.n ℓ.m) * ParamPart0.A N δ (P.rep ℓ'.n ℓ'.m) *
        (t * ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖) +
      ParamPart0.A N δ (P.rep ℓ.n ℓ.m) * ParamPart0.A N δ (P.rep ℓ'.n ℓ'.m) *
        ((1 - t) * ‖p.f ((c • ContinuousLinearMap.id 𝕜 X + K) p.x)‖) := by ring
  have j5 : (1 + δ) ^ 2 * (14 * η / ρ + 21 * r / ρ + 10 / ρ * Kterms F K ℓ ℓ') =
      (1 + δ) ^ 2 * (14 * η / ρ + 21 * r / ρ) + (1 + δ) ^ 2 * (10 / ρ * Kterms F K ℓ ℓ') := by
    ring
  linarith
theorem norm_G_T_Y_le_of_eq (hC : Choice θ s ρ δ γ r κ d η ξ)
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {ℓ : LiftPart0} (hℓ : F.Valid ℓ)
    {c : 𝕜} {K : X →L[𝕜] X} (hK : IsCompactOperator K) (hc : ‖c‖ ≤ 1)
    (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ 2) :
    ‖F.G δ γ ℓ ((c • ContinuousLinearMap.id 𝕜 X + K) (F.Y δ γ ℓ))‖ ≤
      ParamPart0.A N δ (P.rep ℓ.n ℓ.m) ^ 2 *
          ‖(P.rep ℓ.n ℓ.m).W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ +
        ParamPart0.A N δ (P.rep ℓ.n ℓ.m) ^ 2 * (14 * η / ρ + 10 / ρ * Kterms F K ℓ ℓ) := by
  have h := norm_G_T_Y_le_of_compare F hC hz1 hzK hℓ hℓ rfl hK hc hT
    (p := P.rep ℓ.n ℓ.m) (Or.inl rfl)
  rw [coef_self, abs_one, sub_self, abs_zero, ite_eq_leftPart0 rfl] at h
  calc _ ≤ _ := h
    _ = _ := by ring
theorem conv_comp {p : ℕ → ParamPart0 𝕜 X} {q : ParamPart0 𝕜 X} (h : ParamPart0.Conv p q) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : ParamPart0.Conv (p ∘ φ) q :=
  ⟨h.1.comp_strictMono hφ, h.2.1.comp_strictMono hφ, h.2.2.comp hφ.tendsto_atTop⟩
theorem conv_shift {p : ℕ → ParamPart0 𝕜 X} {q : ParamPart0 𝕜 X} (h : ParamPart0.Conv p q) (k : ℕ) :
    ParamPart0.Conv (fun i => p (i + k)) q :=
  ⟨h.1.shift k, h.2.1.shift k, (tendsto_add_atTop_iff_nat k).2 h.2.2⟩
end ExclusionPart0
end NormAttainmentPart0
end
section
noncomputable section
open Filter Topology
namespace NormAttainmentPart0
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
theorem EquivNormPart0.opNorm_le_mul_of_le {N M : EquivNormPart0 𝕜 X} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h₁ : ∀ x, N x ≤ a * M x) (h₂ : ∀ x, M x ≤ b * N x) (T : X →L[𝕜] X) :
    N.opNorm T ≤ a * b * M.opNorm T := by
  refine N.opNorm_le (mul_nonneg (mul_nonneg ha hb) (M.opNorm_nonneg T)) fun x => ?_
  calc N (T x) ≤ a * M (T x) := h₁ _
    _ ≤ a * (M.opNorm T * M x) := mul_le_mul_of_nonneg_left (M.le_opNorm T x) ha
    _ ≤ a * (M.opNorm T * (b * N x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h₂ x) (M.opNorm_nonneg T)) ha
    _ = a * b * M.opNorm T * N x := by ring
def Large (ξ : ℝ) (T : X →L[𝕜] X) (y : ℕ → X) (g : ℕ → StrongDual 𝕜 X) : Prop :=
  ∀ ε > 0, ∀ᶠ i in atTop, Real.exp (-(2 * ξ)) - ε ≤ ‖g i (T (y i))‖
theorem Large.comp {ξ : ℝ} {T : X →L[𝕜] X} {y : ℕ → X} {g : ℕ → StrongDual 𝕜 X}
    (h : Large ξ T y g) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Large ξ T (y ∘ φ) (g ∘ φ) := fun ε hε => hφ.eventually (h ε hε)
structure BadOp (J : X →L[𝕜] H) (b a₀ δ ξ : ℝ) (N N' : EquivNormPart0 𝕜 X) (c : 𝕜)
    (K : X →L[𝕜] X) : Prop where
  compact : IsCompactOperator K
  norm_c : ‖c‖ ≤ 1 - 4 * b
  sep : SepCond J b a₀ c K
  opNorm_new : N'.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ Real.exp (2 * ξ)
  opNorm_old :
    N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)
structure Standing {N : EquivNormPart0 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)} {ρ r d η : ℝ}
    {P : PartitionPart0 N ρ r d} (F : FamiliesPart0 N z P η) (J : X →L[𝕜] H)
    (b a₀ θ s δ γ κ ξ : ℝ) : Prop where
  reflexive : IsReflexive 𝕜 X
  scalarPlusCompact : IsScalarPlusCompact 𝕜 X
  choice : Choice θ s ρ δ γ r κ d η ξ
  z_id : z (ContinuousLinearMap.id 𝕜 X) = 1
  z_compact : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0
  norm_z_le : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T
  test₁ : LocalTest₁ N b θ s
  test₂ : LocalTest₂ N J z b a₀ θ s ρ
  drop : Drop N r κ
structure NewCase {N : EquivNormPart0 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)} {ρ r d η : ℝ}
    {P : PartitionPart0 N ρ r d} (F : FamiliesPart0 N z P η) (θ δ γ ξ : ℝ) (T : X →L[𝕜] X)
    (ℓ ℓ' : ℕ → LiftPart0) : Prop where
  valid : ∀ i, F.Valid (ℓ i)
  valid' : ∀ i, F.Valid (ℓ' i)
  weak : ∃ y₀, WeakTendsto 𝕜 (fun i => F.Y δ γ (ℓ i)) y₀ ∧ N y₀ ≤ 1 - 3 * θ
  large : Large ξ T (fun i => F.Y δ γ (ℓ i)) (fun i => F.G δ γ (ℓ' i))
section
variable {N : EquivNormPart0 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)} {ρ r d η : ℝ}
  {P : PartitionPart0 N ρ r d} {F : FamiliesPart0 N z P η} {J : X →L[𝕜] H}
  {b a₀ θ s δ γ κ ξ : ℝ}
theorem NewCase.comp {T : X →L[𝕜] X} {ℓ ℓ' : ℕ → LiftPart0} (h : NewCase F θ δ γ ξ T ℓ ℓ')
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : NewCase F θ δ γ ξ T (ℓ ∘ φ) (ℓ' ∘ φ) := by
  obtain ⟨hv, hv', ⟨y₀, hy, hy₀⟩, hL⟩ := h
  exact ⟨fun i => hv _, fun i => hv' _, ⟨y₀, hy.comp_strictMono hφ, hy₀⟩,
    hL.comp hφ.tendsto_atTop⟩
theorem BadOp.of_isBadFor (hC : Choice θ s ρ δ γ r κ d η ξ) {M : EquivNormPart0 𝕜 X}
    (hM : dist M (F.newNorm δ γ) < ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hbad : M.IsBadFor J b a₀ c K) : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K := by
  have hnew : (F.newNorm δ γ).opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤
      Real.exp (2 * ξ) := by
    have := EquivNormPart0.opNorm_le_mul_of_le (N := F.newNorm δ γ) (M := M)
      (Real.exp_pos ξ).le (Real.exp_pos ξ).le (fun x => EquivNormPart0.le_exp_mul_of_dist_lt' hM x)
      (fun x => EquivNormPart0.le_exp_mul_of_dist_lt hM x) (c • ContinuousLinearMap.id 𝕜 X + K)
    rw [hbad.opNorm_eq, mul_one, ← Real.exp_add] at this
    rwa [two_mul]
  refine ⟨hbad.isCompactOperator, hbad.norm_le, hbad.sep, hnew, ?_⟩
  have hC1 := hC.one_le_C
  have := EquivNormPart0.opNorm_le_mul_of_le (N := N) (M := F.newNorm δ γ) (by linarith)
    (by linarith) (F.le_newNorm hC) (F.newNorm_le hC) (c • ContinuousLinearMap.id 𝕜 X + K)
  calc _ ≤ _ := this
    _ ≤ (1 + 11 / 10 * δ) * (1 + 11 / 10 * δ) * Real.exp (2 * ξ) :=
        mul_le_mul_of_nonneg_left hnew (by nlinarith)
    _ = _ := by ring
theorem Large.false_of_le {ξ : ℝ} {T : X →L[𝕜] X} {y : ℕ → X} {g : ℕ → StrongDual 𝕜 X}
    (hL : Large ξ T y g) {B : ℝ} (hB : B < Real.exp (-(2 * ξ))) {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hle : ∀ᶠ i in atTop, ‖g i (T (y i))‖ ≤ B + a i) : False := by
  have hε : 0 < (Real.exp (-(2 * ξ)) - B) / 2 := by linarith
  obtain ⟨i, h1, h2, h3⟩ := ((hL _ hε).and (hle.and (ha.eventually (gt_mem_nhds hε)))).exists
  linarith
theorem Large.false_of_forall_le {ξ : ℝ} {T : X →L[𝕜] X} {y : ℕ → X}
    {g : ℕ → StrongDual 𝕜 X} (hL : Large ξ T y g) {B : ℝ} (hB : B < Real.exp (-(2 * ξ)))
    (hle : ∀ i, ‖g i (T (y i))‖ ≤ B) : False :=
  hL.false_of_le hB (a := fun _ => 0) tendsto_const_nhds
    (Eventually.of_forall fun i => by simpa using hle i)
theorem NewCase.extract {T : X →L[𝕜] X} {ℓ ℓ' : ℕ → LiftPart0} (h : NewCase F θ δ γ ξ T ℓ ℓ')
    {p : ℕ → Prop} (hp : ∃ᶠ i in atTop, p i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ i, p (φ i)) ∧ NewCase F θ δ γ ξ T (ℓ ∘ φ) (ℓ' ∘ φ) := by
  obtain ⟨φ, hφ, hpφ⟩ := Filter.extraction_of_frequently_atTop hp
  exact ⟨φ, hφ, hpφ, h.comp hφ⟩
theorem Standing.b_pos (hS : Standing F J b a₀ θ s δ γ κ ξ) : 0 < b := by
  have hC := hS.choice
  by_contra hb
  push Not at hb
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ContinuousLinearMap.id 𝕜 X = 0 := ContinuousLinearMap.ext fun x => by simp [h x]
    have h1 := hS.z_id
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hNx := N.pos_of_ne_zero hx
  have hNy : N ((((N x)⁻¹ : ℝ) : 𝕜) • x) = 1 := by
    rw [N.apply_ofReal_smul (inv_nonneg.2 hNx.le), inv_mul_cancel₀ hNx.ne']
  have hy0 : (((N x)⁻¹ : ℝ) : 𝕜) • x ≠ 0 := fun h => by
    rw [h, map_zero] at hNy
    exact zero_ne_one hNy
  obtain ⟨f, hf, hfy⟩ := N.exists_dual_eq_one hy0
  have hT : ∀ v : X, ((1 : 𝕜) • ContinuousLinearMap.id 𝕜 X + 0) v = v := fun v => by simp
  have hev : ∀ _ : ℕ, 1 - s ≤
      ‖f (((1 : 𝕜) • ContinuousLinearMap.id 𝕜 X + 0) ((((N x)⁻¹ : ℝ) : 𝕜) • x))‖ := fun _ => by
    rw [hT, hfy, hNy, RCLike.ofReal_one, norm_one]
    linarith [hC.s_pos]
  have h := hS.test₁ 1 0 isCompactOperator_zero (by simp)
    ((N.opNorm_le zero_le_one fun v => by rw [hT, one_mul]).trans (by linarith [hC.s_pos]))
    (fun _ => (((N x)⁻¹ : ℝ) : 𝕜) • x) (fun _ => f) ((((N x)⁻¹ : ℝ) : 𝕜) • x) f
    (fun _ => hNy.le) (fun _ => hf.le) (WeakTendsto.const _) (WeakStarTendsto.const f)
    (by rw [hf]; linarith) hev
  rw [hNy] at h
  linarith [hC.θ_pos]
theorem Standing.norm_c_le_one (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) : ‖c‖ ≤ 1 := by
  have := hS.b_pos
  have := hB.norm_c
  linarith
theorem Standing.τ_le_two (hS : Standing F J b a₀ θ s δ γ κ ξ) :
    (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) ≤ 2 := by
  have := ExclusionPart0.τ_le hS.choice
  have := ExclusionPart0.δ_le hS.choice
  linarith
theorem Standing.opNorm_le_one_add (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜}
    {K : X →L[𝕜] X} (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) :
    N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ 1 + s :=
  hB.opNorm_old.trans (ExclusionPart0.τ_le_one_add hS.choice)
theorem Standing.exists_selection [TopologicalSpace.SeparableSpace X]
    (hS : Standing F J b a₀ θ s δ γ κ ξ) {M : EquivNormPart0 𝕜 X} (hM : dist M (F.newNorm δ γ) < ξ)
    {c : 𝕜} {K : X →L[𝕜] X} (hbad : M.IsBadFor J b a₀ c K) :
    ∃ (y : ℕ → X) (g : ℕ → StrongDual 𝕜 X) (y₀ : X),
      (∀ i, (N (y i) ≤ 1 ∧ ∀ h ∈ F.V δ γ, ‖h (y i)‖ ≤ 1) ∨ y i ∈ F.U δ γ) ∧
      (∀ i, N.dual (g i) ≤ 1 ∨ g i ∈ F.V δ γ) ∧ WeakTendsto 𝕜 y y₀ ∧ N y₀ ≤ 1 - 3 * θ ∧
      Large ξ (c • ContinuousLinearMap.id 𝕜 X + K) y g := by
  have hC := hS.choice
  have hB := BadOp.of_isBadFor (F := F) hC hM hbad
  have hc := hS.norm_c_le_one hB
  have hb := hS.b_pos
  have hC1 := hC.one_le_C
  have hCpos : 0 < 1 + 11 / 10 * δ := by linarith
  have heξ := Real.exp_pos ξ
  have hN'M : ∀ f, (F.newNorm δ γ).dual f ≤ Real.exp ξ * M.dual f := fun f =>
    EquivNormPart0.dual_le_of_le heξ.le (fun x => EquivNormPart0.le_exp_mul_of_dist_lt hM x) f
  have hMN' : ∀ f, M.dual f ≤ Real.exp ξ * (F.newNorm δ γ).dual f := fun f =>
    EquivNormPart0.dual_le_of_le heξ.le (fun x => EquivNormPart0.le_exp_mul_of_dist_lt' hM x) f
  have hNN' : ∀ f, N.dual f ≤ (1 + 11 / 10 * δ) * (F.newNorm δ γ).dual f := fun f =>
    EquivNormPart0.dual_le_of_le hCpos.le (fun x => F.newNorm_le hC x) f
  obtain ⟨f, f₀, hf, hff, hf₀, hfT⟩ := hbad.bad
  have hMf : ∀ i, (Real.exp ξ)⁻¹ * M.dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 X + K)) ≤
      (F.newNorm δ γ).dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 X + K)) := fun i => by
    rw [inv_mul_le_iff₀ heξ]
    exact hMN' _
  have hy : ∀ i : ℕ, ∃ v : X, ((N v ≤ 1 ∧ ∀ h ∈ F.V δ γ, ‖h v‖ ≤ 1) ∨ v ∈ F.U δ γ) ∧
      (F.newNorm δ γ).dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 X + K)) -
        1 / ((i : ℝ) + 1) < ‖f i ((c • ContinuousLinearMap.id 𝕜 X + K) v)‖ := fun i => by
    have hlt : (F.newNorm δ γ).dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 X + K)) -
        1 / ((i : ℝ) + 1) <
        (F.newNorm δ γ).dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 X + K)) := by
      have : 0 < 1 / ((i : ℝ) + 1) := by positivity
      linarith
    rcases F.exists_lt_of_lt_dual_newNorm hC hlt with ⟨v, hv1, hv2, hv3⟩ | ⟨v, hv, hv'⟩
    · exact ⟨v, Or.inl ⟨hv1, hv2⟩, hv3⟩
    · exact ⟨v, Or.inr hv, hv'⟩
  choose y hyS hyf using hy
  have hg : ∀ i : ℕ, ∃ w : StrongDual 𝕜 X, (N.dual w ≤ 1 ∨ w ∈ F.V δ γ) ∧
      (Real.exp ξ)⁻¹ * ‖f i ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖ - 1 / ((i : ℝ) + 1) <
        ‖w ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖ := fun i => by
    have h1 : ‖f i ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖ ≤
        Real.exp ξ * F.newNorm δ γ ((c • ContinuousLinearMap.id 𝕜 X + K) (y i)) := by
      refine ((F.newNorm δ γ).norm_apply_le_dual_mul _ _).trans ?_
      have h2 := (hN'M (f i)).trans (mul_le_mul_of_nonneg_left (hf i) heξ.le)
      rw [mul_one] at h2
      exact mul_le_mul_of_nonneg_right h2 ((F.newNorm δ γ).nonneg _)
    have hlt : (Real.exp ξ)⁻¹ * ‖f i ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖ -
        1 / ((i : ℝ) + 1) < F.newNorm δ γ ((c • ContinuousLinearMap.id 𝕜 X + K) (y i)) := by
      have h2 : (Real.exp ξ)⁻¹ * ‖f i ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖ ≤
          F.newNorm δ γ ((c • ContinuousLinearMap.id 𝕜 X + K) (y i)) := by
        rw [inv_mul_le_iff₀ heξ]
        exact h1
      have : 0 < 1 / ((i : ℝ) + 1) := by positivity
      linarith
    rcases F.lt_or_exists_lt_of_lt_newNorm hC hlt with h | ⟨w, hw, hw'⟩
    · obtain ⟨w, hw1, hwx⟩ := N.exists_dual_le_one ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))
      refine ⟨w, Or.inl hw1, ?_⟩
      rw [hwx, RCLike.norm_ofReal, abs_of_nonneg (N.nonneg _)]
      exact h
    · exact ⟨w, Or.inr hw, hw'⟩
  choose g hgS hgf using hg
  have hlow : ∀ i, (Real.exp ξ)⁻¹ * ((Real.exp ξ)⁻¹ *
      M.dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 X + K)) - 1 / ((i : ℝ) + 1)) -
        1 / ((i : ℝ) + 1) ≤ ‖g i ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖ := fun i => by
    have h2 := mul_le_mul_of_nonneg_left (by linarith [hyf i, hMf i] :
      (Real.exp ξ)⁻¹ * M.dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 X + K)) -
        1 / ((i : ℝ) + 1) ≤ ‖f i ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖)
      (inv_nonneg.2 heξ.le)
    linarith [hgf i]
  have h0 : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim1 : Tendsto (fun i => (Real.exp ξ)⁻¹ *
      M.dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 X + K)) - 1 / ((i : ℝ) + 1)) atTop
      (𝓝 (Real.exp (-ξ))) := by
    have := (hfT.const_mul (Real.exp ξ)⁻¹).sub h0
    rwa [show (Real.exp ξ)⁻¹ * 1 - 0 = Real.exp (-ξ) by
      rw [mul_one, sub_zero, Real.exp_neg]] at this
  have hlim2 : Tendsto (fun i => (Real.exp ξ)⁻¹ * ((Real.exp ξ)⁻¹ *
      M.dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 X + K)) - 1 / ((i : ℝ) + 1)) -
        1 / ((i : ℝ) + 1)) atTop (𝓝 (Real.exp (-(2 * ξ)))) := by
    have := (hlim1.const_mul (Real.exp ξ)⁻¹).sub h0
    rwa [show (Real.exp ξ)⁻¹ * Real.exp (-ξ) - 0 = Real.exp (-(2 * ξ)) by
      rw [sub_zero, ← Real.exp_neg, ← Real.exp_add]
      congr 1
      ring] at this
  have hL : Large ξ (c • ContinuousLinearMap.id 𝕜 X + K) y g := fun ε hε =>
    (hlim2.eventually (lt_mem_nhds (by linarith :
      Real.exp (-(2 * ξ)) - ε < Real.exp (-(2 * ξ))))).mono fun i hi => hi.le.trans (hlow i)
  obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.1
    (hlim1.eventually (lt_mem_nhds (ExclusionPart0.selection_lt hC)))
  have hbig : ∀ i ≥ i₀, (1 + 11 / 10 * δ) ^ 2 * Real.exp ξ * (1 - s) ≤
      ‖f i ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖ := fun i hi => by
    linarith [hi₀ i hi, hyf i, hMf i]
  have hyN : ∀ i, N (y i) ≤ 1 + 11 / 10 * δ := fun i => by
    rcases hyS i with h | h
    · linarith [h.1]
    · exact F.forall_U_le hC _ h
  obtain ⟨φ, y₀, hφ, hyφ, -⟩ := exists_weakTendsto_subseq hS.reflexive
    (u := fun i => y (i + i₀)) (C := N.lower⁻¹ * (1 + 11 / 10 * δ)) fun i =>
      (N.norm_le_mul _).trans (mul_le_mul_of_nonneg_left (hyN _) (inv_nonneg.2 N.lower_pos.le))
  have hψ : StrictMono fun i => φ i + i₀ := fun a b hab => Nat.add_lt_add_right (hφ hab) i₀
  have hNf : ∀ i, N.dual (f i) ≤ (1 + 11 / 10 * δ) * Real.exp ξ := fun i => by
    have h2 := (hN'M (f i)).trans (mul_le_mul_of_nonneg_left (hf i) heξ.le)
    rw [mul_one] at h2
    exact (hNN' (f i)).trans (mul_le_mul_of_nonneg_left h2 hCpos.le)
  have hNf₀ : N.dual f₀ ≤ (1 + 11 / 10 * δ) * Real.exp ξ * (1 - b) := by
    have h2 := (hN'M f₀).trans (mul_le_mul_of_nonneg_left hf₀ heξ.le)
    calc N.dual f₀ ≤ (1 + 11 / 10 * δ) * (F.newNorm δ γ).dual f₀ := hNN' f₀
      _ ≤ (1 + 11 / 10 * δ) * (Real.exp ξ * (1 - b)) := mul_le_mul_of_nonneg_left h2 hCpos.le
      _ = _ := by ring
  have hDpos : 0 < (1 + 11 / 10 * δ) * Real.exp ξ := mul_pos hCpos heξ
  have hy1 : ∀ i, N ((((1 + 11 / 10 * δ)⁻¹ : ℝ) : 𝕜) • y (φ i + i₀)) ≤ 1 := fun i => by
    rw [N.apply_ofReal_smul (inv_nonneg.2 hCpos.le), inv_mul_le_iff₀ hCpos, mul_one]
    exact hyN _
  have hg1 : ∀ i, N.dual (((((1 + 11 / 10 * δ) * Real.exp ξ)⁻¹ : ℝ) : 𝕜) • f (φ i + i₀)) ≤ 1 :=
    fun i => by
      rw [N.dual.apply_ofReal_smul (inv_nonneg.2 hDpos.le), inv_mul_le_iff₀ hDpos, mul_one]
      exact hNf _
  have hg₀ : N.dual (((((1 + 11 / 10 * δ) * Real.exp ξ)⁻¹ : ℝ) : 𝕜) • f₀) ≤ 1 - b / 2 := by
    rw [N.dual.apply_ofReal_smul (inv_nonneg.2 hDpos.le), inv_mul_le_iff₀ hDpos]
    calc N.dual f₀ ≤ (1 + 11 / 10 * δ) * Real.exp ξ * (1 - b) := hNf₀
      _ ≤ (1 + 11 / 10 * δ) * Real.exp ξ * (1 - b / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hDpos.le
  have hCne : 1 + 11 / 10 * δ ≠ 0 := hCpos.ne'
  have heξne : Real.exp ξ ≠ 0 := heξ.ne'
  have hev : ∀ i, 1 - s ≤ ‖(((((1 + 11 / 10 * δ) * Real.exp ξ)⁻¹ : ℝ) : 𝕜) • f (φ i + i₀))
      ((c • ContinuousLinearMap.id 𝕜 X + K) ((((1 + 11 / 10 * δ)⁻¹ : ℝ) : 𝕜) • y (φ i + i₀)))‖ :=
    fun i => by
      rw [map_smul, smul_apply, map_smul, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul,
        RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hDpos.le),
        abs_of_nonneg (inv_nonneg.2 hCpos.le)]
      have h1 := hbig (φ i + i₀) (Nat.le_add_left _ _)
      have h2 : ((1 + 11 / 10 * δ) * Real.exp ξ)⁻¹ * ((1 + 11 / 10 * δ)⁻¹ *
          ((1 + 11 / 10 * δ) ^ 2 * Real.exp ξ * (1 - s))) = 1 - s := by
        calc ((1 + 11 / 10 * δ) * Real.exp ξ)⁻¹ * ((1 + 11 / 10 * δ)⁻¹ *
              ((1 + 11 / 10 * δ) ^ 2 * Real.exp ξ * (1 - s))) =
            (((1 + 11 / 10 * δ) * Real.exp ξ)⁻¹ * ((1 + 11 / 10 * δ) * Real.exp ξ)) *
              (((1 + 11 / 10 * δ)⁻¹ * (1 + 11 / 10 * δ)) * (1 - s)) := by ring
          _ = 1 - s := by rw [inv_mul_cancel₀ hDpos.ne', inv_mul_cancel₀ hCne, one_mul, one_mul]
      calc 1 - s = _ := h2.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hCpos.le)) (inv_nonneg.2 hDpos.le)
  have h₁ := hS.test₁ c K hB.compact hc (hS.opNorm_le_one_add hB) _ _ _ _ hy1 hg1
    (hyφ.const_smul _) ((hff.comp_strictMono hψ).const_smul _) hg₀ hev
  have hy₀ : N y₀ ≤ 1 - 3 * θ := by
    rw [N.apply_ofReal_smul (inv_nonneg.2 hCpos.le), inv_mul_le_iff₀ hCpos] at h₁
    exact h₁.trans (ExclusionPart0.selection_le hC)
  exact ⟨fun i => y (φ i + i₀), fun i => g (φ i + i₀), y₀, fun i => hyS _, fun i => hgS _,
    hyφ, hy₀, hL.comp hψ.tendsto_atTop⟩
theorem Standing.not_large_old_aux [TopologicalSpace.SeparableSpace X]
    (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {y : ℕ → X} {g : ℕ → StrongDual 𝕜 X}
    {y₀ : X} (hy : ∀ i, N (y i) ≤ 1) (hg : ∀ i, N.dual (g i) ≤ 1) (hyy : WeakTendsto 𝕜 y y₀)
    (hy₀ : N y₀ ≤ 1 - 3 * θ)
    (hL : ∀ ε > 0, ∀ᶠ i in atTop, (1 + 11 / 10 * δ)⁻¹ * Real.exp (-(2 * ξ)) - ε ≤
      ‖g i ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖) : False := by
  have hC := hS.choice
  have hδ := hC.δ_pos.le
  have hgy : ∀ i, ‖g i (y i)‖ ≤ 1 := fun i => by
    have h1 := N.norm_apply_le_dual_mul (g i) (y i)
    have h2 : N.dual (g i) * N (y i) ≤ 1 * 1 :=
      mul_le_mul (hg i) (hy i) (N.nonneg _) zero_le_one
    linarith
  obtain ⟨φ, q, hφ, hqx, hqf, hqa⟩ := ParamPart0.exists_conv_subseq hS.reflexive
    (p := fun i => (⟨y i, g i, g i (y i)⟩ : ParamPart0 𝕜 X)) (C := 1) hy hg hgy
  have hqx' : WeakTendsto 𝕜 (fun i => y (φ i)) q.x := hqx
  have hqf' : WeakStarTendsto (fun i => g (φ i)) q.f := hqf
  have hqa' : Tendsto (fun i => g (φ i) (y (φ i))) atTop (𝓝 q.a) := hqa
  have hx : q.x = y₀ := hqx'.unique (hyy.comp_strictMono hφ)
  have hqP : q.IsParam N :=
    ⟨fun i => y (φ i), fun i => g (φ i), fun i => hy _, fun i => hg _, hqx', hqf', hqa'⟩
  have hW := ParamPart0.tendsto_apply_of_defining hS.scalarPlusCompact hS.z_id hS.z_compact
    (fun i => hg (φ i)) hqx' hqf' hqa' (c • ContinuousLinearMap.id 𝕜 X + K)
  have hWlow : (1 + 11 / 10 * δ)⁻¹ * Real.exp (-(2 * ξ)) ≤
      ‖q.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ :=
    le_of_forall_sub_le fun ε hε =>
      ge_of_tendsto hW.norm (hφ.tendsto_atTop.eventually (hL ε hε))
  have hWs : 1 - s ≤ ‖q.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ :=
    (ExclusionPart0.old_le hC).trans hWlow
  have hqx1 : N q.x ≤ 1 - θ := by
    rw [hx]
    linarith [hC.θ_pos]
  have hgood := hS.test₂ c K hB.compact hB.norm_c hB.sep (hS.opNorm_le_one_add hB) q hqP hqx1 hWs
  have hgain := F.gain hC hS.norm_z_le (F.newNorm δ γ) (fun ℓ hℓ => F.newNorm_Y_le_one hC hℓ)
    (fun ℓ hℓ => F.dual_newNorm_G_le_one hC hℓ) hgood (c • ContinuousLinearMap.id 𝕜 X + K)
  have hA := ParamPart0.A_mem hδ hqP.bounds.1 hqP.bounds.2.1
  have hA0 : 0 < 1 + 9 / 10 * δ := by linarith
  have hinv : (ParamPart0.A N δ q ^ 2)⁻¹ ≤ ((1 + 9 / 10 * δ) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hA0.le hA.1 2)
  have herr0 : 0 ≤ 6 * η / ρ + 3 * d := by
    have := hC.η_pos
    have := hC.d_pos
    have := hC.ρ_pos
    positivity
  have i1 : (ParamPart0.A N δ q ^ 2)⁻¹ *
      (F.newNorm δ γ).opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤
      ((1 + 9 / 10 * δ) ^ 2)⁻¹ * Real.exp (2 * ξ) :=
    mul_le_mul hinv hB.opNorm_new (EquivNormPart0.opNorm_nonneg _ _) (inv_nonneg.2 (by positivity))
  have i2 : (6 * η / ρ + 3 * d) * (N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) +
      (F.newNorm δ γ).opNorm (c • ContinuousLinearMap.id 𝕜 X + K)) ≤
      (6 * η / ρ + 3 * d) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)) :=
    mul_le_mul_of_nonneg_left (add_le_add hB.opNorm_old hB.opNorm_new) herr0
  have := ExclusionPart0.old_lt hC
  linarith
theorem Standing.not_large_old [TopologicalSpace.SeparableSpace X]
    (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {y : ℕ → X} {g : ℕ → StrongDual 𝕜 X}
    {y₀ : X} (hy : ∀ i, N (y i) ≤ 1 + 11 / 10 * δ) (hg : ∀ i, N.dual (g i) ≤ 1 + 11 / 10 * δ)
    (hor : ∀ i, N (y i) ≤ 1 ∨ N.dual (g i) ≤ 1) (hyy : WeakTendsto 𝕜 y y₀)
    (hy₀ : N y₀ ≤ 1 - 3 * θ) (hL : Large ξ (c • ContinuousLinearMap.id 𝕜 X + K) y g) : False := by
  have hC := hS.choice
  have hδ := hC.δ_pos.le
  have hC1 := hC.one_le_C
  have hCpos : 0 < 1 + 11 / 10 * δ := by linarith
  have hCinv : (1 + 11 / 10 * δ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC1
  have hCinv0 : 0 ≤ (1 + 11 / 10 * δ)⁻¹ := inv_nonneg.2 hCpos.le
  by_cases hfr : ∃ᶠ i in atTop, N (y i) ≤ 1
  ·
    obtain ⟨φ, hφ, hφy⟩ := Filter.extraction_of_frequently_atTop hfr
    refine hS.not_large_old_aux hB (y := fun i => y (φ i))
      (g := fun i => (((1 + 11 / 10 * δ)⁻¹ : ℝ) : 𝕜) • g (φ i)) hφy (fun i => ?_)
      (hyy.comp_strictMono hφ) hy₀ (fun ε hε => ?_)
    · rw [N.dual.apply_ofReal_smul hCinv0, inv_mul_le_iff₀ hCpos, mul_one]
      exact hg _
    · filter_upwards [hφ.tendsto_atTop.eventually (hL ε hε)] with i hi
      rw [smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hCinv0]
      have := mul_le_mul_of_nonneg_left hi hCinv0
      nlinarith [mul_le_mul_of_nonneg_right hCinv hε.le]
  ·
    rw [Filter.not_frequently] at hfr
    have hev : ∀ᶠ i in atTop, N.dual (g i) ≤ 1 :=
      hfr.mono fun i hi => (hor i).resolve_left hi
    obtain ⟨φ, hφ, hφg⟩ := Filter.extraction_of_eventually_atTop hev
    refine hS.not_large_old_aux hB (y := fun i => (((1 + 11 / 10 * δ)⁻¹ : ℝ) : 𝕜) • y (φ i))
      (g := fun i => g (φ i)) (y₀ := (((1 + 11 / 10 * δ)⁻¹ : ℝ) : 𝕜) • y₀) (fun i => ?_) hφg
      ((hyy.comp_strictMono hφ).const_smul _) ?_ (fun ε hε => ?_)
    · rw [N.apply_ofReal_smul hCinv0, inv_mul_le_iff₀ hCpos, mul_one]
      exact hy _
    · rw [N.apply_ofReal_smul hCinv0]
      nlinarith [mul_le_mul_of_nonneg_right hCinv (N.nonneg y₀)]
    · filter_upwards [hφ.tendsto_atTop.eventually (hL ε hε)] with i hi
      rw [map_smul, map_smul, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hCinv0]
      have := mul_le_mul_of_nonneg_left hi hCinv0
      nlinarith [mul_le_mul_of_nonneg_right hCinv hε.le]
theorem Standing.not_newCase_bdd (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ ℓ' : ℕ → LiftPart0}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ') {n k : ℕ}
    (hn : ∀ i, (ℓ i).n = n) (hk : ∀ i, (ℓ i).k = k) : False := by
  have hC := hS.choice
  obtain ⟨hv, hv', ⟨y₀, hyy, hy₀⟩, hL⟩ := h
  have hR : ∀ i, N (F.Y δ γ (ℓ i) - ((P.base n).x + F.u n k)) ≤
      (1 + δ) * (r + 3 * Real.sqrt γ) + δ := fun i => by
    have := ExclusionPart0.norm_Y_sub_le F hC (hv i)
    rwa [hn i, hk i] at this
  have hR₀ : N (y₀ - ((P.base n).x + F.u n k)) ≤ (1 + δ) * (r + 3 * Real.sqrt γ) + δ :=
    N.le_of_weakTendsto (hyy.sub (WeakTendsto.const _)) (Eventually.of_forall hR)
  refine hL.false_of_forall_le (ExclusionPart0.bdd_lt hC) fun i => ?_
  have hY : N (F.Y δ γ (ℓ i)) ≤ 1 - 3 * θ + 2 * ((1 + δ) * (r + 3 * Real.sqrt γ) + δ) := by
    have h1 : y₀ + (F.Y δ γ (ℓ i) - ((P.base n).x + F.u n k)) -
        (y₀ - ((P.base n).x + F.u n k)) = F.Y δ γ (ℓ i) := by abel
    have h2 := map_add_le_add N y₀ (F.Y δ γ (ℓ i) - ((P.base n).x + F.u n k))
    have h3 := map_sub_le_add N (y₀ + (F.Y δ γ (ℓ i) - ((P.base n).x + F.u n k)))
      (y₀ - ((P.base n).x + F.u n k))
    rw [h1] at h3
    linarith [hR i]
  have hg := F.dual_G_le hC (hv' i)
  have h0 : 0 ≤ 1 - 3 * θ + 2 * ((1 + δ) * (r + 3 * Real.sqrt γ) + δ) := (N.nonneg _).trans hY
  refine (ExclusionPart0.norm_apply_apply_le N _ _ _).trans ?_
  exact mul_le_mul hg (mul_le_mul hB.opNorm_old hY (N.nonneg _) (by positivity))
    (mul_nonneg (N.opNorm_nonneg _) (N.nonneg _)) (by linarith [hC.one_le_C])
theorem Standing.not_newCase_lt (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ ℓ' : ℕ → LiftPart0}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ')
    (hlt : ∀ i, (ℓ' i).n < (ℓ i).n) (htend : Tendsto (fun i => (ℓ i).n) atTop atTop) :
    False := by
  have hC := hS.choice
  have hc := hS.norm_c_le_one hB
  obtain ⟨hv, hv', -, hL⟩ := h
  have ha := ((F.tendsto_K_terms hB.compact hv htend).1.const_mul (1 + 11 / 10 * δ)).const_mul
    (1 + δ)
  rw [mul_zero, mul_zero] at ha
  exact hL.false_of_le (ExclusionPart0.lt_lt hC) ha (Eventually.of_forall fun i =>
    ExclusionPart0.norm_G_T_Y_le_of_lt F hC hc hB.opNorm_old (hv i) (hv' i) (hlt i))
theorem Standing.not_newCase_gt (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ ℓ' : ℕ → LiftPart0}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ')
    (hgt : ∀ i, (ℓ i).n < (ℓ' i).n) (htend : Tendsto (fun i => (ℓ' i).n) atTop atTop) :
    False := by
  have hC := hS.choice
  have hc := hS.norm_c_le_one hB
  obtain ⟨hv, hv', -, hL⟩ := h
  have ha := (((F.tendsto_K_terms hB.compact hv' htend).2.2.1.const_mul
    (1 + 11 / 10 * δ)).const_mul (2 / ρ)).const_mul (1 + δ)
  rw [mul_zero, mul_zero, mul_zero] at ha
  exact hL.false_of_le (ExclusionPart0.gt_lt hC) ha (Eventually.of_forall fun i =>
    ExclusionPart0.norm_G_T_Y_le_of_gt F hC hc hB.opNorm_old (hv i) (hv' i) (hgt i))
theorem Standing.not_newCase_ne (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ ℓ' : ℕ → LiftPart0}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ')
    (hn : ∀ i, (ℓ i).n = (ℓ' i).n) (hk : ∀ i, (ℓ i).k ≠ (ℓ' i).k)
    (htend : Tendsto (fun i => (ℓ i).n) atTop atTop) : False := by
  have hC := hS.choice
  have hc := hS.norm_c_le_one hB
  obtain ⟨hv, hv', -, hL⟩ := h
  have htend' : Tendsto (fun i => (ℓ' i).n) atTop atTop := htend.congr hn
  have ha := ((ExclusionPart0.tendsto_Kterms F hB.compact hv hv' htend htend').const_mul
    (10 / ρ)).const_mul ((1 + δ) ^ 2)
  rw [mul_zero, mul_zero] at ha
  exact hL.false_of_le (ExclusionPart0.ne_lt hC) ha (Eventually.of_forall fun i =>
    ExclusionPart0.norm_G_T_Y_le_of_ne F hC hS.z_id hS.z_compact hS.norm_z_le (hv i) (hv' i) (hn i)
      (hk i) hB.compact hc hB.opNorm_old hS.τ_le_two)
theorem Standing.not_newCase_pos (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ ℓ' : ℕ → LiftPart0}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ')
    (hn : ∀ i, (ℓ i).n = (ℓ' i).n) (hk : ∀ i, (ℓ i).k = (ℓ' i).k) (hne : ∀ i, ℓ i ≠ ℓ' i)
    (htend : Tendsto (fun i => (ℓ i).n) atTop atTop) : False := by
  have hC := hS.choice
  have hc := hS.norm_c_le_one hB
  obtain ⟨hv, hv', -, hL⟩ := h
  have htend' : Tendsto (fun i => (ℓ' i).n) atTop atTop := htend.congr hn
  have ha := ((ExclusionPart0.tendsto_Kterms F hB.compact hv hv' htend htend').const_mul
    (10 / ρ)).const_mul ((1 + δ) ^ 2)
  rw [mul_zero, mul_zero] at ha
  exact hL.false_of_le (ExclusionPart0.pos_lt hC) ha (Eventually.of_forall fun i =>
    ExclusionPart0.norm_G_T_Y_le_of_pos F hC hS.z_id hS.z_compact hS.norm_z_le (hv i) (hv' i) (hn i)
      (hk i) (hne i) hB.compact hc hB.opNorm_old hB.opNorm_new)
theorem Standing.not_newCase_zero [TopologicalSpace.SeparableSpace X]
    (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ : ℕ → LiftPart0}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ)
    (htend : Tendsto (fun i => (ℓ i).n) atTop atTop) : False := by
  have hC := hS.choice
  have hc := hS.norm_c_le_one hB
  have hδ := hC.δ_pos
  have hρ := hC.ρ_pos
  obtain ⟨hv, -, ⟨y₀, hyy, hy₀⟩, hL⟩ := h
  have hb : ∀ i, N (P.rep (ℓ i).n (ℓ i).m).x ≤ 1 ∧ N.dual (P.rep (ℓ i).n (ℓ i).m).f ≤ 1 ∧
      ‖(P.rep (ℓ i).n (ℓ i).m).a‖ ≤ 1 := fun i => (P.rep_isParam _ _).bounds
  obtain ⟨φ, q, hφ, hpq⟩ := ParamPart0.exists_conv_subseq hS.reflexive
    (p := fun i => P.rep (ℓ i).n (ℓ i).m) (C := 1) (fun i => (hb i).1) (fun i => (hb i).2.1)
    (fun i => (hb i).2.2)
  obtain ⟨Ā, hĀmem, ψ, hψ, hĀ⟩ := (isCompact_Icc (a := 1 + 9 / 10 * δ) (b := 1 + δ)).tendsto_subseq
    (x := fun i => ParamPart0.A N δ (P.rep (ℓ (φ i)).n (ℓ (φ i)).m))
    (fun i => ExclusionPart0.A_rep_mem hδ.le _ _)
  have hχ : StrictMono fun i => φ (ψ i) := hφ.comp hψ
  have hpqχ : ParamPart0.Conv (fun i => P.rep (ℓ (φ (ψ i))).n (ℓ (φ (ψ i))).m) q :=
    ExclusionPart0.conv_comp hpq hψ
  have hĀχ : Tendsto (fun i => ParamPart0.A N δ (P.rep (ℓ (φ (ψ i))).n (ℓ (φ (ψ i))).m)) atTop
      (𝓝 Ā) := hĀ
  have htendχ : Tendsto (fun i => (ℓ (φ (ψ i))).n) atTop atTop := htend.comp hχ.tendsto_atTop
  have hvχ : ∀ i, F.Valid (ℓ (φ (ψ i))) := fun i => hv _
  have hqP : q.IsParam N := ParamPart0.IsParam.of_conv hS.reflexive (fun i => P.rep_isParam _ _) hpqχ
  have hqb := hqP.bounds
  have hĀ1 : 1 ≤ Ā := by linarith [hĀmem.1]
  have hYw : WeakTendsto 𝕜 (fun i => F.Y δ γ (ℓ (φ (ψ i)))) (((Ā : ℝ) : 𝕜) • q.x) := by
    have h1 := ExclusionPart0.weakTendsto_u F hvχ htendχ
    have h2 := (ExclusionPart0.weakTendsto_e F hvχ htendχ).smul_zero_of_bounded
      (c := fun i => (((ℓ (φ (ψ i))).sgn γ : ℝ) : 𝕜)) (A := Real.sqrt γ)
      (fun i => (ExclusionPart0.norm_sgn γ _).le)
    have h3 := ((hpqχ.1.add h1).add h2).smul (((RCLike.continuous_ofReal (K := 𝕜)).tendsto Ā).comp hĀχ)
    dsimp only [Function.comp_def] at h3
    simpa only [add_zero, FamiliesPart0.Y] using h3
  have hy₀q : y₀ = ((Ā : ℝ) : 𝕜) • q.x := (hyy.comp_strictMono hχ).unique hYw
  have hqx : N q.x ≤ 1 - θ := by
    have h1 : N y₀ = Ā * N q.x := by rw [hy₀q, N.apply_ofReal_smul (by linarith)]
    have h2 : N q.x ≤ Ā * N q.x := le_mul_of_one_le_left (N.nonneg _) hĀ1
    linarith [hC.θ_pos]
  have hbound : ∀ j, ‖F.G δ γ (ℓ j) ((c • ContinuousLinearMap.id 𝕜 X + K) (F.Y δ γ (ℓ j)))‖ ≤
      ParamPart0.A N δ (P.rep (ℓ j).n (ℓ j).m) ^ 2 *
          ‖(P.rep (ℓ j).n (ℓ j).m).W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ +
        ParamPart0.A N δ (P.rep (ℓ j).n (ℓ j).m) ^ 2 *
          (14 * η / ρ + 10 / ρ * ExclusionPart0.Kterms F K (ℓ j) (ℓ j)) := fun j =>
    ExclusionPart0.norm_G_T_Y_le_of_eq F hC hS.z_id hS.z_compact (hv j) hB.compact hc
      (hB.opNorm_old.trans hS.τ_le_two)
  have hWχ := ParamPart0.tendsto_W_of_conv hS.scalarPlusCompact hS.z_id hS.z_compact
    (fun i => (hb _).2.1) hpqχ (c • ContinuousLinearMap.id 𝕜 X + K)
  have hKχ := ExclusionPart0.tendsto_Kterms F hB.compact hvχ hvχ htendχ htendχ
  have hlim := ((hĀχ.pow 2).mul hWχ.norm).add
    ((hĀχ.pow 2).mul ((hKχ.const_mul (10 / ρ)).const_add (14 * η / ρ)))
  have he : Real.exp (-(2 * ξ)) ≤
      Ā ^ 2 * (‖q.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ + 14 * η / ρ) := by
    have h1 : Real.exp (-(2 * ξ)) ≤ Ā ^ 2 * ‖q.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ +
        Ā ^ 2 * (14 * η / ρ + 10 / ρ * 0) :=
      le_of_forall_sub_le fun ε hε => ge_of_tendsto hlim
        ((hχ.tendsto_atTop.eventually (hL ε hε)).mono fun i hi => hi.trans (hbound _))
    rw [mul_zero, add_zero, ← mul_add] at h1
    exact h1
  have hW0 : 0 ≤ ‖q.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ + 14 * η / ρ := by
    have := hC.η_pos
    positivity
  have hĀ2 : Ā ^ 2 ≤ (1 + δ) ^ 2 := pow_le_pow_left₀ (by linarith) hĀmem.2 2
  have hWs : 1 - s ≤ ‖q.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ :=
    ExclusionPart0.zero_le hC (he.trans (mul_le_mul_of_nonneg_right hĀ2 hW0))
  have hgood := hS.test₂ c K hB.compact hB.norm_c hB.sep (hS.opNorm_le_one_add hB) q hqP hqx hWs
  obtain ⟨n₀, hn₀⟩ := P.escape q
  obtain ⟨i₁, hi₁⟩ := Filter.eventually_atTop.1 (htendχ.eventually_ge_atTop n₀)
  have hD : ∀ i, r / 4 ≤
      ParamPart0.D N (P.rep (ℓ (φ (ψ (i + i₁)))).n (ℓ (φ (ψ (i + i₁)))).m) q :=
    fun i => hn₀ _ _ (hv _).1 (hi₁ _ (Nat.le_add_left _ _))
  have hdrop := hS.drop (fun i => P.rep (ℓ (φ (ψ (i + i₁)))).n (ℓ (φ (ψ (i + i₁)))).m) q
    (fun i => (hb _).1) (fun i => (hb _).2.1) (ExclusionPart0.conv_shift hpqχ i₁) hD
  have hĀ' : Tendsto (fun i => ParamPart0.A N δ (P.rep (ℓ (φ (ψ (i + i₁)))).n
      (ℓ (φ (ψ (i + i₁)))).m)) atTop (𝓝 Ā) :=
    (tendsto_add_atTop_iff_nat
      (f := fun i => ParamPart0.A N δ (P.rep (ℓ (φ (ψ i))).n (ℓ (φ (ψ i))).m)) i₁).2 hĀχ
  have hĀq : Ā ≤ ParamPart0.A N δ q - δ * κ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    refine le_of_tendsto hĀ' ((hdrop (ε / δ) (div_pos hε hδ)).mono fun i hi => ?_)
    have h1 := mul_le_mul_of_nonneg_left hi hδ.le
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at h1
    simp only [ParamPart0.A]
    linarith
  have hgain := F.gain hC hS.norm_z_le (F.newNorm δ γ) (fun ℓ hℓ => F.newNorm_Y_le_one hC hℓ)
    (fun ℓ hℓ => F.dual_newNorm_G_le_one hC hℓ) hgood (c • ContinuousLinearMap.id 𝕜 X + K)
  have hAq := ParamPart0.A_mem hδ.le hqb.1 hqb.2.1
  have herr0 : 0 ≤ 6 * η / ρ + 3 * d := by
    have := hC.η_pos
    have := hC.d_pos
    positivity
  have hW : ‖q.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ ≤
      (ParamPart0.A N δ q ^ 2)⁻¹ * Real.exp (2 * ξ) + (6 * η / ρ + 3 * d) *
        ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)) :=
    hgain.trans (add_le_add (mul_le_mul_of_nonneg_left hB.opNorm_new (inv_nonneg.2 (sq_nonneg _)))
      (mul_le_mul_of_nonneg_left (add_le_add hB.opNorm_old hB.opNorm_new) herr0))
  exact ExclusionPart0.zero_false hC hAq.1 hAq.2 hĀ1 hĀq (norm_nonneg _) hW he
theorem Standing.not_newCase [TopologicalSpace.SeparableSpace X]
    (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ ℓ' : ℕ → LiftPart0}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ') : False := by
  by_cases htend : Tendsto (fun i => (ℓ i).n) atTop atTop
  ·
    by_cases h1 : ∃ᶠ i in atTop, (ℓ' i).n < (ℓ i).n
    · obtain ⟨φ, hφ, hφ1, h'⟩ := h.extract h1
      exact hS.not_newCase_lt hB h' hφ1 (htend.comp hφ.tendsto_atTop)
    rw [Filter.not_frequently] at h1
    by_cases h2 : ∃ᶠ i in atTop, (ℓ i).n < (ℓ' i).n
    · obtain ⟨φ, hφ, hφ2, h'⟩ := h.extract h2
      exact hS.not_newCase_gt hB h' hφ2
        (tendsto_atTop_mono (fun i => (hφ2 i).le) (htend.comp hφ.tendsto_atTop))
    rw [Filter.not_frequently] at h2
    have hn : ∀ᶠ i in atTop, (ℓ i).n = (ℓ' i).n :=
      (h1.and h2).mono fun i hi => le_antisymm (not_lt.1 hi.1) (not_lt.1 hi.2)
    by_cases h3 : ∃ᶠ i in atTop, (ℓ i).n = (ℓ' i).n ∧ (ℓ i).k ≠ (ℓ' i).k
    · obtain ⟨φ, hφ, hφ3, h'⟩ := h.extract h3
      exact hS.not_newCase_ne hB h' (fun i => (hφ3 i).1) (fun i => (hφ3 i).2)
        (htend.comp hφ.tendsto_atTop)
    rw [Filter.not_frequently] at h3
    have hk : ∀ᶠ i in atTop, (ℓ i).n = (ℓ' i).n ∧ (ℓ i).k = (ℓ' i).k :=
      (hn.and h3).mono fun i hi => ⟨hi.1, not_not.1 fun hne => hi.2 ⟨hi.1, hne⟩⟩
    by_cases h4 : ∃ᶠ i in atTop, ((ℓ i).n = (ℓ' i).n ∧ (ℓ i).k = (ℓ' i).k) ∧ ℓ i ≠ ℓ' i
    · obtain ⟨φ, hφ, hφ4, h'⟩ := h.extract h4
      exact hS.not_newCase_pos hB h' (fun i => (hφ4 i).1.1) (fun i => (hφ4 i).1.2)
        (fun i => (hφ4 i).2) (htend.comp hφ.tendsto_atTop)
    rw [Filter.not_frequently] at h4
    have heq : ∀ᶠ i in atTop, ℓ i = ℓ' i :=
      (hk.and h4).mono fun i hi => not_not.1 fun hne => hi.2 ⟨hi.1, hne⟩
    obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.1 heq
    have hshift : StrictMono fun i => i + i₀ := fun a b hab => Nat.add_lt_add_right hab i₀
    have h' := h.comp hshift
    have he : ℓ' ∘ (fun i => i + i₀) = ℓ ∘ (fun i => i + i₀) :=
      funext fun i => (hi₀ _ (Nat.le_add_left _ _)).symm
    rw [he] at h'
    exact hS.not_newCase_zero hB h' (htend.comp hshift.tendsto_atTop)
  ·
    obtain ⟨B, hB'⟩ : ∃ B, ∃ᶠ i in atTop, (ℓ i).n < B := by
      by_contra hcon
      refine htend (Filter.tendsto_atTop.2 fun B => ?_)
      have h1 : ¬ ∃ᶠ i in atTop, (ℓ i).n < B := fun h => hcon ⟨B, h⟩
      rw [Filter.not_frequently] at h1
      exact h1.mono fun i hi => not_lt.1 hi
    have h1 : ∃ᶠ i in atTop, ∃ n ∈ Finset.range B, (ℓ i).n = n :=
      hB'.mono fun i hi => ⟨_, Finset.mem_range.2 hi, rfl⟩
    obtain ⟨n, -, hn⟩ := (Filter.frequently_exists_finset (Finset.range B)).1 h1
    obtain ⟨φ, hφ, hφn, h'⟩ := h.extract hn
    have h2 : ∃ᶠ i in atTop, ∃ k ∈ F.R n, (ℓ (φ i)).k = k :=
      Filter.Frequently.of_forall fun i => ⟨_, by
        rw [← hφn i]
        exact F.Ra_subset _ _ (h'.valid i).2.1, rfl⟩
    obtain ⟨k, -, hk⟩ := (Filter.frequently_exists_finset (F.R n)).1 h2
    obtain ⟨ψ, -, hψk, h''⟩ := h'.extract hk
    exact hS.not_newCase_bdd hB h'' (fun i => hφn (ψ i)) hψk
theorem Standing.not_isBadFor [TopologicalSpace.SeparableSpace X]
    (hS : Standing F J b a₀ θ s δ γ κ ξ) {M : EquivNormPart0 𝕜 X} (hM : dist M (F.newNorm δ γ) < ξ)
    {c : 𝕜} {K : X →L[𝕜] X} (hbad : M.IsBadFor J b a₀ c K) : False := by
  have hC := hS.choice
  have hB := BadOp.of_isBadFor (F := F) hC hM hbad
  obtain ⟨y, g, y₀, hy, hg, hyy, hy₀, hL⟩ := hS.exists_selection hM hbad
  have hC1 := hC.one_le_C
  by_cases hfr : ∃ᶠ i in atTop, ¬ (y i ∈ F.U δ γ ∧ g i ∈ F.V δ γ)
  ·
    obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_of_frequently_atTop hfr
    refine hS.not_large_old hB (y := y ∘ φ) (g := g ∘ φ) (y₀ := y₀) (fun i => ?_) (fun i => ?_)
      (fun i => ?_) (hyy.comp_strictMono hφ) hy₀ (hL.comp hφ.tendsto_atTop)
    · rcases hy (φ i) with h | h
      · exact h.1.trans hC1
      · exact F.forall_U_le hC _ h
    · rcases hg (φ i) with h | h
      · exact h.trans hC1
      · exact F.forall_V_le hC _ h
    · rcases hy (φ i) with h | h
      · exact Or.inl h.1
      · rcases hg (φ i) with h' | h'
        · exact Or.inr h'
        · exact absurd ⟨h, h'⟩ (hφP i)
  ·
    rw [Filter.not_frequently] at hfr
    simp only [not_not] at hfr
    obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.1 hfr
    have hU : ∀ i, ∃ ℓ, F.Valid ℓ ∧ F.Y δ γ ℓ = y (i + i₀) := fun i =>
      (hi₀ (i + i₀) (Nat.le_add_left _ _)).1
    have hV : ∀ i, ∃ ℓ, F.Valid ℓ ∧ F.G δ γ ℓ = g (i + i₀) := fun i =>
      (hi₀ (i + i₀) (Nat.le_add_left _ _)).2
    choose ℓ hℓ hℓY using hU
    choose ℓ' hℓ' hℓG using hV
    have hshift : StrictMono fun i => i + i₀ := fun a b hab => Nat.add_lt_add_right hab i₀
    have h1 : (fun i => F.Y δ γ (ℓ i)) = y ∘ fun i => i + i₀ := funext hℓY
    have h2 : (fun i => F.G δ γ (ℓ' i)) = g ∘ fun i => i + i₀ := funext hℓG
    refine hS.not_newCase hB (ℓ := ℓ) (ℓ' := ℓ') ⟨hℓ, hℓ', ⟨y₀, ?_, hy₀⟩, ?_⟩
    · rw [h1]
      exact hyy.comp_strictMono hshift
    · rw [h1, h2]
      exact hL.comp hshift.tendsto_atTop
end
end NormAttainmentPart0
end
section
noncomputable section
open Filter Topology Set
namespace NormAttainmentPart0
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
@[simp] lemma ev_apply (x : X) (f : StrongDual 𝕜 X) (T : X →L[𝕜] X) : ev x f T = f (T x) := rfl
lemma ev_add_left (x x' : X) (f : StrongDual 𝕜 X) : ev (x + x') f = ev x f + ev x' f := by
  ext T; simp
lemma ev_smul_left (c : 𝕜) (x : X) (f : StrongDual 𝕜 X) : ev (c • x) f = c • ev x f := by
  ext T; simp
lemma ev_add_right (x : X) (f f' : StrongDual 𝕜 X) : ev x (f + f') = ev x f + ev x f' := by
  ext T; simp
lemma ev_smul_right (c : 𝕜) (x : X) (f : StrongDual 𝕜 X) : ev x (c • f) = c • ev x f := by
  ext T; simp
lemma norm_apply_apply_le (f : StrongDual 𝕜 X) (T : X →L[𝕜] X) (x : X) :
    ‖f (T x)‖ ≤ ‖f‖ * ‖T‖ * ‖x‖ :=
  calc ‖f (T x)‖ ≤ ‖f‖ * ‖T x‖ := f.le_opNorm _
    _ ≤ ‖f‖ * (‖T‖ * ‖x‖) := by gcongr; exact T.le_opNorm x
    _ = ‖f‖ * ‖T‖ * ‖x‖ := (mul_assoc _ _ _).symm
lemma norm_ev_le (x : X) (f : StrongDual 𝕜 X) : ‖ev x f‖ ≤ ‖x‖ * ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T => ?_
  rw [ev_apply]
  calc ‖f (T x)‖ ≤ ‖f‖ * ‖T‖ * ‖x‖ := norm_apply_apply_le f T x
    _ = ‖x‖ * ‖f‖ * ‖T‖ := by ring
lemma ev_mem_projTensor (x : X) (f : StrongDual 𝕜 X) : ev x f ∈ projTensor 𝕜 X :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(x, f), rfl⟩)
lemma isClosed_projTensor : IsClosed (projTensor 𝕜 X : Set (StrongDual 𝕜 (X →L[𝕜] X))) :=
  Submodule.isClosed_topologicalClosure _
variable (𝕜 X) in
def evCLM : X →L[𝕜] StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 (X →L[𝕜] X) :=
  (ContinuousLinearMap.compL 𝕜 (X →L[𝕜] X) X 𝕜).flip ∘L ContinuousLinearMap.apply 𝕜 X
@[simp] lemma evCLM_apply (x : X) (f : StrongDual 𝕜 X) : evCLM 𝕜 X x f = ev x f := rfl
theorem isReflexive_opSpace_of_projTensor_eq_top (hX : IsReflexive 𝕜 X)
    (h : projTensor 𝕜 X = ⊤) : IsReflexive 𝕜 (X →L[𝕜] X) := by
  intro Ψ
  let e : X ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
    LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi 𝕜) hX
  let β : X →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
    ContinuousLinearMap.compL 𝕜 (StrongDual 𝕜 X) (StrongDual 𝕜 (X →L[𝕜] X)) 𝕜 Ψ ∘L evCLM 𝕜 X
  let T : X →L[𝕜] X := e.symm.toLinearIsometry.toContinuousLinearMap ∘L β
  refine ⟨T, ?_⟩
  have hT : ∀ x f, f (T x) = Ψ (ev x f) := by
    intro x f
    have h1 : e (T x) = β x := by simp [T]
    have h2 : e (T x) f = f (T x) := rfl
    rw [← h2, h1]
    rfl
  refine ContinuousLinearMap.ext_on (s := range fun p : X × StrongDual 𝕜 X => ev p.1 p.2) ?_ ?_
  · rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact h
  · rintro _ ⟨⟨x, f⟩, rfl⟩
    simp [hT]
end NormAttainmentPart0
end
section
noncomputable section
open MeasureTheory Filter Topology Set
namespace NormAttainmentPart0
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
lemma exists_seq_cover_closedBall {E : Type*} [SeminormedAddCommGroup E]
    [TopologicalSpace.SeparableSpace E] {ε : ℝ} (hε : 0 < ε) :
    ∃ y : ℕ → E, (∀ k, ‖y k‖ ≤ 1 + ε) ∧ ∀ x : E, ‖x‖ ≤ 1 → ∃ k, ‖x - y k‖ ≤ ε := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq E
  refine ⟨fun k => if ‖u k‖ ≤ 1 + ε then u k else 0, fun k => ?_, fun x hx => ?_⟩
  · dsimp only
    split_ifs with h
    · exact h
    · rw [norm_zero]
      linarith
  · obtain ⟨k, hk⟩ := hu.exists_dist_lt x hε
    rw [dist_eq_norm] at hk
    have hk' : ‖u k‖ ≤ 1 + ε :=
      calc ‖u k‖ = ‖x - (x - u k)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖x‖ + ‖x - u k‖ := norm_sub_le _ _
        _ ≤ 1 + ε := by linarith
    exact ⟨k, by simp only [hk', ite_true]; exact hk.le⟩
theorem exists_mem_projTensor_norm_integral_sub_le [TopologicalSpace.SeparableSpace X]
    [TopologicalSpace.SeparableSpace (StrongDual 𝕜 X)]
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    (α : Ω → X) (β : Ω → StrongDual 𝕜 X) (hα : ∀ ω, ‖α ω‖ ≤ 1) (hβ : ∀ ω, ‖β ω‖ ≤ 1)
    (hαm : ∀ y r, MeasurableSet {ω | ‖α ω - y‖ ≤ r})
    (hβm : ∀ g r, MeasurableSet {ω | ‖β ω - g‖ ≤ r}) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ projTensor 𝕜 X, ∀ T : X →L[𝕜] X,
      AEStronglyMeasurable (fun ω => β ω (T (α ω))) ν →
      ‖∫ ω, β ω (T (α ω)) ∂ν - w T‖ ≤ ε * (2 + ε) * ‖T‖ * ν.real univ := by
  classical
  obtain ⟨y, hy, hyc⟩ := exists_seq_cover_closedBall (E := X) hε
  obtain ⟨g, hg, hgc⟩ := exists_seq_cover_closedBall (E := StrongDual 𝕜 X) hε
  have hp : ∀ ω, ∃ k, ‖α ω - y k‖ ≤ ε := fun ω => hyc _ (hα ω)
  have hq : ∀ ω, ∃ l, ‖β ω - g l‖ ≤ ε := fun ω => hgc _ (hβ ω)
  let p : Ω → ℕ := fun ω => Nat.find (hp ω)
  let q : Ω → ℕ := fun ω => Nat.find (hq ω)
  have hpm : Measurable p := measurable_find hp fun k => hαm (y k) ε
  have hqm : Measurable q := measurable_find hq fun l => hβm (g l) ε
  let Φ : Ω → ℕ × ℕ := fun ω => (p ω, q ω)
  have hΦ : Measurable Φ := hpm.prodMk hqm
  let ν' : Measure (ℕ × ℕ) := ν.map Φ
  have hsum : Summable fun j : ℕ × ℕ => ν'.real {j} := by
    refine ENNReal.summable_toReal (ne_top_of_le_ne_top (measure_ne_top ν' univ) ?_)
    exact tsum_measure_le_measure_univ (fun j => (measurableSet_singleton j).nullMeasurableSet)
      fun i j hij => (Set.disjoint_singleton.mpr hij).aedisjoint
  let a : ℕ × ℕ → StrongDual 𝕜 (X →L[𝕜] X) := fun j => (ν'.real {j} : 𝕜) • ev (y j.1) (g j.2)
  have ha : ∀ j, ‖a j‖ ≤ ν'.real {j} * ((1 + ε) * (1 + ε)) := fun j => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T => ?_
    simp only [a, smul_apply, ev_apply, smul_eq_mul, norm_mul,
      RCLike.norm_ofReal, abs_of_nonneg measureReal_nonneg, mul_assoc]
    gcongr
    calc ‖g j.2 (T (y j.1))‖ ≤ ‖g j.2‖ * ‖T‖ * ‖y j.1‖ := norm_apply_apply_le _ _ _
      _ ≤ (1 + ε) * ‖T‖ * (1 + ε) := by gcongr <;> simp [hg, hy]
      _ = (1 + ε) * ((1 + ε) * ‖T‖) := by ring
  have hasum : Summable a :=
    Summable.of_norm_bounded (E := StrongDual 𝕜 (X →L[𝕜] X)) (hsum.mul_right _) ha
  refine ⟨∑' j, a j, ?_, fun T hT => ?_⟩
  · exact isClosed_projTensor.mem_of_tendsto hasum.hasSum (Eventually.of_forall fun s =>
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (ev_mem_projTensor _ _))
  let c : ℕ × ℕ → 𝕜 := fun j => g j.2 (T (y j.1))
  have hcb : ∀ j, ‖c j‖ ≤ (1 + ε) * ‖T‖ * (1 + ε) := fun j =>
    (norm_apply_apply_le _ _ _).trans (by gcongr <;> simp [hg, hy])
  have hcm : Measurable c := measurable_of_countable c
  have hc' : Integrable c ν' := Integrable.of_bound hcm.aestronglyMeasurable _
    (Eventually.of_forall hcb)
  have h1 : (∑' j, a j) T = ∫ ω, c (Φ ω) ∂ν := by
    change (ContinuousLinearMap.apply 𝕜 𝕜 T) (∑' j, a j) = _
    rw [((ContinuousLinearMap.apply 𝕜 𝕜 T).hasSum hasum.hasSum).tsum_eq.symm, ← integral_map hΦ.aemeasurable hcm.aestronglyMeasurable,
      integral_countable hc']
    congr 1 with j
    simp [a, c, RCLike.real_smul_eq_coe_mul]
  have hfi : Integrable (fun ω => β ω (T (α ω))) ν := Integrable.of_bound hT ‖T‖
    (Eventually.of_forall fun ω => (norm_apply_apply_le _ _ _).trans <| by
      calc ‖β ω‖ * ‖T‖ * ‖α ω‖ ≤ 1 * ‖T‖ * 1 := by gcongr <;> simp [hα, hβ]
        _ = ‖T‖ := by ring)
  have hci : Integrable (fun ω => c (Φ ω)) ν := Integrable.of_bound
    (hcm.comp hΦ).aestronglyMeasurable _ (Eventually.of_forall fun ω => hcb (Φ ω))
  rw [h1, ← integral_sub hfi hci]
  refine norm_integral_le_of_norm_le_const (C := ε * (2 + ε) * ‖T‖)
    (Eventually.of_forall fun ω => ?_)
  have hpω : ‖α ω - y (p ω)‖ ≤ ε := Nat.find_spec (hp ω)
  have hqω : ‖β ω - g (q ω)‖ ≤ ε := Nat.find_spec (hq ω)
  have hsplit : β ω (T (α ω)) - c (Φ ω) =
      β ω (T (α ω - y (p ω))) + (β ω - g (q ω)) (T (y (p ω))) := by
    simp only [c, Φ, map_sub, sub_apply]
    ring
  rw [hsplit]
  calc ‖β ω (T (α ω - y (p ω))) + (β ω - g (q ω)) (T (y (p ω)))‖
      ≤ ‖β ω (T (α ω - y (p ω)))‖ + ‖(β ω - g (q ω)) (T (y (p ω)))‖ := norm_add_le _ _
    _ ≤ ‖β ω‖ * ‖T‖ * ‖α ω - y (p ω)‖ + ‖β ω - g (q ω)‖ * ‖T‖ * ‖y (p ω)‖ :=
        add_le_add (norm_apply_apply_le _ _ _) (norm_apply_apply_le _ _ _)
    _ ≤ 1 * ‖T‖ * ε + ε * ‖T‖ * (1 + ε) := by
        gcongr
        · exact hβ ω
        · exact hy _
    _ = ε * (2 + ε) * ‖T‖ := by ring
end NormAttainmentPart0
end
section
noncomputable section
open MeasureTheory Filter Topology Set
namespace NormAttainmentPart0
section Abstract
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]
theorem exists_measure_of_nonneg {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] C(Ω, ℝ)) (ℓ : V →ₗ[ℝ] ℝ) (M : ℝ)
    (h : ∀ v c, (∀ ω, 0 ≤ A v ω + c) → 0 ≤ ℓ v + c * M) :
    ∃ ν : Measure Ω, IsFiniteMeasure ν ∧ ν.real univ = M ∧ ∀ v, ∫ ω, A v ω ∂ν = ℓ v := by
  let B : V × ℝ →ₗ[ℝ] C(Ω, ℝ) := A.coprod (LinearMap.smulRight LinearMap.id 1)
  let L : V × ℝ →ₗ[ℝ] ℝ := ℓ.coprod (LinearMap.smulRight LinearMap.id M)
  have hB : ∀ p ω, B p ω = A p.1 ω + p.2 := fun p ω => by simp [B]
  have hL : ∀ p, L p = ℓ p.1 + p.2 * M := fun p => by simp [L]
  have hpos : ∀ p, 0 ≤ B p → 0 ≤ L p := by
    intro p hp
    rw [hL]
    exact h _ _ fun ω => (hB p ω) ▸ hp ω
  have hker : LinearMap.ker B ≤ LinearMap.ker L := by
    intro p hp
    rw [LinearMap.mem_ker] at hp ⊢
    have h1 := hpos p (by rw [hp])
    have h2 := hpos (-p) (by rw [map_neg, hp, neg_zero])
    rw [map_neg] at h2
    linarith
  let f : C(Ω, ℝ) →ₗ.[ℝ] ℝ :=
    ⟨LinearMap.range B, (LinearMap.ker B).liftQ L hker ∘ₗ B.quotKerEquivRange.symm.toLinearMap⟩
  have hf : ∀ p, f ⟨B p, LinearMap.mem_range_self B p⟩ = L p := by
    intro p
    simp [f]
  have hnonneg : ∀ x : f.domain, (x : C(Ω, ℝ)) ∈ PointedCone.positive ℝ C(Ω, ℝ) → 0 ≤ f x := by
    rintro ⟨g, p, rfl⟩ hg
    exact (hf p).symm ▸ hpos p hg
  have hdense : ∀ g, ∃ x : f.domain, (x : C(Ω, ℝ)) + g ∈ PointedCone.positive ℝ C(Ω, ℝ) := by
    intro g
    refine ⟨⟨B (0, ‖g‖), LinearMap.mem_range_self B _⟩, ?_⟩
    refine ContinuousMap.le_def.mpr fun ω => ?_
    have := (abs_le.mp ((g.norm_coe_le_norm ω).trans_eq' (Real.norm_eq_abs _).symm)).1
    change 0 ≤ B (0, ‖g‖) ω + g ω
    rw [hB]
    simp only [map_zero, ContinuousMap.zero_apply, zero_add]
    linarith
  obtain ⟨G, hGf, hGpos⟩ := riesz_extension (PointedCone.positive ℝ C(Ω, ℝ)) f hnonneg hdense
  have hGB : ∀ p, G (B p) = L p := fun p => (hGf ⟨B p, _⟩).trans (hf p)
  let Λ : CompactlySupportedContinuousMap Ω ℝ →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀
      { toFun := fun g => G g.toContinuousMap
        map_add' := fun g g' => by
          rw [← map_add]
          rfl
        map_smul' := fun c g => by
          rw [RingHom.id_apply, ← map_smul]
          rfl }
      (fun g hg => hGpos _ (fun ω => hg ω))
  have hΛ : ∀ g : C(Ω, ℝ), ∫ ω, g ω ∂(RealRMK.rieszMeasure Λ) = G g := fun g =>
    RealRMK.integral_rieszMeasure Λ (CompactlySupportedContinuousMap.continuousMapEquiv g)
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, ?_, fun v => ?_⟩
  · have := hΛ 1
    simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one] at this
    rw [this, show (1 : C(Ω, ℝ)) = B (0, 1) by ext ω; simp [hB], hGB, hL]
    simp
  · rw [hΛ, show A v = B (v, 0) by ext ω; simp [hB], hGB, hL]
    simp
end Abstract
section CK
variable {K : Type*} [TopologicalSpace K]
def boolSign (s : Bool) : ℝ := if s then 1 else -1
@[simp] lemma boolSign_true : boolSign true = 1 := rfl
@[simp] lemma boolSign_false : boolSign false = -1 := rfl
lemma abs_boolSign (s : Bool) : |boolSign s| = 1 := by cases s <;> simp
def signedLift : C(K, ℝ) →ₗ[ℝ] C(K × Bool, ℝ) where
  toFun g := ⟨fun p => boolSign p.2 * g p.1,
    ((continuous_of_discreteTopology (f := boolSign)).comp continuous_snd).mul
      (g.continuous.comp continuous_fst)⟩
  map_add' g g' := by ext p; simp [mul_add]
  map_smul' c g := by ext p; simp [mul_left_comm]
@[simp] lemma signedLift_apply (g : C(K, ℝ)) (p : K × Bool) :
    signedLift g p = boolSign p.2 * g p.1 := rfl
variable [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
theorem exists_measure_signed (Λ : StrongDual ℝ C(K, ℝ)) :
    ∃ ν : Measure (K × Bool), IsFiniteMeasure ν ∧ ν.real univ = ‖Λ‖ ∧
      ∀ g : C(K, ℝ), Λ g = ∫ p, boolSign p.2 * g p.1 ∂ν := by
  have hpos : ∀ g c, (∀ p, 0 ≤ signedLift g p + c) → 0 ≤ Λ g + c * ‖Λ‖ := by
    intro g c hgc
    rcases isEmpty_or_nonempty K with hK | hK
    · have hg : ∀ g : C(K, ℝ), g = 0 := fun g => ContinuousMap.ext fun k => isEmptyElim k
      have hΛ : ‖Λ‖ = 0 := le_antisymm (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun g => by
        simp [hg g]) (norm_nonneg Λ)
      simp [hg g, hΛ]
    have habs : ∀ k, |g k| ≤ c := fun k => by
      have h1 := hgc (k, true)
      have h2 := hgc (k, false)
      simp only [signedLift_apply, boolSign_true, boolSign_false] at h1 h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hc : 0 ≤ c := (abs_nonneg _).trans (habs hK.some)
    have hgn : ‖g‖ ≤ c := (ContinuousMap.norm_le g hc).mpr fun k =>
      (Real.norm_eq_abs _).le.trans (habs k)
    have h3 : -(Λ g) ≤ ‖Λ‖ * c := by
      calc -(Λ g) ≤ |Λ g| := neg_le_abs _
        _ = ‖Λ g‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖Λ‖ * ‖g‖ := Λ.le_opNorm g
        _ ≤ ‖Λ‖ * c := by gcongr
    linarith
  obtain ⟨ν, hν, hνM, hνΛ⟩ :=
    exists_measure_of_nonneg (signedLift (K := K)) (Λ : C(K, ℝ) →ₗ[ℝ] ℝ) ‖Λ‖ hpos
  exact ⟨ν, hν, hνM, fun g => (hνΛ g).symm⟩
theorem exists_measures_sub (Λ : StrongDual ℝ C(K, ℝ)) :
    ∃ μ₁ μ₂ : Measure K, IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧
      ∀ g : C(K, ℝ), Λ g = ∫ k, g k ∂μ₁ - ∫ k, g k ∂μ₂ := by
  obtain ⟨ν, hν, -, hΛ⟩ := exists_measure_signed Λ
  set S : Set (K × Bool) := Prod.snd ⁻¹' {true}
  have hS : MeasurableSet S := measurable_snd (measurableSet_singleton true)
  refine ⟨(ν.restrict S).map Prod.fst, (ν.restrict Sᶜ).map Prod.fst, inferInstance,
    inferInstance, fun g => ?_⟩
  have hg : Integrable (fun p : K × Bool => boolSign p.2 * g p.1) ν :=
    (signedLift g).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hΛ, ← integral_add_compl hS hg,
    integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable,
    integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable,
    setIntegral_congr_fun hS (g := fun p => g p.1) fun p hp => by simp_all [S],
    setIntegral_congr_fun hS.compl (g := fun p => -g p.1) fun p hp => by
      simp only [S, mem_compl_iff, Set.mem_preimage, mem_singleton_iff, Bool.not_eq_true] at hp
      simp [hp],
    integral_neg, sub_eq_add_neg]
end CK
theorem weakTendsto_zero_of_tendsto_pointwise {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {g : ℕ → C(K, ℝ)} {C : ℝ} (hb : ∀ n, ‖g n‖ ≤ C)
    (hp : ∀ k, Tendsto (fun n => g n k) atTop (𝓝 0)) : WeakTendsto ℝ g 0 := by
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  intro Λ
  obtain ⟨ν, hν, -, hΛ⟩ := exists_measure_signed Λ
  have key : Tendsto (fun n => ∫ p, boolSign p.2 * g n p.1 ∂ν) atTop (𝓝 (∫ _p, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (signedLift (g n)).continuous.aestronglyMeasurable) (integrable_const C)
      (fun n => Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_)
    · rw [norm_mul, Real.norm_eq_abs, abs_boolSign, one_mul]
      exact (g n).norm_coe_le_norm p.1 |>.trans (hb n)
    · simpa using (hp p.1).const_mul (boolSign p.2)
  rw [integral_zero] at key
  rw [map_zero]
  simpa only [hΛ] using key
end NormAttainmentPart0
end
section
noncomputable section
open Filter Topology Set
namespace NormAttainmentPart0
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable (𝕜 X) in
def weakBall : Set (WeakSpace 𝕜 X) := (toWeakSpace 𝕜 X).symm ⁻¹' Metric.closedBall 0 1
variable (𝕜 X) in
def weakStarBall : Set (WeakDual 𝕜 X) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1
lemma mem_weakBall {x : WeakSpace 𝕜 X} : x ∈ weakBall 𝕜 X ↔ ‖(toWeakSpace 𝕜 X).symm x‖ ≤ 1 := by
  simp [weakBall]
lemma mem_weakStarBall {f : WeakDual 𝕜 X} :
    f ∈ weakStarBall 𝕜 X ↔ ‖WeakDual.toStrongDual f‖ ≤ 1 := by
  simp [weakStarBall]
lemma isCompact_weakBall (hX : IsReflexive 𝕜 X) : IsCompact (weakBall 𝕜 X) := by
  have h := isCompact_closedBall_weakSpace hX
  rwa [LinearEquiv.image_eq_preimage_symm] at h
lemma isCompact_weakStarBall : IsCompact (weakStarBall 𝕜 X) :=
  WeakDual.isCompact_closedBall 0 1
lemma zero_mem_weakBall : (0 : WeakSpace 𝕜 X) ∈ weakBall 𝕜 X := by
  simp [mem_weakBall]
lemma zero_mem_weakStarBall : (0 : WeakDual 𝕜 X) ∈ weakStarBall 𝕜 X := by
  simp [mem_weakStarBall]
variable (𝕜 X) in
abbrev OmegaPart0 : Type _ := weakBall 𝕜 X × weakStarBall 𝕜 X × Bool
lemma compactSpace_omega (hX : IsReflexive 𝕜 X) : CompactSpace (OmegaPart0 𝕜 X) := by
  have : CompactSpace (weakBall 𝕜 X) := isCompact_iff_compactSpace.mp (isCompact_weakBall hX)
  have : CompactSpace (weakStarBall 𝕜 X) := isCompact_iff_compactSpace.mp isCompact_weakStarBall
  infer_instance
example : T2Space (OmegaPart0 𝕜 X) := inferInstance
lemma continuous_apply_toWeakSpace_symm (f : StrongDual 𝕜 X) :
    Continuous fun x : WeakSpace 𝕜 X => f ((toWeakSpace 𝕜 X).symm x) := by
  exact WeakBilin.eval_continuous (topDualPairing 𝕜 X).flip f
lemma isClosed_setOf_norm_sub_le (y : X) (r : ℝ) :
    IsClosed {x : WeakSpace 𝕜 X | ‖(toWeakSpace 𝕜 X).symm x - y‖ ≤ r} := by
  have : {x : WeakSpace 𝕜 X | ‖(toWeakSpace 𝕜 X).symm x - y‖ ≤ r} =
      ⋂ f ∈ {f : StrongDual 𝕜 X | ‖f‖ ≤ 1},
        {x : WeakSpace 𝕜 X | ‖f ((toWeakSpace 𝕜 X).symm x) - f y‖ ≤ r} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro hx f hf
      rw [← map_sub]
      calc ‖f ((toWeakSpace 𝕜 X).symm x - y)‖ ≤ ‖f‖ * ‖(toWeakSpace 𝕜 X).symm x - y‖ :=
            f.le_opNorm _
        _ ≤ 1 * r := mul_le_mul hf hx (norm_nonneg _) zero_le_one
        _ = r := one_mul r
    · intro hx
      obtain ⟨g, hg, hgv⟩ := exists_dual_vector'' 𝕜 ((toWeakSpace 𝕜 X).symm x - y)
      have := hx g hg
      rwa [← map_sub, hgv, RCLike.norm_ofReal, abs_norm] at this
  rw [this]
  exact isClosed_biInter fun f _ =>
    isClosed_le ((continuous_apply_toWeakSpace_symm f).sub continuous_const).norm continuous_const
lemma continuous_compactOperator_weakBall {K : X →L[𝕜] X} (hK : IsCompactOperator K) :
    Continuous fun x : weakBall 𝕜 X => K ((toWeakSpace 𝕜 X).symm x) := by
  set L := closure (K '' Metric.closedBall (0 : X) 1)
  have hL : IsCompact L := hK.isCompact_closure_image_closedBall 1
  have hmem : ∀ x : weakBall 𝕜 X, K ((toWeakSpace 𝕜 X).symm x) ∈ L := fun x =>
    subset_closure ⟨_, mem_closedBall_zero_iff.mpr (mem_weakBall.mp x.2), rfl⟩
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL
  have hcws : Continuous (toWeakSpace 𝕜 X) :=
    WeakBilin.continuous_of_continuous_eval (topDualPairing 𝕜 X).flip fun f => f.continuous
  have he : IsClosedEmbedding fun v : L => toWeakSpace 𝕜 X (v : X) :=
    (hcws.comp continuous_subtype_val).isClosedEmbedding
      fun v w h => Subtype.ext ((toWeakSpace 𝕜 X).injective h)
  let g : weakBall 𝕜 X → L := fun x => ⟨K ((toWeakSpace 𝕜 X).symm x), hmem x⟩
  have hg : Continuous g := by
    rw [he.isEmbedding.continuous_iff]
    have : Continuous fun x : weakBall 𝕜 X => WeakSpace.map K (x : WeakSpace 𝕜 X) :=
      (WeakSpace.map K).continuous.comp continuous_subtype_val
    exact this.congr fun x => WeakSpace.map_apply K _
  exact continuous_subtype_val.comp hg
lemma continuous_eval_weakStarBall :
    Continuous fun p : X × weakStarBall 𝕜 X => (p.2 : WeakDual 𝕜 X) p.1 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨v₀, f₀⟩
  have h1 : Continuous fun p : X × weakStarBall 𝕜 X => (p.2 : WeakDual 𝕜 X) v₀ :=
    Continuous.comp (g := fun f : WeakDual 𝕜 X => f v₀)
      (WeakBilin.eval_continuous (topDualPairing 𝕜 X) v₀) (continuous_subtype_val.comp continuous_snd)
  have h2 : Tendsto (fun p : X × weakStarBall 𝕜 X => (p.2 : WeakDual 𝕜 X) (p.1 - v₀))
      (𝓝 (v₀, f₀)) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun p : X × weakStarBall 𝕜 X => ‖p.1 - v₀‖) (fun p => ?_) ?_
    · have hp : ‖WeakDual.toStrongDual (p.2 : WeakDual 𝕜 X)‖ ≤ 1 := mem_weakStarBall.mp p.2.2
      calc ‖(p.2 : WeakDual 𝕜 X) (p.1 - v₀)‖
          = ‖WeakDual.toStrongDual (p.2 : WeakDual 𝕜 X) (p.1 - v₀)‖ := rfl
        _ ≤ ‖WeakDual.toStrongDual (p.2 : WeakDual 𝕜 X)‖ * ‖p.1 - v₀‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖p.1 - v₀‖ := by gcongr
        _ = ‖p.1 - v₀‖ := one_mul _
    · have : Continuous fun p : X × weakStarBall 𝕜 X => ‖p.1 - v₀‖ :=
        (continuous_fst.sub continuous_const).norm
      simpa using this.tendsto (v₀, f₀)
  have h3 := (h1.tendsto (v₀, f₀)).add h2
  rw [add_zero] at h3
  refine h3.congr fun p => ?_
  simp [map_sub]
end NormAttainmentPart0
end
section
noncomputable section
open MeasureTheory Filter Topology Set
namespace NormAttainmentPart0
universe u v
variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
namespace OmegaPart0
def pt (ω : OmegaPart0 𝕜 X) : X := (toWeakSpace 𝕜 X).symm ω.1
def fnW (ω : OmegaPart0 𝕜 X) : WeakDual 𝕜 X := ((boolSign ω.2.2 : ℝ) : 𝕜) • (ω.2.1 : WeakDual 𝕜 X)
def fn (ω : OmegaPart0 𝕜 X) : StrongDual 𝕜 X := WeakDual.toStrongDual ω.fnW
lemma fn_apply (ω : OmegaPart0 𝕜 X) (v : X) :
    ω.fn v = ((boolSign ω.2.2 : ℝ) : 𝕜) * (ω.2.1 : WeakDual 𝕜 X) v :=
  rfl
lemma norm_pt_le (ω : OmegaPart0 𝕜 X) : ‖ω.pt‖ ≤ 1 := mem_weakBall.mp ω.1.2
lemma norm_fn_le (ω : OmegaPart0 𝕜 X) : ‖ω.fn‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  have hf : ‖WeakDual.toStrongDual (ω.2.1 : WeakDual 𝕜 X)‖ ≤ 1 := mem_weakStarBall.mp ω.2.1.2
  rw [fn_apply, norm_mul, RCLike.norm_ofReal, abs_boolSign, one_mul]
  calc ‖(ω.2.1 : WeakDual 𝕜 X) v‖ = ‖WeakDual.toStrongDual (ω.2.1 : WeakDual 𝕜 X) v‖ := rfl
    _ ≤ ‖WeakDual.toStrongDual (ω.2.1 : WeakDual 𝕜 X)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖v‖ := by gcongr
lemma continuous_sign : Continuous fun ω : OmegaPart0 𝕜 X => ((boolSign ω.2.2 : ℝ) : 𝕜) :=
  (continuous_of_discreteTopology (f := fun s : Bool => ((boolSign s : ℝ) : 𝕜))).comp
    (continuous_snd.comp continuous_snd)
lemma continuous_fnW : Continuous (fnW : OmegaPart0 𝕜 X → WeakDual 𝕜 X) :=
  continuous_sign.smul (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
lemma isClosed_setOf_norm_pt_sub_le (y : X) (r : ℝ) :
    IsClosed {ω : OmegaPart0 𝕜 X | ‖ω.pt - y‖ ≤ r} :=
  (isClosed_setOf_norm_sub_le y r).preimage (continuous_subtype_val.comp continuous_fst)
lemma isClosed_setOf_norm_fn_sub_le (g : StrongDual 𝕜 X) (r : ℝ) :
    IsClosed {ω : OmegaPart0 𝕜 X | ‖ω.fn - g‖ ≤ r} := by
  have := (WeakDual.isClosed_closedBall g r).preimage continuous_fnW
  convert this using 1
  ext ω
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
  rfl
lemma continuous_fn_apply_pt {K : X →L[𝕜] X} (hK : IsCompactOperator K) :
    Continuous fun ω : OmegaPart0 𝕜 X => ω.fn (K ω.pt) := by
  have h1 : Continuous fun ω : OmegaPart0 𝕜 X => (K ω.pt, ω.2.1) :=
    ((continuous_compactOperator_weakBall hK).comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd)
  have h2 := continuous_eval_weakStarBall.comp h1
  exact (continuous_sign.mul h2).congr fun ω => (fn_apply ω _).symm
def mk (x : X) (hx : ‖x‖ ≤ 1) (f : StrongDual 𝕜 X) (hf : ‖f‖ ≤ 1) (s : Bool) : OmegaPart0 𝕜 X :=
  (⟨toWeakSpace 𝕜 X x, mem_weakBall.mpr (by simpa using hx)⟩,
    ⟨StrongDual.toWeakDual f, mem_weakStarBall.mpr (by simpa using hf)⟩, s)
@[simp] lemma pt_mk (x : X) (hx : ‖x‖ ≤ 1) (f : StrongDual 𝕜 X) (hf : ‖f‖ ≤ 1) (s : Bool) :
    (mk x hx f hf s).pt = x := by
  simp [mk, pt]
lemma fn_mk_apply (x : X) (hx : ‖x‖ ≤ 1) (f : StrongDual 𝕜 X) (hf : ‖f‖ ≤ 1) (s : Bool)
    (v : X) : (mk x hx f hf s).fn v = ((boolSign s : ℝ) : 𝕜) * f v := by
  rw [fn_apply]
  rfl
end OmegaPart0
theorem exists_measure_compactOperator (hX : IsReflexive 𝕜 X) (φ : StrongDual 𝕜 (X →L[𝕜] X)) :
    ∃ (Ω : Type (max u v)) (_ : MeasurableSpace Ω) (ν : Measure Ω) (α : Ω → X)
      (β : Ω → StrongDual 𝕜 X), IsFiniteMeasure ν ∧ (∀ ω, ‖α ω‖ ≤ 1) ∧ (∀ ω, ‖β ω‖ ≤ 1) ∧
      (∀ y r, MeasurableSet {ω | ‖α ω - y‖ ≤ r}) ∧
      (∀ g r, MeasurableSet {ω | ‖β ω - g‖ ≤ r}) ∧
      ∀ K : X →L[𝕜] X, IsCompactOperator K →
        AEStronglyMeasurable (fun ω => β ω (K (α ω))) ν ∧ φ K = ∫ ω, β ω (K (α ω)) ∂ν := by
  let _ : MeasurableSpace (OmegaPart0 𝕜 X) := borel _
  have _ : BorelSpace (OmegaPart0 𝕜 X) := ⟨rfl⟩
  have _ : CompactSpace (OmegaPart0 𝕜 X) := compactSpace_omega hX
  let _ : Module ℝ (compactOperator (RingHom.id 𝕜) X X) :=
    Module.compHom (compactOperator (RingHom.id 𝕜) X X) (algebraMap ℝ 𝕜)
  have hsmul : ∀ (r : ℝ) (K : compactOperator (RingHom.id 𝕜) X X),
      ((r • K : compactOperator (RingHom.id 𝕜) X X) : X →L[𝕜] X) = (r : 𝕜) • (K : X →L[𝕜] X) :=
    fun r K => rfl
  let A : compactOperator (RingHom.id 𝕜) X X →ₗ[ℝ] C(OmegaPart0 𝕜 X, ℝ) :=
    { toFun := fun K => ⟨fun ω => RCLike.re (ω.fn ((K : X →L[𝕜] X) ω.pt)),
        RCLike.continuous_re.comp (OmegaPart0.continuous_fn_apply_pt K.2)⟩
      map_add' := fun K K' => by
        ext ω
        change RCLike.re (ω.fn ((K : X →L[𝕜] X) ω.pt + (K' : X →L[𝕜] X) ω.pt)) = RCLike.re (ω.fn ((K : X →L[𝕜] X) ω.pt)) + RCLike.re (ω.fn ((K' : X →L[𝕜] X) ω.pt))
        rw [map_add, map_add]
      map_smul' := fun r K => by
        ext ω
        simp [hsmul] }
  let ℓ : compactOperator (RingHom.id 𝕜) X X →ₗ[ℝ] ℝ :=
    { toFun := fun K => RCLike.re (φ K)
      map_add' := fun K K' => by simp only [Submodule.coe_add, map_add]
      map_smul' := fun r K => by simp [hsmul] }
  have hA : ∀ K ω, A K ω = RCLike.re (ω.fn ((K : X →L[𝕜] X) ω.pt)) := fun K ω => rfl
  have hpos : ∀ K c, (∀ ω, 0 ≤ A K ω + c) → 0 ≤ ℓ K + c * ‖φ‖ := by
    intro K c hKc
    have hle : ∀ x : X, ‖x‖ ≤ 1 → ‖(K : X →L[𝕜] X) x‖ ≤ c := by
      intro x hx
      obtain ⟨f, hf, hfx⟩ := exists_dual_vector'' 𝕜 ((K : X →L[𝕜] X) x)
      have h1 := hKc (OmegaPart0.mk x hx f hf false)
      rw [hA, OmegaPart0.pt_mk, OmegaPart0.fn_mk_apply, hfx] at h1
      simp only [boolSign_false, RCLike.ofReal_one, neg_mul, one_mul, map_neg,
        RCLike.ofReal_re] at h1
      linarith
    have hc : 0 ≤ c := (norm_nonneg _).trans (hle 0 (by simp))
    have hK : ‖(K : X →L[𝕜] X)‖ ≤ c :=
      ContinuousLinearMap.opNorm_le_of_unit_norm hc fun x hx => hle x hx.le
    have h2 : -RCLike.re (φ K) ≤ ‖φ‖ * c :=
      calc -RCLike.re (φ K) ≤ |RCLike.re (φ K)| := neg_le_abs _
        _ ≤ ‖φ K‖ := RCLike.abs_re_le_norm _
        _ ≤ ‖φ‖ * ‖(K : X →L[𝕜] X)‖ := φ.le_opNorm _
        _ ≤ ‖φ‖ * c := by gcongr
    change 0 ≤ RCLike.re (φ K) + c * ‖φ‖
    linarith
  obtain ⟨ν, hν, -, hνA⟩ := exists_measure_of_nonneg A ℓ ‖φ‖ hpos
  refine ⟨OmegaPart0 𝕜 X, borel _, ν, OmegaPart0.pt, OmegaPart0.fn, hν, OmegaPart0.norm_pt_le, OmegaPart0.norm_fn_le,
    fun y r => (OmegaPart0.isClosed_setOf_norm_pt_sub_le y r).measurableSet,
    fun g r => (OmegaPart0.isClosed_setOf_norm_fn_sub_le g r).measurableSet, fun K hK => ?_⟩
  have hcont := OmegaPart0.continuous_fn_apply_pt (𝕜 := 𝕜) hK
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  have hint : Integrable (fun ω : OmegaPart0 𝕜 X => ω.fn (K ω.pt)) ν :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre : ∀ K' : X →L[𝕜] X, IsCompactOperator K' →
      ∫ ω, RCLike.re ((ω : OmegaPart0 𝕜 X).fn (K' ω.pt)) ∂ν = RCLike.re (φ K') :=
    fun K' hK' => hνA ⟨K', hK'⟩
  have hIK : IsCompactOperator (-(RCLike.I : 𝕜) • K) := hK.smul _
  apply RCLike.ext
  · rw [← integral_re hint, hre K hK]
  · rw [← integral_im hint]
    have := hre _ hIK
    simp only [smul_apply, map_smul, smul_eq_mul, neg_mul, map_neg, RCLike.I_mul_re,
      neg_neg] at this
    rw [this]
end NormAttainmentPart0
end
section
noncomputable section
open MeasureTheory Filter Topology Set
namespace NormAttainmentPart0
variable {𝕜 : Type*} [RCLike 𝕜]
theorem projTensor_eq_top {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X)
    (hz : HasScalarTrace 𝕜 X) : projTensor 𝕜 X = ⊤ := by
  have := separableSpace_dual_of_isReflexive hX
  obtain ⟨z, hzmem, hzI, hzK⟩ := hz
  set I := ContinuousLinearMap.id 𝕜 X
  have hKT : ∀ T : X →L[𝕜] X, IsCompactOperator (T - z T • I) := by
    intro T
    obtain ⟨c, K, hK, rfl⟩ := hT T
    have : z (c • I + K) = c := by
      rw [map_add, map_smul, hzI, hzK K hK, smul_eq_mul, mul_one, add_zero]
    rw [this, add_sub_cancel_left]
    exact hK
  have hnormKT : ∀ T : X →L[𝕜] X, ‖T - z T • I‖ ≤ (1 + ‖z‖) * ‖T‖ := by
    intro T
    calc ‖T - z T • I‖ ≤ ‖T‖ + ‖z T • I‖ := norm_sub_le _ _
      _ ≤ ‖T‖ + ‖z T‖ * ‖I‖ := by gcongr; exact ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ ‖T‖ + ‖z‖ * ‖T‖ * 1 := by
          gcongr
          · exact z.le_opNorm T
          · exact ContinuousLinearMap.norm_id_le
      _ = (1 + ‖z‖) * ‖T‖ := by ring
  rw [eq_top_iff]
  intro φ _
  suffices hχ : φ - φ I • z ∈ projTensor 𝕜 X by
    simpa using add_mem hχ (Submodule.smul_mem _ (φ I) hzmem)
  obtain ⟨Ω, _, ν, α, β, hν, hα, hβ, hαm, hβm, hrep⟩ := exists_measure_compactOperator hX φ
  rw [← SetLike.mem_coe, ← isClosed_projTensor.closure_eq]
  refine (Metric.mem_closure_iff (α := StrongDual 𝕜 (X →L[𝕜] X))).mpr fun δ hδ => ?_
  set C := 3 * (1 + ‖z‖) * (ν.real univ + 1)
  have hC : 0 < C := by positivity
  set ε := min 1 (δ / (2 * C))
  have hε : 0 < ε := lt_min one_pos (div_pos hδ (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεC : ε * C ≤ δ / 2 := by
    calc ε * C ≤ δ / (2 * C) * C := by gcongr; exact min_le_right _ _
      _ = δ / 2 := by field_simp
  obtain ⟨w, hw, hwT⟩ := exists_mem_projTensor_norm_integral_sub_le ν α β hα hβ hαm hβm hε
  refine ⟨w - w I • z, sub_mem hw (Submodule.smul_mem _ _ hzmem), ?_⟩
  have key : ∀ T : X →L[𝕜] X, ‖((φ - φ I • z) - (w - w I • z)) T‖ ≤
      ε * (2 + ε) * (1 + ‖z‖) * ν.real univ * ‖T‖ := by
    intro T
    obtain ⟨hmeas, hφ⟩ := hrep _ (hKT T)
    have h1 : ((φ - φ I • z) - (w - w I • z)) T = φ (T - z T • I) - w (T - z T • I) := by
      simp only [sub_apply, smul_apply, smul_eq_mul, map_sub, map_smul]
      ring
    rw [h1, hφ]
    calc ‖∫ ω, β ω ((T - z T • I) (α ω)) ∂ν - w (T - z T • I)‖
        ≤ ε * (2 + ε) * ‖T - z T • I‖ * ν.real univ := hwT _ hmeas
      _ ≤ ε * (2 + ε) * ((1 + ‖z‖) * ‖T‖) * ν.real univ := by gcongr; exact hnormKT T
      _ = ε * (2 + ε) * (1 + ‖z‖) * ν.real univ * ‖T‖ := by ring
  refine (dist_eq_norm (E := StrongDual 𝕜 (X →L[𝕜] X)) _ _).trans_lt ?_
  calc ‖(φ - φ I • z) - (w - w I • z)‖ ≤ ε * (2 + ε) * (1 + ‖z‖) * ν.real univ :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) key
    _ ≤ ε * C := by
        have h3 : 2 + ε ≤ 3 := by linarith
        have h4 : ν.real univ ≤ ν.real univ + 1 := by linarith
        calc ε * (2 + ε) * (1 + ‖z‖) * ν.real univ ≤ ε * 3 * (1 + ‖z‖) * (ν.real univ + 1) := by
              gcongr
          _ = ε * C := by ring
    _ ≤ δ / 2 := hεC
    _ < δ := by linarith
theorem isReflexive_opSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    (hT : IsScalarPlusCompact 𝕜 X) (hz : HasScalarTrace 𝕜 X) :
    IsReflexive 𝕜 (X →L[𝕜] X) :=
  isReflexive_opSpace_of_projTensor_eq_top hX (projTensor_eq_top hX hT hz)
end NormAttainmentPart0
end
section
noncomputable section
open Filter Topology
namespace NormAttainmentPart0
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
theorem WeakTendsto.prodMk {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {u : ℕ → E}
    {v : ℕ → F} {x : E} {y : F} (hu : WeakTendsto 𝕜 u x) (hv : WeakTendsto 𝕜 v y) :
    WeakTendsto 𝕜 (fun n => (u n, v n)) (x, y) := by
  intro ψ
  have h : ∀ (a : E) (b : F), ψ (a, b) = ψ.comp (ContinuousLinearMap.inl 𝕜 E F) a +
      ψ.comp (ContinuousLinearMap.inr 𝕜 E F) b := by
    intro a b
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add]
    simp
  simp only [h]
  exact (hu _).add (hv _)
theorem exists_convexCombination_sum_norm_le {a : ℕ → E} (ha : WeakTendsto 𝕜 a 0) (k₀ : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset ℕ) (w : ℕ → ℝ), (∀ k ∈ S, k₀ ≤ k) ∧ (∀ k, 0 ≤ w k) ∧ ∑ k ∈ S, w k = 1 ∧
      ∀ ψ : StrongDual 𝕜 E, ∑ k ∈ S, w k * ‖ψ (a k)‖ ≤ ε * ‖ψ‖ := by
  classical
  obtain ⟨M, hM⟩ := ha.exists_norm_le
  let K : Set (WeakDual 𝕜 E) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1
  have : CompactSpace K := isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall 0 1)
  have hK : ∀ φ : K, ‖WeakDual.toStrongDual (φ : WeakDual 𝕜 E)‖ ≤ 1 := fun φ => by
    have h := φ.2
    rwa [Set.mem_preimage, mem_closedBall_zero_iff] at h
  let f : ℕ → C(K, ℝ) := fun k =>
    ⟨fun φ => ‖(φ : WeakDual 𝕜 E) (a k)‖,
      ((WeakBilin.eval_continuous (topDualPairing 𝕜 E) (a k)).comp continuous_subtype_val).norm⟩
  have hfapp : ∀ k φ, f k φ = ‖WeakDual.toStrongDual (φ : WeakDual 𝕜 E) (a k)‖ :=
    fun k φ => rfl
  have hf : WeakTendsto ℝ f 0 := by
    refine weakTendsto_zero_of_tendsto_pointwise (C := max M 0) (fun k => ?_) fun φ => ?_
    · refine (ContinuousMap.norm_le _ (le_max_right _ _)).2 fun φ => ?_
      rw [hfapp, norm_norm]
      calc ‖WeakDual.toStrongDual (φ : WeakDual 𝕜 E) (a k)‖
          ≤ ‖WeakDual.toStrongDual (φ : WeakDual 𝕜 E)‖ * ‖a k‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * max M 0 :=
            mul_le_mul (hK φ) ((hM k).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
        _ = max M 0 := one_mul _
    · have := (ha (WeakDual.toStrongDual (φ : WeakDual 𝕜 E))).norm
      simpa [hfapp] using this
  obtain ⟨s, w, hs, hw0, hw1, hsmall⟩ := exists_convexCombination_norm_lt hf k₀ hε
  have hsum : ∀ ψ' : StrongDual 𝕜 E, ‖ψ'‖ ≤ 1 → ∑ k ∈ s, w k * ‖ψ' (a k)‖ ≤ ε := by
    intro ψ' hψ'
    let φ : K := ⟨StrongDual.toWeakDual ψ', by simpa [K] using hψ'⟩
    have h1 := (ContinuousMap.norm_coe_le_norm _ φ).trans hsmall.le
    have h2 : (∑ n ∈ s, ((w n : ℝ) : ℝ) • f n) φ = ∑ k ∈ s, w k * ‖ψ' (a k)‖ := by
      simp [hfapp, φ]
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    rw [h2] at h1
    exact (Real.le_norm_self _).trans h1
  refine ⟨s, fun k => if k ∈ s then w k else 0, hs, fun k => ?_, ?_, fun ψ => ?_⟩
  · dsimp only
    split_ifs with h
    exacts [hw0 k h, le_rfl]
  · rw [← hw1]
    exact Finset.sum_congr rfl fun k hk => by simp [hk]
  · have hsum' : ∑ k ∈ s, (if k ∈ s then w k else 0) * ‖ψ (a k)‖ =
        ∑ k ∈ s, w k * ‖ψ (a k)‖ :=
      Finset.sum_congr rfl fun k hk => by simp [hk]
    rw [hsum']
    rcases eq_or_ne ψ 0 with rfl | hψ
    · simp
    have hψpos : 0 < ‖ψ‖ := norm_pos_iff.2 hψ
    have h := hsum (((‖ψ‖⁻¹ : ℝ) : 𝕜) • ψ) (by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hψpos),
        inv_mul_cancel₀ hψpos.ne'])
    have h' : ∑ k ∈ s, w k * ‖(((‖ψ‖⁻¹ : ℝ) : 𝕜) • ψ) (a k)‖ =
        ‖ψ‖⁻¹ * ∑ k ∈ s, w k * ‖ψ (a k)‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.2 hψpos)]
      ring
    rw [h', inv_mul_le_iff₀ hψpos] at h
    linarith
theorem exists_convexCombination_sum_norm_le_three {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {a : ℕ → E}
    {b : ℕ → StrongDual 𝕜 F} {c : ℕ → StrongDual 𝕜 G} (ha : WeakTendsto 𝕜 a 0)
    (hb : WeakTendsto 𝕜 b 0) (hc : WeakTendsto 𝕜 c 0) (k₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset ℕ) (w : ℕ → ℝ), (∀ k ∈ S, k₀ ≤ k) ∧ (∀ k, 0 ≤ w k) ∧ ∑ k ∈ S, w k = 1 ∧
      (∀ g : StrongDual 𝕜 E, ∑ k ∈ S, w k * ‖g (a k)‖ ≤ ε * ‖g‖) ∧
      (∀ y : F, ∑ k ∈ S, w k * ‖b k y‖ ≤ ε * ‖y‖) ∧
      (∀ t : G, ∑ k ∈ S, w k * ‖c k t‖ ≤ ε * ‖t‖) := by
  obtain ⟨S, w, hS, hw0, hw1, hsum⟩ :=
    exists_convexCombination_sum_norm_le (ha.prodMk (hb.prodMk hc)) k₀ hε
  refine ⟨S, w, hS, hw0, hw1, fun g => ?_, fun y => ?_, fun t => ?_⟩
  · let ψ : StrongDual 𝕜 (E × StrongDual 𝕜 F × StrongDual 𝕜 G) :=
      g.comp (ContinuousLinearMap.fst 𝕜 E _)
    have hn : ‖ψ‖ ≤ ‖g‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun q =>
      (g.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fst_le q) (norm_nonneg _))
    exact (hsum ψ).trans (mul_le_mul_of_nonneg_left hn hε.le)
  · let ψ : StrongDual 𝕜 (E × StrongDual 𝕜 F × StrongDual 𝕜 G) :=
      (NormedSpace.inclusionInDoubleDual 𝕜 F y).comp
        ((ContinuousLinearMap.fst 𝕜 _ _).comp (ContinuousLinearMap.snd 𝕜 E _))
    have hn : ‖ψ‖ ≤ ‖y‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun q => by
      rw [mul_comm]
      exact (q.2.1.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((norm_fst_le q.2).trans (norm_snd_le q)) (norm_nonneg _))
    exact (hsum ψ).trans (mul_le_mul_of_nonneg_left hn hε.le)
  · let ψ : StrongDual 𝕜 (E × StrongDual 𝕜 F × StrongDual 𝕜 G) :=
      (NormedSpace.inclusionInDoubleDual 𝕜 G t).comp
        ((ContinuousLinearMap.snd 𝕜 _ _).comp (ContinuousLinearMap.snd 𝕜 E _))
    have hn : ‖ψ‖ ≤ ‖t‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun q => by
      rw [mul_comm]
      exact (q.2.2.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((norm_snd_le q.2).trans (norm_snd_le q)) (norm_nonneg _))
    exact (hsum ψ).trans (mul_le_mul_of_nonneg_left hn hε.le)
end NormAttainmentPart0
end
section
noncomputable section
open Filter Topology
namespace NormAttainmentPart0
theorem exists_strictMono_pairwise {S : ℕ → Prop} (hS : ∀ᶠ k in atTop, S k)
    {Q : ℕ → ℕ → Prop} (hQ : ∀ j, ∀ᶠ k in atTop, Q j k ∧ Q k j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ i, S (φ i)) ∧ ∀ i j, i ≠ j → Q (φ i) (φ j) := by
  classical
  have h : ∀ F : Finset ℕ, ∃ k, S k ∧ ∀ j ∈ F, j < k ∧ Q j k ∧ Q k j := fun F =>
    (hS.and ((eventually_all_finset F).2 fun j _ =>
      (eventually_gt_atTop j).and (hQ j))).exists
  choose next hnext using h
  let F : ℕ → Finset ℕ := fun n =>
    Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun _ F => insert (next F) F) n
  have hF : ∀ n, F (n + 1) = insert (next (F n)) (F n) := fun n => rfl
  have hmem : ∀ i j, i < j → next (F i) ∈ F j := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      rw [hF]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | h
      · exact Finset.mem_insert_of_mem (ih h)
      · subst h
        exact Finset.mem_insert_self _ _
  have key : ∀ i j, i < j → next (F i) < next (F j) ∧ Q (next (F i)) (next (F j)) ∧
      Q (next (F j)) (next (F i)) := fun i j hij => (hnext (F j)).2 _ (hmem i j hij)
  refine ⟨fun n => next (F n), fun i j hij => (key i j hij).1, fun i => (hnext (F i)).1,
    fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact (key i j h).2.1
  · exact (key j i h).2.2
section Accum
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
def accum (step : ℕ → Finset α × Finset β → Finset α × Finset β) : ℕ → Finset α × Finset β
  | 0 => (∅, ∅)
  | n + 1 => ((accum step n).1 ∪ (step n (accum step n)).1,
      (accum step n).2 ∪ (step n (accum step n)).2)
theorem accum_mono (step : ℕ → Finset α × Finset β → Finset α × Finset β) {m n : ℕ}
    (h : m ≤ n) : (accum step m).1 ⊆ (accum step n).1 ∧ (accum step m).2 ⊆ (accum step n).2 := by
  induction h with
  | refl => exact ⟨subset_rfl, subset_rfl⟩
  | step _ ih => exact ⟨ih.1.trans Finset.subset_union_left, ih.2.trans Finset.subset_union_left⟩
theorem step_subset_accum (step : ℕ → Finset α × Finset β → Finset α × Finset β) {m n : ℕ}
    (h : m < n) : (step m (accum step m)).1 ⊆ (accum step n).1 ∧
      (step m (accum step m)).2 ⊆ (accum step n).2 := by
  have h1 := accum_mono step (Nat.succ_le_of_lt h)
  exact ⟨Finset.subset_union_right.trans h1.1, Finset.subset_union_right.trans h1.2⟩
end Accum
theorem exists_accum_choice {α β : Type*} {Fam : ℕ → Finset α × Finset β → Type*}
    (hne : ∀ n s, Nonempty (Fam n s)) (out : ∀ n s, Fam n s → Finset α × Finset β) :
    ∃ (st : ℕ → Finset α × Finset β) (G : ∀ n, Fam n (st n)), ∀ m n, m < n →
      (out m (st m) (G m)).1 ⊆ (st n).1 ∧ (out m (st m) (G m)).2 ⊆ (st n).2 := by
  classical
  let step : ℕ → Finset α × Finset β → Finset α × Finset β := fun n s =>
    out n s (Classical.choice (hne n s))
  exact ⟨accum step, fun n => Classical.choice (hne n (accum step n)),
    fun m n h => step_subset_accum step h⟩
theorem exists_forall_norm_le_of_denseRange {E G ι : Type*} [PseudoMetricSpace E]
    [SeminormedAddCommGroup G] {I : ℕ → ι → Prop} {L : ℕ → ι → E → G} {C : ℝ}
    (hL : ∀ n i, I n i → ∀ x y, ‖L n i x - L n i y‖ ≤ C * dist x y) {d : ℕ → E}
    (hd : DenseRange d) (hsmall : ∀ n i, I n i → ∀ j ≤ n, ‖L n i (d j)‖ ≤ 1 / ((n : ℝ) + 1))
    (x : E) {ε : ℝ} (hε : 0 < ε) : ∃ n₀, ∀ n ≥ n₀, ∀ i, I n i → ‖L n i x‖ ≤ ε := by
  have hC : 0 < |C| + 1 := by positivity
  obtain ⟨j, hj⟩ := hd.exists_dist_lt x (show 0 < ε / (2 * (|C| + 1)) by positivity)
  obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
  refine ⟨max j n₁, fun n hn i hi => ?_⟩
  have h1 := hsmall n i hi j (le_of_max_le_left hn)
  have h2 := hL n i hi x (d j)
  have h3 : 1 / ((n : ℝ) + 1) ≤ 1 / ((n₁ : ℝ) + 1) := by
    gcongr
    exact_mod_cast le_of_max_le_right hn
  have h4 : C * dist x (d j) ≤ ε / 2 := by
    calc C * dist x (d j) ≤ (|C| + 1) * dist x (d j) :=
          mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) dist_nonneg
      _ ≤ (|C| + 1) * (ε / (2 * (|C| + 1))) := by gcongr
      _ = ε / 2 := by field_simp
  calc ‖L n i x‖ ≤ ‖L n i x - L n i (d j)‖ + ‖L n i (d j)‖ := norm_le_norm_sub_add _ _
    _ ≤ ε := by linarith
end NormAttainmentPart0
end
section
noncomputable section
open Filter Topology
namespace NormAttainmentPart0
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
theorem exists_partition [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    (N : EquivNormPart0 𝕜 X) (ρ : ℝ) {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    Nonempty (PartitionPart0 N ρ r d) := by
  classical
  have := separableSpace_dual_of_isReflexive hX
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq (X × StrongDual 𝕜 X × 𝕜)
  let q' : ℕ → ParamPart0 𝕜 X := fun n => ⟨(q n).1, (q n).2.1, (q n).2.2⟩
  have hdense : ∀ (p : ParamPart0 𝕜 X) {ε : ℝ}, 0 < ε → ∃ n, ParamPart0.D N p (q' n) < ε := by
    intro p ε hε
    have hu := N.upper_pos
    have hu' := N.dual.upper_pos
    set L := N.upper + N.dual.upper + 1 with hLdef
    have hL : 0 < L := by positivity
    obtain ⟨n, hn⟩ := hq.exists_dist_lt (p.x, p.f, p.a) (div_pos hε hL)
    rw [Prod.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm] at hn
    have h1 : ‖p.x - (q n).1‖ < ε / L := (le_max_left _ _).trans_lt hn
    have h2 : ‖p.f - (q n).2.1‖ < ε / L :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn
    have h3 : ‖p.a - (q n).2.2‖ < ε / L :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hn
    refine ⟨n, ?_⟩
    calc ParamPart0.D N p (q' n)
        = N (p.x - (q n).1) + N.dual (p.f - (q n).2.1) + ‖p.a - (q n).2.2‖ := rfl
      _ ≤ N.upper * ‖p.x - (q n).1‖ + N.dual.upper * ‖p.f - (q n).2.1‖ +
          ‖p.a - (q n).2.2‖ := by
        gcongr
        · exact N.le_upper_mul _
        · exact N.dual.le_upper_mul _
      _ < N.upper * (ε / L) + N.dual.upper * (ε / L) + ε / L := by gcongr
      _ = ε := by rw [hLdef]; field_simp
  let reg : ParamPart0 𝕜 X → ℕ := fun p => Nat.find (hdense p (half_pos hr))
  let cel : ParamPart0 𝕜 X → ℕ := fun p => Nat.find (hdense p (half_pos hd))
  have hreg : ∀ p, ParamPart0.D N p (q' (reg p)) < r / 2 := fun p =>
    Nat.find_spec (hdense p (half_pos hr))
  have hreg_min : ∀ p i, i < reg p → ¬ ParamPart0.D N p (q' i) < r / 2 := fun p i hi =>
    Nat.find_min (hdense p (half_pos hr)) hi
  have hcel : ∀ p, ParamPart0.D N p (q' (cel p)) < d / 2 := fun p =>
    Nat.find_spec (hdense p (half_pos hd))
  let active : ℕ → ℕ → Prop := fun n m =>
    ∃ p : ParamPart0 𝕜 X, p.IsGood N ρ ∧ reg p = n ∧ cel p = m
  let rep : ℕ → ℕ → ParamPart0 𝕜 X := fun n m => if h : active n m then h.choose else ⟨0, 0, 0⟩
  have hrep : ∀ n m, active n m →
      (rep n m).IsGood N ρ ∧ reg (rep n m) = n ∧ cel (rep n m) = m := by
    intro n m h
    simp only [rep, dite_eq_leftPart0 h]
    exact h.choose_spec
  let base : ℕ → ParamPart0 𝕜 X := fun n =>
    if h : ∃ m, active n m then rep n h.choose else ⟨0, 0, 0⟩
  have hbase : ∀ n m, active n m → (base n).IsGood N ρ ∧ reg (base n) = n := by
    intro n m h
    have h' : ∃ m, active n m := ⟨m, h⟩
    simp only [base, dite_eq_leftPart0 h']
    exact ⟨(hrep n _ h'.choose_spec).1, (hrep n _ h'.choose_spec).2.1⟩
  refine ⟨⟨active, rep, base, fun n m => ?_, fun n => ?_, fun p hp => ?_,
    fun n m h => (hrep n m h).1, fun n m h => (hbase n m h).1, fun n m h => ?_, fun q₀ => ?_⟩⟩
  · by_cases h : active n m
    · exact (hrep n m h).1.isParam
    · simp only [rep, dite_eq_rightPart0 h]
      exact ParamPart0.IsParam.zero
  · by_cases h : ∃ m, active n m
    · simp only [base, dite_eq_leftPart0 h]
      exact (hrep n _ h.choose_spec).1.isParam
    · simp only [base, dite_eq_rightPart0 h]
      exact ParamPart0.IsParam.zero
  · have hact : active (reg p) (cel p) := ⟨p, hp, rfl, rfl⟩
    refine ⟨reg p, cel p, hact, ?_⟩
    have h1 := hcel p
    have h2 := hcel (rep (reg p) (cel p))
    rw [(hrep _ _ hact).2.2] at h2
    have h3 := ParamPart0.D_triangle (N := N) p (q' (cel p)) (rep (reg p) (cel p))
    rw [ParamPart0.D_comm (q' _)] at h3
    linarith
  · have h1 := hreg (rep n m)
    rw [(hrep n m h).2.1] at h1
    have h2 := hreg (base n)
    rw [(hbase n m h).2] at h2
    have h3 := ParamPart0.D_triangle (N := N) (rep n m) (q' n) (base n)
    rw [ParamPart0.D_comm (q' n)] at h3
    linarith
  · obtain ⟨i, hi⟩ := hdense q₀ (show 0 < r / 4 by positivity)
    refine ⟨i + 1, fun n m h hn => ?_⟩
    have hlt : i < reg (rep n m) := by
      rw [(hrep n m h).2.1]
      omega
    have h1 := not_lt.1 (hreg_min (rep n m) i hlt)
    have h2 := ParamPart0.D_triangle (N := N) (rep n m) q₀ (q' i)
    linarith
structure ResidualFamily (N : EquivNormPart0 𝕜 X) (z : StrongDual 𝕜 (X →L[𝕜] X)) (p : ParamPart0 𝕜 X)
    (ε : ℝ) (xs : Finset X) (fs : Finset (StrongDual 𝕜 X)) where
  R : Finset ℕ
  u : ℕ → X
  v : ℕ → StrongDual 𝕜 X
  w : ℕ → ℝ
  norm_add_u : ∀ k ∈ R, N (p.x + u k) ≤ 1
  dual_add_v : ∀ k ∈ R, N.dual (p.f + v k) ≤ 1
  diag : ∀ k ∈ R, ‖v k (u k) - p.c‖ ≤ ε
  offdiag : ∀ k ∈ R, ∀ k' ∈ R, k ≠ k' → ‖v k' (u k)‖ ≤ ε
  head : ∀ k ∈ R, ‖p.f (u k)‖ ≤ ε ∧ ‖v k p.x‖ ≤ ε
  test_x : ∀ k ∈ R, ∀ x ∈ xs, ‖v k x‖ ≤ ε
  test_f : ∀ k ∈ R, ∀ φ ∈ fs, ‖φ (u k)‖ ≤ ε
  w_nonneg : ∀ k, 0 ≤ w k
  w_sum : ∑ k ∈ R, w k = 1
  mazur_u : N (∑ k ∈ R, ((w k : ℝ) : 𝕜) • u k) ≤ ε
  mazur_v : N.dual (∑ k ∈ R, ((w k : ℝ) : 𝕜) • v k) ≤ ε
  mazur_uv : ∀ T : X →L[𝕜] X,
    ‖∑ k ∈ R, ((w k : ℝ) : 𝕜) * v k (T (u k)) - p.c * z T‖ ≤ ε * N.opNorm T
  abs_u : ∀ g : StrongDual 𝕜 X, N.dual g ≤ 1 → ∑ k ∈ R, w k * ‖g (u k)‖ ≤ ε ^ 2
  abs_v : ∀ y : X, N y ≤ 1 → ∑ k ∈ R, w k * ‖v k y‖ ≤ ε ^ 2
theorem exists_residual_seq [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    (hT : IsScalarPlusCompact 𝕜 X) {N : EquivNormPart0 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {p : ParamPart0 𝕜 X}
    (hp : p.IsParam N) (xs : Finset X) (fs : Finset (StrongDual 𝕜 X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : ℕ → X) (v : ℕ → StrongDual 𝕜 X), (∀ k, N (p.x + u k) ≤ 1) ∧
      (∀ k, N.dual (p.f + v k) ≤ 1) ∧ WeakTendsto 𝕜 u 0 ∧ WeakStarTendsto v 0 ∧
      (∀ T : X →L[𝕜] X, Tendsto (fun k => v k (T (u k))) atTop (𝓝 (p.c * z T))) ∧
      (∀ k, ‖v k (u k) - p.c‖ ≤ ε) ∧ (∀ k k', k ≠ k' → ‖v k' (u k)‖ ≤ ε) ∧
      (∀ k, ‖p.f (u k)‖ ≤ ε ∧ ‖v k p.x‖ ≤ ε) ∧ (∀ k, ∀ x ∈ xs, ‖v k x‖ ≤ ε) ∧
      (∀ k, ∀ φ ∈ fs, ‖φ (u k)‖ ≤ ε) := by
  obtain ⟨y, g, hy, hg, hyx, hgf, ha⟩ := hp
  set u : ℕ → X := fun k => y k - p.x with hudef
  set v : ℕ → StrongDual 𝕜 X := fun k => g k - p.f with hvdef
  have hu0 : WeakTendsto 𝕜 u 0 := weakTendsto_sub_iff.1 hyx
  have hv0 : WeakStarTendsto v 0 := by
    simpa [hvdef] using hgf.sub (WeakStarTendsto.const p.f)
  have huv : ∀ T : X →L[𝕜] X, Tendsto (fun k => v k (T (u k))) atTop (𝓝 (p.c * z T)) := by
    intro T
    have h1 := ParamPart0.tendsto_apply_of_defining hT hz1 hzK hg hyx hgf ha T
    have h2 : Tendsto (fun k => g k (T p.x)) atTop (𝓝 (p.f (T p.x))) := hgf (T p.x)
    have h3 : Tendsto (fun k => p.f (T (y k))) atTop (𝓝 (p.f (T p.x))) := hyx (p.f.comp T)
    have h4 := ((h1.sub h2).sub h3).add_const (p.f (T p.x))
    have hlim : p.W z T - p.f (T p.x) - p.f (T p.x) + p.f (T p.x) = p.c * z T := by
      rw [ParamPart0.W_apply]
      ring
    rw [hlim] at h4
    refine h4.congr fun k => ?_
    simp only [hudef, hvdef, map_sub, sub_apply]
    ring
  have hdiag : Tendsto (fun k => v k (u k)) atTop (𝓝 p.c) := by
    simpa [hz1] using huv (ContinuousLinearMap.id 𝕜 X)
  have hev : ∀ {t : ℕ → 𝕜} {c : 𝕜}, Tendsto t atTop (𝓝 c) → ∀ᶠ k in atTop, ‖t k - c‖ ≤ ε :=
    fun h => (h.eventually (Metric.closedBall_mem_nhds _ hε)).mono fun k hk => by
      rwa [dist_eq_norm] at hk
  have hev0 : ∀ {t : ℕ → 𝕜}, Tendsto t atTop (𝓝 0) → ∀ᶠ k in atTop, ‖t k‖ ≤ ε :=
    fun h => (hev h).mono fun k hk => by rwa [sub_zero] at hk
  have hu0' : ∀ φ : StrongDual 𝕜 X, Tendsto (fun k => φ (u k)) atTop (𝓝 0) := fun φ => by
    simpa using hu0 φ
  have hv0' : ∀ x : X, Tendsto (fun k => v k x) atTop (𝓝 0) := fun x => by
    simpa using hv0 x
  have hS : ∀ᶠ k in atTop, ‖v k (u k) - p.c‖ ≤ ε ∧ (‖p.f (u k)‖ ≤ ε ∧ ‖v k p.x‖ ≤ ε) ∧
      (∀ x ∈ xs, ‖v k x‖ ≤ ε) ∧ ∀ φ ∈ fs, ‖φ (u k)‖ ≤ ε :=
    (hev hdiag).and (((hev0 (hu0' p.f)).and (hev0 (hv0' p.x))).and
      (((eventually_all_finset xs).2 fun x _ => hev0 (hv0' x)).and
        ((eventually_all_finset fs).2 fun φ _ => hev0 (hu0' φ))))
  have hQ : ∀ j, ∀ᶠ k in atTop, ‖v k (u j)‖ ≤ ε ∧ ‖v j (u k)‖ ≤ ε := fun j =>
    (hev0 (hv0' (u j))).and (hev0 (hu0' (v j)))
  obtain ⟨χ, hχ, hSχ, hQχ⟩ :=
    exists_strictMono_pairwise hS (Q := fun a b => ‖v b (u a)‖ ≤ ε) hQ
  refine ⟨fun k => u (χ k), fun k => v (χ k), fun k => ?_, fun k => ?_,
    hu0.comp_strictMono hχ, hv0.comp_strictMono hχ, fun T => (huv T).comp hχ.tendsto_atTop,
    fun k => (hSχ k).1, fun k k' hkk' => hQχ k k' hkk', fun k => (hSχ k).2.1,
    fun k => (hSχ k).2.2.1, fun k => (hSχ k).2.2.2⟩
  · simpa only [hudef, add_sub_cancel] using hy (χ k)
  · simpa only [hvdef, add_sub_cancel] using hg (χ k)
theorem exists_mazur [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    (hT : IsScalarPlusCompact 𝕜 X) (hz : HasScalarTrace 𝕜 X) (N : EquivNormPart0 𝕜 X)
    {u : ℕ → X} {v : ℕ → StrongDual 𝕜 X} {B : ℝ} (hu : ∀ k, N (u k) ≤ B)
    (hv : ∀ k, N.dual (v k) ≤ B) (hu0 : WeakTendsto 𝕜 u 0) (hv0 : WeakStarTendsto v 0)
    {Φ : StrongDual 𝕜 (X →L[𝕜] X)} (huv : ∀ T, Tendsto (fun k => v k (T (u k))) atTop (𝓝 (Φ T)))
    (k₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset ℕ) (w : ℕ → ℝ), (∀ k ∈ S, k₀ ≤ k) ∧ (∀ k, 0 ≤ w k) ∧ ∑ k ∈ S, w k = 1 ∧
      N (∑ k ∈ S, ((w k : ℝ) : 𝕜) • u k) ≤ ε ∧ N.dual (∑ k ∈ S, ((w k : ℝ) : 𝕜) • v k) ≤ ε ∧
      (∀ T : X →L[𝕜] X, ‖∑ k ∈ S, ((w k : ℝ) : 𝕜) * v k (T (u k)) - Φ T‖ ≤ ε * N.opNorm T) ∧
      (∀ g : StrongDual 𝕜 X, N.dual g ≤ 1 → ∑ k ∈ S, w k * ‖g (u k)‖ ≤ ε) ∧
      (∀ y : X, N y ≤ 1 → ∑ k ∈ S, w k * ‖v k y‖ ≤ ε) := by
  have hL : IsReflexive 𝕜 (X →L[𝕜] X) := isReflexive_opSpace hX hT hz
  have hlam : WeakTendsto 𝕜 (fun k => ev (u k) (v k) - Φ) 0 := by
    refine weakTendsto_of_weakStarTendsto hL fun T => ?_
    simpa [ev] using (huv T).sub_const (Φ T)
  have hl₁ := N.dual.lower_pos
  have hl₂ := N.lower_pos
  have hl₃ := N.upper_pos
  set C : ℝ := N.dual.lower⁻¹ + N.lower⁻¹ + N.upper * N.lower⁻¹ + 1 with hCdef
  have hC : 0 < C := by positivity
  have hC₀ : 0 ≤ N.lower⁻¹ := inv_nonneg.2 hl₂.le
  have hC₀' : 0 ≤ N.upper * N.lower⁻¹ := mul_nonneg hl₃.le hC₀
  have hC₁ : N.dual.lower⁻¹ ≤ C := by rw [hCdef]; linarith
  have hC₂ : N.lower⁻¹ ≤ C := by rw [hCdef]; linarith [inv_nonneg.2 hl₁.le]
  have hC₃ : N.upper * N.lower⁻¹ ≤ C := by rw [hCdef]; linarith [inv_nonneg.2 hl₁.le]
  have hεC : ∀ a, 0 ≤ a → a ≤ C → ε / C * a ≤ ε := fun a ha0 haC => by
    rw [div_mul_eq_mul_div, div_le_iff₀ hC]
    nlinarith
  obtain ⟨S, w, hS, hw0, hw1, hg, hy, hT'⟩ := exists_convexCombination_sum_norm_le_three hu0
    (weakTendsto_of_weakStarTendsto hX hv0) hlam k₀ (div_pos hε hC)
  simp only [sub_apply, ev, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply] at hT'
  have hsumle : ∀ c : ℕ → 𝕜, ‖∑ k ∈ S, ((w k : ℝ) : 𝕜) * c k‖ ≤ ∑ k ∈ S, w k * ‖c k‖ :=
    fun c => (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => by
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hw0 k)]))
  refine ⟨S, w, hS, hw0, hw1, ?_, ?_, fun T => ?_, fun g hg1 => ?_, fun y hy1 => ?_⟩
  · obtain ⟨g, hg1, hgx⟩ := N.exists_dual_le_one (∑ k ∈ S, ((w k : ℝ) : 𝕜) • u k)
    have hgn : ‖g‖ ≤ N.dual.lower⁻¹ := (N.dual.norm_le_mul g).trans
      (mul_le_of_le_one_right (inv_nonneg.2 hl₁.le) hg1)
    calc N (∑ k ∈ S, ((w k : ℝ) : 𝕜) • u k) = ‖g (∑ k ∈ S, ((w k : ℝ) : 𝕜) • u k)‖ := by
          rw [hgx, RCLike.norm_ofReal, abs_of_nonneg (N.nonneg _)]
      _ = ‖∑ k ∈ S, ((w k : ℝ) : 𝕜) * g (u k)‖ := by simp [map_sum, map_smul]
      _ ≤ ∑ k ∈ S, w k * ‖g (u k)‖ := hsumle _
      _ ≤ ε / C * ‖g‖ := hg g
      _ ≤ ε / C * N.dual.lower⁻¹ := mul_le_mul_of_nonneg_left hgn (div_pos hε hC).le
      _ ≤ ε := hεC _ (inv_nonneg.2 hl₁.le) hC₁
  · refine N.dual_le hε.le fun x => ?_
    calc ‖(∑ k ∈ S, ((w k : ℝ) : 𝕜) • v k) x‖ = ‖∑ k ∈ S, ((w k : ℝ) : 𝕜) * v k x‖ := by
          simp
      _ ≤ ∑ k ∈ S, w k * ‖v k x‖ := hsumle _
      _ ≤ ε / C * ‖x‖ := hy x
      _ ≤ ε / C * (N.lower⁻¹ * N x) :=
          mul_le_mul_of_nonneg_left (N.norm_le_mul x) (div_pos hε hC).le
      _ = ε / C * N.lower⁻¹ * N x := by ring
      _ ≤ ε * N x := mul_le_mul_of_nonneg_right
          (hεC _ hC₀ hC₂)
          (N.nonneg x)
  · have hsplit : ∑ k ∈ S, ((w k : ℝ) : 𝕜) * v k (T (u k)) - Φ T =
        ∑ k ∈ S, ((w k : ℝ) : 𝕜) * (v k (T (u k)) - Φ T) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← RCLike.ofReal_sum, hw1,
        RCLike.ofReal_one, one_mul]
    rw [hsplit]
    calc _ ≤ ∑ k ∈ S, w k * ‖v k (T (u k)) - Φ T‖ := hsumle _
      _ ≤ ε / C * ‖T‖ := hT' T
      _ ≤ ε / C * (N.upper * N.lower⁻¹ * N.opNorm T) :=
          mul_le_mul_of_nonneg_left (N.norm_le_opNorm_mul T) (div_pos hε hC).le
      _ = ε / C * (N.upper * N.lower⁻¹) * N.opNorm T := by ring
      _ ≤ ε * N.opNorm T := mul_le_mul_of_nonneg_right
          (hεC _ hC₀' hC₃)
          (N.opNorm_nonneg T)
  · have hgn : ‖g‖ ≤ N.dual.lower⁻¹ := (N.dual.norm_le_mul g).trans
      (mul_le_of_le_one_right (inv_nonneg.2 hl₁.le) hg1)
    calc _ ≤ ε / C * ‖g‖ := hg g
      _ ≤ ε / C * N.dual.lower⁻¹ := mul_le_mul_of_nonneg_left hgn (div_pos hε hC).le
      _ ≤ ε := hεC _ (inv_nonneg.2 hl₁.le) hC₁
  · have hyn : ‖y‖ ≤ N.lower⁻¹ := (N.norm_le_mul y).trans
      (mul_le_of_le_one_right (inv_nonneg.2 hl₂.le) hy1)
    calc _ ≤ ε / C * ‖y‖ := hy y
      _ ≤ ε / C * N.lower⁻¹ := mul_le_mul_of_nonneg_left hyn (div_pos hε hC).le
      _ ≤ ε := hεC _ hC₀ hC₂
theorem exists_residualFamily [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X) (hz : HasScalarTrace 𝕜 X)
    {N : EquivNormPart0 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {p : ParamPart0 𝕜 X}
    (hp : p.IsParam N) (xs : Finset X) (fs : Finset (StrongDual 𝕜 X)) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) : Nonempty (ResidualFamily N z p ε xs fs) := by
  obtain ⟨u, v, hu1, hv1, hu0, hv0, huv, hdiag, hoff, hhead, htx, htf⟩ :=
    exists_residual_seq hX hT hz1 hzK hp xs fs hε
  obtain ⟨hpx, hpf, -⟩ := hp.bounds
  have hu2 : ∀ k, N (u k) ≤ 2 := fun k => by
    have h := map_sub_le_add N (p.x + u k) p.x
    rw [add_sub_cancel_left] at h
    linarith [hu1 k]
  have hv2 : ∀ k, N.dual (v k) ≤ 2 := fun k => by
    have h := map_sub_le_add N.dual (p.f + v k) p.f
    rw [add_sub_cancel_left] at h
    linarith [hv1 k]
  have huv' : ∀ T : X →L[𝕜] X, Tendsto (fun k => v k (T (u k))) atTop (𝓝 ((p.c • z) T)) :=
    fun T => by simpa using huv T
  obtain ⟨S, w, -, hw0, hw1, hmu, hmv, hmuv, habsu, habsv⟩ :=
    exists_mazur hX hT hz N hu2 hv2 hu0 hv0 huv' 0 (pow_pos hε 2)
  have hεε : ε ^ 2 ≤ ε := by nlinarith
  refine ⟨⟨S, u, v, w, fun k _ => hu1 k, fun k _ => hv1 k, fun k _ => hdiag k,
    fun k _ k' _ hkk' => hoff k k' hkk', fun k _ => hhead k, fun k _ => htx k, fun k _ => htf k,
    hw0, hw1, hmu.trans hεε, hmv.trans hεε, fun T => ?_, habsu, habsv⟩⟩
  have h := hmuv T
  rw [smul_apply, smul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right hεε (N.opNorm_nonneg T))
theorem sum_ofReal_mul_sub_eq {S : Finset ℕ} {w : ℕ → ℝ} (hw : ∑ k ∈ S, w k = 1) (b : ℕ → 𝕜)
    (c : 𝕜) : ∑ k ∈ S, ((w k : ℝ) : 𝕜) * (b k - c) = ∑ k ∈ S, ((w k : ℝ) : 𝕜) * b k - c := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← RCLike.ofReal_sum, hw,
    RCLike.ofReal_one, one_mul]
theorem seminorm_sum_filter_le {E : Type*} [AddCommGroup E] [Module 𝕜 E] {F : Type*}
    [FunLike F E ℝ] [SeminormClass F 𝕜 E] (ν : F) (R : Finset ℕ) (p : ℕ → Prop)
    [DecidablePred p] {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) (a : ℕ → E) {α β t : ℝ} (ht : 0 < t)
    (hα : ν (∑ k ∈ R, ((w k : ℝ) : 𝕜) • a k) ≤ α) (hβ : ∀ k ∈ R, ¬ p k → ν (a k) ≤ β) :
    ν (∑ k ∈ R.filter p, ((t⁻¹ * w k : ℝ) : 𝕜) • a k) ≤
      t⁻¹ * (α + β * ∑ k ∈ R.filter (fun k => ¬ p k), w k) := by
  have heq : ∑ k ∈ R.filter p, ((t⁻¹ * w k : ℝ) : 𝕜) • a k = ((t⁻¹ : ℝ) : 𝕜) •
      (∑ k ∈ R, ((w k : ℝ) : 𝕜) • a k -
        ∑ k ∈ R.filter (fun k => ¬ p k), ((w k : ℝ) : 𝕜) • a k) := by
    rw [← Finset.sum_filter_add_sum_filter_not R p, add_sub_cancel_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [RCLike.ofReal_mul, mul_smul]
  have hD : ν (∑ k ∈ R.filter (fun k => ¬ p k), ((w k : ℝ) : 𝕜) • a k) ≤
      β * ∑ k ∈ R.filter (fun k => ¬ p k), w k := by
    have hms : ∀ s : Finset _, ν (∑ k ∈ s, ((w k : ℝ) : 𝕜) • a k) ≤ ∑ k ∈ s, ν (((w k : ℝ) : 𝕜) • a k) := by
      intro s; induction s using Finset.induction with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        exact (map_add_le_add ν _ _).trans (add_le_add le_rfl ih)
    refine (hms _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hkR, hkp⟩ := Finset.mem_filter.1 hk
    rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_nonneg (hw k), mul_comm β]
    exact mul_le_mul_of_nonneg_left (hβ k hkR hkp) (hw k)
  rw [heq, map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 ht)]
  exact mul_le_mul_of_nonneg_left ((map_sub_le_add ν _ _).trans (add_le_add hα hD))
    (inv_nonneg.2 ht.le)
theorem ResidualFamily.exists_allowed {N : EquivNormPart0 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hzN : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T) {p : ParamPart0 𝕜 X} (hp : p.IsParam N) {ε : ℝ}
    {xs : Finset X} {fs : Finset (StrongDual 𝕜 X)} (F : ResidualFamily N z p ε xs fs)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {x : X} {f : StrongDual 𝕜 X} (hx : N x ≤ 1)
    (hf : N.dual f ≤ 1) :
    ∃ (R' : Finset ℕ) (w' : ℕ → ℝ), R' ⊆ F.R ∧ (∀ k, 0 ≤ w' k) ∧ ∑ k ∈ R', w' k = 1 ∧
      (∀ k ∈ R', ‖f (F.u k)‖ ≤ ε ∧ ‖F.v k x‖ ≤ ε) ∧
      N (∑ k ∈ R', ((w' k : ℝ) : 𝕜) • F.u k) ≤ 26 * ε ∧
      N.dual (∑ k ∈ R', ((w' k : ℝ) : 𝕜) • F.v k) ≤ 26 * ε ∧
      ∀ T : X →L[𝕜] X,
        ‖∑ k ∈ R', ((w' k : ℝ) : 𝕜) * F.v k (T (F.u k)) - p.c * z T‖ ≤ 26 * ε * N.opNorm T := by
  classical
  obtain ⟨hpx, hpf, hpa⟩ := hp.bounds
  have hu2 : ∀ k ∈ F.R, N (F.u k) ≤ 2 := fun k hk => by
    have h := map_sub_le_add N (p.x + F.u k) p.x
    rw [add_sub_cancel_left] at h
    linarith [F.norm_add_u k hk]
  have hv2 : ∀ k ∈ F.R, N.dual (F.v k) ≤ 2 := fun k hk => by
    have h := map_sub_le_add N.dual (p.f + F.v k) p.f
    rw [add_sub_cancel_left] at h
    linarith [F.dual_add_v k hk]
  have hc2 : ‖p.c‖ ≤ 2 := by
    have h1 := N.norm_apply_le_dual_mul p.f p.x
    have h2 : N.dual p.f * N p.x ≤ 1 * 1 := mul_le_mul hpf hpx (N.nonneg _) zero_le_one
    calc ‖p.c‖ = ‖p.a - p.f p.x‖ := rfl
      _ ≤ ‖p.a‖ + ‖p.f p.x‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  let good : ℕ → Prop := fun k => ‖f (F.u k)‖ ≤ ε ∧ ‖F.v k x‖ ≤ ε
  set m := ∑ k ∈ F.R.filter (fun k => ¬ good k), F.w k with hmdef
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun k _ => F.w_nonneg k
  have hsplit : ∑ k ∈ F.R.filter good, F.w k = 1 - m := by
    rw [← F.w_sum, ← Finset.sum_filter_add_sum_filter_not F.R good]
    ring
  have hmarkov : ε * m ≤ 2 * ε ^ 2 := by
    rw [hmdef, Finset.mul_sum]
    calc ∑ k ∈ F.R.filter (fun k => ¬ good k), ε * F.w k
        ≤ ∑ k ∈ F.R.filter (fun k => ¬ good k), (F.w k * ‖f (F.u k)‖ + F.w k * ‖F.v k x‖) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' := (Finset.mem_filter.1 hk).2
          have : ε ≤ ‖f (F.u k)‖ + ‖F.v k x‖ := by
            simp only [good, not_and_or, not_le] at hk'
            rcases hk' with h | h <;> linarith [norm_nonneg (f (F.u k)), norm_nonneg (F.v k x)]
          nlinarith [F.w_nonneg k]
      _ ≤ ∑ k ∈ F.R, (F.w k * ‖f (F.u k)‖ + F.w k * ‖F.v k x‖) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => by
            have := F.w_nonneg k
            positivity
      _ = ∑ k ∈ F.R, F.w k * ‖f (F.u k)‖ + ∑ k ∈ F.R, F.w k * ‖F.v k x‖ :=
          Finset.sum_add_distrib
      _ ≤ ε ^ 2 + ε ^ 2 := add_le_add (F.abs_u f hf) (F.abs_v x hx)
      _ = 2 * ε ^ 2 := by ring
  have hm : m ≤ 2 * ε := by nlinarith
  set t := 1 - m with htdef
  have htpos : 0 < t := by linarith
  have htinv : t⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ htpos two_pos]
    linarith
  have hw' : ∑ k ∈ F.R.filter good, t⁻¹ * F.w k = 1 := by
    rw [← Finset.mul_sum, hsplit, inv_mul_cancel₀ htpos.ne']
  refine ⟨F.R.filter good, fun k => t⁻¹ * F.w k, Finset.filter_subset _ _,
    fun k => mul_nonneg (inv_nonneg.2 htpos.le) (F.w_nonneg k), hw',
    fun k hk => (Finset.mem_filter.1 hk).2, ?_, ?_, fun T => ?_⟩
  · have h := seminorm_sum_filter_le N F.R good F.w_nonneg F.u htpos F.mazur_u
      (fun k hk _ => hu2 k hk)
    calc _ ≤ t⁻¹ * (ε + 2 * m) := h
      _ ≤ 2 * (ε + 2 * (2 * ε)) := by gcongr
      _ ≤ 26 * ε := by linarith
  · have h := seminorm_sum_filter_le N.dual F.R good F.w_nonneg F.v htpos F.mazur_v
      (fun k hk _ => hv2 k hk)
    calc _ ≤ t⁻¹ * (ε + 2 * m) := h
      _ ≤ 2 * (ε + 2 * (2 * ε)) := by gcongr
      _ ≤ 26 * ε := by linarith
  · have hT := N.opNorm_nonneg T
    have ha6 : ∀ k ∈ F.R, ‖F.v k (T (F.u k)) - p.c * z T‖ ≤ 6 * N.opNorm T := by
      intro k hk
      have h1 : ‖F.v k (T (F.u k))‖ ≤ 4 * N.opNorm T :=
        calc ‖F.v k (T (F.u k))‖ ≤ N.dual (F.v k) * N (T (F.u k)) := N.norm_apply_le_dual_mul _ _
          _ ≤ 2 * (N.opNorm T * 2) := mul_le_mul (hv2 k hk)
              ((N.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (hu2 k hk) hT))
              (N.nonneg _) zero_le_two
          _ = 4 * N.opNorm T := by ring
      have h2 : ‖p.c * z T‖ ≤ 2 * N.opNorm T := by
        rw [norm_mul]
        exact mul_le_mul hc2 (hzN T) (norm_nonneg _) zero_le_two
      calc _ ≤ ‖F.v k (T (F.u k))‖ + ‖p.c * z T‖ := norm_sub_le _ _
        _ ≤ 6 * N.opNorm T := by linarith
    have hα : ‖∑ k ∈ F.R, ((F.w k : ℝ) : 𝕜) • (F.v k (T (F.u k)) - p.c * z T)‖ ≤
        ε * N.opNorm T := by
      simp only [smul_eq_mul]
      rw [sum_ofReal_mul_sub_eq F.w_sum]
      exact F.mazur_uv T
    have h := seminorm_sum_filter_le (normSeminorm 𝕜 𝕜) F.R good F.w_nonneg
      (fun k => F.v k (T (F.u k)) - p.c * z T) htpos hα (fun k hk _ => ha6 k hk)
    simp only [coe_normSeminorm, smul_eq_mul] at h
    rw [← sum_ofReal_mul_sub_eq hw']
    calc _ ≤ t⁻¹ * (ε * N.opNorm T + 6 * N.opNorm T * m) := h
      _ ≤ 2 * (ε * N.opNorm T + 6 * N.opNorm T * (2 * ε)) := by gcongr
      _ = 26 * ε * N.opNorm T := by ring
structure CodeFamily (N : EquivNormPart0 𝕜 X) (z : StrongDual 𝕜 (X →L[𝕜] X)) (ε : ℝ)
    (xs : Finset X) (fs : Finset (StrongDual 𝕜 X)) where
  Q : Finset ℕ
  e : ℕ → X
  e' : ℕ → StrongDual 𝕜 X
  w : ℕ → ℝ
  norm_e : ∀ j ∈ Q, N (e j) ≤ 3
  dual_e' : ∀ j ∈ Q, N.dual (e' j) ≤ 3
  e'_e : ∀ j ∈ Q, e' j (e j) = 1
  offdiag : ∀ j ∈ Q, ∀ j' ∈ Q, j ≠ j' → ‖e' j' (e j)‖ ≤ ε
  test_x : ∀ j ∈ Q, ∀ x ∈ xs, ‖e' j x‖ ≤ ε
  test_f : ∀ j ∈ Q, ∀ φ ∈ fs, ‖φ (e j)‖ ≤ ε
  w_nonneg : ∀ j, 0 ≤ w j
  w_sum : ∑ j ∈ Q, w j = 1
  mazur : ∀ T : X →L[𝕜] X, ‖∑ j ∈ Q, ((w j : ℝ) : 𝕜) * e' j (T (e j)) - z T‖ ≤ ε * N.opNorm T
theorem exists_code_seq [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    (hinf : ¬ FiniteDimensional 𝕜 X) (N : EquivNormPart0 𝕜 X) (xs : Finset X)
    (fs : Finset (StrongDual 𝕜 X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : ℕ → X) (e' : ℕ → StrongDual 𝕜 X), (∀ j, N (e j) ≤ 3) ∧ (∀ j, N.dual (e' j) ≤ 3) ∧
      (∀ j, e' j (e j) = 1) ∧ WeakTendsto 𝕜 e 0 ∧ WeakStarTendsto e' 0 ∧
      (∀ j j', j ≠ j' → ‖e' j' (e j)‖ ≤ ε) ∧ (∀ j, ∀ x ∈ xs, ‖e' j x‖ ≤ ε) ∧
      (∀ j, ∀ φ ∈ fs, ‖φ (e j)‖ ≤ ε) := by
  obtain ⟨u₀, hu₀1, hu₀⟩ := exists_unit_weakTendsto_zero hX hinf
  have hu₀ne : ∀ n, u₀ n ≠ 0 := fun n h => by
    have := hu₀1 n
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hNpos : ∀ n, 0 < N (u₀ n) := fun n => N.pos_of_ne_zero (hu₀ne n)
  set w : ℕ → X := fun n => (((N (u₀ n))⁻¹ : ℝ) : 𝕜) • u₀ n with hwdef
  have hNw : ∀ n, N (w n) = 1 := fun n => by
    rw [hwdef, N.apply_ofReal_smul (inv_nonneg.2 (hNpos n).le), inv_mul_cancel₀ (hNpos n).ne']
  have hw0 : WeakTendsto 𝕜 w 0 := by
    refine hu₀.smul_zero_of_bounded (A := N.lower⁻¹) fun n => ?_
    rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.2 (hNpos n))]
    have h := N.lower_mul_le (u₀ n)
    rw [hu₀1 n, mul_one] at h
    exact inv_anti₀ N.lower_pos h
  have hwne : ∀ n, w n ≠ 0 := fun n h => by
    have := hNw n
    rw [h, map_zero] at this
    exact zero_ne_one this
  choose φ hφ1 hφw using fun n => N.exists_dual_eq_one (hwne n)
  have hφb : ∀ n, ‖φ n‖ ≤ N.dual.lower⁻¹ := fun n => by
    simpa [hφ1 n] using N.dual.norm_le_mul (φ n)
  obtain ⟨ψ, φ₀, hψ, hφ₀, -⟩ := exists_weakStarTendsto_subseq hφb
  have hNφ₀ : N.dual φ₀ ≤ 1 :=
    N.dual_le_of_weakStarTendsto hφ₀ (Eventually.of_forall fun n => (hφ1 (ψ n)).le)
  have hw'0 : WeakTendsto 𝕜 (fun n => w (ψ n)) 0 := hw0.comp_strictMono hψ
  have hc0 : Tendsto (fun n => φ₀ (w (ψ n))) atTop (𝓝 0) := by simpa using hw'0 φ₀
  set c : ℕ → 𝕜 := fun n => (1 - φ₀ (w (ψ n)))⁻¹ with hcdef
  have hc1 : Tendsto c atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1 : 𝕜))).sub hc0).inv₀ (by simp)
    simpa [hcdef] using this
  set e' : ℕ → StrongDual 𝕜 X := fun n => c n • (φ (ψ n) - φ₀) with he'def
  have he'0 : WeakStarTendsto e' 0 := by
    have h1 : WeakStarTendsto (fun n => φ (ψ n) - φ₀) 0 := by
      simpa using hφ₀.sub (WeakStarTendsto.const φ₀)
    simpa [he'def] using h1.smul hc1
  have hckey : ∀ n, ‖φ₀ (w (ψ n))‖ ≤ 1 / 3 → ‖c n‖ ≤ 3 / 2 ∧ c n * (1 - φ₀ (w (ψ n))) = 1 := by
    intro n hn
    have h1 : 2 / 3 ≤ ‖1 - φ₀ (w (ψ n))‖ := by
      have := norm_sub_norm_le (1 : 𝕜) (φ₀ (w (ψ n)))
      rw [norm_one] at this
      linarith
    have hne : 1 - φ₀ (w (ψ n)) ≠ 0 := fun h => by
      rw [h, norm_zero] at h1
      linarith
    refine ⟨?_, inv_mul_cancel₀ hne⟩
    rw [hcdef, norm_inv]
    calc ‖1 - φ₀ (w (ψ n))‖⁻¹ ≤ (2 / 3)⁻¹ := inv_anti₀ (by norm_num) h1
      _ = 3 / 2 := by norm_num
  have hev0 : ∀ {t : ℕ → 𝕜}, Tendsto t atTop (𝓝 0) → ∀ᶠ k in atTop, ‖t k‖ ≤ ε :=
    fun h => (h.eventually (Metric.closedBall_mem_nhds _ hε)).mono fun k hk => by
      rwa [dist_zero_right] at hk
  have he'0' : ∀ x : X, Tendsto (fun n => e' n x) atTop (𝓝 0) := fun x => by simpa using he'0 x
  have hw'0' : ∀ f : StrongDual 𝕜 X, Tendsto (fun n => f (w (ψ n))) atTop (𝓝 0) := fun f => by
    simpa using hw'0 f
  have hS : ∀ᶠ n in atTop, ‖φ₀ (w (ψ n))‖ ≤ 1 / 3 ∧ (∀ x ∈ xs, ‖e' n x‖ ≤ ε) ∧
      ∀ f ∈ fs, ‖f (w (ψ n))‖ ≤ ε :=
    ((hc0.eventually (Metric.closedBall_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 3))).mono
      fun n hn => by rwa [dist_zero_right] at hn).and
      (((eventually_all_finset xs).2 fun x _ => hev0 (he'0' x)).and
        ((eventually_all_finset fs).2 fun f _ => hev0 (hw'0' f)))
  have hQ : ∀ j, ∀ᶠ k in atTop, ‖e' k (w (ψ j))‖ ≤ ε ∧ ‖e' j (w (ψ k))‖ ≤ ε := fun j =>
    (hev0 (he'0' (w (ψ j)))).and (hev0 (hw'0' (e' j)))
  obtain ⟨χ, hχ, hSχ, hQχ⟩ :=
    exists_strictMono_pairwise hS (Q := fun a b => ‖e' b (w (ψ a))‖ ≤ ε) hQ
  refine ⟨fun j => w (ψ (χ j)), fun j => e' (χ j), fun j => ?_, fun j => ?_, fun j => ?_,
    hw'0.comp_strictMono hχ, he'0.comp_strictMono hχ, fun j j' hjj' => hQχ j j' hjj',
    fun j => (hSχ j).2.1, fun j => (hSχ j).2.2⟩
  · rw [hNw]
    norm_num
  · obtain ⟨hc, -⟩ := hckey _ (hSχ j).1
    calc N.dual (e' (χ j)) = ‖c (χ j)‖ * N.dual (φ (ψ (χ j)) - φ₀) := map_smul_eq_mul _ _ _
      _ ≤ 3 / 2 * (1 + 1) := mul_le_mul hc ((map_sub_le_add _ _ _).trans
          (add_le_add (hφ1 _).le hNφ₀)) (N.dual.nonneg _) (by norm_num)
      _ = 3 := by norm_num
  · obtain ⟨-, hc⟩ := hckey _ (hSχ j).1
    have h1 : φ (ψ (χ j)) (w (ψ (χ j))) = 1 := by
      rw [hφw, hNw, RCLike.ofReal_one]
    calc e' (χ j) (w (ψ (χ j))) = c (χ j) * (φ (ψ (χ j)) (w (ψ (χ j))) - φ₀ (w (ψ (χ j)))) := by
          rw [he'def]
          simp only [smul_apply, sub_apply, smul_eq_mul]
      _ = 1 := by rw [h1, hc]
theorem exists_codeFamily [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hinf : ¬ FiniteDimensional 𝕜 X) (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X)
    (hz : HasScalarTrace 𝕜 X) (N : EquivNormPart0 𝕜 X) {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) (xs : Finset X)
    (fs : Finset (StrongDual 𝕜 X)) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (CodeFamily N z ε xs fs) := by
  obtain ⟨e, e', hne, hne', hee', he0, he'0, hoff, htx, htf⟩ :=
    exists_code_seq hX hinf N xs fs hε
  have hconv : ∀ T : X →L[𝕜] X, Tendsto (fun j => e' j (T (e j))) atTop (𝓝 (z T)) := by
    intro T
    obtain ⟨c, K, hK, rfl⟩ := hT T
    have hzT : z (c • ContinuousLinearMap.id 𝕜 X + K) = c := by
      rw [map_add, map_smul, hz1, hzK K hK, smul_eq_mul, mul_one, add_zero]
    rw [hzT]
    have hKe : Tendsto (fun j => N (K (e j))) atTop (𝓝 0) := by
      have := tendsto_of_isCompactOperator_of_weakTendsto hK he0
      rw [map_zero] at this
      exact N.tendsto_zero_of_tendsto_zero this
    have hK' : Tendsto (fun j => e' j (K (e j))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun j => ?_) (by simpa using hKe.const_mul 3)
      exact (N.norm_apply_le_dual_mul _ _).trans
        (mul_le_mul_of_nonneg_right (hne' j) (N.nonneg _))
    have := hK'.const_add c
    rw [add_zero] at this
    refine this.congr fun j => ?_
    simp [hee']
  obtain ⟨S, w, -, hw0, hw1, -, -, hmaz, -, -⟩ :=
    exists_mazur hX hT hz N hne hne' he0 he'0 hconv 0 hε
  exact ⟨⟨S, e, e', w, fun j _ => hne j, fun j _ => hne' j, fun j _ => hee' j,
    fun j _ j' _ hjj' => hoff j j' hjj', fun j _ => htx j, fun j _ => htf j, hw0, hw1, hmaz⟩⟩
theorem exists_forall_norm_apply_le {ι : Type*} {I : ℕ → ι → Prop} {a : ℕ → ι → X} {C : ℝ}
    (ha : ∀ n i, I n i → ‖a n i‖ ≤ C) {φs : ℕ → StrongDual 𝕜 X} (hφs : DenseRange φs)
    (hsmall : ∀ n i, I n i → ∀ j ≤ n, ‖φs j (a n i)‖ ≤ 1 / ((n : ℝ) + 1))
    (φ : StrongDual 𝕜 X) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀, ∀ n ≥ n₀, ∀ i, I n i → ‖φ (a n i)‖ ≤ ε :=
  exists_forall_norm_le_of_denseRange (L := fun n i ψ => ψ (a n i)) (C := C)
    (fun n i hi ψ ψ' => by
      have h := (ψ - ψ').le_opNorm (a n i)
      rw [sub_apply] at h
      rw [dist_eq_norm, mul_comm]
      exact h.trans (mul_le_mul_of_nonneg_left (ha n i hi) (norm_nonneg _)))
    hφs hsmall φ hε
theorem exists_forall_norm_apply_le' {ι : Type*} {I : ℕ → ι → Prop}
    {b : ℕ → ι → StrongDual 𝕜 X} {C : ℝ} (hb : ∀ n i, I n i → ‖b n i‖ ≤ C) {ws : ℕ → X}
    (hws : DenseRange ws) (hsmall : ∀ n i, I n i → ∀ j ≤ n, ‖b n i (ws j)‖ ≤ 1 / ((n : ℝ) + 1))
    (w : X) {ε : ℝ} (hε : 0 < ε) : ∃ n₀, ∀ n ≥ n₀, ∀ i, I n i → ‖b n i w‖ ≤ ε :=
  exists_forall_norm_le_of_denseRange (L := fun n i x => b n i x) (C := C)
    (fun n i hi x y => by
      have h := (b n i).le_opNorm (x - y)
      rw [map_sub] at h
      rw [dist_eq_norm]
      exact h.trans (mul_le_mul_of_nonneg_right (hb n i hi) (norm_nonneg _)))
    hws hsmall w hε
theorem exists_residual_regions [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X) (hz : HasScalarTrace 𝕜 X)
    {N : EquivNormPart0 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0)
    (hzN : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T) {ρ r d : ℝ} (P : PartitionPart0 N ρ r d) {η : ℝ}
    (hη : 0 < η) :
    ∃ (R : ℕ → Finset ℕ) (u : ℕ → ℕ → X) (v : ℕ → ℕ → StrongDual 𝕜 X)
      (Ra : ℕ → ℕ → Finset ℕ) (wa : ℕ → ℕ → ℕ → ℝ),
      (∀ n, ∀ k ∈ R n, N ((P.base n).x + u n k) ≤ 1) ∧
      (∀ n, ∀ k ∈ R n, N.dual ((P.base n).f + v n k) ≤ 1) ∧
      (∀ n, ∀ k ∈ R n, ‖v n k (u n k) - (P.base n).c‖ ≤ η) ∧
      (∀ n, ∀ k ∈ R n, ∀ n', ∀ k' ∈ R n', (n, k) ≠ (n', k') → ‖v n' k' (u n k)‖ ≤ η) ∧
      (∀ n, ∀ k ∈ R n, ∀ n' ≤ n, ‖(P.base n').f (u n k)‖ ≤ η) ∧
      (∀ n, ∀ k ∈ R n, ∀ n' ≤ n, ‖v n k (P.base n').x‖ ≤ η) ∧
      (∀ φ : StrongDual 𝕜 X, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ k ∈ R n, ‖φ (u n k)‖ ≤ ε) ∧
      (∀ w : X, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ k ∈ R n, ‖v n k w‖ ≤ ε) ∧
      (∀ n m, Ra n m ⊆ R n) ∧ (∀ n m k, 0 ≤ wa n m k) ∧
      (∀ n m, ∑ k ∈ Ra n m, wa n m k = 1) ∧
      (∀ n m, ∀ k ∈ Ra n m, ‖(P.rep n m).f (u n k)‖ ≤ η) ∧
      (∀ n m, ∀ k ∈ Ra n m, ‖v n k (P.rep n m).x‖ ≤ η) ∧
      (∀ n m, N (∑ k ∈ Ra n m, ((wa n m k : ℝ) : 𝕜) • u n k) ≤ η) ∧
      (∀ n m, N.dual (∑ k ∈ Ra n m, ((wa n m k : ℝ) : 𝕜) • v n k) ≤ η) ∧
      ∀ n m (T : X →L[𝕜] X),
        ‖∑ k ∈ Ra n m, ((wa n m k : ℝ) : 𝕜) * v n k (T (u n k)) - (P.base n).c * z T‖ ≤
          η * N.opNorm T := by
  classical
  have := separableSpace_dual_of_isReflexive hX
  obtain ⟨φs, hφs⟩ := TopologicalSpace.exists_dense_seq (StrongDual 𝕜 X)
  obtain ⟨ws, hws⟩ := TopologicalSpace.exists_dense_seq X
  obtain ⟨τ, hτ0, hτη, hτn⟩ : ∃ τ : ℕ → ℝ, (∀ n, 0 < τ n) ∧ (∀ n, 26 * τ n ≤ η) ∧
      ∀ n, 4 * τ n ≤ 1 / ((n : ℝ) + 1) := by
    refine ⟨fun n => min (η / 26) (1 / (4 * ((n : ℝ) + 1))), fun n => lt_min (by positivity)
      (by positivity), fun n => ?_, fun n => ?_⟩
    · linarith [min_le_left (η / 26) (1 / (4 * ((n : ℝ) + 1)))]
    · have h := min_le_right (η / 26) (1 / (4 * ((n : ℝ) + 1)))
      calc 4 * min (η / 26) (1 / (4 * ((n : ℝ) + 1))) ≤ 4 * (1 / (4 * ((n : ℝ) + 1))) := by
            linarith
        _ = 1 / ((n : ℝ) + 1) := by field_simp
  have hn1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hτη' : ∀ n, τ n ≤ η := fun n => by linarith [hτ0 n, hτη n]
  have hτ4 : ∀ n, τ n ≤ 1 / 4 := fun n => by linarith [hτn n, hn1 n]
  have hτn' : ∀ n, τ n ≤ 1 / ((n : ℝ) + 1) := fun n => by linarith [hτn n, hτ0 n]
  have hrange : ∀ n i, i ≤ n → i ∈ Finset.range (n + 1) := fun n i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le hi)
  obtain ⟨st, G, hG⟩ := exists_accum_choice
    (Fam := fun n s => ResidualFamily N z (P.base n) (τ n)
      (s.1 ∪ (Finset.range (n + 1)).image ws) (s.2 ∪ (Finset.range (n + 1)).image φs))
    (fun n s => exists_residualFamily hX hT hz hz1 hzK (P.base_isParam n) _ _ (hτ0 n)
      ((hτ4 n).trans (by norm_num)))
    (fun n s F => (insert (P.base n).x (F.R.image F.u), insert (P.base n).f (F.R.image F.v)))
  have hcross : ∀ n' n, n' < n → (P.base n').x ∈ (st n).1 ∧ (P.base n').f ∈ (st n).2 ∧
      ∀ k ∈ (G n').R, (G n').u k ∈ (st n).1 ∧ (G n').v k ∈ (st n).2 := by
    intro n' n h
    obtain ⟨h1, h2⟩ := hG n' n h
    exact ⟨h1 (Finset.mem_insert_self _ _), h2 (Finset.mem_insert_self _ _), fun k hk =>
      ⟨h1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk)),
        h2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk))⟩⟩
  have hu2 : ∀ n, ∀ k ∈ (G n).R, ‖(G n).u k‖ ≤ N.lower⁻¹ * 2 := fun n k hk => by
    have h := map_sub_le_add N ((P.base n).x + (G n).u k) (P.base n).x
    rw [add_sub_cancel_left] at h
    have h2 : N ((G n).u k) ≤ 2 := by
      linarith [(G n).norm_add_u k hk, (P.base_isParam n).bounds.1]
    exact (N.norm_le_mul _).trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 N.lower_pos.le))
  have hv2 : ∀ n, ∀ k ∈ (G n).R, ‖(G n).v k‖ ≤ N.dual.lower⁻¹ * 2 := fun n k hk => by
    have h := map_sub_le_add N.dual ((P.base n).f + (G n).v k) (P.base n).f
    rw [add_sub_cancel_left] at h
    have h2 : N.dual ((G n).v k) ≤ 2 := by
      linarith [(G n).dual_add_v k hk, (P.base_isParam n).bounds.2.1]
    exact (N.dual.norm_le_mul _).trans
      (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 N.dual.lower_pos.le))
  choose Ra wa hRa hwa0 hwa1 hA1 hA2u hA2v hA2uv using fun n m =>
    (G n).exists_allowed hzN (P.base_isParam n) (hτ0 n) (hτ4 n)
      (P.rep_isParam n m).bounds.1 (P.rep_isParam n m).bounds.2.1
  refine ⟨fun n => (G n).R, fun n => (G n).u, fun n => (G n).v, Ra, wa,
    fun n k hk => (G n).norm_add_u k hk, fun n k hk => (G n).dual_add_v k hk,
    fun n k hk => ((G n).diag k hk).trans (hτη' n), ?_, ?_, ?_, ?_, ?_, hRa, hwa0, hwa1,
    fun n m k hk => (hA1 n m k hk).1.trans (hτη' n),
    fun n m k hk => (hA1 n m k hk).2.trans (hτη' n),
    fun n m => (hA2u n m).trans (hτη n), fun n m => (hA2v n m).trans (hτη n),
    fun n m T => (hA2uv n m T).trans (mul_le_mul_of_nonneg_right (hτη n) (N.opNorm_nonneg T))⟩
  ·
    intro n k hk n' k' hk' hne
    rcases lt_trichotomy n n' with h | rfl | h
    · exact ((G n').test_x k' hk' _
        (Finset.mem_union_left _ ((hcross n n' h).2.2 k hk).1)).trans (hτη' n')
    · exact ((G _).offdiag k hk k' hk' fun h => hne (by rw [h])).trans (hτη' _)
    · exact ((G n).test_f k hk _
        (Finset.mem_union_left _ ((hcross n' n h).2.2 k' hk').2)).trans (hτη' n)
  ·
    intro n k hk n' hn'
    rcases hn'.lt_or_eq with h | rfl
    · exact ((G n).test_f k hk _ (Finset.mem_union_left _ (hcross n' n h).2.1)).trans (hτη' n)
    · exact ((G _).head k hk).1.trans (hτη' _)
  · intro n k hk n' hn'
    rcases hn'.lt_or_eq with h | rfl
    · exact ((G n).test_x k hk _ (Finset.mem_union_left _ (hcross n' n h).1)).trans (hτη' n)
    · exact ((G _).head k hk).2.trans (hτη' _)
  ·
    intro φ ε hε
    exact exists_forall_norm_apply_le (I := fun n k => k ∈ (G n).R)
      (a := fun n k => (G n).u k) hu2 hφs
      (fun n k hk i hi => ((G n).test_f k hk _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (hrange n i hi)))).trans (hτn' n)) φ hε
  · intro w ε hε
    exact exists_forall_norm_apply_le' (I := fun n k => k ∈ (G n).R)
      (b := fun n k => (G n).v k) hv2 hws
      (fun n k hk i hi => ((G n).test_x k hk _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (hrange n i hi)))).trans (hτn' n)) w hε
theorem exists_code_cells [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hinf : ¬ FiniteDimensional 𝕜 X) (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X)
    (hz : HasScalarTrace 𝕜 X) {N : EquivNormPart0 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {ρ r d : ℝ}
    (P : PartitionPart0 N ρ r d) (R : ℕ → Finset ℕ) (u : ℕ → ℕ → X) (v : ℕ → ℕ → StrongDual 𝕜 X)
    {η : ℝ} (hη : 0 < η) :
    ∃ (Q : ℕ → ℕ → Finset ℕ) (wc : ℕ → ℕ → ℕ → ℝ) (e : ℕ → ℕ → ℕ → X)
      (e' : ℕ → ℕ → ℕ → StrongDual 𝕜 X),
      (∀ n m j, 0 ≤ wc n m j) ∧ (∀ n m, ∑ j ∈ Q n m, wc n m j = 1) ∧
      (∀ n m, ∀ j ∈ Q n m, N (e n m j) ≤ 3) ∧ (∀ n m, ∀ j ∈ Q n m, N.dual (e' n m j) ≤ 3) ∧
      (∀ n m, ∀ j ∈ Q n m, e' n m j (e n m j) = 1) ∧
      (∀ n m (T : X →L[𝕜] X),
        ‖∑ j ∈ Q n m, ((wc n m j : ℝ) : 𝕜) * e' n m j (T (e n m j)) - z T‖ ≤ η * N.opNorm T) ∧
      (∀ n m, ∀ j ∈ Q n m, ∀ n' m', ∀ j' ∈ Q n' m', (n, m, j) ≠ (n', m', j') →
        ‖e' n' m' j' (e n m j)‖ ≤ η) ∧
      (∀ n m, ∀ j ∈ Q n m, ‖e' n m j (P.base n).x‖ ≤ η ∧ ‖(P.base n).f (e n m j)‖ ≤ η) ∧
      (∀ n m, ∀ j ∈ Q n m, ∀ k ∈ R n, ‖e' n m j (u n k)‖ ≤ η ∧ ‖v n k (e n m j)‖ ≤ η) ∧
      (∀ n m, ∀ j ∈ Q n m, ‖e' n m j (P.rep n m).x‖ ≤ η ∧ ‖(P.rep n m).f (e n m j)‖ ≤ η) ∧
      (∀ φ : StrongDual 𝕜 X, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ m, ∀ j ∈ Q n m, ‖φ (e n m j)‖ ≤ ε) ∧
      ∀ w : X, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ m, ∀ j ∈ Q n m, ‖e' n m j w‖ ≤ ε := by
  classical
  have := separableSpace_dual_of_isReflexive hX
  obtain ⟨φs, hφs⟩ := TopologicalSpace.exists_dense_seq (StrongDual 𝕜 X)
  obtain ⟨ws, hws⟩ := TopologicalSpace.exists_dense_seq X
  obtain ⟨σ, hσ0, hση, hσn⟩ : ∃ σ : ℕ → ℝ, (∀ n, 0 < σ n) ∧ (∀ n, σ n ≤ η) ∧
      ∀ n, σ n ≤ 1 / ((n : ℝ) + 1) :=
    ⟨fun n => min η (1 / ((n : ℝ) + 1)), fun n => lt_min hη (by positivity),
      fun n => min_le_left _ _, fun n => min_le_right _ _⟩
  have hrange : ∀ n i, i ≤ n → i ∈ Finset.range (n + 1) := fun n i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le hi)
  obtain ⟨CX, hCX⟩ : ∃ CX : ℕ × ℕ → Finset X, ∀ n m, (P.base n).x ∈ CX (n, m) ∧
      (P.rep n m).x ∈ CX (n, m) ∧ (∀ k ∈ R n, u n k ∈ CX (n, m)) ∧
      ∀ i ≤ n, ws i ∈ CX (n, m) :=
    ⟨fun c => insert (P.base c.1).x (insert (P.rep c.1 c.2).x
      ((R c.1).image (u c.1) ∪ (Finset.range (c.1 + 1)).image ws)), fun n m =>
      ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        fun k hk => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk))),
        fun i hi => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hrange n i hi))))⟩⟩
  obtain ⟨CF, hCF⟩ : ∃ CF : ℕ × ℕ → Finset (StrongDual 𝕜 X), ∀ n m, (P.base n).f ∈ CF (n, m) ∧
      (P.rep n m).f ∈ CF (n, m) ∧ (∀ k ∈ R n, v n k ∈ CF (n, m)) ∧
      ∀ i ≤ n, φs i ∈ CF (n, m) :=
    ⟨fun c => insert (P.base c.1).f (insert (P.rep c.1 c.2).f
      ((R c.1).image (v c.1) ∪ (Finset.range (c.1 + 1)).image φs)), fun n m =>
      ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        fun k hk => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk))),
        fun i hi => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hrange n i hi))))⟩⟩
  obtain ⟨ct, H, hH⟩ := exists_accum_choice
    (Fam := fun t s => CodeFamily N z (σ (Nat.unpair t).1) (s.1 ∪ CX (Nat.unpair t))
      (s.2 ∪ CF (Nat.unpair t)))
    (fun t s => exists_codeFamily hinf hX hT hz N hz1 hzK _ _ (hσ0 _))
    (fun t s F => (F.Q.image F.e, F.Q.image F.e'))
  have hσt : ∀ n m, σ (Nat.unpair (Nat.pair n m)).1 = σ n := fun n m => by
    rw [Nat.unpair_pair]
  have htx : ∀ n m, ∀ j ∈ (H (Nat.pair n m)).Q, ∀ x,
      x ∈ (ct (Nat.pair n m)).1 ∨ x ∈ CX (n, m) → ‖(H (Nat.pair n m)).e' j x‖ ≤ σ n := by
    intro n m j hj x hx
    refine ((H (Nat.pair n m)).test_x j hj x (Finset.mem_union.2 ?_)).trans (hσt n m).le
    rwa [Nat.unpair_pair]
  have htf : ∀ n m, ∀ j ∈ (H (Nat.pair n m)).Q, ∀ φ,
      φ ∈ (ct (Nat.pair n m)).2 ∨ φ ∈ CF (n, m) → ‖φ ((H (Nat.pair n m)).e j)‖ ≤ σ n := by
    intro n m j hj φ hφ
    refine ((H (Nat.pair n m)).test_f j hj φ (Finset.mem_union.2 ?_)).trans (hσt n m).le
    rwa [Nat.unpair_pair]
  have hcross : ∀ t' t, t' < t → ∀ j ∈ (H t').Q, (H t').e j ∈ (ct t).1 ∧ (H t').e' j ∈ (ct t).2 :=
    fun t' t h j hj => ⟨(hH t' t h).1 (Finset.mem_image_of_mem _ hj),
      (hH t' t h).2 (Finset.mem_image_of_mem _ hj)⟩
  have he3 : ∀ n (i : ℕ × ℕ), i.2 ∈ (H (Nat.pair n i.1)).Q →
      ‖(H (Nat.pair n i.1)).e i.2‖ ≤ N.lower⁻¹ * 3 := fun n i hi =>
    (N.norm_le_mul _).trans (mul_le_mul_of_nonneg_left ((H _).norm_e _ hi)
      (inv_nonneg.2 N.lower_pos.le))
  have he'3 : ∀ n (i : ℕ × ℕ), i.2 ∈ (H (Nat.pair n i.1)).Q →
      ‖(H (Nat.pair n i.1)).e' i.2‖ ≤ N.dual.lower⁻¹ * 3 := fun n i hi =>
    (N.dual.norm_le_mul _).trans (mul_le_mul_of_nonneg_left ((H _).dual_e' _ hi)
      (inv_nonneg.2 N.dual.lower_pos.le))
  refine ⟨fun n m => (H (Nat.pair n m)).Q, fun n m => (H (Nat.pair n m)).w,
    fun n m => (H (Nat.pair n m)).e, fun n m => (H (Nat.pair n m)).e',
    fun n m => (H (Nat.pair n m)).w_nonneg, fun n m => (H (Nat.pair n m)).w_sum,
    fun n m => (H (Nat.pair n m)).norm_e, fun n m => (H (Nat.pair n m)).dual_e',
    fun n m => (H (Nat.pair n m)).e'_e, fun n m T => ?_, ?_,
    fun n m j hj => ⟨(htx n m j hj _ (Or.inr (hCX n m).1)).trans (hση n),
      (htf n m j hj _ (Or.inr (hCF n m).1)).trans (hση n)⟩,
    fun n m j hj k hk => ⟨(htx n m j hj _ (Or.inr ((hCX n m).2.2.1 k hk))).trans (hση n),
      (htf n m j hj _ (Or.inr ((hCF n m).2.2.1 k hk))).trans (hση n)⟩,
    fun n m j hj => ⟨(htx n m j hj _ (Or.inr (hCX n m).2.1)).trans (hση n),
      (htf n m j hj _ (Or.inr (hCF n m).2.1)).trans (hση n)⟩,
    fun φ ε hε => ?_, fun w ε hε => ?_⟩
  ·
    exact ((H (Nat.pair n m)).mazur T).trans (mul_le_mul_of_nonneg_right
      ((hσt n m).le.trans (hση n)) (N.opNorm_nonneg T))
  ·
    intro n m j hj n' m' j' hj' hne
    by_cases hc : n = n' ∧ m = m'
    · obtain ⟨rfl, rfl⟩ := hc
      exact ((H _).offdiag j hj j' hj' fun h => hne (by rw [h])).trans
        ((hσt _ _).le.trans (hση _))
    · have hp : Nat.pair n m ≠ Nat.pair n' m' := fun h => hc (Nat.pair_eq_pair.1 h)
      rcases lt_or_gt_of_ne hp with h | h
      · exact (htx n' m' j' hj' _ (Or.inl (hcross _ _ h j hj).1)).trans (hση n')
      · exact (htf n m j hj _ (Or.inl (hcross _ _ h j' hj').2)).trans (hση n)
  ·
    obtain ⟨n₀, hn₀⟩ := exists_forall_norm_apply_le
      (I := fun n (i : ℕ × ℕ) => i.2 ∈ (H (Nat.pair n i.1)).Q)
      (a := fun n i => (H (Nat.pair n i.1)).e i.2) he3 hφs
      (fun n i hi k hk => (htf n i.1 i.2 hi _ (Or.inr ((hCF n i.1).2.2.2 k hk))).trans (hσn n))
      φ hε
    exact ⟨n₀, fun n hn m j hj => hn₀ n hn (m, j) hj⟩
  · obtain ⟨n₀, hn₀⟩ := exists_forall_norm_apply_le'
      (I := fun n (i : ℕ × ℕ) => i.2 ∈ (H (Nat.pair n i.1)).Q)
      (b := fun n i => (H (Nat.pair n i.1)).e' i.2) he'3 hws
      (fun n i hi k hk => (htx n i.1 i.2 hi _ (Or.inr ((hCX n i.1).2.2.2 k hk))).trans (hσn n))
      w hε
    exact ⟨n₀, fun n hn m j hj => hn₀ n hn (m, j) hj⟩
theorem exists_families [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hinf : ¬ FiniteDimensional 𝕜 X) (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X)
    (hz : HasScalarTrace 𝕜 X) {N : EquivNormPart0 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0)
    (hzN : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T) {ρ r d : ℝ} (P : PartitionPart0 N ρ r d) {η : ℝ}
    (hη : 0 < η) : Nonempty (FamiliesPart0 N z P η) := by
  obtain ⟨R, u, v, Ra, wa, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16⟩ := exists_residual_regions hX hT hz hz1 hzK hzN P hη
  obtain ⟨Q, wc, e, e', c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ :=
    exists_code_cells hinf hX hT hz hz1 hzK P R u v hη
  exact ⟨⟨R, u, v, Ra, wa, Q, wc, e, e', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩⟩
end NormAttainmentPart0
end
section
noncomputable section
namespace NormAttainmentPart0
variable {𝕜 : Type*} [RCLike 𝕜]
theorem exists_near_not_isBad {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hinf : ¬ FiniteDimensional 𝕜 X) (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X)
    (hz : HasScalarTrace 𝕜 X) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (J : X →L[𝕜] H) (hJc : IsCompactOperator J) (hJi : Function.Injective J)
    (N : EquivNormPart0 𝕜 X) (hN₁ : IsUKK N (WeakTendsto 𝕜)) (hN₂ : IsUKK N.dual WeakStarTendsto)
    (hN₃ : N.IsRotund J) (hN₀ : dist N (EquivNormPart0.ref 𝕜 X) < Real.log 2)
    {b : ℝ} (hb₀ : 0 < b) (hb : b < 1 / 10) {a₀ : ℝ} (ha₀ : 0 < a₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ N' : EquivNormPart0 𝕜 X, dist N' N < ε ∧
      ∃ ξ > 0, ∀ M : EquivNormPart0 𝕜 X, dist M N' < ξ → ¬ M.IsBad J b a₀ := by
  obtain ⟨z, -, hz1, hzK⟩ := id hz
  have hzN : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T := by
    intro T
    obtain ⟨c, K, hK, rfl⟩ := hT T
    rw [map_add, map_smul, hz1, hzK K hK, smul_eq_mul, mul_one, add_zero]
    exact norm_le_opNorm hX hinf N c hK
  obtain ⟨θ, hθ, hθ4, hloc₁⟩ := exists_localTest₁ N hN₁ hb₀
  obtain ⟨s, hs, hsb, hsθ, ρ, hρ, hρθ, hloc₂⟩ :=
    exists_localTest₂ (J := J) hN₂ hN₃ hN₀ hz1 hzK hb₀ ha₀ hθ
  set δ : ℝ := min (ρ * θ * s / 1000) (ε / 2) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  set γ : ℝ := (δ * ρ / 1000) ^ 2 with hγdef
  have hγ : 0 < γ := by positivity
  set r : ℝ := γ * ρ ^ 2 / 1000 with hrdef
  have hr : 0 < r := by positivity
  obtain ⟨κ₀, hκ₀, hdrop⟩ := exists_drop N hN₁ hN₂ hr
  set κ : ℝ := min κ₀ (1 / 100) with hκdef
  have hκ : 0 < κ := lt_min hκ₀ (by norm_num)
  set d : ℝ := δ * κ * γ * ρ ^ 2 / 10000 with hddef
  have hd : 0 < d := by positivity
  have hC : Choice θ s ρ δ γ r κ d d d :=
    { θ_pos := hθ, θ_le := hθ4, s_pos := hs, s_le := hsθ, ρ_pos := hρ, ρ_le := hρθ,
      δ_pos := hδ, δ_le := min_le_left _ _, γ_pos := hγ,
      sqrt_γ_le := by rw [hγdef, Real.sqrt_sq (by positivity)],
      r_pos := hr, r_le := le_rfl, κ_pos := hκ, κ_le := min_le_right _ _,
      d_pos := hd, d_le := le_rfl, η_pos := hd, η_le := le_rfl, ξ_pos := hd, ξ_le := le_rfl }
  obtain ⟨P⟩ := exists_partition hX N ρ hr hd
  obtain ⟨F⟩ := exists_families hinf hX hT hz hz1 hzK hzN P hd
  refine ⟨F.newNorm δ γ, ?_, d, hd, fun M hM hbad => ?_⟩
  · calc dist (F.newNorm δ γ) N ≤ Real.log (1 + 11 / 10 * δ) := F.dist_newNorm_le hC
      _ ≤ 11 / 10 * δ := by
          have := Real.log_le_sub_one_of_pos (show 0 < 1 + 11 / 10 * δ by positivity)
          linarith
      _ < ε := by
          have := min_le_right (ρ * θ * s / 1000) (ε / 2)
          linarith
  ·
    obtain ⟨c, K, hbad⟩ := hbad
    exact Standing.not_isBadFor (F := F) (J := J) (b := b) (a₀ := a₀) (θ := θ) (s := s)
      (δ := δ) (γ := γ) (κ := κ) (ξ := d)
      { reflexive := hX, scalarPlusCompact := hT, choice := hC, z_id := hz1,
        z_compact := hzK, norm_z_le := hzN, test₁ := hloc₁ s hs.le hsb, test₂ := hloc₂,
        drop := hdrop.mono (min_le_left _ _) } hM hbad
end NormAttainmentPart0
end
section
noncomputable section
namespace NormAttainmentPart0
universe u
variable {𝕜 : Type*} [RCLike 𝕜]
abbrev localBall (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    Set (EquivNormPart0 𝕜 X) :=
  Metric.ball (EquivNormPart0.ref 𝕜 X) (Real.log 2)
theorem dense_notBad {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (hinf : ¬ FiniteDimensional 𝕜 X) (hX : IsReflexive 𝕜 X)
    (hT : IsScalarPlusCompact 𝕜 X) (hz : HasScalarTrace 𝕜 X) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (J : X →L[𝕜] H) (hJc : IsCompactOperator J)
    (hJi : Function.Injective J) {U : ℕ → Set (EquivNormPart0 𝕜 X)} (hUo : ∀ n, IsOpen (U n))
    (hUd : ∀ n, Dense (U n))
    (hU : ∀ N : EquivNormPart0 𝕜 X, (∀ n, N ∈ U n) →
      IsUKK N (WeakTendsto 𝕜) ∧ IsUKK N.dual WeakStarTendsto ∧ N.IsRotund J)
    {b : ℝ} (hb₀ : 0 < b) (hb : b < 1 / 10) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    Dense (interior {M : EquivNormPart0 𝕜 X | ¬ M.IsBad J b a₀} ∪ (closure (localBall 𝕜 X))ᶜ) := by
  have hG : Dense (⋂ n, U n) := dense_iInter_of_isOpen_nat hUo hUd
  rw [Metric.dense_iff]
  intro N₀ r hr
  by_cases hN₀ : N₀ ∈ closure (localBall 𝕜 X)
  · obtain ⟨N₁, hN₁, hN₀₁⟩ := Metric.mem_closure_iff.1 hN₀ (r / 3) (by positivity)
    obtain ⟨N, ⟨hN𝒰, hNball⟩, hNG⟩ := hG.inter_open_nonempty _
      (Metric.isOpen_ball.inter Metric.isOpen_ball)
      ⟨N₁, hN₁, Metric.mem_ball_self (show 0 < r / 3 by positivity)⟩
    obtain ⟨hN1, hN2, hN3⟩ := hU N (Set.mem_iInter.1 hNG)
    obtain ⟨N', hN'N, ξ, hξ, hfree⟩ := exists_near_not_isBad hinf hX hT hz J hJc hJi N hN1 hN2 hN3
      hN𝒰 hb₀ hb ha₀ (show 0 < r / 3 by positivity)
    refine ⟨N', ?_, Or.inl ?_⟩
    · rw [Metric.mem_ball] at hNball ⊢
      have h1 := dist_triangle N' N N₁
      have h2 := dist_triangle N' N₁ N₀
      rw [dist_comm] at hN₀₁
      linarith
    · rw [mem_interior]
      exact ⟨Metric.ball N' ξ, fun M hM => hfree M (Metric.mem_ball.1 hM), Metric.isOpen_ball,
        Metric.mem_ball_self hξ⟩
  · exact ⟨N₀, Metric.mem_ball_self hr, Or.inr hN₀⟩
theorem exists_renorming_attaining {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (hinf : ¬ FiniteDimensional 𝕜 X)
    (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X) (hz : HasScalarTrace 𝕜 X)
    (h₁ : HasEquivUKKNorm 𝕜 X (WeakTendsto 𝕜))
    (h₂ : HasEquivUKKNorm 𝕜 (StrongDual 𝕜 X) WeakStarTendsto) :
    ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace 𝕜 Y) (_ : X ≃L[𝕜] Y),
      ∀ T : Y →L[𝕜] Y, ∃ y : Y, ‖y‖ = 1 ∧ ‖T y‖ = ‖T‖ := by
  obtain ⟨J, hJc, hJi⟩ := exists_compact_injective_l2 𝕜 X
  obtain ⟨U, hUo, hUd, hU⟩ := exists_generic hX h₁ h₂ J
  set V : ℕ × ℕ → Set (EquivNormPart0 𝕜 X) := fun jk =>
    interior {M : EquivNormPart0 𝕜 X | ¬ M.IsBad J (1 / ((jk.1 : ℝ) + 11)) (1 / ((jk.2 : ℝ) + 1))} ∪
      (closure (localBall 𝕜 X))ᶜ with hV
  have hVo : ∀ jk, IsOpen (V jk) := fun jk => isOpen_interior.union isClosed_closure.isOpen_compl
  have hVd : ∀ jk, Dense (V jk) := fun jk =>
    dense_notBad hinf hX hT hz J hJc hJi hUo hUd hU (by positivity)
      (one_div_lt_one_div_of_lt (by norm_num) (by linarith [(jk.1.cast_nonneg : (0 : ℝ) ≤ jk.1)]))
      (by positivity)
  set W : ℕ ⊕ (ℕ × ℕ) → Set (EquivNormPart0 𝕜 X) := Sum.elim U V with hW
  have hWo : ∀ i, IsOpen (W i) := fun i => by
    cases i with
    | inl n => exact hUo n
    | inr jk => exact hVo jk
  have hWd : ∀ i, Dense (W i) := fun i => by
    cases i with
    | inl n => exact hUd n
    | inr jk => exact hVd jk
  obtain ⟨N, hN𝒰, hNW⟩ := (dense_iInter_of_isOpen hWo hWd).inter_open_nonempty (localBall 𝕜 X)
    Metric.isOpen_ball ⟨_, Metric.mem_ball_self (Real.log_pos one_lt_two)⟩
  rw [Set.mem_iInter] at hNW
  obtain ⟨-, hN2, -⟩ := hU N fun n => hNW (Sum.inl n)
  have hnotbad : ∀ j k : ℕ, ¬ N.IsBad J (1 / ((j : ℝ) + 11)) (1 / ((k : ℝ) + 1)) := by
    intro j k
    rcases hNW (Sum.inr (j, k)) with h | h
    · exact interior_subset h
    · exact absurd (subset_closure hN𝒰) h
  refine ⟨N.Space, inferInstance, inferInstance, N.equiv, fun T => ?_⟩
  obtain ⟨x, hx, hTx⟩ :=
    EquivNormPart0.isAttaining_of_forall_not_isBad hinf hX hT hz hJc hJi N hN2 hnotbad (N.conj.symm T)
  refine ⟨N.equiv x, by rw [EquivNormPart0.norm_equiv, hx], ?_⟩
  have h : T (N.equiv x) = N.equiv (N.conj.symm T x) := by
    rw [EquivNormPart0.conj_symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [h, EquivNormPart0.norm_equiv, hTx, EquivNormPart0.opNorm_conj_symm]
end NormAttainmentPart0
end

theorem omaChildProof0 : OMA.R_mo_232291_R1_H1_R1.H1 := by
  intro X _ _ _ _ hinf hR hS hT h1 h2
  exact NormAttainmentPart0.exists_renorming_attaining (𝕜 := ℝ) hinf hR hS hT h1 h2

end

section

/-!
# mo-232291.R1.H1.R1.H2 — Construction of the reflexive scalar-plus-compact Banach space

Adapted from Yongxi Lin, Yuhao Lei, and Jiayuan Sheng's Lean 4 formalization
`CoolRmal/norm-attainment` (Palomar Archive snapshot `e6dc4905242d`, December 2026):
https://github.com/PalomarArchive/CoolRmal--norm-attainment--e6dc4905242d

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Modifications from upstream (Lean 4.37.0-rc2 -> 4.33.1, module flattening & size fit <= 512 KiB):
- Stripped Lean 4.37 module keywords; added 4 `dite_eq_`/`ite_eq_` compat lemmas.
- Factored out `Walsh` (`H3`) and `ReflexiveCriterion` (`H4`) as explicit parameters.
- Fixed `Labels.lean`, `Weak.lean`, and `sum_rpow_le_rpow_sum`; removed `@[refl]`.
- Removed unused lemmas, opened `Finset`/`Real`, shortened internal names, added short theorem aliases, and compacted whitespace to fit 512 KiB.
- Added standalone wrapper proving `H2`.
-/

open Finset Real RCLike
noncomputable section
alias a1 := mul_le_mul_of_nonneg_left
alias a2 := mul_le_mul_of_nonneg_right
alias a3 := sum_le_sum_of_subset_of_nonneg
alias a4 := rpow_le_rpow_of_exponent_le
alias a5 := sum_filter_add_sum_filter_not
alias a6 := norm_nonneg
alias a7 := rpow_nonneg
alias a8 := mul_nonneg
alias a9 := sum_congr
alias a0 := sum_le_sum
alias c1 := filter_subset
alias c2 := rpow_le_rpow
alias c3 := mul_le_mul
alias c4 := norm_sum_le
alias c5 := add_le_add
alias c6 := norm_add_le
alias c7 := lt_of_lt_of_le
alias c8 := le_trans
abbrev c9 := StrongDual
alias c0 := Finset.sum_nonneg
alias g1 := abs_of_nonneg
alias g2 := zero_le_one
alias g7 := StrictMono
alias g9 := pow_nonneg
private theorem dite_eq_leftPart1 {α:Sort*} {c:Prop} [h:Decidable c] {t:c→α} {e:¬c→α} (hc:c) :
  dite c t e=t hc:=dif_pos hc
private theorem dite_eq_rightPart1 {α:Sort*} {c:Prop} [h:Decidable c] {t:c→α} {e:¬c→α} (hc:¬c) :
  dite c t e=e hc:=dif_neg hc
private theorem ite_eq_leftPart1 {α:Sort*} {c:Prop} [h:Decidable c] {t e:α} (hc:c) :
  ite c t e=t:=if_pos hc
private theorem ite_eq_rightPart1 {α:Sort*} {c:Prop} [h:Decidable c] {t e:α} (hc:¬c) :
  ite c t e=e:=if_neg hc
section
open Filter Topology
namespace NAPart1
variable (𝕜:Type*) [RCLike 𝕜]
def IsReflexive (E:Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]:Prop:=
 Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)
def WeakTendsto {E:Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (u:ℕ→E) (x:E) :
  Prop:=
 ∀f:c9 𝕜 E,Tendsto (λn=>f (u n)) atTop (𝓝 (f x))
variable {𝕜}
def WeakStarTendsto {E:Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (u:ℕ→c9 𝕜 E) (f:c9 𝕜 E):Prop:=
 ∀x:E,Tendsto (λn=>u n x) atTop (𝓝 (f x))
def ev {X:Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (x:X) (f:c9 𝕜 X) :
  c9 𝕜 (X→L[𝕜] X):=
 f.comp (ContinuousLinearMap.apply 𝕜 X x)
variable (𝕜)
def projTensor (X:Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
  Submodule 𝕜 (c9 𝕜 (X→L[𝕜] X)):=
 (Submodule.span 𝕜 (Set.range λp:X×c9 𝕜 X=>ev p.1 p.2)).topologicalClosure
def HasScalarTrace (X:Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]:Prop:=
 ∃z∈projTensor 𝕜 X,z (ContinuousLinearMap.id 𝕜 X)=1 ∧
  ∀K:X→L[𝕜] X,IsCompactOperator K→z K=0
def IsScalarPlusCompact (X:Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]:Prop:=
 ∀T:X→L[𝕜] X,∃(c:𝕜) (K:X→L[𝕜] X),
  IsCompactOperator K ∧ T=c•ContinuousLinearMap.id 𝕜 X+K
variable {𝕜}
def IsUKK {E:Type*} [AddCommGroup E] (ν:E→ℝ) (conv:(ℕ→E)→E→Prop):Prop:=
 ∀s > 0,∃ρ > 0,∀(u:ℕ→E) (u₀:E),conv u u₀→(∀n,ν (u n)≤1)→
  (∀n,s≤ν (u n-u₀))→ν u₀≤1-ρ
variable (𝕜)
def HasEquivUKKNorm (E:Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (conv:(ℕ→E)→E→Prop):Prop:=
 ∃ν:Seminorm 𝕜 E,(∃C:ℝ,∀x,‖x‖≤ν x ∧ ν x≤ C*‖x‖) ∧ IsUKK ν conv
end NAPart1
end
section
namespace NAPart1
structure WalshData (t₀:ℕ) where
 p:(t:ℕ)→Fin (8*4^t)→Fin (4^t)→ℝ
 q:(t:ℕ)→Fin (8*4^t)→Fin (4^(t+1))→ℝ
 p_sq:∀t i c,p t i c^2=1/4^t
 q_sq:∀t i c,q t i c^2=1/4^(t+1)
 col_pp:∀t c c',∑ i,p t i c*p t i c' = if c=c' then 8 else 0
 col_qq:∀t c c',∑ i,q t i c*q t i c' = if c=c' then 2 else 0
 col_pq:∀t c c',∑ i,p t i c*q t i c' =0
 row_pp:∀t,t₀≤ t→∀i i',i≠i' → |∑ c,p t i c*p t i' c|≤((4:ℝ)^t)^(-(1/4:ℝ))
 row_qq:∀t,t₀≤ t→∀i i',i≠i' → |∑ c,q t i c*q t i' c|≤((4:ℝ)^(t+1))^(-(1/4:ℝ))
 cross:∀t,t₀≤ t→∀i i',|∑ c,p (t+1) i c*q t i' c|≤((4:ℝ)^(t+1))^(-(1/4:ℝ))
end NAPart1
end
section
open Filter Topology
namespace NAPart1
variable {𝕜:Type*} [RCLike 𝕜] {E:Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {u v:ℕ→E} {x y:E}
theorem WeakTendsto.const (x:E):WeakTendsto 𝕜 (λ_:ℕ=>x) x:=λ_=>tendsto_const_nhds
theorem WeakTendsto.add (hu:WeakTendsto 𝕜 u x) (hv:WeakTendsto 𝕜 v y):WeakTendsto 𝕜 (λn=>u n+v n) (x+y):=λf=>by simpa only [map_add] using (hu f).add (hv f)
theorem WeakTendsto.sub (hu:WeakTendsto 𝕜 u x) (hv:WeakTendsto 𝕜 v y):WeakTendsto 𝕜 (λn=>u n-v n) (x-y):=λf=>by simpa only [map_sub] using (hu f).sub (hv f)
theorem WeakTendsto.smul {c:ℕ→𝕜} {c₀:𝕜} (hc:Tendsto c atTop (𝓝 c₀)) (hu:WeakTendsto 𝕜 u x):WeakTendsto 𝕜 (λn=>c n•u n) (c₀•x):=λf=>by simpa only [map_smul,smul_eq_mul] using hc.mul (hu f)
theorem WeakTendsto.const_smul (hu:WeakTendsto 𝕜 u x) (c:𝕜):WeakTendsto 𝕜 (λn=>c•u n) (c•x):=hu.smul tendsto_const_nhds
theorem j3:WeakTendsto 𝕜 u x↔WeakTendsto 𝕜 (λn=>u n-x) 0:=⟨λh=>by simpa using h.sub (WeakTendsto.const x),λh=>by simpa using h.add (WeakTendsto.const x)⟩
end NAPart1
end
section
open Real
namespace NAPart1.CN
def qb:ℝ:=32
def qg:ℝ:=32/31
def q3:ℝ:=1/10
def jH (n:ℕ):ℝ:=log n ^ (-(1/2:ℝ))
def pN (n:ℕ):ℝ:=1/2-jH n
def DN (n:ℕ):ℝ:=(n:ℝ) ^ jH n
def qy (n:ℕ):ℕ:=⌊DN n ^ (1/100:ℝ)⌋₊
def dN (n:ℕ):ℝ:=DN n ^ (-(1/4:ℝ))
def bL (L:ℕ):ℝ:=(L:ℝ) ^ (-(1/2:ℝ))*DN L ^ (1/8:ℝ)
def sL (L:ℕ):ℝ:=(L:ℝ) ^ (3/8:ℝ)
def tL (L:ℕ):ℝ:=(L:ℝ) ^ (1/8:ℝ)
def qp (n r:ℕ):ℝ:=(DN n)⁻¹*(r:ℝ) ^ (-pN n)
theorem qT:0 < qb:=by norm_num [qb]
theorem zr:0 < qg:=by norm_num [qg]
theorem mK:1 < qg:=by norm_num [qg]
theorem q9:0 < q3:=by norm_num [q3]
theorem mL:q3 < 1:=by norm_num [q3]
theorem kc {n:ℕ} (hn:2≤ n):0 < log n:=
 log_pos (by exact_mod_cast hn)
theorem ze (n:ℕ):0≤ jH n:=
 a7 (log_natCast_nonneg n) _
theorem pH (n:ℕ):jH n=(√(log n))⁻¹:=by
 rw [jH,sqrt_eq_rpow,rpow_neg (log_natCast_nonneg n)]
theorem yK {n:ℕ} (hn:2≤ n):DN n=exp (√(log n)):=by
 have jG:(0:ℝ) < n:=by exact_mod_cast (by omega:0 < n)
 have hl:=kc hn
 rw [DN,rpow_def_of_pos jG,pH n];congr 1
 have hs:0 < √(log n):=sqrt_pos.2 hl
 field_simp;rw [sq_sqrt hl.le]
theorem jZ {n:ℕ} (hn:n≤1):DN n=1:=by
 interval_cases n
 ·simp [DN,jH]
 ·simp [DN]
theorem zs (n:ℕ):1≤ DN n:=by
 rcases le_or_gt n 1 with hn | hn
 ·rw [jZ hn]
 ·rw [yK hn]
  exact one_le_exp (sqrt_nonneg _)
theorem qz (n:ℕ):0 < DN n:=lt_of_lt_of_le one_pos (zs n)
theorem tg:Monotone DN:=by
 intro m n hmn
 rcases le_or_gt m 1 with hm | hm
 ·rw [jZ hm]
  exact zs n
 ·rw [yK hm,yK (le_trans hm hmn)]
  gcongr
theorem th (n:ℕ):(qy n:ℝ)≤ DN n ^ (1/100:ℝ):=
 Nat.floor_le (a7 (qz n).le _)
theorem wz:Monotone qy:=by
 intro m n hmn
 unfold qy
 apply Nat.floor_mono
 exact c2 (qz m).le (tg hmn) (by norm_num)
theorem pN_nonneg {n:ℕ} (h:jH n≤1/2):0≤ pN n:=by
 unfold pN; linarith
theorem po (n:ℕ):pN n≤1/2:=by
 unfold pN; linarith [ze n]
theorem qj (n r:ℕ):0≤ qp n r:=
 a8 (inv_nonneg.2 (qz n).le) (a7 (Nat.cast_nonneg r) _)
theorem qO {n r:ℕ} (hr:1≤ r) (hp:0≤ pN n):qp n r≤(DN n)⁻¹:=by
  unfold qp
  have h1:(r:ℝ) ^ (-pN n)≤1:=
    rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hr) (by linarith)
  calc (DN n)⁻¹*(r:ℝ) ^ (-pN n)≤(DN n)⁻¹*1:=by
        gcongr; exact inv_nonneg.2 (qz n).le
    _ =(DN n)⁻¹:=mul_one _
theorem pq {n:ℕ} (hn:2≤ n):qp n n=(n:ℝ) ^ (-(1/2:ℝ)):=by
 have jG:(0:ℝ) < n:=by exact_mod_cast (by omega:0 < n)
 rw [qp,DN,← rpow_neg jG.le,← rpow_add jG,pN];congr 1;ring
theorem qF (L:ℕ):0≤ sL L:=rpow_nonneg (Nat.cast_nonneg L) _
theorem w3 (L:ℕ):0≤ tL L:=rpow_nonneg (Nat.cast_nonneg L) _
theorem qf (L:ℕ):0≤ bL L:=
 a8 (a7 (Nat.cast_nonneg L) _) (a7 (qz L).le _)
theorem t0 (L:ℕ):tL L≤ sL L:=by
 rcases Nat.eq_zero_or_pos L with rfl | hL
 ·simp [tL,sL]
 ·exact a4 (by exact_mod_cast hL) (by norm_num)
theorem tC (L:ℕ):sL L=(L:ℝ) ^ (1/4:ℝ)*tL L:=by
 rcases Nat.eq_zero_or_pos L with rfl | hL
 ·simp [tL,sL]
 ·rw [sL,tL,← rpow_add (by exact_mod_cast hL)]
  norm_num
end NAPart1.CN
end
section
open Real Filter Topology
namespace NAPart1.CN
structure GoodLabel (t₀ prev k n:ℕ):Prop where
 two_le:2≤ n
 prev_lt:prev < n
 le_tauN:k≤ qy n
 pow_le_DN:(prev:ℝ) ^ 100≤ DN n
 rpow_epsN_le:(prev:ℝ) ^ jH n≤2
 DN_rpow_le:DN n ^ (-(1/8:ℝ))≤1/10 ^ 9*(1/2) ^ k
 epsN_lt:jH n < 1/100
 DN_ge:(10:ℝ) ^ 100≤ DN n
 two_t₀_le:2*t₀≤ qy n
 exp_le:exp ((t₀:ℝ)-qy n)≤(n:ℝ) ^ (-10:ℝ)
theorem yM :
  Tendsto (λn:ℕ=>√(log n)) atTop atTop:=
 tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
theorem wd:Tendsto DN atTop atTop:=by
 have h:Tendsto (λn:ℕ=>exp (√(log n))) atTop atTop:=
  tendsto_exp_atTop.comp yM
 refine h.congr' ?_
 filter_upwards [eventually_ge_atTop 2] with n hn
 exact (yK hn).symm
theorem jg:Tendsto qy atTop atTop:=
 tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num)).comp wd)
theorem mM:Tendsto jH atTop (𝓝 0):=by
 have h:Tendsto (λn:ℕ=>(√(log n))⁻¹) atTop (𝓝 0):=
  tendsto_inv_atTop_zero.comp yM
 refine h.congr' ?_
 filter_upwards with n
 exact (pH n).symm
theorem kd (c:ℝ) :
  ∀ᶠ y:ℝ in atTop,10*y ^ 2+c≤ exp (y/100):=by
 have h1 :∀ᶠ x:ℝ in atTop,2*10 ^ 5≤ exp x/x ^ 2:=
  (tendsto_exp_div_pow_atTop 2).eventually_ge_atTop _
 have h2 :∀ᶠ x:ℝ in atTop,max 1 c≤ x:=eventually_ge_atTop _
 have h :∀ᶠ x:ℝ in atTop,10 ^ 5*x ^ 2+c≤ exp x:=by
  filter_upwards [h1,h2] with x hx1 hx2
  have hx:1≤ x:=c8 (le_max_left _ _) hx2
  have hxc:c≤ x:=c8 (le_max_right _ _) hx2
  have b1:0 < x ^ 2:=by positivity
  have b4:2*10 ^ 5*x ^ 2≤ exp x:=by
   rwa [le_div_iff₀ b1] at hx1
  nlinarith
 have bJ:Tendsto (λy:ℝ=>y/100) atTop atTop:=
  tendsto_id.atTop_div_const (by norm_num)
 filter_upwards [bJ.eventually h] with y hy
 have:10 ^ 5*(y/100) ^ 2=10*y ^ 2:=by ring
 linarith
theorem kI (t₀ prev k:ℕ) :∀ᶠ n in atTop,GoodLabel t₀ prev k n:=by
  have hD:=wd
  have hτ:=jg
  have hε:=mM
  have pZ:Tendsto (λn:ℕ=>((prev:ℝ)+1) ^ jH n) atTop (𝓝 1):=by
    have hc:ContinuousAt (λx:ℝ=>((prev:ℝ)+1) ^ x) 0:=
      continuousAt_const_rpow (by positivity)
    have h0:Tendsto (λx:ℝ=>((prev:ℝ)+1) ^ x) (𝓝 0) (𝓝 1):=by
      simpa using hc.tendsto
    exact h0.comp hε
  have b9:Tendsto (λn:ℕ=>DN n ^ (-(1/8:ℝ))) atTop (𝓝 0):=
    (tendsto_rpow_neg_atTop (by norm_num)).comp hD
  have b4 :∀ᶠ n:ℕ in atTop,
      10*√(log n) ^ 2+((t₀:ℝ)+1)≤ exp (√(log n)/100):=
    yM.eventually (kd _)
  filter_upwards [eventually_ge_atTop 2,eventually_gt_atTop prev,hτ.eventually_ge_atTop k,
    hD.eventually_ge_atTop ((prev:ℝ) ^ 100),pZ.eventually_lt_const (by norm_num:(1:ℝ) < 2),
    b9.eventually_lt_const (by positivity:(0:ℝ) < 1/10 ^ 9*(1/2) ^ k),
    hε.eventually_lt_const (by norm_num:(0:ℝ) < 1/100),
    hD.eventually_ge_atTop ((10:ℝ) ^ 100),hτ.eventually_ge_atTop (2*t₀),b4]
    with n h2 hprev hk hD100 hpow2 hDle hεlt hD10 hτt₀ hexpn
  refine ⟨h2,hprev,hk,hD100,?_,hDle.le,hεlt,hD10,hτt₀,?_⟩
  · calc (prev:ℝ) ^ jH n≤((prev:ℝ)+1) ^ jH n:=
          c2 (Nat.cast_nonneg _) (by linarith) (ze n)
      _ ≤2:=hpow2.le
  · have jG:(0:ℝ) < n:=by exact_mod_cast (by omega:0 < n)
    have hl:=kc h2
    have hsq:√(log n) ^ 2=log n:=sq_sqrt hl.le
    have hτn:exp (√(log n)/100) < (qy n:ℝ)+1:=by
      have:=Nat.lt_floor_add_one (DN n ^ (1/100:ℝ))
      rw [yK h2,← exp_mul] at this;unfold qy;rw [yK h2,← exp_mul]
      simpa only [div_eq_mul_inv,one_div,one_mul] using this
    rw [rpow_def_of_pos jG]
    apply exp_le_exp.2
    rw [hsq] at hexpn;linarith
theorem zb (t₀ prev k:ℕ) :∃n,GoodLabel t₀ prev k n:=
 (kI t₀ prev k).exists
def label (t₀:ℕ):ℕ→ℕ
 | 0=>(zb t₀ 0 0).choose
 | k+1=>(zb t₀ (label t₀ k) (k+1)).choose
def ke (t₀:ℕ):ℕ→ℕ
 | 0=>0
 | k+1=>label t₀ k
theorem y8 (t₀ k:ℕ):GoodLabel t₀ (ke t₀ k) k (label t₀ k):=by
 cases k with
 | zero=>exact (zb t₀ 0 0).choose_spec
 | succ k=>exact (zb t₀ (label t₀ k) (k+1)).choose_spec
theorem wA (t₀ k:ℕ):label t₀ k < label t₀ (k+1):=
 (y8 t₀ (k+1)).prev_lt
theorem yg (t₀:ℕ):g7 (label t₀):=
 strictMono_nat_of_lt_succ (wA t₀)
theorem zt (t₀:ℕ):Function.Injective (label t₀):=
 (yg t₀).injective
theorem u9 (t₀ k:ℕ):k+2≤ label t₀ k:=by
 induction k with
 | zero=>simpa using (y8 t₀ 0).two_le
 | succ k ih=> have:=wA t₀ k; omega
theorem pg (t₀ k:ℕ):k < label t₀ k:=by
 have:=u9 t₀ k; omega
theorem jh (t₀ k:ℕ):k≤ qy (label t₀ k):=(y8 t₀ k).le_tauN
theorem u0 (t₀:ℕ) {i j:ℕ} (hij:i < j):label t₀ i≤ ke t₀ j:=by
 cases j with
 | zero=>omega
 | succ j=>exact (yg t₀).monotone (by omega)
def IsLabel (t₀ n:ℕ):Prop:=n∈Set.range (label t₀)
def ji (t₀ k:ℕ):ℕ:=label t₀ (2*k)
def vj (t₀ k:ℕ):ℕ:=label t₀ (2*k+1)
def u1 (t₀ n:ℕ):Prop:=n∈Set.range (ji t₀)
def qm (t₀ n:ℕ):Prop:=n∈Set.range (vj t₀)
theorem u1.isLabel {t₀ n:ℕ} (h:u1 t₀ n):IsLabel t₀ n:=by
 obtain ⟨k,rfl⟩:=h; exact ⟨_,rfl⟩
theorem qm.isLabel {t₀ n:ℕ} (h:qm t₀ n):IsLabel t₀ n:=by
 obtain ⟨k,rfl⟩:=h; exact ⟨_,rfl⟩
theorem wQ {t₀ n:ℕ} (h:qm t₀ n):¬ u1 t₀ n:=by
 rintro ⟨k,rfl⟩
 obtain ⟨k',hk'⟩:=h
 have:=zt t₀ hk'
 omega
theorem mm (t₀ k:ℕ):k < vj t₀ k:=by
 have:=pg t₀ (2*k+1); unfold vj; omega
theorem jj (t₀ k:ℕ):k≤ qy (vj t₀ k):=
 c8 (by omega) (jh t₀ (2*k+1))
section IsLabel
variable {t₀ n:ℕ}
theorem IsLabel.goodLabel (h:IsLabel t₀ n) :∃k,GoodLabel t₀ (ke t₀ k) k n:=by
 obtain ⟨k,rfl⟩:=h; exact ⟨k,y8 t₀ k⟩
theorem IsLabel.two_le (h:IsLabel t₀ n):2≤ n:=by
 obtain ⟨k,hk⟩:=h.goodLabel; exact hk.two_le
theorem IsLabel.epsN_lt (h:IsLabel t₀ n):jH n < 1/100:=by
 obtain ⟨k,hk⟩:=h.goodLabel; exact hk.epsN_lt
theorem IsLabel.DN_ge (h:IsLabel t₀ n):(10:ℝ) ^ 100≤ DN n:=by
 obtain ⟨k,hk⟩:=h.goodLabel; exact hk.DN_ge
theorem IsLabel.two_t₀_le_tauN (h:IsLabel t₀ n):2*t₀≤ qy n:=by
 obtain ⟨k,hk⟩:=h.goodLabel; exact hk.two_t₀_le
theorem IsLabel.exp_le (h:IsLabel t₀ n) :
  exp ((t₀:ℝ)-qy n)≤(n:ℝ) ^ (-10:ℝ):=by
 obtain ⟨k,hk⟩:=h.goodLabel; exact hk.exp_le
theorem IsLabel.pN_nonneg (h:IsLabel t₀ n):0≤ pN n:=
 CN.pN_nonneg (by linarith [h.epsN_lt])
theorem IsLabel.DN_le_rpow (h:IsLabel t₀ n):DN n≤(n:ℝ) ^ (1/100:ℝ):=
 a4 (by exact_mod_cast (by have:=h.two_le; omega:1≤ n))
  h.epsN_lt.le
end IsLabel
theorem mn (t₀ k:ℕ):IsLabel t₀ (label t₀ k):=⟨k,rfl⟩
theorem yP {t₀ k n:ℕ} (hk:IsLabel t₀ k) (hn:IsLabel t₀ n) (hkn:k < n) :
    (k:ℝ) ^ 100≤ DN n:=by
  obtain ⟨i,rfl⟩:=hk
  obtain ⟨j,rfl⟩:=hn
  have hij:i < j:=(yg t₀).lt_iff_lt.1 hkn
  calc (label t₀ i:ℝ) ^ 100≤(ke t₀ j:ℝ) ^ 100:=by
        gcongr; exact_mod_cast u0 t₀ hij
    _ ≤ DN (label t₀ j):=(y8 t₀ j).pow_le_DN
theorem vY {t₀ k n:ℕ} (hk:IsLabel t₀ k) (hn:IsLabel t₀ n)
    (hkn:k < n):(k:ℝ) ^ jH n≤2:=by
  obtain ⟨i,rfl⟩:=hk
  obtain ⟨j,rfl⟩:=hn
  have hij:i < j:=(yg t₀).lt_iff_lt.1 hkn
  calc (label t₀ i:ℝ) ^ jH (label t₀ j)≤(ke t₀ j:ℝ) ^ jH (label t₀ j):=
        c2 (Nat.cast_nonneg _) (by exact_mod_cast u0 t₀ hij)
          (ze _)
    _ ≤2:=(y8 t₀ j).rpow_epsN_le
theorem kU {t₀:ℕ} (A:Finset ℕ) (hA :∀n∈A,IsLabel t₀ n) :
    ∑ n∈A,DN n ^ (-(1/8:ℝ))≤2/10 ^ 9:=by
  classical
  have ml:Set.InjOn (label t₀) (label t₀ ⁻¹' ↑A):=(zt t₀).injOn
  set B:=A.preimage (label t₀) ml
  have hAB:B.image (label t₀)=A:=by
    rw [image_preimage]
    ext n; simp only [mem_filter,and_iff_left_iff_imp]
    exact λh=>hA n h
  rw [← hAB,sum_image ((zt t₀).injOn)]
  obtain ⟨N,hN⟩ :∃N,B⊆range N:=⟨B.sup id+1,λi hi=>by
    simp only [mem_range]; exact Nat.lt_succ_of_le (le_sup (f:=id) hi)⟩
  calc ∑ i∈B,DN (label t₀ i) ^ (-(1/8:ℝ))≤∑ i∈B,1/10 ^ 9*(1/2:ℝ) ^ i:=
        a0 λi _=>(y8 t₀ i).DN_rpow_le
    _ ≤∑ i∈range N,1/10 ^ 9*(1/2:ℝ) ^ i:=
        a3 hN λ_ _ _=>by positivity
    _ =1/10 ^ 9*∑ i∈range N,(1/2:ℝ) ^ i:=by rw [mul_sum]
    _ ≤1/10 ^ 9*2:=by gcongr; exact sum_geometric_two_le N
    _ =2/10 ^ 9:=by ring
theorem jk {t₀ K n:ℕ} (hK:IsLabel t₀ K) (hn:IsLabel t₀ n) (hKn:K < n) :
    sL K≤ DN n ^ (3/800:ℝ):=by
  have h:=yP hK hn hKn
  calc sL K=((K:ℝ) ^ (100:ℝ)) ^ (3/800:ℝ):=by
        rw [sL,← rpow_mul (Nat.cast_nonneg K)]; norm_num
    _ ≤ DN n ^ (3/800:ℝ):=by
        apply c2 (by positivity) _ (by norm_num)
        have:(K:ℝ) ^ (100:ℝ)=(K:ℝ) ^ (100:ℕ):=by
          exact_mod_cast rpow_natCast (K:ℝ) 100
        rw [this]; exact h
theorem u2 {t₀ K n:ℕ} (hK:IsLabel t₀ K) (hn:IsLabel t₀ n) (hKn:K < n) :
    sL K/DN n≤ DN n ^ (-(1/8:ℝ)):=by
  have hD:=zs n
  have pb:=qz n
  calc sL K/DN n≤ DN n ^ (3/800:ℝ)/DN n:=by
        gcongr; exact jk hK hn hKn
    _ =DN n ^ ((3/800:ℝ)-1):=by
        rw [rpow_sub pb,rpow_one]
    _ ≤ DN n ^ (-(1/8:ℝ)):=a4 hD (by norm_num)
theorem yG {t₀:ℕ} (A:Finset ℕ) (K:ℕ→ℕ) (hA :∀n∈A,IsLabel t₀ n)
  (hK :∀n∈A,IsLabel t₀ (K n) ∧ K n < n) :
  ∑ n∈A,sL (K n)/DN n≤2/10 ^ 9:=
 c8 (a0 λn hn=>u2 (hK n hn).1 (hA n hn) (hK n hn).2)
  (kU A hA)
theorem ym {t₀ L:ℕ} (hL:IsLabel t₀ L) (A:Finset ℕ) (K:ℕ→ℕ)
    (hA :∀n∈A,IsLabel t₀ n ∧ L < n) (hK :∀n∈A,IsLabel t₀ (K n) ∧ K n < n) :
    ∑ n∈A,sL (K n)*qy n/DN n≤(L:ℝ) ^ (-(20:ℝ)):=by
  have hL1:(1:ℝ)≤ L:=by exact_mod_cast (by have:=hL.two_le; omega:1≤ L)
  have tE:(0:ℝ) < L:=by linarith
  have zi :∀n∈A,sL (K n)*qy n/DN n≤
      DN n ^ (-(1/8:ℝ))*(L:ℝ) ^ (-(86:ℝ)):=by
    intro n hn
    have hD:=zs n
    have pb:=qz n
    have hLD:(L:ℝ) ^ 100≤ DN n:=yP hL (hA n hn).1 (hA n hn).2
    have h1:sL (K n)*qy n/DN n≤ DN n ^ (3/800:ℝ)*DN n ^ (1/100:ℝ)/DN n:=by
      gcongr
      · exact jk (hK n hn).1 (hA n hn).1 (hK n hn).2
      · exact th n
    have h2:DN n ^ (3/800:ℝ)*DN n ^ (1/100:ℝ)/DN n =
        DN n ^ (-(1/8:ℝ))*(DN n ^ (-(1:ℝ))) ^ (689/800:ℝ):=by
      rw [← rpow_add pb,rpow_neg_one,inv_rpow pb.le,
        ← rpow_neg pb.le,div_eq_mul_inv,← rpow_neg_one,← rpow_add pb,
        ← rpow_add pb]
      norm_num
    have h3:(DN n ^ (-(1:ℝ))) ^ (689/800:ℝ)≤(L:ℝ) ^ (-(86:ℝ)):=by
      have:DN n ^ (-(1:ℝ))≤((L:ℝ) ^ (100:ℝ)) ^ (-(1:ℝ)):=by
        have e:(L:ℝ) ^ (100:ℝ)=(L:ℝ) ^ (100:ℕ):=by
          exact_mod_cast rpow_natCast (L:ℝ) 100
        rw [e]
        exact rpow_le_rpow_of_nonpos (by positivity) hLD (by norm_num)
      calc (DN n ^ (-(1:ℝ))) ^ (689/800:ℝ)
          ≤(((L:ℝ) ^ (100:ℝ)) ^ (-(1:ℝ))) ^ (689/800:ℝ):=
            c2 (by positivity) this (by norm_num)
        _ =(L:ℝ) ^ (-(689/8:ℝ)):=by
            rw [← rpow_mul tE.le,← rpow_mul tE.le]; norm_num
        _ ≤(L:ℝ) ^ (-(86:ℝ)):=a4 hL1 (by norm_num)
    calc sL (K n)*qy n/DN n≤ _:=h1
      _ =_:=h2
      _ ≤ DN n ^ (-(1/8:ℝ))*(L:ℝ) ^ (-(86:ℝ)):=by gcongr
  calc ∑ n∈A,sL (K n)*qy n/DN n
      ≤∑ n∈A,DN n ^ (-(1/8:ℝ))*(L:ℝ) ^ (-(86:ℝ)):=a0 zi
    _ =(∑ n∈A,DN n ^ (-(1/8:ℝ)))*(L:ℝ) ^ (-(86:ℝ)):=by rw [sum_mul]
    _ ≤(2/10 ^ 9)*(L:ℝ) ^ (-(86:ℝ)):=by
        gcongr; exact kU A λn hn=>(hA n hn).1
    _ ≤1*(L:ℝ) ^ (-(20:ℝ)):=by
        apply c3 (by norm_num) (a4 hL1 (by norm_num))
          (by positivity) (by norm_num)
    _ =(L:ℝ) ^ (-(20:ℝ)):=one_mul _
end NAPart1.CN
end
section
open Real
namespace NAPart1.CN
structure Setup where
 t₀:ℕ
 W:WalshData t₀
 four_le_t₀:4≤ t₀
def q5 (t₀ t:ℕ):ℕ:=∑ s∈Ico t₀ t,4 ^ s
theorem ua {t₀ t:ℕ} (h:t≤ t₀):q5 t₀ t=0:=by
 simp [q5,Ico_eq_empty_of_le h]
theorem uw (t₀:ℕ):q5 t₀ t₀=0:=ua le_rfl
theorem yQ {t₀ t:ℕ} (h:t₀≤ t) :
  q5 t₀ (t+1)=q5 t₀ t+4 ^ t:=
 sum_Ico_succ_top h _
theorem qs (t₀:ℕ):Monotone (q5 t₀):=λ_ _ h=>
 sum_le_sum_of_subset (Ico_subset_Ico_right h)
theorem zP (t₀ t:ℕ):t-t₀≤ q5 t₀ t:=by
 induction t with
 | zero=>simp
 | succ t ih=>
  rcases le_or_gt t₀ t with h | h
  ·rw [yQ h]
   have:=Nat.one_le_pow t 4 (by norm_num)
   omega
  ·omega
theorem kE (t₀ j:ℕ) :∃t,t₀≤ t ∧ j < q5 t₀ (t+1):=
 ⟨t₀+j,by omega,by have:=zP t₀ (t₀+j+1); omega⟩
def lev (t₀ j:ℕ):ℕ:=Nat.find (kE t₀ j)
theorem t₀_le_lev (t₀ j:ℕ):t₀≤ lev t₀ j:=(Nat.find_spec (kE t₀ j)).1
theorem qw (t₀ j:ℕ):j < q5 t₀ (lev t₀ j+1):=
 (Nat.find_spec (kE t₀ j)).2
theorem yW (t₀ j:ℕ):q5 t₀ (lev t₀ j)≤ j:=by
 rcases Nat.eq_or_lt_of_le (t₀_le_lev t₀ j) with h | h
 ·rw [← h,uw]; exact Nat.zero_le _
 ·have b5:=Nat.find_min (kE t₀ j) (m:=lev t₀ j-1)
   (show lev t₀ j-1 < lev t₀ j by omega)
  simp only [not_and,not_lt] at b5
  have:=b5 (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at this
theorem pr {t₀ j t:ℕ} (ht:t₀≤ t) :
  lev t₀ j=t↔q5 t₀ t≤ j ∧ j < q5 t₀ (t+1):=by
 constructor
 ·rintro rfl; exact ⟨yW t₀ j,qw t₀ j⟩
 ·rintro ⟨h1,h2⟩
  have hl1:=yW t₀ j
  have hl2:=qw t₀ j
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  ·have:=qs t₀ (show lev t₀ j+1≤ t by omega); omega
  ·have:=qs t₀ (show t+1≤ lev t₀ j by omega); omega
theorem jl {t₀ t c:ℕ} (ht:t₀≤ t) (hc:c < 4 ^ t) :
  lev t₀ (q5 t₀ t+c)=t:=by
 rw [pr ht,yQ ht]; omega
theorem t3 (t₀:ℕ):Monotone (lev t₀):=by
 intro j k hjk
 by_contra h
 push Not at h
 have h1:=qw t₀ k
 have h2:=yW t₀ j
 have:=qs t₀ (show lev t₀ k+1≤ lev t₀ j by omega)
 omega
structure LIPart1 where
 lo:ℕ
 hi:ℕ
 lo_le_hi:lo≤ hi
 deriving DecidableEq
namespace LIPart1
theorem bQ {I J:LIPart1} (h₁:I.lo=J.lo) (h₂:I.hi=J.hi):I=J:=by
 cases I; cases J; simp_all
instance:Countable LIPart1:=
 Function.Injective.countable (f:=λI:LIPart1=>(I.lo,I.hi))
  λ_ _ h=>bQ (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2
instance:Inhabited LIPart1:=⟨⟨0,0,le_rfl⟩⟩
instance:Membership ℕ LIPart1:=⟨λI t=>I.lo≤ t ∧ t≤ I.hi⟩
theorem mem_def {I:LIPart1} {t:ℕ}:t∈I↔I.lo≤ t ∧ t≤ I.hi:=Iff.rfl
instance:HasSubset LIPart1:=⟨λI J=>J.lo≤ I.lo ∧ I.hi≤ J.hi⟩
theorem subset_def {I J:LIPart1}:I⊆J↔J.lo≤ I.lo ∧ I.hi≤ J.hi:=Iff.rfl
theorem subset_refl (I:LIPart1):I⊆I:=⟨le_rfl,le_rfl⟩
theorem subset_trans {I J K:LIPart1} (h₁:I⊆J) (h₂:J⊆K):I⊆K:=
 ⟨c8 h₂.1 h₁.1,c8 h₁.2 h₂.2⟩
theorem lc {I J:LIPart1} (h:I⊆J) {t:ℕ} (ht:t∈I):t∈J:=
 ⟨c8 h.1 ht.1,c8 ht.2 h.2⟩
def single (t:ℕ):LIPart1:=⟨t,t,le_rfl⟩
def pairOf (t:ℕ):LIPart1:=⟨t,t+1,Nat.le_succ t⟩
def hull (I J:LIPart1):LIPart1:=
 ⟨min I.lo J.lo,max I.hi J.hi,c8 (min_le_left _ _) (c8 I.lo_le_hi (le_max_left _ _))⟩
theorem l6 (I J:LIPart1):I⊆hull I J:=
 ⟨min_le_left _ _,le_max_left _ _⟩
theorem l7 (I J:LIPart1):J⊆hull I J:=
 ⟨min_le_right _ _,le_max_right _ _⟩
def Precedes (I J:LIPart1):Prop:=I.hi < J.lo
def Meets (I J:LIPart1):Prop:=I.lo≤ J.hi ∧ J.lo≤ I.hi
instance (I J:LIPart1):Decidable (I.Precedes J):=inferInstanceAs (Decidable (_ < _))
instance (I J:LIPart1):Decidable (I.Meets J):=inferInstanceAs (Decidable (_ ∧ _))
theorem Meets.symm {I J:LIPart1} (h:I.Meets J):J.Meets I:=⟨h.2,h.1⟩
theorem u3 {I J:LIPart1} {t:ℕ} (hI:t∈I) (hJ:t∈J):I.Meets J:=
 ⟨c8 hI.1 hJ.2,c8 hJ.1 hI.2⟩
def coords (t₀:ℕ) (I:LIPart1):Finset ℕ:=
 Ico (q5 t₀ I.lo) (q5 t₀ (I.hi+1))
theorem mem_coords {t₀:ℕ} {I:LIPart1} {j:ℕ} :
  j∈I.coords t₀↔lev t₀ j∈I:=by
 rw [coords,mem_Ico,mem_def]
 have hl1:=yW t₀ j
 have hl2:=qw t₀ j
 constructor
 ·rintro ⟨h1,h2⟩
  constructor
  ·by_contra hc
   push Not at hc
   have:=qs t₀ (show lev t₀ j+1≤ I.lo by omega); omega
  ·by_contra hc
   push Not at hc
   have:=qs t₀ (show I.hi+1≤ lev t₀ j by omega); omega
 ·rintro ⟨h1,h2⟩
  exact ⟨c8 (qs t₀ h1) hl1,
   c7 hl2 (qs t₀ (by omega))⟩
theorem lb {t₀:ℕ} {I J:LIPart1} (h:I⊆J):I.coords t₀⊆J.coords t₀:=
 Ico_subset_Ico (qs t₀ h.1) (qs t₀ (by have:=h.2; omega))
theorem l8 {t₀:ℕ} {I J:LIPart1} (h:¬ I.Meets J) :
  Disjoint (I.coords t₀) (J.coords t₀):=by
 rw [disjoint_left]
 intro j h₁ h₂
 rw [mem_coords] at h₁ h₂
 exact h (u3 h₁ h₂)
theorem la (t₀ j:ℕ):lev t₀ j∈single (lev t₀ j):=⟨le_rfl,le_rfl⟩
theorem l9 (t₀ j:ℕ):j∈(single (lev t₀ j)).coords t₀:=
 mem_coords.2 (la t₀ j)
theorem l2 {ι:Type*} [LinearOrder ι] {s:Finset ι}
    {I:ι→LIPart1} (hI :∀i∈s,∀i' ∈s,i < i' →(I i).Precedes (I i'))
    (K:LIPart1) :
    (s.filter λi=>(I i).Meets K).card≤ K.hi+1-K.lo:=by
  classical
  have mH :∀i∈s.filter (λi=>(I i).Meets K),
      max (I i).lo K.lo∈Icc K.lo K.hi:=by
    intro i hi
    rw [mem_filter] at hi;rw [mem_Icc]
    exact ⟨le_max_right _ _,max_le hi.2.1 K.lo_le_hi⟩
  have ml:Set.InjOn (λi=>max (I i).lo K.lo) ↑(s.filter λi=>(I i).Meets K):=by
    intro i hi i' hi' heq
    rw [mem_coe,mem_filter] at hi hi'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1:=hI i hi.1 i' hi'.1 hlt
      have h2:max (I i).lo K.lo≤(I i).hi:=max_le (I i).lo_le_hi hi.2.2
      have h3:(I i').lo≤ max (I i').lo K.lo:=le_max_left _ _
      simp only at heq;unfold Precedes at h1;omega
    · have h1:=hI i' hi'.1 i hi.1 hlt
      have h2:max (I i').lo K.lo≤(I i').hi:=max_le (I i').lo_le_hi hi'.2.2
      have h3:(I i).lo≤ max (I i).lo K.lo:=le_max_left _ _
      simp only at heq;unfold Precedes at h1;omega
  calc (s.filter λi=>(I i).Meets K).card≤(Icc K.lo K.hi).card:=
        card_le_card_of_injOn _ mH ml
    _ =K.hi+1-K.lo:=Nat.card_Icc _ _
end LIPart1
section Pairing
variable {𝕜:Type*} [RCLike 𝕜]
def pair (f x:ℕ→₀ 𝕜):𝕜:=x.sum λj a=>f j*a
theorem yi (f x:ℕ→₀ 𝕜) {s:Finset ℕ} (h:x.support⊆s) :
  pair f x=∑ j∈s,f j*x j:=
 Finsupp.sum_of_support_subset x h (λj a=>f j*a) (λ_ _=>mul_zero _)
theorem yY (f x:ℕ→₀ 𝕜) {s:Finset ℕ} (h:f.support⊆s) :
  pair f x=∑ j∈s,f j*x j:=by
 classical
 rw [yi f x (subset_union_left (s₂:=s))]
 symm
 refine sum_subset subset_union_right ?_
 intro j _ hj
 have:f j=0:=Finsupp.notMem_support_iff.1 λh'=>hj (h h')
 rw [this,zero_mul]
theorem vC (f g x:ℕ→₀ 𝕜):pair (f+g) x=pair f x+pair g x:=by
 simp only [pair,Finsupp.coe_add,Pi.add_apply,add_mul,Finsupp.sum_add]
theorem qM (c:𝕜) (f x:ℕ→₀ 𝕜):pair (c•f) x=c*pair f x:=by
 simp only [pair,Finsupp.coe_smul,Pi.smul_apply,smul_eq_mul,Finsupp.mul_sum,mul_assoc]
theorem yL (f x y:ℕ→₀ 𝕜):pair f (x+y)=pair f x+pair f y:=by
 unfold pair;rw [Finsupp.sum_add_index' (λ_=>mul_zero _) (λ_ _ _=>mul_add _ _ _)]
theorem qt (c:𝕜) (f x:ℕ→₀ 𝕜):pair f (c•x)=c*pair f x:=by
 unfold pair;rw [Finsupp.sum_smul_index' (λ_=>mul_zero _),Finsupp.mul_sum]
 refine a9 rfl λj _=>?_
 simp only [smul_eq_mul]; ring
def mo:(ℕ→₀ 𝕜)→ₗ[𝕜] (ℕ→₀ 𝕜)→ₗ[𝕜] 𝕜:=
 LinearMap.mk₂ 𝕜 pair vC (λc f x=>qM c f x) yL
  (λc f x=>qt c f x)
@[simp] theorem pairing_apply (f x:ℕ →₀ 𝕜):mo f x = pair f x:=rfl
@[simp] theorem pair_zero_left (x:ℕ →₀ 𝕜):pair 0 x = 0:=by
 simp [pair]
@[simp] theorem pair_zero_right (f:ℕ →₀ 𝕜):pair f 0 = 0:=by
 simp [pair]
theorem mq (f g x:ℕ→₀ 𝕜):pair (f-g) x=pair f x-pair g x:=
 map_sub (mo.flip x) f g
theorem zu {ι:Type*} (s:Finset ι) (f:ι→ℕ→₀ 𝕜) (x:ℕ→₀ 𝕜) :
  pair (∑ i∈s,f i) x=∑ i∈s,pair (f i) x:=
 map_sum (mo.flip x) f s
theorem qv {ι:Type*} (s:Finset ι) (f:ℕ→₀ 𝕜) (x:ι→ℕ→₀ 𝕜) :
  pair f (∑ i∈s,x i)=∑ i∈s,pair f (x i):=
 map_sum (mo f) x s
@[simp] theorem pair_single_right (f:ℕ →₀ 𝕜) (j:ℕ) (a:𝕜) :
  pair f (Finsupp.single j a)=f j*a:=by
 simp [pair]
@[simp] theorem pair_single_left (j:ℕ) (a:𝕜) (x:ℕ →₀ 𝕜) :
  pair (Finsupp.single j a) x=a*x j:=by
 classical
 rw [yY _ _ Finsupp.support_single_subset,sum_singleton,
  Finsupp.single_eq_same]
theorem qh (f x:ℕ→₀ 𝕜) (h:Disjoint f.support x.support) :
  pair f x=0:=by
 rw [yi f x subset_rfl]
 refine sum_eq_zero λj hj=>?_
 have:f j=0:=Finsupp.notMem_support_iff.1 (disjoint_right.1 h hj)
 rw [this,zero_mul]
theorem mN (f x:ℕ→₀ 𝕜):‖pair f x‖≤∑ j∈x.support,‖f j‖*‖x j‖:=by
 rw [yi f x subset_rfl]
 refine (c4 _ _).trans (le_of_eq ?_)
 simp only [norm_mul]
end Pairing
def qn (t:ℕ):ℝ:=((4:ℝ) ^ t) ^ (1/16:ℝ)
theorem v8 (t:ℕ):0 < qn t:=by unfold qn; positivity
variable (𝕜:Type*) [RCLike 𝕜]
def F₀gen (S:Setup):Set 𝕜:=
 {RCLike.I}∪
  Set.range (λa:(t:ℕ)×Fin (8*4 ^ t)×Fin (4 ^ t)=>
   ((qn a.1*S.W.p a.1 a.2.1 a.2.2:ℝ):𝕜))∪
  Set.range (λa:(t:ℕ)×Fin (8*4 ^ t)×Fin (4 ^ (t+1))=>
   ((qn a.1*S.W.q a.1 a.2.1 a.2.2:ℝ):𝕜))∪
  Set.range (λL:ℕ=>((bL L:ℝ):𝕜))∪
  Set.range (λL:ℕ=>((sL L:ℝ):𝕜))∪
  Set.range (λL:ℕ=>((tL L:ℝ):𝕜))∪
  Set.range (λa:ℕ×ℕ=>((qp a.1 a.2:ℝ):𝕜))
theorem F₀gen_countable (S:Setup):(F₀gen 𝕜 S).Countable:=by
 unfold F₀gen
 refine Set.Countable.union (Set.Countable.union (Set.Countable.union (Set.Countable.union
  (Set.Countable.union (Set.Countable.union (Set.countable_singleton _) ?_) ?_) ?_) ?_) ?_) ?_ <;>
 exact Set.countable_range _
def F₀ (S:Setup):Subfield 𝕜:=Subfield.closure (F₀gen 𝕜 S)
instance (S:Setup):Countable (F₀ 𝕜 S):=by
 rw [← Cardinal.mk_le_aleph0_iff]
 refine (Subfield.cardinalMk_closure_le_max _).trans (max_le ?_ le_rfl)
 exact Cardinal.mk_le_aleph0_iff.2 (F₀gen_countable 𝕜 S).to_subtype
variable {𝕜} (S:Setup)
theorem mem_F₀_of_mem_gen {a:𝕜} (h:a∈F₀gen 𝕜 S):a∈F₀ 𝕜 S:=Subfield.subset_closure h
theorem ux₀:(RCLike.I:𝕜)∈F₀ 𝕜 S:=
 mem_F₀_of_mem_gen S (by unfold F₀gen; simp)
theorem vZ₀ (t:ℕ) (i:Fin (8*4 ^ t)) (c:Fin (4 ^ t)) :
  ((qn t*S.W.p t i c:ℝ):𝕜)∈F₀ 𝕜 S:=
 mem_F₀_of_mem_gen S (by
  unfold F₀gen
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨t,i,c⟩,rfl⟩))))))
theorem k0₀ (t:ℕ) (i:Fin (8*4 ^ t)) (c:Fin (4 ^ (t+1))) :
  ((qn t*S.W.q t i c:ℝ):𝕜)∈F₀ 𝕜 S:=
 mem_F₀_of_mem_gen S (by
  unfold F₀gen
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨t,i,c⟩,rfl⟩)))))
theorem t4₀ (L:ℕ):((bL L:ℝ):𝕜)∈F₀ 𝕜 S:=
 mem_F₀_of_mem_gen S (by unfold F₀gen; exact Or.inl (Or.inl (Or.inl (Or.inr ⟨L,rfl⟩))))
theorem ph₀ (L:ℕ):((sL L:ℝ):𝕜)∈F₀ 𝕜 S:=
 mem_F₀_of_mem_gen S (by unfold F₀gen; exact Or.inl (Or.inl (Or.inr ⟨L,rfl⟩)))
theorem t5₀ (L:ℕ):((tL L:ℝ):𝕜)∈F₀ 𝕜 S:=
 mem_F₀_of_mem_gen S (by unfold F₀gen; exact Or.inl (Or.inr ⟨L,rfl⟩))
theorem p2₀ (n r:ℕ):((qp n r:ℝ):𝕜)∈F₀ 𝕜 S:=
 mem_F₀_of_mem_gen S (by unfold F₀gen; exact Or.inr ⟨(n,r),rfl⟩)
theorem vD₀ (q:ℚ):(q:𝕜)∈F₀ 𝕜 S:=SubfieldClass.ratCast_mem _ q
theorem p3₀:((q3:ℝ):𝕜)∈F₀ 𝕜 S:=by
 have:((q3:ℝ):𝕜)=((1/10:ℚ):𝕜):=by
  rw [q3,ofReal_div,ofReal_one,ofReal_ofNat]; push_cast; rfl
 rw [this]; exact vD₀ S _
def qx (t₀ t:ℕ) (row:Fin (4 ^ t)→ℝ):ℕ→₀ 𝕜:=
 ∑ c:Fin (4 ^ t),Finsupp.single (q5 t₀ t+c) ((row c:ℝ):𝕜)
def v0 (t:ℕ) (i:Fin (8*4 ^ t)):ℕ→₀ 𝕜:=qx S.t₀ t (S.W.p t i)
def v1 (t:ℕ) (i:Fin (8*4 ^ t)):ℕ→₀ 𝕜:=qx S.t₀ (t+1) (S.W.q t i)
def yt (t:ℕ) (i:Fin (8*4 ^ t)):ℕ→₀ 𝕜:=
 ((qn t:ℝ):𝕜)•(v0 S t i+v1 S t i)
def yu (t:ℕ) (i:Fin (8*4 ^ t)):ℕ→₀ 𝕜:=
 ((qn t:ℝ):𝕜)•(v0 S t i-v1 S t i)
end NAPart1.CN
end
section
namespace NAPart1.CN
variable (𝕜:Type*) [RCLike 𝕜]
structure qN where
 f:ℕ→₀ 𝕜
 I:LIPart1
 J:LIPart1
instance:Inhabited (qN 𝕜):=⟨⟨0,default,default⟩⟩
structure EntryPart1 where
 I:LIPart1
 x:ℕ→₀ 𝕜
 coef:Fin 2→𝕜
 atom:Fin 2→qN 𝕜
structure FormalEntry where
 I:LIPart1
 x:ℕ→₀ 𝕜
 d:ℕ→₀ 𝕜
abbrev PrefixPart1:=ℕ×List (List (FormalEntry 𝕜))
structure RCPart1 where
 root:ℕ
 blocks:List (List (EntryPart1 𝕜))
variable {𝕜}
namespace EntryPart1
def d (e:EntryPart1 𝕜):ℕ→₀ 𝕜:=∑ k,e.coef k•(e.atom k).f
instance:Inhabited (EntryPart1 𝕜):=⟨⟨default,0,0,λ_=>default⟩⟩
theorem d_eq (e:EntryPart1 𝕜):e.d=e.coef 0•(e.atom 0).f+e.coef 1•(e.atom 1).f:=by
 simp [d,Fin.sum_univ_two]
@[simp] theorem default_d:(default:EntryPart1 𝕜).d = 0:=by
 simp [d,default]
@[simp] theorem default_x:(default:EntryPart1 𝕜).x = 0:=rfl
def formal (e:EntryPart1 𝕜):FormalEntry 𝕜:=⟨e.I,e.x,e.d⟩
end EntryPart1
namespace RCPart1
def block (ρ:RCPart1 𝕜) (k:ℕ):List (EntryPart1 𝕜):=ρ.blocks.getD k []
def entry (ρ:RCPart1 𝕜) (k j:ℕ):EntryPart1 𝕜:=(ρ.block k).getD j default
def entries (ρ:RCPart1 𝕜):List (EntryPart1 𝕜):=ρ.blocks.flatten
def prefixAt (ρ:RCPart1 𝕜) (k:ℕ):PrefixPart1 𝕜:=
 (ρ.root,(ρ.blocks.take k).map (List.map EntryPart1.formal))
theorem entry_mem_entries {ρ:RCPart1 𝕜} {k j:ℕ} (hk:k < ρ.blocks.length)
  (hj:j < (ρ.block k).length):ρ.entry k j∈ρ.entries:=by
 unfold entry entries;rw [List.getD_eq_getElem _ _ hj]
 refine List.mem_flatten.2 ⟨ρ.block k,?_,List.getElem_mem hj⟩
 unfold block;rw [List.getD_eq_getElem _ _ hk]
 exact List.getElem_mem hk
theorem ub {ρ:RCPart1 𝕜} {k:ℕ} (hk:k < ρ.blocks.length) :
  ρ.block k∈ρ.blocks:=by
 unfold block; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
end RCPart1
variable (S:Setup)
def elemF₀ (a:𝕜):F₀ 𝕜 S:=by
 classical exact if h:a∈F₀ 𝕜 S then ⟨a,h⟩ else 0
theorem elemF₀_zero:elemF₀ S (0:𝕜)=0:=by
 classical
 unfold elemF₀;simp only [zero_mem,dite_true];rfl
theorem pI₀ {a:𝕜} (h:a∈F₀ 𝕜 S):(elemF₀ S a:𝕜)=a:=by
 classical
 unfold elemF₀; simp [h]
def jm₀ (x:ℕ→₀ 𝕜):ℕ→₀ F₀ 𝕜 S:=Finsupp.mapRange (elemF₀ S) (elemF₀_zero S) x
def arrayOfF₀ (x:ℕ→₀ F₀ 𝕜 S):ℕ→₀ 𝕜:=
 Finsupp.mapRange (λa:F₀ 𝕜 S=>(a:𝕜)) rfl x
theorem arrayOfF₀_arrayToF₀ {x:ℕ→₀ 𝕜} (h :∀j,x j∈F₀ 𝕜 S) :
  arrayOfF₀ S (jm₀ S x)=x:=by
 ext j
 simp [arrayOfF₀,jm₀,pI₀ S (h j)]
variable (𝕜) in
abbrev mr₀:=ℕ×List (List (LIPart1×(ℕ→₀ F₀ 𝕜 S)×(ℕ→₀ F₀ 𝕜 S)))
variable {S}
namespace PrefixPart1
def toPrefixF₀ (S:Setup) (P:PrefixPart1 𝕜):mr₀ 𝕜 S:=
 (P.1,P.2.map (List.map λe=>(e.I,jm₀ S e.x,jm₀ S e.d)))
def ofPrefixF₀ (S:Setup) (P:mr₀ 𝕜 S):PrefixPart1 𝕜:=
 (P.1,P.2.map (List.map λe=>⟨e.1,arrayOfF₀ S e.2.1,arrayOfF₀ S e.2.2⟩))
def IsOverF₀ (S:Setup) (P:PrefixPart1 𝕜):Prop:=
 ∀b∈P.2,∀e∈b,(∀j,e.x j∈F₀ 𝕜 S) ∧∀j,e.d j∈F₀ 𝕜 S
theorem ofPrefixF₀_toPrefixF₀ {P:PrefixPart1 𝕜} (h:P.IsOverF₀ S) :
  ofPrefixF₀ S (toPrefixF₀ S P)=P:=by
 obtain ⟨L,bs⟩:=P
 simp only [ofPrefixF₀,toPrefixF₀,List.map_map,Prod.mk.injEq,true_and]
 conv_rhs=>rw [← List.map_id bs]
 refine List.map_congr_left λb hb=>?_
 simp only [Function.comp_apply,List.map_map,id]
 conv_rhs=>rw [← List.map_id b]
 refine List.map_congr_left λe he=>?_
 obtain ⟨hx,hd⟩:=h b hb e he
 simp only [Function.comp_apply,id,arrayOfF₀_arrayToF₀ S hx,arrayOfF₀_arrayToF₀ S hd]
theorem toPrefixF₀_injective {P P':PrefixPart1 𝕜} (h:P.IsOverF₀ S) (h':P'.IsOverF₀ S)
  (heq:toPrefixF₀ S P=toPrefixF₀ S P'):P=P':=by
 rw [← ofPrefixF₀_toPrefixF₀ h,← ofPrefixF₀_toPrefixF₀ h',heq]
def bound (P:PrefixPart1 𝕜):ℕ:=
 P.1+(P.2.map λb=>b.length+(b.map λe=>e.I.hi).sum).sum
theorem root_le_bound (P:PrefixPart1 𝕜):P.1≤ P.bound:=Nat.le_add_right _ _
theorem length_le_bound (P:PrefixPart1 𝕜) {b:List (FormalEntry 𝕜)} (hb:b∈P.2) :
  b.length≤ P.bound:=by
 unfold bound
 have:b.length+(b.map λe=>e.I.hi).sum≤
   (P.2.map λb=>b.length+(b.map λe=>e.I.hi).sum).sum:=
  List.le_sum_of_mem (List.mem_map.2 ⟨b,hb,rfl⟩)
 omega
theorem hi_le_bound (P:PrefixPart1 𝕜) {b:List (FormalEntry 𝕜)} (hb:b∈P.2)
  {e:FormalEntry 𝕜} (he:e∈b):e.I.hi≤ P.bound:=by
 unfold bound
 have h1:e.I.hi≤(b.map λe=>e.I.hi).sum:=List.le_sum_of_mem (List.mem_map.2 ⟨e,he,rfl⟩)
 have h2:b.length+(b.map λe=>e.I.hi).sum≤
   (P.2.map λb=>b.length+(b.map λe=>e.I.hi).sum).sum:=
  List.le_sum_of_mem (List.mem_map.2 ⟨b,hb,rfl⟩)
 omega
end PrefixPart1
variable (S)
def pj (P:PrefixPart1 𝕜):ℕ:=
 letI:=Encodable.ofCountable (mr₀ 𝕜 S)
 vj S.t₀ (Nat.pair (Encodable.encode (PrefixPart1.toPrefixF₀ S P)) P.bound)
theorem vk (P:PrefixPart1 𝕜):qm S.t₀ (pj S P):=⟨_,rfl⟩
theorem jn (P:PrefixPart1 𝕜):P.bound < pj S P:=
 lt_of_le_of_lt (Nat.right_le_pair _ _) (mm _ _)
theorem jo (P:PrefixPart1 𝕜):P.bound≤ qy (pj S P):=
 c8 (Nat.right_le_pair _ _) (jj _ _)
theorem mO (P:PrefixPart1 𝕜):P.1 < pj S P:=
 lt_of_le_of_lt P.root_le_bound (jn S P)
theorem uW (P:PrefixPart1 𝕜) {b:List (FormalEntry 𝕜)} (hb:b∈P.2) :
  b.length < pj S P:=
 lt_of_le_of_lt (P.length_le_bound hb) (jn S P)
theorem uy (P:PrefixPart1 𝕜) {b:List (FormalEntry 𝕜)} (hb:b∈P.2)
  {e:FormalEntry 𝕜} (he:e∈b):e.I.hi≤ qy (pj S P):=
 c8 (P.hi_le_bound hb he) (jo S P)
theorem kV {P P':PrefixPart1 𝕜} (h:P.IsOverF₀ S) (h':P'.IsOverF₀ S)
  (heq:pj S P=pj S P'):P=P':=by
 let _:=Encodable.ofCountable (mr₀ 𝕜 S)
 have h1:=zt S.t₀ heq
 have h2:=Nat.pair_eq_pair.1 (by omega :
  Nat.pair (Encodable.encode (PrefixPart1.toPrefixF₀ S P)) P.bound =
   Nat.pair (Encodable.encode (PrefixPart1.toPrefixF₀ S P')) P'.bound)
 exact PrefixPart1.toPrefixF₀_injective h h' (Encodable.encode_injective h2.1)
def pJ (𝕜:Type*) [RCLike 𝕜] (S:Setup) (n:ℕ):ℕ:=by
 classical
 exact if h :∃P:PrefixPart1 𝕜,P.IsOverF₀ S ∧ pj S P=n then h.choose.1 else 0
theorem p4 {P:PrefixPart1 𝕜} (h:P.IsOverF₀ S):pJ 𝕜 S (pj S P)=P.1:=by
 classical
 have hex :∃P':PrefixPart1 𝕜,P'.IsOverF₀ S ∧ pj S P' =pj S P:=⟨P,h,rfl⟩
 unfold pJ;simp only [hex,dite_true]
 have:=hex.choose_spec
 rw [kV S this.1 h this.2]
structure EntryPart1.Valid (T:Set (qN 𝕜)) (e:EntryPart1 𝕜):Prop where
 t₀_le:S.t₀≤ e.I.lo
 x_support:e.x.support⊆e.I.coords S.t₀
 x_mem :∀j,e.x j∈F₀ 𝕜 S
 coef_mem :∀k,e.coef k∈F₀ 𝕜 S
 coef_norm:‖e.coef 0‖+‖e.coef 1‖≤1
 atom_mem :∀k,e.coef k≠0→e.atom k∈T
 atom_I :∀k,e.coef k≠0→(e.atom k).I⊆e.I
 annihilates:pair e.d e.x=0
namespace RCPart1
def label (ρ:RCPart1 𝕜) (k:ℕ):ℕ:=pj S (ρ.prefixAt k)
end RCPart1
structure RCPart1.Valid (T:Set (qN 𝕜)) (ρ:RCPart1 𝕜):Prop where
 isRoot:u1 S.t₀ ρ.root
 length_blocks:ρ.blocks.length=ρ.root
 length_block :∀k < ρ.root,(ρ.block k).length=ρ.label S k
 successive:ρ.entries.Pairwise λe e'=>e.I.Precedes e'.I
 entry_valid :∀e∈ρ.entries,e.Valid S T
variable {S}
theorem EntryPart1.Valid.mono {T T':Set (qN 𝕜)} (hT:T⊆T') {e:EntryPart1 𝕜}
  (h:e.Valid S T):e.Valid S T':=
 { h with atom_mem:=λk hk=>hT (h.atom_mem k hk)}
theorem RCPart1.Valid.mono {T T':Set (qN 𝕜)} (hT:T⊆T') {ρ:RCPart1 𝕜}
  (h:ρ.Valid S T):ρ.Valid S T':=
 { h with entry_valid:=λe he=>(h.entry_valid e he).mono hT}
theorem EntryPart1.Valid.d_apply_eq_zero {T:Set (qN 𝕜)} {e:EntryPart1 𝕜} (h:e.Valid S T)
  (hT :∀a∈T,∀j∉a.I.coords S.t₀,a.f j=0) {j:ℕ} (hj:j∉e.I.coords S.t₀) :
  e.d j=0:=by
 rw [EntryPart1.d]
 simp only [Finsupp.coe_finsetSum,Finset.sum_apply,Finsupp.coe_smul,Pi.smul_apply,
  smul_eq_mul]
 refine sum_eq_zero λk _=>?_
 by_cases hk:e.coef k=0
 ·rw [hk,zero_mul]
 ·rw [hT _ (h.atom_mem k hk) j λhj'=>hj (LIPart1.lb (h.atom_I k hk) hj'),
   mul_zero]
theorem EntryPart1.Valid.d_mem {T:Set (qN 𝕜)} {e:EntryPart1 𝕜} (h:e.Valid S T)
  (hT :∀a∈T,∀j,a.f j∈F₀ 𝕜 S) (j:ℕ):e.d j∈F₀ 𝕜 S:=by
 rw [EntryPart1.d]
 simp only [Finsupp.coe_finsetSum,Finset.sum_apply,Finsupp.coe_smul,Pi.smul_apply,
  smul_eq_mul]
 refine sum_mem λk _=>?_
 by_cases hk:e.coef k=0
 ·rw [hk,zero_mul]; exact zero_mem _
 ·exact mul_mem (h.coef_mem k) (hT _ (h.atom_mem k hk) j)
namespace RCPart1
variable {T:Set (qN 𝕜)} {ρ:RCPart1 𝕜}
theorem Valid.ibl (_h:ρ.Valid S T) (k:ℕ):qm S.t₀ (ρ.label S k):=
 vk S _
theorem Valid.root_lt_label (_h:ρ.Valid S T) (k:ℕ):ρ.root < ρ.label S k:=
 mO S (ρ.prefixAt k)
theorem v2 {ρ:RCPart1 𝕜} {k k':ℕ} (hk:k < k') (hk':k < ρ.blocks.length) :
  (ρ.block k).map EntryPart1.formal∈(ρ.prefixAt k').2:=by
 unfold prefixAt block;rw [List.getD_eq_getElem _ _ hk']
 refine List.mem_map.2 ⟨ρ.blocks[k],?_,rfl⟩
 exact List.mem_iff_getElem.2 ⟨k,by simp [List.length_take]; omega,by simp⟩
theorem Valid.label_lt_label (h:ρ.Valid S T) {k k':ℕ} (hkk':k < k') (hk':k' < ρ.root) :
  ρ.label S k < ρ.label S k':=by
 have hk:k < ρ.blocks.length:=by rw [h.length_blocks]; omega
 have uv:=v2 hkk' hk
 have:=uW S _ uv
 rw [List.length_map,h.length_block k (by omega)] at this
 exact this
theorem Valid.label_strictMonoOn (h:ρ.Valid S T) :
  StrictMonoOn (ρ.label S) (Set.Iio ρ.root):=
 λ_ _ _ hk' hkk'=>h.label_lt_label hkk' hk'
theorem Valid.hi_le_tauN_label (h:ρ.Valid S T) {k k':ℕ} (hkk':k < k') (hk':k' < ρ.root)
  {e:EntryPart1 𝕜} (he:e∈ρ.block k):e.I.hi≤ qy (ρ.label S k'):=by
 have hk:k < ρ.blocks.length:=by rw [h.length_blocks]; omega
 exact uy S _ (v2 hkk' hk) (List.mem_map.2 ⟨e,he,rfl⟩)
theorem Valid.prefixAt_isOverF₀ (h:ρ.Valid S T) (hT :∀a∈T,∀j,a.f j∈F₀ 𝕜 S)
  (k:ℕ):(ρ.prefixAt k).IsOverF₀ S:=by
 intro b hb e he
 simp only [prefixAt,List.mem_map] at hb
 obtain ⟨b',hb',rfl⟩:=hb
 obtain ⟨e',he',rfl⟩:=List.mem_map.1 he
 have uv:e' ∈ρ.entries:=List.mem_flatten.2 ⟨b',List.mem_of_mem_take hb',he'⟩
 exact ⟨(h.entry_valid e' uv).x_mem,(h.entry_valid e' uv).d_mem hT⟩
theorem Valid.prefixAt_eq_of_label_eq {T':Set (qN 𝕜)} {ρ':RCPart1 𝕜} (h:ρ.Valid S T)
  (h':ρ'.Valid S T') (hT :∀a∈T,∀j,a.f j∈F₀ 𝕜 S)
  (hT' :∀a∈T',∀j,a.f j∈F₀ 𝕜 S) {k k':ℕ}
  (heq:ρ.label S k=ρ'.label S k'):ρ.prefixAt k=ρ'.prefixAt k':=
 kV S (h.prefixAt_isOverF₀ hT k) (h'.prefixAt_isOverF₀ hT' k') heq
theorem Valid.rootOf_label (h:ρ.Valid S T) (hT :∀a∈T,∀j,a.f j∈F₀ 𝕜 S) (k:ℕ) :
  pJ 𝕜 S (ρ.label S k)=ρ.root:=
 p4 S (h.prefixAt_isOverF₀ hT k)
theorem Valid.precedes_of_lt (h:ρ.Valid S T) {k j j':ℕ} (hk:k < ρ.root)
  (hjj':j < j') (hj':j' < (ρ.block k).length) :
  (ρ.entry k j).I.Precedes (ρ.entry k j').I:=by
 have hk':k < ρ.blocks.length:=by rw [h.length_blocks]; exact hk
 have hpw:=(List.pairwise_flatten.1 h.successive).1 (ρ.block k) (ub hk')
 unfold entry
 rw [List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ hj']
 exact List.pairwise_iff_getElem.1 hpw j j' (by omega) hj' hjj'
theorem Valid.precedes_of_block_lt (h:ρ.Valid S T) {k k' j j':ℕ} (hkk':k < k')
  (hk':k' < ρ.root) (hj:j < (ρ.block k).length) (hj':j' < (ρ.block k').length) :
  (ρ.entry k j).I.Precedes (ρ.entry k' j').I:=by
 have tS:ρ.blocks.length=ρ.root:=h.length_blocks
 have hpw:=(List.pairwise_flatten.1 h.successive).2
 have hb:=List.pairwise_iff_getElem.1 hpw k k' (by omega) (by omega) hkk'
 have e1:ρ.entry k j∈ρ.blocks[k]:=by
  have:ρ.entry k j∈ρ.block k:=by
   unfold entry; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  unfold block at this; rwa [List.getD_eq_getElem _ _ (by omega)] at this
 have e2:ρ.entry k' j' ∈ρ.blocks[k']:=by
  have:ρ.entry k' j' ∈ρ.block k':=by
   unfold entry; rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj'
  unfold block at this; rwa [List.getD_eq_getElem _ _ (by omega)] at this
 exact hb _ e1 _ e2
theorem Valid.entry_valid' (h:ρ.Valid S T) {k j:ℕ} (hk:k < ρ.root)
  (hj:j < (ρ.block k).length):(ρ.entry k j).Valid S T:=
 h.entry_valid _ (entry_mem_entries (by rw [h.length_blocks]; exact hk) hj)
end RCPart1
end NAPart1.CN
end
section
namespace NAPart1.CN
variable (𝕜:Type*) [RCLike 𝕜] (S:Setup)
def qr (j:ℕ):qN 𝕜:=
 ⟨Finsupp.single j 1,.single (lev S.t₀ j),.single (lev S.t₀ j)⟩
def kf (t:ℕ) (i:Fin (8*4 ^ t)):qN 𝕜:=
 ⟨yu S t i,.pairOf t,.pairOf t⟩
def qC:Set (qN 𝕜):=
 Set.range (qr 𝕜 S)∪{a | ∃t i,S.t₀≤ t ∧ a=kf 𝕜 S t i}∪
  {a | a.f=0 ∧ a.J⊆a.I ∧ S.t₀≤ a.I.lo}
structure RADPart1 where
 strong:Bool
 A:Finset ℕ
 record:ℕ→RCPart1 𝕜
 blk:ℕ→ℕ
 r:ℕ→ℕ
 R:ℕ→Finset ℕ
 θ:ℕ→ℕ→𝕜
 α:ℕ→𝕜
structure GADPart1 where
 s:Finset ℕ
 α:ℕ→𝕜
 ch:ℕ→qN 𝕜
variable {𝕜}
namespace RADPart1
variable (D:RADPart1 𝕜)
def entry (n j:ℕ):EntryPart1 𝕜:=(D.record n).entry (D.blk n) j
def weight (n:ℕ):ℝ:= if D.strong then sL (D.record n).root else tL (D.record n).root
def Q (n:ℕ):ℕ→₀ 𝕜:=
 ((qp n (D.r n):ℝ):𝕜)•∑ j∈D.R n,D.θ n j•(D.entry n j).d
def f:ℕ→₀ 𝕜:=∑ n∈D.A,(D.α n*(D.weight n:𝕜))•D.Q n
structure Valid (T:Set (qN 𝕜)):Prop where
 record_valid :∀n∈D.A,(D.record n).Valid S T
 blk_lt :∀n∈D.A,D.blk n < (D.record n).root
 label_eq :∀n∈D.A,(D.record n).label S (D.blk n)=n
 strong_rule:D.strong=true→∀n∈D.A,∀n' ∈D.A,
  (D.record n).root=(D.record n').root→D.record n=D.record n'
 r_pos :∀n∈D.A,1≤ D.r n
 r_le :∀n∈D.A,D.r n≤ n
 R_sub :∀n∈D.A,D.R n⊆range n
 card_R :∀n∈D.A,(D.R n).card≤ D.r n
 θ_sign :∀n∈D.A,∀j∈D.R n,D.θ n j=1 ∨ D.θ n j=-1
 α_mem :∀n∈D.A,D.α n∈F₀ 𝕜 S
 α_norm:∑ n∈D.A,‖D.α n‖ ^ (4/3:ℝ)≤1
structure Admissible (I J:LIPart1):Prop where
 J_sub:J⊆I
 t₀_le:S.t₀≤ I.lo
 entry_sub :∀n∈D.A,∀j∈D.R n,(D.entry n j).I⊆I
 footprint_sub :∀n∈D.A,∀j∈D.R n,∀k,(D.entry n j).coef k≠0→
  ((D.entry n j).atom k).J⊆J
 lo_le_tauN :∀n∈D.A,I.lo≤ qy n
variable {D}
theorem Valid.mono {T T':Set (qN 𝕜)} (hT:T⊆T') (h:D.Valid S T):D.Valid S T':=
 { h with record_valid:=λn hn=>(h.record_valid n hn).mono hT}
end RADPart1
namespace GADPart1
variable (G:GADPart1 𝕜)
def f:ℕ→₀ 𝕜:=((q3:ℝ):𝕜)•∑ l∈G.s,G.α l•(G.ch l).f
structure Valid (T:Set (qN 𝕜)):Prop where
 ch_mem :∀l∈G.s,G.ch l∈T
 α_mem :∀l∈G.s,G.α l∈F₀ 𝕜 S
 α_ne :∀l∈G.s,G.α l≠0
 α_norm:∑ l∈G.s,‖G.α l‖ ^ qg≤1
 successive :∀l∈G.s,∀l' ∈G.s,l < l' →(G.ch l).J.Precedes (G.ch l').J
structure Admissible (I J:LIPart1):Prop where
 J_sub:J⊆I
 t₀_le:S.t₀≤ I.lo
 footprint_sub :∀l∈G.s,(G.ch l).J⊆J
 left :∀l∈G.s,‖G.α l‖≤ exp ((S.t₀:ℝ)-I.lo)
variable {G}
theorem Valid.mono {T T':Set (qN 𝕜)} (hT:T⊆T') (h:G.Valid S T):G.Valid S T':=
 { h with ch_mem:=λl hl=>hT (h.ch_mem l hl)}
end GADPart1
def qW (T:Set (qN 𝕜)):Set (qN 𝕜):=
 {a | ∃D:RADPart1 𝕜,D.Valid S T ∧ a.f=D.f ∧ D.Admissible S a.I a.J}
def y7 (T:Set (qN 𝕜)):Set (qN 𝕜):=
 {a | ∃G:GADPart1 𝕜,G.Valid S T ∧ a.f=G.f ∧ G.Admissible S a.I a.J}
variable (𝕜)
def kJ:ℕ→Set (qN 𝕜)
 | 0=>qC 𝕜 S
 | s+1=>kJ s∪qW S (kJ s)∪y7 S (kJ s)
def V:Set (qN 𝕜):=⋃ s,kJ 𝕜 S s
variable {𝕜 S}
theorem ud {T T':Set (qN 𝕜)} (hT:T⊆T') :
  qW S T⊆qW S T':=by
 rintro a ⟨D,hD,hf,hI⟩; exact ⟨D,hD.mono S hT,hf,hI⟩
theorem uz {T T':Set (qN 𝕜)} (hT:T⊆T') :
  y7 S T⊆y7 S T':=by
 rintro a ⟨G,hG,hf,hI⟩; exact ⟨G,hG.mono S hT,hf,hI⟩
theorem jI (s:ℕ):kJ 𝕜 S s⊆kJ 𝕜 S (s+1):=λ_ h=>
 Or.inl (Or.inl h)
theorem mb:Monotone (kJ 𝕜 S):=monotone_nat_of_le_succ jI
theorem yn (s:ℕ):kJ 𝕜 S s⊆V 𝕜 S:=Set.subset_iUnion (kJ 𝕜 S) s
theorem uA {a:qN 𝕜}:a∈V 𝕜 S↔∃s,a∈kJ 𝕜 S s:=Set.mem_iUnion
theorem qJ:qC 𝕜 S⊆V 𝕜 S:=yn 0
theorem vl (s:ℕ):qW S (kJ 𝕜 S s)⊆V 𝕜 S:=
 λ_ h=>yn (s+1) (Or.inl (Or.inr h))
theorem vE (s:ℕ):y7 S (kJ 𝕜 S s)⊆V 𝕜 S:=
 λ_ h=>yn (s+1) (Or.inr h)
theorem qi (j:ℕ):qr 𝕜 S j∈V 𝕜 S:=
 qJ (Or.inl (Or.inl ⟨j,rfl⟩))
theorem kg {t:ℕ} (ht:S.t₀≤ t) (i:Fin (8*4 ^ t)) :
  kf 𝕜 S t i∈V 𝕜 S:=
 qJ (Or.inl (Or.inr ⟨t,i,ht,rfl⟩))
theorem kh {I J:LIPart1} (hJ:J⊆I) (hI:S.t₀≤ I.lo) :
  (⟨0,I,J⟩:qN 𝕜)∈V 𝕜 S:=
 qJ (Or.inr ⟨rfl,hJ,hI⟩)
theorem zQ {P:qN 𝕜→Prop} (initial :∀a∈qC 𝕜 S,P a)
  (record :∀T⊆V 𝕜 S,(∀b∈T,P b)→∀a∈qW S T,P a)
  (group :∀T⊆V 𝕜 S,(∀b∈T,P b)→∀a∈y7 S T,P a) :
  ∀a∈V 𝕜 S,P a:=by
 have key :∀s,∀a∈kJ 𝕜 S s,P a:=by
  intro s
  induction s with
  | zero=>exact initial
  | succ s ih=>
   rintro a ((ha | ha) | ha)
   ·exact ih a ha
   ·exact record _ (yn s) ih a ha
   ·exact group _ (yn s) ih a ha
 intro a ha
 obtain ⟨s,hs⟩:=uA.1 ha
 exact key s a hs
theorem zN {U:Set (qN 𝕜)} (hU:U.Finite) (hUV:U⊆V 𝕜 S) :
  ∃s,U⊆kJ 𝕜 S s:=by
 induction U,hU using Set.Finite.induction_on with
 | empty=>exact ⟨0,Set.empty_subset _⟩
 | @insert a U _ _ ih=>
  obtain ⟨s,hs⟩:=ih (λb hb=>hUV (Set.mem_insert_of_mem a hb))
  obtain ⟨s',hs'⟩:=uA.1 (hUV (Set.mem_insert a U))
  refine ⟨max s s',Set.insert_subset_iff.2 ⟨mb (le_max_right _ _) hs',?_⟩⟩
  exact hs.trans (mb (le_max_left _ _))
def RCPart1.usedAtoms (ρ:RCPart1 𝕜):Set (qN 𝕜):=
 {a | ∃e∈ρ.entries,∃k,e.coef k≠0 ∧ e.atom k=a}
theorem RCPart1.usedAtoms_finite (ρ:RCPart1 𝕜):ρ.usedAtoms.Finite:=by
 refine Set.Finite.subset (s:={a | a∈ρ.entries.flatMap λe=>[e.atom 0,e.atom 1]})
  (List.finite_toSet _) ?_
 rintro a ⟨e,he,k,-,rfl⟩
 simp only [Set.mem_ofPred_eq,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
 exact ⟨e,he,by fin_cases k <;> simp⟩
theorem RCPart1.Valid.usedAtoms_subset {T:Set (qN 𝕜)} {ρ:RCPart1 𝕜} (h:ρ.Valid S T) :
  ρ.usedAtoms⊆T:=by
 rintro a ⟨e,he,k,hk,rfl⟩; exact (h.entry_valid e he).atom_mem k hk
theorem RCPart1.Valid.of_usedAtoms_subset {T T':Set (qN 𝕜)} {ρ:RCPart1 𝕜} (h:ρ.Valid S T)
  (hT':ρ.usedAtoms⊆T'):ρ.Valid S T':=
 {h with
  entry_valid:=λe he=>
   { h.entry_valid e he with atom_mem:=λk hk=>hT' ⟨e,he,k,hk,rfl⟩}}
theorem y2:qW S (V 𝕜 S)⊆V 𝕜 S:=by
 rintro a ⟨D,hD,hf,hI⟩
 let U:Set (qN 𝕜):=⋃ n∈D.A,(D.record n).usedAtoms
 have tj:U.Finite:=Set.Finite.biUnion D.A.finite_toSet λn _=>(D.record n).usedAtoms_finite
 have hUV:U⊆V 𝕜 S:=Set.iUnion₂_subset λn hn=>(hD.record_valid n hn).usedAtoms_subset
 obtain ⟨s,hs⟩:=zN tj hUV
 have hD':D.Valid S (kJ 𝕜 S s):=
  {hD with
   record_valid:=λn hn=>(hD.record_valid n hn).of_usedAtoms_subset
    ((Set.subset_biUnion_of_mem (u:=λn=>(D.record n).usedAtoms) hn).trans hs)}
 exact vl s ⟨D,hD',hf,hI⟩
theorem y9:y7 S (V 𝕜 S)⊆V 𝕜 S:=by
 rintro a ⟨G,hG,hf,hI⟩
 have tj:(G.ch '' ↑G.s).Finite:=G.s.finite_toSet.image _
 have hUV:G.ch '' ↑G.s⊆V 𝕜 S:=by
  rintro b ⟨l,hl,rfl⟩; exact hG.ch_mem l hl
 obtain ⟨s,hs⟩:=zN tj hUV
 have hG':G.Valid S (kJ 𝕜 S s):=
  { hG with ch_mem:=λl hl=>hs ⟨l,hl,rfl⟩}
 exact vE s ⟨G,hG',hf,hI⟩
end NAPart1.CN
end
section
open Real
namespace NAPart1.CN
variable {𝕜:Type*} [RCLike 𝕜]
theorem z6 (t₀ t:ℕ) (row:Fin (4 ^ t)→ℝ) (j:ℕ) :
  (qx t₀ t row:ℕ→₀ 𝕜) j =
   ∑ c:Fin (4 ^ t),if q5 t₀ t+c=j then ((row c:ℝ):𝕜) else 0:=by
 simp [qx,Finsupp.single_apply]
theorem v3 (t₀ t:ℕ) (row:Fin (4 ^ t)→ℝ) (c:Fin (4 ^ t)) :
  (qx t₀ t row:ℕ→₀ 𝕜) (q5 t₀ t+c)=((row c:ℝ):𝕜):=by
 rw [z6,sum_eq_single c]
 ·simp
 ·intro c' _ hc'
  rw [ite_eq_rightPart1]
  intro h
  exact hc' (Fin.ext (by omega))
 ·simp
theorem z7 (t₀ t:ℕ) (row:Fin (4 ^ t)→ℝ) (j:ℕ) :
  (qx t₀ t row:ℕ→₀ 𝕜) j=0 ∨∃c,(qx t₀ t row:ℕ→₀ 𝕜) j=((row c:ℝ):𝕜):=by
 by_cases h :∃c:Fin (4 ^ t),q5 t₀ t+c=j
 ·obtain ⟨c,rfl⟩:=h
  exact Or.inr ⟨c,v3 t₀ t row c⟩
 ·push Not at h
  left
  rw [z6]
  exact sum_eq_zero λc _=>ite_eq_rightPart1 (h c)
theorem qU {t₀ t:ℕ} (ht:t₀≤ t) (row:Fin (4 ^ t)→ℝ) {j:ℕ}
  (hj:j∉(LIPart1.single t).coords t₀):(qx t₀ t row:ℕ→₀ 𝕜) j=0:=by
 rw [z6]
 refine sum_eq_zero λc _=>ite_eq_rightPart1 ?_
 rintro rfl
 apply hj
 rw [LIPart1.coords,mem_Ico];simp only [LIPart1.single];rw [yQ ht]
 exact ⟨Nat.le_add_right _ _,by have:=c.2; omega⟩
theorem zv {t₀ t:ℕ} (ht:t₀≤ t) (row:Fin (4 ^ t)→ℝ) :
  (qx t₀ t row:ℕ→₀ 𝕜).support⊆(LIPart1.single t).coords t₀:=by
 intro j hj
 by_contra h
 exact (Finsupp.mem_support_iff.1 hj) (qU ht row h)
theorem yN (t₀ t:ℕ) (a b:Fin (4 ^ t)→ℝ) :
  pair (qx t₀ t a:ℕ→₀ 𝕜) (qx t₀ t b)=((∑ c,a c*b c:ℝ):𝕜):=by
 have hb:(qx t₀ t b:ℕ→₀ 𝕜) =
   ∑ c:Fin (4 ^ t),Finsupp.single (q5 t₀ t+c) ((b c:ℝ):𝕜):=rfl
 rw [hb,qv];push_cast
 refine a9 rfl λc _=>?_
 rw [pair_single_right,v3]
theorem q6 {t₀ t t':ℕ} (ht:t₀≤ t) (ht':t₀≤ t') (hne:t≠t')
  (a:Fin (4 ^ t)→ℝ) (b:Fin (4 ^ t')→ℝ) :
  pair (qx t₀ t a:ℕ→₀ 𝕜) (qx t₀ t' b)=0:=by
 apply qh
 refine disjoint_of_subset_left (zv ht a)
  (disjoint_of_subset_right (zv ht' b) ?_)
 apply LIPart1.l8
 intro h
 simp only [LIPart1.Meets,LIPart1.single] at h;omega
theorem vF (t:ℕ):qn t=(2:ℝ) ^ ((t:ℝ)/8):=by
 rw [qn,show (4:ℝ)=2 ^ (2:ℝ) by norm_num,← rpow_natCast,
  ← rpow_mul (by norm_num),← rpow_mul (by norm_num)]
 congr 1; ring
theorem ki {x y:ℝ} (hy:0≤ y) (h:x ^ 2=y ^ 2):|x|=y:=by
 have:=(sq_eq_sq₀ (abs_nonneg x) hy).1 (by rw [sq_abs,h])
 exact this
theorem b7 {t₀:ℕ} (W:WalshData t₀) (t:ℕ) (i:Fin (8*4 ^ t)) (c:Fin (4 ^ t)) :
  |W.p t i c|=(2:ℝ) ^ (-(t:ℝ)):=by
 apply ki (by positivity)
 rw [W.p_sq,rpow_neg (by norm_num),inv_pow,rpow_natCast,← pow_mul,
  one_div,show (4:ℝ) ^ t=2 ^ (t*2) by rw [pow_mul']; norm_num]
theorem b8 {t₀:ℕ} (W:WalshData t₀) (t:ℕ) (i:Fin (8*4 ^ t))
  (c:Fin (4 ^ (t+1))):|W.q t i c|=(2:ℝ) ^ (-((t:ℝ)+1)):=by
 apply ki (by positivity)
 rw [W.q_sq,show ((t:ℝ)+1)=((t+1:ℕ):ℝ) by push_cast; ring,
  rpow_neg (by norm_num),inv_pow,rpow_natCast,← pow_mul,
  one_div,show (4:ℝ) ^ (t+1)=2 ^ ((t+1)*2) by rw [pow_mul']; norm_num]
theorem yo (t:ℕ) :
  ((4:ℝ) ^ t) ^ (-(1/4:ℝ))=(2:ℝ) ^ (-((t:ℝ)/2)):=by
 rw [show (4:ℝ)=2 ^ (2:ℝ) by norm_num,← rpow_natCast,
  ← rpow_mul (by norm_num),← rpow_mul (by norm_num)]
 congr 1; ring
variable (S:Setup)
theorem v9 (t:ℕ) (i:Fin (8*4 ^ t)) (j:ℕ) :
  (yu S t i:ℕ→₀ 𝕜) j=((qn t:ℝ):𝕜) *
   ((qx S.t₀ t (S.W.p t i):ℕ→₀ 𝕜) j-(qx S.t₀ (t+1) (S.W.q t i)) j):=by
 simp only [yu,v0,v1,Finsupp.smul_apply,Finsupp.sub_apply,smul_eq_mul]
theorem kW (t:ℕ) (i:Fin (8*4 ^ t)) (j:ℕ) :
  (yt S t i:ℕ→₀ 𝕜) j=((qn t:ℝ):𝕜) *
   ((qx S.t₀ t (S.W.p t i):ℕ→₀ 𝕜) j+(qx S.t₀ (t+1) (S.W.q t i)) j):=by
 simp only [yt,v0,v1,Finsupp.smul_apply,Finsupp.add_apply,smul_eq_mul]
theorem yZ {t:ℕ} (ht:2≤ t) (i:Fin (8*4 ^ t)) (j:ℕ) :
    ‖((qn t:ℝ):𝕜)‖*‖(qx S.t₀ t (S.W.p t i):ℕ→₀ 𝕜) j‖≤1/2 ∧
    ‖((qn t:ℝ):𝕜)‖*‖(qx S.t₀ (t+1) (S.W.q t i):ℕ→₀ 𝕜) j‖≤1/2:=by
  have hs:‖((qn t:ℝ):𝕜)‖=(2:ℝ) ^ ((t:ℝ)/8):=by
    rw [norm_ofReal,abs_of_pos (v8 t),vF]
  have ht':(2:ℝ)≤ t:=by exact_mod_cast ht
  have key:(2:ℝ) ^ ((t:ℝ)/8)*(2:ℝ) ^ (-(t:ℝ))≤1/2:=by
    rw [← rpow_add (by norm_num)]
    calc (2:ℝ) ^ ((t:ℝ)/8+-(t:ℝ))≤(2:ℝ) ^ (-1:ℝ):=
          a4 (by norm_num) (by linarith)
      _ =1/2:=by norm_num
  constructor
  · rcases z7 (𝕜:=𝕜) S.t₀ t (S.W.p t i) j with h | ⟨c,h⟩
    · rw [h,norm_zero,mul_zero]; norm_num
    · rw [h,hs,norm_ofReal,b7]; exact key
  · rcases z7 (𝕜:=𝕜) S.t₀ (t+1) (S.W.q t i) j with h | ⟨c,h⟩
    · rw [h,norm_zero,mul_zero]; norm_num
    · rw [h,hs,norm_ofReal,b8]
      refine c8 ?_ key
      gcongr
      · norm_num
      · linarith
theorem k1 {t:ℕ} (ht:2≤ t) (i:Fin (8*4 ^ t)) (j:ℕ) :
    ‖(yu S t i:ℕ→₀ 𝕜) j‖≤1:=by
  rw [v9,norm_mul]
  obtain ⟨h1,h2⟩:=yZ (𝕜:=𝕜) S ht i j
  calc _≤‖((qn t:ℝ):𝕜)‖*(‖(qx S.t₀ t (S.W.p t i):ℕ→₀ 𝕜) j‖ +
        ‖(qx S.t₀ (t+1) (S.W.q t i):ℕ→₀ 𝕜) j‖):=by
        gcongr; exact norm_sub_le _ _
    _ ≤1:=by rw [mul_add]; linarith
theorem k2 {t:ℕ} (ht:2≤ t) (i:Fin (8*4 ^ t)) (j:ℕ) :
    ‖(yt S t i:ℕ→₀ 𝕜) j‖≤1:=by
  rw [kW,norm_mul]
  obtain ⟨h1,h2⟩:=yZ (𝕜:=𝕜) S ht i j
  calc _≤‖((qn t:ℝ):𝕜)‖*(‖(qx S.t₀ t (S.W.p t i):ℕ→₀ 𝕜) j‖ +
        ‖(qx S.t₀ (t+1) (S.W.q t i):ℕ→₀ 𝕜) j‖):=by
        gcongr; exact c6 _ _
    _ ≤1:=by rw [mul_add]; linarith
theorem kK₀ (t:ℕ) (i:Fin (8*4 ^ t)) (j:ℕ) :
  (yu S t i:ℕ→₀ 𝕜) j∈F₀ 𝕜 S:=by
 rw [v9,mul_sub,z6,z6,mul_sum,mul_sum]
 refine sub_mem (sum_mem λc _=>?_) (sum_mem λc _=>?_)
 ·split_ifs
  ·rw [← ofReal_mul]; exact vZ₀ S t i c
  ·rw [mul_zero]; exact zero_mem _
 ·split_ifs
  ·rw [← ofReal_mul]; exact k0₀ S t i c
  ·rw [mul_zero]; exact zero_mem _
theorem vG {t:ℕ} (ht:S.t₀≤ t) (i:Fin (8*4 ^ t)) :
  (yu S t i:ℕ→₀ 𝕜).support⊆(LIPart1.pairOf t).coords S.t₀:=by
 intro j hj
 by_contra h
 apply Finsupp.mem_support_iff.1 hj
 have h1:j∉(LIPart1.single t).coords S.t₀:=λh'=>
  h (LIPart1.lb (I:=.single t) (J:=.pairOf t)
   ⟨le_rfl,Nat.le_succ t⟩ h')
 have h2:j∉(LIPart1.single (t+1)).coords S.t₀:=λh'=>
  h (LIPart1.lb (I:=.single (t+1)) (J:=.pairOf t)
   ⟨Nat.le_succ t,le_rfl⟩ h')
 rw [v9,qU ht _ h1,
  qU (Nat.le_succ_of_le ht) _ h2,sub_zero,mul_zero]
theorem vH {t:ℕ} (ht:S.t₀≤ t) (i:Fin (8*4 ^ t)) :
  (yt S t i:ℕ→₀ 𝕜).support⊆(LIPart1.pairOf t).coords S.t₀:=by
 intro j hj
 by_contra h
 apply Finsupp.mem_support_iff.1 hj
 have h1:j∉(LIPart1.single t).coords S.t₀:=λh'=>
  h (LIPart1.lb (I:=.single t) (J:=.pairOf t)
   ⟨le_rfl,Nat.le_succ t⟩ h')
 have h2:j∉(LIPart1.single (t+1)).coords S.t₀:=λh'=>
  h (LIPart1.lb (I:=.single (t+1)) (J:=.pairOf t)
   ⟨Nat.le_succ t,le_rfl⟩ h')
 rw [kW,qU ht _ h1,
  qU (Nat.le_succ_of_le ht) _ h2,add_zero,mul_zero]
theorem k3 (t t':ℕ) (i:Fin (8*4 ^ t)) (i':Fin (8*4 ^ t')) :
  pair (yu S t' i':ℕ→₀ 𝕜) (yt S t i) =
   ((qn t':ℝ):𝕜)*((qn t:ℝ):𝕜) *
    (pair (v0 S t' i') (v0 S t i)+pair (v0 S t' i') (v1 S t i) -
     pair (v1 S t' i') (v0 S t i)-pair (v1 S t' i') (v1 S t i)):=by
 rw [yu,yt,qM,qt,mq,yL,
  yL]
 ring
theorem w4 {t t':ℕ} (ht:S.t₀≤ t) (ht':S.t₀≤ t')
    (i:Fin (8*4 ^ t)) (i':Fin (8*4 ^ t')) :
    ‖pair (yu S t' i':ℕ→₀ 𝕜) (yt S t i)‖≤1:=by
  have h4:=S.four_le_t₀
  have hsc :∀s:ℕ,‖((qn s:ℝ):𝕜)‖=(2:ℝ) ^ ((s:ℝ)/8):=λs=>by
    rw [norm_ofReal,abs_of_pos (v8 s),vF]
  rw [k3];simp only [v0,v1]
  rcases lt_trichotomy t' t with hlt | rfl | hgt
  · rcases Nat.lt_or_ge (t'+1) t with hlt2 | hge
    ·
      rw [q6 ht' ht (by omega),q6 ht' (by omega) (by omega),
        q6 (by omega) ht (by omega),
        q6 (by omega) (by omega) (by omega)]
      simp
    ·
      obtain rfl:t=t'+1:=by omega
      rw [q6 ht' ht (by omega),q6 ht' (by omega) (by omega),
        yN,q6 (by omega) (by omega) (by omega)]
      simp only [zero_add,zero_sub,sub_zero,norm_mul,norm_neg,hsc,norm_ofReal]
      have mX:=S.W.cross t' ht' i i'
      have tJ:∑ c,S.W.q t' i' c*S.W.p (t'+1) i c =
          ∑ c,S.W.p (t'+1) i c*S.W.q t' i' c:=
        a9 rfl λc _=>mul_comm _ _
      rw [tJ]
      calc (2:ℝ) ^ ((t':ℝ)/8)*(2:ℝ) ^ (((t'+1:ℕ):ℝ)/8) *
            |∑ c,S.W.p (t'+1) i c*S.W.q t' i' c|
          ≤(2:ℝ) ^ ((t':ℝ)/8)*(2:ℝ) ^ (((t'+1:ℕ):ℝ)/8) *
            ((4:ℝ) ^ (t'+1)) ^ (-(1/4:ℝ)):=by gcongr
        _ ≤1:=by
          rw [yo,← rpow_add (by norm_num),
            ← rpow_add (by norm_num)]
          apply rpow_le_one_of_one_le_of_nonpos (by norm_num)
          have:=(Nat.cast_nonneg t':(0:ℝ)≤ t')
          push_cast; linarith
  ·
    rw [yN,q6 ht' (by omega) (by omega),
      q6 (by omega) ht' (by omega),yN]
    simp only [add_zero,sub_zero,norm_mul,hsc];rw [← ofReal_sub,norm_ofReal]
    by_cases hii:i=i'
    · subst hii
      have hp:∑ c,S.W.p t' i c*S.W.p t' i c=1:=by
        simp_rw [← sq,S.W.p_sq]
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        push_cast; field_simp
      have hq:∑ c,S.W.q t' i c*S.W.q t' i c=1:=by
        simp_rw [← sq,S.W.q_sq]
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        push_cast; field_simp
      rw [hp,hq,sub_self,abs_zero,mul_zero]; norm_num
    · have hpp:=S.W.row_pp t' ht' i' i (Ne.symm hii)
      have hqq:=S.W.row_qq t' ht' i' i (Ne.symm hii)
      have h2:((4:ℝ) ^ (t'+1)) ^ (-(1/4:ℝ))≤((4:ℝ) ^ t') ^ (-(1/4:ℝ)):=by
        apply rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
        exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ t')
      calc (2:ℝ) ^ ((t':ℝ)/8)*(2:ℝ) ^ ((t':ℝ)/8) *
            |∑ c,S.W.p t' i' c*S.W.p t' i c-∑ c,S.W.q t' i' c*S.W.q t' i c|
          ≤(2:ℝ) ^ ((t':ℝ)/8)*(2:ℝ) ^ ((t':ℝ)/8) *
            (((4:ℝ) ^ t') ^ (-(1/4:ℝ))+((4:ℝ) ^ t') ^ (-(1/4:ℝ))):=by
            gcongr
            exact c8 (abs_sub _ _) (c5 hpp (c8 hqq h2))
        _ =2*(2:ℝ) ^ ((t':ℝ)/8+(t':ℝ)/8+-((t':ℝ)/2)):=by
            rw [yo,rpow_add (by norm_num),
              rpow_add (by norm_num)]
            ring
        _ ≤2*(2:ℝ) ^ (-1:ℝ):=by
            gcongr
            · norm_num
            · have:(4:ℝ)≤ t':=by exact_mod_cast c8 h4 ht'
              linarith
        _ =1:=by norm_num
  · rcases Nat.lt_or_ge (t+1) t' with hlt2 | hge
    ·
      rw [q6 ht' ht (by omega),q6 ht' (by omega) (by omega),
        q6 (by omega) ht (by omega),
        q6 (by omega) (by omega) (by omega)]
      simp
    ·
      obtain rfl:t' =t+1:=by omega
      rw [q6 ht' ht (by omega),yN,
        q6 (by omega) ht (by omega),
        q6 (by omega) (by omega) (by omega)]
      simp only [zero_add,sub_zero,norm_mul,hsc,norm_ofReal]
      have mX:=S.W.cross t ht i' i
      calc (2:ℝ) ^ (((t+1:ℕ):ℝ)/8)*(2:ℝ) ^ ((t:ℝ)/8) *
            |∑ c,S.W.p (t+1) i' c*S.W.q t i c|
          ≤(2:ℝ) ^ (((t+1:ℕ):ℝ)/8)*(2:ℝ) ^ ((t:ℝ)/8) *
            ((4:ℝ) ^ (t+1)) ^ (-(1/4:ℝ)):=by gcongr
        _ ≤1:=by
          rw [yo,← rpow_add (by norm_num),
            ← rpow_add (by norm_num)]
          apply rpow_le_one_of_one_le_of_nonpos (by norm_num)
          have:=(Nat.cast_nonneg t:(0:ℝ)≤ t)
          push_cast; linarith
theorem w5 {w:qN 𝕜} (hw:w∈qC 𝕜 S) (j:ℕ) :
  ‖pair w.f (Finsupp.single j 1)‖≤1:=by
 rw [pair_single_right,mul_one]
 rcases hw with ((⟨k,rfl⟩ | ⟨t,i,ht,rfl⟩) | ⟨hf,-⟩)
 ·simp only [qr,Finsupp.single_apply]
  split_ifs <;> simp
 ·exact k1 S (by have:=S.four_le_t₀; omega) i j
 ·rw [hf]; simp
theorem zw {w:qN 𝕜} (hw:w∈qC 𝕜 S) {t:ℕ}
  (ht:S.t₀≤ t) (i:Fin (8*4 ^ t)):‖pair w.f (yt S t i)‖≤1:=by
 rcases hw with ((⟨k,rfl⟩ | ⟨t',i',ht',rfl⟩) | ⟨hf,-⟩)
 ·simp only [qr,pair_single_left,one_mul]
  exact k2 S (by have:=S.four_le_t₀; omega) i k
 ·exact w4 S ht ht' i i'
 ·rw [hf]; simp
end NAPart1.CN
end
section
namespace NAPart1.CN
variable {𝕜:Type*} [RCLike 𝕜]
theorem EntryPart1.d_apply (e:EntryPart1 𝕜) (j:ℕ):e.d j=∑ k,e.coef k*(e.atom k).f j:=by
 simp [EntryPart1.d]
theorem EntryPart1.pair_d (e:EntryPart1 𝕜) (x:ℕ→₀ 𝕜) :
  pair e.d x=∑ k,e.coef k*pair (e.atom k).f x:=by
 rw [EntryPart1.d,zu];simp only [qM]
namespace RADPart1
variable (D:RADPart1 𝕜)
theorem Q_apply (n j:ℕ):D.Q n j =
  ((qp n (D.r n):ℝ):𝕜)*∑ j' ∈D.R n,D.θ n j'*(D.entry n j').d j:=by
 simp only [Q,Finsupp.smul_apply,Finsupp.coe_finsetSum,Finset.sum_apply,smul_eq_mul]
theorem f_apply (j:ℕ):D.f j=∑ n∈D.A,D.α n*(D.weight n:𝕜)*D.Q n j:=by
 simp only [f,Finsupp.smul_apply,Finsupp.coe_finsetSum,Finset.sum_apply,smul_eq_mul]
theorem pair_Q (n:ℕ) (x:ℕ→₀ 𝕜):pair (D.Q n) x =
  ((qp n (D.r n):ℝ):𝕜)*∑ j' ∈D.R n,D.θ n j'*pair (D.entry n j').d x:=by
 rw [Q,qM,zu];simp only [qM]
theorem pair_f (x:ℕ→₀ 𝕜) :
  pair D.f x=∑ n∈D.A,D.α n*(D.weight n:𝕜)*pair (D.Q n) x:=by
 rw [f,zu];simp only [qM]
theorem wn1 (n:ℕ):0≤ D.weight n:=by
 unfold weight; split_ifs; exacts [qF _,w3 _]
theorem ws1 (n:ℕ):D.weight n≤ sL (D.record n).root:=by
 unfold weight; split_ifs; exacts [le_rfl,t0 _]
theorem weight_mem (S:Setup) (n:ℕ):((D.weight n:ℝ):𝕜)∈F₀ 𝕜 S:=by
 unfold weight; split_ifs; exacts [ph₀ S _,t5₀ S _]
variable {D} {S:Setup} {T:Set (qN 𝕜)}
theorem Valid.length_block (hD:D.Valid S T) {n:ℕ} (hn:n∈D.A) :
  ((D.record n).block (D.blk n)).length=n:=by
 rw [(hD.record_valid n hn).length_block _ (hD.blk_lt n hn),hD.label_eq n hn]
theorem Valid.entry_valid (hD:D.Valid S T) {n:ℕ} (hn:n∈D.A) {j:ℕ} (hj:j < n) :
  (D.entry n j).Valid S T:=
 (hD.record_valid n hn).entry_valid' (hD.blk_lt n hn) (by rw [hD.length_block hn]; exact hj)
theorem Valid.entry_valid_of_mem (hD:D.Valid S T) {n:ℕ} (hn:n∈D.A) {j:ℕ}
  (hj:j∈D.R n):(D.entry n j).Valid S T:=
 hD.entry_valid hn (mem_range.1 (hD.R_sub n hn hj))
theorem Valid.precedes (hD:D.Valid S T) {n:ℕ} (hn:n∈D.A) {j j':ℕ} (hjj':j < j')
  (hj':j' < n):(D.entry n j).I.Precedes (D.entry n j').I:=
 (hD.record_valid n hn).precedes_of_lt (hD.blk_lt n hn) hjj' (by rw [hD.length_block hn]; exact hj')
theorem Valid.ib1 (hD:D.Valid S T) {n:ℕ} (hn:n∈D.A):qm S.t₀ n:=by
 rw [← hD.label_eq n hn]; exact vk S _
theorem Valid.isRoot (hD:D.Valid S T) {n:ℕ} (hn:n∈D.A) :
  u1 S.t₀ (D.record n).root:=
 (hD.record_valid n hn).isRoot
theorem Valid.root_lt (hD:D.Valid S T) {n:ℕ} (hn:n∈D.A):(D.record n).root < n:=by
 have:=(hD.record_valid n hn).root_lt_label (D.blk n)
 rwa [hD.label_eq n hn] at this
theorem Valid.θ_mem (hD:D.Valid S T) {n:ℕ} (hn:n∈D.A) {j:ℕ} (hj:j∈D.R n) :
  D.θ n j∈F₀ 𝕜 S:=by
 rcases hD.θ_sign n hn j hj with h | h <;> rw [h]
 ·exact one_mem _
 ·exact neg_mem (one_mem _)
theorem Valid.norm_θ (hD:D.Valid S T) {n:ℕ} (hn:n∈D.A) {j:ℕ} (hj:j∈D.R n) :
  ‖D.θ n j‖=1:=by
 rcases hD.θ_sign n hn j hj with h | h <;> simp [h]
end RADPart1
theorem GADPart1.f_apply (G:GADPart1 𝕜) (j:ℕ) :
  G.f j=((q3:ℝ):𝕜)*∑ l∈G.s,G.α l*(G.ch l).f j:=by
 simp only [GADPart1.f,Finsupp.smul_apply,Finsupp.coe_finsetSum,Finset.sum_apply,
  smul_eq_mul]
theorem GADPart1.pair_f (G:GADPart1 𝕜) (x:ℕ→₀ 𝕜) :
  pair G.f x=((q3:ℝ):𝕜)*∑ l∈G.s,G.α l*pair (G.ch l).f x:=by
 rw [GADPart1.f,qM,zu];simp only [qM]
theorem norm_le_one_of_sum_rpow_le_one {ι:Type*} {s:Finset ι} {f:ι→𝕜} {p:ℝ}
  (hp:0 < p) (h:∑ i∈s,‖f i‖ ^ p≤1) {i:ι} (hi:i∈s):‖f i‖≤1:=by
 by_contra hlt
 push Not at hlt
 have h1:1 < ‖f i‖ ^ p:=one_lt_rpow hlt hp
 have h2:‖f i‖ ^ p≤∑ i∈s,‖f i‖ ^ p:=
  single_le_sum (f:=λi=>‖f i‖ ^ p)
   (λi _=>a7 (a6 _) _) hi
 linarith
theorem RADPart1.Valid.na1 {D:RADPart1 𝕜} {S:Setup}
  {T:Set (qN 𝕜)} (hD:D.Valid S T) {n:ℕ} (hn:n∈D.A):‖D.α n‖≤1:=
 norm_le_one_of_sum_rpow_le_one (by norm_num) hD.α_norm hn
theorem GADPart1.Valid.na1 {G:GADPart1 𝕜} {S:Setup}
  {T:Set (qN 𝕜)} (hG:G.Valid S T) {l:ℕ} (hl:l∈G.s):‖G.α l‖≤1:=
 norm_le_one_of_sum_rpow_le_one zr hG.α_norm hl
variable (S:Setup)
structure qN.Basic (a:qN 𝕜):Prop where
 J_sub:a.J⊆a.I
 t₀_le:S.t₀≤ a.I.lo
 support :∀j∉a.J.coords S.t₀,a.f j=0
 mem :∀j,a.f j∈F₀ 𝕜 S
variable {S}
theorem qN.Basic.support_I {a:qN 𝕜} (h:a.Basic S) {j:ℕ} (hj:j∉a.I.coords S.t₀) :
  a.f j=0:=
 h.support j λhj'=>hj (LIPart1.lb h.J_sub hj')
theorem qN.Basic.ss1 {a:qN 𝕜} (h:a.Basic S) :
  a.f.support⊆a.J.coords S.t₀:=by
 intro j hj
 by_contra h'
 exact Finsupp.mem_support_iff.1 hj (h.support j h')
theorem qN.Basic.support_subset_I {a:qN 𝕜} (h:a.Basic S) :
  a.f.support⊆a.I.coords S.t₀:=
 h.ss1.trans (LIPart1.lb h.J_sub)
variable (S)
theorem vS {a:qN 𝕜} (ha:a∈qC 𝕜 S):a.Basic S:=by
 rcases ha with ((⟨j,rfl⟩ | ⟨t,i,ht,rfl⟩) | ⟨hf,hJ,hI⟩)
 ·refine ⟨LIPart1.subset_refl _,t₀_le_lev S.t₀ j,λj' hj'=>?_,λj'=>?_⟩
  ·have hne:j≠j':=by
    rintro rfl; exact hj' (LIPart1.l9 S.t₀ j)
   simp [qr,hne]
  ·simp only [qr,Finsupp.single_apply]
   split_ifs
   exacts [one_mem _,zero_mem _]
 ·refine ⟨LIPart1.subset_refl _,ht,λj' hj'=>?_,kK₀ S t i⟩
  by_contra h
  exact hj' (vG S ht i (Finsupp.mem_support_iff.2 h))
 ·refine ⟨hJ,hI,λj _=>by rw [hf]; rfl,λj=>by rw [hf]; exact zero_mem _⟩
theorem uB {T:Set (qN 𝕜)} (hT :∀b∈T,b.Basic S) {a:qN 𝕜}
  (ha:a∈qW S T):a.Basic S:=by
 obtain ⟨D,hD,hf,hI⟩:=ha
 refine ⟨hI.J_sub,hI.t₀_le,λj hj=>?_,λj=>?_⟩
 ·rw [hf,D.f_apply]
  refine sum_eq_zero λn hn=>?_
  rw [D.Q_apply,sum_eq_zero (λj' hj'=>?_),mul_zero,mul_zero];rw [EntryPart1.d_apply,sum_eq_zero (λk _=>?_),mul_zero]
  by_cases hk:(D.entry n j').coef k=0
  ·rw [hk,zero_mul]
  ·have hv:=hD.entry_valid_of_mem hn hj'
   rw [(hT _ (hv.atom_mem k hk)).support j λhj''=>
    hj (LIPart1.lb (hI.footprint_sub n hn j' hj' k hk) hj''),mul_zero]
 ·rw [hf,D.f_apply]
  refine sum_mem λn hn=>mul_mem (mul_mem (hD.α_mem n hn) (D.weight_mem S n)) ?_
  rw [D.Q_apply]
  refine mul_mem (p2₀ S _ _) (sum_mem λj' hj'=>mul_mem (hD.θ_mem hn hj') ?_)
  exact (hD.entry_valid_of_mem hn hj').d_mem (λb hb=>(hT b hb).mem) j
theorem uX {T:Set (qN 𝕜)} (hT :∀b∈T,b.Basic S) {a:qN 𝕜}
  (ha:a∈y7 S T):a.Basic S:=by
 obtain ⟨G,hG,hf,hI⟩:=ha
 refine ⟨hI.J_sub,hI.t₀_le,λj hj=>?_,λj=>?_⟩
 ·rw [hf,G.f_apply,sum_eq_zero (λl hl=>?_),mul_zero]
  rw [(hT _ (hG.ch_mem l hl)).support j λhj'=>
   hj (LIPart1.lb (hI.footprint_sub l hl) hj'),mul_zero]
 ·rw [hf,G.f_apply]
  exact mul_mem (p3₀ S)
   (sum_mem λl hl=>mul_mem (hG.α_mem l hl) ((hT _ (hG.ch_mem l hl)).mem j))
theorem q2 :∀a∈V 𝕜 S,a.Basic S:=
 zQ (λ_ ha=>vS S ha)
  (λ_ _ hT _ ha=>uB S hT ha) (λ_ _ hT _ ha=>uX S hT ha)
theorem mem_F₀_of_mem_V {a:qN 𝕜} (ha:a∈V 𝕜 S) (j:ℕ):a.f j∈F₀ 𝕜 S:=
 (q2 S a ha).mem j
variable {S}
theorem EntryPart1.Valid.pair_d_eq_zero {T:Set (qN 𝕜)} (hT :∀b∈T,b.Basic S) {e:EntryPart1 𝕜}
  (he:e.Valid S T) {x:ℕ→₀ 𝕜} {K:LIPart1} (hx:x.support⊆K.coords S.t₀)
  (hK:¬ e.I.Meets K):pair e.d x=0:=by
 apply qh
 refine disjoint_of_subset_left ?_
  (disjoint_of_subset_right hx (LIPart1.l8 hK))
 intro j hj
 by_contra h
 exact Finsupp.mem_support_iff.1 hj (he.d_apply_eq_zero (λb hb _ hj=>(hT b hb).support_I hj) h)
theorem EntryPart1.Valid.norm_pair_d_le_one {T:Set (qN 𝕜)} {e:EntryPart1 𝕜} (he:e.Valid S T)
    {x:ℕ→₀ 𝕜} (hT :∀b∈T,‖pair b.f x‖≤1):‖pair e.d x‖≤1:=by
  rw [EntryPart1.pair_d,Fin.sum_univ_two]
  have hk :∀k,‖e.coef k*pair (e.atom k).f x‖≤‖e.coef k‖:=λk=>by
    by_cases hk:e.coef k=0
    · simp [hk]
    · rw [norm_mul]
      exact mul_le_of_le_one_right (a6 _) (hT _ (he.atom_mem k hk))
  calc _≤‖e.coef 0*pair (e.atom 0).f x‖+‖e.coef 1*pair (e.atom 1).f x‖:=c6 _ _
    _ ≤‖e.coef 0‖+‖e.coef 1‖:=c5 (hk 0) (hk 1)
    _ ≤1:=he.coef_norm
theorem uY {T:Set (qN 𝕜)} (hTB :∀b∈T,b.Basic S) {x:ℕ→₀ 𝕜}
    (hT :∀b∈T,‖pair b.f x‖≤1) {K:LIPart1} (hK:K.hi≤ K.lo+1)
    (hx:x.support⊆K.coords S.t₀) {D:RADPart1 𝕜} (hD:D.Valid S T) :
    ‖pair D.f x‖≤4/10 ^ 9:=by
  classical
  have j2 :∀n∈D.A,‖pair (D.Q n) x‖≤2*(DN n)⁻¹:=by
    intro n hn
    have pB:=(hD.ib1 hn).isLabel
    rw [D.pair_Q,norm_mul,norm_ofReal,abs_of_nonneg (qj _ _)]
    have wP:‖∑ j' ∈D.R n,D.θ n j'*pair (D.entry n j').d x‖≤2:=by
      have zi :∀j' ∈D.R n,‖D.θ n j'*pair (D.entry n j').d x‖≤
          if (D.entry n j').I.Meets K then 1 else 0:=by
        intro j' hj'
        have hv:=hD.entry_valid_of_mem hn hj'
        split_ifs with hm
        · rw [norm_mul,hD.norm_θ hn hj',one_mul]; exact hv.norm_pair_d_le_one hT
        · rw [hv.pair_d_eq_zero hTB hx hm,mul_zero,norm_zero]
      have zG:=LIPart1.l2 (s:=D.R n) (I:=λj=>(D.entry n j).I)
        (λj _ j' hj' hjj'=>hD.precedes hn hjj' (mem_range.1 (hD.R_sub n hn hj'))) K
      calc _≤∑ j' ∈D.R n,‖D.θ n j'*pair (D.entry n j').d x‖:=c4 _ _
        _ ≤∑ j' ∈D.R n,if (D.entry n j').I.Meets K then (1:ℝ) else 0:=
          a0 zi
        _ =((D.R n).filter λj=>(D.entry n j).I.Meets K).card:=by
          rw [natCast_card_filter]
        _ ≤2:=by
          have:((D.R n).filter λj=>(D.entry n j).I.Meets K).card≤2:=by omega
          exact_mod_cast this
    calc qp n (D.r n)*‖∑ j' ∈D.R n,D.θ n j'*pair (D.entry n j').d x‖
        ≤(DN n)⁻¹*2:=c3 (qO (hD.r_pos n hn) pB.pN_nonneg) wP
          (a6 _) (inv_nonneg.2 (qz n).le)
      _ =2*(DN n)⁻¹:=mul_comm _ _
  rw [D.pair_f]
  have jY :∀n∈D.A,IsLabel S.t₀ n:=λn hn=>(hD.ib1 hn).isLabel
  have p0 :∀n∈D.A,IsLabel S.t₀ (D.record n).root ∧ (D.record n).root < n:=
    λn hn=>⟨(hD.isRoot hn).isLabel,hD.root_lt hn⟩
  calc _≤∑ n∈D.A,‖D.α n*(D.weight n:𝕜)*pair (D.Q n) x‖:=c4 _ _
    _ ≤∑ n∈D.A,2*(sL (D.record n).root/DN n):=by
      refine a0 λn hn=>?_
      rw [norm_mul,norm_mul,norm_ofReal,abs_of_nonneg (D.wn1 n)]
      calc ‖D.α n‖*D.weight n*‖pair (D.Q n) x‖
          ≤1*sL (D.record n).root*(2*(DN n)⁻¹):=
            c3 (c3 (hD.na1 hn) (D.ws1 n) (D.wn1 n)
              g2) (j2 n hn) (a6 _) (by rw [one_mul]; exact qF _)
        _ =2*(sL (D.record n).root/DN n):=by ring
    _ =2*∑ n∈D.A,sL (D.record n).root/DN n:=by rw [mul_sum]
    _ ≤2*(2/10 ^ 9):=by
      gcongr; exact yG D.A (λn=>(D.record n).root) jY p0
    _ =4/10 ^ 9:=by norm_num
theorem ms {T:Set (qN 𝕜)} (hTB :∀b∈T,b.Basic S) {x:ℕ→₀ 𝕜}
    (hT :∀b∈T,‖pair b.f x‖≤1) {K:LIPart1} (hK:K.hi≤ K.lo+1)
    (hx:x.support⊆K.coords S.t₀) {G:GADPart1 𝕜} (hG:G.Valid S T) :
    ‖pair G.f x‖≤1/5:=by
  classical
  have zi :∀l∈G.s,‖G.α l*pair (G.ch l).f x‖≤ if (G.ch l).J.Meets K then 1 else 0:=by
    intro l hl
    split_ifs with hm
    · rw [norm_mul]
      calc ‖G.α l‖*‖pair (G.ch l).f x‖≤1*1:=
            c3 (hG.na1 hl) (hT _ (hG.ch_mem l hl)) (a6 _) g2
        _ =1:=one_mul 1
    · have:pair (G.ch l).f x=0:=by
        apply qh
        exact disjoint_of_subset_left (hTB _ (hG.ch_mem l hl)).ss1
          (disjoint_of_subset_right hx (LIPart1.l8 hm))
      rw [this,mul_zero,norm_zero]
  have zG:=LIPart1.l2 (s:=G.s) (I:=λl=>(G.ch l).J)
    (λl hl l' hl' hll'=>hG.successive l hl l' hl' hll') K
  have wP:‖∑ l∈G.s,G.α l*pair (G.ch l).f x‖≤2:=by
    calc _≤∑ l∈G.s,‖G.α l*pair (G.ch l).f x‖:=c4 _ _
      _ ≤∑ l∈G.s,if (G.ch l).J.Meets K then (1:ℝ) else 0:=a0 zi
      _ =(G.s.filter λl=>(G.ch l).J.Meets K).card:=by rw [natCast_card_filter]
      _ ≤2:=by
        have:(G.s.filter λl=>(G.ch l).J.Meets K).card≤2:=by omega
        exact_mod_cast this
  rw [G.pair_f,norm_mul,norm_ofReal,abs_of_pos q9]
  calc q3*‖∑ l∈G.s,G.α l*pair (G.ch l).f x‖≤ q3*2:=
        a1 wP q9.le
    _ =1/5:=by norm_num [q3]
variable (S)
theorem norm_pair_le_one {x:ℕ→₀ 𝕜} {K:LIPart1} (hK:K.hi≤ K.lo+1)
  (hx:x.support⊆K.coords S.t₀) (h0 :∀a∈qC 𝕜 S,‖pair a.f x‖≤1) :
  ∀a∈V 𝕜 S,‖pair a.f x‖≤1:=by
 apply zQ h0
 ·rintro T hTV hT a ⟨D,hD,hf,-⟩
  rw [hf]
  exact (uY (λb hb=>q2 S b (hTV hb)) hT hK hx hD).trans
   (by norm_num)
 ·rintro T hTV hT a ⟨G,hG,hf,-⟩
  rw [hf]
  exact (ms (λb hb=>q2 S b (hTV hb)) hT hK hx hG).trans
   (by norm_num)
theorem zR {a:qN 𝕜} (ha:a∈V 𝕜 S) (j:ℕ):‖a.f j‖≤1:=by
 have:=norm_pair_le_one S (x:=Finsupp.single j 1) (K:=.single (lev S.t₀ j)) le_self_add
  (λj' hj'=>by
   rw [mem_singleton.1 (Finsupp.support_single_subset hj')]
   exact LIPart1.l9 S.t₀ j)
  (λb hb=>w5 S hb j) a ha
 rwa [pair_single_right,mul_one] at this
theorem va {a:qN 𝕜} (ha:a∈V 𝕜 S) {t:ℕ} (ht:S.t₀≤ t)
  (i:Fin (8*4 ^ t)):‖pair a.f (yt S t i)‖≤1:=
 norm_pair_le_one S (K:=.pairOf t) le_rfl (vH S ht i)
  (λ_ hb=>zw S hb ht i) a ha
theorem vT {a:qN 𝕜} (ha:a∈V 𝕜 S) (x:ℕ→₀ 𝕜) :
  ‖pair a.f x‖≤∑ j∈x.support,‖x j‖:=
 (mN a.f x).trans (a0 λj _=>
  mul_le_of_le_one_left (a6 _) (zR S ha j))
end NAPart1.CN
end
section
open Filter Topology
open scoped ENNReal
namespace NAPart1.CN
variable (𝕜:Type*) [RCLike 𝕜] (S:Setup)
abbrev ti:=lp (λ_:↥(V 𝕜 S)=>𝕜) ∞
def ιℓ:(ℕ→₀ 𝕜)→ₗ[𝕜] ti 𝕜 S where
 toFun x:=⟨λv=>pair v.1.f x,memℓp_infty_iff.2 ⟨∑ j∈x.support,‖x j‖,by
  rintro _ ⟨v,rfl⟩; exact vT S v.2 x⟩⟩
 map_add' x y:=lp.ext (funext λv=>yL _ _ _)
 map_smul' c x:=lp.ext (funext λv=>qt _ _ _)
def y6:Submodule 𝕜 (ti 𝕜 S):=(LinearMap.range (ιℓ 𝕜 S)).topologicalClosure
def SP:Type _:=↥(y6 𝕜 S)
instance:NormedAddCommGroup (SP 𝕜 S):=
 inferInstanceAs (NormedAddCommGroup ↥(y6 𝕜 S))
instance:NormedSpace 𝕜 (SP 𝕜 S):=inferInstanceAs (NormedSpace 𝕜 ↥(y6 𝕜 S))
instance:CompleteSpace (SP 𝕜 S):=
 inferInstanceAs (CompleteSpace ↥(LinearMap.range (ιℓ 𝕜 S)).topologicalClosure)
def SP.val:SP 𝕜 S→L[𝕜] ti 𝕜 S:=(y6 𝕜 S).subtypeL
def ι:(ℕ→₀ 𝕜)→ₗ[𝕜] SP 𝕜 S:=
 (ιℓ 𝕜 S).codRestrict (y6 𝕜 S) λx=>
  Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x)
def q0 (a:↥(V 𝕜 S)):c9 𝕜 (SP 𝕜 S):=
 (lp.evalCLM 𝕜 (λ_:↥(V 𝕜 S)=>𝕜) ∞ a).comp (SP.val 𝕜 S)
def qc (j:ℕ):c9 𝕜 (SP 𝕜 S):=
 q0 𝕜 S ⟨qr 𝕜 S j,qi j⟩
def q8:(ℕ→₀ 𝕜)→ₗ[𝕜] c9 𝕜 (SP 𝕜 S):=
 Finsupp.linearCombination 𝕜 (qc 𝕜 S)
variable {𝕜 S}
@[simp] theorem val_ι (x:ℕ →₀ 𝕜):SP.val 𝕜 S (ι 𝕜 S x) = ιℓ 𝕜 S x:=rfl
theorem b2 (y:SP 𝕜 S):‖SP.val 𝕜 S y‖=‖y‖:=rfl
theorem val_injective:Function.Injective (SP.val 𝕜 S):=Subtype.val_injective
theorem uC (y:SP 𝕜 S) :
  SP.val 𝕜 S y∈closure (Set.range (ιℓ 𝕜 S)):=(show ↥(y6 𝕜 S) from y).2
theorem ιℓ_apply (x:ℕ→₀ 𝕜) (v:↥(V 𝕜 S)):(ιℓ 𝕜 S x:ti 𝕜 S) v=pair v.1.f x:=rfl
@[simp] theorem atomEval_ι (a:↥(V 𝕜 S)) (x:ℕ →₀ 𝕜) :
  q0 𝕜 S a (ι 𝕜 S x)=pair a.1.f x:=rfl
@[simp] theorem coordFun_ι (j:ℕ) (x:ℕ →₀ 𝕜):qc 𝕜 S j (ι 𝕜 S x) = x j:=by
 simp [qc,qr]
theorem kj (y:SP 𝕜 S):‖y‖=⨆ a,‖q0 𝕜 S a y‖:=
 lp.norm_eq_ciSup (SP.val 𝕜 S y)
theorem qV (a:↥(V 𝕜 S)) (y:SP 𝕜 S):‖q0 𝕜 S a y‖≤‖y‖:=
 lp.norm_apply_le_norm ENNReal.top_ne_zero (SP.val 𝕜 S y) a
theorem vm {y:SP 𝕜 S} {C:ℝ} (hC:0≤ C)
  (h :∀a,‖q0 𝕜 S a y‖≤ C):‖y‖≤ C:=
 lp.norm_le_of_forall_le hC h
theorem yh (a:↥(V 𝕜 S)):‖q0 𝕜 S a‖≤1:=
 ContinuousLinearMap.opNorm_le_bound _ g2 λy=>by
  rw [one_mul]; exact qV a y
theorem norm_ι (x:ℕ→₀ 𝕜):‖ι 𝕜 S x‖=⨆ v:↥(V 𝕜 S),‖pair v.1.f x‖:=
 kj _
theorem qDι {a:qN 𝕜} (ha:a∈V 𝕜 S) (x:ℕ→₀ 𝕜) :
  ‖pair a.f x‖≤‖ι 𝕜 S x‖:=
 qV ⟨a,ha⟩ (ι 𝕜 S x)
theorem norm_ι_le {x:ℕ→₀ 𝕜} {C:ℝ} (hC:0≤ C) (h :∀a∈V 𝕜 S,‖pair a.f x‖≤ C) :
  ‖ι 𝕜 S x‖≤ C:=
 vm hC λa=>h a.1 a.2
theorem norm_ι_le_sum (x:ℕ→₀ 𝕜):‖ι 𝕜 S x‖≤∑ j∈x.support,‖x j‖:=
 norm_ι_le (c0 λ_ _=>a6 _) λ_ ha=>vT S ha x
theorem j4ι (x:ℕ→₀ 𝕜) (j:ℕ):‖x j‖≤‖ι 𝕜 S x‖:=by
 have:=qDι (S:=S) (qi j) x
 simpa [qr] using this
theorem norm_ι_single (j:ℕ):‖ι 𝕜 S (Finsupp.single j 1)‖=1:=by
 refine le_antisymm (norm_ι_le g2 λa ha=>?_) ?_
 ·rw [pair_single_right,mul_one]; exact zR S ha j
 ·simpa using j4ι (S:=S) (Finsupp.single j (1:𝕜)) j
theorem norm_ι_walshVec_le_one {t:ℕ} (ht:S.t₀≤ t) (i:Fin (8*4 ^ t)) :
  ‖ι 𝕜 S (yt S t i)‖≤1:=
 norm_ι_le g2 λ_ ha=>va S ha ht i
theorem ι_injective:Function.Injective (ι 𝕜 S):=by
 intro x y h
 ext j
 have:=congrArg (qc 𝕜 S j) h
 simpa using this
theorem mP:Isometry (SP.val 𝕜 S):=
 Isometry.of_dist_eq λy y'=>by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]; rfl
theorem zSι:DenseRange (ι 𝕜 S):=by
 intro y
 rw [mP.isEmbedding.isInducing.closure_eq_preimage_closure_image,Set.mem_preimage,
  ← Set.range_comp]
 exact uC y
theorem jpιℓ :
  TopologicalSpace.IsSeparable (LinearMap.range (ιℓ 𝕜 S):Set (ti 𝕜 S)):=by
 have hC:TopologicalSpace.IsSeparable
   (Submodule.span 𝕜 (Set.range λj=>ιℓ 𝕜 S (Finsupp.single j 1)):Set (ti 𝕜 S)):=
  (Set.countable_range _).isSeparable.span
 refine hC.mono ?_
 rintro _ ⟨x,rfl⟩
 induction x using Finsupp.induction_linear with
 | zero=>rw [map_zero]; exact zero_mem _
 | add x y hx hy=>rw [map_add]; exact add_mem hx hy
 | single j a=>
  rw [← Finsupp.smul_single_one,map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
instance:TopologicalSpace.SeparableSpace (SP 𝕜 S):=by
 have h:TopologicalSpace.IsSeparable (y6 𝕜 S:Set (ti 𝕜 S)):=by
  rw [y6,Submodule.topologicalClosure_coe]
  exact jpιℓ.closure
 exact h.separableSpace
theorem jqι_single :
  LinearIndependent 𝕜 λj:ℕ=>ι 𝕜 S (Finsupp.single j 1):=
 (Finsupp.linearIndependent_single_one 𝕜 ℕ).map' (ι 𝕜 S) (LinearMap.ker_eq_bot.2 ι_injective)
theorem not_finiteDimensional:¬ FiniteDimensional 𝕜 (SP 𝕜 S):=λ_=>
 Module.Finite.not_linearIndependent_of_infinite (R:=𝕜) _
  (jqι_single (S:=S))
@[simp] theorem toDual_ι (f x:ℕ →₀ 𝕜):q8 𝕜 S f (ι 𝕜 S x) = pair f x:=by
 rw [q8,Finsupp.linearCombination_apply,Finsupp.sum,yY f x
  subset_rfl]
 simp
theorem bGι {g₁ g₂:c9 𝕜 (SP 𝕜 S)} (h :∀x,g₁ (ι 𝕜 S x)=g₂ (ι 𝕜 S x)) :
  g₁=g₂:=
 ContinuousLinearMap.ext (congrFun (zSι.equalizer g₁.continuous g₂.continuous
  (funext h)))
theorem qZ {a:qN 𝕜} (ha:a∈V 𝕜 S) :
  q8 𝕜 S a.f=q0 𝕜 S ⟨a,ha⟩:=
 bGι λx=>by simp
theorem qP {a:qN 𝕜} (ha:a∈V 𝕜 S):‖q8 𝕜 S a.f‖≤1:=by
 rw [qZ ha]; exact yh _
theorem zx (j:ℕ):qc 𝕜 S j=q8 𝕜 S (Finsupp.single j 1):=
 bGι λx=>by simp
variable (𝕜 S) in
theorem p5:(V 𝕜 S).Countable:=by
 refine Set.MapsTo.countable_of_injOn
  (Set.mapsTo_univ (λa:qN 𝕜=>(jm₀ S a.f,a.I,a.J)) _) ?_ Set.countable_univ
 intro a ha b hb hab
 simp only [Prod.mk.injEq] at hab
 obtain ⟨hf,hI,hJ⟩:=hab
 have hf':a.f=b.f:=by
  rw [← arrayOfF₀_arrayToF₀ S (mem_F₀_of_mem_V S ha),hf,
   arrayOfF₀_arrayToF₀ S (mem_F₀_of_mem_V S hb)]
 cases a
 cases b
 simp only at hf' hI hJ
 subst hf' hI hJ
 rfl
instance:Countable ↥(V 𝕜 S):=(p5 𝕜 S).to_subtype
instance:Nonempty ↥(V 𝕜 S):=⟨⟨qr 𝕜 S 0,qi 0⟩⟩
theorem vI (y:SP 𝕜 S) {ε:ℝ} (hε:0 < ε) :
  ∃a:↥(V 𝕜 S),‖y‖-ε < ‖q0 𝕜 S a y‖:=
 exists_lt_of_lt_ciSup (by rw [← kj]; linarith)
example:CompleteSpace (SP 𝕜 S):=inferInstance
universe u in
example (𝕜:Type u) [RCLike 𝕜] (S:Setup):Type u:=SP 𝕜 S
end NAPart1.CN
end
section
namespace NAPart1.CN
variable (𝕜:Type*) [RCLike 𝕜]
structure q7 where
 record:RCPart1 𝕜
 blk:ℕ
 r:ℕ
 R:Finset ℕ
 θ:ℕ→𝕜
structure qo where
 strong:Bool
 A:Finset ℕ
 record:ℕ→RCPart1 𝕜
 blk:ℕ→ℕ
variable {𝕜} (S:Setup)
structure q7.Valid (B:q7 𝕜) (n:ℕ):Prop where
 record_valid:B.record.Valid S (V 𝕜 S)
 blk_lt:B.blk < B.record.root
 label_eq:B.record.label S B.blk=n
 r_pos:1≤ B.r
 r_le:B.r≤ n
 R_sub:B.R⊆range n
 card_R:B.R.card≤ B.r
 θ_sign :∀j∈B.R,B.θ j=1 ∨ B.θ j=-1
def q7.eval (B:q7 𝕜) (n:ℕ) (y:SP 𝕜 S):ℝ:=
 qp n B.r*‖∑ j∈B.R,B.θ j*q8 𝕜 S (B.record.entry B.blk j).d y‖
structure qo.Valid (F:qo 𝕜):Prop where
 record_valid :∀n∈F.A,(F.record n).Valid S (V 𝕜 S)
 blk_lt :∀n∈F.A,F.blk n < (F.record n).root
 label_eq :∀n∈F.A,(F.record n).label S (F.blk n)=n
 strong_rule:F.strong=true→∀n∈F.A,∀n' ∈F.A,
  (F.record n).root=(F.record n').root→F.record n=F.record n'
def qo.weight (F:qo 𝕜) (n:ℕ):ℝ:=
 if F.strong then sL (F.record n).root else tL (F.record n).root
def qo.blockSup (F:qo 𝕜) (n:ℕ) (y:SP 𝕜 S):ℝ:=
 ⨆ B:{B:q7 𝕜 // B.Valid S n ∧ B.record=F.record n ∧ B.blk=F.blk n},
  F.weight n*B.1.eval S n y
def zT (n:ℕ) (y:SP 𝕜 S):ℝ:=
 ⨆ B:{B:q7 𝕜 // B.Valid S n},tL B.1.record.root*B.1.eval S n y
def q4 (ρ:RCPart1 𝕜) (k:ℕ) (y:SP 𝕜 S):ℝ:=
 ⨆ B:{B:q7 𝕜 // B.Valid S (ρ.label S k) ∧ B.record=ρ ∧ B.blk=k},
  sL ρ.root*B.1.eval S (ρ.label S k) y
def wB (K:ℕ) (y:SP 𝕜 S):ℝ:=
 ⨆ ρ:{ρ:RCPart1 𝕜 // ρ.Valid S (V 𝕜 S) ∧ ρ.root=K},
  (∑ k∈range K,q4 S ρ.1 k y ^ 4) ^ (1/4:ℝ)
def qG (m P:ℕ) (x:Fin m→SP 𝕜 S):Prop:=
 ∀F:qo 𝕜,F.Valid S→∃β e:Fin m→ℕ→ℝ,
  (∀i n,0≤β i n ∧ 0≤ e i n) ∧
  (∀i,∀n∈F.A,P < qy n→F.blockSup S n (x i)=β i n+e i n) ∧
  (∀i,∑ n∈F.A.filter (λn=>P < qy n),β i n ^ 4≤(DN m ^ (-(1/2:ℝ))) ^ 4) ∧
  (∀i,∑ n∈F.A.filter (λn=>P < qy n),e i n ^ 4≤1) ∧
  (∀i i',i≠i' →∀n,e i n=0 ∨ e i' n=0)
def qX (v:ℕ→↥(V 𝕜 S)):Prop:=
 Filter.Tendsto (λi=>(v i).1.I.lo) Filter.atTop Filter.atTop
def yj:Submodule 𝕜 (c9 𝕜 (SP 𝕜 S)):=
 (Submodule.span 𝕜 (Set.range (q0 𝕜 S))).topologicalClosure
def pk {k:ℕ} (x:Fin k→ℕ→₀ 𝕜):Prop:=
 ∃K:Fin k→LIPart1,(∀i,(x i).support⊆(K i).coords S.t₀) ∧
  ∀i i',i < i' →(K i).Precedes (K i')
end NAPart1.CN
end
section
open Filter Topology
namespace NAPart1.CN
variable {𝕜:Type*} [RCLike 𝕜] (S:Setup)
theorem pK₀:Dense (F₀ 𝕜 S:Set 𝕜):=by
  rw [Metric.dense_iff]
  intro z r hr
  obtain ⟨q₁,h₁,h₁'⟩:=exists_rat_btwn (show RCLike.re z-r/4 < RCLike.re z+r/4 by
    linarith)
  obtain ⟨q₂,h₂,h₂'⟩:=exists_rat_btwn (show RCLike.im z-r/4 < RCLike.im z+r/4 by
    linarith)
  refine ⟨(q₁:𝕜)+(q₂:𝕜)*RCLike.I,?_,add_mem (vD₀ S q₁)
    (mul_mem (vD₀ S q₂) (ux₀ S))⟩
  rw [Metric.mem_ball,dist_comm,dist_eq_norm]
  have hz:z-((q₁:𝕜)+(q₂:𝕜)*RCLike.I) =
      ((RCLike.re z-q₁:ℝ):𝕜)+((RCLike.im z-q₂:ℝ):𝕜)*RCLike.I:=by
    conv_lhs=>rw [← re_add_im z]
    push_cast; ring
  have hI:‖(RCLike.I:𝕜)‖≤1:=by rw [norm_I]; split_ifs <;> norm_num
  rw [hz]
  calc ‖((RCLike.re z-q₁:ℝ):𝕜)+((RCLike.im z-q₂:ℝ):𝕜)*RCLike.I‖
      ≤ |RCLike.re z-q₁|+ |RCLike.im z-q₂| *1:=by
        refine (c6 _ _).trans (c5 (le_of_eq (norm_ofReal _)) ?_)
        rw [norm_mul,norm_ofReal]
        exact a1 hI (abs_nonneg _)
    _ < r:=by
        rw [mul_one]
        have e1:|RCLike.re z-q₁| < r/4:=abs_sub_lt_iff.2 ⟨by linarith,by linarith⟩
        have e2:|RCLike.im z-q₂| < r/4:=abs_sub_lt_iff.2 ⟨by linarith,by linarith⟩
        linarith
theorem zy {p p':ℝ} (hp:1 < p) (hp':0 < p') (hpp:(p-1)*p' =p)
  {s:Finset ℕ} {a:ℕ→𝕜} {B:ℝ}
  (hB :∀β:ℕ→𝕜,(∀l,β l∈F₀ 𝕜 S)→∑ l∈s,‖β l‖ ^ p' ≤1→
   ‖∑ l∈s,β l*a l‖≤ B) :
  (∑ l∈s,‖a l‖ ^ p) ^ (1/p)≤ B:=by
 have hp0:0 < p:=by linarith
 have hB0:0≤ B:=c8 (a6 _) (hB 0 (λ_=>zero_mem _) (by
  simp [zero_rpow hp'.ne']))
 set N:=(∑ l∈s,‖a l‖ ^ p) ^ (1/p) with hNdef
 by_contra hNB
 push Not at hNB
 have hN:0 < N:=lt_of_le_of_lt hB0 hNB
 have pf:0≤∑ l∈s,‖a l‖ ^ p:=
  c0 λl _=>a7 (a6 _) _
 have hNq:N ^ p=∑ l∈s,‖a l‖ ^ p:=by
  rw [hNdef,one_div,rpow_inv_rpow pf hp0.ne']
 let r:ℕ→ℝ:=λl=>(‖a l‖/N) ^ (p-1)
 let γ:ℕ→𝕜:=λl=> if a l=0 then 0 else ((r l/‖a l‖:ℝ):𝕜)*(starRingEnd 𝕜) (a l)
 have hγa :∀l,γ l*a l=((‖a l‖ ^ p/N ^ (p-1):ℝ):𝕜):=by
  intro l
  by_cases hl:a l=0
  ·simp [γ,hl,zero_rpow hp0.ne']
  ·have jG:0 < ‖a l‖:=norm_pos_iff.2 hl
   simp only [γ,hl,ite_false];rw [mul_assoc,RCLike.conj_mul,← ofReal_pow,← ofReal_mul];congr 1;simp only [r]
   rw [div_rpow (norm_nonneg _) hN.le,show p=(p-1)+1 by ring,
    rpow_add jG,rpow_one,add_sub_cancel_right]
   field_simp
 have hγn :∀l,‖γ l‖ ^ p' =‖a l‖ ^ p/N ^ p:=by
  intro l
  by_cases hl:a l=0
  ·simp [γ,hl,zero_rpow hp0.ne',zero_rpow hp'.ne']
  ·have jG:0 < ‖a l‖:=norm_pos_iff.2 hl
   simp only [γ,hl,ite_false,norm_mul,norm_ofReal,norm_conj]
   have hr0:0≤ r l:=a7 (div_nonneg (a6 _) hN.le) _
   rw [abs_of_nonneg (div_nonneg hr0 jG.le),div_mul_cancel₀ _ jG.ne'];simp only [r]
   rw [← rpow_mul (div_nonneg (norm_nonneg _) hN.le),hpp,
    div_rpow (a6 _) hN.le]
 have wPγa:∑ l∈s,γ l*a l=(N:𝕜):=by
  simp only [hγa];rw [← ofReal_sum,← sum_div,← hNq];congr 1;rw [rpow_sub hN,rpow_one];field_simp
 have wPγn:∑ l∈s,‖γ l‖ ^ p' =1:=by
  simp only [hγn];rw [← sum_div,← hNq,div_self (rpow_pos_of_pos hN _).ne']
 set c:ℝ:=(B/N+1)/2 with hc
 have hBN:B/N < 1:=(div_lt_one hN).2 hNB
 have hc0:0≤ c:=by have:=div_nonneg hB0 hN.le; rw [hc]; linarith
 have hc1:c < 1:=by rw [hc]; linarith
 have hcN:B < c*N:=by
  rw [hc]
  have:B/N*N=B:=div_mul_cancel₀ _ hN.ne'
  nlinarith
 have tK:Continuous λβ:ℕ→𝕜=>∑ l∈s,‖β l‖ ^ p':=
  continuous_finsetSum _ λl _=>
   (continuous_apply l:Continuous λβ:ℕ→𝕜=>β l).norm.rpow_const
    λ_=>Or.inr hp'.le
 have tM:Continuous λβ:ℕ→𝕜=>‖∑ l∈s,β l*a l‖:=
  (continuous_finsetSum _ λl _=>
   (continuous_apply l:Continuous λβ:ℕ→𝕜=>β l).mul continuous_const).norm
 have hU:IsOpen {β:ℕ→𝕜 | ∑ l∈s,‖β l‖ ^ p' < 1 ∧ B < ‖∑ l∈s,β l*a l‖}:=
  (isOpen_lt tK continuous_const).inter (isOpen_lt continuous_const tM)
 have uv:(λl=>(c:𝕜)*γ l)∈
   {β:ℕ→𝕜 | ∑ l∈s,‖β l‖ ^ p' < 1 ∧ B < ‖∑ l∈s,β l*a l‖}:=by
  constructor
  ·simp only [norm_mul,norm_ofReal,abs_of_nonneg hc0]
   simp_rw [mul_rpow hc0 (norm_nonneg _)]
   rw [← mul_sum,wPγn,mul_one]
   exact rpow_lt_one hc0 hc1 hp'
  ·simp_rw [mul_assoc]
   rw [← mul_sum,wPγa,← ofReal_mul,norm_ofReal,
    g1 (a8 hc0 hN.le)]
   exact hcN
 have tN:Dense {β:ℕ→𝕜 | ∀l,β l∈F₀ 𝕜 S}:=by
  have:=dense_pi (α:=λ_:ℕ=>𝕜) Set.univ λl _=>pK₀ (𝕜:=𝕜) S
  simpa [Set.pi] using this
 obtain ⟨β,hβF,hβU⟩:=tN.exists_mem_open hU ⟨_,uv⟩
 exact absurd (hB β hβF hβU.1.le) (not_le.2 hβU.2)
theorem j5 {s:Finset ℕ} {a:ℕ→𝕜} {B:ℝ}
  (hB :∀β:ℕ→𝕜,(∀l,β l∈F₀ 𝕜 S)→∑ l∈s,‖β l‖ ^ qg≤1→
   ‖∑ l∈s,β l*a l‖≤ B) :
  (∑ l∈s,‖a l‖ ^ qb) ^ (1/qb)≤ B:=
 zy S (by norm_num [qb]) zr (by norm_num [qb,qg]) hB
theorem vn {s:Finset ℕ} (v:ℕ→↥(V 𝕜 S))
  (hv :∀l∈s,∀l' ∈s,l < l' →(v l).1.J.Precedes (v l').1.J) (β:ℕ→𝕜)
  (hβF :∀l,β l∈F₀ 𝕜 S) (hβ:∑ l∈s,‖β l‖ ^ qg≤1) (y:SP 𝕜 S) :
  ‖∑ l∈s,β l*q0 𝕜 S (v l) y‖≤ q3⁻¹*‖y‖:=by
 classical
 set s':=s.filter λl=>β l≠0
 let G:GADPart1 𝕜:=⟨s',β,λl=>(v l).1⟩
 have hs':s'⊆s:=c1 _ _
 have hG:G.Valid S (V 𝕜 S):=
 { ch_mem:=λl _=>(v l).2
   α_mem:=λl _=>hβF l
   α_ne:=λl hl=>(mem_filter.1 hl).2
   α_norm:=c8 (a3 hs' λ_ _ _=>
    a7 (a6 _) _) hβ
   successive:=λl hl l' hl' h=>hv l (hs' hl) l' (hs' hl') h}
 set hi:=S.t₀+∑ l∈s,(v l).1.J.hi
 let I:LIPart1:=⟨S.t₀,hi,Nat.le_add_right _ _⟩
 have hI:G.Admissible S I I:=
 { J_sub:=LIPart1.subset_refl _
   t₀_le:=le_rfl
   footprint_sub:=λl hl=>by
    have hb:=q2 S _ (v l).2
    refine ⟨c8 hb.t₀_le hb.J_sub.1,?_⟩
    have:=single_le_sum (f:=λl=>(v l).1.J.hi) (λ_ _=>Nat.zero_le _)
     (hs' hl)
    show (v l).1.J.hi≤ S.t₀+_
    omega
   left:=λl hl=>by
    show ‖β l‖≤ exp ((S.t₀:ℝ)-S.t₀)
    rw [sub_self,exp_zero]
    exact norm_le_one_of_sum_rpow_le_one zr hβ (hs' hl)}
 have ha:(⟨G.f,I,I⟩:qN 𝕜)∈V 𝕜 S:=y9 ⟨G,hG,rfl,hI⟩
 have h1:‖q8 𝕜 S G.f y‖≤‖y‖:=
  (ContinuousLinearMap.le_opNorm _ _).trans
   (mul_le_of_le_one_left (a6 _) (qP (a:=⟨G.f,I,I⟩) ha))
 have h2:q8 𝕜 S G.f y=((q3:ℝ):𝕜)*∑ l∈s,β l*q0 𝕜 S (v l) y:=by
  show q8 𝕜 S (((q3:ℝ):𝕜)•∑ l∈s',β l•(v l).1.f) y=_
  simp only [map_smul,map_sum,smul_apply,_root_.sum_apply,smul_eq_mul];congr 1;rw [sum_filter]
  refine a9 rfl λl _=>?_
  split_ifs with h
  ·rw [qZ (v l).2]
  ·push Not at h; rw [h,zero_mul]
 rw [h2,norm_mul,norm_ofReal,abs_of_pos q9] at h1;rw [← div_eq_inv_mul,le_div_iff₀ q9,mul_comm]
 exact h1
theorem qR {s:Finset ℕ} (v:ℕ→↥(V 𝕜 S))
  (hv :∀l∈s,∀l' ∈s,l < l' →(v l).1.J.Precedes (v l').1.J) (y:SP 𝕜 S) :
  (∑ l∈s,‖q0 𝕜 S (v l) y‖ ^ qb) ^ (1/qb)≤ q3⁻¹*‖y‖:=
 j5 S λβ hβF hβ=>vn S v hv β hβF hβ y
theorem jJ {s:Finset ℕ} (e:ℕ→EntryPart1 𝕜)
  (he :∀l∈s,(e l).Valid S (V 𝕜 S))
  (hs :∀l∈s,∀l' ∈s,l < l' →(e l).I.Precedes (e l').I) (y:SP 𝕜 S) :
  (∑ l∈s,‖q8 𝕜 S (e l).d y‖ ^ qb) ^ (1/qb)≤ q3⁻¹*‖y‖:=by
 classical
 set s':=s.filter λl=>(e l).coef 0≠0 ∨ (e l).coef 1≠0
 let x:ℕ→Fin 2→ℝ:=λl k=>‖q8 𝕜 S ((e l).atom k).f y‖
 let sel:ℕ→Fin 2:=λl=>
  if (e l).coef 1≠0 ∧ ((e l).coef 0=0 ∨ x l 0≤ x l 1) then 1 else 0
 have hd :∀l,‖q8 𝕜 S (e l).d y‖≤‖(e l).coef 0‖*x l 0+‖(e l).coef 1‖*x l 1:=by
  intro l
  rw [EntryPart1.d_eq,map_add,map_smul,map_smul,add_apply,smul_apply,smul_apply,
   smul_eq_mul,smul_eq_mul]
  exact (c6 _ _).trans (by rw [norm_mul,norm_mul])
 have p1 :∀l∈s',(e l).coef (sel l)≠0 ∧ ‖q8 𝕜 S (e l).d y‖≤ x l (sel l):=by
  intro l hl
  obtain ⟨hls,hne⟩:=mem_filter.1 hl
  have hc:=(he l hls).coef_norm
  have hx0:0≤ x l 0:=a6 _
  have hx1:0≤ x l 1:=a6 _
  have hw0:=a6 ((e l).coef 0)
  have hw1:=a6 ((e l).coef 1)
  have hdl:=hd l
  simp only [sel]
  split_ifs with h
  ·refine ⟨h.1,?_⟩
   rcases h.2 with h0 | h0
   ·rw [h0,norm_zero,zero_mul,zero_add] at hdl
    nlinarith
   ·nlinarith
  ·by_cases h1:(e l).coef 1=0
   ·have h0:(e l).coef 0≠0:=by tauto
    rw [h1,norm_zero,zero_mul,add_zero] at hdl
    exact ⟨h0,by nlinarith⟩
   ·push Not at h
    have h':=h h1
    exact ⟨h'.1,by nlinarith⟩
 let v:ℕ→↥(V 𝕜 S):=λl=>
  if hl:l∈s' then ⟨(e l).atom (sel l),(he l (mem_filter.1 hl).1).atom_mem _
   (p1 l hl).1⟩ else ⟨qr 𝕜 S 0,qi 0⟩
 have hv :∀l∈s',(v l).1=(e l).atom (sel l):=λl hl=>by simp [v,hl]
 have hJ :∀l∈s',(v l).1.J⊆(e l).I:=λl hl=>by
  rw [hv l hl]
  have hb:=q2 S _ ((he l (mem_filter.1 hl).1).atom_mem _ (p1 l hl).1)
  exact LIPart1.subset_trans hb.J_sub
   ((he l (mem_filter.1 hl).1).atom_I _ (p1 l hl).1)
 have jF :∀l∈s',∀l' ∈s',l < l' →(v l).1.J.Precedes (v l').1.J:=by
  intro l hl l' hl' hll'
  have h:=hs l (mem_filter.1 hl).1 l' (mem_filter.1 hl').1 hll'
  have h1:=(LIPart1.subset_def.1 (hJ l hl)).2
  have h2:=(LIPart1.subset_def.1 (hJ l' hl')).1
  simp only [LIPart1.Precedes] at h ⊢;omega
 have tq:=qR S v jF y
 refine c8 (c2 (c0 λ_ _=>
  a7 (a6 _) _) ?_ (by norm_num [qb])) tq
 rw [← sum_filter_add_sum_filter_not s
  (λl=>(e l).coef 0≠0 ∨ (e l).coef 1≠0)]
 have bF:∑ l∈s.filter (λl=>¬((e l).coef 0≠0 ∨ (e l).coef 1≠0)),
   ‖q8 𝕜 S (e l).d y‖ ^ qb=0:=by
  refine sum_eq_zero λl hl=>?_
  have h:=(mem_filter.1 hl).2
  push Not at h
  rw [EntryPart1.d_eq,h.1,h.2,zero_smul,zero_smul,add_zero,map_zero,zero_apply,norm_zero,
   zero_rpow qT.ne']
 rw [bF,add_zero]
 refine a0 λl hl=>?_
 have pG:q0 𝕜 S (v l) y=q8 𝕜 S ((e l).atom (sel l)).f y:=by
  rw [← hv l hl,qZ (v l).2]
 rw [pG]
 exact c2 (a6 _) (p1 l hl).2 qT.le
theorem wf {L:ℕ} (hL:IsLabel S.t₀ L) :
    (L:ℝ)*(bL L/sL L) ^ (4/3:ℝ)≤1:=by
  have hL1:(1:ℝ)≤ L:=by exact_mod_cast (c8 (by norm_num) hL.two_le:1≤ L)
  have hL0:(0:ℝ) < L:=c7 one_pos hL1
  have hD:DN L≤ L:=by
    calc DN L=(L:ℝ) ^ jH L:=rfl
      _ ≤(L:ℝ) ^ (1:ℝ):=a4 hL1 (by linarith [hL.epsN_lt])
      _ =L:=rpow_one _
  have hx0:0≤ bL L/sL L:=div_nonneg (qf L) (qF L)
  have hx:bL L/sL L≤(L:ℝ) ^ (-(3/4:ℝ)):=by
    calc bL L/sL L=(L:ℝ) ^ (-(1/2:ℝ))*DN L ^ (1/8:ℝ)/(L:ℝ) ^ (3/8:ℝ):=rfl
      _ ≤(L:ℝ) ^ (-(1/2:ℝ))*(L:ℝ) ^ (1/8:ℝ)/(L:ℝ) ^ (3/8:ℝ):=
          div_le_div_of_nonneg_right (a1
            (c2 (qz L).le hD (by norm_num)) (a7 hL0.le _))
            (a7 hL0.le _)
      _ =(L:ℝ) ^ (-(3/4:ℝ)):=by
          rw [← rpow_add hL0,← rpow_sub hL0]; norm_num
  calc (L:ℝ)*(bL L/sL L) ^ (4/3:ℝ)
      ≤(L:ℝ)*((L:ℝ) ^ (-(3/4:ℝ))) ^ (4/3:ℝ):=
        a1 (c2 hx0 hx (by norm_num)) hL0.le
    _ =1:=by
        rw [← rpow_mul hL0.le,show -(3/4:ℝ)*(4/3)=-1 by norm_num,
          rpow_neg_one,mul_inv_cancel₀ hL0.ne']
theorem ue {ρ:RCPart1 𝕜} (hρ:ρ.Valid S (V 𝕜 S)) (θ:ℕ→ℕ→𝕜)
  (hθ :∀k j,θ k j=1 ∨ θ k j=-1) :
  ∃a∈V 𝕜 S,a.f=((bL ρ.root:ℝ):𝕜)•∑ k∈range ρ.root,
   (((ρ.label S k:ℝ) ^ (-(1/2:ℝ)):ℝ):𝕜)•
    ∑ j∈range (ρ.label S k),θ k j•(ρ.entry k j).d:=by
 classical
 set L:=ρ.root with hLdef
 have ml:Set.InjOn (ρ.label S) (range L:Set ℕ):=by
  intro k hk k' hk' h
  simp only [coe_range,Set.mem_Iio] at hk hk'
  exact hρ.label_strictMonoOn.injOn hk hk' h
 let blk:ℕ→ℕ:=Function.invFunOn (ρ.label S) (range L:Set ℕ)
 have mi :∀k < L,blk (ρ.label S k)=k:=λk hk=>
  ml.leftInvOn_invFunOn (by simpa using hk)
 set A:=(range L).image (ρ.label S) with hA
 have mh :∀n∈A,blk n < L ∧ ρ.label S (blk n)=n:=by
  intro n hn
  obtain ⟨k,hk,rfl⟩:=mem_image.1 hn
  rw [mi k (mem_range.1 hk)]
  exact ⟨mem_range.1 hk,rfl⟩
 have pB :∀n∈A,IsLabel S.t₀ n:=λn hn=>by
  rw [← (mh n hn).2]; exact (hρ.ibl _).isLabel
 have zM:IsLabel S.t₀ L:=hρ.isRoot.isLabel
 have hsL:0 < sL L:=rpow_pos_of_pos (by
  exact_mod_cast (c7 (by norm_num) zM.two_le:0 < L)) _
 let D:RADPart1 𝕜:=
 { strong:= true,A:=A,record:=λ_=>ρ,blk:=blk,r:=λn=>n,
   R:=λn=>range n,θ:=λn j=>θ (blk n) j,
   α:=λ_=>((bL L/sL L:ℝ):𝕜)}
 have hD:D.Valid S (V 𝕜 S):=
 { record_valid:=λ_ _=>hρ
   blk_lt:=λn hn=>(mh n hn).1
   label_eq:=λn hn=>(mh n hn).2
   strong_rule:=λ_ _ _ _ _ _=>rfl
   r_pos:=λn hn=>c8 (by norm_num) (pB n hn).two_le
   r_le:=λ_ _=>le_rfl
   R_sub:=λ_ _=>subset_rfl
   card_R:=λn _=>(card_range n).le
   θ_sign:=λn _ j _=>hθ _ _
   α_mem:=λ_ _=>by
    show ((bL L/sL L:ℝ):𝕜)∈F₀ 𝕜 S
    rw [ofReal_div]; exact div_mem (t4₀ S L) (ph₀ S L)
   α_norm:=by
    show ∑ n∈A,‖((bL L/sL L:ℝ):𝕜)‖ ^ (4/3:ℝ)≤1
    simp only [sum_const,nsmul_eq_mul,norm_ofReal,
     g1 (div_nonneg (qf L) (qF L))]
    rw [hA,card_image_of_injOn ml,card_range]
    exact wf S zM}
 have vB :∀n∈A,∀j < n,ρ.entry (blk n) j∈ρ.entries:=λn hn j hj=>
  RCPart1.entry_mem_entries (by rw [hρ.length_blocks]; exact (mh n hn).1)
   (by rw [hρ.length_block _ (mh n hn).1,(mh n hn).2]; exact hj)
 set hi:=S.t₀+(ρ.entries.map λe=>e.I.hi).sum
 let I:LIPart1:=⟨S.t₀,hi,Nat.le_add_right _ _⟩
 have kD :∀e∈ρ.entries,e.I⊆I:=λe he=>by
  refine ⟨(hρ.entry_valid e he).t₀_le,?_⟩
  have:=List.le_sum_of_mem (List.mem_map.2 ⟨e,he,rfl⟩:e.I.hi∈ρ.entries.map λe=>e.I.hi)
  show e.I.hi≤ S.t₀+_
  omega
 have hI:D.Admissible S I I:=
 { J_sub:=LIPart1.subset_refl _
   t₀_le:=le_rfl
   entry_sub:=λn hn j hj=>kD _ (vB n hn j (mem_range.1 hj))
   footprint_sub:=λn hn j hj k hk=>by
    have he:=vB n hn j (mem_range.1 hj)
    have hv:=hρ.entry_valid _ he
    have hb:=q2 S _ (hv.atom_mem k hk)
    exact LIPart1.subset_trans (LIPart1.subset_trans hb.J_sub (hv.atom_I k hk))
     (kD _ he)
   lo_le_tauN:=λn hn=>by
    have:=(pB n hn).two_t₀_le_tauN
    show S.t₀≤ qy n
    omega}
 refine ⟨⟨D.f,I,I⟩,y2 ⟨D,hD,rfl,hI⟩,?_⟩
 show ∑ n∈(range L).image (ρ.label S),(D.α n*(D.weight n:𝕜))•D.Q n=_
 rw [sum_image ml,smul_sum]
 refine a9 rfl λk hk=>?_
 have hk':k < L:=mem_range.1 hk
 have h2:2≤ρ.label S k:=(hρ.ibl k).isLabel.two_le
 show (((bL L/sL L:ℝ):𝕜)*((sL L:ℝ):𝕜))•
   (((qp (ρ.label S k) (ρ.label S k):ℝ):𝕜)•
    ∑ j∈range (ρ.label S k),
     θ (blk (ρ.label S k)) j•(ρ.entry (blk (ρ.label S k)) j).d)=_
 rw [mi k hk',pq h2,smul_smul,← ofReal_mul,
  div_mul_cancel₀ _ hsL.ne',smul_smul]
def zj (strong:Bool) (K:ℕ):ℝ:= if strong then sL K else tL K
theorem jK (strong:Bool) (K:ℕ):0≤ zj strong K:=by
 unfold zj; split_ifs; exacts [qF K,w3 K]
def qk (strong:Bool) (B:q7 𝕜) (n:ℕ) (y:SP 𝕜 S):𝕜:=
 ((zj strong B.record.root*qp n B.r:ℝ):𝕜) *
  ∑ j∈B.R,B.θ j*q8 𝕜 S (B.record.entry B.blk j).d y
theorem yx (strong:Bool) (B:q7 𝕜) (n:ℕ) (y:SP 𝕜 S) :
  ‖qk S strong B n y‖=zj strong B.record.root*B.eval S n y:=by
 rw [qk,norm_mul,norm_ofReal,
  g1 (a8 (jK _ _) (qj _ _)),q7.eval,
  mul_assoc]
theorem vo (strong:Bool) (A:Finset ℕ) (B:ℕ→q7 𝕜)
  (hB :∀n∈A,(B n).Valid S n)
  (wk:strong=true→∀n∈A,∀n' ∈A,
   (B n).record.root=(B n').record.root→(B n).record=(B n').record)
  (β:ℕ→𝕜) (hβF :∀n,β n∈F₀ 𝕜 S) (hβ:∑ n∈A,‖β n‖ ^ (4/3:ℝ)≤1)
  (y:SP 𝕜 S) :
  ‖∑ n∈A,β n*qk S strong (B n) n y‖≤‖y‖:=by
 classical
 let D:RADPart1 𝕜:=
 { strong:=strong,A:=A,record:=λn=>(B n).record,blk:=λn=>(B n).blk,
   r:=λn=>(B n).r,R:=λn=>(B n).R,θ:=λn=>(B n).θ,α:=β}
 have hD:D.Valid S (V 𝕜 S):=
 { record_valid:=λn hn=>(hB n hn).record_valid
   blk_lt:=λn hn=>(hB n hn).blk_lt
   label_eq:=λn hn=>(hB n hn).label_eq
   strong_rule:=wk
   r_pos:=λn hn=>(hB n hn).r_pos
   r_le:=λn hn=>(hB n hn).r_le
   R_sub:=λn hn=>(hB n hn).R_sub
   card_R:=λn hn=>(hB n hn).card_R
   θ_sign:=λn hn=>(hB n hn).θ_sign
   α_mem:=λn _=>hβF n
   α_norm:=hβ}
 have vB :∀n∈A,∀j∈(B n).R,
   (B n).record.entry (B n).blk j∈(B n).record.entries:=λn hn j hj=>
  RCPart1.entry_mem_entries
   (by rw [(hB n hn).record_valid.length_blocks]; exact (hB n hn).blk_lt)
   (by
    rw [(hB n hn).record_valid.length_block _ (hB n hn).blk_lt,(hB n hn).label_eq]
    exact mem_range.1 ((hB n hn).R_sub hj))
 set hi:=S.t₀+∑ n∈A,((B n).record.entries.map λe=>e.I.hi).sum
 let I:LIPart1:=⟨S.t₀,hi,Nat.le_add_right _ _⟩
 have kD :∀n∈A,∀e∈(B n).record.entries,e.I⊆I:=λn hn e he=>by
  refine ⟨((hB n hn).record_valid.entry_valid e he).t₀_le,?_⟩
  have h1:=List.le_sum_of_mem
   (List.mem_map.2 ⟨e,he,rfl⟩:e.I.hi∈(B n).record.entries.map λe=>e.I.hi)
  have h2:=single_le_sum
   (f:=λn=>((B n).record.entries.map λe=>e.I.hi).sum)
   (λ_ _=>Nat.zero_le _) hn
  show e.I.hi≤ S.t₀+_
  omega
 have hI:D.Admissible S I I:=
 { J_sub:=LIPart1.subset_refl _
   t₀_le:=le_rfl
   entry_sub:=λn hn j hj=>kD n hn _ (vB n hn j hj)
   footprint_sub:=λn hn j hj k hk=>by
    have he:=vB n hn j hj
    have hv:=(hB n hn).record_valid.entry_valid _ he
    have hb:=q2 S _ (hv.atom_mem k hk)
    exact LIPart1.subset_trans (LIPart1.subset_trans hb.J_sub (hv.atom_I k hk))
     (kD n hn _ he)
   lo_le_tauN:=λn hn=>by
    have hl:IsLabel S.t₀ n:=by
     rw [← (hB n hn).label_eq]
     exact ((hB n hn).record_valid.ibl _).isLabel
    have:=hl.two_t₀_le_tauN
    show S.t₀≤ qy n
    omega}
 have ha:(⟨D.f,I,I⟩:qN 𝕜)∈V 𝕜 S:=y2 ⟨D,hD,rfl,hI⟩
 have h1:‖q8 𝕜 S D.f y‖≤‖y‖:=
  (ContinuousLinearMap.le_opNorm _ _).trans
   (mul_le_of_le_one_left (a6 _) (qP (a:=⟨D.f,I,I⟩) ha))
 have h2:q8 𝕜 S D.f y=∑ n∈A,β n*qk S strong (B n) n y:=by
  show q8 𝕜 S (∑ n∈A,(β n*((zj strong (B n).record.root:ℝ):𝕜))•
   (((qp n (B n).r:ℝ):𝕜)•
    ∑ j∈(B n).R,(B n).θ j•((B n).record.entry (B n).blk j).d)) y=_
  simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,smul_eq_mul,qk]
  refine a9 rfl λn _=>?_
  push_cast;ring
 rw [← h2]
 exact h1
theorem ql (strong:Bool) (A:Finset ℕ)
  (B:ℕ→q7 𝕜) (hB :∀n∈A,(B n).Valid S n)
  (wk:strong=true→∀n∈A,∀n' ∈A,
   (B n).record.root=(B n').record.root→(B n).record=(B n').record)
  (y:SP 𝕜 S) :
  ∑ n∈A,‖qk S strong (B n) n y‖ ^ 4≤‖y‖ ^ 4:=by
 have h:=zy S (p:=4) (p':=4/3) (by norm_num) (by norm_num)
  (by norm_num) λβ hβF hβ=>vo S strong A B hB wk β hβF hβ y
 have hs0:0≤∑ n∈A,‖qk S strong (B n) n y‖ ^ (4:ℝ):=
  c0 λ_ _=>a7 (a6 _) _
 have pZ:=pow_le_pow_left₀ (a7 hs0 _) h 4
 rw [← rpow_natCast ((∑ n∈A,_) ^ (1/4:ℝ)),← rpow_mul hs0,
  show (1/4:ℝ)*((4:ℕ):ℝ)=1 by norm_num,rpow_one] at pZ
 have e4 :∀x:ℝ,x ^ (4:ℝ)=x ^ (4:ℕ):=λx=>by
  rw [← rpow_natCast]; norm_num
 simp only [e4] at pZ
 exact pZ
theorem ye {ι:Type*} (strong:Bool) (A:Finset ι)
  (lab:ι→ℕ) (pB:Set.InjOn lab A) (B:ι→q7 𝕜)
  (hB :∀i∈A,(B i).Valid S (lab i))
  (wk:strong=true→∀i∈A,∀i' ∈A,
   (B i).record.root=(B i').record.root→(B i).record=(B i').record)
  (y:SP 𝕜 S) :
  ∑ i∈A,‖qk S strong (B i) (lab i) y‖ ^ 4≤‖y‖ ^ 4:=by
 classical
 by_cases hι:Nonempty ι
 ·let inv:ℕ→ι:=Function.invFunOn lab A
  have tz :∀i∈A,inv (lab i)=i:=λi hi=>pB.leftInvOn_invFunOn hi
  have mG :∀n∈A.image lab,inv n∈A ∧ lab (inv n)=n:=by
   intro n hn
   obtain ⟨i,hi,rfl⟩:=mem_image.1 hn
   rw [tz i hi]
   exact ⟨hi,rfl⟩
  have h:=ql S strong (A.image lab) (λn=>B (inv n))
   (λn hn=>by have:=hB _ (mG n hn).1; rwa [(mG n hn).2] at this)
   (λhs n hn n' hn' hr=>wk hs _ (mG n hn).1 _ (mG n' hn').1 hr) y
  have e:∑ i∈A,‖qk S strong (B (inv (lab i))) (lab i) y‖ ^ 4 =
    ∑ i∈A,‖qk S strong (B i) (lab i) y‖ ^ 4:=
   a9 rfl λi hi=>by rw [tz i hi]
  rw [sum_image pB,e] at h
  exact h
 ·have:A=∅:=eq_empty_of_forall_notMem λi _=>hι ⟨i⟩
  rw [this,sum_empty];positivity
theorem y3 {ι T:Type*} (A:Finset ι) (Pr:ι→T→Prop)
    (g:ι→T→ℝ) (hg :∀i t,0≤ g i t) {M:ℝ} (hM0:0≤ M)
    (hM :∀A'⊆A,∀t:ι→T,(∀i∈A',Pr i (t i))→∑ i∈A',g i (t i) ^ 4≤ M) :
    ∑ i∈A,(⨆ t:{t:T // Pr i t},g i t.1) ^ 4≤ M:=by
  classical
  set P:ι→ℝ:=λi=>⨆ t:{t:T // Pr i t},g i t.1 with hP
  have hP0 :∀i,0≤ P i:=λi=>iSup_nonneg λt=>hg i t.1
  have key :∀c:ℝ,0≤ c→c < 1→c ^ 4*∑ i∈A,P i ^ 4≤ M:=by
    intro c hc0 hc1
    set A':=A.filter λi=>0 < P i with hA'
    have hex :∀i∈A',∃t:T,Pr i t ∧ c*P i < g i t:=by
      intro i hi
      have hPi:0 < P i:=(mem_filter.1 hi).2
      by_cases hne:Nonempty {t:T // Pr i t}
      · have hlt:c*P i < ⨆ t:{t:T // Pr i t},g i t.1:=by
          have:c*P i < P i:=by nlinarith
          exact this
        obtain ⟨t,ht⟩:=exists_lt_of_lt_ciSup hlt
        exact ⟨t.1,t.2,ht⟩
      · rw [not_nonempty_iff] at hne
        have h0:P i=0:=iSup_of_isEmpty _
        exact absurd h0 hPi.ne'
    have wP:c ^ 4*∑ i∈A,P i ^ 4=∑ i∈A',(c*P i) ^ 4:=by
      rw [mul_sum,hA',sum_filter]
      refine a9 rfl λi _=>?_
      split_ifs with h
      · ring
      · rw [le_antisymm (not_lt.1 h) (hP0 i)]; ring
    rw [wP]
    by_cases hT:Nonempty T
    · choose! t ht using hex
      calc ∑ i∈A',(c*P i) ^ 4≤∑ i∈A',g i (t i) ^ 4:=
            a0 λi hi=>
              pow_le_pow_left₀ (a8 hc0 (hP0 i)) (ht i hi).2.le 4
        _ ≤ M:=hM A' (c1 _ _) t λi hi=>(ht i hi).1
    · have bT:A' =∅:=eq_empty_of_forall_notMem λi hi=>
        hT (let ⟨t,_⟩:=hex i hi; ⟨t⟩)
      rw [bT,sum_empty]
      exact hM0
  have hc:Continuous λc:ℝ=>c ^ 4*∑ i∈A,P i ^ 4:=
    (continuous_pow 4).mul continuous_const
  have ht:=(hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s:=Set.Iio 1))
  simp only [one_pow,one_mul] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with c hc
  exact key c hc.1.le hc.2
theorem zk {F:qo 𝕜} (hF:F.Valid S) (y:SP 𝕜 S) :
  ∑ n∈F.A,F.blockSup S n y ^ 4≤‖y‖ ^ 4:=by
 have hw :∀n,0≤ F.weight n:=λn=>by
  unfold qo.weight; split_ifs; exacts [qF _,w3 _]
 have hM :∀A'⊆F.A,∀B:ℕ→q7 𝕜,
   (∀n∈A',(B n).Valid S n ∧ (B n).record=F.record n ∧ (B n).blk=F.blk n)→
   ∑ n∈A',(F.weight n*(B n).eval S n y) ^ 4≤‖y‖ ^ 4:=by
  intro A' hA' B hB
  have h:=ql S F.strong A' B (λn hn=>(hB n hn).1)
   (λhs n hn n' hn' zM=>by
    rw [(hB n hn).2.1,(hB n' hn').2.1] at zM ⊢
    exact hF.strong_rule hs n (hA' hn) n' (hA' hn') zM) y
  refine (a9 rfl λn hn=>?_).trans_le h
  rw [yx,(hB n hn).2.1];rfl
 exact y3 (T:=q7 𝕜) F.A
  (λn (B:q7 𝕜)=>B.Valid S n ∧ B.record=F.record n ∧ B.blk=F.blk n)
  (λn (B:q7 𝕜)=>F.weight n*B.eval S n y)
  (λn B=>a8 (hw n) (a8 (qj _ _) (a6 _)))
  (by positivity) hM
theorem zz (N:Finset ℕ) (y:SP 𝕜 S) :
  ∑ n∈N,zT S n y ^ 4≤‖y‖ ^ 4:=by
 have hM :∀A'⊆N,∀B:ℕ→q7 𝕜,(∀n∈A',(B n).Valid S n)→
   ∑ n∈A',(tL (B n).record.root*(B n).eval S n y) ^ 4≤‖y‖ ^ 4:=by
  intro A' _ B hB
  refine (a9 rfl λn _=>?_).trans_le
   (ql S false A' B hB
    (λh=>absurd h Bool.false_ne_true) y)
  rw [yx];rfl
 exact y3 (T:=q7 𝕜) N (λn (B:q7 𝕜)=>B.Valid S n)
  (λn (B:q7 𝕜)=>tL B.record.root*B.eval S n y)
  (λn B=>a8 (w3 _) (a8 (qj _ _) (a6 _)))
  (by positivity) hM
theorem zA (N:Finset ℕ) (y:SP 𝕜 S) :
  ∑ K∈N,wB S K y ^ 4≤‖y‖ ^ 4:=by
 classical
 have hT :∀a∈V 𝕜 S,∀j,a.f j∈F₀ 𝕜 S:=λa ha j=>(q2 S a ha).mem j
 have hM :∀N'⊆N,∀ρ:ℕ→RCPart1 𝕜,
   (∀K∈N',(ρ K).Valid S (V 𝕜 S) ∧ (ρ K).root=K)→
   ∑ K∈N',((∑ k∈range K,q4 S (ρ K) k y ^ 4) ^ (1/4:ℝ)) ^ 4≤
    ‖y‖ ^ 4:=by
  intro N' _ ρ hρ
  have hg4 :∀K,
    ((∑ k∈range K,q4 S (ρ K) k y ^ 4) ^ (1/4:ℝ)) ^ 4 =
     ∑ k∈range K,q4 S (ρ K) k y ^ 4:=λK=>by
   rw [show (1/4:ℝ)=((4:ℕ):ℝ)⁻¹ by norm_num]
   exact rpow_inv_natCast_pow (c0 λk _=>by positivity) (by norm_num)
  simp only [hg4]
  have df:∑ K∈N',∑ k∈range K,q4 S (ρ K) k y ^ 4 =
    ∑ x∈N'.sigma (λK=>range K),q4 S (ρ x.1) x.2 y ^ 4:=
   (sum_sigma N' (λK=>range K)
    (λx=>q4 S (ρ x.1) x.2 y ^ 4)).symm
  rw [df]
  have hM' :∀A''⊆N'.sigma (λK=>range K),∀B:(Σ _:ℕ,ℕ)→q7 𝕜,
    (∀x∈A'',(B x).Valid S ((ρ x.1).label S x.2) ∧ (B x).record=ρ x.1 ∧
     (B x).blk=x.2)→
    ∑ x∈A'',(sL (ρ x.1).root*(B x).eval S ((ρ x.1).label S x.2) y) ^ 4≤
     ‖y‖ ^ 4:=by
   intro A'' hA'' B hB
   have uv :∀x∈A'',x.1∈N' ∧ x.2 < x.1:=λx hx=>by
    have:=hA'' hx
    rw [mem_sigma,mem_range] at this
    exact this
   have zM :∀x∈A'',(ρ x.1).root=x.1:=λx hx=>(hρ x.1 (uv x hx).1).2
   have ml:Set.InjOn (λx:(Σ _:ℕ,ℕ)=>(ρ x.1).label S x.2) A'':=by
    intro x hx x' hx' h
    simp only at h
    have h1:x.1=x'.1:=by
     have e1:=(hρ x.1 (uv x hx).1).1.rootOf_label hT x.2
     have e2:=(hρ x'.1 (uv x' hx').1).1.rootOf_label hT x'.2
     rw [h,e2,zM x' hx',zM x hx] at e1
     exact e1.symm
    have h2:x.2=x'.2:=by
     have hv:=(hρ x.1 (uv x hx).1).1
     have hx2:x.2∈Set.Iio (ρ x.1).root:=by
      rw [zM x hx]; exact (uv x hx).2
     have hx2':x'.2∈Set.Iio (ρ x.1).root:=by
      rw [zM x hx,h1]; exact (uv x' hx').2
     rw [← h1] at h
     exact hv.label_strictMonoOn.injOn hx2 hx2' h
    exact Sigma.ext h1 (heq_of_eq h2)
   have wk:true=true→∀x∈A'',∀x' ∈A'',
     (B x).record.root=(B x').record.root→(B x).record=(B x').record:=by
    intro _ x hx x' hx' hr
    rw [(hB x hx).2.1,(hB x' hx').2.1] at hr ⊢;rw [zM x hx,zM x' hx'] at hr;rw [hr]
   have h:=ye S true A''
    (λx=>(ρ x.1).label S x.2) ml B (λx hx=>(hB x hx).1) wk y
   refine (a9 rfl λx hx=>?_).trans_le h
   rw [yx,(hB x hx).2.1];rfl
  exact y3 (T:=q7 𝕜) (N'.sigma λK=>range K)
   (λx (B:q7 𝕜)=>B.Valid S ((ρ x.1).label S x.2) ∧ B.record=ρ x.1 ∧
    B.blk=x.2)
   (λx (B:q7 𝕜)=>sL (ρ x.1).root*B.eval S ((ρ x.1).label S x.2) y)
   (λx B=>a8 (qF _) (a8 (qj _ _) (a6 _)))
   (by positivity) hM'
 exact y3 (T:=RCPart1 𝕜) N
  (λK (ρ:RCPart1 𝕜)=>ρ.Valid S (V 𝕜 S) ∧ ρ.root=K)
  (λK (ρ:RCPart1 𝕜)=>(∑ k∈range K,q4 S ρ k y ^ 4) ^ (1/4:ℝ))
  (λK ρ=>a7 (c0 λk _=>by positivity) _)
  (by positivity) hM
theorem EntryPart1.Valid.norm_pair_d_le_norm_ι {e:EntryPart1 𝕜} (he:e.Valid S (V 𝕜 S))
    (x:ℕ→₀ 𝕜):‖pair e.d x‖≤‖ι 𝕜 S x‖:=by
  rw [EntryPart1.pair_d,Fin.sum_univ_two]
  have hk :∀k,‖e.coef k*pair (e.atom k).f x‖≤‖e.coef k‖*‖ι 𝕜 S x‖:=λk=>by
    by_cases hk:e.coef k=0
    · simp [hk]
    · rw [norm_mul]
      exact a1 (qDι (he.atom_mem k hk) x) (a6 _)
  calc _≤‖e.coef 0*pair (e.atom 0).f x‖+‖e.coef 1*pair (e.atom 1).f x‖:=
        c6 _ _
    _ ≤‖e.coef 0‖*‖ι 𝕜 S x‖+‖e.coef 1‖*‖ι 𝕜 S x‖:=c5 (hk 0) (hk 1)
    _ =(‖e.coef 0‖+‖e.coef 1‖)*‖ι 𝕜 S x‖:=by ring
    _ ≤1*‖ι 𝕜 S x‖:=a2 he.coef_norm (a6 _)
    _ =‖ι 𝕜 S x‖:=one_mul _
theorem k4 {f y:ℕ→₀ 𝕜} {l:ℕ}
  (hf :∀j∈f.support,lev S.t₀ j≤ l+2) (hy :∀j∈y.support,l+2 < lev S.t₀ j) :
  pair f y=0:=
 qh f y (disjoint_left.2 λj hjf hjy=>by
  have:=hf j hjf; have:=hy j hjy; omega)
theorem yR {f y:ℕ→₀ 𝕜} {l:ℕ} {J:LIPart1}
  (hf:f.support⊆J.coords S.t₀) (hJ:J.hi≤ l+2)
  (hy :∀j∈y.support,l+2 < lev S.t₀ j):pair f y=0:=
 k4 S (λj hj=>by
  have:=(LIPart1.mem_def.1 (LIPart1.mem_coords.1 (hf hj))).2; omega) hy
theorem j6 {D:RADPart1 𝕜} (hD:D.Valid S (V 𝕜 S))
    {I J:LIPart1} (hIJ:D.Admissible S I J) {y:ℕ→₀ 𝕜} {l:ℕ}
    (hy :∀j∈y.support,l+2 < lev S.t₀ j) (hl:l < I.hi) :
    ∃a∈V 𝕜 S,l < a.J.lo ∧ ‖pair D.f y‖-2/10 ^ 9*‖ι 𝕜 S y‖≤‖pair a.f y‖:=by
  classical
  let D':RADPart1 𝕜:=
    { D with R:=λn=>(D.R n).filter λj=>l < (D.entry n j).I.lo}
  have hD':D'.Valid S (V 𝕜 S):=
    { record_valid:=hD.record_valid
      blk_lt:=hD.blk_lt
      label_eq:=hD.label_eq
      strong_rule:=hD.strong_rule
      r_pos:=hD.r_pos
      r_le:=hD.r_le
      R_sub:=λn hn=>(c1 _ _).trans (hD.R_sub n hn)
      card_R:=λn hn=>(card_filter_le _ _).trans (hD.card_R n hn)
      θ_sign:=λn hn j hj=>hD.θ_sign n hn j (mem_filter.1 hj).1
      α_mem:=hD.α_mem
      α_norm:=hD.α_norm}
  let J':LIPart1:=⟨max (l+1) I.lo,I.hi,max_le (by omega) I.lo_le_hi⟩
  have hJ':D'.Admissible S I J':=
    { J_sub:=⟨le_max_right _ _,le_rfl⟩
      t₀_le:=hIJ.t₀_le
      entry_sub:=λn hn j hj=>hIJ.entry_sub n hn j (mem_filter.1 hj).1
      footprint_sub:=λn hn j hj k hk=>by
        show ((D.entry n j).atom k).J⊆J'
        obtain ⟨hjR,hjl⟩:=mem_filter.1 hj
        have hv:=hD.entry_valid_of_mem hn hjR
        have hb:=q2 S _ (hv.atom_mem k hk)
        have h1:=hIJ.footprint_sub n hn j hjR k hk
        have h2:=hb.J_sub
        have h3:=hv.atom_I k hk
        have h4:=hIJ.J_sub
        rw [LIPart1.subset_def] at h1 h2 h3 h4 ⊢
        refine ⟨max_le ?_ ?_,?_⟩
        · show l+1≤ _
          have:l < (D.entry n j).I.lo:=hjl
          omega
        · omega
        · show _≤ I.hi
          omega
      lo_le_tauN:=hIJ.lo_le_tauN}
  refine ⟨⟨D'.f,I,J'⟩,y2 ⟨D',hD',rfl,hJ'⟩,
    c7 (Nat.lt_succ_self l) (le_max_left _ _),?_⟩
  have pd:pair D.f y-pair D'.f y=∑ n∈D.A,D.α n*(D.weight n:𝕜) *
      (((qp n (D.r n):ℝ):𝕜)*∑ j∈(D.R n).filter (λj=>¬ l < (D.entry n j).I.lo),
        D.θ n j*pair (D.entry n j).d y):=by
    rw [D.pair_f,D'.pair_f,← sum_sub_distrib]
    refine a9 rfl λn _=>?_
    rw [D.pair_Q,D'.pair_Q]
    show _-D.α n*(D.weight n:𝕜)*(((qp n (D.r n):ℝ):𝕜) *
      ∑ j∈(D.R n).filter (λj=>l < (D.entry n j).I.lo),
        D.θ n j*pair (D.entry n j).d y)=_
    rw [← sum_filter_add_sum_filter_not (D.R n) (λj=>l < (D.entry n j).I.lo)];ring
  have j2 :∀n∈D.A,‖∑ j∈(D.R n).filter (λj=>¬ l < (D.entry n j).I.lo),
      D.θ n j*pair (D.entry n j).d y‖≤‖ι 𝕜 S y‖:=by
    intro n hn
    set s':=(D.R n).filter (λj=>¬ l < (D.entry n j).I.lo)
    have zi :∀j∈s',‖D.θ n j*pair (D.entry n j).d y‖≤
        if (D.entry n j).I.Meets (LIPart1.single (l+1)) then ‖ι 𝕜 S y‖ else 0:=by
      intro j hj
      obtain ⟨hjR,_⟩:=mem_filter.1 hj
      have hv:=hD.entry_valid_of_mem hn hjR
      split_ifs with hm
      · rw [norm_mul,hD.norm_θ hn hjR,one_mul]; exact hv.norm_pair_d_le_norm_ι S y
      · have hhi:(D.entry n j).I.hi≤ l:=by
          simp only [LIPart1.Meets,LIPart1.single] at hm;omega
        have ut:(D.entry n j).d.support⊆(D.entry n j).I.coords S.t₀:=by
          intro i hi
          by_contra hcon
          exact Finsupp.mem_support_iff.1 hi
            (hv.d_apply_eq_zero (λb hb _ hj=>(q2 S b hb).support_I hj) hcon)
        rw [yR S ut (by omega) hy,mul_zero,norm_zero]
    have zG:=LIPart1.l2 (s:=s') (I:=λj=>(D.entry n j).I)
      (λj _ j' hj' hjj'=>hD.precedes hn hjj'
        (mem_range.1 (hD.R_sub n hn (mem_filter.1 hj').1)))
      (LIPart1.single (l+1))
    have pR:(s'.filter λj=>(D.entry n j).I.Meets (LIPart1.single (l+1))).card
        ≤1:=by
      simpa [LIPart1.single] using zG
    calc _≤∑ j∈s',‖D.θ n j*pair (D.entry n j).d y‖:=c4 _ _
      _ ≤∑ j∈s',if (D.entry n j).I.Meets (LIPart1.single (l+1)) then
            ‖ι 𝕜 S y‖ else 0:=a0 zi
      _ =(s'.filter λj=>(D.entry n j).I.Meets (LIPart1.single (l+1))).card *
            ‖ι 𝕜 S y‖:=by
          rw [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul]
      _ ≤1*‖ι 𝕜 S y‖:=
          a2 (by exact_mod_cast pR) (a6 _)
      _ =‖ι 𝕜 S y‖:=one_mul _
  have jY :∀n∈D.A,IsLabel S.t₀ n:=λn hn=>(hD.ib1 hn).isLabel
  have p0 :∀n∈D.A,IsLabel S.t₀ (D.record n).root ∧ (D.record n).root < n:=
    λn hn=>⟨(hD.isRoot hn).isLabel,hD.root_lt hn⟩
  have bl:‖pair D.f y-pair D'.f y‖≤2/10 ^ 9*‖ι 𝕜 S y‖:=by
    rw [pd]
    calc _≤∑ n∈D.A,‖D.α n*(D.weight n:𝕜)*(((qp n (D.r n):ℝ):𝕜) *
          ∑ j∈(D.R n).filter (λj=>¬ l < (D.entry n j).I.lo),
            D.θ n j*pair (D.entry n j).d y)‖:=c4 _ _
      _ ≤∑ n∈D.A,sL (D.record n).root/DN n*‖ι 𝕜 S y‖:=by
          refine a0 λn hn=>?_
          rw [norm_mul,norm_mul,norm_mul,norm_ofReal,norm_ofReal,
            g1 (D.wn1 n),g1 (qj _ _)]
          have h1:=hD.na1 hn
          have h2:=D.ws1 n
          have h3:=qO (hD.r_pos n hn) (jY n hn).pN_nonneg
          have h4:=j2 n hn
          calc _≤1*sL (D.record n).root*((DN n)⁻¹*‖ι 𝕜 S y‖):=
                c3 (c3 h1 h2 (D.wn1 n) g2)
                  (c3 h3 h4 (a6 _) (inv_nonneg.2 (qz n).le))
                  (a8 (qj _ _) (a6 _))
                  (by rw [one_mul]; exact qF _)
            _ =sL (D.record n).root/DN n*‖ι 𝕜 S y‖:=by ring
      _ =(∑ n∈D.A,sL (D.record n).root/DN n)*‖ι 𝕜 S y‖:=by rw [sum_mul]
      _ ≤2/10 ^ 9*‖ι 𝕜 S y‖:=
          a2
            (yG D.A (λn=>(D.record n).root) jY p0) (a6 _)
  have:=norm_sub_norm_le (pair D.f y) (pair D'.f y)
  show _≤‖pair D'.f y‖
  linarith
theorem jr {G:GADPart1 𝕜} (hG:G.Valid S (V 𝕜 S))
    {I J:LIPart1} (hIJ:G.Admissible S I J) {y:ℕ→₀ 𝕜} {l:ℕ}
    (hy :∀j∈y.support,l+2 < lev S.t₀ j) (hl:l < I.hi) :
    ∃a∈V 𝕜 S,l < a.J.lo ∧ ‖pair G.f y‖-q3*‖ι 𝕜 S y‖≤‖pair a.f y‖:=by
  classical
  let G':GADPart1 𝕜:={G with s:=G.s.filter λi=>l < (G.ch i).J.lo}
  have hG':G'.Valid S (V 𝕜 S):=
    { ch_mem:=λi hi=>hG.ch_mem i (mem_filter.1 hi).1
      α_mem:=λi hi=>hG.α_mem i (mem_filter.1 hi).1
      α_ne:=λi hi=>hG.α_ne i (mem_filter.1 hi).1
      α_norm:=c8 (a3 (c1 _ _)
        λ_ _ _=>a7 (a6 _) _) hG.α_norm
      successive:=λi hi i' hi' h=>
        hG.successive i (mem_filter.1 hi).1 i' (mem_filter.1 hi').1 h}
  let J':LIPart1:=⟨max (l+1) I.lo,I.hi,max_le (by omega) I.lo_le_hi⟩
  have hJ':G'.Admissible S I J':=
    { J_sub:=⟨le_max_right _ _,le_rfl⟩
      t₀_le:=hIJ.t₀_le
      footprint_sub:=λi hi=>by
        show (G.ch i).J⊆J'
        obtain ⟨his,hil⟩:=mem_filter.1 hi
        have h1:=hIJ.footprint_sub i his
        have h4:=hIJ.J_sub
        rw [LIPart1.subset_def] at h1 h4 ⊢
        refine ⟨max_le ?_ ?_,?_⟩
        · show l+1≤ _
          have:l < (G.ch i).J.lo:=hil
          omega
        · omega
        · show _≤ I.hi
          omega
      left:=λi hi=>hIJ.left i (mem_filter.1 hi).1}
  refine ⟨⟨G'.f,I,J'⟩,y9 ⟨G',hG',rfl,hJ'⟩,
    c7 (Nat.lt_succ_self l) (le_max_left _ _),?_⟩
  set s':=G.s.filter (λi=>¬ l < (G.ch i).J.lo)
  have pd:pair G.f y-pair G'.f y =
      ((q3:ℝ):𝕜)*∑ i∈s',G.α i*pair (G.ch i).f y:=by
    rw [G.pair_f,G'.pair_f]
    show _-((q3:ℝ):𝕜)*∑ i∈G.s.filter (λi=>l < (G.ch i).J.lo),
      G.α i*pair (G.ch i).f y=_
    rw [← sum_filter_add_sum_filter_not G.s (λi=>l < (G.ch i).J.lo)];ring
  have zi :∀i∈s',‖G.α i*pair (G.ch i).f y‖≤
      if (G.ch i).J.Meets (LIPart1.single (l+1)) then ‖ι 𝕜 S y‖ else 0:=by
    intro i hi
    obtain ⟨his,_⟩:=mem_filter.1 hi
    have hb:=q2 S _ (hG.ch_mem i his)
    split_ifs with hm
    · rw [norm_mul]
      exact (c3 (hG.na1 his) (qDι (hG.ch_mem i his) y)
        (a6 _) g2).trans_eq (one_mul _)
    · have hhi:(G.ch i).J.hi≤ l:=by
        simp only [LIPart1.Meets,LIPart1.single] at hm;omega
      rw [yR S hb.ss1 (by omega) hy,mul_zero,norm_zero]
  have zG:=LIPart1.l2 (s:=s') (I:=λi=>(G.ch i).J)
    (λi hi i' hi' hii'=>
      hG.successive i (mem_filter.1 hi).1 i' (mem_filter.1 hi').1 hii')
    (LIPart1.single (l+1))
  have pR:(s'.filter λi=>(G.ch i).J.Meets (LIPart1.single (l+1))).card≤1:=by
    simpa [LIPart1.single] using zG
  have wP:‖∑ i∈s',G.α i*pair (G.ch i).f y‖≤‖ι 𝕜 S y‖:=
    calc _≤∑ i∈s',‖G.α i*pair (G.ch i).f y‖:=c4 _ _
      _ ≤∑ i∈s',if (G.ch i).J.Meets (LIPart1.single (l+1)) then
            ‖ι 𝕜 S y‖ else 0:=a0 zi
      _ =(s'.filter λi=>(G.ch i).J.Meets (LIPart1.single (l+1))).card *
            ‖ι 𝕜 S y‖:=by
          rw [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul]
      _ ≤1*‖ι 𝕜 S y‖:=
          a2 (by exact_mod_cast pR) (a6 _)
      _ =‖ι 𝕜 S y‖:=one_mul _
  have bl:‖pair G.f y-pair G'.f y‖≤ q3*‖ι 𝕜 S y‖:=by
    rw [pd,norm_mul,norm_ofReal,abs_of_pos q9]
    exact a1 wP q9.le
  have:=norm_sub_norm_le (pair G.f y) (pair G'.f y)
  show _≤‖pair G'.f y‖
  linarith
theorem wC {y:ℕ→₀ 𝕜} {l:ℕ}
  (hy :∀j∈y.support,l+2 < lev S.t₀ j) :
  ∃a∈V 𝕜 S,l < a.J.lo ∧ ‖ι 𝕜 S y‖/2≤‖pair a.f y‖:=by
 classical
 rcases (a6 (ι 𝕜 S y)).eq_or_lt with h0 | jG
 ·refine ⟨⟨0,LIPart1.single (max (l+1) S.t₀),LIPart1.single (max (l+1) S.t₀)⟩,
   kh (LIPart1.subset_refl _) (le_max_right _ _),
   c7 (Nat.lt_succ_self l) (le_max_left _ _),?_⟩
  rw [← h0,zero_div]
  exact a6 _
 have:Nonempty ↥(V 𝕜 S):=⟨⟨_,qi 0⟩⟩
 have hlt:9/10*‖ι 𝕜 S y‖ < ⨆ v:↥(V 𝕜 S),‖pair v.1.f y‖:=by
  rw [← norm_ι]; linarith
 obtain ⟨⟨a,ha⟩,hav⟩:=exists_lt_of_lt_ciSup hlt
 have hI :∀b∈V 𝕜 S,9/10*‖ι 𝕜 S y‖ < ‖pair b.f y‖→l < b.I.hi:=by
  intro b hb hbv
  by_contra hcon
  push Not at hcon
  rw [yR S (q2 S b hb).support_subset_I (by omega) hy,
   norm_zero] at hbv
  linarith
 have key :∀b∈V 𝕜 S,9/10*‖ι 𝕜 S y‖ < ‖pair b.f y‖→
   ∃a' ∈V 𝕜 S,l < a'.J.lo ∧ ‖ι 𝕜 S y‖/2≤‖pair a'.f y‖:=by
  refine zQ ?_ ?_ ?_
  ·intro b hb hbv
   have hne:pair b.f y≠0:=λh=>by rw [h,norm_zero] at hbv; linarith
   obtain ⟨j,hjf,hjy⟩ :∃j,j∈b.f.support ∧ j∈y.support:=by
    by_contra hcon
    push Not at hcon
    exact hne (qh _ _ (disjoint_left.2 hcon))
   have dm:=LIPart1.mem_def.1
    (LIPart1.mem_coords.1 ((vS S hb).ss1 hjf))
   have hjy':=hy j hjy
   have hJ:b.J.hi≤ b.J.lo+1:=by
    rcases hb with ((⟨j0,rfl⟩ | ⟨t,i,_,rfl⟩) | ⟨hf0,_,_⟩)
    ·exact Nat.le_succ _
    ·exact le_rfl
    ·rw [hf0] at hjf; simp at hjf
   exact ⟨b,qJ hb,by omega,by linarith⟩
  ·rintro T hT _ b ⟨D,hD,hf,hIJ⟩ hbv
   have hDV:D.Valid S (V 𝕜 S):=hD.mono S hT
   have hb:b∈V 𝕜 S:=y2 ⟨D,hDV,hf,hIJ⟩
   obtain ⟨a',ha',hlo,pG⟩:=j6 S hDV hIJ hy (hI b hb hbv)
   rw [← hf] at pG
   exact ⟨a',ha',hlo,by nlinarith⟩
  ·rintro T hT _ b ⟨G,hG,hf,hIJ⟩ hbv
   have hGV:G.Valid S (V 𝕜 S):=hG.mono S hT
   have hb:b∈V 𝕜 S:=y9 ⟨G,hGV,hf,hIJ⟩
   obtain ⟨a',ha',hlo,pG⟩:=jr S hGV hIJ hy (hI b hb hbv)
   rw [← hf] at pG
   have hc:q3=1/10:=rfl
   rw [hc] at pG
   exact ⟨a',ha',hlo,by nlinarith⟩
 exact key a ha hav
end NAPart1.CN
end
section
open Finset
namespace NAPart1.CN
namespace LIPart1
theorem Precedes.nm1 {I J:LIPart1} (h:I.Precedes J):¬ I.Meets J:=by
 unfold Precedes at h; unfold Meets; omega
theorem Precedes.nm1' {I J:LIPart1} (h:I.Precedes J):¬ J.Meets I:=by
 unfold Precedes at h; unfold Meets; omega
instance (t:ℕ) (I:LIPart1):Decidable (t∈I):=
 inferInstanceAs (Decidable (I.lo≤ t ∧ t≤ I.hi))
theorem l1 {ι:Type*} {s:Finset ι} {I:ι→LIPart1}
    (hI :∀i∈s,∀i' ∈s,i≠i' →¬ (I i).Meets (I i')) (K:LIPart1) :
    (s.filter λi=>(I i).Meets K).card≤ K.hi+1-K.lo:=by
  classical
  have mH :∀i∈s.filter (λi=>(I i).Meets K),
      max (I i).lo K.lo∈Icc K.lo K.hi:=by
    intro i hi
    rw [mem_filter] at hi;rw [mem_Icc]
    exact ⟨le_max_right _ _,max_le hi.2.1 K.lo_le_hi⟩
  have ml:Set.InjOn (λi=>max (I i).lo K.lo) ↑(s.filter λi=>(I i).Meets K):=by
    intro i hi i' hi' heq
    rw [mem_coe,mem_filter] at hi hi'
    by_contra hne
    apply hI i hi.1 i' hi'.1 hne
    have h1:max (I i).lo K.lo≤(I i).hi:=max_le (I i).lo_le_hi hi.2.2
    have h2:max (I i').lo K.lo≤(I i').hi:=max_le (I i').lo_le_hi hi'.2.2
    have h3:=le_max_left (I i).lo K.lo
    have h4:=le_max_left (I i').lo K.lo
    simp only at heq
    exact ⟨by omega,by omega⟩
  calc (s.filter λi=>(I i).Meets K).card≤(Icc K.lo K.hi).card:=
        card_le_card_of_injOn _ mH ml
    _ =K.hi+1-K.lo:=Nat.card_Icc _ _
theorem l3 {ι:Type*} {s:Finset ι} {I:ι→LIPart1}
  (hI :∀i∈s,∀i' ∈s,i≠i' →¬ (I i).Meets (I i')) (t:ℕ) :
  (s.filter λi=>t∈I i).card≤1:=by
 classical
 rw [card_le_one]
 intro i hi i' hi'
 rw [mem_filter] at hi hi'
 by_contra hne
 exact hI i hi.1 i' hi'.1 hne (u3 hi.2 hi'.2)
theorem sum_card_filter_meets_le {α β:Type*} [LinearOrder α] [LinearOrder β]
  {s:Finset α} {t:Finset β} {I:α→LIPart1} {K:β→LIPart1}
  (hI :∀a∈s,∀a' ∈s,a < a' →(I a).Precedes (I a'))
  (hK :∀b∈t,∀b' ∈t,b < b' →(K b).Precedes (K b')) :
  ∑ a∈s,(t.filter λb=>(I a).Meets (K b)).card≤ s.card+t.card:=by
 classical
 have yJ :∀a∈s,(t.filter λb=>(I a).Meets (K b)).card =
   (t.filter λb=>(I a).Meets (K b) ∧ (I a).hi≤(K b).hi).card +
   (t.filter λb=>(I a).Meets (K b) ∧ (K b).hi < (I a).hi).card:=by
  intro a _
  rw [← card_union_of_disjoint]
  ·congr 1
   ext b
   simp only [mem_filter,mem_union]
   constructor
   ·rintro ⟨hb,hm⟩
    rcases le_or_gt (I a).hi (K b).hi with h | h
    ·exact Or.inl ⟨hb,hm,h⟩
    ·exact Or.inr ⟨hb,hm,h⟩
   ·rintro (⟨hb,hm,_⟩ | ⟨hb,hm,_⟩) <;> exact ⟨hb,hm⟩
  ·rw [disjoint_left]
   intro b hb hb'
   rw [mem_filter] at hb hb';omega
 have h1 :∀a∈s,(t.filter λb=>(I a).Meets (K b) ∧ (I a).hi≤(K b).hi).card≤1:=by
  intro a _
  rw [card_le_one]
  intro b hb b' hb'
  rw [mem_filter] at hb hb'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  ·have:=hK b hb.1 b' hb'.1 hlt
   unfold Precedes at this
   have:=hb'.2.1.2
   omega
  ·have:=hK b' hb'.1 b hb.1 hlt
   unfold Precedes at this
   have:=hb.2.1.2
   omega
 have h2 :∀b∈t,(s.filter λa=>(I a).Meets (K b) ∧ (K b).hi < (I a).hi).card≤1:=by
  intro b _
  rw [card_le_one]
  intro a ha a' ha'
  rw [mem_filter] at ha ha'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  ·have:=hI a ha.1 a' ha'.1 hlt
   unfold Precedes at this
   have:=ha'.2.1.1
   omega
  ·have:=hI a' ha'.1 a ha.1 hlt
   unfold Precedes at this
   have:=ha.2.1.1
   omega
 have bC:∑ a∈s,(t.filter λb=>(I a).Meets (K b) ∧ (K b).hi < (I a).hi).card =
   ∑ b∈t,(s.filter λa=>(I a).Meets (K b) ∧ (K b).hi < (I a).hi).card:=by
  simp only [card_filter]
  exact sum_comm
 rw [sum_congr rfl yJ,sum_add_distrib,bC]
 have e1:∑ a∈s,(t.filter λb=>(I a).Meets (K b) ∧ (I a).hi≤(K b).hi).card≤
   ∑ a∈s,1:=a0 h1
 have e2:∑ b∈t,(s.filter λa=>(I a).Meets (K b) ∧ (K b).hi < (I a).hi).card≤
   ∑ b∈t,1:=a0 h2
 simp only [sum_const,smul_eq_mul,mul_one] at e1 e2;omega
theorem l4 {α β:Type*} [LinearOrder β] {s:Finset α} {t:Finset β}
    {I:α→LIPart1} {K:β→LIPart1}
    (hI :∀a∈s,∀a' ∈s,a≠a' →¬ (I a).Meets (I a'))
    (hK :∀b∈t,∀b' ∈t,b < b' →(K b).Precedes (K b')) {b:β} (hb:b∈t) :
    (s.filter λa=>(I a).Meets (K b) ∧∃b' ∈t,b' ≠b ∧ (I a).Meets (K b')).card≤2:=by
  classical
  have kD:(s.filter λa=>(I a).Meets (K b) ∧∃b' ∈t,b' ≠b ∧ (I a).Meets (K b'))⊆
      (s.filter λa=>(K b).hi∈I a)∪(s.filter λa=>(K b).lo∈I a):=by
    intro a ha
    rw [mem_filter] at ha
    obtain ⟨has,hm,b',hb',hne,hm'⟩:=ha
    rw [mem_union,mem_filter,mem_filter]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    ·
      right
      have:=hK b' hb' b hb hlt
      unfold Precedes at this
      refine ⟨has,?_,?_⟩
      · have:=hm'.1; omega
      · exact hm.2
    ·
      left
      have:=hK b hb b' hb' hlt
      unfold Precedes at this
      refine ⟨has,hm.1,?_⟩
      have:=hm'.2; omega
  calc _≤ _:=card_le_card kD
    _ ≤(s.filter λa=>(K b).hi∈I a).card+(s.filter λa=>(K b).lo∈I a).card:=
        card_union_le _ _
    _ ≤1+1:=c5 (l3 hI _) (l3 hI _)
end LIPart1
theorem qL {ι:Type*} (s:Finset ι) {z:ι→ℝ}
  (hz :∀i∈s,0≤ z i) {p:ℝ} (hp0:0 < p) (hp1:p≤1) :
  ∑ i∈s,z i ^ p≤(s.card:ℝ) ^ (1-p)*(∑ i∈s,z i) ^ p:=by
 rcases eq_or_lt_of_le hp1 with rfl | hp1
 ·simp
 have h1p:0 < 1-p:=by linarith
 have hpq:(1/p).HolderConjugate (1/(1-p)):=
  ⟨by field_simp; ring,by positivity,by positivity⟩
 have h:=inner_le_Lp_mul_Lq_of_nonneg s (f:=λi=>z i ^ p) (g:=λ_=>(1:ℝ))
  hpq (λi hi=>a7 (hz i hi) _) (λ_ _=>g2)
 simp only [mul_one,one_rpow,sum_const,nsmul_eq_mul] at h
 have e1 :∀i∈s,(z i ^ p) ^ (1/p)=z i:=λi hi=>by
  rw [← rpow_mul (hz i hi),mul_one_div_cancel hp0.ne',rpow_one]
 rw [sum_congr rfl e1] at h
 have e2:(1:ℝ)/(1/p)=p:=by field_simp
 have e3:(1:ℝ)/(1/(1-p))=1-p:=by field_simp
 rw [e2,e3] at h;linarith [mul_comm ((∑ i∈s,z i) ^ p) ((s.card:ℝ) ^ (1-p))]
variable {𝕜:Type*} [RCLike 𝕜]
theorem yH {ι:Type*} (s:Finset ι) (α z:ι→𝕜) {p p':ℝ}
    (hpp:p.HolderConjugate p') :
    ‖∑ i∈s,α i*z i‖≤
      (∑ i∈s,‖z i‖ ^ p) ^ (1/p)*(∑ i∈s,‖α i‖ ^ p') ^ (1/p'):=by
  have h:=inner_le_Lp_mul_Lq_of_nonneg s (f:=λi=>‖z i‖) (g:=λi=>‖α i‖)
    hpp (λ_ _=>a6 _) (λ_ _=>a6 _)
  calc ‖∑ i∈s,α i*z i‖≤∑ i∈s,‖z i‖*‖α i‖:=by
        refine (c4 _ _).trans (le_of_eq ?_)
        simp only [norm_mul,mul_comm]
    _ ≤ _:=h
theorem norm_sum_mul_le_of_sum_rpow_le_one {ι:Type*} (s:Finset ι) (α z:ι→𝕜) {p p':ℝ}
    (hpp:p.HolderConjugate p') (hα:∑ i∈s,‖α i‖ ^ p' ≤1) :
    ‖∑ i∈s,α i*z i‖≤(∑ i∈s,‖z i‖ ^ p) ^ (1/p):=by
  have hα':(∑ i∈s,‖α i‖ ^ p') ^ (1/p')≤1:=
    rpow_le_one (c0 λ_ _=>a7 (a6 _) _) hα
      hpp.symm.one_div_nonneg
  have h0:0≤(∑ i∈s,‖z i‖ ^ p) ^ (1/p):=
    a7 (c0 λ_ _=>a7 (a6 _) _) _
  calc ‖∑ i∈s,α i*z i‖≤
        (∑ i∈s,‖z i‖ ^ p) ^ (1/p)*(∑ i∈s,‖α i‖ ^ p') ^ (1/p'):=
        yH s α z hpp
    _ ≤(∑ i∈s,‖z i‖ ^ p) ^ (1/p)*1:=a1 hα' h0
    _ =_:=mul_one _
theorem holderConjugate_four:(4:ℝ).HolderConjugate (4/3):=
 ⟨by norm_num,by norm_num,by norm_num⟩
theorem y4:qb.HolderConjugate qg:=
 ⟨by norm_num [qb,qg],by norm_num [qb],by norm_num [qg]⟩
theorem vp {ι:Type*} (s:Finset ι) (α z:ι→𝕜)
    (hα:∑ i∈s,‖α i‖ ^ (4/3:ℝ)≤1) :
    ‖∑ i∈s,α i*z i‖ ^ 4≤∑ i∈s,‖z i‖ ^ 4:=by
  have h:=norm_sum_mul_le_of_sum_rpow_le_one s α z holderConjugate_four hα
  have hs0:0≤∑ i∈s,‖z i‖ ^ (4:ℝ):=
    c0 λ_ _=>a7 (a6 _) _
  have e4 :∀x:ℝ,x ^ (4:ℝ)=x ^ (4:ℕ):=λx=>by
    rw [← rpow_natCast]; norm_num
  calc ‖∑ i∈s,α i*z i‖ ^ 4≤((∑ i∈s,‖z i‖ ^ (4:ℝ)) ^ (1/4:ℝ)) ^ 4:=
        pow_le_pow_left₀ (a6 _) h 4
    _ =∑ i∈s,‖z i‖ ^ (4:ℝ):=by
        rw [← rpow_natCast,← rpow_mul hs0]; norm_num
    _ =∑ i∈s,‖z i‖ ^ 4:=by simp only [e4]
theorem zB {ι κ:Type*} (s:Finset ι) (N:Finset κ) (c P:κ→ι→ℝ)
    {C:ℝ} (hcs :∀n∈N,∑ i∈s,c n i ^ 2≤ C ^ 2) (B:ι→ℝ)
    (hB :∀i∈s,∑ n∈N,P n i ^ 4≤ B i ^ 4) :
    ∑ n∈N,(∑ i∈s,c n i*P n i) ^ 4≤ C ^ 4*(∑ i∈s,B i ^ 2) ^ 2:=by
  have tX :∀n∈N,(∑ i∈s,c n i*P n i) ^ 4≤ C ^ 4*(∑ i∈s,P n i ^ 2) ^ 2:=by
    intro n hn
    have h1:=sum_mul_sq_le_sq_mul_sq s (c n) (P n)
    have h2:(∑ i∈s,c n i*P n i) ^ 2≤ C ^ 2*∑ i∈s,P n i ^ 2:=
      h1.trans (a2 (hcs n hn)
        (c0 λi _=>sq_nonneg _))
    calc (∑ i∈s,c n i*P n i) ^ 4=((∑ i∈s,c n i*P n i) ^ 2) ^ 2:=by ring
      _ ≤(C ^ 2*∑ i∈s,P n i ^ 2) ^ 2:=pow_le_pow_left₀ (sq_nonneg _) h2 2
      _ =C ^ 4*(∑ i∈s,P n i ^ 2) ^ 2:=by ring
  have d1:∑ n∈N,(∑ i∈s,P n i ^ 2) ^ 2≤(∑ i∈s,B i ^ 2) ^ 2:=by
    have expand :∀n∈N,(∑ i∈s,P n i ^ 2) ^ 2 =
        ∑ i∈s,∑ i' ∈s,P n i ^ 2*P n i' ^ 2:=by
      intro n _
      rw [sq,sum_mul_sum]
    rw [sum_congr rfl expand,sum_comm]
    have pU :∀i∈s,∀i' ∈s,∑ n∈N,P n i ^ 2*P n i' ^ 2≤ B i ^ 2*B i' ^ 2:=by
      intro i hi i' hi'
      have hcs':=sum_mul_le_sqrt_mul_sqrt N (λn=>P n i ^ 2) (λn=>P n i' ^ 2)
      have hsq :∀j∈s,√(∑ n∈N,(P n j ^ 2) ^ 2)≤ B j ^ 2:=by
        intro j hj
        rw [sqrt_le_left (sq_nonneg _)]
        calc ∑ n∈N,(P n j ^ 2) ^ 2=∑ n∈N,P n j ^ 4:=by
              refine a9 rfl λn _=>?_; ring
          _ ≤ B j ^ 4:=hB j hj
          _ =(B j ^ 2) ^ 2:=by ring
      exact hcs'.trans (c3 (hsq i hi) (hsq i' hi') (sqrt_nonneg _)
        (sq_nonneg _))
    calc ∑ i∈s,∑ n∈N,∑ i' ∈s,P n i ^ 2*P n i' ^ 2
        = ∑ i∈s,∑ i' ∈s,∑ n∈N,P n i ^ 2*P n i' ^ 2:=by
          refine a9 rfl λi _=>sum_comm
      _ ≤∑ i∈s,∑ i' ∈s,B i ^ 2*B i' ^ 2:=
          a0 λi hi=>a0 λi' hi'=>pU i hi i' hi'
      _ =(∑ i∈s,B i ^ 2) ^ 2:=by rw [sq,sum_mul_sum]
  calc ∑ n∈N,(∑ i∈s,c n i*P n i) ^ 4≤∑ n∈N,C ^ 4*(∑ i∈s,P n i ^ 2) ^ 2:=
        a0 tX
    _ =C ^ 4*∑ n∈N,(∑ i∈s,P n i ^ 2) ^ 2:=by rw [mul_sum]
    _ ≤ C ^ 4*(∑ i∈s,B i ^ 2) ^ 2:=by
        have:0≤ C ^ 4:=by positivity
        exact a1 d1 this
theorem zf {ι κ:Type*} (s:Finset ι) (N:Finset κ)
    (c e:κ→ι→ℝ) (hc0 :∀n∈N,∀i∈s,0≤ c n i) (hc1 :∀n∈N,∀i∈s,c n i≤1)
    (he :∀n∈N,∀i∈s,0≤ e n i)
    (je :∀n∈N,∀i∈s,∀i' ∈s,i≠i' →e n i=0 ∨ e n i' =0) :
    ∑ n∈N,(∑ i∈s,c n i*e n i) ^ 4≤∑ i∈s,∑ n∈N,e n i ^ 4:=by
  classical
  rw [sum_comm]
  refine a0 λn hn=>?_
  by_cases h :∃i₀∈s,e n i₀≠0
  · obtain ⟨i₀,hi₀,hne⟩:=h
    have wP:∑ i∈s,c n i*e n i=c n i₀*e n i₀:=by
      refine sum_eq_single i₀ (λi hi hii=>?_) (λh=>absurd hi₀ h)
      rcases je n hn i hi i₀ hi₀ hii with h0 | h0
      · rw [h0,mul_zero]
      · exact absurd h0 hne
    rw [wP]
    calc (c n i₀*e n i₀) ^ 4≤ e n i₀ ^ 4:=by
          apply pow_le_pow_left₀ (a8 (hc0 n hn i₀ hi₀) (he n hn i₀ hi₀))
          exact mul_le_of_le_one_left (he n hn i₀ hi₀) (hc1 n hn i₀ hi₀)
      _ ≤∑ i∈s,e n i ^ 4:=
          single_le_sum (f:=λi=>e n i ^ 4) (λi _=>by positivity) hi₀
  · push Not at h
    rw [sum_eq_zero λi hi=>by rw [h i hi,mul_zero]]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    exact c0 λi _=>by positivity
theorem qH {ι:Type*} (s:Finset ι) {a z:ι→ℝ}
  (ha :∀i∈s,0≤ a i) (ha':∑ i∈s,a i ^ (4/3:ℝ)≤1) (hz :∀i∈s,0≤ z i)
  {X:ℝ} (hX:0≤ X) (h:∑ i∈s,z i ^ 4≤ X ^ 4):∑ i∈s,a i*z i≤ X:=by
 have hα:∑ i∈s,‖a i‖ ^ (4/3:ℝ)≤1:=by
  refine c8 (le_of_eq (a9 rfl λi hi=>?_)) ha'
  rw [norm_of_nonneg (ha i hi)]
 have h1:=vp s a z hα
 have h2:∑ i∈s,‖z i‖ ^ 4=∑ i∈s,z i ^ 4:=
  a9 rfl λi hi=>by rw [norm_of_nonneg (hz i hi)]
 rw [h2] at h1
 have h3:‖∑ i∈s,a i*z i‖≤ X:=
  le_of_pow_le_pow_left₀ (by norm_num) hX (h1.trans h)
 exact (le_abs_self _).trans (by rwa [← norm_eq_abs])
theorem wl {α β:Type*} (s:Finset α) (t:Finset β) (r:α→β→Prop)
  [∀a b,Decidable (r a b)] :
  ∑ a∈s,(t.filter λb=>r a b).card=∑ b∈t,(s.filter λa=>r a b).card:=by
 simp only [card_filter]
 exact sum_comm
theorem LIPart1.sum_card_filter_meets_le' {α β:Type*} [LinearOrder α] [LinearOrder β]
  {s:Finset α} {t:Finset β} {I:α→LIPart1} {K:β→LIPart1}
  (hI :∀a∈s,∀a' ∈s,a < a' →(I a).Precedes (I a'))
  (hK :∀b∈t,∀b' ∈t,b < b' →(K b).Precedes (K b')) :
  ∑ b∈t,(s.filter λa=>(I a).Meets (K b)).card≤ s.card+t.card:=by
 classical
 rw [← wl s t (λa b=>(I a).Meets (K b))]
 exact LIPart1.sum_card_filter_meets_le hI hK
end NAPart1.CN
end
section
open Filter Topology Finset
namespace NAPart1.CN
variable {𝕜:Type*} [RCLike 𝕜] (S:Setup)
theorem yb (strong:Bool) {B:q7 𝕜} {n:ℕ} (hB:B.Valid S n)
  (y:SP 𝕜 S):zj strong B.record.root*B.eval S n y≤‖y‖:=by
 have h:=ql S strong {n} (λ_=>B)
  (λn' hn'=>by rw [mem_singleton.1 hn']; exact hB) (λ_ _ _ _ _ _=>rfl) y
 rw [sum_singleton,yx] at h
 exact le_of_pow_le_pow_left₀ (by norm_num) (a6 _) h
theorem q7.eval_nonneg (B:q7 𝕜) (n:ℕ) (y:SP 𝕜 S):0≤ B.eval S n y:=
 a8 (qj _ _) (a6 _)
theorem qo.wn1 (F:qo 𝕜) (n:ℕ):0≤ F.weight n:=by
 unfold qo.weight; split_ifs; exacts [qF _,w3 _]
theorem qo.weight_eq (F:qo 𝕜) (n:ℕ) :
  F.weight n=zj F.strong (F.record n).root:=rfl
theorem qo.blockSup_nonneg (F:qo 𝕜) (n:ℕ) (y:SP 𝕜 S) :
  0≤ F.blockSup S n y:=
 iSup_nonneg λB=>a8 (F.wn1 n) (B.1.eval_nonneg S n y)
theorem qo.blockSup_bddAbove (F:qo 𝕜) (n:ℕ) (y:SP 𝕜 S) :
  BddAbove (Set.range λB:{B:q7 𝕜 // B.Valid S n ∧ B.record=F.record n ∧
   B.blk=F.blk n}=>F.weight n*B.1.eval S n y):=by
 refine ⟨‖y‖,?_⟩
 rintro _ ⟨B,rfl⟩
 have:=yb S F.strong B.2.1 y
 rw [B.2.2.1] at this
 exact this
theorem qo.le_blockSup (F:qo 𝕜) {n:ℕ} {B:q7 𝕜} (hB:B.Valid S n)
  (hr:B.record=F.record n) (hb:B.blk=F.blk n) (y:SP 𝕜 S) :
  F.weight n*B.eval S n y≤ F.blockSup S n y:=
 le_ciSup (f:=λB:{B:q7 𝕜 // B.Valid S n ∧ B.record=F.record n ∧
   B.blk=F.blk n}=>F.weight n*B.1.eval S n y) (F.blockSup_bddAbove S n y)
  ⟨B,hB,hr,hb⟩
theorem kX (n:ℕ) (y:SP 𝕜 S):0≤ zT S n y:=
 iSup_nonneg λB=>a8 (w3 _) (B.1.eval_nonneg S n y)
theorem uf (n:ℕ) (y:SP 𝕜 S) :
  BddAbove (Set.range λB:{B:q7 𝕜 // B.Valid S n}=>
   tL B.1.record.root*B.1.eval S n y):=
 ⟨‖y‖,by rintro _ ⟨B,rfl⟩; exact yb S false B.2 y⟩
theorem ps {n:ℕ} {B:q7 𝕜} (hB:B.Valid S n) (y:SP 𝕜 S) :
  tL B.record.root*B.eval S n y≤ zT S n y:=
 le_ciSup (f:=λB:{B:q7 𝕜 // B.Valid S n}=>tL B.1.record.root*B.1.eval S n y)
  (uf S n y) ⟨B,hB⟩
theorem pt (n:ℕ) (y:SP 𝕜 S):zT S n y≤‖y‖:=
 Real.iSup_le (λB=>yb S false B.2 y) (a6 _)
theorem kk (ρ:RCPart1 𝕜) (k:ℕ) (y:SP 𝕜 S) :
  0≤ q4 S ρ k y:=
 iSup_nonneg λB=>a8 (qF _) (B.1.eval_nonneg S _ y)
theorem vJ (ρ:RCPart1 𝕜) (k:ℕ) (y:SP 𝕜 S) :
  BddAbove (Set.range λB:{B:q7 𝕜 // B.Valid S (ρ.label S k) ∧ B.record=ρ ∧
   B.blk=k}=>sL ρ.root*B.1.eval S (ρ.label S k) y):=by
 refine ⟨‖y‖,?_⟩
 rintro _ ⟨B,rfl⟩
 have:=yb S true B.2.1 y
 rw [B.2.2.1] at this
 exact this
theorem w6 {ρ:RCPart1 𝕜} (hρ:ρ.Valid S (V 𝕜 S))
  (y:SP 𝕜 S) :
  ∑ k∈range ρ.root,q4 S ρ k y ^ 4≤‖y‖ ^ 4:=by
 refine y3 (T:=q7 𝕜) (range ρ.root)
  (λk (B:q7 𝕜)=>B.Valid S (ρ.label S k) ∧ B.record=ρ ∧ B.blk=k)
  (λk (B:q7 𝕜)=>sL ρ.root*B.eval S (ρ.label S k) y)
  (λk B=>a8 (qF _) (B.eval_nonneg S _ y)) (by positivity) ?_
 intro A' hA' B hB
 have ml:Set.InjOn (ρ.label S) A':=by
  intro k hk k' hk' h
  exact hρ.label_strictMonoOn.injOn (mem_range.1 (hA' hk))
   (mem_range.1 (hA' hk')) h
 have h:=ye S true A' (ρ.label S) ml B
  (λk hk=>(hB k hk).1)
  (λ_ k hk k' hk' _=>by rw [(hB k hk).2.1,(hB k' hk').2.1]) y
 refine (a9 rfl λk hk=>?_).trans_le h
 rw [yx,(hB k hk).2.1];rfl
theorem kY (K:ℕ) (y:SP 𝕜 S):0≤ wB S K y:=
 iSup_nonneg λ_=>a7 (c0 λ_ _=>by positivity) _
theorem z0 {ρ:RCPart1 𝕜} (hρ:ρ.Valid S (V 𝕜 S)) (y:SP 𝕜 S) :
    (∑ k∈range ρ.root,q4 S ρ k y ^ 4) ^ (1/4:ℝ)≤‖y‖:=by
  have h:=w6 S hρ y
  have h0:0≤∑ k∈range ρ.root,q4 S ρ k y ^ 4:=
    c0 λ_ _=>by positivity
  calc (∑ k∈range ρ.root,q4 S ρ k y ^ 4) ^ (1/4:ℝ)
      ≤(‖y‖ ^ 4) ^ (1/4:ℝ):=c2 h0 h (by norm_num)
    _ =‖y‖:=by
        rw [← rpow_natCast,← rpow_mul (norm_nonneg _)]; norm_num
theorem ug (K:ℕ) (y:SP 𝕜 S) :
  BddAbove (Set.range λρ:{ρ:RCPart1 𝕜 // ρ.Valid S (V 𝕜 S) ∧ ρ.root=K}=>
   (∑ k∈range K,q4 S ρ.1 k y ^ 4) ^ (1/4:ℝ)):=by
 refine ⟨‖y‖,?_⟩
 rintro _ ⟨ρ,rfl⟩
 have:=z0 S ρ.2.1 y
 rw [ρ.2.2] at this
 exact this
theorem pu {ρ:RCPart1 𝕜} (hρ:ρ.Valid S (V 𝕜 S)) (y:SP 𝕜 S) :
  (∑ k∈range ρ.root,q4 S ρ k y ^ 4) ^ (1/4:ℝ)≤
   wB S ρ.root y:=
 le_ciSup (f:=λρ':{ρ':RCPart1 𝕜 // ρ'.Valid S (V 𝕜 S) ∧ ρ'.root=ρ.root}=>
   (∑ k∈range ρ.root,q4 S ρ'.1 k y ^ 4) ^ (1/4:ℝ))
  (ug S ρ.root y) ⟨ρ,hρ,rfl⟩
theorem pv (K:ℕ) (y:SP 𝕜 S):wB S K y≤‖y‖:=
 Real.iSup_le (λρ=>by
  have:=z0 S ρ.2.1 y
  rw [ρ.2.2] at this
  exact this) (a6 _)
theorem jL {ρ:RCPart1 𝕜} {k:ℕ} {B:q7 𝕜}
  (hB:B.Valid S (ρ.label S k)) (hr:B.record=ρ) (hb:B.blk=k) (y:SP 𝕜 S) :
  sL ρ.root*B.eval S (ρ.label S k) y≤ q4 S ρ k y:=
 le_ciSup (f:=λB:{B:q7 𝕜 // B.Valid S (ρ.label S k) ∧ B.record=ρ ∧
   B.blk=k}=>sL ρ.root*B.1.eval S (ρ.label S k) y)
  (vJ S ρ k y) ⟨B,hB,hr,hb⟩
theorem wR {F:qo 𝕜} (hF:F.Valid S) {n:ℕ} (hn:n∈F.A)
  (hs:F.strong=true) (y:SP 𝕜 S) :
  F.blockSup S n y≤ q4 S (F.record n) (F.blk n) y:=by
 have pB:=hF.label_eq n hn
 refine Real.iSup_le (λB=>?_) (kk S _ _ y)
 have hB:B.1.Valid S ((F.record n).label S (F.blk n)):=by rw [pB]; exact B.2.1
 have hw:F.weight n=sL (F.record n).root:=by simp [qo.weight,hs]
 have:=jL S hB B.2.2.1 B.2.2.2 y
 rw [pB] at this;rw [hw]
 exact this
theorem zH {F:qo 𝕜} (hF:F.Valid S)
    (hs:F.strong=true) {N:Finset ℕ} (hN:N⊆F.A) {K:ℕ}
    (hK :∀n∈N,(F.record n).root=K) (y:SP 𝕜 S) :
    ∑ n∈N,F.blockSup S n y ^ 4≤ wB S K y ^ 4:=by
  classical
  rcases N.eq_empty_or_nonempty with rfl | ⟨n₀,hn₀⟩
  · simp only [sum_empty]; positivity
  set ρ:=F.record n₀ with hρdef
  have hρ:ρ.Valid S (V 𝕜 S):=hF.record_valid n₀ (hN hn₀)
  have pV :∀n∈N,F.record n=ρ:=λn hn=>
    hF.strong_rule hs n (hN hn) n₀ (hN hn₀) (by rw [hK n hn,hK n₀ hn₀])
  have zM:ρ.root=K:=hK n₀ hn₀
  have ml:Set.InjOn F.blk N:=by
    intro n hn n' hn' h
    have e1:=hF.label_eq n (hN hn)
    have e2:=hF.label_eq n' (hN hn')
    rw [pV n hn] at e1;rw [pV n' hn',← h] at e2;rw [← e1,← e2]
  have mH :∀n∈N,F.blk n∈range ρ.root:=λn hn=>by
    have:=hF.blk_lt n (hN hn)
    rw [pV n hn] at this
    exact mem_range.2 this
  calc ∑ n∈N,F.blockSup S n y ^ 4≤∑ n∈N,q4 S ρ (F.blk n) y ^ 4:=by
        refine a0 λn hn=>pow_le_pow_left₀ (F.blockSup_nonneg S n y) ?_ 4
        have:=wR S hF (hN hn) hs y
        rw [pV n hn] at this
        exact this
    _ =∑ k∈N.image F.blk,q4 S ρ k y ^ 4:=
        (sum_image (f:=λk=>q4 S ρ k y ^ 4) ml).symm
    _ ≤∑ k∈range ρ.root,q4 S ρ k y ^ 4:=by
        refine a3 ?_ λ_ _ _=>by positivity
        intro k hk
        obtain ⟨n,hn,rfl⟩:=mem_image.1 hk
        exact mH n hn
    _ ≤ wB S K y ^ 4:=by
        have h1:=pu S hρ y
        rw [← zM]
        have h0:0≤∑ k∈range ρ.root,q4 S ρ k y ^ 4:=
          c0 λ_ _=>by positivity
        calc ∑ k∈range ρ.root,q4 S ρ k y ^ 4
            = ((∑ k∈range ρ.root,q4 S ρ k y ^ 4) ^ (1/4:ℝ)) ^ 4:=by
              rw [← rpow_natCast,← rpow_mul h0]; norm_num
          _ ≤ wB S ρ.root y ^ 4:=pow_le_pow_left₀ (a7 h0 _) h1 4
theorem wp (F:qo 𝕜) {n K₀:ℕ} (hK₀:1≤ K₀)
    (h:¬ (F.strong=true ∧ K₀ < (F.record n).root)) (y:SP 𝕜 S) :
    F.blockSup S n y≤(K₀:ℝ) ^ (1/4:ℝ)*zT S n y:=by
  have hK₀':(1:ℝ)≤(K₀:ℝ) ^ (1/4:ℝ):=
    one_le_rpow (by exact_mod_cast hK₀) (by norm_num)
  refine Real.iSup_le (λB=>?_)
    (a8 (c8 g2 hK₀') (kX S n y))
  have hw:=ps S B.2.1 y
  rw [B.2.2.1] at hw
  have hev:=B.1.eval_nonneg S n y
  have htl:=w3 (F.record n).root
  have ty:F.weight n≤(K₀:ℝ) ^ (1/4:ℝ)*tL (F.record n).root:=by
    unfold qo.weight
    by_cases hs:F.strong=true
    · rw [ite_eq_leftPart1 hs]
      have hK:(F.record n).root≤ K₀:=by
        by_contra hc; exact h ⟨hs,by omega⟩
      rw [tC]
      exact a2 (c2 (Nat.cast_nonneg _)
        (by exact_mod_cast hK) (by norm_num)) htl
    · rw [ite_eq_rightPart1 hs]
      exact le_mul_of_one_le_left htl hK₀'
  calc F.weight n*B.1.eval S n y≤(K₀:ℝ) ^ (1/4:ℝ)*tL (F.record n).root *
        B.1.eval S n y:=a2 ty hev
    _ =(K₀:ℝ) ^ (1/4:ℝ)*(tL (F.record n).root*B.1.eval S n y):=by ring
    _ ≤(K₀:ℝ) ^ (1/4:ℝ)*zT S n y:=
        a1 hw (c8 g2 hK₀')
theorem exists_subseq_tendsto_pi (f:ℕ→ℕ→ℝ) (hf :∀i k,f i k∈Set.Icc (0:ℝ) 1) :
  ∃φ:ℕ→ℕ,g7 φ ∧∃l:ℕ→ℝ,
   ∀k,Tendsto (λi=>f (φ i) k) atTop (𝓝 (l k)):=by
 have hc:IsCompact (Set.pi Set.univ λ_:ℕ=>Set.Icc (0:ℝ) 1):=
  isCompact_univ_pi λ_=>isCompact_Icc
 obtain ⟨l,-,φ,hφ,vX⟩:=hc.tendsto_subseq (x:=f) λi=>by
  simp only [Set.mem_pi,Set.mem_univ,true_implies]
  exact λk=>hf i k
 refine ⟨φ,hφ,l,λk=>?_⟩
 exact (tendsto_pi_nhds.1 vX) k
theorem j7 {ι:Type*} [DecidableEq ι] (g:ℕ→ι→ℝ)
  (hg :∀j k,0≤ g j k) {η:ℝ}
  (mF :∀U:Finset ι,∀ᶠ j in atTop,∑ k∈U,g j k < η)
  (pW :∀j,∃F:Finset ι,∀t:Finset ι,Disjoint t F→∑ k∈t,g j k < η)
  (m i₀:ℕ) :
  ∃ψ:Fin m→ℕ,g7 ψ ∧ (∀i,i₀≤ψ i) ∧∃E:Fin m→Finset ι,
   (∀i i',i≠i' →Disjoint (E i) (E i')) ∧
   ∀i (t:Finset ι),Disjoint t (E i)→∑ k∈t,g (ψ i) k < 2*η:=by
 have key :∀(j':ℕ) (U:Finset ι),∃j:ℕ,∃F:Finset ι,j' < j ∧
   ∑ k∈U,g j k < η ∧∀t:Finset ι,Disjoint t F→∑ k∈t,g j k < η:=by
  intro j' U
  obtain ⟨j,hj1,hj2⟩:=((mF U).and (eventually_gt_atTop j')).exists
  obtain ⟨F,hF⟩:=pW j
  exact ⟨j,F,hj2,hj1,hF⟩
 choose J Fj hJ using key
 let st:ℕ→ℕ×Finset ι:=λn=>Nat.rec (motive:=λ_=>ℕ×Finset ι) (i₀,∅)
  (λ_ p=>(J p.1 p.2,p.2∪Fj p.1 p.2)) n
 have st_succ :∀n,st (n+1)=(J (st n).1 (st n).2,(st n).2∪Fj (st n).1 (st n).2):=
  λn=>rfl
 have st_zero:st 0=(i₀,∅):=rfl
 have hlt :∀n,(st n).1 < (st (n+1)).1:=λn=>by
  rw [st_succ]; exact (hJ _ _).1
 have hge :∀n,i₀≤(st n).1:=by
  intro n
  induction n with
  | zero=>rw [st_zero]
  | succ n ih=>exact c8 ih (hlt n).le
 have mI :∀n n',n≤ n' →(st n).2⊆(st n').2:=by
  intro n n' h
  induction h with
  | refl=>exact subset_rfl
  | step _ ih=>exact ih.trans (by rw [st_succ]; exact subset_union_left)
 let Ψ:ℕ→ℕ:=λn=>(st (n+1)).1
 have hΨ:g7 Ψ:=strictMono_nat_of_lt_succ λn=>hlt (n+1)
 let E:ℕ→Finset ι:=λn=>Fj (st n).1 (st n).2 \ (st n).2
 refine ⟨λi=>Ψ i.1,λi i' h=>hΨ h,λi=>c8 (hge _) (hlt i.1).le,
  λi=>E i.1,?_,?_⟩
 ·
  have hd :∀n n',n < n' →Disjoint (E n) (E n'):=by
   intro n n' h
   rw [disjoint_left]
   intro k hk hk'
   have h1:k∈(st n').2:=by
    apply mI (n+1) n' h
    rw [st_succ]
    exact mem_union_right _ (mem_sdiff.1 hk).1
   exact (mem_sdiff.1 hk').2 h1
  intro i i' hne
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with h | h
  ·exact hd _ _ h
  ·exact (hd _ _ h).symm
 ·
  intro i t ht
  classical
  set n:=i.1
  have hΨn:Ψ n=J (st n).1 (st n).2:=by simp only [Ψ,st_succ]
  rw [← sum_filter_add_sum_filter_not t (λk=>k∈(st n).2)]
  have h1:∑ k∈t.filter (λk=>k∈(st n).2),g (Ψ n) k < η:=by
   refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (t:=(st n).2) ?_
    λ_ _ _=>hg _ _) ?_
   ·exact λk hk=>(mem_filter.1 hk).2
   ·rw [hΨn]; exact (hJ _ _).2.1
  have h2:∑ k∈t.filter (λk=>k∉(st n).2),g (Ψ n) k < η:=by
   rw [hΨn]
   refine (hJ _ _).2.2 _ ?_
   rw [disjoint_left]
   intro k hk hkF
   obtain ⟨hkt,hkU⟩:=mem_filter.1 hk
   exact disjoint_left.1 ht hkt (mem_sdiff.2 ⟨hkF,hkU⟩)
  show ∑ k∈t.filter (λk=>k∈(st n).2),g (Ψ n) k +
   ∑ k∈t.filter (λk=>k∉(st n).2),g (Ψ n) k < 2*η
  linarith
theorem z1 {f:ℕ→ℕ→ℝ} {l:ℕ→ℝ}
  (hl :∀k,Tendsto (λi=>f i k) atTop (𝓝 (l k)))
  (hf :∀i (U:Finset ℕ),∑ k∈U,f i k ^ 4≤1) (U:Finset ℕ) :
  ∑ k∈U,l k ^ 4≤1:=by
 have h:Tendsto (λi=>∑ k∈U,f i k ^ 4) atTop (𝓝 (∑ k∈U,l k ^ 4)):=
  tendsto_finsetSum U λk _=>(hl k).pow 4
 exact le_of_tendsto' h λi=>hf i U
theorem wq (x:ℕ→SP 𝕜 S) (hx :∀i,‖x i‖≤1) :
    ∃φ:ℕ→ℕ,g7 φ ∧∃P:ℕ→ℕ,∀m,qm S.t₀ m→
      qy m+S.t₀+m ^ 10 < P m ∧
      ∀i₀:ℕ,∃ψ:Fin m→ℕ,g7 ψ ∧ (∀i,i₀≤ψ i) ∧
        qG S m (P m) (λi=>x (φ (ψ i))):=by
  classical
  have hR :∀y:SP 𝕜 S,‖y‖≤1→∀K,wB S K y∈Set.Icc (0:ℝ) 1:=
    λy hy K=>⟨kY S K y,(pv S K y).trans hy⟩
  have hW :∀y:SP 𝕜 S,‖y‖≤1→∀n,zT S n y∈Set.Icc (0:ℝ) 1:=
    λy hy n=>⟨kX S n y,(pt S n y).trans hy⟩
  obtain ⟨φ₁,hφ₁,l₁,hl₁⟩:=exists_subseq_tendsto_pi (λi K=>wB S K (x i))
    λi K=>hR _ (hx i) K
  obtain ⟨φ₂,hφ₂,l₂,hl₂⟩:=exists_subseq_tendsto_pi (λi n=>zT S n (x (φ₁ i)))
    λi n=>hW _ (hx _) n
  set φ:ℕ→ℕ:=φ₁ ∘ φ₂ with hφ
  have hL₁ :∀K,Tendsto (λi=>wB S K (x (φ i))) atTop (𝓝 (l₁ K)):=
    λK=>(hl₁ K).comp hφ₂.tendsto_atTop
  have hL₂ :∀n,Tendsto (λi=>zT S n (x (φ i))) atTop (𝓝 (l₂ n)):=hl₂
  have hy4 :∀i,‖x i‖ ^ 4≤1:=λi=>pow_le_one₀ (a6 _) (hx i)
  have hs₁:Summable λK=>l₁ K ^ 4:=
    summable_of_sum_le (λK=>by positivity) λU=>
      z1 hL₁ (λi U=>(zA S U _).trans (hy4 _)) U
  have hs₂:Summable λn=>l₂ n ^ 4:=
    summable_of_sum_le (λn=>by positivity) λU=>
      z1 hL₂ (λi U=>(zz S U _).trans (hy4 _)) U
  refine ⟨φ,hφ₁.comp hφ₂,?_⟩
  have main :∀m,∃P:ℕ,qm S.t₀ m→qy m+S.t₀+m ^ 10 < P ∧
      ∀i₀:ℕ,∃ψ:Fin m→ℕ,g7 ψ ∧ (∀i,i₀≤ψ i) ∧
        qG S m P (λi=>x (φ (ψ i))):=by
    intro m
    set δ:ℝ:=DN m ^ (-(1/2:ℝ)) with hδ
    have hδ0:0 < δ:=rpow_pos_of_pos (qz m) _
    set η:ℝ:=δ ^ 4/4 with hη
    have hη0:0 < η:=by positivity
    obtain ⟨s₁,hs₁'⟩:=hs₁.vanishing (Iio_mem_nhds (show (0:ℝ) < η/4 by positivity))
    set K₀:ℕ:=s₁.sup id+1 with hK₀
    have hK₀1:1≤ K₀:=Nat.le_add_left 1 _
    have hK₀s :∀K,K₀ < K→K∉s₁:=λK hK hKs=>by
      have:=le_sup (f:=id) hKs
      simp only [id] at this;omega
    obtain ⟨s₂,hs₂'⟩:=(hs₂.mul_left (K₀:ℝ)).vanishing
      (Iio_mem_nhds (show (0:ℝ) < η/4 by positivity))
    set N:ℕ:=s₂.sup id with hN
    set P:ℕ:=qy m+S.t₀+m ^ 10+qy N+1 with hP
    have hPs :∀n,P < qy n→n∉s₂:=λn hn hns=>by
      have h1:n≤ N:=le_sup (f:=id) hns
      have h2:=wz h1
      omega
    refine ⟨P,λ_=>⟨by omega,λi₀=>?_⟩⟩
    have hK4:((K₀:ℝ) ^ (1/4:ℝ)) ^ 4=K₀:=by
      rw [← rpow_natCast,← rpow_mul (Nat.cast_nonneg _)]; norm_num
    let c:SP 𝕜 S→ℕ⊕ℕ→ℝ:=λy=>Sum.elim
      (λK=> if K₀ < K then wB S K y else 0)
      (λn=> if P < qy n then (K₀:ℝ) ^ (1/4:ℝ)*zT S n y else 0)
    let cl:ℕ⊕ℕ→ℝ:=Sum.elim (λK=> if K₀ < K then l₁ K else 0)
      (λn=> if P < qy n then (K₀:ℝ) ^ (1/4:ℝ)*l₂ n else 0)
    let g:ℕ→ℕ⊕ℕ→ℝ:=λj k=>c (x (φ j)) k ^ 4
    have hg0 :∀j k,0≤ g j k:=λj k=>by positivity
    have bc :∀k,Tendsto (λj=>g j k) atTop (𝓝 (cl k ^ 4)):=by
      intro k
      refine Tendsto.pow ?_ 4
      rcases k with K | n
      · simp only [c,cl,Sum.elim_inl]
        split_ifs
        · exact hL₁ K
        · exact tendsto_const_nhds
      · simp only [c,cl,Sum.elim_inr]
        split_ifs
        · exact (hL₂ n).const_mul _
        · exact tendsto_const_nhds
    have hcl :∀U:Finset (ℕ⊕ℕ),∑ k∈U,cl k ^ 4 < η:=by
      intro U
      rw [sum_sum_eq_sum_toLeft_add_sum_toRight]
      have h1:∑ K∈U.toLeft,cl (Sum.inl K) ^ 4 < η/4:=by
        have e:∑ K∈U.toLeft,cl (Sum.inl K) ^ 4 =
            ∑ K∈U.toLeft.filter (λK=>K₀ < K),l₁ K ^ 4:=by
          rw [sum_filter]
          refine a9 rfl λK _=>?_
          simp only [cl,Sum.elim_inl]
          split_ifs <;> simp
        rw [e]
        refine Set.mem_Iio.1 (hs₁' _ ?_)
        rw [disjoint_left]
        intro K hK
        exact hK₀s K (mem_filter.1 hK).2
      have h2:∑ n∈U.toRight,cl (Sum.inr n) ^ 4 < η/4:=by
        have e:∑ n∈U.toRight,cl (Sum.inr n) ^ 4 =
            ∑ n∈U.toRight.filter (λn=>P < qy n),(K₀:ℝ)*l₂ n ^ 4:=by
          rw [sum_filter]
          refine a9 rfl λn _=>?_
          simp only [cl,Sum.elim_inr]
          split_ifs
          · rw [mul_pow,hK4]
          · simp
        rw [e]
        refine Set.mem_Iio.1 (hs₂' _ ?_)
        rw [disjoint_left]
        intro n hn
        exact hPs n (mem_filter.1 hn).2
      linarith
    have mF :∀U:Finset (ℕ⊕ℕ),∀ᶠ j in atTop,∑ k∈U,g j k < η:=by
      intro U
      have h:=tendsto_finsetSum U λk _=>bc k
      exact (h.eventually (Iio_mem_nhds (hcl U))).mono λj hj=>hj
    have pW :∀j,∃F:Finset (ℕ⊕ℕ),∀t:Finset (ℕ⊕ℕ),Disjoint t F→
        ∑ k∈t,g j k < η:=by
      intro j
      have wP:Summable (g j):=by
        refine summable_of_sum_le (c:=1+K₀) (λk=>hg0 j k) λU=>?_
        rw [sum_sum_eq_sum_toLeft_add_sum_toRight]
        have h1:∑ K∈U.toLeft,g j (Sum.inl K)≤1:=by
          refine c8 (a0 λK _=>?_)
            ((zA S U.toLeft (x (φ j))).trans (hy4 _))
          simp only [g,c,Sum.elim_inl]
          split_ifs
          · exact le_rfl
          · have:=kY S K (x (φ j))
            simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow];positivity
        have h2:∑ n∈U.toRight,g j (Sum.inr n)≤ K₀:=by
          calc ∑ n∈U.toRight,g j (Sum.inr n)
              ≤∑ n∈U.toRight,(K₀:ℝ)*zT S n (x (φ j)) ^ 4:=by
                refine a0 λn _=>?_
                simp only [g,c,Sum.elim_inr]
                split_ifs
                · rw [mul_pow,hK4]
                · simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
                  positivity
            _ =K₀*∑ n∈U.toRight,zT S n (x (φ j)) ^ 4:=by rw [mul_sum]
            _ ≤ K₀*1:=a1
                ((zz S _ _).trans (hy4 _)) (Nat.cast_nonneg _)
            _ =K₀:=mul_one _
        linarith
      obtain ⟨F,hF⟩:=wP.vanishing (Iio_mem_nhds hη0)
      exact ⟨F,λt ht=>Set.mem_Iio.1 (hF t ht)⟩
    obtain ⟨ψ,hψ,hψi₀,E,hEdisj,hE⟩:=j7 g hg0 mF pW m i₀
    refine ⟨ψ,hψ,hψi₀,?_⟩
    intro F hF
    let coord:ℕ→ℕ⊕ℕ:=λn=>
      if F.strong=true ∧ K₀ < (F.record n).root then Sum.inl (F.record n).root else Sum.inr n
    let y:Fin m→SP 𝕜 S:=λi=>x (φ (ψ i))
    refine ⟨λi n=> if coord n∈E i then 0 else F.blockSup S n (y i),
      λi n=> if coord n∈E i then F.blockSup S n (y i) else 0,?_,?_,?_,?_,?_⟩
    · intro i n
      simp only
      constructor <;> split_ifs <;> first | exact le_rfl | exact F.blockSup_nonneg S n _
    · intro i n _ _
      simp only
      split_ifs <;> simp [y]
    · intro i
      obtain ⟨A',hA'⟩ :∃A',A' =F.A.filter (λn=>P < qy n):=⟨_,rfl⟩
      obtain ⟨N',hN'⟩ :∃N',N' =A'.filter (λn=>coord n∉E i):=⟨_,rfl⟩
      have e1:∑ n∈A',(if coord n∈E i then 0 else F.blockSup S n (y i)) ^ 4 =
          ∑ n∈N',F.blockSup S n (y i) ^ 4:=by
        rw [hN',sum_filter]
        refine a9 rfl λn _=>?_
        split_ifs <;> simp
      rw [← hA',e1,← sum_fiberwise_of_maps_to (g:=coord) (t:=N'.image coord)
        (λn hn=>mem_image_of_mem coord hn)]
      have tP :∀k∈N'.image coord,
          ∑ n∈N'.filter (λn=>coord n=k),F.blockSup S n (y i) ^ 4≤ g (ψ i) k:=by
        intro k hk
        obtain ⟨n₀,hn₀,rfl⟩:=mem_image.1 hk
        have hn₀A':n₀∈A':=by rw [hN'] at hn₀; exact (mem_filter.1 hn₀).1
        have hn₀P:P < qy n₀:=by rw [hA'] at hn₀A'; exact (mem_filter.1 hn₀A').2
        have bx :∀k',N'.filter (λn=>coord n=k')⊆F.A:=λk' n hn=>by
          have h1:=(mem_filter.1 hn).1
          rw [hN',hA'] at h1
          exact (mem_filter.1 (mem_filter.1 h1).1).1
        by_cases hc:F.strong=true ∧ K₀ < (F.record n₀).root
        ·
          have pn:coord n₀=Sum.inl (F.record n₀).root:=ite_eq_leftPart1 hc
          rw [pn]
          have hK :∀n∈N'.filter (λn=>coord n=Sum.inl (F.record n₀).root),
              (F.record n).root=(F.record n₀).root:=by
            intro n hn
            have h:=(mem_filter.1 hn).2
            simp only [coord] at h
            split_ifs at h with h'
            · exact Sum.inl_injective h
          refine (zH S hF hc.1 (bx _) hK _).trans ?_
          simp only [g,c,Sum.elim_inl,ite_eq_leftPart1 hc.2]
          exact le_rfl
        ·
          have pn:coord n₀=Sum.inr n₀:=ite_eq_rightPart1 hc
          rw [pn]
          have d3:N'.filter (λn=>coord n=Sum.inr n₀)={n₀}:=by
            ext n
            simp only [mem_filter,mem_singleton]
            constructor
            · rintro ⟨_,h⟩
              simp only [coord] at h
              split_ifs at h
              exact Sum.inr_injective h
            · rintro rfl
              exact ⟨hn₀,pn⟩
          rw [d3,sum_singleton];simp only [g,c,Sum.elim_inr,ite_eq_leftPart1 hn₀P]
          have h1:=wp S F hK₀1 hc (y i)
          calc F.blockSup S n₀ (y i) ^ 4≤((K₀:ℝ) ^ (1/4:ℝ)*zT S n₀ (y i)) ^ 4:=
                pow_le_pow_left₀ (F.blockSup_nonneg S n₀ _) h1 4
            _ =_:=rfl
      have je:Disjoint (N'.image coord) (E i):=by
        rw [disjoint_left]
        intro k hk hkE
        obtain ⟨n,hn,rfl⟩:=mem_image.1 hk
        rw [hN'] at hn
        exact (mem_filter.1 hn).2 hkE
      calc ∑ k∈N'.image coord,∑ n∈N'.filter (λn=>coord n=k),
            F.blockSup S n (y i) ^ 4≤∑ k∈N'.image coord,g (ψ i) k:=
            a0 tP
        _ ≤2*η:=(hE i _ je).le
        _ ≤δ ^ 4:=by rw [hη]; linarith [pow_pos hδ0 4]
    · intro i
      calc ∑ n∈F.A.filter (λn=>P < qy n),
            (if coord n∈E i then F.blockSup S n (y i) else 0) ^ 4
          ≤∑ n∈F.A,F.blockSup S n (y i) ^ 4:=by
            refine (a0 λn _=>?_).trans
              (a3 (c1 _ _)
                λ_ _ _=>by positivity)
            split_ifs
            · exact le_rfl
            · have:=F.blockSup_nonneg S n (y i)
              simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow];positivity
        _ ≤‖y i‖ ^ 4:=zk S hF _
        _ ≤1:=hy4 _
    · intro i i' hii' n
      by_cases h:coord n∈E i
      · right
        have:coord n∉E i':=disjoint_left.1 (hEdisj i i' hii') h
        simp only [this,ite_false]
      · left
        simp only [h,ite_false]
  choose P hP using main
  exact ⟨P,λm hm=>hP m hm⟩
end NAPart1.CN
end
section
open Finset
namespace NAPart1.CN
variable {𝕜:Type*} [RCLike 𝕜] (S:Setup)
structure SuccFamilyPart1 {κ:Type*} [LinearOrder κ] (H:Finset κ) (x:κ→ℕ→₀ 𝕜)
  (K:κ→LIPart1):Prop where
 norm_le :∀i∈H,‖ι 𝕜 S (x i)‖≤1
 support :∀i∈H,(x i).support⊆(K i).coords S.t₀
 successive :∀i∈H,∀i' ∈H,i < i' →(K i).Precedes (K i')
variable {S}
theorem EntryPart1.Valid.support_d_subset {e:EntryPart1 𝕜} (he:e.Valid S (V 𝕜 S)) :
  e.d.support⊆e.I.coords S.t₀:=by
 intro j hj
 by_contra h
 exact Finsupp.mem_support_iff.1 hj
  (he.d_apply_eq_zero (λb hb _ hj'=>(q2 S b hb).support_I hj') h)
namespace SuccFamilyPart1
variable {κ:Type*} [LinearOrder κ] {H:Finset κ} {x:κ → ℕ →₀ 𝕜} {K:κ → LIPart1}
theorem mono (hF:SuccFamilyPart1 S H x K) {H':Finset κ} (h:H'⊆H):SuccFamilyPart1 S H' x K:=
 ⟨λi hi=>hF.norm_le i (h hi),λi hi=>hF.support i (h hi),
  λi hi i' hi' hii'=>hF.successive i (h hi) i' (h hi') hii'⟩
theorem nm1 (hF:SuccFamilyPart1 S H x K) {i i':κ} (hi:i∈H) (hi':i' ∈H)
  (hne:i≠i'):¬ (K i).Meets (K i'):=by
 rcases lt_or_gt_of_ne hne with h | h
 ·exact (hF.successive i hi i' hi' h).nm1
 ·exact (hF.successive i' hi' i hi h).nm1'
theorem pair_eq_zero (hF:SuccFamilyPart1 S H x K) {f:ℕ→₀ 𝕜} {J:LIPart1}
  (hf:f.support⊆J.coords S.t₀) {i:κ} (hi:i∈H) (hJ:¬ (K i).Meets J) :
  pair f (x i)=0:=by
 apply qh
 exact disjoint_of_subset_left hf (disjoint_of_subset_right (hF.support i hi)
  (LIPart1.l8 λh=>hJ h.symm))
theorem norm_pair_le_one (hF:SuccFamilyPart1 S H x K) {a:qN 𝕜} (ha:a∈V 𝕜 S) {i:κ}
  (hi:i∈H):‖pair a.f (x i)‖≤1:=
 (qDι ha _).trans (hF.norm_le i hi)
theorem norm_pair_d_le_one (hF:SuccFamilyPart1 S H x K) {e:EntryPart1 𝕜} (he:e.Valid S (V 𝕜 S))
  {i:κ} (hi:i∈H):‖pair e.d (x i)‖≤1:=
 (he.norm_pair_d_le_norm_ι S _).trans (hF.norm_le i hi)
theorem norm_sum_le_card (hF:SuccFamilyPart1 S H x K) {θ:κ→𝕜} (hθ :∀i∈H,‖θ i‖≤1)
    {f:ℕ→₀ 𝕜} {J:LIPart1} (hf:f.support⊆J.coords S.t₀)
    (h1 :∀i∈H,‖pair f (x i)‖≤1) :
    ‖∑ i∈H,θ i*pair f (x i)‖≤((H.filter λi=>(K i).Meets J).card:ℝ):=by
  classical
  calc ‖∑ i∈H,θ i*pair f (x i)‖≤∑ i∈H,‖θ i*pair f (x i)‖:=c4 _ _
    _ ≤∑ i∈H,if (K i).Meets J then (1:ℝ) else 0:=by
        refine a0 λi hi=>?_
        split_ifs with hm
        · rw [norm_mul]
          calc ‖θ i‖*‖pair f (x i)‖≤1*1:=
                c3 (hθ i hi) (h1 i hi) (a6 _) g2
            _ =1:=one_mul 1
        · rw [hF.pair_eq_zero hf hi hm,mul_zero,norm_zero]
    _ =_:=by rw [natCast_card_filter]
theorem norm_sum_le_two (hF:SuccFamilyPart1 S H x K) {θ:κ→𝕜} (hθ :∀i∈H,‖θ i‖≤1)
  {a:qN 𝕜} (ha:a∈V 𝕜 S) (hI:a.I.hi≤ a.I.lo+1) :
  ‖∑ i∈H,θ i*pair a.f (x i)‖≤2:=by
 classical
 refine (hF.norm_sum_le_card hθ (q2 S a ha).support_subset_I
  λi hi=>hF.norm_pair_le_one ha hi).trans ?_
 have:=LIPart1.l1 (s:=H) (I:=K)
  (λi hi i' hi' hne=>hF.nm1 hi hi' hne) a.I
 have h2:(H.filter λi=>(K i).Meets a.I).card≤2:=by omega
 exact_mod_cast h2
end SuccFamilyPart1
section Group
variable {κ:Type*} [LinearOrder κ] {H:Finset κ} {x:κ → ℕ →₀ 𝕜} {K:κ → LIPart1}
theorem k5 (hF:SuccFamilyPart1 S H x K) {θ:κ→𝕜}
    (hθ :∀i∈H,‖θ i‖≤1) {G:GADPart1 𝕜} (hG:G.Valid S (V 𝕜 S)) {ε:ℝ}
    (hε0:0≤ε) (hε :∀l∈G.s,‖G.α l‖≤ε) :
    ‖∑ i∈H,θ i*pair G.f (x i)‖≤
      q3*(2*H.card*ε)+(H.card:ℝ) ^ (1/qb):=by
  classical
  have hch :∀l∈G.s,G.ch l∈V 𝕜 S:=hG.ch_mem
  have ut :∀l∈G.s,(G.ch l).f.support⊆(G.ch l).J.coords S.t₀:=
    λl hl=>(q2 S _ (hch l hl)).ss1
  set M:ℕ→Finset κ:=λl=>H.filter λi=>(K i).Meets (G.ch l).J with hM
  have hy :∀l∈G.s,‖∑ i∈H,θ i*pair (G.ch l).f (x i)‖≤(M l).card:=
    λl hl=>hF.norm_sum_le_card hθ (ut l hl) λi hi=>hF.norm_pair_le_one (hch l hl) hi
  have e1:∑ i∈H,θ i*pair G.f (x i) =
      ((q3:ℝ):𝕜)*∑ l∈G.s,G.α l*∑ i∈H,θ i*pair (G.ch l).f (x i):=by
    simp only [GADPart1.pair_f,mul_sum];rw [sum_comm]
    refine a9 rfl λl _=>a9 rfl λi _=>by ring
  rw [e1,norm_mul,norm_ofReal,abs_of_pos q9,
    ← a5 G.s (λl=>2≤(M l).card)]
  set Cr:=G.s.filter λl=>2≤(M l).card with hCr
  set NC:=G.s.filter λl=>¬ 2≤(M l).card with hNC
  have mX:‖∑ l∈Cr,G.α l*∑ i∈H,θ i*pair (G.ch l).f (x i)‖≤2*H.card*ε:=by
    have vW:∑ l∈Cr,(M l).card≤2*H.card:=by
      rw [show ∑ l∈Cr,(M l).card=∑ i∈H,(Cr.filter λl=>(K i).Meets (G.ch l).J).card
        from wl Cr H (λl i=>(K i).Meets (G.ch l).J)]
      have h2 :∀i∈H,(Cr.filter λl=>(K i).Meets (G.ch l).J).card≤2:=by
        intro i hi
        refine c8 (card_le_card ?_) (LIPart1.l4
          (s:=G.s) (t:=H) (I:=λl=>(G.ch l).J) (K:=K) ?_ hF.successive hi)
        · intro l hl
          obtain ⟨hlCr,hli⟩:=mem_filter.1 hl
          obtain ⟨hlG,hl2⟩:=mem_filter.1 hlCr
          obtain ⟨i',hi',hne⟩:=exists_mem_ne (by omega:1 < (M l).card) i
          obtain ⟨hi'H,hi'm⟩:=mem_filter.1 hi'
          exact mem_filter.2 ⟨hlG,hli.symm,i',hi'H,hne,hi'm.symm⟩
        · intro l hl l' hl' hne
          rcases lt_or_gt_of_ne hne with h | h
          · exact (hG.successive l hl l' hl' h).nm1
          · exact (hG.successive l' hl' l hl h).nm1'
      calc ∑ i∈H,(Cr.filter λl=>(K i).Meets (G.ch l).J).card≤∑ i∈H,2:=
            a0 h2
        _ =2*H.card:=by rw [sum_const,smul_eq_mul,mul_comm]
    calc ‖∑ l∈Cr,G.α l*∑ i∈H,θ i*pair (G.ch l).f (x i)‖
        ≤∑ l∈Cr,‖G.α l*∑ i∈H,θ i*pair (G.ch l).f (x i)‖:=c4 _ _
      _ ≤∑ l∈Cr,ε*(M l).card:=by
          refine a0 λl hl=>?_
          have hlG:=(mem_filter.1 hl).1
          rw [norm_mul]
          exact c3 (hε l hlG) (hy l hlG) (a6 _) hε0
      _ =ε*(∑ l∈Cr,(M l).card:ℕ):=by push_cast; rw [mul_sum]
      _ ≤ε*(2*H.card:ℕ):=
          a1 (by exact_mod_cast vW) hε0
      _ =2*H.card*ε:=by push_cast; ring
  set C:κ→Finset ℕ:=λi=>NC.filter λl=>(K i).Meets (G.ch l).J with hC
  have h' :∀i∈H,∑ l∈C i,G.α l*pair (G.ch l).f (x i) =
      ∑ l∈NC,G.α l*pair (G.ch l).f (x i):=by
    intro i hi
    apply sum_filter_of_ne
    intro l hl hne
    by_contra hm
    exact hne (by rw [hF.pair_eq_zero (ut l (mem_filter.1 hl).1) hi hm,mul_zero])
  have e2:∑ l∈NC,G.α l*∑ i∈H,θ i*pair (G.ch l).f (x i) =
      ∑ i∈H,θ i*∑ l∈C i,G.α l*pair (G.ch l).f (x i):=by
    calc ∑ l∈NC,G.α l*∑ i∈H,θ i*pair (G.ch l).f (x i)
        = ∑ i∈H,θ i*∑ l∈NC,G.α l*pair (G.ch l).f (x i):=by
          simp only [mul_sum];rw [sum_comm]
          exact a9 rfl λi _=>a9 rfl λl _=>by ring
      _ =∑ i∈H,θ i*∑ l∈C i,G.α l*pair (G.ch l).f (x i):=
          a9 rfl λi hi=>by rw [h' i hi]
  let v:ℕ→↥(V 𝕜 S):=λl=>
    if hl:l∈G.s then ⟨G.ch l,hch l hl⟩ else ⟨qr 𝕜 S 0,qi 0⟩
  have hv :∀l∈G.s,(v l).1=G.ch l:=λl hl=>by simp [v,hl]
  have hCG :∀i,C i⊆G.s:=λi l hl=>
    (mem_filter.1 (mem_filter.1 hl).1).1
  have bm :∀i∈H,
      (∑ l∈C i,‖pair (G.ch l).f (x i)‖ ^ qb) ^ (1/qb)≤ q3⁻¹:=by
    intro i hi
    have h:=qR S (s:=C i) v (λl hl l' hl' h=>by
      rw [hv l (hCG i hl),hv l' (hCG i hl')]
      exact hG.successive l (hCG i hl) l' (hCG i hl') h) (ι 𝕜 S (x i))
    have e :∀l∈C i,‖q0 𝕜 S (v l) (ι 𝕜 S (x i))‖=‖pair (G.ch l).f (x i)‖:=
      λl hl=>by rw [atomEval_ι,hv l (hCG i hl)]
    rw [sum_congr rfl λl hl=>by rw [e l hl]] at h
    calc _≤ q3⁻¹*‖ι 𝕜 S (x i)‖:=h
      _ ≤ q3⁻¹*1:=a1 (hF.norm_le i hi)
          (inv_nonneg.2 q9.le)
      _ =q3⁻¹:=mul_one _
  set a:κ→ℝ:=λi=>(∑ l∈C i,‖G.α l‖ ^ qg) ^ (1/qg) with ha
  have ha0 :∀i,0≤ a i:=λi=>
    a7 (c0 λ_ _=>a7 (a6 _) _) _
  have hnc:‖∑ i∈H,θ i*∑ l∈C i,G.α l*pair (G.ch l).f (x i)‖≤
      q3⁻¹*∑ i∈H,a i:=by
    rw [mul_sum]
    refine (c4 _ _).trans (a0 λi hi=>?_)
    rw [norm_mul]
    have h1:=yH (C i) G.α (λl=>pair (G.ch l).f (x i))
      y4
    calc ‖θ i‖*‖∑ l∈C i,G.α l*pair (G.ch l).f (x i)‖
        ≤1*((∑ l∈C i,‖pair (G.ch l).f (x i)‖ ^ qb) ^ (1/qb)*a i):=
          c3 (hθ i hi) h1 (a6 _) g2
      _ ≤1*(q3⁻¹*a i):=
          a1 (a2 (bm i hi) (ha0 i))
            g2
      _ =q3⁻¹*a i:=one_mul _
  have bz:∑ i∈H,a i ^ qg≤1:=by
    have e3 :∀i,a i ^ qg=∑ l∈C i,‖G.α l‖ ^ qg:=λi=>by
      rw [ha,← rpow_mul (Finset.sum_nonneg λ_ _=>rpow_nonneg (norm_nonneg _) _),
        one_div_mul_cancel zr.ne',rpow_one]
    simp only [e3]
    calc ∑ i∈H,∑ l∈C i,‖G.α l‖ ^ qg
        = ∑ i∈H,∑ l∈NC,if (K i).Meets (G.ch l).J then ‖G.α l‖ ^ qg else 0:=by
          refine a9 rfl λi _=>?_
          rw [hC,sum_filter]
      _ =∑ l∈NC,∑ i∈H,if (K i).Meets (G.ch l).J then ‖G.α l‖ ^ qg else 0:=
          sum_comm
      _ =∑ l∈NC,((M l).card:ℝ)*‖G.α l‖ ^ qg:=by
          refine a9 rfl λl _=>?_
          rw [← sum_filter,sum_const,nsmul_eq_mul]
      _ ≤∑ l∈NC,‖G.α l‖ ^ qg:=by
          refine a0 λl hl=>?_
          have h1:(M l).card≤1:=by have:=(mem_filter.1 hl).2; omega
          exact mul_le_of_le_one_left (a7 (a6 _) _)
            (by exact_mod_cast h1)
      _ ≤∑ l∈G.s,‖G.α l‖ ^ qg:=
          a3 (c1 _ _)
            λ_ _ _=>a7 (a6 _) _
      _ ≤1:=hG.α_norm
  have bh:∑ i∈H,a i≤(H.card:ℝ) ^ (1/qb):=by
    have h:=inner_le_Lp_mul_Lq_of_nonneg H (f:=λ_=>(1:ℝ)) (g:=a)
      y4 (λ_ _=>g2) (λi _=>ha0 i)
    simp only [one_mul,one_rpow,sum_const,nsmul_eq_mul,mul_one] at h
    have h2:(∑ i∈H,a i ^ qg) ^ (1/qg)≤1:=
      rpow_le_one (c0 λi _=>a7 (ha0 i) _) bz
        (by norm_num [qg])
    calc ∑ i∈H,a i≤(H.card:ℝ) ^ (1/qb)*(∑ i∈H,a i ^ qg) ^ (1/qg):=h
      _ ≤(H.card:ℝ) ^ (1/qb)*1:=
          a1 h2 (a7 (Nat.cast_nonneg _) _)
      _ =_:=mul_one _
  rw [e2]
  calc q3*‖∑ l∈Cr,G.α l*∑ i∈H,θ i*pair (G.ch l).f (x i) +
        ∑ i∈H,θ i*∑ l∈C i,G.α l*pair (G.ch l).f (x i)‖
      ≤ q3*(2*H.card*ε+q3⁻¹*∑ i∈H,a i):=
        a1 ((c6 _ _).trans (c5 mX hnc))
          q9.le
    _ ≤ q3*(2*H.card*ε+q3⁻¹*(H.card:ℝ) ^ (1/qb)):=by
        gcongr
        · exact q9.le
        · exact inv_nonneg.2 q9.le
    _ =q3*(2*H.card*ε)+(H.card:ℝ) ^ (1/qb):=by
        rw [mul_add,← mul_assoc q3 q3⁻¹,mul_inv_cancel₀ q9.ne',one_mul]
end Group
section RCPart1
def RADPart1.testFamily (D:RADPart1 𝕜):qo 𝕜:=
 ⟨D.strong,D.A,D.record,D.blk⟩
theorem RADPart1.Valid.testFamily_valid {D:RADPart1 𝕜}
  (hD:D.Valid S (V 𝕜 S)):D.testFamily.Valid S:=
{ record_valid:=hD.record_valid
  blk_lt:=hD.blk_lt
  label_eq:=hD.label_eq
  strong_rule:=hD.strong_rule}
theorem RADPart1.testFamily_weight (D:RADPart1 𝕜) (n:ℕ) :
  D.testFamily.weight n=D.weight n:=rfl
theorem LIPart1.l5 {α:Type*} (s:Finset α) (I:α→LIPart1)
  (J:LIPart1) :
  s.filter (λi=>(I i).Meets J)=s.filter (λi=>J.Meets (I i)):=
 filter_congr λ_ _=>⟨LIPart1.Meets.symm,LIPart1.Meets.symm⟩
variable {κ:Type*} [LinearOrder κ] {H:Finset κ} {x:κ → ℕ →₀ 𝕜} {K:κ → LIPart1}
theorem yB (hF:SuccFamilyPart1 S H x K) {D:RADPart1 𝕜}
  (hD:D.Valid S (V 𝕜 S)) {n:ℕ} (hn:n∈D.A) :
  ∑ i∈H,((D.R n).filter λj=>(D.entry n j).I.Meets (K i)).card≤ D.r n+H.card:=by
 have h:=LIPart1.sum_card_filter_meets_le' (s:=D.R n) (t:=H)
  (I:=λj=>(D.entry n j).I) (K:=K)
  (λj _ j' hj' hjj'=>hD.precedes hn hjj' (mem_range.1 (hD.R_sub n hn hj')))
  hF.successive
 have:=hD.card_R n hn
 omega
theorem v4 (hF:SuccFamilyPart1 S H x K) {θ:κ→𝕜} (hθ :∀i∈H,‖θ i‖≤1)
    {D:RADPart1 𝕜} (hD:D.Valid S (V 𝕜 S)) {n:ℕ} (hn:n∈D.A) :
    ‖∑ i∈H,θ i*pair (D.Q n) (x i)‖≤ qp n (D.r n)*(D.r n+H.card):=by
  classical
  have e:∑ i∈H,θ i*pair (D.Q n) (x i)=((qp n (D.r n):ℝ):𝕜) *
      ∑ j∈D.R n,D.θ n j*∑ i∈H,θ i*pair (D.entry n j).d (x i):=by
    simp only [D.pair_Q,mul_sum];rw [sum_comm]
    exact a9 rfl λj _=>a9 rfl λi _=>by ring
  rw [e,norm_mul,norm_ofReal,abs_of_nonneg (qj _ _)]
  refine a1 ?_ (qj _ _)
  have zi :∀j∈D.R n,‖D.θ n j*∑ i∈H,θ i*pair (D.entry n j).d (x i)‖≤
      ((H.filter λi=>(D.entry n j).I.Meets (K i)).card:ℝ):=by
    intro j hj
    have hv:=hD.entry_valid_of_mem hn hj
    rw [norm_mul,hD.norm_θ hn hj,one_mul,← LIPart1.l5]
    exact hF.norm_sum_le_card hθ hv.support_d_subset λi hi=>hF.norm_pair_d_le_one hv hi
  have vW:∑ j∈D.R n,(H.filter λi=>(D.entry n j).I.Meets (K i)).card≤
      D.r n+H.card:=by
    have h:=LIPart1.sum_card_filter_meets_le (s:=D.R n) (t:=H)
      (I:=λj=>(D.entry n j).I) (K:=K)
      (λj _ j' hj' hjj'=>hD.precedes hn hjj' (mem_range.1 (hD.R_sub n hn hj')))
      hF.successive
    have:=hD.card_R n hn
    omega
  calc ‖∑ j∈D.R n,D.θ n j*∑ i∈H,θ i*pair (D.entry n j).d (x i)‖
      ≤∑ j∈D.R n,‖D.θ n j*∑ i∈H,θ i*pair (D.entry n j).d (x i)‖:=c4 _ _
    _ ≤∑ j∈D.R n,((H.filter λi=>(D.entry n j).I.Meets (K i)).card:ℝ):=
        a0 zi
    _ ≤ D.r n+H.card:=by exact_mod_cast vW
theorem z8 (hF:SuccFamilyPart1 S H x K) {D:RADPart1 𝕜}
    (hD:D.Valid S (V 𝕜 S)) {n:ℕ} (hn:n∈D.A) {i:κ} (hi:i∈H) :
    D.weight n*‖pair (D.Q n) (x i)‖≤
      ((((D.R n).filter λj=>(D.entry n j).I.Meets (K i)).card:ℝ)/D.r n) ^ pN n *
        D.testFamily.blockSup S n (ι 𝕜 S (x i)):=by
  classical
  set R':=(D.R n).filter λj=>(D.entry n j).I.Meets (K i) with hR'
  have wP:pair (D.Q n) (x i)=((qp n (D.r n):ℝ):𝕜) *
      ∑ j∈R',D.θ n j*pair (D.entry n j).d (x i):=by
    rw [D.pair_Q];congr 1
    symm
    apply sum_filter_of_ne
    intro j hj hne
    by_contra hm
    have hv:=hD.entry_valid_of_mem hn hj
    exact hne (by rw [hv.pair_d_eq_zero (λb hb=>q2 S b hb) (hF.support i hi) hm,
      mul_zero])
  have hP0:0≤ D.testFamily.blockSup S n (ι 𝕜 S (x i)):=D.testFamily.blockSup_nonneg S n _
  rcases Nat.eq_zero_or_pos R'.card with h0 | jG
  · have:R' =∅:=card_eq_zero.1 h0
    rw [wP,this,sum_empty,mul_zero,norm_zero,mul_zero]
    exact a8 (a7 (by positivity) _) hP0
  · set q:=R'.card with hqdef
    let B:q7 𝕜:=⟨D.record n,D.blk n,q,R',D.θ n⟩
    have hr:1≤ D.r n:=hD.r_pos n hn
    have hqR:q≤(D.R n).card:=card_filter_le _ _
    have hB:B.Valid S n:=
      { record_valid:=hD.record_valid n hn
        blk_lt:=hD.blk_lt n hn
        label_eq:=hD.label_eq n hn
        r_pos:=jG
        r_le:=c8 hqR (c8 (hD.card_R n hn) (hD.r_le n hn))
        R_sub:=(c1 _ _).trans (hD.R_sub n hn)
        card_R:=le_rfl
        θ_sign:=λj hj=>hD.θ_sign n hn j (mem_filter.1 hj).1}
    have hle:=D.testFamily.le_blockSup S hB rfl rfl (ι 𝕜 S (x i))
    have tm:B.eval S n (ι 𝕜 S (x i)) =
        qp n q*‖∑ j∈R',D.θ n j*pair (D.entry n j).d (x i)‖:=by
      simp only [q7.eval,toDual_ι];rfl
    rw [tm,D.testFamily_weight] at hle
    have hq0:(0:ℝ) < q:=by exact_mod_cast jG
    have hr0:(0:ℝ) < D.r n:=by exact_mod_cast hr
    have hqp:(0:ℝ) < (q:ℝ) ^ pN n:=rpow_pos_of_pos hq0 _
    have hrp:(0:ℝ) < (D.r n:ℝ) ^ pN n:=rpow_pos_of_pos hr0 _
    have hq:qp n (D.r n)=((q:ℝ)/D.r n) ^ pN n*qp n q:=by
      unfold qp;rw [div_rpow hq0.le hr0.le,rpow_neg hr0.le,rpow_neg hq0.le];field_simp
    rw [wP,norm_mul,norm_ofReal,abs_of_nonneg (qj _ _),hq]
    have hc0:0≤((q:ℝ)/D.r n) ^ pN n:=a7 (by positivity) _
    calc D.weight n*(((q:ℝ)/D.r n) ^ pN n*qp n q *
          ‖∑ j∈R',D.θ n j*pair (D.entry n j).d (x i)‖)
        = ((q:ℝ)/D.r n) ^ pN n*(D.weight n*(qp n q *
          ‖∑ j∈R',D.θ n j*pair (D.entry n j).d (x i)‖)):=by ring
      _ ≤((q:ℝ)/D.r n) ^ pN n*D.testFamily.blockSup S n (ι 𝕜 S (x i)):=
          a1 hle hc0
theorem kL {D:RADPart1 𝕜} (hD:D.Valid S (V 𝕜 S)) {n:ℕ}
  (hn:n∈D.A) (J:LIPart1) :
  ((((D.R n).filter λj=>(D.entry n j).I.Meets J).card:ℝ)/D.r n) ^ pN n≤1:=by
 have hr0:(0:ℝ) < D.r n:=by exact_mod_cast hD.r_pos n hn
 have hq:(((D.R n).filter λj=>(D.entry n j).I.Meets J).card:ℝ)≤ D.r n:=by
  exact_mod_cast (card_filter_le _ _).trans (hD.card_R n hn)
 exact rpow_le_one (by positivity) ((div_le_one hr0).2 hq)
  (hD.ib1 hn).isLabel.pN_nonneg
theorem zC (hF:SuccFamilyPart1 S H x K) {D:RADPart1 𝕜}
    (hD:D.Valid S (V 𝕜 S)) {n:ℕ} (hn:n∈D.A) {m:ℕ} (hm:IsLabel S.t₀ m)
    (hmn:m < n) (hHm:H.card≤ m) (hmr:m≤ D.r n) :
    ∑ i∈H,(((((D.R n).filter λj=>(D.entry n j).I.Meets (K i)).card:ℝ) /
      D.r n) ^ pN n) ^ 2≤9:=by
  classical
  have hnl:IsLabel S.t₀ n:=(hD.ib1 hn).isLabel
  have hε:=hnl.epsN_lt
  have hε0:=ze n
  have hp0:0 < 2*pN n:=by rw [pN]; linarith
  have hp1:2*pN n≤1:=by rw [pN]; linarith
  have hr0:(0:ℝ) < D.r n:=by exact_mod_cast hD.r_pos n hn
  set z:κ→ℝ:=λi=>
    (((D.R n).filter λj=>(D.entry n j).I.Meets (K i)).card:ℝ)/D.r n with hz
  have hz0 :∀i,0≤ z i:=λi=>by positivity
  have e1 :∀i,(z i ^ pN n) ^ 2=z i ^ (2*pN n):=λi=>by
    rw [← rpow_two,← rpow_mul (hz0 i),mul_comm]
  rw [sum_congr rfl λi _=>e1 i]
  have hpm:=qL H (λi _=>hz0 i) hp0 hp1
  have bB:∑ i∈H,z i≤2:=by
    rw [hz,← sum_div,div_le_iff₀ hr0]
    have h1:(∑ i∈H,(((D.R n).filter λj=>(D.entry n j).I.Meets (K i)).card:ℝ))≤
        D.r n+H.card:=by exact_mod_cast yB hF hD hn
    have h2:(H.card:ℝ)≤ D.r n:=by exact_mod_cast hHm.trans hmr
    linarith
  have hh:(H.card:ℝ) ^ (1-2*pN n)≤4:=by
    have e:1-2*pN n=jH n*2:=by rw [pN]; ring
    rw [e,rpow_mul (Nat.cast_nonneg _),rpow_two]
    have h1:(H.card:ℝ) ^ jH n≤2:=
      (c2 (Nat.cast_nonneg _) (by exact_mod_cast hHm) hε0).trans
        (vY hm hnl hmn)
    calc ((H.card:ℝ) ^ jH n) ^ 2≤2 ^ 2:=
          pow_le_pow_left₀ (a7 (Nat.cast_nonneg _) _) h1 2
      _ =4:=by norm_num
  have hs2:(∑ i∈H,z i) ^ (2*pN n)≤2:=by
    calc (∑ i∈H,z i) ^ (2*pN n)≤(2:ℝ) ^ (2*pN n):=
          c2 (c0 λi _=>hz0 i) bB hp0.le
      _ ≤(2:ℝ) ^ (1:ℝ):=a4 (by norm_num) hp1
      _ =2:=rpow_one 2
  calc ∑ i∈H,z i ^ (2*pN n)≤(H.card:ℝ) ^ (1-2*pN n)*(∑ i∈H,z i) ^ (2*pN n):=
        hpm
    _ ≤4*2:=c3 hh hs2 (a7 (c0 λi _=>hz0 i) _)
        (by norm_num)
    _ ≤9:=by norm_num
end RCPart1
section RecordSelect
theorem vK {m P:ℕ} (hm:qm S.t₀ m) (hP:qy m < P)
    {x:Fin m→ℕ→₀ 𝕜} {K:Fin m→LIPart1} {H:Finset (Fin m)}
    (hF:SuccFamilyPart1 S H x K) (p1:qG S m P λi=>ι 𝕜 S (x i))
    {θ:Fin m→𝕜} (hθ :∀i∈H,‖θ i‖≤1)
    {D:RADPart1 𝕜} (hD:D.Valid S (V 𝕜 S)) (hA :∀n∈D.A,P < qy n) :
    ‖∑ i∈H,θ i*pair D.f (x i)‖≤
      2*m*(m:ℝ) ^ (-(20:ℝ))+3*√(H.card:ℝ)*DN m ^ (-(1/2:ℝ)) +
        (H.card:ℝ) ^ (1/4:ℝ):=by
  classical
  have hml:IsLabel S.t₀ m:=hm.isLabel
  have hHm:H.card≤ m:=by
    have:=card_le_univ H
    rwa [Fintype.card_fin] at this
  have hnm :∀n∈D.A,m < n:=λn hn=>by
    by_contra h
    push Not at h
    have:=wz h
    have:=hA n hn
    omega
  set Z:ℕ→𝕜:=λn=>∑ i∈H,θ i*pair (D.Q n) (x i) with hZ
  have e1:∑ i∈H,θ i*pair D.f (x i)=∑ n∈D.A,(D.α n*(D.weight n:𝕜))*Z n:=by
    simp only [hZ,D.pair_f,mul_sum];rw [sum_comm]
    exact a9 rfl λn _=>a9 rfl λi _=>by ring
  rw [e1,← sum_filter_add_sum_filter_not D.A (λn=>D.r n < m)]
  have tZ:‖∑ n∈D.A.filter (λn=>D.r n < m),(D.α n*(D.weight n:𝕜))*Z n‖≤
      2*m*(m:ℝ) ^ (-(20:ℝ)):=by
    have zi :∀n∈D.A.filter (λn=>D.r n < m),‖(D.α n*(D.weight n:𝕜))*Z n‖≤
        2*m*(sL (D.record n).root*qy n/DN n):=by
      intro n hn
      obtain ⟨hnA,hnr⟩:=mem_filter.1 hn
      have hnl:IsLabel S.t₀ n:=(hD.ib1 hnA).isLabel
      have hZn:=v4 hF hθ hD hnA
      have hq:=qO (hD.r_pos n hnA) hnl.pN_nonneg
      have hτ:(1:ℝ)≤ qy n:=by
        have:=hnl.two_t₀_le_tauN
        have:=S.four_le_t₀
        exact_mod_cast (by omega:1≤ qy n)
      have hrh:(D.r n:ℝ)+H.card≤2*m:=by
        have:(D.r n:ℝ)≤ m:=by exact_mod_cast hnr.le
        have:(H.card:ℝ)≤ m:=by exact_mod_cast hHm
        linarith
      have hD0:=qz n
      have hs0:=qF (D.record n).root
      rw [norm_mul,norm_mul,norm_ofReal,abs_of_nonneg (D.wn1 n)]
      calc ‖D.α n‖*D.weight n*‖Z n‖≤1*sL (D.record n).root*((DN n)⁻¹*(2*m)):=by
            apply c3 (c3 (hD.na1 hnA) (D.ws1 n)
              (D.wn1 n) g2) _ (a6 _) (by positivity)
            exact hZn.trans (c3 hq hrh (by positivity) (inv_nonneg.2 hD0.le))
        _ =2*m*(sL (D.record n).root*1/DN n):=by field_simp
        _ ≤2*m*(sL (D.record n).root*qy n/DN n):=by gcongr
    calc ‖∑ n∈D.A.filter (λn=>D.r n < m),(D.α n*(D.weight n:𝕜))*Z n‖
        ≤∑ n∈D.A.filter (λn=>D.r n < m),‖(D.α n*(D.weight n:𝕜))*Z n‖:=
          c4 _ _
      _ ≤∑ n∈D.A.filter (λn=>D.r n < m),
            2*m*(sL (D.record n).root*qy n/DN n):=a0 zi
      _ =2*m*∑ n∈D.A.filter (λn=>D.r n < m),
            sL (D.record n).root*qy n/DN n:=by rw [mul_sum]
      _ ≤2*m*(m:ℝ) ^ (-(20:ℝ)):=by
          refine a1 (ym hml _
            (λn=>(D.record n).root) (λn hn=>?_) (λn hn=>?_)) (by positivity)
          · have hnA:=(mem_filter.1 hn).1
            exact ⟨(hD.ib1 hnA).isLabel,hnm n hnA⟩
          · have hnA:=(mem_filter.1 hn).1
            exact ⟨(hD.isRoot hnA).isLabel,hD.root_lt hnA⟩
  obtain ⟨β,e,hβe0,yJ,hβ,he,je⟩:=p1 D.testFamily hD.testFamily_valid
  set Al:=D.A.filter (λn=>¬ D.r n < m) with hAl
  have tD :∀n∈Al,n∈D.A:=λn hn=>(mem_filter.1 hn).1
  have tb:Al⊆D.testFamily.A.filter (λn=>P < qy n):=λn hn=>
    mem_filter.2 ⟨tD n hn,hA n (tD n hn)⟩
  set c:ℕ→Fin m→ℝ:=λn i=>
    ((((D.R n).filter λj=>(D.entry n j).I.Meets (K i)).card:ℝ)/D.r n) ^ pN n with hc
  have hc0 :∀n i,0≤ c n i:=λn i=>a7 (by positivity) _
  have zi :∀n∈Al,D.weight n*‖Z n‖≤
      ∑ i∈H,c n i*β i n+∑ i∈H,c n i*e i n:=by
    intro n hn
    have hnA:=tD n hn
    rw [← sum_add_distrib]
    calc D.weight n*‖Z n‖≤ D.weight n*∑ i∈H,‖θ i*pair (D.Q n) (x i)‖:=
          a1 (c4 _ _) (D.wn1 n)
      _ =∑ i∈H,‖θ i‖*(D.weight n*‖pair (D.Q n) (x i)‖):=by
          rw [mul_sum]
          exact a9 rfl λi _=>by rw [norm_mul]; ring
      _ ≤∑ i∈H,1*(c n i*(β i n+e i n)):=by
          refine a0 λi hi=>c3 (hθ i hi) ?_
            (a8 (D.wn1 n) (a6 _)) g2
          rw [← yJ i n hnA (hA n hnA)]
          exact z8 hF hD hnA hi
      _ =∑ i∈H,(c n i*β i n+c n i*e i n):=by simp only [one_mul,mul_add]
  have hα:∑ n∈Al,‖D.α n‖ ^ (4/3:ℝ)≤1:=
    c8 (a3 (c1 _ _)
      λ_ _ _=>a7 (a6 _) _) hD.α_norm
  have hδ0:0≤ DN m ^ (-(1/2:ℝ)):=a7 (qz m).le _
  have hU:∑ n∈Al,‖D.α n‖*∑ i∈H,c n i*β i n≤
      3*√(H.card:ℝ)*DN m ^ (-(1/2:ℝ)):=by
    refine qH Al (λ_ _=>a6 _) hα
      (λn _=>c0 λi _=>a8 (hc0 n i) (hβe0 i n).1)
      (by positivity) ?_
    have h:=zB H Al c (λn i=>β i n) (C:=3)
      (λn hn=>by
        have hnA:=tD n hn
        have hr:m≤ D.r n:=by have:=(mem_filter.1 hn).2; omega
        have:=zC hF hD hnA hml (hnm n hnA) hHm hr
        norm_num
        exact this)
      (λ_=>DN m ^ (-(1/2:ℝ))) (λi _=>
        c8 (a3 tb λ_ _ _=>by positivity)
          (hβ i))
    refine h.trans (le_of_eq ?_)
    have hs:(√(H.card:ℝ)) ^ 4=((H.card:ℝ)) ^ 2:=by
      rw [show (4:ℕ)=2*2 from rfl,pow_mul,sq_sqrt (Nat.cast_nonneg _)]
    rw [sum_const,nsmul_eq_mul,
      show (3*√(H.card:ℝ)*DN m ^ (-(1/2:ℝ))) ^ 4 =
        3 ^ 4*(√(H.card:ℝ)) ^ 4*(DN m ^ (-(1/2:ℝ))) ^ 4 by ring,hs]
    ring
  have hE:∑ n∈Al,‖D.α n‖*∑ i∈H,c n i*e i n≤(H.card:ℝ) ^ (1/4:ℝ):=by
    refine qH Al (λ_ _=>a6 _) hα
      (λn _=>c0 λi _=>a8 (hc0 n i) (hβe0 i n).2)
      (a7 (Nat.cast_nonneg _) _) ?_
    have h:=zf H Al c (λn i=>e i n)
      (λn _ i _=>hc0 n i) (λn hn i _=>kL hD (tD n hn) (K i))
      (λn _ i _=>(hβe0 i n).2) (λn _ i _ i' _ hne=>je i i' hne n)
    refine h.trans ?_
    calc ∑ i∈H,∑ n∈Al,e i n ^ 4≤∑ i∈H,(1:ℝ):=a0 λi _=>
          c8 (a3 tb λ_ _ _=>by positivity)
            (he i)
      _ =((H.card:ℝ) ^ (1/4:ℝ)) ^ 4:=by
          rw [sum_const,nsmul_eq_mul,mul_one,← rpow_natCast,
            ← rpow_mul (Nat.cast_nonneg _)]
          norm_num
  have bk:‖∑ n∈Al,(D.α n*(D.weight n:𝕜))*Z n‖≤
      3*√(H.card:ℝ)*DN m ^ (-(1/2:ℝ))+(H.card:ℝ) ^ (1/4:ℝ):=by
    calc ‖∑ n∈Al,(D.α n*(D.weight n:𝕜))*Z n‖
        ≤∑ n∈Al,‖D.α n‖*(D.weight n*‖Z n‖):=by
          refine (c4 _ _).trans (le_of_eq (a9 rfl λn _=>?_))
          rw [norm_mul,norm_mul,norm_ofReal,abs_of_nonneg (D.wn1 n)];ring
      _ ≤∑ n∈Al,‖D.α n‖*(∑ i∈H,c n i*β i n+∑ i∈H,c n i*e i n):=
          a0 λn hn=>a1 (zi n hn) (a6 _)
      _ =∑ n∈Al,‖D.α n‖*∑ i∈H,c n i*β i n +
            ∑ n∈Al,‖D.α n‖*∑ i∈H,c n i*e i n:=by
          rw [← sum_add_distrib];simp only [mul_add]
      _ ≤ _:=c5 hU hE
  calc ‖∑ n∈D.A.filter (λn=>D.r n < m),(D.α n*(D.weight n:𝕜))*Z n +
        ∑ n∈Al,(D.α n*(D.weight n:𝕜))*Z n‖
      ≤2*m*(m:ℝ) ^ (-(20:ℝ)) +
          (3*√(H.card:ℝ)*DN m ^ (-(1/2:ℝ))+(H.card:ℝ) ^ (1/4:ℝ)):=
        (c6 _ _).trans (c5 tZ bk)
    _ =_:=by ring
end RecordSelect
section Main
def zl (m h:ℕ):ℝ:=
 (m:ℝ) ^ (-(9:ℝ))+3*√(h:ℝ)*DN m ^ (-(1/2:ℝ))+2*(h:ℝ) ^ (1/4:ℝ)
theorem wD {D:ℝ} (hD:(10:ℝ) ^ 100≤ D) :
  3+3*D ^ (1/2:ℝ)≤ D ^ (3/4:ℝ):=by
 have hD0:0 < D:=c7 (by positivity) hD
 set u:=D ^ (1/4:ℝ) with hu
 have hu0:0≤ u:=a7 hD0.le _
 have hu4:u ^ 4=D:=by
  rw [hu,← rpow_natCast,← rpow_mul hD0.le]; norm_num
 have h2:D ^ (1/2:ℝ)=u ^ 2:=by
  rw [hu,← rpow_natCast,← rpow_mul hD0.le]; norm_num
 have h3:D ^ (3/4:ℝ)=u ^ 3:=by
  rw [hu,← rpow_natCast,← rpow_mul hD0.le]; norm_num
 have hu4':4≤ u:=by
  by_contra h
  push Not at h
  have:u ^ 4 < 4 ^ 4:=pow_lt_pow_left₀ h hu0 (by norm_num)
  rw [hu4] at this
  linarith [show (4:ℝ) ^ 4≤10 ^ 100 by norm_num]
 rw [h2,h3];nlinarith [mul_le_mul_of_nonneg_right hu4' (sq_nonneg u)]
theorem zU {m h:ℕ} (hm:IsLabel S.t₀ m) (h1:1≤ h)
    (hhm:h≤ m) :
    (m:ℝ) ^ (-(1/2:ℝ))*zl m h≤
      min (dN m*((h:ℝ)/m) ^ pN m) (6*√((h:ℝ)/m)):=by
  have hM0:(0:ℝ) < m:=by exact_mod_cast (c7 (by norm_num) hm.two_le:0 < m)
  have hM1:(1:ℝ)≤ m:=by exact_mod_cast (c8 (by norm_num) hm.two_le:1≤ m)
  have hX1:(1:ℝ)≤ h:=by exact_mod_cast h1
  have hX0:(0:ℝ) < h:=by linarith
  have hXM:(h:ℝ)≤ m:=by exact_mod_cast hhm
  have hε:=hm.epsN_lt
  have hε0:=ze m
  have hD:=hm.DN_ge
  have hD0:=qz m
  have hDM:DN m=(m:ℝ) ^ jH m:=rfl
  have hp:pN m=1/2-jH m:=rfl
  have hw0:0≤(m:ℝ) ^ (-(1/2:ℝ)):=a7 hM0.le _
  have hm9:(m:ℝ) ^ (-(9:ℝ))≤1:=rpow_le_one_of_one_le_of_nonpos hM1 (by norm_num)
  have hδ1:DN m ^ (-(1/2:ℝ))≤1:=
    rpow_le_one_of_one_le_of_nonpos (zs m) (by norm_num)
  have hδ0:0≤ DN m ^ (-(1/2:ℝ)):=a7 hD0.le _
  have dn:1≤√(h:ℝ):=one_le_sqrt.2 hX1
  have hq:(h:ℝ) ^ (1/4:ℝ)≤√(h:ℝ):=by
    rw [sqrt_eq_rpow]; exact a4 hX1 (by norm_num)
  refine le_min ?_ ?_
  ·
    have dj:1≤(h:ℝ) ^ pN m:=one_le_rpow hX1 (by rw [hp]; linarith)
    have tv:√(h:ℝ)≤(h:ℝ) ^ pN m*DN m:=by
      rw [sqrt_eq_rpow,show (1/(2:ℝ))=pN m+jH m by rw [hp]; ring,
        rpow_add hX0,hDM]
      exact a1 (c2 hX0.le hXM hε0)
        (a7 hX0.le _)
    have h14:(h:ℝ) ^ (1/4:ℝ)≤(h:ℝ) ^ pN m:=
      a4 hX1 (by rw [hp]; linarith)
    have hDD:DN m*DN m ^ (-(1/2:ℝ))=DN m ^ (1/2:ℝ):=by
      rw [show (1/2:ℝ)=1+(-(1/2:ℝ)) by norm_num,rpow_add hD0,rpow_one]
      norm_num
    have hΦ:zl m h≤(h:ℝ) ^ pN m*DN m ^ (3/4:ℝ):=by
      unfold zl
      have h3:=wD hD
      have t2:3*√(h:ℝ)*DN m ^ (-(1/2:ℝ))≤
          3*((h:ℝ) ^ pN m*DN m ^ (1/2:ℝ)):=by
        rw [← hDD]
        have:=a2 tv hδ0
        nlinarith
      have bY:0≤(h:ℝ) ^ pN m:=by linarith
      calc (m:ℝ) ^ (-(9:ℝ))+3*√(h:ℝ)*DN m ^ (-(1/2:ℝ)) +
            2*(h:ℝ) ^ (1/4:ℝ)
          ≤(h:ℝ) ^ pN m+3*((h:ℝ) ^ pN m*DN m ^ (1/2:ℝ)) +
            2*(h:ℝ) ^ pN m:=by linarith
        _ =(h:ℝ) ^ pN m*(3+3*DN m ^ (1/2:ℝ)):=by ring
        _ ≤(h:ℝ) ^ pN m*DN m ^ (3/4:ℝ):=a1 h3 bY
    have e:dN m*((h:ℝ)/m) ^ pN m =
        (m:ℝ) ^ (-(1/2:ℝ))*((h:ℝ) ^ pN m*DN m ^ (3/4:ℝ)):=by
      have hmp:(m:ℝ) ^ pN m=(m:ℝ) ^ (1/2:ℝ)*(DN m)⁻¹:=by
        rw [hp,sub_eq_add_neg,rpow_add hM0,rpow_neg hM0.le,← hDM]
      have hmh:(m:ℝ) ^ (-(1/2:ℝ))=((m:ℝ) ^ (1/2:ℝ))⁻¹:=rpow_neg hM0.le _
      have bV:DN m ^ (3/4:ℝ)=dN m*DN m:=by
        rw [dN,show (3/4:ℝ)=-(1/4)+1 by norm_num,rpow_add hD0,rpow_one]
      have da:(0:ℝ) < (m:ℝ) ^ (1/2:ℝ):=rpow_pos_of_pos hM0 _
      rw [div_rpow hX0.le hM0.le,hmp,hmh,bV];field_simp
    rw [e]
    exact a1 hΦ hw0
  ·
    have e:√((h:ℝ)/m)=√(h:ℝ)*(m:ℝ) ^ (-(1/2:ℝ)):=by
      rw [sqrt_div' _ hM0.le,sqrt_eq_rpow (m:ℝ),rpow_neg hM0.le,
        div_eq_mul_inv]
    rw [e];unfold zl
    have hb:(m:ℝ) ^ (-(9:ℝ))+3*√(h:ℝ)*DN m ^ (-(1/2:ℝ)) +
        2*(h:ℝ) ^ (1/4:ℝ)≤6*√(h:ℝ):=by
      have:=a1 hδ1 (by positivity:(0:ℝ)≤3*√(h:ℝ))
      linarith
    calc (m:ℝ) ^ (-(1/2:ℝ))*((m:ℝ) ^ (-(9:ℝ)) +
          3*√(h:ℝ)*DN m ^ (-(1/2:ℝ))+2*(h:ℝ) ^ (1/4:ℝ))
        ≤(m:ℝ) ^ (-(1/2:ℝ))*(6*√(h:ℝ)):=a1 hb hw0
      _ =6*(√(h:ℝ)*(m:ℝ) ^ (-(1/2:ℝ))):=by ring
theorem wS {m P:ℕ} (hm:qm S.t₀ m)
  (hP:qy m+S.t₀+m ^ 10 < P) {x:Fin m→ℕ→₀ 𝕜} {K:Fin m→LIPart1}
  {H:Finset (Fin m)} (hH:H.Nonempty) (hF:SuccFamilyPart1 S H x K)
  (p1:qG S m P λi=>ι 𝕜 S (x i)) {θ:Fin m→𝕜}
  (hθ :∀i∈H,‖θ i‖≤1) :
  ∀a∈V 𝕜 S,P < a.I.lo→‖∑ i∈H,θ i*pair a.f (x i)‖≤ zl m H.card:=by
 have hml:IsLabel S.t₀ m:=hm.isLabel
 have hM0:(0:ℝ) < m:=by exact_mod_cast (c7 (by norm_num) hml.two_le:0 < m)
 have hM2:(2:ℝ)≤ m:=by exact_mod_cast hml.two_le
 have hh1:(1:ℝ)≤ H.card:=by exact_mod_cast hH.card_pos
 have hHm:H.card≤ m:=by
  have:=card_le_univ H
  rwa [Fintype.card_fin] at this
 have hhm:(H.card:ℝ)≤ m:=by exact_mod_cast hHm
 have hδ0:0≤ DN m ^ (-(1/2:ℝ)):=a7 (qz m).le _
 have tA:0≤3*√(H.card:ℝ)*DN m ^ (-(1/2:ℝ)):=
  a8 (by positivity) hδ0
 have hm9:0≤(m:ℝ) ^ (-(9:ℝ)):=a7 hM0.le _
 have h14:1≤(H.card:ℝ) ^ (1/4:ℝ):=one_le_rpow hh1 (by norm_num)
 have hq4:(H.card:ℝ) ^ (1/qb)≤(H.card:ℝ) ^ (1/4:ℝ):=
  a4 hh1 (by norm_num [qb])
 have e9:(m:ℝ) ^ (-(9:ℝ))=(m:ℝ)*(m:ℝ) ^ (-(10:ℝ)):=by
  rw [show (-(9:ℝ))=1+(-(10:ℝ)) by norm_num,rpow_add hM0,rpow_one]
 have e9':(m:ℝ) ^ (-(9:ℝ))=(m:ℝ) ^ 11*(m:ℝ) ^ (-(20:ℝ)):=by
  rw [show (-(9:ℝ))=((11:ℕ):ℝ)+(-(20:ℝ)) by norm_num,rpow_add hM0,
   rpow_natCast]
 have bM:0≤(m:ℝ) ^ (-(10:ℝ)):=a7 hM0.le _
 have d9:0≤(m:ℝ) ^ (-(20:ℝ)):=a7 hM0.le _
 apply zQ
 ·
  intro a ha _
  have h2:‖∑ i∈H,θ i*pair a.f (x i)‖≤2:=by
   rcases ha with ((⟨j,rfl⟩ | ⟨t,i,ht,rfl⟩) | ⟨hf0,-,-⟩)
   ·exact hF.norm_sum_le_two hθ (qi j)
     (by simp [qr,LIPart1.single])
   ·exact hF.norm_sum_le_two hθ (kg ht i)
     (by simp [kf,LIPart1.pairOf])
   ·rw [hf0]
    simp
  unfold zl;linarith
 ·
  rintro T hT-a ⟨D,hD,hf,hadm⟩ haI
  have hDV:=hD.mono S hT
  rw [hf]
  have hA :∀n∈D.A,P < qy n:=λn hn=>c7 haI (hadm.lo_le_tauN n hn)
  refine (vK hm (by omega) hF p1 hθ hDV hA).trans ?_
  have h2m:2*(m:ℝ)≤(m:ℝ) ^ 11:=by
   have:(2:ℝ)≤(m:ℝ) ^ 10:=
    hM2.trans (le_self_pow₀ (by linarith) (by norm_num))
   nlinarith
  have:2*(m:ℝ)*(m:ℝ) ^ (-(20:ℝ))≤(m:ℝ) ^ (-(9:ℝ)):=by
   rw [e9']; exact a2 h2m d9
  unfold zl;linarith
 ·
  rintro T hT-a ⟨G,hG,hf,hadm⟩ haI
  have hGV:=hG.mono S hT
  rw [hf]
  have hε :∀l∈G.s,‖G.α l‖≤(m:ℝ) ^ (-(10:ℝ)):=λl hl=>by
   refine (hadm.left l hl).trans ((exp_le_exp.2 ?_).trans hml.exp_le)
   have:(qy m:ℝ)≤ a.I.lo:=by exact_mod_cast (by omega:qy m≤ a.I.lo)
   linarith
  refine (k5 hF hθ hGV bM hε).trans ?_
  have:q3*(2*H.card*(m:ℝ) ^ (-(10:ℝ)))≤(m:ℝ) ^ (-(9:ℝ)):=by
   rw [e9,q3]
   have:=a2 hhm bM
   nlinarith
  unfold zl;linarith
theorem zI {m P:ℕ} (hm:qm S.t₀ m)
  (hP:qy m+S.t₀+m ^ 10 < P) {x:Fin m→ℕ→₀ 𝕜} {K:Fin m→LIPart1}
  {H:Finset (Fin m)} (hF:SuccFamilyPart1 S H x K)
  (p1:qG S m P λi=>ι 𝕜 S (x i)) {θ:Fin m→𝕜}
  (hθ :∀i∈H,‖θ i‖≤1) {a:qN 𝕜} (ha:a∈V 𝕜 S) (haI:P < a.I.lo) :
  ‖pair a.f ((((m:ℝ) ^ (-(1/2:ℝ)):ℝ):𝕜)•∑ i∈H,θ i•x i)‖≤
   min (dN m*((H.card:ℝ)/m) ^ pN m) (6*Real.sqrt ((H.card:ℝ)/m)):=by
 have e:pair a.f ((((m:ℝ) ^ (-(1/2:ℝ)):ℝ):𝕜)•∑ i∈H,θ i•x i) =
   (((m:ℝ) ^ (-(1/2:ℝ)):ℝ):𝕜)*∑ i∈H,θ i*pair a.f (x i):=by
  rw [qt,qv];simp only [qt]
 rw [e,norm_mul,norm_ofReal,abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)]
 rcases H.eq_empty_or_nonempty with rfl | hH
 ·have hp:0 < pN m:=by
   have:=hm.isLabel.epsN_lt
   rw [pN]; linarith
  simp only [sum_empty,norm_zero,mul_zero,card_empty,Nat.cast_zero,zero_div,
   zero_rpow hp.ne',sqrt_zero,min_self,le_refl]
 ·have hHm:H.card≤ m:=by
   have:=card_le_univ H
   rwa [Fintype.card_fin] at this
  exact c8 (a1
   (wS hm hP hH hF p1 hθ a ha haI)
   (a7 (Nat.cast_nonneg _) _))
   (zU hm.isLabel hH.card_pos hHm)
end Main
end NAPart1.CN
end
section
namespace NAPart1.CN
variable {𝕜:Type*} [RCLike 𝕜] (S:Setup)
def qS (L:ℕ):ℝ:=100*bL L*sL L
def zZ (L:ℕ):ℝ:=DN L ^ (1/25:ℝ)*qS L
def qd (ρ:RCPart1 𝕜) (s:Finset (ℕ×ℕ)):Prop:=
 ∀p∈s,p.1 < ρ.root ∧ p.2 < ρ.label S p.1
def qu (s:Finset (ℕ×ℕ)):Prop:=∀p∈s,∀p' ∈s,p.1=p'.1
instance (s:Finset (ℕ×ℕ)):Decidable (qu s):=by
 unfold qu; infer_instance
def kl (ρ:RCPart1 𝕜) (θ:ℕ→ℕ→𝕜) (p:ℕ×ℕ):𝕜:=
 ((bL ρ.root*(ρ.label S p.1:ℝ) ^ (-(1/2:ℝ)):ℝ):𝕜)*θ p.1 p.2
def q1 (ρ:RCPart1 𝕜) (θ:ℕ→ℕ→𝕜) (f:ℕ→₀ 𝕜) (s:Finset (ℕ×ℕ)):𝕜:=
 ∑ p∈s,kl S ρ θ p*pair f (ρ.entry p.1 p.2).x
def uV (ρ:RCPart1 𝕜) (s:Finset (ℕ×ℕ)):ℝ:=∑ p∈s,((ρ.label S p.1:ℝ))⁻¹
def qe (ρ:RCPart1 𝕜) (s:Finset (ℕ×ℕ)):ℝ:=uV S ρ s ^ (1/qb)
structure PRPart1 (P:ℕ→ℕ) (ρ:RCPart1 𝕜) (θ:ℕ→ℕ→𝕜):Prop where
 valid:ρ.Valid S (V 𝕜 S)
 cutP :∀m,qy m+S.t₀+m ^ 10 < P m
 norm_x :∀k < ρ.root,∀j < ρ.label S k,‖ι 𝕜 S (ρ.entry k j).x‖≤1
 sel :∀k < ρ.root,qG S (ρ.label S k) (P (ρ.label S k))
  λj=>ι 𝕜 S (ρ.entry k j).x
 cut :∀k < ρ.root,∀j < ρ.label S k,P (ρ.label S k) < (ρ.entry k j).I.lo
 norm_θ :∀k j,‖θ k j‖≤1
def y5 (ρ:RCPart1 𝕜) (θ:ℕ→ℕ→𝕜) (a:qN 𝕜):Prop:=
 ∀s,qd S ρ s→
  ‖q1 S ρ θ a.f s‖≤ zZ ρ.root*qe S ρ s ∧
  (qy ρ.root < a.I.lo ∨ qu s→‖q1 S ρ θ a.f s‖≤ qS ρ.root*qe S ρ s)
def yv (ρ:RCPart1 𝕜) (s:Finset (ℕ×ℕ)) (k:ℕ):Finset (Fin (ρ.label S k)):=
 univ.filter λj=>(k,(j:ℕ))∈s
variable {S}
section Basic
variable {ρ:RCPart1 𝕜} {θ:ℕ → ℕ → 𝕜}
theorem pw (f g:ℕ→₀ 𝕜) (s:Finset (ℕ×ℕ)) :
  q1 S ρ θ (f+g) s=q1 S ρ θ f s+q1 S ρ θ g s:=by
 simp only [q1,vC,mul_add,sum_add_distrib]
theorem zg (c:𝕜) (f:ℕ→₀ 𝕜) (s:Finset (ℕ×ℕ)) :
  q1 S ρ θ (c•f) s=c*q1 S ρ θ f s:=by
 simp only [q1,qM,mul_sum]
 exact a9 rfl λp _=>by ring
theorem jM {ι:Type*} (t:Finset ι) (f:ι→ℕ→₀ 𝕜) (s:Finset (ℕ×ℕ)) :
  q1 S ρ θ (∑ i∈t,f i) s=∑ i∈t,q1 S ρ θ (f i) s:=by
 simp only [q1,zu,mul_sum]
 exact sum_comm
theorem p6 (s:Finset (ℕ×ℕ)):q1 S ρ θ 0 s=0:=by simp [q1]
theorem zm (f:ℕ→₀ 𝕜):q1 S ρ θ f ∅=0:=by simp [q1]
theorem t6 (e:EntryPart1 𝕜) (s:Finset (ℕ×ℕ)) :
  q1 S ρ θ e.d s =
   e.coef 0*q1 S ρ θ (e.atom 0).f s+e.coef 1*q1 S ρ θ (e.atom 1).f s:=by
 rw [EntryPart1.d_eq,pw,zg,zg]
theorem mt (D:RADPart1 𝕜) (n:ℕ) (s:Finset (ℕ×ℕ)) :
  q1 S ρ θ (D.Q n) s=((qp n (D.r n):ℝ):𝕜) *
   ∑ j∈D.R n,D.θ n j*q1 S ρ θ (D.entry n j).d s:=by
 rw [RADPart1.Q,zg,jM];simp only [zg]
theorem uZ (D:RADPart1 𝕜) (s:Finset (ℕ×ℕ)) :
  q1 S ρ θ D.f s=∑ n∈D.A,(D.α n*(D.weight n:𝕜))*q1 S ρ θ (D.Q n) s:=by
 rw [RADPart1.f,jM];simp only [zg]
theorem mu (G:GADPart1 𝕜) (s:Finset (ℕ×ℕ)) :
  q1 S ρ θ G.f s=((q3:ℝ):𝕜)*∑ l∈G.s,G.α l*q1 S ρ θ (G.ch l).f s:=by
 rw [GADPart1.f,zg,jM];simp only [zg]
theorem vq (f:ℕ→₀ 𝕜) (s:Finset (ℕ×ℕ)) (P:ℕ×ℕ→Prop)
  [DecidablePred P] :
  q1 S ρ θ f (s.filter P)+q1 S ρ θ f (s.filter λp=>¬ P p)=q1 S ρ θ f s:=
 a5 s P _
theorem qd.mono {s s':Finset (ℕ×ℕ)} (h:qd S ρ s') (hs:s⊆s') :
  qd S ρ s:=λp hp=>h p (hs hp)
theorem qd.filter {s:Finset (ℕ×ℕ)} (h:qd S ρ s) (P:ℕ×ℕ→Prop)
  [DecidablePred P]:qd S ρ (s.filter P):=h.mono (c1 _ _)
theorem qu.mono {s s':Finset (ℕ×ℕ)} (h:qu s') (hs:s⊆s') :
  qu s:=λp hp p' hp'=>h p (hs hp) p' (hs hp')
theorem wE (s:Finset (ℕ×ℕ)):0≤ uV S ρ s:=
 c0 λ_ _=>inv_nonneg.2 (Nat.cast_nonneg _)
theorem mQ {s s':Finset (ℕ×ℕ)} (h:s⊆s'):uV S ρ s≤ uV S ρ s':=
 a3 h λ_ _ _=>inv_nonneg.2 (Nat.cast_nonneg _)
theorem qa (s:Finset (ℕ×ℕ)):0≤ qe S ρ s:=rpow_nonneg (wE s) _
theorem yS {s s':Finset (ℕ×ℕ)} (h:s⊆s'):qe S ρ s≤ qe S ρ s':=
 c2 (wE s) (mQ h) (by norm_num [qb])
theorem mR (s:Finset (ℕ×ℕ)):qe S ρ s ^ qb=uV S ρ s:=by
 rw [qe,← rpow_mul (wE s),one_div_mul_cancel qT.ne',rpow_one]
end Basic
section PRPart1
variable {P:ℕ → ℕ} {ρ:RCPart1 𝕜} {θ:ℕ → ℕ → 𝕜}
namespace PRPart1
theorem entry_valid (hpr:PRPart1 S P ρ θ) {k j:ℕ} (hk:k < ρ.root) (hj:j < ρ.label S k) :
  (ρ.entry k j).Valid S (V 𝕜 S):=
 hpr.valid.entry_valid' hk (by rw [hpr.valid.length_block k hk]; exact hj)
theorem ib1 (hpr:PRPart1 S P ρ θ) (k:ℕ):qm S.t₀ (ρ.label S k):=
 hpr.valid.ibl k
theorem isLabel (hpr:PRPart1 S P ρ θ) (k:ℕ):IsLabel S.t₀ (ρ.label S k):=
 (hpr.ib1 k).isLabel
theorem isLabel_root (hpr:PRPart1 S P ρ θ):IsLabel S.t₀ ρ.root:=hpr.valid.isRoot.isLabel
theorem root_lt_label (hpr:PRPart1 S P ρ θ) (k:ℕ):ρ.root < ρ.label S k:=
 hpr.valid.root_lt_label k
theorem label_lt_label (hpr:PRPart1 S P ρ θ) {k k':ℕ} (hkk':k < k') (hk':k' < ρ.root) :
  ρ.label S k < ρ.label S k':=
 hpr.valid.label_lt_label hkk' hk'
theorem label_inj (hpr:PRPart1 S P ρ θ) {k k':ℕ} (hk:k < ρ.root) (hk':k' < ρ.root)
  (h:ρ.label S k=ρ.label S k'):k=k':=by
 rcases lt_trichotomy k k' with hkk' | rfl | hkk'
 ·exact absurd h (hpr.label_lt_label hkk' hk').ne
 ·rfl
 ·exact absurd h (hpr.label_lt_label hkk' hk).ne'
theorem label_lt_iff (hpr:PRPart1 S P ρ θ) {k k':ℕ} (hk:k < ρ.root) (hk':k' < ρ.root) :
  ρ.label S k < ρ.label S k' ↔k < k':=by
 constructor
 ·intro h
  by_contra h'
  push Not at h'
  rcases h'.lt_or_eq with h'' | rfl
  ·exact absurd (hpr.label_lt_label h'' hk) (not_lt.2 h.le)
  ·exact lt_irrefl _ h
 ·exact λh=>hpr.label_lt_label h hk'
theorem precedes (hpr:PRPart1 S P ρ θ) {p p':ℕ×ℕ} (hp:p.1 < ρ.root ∧ p.2 < ρ.label S p.1)
  (hp':p'.1 < ρ.root ∧ p'.2 < ρ.label S p'.1) (h:p.1 < p'.1 ∨ p.1=p'.1 ∧ p.2 < p'.2) :
  (ρ.entry p.1 p.2).I.Precedes (ρ.entry p'.1 p'.2).I:=by
 rcases h with h | ⟨h1,h2⟩
 ·exact hpr.valid.precedes_of_block_lt h hp'.1
   (by rw [hpr.valid.length_block _ hp.1]; exact hp.2)
   (by rw [hpr.valid.length_block _ hp'.1]; exact hp'.2)
 ·rw [h1]
  exact hpr.valid.precedes_of_lt hp'.1 h2
   (by rw [hpr.valid.length_block _ hp'.1]; exact hp'.2)
theorem nm1 (hpr:PRPart1 S P ρ θ) {p p':ℕ×ℕ} (hp:p.1 < ρ.root ∧ p.2 < ρ.label S p.1)
  (hp':p'.1 < ρ.root ∧ p'.2 < ρ.label S p'.1) (hne:p≠p') :
  ¬ (ρ.entry p.1 p.2).I.Meets (ρ.entry p'.1 p'.2).I:=by
 rcases lt_trichotomy p.1 p'.1 with h | h | h
 ·exact (hpr.precedes hp hp' (Or.inl h)).nm1
 ·have h2:p.2≠p'.2:=λh2=>hne (Prod.ext h h2)
  rcases lt_or_gt_of_ne h2 with h2 | h2
  ·exact (hpr.precedes hp hp' (Or.inr ⟨h,h2⟩)).nm1
  ·exact (hpr.precedes hp' hp (Or.inr ⟨h.symm,h2⟩)).nm1'
 ·exact (hpr.precedes hp' hp (Or.inl h)).nm1'
theorem pair_eq_zero (hpr:PRPart1 S P ρ θ) {p:ℕ×ℕ} (hp:p.1 < ρ.root ∧ p.2 < ρ.label S p.1)
  {f:ℕ→₀ 𝕜} {K:LIPart1} (hf:f.support⊆K.coords S.t₀)
  (hK:¬ (ρ.entry p.1 p.2).I.Meets K):pair f (ρ.entry p.1 p.2).x=0:=by
 apply qh
 exact disjoint_of_subset_left hf (disjoint_of_subset_right
  (hpr.entry_valid hp.1 hp.2).x_support (LIPart1.l8 λh=>hK h.symm))
theorem evalOn_eq_filter (hpr:PRPart1 S P ρ θ) {s:Finset (ℕ×ℕ)} (hs:qd S ρ s)
  {f:ℕ→₀ 𝕜} {K:LIPart1} (hf:f.support⊆K.coords S.t₀) :
  q1 S ρ θ f s=q1 S ρ θ f (s.filter λp=>(ρ.entry p.1 p.2).I.Meets K):=by
 unfold q1;rw [sum_filter_of_ne]
 intro p hp hne
 by_contra hm
 exact hne (by rw [hpr.pair_eq_zero (hs p hp) hf hm,mul_zero])
theorem evalOn_eq_zero (hpr:PRPart1 S P ρ θ) {s:Finset (ℕ×ℕ)} (hs:qd S ρ s)
  {f:ℕ→₀ 𝕜} {K:LIPart1} (hf:f.support⊆K.coords S.t₀)
  (hK :∀p∈s,¬ (ρ.entry p.1 p.2).I.Meets K):q1 S ρ θ f s=0:=
 sum_eq_zero λp hp=>by rw [hpr.pair_eq_zero (hs p hp) hf (hK p hp),mul_zero]
theorem two_le_label (hpr:PRPart1 S P ρ θ) (k:ℕ):(2:ℝ)≤ρ.label S k:=by
 exact_mod_cast (hpr.isLabel k).two_le
theorem rpow_neg_half_le_dens (hpr:PRPart1 S P ρ θ) {s:Finset (ℕ×ℕ)} {p:ℕ×ℕ}
  (hp:p∈s):(ρ.label S p.1:ℝ) ^ (-(1/2:ℝ))≤ qe S ρ s:=by
 have hm1:(1:ℝ)≤ρ.label S p.1:=c8 (by norm_num) (hpr.two_le_label p.1)
 have hm0:(0:ℝ) < ρ.label S p.1:=by linarith
 have h1:(ρ.label S p.1:ℝ) ^ (-(1/2:ℝ))≤(ρ.label S p.1:ℝ) ^ (-(1/qb)):=
  a4 hm1 (by norm_num [qb])
 have h2:(ρ.label S p.1:ℝ) ^ (-(1/qb))=((ρ.label S p.1:ℝ))⁻¹ ^ (1/qb):=by
  rw [rpow_neg hm0.le,inv_rpow hm0.le]
 have h3:((ρ.label S p.1:ℝ))⁻¹≤ uV S ρ s:=by
  unfold uV
  exact single_le_sum (f:=λp:ℕ×ℕ=>((ρ.label S p.1:ℝ))⁻¹)
   (λ_ _=>inv_nonneg.2 (Nat.cast_nonneg _)) hp
 have h4:((ρ.label S p.1:ℝ))⁻¹ ^ (1/qb)≤ uV S ρ s ^ (1/qb):=
  c2 (inv_nonneg.2 hm0.le) h3 (by norm_num [qb])
 unfold qe;rw [← h2] at h4
 exact h1.trans h4
theorem norm_sgnCoef_le (hpr:PRPart1 S P ρ θ) (p:ℕ×ℕ) :
  ‖kl S ρ θ p‖≤ bL ρ.root*(ρ.label S p.1:ℝ) ^ (-(1/2:ℝ)):=by
 have h0:0≤ bL ρ.root*(ρ.label S p.1:ℝ) ^ (-(1/2:ℝ)):=
  a8 (qf _) (a7 (Nat.cast_nonneg _) _)
 rw [kl,norm_mul,norm_ofReal,abs_of_nonneg h0]
 exact mul_le_of_le_one_right h0 (hpr.norm_θ _ _)
theorem norm_sgnCoef_le_dens (hpr:PRPart1 S P ρ θ) {s:Finset (ℕ×ℕ)} {p:ℕ×ℕ}
  (hp:p∈s):‖kl S ρ θ p‖≤ bL ρ.root*qe S ρ s:=
 (hpr.norm_sgnCoef_le p).trans
  (a1 (hpr.rpow_neg_half_le_dens hp) (qf _))
theorem norm_pair_le_one (hpr:PRPart1 S P ρ θ) {p:ℕ×ℕ}
  (hp:p.1 < ρ.root ∧ p.2 < ρ.label S p.1) {a:qN 𝕜} (ha:a∈V 𝕜 S) :
  ‖pair a.f (ρ.entry p.1 p.2).x‖≤1:=
 (qDι ha _).trans (hpr.norm_x _ hp.1 _ hp.2)
end PRPart1
theorem uh {T:Set (qN 𝕜)} {e:EntryPart1 𝕜} (he:e.Valid S T)
    {s:Finset (ℕ×ℕ)} {X:ℝ} (hX:0≤ X)
    (h :∀k,e.coef k≠0→‖q1 S ρ θ (e.atom k).f s‖≤ X) :
    ‖q1 S ρ θ e.d s‖≤ X:=by
  rw [t6]
  have hk :∀k,‖e.coef k*q1 S ρ θ (e.atom k).f s‖≤‖e.coef k‖*X:=λk=>by
    by_cases hk:e.coef k=0
    · simp [hk]
    · rw [norm_mul]; exact a1 (h k hk) (a6 _)
  calc _≤‖e.coef 0*q1 S ρ θ (e.atom 0).f s‖+‖e.coef 1*q1 S ρ θ (e.atom 1).f s‖:=
        c6 _ _
    _ ≤‖e.coef 0‖*X+‖e.coef 1‖*X:=c5 (hk 0) (hk 1)
    _ =(‖e.coef 0‖+‖e.coef 1‖)*X:=by ring
    _ ≤1*X:=a2 he.coef_norm hX
    _ =X:=one_mul X
end PRPart1
section Block
variable {P:ℕ → ℕ} {ρ:RCPart1 𝕜} {θ:ℕ → ℕ → 𝕜}
theorem u4 {s:Finset (ℕ×ℕ)} {k:ℕ} (hs:qd S ρ s)
  (hk :∀p∈s,p.1=k) :
  (yv S ρ s k).map ⟨λj:Fin (ρ.label S k)=>(k,(j:ℕ)),
   λj j' h=>Fin.ext (by simpa using congrArg Prod.snd h)⟩=s:=by
 ext p
 simp only [mem_map,yv,mem_filter,mem_univ,true_and]
 constructor
 ·rintro ⟨j,hj,rfl⟩
  exact hj
 ·intro hp
  have h1:=hk p hp
  have h2:=(hs p hp).2
  rw [h1] at h2
  have e:(k,p.2)=p:=Prod.ext h1.symm rfl
  exact ⟨⟨p.2,h2⟩,by simpa [e] using hp,e⟩
theorem km {β:Type*} [AddCommMonoid β] {s:Finset (ℕ×ℕ)} {k:ℕ}
  (hs:qd S ρ s) (hk :∀p∈s,p.1=k) (g:ℕ×ℕ→β) :
  ∑ p∈s,g p=∑ j∈yv S ρ s k,g (k,j):=by
 conv_lhs=>rw [← u4 hs hk]
 rw [sum_map];rfl
theorem yE {s:Finset (ℕ×ℕ)} {k:ℕ} (hs:qd S ρ s)
  (hk :∀p∈s,p.1=k):(yv S ρ s k).card=s.card:=by
 conv_rhs=>rw [← u4 hs hk]
 rw [card_map]
theorem zD {s:Finset (ℕ×ℕ)} {k:ℕ} (hs:qd S ρ s)
  (hk :∀p∈s,p.1=k):s.card≤ρ.label S k:=by
 rw [← yE hs hk]
 exact (card_le_univ _).trans (Fintype.card_fin _).le
theorem kn {s:Finset (ℕ×ℕ)} {k:ℕ} (hs:qd S ρ s)
  (hk :∀p∈s,p.1=k) (f:ℕ→₀ 𝕜) :
  q1 S ρ θ f s=((bL ρ.root:ℝ):𝕜)*pair f
   ((((ρ.label S k:ℝ) ^ (-(1/2:ℝ)):ℝ):𝕜)•
    ∑ j∈yv S ρ s k,θ k j•(ρ.entry k j).x):=by
 rw [q1,km hs hk,qt,qv,mul_sum,
  mul_sum]
 refine a9 rfl λj _=>?_
 simp only [kl,qt];push_cast;ring
theorem wr {s:Finset (ℕ×ℕ)} {k:ℕ} (hk :∀p∈s,p.1=k) :
  uV S ρ s=s.card/ρ.label S k:=by
 unfold uV
 rw [sum_congr rfl (g:=λ_=>((ρ.label S k:ℝ))⁻¹) λp hp=>by rw [hk p hp],
  sum_const,nsmul_eq_mul,div_eq_mul_inv]
theorem PRPart1.mass_le_one (hpr:PRPart1 S P ρ θ) {s:Finset (ℕ×ℕ)} {k:ℕ}
  (hs:qd S ρ s) (hk :∀p∈s,p.1=k):uV S ρ s≤1:=by
 rw [wr hk]
 have h0:(0:ℝ) < ρ.label S k:=c7 (by norm_num) (hpr.two_le_label k)
 rw [div_le_one h0];exact_mod_cast zD hs hk
theorem PRPart1.succFamily (hpr:PRPart1 S P ρ θ) {k:ℕ} (hk:k < ρ.root)
  (H:Finset (Fin (ρ.label S k))) :
  SuccFamilyPart1 S H (λj:Fin (ρ.label S k)=>(ρ.entry k j).x) λj=>(ρ.entry k j).I:=
 ⟨λj _=>hpr.norm_x k hk j j.2,λj _=>(hpr.entry_valid hk j.2).x_support,
  λj _ j' _ hjj'=>hpr.valid.precedes_of_lt hk hjj'
   (by rw [hpr.valid.length_block k hk]; exact j'.2)⟩
theorem PRPart1.norm_evalOn_block_le (hpr:PRPart1 S P ρ θ) {k:ℕ} (hk:k < ρ.root)
  {s:Finset (ℕ×ℕ)} (hs:qd S ρ s) (hsk :∀p∈s,p.1=k) {a:qN 𝕜}
  (ha:a∈V 𝕜 S) (haI:P (ρ.label S k) < a.I.lo) :
  ‖q1 S ρ θ a.f s‖≤ bL ρ.root*min (dN (ρ.label S k) *
   ((s.card:ℝ)/ρ.label S k) ^ pN (ρ.label S k)) (6*√((s.card:ℝ)/ρ.label S k)):=by
 have h:=zI (hpr.ib1 k) (hpr.cutP _)
  (hpr.succFamily hk (yv S ρ s k)) (hpr.sel k hk) (θ:=λj=>θ k j)
  (λj _=>hpr.norm_θ k j) ha haI
 rw [yE hs hsk] at h;rw [kn hs hsk,norm_mul,norm_ofReal,abs_of_nonneg (qf _)]
 exact a1 h (qf _)
theorem PRPart1.norm_evalOn_block_le_dens (hpr:PRPart1 S P ρ θ) {k:ℕ} (hk:k < ρ.root)
  {s:Finset (ℕ×ℕ)} (hs:qd S ρ s) (hsk :∀p∈s,p.1=k) {a:qN 𝕜}
  (ha:a∈V 𝕜 S) (haI:P (ρ.label S k) < a.I.lo) :
  ‖q1 S ρ θ a.f s‖≤ bL ρ.root*dN (ρ.label S k)*qe S ρ s:=by
 refine (hpr.norm_evalOn_block_le hk hs hsk ha haI).trans ?_
 rw [mul_assoc]
 refine a1 ((min_le_left _ _).trans ?_) (qf _)
 refine a1 ?_ (a7 (qz _).le _)
 rw [← wr hsk]
 have hp:1/qb≤ pN (ρ.label S k):=by
  have:=(hpr.isLabel k).epsN_lt
  rw [pN]; norm_num [qb]; linarith
 exact rpow_le_rpow_of_exponent_ge' (wE _) (hpr.mass_le_one hs hsk)
  (by norm_num [qb]) hp
theorem PRPart1.norm_evalOn_block_le_sqrt (hpr:PRPart1 S P ρ θ) {k:ℕ} (hk:k < ρ.root)
  {s:Finset (ℕ×ℕ)} (hs:qd S ρ s) (hsk :∀p∈s,p.1=k) {a:qN 𝕜}
  (ha:a∈V 𝕜 S) (haI:P (ρ.label S k) < a.I.lo) :
  ‖q1 S ρ θ a.f s‖≤ bL ρ.root*(6*√((s.card:ℝ)/ρ.label S k)):=
 (hpr.norm_evalOn_block_le hk hs hsk ha haI).trans
  (a1 (min_le_right _ _) (qf _))
end Block
section Constants
theorem pL {t₀ L:ℕ} (hL:IsLabel t₀ L):1≤ sL L:=
 one_le_rpow (by exact_mod_cast (c8 (by norm_num) hL.two_le:1≤ L))
  (by norm_num)
theorem qA (L:ℕ):0≤ qS L:=
 a8 (a8 (by norm_num) (qf L)) (qF L)
theorem m0 (L:ℕ):1≤ DN L ^ (1/25:ℝ):=
 one_le_rpow (zs L) (by norm_num)
theorem ko (L:ℕ):qS L≤ zZ L:=
 le_mul_of_one_le_left (qA L) (m0 L)
theorem yF (L:ℕ):0≤ zZ L:=(qA L).trans (ko L)
theorem w0 {t₀ L:ℕ} (hL:IsLabel t₀ L):2*bL L≤ qS L/50:=by
 have h:=pL hL
 have hb:=qf L
 unfold qS;nlinarith
theorem kp {t₀ L:ℕ} (hL:IsLabel t₀ L):DN L ^ (1/25:ℝ)≤ L:=by
  have hD1:=zs L
  have hL1:(1:ℝ)≤ L:=by exact_mod_cast (c8 (by norm_num) hL.two_le:1≤ L)
  calc DN L ^ (1/25:ℝ)≤ DN L ^ (1:ℝ):=a4 hD1 (by norm_num)
    _ =DN L:=rpow_one _
    _ ≤(L:ℝ) ^ (1/100:ℝ):=hL.DN_le_rpow
    _ ≤(L:ℝ) ^ (1:ℝ):=a4 hL1 (by norm_num)
    _ =L:=rpow_one _
theorem kM {t₀ L:ℕ} (hL:IsLabel t₀ L) :
    (L:ℝ)*((L:ℝ) ^ (-(10:ℝ))*zZ L)≤ qS L:=by
  have hL1:(1:ℝ)≤ L:=by exact_mod_cast (c8 (by norm_num) hL.two_le:1≤ L)
  have hL0:(0:ℝ) < L:=by linarith
  have hA:=qA L
  have h1:(L:ℝ)*(L:ℝ) ^ (-(10:ℝ))*DN L ^ (1/25:ℝ)≤1:=by
    have e:(L:ℝ)*(L:ℝ) ^ (-(10:ℝ))*(L:ℝ)=(L:ℝ) ^ (-(8:ℝ)):=by
      rw [show (-(8:ℝ))=1+(-(10:ℝ))+1 by norm_num,rpow_add hL0,
        rpow_add hL0,rpow_one]
    calc (L:ℝ)*(L:ℝ) ^ (-(10:ℝ))*DN L ^ (1/25:ℝ)
        ≤(L:ℝ)*(L:ℝ) ^ (-(10:ℝ))*(L:ℝ):=
          a1 (kp hL) (by positivity)
      _ =(L:ℝ) ^ (-(8:ℝ)):=e
      _ ≤1:=rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  calc (L:ℝ)*((L:ℝ) ^ (-(10:ℝ))*zZ L)
      = ((L:ℝ)*(L:ℝ) ^ (-(10:ℝ))*DN L ^ (1/25:ℝ))*qS L:=by
        rw [zZ]; ring
    _ ≤1*qS L:=a2 h1 hA
    _ =qS L:=one_mul _
end Constants
section Initial
variable {P:ℕ → ℕ} {ρ:RCPart1 𝕜} {θ:ℕ → ℕ → 𝕜}
theorem PRPart1.norm_evalOn_le_card (hpr:PRPart1 S P ρ θ) {s:Finset (ℕ×ℕ)}
    (hs:qd S ρ s) {a:qN 𝕜} (ha:a∈V 𝕜 S) :
    ‖q1 S ρ θ a.f s‖≤
      ((s.filter λp=>(ρ.entry p.1 p.2).I.Meets a.I).card:ℝ) *
        (bL ρ.root*qe S ρ s):=by
  rw [hpr.evalOn_eq_filter hs (q2 S a ha).support_subset_I];unfold q1
  have h0:0≤ bL ρ.root*qe S ρ s:=a8 (qf _) (qa _)
  calc _≤∑ p∈s.filter (λp=>(ρ.entry p.1 p.2).I.Meets a.I),
        ‖kl S ρ θ p*pair a.f (ρ.entry p.1 p.2).x‖:=c4 _ _
    _ ≤∑ p∈s.filter (λp=>(ρ.entry p.1 p.2).I.Meets a.I),bL ρ.root*qe S ρ s:=by
        refine a0 λp hp=>?_
        have hps:=(mem_filter.1 hp).1
        rw [norm_mul]
        calc _≤(bL ρ.root*qe S ρ s)*1:=
              c3 (hpr.norm_sgnCoef_le_dens hps) (hpr.norm_pair_le_one (hs p hps) ha)
                (a6 _) h0
          _ =_:=mul_one _
    _ =_:=by rw [sum_const,nsmul_eq_mul]
theorem PRPart1.norm_evalOn_le_two (hpr:PRPart1 S P ρ θ) {s:Finset (ℕ×ℕ)}
  (hs:qd S ρ s) {a:qN 𝕜} (ha:a∈V 𝕜 S) (hI:a.I.hi≤ a.I.lo+1) :
  ‖q1 S ρ θ a.f s‖≤2*bL ρ.root*qe S ρ s:=by
 refine (hpr.norm_evalOn_le_card hs ha).trans ?_
 have hc:=LIPart1.l1 (s:=s)
  (I:=λp=>(ρ.entry p.1 p.2).I)
  (λp hp p' hp' hne=>hpr.nm1 (hs p hp) (hs p' hp') hne) a.I
 have hc':((s.filter λp=>(ρ.entry p.1 p.2).I.Meets a.I).card:ℝ)≤2:=by
  exact_mod_cast hc.trans (by omega)
 rw [mul_assoc]
 exact a2 hc' (a8 (qf _) (qa _))
theorem PRPart1.indBound_initial (hpr:PRPart1 S P ρ θ) {a:qN 𝕜}
  (ha:a∈qC 𝕜 S):y5 S ρ θ a:=by
 have haV:a∈V 𝕜 S:=qJ ha
 have key :∀s,qd S ρ s→‖q1 S ρ θ a.f s‖≤2*bL ρ.root*qe S ρ s:=by
  intro s hs
  rcases ha with ((⟨j,rfl⟩ | ⟨t,i,ht,rfl⟩) | ⟨hf0,-,-⟩)
  ·exact hpr.norm_evalOn_le_two hs haV (by simp [qr,LIPart1.single])
  ·exact hpr.norm_evalOn_le_two hs haV (by simp [kf,LIPart1.pairOf])
  ·rw [hf0,p6,norm_zero]
   exact a8 (a8 (by norm_num) (qf _)) (qa _)
 intro s hs
 have h2:=key s hs
 have hA:=w0 hpr.isLabel_root
 have hA0:=qA ρ.root
 have hR:=qa (S:=S) (ρ:=ρ) s
 have wk:‖q1 S ρ θ a.f s‖≤ qS ρ.root*qe S ρ s:=
  h2.trans (a2 (by linarith) hR)
 exact ⟨wk.trans (a2 (ko _) hR),λ_=>wk⟩
end Initial
section Group
variable {P:ℕ → ℕ} {ρ:RCPart1 𝕜} {θ:ℕ → ℕ → 𝕜}
theorem z3 {ι:Type*} (t:Finset ι) (α z:ι→𝕜)
    (hα:∑ l∈t,‖α l‖ ^ qg≤1) (sl:ι→Finset (ℕ×ℕ)) {s:Finset (ℕ×ℕ)}
    (kD :∀l∈t,sl l⊆s)
    (je :∀l∈t,∀l' ∈t,l≠l' →Disjoint (sl l) (sl l')) {X:ℝ} (hX:0≤ X)
    (hz :∀l∈t,‖z l‖≤ X*qe S ρ (sl l)) :
    ‖∑ l∈t,α l*z l‖≤ X*qe S ρ s:=by
  classical
  have h1:=norm_sum_mul_le_of_sum_rpow_le_one t α z y4 hα
  have hq0:(0:ℝ)≤ qb:=qT.le
  have h2:∑ l∈t,‖z l‖ ^ qb≤ X ^ qb*uV S ρ s:=by
    calc ∑ l∈t,‖z l‖ ^ qb≤∑ l∈t,X ^ qb*uV S ρ (sl l):=by
          refine a0 λl hl=>?_
          calc ‖z l‖ ^ qb≤(X*qe S ρ (sl l)) ^ qb:=
                c2 (a6 _) (hz l hl) hq0
            _ =X ^ qb*uV S ρ (sl l):=by
                rw [mul_rpow hX (qa _),mR]
      _ =X ^ qb*uV S ρ (t.biUnion sl):=by
          rw [← mul_sum];congr 1;unfold uV;rw [sum_biUnion]
          intro l hl l' hl' hne
          exact je l hl l' hl' hne
      _ ≤ X ^ qb*uV S ρ s:=
          a1 (mQ (biUnion_subset.2 kD))
            (a7 hX _)
  have h3:(∑ l∈t,‖z l‖ ^ qb) ^ (1/qb)≤(X ^ qb*uV S ρ s) ^ (1/qb):=
    c2 (c0 λ_ _=>a7 (a6 _) _) h2
      (by norm_num [qb])
  have h4:(X ^ qb*uV S ρ s) ^ (1/qb)=X*qe S ρ s:=by
    rw [mul_rpow (rpow_nonneg hX _) (wE _),← rpow_mul hX,
      mul_one_div_cancel qT.ne',rpow_one,qe]
  exact h1.trans (h3.trans h4.le)
theorem PRPart1.sum_rpow_pair_le (hpr:PRPart1 S P ρ θ) {G:GADPart1 𝕜}
    (hG:G.Valid S (V 𝕜 S)) {p:ℕ×ℕ} (hp:p.1 < ρ.root ∧ p.2 < ρ.label S p.1) :
    ∑ l∈G.s,‖pair (G.ch l).f (ρ.entry p.1 p.2).x‖ ^ qb≤ q3⁻¹ ^ qb:=by
  classical
  let v:ℕ→↥(V 𝕜 S):=λl=>
    if hl:l∈G.s then ⟨G.ch l,hG.ch_mem l hl⟩ else ⟨qr 𝕜 S 0,qi 0⟩
  have hv :∀l∈G.s,(v l).1=G.ch l:=λl hl=>by simp [v,hl]
  have h:=qR S (s:=G.s) v (λl hl l' hl' h=>by
    rw [hv l hl,hv l' hl']; exact hG.successive l hl l' hl' h) (ι 𝕜 S (ρ.entry p.1 p.2).x)
  have e :∀l∈G.s,‖q0 𝕜 S (v l) (ι 𝕜 S (ρ.entry p.1 p.2).x)‖ =
      ‖pair (G.ch l).f (ρ.entry p.1 p.2).x‖:=λl hl=>by rw [atomEval_ι,hv l hl]
  rw [sum_congr rfl λl hl=>by rw [e l hl]] at h
  have hc:(0:ℝ)≤ q3⁻¹:=inv_nonneg.2 q9.le
  have h':(∑ l∈G.s,‖pair (G.ch l).f (ρ.entry p.1 p.2).x‖ ^ qb) ^ (1/qb)≤
      q3⁻¹:=
    h.trans (mul_le_of_le_one_right hc (hpr.norm_x _ hp.1 _ hp.2))
  have hS0:0≤∑ l∈G.s,‖pair (G.ch l).f (ρ.entry p.1 p.2).x‖ ^ qb:=
    c0 λ_ _=>a7 (a6 _) _
  calc ∑ l∈G.s,‖pair (G.ch l).f (ρ.entry p.1 p.2).x‖ ^ qb
      = ((∑ l∈G.s,‖pair (G.ch l).f (ρ.entry p.1 p.2).x‖ ^ qb) ^ (1/qb)) ^ qb:=by
        rw [← rpow_mul hS0,one_div_mul_cancel qT.ne',rpow_one]
    _ ≤ q3⁻¹ ^ qb:=c2 (a7 hS0 _) h' qT.le
theorem PRPart1.coef_rpow_le (hpr:PRPart1 S P ρ θ) (k:ℕ) :
    (bL ρ.root*(ρ.label S k:ℝ) ^ (-(1/2:ℝ))) ^ qb≤
      bL ρ.root ^ qb*((ρ.label S k:ℝ))⁻¹:=by
  have hm1:(1:ℝ)≤ρ.label S k:=c8 (by norm_num) (hpr.two_le_label k)
  have hm0:(0:ℝ) < ρ.label S k:=by linarith
  rw [mul_rpow (qf _) (rpow_nonneg hm0.le _),← rpow_mul hm0.le]
  refine a1 ?_ (a7 (qf _) _)
  calc (ρ.label S k:ℝ) ^ (-(1/2:ℝ)*qb)≤(ρ.label S k:ℝ) ^ (-1:ℝ):=
        a4 hm1 (by norm_num [qb])
    _ =((ρ.label S k:ℝ))⁻¹:=rpow_neg_one _
theorem PRPart1.norm_sum_evalOn_cross_le (hpr:PRPart1 S P ρ θ) {G:GADPart1 𝕜}
    (hG:G.Valid S (V 𝕜 S)) {s:Finset (ℕ×ℕ)} (hs:qd S ρ s)
    (h2 :∀l∈G.s,(s.filter λp=>(ρ.entry p.1 p.2).I.Meets (G.ch l).J).card≤2) :
    ‖∑ l∈G.s,G.α l*q1 S ρ θ (G.ch l).f s‖≤2*q3⁻¹*bL ρ.root*qe S ρ s:=by
  classical
  set L:=ρ.root
  set C:ℕ→Finset (ℕ×ℕ):=λl=>
    s.filter λp=>(ρ.entry p.1 p.2).I.Meets (G.ch l).J with hC
  set y:ℕ×ℕ→ℕ→ℝ:=λp l=>
    bL L*(ρ.label S p.1:ℝ) ^ (-(1/2:ℝ))*‖pair (G.ch l).f (ρ.entry p.1 p.2).x‖ with hy
  have hc0 :∀p:ℕ×ℕ,0≤ bL L*(ρ.label S p.1:ℝ) ^ (-(1/2:ℝ)):=λp=>
    a8 (qf _) (a7 (Nat.cast_nonneg _) _)
  have hy0 :∀p l,0≤ y p l:=λp l=>a8 (hc0 p) (a6 _)
  have hq1:(1:ℝ)≤ qb:=by norm_num [qb]
  have hq0:(0:ℝ)≤ qb:=by norm_num [qb]
  have hz :∀l∈G.s,‖q1 S ρ θ (G.ch l).f s‖ ^ qb≤
      2 ^ (qb-1)*∑ p∈s,y p l ^ qb:=by
    intro l hl
    have ut:=(q2 S _ (hG.ch_mem l hl)).ss1
    rw [hpr.evalOn_eq_filter hs ut]
    have hle:‖q1 S ρ θ (G.ch l).f (C l)‖≤∑ p∈C l,y p l:=by
      unfold q1
      refine (c4 _ _).trans (a0 λp _=>?_)
      rw [norm_mul]
      exact a2 (hpr.norm_sgnCoef_le p) (a6 _)
    have zG:((C l).card:ℝ) ^ (qb-1)≤2 ^ (qb-1):=
      c2 (Nat.cast_nonneg _) (by exact_mod_cast h2 l hl) (by linarith)
    calc ‖q1 S ρ θ (G.ch l).f (C l)‖ ^ qb≤(∑ p∈C l,y p l) ^ qb:=
          c2 (a6 _) hle hq0
      _ ≤((C l).card:ℝ) ^ (qb-1)*∑ p∈C l,y p l ^ qb:=
          rpow_sum_le_const_mul_sum_rpow_of_nonneg (C l) hq1 λp _=>hy0 p l
      _ ≤2 ^ (qb-1)*∑ p∈s,y p l ^ qb:=
          c3 zG (a3 (c1 _ _)
            λp _ _=>a7 (hy0 p l) _)
            (c0 λp _=>a7 (hy0 p l) _)
            (a7 (by norm_num) _)
  have wP:∑ l∈G.s,‖q1 S ρ θ (G.ch l).f s‖ ^ qb≤
      (2*q3⁻¹*bL L*qe S ρ s) ^ qb:=by
    have hp :∀p∈s,∑ l∈G.s,y p l ^ qb≤ bL L ^ qb*((ρ.label S p.1:ℝ))⁻¹ *
        q3⁻¹ ^ qb:=by
      intro p hp
      calc ∑ l∈G.s,y p l ^ qb=(bL L*(ρ.label S p.1:ℝ) ^ (-(1/2:ℝ))) ^ qb *
            ∑ l∈G.s,‖pair (G.ch l).f (ρ.entry p.1 p.2).x‖ ^ qb:=by
            rw [mul_sum]
            exact a9 rfl λl _=>mul_rpow (hc0 p) (a6 _)
        _ ≤ bL L ^ qb*((ρ.label S p.1:ℝ))⁻¹*q3⁻¹ ^ qb:=
            c3 (hpr.coef_rpow_le p.1) (hpr.sum_rpow_pair_le hG (hs p hp))
              (c0 λ_ _=>a7 (a6 _) _)
              (a8 (a7 (qf _) _) (inv_nonneg.2 (Nat.cast_nonneg _)))
    have h2q:(2:ℝ) ^ (qb-1)≤2 ^ qb:=
      a4 (by norm_num) (by linarith)
    calc ∑ l∈G.s,‖q1 S ρ θ (G.ch l).f s‖ ^ qb
        ≤∑ l∈G.s,2 ^ (qb-1)*∑ p∈s,y p l ^ qb:=a0 hz
      _ =2 ^ (qb-1)*∑ p∈s,∑ l∈G.s,y p l ^ qb:=by
          rw [← mul_sum,sum_comm]
      _ ≤2 ^ qb*∑ p∈s,bL L ^ qb*((ρ.label S p.1:ℝ))⁻¹*q3⁻¹ ^ qb:=
          c3 h2q (a0 hp)
            (c0 λp _=>c0 λl _=>
              a7 (hy0 p l) _) (a7 (by norm_num) _)
      _ =2 ^ qb*q3⁻¹ ^ qb*bL L ^ qb*uV S ρ s:=by
          rw [uV,mul_sum,mul_sum]
          exact a9 rfl λp _=>by ring
      _ =(2*q3⁻¹*bL L*qe S ρ s) ^ qb:=by
          have hc':(0:ℝ)≤ q3⁻¹:=inv_nonneg.2 q9.le
          rw [mul_rpow (mul_nonneg (mul_nonneg (by norm_num) hc') (qf _))
              (qa _),
            mul_rpow (a8 (by norm_num) hc') (qf _),
            mul_rpow (by norm_num) hc',mR]
  have hX:0≤2*q3⁻¹*bL L*qe S ρ s:=
    a8 (a8 (a8 (by norm_num) (inv_nonneg.2 q9.le))
      (qf _)) (qa _)
  have h1:=norm_sum_mul_le_of_sum_rpow_le_one G.s G.α (λl=>q1 S ρ θ (G.ch l).f s)
    y4 hG.α_norm
  refine h1.trans ?_
  calc (∑ l∈G.s,‖q1 S ρ θ (G.ch l).f s‖ ^ qb) ^ (1/qb)
      ≤((2*q3⁻¹*bL L*qe S ρ s) ^ qb) ^ (1/qb):=
        c2 (c0 λ_ _=>a7 (a6 _) _)
          wP (by norm_num [qb])
    _ =2*q3⁻¹*bL L*qe S ρ s:=by
        rw [← rpow_mul hX,mul_one_div_cancel qT.ne',rpow_one]
theorem PRPart1.card_filter_not_singleBlock_le (hpr:PRPart1 S P ρ θ) {s:Finset (ℕ×ℕ)}
  (hs:qd S ρ s) {t:Finset ℕ} {J:ℕ→LIPart1}
  (hJ :∀l∈t,∀l' ∈t,l < l' →(J l).Precedes (J l')) (sl:ℕ→Finset (ℕ×ℕ))
  (hsl :∀l∈t,sl l⊆s)
  (pe :∀l∈t,∀p∈sl l,(ρ.entry p.1 p.2).I.Meets (J l)) :
  (t.filter λl=>¬ qu (sl l)).card≤ρ.root:=by
 classical
 have dc :∀l∈t,∀l' ∈t,l < l' →∀p∈sl l,∀p' ∈sl l',p.1≤ p'.1:=by
  intro l hl l' hl' hll' p hp p' hp'
  by_contra h
  push Not at h
  have h1:=hpr.precedes (hs p' (hsl l' hl' hp')) (hs p (hsl l hl hp)) (Or.inl h)
  have h2:=pe l hl p hp
  have h3:=pe l' hl' p' hp'
  have h4:=hJ l hl l' hl' hll'
  unfold LIPart1.Precedes at h1 h4;unfold LIPart1.Meets at h2 h3;omega
 set φ:ℕ→ℕ:=λl=>sInf {k | ∃p∈sl l,p.1=k} with hφ
 have hφmem :∀l,(sl l).Nonempty→∃p∈sl l,p.1=φ l:=by
  intro l ⟨p,hp⟩
  have hne:({k | ∃p∈sl l,p.1=k}:Set ℕ).Nonempty:=⟨p.1,p,hp,rfl⟩
  exact Nat.sInf_mem hne
 have hφle :∀l,∀p∈sl l,φ l≤ p.1:=λl p hp=>
  Nat.sInf_le (s:={k | ∃p∈sl l,p.1=k})
   (show∃p' ∈sl l,p'.1=p.1 from ⟨p,hp,rfl⟩)
 have mY :∀l,¬ qu (sl l)→∃p∈sl l,φ l < p.1:=by
  intro l hl
  unfold qu at hl
  push Not at hl
  obtain ⟨p,hp,p',hp',hne⟩:=hl
  rcases eq_or_ne p.1 (φ l) with h | h
  ·exact ⟨p',hp',lt_of_le_of_ne (hφle l p' hp') (λh'=>hne (h.trans h'))⟩
  ·exact ⟨p,hp,lt_of_le_of_ne (hφle l p hp) (Ne.symm h)⟩
 have mH :∀l∈t.filter (λl=>¬ qu (sl l)),φ l∈range ρ.root:=by
  intro l hl
  obtain ⟨hlt,hl2⟩:=mem_filter.1 hl
  obtain ⟨p,hp,_⟩:=mY l hl2
  obtain ⟨p₀,hp₀,hp₀φ⟩:=hφmem l ⟨p,hp⟩
  rw [mem_range,← hp₀φ]
  exact (hs p₀ (hsl l hlt hp₀)).1
 have ml:Set.InjOn φ (t.filter λl=>¬ qu (sl l):Finset ℕ):=by
  intro l hl l' hl' heq
  obtain ⟨hlt,hl2⟩:=mem_filter.1 hl
  obtain ⟨hlt',hl2'⟩:=mem_filter.1 hl'
  by_contra hne
  have key :∀a∈t,∀b∈t,a < b→¬ qu (sl a)→¬ qu (sl b)→
    φ a≠φ b:=by
   intro a ha b hb hab hna hnb hφab
   obtain ⟨p,hp,hpφ⟩:=mY a hna
   obtain ⟨p',hp',_⟩:=mY b hnb
   obtain ⟨p₀,hp₀,hp₀φ⟩:=hφmem b ⟨p',hp'⟩
   have:=dc a ha b hb hab p hp p₀ hp₀
   omega
  rcases lt_or_gt_of_ne hne with h | h
  ·exact key l hlt l' hlt' h hl2 hl2' heq
  ·exact key l' hlt' l hlt h hl2' hl2 heq.symm
 have:=card_le_card_of_injOn φ mH ml
 rwa [card_range] at this
theorem PRPart1.indBound_group (hpr:PRPart1 S P ρ θ) {T:Set (qN 𝕜)} (hT:T⊆V 𝕜 S)
    (ih :∀b∈T,y5 S ρ θ b) {a:qN 𝕜} (ha:a∈y7 S T) :
    y5 S ρ θ a:=by
  classical
  obtain ⟨G,hG,hf,hadm⟩:=ha
  have hGV:=hG.mono S hT
  intro s hs
  set L:=ρ.root
  have hL:=hpr.isLabel_root
  set cr:ℕ×ℕ→Prop:=λp=>∃l∈G.s,∃l' ∈G.s,l≠l' ∧
    (ρ.entry p.1 p.2).I.Meets (G.ch l).J ∧ (ρ.entry p.1 p.2).I.Meets (G.ch l').J with hcr
  set sc:=s.filter cr with hsc
  set sl:ℕ→Finset (ℕ×ℕ):=λl=>
    s.filter λp=>(ρ.entry p.1 p.2).I.Meets (G.ch l).J ∧ ¬ cr p with hsl
  have bO:sc⊆s:=c1 _ _
  have tu :∀l∈G.s,sl l⊆s:=λl _=>c1 _ _
  have je :∀l∈G.s,∀l' ∈G.s,l≠l' →Disjoint (sl l) (sl l'):=by
    intro l hl l' hl' hne
    rw [disjoint_left]
    intro p hp hp'
    obtain ⟨-,hpl,hpc⟩:=mem_filter.1 hp
    obtain ⟨-,hpl',-⟩:=mem_filter.1 hp'
    exact hpc ⟨l,hl,l',hl',hne,hpl,hpl'⟩
  have tl :∀l∈G.s,q1 S ρ θ (G.ch l).f s =
      q1 S ρ θ (G.ch l).f sc+q1 S ρ θ (G.ch l).f (sl l):=by
    intro l hl
    have ut:=(q2 S _ (hGV.ch_mem l hl)).ss1
    rw [← vq (G.ch l).f s cr,
      hpr.evalOn_eq_filter (hs.filter _) ut (f:=(G.ch l).f) (s:=s.filter λp=>¬ cr p),
      filter_filter]
    congr 2
    exact filter_congr λp _=>and_comm
  have e:q1 S ρ θ a.f s=((q3:ℝ):𝕜)*∑ l∈G.s,G.α l*q1 S ρ θ (G.ch l).f sc +
      ((q3:ℝ):𝕜)*∑ l∈G.s,G.α l*q1 S ρ θ (G.ch l).f (sl l):=by
    rw [hf,mu,← mul_add,← sum_add_distrib];congr 1
    exact a9 rfl λl hl=>by rw [tl l hl,mul_add]
  have mX:‖∑ l∈G.s,G.α l*q1 S ρ θ (G.ch l).f sc‖≤
      2*q3⁻¹*bL L*qe S ρ s:=by
    refine (hpr.norm_sum_evalOn_cross_le hGV (hs.mono bO) λl hl=>?_).trans
      (a1 (yS bO)
        (a8 (a8 (by norm_num) (inv_nonneg.2 q9.le)) (qf _)))
    refine c8 (card_le_card ?_) (LIPart1.l4 (s:=s)
      (t:=G.s) (I:=λp=>(ρ.entry p.1 p.2).I) (K:=λl=>(G.ch l).J)
      (λp hp p' hp' hne=>hpr.nm1 (hs p hp) (hs p' hp') hne) hGV.successive hl)
    intro p hp
    obtain ⟨hpsc,hpl⟩:=mem_filter.1 hp
    obtain ⟨hps,l₁,hl₁,l₂,hl₂,hne,h₁,h₂⟩:=mem_filter.1 hpsc
    refine mem_filter.2 ⟨hps,hpl,?_⟩
    by_cases h:l₁=l
    · exact ⟨l₂,hl₂,λh'=>hne (h.trans h'.symm),h₂⟩
    · exact ⟨l₁,hl₁,h,h₁⟩
  have mJ :∀l∈G.s,qd S ρ (sl l):=λl hl=>hs.mono (tu l hl)
  have pe :∀l∈G.s,∀p∈sl l,(ρ.entry p.1 p.2).I.Meets (G.ch l).J:=
    λl _ p hp=>(mem_filter.1 hp).2.1
  have d5:‖∑ l∈G.s,G.α l*q1 S ρ θ (G.ch l).f (sl l)‖≤ zZ L*qe S ρ s:=
    z3 G.s G.α _ hG.α_norm sl tu je (yF L)
      λl hl=>(ih _ (hG.ch_mem l hl) (sl l) (mJ l hl)).1
  have hc:=q9
  have hR:=qa (S:=S) (ρ:=ρ) s
  have hb:=qf L
  have hA2:=w0 hL
  have hAB:=ko L
  have hA0:=qA L
  have pY :∀X:ℝ,‖∑ l∈G.s,G.α l*q1 S ρ θ (G.ch l).f (sl l)‖≤ X→
      ‖q1 S ρ θ a.f s‖≤2*bL L*qe S ρ s+q3*X:=by
    intro X hX
    rw [e]
    refine (c6 _ _).trans ?_
    rw [norm_mul,norm_mul,norm_ofReal,abs_of_pos hc]
    have h1:q3*‖∑ l∈G.s,G.α l*q1 S ρ θ (G.ch l).f sc‖≤
        2*bL L*qe S ρ s:=by
      calc q3*‖∑ l∈G.s,G.α l*q1 S ρ θ (G.ch l).f sc‖
          ≤ q3*(2*q3⁻¹*bL L*qe S ρ s):=a1 mX hc.le
        _ =2*bL L*qe S ρ s:=by field_simp
    linarith [mul_le_mul_of_nonneg_left hX hc.le]
  refine ⟨?_,λhcase=>?_⟩
  ·
    refine (pY _ d5).trans ?_
    have:2*bL L*qe S ρ s≤ zZ L*qe S ρ s/2:=by
      have:=a2 (hA2.trans (by linarith:qS L/50≤ zZ L/2)) hR
      linarith
    have h':q3*(zZ L*qe S ρ s)≤ zZ L*qe S ρ s/2:=by
      rw [q3]; nlinarith [yF L]
    linarith
  · by_cases wj:qu s
    ·
      have db:‖∑ l∈G.s,G.α l*q1 S ρ θ (G.ch l).f (sl l)‖≤ qS L*qe S ρ s:=
        z3 G.s G.α _ hG.α_norm sl tu je hA0 λl hl=>
          (ih _ (hG.ch_mem l hl) (sl l) (mJ l hl)).2 (Or.inr (wj.mono (tu l hl)))
      refine (pY _ db).trans ?_
      have:2*bL L*qe S ρ s≤ qS L*qe S ρ s/50:=by
        have:=a2 hA2 hR
        linarith
      have h':q3*(qS L*qe S ρ s)≤ qS L*qe S ρ s/10:=by
        rw [q3]; nlinarith
      nlinarith
    ·
      have hτ:qy L < a.I.lo:=by
        rcases hcase with h | h
        · exact h
        · exact absurd h wj
      have hL1:(1:ℝ)≤ L:=by exact_mod_cast (c8 (by norm_num) hL.two_le:1≤ L)
      have hα :∀l∈G.s,‖G.α l‖≤(L:ℝ) ^ (-(10:ℝ)):=λl hl=>by
        refine (hadm.left l hl).trans ((exp_le_exp.2 ?_).trans hL.exp_le)
        have:(qy L:ℝ)≤ a.I.lo:=by exact_mod_cast hτ.le
        linarith
      set t1:=G.s.filter λl=>qu (sl l)
      set t2:=G.s.filter λl=>¬ qu (sl l)
      have pD:t1⊆G.s:=c1 _ _
      have bw:t2⊆G.s:=c1 _ _
      have h1:‖∑ l∈t1,G.α l*q1 S ρ θ (G.ch l).f (sl l)‖≤ qS L*qe S ρ s:=
        z3 t1 G.α _ (c8 (a3 pD
          λ_ _ _=>a7 (a6 _) _) hG.α_norm) sl
          (λl hl=>tu l (pD hl)) (λl hl l' hl'=>je l (pD hl) l' (pD hl'))
          hA0 λl hl=>(ih _ (hG.ch_mem l (pD hl)) (sl l) (mJ l (pD hl))).2
            (Or.inr (mem_filter.1 hl).2)
      have zG:(t2.card:ℝ)≤ L:=by
        exact_mod_cast hpr.card_filter_not_singleBlock_le hs hGV.successive sl tu pe
      have h2:‖∑ l∈t2,G.α l*q1 S ρ θ (G.ch l).f (sl l)‖≤
          (L:ℝ)*((L:ℝ) ^ (-(10:ℝ))*zZ L)*qe S ρ s:=by
        calc ‖∑ l∈t2,G.α l*q1 S ρ θ (G.ch l).f (sl l)‖
            ≤∑ l∈t2,‖G.α l*q1 S ρ θ (G.ch l).f (sl l)‖:=c4 _ _
          _ ≤∑ l∈t2,(L:ℝ) ^ (-(10:ℝ))*zZ L*qe S ρ s:=by
              refine a0 λl hl=>?_
              have hlG:=bw hl
              rw [norm_mul,mul_assoc]
              exact c3 (hα l hlG) ((ih _ (hG.ch_mem l hlG) (sl l)
                (mJ l hlG)).1.trans (a1 (yS (tu l hlG))
                  (yF L))) (a6 _) (a7 (by linarith) _)
          _ =(t2.card:ℝ)*((L:ℝ) ^ (-(10:ℝ))*zZ L*qe S ρ s):=by
              rw [sum_const,nsmul_eq_mul]
          _ ≤(L:ℝ)*((L:ℝ) ^ (-(10:ℝ))*zZ L*qe S ρ s):=
              a2 zG (a8 (a8
                (a7 (by linarith) _) (yF L)) hR)
          _ =(L:ℝ)*((L:ℝ) ^ (-(10:ℝ))*zZ L)*qe S ρ s:=by ring
      have h12:‖∑ l∈G.s,G.α l*q1 S ρ θ (G.ch l).f (sl l)‖≤
          qS L*qe S ρ s+qS L*qe S ρ s:=by
        rw [← sum_filter_add_sum_filter_not G.s (λl=>qu (sl l))]
        refine (c6 _ _).trans (c5 h1 (h2.trans ?_))
        exact a2 (kM hL) hR
      refine (pY _ h12).trans ?_
      have:2*bL L*qe S ρ s≤ qS L*qe S ρ s/50:=by
        have:=a2 hA2 hR
        linarith
      have h':q3*(qS L*qe S ρ s+qS L*qe S ρ s)≤
          qS L*qe S ρ s/5:=by
        rw [q3]; nlinarith
      nlinarith
end Group
end NAPart1.CN
end
section
namespace NAPart1.CN
variable {𝕜:Type*} [RCLike 𝕜] {S:Setup}
section Numerics
theorem vr {n r:ℕ} (hr:1≤ r) (hrn:r≤ n) :
    qp n r*r≤√(n:ℝ):=by
  have hr0:(0:ℝ) < r:=by exact_mod_cast hr
  have hn0:(0:ℝ) < n:=c7 hr0 (by exact_mod_cast hrn)
  have hD0:=qz n
  have hp:pN n≤1/2:=po n
  have e:qp n r*r=(DN n)⁻¹*(r:ℝ) ^ (1-pN n):=by
    rw [qp,rpow_sub hr0,rpow_one,rpow_neg hr0.le];field_simp
  have h1:(r:ℝ) ^ (1-pN n)≤(n:ℝ) ^ (1-pN n):=
    c2 hr0.le (by exact_mod_cast hrn) (by linarith)
  have h2:(n:ℝ) ^ (1-pN n)=√(n:ℝ)*DN n:=by
    rw [pN,show 1-(1/2-jH n)=1/2+jH n by ring,rpow_add hn0,
      sqrt_eq_rpow,DN]
  rw [e]
  calc (DN n)⁻¹*(r:ℝ) ^ (1-pN n)≤(DN n)⁻¹*(√(n:ℝ)*DN n):=
        a1 (h1.trans h2.le) (inv_nonneg.2 hD0.le)
    _ =√(n:ℝ):=by field_simp
theorem kq {m r:ℕ} (hr:1≤ r) (hrm:r≤ m) :
  qp m r*√(r:ℝ)≤1:=by
 have hr0:(0:ℝ) < r:=by exact_mod_cast hr
 have hD0:=qz m
 have e:qp m r*√(r:ℝ)=(DN m)⁻¹*(r:ℝ) ^ jH m:=by
  rw [qp,sqrt_eq_rpow,mul_assoc,← rpow_add hr0,pN];congr 2;ring
 rw [e,inv_mul_le_iff₀ hD0,mul_one]
 exact c2 hr0.le (by exact_mod_cast hrm) (ze m)
theorem j8 {t₀ m r h:ℕ} (hm:IsLabel t₀ m) (hr:1≤ r) (hrm:r≤ m) :
    qp m r*((m:ℝ) ^ (-(1/2:ℝ))*(q3⁻¹*((h:ℝ) ^ (1/qb) *
      (2*(r:ℝ)) ^ (1/qg))))≤20*((h:ℝ)/m) ^ (1/qb):=by
  have hr0:(0:ℝ) < r:=by exact_mod_cast hr
  have hm0:(0:ℝ) < m:=c7 hr0 (by exact_mod_cast hrm)
  have hD0:=qz m
  have hε:=hm.epsN_lt
  have hε0:=ze m
  have hh0:(0:ℝ)≤ h:=Nat.cast_nonneg h
  have h1:(r:ℝ) ^ (1/qg-pN m)≤(m:ℝ) ^ (1/qg-pN m):=
    c2 hr0.le (by exact_mod_cast hrm) (by rw [pN]; norm_num [qg]; linarith)
  have h2:(m:ℝ) ^ (1/qg-pN m)*(m:ℝ) ^ (-(1/2:ℝ)) =
      DN m*(m:ℝ) ^ (-(1/qb)):=by
    rw [← rpow_add hm0,DN,← rpow_add hm0,pN];congr 1
    norm_num [qg,qb]
    ring
  have h3:((h:ℝ)/m) ^ (1/qb)=(h:ℝ) ^ (1/qb)*(m:ℝ) ^ (-(1/qb)):=by
    rw [div_rpow hh0 hm0.le,rpow_neg hm0.le,div_eq_mul_inv]
  have h4:(2:ℝ) ^ (1/qg)≤2:=by
    calc (2:ℝ) ^ (1/qg)≤2 ^ (1:ℝ):=
          a4 (by norm_num) (by norm_num [qg])
      _ =2:=rpow_one 2
  have e:qp m r*((m:ℝ) ^ (-(1/2:ℝ))*(q3⁻¹*((h:ℝ) ^ (1/qb) *
      (2*(r:ℝ)) ^ (1/qg)))) =
      q3⁻¹*(2:ℝ) ^ (1/qg)*(DN m)⁻¹*(h:ℝ) ^ (1/qb) *
        ((r:ℝ) ^ (1/qg-pN m)*(m:ℝ) ^ (-(1/2:ℝ))):=by
    rw [qp,mul_rpow (by norm_num) hr0.le,rpow_sub hr0,rpow_neg hr0.le]
    field_simp
  rw [e,h3]
  have hc:q3⁻¹=10:=by norm_num [q3]
  have hmq:0≤(m:ℝ) ^ (-(1/qb)):=a7 hm0.le _
  have hhq:0≤(h:ℝ) ^ (1/qb):=a7 hh0 _
  have h5:(r:ℝ) ^ (1/qg-pN m)*(m:ℝ) ^ (-(1/2:ℝ))≤
      DN m*(m:ℝ) ^ (-(1/qb)):=by
    rw [← h2]
    exact a2 h1 (a7 hm0.le _)
  calc q3⁻¹*(2:ℝ) ^ (1/qg)*(DN m)⁻¹*(h:ℝ) ^ (1/qb) *
        ((r:ℝ) ^ (1/qg-pN m)*(m:ℝ) ^ (-(1/2:ℝ)))
      ≤ q3⁻¹*(2:ℝ) ^ (1/qg)*(DN m)⁻¹*(h:ℝ) ^ (1/qb) *
        (DN m*(m:ℝ) ^ (-(1/qb))):=
        a1 h5 (by rw [hc]; positivity)
    _ =q3⁻¹*(2:ℝ) ^ (1/qg)*((h:ℝ) ^ (1/qb)*(m:ℝ) ^ (-(1/qb))):=by
        field_simp
    _ ≤10*2*((h:ℝ) ^ (1/qb)*(m:ℝ) ^ (-(1/qb))):=by
        rw [hc]
        exact a2 (a1 h4 (by norm_num))
          (a8 hhq hmq)
    _ =20*((h:ℝ) ^ (1/qb)*(m:ℝ) ^ (-(1/qb))):=by ring
theorem js {t₀ m n:ℕ} (hm:IsLabel t₀ m) (hn:IsLabel t₀ n) (hmn:m < n) :
    m≤ qy n:=by
  have h:=yP hm hn hmn
  have h':(m:ℝ)≤ DN n ^ (1/100:ℝ):=by
    calc (m:ℝ)=((m:ℝ) ^ 100) ^ (1/100:ℝ):=by
          rw [← rpow_natCast,← rpow_mul (Nat.cast_nonneg _)]; norm_num
      _ ≤ DN n ^ (1/100:ℝ):=c2 (by positivity) h (by norm_num)
  exact Nat.le_floor h'
theorem vU {h m:ℕ} (hhm:h≤ m) :
  √((h:ℝ)/m)≤((h:ℝ)/m) ^ (1/qb):=by
 have h0:(0:ℝ)≤(h:ℝ)/m:=by positivity
 have h1:(h:ℝ)/m≤1:=by
  rcases Nat.eq_zero_or_pos m with hm | hm
  ·simp [hm]
  ·rw [div_le_one (by exact_mod_cast hm)]; exact_mod_cast hhm
 rw [sqrt_eq_rpow]
 exact rpow_le_rpow_of_exponent_ge' h0 h1 (by norm_num [qb]) (by norm_num [qb])
end Numerics
section Test
variable {T:Set (qN 𝕜)} {D:RADPart1 𝕜} {ρ:RCPart1 𝕜} {θ:ℕ → ℕ → 𝕜}
theorem RADPart1.Valid.nm1 (hD:D.Valid S T) {n:ℕ} (hn:n∈D.A) {j j':ℕ}
  (hj:j∈D.R n) (hj':j' ∈D.R n) (hne:j≠j') :
  ¬ (D.entry n j).I.Meets (D.entry n j').I:=by
 have hjn:=mem_range.1 (hD.R_sub n hn hj)
 have d7:=mem_range.1 (hD.R_sub n hn hj')
 rcases lt_or_gt_of_ne hne with h | h
 ·exact (hD.precedes hn h d7).nm1
 ·exact (hD.precedes hn h hjn).nm1'
theorem qQ (hD:D.Valid S T) {n:ℕ} (hn:n∈D.A)
  (s:Finset (ℕ×ℕ)) :
  D.weight n*‖q1 S ρ θ (D.Q n) s‖≤
   D.weight n*qp n (D.r n)*∑ j∈D.R n,‖q1 S ρ θ (D.entry n j).d s‖:=by
 rw [mt,norm_mul,norm_ofReal,abs_of_nonneg (qj _ _),← mul_assoc]
 refine a1 ((c4 _ _).trans (le_of_eq
  (a9 rfl λj hj=>?_))) (a8 (D.wn1 n) (qj _ _))
 rw [norm_mul,hD.norm_θ hn hj,one_mul]
theorem jN {ι:Type*} (R:Finset ι) (I:ι→LIPart1)
    (hI :∀j∈R,∀j' ∈R,j≠j' →¬ (I j).Meets (I j')) (t:ℕ) (z:ι→ℝ)
    {X:ℝ} (h0 :∀j∈R,(I j).hi < t→z j=0) (hX :∀j∈R,t∈I j→z j≤ X)
    (hX0:0≤ X) :
    ∑ j∈R,z j≤ X+∑ j∈R.filter (λj=>t < (I j).lo),z j:=by
  classical
  rw [← sum_filter_add_sum_filter_not R (λj=>t < (I j).lo),add_comm]
  refine c5 ?_ le_rfl
  have kD:∑ j∈R.filter (λj=>¬ t < (I j).lo),z j =
      ∑ j∈R.filter (λj=>t∈I j),z j:=by
    rw [sum_filter,sum_filter]
    refine a9 rfl λj hj=>?_
    by_cases h1:t < (I j).lo
    · have:¬ t∈I j:=λh=>by rw [LIPart1.mem_def] at h; omega
      simp [h1,this]
    · by_cases h2:t∈I j
      · simp [h1,h2]
      · have:(I j).hi < t:=by rw [LIPart1.mem_def] at h2; omega
        simp [h1,h2,h0 j hj this]
  rw [kD]
  calc ∑ j∈R.filter (λj=>t∈I j),z j≤∑ j∈R.filter (λj=>t∈I j),X:=
        a0 λj hj=>hX j (mem_filter.1 hj).1 (mem_filter.1 hj).2
    _ =(R.filter (λj=>t∈I j)).card*X:=by rw [sum_const,nsmul_eq_mul]
    _ ≤1*X:=a2
        (by exact_mod_cast LIPart1.l3 hI t) hX0
    _ =X:=one_mul X
variable {P:ℕ → ℕ}
theorem qB (hD:D.Valid S T) {n:ℕ} (hn:n∈D.A) {j:ℕ} (hj:j∈D.R n)
  {s:Finset (ℕ×ℕ)} {X:ℝ} (hX:0≤ X)
  (h :∀b∈T,(D.entry n j).I.lo≤ b.I.lo→‖q1 S ρ θ b.f s‖≤ X) :
  ‖q1 S ρ θ (D.entry n j).d s‖≤ X:=
 uh (hD.entry_valid_of_mem hn hj) hX λi hi=>
  h _ ((hD.entry_valid_of_mem hn hj).atom_mem i hi)
   ((hD.entry_valid_of_mem hn hj).atom_I i hi).1
theorem PRPart1.evalOn_entry_eq_zero (hpr:PRPart1 S P ρ θ) (hT:T⊆V 𝕜 S)
  (hD:D.Valid S T) {n:ℕ} (hn:n∈D.A) {j:ℕ} (hj:j∈D.R n) {s:Finset (ℕ×ℕ)}
  (hs:qd S ρ s) (h :∀p∈s,¬ (ρ.entry p.1 p.2).I.Meets (D.entry n j).I) :
  q1 S ρ θ (D.entry n j).d s=0:=
 hpr.evalOn_eq_zero hs ((hD.entry_valid_of_mem hn hj).mono hT).support_d_subset h
theorem PRPart1.earlier_le (hpr:PRPart1 S P ρ θ) (hT:T⊆V 𝕜 S)
    (ih :∀b∈T,y5 S ρ θ b) (hD:D.Valid S T) {n:ℕ} (hn:n∈D.A) {k:ℕ}
    (hk:k < ρ.root) {s:Finset (ℕ×ℕ)} (hs:qd S ρ s) (hsk :∀p∈s,p.1=k) :
    D.weight n*‖q1 S ρ θ (D.Q n) s‖≤
      D.weight n/DN n*qS ρ.root*qe S ρ s +
        bL ρ.root*D.weight n*√(n:ℝ)*dN (ρ.label S k)*qe S ρ s:=by
  set m:=ρ.label S k with hm
  have wj:qu s:=λp hp p' hp'=>(hsk p hp).trans (hsk p' hp').symm
  have hR:=qa (S:=S) (ρ:=ρ) s
  have hA:=qA ρ.root
  have hb:=qf ρ.root
  have hd:0≤ dN m:=a7 (qz m).le _
  have hw:=D.wn1 n
  have pS:=jN (D.R n) (λj=>(D.entry n j).I) (λj hj j' hj'=>hD.nm1 hn hj hj')
    (P m) (λj=>‖q1 S ρ θ (D.entry n j).d s‖) (X:=qS ρ.root*qe S ρ s)
    (λj hj hlt=>by
      rw [hpr.evalOn_entry_eq_zero hT hD hn hj hs λp hp hm'=>?_,norm_zero]
      have h1:P (ρ.label S p.1) < (ρ.entry p.1 p.2).I.lo:=hpr.cut _ (hs p hp).1 _ (hs p hp).2
      have h2:ρ.label S p.1=m:=by rw [hsk p hp]
      rw [h2] at h1;unfold LIPart1.Meets at hm'
      omega)
    (λj hj _=>qB hD hn hj (a8 hA hR) λb hb _=>
      (ih b hb s hs).2 (Or.inr wj)) (a8 hA hR)
  have mZ:∑ j∈(D.R n).filter (λj=>P m < (D.entry n j).I.lo),
      ‖q1 S ρ θ (D.entry n j).d s‖≤ D.r n*(bL ρ.root*dN m*qe S ρ s):=by
    calc ∑ j∈(D.R n).filter (λj=>P m < (D.entry n j).I.lo),
          ‖q1 S ρ θ (D.entry n j).d s‖
        ≤∑ j∈(D.R n).filter (λj=>P m < (D.entry n j).I.lo),
            bL ρ.root*dN m*qe S ρ s:=by
          refine a0 λj hj=>?_
          obtain ⟨hjR,hlo⟩:=mem_filter.1 hj
          exact qB hD hn hjR (a8 (a8 hb hd) hR)
            λb hbT hbI=>hpr.norm_evalOn_block_le_dens hk hs hsk (hT hbT)
              (c7 hlo hbI)
      _ =((D.R n).filter (λj=>P m < (D.entry n j).I.lo)).card *
            (bL ρ.root*dN m*qe S ρ s):=by rw [sum_const,nsmul_eq_mul]
      _ ≤ D.r n*(bL ρ.root*dN m*qe S ρ s):=
          a2
            (by exact_mod_cast ((card_filter_le _ _).trans (hD.card_R n hn)))
            (a8 (a8 hb hd) hR)
  have hnl:=(hD.ib1 hn).isLabel
  have hq:=qO (hD.r_pos n hn) hnl.pN_nonneg
  have hqr:=vr (hD.r_pos n hn) (hD.r_le n hn)
  have hq0:=qj n (D.r n)
  calc D.weight n*‖q1 S ρ θ (D.Q n) s‖
      ≤ D.weight n*qp n (D.r n)*∑ j∈D.R n,‖q1 S ρ θ (D.entry n j).d s‖:=
        qQ hD hn s
    _ ≤ D.weight n*qp n (D.r n) *
          (qS ρ.root*qe S ρ s+D.r n*(bL ρ.root*dN m*qe S ρ s)):=
        a1 (pS.trans (c5 le_rfl mZ))
          (a8 hw hq0)
    _ =D.weight n*qp n (D.r n)*qS ρ.root*qe S ρ s +
          bL ρ.root*D.weight n*(qp n (D.r n)*D.r n)*dN m*qe S ρ s:=by ring
    _ ≤ D.weight n*(DN n)⁻¹*qS ρ.root*qe S ρ s +
          bL ρ.root*D.weight n*√(n:ℝ)*dN m*qe S ρ s:=by
        refine c5 ?_ ?_
        · exact a2 (a2
            (a1 hq hw) hA) hR
        · exact a2 (a2
            (a1 hqr (a8 hb hw)) hd) hR
    _ =_:=by rw [div_eq_mul_inv]
theorem p7 {ι:Type*} (t:Finset ι) {z:ι→ℝ} (hz :∀i∈t,0≤ z i) :
  ∑ i∈t,√(z i)≤√(t.card:ℝ)*√(∑ i∈t,z i):=by
 have h:=qL t hz (p:=1/2) (by norm_num) (by norm_num)
 rw [show (1:ℝ)-1/2=1/2 by norm_num] at h
 simp only [sqrt_eq_rpow]
 exact h
theorem vL {s:Finset (ℕ×ℕ)} {k:ℕ} (hs:qd S ρ s)
  (hk :∀p∈s,p.1=k) (Q:ℕ×ℕ→Prop) [DecidablePred Q] :
  (s.filter Q).card =
   ((yv S ρ s k).filter λi:Fin (ρ.label S k)=>Q (k,(i:ℕ))).card:=by
 rw [card_filter,card_filter,km hs hk]
theorem wm {s:Finset (ℕ×ℕ)} {k:ℕ} (hs:qd S ρ s)
  (hk :∀p∈s,p.1=k) (f:ℕ→₀ 𝕜) :
  ‖q1 S ρ θ f s‖=bL ρ.root*(ρ.label S k:ℝ) ^ (-(1/2:ℝ)) *
   ‖∑ j∈yv S ρ s k,θ k j*pair f (ρ.entry k j).x‖:=by
 rw [kn hs hk,qt,qv,norm_mul,norm_mul,
  norm_ofReal,norm_ofReal,g1 (qf _),
  g1 (a7 (Nat.cast_nonneg _) _),mul_assoc]
 congr 3
 exact a9 rfl λj _=>qt _ _ _
theorem k6 (hT:T⊆V 𝕜 S) (hD:D.Valid S T) {n:ℕ} (hn:n∈D.A)
  {x:ℕ→₀ 𝕜} (hx:‖ι 𝕜 S x‖≤1) {K:LIPart1} (hxK:x.support⊆K.coords S.t₀) :
  ∑ j∈D.R n,‖pair (D.entry n j).d x‖≤
   q3⁻¹*(((D.R n).filter λj=>(D.entry n j).I.Meets K).card:ℝ) ^ (1/qg):=by
 classical
 set C:=(D.R n).filter λj=>(D.entry n j).I.Meets K with hC
 have hv :∀j∈D.R n,(D.entry n j).Valid S (V 𝕜 S):=λj hj=>
  (hD.entry_valid_of_mem hn hj).mono hT
 have h1:∑ j∈D.R n,‖pair (D.entry n j).d x‖=∑ j∈C,‖pair (D.entry n j).d x‖:=by
  rw [hC,sum_filter]
  refine a9 rfl λj hj=>?_
  split_ifs with h
  ·rfl
  ·rw [qh _ _ (disjoint_of_subset_left (hv j hj).support_d_subset
    (disjoint_of_subset_right hxK (LIPart1.l8 h))),norm_zero]
 have hH:=inner_le_Lp_mul_Lq_of_nonneg C y4
  (f:=λj=>‖pair (D.entry n j).d x‖) (g:=λ_=>(1:ℝ))
  (λ_ _=>a6 _) (λ_ _=>g2)
 simp only [mul_one,one_rpow,sum_const,nsmul_eq_mul] at hH
 have jF:=jJ S (s:=D.R n) (λj=>D.entry n j) hv
  (λj _ j' hj' hjj'=>hD.precedes hn hjj' (mem_range.1 (hD.R_sub n hn hj')))
  (ι 𝕜 S x)
 simp only [toDual_ι] at jF
 have h2:(∑ j∈C,‖pair (D.entry n j).d x‖ ^ qb) ^ (1/qb)≤ q3⁻¹:=by
  refine c8 (c2
   (c0 λ_ _=>a7 (a6 _) _)
   (a3 (c1 _ _) λ_ _ _=>
    a7 (a6 _) _) (by norm_num [qb])) ?_
  exact jF.trans (mul_le_of_le_one_right (inv_nonneg.2 q9.le) hx)
 rw [h1]
 exact hH.trans (a2 h2 (a7 (by simp) _))
theorem PRPart1.coincident_le (hpr:PRPart1 S P ρ θ) (hT:T⊆V 𝕜 S)
    (ih :∀b∈T,y5 S ρ θ b) (hD:D.Valid S T) {n:ℕ} (hn:n∈D.A) {k:ℕ}
    (hk:k < ρ.root) (hnk:ρ.label S k=n) {s:Finset (ℕ×ℕ)} (hs:qd S ρ s)
    (hsk :∀p∈s,p.1=k) :
    D.weight n*‖q1 S ρ θ (D.Q n) s‖≤
      D.weight n/DN n*qS ρ.root*qe S ρ s +
        20*bL ρ.root*D.weight n*qe S ρ s:=by
  classical
  subst hnk
  set m:=ρ.label S k with hm
  set h:=s.card with hh
  have hR:=qa (S:=S) (ρ:=ρ) s
  have hA:=qA ρ.root
  have hb:=qf ρ.root
  have hw:=D.wn1 m
  have hm0:(0:ℝ) < m:=c7 (by norm_num) (hpr.two_le_label k)
  have hr1:=hD.r_pos m hn
  have hrm:=hD.r_le m hn
  have hq0:=qj m (D.r m)
  have hhm:h≤ m:=zD hs hsk
  have hml:IsLabel S.t₀ m:=hpr.isLabel k
  have pA:qe S ρ s=((h:ℝ)/m) ^ (1/qb):=by rw [qe,wr hsk]
  have tv:√((h:ℝ)/m)≤ qe S ρ s:=pA ▸ vU hhm
  have u8:0≤ D.weight m/DN m*qS ρ.root*qe S ρ s:=
    a8 (a8 (div_nonneg hw (qz m).le) hA) hR
  have hHF:=hpr.succFamily hk (yv S ρ s k)
  have hDV:=hD.mono S hT
  rcases le_or_gt h (D.r m) with hhr | hhr
  ·
    have hc :∀p∈s,‖kl S ρ θ p‖≤ bL ρ.root*(m:ℝ) ^ (-(1/2:ℝ)):=by
      intro p hp
      have:=hpr.norm_sgnCoef_le p
      rwa [hsk p hp] at this
    have hc0:0≤ bL ρ.root*(m:ℝ) ^ (-(1/2:ℝ)):=
      a8 hb (a7 hm0.le _)
    set q:ℕ×ℕ→ℝ:=λp=>
      (((D.R m).filter λj=>(D.entry m j).I.Meets (ρ.entry p.1 p.2).I).card:ℝ) with hq
    have hq0' :∀p,0≤ q p:=λp=>Nat.cast_nonneg _
    have hd :∀j∈D.R m,‖q1 S ρ θ (D.entry m j).d s‖≤
        ∑ p∈s,bL ρ.root*(m:ℝ) ^ (-(1/2:ℝ)) *
          ‖pair (D.entry m j).d (ρ.entry p.1 p.2).x‖:=by
      intro j _
      unfold q1
      refine (c4 _ _).trans (a0 λp hp=>?_)
      rw [norm_mul]
      exact a2 (hc p hp) (a6 _)
    have hp :∀p∈s,∑ j∈D.R m,‖pair (D.entry m j).d (ρ.entry p.1 p.2).x‖≤
        q3⁻¹*q p ^ (1/qg):=λp hp=>
      k6 hT hD hn (hpr.norm_x _ (hs p hp).1 _ (hs p hp).2)
        (hpr.entry_valid (hs p hp).1 (hs p hp).2).x_support
    have bA:∑ p∈s,q p≤2*D.r m:=by
      have e:∑ p∈s,q p=((∑ i∈yv S ρ s k,
          ((D.R m).filter λj=>(D.entry m j).I.Meets (ρ.entry k i).I).card:ℕ):ℝ):=by
        rw [Nat.cast_sum,km hs hsk]
      rw [e]
      have h1:=yB hHF hDV hn
      rw [yE hs hsk] at h1
      have h2:(((∑ i∈yv S ρ s k,
          ((D.R m).filter λj=>(D.entry m j).I.Meets (ρ.entry k i).I).card:ℕ)):ℝ)≤
          D.r m+h:=by exact_mod_cast h1
      have h3:(h:ℝ)≤ D.r m:=by exact_mod_cast hhr
      linarith
    have pZ:∑ p∈s,q p ^ (1/qg)≤(h:ℝ) ^ (1/qb)*(2*D.r m) ^ (1/qg):=by
      have h1:=qL s (λp _=>hq0' p) (p:=1/qg)
        (by norm_num [qg]) (by norm_num [qg])
      rw [show (1:ℝ)-1/qg=1/qb by norm_num [qg,qb]] at h1
      refine h1.trans (a1 (c2
        (c0 λp _=>hq0' p) bA (by norm_num [qg]))
        (a7 (Nat.cast_nonneg _) _))
    have tq:‖q1 S ρ θ (D.Q m) s‖≤20*bL ρ.root*qe S ρ s:=by
      rw [mt,norm_mul,norm_ofReal,abs_of_nonneg hq0]
      calc qp m (D.r m)*‖∑ j∈D.R m,D.θ m j*q1 S ρ θ (D.entry m j).d s‖
          ≤ qp m (D.r m)*∑ j∈D.R m,‖q1 S ρ θ (D.entry m j).d s‖:=by
            refine a1 ((c4 _ _).trans
              (le_of_eq (a9 rfl λj hj=>?_))) hq0
            rw [norm_mul,hD.norm_θ hn hj,one_mul]
        _ ≤ qp m (D.r m)*∑ j∈D.R m,∑ p∈s,bL ρ.root*(m:ℝ) ^ (-(1/2:ℝ)) *
              ‖pair (D.entry m j).d (ρ.entry p.1 p.2).x‖:=
            a1 (a0 hd) hq0
        _ =qp m (D.r m)*(bL ρ.root*(m:ℝ) ^ (-(1/2:ℝ)) *
              ∑ p∈s,∑ j∈D.R m,‖pair (D.entry m j).d (ρ.entry p.1 p.2).x‖):=by
            rw [sum_comm];simp only [← mul_sum]
        _ ≤ qp m (D.r m)*(bL ρ.root*(m:ℝ) ^ (-(1/2:ℝ)) *
              ∑ p∈s,q3⁻¹*q p ^ (1/qg)):=
            a1 (a1 (a0 hp) hc0) hq0
        _ ≤ qp m (D.r m)*(bL ρ.root*(m:ℝ) ^ (-(1/2:ℝ)) *
              (q3⁻¹*((h:ℝ) ^ (1/qb)*(2*D.r m) ^ (1/qg)))):=by
            rw [← mul_sum]
            exact a1 (a1
              (a1 pZ (inv_nonneg.2 q9.le)) hc0) hq0
        _ =bL ρ.root*(qp m (D.r m)*((m:ℝ) ^ (-(1/2:ℝ)) *
              (q3⁻¹*((h:ℝ) ^ (1/qb)*(2*(D.r m:ℝ)) ^ (1/qg))))):=by ring
        _ ≤ bL ρ.root*(20*((h:ℝ)/m) ^ (1/qb)):=
            a1 (j8 hml hr1 hrm) hb
        _ =20*bL ρ.root*qe S ρ s:=by rw [pA]; ring
    calc D.weight m*‖q1 S ρ θ (D.Q m) s‖≤ D.weight m*(20*bL ρ.root*qe S ρ s):=
          a1 tq hw
      _ ≤ _:=by nlinarith
  ·
    have wj:qu s:=λp hp p' hp'=>(hsk p hp).trans (hsk p' hp').symm
    have pS:=jN (D.R m) (λj=>(D.entry m j).I)
      (λj hj j' hj'=>hD.nm1 hn hj hj') (P m)
      (λj=>‖q1 S ρ θ (D.entry m j).d s‖) (X:=qS ρ.root*qe S ρ s)
      (λj hj hlt=>by
        rw [hpr.evalOn_entry_eq_zero hT hD hn hj hs λp hp hm'=>?_,norm_zero]
        have h1:P (ρ.label S p.1) < (ρ.entry p.1 p.2).I.lo:=
          hpr.cut _ (hs p hp).1 _ (hs p hp).2
        have h2:ρ.label S p.1=m:=by rw [hsk p hp]
        rw [h2] at h1;unfold LIPart1.Meets at hm'
        omega)
      (λj hj _=>qB hD hn hj (a8 hA hR) λb hb _=>
        (ih b hb s hs).2 (Or.inr wj)) (a8 hA hR)
    set Rr:=(D.R m).filter (λj=>P m < (D.entry m j).I.lo) with hRr
    set hj:ℕ→ℕ:=λj=>
      (s.filter λp=>(ρ.entry p.1 p.2).I.Meets (D.entry m j).I).card with hhj
    have ts :∀j∈Rr,‖q1 S ρ θ (D.entry m j).d s‖≤
        bL ρ.root*(6*√((hj j:ℝ)/m)):=by
      intro j hjr
      obtain ⟨hjR,hlo⟩:=mem_filter.1 hjr
      have hv:=(hD.entry_valid_of_mem hn hjR).mono hT
      rw [hpr.evalOn_eq_filter hs hv.support_d_subset]
      have hs':=hs.filter λp=>(ρ.entry p.1 p.2).I.Meets (D.entry m j).I
      have hsk' :∀p∈s.filter (λp=>(ρ.entry p.1 p.2).I.Meets (D.entry m j).I),
          p.1=k:=λp hp=>hsk p (mem_filter.1 hp).1
      exact qB hD hn hjR (a8 hb (by positivity)) λb hbT hbI=>
        hpr.norm_evalOn_block_le_sqrt hk hs' hsk' (hT hbT) (c7 hlo hbI)
    have b0:∑ j∈Rr,(hj j:ℝ)≤2*h:=by
      have e :∀j,hj j=((yv S ρ s k).filter
          λi:Fin (ρ.label S k)=>(ρ.entry k i).I.Meets (D.entry m j).I).card:=λj=>
        vL hs hsk _
      have h1:=LIPart1.sum_card_filter_meets_le' (s:=yv S ρ s k) (t:=D.R m)
        (I:=λi:Fin (ρ.label S k)=>(ρ.entry k i).I) (K:=λj=>(D.entry m j).I)
        hHF.successive
        (λj _ j' hj' hjj'=>hD.precedes hn hjj' (mem_range.1 (hD.R_sub m hn hj')))
      rw [yE hs hsk] at h1
      have h2:∑ j∈Rr,hj j≤∑ j∈D.R m,hj j:=
        a3 (c1 _ _) λ_ _ _=>
          Nat.zero_le _
      have h3:∑ j∈D.R m,hj j≤ h+(D.R m).card:=by
        simp only [e]; exact h1
      have h4:=hD.card_R m hn
      have h5:∑ j∈Rr,hj j≤2*h:=by omega
      exact_mod_cast h5
    have tk:(Rr.card:ℝ)≤ D.r m:=by
      exact_mod_cast (card_filter_le _ _).trans (hD.card_R m hn)
    have mZ:∑ j∈Rr,‖q1 S ρ θ (D.entry m j).d s‖≤
        6*√2*bL ρ.root*√(D.r m:ℝ)*√((h:ℝ)/m):=by
      calc ∑ j∈Rr,‖q1 S ρ θ (D.entry m j).d s‖
          ≤∑ j∈Rr,bL ρ.root*(6*√((hj j:ℝ)/m)):=a0 ts
        _ =6*bL ρ.root*∑ j∈Rr,√((hj j:ℝ)/m):=by
            rw [mul_sum]; exact a9 rfl λj _=>by ring
        _ ≤6*bL ρ.root*(√(Rr.card:ℝ)*√(∑ j∈Rr,(hj j:ℝ)/m)):=
            a1 (p7 Rr λj _=>by positivity) (by positivity)
        _ ≤6*bL ρ.root*(√(D.r m:ℝ)*√(2*((h:ℝ)/m))):=by
            refine a1 (c3 (sqrt_le_sqrt tk)
              (sqrt_le_sqrt ?_) (sqrt_nonneg _) (sqrt_nonneg _)) (by positivity)
            rw [← sum_div,mul_div_assoc']
            exact div_le_div_of_nonneg_right b0 hm0.le
        _ =6*√2*bL ρ.root*√(D.r m:ℝ)*√((h:ℝ)/m):=by
            rw [sqrt_mul (by norm_num)]; ring
    have hqr:qp m (D.r m)*√(D.r m:ℝ)≤1:=kq hr1 hrm
    have hq:=qO hr1 hml.pN_nonneg
    have h62:6*√2≤(9:ℝ):=by
      have:√2≤(3/2:ℝ):=by
        rw [sqrt_le_left (by norm_num)]; norm_num
      linarith
    calc D.weight m*‖q1 S ρ θ (D.Q m) s‖
        ≤ D.weight m*qp m (D.r m)*∑ j∈D.R m,‖q1 S ρ θ (D.entry m j).d s‖:=
          qQ hD hn s
      _ ≤ D.weight m*qp m (D.r m)*(qS ρ.root*qe S ρ s +
            6*√2*bL ρ.root*√(D.r m:ℝ)*√((h:ℝ)/m)):=
          a1 (pS.trans (c5 le_rfl mZ))
            (a8 hw hq0)
      _ =D.weight m*qp m (D.r m)*qS ρ.root*qe S ρ s +
            6*√2*bL ρ.root*D.weight m*(qp m (D.r m)*√(D.r m:ℝ)) *
              √((h:ℝ)/m):=by ring
      _ ≤ D.weight m*(DN m)⁻¹*qS ρ.root*qe S ρ s +
            9*bL ρ.root*D.weight m*1*qe S ρ s:=by
          refine c5 ?_ ?_
          · exact a2 (a2
              (a1 hq hw) hA) hR
          · refine c3 (c3 (a2
              (a2 h62 hb) hw) hqr
              (a8 hq0 (sqrt_nonneg _)) (by positivity)) tv
              (sqrt_nonneg _) (by positivity)
      _ ≤ _:=by
          rw [div_eq_mul_inv]
          have:=a8 (a8 hb hw) hR
          linarith
theorem PRPart1.later_short_le (hpr:PRPart1 S P ρ θ) (hT:T⊆V 𝕜 S) (hD:D.Valid S T)
    {n:ℕ} (hn:n∈D.A) {k:ℕ} (hk:k < ρ.root) (hmn:ρ.label S k < n)
    (hr:D.r n < ρ.label S k) {s:Finset (ℕ×ℕ)} (hs:qd S ρ s)
    (hsk :∀p∈s,p.1=k) :
    D.weight n*‖q1 S ρ θ (D.Q n) s‖≤
      2*bL ρ.root*(D.weight n*qy n/DN n)*qe S ρ s:=by
  classical
  set m:=ρ.label S k with hm
  have hw:=D.wn1 n
  have hb:=qf ρ.root
  have hR:=qa (S:=S) (ρ:=ρ) s
  have hD0:=qz n
  rcases s.eq_empty_or_nonempty with he | ⟨p₀,hp₀⟩
  · rw [he,zm,norm_zero,mul_zero]
    exact a8 (a8 (by positivity) (by positivity)) (qa _)
  have hm0:(0:ℝ) < m:=c7 (by norm_num) (hpr.two_le_label k)
  have hHF:=hpr.succFamily hk (yv S ρ s k)
  have vW:=v4 hHF (θ:=λi=>θ k i)
    (λi _=>hpr.norm_θ k i) (hD.mono S hT) hn
  rw [yE hs hsk] at vW
  have hhm:s.card≤ m:=zD hs hsk
  have hq:=qO (hD.r_pos n hn) (hD.ib1 hn).isLabel.pN_nonneg
  have h2m:((D.r n:ℝ)+s.card)≤2*m:=by
    have:D.r n+s.card≤2*m:=by omega
    exact_mod_cast this
  have hτ:(m:ℝ)≤ qy n:=by
    exact_mod_cast js (hpr.isLabel k) (hD.ib1 hn).isLabel hmn
  have pA:(m:ℝ) ^ (-(1/2:ℝ))≤ qe S ρ s:=by
    have:=hpr.rpow_neg_half_le_dens hp₀
    rwa [hsk p₀ hp₀] at this
  rw [wm hs hsk]
  have tT:(m:ℝ) ^ (-(1/2:ℝ))*(2*m)≤2*(qy n*qe S ρ s):=by
    have e:(m:ℝ) ^ (-(1/2:ℝ))*(2*m)=2*(m*(m:ℝ) ^ (-(1/2:ℝ))):=by ring
    rw [e]
    have:(m:ℝ)*(m:ℝ) ^ (-(1/2:ℝ))≤ qy n*qe S ρ s:=
      c3 hτ pA (a7 hm0.le _) (Nat.cast_nonneg _)
    linarith
  calc D.weight n*(bL ρ.root*(m:ℝ) ^ (-(1/2:ℝ)) *
        ‖∑ j∈yv S ρ s k,θ k j*pair (D.Q n) (ρ.entry k j).x‖)
      ≤ D.weight n*(bL ρ.root*(m:ℝ) ^ (-(1/2:ℝ)) *
          (qp n (D.r n)*((D.r n:ℝ)+s.card))):=
        a1 (a1 vW
          (a8 hb (a7 hm0.le _))) hw
    _ ≤ D.weight n*(bL ρ.root*(m:ℝ) ^ (-(1/2:ℝ))*((DN n)⁻¹*(2*m))):=by
        refine a1 (a1
          (c3 hq h2m (by positivity) (inv_nonneg.2 hD0.le))
          (a8 hb (a7 hm0.le _))) hw
    _ =D.weight n*bL ρ.root*(DN n)⁻¹*((m:ℝ) ^ (-(1/2:ℝ))*(2*m)):=by ring
    _ ≤ D.weight n*bL ρ.root*(DN n)⁻¹*(2*(qy n*qe S ρ s)):=
        a1 tT
          (a8 (a8 hw hb) (inv_nonneg.2 hD0.le))
    _ =2*bL ρ.root*(D.weight n*qy n/DN n)*qe S ρ s:=by ring
theorem PRPart1.sum_long_pow_four_le (hpr:PRPart1 S P ρ θ) (hT:T⊆V 𝕜 S) (hD:D.Valid S T)
    {k:ℕ} (hk:k < ρ.root) {s:Finset (ℕ×ℕ)} (hs:qd S ρ s)
    (hsk :∀p∈s,p.1=k) (N:Finset ℕ) (hN:N⊆D.A)
    (hNm :∀n∈N,ρ.label S k < n ∧ ρ.label S k≤ D.r n) :
    ∑ n∈N,(D.weight n*‖q1 S ρ θ (D.Q n) s‖) ^ 4≤(3*bL ρ.root*qe S ρ s) ^ 4:=by
  classical
  set m:=ρ.label S k with hm
  set H:=yv S ρ s k with hH
  have hDV:=hD.mono S hT
  have hHF:=hpr.succFamily hk H
  have hb:=qf ρ.root
  have hm0:(0:ℝ) < m:=c7 (by norm_num) (hpr.two_le_label k)
  have bN:0≤(m:ℝ) ^ (-(1/2:ℝ)):=a7 hm0.le _
  set c:ℕ→Fin m→ℝ:=λn i=>
    bL ρ.root*(m:ℝ) ^ (-(1/2:ℝ)) *
      ((((D.R n).filter λj=>(D.entry n j).I.Meets (ρ.entry k i).I).card:ℝ)/D.r n) ^
        pN n with hc
  set Pn:ℕ→Fin m→ℝ:=λn i=>D.testFamily.blockSup S n (ι 𝕜 S (ρ.entry k i).x)
    with hPn
  have tX :∀n∈N,D.weight n*‖q1 S ρ θ (D.Q n) s‖≤∑ i∈H,c n i*Pn n i:=by
    intro n hn
    have hnA:=hN hn
    rw [wm hs hsk]
    calc D.weight n*(bL ρ.root*(m:ℝ) ^ (-(1/2:ℝ)) *
          ‖∑ j∈H,θ k j*pair (D.Q n) (ρ.entry k j).x‖)
        ≤ D.weight n*(bL ρ.root*(m:ℝ) ^ (-(1/2:ℝ)) *
          ∑ j∈H,‖pair (D.Q n) (ρ.entry k j).x‖):=by
          refine a1 (a1
            ((c4 _ _).trans (a0 λj _=>?_))
            (a8 hb bN)) (D.wn1 n)
          rw [norm_mul]
          exact mul_le_of_le_one_left (a6 _) (hpr.norm_θ k j)
      _ =bL ρ.root*(m:ℝ) ^ (-(1/2:ℝ)) *
            ∑ j∈H,D.weight n*‖pair (D.Q n) (ρ.entry k j).x‖:=by
          rw [mul_sum,mul_sum,mul_sum]
          exact a9 rfl λj _=>by ring
      _ ≤ bL ρ.root*(m:ℝ) ^ (-(1/2:ℝ)) *
            ∑ j∈H,((((D.R n).filter λj'=>(D.entry n j').I.Meets (ρ.entry k j).I).card :
              ℝ)/D.r n) ^ pN n*Pn n j:=
          a1 (a0 λj hj=>
            z8 hHF hDV hnA hj) (a8 hb bN)
      _ =∑ i∈H,c n i*Pn n i:=by
          rw [mul_sum]
          exact a9 rfl λj _=>by ring
  have bt :∀n∈N,0≤ D.weight n*‖q1 S ρ θ (D.Q n) s‖:=λn _=>
    a8 (D.wn1 n) (a6 _)
  have hcs :∀n∈N,∑ i∈H,c n i ^ 2≤(3*bL ρ.root*(m:ℝ) ^ (-(1/2:ℝ))) ^ 2:=by
    intro n hn
    have h9:=zC hHF hDV (hN hn) (hpr.isLabel k) (hNm n hn).1
      ((yE hs hsk).trans_le (zD hs hsk)) (hNm n hn).2
    calc ∑ i∈H,c n i ^ 2=(bL ρ.root*(m:ℝ) ^ (-(1/2:ℝ))) ^ 2 *
          ∑ i∈H,(((((D.R n).filter λj=>(D.entry n j).I.Meets (ρ.entry k i).I).card :
            ℝ)/D.r n) ^ pN n) ^ 2:=by
          rw [mul_sum]; exact a9 rfl λi _=>by ring
      _ ≤(bL ρ.root*(m:ℝ) ^ (-(1/2:ℝ))) ^ 2*9:=
          a1 h9 (sq_nonneg _)
      _ =(3*bL ρ.root*(m:ℝ) ^ (-(1/2:ℝ))) ^ 2:=by ring
  have hB :∀i∈H,∑ n∈N,Pn n i ^ 4≤(1:ℝ) ^ 4:=by
    intro i hi
    have h1:=zk S hDV.testFamily_valid (ι 𝕜 S (ρ.entry k i).x)
    have h2:‖ι 𝕜 S (ρ.entry k i).x‖ ^ 4≤(1:ℝ) ^ 4:=
      pow_le_pow_left₀ (a6 _) (hpr.norm_x k hk i i.2) 4
    refine c8 (a3 hN λn _ _=>by positivity)
      (h1.trans h2)
  have h4:=zB H N c Pn hcs (λ_=>1) hB
  have hsq:((m:ℝ) ^ (-(1/2:ℝ))) ^ 4*((H.card:ℝ)) ^ 2≤ qe S ρ s ^ 4:=by
    have hH':(H.card:ℝ)=s.card:=by rw [hH,yE hs hsk]
    have e:((m:ℝ) ^ (-(1/2:ℝ))) ^ 4*((H.card:ℝ)) ^ 2=(√((s.card:ℝ)/m)) ^ 4:=by
      rw [hH',sqrt_div' _ hm0.le,rpow_neg hm0.le,← sqrt_eq_rpow,div_pow,
        inv_pow]
      have e1:(√(s.card:ℝ)) ^ 4=(s.card:ℝ) ^ 2:=by
        rw [show (4:ℕ)=2*2 by norm_num,pow_mul,sq_sqrt (Nat.cast_nonneg _)]
      rw [e1];ring
    rw [e]
    exact pow_le_pow_left₀ (sqrt_nonneg _) (by
      have:=vU (zD hs hsk) (h:=s.card) (m:=m)
      rwa [qe,wr hsk]) 4
  calc ∑ n∈N,(D.weight n*‖q1 S ρ θ (D.Q n) s‖) ^ 4
      ≤∑ n∈N,(∑ i∈H,c n i*Pn n i) ^ 4:=
        a0 λn hn=>pow_le_pow_left₀ (bt n hn) (tX n hn) 4
    _ ≤(3*bL ρ.root*(m:ℝ) ^ (-(1/2:ℝ))) ^ 4*(∑ i∈H,(1:ℝ) ^ 2) ^ 2:=h4
    _ =(3*bL ρ.root) ^ 4*(((m:ℝ) ^ (-(1/2:ℝ))) ^ 4*((H.card:ℝ)) ^ 2):=by
        simp only [one_pow,sum_const,nsmul_eq_mul,mul_one];ring
    _ ≤(3*bL ρ.root) ^ 4*qe S ρ s ^ 4:=
        a1 hsq (by positivity)
    _ =(3*bL ρ.root*qe S ρ s) ^ 4:=by ring
theorem PRPart1.pre_le (hpr:PRPart1 S P ρ θ) (hT:T⊆V 𝕜 S)
    (ih :∀b∈T,y5 S ρ θ b) (hD:D.Valid S T) {n:ℕ} (hn:n∈D.A)
    {s:Finset (ℕ×ℕ)} (hs:qd S ρ s)
    (hsτ :∀p∈s,(ρ.entry p.1 p.2).I.hi≤ qy n) :
    D.weight n*‖q1 S ρ θ (D.Q n) s‖≤
      D.weight n*qy n/DN n*zZ ρ.root*qe S ρ s:=by
  classical
  have hnl:=(hD.ib1 hn).isLabel
  have hR:=qa (S:=S) (ρ:=ρ) s
  have hB:=yF ρ.root
  have hw:=D.wn1 n
  have hq0:=qj n (D.r n)
  have hq:=qO (hD.r_pos n hn) hnl.pN_nonneg
  have hτt:S.t₀≤ qy n:=by have:=hnl.two_t₀_le_tauN; omega
  obtain ⟨K,hKlo,hKhi⟩ :∃K:LIPart1,K.lo=S.t₀ ∧ K.hi=qy n:=
    ⟨⟨S.t₀,qy n,hτt⟩,rfl,rfl⟩
  set Rl:=(D.R n).filter λj=>(D.entry n j).I.Meets K with hRl
  have yJ:∑ j∈D.R n,‖q1 S ρ θ (D.entry n j).d s‖ =
      ∑ j∈Rl,‖q1 S ρ θ (D.entry n j).d s‖:=by
    rw [hRl,sum_filter]
    refine a9 rfl λj hj=>?_
    split_ifs with h
    · rfl
    · rw [hpr.evalOn_entry_eq_zero hT hD hn hj hs λp hp hm=>h ?_,norm_zero]
      have h1:=hsτ p hp
      have h2:=(hD.entry_valid_of_mem hn hj).t₀_le
      have h3:=(D.entry n j).I.lo_le_hi
      unfold LIPart1.Meets at hm ⊢;omega
  have vW:(Rl.card:ℝ)≤ qy n:=by
    have h1:=LIPart1.l1 (s:=D.R n)
      (I:=λj=>(D.entry n j).I) (λj hj j' hj' hne=>hD.nm1 hn hj hj' hne) K
    have h2:Rl.card≤ qy n:=by
      refine c8 h1 ?_
      rw [hKlo,hKhi]
      have:=S.four_le_t₀
      omega
    exact_mod_cast h2
  have zi :∀j∈Rl,‖q1 S ρ θ (D.entry n j).d s‖≤ zZ ρ.root*qe S ρ s:=
    λj hj=>qB hD hn (mem_filter.1 hj).1 (a8 hB hR)
      λb hb _=>(ih b hb s hs).1
  calc D.weight n*‖q1 S ρ θ (D.Q n) s‖
      ≤ D.weight n*qp n (D.r n)*∑ j∈D.R n,‖q1 S ρ θ (D.entry n j).d s‖:=
        qQ hD hn s
    _ =D.weight n*qp n (D.r n)*∑ j∈Rl,‖q1 S ρ θ (D.entry n j).d s‖:=by
        rw [yJ]
    _ ≤ D.weight n*qp n (D.r n)*(Rl.card*(zZ ρ.root*qe S ρ s)):=by
        refine a1 ?_ (a8 hw hq0)
        calc ∑ j∈Rl,‖q1 S ρ θ (D.entry n j).d s‖
            ≤∑ j∈Rl,zZ ρ.root*qe S ρ s:=a0 zi
          _ =Rl.card*(zZ ρ.root*qe S ρ s):=by rw [sum_const,nsmul_eq_mul]
    _ ≤ D.weight n*(DN n)⁻¹*(qy n*(zZ ρ.root*qe S ρ s)):=
        c3 (a1 hq hw)
          (a2 vW (a8 hB hR)) (by positivity)
          (a8 hw (inv_nonneg.2 (qz n).le))
    _ =D.weight n*qy n/DN n*zZ ρ.root*qe S ρ s:=by rw [div_eq_mul_inv]; ring
theorem PRPart1.small_le (hpr:PRPart1 S P ρ θ) (hT:T⊆V 𝕜 S)
    (ih :∀b∈T,y5 S ρ θ b) (hD:D.Valid S T) {n:ℕ} (hn:n∈D.A)
    {s:Finset (ℕ×ℕ)} (hs:qd S ρ s) :
    D.weight n*‖q1 S ρ θ (D.Q n) s‖≤
      D.weight n/DN n*zZ ρ.root*qe S ρ s +
        D.weight n*√(n:ℝ)*qS ρ.root*qe S ρ s:=by
  classical
  have hR:=qa (S:=S) (ρ:=ρ) s
  have hA:=qA ρ.root
  have hB:=yF ρ.root
  have hw:=D.wn1 n
  have hnl:=(hD.ib1 hn).isLabel
  have hq0:=qj n (D.r n)
  have hq:=qO (hD.r_pos n hn) hnl.pN_nonneg
  have hqr:=vr (hD.r_pos n hn) (hD.r_le n hn)
  have hlo :∀p∈s,qy ρ.root < (ρ.entry p.1 p.2).I.lo:=by
    intro p hp
    have h1:=hpr.cut _ (hs p hp).1 _ (hs p hp).2
    have h2:=hpr.cutP (ρ.label S p.1)
    have h3:qy ρ.root≤ qy (ρ.label S p.1):=wz (hpr.root_lt_label p.1).le
    omega
  have pS:=jN (D.R n) (λj=>(D.entry n j).I)
    (λj hj j' hj'=>hD.nm1 hn hj hj') (qy ρ.root)
    (λj=>‖q1 S ρ θ (D.entry n j).d s‖) (X:=zZ ρ.root*qe S ρ s)
    (λj hj hlt=>by
      rw [hpr.evalOn_entry_eq_zero hT hD hn hj hs λp hp hm'=>?_,norm_zero]
      have:=hlo p hp
      unfold LIPart1.Meets at hm'
      omega)
    (λj hj _=>qB hD hn hj (a8 hB hR) λb hb _=>
      (ih b hb s hs).1) (a8 hB hR)
  have mZ:∑ j∈(D.R n).filter (λj=>qy ρ.root < (D.entry n j).I.lo),
      ‖q1 S ρ θ (D.entry n j).d s‖≤ D.r n*(qS ρ.root*qe S ρ s):=by
    calc ∑ j∈(D.R n).filter (λj=>qy ρ.root < (D.entry n j).I.lo),
          ‖q1 S ρ θ (D.entry n j).d s‖
        ≤∑ j∈(D.R n).filter (λj=>qy ρ.root < (D.entry n j).I.lo),
            qS ρ.root*qe S ρ s:=by
          refine a0 λj hj=>?_
          obtain ⟨hjR,hjlo⟩:=mem_filter.1 hj
          exact qB hD hn hjR (a8 hA hR) λb hb hbI=>
            (ih b hb s hs).2 (Or.inl (c7 hjlo hbI))
      _ =((D.R n).filter (λj=>qy ρ.root < (D.entry n j).I.lo)).card *
            (qS ρ.root*qe S ρ s):=by rw [sum_const,nsmul_eq_mul]
      _ ≤ D.r n*(qS ρ.root*qe S ρ s):=
          a2
            (by exact_mod_cast ((card_filter_le _ _).trans (hD.card_R n hn)))
            (a8 hA hR)
  calc D.weight n*‖q1 S ρ θ (D.Q n) s‖
      ≤ D.weight n*qp n (D.r n)*∑ j∈D.R n,‖q1 S ρ θ (D.entry n j).d s‖:=
        qQ hD hn s
    _ ≤ D.weight n*qp n (D.r n) *
          (zZ ρ.root*qe S ρ s+D.r n*(qS ρ.root*qe S ρ s)):=
        a1 (pS.trans (c5 le_rfl mZ)) (a8 hw hq0)
    _ =D.weight n*qp n (D.r n)*zZ ρ.root*qe S ρ s +
          D.weight n*(qp n (D.r n)*D.r n)*qS ρ.root*qe S ρ s:=by ring
    _ ≤ D.weight n*(DN n)⁻¹*zZ ρ.root*qe S ρ s +
          D.weight n*√(n:ℝ)*qS ρ.root*qe S ρ s:=by
        refine c5 ?_ ?_
        · exact a2 (a2
            (a1 hq hw) hB) hR
        · exact a2 (a2
            (a1 hqr hw) hA) hR
    _ =_:=by rw [div_eq_mul_inv]
theorem PRPart1.evalOn_Q_eq_zero_of_strong (hpr:PRPart1 S P ρ θ) (hT:T⊆V 𝕜 S)
  (hD:D.Valid S T) (wk:D.strong=true) {n n':ℕ} (hn:n∈D.A)
  (hn':n' ∈D.A) {k k':ℕ} (hkk':k < k') (hk':k' < ρ.root) (hnk:ρ.label S k=n)
  (hnk':ρ.label S k' =n') {s:Finset (ℕ×ℕ)} (hs:qd S ρ s)
  (hsk :∀p∈s,p.1=k) :
  q1 S ρ θ (D.Q n) s=0:=by
 classical
 have hk:k < ρ.root:=hkk'.trans hk'
 have hV :∀a∈V 𝕜 S,∀j,a.f j∈F₀ 𝕜 S:=λa ha j=>mem_F₀_of_mem_V S ha j
 have hTF :∀a∈T,∀j,a.f j∈F₀ 𝕜 S:=λa ha=>hV a (hT ha)
 have zM :∀{n₀ k₀:ℕ},n₀∈D.A→ρ.label S k₀=n₀→
   (D.record n₀).root=ρ.root:=by
  intro n₀ k₀ hn₀ he
  rw [← (hD.record_valid n₀ hn₀).rootOf_label hTF (D.blk n₀),hD.label_eq n₀ hn₀,← he,
   hpr.valid.rootOf_label hV k₀]
 have pV:D.record n=D.record n':=
  hD.strong_rule wk n hn n' hn' ((zM hn hnk).trans (zM hn' hnk').symm)
 have hv:(D.record n).Valid S T:=hD.record_valid n hn
 have bp:ρ.prefixAt k=(D.record n).prefixAt (D.blk n):=
  hpr.valid.prefixAt_eq_of_label_eq hv hV hTF (by rw [hnk,hD.label_eq n hn])
 have hpre':ρ.prefixAt k' =(D.record n).prefixAt (D.blk n'):=by
  rw [pV]
  exact hpr.valid.prefixAt_eq_of_label_eq (hD.record_valid n' hn') hV hTF
   (by rw [hnk',hD.label_eq n' hn'])
 have tS :∀{k₀:ℕ},k₀ < ρ.root→∀{b:ℕ},b < (D.record n).root→
   ρ.prefixAt k₀=(D.record n).prefixAt b→k₀=b:=by
  intro k₀ hk₀ b hb h
  have h1:=congrArg (λP:PrefixPart1 𝕜=>P.2.length) h
  simp only [RCPart1.prefixAt,List.length_map,List.length_take] at h1;rw [hpr.valid.length_blocks,hv.length_blocks] at h1;omega
 have tH:D.blk n=k:=(tS hk (hD.blk_lt n hn) bp).symm
 have hblk':D.blk n' =k':=by
  have hb:D.blk n' < (D.record n).root:=by rw [pV]; exact hD.blk_lt n' hn'
  exact (tS hk' hb hpre').symm
 have j2:(ρ.block k).map EntryPart1.formal=((D.record n).block k).map EntryPart1.formal:=by
  have h1:=congrArg (λP:PrefixPart1 𝕜=>P.2[k]?) hpre'
  simp only [RCPart1.prefixAt,List.getElem?_map] at h1;rw [List.getElem?_take_of_lt hkk',hblk',List.getElem?_take_of_lt hkk'] at h1
  have key :∀l:List (List (EntryPart1 𝕜)),(l.getD k []).map EntryPart1.formal =
    ((l[k]?).map (List.map EntryPart1.formal)).getD []:=by
   intro l
   rw [List.getD_eq_getElem?_getD]
   cases l[k]? <;> rfl
  unfold RCPart1.block;rw [key,key,h1]
 have pT :∀j,(D.entry n j).d=(ρ.entry k j).d:=by
  intro j
  have h1:(ρ.entry k j).formal=(D.entry n j).formal:=by
   unfold RADPart1.entry RCPart1.entry;rw [tH,← List.getD_map _ _ EntryPart1.formal,← List.getD_map _ _ EntryPart1.formal,j2]
  exact (congrArg FormalEntry.d h1).symm
 rw [mt]
 refine mul_eq_zero_of_right _ (sum_eq_zero λj hj=>?_)
 have hjn:j < ρ.label S k:=hnk ▸ mem_range.1 (hD.R_sub n hn hj)
 have hvj:=hpr.entry_valid hk hjn
 rw [pT j]
 refine mul_eq_zero_of_right _ (sum_eq_zero λp hp=>?_)
 refine mul_eq_zero_of_right _ ?_
 have hp1:=hsk p hp
 by_cases hpj:p=(k,j)
 ·rw [hpj]
  exact hvj.annihilates
 ·exact hpr.pair_eq_zero (hs p hp) hvj.support_d_subset
   (hpr.nm1 (hs p hp) ⟨hk,hjn⟩ hpj)
theorem RADPart1.Valid.weight_le_sqrt (hD:D.Valid S T) {n:ℕ} (hn:n∈D.A) :
    D.weight n≤√(n:ℝ):=by
  refine (D.ws1 n).trans ?_
  have hK:=hD.root_lt hn
  have hn1:(1:ℝ)≤ n:=by
    have:=(hD.ib1 hn).isLabel.two_le
    exact_mod_cast (by omega:1≤ n)
  rw [sL,sqrt_eq_rpow]
  calc ((D.record n).root:ℝ) ^ (3/8:ℝ)≤(n:ℝ) ^ (3/8:ℝ):=
        c2 (Nat.cast_nonneg _) (by exact_mod_cast hK.le) (by norm_num)
    _ ≤(n:ℝ) ^ (1/2:ℝ):=a4 hn1 (by norm_num)
theorem wF {t₀ m:ℕ} (hm:IsLabel t₀ m) (A:Finset ℕ) (w:ℕ→ℝ)
    (hA :∀n∈A,IsLabel t₀ n) (hw :∀n∈A,w n≤√(n:ℝ)) :
    ∑ n∈A.filter (· < m),w n*√(n:ℝ)≤2*DN m ^ (1/50:ℝ):=by
  classical
  set X:=DN m ^ (1/100:ℝ) with hX
  have hX1:1≤ X:=one_le_rpow (zs m) (by norm_num)
  have hle :∀n∈A.filter (· < m),(n:ℝ)≤ X:=by
    intro n hn
    obtain ⟨hnA,hnm⟩:=mem_filter.1 hn
    have h:=yP (hA n hnA) hm hnm
    calc (n:ℝ)=((n:ℝ) ^ 100) ^ (1/100:ℝ):=by
          rw [← rpow_natCast,← rpow_mul (Nat.cast_nonneg _)]; norm_num
      _ ≤ X:=c2 (by positivity) h (by norm_num)
  have zG:((A.filter (· < m)).card:ℝ)≤2*X:=by
    have kD:A.filter (· < m)⊆range (⌊X⌋₊+1):=by
      intro n hn
      rw [mem_range,Nat.lt_succ_iff]
      exact Nat.le_floor (hle n hn)
    have h1:=card_le_card kD
    rw [card_range] at h1
    have h2:((⌊X⌋₊+1:ℕ):ℝ)≤ X+1:=by
      push_cast
      linarith [Nat.floor_le (by linarith:(0:ℝ)≤ X)]
    have h3:((A.filter (· < m)).card:ℝ)≤((⌊X⌋₊+1:ℕ):ℝ):=by exact_mod_cast h1
    linarith
  have zi :∀n∈A.filter (· < m),w n*√(n:ℝ)≤ X:=by
    intro n hn
    calc w n*√(n:ℝ)≤√(n:ℝ)*√(n:ℝ):=
          a2 (hw n (mem_filter.1 hn).1) (sqrt_nonneg _)
      _ =n:=mul_self_sqrt (Nat.cast_nonneg n)
      _ ≤ X:=hle n hn
  calc ∑ n∈A.filter (· < m),w n*√(n:ℝ)≤∑ n∈A.filter (· < m),X:=
        a0 zi
    _ =(A.filter (· < m)).card*X:=by rw [sum_const,nsmul_eq_mul]
    _ ≤2*X*X:=a2 zG (by linarith)
    _ =2*DN m ^ (1/50:ℝ):=by
        rw [hX,mul_assoc,← rpow_add (qz m)]; norm_num
theorem vs {t₀ L m:ℕ} (hL:IsLabel t₀ L) (hm:IsLabel t₀ m) (hLm:L < m) :
    dN m*DN m ^ (1/50:ℝ)≤(L:ℝ) ^ (-(23:ℝ)):=by
  have hD0:=qz m
  have hL0:(0:ℝ) < L:=by
    have:=hL.two_le
    exact_mod_cast (by omega:0 < L)
  have h:=yP hL hm hLm
  rw [dN,← rpow_add hD0]
  calc DN m ^ (-(1/4:ℝ)+1/50)≤((L:ℝ) ^ 100) ^ (-(1/4:ℝ)+1/50):=
        rpow_le_rpow_of_nonpos (by positivity) h (by norm_num)
    _ =(L:ℝ) ^ (-(23:ℝ)):=by
        rw [← rpow_natCast,← rpow_mul hL0.le]; norm_num
end Test
end NAPart1.CN
end
section
namespace NAPart1.CN
variable {𝕜:Type*} [RCLike 𝕜] (S:Setup)
def z4 (s:Finset (ℕ×ℕ)) (k:ℕ):Finset (ℕ×ℕ):=s.filter λp=>p.1=k
def jO (ρ:RCPart1 𝕜) (s:Finset (ℕ×ℕ)) (n:ℕ):Finset (ℕ×ℕ):=
 s.filter λp=>n < ρ.label S p.1
def ws (ρ:RCPart1 𝕜) (s:Finset (ℕ×ℕ)) (n:ℕ):Finset (ℕ×ℕ):=
 s.filter λp=>ρ.label S p.1=n
def k7 (ρ:RCPart1 𝕜) (s:Finset (ℕ×ℕ)) (n:ℕ):Finset (ℕ×ℕ):=
 s.filter λp=>ρ.label S p.1 < n
def uD (ρ:RCPart1 𝕜) (s:Finset (ℕ×ℕ)) (n:ℕ):ℕ:=(k7 S ρ s n).sup Prod.fst
def yp (ρ:RCPart1 𝕜) (θ:ℕ→ℕ→𝕜) (D:RADPart1 𝕜) (s:Finset (ℕ×ℕ))
  (n:ℕ):ℝ:=
 if (k7 S ρ s n).Nonempty ∧ ρ.label S (uD S ρ s n)≤ D.r n then
  D.weight n*‖q1 S ρ θ (D.Q n) (z4 s (uD S ρ s n))‖ else 0
def y0 (ρ:RCPart1 𝕜) (D:RADPart1 𝕜) (s:Finset (ℕ×ℕ)) (n:ℕ):ℝ:=
 ∑ k∈range ρ.root,if n < ρ.label S k then
  bL ρ.root*D.weight n*√(n:ℝ)*dN (ρ.label S k)*qe S ρ (z4 s k) else 0
def qE (ρ:RCPart1 𝕜) (θ:ℕ→ℕ→𝕜) (D:RADPart1 𝕜) (s:Finset (ℕ×ℕ))
  (n:ℕ):ℝ:=
 D.weight n*‖q1 S ρ θ (D.Q n) (ws S ρ s n)‖
variable {S}
section Parts
variable {P:ℕ → ℕ} {ρ:RCPart1 𝕜} {θ:ℕ → ℕ → 𝕜} {T:Set (qN 𝕜)}
 {D:RADPart1 𝕜}
theorem mv (f:ℕ→₀ 𝕜) (s:Finset (ℕ×ℕ)) (n:ℕ) :
  q1 S ρ θ f s=q1 S ρ θ f (jO S ρ s n)+q1 S ρ θ f (ws S ρ s n) +
   q1 S ρ θ f (k7 S ρ s n):=by
 classical
 unfold q1 jO ws k7
 rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib,
  ← sum_add_distrib]
 refine a9 rfl λp _=>?_
 rcases lt_trichotomy n (ρ.label S p.1) with h | h | h
 ·simp [h,h.ne',not_lt.2 h.le]
 ·simp [h]
 ·simp [h,h.ne,not_lt.2 h.le]
theorem kN {s:Finset (ℕ×ℕ)} (hs:qd S ρ s) (f:ℕ→₀ 𝕜) :
  q1 S ρ θ f s=∑ k∈range ρ.root,q1 S ρ θ f (z4 s k):=by
 classical
 unfold q1 z4
 exact (sum_fiberwise_of_maps_to (λp hp=>mem_range.2 (hs p hp).1) _).symm
theorem yT (s:Finset (ℕ×ℕ)) (k:ℕ):z4 s k⊆s:=filter_subset _ _
theorem kr {s:Finset (ℕ×ℕ)} {k:ℕ} {p:ℕ×ℕ} (hp:p∈z4 s k):p.1=k:=
 (mem_filter.1 hp).2
theorem PRPart1.entry_mem_block (hpr:PRPart1 S P ρ θ) {p:ℕ×ℕ}
  (hp:p.1 < ρ.root ∧ p.2 < ρ.label S p.1):ρ.entry p.1 p.2∈ρ.block p.1:=by
 unfold RCPart1.entry
 have hj:p.2 < (ρ.block p.1).length:=by rw [hpr.valid.length_block p.1 hp.1]; exact hp.2
 rw [List.getD_eq_getElem _ _ hj]
 exact List.getElem_mem hj
theorem PRPart1.record_root_eq (hpr:PRPart1 S P ρ θ) (hT:T⊆V 𝕜 S) (hD:D.Valid S T)
  {n k:ℕ} (hn:n∈D.A) (hnk:ρ.label S k=n):(D.record n).root=ρ.root:=by
 have hV :∀a∈V 𝕜 S,∀j,a.f j∈F₀ 𝕜 S:=λa ha j=>mem_F₀_of_mem_V S ha j
 have hTF :∀a∈T,∀j,a.f j∈F₀ 𝕜 S:=λa ha=>hV a (hT ha)
 rw [← (hD.record_valid n hn).rootOf_label hTF (D.blk n),hD.label_eq n hn,← hnk,
  hpr.valid.rootOf_label hV k]
theorem PRPart1.sgt_le (hpr:PRPart1 S P ρ θ) (hT:T⊆V 𝕜 S)
    (ih :∀b∈T,y5 S ρ θ b) (hD:D.Valid S T) {n:ℕ} (hn:n∈D.A)
    {s:Finset (ℕ×ℕ)} (hs:qd S ρ s) :
    D.weight n*‖q1 S ρ θ (D.Q n) (jO S ρ s n)‖≤
      ρ.root*(D.weight n/DN n*qS ρ.root*qe S ρ s)+y0 S ρ D s n:=by
  classical
  have hR:=qa (S:=S) (ρ:=ρ) s
  have hX:0≤ D.weight n/DN n*qS ρ.root*qe S ρ s:=
    a8 (a8 (div_nonneg (D.wn1 n) (qz n).le) (qA _)) hR
  have bP:jO S ρ s n⊆s:=c1 _ _
  have zi :∀k∈range ρ.root,
      D.weight n*‖q1 S ρ θ (D.Q n) (z4 (jO S ρ s n) k)‖≤
        D.weight n/DN n*qS ρ.root*qe S ρ s +
          (if n < ρ.label S k then bL ρ.root*D.weight n*√(n:ℝ)*dN (ρ.label S k) *
            qe S ρ (z4 s k) else 0):=by
    intro k hk
    have hk':=mem_range.1 hk
    have hts:z4 (jO S ρ s n) k⊆s:=(yT _ _).trans bP
    have htk:z4 (jO S ρ s n) k⊆z4 s k:=λp hp=>
      mem_filter.2 ⟨hts hp,kr hp⟩
    have ht:qd S ρ (z4 (jO S ρ s n) k):=hs.mono hts
    split_ifs with h
    · refine (hpr.earlier_le hT ih hD hn hk' ht λp hp=>kr hp).trans
        (c5 ?_ ?_)
      · exact a1 (yS hts)
          (a8 (div_nonneg (D.wn1 n) (qz n).le) (qA _))
      · exact a1 (yS htk) (a8 (a8 (a8
          (qf _) (D.wn1 n)) (sqrt_nonneg _))
          (a7 (qz _).le _))
    · have he:z4 (jO S ρ s n) k=∅:=by
        refine eq_empty_of_forall_notMem λp hp=>h ?_
        have h1:=kr hp
        have h2:=(mem_filter.1 ((yT _ _) hp)).2
        rwa [h1] at h2
      rw [he,zm,norm_zero,mul_zero,add_zero]
      exact hX
  rw [kN (hs.mono bP)]
  calc D.weight n*‖∑ k∈range ρ.root,q1 S ρ θ (D.Q n) (z4 (jO S ρ s n) k)‖
      ≤∑ k∈range ρ.root,
          D.weight n*‖q1 S ρ θ (D.Q n) (z4 (jO S ρ s n) k)‖:=by
        rw [← mul_sum]
        exact a1 (c4 _ _) (D.wn1 n)
    _ ≤∑ k∈range ρ.root,(D.weight n/DN n*qS ρ.root*qe S ρ s +
          (if n < ρ.label S k then bL ρ.root*D.weight n*√(n:ℝ)*dN (ρ.label S k) *
            qe S ρ (z4 s k) else 0)):=a0 zi
    _ =ρ.root*(D.weight n/DN n*qS ρ.root*qe S ρ s)+y0 S ρ D s n:=by
        rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul];rfl
theorem PRPart1.slt_le (hpr:PRPart1 S P ρ θ) (hT:T⊆V 𝕜 S)
    (ih :∀b∈T,y5 S ρ θ b) (hD:D.Valid S T) {n:ℕ} (hn:n∈D.A)
    {s:Finset (ℕ×ℕ)} (hs:qd S ρ s) :
    D.weight n*‖q1 S ρ θ (D.Q n) (k7 S ρ s n)‖≤
      D.weight n*qy n/DN n*(zZ ρ.root+2*bL ρ.root)*qe S ρ s +
        yp S ρ θ D s n:=by
  classical
  have hR:=qa (S:=S) (ρ:=ρ) s
  have hw:=D.wn1 n
  have hb:=qf ρ.root
  have hB:=yF ρ.root
  have hY:0≤ D.weight n*qy n/DN n:=by
    have:=qz n
    positivity
  have tf:0≤ yp S ρ θ D s n:=by
    unfold yp
    split_ifs
    · exact a8 hw (a6 _)
    · exact le_rfl
  have b6:k7 S ρ s n⊆s:=c1 _ _
  rcases (k7 S ρ s n).eq_empty_or_nonempty with he | hne
  · rw [he,zm,norm_zero,mul_zero]
    exact add_nonneg (a8 (a8 hY (add_nonneg hB (by positivity))) hR) tf
  obtain ⟨p₀,hp₀,hp₀k⟩:=exists_mem_eq_sup _ hne Prod.fst
  set k:=uD S ρ s n with hk
  have hkp:p₀.1=k:=hp₀k.symm
  have hp₀s:=b6 hp₀
  have hkL:k < ρ.root:=hkp ▸ (hs p₀ hp₀s).1
  have hmk:ρ.label S k < n:=hkp ▸ (mem_filter.1 hp₀).2
  have bi:(k7 S ρ s n).filter (λp=>p.1=k)=z4 s k:=by
    ext p
    simp only [k7,z4,mem_filter]
    constructor
    · rintro ⟨⟨hp,_⟩,hpk⟩
      exact ⟨hp,hpk⟩
    · rintro ⟨hp,hpk⟩
      exact ⟨⟨hp,hpk ▸ hmk⟩,hpk⟩
  have bp :∀p∈(k7 S ρ s n).filter (λp=>¬ p.1=k),
      (ρ.entry p.1 p.2).I.hi≤ qy n:=by
    intro p hp
    obtain ⟨hpslt,hpk⟩:=mem_filter.1 hp
    have dd:p.1≤ k:=le_sup (f:=Prod.fst) hpslt
    have de:p.1 < k:=lt_of_le_of_ne dd hpk
    have pV:=hs p (b6 hpslt)
    have h1:=hpr.valid.hi_le_tauN_label de hkL (hpr.entry_mem_block pV)
    exact h1.trans (wz hmk.le)
  have br:qd S ρ ((k7 S ρ s n).filter (λp=>¬ p.1=k)):=
    hs.mono ((c1 _ _).trans b6)
  have bq:=hpr.pre_le hT ih hD hn br bp
  have hpreB':D.weight n*‖q1 S ρ θ (D.Q n) ((k7 S ρ s n).filter
      (λp=>¬ p.1=k))‖≤ D.weight n*qy n/DN n*zZ ρ.root*qe S ρ s:=
    bq.trans (a1 (yS ((c1 _ _).trans b6))
      (a8 hY hB))
  have tR:D.weight n*‖q1 S ρ θ (D.Q n) (z4 s k)‖≤
      D.weight n*qy n/DN n*(2*bL ρ.root)*qe S ρ s+yp S ρ θ D s n:=by
    by_cases hr:ρ.label S k≤ D.r n
    · have:yp S ρ θ D s n=D.weight n*‖q1 S ρ θ (D.Q n) (z4 s k)‖:=by
        unfold yp;rw [ite_eq_leftPart1 ⟨hne,hr⟩]
      rw [this]
      exact le_add_of_nonneg_left (a8 (a8 hY (by positivity)) hR)
    · push Not at hr
      have h1:=hpr.later_short_le hT hD hn hkL hmk hr (hs.mono (yT s k))
        λp hp=>kr hp
      refine le_add_of_le_of_nonneg (h1.trans ?_) tf
      calc 2*bL ρ.root*(D.weight n*qy n/DN n)*qe S ρ (z4 s k)
          ≤2*bL ρ.root*(D.weight n*qy n/DN n)*qe S ρ s:=
            a1 (yS (yT s k)) (by positivity)
        _ =D.weight n*qy n/DN n*(2*bL ρ.root)*qe S ρ s:=by ring
  rw [← vq (D.Q n) (k7 S ρ s n) (λp=>p.1=k),bi]
  calc D.weight n*‖q1 S ρ θ (D.Q n) (z4 s k) +
        q1 S ρ θ (D.Q n) ((k7 S ρ s n).filter (λp=>¬ p.1=k))‖
      ≤ D.weight n*‖q1 S ρ θ (D.Q n) (z4 s k)‖ +
          D.weight n*‖q1 S ρ θ (D.Q n) ((k7 S ρ s n).filter (λp=>¬ p.1=k))‖:=by
        rw [← mul_add]
        exact a1 (c6 _ _) hw
    _ ≤(D.weight n*qy n/DN n*(2*bL ρ.root)*qe S ρ s+yp S ρ θ D s n) +
          D.weight n*qy n/DN n*zZ ρ.root*qe S ρ s:=c5 tR hpreB'
    _ =_:=by ring
theorem PRPart1.hi_le (hpr:PRPart1 S P ρ θ) (hT:T⊆V 𝕜 S)
    (ih :∀b∈T,y5 S ρ θ b) (hD:D.Valid S T) {n:ℕ} (hn:n∈D.A)
    (hLn:ρ.root < n) {s:Finset (ℕ×ℕ)} (hs:qd S ρ s) :
    D.weight n*‖q1 S ρ θ (D.Q n) s‖≤
      D.weight n*qy n/DN n*(qS ρ.root+zZ ρ.root+2*bL ρ.root)*qe S ρ s +
        y0 S ρ D s n+qE S ρ θ D s n+yp S ρ θ D s n:=by
  have hw:=D.wn1 n
  have hR:=qa (S:=S) (ρ:=ρ) s
  have h1:=hpr.sgt_le hT ih hD hn hs
  have h3:=hpr.slt_le hT ih hD hn hs
  have hLτ:(ρ.root:ℝ)≤ qy n:=by
    exact_mod_cast js hpr.isLabel_root (hD.ib1 hn).isLabel hLn
  have h1':(ρ.root:ℝ)*(D.weight n/DN n*qS ρ.root*qe S ρ s)≤
      D.weight n*qy n/DN n*qS ρ.root*qe S ρ s:=by
    have hX:0≤ D.weight n/DN n*qS ρ.root*qe S ρ s:=
      a8 (a8 (div_nonneg hw (qz n).le) (qA _)) hR
    calc (ρ.root:ℝ)*(D.weight n/DN n*qS ρ.root*qe S ρ s)
        ≤ qy n*(D.weight n/DN n*qS ρ.root*qe S ρ s):=
          a2 hLτ hX
      _ =D.weight n*qy n/DN n*qS ρ.root*qe S ρ s:=by ring
  rw [mv (D.Q n) s n]
  calc D.weight n*‖q1 S ρ θ (D.Q n) (jO S ρ s n) +
        q1 S ρ θ (D.Q n) (ws S ρ s n)+q1 S ρ θ (D.Q n) (k7 S ρ s n)‖
      ≤ D.weight n*‖q1 S ρ θ (D.Q n) (jO S ρ s n)‖+qE S ρ θ D s n +
          D.weight n*‖q1 S ρ θ (D.Q n) (k7 S ρ s n)‖:=by
        unfold qE;rw [← mul_add,← mul_add]
        exact a1 ((c6 _ _).trans
          (c5 (c6 _ _) le_rfl)) hw
    _ ≤(ρ.root*(D.weight n/DN n*qS ρ.root*qe S ρ s)+y0 S ρ D s n) +
          qE S ρ θ D s n+(D.weight n*qy n/DN n*(zZ ρ.root+2*bL ρ.root) *
            qe S ρ s+yp S ρ θ D s n):=c5 (c5 h1 le_rfl) h3
    _ ≤(D.weight n*qy n/DN n*qS ρ.root*qe S ρ s+y0 S ρ D s n) +
          qE S ρ θ D s n+(D.weight n*qy n/DN n*(zZ ρ.root+2*bL ρ.root) *
            qe S ρ s+yp S ρ θ D s n):=by gcongr
    _ =_:=by ring
end Parts
section Sums
variable {P:ℕ → ℕ} {ρ:RCPart1 𝕜} {θ:ℕ → ℕ → 𝕜} {T:Set (qN 𝕜)}
 {D:RADPart1 𝕜}
theorem IsLabel.thousand_le {t₀ L:ℕ} (hL:IsLabel t₀ L):(1000:ℝ)≤ L:=by
 have hL1:(1:ℝ)≤ L:=by exact_mod_cast (c8 (by norm_num) hL.two_le:1≤ L)
 have h1:(10:ℝ) ^ 100≤ DN L:=hL.DN_ge
 have h2:DN L≤(L:ℝ) ^ (1/100:ℝ):=hL.DN_le_rpow
 have h3:(L:ℝ) ^ (1/100:ℝ)≤ L:=
  (a4 hL1 (by norm_num:(1/100:ℝ)≤1)).trans_eq
   (rpow_one _)
 have h4:(1000:ℝ)≤10 ^ 100:=by norm_num
 linarith
theorem IsLabel.rpow_neg_le {t₀ L:ℕ} (hL:IsLabel t₀ L) {c:ℝ} (hc:1≤ c) :
    (L:ℝ) ^ (-c)≤1/1000:=by
  have h:=hL.thousand_le
  have hL1:(1:ℝ)≤ L:=c8 (by norm_num) h
  calc (L:ℝ) ^ (-c)≤(L:ℝ) ^ (-1:ℝ):=a4 hL1 (by linarith)
    _ =(L:ℝ)⁻¹:=rpow_neg_one _
    _ ≤1/1000:=by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h
theorem jt (hD:D.Valid S T) {L:ℕ} (hL:IsLabel S.t₀ L) (A':Finset ℕ)
  (hA':A'⊆D.A) (hgt :∀n∈A',L < n) :
  ∑ n∈A',D.weight n*qy n/DN n≤(L:ℝ) ^ (-(20:ℝ)):=by
 refine c8 (a0 λn _=>?_) (ym hL A'
  (λn=>(D.record n).root) (λn hn=>⟨(hD.ib1 (hA' hn)).isLabel,hgt n hn⟩)
  (λn hn=>⟨(hD.isRoot (hA' hn)).isLabel,hD.root_lt (hA' hn)⟩))
 exact div_le_div_of_nonneg_right (a2 (D.ws1 n)
  (Nat.cast_nonneg _)) (qz n).le
theorem vt (hD:D.Valid S T) (A':Finset ℕ) (hA':A'⊆D.A) :
  ∑ n∈A',D.weight n/DN n≤2/10 ^ 9:=by
 refine c8 (a0 λn _=>?_) (yG A'
  (λn=>(D.record n).root) (λn hn=>(hD.ib1 (hA' hn)).isLabel)
  (λn hn=>⟨(hD.isRoot (hA' hn)).isLabel,hD.root_lt (hA' hn)⟩))
 exact div_le_div_of_nonneg_right (D.ws1 n) (qz n).le
theorem PRPart1.sum_earlierVal_le (hpr:PRPart1 S P ρ θ) (hD:D.Valid S T) (A':Finset ℕ)
    (hA':A'⊆D.A) (s:Finset (ℕ×ℕ)) :
    ∑ n∈A',y0 S ρ D s n≤
      2*bL ρ.root*(ρ.root:ℝ) ^ (-(22:ℝ))*qe S ρ s:=by
  classical
  set L:=ρ.root
  have hL:=hpr.isLabel_root
  have hL0:(0:ℝ) < L:=by
    have:=hL.two_le
    exact_mod_cast (by omega:0 < L)
  have hb:=qf L
  unfold y0;rw [sum_comm]
  calc ∑ k∈range L,∑ n∈A',(if n < ρ.label S k then bL L*D.weight n *
        √(n:ℝ)*dN (ρ.label S k)*qe S ρ (z4 s k) else 0)
      = ∑ k∈range L,bL L*dN (ρ.label S k)*qe S ρ (z4 s k) *
          ∑ n∈A'.filter (· < ρ.label S k),D.weight n*√(n:ℝ):=by
        refine a9 rfl λk _=>?_
        rw [sum_filter,mul_sum]
        refine a9 rfl λn _=>?_
        split_ifs <;> ring
    _ ≤∑ k∈range L,bL L*dN (ρ.label S k)*qe S ρ (z4 s k) *
          (2*DN (ρ.label S k) ^ (1/50:ℝ)):=by
        refine a0 λk _=>a1
          (wF (hpr.isLabel k) A' D.weight
            (λn hn=>(hD.ib1 (hA' hn)).isLabel)
            (λn hn=>hD.weight_le_sqrt (hA' hn))) ?_
        exact a8 (a8 hb (a7 (qz _).le _)) (qa _)
    _ ≤∑ k∈range L,2*bL L*(L:ℝ) ^ (-(23:ℝ))*qe S ρ s:=by
        refine a0 λk _=>?_
        have h1:=vs hL (hpr.isLabel k) (hpr.root_lt_label k)
        have h2:qe S ρ (z4 s k)≤ qe S ρ s:=yS (yT s k)
        calc bL L*dN (ρ.label S k)*qe S ρ (z4 s k) *
              (2*DN (ρ.label S k) ^ (1/50:ℝ))
            = 2*bL L*(dN (ρ.label S k)*DN (ρ.label S k) ^ (1/50:ℝ)) *
                qe S ρ (z4 s k):=by ring
          _ ≤2*bL L*(L:ℝ) ^ (-(23:ℝ))*qe S ρ s:=
              c3 (a1 h1 (by positivity)) h2 (qa _)
                (a8 (by positivity) (a7 hL0.le _))
    _ =2*bL L*(L:ℝ) ^ (-(22:ℝ))*qe S ρ s:=by
        rw [sum_const,card_range,nsmul_eq_mul,
          show (-(22:ℝ))=1+(-(23:ℝ)) by norm_num,rpow_add hL0,rpow_one]
        ring
theorem uE (ρ:RCPart1 𝕜) (θ:ℕ→ℕ→𝕜) (D:RADPart1 𝕜)
  (s:Finset (ℕ×ℕ)) (n:ℕ):0≤ qE S ρ θ D s n:=
 a8 (D.wn1 n) (a6 _)
theorem m1 (ρ:RCPart1 𝕜) (θ:ℕ→ℕ→𝕜) (D:RADPart1 𝕜)
  (s:Finset (ℕ×ℕ)) (n:ℕ):0≤ yp S ρ θ D s n:=by
 unfold yp
 split_ifs
 ·exact a8 (D.wn1 n) (a6 _)
 ·exact le_rfl
theorem jP (ρ:RCPart1 𝕜) (D:RADPart1 𝕜) (s:Finset (ℕ×ℕ))
  (n:ℕ):0≤ y0 S ρ D s n:=by
 unfold y0
 refine c0 λk _=>?_
 split_ifs
 ·exact a8 (a8 (a8 (a8 (qf _) (D.wn1 n))
   (sqrt_nonneg _)) (a7 (qz _).le _)) (qa _)
 ·exact le_rfl
theorem PRPart1.coincVal_le (hpr:PRPart1 S P ρ θ) (hT:T⊆V 𝕜 S)
  (ih :∀b∈T,y5 S ρ θ b) (hD:D.Valid S T) {n:ℕ} (hn:n∈D.A)
  {s:Finset (ℕ×ℕ)} (hs:qd S ρ s) :
  qE S ρ θ D s n≤ D.weight n/DN n*qS ρ.root*qe S ρ s +
   20*bL ρ.root*D.weight n*qe S ρ (ws S ρ s n):=by
 have hw:=D.wn1 n
 have tB:ws S ρ s n⊆s:=c1 _ _
 have hX:0≤ D.weight n/DN n*qS ρ.root:=
  a8 (div_nonneg hw (qz n).le) (qA _)
 rcases (ws S ρ s n).eq_empty_or_nonempty with he | ⟨p₀,hp₀⟩
 ·unfold qE
  rw [he,zm,norm_zero,mul_zero]
  exact add_nonneg (a8 hX (qa _))
   (a8 (a8 (a8 (by norm_num) (qf _)) hw) (qa _))
 have hp₀s:=tB hp₀
 have hk₀:=(hs p₀ hp₀s).1
 have hnk:ρ.label S p₀.1=n:=(mem_filter.1 hp₀).2
 have hsk :∀p∈ws S ρ s n,p.1=p₀.1:=λp hp=>
  hpr.label_inj (hs p (tB hp)).1 hk₀ (((mem_filter.1 hp).2).trans hnk.symm)
 have h:=hpr.coincident_le hT ih hD hn hk₀ hnk (hs.mono tB) hsk
 unfold qE
 exact h.trans (c5 (a1 (yS tB) hX) le_rfl)
theorem PRPart1.sum_coincVal_le (hpr:PRPart1 S P ρ θ) (hT:T⊆V 𝕜 S)
    (ih :∀b∈T,y5 S ρ θ b) (hD:D.Valid S T) (A':Finset ℕ) (hA':A'⊆D.A)
    {s:Finset (ℕ×ℕ)} (hs:qd S ρ s) :
    ∑ n∈A',‖D.α n‖*qE S ρ θ D s n≤
      (∑ n∈A',D.weight n*qy n/DN n)*qS ρ.root*qe S ρ s +
        20*bL ρ.root*sL ρ.root*qe S ρ s:=by
  classical
  set L:=ρ.root
  have hR:=qa (S:=S) (ρ:=ρ) s
  have hA:=qA L
  have hb:=qf L
  have hτD :∀n∈A',D.weight n/DN n≤ D.weight n*qy n/DN n:=λn hn=>by
    have hτ:(1:ℝ)≤ qy n:=by
      have:=(hD.ib1 (hA' hn)).isLabel.two_t₀_le_tauN
      have:=S.four_le_t₀
      exact_mod_cast (by omega:1≤ qy n)
    rw [mul_div_right_comm]
    exact le_mul_of_one_le_right (div_nonneg (D.wn1 n) (qz n).le) hτ
  have hτD0 :∀n,0≤ D.weight n*qy n/DN n:=λn=>by
    have:=qz n
    have:=D.wn1 n
    positivity
  have wPτ0:0≤∑ n∈A',D.weight n*qy n/DN n:=c0 λn _=>hτD0 n
  have ba:0≤(∑ n∈A',D.weight n*qy n/DN n)*qS L*qe S ρ s +
      20*bL L*sL L*qe S ρ s:=
    add_nonneg (a8 (a8 wPτ0 hA) hR)
      (a8 (a8 (a8 (by norm_num) hb) (qF _)) hR)
  set Nc:=A'.filter λn=>(ws S ρ s n).Nonempty with hNc
  have pF:Nc⊆A':=c1 _ _
  have yJ:∑ n∈A',‖D.α n‖*qE S ρ θ D s n =
      ∑ n∈Nc,‖D.α n‖*qE S ρ θ D s n:=by
    rw [hNc,sum_filter]
    refine a9 rfl λn _=>?_
    split_ifs with h
    · rfl
    · have he:ws S ρ s n=∅:=not_nonempty_iff_eq_empty.1 h
      unfold qE;rw [he,zm,norm_zero,mul_zero,mul_zero]
  have j2 :∀n∈Nc,∃k < L,ρ.label S k=n:=λn hn=>by
    obtain ⟨p,hp⟩:=(mem_filter.1 hn).2
    exact ⟨p.1,(hs p (c1 _ _ hp)).1,(mem_filter.1 hp).2⟩
  have zM :∀n∈Nc,(D.record n).root=L:=λn hn=>by
    obtain ⟨k,_,hkn⟩:=j2 n hn
    exact hpr.record_root_eq hT hD (hA' (pF hn)) hkn
  rw [yJ]
  rcases Nc.eq_empty_or_nonempty with hNe | hNne
  · rw [hNe,sum_empty]
    exact ba
  cases hstr:D.strong with
  | true=>
    set n₁:=Nc.max' hNne with hn₁def
    have hn₁:n₁∈Nc:=max'_mem _ _
    have tr :∀n∈Nc,n≠n₁→‖D.α n‖*qE S ρ θ D s n=0:=by
      intro n hn hne
      have hlt:n < n₁:=lt_of_le_of_ne (le_max' _ _ hn) hne
      obtain ⟨k,hk,hkn⟩:=j2 n hn
      obtain ⟨k',hk',hkn'⟩:=j2 n₁ hn₁
      have hkk':k < k':=(hpr.label_lt_iff hk hk').1 (by rw [hkn,hkn']; exact hlt)
      have tB :∀p∈ws S ρ s n,p.1=k:=λp hp=>
        hpr.label_inj (hs p (c1 _ _ hp)).1 hk
          ((mem_filter.1 hp).2.trans hkn.symm)
      unfold qE;rw [hpr.evalOn_Q_eq_zero_of_strong hT hD hstr (hA' (pF hn)) (hA' (pF hn₁)) hkk' hk'
        hkn hkn' (s:=ws S ρ s n) (hs.mono (c1 _ _)) tB,norm_zero,
        mul_zero,mul_zero]
    rw [sum_eq_single_of_mem n₁ hn₁ tr]
    have hw₁:D.weight n₁=sL L:=by
      unfold RADPart1.weight;rw [hstr,zM n₁ hn₁];rfl
    have h1:=hpr.coincVal_le hT ih hD (hA' (pF hn₁)) hs
    have hα:=hD.na1 (hA' (pF hn₁))
    have wj:D.weight n₁*qy n₁/DN n₁≤∑ n∈A',D.weight n*qy n/DN n:=
      single_le_sum (f:=λn=>D.weight n*qy n/DN n) (λn _=>hτD0 n)
        (pF hn₁)
    calc ‖D.α n₁‖*qE S ρ θ D s n₁≤1*qE S ρ θ D s n₁:=
          a2 hα (uE _ _ _ _ _)
      _ =qE S ρ θ D s n₁:=one_mul _
      _ ≤ D.weight n₁/DN n₁*qS L*qe S ρ s +
            20*bL L*D.weight n₁*qe S ρ (ws S ρ s n₁):=h1
      _ ≤(∑ n∈A',D.weight n*qy n/DN n)*qS L*qe S ρ s +
            20*bL L*sL L*qe S ρ s:=by
          refine c5 ?_ ?_
          · exact a2 (a2
              ((hτD n₁ (pF hn₁)).trans wj) hA) hR
          · rw [hw₁]
            exact a1 (yS (c1 _ _))
              (a8 (a8 (by norm_num) hb) (qF _))
  | false=>
    have hw :∀n∈Nc,D.weight n=tL L:=λn hn=>by
      unfold RADPart1.weight;rw [hstr,zM n hn];rfl
    have zG:(Nc.card:ℝ)≤ L:=by
      have kD:Nc⊆(range L).image (ρ.label S):=λn hn=>by
        obtain ⟨k,hk,hkn⟩:=j2 n hn
        exact mem_image.2 ⟨k,mem_range.2 hk,hkn⟩
      have:=(card_le_card kD).trans card_image_le
      rw [card_range] at this;exact_mod_cast this
    have d6:∑ n∈Nc,‖D.α n‖*qe S ρ (ws S ρ s n)≤
        (L:ℝ) ^ (1/4:ℝ)*qe S ρ s:=by
      refine qH Nc (λn _=>a6 _) ?_
        (λn _=>qa _) (by positivity) ?_
      · exact c8 (a3 (pF.trans hA')
          λ_ _ _=>by positivity) hD.α_norm
      · calc ∑ n∈Nc,qe S ρ (ws S ρ s n) ^ 4≤∑ n∈Nc,qe S ρ s ^ 4:=
              a0 λn _=>pow_le_pow_left₀ (qa _)
                (yS (c1 _ _)) 4
          _ =Nc.card*qe S ρ s ^ 4:=by rw [sum_const,nsmul_eq_mul]
          _ ≤ L*qe S ρ s ^ 4:=a2 zG (by positivity)
          _ =((L:ℝ) ^ (1/4:ℝ)*qe S ρ s) ^ 4:=by
              rw [mul_pow,← rpow_natCast ((L:ℝ) ^ (1/4:ℝ)),
                ← rpow_mul (Nat.cast_nonneg _)]
              norm_num
    have zi :∀n∈Nc,‖D.α n‖*qE S ρ θ D s n≤
        D.weight n*qy n/DN n*qS L*qe S ρ s +
          20*bL L*tL L*(‖D.α n‖*qe S ρ (ws S ρ s n)):=by
      intro n hn
      have h1:=hpr.coincVal_le hT ih hD (hA' (pF hn)) hs
      have e:20*bL L*D.weight n*qe S ρ (ws S ρ s n) =
          20*bL L*tL L*qe S ρ (ws S ρ s n):=by rw [hw n hn]
      rw [e] at h1
      have hα:=hD.na1 (hA' (pF hn))
      have hX:0≤ D.weight n/DN n*qS L*qe S ρ s:=
        a8 (a8 (div_nonneg (D.wn1 n) (qz n).le) hA) hR
      have u8:D.weight n/DN n*qS L*qe S ρ s≤
          D.weight n*qy n/DN n*qS L*qe S ρ s:=
        a2 (a2 (hτD n (pF hn)) hA) hR
      calc ‖D.α n‖*qE S ρ θ D s n
          ≤‖D.α n‖*(D.weight n/DN n*qS L*qe S ρ s +
              20*bL L*tL L*qe S ρ (ws S ρ s n)):=
            a1 h1 (a6 _)
        _ =‖D.α n‖*(D.weight n/DN n*qS L*qe S ρ s) +
              20*bL L*tL L*(‖D.α n‖*qe S ρ (ws S ρ s n)):=by ring
        _ ≤1*(D.weight n/DN n*qS L*qe S ρ s) +
              20*bL L*tL L*(‖D.α n‖*qe S ρ (ws S ρ s n)):=
            c5 (a2 hα hX) le_rfl
        _ ≤ D.weight n*qy n/DN n*qS L*qe S ρ s +
              20*bL L*tL L*(‖D.α n‖*qe S ρ (ws S ρ s n)):=by
            rw [one_mul]; exact c5 u8 le_rfl
    calc ∑ n∈Nc,‖D.α n‖*qE S ρ θ D s n
        ≤∑ n∈Nc,(D.weight n*qy n/DN n*qS L*qe S ρ s +
            20*bL L*tL L*(‖D.α n‖*qe S ρ (ws S ρ s n))):=a0 zi
      _ =(∑ n∈Nc,D.weight n*qy n/DN n)*qS L*qe S ρ s +
            20*bL L*tL L*∑ n∈Nc,‖D.α n‖*qe S ρ (ws S ρ s n):=by
          rw [sum_add_distrib,← mul_sum,sum_mul,sum_mul]
      _ ≤(∑ n∈A',D.weight n*qy n/DN n)*qS L*qe S ρ s +
            20*bL L*tL L*((L:ℝ) ^ (1/4:ℝ)*qe S ρ s):=by
          refine c5 (a2 (a2
            (a3 pF λn _ _=>hτD0 n) hA) hR)
            (a1 d6
              (a8 (a8 (by norm_num) hb) (w3 _)))
      _ =(∑ n∈A',D.weight n*qy n/DN n)*qS L*qe S ρ s +
            20*bL L*sL L*qe S ρ s:=by rw [tC]; ring
theorem PRPart1.sum_longVal_pow_four_le (hpr:PRPart1 S P ρ θ) (hT:T⊆V 𝕜 S)
    (hD:D.Valid S T) (A':Finset ℕ) (hA':A'⊆D.A) {s:Finset (ℕ×ℕ)}
    (hs:qd S ρ s) :
    ∑ n∈A',yp S ρ θ D s n ^ 4≤ρ.root*(3*bL ρ.root*qe S ρ s) ^ 4:=by
  classical
  set NL:=A'.filter λn=>
    (k7 S ρ s n).Nonempty ∧ ρ.label S (uD S ρ s n)≤ D.r n with hNL
  have h1:∑ n∈A',yp S ρ θ D s n ^ 4 =
      ∑ n∈NL,(D.weight n*‖q1 S ρ θ (D.Q n) (z4 s (uD S ρ s n))‖) ^ 4:=by
    rw [hNL,sum_filter]
    refine a9 rfl λn _=>?_
    unfold yp
    split_ifs <;> simp
  have mH :∀n∈NL,uD S ρ s n∈range ρ.root:=λn hn=>by
    obtain ⟨-,hne,-⟩:=mem_filter.1 hn
    obtain ⟨p,hp,hpk⟩:=exists_mem_eq_sup _ hne Prod.fst
    rw [mem_range];unfold uD;rw [hpk]
    exact (hs p (c1 _ _ hp)).1
  rw [h1,← sum_fiberwise_of_maps_to mH]
  have hb:=qf ρ.root
  calc ∑ k∈range ρ.root,∑ n∈NL.filter (λn=>uD S ρ s n=k),
        (D.weight n*‖q1 S ρ θ (D.Q n) (z4 s (uD S ρ s n))‖) ^ 4
      = ∑ k∈range ρ.root,∑ n∈NL.filter (λn=>uD S ρ s n=k),
          (D.weight n*‖q1 S ρ θ (D.Q n) (z4 s k)‖) ^ 4:=by
        refine a9 rfl λk _=>a9 rfl λn hn=>?_
        rw [(mem_filter.1 hn).2]
    _ ≤∑ k∈range ρ.root,(3*bL ρ.root*qe S ρ (z4 s k)) ^ 4:=by
        refine a0 λk hk=>hpr.sum_long_pow_four_le hT hD
          (mem_range.1 hk) (hs.mono (yT s k)) (λp hp=>kr hp) _
          ((c1 _ _).trans ((c1 _ _).trans hA')) ?_
        intro n hn
        obtain ⟨hnNL,hnk⟩:=mem_filter.1 hn
        obtain ⟨-,hne,hr⟩:=mem_filter.1 hnNL
        obtain ⟨p,hp,hpk⟩:=exists_mem_eq_sup _ hne Prod.fst
        have hk':p.1=k:=by
          rw [← hnk];unfold uD
          exact hpk.symm
        refine ⟨?_,hnk ▸ hr⟩
        have:=(mem_filter.1 hp).2
        rwa [hk'] at this
    _ ≤∑ k∈range ρ.root,(3*bL ρ.root*qe S ρ s) ^ 4:=
        a0 λk _=>pow_le_pow_left₀
          (a8 (a8 (by norm_num) hb) (qa _))
          (a1 (yS (yT s k))
            (a8 (by norm_num) hb)) 4
    _ =ρ.root*(3*bL ρ.root*qe S ρ s) ^ 4:=by
        rw [sum_const,card_range,nsmul_eq_mul]
theorem PRPart1.sum_longVal_le (hpr:PRPart1 S P ρ θ) (hT:T⊆V 𝕜 S) (hD:D.Valid S T)
    (A':Finset ℕ) (hA':A'⊆D.A) {s:Finset (ℕ×ℕ)} (hs:qd S ρ s) :
    ∑ n∈A',‖D.α n‖*yp S ρ θ D s n≤
      3*bL ρ.root*(ρ.root:ℝ) ^ (1/4:ℝ)*qe S ρ s:=by
  have hb:=qf ρ.root
  have hR:=qa (S:=S) (ρ:=ρ) s
  refine qH A' (λn _=>a6 _) ?_
    (λn _=>m1 _ _ _ _ _) (by positivity) ?_
  · exact c8 (a3 hA' λ_ _ _=>by positivity)
      hD.α_norm
  · refine (hpr.sum_longVal_pow_four_le hT hD A' hA' hs).trans (le_of_eq ?_)
    have h4:((ρ.root:ℝ) ^ (1/4:ℝ)) ^ 4=ρ.root:=by
      rw [← rpow_natCast,← rpow_mul (Nat.cast_nonneg _)];norm_num
    calc (ρ.root:ℝ)*(3*bL ρ.root*qe S ρ s) ^ 4
        = ((ρ.root:ℝ) ^ (1/4:ℝ)) ^ 4*(3*bL ρ.root*qe S ρ s) ^ 4:=by rw [h4]
      _ =(3*bL ρ.root*(ρ.root:ℝ) ^ (1/4:ℝ)*qe S ρ s) ^ 4:=by ring
theorem PRPart1.sum_hi_le (hpr:PRPart1 S P ρ θ) (hT:T⊆V 𝕜 S)
    (ih :∀b∈T,y5 S ρ θ b) (hD:D.Valid S T) (A':Finset ℕ) (hA':A'⊆D.A)
    (hgt :∀n∈A',ρ.root < n) {s:Finset (ℕ×ℕ)} (hs:qd S ρ s) :
    ∑ n∈A',‖D.α n‖*(D.weight n*‖q1 S ρ θ (D.Q n) s‖)≤
      qS ρ.root*qe S ρ s/2:=by
  set L:=ρ.root with hLdef
  have hL:=hpr.isLabel_root
  have tc:=hL.thousand_le
  have hL0:(0:ℝ) < L:=c7 (by norm_num) tc
  have hL1:(1:ℝ)≤ L:=c8 (by norm_num) tc
  have hR:=qa (S:=S) (ρ:=ρ) s
  have hA:=qA L
  have hB:=yF L
  have hb:=qf L
  have hτD0 :∀n,0≤ D.weight n*qy n/DN n:=λn=>by
    have:=qz n
    have:=D.wn1 n
    positivity
  set W:=∑ n∈A',D.weight n*qy n/DN n with hW
  have hW0:0≤ W:=c0 λn _=>hτD0 n
  have hWL:W≤(L:ℝ) ^ (-(20:ℝ)):=jt hD hL A' hA' hgt
  have hC0:0≤ qS L+zZ L+2*bL L:=by positivity
  have tV :∀n∈A',‖D.α n‖*(D.weight n*‖q1 S ρ θ (D.Q n) s‖)≤
      D.weight n*qy n/DN n*(qS L+zZ L+2*bL L)*qe S ρ s +
        y0 S ρ D s n+‖D.α n‖*qE S ρ θ D s n +
          ‖D.α n‖*yp S ρ θ D s n:=by
    intro n hn
    have h:=hpr.hi_le hT ih hD (hA' hn) (hgt n hn) hs
    have hα:=hD.na1 (hA' hn)
    have hT1:0≤ D.weight n*qy n/DN n*(qS L+zZ L+2*bL L)*qe S ρ s:=
      a8 (a8 (hτD0 n) hC0) hR
    have hE:=jP (S:=S) ρ D s n
    calc ‖D.α n‖*(D.weight n*‖q1 S ρ θ (D.Q n) s‖)
        ≤‖D.α n‖*(D.weight n*qy n/DN n*(qS L+zZ L+2*bL L)*qe S ρ s +
            y0 S ρ D s n+qE S ρ θ D s n+yp S ρ θ D s n):=
          a1 h (a6 _)
      _ =‖D.α n‖*(D.weight n*qy n/DN n*(qS L+zZ L+2*bL L)*qe S ρ s +
            y0 S ρ D s n)+‖D.α n‖*qE S ρ θ D s n +
              ‖D.α n‖*yp S ρ θ D s n:=by ring
      _ ≤1*(D.weight n*qy n/DN n*(qS L+zZ L+2*bL L)*qe S ρ s +
            y0 S ρ D s n)+‖D.α n‖*qE S ρ θ D s n +
              ‖D.α n‖*yp S ρ θ D s n:=
          c5 (c5 (a2 hα (add_nonneg hT1 hE)) le_rfl)
            le_rfl
      _ =_:=by ring
  have u8:∑ n∈A',D.weight n*qy n/DN n*(qS L+zZ L+2*bL L) *
      qe S ρ s=W*(qS L+zZ L+2*bL L)*qe S ρ s:=by
    rw [hW,sum_mul,sum_mul]
  have wP:∑ n∈A',‖D.α n‖*(D.weight n*‖q1 S ρ θ (D.Q n) s‖)≤
      W*(qS L+zZ L+2*bL L)*qe S ρ s+∑ n∈A',y0 S ρ D s n +
        ∑ n∈A',‖D.α n‖*qE S ρ θ D s n+∑ n∈A',‖D.α n‖*yp S ρ θ D s n:=by
    refine (a0 tV).trans (le_of_eq ?_)
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,u8]
  have hE:=hpr.sum_earlierVal_le hD A' hA' s
  have hCo:=hpr.sum_coincVal_le hT ih hD A' hA' hs
  have hG:=hpr.sum_longVal_le hT hD A' hA' hs
  have h20:(L:ℝ) ^ (-(20:ℝ))≤1/1000:=hL.rpow_neg_le (by norm_num)
  have h19:(L:ℝ)*(L:ℝ) ^ (-(20:ℝ))≤1/1000:=by
    rw [show (L:ℝ)*(L:ℝ) ^ (-(20:ℝ))=(L:ℝ) ^ (-(19:ℝ)) by
      rw [show (-(19:ℝ))=1+(-(20:ℝ)) by norm_num,rpow_add hL0,rpow_one]]
    exact hL.rpow_neg_le (by norm_num)
  have h22:(L:ℝ) ^ (-(22:ℝ))≤1:=(hL.rpow_neg_le (by norm_num)).trans (by norm_num)
  have hA2:=w0 hL
  have hBL:zZ L≤ L*qS L:=
    a2 (kp hL) hA
  have bU:qS L+zZ L+2*bL L≤(1+L+1/50)*qS L:=by nlinarith
  have hWC:W*(qS L+zZ L+2*bL L)≤3/1000*qS L:=by
    calc W*(qS L+zZ L+2*bL L)≤(L:ℝ) ^ (-(20:ℝ))*((1+L+1/50)*qS L):=
          c3 hWL bU hC0 (a7 hL0.le _)
      _ =((L:ℝ) ^ (-(20:ℝ))+L*(L:ℝ) ^ (-(20:ℝ)) +
            (L:ℝ) ^ (-(20:ℝ))/50)*qS L:=by ring
      _ ≤(1/1000+1/1000+1/50000)*qS L:=
          a2 (by linarith) hA
      _ ≤3/1000*qS L:=a2 (by norm_num) hA
  have hWA:W*qS L≤1/1000*qS L:=a2 (hWL.trans h20) hA
  have hsL:(L:ℝ) ^ (1/4:ℝ)≤ sL L:=a4 hL1 (by norm_num)
  have bH:qS L=100*bL L*sL L:=rfl
  have d0:3*bL L*(L:ℝ) ^ (1/4:ℝ)≤3/100*qS L:=by
    rw [bH]
    have:=a1 hsL (a8 (by norm_num:(0:ℝ)≤3) hb)
    linarith
  have h2b:2*bL L*(L:ℝ) ^ (-(22:ℝ))≤1/50*qS L:=by
    have:=a1 h22 (a8 (by norm_num:(0:ℝ)≤2) hb)
    linarith
  have bS:20*bL L*sL L=1/5*qS L:=by rw [bH]; ring
  have e1:=a2 hWC hR
  have e2:=a2 hWA hR
  have e3:=a2 d0 hR
  have e4:=a2 h2b hR
  have e5:20*bL L*sL L*qe S ρ s=1/5*qS L*qe S ρ s:=by rw [bS]
  refine wP.trans ?_
  nlinarith
theorem PRPart1.sum_lo_le (hpr:PRPart1 S P ρ θ) (hT:T⊆V 𝕜 S)
    (ih :∀b∈T,y5 S ρ θ b) (hD:D.Valid S T) {s:Finset (ℕ×ℕ)}
    (hs:qd S ρ s) :
    ∑ n∈D.A.filter (· < ρ.root),‖D.α n‖*(D.weight n*‖q1 S ρ θ (D.Q n) s‖)≤
      2/10 ^ 9*zZ ρ.root*qe S ρ s +
        2*DN ρ.root ^ (1/50:ℝ)*qS ρ.root*qe S ρ s:=by
  set L:=ρ.root
  have hR:=qa (S:=S) (ρ:=ρ) s
  have hA:=qA L
  have hB:=yF L
  have kD:D.A.filter (· < L)⊆D.A:=c1 _ _
  have tV :∀n∈D.A.filter (· < L),‖D.α n‖*(D.weight n*‖q1 S ρ θ (D.Q n) s‖)≤
      D.weight n/DN n*(zZ L*qe S ρ s) +
        D.weight n*√(n:ℝ)*(qS L*qe S ρ s):=by
    intro n hn
    have h:=hpr.small_le hT ih hD (kD hn) hs
    have hα:=hD.na1 (kD hn)
    calc ‖D.α n‖*(D.weight n*‖q1 S ρ θ (D.Q n) s‖)
        ≤1*(D.weight n*‖q1 S ρ θ (D.Q n) s‖):=
          a2 hα (a8 (D.wn1 n) (a6 _))
      _ =D.weight n*‖q1 S ρ θ (D.Q n) s‖:=one_mul _
      _ ≤ _:=h
      _ =_:=by ring
  have hw:=vt hD _ kD
  have hws:=wF hpr.isLabel_root D.A D.weight
    (λn hn=>(hD.ib1 hn).isLabel) (λn hn=>hD.weight_le_sqrt hn)
  calc ∑ n∈D.A.filter (· < L),‖D.α n‖*(D.weight n*‖q1 S ρ θ (D.Q n) s‖)
      ≤∑ n∈D.A.filter (· < L),(D.weight n/DN n*(zZ L*qe S ρ s) +
          D.weight n*√(n:ℝ)*(qS L*qe S ρ s)):=a0 tV
    _ =(∑ n∈D.A.filter (· < L),D.weight n/DN n)*(zZ L*qe S ρ s) +
          (∑ n∈D.A.filter (· < L),D.weight n*√(n:ℝ))*(qS L*qe S ρ s):=by
        rw [sum_add_distrib,sum_mul,sum_mul]
    _ ≤2/10 ^ 9*(zZ L*qe S ρ s) +
          2*DN L ^ (1/50:ℝ)*(qS L*qe S ρ s):=
        c5 (a2 hw (a8 hB hR))
          (a2 hws (a8 hA hR))
    _ =_:=by ring
theorem PRPart1.sum_lo_le_single (hpr:PRPart1 S P ρ θ) (hT:T⊆V 𝕜 S)
    (ih :∀b∈T,y5 S ρ θ b) (hD:D.Valid S T) {k₀:ℕ} (hk₀:k₀ < ρ.root)
    {s:Finset (ℕ×ℕ)} (hs:qd S ρ s) (hsk :∀p∈s,p.1=k₀) :
    ∑ n∈D.A.filter (· < ρ.root),‖D.α n‖*(D.weight n*‖q1 S ρ θ (D.Q n) s‖)≤
      2/10 ^ 9*qS ρ.root*qe S ρ s +
        2*bL ρ.root*(ρ.root:ℝ) ^ (-(23:ℝ))*qe S ρ s:=by
  set L:=ρ.root
  set m:=ρ.label S k₀ with hm
  have hR:=qa (S:=S) (ρ:=ρ) s
  have hA:=qA L
  have hb:=qf L
  have hd0:0≤ dN m:=a7 (qz m).le _
  have kD:D.A.filter (· < L)⊆D.A:=c1 _ _
  have tV :∀n∈D.A.filter (· < L),‖D.α n‖*(D.weight n*‖q1 S ρ θ (D.Q n) s‖)≤
      D.weight n/DN n*(qS L*qe S ρ s) +
        D.weight n*√(n:ℝ)*(bL L*dN m*qe S ρ s):=by
    intro n hn
    have h:=hpr.earlier_le hT ih hD (kD hn) hk₀ hs hsk
    have hα:=hD.na1 (kD hn)
    calc ‖D.α n‖*(D.weight n*‖q1 S ρ θ (D.Q n) s‖)
        ≤1*(D.weight n*‖q1 S ρ θ (D.Q n) s‖):=
          a2 hα (a8 (D.wn1 n) (a6 _))
      _ =D.weight n*‖q1 S ρ θ (D.Q n) s‖:=one_mul _
      _ ≤ _:=h
      _ =_:=by ring
  have hw:=vt hD _ kD
  have hws:∑ n∈D.A.filter (· < L),D.weight n*√(n:ℝ)≤2*DN m ^ (1/50:ℝ):=by
    refine c8 (a3 ?_ λn _ _=>
      a8 (D.wn1 n) (sqrt_nonneg _)) (wF (hpr.isLabel k₀)
        D.A D.weight (λn hn=>(hD.ib1 hn).isLabel)
        (λn hn=>hD.weight_le_sqrt hn))
    intro n hn
    obtain ⟨hnA,hnL⟩:=mem_filter.1 hn
    exact mem_filter.2 ⟨hnA,hnL.trans (hpr.root_lt_label k₀)⟩
  have hdm:=vs hpr.isLabel_root (hpr.isLabel k₀) (hpr.root_lt_label k₀)
  calc ∑ n∈D.A.filter (· < L),‖D.α n‖*(D.weight n*‖q1 S ρ θ (D.Q n) s‖)
      ≤∑ n∈D.A.filter (· < L),(D.weight n/DN n*(qS L*qe S ρ s) +
          D.weight n*√(n:ℝ)*(bL L*dN m*qe S ρ s)):=a0 tV
    _ =(∑ n∈D.A.filter (· < L),D.weight n/DN n)*(qS L*qe S ρ s) +
          (∑ n∈D.A.filter (· < L),D.weight n*√(n:ℝ))*(bL L*dN m*qe S ρ s):=by
        rw [sum_add_distrib,sum_mul,sum_mul]
    _ ≤2/10 ^ 9*(qS L*qe S ρ s) +
          (2*DN m ^ (1/50:ℝ))*(bL L*dN m*qe S ρ s):=
        c5 (a2 hw (a8 hA hR))
          (a2 hws (a8 (a8 hb hd0) hR))
    _ =2/10 ^ 9*qS L*qe S ρ s +
          2*bL L*(dN m*DN m ^ (1/50:ℝ))*qe S ρ s:=by ring
    _ ≤2/10 ^ 9*qS L*qe S ρ s+2*bL L*(L:ℝ) ^ (-(23:ℝ))*qe S ρ s:=
        c5 le_rfl (a2
          (a1 hdm (a8 (by norm_num) hb)) hR)
end Sums
section Induction
variable {P:ℕ → ℕ} {ρ:RCPart1 𝕜} {θ:ℕ → ℕ → 𝕜}
theorem PRPart1.indBound_record (hpr:PRPart1 S P ρ θ) {T:Set (qN 𝕜)} (hT:T⊆V 𝕜 S)
    (ih :∀b∈T,y5 S ρ θ b) {a:qN 𝕜} (ha:a∈qW S T) :
    y5 S ρ θ a:=by
  classical
  obtain ⟨D,hD,hf,hadm⟩:=ha
  intro s hs
  set L:=ρ.root with hLdef
  have hL:=hpr.isLabel_root
  have hR:=qa (S:=S) (ρ:=ρ) s
  have hA:=qA L
  have hb:=qf L
  have hA2:=w0 hL
  have hAR:0≤ qS L*qe S ρ s:=a8 hA hR
  have wP:‖q1 S ρ θ a.f s‖≤
      ∑ n∈D.A,‖D.α n‖*(D.weight n*‖q1 S ρ θ (D.Q n) s‖):=by
    rw [hf,uZ]
    refine (c4 _ _).trans (le_of_eq (a9 rfl λn _=>?_))
    rw [norm_mul,norm_mul,norm_ofReal,abs_of_nonneg (D.wn1 n),mul_assoc]
  rw [← sum_filter_add_sum_filter_not D.A (· < L)] at wP
  have hne :∀n∈D.A,n≠L:=λn hn h=>
    wQ (hD.ib1 hn) (h ▸ hpr.valid.isRoot)
  have hgt :∀n∈D.A.filter (λn=>¬ n < L),L < n:=λn hn=>by
    obtain ⟨hnA,hnL⟩:=mem_filter.1 hn
    exact lt_of_le_of_ne (not_lt.1 hnL) (hne n hnA).symm
  have hhi:=hpr.sum_hi_le hT ih hD _ (c1 _ _) hgt hs
  refine ⟨?_,λhcase=>?_⟩
  ·
    have hlo:=hpr.sum_lo_le hT ih hD hs
    set y:=DN L ^ (1/50:ℝ) with hy
    have di:(100:ℝ)≤ y:=by
      have h1:(10:ℝ) ^ 100≤ DN L:=hL.DN_ge
      calc (100:ℝ)=((10:ℝ) ^ 100) ^ (1/50:ℝ):=by
            rw [← rpow_natCast,← rpow_mul (by norm_num)]; norm_num
        _ ≤ y:=c2 (by positivity) h1 (by norm_num)
    have hB:zZ L=y ^ 2*qS L:=by
      unfold zZ;rw [hy,← rpow_natCast,← rpow_mul (qz L).le];norm_num
    rw [hB] at hlo ⊢
    have bo:2/10 ^ 9*y ^ 2+2*y+1/2≤ y ^ 2:=by nlinarith
    have h:=a2 bo hAR
    nlinarith
  · rcases hcase with hτ | wj
    ·
      have tO:D.A.filter (· < L)=∅:=by
        refine filter_eq_empty_iff.2 λn hn hnL=>?_
        have h1:=hadm.lo_le_tauN n hn
        have h2:=wz hnL.le
        omega
      rw [tO,sum_empty,zero_add] at wP;nlinarith
    · rcases s.eq_empty_or_nonempty with he | ⟨p₀,hp₀⟩
      · rw [he,zm,norm_zero]
        exact a8 hA (qa _)
      have hsk :∀p∈s,p.1=p₀.1:=λp hp=>wj p hp p₀ hp₀
      have hlo:=hpr.sum_lo_le_single hT ih hD (hs p₀ hp₀).1 hs hsk
      have h23:(L:ℝ) ^ (-(23:ℝ))≤1:=(hL.rpow_neg_le (by norm_num)).trans (by norm_num)
      have h2b:2*bL L*(L:ℝ) ^ (-(23:ℝ))*qe S ρ s≤1/50*qS L*qe S ρ s:=by
        have:=a1 h23 (a8 (by norm_num:(0:ℝ)≤2) hb)
        have h':2*bL L*(L:ℝ) ^ (-(23:ℝ))≤1/50*qS L:=by linarith
        exact a2 h' hR
      nlinarith
theorem PRPart1.indBound (hpr:PRPart1 S P ρ θ) {a:qN 𝕜} (ha:a∈V 𝕜 S) :
  y5 S ρ θ a:=
 zQ (P:=y5 S ρ θ) (λ_ ha=>hpr.indBound_initial ha)
  (λ_ hT ih _ ha=>hpr.indBound_record hT ih ha)
  (λ_ hT ih _ ha=>hpr.indBound_group hT ih ha) a ha
end Induction
end NAPart1.CN
end
section
open Filter
namespace NAPart1.CN
variable {𝕜:Type*} [RCLike 𝕜] (S:Setup)
theorem mw (x:ℕ→SP 𝕜 S) (hx :∀i,‖x i‖≤1) :
  ∃φ:ℕ→ℕ,g7 φ ∧∃P:ℕ→ℕ,∀m,qm S.t₀ m→
   qy m+S.t₀+m ^ 10 < P m ∧
   ∀i₀:ℕ,∃ψ:Fin m→ℕ,g7 ψ ∧ (∀i,i₀≤ψ i) ∧
    qG S m (P m) (λi=>x (φ (ψ i))):=
 wq S x hx
def yI (ρ:RCPart1 𝕜) (H:ℕ→Finset ℕ) (θ:ℕ→ℕ→𝕜):ℕ→₀ 𝕜:=
 ∑ k∈range ρ.root,(((bL ρ.root*(ρ.label S k:ℝ) ^ (-(1/2:ℝ)):ℝ)):𝕜)•
  ∑ j∈H k,θ k j•(ρ.entry k j).x
def yk (ρ:RCPart1 𝕜) (H:ℕ→Finset ℕ):ℝ:=
 (∑ k∈range ρ.root,((H k).card:ℝ)/ρ.label S k) ^ (1/qb)
theorem k8 (P:ℕ→ℕ) (hP :∀m,qy m+S.t₀+m ^ 10 < P m)
  {ρ:RCPart1 𝕜} (hρ:ρ.Valid S (V 𝕜 S))
  (hx :∀k < ρ.root,∀j < ρ.label S k,‖ι 𝕜 S (ρ.entry k j).x‖≤1)
  (p1 :∀k < ρ.root,qG S (ρ.label S k) (P (ρ.label S k))
   λj=>ι 𝕜 S (ρ.entry k j).x)
  (pS :∀k < ρ.root,∀j < ρ.label S k,P (ρ.label S k) < (ρ.entry k j).I.lo)
  (H:ℕ→Finset ℕ) (hH :∀k,H k⊆range (ρ.label S k)) (θ:ℕ→ℕ→𝕜)
  (hθ :∀k j,θ k j=1 ∨ θ k j=-1) {a:qN 𝕜} (ha:a∈V 𝕜 S) :
  ‖pair a.f (yI S ρ H θ)‖≤
    DN ρ.root ^ (1/25:ℝ)*(100*bL ρ.root*sL ρ.root)*yk S ρ H ∧
   (qy ρ.root < a.I.lo ∨ ((range ρ.root).filter λk=>(H k).Nonempty).card≤1→
    ‖pair a.f (yI S ρ H θ)‖≤100*bL ρ.root*sL ρ.root*yk S ρ H):=by
 classical
 have hpr:PRPart1 S P ρ θ:=
 { valid:=hρ
   cutP:=hP
   norm_x:=hx
   sel:=p1
   cut:=pS
   norm_θ:=λk j=>by rcases hθ k j with h | h <;> simp [h]}
 set s:Finset (ℕ×ℕ):=(range ρ.root).biUnion λk=>(H k).image (Prod.mk k)
  with hsdef
 have uv :∀p,p∈s↔p.1∈range ρ.root ∧ p.2∈H p.1:=by
  intro p
  simp only [hsdef,mem_biUnion,mem_image]
  constructor
  ·rintro ⟨k,hk,j,hj,rfl⟩
   exact ⟨hk,hj⟩
  ·rintro ⟨hk,hj⟩
   exact ⟨p.1,hk,p.2,hj,rfl⟩
 have hs:qd S ρ s:=λp hp=>by
  obtain ⟨hk,hj⟩:=(uv p).1 hp
  exact ⟨mem_range.1 hk,mem_range.1 (hH p.1 hj)⟩
 have tm:pair a.f (yI S ρ H θ)=q1 S ρ θ a.f s:=by
  unfold q1 yI;rw [sum_finset_product s (range ρ.root) H uv,qv]
  refine a9 rfl λk _=>?_
  rw [qt,qv,mul_sum]
  refine a9 rfl λj _=>?_
  rw [qt,kl,mul_assoc]
 have pA:yk S ρ H=qe S ρ s:=by
  unfold yk qe uV;rw [sum_finset_product s (range ρ.root) H uv];congr 1
  refine a9 rfl λk _=>?_
  symm
  dsimp only;rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]
 have wj:((range ρ.root).filter λk=>(H k).Nonempty).card≤1→
   qu s:=by
  intro h p hp p' hp'
  obtain ⟨hk,hj⟩:=(uv p).1 hp
  obtain ⟨hk',hj'⟩:=(uv p').1 hp'
  exact card_le_one.1 h p.1 (mem_filter.2 ⟨hk,p.2,hj⟩) p'.1
   (mem_filter.2 ⟨hk',p'.2,hj'⟩)
 have hI:=hpr.indBound ha s hs
 rw [tm,pA]
 exact ⟨hI.1,λhcase=>hI.2 (hcase.imp id wj)⟩
theorem wG {ρ:RCPart1 𝕜} (hρ:ρ.Valid S (V 𝕜 S))
    (H:ℕ→Finset ℕ) (hH :∀k,H k⊆range (ρ.label S k)) :
    DN ρ.root ^ (1/25:ℝ)*(100*bL ρ.root*sL ρ.root)*yk S ρ H≤1:=by
  set L:=ρ.root
  have hL:IsLabel S.t₀ L:=hρ.isRoot.isLabel
  set x:ℝ:=(L:ℝ) with hxdef
  have hx1:(1:ℝ)≤ x:=by
    rw [hxdef]; exact_mod_cast (c8 (by norm_num) hL.two_le:1≤ L)
  have hx0:(0:ℝ) < x:=c7 one_pos hx1
  have hDL:DN L≤ x ^ (1/100:ℝ):=
    a4 hx1 hL.epsN_lt.le
  have bb:(10:ℝ) ^ (100:ℝ)≤ x:=by
    have h1:(10:ℝ) ^ (100:ℝ)≤ DN L:=by
      rw [show (100:ℝ)=((100:ℕ):ℝ) by norm_num,rpow_natCast]; exact hL.DN_ge
    have h2:x ^ (1/100:ℝ)≤ x:=
      (a4 hx1 (by norm_num:(1/100:ℝ)≤1)).trans_eq
        (rpow_one x)
    exact h1.trans (hDL.trans h2)
  have h1:DN L ^ (1/25:ℝ)≤ x ^ (1/2500:ℝ):=
    (c2 (qz L).le hDL (by norm_num)).trans_eq
      (by rw [← rpow_mul hx0.le]; norm_num)
  have h2:bL L≤ x ^ (-(1/2):ℝ)*x ^ (1/800:ℝ):=
    a1 ((c2 (qz L).le hDL (by norm_num)).trans_eq
      (by rw [← rpow_mul hx0.le]; norm_num)) (a7 hx0.le _)
  have h3:sL L=x ^ (3/8:ℝ):=rfl
  have pf:0≤∑ k∈range L,((H k).card:ℝ)/ρ.label S k:=
    c0 λ_ _=>by positivity
  have h4:yk S ρ H≤ x ^ (1/32:ℝ):=by
    have hle:∑ k∈range L,((H k).card:ℝ)/ρ.label S k≤ x:=by
      calc ∑ k∈range L,((H k).card:ℝ)/ρ.label S k
          ≤∑ k∈range L,(1:ℝ):=a0 λk _=>
            div_le_one_of_le₀ (by
              have:=card_le_card (hH k)
              rw [card_range] at this;exact_mod_cast this) (Nat.cast_nonneg _)
        _ =x:=by rw [sum_const,card_range,nsmul_eq_mul,mul_one]
    exact c2 pf hle (by norm_num [qb])
  have hR0:0≤ yk S ρ H:=a7 pf _
  have hB0:0≤100*bL L*sL L:=a8 (a8 (by norm_num) (qf L))
    (qF L)
  calc DN L ^ (1/25:ℝ)*(100*bL L*sL L)*yk S ρ H
      ≤ x ^ (1/2500:ℝ)*(100*(x ^ (-(1/2):ℝ)*x ^ (1/800:ℝ))*x ^ (3/8:ℝ)) *
          x ^ (1/32:ℝ):=by
        refine c3 (c3 h1 ?_ hB0 (a7 hx0.le _)) h4 hR0
          (by positivity)
        rw [h3]
        exact a2 (a1 h2 (by norm_num))
          (a7 hx0.le _)
    _ =100*x ^ (-(921/10000):ℝ):=by
        have e :∀a b:ℝ,x ^ (a+b)=x ^ a*x ^ b:=λa b=>rpow_add hx0 a b
        rw [show (-(921/10000):ℝ)=1/2500+-(1/2)+1/800+3/8+1/32 by
          norm_num,e,e,e,e]
        ring
    _ ≤1:=by
        have bR:(100:ℝ)≤ x ^ (921/10000:ℝ):=
          calc (100:ℝ)=(10:ℝ) ^ (2:ℝ):=by norm_num
            _ ≤(10:ℝ) ^ ((100:ℝ)*(921/10000)):=
                a4 (by norm_num) (by norm_num)
            _ =((10:ℝ) ^ (100:ℝ)) ^ (921/10000:ℝ):=rpow_mul (by norm_num) _ _
            _ ≤ x ^ (921/10000:ℝ):=
                c2 (by positivity) bb (by norm_num)
        rw [rpow_neg hx0.le]
        have jG:0 < x ^ (921/10000:ℝ):=rpow_pos_of_pos hx0 _
        rw [← div_eq_mul_inv,div_le_one jG]
        exact bR
theorem ks (P:ℕ→ℕ) (hP :∀m,qy m+S.t₀+m ^ 10 < P m)
  {ρ:RCPart1 𝕜} (hρ:ρ.Valid S (V 𝕜 S))
  (hx :∀k < ρ.root,∀j < ρ.label S k,‖ι 𝕜 S (ρ.entry k j).x‖≤1)
  (p1 :∀k < ρ.root,qG S (ρ.label S k) (P (ρ.label S k))
   λj=>ι 𝕜 S (ρ.entry k j).x)
  (pS :∀k < ρ.root,∀j < ρ.label S k,P (ρ.label S k) < (ρ.entry k j).I.lo)
  (H:ℕ→Finset ℕ) (hH :∀k,H k⊆range (ρ.label S k)) (θ:ℕ→ℕ→𝕜)
  (hθ :∀k j,θ k j=1 ∨ θ k j=-1) :
  ‖ι 𝕜 S (yI S ρ H θ)‖≤1:=
 norm_ι_le g2 λ_ ha=>
  (k8 S P hP hρ hx p1 pS H hH θ hθ ha).1.trans
   (wG S hρ H hH)
end NAPart1.CN
end
section
open Filter Topology
namespace NAPart1.CN
namespace EscapePart1
theorem yy {ι:Type*} (T:Finset ι) (Q:ι→(ℕ→ℕ)→Prop)
  (her :∀t∈T,∀φ ψ:ℕ→ℕ,g7 ψ→Q t φ→Q t (φ ∘ ψ))
  (ext :∀t∈T,∀φ:ℕ→ℕ,∃ψ:ℕ→ℕ,g7 ψ ∧ Q t (φ ∘ ψ)) (φ:ℕ→ℕ) :
  ∃ψ:ℕ→ℕ,g7 ψ ∧∀t∈T,Q t (φ ∘ ψ):=by
 classical
 induction T using Finset.induction_on generalizing φ with
 | empty=>exact ⟨id,strictMono_id,by simp⟩
 | insert t T _ ih=>
  obtain ⟨ψ₁,hψ₁,h₁⟩:=ih (λt' ht'=>her t' (mem_insert_of_mem ht'))
   (λt' ht'=>ext t' (mem_insert_of_mem ht')) φ
  obtain ⟨ψ₂,hψ₂,h₂⟩:=ext t (mem_insert_self t T) (φ ∘ ψ₁)
  refine ⟨ψ₁ ∘ ψ₂,hψ₁.comp hψ₂,λt' ht'=>?_⟩
  rcases mem_insert.1 ht' with rfl | ht'
  ·exact h₂
  ·exact her t' (mem_insert_of_mem ht') _ ψ₂ hψ₂ (h₁ t' ht')
theorem ya (x:ℕ→ℕ) :
  ∃ψ:ℕ→ℕ,g7 ψ ∧ ((∃B,∀i,x (ψ i)≤ B) ∨ Tendsto (x ∘ ψ) atTop atTop):=by
 by_cases h :∃B,∃ᶠ i in atTop,x i≤ B
 ·obtain ⟨B,hB⟩:=h
  obtain ⟨ψ,hψ,hψB⟩:=extraction_of_frequently_atTop hB
  exact ⟨ψ,hψ,Or.inl ⟨B,hψB⟩⟩
 ·push Not at h
  refine ⟨id,strictMono_id,Or.inr (tendsto_atTop.2 λB=>?_)⟩
  exact (h B).mono λi hi=>hi.le
theorem j9 {x:ℕ→ℕ} {B:ℕ} (hx :∀i,x i≤ B) :
  ∃ψ:ℕ→ℕ,g7 ψ ∧∃c,∀i,x (ψ i)=c:=by
 have :∃c,∃ᶠ i in atTop,x i=c:=by
  by_contra h
  push Not at h
  have h' :∀ᶠ i in atTop,∀c∈range (B+1),x i≠c:=
   (eventually_all_finset _).2 λc _=>h c
  obtain ⟨i,hi⟩:=h'.exists
  exact hi (x i) (mem_range.2 (Nat.lt_succ_of_le (hx i))) rfl
 obtain ⟨c,hc⟩:=this
 obtain ⟨ψ,hψ,hψc⟩:=extraction_of_frequently_atTop hc
 exact ⟨ψ,hψ,c,hψc⟩
theorem exists_subseq_tendsto_pi {ι E:Type*} [Countable ι] [TopologicalSpace E]
  [FirstCountableTopology E] {K:Set E} (hK:IsCompact K) {x:ℕ→ι→E}
  (hx :∀i t,x i t∈K) :
  ∃ψ:ℕ→ℕ,g7 ψ ∧∃lim:ι→E,
   ∀t,Tendsto (λi=>x (ψ i) t) atTop (𝓝 (lim t)):=by
 have hc:IsCompact (Set.univ.pi λ_:ι=>K):=isCompact_univ_pi λ_=>hK
 obtain ⟨lim,-,ψ,hψ,vX⟩:=hc.tendsto_subseq (x:=x) λi=>
  Set.mem_univ_pi.2 λt=>hx i t
 exact ⟨ψ,hψ,lim,λt=>tendsto_pi_nhds.1 vX t⟩
theorem v5 {μ:ℕ→ℕ→ℝ} (h0 :∀i m,0≤μ i m) (h1 :∀i m,μ i m≤1)
  {δ:ℝ} (hδ:0 < δ) :
  ∃ψ:ℕ→ℕ,g7 ψ ∧∃(m₀:ℕ) (σ:ℕ→ℕ),Tendsto σ atTop atTop ∧ (∀i,m₀≤σ i) ∧
   ∀i,μ (ψ i) (σ i)-μ (ψ i) m₀≤δ:=by
 obtain ⟨ψ₁,hψ₁,lim,vX⟩:=exists_subseq_tendsto_pi (ι:=ℕ) (isCompact_Icc (a:=(0:ℝ))
  (b:=1)) (x:=μ) λi m=>⟨h0 i m,h1 i m⟩
 have bj :∀m,lim m≤1:=λm=>le_of_tendsto' (vX m) λi=>h1 _ m
 have bZ:BddAbove (Set.range lim):=⟨1,by rintro _ ⟨m,rfl⟩; exact bj m⟩
 obtain ⟨m₀,hm₀⟩ :∃m₀,(⨆ m,lim m)-δ/2 < lim m₀:=
  exists_lt_of_lt_ciSup (by linarith)
 have hev :∀p,∀ᶠ i in atTop,μ (ψ₁ i) (max p m₀)-μ (ψ₁ i) m₀ < δ:=by
  intro p
  have ht:=(vX (max p m₀)).sub (vX m₀)
  have hle:lim (max p m₀)-lim m₀ < δ:=by
   have:=le_ciSup bZ (max p m₀); linarith
  exact ht.eventually (gt_mem_nhds hle)
 obtain ⟨ψ₂,hψ₂,h⟩:=extraction_forall_of_eventually hev
 refine ⟨ψ₁ ∘ ψ₂,hψ₁.comp hψ₂,m₀,λi=>max i m₀,?_,λi=>le_max_right _ _,
  λi=>(h i).le⟩
 exact tendsto_atTop_mono (λi=>le_max_left i m₀) tendsto_id
theorem uF {P:ℕ→(ℕ→ℕ)→Prop}
  (bf :∀m (φ:ℕ→ℕ),∃ψ:ℕ→ℕ,g7 ψ ∧ P m (φ ∘ ψ))
  (bg :∀m (φ χ:ℕ→ℕ),P m φ→Tendsto χ atTop atTop→P m (φ ∘ χ))
  (hev :∀m (φ φ':ℕ→ℕ),P m φ→(∀ᶠ i in atTop,φ' i=φ i)→P m φ') :
  ∃φ:ℕ→ℕ,g7 φ ∧∀m,P m φ:=by
 choose ψ hψ hP using bf
 let Φ:ℕ→ℕ→ℕ:=λm=>Nat.rec (ψ 0 id) (λm Φm=>Φm ∘ ψ (m+1) Φm) m
 have hΦs :∀m,Φ (m+1)=Φ m ∘ ψ (m+1) (Φ m):=λm=>rfl
 have hPΦ :∀m,P m (Φ m):=by
  intro m
  cases m with
  | zero=>exact hP 0 id
  | succ m=>rw [hΦs]; exact hP (m+1) (Φ m)
 have hC :∀m n,m≤ n→∃C:ℕ→ℕ,g7 C ∧ Φ n=Φ m ∘ C:=by
  intro m n hmn
  induction n,hmn using Nat.le_induction with
  | base=>exact ⟨id,strictMono_id,rfl⟩
  | succ n _ ih=>
   obtain ⟨C,hC,hn⟩:=ih
   exact ⟨C ∘ ψ (n+1) (Φ n),hC.comp (hψ _ _),by rw [hΦs,hn]; rfl⟩
 have mI :∀m,g7 (Φ m):=by
  intro m
  obtain ⟨C,hC,h⟩:=hC 0 m (Nat.zero_le m)
  rw [h]
  exact (hψ 0 id).comp hC
 refine ⟨λi=>Φ i i,strictMono_nat_of_lt_succ λi=>?_,λm=>?_⟩
 ·show Φ i i < Φ (i+1) (i+1)
  rw [hΦs]
  exact mI i (c7 (Nat.lt_succ_self i) ((hψ (i+1) (Φ i)).id_le (i+1)))
 ·choose C hCmono hCeq using hC m
  let χ:ℕ→ℕ:=λi=> if h:m≤ i then C i h i else i
  have hχ:Tendsto χ atTop atTop:=by
   refine tendsto_atTop_mono (λi=>?_) tendsto_id
   simp only [χ]
   split_ifs with h
   ·exact (hCmono i h).id_le i
   ·exact le_rfl
  refine hev m _ _ (bg m (Φ m) χ (hPΦ m) hχ) ?_
  filter_upwards [eventually_ge_atTop m] with i hi
  simp only [Function.comp_apply,χ,hi,↓reduceDIte];rw [hCeq i hi];rfl
variable {𝕜:Type*} [RCLike 𝕜] (S:Setup)
def EscCombPart1 (E:ℕ→c9 𝕜 (SP 𝕜 S)):Prop:=
 ∃(K:ℕ) (a:Fin K→𝕜) (w:Fin K→ℕ→↥(V 𝕜 S)),(∀k,qX S (w k)) ∧
  ∀i,E i=∑ k,a k•q0 𝕜 S (w k i)
variable {S}
namespace EscCombPart1
theorem zero:EscCombPart1 S (λ_=>(0:c9 𝕜 (SP 𝕜 S))):=
 ⟨0,Fin.elim0,Fin.elim0,λk=>k.elim0,λ_=>by simp⟩
theorem atom {w:ℕ→↥(V 𝕜 S)} (hw:qX S w) :
  EscCombPart1 S (λi=>q0 𝕜 S (w i)):=
 ⟨1,λ_=>1,λ_=>w,λ_=>hw,λi=>by simp⟩
theorem add {E E':ℕ→c9 𝕜 (SP 𝕜 S)} (hE:EscCombPart1 S E) (hE':EscCombPart1 S E') :
  EscCombPart1 S (λi=>E i+E' i):=by
 obtain ⟨K,a,w,hw,hE⟩:=hE
 obtain ⟨K',a',w',hw',hE'⟩:=hE'
 refine ⟨K+K',Fin.append a a',Fin.append w w',λk=>?_,λi=>?_⟩
 ·refine Fin.addCases (λk=>?_) (λk=>?_) k
  ·rw [Fin.append_left]; exact hw k
  ·rw [Fin.append_right]; exact hw' k
 ·show E i+E' i=_
  rw [Fin.sum_univ_add,hE i,hE' i];simp only [Fin.append_left,Fin.append_right]
theorem const_smul {E:ℕ→c9 𝕜 (SP 𝕜 S)} (hE:EscCombPart1 S E) (c:𝕜) :
  EscCombPart1 S (λi=>c•E i):=by
 obtain ⟨K,a,w,hw,hE⟩:=hE
 refine ⟨K,λk=>c*a k,w,hw,λi=>?_⟩
 show c•E i=_
 rw [hE i,smul_sum];simp only [smul_smul]
theorem sum {ι:Type*} (s:Finset ι) {E:ι→ℕ→c9 𝕜 (SP 𝕜 S)}
  (hE :∀t∈s,EscCombPart1 S (E t)):EscCombPart1 S (λi=>∑ t∈s,E t i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using (zero (S:=S))
 | insert t s ht ih=>
  simp only [sum_insert ht]
  exact add (hE t (mem_insert_self t s))
   (ih λt' ht'=>hE t' (mem_insert_of_mem ht'))
theorem comp {E:ℕ→c9 𝕜 (SP 𝕜 S)} (hE:EscCombPart1 S E) {χ:ℕ→ℕ}
  (hχ:Tendsto χ atTop atTop):EscCombPart1 S (E ∘ χ):=by
 obtain ⟨K,a,w,hw,hE⟩:=hE
 exact ⟨K,a,λk=>w k ∘ χ,λk=>(hw k).comp hχ,λi=>hE (χ i)⟩
end EscCombPart1
variable (S)
theorem w7 {a:qN 𝕜} (ha:a∈V 𝕜 S) :
  a∈qC 𝕜 S ∨ a∈qW S (V 𝕜 S) ∨ a∈y7 S (V 𝕜 S):=by
 obtain ⟨s,hs⟩:=uA.1 ha
 induction s with
 | zero=>exact Or.inl hs
 | succ s ih=>
  rcases hs with (hs | hs) | hs
  ·exact ih hs
  ·exact Or.inr (Or.inl (ud (yn s) hs))
  ·exact Or.inr (Or.inr (uz (yn s) hs))
theorem ju (u:ℕ→↥(V 𝕜 S)) :
  ∃ψ:ℕ→ℕ,g7 ψ ∧ ((∀i,(u (ψ i)).1∈qC 𝕜 S) ∨
   (∀i,(u (ψ i)).1∈qW S (V 𝕜 S)) ∨ (∀i,(u (ψ i)).1∈y7 S (V 𝕜 S))):=by
 have h :∃ᶠ i in atTop,(u i).1∈qC 𝕜 S ∨ (u i).1∈qW S (V 𝕜 S) ∨
   (u i).1∈y7 S (V 𝕜 S):=
  Frequently.of_forall λi=>w7 S (u i).2
 rw [frequently_or_distrib,frequently_or_distrib] at h
 rcases h with h | h | h
 ·obtain ⟨ψ,hψ,h⟩:=extraction_of_frequently_atTop h
  exact ⟨ψ,hψ,Or.inl h⟩
 ·obtain ⟨ψ,hψ,h⟩:=extraction_of_frequently_atTop h
  exact ⟨ψ,hψ,Or.inr (Or.inl h)⟩
 ·obtain ⟨ψ,hψ,h⟩:=extraction_of_frequently_atTop h
  exact ⟨ψ,hψ,Or.inr (Or.inr h)⟩
variable {S}
theorem y1 (a:↥(V 𝕜 S)):q0 𝕜 S a=q8 𝕜 S a.1.f:=
 (qZ a.2).symm
theorem vu {f:ℕ→₀ 𝕜} {N:ℕ} (hf :∀j,N≤ j→f j=0) :
  q8 𝕜 S f=∑ j∈range N,f j•qc 𝕜 S j:=by
 rw [q8,Finsupp.linearCombination_apply]
 refine Finsupp.sum_of_support_subset f (λj hj=>?_) _ (λj _=>zero_smul _ _)
 rw [mem_range]
 by_contra h
 exact Finsupp.mem_support_iff.1 hj (hf j (not_lt.1 h))
theorem kt (j:ℕ):qc 𝕜 S j∈yj S:=
 Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨qr 𝕜 S j,qi j⟩,
  rfl⟩)
theorem yC {a:ℕ→↥(V 𝕜 S)} {N:ℕ}
  (ha :∀i j,N≤ j→(a i).1.f j=0) :
  ∃ψ:ℕ→ℕ,g7 ψ ∧∃y∈yj S,
   Tendsto (λi=>q0 𝕜 S (a (ψ i))) atTop (𝓝 y):=by
 obtain ⟨ψ,hψ,b,hb⟩:=exists_subseq_tendsto_pi (ι:=ℕ) (isCompact_closedBall (0:𝕜) 1)
  (x:=λi j=>(a i).1.f j) λi j=>by
   rw [Metric.mem_closedBall,dist_zero_right]
   exact zR S (a i).2 j
 refine ⟨ψ,hψ,∑ j∈range N,b j•qc 𝕜 S j,
  Submodule.sum_mem _ λj _=>Submodule.smul_mem _ _ (kt j),?_⟩
 have e :∀i,q0 𝕜 S (a (ψ i)) =
   ∑ j∈range N,(a (ψ i)).1.f j•qc 𝕜 S j:=λi=>by
  rw [y1,vu (ha (ψ i))]
 simp only [e]
 exact tendsto_finsetSum _ λj _=>(hb j).smul_const _
end EscapePart1
end NAPart1.CN
end
section
open Filter Topology
universe u
namespace NAPart1.CN
namespace EscapePart1
variable {𝕜:Type*} [RCLike 𝕜] (S:Setup)
def qK:ℝ:=2/10 ^ 9
theorem zE:0≤ qK:=by norm_num [qK]
theorem uG:qK≤1:=by norm_num [qK]
theorem vb:q3+qK < 1:=by norm_num [q3,qK]
abbrev ys:=ℕ×ℕ×Fin 2
def Rem:ℕ→c9 𝕜 (SP 𝕜 S)→LIPart1→Prop
 | 0,g,J=>∃a:↥(V 𝕜 S),a.1.J⊆J ∧ g=q0 𝕜 S a
 | k+1,g,J=>∃(L:Finset ℕ) (C:Finset ys) (α:ℕ→𝕜) (γ:ys→𝕜)
   (gl:ℕ→c9 𝕜 (SP 𝕜 S)) (gc:ys→c9 𝕜 (SP 𝕜 S))
   (Jl:ℕ→LIPart1) (Jc:ys→LIPart1),
   (∀l∈L,Rem k (gl l) (Jl l) ∧ Jl l⊆J) ∧
   (∀l∈L,∀l' ∈L,l≠l' →¬ (Jl l).Meets (Jl l')) ∧
   ∑ l∈L,‖α l‖ ^ qg≤1 ∧
   (∀c∈C,Rem k (gc c) (Jc c) ∧ Jc c⊆J) ∧
   ∑ c∈C,‖γ c‖≤ qK ∧
   g=((q3:ℝ):𝕜)•∑ l∈L,α l•gl l+∑ c∈C,γ c•gc c
theorem jQ {I I' J J':LIPart1} (h:I.Meets J) (hI:I⊆I') (hJ:J⊆J') :
  I'.Meets J':=by
 rw [LIPart1.subset_def] at hI hJ
 exact ⟨c8 hI.1 (c8 h.1 hJ.2),c8 hJ.1 (c8 h.2 hI.2)⟩
theorem ku {I J:LIPart1} (h:¬ I.Meets J) (hlo:I.lo < J.lo) :
  I.Precedes J:=by
 simp only [LIPart1.Meets,not_and_or,not_le] at h
 have:=J.lo_le_hi
 unfold LIPart1.Precedes;omega
theorem zJ {κ:Type*} (P:Finset κ) (a:κ→↥(V 𝕜 S))
  (ha :∀p∈P,∀p' ∈P,p≠p' →¬ (a p).1.J.Meets (a p').1.J) (y:SP 𝕜 S) :
  (∑ p∈P,‖q0 𝕜 S (a p) y‖ ^ qb) ^ (1/qb)≤ q3⁻¹*‖y‖:=by
 classical
 rcases isEmpty_or_nonempty κ with hκ | hκ
 ·rw [eq_empty_of_isEmpty P,sum_empty,
   zero_rpow (by norm_num [qb])]
  exact a8 (inv_nonneg.2 q9.le) (a6 _)
 ·let f:κ→ℕ:=λp=>(a p).1.J.lo
  have ml:Set.InjOn f P:=by
   intro p hp p' hp' h
   by_contra hne
   have h':(a p).1.J.lo=(a p').1.J.lo:=h
   exact ha p hp p' hp' hne ⟨by have:=(a p').1.J.lo_le_hi; omega,
    by have:=(a p).1.J.lo_le_hi; omega⟩
  let inv:ℕ→κ:=Function.invFunOn f P
  have tz :∀p∈P,inv (f p)=p:=λp hp=>ml.leftInvOn_invFunOn hp
  have jF :∀n∈P.image f,∀n' ∈P.image f,n < n' →
    (a (inv n)).1.J.Precedes (a (inv n')).1.J:=by
   intro n hn n' hn' hlt
   obtain ⟨p,hp,rfl⟩:=mem_image.1 hn
   obtain ⟨p',hp',rfl⟩:=mem_image.1 hn'
   rw [tz p hp,tz p' hp']
   have hne:p≠p':=λh=>by subst h; exact lt_irrefl _ hlt
   exact ku (ha p hp p' hp' hne) hlt
  have h:=qR S (λn=>a (inv n)) jF y
  rwa [sum_image ml,sum_congr rfl λp hp=>by rw [tz p hp]] at h
theorem kv:qg.HolderConjugate qb:=
 holderConjugate_iff.2 ⟨mK,by norm_num [qg,qb]⟩
theorem zn {κ:Type*} (P:Finset κ) (a:κ→↥(V 𝕜 S))
  (ha :∀p∈P,∀p' ∈P,p≠p' →¬ (a p).1.J.Meets (a p').1.J) (b:κ→ℝ)
  (hb :∀p∈P,0≤ b p) (y:SP 𝕜 S) :
  ∑ p∈P,b p*‖q0 𝕜 S (a p) y‖≤
   (∑ p∈P,b p ^ qg) ^ (1/qg)*(q3⁻¹*‖y‖):=by
 have h:=inner_le_Lp_mul_Lq P b (λp=>‖q0 𝕜 S (a p) y‖) kv
 have e1:∑ p∈P,|b p| ^ qg=∑ p∈P,b p ^ qg:=
  a9 rfl λp hp=>by rw [abs_of_nonneg (hb p hp)]
 have e2:∑ p∈P,|‖q0 𝕜 S (a p) y‖| ^ qb =
   ∑ p∈P,‖q0 𝕜 S (a p) y‖ ^ qb:=
  a9 rfl λp _=>by rw [abs_norm]
 rw [e1,e2] at h
 refine h.trans (a1 (zJ S P a ha y) ?_)
 exact a7 (c0 λp hp=>a7 (hb p hp) _) _
theorem uH {κ:Type*} {P:Finset κ} {b:κ→ℝ} (hb :∀p∈P,0≤ b p)
  (h:∑ p∈P,b p ^ qg≤1):(∑ p∈P,b p ^ qg) ^ (1/qg)≤1:=
 rpow_le_one (c0 λp hp=>a7 (hb p hp) _) h
  (by norm_num [qg])
theorem ja {L:Finset ℕ} {C:Finset ys} {α:ℕ→𝕜} {γ:ys→𝕜}
  {gl:ℕ→c9 𝕜 (SP 𝕜 S)} {gc:ys→c9 𝕜 (SP 𝕜 S)}
  {g:c9 𝕜 (SP 𝕜 S)}
  (hg:g=((q3:ℝ):𝕜)•∑ l∈L,α l•gl l+∑ c∈C,γ c•gc c) (y:SP 𝕜 S) :
  ‖g y‖≤ q3*∑ l∈L,‖α l‖*‖gl l y‖+∑ c∈C,‖γ c‖*‖gc c y‖:=by
 rw [hg];simp only [add_apply,smul_apply,FunLike.coe_sum,Finset.sum_apply,smul_eq_mul]
 refine (c6 _ _).trans (c5 ?_ ?_)
 ·rw [norm_mul,norm_ofReal,abs_of_pos q9]
  refine a1 ((c4 _ _).trans_eq ?_) q9.le
  exact a9 rfl λl _=>norm_mul _ _
 ·exact (c4 _ _).trans_eq (a9 rfl λc _=>norm_mul _ _)
theorem Rem.sum_le (k:ℕ) :∀{κ:Type u} (P:Finset κ) (g:κ→c9 𝕜 (SP 𝕜 S))
    (J:κ→LIPart1) (b:κ→ℝ),(∀p∈P,0≤ b p)→(∀p∈P,Rem S k (g p) (J p))→
    (∀p∈P,∀p' ∈P,p≠p' →¬ (J p).Meets (J p'))→∑ p∈P,b p ^ qg≤1→
    ∀y,∑ p∈P,b p*‖g p y‖≤ q3⁻¹*(q3+qK) ^ k*‖y‖:=by
  induction k with
  | zero=>
    intro κ P g J b hb hg hJ hbq y
    simp only [Rem] at hg
    choose! a haJ hga using hg
    have je :∀p∈P,∀p' ∈P,p≠p' →¬ (a p).1.J.Meets (a p').1.J:=
      λp hp p' hp' hne hm=>hJ p hp p' hp' hne (jQ hm (haJ p hp) (haJ p' hp'))
    calc ∑ p∈P,b p*‖g p y‖=∑ p∈P,b p*‖q0 𝕜 S (a p) y‖:=
          a9 rfl λp hp=>by rw [hga p hp]
      _ ≤ _:=zn S P a je b hb y
      _ ≤1*(q3⁻¹*‖y‖):=
          a2 (uH hb hbq)
            (a8 (inv_nonneg.2 q9.le) (a6 _))
      _ =q3⁻¹*(q3+qK) ^ 0*‖y‖:=by ring
  | succ k ih=>
    intro κ P g J b hb hg hJ hbq y
    classical
    simp only [Rem] at hg
    choose! L C α γ gl gc Jl Jc hL hLd hα hC hγ hgeq using hg
    set B:=q3⁻¹*(q3+qK) ^ k*‖y‖ with hB
    have tQ:∑ p∈P,b p*∑ l∈L p,‖α p l‖*‖gl p l y‖≤ B:=by
      have e:∑ p∈P,b p*∑ l∈L p,‖α p l‖*‖gl p l y‖ =
          ∑ x∈P.sigma L,(b x.1*‖α x.1 x.2‖)*‖gl x.1 x.2 y‖:=by
        rw [← sum_sigma' P L (λp l=>(b p*‖α p l‖)*‖gl p l y‖)]
        refine a9 rfl λp _=>?_
        rw [mul_sum]
        exact a9 rfl λl _=>by ring
      rw [e]
      refine ih (P.sigma L) (λx=>gl x.1 x.2) (λx=>Jl x.1 x.2)
        (λx=>b x.1*‖α x.1 x.2‖) (λx hx=>?_) (λx hx=>?_) (λx hx x' hx' hne=>?_)
        ?_ y
      · rw [mem_sigma] at hx
        exact a8 (hb _ hx.1) (a6 _)
      · rw [mem_sigma] at hx
        exact (hL _ hx.1 _ hx.2).1
      · rw [mem_sigma] at hx hx'
        by_cases h1:x.1=x'.1
        · obtain ⟨p,l⟩:=x
          obtain ⟨p',l'⟩:=x'
          simp only at h1 hx hx' ⊢
          subst h1
          have hl:l≠l':=λh=>hne (by rw [h])
          exact hLd p hx.1 l hx.2 l' hx'.2 hl
        · intro hm
          exact hJ _ hx.1 _ hx'.1 h1
            (jQ hm (hL _ hx.1 _ hx.2).2 (hL _ hx'.1 _ hx'.2).2)
      · rw [← sum_sigma' P L (λp l=>(b p*‖α p l‖) ^ qg)]
        refine c8 (a0 λp hp=>?_) hbq
        calc ∑ l∈L p,(b p*‖α p l‖) ^ qg=b p ^ qg*∑ l∈L p,‖α p l‖ ^ qg:=by
              rw [mul_sum]
              exact a9 rfl λl _=>mul_rpow (hb p hp) (a6 _)
          _ ≤ b p ^ qg*1:=
              a1 (hα p hp) (a7 (hb p hp) _)
          _ =b p ^ qg:=mul_one _
    have bn :∀p,∃c:ys,(C p).Nonempty→
        c∈C p ∧∀c' ∈C p,‖gc p c' y‖≤‖gc p c y‖:=by
      intro p
      by_cases hne:(C p).Nonempty
      · obtain ⟨c,hc,bn⟩:=exists_max_image (C p) (λc=>‖gc p c y‖) hne
        exact ⟨c,λ_=>⟨hc,bn⟩⟩
      · exact ⟨default,λh=>absurd h hne⟩
    choose cm hcm using bn
    set P':=P.filter λp=>(C p).Nonempty
    have tW :∀p∈P,∑ c∈C p,‖γ p c‖*‖gc p c y‖≤
        if (C p).Nonempty then qK*‖gc p (cm p) y‖ else 0:=by
      intro p hp
      split_ifs with hne
      · calc ∑ c∈C p,‖γ p c‖*‖gc p c y‖≤∑ c∈C p,‖γ p c‖*‖gc p (cm p) y‖:=
              a0 λc hc=>
                a1 ((hcm p hne).2 c hc) (a6 _)
          _ =(∑ c∈C p,‖γ p c‖)*‖gc p (cm p) y‖:=by rw [sum_mul]
          _ ≤ qK*‖gc p (cm p) y‖:=
              a2 (hγ p hp) (a6 _)
      · rw [not_nonempty_iff_eq_empty.1 hne,sum_empty]
    have pV:∑ p∈P,b p*∑ c∈C p,‖γ p c‖*‖gc p c y‖≤ qK*B:=by
      calc ∑ p∈P,b p*∑ c∈C p,‖γ p c‖*‖gc p c y‖
          ≤∑ p∈P,b p*(if (C p).Nonempty then qK*‖gc p (cm p) y‖ else 0):=
            a0 λp hp=>a1 (tW p hp) (hb p hp)
        _ =qK*∑ p∈P',b p*‖gc p (cm p) y‖:=by
            rw [mul_sum,sum_filter]
            refine a9 rfl λp _=>?_
            split_ifs <;> ring
        _ ≤ qK*B:=by
            refine a1 ?_ zE
            refine ih P' (λp=>gc p (cm p)) (λp=>Jc p (cm p)) b
              (λp hp=>hb p (mem_filter.1 hp).1) (λp hp=>?_)
              (λp hp p' hp' hne hm=>?_) ?_ y
            · obtain ⟨hp,hne⟩:=mem_filter.1 hp
              exact (hC p hp _ (hcm p hne).1).1
            · obtain ⟨hp,hne⟩:=mem_filter.1 hp
              obtain ⟨hp',hne'⟩:=mem_filter.1 hp'
              exact hJ p hp p' hp' ‹p≠p'› (jQ hm (hC p hp _ (hcm p hne).1).2
                (hC p' hp' _ (hcm p' hne').1).2)
            · exact c8 (a3 (c1 _ _)
                λp hp _=>a7 (hb p hp) _) hbq
    calc ∑ p∈P,b p*‖g p y‖
        ≤∑ p∈P,b p*(q3*∑ l∈L p,‖α p l‖*‖gl p l y‖ +
            ∑ c∈C p,‖γ p c‖*‖gc p c y‖):=
          a0 λp hp=>
            a1 (ja S (hgeq p hp) y) (hb p hp)
      _ =q3*∑ p∈P,b p*∑ l∈L p,‖α p l‖*‖gl p l y‖ +
            ∑ p∈P,b p*∑ c∈C p,‖γ p c‖*‖gc p c y‖:=by
          rw [mul_sum,← sum_add_distrib]
          exact a9 rfl λp _=>by ring
      _ ≤ q3*B+qK*B:=
          c5 (a1 tQ q9.le) pV
      _ =q3⁻¹*(q3+qK) ^ (k+1)*‖y‖:=by
          rw [hB,pow_succ]; ring
theorem Rem.norm_le {k:ℕ} {g:c9 𝕜 (SP 𝕜 S)} {J:LIPart1}
  (h:Rem S k g J):‖g‖≤ q3⁻¹*(q3+qK) ^ k:=by
 refine ContinuousLinearMap.opNorm_le_bound _
  (a8 (inv_nonneg.2 q9.le) (g9 (by norm_num [q3,qK]) _))
  λy=>?_
 have:=Rem.sum_le S k (κ:=Unit) {()} (λ_=>g) (λ_=>J) (λ_=>1)
  (λ_ _=>g2) (λ_ _=>h) (λp hp p' hp' hne=>absurd (Subsingleton.elim p p')
   hne) (by simp) y
 simpa using this
theorem Rem.zero (k:ℕ) (J:LIPart1):Rem S (k+1) (0:c9 𝕜 (SP 𝕜 S)) J:=by
 simp only [Rem]
 exact ⟨∅,∅,0,0,0,0,λ_=>J,λ_=>J,by simp,by simp,by simp,by simp,
  by simp [zE],by simp⟩
end EscapePart1
end NAPart1.CN
end
section
open Filter Topology
namespace NAPart1.CN
namespace EscapePart1
variable {𝕜:Type*} [RCLike 𝕜] (S:Setup)
def toV (a:qN 𝕜):↥(V 𝕜 S):=by
 classical
 exact if h:a∈V 𝕜 S then ⟨a,h⟩ else ⟨qr 𝕜 S 0,qi 0⟩
variable {S}
theorem jb {a:qN 𝕜} (h:a∈V 𝕜 S):(toV S a).1=a:=by
 classical
 unfold toV; simp only [h,↓reduceDIte]
theorem kw {a:qN 𝕜} (h:a∈V 𝕜 S):q0 𝕜 S (toV S a)=q8 𝕜 S a.f:=by
 rw [y1,jb h]
variable (S)
def zV (u:ℕ→↥(V 𝕜 S)) (ε:ℝ):Prop:=
 ∃y∈yj S,∃E:ℕ→c9 𝕜 (SP 𝕜 S),EscCombPart1 S E ∧
  ∃(L:Finset ℕ) (C:Finset ys) (α:ℕ→𝕜) (γ:ys→𝕜)
   (ul:ℕ→ℕ→↥(V 𝕜 S)) (uc:ys→ℕ→↥(V 𝕜 S)),
   ∑ l∈L,‖α l‖ ^ qg≤1 ∧ ∑ c∈C,‖γ c‖≤ qK ∧
   ∀ᶠ i in atTop,(∀l∈L,(ul l i).1.J⊆(u i).1.J) ∧
    (∀l∈L,∀l' ∈L,l≠l' →¬ (ul l i).1.J.Meets (ul l' i).1.J) ∧
    (∀c∈C,(uc c i).1.J⊆(u i).1.J) ∧
    ‖q0 𝕜 S (u i)-y-E i-(((q3:ℝ):𝕜)•∑ l∈L,α l•q0 𝕜 S (ul l i) +
     ∑ c∈C,γ c•q0 𝕜 S (uc c i))‖≤ε
theorem wn {u:ℕ→↥(V 𝕜 S)} {ε:ℝ} {y:c9 𝕜 (SP 𝕜 S)}
  (hy:y∈yj S) {E:ℕ→c9 𝕜 (SP 𝕜 S)} (hE:EscCombPart1 S E)
  (h :∀ᶠ i in atTop,‖q0 𝕜 S (u i)-y-E i‖≤ε):zV S u ε:=by
 refine ⟨y,hy,E,hE,∅,∅,0,0,λ_=>u,λ_=>u,by simp,by simp [zE],
  h.mono λi hi=>⟨by simp,by simp,by simp,?_⟩⟩
 simpa using hi
theorem zO {a:qN 𝕜} (ha:a∈V 𝕜 S) {H:ℕ} (hH:a.I.hi≤ H) {j:ℕ}
  (hj:q5 S.t₀ (H+1)≤ j):a.f j=0:=by
 refine (q2 S a ha).support_I λhj'=>?_
 rw [LIPart1.coords,mem_Ico] at hj'
 have:=qs S.t₀ (show a.I.hi+1≤ H+1 by omega)
 omega
theorem kO {a:qN 𝕜} (ha:a∈qC 𝕜 S) :
  a.f=0 ∨ a.I.hi≤ a.I.lo+1:=by
 rcases ha with ((⟨j,rfl⟩ | ⟨t,i,_,rfl⟩) | ⟨hf,_,_⟩)
 ·exact Or.inr (Nat.le_succ _)
 ·exact Or.inr le_rfl
 ·exact Or.inl hf
theorem vc (u:ℕ→↥(V 𝕜 S)) (hu :∀i,(u i).1∈qC 𝕜 S)
  {ε:ℝ} (hε:0 < ε) :∃ψ:ℕ→ℕ,g7 ψ ∧ zV S (u ∘ ψ) ε:=by
 obtain ⟨ψ₁,hψ₁,hB | vX⟩:=ya λi=>(u i).1.I.lo
 ·obtain ⟨B,hB⟩:=hB
  have ut :∀i j,q5 S.t₀ (B+2)≤ j→(u (ψ₁ i)).1.f j=0:=by
   intro i j hj
   rcases kO S (hu (ψ₁ i)) with h | h
   ·rw [h]; rfl
   ·exact zO S (u (ψ₁ i)).2 (show _≤ B+1 by have:=hB i; omega) hj
  obtain ⟨ψ₂,hψ₂,y,hy,vX⟩:=yC ut
  refine ⟨ψ₁ ∘ ψ₂,hψ₁.comp hψ₂,wn S hy EscCombPart1.zero ?_⟩
  have:=(Metric.tendsto_nhds.1 vX) ε hε
  filter_upwards [this] with i hi
  rw [sub_zero,← dist_eq_norm]
  exact hi.le
 ·refine ⟨ψ₁,hψ₁,wn S (zero_mem _) (EscCombPart1.atom vX) ?_⟩
  exact Eventually.of_forall λi=>by simp [hε.le]
end EscapePart1
end NAPart1.CN
end
section
open Filter Topology
namespace NAPart1.CN
namespace EscapePart1
variable {𝕜:Type*} [RCLike 𝕜] (S:Setup)
def zW (H:Finset ℕ) (k:ℕ):ℕ:=
 if hk:k < H.card then H.orderEmbOfFin rfl ⟨k,hk⟩ else 0
theorem uI {H:Finset ℕ} {k:ℕ} (hk:k < H.card):zW H k∈H:=by
 unfold zW; simp only [hk,↓reduceDIte]; exact H.orderEmbOfFin_mem rfl _
theorem mc {H:Finset ℕ} {k k':ℕ} (hkk':k < k') (hk':k' < H.card) :
  zW H k < zW H k':=by
 unfold zW;simp only [hkk'.trans hk',hk',↓reduceDIte]
 exact (H.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 hkk')
theorem uJ {M:Type*} [AddCommMonoid M] (H:Finset ℕ) (F:ℕ→M) :
  ∑ l∈H,F l=∑ k∈range H.card,F (zW H k):=by
 classical
 rw [← Fin.sum_univ_eq_sum_range (λk=>F (zW H k))]
 conv_lhs=>rw [← H.image_orderEmbOfFin_univ rfl]
 rw [sum_image λx _ y _ h=>(H.orderEmbOfFin rfl).injective h]
 refine a9 rfl λk _=>?_
 unfold zW;simp only [k.2,↓reduceDIte]
def zF (G:GADPart1 𝕜) (m:ℕ):Finset ℕ:=
 G.s.filter λl=>exp (-(m:ℝ))≤‖G.α l‖
def pl (G:GADPart1 𝕜) (m₀ σ:ℕ):Finset ℕ:=
 (G.s.filter λl=>¬ exp (-(m₀:ℝ))≤‖G.α l‖).filter
  λl=>exp (-(σ:ℝ))≤‖G.α l‖
def yd (G:GADPart1 𝕜) (m k:ℕ):𝕜:=
 if k < (zF G m).card then G.α (zW (zF G m) k) else 0
variable {S}
theorem w8 (G:GADPart1 𝕜) (m:ℕ):zF G m⊆G.s:=filter_subset _ _
theorem wH (G:GADPart1 𝕜) (m₀ σ:ℕ):pl G m₀ σ⊆G.s:=
 (c1 _ _).trans (c1 _ _)
theorem kZ {G:GADPart1 𝕜} {m k:ℕ} (hk:k < (zF G m).card) :
  yd G m k=G.α (zW (zF G m) k):=by
 simp [yd,hk]
theorem ui {G:GADPart1 𝕜} (hG:G.Valid S (V 𝕜 S)) (m k:ℕ) :
  ‖yd G m k‖≤1:=by
 unfold yd
 split_ifs with hk
 ·exact hG.na1 (w8 G m (uI hk))
 ·rw [norm_zero]; exact g2
theorem mx {G:GADPart1 𝕜} (hG:G.Valid S (V 𝕜 S)) (m:ℕ) :
    (zF G m).card≤⌈exp (m*qg)⌉₊:=by
  have wP:((zF G m).card:ℝ)*exp (-(m:ℝ)) ^ qg≤1:=by
    calc ((zF G m).card:ℝ)*exp (-(m:ℝ)) ^ qg
        = ∑ l∈zF G m,exp (-(m:ℝ)) ^ qg:=by
          rw [sum_const,nsmul_eq_mul]
      _ ≤∑ l∈zF G m,‖G.α l‖ ^ qg:=a0 λl hl=>
          c2 (exp_pos _).le (mem_filter.1 hl).2 zr.le
      _ ≤∑ l∈G.s,‖G.α l‖ ^ qg:=a3
          (w8 G m) λ_ _ _=>a7 (a6 _) _
      _ ≤1:=hG.α_norm
  have he:exp (-(m:ℝ)) ^ qg=(exp (m*qg))⁻¹:=by
    rw [← exp_mul,← exp_neg,neg_mul]
  rw [he,← div_eq_mul_inv,div_le_one (exp_pos _)] at wP;exact_mod_cast wP.trans (Nat.le_ceil _)
theorem mS (G:GADPart1 𝕜) {m₀ σ:ℕ} (hσ:m₀≤σ) (F:ℕ→ℝ) :
  ∑ l∈zF G σ,F l=∑ l∈zF G m₀,F l+∑ l∈pl G m₀ σ,F l:=by
 classical
 rw [← sum_filter_add_sum_filter_not (zF G σ)
  (λl=>exp (-(m₀:ℝ))≤‖G.α l‖)]
 congr 1
 ·congr 1
  ext l
  simp only [zF,mem_filter]
  constructor
  ·rintro ⟨⟨hl,_⟩,h⟩; exact ⟨hl,h⟩
  ·rintro ⟨hl,h⟩
   refine ⟨⟨hl,c8 (exp_le_exp.2 ?_) h⟩,h⟩
   exact neg_le_neg (by exact_mod_cast hσ)
 ·congr 1
  ext l
  simp only [zF,pl,mem_filter]
  tauto
theorem w9 {I J:LIPart1} (h:I.Precedes J):¬ I.Meets J:=by
 intro hm
 unfold LIPart1.Precedes at h
 have:=hm.2
 omega
theorem wI {G:GADPart1 𝕜} (hG:G.Valid S (V 𝕜 S)) {l l':ℕ}
  (hl:l∈G.s) (hl':l' ∈G.s) (hne:l≠l'):¬ (G.ch l).J.Meets (G.ch l').J:=by
 rcases lt_or_gt_of_ne hne with h | h
 ·exact w9 (hG.successive l hl l' hl' h)
 ·exact λhm=>w9 (hG.successive l' hl' l hl h) hm.symm
theorem vd {a:qN 𝕜} (ha:a∈V 𝕜 S):‖q8 𝕜 S a.f‖≤1:=
 qP ha
variable (S)
theorem mT {G:GADPart1 𝕜} (hG:G.Valid S (V 𝕜 S)) {I J:LIPart1}
    (hIJ:G.Admissible S I J) (m₀ σ:ℕ) :
    ∃w:↥(V 𝕜 S),w.1.I.lo=S.t₀+σ ∧∃M Er:c9 𝕜 (SP 𝕜 S),
      ‖M‖≤(∑ l∈pl G m₀ σ,‖G.α l‖ ^ qg) ^ (1/qg) ∧
      ‖Er‖≤ q3*σ*exp (-(σ:ℝ)) ∧
      q8 𝕜 S G.f=((q3:ℝ):𝕜)•∑ l∈zF G m₀,G.α l•q8 𝕜 S (G.ch l).f +
        M+Er+q0 𝕜 S w:=by
  classical
  set F:ℕ→c9 𝕜 (SP 𝕜 S):=λl=>G.α l•q8 𝕜 S (G.ch l).f with hF
  set tail:=(G.s.filter λl=>¬ exp (-(m₀:ℝ))≤‖G.α l‖).filter
    λl=>¬ exp (-(σ:ℝ))≤‖G.α l‖ with pW
  set late:=tail.filter λl=>S.t₀+σ≤(G.ch l).J.lo with hlate
  set early:=tail.filter λl=>¬ S.t₀+σ≤(G.ch l).J.lo with hearly
  have pX:tail⊆G.s:=(c1 _ _).trans (c1 _ _)
  have jf:late⊆G.s:=(c1 _ _).trans pX
  have uu:early⊆G.s:=(c1 _ _).trans pX
  let G':GADPart1 𝕜:={G with s:=late}
  have hG':G'.Valid S (V 𝕜 S):=
    { ch_mem:=λl hl=>hG.ch_mem l (jf hl)
      α_mem:=λl hl=>hG.α_mem l (jf hl)
      α_ne:=λl hl=>hG.α_ne l (jf hl)
      α_norm:=c8 (a3 jf
        λ_ _ _=>a7 (a6 _) _) hG.α_norm
      successive:=λl hl l' hl' h=>hG.successive l (jf hl) l' (jf hl') h}
  let I':LIPart1:=⟨S.t₀+σ,max (S.t₀+σ) J.hi,le_max_left _ _⟩
  have hI':G'.Admissible S I' I':=
    { J_sub:=LIPart1.subset_refl _
      t₀_le:=Nat.le_add_right _ _
      footprint_sub:=λl hl=>by
        show (G.ch l).J⊆I'
        have h1:=(mem_filter.1 hl).2
        have h2:=hIJ.footprint_sub l (jf hl)
        rw [LIPart1.subset_def] at h2 ⊢
        exact ⟨h1,c8 h2.2 (le_max_right _ _)⟩
      left:=λl hl=>by
        show ‖G.α l‖≤ exp ((S.t₀:ℝ)-((S.t₀+σ:ℕ):ℝ))
        have h1:=(mem_filter.1 (mem_filter.1 hl).1).2
        rw [not_le] at h1;push_cast
        rw [show (S.t₀:ℝ)-(S.t₀+σ)=-(σ:ℝ) by ring]
        exact h1.le}
  let w:↥(V 𝕜 S):=⟨⟨G'.f,I',I'⟩,y9 ⟨G',hG',rfl,hI'⟩⟩
  refine ⟨w,rfl,((q3:ℝ):𝕜)•∑ l∈pl G m₀ σ,F l,
    ((q3:ℝ):𝕜)•∑ l∈early,F l,?_,?_,?_⟩
  ·
    refine ContinuousLinearMap.opNorm_le_bound _ (a7 (c0
      λ_ _=>a7 (a6 _) _) _) λy=>?_
    have tA:=zn S (pl G m₀ σ) (λl=>toV S (G.ch l))
      (λl hl l' hl' hne=>by
        rw [jb (hG.ch_mem l (wH G m₀ σ hl)),
          jb (hG.ch_mem l' (wH G m₀ σ hl'))]
        exact wI hG (wH G m₀ σ hl) (wH G m₀ σ hl') hne)
      (λl=>‖G.α l‖) (λ_ _=>a6 _) y
    calc ‖(((q3:ℝ):𝕜)•∑ l∈pl G m₀ σ,F l) y‖
        ≤ q3*∑ l∈pl G m₀ σ,‖G.α l‖*‖q0 𝕜 S (toV S (G.ch l)) y‖:=by
          rw [smul_apply,norm_smul,norm_ofReal,abs_of_pos q9]
          refine a1 ?_ q9.le
          rw [FunLike.coe_sum,Finset.sum_apply]
          refine (c4 _ _).trans (a0 λl hl=>?_)
          rw [hF,smul_apply,norm_smul,kw (hG.ch_mem l (wH G m₀ σ hl))]
      _ ≤ q3*((∑ l∈pl G m₀ σ,‖G.α l‖ ^ qg) ^ (1/qg)*(q3⁻¹*‖y‖)):=
          a1 tA q9.le
      _ =(∑ l∈pl G m₀ σ,‖G.α l‖ ^ qg) ^ (1/qg)*‖y‖:=by
          field_simp [q9.ne']
  ·
    have zG:early.card≤σ:=by
      have h:=card_le_card_of_injOn (λl=>(G.ch l).J.lo)
        (t:=Ico S.t₀ (S.t₀+σ)) (λl hl=>by
          have hb:=q2 S _ (hG.ch_mem l (uu hl))
          have h1:=(mem_filter.1 hl).2
          rw [mem_coe,mem_Ico]
          exact ⟨c8 hb.t₀_le hb.J_sub.1,not_le.1 h1⟩)
        (λl hl l' hl' h=>by
          by_contra hne
          exact wI hG (uu hl) (uu hl') hne ⟨by
            have:=(G.ch l').J.lo_le_hi; simp only at h; omega,by
            have:=(G.ch l).J.lo_le_hi; simp only at h; omega⟩)
      rwa [Nat.card_Ico,Nat.add_sub_cancel_left] at h
    calc ‖((q3:ℝ):𝕜)•∑ l∈early,F l‖≤ q3*∑ l∈early,‖F l‖:=by
          rw [norm_smul,norm_ofReal,abs_of_pos q9]
          exact a1 (c4 _ _) q9.le
      _ ≤ q3*∑ l∈early,exp (-(σ:ℝ)):=by
          refine a1 (a0 λl hl=>?_) q9.le
          rw [hF,norm_smul]
          have h1:=(mem_filter.1 (mem_filter.1 hl).1).2
          rw [not_le] at h1
          exact (c3 h1.le (vd (hG.ch_mem l (uu hl)))
            (a6 _) (exp_pos _).le).trans_eq (mul_one _)
      _ =q3*early.card*exp (-(σ:ℝ)):=by
          rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ q3*σ*exp (-(σ:ℝ)):=
          a2 (a1 (by exact_mod_cast zG)
            q9.le) (exp_pos _).le
  ·
    have hw:q0 𝕜 S w=((q3:ℝ):𝕜)•∑ l∈late,F l:=by
      rw [y1]
      show q8 𝕜 S (((q3:ℝ):𝕜)•∑ l∈late,G.α l•(G.ch l).f)=_
      rw [map_smul,map_sum];simp only [map_smul,hF]
    have yJ:∑ l∈G.s,F l=∑ l∈zF G m₀,F l +
        (∑ l∈pl G m₀ σ,F l+(∑ l∈early,F l+∑ l∈late,F l)):=by
      rw [← sum_filter_add_sum_filter_not G.s
        (λl=>exp (-(m₀:ℝ))≤‖G.α l‖),zF]
      congr 1;rw [← sum_filter_add_sum_filter_not
        (G.s.filter λl=>¬ exp (-(m₀:ℝ))≤‖G.α l‖)
        (λl=>exp (-(σ:ℝ))≤‖G.α l‖),pl]
      congr 1;rw [← pW,add_comm,sum_filter_add_sum_filter_not]
    have hGf:q8 𝕜 S G.f=((q3:ℝ):𝕜)•∑ l∈G.s,F l:=by
      show q8 𝕜 S (((q3:ℝ):𝕜)•∑ l∈G.s,G.α l•(G.ch l).f)=_
      rw [map_smul,map_sum];simp only [map_smul,hF]
    rw [hGf,yJ,hw];simp only [smul_add]
    abel
theorem kx (u:ℕ→↥(V 𝕜 S)) (G:ℕ→GADPart1 𝕜)
    (hG :∀i,(G i).Valid S (V 𝕜 S)) (hf :∀i,(u i).1.f=(G i).f)
    (hadm :∀i,(G i).Admissible S (u i).1.I (u i).1.J) {m₀:ℕ} {σ:ℕ→ℕ}
    (hσ:Tendsto σ atTop atTop) {ε δ:ℝ} (hε:0 < ε) (hδε:δ ^ (1/qg)≤ε/2)
    (hmass :∀i,∑ l∈pl (G i) m₀ (σ i),‖(G i).α l‖ ^ qg≤δ) {h:ℕ}
    (zG :∀i,(zF (G i) m₀).card=h) {αlim:ℕ→𝕜}
    (vX :∀k,Tendsto (λi=>yd (G i) m₀ k) atTop (𝓝 (αlim k))) :
    zV S u ε:=by
  classical
  choose w hw M Er hM hEr hid using λi=>mT S (hG i) (hadm i) m₀ (σ i)
  set ul:ℕ→ℕ→↥(V 𝕜 S):=λk i=>toV S ((G i).ch (zW (zF (G i) m₀) k))
    with hul
  have hs :∀i,∀k < h,zW (zF (G i) m₀) k∈(G i).s:=λi k hk=>
    w8 _ _ (uI (by rw [zG i]; exact hk))
  have uv :∀i,∀k < h,(G i).ch (zW (zF (G i) m₀) k)∈V 𝕜 S:=λi k hk=>
    (hG i).ch_mem _ (hs i k hk)
  have d2:qX S w:=by
    refine tendsto_atTop_mono (λi=>?_) hσ
    show σ i≤(w i).1.I.lo
    rw [hw i]; exact Nat.le_add_left _ _
  refine ⟨0,zero_mem _,λi=>q0 𝕜 S (w i),EscCombPart1.atom d2,range h,∅,
    αlim,0,ul,λ_=>u,?_,by simp [zE],?_⟩
  ·
    have wP:Tendsto (λi=>∑ k∈range h,‖yd (G i) m₀ k‖ ^ qg) atTop
        (𝓝 (∑ k∈range h,‖αlim k‖ ^ qg)):=
      tendsto_finsetSum _ λk _=>(vX k).norm.rpow_const (Or.inr zr.le)
    refine le_of_tendsto' wP λi=>?_
    calc ∑ k∈range h,‖yd (G i) m₀ k‖ ^ qg
        = ∑ l∈zF (G i) m₀,‖(G i).α l‖ ^ qg:=by
          rw [uJ (zF (G i) m₀),zG i]
          refine a9 rfl λk hk=>?_
          rw [kZ (by rw [zG i]; exact mem_range.1 hk)]
      _ ≤∑ l∈(G i).s,‖(G i).α l‖ ^ qg:=a3
          (w8 _ _) λ_ _ _=>a7 (a6 _) _
      _ ≤1:=(hG i).α_norm
  ·
    have uU:Tendsto (λi=>q3*∑ k∈range h,‖yd (G i) m₀ k-αlim k‖ +
        q3*((σ i:ℝ)*exp (-(σ i:ℝ)))) atTop (𝓝 0):=by
      have h1:Tendsto (λi=>∑ k∈range h,‖yd (G i) m₀ k-αlim k‖) atTop
          (𝓝 0):=by
        have:=tendsto_finsetSum (range h) λk _=>((vX k).sub_const (αlim k)).norm
        simpa using this
      have h2:Tendsto (λi=>(σ i:ℝ)*exp (-(σ i:ℝ))) atTop (𝓝 0):=by
        have:=(tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (tendsto_natCast_atTop_atTop.comp hσ)
        simp only [pow_one] at this
        exact this
      simpa using (h1.const_mul q3).add (h2.const_mul q3)
    filter_upwards [uU.eventually (gt_mem_nhds (half_pos hε))] with i hi
    refine ⟨λk hk=>?_,λk hk k' hk' hne=>?_,by simp,?_⟩
    · rw [hul,jb (uv i k (mem_range.1 hk))]
      exact (hadm i).footprint_sub _ (hs i k (mem_range.1 hk))
    · rw [hul,jb (uv i k (mem_range.1 hk)),
        jb (uv i k' (mem_range.1 hk'))]
      refine wI (hG i) (hs i k (mem_range.1 hk))
        (hs i k' (mem_range.1 hk')) λheq=>?_
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (mc hlt (by rw [zG i]; exact mem_range.1 hk')).ne heq
      · exact (mc hlt (by rw [zG i]; exact mem_range.1 hk)).ne heq.symm
    · have mF:∑ l∈zF (G i) m₀,(G i).α l•q8 𝕜 S ((G i).ch l).f =
          ∑ k∈range h,yd (G i) m₀ k•q0 𝕜 S (ul k i):=by
        rw [uJ (zF (G i) m₀),zG i]
        refine a9 rfl λk hk=>?_
        have hk':=mem_range.1 hk
        rw [kZ (by rw [zG i]; exact hk'),hul,kw (uv i k hk')]
      have kD:∑ k∈range h,(yd (G i) m₀ k-αlim k)•q0 𝕜 S (ul k i) =
          ∑ k∈range h,yd (G i) m₀ k•q0 𝕜 S (ul k i) -
            ∑ k∈range h,αlim k•q0 𝕜 S (ul k i):=by
        rw [← sum_sub_distrib]
        exact a9 rfl λk _=>by module
      have pd:q0 𝕜 S (u i)-q0 𝕜 S (w i) -
          ((q3:ℝ):𝕜)•∑ k∈range h,αlim k•q0 𝕜 S (ul k i) =
          ((q3:ℝ):𝕜)•∑ k∈range h,
            (yd (G i) m₀ k-αlim k)•q0 𝕜 S (ul k i)+M i+Er i:=by
        rw [y1,hf i,hid i,mF,kD,smul_sub]
        abel
      have hMi:‖M i‖≤ε/2:=
        (hM i).trans ((c2 (c0 λ_ _=>
          a7 (a6 _) _) (hmass i) (by norm_num [qg])).trans hδε)
      have u8:‖((q3:ℝ):𝕜)•∑ k∈range h,
          (yd (G i) m₀ k-αlim k)•q0 𝕜 S (ul k i)‖≤
          q3*∑ k∈range h,‖yd (G i) m₀ k-αlim k‖:=by
        rw [norm_smul,norm_ofReal,abs_of_pos q9]
        refine a1 ((c4 _ _).trans
          (a0 λk _=>?_)) q9.le
        rw [norm_smul]
        exact mul_le_of_le_one_right (a6 _) (yh _)
      simp only [sum_empty,add_zero,sub_zero];rw [pd]
      calc _≤‖((q3:ℝ):𝕜)•∑ k∈range h,
            (yd (G i) m₀ k-αlim k)•q0 𝕜 S (ul k i)‖+‖M i‖+‖Er i‖:=
            norm_add₃_le
        _ ≤ q3*∑ k∈range h,‖yd (G i) m₀ k-αlim k‖+ε/2 +
            q3*((σ i:ℝ)*exp (-(σ i:ℝ))):=by
            refine c5 (c5 u8 hMi) ((hEr i).trans_eq ?_)
            ring
        _ ≤ε:=by linarith
theorem vM (u:ℕ→↥(V 𝕜 S)) (hu :∀i,(u i).1∈y7 S (V 𝕜 S))
  {ε:ℝ} (hε:0 < ε) :∃ψ:ℕ→ℕ,g7 ψ ∧ zV S (u ∘ ψ) ε:=by
 classical
 choose G hG hf hadm using hu
 set δ:=(ε/2) ^ qg with hδdef
 have hδ:0 < δ:=rpow_pos_of_pos (half_pos hε) _
 have hδε:δ ^ (1/qg)≤ε/2:=by
  rw [hδdef,← rpow_mul (half_pos hε).le,mul_one_div_cancel zr.ne',
   rpow_one]
 have hμ0 :∀i m,0≤∑ l∈zF (G i) m,‖(G i).α l‖ ^ qg:=λi m=>
  c0 λ_ _=>a7 (a6 _) _
 have hμ1 :∀i m,∑ l∈zF (G i) m,‖(G i).α l‖ ^ qg≤1:=λi m=>
  c8 (a3 (w8 _ _)
   λ_ _ _=>a7 (a6 _) _) (hG i).α_norm
 obtain ⟨ψ₁,hψ₁,m₀,σ,hσ,hσm,hmass⟩:=v5 hμ0 hμ1 hδ
 have tA :∀i,∑ l∈pl (G (ψ₁ i)) m₀ (σ i),‖(G (ψ₁ i)).α l‖ ^ qg≤δ:=by
  intro i
  have:=hmass i
  rw [mS (G (ψ₁ i)) (hσm i)] at this;linarith
 obtain ⟨ψ₂,hψ₂,h,zG⟩:=j9 (x:=λi=>(zF (G (ψ₁ i)) m₀).card)
  λi=>mx (hG (ψ₁ i)) m₀
 obtain ⟨ψ₃,hψ₃,αlim,vX⟩:=exists_subseq_tendsto_pi (ι:=ℕ)
  (isCompact_closedBall (0:𝕜) 1) (x:=λi k=>yd (G (ψ₁ (ψ₂ i))) m₀ k)
  λi k=>by
   rw [Metric.mem_closedBall,dist_zero_right]
   exact ui (hG _) m₀ k
 refine ⟨ψ₁ ∘ ψ₂ ∘ ψ₃,hψ₁.comp (hψ₂.comp hψ₃),?_⟩
 exact kx S (u ∘ ψ₁ ∘ ψ₂ ∘ ψ₃) (λi=>G (ψ₁ (ψ₂ (ψ₃ i))))
  (λi=>hG _) (λi=>hf _) (λi=>hadm _) (σ:=λi=>σ (ψ₂ (ψ₃ i)))
  (hσ.comp (hψ₂.comp hψ₃).tendsto_atTop) hε hδε (λi=>tA _)
  (λi=>zG _) vX
end EscapePart1
end NAPart1.CN
end
section
open Filter Topology
namespace NAPart1.CN
namespace EscapePart1
variable {𝕜:Type*} [RCLike 𝕜] (S:Setup)
theorem w1 (g:c9 𝕜 (SP 𝕜 S)):(0:𝕜)•g=0:=
 zero_smul 𝕜 g
theorem mz (a b:𝕜) (g:c9 𝕜 (SP 𝕜 S)):(a-b)•g=a•g-b•g:=
 sub_smul (R:=𝕜) (M:=c9 𝕜 (SP 𝕜 S)) a b g
theorem kP {e:EntryPart1 𝕜} (he:e.Valid S (V 𝕜 S)):‖q8 𝕜 S e.d‖≤1:=by
 rw [EntryPart1.d_eq,map_add,map_smul,map_smul]
 have hk :∀k,‖e.coef k•q8 𝕜 S (e.atom k).f‖≤‖e.coef k‖:=λk=>by
  by_cases hk:e.coef k=0
  ·rw [hk,w1,norm_zero,norm_zero]
  ·rw [norm_smul]
   exact mul_le_of_le_one_right (a6 _) (qP (he.atom_mem k hk))
 exact (c6 _ _).trans ((c5 (hk 0) (hk 1)).trans he.coef_norm)
variable {S}
theorem jv {D:RADPart1 𝕜} (hD:D.Valid S (V 𝕜 S)) {n:ℕ} (hn:n∈D.A) :
    ‖D.α n‖*D.weight n*qp n (D.r n)≤ sL (D.record n).root/DN n:=by
  have h1:=hD.na1 hn
  have h2:=D.ws1 n
  have h3:=qO (hD.r_pos n hn) (hD.ib1 hn).isLabel.pN_nonneg
  calc ‖D.α n‖*D.weight n*qp n (D.r n)≤1*sL (D.record n).root*(DN n)⁻¹:=
        c3 (c3 h1 h2 (D.wn1 n) g2) h3 (qj _ _)
          (by rw [one_mul]; exact qF _)
    _ =sL (D.record n).root/DN n:=by ring
theorem uj {D:RADPart1 𝕜} (hD:D.Valid S (V 𝕜 S)) {n:ℕ}
  (hn:n∈D.A):sL (D.record n).root/DN n≤1:=
 (u2 (hD.isRoot hn).isLabel (hD.ib1 hn).isLabel (hD.root_lt hn)).trans
  (rpow_le_one_of_one_le_of_nonpos (zs n) (by norm_num))
theorem wJ:(4/3:ℝ).HolderConjugate 4:=
 holderConjugate_iff.2 ⟨by norm_num,by norm_num⟩
variable (S)
theorem ve {D:RADPart1 𝕜} (hD:D.Valid S (V 𝕜 S))
    {M:Finset ℕ} (hM:M⊆D.A) :
    ‖q8 𝕜 S (∑ n∈M,(D.α n*(D.weight n:𝕜))•D.Q n)‖≤
      (∑ n∈M,‖D.α n‖ ^ (4/3:ℝ)) ^ (3/4:ℝ):=by
  refine ContinuousLinearMap.opNorm_le_bound _ (a7 (c0 λ_ _=>
    a7 (a6 _) _) _) λy=>?_
  let B:ℕ→q7 𝕜:=λn=>⟨D.record n,D.blk n,D.r n,D.R n,D.θ n⟩
  have hB :∀n∈M,(B n).Valid S n:=λn hn=>
    ⟨hD.record_valid n (hM hn),hD.blk_lt n (hM hn),hD.label_eq n (hM hn),hD.r_pos n (hM hn),
      hD.r_le n (hM hn),hD.R_sub n (hM hn),hD.card_R n (hM hn),hD.θ_sign n (hM hn)⟩
  have h4:=ql S D.strong M B hB
    (λhs n hn n' hn' h=>hD.strong_rule hs n (hM hn) n' (hM hn') h) y
  have heq:q8 𝕜 S (∑ n∈M,(D.α n*(D.weight n:𝕜))•D.Q n) y =
      ∑ n∈M,D.α n*qk S D.strong (B n) n y:=by
    simp only [map_sum,map_smul,FunLike.coe_sum,Finset.sum_apply,smul_apply,smul_eq_mul]
    refine a9 rfl λn _=>?_
    simp only [RADPart1.Q,map_smul,map_sum,smul_apply,FunLike.coe_sum,
      Finset.sum_apply,smul_eq_mul,qk,zj,RADPart1.weight,
      RADPart1.entry,B]
    push_cast;ring
  have hH:=inner_le_Lp_mul_Lq M (λn=>‖D.α n‖)
    (λn=>‖qk S D.strong (B n) n y‖) wJ
  have e1:∑ n∈M,|‖D.α n‖| ^ (4/3:ℝ)=∑ n∈M,‖D.α n‖ ^ (4/3:ℝ):=
    a9 rfl λn _=>by rw [abs_norm]
  have e2:∑ n∈M,|‖qk S D.strong (B n) n y‖| ^ (4:ℝ) =
      ∑ n∈M,‖qk S D.strong (B n) n y‖ ^ 4:=
    a9 rfl λn _=>by rw [abs_norm,← rpow_natCast]; norm_num
  rw [e1,e2,show (1:ℝ)/(4/3)=3/4 by norm_num] at hH
  have h5:(∑ n∈M,‖qk S D.strong (B n) n y‖ ^ 4) ^ (1/4:ℝ)≤‖y‖:=by
    calc (∑ n∈M,‖qk S D.strong (B n) n y‖ ^ 4) ^ (1/4:ℝ)
        ≤(‖y‖ ^ 4) ^ (1/4:ℝ):=
          c2 (c0 λ_ _=>by positivity) h4 (by norm_num)
      _ =‖y‖:=by
          rw [← rpow_natCast,← rpow_mul (norm_nonneg _)]; norm_num
  rw [heq]
  calc ‖∑ n∈M,D.α n*qk S D.strong (B n) n y‖
      ≤∑ n∈M,‖D.α n‖*‖qk S D.strong (B n) n y‖:=
        (c4 _ _).trans_eq (a9 rfl λn _=>norm_mul _ _)
    _ ≤ _:=hH
    _ ≤(∑ n∈M,‖D.α n‖ ^ (4/3:ℝ)) ^ (3/4:ℝ)*‖y‖:=
        a1 h5 (a7 (c0 λ_ _=>
          a7 (a6 _) _) _)
def ta (D:RADPart1 𝕜) (N L:ℕ):Finset ℕ:=
 (D.A.filter λn=>¬ n≤ N).filter λn=>n≤ L
theorem mA {D:RADPart1 𝕜} (hD:D.Valid S (V 𝕜 S)) {I J:LIPart1}
    (hIJ:D.Admissible S I J) (N:ℕ) {L:ℕ} (hL:IsLabel S.t₀ L) :
    ∃w:↥(V 𝕜 S),w.1.I.lo=qy L ∧∃Mid Er:c9 𝕜 (SP 𝕜 S),
      ‖Mid‖≤(∑ n∈ta D N L,‖D.α n‖ ^ (4/3:ℝ)) ^ (3/4:ℝ) ∧
      ‖Er‖≤(L:ℝ) ^ (-(20:ℝ)) ∧
      q8 𝕜 S D.f=q8 𝕜 S (∑ n∈D.A with n≤ N,(D.α n*(D.weight n:𝕜))•D.Q n) +
        Mid+Er+q0 𝕜 S w:=by
  classical
  set At:=(D.A.filter λn=>¬ n≤ N).filter λn=>¬ n≤ L with hAt
  have wi:At⊆D.A:=(c1 _ _).trans (c1 _ _)
  have pQ :∀n∈At,L < n:=λn hn=>not_le.1 (mem_filter.1 hn).2
  have tF:ta D N L⊆D.A:=(c1 _ _).trans (c1 _ _)
  set late:ℕ→Finset ℕ:=λn=>(D.R n).filter λj=>qy L≤(D.entry n j).I.lo
    with hlate
  set early:ℕ→Finset ℕ:=λn=>(D.R n).filter λj=>¬ qy L≤(D.entry n j).I.lo
    with hearly
  have uT :∀n j,j∈late n↔j∈D.R n ∧ qy L≤(D.entry n j).I.lo:=λn j=>
    mem_filter
  have kH :∀n j,j∈early n↔j∈D.R n ∧ ¬ qy L≤(D.entry n j).I.lo:=
    λn j=>mem_filter
  let D':RADPart1 𝕜:={D with A:=At,R:=late}
  have hD':D'.Valid S (V 𝕜 S):=
    { record_valid:=λn hn=>hD.record_valid n (wi hn)
      blk_lt:=λn hn=>hD.blk_lt n (wi hn)
      label_eq:=λn hn=>hD.label_eq n (wi hn)
      strong_rule:=λhs n hn n' hn' h=>hD.strong_rule hs n (wi hn) n' (wi hn') h
      r_pos:=λn hn=>hD.r_pos n (wi hn)
      r_le:=λn hn=>hD.r_le n (wi hn)
      R_sub:=λn hn=>(c1 _ _).trans (hD.R_sub n (wi hn))
      card_R:=λn hn=>(card_filter_le _ _).trans (hD.card_R n (wi hn))
      θ_sign:=λn hn j hj=>hD.θ_sign n (wi hn) j ((uT n j).1 hj).1
      α_mem:=λn hn=>hD.α_mem n (wi hn)
      α_norm:=c8 (a3 wi λ_ _ _=>
        a7 (a6 _) _) hD.α_norm}
  have ht₀:S.t₀≤ qy L:=by have:=hL.two_t₀_le_tauN; omega
  let I':LIPart1:=⟨qy L,max (qy L) I.hi,le_max_left _ _⟩
  have mj :∀n∈At,∀j∈late n,(D.entry n j).I⊆I':=λn hn j hj=>by
    obtain ⟨hjR,hjl⟩:=(uT n j).1 hj
    have h1:=hIJ.entry_sub n (wi hn) j hjR
    rw [LIPart1.subset_def] at h1 ⊢
    exact ⟨hjl,c8 h1.2 (le_max_right _ _)⟩
  have hI':D'.Admissible S I' I':=
    { J_sub:=LIPart1.subset_refl _
      t₀_le:=ht₀
      entry_sub:=mj
      footprint_sub:=λn hn j hj k hk=>by
        have hv:=hD.entry_valid_of_mem (wi hn) ((uT n j).1 hj).1
        have hb:=q2 S _ (hv.atom_mem k hk)
        exact LIPart1.subset_trans (LIPart1.subset_trans hb.J_sub (hv.atom_I k hk))
          (mj n hn j hj)
      lo_le_tauN:=λn hn=>wz (pQ n hn).le}
  let w:↥(V 𝕜 S):=⟨⟨D'.f,I',I'⟩,y2 ⟨D',hD',rfl,hI'⟩⟩
  set Er:c9 𝕜 (SP 𝕜 S):=q8 𝕜 S (∑ n∈At,(D.α n*(D.weight n:𝕜))•
    (((qp n (D.r n):ℝ):𝕜)•∑ j∈early n,D.θ n j•(D.entry n j).d)) with hEr
  refine ⟨w,rfl,q8 𝕜 S (∑ n∈ta D N L,(D.α n*(D.weight n:𝕜))•D.Q n),Er,
    ve S hD tF,?_,?_⟩
  ·
    have zG :∀n∈At,((early n).card:ℝ)≤ qy n:=by
      intro n hn
      have h:=card_le_card_of_injOn (λj=>(D.entry n j).I.lo)
        (t:=Ico S.t₀ (qy L)) (λj hj=>by
          obtain ⟨hjR,hjl⟩:=(kH n j).1 (mem_coe.1 hj)
          rw [mem_coe,mem_Ico]
          exact ⟨(hD.entry_valid_of_mem (wi hn) hjR).t₀_le,not_le.1 hjl⟩)
        (λj hj j' hj' h=>by
          by_contra hne
          have hjR:=((kH n j).1 (mem_coe.1 hj)).1
          have hjR':=((kH n j').1 (mem_coe.1 hj')).1
          have hj1:=mem_range.1 (hD.R_sub n (wi hn) hjR)
          have hj1':=mem_range.1 (hD.R_sub n (wi hn) hjR')
          simp only at h
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have:=hD.precedes (wi hn) hlt hj1'
            have:=(D.entry n j).I.lo_le_hi
            unfold LIPart1.Precedes at *; omega
          · have:=hD.precedes (wi hn) hlt hj1
            have:=(D.entry n j').I.lo_le_hi
            unfold LIPart1.Precedes at *; omega)
      rw [Nat.card_Ico] at h
      have:qy L≤ qy n:=wz (pQ n hn).le
      exact_mod_cast h.trans (by omega)
    have zi :∀n∈At,‖(D.α n*(D.weight n:𝕜))•
        (((qp n (D.r n):ℝ):𝕜)•∑ j∈early n,D.θ n j•q8 𝕜 S (D.entry n j).d)‖≤
        sL (D.record n).root*qy n/DN n:=by
      intro n hn
      rw [norm_smul,norm_smul,norm_mul,norm_ofReal,norm_ofReal,
        g1 (D.wn1 n),g1 (qj _ _)]
      have wP:‖∑ j∈early n,D.θ n j•q8 𝕜 S (D.entry n j).d‖≤(early n).card:=by
        refine (c4 _ _).trans ?_
        calc ∑ j∈early n,‖D.θ n j•q8 𝕜 S (D.entry n j).d‖≤∑ j∈early n,(1:ℝ):=
              a0 λj hj=>by
                have hjR:=((kH n j).1 hj).1
                rw [norm_smul,hD.norm_θ (wi hn) hjR,one_mul]
                exact kP S (hD.entry_valid_of_mem (wi hn) hjR)
          _ =(early n).card:=by rw [sum_const,nsmul_eq_mul,mul_one]
      calc ‖D.α n‖*D.weight n*(qp n (D.r n) *
            ‖∑ j∈early n,D.θ n j•q8 𝕜 S (D.entry n j).d‖)
          = ‖D.α n‖*D.weight n*qp n (D.r n) *
            ‖∑ j∈early n,D.θ n j•q8 𝕜 S (D.entry n j).d‖:=by ring
        _ ≤ sL (D.record n).root/DN n*qy n:=
            c3 (jv hD (wi hn)) (wP.trans (zG n hn)) (a6 _)
              (div_nonneg (qF _) (qz n).le)
        _ =sL (D.record n).root*qy n/DN n:=by ring
    calc ‖Er‖=‖∑ n∈At,(D.α n*(D.weight n:𝕜))•
          (((qp n (D.r n):ℝ):𝕜)•∑ j∈early n,D.θ n j•q8 𝕜 S (D.entry n j).d)‖:=by
          rw [hEr]; simp only [map_sum,map_smul]
      _ ≤∑ n∈At,sL (D.record n).root*qy n/DN n:=
          (c4 _ _).trans (a0 zi)
      _ ≤(L:ℝ) ^ (-(20:ℝ)):=
          ym hL At (λn=>(D.record n).root)
            (λn hn=>⟨(hD.ib1 (wi hn)).isLabel,pQ n hn⟩)
            (λn hn=>⟨(hD.isRoot (wi hn)).isLabel,hD.root_lt (wi hn)⟩)
  ·
    have hQ :∀n,D.Q n=((qp n (D.r n):ℝ):𝕜)•∑ j∈late n,D.θ n j•(D.entry n j).d +
        ((qp n (D.r n):ℝ):𝕜)•∑ j∈early n,D.θ n j•(D.entry n j).d:=by
      intro n
      rw [← smul_add,sum_filter_add_sum_filter_not];rfl
    have hw:q0 𝕜 S w=q8 𝕜 S (∑ n∈At,(D.α n*(D.weight n:𝕜))•
        (((qp n (D.r n):ℝ):𝕜)•∑ j∈late n,D.θ n j•(D.entry n j).d)):=by
      rw [y1]; rfl
    have yJ:D.f=∑ n∈D.A with n≤ N,(D.α n*(D.weight n:𝕜))•D.Q n +
        ∑ n∈ta D N L,(D.α n*(D.weight n:𝕜))•D.Q n +
        ∑ n∈At,(D.α n*(D.weight n:𝕜))•D.Q n:=by
      rw [RADPart1.f,← sum_filter_add_sum_filter_not D.A (λn=>n≤ N),
        add_assoc,← a5 (D.A.filter λn=>¬ n≤ N)
          (λn=>n≤ L)]
      rfl
    rw [yJ,map_add,map_add,hw,hEr];simp only [hQ,smul_add,sum_add_distrib,map_add]
    abel
def zX (N:ℕ):Finset ys:=
 range (N+1)×ˢ (range N×ˢ univ)
def yz (D:RADPart1 𝕜) (t:ys):𝕜:=
 if t.1∈D.A ∧ t.2.1∈D.R t.1 then
  D.α t.1*(D.weight t.1:𝕜)*(qp t.1 (D.r t.1):𝕜)*D.θ t.1 t.2.1 *
   (D.entry t.1 t.2.1).coef t.2.2
 else 0
def w2 (D:RADPart1 𝕜) (J:LIPart1) (t:ys):qN 𝕜:=
 if (t.1∈D.A ∧ t.2.1∈D.R t.1) ∧ (D.entry t.1 t.2.1).coef t.2.2≠0 then
  (D.entry t.1 t.2.1).atom t.2.2
 else ⟨0,J,J⟩
def qY (D:RADPart1 𝕜) (J:LIPart1) (t:ys):↥(V 𝕜 S):=
 toV S (w2 D J t)
variable {S}
theorem u5 {D:RADPart1 𝕜} (hD:D.Valid S (V 𝕜 S)) {J:LIPart1}
  (hJ:S.t₀≤ J.lo) (t:ys):w2 D J t∈V 𝕜 S:=by
 unfold w2
 split_ifs with h
 ·exact (hD.entry_valid_of_mem h.1.1 h.1.2).atom_mem _ h.2
 ·exact kh (LIPart1.subset_refl _) hJ
theorem mU {D:RADPart1 𝕜} (hD:D.Valid S (V 𝕜 S)) {J:LIPart1}
  (hJ:S.t₀≤ J.lo) (t:ys):(qY S D J t).1=w2 D J t:=
 jb (u5 hD hJ t)
theorem p8 {D:RADPart1 𝕜} (hD:D.Valid S (V 𝕜 S)) {I J:LIPart1}
  (hIJ:D.Admissible S I J) (t:ys):(qY S D J t).1.J⊆J:=by
 have hJ:S.t₀≤ J.lo:=c8 hIJ.t₀_le hIJ.J_sub.1
 rw [mU hD hJ];unfold w2
 split_ifs with h
 ·exact hIJ.footprint_sub _ h.1.1 _ h.1.2 _ h.2
 ·exact LIPart1.subset_refl _
theorem wK {D:RADPart1 𝕜} {t:ys} (ht:t.1∈D.A ∧ t.2.1∈D.R t.1) :
  yz D t=D.α t.1*(D.weight t.1:𝕜)*(qp t.1 (D.r t.1):𝕜)*D.θ t.1 t.2.1 *
   (D.entry t.1 t.2.1).coef t.2.2:=
 ite_eq_leftPart1 ht
theorem zh {D:RADPart1 𝕜} {t:ys}
  (ht:¬ (t.1∈D.A ∧ t.2.1∈D.R t.1)):yz D t=0:=
 ite_eq_rightPart1 ht
theorem wo {D:RADPart1 𝕜} (hD:D.Valid S (V 𝕜 S)) {t:ys}
  (ht:t.1∈D.A ∧ t.2.1∈D.R t.1) :
  ‖yz D t‖=‖D.α t.1‖*D.weight t.1*qp t.1 (D.r t.1) *
   ‖(D.entry t.1 t.2.1).coef t.2.2‖:=by
 rw [wK ht,norm_mul,norm_mul,norm_mul,norm_mul,norm_ofReal,
  norm_ofReal,g1 (D.wn1 _),g1 (qj _ _),
  hD.norm_θ ht.1 ht.2,mul_one]
theorem wa {D:RADPart1 𝕜} (hD:D.Valid S (V 𝕜 S)) (n j:ℕ) :
    ∑ κ:Fin 2,‖yz D (n,j,κ)‖≤ if n∈D.A then sL (D.record n).root/DN n else 0:=by
  by_cases h:n∈D.A ∧ j∈D.R n
  · rw [ite_eq_leftPart1 h.1,Fin.sum_univ_two,wo hD (t:=(n,j,0)) h,
      wo hD (t:=(n,j,1)) h]
    have hc:=(hD.entry_valid_of_mem h.1 h.2).coef_norm
    have h0:0≤‖D.α n‖*D.weight n*qp n (D.r n):=
      a8 (a8 (a6 _) (D.wn1 n)) (qj _ _)
    calc _=‖D.α n‖*D.weight n*qp n (D.r n) *
          (‖(D.entry n j).coef 0‖+‖(D.entry n j).coef 1‖):=by simp only; ring
      _ ≤‖D.α n‖*D.weight n*qp n (D.r n)*1:=a1 hc h0
      _ ≤ _:=by rw [mul_one]; exact jv hD h.1
  · have :∀κ,yz D (n,j,κ)=0:=λκ=>zh h
    simp only [this,norm_zero,sum_const_zero]
    split_ifs
    · exact div_nonneg (qF _) (qz n).le
    · exact le_rfl
theorem jR {D:RADPart1 𝕜} (hD:D.Valid S (V 𝕜 S)) (t:ys) :
  ‖yz D t‖≤1:=by
 have h:=single_le_sum (f:=λκ=>‖yz D (t.1,t.2.1,κ)‖)
  (λ_ _=>a6 _) (mem_univ t.2.2)
 refine h.trans ((wa hD t.1 t.2.1).trans ?_)
 split_ifs with hn
 ·exact uj hD hn
 ·exact g2
theorem m2 {D:RADPart1 𝕜} (hD:D.Valid S (V 𝕜 S)) {J:LIPart1}
  (hJ:S.t₀≤ J.lo) (t:ys) :
  q0 𝕜 S (qY S D J t)=q8 𝕜 S (w2 D J t).f:=
 kw (u5 hD hJ t)
theorem vf {D:RADPart1 𝕜} (hD:D.Valid S (V 𝕜 S))
  {J:LIPart1} (hJ:S.t₀≤ J.lo) {t:ys} (ht:t.1∈D.A ∧ t.2.1∈D.R t.1) :
  yz D t•q0 𝕜 S (qY S D J t) =
   (D.α t.1*(D.weight t.1:𝕜)*(qp t.1 (D.r t.1):𝕜)*D.θ t.1 t.2.1 *
    (D.entry t.1 t.2.1).coef t.2.2)•q8 𝕜 S ((D.entry t.1 t.2.1).atom t.2.2).f:=by
 rw [wK ht]
 by_cases hc:(D.entry t.1 t.2.1).coef t.2.2=0
 ·rw [hc,mul_zero,w1,w1]
 ·rw [m2 hD hJ,w2,ite_eq_leftPart1 ⟨ht,hc⟩]
theorem zK {D:RADPart1 𝕜} {J:LIPart1} {t:ys}
  (ht:¬ (t.1∈D.A ∧ t.2.1∈D.R t.1)):yz D t•q0 𝕜 S (qY S D J t)=0:=by
 rw [zh ht,w1]
theorem m3 {D:RADPart1 𝕜} (hD:D.Valid S (V 𝕜 S)) {J:LIPart1}
    (hJ:S.t₀≤ J.lo) (N:ℕ) :
    q8 𝕜 S (∑ n∈D.A with n≤ N,(D.α n*(D.weight n:𝕜))•D.Q n) =
      ∑ t∈zX N,yz D t•q0 𝕜 S (qY S D J t):=by
  classical
  have hZ0 :∀n j κ,¬ (n∈D.A ∧ j∈D.R n)→
      yz D (n,j,κ)•q0 𝕜 S (qY S D J (n,j,κ))=0:=λn j κ h=>
    zK (t:=(n,j,κ)) h
  have tX :∀n∈D.A,q8 𝕜 S ((D.α n*(D.weight n:𝕜))•D.Q n) =
      ∑ j∈D.R n,∑ κ,yz D (n,j,κ)•q0 𝕜 S (qY S D J (n,j,κ)):=by
    intro n hn
    rw [RADPart1.Q,map_smul,map_smul,map_sum,smul_sum,smul_sum]
    refine a9 rfl λj hj=>?_
    rw [map_smul,EntryPart1.d,map_sum,smul_sum,smul_sum,smul_sum]
    refine a9 rfl λκ _=>?_
    rw [vf hD hJ (t:=(n,j,κ)) ⟨hn,hj⟩,map_smul,smul_smul,
      smul_smul,smul_smul]
  calc q8 𝕜 S (∑ n∈D.A with n≤ N,(D.α n*(D.weight n:𝕜))•D.Q n)
      = ∑ n∈D.A with n≤ N,∑ j∈D.R n,∑ κ,
          yz D (n,j,κ)•q0 𝕜 S (qY S D J (n,j,κ)):=by
        rw [map_sum]
        exact a9 rfl λn hn=>tX n (mem_filter.1 hn).1
    _ =∑ n∈D.A with n≤ N,∑ j∈range N,∑ κ,
          yz D (n,j,κ)•q0 𝕜 S (qY S D J (n,j,κ)):=by
        refine a9 rfl λn hn=>sum_subset ?_ ?_
        · obtain ⟨hnA,hnN⟩:=mem_filter.1 hn
          exact (hD.R_sub n hnA).trans (range_subset_range.2 hnN)
        · intro j _ hj
          exact sum_eq_zero λκ _=>hZ0 n j κ λh=>hj h.2
    _ =∑ n∈range (N+1),∑ j∈range N,∑ κ,
          yz D (n,j,κ)•q0 𝕜 S (qY S D J (n,j,κ)):=by
        refine sum_subset (λn hn=>mem_range.2
          (Nat.lt_succ_of_le (mem_filter.1 hn).2)) ?_
        intro n hn hn'
        refine sum_eq_zero λj _=>sum_eq_zero λκ _=>hZ0 n j κ λh=>?_
        exact hn' (mem_filter.2 ⟨h.1,Nat.le_of_lt_succ (mem_range.1 hn)⟩)
    _ =∑ t∈zX N,yz D t•q0 𝕜 S (qY S D J t):=by
        rw [zX,sum_product]
        exact a9 rfl λn _=>(sum_product (range N) univ
          λp:ℕ×Fin 2=>yz D (n,p)•q0 𝕜 S (qY S D J (n,p))).symm
theorem wT {D:RADPart1 𝕜} (hD:D.Valid S (V 𝕜 S))
    {J:LIPart1} (P:Finset ys) (B:ℕ)
    (hP :∀t∈P,yz D t≠0→(w2 D J t).I.lo≤ B ∧ B≤(w2 D J t).I.hi) :
    ∑ t∈P,‖yz D t‖≤ qK:=by
  classical
  set P':=P.filter λt=>yz D t≠0 with hP'
  have tG :∀t∈P',(t.1∈D.A ∧ t.2.1∈D.R t.1) ∧ (D.entry t.1 t.2.1).coef t.2.2≠0:=by
    intro t ht
    have hne:=(mem_filter.1 ht).2
    by_cases ha:t.1∈D.A ∧ t.2.1∈D.R t.1
    · refine ⟨ha,λhc=>hne ?_⟩
      rw [wK ha,hc,mul_zero]
    · exact absurd (zh ha) hne
  have pe :∀t∈P',(D.entry t.1 t.2.1).I.lo≤ B ∧ B≤(D.entry t.1 t.2.1).I.hi:=by
    intro t ht
    obtain ⟨ha,hc⟩:=tG t ht
    have h:=hP t (mem_filter.1 ht).1 (mem_filter.1 ht).2
    rw [w2,ite_eq_leftPart1 ⟨ha,hc⟩] at h
    have kD:=(hD.entry_valid_of_mem ha.1 ha.2).atom_I _ hc
    rw [LIPart1.subset_def] at kD;omega
  have bD :∀t∈P',∀t' ∈P',t.1=t'.1→t.2.1=t'.2.1:=by
    intro t ht t' ht' h
    obtain ⟨ha,-⟩:=tG t ht
    obtain ⟨ha',-⟩:=tG t' ht'
    have m:=pe t ht
    have m':=pe t' ht'
    rw [h] at m ha
    by_contra hne
    have hj:=mem_range.1 (hD.R_sub _ ha'.1 ha.2)
    have hj':=mem_range.1 (hD.R_sub _ ha'.1 ha'.2)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have:=hD.precedes ha'.1 hlt hj'
      unfold LIPart1.Precedes at this;omega
    · have:=hD.precedes ha'.1 hlt hj
      unfold LIPart1.Precedes at this;omega
  have h1:∑ t∈P,‖yz D t‖=∑ t∈P',‖yz D t‖:=
    (sum_filter_of_ne (p:=λt=>yz D t≠0) λt _ h h0=>
      h (by rw [h0,norm_zero])).symm
  have hA:P'.image Prod.fst⊆D.A:=λn hn=>by
    obtain ⟨t,ht,rfl⟩:=mem_image.1 hn
    exact (tG t ht).1.1
  rw [h1,← sum_fiberwise_of_maps_to (g:=Prod.fst) (t:=P'.image Prod.fst)
    λt ht=>mem_image_of_mem _ ht]
  calc ∑ n∈P'.image Prod.fst,∑ t∈P' with t.1=n,‖yz D t‖
      ≤∑ n∈P'.image Prod.fst,sL (D.record n).root/DN n:=by
        refine a0 λn hn=>?_
        obtain ⟨t₁,ht₁,rfl⟩:=mem_image.1 hn
        have kD:P'.filter (λt=>t.1=t₁.1)⊆
            univ.image λκ:Fin 2=>(t₁.1,t₁.2.1,κ):=by
          intro t ht
          obtain ⟨htP,hteq⟩:=mem_filter.1 ht
          have hj:=bD t htP t₁ ht₁ hteq
          exact mem_image.2 ⟨t.2.2,mem_univ _,by rw [← hteq,← hj]⟩
        calc ∑ t∈P' with t.1=t₁.1,‖yz D t‖
            ≤∑ t∈univ.image (λκ:Fin 2=>(t₁.1,t₁.2.1,κ)),‖yz D t‖:=
              a3 kD λ_ _ _=>a6 _
          _ =∑ κ:Fin 2,‖yz D (t₁.1,t₁.2.1,κ)‖:=
              sum_image λκ _ κ' _ h=>by
                simp only [Prod.mk.injEq,true_and] at h
                exact h
          _ ≤ sL (D.record t₁.1).root/DN t₁.1:=by
              have:=wa hD t₁.1 t₁.2.1
              rwa [ite_eq_leftPart1 (tG t₁ ht₁).1.1] at this
    _ ≤ qK:=yG _ _ (λn hn=>(hD.ib1 (hA hn)).isLabel)
        λn hn=>⟨(hD.isRoot (hA hn)).isLabel,hD.root_lt (hA hn)⟩
end EscapePart1
end NAPart1.CN
end
section
open Filter Topology
namespace NAPart1.CN
namespace EscapePart1
variable {𝕜:Type*} [RCLike 𝕜] (S:Setup)
def wy (c:ℕ→𝕜) (a:ℕ→↥(V 𝕜 S)):Prop:=
 (∃cl:𝕜,Tendsto c atTop (𝓝 cl)) ∧
  (qX S a ∨ (∃y∈yj S,Tendsto (λi=>q0 𝕜 S (a i)) atTop (𝓝 y)) ∨
   ∃B:ℕ,(∀i,(a i).1.I.lo≤ B) ∧ Tendsto (λi=>(a i).1.I.hi) atTop atTop)
variable {S}
theorem wy.comp {c:ℕ→𝕜} {a:ℕ→↥(V 𝕜 S)} (h:wy S c a) {ψ:ℕ→ℕ}
  (hψ:g7 ψ):wy S (c ∘ ψ) (a ∘ ψ):=by
 obtain ⟨⟨cl,hcl⟩,h | ⟨y,hy,vX⟩ | ⟨B,hB,hhi⟩⟩:=h
 ·exact ⟨⟨cl,hcl.comp hψ.tendsto_atTop⟩,Or.inl (h.comp hψ.tendsto_atTop)⟩
 ·exact ⟨⟨cl,hcl.comp hψ.tendsto_atTop⟩,Or.inr (Or.inl ⟨y,hy,vX.comp hψ.tendsto_atTop⟩)⟩
 ·exact ⟨⟨cl,hcl.comp hψ.tendsto_atTop⟩,
   Or.inr (Or.inr ⟨B,λi=>hB (ψ i),hhi.comp hψ.tendsto_atTop⟩)⟩
variable (S)
theorem vv (c:ℕ→𝕜) (hc :∀i,‖c i‖≤1) (a:ℕ→↥(V 𝕜 S)) :
  ∃ψ:ℕ→ℕ,g7 ψ ∧ wy S (c ∘ ψ) (a ∘ ψ):=by
 obtain ⟨cl,-,ψ₁,hψ₁,hcl⟩:=(isCompact_closedBall (0:𝕜) 1).tendsto_subseq
  (x:=c) λi=>by rw [Metric.mem_closedBall,dist_zero_right]; exact hc i
 obtain ⟨ψ₂,hψ₂,hlo | hlo⟩:=ya λi=>(a (ψ₁ i)).1.I.lo
 ·obtain ⟨B,hB⟩:=hlo
  obtain ⟨ψ₃,hψ₃,hhi | hhi⟩:=ya λi=>(a (ψ₁ (ψ₂ i))).1.I.hi
  ·obtain ⟨H,hH⟩:=hhi
   obtain ⟨ψ₄,hψ₄,y,hy,vX⟩:=yC
    (a:=λi=>a (ψ₁ (ψ₂ (ψ₃ i)))) (N:=q5 S.t₀ (H+1))
    λi j hj=>zO S (a (ψ₁ (ψ₂ (ψ₃ i)))).2 (hH i) hj
   exact ⟨ψ₁ ∘ ψ₂ ∘ ψ₃ ∘ ψ₄,hψ₁.comp (hψ₂.comp (hψ₃.comp hψ₄)),
    ⟨cl,hcl.comp (hψ₂.comp (hψ₃.comp hψ₄)).tendsto_atTop⟩,Or.inr (Or.inl ⟨y,hy,vX⟩)⟩
  ·exact ⟨ψ₁ ∘ ψ₂ ∘ ψ₃,hψ₁.comp (hψ₂.comp hψ₃),
    ⟨cl,hcl.comp (hψ₂.comp hψ₃).tendsto_atTop⟩,
    Or.inr (Or.inr ⟨B,λi=>hB (ψ₃ i),hhi⟩)⟩
 ·exact ⟨ψ₁ ∘ ψ₂,hψ₁.comp hψ₂,⟨cl,hcl.comp hψ₂.tendsto_atTop⟩,Or.inl hlo⟩
theorem k9 (u:ℕ→↥(V 𝕜 S)) (D:ℕ→RADPart1 𝕜)
    (hD :∀i,(D i).Valid S (V 𝕜 S)) (hf :∀i,(u i).1.f=(D i).f)
    (hadm :∀i,(D i).Admissible S (u i).1.I (u i).1.J) {N:ℕ} {σ:ℕ→ℕ}
    (hσ:Tendsto σ atTop atTop) {ε δ:ℝ} (hε:0 < ε) (hδε:δ ^ (3/4:ℝ)≤ε/2)
    (hmass :∀i,∑ n∈ta (D i) N (label S.t₀ (σ i)),‖(D i).α n‖ ^ (4/3:ℝ)≤δ)
    (hcls :∀t∈zX N,wy S (λi=>yz (D i) t)
      (λi=>qY S (D i) (u i).1.J t)) :
    zV S u ε:=by
  classical
  have hJ :∀i,S.t₀≤(u i).1.J.lo:=λi=>c8 (hadm i).t₀_le (hadm i).J_sub.1
  set T:=zX N with hT
  obtain ⟨Tesc,Tfd,Tun,hesc_mem,hfd_mem,hun_mem,yJ⟩ :∃Tesc Tfd Tun:Finset ys,
      (∀t∈Tesc,t∈T ∧ qX S λi=>qY S (D i) (u i).1.J t) ∧
      (∀t∈Tfd,t∈T ∧∃y∈yj S,
        Tendsto (λi=>q0 𝕜 S (qY S (D i) (u i).1.J t)) atTop (𝓝 y)) ∧
      (∀t∈Tun,t∈T ∧ (¬ qX S λi=>qY S (D i) (u i).1.J t) ∧
        ¬∃y∈yj S,
          Tendsto (λi=>q0 𝕜 S (qY S (D i) (u i).1.J t)) atTop (𝓝 y)) ∧
      ∀F:ys→c9 𝕜 (SP 𝕜 S),
        ∑ t∈T,F t=∑ t∈Tesc,F t+∑ t∈Tfd,F t+∑ t∈Tun,F t:=by
    refine ⟨T.filter λt=>qX S λi=>qY S (D i) (u i).1.J t,
      (T.filter λt=>¬ qX S λi=>qY S (D i) (u i).1.J t).filter λt=>
        ∃y∈yj S,
          Tendsto (λi=>q0 𝕜 S (qY S (D i) (u i).1.J t)) atTop (𝓝 y),
      (T.filter λt=>¬ qX S λi=>qY S (D i) (u i).1.J t).filter λt=>
        ¬∃y∈yj S,
          Tendsto (λi=>q0 𝕜 S (qY S (D i) (u i).1.J t)) atTop (𝓝 y),
      λt ht=>mem_filter.1 ht,λt ht=>?_,λt ht=>?_,λF=>?_⟩
    · obtain ⟨ht1,ht2⟩:=mem_filter.1 ht
      exact ⟨(mem_filter.1 ht1).1,ht2⟩
    · obtain ⟨ht1,ht2⟩:=mem_filter.1 ht
      exact ⟨(mem_filter.1 ht1).1,(mem_filter.1 ht1).2,ht2⟩
    · rw [← sum_filter_add_sum_filter_not T
        (λt=>qX S λi=>qY S (D i) (u i).1.J t),add_assoc,
        ← a5
          (T.filter λt=>¬ qX S λi=>qY S (D i) (u i).1.J t)
          (λt=>∃y∈yj S,
            Tendsto (λi=>q0 𝕜 S (qY S (D i) (u i).1.J t)) atTop (𝓝 y))]
  have hcl :∀t,∃cl:𝕜,t∈T→Tendsto (λi=>yz (D i) t) atTop (𝓝 cl):=λt=>by
    by_cases ht:t∈T
    · obtain ⟨cl,hcl⟩:=(hcls t ht).1
      exact ⟨cl,λ_=>hcl⟩
    · exact ⟨0,λh=>absurd h ht⟩
  choose cl hcl using hcl
  have hyl :∀t,∃y:c9 𝕜 (SP 𝕜 S),t∈Tfd→y∈yj S ∧
      Tendsto (λi=>q0 𝕜 S (qY S (D i) (u i).1.J t)) atTop (𝓝 y):=λt=>by
    by_cases ht:t∈Tfd
    · obtain ⟨y,hy,vX⟩:=(hfd_mem t ht).2
      exact ⟨y,λ_=>⟨hy,vX⟩⟩
    · exact ⟨0,λh=>absurd h ht⟩
  choose yl hyl using hyl
  have hBt :∀t,∃B:ℕ,t∈Tun→(∀i,(qY S (D i) (u i).1.J t).1.I.lo≤ B) ∧
      Tendsto (λi=>(qY S (D i) (u i).1.J t).1.I.hi) atTop atTop:=λt=>by
    by_cases ht:t∈Tun
    · obtain ⟨htT,hnesc,hnfd⟩:=hun_mem t ht
      rcases (hcls t htT).2 with h | h | h
      · exact absurd h hnesc
      · exact absurd h hnfd
      · obtain ⟨B,hB⟩:=h
        exact ⟨B,λ_=>hB⟩
    · exact ⟨0,λh=>absurd h ht⟩
  choose Bt hBt using hBt
  choose w hw Mid Er hMid hEr hid using λi=>
    mA S (hD i) (hadm i) N (mn S.t₀ (σ i))
  have bE:qX S w:=
    tendsto_atTop_mono (λi=>(jh S.t₀ (σ i)).trans_eq (hw i).symm) hσ
  refine ⟨∑ t∈Tfd,cl t•yl t,
    Submodule.sum_mem _ λt ht=>Submodule.smul_mem _ _ (hyl t ht).1,
    λi=>q0 𝕜 S (w i)+∑ t∈Tesc,cl t•q0 𝕜 S (qY S (D i) (u i).1.J t),
    (EscCombPart1.atom bE).add (EscCombPart1.sum Tesc
      (E:=λt i=>cl t•q0 𝕜 S (qY S (D i) (u i).1.J t))
      λt ht=>(EscCombPart1.atom (hesc_mem t ht).2).const_smul (cl t)),
    ∅,Tun,0,cl,λ_=>u,λt i=>qY S (D i) (u i).1.J t,by simp,?_,?_⟩
  ·
    have hev :∀ᶠ i in atTop,∀t∈Tun,Tun.sup Bt≤(qY S (D i) (u i).1.J t).1.I.hi:=
      (Filter.eventually_all_finset Tun).2 λt ht=>
        ((hBt t ht).2).eventually_ge_atTop (Tun.sup Bt)
    have vX:Tendsto (λi=>∑ t∈Tun,‖yz (D i) t‖) atTop
        (𝓝 (∑ t∈Tun,‖cl t‖)):=
      tendsto_finsetSum _ λt ht=>(hcl t (hun_mem t ht).1).norm
    refine le_of_tendsto vX ?_
    filter_upwards [hev] with i hi
    refine wT (hD i) (J:=(u i).1.J) Tun (Tun.sup Bt) λt ht _=>?_
    rw [← mU (hD i) (hJ i) t]
    exact ⟨((hBt t ht).1 i).trans (le_sup ht),hi t ht⟩
  ·
    have uU:Tendsto (λi=>∑ t∈T,‖yz (D i) t-cl t‖ +
        ∑ t∈Tfd,‖cl t‖*‖q0 𝕜 S (qY S (D i) (u i).1.J t)-yl t‖ +
        ((label S.t₀ (σ i):ℕ):ℝ) ^ (-(20:ℝ))) atTop (𝓝 0):=by
      have h1:Tendsto (λi=>∑ t∈T,‖yz (D i) t-cl t‖) atTop (𝓝 0):=by
        have:=tendsto_finsetSum T λt ht=>((hcl t ht).sub_const (cl t)).norm
        simpa using this
      have h2:Tendsto (λi=>∑ t∈Tfd,
          ‖cl t‖*‖q0 𝕜 S (qY S (D i) (u i).1.J t)-yl t‖) atTop (𝓝 0):=by
        have:=tendsto_finsetSum Tfd λt ht=>
          (((hyl t ht).2.sub_const (yl t)).norm.const_mul ‖cl t‖)
        simpa using this
      have h3:Tendsto (λi=>((label S.t₀ (σ i):ℕ):ℝ) ^ (-(20:ℝ))) atTop (𝓝 0):=by
        have hL:Tendsto (λi=>((label S.t₀ (σ i):ℕ):ℝ)) atTop atTop:=
          tendsto_natCast_atTop_atTop.comp
            (tendsto_atTop_mono (λi=>(yg S.t₀).id_le (σ i)) hσ)
        exact (tendsto_rpow_neg_atTop (by norm_num:(0:ℝ) < 20)).comp hL
      simpa using (h1.add h2).add h3
    filter_upwards [uU.eventually (gt_mem_nhds (half_pos hε))] with i hi
    refine ⟨by simp,by simp,λt _=>p8 (hD i) (hadm i) t,?_⟩
    simp only [sum_empty,smul_zero,zero_add]
    have hu:q0 𝕜 S (u i)=∑ t∈T,yz (D i) t•
        q0 𝕜 S (qY S (D i) (u i).1.J t)+Mid i+Er i+q0 𝕜 S (w i):=by
      rw [y1,hf i,hid i,m3 (hD i) (hJ i) N]
    have hs:=yJ λt=>cl t•q0 𝕜 S (qY S (D i) (u i).1.J t)
    have pd:∑ t∈T,yz (D i) t•q0 𝕜 S (qY S (D i) (u i).1.J t) -
        ∑ t∈T,cl t•q0 𝕜 S (qY S (D i) (u i).1.J t) =
        ∑ t∈T,(yz (D i) t-cl t)•q0 𝕜 S (qY S (D i) (u i).1.J t):=by
      rw [← sum_sub_distrib]
      exact a9 rfl λt _=>(mz S _ _ _).symm
    have hfd:∑ t∈Tfd,cl t•q0 𝕜 S (qY S (D i) (u i).1.J t) -
        ∑ t∈Tfd,cl t•yl t =
        ∑ t∈Tfd,cl t•(q0 𝕜 S (qY S (D i) (u i).1.J t)-yl t):=by
      rw [← sum_sub_distrib]
      exact a9 rfl λt _=>(smul_sub _ _ _).symm
    have key:q0 𝕜 S (u i)-∑ t∈Tfd,cl t•yl t -
        (q0 𝕜 S (w i)+∑ t∈Tesc,cl t•q0 𝕜 S (qY S (D i) (u i).1.J t)) -
        ∑ t∈Tun,cl t•q0 𝕜 S (qY S (D i) (u i).1.J t) =
        ∑ t∈T,(yz (D i) t-cl t)•q0 𝕜 S (qY S (D i) (u i).1.J t) +
          ∑ t∈Tfd,cl t•(q0 𝕜 S (qY S (D i) (u i).1.J t)-yl t)+Mid i+Er i:=by
      rw [← pd,← hfd,hu,hs]
      abel
    have hA:‖∑ t∈T,(yz (D i) t-cl t)•q0 𝕜 S (qY S (D i) (u i).1.J t)‖≤
        ∑ t∈T,‖yz (D i) t-cl t‖:=
      (c4 _ _).trans (a0 λt _=>by
        rw [norm_smul]
        exact mul_le_of_le_one_right (a6 _) (yh _))
    have hB:‖∑ t∈Tfd,cl t•(q0 𝕜 S (qY S (D i) (u i).1.J t)-yl t)‖≤
        ∑ t∈Tfd,‖cl t‖*‖q0 𝕜 S (qY S (D i) (u i).1.J t)-yl t‖:=
      (c4 _ _).trans (le_of_eq (a9 rfl λt _=>norm_smul _ _))
    have hM:‖Mid i‖≤ε/2:=
      (hMid i).trans ((c2 (c0 λ_ _=>
        a7 (a6 _) _) (hmass i) (by norm_num)).trans hδε)
    rw [key]
    calc _≤‖∑ t∈T,(yz (D i) t-cl t)•q0 𝕜 S (qY S (D i) (u i).1.J t)‖ +
          ‖∑ t∈Tfd,cl t•(q0 𝕜 S (qY S (D i) (u i).1.J t)-yl t)‖ +
          ‖Mid i‖+‖Er i‖:=
          (c6 _ _).trans (c5 norm_add₃_le le_rfl)
      _ ≤ε:=by linarith [hEr i]
theorem vw (u:ℕ→↥(V 𝕜 S))
  (hu :∀i,(u i).1∈qW S (V 𝕜 S)) {ε:ℝ} (hε:0 < ε) :
  ∃ψ:ℕ→ℕ,g7 ψ ∧ zV S (u ∘ ψ) ε:=by
 classical
 choose D hD hf hadm using hu
 set δ:=(ε/2) ^ (4/3:ℝ) with hδdef
 have hδ:0 < δ:=rpow_pos_of_pos (half_pos hε) _
 have hδε:δ ^ (3/4:ℝ)≤ε/2:=by
  rw [hδdef,← rpow_mul (half_pos hε).le];norm_num
 set μ:ℕ→ℕ→ℝ:=λi m=>
  ∑ n∈(D i).A with n≤ label S.t₀ m,‖(D i).α n‖ ^ (4/3:ℝ) with hμ
 have hμ0 :∀i m,0≤μ i m:=λi m=>
  c0 λ_ _=>a7 (a6 _) _
 have hμ1 :∀i m,μ i m≤1:=λi m=>
  c8 (a3 (c1 _ _)
   λ_ _ _=>a7 (a6 _) _) (hD i).α_norm
 obtain ⟨ψ₁,hψ₁,m₀,σ,hσ,hσm,hmass⟩:=v5 hμ0 hμ1 hδ
 have tA :∀i,∑ n∈ta (D (ψ₁ i)) (label S.t₀ m₀) (label S.t₀ (σ i)),
   ‖(D (ψ₁ i)).α n‖ ^ (4/3:ℝ)≤δ:=by
  intro i
  have hle:label S.t₀ m₀≤ label S.t₀ (σ i):=(yg S.t₀).monotone (hσm i)
  have yJ:μ (ψ₁ i) (σ i)=μ (ψ₁ i) m₀+∑ n∈ta (D (ψ₁ i)) (label S.t₀ m₀)
    (label S.t₀ (σ i)),‖(D (ψ₁ i)).α n‖ ^ (4/3:ℝ):=by
   simp only [hμ,ta];rw [← sum_filter_add_sum_filter_not
    ((D (ψ₁ i)).A.filter λn=>n≤ label S.t₀ (σ i)) (λn=>n≤ label S.t₀ m₀),
    filter_filter,filter_filter,filter_filter]
   congr 1
   ·exact a9 (filter_congr λn _=>
     ⟨λh=>h.2,λh=>⟨h.trans hle,h⟩⟩) λ_ _=>rfl
   ·exact a9 (filter_congr λn _=>
     ⟨λh=>⟨h.2,h.1⟩,λh=>⟨h.2,h.1⟩⟩) λ_ _=>rfl
  have:=hmass i
  linarith
 obtain ⟨ψ₂,hψ₂,hcls⟩:=yy (zX (label S.t₀ m₀))
  (λt φ=>wy S (λi=>yz (D (ψ₁ (φ i))) t)
   (λi=>qY S (D (ψ₁ (φ i))) (u (ψ₁ (φ i))).1.J t))
  (λt _ φ ψ hψ h=>h.comp hψ)
  (λt _ φ=>vv S (λi=>yz (D (ψ₁ (φ i))) t)
   (λi=>jR (hD _) t) λi=>qY S (D (ψ₁ (φ i))) (u (ψ₁ (φ i))).1.J t)
  id
 refine ⟨ψ₁ ∘ ψ₂,hψ₁.comp hψ₂,?_⟩
 exact k9 S (u ∘ ψ₁ ∘ ψ₂) (λi=>D (ψ₁ (ψ₂ i))) (λi=>hD _)
  (λi=>hf _) (λi=>hadm _) (σ:=λi=>σ (ψ₂ i)) (hσ.comp hψ₂.tendsto_atTop) hε hδε
  (λi=>tA (ψ₂ i)) λt ht=>hcls t ht
end EscapePart1
end NAPart1.CN
end
section
open Filter Topology
namespace NAPart1.CN
namespace EscapePart1
variable {𝕜:Type*} [RCLike 𝕜] (S:Setup)
theorem p9 (u:ℕ→↥(V 𝕜 S)) {ε:ℝ} (hε:0 < ε) :
  ∃ψ:ℕ→ℕ,g7 ψ ∧ zV S (u ∘ ψ) ε:=by
 obtain ⟨ψ₁,hψ₁,h | h | h⟩:=ju S u
 ·obtain ⟨ψ₂,hψ₂,h2⟩:=vc S (u ∘ ψ₁) h hε
  exact ⟨ψ₁ ∘ ψ₂,hψ₁.comp hψ₂,h2⟩
 ·obtain ⟨ψ₂,hψ₂,h2⟩:=vw S (u ∘ ψ₁) h hε
  exact ⟨ψ₁ ∘ ψ₂,hψ₁.comp hψ₂,h2⟩
 ·obtain ⟨ψ₂,hψ₂,h2⟩:=vM S (u ∘ ψ₁) h hε
  exact ⟨ψ₁ ∘ ψ₂,hψ₁.comp hψ₂,h2⟩
def md (k:ℕ) (u:ℕ→↥(V 𝕜 S)) (ε:ℝ):Prop:=
 ∃y∈yj S,∃E R:ℕ→c9 𝕜 (SP 𝕜 S),EscCombPart1 S E ∧
  (∀ᶠ i in atTop,Rem S k (R i) (u i).1.J) ∧
  ∀ᶠ i in atTop,‖q0 𝕜 S (u i)-y-E i-R i‖≤ε
variable {S}
theorem md.comp {k:ℕ} {u:ℕ→↥(V 𝕜 S)} {ε:ℝ} (h:md S k u ε) {χ:ℕ→ℕ}
  (hχ:Tendsto χ atTop atTop):md S k (u ∘ χ) ε:=by
 obtain ⟨y,hy,E,R,hE,hR,hn⟩:=h
 exact ⟨y,hy,E ∘ χ,R ∘ χ,hE.comp hχ,hχ.eventually hR,hχ.eventually hn⟩
theorem norm_le_one_of_sum_rpow_le_one {ι:Type*} {s:Finset ι} {α:ι→𝕜}
  (h:∑ l∈s,‖α l‖ ^ qg≤1) {l:ι} (hl:l∈s):‖α l‖≤1:=by
 have h1:‖α l‖ ^ qg≤1:=
  (single_le_sum (f:=λl=>‖α l‖ ^ qg)
   (λl _=>a7 (a6 _) _) hl).trans h
 by_contra hc
 push Not at hc
 exact absurd h1 (not_le.2 (one_lt_rpow hc zr))
variable (S)
theorem mB (k:ℕ) :∀(u:ℕ→↥(V 𝕜 S)) {ε:ℝ},0 < ε→
    ∃ψ:ℕ→ℕ,g7 ψ ∧ md S k (u ∘ ψ) ε:=by
  classical
  induction k with
  | zero=>
    intro u ε hε
    refine ⟨id,strictMono_id,0,zero_mem _,λ_=>0,λi=>q0 𝕜 S (u i),
      EscCombPart1.zero,Eventually.of_forall λi=>⟨u i,LIPart1.subset_refl _,rfl⟩,
      Eventually.of_forall λi=>?_⟩
    simp [hε.le]
  | succ k ih=>
    intro u ε hε
    obtain ⟨ψ₀,hψ₀,y₀,hy₀,E₀,hE₀,L,C,α,γ,ul,uc,hα,hγ,bv⟩:=
      p9 S u (half_pos hε)
    set n:ℝ:=(L.card:ℝ)+C.card with hn
    have hn0:0≤ n:=by positivity
    set ε':ℝ:=ε/(2*(n+1)) with hε'
    have hε'pos:0 < ε':=by positivity
    have hnε':n*ε' ≤ε/2:=by
      calc n*ε' ≤(n+1)*ε':=a2 (by linarith) hε'pos.le
        _ =ε/2:=by rw [hε']; field_simp
    obtain ⟨ψ₁,hψ₁,hL⟩:=yy L
      (λl φ=>md S k (λi=>ul l (φ i)) ε')
      (λl _ φ ψ hψ h=>h.comp hψ.tendsto_atTop)
      (λl _ φ=>ih (λi=>ul l (φ i)) hε'pos) id
    obtain ⟨ψ₂,hψ₂,hC⟩:=yy C
      (λc φ=>md S k (λi=>uc c (φ i)) ε')
      (λc _ φ ψ hψ h=>h.comp hψ.tendsto_atTop)
      (λc _ φ=>ih (λi=>uc c (φ i)) hε'pos) ψ₁
    have hLc :∀l,∃(yl:c9 𝕜 (SP 𝕜 S)) (El Rl:ℕ→c9 𝕜 (SP 𝕜 S)),
        l∈L→yl∈yj S ∧ EscCombPart1 S El ∧
          (∀ᶠ i in atTop,Rem S k (Rl i) (ul l (ψ₁ (ψ₂ i))).1.J) ∧
          ∀ᶠ i in atTop,‖q0 𝕜 S (ul l (ψ₁ (ψ₂ i)))-yl-El i-Rl i‖≤ε':=by
      intro l
      by_cases hl:l∈L
      · obtain ⟨y,hy,E,R,hE,hR,vR⟩:=(hL l hl).comp hψ₂.tendsto_atTop
        exact ⟨y,E,R,λ_=>⟨hy,hE,hR,vR⟩⟩
      · exact ⟨0,0,0,λh=>absurd h hl⟩
    choose yl El Rl hLc using hLc
    have hCc :∀c,∃(yc:c9 𝕜 (SP 𝕜 S)) (Ec Rc:ℕ→c9 𝕜 (SP 𝕜 S)),
        c∈C→yc∈yj S ∧ EscCombPart1 S Ec ∧
          (∀ᶠ i in atTop,Rem S k (Rc i) (uc c (ψ₁ (ψ₂ i))).1.J) ∧
          ∀ᶠ i in atTop,‖q0 𝕜 S (uc c (ψ₁ (ψ₂ i)))-yc-Ec i-Rc i‖≤ε':=by
      intro c
      by_cases hc:c∈C
      · obtain ⟨y,hy,E,R,hE,hR,vR⟩:=hC c hc
        exact ⟨y,E,R,λ_=>⟨hy,hE,hR,vR⟩⟩
      · exact ⟨0,0,0,λh=>absurd h hc⟩
    choose yc Ec Rc hCc using hCc
    have hχ:Tendsto (ψ₁ ∘ ψ₂) atTop atTop:=(hψ₁.comp hψ₂).tendsto_atTop
    have hstep':=hχ.eventually bv
    refine ⟨ψ₀ ∘ (ψ₁ ∘ ψ₂),hψ₀.comp (hψ₁.comp hψ₂),
      y₀+((q3:ℝ):𝕜)•∑ l∈L,α l•yl l+∑ c∈C,γ c•yc c,
      add_mem (add_mem hy₀ (Submodule.smul_mem _ _ (Submodule.sum_mem _ λl hl=>
        Submodule.smul_mem _ _ (hLc l hl).1))) (Submodule.sum_mem _ λc hc=>
          Submodule.smul_mem _ _ (hCc c hc).1),
      λi=>E₀ (ψ₁ (ψ₂ i))+((q3:ℝ):𝕜)•∑ l∈L,α l•El l i +
        ∑ c∈C,γ c•Ec c i,
      λi=>((q3:ℝ):𝕜)•∑ l∈L,α l•Rl l i+∑ c∈C,γ c•Rc c i,
      ((hE₀.comp hχ).add ((EscCombPart1.sum L (E:=λl i=>α l•El l i) λl hl=>
        (hLc l hl).2.1.const_smul (α l)).const_smul ((q3:ℝ):𝕜))).add
        (EscCombPart1.sum C (E:=λc i=>γ c•Ec c i) λc hc=>
          (hCc c hc).2.1.const_smul (γ c)),?_,?_⟩
    ·
      have hRL :∀ᶠ i in atTop,∀l∈L,Rem S k (Rl l i) (ul l (ψ₁ (ψ₂ i))).1.J:=
        (eventually_all_finset L).2 λl hl=>(hLc l hl).2.2.1
      have hRC :∀ᶠ i in atTop,∀c∈C,Rem S k (Rc c i) (uc c (ψ₁ (ψ₂ i))).1.J:=
        (eventually_all_finset C).2 λc hc=>(hCc c hc).2.2.1
      filter_upwards [hstep',hRL,hRC] with i hs hl hc
      obtain ⟨hsubL,je,hsubC,-⟩:=hs
      simp only [Rem]
      exact ⟨L,C,α,γ,λl=>Rl l i,λc=>Rc c i,λl=>(ul l (ψ₁ (ψ₂ i))).1.J,
        λc=>(uc c (ψ₁ (ψ₂ i))).1.J,λl hl'=>⟨hl l hl',hsubL l hl'⟩,je,hα,
        λc hc'=>⟨hc c hc',hsubC c hc'⟩,hγ,rfl⟩
    ·
      have hNL :∀ᶠ i in atTop,∀l∈L,
          ‖q0 𝕜 S (ul l (ψ₁ (ψ₂ i)))-yl l-El l i-Rl l i‖≤ε':=
        (eventually_all_finset L).2 λl hl=>(hLc l hl).2.2.2
      have hNC :∀ᶠ i in atTop,∀c∈C,
          ‖q0 𝕜 S (uc c (ψ₁ (ψ₂ i)))-yc c-Ec c i-Rc c i‖≤ε':=
        (eventually_all_finset C).2 λc hc=>(hCc c hc).2.2.2
      filter_upwards [hstep',hNL,hNC] with i hs hl hc
      obtain ⟨-,-,-,u8⟩:=hs
      have key:q0 𝕜 S (u (ψ₀ (ψ₁ (ψ₂ i)))) -
          (y₀+((q3:ℝ):𝕜)•∑ l∈L,α l•yl l+∑ c∈C,γ c•yc c) -
          (E₀ (ψ₁ (ψ₂ i))+((q3:ℝ):𝕜)•∑ l∈L,α l•El l i +
            ∑ c∈C,γ c•Ec c i) -
          (((q3:ℝ):𝕜)•∑ l∈L,α l•Rl l i+∑ c∈C,γ c•Rc c i) =
          (q0 𝕜 S (u (ψ₀ (ψ₁ (ψ₂ i))))-y₀-E₀ (ψ₁ (ψ₂ i)) -
            (((q3:ℝ):𝕜)•∑ l∈L,α l•q0 𝕜 S (ul l (ψ₁ (ψ₂ i))) +
              ∑ c∈C,γ c•q0 𝕜 S (uc c (ψ₁ (ψ₂ i))))) +
          ((q3:ℝ):𝕜)•∑ l∈L,
            α l•(q0 𝕜 S (ul l (ψ₁ (ψ₂ i)))-yl l-El l i-Rl l i) +
          ∑ c∈C,γ c•(q0 𝕜 S (uc c (ψ₁ (ψ₂ i)))-yc c-Ec c i-Rc c i):=by
        simp only [smul_sub,sum_sub_distrib]
        abel
      have hLb:‖((q3:ℝ):𝕜)•∑ l∈L,
          α l•(q0 𝕜 S (ul l (ψ₁ (ψ₂ i)))-yl l-El l i-Rl l i)‖≤ L.card*ε':=by
        rw [norm_smul,norm_ofReal,abs_of_pos q9]
        refine (mul_le_of_le_one_left (a6 _) mL.le).trans
          ((c4 _ _).trans ?_)
        calc ∑ l∈L,‖α l•(q0 𝕜 S (ul l (ψ₁ (ψ₂ i)))-yl l-El l i-Rl l i)‖
            ≤∑ l∈L,ε':=a0 λl hl'=>by
              rw [norm_smul]
              exact (c3 (norm_le_one_of_sum_rpow_le_one hα hl') (hl l hl')
                (a6 _) g2).trans_eq (one_mul _)
          _ =L.card*ε':=by rw [sum_const,nsmul_eq_mul]
      have hCb:‖∑ c∈C,
          γ c•(q0 𝕜 S (uc c (ψ₁ (ψ₂ i)))-yc c-Ec c i-Rc c i)‖≤ C.card*ε':=by
        refine (c4 _ _).trans ?_
        calc ∑ c∈C,‖γ c•(q0 𝕜 S (uc c (ψ₁ (ψ₂ i)))-yc c-Ec c i-Rc c i)‖
            ≤∑ c∈C,ε':=a0 λc hc'=>by
              rw [norm_smul]
              have hγc:‖γ c‖≤1:=
                ((single_le_sum (f:=λc=>‖γ c‖) (λ_ _=>a6 _)
                  hc').trans hγ).trans uG
              exact (c3 hγc (hc c hc') (a6 _) g2).trans_eq (one_mul _)
          _ =C.card*ε':=by rw [sum_const,nsmul_eq_mul]
      show ‖q0 𝕜 S (u (ψ₀ (ψ₁ (ψ₂ i)))) -
          (y₀+((q3:ℝ):𝕜)•∑ l∈L,α l•yl l+∑ c∈C,γ c•yc c) -
          (E₀ (ψ₁ (ψ₂ i))+((q3:ℝ):𝕜)•∑ l∈L,α l•El l i +
            ∑ c∈C,γ c•Ec c i) -
          (((q3:ℝ):𝕜)•∑ l∈L,α l•Rl l i+∑ c∈C,γ c•Rc c i)‖≤ε
      rw [key]
      calc _≤‖q0 𝕜 S (u (ψ₀ (ψ₁ (ψ₂ i))))-y₀-E₀ (ψ₁ (ψ₂ i)) -
            (((q3:ℝ):𝕜)•∑ l∈L,α l•q0 𝕜 S (ul l (ψ₁ (ψ₂ i))) +
              ∑ c∈C,γ c•q0 𝕜 S (uc c (ψ₁ (ψ₂ i))))‖ +
          ‖((q3:ℝ):𝕜)•∑ l∈L,
            α l•(q0 𝕜 S (ul l (ψ₁ (ψ₂ i)))-yl l-El l i-Rl l i)‖ +
          ‖∑ c∈C,γ c•(q0 𝕜 S (uc c (ψ₁ (ψ₂ i)))-yc c-Ec c i-Rc c i)‖:=
            norm_add₃_le
        _ ≤ε/2+L.card*ε'+C.card*ε':=c5 (c5 u8 hLb) hCb
        _ ≤ε:=by
            have:(L.card:ℝ)*ε'+C.card*ε' =n*ε':=by rw [hn]; ring
            linarith
theorem exists_escape_decomposition' (v:ℕ→↥(V 𝕜 S)) :
    ∃φ:ℕ→ℕ,g7 φ ∧∀η > 0,∃y∈yj S,∃(K:ℕ) (a:Fin K→𝕜)
      (w:Fin K→ℕ→↥(V 𝕜 S)),(∀k,qX S (w k)) ∧
      ∀ᶠ i in atTop,‖q0 𝕜 S (v (φ i))-y-∑ k,a k•q0 𝕜 S (w k i)‖≤η:=by
  let P:ℕ→(ℕ→ℕ)→Prop:=λm φ=>∃y∈yj S,
    ∃E:ℕ→c9 𝕜 (SP 𝕜 S),EscCombPart1 S E ∧
      ∀ᶠ i in atTop,‖q0 𝕜 S (v (φ i))-y-E i‖≤1/((m:ℝ)+1)
  have bf :∀m (φ:ℕ→ℕ),∃ψ:ℕ→ℕ,g7 ψ ∧ P m (φ ∘ ψ):=by
    intro m φ
    have jG:(0:ℝ) < 1/(2*((m:ℝ)+1)):=by positivity
    obtain ⟨k,hk⟩ :∃k:ℕ,q3⁻¹*(q3+qK) ^ k≤1/(2*((m:ℝ)+1)):=by
      obtain ⟨k,hk⟩:=exists_pow_lt_of_lt_one (mul_pos jG q9)
        vb
      refine ⟨k,?_⟩
      rw [inv_mul_le_iff₀ q9]
      exact hk.le.trans_eq (mul_comm _ _)
    obtain ⟨ψ,hψ,y,hy,E,R,hE,hR,vR⟩:=mB S k (v ∘ φ) jG
    refine ⟨ψ,hψ,y,hy,E,hE,?_⟩
    filter_upwards [hR,vR] with i hRi hni
    show ‖q0 𝕜 S (v (φ (ψ i)))-y-E i‖≤1/((m:ℝ)+1)
    calc ‖q0 𝕜 S (v (φ (ψ i)))-y-E i‖
        = ‖(q0 𝕜 S (v (φ (ψ i)))-y-E i-R i)+R i‖:=by rw [sub_add_cancel]
      _ ≤‖q0 𝕜 S (v (φ (ψ i)))-y-E i-R i‖+‖R i‖:=c6 _ _
      _ ≤1/(2*((m:ℝ)+1))+1/(2*((m:ℝ)+1)):=
          c5 hni ((Rem.norm_le S hRi).trans hk)
      _ =1/((m:ℝ)+1):=by
          rw [← add_div,div_eq_div_iff (by positivity) (by positivity)]
          ring
  have bg :∀m (φ χ:ℕ→ℕ),P m φ→Tendsto χ atTop atTop→P m (φ ∘ χ):=by
    rintro m φ χ ⟨y,hy,E,hE,vR⟩ hχ
    exact ⟨y,hy,E ∘ χ,hE.comp hχ,hχ.eventually vR⟩
  have hev :∀m (φ φ':ℕ→ℕ),P m φ→(∀ᶠ i in atTop,φ' i=φ i)→P m φ':=by
    rintro m φ φ' ⟨y,hy,E,hE,vR⟩ he
    refine ⟨y,hy,E,hE,?_⟩
    filter_upwards [vR,he] with i hi hei
    rw [hei]
    exact hi
  obtain ⟨φ,hφ,hP⟩:=uF bf bg hev
  refine ⟨φ,hφ,λη hη=>?_⟩
  obtain ⟨m,hm⟩:=exists_nat_one_div_lt hη
  obtain ⟨y,hy,E,⟨K,a,w,hw,hEw⟩,vR⟩:=hP m
  refine ⟨y,hy,K,a,w,hw,?_⟩
  filter_upwards [vR] with i hi
  rw [← hEw i]
  exact hi.trans hm.le
end EscapePart1
end NAPart1.CN
end
section
open Filter Topology
namespace NAPart1
variable {𝕜:Type*} [RCLike 𝕜] {E:Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
theorem WeakTendsto.unique {u:ℕ→E} {x y:E} (hx:WeakTendsto 𝕜 u x)
  (hy:WeakTendsto 𝕜 u y):x=y:=
 (SeparatingDual.eq_iff_forall_dual_eq (R:=𝕜)).2 λf=>tendsto_nhds_unique (hx f) (hy f)
theorem ka {u:ℕ→E} {x:E} (h:Tendsto u atTop (𝓝 x)) :
  WeakTendsto 𝕜 u x:=
 λf=>(f.continuous.tendsto x).comp h
theorem WeakTendsto.comp_tendsto {u:ℕ→E} {x:E} (h:WeakTendsto 𝕜 u x) {φ:ℕ→ℕ}
  (hφ:Tendsto φ atTop atTop):WeakTendsto 𝕜 (u ∘ φ) x:=
 λf=>(h f).comp hφ
theorem WeakTendsto.comp_strictMono {u:ℕ→E} {x:E} (h:WeakTendsto 𝕜 u x) {φ:ℕ→ℕ}
  (hφ:g7 φ):WeakTendsto 𝕜 (u ∘ φ) x:=
 h.comp_tendsto hφ.tendsto_atTop
theorem yf (x:E) :
  ‖NormedSpace.inclusionInDoubleDual 𝕜 E x‖=‖x‖:=
 (NormedSpace.inclusionInDoubleDualLi 𝕜).norm_map x
theorem WeakTendsto.exists_norm_le {u:ℕ→E} {x:E} (h:WeakTendsto 𝕜 u x) :
  ∃C,∀n,‖u n‖≤ C:=by
 have hb :∀f:c9 𝕜 E,
   ∃C,∀n,‖NormedSpace.inclusionInDoubleDual 𝕜 E (u n) f‖≤ C:=λf=>by
  obtain ⟨C,hC⟩:=(h f).norm.bddAbove_range
  exact ⟨C,λn=>hC ⟨n,rfl⟩⟩
 obtain ⟨C,hC⟩:=banach_steinhaus hb
 exact ⟨C,λn=>by simpa only [yf] using hC n⟩
theorem WeakTendsto.norm_le_of_eventually_le {u:ℕ→E} {x:E} (h:WeakTendsto 𝕜 u x)
    {C:ℝ} (hC :∀ᶠ n in atTop,‖u n‖≤ C):‖x‖≤ C:=by
  obtain ⟨g,hg,hgx⟩:=exists_dual_vector'' 𝕜 x
  have vX:Tendsto (λn=>‖g (u n)‖) atTop (𝓝 ‖x‖):=by
    simpa [hgx] using (h g).norm
  refine le_of_tendsto vX (hC.mono λn hn=>?_)
  calc ‖g (u n)‖≤‖g‖*‖u n‖:=g.le_opNorm _
    _ ≤1*‖u n‖:=by gcongr
    _ ≤ C:=by simpa using hn
theorem wg [TopologicalSpace.SeparableSpace E]
  {u:ℕ→c9 𝕜 E} {C:ℝ} (hu :∀n,‖u n‖≤ C) :
  ∃(φ:ℕ→ℕ) (f:c9 𝕜 E),g7 φ ∧ WeakStarTendsto (u ∘ φ) f ∧
   ‖f‖≤ C:=by
 obtain ⟨f,hf,φ,hφ,vX⟩:=WeakDual.isSeqCompact_closedBall 𝕜 E (0:c9 𝕜 E) C
  (x:=λn=>StrongDual.toWeakDual (u n)) λn=>by simpa using hu n
 refine ⟨φ,WeakDual.toStrongDual f,hφ,λx=>?_,by simpa using hf⟩
 exact ((WeakBilin.eval_continuous (topDualPairing 𝕜 E) x).tendsto f).comp vX
theorem yD {F:Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {S:Submodule 𝕜 F} (hS:IsClosed (S:Set F)) {z:F} (hz:z∉S) :
  ∃f:c9 𝕜 F,(∀y∈S,f y=0) ∧ f z≠0:=by
 have:IsClosed (S:Set F):=hS
 have hz':S.mkQ z≠0:=by simpa [Submodule.Quotient.mk_eq_zero] using hz
 obtain ⟨g,hg⟩:=SeparatingDual.exists_ne_zero (R:=𝕜) hz'
 refine ⟨g.comp S.mkQL,λy hy=>?_,hg⟩
 simp [(Submodule.Quotient.mk_eq_zero S).2 hy]
theorem z5 {F:Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [TopologicalSpace.SeparableSpace (StrongDual 𝕜 F)] :
    TopologicalSpace.SeparableSpace F:=by
  obtain ⟨φ,hφ⟩:=TopologicalSpace.exists_dense_seq (c9 𝕜 F)
  have hy :∀n,∃y:F,‖y‖≤1 ∧ ‖φ n‖/2≤‖φ n y‖:=by
    intro n
    rcases eq_or_ne (φ n) 0 with h0 | h0
    · exact ⟨0,by simp,by simp [h0]⟩
    · obtain ⟨y,hy1,hy2⟩:=(φ n).exists_lt_apply_of_lt_opNorm
        (half_lt_self (norm_pos_iff.2 h0))
      exact ⟨y,hy1.le,hy2.le⟩
  choose y hy1 hy2 using hy
  let S:=(Submodule.span 𝕜 (Set.range y)).topologicalClosure
  have hS :∀z,z∈S:=by
    intro z
    by_contra hz
    obtain ⟨g,hgS,hgz⟩:=
      yD (Submodule.isClosed_topologicalClosure _) hz
    have hg:0 < ‖g‖:=norm_pos_iff.2 λh=>hgz (by simp [h])
    obtain ⟨n,hn⟩:=hφ.exists_dist_lt g (by positivity:0 < ‖g‖/4)
    rw [dist_eq_norm] at hn
    have hgy:g (y n)=0:=
      hgS _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n,rfl⟩))
    have h1:‖φ n (y n)‖≤‖g‖/4:=by
      calc ‖φ n (y n)‖=‖(g-φ n) (y n)‖:=by simp [hgy]
        _ ≤‖g-φ n‖*‖y n‖:=(g-φ n).le_opNorm _
        _ ≤‖g‖/4*1:=by gcongr; exact hy1 n
        _ =‖g‖/4:=by ring
    have h2:‖g‖-‖φ n‖≤‖g-φ n‖:=norm_sub_norm_le g (φ n)
    linarith [hy2 n]
  have pC:TopologicalSpace.IsSeparable (S:Set F):=by
    rw [Submodule.topologicalClosure_coe]
    exact (TopologicalSpace.IsSeparable.span (R:=𝕜)
      (Set.countable_range y).isSeparable).closure
  rw [← TopologicalSpace.isSeparable_univ_iff]
  convert pC
  exact (Set.eq_univ_of_forall hS).symm
theorem zp [TopologicalSpace.SeparableSpace E]
  (hE:IsReflexive 𝕜 E):TopologicalSpace.SeparableSpace (c9 𝕜 E):=by
 have:TopologicalSpace.SeparableSpace (c9 𝕜 (c9 𝕜 E)):=
  hE.denseRange.separableSpace (NormedSpace.inclusionInDoubleDual 𝕜 E).continuous
 exact z5 (𝕜:=𝕜)
theorem z9 [TopologicalSpace.SeparableSpace E] (hE:IsReflexive 𝕜 E)
  {u:ℕ→E} {C:ℝ} (hu :∀n,‖u n‖≤ C) :
  ∃(φ:ℕ→ℕ) (x:E),g7 φ ∧ WeakTendsto 𝕜 (u ∘ φ) x ∧ ‖x‖≤ C:=by
 have:=zp hE
 obtain ⟨φ,Φ,hφ,vX,hΦ⟩:=wg (E:=c9 𝕜 E)
  (u:=λn=>NormedSpace.inclusionInDoubleDual 𝕜 E (u n)) (C:=C)
  λn=>by rw [yf]; exact hu n
 obtain ⟨x,rfl⟩:=hE Φ
 exact ⟨φ,x,hφ,λf=>vX f,by rwa [yf] at hΦ⟩
theorem IsReflexive.dual (hE:IsReflexive 𝕜 E):IsReflexive 𝕜 (c9 𝕜 E):=by
 intro Φ
 refine ⟨Φ.comp (NormedSpace.inclusionInDoubleDual 𝕜 E),?_⟩
 ext Ψ
 obtain ⟨x,rfl⟩:=hE Ψ
 rfl
theorem IsReflexive.of_dual [CompleteSpace E] (h:IsReflexive 𝕜 (c9 𝕜 E)) :
  IsReflexive 𝕜 E:=by
 intro Ψ₀
 by_contra hΨ₀
 push Not at hΨ₀
 set J:=NormedSpace.inclusionInDoubleDual 𝕜 E
 let S:Submodule 𝕜 (c9 𝕜 (c9 𝕜 E)):=
  LinearMap.range (J:E→ₗ[𝕜] c9 𝕜 (c9 𝕜 E))
 have hz:Ψ₀∉S:=by
  rintro ⟨x,hx⟩
  exact hΨ₀ x hx
 obtain ⟨Θ,hΘS,hΘ⟩:=@yD 𝕜 _ (c9 𝕜 (c9 𝕜 E)) _ _
  S (NormedSpace.inclusionInDoubleDualLi 𝕜).isometry.isUniformInducing.isComplete_range.isClosed
  Ψ₀ hz
 obtain ⟨f,rfl⟩:=h Θ
 have hf:f=0:=by
  ext x
  simpa [J] using hΘS (J x) ⟨x,rfl⟩
 exact hΘ (by simp [hf])
end NAPart1
end
section
open Filter Topology
namespace NAPart1.CN
variable {𝕜:Type*} [RCLike 𝕜] (S:Setup)
theorem qX.tendsto_J_lo {v:ℕ→↥(V 𝕜 S)} (hv:qX S v) :
  Tendsto (λi=>(v i).1.J.lo) atTop atTop:=
 tendsto_atTop_mono (λi=>(q2 S _ (v i).2).J_sub.1) hv
theorem pm {z:𝕜} {ε:ℝ} (hε:0 < ε) (hz:ε≤‖z‖) :
  ε/2≤ RCLike.re (1*z) ∨ ε/2≤ RCLike.re (-1*z) ∨
   ε/2≤ RCLike.re (-RCLike.I*z) ∨ ε/2≤ RCLike.re (RCLike.I*z):=by
 have h0:RCLike.re (1*z)=RCLike.re z:=by rw [one_mul]
 have h1:RCLike.re (-1*z)=-RCLike.re z:=by rw [neg_one_mul,map_neg]
 have h2:RCLike.re (-RCLike.I*z)=RCLike.im z:=by
  rw [neg_mul,map_neg,I_mul_re,neg_neg]
 have h3:RCLike.re (RCLike.I*z)=-RCLike.im z:=I_mul_re z
 rw [h0,h1,h2,h3]
 by_contra hcon
 push Not at hcon
 obtain ⟨ha,hb,hc,hd⟩:=hcon
 have hsq:‖z‖ ^ 2=RCLike.re z*RCLike.re z+RCLike.im z*RCLike.im z:=
  norm_sq_eq_def
 nlinarith
theorem yw {v:ℕ→↥(V 𝕜 S)}
    (hv:Tendsto (λi=>(v i).1.J.lo) atTop atTop)
    (f:c9 𝕜 (c9 𝕜 (SP 𝕜 S))) {c:𝕜} (hcF:c∈F₀ 𝕜 S) (hc1:‖c‖≤1)
    {ε:ℝ} (hε:0 < ε) :
    ¬∃ᶠ i in atTop,ε/2≤ RCLike.re (c*f (q0 𝕜 S (v i))):=by
  intro hfr
  classical
  have hc0:c≠0:=by
    rintro rfl
    obtain ⟨i,-,hi⟩:=frequently_atTop.1 hfr 0
    rw [zero_mul,map_zero] at hi;linarith
  have mY :∀n,∃i,n < i ∧ ε/2≤ RCLike.re (c*f (q0 𝕜 S (v i))) ∧
      (v n).1.J.hi < (v i).1.J.lo:=by
    intro n
    obtain ⟨m,hm⟩:=eventually_atTop.1 (tendsto_atTop.1 hv ((v n).1.J.hi+1))
    obtain ⟨i,hi,hiP⟩:=frequently_atTop.1 hfr (max (n+1) m)
    exact ⟨i,by omega,hiP,by have:=hm i (le_of_max_le_right hi); omega⟩
  choose pE _ hnext_P hnext_J using mY
  let ψ:ℕ→ℕ:=λk=>pE^[k+1] 0
  have hψ :∀k,ψ k=pE (pE^[k] 0):=λk=>Function.iterate_succ_apply' pE k 0
  have hψP :∀k,ε/2≤ RCLike.re (c*f (q0 𝕜 S (v (ψ k)))):=λk=>by
    rw [hψ]; exact hnext_P _
  have hψs :∀k,(v (ψ k)).1.J.hi < (v (ψ (k+1))).1.J.lo:=λk=>by
    rw [hψ (k+1)]; exact hnext_J _
  have jF :∀k d,(v (ψ k)).1.J.hi < (v (ψ (k+d+1))).1.J.lo:=by
    intro k d
    induction d with
    | zero=>exact hψs k
    | succ d ih=>
      have h1:=(v (ψ (k+d+1))).1.J.lo_le_hi
      have h2:=hψs (k+d+1)
      rw [show k+(d+1)+1=k+d+1+1 by ring]
      omega
  obtain ⟨M,hM⟩:=exists_nat_gt (2*‖f‖/(q3*ε))
  have hM0:(0:ℝ) < M:=
    lt_of_le_of_lt (div_nonneg (by positivity) (mul_pos q9 hε).le) hM
  have hM1:(1:ℝ)≤ M:=by
    have:0 < M:=by exact_mod_cast hM0
    exact_mod_cast this
  have vRα:‖c*((M:𝕜) ^ 31)⁻¹‖≤((M:ℝ) ^ 31)⁻¹:=by
    rw [norm_mul,norm_inv,norm_pow,RCLike.norm_natCast]
    exact mul_le_of_le_one_left (inv_nonneg.2 (g9 hM0.le _)) hc1
  let G:GADPart1 𝕜:=
    ⟨range (M ^ 32),λ_=>c*((M:𝕜) ^ 31)⁻¹,λk=>(v (ψ k)).1⟩
  have hG:G.Valid S (V 𝕜 S):=
    { ch_mem:=λk _=>(v (ψ k)).2
      α_mem:=λk _=>mul_mem hcF (inv_mem (pow_mem (natCast_mem _ M) 31))
      α_ne:=λk _=>mul_ne_zero hc0 (inv_ne_zero (pow_ne_zero _ (by
        rw [Ne,Nat.cast_eq_zero]; rintro rfl; norm_num at hM0)))
      α_norm:=by
        show ∑ k∈range (M ^ 32),‖c*((M:𝕜) ^ 31)⁻¹‖ ^ qg≤1
        have zi:‖c*((M:𝕜) ^ 31)⁻¹‖ ^ qg≤((M:ℝ) ^ 32)⁻¹:=by
          calc ‖c*((M:𝕜) ^ 31)⁻¹‖ ^ qg≤(((M:ℝ) ^ 31)⁻¹) ^ qg:=
                c2 (a6 _) vRα zr.le
            _ =((M:ℝ) ^ 32)⁻¹:=by
                rw [inv_rpow (pow_nonneg hM0.le _),← rpow_natCast,
                  ← rpow_mul hM0.le,
                  show ((31:ℕ):ℝ)*qg=((32:ℕ):ℝ) by norm_num [qg],
                  rpow_natCast]
        calc ∑ k∈range (M ^ 32),‖c*((M:𝕜) ^ 31)⁻¹‖ ^ qg
            ≤∑ k∈range (M ^ 32),((M:ℝ) ^ 32)⁻¹:=
              a0 λ_ _=>zi
          _ =1:=by
              rw [sum_const,card_range,nsmul_eq_mul];push_cast
              exact mul_inv_cancel₀ (pow_ne_zero _ hM0.ne')
      successive:=λk _ k' _ hkk'=>by
        obtain ⟨d,rfl⟩ :∃d,k' =k+d+1:=⟨k'-k-1,by omega⟩
        exact jF k d}
  set hi:=S.t₀+∑ k∈range (M ^ 32),(v (ψ k)).1.J.hi
  let I0:LIPart1:=⟨S.t₀,hi,Nat.le_add_right _ _⟩
  have hI0:G.Admissible S I0 I0:=
    { J_sub:=LIPart1.subset_refl _
      t₀_le:=le_rfl
      footprint_sub:=λk hk=>by
        have hb:=q2 S _ (v (ψ k)).2
        refine ⟨c8 hb.t₀_le hb.J_sub.1,?_⟩
        have:=single_le_sum (s:=range (M ^ 32))
          (f:=λk=>(v (ψ k)).1.J.hi) (λ_ _=>Nat.zero_le _) hk
        show (v (ψ k)).1.J.hi≤ S.t₀+_
        omega
      left:=λk _=>by
        show ‖c*((M:𝕜) ^ 31)⁻¹‖≤ exp ((S.t₀:ℝ)-S.t₀)
        rw [sub_self,exp_zero]
        exact vRα.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hM1))}
  have ha:(⟨G.f,I0,I0⟩:qN 𝕜)∈V 𝕜 S:=y9 ⟨G,hG,rfl,hI0⟩
  have pG:q8 𝕜 S G.f=((q3:ℝ):𝕜)•∑ k∈range (M ^ 32),
      (c*((M:𝕜) ^ 31)⁻¹)•q0 𝕜 S (v (ψ k)):=by
    show q8 𝕜 S (((q3:ℝ):𝕜)•∑ k∈range (M ^ 32),
      (c*((M:𝕜) ^ 31)⁻¹)•(v (ψ k)).1.f)=_
    rw [map_smul,map_sum];congr 1
    refine a9 rfl λk _=>?_
    rw [map_smul,qZ (v (ψ k)).2]
  have tw:f (q8 𝕜 S G.f)=((q3*((M:ℝ) ^ 31)⁻¹:ℝ):𝕜) *
      ∑ k∈range (M ^ 32),c*f (q0 𝕜 S (v (ψ k))):=by
    rw [pG,map_smul,map_sum,smul_eq_mul,mul_sum,mul_sum]
    refine a9 rfl λk _=>?_
    rw [map_smul,smul_eq_mul];push_cast;ring
  have hre:q3*ε*M/2≤ RCLike.re (f (q8 𝕜 S G.f)):=by
    rw [tw,re_ofReal_mul,map_sum]
    have tx:((M ^ 32:ℕ):ℝ)*(ε/2)≤
        ∑ k∈range (M ^ 32),RCLike.re (c*f (q0 𝕜 S (v (ψ k)))):=by
      calc ((M ^ 32:ℕ):ℝ)*(ε/2)=∑ k∈range (M ^ 32),ε/2:=by
            rw [sum_const,card_range,nsmul_eq_mul]
        _ ≤ _:=a0 λk _=>hψP k
    calc q3*ε*M/2=q3*((M:ℝ) ^ 31)⁻¹*(((M ^ 32:ℕ):ℝ)*(ε/2)):=by
          push_cast;field_simp
      _ ≤ _:=a1 tx
          (a8 q9.le (inv_nonneg.2 (g9 hM0.le _)))
  have vR:‖f (q8 𝕜 S G.f)‖≤‖f‖:=
    (f.le_opNorm _).trans (mul_le_of_le_one_right (a6 _)
      (qP (a:=⟨G.f,I0,I0⟩) ha))
  have hle:=(re_le_norm (f (q8 𝕜 S G.f))).trans vR
  rw [div_lt_iff₀ (mul_pos q9 hε)] at hM
  have tJ:(M:ℝ)*(q3*ε)=q3*ε*M:=by ring
  linarith
theorem zL {v:ℕ→↥(V 𝕜 S)} (hv:qX S v) :
  WeakTendsto 𝕜 (λi=>q0 𝕜 S (v i)) 0:=by
 intro f
 have hJ:=hv.tendsto_J_lo
 rw [map_zero,Metric.tendsto_atTop]
 by_contra hcon
 push Not at hcon
 obtain ⟨ε,hε,hfr⟩:=hcon
 have hfr' :∃ᶠ i in atTop,
   ε/2≤ RCLike.re (1*f (q0 𝕜 S (v i))) ∨
   ε/2≤ RCLike.re (-1*f (q0 𝕜 S (v i))) ∨
   ε/2≤ RCLike.re (-RCLike.I*f (q0 𝕜 S (v i))) ∨
   ε/2≤ RCLike.re (RCLike.I*f (q0 𝕜 S (v i))):=by
  rw [frequently_atTop]
  intro N
  obtain ⟨n,hn,hd⟩:=hfr N
  rw [dist_zero_right] at hd
  exact ⟨n,hn,pm hε hd⟩
 have hI:‖(RCLike.I:𝕜)‖≤1:=by rw [norm_I]; split_ifs <;> norm_num
 rw [frequently_or_distrib,frequently_or_distrib,frequently_or_distrib] at hfr'
 rcases hfr' with h | h | h | h
 ·exact yw S hJ f (one_mem _) (by rw [norm_one]) hε h
 ·exact yw S hJ f (neg_mem (one_mem _)) (by rw [norm_neg,norm_one]) hε h
 ·exact yw S hJ f (neg_mem (ux₀ S)) (by rw [norm_neg]; exact hI) hε h
 ·exact yw S hJ f (ux₀ S) hI hε h
theorem yU (v:ℕ→↥(V 𝕜 S)) :
  ∃φ:ℕ→ℕ,g7 φ ∧∀η > 0,∃y∈yj S,∃(K:ℕ) (a:Fin K→𝕜)
   (w:Fin K→ℕ→↥(V 𝕜 S)),(∀k,qX S (w k)) ∧
   ∀ᶠ i in atTop,‖q0 𝕜 S (v (φ i))-y-∑ k,a k•q0 𝕜 S (w k i)‖≤η:=
 EscapePart1.exists_escape_decomposition' S v
section WeakLimit
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
theorem wL {c:E} {w:ℕ→E} (hw:WeakTendsto 𝕜 w 0) {δ:ℝ}
    (h :∀ᶠ i in atTop,‖c-w i‖≤δ):‖c‖≤δ:=by
  obtain ⟨g,hg1,hgc⟩:=exists_dual_vector'' 𝕜 c
  have vX:Tendsto (λi=>δ+‖g (w i)‖) atTop (𝓝 δ):=by
    have h0:=(hw g).norm
    rw [map_zero,norm_zero] at h0
    simpa only [add_zero] using tendsto_const_nhds.add h0
  refine ge_of_tendsto vX (h.mono λi hi=>?_)
  have h1:‖c‖=‖g c‖:=by rw [hgc,norm_ofReal,abs_norm]
  have h2:‖g (c-w i)‖≤δ:=by
    have:=g.le_of_opNorm_le hg1 (c-w i)
    rw [one_mul] at this
    exact this.trans hi
  calc ‖c‖=‖g (c-w i)+g (w i)‖:=by rw [h1,← map_add,sub_add_cancel]
    _ ≤‖g (c-w i)‖+‖g (w i)‖:=c6 _ _
    _ ≤δ+‖g (w i)‖:=by linarith
theorem wt [CompleteSpace E] {u:ℕ→E}
    (h :∀η > 0,∃(y:E) (z:ℕ→E),WeakTendsto 𝕜 z 0 ∧
      ∀ᶠ i in atTop,‖u i-y-z i‖≤η) :
    ∃f:E,WeakTendsto 𝕜 u f:=by
  choose y z hz hyz using λn:ℕ=>h (1/((n:ℝ)+1)) Nat.one_div_pos_of_nat
  have t9 :∀n m,‖y n-y m‖≤1/((n:ℝ)+1)+1/((m:ℝ)+1):=by
    intro n m
    refine wL (𝕜:=𝕜) (w:=λi=>z m i-z n i) (λg=>?_) ?_
    · have:=(hz m g).sub (hz n g)
      simpa only [map_sub,map_zero,sub_zero] using this
    · filter_upwards [hyz n,hyz m] with i hn hm
      have:y n-y m-(z m i-z n i)=(u i-y m-z m i)-(u i-y n-z n i):=by abel
      rw [this]
      exact (norm_sub_le _ _).trans (by linarith)
  have pc:CauchySeq y:=by
    refine cauchySeq_of_le_tendsto_0 (λN:ℕ=>2*(1/((N:ℝ)+1)))
      (λn m N hn hm=>?_) ?_
    · rw [dist_eq_norm]
      have h1:1/((n:ℝ)+1)≤1/((N:ℝ)+1):=Nat.one_div_le_one_div hn
      have h2:1/((m:ℝ)+1)≤1/((N:ℝ)+1):=Nat.one_div_le_one_div hm
      linarith [t9 n m]
    · simpa only [mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 2
  obtain ⟨f,hf⟩:=cauchySeq_tendsto_of_complete pc
  refine ⟨f,λg=>Metric.tendsto_nhds.2 λε hε=>?_⟩
  have uU:Tendsto (λn:ℕ=>‖g‖*(‖y n-f‖+1/((n:ℝ)+1))) atTop (𝓝 0):=by
    have:=((tendsto_iff_norm_sub_tendsto_zero.1 hf).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))).const_mul ‖g‖
    simpa only [add_zero,mul_zero] using this
  obtain ⟨n,hn⟩:=(uU.eventually (gt_mem_nhds (half_pos hε))).exists
  have hz0 :∀ᶠ i in atTop,‖g (z n i)‖ < ε/2:=by
    have h0:=(hz n g).norm
    rw [map_zero,norm_zero] at h0
    exact h0.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hyz n,hz0] with i hi hgi
  rw [dist_eq_norm]
  have tl:g (u i)-g f=g (u i-y n-z n i)+g (y n-f)+g (z n i):=by
    simp only [map_sub]; abel
  have e1:‖g (u i-y n-z n i)‖≤‖g‖*(1/((n:ℝ)+1)):=
    (g.le_opNorm _).trans (a1 hi (a6 _))
  have e2:‖g (y n-f)‖≤‖g‖*‖y n-f‖:=g.le_opNorm _
  rw [mul_add] at hn;rw [tl]
  calc ‖g (u i-y n-z n i)+g (y n-f)+g (z n i)‖
      ≤‖g (u i-y n-z n i)‖+‖g (y n-f)‖+‖g (z n i)‖:=norm_add₃_le
    _ < ε:=by linarith
end WeakLimit
theorem zq (v:ℕ→↥(V 𝕜 S)) :
  ∃(φ:ℕ→ℕ) (f:c9 𝕜 (SP 𝕜 S)),g7 φ ∧
   WeakTendsto 𝕜 (λi=>q0 𝕜 S (v (φ i))) f:=by
 obtain ⟨φ,hφ,tl⟩:=yU S v
 obtain ⟨f,hf⟩:=wt (𝕜:=𝕜)
  (u:=λi=>q0 𝕜 S (v (φ i))) λη hη=>by
  obtain ⟨y,-,K,a,w,hw,hev⟩:=tl η hη
  refine ⟨y,λi=>∑ k,a k•q0 𝕜 S (w k i),λg=>?_,hev⟩
  have hk :∀k,Tendsto (λi=>a k*g (q0 𝕜 S (w k i))) atTop (𝓝 (a k*0)):=by
   intro k
   have:=zL S (hw k) g
   rw [map_zero] at this
   exact this.const_mul (a k)
  have:=tendsto_finsetSum (univ:Finset (Fin K)) λk _=>hk k
  simp only [mul_zero,sum_const_zero] at this
  simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using this
 exact ⟨φ,f,hφ,hf⟩
theorem isReflexive_space (hcrit :∀(V:Set (c9 𝕜 (SP 𝕜 S))),
  V.Countable→(∀v∈V,‖v‖≤1)→
  (∀x:SP 𝕜 S,∀ε > 0,∃v∈V,‖x‖-ε≤‖v x‖)→
  (∀u:ℕ→c9 𝕜 (SP 𝕜 S),(∀n,u n∈V)→
   ∃(φ:ℕ→ℕ) (f:c9 𝕜 (SP 𝕜 S)),g7 φ ∧ WeakTendsto 𝕜 (u ∘ φ) f)→
  IsReflexive 𝕜 (SP 𝕜 S)):IsReflexive 𝕜 (SP 𝕜 S):=by
 refine hcrit (Set.range (q0 𝕜 S))
  (Set.countable_range _) ?_ ?_ ?_
 ·rintro _ ⟨a,rfl⟩
  exact yh a
 ·intro x ε hε
  obtain ⟨a,ha⟩:=vI x hε
  exact ⟨_,⟨a,rfl⟩,ha.le⟩
 ·intro u hu
  choose v hv using hu
  obtain ⟨φ,f,hφ,hf⟩:=zq S v
  refine ⟨φ,f,hφ,?_⟩
  have:u ∘ φ= λi=>q0 𝕜 S (v (φ i)):=funext λi=>(hv (φ i)).symm
  rw [this]
  exact hf
end NAPart1.CN
end
section
open Filter Topology
namespace NAPart1.CN
variable {𝕜:Type*} [RCLike 𝕜]
theorem jw {ι:Type*} [DecidableEq ι] (A:Finset ι) (M:ι→ι→𝕜) :
  ∃θ:ι→𝕜,(∀a,θ a=1 ∨ θ a=-1) ∧
   ∑ a∈A,RCLike.re (M a a)≤ RCLike.re (∑ a∈A,∑ b∈A,θ a*θ b*M a b):=by
 induction A using Finset.induction_on with
 | empty=>exact ⟨λ_=>1,λ_=>Or.inl rfl,by simp⟩
 | @insert a₀ A ha₀ ih=>
  obtain ⟨θ,hθ,hle⟩:=ih
  set X:𝕜:=∑ b∈A,θ b*(M a₀ b+M b a₀) with hXdef
  set s:𝕜:= if 0≤ RCLike.re X then 1 else -1 with hsdef
  have hss:s*s=1:=by rw [hsdef]; split_ifs <;> norm_num
  have hsX:0≤ RCLike.re (s*X):=by
   rw [hsdef]
   split_ifs with h
   ·rwa [one_mul]
   ·rw [neg_one_mul,map_neg]; push Not at h; linarith
  set θ':=Function.update θ a₀ s with hθ'def
  have hA :∀b∈A,θ' b=θ b:=λb hb=>
   Function.update_of_ne (by rintro rfl; exact ha₀ hb) _ _
  have h0:θ' a₀=s:=Function.update_self _ _ _
  refine ⟨θ',λa=>?_,?_⟩
  ·by_cases h:a=a₀
   ·rw [h,h0,hsdef]; split_ifs <;> simp
   ·rw [hθ'def,Function.update_of_ne h]; exact hθ a
  ·have key:∑ a∈insert a₀ A,∑ b∈insert a₀ A,θ' a*θ' b*M a b =
     M a₀ a₀+s*X+∑ a∈A,∑ b∈A,θ a*θ b*M a b:=by
    simp only [sum_insert ha₀,sum_add_distrib,h0]
    have e1:∑ b∈A,s*θ' b*M a₀ b=∑ b∈A,s*θ b*M a₀ b:=
     a9 rfl λb hb=>by rw [hA b hb]
    have e2:∑ a∈A,θ' a*s*M a a₀=∑ a∈A,θ a*s*M a a₀:=
     a9 rfl λa ha=>by rw [hA a ha]
    have e3:∑ a∈A,∑ b∈A,θ' a*θ' b*M a b=∑ a∈A,∑ b∈A,θ a*θ b*M a b:=
     a9 rfl λa ha=>a9 rfl λb hb=>by
      rw [hA a ha,hA b hb]
    rw [e1,e2,e3,hXdef,mul_sum,hss,one_mul];simp only [mul_add,sum_add_distrib]
    have e4:∑ i∈A,s*(θ i*M i a₀)=∑ i∈A,θ i*s*M i a₀:=
     a9 rfl λi _=>by ring
    have e5:∑ i∈A,s*(θ i*M a₀ i)=∑ i∈A,s*θ i*M a₀ i:=
     a9 rfl λi _=>by ring
    rw [e4,e5];ring
   rw [key,sum_insert ha₀,map_add,map_add];linarith
theorem wU {I:ℕ→LIPart1}
  (h:Tendsto (λi=>(I i).lo) atTop atTop) :
  ∃φ:ℕ→ℕ,g7 φ ∧∀i i',i < i' →(I (φ i)).Precedes (I (φ i')):=by
 have mY :∀n,∃i,n < i ∧ (I n).hi < (I i).lo:=λn=>by
  obtain ⟨N,hN⟩:=eventually_atTop.1 (tendsto_atTop.1 h ((I n).hi+1))
  exact ⟨max N (n+1),by omega,by have:=hN (max N (n+1)) (le_max_left _ _); omega⟩
 choose pE hnext_lt hnext_prec using mY
 let φ:ℕ→ℕ:=λk=>Nat.rec 0 (λ_ v=>pE v) k
 have hφs :∀k,φ (k+1)=pE (φ k):=λk=>rfl
 refine ⟨φ,strictMono_nat_of_lt_succ λk=>by rw [hφs]; exact hnext_lt _,?_⟩
 intro i i' hii'
 induction i' with
 | zero=>omega
 | succ i' ih=>
  rcases Nat.lt_succ_iff_lt_or_eq.1 hii' with h' | rfl
  ·have h1:=ih h'
   have h2:=hnext_prec (φ i')
   rw [← hφs] at h2;unfold LIPart1.Precedes at h1 ⊢
   have:=(I (φ i')).lo_le_hi
   omega
  ·rw [hφs]; exact hnext_prec _
def EntryPart1.smulX (c:𝕜) (e:EntryPart1 𝕜):EntryPart1 𝕜:={e with x:=c•e.x}
@[simp] theorem EntryPart1.smulX_x (c:𝕜) (e:EntryPart1 𝕜):(e.smulX c).x = c • e.x:=rfl
@[simp] theorem EntryPart1.smulX_d (c:𝕜) (e:EntryPart1 𝕜):(e.smulX c).d = e.d:=rfl
@[simp] theorem EntryPart1.smulX_I (c:𝕜) (e:EntryPart1 𝕜):(e.smulX c).I = e.I:=rfl
variable (S:Setup)
theorem EntryPart1.Valid.smulX {T:Set (qN 𝕜)} {e:EntryPart1 𝕜} (he:e.Valid S T) {c:𝕜}
  (hc:c∈F₀ 𝕜 S):(e.smulX c).Valid S T where
 t₀_le:=he.t₀_le
 x_support:=Finsupp.support_smul.trans he.x_support
 x_mem j:=by
  rw [EntryPart1.smulX_x,Finsupp.smul_apply,smul_eq_mul]; exact mul_mem hc (he.x_mem j)
 coef_mem:=he.coef_mem
 coef_norm:=he.coef_norm
 atom_mem:=he.atom_mem
 atom_I:=he.atom_I
 annihilates:=by
  rw [EntryPart1.smulX_d,EntryPart1.smulX_x,qt,he.annihilates,mul_zero]
namespace GlidingPart1
variable (L:ℕ) (s:ℕ → EntryPart1 𝕜) (N:ℕ → ℕ) (ch:(m:ℕ) → ℕ → Fin m → ℕ)
def v6 (bs:List (List ℕ)):List (List (EntryPart1 𝕜)):=bs.map (List.map s)
def label (bs:List (List ℕ)):ℕ:=
 pj S ((L,(v6 s bs).map (List.map EntryPart1.formal)):PrefixPart1 𝕜)
def pM (bs:List (List ℕ)) (i₀:ℕ):ℕ:=max i₀ (N (label S L s bs))
def block (bs:List (List ℕ)) (i₀:ℕ):List ℕ:=
 List.ofFn (ch (label S L s bs) (pM S L s N bs i₀))
def pE (bs:List (List ℕ)) (i₀:ℕ):ℕ:=
 pM S L s N bs i₀+1+∑ j,ch (label S L s bs) (pM S L s N bs i₀) j
def yq:ℕ→List (List ℕ)×ℕ
 | 0=>([],0)
 | k+1=>((yq k).1 ++ [block S L s N ch (yq k).1 (yq k).2],
   pE S L s N ch (yq k).1 (yq k).2)
def record:RCPart1 𝕜:=⟨L,v6 s (yq S L s N ch L).1⟩
variable {S L s N ch}
theorem kF (k:ℕ):yq S L s N ch (k+1) =
  ((yq S L s N ch k).1 ++ [block S L s N ch (yq S L s N ch k).1 (yq S L s N ch k).2],
   pE S L s N ch (yq S L s N ch k).1 (yq S L s N ch k).2):=rfl
theorem zo (k:ℕ):(yq S L s N ch k).1.length=k:=by
 induction k with
 | zero=>rfl
 | succ k ih=>rw [kF,List.length_append,ih,List.length_singleton]
theorem u6 {k k':ℕ} (h:k≤ k') :
  (yq S L s N ch k).1 <+: (yq S L s N ch k').1:=by
 induction k',h using Nat.le_induction with
 | base=>exact List.prefix_refl _
 | succ k' _ ih=>exact ih.trans (by rw [kF]; exact List.prefix_append _ _)
theorem px {k k':ℕ} (h:k≤ k') :
  (yq S L s N ch k').1.take k=(yq S L s N ch k).1:=by
 have:=List.prefix_iff_eq_take.1 (u6 (S:=S) (L:=L) (s:=s) (N:=N) (ch:=ch) h)
 rw [zo] at this
 exact this.symm
theorem mC {k k':ℕ} (h:k < k') (hk:k < (yq S L s N ch k').1.length) :
  (yq S L s N ch k').1[k] =
   block S L s N ch (yq S L s N ch k).1 (yq S L s N ch k).2:=by
 have hp:=u6 (S:=S) (L:=L) (s:=s) (N:=N) (ch:=ch) (show k+1≤ k' from h)
 rw [← hp.getElem (by rw [zo]; omega)]
 simp only [kF]
 rw [List.getElem_append_right (by rw [zo])]
 simp [zo]
theorem mD (mI :∀m i₀,g7 (ch m i₀)) (hge :∀m i₀ j,i₀≤ ch m i₀ j)
  (k:ℕ):(yq S L s N ch k).1.flatten.Pairwise (·< ·) ∧
   ∀i∈(yq S L s N ch k).1.flatten,i < (yq S L s N ch k).2:=by
 induction k with
 | zero=>simp [yq]
 | succ k ih=>
  obtain ⟨ih1,ih2⟩:=ih
  rw [kF];simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
  set m:=label S L s (yq S L s N ch k).1
  set i₁:=pM S L s N (yq S L s N ch k).1 (yq S L s N ch k).2 with hi₁def
  have hi₁:(yq S L s N ch k).2≤ i₁:=le_max_left _ _
  have tH:block S L s N ch (yq S L s N ch k).1 (yq S L s N ch k).2 =
    List.ofFn (ch m i₁):=rfl
  have mY:i₁+1+∑ j,ch m i₁ j =
    pE S L s N ch (yq S L s N ch k).1 (yq S L s N ch k).2:=rfl
  have hlt :∀j,ch m i₁ j < pE S L s N ch (yq S L s N ch k).1 (yq S L s N ch k).2:=
   λj=>by
    have:=single_le_sum (f:=ch m i₁) (λ_ _=>Nat.zero_le _)
     (mem_univ j)
    omega
  refine ⟨List.pairwise_append.2 ⟨ih1,?_,?_⟩,?_⟩
  ·rw [tH,List.pairwise_ofFn]; exact λi j hij=>mI _ _ hij
  ·intro a ha b hb
   rw [tH,List.mem_ofFn] at hb
   obtain ⟨j,rfl⟩:=hb
   exact c7 (ih2 a ha) (hi₁.trans (hge _ _ _))
  ·intro a ha
   rcases List.mem_append.1 ha with ha | ha
   ·exact c7 (ih2 a ha) (by omega)
   ·rw [tH,List.mem_ofFn] at ha
    obtain ⟨j,rfl⟩:=ha
    exact hlt j
theorem jx {k:ℕ} (hk:k≤ L) :
  (record S L s N ch).blocks.take k=v6 s (yq S L s N ch k).1:=by
 simp only [record,v6,← List.map_take,px hk]
theorem record_label {k:ℕ} (hk:k≤ L) :
  (record S L s N ch).label S k=label S L s (yq S L s N ch k).1:=by
 simp only [RCPart1.label,RCPart1.prefixAt,jx hk];rfl
theorem u7 {k:ℕ} (hk:k < L):(record S L s N ch).block k =
  (block S L s N ch (yq S L s N ch k).1 (yq S L s N ch k).2).map s:=by
 have tS:k < (yq S L s N ch L).1.length:=by rw [zo]; exact hk
 simp only [RCPart1.block,record,v6]
 rw [List.getD_eq_getElem _ _ (by simpa using tS),List.getElem_map,mC hk]
theorem record_valid (hL:u1 S.t₀ L) (hs :∀i,(s i).Valid S (V 𝕜 S))
  (jF :∀i i',i < i' →(s i).I.Precedes (s i').I)
  (mI :∀m i₀,g7 (ch m i₀)) (hge :∀m i₀ j,i₀≤ ch m i₀ j) :
  (record S L s N ch).Valid S (V 𝕜 S) where
 isRoot:=hL
 length_blocks:=by simp [record,v6,zo]
 length_block k hk:=by
  have hk':k < L:=hk
  rw [u7 hk',List.length_map,block,List.length_ofFn,record_label hk'.le]
 successive:=by
  have h:=(mD (S:=S) (L:=L) (s:=s) (N:=N) mI hge L).1
  simp only [RCPart1.entries,record,v6,← List.map_flatten]
  exact h.map s jF
 entry_valid e he:=by
  simp only [RCPart1.entries,record,v6,← List.map_flatten,List.mem_map] at he
  obtain ⟨i,-,rfl⟩:=he
  exact hs i
theorem record_entry {k:ℕ} (hk:k < L) (j:Fin (label S L s (yq S L s N ch k).1)) :
  (record S L s N ch).entry k j =
   s (ch _ (pM S L s N (yq S L s N ch k).1 (yq S L s N ch k).2) j):=by
 rw [RCPart1.entry,u7 hk,block,List.getD_eq_getElem _ _ (by simp),List.getElem_map,
  List.getElem_ofFn]
end GlidingPart1
theorem vx {L:ℕ} (hL:u1 S.t₀ L) (s:ℕ→EntryPart1 𝕜)
  (hs :∀i,(s i).Valid S (V 𝕜 S)) (jF :∀i i',i < i' →(s i).I.Precedes (s i').I)
  (N:ℕ→ℕ) (ch:(m:ℕ)→ℕ→Fin m→ℕ) (mI :∀m i₀,g7 (ch m i₀))
  (hge :∀m i₀ j,i₀≤ ch m i₀ j) :
  ∃ρ:RCPart1 𝕜,ρ.Valid S (V 𝕜 S) ∧ ρ.root=L ∧∀k < L,∃m i₁,ρ.label S k=m ∧
   N m≤ i₁ ∧∀j:Fin m,ρ.entry k j=s (ch m i₁ j):=
 ⟨GlidingPart1.record S L s N ch,GlidingPart1.record_valid hL hs jF mI hge,rfl,λ_ hk=>
  ⟨_,_,GlidingPart1.record_label hk.le,le_max_right _ _,λj=>GlidingPart1.record_entry hk j⟩⟩
omit [RCLike 𝕜] in
theorem vN {𝕜 E ι:Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] (A:Finset ι) (α β:ι→𝕜) (f:ι→c9 𝕜 E) (w:ι→E)
  (T:E→L[𝕜] E) :
  (∑ p∈A,α p•f p) (T (∑ q∈A,β q•w q)) =
   ∑ p∈A,∑ q∈A,α p*β q*f p (T (w q)):=by
 rw [_root_.sum_apply]
 refine a9 rfl λp _=>?_
 rw [smul_apply,map_sum,map_sum,smul_eq_mul,mul_sum]
 refine a9 rfl λq _=>?_
 rw [map_smul,map_smul,smul_eq_mul];ring
theorem jS (T:SP 𝕜 S→L[𝕜] SP 𝕜 S) (P:ℕ→ℕ)
    (hP :∀m,qy m+S.t₀+m ^ 10 < P m) {ρ:RCPart1 𝕜} (hρ:ρ.Valid S (V 𝕜 S))
    (hx :∀k < ρ.root,∀j < ρ.label S k,‖ι 𝕜 S (ρ.entry k j).x‖≤1)
    (p1 :∀k < ρ.root,qG S (ρ.label S k) (P (ρ.label S k))
      λj=>ι 𝕜 S (ρ.entry k j).x)
    (pS :∀k < ρ.root,∀j < ρ.label S k,P (ρ.label S k) < (ρ.entry k j).I.lo)
    {r:ℝ} (hre :∀k < ρ.root,∀j < ρ.label S k,
      r≤ RCLike.re (q8 𝕜 S (ρ.entry k j).d (T (ι 𝕜 S (ρ.entry k j).x)))) :
    r*(bL ρ.root ^ 2*ρ.root)≤‖T‖:=by
  classical
  set L:=ρ.root with hLdef
  set A:Finset (Σ _:ℕ,ℕ):=(range L).sigma λk=>range (ρ.label S k)
    with hAdef
  set c:(Σ _:ℕ,ℕ)→ℝ:=λp=>bL L*(ρ.label S p.1:ℝ) ^ (-(1/2:ℝ)) with hcdef
  set D:(Σ _:ℕ,ℕ)→(Σ _:ℕ,ℕ)→𝕜:=λp q=>
    q8 𝕜 S (ρ.entry p.1 p.2).d (T (ι 𝕜 S (ρ.entry q.1 q.2).x)) with hDdef
  obtain ⟨θ,hθ,hle⟩:=jw A (λp q=>((c p*c q:ℝ):𝕜)*D p q)
  set θ':ℕ→ℕ→𝕜:=λk j=>θ ⟨k,j⟩ with hθ'def
  have hθ' :∀k j,θ' k j=1 ∨ θ' k j=-1:=λk j=>hθ _
  obtain ⟨a,ha,haf⟩:=ue S hρ θ' hθ'
  rw [← hLdef] at haf
  set H:ℕ→Finset ℕ:=λk=>range (ρ.label S k) with hHdef
  have hu:=ks S P hP hρ hx p1 pS H (λk=>subset_rfl) θ' hθ'
  have hf:q8 𝕜 S a.f =
      ∑ p∈A,(((c p:ℝ):𝕜)*θ p)•q8 𝕜 S (ρ.entry p.1 p.2).d:=by
    rw [haf,hAdef,sum_sigma];simp only [map_smul,map_sum,smul_sum,smul_smul]
    refine a9 rfl λk _=>a9 rfl λj _=>?_
    simp only [hcdef,hθ'def,ofReal_mul];congr 1;ring
  have hv:ι 𝕜 S (yI S ρ H θ') =
      ∑ q∈A,(((c q:ℝ):𝕜)*θ q)•ι 𝕜 S (ρ.entry q.1 q.2).x:=by
    rw [yI,hAdef,sum_sigma];simp only [map_smul,map_sum,smul_sum,smul_smul];rfl
  have pG:q8 𝕜 S a.f (T (ι 𝕜 S (yI S ρ H θ'))) =
      ∑ p∈A,∑ q∈A,θ p*θ q*(((c p*c q:ℝ):𝕜)*D p q):=by
    rw [hf,hv,vN]
    refine a9 rfl λp _=>a9 rfl λq _=>?_
    simp only [hDdef,ofReal_mul];ring
  have vR:‖q8 𝕜 S a.f (T (ι 𝕜 S (yI S ρ H θ')))‖≤‖T‖:=
    calc _≤‖q8 𝕜 S a.f‖*‖T (ι 𝕜 S (yI S ρ H θ'))‖:=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤1*(‖T‖*1):=c3 (qP ha) (T.le_opNorm_of_le hu)
          (a6 _) g2
      _ =‖T‖:=by ring
  have pB :∀k,(0:ℝ) < ρ.label S k:=λk=>by
    exact_mod_cast c7 (by norm_num) (hρ.ibl k).isLabel.two_le
  have bd:r*(bL L ^ 2*L)≤∑ p∈A,RCLike.re (((c p*c p:ℝ):𝕜)*D p p):=by
    have zi :∀p∈A,r*(bL L ^ 2*((ρ.label S p.1:ℝ))⁻¹)≤
        RCLike.re (((c p*c p:ℝ):𝕜)*D p p):=by
      intro p hp
      rw [hAdef,mem_sigma,mem_range,mem_range] at hp
      have hm:=pB p.1
      have hcc:c p*c p=bL L ^ 2*((ρ.label S p.1:ℝ))⁻¹:=by
        simp only [hcdef]
        rw [show bL L*(ρ.label S p.1:ℝ) ^ (-(1/2:ℝ)) *
            (bL L*(ρ.label S p.1:ℝ) ^ (-(1/2:ℝ)))=bL L ^ 2 *
            ((ρ.label S p.1:ℝ) ^ (-(1/2:ℝ))*(ρ.label S p.1:ℝ) ^ (-(1/2:ℝ))) by ring,
          ← rpow_add hm]
        norm_num [rpow_neg_one]
      rw [hcc,re_ofReal_mul,mul_comm r]
      exact a1 (hre p.1 hp.1 p.2 hp.2)
        (a8 (sq_nonneg _) (inv_nonneg.2 hm.le))
    have wP:∑ p∈A,r*(bL L ^ 2*((ρ.label S p.1:ℝ))⁻¹)=r*(bL L ^ 2*L):=by
      rw [hAdef,sum_sigma]
      have :∀k∈range L,∑ j∈H k,r*(bL L ^ 2*((ρ.label S k:ℝ))⁻¹) =
          r*bL L ^ 2:=by
        intro k _
        have hm:=(pB k).ne'
        rw [sum_const,hHdef,card_range,nsmul_eq_mul];field_simp
      rw [sum_congr rfl this,sum_const,card_range,nsmul_eq_mul];ring
    rw [← wP]
    exact a0 zi
  calc r*(bL L ^ 2*L)≤∑ p∈A,RCLike.re (((c p*c p:ℝ):𝕜)*D p p):=bd
    _ ≤ RCLike.re (∑ p∈A,∑ q∈A,θ p*θ q*(((c p*c q:ℝ):𝕜)*D p q)):=hle
    _ =RCLike.re (q8 𝕜 S a.f (T (ι 𝕜 S (yI S ρ H θ')))):=by rw [pG]
    _ ≤‖q8 𝕜 S a.f (T (ι 𝕜 S (yI S ρ H θ')))‖:=re_le_norm _
    _ ≤‖T‖:=vR
theorem pO {L:ℕ} (hL:0 < L):bL L ^ 2*L=DN L ^ (1/4:ℝ):=by
 have hL':(0:ℝ) < L:=by exact_mod_cast hL
 have h1:((L:ℝ) ^ (-(1/2:ℝ))) ^ 2=(L:ℝ)⁻¹:=by
  rw [← rpow_natCast,← rpow_mul hL'.le]; norm_num [rpow_neg_one]
 have h2:(DN L ^ (1/8:ℝ)) ^ 2=DN L ^ (1/4:ℝ):=by
  rw [← rpow_natCast,← rpow_mul (qz L).le]; norm_num
 rw [bL,mul_pow,h1,h2];field_simp
theorem uk (t₀:ℕ) (C:ℝ) {r:ℝ} (hr:0 < r) :
  ∃L,u1 t₀ L ∧ C < r*DN L ^ (1/4:ℝ):=by
 have h1:Tendsto (ji t₀) atTop atTop:=
  tendsto_atTop_mono (λk=>by
   show k≤ label t₀ (2*k)
   have:=pg t₀ (2*k)
   omega) tendsto_id
 have h2:Tendsto (λk=>r*DN (ji t₀ k) ^ (1/4:ℝ)) atTop atTop:=
  Tendsto.const_mul_atTop hr
   ((tendsto_rpow_atTop (by norm_num)).comp (wd.comp h1))
 obtain ⟨k,hk⟩:=(h2.eventually_gt_atTop C).exists
 exact ⟨ji t₀ k,⟨k,rfl⟩,hk⟩
theorem m4 (T:SP 𝕜 S→L[𝕜] SP 𝕜 S) (s₀:ℕ→EntryPart1 𝕜)
  (hv :∀i,(s₀ i).Valid S (V 𝕜 S)) (hx :∀i,‖ι 𝕜 S (s₀ i).x‖≤1)
  (hI:Tendsto (λi=>(s₀ i).I.lo) atTop atTop) {r:ℝ} (hr:0 < r)
  (hre :∀i,r≤ RCLike.re (q8 𝕜 S (s₀ i).d (T (ι 𝕜 S (s₀ i).x)))):False:=by
 classical
 obtain ⟨φ₁,hφ₁,jF₁⟩:=wU hI
 obtain ⟨φ₂,hφ₂,P,hP⟩:=mw S (λi=>ι 𝕜 S (s₀ (φ₁ i)).x) (λi=>hx _)
 set s:ℕ→EntryPart1 𝕜:=λi=>s₀ (φ₁ (φ₂ i)) with hsdef
 have tt :∀i i',i < i' →(s i).I.Precedes (s i').I:=λi i' h=>
  jF₁ _ _ (hφ₂ h)
 have bu:Tendsto (λi=>(s i).I.lo) atTop atTop:=
  hI.comp (hφ₁.comp hφ₂).tendsto_atTop
 set P':ℕ→ℕ:=λm=> if qm S.t₀ m then P m else qy m+S.t₀+m ^ 10+1
  with hP'def
 have hP' :∀m,qy m+S.t₀+m ^ 10 < P' m:=λm=>by
  by_cases h:qm S.t₀ m
  ·simp only [hP'def,ite_eq_leftPart1 h]; exact (hP m h).1
  ·simp only [hP'def,ite_eq_rightPart1 h]; omega
 choose ψ hψmono hψge hψsel using λm (h:qm S.t₀ m) i₀=>(hP m h).2 i₀
 set ch:(m:ℕ)→ℕ→Fin m→ℕ:=λm i₀=>
  if h:qm S.t₀ m then ψ m h i₀ else λj=>i₀+j with hchdef
 have t8 :∀m i₀,g7 (ch m i₀):=λm i₀=>by
  by_cases h:qm S.t₀ m
  ·simp only [hchdef,dite_eq_leftPart1 h]; exact hψmono m h i₀
  ·simp only [hchdef,dite_eq_rightPart1 h]
   intro a b hab
   have:(a:ℕ) < b:=hab
   show i₀+(a:ℕ) < i₀+b
   omega
 have te :∀m i₀ j,i₀≤ ch m i₀ j:=λm i₀ j=>by
  by_cases h:qm S.t₀ m
  ·simp only [hchdef,dite_eq_leftPart1 h]; exact hψge m h i₀ j
  ·simp only [hchdef,dite_eq_rightPart1 h]; omega
 choose N hN using λm=>eventually_atTop.1 (bu.eventually_gt_atTop (P' m))
 obtain ⟨L,hL,hLT⟩:=uk S.t₀ ‖T‖ hr
 obtain ⟨ρ,hρ,zM,hent⟩:=
  vx S hL s (λi=>hv _) tt N ch t8 te
 have tI:=jS S T P' hP' hρ ?_ ?_ ?_ ?_ (r:=r)
 ·rw [zM,pO (lt_of_lt_of_le two_pos hL.isLabel.two_le)] at tI
  linarith
 ·intro k hk j hj
  obtain ⟨m,i₁,hm,-,hj'⟩:=hent k (zM ▸ hk)
  rw [hm] at hj;rw [show ρ.entry k j=_ from hj' ⟨j,hj⟩]
  exact hx _
 ·intro k hk
  obtain ⟨m,i₁,hm,-,hj'⟩:=hent k (zM ▸ hk)
  have hb:qm S.t₀ m:=hm ▸ hρ.ibl k
  rw [hm]
  have bX:P' m=P m:=ite_eq_leftPart1 hb
  have d4:(λj:Fin m=>ι 𝕜 S (ρ.entry k j).x) =
    λj=>ι 𝕜 S (s₀ (φ₁ (φ₂ (ψ m hb i₁ j)))).x:=by
   funext j
   rw [hj' j];simp only [hsdef,hchdef,dite_eq_leftPart1 hb]
  rw [bX,d4]
  exact hψsel m hb i₁
 ·intro k hk j hj
  obtain ⟨m,i₁,hm,hNm,hj'⟩:=hent k (zM ▸ hk)
  rw [hm] at hj ⊢;rw [show ρ.entry k j=_ from hj' ⟨j,hj⟩]
  exact hN m _ (hNm.trans (te m i₁ _))
 ·intro k hk j hj
  obtain ⟨m,i₁,hm,-,hj'⟩:=hent k (zM ▸ hk)
  rw [hm] at hj;rw [show ρ.entry k j=_ from hj' ⟨j,hj⟩]
  exact hre _
theorem wu (T:SP 𝕜 S→L[𝕜] SP 𝕜 S) (e:ℕ→EntryPart1 𝕜)
  (he :∀i,(e i).Valid S (V 𝕜 S)) (hx :∀i,‖ι 𝕜 S (e i).x‖≤1)
  (hI:Tendsto (λi=>(e i).I.lo) atTop atTop) :
  Tendsto (λi=>q8 𝕜 S (e i).d (T (ι 𝕜 S (e i).x))) atTop (𝓝 0):=by
 set f:ℕ→𝕜:=λi=>q8 𝕜 S (e i).d (T (ι 𝕜 S (e i).x)) with hfdef
 have key :∀c:𝕜,c∈F₀ 𝕜 S→‖c‖≤1→∀ε > 0,
   ¬∃ᶠ i in atTop,ε≤ RCLike.re (c*f i):=by
  intro c hc hc1 ε hε hfr
  obtain ⟨φ,hφ,hφP⟩:=extraction_of_frequently_atTop hfr
  refine m4 S T (λi=>(e (φ i)).smulX c) (λi=>(he (φ i)).smulX S hc)
   (λi=>?_) (hI.comp hφ.tendsto_atTop) hε (λi=>?_)
  ·rw [EntryPart1.smulX_x,map_smul,norm_smul]
   exact (c3 hc1 (hx _) (a6 _) g2).trans (by norm_num)
  ·simp only [EntryPart1.smulX_x,EntryPart1.smulX_d,map_smul,smul_eq_mul]
   exact hφP i
 rw [Metric.tendsto_atTop]
 intro ε hε
 by_contra hcon
 push Not at hcon
 have hfr :∃ᶠ i in atTop,ε≤‖f i‖:=frequently_atTop.2 λN=>by
  obtain ⟨n,hn,hd⟩:=hcon N
  exact ⟨n,hn,by rwa [dist_zero_right] at hd⟩
 have h4:=hfr.mono λi hi=>pm hε hi
 rw [frequently_or_distrib,frequently_or_distrib,frequently_or_distrib] at h4
 have hI1:‖(RCLike.I:𝕜)‖≤1:=by rw [norm_I]; split_ifs <;> norm_num
 rcases h4 with h | h | h | h
 ·exact key 1 (one_mem _) (by rw [norm_one]) _ (half_pos hε) h
 ·exact key (-1) (neg_mem (one_mem _)) (by rw [norm_neg,norm_one]) _ (half_pos hε) h
 ·exact key (-RCLike.I) (neg_mem (ux₀ S)) (by rw [norm_neg]; exact hI1) _ (half_pos hε) h
 ·exact key RCLike.I (ux₀ S) hI1 _ (half_pos hε) h
end NAPart1.CN
end
section
open Filter Topology
namespace NAPart1.CN
variable {𝕜:Type*} [RCLike 𝕜] (S:Setup)
theorem pa (t₀:ℕ):Tendsto (lev t₀) atTop atTop:=by
 refine tendsto_atTop_atTop.2 λb=>⟨q5 t₀ b,λj hj=>?_⟩
 by_contra h
 push Not at h
 have h1:=qw t₀ j
 have h2:=qs t₀ (show lev t₀ j+1≤ b by omega)
 omega
theorem m5 {t₀ t:ℕ} (ht:t₀≤ t):lev t₀ (q5 t₀ t)=t:=by
 simpa using jl (c:=0) ht (pow_pos (by norm_num) t)
theorem mf₀:(1/2:𝕜)∈F₀ 𝕜 S:=div_mem (one_mem _) (ofNat_mem _ 2)
def zc (I:LIPart1) (a:qN 𝕜) (y:ℕ→₀ 𝕜) (k:ℕ) (b σ:𝕜):EntryPart1 𝕜:=
 ⟨I,(1/2:𝕜)•y+(σ*b/2)•Finsupp.single k 1,![1/2,-σ/2],
  ![a,qr 𝕜 S k]⟩
variable {S}
theorem vy (I:LIPart1) (a:qN 𝕜) (y:ℕ→₀ 𝕜) (k:ℕ) (b σ:𝕜) :
  (zc S I a y k b σ).x=(1/2:𝕜)•y+(σ*b/2)•Finsupp.single k 1:=rfl
theorem mg (I:LIPart1) (a:qN 𝕜) (y:ℕ→₀ 𝕜) (k:ℕ) (b σ:𝕜) :
  (zc S I a y k b σ).d=(1/2:𝕜)•a.f+(-σ/2)•Finsupp.single k 1:=by
 simp [EntryPart1.d,zc,Fin.sum_univ_two,qr]
theorem m6 {I:LIPart1} {a:qN 𝕜} {y:ℕ→₀ 𝕜} {k:ℕ} {b σ:𝕜}
  (hσ:σ=1 ∨ σ=-1) (ht₀:S.t₀≤ I.lo) (ha:a∈V 𝕜 S) (haI:a.I⊆I)
  (hkI:lev S.t₀ k∈I) (hy:y.support⊆I.coords S.t₀) (hyF :∀j,y j∈F₀ 𝕜 S)
  (hb:b∈F₀ 𝕜 S) (hak:a.f k=0) (hyk:y k=0) (pU:pair a.f y=b) :
  (zc S I a y k b σ).Valid S (V 𝕜 S):=by
 classical
 have hσF:σ∈F₀ 𝕜 S:=by
  rcases hσ with rfl | rfl
  exacts [one_mem _,neg_mem (one_mem _)]
 have hσn:‖σ‖=1:=by rcases hσ with rfl | rfl <;> simp
 refine ⟨ht₀,?_,λj=>?_,λi=>?_,?_,
  λi _=>?_,λi _=>?_,?_⟩
 ·intro j hj
  rw [vy] at hj
  rcases mem_union.1 (Finsupp.support_add hj) with h | h
  ·exact hy (Finsupp.support_smul h)
  ·have h':=Finsupp.support_single_subset (Finsupp.support_smul h)
   rw [mem_singleton] at h'
   subst h'
   exact LIPart1.mem_coords.2 hkI
 ·rw [vy]
  simp only [Finsupp.coe_add,Finsupp.coe_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
   Finsupp.single_apply]
  refine add_mem (mul_mem (mf₀ S) (hyF j)) (mul_mem ?_ ?_)
  ·exact div_mem (mul_mem hσF hb) (ofNat_mem _ 2)
  ·split_ifs
   exacts [one_mem _,zero_mem _]
 ·fin_cases i
  ·exact mf₀ S
  ·exact div_mem (neg_mem hσF) (ofNat_mem _ 2)
 ·simp only [zc,Matrix.cons_val_zero,Matrix.cons_val_one,norm_div,norm_neg,hσn]
  norm_num
 ·fin_cases i
  ·exact ha
  ·exact qi k
 ·fin_cases i
  ·exact haI
  ·exact ⟨hkI.1,hkI.2⟩
 ·rw [mg,vy]
  simp only [vC,yL,qM,qt,
   pair_single_left,pair_single_right,Finsupp.coe_add,Finsupp.coe_smul,Pi.add_apply,
   Pi.smul_apply,smul_eq_mul,Finsupp.single_eq_same,hak,hyk,pU]
  rcases hσ with rfl | rfl <;> ring
theorem jy (I:LIPart1) (a:qN 𝕜) {y:ℕ→₀ 𝕜} (k:ℕ) {b σ:𝕜}
    (hσ:σ=1 ∨ σ=-1) (hy:‖ι 𝕜 S y‖≤1) (hb:‖b‖≤1) :
    ‖ι 𝕜 S (zc S I a y k b σ).x‖≤1:=by
  have hσn:‖σ‖=1:=by rcases hσ with rfl | rfl <;> simp
  rw [vy,map_add,map_smul,map_smul]
  calc _≤‖(1/2:𝕜)•ι 𝕜 S y‖+‖(σ*b/2)•ι 𝕜 S (Finsupp.single k 1)‖:=
        c6 _ _
    _ =1/2*‖ι 𝕜 S y‖+‖b‖/2:=by
        simp only [norm_smul,norm_ι_single,norm_div,norm_mul,hσn,norm_one,
          RCLike.norm_ofNat]
        ring
    _ ≤1/2*1+1/2:=by gcongr
    _ =1:=by norm_num
theorem mV (T:SP 𝕜 S→L[𝕜] SP 𝕜 S) (I:LIPart1) (a:qN 𝕜)
  (y:ℕ→₀ 𝕜) (k:ℕ) (b:𝕜) :
  q8 𝕜 S (zc S I a y k b 1).d (T (ι 𝕜 S (zc S I a y k b 1).x)) +
   q8 𝕜 S (zc S I a y k b (-1)).d (T (ι 𝕜 S (zc S I a y k b (-1)).x)) =
  (q8 𝕜 S a.f (T (ι 𝕜 S y)) -
   b*qc 𝕜 S k (T (ι 𝕜 S (Finsupp.single k 1))))/2:=by
 simp only [mg,vy,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,
  ← zx]
 ring
theorem uK (T:SP 𝕜 S→L[𝕜] SP 𝕜 S) {I:ℕ→LIPart1}
  {a:ℕ→qN 𝕜} {y:ℕ→ℕ→₀ 𝕜} {k:ℕ→ℕ} {b:ℕ→𝕜} (ha :∀i,a i∈V 𝕜 S)
  (haI :∀i,(a i).I⊆I i) (hkI :∀i,lev S.t₀ (k i)∈I i)
  (hy :∀i,(y i).support⊆(I i).coords S.t₀) (hyF :∀i j,y i j∈F₀ 𝕜 S)
  (hb :∀i,b i∈F₀ 𝕜 S) (hak :∀i,(a i).f (k i)=0) (hyk :∀i,y i (k i)=0)
  (pU :∀i,pair (a i).f (y i)=b i) (hy1 :∀i,‖ι 𝕜 S (y i)‖≤1)
  (hb1 :∀i,‖b i‖≤1) (ht₀ :∀i,S.t₀≤(I i).lo)
  (hI:Tendsto (λi=>(I i).lo) atTop atTop) :
  Tendsto (λi=>q8 𝕜 S (a i).f (T (ι 𝕜 S (y i))) -
   b i*qc 𝕜 S (k i) (T (ι 𝕜 S (Finsupp.single (k i) 1)))) atTop (𝓝 0):=by
 have h :∀σ:𝕜,(σ=1 ∨ σ=-1)→Tendsto (λi=>
   q8 𝕜 S (zc S (I i) (a i) (y i) (k i) (b i) σ).d
    (T (ι 𝕜 S (zc S (I i) (a i) (y i) (k i) (b i) σ).x))) atTop (𝓝 0):=
  λσ hσ=>wu S T _
   (λi=>m6 hσ (ht₀ i) (ha i) (haI i) (hkI i) (hy i) (hyF i) (hb i) (hak i)
    (hyk i) (pU i))
   (λi=>jy _ _ _ hσ (hy1 i) (hb1 i)) hI
 have h2:=((h 1 (Or.inl rfl)).add (h (-1) (Or.inr rfl))).const_mul 2
 rw [add_zero,mul_zero] at h2
 refine h2.congr λi=>?_
 rw [mV];ring
variable (S)
theorem m7 (T:SP 𝕜 S→L[𝕜] SP 𝕜 S) :
  CauchySeq λj=>qc 𝕜 S j (T (ι 𝕜 S (Finsupp.single j 1))):=by
 classical
 rw [Metric.cauchySeq_iff']
 intro ε hε
 by_contra hcon
 push Not at hcon
 choose n hn t9 using hcon
 have hne :∀N,n N≠N:=λN h=>by
  have:=t9 N
  rw [h,dist_self] at this;linarith
 have vX:=uK T
  (I:=λN=>LIPart1.hull (.single (lev S.t₀ (n N))) (.single (lev S.t₀ N)))
  (a:=λN=>qr 𝕜 S (n N)) (y:=λN=>Finsupp.single (n N) 1) (k:=λN=>N)
  (b:=λ_=>1) (λN=>qi _)
  (λN=>LIPart1.l6 _ _)
  (λN=>LIPart1.lc (LIPart1.l7 _ _)
   (LIPart1.la _ _))
  (λN=>Finsupp.support_single_subset.trans (singleton_subset_iff.2
   (LIPart1.lb (LIPart1.l6 _ _)
    (LIPart1.l9 _ _))))
  (λN j=>by
   simp only [Finsupp.single_apply]
   split_ifs
   exacts [one_mem _,zero_mem _])
  (λ_=>one_mem _)
  (λN=>by simp [qr,hne N])
  (λN=>by simp [hne N])
  (λN=>by simp [qr])
  (λN=>(norm_ι_single _).le) (λ_=>by rw [norm_one])
  (λN=>le_min (t₀_le_lev _ _) (t₀_le_lev _ _))
  (tendsto_atTop_mono (λN=>le_min (t3 _ (hn N)) le_rfl) (pa S.t₀))
 obtain ⟨N₀,hN₀⟩:=Metric.tendsto_atTop.1 vX ε hε
 have h1:=hN₀ N₀ le_rfl
 have h2:ε≤ dist (qc 𝕜 S (n N₀) (T (ι 𝕜 S (Finsupp.single (n N₀) 1))))
   (qc 𝕜 S N₀ (T (ι 𝕜 S (Finsupp.single N₀ 1)))):=t9 N₀
 have h3:q8 𝕜 S (qr 𝕜 S (n N₀)).f=qc 𝕜 S (n N₀):=
  (zx _).symm
 rw [dist_zero_right,h3,one_mul,← dist_eq_norm] at h1;linarith
theorem m8 (T:SP 𝕜 S→L[𝕜] SP 𝕜 S) {c:𝕜}
  (hc:Tendsto (λj=>qc 𝕜 S j (T (ι 𝕜 S (Finsupp.single j 1)))) atTop (𝓝 c))
  (x:ℕ→ℕ→₀ 𝕜) (l:ℕ→ℕ) (v:ℕ→↥(V 𝕜 S)) (hl:Tendsto l atTop atTop)
  (hxF :∀i j,x i j∈F₀ 𝕜 S) (hxl :∀i,∀j∈(x i).support,l i < lev S.t₀ j)
  (hx1 :∀i,‖ι 𝕜 S (x i)‖≤1) (hv:qX S v) :
  Tendsto (λi=>q0 𝕜 S (v i)
   ((T-c•ContinuousLinearMap.id 𝕜 (SP 𝕜 S)) (ι 𝕜 S (x i)))) atTop (𝓝 0):=by
 classical
 have td :∀i,(v i).1.Basic S:=λi=>q2 S _ (v i).2
 set B:ℕ→ℕ:=λi=>(v i).1.I.hi+(x i).support.sup (lev S.t₀)+S.t₀+1 with hBdef
 set k:ℕ→ℕ:=λi=>q5 S.t₀ (B i) with hkdef
 have tp :∀i,lev S.t₀ (k i)=B i:=λi=>m5 (by simp only [hBdef]; omega)
 have bK :∀i,min (v i).1.I.lo (max (l i+1) S.t₀)≤ B i:=λi=>by
  have:=(v i).1.I.lo_le_hi
  have:=min_le_left (v i).1.I.lo (max (l i+1) S.t₀)
  simp only [hBdef];omega
 set I:ℕ→LIPart1:=λi=>⟨min (v i).1.I.lo (max (l i+1) S.t₀),B i,bK i⟩
  with hIdef
 set b:ℕ→𝕜:=λi=>pair (v i).1.f (x i) with hbdef
 have dg:=uK T (I:=I) (a:=λi=>(v i).1) (y:=x) (k:=k) (b:=b)
  (λi=>(v i).2)
  (λi=>⟨min_le_left _ _,by simp only [hIdef,hBdef]; omega⟩)
  (λi=>by rw [tp]; exact ⟨bK i,le_rfl⟩)
  (λi j hj=>by
   have h1:=hxl i j hj
   have h2:=t₀_le_lev S.t₀ j
   have h3:lev S.t₀ j≤(x i).support.sup (lev S.t₀):=le_sup hj
   refine LIPart1.mem_coords.2 ⟨?_,?_⟩
   ·exact (min_le_right _ _).trans (max_le (by omega) h2)
   ·simp only [hIdef,hBdef]
    omega)
  hxF
  (λi=>by
   show pair (v i).1.f (x i)∈F₀ 𝕜 S
   rw [yi _ _ subset_rfl]
   exact sum_mem λj _=>mul_mem (mem_F₀_of_mem_V S (v i).2 j) (hxF i j))
  (λi=>(td i).support_I λh=>by
   have h':=(LIPart1.mem_coords.1 h).2
   rw [tp] at h';simp only [hBdef] at h'
   omega)
  (λi=>by
   by_contra h
   have h3:lev S.t₀ (k i)≤(x i).support.sup (lev S.t₀):=
    le_sup (Finsupp.mem_support_iff.2 h)
   rw [tp] at h3;simp only [hBdef] at h3
   omega)
  (λi=>rfl) hx1 (λi=>(qDι (v i).2 (x i)).trans (hx1 i))
  (λi=>le_min (td i).t₀_le (le_max_right _ _))
  (tendsto_atTop.2 λN=>((hv.eventually_ge_atTop N).and
   ((tendsto_atTop_mono (λi=>(Nat.le_succ _).trans (le_max_left _ _)) hl).eventually_ge_atTop
    N)).mono λi h=>le_min h.1 h.2)
 have hk:Tendsto k atTop atTop:=tendsto_atTop_mono (λi=>by
  have:=zP S.t₀ (B i)
  have:=(v i).1.I.lo_le_hi
  simp only [hkdef,hBdef] at *
  omega) hv
 have h2:Tendsto (λi=>b i*(qc 𝕜 S (k i) (T (ι 𝕜 S (Finsupp.single (k i) 1)))-c))
   atTop (𝓝 0):=by
  have hT:Tendsto (λi=>‖qc 𝕜 S (k i) (T (ι 𝕜 S (Finsupp.single (k i) 1)))-c‖)
    atTop (𝓝 0):=by
   have:=(tendsto_sub_nhds_zero_iff.2 (hc.comp hk)).norm
   rwa [norm_zero] at this
  refine squeeze_zero_norm (λi=>?_) hT
  ·rw [norm_mul]
   exact mul_le_of_le_one_left (a6 _)
    ((qDι (v i).2 (x i)).trans (hx1 i))
 have h3:=dg.add h2
 rw [add_zero] at h3
 refine h3.congr λi=>?_
 have hev:q0 𝕜 S (v i)=q8 𝕜 S (v i).1.f:=(qZ (v i).2).symm
 simp only [sub_apply,smul_apply,ContinuousLinearMap.id_apply,map_sub,map_smul,
  smul_eq_mul,atomEval_ι,hbdef]
 rw [hev];ring
theorem wb (T:SP 𝕜 S→L[𝕜] SP 𝕜 S) :
  ∃c:𝕜,Tendsto (λj=>qc 𝕜 S j (T (ι 𝕜 S (Finsupp.single j 1)))) atTop (𝓝 c) ∧
   ∀(x:ℕ→ℕ→₀ 𝕜) (l:ℕ→ℕ) (v:ℕ→↥(V 𝕜 S)),Tendsto l atTop atTop→
    (∀i j,x i j∈F₀ 𝕜 S)→(∀i,∀j∈(x i).support,l i < lev S.t₀ j)→
    (∀i,‖ι 𝕜 S (x i)‖≤1)→qX S v→
    Tendsto (λi=>q0 𝕜 S (v i)
     ((T-c•ContinuousLinearMap.id 𝕜 (SP 𝕜 S)) (ι 𝕜 S (x i)))) atTop (𝓝 0):=by
 obtain ⟨c,hc⟩:=cauchySeq_tendsto_of_complete (m7 S T)
 exact ⟨c,hc,λx l v hl hxF hxl hx1 hv=>m8 S T hc x l v hl hxF hxl hx1 hv⟩
end NAPart1.CN
end
section
open Filter Topology
namespace NAPart1.CN
section Criterion
variable {𝕜:Type*} [RCLike 𝕜] {E:Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
theorem yV [TopologicalSpace.SeparableSpace E]
  (hE:IsReflexive 𝕜 E) (K:E→L[𝕜] E)
  (hK :∀u:ℕ→E,WeakTendsto 𝕜 u 0→Tendsto (λn=>K (u n)) atTop (𝓝 0)) :
  IsCompactOperator K:=by
 refine (isCompactOperator_iff_image_closedBall_subset_compact (K:E→ₗ[𝕜] E) one_pos).2
  ⟨K '' Metric.closedBall 0 1,IsSeqCompact.isCompact λx hx=>?_,subset_rfl⟩
 choose p hp hpx using hx
 obtain ⟨φ,p₀,hφ,hw,hp₀⟩:=z9 hE (C:=1)
  (λn=>mem_closedBall_zero_iff.1 (hp n))
 refine ⟨K p₀,⟨p₀,mem_closedBall_zero_iff.2 hp₀,rfl⟩,φ,hφ,?_⟩
 have h0:WeakTendsto 𝕜 (λn=>p (φ n)-p₀) 0:=λf=>by
  simpa [map_sub] using (hw f).sub_const (f p₀)
 have h1:=(hK _ h0).add_const (K p₀)
 simp only [map_sub,sub_add_cancel,zero_add] at h1
 exact h1.congr λn=>by rw [Function.comp_apply,hpx]
end Criterion
variable {𝕜:Type*} [RCLike 𝕜] (S:Setup)
theorem exists_F₀_approx (x:ℕ→₀ 𝕜) {δ:ℝ} (hδ:0 < δ) :
    ∃y:ℕ→₀ 𝕜,(∀j,y j∈F₀ 𝕜 S) ∧ ‖ι 𝕜 S y-ι 𝕜 S x‖ < δ:=by
  induction x using Finsupp.induction_linear generalizing δ with
  | zero=>exact ⟨0,λ_=>zero_mem _,by simpa using hδ⟩
  | add f g hf hg=>
    obtain ⟨y₁,hy₁,h₁⟩:=hf (half_pos hδ)
    obtain ⟨y₂,hy₂,h₂⟩:=hg (half_pos hδ)
    refine ⟨y₁+y₂,λj=>add_mem (hy₁ j) (hy₂ j),?_⟩
    calc ‖ι 𝕜 S (y₁+y₂)-ι 𝕜 S (f+g)‖ =
          ‖(ι 𝕜 S y₁-ι 𝕜 S f)+(ι 𝕜 S y₂-ι 𝕜 S g)‖:=by
          rw [map_add,map_add]; abel_nf
      _ ≤‖ι 𝕜 S y₁-ι 𝕜 S f‖+‖ι 𝕜 S y₂-ι 𝕜 S g‖:=c6 _ _
      _ < δ/2+δ/2:=add_lt_add h₁ h₂
      _ =δ:=add_halves δ
  | single a b=>
    obtain ⟨q,hq,hbq⟩:=(pK₀ S).exists_dist_lt b hδ
    refine ⟨Finsupp.single a q,λj=>?_,?_⟩
    · rw [Finsupp.single_apply]
      split_ifs
      exacts [hq,zero_mem _]
    · have h:Finsupp.single a q-Finsupp.single a b=(q-b)•Finsupp.single a (1:𝕜):=by
        rw [Finsupp.smul_single,smul_eq_mul,mul_one,Finsupp.single_sub]
      rw [← map_sub,h,map_smul,norm_smul,norm_ι_single,mul_one,← dist_eq_norm,dist_comm]
      exact hbq
theorem exists_F₀_approx_space (u:SP 𝕜 S) {δ:ℝ} (hδ:0 < δ) :
    ∃y:ℕ→₀ 𝕜,(∀j,y j∈F₀ 𝕜 S) ∧ ‖ι 𝕜 S y-u‖ < δ:=by
  obtain ⟨x,hx⟩:=(zSι (𝕜:=𝕜) (S:=S)).exists_dist_lt u (half_pos hδ)
  obtain ⟨y,hy,hxy⟩:=exists_F₀_approx S x (half_pos hδ)
  refine ⟨y,hy,?_⟩
  calc ‖ι 𝕜 S y-u‖≤‖ι 𝕜 S y-ι 𝕜 S x‖+‖ι 𝕜 S x-u‖:=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < δ/2+δ/2:=by
        rw [← dist_eq_norm (ι 𝕜 S x),dist_comm]
        exact add_lt_add hxy hx
    _ =δ:=add_halves δ
theorem lt_lev_of_levelStart_le {l j:ℕ} (hj:q5 S.t₀ (l+1)≤ j) :
  l < lev S.t₀ j:=by
 by_contra h
 push Not at h
 have h1:=qw S.t₀ j
 have h2:=qs S.t₀ (show lev S.t₀ j+1≤ l+1 by omega)
 omega
def wv (l:ℕ) (u:SP 𝕜 S):ℝ:=
 ∑ j∈range (q5 S.t₀ (l+1)),‖qc 𝕜 S j u‖
theorem um {u:ℕ→SP 𝕜 S} (hu:WeakTendsto 𝕜 u 0) (l:ℕ) :
  Tendsto (λn=>wv S l (u n)) atTop (𝓝 0):=by
 have:=tendsto_finsetSum (range (q5 S.t₀ (l+1)))
  λj _=>(hu (qc 𝕜 S j)).norm
 simpa [wv] using this
theorem jz (u:SP 𝕜 S) (l:ℕ) {δ:ℝ} (hδ:0 < δ) :
    ∃w:ℕ→₀ 𝕜,(∀j,w j∈F₀ 𝕜 S) ∧ (∀j∈w.support,l < lev S.t₀ j) ∧
      ‖ι 𝕜 S w-u‖≤ wv S l u+δ:=by
  classical
  set N:=q5 S.t₀ (l+1) with hN
  have hN1:(0:ℝ) < N+1:=by positivity
  obtain ⟨y,hyF,hy⟩:=exists_F₀_approx_space S u (div_pos hδ hN1)
  refine ⟨y.filter λj=>¬ j < N,λj=>?_,λj hj=>?_,?_⟩
  · rw [Finsupp.filter_apply]
    split_ifs <;> first | exact hyF j | exact zero_mem _
  · rw [Finsupp.support_filter,mem_filter] at hj
    exact lt_lev_of_levelStart_le S (not_lt.1 hj.2)
  · have yJ:ι 𝕜 S (y.filter λj=>¬ j < N) =
        ι 𝕜 S y-ι 𝕜 S (y.filter λj=>j < N):=by
      rw [eq_sub_iff_add_eq,← map_add,add_comm,Finsupp.filter_add_filter_not]
    have mF:‖ι 𝕜 S (y.filter λj=>j < N)‖≤ wv S l u+N*(δ/(N+1)):=by
      refine (norm_ι_le_sum _).trans ?_
      have kD:(y.filter λj=>j < N).support⊆range N:=by
        intro j hj
        rw [Finsupp.support_filter,mem_filter] at hj
        exact mem_range.2 hj.2
      calc ∑ j∈(y.filter λj=>j < N).support,‖(y.filter λj=>j < N) j‖
          ≤∑ j∈range N,‖(y.filter λj=>j < N) j‖:=
            a3 kD λ_ _ _=>a6 _
        _ ≤∑ j∈range N,(‖qc 𝕜 S j u‖+δ/(N+1)):=by
            refine a0 λj hj=>?_
            rw [Finsupp.filter_apply_pos (λj=>j < N) y (mem_range.1 hj),
              ← coordFun_ι (S:=S) j y]
            calc ‖qc 𝕜 S j (ι 𝕜 S y)‖ =
                  ‖qc 𝕜 S j u+qc 𝕜 S j (ι 𝕜 S y-u)‖:=by
                  rw [map_sub,add_sub_cancel]
              _ ≤‖qc 𝕜 S j u‖+‖qc 𝕜 S j (ι 𝕜 S y-u)‖:=c6 _ _
              _ ≤‖qc 𝕜 S j u‖+δ/(N+1):=by
                  gcongr
                  exact (qV ⟨qr 𝕜 S j,qi j⟩ _).trans
                    hy.le
        _ =wv S l u+N*(δ/(N+1)):=by
            rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul];rfl
    rw [yJ]
    calc ‖ι 𝕜 S y-ι 𝕜 S (y.filter λj=>j < N)-u‖≤
          ‖ι 𝕜 S y-u‖+‖ι 𝕜 S (y.filter λj=>j < N)‖:=by
          rw [sub_right_comm]
          exact norm_sub_le _ _
      _ ≤δ/(N+1)+(wv S l u+N*(δ/(N+1))):=c5 hy.le mF
      _ =wv S l u+δ:=by field_simp; ring
theorem jc (y:SP 𝕜 S) :∃a:↥(V 𝕜 S),‖y‖≤2*‖q0 𝕜 S a y‖:=by
 by_contra h
 push Not at h
 have h1:‖y‖≤‖y‖/2:=vm (by positivity) λa=>by linarith [h a]
 have h2:=h ⟨qr 𝕜 S 0,qi 0⟩
 have h3:=a6 (q0 𝕜 S ⟨qr 𝕜 S 0,qi 0⟩ y)
 linarith
def jT (K:SP 𝕜 S→L[𝕜] SP 𝕜 S):Prop:=
 ∀(x:ℕ→ℕ→₀ 𝕜) (l:ℕ→ℕ) (v:ℕ→↥(V 𝕜 S)),Tendsto l atTop atTop→
  (∀i j,x i j∈F₀ 𝕜 S)→(∀i,∀j∈(x i).support,l i < lev S.t₀ j)→
  (∀i,‖ι 𝕜 S (x i)‖≤1)→qX S v→
  Tendsto (λi=>q0 𝕜 S (v i) (K (ι 𝕜 S (x i)))) atTop (𝓝 0)
theorem yO {K:SP 𝕜 S→L[𝕜] SP 𝕜 S}
    (hK:jT S K) {u:ℕ→SP 𝕜 S} (hu:WeakTendsto 𝕜 u 0)
    (hu1 :∀n,‖u n‖≤1/2):Tendsto (λn=>K (u n)) atTop (𝓝 0):=by
  by_contra hcon
  rw [Metric.tendsto_atTop] at hcon
  push Not at hcon
  obtain ⟨ε,hε,hfr⟩:=hcon
  have hfr' :∃ᶠ n in atTop,ε≤‖K (u n)‖:=frequently_atTop.2 λN=>by
    obtain ⟨n,hn,h⟩:=hfr N
    exact ⟨n,hn,by rwa [dist_zero_right] at h⟩
  obtain ⟨φ₀,hφ₀,hKu⟩:=extraction_of_frequently_atTop hfr'
  have hu₀:WeakTendsto 𝕜 (u ∘ φ₀) 0:=hu.comp_strictMono hφ₀
  set r:ℕ→ℝ:=λn=>1/((n:ℝ)+1) with hrdef
  have hr0 :∀n,0 < r n:=λn=>by positivity
  have hr1 :∀n,r n≤1:=λn=>by
    simp only [hrdef]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n:(0:ℝ)≤ n)]
  have hrt:Tendsto r atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ₁,hφ₁,mF⟩:=extraction_forall_of_eventually
    (P:=λl n=>wv S l ((u ∘ φ₀) n)≤ r l/4)
    λl=>(um S hu₀ l).eventually (Iic_mem_nhds (by have:=hr0 l; positivity))
  set u₂:ℕ→SP 𝕜 S:=λn=>u (φ₀ (φ₁ n)) with hu₂def
  have hu₂:WeakTendsto 𝕜 u₂ 0:=hu₀.comp_strictMono hφ₁
  choose w hwF hwl hw using λn=>
    jz S (u₂ n) n (δ:=r n/4) (by have:=hr0 n; positivity)
  have hwd :∀n,‖ι 𝕜 S (w n)-u₂ n‖≤ r n/2:=λn=>by
    have h1:=hw n
    have h2:wv S n (u₂ n)≤ r n/4:=mF n
    linarith
  have hw1 :∀n,‖ι 𝕜 S (w n)‖≤1:=λn=>by
    have h1:‖ι 𝕜 S (w n)‖≤‖u₂ n‖+‖ι 𝕜 S (w n)-u₂ n‖:=by
      calc ‖ι 𝕜 S (w n)‖=‖u₂ n+(ι 𝕜 S (w n)-u₂ n)‖:=by rw [add_sub_cancel]
        _ ≤ _:=c6 _ _
    have h2:=hwd n
    have h3:=hr1 n
    have h4:‖u₂ n‖≤1/2:=hu1 _
    linarith
  have hd:Tendsto (λn=>ι 𝕜 S (w n)-u₂ n) atTop (𝓝 0):=
    squeeze_zero_norm hwd (by simpa using hrt.div_const 2)
  have hww:WeakTendsto 𝕜 (λn=>ι 𝕜 S (w n)) 0:=λf=>by
    have h1:=(hu₂ f).add (ka (𝕜:=𝕜) hd f)
    rw [map_zero,add_zero] at h1;rw [map_zero]
    exact h1.congr λn=>by rw [← map_add,add_sub_cancel]
  have hKw :∀ᶠ n in atTop,ε/2≤‖K (ι 𝕜 S (w n))‖:=by
    have h1 :∀ᶠ n in atTop,‖K‖*(r n/2)≤ε/2:=by
      have:Tendsto (λn=>‖K‖*(r n/2)) atTop (𝓝 0):=by
        simpa using (hrt.div_const 2).const_mul ‖K‖
      exact this.eventually (Iic_mem_nhds (half_pos hε))
    refine h1.mono λn hn=>?_
    have h2:ε≤‖K (u₂ n)‖:=hKu (φ₁ n)
    have h3:‖K (ι 𝕜 S (w n))-K (u₂ n)‖≤‖K‖*(r n/2):=by
      rw [← map_sub]
      exact K.le_opNorm_of_le (hwd n)
    have h4:‖K (u₂ n)‖≤‖K (ι 𝕜 S (w n))‖+‖K (ι 𝕜 S (w n))-K (u₂ n)‖:=by
      calc ‖K (u₂ n)‖=‖K (ι 𝕜 S (w n))-(K (ι 𝕜 S (w n))-K (u₂ n))‖:=by
            rw [sub_sub_cancel]
        _ ≤ _:=norm_sub_le _ _
    linarith
  choose a ha using λn=>jc S (K (ι 𝕜 S (w n)))
  obtain ⟨φ₃,hφ₃,tl⟩:=yU S a
  set η:ℝ:=ε/(16*(‖K‖+1)) with hηdef
  have hK1:‖K‖+1≠0:=by positivity
  have hη:0 < η:=by positivity
  have hηK:η*‖K‖≤ε/16:=by
    have h1:η*(‖K‖+1)=ε/16:=by
      rw [hηdef];field_simp
    calc η*‖K‖≤η*(‖K‖+1):=by gcongr; linarith
      _ =ε/16:=h1
  obtain ⟨y,-,m,b,v,hv,hev⟩:=tl η hη
  have hZ :∀i,‖K (ι 𝕜 S (w (φ₃ i)))‖≤‖K‖:=λi=>by
    simpa using K.le_opNorm_of_le (hw1 (φ₃ i))
  have hy0:Tendsto (λi=>y (K (ι 𝕜 S (w (φ₃ i))))) atTop (𝓝 0):=by
    have:=(hww (y.comp K)).comp hφ₃.tendsto_atTop
    simpa [Function.comp_def] using this
  have hv0 :∀k,Tendsto (λi=>q0 𝕜 S (v k i) (K (ι 𝕜 S (w (φ₃ i))))) atTop
      (𝓝 0):=λk=>
    hK (λi=>w (φ₃ i)) φ₃ (v k) hφ₃.tendsto_atTop (λi j=>hwF _ j)
      (λi j hj=>hwl _ j hj) (λi=>hw1 _) (hv k)
  have hg:Tendsto (λi=>‖y (K (ι 𝕜 S (w (φ₃ i))))‖ +
      ∑ k,‖b k‖*‖q0 𝕜 S (v k i) (K (ι 𝕜 S (w (φ₃ i))))‖) atTop (𝓝 0):=by
    have:=hy0.norm.add
      (tendsto_finsetSum univ λk _=>(hv0 k).norm.const_mul ‖b k‖)
    simpa using this
  obtain ⟨i,hi1,hi2,hi3⟩:=((hφ₃.tendsto_atTop.eventually hKw).and
    (hev.and (hg.eventually (Iio_mem_nhds (by positivity:(0:ℝ) < ε/16))))).exists
  set Z:=K (ι 𝕜 S (w (φ₃ i))) with hZdef
  set D:=q0 𝕜 S (a (φ₃ i))-y-∑ k,b k•q0 𝕜 S (v k i) with hDdef
  have yJ:q0 𝕜 S (a (φ₃ i)) Z =
      D Z+y Z+∑ k,b k*q0 𝕜 S (v k i) Z:=by
    simp only [hDdef,sub_apply,_root_.sum_apply,smul_apply,smul_eq_mul];ring
  have hDZ:‖D Z‖≤η*‖K‖:=
    (D.le_opNorm Z).trans (c3 hi2 (hZ i) (a6 _) hη.le)
  have wP:‖∑ k,b k*q0 𝕜 S (v k i) Z‖≤
      ∑ k,‖b k‖*‖q0 𝕜 S (v k i) Z‖:=
    (c4 _ _).trans (le_of_eq (by simp only [norm_mul]))
  have vR:‖q0 𝕜 S (a (φ₃ i)) Z‖≤
      ‖D Z‖+‖y Z‖+‖∑ k,b k*q0 𝕜 S (v k i) Z‖:=by
    rw [yJ]
    exact (c6 _ _).trans (by gcongr; exact c6 _ _)
  have h5:‖Z‖≤2*‖q0 𝕜 S (a (φ₃ i)) Z‖:=ha (φ₃ i)
  have h6:ε/2≤‖Z‖:=hi1
  linarith
theorem za {K:SP 𝕜 S→L[𝕜] SP 𝕜 S}
    (hK:jT S K) {u:ℕ→SP 𝕜 S} (hu:WeakTendsto 𝕜 u 0) :
    Tendsto (λn=>K (u n)) atTop (𝓝 0):=by
  obtain ⟨C,hC⟩:=hu.exists_norm_le
  set M:ℝ:=2*( |C|+1) with hMdef
  have hC1:|C|+1≠0:=by positivity
  have hM:0 < M:=by positivity
  have hM':((M:ℝ):𝕜)≠0:=ofReal_ne_zero.2 hM.ne'
  set c:𝕜:=((M:ℝ):𝕜)⁻¹ with hcdef
  have hc:‖c‖=M⁻¹:=by rw [hcdef,norm_inv,norm_ofReal,abs_of_pos hM]
  have h:=yO S hK (u:=λn=>c•u n)
    (λf=>by simpa using (hu f).const_mul c)
    (λn=>by
      rw [norm_smul,hc]
      calc M⁻¹*‖u n‖≤ M⁻¹*( |C|+1):=by
            gcongr
            exact (hC n).trans ((le_abs_self C).trans (by linarith))
        _ =1/2:=by rw [hMdef]; field_simp)
  have h2:=h.const_smul ((M:ℝ):𝕜)
  rw [smul_zero] at h2
  refine h2.congr λn=>?_
  rw [map_smul,smul_smul,hcdef,mul_inv_cancel₀ hM',one_smul]
theorem zY (hR:IsReflexive 𝕜 (SP 𝕜 S))
  {K:SP 𝕜 S→L[𝕜] SP 𝕜 S} (hK:jT S K) :
  IsCompactOperator K:=
 yV hR K λ_ hu=>
  za S hK hu
end NAPart1.CN
end
section
open Filter Topology
namespace NAPart1.CN
variable {𝕜:Type*} [RCLike 𝕜] (S:Setup)
theorem uL (T:SP 𝕜 S→L[𝕜] SP 𝕜 S) :
  ∃c:𝕜,Tendsto (λj=>qc 𝕜 S j (T (ι 𝕜 S (Finsupp.single j 1)))) atTop (𝓝 c) ∧
   ∀(x:ℕ→ℕ→₀ 𝕜) (l:ℕ→ℕ) (v:ℕ→↥(V 𝕜 S)),Tendsto l atTop atTop→
    (∀i j,x i j∈F₀ 𝕜 S)→(∀i,∀j∈(x i).support,l i < lev S.t₀ j)→
    (∀i,‖ι 𝕜 S (x i)‖≤1)→qX S v→
    Tendsto (λi=>q0 𝕜 S (v i)
     ((T-c•ContinuousLinearMap.id 𝕜 (SP 𝕜 S)) (ι 𝕜 S (x i)))) atTop (𝓝 0):=
 wb S T
theorem isScalarPlusCompact_space (hR:IsReflexive 𝕜 (SP 𝕜 S)):IsScalarPlusCompact 𝕜 (SP 𝕜 S):=by
 intro T
 obtain ⟨c,-,hc⟩:=uL S T
 exact ⟨c,T-c•ContinuousLinearMap.id 𝕜 (SP 𝕜 S),
  zY S hR (K:=T-c•ContinuousLinearMap.id 𝕜 (SP 𝕜 S)) hc,
  by abel⟩
end NAPart1.CN
end
section
open Filter Topology
namespace NAPart1.CN
variable {𝕜:Type*} [RCLike 𝕜] (S:Setup)
def wh (t:ℕ):c9 𝕜 (SP 𝕜 S→L[𝕜] SP 𝕜 S):=
 ((4 ^ t:ℕ):𝕜)⁻¹•∑ j∈(LIPart1.single t).coords S.t₀,
  ev (ι 𝕜 S (Finsupp.single j 1)) (qc 𝕜 S j)
def jA (T:SP 𝕜 S→L[𝕜] SP 𝕜 S) (j j':ℕ):𝕜:=
 qc 𝕜 S j (T (ι 𝕜 S (Finsupp.single j' 1)))
theorem ww (t:ℕ) (T:SP 𝕜 S→L[𝕜] SP 𝕜 S) :
  wh S t T=((4 ^ t:ℕ):𝕜)⁻¹ *
   ∑ j∈(LIPart1.single t).coords S.t₀,jA S T j j:=by
 simp [wh,ev,jA]
theorem vz {M:Type*} [AddCommMonoid M] {t:ℕ} (ht:S.t₀≤ t) (F:ℕ→M) :
  ∑ j∈(LIPart1.single t).coords S.t₀,F j =
   ∑ c:Fin (4 ^ t),F (q5 S.t₀ t+c):=by
 rw [LIPart1.coords];simp only [LIPart1.single]
 rw [yQ ht,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,
  ← Fin.sum_univ_eq_sum_range (λc=>F (q5 S.t₀ t+c))]
theorem v7 {t:ℕ} (ht:S.t₀≤ t) :
  ((LIPart1.single t).coords S.t₀).card=4 ^ t:=by
 rw [LIPart1.coords];simp only [LIPart1.single];rw [yQ ht,Nat.card_Ico,Nat.add_sub_cancel_left]
theorem py {t:ℕ} (ht:S.t₀≤ t) :
  wh S t (ContinuousLinearMap.id 𝕜 (SP 𝕜 S))=1:=by
 rw [ww]
 simp only [jA,ContinuousLinearMap.id_apply,coordFun_ι,Finsupp.single_eq_same,
  sum_const,v7 S ht,nsmul_eq_mul,mul_one]
 have:((4 ^ t:ℕ):𝕜)≠0:=by exact_mod_cast (pow_pos (by norm_num:0 < 4) t).ne'
 rw [inv_mul_cancel₀ this]
theorem kb (t:ℕ):wh S t∈projTensor 𝕜 (SP 𝕜 S):=by
 refine Submodule.le_topologicalClosure _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ ?_))
 intro j _
 exact Submodule.subset_span ⟨(_,_),rfl⟩
theorem ky (T:SP 𝕜 S→L[𝕜] SP 𝕜 S) (t t':ℕ)
  (a:Fin (4 ^ t)→ℝ) (b:Fin (4 ^ t')→ℝ) :
  q8 𝕜 S (qx S.t₀ t a) (T (ι 𝕜 S (qx S.t₀ t' b))) =
   ∑ c,∑ c',((a c*b c':ℝ):𝕜) *
    jA S T (q5 S.t₀ t+c) (q5 S.t₀ t'+c'):=by
 simp only [qx,map_sum,_root_.sum_apply];rw [sum_comm]
 refine a9 rfl λc _=>a9 rfl λc' _=>?_
 rw [← Finsupp.smul_single_one (b:=((b c':ℝ):𝕜)),
  ← Finsupp.smul_single_one (b:=((a c:ℝ):𝕜))]
 simp only [map_smul,smul_apply,← zx,jA,smul_eq_mul,ofReal_mul];ring
theorem vg (T:SP 𝕜 S→L[𝕜] SP 𝕜 S) {t t' m:ℕ}
  (a:Fin m→Fin (4 ^ t)→ℝ) (b:Fin m→Fin (4 ^ t')→ℝ) :
  ∑ i,q8 𝕜 S (qx S.t₀ t (a i)) (T (ι 𝕜 S (qx S.t₀ t' (b i)))) =
   ∑ c,∑ c',((∑ i,a i c*b i c':ℝ):𝕜) *
    jA S T (q5 S.t₀ t+c) (q5 S.t₀ t'+c'):=by
 simp_rw [ky]
 rw [sum_comm]
 refine a9 rfl λc _=>?_
 rw [sum_comm]
 refine a9 rfl λc' _=>?_
 rw [ofReal_sum,sum_mul]
theorem t7 {n:ℕ} (r:ℝ) (G:Fin n→Fin n→𝕜) :
  ∑ c,∑ c',(((if c=c' then r else 0:ℝ)):𝕜)*G c c' =(r:𝕜)*∑ c,G c c:=by
 rw [mul_sum]
 refine a9 rfl λc _=>?_
 rw [sum_eq_single c (λc' _ hc'=>by rw [ite_eq_rightPart1 (Ne.symm hc')]; simp)
  (by simp)]
 simp
theorem uM {t:ℕ} (ht:S.t₀≤ t) (T:SP 𝕜 S→L[𝕜] SP 𝕜 S) :
  ∑ i,q8 𝕜 S (yu S t i) (T (ι 𝕜 S (yt S t i))) =
   ((qn t ^ 2*(8*4 ^ t):ℝ):𝕜)*(wh S t T-wh S (t+1) T):=by
 have b4 :∀i,q8 𝕜 S (yu S t i) (T (ι 𝕜 S (yt S t i))) =
   ((qn t ^ 2:ℝ):𝕜) *
    (q8 𝕜 S (v0 S t i) (T (ι 𝕜 S (v0 S t i))) +
     q8 𝕜 S (v0 S t i) (T (ι 𝕜 S (v1 S t i))) -
     q8 𝕜 S (v1 S t i) (T (ι 𝕜 S (v0 S t i))) -
     q8 𝕜 S (v1 S t i) (T (ι 𝕜 S (v1 S t i)))):=by
  intro i
  simp only [yu,yt,map_smul,map_sub,map_add,smul_apply,sub_apply,
   smul_eq_mul]
  push_cast; ring
 simp_rw [b4]
 rw [← mul_sum]
 simp only [sum_sub_distrib,sum_add_distrib,v0,v1,
  vg,S.W.col_pp,S.W.col_qq,S.W.col_pq]
 have hqp :∀c c',∑ i,S.W.q t i c*S.W.p t i c' =0:=λc c'=>by
  rw [← S.W.col_pq t c' c]; exact a9 rfl λi _=>mul_comm _ _
 simp only [hqp,t7,ofReal_zero,zero_mul,sum_const_zero,add_zero,
  sub_zero]
 rw [ww,ww,vz S ht,vz S (Nat.le_succ_of_le ht)];simp only [jA]
 have h4:((4:ℕ):𝕜) ^ t≠0:=pow_ne_zero _ (by exact_mod_cast (by norm_num:(4:ℕ)≠0))
 push_cast;field_simp;ring
theorem wM {t:ℕ} (ht:S.t₀≤ t) (i:Fin (8*4 ^ t)) :
  ‖q8 𝕜 S (yu S t i)‖≤1:=
 qP (a:=kf 𝕜 S t i) (kg ht i)
theorem jd {t:ℕ} (ht:S.t₀≤ t) :
    ‖(wh S t-wh S (t+1):c9 𝕜 (SP 𝕜 S→L[𝕜] SP 𝕜 S))‖≤
      (qn t ^ 2)⁻¹:=by
  have hs:0 < qn t ^ 2:=pow_pos (v8 t) 2
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hs.le) λT=>?_
  have h1:‖∑ i,q8 𝕜 S (yu S t i) (T (ι 𝕜 S (yt S t i)))‖≤
      (8*4 ^ t)*‖T‖:=by
    calc _≤∑ i,‖q8 𝕜 S (yu S t i) (T (ι 𝕜 S (yt S t i)))‖:=c4 _ _
      _ ≤∑ _i:Fin (8*4 ^ t),‖T‖:=a0 λi _=>by
          calc _≤‖q8 𝕜 S (yu S t i)‖*‖T (ι 𝕜 S (yt S t i))‖:=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤1*(‖T‖*1):=c3 (wM S ht i)
                (T.le_opNorm_of_le (norm_ι_walshVec_le_one ht i)) (a6 _) g2
            _ =‖T‖:=by ring
      _ =(8*4 ^ t)*‖T‖:=by
          rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
          push_cast; ring
  rw [uM S ht T,norm_mul,norm_ofReal,
    abs_of_pos (by positivity)] at h1
  rw [sub_apply,inv_mul_eq_div,le_div_iff₀ hs]
  have h2:(8*4 ^ t:ℝ)*(‖wh S t T-wh S (t+1) T‖*qn t ^ 2)≤
      (8*4 ^ t)*‖T‖:=by linarith
  exact le_of_mul_le_mul_left h2 (by positivity)
theorem kQ {t n:ℕ} (h:n≤ t) :
  (qn t ^ 2)⁻¹≤1*((2:ℝ) ^ (-(1/4:ℝ))) ^ n:=by
 rw [vF,one_mul,← rpow_natCast ((2:ℝ) ^ (-(1/4:ℝ))) n,
  ← rpow_mul (by norm_num),← rpow_natCast ((2:ℝ) ^ ((t:ℝ)/8)) 2,
  ← rpow_mul (by norm_num),← rpow_neg (by norm_num)]
 apply a4 (by norm_num)
 have:(n:ℝ)≤ t:=by exact_mod_cast h
 push_cast; linarith
theorem un (y:SP 𝕜 S) :
    Tendsto (λj=>qc 𝕜 S j y) atTop (𝓝 0):=by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨x,hx⟩:=zSι.exists_dist_lt y (half_pos hε)
  refine ⟨x.support.sup id+1,λj hj=>?_⟩
  have hxj:x j=0:=by
    by_contra h
    have:=le_sup (f:=id) (Finsupp.mem_support_iff.2 h)
    simp only [id] at this;omega
  rw [dist_zero_right]
  calc ‖qc 𝕜 S j y‖=‖qc 𝕜 S j (y-ι 𝕜 S x)‖:=by
        rw [map_sub,coordFun_ι,hxj,sub_zero]
    _ ≤‖qc 𝕜 S j‖*‖y-ι 𝕜 S x‖:=ContinuousLinearMap.le_opNorm _ _
    _ ≤1*‖y-ι 𝕜 S x‖:=a2 (yh _) (a6 _)
    _ < ε:=by rw [one_mul,← dist_eq_norm]; linarith
theorem wN {C:Set (SP 𝕜 S)} (hC:IsCompact C) {ε:ℝ}
    (hε:0 < ε) :∀ᶠ j in atTop,∀y∈C,‖qc 𝕜 S j y‖≤ε:=by
  obtain ⟨t,-,htfin,hcover⟩:=finite_cover_balls_of_compact hC (half_pos hε)
  have hev :∀ᶠ j in atTop,∀x∈t,‖qc 𝕜 S j x‖ < ε/2:=
    (Filter.eventually_all_finite htfin).2 λx _=>by
      have:=(un S x).eventually (Metric.ball_mem_nhds 0 (half_pos hε))
      simpa only [Metric.mem_ball,dist_zero_right] using this
  filter_upwards [hev] with j hj y hy
  obtain ⟨x,hxt,hyx⟩:=Set.mem_iUnion₂.1 (hcover hy)
  have h1:=hj x hxt
  have h2:‖qc 𝕜 S j (y-x)‖≤‖y-x‖:=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (a6 _) (yh _))
  rw [Metric.mem_ball,dist_eq_norm] at hyx;rw [map_sub] at h2
  calc ‖qc 𝕜 S j y‖=‖qc 𝕜 S j x+(qc 𝕜 S j y-qc 𝕜 S j x)‖:=by
        rw [add_sub_cancel]
    _ ≤‖qc 𝕜 S j x‖+‖qc 𝕜 S j y-qc 𝕜 S j x‖:=c6 _ _
    _ ≤ε:=by linarith
theorem vO {K:SP 𝕜 S→L[𝕜] SP 𝕜 S} (hK:IsCompactOperator K) :
    Tendsto (λn=>wh S (S.t₀+n) K) atTop (𝓝 0):=by
  obtain ⟨C,hC,hKC⟩:=
    IsCompactOperator.image_closedBall_subset_compact (f:=(K:SP 𝕜 S→ₗ[𝕜] SP 𝕜 S)) hK 1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j₀,hj₀⟩:=Filter.eventually_atTop.1 (wN S hC (half_pos hε))
  refine ⟨j₀,λn hn=>?_⟩
  have ht:S.t₀≤ S.t₀+n:=Nat.le_add_right _ _
  have zi :∀j∈(LIPart1.single (S.t₀+n)).coords S.t₀,
      ‖jA S K j j‖≤ε/2:=by
    intro j hj
    have hjn:j₀≤ j:=by
      have h1:=zP S.t₀ (S.t₀+n)
      rw [LIPart1.coords,mem_Ico] at hj;simp only [LIPart1.single] at hj;omega
    refine hj₀ j hjn _ (hKC ⟨ι 𝕜 S (Finsupp.single j 1),?_,rfl⟩)
    rw [mem_closedBall_zero_iff,norm_ι_single]
  rw [dist_zero_right,ww,norm_mul,norm_inv,RCLike.norm_natCast]
  have jG:(0:ℝ) < ((4 ^ (S.t₀+n):ℕ):ℝ):=by positivity
  calc ((4 ^ (S.t₀+n):ℕ):ℝ)⁻¹ *
        ‖∑ j∈(LIPart1.single (S.t₀+n)).coords S.t₀,jA S K j j‖
      ≤((4 ^ (S.t₀+n):ℕ):ℝ)⁻¹ *
        ∑ j∈(LIPart1.single (S.t₀+n)).coords S.t₀,ε/2:=
        a1 ((c4 _ _).trans (a0 zi))
          (inv_nonneg.2 jG.le)
    _ =ε/2:=by
        rw [sum_const,v7 S ht,nsmul_eq_mul,← mul_assoc,
          inv_mul_cancel₀ jG.ne',one_mul]
    _ < ε:=half_lt_self hε
theorem hasScalarTrace_space:HasScalarTrace 𝕜 (SP 𝕜 S):=by
 set z':ℕ→c9 𝕜 (SP 𝕜 S→L[𝕜] SP 𝕜 S):=λn=>wh S (S.t₀+n)
 have hr:(2:ℝ) ^ (-(1/4:ℝ)) < 1:=
  rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
 have pc:CauchySeq z':=cauchySeq_of_le_geometric (f:=z') _ 1 hr λn=>by
  refine (dist_eq_norm (z' n) (z' (n+1))).trans_le ?_
  exact (jd S (Nat.le_add_right _ _)).trans
   (kQ (Nat.le_add_left _ _))
 obtain ⟨z,hz⟩:=cauchySeq_tendsto_of_complete pc
 have bI :∀T:SP 𝕜 S→L[𝕜] SP 𝕜 S,Tendsto (λn=>z' n T) atTop (𝓝 (z T)):=
  λT=>((ContinuousLinearMap.apply 𝕜 𝕜 T).continuous.tendsto z).comp hz
 refine ⟨z,?_,?_,λK hK=>tendsto_nhds_unique (bI K) (vO S hK)⟩
 ·exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hz
   (Eventually.of_forall λn=>kb S _)
 ·have h1:=bI (ContinuousLinearMap.id 𝕜 (SP 𝕜 S))
  have h2:(λn=>z' n (ContinuousLinearMap.id 𝕜 (SP 𝕜 S)))= λ_=>1:=
   funext λn=>py S (Nat.le_add_right _ _)
  rw [h2] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds
end NAPart1.CN
end
section
open Filter Topology
namespace NAPart1.CN
namespace TailPart1
variable {𝕜:Type*} [RCLike 𝕜] (S:Setup)
def jB (M:ℕ):SP 𝕜 S→L[𝕜] SP 𝕜 S:=
 ∑ j∈range M,(qc 𝕜 S j).smulRight (ι 𝕜 S (Finsupp.single j 1))
theorem j1 (M:ℕ) (y:SP 𝕜 S) :
  jB S M y=∑ j∈range M,qc 𝕜 S j y•ι 𝕜 S (Finsupp.single j 1):=by
 simp [jB]
theorem pPι (M:ℕ) (z:ℕ→₀ 𝕜) :
  jB S M (ι 𝕜 S z)=ι 𝕜 S (z.filter (·< M)):=by
 rw [j1];simp only [coordFun_ι]
 have h:∑ j∈range M,z j•Finsupp.single j (1:𝕜)=z.filter (·< M):=by
  ext i
  simp [Finsupp.single_apply,Finsupp.filter_apply]
 rw [← h,map_sum];simp only [map_smul]
theorem uo {w:ℕ→SP 𝕜 S} (hw:WeakTendsto 𝕜 w 0) (M:ℕ) :
  Tendsto (λn=>jB S M (w n)) atTop (𝓝 0):=by
 have h :∀j∈range M,Tendsto
   (λn=>qc 𝕜 S j (w n)•ι 𝕜 S (Finsupp.single j 1)) atTop (𝓝 0):=by
  intro j _
  have:=(hw (qc 𝕜 S j)).smul_const (ι 𝕜 S (Finsupp.single j 1))
  simpa using this
 have:=tendsto_finsetSum (range M) h
 simp only [sum_const_zero] at this
 simpa [j1] using this
theorem lt_lev_of_levelStart_le {t₀ l j:ℕ} (h:q5 t₀ (l+1)≤ j):l < lev t₀ j:=by
 by_contra hc
 push Not at hc
 have h1:=qw t₀ j
 have h2:=qs t₀ (show lev t₀ j+1≤ l+1 by omega)
 omega
theorem eventually_exists_tail_approx {w:ℕ→SP 𝕜 S} (hw:WeakTendsto 𝕜 w 0) (l:ℕ)
    {δ:ℝ} (hδ:0 < δ) :
    ∀ᶠ n in atTop,∃y:ℕ→₀ 𝕜,(∀j∈y.support,l < lev S.t₀ j) ∧
      ‖w n-ι 𝕜 S y‖≤δ:=by
  set M:=q5 S.t₀ (l+1)
  set H:SP 𝕜 S→L[𝕜] SP 𝕜 S:=jB S M
  have hev :∀ᶠ n in atTop,‖H (w n)‖ < δ/2:=by
    have h:=(uo S hw M).norm
    rw [norm_zero] at h
    exact h.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hev] with n hn
  set η:=δ/(2*(1+‖H‖)) with hη_def
  have hH0:0≤‖H‖:=a6 _
  have hη:0 < η:=by positivity
  obtain ⟨z,hz⟩:=(zSι (𝕜:=𝕜) (S:=S)).exists_dist_lt (w n) hη
  rw [dist_eq_norm] at hz
  refine ⟨z.filter λj=>¬ j < M,λj hj=>?_,?_⟩
  · rw [Finsupp.support_filter,mem_filter] at hj
    exact lt_lev_of_levelStart_le (not_lt.1 hj.2)
  · have yJ:ι 𝕜 S z=H (ι 𝕜 S z)+ι 𝕜 S (z.filter λj=>¬ j < M):=by
      rw [pPι,← map_add,Finsupp.filter_add_filter_not]
    have hy:ι 𝕜 S (z.filter λj=>¬ j < M)=ι 𝕜 S z-H (ι 𝕜 S z):=
      eq_sub_of_add_eq' yJ.symm
    have heq:w n-ι 𝕜 S (z.filter λj=>¬ j < M) =
        (w n-ι 𝕜 S z)-H (w n-ι 𝕜 S z)+H (w n):=by
      rw [hy,map_sub]; abel
    rw [heq]
    calc ‖(w n-ι 𝕜 S z)-H (w n-ι 𝕜 S z)+H (w n)‖
        ≤‖w n-ι 𝕜 S z‖+‖H‖*‖w n-ι 𝕜 S z‖+δ/2:=
          (c6 _ _).trans (c5 ((norm_sub_le _ _).trans
            (c5 le_rfl (H.le_opNorm _))) hn.le)
      _ ≤η+‖H‖*η+δ/2:=by gcongr
      _ =δ:=by rw [hη_def]; field_simp; ring
end TailPart1
end NAPart1.CN
end
section
open Filter Topology
namespace NAPart1.CN
namespace UKKPrimalPart1
variable (𝕜:Type*) [RCLike 𝕜] (S:Setup)
structure AtomListPart1 where
 s:Finset ℕ
 v:ℕ→↥(V 𝕜 S)
 succ :∀l∈s,∀l' ∈s,l < l' →(v l).1.J.Precedes (v l').1.J
instance:Nonempty (AtomListPart1 𝕜 S):=
 ⟨⟨∅,λ_=>⟨qr 𝕜 S 0,qi 0⟩,by simp⟩⟩
variable {𝕜 S}
namespace AtomListPart1
def sum (L:AtomListPart1 𝕜 S) (y:SP 𝕜 S):ℝ:=∑ l∈L.s,‖q0 𝕜 S (L.v l) y‖ ^ qb
def val (L:AtomListPart1 𝕜 S) (y:SP 𝕜 S):ℝ:=L.sum y ^ (1/qb)
theorem sum_nonneg (L:AtomListPart1 𝕜 S) (y:SP 𝕜 S):0≤ L.sum y:=
 c0 λ_ _=>a7 (a6 _) _
theorem val_nonneg (L:AtomListPart1 𝕜 S) (y:SP 𝕜 S):0≤ L.val y:=
 a7 (L.sum_nonneg y) _
theorem val_rpow (L:AtomListPart1 𝕜 S) (y:SP 𝕜 S):L.val y ^ qb=L.sum y:=by
 rw [val,← rpow_mul (L.sum_nonneg y),one_div_mul_cancel qT.ne',rpow_one]
theorem val_le (L:AtomListPart1 𝕜 S) (y:SP 𝕜 S):L.val y≤10*‖y‖:=by
 have h:=qR S L.v L.succ y
 rwa [q3,inv_div,div_one] at h
theorem val_add_le (L:AtomListPart1 𝕜 S) (y z:SP 𝕜 S):L.val (y+z)≤ L.val y+L.val z:=by
  have hq:1≤ qb:=by norm_num [qb]
  calc L.val (y+z)≤(∑ l∈L.s,(‖q0 𝕜 S (L.v l) y‖ +
        ‖q0 𝕜 S (L.v l) z‖) ^ qb) ^ (1/qb):=by
        refine c2 (L.sum_nonneg _) (a0 λl _=>?_)
          (by norm_num [qb])
        rw [map_add]
        exact c2 (a6 _) (c6 _ _) qT.le
    _ ≤ L.val y+L.val z:=
        Lp_add_le_of_nonneg L.s hq (λ_ _=>a6 _) λ_ _=>a6 _
theorem val_smul (L:AtomListPart1 𝕜 S) (c:𝕜) (y:SP 𝕜 S):L.val (c•y)=‖c‖*L.val y:=by
 have wP:L.sum (c•y)=‖c‖ ^ qb*L.sum y:=by
  rw [sum,sum,mul_sum]
  refine a9 rfl λl _=>?_
  rw [map_smul,smul_eq_mul,norm_mul,mul_rpow (norm_nonneg _) (norm_nonneg _)]
 rw [val,wP,mul_rpow (rpow_nonneg (norm_nonneg _) _) (L.sum_nonneg y),
  ← rpow_mul (a6 _),mul_one_div_cancel qT.ne',rpow_one]
 rfl
def single (a:↥(V 𝕜 S)):AtomListPart1 𝕜 S:=
 ⟨{0},λ_=>a,by simp⟩
theorem val_single (a:↥(V 𝕜 S)) (y:SP 𝕜 S) :
  (single a).val y=‖q0 𝕜 S a y‖:=by
 rw [val,sum,single,sum_singleton,← rpow_mul (norm_nonneg _),
  mul_one_div_cancel qT.ne',rpow_one]
def extend (L:AtomListPart1 𝕜 S) (w:↥(V 𝕜 S)) (hw :∀l∈L.s,(L.v l).1.J.hi < w.1.J.lo) :
  AtomListPart1 𝕜 S where
 s:=insert (L.s.sup id+1) L.s
 v l:= if l=L.s.sup id+1 then w else L.v l
 succ l hl l' hl' hll':=by
  have hlt :∀i∈L.s,i < L.s.sup id+1:=λi hi=>
   Nat.lt_succ_of_le (le_sup (f:=id) hi)
  rw [mem_insert] at hl hl'
  rcases hl' with rfl | hl'
  ·rcases hl with rfl | hl
   ·exact absurd hll' (lt_irrefl _)
   ·rw [ite_eq_rightPart1 (hlt l hl).ne,ite_eq_leftPart1 rfl]
    exact hw l hl
  ·have tn:l' ≠L.s.sup id+1:=(hlt l' hl').ne
   rcases hl with rfl | hl
   ·exact absurd (hll'.trans (hlt l' hl')) (lt_irrefl _)
   ·rw [ite_eq_rightPart1 (hlt l hl).ne,ite_eq_rightPart1 tn]
    exact L.succ l hl l' hl' hll'
theorem sum_extend (L:AtomListPart1 𝕜 S) (w:↥(V 𝕜 S))
  (hw :∀l∈L.s,(L.v l).1.J.hi < w.1.J.lo) (y:SP 𝕜 S) :
  (L.extend w hw).sum y=L.sum y+‖q0 𝕜 S w y‖ ^ qb:=by
 have tU:L.s.sup id+1∉L.s:=λh=>by
  have:=le_sup (f:=id) h
  simp only [id] at this;omega
 simp only [sum,extend];rw [sum_insert tU,ite_eq_leftPart1 rfl,add_comm];congr 1
 refine a9 rfl λl hl=>?_
 rw [ite_eq_rightPart1 (show l≠L.s.sup id+1 from λh=>tU (h ▸ hl))]
end AtomListPart1
theorem bddAbove_val (y:SP 𝕜 S):BddAbove (Set.range λL:AtomListPart1 𝕜 S=>L.val y):=
 ⟨10*‖y‖,by rintro _ ⟨L,rfl⟩; exact L.val_le y⟩
def yA (y:SP 𝕜 S):ℝ:=⨆ L:AtomListPart1 𝕜 S,L.val y
theorem wx (L:AtomListPart1 𝕜 S) (y:SP 𝕜 S):L.val y≤ yA y:=
 le_ciSup (bddAbove_val y) L
theorem jC (y:SP 𝕜 S):yA y≤10*‖y‖:=
 ciSup_le λL=>L.val_le y
theorem jD (y:SP 𝕜 S):‖y‖≤ yA y:=by
 have:Nonempty ↥(V 𝕜 S):=⟨⟨qr 𝕜 S 0,qi 0⟩⟩
 rw [kj]
 exact ciSup_le λa=>by
  rw [← AtomListPart1.val_single a y]
  exact wx _ y
theorem jU (y z:SP 𝕜 S):yA (y+z)≤ yA y+yA z:=
 ciSup_le λL=>(L.val_add_le y z).trans (c5 (wx L y) (wx L z))
theorem uN (c:𝕜) (y:SP 𝕜 S):yA (c•y)=‖c‖*yA y:=by
 simp only [yA,AtomListPart1.val_smul];rw [mul_iSup_of_nonneg (norm_nonneg c)]
variable (𝕜 S) in
def m9:Seminorm 𝕜 (SP 𝕜 S):=
 Seminorm.of yA jU uN
theorem wV {u:ℕ→SP 𝕜 S} {u₀:SP 𝕜 S}
  (hu:WeakTendsto 𝕜 u u₀) {ε:ℝ} (hε:0 < ε) (pC :∀n,ε≤‖u n-u₀‖) (m:ℕ) :
  ∀ᶠ n in atTop,∃w:↥(V 𝕜 S),m < w.1.J.lo ∧ ε/4≤‖q0 𝕜 S w (u n)‖:=by
 classical
 set δ:=ε/10 with hδ
 have hδ0:0 < δ:=by positivity
 obtain ⟨z₀,hz₀⟩:=(zSι (𝕜:=𝕜) (S:=S)).exists_dist_lt u₀ hδ0
 rw [dist_eq_norm] at hz₀
 set l:=max m (z₀.support.sup (lev S.t₀))
 have hw0:WeakTendsto 𝕜 (λn=>u n-u₀) 0:=j3.1 hu
 filter_upwards [TailPart1.eventually_exists_tail_approx S hw0 (l+2) hδ0] with n hn
 obtain ⟨y,hy,hyn⟩:=hn
 obtain ⟨a,ha,hal,hay⟩:=wC S hy
 refine ⟨⟨a,ha⟩,lt_of_le_of_lt (le_max_left _ _) hal,?_⟩
 have hz₀a:q0 𝕜 S ⟨a,ha⟩ (ι 𝕜 S z₀)=0:=by
  rw [atomEval_ι]
  refine qh _ _ (disjoint_left.2 λj hja hjz=>?_)
  have h1:=LIPart1.mem_coords.1 ((q2 S a ha).ss1 hja)
  have h2:lev S.t₀ j≤ l:=c8 (le_sup (f:=lev S.t₀) hjz) (le_max_right _ _)
  have h3:=h1.1
  omega
 have pG:q0 𝕜 S ⟨a,ha⟩ (ι 𝕜 S y)=pair a.f y:=atomEval_ι _ _
 have hyn':ε-δ≤‖ι 𝕜 S y‖:=by
  have:=norm_sub_norm_le (u n-u₀) (ι 𝕜 S y)
  linarith [pC n]
 have yJ:q0 𝕜 S ⟨a,ha⟩ (u n)=q0 𝕜 S ⟨a,ha⟩ (ι 𝕜 S y) +
   q0 𝕜 S ⟨a,ha⟩ ((u n-u₀)-ι 𝕜 S y)+q0 𝕜 S ⟨a,ha⟩ (u₀-ι 𝕜 S z₀) +
   q0 𝕜 S ⟨a,ha⟩ (ι 𝕜 S z₀):=by
  simp only [map_sub]; abel
 have e1:=qV (S:=S) ⟨a,ha⟩ ((u n-u₀)-ι 𝕜 S y)
 have e2:=qV (S:=S) ⟨a,ha⟩ (u₀-ι 𝕜 S z₀)
 rw [yJ,hz₀a,add_zero];rw [pG] at yJ ⊢
 have key:=norm_sub_norm_le (pair a.f y) (-(q0 𝕜 S ⟨a,ha⟩ ((u n-u₀)-ι 𝕜 S y) +
  q0 𝕜 S ⟨a,ha⟩ (u₀-ι 𝕜 S z₀)))
 rw [sub_neg_eq_add,← add_assoc,norm_neg] at key
 have e3:=c6 (q0 𝕜 S ⟨a,ha⟩ ((u n-u₀)-ι 𝕜 S y))
  (q0 𝕜 S ⟨a,ha⟩ (u₀-ι 𝕜 S z₀))
 linarith
theorem sum_add_le_one {u:ℕ→SP 𝕜 S} {u₀:SP 𝕜 S} (hu:WeakTendsto 𝕜 u u₀)
    (hle :∀n,yA (u n)≤1) {ε:ℝ} (hε:0 < ε) (pC :∀n,ε≤‖u n-u₀‖)
    (L:AtomListPart1 𝕜 S):L.sum u₀+(ε/4) ^ qb≤1:=by
  set m:=L.s.sup λl=>(L.v l).1.J.hi
  have vX:Tendsto (λn=>L.sum (u n)+(ε/4) ^ qb) atTop
      (𝓝 (L.sum u₀+(ε/4) ^ qb)):=by
    refine Tendsto.add_const _ (tendsto_finsetSum _ λl _=>?_)
    exact ((hu (q0 𝕜 S (L.v l))).norm).rpow_const (Or.inr qT.le)
  refine le_of_tendsto vX ?_
  filter_upwards [wV hu hε pC m] with n hn
  obtain ⟨w,hwm,hwn⟩:=hn
  have hw :∀l∈L.s,(L.v l).1.J.hi < w.1.J.lo:=λl hl=>
    lt_of_le_of_lt (le_sup (f:=λl=>(L.v l).1.J.hi) hl) hwm
  have h1:(L.extend w hw).sum (u n)≤1:=by
    rw [← (L.extend w hw).val_rpow]
    calc (L.extend w hw).val (u n) ^ qb≤1 ^ qb:=
          c2 ((L.extend w hw).val_nonneg _)
            ((wx _ _).trans (hle n)) qT.le
      _ =1:=one_rpow _
  rw [L.sum_extend w hw] at h1
  have h2:(ε/4) ^ qb≤‖q0 𝕜 S w (u n)‖ ^ qb:=
    c2 (by positivity) hwn qT.le
  linarith
theorem hasEquivUKKNorm:HasEquivUKKNorm 𝕜 (SP 𝕜 S) (WeakTendsto 𝕜):=by
 refine ⟨m9 𝕜 S,⟨10,λy=>⟨jD y,jC y⟩⟩,?_⟩
 intro r hr
 set c:=min (r/40) 1 with hc_def
 have hc:0 < c:=lt_min (by positivity) one_pos
 have hc1:c≤1:=min_le_right _ _
 have hcq:0 < c ^ qb:=rpow_pos_of_pos hc _
 have dl:c ^ qb≤1:=rpow_le_one hc.le hc1 qT.le
 refine ⟨1-(1-c ^ qb) ^ (1/qb),?_,?_⟩
 ·have:(1-c ^ qb) ^ (1/qb) < 1:=
   rpow_lt_one (by linarith) (by linarith) (by norm_num [qb])
  linarith
 ·intro u u₀ hu hle pC
  rw [sub_sub_cancel]
  have hε :∀n,r/10≤‖u n-u₀‖:=λn=>by
   have:=(pC n).trans (jC (u n-u₀))
   linarith
  refine ciSup_le λL=>?_
  have key:=sum_add_le_one hu hle (by positivity) hε L
  have hc':c ^ qb≤(r/10/4) ^ qb:=
   c2 hc.le (by rw [hc_def]; exact (min_le_left _ _).trans_eq (by ring))
    qT.le
  exact c2 (L.sum_nonneg _) (by linarith) (by norm_num [qb])
end UKKPrimalPart1
end NAPart1.CN
end
section
open Filter
namespace NAPart1.CN
namespace UpperPart1
theorem wc {ι:Type*} [LinearOrder ι] {s:Finset ι}
  {K:ι→LIPart1} (hK :∀i∈s,∀i' ∈s,i < i' →(K i).Precedes (K i'))
  (J:LIPart1) :
  (s.filter λi=>(K i).Meets J ∧ ¬ (K i).hi < J.hi).card≤1:=by
 rw [card_le_one]
 intro i hi i' hi'
 rw [mem_filter] at hi hi'
 obtain ⟨his,⟨h1,h2⟩,h3⟩:=hi
 obtain ⟨his',⟨h1',h2'⟩,h3'⟩:=hi'
 by_contra hne
 rcases lt_or_gt_of_ne hne with h | h
 ·have:=hK i his i' his' h
  unfold LIPart1.Precedes at this;omega
 ·have:=hK i' his' i his h
  unfold LIPart1.Precedes at this;omega
theorem wW {κ:Type*} [LinearOrder κ] {R:Finset κ}
  {I:κ→LIPart1} (hI :∀j∈R,∀j' ∈R,j < j' →(I j).Precedes (I j'))
  (K:LIPart1) :
  (R.filter λj=>K.Meets (I j) ∧ K.hi < (I j).hi).card≤1:=by
 rw [card_le_one]
 intro j hj j' hj'
 rw [mem_filter] at hj hj'
 obtain ⟨hjs,⟨h1,h2⟩,h3⟩:=hj
 obtain ⟨hjs',⟨h1',h2'⟩,h3'⟩:=hj'
 by_contra hne
 rcases lt_or_gt_of_ne hne with h | h
 ·have:=hI j hjs j' hjs' h
  unfold LIPart1.Precedes at this;omega
 ·have:=hI j' hjs' j hjs h
  unfold LIPart1.Precedes at this;omega
theorem sum_card_filter_meets_le {ι κ:Type*} [LinearOrder ι] [LinearOrder κ]
    {s:Finset ι} {R:Finset κ} {K:ι→LIPart1} {I:κ→LIPart1}
    (hK :∀i∈s,∀i' ∈s,i < i' →(K i).Precedes (K i'))
    (hI :∀j∈R,∀j' ∈R,j < j' →(I j).Precedes (I j')) :
    ∑ j∈R,(s.filter λi=>(K i).Meets (I j)).card≤ R.card+s.card:=by
  classical
  have h1 :∀j∈R,(s.filter λi=>(K i).Meets (I j)).card≤
      1+(s.filter λi=>(K i).Meets (I j) ∧ (K i).hi < (I j).hi).card:=by
    intro j _
    rw [← card_filter_add_card_filter_not (s:=s.filter λi=>(K i).Meets (I j))
      (λi=>(K i).hi < (I j).hi),filter_filter,filter_filter,add_comm]
    exact Nat.add_le_add_right (wc hK (I j)) _
  have h2:∑ j∈R,(s.filter λi=>(K i).Meets (I j) ∧ (K i).hi < (I j).hi).card =
      ∑ i∈s,(R.filter λj=>(K i).Meets (I j) ∧ (K i).hi < (I j).hi).card:=by
    simp only [card_filter]
    exact sum_comm
  calc ∑ j∈R,(s.filter λi=>(K i).Meets (I j)).card
      ≤∑ j∈R,(1+(s.filter λi=>(K i).Meets (I j) ∧ (K i).hi < (I j).hi).card):=
        a0 h1
    _ =R.card+∑ i∈s,(R.filter λj=>(K i).Meets (I j) ∧ (K i).hi < (I j).hi).card:=by
        rw [sum_add_distrib,h2,sum_const,smul_eq_mul,mul_one]
    _ ≤ R.card+∑ _i∈s,1:=by
        gcongr with i hi
        exact wW hI (K i)
    _ =R.card+s.card:=by rw [sum_const,smul_eq_mul,mul_one]
theorem kz {K J J':LIPart1} (hJ:J.Precedes J' ∨ J'.Precedes J)
  (h:K.Meets J) (h':K.Meets J') :
  K.Meets (LIPart1.single J.lo) ∨ K.Meets (LIPart1.single J.hi):=by
 simp only [LIPart1.Meets,LIPart1.single,LIPart1.Precedes] at *
 omega
theorem kA {𝕜:Type*} [RCLike 𝕜] {ι:Type*} (s:Finset ι) (α a:ι→𝕜)
  {p p':ℝ} (hpp:p.HolderConjugate p') :
  ‖∑ i∈s,α i*a i‖≤
   (∑ i∈s,‖α i‖ ^ p') ^ (1/p')*(∑ i∈s,‖a i‖ ^ p) ^ (1/p):=by
 refine (c4 _ _).trans ?_
 simp only [norm_mul]
 exact inner_le_Lp_mul_Lq_of_nonneg (s:=s) hpp.symm (λi _=>a6 _)
  (λi _=>a6 _)
theorem norm_sum_mul_le_of_sum_rpow_le_one {𝕜:Type*} [RCLike 𝕜] {ι:Type*} (s:Finset ι)
    (α a:ι→𝕜) {p p':ℝ} (hpp:p.HolderConjugate p') (hα:∑ i∈s,‖α i‖ ^ p' ≤1) :
    ‖∑ i∈s,α i*a i‖≤(∑ i∈s,‖a i‖ ^ p) ^ (1/p):=by
  refine (kA s α a hpp).trans ?_
  have h0:0≤(∑ i∈s,‖a i‖ ^ p) ^ (1/p):=
    a7 (c0 λi _=>a7 (a6 _) _) _
  have h1:(∑ i∈s,‖α i‖ ^ p') ^ (1/p')≤1:=
    rpow_le_one (c0 λi _=>a7 (a6 _) _) hα
      (by have:=hpp.symm.pos; positivity)
  calc _≤1*(∑ i∈s,‖a i‖ ^ p) ^ (1/p):=a2 h1 h0
    _ =_:=one_mul _
theorem z2:qb.HolderConjugate qg:=
 ⟨by norm_num [qb,qg],by norm_num [qb],by norm_num [qg]⟩
theorem holderConjugate_four:(4:ℝ).HolderConjugate (4/3):=
 ⟨by norm_num,by norm_num,by norm_num⟩
variable {𝕜:Type*} [RCLike 𝕜] (S:Setup)
theorem yr {f x:ℕ→₀ 𝕜} {I J:LIPart1}
  (hf:f.support⊆I.coords S.t₀) (hx:x.support⊆J.coords S.t₀) (h:¬ I.Meets J) :
  pair f x=0:=
 qh f x (disjoint_of_subset_left hf
  (disjoint_of_subset_right hx (LIPart1.l8 h)))
def yX (κ:Type*) [LinearOrder κ] (a:qN 𝕜):Prop:=
 ∀(s:Finset κ) (x:κ→ℕ→₀ 𝕜) (K:κ→LIPart1),(∀i∈s,‖ι 𝕜 S (x i)‖≤1)→
  (∀i∈s,(x i).support⊆(K i).coords S.t₀)→
  (∀i∈s,∀i' ∈s,i < i' →(K i).Precedes (K i'))→
  ‖pair a.f (∑ i∈s,x i)‖≤20*(s.card:ℝ) ^ (3/4:ℝ)
variable {κ:Type*} [LinearOrder κ]
omit [LinearOrder κ] in
theorem kB {a:qN 𝕜} (ha:a∈V 𝕜 S) (s:Finset κ)
  (x:κ→ℕ→₀ 𝕜) (K:κ→LIPart1) (hx :∀i∈s,‖ι 𝕜 S (x i)‖≤1)
  (hK :∀i∈s,(x i).support⊆(K i).coords S.t₀) :
  ‖pair a.f (∑ i∈s,x i)‖≤(s.filter λi=>(K i).Meets a.J).card:=by
 classical
 rw [qv,natCast_card_filter]
 refine (c4 _ _).trans (a0 λi hi=>?_)
 split_ifs with hm
 ·exact (qDι ha (x i)).trans (hx i hi)
 ·rw [yr S (q2 S a ha).ss1 (hK i hi)
   λh=>hm h.symm,norm_zero]
theorem wX {m n:ℕ} (hm:m≤2) (hmn:m≤ n) :
  (m:ℝ)≤20*(n:ℝ) ^ (3/4:ℝ):=by
 rcases Nat.eq_zero_or_pos n with rfl | hn
 ·have:m=0:=by omega
  subst this; simp
 ·have h1:(1:ℝ)≤(n:ℝ) ^ (3/4:ℝ):=
   one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have:(m:ℝ)≤2:=by exact_mod_cast hm
  linarith
theorem jE {a:qN 𝕜} (ha:a∈qC 𝕜 S):yX S κ a:=by
 intro s x K hx hK hs
 have haV:=qJ ha
 have hJ:a.f=0 ∨ a.J.hi≤ a.J.lo+1:=by
  rcases ha with ((⟨j,rfl⟩ | ⟨t,i,_,rfl⟩) | ⟨hf,_,_⟩)
  ·exact Or.inr (Nat.le_succ _)
  ·exact Or.inr le_rfl
  ·exact Or.inl hf
 rcases hJ with hf | hJ
 ·rw [hf,pair_zero_left,norm_zero]; positivity
 refine (kB S haV s x K hx hK).trans (wX ?_
  (card_filter_le _ _))
 have:=LIPart1.l2 hs a.J
 omega
theorem wY {X M q:ℝ} (hX:0≤ X) (hq:0 < q)
  (h:X ^ (1/q)≤ M):X≤ M ^ q:=by
 have:=c2 (a7 hX _) h hq.le
 rwa [← rpow_mul hX,one_div_mul_cancel hq.ne',rpow_one] at this
theorem uq {ι:Type*} (s:Finset ι) (B a:ι→ℝ) {k:ℝ}
    (hB0 :∀l∈s,0≤ B l) (ha0 :∀l∈s,0≤ a l)
    (hB :∀l∈s,B l≤20*a l ^ (3/4:ℝ)) (hk:∑ l∈s,a l≤ k) :
    (∑ l∈s,B l ^ qb) ^ (1/qb)≤20*k ^ (3/4:ℝ):=by
  have pf:0≤∑ l∈s,a l:=c0 ha0
  have hk0:0≤ k:=pf.trans hk
  have h1:∑ l∈s,B l ^ qb≤(20*k ^ (3/4:ℝ)) ^ qb:=by
    calc ∑ l∈s,B l ^ qb≤∑ l∈s,(20:ℝ) ^ qb*a l ^ (24:ℝ):=by
          refine a0 λl hl=>?_
          calc B l ^ qb≤(20*a l ^ (3/4:ℝ)) ^ qb:=
                c2 (hB0 l hl) (hB l hl) qT.le
            _ =(20:ℝ) ^ qb*a l ^ (24:ℝ):=by
                rw [mul_rpow (by norm_num) (rpow_nonneg (ha0 l hl) _),
                  ← rpow_mul (ha0 l hl),show (3/4:ℝ)*qb=24 by norm_num [qb]]
      _ =(20:ℝ) ^ qb*∑ l∈s,a l ^ (24:ℝ):=by rw [mul_sum]
      _ ≤(20:ℝ) ^ qb*(∑ l∈s,a l) ^ (24:ℝ):=
          a1 (by
            have pZ:∑ l∈s,a l ^ (24:ℕ)≤(∑ l∈s,a l) ^ (24:ℕ):=by
              calc ∑ l∈s,a l ^ (24:ℕ)
                  ≤∑ l∈s,a l*(∑ j∈s,a j) ^ (23:ℕ):=
                    a0 λl hl=>by
                      rw [show (24:ℕ)=1+23 by rfl,pow_add,pow_one]
                      exact a1
                        (pow_le_pow_left₀ (ha0 l hl) (single_le_sum ha0 hl) 23) (ha0 l hl)
                _ =(∑ l∈s,a l)*(∑ j∈s,a j) ^ (23:ℕ):=by rw [← sum_mul]
                _ =(∑ l∈s,a l) ^ (24:ℕ):=by rw [show (24:ℕ)=1+23 by rfl,pow_add,pow_one]
            simpa only [show∀x:ℝ,x ^ (24:ℝ)=x ^ (24:ℕ) from λx=>rpow_natCast x 24] using pZ) (by positivity)
      _ ≤(20:ℝ) ^ qb*k ^ (24:ℝ):=
          a1 (c2 pf hk (by norm_num)) (by positivity)
      _ =(20*k ^ (3/4:ℝ)) ^ qb:=by
          rw [mul_rpow (by norm_num) (rpow_nonneg hk0 _),← rpow_mul hk0,
            show (3/4:ℝ)*qb=24 by norm_num [qb]]
  calc (∑ l∈s,B l ^ qb) ^ (1/qb)≤((20*k ^ (3/4:ℝ)) ^ qb) ^ (1/qb):=
        c2 (c0 λl hl=>a7 (hB0 l hl) _) h1
          (by norm_num [qb])
    _ =20*k ^ (3/4:ℝ):=by
        rw [← rpow_mul (by positivity),mul_one_div_cancel qT.ne',rpow_one]
variable {S} in
theorem vA {T:Set (qN 𝕜)} {e:EntryPart1 𝕜} (he:e.Valid S T)
    {x:ℕ→₀ 𝕜} {M:ℝ} (hM:0≤ M) (hT :∀b∈T,‖pair b.f x‖≤ M) :
    ‖pair e.d x‖≤ M:=by
  rw [EntryPart1.pair_d,Fin.sum_univ_two]
  have hk :∀k,‖e.coef k*pair (e.atom k).f x‖≤‖e.coef k‖*M:=λk=>by
    by_cases hk:e.coef k=0
    · simp [hk]
    · rw [norm_mul]
      exact a1 (hT _ (he.atom_mem k hk)) (a6 _)
  calc _≤‖e.coef 0*pair (e.atom 0).f x‖+‖e.coef 1*pair (e.atom 1).f x‖:=
        c6 _ _
    _ ≤‖e.coef 0‖*M+‖e.coef 1‖*M:=c5 (hk 0) (hk 1)
    _ =(‖e.coef 0‖+‖e.coef 1‖)*M:=by ring
    _ ≤1*M:=a2 he.coef_norm hM
    _ =M:=one_mul M
theorem yX.sub {a:qN 𝕜} (h:yX S κ a)
  {s s':Finset κ} (hs':s'⊆s) {x:κ→ℕ→₀ 𝕜} {K:κ→LIPart1}
  (hx :∀i∈s,‖ι 𝕜 S (x i)‖≤1) (hK :∀i∈s,(x i).support⊆(K i).coords S.t₀)
  (hs :∀i∈s,∀i' ∈s,i < i' →(K i).Precedes (K i')) :
  ‖pair a.f (∑ i∈s',x i)‖≤20*(s'.card:ℝ) ^ (3/4:ℝ):=
 h s' x K (λi hi=>hx i (hs' hi)) (λi hi=>hK i (hs' hi))
  (λi hi i' hi' h=>hs i (hs' hi) i' (hs' hi') h)
theorem vP {G:GADPart1 𝕜} {T:Set (qN 𝕜)} (hG:G.Valid S T)
    {s:Finset κ} {K:κ→LIPart1}
    (hs :∀i∈s,∀i' ∈s,i < i' →(K i).Precedes (K i')) {l:ℕ} (hl:l∈G.s) :
    ((s.filter λi=>2≤(G.s.filter λl'=>(G.ch l').J.Meets (K i)).card).filter
      λi=>(G.ch l).J.Meets (K i)).card≤2:=by
  classical
  have kD:((s.filter λi=>2≤(G.s.filter λl'=>(G.ch l').J.Meets (K i)).card).filter
      λi=>(G.ch l).J.Meets (K i))⊆
      (s.filter λi=>(K i).Meets (LIPart1.single (G.ch l).J.lo))∪
      (s.filter λi=>(K i).Meets (LIPart1.single (G.ch l).J.hi)):=by
    intro i hi
    rw [mem_filter,mem_filter] at hi
    obtain ⟨⟨his,h2⟩,hJ⟩:=hi
    obtain ⟨l',hl',hne⟩ :∃l' ∈G.s.filter (λl'=>(G.ch l').J.Meets (K i)),l' ≠l:=by
      by_contra h
      push Not at h
      have kD:(G.s.filter λl'=>(G.ch l').J.Meets (K i))⊆{l}:=λl' hl'=>
        mem_singleton.2 (h l' hl')
      have:=card_le_card kD
      rw [card_singleton] at this;omega
    rw [mem_filter] at hl'
    have hJJ':(G.ch l).J.Precedes (G.ch l').J ∨ (G.ch l').J.Precedes (G.ch l).J:=by
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr (hG.successive l' hl'.1 l hl h)
      · exact Or.inl (hG.successive l hl l' hl'.1 h)
    rcases kz hJJ' hJ.symm hl'.2.symm with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨his,h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨his,h⟩)
  have h1:(s.filter λi=>(K i).Meets (LIPart1.single (G.ch l).J.lo)).card≤1:=
    (LIPart1.l2 hs _).trans (by simp [LIPart1.single])
  have h2:(s.filter λi=>(K i).Meets (LIPart1.single (G.ch l).J.hi)).card≤1:=
    (LIPart1.l2 hs _).trans (by simp [LIPart1.single])
  calc _≤ _:=card_le_card kD
    _ ≤ _:=card_union_le _ _
    _ ≤2:=by omega
omit [LinearOrder κ] in
theorem vh {G:GADPart1 𝕜} {T:Set (qN 𝕜)} (hTV:T⊆V 𝕜 S)
    (hG:G.Valid S T) {C:Finset κ} (x:κ→ℕ→₀ 𝕜) (K:κ→LIPart1)
    (hx :∀i∈C,‖ι 𝕜 S (x i)‖≤1) (hK :∀i∈C,(x i).support⊆(K i).coords S.t₀)
    (hC :∀l∈G.s,(C.filter λi=>(G.ch l).J.Meets (K i)).card≤2) :
    ∑ l∈G.s,‖pair (G.ch l).f (∑ i∈C,x i)‖ ^ qb≤(20:ℝ) ^ qb*C.card:=by
  classical
  have b3 :∀l∈G.s,G.ch l∈V 𝕜 S:=λl hl=>hTV (hG.ch_mem l hl)
  have hl :∀l∈G.s,‖pair (G.ch l).f (∑ i∈C,x i)‖ ^ qb≤
      (2:ℝ) ^ qb*∑ i∈C,‖pair (G.ch l).f (x i)‖ ^ qb:=by
    intro l hl
    set Cl:=C.filter λi=>(G.ch l).J.Meets (K i)
    have dh :∀i∈C,i∉Cl→pair (G.ch l).f (x i)=0:=λi hi hi'=>
      yr S (q2 S _ (b3 l hl)).ss1 (hK i hi)
        λh=>hi' (mem_filter.2 ⟨hi,h⟩)
    have he:pair (G.ch l).f (∑ i∈C,x i)=∑ i∈Cl,pair (G.ch l).f (x i):=by
      rw [qv]
      exact (sum_subset (c1 _ _) dh).symm
    have hpm:=rpow_sum_le_const_mul_sum_rpow_of_nonneg (s:=Cl)
      (f:=λi=>‖pair (G.ch l).f (x i)‖) (p:=qb) (by norm_num [qb])
      (λi _=>a6 _)
    have zG:((Cl.card:ℝ)) ^ (qb-1)≤(2:ℝ) ^ qb:=by
      calc ((Cl.card:ℝ)) ^ (qb-1)≤(2:ℝ) ^ (qb-1):=
            c2 (Nat.cast_nonneg _) (by exact_mod_cast hC l hl)
              (by norm_num [qb])
        _ ≤(2:ℝ) ^ qb:=a4 (by norm_num) (by linarith)
    calc ‖pair (G.ch l).f (∑ i∈C,x i)‖ ^ qb
        ≤(∑ i∈Cl,‖pair (G.ch l).f (x i)‖) ^ qb:=by
          rw [he]
          exact c2 (a6 _) (c4 _ _) qT.le
      _ ≤(Cl.card:ℝ) ^ (qb-1)*∑ i∈Cl,‖pair (G.ch l).f (x i)‖ ^ qb:=hpm
      _ ≤(2:ℝ) ^ qb*∑ i∈C,‖pair (G.ch l).f (x i)‖ ^ qb:=
          c3 zG (a3 (c1 _ _)
            λi _ _=>a7 (a6 _) _)
            (c0 λi _=>a7 (a6 _) _) (by positivity)
  let v:ℕ→↥(V 𝕜 S):=λl=>
    if hl:l∈G.s then ⟨G.ch l,b3 l hl⟩ else ⟨qr 𝕜 S 0,qi 0⟩
  have hv :∀l∈G.s,(v l).1=G.ch l:=λl hl=>by simp [v,hl]
  have hvs :∀l∈G.s,∀l' ∈G.s,l < l' →(v l).1.J.Precedes (v l').1.J:=
    λl hl l' hl' h=>by rw [hv l hl,hv l' hl']; exact hG.successive l hl l' hl' h
  have hq :∀i∈C,∑ l∈G.s,‖pair (G.ch l).f (x i)‖ ^ qb≤(10:ℝ) ^ qb:=by
    intro i hi
    have h:=qR S v hvs (ι 𝕜 S (x i))
    have he:∑ l∈G.s,‖q0 𝕜 S (v l) (ι 𝕜 S (x i))‖ ^ qb =
        ∑ l∈G.s,‖pair (G.ch l).f (x i)‖ ^ qb:=
      a9 rfl λl hl=>by rw [atomEval_ι,hv l hl]
    rw [he] at h
    refine wY (c0 λ_ _=>
      a7 (a6 _) _) qT (h.trans ?_)
    rw [q3,inv_div,div_one];nlinarith [hx i hi]
  calc ∑ l∈G.s,‖pair (G.ch l).f (∑ i∈C,x i)‖ ^ qb
      ≤∑ l∈G.s,(2:ℝ) ^ qb*∑ i∈C,‖pair (G.ch l).f (x i)‖ ^ qb:=
        a0 hl
    _ =(2:ℝ) ^ qb*∑ i∈C,∑ l∈G.s,‖pair (G.ch l).f (x i)‖ ^ qb:=by
        rw [← mul_sum,sum_comm]
    _ ≤(2:ℝ) ^ qb*∑ _i∈C,(10:ℝ) ^ qb:=
        a1 (a0 hq) (by positivity)
    _ =(20:ℝ) ^ qb*C.card:=by
        rw [sum_const,nsmul_eq_mul,show (20:ℝ) ^ qb=2 ^ qb*10 ^ qb by
          rw [← mul_rpow (by norm_num) (by norm_num)]; norm_num]
        ring
theorem ur {T:Set (qN 𝕜)} (hTV:T⊆V 𝕜 S) (ih :∀b∈T,yX S κ b)
    {a:qN 𝕜} (ha:a∈y7 S T):yX S κ a:=by
  classical
  obtain ⟨G,hG,hf,-⟩:=ha
  intro s x K hx hK hs
  rw [hf,G.pair_f]
  rcases Nat.eq_zero_or_pos s.card with hk0 | hk0
  · rw [card_eq_zero.1 hk0]; simp
  have hk1:(1:ℝ)≤ s.card:=by exact_mod_cast hk0
  have b3 :∀l∈G.s,G.ch l∈V 𝕜 S:=λl hl=>hTV (hG.ch_mem l hl)
  set cnt:κ→ℕ:=λi=>(G.s.filter λl=>(G.ch l).J.Meets (K i)).card with hcnt
  set C:=s.filter λi=>2≤ cnt i with hC
  set N:=s.filter λi=>¬ 2≤ cnt i with hN
  have hCs:C⊆s:=c1 _ _
  have hNs:N⊆s:=c1 _ _
  have yJ :∀l∈G.s,pair (G.ch l).f (∑ i∈s,x i) =
      pair (G.ch l).f (∑ i∈C,x i) +
        pair (G.ch l).f (∑ i∈N.filter λi=>(G.ch l).J.Meets (K i),x i):=by
    intro l hl
    rw [← sum_filter_add_sum_filter_not s (λi=>2≤ cnt i),yL];congr 1;rw [qv,qv]
    refine (sum_subset (c1 _ _) λi hi hi'=>?_).symm
    exact yr S (q2 S _ (b3 l hl)).ss1
      (hK i (hNs hi)) λh=>hi' (mem_filter.2 ⟨hi,h⟩)
  rw [sum_congr rfl λl hl=>by rw [yJ l hl,mul_add],sum_add_distrib,
    norm_mul,norm_ofReal,abs_of_pos q9]
  have hA:‖∑ l∈G.s,G.α l*pair (G.ch l).f (∑ i∈C,x i)‖≤
      20*(s.card:ℝ) ^ (1/qb):=by
    refine (norm_sum_mul_le_of_sum_rpow_le_one G.s G.α _ z2
      hG.α_norm).trans ?_
    have h:=vh S hTV hG x K (λi hi=>hx i (hCs hi))
      (λi hi=>hK i (hCs hi)) λl hl=>vP S hG hs hl
    have hCk:((C.card:ℝ))≤ s.card:=by exact_mod_cast card_le_card hCs
    calc (∑ l∈G.s,‖pair (G.ch l).f (∑ i∈C,x i)‖ ^ qb) ^ (1/qb)
        ≤((20:ℝ) ^ qb*s.card) ^ (1/qb):=
          c2 (c0 λ_ _=>a7 (a6 _) _)
            (h.trans (a1 hCk (by positivity))) (by norm_num [qb])
      _ =20*(s.card:ℝ) ^ (1/qb):=by
          rw [mul_rpow (by positivity) (Nat.cast_nonneg _),← rpow_mul (by norm_num),
            mul_one_div_cancel qT.ne',rpow_one]
  have hB:‖∑ l∈G.s,G.α l *
      pair (G.ch l).f (∑ i∈N.filter λi=>(G.ch l).J.Meets (K i),x i)‖≤
      20*(s.card:ℝ) ^ (3/4:ℝ):=by
    refine (norm_sum_mul_le_of_sum_rpow_le_one G.s G.α _ z2
      hG.α_norm).trans ?_
    refine uq G.s _ (λl=>((N.filter λi=>(G.ch l).J.Meets (K i)).card:ℝ))
      (λ_ _=>a6 _) (λ_ _=>Nat.cast_nonneg _) (λl hl=>?_) ?_
    · exact (ih _ (hG.ch_mem l hl)).sub S ((c1 _ _).trans hNs) hx hK hs
    ·
      have vW:∑ l∈G.s,(N.filter λi=>(G.ch l).J.Meets (K i)).card =
          ∑ i∈N,cnt i:=by
        simp only [hcnt,card_filter]
        exact sum_comm
      have hle:∑ i∈N,cnt i≤ s.card:=
        calc ∑ i∈N,cnt i≤∑ _i∈N,1:=a0 λi hi=>by
              have:=(mem_filter.1 hi).2; omega
          _ =N.card:=by rw [sum_const,smul_eq_mul,mul_one]
          _ ≤ s.card:=card_le_card hNs
      rw [← Nat.cast_sum,vW];exact_mod_cast hle
  have pZ:(s.card:ℝ) ^ (1/qb)≤(s.card:ℝ) ^ (3/4:ℝ):=
    a4 hk1 (by norm_num [qb])
  have d8:0≤(s.card:ℝ) ^ (3/4:ℝ):=a7 (Nat.cast_nonneg _) _
  calc q3*‖∑ l∈G.s,G.α l*pair (G.ch l).f (∑ i∈C,x i) +
        ∑ l∈G.s,G.α l *
          pair (G.ch l).f (∑ i∈N.filter λi=>(G.ch l).J.Meets (K i),x i)‖
      ≤ q3*(20*(s.card:ℝ) ^ (1/qb)+20*(s.card:ℝ) ^ (3/4:ℝ)):=
        a1 ((c6 _ _).trans (c5 hA hB)) q9.le
    _ ≤20*(s.card:ℝ) ^ (3/4:ℝ):=by
        rw [q3]; nlinarith
theorem wZ {ι:Type*} (s:Finset ι) (a:ι→ℝ)
  (ha :∀i∈s,0≤ a i) :
  ∑ i∈s,a i ^ (3/4:ℝ)≤(s.card:ℝ) ^ (1/4:ℝ)*(∑ i∈s,a i) ^ (3/4:ℝ):=by
 have h:=inner_le_Lp_mul_Lq_of_nonneg (s:=s) (f:=λ_=>(1:ℝ))
  (g:=λi=>a i ^ (3/4:ℝ)) holderConjugate_four (λ_ _=>g2)
  (λi hi=>a7 (ha i hi) _)
 simp only [one_mul,one_rpow,sum_const,nsmul_eq_mul,mul_one] at h
 have h2 :∀i∈s,(a i ^ (3/4:ℝ)) ^ (4/3:ℝ)=a i:=λi hi=>by
  rw [← rpow_mul (ha i hi)]; norm_num
 rwa [sum_congr rfl h2,show (1/(4/3):ℝ)=3/4 by norm_num] at h
theorem jV {t₀ n r:ℕ} (hn:IsLabel t₀ n) (hr:1≤ r) :
    qp n r*(r:ℝ) ^ (1/4:ℝ)≤(DN n)⁻¹:=by
  have hr1:(1:ℝ)≤ r:=by exact_mod_cast hr
  have hp:1/4≤ pN n:=by have:=hn.epsN_lt; unfold pN; linarith
  unfold qp
  rw [mul_assoc,← rpow_add (by linarith)]
  have h1:(r:ℝ) ^ (-pN n+1/4)≤1:=
    rpow_le_one_of_one_le_of_nonpos hr1 (by linarith)
  calc (DN n)⁻¹*(r:ℝ) ^ (-pN n+1/4)≤(DN n)⁻¹*1:=
        a1 h1 (inv_nonneg.2 (qz n).le)
    _ =(DN n)⁻¹:=mul_one _
theorem jW {n q r:ℕ} (hq:1≤ q) (hr:1≤ r) :
  qp n r=((q:ℝ)/r) ^ pN n*qp n q:=by
 have hq0:(0:ℝ) < q:=by exact_mod_cast hq
 have hr0:(0:ℝ) < r:=by exact_mod_cast hr
 unfold qp;rw [div_rpow hq0.le hr0.le,rpow_neg hq0.le,rpow_neg hr0.le]
 have h1:(0:ℝ) < (q:ℝ) ^ pN n:=rpow_pos_of_pos hq0 _
 have h2:(0:ℝ) < (r:ℝ) ^ pN n:=rpow_pos_of_pos hr0 _
 field_simp
def qI (D:RADPart1 𝕜) (n:ℕ) (K:LIPart1):Finset ℕ:=
 (D.R n).filter λj=>(D.entry n j).I.Meets K
def kG (D:RADPart1 𝕜) (n:ℕ) (K:LIPart1):q7 𝕜:=
 ⟨D.record n,D.blk n,max (qI D n K).card 1,qI D n K,D.θ n⟩
theorem wO {D:RADPart1 𝕜} {T:Set (qN 𝕜)} (hD:D.Valid S T)
  {n:ℕ} (hn:n∈D.A) (K:LIPart1):(qI D n K).card≤ D.r n:=
 (card_le_card (c1 _ _)).trans (hD.card_R n hn)
theorem ma {D:RADPart1 𝕜} {T:Set (qN 𝕜)} (hTV:T⊆V 𝕜 S)
  (hD:D.Valid S T) {n:ℕ} (hn:n∈D.A) (K:LIPart1) :
  (kG D n K).Valid S n where
 record_valid:=(hD.record_valid n hn).mono hTV
 blk_lt:=hD.blk_lt n hn
 label_eq:=hD.label_eq n hn
 r_pos:=le_max_right _ _
 r_le:=max_le ((wO S hD hn K).trans (hD.r_le n hn))
  ((hD.r_pos n hn).trans (hD.r_le n hn))
 R_sub:=(c1 _ _).trans (hD.R_sub n hn)
 card_R:=le_max_left _ _
 θ_sign:=λj hj=>hD.θ_sign n hn j (c1 _ _ hj)
theorem kR {D:RADPart1 𝕜} {T:Set (qN 𝕜)}
  (hTB :∀b∈T,b.Basic S) (hD:D.Valid S T) {n:ℕ} (hn:n∈D.A) {y:ℕ→₀ 𝕜}
  {K:LIPart1} (hy:y.support⊆K.coords S.t₀) :
  (D.weight n:𝕜)*pair (D.Q n) y =
   (((((qI D n K).card:ℝ)/D.r n) ^ pN n:ℝ):𝕜) *
    qk S D.strong (kG D n K) n (ι 𝕜 S y):=by
 have wP:∑ j∈D.R n,D.θ n j*pair (D.entry n j).d y =
   ∑ j∈qI D n K,D.θ n j*pair (D.entry n j).d y:=by
  refine (sum_subset (c1 _ _) λj hj hj'=>?_).symm
  rw [(hD.entry_valid_of_mem hn hj).pair_d_eq_zero hTB hy
   λh=>hj' (mem_filter.2 ⟨hj,h⟩),mul_zero]
 have hbt:qk S D.strong (kG D n K) n (ι 𝕜 S y) =
   ((D.weight n*qp n (max (qI D n K).card 1):ℝ):𝕜) *
    ∑ j∈qI D n K,D.θ n j*pair (D.entry n j).d y:=by
  simp only [qk,kG,toDual_ι];rfl
 rw [D.pair_Q,wP,hbt]
 rcases Nat.eq_zero_or_pos (qI D n K).card with h0 | h0
 ·rw [card_eq_zero.1 h0,sum_empty]; simp
 ·rw [max_eq_left h0,jW h0 (hD.r_pos n hn)]
  push_cast;ring
theorem kS {D:RADPart1 𝕜} {T:Set (qN 𝕜)} (hTV:T⊆V 𝕜 S)
    (ih :∀b∈T,yX S κ b) (hD:D.Valid S T) {n:ℕ} (hn:n∈D.A)
    {s:Finset κ} {x:κ→ℕ→₀ 𝕜} {K:κ→LIPart1}
    (hx :∀i∈s,‖ι 𝕜 S (x i)‖≤1) (hK :∀i∈s,(x i).support⊆(K i).coords S.t₀)
    (hs :∀i∈s,∀i' ∈s,i < i' →(K i).Precedes (K i')) (hr:D.r n < s.card) :
    ‖pair (D.Q n) (∑ i∈s,x i)‖≤40*(s.card:ℝ) ^ (3/4:ℝ)*(DN n)⁻¹:=by
  classical
  have hTB :∀b∈T,b.Basic S:=λb hb=>q2 S b (hTV hb)
  set Sj:ℕ→Finset κ:=λj=>s.filter λi=>(K i).Meets (D.entry n j).I with hSj
  have pT :∀j∈D.R n,‖pair (D.entry n j).d (∑ i∈s,x i)‖≤
      20*((Sj j).card:ℝ) ^ (3/4:ℝ):=by
    intro j hj
    have he:=hD.entry_valid_of_mem hn hj
    have heq:pair (D.entry n j).d (∑ i∈s,x i) =
        pair (D.entry n j).d (∑ i∈Sj j,x i):=by
      rw [qv,qv]
      refine (sum_subset (c1 _ _) λi hi hi'=>?_).symm
      exact he.pair_d_eq_zero hTB (hK i hi) λh=>hi' (mem_filter.2 ⟨hi,h.symm⟩)
    rw [heq]
    exact vA he (by positivity) λb hb=>
      (ih b hb).sub S (c1 _ _) hx hK hs
  have vW:∑ j∈D.R n,(Sj j).card≤(D.R n).card+s.card:=
    sum_card_filter_meets_le hs λj _ j' hj' h=>
      hD.precedes hn h (mem_range.1 (hD.R_sub n hn hj'))
  have hRr:(D.R n).card≤ D.r n:=hD.card_R n hn
  have hcount':((∑ j∈D.R n,(Sj j).card:ℕ):ℝ)≤2*s.card:=by
    have:∑ j∈D.R n,(Sj j).card≤2*s.card:=by omega
    exact_mod_cast this
  have hk0:(0:ℝ)≤ s.card:=Nat.cast_nonneg _
  have wP:∑ j∈D.R n,((Sj j).card:ℝ) ^ (3/4:ℝ)≤
      (D.r n:ℝ) ^ (1/4:ℝ)*(2*(s.card:ℝ) ^ (3/4:ℝ)):=by
    refine (wZ _ _ λ_ _=>Nat.cast_nonneg _).trans ?_
    refine c3 (c2 (Nat.cast_nonneg _) (by exact_mod_cast hRr)
      (by norm_num)) ?_ (a7 (c0 λ_ _=>Nat.cast_nonneg _) _)
      (a7 (Nat.cast_nonneg _) _)
    calc (∑ j∈D.R n,((Sj j).card:ℝ)) ^ (3/4:ℝ)≤(2*(s.card:ℝ)) ^ (3/4:ℝ):=
          c2 (c0 λ_ _=>Nat.cast_nonneg _)
            (by push_cast at hcount'; exact hcount') (by norm_num)
      _ =(2:ℝ) ^ (3/4:ℝ)*(s.card:ℝ) ^ (3/4:ℝ):=mul_rpow (by norm_num) hk0
      _ ≤2*(s.card:ℝ) ^ (3/4:ℝ):=by
          refine a2 ?_ (a7 hk0 _)
          calc (2:ℝ) ^ (3/4:ℝ)≤2 ^ (1:ℝ):=
                a4 (by norm_num) (by norm_num)
            _ =2:=rpow_one 2
  have hq:=jV (hD.ib1 hn).isLabel (hD.r_pos n hn)
  rw [D.pair_Q,norm_mul,norm_ofReal,abs_of_nonneg (qj _ _)]
  calc qp n (D.r n)*‖∑ j∈D.R n,D.θ n j*pair (D.entry n j).d (∑ i∈s,x i)‖
      ≤ qp n (D.r n)*∑ j∈D.R n,20*((Sj j).card:ℝ) ^ (3/4:ℝ):=by
        refine a1 ((c4 _ _).trans
          (a0 λj hj=>?_)) (qj _ _)
        rw [norm_mul,hD.norm_θ hn hj,one_mul]
        exact pT j hj
    _ =20*(qp n (D.r n)*∑ j∈D.R n,((Sj j).card:ℝ) ^ (3/4:ℝ)):=by
        rw [← mul_sum]; ring
    _ ≤20*(qp n (D.r n)*((D.r n:ℝ) ^ (1/4:ℝ) *
          (2*(s.card:ℝ) ^ (3/4:ℝ)))):=by
        gcongr
        exact qj _ _
    _ =40*(s.card:ℝ) ^ (3/4:ℝ)*(qp n (D.r n)*(D.r n:ℝ) ^ (1/4:ℝ)):=by
        ring
    _ ≤40*(s.card:ℝ) ^ (3/4:ℝ)*(DN n)⁻¹:=
        a1 hq (by positivity)
theorem kT {Y Z k:ℝ} (hk:1≤ k) (hY0:0≤ Y) (hY:Y≤2*√k)
    (hZ0:0≤ Z) (hZ:Z≤ k):Y ^ (3/4:ℝ)*Z ^ (1/4:ℝ)≤2*k ^ (3/4:ℝ):=by
  have hk0:0≤ k:=by linarith
  have h1:Y ^ (3/4:ℝ)≤(2*√k) ^ (3/4:ℝ):=c2 hY0 hY (by norm_num)
  have h2:Z ^ (1/4:ℝ)≤ k ^ (1/4:ℝ):=c2 hZ0 hZ (by norm_num)
  have h3:(2*√k) ^ (3/4:ℝ)=(2:ℝ) ^ (3/4:ℝ)*k ^ (3/8:ℝ):=by
    rw [mul_rpow (by norm_num) (sqrt_nonneg _),sqrt_eq_rpow,
      ← rpow_mul hk0]
    norm_num
  have h4:(2:ℝ) ^ (3/4:ℝ)≤2:=
    calc (2:ℝ) ^ (3/4:ℝ)≤2 ^ (1:ℝ):=
          a4 (by norm_num) (by norm_num)
      _ =2:=rpow_one 2
  have h5:k ^ (3/8:ℝ)*k ^ (1/4:ℝ)≤ k ^ (3/4:ℝ):=by
    rw [← rpow_add (by linarith)]
    exact a4 hk (by norm_num)
  calc Y ^ (3/4:ℝ)*Z ^ (1/4:ℝ)≤(2*√k) ^ (3/4:ℝ)*k ^ (1/4:ℝ):=
        c3 h1 h2 (a7 hZ0 _) (a7 (by positivity) _)
    _ =(2:ℝ) ^ (3/4:ℝ)*(k ^ (3/8:ℝ)*k ^ (1/4:ℝ)):=by rw [h3,mul_assoc]
    _ ≤2*k ^ (3/4:ℝ):=c3 h4 h5 (by positivity) (by norm_num)
theorem uO {ι:Type*} (s:Finset ι) (q:ι→ℝ) {r:ℝ} (hr:0 < r)
    (hq :∀i∈s,0≤ q i) (wP:∑ i∈s,q i≤2*r) :
    ∑ i∈s,(q i/r) ^ (1/2:ℝ)≤2*√(s.card:ℝ):=by
  classical
  have h:=sum_sqrt_mul_sqrt_le s (f:=λ_=>(1:ℝ))
    (g:=λi=> if i∈s then q i/r else 0) (λ_=>g2)
    (λi=>by split_ifs with hi; exacts [div_nonneg (hq i hi) hr.le,le_rfl])
  simp only [sqrt_one,one_mul,sum_const,nsmul_eq_mul,mul_one] at h;rw [sum_ite_mem,inter_self] at h
  have bJ:∑ i∈s,q i/r≤2:=by
    rw [← sum_div,div_le_iff₀ hr]; exact wP
  calc ∑ i∈s,(q i/r) ^ (1/2:ℝ)=∑ i∈s,√(if i∈s then q i/r else 0):=
        a9 rfl λi hi=>by rw [ite_eq_leftPart1 hi,sqrt_eq_rpow]
    _ ≤√(s.card:ℝ)*√(∑ i∈s,q i/r):=h
    _ ≤√(s.card:ℝ)*2:=by
        refine a1 ?_ (sqrt_nonneg _)
        rw [sqrt_le_left (by norm_num)]
        linarith
    _ =2*√(s.card:ℝ):=mul_comm _ _
theorem uP {D:RADPart1 𝕜} {T:Set (qN 𝕜)} (hTV:T⊆V 𝕜 S)
    (hD:D.Valid S T) {A:Finset ℕ} (hA:A⊆D.A) {s:Finset κ} {x:κ→ℕ→₀ 𝕜}
    {K:κ→LIPart1} (hx :∀i∈s,‖ι 𝕜 S (x i)‖≤1)
    (hK :∀i∈s,(x i).support⊆(K i).coords S.t₀)
    (hs :∀i∈s,∀i' ∈s,i < i' →(K i).Precedes (K i'))
    (hr :∀n∈A,s.card≤ D.r n) (hk:1≤ s.card) :
    ‖∑ n∈A,D.α n*(D.weight n:𝕜)*pair (D.Q n) (∑ i∈s,x i)‖≤
      2*(s.card:ℝ) ^ (3/4:ℝ):=by
  classical
  have hTB :∀b∈T,b.Basic S:=λb hb=>q2 S b (hTV hb)
  set β:ℕ→κ→ℝ:=λn i=>(((qI D n (K i)).card:ℝ)/D.r n) ^ pN n with hβ
  set c:ℕ→κ→𝕜:=λn i=>
    qk S D.strong (kG D n (K i)) n (ι 𝕜 S (x i)) with hc
  have hk1:(1:ℝ)≤ s.card:=by exact_mod_cast hk
  have tY :∀n∈A,(0:ℝ) < D.r n:=λn hn=>by exact_mod_cast hD.r_pos n (hA hn)
  have hβ0 :∀n i,0≤β n i:=λn i=>
    a7 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
  have heq:∑ n∈A,D.α n*(D.weight n:𝕜)*pair (D.Q n) (∑ i∈s,x i) =
      ∑ p∈A×ˢ s,D.α p.1*(β p.1 p.2:𝕜)*c p.1 p.2:=by
    rw [sum_product]
    refine a9 rfl λn hn=>?_
    rw [qv,mul_sum]
    refine a9 rfl λi hi=>?_
    show D.α n*(D.weight n:𝕜)*pair (D.Q n) (x i)=D.α n*(β n i:𝕜)*c n i
    rw [mul_assoc,kR S hTB hD (hA hn) (hK i hi),← mul_assoc]
  rw [heq]
  refine (kA (A×ˢ s) (λp=>D.α p.1*(β p.1 p.2:𝕜)) (λp=>c p.1 p.2)
    holderConjugate_four).trans ?_
  have hc4:∑ p∈A×ˢ s,‖c p.1 p.2‖ ^ (4:ℝ)≤ s.card:=by
    have e4 :∀t:ℝ,t ^ (4:ℝ)=t ^ (4:ℕ):=λt=>by
      rw [← rpow_natCast]; norm_num
    simp only [e4];rw [sum_product,sum_comm]
    calc ∑ i∈s,∑ n∈A,‖c n i‖ ^ 4≤∑ _i∈s,(1:ℝ):=by
          refine a0 λi hi=>?_
          refine (ql S D.strong A (λn=>kG D n (K i))
            (λn hn=>ma S hTV hD (hA hn) (K i))
            (λh n hn n' hn' zM=>hD.strong_rule h n (hA hn) n' (hA hn') zM)
            (ι 𝕜 S (x i))).trans ?_
          exact pow_le_one₀ (a6 _) (hx i hi)
      _ =s.card:=by rw [sum_const,nsmul_eq_mul,mul_one]
  have hβ4 :∀n∈A,∑ i∈s,β n i ^ (4/3:ℝ)≤2*√(s.card:ℝ):=by
    intro n hn
    have hp:3/8≤ pN n:=by
      have:=(hD.ib1 (hA hn)).isLabel.epsN_lt; unfold pN; linarith
    have hle :∀i∈s,β n i ^ (4/3:ℝ)≤
        (((qI D n (K i)).card:ℝ)/D.r n) ^ (1/2:ℝ):=by
      intro i _
      have h0:0≤((qI D n (K i)).card:ℝ)/D.r n:=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h1:((qI D n (K i)).card:ℝ)/D.r n≤1:=by
        rw [div_le_one (tY n hn)];exact_mod_cast wO S hD (hA hn) (K i)
      show ((((qI D n (K i)).card:ℝ)/D.r n) ^ pN n) ^ (4/3:ℝ)≤ _
      rw [← rpow_mul h0]
      exact rpow_le_rpow_of_exponent_ge' h0 h1 (by norm_num) (by linarith)
    refine (a0 hle).trans (uO s _ (tY n hn)
      (λ_ _=>Nat.cast_nonneg _) ?_)
    have vW:∑ i∈s,(qI D n (K i)).card≤ s.card+(D.R n).card:=
      sum_card_filter_meets_le (s:=D.R n) (R:=s) (K:=λj=>(D.entry n j).I) (I:=K)
        (λj _ j' hj' h=>hD.precedes (hA hn) h (mem_range.1 (hD.R_sub n (hA hn) hj')))
        hs
    have hRr:=hD.card_R n (hA hn)
    have hkr:=hr n hn
    have:∑ i∈s,(qI D n (K i)).card≤2*D.r n:=by omega
    exact_mod_cast this
  have hα4:∑ p∈A×ˢ s,‖D.α p.1*(β p.1 p.2:𝕜)‖ ^ (4/3:ℝ)≤2*√(s.card:ℝ):=by
    rw [sum_product]
    calc ∑ n∈A,∑ i∈s,‖D.α n*(β n i:𝕜)‖ ^ (4/3:ℝ)
        = ∑ n∈A,‖D.α n‖ ^ (4/3:ℝ)*∑ i∈s,β n i ^ (4/3:ℝ):=by
          refine a9 rfl λn _=>?_
          rw [mul_sum]
          refine a9 rfl λi _=>?_
          rw [norm_mul,norm_ofReal,abs_of_nonneg (hβ0 n i),
            mul_rpow (a6 _) (hβ0 n i)]
      _ ≤∑ n∈A,‖D.α n‖ ^ (4/3:ℝ)*(2*√(s.card:ℝ)):=
          a0 λn hn=>a1 (hβ4 n hn)
            (a7 (a6 _) _)
      _ =(∑ n∈A,‖D.α n‖ ^ (4/3:ℝ))*(2*√(s.card:ℝ)):=by rw [sum_mul]
      _ ≤1*(2*√(s.card:ℝ)):=by
          refine a2 ?_ (by positivity)
          exact (a3 hA λ_ _ _=>
            a7 (a6 _) _).trans hD.α_norm
      _ =2*√(s.card:ℝ):=one_mul _
  rw [show (1/(4/3):ℝ)=3/4 by norm_num]
  exact kT hk1 (c0 λ_ _=>a7 (a6 _) _)
    hα4 (c0 λ_ _=>a7 (a6 _) _) hc4
theorem jX {T:Set (qN 𝕜)} (hTV:T⊆V 𝕜 S)
    (ih :∀b∈T,yX S κ b) {a:qN 𝕜} (ha:a∈qW S T) :
    yX S κ a:=by
  classical
  obtain ⟨D,hD,hf,-⟩:=ha
  intro s x K hx hK hs
  rw [hf,D.pair_f]
  rcases Nat.eq_zero_or_pos s.card with hk0 | hk0
  · rw [card_eq_zero.1 hk0]; simp
  have d8:0≤(s.card:ℝ) ^ (3/4:ℝ):=a7 (Nat.cast_nonneg _) _
  rw [← sum_filter_add_sum_filter_not D.A (λn=>D.r n < s.card)]
  have uU:‖∑ n∈D.A.filter (λn=>D.r n < s.card),
      D.α n*(D.weight n:𝕜)*pair (D.Q n) (∑ i∈s,x i)‖≤
      18*(s.card:ℝ) ^ (3/4:ℝ):=by
    have jY :∀n∈D.A,IsLabel S.t₀ n:=λn hn=>(hD.ib1 hn).isLabel
    have p0 :∀n∈D.A,IsLabel S.t₀ (D.record n).root ∧ (D.record n).root < n:=
      λn hn=>⟨(hD.isRoot hn).isLabel,hD.root_lt hn⟩
    have hC:=yG D.A (λn=>(D.record n).root) jY p0
    calc _≤∑ n∈D.A.filter (λn=>D.r n < s.card),
          ‖D.α n*(D.weight n:𝕜)*pair (D.Q n) (∑ i∈s,x i)‖:=c4 _ _
      _ ≤∑ n∈D.A.filter (λn=>D.r n < s.card),
          40*(s.card:ℝ) ^ (3/4:ℝ)*(sL (D.record n).root/DN n):=by
          refine a0 λn hn=>?_
          obtain ⟨hnA,hr⟩:=mem_filter.1 hn
          rw [norm_mul,norm_mul,norm_ofReal,abs_of_nonneg (D.wn1 n)]
          have hQ:=kS S hTV ih hD hnA hx hK hs hr
          calc ‖D.α n‖*D.weight n*‖pair (D.Q n) (∑ i∈s,x i)‖
              ≤1*sL (D.record n).root*(40*(s.card:ℝ) ^ (3/4:ℝ)*(DN n)⁻¹):=
                c3 (c3 (hD.na1 hnA) (D.ws1 n)
                  (D.wn1 n) g2) hQ (a6 _)
                  (by rw [one_mul]; exact qF _)
            _ =40*(s.card:ℝ) ^ (3/4:ℝ)*(sL (D.record n).root/DN n):=by ring
      _ ≤∑ n∈D.A,40*(s.card:ℝ) ^ (3/4:ℝ)*(sL (D.record n).root/DN n):=
          a3 (c1 _ _) λn _ _=>
            a8 (by positivity) (div_nonneg (qF _) (qz n).le)
      _ =40*(s.card:ℝ) ^ (3/4:ℝ)*∑ n∈D.A,sL (D.record n).root/DN n:=by
          rw [mul_sum]
      _ ≤40*(s.card:ℝ) ^ (3/4:ℝ)*(2/10 ^ 9):=
          a1 hC (by positivity)
      _ ≤18*(s.card:ℝ) ^ (3/4:ℝ):=by nlinarith
  have bb:=uP S hTV hD (c1 _ D.A) hx hK hs
    (λn hn=>not_lt.1 (mem_filter.1 hn).2) hk0
  calc _≤ _:=c6 _ _
    _ ≤18*(s.card:ℝ) ^ (3/4:ℝ)+2*(s.card:ℝ) ^ (3/4:ℝ):=c5 uU bb
    _ =20*(s.card:ℝ) ^ (3/4:ℝ):=by ring
theorem upperBound_of_mem_V :∀a∈V 𝕜 S,yX S κ a:=
 zQ (λ_ ha=>jE S ha)
  (λ_ hTV ih _ ha=>jX S hTV ih ha)
  (λ_ hTV ih _ ha=>ur S hTV ih ha)
end UpperPart1
variable {𝕜:Type*} [RCLike 𝕜] (S:Setup)
theorem norm_ι_sum_le_of_successive {κ:Type*} [LinearOrder κ] (s:Finset κ)
  (x:κ→ℕ→₀ 𝕜) (K:κ→LIPart1) (hx :∀i∈s,‖ι 𝕜 S (x i)‖≤1)
  (hK :∀i∈s,(x i).support⊆(K i).coords S.t₀)
  (hs :∀i∈s,∀i' ∈s,i < i' →(K i).Precedes (K i')) :
  ‖ι 𝕜 S (∑ i∈s,x i)‖≤20*(s.card:ℝ) ^ (3/4:ℝ):=
 norm_ι_le (by positivity) λa ha=>UpperPart1.upperBound_of_mem_V S a ha s x K hx hK hs
end NAPart1.CN
end
section
open Filter Topology
namespace NAPart1.CN
namespace UKKDualPart1
theorem us {ι:Type*} (a:ι→ℝ) {M:ℝ} (ha :∀i,0≤ a i) :
    ∀(k:ℕ) (s:Finset ι),s.card=k→
      (∀A⊆s,∑ i∈A,a i≤ M*(A.card:ℝ) ^ (3/4:ℝ))→
      ∑ i∈s,a i ^ 8≤ M ^ 8*∑ j∈Icc 1 k,((j:ℝ) ^ 2)⁻¹:=by
  classical
  intro k
  induction k with
  | zero=>
    intro s hs _
    rw [card_eq_zero.1 hs]
    simp
  | succ k ih=>
    intro s hs hA
    have hne:s.Nonempty:=card_pos.1 (by omega)
    obtain ⟨i₀,hi₀,b5⟩:=exists_min_image s a hne
    set K:ℝ:=((k+1:ℕ):ℝ) with hK
    have hK0:0 < K:=by positivity
    have h1:K*a i₀≤ M*K ^ (3/4:ℝ):=by
      have:=hA s le_rfl
      rw [hs] at this
      calc K*a i₀=∑ _i∈s,a i₀:=by rw [sum_const,hs,nsmul_eq_mul]
        _ ≤∑ i∈s,a i:=a0 λi hi=>b5 i hi
        _ ≤ M*K ^ (3/4:ℝ):=this
    have h2:a i₀ ^ 8≤ M ^ 8*(K ^ 2)⁻¹:=by
      have bW:(K ^ (3/4:ℝ)) ^ 4=K ^ 3:=by
        rw [← rpow_natCast,← rpow_mul hK0.le]; norm_num
      have h4:(K*a i₀) ^ 4≤(M*K ^ (3/4:ℝ)) ^ 4:=
        pow_le_pow_left₀ (a8 hK0.le (ha i₀)) h1 4
      rw [mul_pow,mul_pow,bW] at h4
      have hK3:0 < K ^ 3:=by positivity
      have h5:K*a i₀ ^ 4≤ M ^ 4:=by
        refine le_of_mul_le_mul_left ?_ hK3
        calc K ^ 3*(K*a i₀ ^ 4)=K ^ 4*a i₀ ^ 4:=by ring
          _ ≤ M ^ 4*K ^ 3:=h4
          _ =K ^ 3*M ^ 4:=by ring
      have h6:a i₀ ^ 4≤ M ^ 4/K:=by rw [le_div_iff₀ hK0]; linarith
      calc a i₀ ^ 8=(a i₀ ^ 4) ^ 2:=by ring
        _ ≤(M ^ 4/K) ^ 2:=pow_le_pow_left₀ (g9 (ha i₀) 4) h6 2
        _ =M ^ 8*(K ^ 2)⁻¹:=by field_simp
    have hs':(s.erase i₀).card=k:=by rw [card_erase_of_mem hi₀,hs]; rfl
    have ih':=ih (s.erase i₀) hs' λA hA'=>hA A (hA'.trans (erase_subset _ _))
    rw [← add_sum_erase s _ hi₀,sum_Icc_succ_top (by omega),mul_add]
    linarith
theorem kC (k:ℕ):∑ j∈Icc 1 k,((j:ℝ) ^ 2)⁻¹≤2:=by
 have h:=sum_Ioo_inv_sq_le (α:=ℝ) 0 (k+1)
 have he:Icc 1 k=Ioo 0 (k+1):=by
  ext j; simp only [mem_Icc,mem_Ioo]; omega
 rw [he]
 simpa using h
variable (𝕜:Type*) [RCLike 𝕜] (S:Setup)
structure VecListPart1 where
 s:Finset ℕ
 y:ℕ→ℕ→₀ 𝕜
 K:ℕ→LIPart1
 norm_le :∀l∈s,‖ι 𝕜 S (y l)‖≤1
 supp :∀l∈s,(y l).support⊆(K l).coords S.t₀
 succ :∀l∈s,∀l' ∈s,l < l' →(K l).Precedes (K l')
instance:Nonempty (VecListPart1 𝕜 S):=
 ⟨⟨∅,λ_=>0,λ_=>default,by simp,by simp,by simp⟩⟩
variable {𝕜 S}
namespace VecListPart1
def sum (L:VecListPart1 𝕜 S) (f:c9 𝕜 (SP 𝕜 S)):ℝ:=
 ∑ l∈L.s,‖f (ι 𝕜 S (L.y l))‖ ^ 8
def val (L:VecListPart1 𝕜 S) (f:c9 𝕜 (SP 𝕜 S)):ℝ:=L.sum f ^ (1/8:ℝ)
theorem sum_nonneg (L:VecListPart1 𝕜 S) (f:c9 𝕜 (SP 𝕜 S)):0≤ L.sum f:=
 c0 λ_ _=>g9 (a6 _) _
theorem val_nonneg (L:VecListPart1 𝕜 S) (f:c9 𝕜 (SP 𝕜 S)):0≤ L.val f:=
 a7 (L.sum_nonneg f) _
theorem val_pow (L:VecListPart1 𝕜 S) (f:c9 𝕜 (SP 𝕜 S)):L.val f ^ 8=L.sum f:=by
 rw [val,← rpow_natCast,← rpow_mul (L.sum_nonneg f)];norm_num
theorem pz (x:ℝ):x ^ (8:ℝ)=x ^ 8:=by
 rw [← rpow_natCast]; norm_num
theorem val_add_le (L:VecListPart1 𝕜 S) (f g:c9 𝕜 (SP 𝕜 S)) :
    L.val (f+g)≤ L.val f+L.val g:=by
  have h:=Lp_add_le_of_nonneg L.s (p:=8) (by norm_num)
    (f:=λl=>‖f (ι 𝕜 S (L.y l))‖) (g:=λl=>‖g (ι 𝕜 S (L.y l))‖)
    (λ_ _=>a6 _) λ_ _=>a6 _
  simp only [pz] at h
  calc L.val (f+g)≤(∑ l∈L.s,(‖f (ι 𝕜 S (L.y l))‖ +
        ‖g (ι 𝕜 S (L.y l))‖) ^ 8) ^ (1/8:ℝ):=by
        refine c2 (L.sum_nonneg _) (a0 λl _=>?_)
          (by norm_num)
        exact pow_le_pow_left₀ (a6 _) (c6 _ _) 8
    _ ≤ L.val f+L.val g:=h
theorem val_smul (L:VecListPart1 𝕜 S) (c:𝕜) (f:c9 𝕜 (SP 𝕜 S)) :
  L.val (c•f)=‖c‖*L.val f:=by
 have wP:L.sum (c•f)=‖c‖ ^ 8*L.sum f:=by
  rw [sum,sum,mul_sum]
  refine a9 rfl λl _=>?_
  rw [show (c•f) (ι 𝕜 S (L.y l))=c*f (ι 𝕜 S (L.y l)) from rfl,norm_mul,mul_pow]
 rw [val,wP,mul_rpow (pow_nonneg (norm_nonneg _) _) (L.sum_nonneg f),
  ← rpow_natCast,← rpow_mul (a6 _),
  show ((8:ℕ):ℝ)*(1/8:ℝ)=1 by norm_num,rpow_one]
 rfl
theorem sum_norm_le (L:VecListPart1 𝕜 S) (f:c9 𝕜 (SP 𝕜 S)) {A:Finset ℕ}
    (hA:A⊆L.s) :
    ∑ l∈A,‖f (ι 𝕜 S (L.y l))‖≤20*‖f‖*(A.card:ℝ) ^ (3/4:ℝ):=by
  set a:ℕ→𝕜:=λl=>f (ι 𝕜 S (L.y l)) with ha
  set ω:ℕ→𝕜:=λl=>(starRingEnd 𝕜) (a l)/((‖a l‖:ℝ):𝕜) with hω_def
  have hω :∀l,ω l*a l=((‖a l‖:ℝ):𝕜):=λl=>by
    by_cases h:a l=0
    · simp [hω_def,h]
    · have hn:((‖a l‖:ℝ):𝕜)≠0:=by
        rw [Ne,ofReal_eq_zero,norm_eq_zero]; exact h
      rw [hω_def,div_mul_eq_mul_div,RCLike.conj_mul,div_eq_iff hn];ring
  have hωn :∀l,‖ω l‖≤1:=λl=>by
    rw [hω_def,norm_div,norm_conj,norm_ofReal,abs_norm]
    exact div_self_le_one _
  have hx :∀l∈A,‖ι 𝕜 S (ω l•L.y l)‖≤1:=λl hl=>by
    rw [map_smul,norm_smul]
    calc ‖ω l‖*‖ι 𝕜 S (L.y l)‖≤1*1:=
          c3 (hωn l) (L.norm_le l (hA hl)) (a6 _) g2
      _ =1:=one_mul 1
  have ut :∀l∈A,(ω l•L.y l).support⊆(L.K l).coords S.t₀:=λl hl=>
    Finsupp.support_smul.trans (L.supp l (hA hl))
  have hup:=norm_ι_sum_le_of_successive S A (λl=>ω l•L.y l) L.K hx ut
    λl hl l' hl' h=>L.succ l (hA hl) l' (hA hl') h
  have heq:((∑ l∈A,‖a l‖:ℝ):𝕜)=f (ι 𝕜 S (∑ l∈A,ω l•L.y l)):=by
    rw [map_sum,map_sum];push_cast
    refine a9 rfl λl _=>?_
    rw [map_smul,map_smul,smul_eq_mul]
    exact (hω l).symm
  calc ∑ l∈A,‖f (ι 𝕜 S (L.y l))‖=‖((∑ l∈A,‖a l‖:ℝ):𝕜)‖:=by
        rw [norm_ofReal,abs_of_nonneg (Finset.sum_nonneg λ_ _=>norm_nonneg _)]
    _ =‖f (ι 𝕜 S (∑ l∈A,ω l•L.y l))‖:=by rw [heq]
    _ ≤‖f‖*‖ι 𝕜 S (∑ l∈A,ω l•L.y l)‖:=f.le_opNorm _
    _ ≤‖f‖*(20*(A.card:ℝ) ^ (3/4:ℝ)):=a1 hup (a6 _)
    _ =20*‖f‖*(A.card:ℝ) ^ (3/4:ℝ):=by ring
theorem sum_le (L:VecListPart1 𝕜 S) (f:c9 𝕜 (SP 𝕜 S)) :
    L.sum f≤2*(20*‖f‖) ^ 8:=by
  have h:=us (λl=>‖f (ι 𝕜 S (L.y l))‖) (M:=20*‖f‖)
    (λ_=>a6 _) L.s.card L.s rfl λA hA=>L.sum_norm_le f hA
  calc L.sum f≤(20*‖f‖) ^ 8*∑ j∈Icc 1 L.s.card,((j:ℝ) ^ 2)⁻¹:=h
    _ ≤(20*‖f‖) ^ 8*2:=
        a1 (kC _) (by positivity)
    _ =2*(20*‖f‖) ^ 8:=mul_comm _ _
theorem val_le (L:VecListPart1 𝕜 S) (f:c9 𝕜 (SP 𝕜 S)):L.val f≤22*‖f‖:=by
  have hf:=a6 f
  have h1:L.sum f≤(22*‖f‖) ^ 8:=by
    refine (L.sum_le f).trans ?_
    rw [mul_pow,mul_pow,← mul_assoc]
    have:(2:ℝ)*20 ^ 8≤22 ^ 8:=by norm_num
    exact a2 this (g9 hf 8)
  calc L.val f≤((22*‖f‖) ^ 8) ^ (1/8:ℝ):=
        c2 (L.sum_nonneg f) h1 (by norm_num)
    _ =22*‖f‖:=by
        rw [← rpow_natCast,← rpow_mul (by positivity)]
        norm_num
def single (y:ℕ→₀ 𝕜) (hy:‖ι 𝕜 S y‖≤1):VecListPart1 𝕜 S where
 s:={0}
 y _:=y
 K _:=⟨0,y.support.sup (lev S.t₀),Nat.zero_le _⟩
 norm_le _ _:=hy
 supp _ _ j hj:=LIPart1.mem_coords.2 ⟨Nat.zero_le _,le_sup (f:=lev S.t₀) hj⟩
 succ l hl l' hl' h:=by
  rw [mem_singleton] at hl hl';omega
theorem val_single (y:ℕ→₀ 𝕜) (hy:‖ι 𝕜 S y‖≤1) (f:c9 𝕜 (SP 𝕜 S)) :
  (single y hy).val f=‖f (ι 𝕜 S y)‖:=by
 rw [val,sum,single,sum_singleton,← rpow_natCast,
  ← rpow_mul (a6 _)]
 norm_num
def extend (L:VecListPart1 𝕜 S) (x:ℕ→₀ 𝕜) (K':LIPart1) (hx:‖ι 𝕜 S x‖≤1)
  (hxK:x.support⊆K'.coords S.t₀) (hK :∀l∈L.s,(L.K l).hi < K'.lo):VecListPart1 𝕜 S where
 s:=insert (L.s.sup id+1) L.s
 y l:= if l=L.s.sup id+1 then x else L.y l
 K l:= if l=L.s.sup id+1 then K' else L.K l
 norm_le l hl:=by
  rw [mem_insert] at hl
  by_cases h:l=L.s.sup id+1
  ·rw [ite_eq_leftPart1 h]; exact hx
  ·rw [ite_eq_rightPart1 h]; exact L.norm_le l (hl.resolve_left h)
 supp l hl:=by
  rw [mem_insert] at hl
  by_cases h:l=L.s.sup id+1
  ·rw [ite_eq_leftPart1 h,ite_eq_leftPart1 h]; exact hxK
  ·rw [ite_eq_rightPart1 h,ite_eq_rightPart1 h]; exact L.supp l (hl.resolve_left h)
 succ l hl l' hl' hll':=by
  have hlt :∀i∈L.s,i < L.s.sup id+1:=λi hi=>
   Nat.lt_succ_of_le (le_sup (f:=id) hi)
  rw [mem_insert] at hl hl'
  rcases hl' with rfl | hl'
  ·rcases hl with rfl | hl
   ·exact absurd hll' (lt_irrefl _)
   ·rw [ite_eq_rightPart1 (hlt l hl).ne,ite_eq_leftPart1 rfl]
    exact hK l hl
  ·have tn:l' ≠L.s.sup id+1:=(hlt l' hl').ne
   rcases hl with rfl | hl
   ·exact absurd (hll'.trans (hlt l' hl')) (lt_irrefl _)
   ·rw [ite_eq_rightPart1 (hlt l hl).ne,ite_eq_rightPart1 tn]
    exact L.succ l hl l' hl' hll'
theorem sum_extend (L:VecListPart1 𝕜 S) (x:ℕ→₀ 𝕜) (K':LIPart1) (hx:‖ι 𝕜 S x‖≤1)
  (hxK:x.support⊆K'.coords S.t₀) (hK :∀l∈L.s,(L.K l).hi < K'.lo)
  (f:c9 𝕜 (SP 𝕜 S)) :
  (L.extend x K' hx hxK hK).sum f=L.sum f+‖f (ι 𝕜 S x)‖ ^ 8:=by
 have tU:L.s.sup id+1∉L.s:=λh=>by
  have:=le_sup (f:=id) h
  simp only [id] at this;omega
 simp only [sum,extend];rw [sum_insert tU,ite_eq_leftPart1 rfl,add_comm];congr 1
 refine a9 rfl λl hl=>?_
 rw [ite_eq_rightPart1 (show l≠L.s.sup id+1 from λh=>tU (h ▸ hl))]
end VecListPart1
theorem bddAbove_val (f:c9 𝕜 (SP 𝕜 S)) :
  BddAbove (Set.range λL:VecListPart1 𝕜 S=>L.val f):=
 ⟨22*‖f‖,by rintro _ ⟨L,rfl⟩; exact L.val_le f⟩
def zd (f:c9 𝕜 (SP 𝕜 S)):ℝ:=⨆ L:VecListPart1 𝕜 S,L.val f
theorem vQ (L:VecListPart1 𝕜 S) (f:c9 𝕜 (SP 𝕜 S)):L.val f≤ zd f:=
 le_ciSup (bddAbove_val f) L
theorem uQ (f:c9 𝕜 (SP 𝕜 S)):0≤ zd f:=
 iSup_nonneg λL=>L.val_nonneg f
theorem uR (f:c9 𝕜 (SP 𝕜 S)):zd f≤22*‖f‖:=
 ciSup_le λL=>L.val_le f
theorem vV (f:c9 𝕜 (SP 𝕜 S)):‖f‖≤ zd f:=by
 refine ContinuousLinearMap.opNorm_le_bound f (uQ f) λz=>?_
 refine (zSι (𝕜:=𝕜) (S:=S)).induction_on z
  (isClosed_le (continuous_norm.comp f.continuous) (continuous_const.mul continuous_norm))
  λy=>?_
 rcases eq_or_lt_of_le (a6 (ι 𝕜 S y)) with h0 | jG
 ·rw [← h0,mul_zero,norm_eq_zero.1 h0.symm,map_zero,norm_zero]
 ·set c:=‖ι 𝕜 S y‖
  have hy:‖ι 𝕜 S (((c⁻¹:ℝ):𝕜)•y)‖≤1:=by
   rw [map_smul,norm_smul,norm_ofReal,abs_of_pos (inv_pos.2 jG),
    inv_mul_cancel₀ jG.ne']
  have h:=vQ (VecListPart1.single _ hy) f
  rw [VecListPart1.val_single,map_smul,map_smul,smul_eq_mul,norm_mul,norm_ofReal,
   abs_of_pos (inv_pos.2 jG),inv_mul_le_iff₀ jG] at h
  linarith
theorem uS (f g:c9 𝕜 (SP 𝕜 S)) :
  zd (f+g)≤ zd f+zd g:=
 ciSup_le λL=>(L.val_add_le f g).trans (c5 (vQ L f) (vQ L g))
theorem mE (c:𝕜) (f:c9 𝕜 (SP 𝕜 S)) :
  zd (c•f)=‖c‖*zd f:=by
 simp only [zd,VecListPart1.val_smul];rw [mul_iSup_of_nonneg (norm_nonneg c)]
variable (𝕜 S) in
def mW:Seminorm 𝕜 (c9 𝕜 (SP 𝕜 S)):=
 Seminorm.of zd uS mE
variable (S) in
theorem vi {f:ℕ→c9 𝕜 (SP 𝕜 S)}
    {f₀:c9 𝕜 (SP 𝕜 S)} (hR:IsReflexive 𝕜 (SP 𝕜 S)) (hf:WeakStarTendsto f f₀) (hle :∀n,‖f n‖≤1)
    {η:ℝ} (hη:0 < η) (pC :∀n,η < ‖f n-f₀‖) (m:ℕ) :
    ∃ᶠ n in atTop,∃x:ℕ→₀ 𝕜,(∀j∈x.support,m < lev S.t₀ j) ∧ ‖ι 𝕜 S x‖≤1 ∧
      η/32≤‖f n (ι 𝕜 S x)‖:=by
  have hz :∀n,∃z:SP 𝕜 S,‖z‖ < 1 ∧ η < ‖(f n-f₀) z‖:=λn=>
    (f n-f₀).exists_lt_apply_of_lt_opNorm (pC n)
  choose z hz1 hz2 using hz
  obtain ⟨φ,z₀,hφ,hzφ,hz₀⟩:=
    z9 hR (C:=1) λn=>(hz1 n).le
  obtain ⟨w,hw_def⟩ :∃w:ℕ→SP 𝕜 S,
      w= λk=>((1/2:ℝ):𝕜)•(z (φ k)-z₀):=⟨_,rfl⟩
  have hw0:WeakTendsto 𝕜 w 0:=by
    have h:=(hzφ.sub (WeakTendsto.const z₀)).const_smul ((1/2:ℝ):𝕜)
    rw [sub_self,smul_zero] at h;rw [hw_def]
    exact h
  have hwn :∀k,‖w k‖≤1:=λk=>by
    rw [hw_def,norm_smul,norm_ofReal,abs_of_pos (by norm_num:(0:ℝ) < 1/2)]
    have:=norm_sub_le (z (φ k)) z₀
    have:=(hz1 (φ k)).le
    linarith
  have ev1 :∀ᶠ k in atTop,‖(f (φ k)-f₀) z₀‖ < η/2:=by
    have h:=((hf z₀).comp hφ.tendsto_atTop).sub_const (f₀ z₀)
    rw [sub_self] at h
    have h':=h.norm
    rw [norm_zero] at h'
    filter_upwards [h'.eventually (gt_mem_nhds (by positivity:(0:ℝ) < η/2))] with k hk
    simpa using hk
  have ev2 :∀ᶠ k in atTop,‖f₀ (w k)‖ < η/8:=by
    have h:=(hw0 f₀).norm
    rw [map_zero,norm_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  set δ:=min (η/16) 1 with hδ_def
  have hδ0:0 < δ:=lt_min (by positivity) one_pos
  have hδ1:δ≤1:=min_le_right _ _
  have hδη:δ≤η/16:=min_le_left _ _
  have hev :∀ᶠ k in atTop,∃x:ℕ→₀ 𝕜,(∀j∈x.support,m < lev S.t₀ j) ∧
      ‖ι 𝕜 S x‖≤1 ∧ η/32≤‖f (φ k) (ι 𝕜 S x)‖:=by
    filter_upwards [ev1,ev2,TailPart1.eventually_exists_tail_approx S hw0 m hδ0] with k h1 h2 h3
    obtain ⟨y,hy,hyw⟩:=h3
    have hgw:η/4≤‖(f (φ k)-f₀) (w k)‖:=by
      have e:(f (φ k)-f₀) (w k) =
          ((1/2:ℝ):𝕜)*((f (φ k)-f₀) (z (φ k))-(f (φ k)-f₀) z₀):=by
        rw [hw_def,map_smul,map_sub,smul_eq_mul]
      rw [e,norm_mul,norm_ofReal,abs_of_pos (by norm_num:(0:ℝ) < 1/2)]
      have:=norm_sub_norm_le ((f (φ k)-f₀) (z (φ k))) ((f (φ k)-f₀) z₀)
      have:=hz2 (φ k)
      linarith
    have hfw:η/8≤‖f (φ k) (w k)‖:=by
      have e:(f (φ k)-f₀) (w k)=f (φ k) (w k)-f₀ (w k):=rfl
      have:=norm_sub_le (f (φ k) (w k)) (f₀ (w k))
      rw [← e] at this;linarith
    have hyn:‖ι 𝕜 S y‖≤1+δ:=by
      have:=norm_sub_le (w k) (w k-ι 𝕜 S y)
      rw [sub_sub_cancel] at this;linarith [hwn k]
    have hfy:η/16≤‖f (φ k) (ι 𝕜 S y)‖:=by
      have e1:‖f (φ k) (w k-ι 𝕜 S y)‖≤δ:=
        calc ‖f (φ k) (w k-ι 𝕜 S y)‖≤‖f (φ k)‖*‖w k-ι 𝕜 S y‖:=(f (φ k)).le_opNorm _
          _ ≤1*δ:=c3 (hle _) hyw (a6 _) g2
          _ =δ:=one_mul δ
      have e2:‖f (φ k) (w k)‖≤‖f (φ k) (ι 𝕜 S y)‖+‖f (φ k) (w k-ι 𝕜 S y)‖:=by
        calc ‖f (φ k) (w k)‖=‖f (φ k) (ι 𝕜 S y)+f (φ k) (w k-ι 𝕜 S y)‖:=by
              rw [← map_add]; congr 2; abel
          _ ≤ _:=c6 _ _
      linarith
    set t:ℝ:=(1+δ)⁻¹ with ht_def
    have ht0:0 < t:=inv_pos.2 (by linarith)
    have ht:t*(1+δ)=1:=inv_mul_cancel₀ (by linarith)
    have ht2:1/2≤ t:=by nlinarith
    refine ⟨((t:ℝ):𝕜)•y,λj hj=>hy j (Finsupp.support_smul hj),?_,?_⟩
    · rw [map_smul,norm_smul,norm_ofReal,abs_of_pos ht0]
      calc t*‖ι 𝕜 S y‖≤ t*(1+δ):=a1 hyn ht0.le
        _ =1:=ht
    · rw [map_smul,map_smul,smul_eq_mul,norm_mul,norm_ofReal,abs_of_pos ht0]
      calc η/32=1/2*(η/16):=by ring
        _ ≤ t*‖f (φ k) (ι 𝕜 S y)‖:=c3 ht2 hfy (by positivity) ht0.le
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨K₀,hK₀⟩:=Filter.eventually_atTop.1 hev
  exact ⟨φ (max N K₀),c8 (le_max_left _ _) (hφ.id_le _),hK₀ _ (le_max_right _ _)⟩
theorem sum_add_le_one {f:ℕ→c9 𝕜 (SP 𝕜 S)} {f₀:c9 𝕜 (SP 𝕜 S)}
    (hR:IsReflexive 𝕜 (SP 𝕜 S)) (hf:WeakStarTendsto f f₀) (hle :∀n,zd (f n)≤1) {η:ℝ} (hη:0 < η)
    (pC :∀n,η < ‖f n-f₀‖) (L:VecListPart1 𝕜 S):L.sum f₀+(η/32) ^ 8≤1:=by
  set m:=L.s.sup λl=>(L.K l).hi
  have vX:Tendsto (λn=>L.sum (f n)+(η/32) ^ 8) atTop
      (𝓝 (L.sum f₀+(η/32) ^ 8)):=by
    refine Tendsto.add_const _ (tendsto_finsetSum _ λl _=>?_)
    exact ((hf (ι 𝕜 S (L.y l))).norm).pow 8
  refine le_of_tendsto_of_frequently vX ?_
  refine (vi S hR hf (λn=>(vV (f n)).trans (hle n)) hη
    pC m).mono ?_
  rintro n ⟨x,hx,hxn,hfx⟩
  let K':LIPart1:=⟨m+1,max (m+1) (x.support.sup (lev S.t₀)),le_max_left _ _⟩
  have hxK:x.support⊆K'.coords S.t₀:=λj hj=>
    LIPart1.mem_coords.2
      ⟨hx j hj,c8 (le_sup (f:=lev S.t₀) hj) (le_max_right _ _)⟩
  have hK :∀l∈L.s,(L.K l).hi < K'.lo:=λl hl=>
    Nat.lt_succ_of_le (le_sup (f:=λl=>(L.K l).hi) hl)
  have h1:(L.extend x K' hxn hxK hK).sum (f n)≤1:=by
    rw [← (L.extend x K' hxn hxK hK).val_pow]
    calc (L.extend x K' hxn hxK hK).val (f n) ^ 8≤1 ^ 8:=
          pow_le_pow_left₀ ((L.extend x K' hxn hxK hK).val_nonneg _)
            ((vQ _ _).trans (hle n)) 8
      _ =1:=one_pow 8
  rw [L.sum_extend] at h1
  have h2:(η/32) ^ 8≤‖f n (ι 𝕜 S x)‖ ^ 8:=pow_le_pow_left₀ (by positivity) hfx 8
  linarith
variable (S) in
theorem hasEquivUKKNorm (hR:IsReflexive 𝕜 (SP 𝕜 S)):HasEquivUKKNorm 𝕜 (c9 𝕜 (SP 𝕜 S)) WeakStarTendsto:=by
 refine ⟨mW 𝕜 S,⟨22,λf=>⟨vV f,uR f⟩⟩,?_⟩
 intro r hr
 set c:=min (r/44/32) 1 with hc_def
 have hc:0 < c:=lt_min (by positivity) one_pos
 have hc1:c≤1:=min_le_right _ _
 have hc8:0 < c ^ 8:=by positivity
 have dk:c ^ 8≤1:=pow_le_one₀ hc.le hc1
 refine ⟨1-(1-c ^ 8) ^ (1/8:ℝ),?_,?_⟩
 ·have:(1-c ^ 8) ^ (1/8:ℝ) < 1:=
   rpow_lt_one (by linarith) (by linarith) (by norm_num)
  linarith
 ·intro f f₀ hf hle pC
  rw [sub_sub_cancel]
  have hsep' :∀n,r/44 < ‖f n-f₀‖:=λn=>by
   have:=(pC n).trans (uR (f n-f₀))
   linarith
  refine ciSup_le λL=>?_
  have key:=sum_add_le_one hR hf hle (by positivity) hsep' L
  have hc':c ^ 8≤(r/44/32) ^ 8:=pow_le_pow_left₀ hc.le (min_le_left _ _) 8
  exact c2 (L.sum_nonneg _) (by linarith) (by norm_num)
end UKKDualPart1
end NAPart1.CN
end
section
namespace NAPart1.CN
variable {𝕜:Type*} [RCLike 𝕜] (S:Setup)
theorem hasEquivUKKNorm_space:HasEquivUKKNorm 𝕜 (SP 𝕜 S) (WeakTendsto 𝕜):=
 UKKPrimalPart1.hasEquivUKKNorm (S:=S)
theorem hasEquivUKKNorm_dual (hR:IsReflexive 𝕜 (SP 𝕜 S)) :
  HasEquivUKKNorm 𝕜 (c9 𝕜 (SP 𝕜 S)) WeakStarTendsto:=
 UKKDualPart1.hasEquivUKKNorm S hR
end NAPart1.CN
end
section
namespace NAPart1
theorem exists_concrete_space_of (hW :∃T:ℕ,∀t₀≥T,Nonempty (WalshData t₀))
  (hcrit :∀(X:Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
   [TopologicalSpace.SeparableSpace X] (V:Set (c9 ℝ X)),
   V.Countable→(∀v∈V,‖v‖≤1)→(∀x:X,∀ε > 0,∃v∈V,‖x‖-ε≤‖v x‖)→
   (∀u:ℕ→c9 ℝ X,(∀n,u n∈V)→∃(φ:ℕ→ℕ) (f:c9 ℝ X),
    g7 φ ∧ WeakTendsto ℝ (u ∘ φ) f)→IsReflexive ℝ X) :
  ∃(X:Type) (_:NormedAddCommGroup X) (_:NormedSpace ℝ X),
   CompleteSpace X ∧ TopologicalSpace.SeparableSpace X ∧ ¬ FiniteDimensional ℝ X ∧
   IsReflexive ℝ X ∧ IsScalarPlusCompact ℝ X ∧ HasScalarTrace ℝ X ∧
   HasEquivUKKNorm ℝ X (WeakTendsto ℝ) ∧
   HasEquivUKKNorm ℝ (c9 ℝ X) WeakStarTendsto:=by
 obtain ⟨T,hT⟩:=hW
 let S:CN.Setup:=
  ⟨max T 4,(hT (max T 4) (le_max_left _ _)).some,le_max_right _ _⟩
 have hR:IsReflexive ℝ (CN.SP ℝ S):=
  CN.isReflexive_space S λV=>hcrit (CN.SP ℝ S) V
 exact ⟨CN.SP ℝ S,inferInstance,inferInstance,inferInstance,inferInstance,
  CN.not_finiteDimensional,hR,
  CN.isScalarPlusCompact_space S hR,CN.hasScalarTrace_space S,
  CN.hasEquivUKKNorm_space S,CN.hasEquivUKKNorm_dual S hR⟩
end NAPart1
end

theorem omaChildProof1 : OMA.R_mo_232291_R1_H1_R1.H2 := by
  intro hW hcrit
  refine NAPart1.exists_concrete_space_of ?_ ?_
  · obtain ⟨T, hT⟩ := hW
    refine ⟨T, fun t₀ ht₀ => ?_⟩
    obtain ⟨p, q, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hT t₀ ht₀
    exact ⟨⟨p, q, h1, h2, h3, h4, h5, h6, h7, h8⟩⟩
  · intro X _ _ _ _ V hVc hV₁ hnorm hseq
    exact hcrit X V hVc hV₁ hnorm hseq

end

section

/-!
# mo-232291.R1.H1.R1.H3 — WalshPart2 row-correlation data existence

Adapted from Yongxi Lin, Yuhao Lei, and Jiayuan Sheng's Lean 4 formalization
`CoolRmal/norm-attainment` (Palomar Archive snapshot `e6dc4905242d`, December 2026):
https://github.com/PalomarArchive/CoolRmal--norm-attainment--e6dc4905242d

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Modifications from upstream (Lean 4.37.0-rc2 -> 4.33.1, module flattening):
- Stripped Lean 4.37 module keywords; added 4 `dite_eq_`/`ite_eq_` compat lemmas.
- Replaced `exp_natCast_mul` with `Real.exp_nat_mul`.
- Added standalone wrapper proving `H3`.
-/

private theorem dite_eq_leftPart2 {α : Sort*} {c : Prop} [h : Decidable c] {t : c → α} {e : ¬c → α} (hc : c) :
    dite c t e = t hc := dif_pos hc
private theorem dite_eq_rightPart2 {α : Sort*} {c : Prop} [h : Decidable c] {t : c → α} {e : ¬c → α} (hc : ¬c) :
    dite c t e = e hc := dif_neg hc
private theorem ite_eq_leftPart2 {α : Sort*} {c : Prop} [h : Decidable c] {t e : α} (hc : c) :
    ite c t e = t := if_pos hc
private theorem ite_eq_rightPart2 {α : Sort*} {c : Prop} [h : Decidable c] {t e : α} (hc : ¬c) :
    ite c t e = e := if_neg hc
section
noncomputable section
namespace NormAttainmentPart2
namespace WalshPart2
def sgn (a : ZMod 2) : ℝ := if a = 0 then 1 else -1
@[simp] lemma sgn_zero : sgn 0 = 1 := by simp [sgn]
@[simp] lemma sgn_one : sgn 1 = -1 := by simp [sgn]
lemma zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide
lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp [sgn, h11]
lemma sgn_eq_one_or (a : ZMod 2) : sgn a = 1 ∨ sgn a = -1 := by
  unfold sgn; split_ifs <;> simp
lemma sgn_mul_self (a : ZMod 2) : sgn a * sgn a = 1 := by
  rcases sgn_eq_one_or a with h | h <;> rw [h] <;> norm_num
lemma univ_zmod_two : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
lemma sum_sgn_mul (b : ZMod 2) : ∑ a : ZMod 2, sgn (b * a) = if b = 0 then 2 else 0 := by
  rw [univ_zmod_two, Finset.sum_pair (by decide)]
  rcases zmod_two_cases b with rfl | rfl <;> simp [one_add_one_eq_two]
def chi {n : ℕ} (b x : Fin n → ZMod 2) : ℝ := ∏ k, sgn (b k * x k)
variable {n : ℕ}
lemma chi_comm (b x : Fin n → ZMod 2) : chi b x = chi x b := by
  simp [chi, mul_comm]
lemma chi_add_left (b b' x : Fin n → ZMod 2) : chi (b + b') x = chi b x * chi b' x := by
  simp only [chi, ← Finset.prod_mul_distrib, Pi.add_apply, add_mul, sgn_add]
lemma chi_add_right (b x x' : Fin n → ZMod 2) : chi b (x + x') = chi b x * chi b x' := by
  rw [chi_comm, chi_add_left, chi_comm x, chi_comm x']
@[simp] lemma chi_zero_left (x : Fin n → ZMod 2) : chi 0 x = 1 := by
  simp [chi]
@[simp] lemma chi_zero_right (b : Fin n → ZMod 2) : chi b 0 = 1 := by
  simp [chi]
lemma chi_mul_self (b x : Fin n → ZMod 2) : chi b x * chi b x = 1 := by
  simp only [chi, ← Finset.prod_mul_distrib, sgn_mul_self, Finset.prod_const_one]
lemma chi_eq_one_or (b x : Fin n → ZMod 2) : chi b x = 1 ∨ chi b x = -1 :=
  mul_self_eq_one_iff.mp (chi_mul_self b x)
lemma abs_chi (b x : Fin n → ZMod 2) : |chi b x| = 1 := by
  rcases chi_eq_one_or b x with h | h <;> rw [h] <;> norm_num
lemma sum_chi (b : Fin n → ZMod 2) : ∑ x, chi b x = if b = 0 then 2 ^ n else 0 := by
  have h : ∑ x, chi b x = ∏ k, ∑ a : ZMod 2, sgn (b k * a) := by
    rw [Fintype.prod_sum]; rfl
  rw [h]
  simp only [sum_sgn_mul]
  split_ifs with hb
  · subst hb; simp
  · obtain ⟨k, hk⟩ : ∃ k, b k ≠ 0 := by
      by_contra! h'
      exact hb (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
lemma add_eq_zero_iff_eq (x x' : Fin n → ZMod 2) : x + x' = 0 ↔ x = x' := by
  have key : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  simp only [funext_iff, Pi.add_apply, Pi.zero_apply, key]
lemma sum_chi_mul_chi (x x' : Fin n → ZMod 2) :
    ∑ b, chi b x * chi b x' = if x = x' then 2 ^ n else 0 := by
  simp only [← chi_add_right]
  simp only [chi_comm _ (x + x'), sum_chi, add_eq_zero_iff_eq]
end WalshPart2
end NormAttainmentPart2
end
section
noncomputable section
namespace NormAttainmentPart2
namespace WalshPart2
open Finset
abbrev Lv (t : ℕ) : Type := Fin (2 * t) → ZMod 2
abbrev Ex : Type := Fin 3 → ZMod 2
abbrev Dx : Type := Fin 2 → ZMod 2
abbrev Row (t : ℕ) : Type := Lv t × Ex
lemma card_lv (t : ℕ) : Fintype.card (Lv t) = 4 ^ t := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]; norm_num
lemma card_ex : Fintype.card Ex = 8 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; rfl
lemma card_dx : Fintype.card Dx = 4 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; rfl
lemma card_row (t : ℕ) : Fintype.card (Row t) = 8 * 4 ^ t := by
  rw [Fintype.card_prod, card_lv, card_ex, mul_comm]
lemma card_lv_dx (t : ℕ) : Fintype.card (Lv t × Dx) = 4 ^ (t + 1) := by
  rw [Fintype.card_prod, card_lv, card_dx, pow_succ]
lemma row_add_eq_zero_iff {t : ℕ} (r r' : Row t) : r + r' = 0 ↔ r = r' := by
  rw [Prod.ext_iff, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
    add_eq_zero_iff_eq, add_eq_zero_iff_eq]
def had {t : ℕ} (r s : Row t) : ℝ := chi r.1 s.1 * chi r.2 s.2
variable {t : ℕ}
lemma had_mul_had (r r' s : Row t) : had r s * had r' s = had (r + r') s := by
  simp only [had, Prod.fst_add, Prod.snd_add, chi_add_left]; ring
lemma had_mul_self (r s : Row t) : had r s * had r s = 1 := by
  rw [had_mul_had, (row_add_eq_zero_iff r r).mpr rfl]
  simp [had]
lemma had_eq_one_or (r s : Row t) : had r s = 1 ∨ had r s = -1 :=
  mul_self_eq_one_iff.mp (had_mul_self r s)
lemma sum_had_mul_had (s s' : Row t) :
    ∑ r, had r s * had r s' = if s = s' then 8 * 4 ^ t else 0 := by
  calc ∑ r, had r s * had r s'
      = ∑ x : Lv t, ∑ e : Ex, (chi x s.1 * chi x s'.1) * (chi e s.2 * chi e s'.2) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => ?_
        simp only [had]; ring
    _ = (∑ x : Lv t, chi x s.1 * chi x s'.1) * ∑ e : Ex, chi e s.2 * chi e s'.2 := by
        rw [Finset.sum_mul_sum]
    _ = _ := by
        rw [sum_chi_mul_chi, sum_chi_mul_chi]
        by_cases h : s = s'
        · subst h
          simp only [ite_true, pow_mul]
          norm_num [mul_comm]
        · have h' : ¬(s.1 = s'.1 ∧ s.2 = s'.2) := fun h' => h (Prod.ext h'.1 h'.2)
          rw [not_and_or] at h'
          rcases h' with h' | h' <;> simp [h, h']
def colp (v : Lv t → Ex) (x : Lv t) : Row t := (x, v x)
def colq (v : Lv t → Ex) (y : Lv t × Dx) : Row t := (y.1, v y.1 + Fin.cons 1 y.2)
lemma colp_injective (v : Lv t → Ex) : Function.Injective (colp v) :=
  fun _ _ h => congrArg Prod.fst h
lemma colq_injective (v : Lv t → Ex) : Function.Injective (colq v) := by
  rintro ⟨x, d⟩ ⟨x', d'⟩ h
  simp only [colq, Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  have h3 : (Fin.cons 1 d : Ex) = Fin.cons 1 d' := add_left_cancel h2
  rw [Fin.cons_right_injective (α := fun _ => ZMod 2) 1 h3]
lemma colp_ne_colq (v : Lv t → Ex) (x : Lv t) (y : Lv t × Dx) : colp v x ≠ colq v y := by
  obtain ⟨x', d⟩ := y
  intro h
  simp only [colp, colq, Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  have h3 : (Fin.cons 1 d : Ex) = 0 := by
    have := congrArg (· - v x) h2
    simpa using this.symm
  have h4 := congrFun h3 0
  simp at h4
def P (v : Lv t → Ex) (ε : Lv t → ZMod 2) (r : Row t) (x : Lv t) : ℝ :=
  sgn (ε x) * had r (colp v x) / 2 ^ t
def Q (v : Lv t → Ex) (r : Row t) (y : Lv t × Dx) : ℝ :=
  had r (colq v y) / 2 ^ (t + 1)
lemma four_pow_eq (n : ℕ) : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by
  rw [← mul_pow]; norm_num
lemma P_sq (v : Lv t → Ex) (ε : Lv t → ZMod 2) (r : Row t) (x : Lv t) :
    P v ε r x ^ 2 = 1 / 4 ^ t := by
  have h1 := sgn_mul_self (ε x)
  have h2 := had_mul_self r (colp v x)
  rw [P, four_pow_eq, div_pow, mul_pow, sq, sq, sq, h1, h2]
  ring
lemma Q_sq (v : Lv t → Ex) (r : Row t) (y : Lv t × Dx) :
    Q v r y ^ 2 = 1 / 4 ^ (t + 1) := by
  have h2 := had_mul_self r (colq v y)
  rw [Q, four_pow_eq, div_pow, sq, sq, h2]
lemma sum_P_mul_P (v : Lv t → Ex) (ε : Lv t → ZMod 2) (x x' : Lv t) :
    ∑ r, P v ε r x * P v ε r x' = if x = x' then 8 else 0 := by
  have h : ∀ r, P v ε r x * P v ε r x' =
      sgn (ε x) * sgn (ε x') / 4 ^ t * (had r (colp v x) * had r (colp v x')) := by
    intro r; rw [P, P, four_pow_eq]; ring
  simp only [h, ← Finset.mul_sum, sum_had_mul_had]
  by_cases hx : x = x'
  · subst hx
    rw [ite_eq_leftPart2 rfl, ite_eq_leftPart2 rfl, sgn_mul_self]
    field_simp
  · rw [ite_eq_rightPart2 ((colp_injective v).ne hx), ite_eq_rightPart2 hx, mul_zero]
lemma sum_Q_mul_Q (v : Lv t → Ex) (y y' : Lv t × Dx) :
    ∑ r, Q v r y * Q v r y' = if y = y' then 2 else 0 := by
  have h : ∀ r, Q v r y * Q v r y' =
      1 / 4 ^ (t + 1) * (had r (colq v y) * had r (colq v y')) := by
    intro r; rw [Q, Q, four_pow_eq]; ring
  simp only [h, ← Finset.mul_sum, sum_had_mul_had]
  by_cases hy : y = y'
  · subst hy
    rw [ite_eq_leftPart2 rfl, ite_eq_leftPart2 rfl, pow_succ]
    field_simp
    norm_num
  · rw [ite_eq_rightPart2 ((colq_injective v).ne hy), ite_eq_rightPart2 hy, mul_zero]
lemma sum_P_mul_Q (v : Lv t → Ex) (ε : Lv t → ZMod 2) (x : Lv t) (y : Lv t × Dx) :
    ∑ r, P v ε r x * Q v r y = 0 := by
  have h : ∀ r, P v ε r x * Q v r y =
      sgn (ε x) / (2 ^ t * 2 ^ (t + 1)) * (had r (colp v x) * had r (colq v y)) := by
    intro r; rw [P, Q]; ring
  simp only [h, ← Finset.mul_sum, sum_had_mul_had, ite_eq_rightPart2 (colp_ne_colq v x y), mul_zero]
def rowSum (v : Lv t → Ex) (s : Row t) : ℝ := ∑ x, had s (colp v x)
lemma rowSum_of_snd_eq_zero (v : Lv t → Ex) {s : Row t} (hs : s.2 = 0) (hs' : s ≠ 0) :
    rowSum v s = 0 := by
  have h1 : s.1 ≠ 0 := by
    intro h1; exact hs' (Prod.ext h1 hs)
  simp only [rowSum, had, colp, hs, chi_zero_left, mul_one, sum_chi, ite_eq_rightPart2 h1]
lemma sum_P_mul_P_row (v : Lv t → Ex) (ε : Lv t → ZMod 2) (r r' : Row t) :
    ∑ x, P v ε r x * P v ε r' x = rowSum v (r + r') / 4 ^ t := by
  have h : ∀ x, P v ε r x * P v ε r' x = had (r + r') (colp v x) / 4 ^ t := by
    intro x
    rw [P, P, four_pow_eq, ← had_mul_had]
    have h1 := sgn_mul_self (ε x)
    field_simp
    linear_combination (had r (colp v x) * had r' (colp v x)) * h1
  simp only [h, ← Finset.sum_div, rowSum]
def dSum (s : Row t) : ℝ := ∑ d : Dx, chi s.2 (Fin.cons 1 d)
lemma abs_dSum_le (s : Row t) : |dSum s| ≤ 4 := by
  calc |dSum s| ≤ ∑ d : Dx, |chi s.2 (Fin.cons 1 d)| := Finset.abs_sum_le_sum_abs _ _
    _ = 4 := by simp [abs_chi]
lemma sum_Q_mul_Q_row (v : Lv t → Ex) (r r' : Row t) :
    ∑ y, Q v r y * Q v r' y = rowSum v (r + r') * dSum (r + r') / 4 ^ (t + 1) := by
  have h : ∀ y, Q v r y * Q v r' y = had (r + r') (colq v y) / 4 ^ (t + 1) := by
    intro y
    rw [Q, Q, four_pow_eq, ← had_mul_had]
    field_simp
  simp only [h, ← Finset.sum_div]
  congr 1
  rw [Fintype.sum_prod_type, rowSum, dSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [had, colq, colp, chi_add_right]
  ring
end WalshPart2
end NormAttainmentPart2
end
section
noncomputable section
namespace NormAttainmentPart2
namespace WalshPart2
open Finset Real
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E]
lemma sum_exp_mul_eq (g : E → ℝ) (hg : ∀ e, g e = 1 ∨ g e = -1) (hg0 : ∑ e, g e = 0)
    (θ : ℝ) : ∑ e, exp (θ * g e) = Fintype.card E * cosh θ := by
  have h : ∀ e, exp (θ * g e) = cosh θ + g e * sinh θ := by
    intro e
    rcases hg e with h | h <;> rw [h]
    · simp [cosh_add_sinh]
    · rw [mul_neg_one, ← cosh_sub_sinh]; ring
  simp only [h, Finset.sum_add_distrib, ← Finset.sum_mul, hg0, zero_mul, add_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
lemma sum_exp_mul_le (g : E → ℝ) (hg : ∀ e, g e = 1 ∨ g e = -1) (hg0 : ∑ e, g e = 0)
    (θ : ℝ) : ∑ e, exp (θ * g e) ≤ Fintype.card E * exp (θ ^ 2 / 2) := by
  rw [sum_exp_mul_eq g hg hg0]
  exact mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq θ) (Nat.cast_nonneg _)
theorem card_upper_tail_le (f : ι → E → ℝ) (hf : ∀ i e, f i e = 1 ∨ f i e = -1)
    (hf0 : ∀ i, ∑ e, f i e = 0) {a : ℝ} (ha : 0 ≤ a) (hι : 0 < Fintype.card ι) :
    ((univ.filter fun v : ι → E => a ≤ ∑ i, f i (v i)).card : ℝ) ≤
      (Fintype.card E : ℝ) ^ Fintype.card ι * exp (-(a ^ 2 / (2 * Fintype.card ι))) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hι
  set θ := a / Fintype.card ι with hθdef
  have hθ : 0 ≤ θ := div_nonneg ha hn.le
  have h1 : ((univ.filter fun v : ι → E => a ≤ ∑ i, f i (v i)).card : ℝ) ≤
      ∑ v : ι → E, exp (θ * (∑ i, f i (v i) - a)) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro v _
    split_ifs with h
    · rw [Nat.cast_one]
      exact one_le_exp (mul_nonneg hθ (sub_nonneg.mpr h))
    · rw [Nat.cast_zero]
      exact (exp_pos _).le
  have h2 : ∑ v : ι → E, exp (θ * (∑ i, f i (v i) - a)) =
      exp (-(θ * a)) * ∏ i, ∑ e, exp (θ * f i e) := by
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← exp_sum, ← exp_add, mul_sub, Finset.mul_sum]
    ring_nf
  have h3 : ∏ i, ∑ e, exp (θ * f i e) ≤
      ((Fintype.card E : ℝ) * exp (θ ^ 2 / 2)) ^ Fintype.card ι := by
    rw [← Finset.card_univ (α := ι), ← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro i _
      exact Finset.sum_nonneg fun e _ => (exp_pos _).le
    · intro i _
      exact sum_exp_mul_le (f i) (hf i) (hf0 i) θ
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ exp (-(θ * a)) * ((Fintype.card E : ℝ) * exp (θ ^ 2 / 2)) ^ Fintype.card ι :=
        mul_le_mul_of_nonneg_left h3 (exp_pos _).le
    _ = (Fintype.card E : ℝ) ^ Fintype.card ι *
          exp (Fintype.card ι * (θ ^ 2 / 2) + -(θ * a)) := by
        rw [mul_pow, ← Real.exp_nat_mul, exp_add]
        ring
    _ = _ := by
        congr 2
        rw [hθdef]
        field_simp
        ring
theorem card_tail_le (f : ι → E → ℝ) (hf : ∀ i e, f i e = 1 ∨ f i e = -1)
    (hf0 : ∀ i, ∑ e, f i e = 0) {a : ℝ} (ha : 0 ≤ a) (hι : 0 < Fintype.card ι) :
    ((univ.filter fun v : ι → E => a ≤ |∑ i, f i (v i)|).card : ℝ) ≤
      2 * (Fintype.card E : ℝ) ^ Fintype.card ι * exp (-(a ^ 2 / (2 * Fintype.card ι))) := by
  classical
  have hsub : (univ.filter fun v : ι → E => a ≤ |∑ i, f i (v i)|) ⊆
      (univ.filter fun v : ι → E => a ≤ ∑ i, f i (v i)) ∪
        (univ.filter fun v : ι → E => a ≤ ∑ i, (fun i e => -f i e) i (v i)) := by
    intro v hv
    simp only [mem_filter, mem_univ, true_and, mem_union, Finset.sum_neg_distrib] at hv ⊢
    rcases le_total 0 (∑ i, f i (v i)) with h | h
    · left; rwa [abs_of_nonneg h] at hv
    · right; rwa [abs_of_nonpos h] at hv
  have h1 := card_upper_tail_le f hf hf0 ha hι
  have h2 := card_upper_tail_le (fun i e => -f i e)
    (fun i e => by rcases hf i e with h | h <;> simp [h])
    (fun i => by simp [Finset.sum_neg_distrib, hf0 i]) ha hι
  calc _ ≤ (((univ.filter fun v : ι → E => a ≤ ∑ i, f i (v i)) ∪
        (univ.filter fun v : ι → E => a ≤ ∑ i, (fun i e => -f i e) i (v i))).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ ((univ.filter fun v : ι → E => a ≤ ∑ i, f i (v i)).card : ℝ) +
        ((univ.filter fun v : ι → E => a ≤ ∑ i, (fun i e => -f i e) i (v i)).card : ℝ) := by
        exact_mod_cast card_union_le _ _
    _ ≤ _ := by linarith
theorem exists_forall_abs_sum_lt {κ : Type*} [Fintype κ] [Nonempty E] (F : κ → ι → E → ℝ)
    (hF : ∀ k i e, F k i e = 1 ∨ F k i e = -1) (hF0 : ∀ k i, ∑ e, F k i e = 0) {a : ℝ}
    (ha : 0 ≤ a) (hι : 0 < Fintype.card ι)
    (hsmall : 2 * Fintype.card κ * exp (-(a ^ 2 / (2 * Fintype.card ι))) < 1) :
    ∃ v : ι → E, ∀ k, |∑ i, F k i (v i)| < a := by
  classical
  by_contra! h
  have hcover : (univ : Finset (ι → E)) ⊆
      univ.biUnion fun k => univ.filter fun v : ι → E => a ≤ |∑ i, F k i (v i)| := by
    intro v _
    obtain ⟨k, hk⟩ := h v
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨k, hk⟩
  have hle : ((Fintype.card E : ℝ) ^ Fintype.card ι) ≤
      ∑ k, ((univ.filter fun v : ι → E => a ≤ |∑ i, F k i (v i)|).card : ℝ) := by
    have := (card_le_card hcover).trans card_biUnion_le
    rw [Finset.card_univ, Fintype.card_fun] at this
    exact_mod_cast this
  have hsum : ∑ k, ((univ.filter fun v : ι → E => a ≤ |∑ i, F k i (v i)|).card : ℝ) ≤
      ∑ _k : κ, 2 * (Fintype.card E : ℝ) ^ Fintype.card ι *
        exp (-(a ^ 2 / (2 * Fintype.card ι))) :=
    Finset.sum_le_sum fun k _ => card_tail_le (F k) (hF k) (hF0 k) ha hι
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hpos : (0 : ℝ) < (Fintype.card E : ℝ) ^ Fintype.card ι := by
    have : 0 < Fintype.card E := Fintype.card_pos
    positivity
  nlinarith
end WalshPart2
end NormAttainmentPart2
end
section
noncomputable section
namespace NormAttainmentPart2
namespace WalshPart2
open Finset Real
def aq (t : ℕ) : ℝ := ((4 : ℝ) ^ t) ^ (1 / 4 : ℝ)
lemma aq_pos (t : ℕ) : 0 < aq t := Real.rpow_pos_of_pos (by positivity) _
lemma aq_pow_four (t : ℕ) : aq t ^ 4 = 4 ^ t := by
  rw [aq, show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
lemma aq_sq (t : ℕ) : aq t ^ 2 = 2 ^ t := by
  have h : (aq t ^ 2) ^ 2 = ((2 : ℝ) ^ t) ^ 2 := by
    rw [← pow_mul, aq_pow_four, ← pow_mul, mul_comm, pow_mul]; norm_num
  exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h
lemma rpow_four_pow_neg_quarter (t : ℕ) : ((4 : ℝ) ^ t) ^ (-(1 / 4 : ℝ)) = (aq t)⁻¹ :=
  Real.rpow_neg (by positivity) _
lemma aq_succ_le (t : ℕ) : aq (t + 1) ≤ 2 * aq t := by
  have h1 := aq_sq (t + 1)
  have h2 := aq_sq t
  have h3 : aq (t + 1) ^ 2 ≤ (2 * aq t) ^ 2 := by
    rw [mul_pow, h1, h2, pow_succ]
    have : (0 : ℝ) < 2 ^ t := by positivity
    nlinarith
  have h4 := aq_pos t
  exact (pow_le_pow_iff_left₀ (aq_pos _).le (by positivity) two_ne_zero).mp h3
lemma two_pow_ge {t : ℕ} (ht : 16 ≤ t) : (65536 : ℝ) ≤ 2 ^ t :=
  calc (65536 : ℝ) = 2 ^ 16 := by norm_num
    _ ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) ht
lemma num_row {x : ℝ} (hx : 65536 ≤ x) : 2 * (8 * x ^ 2) * exp (-(x / 8)) < 1 := by
  have hx0 : 0 < x := by linarith
  have h := Real.pow_div_factorial_le_exp (x := x / 8) (by positivity) 3
  have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
  have h' : 2 * (8 * x ^ 2) < (x / 8) ^ 3 / 6 := by
    nlinarith [mul_pos (pow_pos hx0 2) (by linarith : (0 : ℝ) < x - 49152)]
  linarith
lemma num_cross {x : ℝ} (hx : 65536 ≤ x) :
    2 * (8 * (4 * x ^ 2) * (8 * x ^ 2)) * exp (-x) < 1 := by
  have hx0 : 0 < x := by linarith
  have h := Real.pow_div_factorial_le_exp (x := x) hx0.le 5
  have h120 : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [h120] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
  have h' : 2 * (8 * (4 * x ^ 2) * (8 * x ^ 2)) < x ^ 5 / 120 := by
    nlinarith [mul_pos (pow_pos hx0 4) (by linarith : (0 : ℝ) < x - 61440)]
  linarith
def lam (t : ℕ) : ℝ := aq t ^ 3 / 2
lemma lam_pos (t : ℕ) : 0 < lam t := by
  have := aq_pos t
  unfold lam; positivity
def IsGood {t : ℕ} (v : Lv t → Ex) : Prop := ∀ s : Row t, s.2 ≠ 0 → |rowSum v s| < lam t
lemma exists_isGood {t : ℕ} (ht : 16 ≤ t) : ∃ v : Lv t → Ex, IsGood v := by
  have hκ : (Fintype.card {s : Row t // s.2 ≠ 0} : ℝ) ≤ 8 * 4 ^ t := by
    have := Fintype.card_subtype_le (fun s : Row t => s.2 ≠ 0)
    rw [card_row] at this
    exact_mod_cast this
  have hexp : lam t ^ 2 / (2 * (Fintype.card (Lv t) : ℝ)) = 2 ^ t / 8 := by
    have h3 : lam t ^ 2 = (aq t ^ 2) ^ 3 / 4 := by rw [lam]; ring
    rw [card_lv, h3, aq_sq]
    push_cast
    rw [four_pow_eq]
    field_simp
    ring
  obtain ⟨v, hv⟩ := exists_forall_abs_sum_lt (ι := Lv t) (E := Ex)
    (κ := {s : Row t // s.2 ≠ 0})
    (fun s x e => had s.1 (x, e))
    (fun s x e => had_eq_one_or _ _)
    (fun s x => by
      simp only [had]
      rw [← Finset.mul_sum, sum_chi, ite_eq_rightPart2 s.2, mul_zero])
    (lam_pos t).le
    (by rw [card_lv]; positivity)
    (by
      rw [hexp]
      calc 2 * (Fintype.card {s : Row t // s.2 ≠ 0} : ℝ) * exp (-(2 ^ t / 8))
          ≤ 2 * (8 * 4 ^ t) * exp (-(2 ^ t / 8)) := by gcongr
        _ = 2 * (8 * ((2 : ℝ) ^ t) ^ 2) * exp (-(2 ^ t / 8)) := by rw [four_pow_eq, sq]
        _ < 1 := num_row (two_pow_ge ht))
  exact ⟨v, fun s hs => hv ⟨s, hs⟩⟩
lemma IsGood.abs_rowSum_le {t : ℕ} {v : Lv t → Ex} (hv : IsGood v) {r r' : Row t}
    (h : r ≠ r') : |rowSum v (r + r')| ≤ lam t := by
  by_cases hs : (r + r').2 = 0
  · rw [rowSum_of_snd_eq_zero v hs (fun h' => h ((row_add_eq_zero_iff r r').mp h')), abs_zero]
    exact (lam_pos t).le
  · exact (hv _ hs).le
lemma abs_sum_P_mul_P_le {t : ℕ} {v : Lv t → Ex} (hv : IsGood v) (ε : Lv t → ZMod 2)
    {r r' : Row t} (h : r ≠ r') :
    |∑ x, P v ε r x * P v ε r' x| ≤ ((4 : ℝ) ^ t) ^ (-(1 / 4 : ℝ)) := by
  rw [sum_P_mul_P_row, rpow_four_pow_neg_quarter, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 4 ^ t), div_le_iff₀ (by positivity), ← aq_pow_four]
  have h1 := hv.abs_rowSum_le h
  have h2 := aq_pos t
  calc |rowSum v (r + r')| ≤ lam t := h1
    _ ≤ aq t ^ 3 := by rw [lam]; linarith [pow_pos h2 3]
    _ = (aq t)⁻¹ * aq t ^ 4 := by field_simp
lemma abs_sum_Q_mul_Q_le {t : ℕ} {v : Lv t → Ex} (hv : IsGood v) {r r' : Row t}
    (h : r ≠ r') :
    |∑ y, Q v r y * Q v r' y| ≤ ((4 : ℝ) ^ (t + 1)) ^ (-(1 / 4 : ℝ)) := by
  rw [sum_Q_mul_Q_row, rpow_four_pow_neg_quarter, abs_div, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (t + 1)), div_le_iff₀ (by positivity)]
  have h1 := hv.abs_rowSum_le h
  have h2 := abs_dSum_le (r + r')
  have h3 := aq_succ_le t
  have h4 := aq_pos t
  have h5 := aq_pos (t + 1)
  calc |rowSum v (r + r')| * |dSum (r + r')| ≤ lam t * 4 :=
        mul_le_mul h1 h2 (abs_nonneg _) (lam_pos t).le
    _ ≤ (aq (t + 1))⁻¹ * 4 ^ (t + 1) := by
        rw [pow_succ, ← aq_pow_four, lam, inv_mul_eq_div, le_div_iff₀ h5]
        nlinarith [pow_pos h4 3]
def crossSign {t : ℕ} (v : Lv t → Ex) (v' : Lv (t + 1) → Ex) (φ : Lv (t + 1) → Lv t × Dx)
    (r : Row (t + 1)) (r' : Row t) (y : Lv (t + 1)) : ℝ :=
  had r (colp v' y) * had r' (colq v (φ y))
def IsCrossGood {t : ℕ} (v : Lv t → Ex) (v' : Lv (t + 1) → Ex) (φ : Lv (t + 1) → Lv t × Dx)
    (ε : Lv (t + 1) → ZMod 2) : Prop :=
  ∀ r r', |∑ y, sgn (ε y) * crossSign v v' φ r r' y| < aq (t + 1) ^ 3
lemma exists_isCrossGood {t : ℕ} (ht : 16 ≤ t) (v : Lv t → Ex) (v' : Lv (t + 1) → Ex)
    (φ : Lv (t + 1) → Lv t × Dx) : ∃ ε, IsCrossGood v v' φ ε := by
  have hexp : (aq (t + 1) ^ 3) ^ 2 / (2 * (Fintype.card (Lv (t + 1)) : ℝ)) = 2 ^ t := by
    have h3 : (aq (t + 1) ^ 3) ^ 2 = (aq (t + 1) ^ 2) ^ 3 := by ring
    rw [card_lv, h3, aq_sq]
    push_cast
    rw [four_pow_eq, pow_succ]
    field_simp
    ring
  obtain ⟨ε, hε⟩ := exists_forall_abs_sum_lt (ι := Lv (t + 1)) (E := ZMod 2)
    (κ := Row (t + 1) × Row t)
    (fun k y e => sgn e * crossSign v v' φ k.1 k.2 y)
    (fun k y e => by
      have h1 := had_mul_self k.1 (colp v' y)
      have h2 := had_mul_self k.2 (colq v (φ y))
      have h3 := sgn_mul_self e
      refine mul_self_eq_one_iff.mp ?_
      simp only [crossSign]
      linear_combination
        (had k.1 (colp v' y) * had k.1 (colp v' y) *
          (had k.2 (colq v (φ y)) * had k.2 (colq v (φ y)))) * h3 +
        (had k.2 (colq v (φ y)) * had k.2 (colq v (φ y))) * h1 + h2)
    (fun k y => by
      rw [← Finset.sum_mul, univ_zmod_two, Finset.sum_pair (by decide)]
      simp)
    (a := aq (t + 1) ^ 3) (by have := aq_pos (t + 1); positivity)
    (by rw [card_lv]; positivity)
    (by
      rw [hexp, Fintype.card_prod, card_row, card_row]
      push_cast
      rw [pow_succ, four_pow_eq, ← sq, mul_comm (((2 : ℝ) ^ t) ^ 2) 4]
      exact num_cross (two_pow_ge ht))
  exact ⟨ε, fun r r' => hε (r, r')⟩
lemma abs_sum_P_mul_Q_le {t : ℕ} {v : Lv t → Ex} {v' : Lv (t + 1) → Ex}
    {φ : Lv (t + 1) → Lv t × Dx} {ε : Lv (t + 1) → ZMod 2} (hε : IsCrossGood v v' φ ε)
    (r : Row (t + 1)) (r' : Row t) :
    |∑ y, P v' ε r y * Q v r' (φ y)| ≤ ((4 : ℝ) ^ (t + 1)) ^ (-(1 / 4 : ℝ)) := by
  have h : ∀ y, P v' ε r y * Q v r' (φ y) =
      sgn (ε y) * crossSign v v' φ r r' y / 4 ^ (t + 1) := by
    intro y; rw [P, Q, crossSign, four_pow_eq]; ring
  simp only [h, ← Finset.sum_div]
  rw [rpow_four_pow_neg_quarter, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (t + 1)),
    div_le_iff₀ (by positivity), ← aq_pow_four]
  have h1 := (hε r r').le
  have h2 := aq_pos (t + 1)
  calc _ ≤ aq (t + 1) ^ 3 := h1
    _ = (aq (t + 1))⁻¹ * aq (t + 1) ^ 4 := by field_simp
end WalshPart2
end NormAttainmentPart2
end
section
noncomputable section
namespace NormAttainmentPart2
namespace WalshPart2
def eRow (t : ℕ) : Row t ≃ Fin (8 * 4 ^ t) := Fintype.equivFinOfCardEq (card_row t)
def eLv (t : ℕ) : Lv t ≃ Fin (4 ^ t) := Fintype.equivFinOfCardEq (card_lv t)
def eLvDx (t : ℕ) : Lv t × Dx ≃ Fin (4 ^ (t + 1)) := Fintype.equivFinOfCardEq (card_lv_dx t)
def link (t : ℕ) (y : Lv (t + 1)) : Lv t × Dx := (eLvDx t).symm (eLv (t + 1) y)
abbrev T₀ : ℕ := 16
lemma exists_vSel (t : ℕ) : ∃ v : Lv t → Ex, T₀ ≤ t → IsGood v := by
  by_cases ht : T₀ ≤ t
  · obtain ⟨v, hv⟩ := exists_isGood ht
    exact ⟨v, fun _ => hv⟩
  · exact ⟨0, fun h => absurd h ht⟩
def vSel (t : ℕ) : Lv t → Ex := Classical.choose (exists_vSel t)
lemma isGood_vSel {t : ℕ} (ht : T₀ ≤ t) : IsGood (vSel t) :=
  Classical.choose_spec (exists_vSel t) ht
lemma exists_epsSel (t : ℕ) : ∃ ε : Lv (t + 1) → ZMod 2,
    T₀ ≤ t → IsCrossGood (vSel t) (vSel (t + 1)) (link t) ε := by
  by_cases ht : T₀ ≤ t
  · obtain ⟨ε, hε⟩ := exists_isCrossGood ht (vSel t) (vSel (t + 1)) (link t)
    exact ⟨ε, fun _ => hε⟩
  · exact ⟨0, fun h => absurd h ht⟩
def epsSel : (t : ℕ) → Lv t → ZMod 2
  | 0 => 0
  | t + 1 => Classical.choose (exists_epsSel t)
lemma isCrossGood_epsSel {t : ℕ} (ht : T₀ ≤ t) :
    IsCrossGood (vSel t) (vSel (t + 1)) (link t) (epsSel (t + 1)) :=
  Classical.choose_spec (exists_epsSel t) ht
def pW (t : ℕ) (i : Fin (8 * 4 ^ t)) (c : Fin (4 ^ t)) : ℝ :=
  P (vSel t) (epsSel t) ((eRow t).symm i) ((eLv t).symm c)
def qW (t : ℕ) (i : Fin (8 * 4 ^ t)) (c : Fin (4 ^ (t + 1))) : ℝ :=
  Q (vSel t) ((eRow t).symm i) ((eLvDx t).symm c)
lemma pW_sq (t : ℕ) (i : Fin (8 * 4 ^ t)) (c : Fin (4 ^ t)) : pW t i c ^ 2 = 1 / 4 ^ t :=
  P_sq _ _ _ _
lemma qW_sq (t : ℕ) (i : Fin (8 * 4 ^ t)) (c : Fin (4 ^ (t + 1))) :
    qW t i c ^ 2 = 1 / 4 ^ (t + 1) :=
  Q_sq _ _ _
lemma sum_pW_mul_pW (t : ℕ) (c c' : Fin (4 ^ t)) :
    ∑ i, pW t i c * pW t i c' = if c = c' then 8 else 0 := by
  simp only [pW]
  rw [Equiv.sum_comp (eRow t).symm (fun r => P (vSel t) (epsSel t) r ((eLv t).symm c) *
    P (vSel t) (epsSel t) r ((eLv t).symm c')), sum_P_mul_P]
  simp only [Equiv.apply_eq_iff_eq]
lemma sum_qW_mul_qW (t : ℕ) (c c' : Fin (4 ^ (t + 1))) :
    ∑ i, qW t i c * qW t i c' = if c = c' then 2 else 0 := by
  simp only [qW]
  rw [Equiv.sum_comp (eRow t).symm (fun r => Q (vSel t) r ((eLvDx t).symm c) *
    Q (vSel t) r ((eLvDx t).symm c')), sum_Q_mul_Q]
  simp only [Equiv.apply_eq_iff_eq]
lemma sum_pW_mul_qW (t : ℕ) (c : Fin (4 ^ t)) (c' : Fin (4 ^ (t + 1))) :
    ∑ i, pW t i c * qW t i c' = 0 := by
  simp only [pW, qW]
  rw [Equiv.sum_comp (eRow t).symm (fun r => P (vSel t) (epsSel t) r ((eLv t).symm c) *
    Q (vSel t) r ((eLvDx t).symm c')), sum_P_mul_Q]
lemma abs_sum_pW_mul_pW_le {t : ℕ} (ht : T₀ ≤ t) {i i' : Fin (8 * 4 ^ t)} (h : i ≠ i') :
    |∑ c, pW t i c * pW t i' c| ≤ ((4 : ℝ) ^ t) ^ (-(1 / 4 : ℝ)) := by
  simp only [pW]
  rw [Equiv.sum_comp (eLv t).symm (fun x => P (vSel t) (epsSel t) ((eRow t).symm i) x *
    P (vSel t) (epsSel t) ((eRow t).symm i') x)]
  exact abs_sum_P_mul_P_le (isGood_vSel ht) _ ((eRow t).symm.injective.ne h)
lemma abs_sum_qW_mul_qW_le {t : ℕ} (ht : T₀ ≤ t) {i i' : Fin (8 * 4 ^ t)} (h : i ≠ i') :
    |∑ c, qW t i c * qW t i' c| ≤ ((4 : ℝ) ^ (t + 1)) ^ (-(1 / 4 : ℝ)) := by
  simp only [qW]
  rw [Equiv.sum_comp (eLvDx t).symm (fun y => Q (vSel t) ((eRow t).symm i) y *
    Q (vSel t) ((eRow t).symm i') y)]
  exact abs_sum_Q_mul_Q_le (isGood_vSel ht) ((eRow t).symm.injective.ne h)
lemma abs_sum_pW_mul_qW_le {t : ℕ} (ht : T₀ ≤ t) (i : Fin (8 * 4 ^ (t + 1)))
    (i' : Fin (8 * 4 ^ t)) :
    |∑ c, pW (t + 1) i c * qW t i' c| ≤ ((4 : ℝ) ^ (t + 1)) ^ (-(1 / 4 : ℝ)) := by
  simp only [pW, qW]
  rw [← Equiv.sum_comp (eLv (t + 1))]
  simp only [Equiv.symm_apply_apply]
  exact abs_sum_P_mul_Q_le (φ := link t) (isCrossGood_epsSel ht) _ _
end WalshPart2
end NormAttainmentPart2
end
section
noncomputable section
namespace NormAttainmentPart2
structure WalshData (t₀ : ℕ) where
  p : (t : ℕ) → Fin (8 * 4 ^ t) → Fin (4 ^ t) → ℝ
  q : (t : ℕ) → Fin (8 * 4 ^ t) → Fin (4 ^ (t + 1)) → ℝ
  p_sq : ∀ t i c, p t i c ^ 2 = 1 / 4 ^ t
  q_sq : ∀ t i c, q t i c ^ 2 = 1 / 4 ^ (t + 1)
  col_pp : ∀ t c c', ∑ i, p t i c * p t i c' = if c = c' then 8 else 0
  col_qq : ∀ t c c', ∑ i, q t i c * q t i c' = if c = c' then 2 else 0
  col_pq : ∀ t c c', ∑ i, p t i c * q t i c' = 0
  row_pp : ∀ t, t₀ ≤ t → ∀ i i', i ≠ i' →
    |∑ c, p t i c * p t i' c| ≤ ((4 : ℝ) ^ t) ^ (-(1 / 4 : ℝ))
  row_qq : ∀ t, t₀ ≤ t → ∀ i i', i ≠ i' →
    |∑ c, q t i c * q t i' c| ≤ ((4 : ℝ) ^ (t + 1)) ^ (-(1 / 4 : ℝ))
  cross : ∀ t, t₀ ≤ t → ∀ i i',
    |∑ c, p (t + 1) i c * q t i' c| ≤ ((4 : ℝ) ^ (t + 1)) ^ (-(1 / 4 : ℝ))
theorem exists_walshData : ∃ T : ℕ, ∀ t₀, T ≤ t₀ → Nonempty (WalshData t₀) :=
  ⟨WalshPart2.T₀, fun _ ht₀ => ⟨{
    p := WalshPart2.pW
    q := WalshPart2.qW
    p_sq := WalshPart2.pW_sq
    q_sq := WalshPart2.qW_sq
    col_pp := WalshPart2.sum_pW_mul_pW
    col_qq := WalshPart2.sum_qW_mul_qW
    col_pq := WalshPart2.sum_pW_mul_qW
    row_pp := fun _ ht _ _ h => WalshPart2.abs_sum_pW_mul_pW_le (ht₀.trans ht) h
    row_qq := fun _ ht _ _ h => WalshPart2.abs_sum_qW_mul_qW_le (ht₀.trans ht) h
    cross := fun _ ht i i' => WalshPart2.abs_sum_pW_mul_qW_le (ht₀.trans ht) i i' }⟩⟩
end NormAttainmentPart2
end

theorem omaChildProof2 : OMA.R_mo_232291_R1_H1_R1.H3 := by
  obtain ⟨T, hT⟩ := NormAttainmentPart2.exists_walshData
  refine ⟨T, fun t₀ ht₀ => ?_⟩
  obtain ⟨W⟩ := hT t₀ ht₀
  exact ⟨W.p, W.q, W.p_sq, W.q_sq, W.col_pp, W.col_qq, W.col_pq, W.row_pp, W.row_qq, W.cross⟩

end

section

/-!
# mo-232291.R1.H1.R1.H4 — Countable norming reflexivity criterion

Adapted from Yongxi Lin, Yuhao Lei, and Jiayuan Sheng's Lean 4 formalization
`CoolRmal/norm-attainment` (Palomar Archive snapshot `e6dc4905242d`, December 2026):
https://github.com/PalomarArchive/CoolRmal--norm-attainment--e6dc4905242d

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Modifications from upstream (Lean 4.37.0-rc2 -> 4.33.1, module flattening):
- Stripped Lean 4.37 module keywords; added 4 `dite_eq_`/`ite_eq_` compat lemmas.
- Applied Mathlib 4.33.1 API renamings (`continuous_subtype_val`, `WeakBilin.eval_continuous`, `ContinuousMap.one_apply`).
- Added standalone wrapper proving `H4`.
-/

private theorem dite_eq_leftPart3 {α : Sort*} {c : Prop} [h : Decidable c] {t : c → α} {e : ¬c → α} (hc : c) :
    dite c t e = t hc := dif_pos hc
private theorem dite_eq_rightPart3 {α : Sort*} {c : Prop} [h : Decidable c] {t : c → α} {e : ¬c → α} (hc : ¬c) :
    dite c t e = e hc := dif_neg hc
private theorem ite_eq_leftPart3 {α : Sort*} {c : Prop} [h : Decidable c] {t e : α} (hc : c) :
    ite c t e = t := if_pos hc
private theorem ite_eq_rightPart3 {α : Sort*} {c : Prop} [h : Decidable c] {t e : α} (hc : ¬c) :
    ite c t e = e := if_neg hc
section
noncomputable section
open Filter Topology
namespace NormAttainmentPart3
variable (𝕜 : Type*) [RCLike 𝕜]
def IsReflexive (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)
def WeakTendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (u : ℕ → E) (x : E) :
    Prop :=
  ∀ f : StrongDual 𝕜 E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))
variable {𝕜}
def WeakStarTendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (u : ℕ → StrongDual 𝕜 E) (f : StrongDual 𝕜 E) : Prop :=
  ∀ x : E, Tendsto (fun n => u n x) atTop (𝓝 (f x))
def ev {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (x : X) (f : StrongDual 𝕜 X) :
    StrongDual 𝕜 (X →L[𝕜] X) :=
  f.comp (ContinuousLinearMap.apply 𝕜 X x)
variable (𝕜)
def projTensor (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    Submodule 𝕜 (StrongDual 𝕜 (X →L[𝕜] X)) :=
  (Submodule.span 𝕜 (Set.range fun p : X × StrongDual 𝕜 X => ev p.1 p.2)).topologicalClosure
def HasScalarTrace (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∃ z ∈ projTensor 𝕜 X, z (ContinuousLinearMap.id 𝕜 X) = 1 ∧
    ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0
def IsScalarPlusCompact (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ T : X →L[𝕜] X, ∃ (c : 𝕜) (K : X →L[𝕜] X),
    IsCompactOperator K ∧ T = c • ContinuousLinearMap.id 𝕜 X + K
variable {𝕜}
def IsUKK {E : Type*} [AddCommGroup E] (ν : E → ℝ) (conv : (ℕ → E) → E → Prop) : Prop :=
  ∀ s > 0, ∃ ρ > 0, ∀ (u : ℕ → E) (u₀ : E), conv u u₀ → (∀ n, ν (u n) ≤ 1) →
    (∀ n, s ≤ ν (u n - u₀)) → ν u₀ ≤ 1 - ρ
variable (𝕜)
def HasEquivUKKNorm (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (conv : (ℕ → E) → E → Prop) : Prop :=
  ∃ ν : Seminorm 𝕜 E, (∃ C : ℝ, ∀ x, ‖x‖ ≤ ν x ∧ ν x ≤ C * ‖x‖) ∧ IsUKK ν conv
end NormAttainmentPart3
end
section
noncomputable section
open Filter Topology
namespace NormAttainmentPart3
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
theorem WeakTendsto.unique {u : ℕ → E} {x y : E} (hx : WeakTendsto 𝕜 u x)
    (hy : WeakTendsto 𝕜 u y) : x = y :=
  (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).2 fun f => tendsto_nhds_unique (hx f) (hy f)
theorem weakTendsto_of_tendsto {u : ℕ → E} {x : E} (h : Tendsto u atTop (𝓝 x)) :
    WeakTendsto 𝕜 u x :=
  fun f => (f.continuous.tendsto x).comp h
theorem WeakTendsto.comp_tendsto {u : ℕ → E} {x : E} (h : WeakTendsto 𝕜 u x) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : WeakTendsto 𝕜 (u ∘ φ) x :=
  fun f => (h f).comp hφ
theorem WeakTendsto.comp_strictMono {u : ℕ → E} {x : E} (h : WeakTendsto 𝕜 u x) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : WeakTendsto 𝕜 (u ∘ φ) x :=
  h.comp_tendsto hφ.tendsto_atTop
theorem norm_inclusionInDoubleDual (x : E) :
    ‖NormedSpace.inclusionInDoubleDual 𝕜 E x‖ = ‖x‖ :=
  (NormedSpace.inclusionInDoubleDualLi 𝕜).norm_map x
theorem WeakTendsto.exists_norm_le {u : ℕ → E} {x : E} (h : WeakTendsto 𝕜 u x) :
    ∃ C, ∀ n, ‖u n‖ ≤ C := by
  have hb : ∀ f : StrongDual 𝕜 E,
      ∃ C, ∀ n, ‖NormedSpace.inclusionInDoubleDual 𝕜 E (u n) f‖ ≤ C := fun f => by
    obtain ⟨C, hC⟩ := (h f).norm.bddAbove_range
    exact ⟨C, fun n => hC ⟨n, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hb
  exact ⟨C, fun n => by simpa only [norm_inclusionInDoubleDual] using hC n⟩
theorem WeakTendsto.norm_le_of_eventually_le {u : ℕ → E} {x : E} (h : WeakTendsto 𝕜 u x)
    {C : ℝ} (hC : ∀ᶠ n in atTop, ‖u n‖ ≤ C) : ‖x‖ ≤ C := by
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' 𝕜 x
  have hlim : Tendsto (fun n => ‖g (u n)‖) atTop (𝓝 ‖x‖) := by
    simpa [hgx] using (h g).norm
  refine le_of_tendsto hlim (hC.mono fun n hn => ?_)
  calc ‖g (u n)‖ ≤ ‖g‖ * ‖u n‖ := g.le_opNorm _
    _ ≤ 1 * ‖u n‖ := by gcongr
    _ ≤ C := by simpa using hn
theorem tendsto_of_isCompactOperator_of_weakTendsto {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {K : E →L[𝕜] F} (hK : IsCompactOperator K) {u : ℕ → E} {x : E}
    (h : WeakTendsto 𝕜 u x) : Tendsto (fun n => K (u n)) atTop (𝓝 (K x)) := by
  obtain ⟨C, hC⟩ := h.exists_norm_le
  obtain ⟨L, hL, hKL⟩ := hK.image_closedBall_subset_compact C
  have hmem : ∀ n, K (u n) ∈ L := fun n =>
    hKL ⟨u n, mem_closedBall_zero_iff.2 (hC n), rfl⟩
  have hw : WeakTendsto 𝕜 (fun n => K (u n)) (K x) := fun g => h (g.comp K)
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨y, -, ψ, hψ, hy⟩ := hL.tendsto_subseq fun n => hmem (ns n)
  have hyx : y = K x :=
    (weakTendsto_of_tendsto hy).unique ((hw.comp_tendsto hns).comp_strictMono hψ)
  exact ⟨ψ, hyx ▸ hy⟩
theorem weakTendsto_of_weakStarTendsto (hE : IsReflexive 𝕜 E) {u : ℕ → StrongDual 𝕜 E}
    {f : StrongDual 𝕜 E} (h : WeakStarTendsto u f) : WeakTendsto 𝕜 u f := by
  intro Φ
  obtain ⟨x, rfl⟩ := hE Φ
  exact h x
theorem exists_weakStarTendsto_subseq [TopologicalSpace.SeparableSpace E]
    {u : ℕ → StrongDual 𝕜 E} {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (f : StrongDual 𝕜 E), StrictMono φ ∧ WeakStarTendsto (u ∘ φ) f ∧
      ‖f‖ ≤ C := by
  obtain ⟨f, hf, φ, hφ, hlim⟩ := WeakDual.isSeqCompact_closedBall 𝕜 E (0 : StrongDual 𝕜 E) C
    (x := fun n => StrongDual.toWeakDual (u n)) fun n => by simpa using hu n
  refine ⟨φ, WeakDual.toStrongDual f, hφ, fun x => ?_, by simpa using hf⟩
  exact ((WeakBilin.eval_continuous (topDualPairing 𝕜 E) x).tendsto f).comp hlim
theorem exists_dual_forall_mem_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F)) {z : F} (hz : z ∉ S) :
    ∃ f : StrongDual 𝕜 F, (∀ y ∈ S, f y = 0) ∧ f z ≠ 0 := by
  have : IsClosed (S : Set F) := hS
  have hz' : S.mkQ z ≠ 0 := by simpa [Submodule.Quotient.mk_eq_zero] using hz
  obtain ⟨g, hg⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) hz'
  refine ⟨g.comp S.mkQL, fun y hy => ?_, hg⟩
  simp [(Submodule.Quotient.mk_eq_zero S).2 hy]
theorem separableSpace_of_separableSpace_dual {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [TopologicalSpace.SeparableSpace (StrongDual 𝕜 F)] :
    TopologicalSpace.SeparableSpace F := by
  obtain ⟨φ, hφ⟩ := TopologicalSpace.exists_dense_seq (StrongDual 𝕜 F)
  have hy : ∀ n, ∃ y : F, ‖y‖ ≤ 1 ∧ ‖φ n‖ / 2 ≤ ‖φ n y‖ := by
    intro n
    rcases eq_or_ne (φ n) 0 with h0 | h0
    · exact ⟨0, by simp, by simp [h0]⟩
    · obtain ⟨y, hy1, hy2⟩ := (φ n).exists_lt_apply_of_lt_opNorm
        (half_lt_self (norm_pos_iff.2 h0))
      exact ⟨y, hy1.le, hy2.le⟩
  choose y hy1 hy2 using hy
  let S := (Submodule.span 𝕜 (Set.range y)).topologicalClosure
  have hS : ∀ z, z ∈ S := by
    intro z
    by_contra hz
    obtain ⟨g, hgS, hgz⟩ :=
      exists_dual_forall_mem_eq_zero (Submodule.isClosed_topologicalClosure _) hz
    have hg : 0 < ‖g‖ := norm_pos_iff.2 fun h => hgz (by simp [h])
    obtain ⟨n, hn⟩ := hφ.exists_dist_lt g (by positivity : 0 < ‖g‖ / 4)
    rw [dist_eq_norm] at hn
    have hgy : g (y n) = 0 :=
      hgS _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩))
    have h1 : ‖φ n (y n)‖ ≤ ‖g‖ / 4 := by
      calc ‖φ n (y n)‖ = ‖(g - φ n) (y n)‖ := by simp [hgy]
        _ ≤ ‖g - φ n‖ * ‖y n‖ := (g - φ n).le_opNorm _
        _ ≤ ‖g‖ / 4 * 1 := by gcongr; exact hy1 n
        _ = ‖g‖ / 4 := by ring
    have h2 : ‖g‖ - ‖φ n‖ ≤ ‖g - φ n‖ := norm_sub_norm_le g (φ n)
    linarith [hy2 n]
  have hsep : TopologicalSpace.IsSeparable (S : Set F) := by
    rw [Submodule.topologicalClosure_coe]
    exact (TopologicalSpace.IsSeparable.span (R := 𝕜)
      (Set.countable_range y).isSeparable).closure
  rw [← TopologicalSpace.isSeparable_univ_iff]
  convert hsep
  exact (Set.eq_univ_of_forall hS).symm
theorem separableSpace_dual_of_isReflexive [TopologicalSpace.SeparableSpace E]
    (hE : IsReflexive 𝕜 E) : TopologicalSpace.SeparableSpace (StrongDual 𝕜 E) := by
  have : TopologicalSpace.SeparableSpace (StrongDual 𝕜 (StrongDual 𝕜 E)) :=
    hE.denseRange.separableSpace (NormedSpace.inclusionInDoubleDual 𝕜 E).continuous
  exact separableSpace_of_separableSpace_dual (𝕜 := 𝕜)
theorem exists_weakTendsto_subseq [TopologicalSpace.SeparableSpace E] (hE : IsReflexive 𝕜 E)
    {u : ℕ → E} {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (x : E), StrictMono φ ∧ WeakTendsto 𝕜 (u ∘ φ) x ∧ ‖x‖ ≤ C := by
  have := separableSpace_dual_of_isReflexive hE
  obtain ⟨φ, Φ, hφ, hlim, hΦ⟩ := exists_weakStarTendsto_subseq (E := StrongDual 𝕜 E)
    (u := fun n => NormedSpace.inclusionInDoubleDual 𝕜 E (u n)) (C := C)
    fun n => by rw [norm_inclusionInDoubleDual]; exact hu n
  obtain ⟨x, rfl⟩ := hE Φ
  exact ⟨φ, x, hφ, fun f => hlim f, by rwa [norm_inclusionInDoubleDual] at hΦ⟩
theorem IsReflexive.dual (hE : IsReflexive 𝕜 E) : IsReflexive 𝕜 (StrongDual 𝕜 E) := by
  intro Φ
  refine ⟨Φ.comp (NormedSpace.inclusionInDoubleDual 𝕜 E), ?_⟩
  ext Ψ
  obtain ⟨x, rfl⟩ := hE Ψ
  rfl
theorem IsReflexive.of_dual [CompleteSpace E] (h : IsReflexive 𝕜 (StrongDual 𝕜 E)) :
    IsReflexive 𝕜 E := by
  intro Ψ₀
  by_contra hΨ₀
  push Not at hΨ₀
  set J := NormedSpace.inclusionInDoubleDual 𝕜 E
  let S : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) :=
    LinearMap.range (J : E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E))
  have hz : Ψ₀ ∉ S := by
    rintro ⟨x, hx⟩
    exact hΨ₀ x hx
  obtain ⟨Θ, hΘS, hΘ⟩ := @exists_dual_forall_mem_eq_zero 𝕜 _ (StrongDual 𝕜 (StrongDual 𝕜 E)) _ _
    S (NormedSpace.inclusionInDoubleDualLi 𝕜).isometry.isUniformInducing.isComplete_range.isClosed
    Ψ₀ hz
  obtain ⟨f, rfl⟩ := h Θ
  have hf : f = 0 := by
    ext x
    simpa [J] using hΘS (J x) ⟨x, rfl⟩
  exact hΘ (by simp [hf])
theorem exists_unit_weakTendsto_zero [TopologicalSpace.SeparableSpace E] (hE : IsReflexive 𝕜 E)
    (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ u : ℕ → E, (∀ n, ‖u n‖ = 1) ∧ WeakTendsto 𝕜 u 0 := by
  obtain ⟨R, f, -, hfR, hsep⟩ := exists_seq_norm_le_one_le_norm_sub (𝕜 := 𝕜) hinf
  obtain ⟨φ, x, hφ, hx, -⟩ := exists_weakTendsto_subseq hE hfR
  set d : ℕ → E := fun n => f (φ (n + 1)) - f (φ n)
  have hd1 : ∀ n, 1 ≤ ‖d n‖ := fun n => hsep (hφ.injective.ne (Nat.succ_ne_self n))
  have hd0 : ∀ n, d n ≠ 0 := fun n h => by
    have := hd1 n
    rw [h, norm_zero] at this
    linarith
  have hdw : ∀ g : StrongDual 𝕜 E, Tendsto (fun n => g (d n)) atTop (𝓝 0) := by
    intro g
    have h1 : Tendsto (fun n => g (f (φ (n + 1)))) atTop (𝓝 (g x)) :=
      (hx g).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => g (f (φ n))) atTop (𝓝 (g x)) := hx g
    simpa [d] using h1.sub h2
  refine ⟨fun n => (‖d n‖⁻¹ : 𝕜) • d n, fun n => norm_smul_inv_norm (hd0 n), fun g => ?_⟩
  rw [map_zero]
  refine squeeze_zero_norm (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 (hdw g))
  rw [map_smul, smul_eq_mul, norm_mul]
  have hle : ‖(‖d n‖⁻¹ : 𝕜)‖ ≤ 1 := by
    rw [norm_inv, RCLike.norm_ofReal, abs_norm]
    exact inv_le_one_of_one_le₀ (hd1 n)
  calc ‖(‖d n‖⁻¹ : 𝕜)‖ * ‖g (d n)‖ ≤ 1 * ‖g (d n)‖ := by gcongr
    _ = ‖g (d n)‖ := one_mul _
theorem exists_convexCombination_norm_lt {u : ℕ → E} (h : WeakTendsto 𝕜 u 0) (N : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (s : Finset ℕ) (w : ℕ → ℝ), (∀ n ∈ s, N ≤ n) ∧ (∀ n ∈ s, 0 ≤ w n) ∧
      ∑ n ∈ s, w n = 1 ∧ ‖∑ n ∈ s, ((w n : ℝ) : 𝕜) • u n‖ < ε := by
  let _ : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  have _ : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
  by_contra hcon
  push Not at hcon
  set v : ℕ → E := fun k => u (k + N)
  have hdisj : Disjoint (Metric.ball (0 : E) ε) (convexHull ℝ (Set.range v)) := by
    rw [Set.disjoint_left]
    intro y hy hyA
    rw [convexHull_range_eq_exists_affineCombination] at hyA
    obtain ⟨s, w, hw0, hw1, rfl⟩ := hyA
    rw [Finset.affineCombination_eq_linear_combination s v w hw1, mem_ball_zero_iff] at hy
    have key := hcon (s.map (addRightEmbedding N)) (fun n => w (n - N))
      (by simp) (by simpa using hw0) (by simpa using hw1)
    simp only [Finset.sum_map, addRightEmbedding_apply, add_tsub_cancel_right] at key
    simp only [v, RCLike.real_smul_eq_coe_smul (K := 𝕜)] at hy
    linarith
  obtain ⟨g, c, hg1, hg2⟩ := RCLike.geometric_hahn_banach_open (𝕜 := 𝕜) (convex_ball 0 ε)
    Metric.isOpen_ball (convex_convexHull ℝ _) hdisj
  have hc : 0 < c := by simpa using hg1 0 (Metric.mem_ball_self hε)
  have hle : ∀ k, c ≤ RCLike.re (g (u (k + N))) := fun k =>
    hg2 _ (subset_convexHull ℝ _ ⟨k, rfl⟩)
  have hlim : Tendsto (fun k => RCLike.re (g (u (k + N)))) atTop (𝓝 0) := by
    have := (RCLike.continuous_re.tendsto _).comp ((h g).comp (tendsto_add_atTop_nat N))
    simpa [Function.comp_def] using this
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hc)).exists
  exact absurd (hle k) (not_le.2 hk)
theorem isCompact_closedBall_weakSpace (hE : IsReflexive 𝕜 E) :
    IsCompact (toWeakSpace 𝕜 E '' Metric.closedBall (0 : E) 1) := by
  have hK := WeakDual.isCompact_closedBall (𝕜 := 𝕜) (E := StrongDual 𝕜 E) 0 1
  have hrange : WeakDual.toStrongDual ⁻¹' Metric.closedBall
      (0 : StrongDual 𝕜 (StrongDual 𝕜 E)) 1 ⊆
        Set.range (NormedSpace.inclusionInDoubleDualWeak 𝕜 E) := by
    intro Φ _
    obtain ⟨x, hx⟩ := hE (WeakDual.toStrongDual Φ)
    exact ⟨toWeakSpace 𝕜 E x, hx⟩
  have hc := (NormedSpace.isEmbedding_inclusionInDoubleDualWeak 𝕜 E).isInducing.isCompact_preimage'
    hK hrange
  have key : ∀ w : WeakSpace 𝕜 E,
      ‖WeakDual.toStrongDual (NormedSpace.inclusionInDoubleDualWeak 𝕜 E w)‖ =
        ‖(toWeakSpace 𝕜 E).symm w‖ :=
    fun w => norm_inclusionInDoubleDual ((toWeakSpace 𝕜 E).symm w)
  convert hc using 1
  ext w
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, Set.mem_image]
  rw [key]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hw
    exact ⟨(toWeakSpace 𝕜 E).symm w, hw, by simp⟩
end NormAttainmentPart3
end
section
noncomputable section
open Filter Topology
namespace NormAttainmentPart3
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
section Weak
variable {u v : ℕ → E} {x y : E}
theorem WeakTendsto.const (x : E) : WeakTendsto 𝕜 (fun _ : ℕ => x) x :=
  fun _ => tendsto_const_nhds
theorem WeakTendsto.add (hu : WeakTendsto 𝕜 u x) (hv : WeakTendsto 𝕜 v y) :
    WeakTendsto 𝕜 (fun n => u n + v n) (x + y) := fun f => by
  simpa only [map_add] using (hu f).add (hv f)
theorem WeakTendsto.neg (hu : WeakTendsto 𝕜 u x) : WeakTendsto 𝕜 (fun n => -u n) (-x) :=
  fun f => by simpa only [map_neg] using (hu f).neg
theorem WeakTendsto.sub (hu : WeakTendsto 𝕜 u x) (hv : WeakTendsto 𝕜 v y) :
    WeakTendsto 𝕜 (fun n => u n - v n) (x - y) := fun f => by
  simpa only [map_sub] using (hu f).sub (hv f)
theorem WeakTendsto.smul {c : ℕ → 𝕜} {c₀ : 𝕜} (hc : Tendsto c atTop (𝓝 c₀))
    (hu : WeakTendsto 𝕜 u x) : WeakTendsto 𝕜 (fun n => c n • u n) (c₀ • x) := fun f => by
  simpa only [map_smul, smul_eq_mul] using hc.mul (hu f)
theorem WeakTendsto.const_smul (hu : WeakTendsto 𝕜 u x) (c : 𝕜) :
    WeakTendsto 𝕜 (fun n => c • u n) (c • x) :=
  hu.smul tendsto_const_nhds
theorem WeakTendsto.smul_zero_of_bounded {c : ℕ → 𝕜} {A : ℝ} (hc : ∀ n, ‖c n‖ ≤ A)
    (hu : WeakTendsto 𝕜 u 0) : WeakTendsto 𝕜 (fun n => c n • u n) 0 := fun f => by
  have h := hu f
  rw [map_zero] at h ⊢
  simp only [map_smul, smul_eq_mul]
  exact isBoundedUnder_le_mul_tendsto_zero ⟨A, eventually_map.2 (Eventually.of_forall hc)⟩ h
theorem WeakTendsto.map {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F)
    (hu : WeakTendsto 𝕜 u x) : WeakTendsto 𝕜 (fun n => T (u n)) (T x) :=
  fun f => hu (f.comp T)
theorem weakTendsto_sub_iff : WeakTendsto 𝕜 u x ↔ WeakTendsto 𝕜 (fun n => u n - x) 0 := by
  constructor
  · intro h
    simpa using h.sub (WeakTendsto.const x)
  · intro h
    simpa using h.add (WeakTendsto.const x)
theorem WeakTendsto.shift (hu : WeakTendsto 𝕜 u x) (k : ℕ) :
    WeakTendsto 𝕜 (fun n => u (n + k)) x :=
  fun f => (tendsto_add_atTop_iff_nat (f := fun n => f (u n)) k).2 (hu f)
theorem WeakTendsto.of_tendsto_of_eq {u : ℕ → E} {x : E} (h : Tendsto u atTop (𝓝 x)) :
    WeakTendsto 𝕜 u x :=
  weakTendsto_of_tendsto h
end Weak
section WeakStar
variable {u v : ℕ → StrongDual 𝕜 E} {f g : StrongDual 𝕜 E}
theorem WeakStarTendsto.const (f : StrongDual 𝕜 E) : WeakStarTendsto (fun _ : ℕ => f) f :=
  fun _ => tendsto_const_nhds
theorem WeakStarTendsto.add (hu : WeakStarTendsto u f) (hv : WeakStarTendsto v g) :
    WeakStarTendsto (fun n => u n + v n) (f + g) := fun x => by
  simpa using (hu x).add (hv x)
theorem WeakStarTendsto.sub (hu : WeakStarTendsto u f) (hv : WeakStarTendsto v g) :
    WeakStarTendsto (fun n => u n - v n) (f - g) := fun x => by
  simpa using (hu x).sub (hv x)
theorem WeakStarTendsto.smul {c : ℕ → 𝕜} {c₀ : 𝕜} (hc : Tendsto c atTop (𝓝 c₀))
    (hu : WeakStarTendsto u f) : WeakStarTendsto (fun n => c n • u n) (c₀ • f) := fun x => by
  simpa using hc.mul (hu x)
theorem WeakStarTendsto.const_smul (hu : WeakStarTendsto u f) (c : 𝕜) :
    WeakStarTendsto (fun n => c • u n) (c • f) :=
  hu.smul tendsto_const_nhds
theorem WeakStarTendsto.comp_strictMono (hu : WeakStarTendsto u f) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : WeakStarTendsto (u ∘ φ) f :=
  fun x => (hu x).comp hφ.tendsto_atTop
theorem WeakStarTendsto.shift (hu : WeakStarTendsto u f) (k : ℕ) :
    WeakStarTendsto (fun n => u (n + k)) f :=
  fun x => (tendsto_add_atTop_iff_nat (f := fun n => u n x) k).2 (hu x)
theorem WeakStarTendsto.comp_right (hu : WeakStarTendsto u f) (T : E →L[𝕜] E) :
    WeakStarTendsto (fun n => (u n).comp T) (f.comp T) :=
  fun x => hu (T x)
end WeakStar
theorem Submodule.mem_of_weakTendsto (F : Submodule 𝕜 E) (hF : IsClosed (F : Set E))
    {u : ℕ → E} {x : E} (hu : ∀ n, u n ∈ F) (h : WeakTendsto 𝕜 u x) : x ∈ F := by
  by_contra hx
  have : IsClosed (F : Set E) := hF
  have hne : (F.mkQL x : E ⧸ F) ≠ 0 := by
    rw [Submodule.mkQL_apply, Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    exact hx
  obtain ⟨g, hg⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) hne
  have hlim := h (g.comp F.mkQL)
  have h0 : ∀ n, (g.comp F.mkQL) (u n) = 0 := fun n => by
    rw [ContinuousLinearMap.comp_apply, Submodule.mkQL_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero F).2 (hu n), map_zero]
  simp only [h0] at hlim
  exact hg (tendsto_nhds_unique hlim tendsto_const_nhds)
end NormAttainmentPart3
end
section
noncomputable section
open Filter Topology Set
namespace NormAttainmentPart3
variable {𝕜 : Type*} [RCLike 𝕜]
lemma norm_I_le_one : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
  rw [RCLike.norm_I]
  split_ifs <;> norm_num
lemma norm_le_abs_re_add_abs_im (z : 𝕜) : ‖z‖ ≤ |RCLike.re z| + |RCLike.im z| := by
  have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := norm_I_le_one
  calc ‖z‖ = ‖(RCLike.re z : 𝕜) + (RCLike.im z : 𝕜) * RCLike.I‖ := by rw [RCLike.re_add_im]
    _ ≤ ‖(RCLike.re z : 𝕜)‖ + ‖(RCLike.im z : 𝕜) * RCLike.I‖ := norm_add_le _ _
    _ ≤ |RCLike.re z| + |RCLike.im z| * 1 := by
        rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
        gcongr
    _ = |RCLike.re z| + |RCLike.im z| := by rw [mul_one]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
theorem weakTendsto_of_weakStarTendsto_of_mem {V : Set (StrongDual 𝕜 X)}
    (hseq : ∀ u : ℕ → StrongDual 𝕜 X, (∀ n, u n ∈ V) →
      ∃ (φ : ℕ → ℕ) (f : StrongDual 𝕜 X), StrictMono φ ∧ WeakTendsto 𝕜 (u ∘ φ) f)
    {u : ℕ → StrongDual 𝕜 X} (hu : ∀ n, u n ∈ V) {f : StrongDual 𝕜 X}
    (h : WeakStarTendsto u f) : WeakTendsto 𝕜 u f := by
  intro Φ
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, g, hφ, hg⟩ := hseq (u ∘ ns) fun n => hu (ns n)
  have hgf : g = f := by
    ext x
    exact tendsto_nhds_unique (hg (NormedSpace.inclusionInDoubleDual 𝕜 X x))
      ((h x).comp (hns.comp hφ.tendsto_atTop))
  subst hgf
  exact ⟨φ, hg Φ⟩
section Rotation
variable {V : Set (StrongDual 𝕜 X)}
lemma weakSeqCompact_union_smul
    (hseq : ∀ u : ℕ → StrongDual 𝕜 X, (∀ n, u n ∈ V) →
      ∃ (φ : ℕ → ℕ) (f : StrongDual 𝕜 X), StrictMono φ ∧ WeakTendsto 𝕜 (u ∘ φ) f) (c : 𝕜) :
    ∀ u : ℕ → StrongDual 𝕜 X, (∀ n, u n ∈ V ∪ (c • ·) '' V) →
      ∃ (φ : ℕ → ℕ) (f : StrongDual 𝕜 X), StrictMono φ ∧ WeakTendsto 𝕜 (u ∘ φ) f := by
  intro u hu
  have h : ∀ n, ∃ a : 𝕜, ∃ w ∈ V, ‖a‖ ≤ 1 + ‖c‖ ∧ u n = a • w := by
    intro n
    rcases hu n with h | ⟨w, hw, h⟩
    · exact ⟨1, u n, h, by simp, by simp⟩
    · exact ⟨c, w, hw, by linarith [norm_nonneg c], h.symm⟩
  choose a w hw ha hu' using h
  obtain ⟨φ, f, hφ, hf⟩ := hseq w hw
  obtain ⟨a₀, -, ψ, hψ, ha₀⟩ := tendsto_subseq_of_bounded
    (Metric.isBounded_closedBall (x := (0 : 𝕜)) (r := 1 + ‖c‖)) (x := a ∘ φ)
    fun n => mem_closedBall_zero_iff.2 (ha (φ n))
  refine ⟨φ ∘ ψ, a₀ • f, hφ.comp hψ, ?_⟩
  have hseq' : u ∘ (φ ∘ ψ) = fun n => ((a ∘ φ) ∘ ψ) n • ((w ∘ φ) ∘ ψ) n :=
    funext fun n => hu' _
  rw [hseq']
  exact WeakTendsto.smul ha₀ (hf.comp_strictMono hψ)
lemma exists_two_mul_abs_re_le (hnorm : ∀ x : X, ∀ ε > 0, ∃ v ∈ V, ‖x‖ - ε ≤ ‖v x‖) (x : X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ V ∪ ((RCLike.I : 𝕜) • ·) '' V, ‖x‖ - ε ≤ 2 * |RCLike.re (v x)| := by
  obtain ⟨v, hv, hvx⟩ := hnorm x ε hε
  have hle := norm_le_abs_re_add_abs_im (v x)
  rcases le_total |RCLike.im (v x)| |RCLike.re (v x)| with h | h
  · exact ⟨v, Or.inl hv, by linarith⟩
  · refine ⟨(RCLike.I : 𝕜) • v, Or.inr ⟨v, hv, rfl⟩, ?_⟩
    rw [smul_apply, smul_eq_mul, RCLike.I_mul_re, abs_neg]
    linarith
end Rotation
variable [TopologicalSpace.SeparableSpace X]
theorem exists_seq_tendsto_of_mem_closure {A : Set (WeakDual 𝕜 X)}
    (hA : ∀ a ∈ A, ‖WeakDual.toStrongDual a‖ ≤ 1) {k : WeakDual 𝕜 X} (hk : k ∈ closure A) :
    ∃ u : ℕ → WeakDual 𝕜 X, (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 k) := by
  set B := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 X) 1
  have hAB : A ⊆ B := fun a ha => by simpa [B] using hA a ha
  have hkB : k ∈ B := closure_minimal hAB (WeakDual.isClosed_closedBall 0 1) hk
  have := WeakDual.metrizable_of_isCompact 𝕜 X B (WeakDual.isCompact_closedBall 0 1)
  have hk' : (⟨k, hkB⟩ : B) ∈ closure (Subtype.val ⁻¹' A : Set B) := by
    rw [closure_subtype, Subtype.image_preimage_coe, inter_eq_right.2 hAB]
    exact hk
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hk'
  exact ⟨fun n => (u n : WeakDual 𝕜 X), hu, (continuous_subtype_val.tendsto _).comp hlim⟩
section Closure
variable {V : Set (StrongDual 𝕜 X)} (hV₁ : ∀ v ∈ V, ‖v‖ ≤ 1)
include hV₁
omit [TopologicalSpace.SeparableSpace X] in
lemma norm_le_one_of_mem_closure {k : WeakDual 𝕜 X}
    (hk : k ∈ closure (WeakDual.toStrongDual ⁻¹' V)) : ‖WeakDual.toStrongDual k‖ ≤ 1 := by
  have h : WeakDual.toStrongDual ⁻¹' V ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 X) 1 :=
    fun v hv => by simpa using hV₁ (WeakDual.toStrongDual v) hv
  simpa using closure_minimal h (WeakDual.isClosed_closedBall 0 1) hk
omit [TopologicalSpace.SeparableSpace X] in
lemma isCompact_closure_preimage : IsCompact (closure (WeakDual.toStrongDual ⁻¹' V)) :=
  (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 X) 1).of_isClosed_subset isClosed_closure
    fun k hk => by simpa using norm_le_one_of_mem_closure hV₁ hk
variable (hseq : ∀ u : ℕ → StrongDual 𝕜 X, (∀ n, u n ∈ V) →
      ∃ (φ : ℕ → ℕ) (f : StrongDual 𝕜 X), StrictMono φ ∧ WeakTendsto 𝕜 (u ∘ φ) f)
include hseq
lemma exists_seq_weakTendsto_of_mem_closure {k : WeakDual 𝕜 X}
    (hk : k ∈ closure (WeakDual.toStrongDual ⁻¹' V)) :
    ∃ u : ℕ → StrongDual 𝕜 X, (∀ n, u n ∈ V) ∧ WeakTendsto 𝕜 u (WeakDual.toStrongDual k) := by
  obtain ⟨u, hu, hlim⟩ := exists_seq_tendsto_of_mem_closure (fun a ha => hV₁ _ ha) hk
  exact ⟨fun n => WeakDual.toStrongDual (u n), hu,
    weakTendsto_of_weakStarTendsto_of_mem hseq hu fun x =>
      ((WeakBilin.eval_continuous (topDualPairing 𝕜 X) x).tendsto k).comp hlim⟩
lemma isSeparable_image_closure (hVc : V.Countable) :
    TopologicalSpace.IsSeparable
      (WeakDual.toStrongDual '' closure (WeakDual.toStrongDual ⁻¹' V)) := by
  set S := (Submodule.span 𝕜 V).topologicalClosure
  have hS : TopologicalSpace.IsSeparable (S : Set (StrongDual 𝕜 X)) := by
    rw [Submodule.topologicalClosure_coe]
    exact (TopologicalSpace.IsSeparable.span (R := 𝕜) hVc.isSeparable).closure
  refine hS.mono ?_
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨u, hu, hlim⟩ := exists_seq_weakTendsto_of_mem_closure hV₁ hseq hk
  exact Submodule.mem_of_weakTendsto S (Submodule.isClosed_topologicalClosure _)
    (fun n => Submodule.le_topologicalClosure _ (Submodule.subset_span (hu n))) hlim
theorem continuousOn_closure (Φ : StrongDual 𝕜 (StrongDual 𝕜 X)) :
    ContinuousOn (fun k : WeakDual 𝕜 X => Φ (WeakDual.toStrongDual k))
      (closure (WeakDual.toStrongDual ⁻¹' V)) := by
  set W := WeakDual.toStrongDual ⁻¹' V
  set F := fun k : WeakDual 𝕜 X => Φ (WeakDual.toStrongDual k)
  have hW : ∀ a ∈ W, ‖WeakDual.toStrongDual a‖ ≤ 1 := fun a ha => hV₁ _ ha
  have hF : ∀ (u : ℕ → WeakDual 𝕜 X) (k : WeakDual 𝕜 X), (∀ n, u n ∈ W) →
      Tendsto u atTop (𝓝 k) → Tendsto (fun n => F (u n)) atTop (𝓝 (F k)) :=
    fun u k hu hlim => weakTendsto_of_weakStarTendsto_of_mem hseq hu
      (fun x => ((WeakBilin.eval_continuous (topDualPairing 𝕜 X) x).tendsto k).comp hlim) Φ
  intro k₀ _
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set A := W ∩ {w | ε / 2 ≤ dist (F w) (F k₀)}
  have hk₀A : k₀ ∉ closure A := by
    intro h
    obtain ⟨u, hu, hlim⟩ := exists_seq_tendsto_of_mem_closure (A := A) (fun a ha => hW a ha.1) h
    obtain ⟨n, hn⟩ := ((hF u k₀ (fun n => (hu n).1) hlim).eventually
      (Metric.ball_mem_nhds _ (half_pos hε))).exists
    exact absurd (hu n).2 (not_le.2 hn)
  have hfar : ∀ k ∈ closure W, ε ≤ dist (F k) (F k₀) → k ∈ closure A := by
    intro k hk hfk
    obtain ⟨u, hu, hlim⟩ := exists_seq_tendsto_of_mem_closure hW hk
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [(hF u k hu hlim).eventually (Metric.ball_mem_nhds _ (half_pos hε))]
      with n hn
    refine ⟨hu n, ?_⟩
    have h1 := dist_triangle (F k) (F (u n)) (F k₀)
    have h2 := dist_comm (F k) (F (u n))
    show ε / 2 ≤ dist (F (u n)) (F k₀)
    linarith
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hk₀A)] with k hk hkA
  by_contra hcon
  exact hkA (hfar k hk (not_lt.1 hcon))
end Closure
end NormAttainmentPart3
end
section
noncomputable section
open MeasureTheory Filter Topology Set
namespace NormAttainmentPart3
section Abstract
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]
theorem exists_measure_of_nonneg {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] C(Ω, ℝ)) (ℓ : V →ₗ[ℝ] ℝ) (M : ℝ)
    (h : ∀ v c, (∀ ω, 0 ≤ A v ω + c) → 0 ≤ ℓ v + c * M) :
    ∃ ν : Measure Ω, IsFiniteMeasure ν ∧ ν.real univ = M ∧ ∀ v, ∫ ω, A v ω ∂ν = ℓ v := by
  let B : V × ℝ →ₗ[ℝ] C(Ω, ℝ) := A.coprod (LinearMap.smulRight LinearMap.id 1)
  let L : V × ℝ →ₗ[ℝ] ℝ := ℓ.coprod (LinearMap.smulRight LinearMap.id M)
  have hB : ∀ p ω, B p ω = A p.1 ω + p.2 := fun p ω => by simp [B]
  have hL : ∀ p, L p = ℓ p.1 + p.2 * M := fun p => by simp [L]
  have hpos : ∀ p, 0 ≤ B p → 0 ≤ L p := by
    intro p hp
    rw [hL]
    exact h _ _ fun ω => (hB p ω) ▸ hp ω
  have hker : LinearMap.ker B ≤ LinearMap.ker L := by
    intro p hp
    rw [LinearMap.mem_ker] at hp ⊢
    have h1 := hpos p (by rw [hp])
    have h2 := hpos (-p) (by rw [map_neg, hp, neg_zero])
    rw [map_neg] at h2
    linarith
  let f : C(Ω, ℝ) →ₗ.[ℝ] ℝ :=
    ⟨LinearMap.range B, (LinearMap.ker B).liftQ L hker ∘ₗ B.quotKerEquivRange.symm.toLinearMap⟩
  have hf : ∀ p, f ⟨B p, LinearMap.mem_range_self B p⟩ = L p := by
    intro p
    simp [f]
  have hnonneg : ∀ x : f.domain, (x : C(Ω, ℝ)) ∈ PointedCone.positive ℝ C(Ω, ℝ) → 0 ≤ f x := by
    rintro ⟨g, p, rfl⟩ hg
    exact (hf p).symm ▸ hpos p hg
  have hdense : ∀ g, ∃ x : f.domain, (x : C(Ω, ℝ)) + g ∈ PointedCone.positive ℝ C(Ω, ℝ) := by
    intro g
    refine ⟨⟨B (0, ‖g‖), LinearMap.mem_range_self B _⟩, ?_⟩
    refine ContinuousMap.le_def.mpr fun ω => ?_
    have := (abs_le.mp ((g.norm_coe_le_norm ω).trans_eq' (Real.norm_eq_abs _).symm)).1
    change 0 ≤ B (0, ‖g‖) ω + g ω
    rw [hB]
    simp only [map_zero, ContinuousMap.zero_apply, zero_add]
    linarith
  obtain ⟨G, hGf, hGpos⟩ := riesz_extension (PointedCone.positive ℝ C(Ω, ℝ)) f hnonneg hdense
  have hGB : ∀ p, G (B p) = L p := fun p => (hGf ⟨B p, _⟩).trans (hf p)
  let Λ : CompactlySupportedContinuousMap Ω ℝ →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀
      { toFun := fun g => G g.toContinuousMap
        map_add' := fun g g' => by
          rw [← map_add]
          rfl
        map_smul' := fun c g => by
          rw [RingHom.id_apply, ← map_smul]
          rfl }
      (fun g hg => hGpos _ (fun ω => hg ω))
  have hΛ : ∀ g : C(Ω, ℝ), ∫ ω, g ω ∂(RealRMK.rieszMeasure Λ) = G g := fun g =>
    RealRMK.integral_rieszMeasure Λ (CompactlySupportedContinuousMap.continuousMapEquiv g)
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, ?_, fun v => ?_⟩
  · have := hΛ 1
    simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one] at this
    rw [this, show (1 : C(Ω, ℝ)) = B (0, 1) by ext ω; simp [hB], hGB, hL]
    simp
  · rw [hΛ, show A v = B (v, 0) by ext ω; simp [hB], hGB, hL]
    simp
end Abstract
section CK
variable {K : Type*} [TopologicalSpace K]
def boolSign (s : Bool) : ℝ := if s then 1 else -1
@[simp] lemma boolSign_true : boolSign true = 1 := rfl
@[simp] lemma boolSign_false : boolSign false = -1 := rfl
lemma abs_boolSign (s : Bool) : |boolSign s| = 1 := by cases s <;> simp
def signedLift : C(K, ℝ) →ₗ[ℝ] C(K × Bool, ℝ) where
  toFun g := ⟨fun p => boolSign p.2 * g p.1,
    ((continuous_of_discreteTopology (f := boolSign)).comp continuous_snd).mul
      (g.continuous.comp continuous_fst)⟩
  map_add' g g' := by ext p; simp [mul_add]
  map_smul' c g := by ext p; simp [mul_left_comm]
@[simp] lemma signedLift_apply (g : C(K, ℝ)) (p : K × Bool) :
    signedLift g p = boolSign p.2 * g p.1 := rfl
variable [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
theorem exists_measure_signed (Λ : StrongDual ℝ C(K, ℝ)) :
    ∃ ν : Measure (K × Bool), IsFiniteMeasure ν ∧ ν.real univ = ‖Λ‖ ∧
      ∀ g : C(K, ℝ), Λ g = ∫ p, boolSign p.2 * g p.1 ∂ν := by
  have hpos : ∀ g c, (∀ p, 0 ≤ signedLift g p + c) → 0 ≤ Λ g + c * ‖Λ‖ := by
    intro g c hgc
    rcases isEmpty_or_nonempty K with hK | hK
    · have hg : ∀ g : C(K, ℝ), g = 0 := fun g => ContinuousMap.ext fun k => isEmptyElim k
      have hΛ : ‖Λ‖ = 0 := le_antisymm (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun g => by
        simp [hg g]) (norm_nonneg Λ)
      simp [hg g, hΛ]
    have habs : ∀ k, |g k| ≤ c := fun k => by
      have h1 := hgc (k, true)
      have h2 := hgc (k, false)
      simp only [signedLift_apply, boolSign_true, boolSign_false] at h1 h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hc : 0 ≤ c := (abs_nonneg _).trans (habs hK.some)
    have hgn : ‖g‖ ≤ c := (ContinuousMap.norm_le g hc).mpr fun k =>
      (Real.norm_eq_abs _).le.trans (habs k)
    have h3 : -(Λ g) ≤ ‖Λ‖ * c := by
      calc -(Λ g) ≤ |Λ g| := neg_le_abs _
        _ = ‖Λ g‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖Λ‖ * ‖g‖ := Λ.le_opNorm g
        _ ≤ ‖Λ‖ * c := by gcongr
    linarith
  obtain ⟨ν, hν, hνM, hνΛ⟩ :=
    exists_measure_of_nonneg (signedLift (K := K)) (Λ : C(K, ℝ) →ₗ[ℝ] ℝ) ‖Λ‖ hpos
  exact ⟨ν, hν, hνM, fun g => (hνΛ g).symm⟩
theorem exists_measures_sub (Λ : StrongDual ℝ C(K, ℝ)) :
    ∃ μ₁ μ₂ : Measure K, IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧
      ∀ g : C(K, ℝ), Λ g = ∫ k, g k ∂μ₁ - ∫ k, g k ∂μ₂ := by
  obtain ⟨ν, hν, -, hΛ⟩ := exists_measure_signed Λ
  set S : Set (K × Bool) := Prod.snd ⁻¹' {true}
  have hS : MeasurableSet S := measurable_snd (measurableSet_singleton true)
  refine ⟨(ν.restrict S).map Prod.fst, (ν.restrict Sᶜ).map Prod.fst, inferInstance,
    inferInstance, fun g => ?_⟩
  have hg : Integrable (fun p : K × Bool => boolSign p.2 * g p.1) ν :=
    (signedLift g).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hΛ, ← integral_add_compl hS hg,
    integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable,
    integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable,
    setIntegral_congr_fun hS (g := fun p => g p.1) fun p hp => by simp_all [S],
    setIntegral_congr_fun hS.compl (g := fun p => -g p.1) fun p hp => by
      simp only [S, mem_compl_iff, Set.mem_preimage, mem_singleton_iff, Bool.not_eq_true] at hp
      simp [hp],
    integral_neg, sub_eq_add_neg]
end CK
theorem weakTendsto_zero_of_tendsto_pointwise {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {g : ℕ → C(K, ℝ)} {C : ℝ} (hb : ∀ n, ‖g n‖ ≤ C)
    (hp : ∀ k, Tendsto (fun n => g n k) atTop (𝓝 0)) : WeakTendsto ℝ g 0 := by
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  intro Λ
  obtain ⟨ν, hν, -, hΛ⟩ := exists_measure_signed Λ
  have key : Tendsto (fun n => ∫ p, boolSign p.2 * g n p.1 ∂ν) atTop (𝓝 (∫ _p, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (signedLift (g n)).continuous.aestronglyMeasurable) (integrable_const C)
      (fun n => Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_)
    · rw [norm_mul, Real.norm_eq_abs, abs_boolSign, one_mul]
      exact (g n).norm_coe_le_norm p.1 |>.trans (hb n)
    · simpa using (hp p.1).const_mul (boolSign p.2)
  rw [integral_zero] at key
  rw [map_zero]
  simpa only [hΛ] using key
end NormAttainmentPart3
end
section
noncomputable section
open MeasureTheory Filter Topology Set
namespace NormAttainmentPart3
variable {𝕜 : Type*} [RCLike 𝕜]
lemma eq_of_forall_re_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f g : StrongDual 𝕜 E} (h : ∀ x, RCLike.re (f x) = RCLike.re (g x)) : f = g := by
  ext x
  refine RCLike.ext (h x) ?_
  have h1 := h ((RCLike.I : 𝕜) • x)
  simp only [map_smul, smul_eq_mul, RCLike.I_mul_re] at h1
  linarith
lemma stronglyMeasurable_of_forall_dist_le {α E : Type*} [MeasurableSpace α]
    [PseudoMetricSpace E] {f : α → E} (y : ℕ → E) (hy : ∀ a, ∀ ε > 0, ∃ j, dist (f a) (y j) ≤ ε)
    (hm : ∀ j (r : ℝ), MeasurableSet {a | dist (f a) (y j) ≤ r}) : StronglyMeasurable f := by
  classical
  have hp : ∀ (n : ℕ) (a : α), ∃ j, dist (f a) (y j) ≤ 1 / ((n : ℝ) + 1) :=
    fun n a => hy a _ Nat.one_div_pos_of_nat
  refine stronglyMeasurable_of_tendsto atTop (f := fun n a => y (Nat.find (hp n a)))
    (fun n => StronglyMeasurable.of_discrete.comp_measurable
      (measurable_find (hp n) fun j => hm j _)) ?_
  refine tendsto_pi_nhds.2 fun a => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [dist_comm]
  exact Nat.find_spec (hp n a)
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (K : Set (WeakDual 𝕜 X))
def signedPt (ω : K × Bool) : StrongDual 𝕜 X :=
  ((boolSign ω.2 : ℝ) : 𝕜) • WeakDual.toStrongDual (ω.1 : WeakDual 𝕜 X)
lemma re_signedPt_apply (ω : K × Bool) (x : X) :
    RCLike.re (signedPt K ω x) = boolSign ω.2 * RCLike.re ((ω.1 : WeakDual 𝕜 X) x) := by
  rw [signedPt, smul_apply, smul_eq_mul, RCLike.re_ofReal_mul]
  rfl
lemma re_apply_signedPt (Φ : StrongDual 𝕜 (StrongDual 𝕜 X)) (ω : K × Bool) :
    RCLike.re (Φ (signedPt K ω)) =
      boolSign ω.2 * RCLike.re (Φ (WeakDual.toStrongDual (ω.1 : WeakDual 𝕜 X))) := by
  rw [signedPt, map_smul, smul_eq_mul, RCLike.re_ofReal_mul]
def reEval (x : X) : C(K, ℝ) :=
  ⟨fun k => RCLike.re ((k : WeakDual 𝕜 X) x),
    RCLike.continuous_re.comp ((WeakBilin.eval_continuous (topDualPairing 𝕜 X) x).comp continuous_subtype_val)⟩
@[simp] lemma reEval_apply (x : X) (k : K) :
    reEval K x k = RCLike.re ((k : WeakDual 𝕜 X) x) := rfl
lemma reEval_add (x y : X) : reEval K (x + y) = reEval K x + reEval K y := by
  ext k
  simp [map_add]
lemma reEval_smul (r : ℝ) (x : X) : reEval K ((r : 𝕜) • x) = r • reEval K x := by
  ext k
  simp [map_smul]
variable {K}
lemma norm_signedPt_le (hK₁ : ∀ k ∈ K, ‖WeakDual.toStrongDual k‖ ≤ 1) (ω : K × Bool) :
    ‖signedPt K ω‖ ≤ 1 := by
  rw [signedPt, norm_smul, RCLike.norm_ofReal, abs_boolSign, one_mul]
  exact hK₁ _ ω.1.2
lemma norm_le_of_forall_abs_re_le
    (hnorm : ∀ x : X, ∀ ε > 0, ∃ k ∈ K, ‖x‖ - ε ≤ 2 * |RCLike.re (k x)|) {x : X} {c : ℝ}
    (h : ∀ k ∈ K, |RCLike.re (k x)| ≤ c) : ‖x‖ ≤ 2 * c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨k, hk, hkx⟩ := hnorm x ε hε
  linarith [h k hk]
section Measurable
variable [MeasurableSpace K] [BorelSpace K]
lemma stronglyMeasurable_signedPt
    (hsep : TopologicalSpace.IsSeparable (WeakDual.toStrongDual '' K)) :
    StronglyMeasurable (signedPt K) := by
  obtain ⟨c, hc, hsub⟩ := hsep
  obtain ⟨y, hy⟩ := (hc.insert 0).exists_eq_range (insert_nonempty 0 c)
  have hκ : StronglyMeasurable fun k : K => WeakDual.toStrongDual (k : WeakDual 𝕜 X) := by
    refine stronglyMeasurable_of_forall_dist_le y (fun k ε hε => ?_) (fun j r => ?_)
    · have hk : WeakDual.toStrongDual (k : WeakDual 𝕜 X) ∈ closure (range y) := by
        rw [← hy]
        exact closure_mono (subset_insert 0 c) (hsub ⟨k, k.2, rfl⟩)
      obtain ⟨j, hj⟩ := Metric.mem_closure_range_iff.1 hk ε hε
      exact ⟨j, hj.le⟩
    · exact ((WeakDual.isClosed_closedBall (y j) r).preimage continuous_subtype_val).measurableSet
  have hs : StronglyMeasurable fun ω : K × Bool => ((boolSign ω.2 : ℝ) : 𝕜) :=
    (StronglyMeasurable.of_discrete (f := fun s : Bool => ((boolSign s : ℝ) : 𝕜))).comp_measurable
      measurable_snd
  exact hs.smul (hκ.comp_measurable measurable_fst)
def intPt (ν : Measure (K × Bool)) : StrongDual 𝕜 X := ∫ ω, signedPt K ω ∂ν
section Integral
variable (hK₁ : ∀ k ∈ K, ‖WeakDual.toStrongDual k‖ ≤ 1)
  (hsep : TopologicalSpace.IsSeparable (WeakDual.toStrongDual '' K))
  (ν : Measure (K × Bool)) [IsFiniteMeasure ν]
include hK₁ hsep
lemma integrable_signedPt : Integrable (signedPt K) ν :=
  Integrable.of_bound (stronglyMeasurable_signedPt hsep).aestronglyMeasurable 1
    (Eventually.of_forall (norm_signedPt_le hK₁))
lemma re_intPt_apply (x : X) :
    RCLike.re (intPt ν x) = ∫ ω, boolSign ω.2 * RCLike.re ((ω.1 : WeakDual 𝕜 X) x) ∂ν := by
  have hint := integrable_signedPt hK₁ hsep ν
  rw [intPt, ContinuousLinearMap.integral_apply hint, ← integral_re]
  · simp only [re_signedPt_apply]
  · exact (ContinuousLinearMap.apply 𝕜 𝕜 x).integrable_comp hint
lemma re_apply_intPt (Φ : StrongDual 𝕜 (StrongDual 𝕜 X)) :
    RCLike.re (Φ (intPt ν)) =
      ∫ ω, boolSign ω.2 * RCLike.re (Φ (WeakDual.toStrongDual (ω.1 : WeakDual 𝕜 X))) ∂ν := by
  have hint := integrable_signedPt hK₁ hsep ν
  rw [intPt, ← Φ.integral_comp_comm hint, ← integral_re (Φ.integrable_comp hint)]
  simp only [re_apply_signedPt]
end Integral
section Compact
variable [CompactSpace K] (hK₁ : ∀ k ∈ K, ‖WeakDual.toStrongDual k‖ ≤ 1)
  (hsep : TopologicalSpace.IsSeparable (WeakDual.toStrongDual '' K))
  (hnorm : ∀ x : X, ∀ ε > 0, ∃ k ∈ K, ‖x‖ - ε ≤ 2 * |RCLike.re (k x)|)
include hK₁ hsep hnorm
theorem exists_intPt_eq (f : StrongDual 𝕜 X) :
    ∃ ν : Measure (K × Bool), IsFiniteMeasure ν ∧ intPt ν = f := by
  let _ : Module ℝ X := Module.compHom X (algebraMap ℝ 𝕜)
  let A : X →ₗ[ℝ] C(K × Bool, ℝ) := signedLift ∘ₗ
    { toFun := reEval K
      map_add' := reEval_add K
      map_smul' := fun r x => reEval_smul K r x }
  let ℓ : X →ₗ[ℝ] ℝ :=
    { toFun := fun x => RCLike.re (f x)
      map_add' := fun x y => by simp only [map_add]
      map_smul' := fun r x => by
        change RCLike.re (f ((r : 𝕜) • x)) = r * RCLike.re (f x)
        rw [map_smul, smul_eq_mul, RCLike.re_ofReal_mul] }
  have hA : ∀ x ω, A x ω = boolSign ω.2 * RCLike.re ((ω.1 : WeakDual 𝕜 X) x) := fun x ω => rfl
  have hpos : ∀ x c, (∀ ω, 0 ≤ A x ω + c) → 0 ≤ ℓ x + c * (2 * ‖f‖) := by
    intro x c hxc
    have hle : ∀ k ∈ K, |RCLike.re (k x)| ≤ c := by
      intro k hk
      have h1 := hxc (⟨k, hk⟩, true)
      have h2 := hxc (⟨k, hk⟩, false)
      rw [hA] at h1 h2
      simp only [boolSign_true, boolSign_false, one_mul, neg_one_mul] at h1 h2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hx := norm_le_of_forall_abs_re_le hnorm hle
    have h3 : -RCLike.re (f x) ≤ ‖f‖ * (2 * c) :=
      calc -RCLike.re (f x) ≤ ‖f x‖ := (neg_le_abs _).trans (RCLike.abs_re_le_norm _)
        _ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
        _ ≤ ‖f‖ * (2 * c) := by gcongr
    change 0 ≤ RCLike.re (f x) + c * (2 * ‖f‖)
    linarith
  obtain ⟨ν, hν, -, hνA⟩ := exists_measure_of_nonneg A ℓ (2 * ‖f‖) hpos
  refine ⟨ν, hν, eq_of_forall_re_eq fun x => ?_⟩
  rw [re_intPt_apply hK₁ hsep ν x]
  exact hνA x
theorem eq_zero_of_forall_re_apply_eq_zero {Ψ : StrongDual 𝕜 (StrongDual 𝕜 X)}
    (h : ∀ k ∈ K, RCLike.re (Ψ (WeakDual.toStrongDual k)) = 0) : Ψ = 0 := by
  refine eq_of_forall_re_eq fun f => ?_
  obtain ⟨ν, hν, rfl⟩ := exists_intPt_eq hK₁ hsep hnorm f
  have h0 : ∀ ω : K × Bool,
      boolSign ω.2 * RCLike.re (Ψ (WeakDual.toStrongDual (ω.1 : WeakDual 𝕜 X))) = 0 :=
    fun ω => by rw [h _ ω.1.2, mul_zero]
  rw [re_apply_intPt hK₁ hsep ν Ψ]
  simp only [h0, integral_zero, zero_apply, map_zero]
theorem exists_re_apply_eq [CompleteSpace X] (Φ : StrongDual 𝕜 (StrongDual 𝕜 X))
    (hΦ : Continuous fun k : K => RCLike.re (Φ (WeakDual.toStrongDual (k : WeakDual 𝕜 X)))) :
    ∃ x : X, ∀ k ∈ K, RCLike.re (k x) = RCLike.re (Φ (WeakDual.toStrongDual k)) := by
  let _ : Module ℝ X := Module.compHom X (algebraMap ℝ 𝕜)
  let T : X →ₗ[ℝ] C(K, ℝ) :=
    { toFun := reEval K
      map_add' := reEval_add K
      map_smul' := fun r x => reEval_smul K r x }
  have hT₁ : ∀ x, ‖T x‖ ≤ 1 * ‖x‖ := fun x => by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg x)).2 fun k => ?_
    calc ‖T x k‖ = |RCLike.re ((k : WeakDual 𝕜 X) x)| := Real.norm_eq_abs _
      _ ≤ ‖(k : WeakDual 𝕜 X) x‖ := RCLike.abs_re_le_norm _
      _ ≤ ‖WeakDual.toStrongDual (k : WeakDual 𝕜 X)‖ * ‖x‖ :=
          (WeakDual.toStrongDual (k : WeakDual 𝕜 X)).le_opNorm x
      _ ≤ 1 * ‖x‖ := by gcongr; exact hK₁ _ k.2
      _ = ‖x‖ := one_mul _
  have hT₂ : ∀ x, ‖x‖ ≤ ((2 : NNReal) : ℝ) * ‖T x‖ := fun x => by
    rw [NNReal.coe_ofNat]
    refine norm_le_of_forall_abs_re_le hnorm fun k hk => ?_
    have := (T x).norm_coe_le_norm ⟨k, hk⟩
    rwa [Real.norm_eq_abs] at this
  have hclosed : IsClosed (LinearMap.range T : Set C(K, ℝ)) := by
    rw [LinearMap.coe_range]
    exact (AddMonoidHomClass.antilipschitz_of_bound T hT₂).isClosed_range
      (AddMonoidHomClass.uniformContinuous_of_bound T 1 hT₁)
  let g : C(K, ℝ) := ⟨_, hΦ⟩
  by_cases hg : g ∈ LinearMap.range T
  · obtain ⟨x, hx⟩ := LinearMap.mem_range.1 hg
    exact ⟨x, fun k hk => DFunLike.congr_fun hx ⟨k, hk⟩⟩
  · exfalso
    obtain ⟨Λ, hΛT, hΛg⟩ := exists_dual_forall_mem_eq_zero hclosed hg
    obtain ⟨ν, hν, -, hΛ⟩ := exists_measure_signed Λ
    have h0 : intPt ν = 0 := eq_of_forall_re_eq fun x => by
      rw [re_intPt_apply hK₁ hsep ν x, zero_apply, map_zero]
      have := hΛT (T x) (LinearMap.mem_range_self T x)
      rw [hΛ] at this
      exact this
    apply hΛg
    rw [hΛ]
    have := re_apply_intPt hK₁ hsep ν Φ
    rw [h0, map_zero, map_zero] at this
    exact this.symm
end Compact
end Measurable
theorem isReflexive_of_isCompact [CompleteSpace X] (hK : IsCompact K)
    (hK₁ : ∀ k ∈ K, ‖WeakDual.toStrongDual k‖ ≤ 1)
    (hsep : TopologicalSpace.IsSeparable (WeakDual.toStrongDual '' K))
    (hcont : ∀ Φ : StrongDual 𝕜 (StrongDual 𝕜 X),
      ContinuousOn (fun k : WeakDual 𝕜 X => Φ (WeakDual.toStrongDual k)) K)
    (hnorm : ∀ x : X, ∀ ε > 0, ∃ k ∈ K, ‖x‖ - ε ≤ 2 * |RCLike.re (k x)|) :
    IsReflexive 𝕜 X := by
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  intro Φ
  obtain ⟨x, hx⟩ := exists_re_apply_eq hK₁ hsep hnorm Φ
    (RCLike.continuous_re.comp (hcont Φ).domRestrict)
  refine ⟨x, (sub_eq_zero.1 (eq_zero_of_forall_re_apply_eq_zero hK₁ hsep hnorm
    fun k hk => ?_)).symm⟩
  rw [sub_apply, map_sub, NormedSpace.dual_def, ← hx k hk]
  exact sub_self _
end NormAttainmentPart3
end
section
noncomputable section
namespace NormAttainmentPart3
variable {𝕜 : Type*} [RCLike 𝕜]
theorem isReflexive_of_norming_of_weakSeqCompact {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (V : Set (StrongDual 𝕜 X)) (hVc : V.Countable) (hV₁ : ∀ v ∈ V, ‖v‖ ≤ 1)
    (hnorm : ∀ x : X, ∀ ε > 0, ∃ v ∈ V, ‖x‖ - ε ≤ ‖v x‖)
    (hseq : ∀ u : ℕ → StrongDual 𝕜 X, (∀ n, u n ∈ V) →
      ∃ (φ : ℕ → ℕ) (f : StrongDual 𝕜 X), StrictMono φ ∧ WeakTendsto 𝕜 (u ∘ φ) f) :
    IsReflexive 𝕜 X := by
  set V' := V ∪ ((RCLike.I : 𝕜) • ·) '' V
  have hV'₁ : ∀ v ∈ V', ‖v‖ ≤ 1 := by
    rintro _ (hv | ⟨v, hv, rfl⟩)
    · exact hV₁ _ hv
    · calc ‖(RCLike.I : 𝕜) • v‖ = ‖(RCLike.I : 𝕜)‖ * ‖v‖ := norm_smul _ _
        _ ≤ 1 * 1 := by gcongr; exacts [norm_I_le_one, hV₁ v hv]
        _ = 1 := one_mul 1
  have hV'seq := weakSeqCompact_union_smul hseq (RCLike.I : 𝕜)
  refine isReflexive_of_isCompact (K := closure (WeakDual.toStrongDual ⁻¹' V'))
    (isCompact_closure_preimage hV'₁) (fun k hk => norm_le_one_of_mem_closure hV'₁ hk)
    (isSeparable_image_closure hV'₁ hV'seq (hVc.union (hVc.image _)))
    (continuousOn_closure hV'₁ hV'seq) fun x ε hε => ?_
  obtain ⟨v, hv, hvx⟩ := exists_two_mul_abs_re_le hnorm x hε
  exact ⟨StrongDual.toWeakDual v, subset_closure hv, hvx⟩
end NormAttainmentPart3
end

theorem omaChildProof3 : OMA.R_mo_232291_R1_H1_R1.H4 := by
  intro X _ _ _ _ V hVc hV₁ hnorm hseq
  exact NormAttainmentPart3.isReflexive_of_norming_of_weakSeqCompact (𝕜 := ℝ) V hVc hV₁ hnorm hseq

end

theorem OMA.solution : OMA.R_mo_232291_R1.H1 :=
  OMA.R_mo_232291_R1_H1_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2 _root_.omaChildProof3
