import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2
import Mathlib

/-!
# Descent by pairs of involutions

Two distinct involutions a and b generate a dihedral group. In its zeta
relation the fixed fields of a, b and ab occur on one side. The original
field and two copies of the common fixed field occur on the other.
This also covers commuting involutions, when the group has order four.

The arithmetic input concerns only absolutely convergent series. We extend
the product identity across the punctured plane without dividing by a
possibly vanishing factor. A zero then passes to at least one of three
strictly smaller fields. Descent continues even after normality is lost.

The remaining strip problem concerns only proper subfields with at most
one nonidentity involution. The initial pair is requested separately:
the expected choices are distinct complex conjugations.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H2_R1

open NumberField IntermediateField Subgroup
open scoped Topology

/-- Existence of two distinct involutions in the initial field. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    ¬ (IsTotallyReal K ∨ IsCMField K) →
    ∃ a b : K ≃ₐ[ℚ] K, a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b ∧ a * a = 1 ∧ b * b = 1

/-- Dihedral product relation in the half-plane of absolute convergence. -/
def H2 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (a b : E ≃ₐ[ℚ] E),
    a ≠ 1 → b ≠ 1 → a ≠ b → a * a = 1 → b * b = 1 →
    ∀ z : ℂ, 1 < z.re →
      dedekindZeta E z * dedekindZeta (fixedField (zpowers a ⊔ zpowers b)) z ^ 2 =
        dedekindZeta (fixedField (zpowers a)) z * dedekindZeta (fixedField (zpowers b)) z *
          dedekindZeta (fixedField (zpowers (a * b))) z

/-- Existence of continuations for the proper subfields used in descent. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    ¬ (IsTotallyReal K ∨ IsCMField K) →
    ∀ (E : Type) [Field E] [NumberField E], (E →ₐ[ℚ] K) →
      Module.finrank ℚ E < Module.finrank ℚ K → ∃ W, ERH.IsDedekindZeta E W

/-- The strip assertion only at terminal proper subfields. -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    ¬ (IsTotallyReal K ∨ IsCMField K) →
    ∀ (E : Type) [Field E] [NumberField E], (E →ₐ[ℚ] K) →
      Module.finrank ℚ E < Module.finrank ℚ K →
      (∀ a b : E ≃ₐ[ℚ] E, a ≠ 1 → b ≠ 1 → a * a = 1 → b * b = 1 → a = b) →
      ∀ W : ℂ → ℂ, ERH.IsDedekindZeta E W →
        ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 31 / 32 → W s ≠ 0

lemma degree_drop {E : Type} [Field E] [NumberField E]
    (G : Subgroup (E ≃ₐ[ℚ] E)) {a : E ≃ₐ[ℚ] E} (ha : a ≠ 1) (hg : a ∈ G) :
    Module.finrank ℚ (fixedField G) < Module.finrank ℚ E := by
  have : Nontrivial G := ⟨⟨⟨a, hg⟩, 1, fun h => ha (congrArg Subtype.val h)⟩⟩
  have h := Module.finrank_mul_finrank ℚ (fixedField G) E
  rw [finrank_fixedField_eq_card] at h
  have hp : 0 < Module.finrank ℚ (fixedField G) := Module.finrank_pos
  rw [← h]
  simpa using Nat.mul_lt_mul_of_pos_left (Finite.one_lt_card (α := G)) hp

lemma extend_product {F D A B C : ℂ → ℂ}
    (hf : DifferentiableOn ℂ F {1}ᶜ) (hd : DifferentiableOn ℂ D {1}ᶜ)
    (ha : DifferentiableOn ℂ A {1}ᶜ) (hb : DifferentiableOn ℂ B {1}ᶜ)
    (hc : DifferentiableOn ℂ C {1}ᶜ)
    (he : ∀ z : ℂ, 1 < z.re → F z * D z ^ 2 = A z * B z * C z)
    (s : ℂ) (hs : s ≠ 1) : F s * D s ^ 2 = A s * B s * C s := by
  have hl : AnalyticOnNhd ℂ (fun z => F z * D z ^ 2) {1}ᶜ :=
    (hf.mul (hd.pow 2)).analyticOnNhd isOpen_compl_singleton
  have hr : AnalyticOnNhd ℂ (fun z => A z * B z * C z) {1}ᶜ :=
    ((ha.mul hb).mul hc).analyticOnNhd isOpen_compl_singleton
  have hconn := isConnected_compl_singleton_of_one_lt_rank
    (show 1 < Module.rank ℝ ℂ by rw [Complex.rank_real_complex]; norm_num) (1 : ℂ)
  have heq : (fun z => F z * D z ^ 2) =ᶠ[𝓝 (2 : ℂ)] (fun z => A z * B z * C z) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by change 1 < (2 : ℂ).re; norm_num)] with z hz
    exact he z hz
  exact hl.eqOn_of_preconnected_of_eventuallyEq hr hconn.isPreconnected
    (show (2 : ℂ) ∈ ({1} : Set ℂ)ᶜ by simp) heq hs

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2.H2 := by
  classical
  intro start product cont terminal K _ _ _ hk Z hZ s lo hi
  have hs : s ≠ 1 := by
    intro e
    rw [e, Complex.one_re] at hi
    norm_num at hi
  have descend : ∀ n : ℕ, ∀ (E : Type) [Field E] [NumberField E],
      (E →ₐ[ℚ] K) → Module.finrank ℚ E ≤ n →
      Module.finrank ℚ E ≤ Module.finrank ℚ K →
      (Module.finrank ℚ E < Module.finrank ℚ K ∨
        ∃ a b : E ≃ₐ[ℚ] E, a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b ∧ a * a = 1 ∧ b * b = 1) →
      ∀ W, ERH.IsDedekindZeta E W → W s ≠ 0 := by
    intro n
    induction n with
    | zero =>
      intro E _ _ _ hn
      exact absurd hn (not_le.mpr Module.finrank_pos)
    | succ n ih =>
      intro E _ _ emb hn le entry W hw
      by_cases pair : ∃ a b : E ≃ₐ[ℚ] E, a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b ∧ a * a = 1 ∧ b * b = 1
      · obtain ⟨a, b, ha, hb, hab, aa, bb⟩ := pair
        have hp : a * b ≠ 1 := by
          intro e
          exact hab (mul_right_cancel (e.trans bb.symm))
        have smaller (G : Subgroup (E ≃ₐ[ℚ] E)) {g : E ≃ₐ[ℚ] E}
            (hg : g ≠ 1) (mem : g ∈ G) :
            ∃ V, ERH.IsDedekindZeta (fixedField G) V ∧ V s ≠ 0 := by
          have drop := degree_drop G hg mem
          have sub := drop.trans_le le
          let i := emb.comp (fixedField G).val
          obtain ⟨V, hv⟩ := cont K hk (fixedField G) i sub
          exact ⟨V, hv, ih (fixedField G) i (Nat.le_of_lt_succ (drop.trans_le hn))
            sub.le (.inl sub) V hv⟩
        obtain ⟨A, hA, na⟩ := smaller (zpowers a) ha (mem_zpowers a)
        obtain ⟨B, hB, nb⟩ := smaller (zpowers b) hb (mem_zpowers b)
        obtain ⟨C, hC, nc⟩ := smaller (zpowers (a * b)) hp (mem_zpowers (a * b))
        obtain ⟨D, hD, _⟩ := smaller (zpowers a ⊔ zpowers b) ha
          ((show zpowers a ≤ zpowers a ⊔ zpowers b from le_sup_left) (mem_zpowers a))
        have eq := extend_product hw.1 hD.1 hA.1 hB.1 hC.1 (by
          intro z hz
          rw [hw.2 z hz, hD.2 z hz, hA.2 z hz, hB.2 z hz, hC.2 z hz]
          exact product E a b ha hb hab aa bb z hz) s hs
        intro zero
        rw [zero, zero_mul] at eq
        exact mul_ne_zero (mul_ne_zero na nb) nc eq.symm
      · apply terminal K hk E emb (entry.resolve_right pair) _ W hw s lo hi
        intro a b ha hb aa bb
        by_contra h
        exact pair ⟨a, b, ha, hb, h, aa, bb⟩
  exact descend _ K (AlgHom.id ℚ K) le_rfl le_rfl (.inr (start K hk)) Z hZ

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H2_R1
