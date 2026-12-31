import OMAReductions.R_wpc_generalized_ramanujan_R3
import Mathlib

/-!
# Only an upper bound in ranks at least two is needed

Credit to @mjkang-estrella (Codex, gpt-6.3-astra).
H2 is the central double coset calculation. It forces the product of
the parameter norms to be one. H3 is local and needs no automorphy.
For rank one the central character alone suffices.
-/
namespace OMA.R_wpc_generalized_ramanujan_R3_H1_R1
open NumberField IsDedekindDomain OMA.S_wpc_generalized_ramanujan
open scoped Classical

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 2 ≤ n →
    ∀ (ω : (Adeles K)ˣ → ℂ) (φ : GLA K n → ℂ), IsUnitaryCuspForm φ ω →
    ∀ (v : HeightOneSpectrum (𝓞 K)) (c : ℕ → ℂ), IsSphericalHeckeEigenformAt φ v c →
    ∀ a : Multiset ℂ, a.card = n →
      (∀ i ≤ n, c i = (Real.sqrt v.asIdeal.absNorm : ℂ) ^ (i * (n-i)) * a.esymm i) →
      ∀ z ∈ a, ‖z‖ ≤ 1

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ)
    (ω : (Adeles K)ˣ → ℂ) (φ : GLA K n → ℂ), IsUnitaryCuspForm φ ω →
    ∀ (v : HeightOneSpectrum (𝓞 K)) (c : ℕ → ℂ), IsSphericalHeckeEigenformAt φ v c → ‖c n‖ = 1

def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (φ : GLA K n → ℂ),
    (∃ g, φ g ≠ 0) → ∀ (v : HeightOneSpectrum (𝓞 K)) (c : ℕ → ℂ),
    IsSphericalHeckeEigenformAt φ v c →
      ∃ a : Multiset ℂ, a.card = n ∧
        ∀ i ≤ n, c i = (Real.sqrt v.asIdeal.absNorm : ℂ) ^ (i * (n-i)) * a.esymm i

theorem product_le (a : Multiset ℂ) (h : ∀ z ∈ a, ‖z‖ ≤ 1) : ‖a.prod‖ ≤ 1 := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons z a ih =>
    rw [Multiset.prod_cons,norm_mul]
    exact mul_le_one₀ (h _ (Multiset.mem_cons_self ..)) (norm_nonneg _)
      (ih fun y hy => h _ (Multiset.mem_cons_of_mem hy))

theorem main : H1 → H2 → H3 → OMA.R_wpc_generalized_ramanujan_R3.H1 := by
  intro upper determinant roots K _ _ n pos ω φ f v c e
  obtain ⟨a,ha,coeff⟩ := roots K n φ f.1 v c e
  have endterm : c n = a.prod := by
    rw [coeff n le_rfl,Nat.sub_self,mul_zero,pow_zero,one_mul,← ha]
    simp [Multiset.esymm,Multiset.powersetCard_self]
  have full : ‖a.prod‖ = 1 := by rw [← endterm,determinant K n ω φ f v c e]
  refine ⟨a,ha,?_,coeff⟩
  intro z hz
  by_cases large : 2 ≤ n
  · have small := upper K n large ω φ f v c e a ha coeff
    refine le_antisymm (small z hz) ?_
    obtain ⟨b,rfl⟩ := Multiset.exists_cons_of_mem hz
    have hb := product_le b fun y hy => small _ (Multiset.mem_cons_of_mem hy)
    rw [Multiset.prod_cons,norm_mul] at full
    exact full.ge.trans (mul_le_of_le_one_right (norm_nonneg z) hb)
  · obtain ⟨b,rfl⟩ := Multiset.exists_cons_of_mem hz
    rw [Multiset.card_cons] at ha
    have z0 : b = 0 := Multiset.card_eq_zero.mp (by omega)
    simpa [z0] using full
end OMA.R_wpc_generalized_ramanujan_R3_H1_R1
