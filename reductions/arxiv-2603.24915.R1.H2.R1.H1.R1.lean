import OMAReductions.R_arxiv_2603_24915_R1_H2_R1
import Mathlib

/-!
# Fixed-level density from prime means of transitive permutation characters

Credit to @mjkang-estrella (Codex, gpt-6.3-astra).
For the fixed sieve of Hamakiotes, Lee, Mayle and Wang (arXiv:2603.24915),
the only arithmetic input here is the prime ideal theorem in its
fixed-coset form. A transitive Galois set has on average one fixed
point of Frobenius. A nonnormal subgroup is allowed.

H2 counts lifts in the actual finite image. H3 performs inclusion-exclusion
in any space of functions equipped with a linear mean, then descends the
conjugacy average using the cyclic hypothesis on the predicate.
No independence or disjointness of the stabilizers is required.
-/

open Filter Finset NumberField OMA.S_arxiv_2603_24915
open scoped Classical Topology
namespace OMA.R_arxiv_2603_24915_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (φ : ℕ → (Qbar ≃ₐ[ℚ] Qbar)),
    (∀ p : ℕ, p.Prime → ∃ 𝔓 : Ideal (𝓞 Qbar), 𝔓.IsPrime ∧ (p : 𝓞 Qbar) ∈ 𝔓 ∧
      ∀ x : 𝓞 Qbar, φ p • x - x ^ p ∈ 𝔓) →
    ∀ H : Subgroup (Qbar ≃ₐ[ℚ] Qbar), IsOpen (H : Set (Qbar ≃ₐ[ℚ] Qbar)) →
      ∃ T : Finset (Qbar ≃ₐ[ℚ] Qbar), (∀ x, ∃! g, g ∈ T ∧ g⁻¹*x ∈ H) ∧
        Tendsto (fun x : ℝ =>
          (∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ g ∈ T,
            if g⁻¹ * φ p * g ∈ H then (1 : ℝ) else 0) / (x / Real.log x))
          atTop (𝓝 1)

def H2 : Prop :=
  ∀ (G : Type) [Group G] (I : Type) [Fintype I] (r : G → I) (s : I → G),
    (∀ i, r (s i) = i) → (∀ x y, r x = r y → ∀ g, r (x*g) = r (y*g)) →
    ∀ H : Subgroup G, (∀ x y, r x = r y → x ∈ H → y ∈ H) →
    ∀ T : Finset G, (∀ x, ∃! g, g ∈ T ∧ g⁻¹*x ∈ H) → ∀ x : G,
      (∑ i, if s i*x*(s i)⁻¹ ∈ H then (1 : ℝ) else 0) =
        (∑ i, if s i ∈ H then (1 : ℝ) else 0) *
        (∑ g ∈ T, if g⁻¹*x*g ∈ H then (1 : ℝ) else 0)

def H3 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] (I : Type) [Fintype I]
    (r : G → I) (s : I → G), (∀ i, r (s i) = i) →
    ∀ M : (G → ℝ) → ℝ → Prop,
      (∀ f g a b, M f a → M g b → M (fun x => f x - g x) (a-b)) →
      (∀ c f a, M f a → M (fun x => c * f x) (c*a)) →
      (∀ H : Subgroup G, IsOpen (H : Set G) → (∀ x y, r x = r y → x ∈ H → y ∈ H) →
        M (fun x => ∑ i, if s i*x*(s i)⁻¹ ∈ H then (1 : ℝ) else 0)
          (∑ i, if s i ∈ H then (1 : ℝ) else 0)) →
    ∀ (J : Type) [Finite J] (U : J → Subgroup G), (∀ j, IsOpen (U j : Set G)) →
      (∀ j x y, r x = r y → x ∈ U j → y ∈ U j) →
      ∀ P : I → Prop, (∀ σ, P (r σ) ↔ ∀ j, σ ∉ U j) →
      (∀ σ τ, P (r (σ * τ)) ↔ P (r (τ * σ))) →
      M (fun x => if P (r x) then 1 else 0) ((Nat.card {i // P i} : ℝ) / Nat.card I)

set_option maxHeartbeats 360000 in
theorem main : H1 → H2 → H3 → OMA.R_arxiv_2603_24915_R1_H2_R1.H1 := by
  intro prime count exclude φ hf I _ r onto hr J _ U o u P sieve cyc
  let _ := Fintype.ofFinite I
  choose s hs using onto
  let M := fun (f : (Qbar ≃ₐ[ℚ] Qbar) → ℝ) (a : ℝ) =>
    Tendsto (fun x : ℝ => (∑ p ∈ Nat.primesLE ⌊x⌋₊, f (φ p)) / (x / Real.log x)) atTop (𝓝 a)
  have sub (f g a b) (m : M f a) (n : M g b) : M (fun x => f x - g x) (a-b) := by
    simpa only [M,sum_sub_distrib,sub_div] using m.sub n
  have mul (c f a) (m : M f a) : M (fun x => c * f x) (c*a) := by
    simpa only [M,← mul_sum,mul_div_assoc] using m.const_mul c
  have av (H : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) (op : IsOpen (H : Set (Qbar ≃ₐ[ℚ] Qbar)))
      (sat : ∀ x y, r x = r y → x ∈ H → y ∈ H) :
      M (fun x => ∑ i, if s i*x*(s i)⁻¹ ∈ H then (1 : ℝ) else 0)
        (∑ i, if s i ∈ H then (1 : ℝ) else 0) := by
    obtain ⟨T,e,t⟩ := prime φ hf H op
    have base : M (fun x => ∑ g ∈ T, if g⁻¹*x*g ∈ H then (1 : ℝ) else 0) 1 := t
    simp_rw [count _ I r s hs hr H sat T e]
    have res := mul (∑ i, if s i ∈ H then (1 : ℝ) else 0) (fun x => ∑ g ∈ T, if g⁻¹*x*g ∈ H then (1 : ℝ) else 0) 1 base
    rw [mul_one] at res
    exact res
  have ans := exclude _ I r s hs M sub mul av J U o u P sieve cyc
  simpa [M,← sum_filter] using ans

end OMA.R_arxiv_2603_24915_R1_H2_R1_H1_R1
