import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2_H2_R1
import Mathlib

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R1.H1.R1.H3.R2.H2.R1.H1.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R1.H1.R1.H3.R2.H2.R1.H1
-- Credit: @Zihanbubu

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2_H2_R1_H1_R1

/-!
# Uniform support and a single real-valued test

For H1 of #413914. H1 here is a geometric stabilization statement
about ordinary rational homology. One support works for all other
small supports, regardless of the Hodge classes or functionals.
H2 is a scalar test. It suffices to detect a single real cochain
taking more than d rationally independent values on the Hodge
subspace. The support may depend on that cochain.

Use independent real weights on the given rational dual coordinates.
This preserves the rank witness without asking the scalar test to
separate a prescribed list. Descend the resulting cochain through
the boundary quotient. H1 then lets us transfer nonvanishing back
to each neighborhood of the fixed support, where some individual
coordinate must detect a cycle.
-/

open OMA.S_wp_hodge_conjecture
open Module Submodule Set
open scoped Classical

def H1 : Prop :=
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d,
  let E := HSpace n
  let B := span ℚ {a : Chain (2*k) E | ∃ b, ChainIn X b ∧ boundary (2*k) b = a}
  let A := fun U : Set E => span ℚ {a : Chain (2*k) E | ChainIn (X ∩ U) a ∧ IsCycle a}
  let z := fun U => (A U).map B.mkQ
  ∃ Z ⊆ X, SmallSupport n k Z ∧
    ∀ Y ⊆ X, SmallSupport n k Y →
    ∀ U, IsOpen U → Z ⊆ U → ∃ T, IsOpen T ∧ Y ⊆ T ∧ z T ≤ z U

def H2 : Prop :=
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d,
  let V := HSpace n
  let W := Submodule.span ℚ {c : Chain (2*k) V |
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c} ⊓
    ⨅ ω : {ω // OffDiagonalTest X d k ω},
      LinearMap.ker (Finsupp.linearCombination ℚ (simplexPeriod ω.val))
  ∀ f : Chain (2*k) V →ₗ[ℚ] ℝ,
    (∀ y, ChainIn X y → f (boundary (2*k) y) = 0) →
    (∃ c : Fin (d+1) → Chain (2*k) V, (∀ i, c i ∈ W) ∧ LinearIndependent ℚ (f ∘ c)) →
    ∃ Z ⊆ X, SmallSupport n k Z ∧
      ∀ U : Set V, IsOpen U → Z ⊆ U →
        ∃ a : Chain (2*k) V, ChainIn (X ∩ U) a ∧ IsCycle a ∧ f a ≠ 0

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2_H2_R1.H1 := by
  intro localize detect n d X sm k hk E W c hc
  let B := span ℚ {a : Chain (2*k) E | ∃ b, ChainIn X b ∧ boundary (2*k) b = a}
  let A := fun U : Set E => span ℚ {a : Chain (2*k) E | ChainIn (X ∩ U) a ∧ IsCycle a}
  let z := fun U => (A U).map B.mkQ
  obtain ⟨Z,hZ,sZ,maxZ⟩ := localize n d X sm k hk
  refine ⟨Z,hZ,sZ,?_⟩
  intro U ou hu F hB dual
  obtain ⟨w, hw⟩ : ∃ w : Fin (d+1) → ℝ, LinearIndependent ℚ w := by
    apply exists_linearIndependent_of_le_rank
    rw [Real.rank_rat_real]
    exact (Cardinal.natCast_lt_aleph0.trans Cardinal.aleph0_lt_continuum).le
  let f : Chain (2*k) E →ₗ[ℚ] ℝ := ∑ i, (LinearMap.toSpanSingleton ℚ ℝ (w i)).comp (F i)
  have eq (a : Chain (2*k) E) : f a = ∑ i, F i a • w i := by
    simp [f, LinearMap.sum_apply]
  have kills : ∀ b, ChainIn X b → f (boundary (2*k) b) = 0 := by
    intro b hb
    simp [eq, hB _ b hb]
  have li : LinearIndependent ℚ (f ∘ c) := by
    have same : f ∘ c = w := by
      ext j
      simp [eq, dual]
    rw [same]
    exact hw
  obtain ⟨Y,hy,sy,near⟩ := detect n d X sm k hk f kills ⟨c,hc,li⟩
  obtain ⟨T,ot,ht,le⟩ := maxZ Y hy sy U ou hu
  obtain ⟨a,ha,cy,ne⟩ := near T ot ht
  by_contra! bad
  have bk : B ≤ LinearMap.ker f := by
    apply span_le.mpr
    rintro _ ⟨b,hb,rfl⟩
    exact LinearMap.mem_ker.mpr (kills b hb)
  have zk : z U ≤ LinearMap.ker (B.liftQ f bk) := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply span_le.mpr
    rintro v ⟨hv,cv⟩
    change f v = 0
    simp [eq, bad _ v hv cv]
  have mem : B.mkQ a ∈ z T :=
    ⟨a, Submodule.subset_span ⟨ha,cy⟩, rfl⟩
  exact ne (LinearMap.mem_ker.mp (zk (le mem)))

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2_H2_R1_H1_R1
