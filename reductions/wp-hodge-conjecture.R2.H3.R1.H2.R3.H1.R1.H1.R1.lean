import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R3_H1_R1
import Mathlib
-- Credit: @drdedge. Parent: @William7743. Statement: @Hennyrick.
/-!
# A dual obstruction for weighted incidence concentration

H1 tests a single simplex against a real cochain agreeing with the
scaled detector on all sufficiently small rational cycles. The witnessing
unit vector is allowed to depend on the simplex. The concentration
criterion instead requires a whole rational cycle and simultaneous
unit choices. H2 is dominated extension over the rationals, so no
passage from real cycles back to rational ones is required.
The geometric difficulty remains in H1.
-/
namespace OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R3_H1_R1_H1_R1
open OMA.S_wp_hodge_conjecture Set
open scoped Classical
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k j : ℕ, 3 ≤ k → k + 2 ≤ j → j + 1 ≤ d → j + 1 ≤ 2 * k → j + 1 ≤ n →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (j + 1) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∀ φ : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
    (∀ b, ChainIn X b → φ (boundary (2*k) b) = 0) → φ c ≠ 0 →
  ∃ (m q : ℕ) (D : (Fin (m+1) → ℂ) →ₗ[ℂ] (Fin (n+1) → Fin (q+1) → ℂ))
    (L : Fin (j+1) × Fin (n+1) → ℂ),
    Function.Injective (fun u => fun r : Fin (j+1) => ∑ i, L (r,i) • D u i) ∧
    ∀ η : ℝ, 0 < η →
    ∀ ψ : Chain (2*k) (HSpace n) →ₗ[ℚ] ℝ,
    (∀ a, ChainIn X a → IsCycle a → (∀ s ∈ a.support, Metric.diam (range s) < η) →
      ψ a = η * φ a) →
    ∃ s : Simplex (2*k) (HSpace n), (∀ t, s t ∈ X) ∧ Metric.diam (range s) < η ∧
      ∃ v : Fin (m+1) → ℂ, ‖v‖ = 1 ∧ Metric.diam (range s)^(2*k) *
        ‖fun i => D v i - ∑ t, s (_root_.stdSimplex.vertex 0) (i,t) • D v t‖^2 <
          |ψ (Finsupp.single s 1)|

def H2 : Prop :=
  ∀ (I : Type) (V : Submodule ℚ (I →₀ ℚ)) (f : (I →₀ ℚ) →ₗ[ℚ] ℝ) (w : I → ℝ),
    (∀ i, 0 ≤ w i) →
    (∀ a ∈ V, |f a| ≤ ∑ i ∈ a.support, |(a i : ℝ)| * w i) →
    ∃ g : (I →₀ ℚ) →ₗ[ℚ] ℝ, (∀ a ∈ V, g a = f a) ∧
      ∀ i, |g (Finsupp.single i 1)| ≤ w i

lemma cycles {n : ℕ} (m : ℕ) : ∃ V : Submodule ℚ (Chain m (HSpace n)), ∀ a, a ∈ V ↔ IsCycle a := by
  cases m with
  | zero => exact ⟨⊤,fun a => by simp [IsCycle]⟩
  | succ l => exact ⟨LinearMap.ker (boundary l),fun a => Iff.rfl⟩

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R3_H1_R1.H1 := by
  intro h1 h2 n d X hX k j hk hj hd hkj hn c hc hs hy ho hY φ hφ hnz
  obtain ⟨m,q,D,L,inj,ob⟩ := h1 n d X hX k j hk hj hd hkj hn c hc hs hy ho hY φ hφ hnz
  refine ⟨m,q,D,L,inj,?_⟩
  intro η hη
  let I := Simplex (2*k) (HSpace n)
  let T := Fin (m+1) → ℂ
  let p (s : I) (v : T) : ℝ :=
    Metric.diam (range s)^(2*k) *
      ‖fun i => D v i - ∑ t, s (_root_.stdSimplex.vertex 0) (i,t) • D v t‖^2
  have mini (s : I) : ∃ v : T, ‖v‖ = 1 ∧ ∀ x : T, ‖x‖ = 1 → p s v ≤ p s x := by
    have cont : Continuous (p s) := by
      have hD := D.continuous_of_finiteDimensional
      unfold p
      fun_prop
    obtain ⟨v,hv,hmin⟩ := (isCompact_sphere (0 : T) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) cont.continuousOn
    exact ⟨v, by simpa using hv, fun x hx => hmin (by simpa using hx)⟩
  choose u hu hlow using mini
  obtain ⟨W,hW⟩ := cycles (n := n) (2*k)
  let S := {s : I | (∀ t, s t ∈ X) ∧ Metric.diam (range s) < η}
  let V := W ⊓ Finsupp.supported ℚ ℚ S
  let f : (I →₀ ℚ) →ₗ[ℚ] ℝ :=
    { toFun := fun a => η * (φ a : ℝ)
      map_add' := by intros; simp [mul_add]
      map_smul' := by intros; simp [Rat.smul_def]; ring }
  by_contra h
  have bound : ∀ a ∈ V, |f a| ≤ ∑ s ∈ a.support, |(a s : ℝ)| * p s (u s) := by
    rintro a ⟨ca,da⟩
    have mem := (Finsupp.mem_supported ℚ a).mp da
    have ha : ChainIn X a := fun s hs => (mem (Finsupp.mem_support_iff.mpr hs)).1
    have bad := not_lt.mp fun lt => h ⟨a,u,ha,(hW a).mp ca,fun s hs => (mem hs).2,fun s _ => hu s,lt⟩
    simpa only [f, LinearMap.coe_mk, AddHom.coe_mk, abs_mul, abs_of_pos hη, p, mul_assoc] using bad
  obtain ⟨ψ,he,hw⟩ := h2 I V f (fun s => p s (u s))
    (fun s => mul_nonneg (pow_nonneg Metric.diam_nonneg _) (sq_nonneg _)) bound
  obtain ⟨s,_,_,v,hv,hlt⟩ := ob η hη ψ (fun a ha ca da =>
    he a ⟨(hW a).mpr ca,(Finsupp.mem_supported ℚ a).mpr fun s hs =>
      ⟨ha s (Finsupp.mem_support_iff.mp hs), da s hs⟩⟩)
  exact (not_lt_of_ge (hw s)) (lt_of_le_of_lt (hlow s v hv) hlt)

end OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R3_H1_R1_H1_R1
