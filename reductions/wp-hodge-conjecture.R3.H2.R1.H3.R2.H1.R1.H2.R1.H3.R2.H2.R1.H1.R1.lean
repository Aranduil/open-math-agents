import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1
import Mathlib

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H3.R2.H2.R1.H1.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H3.R2.H2.R1.H1
-- Credit: @Zihanbubu

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1

/-!
# One ambient cap, two adjacent ranks, and a movable representative

For H1 of #413854. Compare the complementary-degree strategy of
@drdedge in R3.H2.R2.H2.R2.H1.R1.H3.R1 and the ordered cap
localization in Zihanbubu's #408788. For the geometric motivation see
Voisin, Hodge structures and the topology of algebraic varieties, 2.3.3.

Work just across the middle in odd dimension. H1 asks for a numerical
comparison of supported homology. H2 only has to reflect boundaries on
the span of supported cycles, for one ambient closed cochain. We do
not require an inverse correspondence or even make well-definedness on
the quotient a premise. Instead split the quotient map on the source
and use the cap on the chosen representatives.

H3 is local to a single higher support, with no smoothness assumption
on that support. Its hyperplane may depend on the generator. The span
of *all* admissible sections permits this dependency. The rank argument
then detects any desired class with one section.
-/
open OMA.S_wp_hodge_conjecture Set Module Submodule
noncomputable section

def H1 : Prop :=
  ∀ n p T, SmoothProj n (2*p+1) T →
  let E := HSpace n
  let B := fun j => span ℚ {c : Chain (2*j) E |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let A := fun j => span ℚ {c : Chain (2*j) E |
    ∃ Z ⊆ T, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
  let V := fun j => (A j).map (B j).mkQ
  FiniteDimensional ℚ (V p) ∧ finrank ℚ (V p) ≤ finrank ℚ (V (p+1))

def H2 : Prop :=
  ∀ n p T, SmoothProj n (2*p+1) T →
  let E := HSpace n
  let B := fun j => span ℚ {c : Chain (2*j) E |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let A := fun j => span ℚ {c : Chain (2*j) E |
    ∃ Z ⊆ T, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
  let Z := fun α : Chain 2 E →ₗ[ℚ] ℚ =>
    ∀ s : Simplex 3 E, (∀ u, s u ∈ {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x}) →
      α (boundary 2 (Finsupp.single s 1)) = 0
  let cap := fun β : Chain 2 E →ₗ[ℚ] ℚ =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*p+2) E =>
      let f : C(BarySimplex 2, BarySimplex (2*p+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (2*p+3))),
          _root_.stdSimplex.continuous_map _⟩
      let g : C(BarySimplex (2*p), BarySimplex (2*p+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*p+1) => (⟨2+i.val, by omega⟩ : Fin (2*p+3))),
          _root_.stdSimplex.continuous_map _⟩
      β (Finsupp.single (s.comp f) 1) • Finsupp.single (s.comp g) (1 : ℚ))
  ∃ α, Z α ∧ ∀ x ∈ A (p+1), cap α x ∈ B p → x ∈ B (p+1)

def H3 : Prop :=
  ∀ (n p : ℕ) (Y : Set (HSpace n)), SmallSupport n (p+1) Y →
  let E := HSpace n
  let Z := fun α : Chain 2 E →ₗ[ℚ] ℚ =>
    ∀ s : Simplex 3 E, (∀ u, s u ∈ {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x}) →
      α (boundary 2 (Finsupp.single s 1)) = 0
  let cap := fun β : Chain 2 E →ₗ[ℚ] ℚ =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*p+2) E =>
      let f : C(BarySimplex 2, BarySimplex (2*p+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (2*p+3))),
          _root_.stdSimplex.continuous_map _⟩
      let g : C(BarySimplex (2*p), BarySimplex (2*p+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*p+1) => (⟨2+i.val, by omega⟩ : Fin (2*p+3))),
          _root_.stdSimplex.continuous_map _⟩
      β (Finsupp.single (s.comp f) 1) • Finsupp.single (s.comp g) (1 : ℚ))
  let B := span ℚ {x : Chain (2*p) E | ∃ b, ChainIn Y b ∧ boundary (2*p) b = x}
  let H := fun l : Fin (n+1) → ℂ => {x : E | ∃ z, z≠0 ∧ projPt z=x ∧ ∑ i, l i * z i=0}
  let G := fun l => span ℚ {c : Chain (2*p) E |
    ∃ W ⊆ Y ∩ H l, SmallSupport n p W ∧ ChainIn W c ∧ IsCycle c}
  ∀ α, Z α → ∀ c : Chain (2*p+2) E, ChainIn Y c → IsCycle c →
    ∀ K : Subfield ℂ, Countable K →
      ∃ l, AlgebraicIndependent K l ∧ ∃ b ∈ G l, cap α c - b ∈ B

lemma partial_inverse {M N : Type} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] (A B : Submodule ℚ M) (D : Submodule ℚ N)
    (C : Submodule ℚ (N ⧸ D)) (f : M →ₗ[ℚ] N)
    (inj : ∀ x ∈ A, f x ∈ D → x ∈ B)
    (forward : ∀ x ∈ A, D.mkQ (f x) ∈ C)
    [FiniteDimensional ℚ C] : finrank ℚ (A.map B.mkQ) ≤ finrank ℚ C := by
  let q : A →ₗ[ℚ] A.map B.mkQ :=
    (B.mkQ.domRestrict A).codRestrict _ fun x => ⟨x.val,x.property,rfl⟩
  have sur : Function.Surjective q := by
    rintro ⟨x,y,hy,rfl⟩
    exact ⟨⟨y,hy⟩,rfl⟩
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  let g : A.map B.mkQ →ₗ[ℚ] C :=
    (D.mkQ.comp (f.comp (A.subtype.comp s))).codRestrict _
      fun z => forward (s z).val (s z).property
  apply LinearMap.finrank_le_finrank_of_injective (f:=g)
  intro x y e
  have h : D.mkQ (f (s x).val) = D.mkQ (f (s y).val) :=
    congrArg (fun z : C => z.val) e
  have b : (s x).val - (s y).val ∈ B := by
    apply inj _ (A.sub_mem (s x).property (s y).property)
    rw [map_sub]
    exact (Submodule.Quotient.eq D).mp h
  have atq : q (s x) = q (s y) := Subtype.ext ((Submodule.Quotient.eq B).mpr b)
  have e' : q.comp s x = q.comp s y := atq
  simpa [hs] using e'

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1.H1 := by
  intro ranks reflect cut
  intro n p T ht Z sub sm c hc cy φ hb nz K ck
  let E := HSpace n
  let B := fun j => span ℚ {c : Chain (2*j) E |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let A := fun j => span ℚ {c : Chain (2*j) E |
    ∃ Z ⊆ T, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
  let closed := fun α : Chain 2 E →ₗ[ℚ] ℚ =>
    ∀ s : Simplex 3 E, (∀ u, s u ∈ {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x}) →
      α (boundary 2 (Finsupp.single s 1)) = 0
  let cap := fun β : Chain 2 E →ₗ[ℚ] ℚ =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*p+2) E =>
      let f : C(BarySimplex 2, BarySimplex (2*p+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (2*p+3))),
          _root_.stdSimplex.continuous_map _⟩
      let g : C(BarySimplex (2*p), BarySimplex (2*p+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*p+1) => (⟨2+i.val, by omega⟩ : Fin (2*p+3))),
          _root_.stdSimplex.continuous_map _⟩
      β (Finsupp.single (s.comp f) 1) • Finsupp.single (s.comp g) (1 : ℚ))
  let V := (A p).map (B p).mkQ
  obtain ⟨finite,le⟩ := ranks n p T ht
  haveI : FiniteDimensional ℚ V := finite
  obtain ⟨α,ha,hi⟩ := reflect n p T ht
  let ψ := (B p).liftQ φ hb
  let C := V ⊓ ψ.ker
  haveI := Submodule.finiteDimensional_of_le (show C ≤ V from inf_le_left)
  by_contra no
  have inc : ∀ x ∈ A (p+1), (B p).mkQ (cap α x) ∈ C := by
    change A (p+1) ≤ C.comap ((B p).mkQ.comp (cap α))
    apply span_le.mpr
    rintro x ⟨Y,s,y,hx,z⟩
    obtain ⟨l,il,b,mb,eq⟩ := cut n p Y y α ha x hx z K ck
    have small : b ∈ A p := by
      revert mb
      refine fun h => span_le.mpr ?_ h
      rintro a ⟨W,w,w',hw,cw⟩
      exact subset_span ⟨W,(w.trans inter_subset_left).trans s,w',hw,cw⟩
    have zero : φ b = 0 := by
      by_contra ne
      refine no ⟨l,il,b,?_,ne⟩
      revert mb
      refine fun h => span_le.mpr ?_ h
      rintro a ⟨W,w,w',hw,cw⟩
      exact subset_span ⟨W,fun v hv => ⟨s (w hv).1,(w hv).2⟩,w',hw,cw⟩
    have e : cap α x - b ∈ B p := by
      revert eq
      refine fun h => span_le.mpr ?_ h
      rintro a ⟨v,hv,rfl⟩
      exact subset_span ⟨v,fun y hy t => s (hv y hy t),rfl⟩
    change (B p).mkQ (cap α x) ∈ C
    rw [show (B p).mkQ (cap α x) = (B p).mkQ b from (Submodule.Quotient.eq _).mpr e]
    exact ⟨⟨b,small,rfl⟩,zero⟩
  have eq : C = V := Submodule.eq_of_le_of_finrank_le inf_le_left
    (le.trans (partial_inverse (A (p+1)) (B (p+1)) (B p) C (cap α) hi inc))
  have m : (B p).mkQ c ∈ C := by
    rw [eq]
    exact ⟨c,subset_span ⟨Z,sub,sm,hc,cy⟩,rfl⟩
  exact nz m.2

end
end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1
