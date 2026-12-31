import OMAReductions.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H3_R1
import Mathlib.LinearAlgebra.Dual.Lemmas

-- Credit: @drdedge
/-!
# From numerical detection to a complementary rank inequality

Use the ordered front and back faces of PR 399991 in arbitrary even
degree. The functional is defined on chains modulo boundaries, so it is
a cocycle. The map hit evaluates it on the front and returns the class
of the remaining face, linearly extended over a top cycle.

H1 asks for ordinary finiteness on the high side. H2 only needs the
injective direction of Poincaré duality tested on supported classes.
H3 is the remaining numerical detection problem, in the spirit of
Grothendieck's standard conjecture D. It asks for a complementary
algebraic class detecting each nonzero supported class, without a
single choice of representatives or a dimension bound.

We pass to the range of the cap on the subspace of admissible tests.
A linear section of this range induces a pairing independent of that
choice. Separation embeds the low supported space in its dual.
-/

open OMA.S_wp_hodge_conjecture Module
namespace OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  let E := HSpace n
  let B := fun (j : ℕ) => Submodule.span ℚ
    {v : Chain (2*j) E | ∃ e, ChainIn X e ∧ boundary (2*j) e = v}
  ∀ j, j ≤ d → FiniteDimensional ℚ ((Submodule.span ℚ
    {v : Chain (2*j) E | ChainIn X v ∧ IsCycle v}).map (B j).mkQ)

def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  let E := HSpace n
  let B := fun (j : ℕ) => Submodule.span ℚ
    {v : Chain (2*j) E | ∃ e, ChainIn X e ∧ boundary (2*j) e = v}
  let A := fun (T : Set E) (j : ℕ) =>
    Submodule.span ℚ {c : Chain (2*j) E |
      (∃ b, ChainIn T b ∧ boundary (2*j) b = c) ∨
      ∃ Y, Y ⊆ T ∧ SmallSupport n j Y ∧ ChainIn Y c ∧ IsCycle c}
  let S := fun j => (A X j).map (B j).mkQ
  let Q := fun j => Chain (2*j) E ⧸ B j
  let hit := fun (k l : ℕ) (w : Chain (2*l+2*k) E) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*l+2*k) E =>
      let f : C(BarySimplex (2*k), BarySimplex (2*l+2*k)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*k+1) => (⟨i.val,by omega⟩ : Fin (2*l+2*k+1))),
          _root_.stdSimplex.continuous_map _⟩
      let g : C(BarySimplex (2*l), BarySimplex (2*l+2*k)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*l+1) => (⟨2*k+i.val,by omega⟩ : Fin (2*l+2*k+1))),
          _root_.stdSimplex.continuous_map _⟩
      (Dual.eval ℚ (Q k) ((B k).mkQ (Finsupp.single (s.comp f) 1))).smulRight
        ((B l).mkQ (Finsupp.single (s.comp g) 1))) w
  ∀ k l, k+l=d → k<l →
    ∃ w : Chain (2*l+2*k) E, ChainIn X w ∧ IsCycle w ∧
      ∀ f, hit k l w f = 0 → ∀ x ∈ S k, f x = 0

def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  let E := HSpace n
  let B := fun (j : ℕ) => Submodule.span ℚ
    {v : Chain (2*j) E | ∃ e, ChainIn X e ∧ boundary (2*j) e = v}
  let A := fun (T : Set E) (j : ℕ) =>
    Submodule.span ℚ {c : Chain (2*j) E |
      (∃ b, ChainIn T b ∧ boundary (2*j) b = c) ∨
      ∃ Y, Y ⊆ T ∧ SmallSupport n j Y ∧ ChainIn Y c ∧ IsCycle c}
  let S := fun j => (A X j).map (B j).mkQ
  let Q := fun j => Chain (2*j) E ⧸ B j
  let hit := fun (k l : ℕ) (w : Chain (2*l+2*k) E) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*l+2*k) E =>
      let f : C(BarySimplex (2*k), BarySimplex (2*l+2*k)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*k+1) => (⟨i.val,by omega⟩ : Fin (2*l+2*k+1))),
          _root_.stdSimplex.continuous_map _⟩
      let g : C(BarySimplex (2*l), BarySimplex (2*l+2*k)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*l+1) => (⟨2*k+i.val,by omega⟩ : Fin (2*l+2*k+1))),
          _root_.stdSimplex.continuous_map _⟩
      (Dual.eval ℚ (Q k) ((B k).mkQ (Finsupp.single (s.comp f) 1))).smulRight
        ((B l).mkQ (Finsupp.single (s.comp g) 1))) w
  ∀ k l, k+l=d → k<l →
    ∀ w : Chain (2*l+2*k) E, ChainIn X w → IsCycle w →
    ∀ x ∈ S k, x ≠ 0 → ∃ f, hit k l w f ∈ S l ∧ f x ≠ 0

lemma dual_bound {M N : Type} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] (A : Submodule ℚ M) (B : Submodule ℚ N)
    (p : Dual ℚ M →ₗ[ℚ] N) (fin : FiniteDimensional ℚ B)
    (pd : ∀ f, p f = 0 → ∀ x ∈ A, f x = 0)
    (detect : ∀ x ∈ A, x ≠ 0 → ∃ f, p f ∈ B ∧ f x ≠ 0) :
    FiniteDimensional ℚ A ∧ finrank ℚ A ≤ finrank ℚ B := by
  let D := B.comap p
  let g : D →ₗ[ℚ] B := p.restrict (fun _ h => h)
  obtain ⟨s,hs⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  let R : g.range →ₗ[ℚ] Dual ℚ M := D.subtype.comp s
  let u : A →ₗ[ℚ] Dual ℚ g.range :=
    (R.dualMap.comp (Dual.eval ℚ M)).comp A.subtype
  have inj : Function.Injective u := by
    apply (injective_iff_map_eq_zero u).mpr
    intro x hx
    by_contra n
    obtain ⟨f,hf,nf⟩ := detect x x.property (fun e => n (Subtype.ext e))
    let y : D := ⟨f,hf⟩
    let z := g.rangeRestrict y
    have ev : R z x = 0 := DFunLike.congr_fun hx z
    have eq : p (R z) = p f :=
      congrArg (fun t : g.range => t.val.val) (DFunLike.congr_fun hs z)
    have nul := pd (R z - f) (by rw [map_sub,eq,sub_self]) x x.property
    exact nf ((sub_eq_zero.mp nul).symm.trans ev)
  refine ⟨Module.Finite.of_injective u inj, ?_⟩
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [Subspace.dual_finrank_eq] at le
  exact le.trans g.range.finrank_le

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H3_R1.H3 := by
  intro finite dual detect n d X hX E B A S k t hd
  let l := k+(t+1)
  let V := Submodule.span ℚ {v : Chain (2*l) E | ChainIn X v ∧ IsCycle v}
  have incl : S l ≤ V.map (B l).mkQ := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro v (⟨b,hb,rfl⟩ | ⟨Y,sub,_,hv,cy⟩)
    · change (B l).mkQ (boundary (2*l) b) ∈ V.map (B l).mkQ
      have mem : boundary (2*l) b ∈ B l := Submodule.subset_span ⟨b,hb,rfl⟩
      rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero (B l)).mpr mem]
      exact zero_mem _
    · exact Submodule.mem_map.mpr ⟨v, Submodule.subset_span ⟨fun s hs x => sub (hv s hs x),cy⟩,rfl⟩
  have : FiniteDimensional ℚ (V.map (B l).mkQ) := finite n d X hX l (by omega)
  have fin : FiniteDimensional ℚ (S l) :=
    Module.Finite.of_injective (Submodule.inclusion incl) (Submodule.inclusion_injective incl)
  obtain ⟨w,hw,cw,pd⟩ := dual n d X hX k l (by omega) (by omega)
  exact dual_bound (S k) (S l) _ fin pd (detect n d X hX k l (by omega) (by omega) w hw cw)

end OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H3_R1_H3_R1
