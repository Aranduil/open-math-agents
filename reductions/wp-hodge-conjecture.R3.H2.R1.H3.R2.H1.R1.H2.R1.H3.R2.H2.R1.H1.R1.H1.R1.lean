import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1
import Mathlib

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H3.R2.H2.R1.H1.R1.H1.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H3.R2.H2.R1.H1.R1.H1
-- Credit: @Zihanbubu

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1

/-!
# Testing a single square on the self-product

For the adjacent rank inequality of #419940. See Voisin, Hodge
structures and the topology of algebraic varieties, Section 2.3.3,
for the motivation from the intersection pairing. The quotient slant
operator follows @drdedge in #412789. We use the self-product instead
of a primitive class induction or a fixed inverse Lefschetz cycle.

H1 supplies a linear choice of dual representatives, with finiteness on
the upper side. It makes no assertion about the algebraicity of duals.
H2 asks for vanishing of a mixed test on a supported correspondence:
the first factor represents a supported class by duality, and the other
factor kills all supported classes of complementary dimension. This is
the compatibility one expects from intersection and projection.
H3 asks that the square of each such nonzero class be detected on the
self-product. The witness can vary with the class. It need not represent
a specified operator or work on any other classes.

If the dual representative restricts to zero upstairs, use H2 with
both inputs equal and contradict H3. Thus the restriction is injective.
The two geometric statements are conjectural.
-/

open OMA.S_wp_hodge_conjecture Set Module Submodule
open Finsupp (single)

def H1 : Prop :=
  ∀ n p T, SmoothProj n (2*p+1) T →
  let E := HSpace n
  let B := fun j => span ℚ {c : Chain (2*j) E |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let A := fun j => span ℚ {c : Chain (2*j) E |
    ∃ Z ⊆ T, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
  let V := fun j => (A j).map (B j).mkQ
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
  FiniteDimensional ℚ (V (p+1)) ∧
  ∃ w : Chain (2*(p+1)+2*p) E, ChainIn T w ∧ IsCycle w ∧
    ∃ R : Q (p+1) →ₗ[ℚ] Dual ℚ (Q p),
      ∀ x ∈ V p, ∀ f : Dual ℚ (Q p), R (hit p (p+1) w f) x = f x

def H2 : Prop :=
  ∀ n p T, SmoothProj n (2*p+1) T →
  let E := HSpace n
  let B := fun j => span ℚ {c : Chain (2*j) E |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let A := fun j => span ℚ {c : Chain (2*j) E |
    ∃ Z ⊆ T, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
  let V := fun j => (A j).map (B j).mkQ
  let Q := fun j => Chain (2*j) E ⧸ B j
  let face := fun {a b : ℕ} (u : Fin (a+1) → Fin (b+1)) =>
    (⟨_root_.stdSimplex.map u, _root_.stdSimplex.continuous_map _⟩ :
      C(BarySimplex a, BarySimplex b))
  let hit := fun (k l : ℕ) (w : Chain (2*l+2*k) E) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*l+2*k) E =>
      let f := face (fun i : Fin (2*k+1) => (⟨i.val,by omega⟩ : Fin (2*l+2*k+1)))
      let g := face (fun i : Fin (2*l+1) => (⟨2*k+i.val,by omega⟩ : Fin (2*l+2*k+1)))
      (Dual.eval ℚ (Q k) ((B k).mkQ (single (s.comp f) 1))).smulRight
        ((B l).mkQ (single (s.comp g) 1))) w
  let sq := fun (α β : Dual ℚ (Q (p+1))) =>
    let a := 2*(p+1)
    Finsupp.linearCombination ℚ (fun s : Simplex (a+a) (E × E) =>
      let i := face (fun i : Fin (a+1) => (⟨i.val,by omega⟩ : Fin (a+a+1)))
      let j := face (fun j : Fin (a+1) => (⟨a+j.val,by omega⟩ : Fin (a+a+1)))
      α ((B (p+1)).mkQ (single (ContinuousMap.fst.comp (s.comp i)) 1)) *
      β ((B (p+1)).mkQ (single (ContinuousMap.snd.comp (s.comp j)) 1)))
  let supZ := fun (z : Chain (2*(p+1)+2*(p+1)) (E × E)) =>
    ∃ (m : ℕ) (e : Fin (m+1) ≃ Fin (n+1) × Fin (n+1)) (Y : Set (E × E)),
      Y ⊆ T ×ˢ T ∧
      SmallSupport m (2*(p+1)) ((fun u : E × E => fun r =>
        u.1 ((e r.1).1,(e r.2).1) * u.2 ((e r.1).2,(e r.2).2)) '' Y) ∧
      ChainIn Y z ∧ IsCycle z
  ∀ w : Chain (2*(p+1)+2*p) E, ChainIn T w → IsCycle w →
    ∀ x ∈ V p, x ≠ 0 → ∀ α : Dual ℚ (Q (p+1)),
    (∀ f : Dual ℚ (Q p), α (hit p (p+1) w f) = f x) →
    ∀ β : Dual ℚ (Q (p+1)), (∀ y ∈ V (p+1), β y = 0) →
      ∀ z, supZ z → sq α β z = 0

def H3 : Prop :=
  ∀ n p T, SmoothProj n (2*p+1) T →
  let E := HSpace n
  let B := fun j => span ℚ {c : Chain (2*j) E |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let A := fun j => span ℚ {c : Chain (2*j) E |
    ∃ Z ⊆ T, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
  let V := fun j => (A j).map (B j).mkQ
  let Q := fun j => Chain (2*j) E ⧸ B j
  let face := fun {a b : ℕ} (u : Fin (a+1) → Fin (b+1)) =>
    (⟨_root_.stdSimplex.map u, _root_.stdSimplex.continuous_map _⟩ :
      C(BarySimplex a, BarySimplex b))
  let hit := fun (k l : ℕ) (w : Chain (2*l+2*k) E) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*l+2*k) E =>
      let f := face (fun i : Fin (2*k+1) => (⟨i.val,by omega⟩ : Fin (2*l+2*k+1)))
      let g := face (fun i : Fin (2*l+1) => (⟨2*k+i.val,by omega⟩ : Fin (2*l+2*k+1)))
      (Dual.eval ℚ (Q k) ((B k).mkQ (single (s.comp f) 1))).smulRight
        ((B l).mkQ (single (s.comp g) 1))) w
  let sq := fun (α β : Dual ℚ (Q (p+1))) =>
    let a := 2*(p+1)
    Finsupp.linearCombination ℚ (fun s : Simplex (a+a) (E × E) =>
      let i := face (fun i : Fin (a+1) => (⟨i.val,by omega⟩ : Fin (a+a+1)))
      let j := face (fun j : Fin (a+1) => (⟨a+j.val,by omega⟩ : Fin (a+a+1)))
      α ((B (p+1)).mkQ (single (ContinuousMap.fst.comp (s.comp i)) 1)) *
      β ((B (p+1)).mkQ (single (ContinuousMap.snd.comp (s.comp j)) 1)))
  let supZ := fun (z : Chain (2*(p+1)+2*(p+1)) (E × E)) =>
    ∃ (m : ℕ) (e : Fin (m+1) ≃ Fin (n+1) × Fin (n+1)) (Y : Set (E × E)),
      Y ⊆ T ×ˢ T ∧
      SmallSupport m (2*(p+1)) ((fun u : E × E => fun r =>
        u.1 ((e r.1).1,(e r.2).1) * u.2 ((e r.1).2,(e r.2).2)) '' Y) ∧
      ChainIn Y z ∧ IsCycle z
  ∀ w : Chain (2*(p+1)+2*p) E, ChainIn T w → IsCycle w →
    ∀ x ∈ V p, x ≠ 0 → ∀ α : Dual ℚ (Q (p+1)),
    (∀ f : Dual ℚ (Q p), α (hit p (p+1) w f) = f x) →
    ∃ z, supZ z ∧ sq α α z ≠ 0

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1.H1 := by
  intro dual vanish detect n p T sm E B A V
  let Q := fun j => Chain (2*j) E ⧸ B j
  obtain ⟨finite,w,hw,cw,R,hr⟩ := dual n p T sm
  let D : V p →ₗ[ℚ] Dual ℚ (Q (p+1)) :=
    R.dualMap.comp ((Dual.eval ℚ (Q p)).comp (V p).subtype)
  let J : V p →ₗ[ℚ] Dual ℚ (V (p+1)) := (V (p+1)).subtype.dualMap.comp D
  have inj : Function.Injective J := by
    apply (injective_iff_map_eq_zero J).mpr
    intro x kill
    by_contra bad
    have hx : x.val ≠ 0 := fun e => bad (Subtype.ext e)
    obtain ⟨z,hz,ne⟩ := detect n p T sm w hw cw x.val x.property hx (D x)
      (hr x.val x.property)
    apply ne
    refine vanish n p T sm w hw cw x.val x.property hx (D x)
      (hr x.val x.property) (D x) ?_ z hz
    intro y hy
    exact DFunLike.congr_fun kill ⟨y,hy⟩
  haveI : FiniteDimensional ℚ (V p) := Module.Finite.of_injective J inj
  have h := LinearMap.finrank_le_finrank_of_injective inj
  exact ⟨inferInstance,by simpa only [Subspace.dual_finrank_eq] using h⟩

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1
