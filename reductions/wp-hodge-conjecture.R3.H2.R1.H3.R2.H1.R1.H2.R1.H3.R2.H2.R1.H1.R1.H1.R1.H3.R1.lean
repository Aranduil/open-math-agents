import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1
import Mathlib

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H3.R2.H2.R1.H1.R1.H1.R1.H3.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H3.R2.H2.R1.H1.R1.H1.R1.H3
-- Credit: @Zihanbubu

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1

/-!
# Complementary supported slants and a product identity

In #420324.H3 the unknown cycle is on a square. Separate the problem
of constructing a geometric product from that of finding a test on
the original variety. The two inputs are independent.

H1 is a product formula in positive even degree. No smoothness,
fundamental class, or duality on T is required. One can use the
cross product of a supported cycle with itself, and convolve the
two lists of linear forms avoiding its projective support.

H2 is the outstanding geometric condition. The inverse image of
the upper supported subspace under slant by the chosen top cycle
must separate the lower supported classes. It mentions neither the
square nor any lift of x by an upper functional. No common inverse
or single algebraic correspondence is assumed.

Given x and its specified lift, choose a lower test by H2. Its
slant has nonzero evaluation by adjointness. The evaluation must
already be nonzero on a single supported generator, so H1 supplies
the required witness. This does not prove H2.
-/
open OMA.S_wp_hodge_conjecture Set Module Submodule
open Finsupp (single)

def H1 : Prop :=
  ∀ (n p : ℕ) (T : Set (HSpace n)),
  let E := HSpace n
  let B := fun j => span ℚ {c : Chain (2*j) E |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let Q := fun j => Chain (2*j) E ⧸ B j
  let face := fun {a b : ℕ} (u : Fin (a+1) → Fin (b+1)) =>
    (⟨_root_.stdSimplex.map u, _root_.stdSimplex.continuous_map _⟩ :
      C(BarySimplex a, BarySimplex b))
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
  ∀ Y ⊆ T, SmallSupport n (p+1) Y →
    ∀ c : Chain (2*(p+1)) E, ChainIn Y c → IsCycle c →
    ∀ α : Dual ℚ (Q (p+1)), α ((B (p+1)).mkQ c) ≠ 0 →
    ∃ z, supZ z ∧ sq α α z = α ((B (p+1)).mkQ c) * α ((B (p+1)).mkQ c)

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
  ∀ w : Chain (2*(p+1)+2*p) E, ChainIn T w → IsCycle w →
    ∀ x ∈ V p, x ≠ 0 →
    ∃ f : Dual ℚ (Q p), f x ≠ 0 ∧ hit p (p+1) w f ∈ V (p+1)

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1.H3 := by
  intro prod separate n p T sm E B A V Q face hit sq supZ w hw cw x hx nx α hα
  obtain ⟨f,nf,y,hy,yf⟩ := separate n p T sm w hw cw x hx nx
  have nz : α ((B (p+1)).mkQ y) ≠ 0 := by
    change (B (p+1)).mkQ y = hit p (p+1) w f at yf
    rwa [yf,hα]
  let v := α.comp (B (p+1)).mkQ
  have generator : ∃ Y ⊆ T, SmallSupport n (p+1) Y ∧
      ∃ c : Chain (2*(p+1)) E, ChainIn Y c ∧ IsCycle c ∧ v c ≠ 0 := by
    by_contra! miss
    have kill : A (p+1) ≤ LinearMap.ker v := by
      apply Submodule.span_le.mpr
      rintro c ⟨Y,i,S,cy,hc⟩
      exact miss Y i S c cy hc
    exact nz (kill hy)
  obtain ⟨Y,i,S,c,cy,hc,vc⟩ := generator
  obtain ⟨z,hz,e⟩ := prod n p T Y i S c cy hc α vc
  exact ⟨z,hz,fun h => (mul_ne_zero vc vc) (e.symm.trans h)⟩

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1
