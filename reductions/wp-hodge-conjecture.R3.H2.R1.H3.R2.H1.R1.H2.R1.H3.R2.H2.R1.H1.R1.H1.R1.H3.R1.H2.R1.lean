import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H3.R2.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H3.R2.H2.R1.H1.R1.H1.R1.H3.R1.H2
-- Credit: @Zihanbubu

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1

/-!
# Descent to a primitive class and partial inverse support

Motivation: the Lefschetz standard conjecture and primitive polarizations
(Voisin, Hodge structures and the topology of algebraic varieties, Thm 2.15 and 2.3.3).
The ordered face cap convention is that of Zihanbubu's #419940.

L is cap by a single ambient cocycle with nonzero period, induced on
the boundary quotients. U j is the composite from level p down to level j. All of
level zero is primitive. Choose the last nonzero cut y of x, rather
than assuming a splitting of the algebraic part into primitive pieces.

H1 asks for the top support bound, downward stability and a
primitive intersection test g at positive levels only.
The test at level j is pulled back to level p. After capping a top cycle
and cutting all the way back to j, only the bottom result is required
to be supported and primitive. In geometric terms one would try a
primitive Lefschetz dual of y and use the primitive intersection form.
Quantification over all top cycles matters for disconnected T.

H2 is a support implication, requiring neither a polarization nor the
construction of any test functional. It only applies to the indicated
image of the transpose of U j and only when the bottom class is
primitive. If j is less than p one need only recover support part of
the way up. Neither geometric premise is asserted here.

H3 isolates the case of degree zero after all cuts, even on possibly
singular small T. It can be approached by iterating the cap localization
of #420022 and using coassociativity on ordered faces.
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
  let face := fun (a b : ℕ) (u : ℕ → ℕ) (h : ∀ i : Fin (a+1), u i < b+1) =>
    (⟨stdSimplex.map (fun i : Fin (a+1) =>
      (⟨u i, h i⟩ : Fin (b+1))),
      stdSimplex.continuous_map _⟩ : C(BarySimplex a,BarySimplex b))
  let hit := fun k l (w : Chain (2*l+2*k) E) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*l+2*k) E =>
      let v := fun j u h => (B j).mkQ (single (s.comp (face (2*j) _ u h)) 1)
      (Dual.eval ℚ _ (v k id (by intro i; dsimp; omega))).smulRight
        (v l (2*k+·) (by intro i; omega))) w
  let P := {x : E | ∃ z, z ≠ 0 ∧ projPt z = x}
  let cap := fun j (β : Dual ℚ (Chain 2 E)) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>
      let v := fun k u h => single (s.comp (face k _ u h)) (1:ℚ)
      β (v 2 id (by intro i; dsimp; omega)) •
        v (2*j) (2+·) (by intro i; omega))
  let cuts := fun (L : ∀ j, Q (j+1) →ₗ[ℚ] Q j) (U : ∀ j, Q p →ₗ[ℚ] Q j) =>
    (∃ α : Dual ℚ (Chain 2 E),
      (∀ b, ChainIn P b → α (boundary 2 b) = 0) ∧
      (∃ c, ChainIn P c ∧ IsCycle c ∧ α c ≠ 0) ∧
      (∀ j ≤ p, ∀ c : Chain (2*(j+1)) E,
        L j ((B (j+1)).mkQ c) = (B j).mkQ (cap j α c))) ∧
    U p = LinearMap.id ∧ (∀ j < p, U j = (L j).comp (U (j+1)))
  let prim := fun (L : ∀ j, Q (j+1) →ₗ[ℚ] Q j) (j : ℕ) (y : Q j) =>
    ∀ (i : ℕ) (e : j = i+1), L i (e ▸ y : Q (i+1)) = 0
  V p ≠ ⊥ →
  SmallSupport n (2*p+1) T ∧ ∃ L U, cuts L U ∧ (∀ j < p, ∀ a ∈ V (j+1), L j a ∈ V j) ∧
    ∀ j ≤ p, 0 < j → ∀ y ∈ V j, y ≠ 0 → prim L j y →
      ∃ g : Dual ℚ (Q j), g y ≠ 0 ∧
        ∀ w : Chain (2*(p+1)+2*p) E, ChainIn T w → IsCycle w →
          let b := U j (L p (hit p (p+1) w (g.comp (U j))))
          b ∈ V j ∧ prim L j b

def H2 : Prop :=
  ∀ n p T, SmoothProj n (2*p+1) T →
  let E := HSpace n
  let B := fun j => span ℚ {c : Chain (2*j) E |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let A := fun j => span ℚ {c : Chain (2*j) E |
    ∃ Z ⊆ T, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
  let V := fun j => (A j).map (B j).mkQ
  let Q := fun j => Chain (2*j) E ⧸ B j
  let face := fun (a b : ℕ) (u : ℕ → ℕ) (h : ∀ i : Fin (a+1), u i < b+1) =>
    (⟨stdSimplex.map (fun i : Fin (a+1) =>
      (⟨u i, h i⟩ : Fin (b+1))),
      stdSimplex.continuous_map _⟩ : C(BarySimplex a,BarySimplex b))
  let hit := fun k l (w : Chain (2*l+2*k) E) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*l+2*k) E =>
      let v := fun j u h => (B j).mkQ (single (s.comp (face (2*j) _ u h)) 1)
      (Dual.eval ℚ _ (v k id (by intro i; dsimp; omega))).smulRight
        (v l (2*k+·) (by intro i; omega))) w
  let P := {x : E | ∃ z, z ≠ 0 ∧ projPt z = x}
  let cap := fun j (β : Dual ℚ (Chain 2 E)) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>
      let v := fun k u h => single (s.comp (face k _ u h)) (1:ℚ)
      β (v 2 id (by intro i; dsimp; omega)) •
        v (2*j) (2+·) (by intro i; omega))
  let cuts := fun (L : ∀ j, Q (j+1) →ₗ[ℚ] Q j) (U : ∀ j, Q p →ₗ[ℚ] Q j) =>
    (∃ α : Dual ℚ (Chain 2 E),
      (∀ b, ChainIn P b → α (boundary 2 b) = 0) ∧
      (∃ c, ChainIn P c ∧ IsCycle c ∧ α c ≠ 0) ∧
      (∀ j ≤ p, ∀ c : Chain (2*(j+1)) E,
        L j ((B (j+1)).mkQ c) = (B j).mkQ (cap j α c))) ∧
    U p = LinearMap.id ∧ (∀ j < p, U j = (L j).comp (U (j+1)))
  let prim := fun (L : ∀ j, Q (j+1) →ₗ[ℚ] Q j) (j : ℕ) (y : Q j) =>
    ∀ (i : ℕ) (e : j = i+1), L i (e ▸ y : Q (i+1)) = 0
  ∀ L U, cuts L U →
  ∀ j ≤ p, 0 < j → ∀ g : Dual ℚ (Q j),
  ∀ w : Chain (2*(p+1)+2*p) E, ChainIn T w → IsCycle w →
    let z := hit p (p+1) w (g.comp (U j))
    let b := U j (L p z)
    b ∈ V j → prim L j b → z ∈ V (p+1)

def H3 : Prop :=
  ∀ n p T, SmallSupport n (2*p+1) T →
  let E := HSpace n
  let B := fun j => span ℚ {c : Chain (2*j) E |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let A := fun j => span ℚ {c : Chain (2*j) E |
    ∃ Z ⊆ T, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
  let V := fun j => (A j).map (B j).mkQ
  let Q := fun j => Chain (2*j) E ⧸ B j
  let face := fun (a b : ℕ) (u : ℕ → ℕ) (h : ∀ i : Fin (a+1), u i < b+1) =>
    (⟨stdSimplex.map (fun i : Fin (a+1) =>
      (⟨u i, h i⟩ : Fin (b+1))),
      stdSimplex.continuous_map _⟩ : C(BarySimplex a,BarySimplex b))
  let hit := fun k l (w : Chain (2*l+2*k) E) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*l+2*k) E =>
      let v := fun j u h => (B j).mkQ (single (s.comp (face (2*j) _ u h)) 1)
      (Dual.eval ℚ _ (v k id (by intro i; dsimp; omega))).smulRight
        (v l (2*k+·) (by intro i; omega))) w
  let P := {x : E | ∃ z, z ≠ 0 ∧ projPt z = x}
  let cap := fun j (β : Dual ℚ (Chain 2 E)) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>
      let v := fun k u h => single (s.comp (face k _ u h)) (1:ℚ)
      β (v 2 id (by intro i; dsimp; omega)) •
        v (2*j) (2+·) (by intro i; omega))
  let cuts := fun (L : ∀ j, Q (j+1) →ₗ[ℚ] Q j) (U : ∀ j, Q p →ₗ[ℚ] Q j) =>
    (∃ α : Dual ℚ (Chain 2 E),
      (∀ b, ChainIn P b → α (boundary 2 b) = 0) ∧
      (∃ c, ChainIn P c ∧ IsCycle c ∧ α c ≠ 0) ∧
      (∀ j ≤ p, ∀ c : Chain (2*(j+1)) E,
        L j ((B (j+1)).mkQ c) = (B j).mkQ (cap j α c))) ∧
    U p = LinearMap.id ∧ (∀ j < p, U j = (L j).comp (U (j+1)))
  ∀ L U, cuts L U →
  ∀ w : Chain (2*(p+1)+2*p) E, ChainIn T w → IsCycle w →
    ∀ g : Dual ℚ (Q 0), hit p (p+1) w (g.comp (U 0)) ∈ V (p+1)

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro test raise bottom n p T sm E B A V Q face hit w hw cw x hx nx
  have nontriv : V p ≠ ⊥ := by intro h; rw [h] at hx; exact nx hx
  obtain ⟨small,L,U,cut,down,pair⟩ := test n p T sm nontriv
  have walk (j : ℕ) (hj : j ≤ p) (a : U j x ∈ V j) (b : U j x ≠ 0) :
      ∃ f : Dual ℚ (Q p), f x ≠ 0 ∧ hit p (p+1) w f ∈ V (p+1) := by
    induction j with
    | zero =>
      have witness : ∃ g : Dual ℚ (Q 0), g (U 0 x) ≠ 0 := by
        by_contra! h
        apply b
        apply (Module.Free.chooseBasis ℚ (Q 0)).eval_injective
        rw [map_zero]
        exact LinearMap.ext h
      obtain ⟨g,ng⟩ := witness
      exact ⟨g.comp (U 0),ng,bottom n p T small L U cut w hw cw g⟩
    | succ i ih =>
      by_cases h : L i (U (i+1) x) = 0
      · obtain ⟨g,ng,bot⟩ := pair (i+1) hj (by omega) _ a b (by
          intro r e
          have ir : i = r := Nat.succ.inj e
          subst r
          exact h)
        exact ⟨g.comp (U (i+1)),ng,raise n p T sm L U cut (i+1) hj (by omega) g w hw cw
          (bot w hw cw).1 (bot w hw cw).2⟩
      · have step : U i x = L i (U (i+1) x) := by rw [cut.2.2 i hj]; rfl
        exact ih (by omega) (step.symm ▸ down i hj _ a) (step.symm ▸ h)
  exact walk p le_rfl (by rwa [cut.2.1,LinearMap.id_apply])
    (by rwa [cut.2.1,LinearMap.id_apply])

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
