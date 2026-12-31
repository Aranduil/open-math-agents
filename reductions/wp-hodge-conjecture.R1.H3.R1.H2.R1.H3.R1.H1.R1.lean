import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R1_H3_R1

/-!
# Changing characteristic in the adaptive mesh challenge

At a fixed rational mesh one need only win on an unbounded sequence of
residue alphabets. No coherence of the strategies across moduli is required.
For each individual rational challenge its finite support pattern survives
at every sufficiently large modulus. Responses can vary wildly with that
modulus, but the next state uses only a first vertex in the finite net.
Thus one can extract a recurrent state after each adaptive move.

The colour test on t asks if the colouring has an integer lift orthogonal
to t. Different faces may use different lifts. On a finite mesh this is
a single congruence per t after clearing and cancelling common factors.
Arbitrary small fixed characteristics could lose the pairing.

Parent strategy and mesh criterion by @drdedge and @William7743.
Credit to @Hennyrick for the statement, @AnilAlapati and @jimmyvosika
for the preceding reductions.
-/

open OMA.S_wp_hodge_conjecture Filter

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, d ≤ 2*k → k+2 ≤ d →
  ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω, OffDiagonalTest X d k ω → period ω c = 0) →
  let V : Chain (2*k) (HSpace n) →ₗ[ℚ] ((Fin (2*k+1) → HSpace n) →₀ ℚ) :=
  Finsupp.linearCombination ℚ (fun σ => Finsupp.single
  (fun i : Fin (2*k+1) => σ (_root_.stdSimplex.vertex i)) (1 : ℚ))
  let D := fun b : Fin (2*k+2) → HSpace n => ∑ i : Fin (2*k+2),
  ((-1 : ℚ)^i.val) • Finsupp.single (b ∘ i.succAbove) (1 : ℚ)
  ∃ (m s : ℕ) (P : Fin s → Fin m → Fin (k+1) × Fin (n+1))
  (v : Fin (k+1) → Fin (n+1) → ℂ) (B : ℝ),
  let Q := fun (w : Fin s → ℂ) (A : Fin (k+1) → Fin (n+1) → ℂ) =>
  ∑ i, w i * ∏ l, A (P i l).1 (P i l).2
  let test := fun (x : HSpace n) (A : Fin (k+1) → Fin (n+1) → ℂ) =>
  fun row col => A row col - ∑ h, A row h * x (h,col)
  ∀ ε > (0:ℝ), ∀ F : Finset (Fin (k+1) → Fin (n+1) → ℂ),
  ∀ η > (0:ℝ), ∃ δ > (0:ℝ), δ ≤ ε ∧
  ∀ u : Chain (2*k) (HSpace n), ChainIn X u → IsCycle u →
  (∃ e, ChainIn X e ∧ boundary (2*k) e = c - u) →
  (∀ σ, u σ ≠ 0 → ∀ x y, dist (σ x) (σ y) < δ) →
  ∀ S : Finset (HSpace n), (∀ x ∈ S, x ∈ X) →
  (∀ x ∈ X, ∃ y ∈ S, dist x y < δ) →
  (∀ σ, u σ ≠ 0 → ∀ i, σ (_root_.stdSimplex.vertex i) ∈ S) →
  ∃ᶠ p : ℕ in atTop,
  ∃ W : Finset (Fin s → ℂ) → Prop, W ∅ ∧
  ∀ T, W T →
  (∃ w : Fin s → ℂ, ‖w‖ ≤ B ∧ Q w v = 1 ∧
  ∀ r ∈ T, ‖∑ i, w i * r i‖ < η) ∧
  (T.card < s →
  ∀ g : (Fin (2*k+1) → HSpace n) → Fin (p+1),
  let zero := fun t : (Fin (2*k+1) → HSpace n) →₀ ℚ =>
  ∃ b : (Fin (2*k+1) → HSpace n) → ℤ,
  (∀ z, (↑(p+1 : ℕ) : ℤ) ∣ b z - (g z).val) ∧
  ∑ z ∈ t.support, t z * (b z : ℚ) = 0
  ¬ zero (V u) →
  (∀ z, (∀ i, z i ∈ S) → (∀ i l, dist (z i) (z l) < ε) → zero (D z)) →
  ∃ z, (g z).val ≠ 0 ∧ z 0 ∈ S ∧
  ∀ A ∈ F, W (insert
  (fun i => ∏ l, test (z 0) A (P i l).1 (P i l).2) T))

def H2 : Prop :=
  ∀ (Z : Type) (v : Z →₀ ℚ) (E : Set (Z →₀ ℚ)), E.Finite →
    ∀ f : (Z →₀ ℚ) →ₗ[ℚ] ℚ, f v ≠ 0 → (∀ t ∈ E, f t = 0) →
      ∀ᶠ p : ℕ in atTop, ∃ g : Z → Fin (p+1),
        let zero := fun t : Z →₀ ℚ =>
          ∃ b : Z → ℤ, (∀ z, (↑(p+1 : ℕ) : ℤ) ∣ b z - (g z).val) ∧
            ∑ z ∈ t.support, t z * (b z : ℚ) = 0
        ¬ zero v ∧ (∀ t ∈ E, zero t) ∧
          ∀ z, (g z).val ≠ 0 → f (Finsupp.single z 1) ≠ 0

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R1_H3_R1.H1 := by
  classical
  intro win lift n d X hx k h1 h2 c hc hs hy ho V D
  obtain ⟨m,s,P,v,B,hg⟩ := win n d X hx k h1 h2 c hc hs hy ho
  refine ⟨m,s,P,v,B,?_⟩
  intro Q test ε hε F η hη
  obtain ⟨δ,hδ,le,play⟩ := hg ε hε F η hη
  refine ⟨δ,hδ,le,?_⟩
  intro u hu cy eq diam S sub net vertices
  have combine := play u hu cy eq diam S sub net vertices
  let E := D '' {z | (∀ i, z i ∈ S) ∧ ∀ i l, dist (z i) (z l) < ε}
  have fin : E.Finite := by
    apply Set.Finite.image
    exact (Set.Finite.pi' (fun _ => S.finite_toSet)).subset (fun _ h => h.1)
  let R := fun (x : HSpace n) (A : Fin (k+1) → Fin (n+1) → ℂ) =>
    fun i => ∏ l, test x A (P i l).1 (P i l).2
  let Tset := Finset (Fin s → ℂ)
  let legal := fun (p : ℕ) (W : Tset → Prop) =>
    ∀ T, W T →
      (∃ w : Fin s → ℂ, ‖w‖ ≤ B ∧ Q w v = 1 ∧
        ∀ r ∈ T, ‖∑ i, w i * r i‖ < η) ∧
      (T.card < s →
        ∀ g : (Fin (2*k+1) → HSpace n) → Fin (p+1),
          let zero := fun t : (Fin (2*k+1) → HSpace n) →₀ ℚ =>
            ∃ b : (Fin (2*k+1) → HSpace n) → ℤ,
              (∀ z, (↑(p+1 : ℕ) : ℤ) ∣ b z - (g z).val) ∧
              ∑ z ∈ t.support, t z * (b z : ℚ) = 0
          ¬ zero (V u) →
          (∀ z, (∀ i, z i ∈ S) → (∀ i l, dist (z i) (z l) < ε) → zero (D z)) →
          ∃ z, (g z).val ≠ 0 ∧ z 0 ∈ S ∧
            ∀ A ∈ F, W (insert
              (fun i => ∏ l, test (z 0) A (P i l).1 (P i l).2) T))
  let alive := fun T : Tset => ∃ᶠ p in atTop, ∃ W, legal p W ∧ W T
  refine ⟨alive, combine.mono (fun _ ⟨W,h,w⟩ => ⟨W,w,h⟩), ?_⟩
  intro T ht
  obtain ⟨_,W,hW,wt⟩ := Filter.Frequently.exists ht
  refine ⟨(hW T wt).1, ?_⟩
  intro card f hf closed
  have ev := lift _ (V u) E fin f hf (by
    rintro _ ⟨z,⟨a,b⟩,rfl⟩
    exact closed z a b)
  have recurs : ∃ᶠ p : ℕ in atTop, ∃ x ∈ (S : Set (HSpace n)),
      (∃ z : Fin (2*k+1) → HSpace n, f (Finsupp.single z 1) ≠ 0 ∧ z 0 = x) ∧
      ∃ W, legal p W ∧ ∀ A ∈ F, W (insert (R x A) T) := by
    apply (Filter.Frequently.and_eventually ht ev).mono
    rintro p ⟨⟨U,hU,ut⟩,g,nz,bd,supp⟩
    obtain ⟨z,hz,zs,next⟩ := (hU T ut).2 card g nz
      (fun z a b => bd _ ⟨z,⟨a,b⟩,rfl⟩)
    exact ⟨z 0,zs,⟨z,supp z hz,rfl⟩,U,hU,next⟩
  obtain ⟨x,xs,freq⟩ := S.finite_toSet.frequently_exists.mp recurs
  obtain ⟨z,hz,rfl⟩ := freq.exists.choose_spec.1
  refine ⟨z,hz,xs,fun A ha => ?_⟩
  exact freq.mono (fun _ ⟨_,U,hU,hf'⟩ => ⟨U,hU,hf' A ha⟩)

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R1_H3_R1_H1_R1
