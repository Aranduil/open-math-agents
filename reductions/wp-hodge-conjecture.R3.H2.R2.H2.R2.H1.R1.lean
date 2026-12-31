import OMAReductions.R_wp_hodge_conjecture_R3_H2_R2_H2_R2

-- Reduction wp-hodge-conjecture.R3.H2.R2.H2.R2.H1.R1 of step wp-hodge-conjecture.R3.H2.R2.H2.R2.H1
-- Credit: @drdedge

namespace OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1

/-!
Primitive descent by successive smooth hyperplane sections.
Parent by @William7743 (PR 399991). We use its ordered cap
and the rational separation argument of the root R3 reduction.

H1 only concerns primitive middle classes. The detecting functional need
not vanish on higher caps. H2 asks for restriction to one section.
The pushforward agrees with a single cap and the restricted class stays
primitive. In the classical picture weak Lefschetz gives injectivity in
the final degree 2k, strictly below the dimension of the section.

H3 asks for Lefschetz injectivity modulo algebraic classes above
the middle, without a Hodge or primitivity assumption. It would follow
from a support-preserving algebraic left inverse there. All three inputs
remain hypotheses. Ordinary hard Lefschetz alone does not imply H3.

The span includes boundaries on the specified variety. We descend
without choosing a simultaneous carrier or extending a functional
across varieties. A single supported witness is recovered at the end.
-/

open OMA.S_wp_hodge_conjecture

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  let E := HSpace n
  let Z := fun α : Chain 2 E →ₗ[ℚ] ℚ =>
    ∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b → α (boundary 2 b) = 0
  let cap := fun (j : ℕ) (β : Chain 2 E →ₗ[ℚ] ℚ) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>
      let f : C(BarySimplex 2, BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      let g : C(BarySimplex (2*j), BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*j+1) => (⟨2+i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      β (Finsupp.single (s.comp f) 1) • Finsupp.single (s.comp g) (1 : ℚ))
  let I := fun (l : ℕ) (c : Chain (2*l) E) => ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
    ∀ η, OffDiagonalTest X d l η → period η c = 0
  let cut := fun (k : ℕ) (α : Chain 2 E →ₗ[ℚ] ℚ) =>
    Nat.rec (motive := fun i => Chain (2*(k+i)) E →ₗ[ℚ] Chain (2*k) E)
      LinearMap.id (fun i h => h.comp (cap (k+i) α))
  ∀ k : ℕ, d = 2*k+2 →
  ∀ α : Chain 2 E →ₗ[ℚ] ℚ, Z α → (∃ z : Chain 2 E, ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z ∧ α z ≠ 0) →
  ∀ a, I (k+1) a → (∃ b, ChainIn X b ∧ boundary (2*k) b = cut k α 1 a) →
  ∀ F : Chain (2*(k+1)) E →ₗ[ℚ] ℚ,
    (∀ e, ChainIn X e → F (boundary (2*(k+1)) e) = 0) →
    F a ≠ 0 → ∃ Y, Y ⊆ X ∧ SmallSupport n (k+1) Y ∧
      ∃ y : Chain (2*(k+1)) E, ChainIn Y y ∧ IsCycle y ∧ F y ≠ 0

def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  let E := HSpace n
  let Z := fun α : Chain 2 E →ₗ[ℚ] ℚ =>
    ∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b → α (boundary 2 b) = 0
  let cap := fun (j : ℕ) (β : Chain 2 E →ₗ[ℚ] ℚ) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>
      let f : C(BarySimplex 2, BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      let g : C(BarySimplex (2*j), BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*j+1) => (⟨2+i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      β (Finsupp.single (s.comp f) 1) • Finsupp.single (s.comp g) (1 : ℚ))
  let I := fun (l : ℕ) (c : Chain (2*l) E) => ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
    ∀ η, OffDiagonalTest X d l η → period η c = 0
  let cut := fun (k : ℕ) (α : Chain 2 E →ₗ[ℚ] ℚ) =>
    Nat.rec (motive := fun i => Chain (2*(k+i)) E →ₗ[ℚ] Chain (2*k) E)
      LinearMap.id (fun i h => h.comp (cap (k+i) α))
  ∀ k r : ℕ, 0 < r → d = 2*k+(r+1+1) →
  ∀ α : Chain 2 E →ₗ[ℚ] ℚ, Z α → (∃ z : Chain 2 E, ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z ∧ α z ≠ 0) →
  ∀ a, I (k+(r+1)) a → (∃ b, ChainIn X b ∧ boundary (2*k) b = cut k α (r+1) a) →
    ∃ W, W ⊆ X ∧ SmoothProj n (2*k+(r+1)) W ∧
      (∃ z : Chain 2 E, ChainIn W z ∧ IsSmoothChain z ∧ IsCycle z ∧ α z ≠ 0) ∧
      ∃ u : Chain (2*(k+r)) E, ChainIn W u ∧ IsSmoothChain u ∧ IsCycle u ∧
        (∀ η, OffDiagonalTest W (2*k+(r+1)) (k+r) η → period η u = 0) ∧
        (∃ b, ChainIn W b ∧ boundary (2*k) b = cut k α r u) ∧
        ∃ e, ChainIn X e ∧ boundary (2*(k+r)) e = cap (k+r) α a - u

def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  let E := HSpace n
  let Z := fun α : Chain 2 E →ₗ[ℚ] ℚ =>
    ∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b → α (boundary 2 b) = 0
  let cap := fun (j : ℕ) (β : Chain 2 E →ₗ[ℚ] ℚ) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>
      let f : C(BarySimplex 2, BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      let g : C(BarySimplex (2*j), BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*j+1) => (⟨2+i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      β (Finsupp.single (s.comp f) 1) • Finsupp.single (s.comp g) (1 : ℚ))
  let A := fun (T : Set E) (j : ℕ) =>
    Submodule.span ℚ {c : Chain (2*j) E |
      (∃ b, ChainIn T b ∧ boundary (2*j) b = c) ∨
      ∃ Y, Y ⊆ T ∧ SmallSupport n j Y ∧ ChainIn Y c ∧ IsCycle c}
  ∀ j : ℕ, d < 2*(j+1) → j+1 ≤ d →
  ∀ α : Chain 2 E →ₗ[ℚ] ℚ, Z α → (∃ z : Chain 2 E, ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z ∧ α z ≠ 0) →
  ∀ a : Chain (2*(j+1)) E, ChainIn X a → IsSmoothChain a → IsCycle a →
    cap j α a ∈ A X j → a ∈ A X (j+1)

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2.H1 := by
  intro middle restrict reflect n d X smooth E Z cap I cut
  let A := fun (T : Set E) (j : ℕ) =>
    Submodule.span ℚ {c : Chain (2*j) E |
      (∃ b, ChainIn T b ∧ boundary (2*j) b = c) ∨
      ∃ Y, Y ⊆ T ∧ SmallSupport n j Y ∧ ChainIn Y c ∧ IsCycle c}
  intro k m hm hd α hα hz a ha hp B hB _ seen
  have descent : ∀ t : ℕ, 0 < t → ∀ D : ℕ, D = 2*k+(t+1) →
      ∀ T : Set E, SmoothProj n D T →
      (∃ z : Chain 2 E, ChainIn T z ∧ IsSmoothChain z ∧ IsCycle z ∧ α z ≠ 0) →
      ∀ c : Chain (2*(k+t)) E, ChainIn T c → IsSmoothChain c → IsCycle c →
      (∀ η, OffDiagonalTest T D (k+t) η → period η c = 0) →
      (∃ b, ChainIn T b ∧ boundary (2*k) b = cut k α t c) → c ∈ A T (k+t) := by
    intro t
    induction t with
    | zero => omega
    | succ r ih =>
      intro hr D hD T hT ht c hc hs hcy hper hprim
      by_cases h : r = 0
      · subst r
        by_contra outside
        obtain ⟨F, nonzero, kills⟩ := Submodule.exists_le_ker_of_notMem outside
        have vanish : ∀ e, ChainIn T e → F (boundary (2*(k+1)) e) = 0 := by
          intro e he
          exact kills (Submodule.subset_span (Or.inl ⟨e, he, rfl⟩))
        obtain ⟨Y, sub, small, y, inside, cyc, hy⟩ :=
          middle n D T hT k hD α hα ht c ⟨hc, hs, hcy, hper⟩ hprim F vanish nonzero
        exact hy (kills (Submodule.subset_span (Or.inr ⟨Y, sub, small, inside, cyc⟩)))
      obtain ⟨W, sub, hw, zw, u, hu, su, cu, pu, bu, e, he, eq⟩ :=
        restrict n D T hT k r (by omega) hD α hα ht c ⟨hc, hs, hcy, hper⟩ hprim
      have mem := ih (by omega) _ rfl W hw zw u hu su cu pu bu
      have incl : A W (k+r) ≤ A T (k+r) := by
        apply Submodule.span_le.mpr
        rintro v (⟨b, hb, eb⟩ | ⟨Y, ys, small, inside, cyc⟩)
        · exact Submodule.subset_span (Or.inl ⟨b, fun s hne x => sub (hb s hne x), eb⟩)
        · exact Submodule.subset_span (Or.inr ⟨Y, ys.trans sub, small, inside, cyc⟩)
      have diff : cap (k+r) α c - u ∈ A T (k+r) :=
        Submodule.subset_span (Or.inl ⟨e, he, eq⟩)
      apply reflect n D T hT (k+r) (by omega) (by omega) α hα ht c hc hs hcy
      simpa only [sub_add_cancel] using (A T (k+r)).add_mem diff (incl mem)
  have mem := descent m hm d hd X smooth hz a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2 hp
  by_contra none
  have kills : A X (k+m) ≤ LinearMap.ker B := by
    apply Submodule.span_le.mpr
    rintro v (⟨e, he, rfl⟩ | ⟨Y, ys, small, inside, cyc⟩)
    · exact hB e he
    · exact Classical.byContradiction fun ne => none ⟨Y, ys, small, v, inside, cyc, ne⟩
  exact seen (kills mem)

end OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1
