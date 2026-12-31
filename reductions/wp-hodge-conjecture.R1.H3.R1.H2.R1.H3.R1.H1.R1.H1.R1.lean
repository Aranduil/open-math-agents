import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R1_H3_R1_H1_R1

/-!
# Geometric leakage in the adaptive mesh challenge

At each history one may work before choosing the finite net or a
modulus. Test weak approximation up to local boundaries against any finite
family of bounded Lipschitz product probes. The approximants
may have real coefficients. Each atom takes a value at its basepoint
and one finite difference per remaining slot. Only bases away from
admissible moves cost anything, and the cost of such an atom is weighted
by the product of its edge lengths. Thus even diverging coefficient
mass on the exceptional atoms is allowed.

H1 is the open geometric input. H2 is a compact metric interpolation
principle, converting these weak certificates to exact rational span.
H3 handles the distinction between rational span and integral lifts
at composite moduli. Only finitely many possible sets of first vertices
occur on a given net, so a single cofinal sequence works at every history.

Credit: @Hennyrick (statement), @AnilAlapati and @jimmyvosika (upper
range), @William7743 (finite mesh), @drdedge (adaptive strategies).
-/

open OMA.S_wp_hodge_conjecture Filter

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, d ≤ 2*k → k+2 ≤ d →
  ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω, OffDiagonalTest X d k ω → period ω c = 0) →
  let E := HSpace n
  let j := 2*k
  let U := Fin (k+1) → Fin (n+1) → ℂ
  let V : Chain j E →ₗ[ℚ] ((Fin (j+1) → E) →₀ ℚ) :=
  Finsupp.linearCombination ℚ (fun σ => Finsupp.single
  (fun i : Fin (j+1) => σ (_root_.stdSimplex.vertex i)) (1 : ℚ))
  ∃ (m s : ℕ) (P : Fin s → Fin m → Fin (k+1) × Fin (n+1))
  (v : U) (B : ℝ),
  let Q := fun (w : Fin s → ℂ) (A : U) =>
  ∑ i, w i * ∏ l, A (P i l).1 (P i l).2
  let test := fun (x : E) (A : U) =>
  fun row col => A row col - ∑ h, A row h * x (h,col)
  ∀ ε > (0:ℝ), ∀ F : Finset U,
  ∀ η > (0:ℝ), ∃ δ > (0:ℝ), δ ≤ ε/8 ∧
  ∀ u : Chain j E, ChainIn X u → IsCycle u →
  (∃ e, ChainIn X e ∧ boundary j e = c - u) →
  (∀ σ, u σ ≠ 0 → ∀ x y, dist (σ x) (σ y) < δ) →
  ∃ W : Finset (Fin s → ℂ) → Prop, W ∅ ∧
  ∀ T, W T →
  (∃ w : Fin s → ℂ, ‖w‖ ≤ B ∧ Q w v = 1 ∧
  ∀ r ∈ T, ‖∑ i, w i * r i‖ < η) ∧
  (T.card < s →
    let good := fun y : E => ∀ A ∈ F, W (insert
      (fun i => ∏ l, test y A (P i l).1 (P i l).2) T)
    ∀ L > (0:ℝ), ∀ G : Finset (Fin (j+1) → E → ℝ), ∀ ζ > (0:ℝ),
    ∃ (N : ℕ) (a : Fin N → ℝ) (x : Fin N → Fin (j+1) → E)
      (bad : Finset (Fin N)) (M : ℕ) (b : Fin M → ℝ) (t : Fin M → Fin (j+2) → E),
      (∀ r i, x r i ∈ X) ∧
      (∀ r, r ∉ bad → ∀ y ∈ X, dist y (x r 0) < 2*δ → good y) ∧
      (∑ r ∈ bad, |a r| * ∏ i : Fin j, dist (x r i.succ) (x r 0)) < ζ ∧
      (∀ r, (∀ i, t r i ∈ X) ∧ ∀ i l, dist (t r i) (t r l) < ε/2) ∧
      ∀ f ∈ G, (∀ i, (∀ y ∈ X, |f i y| ≤ 1) ∧
        ∀ y ∈ X, ∀ z ∈ X, |f i y - f i z| ≤ L * dist y z) →
        |(∑ z ∈ (V u).support, (V u z : ℝ) * ∏ i, f i (z i)) -
         (∑ r, b r * ∑ i : Fin (j+2), (-1 : ℝ)^i.val *
           ∏ l, f l (t r (i.succAbove l))) -
         (∑ r, a r * f 0 (x r 0) * ∏ i : Fin j,
           (f i.succ (x r i.succ) - f i.succ (x r 0)))| < ζ)

def H2 : Prop :=
  ∀ (E : Type) [MetricSpace E] (j : ℕ) (X : Set E), IsCompact X →
  ∀ (ε δ : ℝ), 0 < δ → δ ≤ ε/8 →
  ∀ (v : (Fin (j+1) → E) →₀ ℚ) (good : E → Prop),
  (∀ L > (0:ℝ), ∀ G : Finset (Fin (j+1) → E → ℝ), ∀ ζ > (0:ℝ),
    ∃ (N : ℕ) (a : Fin N → ℝ) (x : Fin N → Fin (j+1) → E)
      (bad : Finset (Fin N)) (M : ℕ) (b : Fin M → ℝ) (t : Fin M → Fin (j+2) → E),
      (∀ r i, x r i ∈ X) ∧
      (∀ r, r ∉ bad → ∀ y ∈ X, dist y (x r 0) < 2*δ → good y) ∧
      (∑ r ∈ bad, |a r| * ∏ i : Fin j, dist (x r i.succ) (x r 0)) < ζ ∧
      (∀ r, (∀ i, t r i ∈ X) ∧ ∀ i l, dist (t r i) (t r l) < ε/2) ∧
      ∀ f ∈ G, (∀ i, (∀ y ∈ X, |f i y| ≤ 1) ∧
        ∀ y ∈ X, ∀ z ∈ X, |f i y - f i z| ≤ L * dist y z) →
        |(∑ z ∈ v.support, (v z : ℝ) * ∏ i, f i (z i)) -
         (∑ r, b r * ∑ i : Fin (j+2), (-1 : ℝ)^i.val *
           ∏ l, f l (t r (i.succAbove l))) -
         (∑ r, a r * f 0 (x r 0) * ∏ i : Fin j,
           (f i.succ (x r i.succ) - f i.succ (x r 0)))| < ζ) →
  ∀ S : Finset E, (∀ y ∈ S, y ∈ X) →
  (∀ y ∈ X, ∃ z ∈ S, dist y z < δ) → (∀ z ∈ v.support, ∀ i, z i ∈ S) →
  let D := fun t : Fin (j+2) → E => ∑ i : Fin (j+2),
    ((-1 : ℚ)^i.val) • Finsupp.single (t ∘ i.succAbove) (1 : ℚ)
  v ∈ Submodule.span ℚ
    ((D '' {t | (∀ i, t i ∈ S) ∧ ∀ i l, dist (t i) (t l) < ε}) ∪
     ((fun z : Fin (j+1) → E => Finsupp.single z (1 : ℚ)) ''
      {z | z 0 ∈ S ∧ good (z 0)}))

def H3 : Prop :=
  ∀ (Z : Type) (v : Z →₀ ℚ) (E : Set (Z →₀ ℚ)), v ∈ Submodule.span ℚ E →
  ∀ᶠ n : ℕ in atTop, ∀ g : Z → Fin (n.factorial+1),
  let zero := fun t : Z →₀ ℚ =>
    ∃ b : Z → ℤ, (∀ z, (↑(n.factorial+1 : ℕ) : ℤ) ∣ b z - (g z).val) ∧
      ∑ z ∈ t.support, t z * (b z : ℚ) = 0
  (∀ t ∈ E, zero t) → zero v

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
  classical
  intro weak interpolate arithmetic n d X hx k h1 h2 c hc hs hy ho V D
  obtain ⟨m,s,P,v,B,hg⟩ := weak n d X hx k h1 h2 c hc hs hy ho
  refine ⟨m,s,P,v,B,?_⟩
  intro Q test ε hε F η hη
  obtain ⟨δ,hδ,le,play⟩ := hg ε hε F η hη
  refine ⟨δ,hδ,by linarith,?_⟩
  intro u hu cy eq diam S sub net vertices
  obtain ⟨W,start,move⟩ := play u hu cy eq diam
  have vs : ∀ z ∈ (V u).support, ∀ i, z i ∈ S := by
    intro z hz i
    by_contra bad
    apply Finsupp.mem_support_iff.mp hz
    dsimp [V]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro σ hσ
    have ne : (fun a : Fin (2*k+1) => σ (_root_.stdSimplex.vertex a)) ≠ z := by
      intro he
      exact bad (he ▸ vertices σ (Finsupp.mem_support_iff.mp hσ) i)
    simp [ne]
  let rows := fun A : Set (HSpace n) =>
    (D '' {t | (∀ i, t i ∈ S) ∧ ∀ i l, dist (t i) (t l) < ε}) ∪
    ((fun z : Fin (2*k+1) → HSpace n => Finsupp.single z (1 : ℚ)) '' {z | z 0 ∈ A})
  let U := {A : Set (HSpace n) | A ⊆ ↑S ∧ V u ∈ Submodule.span ℚ (rows A)}
  have fin : U.Finite := S.finite_toSet.finite_subsets.subset (fun _ h => h.1)
  have ev := fin.eventually_all.mpr
    (fun A ha => arithmetic _ (V u) (rows A) ha.2)
  apply Filter.frequently_atTop.mpr
  intro l
  obtain ⟨r,rule⟩ := Filter.eventually_atTop.mp ev
  let j := max l r
  refine ⟨j.factorial,(le_max_left l r).trans (Nat.self_le_factorial j),W,start,?_⟩
  intro T hT
  refine ⟨(move T hT).1,?_⟩
  intro card g zero hv hd
  let good := fun y : HSpace n => ∀ A ∈ F, W (insert
    (fun i => ∏ a, test y A (P i a).1 (P i a).2) T)
  let A := {y | y ∈ S ∧ good y}
  have ok : A ∈ U := by
    refine ⟨fun _ h => h.1,?_⟩
    exact interpolate _ (2*k) X
      (OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R1.projective_compact hx.1)
      ε δ hδ le (V u) good ((move T hT).2 card) S sub net vs
  by_contra fail
  apply hv
  apply rule j (le_max_right l r) A ok g
  rintro _ (⟨t,⟨a,b⟩,rfl⟩ | ⟨z,hz,rfl⟩)
  · exact hd t a b
  · have gz : (g z).val = 0 := by
      by_contra ne
      exact fail ⟨z,ne,hz.1,hz.2⟩
    exact ⟨fun y => (g y).val, fun y => by simp, by simp [gz]⟩

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
