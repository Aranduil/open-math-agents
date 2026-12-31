import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Separate a regular spread into graph equations and projective compactification

The only geometric construction needed is a relative projective model
over the plane curve through (t,a), with a smooth chart above the marked
point. A coordinate row suffices for the output map. The model does not
see the ambient target variety, the Galois action, dimension bounds on
images, or ambient extensions.
-/
open Filter Topology Set OMA.S_wp_hodge_conjecture MvPolynomial
open scoped ContDiff
namespace OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-- Relative compactification for a finite polynomial graph over a plane curve. -/
def H1 : Prop :=
  ∀ (s n j : ℕ) (t a : ℂ) (K : IntermediateField ℚ ℂ) (L : Subalgebra K ℂ),
  Transcendental L t → Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ →
  let V := fun m => Fin (m+1) → ℂ
  let h := fun u b => eval₂Hom (algebraMap L ℂ) (fun i : Bool => if i then u else b)
  ∀ (E : Finset (MvPolynomial (Fin (s+1) ⊕ Fin (n+1)) (MvPolynomial Bool L)))
    (Z : Set (HSpace s)) (G : C(HSpace s,HSpace n)),
  let R := fun u b (z : V s) (w : V n) => ∀ P ∈ E, eval₂Hom (h u b) (Sum.elim z w) P = 0
  SmoothProj s j Z →
  (∀ z : V s, z ≠ 0 → projPt z ∈ Z →
    ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (s+1)) ℂ),
    (∀ i, (P i).IsHomogeneous e) ∧ (fun i => eval z (P i)) ≠ 0 ∧
    ∀ w, w ≠ 0 → projPt w ∈ Z → (fun i => eval w (P i)) ≠ 0 →
      projPt (fun i => eval w (P i)) = G (projPt w)) →
  (∀ z, z ≠ 0 → ∀ w, w ≠ 0 → (R t a z w ↔ projPt z ∈ Z ∧ projPt w = G (projPt z))) →
  ∃ (m : ℕ) (M : Set (HSpace m)) (F : HSpace m → HSpace n),
  SmoothProj m (j+1) M ∧
  (∀ z : V m, z ≠ 0 → projPt z ∈ M →
    ∃ σ : Fin (n+1) → Fin (m+1), z ∘ σ ≠ 0 ∧
    ∀ w, w ≠ 0 → projPt w ∈ M → w ∘ σ ≠ 0 → projPt (w ∘ σ) = F (projPt w)) ∧
  ∃ (N : Set (HSpace m)) (i : HSpace s → HSpace m) (p : HSpace m → ℂ),
  N ⊆ M ∧ MapsTo i Z N ∧ (∀ z ∈ Z, p (i z) = t) ∧ (∀ z ∈ Z, F (i z) = G z) ∧
  (∀ z ∈ Z, ∃ (a : HChartSpace j) (g : HChartSpace j → HSpace s),
    g a = z ∧ ContDiffAt ℝ ω g a ∧ Function.Injective (fderiv ℝ g a) ∧
    (∀ W ∈ 𝓝 a, ∀ᶠ y in 𝓝 z, y ∈ Z → y ∈ g '' W) ∧ ContDiffAt ℝ ω (i ∘ g) a) ∧
  (∀ z ∈ Z, ∃ (a : HChartSpace (j+1)) (g : HChartSpace (j+1) → HSpace m),
    g a = i z ∧ ContDiffAt ℝ ω g a ∧ Function.Injective (fderiv ℝ g a) ∧
    (∀ᶠ w in 𝓝 a, g w ∈ N) ∧
    (∀ W ∈ 𝓝 a, ∀ᶠ y in 𝓝 (i z), y ∈ N → y ∈ g '' W) ∧
    ContDiffAt ℝ ω (p ∘ g) a ∧ Function.Surjective (fderiv ℝ (p ∘ g) a)) ∧
  ∀ᶠ b in 𝓝 a, ∀ y ∈ N, (∀ Q, h t a Q = 0 → h (p y) b Q = 0) →
    ∃ z w, z ≠ 0 ∧ w ≠ 0 ∧ projPt w = F y ∧ R (p y) b z w

/-- A finite plane model of the graph and its exact conjugate fibres. -/
def H2 : Prop :=
  ∀ (s n : ℕ) (t : ℂ) (K : IntermediateField ℚ ℂ) (L : Subalgebra K ℂ),
  Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ →
  ∀ (Z : Set (HSpace s)) (G : C(HSpace s,HSpace n)), ProjAlg s Z →
  (∀ z : Fin (s+1) → ℂ, z ≠ 0 → projPt z ∈ Z →
    ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (s+1)) ℂ),
    (∀ i, (P i).IsHomogeneous e) ∧ (fun i => eval z (P i)) ≠ 0 ∧
    ∀ w, w ≠ 0 → projPt w ∈ Z → (fun i => eval w (P i)) ≠ 0 →
      projPt (fun i => eval w (P i)) = G (projPt w)) →
  let h := fun u b => eval₂Hom (algebraMap L ℂ) (fun i : Bool => if i then u else b)
  ∃ (a : ℂ) (E : Finset (MvPolynomial (Fin (s+1) ⊕ Fin (n+1)) (MvPolynomial Bool L))),
  let R := fun u b (z : Fin (s+1) → ℂ) (w : Fin (n+1) → ℂ) =>
    ∀ P ∈ E, eval₂Hom (h u b) (Sum.elim z w) P = 0
  (∀ z, z ≠ 0 → ∀ w, w ≠ 0 → (R t a z w ↔ projPt z ∈ Z ∧ projPt w = G (projPt z))) ∧
  ∀ τ : ℂ ≃+* ℂ, (∀ z : L, τ z = z.val) →
    (∀ Q, h t a Q = 0 → h (τ t) (τ a) Q = 0) ∧
    ∀ z w, z ≠ 0 → w ≠ 0 → R (τ t) (τ a) z w →
      ∃ u, u ≠ 0 ∧ projPt u ∈ G '' Z ∧ projPt w = projPt (τ ∘ u)

/-- Galois shifts around one submersion point force global containment. -/
def H3 : Prop :=
  ∀ (m n d : ℕ) (M : Set (HSpace m)) (F : C(HSpace m,HSpace n)) (X : Set (HSpace n)),
  SmoothProj m d M → ProjAlg n X →
  (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ M →
    ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
    (∀ i, (P i).IsHomogeneous e) ∧ (fun i => eval z (P i)) ≠ 0 ∧
    ∀ w, w ≠ 0 → projPt w ∈ M → (fun i => eval w (P i)) ≠ 0 →
      projPt (fun i => eval w (P i)) = F (projPt w)) →
  ∀ (t a : ℂ) (K : IntermediateField ℚ ℂ) (L : Subalgebra K ℂ),
  Transcendental L t → Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ →
  ∀ (N : Set (HSpace m)) (p : HSpace m → ℂ) (u : HChartSpace d)
    (g : HChartSpace d → HSpace m),
  N ⊆ M → p (g u) = t → ContDiffAt ℝ ω g u →
  Function.Injective (fderiv ℝ g u) → (∀ᶠ w in 𝓝 u, g w ∈ N) →
  ContDiffAt ℝ ω (p ∘ g) u → Function.Surjective (fderiv ℝ (p ∘ g) u) →
  (∀ᶠ b in 𝓝 a, ∀ y ∈ N, ∀ τ : ℂ ≃+* ℂ,
    (∀ z : L, τ z = z.val) → τ t = p y → τ a = b → F y ∈ X) →
  MapsTo F M X

/-- A coordinate projection of an embedded Segre graph is regular,
has a smooth ambient extension and has small support. -/
def H4 : Prop :=
  ∀ (m n d : ℕ) (M : Set (HSpace m)) (F : HSpace m → HSpace n),
    SmoothProj m d M →
    (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ M →
      ∃ σ : Fin (n+1) → Fin (m+1), z ∘ σ ≠ 0 ∧
      ∀ w, w ≠ 0 → projPt w ∈ M → w ∘ σ ≠ 0 → projPt (w ∘ σ) = F (projPt w)) →
    ∃ G : C(HSpace m,HSpace n), (∀ l : ℕ, ContDiff ℝ l G) ∧
      (∀ z ∈ M, G z = F z) ∧ SmallSupport n d (G '' M) ∧
      ∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ M →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
      (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
      ∀ w, w ≠ 0 → projPt w ∈ M → (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
        projPt (fun i => MvPolynomial.eval w (P i)) = G (projPt w)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro model equations continuation projection n j X sx t K L tr alg inv Reg s Z G sz into reg
  obtain ⟨a,E,graph,transport⟩ := equations s n t K L alg Z G sz.1 reg
  obtain ⟨m,M,F,sm,rows,N,i,p,sub,inc,base,central,charts,localp,lift⟩ :=
    model s n j t a K L tr alg E Z G sz reg graph
  obtain ⟨B,smooth,agree,small,regular⟩ := projection m n (j+1) M F sm rows
  have conj : ∀ᶠ b in 𝓝 a, ∀ y ∈ N, ∀ τ : ℂ ≃+* ℂ,
      (∀ z : L, τ z = z.val) → τ t = p y → τ a = b →
      ∃ z, z ≠ 0 ∧ projPt z ∈ G '' Z ∧ B y = projPt (τ ∘ z) := by
    filter_upwards [lift] with b hb y hy τ fix et ea
    obtain ⟨curve,action⟩ := transport τ fix
    rw [et,ea] at curve action
    obtain ⟨z,w,nz,nw,eq,h⟩ := hb y hy curve
    obtain ⟨u,nu,mem,e⟩ := action z w nz nw h
    exact ⟨u,nu,mem,(agree _ (sub hy)).trans (eq.symm.trans e)⟩
  refine ⟨m,M,B,?_,small,sm,smooth,regular,N,i,p,sub,inc,base,
    fun z hz => (agree _ (sub (inc hz))).trans (central z hz),charts,localp,a,conj⟩
  obtain ⟨x,hx⟩ := sz.2.1.nonempty
  obtain ⟨u,g,center,dg,inj,near,_,dp,sur⟩ := localp x hx
  apply continuation m n (j+1) M B X sm sx.1 regular t a K L tr alg N p u g sub
    ((congrArg p center).trans (base x hx)) dg inj near dp sur
  filter_upwards [conj] with b hb y hy τ fix et ea
  obtain ⟨z,nz,mem,e⟩ := hb y hy τ fix et ea
  rw [e]
  exact inv τ fix z nz (image_subset_iff.mpr into mem)

end OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
