import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R2_H1_R1
import Mathlib

-- Credit: @drdedge. Root by @Hennyrick. Coordinate probes by @William7743.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404884
/-!
# A homological Sperner criterion for Hodge probes

Each cochain is a color. A vertex bears one color it detects.
It suffices to fill the color simplex by chains over ZMod 2. The chains
may fold and cancel. No lower bounds on frequencies of any color are
imposed. Determinants are tested only inside individual top faces.
Different faces may use unrelated lifts and have arbitrarily large
cross determinants.

H1 is the geometric filling problem. H2 is the chain version of
Sperner's lemma. The color pushforward is the identity on the top
chain. A colorful face therefore exists. Sampling that face gives
a common cloud with zero bad tuples and a density bound independent
of the requested failure rate.
-/
open OMA.S_wp_hodge_conjecture MvPolynomial
open scoped Classical
namespace OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R2_H1_R1_H1_R1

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
  ∃ (e r : ℕ) (p : Fin r → MvPolynomial (Fin (j+2)) ℂ), 0 < r ∧
    LinearIndependent ℂ p ∧ (∀ i, (p i).IsHomogeneous e) ∧
    ∀ G : Finset {g : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ //
      ∀ a, IsCycle a → g a = 0},
    G.Nonempty → ∀ δ : ℝ, 0 < δ →
    ∃ (m : ℕ) (z : Fin m → Fin (n+1) → ℂ) (g : Fin m → ↥G)
      (C : Finset ↥G → Finset (Finset (Fin m))),
    (∀ i, ‖z i‖ = 1 ∧ ∃ s : Simplex (2*k) (HSpace n),
      s (_root_.stdSimplex.vertex 0) = projPt (z i) ∧
      (∀ t, s t ∈ X ∧ dist (s t) (projPt (z i)) < δ) ∧
      φ (Finsupp.single s 1) ≠ (g i).val.val (Finsupp.single s 1)) ∧
    C ∅ = {∅} ∧
    (∀ A, ∀ F ∈ C A, F.card = A.card ∧ F.image g ⊆ A) ∧
    (∀ A, ∀ w : Finset (Fin m) → ZMod 2,
      (∑ F ∈ C A, ∑ i ∈ F, w (F.erase i)) =
        ∑ a ∈ A, ∑ F ∈ C (A.erase a), w F) ∧
    ∀ F ∈ C Finset.univ, ∀ b : Fin r → Fin m, (∀ t, b t ∈ F) →
      ∀ u : Fin (j+2) ↪ Fin (n+1),
      ‖(Matrix.of fun i l => eval (z (b i) ∘ u) (p l)).det‖ < δ

def H2 : Prop :=
  ∀ (U V : Type) [Fintype U] [DecidableEq U] [DecidableEq V]
    (g : V → U) (C : Finset U → Finset (Finset V)),
    C ∅ = {∅} →
    (∀ A, ∀ F ∈ C A, F.card = A.card ∧ F.image g ⊆ A) →
    (∀ A, ∀ w : Finset V → ZMod 2,
      (∑ F ∈ C A, ∑ i ∈ F, w (F.erase i)) =
        ∑ a ∈ A, ∑ F ∈ C (A.erase a), w F) →
    ∃ F ∈ C Finset.univ, F.image g = Finset.univ

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R2_H1_R1.H1 := by
  intro build sperner n d X sx k j hk kj jd jk jn c hc sc zc pc old φ cl nz
  obtain ⟨e,r,p,hr,li,hom,test⟩ := build n d X sx k j hk kj jd jk jn c hc sc zc pc old φ cl nz
  refine ⟨e,r,p,hr,li,hom,?_⟩
  intro G δ hd
  let I := {f : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ // ∀ a, IsCycle a → f a = 0}
  let f₀ : I := ⟨0, fun _ _ => rfl⟩
  let H : Finset I := insert f₀ G
  have hp : H.Nonempty := Finset.insert_nonempty _ _
  obtain ⟨m,z,g,C,hit,start,faces,bd,thin⟩ := test H hp δ hd
  obtain ⟨F,hF,all⟩ := sperner _ _ g C start faces bd
  have pick (h : ↥H) := Finset.mem_image.mp (show h ∈ F.image g from all.symm ▸ Finset.mem_univ h)
  choose v hv he using pick
  let E := Fintype.equivFin ↥H
  let N := Fintype.card ↥H
  have pos : 0 < N := by simpa [N] using Finset.card_pos.mpr hp
  let incl (f : ↥G) : ↥H := ⟨f.val,Finset.mem_insert_of_mem f.property⟩
  refine ⟨N,pos,fun _ => ⟨N,fun i => z (v (E.symm i)),fun f => {E (incl f)},pos,?_,?_,?_⟩⟩
  · intro f
    simp
  · intro f b hb
    obtain rfl := Finset.mem_singleton.mp hb
    simp only [E.symm_apply_apply]
    have h := hit (v (incl f))
    rw [he] at h
    exact h
  · intro u
    rw [Finset.filter_eq_empty_iff.mpr (by
      intro b _
      exact not_le.mpr (thin F hF (fun i => v (E.symm (b i))) (fun _ => hv _) u))]
    simpa using pow_pos pos r

end OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R2_H1_R1_H1_R1
