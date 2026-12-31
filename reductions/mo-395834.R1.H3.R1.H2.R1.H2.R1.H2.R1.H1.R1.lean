import OMAReductions.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-!
# Approximation by finite affine embeddings and globalization of their tame interior

For the folded-vessel problem of Nandakumar R, formalized by Vol Case.
Separates a pure approximation problem for arbitrary spatial embeddings
from exact ambient globalization of finite affine drawings. The former
is the classical topological approximation difficulty; no approximation
or 3D Schoenflies theorem is imported as an assumption-free result here.
Credit: @damred.
-/
namespace OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.S_mo_395834 Set Metric Topology

/-- The remaining pure topological approximation: arbitrary marked
embedded disks admit arbitrarily close faithful finite affine drawings.
No global extension to ambient space is requested. -/
def H1 : Prop :=
  ∀ (P : Blank) (g : C(P.region, Space)), Function.Injective g →
    ∀ d : ℝ, 0 < d → ∃ h : C(P.region, Space), Function.Injective h ∧
      (∀ p, dist (h p) (g p) < d) ∧ (∃ (n : ℕ) (Q : Fin n → Set Plane) (A : Fin n → Plane →ᵃ[ℝ] Space),
        P.region = ⋃ i, Q i ∧ (∀ i, IsClosed (Q i) ∧ Convex ℝ (Q i)) ∧
        ∀ i (p : P.region), p.val ∈ Q i → h p = A i p.val)

/-- Globalization for finite affine embedded drawings. Even the whole
closed disk can be put in one plane after an arbitrarily small
reparametrized interior crop. -/
def H2 : Prop :=
  ∀ (P : Blank) (g : C(P.region, Space)), Function.Injective g →
    (∃ (n : ℕ) (Q : Fin n → Set Plane) (A : Fin n → Plane →ᵃ[ℝ] Space),
        P.region = ⋃ i, Q i ∧ (∀ i, IsClosed (Q i) ∧ Convex ℝ (Q i)) ∧
        ∀ i (p : P.region), p.val ∈ Q i → g p = A i p.val) →
    ∀ d : ℝ, 0 < d → ∃ h : C(P.region, Space), Function.Injective h ∧
      (∀ p, dist (h p) (g p) < d) ∧
      ∃ E : Space ≃ₜ Space, ∀ p : P.region, ∃ u : Plane, E (h p) = flat u

theorem main : H1 → H2 → OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro approx globalize P f fi d dp
  obtain ⟨g, gi, near, fin⟩ := approx P f fi (d/2) (by linarith)
  obtain ⟨h, hi, close, E, exactPlane⟩ := globalize P g gi fin (d/2) (by linarith)
  refine ⟨h, hi, ?_, E, fun p _ => exactPlane p⟩
  intro p
  linarith [dist_triangle (h p) (g p) (f p), near p, close p]

end OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
