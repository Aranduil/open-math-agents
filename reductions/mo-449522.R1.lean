import OMAStatements.S_mo_449522

namespace OMA.Mo449522

open OMA.S_mo_449522
open Set

/-- A nonzero unobstructed direction gives an escape with zero reflections. -/
theorem escape_of_ray {m : ℕ} {a b : Fin m → Plane} {p v : Plane} (hv : v ≠ 0)
    (clear : ∀ t : ℝ, 0 < t → ∀ i, p + t • v ∉ openSegment ℝ (a i) (b i)) :
    Escapes a b p := by
  have hn := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  refine ⟨0, fun _ => p, fun _ => u, Fin.elim0, Fin.elim0, rfl, hu, fun j => j.elim0, ?_⟩
  intro t ht i
  change p + t • (‖v‖⁻¹ • v) ∉ openSegment ℝ (a i) (b i)
  rw [smul_smul]
  exact clear _ (mul_pos ht (inv_pos.mpr hn)) i

end OMA.Mo449522

namespace OMA.R_mo_449522_R1

open OMA.S_mo_449522 Set

/-- Parallel mirrors admit a direct escaping ray from any source. -/
def H1 : Prop :=
  ∀ (m : ℕ) (a b : Fin m → Plane) (p : Plane),
    (∃ u : Plane, u ≠ 0 ∧ ∀ i, ∃ s : ℝ, b i - a i = s • u) →
    Escapes a b p

/-- From a point outside at most two mirrors, a direct ray escapes. -/
def H2 : Prop :=
  ∀ (m : ℕ) (a b : Fin m → Plane) (p : Plane),
    m ≤ 2 → (∀ i, p ∉ segment ℝ (a i) (b i)) → Escapes a b p

/-- A source outside the interior of the endpoint hull can escape directly. -/
def H3 : Prop :=
  ∀ (m : ℕ) (a b : Fin m → Plane) (p : Plane),
    p ∉ interior (convexHull ℝ (range a ∪ range b)) → Escapes a b p

/-- The remaining case has at least three mirrors and an interior source,
and their directions are not all parallel. -/
def H4 : Prop :=
  ∀ (m : ℕ) (a b : Fin m → Plane), 2 < m →
    (∀ i, a i ≠ b i) →
    (∀ i j, i ≠ j → Disjoint (segment ℝ (a i) (b i)) (segment ℝ (a j) (b j))) →
    (¬ ∃ u : Plane, u ≠ 0 ∧ ∀ i, ∃ s : ℝ, b i - a i = s • u) →
    ∀ p : Plane, p ∈ interior (convexHull ℝ (range a ∪ range b)) →
      (∀ i, p ∉ segment ℝ (a i) (b i)) → Escapes a b p

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_449522.main := by
  intro parallel two exterior remaining m a b hne hdisj p hp
  by_cases hm : m ≤ 2
  · exact two m a b p hm hp
  by_cases outside : p ∉ interior (convexHull ℝ (range a ∪ range b))
  · exact exterior m a b p outside
  by_cases hpar : ∃ u : Plane, u ≠ 0 ∧ ∀ i, ∃ s : ℝ, b i - a i = s • u
  · exact parallel m a b p hpar
  · exact remaining m a b (lt_of_not_ge hm) hne hdisj hpar p (not_not.mp outside) hp

end OMA.R_mo_449522_R1
