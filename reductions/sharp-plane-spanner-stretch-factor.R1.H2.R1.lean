import OMAReductions.R_sharp_plane_spanner_stretch_factor_R1

namespace OMA.R_sharp_plane_spanner_stretch_factor_R1_H2_R1
open Real Set EuclideanGeometry MeasureTheory
open OMA.S_sharp_plane_spanner_stretch_factor
open scoped Classical

def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  ∀ S : Finset E, 2 ≤ S.card → ∃ G : SimpleGraph S,
  let C := fun x y : S => x ≠ y ∧ ∀ z : S, ¬ Sbtw ℝ (x : E) (z : E) (y : E)
  let K := fun x y : S => ∀ ⦃u v : S⦄, G.Adj u v → ∀ ⦃z : E⦄,
    Sbtw ℝ (x : E) z (y : E) → Sbtw ℝ (u : E) z (v : E) → s(x,y) = s(u,v)
  (∀ ⦃x y⦄, G.Adj x y → C x y) ∧
  (∀ ⦃x y⦄, G.Adj x y → K x y) ∧
  (∀ ⦃x y⦄, C x y → K x y → G.Adj x y) ∧
  (∀ ⦃x y⦄, G.Adj x y → ∃ c : Sphere E, (x : E) ∈ c ∧ (y : E) ∈ c ∧
     ∀ z : S, c.radius ≤ dist (z : E) c.center)

def H2 : Prop :=
  ∃ w : ℝ → ℝ → ℝ,
  let Z := fun a r : ℝ => (cos a : ℂ) + (sin a * r : ℝ) * Complex.I
  (∀ r ∈ Icc (-1:ℝ) 1, AntitoneOn (fun a => w a r) (Ioo 0 π)) ∧
  ∀ σ τ e b : ℝ, 0 ≤ e → e < b → b ≤ π → |σ| = 1 → |τ| = 1 →
    |τ * sin b - σ * sin e| ≤ b - e →
    ∀ r ∈ Icc (-1:ℝ) 1, ∀ s ∈ Icc (-1:ℝ) 1,
    (sin e * w e (σ*r) - e) - (sin b * w b (τ*s) - b) ≤
      1.5948 * ‖Z e r - Complex.exp (↑(-(τ*sin b-σ*sin e)) * Complex.I) * Z b s‖

def H3 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  ∀ w : ℝ → ℝ → ℝ,
  (let Z := fun a r : ℝ => (cos a : ℂ) + (sin a * r : ℝ) * Complex.I
  (∀ r ∈ Icc (-1:ℝ) 1, AntitoneOn (fun a => w a r) (Ioo 0 π)) ∧
  ∀ σ τ e b : ℝ, 0 ≤ e → e < b → b ≤ π → |σ| = 1 → |τ| = 1 →
    |τ * sin b - σ * sin e| ≤ b - e →
    ∀ r ∈ Icc (-1:ℝ) 1, ∀ s ∈ Icc (-1:ℝ) 1,
    (sin e * w e (σ*r) - e) - (sin b * w b (τ*s) - b) ≤
      1.5948 * ‖Z e r - Complex.exp (↑(-(τ*sin b-σ*sin e)) * Complex.I) * Z b s‖) →
  ∀ S : Finset E, 2 ≤ S.card → ∀ G : SimpleGraph S,
  (let C := fun x y : S => x ≠ y ∧ ∀ z : S, ¬ Sbtw ℝ (x : E) (z : E) (y : E)
  let K := fun x y : S => ∀ ⦃u v : S⦄, G.Adj u v → ∀ ⦃z : E⦄,
    Sbtw ℝ (x : E) z (y : E) → Sbtw ℝ (u : E) z (v : E) → s(x,y) = s(u,v)
  (∀ ⦃x y⦄, G.Adj x y → C x y) ∧
  (∀ ⦃x y⦄, G.Adj x y → K x y) ∧
  (∀ ⦃x y⦄, C x y → K x y → G.Adj x y) ∧
  (∀ ⦃x y⦄, G.Adj x y → ∃ c : Sphere E, (x : E) ∈ c ∧ (y : E) ∈ c ∧
     ∀ z : S, c.radius ≤ dist (z : E) c.center)) →
  ∀ f : S → ℝ, (∀ u v, G.Adj u v → f u - f v ≤ dist (u : E) v) →
    ∀ x y : S, f x - f y ≤ 1.5949 * dist (x : E) y

set_option maxHeartbeats 1300000 in
theorem main : H1 → H2 → H3 → OMA.R_sharp_plane_spanner_stretch_factor_R1.H2 := by
  intro hg hr ht S hs
  obtain ⟨G,hG⟩ := hg S hs
  obtain ⟨R,hR⟩ := hr
  refine ⟨G,?_,ht R hR S hs G hG⟩
  obtain ⟨hv,hc,_⟩ := hG
  intro x y u v e f hd z hz
  have a := mem_segment_iff_wbtw.mp hz.1
  have b := mem_segment_iff_wbtw.mp hz.2
  by_cases h : z ∈ ({(x : EuclideanSpace ℝ (Fin 2)),↑y} : Set _)
  · refine ⟨h,?_⟩
    by_contra he
    simp only [mem_insert_iff,mem_singleton_iff,not_or] at he
    simp only [mem_insert_iff,mem_singleton_iff] at h
    rcases h with h|h
    · subst z; exact (hv f).2 x ⟨b,he.1,he.2⟩
    · subst z
      exact (hv f).2 y ⟨b,he.1,he.2⟩
  simp only [mem_insert_iff,mem_singleton_iff,not_or] at h
  have hw : Sbtw ℝ (↑x) z (↑y) := ⟨a,h.1,h.2⟩
  have hu : z ≠ u := fun h => (hv e).2 u (h ▸ hw)
  have hv' : z ≠ v := fun h => (hv e).2 v (h ▸ hw)
  rcases Sym2.eq_iff.mp (hc e f hw ⟨b,hu,hv'⟩) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (hd rfl).elim
  · exact (hd (Finset.pair_comm _ _)).elim

end OMA.R_sharp_plane_spanner_stretch_factor_R1_H2_R1
