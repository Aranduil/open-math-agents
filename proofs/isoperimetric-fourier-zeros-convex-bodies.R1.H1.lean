import OMAReductions.R_isoperimetric_fourier_zeros_convex_bodies_R1
import Mathlib

-- Credit: @jmillertasirio
/- Orthogonal maps preserve the Fourier transform when the domain and
frequency are transformed together. Their zero sets therefore correspond. -/

open OMA.S_isoperimetric_fourier_zeros_convex_bodies MeasureTheory

theorem OMA.solution : OMA.R_isoperimetric_fourier_zeros_convex_bodies_R1.H1 := by
  intro Ω _ _ _ _ _ h
  obtain ⟨U, rfl⟩ := h
  have transform (ξ : EuclideanSpace ℝ (Fin 2)) :
      chiHat (U '' P12) (U ξ) = chiHat P12 ξ := by
    unfold chiHat
    rw [U.measurePreserving.setIntegral_image_emb
      U.toHomeomorph.measurableEmbedding]
    simp only [U.inner_map_map]
  have zeros : zeroSet (U '' P12) = U '' zeroSet P12 := by
    ext x
    obtain ⟨ξ, rfl⟩ := U.surjective x
    constructor
    · intro hx
      exact ⟨ξ, (transform ξ).symm.trans hx, rfl⟩
    · rintro ⟨y, hy, he⟩
      obtain rfl := U.injective he
      exact (transform y).trans hy
  apply le_of_eq
  unfold kappa
  rw [zeros]
  simpa only [map_zero] using
    (Metric.infDist_image (x := 0) (t := zeroSet P12) U.isometry)
