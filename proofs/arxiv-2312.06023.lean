import OMAStatements.S_arxiv_2312_06023
import Mathlib
open OMA.S_arxiv_2312_06023 MeasureTheory
open scoped ComplexConjugate
 theorem OMA.solution : type_of% @OMA.S_arxiv_2312_06023.main := by
  intro X n m B hc hs hv x k i j hk
  rcases hk with hk | hk
  · exact hv x k i j hk
  · have hz := hv x (-k) j i (by omega)
    have he (t : Fiber) : conj (B x t j i) = -B x t i j := by
      simpa using congrArg (fun A => A i j) (hs x t)
    have hf (t : Fiber) : fourier (-k) t * B x t i j =
        -conj (fourier k t * B x t j i) := by
      simp [map_mul, fourier_neg, he]
    unfold coefficient fourierCoeff at hz ⊢
    simp only [neg_neg, smul_eq_mul] at hz ⊢
    simp_rw [hf]
    rw [integral_neg, integral_conj, hz]
    simp
