import OMAStatements.S_mo_275343
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_275343.main := by
  intro n hn A hA
  have h0 : ((Int.castRingHom (ZMod 2)).mapMatrix A).det = 0 := by
    rw [Matrix.exists_vecMul_eq_zero_iff.symm]
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h
      have := congrFun h ⟨0, hn⟩
      simp at this
    · ext j
      simp only [Matrix.vecMul, dotProduct, one_mul, Pi.zero_apply, RingHom.mapMatrix_apply,
        Matrix.map_apply, eq_intCast]
      rw [← Int.cast_sum]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (even_iff_two_dvd.1 (hA j))
  have h1 : (((Int.castRingHom (ZMod 2)).mapMatrix A).det) = ((A.det : ℤ) : ZMod 2) := by
    have := (RingHom.map_det (Int.castRingHom (ZMod 2)) A).symm; simpa using this
  rw [h1] at h0
  have h2 : (2:ℤ) ∣ A.det := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h0
  constructor <;> intro h <;> rw [h] at h2 <;> omega
