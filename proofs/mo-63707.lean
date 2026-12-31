import OMAStatements.S_mo_63707
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_63707.main := by
  intro d g P H f h hg hP hPj hH hf hh
  refine ⟨⟨hP, fun j hj => ?_⟩, fun j hj => ?_, fun m hm => ?_⟩
  · by_contra hc
    have h1 := hPj j hj
    have h2 : (j-1)*(j-2) ≤ (d+2)*(d+1) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  · obtain ⟨k, hk, hk2⟩ := hH j hj
    nlinarith
  · have a := hf m hm
    have b := hh m hm
    have c := hf (m+1) (by omega)
    refine ⟨by omega, ?_⟩
    have : (m+1)*(2*g-2) = m*(2*g-2) + (2*g-2) := by ring
    omega
