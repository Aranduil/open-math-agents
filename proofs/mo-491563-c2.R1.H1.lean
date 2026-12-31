import OMAReductions.R_mo_491563_c2_R1
import Mathlib

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

namespace OMA.P_mo_491563_c2_R1_H1

open OMA.S_mo_491563_c2

private def witnessPrime : ℕ → ℕ
  | 2 => 3
  | 3 => 7
  | 4 => 19
  | 5 => 3
  | 6 => 3
  | 7 => 3
  | 8 => 41
  | 9 => 43
  | 10 => 7
  | 11 => 3
  | 12 => 113
  | 13 => 73
  | 14 => 3
  | _ => 2

private theorem not_pow_of_prime_dvd_not_sq_dvd {t p b e : ℕ}
    (hp : Nat.Prime p) (hdvd : p ∣ t) (hndvd : ¬ p ^ 2 ∣ t) (he : 1 < e) :
    t ≠ b ^ e := by
  intro h
  rw [h] at hdvd hndvd
  have hpb : p ∣ b := hp.dvd_of_dvd_pow hdvd
  have hp2b2 : p ^ 2 ∣ b ^ 2 := pow_dvd_pow_of_dvd hpb 2
  have hb2be : b ^ 2 ∣ b ^ e := pow_dvd_pow b (by omega : 2 ≤ e)
  exact hndvd (dvd_trans hp2b2 hb2be)

private theorem witness_ok :
    ∀ n ∈ Finset.Icc 2 14,
      Nat.Prime (witnessPrime n) ∧
      witnessPrime n ∣ centralTrinomial n ∧
      ¬ (witnessPrime n) ^ 2 ∣ centralTrinomial n := by
  decide +kernel

end OMA.P_mo_491563_c2_R1_H1

theorem OMA.solution : OMA.R_mo_491563_c2_R1.H1 := by
  intro n b e hn1 hn14 he
  have hmem : n ∈ Finset.Icc 2 14 := Finset.mem_Icc.mpr ⟨by omega, hn14⟩
  obtain ⟨hp, hdvd, hndvd⟩ := OMA.P_mo_491563_c2_R1_H1.witness_ok n hmem
  exact OMA.P_mo_491563_c2_R1_H1.not_pow_of_prime_dvd_not_sq_dvd hp hdvd hndvd he
