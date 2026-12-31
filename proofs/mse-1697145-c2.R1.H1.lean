import OMAReductions.R_mse_1697145_c2_R1

-- Credit: @GusEllerm

namespace OMA.P_mse_1697145_c2_R1_H1

private lemma finite_odd_base (a : ℕ) (ha : 2 ≤ a) (ha_odd : Odd a) (k : ℕ) (hk : Odd k) :
    Set.Finite {n : ℕ | (k * a ^ n + 1).Prime} := by
  refine (Set.finite_singleton 0).subset ?_
  intro n hn
  change (k * a ^ n + 1).Prime at hn
  change n = 0
  by_contra hne
  have h1 : 1 ≤ n := Nat.pos_of_ne_zero hne
  have hodd : Odd (k * a ^ n) := hk.mul (ha_odd.pow)
  have heven : Even (k * a ^ n + 1) := hodd.add_one
  have h2dvd : 2 ∣ k * a ^ n + 1 := even_iff_two_dvd.mp heven
  have hkpos : 1 ≤ k := by
    obtain ⟨m, rfl⟩ := hk
    omega
  have hapow : 2 ≤ a ^ n := by
    calc 2 ≤ a := ha
      _ = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ n := Nat.pow_le_pow_right (by omega) h1
  have hgt : 2 < k * a ^ n + 1 := by
    have : 2 ≤ k * a ^ n := by
      calc 2 = 1 * 2 := by omega
        _ ≤ k * a ^ n := Nat.mul_le_mul hkpos hapow
    omega
  have heq : 2 = k * a ^ n + 1 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hn).mp h2dvd
  omega

end OMA.P_mse_1697145_c2_R1_H1

theorem OMA.solution : OMA.R_mse_1697145_c2_R1.H1 :=
  OMA.P_mse_1697145_c2_R1_H1.finite_odd_base
