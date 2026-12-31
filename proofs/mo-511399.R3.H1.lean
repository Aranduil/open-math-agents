import OMAReductions.R_mo_511399_R3

-- Credit: @GusEllerm
/-!
Proof of `mo-511399.R3.H1`.
From `b * U + a = a * V + b` and `c * U + a = a * W + c` with `1 < U` and `0 < a`,
both `V` and `W` are positive, and `a` divides both `b * (U - 1)` and `c * (U - 1)`,
hence `Nat.gcd b c * (U - 1)`. Coprimality `Nat.Coprime a (Nat.gcd b c)` yields
`a ∣ U - 1`, giving `x > 0` with `U = a * x + 1`, `V = b * x + 1`, `W = c * x + 1`.
-/

namespace OMA.P_mo_511399_R3_H1

private theorem h1_proof :
    ∀ a b c U V W : ℕ, 0 < a → Nat.Coprime a (Nat.gcd b c) →
      1 < U → b * U + a = a * V + b → c * U + a = a * W + c →
      ∃ x : ℕ, 0 < x ∧ U = a * x + 1 ∧ V = b * x + 1 ∧ W = c * x + 1 := by
  intro a b c U V W ha hcop hU hUV hUW
  have hV : 0 < V := by
    by_contra h0
    have hV0 : V = 0 := by omega
    subst hV0
    have h1 : b * 2 ≤ b * U := Nat.mul_le_mul_left b (by omega)
    omega
  have hW : 0 < W := by
    by_contra h0
    have hW0 : W = 0 := by omega
    subst hW0
    have h1 : c * 2 ≤ c * U := Nat.mul_le_mul_left c (by omega)
    omega
  set u := U - 1
  set v := V - 1
  set w := W - 1
  have hu_pos : 0 < u := by omega
  have hUeq : U = u + 1 := by omega
  have hVeq : V = v + 1 := by omega
  have hWeq : W = w + 1 := by omega
  have hbu : b * u = a * v := by
    rw [hUeq, hVeq] at hUV
    have h1 : b * (u + 1) + a = b * u + b + a := by ring
    have h2 : a * (v + 1) + b = a * v + a + b := by ring
    omega
  have hcu : c * u = a * w := by
    rw [hUeq, hWeq] at hUW
    have h1 : c * (u + 1) + a = c * u + c + a := by ring
    have h2 : a * (w + 1) + c = a * w + a + c := by ring
    omega
  have hdvd_b : a ∣ b * u := ⟨v, hbu⟩
  have hdvd_c : a ∣ c * u := ⟨w, hcu⟩
  have hdvd_gcd : a ∣ Nat.gcd b c * u := by
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd hdvd_b hdvd_c
  have hdvd_u : a ∣ u := hcop.dvd_of_dvd_mul_left hdvd_gcd
  obtain ⟨x, hx⟩ := hdvd_u
  have hx_pos : 0 < x := by
    by_contra h0
    have hx0 : x = 0 := by omega
    rw [hx0, mul_zero] at hx
    omega
  have hv_eq : v = b * x := by
    apply Nat.eq_of_mul_eq_mul_left ha
    rw [← hbu, hx]
    ring
  have hw_eq : w = c * x := by
    apply Nat.eq_of_mul_eq_mul_left ha
    rw [← hcu, hx]
    ring
  refine ⟨x, hx_pos, ?_, ?_, ?_⟩ <;> omega

end OMA.P_mo_511399_R3_H1

theorem OMA.solution : OMA.R_mo_511399_R3.H1 :=
  OMA.P_mo_511399_R3_H1.h1_proof
