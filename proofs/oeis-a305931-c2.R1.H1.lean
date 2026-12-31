import OMAReductions.R_oeis_a305931_c2_R1

namespace ThirdPowers

lemma liftAux (b z : ℕ) :
    ∃ w : ℕ, (1+10000*b*(1+10*z))^10 = 1+10*(10000*b)*(1+10*w) := by
  let c := 1 + 10*z
  let x := 10000*b*c
  let p := 45 + 120*x + 210*x^2 + 252*x^3 + 210*x^4 +
           120*x^5 + 45*x^6 + 10*x^7 + x^8
  refine ⟨z + 100*b*c^2*p, ?_⟩
  calc
    _ = 1+10*x+x^2*p := by change (1+x)^10 = _; unfold p; ring
    _ = _ := by unfold x c; ring

end ThirdPowers

theorem OMA.solution : OMA.R_oeis_a305931_c2_R1.H1 := by
  intro m
  induction m with
  | zero =>
    refine ⟨3^500/100000, ?_⟩
    decide +kernel
  | succ m ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨w,hw⟩ := ThirdPowers.liftAux (10^m) z
    refine ⟨w, ?_⟩
    rw [pow_succ 10 m, ← mul_assoc, pow_mul, hz]
    rw [show 10^(m+4) = 10000*10^m by ring,
      show 10^(m.succ+4) = 10*(10000*10^m) by rw [Nat.succ_eq_add_one]; ring]
    exact hw
