import OMAReductions.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H3_R1_H2_R1

-- Step Erdos364.erdos_364.variants.strong.R1.H3.R1.H1.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos364.erdos_364.variants.strong.R1.H3.R1.H1.R1.H3.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ¬ ∃ x d z : ℕ, x ≤ 10000 ∧ (1024 < x ∧ x % 2 = 0 ∧ ¬ x.Powerful ∧ Squarefree d ∧ d ∣ z ∧     x ^ 4 = d * z ^ 2 + 1 ∧     ((x % 6 = 0 ∧ d % 24 = 23) ∨ ((x % 9 = 1 ∨ x % 9 = 8) ∧ d % 8 = 7)) ∧     1 < d.gcd (x - 1) ∧ 1 < d.gcd (x + 1) ∧ 1 < d.gcd (x ^ 2 + 1) ∧     (∀ r s : ℕ, 0 < s → r ^ 2 = d * s ^ 2 + 1 → x ^ 2 ≤ r))

private abbrev cubeDiv (b a : ℕ) := ∃ g < b, 1 < g ∧ g^3 ∣ a

private lemma cube_of_gcd {d a c b : ℕ} (ha : 0 < a) (hu : a < b^3) (h : 1 < d.gcd a)
    (hc : a.Coprime c) (hd : d^3 ∣ a*c) : cubeDiv b a := by
  have e : (d.gcd a)^3 ∣ a :=
    ((hc.coprime_dvd_left (Nat.gcd_dvd_right _ _)).pow_left 3).dvd_of_dvd_mul_right
      ((pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) 3).trans hd)
  exact ⟨_,lt_of_not_ge fun hg => hu.not_ge ((Nat.pow_le_pow_left hg 3).trans (Nat.le_of_dvd ha e)),h,e⟩

private lemma noThree : ∀ i < 45, ∀ j < 100, let x := 1026 + 2*(100*i+j);
    ¬ (cubeDiv 22 (x-1) ∧ cubeDiv 22 (x+1) ∧ cubeDiv 465 (x^2+1)) := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
  rintro ⟨x,d,z,hx,hl,he,-,-,⟨t,rfl⟩,h,-,hu,hv,hw,-⟩
  have test := noThree ((x-1026)/2/100) (by omega) ((x-1026)/2%100) (by omega)
  rw [show 1026+2*(100*((x-1026)/2/100)+(x-1026)/2%100) = x by omega] at test
  obtain ⟨a,rfl⟩ : ∃ a, x = a+1 := ⟨x-1,by omega⟩
  have ab : a.Coprime (a+2) := Nat.coprime_self_add_right.2
    (Nat.coprime_two_right.2 (by rw [Nat.odd_iff]; omega))
  have ac : a.Coprime ((a+1)^2+1) := by
    rw [show (a+1)^2+1 = a*(a+2)+2 by ring, Nat.coprime_mul_left_add_right,
      Nat.coprime_two_right,Nat.odd_iff]
    omega
  have bc : (a+2).Coprime ((a+1)^2+1) := by
    rw [show (a+1)^2+1 = a*(a+2)+2 by ring,Nat.coprime_mul_right_add_right,
      Nat.coprime_two_right,Nat.odd_iff]
    omega
  have hd : d^3 ∣ a*((a+2)*((a+1)^2+1)) := by
    refine ⟨t^2,Nat.add_right_cancel (show _ + 1 = _ + 1 from ?_)⟩
    calc
      _ = (a+1)^4 := by ring
      _ = _ := by rw [h]; ring
  exact test ⟨
    (cube_of_gcd (by omega) (by omega) hu (ab.mul_right ac) hd),
    (cube_of_gcd (by omega) (by omega) hv (ab.symm.mul_right bc) (by rw [mul_left_comm]; exact hd)),
    (cube_of_gcd (by omega) (by have := Nat.pow_le_pow_left hx 2; omega) hw
      (ac.symm.mul_right bc.symm) (by rw [mul_comm, mul_assoc]; exact hd))⟩
