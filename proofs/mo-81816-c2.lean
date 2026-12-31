import OMAStatements.S_mo_81816_c2

open OMA.S_mo_81816_c2

private theorem sorted_three (x y z : ℕ) (hx : 3 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (ox : Odd x) (oy : Odd y) (oz : Odd z)
    (hd : (x - 1) * (y - 1) * (z - 1) ∣ x * y * z - 1) : z = 15 := by
  obtain ⟨a, rfl⟩ := ox
  obtain ⟨b, rfl⟩ := oy
  obtain ⟨c, rfl⟩ := oz
  have ha : 1 ≤ a := by omega
  have hab : a ≤ b := by omega
  have hbc : b ≤ c := by omega
  have hb : 1 ≤ b := by omega
  have hc : 1 ≤ c := by omega
  obtain ⟨k, hk⟩ := hd
  simp only [Nat.add_sub_cancel] at hk
  have hpos : 0 < (2 * a + 1) * (2 * b + 1) * (2 * c + 1) := by positivity
  have he : (2 * a + 1) * (2 * b + 1) * (2 * c + 1) =
      2 * a * (2 * b) * (2 * c) * k + 1 := by omega
  have h : 4 * a * b * c * k =
      4 * a * b * c + 2 * (a*b + a*c + b*c) + a + b + c := by
    nlinarith only [he]
  have hp : 0 < a*b*c := by positivity
  have klo : 2 ≤ k := by
    by_contra! hlt
    have hu := Nat.mul_le_mul_left (4*a*b*c) (show k ≤ 1 by omega)
    nlinarith only [h, hu, ha]
  have khi : k ≤ 3 := by
    by_contra! hlt
    have hl := Nat.mul_le_mul_left (4*a*b*c) hlt
    have h₁ : a*b ≤ a*b*c := by simpa using Nat.mul_le_mul_left (a*b) hc
    have h₂ : a*c ≤ a*c*b := by simpa using Nat.mul_le_mul_left (a*c) hb
    have h₃ : b*c ≤ b*c*a := by simpa using Nat.mul_le_mul_left (b*c) ha
    have h₄ : a ≤ a*b := by simpa using Nat.mul_le_mul_left a hb
    have h₅ : b ≤ a*b := by simpa using Nat.mul_le_mul_right b ha
    have h₆ : c ≤ a*c := by simpa using Nat.mul_le_mul_right c ha
    nlinarith only [h, hl, hp, h₁, h₂, h₃, h₄, h₅, h₆]
  have ae : a = 1 := by
    by_contra hne
    have h₂a : 2 ≤ a := by omega
    have h₂b : 2 ≤ b := by omega
    have h₂c : 2 ≤ c := by omega
    have hl := Nat.mul_le_mul_left (4*a*b*c) klo
    have habc := Nat.mul_le_mul_left (a*b) h₂c
    have hacb := Nat.mul_le_mul_left (a*c) h₂b
    have hbca := Nat.mul_le_mul_left (b*c) h₂a
    have haab := Nat.mul_le_mul_left a h₂b
    have hbab := Nat.mul_le_mul_right b h₂a
    have hcac := Nat.mul_le_mul_right c h₂a
    nlinarith only [h, hl, hp, habc, hacb, hbca, haab, hbab, hcac]
  subst a
  have h' : 4*b*c*k = 6*b*c + 3*b + 3*c + 1 := by nlinarith only [h]
  have h₂b : 2 ≤ b := by
    by_contra! hlt
    have : b = 1 := by omega
    subst b
    rcases (show k = 2 ∨ k = 3 by omega) with rfl | rfl <;>
      norm_num at h' <;> omega
  have ke : k = 2 := by
    by_contra hne
    have : k = 3 := by omega
    subst k
    have h₁ := Nat.mul_le_mul_left b (show 2 ≤ c by omega)
    have h₂ := Nat.mul_le_mul_right c h₂b
    nlinarith only [h', h₁, h₂, h₂b]
  subst k
  have heq : 2*b*c = 3*b + 3*c + 1 := by nlinarith only [h']
  have hfac : (2*b-3)*(2*c-3) = 11 := by
    have hb' : 2*b-3+3 = 2*b := by omega
    have hc' : 2*c-3+3 = 2*c := by omega
    zify at hb' hc' ⊢
    nlinarith only [hb', hc', heq, congrArg₂ (· * ·) hb' hc']
  have hble : b ≤ 3 := by
    by_contra! hlt
    have hl : 5*5 ≤ (2*b-3)*(2*c-3) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  interval_cases b <;> omega

private theorem pow_ne_fifteen (p a : ℕ) (hp : Nat.Prime p) : p^a ≠ 15 := by
  intro h
  have h₃ : 3 ∣ p^a := h ▸ (by decide)
  have h₅ : 5 ∣ p^a := h ▸ (by decide)
  have e₃ := (Nat.dvd_prime hp).mp ((by decide : Nat.Prime 3).dvd_of_dvd_pow h₃)
  have e₅ := (Nat.dvd_prime hp).mp ((by decide : Nat.Prime 5).dvd_of_dvd_pow h₅)
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_81816_c2.main) := by
  intro hm
  obtain ⟨p, a, _, hprime, hpos, hd⟩ := hm 3 (by decide)
  let x := p 0 ^ a 0
  let y := p 1 ^ a 1
  let z := p 2 ^ a 2
  have base (i : Fin 3) : 3 ≤ p i ^ a i := by
    have hp := (hprime i).1.two_le
    obtain ⟨t, ht⟩ := (hprime i).2
    have hpi : 3 ≤ p i := by omega
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hpos i))
    rw [hj, pow_succ]
    have hpow : 0 < p i ^ j := by positivity
    simpa using Nat.mul_le_mul (show 1 ≤ p i ^ j by omega) hpi
  have hd' : (x-1)*(y-1)*(z-1) ∣ x*y*z-1 := by
    simpa [x, y, z, Fin.prod_univ_succ, mul_assoc] using hd
  have check (i j l : Fin 3)
      (hij : p i ^ a i ≤ p j ^ a j) (hjl : p j ^ a j ≤ p l ^ a l)
      (hh : (p i ^ a i - 1) * (p j ^ a j - 1) * (p l ^ a l - 1) ∣
        p i ^ a i * p j ^ a j * p l ^ a l - 1) : False :=
    pow_ne_fifteen _ _ (hprime l).1 (sorted_three _ _ _ (base i) hij hjl
      ((hprime i).2.pow) ((hprime j).2.pow) ((hprime l).2.pow) hh)
  rcases (show (x ≤ y ∧ y ≤ z) ∨ (x ≤ z ∧ z ≤ y) ∨ (y ≤ x ∧ x ≤ z) ∨
      (y ≤ z ∧ z ≤ x) ∨ (z ≤ x ∧ x ≤ y) ∨ (z ≤ y ∧ y ≤ x) by omega) with
    ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact check 0 1 2 h₁ h₂ hd'
  · exact check 0 2 1 h₁ h₂ (by simpa [x,y,z,mul_comm,mul_left_comm,mul_assoc] using hd')
  · exact check 1 0 2 h₁ h₂ (by simpa [x,y,z,mul_comm,mul_left_comm,mul_assoc] using hd')
  · exact check 1 2 0 h₁ h₂ (by simpa [x,y,z,mul_comm,mul_left_comm,mul_assoc] using hd')
  · exact check 2 0 1 h₁ h₂ (by simpa [x,y,z,mul_comm,mul_left_comm,mul_assoc] using hd')
  · exact check 2 1 0 h₁ h₂ (by simpa [x,y,z,mul_comm,mul_left_comm,mul_assoc] using hd')
