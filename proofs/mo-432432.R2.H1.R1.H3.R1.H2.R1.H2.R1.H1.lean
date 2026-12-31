import OMAReductions.R_mo_432432_R2_H1_R1_H3_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/- Product of primes between 11 and 112. Removing gcd(N, P^2) leaves
   a factor in common with P whenever one of these cubes divides N. -/
private def P : ℕ := 1332071413418356838944172199390799093690463

private theorem primes : ∀ i : Fin 102,
    let p := i.val + 11
    p.Prime → p ∣ P ∧ ¬ p ^ 3 ∣ P ^ 2 := by
  decide +kernel

private theorem cubeTest : ∀ i : Fin 600,
    let z := i.val + 601
    let N := z ^ 2 + 1 - z
    z % 4 ≠ 1 → Nat.Coprime (N / Nat.gcd N (P ^ 2)) P := by
  decide +kernel

private theorem parity {z d a b : ℕ} (hd : d = 1 ∨ d = 3)
    (he : (z+1)*d = a^2*b^3) : z % 4 ≠ 1 := by
  intro hz
  have ht : 2 ∣ (z + 1) * d := dvd_mul_of_dvd_left (by omega) _
  rw [he] at ht
  have hf : 4 ∣ a ^ 2 * b ^ 3 := by
    rcases Nat.prime_two.dvd_mul.mp ht with h | h
    · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Nat.prime_two.dvd_of_dvd_pow h) 2) _
    · have hb := pow_dvd_pow_of_dvd (Nat.prime_two.dvd_of_dvd_pow h) 3
      exact dvd_mul_of_dvd_right (dvd_trans (by decide : 4 ∣ 2 ^ 3) hb) _
  rw [← he] at hf
  rcases hd with rfl | rfl <;> omega

theorem OMA.solution : OMA.R_mo_432432_R2_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z d a b M lo hi _ hd _ _ _ he hz _ s p hp hm hs _
  have md : M ≤ M * d ∧ M * d ≤ 3 * M := by
    rcases hd with rfl | rfl <;> omega
  have hlow : 11 ≤ p := by
    by_contra! h
    have sp := Nat.mul_lt_mul_of_pos_right hs (pow_pos hp.pos 3)
    rw [← pow_add] at sp
    change s * p ^ 3 < p ^ 5 at sp
    have hp5 := Nat.pow_le_pow_left (show p ≤ 10 by omega) 5
    have hz2 := Nat.pow_le_pow_left (show 601 ≤ z by omega) 2
    omega
  have hhigh : p ≤ 112 := by
    have pos : 0 < M * d := by nlinarith
    have hpos : 0 < s := by
      by_contra! h
      rw [hm, show s = 0 by omega, zero_mul, zero_mul] at pos
      omega
    have sm := Nat.mul_le_mul_right (p ^ 3) (show 1 ≤ s by omega)
    by_contra! h
    have hp3 := Nat.pow_le_pow_left (show 113 ≤ p by omega) 3
    have hz2 := Nat.pow_le_pow_left hi 2
    omega
  have ht := primes ⟨p - 11, by omega⟩
  dsimp only at ht
  rw [Nat.sub_add_cancel hlow] at ht
  obtain ⟨hP, hnot⟩ := ht hp
  have hc := cubeTest ⟨z - 601, by omega⟩
  dsimp only at hc
  rw [Nat.sub_add_cancel (show 601 ≤ z by omega), ← hz, Nat.add_sub_cancel] at hc
  have cop := (Nat.Coprime.of_dvd_left hP (hc (parity hd he)).symm).pow_left 3
  have dv : p ^ 3 ∣ M * d := by rw [hm]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have dg := Nat.gcd_dvd_left (M * d) (P ^ 2)
  have key := cop.dvd_of_dvd_mul_right ((Nat.mul_div_cancel' dg).symm ▸ dv :
    p ^ 3 ∣ Nat.gcd (M * d) (P ^ 2) * (M * d / Nat.gcd (M * d) (P ^ 2)))
  exact (hnot (dvd_trans key (Nat.gcd_dvd_right _ _))).elim
