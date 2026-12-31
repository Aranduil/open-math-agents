import OMAReductions.R_wp_are_all_mersenne_numbers_of_prime_index_square_free_R1_H2_R1

/-!
Write p = 2n+1 and X = 2^n. A repeated divisor q gives 2X² = 1 modulo q².
A short representation 2b² - a² = q gives a second identity
A² - 2B² = q² for A = a² + 2b² and B = 2ab.

The two possible signs of X pick out the factor A - 2BX divisible by q².
Dividing in the quadratic ring then produces an integral point (c,d)
on the line Ac + 2Bd = 1 with Bc + Ad equal to a signed power of two.
The determinant q² is used only in the proof. The remaining obstruction
concerns the values of a linear form on this line.
-/

namespace OMA.R_wp_are_all_mersenne_numbers_of_prime_index_square_free_R1_H2_R1_H2_R1

/-- A short negative norm representation for primes in the given class. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q % 8 = 7 →
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ a^2 < q ∧ b^2 < q ∧ 2*b^2 - a^2 = q

/-- On the integral line determined by a short representation, the companion
linear form avoids both signs of the indicated power of two. -/
def H2 : Prop :=
  ∀ n q : ℕ, 17 ≤ n → (2*n+1).Prime → q.Prime → 100000 < q → q % 8 = 7 →
    q % (2*(2*n+1)) = 1 →
    ∀ a b : ℤ, 0 < a → 0 < b → a^2 < q → b^2 < q → 2*b^2 - a^2 = q →
    let A := a^2 + 2*b^2
    let B := 2*a*b
    ∀ c d : ℤ, A*c + 2*B*d = 1 → (B*c + A*d).natAbs ≠ 2^n

private lemma choose_sign {q A B X : ℤ} (hq : Prime q) (hA : ¬ q ∣ 2*A)
    (hnorm : A^2 - 2*B^2 = q^2) (hX : q^2 ∣ 2*X^2 - 1) :
    ∃ Y : ℤ, Y.natAbs = X.natAbs ∧ q^2 ∣ 2*Y^2 - 1 ∧ q^2 ∣ A - 2*B*Y := by
  have hprod : q^2 ∣ (A + 2*B*X)*(A - 2*B*X) := by
    rw [show (A + 2*B*X)*(A - 2*B*X) = q^2 - 2*B^2*(2*X^2 - 1) by
      linear_combination hnorm]
    exact dvd_sub (dvd_refl _) (dvd_mul_of_dvd_right hX _)
  by_cases h : q ∣ A + 2*B*X
  · have hn : ¬ q ∣ A - 2*B*X := by
      intro hd
      apply hA
      rw [show 2*A = (A + 2*B*X) + (A - 2*B*X) by ring]
      exact dvd_add h hd
    refine ⟨-X, Int.natAbs_neg _, by simpa using hX, ?_⟩
    simpa [sub_eq_add_neg] using hq.pow_dvd_of_dvd_mul_right 2 hn hprod
  · exact ⟨X, rfl, hX, hq.pow_dvd_of_dvd_mul_left 2 h hprod⟩

private lemma divide_norm {q A B Y : ℤ} (hq : Prime q) (h2 : ¬ q ∣ 2)
    (hnorm : A^2 - 2*B^2 = q^2) (hY : q^2 ∣ 2*Y^2 - 1)
    (hdiv : q^2 ∣ A - 2*B*Y) :
    ∃ c d : ℤ, A*c + 2*B*d = 1 ∧ B*c + A*d = Y := by
  have hd : q^2 ∣ A*Y - B := by
    apply hq.pow_dvd_of_dvd_mul_left 2 h2
    rw [show 2*(A*Y - B) = 2*Y*(A - 2*B*Y) + 2*B*(2*Y^2 - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hdiv _) (dvd_mul_of_dvd_right hY _)
  obtain ⟨c, hc⟩ := hdiv
  obtain ⟨d, hd⟩ := hd
  refine ⟨c,d,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 hq.ne_zero)
    linear_combination hnorm - A*hc - 2*B*hd
  · apply mul_left_cancel₀ (pow_ne_zero 2 hq.ne_zero)
    linear_combination Y*hnorm - B*hc - A*hd

theorem main : H1 → H2 →
    OMA.R_wp_are_all_mersenne_numbers_of_prime_index_square_free_R1_H2_R1.H2 := by
  intro rep avoid p q hp hp3 hq big h8 _ hmod _ hdvd
  obtain ⟨n, rfl⟩ := hp.odd_of_ne_two (by omega)
  have hn : 17 ≤ n := by
    by_contra! h
    have upper := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*n+1 ≤ 33 by omega)
    have lower := Nat.le_of_dvd (show 0 < 2^(2*n+1) - 1 by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 2*n+1 by omega)
      omega) hdvd
    have : 10000200001 ≤ q^2 := Nat.pow_le_pow_left (show 100001 ≤ q by omega) 2
    omega
  obtain ⟨a,b,ha,hb,haq,hbq,hab⟩ := rep q hq h8
  let A := a^2 + 2*b^2
  let B := 2*a*b
  have hnorm : A^2 - 2*B^2 = (q : ℤ)^2 := by
    rw [← hab]
    unfold A B
    ring
  have prime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have h2 : ¬ (q : ℤ) ∣ 2 := by
    intro h
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
    omega
  have hA : ¬ (q : ℤ) ∣ 2*A := by
    intro h
    have hA' := (prime.dvd_mul.mp h).resolve_left h2
    have hsq : (q : ℤ) ∣ 2*a^2 := by
      rw [show 2*a^2 = A - q by unfold A; linarith]
      exact dvd_sub hA' (dvd_refl _)
    have ha' := prime.dvd_of_dvd_pow ((prime.dvd_mul.mp hsq).resolve_left h2)
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ha' (by
      have : a < q := by nlinarith
      omega)
    omega
  have hX : (q : ℤ)^2 ∣ 2*(2^n)^2 - 1 := by
    have hz := Int.natCast_dvd_natCast.mpr hdvd
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))] at hz
    push_cast at hz
    rw [pow_succ (2 : ℤ) (2*n), mul_comm 2 n, pow_mul] at hz
    simpa [mul_comm] using hz
  obtain ⟨Y,he,hY,hy⟩ := choose_sign prime hA hnorm hX
  obtain ⟨c,d,hline,hval⟩ := divide_norm prime h2 hnorm hY hy
  apply avoid n q hn hp hq big h8 hmod a b ha hb haq hbq hab c d hline
  change (B*c + A*d).natAbs = 2^n
  rw [hval, he]
  simp

end OMA.R_wp_are_all_mersenne_numbers_of_prime_index_square_free_R1_H2_R1_H2_R1
