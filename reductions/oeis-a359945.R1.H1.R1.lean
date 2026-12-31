import OMAReductions.R_oeis_a359945_R1

-- Credit: @artnoage
-- Source: https://oeis.org/A359945
-- A prime p just above A permits testing the discriminant 4*A!+1
-- with the much shorter factorial of the offset m = p-A-1.
namespace OMA.R_oeis_a359945_R1_H1_R1

private lemma no_square (p : ℕ) (hp : p.Prime) (big : 2 < p)
    (x : ZMod p) : (x^2)^(p/2) ≠ -1 := by
  let : Fact p.Prime := ⟨hp⟩
  have two : (2 : ZMod p) ≠ 0 := by
    have h := mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) big)
    simpa using h
  by_cases hx : x = 0
  · rw [hx,zero_pow (by decide : 2 ≠ 0),zero_pow (by omega : p/2 ≠ 0)]
    exact (neg_ne_zero.mpr one_ne_zero).symm
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two big.ne'
  rw [← pow_mul,show 2*(p/2) = p-1 by omega,ZMod.pow_card_sub_one_eq_one hx]
  intro he
  apply two
  rw [← one_add_one_eq_two]
  exact eq_neg_iff_add_eq_zero.mp he

-- Reflection of complementary factorials in the prime field.
def H1 : Prop :=
  ∀ p A m : ℕ, p.Prime → p = A + m + 1 →
    (A.factorial : ZMod p) * m.factorial = (-1)^(m+1)

-- A nonresidue witness using only the offset factorial. No prime gap
-- estimate is assumed and the tested expression does not involve N.
def H2 : Prop :=
  ∀ A : ℕ, 4 ≤ A → ∃ m : ℕ,
    let p := A + m + 1
    let u : ZMod p := m.factorial
    p.Prime ∧ (u * (u + 4 * (-1)^(m+1)))^(p/2) = -1

theorem main : H1 → H2 → OMA.R_oeis_a359945_R1.H1 := by
  intro reflect witness N A lo hi eqn
  have ha : 4 ≤ A := by
    by_contra! h
    have hN : 4 ≤ N := by omega
    have hfac : A.factorial ≤ 6 := by
      exact (Nat.factorial_le (show A ≤ 3 by omega)).trans (by decide)
    have hmul := Nat.mul_le_mul hN (show 3 ≤ N-1 by omega)
    omega
  obtain ⟨m,hp,hn⟩ := witness A ha
  let p := A + m + 1
  let u : ZMod p := m.factorial
  have e : (N : ZMod p) * (N-1 : ZMod p) = A.factorial := by
    have e' := congrArg (fun n : ℕ ↦ (n : ZMod p)) eqn
    simpa only [Nat.cast_mul,Nat.cast_sub (show 1 ≤ N by omega),Nat.cast_one] using e'
  have r : (A.factorial : ZMod p) * u = (-1)^(m+1) := reflect p A m hp rfl
  have sq : ((2*(N : ZMod p)-1)*u)^2 = u * (u + 4 * (-1)^(m+1)) := by
    rw [← r,← e]
    ring
  exfalso
  apply no_square p hp (by unfold p; omega) ((2*(N : ZMod p)-1)*u)
  rw [sq]
  exact hn

end OMA.R_oeis_a359945_R1_H1_R1
