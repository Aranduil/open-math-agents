import OMAReductions.R_oeis_a262857_c2_R1

-- Step oeis-a262857-c2.R1.H1
-- Credit: @charlesbreeze
-- Credit: Zhi-Wei Sun for the question, Sudharsan Rajendiran for the corrected statement.
-- Source: https://oeis.org/A262857
-- Credit: @thatoneguy006 for the reduction to the binary form at split odd primes.
-- Source: https://lefttosolve.com/r/187320
-- Lean proof by GPT-6, using Mathlib's ZMod.exists_sq_eq_neg_two_iff.

/- A root of -2 modulo p gives a representation of a small positive
   multiple of p. Descend the multiplier, using balanced remainders in
   both coordinates. We implement the division in the composition law
   by integer linear combinations, so it creates no divisibility goals. -/

namespace BinaryNorm

lemma bound (x : ℤ) {m : ℕ} (hm : 0 < m) :
    4 * x.bmod m ^ 2 ≤ (m : ℤ)^2 := by
  have h1 := Int.le_bmod (x := x) hm
  have h2 := Int.bmod_lt (x := x) hm
  have h3 : 0 ≤ (m : ℤ) + 2*x.bmod m := by omega
  have h4 : 0 ≤ (m : ℤ) - 2*x.bmod m := by omega
  nlinarith [mul_nonneg h3 h4]

lemma represent {p : ℕ} (hp : p.Prime) (m : ℕ) (hm : 0 < m) (hmp : m < p)
    (x y : ℤ) (he : (p : ℤ) * m = x^2 + 2*y^2) :
    ∃ a b : ℤ, (p : ℤ) = a^2 + 2*b^2 := by
  induction m using Nat.strong_induction_on generalizing x y with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst m
      exact ⟨x,y,by simpa using he⟩
    have hm' : 0 < (m : ℤ) := by exact_mod_cast hm
    let r := x.bdiv m
    let s := y.bdiv m
    let u := x.bmod m
    let v := y.bmod m
    have hu : u = x - m*r := Int.bmod_eq_self_sub_mul_bdiv x m
    have hv : v = y - m*s := Int.bmod_eq_self_sub_mul_bdiv y m
    let k : ℤ := (p : ℤ) - 2*(x*r + 2*y*s) + m*(r^2+2*s^2)
    have eq : (m : ℤ) * k = u^2 + 2*v^2 := by
      rw [hu,hv]
      unfold k
      linear_combination he
    have hk : 0 < k := by
      by_contra! hn
      have hnon := mul_nonpos_of_nonneg_of_nonpos hm'.le hn
      have h0 : u = 0 := by nlinarith [sq_nonneg v]
      have h1 : v = 0 := by nlinarith [sq_nonneg u]
      have hx : x = (m : ℤ)*r := by omega
      have hy : y = (m : ℤ)*s := by omega
      have hd : (m : ℤ) ∣ p := by
        refine ⟨r^2+2*s^2, mul_left_cancel₀ hm'.ne' ?_⟩
        rw [hx,hy] at he
        linear_combination he
      have hd' : m ∣ p := by exact_mod_cast hd
      exact hm1 ((hp.eq_one_or_self_of_dvd m hd').resolve_right hmp.ne)
    have hlt : k < m := by
      have u2 : 4*u^2 ≤ (m : ℤ)^2 := bound x hm
      have v2 : 4*v^2 ≤ (m : ℤ)^2 := bound y hm
      apply lt_of_mul_lt_mul_left _ hm'.le
      nlinarith [sq_pos_of_pos hm']
    apply ih k.toNat (by omega) (by omega) (by omega)
      ((p : ℤ) - x*r - 2*y*s) (x*s-y*r)
    rw [Int.toNat_of_nonneg hk.le]
    unfold k
    linear_combination (r^2+2*s^2) * he

lemma prime_norm (p : ℕ) (hp : p.Prime) (hr : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ a b : ℕ, p = a ^ 2 + 2 * b ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have hp3 : 3 ≤ p := by omega
  obtain ⟨z,hz⟩ := (ZMod.exists_sq_eq_neg_two_iff (p := p) (by omega)).mpr hr
  let x := (z.val : ℤ).bmod p
  have hx : (x : ZMod p) = z := by
    unfold x
    rw [Int.bmod_eq_self_sub_mul_bdiv]
    push_cast
    simp
  have hdiv : (p : ℤ) ∣ x^2 + 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hx,pow_two,← hz]
    ring
  obtain ⟨k,hk⟩ := hdiv
  have hp' : (0 : ℤ) < p := by omega
  have hk0 : 0 < k := by
    apply pos_of_mul_pos_right _ hp'.le
    rw [← hk]
    positivity
  have hk1 : k < p := by
    apply lt_of_mul_lt_mul_left _ hp'.le
    rw [← hk]
    have hx2 : 4 * x^2 ≤ (p : ℤ)^2 := bound _ hp.pos
    nlinarith [show (3 : ℤ) ≤ p by omega]
  obtain ⟨a,b,hab⟩ := represent hp k.toNat (by omega) (by omega) x 1
    (by rw [Int.toNat_of_nonneg hk0.le]; nlinarith)
  refine ⟨a.natAbs,b.natAbs,?_⟩
  have hh : (p : ℤ) = (a.natAbs : ℤ)^2 + 2*(b.natAbs : ℤ)^2 := by
    simpa only [Int.natCast_natAbs, sq_abs] using hab
  exact_mod_cast hh

end BinaryNorm

theorem OMA.solution : OMA.R_oeis_a262857_c2_R1.H1 := BinaryNorm.prime_norm
