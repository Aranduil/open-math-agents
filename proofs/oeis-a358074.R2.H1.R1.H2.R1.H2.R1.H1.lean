import OMAReductions.R_oeis_a358074_R2_H1_R1_H2_R1_H2_R1

-- Step oeis-a358074.R2.H1.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 (short factorial intervals and valuation parity)
-- Credit: Robert Israel (conjecture), @ceejcake (statement)
-- Source: https://oeis.org/A358074
-- Credit: @sn31122 (zero last square reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a358074.R2.lean
-- Credit: @walterreade (bounded intervals)
-- Source: https://lefttosolve.com/r/150483
-- Source: https://lefttosolve.com/r/158706
-- Source: https://lefttosolve.com/r/169295

/-! The gaps force l ≥ i+9. A short table of primes suffices to find
a prime with odd valuation in i! and higher valuation in (i+9)!. In particular
l! - i! has that same odd valuation and cannot be a square. -/

namespace OMA.FactorialInterval

private def count (p n : ℕ) : ℕ := n / p + n / p / p

private theorem valuation {p n : ℕ} [hp : Fact p.Prime] (h : n < p^3) :
    padicValNat p n.factorial = count p n := by
  have step (m : ℕ) :
      padicValNat p m.factorial = padicValNat p (m / p).factorial + m / p := by
    rw [← padicValNat_mul_div_factorial (p := p) m, padicValNat_factorial_mul]
  have hz : n / p / p / p = 0 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    exact Nat.div_eq_of_lt (by simpa [pow_succ, Nat.mul_assoc] using h)
  rw [step n, step (n / p), step (n / p / p), hz]
  simp [count, Nat.add_comm]

private def witnesses : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
   61, 71, 73, 79, 113, 127, 131, 179, 181, 211, 229, 439, 443]

private def good (i p : ℕ) : Bool :=
  decide (count p i % 2 = 1 ∧ count p i < count p (i+9) ∧ i+9 < p^3 ∧ p.Prime)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
private theorem cover :
    ∀ i : Fin 1201, 600 < i.val → witnesses.any (good i.val) = true := by
  decide +kernel

theorem impossible {i l x : ℕ} (hlo : 600 < i) (hhi : i ≤ 1200)
    (hl : i + 9 ≤ l) (heq : x^2 + i.factorial = l.factorial) : False := by
  obtain ⟨p, _, hg⟩ := List.any_eq_true.mp (cover ⟨i, by omega⟩ hlo)
  change good i p = true at hg
  unfold good at hg
  obtain ⟨hodd, hinc, hlarge, hp⟩ := of_decide_eq_true hg
  let primeFact : Fact p.Prime := ⟨hp⟩
  rw [← valuation (n := i) (by omega : i < p^3)] at hodd hinc
  rw [← valuation hlarge] at hinc
  let v := padicValNat p i.factorial
  have hd : p^(v+1) ∣ l.factorial :=
    ((padicValNat_dvd_iff_le (Nat.factorial_ne_zero (i+9))).mpr hinc).trans
      (Nat.factorial_dvd_factorial hl)
  rw [← heq] at hd
  have hn : ¬ p^(v+1) ∣ i.factorial :=
    pow_succ_padicValNat_not_dvd (Nat.factorial_ne_zero i)
  have hx : ¬ p^(v+1) ∣ x^2 := fun h => hn ((Nat.dvd_add_right h).mp hd)
  have hlow : p^v ∣ x^2 := (Nat.dvd_add_left (show p^v ∣ i.factorial from
      pow_padicValNat_dvd)).mp ((pow_dvd_pow p (by omega : v ≤ v+1)).trans hd)
  rw [padicValNat_dvd_iff, padicValNat.pow] at hx hlow
  change v % 2 = 1 at hodd
  omega

end OMA.FactorialInterval

theorem OMA.solution : OMA.R_oeis_a358074_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro i j k l x y z w N hlo hhi _ hij hjk hkl hx _ _ hw _ _ _ _ _ hw0 _ h1 h4 hl
  rw [hw0, zero_pow (by decide : 2 ≠ 0), zero_add] at hw
  exact OMA.FactorialInterval.impossible hlo hhi (by omega : i + 9 ≤ l) (hx.trans hw.symm)
