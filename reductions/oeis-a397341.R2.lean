import OMAStatements.S_oeis_a397341

-- Credit: @PythonProgrammer77
-- OEIS A397341, the universal prefix question.
-- Sift prime suffixes at the cube root of the top of the block.
-- Only balanced products of two primes can be composite survivors.
-- These are sufficient quantitative hypotheses, not asymptotic claims
-- used without proof. Both estimates remain to be established.

namespace OMA.R_oeis_a397341_R2

open Finset

-- Lower estimate for a sieve with only small divisors excluded.
-- It is enough to obtain this at arbitrarily large decimal scales.
def H1 : Prop :=
  ∀ F : ℕ, 1 ≤ F → ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
    let X := 10^(k+1)
    let S := (Ico (10^k) X).filter fun p : ℕ =>
      p.Prime ∧ (F*X+p).minFac^3 > (F+1)*X
    3 * (10*F) * X < 20 * (k+1)^2 * (10*F).totient * S.card

-- Upper estimate for a ternary equation among primes. Count each
-- smaller endpoint only once, including the possibility of a square.
def H2 : Prop :=
  ∀ F : ℕ, 1 ≤ F → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    let X := 10^(k+1)
    let T := (Ico (10^k) X).filter fun p : ℕ =>
      p.Prime ∧ ∃ r ∈ range ((F+1)*X), ∃ s ∈ range ((F+1)*X),
        r.Prime ∧ s.Prime ∧ r ≤ s ∧ (F+1)*X < r^3 ∧ r*s = F*X+p
    20 * (k+1)^2 * (10*F).totient * T.card ≤ 3 * (10*F) * X

lemma two_factors {n Y : ℕ} (hn : 1 < n) (hlt : n < Y)
    (hrough : Y < n.minFac^3) (hc : ¬ n.Prime) :
    ∃ r ∈ range Y, ∃ s ∈ range Y,
      r.Prime ∧ s.Prime ∧ r ≤ s ∧ Y < r^3 ∧ r*s = n := by
  let r := n.minFac
  let s := n / r
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrs : r ≤ s := Nat.minFac_le_div (by omega) hc
  have he : r*s = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hs : s.Prime := by
    have hs2 : 2 ≤ s := hr.two_le.trans hrs
    by_contra h
    have hm : s.minFac.Prime := Nat.minFac_prime (by omega)
    have hd : s.minFac ∣ n := dvd_trans (Nat.minFac_dvd s) (he ▸ dvd_mul_left s r)
    have hrm : r ≤ s.minFac := Nat.minFac_le_of_dvd hm.two_le hd
    have hl := (Nat.pow_le_pow_left hrm 2).trans (Nat.minFac_sq_le_self (by omega) h)
    have bad : r^3 ≤ n := by
      rw [show r^3 = r*r^2 by ring, ← he]
      exact Nat.mul_le_mul_left r hl
    exact hlt.not_ge (hrough.le.trans bad)
  have sl : s < Y := (Nat.div_le_self n r).trans_lt hlt
  exact ⟨r,mem_range.mpr (hrs.trans_lt sl),s,mem_range.mpr sl,hr,hs,hrs,hrough,he⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397341.main := by
  intro low high F hF
  obtain ⟨K,hK⟩ := high F hF
  obtain ⟨k,hk,hl⟩ := low F hF K
  specialize hK k hk
  let X := 10^(k+1)
  let S := (Ico (10^k) X).filter fun p : ℕ =>
    p.Prime ∧ (F*X+p).minFac^3 > (F+1)*X
  let T := (Ico (10^k) X).filter fun p : ℕ =>
    p.Prime ∧ ∃ r ∈ range ((F+1)*X), ∃ s ∈ range ((F+1)*X),
      r.Prime ∧ s.Prime ∧ r ≤ s ∧ (F+1)*X < r^3 ∧ r*s = F*X+p
  by_contra fail
  have sub : S ⊆ T := by
    intro p h
    obtain ⟨mem,hp,hr⟩ := mem_filter.mp h
    obtain ⟨lo,hi⟩ := mem_Ico.mp mem
    have len : (Nat.digits 10 p).length = k+1 := by
      rw [Nat.length_digits 10 p (by decide) hp.ne_zero, Nat.log_eq_of_pow_le_of_lt_pow lo hi]
    have hc : ¬ (F*X+p).Prime := by
      intro hpr
      exact fail ⟨p,hp,by rw [len]; exact hpr⟩
    have hn : 1 < F*X+p := by have := hp.two_le; omega
    have ht : F*X+p < (F+1)*X := by rw [add_mul,one_mul]; omega
    exact mem_filter.mpr ⟨mem,hp,two_factors hn ht hr hc⟩
  exact hl.not_ge ((Nat.mul_le_mul_left _ (card_le_card sub)).trans hK)

end OMA.R_oeis_a397341_R2
