import OMAStatements.S_arxiv_2104_12015
import Mathlib

namespace OMA.R_arxiv_2104_12015_R1

open OMA.S_arxiv_2104_12015

/-- On arbitrarily large dyadic intervals starting at a square, the sieve
    up to the cube root leaves more than the square-root threshold. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ t ≥ B, t <
    ((Finset.Icc (t ^ 2) (2 * t ^ 2)).filter fun q =>
      q.Prime ∧ q ^ 2 + q + 1 < (q ^ 2 + q + 1).minFac ^ 3).card

/-- A one-sided parity estimate on the same sifted polynomial values.
    Prime factors in the exponent are counted with multiplicity. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ t ≥ B,
    (∑ q ∈ (Finset.Icc (t ^ 2) (2 * t ^ 2)).filter (fun q =>
      q.Prime ∧ q ^ 2 + q + 1 < (q ^ 2 + q + 1).minFac ^ 3),
      (-1 : ℤ) ^ (q ^ 2 + q + 1).primeFactorsList.length) ≤ (t : ℤ)

lemma parity {m : ℕ} (hm : 2 ≤ m) (hr : m < m.minFac ^ 3) (hc : ¬ m.Prime) :
    (-1 : ℤ) ^ m.primeFactorsList.length = 1 := by
  have h0 : m ≠ 0 := by omega
  have prod := Nat.prod_primeFactorsList h0
  have lb (p : ℕ) (hp : p ∈ m.primeFactorsList) : m.minFac ≤ p := by
    obtain ⟨h, hd⟩ := (Nat.mem_primeFactorsList h0).mp hp
    exact Nat.minFac_le_of_dvd h.two_le hd
  match h : m.primeFactorsList with
  | [] => rw [h, List.prod_nil] at prod; omega
  | [p] =>
    have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (n := m) (by simp [h])
    simp only [h, List.prod_cons, List.prod_nil, mul_one] at prod
    exact (hc (prod ▸ hp)).elim
  | [p, q] => norm_num
  | p :: q :: r :: l =>
    have hp := lb p (by simp [h])
    have hq := lb q (by simp [h])
    have hrr := lb r (by simp [h])
    simp only [h, List.prod_cons] at prod
    have hl : 1 ≤ l.prod := by
      by_contra! hlt
      rw [show l.prod = 0 by omega] at prod
      simp at prod
      omega
    have le := Nat.mul_le_mul hp (Nat.mul_le_mul hq (Nat.mul_le_mul hrr hl))
    rw [prod, mul_one, ← pow_two, ← pow_succ'] at le
    exact (hr.not_ge le).elim

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2104_12015.main := by
  intro h₁ h₂
  obtain ⟨B, bound⟩ := h₂
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨t, ht, many⟩ := h₁ (B + b + 1)
  let S := (Finset.Icc (t ^ 2) (2 * t ^ 2)).filter fun q =>
    q.Prime ∧ q ^ 2 + q + 1 < (q ^ 2 + q + 1).minFac ^ 3
  have small : (∑ q ∈ S, (-1 : ℤ) ^ (q ^ 2 + q + 1).primeFactorsList.length) ≤ t :=
    bound t (by omega)
  have hit : ∃ q ∈ S, (q ^ 2 + q + 1).Prime := by
    by_contra! hn
    have he (q : ℕ) (h : q ∈ S) :
        (-1 : ℤ) ^ (q ^ 2 + q + 1).primeFactorsList.length = 1 := by
      obtain ⟨_, hq, hr⟩ := Finset.mem_filter.mp h
      exact parity (by have := hq.two_le; omega) hr (hn q h)
    rw [Finset.sum_congr rfl he] at small
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at small
    change t < S.card at many
    omega
  obtain ⟨q, hq, hp⟩ := hit
  obtain ⟨hi, pq, _⟩ := Finset.mem_filter.mp hq
  have lo := (Finset.mem_Icc.mp hi).1
  have hq2 := pq.two_le
  refine ⟨q ^ 2 + q + 1, ⟨hp, q, 3, pq.isPrimePow, by decide, ?_⟩, ?_⟩
  · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show 1 ≤ q by omega)
    rw [ha, Nat.add_sub_cancel_left, Nat.eq_sub_of_add_eq (by ring :
      ((1 + a) ^ 2 + (1 + a) + 1) * a + 1 = (1 + a) ^ 3)]
  · nlinarith

end OMA.R_arxiv_2104_12015_R1
