import OMAReductions.R_mse_2700254_R1
import Mathlib

namespace OMA.R_mse_2700254_R1_H2_R2

lemma two_factors {v : ℕ} (hv : 2 ≤ v) (h : v < v.minFac ^ 3)
    (hc : ¬ v.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p * q = v ∧ v < p ^ 3 := by
  have hp := Nat.minFac_prime (show v ≠ 1 by omega)
  have he : v.minFac * (v / v.minFac) = v :=
    Nat.mul_div_cancel' (Nat.minFac_dvd v)
  have hle := Nat.minFac_le_div (show 0 < v by omega) hc
  refine ⟨v.minFac, v / v.minFac, hp, ?_, hle, he, h⟩
  by_contra hq
  have hpos : 0 < v / v.minFac := lt_of_lt_of_le hp.pos hle
  have hd : (v / v.minFac) ∣ v := ⟨v.minFac, by rw [mul_comm (v / v.minFac), he]⟩
  have hr := Nat.minFac_prime (show v / v.minFac ≠ 1 from
    ne_of_gt (lt_of_lt_of_le hp.one_lt hle))
  have hl := Nat.minFac_le_of_dvd hr.two_le
    (dvd_trans (Nat.minFac_dvd (v / v.minFac)) hd)
  apply (not_le_of_gt h)
  calc
    v.minFac ^ 3 = v.minFac * (v.minFac * v.minFac) := by ring
    _ ≤ v.minFac * (v / v.minFac) := Nat.mul_le_mul_left _ <|
      (Nat.mul_le_mul hl hl).trans (by simpa only [pow_two] using Nat.minFac_sq_le_self hpos hq)
    _ = v := he

-- In arbitrarily large dyadic intervals, count values surviving the
-- cube-root sieve. The two estimates below are open hypotheses.
def H1 : Prop :=
  ∀ M : ℕ, 1000 ≤ M → ∃ X : ℕ, M ≤ X ∧ ∃ S : Finset ℕ,
    2 * X < S.card * Nat.log 2 X ∧
    ∀ n ∈ S, X < n ∧ n ≤ 2 * X ∧
      n ^ 2 + n + 1 < (n ^ 2 + n + 1).minFac ^ 3

-- Eventually, balanced semiprime values alone cannot meet that bound.
def H2 : Prop :=
  ∃ B : ℕ, ∀ X : ℕ, B ≤ X → ∀ S : Finset ℕ,
    (∀ n ∈ S, X < n ∧ n ≤ 2 * X ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧
        p * q = n ^ 2 + n + 1 ∧ n ^ 2 + n + 1 < p ^ 3) →
    S.card * Nat.log 2 X ≤ 2 * X

theorem main : H1 → H2 → OMA.R_mse_2700254_R1.H2 := by
  intro h1 h2 M hM
  obtain ⟨B, bound⟩ := h2
  obtain ⟨X, hX, S, hcard, hs⟩ := h1 (max M B) (by omega)
  by_contra hn
  apply (not_le_of_gt hcard)
  apply bound X (by omega) S
  intro n hmem
  obtain ⟨hnX, hn2, hsieve⟩ := hs n hmem
  refine ⟨hnX, hn2, two_factors (by omega) hsieve ?_⟩
  intro hprime
  exact hn ⟨n, by omega, by omega, hprime⟩

end OMA.R_mse_2700254_R1_H2_R2
