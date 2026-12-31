import OMAStatements.S_oeis_a396915
import Mathlib

/-!
# A396915 from a first moment and parity on determinant-one pairs

Credit: @TheBeems. Source: https://oeis.org/A396915.
The derivative calculation follows PR #253398. Unlike its fixed factor 5,
both coordinates grow. Each pair counts once regardless of representations.
The two estimates below are hypotheses.
-/

namespace OMA.R_oeis_a396915_R2
open OMA.S_oeis_a396915
open scoped Classical

private noncomputable def shell (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ioc n (4*n)) ×ˢ (Finset.Ioc n (4*n))).filter fun z =>
    z.1 < z.2 ∧ n < z.1.minFac ^ 4 ∧ n < z.2.minFac ^ 4 ∧
    ∃ x y u v : ℕ, x*u = 2*y*v + 1 ∧
      x^2 + 2*y^2 = 2*z.1 + 1 ∧ u^2 + 2*v^2 = 2*z.2 + 1

private def mass (z : ℕ × ℕ) : ℕ :=
  z.1.primeFactorsList.length + z.2.primeFactorsList.length

private theorem length_pos {n : ℕ} (hn : 1 < n) :
    0 < n.primeFactorsList.length :=
  List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil n).mpr hn)

private theorem one_factor {n : ℕ} (hn : 1 < n)
    (h : n.primeFactorsList.length ≤ 1) : n.Prime := by
  have hpos := length_pos hn
  obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp
    (show n.primeFactorsList.length = 1 by omega)
  have hm : p ∈ n.primeFactorsList := by simp [hp]
  have he : p = n := by
    simpa [hp] using Nat.prod_primeFactorsList (show n ≠ 0 by omega)
  rw [← he]
  exact Nat.prime_of_mem_primeFactorsList hm

private theorem small_mass (S : Finset (ℕ × ℕ))
    (ha : 5 * (∑ z ∈ S, mass z) < 17 * S.card)
    (hb : 2 * S.card ≤ 5 * (S.filter fun z => mass z % 2 = 0).card) :
    ∃ z ∈ S, mass z ≤ 2 := by
  by_contra! h
  have hsum : 3 * S.card + (S.filter fun z => mass z % 2 = 0).card ≤
      ∑ z ∈ S, mass z := by
    calc
      _ = ∑ z ∈ S, (3 + if mass z % 2 = 0 then 1 else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [Nat.mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro z hz
        have := h z hz
        split <;> omega
  omega

private theorem derivative {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    arithDeriv (p*q) = p + q := by
  have hf : (p*q).primeFactors = {p,q} := by
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
    simp
  have ha : (p*q).factorization p = 1 := by
    simp [Nat.factorization_mul hp.ne_zero hq.ne_zero, hp.factorization, hq.factorization,
      hne]
  have hb : (p*q).factorization q = 1 := by
    simp [Nat.factorization_mul hp.ne_zero hq.ne_zero, hp.factorization, hq.factorization,
      Ne.symm hne]
  have hd : p*q / p = q := Nat.mul_div_cancel_left q hp.pos
  have he : p*q / q = p := Nat.mul_div_cancel p hq.pos
  simp [arithDeriv, hf, Finset.sum_insert, hne, ha, hb, hd, he, Nat.add_comm]

/-- Arbitrarily late shells have mean multiplicity below 17/5. -/
def H1 : Prop :=
  ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧
    5 * (∑ z ∈ shell n, mass z) < 17 * (shell n).card

/-- At least two fifths have even total multiplicity on all late shells. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    2 * (shell n).card ≤ 5 * ((shell n).filter fun z => mass z % 2 = 0).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a396915.main := by
  intro hmean hpar
  obtain ⟨N, hN⟩ := hpar
  apply Set.infinite_of_forall_exists_gt
  intro K
  obtain ⟨n, hn, ht⟩ := hmean (N + K + 1)
  obtain ⟨⟨p,q⟩, hm, hw⟩ := small_mass (shell n) ht (hN n (by omega))
  obtain ⟨hbox, hpq, _, _, x, y, u, v, hdet, hx, hu⟩ := Finset.mem_filter.mp hm
  have hnp : n < p := (Finset.mem_Ioc.mp (Finset.mem_product.mp hbox).1).1
  change p < q at hpq
  change x^2 + 2*y^2 = 2*p + 1 at hx
  change u^2 + 2*v^2 = 2*q + 1 at hu
  change p.primeFactorsList.length + q.primeFactorsList.length ≤ 2 at hw
  have hp1 : 1 < p := by omega
  have hq1 : 1 < q := by omega
  have ha := length_pos hp1
  have hb := length_pos hq1
  have hp := one_factor hp1 (by omega)
  have hq := one_factor hq1 (by omega)
  have hbig : p ≤ p*q := Nat.le_mul_of_pos_right p hq.pos
  refine ⟨p*q, ⟨by omega, ?_, ?_, ⟨x*v+y*u, ?_⟩⟩, by omega⟩
  · simp [Nat.prime_mul_iff, hp.ne_one, hq.ne_one]
  · exact (Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr hpq.ne)).mpr
      ⟨hp.squarefree, hq.squarefree⟩
  · rw [derivative hp hq hpq.ne]
    have hid : (2*p+1)*(2*q+1) = 1 + 2*(x*v+y*u)^2 := by
      rw [← hx, ← hu]
      calc
        _ = (x*u)^2 + 4*y^2*v^2 + 2*(x^2*v^2 + y^2*u^2) := by ring
        _ = 1 + 4*y*v*(x*u) + 2*(x^2*v^2 + y^2*u^2) := by
          rw [hdet]
          ring
        _ = _ := by ring
    nlinarith only [hid]

end OMA.R_oeis_a396915_R2
