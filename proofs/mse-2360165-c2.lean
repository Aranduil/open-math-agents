import OMAStatements.S_mse_2360165_c2
import Mathlib

namespace TwinTotientC2

/-- A prime power dividing `n` is at most twice `φ n`. -/
lemma primePow_le (n p a : ℕ) (hn : 0 < n) (hp : p.Prime) (ha : 0 < a) (hd : p ^ a ∣ n) :
    p ^ a ≤ 2 * Nat.totient n := by
  have h1 : Nat.totient (p ^ a) ∣ Nat.totient n := Nat.totient_dvd_of_dvd hd
  have h2 : Nat.totient (p ^ a) ≤ Nat.totient n :=
    Nat.le_of_dvd (Nat.totient_pos.mpr hn) h1
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [Nat.totient_prime_pow_succ hp] at h2
  have hp2 := hp.two_le
  have : p ^ (b + 1) ≤ 2 * (p ^ b * (p - 1)) := by
    rw [pow_succ]
    have : p ≤ 2 * (p - 1) := by omega
    calc p ^ b * p ≤ p ^ b * (2 * (p - 1)) := Nat.mul_le_mul_left _ this
      _ = 2 * (p ^ b * (p - 1)) := by ring
  omega

/-- If `φ n ≤ M` and `n > 0` then `n ≤ (2M)^(2M+1)`. -/
lemma bound (n M : ℕ) (hn : 0 < n) (hM : Nat.totient n ≤ M) :
    n ≤ (2 * M) ^ (2 * M + 1) := by
  have hfac : n.factorization.prod (fun p k => p ^ k) = n :=
    Nat.factorization_prod_pow_eq_self (by omega)
  have hle : ∀ p ∈ n.primeFactors, p ^ n.factorization p ≤ 2 * M := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpos : 0 < n.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hpp (by omega) (Nat.dvd_of_mem_primeFactors hp)
    have := primePow_le n p _ hn hpp hpos (Nat.ordProj_dvd n p)
    omega
  have hsub : n.primeFactors ⊆ Finset.range (2 * M + 1) := by
    intro p hp
    have h := hle p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpos : 0 < n.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hpp (by omega) (Nat.dvd_of_mem_primeFactors hp)
    have : p ≤ p ^ n.factorization p := Nat.le_self_pow (by omega) p
    rw [Finset.mem_range]; omega
  have hcard : n.primeFactors.card ≤ 2 * M + 1 := by
    simpa using Finset.card_le_card hsub
  rw [← hfac]
  unfold Finsupp.prod
  rw [Nat.support_factorization]
  calc ∏ p ∈ n.primeFactors, p ^ n.factorization p
      ≤ ∏ _p ∈ n.primeFactors, 2 * M := Finset.prod_le_prod' hle
    _ = (2 * M) ^ n.primeFactors.card := by simp
    _ ≤ (2 * M) ^ (2 * M + 1) := by
        have hM1 : 1 ≤ M := le_trans (Nat.totient_pos.mpr hn) hM
        exact Nat.pow_le_pow_right (by omega) hcard

lemma liminf_top : Filter.liminf (fun n : ℕ => (Nat.totient n : ℕ∞)) Filter.atTop = ⊤ := by
  refine ENat.eq_top_iff_forall_ge.mpr ?_
  intro M
  apply Filter.le_liminf_of_le
  · isBoundedDefault
  rw [Filter.eventually_atTop]
  refine ⟨(2 * M) ^ (2 * M + 1) + 1, fun n hn => ?_⟩
  have : M ≤ Nat.totient n := by
    by_contra h
    push Not at h
    have := bound n M (by omega) h.le
    omega
  exact_mod_cast this

end TwinTotientC2

theorem OMA.solution : type_of% @OMA.S_mse_2360165_c2.main := by
  refine ⟨⟨108, 120, by norm_num, by norm_num, by norm_num, by decide⟩,
    TwinTotientC2.liminf_top, ?_⟩
  intro lam _ _
  rw [TwinTotientC2.liminf_top]
  exact le_top
