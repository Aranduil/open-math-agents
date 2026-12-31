import OMAReductions.R_oeis_a237588_R1_H1_R1_H1_R1_H2_R1

-- Proof oeis-a237588.R1.H1.R1.H1.R1.H2.R1.H1:
-- Vacuous: any n with ≥ 3 distinct prime factors p ≡ 1 (mod 3) having
-- n.factorization p % 6 = 4 satisfies p ≥ 7 and n.factorization p ≥ 4 for each,
-- so n ≥ (7^4)^3 = 7^12 > 300.
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution : OMA.R_oeis_a237588_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hle _ hgt _ _ _ hcard _
  have hn0 : n ≠ 0 := by omega
  let S := n.primeFactors.filter fun p => p % 3 = 1 ∧ n.factorization p % 6 = 4
  have hS_sub : S ⊆ n.primeFactors := Finset.filter_subset _ _
  have hcard' : 3 ≤ S.card := hcard
  have hterm : ∀ p ∈ S, 2401 ≤ p ^ n.factorization p := by
    intro p hp
    have hp_mem : p ∈ n.primeFactors := hS_sub hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have ⟨hmod, hfac⟩ := (Finset.mem_filter.mp hp).2
    have hp7 : 7 ≤ p := by
      have h2 := hp_prime.two_le
      have hne4 : p ≠ 4 := by intro h4; subst h4; exact absurd hp_prime (by decide)
      omega
    have h4 : 4 ≤ n.factorization p := by omega
    calc 2401 = 7 ^ 4 := by norm_num
      _ ≤ p ^ 4 := Nat.pow_le_pow_left hp7 4
      _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hp_prime.one_le h4
  have hS_prod : 2401 ≤ ∏ p ∈ S, p ^ n.factorization p := by
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hne
    exact (hterm p hp).trans (Finset.single_le_prod' (fun q hq =>
      le_trans (by norm_num : 1 ≤ 2401) (hterm q hq)) hp)
  have hprod_le : ∏ p ∈ S, p ^ n.factorization p ≤ n := by
    calc ∏ p ∈ S, p ^ n.factorization p
        ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
          Finset.prod_le_prod_of_subset_of_one_le' hS_sub fun q hq _ =>
            Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hq).pos
      _ = n := Nat.prod_factorization_pow_eq_self hn0
  omega
