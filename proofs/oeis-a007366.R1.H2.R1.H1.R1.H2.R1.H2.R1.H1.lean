import OMAReductions.R_oeis_a007366_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-!
Divisibility by 47² forces the totient of x to be a multiple of 2162.
Thus x cannot be an element of the proposed fiber at these k.
-/

private lemma square_dvd {p x : ℕ} (hp : p.Prime) (h : p ^ (1 + 1) ∣ x) :
    p * (p - 1) ∣ x.totient := by
  have hd := Nat.totient_dvd_of_dvd h
  rw [Nat.totient_prime_pow_succ hp, pow_one] at hd
  exact hd

private lemma exclude {k x : ℕ} (hlo : 600 < k) (hhi : k ≤ 1200)
    (h47 : 2209 ∣ x) (hx : x.totient = k) : False := by
  have hd := square_dvd (x := x) (by decide : Nat.Prime 47) h47
  rw [hx] at hd
  have hk := lt_trans (by decide : 0 < 600) hlo
  exact (by decide : ¬ 47 * (47 - 1) ≤ (1200 : ℕ)) ((Nat.le_of_dvd hk hd).trans hhi)

theorem OMA.solution : OMA.R_oeis_a007366_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k x hlo hhi _ _ _ _ _ _ _ h47 heq
  apply exclude hlo hhi h47
  exact Set.mem_ofPred.mp (heq.symm.subset (Set.mem_insert _ _))
