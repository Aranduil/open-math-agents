import OMAReductions.R_oeis_a285797_R1_H4_R1_H2_R1

-- Credit: @vavo

-- Odd prime test from @emirhanbakir, https://github.com/lefttosolve2/open-math-agents/pull/368319
private def noDivOdd (n : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => decide (n % (2 * j + 3) ≠ 0) && noDivOdd n j

private theorem noDivOdd_sound (n : ℕ) :
    ∀ k, noDivOdd n k = true → ∀ j, j < k → n % (2 * j + 3) ≠ 0
  | 0, _, _, hj => by omega
  | k + 1, h, j, hj => by
      simp only [noDivOdd, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hjk : j = k
      · subst hjk; exact h.1
      · exact noDivOdd_sound n k h.2 j (by omega)

private def isOddPrime47 (n : ℕ) : Bool :=
  decide (2 < n) && decide (n < 2209) && decide (n % 2 ≠ 0) && noDivOdd n 23

private theorem isOddPrime47_prime (n : ℕ) (h : isOddPrime47 n = true) : n.Prime := by
  simp only [isOddPrime47, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hgt, hlt⟩, hodd⟩, hnd⟩
  by_contra hnp
  have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_two : 2 ≤ n.minFac := hmf_prime.two_le
  have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmf_lt : n.minFac < 47 := by nlinarith
  have hmf_odd : n.minFac % 2 = 1 := by
    by_contra hev
    have h2 : 2 ∣ n.minFac := by omega
    have h2n : 2 ∣ n := dvd_trans h2 hmf_dvd
    omega
  have hmf_ge3 : 3 ≤ n.minFac := by omega
  set j := (n.minFac - 3) / 2
  have hj_lt : j < 23 := by omega
  have hj_eq : 2 * j + 3 = n.minFac := by omega
  have hndj := noDivOdd_sound n 23 hnd j hj_lt
  rw [hj_eq] at hndj
  exact hndj (Nat.dvd_iff_mod_eq_zero.mp hmf_dvd)

private def leftPrime : Array ℕ := #[83, 61, 71, 53, 73, 53, 59, 61, 59, 53, 67, 61, 53, 79, 53, 71, 61, 53, 59, 61, 53, 71, 61, 53, 53, 61, 61, 53, 73, 59, 71, 67, 59, 53, 67, 53, 71, 61, 73, 59, 73, 59, 53, 67, 53, 83, 61, 53, 53, 61, 53, 89, 61, 59, 59, 67, 59, 59, 67, 53, 71, 61, 79, 59, 73, 53, 59, 61, 53, 53, 61, 59, 53, 67, 61, 83, 79, 53, 53, 61, 61, 71, 73, 53, 53, 61, 61, 71, 73, 53, 53, 61, 53, 89, 61, 73, 59, 73, 59, 53, 67, 61, 59, 79, 53, 53, 61, 61, 53, 73, 53, 71, 61, 59, 83, 67, 59, 53, 67, 59, 53, 67, 53, 83, 61, 53, 59, 61, 53, 59, 61, 59, 71, 67, 53, 53, 61, 59, 53, 67, 61, 59, 79, 53, 71, 61, 59, 83, 67, 71]

private def good (i : ℕ) : Prop := let u := leftPrime.getD i 0;
    let v := 604 + 4*i - u;
    isOddPrime47 u = true ∧ isOddPrime47 v = true ∧ u ≠ 2 ∧ v ≠ 2 ∧ 604 + 4*i = u + v

private theorem ok0 : ∀ i : Fin 15, good (0+i.val) := by
  unfold good
  decide +kernel

private theorem ok1 : ∀ i : Fin 15, good (15+i.val) := by
  unfold good
  decide +kernel

private theorem ok2 : ∀ i : Fin 15, good (30+i.val) := by
  unfold good
  decide +kernel

private theorem ok3 : ∀ i : Fin 15, good (45+i.val) := by
  unfold good
  decide +kernel

private theorem ok4 : ∀ i : Fin 15, good (60+i.val) := by
  unfold good
  decide +kernel

private theorem ok5 : ∀ i : Fin 15, good (75+i.val) := by
  unfold good
  decide +kernel

private theorem ok6 : ∀ i : Fin 15, good (90+i.val) := by
  unfold good
  decide +kernel

private theorem ok7 : ∀ i : Fin 15, good (105+i.val) := by
  unfold good
  decide +kernel

private theorem ok8 : ∀ i : Fin 15, good (120+i.val) := by
  unfold good
  decide +kernel

private theorem ok9 : ∀ i : Fin 15, good (135+i.val) := by
  unfold good
  decide +kernel

private theorem pairs (i : Fin 150) : good i.val := by
  by_cases h0 : i.val < 15
  · have h := ok0 ⟨i.val - 0, by omega⟩
    have he : 0 + (i.val - 0) = i.val := by omega
    exact he ▸ (show good (0 + (i.val - 0)) from h)
  by_cases h1 : i.val < 30
  · have h := ok1 ⟨i.val - 15, by omega⟩
    have he : 15 + (i.val - 15) = i.val := by omega
    exact he ▸ (show good (15 + (i.val - 15)) from h)
  by_cases h2 : i.val < 45
  · have h := ok2 ⟨i.val - 30, by omega⟩
    have he : 30 + (i.val - 30) = i.val := by omega
    exact he ▸ (show good (30 + (i.val - 30)) from h)
  by_cases h3 : i.val < 60
  · have h := ok3 ⟨i.val - 45, by omega⟩
    have he : 45 + (i.val - 45) = i.val := by omega
    exact he ▸ (show good (45 + (i.val - 45)) from h)
  by_cases h4 : i.val < 75
  · have h := ok4 ⟨i.val - 60, by omega⟩
    have he : 60 + (i.val - 60) = i.val := by omega
    exact he ▸ (show good (60 + (i.val - 60)) from h)
  by_cases h5 : i.val < 90
  · have h := ok5 ⟨i.val - 75, by omega⟩
    have he : 75 + (i.val - 75) = i.val := by omega
    exact he ▸ (show good (75 + (i.val - 75)) from h)
  by_cases h6 : i.val < 105
  · have h := ok6 ⟨i.val - 90, by omega⟩
    have he : 90 + (i.val - 90) = i.val := by omega
    exact he ▸ (show good (90 + (i.val - 90)) from h)
  by_cases h7 : i.val < 120
  · have h := ok7 ⟨i.val - 105, by omega⟩
    have he : 105 + (i.val - 105) = i.val := by omega
    exact he ▸ (show good (105 + (i.val - 105)) from h)
  by_cases h8 : i.val < 135
  · have h := ok8 ⟨i.val - 120, by omega⟩
    have he : 120 + (i.val - 120) = i.val := by omega
    exact he ▸ (show good (120 + (i.val - 120)) from h)
  by_cases h9 : i.val < 150
  · have h := ok9 ⟨i.val - 135, by omega⟩
    have he : 135 + (i.val - 135) = i.val := by omega
    exact he ▸ (show good (135 + (i.val - 135)) from h)
  omega

private theorem oneFactor {p : ℕ} (hp : p.Prime) : Odd p.primeFactors.card := by
  rw [hp.primeFactors, Finset.card_singleton]
  exact ⟨0, rfl⟩

theorem OMA.solution : OMA.R_oeis_a285797_R1_H4_R1_H2_R1.H1 := by
  intro n lo hi hm
  let i : Fin 150 := ⟨(n - 604) / 4, by omega⟩
  have eq : 604 + 4*i.val = n := by dsimp [i]; omega
  have h := pairs i
  unfold good at h
  try dsimp only at h
  rw [eq] at h
  obtain ⟨tu, tv, nu, nv, sum⟩ := h
  have hu := isOddPrime47_prime _ tu
  have hv := isOddPrime47_prime _ tv
  refine ⟨_, _, hu.odd_of_ne_two nu, hv.odd_of_ne_two nv, hu.squarefree, hv.squarefree, ?_⟩
  left
  exact ⟨oneFactor hu, oneFactor hv, sum⟩
