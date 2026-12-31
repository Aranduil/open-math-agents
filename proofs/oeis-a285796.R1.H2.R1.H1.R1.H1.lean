import OMAReductions.R_oeis_a285796_R1_H2_R1_H1_R1

-- Credit: @SultanovIlnur for the original proof of this step (PR #368104).
-- Credit: @kimihiro64 for the distinct-prime product construction.
-- Credit: @qwe75983 for the minFac test and finite cover on the adjacent interval.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cc55850b042150a1ea212e7a5b7a43206c4cd56a/proofs/oeis-a285796.R1.H2.R1.H1.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8735b06f49f063a24f8ff99b7ad71773608938f9/proofs/oeis-a285796.R1.H2.R1.H1.R1.H1.lean

/-!
For the even inputs from 2026 to 3024, six possible first summands
suffice. Check both summands inside Lean, including their primality
certificates. Neither of the two extra exclusions is needed.
-/

open ArithmeticFunction

private def test (m : ℕ) : Bool :=
  let p := m.minFac
  let q := m / p
  decide (1 < m ∧ p < q ∧ 2 ≤ q ∧ q.minFac = q)

private lemma sound {m : ℕ} (h : test m = true) : 0 < m ∧ moebius m = 1 := by
  unfold test at h
  obtain ⟨hm, lt, hq⟩ := of_decide_eq_true h
  have hp := Nat.minFac_prime hm.ne'
  have prime := Nat.prime_def_minFac.mpr hq
  have e := isMultiplicative_moebius.map_mul_of_coprime ((Nat.coprime_primes hp prime).mpr lt.ne)
  rw [Nat.mul_div_cancel' (Nat.minFac_dvd m), moebius_apply_prime hp,
    moebius_apply_prime prime] at e
  exact ⟨by omega, by simpa using e⟩

private def covered (n : ℕ) : Bool :=
  [835, 933, 737, 427, 1513, 1921].any fun a => test (n - a) && test a

private lemma checked :
    (List.range 500).all (fun i => covered (2026 + 2 * i)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a285796_R1_H2_R1_H1_R1.H1 := by
  intro n lo hi even _ _
  let i := (n - 2026) / 2
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr (by dsimp [i]; omega))
  change covered (2026 + 2 * i) = true at h
  rw [show 2026 + 2 * i = n by dsimp [i]; omega, covered] at h
  obtain ⟨a, _, hab⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at hab
  obtain ⟨pa, ma⟩ := sound hab.2
  obtain ⟨pb, mb⟩ := sound hab.1
  exact ⟨a, n - a, pa, pb, by omega, ma, mb⟩
