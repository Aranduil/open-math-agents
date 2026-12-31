import OMAReductions.R_oeis_a083339_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-!
Only the difference n - p matters. Every positive multiple of four up to
1200 splits into two primes with one summand at most 73.
-/

namespace OMA.FourSplits

private def small (r : ℕ) : Bool :=
  if r ≤ 34 then decide r.Prime else decide (r.gcd (Nat.factorial 34) = 1)

private theorem sound {r : ℕ} (hr : r ≤ 1200) (h : small r = true) : r.Prime := by
  by_cases hs : r ≤ 34
  · simpa [small, hs] using h
  have hg : r.gcd (Nat.factorial 34) = 1 := by simpa [small, hs] using h
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro d hd hle hdvd
  have hb : r.sqrt < 35 := Nat.sqrt_lt.mpr (by omega)
  have he := Nat.dvd_gcd hdvd (Nat.dvd_factorial (by omega) (show d ≤ 34 by omega))
  rw [hg] at he
  have := Nat.eq_one_of_dvd_one he
  omega

private def choices : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 47, 73]

private theorem splits : ∀ i : Fin 300,
    choices.any (fun q => decide q.Prime && small (4 * (i.val + 1) - q)) = true := by
  decide +kernel

end OMA.FourSplits

theorem OMA.solution : OMA.R_oeis_a083339_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n p _ hi _ _ _ lt congr
  let i : Fin 300 := ⟨(n - p) / 4 - 1, by omega⟩
  have eq : 4 * (i.val + 1) = n - p := by dsimp [i]; omega
  have h := OMA.FourSplits.splits i
  simp only [eq, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨q, _, hq, hs⟩ := h
  have hr := OMA.FourSplits.sound (r := n - p - q) (by omega) hs
  have := hr.pos
  exact ⟨q, n - p - q, hq, hr, by omega⟩
