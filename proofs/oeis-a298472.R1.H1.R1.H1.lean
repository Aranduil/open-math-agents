import OMAReductions.R_oeis_a298472_R1_H1_R1

/-!
Consecutive nontrivial binomial coefficients up to 300.

By symmetry and monotonicity up to the middle of each row, a nontrivial
entry is at least the entry in column two. Row 26 already starts its
nontrivial part at 325. The two finite checks below verify coverage of
the remaining rows and identify the adjacent values in the resulting list.
-/

open OMA.S_oeis_a298472

private lemma columnBound {r s : ℕ} (h : 2 ≤ s) (hs : s + 2 ≤ r) :
    r.choose 2 ≤ r.choose s := by
  have left (k : ℕ) (hk : 2 ≤ k) (hm : k ≤ r / 2) : r.choose 2 ≤ r.choose k := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases hm : s ≤ r / 2
  · exact left s h hm
  · rw [← Nat.choose_symm (show s ≤ r by omega)]
    exact left (r - s) (by omega) (by omega)

private def values : List ℕ :=
  [6, 10, 15, 20, 21, 28, 35, 36, 45, 55, 56, 66, 70, 78, 84, 91,
   105, 120, 126, 136, 153, 165, 171, 190, 210, 220, 231, 252, 253, 276, 286, 300]

private lemma rows :
    ∀ r s : Fin 26, 2 ≤ s.val → s.val + 2 ≤ r.val →
      r.val.choose s.val ≤ 300 → values.contains (r.val.choose s.val) = true := by
  decide +kernel

private lemma listed {m : ℕ} (hm : m ≤ 300) (h : IsNontrivialBinomial m) :
    values.contains m = true := by
  obtain ⟨r, s, hlow, hhigh, rfl⟩ := h
  have hr : r < 26 := by
    by_contra! h26
    have bad := (Nat.choose_le_choose 2 h26).trans ((columnBound hlow hhigh).trans hm)
    exact (by decide : ¬ Nat.choose 26 2 ≤ 300) bad
  exact rows ⟨r, hr⟩ ⟨s, by omega⟩ hlow hhigh hm

private lemma adjacent :
    ∀ n : Fin 301, values.contains n.val = true → values.contains (n.val - 1) = true →
      n.val = 21 ∨ n.val = 36 ∨ n.val = 56 ∨ n.val = 253 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a298472_R1_H1_R1.H1 := by
  rintro n hn ⟨h, hprev⟩
  have pair := adjacent ⟨n, by omega⟩ (listed hn h) (listed (by omega) hprev)
  exact pair.imp_right fun rest => rest.imp_right fun last =>
    last.imp_right fun h253 => Or.inl h253
