import OMAStatements.S_oeis_a092193

/-!
# A092193: one generation dies, and death is inherited

Eswarathasan and Levine's conjecture is about the solution set
`J_p = {k : p ∣ num H(k)}`, and the whole theory of it rests on a *parent-child*
structure: a solution in generation `m + 1` sits above a solution in generation
`m`, its parent being `⌊k/p⌋`.  This reduction cuts exactly along that structure.

* `H2` — **descent.**  If `p ≤ k` and `p ∣ num H(k)`, then `p ∣ num H(⌊k/p⌋)`.
  This is the structural half: the mechanism behind Boyd's model of `J_p`, and a
  statement about a *single* `k` rather than about an infinite set.
* `H1` — **one empty generation.**  For every prime `p` there is some generation
  `M ≥ 1` containing no solution at all.  This is the open half: it says the
  process stops somewhere, which is the real content of the conjecture.

**The passage from those two to finiteness is proved below, not assumed.**  The
glue runs the descent `d` times (`descend`, by induction on `d`): a solution in
generation `M + d` has a parent in generation `M + d - 1`, because
`p^(M+d) ≤ k < p^(M+d+1)` gives `p^(M+d-1) ≤ ⌊k/p⌋ < p^(M+d)`, so iterating lands
a solution inside the *empty* generation `M` — a contradiction.  Hence no
generation beyond `M` contains a solution, the generation set is contained in
`Set.Iio M`, and finiteness follows from `Set.finite_Iio`.  Note that only `H1`
is open: `H2` concerns one `k` at a time and is the known part.

Both hypotheses were checked against exact rational computation of `H(k)` for
`k ≤ 4000`.  **Descent has no counterexample there** — for every prime
`p ≤ 23` and every solution `k ≥ p`, the parent `⌊k/p⌋` is again a solution, with
zero violations.  The solution sets found are `J_3 = {2, 7, 22}`,
`J_5 = {4, 20, 24}`, `J_7 ⊇ {6, 42, 48, 295, 299, 337, 341, 2096, 2390}`,
`J_13 = {12, 156, 168}`, `J_17 = {16, 272, 288}`, `J_19 = {18, 342, 360}`,
`J_23 = {22, 506, 528}`, matching the known values, while `p = 11` is the rich
case with 21 solutions below 4000, spread over generations 1–3
(`3, 7, 10, 77, 80, 84, 87, 110, 113, 117, 120, 848, 852, 856, 882, 888, 958,
962, 966, 1291, 1293`).  The `p = 11` data also shows why `H2` must be stated
only for `k ≥ p`: there `k = 3` and `k = 7` are solutions in generation 1 with no
parent to inherit from.

Source: https://oeis.org/A092193 (Eswarathasan–Levine; Boyd).
-/

namespace OMA.R_oeis_a092193_R1


/-- **One generation is empty.**  The open half. -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → ∃ M : ℕ, 1 ≤ M ∧
    ∀ k : ℕ, p ^ (M - 1) ≤ k → k < p ^ M → ¬ (p : ℤ) ∣ (OMA.S_oeis_a092193.harmonic k).num

/-- **Descent.**  A solution's parent is a solution.  The structural half. -/
def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → ∀ k : ℕ, p ≤ k → (p : ℤ) ∣ (OMA.S_oeis_a092193.harmonic k).num →
    (p : ℤ) ∣ (OMA.S_oeis_a092193.harmonic (k / p)).num

/-- Iterating the descent `d` times drops a solution from generation `M + d`
down into generation `M`. -/
private lemma descend (p : ℕ) (hp : 1 < p)
    (hd : ∀ k : ℕ, p ≤ k → (p : ℤ) ∣ (OMA.S_oeis_a092193.harmonic k).num →
      (p : ℤ) ∣ (OMA.S_oeis_a092193.harmonic (k / p)).num) :
    ∀ d M k : ℕ, 1 ≤ M → p ^ (M + d - 1) ≤ k → k < p ^ (M + d) →
      (p : ℤ) ∣ (OMA.S_oeis_a092193.harmonic k).num →
      ∃ k' : ℕ, p ^ (M - 1) ≤ k' ∧ k' < p ^ M ∧ (p : ℤ) ∣ (OMA.S_oeis_a092193.harmonic k').num := by
  intro d
  induction d with
  | zero =>
    intro M k _ hk1 hk2 hdvd
    exact ⟨k, by simpa using hk1, by simpa using hk2, hdvd⟩
  | succ d ih =>
    intro M k hM hk1 hk2 hdvd
    have he : M + (d + 1) - 1 = M + d := by omega
    rw [he] at hk1
    have hppos : 0 < p := by omega
    have hpow : p ≤ p ^ (M + d) := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (M + d) := Nat.pow_le_pow_right (le_of_lt hp) (by omega)
    have hpk : p ≤ k := le_trans hpow hk1
    have hchild := hd k hpk hdvd
    have hsplit : p ^ (M + d - 1) * p = p ^ (M + d) := by
      rw [← pow_succ]; try congr 1; try omega
    have hlow : p ^ (M + d - 1) ≤ k / p :=
      (Nat.le_div_iff_mul_le hppos).mpr (by omega)
    have hsplit2 : p ^ (M + d) * p = p ^ (M + (d + 1)) := by
      rw [← pow_succ]; try congr 1; try omega
    have hhigh : k / p < p ^ (M + d) :=
      (Nat.div_lt_iff_lt_mul hppos).mpr (by omega)
    exact ih M (k / p) hM hlow hhigh hchild

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a092193.main := by
  intro h1 h2 p hp
  obtain ⟨M, hM1, hMno⟩ := h1 p hp
  refine Set.Finite.subset (Set.finite_Iio M) ?_
  rintro m ⟨hm1, k, hk1, hk2, hdvd⟩
  simp only [Set.mem_Iio]
  by_contra hmM
  push_neg at hmM
  obtain ⟨d, rfl⟩ : ∃ d, m = M + d := ⟨m - M, by omega⟩
  obtain ⟨k', hk'1, hk'2, hk'd⟩ :=
    descend p hp.one_lt (h2 p hp) d M k hM1 hk1 hk2 hdvd
  exact hMno k' hk'1 hk'2 hk'd

end OMA.R_oeis_a092193_R1
