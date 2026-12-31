import OMAReductions.R_oeis_a247225_R1_H2_R1
import Mathlib

/-!
# Local existence for the greedy sequence A247225

The three most recent entries stay pairwise coprime and greater than one.
An arbitrarily high power of the oldest of the three shares its factors and
avoids both newer entries. Taking it above the sum of the history guarantees
that the set defining the next entry is nonempty.
-/

open OMA.S_oeis_a247225

private def tripleOK (l : List ℕ) : Prop :=
  1 < l.getD 0 0 ∧ 1 < l.getD 1 0 ∧ 1 < l.getD 2 0 ∧
  Nat.Coprime (l.getD 0 0) (l.getD 1 0) ∧
  Nat.Coprime (l.getD 2 0) (l.getD 0 0 * l.getD 1 0)

private lemma greedySpec {l : List ℕ} (h : tripleOK l) :
    0 < next l ∧ next l ∉ l ∧ 1 < Nat.gcd (next l) (l.getD 2 0) ∧
    Nat.Coprime (next l) (l.getD 0 0 * l.getD 1 0) := by
  obtain ⟨_, _, ht, _, hc⟩ := h
  let a := l.getD 2 0
  have hbig : l.sum < a ^ (l.sum + 1) :=
    (Nat.lt_succ_self l.sum).trans (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left ht _))
  have hg : Nat.gcd (a ^ (l.sum + 1)) a = a :=
    Nat.gcd_eq_right (dvd_pow_self a (Nat.succ_ne_zero _))
  refine Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m a ∧
    Nat.Coprime m (l.getD 0 0 * l.getD 1 0)}) ⟨a ^ (l.sum + 1), ?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (Nat.zero_le _) hbig
  · exact fun hm => hbig.not_ge (List.le_sum_of_mem hm)
  · rw [hg]
    exact ht
  · exact hc.pow_left _

private lemma tripleOK_terms (k : ℕ) : tripleOK (terms k) := by
  induction k with
  | zero =>
    simp only [terms, tripleOK]
    decide
  | succ k ih =>
    obtain ⟨hp, _, hg, hc⟩ := greedySpec ih
    obtain ⟨h₀, h₁, _, hcop, _⟩ := ih
    obtain ⟨hc₀, hc₁⟩ := Nat.coprime_mul_iff_right.mp hc
    simp only [tripleOK, terms, List.getD_cons_zero, List.getD_cons_succ]
    exact ⟨hg.trans_le (Nat.gcd_le_left _ hp), h₀, h₁, hc₀,
      hc₁.symm.mul_right hcop.symm⟩

theorem OMA.solution : OMA.R_oeis_a247225_R1_H2_R1.H1 := by
  intro k
  have h := tripleOK_terms k
  exact ⟨h.2.2.2.2, greedySpec h⟩
