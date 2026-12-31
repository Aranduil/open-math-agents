import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H2_R1_H1_R1_H2_R1

-- Credit: @TurtlesMaster1
-- Source: proofs/wp-erdos-mollin-walsh-conjecture.R1.H1.R2.H2.R1.H1.R1.H1.lean

namespace OMA.Sol_emw_H2_H1

private def witList : List (ℕ × ℕ) :=
  [(3, 0), (4109, 233), (11, 0), (3, 0), (5, 0), (7, 0), (3, 0), (19, 1),
   (137913, 7199), (3, 0), (137, 7), (17, 0), (3, 0), (11, 0), (5, 0), (3, 0),
   (12311, 593), (21, 1), (3, 0), (5, 0), (15732537, 731153), (3, 0), (1729, 79),
   (7204587, 326471), (3, 0), (157, 7), (7, 0), (3, 0), (17, 0), (5, 0), (3, 0),
   (19, 0), (13, 0), (3, 0), (5, 0), (11, 0), (3, 0), (4968539, 203009)]

private abbrev CheckJ (j : ℕ) : Prop :=
  let d := 8 * (j + 37) + 7
  let w := witList.getD j (0, 0)
  (w.2 = 0 ∧ 2 ≤ w.1 ∧ w.1 < d ∧ d % w.1 = 0) ∨
  (w.1 * w.1 = 2 + d * (w.2 * w.2) ∧ w.2 % d ≠ 0)

set_option maxRecDepth 4000 in
private lemma check_all : ∀ j < 38, CheckJ j := by decide

end OMA.Sol_emw_H2_H1

open OMA.Sol_emw_H2_H1 in
theorem OMA.solution : OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro d hlo hhi hd hmod8 _ _ hall
  exfalso
  have hj : d / 8 - 37 < 38 := by omega
  have hd_eq : 8 * (d / 8 - 37 + 37) + 7 = d := by omega
  have hchk := check_all (d / 8 - 37) hj
  rcases hw : witList.getD (d / 8 - 37) (0, 0) with ⟨a, b⟩
  unfold CheckJ at hchk
  rw [hw, hd_eq] at hchk
  dsimp only at hchk
  rcases hchk with ⟨_, ha2, halt, hdiv⟩ | ⟨heq, hndiv⟩
  · have hdvd : a ∣ d := Nat.dvd_of_mod_eq_zero hdiv
    rcases hd.eq_one_or_self_of_dvd a hdvd with h1 | hself <;> omega
  · have hpell : a ^ 2 = 2 + d * b ^ 2 := by nlinarith
    have hdvd : d ∣ b := hall a b hpell
    exact hndiv (Nat.mod_eq_zero_of_dvd hdvd)
