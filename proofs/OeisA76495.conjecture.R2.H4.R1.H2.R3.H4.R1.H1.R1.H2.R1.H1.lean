import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H4_R1_H1_R1_H2_R1

/-!
The leaf recurrence for the weighted matching polynomial in Synthetic Arithmetic
Cohomology I (Synthetic Riemann--Roch for a forest) provides a family of divisors
of Mersenne numbers. Take the path with initial width 3, subsequent widths 5
and edge energies 4. Unmatched and matched terminal vertices contribute 5 and
-4 respectively. Only the polynomial recurrence is needed here.
At length 8 it gives 43691. Throughout the progression of lengths 8 + 90t it
gives the same obstruction to the quotient 185, using the Jacobi square test
as in the sibling reduction OeisA76495.conjecture.R2.H4.R1.H2.R3.H2.R1.
See also Alekseyev, arXiv:2601.17832v2, section 3.3 on quadratic residue tests.
-/

namespace SigmaFivePath

/-- Consecutive path values starting with the empty path and the first vertex. -/
private def path : ℕ → ℕ × ℕ
  | 0 => (1, 3)
  | j+1 => let v := path j; (v.2, 5*v.2 - 4*v.1)

private lemma path_formula (j : ℕ) :
    3*(path j).1 = 2*4^j+1 ∧ 3*(path j).2 = 8*4^j+1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    simp only [path, pow_succ]
    omega

private lemma path_dvd (j : ℕ) : (path j).1 ∣ 2^(2*(2*j+1))-1 := by
  have h : (path j).1 ∣ 2^(2*j+1)+1 := by
    refine ⟨3, ?_⟩
    rw [mul_comm _ 3, (path_formula j).1, pow_succ, pow_mul]
    ring
  apply h.trans
  rw [mul_comm 2 (2*j+1), pow_mul, pow_two]
  refine ⟨2^(2*j+1)-1, ?_⟩
  rw [Nat.mul_sub, mul_one, add_mul, one_mul]
  omega

private lemma obstruction (t : ℕ) :
    jacobiSym (-1850) (path (8+90*t)).1 = -1 := by
  have hp : 4^(8+90*t) ≡ 4^8 [MOD 22200] := by
    induction t with
    | zero => exact Nat.ModEq.refl _
    | succ t ih =>
      rw [Nat.mul_succ, ← add_assoc, pow_add]
      exact (ih.mul_right (4^90)).trans (by decide +kernel)
  rw [Nat.ModEq] at hp
  have hf := (path_formula (8+90*t)).1
  have hr : (path (8+90*t)).1 % 7400 = 6691 := by omega
  have ho : Odd (path (8+90*t)).1 := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.mod_right _ ho]
  change jacobiSym (-1850) ((path (8+90*t)).1 % 7400) = -1
  rw [hr]
  norm_num

private lemma excludeIndex {n s : ℕ} (t : ℕ) (hd : 2*(2*(8+90*t)+1) ∣ n)
    (hs : 2^n-1 ∣ 185*s^2+10) : False := by
  let m := (path (8+90*t)).1
  have hm : m ∣ 185*s^2+10 :=
    (path_dvd _).trans ((Nat.pow_sub_one_dvd_pow_sub_one 2 hd).trans hs)
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one (obstruction t)
  refine ⟨(185 : ZMod m)*s, ?_⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hm
  push_cast at hz ⊢
  linear_combination -(185 : ZMod m)*hz

private lemma small_index {b : ℕ} (hl : 16 ≤ b) (hu : b ≤ 30)
    (hc : Nat.Coprime (2*3*5*7*11*13*19*23*29*37*41) b) : b = 17 := by
  revert hc
  interval_cases b <;> decide +kernel

end SigmaFivePath

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H4_R1_H1_R1_H2_R1.H1 := by
  intro a s hlo hhi hd hc _ _ _ hs
  have hi := SigmaFivePath.small_index (by omega) (by omega) hc
  have ha : a = 339 := by omega
  subst a
  exact (SigmaFivePath.excludeIndex 0 (by decide) hs).elim
