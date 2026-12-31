import OMAReductions.R_oeis_a034878_R2_H2_R1_H2_R1_H2_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A034878
namespace OMA.FactorialBlock

/-- A prime factor of a product of factorials forces its entire factorial. -/
theorem forced {p : ℕ} (hp : p.Prime) (l : List ℕ) (h : p ∣ (l.map Nat.factorial).prod) :
    p.factorial ∣ (l.map Nat.factorial).prod := by
  induction l with
  | nil => exact (hp.not_dvd_one h).elim
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons] at h ⊢
    rcases hp.dvd_mul.mp h with ha | hl
    · exact dvd_mul_of_dvd_left (Nat.factorial_dvd_factorial (hp.dvd_factorial.mp ha)) _
    · exact dvd_mul_of_dvd_right (ih hl) _

theorem extend (k d j : ℕ) (h : d ≤ j) :
    k.descFactorial d ∣ k.descFactorial j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih =>
    rw [Nat.descFactorial_succ]
    exact dvd_mul_of_dvd_right ih _

local instance (priority := 1100) (n : ℕ) : Decidable n.Prime := Nat.decidablePrime' n

-- Find a prime immediately before a block whose product fails the test.
-- Every prime-free block with the same right endpoint is contained in it.
set_option maxHeartbeats 2500000 in
theorem obstruction {k d : ℕ} (lo : 2 ≤ k) (hi : k ≤ 901)
    (gap : ∀ q : ℕ, k - d < q → q ≤ k → ¬ q.Prime) :
    ¬ (20 : ℕ).factorial ∣ k.descFactorial d := by
  have tab : ∀ i : Fin 900, ∃ j : Fin 18, (i.val + 2 - j.val).Prime ∧
      ¬ (20 : ℕ).factorial ∣ (i.val + 2).descFactorial j.val := by
    decide +kernel
  obtain ⟨j, hj⟩ := tab ⟨k - 2, by omega⟩
  change (k - 2 + 2 - j.val).Prime ∧
      ¬ (20 : ℕ).factorial ∣ (k - 2 + 2).descFactorial j.val at hj
  rw [Nat.sub_add_cancel lo] at hj
  have hd : d ≤ j.val := by
    have hpos := hj.1.pos
    by_contra! h
    exact gap (k - j.val) (by omega) (by omega) hj.1
  exact fun h => hj.2 (dvd_trans h (extend k d j.val hd))

theorem endpoints :
    ((19 : ℕ).factorial ∣ (540 : ℕ).descFactorial 17 ∧
      ∀ i : Fin 17, ¬ (540 - i.val).Prime) ∧
    ((20 : ℕ).factorial ∣ (902 : ℕ).descFactorial 15 ∧
      ∀ i : Fin 15, ¬ (902 - i.val).Prime) := by
  decide +kernel

end OMA.FactorialBlock

theorem OMA.solution : OMA.R_oeis_a034878_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro k d _ hi lo _ _ gap large jp
  obtain ⟨p, hp, hdiv, hgt⟩ := large
  obtain ⟨l, hl⟩ := jp
  refine (OMA.FactorialBlock.obstruction (k := k) (d := d) (by omega) (by omega) gap ?_).elim
  rw [← hl] at hdiv ⊢
  exact dvd_trans (Nat.factorial_dvd_factorial (by omega : 20 ≤ p))
    (OMA.FactorialBlock.forced hp l hdiv)
