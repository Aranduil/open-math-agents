import OMAStatements.S_mo_161931
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_161931.main := by
  intro q _ hq
  intro base twins germain both twinFraction baseFraction
  have hp : q.Prime := Fact.out
  have n2 : (2 : ZMod q) ≠ 0 := by
    have : ((2:ℕ) : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; intro h; have := Nat.le_of_dvd (by norm_num) h; omega
    simpa using this
  have n3 : (3 : ZMod q) ≠ 0 := by
    have : ((3:ℕ) : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; intro h; have := Nat.le_of_dvd (by norm_num) h; omega
    simpa using this
  have e1 : ∀ x : ZMod q, x + 2 = 0 ↔ x = -2 := fun x => by rw [eq_neg_iff_add_eq_zero]
  have e2 : ∀ x : ZMod q, 2 * x + 1 = 0 ↔ x = -(2⁻¹) := fun x => by
    constructor
    · intro h; field_simp; linear_combination h
    · intro h; subst h; field_simp; ring
  have d1 : (-2 : ZMod q) ≠ 0 := neg_ne_zero.mpr n2
  have d2 : (-(2:ZMod q)⁻¹) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero n2)
  have d3 : (-2 : ZMod q) ≠ -(2⁻¹) := by
    intro h
    apply n3
    field_simp at h
    linear_combination -h
  have hb : base = ({0} : Finset (ZMod q))ᶜ := by ext x; simp [base]
  have ht : twins = ({0, -2} : Finset (ZMod q))ᶜ := by
    ext x; simp [twins, base, e1]; try tauto
  have hg : germain = ({0, -(2⁻¹)} : Finset (ZMod q))ᶜ := by
    ext x; simp [germain, base, e2]; try tauto
  have hbo : both = ({0, -2, -(2⁻¹)} : Finset (ZMod q))ᶜ := by
    ext x; simp [both, twins, base, e1, e2]; try tauto
  have cq : Fintype.card (ZMod q) = q := ZMod.card q
  have c1 : base.card = q - 1 := by
    rw [hb, Finset.card_compl, cq]; simp
  have c2 : twins.card = q - 2 := by
    rw [ht, Finset.card_compl, cq, Finset.card_pair (Ne.symm d1)]
  have c3 : germain.card = q - 2 := by
    rw [hg, Finset.card_compl, cq, Finset.card_pair (Ne.symm d2)]
  have c4 : both.card = q - 3 := by
    rw [hbo, Finset.card_compl, cq, Finset.card_insert_of_notMem, Finset.card_pair d3]
    · simp [d1.symm, d2.symm, d3]
  have r1 : ((q - 1 : ℕ) : ℝ) = q - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have r2 : ((q - 2 : ℕ) : ℝ) = q - 2 := by rw [Nat.cast_sub (by omega)]; simp
  have r3 : ((q - 3 : ℕ) : ℝ) = q - 3 := by rw [Nat.cast_sub (by omega)]; simp
  have hq5 : (5 : ℝ) ≤ q := by exact_mod_cast hq
  simp only [twinFraction, baseFraction, c1, c2, c3, c4, r1, r2, r3]
  have a2 : (q:ℝ) - 2 ≠ 0 := by linarith
  have a1 : (q:ℝ) - 1 ≠ 0 := by linarith
  constructor
  · field_simp; ring
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
