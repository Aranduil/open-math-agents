import OMAReductions.R_oeis_a290015_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- Each summand is bounded by p. In particular, the square and
   fourth power bound the bases, while the eleventh power bounds l. -/

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_oeis_a290015_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p b c l hlo hhi _ hb hc hl hl5 h₁ h₂
  have bound (x m i : ℕ) (h : p = ∑ j ∈ Finset.range m, x ^ j) (hi : i < m) :
      x ^ i ≤ 1200 := by
    calc
      _ ≤ ∑ j ∈ Finset.range m, x ^ j :=
        Finset.single_le_sum (f := fun j => x ^ j) (fun j _ => Nat.zero_le _)
          (Finset.mem_range.mpr hi)
      _ = p := h.symm
      _ ≤ 1200 := by omega
  have hb' : b < 35 := by
    by_contra! h
    have := (Nat.pow_le_pow_left h 2).trans (bound b 3 2 h₁ (by decide))
    norm_num at this
  have hc' : c < 6 := by
    by_contra! h
    have := (Nat.pow_le_pow_left h 4).trans (bound c l 4 h₂ hl5)
    norm_num at this
  have hl' : l < 12 := by
    by_contra! h
    have := (Nat.pow_le_pow_left hc 11).trans (bound c l 11 h₂ h)
    norm_num at this
  have check : ∀ d : Fin 12, ∀ y : Fin 6, ∀ x : Fin 35,
      ¬ (5 ≤ d.val ∧ d.val.Prime ∧ 2 ≤ y.val ∧ 2 ≤ x.val ∧
        600 < (∑ i ∈ Finset.range d.val, y.val ^ i) ∧
        (∑ i ∈ Finset.range d.val, y.val ^ i) ≤ 1200 ∧
        (∑ i ∈ Finset.range 3, x.val ^ i) = (∑ i ∈ Finset.range d.val, y.val ^ i)) := by
    decide +kernel
  subst p
  exact (check ⟨l, hl'⟩ ⟨c, hc'⟩ ⟨b, hb'⟩
    ⟨hl5, hl, hc, hb, h₂ ▸ hlo, h₂ ▸ hhi, h₂⟩).elim
