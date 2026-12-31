import OMAReductions.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R2_H2_R1_H2_R1

-- Credit: @yi908478-oss
-- Extends the finite Goldbach checks of @AlAntonov and the preceding
-- interval. No restriction on small aliquot preimages is needed.
namespace PrimeWindow

private def first : List ℕ :=
  [3, 3, 5, 3, 3, 7, 3, 7, 5, 3, 3, 7, 5, 3, 5, 3, 3, 5, 3, 3,
   7, 5, 19, 5, 3, 3, 5, 5, 13, 13, 3, 3, 7, 3, 7, 11, 3, 7, 5, 3,
   3, 7, 5, 3, 5, 11, 3, 5, 3, 7, 11, 3, 7, 11, 3, 3, 5, 5, 3, 5,
   11, 3, 7, 5, 3, 7, 3, 7, 5, 3, 7, 11, 5, 19, 13, 3, 3, 5, 5, 13,
   13, 3, 7, 5, 29, 3, 5, 5, 3, 7, 3, 7, 5, 3, 3, 7, 5, 19, 5, 5,
   13, 5, 17, 3, 5, 11, 3, 5, 3, 3, 7, 5, 19, 5, 3, 3, 7, 11, 3, 7,
   3, 3, 7, 3, 3, 7, 5, 19, 13, 3, 7, 11, 17, 19, 5, 3, 7, 11, 5, 3,
   7, 3, 7, 5, 17, 3, 7, 5, 3, 5, 3, 7, 5, 3, 7, 11, 3, 7, 11, 3,
   3, 7, 5, 3, 5, 11, 13, 5, 5, 3, 7, 3, 7, 11, 5, 19, 5, 17, 3, 7,
   3, 7, 5, 3, 3, 7, 3, 7, 5, 5, 13, 5, 5, 13, 13, 3, 7, 11, 5, 19,
   13, 3, 7, 11, 3, 3, 5, 11, 3, 7, 11, 31]

private def trial (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 900) &&
    (List.range 28).all fun i => decide (n < (i+2)^2 ∨ n % (i+2) ≠ 0)

private theorem sound (n : ℕ) (h : trial n = true) : n.Prime := by
  unfold trial at h
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hl, hu⟩, ht⟩ := h
  by_contra hn
  have hd := Nat.minFac_prime (n := n) (by omega)
  have he := hd.two_le
  have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hn
  have hb : n.minFac < 30 := by
    by_contra! hc
    have hm := Nat.pow_le_pow_left hc 2
    norm_num at hm
    omega
  have hf := ht (n.minFac - 2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel he, decide_eq_true_eq] at hf
  exact (hf.resolve_left (not_lt.mpr hs)) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem witnesses :
    ∀ i : Fin 4, ∀ j : Fin 53,
      let n := 53 * i.val + j.val
      let p := first.getD n 0
      trial p = true ∧ trial (10 + 4*n - p) = true ∧ p < 10 + 4*n - p ∧ p ≤ 31 := by
  decide +kernel

theorem cover (m : ℕ) (hl : 11 ≤ m) (hu : m ≤ 858) (hr : m % 4 = 3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ m = 1 + p + q ∧ p ≤ 31 := by
  let n := (m - 11) / 4
  have h := witnesses ⟨n / 53, by dsimp [n]; omega⟩ ⟨n % 53, by omega⟩
  dsimp only at h
  rw [show 53 * (n / 53) + n % 53 = n by omega] at h
  refine ⟨first.getD n 0, 10 + 4*n - first.getD n 0,
    sound _ h.1, sound _ h.2.1, h.2.2.1, ?_, h.2.2.2⟩
  dsimp [n] at *
  omega

theorem sharp (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : 855 = 1 + p + q) :
    31 ≤ p := by
  have small : ∀ a : Fin 31, a.val.Prime → ¬ (854 - a.val).Prime := by decide +kernel
  by_contra! hn
  have hq' : q = 854 - p := by omega
  rw [hq'] at hq
  exact small ⟨p, hn⟩ hp hq

end PrimeWindow

theorem OMA.solution :
    OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro m hl hu hr _
  obtain ⟨p, q, hp, hq, hpq, he, _⟩ := PrimeWindow.cover m (by omega) hu hr
  exact ⟨p, q, hp, hq, hpq, he⟩
