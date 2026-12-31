import OMAReductions.R_arxiv_1804_07104_R1

theorem OMA.solution : OMA.R_arxiv_1804_07104_R1.H1 := by
  intro n s hn hsn hcop hp_center hp_low hp_high
  let f : Fin (2 * n) → Fin (2 * n) := fun k =>
    ⟨if k.val % 2 = 0 then 2 * ((k.val / 2 * s) % n)
     else 2 * n - 1 - 2 * ((k.val / 2 * s) % n), by
      have := Nat.mod_lt (k.val / 2 * s) (by omega : 0 < n)
      split_ifs <;> omega⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hval := congrArg Fin.val hab
    simp only [f] at hval
    have := Nat.mod_lt (a.val / 2 * s) (by omega : 0 < n)
    have := Nat.mod_lt (b.val / 2 * s) (by omega : 0 < n)
    have hmod : (a.val / 2 * s) % n = (b.val / 2 * s) % n := by
      split_ifs at hval <;> omega
    have hdiv : a.val / 2 = b.val / 2 := by
      have h := Nat.ModEq.cancel_right_of_coprime hcop hmod
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
      exact h
    have hpar : a.val % 2 = b.val % 2 := by
      split_ifs at hval <;> omega
    exact Fin.ext (by omega)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), fun k => ?_⟩
  have hrot : (finRotate (2 * n) k).val = (k.val + 1) % (2 * n) := by
    have : ∀ {N} (hN : 2 ≤ N) (k : Fin N), (finRotate N k).val = (k.val + 1) % N := by
      intro N hN k
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
      simp [finRotate_apply, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m + 2)]
    exact this (by omega) k
  change ((f k).val + 1 + ((f (finRotate (2 * n) k)).val + 1)).Prime
  simp only [f, hrot]
  have hr := Nat.mod_lt (k.val / 2 * s) (by omega : 0 < n)
  by_cases hev : k.val % 2 = 0
  · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < 2 * n)]
    have hodd : ¬ (k.val + 1) % 2 = 0 := by omega
    have hdiv : (k.val + 1) / 2 = k.val / 2 := by omega
    simp only [hev, hodd, hdiv, ↓reduceIte]
    convert hp_center using 1; omega
  · have hrot_ev : (k.val + 1) % (2 * n) % 2 = 0 := by
      rw [Nat.mod_mod_of_dvd _ ⟨n, rfl⟩]; omega
    have hstep : ((k.val + 1) % (2 * n) / 2 * s) % n = ((k.val / 2 * s) % n + s) % n := by
      have h1 : (k.val + 1) % (2 * n) / 2 = (k.val / 2 + 1) % n := by
        rw [show k.val + 1 = 2 * (k.val / 2 + 1) by omega, Nat.mul_mod_mul_left,
          Nat.mul_div_cancel_left _ (by omega)]
      rw [h1, Nat.mod_mul_mod, add_mul, one_mul, ← Nat.mod_add_mod]
    simp only [hev, hrot_ev, hstep, ↓reduceIte]
    by_cases hrs : (k.val / 2 * s) % n + s < n
    · rw [Nat.mod_eq_of_lt hrs]
      convert hp_high using 1; omega
    · have hsub : ((k.val / 2 * s) % n + s) % n = (k.val / 2 * s) % n + s - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub]; convert hp_low using 1; omega
