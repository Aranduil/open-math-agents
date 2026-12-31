import OMAStatements.S_oeis_a243925

namespace OMA.S_oeis_a243925

def R (x : ℚ) : Prop := ∃ k, x ∈ seen 2 k

variable {x : ℚ}

theorem R.p (h : R x) : R (x + 1) := h.elim fun n hn => ⟨n + 1, .inl (.inr ⟨x, hn, rfl⟩)⟩

theorem R.a (h : R x) (n : ℕ) : R (x + n) := by
  induction n with
  | zero => simpa using h
  | succ n ih => simpa [add_assoc] using ih.p

theorem z : R 0 := by
  have m : R (-2) := ⟨1, .inr ⟨1, ⟨rfl, one_ne_zero⟩, div_one _⟩⟩
  convert m.p.p using 1; norm_num

theorem R.s (h : R x) : R (-2 / x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using z
  · exact h.elim fun n hn => ⟨n + 1, .inr ⟨x, ⟨hn, hx⟩, rfl⟩⟩

-- Round up, so that we need only positive shifts of a negative reciprocal.
theorem A (b : ℕ) : ∀ a : ℤ, 0 < b → 0 ≤ a → R (a / b) := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hb ha
    have p : (0 : ℤ) < b := by omega
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (-a) p.ne')
    have h := Int.emod_lt_of_pos (-a) p
    obtain ⟨q,hq⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr (Int.ediv_nonpos_of_nonpos_of_neg (neg_nonpos.mpr ha) p))
    have e := Int.emod_add_mul_ediv (-a) b
    have m : R (-(r : ℚ)/b) := by
      obtain _ | r := r
      · simpa using z
      convert (ih (r+1) (by omega) (2*b) (by omega) (by omega)).s using 1
      push_cast
      field_simp
    convert m.a q using 1
    rw [show (a : ℚ) = b * (q : ℚ) - r by exact_mod_cast (show a = b * (q : ℤ) - r by rw [← hq, ← hr, mul_neg]; omega)]
    field_simp
    <;> ring

theorem key (x : ℚ) : ∃! n, x ∈ row 2 n := by
  have pos (y : ℚ) (hy : 0 ≤ y) : R y := Rat.num_div_den y ▸ A _ _ y.den_pos (Rat.num_nonneg.mpr hy)
  have h : R x := by
    rcases le_or_gt 0 x with hx | hx
    · exact pos x hx
    convert (pos (-2/x) (div_nonneg_of_nonpos (by norm_num) hx.le)).s using 1
    field_simp
  have l : IsLeast {n | x ∈ seen 2 n} _ := ⟨Nat.sInf_mem h, fun _ => Nat.sInf_le⟩
  exact ⟨_, l, fun _ hn => hn.unique l⟩

end OMA.S_oeis_a243925

theorem OMA.solution : type_of% @OMA.S_oeis_a243925.main := OMA.S_oeis_a243925.key
