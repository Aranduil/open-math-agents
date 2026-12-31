import OMAStatements.S_mo_147431_c2

open OMA.S_mo_147431_c2
open scoped Classical

private theorem gapDvd {t u i j d : ℕ} (hij : i ≤ j)
    (h : Nat.Coprime (d ^ 4) t) (hi : d ^ 4 ∣ t * i + u)
    (hj : d ^ 4 ∣ t * j + u) : d ^ 4 ∣ j - i := by
  have hs : d ^ 4 ∣ (t * j + u) - (t * i + u) := Nat.dvd_sub hj hi
  rw [Nat.add_sub_add_right, ← Nat.mul_sub] at hs
  exact h.dvd_of_dvd_mul_left hs

private theorem badCard (t u m d : ℕ) (hc : Nat.Coprime t u) (hd : 2 ≤ d) :
    ((Finset.range m).filter fun j => d ^ 4 ∣ t * j + u).card ≤ m / d ^ 4 + 1 := by
  classical
  have hp : 0 < d ^ 4 := by positivity
  rw [← Finset.card_range (m / d ^ 4 + 1)]
  apply Finset.card_le_card_of_injOn (fun j => j / d ^ 4)
  · intro i hi
    change i / d ^ 4 ∈ Finset.range (m / d ^ 4 + 1)
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)))
  · intro i hi j hj he
    change i / d ^ 4 = j / d ^ 4 at he
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have hcop : Nat.Coprime (d ^ 4) t := by
      rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.dvd_one.mp
      rw [← hc.gcd_eq_one]
      apply Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
      have h₁ := (Nat.gcd_dvd_left (d ^ 4) t).trans hi'
      have h₂ : (d ^ 4).gcd t ∣ t * i :=
        (Nat.gcd_dvd_right (d ^ 4) t).trans (Nat.dvd_mul_right t i)
      simpa using Nat.dvd_sub h₁ h₂
    have hf (a b : ℕ) (hab : a ≤ b) (ha : d ^ 4 ∣ t * a + u)
        (hb : d ^ 4 ∣ t * b + u) (heq : a / d ^ 4 = b / d ^ 4) : a = b := by
      have hab' := gapDvd hab hcop ha hb
      have hlt : b - a < d ^ 4 := by
        have h₁ := Nat.mod_add_div a (d ^ 4)
        have h₂ := Nat.mod_add_div b (d ^ 4)
        have h₃ := Nat.mod_lt b hp
        rw [heq] at h₁
        calc
          b - a = (b % d ^ 4 + d ^ 4 * (b / d ^ 4)) -
              (a % d ^ 4 + d ^ 4 * (b / d ^ 4)) := congrArg₂ Nat.sub h₂.symm h₁.symm
          _ = b % d ^ 4 - a % d ^ 4 := Nat.add_sub_add_right ..
          _ ≤ b % d ^ 4 := Nat.sub_le ..
          _ < d ^ 4 := h₃
      have hz : b - a = 0 := by
        by_contra hn
        exact (not_le_of_gt hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hab')
      omega
    rcases le_total i j with h | h
    · exact hf i j h hi' hj' he
    · exact (hf j i h hj' hi' he.symm).symm

private theorem inverseSum (m : ℕ) :
    (∑ i ∈ Finset.range m, ((1 : ℝ) / ((i + 1 : ℕ) : ℝ) -
      1 / ((i + 2 : ℕ) : ℝ))) = 1 - 1 / ((m + 1 : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem many (t u m : ℕ) (ht : 0 < t) (hu : 0 < u)
    (hc : Nat.Coprime t u) (hm : 16 * (t + u + 1) ≤ m) :
    (m : ℝ) / 2 ≤ (((Finset.range m).filter fun j =>
      ∀ d : ℕ, 2 ≤ d → ¬ d ^ 4 ∣ t * j + u).card : ℝ) := by
  classical
  let bad := (Finset.range (m / 4)).biUnion fun i =>
    (Finset.range m).filter fun j => (i + 2) ^ 4 ∣ t * j + u
  have hcut (j d : ℕ) (hj : j < m) (hd : 2 ≤ d) (h : d ^ 4 ∣ t * j + u) :
      d ≤ m / 4 := by
    apply (Nat.le_div_iff_mul_le (by decide)).2
    have h₁ := Nat.le_of_dvd (show 0 < t * j + u by omega) h
    have hy : t * j + u ≤ (t + u + 1) * m := by
      have h₂ := Nat.mul_le_mul_left t (Nat.le_of_lt hj)
      have h₃ : u * 1 ≤ u * m := Nat.mul_le_mul_left u (by omega)
      nlinarith
    by_contra hn
    have hda : 4 * (t + u + 1) ≤ d := by omega
    have hpow : d ^ 4 ≥ d ^ 2 := by
      have hp : 0 < d ^ 2 := by positivity
      rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
      simpa using Nat.mul_le_mul_left (d ^ 2) (show 1 ≤ d ^ 2 by omega)
    have hprod := Nat.mul_le_mul_left d hda
    have hstrict := Nat.mul_lt_mul_of_pos_right (show m < d * 4 by omega) (show 0 < t + u + 1 by omega)
    nlinarith
  have hb : (bad.card : ℝ) ≤ (m : ℝ) / 2 := by
    have hb₁ : bad.card ≤ ∑ i ∈ Finset.range (m / 4),
        ((Finset.range m).filter fun j => (i + 2) ^ 4 ∣ t * j + u).card :=
      Finset.card_biUnion_le
    have hb₂ : (bad.card : ℝ) ≤ ∑ i ∈ Finset.range (m / 4),
        ((m : ℝ) / 4 * (1 / ((i + 1 : ℕ) : ℝ) - 1 / ((i + 2 : ℕ) : ℝ)) + 1) := by
      have hbR := (Nat.cast_le (α := ℝ)).mpr hb₁
      push_cast at hbR
      refine le_trans hbR (Finset.sum_le_sum fun i _ => ?_)
      have hc₁ := badCard t u m (i + 2) hc (by omega)
      have hc₂ : ((m / (i + 2) ^ 4 : ℕ) : ℝ) ≤ (m : ℝ) / (((i + 2 : ℕ) : ℝ) ^ 4) := by
        apply (le_div_iff₀ (by positivity)).2
        exact_mod_cast Nat.div_mul_le_self m ((i + 2) ^ 4)
      have hc₃ : (m : ℝ) / (((i + 2 : ℕ) : ℝ) ^ 4) ≤
          (m : ℝ) / 4 * (1 / ((i + 1 : ℕ) : ℝ) - 1 / ((i + 2 : ℕ) : ℝ)) := by
        push_cast
        have h₀ : 0 ≤ (i : ℝ) := by positivity
        have he : 1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2) =
            1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by field_simp <;> ring
        rw [he]
        have hp : 4 * (((i : ℝ) + 1) * ((i : ℝ) + 2)) ≤ ((i : ℝ) + 2) ^ 4 := by
          nlinarith [sq_nonneg (i : ℝ), mul_nonneg (sq_nonneg (i : ℝ)) h₀,
            sq_nonneg ((i : ℝ) ^ 2)]
        simp only [div_mul_div_comm, mul_one]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hp
      have hcR := (Nat.cast_le (α := ℝ)).mpr hc₁
      push_cast at hcR
      exact le_trans hcR (add_le_add_left (hc₂.trans hc₃) 1)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, inverseSum] at hb₂
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hb₂
    have hh : ((m / 4 : ℕ) : ℝ) ≤ (m : ℝ) / 4 := by
      apply (le_div_iff₀ (by norm_num)).2
      exact_mod_cast Nat.div_mul_le_self m 4
    have hn : 0 ≤ (m : ℝ) / 4 * (1 / ((m / 4 + 1 : ℕ) : ℝ)) := by positivity
    linarith
  have hsub : (Finset.range m) \ bad ⊆ (Finset.range m).filter
      (fun j => ∀ d : ℕ, 2 ≤ d → ¬ d ^ 4 ∣ t * j + u) := by
    intro j hj
    obtain ⟨hj, hn⟩ := Finset.mem_sdiff.mp hj
    refine Finset.mem_filter.mpr ⟨hj, fun d hd h => hn ?_⟩
    refine Finset.mem_biUnion.mpr ⟨d - 2, Finset.mem_range.mpr ?_, ?_⟩
    · have := hcut j d (Finset.mem_range.mp hj) hd h
      omega
    · exact Finset.mem_filter.mpr ⟨hj, by simpa [Nat.sub_add_cancel hd] using h⟩
  have hcount := Finset.card_le_card hsub
  have hbadsub : bad ⊆ Finset.range m := by
    intro j hj
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hj
    exact (Finset.mem_filter.mp hi).1
  rw [Finset.card_sdiff_of_subset hbadsub, Finset.card_range] at hcount
  have hh := Finset.card_le_card hbadsub
  rw [Finset.card_range] at hh
  have hR := (Nat.cast_le (α := ℝ)).mpr hcount
  rw [Nat.cast_sub hh] at hR
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_147431_c2.main := by
  intro r
  let t := r.den
  let L := r.num.natAbs + 1
  let u := ((t : ℤ) * L - r.num).toNat
  have ht : 0 < t := r.den_pos
  have hL : 0 < L := by positivity
  have hu0 : 0 < (t : ℤ) * L - r.num := by
    have h₁ : r.num ≤ (r.num.natAbs : ℤ) := by exact?
    have h₂ : 1 ≤ (t : ℤ) := by exact_mod_cast ht
    have h₃ : 0 ≤ (L : ℤ) := by positivity
    dsimp [L] at *
    push_cast at *
    nlinarith [mul_nonneg (show 0 ≤ (t : ℤ) - 1 by omega) h₃]
  have huZ : (u : ℤ) = (t : ℤ) * L - r.num := Int.toNat_of_nonneg hu0.le
  have hu : 0 < u := by omega
  have hc : Nat.Coprime t u := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.dvd_one.mp
    rw [← r.reduced.symm.gcd_eq_one]
    apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    have h₁ : ((t.gcd u : ℕ) : ℤ) ∣ (t : ℤ) * L := by
      exact_mod_cast (Nat.gcd_dvd_left t u).trans (Nat.dvd_mul_right t L)
    have h₂ : ((t.gcd u : ℕ) : ℤ) ∣ (u : ℤ) := by exact_mod_cast Nat.gcd_dvd_right t u
    have h₃ := Int.dvd_sub h₁ h₂
    rw [huZ] at h₃
    have he : (t : ℤ) * (L : ℤ) - ((t : ℤ) * L - r.num) = r.num := by ring
    rw [he] at h₃
    exact Int.natAbs_dvd_natAbs.mpr h₃
  let Q : Set ℕ := {k | ∃ j : ℕ, k = L + j ∧ ∀ d : ℕ, 2 ≤ d → ¬ d ^ 4 ∣ t * j + u}
  refine ⟨Q, ?_, ?_, 4, by decide, ?_⟩
  · rintro k ⟨j, rfl, _⟩
    omega
  · refine ⟨1/4, by norm_num, 2 * L + 16 * (t + u + 1), ?_⟩
    intro M hM
    let m := M - L
    classical
    refine ⟨((Finset.range m).filter fun j => ∀ d : ℕ, 2 ≤ d → ¬ d ^ 4 ∣ t * j + u).map
      ⟨fun j => L + j, fun a b h => Nat.add_left_cancel h⟩, ?_, ?_⟩
    · intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
      obtain ⟨hj, hfree⟩ := Finset.mem_filter.mp hj
      have hj' := Finset.mem_range.mp hj
      change 1 ≤ L + j ∧ L + j ≤ M ∧ L + j ∈ Q
      exact ⟨by omega, by omega, ⟨j, rfl, hfree⟩⟩
    · rw [Finset.card_map]
      have h := many t u m ht hu hc (by omega)
      have h' : (M : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show M ≤ 2 * m by omega)
      linarith
  · intro α β hα hβ hβ₁ hβ₂ ns hits
    have hgap (a b : ℕ) (ha : a ∈ ns) (hb : b ∈ ns) : b < a + 4 := by
      by_contra! hab
      obtain ⟨_, k, ⟨i, rfl, hi⟩, hk⟩ := hits a ha
      obtain ⟨_, k, ⟨j, rfl, hj⟩, hk'⟩ := hits b hb
      have hrel : ((t * j + u : ℕ) : ℚ) =
          ((t * i + u : ℕ) : ℚ) * β ^ (b - a) := by
        have hr : (t : ℚ) * r = r.num := by
          dsimp [t]
          nth_rw 2 [← r.num_div_den]
          field_simp
        have huQ : (u : ℚ) = (t : ℚ) * L - r.num := by exact_mod_cast huZ
        have hx (n l : ℕ) (h : α * β ^ n + r = ((L + l : ℕ) : ℚ)) :
            ((t * l + u : ℕ) : ℚ) = (t : ℚ) * (α * β ^ n) := by
          push_cast at h ⊢
          rw [huQ]
          linear_combination -(t : ℚ) * h + hr
        rw [hx b j hk', hx a i hk]
        conv_lhs => rw [show b = a + (b - a) by omega, pow_add]
        ring
      have habs : (t * j + u) * β.den ^ (b - a) =
          (t * i + u) * β.num.natAbs ^ (b - a) := by
        have hq := congrArg abs hrel
        rw [abs_mul, abs_pow, ← β.num_div_den, abs_div, Nat.abs_cast, Nat.abs_cast, Nat.abs_cast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hq
        rw [div_pow, ← mul_div_assoc, eq_div_iff (by positivity)] at hq
        exact_mod_cast hq
      have hcop : Nat.Coprime (β.num.natAbs ^ (b - a)) (β.den ^ (b - a)) :=
        (β.reduced.pow_left _).pow_right _
      have hd₁ : β.den ^ (b - a) ∣ t * i + u := by
        apply hcop.symm.dvd_of_dvd_mul_right
        rw [← habs]
        exact Nat.dvd_mul_left _ _
      have hd₂ : β.num.natAbs ^ (b - a) ∣ t * j + u := by
        apply hcop.dvd_of_dvd_mul_right
        rw [habs]
        exact Nat.dvd_mul_left _ _
      have hn (d : ℕ) : d ^ 4 ∣ d ^ (b - a) := pow_dvd_pow _ (by omega)
      have hd : β.den = 1 := by
        by_contra hh
        exact hi _ (by have := β.den_pos; omega) ((hn _).trans hd₁)
      have hnum : β.num.natAbs ≤ 1 := by
        by_contra! hh
        exact hj _ (by omega) ((hn _).trans hd₂)
      have he := β.num_div_den
      rw [hd, Nat.cast_one, div_one] at he
      have hh : β.num = 0 ∨ β.num = 1 ∨ β.num = -1 := by omega
      rcases hh with hh | hh | hh
      · exact hβ (by simpa [hh] using he.symm)
      · exact hβ₁ (by simpa [hh] using he.symm)
      · exact hβ₂ (by simpa [hh] using he.symm)
    by_cases hne : ns.Nonempty
    · let a := ns.min' hne
      have ha := Finset.min'_mem ns hne
      have hs : ns ⊆ Finset.Ico a (a + 4) := by
        intro b hb
        exact Finset.mem_Ico.mpr ⟨Finset.min'_le ns b hb, hgap a b ha hb⟩
      simpa using Finset.card_le_card hs
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
