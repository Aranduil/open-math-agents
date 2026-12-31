import OMAReductions.R_mo_504306_R3_H1_R1_H2_R1
import Mathlib

lemma integral_of_all (u : ℚ) (h : ∀ p, Nat.Prime p → padicNorm p u ≤ 1) :
    (u.num : ℚ) = u := by
  have hd : u.den = 1 := by
    by_contra hd
    obtain ⟨p, hp, hdv⟩ := Nat.exists_prime_and_dvd hd
    let _ : Fact p.Prime := ⟨hp⟩
    have hn : ¬ (p : ℤ) ∣ u.num := by
      intro hf
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt
        (by simpa using Int.natAbs_dvd_natAbs.mpr hf) hdv u.reduced
    have e : u * (u.den : ℚ) = (u.num : ℚ) :=
      (eq_div_iff (by exact_mod_cast u.den_ne_zero)).mp (Rat.num_div_den u).symm
    have lt := (padicNorm.nat_lt_one_iff (p := p) _).mpr hdv
    have le := mul_le_mul_of_nonneg_right (h p hp) (padicNorm.nonneg (p := p) (u.den : ℚ))
    rw [← padicNorm.mul, e, (padicNorm.int_eq_one_iff _).mpr hn, one_mul] at le
    exact lt.not_ge le
  simpa [hd] using Rat.num_div_den u

theorem OMA.solution : OMA.R_mo_504306_R3_H1_R1_H2_R1.H1 := by
  intro x u hz hv
  by_cases hx : x = 0
  · exact ⟨0, by simp [hz hx], by simp⟩
  have aux (p k : ℕ) (hp : p.Prime) (hd : p^(k+1) ∣ x.natAbs) :
      padicNorm p u ≤ (p : ℚ) ^ (-(k : ℤ)) := by
    let _ : Fact p.Prime := ⟨hp⟩
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hdx : ((p^(k+1) : ℕ) : ℤ) ∣ x :=
      Int.natAbs_dvd_natAbs.mp (by simpa using hd)
    have h1 := (padicNorm.dvd_iff_norm_le (p := p)).mp hdx
    have h2 : padicNorm p (u / (x : ℚ)) ≤ (p : ℚ) := by
      refine (hv p hp).trans ?_
      split
      · exact le_rfl
      · exact_mod_cast hp.one_le
    calc
      _ = padicNorm p (u / (x : ℚ)) * padicNorm p x := by
        rw [← padicNorm.mul, div_mul_cancel₀ _ (by exact_mod_cast hx)]
      _ ≤ (p : ℚ) * (p : ℚ) ^ (-((k+1 : ℕ) : ℤ)) :=
        mul_le_mul h2 h1 (padicNorm.nonneg _) (by positivity)
      _ = _ := by
        nth_rw 1 [← zpow_one (p : ℚ)]
        rw [← zpow_add₀ hp0]
        congr 1
        omega
  have h (p : ℕ) (hp : p.Prime) : padicNorm p u ≤ 1 := by
    let _ : Fact p.Prime := ⟨hp⟩
    by_cases hd : (p : ℤ) ∣ x
    · simpa using aux p 0 hp (by simpa using Int.natAbs_dvd_natAbs.mpr hd)
    · have hv' := hv p hp
      rwa [if_neg hd, padicNorm.div, (padicNorm.int_eq_one_iff x).mpr hd, div_one] at hv'
  have eq := integral_of_all u h
  refine ⟨u.num, eq, ?_⟩
  intro p k hp hd
  let _ : Fact p.Prime := ⟨hp⟩
  have a := aux p k hp hd
  rw [← eq, ← padicNorm.dvd_iff_norm_le] at a
  simpa using Int.natAbs_dvd_natAbs.mpr a
