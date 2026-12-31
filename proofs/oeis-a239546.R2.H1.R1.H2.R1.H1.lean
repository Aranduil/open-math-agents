import OMAReductions.R_oeis_a239546_R2_H1_R1_H2_R1

/-!
No odd integer `m` with `300 < m ≤ 600` is perfect, so `H1` holds vacuously.
-/

namespace OMA.P_oeis_a239546_R2_H1_R1_H2_R1_H1

def allRange (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, 1 => f lo
  | lo, len + 2 =>
    allRange f lo ((len + 2) / 2) &&
      allRange f (lo + (len + 2) / 2) (len + 2 - (len + 2) / 2)
termination_by _ len => len

private theorem allRange_spec (f : ℕ → Bool) :
    ∀ (lo len k : ℕ), allRange f lo len = true → lo ≤ k → k < lo + len → f k = true
  | _, 0, _, _, hlo, hhi => by omega
  | lo, 1, k, hall, hlo, hhi => by
    have hk : k = lo := by omega
    subst hk
    simpa [allRange] using hall
  | lo, len' + 2, k, hall, hlo, hhi => by
    simp only [allRange, Bool.and_eq_true] at hall
    by_cases hlt : k < lo + (len' + 2) / 2
    · exact allRange_spec f lo ((len' + 2) / 2) k hall.1 hlo hlt
    · exact allRange_spec f (lo + (len' + 2) / 2) (len' + 2 - (len' + 2) / 2) k hall.2
        (by omega) (by omega)
termination_by _ len _ _ _ _ => len

def sumRange (g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | lo, 1 => g lo
  | lo, len + 2 =>
    sumRange g lo ((len + 2) / 2) +
      sumRange g (lo + (len + 2) / 2) (len + 2 - (len + 2) / 2)
termination_by _ len => len

private theorem sumRange_eq (g : ℕ → ℕ) :
    ∀ (lo len : ℕ), sumRange g lo len = ∑ d ∈ Finset.Ico lo (lo + len), g d
  | lo, 0 => by simp [sumRange]
  | lo, 1 => by simp [sumRange]
  | lo, len' + 2 => by
    simp only [sumRange]
    rw [sumRange_eq g lo ((len' + 2) / 2),
        sumRange_eq g (lo + (len' + 2) / 2) (len' + 2 - (len' + 2) / 2)]
    have h1 : lo ≤ lo + (len' + 2) / 2 := by omega
    have h2 : lo + (len' + 2) / 2 ≤ lo + (len' + 2) := by omega
    have h3 : lo + (len' + 2) / 2 + (len' + 2 - (len' + 2) / 2) = lo + (len' + 2) := by omega
    rw [h3, Finset.sum_Ico_consecutive g h1 h2]
termination_by _ len => len

private theorem sum_divisors_eq_sumRange {m : ℕ} (hm0 : 0 < m) (hm600 : m ≤ 600) :
    ∑ d ∈ m.divisors, d = sumRange (fun d => if m % d == 0 then d else 0) 1 600 := by
  rw [sumRange_eq, ← Finset.sum_filter]
  congr 1
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ico, beq_iff_eq]
  constructor
  · rintro ⟨hdvd, _⟩
    refine ⟨⟨Nat.pos_of_dvd_of_pos hdvd hm0, ?_⟩, Nat.mod_eq_zero_of_dvd hdvd⟩
    have hle : d ≤ m := Nat.le_of_dvd hm0 hdvd
    omega
  · rintro ⟨⟨_, _⟩, hmod⟩
    exact ⟨Nat.dvd_of_mod_eq_zero hmod, by omega⟩

private lemma no_odd_perf :
    allRange (fun k =>
      sumRange (fun d => if (2 * k + 1) % d == 0 then d else 0) 1 600 != 2 * (2 * k + 1))
      150 150 = true := by
  decide +kernel

end OMA.P_oeis_a239546_R2_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a239546_R2_H1_R1_H2_R1.H1 := by
  intro m hlo hhi hperf hodd
  exfalso
  rcases hodd with ⟨k, rfl⟩
  have hm0 : 0 < 2 * k + 1 := by omega
  have hdiv_eq : (2 * k + 1).divisors = insert (2 * k + 1) (2 * k + 1).properDivisors := by
    ext d
    simp only [Nat.mem_divisors, Nat.mem_properDivisors, Finset.mem_insert]
    constructor
    · rintro ⟨hdvd, _⟩
      rcases eq_or_lt_of_le (Nat.le_of_dvd hm0 hdvd) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hdvd, hlt⟩
    · rintro (rfl | ⟨hdvd, _⟩)
      · exact ⟨dvd_rfl, by omega⟩
      · exact ⟨hdvd, by omega⟩
  have hnotmem : (2 * k + 1) ∉ (2 * k + 1).properDivisors := by
    simp [Nat.mem_properDivisors]
  have hsum : ∑ d ∈ (2 * k + 1).divisors, d = 2 * (2 * k + 1) := by
    rw [hdiv_eq, Finset.sum_insert hnotmem, hperf.1]
    omega
  rw [OMA.P_oeis_a239546_R2_H1_R1_H2_R1_H1.sum_divisors_eq_sumRange hm0 hhi] at hsum
  have hne := OMA.P_oeis_a239546_R2_H1_R1_H2_R1_H1.allRange_spec _ 150 150 k
    OMA.P_oeis_a239546_R2_H1_R1_H2_R1_H1.no_odd_perf (by omega) (by omega)
  exact bne_iff_ne.mp hne hsum
