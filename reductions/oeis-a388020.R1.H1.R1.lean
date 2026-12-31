import OMAReductions.R_oeis_a388020_R1

namespace OMA.R_oeis_a388020_R1_H1_R1

open OMA.S_oeis_a388020

private theorem sigma_double {m : ℕ} (hm : Odd m) : sigma (2 * m) = 3 * sigma m := by
  unfold sigma
  rw [(Nat.coprime_two_left.mpr hm).sum_divisors_mul]
  have h : (∑ d ∈ (2 : ℕ).divisors, d) = 3 := by
    rw [Nat.prime_two.divisors]
    norm_num [Finset.sum_insert]
  rw [h]

/-- A proper divisor of a nonabundant number has a strictly deficient divisor sum. -/
private theorem proper_deficient {m d : ℕ} (hd : d ∈ m.properDivisors)
    (hσ : sigma m ≤ 2 * m) : sigma d < 2 * d := by
  have hm : m ≠ 0 := by have := Nat.one_lt_of_mem_properDivisors hd; omega
  have hdpos : 0 < d := Nat.pos_of_mem_properDivisors hd
  obtain ⟨q, hq, rfl⟩ := (Nat.mem_properDivisors_iff_exists hm).mp hd
  let e : ℕ ↪ ℕ := ⟨fun x => x * q, fun _ _ h => Nat.mul_right_cancel (by omega) h⟩
  have hnot : 1 ∉ d.divisors.map e := by
    intro h
    obtain ⟨x, hx, heq⟩ := Finset.mem_map.mp h
    change x * q = 1 at heq
    have hpos := Nat.pos_of_mem_divisors hx
    have hle : q ≤ x * q := by
      simpa only [one_mul] using Nat.mul_le_mul_right q (show 1 ≤ x by omega)
    omega
  have hsub : insert 1 (d.divisors.map e) ⊆ (d * q).divisors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Nat.one_mem_divisors.mpr hm
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp hy).1 (dvd_refl q), hm⟩
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.zero_le x)
  rw [Finset.sum_insert hnot, Finset.sum_map] at hs
  change 1 + (∑ x ∈ d.divisors, x * q) ≤ sigma (d * q) at hs
  rw [← Finset.sum_mul] at hs
  change 1 + sigma d * q ≤ sigma (d * q) at hs
  exact Nat.lt_of_mul_lt_mul_right (show sigma d * q < (2 * d) * q by
    rw [Nat.mul_assoc]
    omega)

/-- Doubling an odd perfect number would give a primitive member of A388020. -/
theorem double_of_odd_perfect {m : ℕ} (hm : Odd m) (hp : sigma m = 2 * m) :
    inA388020 (2 * m) := by
  have hm2 := Nat.odd_iff.mp hm
  have hm0 : 0 < m := by omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [sigma_double hm, hp]
  · intro d hd
    obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
    have hd0 := Nat.pos_of_mem_properDivisors hd
    by_cases htwo : 2 ∣ d
    · obtain ⟨u, rfl⟩ := htwo
      have hu : u ∣ m := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd
      have hu' : u ∈ m.properDivisors := Nat.mem_properDivisors.mpr ⟨hu, by omega⟩
      have hσ := proper_deficient hu' hp.le
      rw [sigma_double (Odd.of_dvd_nat hm hu)]
      omega
    · have hdo : Odd d := Nat.odd_iff.mpr (by
        have hmod : d % 2 ≠ 0 := fun h => htwo (Nat.dvd_of_mod_eq_zero h)
        omega)
      have hdm : d ∣ m := (Nat.coprime_two_right.mpr hdo).dvd_of_dvd_mul_left hdvd
      have hσ : sigma d ≤ 2 * d := by
        rcases lt_or_eq_of_le (Nat.le_of_dvd hm0 hdm) with hlt | rfl
        · exact (proper_deficient (Nat.mem_properDivisors.mpr ⟨hdm, hlt⟩) hp.le).le
        · exact hp.le
      omega

/-- The forward classification is equivalent to the odd perfect number conjecture. -/
theorem iff_no_odd_perfect : OMA.R_oeis_a388020_R1.H1 ↔
    ∀ m : ℕ, Odd m → sigma m ≠ 2 * m := by
  constructor
  · intro h m hm hp
    obtain ⟨u, hu, he⟩ := h (2 * m) (double_of_odd_perfect hm hp)
    have hab := hu.2.1
    have hmu : m = u := by omega
    rw [← hmu] at hab
    omega
  · intro hn n h
    obtain ⟨hshape, hσ, hproper⟩ := h
    let m := n / 2
    have he : n = 2 * m := by omega
    have hm : Odd m := Nat.odd_iff.mpr (by omega)
    refine ⟨m, ⟨hm, ?_, ?_⟩, he⟩
    · rw [he, sigma_double hm] at hσ
      exact lt_of_le_of_ne (by omega) (fun h => hn m hm h.symm)
    · intro d hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
      have hd' : 2 * d ∈ n.properDivisors := by
        rw [he]
        exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left 2 hdvd, by omega⟩
      have hσd := hproper (2 * d) hd'
      rw [sigma_double (Odd.of_dvd_nat hm hdvd)] at hσd
      omega

/-- Odd squares and odd prime powers cannot be perfect. -/
def H1 : Prop := ∀ m : ℕ, Odd m → (IsSquare m ∨ IsPrimePow m) → sigma m ≠ 2 * m

/-- The odd perfect number conjecture for the remaining factorizations. -/
def H2 : Prop := ∀ m : ℕ, Odd m → ¬ IsSquare m → ¬ IsPrimePow m → sigma m ≠ 2 * m

theorem main : H1 → H2 → OMA.R_oeis_a388020_R1.H1 := by
  intro known remaining
  apply iff_no_odd_perfect.mpr
  intro m hm
  by_cases hs : IsSquare m
  · exact known m hm (Or.inl hs)
  by_cases hp : IsPrimePow m
  · exact known m hm (Or.inr hp)
  exact remaining m hm hs hp

end OMA.R_oeis_a388020_R1_H1_R1
