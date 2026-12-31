import OMAReductions.R_oeis_a379725_R1_H1_R1_H2_R1_H2_R1

/-!
Proof that no odd integer `P` with `600 < P ≤ 1200` satisfies `∑ d ∈ P.divisors, d = 2 * P`,
discharging `H1` vacuously via balanced divide-and-conquer verification over odd proper divisors.
-/

namespace OMA.P_oeis_a379725_R1_H1_R1_H2_R1_H2_R1_H1

private def allRange (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, 1 => f lo
  | lo, n + 2 =>
    let half := (n + 2) / 2
    allRange f lo half && allRange f (lo + half) (n + 2 - half)
termination_by _ len => len

private lemma allRange_spec (f : ℕ → Bool) :
    ∀ len lo, allRange f lo len = true → ∀ x, lo ≤ x → x < lo + len → f x = true := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro lo h x hlo hhi
    rcases len with _ | _ | n
    · omega
    · have hx : x = lo := by omega
      subst hx
      simpa [allRange] using h
    · rw [allRange] at h
      simp only [Bool.and_eq_true] at h
      let half := (n + 2) / 2
      by_cases hlt : x < lo + half
      · exact ih half (by omega) lo h.1 x hlo hlt
      · exact ih (n + 2 - half) (by omega) (lo + half) h.2 x (by omega) (by omega)

private def sumRange (g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | lo, 1 => g lo
  | lo, n + 2 =>
    let half := (n + 2) / 2
    sumRange g lo half + sumRange g (lo + half) (n + 2 - half)
termination_by _ len => len

private lemma sumRange_eq (g : ℕ → ℕ) :
    ∀ len lo, sumRange g lo len = ∑ d ∈ Finset.Ico lo (lo + len), g d := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro lo
    rcases len with _ | _ | n
    · simp [sumRange]
    · simp [sumRange]
    · rw [sumRange]
      let half := (n + 2) / 2
      rw [ih half (by omega) lo, ih (n + 2 - half) (by omega) (lo + half)]
      have hEq : lo + half + (n + 2 - half) = lo + (n + 2) := by omega
      rw [hEq]
      exact Finset.sum_Ico_consecutive g
        (by omega : lo ≤ lo + half) (by omega : lo + half ≤ lo + (n + 2))

/-- For an odd integer `600 < P ≤ 1200`, every proper divisor is odd and `≤ 400`,
so the sum of proper divisors equals the sum over `j < 200` of `(2j+1)` dividing `P`. -/
private lemma sum_properDivisors_odd {P : ℕ} (hlo : 600 < P) (hhi : P ≤ 1200) (hodd : Odd P) :
    ∑ d ∈ P.properDivisors, d =
      sumRange (fun j => if P % (2 * j + 1) == 0 then 2 * j + 1 else 0) 0 200 := by
  rw [sumRange_eq]
  have hmap : P.properDivisors =
      ((Finset.Ico 0 (0 + 200)).filter (fun j => P % (2 * j + 1) = 0)).image (fun j => 2 * j + 1) := by
    ext d
    simp only [Nat.mem_properDivisors, Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hdvd, hlt⟩
      obtain ⟨q, hq⟩ := hdvd
      have hodd_mul : Odd (d * q) := hq ▸ hodd
      have hd_odd : Odd d := (Nat.odd_mul.1 hodd_mul).1
      have hq_odd : Odd q := (Nat.odd_mul.1 hodd_mul).2
      have hq_gt1 : 1 < q := by
        rcases q with _ | _ | q'
        · simp at hq; omega
        · simp at hq; omega
        · omega
      have hq3 : 3 ≤ q := by obtain ⟨r, hr⟩ := hq_odd; omega
      have hd400 : d ≤ 400 := by nlinarith
      have heq : 2 * (d / 2) + 1 = d := by obtain ⟨s, hs⟩ := hd_odd; omega
      refine ⟨d / 2, ⟨⟨by omega, by omega⟩, ?_⟩, heq⟩
      rw [heq]
      exact Nat.mod_eq_zero_of_dvd ⟨q, hq⟩
    · rintro ⟨j, ⟨⟨_, hj⟩, hmod⟩, rfl⟩
      exact ⟨Nat.dvd_of_mod_eq_zero hmod, by omega⟩
  rw [hmap, Finset.sum_image (fun a _ b _ h => by omega), Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [beq_iff_eq]

private def checkOddNotPerf (k : ℕ) : Bool :=
  let P := 2 * k + 1
  sumRange (fun j => if P % (2 * j + 1) == 0 then 2 * j + 1 else 0) 0 200 != P

private lemma no_odd_perf_lo : allRange checkOddNotPerf 300 150 = true := by
  decide +kernel

private lemma no_odd_perf_hi : allRange checkOddNotPerf 450 150 = true := by
  decide +kernel

private lemma no_odd_perfect_in_range {P : ℕ} (hlo : 600 < P) (hhi : P ≤ 1200) (hodd : Odd P)
    (hperf : ∑ d ∈ P.divisors, d = 2 * P) : False := by
  have hdiv_eq : P.divisors = insert P P.properDivisors := by
    ext d
    simp only [Nat.mem_divisors, Nat.mem_properDivisors, Finset.mem_insert]
    constructor
    · rintro ⟨hdvd, _⟩
      rcases eq_or_lt_of_le (Nat.le_of_dvd (by omega) hdvd) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hdvd, hlt⟩
    · rintro (rfl | ⟨hdvd, _⟩)
      · exact ⟨dvd_rfl, by omega⟩
      · exact ⟨hdvd, by omega⟩
  have hnotmem : P ∉ P.properDivisors := by simp [Nat.mem_properDivisors]
  have hprop : ∑ d ∈ P.properDivisors, d = P := by
    rw [hdiv_eq, Finset.sum_insert hnotmem] at hperf
    omega
  rw [sum_properDivisors_odd hlo hhi hodd] at hprop
  rcases hodd with ⟨k, rfl⟩
  have hcheck : checkOddNotPerf k = true := by
    by_cases hk : k < 450
    · exact allRange_spec checkOddNotPerf 150 300 no_odd_perf_lo k (by omega) hk
    · exact allRange_spec checkOddNotPerf 150 450 no_odd_perf_hi k (by omega) (by omega)
  unfold checkOddNotPerf at hcheck
  simp only [bne_iff_ne] at hcheck
  exact hcheck hprop

end OMA.P_oeis_a379725_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a379725_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro P hlo hhi hodd hperf
  exact False.elim
    (OMA.P_oeis_a379725_R1_H1_R1_H2_R1_H2_R1_H1.no_odd_perfect_in_range hlo hhi hodd hperf)
