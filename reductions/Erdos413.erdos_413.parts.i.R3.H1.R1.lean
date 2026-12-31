import OMAReductions.R_Erdos413_erdos_413_parts_i_R3

-- Reduction Erdos413.erdos_413.parts.i.R3.H1.R1
-- of step Erdos413.erdos_413.parts.i.R3.H1
-- Credit: @granaria

namespace OMA.R_Erdos413_erdos_413_parts_i_R3_H1_R1

open Finset

/- Count rough shifts on the upper half of the squared lcm progression. -/
def H1 : Prop :=
  ∀ A N : ℕ, ∃ k : ℕ, N ≤ k ∧
    let L := (Icc 1 k).lcm id
    let S := (Icc (k.factorial / (2 * L ^ 2) + 1) (k.factorial / L ^ 2)).filter
      fun m => (L ^ 2 / 2 * m - 1).Prime ∧ k.factorial ^ 2 < (L ^ 2 * m - 1).minFac ^ 5
    2 * A ^ k < S.card

/- The least-factor test discards at most half, even when S is empty. -/
def H2 : Prop :=
  ∃ K₀ : ℕ, ∀ k ≥ K₀,
    let L := (Icc 1 k).lcm id
    let S := (Icc (k.factorial / (2 * L ^ 2) + 1) (k.factorial / L ^ 2)).filter
      fun m => (L ^ 2 / 2 * m - 1).Prime ∧ k.factorial ^ 2 < (L ^ 2 * m - 1).minFac ^ 5
    let B := S.filter fun m => (L ^ 2 * m - 1).minFac ^ 2 ≤ L ^ 2 * m - 1
    2 * B.card ≤ S.card

section

private theorem lcm_pos (k : ℕ) : 0 < (Icc 1 k).lcm id := by
  apply Nat.pos_of_ne_zero
  exact lcm_ne_zero_iff.mpr fun d hd => Nat.ne_of_gt (mem_Icc.mp hd).1

private theorem lcm_sq_dvd (k m : ℕ) :
    ∀ d ∈ Icc 1 k, d ^ 2 ∣ ((Icc 1 k).lcm id) ^ 2 * m := by
  intro d hd
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Finset.dvd_lcm (f := id) hd) 2) m

private theorem half_lcm_sq {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    let L := (Icc 1 k).lcm id
    L ^ 2 * m / 2 = L ^ 2 / 2 * m ∧ 2 ∣ L ^ 2 / 2 := by
  let L := (Icc 1 k).lcm id
  have h : 2 ∣ L := Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨by decide, hk⟩)
  have h4 : 2 * 2 ∣ L ^ 2 := pow_dvd_pow_of_dvd h 2
  have h2 : 2 ∣ L ^ 2 := (dvd_mul_right 2 2).trans h4
  exact ⟨Nat.mul_div_right_comm h2 m, (Nat.dvd_div_iff_mul_dvd h2).mpr h4⟩

private theorem mem_Ioc_top_half {k m : ℕ} (hk : 2 ≤ k)
    (hm : let L := (Icc 1 k).lcm id
          m ∈ Icc (k.factorial / (2 * L ^ 2) + 1) (k.factorial / L ^ 2)) :
    let L := (Icc 1 k).lcm id
    L ^ 2 * m ∈ Ioc k k.factorial ∧ 1 < L ^ 2 * m - 1 := by
  let L := (Icc 1 k).lcm id
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hm
  have hL : k ≤ L := Nat.le_of_dvd (lcm_pos k)
    (Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨by omega, le_rfl⟩))
  have hlt : k < L ^ 2 * m := calc
    k = k * 1 := (mul_one k).symm
    _ < k * k := Nat.mul_lt_mul_of_pos_left hk (by omega)
    _ = k ^ 2 := (sq k).symm
    _ ≤ L ^ 2 := Nat.pow_le_pow_left hL 2
    _ ≤ L ^ 2 * m := Nat.le_mul_of_pos_right _ ((Nat.zero_lt_succ _).trans_le hlo)
  have hu : L ^ 2 * m ≤ k.factorial :=
    (Nat.mul_le_mul_left _ hhi).trans (Nat.mul_div_le _ _)
  refine ⟨mem_Ioc.mpr ⟨hlt, hu⟩, ?_⟩
  change 1 < L ^ 2 * m - 1
  omega

private theorem prime_of_minFac_sq_gt {q : ℕ} (hq : 1 < q)
    (h : q < q.minFac ^ 2) : q.Prime := by
  by_contra hn
  exact h.not_ge (Nat.minFac_sq_le_self (by omega) hn)

/- A composite rough shift below the cutoff has a prime cofactor. -/
private theorem semiprime_of_rough {q : ℕ} (hq : 1 < q) (hc : ¬ q.Prime)
    (hrough : q ^ 2 < q.minFac ^ 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ q = p * r := by
  obtain ⟨r, hr⟩ := Nat.minFac_dvd q
  have hp := Nat.minFac_prime hq.ne'
  refine ⟨q.minFac, r, hp, ?_, hr⟩
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hr
    omega
  have hr1 : r ≠ 1 := by
    intro h
    rw [h, mul_one] at hr
    exact hc (hr.symm ▸ hp)
  by_contra hn
  have hd : r ∣ q := ⟨q.minFac, hr.trans (mul_comm _ _)⟩
  have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime hr1).two_le
    ((Nat.minFac_dvd r).trans hd)
  have hcub : q.minFac ^ 3 ≤ q := calc
    _ = q.minFac * q.minFac ^ 2 := pow_succ' _ 2
    _ ≤ q.minFac * r := Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self hr0 hn))
    _ = q := hr.symm
  apply hrough.not_ge
  calc
    _ ≤ q.minFac ^ (3 * 2) := Nat.pow_le_pow_right hp.pos (by decide)
    _ = (q.minFac ^ 3) ^ 2 := pow_mul _ _ _
    _ ≤ q ^ 2 := Nat.pow_le_pow_left hcub 2

end

theorem main : H1 → H2 → OMA.R_Erdos413_erdos_413_parts_i_R3.H1 := by
  intro h₁ h₂ A N
  obtain ⟨K₀, hK⟩ := h₂
  obtain ⟨k, hk, hS⟩ := h₁ A (max N (max K₀ 2))
  have hk2 : 2 ≤ k := by omega
  have hB := hK k (by omega)
  refine ⟨k, by omega, ?_⟩
  let L := (Icc 1 k).lcm id
  let S := (Icc (k.factorial / (2 * L ^ 2) + 1) (k.factorial / L ^ 2)).filter
    fun m => (L ^ 2 / 2 * m - 1).Prime ∧ k.factorial ^ 2 < (L ^ 2 * m - 1).minFac ^ 5
  let B := S.filter fun m => (L ^ 2 * m - 1).minFac ^ 2 ≤ L ^ 2 * m - 1
  change 2 * A ^ k < S.card at hS
  change 2 * B.card ≤ S.card at hB
  have hcard : A ^ k < (S \ B).card := by
    rw [card_sdiff_of_subset (show B ⊆ S from filter_subset _ _)]
    omega
  apply hcard.trans_le
  apply card_le_card_of_injOn (fun m => L ^ 2 * m)
  · intro m hm
    obtain ⟨hmem, hout⟩ := mem_sdiff.mp hm
    obtain ⟨hi, hp, _⟩ := mem_filter.mp hmem
    obtain ⟨hn, hq⟩ := mem_Ioc_top_half hk2 hi
    refine mem_filter.mpr ⟨hn, lcm_sq_dvd k m, prime_of_minFac_sq_gt hq ?_, ?_⟩
    · exact lt_of_not_ge fun h => hout (mem_filter.mpr ⟨hmem, h⟩)
    · rw [(half_lcm_sq hk2 m).1]
      exact hp
  · intro a _ b _ hab
    exact Nat.mul_left_cancel (pow_pos (lcm_pos k) 2) hab

end OMA.R_Erdos413_erdos_413_parts_i_R3_H1_R1
