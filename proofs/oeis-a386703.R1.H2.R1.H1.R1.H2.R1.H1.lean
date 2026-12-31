import OMAReductions.R_oeis_a386703_R1_H2_R1_H1_R1_H2_R1

/-!
# A386703: one prime excludes all three residues for 69 ≤ n ≤ 614

Source: Zhi-Wei Sun, https://mathoverflow.net/questions/498447 and https://oeis.org/A386703.
Credit: The generating series identities and sparse coefficient argument below adapt
connoranderson's work in `oeis-a386703.R1.H3.R1` and @wholien's proof in
https://github.com/lefttosolve2/open-math-agents/pull/362656. The Newton iteration
for generating the tables is due to @cenyejinxi (PR #338434).

For each n we exhibit a divisor of q(n) greater than one and coprime to
(p(n)-1) p(n) (p(n)+1). Any prime dividing this divisor works simultaneously.
The lower endpoint matters: q(68) = 24576 has only the prime factors 2 and 3.
-/

namespace A386703

open PowerSeries PowerSeries.WithPiTopology Finset OMA.S_oeis_a386703

private theorem prod_eq_one :
    (mk fun n => (p n : ℤ)) * pentagonalSeries ℤ = 1 := by
  have h1 : (mk fun n => (p n : ℤ)) =
      ∏' i, ∑' j : ℕ, (X ^ ((i + 1) * j) : ℤ⟦X⟧) := by
    have := Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (fun _ => True)
    simpa [Nat.Partition.restricted, p] using this
  have hm : Multipliable (fun i : ℕ => ∑' j : ℕ, (X ^ ((i + 1) * j) : ℤ⟦X⟧)) := by
    simpa using Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ (fun _ => True)
  rw [← tprod_one_sub_X_pow, h1, ← hm.tprod_mul (multipliable_one_sub_X_pow _)]
  have h2 (i : ℕ) :
      (∑' j : ℕ, (X ^ ((i + 1) * j) : ℤ⟦X⟧)) * (1 - X ^ (i + 1)) = 1 := by
    have := tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (R := ℤ)
      (f := (X ^ (i + 1) : ℤ⟦X⟧)) (by simp)
    simpa [pow_mul] using this
  simp_rw [h2]
  exact tprod_one

private theorem expanded_product :
    (mk fun n => (q n : ℤ)) * pentagonalSeries ℤ =
      (pentagonalSeries ℤ).expand 2 (by decide) := by
  let e := PowerSeries.expand (R := ℤ) 2 (by decide)
  have cont : Continuous e := by
    rw [continuous_iff_continuousAt]
    intro x
    apply (tendsto_iff_coeff_tendsto ℤ _ _ _).mpr
    intro d
    change Filter.Tendsto (fun z : ℤ⟦X⟧ => (z.expand 2 (by decide)).coeff d) _
      (nhds ((x.expand 2 (by decide)).coeff d))
    simp only [coeff_expand]
    split
    · exact (continuous_coeff ℤ _).continuousAt
    · exact tendsto_const_nhds
  have hp := Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℤ (m := 2) (by decide)
  simp_rw [Nat.Partition.countRestricted_two] at hp
  have he := hasProd_one_sub_X_pow ℤ
  apply (hp.mul he).unique
  apply (he.map e.toMonoidHom cont).congr_fun
  intro i
  change (∑ j ∈ range 2, (X : ℤ⟦X⟧) ^ ((i + 1) * j)) * (1 - X ^ (i + 1)) =
    e (1 - X ^ (i + 1))
  simp only [sum_range_succ, sum_range_zero, zero_add, mul_zero, pow_zero, mul_one,
    e, map_sub, map_one, map_pow, expand_X]
  ring

private def terms : List (ℕ × ℤ) :=
  ((List.range 41).map fun i => (i : ℤ) - 20).map fun k => (pentagonal k, (Int.negOnePow k : ℤ))

private def row (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  (terms.map fun z => if z.1 ≤ n then z.2 * f (n - z.1) else 0).sum

private lemma pent_bound {k : ℤ} {n : ℕ} (hk : pentagonal k ≤ n) (hn : n ≤ 614) :
    k ∈ Icc (-20 : ℤ) 20 := by
  have h : (pentagonal k : ℤ) ≤ 614 := by exact_mod_cast hk.trans hn
  have eq := two_mul_natCast_pentagonal k
  apply mem_Icc.mpr
  constructor <;> by_contra! bad
  · nlinarith [sq_nonneg (k + 20)]
  · nlinarith [sq_nonneg (k - 20)]

private lemma sparse (f : ℕ → ℤ) (n : ℕ) (hn : n ≤ 614) :
    coeff n (pentagonalSeries ℤ * mk f) = row f n := by
  rw [coeff_mul, show row f n = ∑ k ∈ Icc (-20 : ℤ) 20,
    if pentagonal k ≤ n then (Int.negOnePow k : ℤ) * f (n - pentagonal k) else 0 from rfl,
    ← sum_filter]
  symm
  apply sum_of_injOn (fun k => (pentagonal k, n - pentagonal k))
  · intro a _ b _ h
    exact pentagonal_injective (congrArg Prod.fst h)
  · intro k hk
    simp at hk ⊢
    omega
  · rintro ⟨i, j⟩ hij hne
    refine mul_eq_zero_of_left (coeff_pentagonalSeries_eq_zero ℤ ?_) _
    rintro ⟨k, rfl⟩
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    exact hne ⟨k, mem_filter.2 ⟨pent_bound (by omega) hn, by omega⟩, Prod.ext rfl (by dsimp; omega)⟩
  · intro k _
    simp only [coeff_pentagonalSeries_pentagonal, coeff_mk, Int.cast_id]

private lemma unique (f g : ℕ → ℤ) (n : ℕ) (hn : n ≤ 614)
    (h : ∀ i ≤ 614, row f i = coeff i (pentagonalSeries ℤ * mk g)) : f n = g n := by
  have e (F : ℕ → ℤ) : mk F = mk (fun n => (p n : ℤ)) * (pentagonalSeries ℤ * mk F) := by
    rw [← mul_assoc, prod_eq_one, one_mul]
  rw [← coeff_mk n f, ← coeff_mk n g, e f, e g, coeff_mul, coeff_mul]
  exact sum_congr rfl fun x hx => by
    have hx' := (HasAntidiagonal.antidiagonal.snd_le hx).trans hn
    rw [sparse f x.2 hx', h x.2 hx']

-- Evaluate the pentagonal polynomial at B and B². Ten Newton steps give
-- candidate digits through degree 614; the two convolutions certify them.
private def B : ℕ := 2 ^ 96

private def evalAt (s : ℕ) : ℤ :=
  (terms.map fun z => z.2 * ((B ^ (s * z.1) : ℕ) : ℤ)).sum

private def inverse : ℤ :=
  (fun x : ℤ => x * (2 - evalAt 1 * x) % ((B ^ 615 : ℕ) : ℤ))^[10] 1

private def ordinary (n : ℕ) : ℕ := inverse.toNat / B ^ n % B
private def distinct (n : ℕ) : ℕ := (evalAt 2 * inverse % ((B ^ 615 : ℕ) : ℤ)).toNat / B ^ n % B

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem check_rows : ∀ n ≤ 614,
    row (fun i => (ordinary i : ℤ)) n = (if n = 0 then 1 else 0) ∧
    row (fun i => (distinct i : ℤ)) n =
      (if 2 ∣ n then row (fun i => if i = 0 then 1 else 0) (n / 2) else 0) := by
  decide +kernel

private theorem counts (n : ℕ) (hn : n ≤ 614) : ordinary n = p n ∧ distinct n = q n := by
  constructor
  · apply Int.ofNat_inj.mp
    refine unique (fun i => (ordinary i : ℤ)) (fun i => (p i : ℤ)) n hn fun i hi => ?_
    rw [mul_comm, prod_eq_one, coeff_one, (check_rows i hi).1]
  · apply Int.ofNat_inj.mp
    refine unique (fun i => (distinct i : ℤ)) (fun i => (q i : ℤ)) n hn fun i hi => ?_
    rw [mul_comm, expanded_product, coeff_expand, ← mul_one (pentagonalSeries ℤ),
      ← show mk (fun i => if i = 0 then (1 : ℤ) else 0) = 1 by ext; simp [coeff_one],
      sparse _ (i / 2) (by omega), (check_rows i hi).2]

-- Removing gcd(v, w^16) leaves a nontrivial divisor of v coprime to w
-- in this range. Both properties are checked, independently of the exponent.
private def cofactor (u v : ℕ) : ℕ :=
  v / Nat.gcd v ((u * (u + 1) * (u - 1)) ^ 16)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem check_factors : ∀ n ≤ 614, 69 ≤ n →
    let u := ordinary n
    let d := cofactor u (distinct n)
    1 < d ∧ d.Coprime (u * (u + 1) * (u - 1)) := by
  decide +kernel

/-- One prime factor of the strict partition count avoids all three consecutive numbers. -/
theorem common_prime (n : ℕ) (lo : 69 ≤ n) (hi : n ≤ 614) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ ℓ ∣ q n ∧ ¬ ℓ ∣ p n - 1 ∧ ¬ ℓ ∣ p n ∧ ¬ ℓ ∣ p n + 1 := by
  obtain ⟨hp, hq⟩ := counts n hi
  rw [← hp, ← hq]
  obtain ⟨hd, hc⟩ := check_factors n hi lo
  obtain ⟨ℓ, hℓ, hl⟩ := Nat.exists_prime_and_dvd hd.ne'
  have hdiv : cofactor (ordinary n) (distinct n) ∣ distinct n :=
    Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have h := hc.of_dvd_left hl
  rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right] at h
  have hne : ℓ ≠ 2 := by
    intro he
    have hmul := Nat.coprime_mul_iff_right.mpr h.1
    exact (hℓ.coprime_iff_not_dvd.mp hmul) (he.symm ▸ Nat.two_dvd_mul_add_one _)
  exact ⟨ℓ, hℓ, hne, hl.trans hdiv, hℓ.coprime_iff_not_dvd.mp h.2,
    hℓ.coprime_iff_not_dvd.mp h.1.1, hℓ.coprime_iff_not_dvd.mp h.1.2⟩

end A386703

open OMA.S_oeis_a386703

theorem OMA.solution : OMA.R_oeis_a386703_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi hq _
  obtain ⟨ℓ, hℓ, hne, hd, _, hp, _⟩ := A386703.common_prime n (by omega) hi
  refine ⟨ℓ, hℓ, hne, ?_⟩
  rw [Nat.factorization_eq_zero_of_not_dvd hp]
  exact hℓ.factorization_pos_of_dvd (by omega) hd
