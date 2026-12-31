import OMAStatements.S_oeis_a191457

-- Reduction oeis-a191457.R1
-- Credit: @Rahpaka
-- Source: https://oeis.org/A191457

/-!
A first-divisor identity on short intervals for the eleven quadratic shifts.

Choose p strictly between k² and (k+1)²−110. Then every shifted value
lies between the same two squares. To sieve all eleven values, take the
product F and remove multiples of primes up to B = k / (1 + floor(log₂ k)).
The last removals occur at primes in (B,k]. Charging p to the first prime
that removes it avoids all overlap between shifts and between divisors.
The two estimates are open. The identity is unconditional.
-/

namespace OMA.R_oeis_a191457_R1

open Finset
open scoped Classical

/-- On arbitrarily large scales the initial sifted count is ≫ k / log(k)^11. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ K : ℕ, ∃ k ≥ K,
    let B := k / (Nat.log 2 k + 1)
    let I := Ioo (k ^ 2) ((k + 1) ^ 2 - 110)
    let F := fun p : ℕ => ∏ i ∈ range 11, (i ^ 2 + i + p)
    k < A * (Nat.log 2 k) ^ 11 * #(I.filter fun p => B < (F p).minFac)

/-- The total count of first hits in the last sieve interval is o(k / log(k)^11). -/
def H2 : Prop :=
  ∀ A : ℕ, ∃ K : ℕ, ∀ k ≥ K,
    let B := k / (Nat.log 2 k + 1)
    let I := Ioo (k ^ 2) ((k + 1) ^ 2 - 110)
    let F := fun p : ℕ => ∏ i ∈ range 11, (i ^ 2 + i + p)
    A * (Nat.log 2 k) ^ 11 *
      (∑ r ∈ (Ioc B k).filter Nat.Prime,
        #(I.filter fun p => r ∣ F p ∧ ∀ q < r, Nat.Prime q → ¬ q ∣ F p)) ≤ k

lemma prod_ne_one (p : ℕ) (hp : 1 < p) :
    (∏ i ∈ range 11, (i ^ 2 + i + p)) ≠ 1 := by
  have hd := dvd_prod_of_mem (fun i : ℕ => i ^ 2 + i + p) (show 0 ∈ range 11 by decide)
  intro he
  rw [he] at hd
  have hh := Nat.le_of_dvd (by decide : 0 < 1) hd
  simp at hh
  omega

lemma tuple_iff (p k : ℕ) (hk : 2 ≤ k) (hl : k ^ 2 < p) (hu : p + 110 < (k + 1) ^ 2) :
    (∀ i < 11, Nat.Prime (i ^ 2 + i + p)) ↔
    k < (∏ i ∈ range 11, (i ^ 2 + i + p)).minFac := by
  let F := ∏ i ∈ range 11, (i ^ 2 + i + p)
  have hp : k < p := lt_of_le_of_lt (Nat.le_self_pow (by decide) k) hl
  have hprime : F.minFac.Prime := Nat.minFac_prime (prod_ne_one p (by omega))
  constructor
  · intro hall
    have hd : F.minFac ∣ ∏ i ∈ range 11, (i ^ 2 + i + p) := Nat.minFac_dvd F
    obtain ⟨i, hi, hdiv⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hd
    have he := (Nat.prime_dvd_prime_iff_eq hprime (hall i (mem_range.mp hi))).mp hdiv
    change k < F.minFac
    rw [he]
    omega
  · intro h i hi
    by_contra hc
    have hsq := Nat.minFac_sq_le_self (by omega) hc
    have hle : F.minFac ≤ (i ^ 2 + i + p).minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (show i ^ 2 + i + p ≠ 1 by omega)).two_le
        ((Nat.minFac_dvd _).trans (dvd_prod_of_mem (fun j => j ^ 2 + j + p) (mem_range.mpr hi)))
    have hpow := Nat.pow_le_pow_left (show k + 1 ≤ (i ^ 2 + i + p).minFac from
      Nat.lt_of_lt_of_le h hle) 2
    have hb := Nat.pow_le_pow_left (show i ≤ 10 by omega) 2
    omega

lemma first_hit {r m : ℕ} (hr : r.Prime) (hm : m ≠ 1) :
    (r ∣ m ∧ ∀ q < r, Nat.Prime q → ¬ q ∣ m) ↔ m.minFac = r := by
  constructor
  · rintro ⟨hd, h⟩
    exact le_antisymm (Nat.minFac_le_of_dvd hr.two_le hd) (le_of_not_gt fun ht =>
      h _ ht (Nat.minFac_prime hm) (Nat.minFac_dvd m))
  · rintro rfl
    exact ⟨Nat.minFac_dvd _, fun q hq hpr hd => hq.not_ge (Nat.minFac_le_of_dvd hpr.two_le hd)⟩

lemma split (k B : ℕ) (hk : 2 ≤ k) (hB : B ≤ k) :
    let I := Ioo (k ^ 2) ((k + 1) ^ 2 - 110)
    let F := fun p : ℕ => ∏ i ∈ range 11, (i ^ 2 + i + p);
    #(I.filter fun p => k < (F p).minFac) +
      (∑ r ∈ (Ioc B k).filter Nat.Prime,
        #(I.filter fun p => r ∣ F p ∧ ∀ q < r, Nat.Prime q → ¬ q ∣ F p)) =
    #(I.filter fun p => B < (F p).minFac) := by
  intro I F
  let S := I.filter fun p => B < (F p).minFac
  let P := fun p => k < (F p).minFac
  let D := S.filter fun p => ¬P p
  have hne {p : ℕ} (hp : p ∈ I) : F p ≠ 1 := by
    have hl := (mem_Ioo.mp hp).1
    exact prod_ne_one p (by nlinarith)
  have hp : S.filter P = I.filter P := by
    unfold S
    rw [filter_filter]
    exact filter_congr fun p _ => and_iff_right_of_imp fun h => hB.trans_lt h
  have hd (p : ℕ) : p ∈ D ↔ p ∈ I ∧ B < (F p).minFac ∧ (F p).minFac ≤ k := by
    simp only [D, S, P, mem_filter, not_lt, and_assoc]
  have hm : (D : Set ℕ).MapsTo (fun p => (F p).minFac) ((Ioc B k).filter Nat.Prime) := by
    intro p h
    obtain ⟨hi, hlo, hhi⟩ := (hd p).mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,hhi⟩, Nat.minFac_prime (hne hi)⟩
  have he := card_filter_add_card_filter_not (s := S) P
  change #(S.filter P) + #D = #S at he
  rw [hp, card_eq_sum_card_fiberwise hm] at he
  refine Eq.trans ?_ he
  apply congrArg (fun z => #(I.filter P) + z)
  apply sum_congr rfl
  intro r hr
  obtain ⟨hi,hpr⟩ := mem_filter.mp hr
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  apply congrArg Finset.card
  ext p
  rw [mem_filter (s := D), mem_filter (s := I), hd]
  by_cases hpi : p ∈ I
  · rw [first_hit hpr (hne hpi)]
    simp only [hpi, true_and]
    omega
  · simp [hpi]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a191457.main := by
  rintro ⟨A, lower⟩ upper
  obtain ⟨K, upper⟩ := upper A
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨k, hk, hmany⟩ := lower (max 2 (max K N))
  have hfew := upper k (by omega)
  have he := split k (k / (Nat.log 2 k + 1)) (by omega) (Nat.div_le_self _ _)
  dsimp only at hmany hfew he
  rw [← he, Nat.mul_add] at hmany
  have hpos : 0 < #((Ioo (k ^ 2) ((k + 1) ^ 2 - 110)).filter fun p =>
      k < (∏ i ∈ range 11, (i ^ 2 + i + p)).minFac) := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero, zero_add] at hmany
    exact hfew.not_gt hmany
  obtain ⟨p,hp⟩ := card_pos.mp hpos
  obtain ⟨hi,hfac⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hi
  have hpr := (tuple_iff p k (by omega) hl (by omega)).mpr hfac
  have hgt := lt_of_le_of_lt (Nat.le_self_pow (by decide) k) (mem_Ioo.mp hi).1
  exact ⟨p, ⟨by simpa using hpr 0 (by decide), fun i _ h => hpr i (by omega)⟩, by omega⟩

end OMA.R_oeis_a191457_R1
