import OMAReductions.R_Arxiv_2501_03234_conjecture_4_1_R2

-- Credit: @Qwert-ly

/-!
For an odd row a the substitution j ↦ aj mod p gives the same row sum
at its inverse modulo 2p, and the opposite sum at its negative inverse.
Remove both kinds of rows when their partner b is short. Only negative
partners can cost anything. We recognize their short indices by inverting
2p modulo b and reserve one quotient for each of them.

H1 is a weighted sieve entirely below the square root. H2 asks for a
surplus on the remaining rows to cover the short remainder errors.
The Euclidean and reflection identities are from the parent by @Ethant35.
-/

namespace OMA.R_Arxiv_2501_03234_conjecture_4_1_R2_H1_R1

open Finset
open scoped Classical

/-- Reserve quotients for negative inverse partners. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 < p →
    let E := ((Ico 3 p).filter Odd).filter (fun b => b ≤ p / b)
    let D := E.filter (fun b => ∃ k : ℕ, 0 < k ∧ 2*k < b ∧
      (2*k*p) % b = 1 ∧ Even (b / (2*k)))
    2 + 2 * (∑ b ∈ D, ((p / b : ℕ) : ℤ)) ≤
      ∑ b ∈ E, (((p / b : ℕ) : ℤ) + 1 - (p % b : ℕ))

/-- Discrepancy on rows with no short inverse of either sign. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 < p →
    let A := (Ico 3 p).filter Odd
    let E := A.filter (fun b => b ≤ p / b)
    let O := (A.filter (fun a => p / a < a)).filter (fun a => Odd (p % a))
    let M := O.filter (fun a => ∀ b ∈ E,
      a*b % (2*p) ≠ 1 ∧ (a*b+1) % (2*p) ≠ 0)
    (∑ b ∈ E, (((p % b : ℕ) : ℤ) - 1)) ≤
      ∑ a ∈ M, ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a*j/p)

section Helpers

open OMA.R_Arxiv_2501_03234_conjecture_4_1_R2
  (coprime_mod prime_coprime F_step row_lower residual)

private def row (p a : ℕ) : ℤ :=
  ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a*j/p)

private lemma cancelResidue {p a x y : ℕ} (hc : a.Coprime p)
    (hx : x < p) (hy : y < p) (he : a*x % p = a*y % p) : x = y := by
  have aux (u v : ℕ) (hu : u < p) (h : a*u % p = a*v % p) : u ≤ v := by
    have hd : p ∣ a * (u-v) := by
      refine ⟨a*u/p - a*v/p, ?_⟩
      rw [Nat.mul_sub, Nat.mul_sub]
      have h₁ := Nat.div_add_mod (a*u) p
      have h₂ := Nat.div_add_mod (a*v) p
      omega
    have hs := hc.symm.dvd_of_dvd_mul_left hd
    by_contra bad
    have := Nat.le_of_dvd (show 0 < u-v by omega) hs
    omega
  exact le_antisymm (aux x y hx he) (aux y x hy he.symm)

private lemma permute {p a : ℕ} (hc : a.Coprime p) (f : ℕ → ℤ) :
    ∑ j ∈ Ico 1 p, f j = ∑ j ∈ Ico 1 p, f (a*j % p) := by
  let g (j : ℕ) := a*j % p
  have inj : Set.InjOn g ↑(Ico 1 p) := by
    intro x hx y hy he
    exact cancelResidue hc (mem_Ico.mp hx).2 (mem_Ico.mp hy).2 he
  have sub : (Ico 1 p).image g ⊆ Ico 1 p := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨lo, hi⟩ := mem_Ico.mp hx
    refine mem_Ico.mpr ⟨?_, Nat.mod_lt _ (by omega)⟩
    by_contra bad
    have he : a*x % p = a*0 % p := by
      unfold g at bad
      rw [mul_zero, Nat.zero_mod]
      omega
    have := cancelResidue hc hi (by omega : 0 < p) he
    omega
  have eq : (Ico 1 p).image g = Ico 1 p :=
    eq_of_subset_of_card_le sub (card_image_of_injOn inj).ge
  calc
    _ = ∑ j ∈ (Ico 1 p).image g, f j := by rw [eq]
    _ = _ := sum_image inj

private lemma transport {p a b : ℕ} (hp : 0 < p) (hc : a.Coprime p)
    (hb : Odd b) (s : ℤ)
    (hs : ∀ j ∈ Ico 1 p, (-1 : ℤ) ^ (a*b*j/p) = s) :
    row p b = s * row p a := by
  unfold row
  rw [permute hc (fun j => (-1 : ℤ) ^ (b*j/p)), Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have split : a*b*j/p = b*(a*j/p) + b*(a*j%p)/p := by
    have eq : a*b*j = b*(a*j%p) + p*(b*(a*j/p)) := by
      calc
        _ = b * (p*(a*j/p) + a*j%p) := by rw [Nat.div_add_mod]; ring
        _ = _ := by ring
    rw [eq, Nat.add_mul_div_left _ _ hp, add_comm]
  have pair := hs j hj
  rw [split, pow_add, pow_mul, hb.neg_one_pow] at pair
  rcases neg_one_pow_eq_or ℤ (a*j/p) with h | h <;>
    rw [h] at pair ⊢ <;> linarith

private lemma positivePartner {p a b : ℕ} (hp : 0 < p) (hc : a.Coprime p)
    (hb : Odd b) (h : a*b % (2*p) = 1) : row p b = 1 * row p a := by
  apply transport hp hc hb
  intro j hj
  have hi := (mem_Ico.mp hj).2
  obtain ⟨k, hk⟩ : ∃ k, a*b = 2*p*k+1 := by
    refine ⟨a*b/(2*p), ?_⟩
    have := Nat.div_add_mod (a*b) (2*p)
    omega
  have eq : a*b*j = j + p*(2*(k*j)) := by rw [hk]; ring
  rw [eq, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hi, zero_add, pow_mul]
  norm_num

private lemma negativePartner {p a b : ℕ} (hp : 0 < p) (hc : a.Coprime p)
    (hb : Odd b) (h : (a*b+1) % (2*p) = 0) : row p b = (-1) * row p a := by
  apply transport hp hc hb
  intro j hj
  obtain ⟨lo, hi⟩ := mem_Ico.mp hj
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
  have eq : a*b*j + p = (p-j) + p*(2*(k*j)) := by
    calc
      _ = (p-j) + (a*b+1)*j := by rw [add_mul, one_mul]; omega
      _ = _ := by rw [hk]; ring
  have floor : a*b*j/p + 1 = 2*(k*j) := by
    have e := congrArg (fun n : ℕ => n/p) eq
    change (a*b*j+p)/p = ((p-j)+p*(2*(k*j)))/p at e
    rw [Nat.add_div_right _ hp, Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt (show p-j < p by omega), zero_add] at e
    exact e
  have e : (-1 : ℤ) ^ (a*b*j/p+1) = 1 := by rw [floor, pow_mul]; norm_num
  rw [pow_succ] at e
  linarith

private lemma shortUpper {p b : ℕ} (hp : p.Prime) (hb : Odd b)
    (lo : 3 ≤ b) (hi : b < p) :
    row p b ≤ ((p/b : ℕ) : ℤ) + (((p%b : ℕ) : ℤ) - 1) := by
  have hr := (coprime_mod p b hp (by omega) hi).2
  unfold row
  rw [F_step b p (by omega) hr, if_pos hb]
  have upper : (∑ j ∈ Ico 1 (p%b), (-1 : ℤ) ^ (b*j/(p%b))) ≤
      ∑ _j ∈ Ico 1 (p%b), (1 : ℤ) := by
    apply sum_le_sum
    intro j _
    rcases neg_one_pow_eq_or ℤ (b*j/(p%b)) with h | h <;> omega
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hr] at upper
  push_cast at upper
  omega

private def marked (p b : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ 2*k < b ∧ (2*k*p) % b = 1 ∧ Even (b / (2*k))

/-- From ab+1 = 2kp we get floor(b/(2k)) = floor(p/a). -/
private lemma mark {p a b : ℕ} (hp : Odd p) (ha : Odd a) (hb : Odd b)
    (ha₀ : 3 ≤ a) (ha₁ : a < p) (hb₀ : 3 ≤ b)
    (hr : Odd (p%a)) (hn : (a*b+1) % (2*p) = 0) : marked p b := by
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hn
  have eq : 2*k*p = a*b+1 := by rw [hk]; ring
  have pos : 0 < k := by
    by_contra bad
    rw [show k = 0 by omega, mul_zero, zero_mul] at eq
    omega
  have lt : 2*k < b := by
    have le : 2*k ≤ b := by
      by_contra bad
      have h₁ := Nat.mul_lt_mul_of_pos_right (show b < 2*k by omega)
        (show 0 < p by omega)
      have h₂ := Nat.mul_lt_mul_of_pos_right ha₁ (show 0 < b by omega)
      rw [mul_comm p b] at h₂
      omega
    have := Nat.odd_iff.mp hb
    omega
  have rem : (2*k*p) % b = 1 := by
    rw [eq, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_left b a), zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (show 1 < b by omega)]
  refine ⟨k, pos, lt, rem, ?_⟩
  have ra := Nat.odd_iff.mp hr
  have rb := Nat.mod_lt p (show 0 < a by omega)
  have split : a * (p/a * (2*k)) + 2*k*(p%a) = a*b+1 := by
    calc
      _ = 2*k*(a*(p/a)+p%a) := by ring
      _ = _ := by rw [Nat.div_add_mod, eq]
  have low : p/a ≤ b/(2*k) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 2*k)]
    by_contra bad
    have h₁ := Nat.mul_lt_mul_of_pos_left (show b < p/a * (2*k) by omega)
      (show 0 < a by omega)
    have := Nat.mul_pos (show 0 < 2*k by omega) (show 0 < p%a by omega)
    omega
  have high : b/(2*k) < p/a + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2*k)]
    apply (Nat.mul_lt_mul_left (show 0 < a by omega)).mp
    have := Nat.mul_lt_mul_of_pos_left rb (show 0 < 2*k by omega)
    rw [show a*((p/a+1)*(2*k)) = a*(p/a*(2*k)) + 2*k*a by ring]
    omega
  rw [show b/(2*k) = p/a by omega]
  by_contra bad
  have oq : Odd (p/a) := by
    by_contra hn
    exact bad (Nat.not_odd_iff_even.mp hn)
  have h₁ := Nat.odd_iff.mp (ha.mul oq)
  have h₂ := Nat.odd_iff.mp hp
  have h₃ := Nat.div_add_mod p a
  omega

private lemma uniquePartner {p b x y : ℕ} (hc : b.Coprime p)
    (hx : x < p) (hy : y < p)
    (ex : (x*b+1) % (2*p) = 0) (ey : (y*b+1) % (2*p) = 0) : x = y := by
  apply cancelResidue hc hx hy
  have aux (a : ℕ) (h : (a*b+1) % (2*p) = 0) : b*a % p + 1 = p := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
    have eq : b*a + 1 = p*(2*k) := by rw [mul_comm b a, hk]; ring
    have h₁ := Nat.div_add_mod (b*a) p
    have h₂ := Nat.mod_lt (b*a) (show 0 < p by omega)
    have lt : b*a/p < 2*k := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p), mul_comm (2*k)]
      omega
    have := Nat.mul_le_mul_left p (show b*a/p + 1 ≤ 2*k by omega)
    rw [mul_add, mul_one] at this
    omega
  have hx₁ := aux x ex
  have hy₁ := aux y ey
  omega

private noncomputable def cost (p b : ℕ) : ℤ :=
  (if marked p b then ((p/b : ℕ) : ℤ) else 0) + (((p%b : ℕ) : ℤ) - 1)

private noncomputable def charge (p a b : ℕ) : ℤ :=
  if (a*b+1) % (2*p) = 0 then cost p b else 0

private lemma cost_nonneg {p b : ℕ} (hp : p.Prime) (lo : 3 ≤ b) (hi : b < p) :
    0 ≤ cost p b := by
  have := (coprime_mod p b hp (by omega) hi).2
  have hq : 0 ≤ ((p/b : ℕ) : ℤ) := Nat.cast_nonneg _
  unfold cost
  split <;> omega

private lemma column {p b : ℕ} (hp : p.Prime) (lo : 3 ≤ b) (hi : b < p)
    (O : Finset ℕ) (bound : ∀ a ∈ O, a < p) :
    ∑ a ∈ O, charge p a b ≤ cost p b := by
  have hc := prime_coprime hp (mem_Ico.mpr (show 1 ≤ b ∧ b < p by omega))
  let T := O.filter (fun a => (a*b+1) % (2*p) = 0)
  have card : T.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx₁, hx₂⟩ := mem_filter.mp hx
    obtain ⟨hy₁, hy₂⟩ := mem_filter.mp hy
    exact uniquePartner hc (bound x hx₁) (bound y hy₁) hx₂ hy₂
  unfold charge
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  change (T.card : ℤ) * cost p b ≤ cost p b
  have le : (T.card : ℤ) ≤ 1 := by omega
  simpa using mul_le_mul_of_nonneg_right le (cost_nonneg hp lo hi)

private lemma cover {p a : ℕ} (hp : p.Prime) (ho : Odd p)
    (ha : Odd a) (lo : 3 ≤ a) (hi : a < p) (hr : Odd (p%a))
    (E : Finset ℕ) (short : ∀ b ∈ E, (3 ≤ b ∧ b < p) ∧ Odd b ∧ b ≤ p/b)
    (bad : ¬ ∀ b ∈ E, a*b % (2*p) ≠ 1 ∧ (a*b+1) % (2*p) ≠ 0) :
    0 ≤ row p a + ∑ b ∈ E, charge p a b := by
  have nn (b : ℕ) (hb : b ∈ E) : 0 ≤ charge p a b := by
    obtain ⟨⟨l, u⟩, _⟩ := short b hb
    unfold charge
    split
    · exact cost_nonneg hp l u
    · exact le_rfl
  have hc := prime_coprime hp (mem_Ico.mpr (show 1 ≤ a ∧ a < p by omega))
  by_contra fail
  apply bad
  intro b h
  obtain ⟨⟨l, u⟩, ob, le⟩ := short b h
  constructor
  · intro e
    have eq := positivePartner hp.pos hc ob e
    rw [one_mul] at eq
    have low : ((p/b : ℕ) : ℤ) + 1 - (p%b : ℕ) ≤ row p b :=
      row_lower hp ob l u
    have := Nat.mod_lt p (show 0 < b by omega)
    have total : 0 ≤ ∑ c ∈ E, charge p a c := sum_nonneg nn
    omega
  · intro e
    have eq := negativePartner hp.pos hc ob e
    rw [neg_one_mul] at eq
    have up := shortUpper hp ob l u
    have one : charge p a b ≤ ∑ c ∈ E, charge p a c := single_le_sum nn h
    rw [charge, if_pos e, cost, if_pos (mark ho ha ob lo hi l hr e)] at one
    omega

private lemma tally {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (E O : Finset ℕ) (short : ∀ b ∈ E, (3 ≤ b ∧ b < p) ∧ Odd b ∧ b ≤ p/b)
    (long : ∀ a ∈ O, (3 ≤ a ∧ a < p) ∧ Odd a ∧ Odd (p%a)) :
    (∑ a ∈ O.filter (fun a => ∀ b ∈ E,
        a*b % (2*p) ≠ 1 ∧ (a*b+1) % (2*p) ≠ 0), row p a) ≤
      (∑ a ∈ O, row p a) + (∑ b ∈ E, cost p b) := by
  have col : (∑ a ∈ O, ∑ b ∈ E, charge p a b) ≤ ∑ b ∈ E, cost p b := by
    rw [sum_comm]
    refine sum_le_sum fun b hb => ?_
    exact column hp (short b hb).1.1 (short b hb).1.2 O
      (fun a h => (long a h).1.2)
  refine le_trans ?_ (add_le_add (le_refl (∑ a ∈ O, row p a)) col)
  rw [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun a h => ?_
  obtain ⟨⟨lo, hi⟩, ha, hr⟩ := long a h
  split
  · rename_i good
    have zero : ∑ b ∈ E, charge p a b = 0 := by
      refine sum_eq_zero fun b hb => ?_
      rw [charge, if_neg (good b hb).2]
    rw [zero, add_zero]
  · rename_i bad
    exact cover hp ho ha lo hi hr E short bad

private lemma hitRow {p a : ℕ} (hp : p.Prime) (ha : Odd a)
    (lo : 3 ≤ a) (hi : a < p) (hr : Odd (p%a)) :
    row p a = ((p/a : ℕ) : ℤ) + (p%a : ℕ) - 1 -
      4 * ((Ico 1 ((p%a+1)/2)).filter (fun j => p%a ≤ a*j % (2*(p%a)))).card := by
  obtain ⟨hc, pos⟩ := coprime_mod p a hp (by omega) hi
  unfold row
  rw [F_step a p (by omega) pos, if_pos ha, residual pos hc ha,
    if_neg (fun h => h.1 hr)]
  ring

theorem main : H1 → H2 → OMA.R_Arxiv_2501_03234_conjecture_4_1_R2.H1 := by
  intro h₁ h₂ p hp big
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  by_cases small : p ≤ 7
  · have := Nat.odd_iff.mp ho
    have eq : p = 7 := by omega
    subst p
    have interval : Ico 3 (7 : ℕ) = {3, 4, 5, 6} := by
      ext a
      simp only [mem_Ico, mem_insert, mem_singleton]
      omega
    norm_num [interval, filter_insert, filter_singleton, Nat.odd_iff, sum_insert]
  have gt : 7 < p := by omega
  let A := (Ico 3 p).filter Odd
  let E := A.filter (fun b => b ≤ p/b)
  let O := (A.filter (fun a => p/a < a)).filter (fun a => Odd (p%a))
  let D := E.filter (marked p)
  let M := O.filter (fun a => ∀ b ∈ E,
    a*b % (2*p) ≠ 1 ∧ (a*b+1) % (2*p) ≠ 0)
  let B := ∑ b ∈ E, (((p/b : ℕ) : ℤ) + 1 - (p%b : ℕ))
  let Q := ∑ b ∈ D, ((p/b : ℕ) : ℤ)
  let R := ∑ b ∈ E, (((p%b : ℕ) : ℤ) - 1)
  have short (b : ℕ) (h : b ∈ E) : (3 ≤ b ∧ b < p) ∧ Odd b ∧ b ≤ p/b := by
    obtain ⟨hA, le⟩ := mem_filter.mp h
    obtain ⟨hb, ob⟩ := mem_filter.mp hA
    exact ⟨mem_Ico.mp hb, ob, le⟩
  have long (a : ℕ) (h : a ∈ O) : (3 ≤ a ∧ a < p) ∧ Odd a ∧ Odd (p%a) := by
    obtain ⟨hL, hr⟩ := mem_filter.mp h
    obtain ⟨hA, _⟩ := mem_filter.mp hL
    obtain ⟨ha, oa⟩ := mem_filter.mp hA
    exact ⟨mem_Ico.mp ha, oa, hr⟩
  have reserve : 2 + 2 * Q ≤ B := h₁ p hp gt
  have surplus : R ≤ ∑ a ∈ M, row p a := h₂ p hp gt
  have total : (∑ b ∈ E, cost p b) = Q + R := by
    simp only [Q, D, R, cost, sum_add_distrib, sum_filter]
  have bound : (∑ a ∈ M, row p a) ≤
      (∑ a ∈ O, row p a) + (∑ b ∈ E, cost p b) := tally hp ho E O short long
  rw [total] at bound
  have result : 2 ≤ B + 2 * ∑ a ∈ O, row p a := by omega
  have eq (a : ℕ) (h : a ∈ O) := hitRow hp (long a h).2.1
    (long a h).1.1 (long a h).1.2 (long a h).2.2
  rw [sum_congr rfl eq] at result
  exact result

end Helpers

end OMA.R_Arxiv_2501_03234_conjecture_4_1_R2_H1_R1
