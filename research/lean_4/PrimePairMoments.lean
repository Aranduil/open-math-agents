import Mathlib

/-! The finite second-moment inequality and the prime-pair parametrization used in
the density-one proof for A337121. The analytic input is Tao–Teräväinen, Theorem 1.6.
-/

namespace PrimePairMoments

open Finset

/-- Largest odd prime factor, taking the value one when there is none. -/
def largestOddFactor (n : ℕ) : ℕ := max 1 ((n.primeFactors.filter (fun p => p ≠ 2)).sup id)

theorem factor_two_mul {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    largestOddFactor (2*r) = r := by
  have hn : 2*r ≠ 0 := Nat.mul_ne_zero (by decide) hr.ne_zero
  have hset : (2*r).primeFactors.filter (fun p => p ≠ 2) = {r} := by
    ext p
    simp only [mem_filter, Nat.mem_primeFactors, mem_singleton]
    constructor
    · rintro ⟨⟨hp, hdvd, _⟩, hp2⟩
      rcases hp.dvd_mul.mp hdvd with hd | hd
      · exact False.elim (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
      · exact (Nat.prime_dvd_prime_iff_eq hp hr).mp hd
    · rintro rfl
      exact ⟨⟨hr, dvd_mul_left .., hn⟩, hr2⟩
  simpa [largestOddFactor, hset] using (show 1 ≤ r by have := hr.two_le; omega)

/-- Every triple of prime linear forms used in the moment argument gives an actual A337121 witness. -/
theorem witness (q t : ℕ) (ht : t.Prime) (hr : (q-2*t).Prime) (hu : (2*q-3*t).Prime)
    (ht2 : 2 < t) (hr2 : 2 < q-2*t) (hleft : q < 3*t) (hright : 2*t < q) :
    let x := 2*q-3*t
    let y := t
    x.Prime ∧ y.Prime ∧ x ≠ 2 ∧ y ≠ 2 ∧ y < x ∧ x < q ∧
      y < x + largestOddFactor (x-y) ∧ x+y = q+largestOddFactor (x-y) := by
  dsimp only
  have hd : 2*q-3*t-t = 2*(q-2*t) := by omega
  rw [hd, factor_two_mul hr (by omega)]
  exact ⟨hu, ht, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Expanding both weighted moments makes the cancellation of the local constants explicit. -/
theorem variance_eq {ι : Type*} (S : Finset ι) (w T : ι → ℝ) (m : ℝ) :
    (∑ q ∈ S, w q * (T q - m)^2) =
      (∑ q ∈ S, w q * (T q)^2) - 2*m*(∑ q ∈ S, w q*T q) + m^2*(∑ q ∈ S, w q) := by
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- If the weight at every exceptional member is at least `h`, the total second moment
bounds the number below half the predicted main term `m`. -/
theorem exceptional_count {ι : Type*} (S : Finset ι) (w T : ι → ℝ) (m h : ℝ)
    (hm : 0 ≤ m) (hw : ∀ q ∈ S, 0 ≤ w q)
    (low : ∀ q ∈ S, T q < m/2 → h ≤ w q) :
    let B := S.filter (fun q => T q < m/2)
    (B.card : ℝ)*h*m^2/4 ≤ ∑ q ∈ S, w q*(T q-m)^2 := by
  classical
  intro B
  have hl : ∀ q ∈ B, h*(m/2)^2 ≤ w q*(T q-m)^2 := by
    intro q hq
    have hq' := mem_filter.mp hq
    have ht : m/2 ≤ m - T q := by linarith [hq'.2]
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ m/2) ht 2
    exact (mul_le_mul_of_nonneg_right (low q hq'.1 hq'.2) (sq_nonneg _)).trans (by
      nlinarith [mul_le_mul_of_nonneg_left hs (hw q hq'.1)])
  calc
    _ = ∑ _q ∈ B, h*(m/2)^2 := by simp; ring
    _ ≤ ∑ q ∈ B, w q*(T q-m)^2 := sum_le_sum hl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q hq _ =>
      mul_nonneg (hw q hq) (sq_nonneg _)

/-- The locally admissible values of the parameter for a given target class. -/
def allowed {p : ℕ} [Fact p.Prime] (q : ZMod p) : Finset (ZMod p) :=
  univ.filter (fun t => t ≠ 0 ∧ q - 2*t ≠ 0 ∧ 2*q - 3*t ≠ 0)

theorem scale_allowed {p : ℕ} [Fact p.Prime] {q : ZMod p} (hq : q ≠ 0) (t : ZMod p) :
    q*t ∈ allowed q ↔ t ∈ allowed (1 : ZMod p) := by
  simp only [allowed, mem_filter, mem_univ, true_and, mul_one]
  rw [show q-2*(q*t) = q*(1-2*t) by ring, show 2*q-3*(q*t) = q*(2-3*t) by ring]
  simp [hq]

theorem card_allowed {p : ℕ} [Fact p.Prime] (q : ZMod p) (hq : q ≠ 0) :
    (allowed q).card = (allowed (1 : ZMod p)).card := by
  symm
  apply card_bij (fun t _ => q*t)
  · exact fun t ht => (scale_allowed hq t).2 ht
  · exact fun _ _ _ _ h => mul_left_cancel₀ hq h
  · intro b hb
    have H : q * (b/q) = b := by field_simp
    exact ⟨b/q, (scale_allowed hq _).1 (H.symm ▸ hb : q * (b/q) ∈ allowed q), H⟩

theorem card_allowed_two : (allowed (1 : ZMod 2)).card = 1 := by decide
theorem card_allowed_three : (allowed (1 : ZMod 3)).card = 1 := by decide

theorem card_allowed_large {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    (allowed (1 : ZMod p)).card = p-3 := by
  have two : (2 : ZMod p) ≠ 0 := by
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)
      ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have three : (3 : ZMod p) ≠ 0 := by
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < p)
      ((ZMod.natCast_eq_zero_iff 3 p).mp h)
  have h12 : (1/2 : ZMod p) ≠ 0 := div_ne_zero one_ne_zero two
  have h23 : (2/3 : ZMod p) ≠ 0 := div_ne_zero two three
  have hdiff : (1/2 : ZMod p) ≠ 2/3 := by
    intro h
    field_simp [two, three] at h
    have : (1 : ZMod p) = 0 := by linear_combination -h
    exact one_ne_zero this
  have eqs : allowed (1 : ZMod p) = ({0, 1/2, 2/3} : Finset (ZMod p))ᶜ := by
    ext t
    have h1 : t = 1/2 ↔ 1-2*t = 0 := by rw [eq_div_iff two]; constructor <;> intro H <;> linear_combination -H
    have h2 : t = 2/3 ↔ 2-3*t = 0 := by rw [eq_div_iff three]; constructor <;> intro H <;> linear_combination -H
    simp only [allowed, mem_filter, mem_univ, true_and, mul_one, mem_compl, mem_insert, mem_singleton, h1, h2]
    tauto
  rw [eqs, card_compl, ZMod.card]
  have h0 : (0 : ZMod p) ∉ ({1/2, 2/3} : Finset (ZMod p)) := by
    simp only [mem_insert, mem_singleton]; exact not_or.mpr ⟨h12.symm, h23.symm⟩
  have h1 : (1/2 : ZMod p) ∉ ({2/3} : Finset (ZMod p)) := by simpa only [mem_singleton] using hdiff
  rw [card_insert_of_notMem h0, card_insert_of_notMem h1, card_singleton]

/-- With the target residue fixed and nonzero, the two parameter coordinates in the
second moment give the Cartesian square of the one-parameter local choices. -/
theorem conditional_second_card {p : ℕ} [Fact p.Prime] (q : ZMod p) (hq : q ≠ 0) :
    ((allowed q) ×ˢ (allowed q)).card = (allowed (1 : ZMod p)).card^2 := by
  rw [card_product, card_allowed q hq, sq]

#print axioms card_allowed
#print axioms card_allowed_large
#print axioms conditional_second_card
#print axioms factor_two_mul
#print axioms witness
#print axioms variance_eq
#print axioms exceptional_count

end PrimePairMoments
