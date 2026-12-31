import OMAStatements.S_oeis_a262447

-- Reduction oeis-a262447.R1 of A262447: Primes p such that pi(p^2) = pi(q^2) + pi(r^2) for some distinct primes q and r.
-- Credit: @Antimony67
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a262447_R1

/- A finite Fourier reduction for Sun's A262447. The three prime intervals
are disjoint. After scaling, the surface u² = v² + w² runs through their
interior. The cyclic modulus exceeds both sides of every proposed equality.
The motivation for H1 is that the predicted normalized low-frequency
limit is the density at zero of (u² - v² - w²) / 98 for independent
uniform points in these intervals after rescaling. It exceeds 3.
H2 allows cancellation between scales in (Y,2Y], before taking a norm.
It asks for a bound on arbitrary intervals of the remaining frequencies. -/

def H1 : Prop :=
  ∃ B : ℕ, ∀ X : ℕ, B < X →
    let P := (Finset.Ioc (5 * X) (7 * X)).filter Nat.Prime
    let Q := (Finset.Ioc (3 * X) (4 * X)).filter Nat.Prime
    let R := (Finset.Ioc (4 * X) (5 * X)).filter Nat.Prime
    let m := 2 * Nat.primeCounting ((7 * X) ^ 2) + 1
    let k := Nat.log 2 X + 1
    let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ))
    let F : ℕ → ℂ := fun t =>
      (∑ p ∈ P, (z ^ Nat.primeCounting (p ^ 2)) ^ t) *
      (∑ q ∈ Q, ((z ^ Nat.primeCounting (q ^ 2))⁻¹) ^ t) *
      (∑ r ∈ R, ((z ^ Nat.primeCounting (r ^ 2))⁻¹) ^ t)
    3 * (P.card : ℝ) * Q.card * R.card <
      (∑ t ∈ Finset.range m \ Finset.Ico k (m - k), F t).re

def H2 : Prop :=
  ∀ B : ℕ, ∃ Y : ℕ, B < Y ∧
    let W : ℕ → ℝ := fun X =>
      let P := (Finset.Ioc (5 * X) (7 * X)).filter Nat.Prime
      let Q := (Finset.Ioc (3 * X) (4 * X)).filter Nat.Prime
      let R := (Finset.Ioc (4 * X) (5 * X)).filter Nat.Prime
      3 * (P.card : ℝ) * Q.card * R.card
    let T : ℕ → ℕ → ℕ → ℂ := fun X a b =>
      let P := (Finset.Ioc (5 * X) (7 * X)).filter Nat.Prime
      let Q := (Finset.Ioc (3 * X) (4 * X)).filter Nat.Prime
      let R := (Finset.Ioc (4 * X) (5 * X)).filter Nat.Prime
      let m := 2 * Nat.primeCounting ((7 * X) ^ 2) + 1
      let k := Nat.log 2 X + 1
      let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ))
      let F : ℕ → ℂ := fun t =>
        (∑ p ∈ P, (z ^ Nat.primeCounting (p ^ 2)) ^ t) *
        (∑ q ∈ Q, ((z ^ Nat.primeCounting (q ^ 2))⁻¹) ^ t) *
        (∑ r ∈ R, ((z ^ Nat.primeCounting (r ^ 2))⁻¹) ^ t)
      ∑ t ∈ (Finset.Ico k (m - k) ∩ Finset.Ico a b), F t
    ∀ a b : ℕ, ‖∑ X ∈ Finset.Ioc Y (2 * Y), T X a b‖ ≤
      ∑ X ∈ Finset.Ioc Y (2 * Y), W X

lemma orthogonal {m i j l : ℕ} {z : ℂ} (hm : m ≠ 0) (hz : IsPrimitiveRoot z m)
    (hi : i < m) (hjl : j + l < m) (hne : i ≠ j + l) :
    ∑ t ∈ Finset.range m, (z ^ i) ^ t * ((z ^ j)⁻¹) ^ t * ((z ^ l)⁻¹) ^ t = 0 := by
  let w := z ^ i / z ^ (j + l)
  have hn : w ≠ 1 := by
    intro he
    have h : z ^ i = z ^ (j + l) := (div_eq_one_iff_eq (pow_ne_zero (j + l) (hz.ne_zero hm))).mp he
    exact hne (hz.pow_inj hi hjl h)
  have hp (s : ℕ) : (z ^ s) ^ m = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have hw : w ^ m = 1 := by
    dsimp only [w]
    rw [div_pow, hp, hp, div_one]
  have hsum : (∑ t ∈ Finset.range m, w ^ t) = 0 := by
    apply (mul_eq_zero.mp (show (∑ t ∈ Finset.range m, w ^ t) * (w - 1) = 0 by
      rw [geom_sum_mul, hw, sub_self])).resolve_right
    exact sub_ne_zero.mpr hn
  rw [← hsum]
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only [w]
  simp only [div_eq_mul_inv, pow_add, mul_inv, mul_pow, mul_assoc]

lemma expand_product (P Q R : Finset ℕ) (f g h : ℕ → ℂ) :
    (∑ p ∈ P, f p) * (∑ q ∈ Q, g q) * (∑ r ∈ R, h r) =
      ∑ p ∈ P, ∑ q ∈ Q, ∑ r ∈ R, f p * g q * h r := by
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have inner : f p * (∑ q ∈ Q, g q) = ∑ q ∈ Q, f p * g q := by
    rw [Finset.mul_sum]
  rw [inner, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]

lemma box_vanish (P Q R : Finset ℕ) {z : ℂ} {m : ℕ}
    (hm : m ≠ 0) (hz : IsPrimitiveRoot z m)
    (h : ∀ p ∈ P, ∀ q ∈ Q, ∀ r ∈ R,
      Nat.primeCounting (p ^ 2) < m ∧
      Nat.primeCounting (q ^ 2) + Nat.primeCounting (r ^ 2) < m ∧
      Nat.primeCounting (p ^ 2) ≠ Nat.primeCounting (q ^ 2) + Nat.primeCounting (r ^ 2)) :
    (∑ t ∈ Finset.range m,
      (∑ p ∈ P, (z ^ Nat.primeCounting (p ^ 2)) ^ t) *
      (∑ q ∈ Q, ((z ^ Nat.primeCounting (q ^ 2))⁻¹) ^ t) *
      (∑ r ∈ R, ((z ^ Nat.primeCounting (r ^ 2))⁻¹) ^ t)) = 0 := by
  simp only [expand_product P Q R]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r hr => ?_
  obtain ⟨hi, hjl, hne⟩ := h p hp q hq r hr
  exact orthogonal hm hz hi hjl hne

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262447.main := by
  intro low high hf
  obtain ⟨u, hu⟩ := hf.bddAbove
  obtain ⟨B, hB⟩ := low
  obtain ⟨Y, hy, hY⟩ := high (max u B)
  let D := Finset.Ioc Y (2 * Y)
  let b := 2 * Nat.primeCounting ((14 * Y) ^ 2) + 1
  let W : ℕ → ℝ := fun X =>
    let P := (Finset.Ioc (5 * X) (7 * X)).filter Nat.Prime
    let Q := (Finset.Ioc (3 * X) (4 * X)).filter Nat.Prime
    let R := (Finset.Ioc (4 * X) (5 * X)).filter Nat.Prime
    3 * (P.card : ℝ) * Q.card * R.card
  let T : ℕ → ℕ → ℕ → ℂ := fun X a b =>
    let P := (Finset.Ioc (5 * X) (7 * X)).filter Nat.Prime
    let Q := (Finset.Ioc (3 * X) (4 * X)).filter Nat.Prime
    let R := (Finset.Ioc (4 * X) (5 * X)).filter Nat.Prime
    let m := 2 * Nat.primeCounting ((7 * X) ^ 2) + 1
    let k := Nat.log 2 X + 1
    let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ))
    let F : ℕ → ℂ := fun t =>
      (∑ p ∈ P, (z ^ Nat.primeCounting (p ^ 2)) ^ t) *
      (∑ q ∈ Q, ((z ^ Nat.primeCounting (q ^ 2))⁻¹) ^ t) *
      (∑ r ∈ R, ((z ^ Nat.primeCounting (r ^ 2))⁻¹) ^ t)
    ∑ t ∈ (Finset.Ico k (m - k) ∩ Finset.Ico a b), F t
  have hi : ‖∑ X ∈ D, T X 0 b‖ ≤ ∑ X ∈ D, W X := hY 0 b
  have nonempty : D.Nonempty :=
    ⟨Y + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  have step : ∀ X ∈ D, W X < -(T X 0 b).re := by
    intro X hX
    obtain ⟨loX, upX⟩ := Finset.mem_Ioc.mp hX
    let P := (Finset.Ioc (5 * X) (7 * X)).filter Nat.Prime
    let Q := (Finset.Ioc (3 * X) (4 * X)).filter Nat.Prime
    let R := (Finset.Ioc (4 * X) (5 * X)).filter Nat.Prime
    let m := 2 * Nat.primeCounting ((7 * X) ^ 2) + 1
    let k := Nat.log 2 X + 1
    let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ))
    let F : ℕ → ℂ := fun t =>
      (∑ p ∈ P, (z ^ Nat.primeCounting (p ^ 2)) ^ t) *
      (∑ q ∈ Q, ((z ^ Nat.primeCounting (q ^ 2))⁻¹) ^ t) *
      (∑ r ∈ R, ((z ^ Nat.primeCounting (r ^ 2))⁻¹) ^ t)
    let J := Finset.Ico k (m - k)
    have hlo : W X < (∑ t ∈ Finset.range m \ J, F t).re := hB X (by omega)
    have hm : m ≠ 0 := by unfold m; omega
    have hz : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m hm
    have vanish : (∑ t ∈ Finset.range m, F t) = 0 := by
      apply box_vanish P Q R hm hz
      intro p hp q hq r hr
      obtain ⟨hp', hpp⟩ := Finset.mem_filter.mp hp
      obtain ⟨hq', hqp⟩ := Finset.mem_filter.mp hq
      obtain ⟨hr', hrp⟩ := Finset.mem_filter.mp hr
      have ep := Finset.mem_Ioc.mp hp'
      have eq := Finset.mem_Ioc.mp hq'
      have er := Finset.mem_Ioc.mp hr'
      have upper (a : ℕ) (ha : a ≤ 7 * X) :
          Nat.primeCounting (a ^ 2) ≤ Nat.primeCounting ((7 * X) ^ 2) :=
        Nat.monotone_primeCounting (Nat.pow_le_pow_left ha 2)
      have up := upper p ep.2
      have uq := upper q (by omega)
      have ur := upper r (by omega)
      refine ⟨by unfold m; omega, by unfold m; omega, ?_⟩
      intro e
      have hpSet : p ∈ OMA.S_oeis_a262447.a262447Set :=
        ⟨hpp, q, r, hqp, hrp, by omega, e⟩
      have hpu : p ≤ u := hu hpSet
      omega
    have sub : J ⊆ Finset.range m := by
      intro t ht
      exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 (Nat.sub_le _ _))
    have cancel : (∑ t ∈ Finset.range m \ J, F t) + (∑ t ∈ J, F t) = 0 :=
      (Finset.sum_sdiff sub).trans vanish
    have mb : m ≤ b := by
      have hcount := Nat.monotone_primeCounting
        (Nat.pow_le_pow_left (show 7 * X ≤ 14 * Y by omega) 2)
      unfold m b
      omega
    have subset : J ⊆ Finset.Ico 0 b := by
      intro t ht
      exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, lt_of_lt_of_le (Finset.mem_range.mp (sub ht)) mb⟩
    change W X < -(∑ t ∈ J ∩ Finset.Ico 0 b, F t).re
    rw [Finset.inter_eq_left.mpr subset]
    rw [eq_neg_iff_add_eq_zero.mpr cancel, Complex.neg_re] at hlo
    exact hlo
  have contra : (∑ X ∈ D, W X) < (-(∑ X ∈ D, T X 0 b)).re := by
    rw [Complex.neg_re, Complex.re_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_lt_sum_of_nonempty nonempty step
  have hle := Complex.re_le_norm (-(∑ X ∈ D, T X 0 b))
  rw [norm_neg] at hle
  exact (not_lt_of_ge (hle.trans hi)) contra

end OMA.R_oeis_a262447_R1
