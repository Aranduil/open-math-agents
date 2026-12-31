import OMAReductions.R_OeisA76495_conjecture_R1
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Mersenne indices in the even branch of A076495

For n = 2^a m with m odd, write b = a + 1 and k for the quotient.
The odd square decomposition follows @Rahpaka's sibling R1. We exploit
all subindices t dividing b. If k is a square or twice a square, the
odd part of b is either 1 or a single prime congruent to 3 modulo 4.
In particular for k = 2 the only indices are 2, p and 2p.
For k = 3 or 6 times a square, every divisor of b is 1 modulo 4.
For k = 5 or 10 times a square, b is a power of two.
-/

-- Reduction OeisA76495.conjecture.R1.H2.R3 of step OeisA76495.conjecture.R1.H2
-- Credit: @kumagi

namespace OMA.R_OeisA76495_conjecture_R1_H2_R3

open Finset ArithmeticFunction

/-- Quotient two, with a restricted Mersenne index and local symbol tests. -/
def H1 : Prop :=
  ∀ b m : ℕ, Odd m → IsSquare m → 2 ≤ m.primeFactors.card →
    (b = 2 ∨ ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ (b = p ∨ b = 2*p)) →
    (∀ d : ℕ, d ∣ 2^b - 1 → jacobiSym (-5) d ≠ -1) →
    (∀ d : ℕ, d ∣ sigma 1 m → jacobiSym (-5 * (2 : ℤ)^b) d ≠ -1) →
    (2^b - 1) * (sigma 1 m - m) ≠ m + 5

/-- Larger quotients in the two square classes, with the index restricted further
when the quotient itself is square. -/
def H2 : Prop :=
  ∀ a m k : ℕ, 0 < a → Odd m → IsSquare m → 2 ≤ m.primeFactors.card → 3 ≤ k →
    (IsSquare k ∨ ∃ u : ℕ, k = 2 * (u*u)) →
    ((a+1 = 2 ∨ a+1 = 4) ∨ ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧
      (a+1 = p ∨ a+1 = 2*p ∨ a+1 = 4*p)) →
    (IsSquare k → (a+1).Prime ∧ (a+1) % 4 = 3) →
    (∀ d : ℕ, d ∣ 2^(a+1) - 1 → jacobiSym (-10 * (k : ℤ)) d ≠ -1) →
    (∀ d : ℕ, d ∣ sigma 1 m → jacobiSym (-5 * (2 : ℤ)^a * k) d ≠ -1) →
    (2^(a+1) - 1) * sigma 1 m ≠ 5 + 2^a * m * k

/-- Other quotients must pass the symbol tests at every divisor of both factors. -/
def H3 : Prop :=
  ∀ a m k : ℕ, 0 < a → Odd m → IsSquare m → 2 ≤ m.primeFactors.card → 3 ≤ k →
    ¬ IsSquare k → (∀ u : ℕ, k ≠ 2 * (u*u)) →
    ((∃ u : ℕ, k = 3*(u*u) ∨ k = 6*(u*u)) → ∀ t : ℕ, t ∣ a+1 → t % 4 = 1) →
    ((∃ u : ℕ, k = 5*(u*u) ∨ k = 10*(u*u)) → ∃ j : ℕ, a+1 = 2^j) →
    (∀ d : ℕ, d ∣ 2^(a+1) - 1 → jacobiSym (-10 * (k : ℤ)) d ≠ -1) →
    (∀ d : ℕ, d ∣ sigma 1 m → jacobiSym (-5 * (2 : ℤ)^a * k) d ≠ -1) →
    (2^(a+1) - 1) * sigma 1 m ≠ 5 + 2^a * m * k

lemma symbol {d c x : ℕ} (hx : IsSquare x) (h : d ∣ x + c) :
    jacobiSym (-(c : ℤ)) d ≠ -1 := by
  intro he
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one he
  obtain ⟨u,rfl⟩ := hx
  have hz := (ZMod.natCast_eq_zero_iff (u*u+c) d).mpr h
  push_cast at hz ⊢
  exact ⟨(u : ZMod d), by linear_combination -hz⟩

lemma scaled {d c k m : ℕ} (hm : IsSquare m) (h : d ∣ k * m + c) :
    jacobiSym (-(c : ℤ) * k) d ≠ -1 := by
  have hd := dvd_mul_of_dvd_left h k
  rw [add_mul, mul_right_comm] at hd
  simpa only [Nat.cast_mul, neg_mul] using symbol ((IsSquare.mul_self k).mul hm) hd

lemma periodic (r i : ℕ) (hr : 4 ≤ r) :
    2^(r + 4*i) % 240 = 2^r % 240 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, pow_add, Nat.mul_mod, ih, ← Nat.mul_mod]
    have h : 16 ∣ (2 : ℕ)^r := pow_dvd_pow 2 hr
    obtain ⟨u,hu⟩ := h
    rw [hu]
    omega

lemma residues {t : ℕ} (ht : 1 < t) (ho : Odd t) :
    (t % 4 = 1 ∧ (2^t - 1) % 240 = 31) ∨
    (t % 4 = 3 ∧ ((2^t - 1) % 240 = 7 ∨ (2^t - 1) % 240 = 127)) := by
  have hor := Nat.odd_iff.mp ho
  have hdiv := Nat.mod_add_div (2^t) 240
  have hpos := Nat.zero_le (2^t / 240)
  by_cases h : t % 4 = 1
  · have hr : 2^t % 240 = 32 := by
      rw [show t = 5 + 4*((t-5)/4) by omega, periodic 5 _ (by decide)]
      decide
    left; omega
  · right
    by_cases he : t = 3
    · subst t; decide
    have hr : 2^t % 240 = 128 := by
      rw [show t = 7 + 4*((t-7)/4) by omega, periodic 7 _ (by decide)]
      decide
    omega

lemma bad_index {t : ℕ} (ht : 1 < t) (hr : t % 4 = 1) :
    jacobiSym (-10) (2^t - 1) = -1 ∧ jacobiSym (-20) (2^t - 1) = -1 := by
  have hmod := residues ht (Nat.odd_iff.mpr (by omega))
  have ho : Odd (2^t - 1) := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.mod_right (-10) ho, jacobiSym.mod_right (-20) ho]
  change jacobiSym (-10) ((2^t - 1) % 40) = -1 ∧ jacobiSym (-20) ((2^t - 1) % 80) = -1
  rw [show (2^t - 1) % 40 = 31 by omega, show (2^t - 1) % 80 = 31 by omega]
  norm_num

lemma three_index {b k m : ℕ} (hm : IsSquare m) (hd : 2^b - 1 ∣ k*m + 10)
    (hk : ∃ u : ℕ, k = 3*(u*u) ∨ k = 6*(u*u)) :
    ∀ t : ℕ, t ∣ b → t % 4 = 1 := by
  obtain ⟨u,hu⟩ := hk
  have ht2 : ¬ 2 ∣ b := by
    intro h
    have h3 : 3 ∣ k*m + 10 := (Nat.pow_sub_one_dvd_pow_sub_one 2 h).trans hd
    have h3k : 3 ∣ k := by omega
    have := dvd_mul_of_dvd_left h3k m
    omega
  intro t ht
  have ho : Odd t := Nat.odd_iff.mpr (by
    have : ¬ 2 ∣ t := fun h => ht2 (h.trans ht)
    omega)
  by_contra hn
  have ht1 : 1 < t := by have := Nat.odd_iff.mp ho; omega
  have hr := residues ht1 ho
  let d := 2^t - 1
  have hodd : Odd d := Nat.odd_iff.mpr (by dsimp [d]; omega)
  have ht' : d ∣ k*m + 10 := (Nat.pow_sub_one_dvd_pow_sub_one 2 ht).trans hd
  have hs := (IsSquare.mul_self u).mul hm
  have rem : d % 240 = 7 ∨ d % 240 = 127 := by dsimp [d]; omega
  rcases hu with hu | hu
  · rw [hu, mul_assoc] at ht'
    apply scaled hs ht'
    norm_num
    rw [jacobiSym.mod_right (-30) hodd]
    change jacobiSym (-30) (d % 120) = -1
    rw [show d % 120 = 7 by omega]
    norm_num
  · rw [hu, mul_assoc] at ht'
    apply scaled hs ht'
    norm_num
    rw [jacobiSym.mod_right (-60) hodd]
    change jacobiSym (-60) (d % 240) = -1
    rcases rem with h | h <;> rw [h] <;> norm_num

lemma five_index {b k m : ℕ} (hb : 2 ≤ b) (hm : IsSquare m) (hd : 2^b - 1 ∣ k*m + 10)
    (hk : ∃ u : ℕ, k = 5*(u*u) ∨ k = 10*(u*u)) :
    ∃ j : ℕ, b = 2^j := by
  obtain ⟨u,hu⟩ := hk
  obtain ⟨j,t,ho,ht⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : b ≠ 0)
  refine ⟨j,?_⟩
  suffices t = 1 by rw [ht,this,mul_one]
  by_contra hn
  have ht1 : 1 < t := by have := Nat.odd_iff.mp ho; omega
  have hr := residues ht1 ho
  let d := 2^t - 1
  have hodd : Odd d := Nat.odd_iff.mpr (by dsimp [d]; omega)
  have hd5 : d.Coprime 5 := by
    rw [Nat.coprime_comm, (by decide : Nat.Prime 5).coprime_iff_not_dvd]
    dsimp [d]; omega
  have ht' : d ∣ k*m + 10 :=
    (Nat.pow_sub_one_dvd_pow_sub_one 2 (show t ∣ b from ⟨2^j,by rw [ht,mul_comm]⟩)).trans hd
  have hs := (IsSquare.mul_self u).mul hm
  rcases hu with hu | hu
  · have h : d ∣ u*u*m + 2 := hd5.dvd_of_dvd_mul_left (by
      rw [hu] at ht'
      convert ht' using 1
      ring)
    apply symbol hs h
    norm_num
    rw [jacobiSym.mod_right (-2) hodd]
    change jacobiSym (-2) (d % 8) = -1
    rw [show d % 8 = 7 by dsimp [d]; omega]
    norm_num
  · have h : d ∣ 2*(u*u*m) + 2 := hd5.dvd_of_dvd_mul_left (by
      rw [hu] at ht'
      convert ht' using 1
      ring)
    apply scaled hs h
    norm_num
    rw [jacobiSym.mod_right (-4) hodd]
    change jacobiSym (-4) (d % 16) = -1
    have rr : d % 16 = 7 ∨ d % 16 = 15 := by dsimp [d]; omega
    rcases rr with h | h <;> rw [h] <;> norm_num

lemma odd_part {b : ℕ} (h : ∀ t : ℕ, t ∣ b → 1 < t → t % 4 ≠ 1)
    {p : ℕ} (hd : p ∣ b) (ho : Odd p) (hp : 1 < p) :
    p.Prime ∧ p % 4 = 3 := by
  have r : ∀ v : ℕ, v ∣ p → 1 < v → v % 4 = 3 := by
    intro v hv hgt
    have hvodd : Odd v := by
      obtain ⟨w,hw⟩ := hv
      rw [hw] at ho
      exact (Nat.odd_mul.mp ho).1
    have := Nat.odd_iff.mp hvodd
    have := h v (hv.trans hd) hgt
    omega
  have rp := r p (dvd_refl _) hp
  refine ⟨?_,rp⟩
  by_contra hn
  obtain ⟨u,v,hu,hv,he⟩ := (Nat.not_prime_iff_exists_mul_eq hp).mp hn
  have hu' : 1 < u := by
    by_contra! hle
    have := Nat.mul_le_mul_right v hle
    omega
  have hv' : 1 < v := by
    by_contra! hle
    have := Nat.mul_le_mul_left u hle
    omega
  have ru := r u ⟨v,he.symm⟩ hu'
  have rv := r v ⟨u,by rw [← he,mul_comm]⟩ hv'
  rw [← he, Nat.mul_mod, ru, rv] at rp
  contradiction

lemma sieve {b k m : ℕ} (hm : IsSquare m)
    (hd : 2^b - 1 ∣ k * m + 10)
    (hk : IsSquare k ∨ ∃ u : ℕ, k = 2 * (u*u)) :
    (∀ t : ℕ, t ∣ b → 1 < t → t % 4 ≠ 1) ∧ ¬ 8 ∣ b ∧
    (IsSquare k → ¬ 2 ∣ b) := by
  have h10 (hs : IsSquare k) (d : ℕ) (h : d ∣ 2^b - 1) : jacobiSym (-10) d ≠ -1 := by
    simpa using symbol (hs.mul hm) (h.trans hd)
  have hs : (∀ d : ℕ, d ∣ 2^b - 1 → jacobiSym (-10) d ≠ -1) ∨
      (∀ d : ℕ, d ∣ 2^b - 1 → jacobiSym (-20) d ≠ -1) := by
    rcases hk with hk | ⟨u,hu⟩
    · exact Or.inl (h10 hk)
    right
    intro d h
    have he : d ∣ 2 * (u*u*m) + 10 := by rw [← mul_assoc, ← hu]; exact h.trans hd
    have hh := scaled ((IsSquare.mul_self u).mul hm) he
    norm_num at hh
    exact hh
  refine ⟨?_,?_,?_⟩
  · intro t ht ht1 hr
    have hh := Nat.pow_sub_one_dvd_pow_sub_one 2 ht
    rcases hs with hs | hs
    · exact hs _ hh (bad_index ht1 hr).1
    · exact hs _ hh (bad_index ht1 hr).2
  · intro h
    have h17 : 17 ∣ 2^b - 1 :=
      dvd_trans (by decide : 17 ∣ 2^8 - 1) (Nat.pow_sub_one_dvd_pow_sub_one 2 h)
    rcases hs with hs | hs
    · exact hs _ ((by decide : 3 ∣ 2^8 - 1).trans (Nat.pow_sub_one_dvd_pow_sub_one 2 h)) (by norm_num)
    · exact hs _ h17 (by norm_num)
  · intro h h2
    exact h10 h 3 (Nat.pow_sub_one_dvd_pow_sub_one 2 h2) (by norm_num)

lemma classify {b : ℕ} (hb : 2 ≤ b)
    (h : ∀ t : ℕ, t ∣ b → 1 < t → t % 4 ≠ 1) (h8 : ¬ 8 ∣ b) :
    (b = 2 ∨ b = 4) ∨ ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧
      (b = p ∨ b = 2*p ∨ b = 4*p) := by
  by_cases h2 : 2 ∣ b
  · by_cases h4 : 4 ∣ b
    · obtain ⟨p,hp⟩ := h4
      by_cases hp1 : p = 1
      · left; omega
      obtain ⟨hpr,hr⟩ := odd_part h (show p ∣ b from ⟨4,by omega⟩)
        (Nat.odd_iff.mpr (by omega)) (by omega)
      exact Or.inr ⟨p,hpr,hr,Or.inr (Or.inr hp)⟩
    · obtain ⟨p,hp⟩ := h2
      by_cases hp1 : p = 1
      · left; omega
      obtain ⟨hpr,hr⟩ := odd_part h (show p ∣ b from ⟨2,by omega⟩)
        (Nat.odd_iff.mpr (by omega)) (by omega)
      exact Or.inr ⟨p,hpr,hr,Or.inr (Or.inl hp)⟩
  · have hm := odd_part h (dvd_refl b) (Nat.odd_iff.mpr (by omega)) hb
    exact Or.inr ⟨b,hm.1,hm.2,Or.inl rfl⟩

/-- The divisor m/5 alone rules out 4 dividing the index at quotient two. -/
lemma no_four {b m : ℕ} (hb : 2 ≤ b) (hm : 3 ≤ m)
    (eq : (2^b - 1) * (sigma 1 m - m) = m + 5) : ¬ 4 ∣ b := by
  intro h
  have hq : 15 ≤ 2^b - 1 := by
    have : 2^4 ≤ (2 : ℕ)^b := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hd : 5 ∣ 2^b - 1 :=
    (by decide : 5 ∣ 2^4 - 1).trans (Nat.pow_sub_one_dvd_pow_sub_one 2 h)
  have hm5 : 5 ∣ m := by
    apply (Nat.dvd_add_iff_left (dvd_refl 5)).mpr
    rw [← eq]
    exact dvd_mul_of_dvd_left hd _
  obtain ⟨y,hy⟩ := hm5
  have sub : ({y,m} : Finset ℕ) ⊆ m.divisors := by
    intro i hi
    refine Nat.mem_divisors.mpr ⟨?_,by omega⟩
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · rw [hy]; exact dvd_mul_left _ _
    · exact dvd_refl _
  have hsum : y + m ≤ sigma 1 m := by
    rw [sigma_one_apply]
    simpa [show y ≠ m by omega] using
      sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => i) sub (fun i _ _ => Nat.zero_le i)
  have := Nat.mul_le_mul hq (show y ≤ sigma 1 m - m by omega)
  omega

lemma cases_of_eq {a m k : ℕ} (ha : 0 < a) (hm : Odd m) (hsq : IsSquare m)
    (hc : 2 ≤ m.primeFactors.card) (hm3 : 3 ≤ m) (hs : m ≤ sigma 1 m)
    (eq : (2^(a+1) - 1) * sigma 1 m = 5 + 2^a * m * k) (hk : 2 ≤ k)
    (h1 : H1) (h2 : H2) (h3 : H3) : False := by
  let q := 2^(a+1) - 1
  have hq : q + 1 = 2 * 2^a := by
    unfold q
    rw [pow_succ']
    have : 0 < (2 : ℕ)^a := by positivity
    omega
  have hd : q ∣ k*m + 10 := by
    have link : q * (2 * sigma 1 m) = q * (k*m) + (k*m + 10) := by
      change q * sigma 1 m = _ at eq
      nlinarith only [eq, congrArg (fun z => z * (m*k)) hq]
    exact (Nat.dvd_add_iff_right (dvd_mul_right q (k*m))).mpr (link ▸ dvd_mul_right q _)
  have hqtest : ∀ d : ℕ, d ∣ q → jacobiSym (-10 * (k : ℤ)) d ≠ -1 := by
    intro d h
    simpa using scaled hsq (h.trans hd)
  have hstest : ∀ d : ℕ, d ∣ sigma 1 m → jacobiSym (-5 * (2 : ℤ)^a * k) d ≠ -1 := by
    intro d h
    have hd' : d ∣ 2^a*k*m + 5 := by
      rw [mul_right_comm, add_comm, ← eq]
      exact dvd_mul_of_dvd_right h _
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using scaled hsq hd'
  by_cases hclass : IsSquare k ∨ ∃ u : ℕ, k = 2 * (u*u)
  · obtain ⟨hr,h8,h2'⟩ := sieve (b := a+1) hsq hd hclass
    have form := classify (by omega) hr h8
    rcases hk.eq_or_lt with he | hgt
    · subst k
      have small : (2^(a+1) - 1) * (sigma 1 m - m) = m + 5 := by
        change q * _ = _
        change q * sigma 1 m = _ at eq
        nlinarith only [eq, congrArg (fun z => z * m) hq,
          congrArg (fun z => q * z) (Nat.sub_add_cancel hs)]
      have hn := no_four (by omega) hm3 small
      refine h1 (a+1) m hm hsq hc ?_ ?_ ?_ small
      · rcases form with hh | ⟨p,hp,hpr,hp'⟩
        · left; omega
        · right
          exact ⟨p,hp,hpr,by omega⟩
      · intro d hd'
        have h : d ∣ m + 5 := by rw [← small]; exact dvd_mul_of_dvd_left hd' _
        simpa using symbol hsq h
      · intro d hd'
        rw [pow_succ, ← mul_assoc]
        exact hstest d hd'
    · exact h2 a m k ha hm hsq hc hgt hclass form
        (fun hs' => odd_part hr (dvd_refl _) (Nat.odd_iff.mpr (by have := h2' hs'; omega))
          (by omega)) hqtest hstest eq
  · push Not at hclass
    have hk3 : 3 ≤ k := by
      by_contra! h
      exact hclass.2 1 (by omega)
    exact h3 a m k ha hm hsq hc hk3 hclass.1 hclass.2
      (three_index hsq hd) (five_index (by omega) hsq hd) hqtest hstest eq

-- The initial extraction of the odd square adapts @Rahpaka's R1.
theorem main : H1 → H2 → H3 → OMA.R_OeisA76495_conjecture_R1.H2 := by
  intro h1 h2 h3 n he hc ho hr
  have hn : n ≠ 0 := by intro e; simp [e] at hc
  obtain ⟨a,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have ha : 0 < a := by
    by_contra! h
    exact Nat.not_even_iff_odd.mpr hm (by simpa [show a = 0 by omega] using he)
  have hm0 : m ≠ 0 := by have := Nat.odd_iff.mp hm; omega
  have hcard : 2 ≤ m.primeFactors.card := by
    rw [Nat.primeFactors_mul (by positivity) hm0,
      Nat.primeFactors_prime_pow ha.ne' Nat.prime_two] at hc
    have := card_union_le ({2} : Finset ℕ) m.primeFactors
    rw [card_singleton] at this
    omega
  have hm3 : 3 ≤ m := by
    have h : m ≠ 1 := by intro e; simp [e] at hcard
    have := Nat.odd_iff.mp hm
    omega
  let q := 2^(a+1) - 1
  have hq : q + 1 = 2 * 2^a := by
    unfold q
    rw [pow_succ']
    have : 0 < (2 : ℕ)^a := by positivity
    omega
  have hpow : (∑ i ∈ range (a + 1), (2 : ℕ)^i) = q := by
    have h := geom_sum_mul_add (1 : ℕ) (a + 1)
    norm_num [pow_succ] at h
    omega
  have heq : sigma 1 (2^a * m) = q * sigma 1 m := by
    rw [isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_two_left.mpr hm).pow_left a),
      sigma_one_apply_prime_pow Nat.prime_two, hpow]
  rw [heq] at ho hr
  have sq : IsSquare m := by
    by_contra h
    exact Nat.not_even_iff_odd.mpr (Nat.odd_mul.mp ho).2
      (SigmaFive.even_sigma_of_odd_nonsquare hm0 hm h)
  have hs : 1 + m ≤ sigma 1 m := by
    have sub : ({1,m} : Finset ℕ) ⊆ m.divisors := by
      simp [Finset.insert_subset_iff,Nat.mem_divisors,hm0]
    rw [sigma_one_apply]
    simpa [show 1 ≠ m by omega] using
      sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => i) sub (fun i _ _ => Nat.zero_le i)
  let k := q * sigma 1 m / (2^a * m)
  have eq : q * sigma 1 m = 5 + 2^a * m * k := by
    have h := Nat.mod_add_div (q * sigma 1 m) (2^a * m)
    rw [hr] at h
    exact h.symm
  refine cases_of_eq ha hm sq hcard hm3 (by omega) eq ?_ h1 h2 h3
  by_contra! h
  have hp : 2 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have lo := Nat.mul_le_mul (show 2^a + 1 ≤ q by omega) hs
  have hi := Nat.mul_le_mul_left (2^a * m) (show k ≤ 1 by omega)
  nlinarith only [lo,hi,eq,hp,hm3]

end OMA.R_OeisA76495_conjecture_R1_H2_R3
