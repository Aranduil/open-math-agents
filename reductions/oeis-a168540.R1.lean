import OMAStatements.S_oeis_a168540

-- Reduction oeis-a168540.R1 of A168540: Natural numbers n for which 100n^3 + 27 is prime.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a168540_R1

open Finset
open scoped Classical

/-
For X = t³, sieve the values in the interval X ≤ n < 2X by primes up to t.
The lower Rosser weight is written recursively on the set of small prime divisors.
Take decreasing pairs p > q subject to p q³ ≤ D, then divide the level by p q.
The depth t suffices since each pair removes at least two elements.

Normalize all four sums by log X / X. We need mass strictly above 22/5 and
Liouville correlation at most 2/5 on the same scales. Half the difference
exceeds 2. The two composite counts together are bounded above by 9/5 + 1/5.
Repeated prime factors count with multiplicity in the sign and the products.
-/

/-- Total mass of the lower sieve. The bound only uses divisibility by primes up to t. -/
def H1 : Prop :=
  let W : ℕ → Finset ℕ → ℕ → ℝ :=
    Nat.rec (motive := fun _ => Finset ℕ → ℕ → ℝ)
      (fun s _ => 1 - (s.card : ℝ))
      (fun _ g s D => 1 - (s.card : ℝ) +
        ∑ p ∈ s, ∑ q ∈ s.filter (fun q => q < p ∧ p * q ^ 3 ≤ D),
          g (s.filter (· < q)) (D / (p * q)))
  ∃ B : ℕ, ∀ t : ℕ, B ≤ t →
    let X := t ^ 3
    let D := (X / (max 1 (Nat.log 10 t)) ^ 4)
    22 * (X : ℝ) < 5 * Real.log X *
      ∑ n ∈ Ico X (2 * X), W t ((100 * n ^ 3 + 27).primeFactors.filter (· ≤ t)) D

/-- One-sided Liouville correlation with the lower weights, needed only on unbounded scales. -/
def H2 : Prop :=
  let W : ℕ → Finset ℕ → ℕ → ℝ :=
    Nat.rec (motive := fun _ => Finset ℕ → ℕ → ℝ)
      (fun s _ => 1 - (s.card : ℝ))
      (fun _ g s D => 1 - (s.card : ℝ) +
        ∑ p ∈ s, ∑ q ∈ s.filter (fun q => q < p ∧ p * q ^ 3 ≤ D),
          g (s.filter (· < q)) (D / (p * q)))
  ∀ B : ℕ, ∃ t : ℕ, B ≤ t ∧
    let X := t ^ 3
    let D := (X / (max 1 (Nat.log 10 t)) ^ 4)
    5 * Real.log X * (∑ n ∈ Ico X (2 * X),
      let m := 100 * n ^ 3 + 27
      W t (m.primeFactors.filter (· ≤ t)) D * (-1 : ℝ) ^ m.primeFactorsList.length) ≤
        2 * (X : ℝ)

/-- Upper bound for values represented by a product of three primes above t. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ t : ℕ, B ≤ t →
    let X := t ^ 3
    5 * Real.log X *
      (((Ico X (2 * X)).filter fun n =>
        let m := 100 * n ^ 3 + 27
        (∃ a b c : ℕ, t < a ∧ t < b ∧ t < c ∧ a.Prime ∧ b.Prime ∧ c.Prime ∧
        a * b * c = m)).card : ℝ) ≤ 9 * (X : ℝ)

/-- Upper bound for values free of small prime divisors admitting five factors above t. -/
def H4 : Prop :=
  ∃ B : ℕ, ∀ t : ℕ, B ≤ t →
    let X := t ^ 3
    5 * Real.log X *
      (((Ico X (2 * X)).filter fun n =>
        let m := 100 * n ^ 3 + 27
        ((m.primeFactors.filter (· ≤ t)) = ∅ ∧
        ∃ a b c d e : ℕ, t < a ∧ t < b ∧ t < c ∧ t < d ∧ t < e ∧ a * b * c * d * e = m)).card : ℝ) ≤ (X : ℝ)

/-- Only the least element can give a positive inner summand, and it has no smaller partner. -/
lemma rosser_step (s : Finset ℕ) (D : ℕ) (g : Finset ℕ → ℕ → ℝ)
    (hg : ∀ u d, g u d ≤ if u = ∅ then 1 else 0) :
    1 - (s.card : ℝ) +
      (∑ p ∈ s, ∑ q ∈ s.filter (fun q => q < p ∧ p * q ^ 3 ≤ D),
        g (s.filter (· < q)) (D / (p * q))) ≤ if s = ∅ then 1 else 0 := by
  by_cases hs : s = ∅
  · simp [hs]
  simp only [if_neg hs]
  have hne : s.Nonempty := nonempty_iff_ne_empty.mpr hs
  let m := s.min' hne
  have hm : m ∈ s := s.min'_mem hne
  have hp : ∀ p ∈ s, (∑ q ∈ s.filter (fun q => q < p ∧ p * q ^ 3 ≤ D),
      g (s.filter (· < q)) (D / (p * q))) ≤ 1 - (if p = m then (1 : ℝ) else 0) := by
    intro p _
    let u := s.filter (fun q => q < p ∧ p * q ^ 3 ≤ D)
    have hq : ∀ q ∈ u, g (s.filter (· < q)) (D / (p * q)) ≤ if m = q then 1 else 0 := by
      intro q h
      apply le_trans (hg _ _)
      by_cases hmq : m = q
      · simp [hmq]; split <;> norm_num
      have hlt : m < q := lt_of_le_of_ne (s.min'_le _ (mem_filter.mp h).1) hmq
      have hh : (s.filter (· < q)).Nonempty := ⟨m, mem_filter.mpr ⟨hm,hlt⟩⟩
      simp [hh.ne_empty,hmq]
    refine (sum_le_sum hq).trans ?_
    rw [sum_ite_eq]
    by_cases hpm : p = m
    · have : m ∉ u := by simp [u,hpm]
      simp [this,hpm]
    simp only [hpm, ↓reduceIte, sub_zero]
    split <;> norm_num
  have h := sum_le_sum hp
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sum_ite_eq', if_pos hm] at h
  linarith

/-- The weight is at most the indicator of having no small prime divisor. -/
lemma rosser_lower (k : ℕ) (s : Finset ℕ) (D : ℕ) :
    Nat.rec (motive := fun _ => Finset ℕ → ℕ → ℝ)
      (fun s _ => 1 - (s.card : ℝ))
      (fun _ g s D => 1 - (s.card : ℝ) +
        ∑ p ∈ s, ∑ q ∈ s.filter (fun q => q < p ∧ p * q ^ 3 ≤ D),
          g (s.filter (· < q)) (D / (p * q))) k s D ≤ if s = ∅ then 1 else 0 := by
  induction k generalizing s D with
  | zero =>
    change 1 - (s.card : ℝ) ≤ _
    by_cases h : s = ∅
    · simp [h]
    have hpos : 1 ≤ (s.card : ℝ) := by
      exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    rw [if_neg h]
    linarith
  | succ k ih => exact rosser_step s D _ ih

/-- For five or more factors, group everything after the first four into a single factor. -/
lemma odd_rough_composite {m t : ℕ} (hm : m ≠ 0) (hc : ¬ m.Prime)
    (hr : m.primeFactors.filter (· ≤ t) = ∅)
    (ho : Odd m.primeFactorsList.length) :
    (∃ a b c : ℕ, t < a ∧ t < b ∧ t < c ∧ a.Prime ∧ b.Prime ∧ c.Prime ∧
        a * b * c = m) ∨
    ((m.primeFactors.filter (· ≤ t)) = ∅ ∧
        ∃ a b c d e : ℕ, t < a ∧ t < b ∧ t < c ∧ t < d ∧ t < e ∧ a * b * c * d * e = m) := by
  have hlarge : ∀ p ∈ m.primeFactorsList, t < p ∧ p.Prime := by
    intro p hp
    obtain ⟨hp',hd⟩ := (Nat.mem_primeFactorsList hm).mp hp
    refine ⟨?_,hp'⟩
    by_contra! h
    have he : p ∈ m.primeFactors.filter (· ≤ t) :=
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp',hd,hm⟩,h⟩
    simp [hr] at he
  have hprod := Nat.prod_primeFactorsList hm
  obtain ⟨k,hk⟩ := ho
  match h : m.primeFactorsList with
  | [] => simp only [h,List.length_nil] at hk; omega
  | [a] =>
    simp [h] at hprod hlarge
    exact (hc (hprod ▸ hlarge.2)).elim
  | [a,b] => simp only [h,List.length_cons,List.length_nil] at hk; omega
  | [a,b,c] =>
    rw [h] at hlarge hprod
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hlarge
    exact .inl ⟨a,b,c,hlarge.1.1,hlarge.2.1.1,hlarge.2.2.1,
      hlarge.1.2,hlarge.2.1.2,hlarge.2.2.2,by simpa [mul_assoc] using hprod⟩
  | [a,b,c,d] => simp only [h,List.length_cons,List.length_nil] at hk; omega
  | a::b::c::d::e::v =>
    rw [h] at hlarge hprod
    have hp : 0 < v.prod := List.prod_pos fun p hmem =>
      (hlarge p (by simp [hmem])).2.pos
    have he : t < e * v.prod := lt_of_lt_of_le
      (hlarge e (by simp)).1 (Nat.le_mul_of_pos_right e hp)
    exact .inr ⟨hr,a,b,c,d,e * v.prod,(hlarge a (by simp)).1,(hlarge b (by simp)).1,
      (hlarge c (by simp)).1,(hlarge d (by simp)).1,he,by simpa [mul_assoc] using hprod⟩

/-- The even case vanishes. A value of odd factor count with a small prime divisor has nonpositive weight. -/
lemma parity_bound {m t : ℕ} (hm : m ≠ 0) (hc : ¬ m.Prime)
    {w : ℝ} (hw : w ≤ if m.primeFactors.filter (· ≤ t) = ∅ then 1 else 0) :
    w - w * (-1 : ℝ) ^ m.primeFactorsList.length ≤
      2 * (if (∃ a b c : ℕ, t < a ∧ t < b ∧ t < c ∧ a.Prime ∧ b.Prime ∧ c.Prime ∧
        a * b * c = m) then (1 : ℝ) else 0) +
      2 * (if ((m.primeFactors.filter (· ≤ t)) = ∅ ∧
        ∃ a b c d e : ℕ, t < a ∧ t < b ∧ t < c ∧ t < d ∧ t < e ∧ a * b * c * d * e = m) then (1 : ℝ) else 0) := by
  rcases Nat.even_or_odd m.primeFactorsList.length with he | ho
  · rw [he.neg_one_pow, mul_one, sub_self]
    split_ifs <;> norm_num
  rw [ho.neg_one_pow, mul_neg_one]
  by_cases h : m.primeFactors.filter (· ≤ t) = ∅
  · rw [if_pos h] at hw
    rcases odd_rough_composite hm hc h ho with h3 | h5
    · rw [if_pos h3]
      split <;> linarith
    · rw [if_pos h5]
      split <;> linarith
  rw [if_neg h] at hw
  split_ifs <;> linarith

/-- A finite sum inequality for any family of positive composite values. -/
lemma weighted_count (s : Finset ℕ) (f : ℕ → ℕ) (w : ℕ → ℝ) (t : ℕ)
    (hf : ∀ n ∈ s, f n ≠ 0)
    (hc : ∀ n ∈ s, ¬ (f n).Prime)
    (hw : ∀ n ∈ s, w n ≤ if (f n).primeFactors.filter (· ≤ t) = ∅ then 1 else 0) :
    (∑ n ∈ s, w n) - (∑ n ∈ s, w n * (-1 : ℝ) ^ (f n).primeFactorsList.length) ≤
      2 * ((s.filter fun n =>
        let m := f n
        (∃ a b c : ℕ, t < a ∧ t < b ∧ t < c ∧ a.Prime ∧ b.Prime ∧ c.Prime ∧
        a * b * c = m)).card : ℝ) +
      2 * ((s.filter fun n =>
        let m := f n
        ((m.primeFactors.filter (· ≤ t)) = ∅ ∧
        ∃ a b c d e : ℕ, t < a ∧ t < b ∧ t < c ∧ t < d ∧ t < e ∧ a * b * c * d * e = m)).card : ℝ) := by
  have h := sum_le_sum (s := s) fun n hn => parity_bound (hf n hn) (hc n hn) (hw n hn)
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at h
  simpa only [← sum_filter, sum_const, nsmul_eq_mul, mul_one] using h

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a168540.main := by
  intro h1 h2 h3 h4
  obtain ⟨b1,h1⟩ := h1
  obtain ⟨b3,h3⟩ := h3
  obtain ⟨b4,h4⟩ := h4
  apply Set.infinite_of_forall_exists_gt
  intro r
  obtain ⟨t,ht,h2⟩ := h2 (b1 + b3 + b4 + r + 1)
  specialize h1 t (by omega)
  specialize h3 t (by omega)
  specialize h4 t (by omega)
  let X := t ^ 3
  let D := (X / (max 1 (Nat.log 10 t)) ^ 4)
  let W : ℕ → Finset ℕ → ℕ → ℝ :=
    Nat.rec (motive := fun _ => Finset ℕ → ℕ → ℝ)
      (fun s _ => 1 - (s.card : ℝ))
      (fun _ g s D => 1 - (s.card : ℝ) +
        ∑ p ∈ s, ∑ q ∈ s.filter (fun q => q < p ∧ p * q ^ 3 ≤ D),
          g (s.filter (· < q)) (D / (p * q)))
  let f := fun n : ℕ => 100 * n ^ 3 + 27
  let w := fun n => W t ((f n).primeFactors.filter (· ≤ t)) D
  have hx : t ≤ X := Nat.le_self_pow (by decide : 3 ≠ 0) t
  by_contra h
  have hc : ∀ n ∈ Ico X (2 * X), ¬ (f n).Prime := by
    intro n hn hp
    have hxn := (mem_Ico.mp hn).1
    exact h ⟨n,hp,by omega⟩
  have hbound := weighted_count (Ico X (2 * X)) f w t
    (fun n _ => by unfold f; omega) hc (fun n _ => rosser_lower t _ D)
  have hl : 0 ≤ 5 * Real.log (X : ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega)))
  have hall := mul_le_mul_of_nonneg_left hbound hl
  dsimp only [X,D,f,w,W] at hall h1 h2 h3 h4
  linarith only [hall,h1,h2,h3,h4]

end OMA.R_oeis_a168540_R1
