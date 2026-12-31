import OMAStatements.S_oeis_a008590

-- check trigger

-- Problem: A008590: Multiples of 8.
-- Upstream: formal-conjectures statements/oeis-a008590.lean:0 (declaration OMA.S_oeis_a008590.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: gcd(m-k, m) = gcd(k, m), so the terms k and m-k of each sum are equal and cancel mod 2;
-- only the terms k = m and k = m/2 remain. With minFac and the largest proper divisor of m and m/2
-- the parity follows in four cases (m odd, m = 2, m = 2j with j odd, m = 4i).

open OMA.S_oeis_a008590 Nat Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a008590.main := by
  have key : ∀ (f : ℕ → ℕ) (m : ℕ),
      (Even (∑ k ∈ (Icc 1 m).filter (fun k => Nat.gcd k m ≠ 1), f (Nat.gcd k m)) ↔
        Even (∑ k ∈ ((Icc 1 m).filter (fun k => Nat.gcd k m ≠ 1)).filter
          (fun k => k = m ∨ 2 * k = m), f (Nat.gcd k m))) := by
    intro f m
    rw [← ZMod.natCast_eq_zero_iff_even, ← ZMod.natCast_eq_zero_iff_even,
      ← sum_filter_add_sum_filter_not ((Icc 1 m).filter (fun k => Nat.gcd k m ≠ 1))
        (fun k => k = m ∨ 2 * k = m), cast_add]
    have hz : ((∑ k ∈ ((Icc 1 m).filter (fun k => Nat.gcd k m ≠ 1)).filter
        (fun k => ¬(k = m ∨ 2 * k = m)), f (Nat.gcd k m) : ℕ) : ZMod 2) = 0 := by
      rw [cast_sum]
      refine sum_involution (fun a _ => m - a) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [mem_filter, mem_Icc] at ha
        show (f (Nat.gcd a m) : ZMod 2) + (f (Nat.gcd (m - a) m) : ZMod 2) = 0
        rw [gcd_self_sub_left (by omega : a ≤ m), ← cast_add,
          ZMod.natCast_eq_zero_iff_even]
        exact ⟨f (Nat.gcd a m), rfl⟩
      · intro a ha _
        simp only [mem_filter, mem_Icc] at ha
        show m - a ≠ a
        omega
      · intro a ha
        simp only [mem_filter, mem_Icc] at ha
        show m - a ∈ _
        simp only [mem_filter, mem_Icc]
        rw [gcd_self_sub_left (by omega : a ≤ m)]
        omega
      · intro a ha
        simp only [mem_filter, mem_Icc] at ha
        show m - (m - a) = a
        omega
    rw [hz, add_zero]
  have hT1 : ∀ m : ℕ, m % 2 = 1 → 2 ≤ m →
      ((Icc 1 m).filter (fun k => Nat.gcd k m ≠ 1)).filter
        (fun k => k = m ∨ 2 * k = m) = {m} := by
    intro m hm hm2
    ext k
    simp only [mem_filter, mem_Icc, mem_singleton]
    constructor
    · intro h
      omega
    · intro h
      rw [h, gcd_self]
      omega
  have hT2 : ∀ j : ℕ, 2 ≤ j →
      ((Icc 1 (2 * j)).filter (fun k => Nat.gcd k (2 * j) ≠ 1)).filter
        (fun k => k = 2 * j ∨ 2 * k = 2 * j) = {j, 2 * j} := by
    intro j hj
    ext k
    simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]
    constructor
    · intro h
      omega
    · intro h
      rcases h with h | h
      · rw [h, gcd_mul_left_right]
        omega
      · rw [h, gcd_self]
        omega
  have hodd : ∀ (f : ℕ → ℕ) (m : ℕ), m % 2 = 1 → 2 ≤ m →
      (Even (∑ k ∈ (Icc 1 m).filter (fun k => Nat.gcd k m ≠ 1), f (Nat.gcd k m)) ↔
        Even (f m)) := by
    intro f m hm hm2
    rw [key f m, hT1 m hm hm2, sum_singleton, gcd_self]
  have heven : ∀ (f : ℕ → ℕ) (j : ℕ), 2 ≤ j →
      (Even (∑ k ∈ (Icc 1 (2 * j)).filter (fun k => Nat.gcd k (2 * j) ≠ 1),
          f (Nat.gcd k (2 * j))) ↔ Even (f j + f (2 * j))) := by
    intro f j hj
    rw [key f (2 * j), hT2 j hj, sum_pair (by omega : j ≠ 2 * j),
      gcd_mul_left_right, gcd_self]
  have hf1 : ∀ i : ℕ, 1 ≤ i → (properDivisors (2 * i)).sup id = i := by
    intro i hi
    apply le_antisymm
    · apply Finset.sup_le
      intro d hd
      rw [mem_properDivisors] at hd
      obtain ⟨⟨e, he⟩, hlt⟩ := hd
      have he2 : 2 ≤ e := by
        by_contra! h
        interval_cases e <;> simp_all
      have hde : d * 2 ≤ d * e := Nat.mul_le_mul_left d he2
      show d ≤ i
      omega
    · apply Finset.le_sup (f := id)
      rw [mem_properDivisors]
      exact ⟨⟨2, by omega⟩, by omega⟩
  have hmin2 : ∀ n : ℕ, 2 ∣ n → minFac n = 2 := fun n h => (minFac_eq_two_iff n).mpr h
  have hminodd : ∀ n : ℕ, n % 2 = 1 → ¬ Even (minFac n) := fun n hn he =>
    by have h3 := dvd_trans (even_iff_two_dvd.mp he) (minFac_dvd n); omega
  intro m hm
  rcases even_or_odd' m with ⟨j, hj | hj⟩
  · by_cases hj1 : j = 1
    · have hm2 : m = 2 := by omega
      subst hm2
      decide
    · have hj2 : 2 ≤ j := by omega
      subst hj
      have h1 : Even (S1 (2 * j)) ↔
          Even ((properDivisors j).sup id + (properDivisors (2 * j)).sup id) :=
        heven (fun g => (properDivisors g).sup id) j hj2
      have h2 : Even (S2 (2 * j)) ↔ Even (minFac j + minFac (2 * j)) :=
        heven (fun g => minFac g) j hj2
      rw [h1, h2, hmin2 (2 * j) (dvd_mul_right 2 j), hf1 j (by omega)]
      rcases even_or_odd' j with ⟨i, hi | hi⟩
      · subst hi
        rw [hmin2 (2 * i) (dvd_mul_right 2 i), hf1 i (by omega)]
        exact ⟨fun ⟨⟨r, hr⟩, _⟩ => by omega, fun ⟨c, hc⟩ => ⟨⟨3 * c, by omega⟩, ⟨2, rfl⟩⟩⟩
      · subst hi
        have hno := hminodd (2 * i + 1) (by omega)
        exact ⟨fun ⟨_, h⟩ => absurd ((even_add.mp h).mpr ⟨1, rfl⟩) hno, fun h => by omega⟩
  · have hmod : m % 2 = 1 := by omega
    have h2 : Even (S2 m) ↔ Even (minFac m) := hodd (fun g => minFac g) m hmod hm
    rw [h2]
    exact ⟨fun ⟨_, h⟩ => absurd h (hminodd m hmod), fun h => by omega⟩
