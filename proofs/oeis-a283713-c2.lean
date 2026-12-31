import OMAStatements.S_oeis_a283713_c2
import Mathlib

/-!
The automaton is symmetric under the swap and the reflections of the plane, and stage n vanishes
on the half plane x + y > n. In the frame moving with the right tip, the cells with
x - |y| >= n - 5 form a closed finite automaton (a cell at depth j below the tip only depends on
cells of depth at most j), which is tabulated in `T` (16 rows: stages 0..11, then period 4) and
checked by kernel evaluation. Behind the tip, the rows y = 0 and y = 1 are frozen (all ON except
the cell (1, 0)), which is a self-sustaining configuration. So a(n+1) = 10 a(n) + c(n mod 4) for
n >= 4, and both clauses follow.
-/

open PowerSeries in
open OMA.S_oeis_a283713_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a283713_c2.main := by
  have hstep : ∀ (n : ℕ) (x y : ℤ), state (n + 1) x y =
      Nat.testBit 758 ((state n x y).toNat + 2 * ((state n (x - 1) y).toNat +
        (state n (x + 1) y).toNat + (state n x (y - 1)).toNat + (state n x (y + 1)).toNat)) :=
    fun n x y => rfl
  have hstep' : ∀ (n : ℕ) (x y xm xp ym yp : ℤ), xm = x - 1 → xp = x + 1 → ym = y - 1 →
      yp = y + 1 → state (n + 1) x y =
      Nat.testBit 758 ((state n x y).toNat + 2 * ((state n xm y).toNat +
        (state n xp y).toNat + (state n x ym).toNat + (state n x yp).toNat)) := by
    intro n x y xm xp ym yp h1 h2 h3 h4
    subst h1 h2 h3 h4
    rfl
  have hswap : ∀ (n : ℕ) (x y : ℤ), state n x y = state n y x := by
    intro n
    induction n with
    | zero =>
      intro x y
      show decide (x = 0 ∧ y = 0) = decide (y = 0 ∧ x = 0)
      exact decide_eq_decide.mpr and_comm
    | succ n ih =>
      intro x y
      rw [hstep n x y, hstep n y x, ih x y, ih (x - 1) y, ih (x + 1) y, ih x (y - 1),
        ih x (y + 1)]
      congr 1
      omega
  have hneg : ∀ (n : ℕ) (x y : ℤ), state n (-x) y = state n x y := by
    intro n
    induction n with
    | zero =>
      intro x y
      show decide (-x = 0 ∧ y = 0) = decide (x = 0 ∧ y = 0)
      simp only [neg_eq_zero]
    | succ n ih =>
      intro x y
      rw [hstep n (-x) y, hstep n x y, show -x - 1 = -(x + 1) by ring,
        show -x + 1 = -(x - 1) by ring, ih x y, ih (x + 1) y, ih (x - 1) y, ih x (y - 1),
        ih x (y + 1)]
      congr 1
      omega
  have hnegy : ∀ (n : ℕ) (x y : ℤ), state n x (-y) = state n x y := by
    intro n x y
    rw [hswap n x (-y), hneg n y x, hswap n y x]
  have hsupp : ∀ (n : ℕ) (x y : ℤ), (n : ℤ) < x + y → state n x y = false := by
    intro n
    induction n with
    | zero =>
      intro x y h
      show decide (x = 0 ∧ y = 0) = false
      exact decide_eq_false (by omega)
    | succ n ih =>
      intro x y h
      rw [hstep n x y, ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega),
        ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
      decide
  obtain ⟨I, hI0, hIs, hIlt, hIid, hIbig⟩ : ∃ I : ℕ → ℕ, I 0 = 0 ∧
      (∀ n, I (n + 1) = if I n < 15 then I n + 1 else 12) ∧ (∀ n, I n < 16) ∧
      (∀ n, n < 12 → I n = n) ∧ (∀ n, 12 ≤ n → I n = 12 + n % 4) := by
    refine ⟨fun n => if n < 12 then n else 12 + n % 4, rfl, ?_, ?_, ?_, ?_⟩
    · intro n
      show (if n + 1 < 12 then n + 1 else 12 + (n + 1) % 4) =
        if (if n < 12 then n else 12 + n % 4) < 15 then
          (if n < 12 then n else 12 + n % 4) + 1 else 12
      split_ifs <;> omega
    · intro n
      show (if n < 12 then n else 12 + n % 4) < 16
      split_ifs <;> omega
    · intro n hn
      show (if n < 12 then n else 12 + n % 4) = n
      rw [if_pos hn]
    · intro n hn
      show (if n < 12 then n else 12 + n % 4) = 12 + n % 4
      rw [if_neg (by omega)]
  have hIge : ∀ n k, k ≤ n → k ≤ 12 → k ≤ I n := by
    intro n k h1 h2
    rcases Nat.lt_or_ge n 12 with h | h
    · rw [hIid n h]; exact h1
    · rw [hIbig n h]; omega
  have hImod : ∀ n, I n % 4 = n % 4 := by
    intro n
    rcases Nat.lt_or_ge n 12 with h | h
    · rw [hIid n h]
    · rw [hIbig n h]; omega
  obtain ⟨T, K0, K1, Ka, Kb, Kc, Kt, K5, Ks⟩ : ∃ T : ℕ → ℕ → ℕ → Bool,
      (∀ i < 16, ∀ u < 2, ∀ v < 8, T i u v = false) ∧
      (∀ u < 8, ∀ v < 8, T 0 u v = decide (u = 2 ∧ v = 0)) ∧
      (∀ i < 16, ∀ w < 6, T (if i < 15 then i + 1 else 12) (w + 2) 0 =
        Nat.testBit 758 ((T i (w + 1) 0).toNat + 2 * ((T i (w + 2) 0).toNat + (T i w 0).toNat +
          (T i (w + 1) 1).toNat + (T i (w + 1) (0 + 1)).toNat))) ∧
      (∀ i < 16, ∀ w < 6, ∀ v < 6, 0 < v → w + 2 + v ≤ 7 →
        T (if i < 15 then i + 1 else 12) (w + 2) v =
        Nat.testBit 758 ((T i (w + 1) v).toNat + 2 * ((T i (w + 2) v).toNat + (T i w v).toNat +
          (T i (w + 1) (v - 1)).toNat + (T i (w + 1) (v + 1)).toNat))) ∧
      (∀ i < 16, 6 ≤ i → T i 6 0 = true ∧ T i 6 1 = true ∧ (7 ≤ i → T i 7 0 = true)) ∧
      (∀ i < 16, 5 ≤ i →
        (i % 4 = 0 ∧ (T i 5 0).toNat * 10 ^ 3 + (T i 4 0).toNat * 10 ^ 2 +
          (T i 3 0).toNat * 10 ^ 1 + (T i 2 0).toNat * 10 ^ 0 = 1101) ∨
        (i % 4 = 1 ∧ (T i 5 0).toNat * 10 ^ 3 + (T i 4 0).toNat * 10 ^ 2 +
          (T i 3 0).toNat * 10 ^ 1 + (T i 2 0).toNat * 10 ^ 0 = 1011) ∨
        (i % 4 = 2 ∧ (T i 5 0).toNat * 10 ^ 3 + (T i 4 0).toNat * 10 ^ 2 +
          (T i 3 0).toNat * 10 ^ 1 + (T i 2 0).toNat * 10 ^ 0 = 1101) ∨
        (i % 4 = 3 ∧ (T i 5 0).toNat * 10 ^ 3 + (T i 4 0).toNat * 10 ^ 2 +
          (T i 3 0).toNat * 10 ^ 1 + (T i 2 0).toNat * 10 ^ 0 = 11)) ∧
      (T 5 7 0 = true ∧ T 5 6 0 = false ∧ T 5 5 0 = true ∧ T 5 5 1 = true ∧ T 5 6 1 = true) ∧
      (∀ n < 6, ∑ i ∈ Finset.range (n + 1), (T n (n + 2 - i) 0).toNat * 10 ^ (n - i) =
        ([1, 11, 101, 1011, 10101, 101011, 1011101, 10110011, 101111101] : List ℕ).getD n 0) :=
    ⟨fun i u v => Nat.testBit
      0x103040603010000010303050201000001030704030100000103070702010000010304060301000001030305020100000103070403010000010307070201000001030406030100000003030502010000010207040301000000010607020100000102050603010000000102050201000000000001030100000000000000010000
      ((i * 8 + u) * 8 + v),
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have htip : ∀ (n : ℕ) (x y : ℤ) (u v : ℕ), x = (n : ℤ) + 2 - u → y = v → u + v ≤ 7 →
      state n x y = T (I n) u v := by
    intro n
    induction n with
    | zero =>
      intro x y u v hx hy huv
      rw [hI0, K1 u (by omega) v (by omega)]
      show decide (x = 0 ∧ y = 0) = decide (u = 2 ∧ v = 0)
      exact decide_eq_decide.mpr
        ⟨fun h => ⟨by omega, by omega⟩, fun h => ⟨by omega, by omega⟩⟩
    | succ n ih =>
      intro x y u v hx hy huv
      rcases Nat.lt_or_ge u 2 with hu | hu
      · rw [hsupp (n + 1) x y (by omega)]
        exact (K0 (I (n + 1)) (hIlt (n + 1)) u hu v (by omega)).symm
      · obtain ⟨w, rfl⟩ : ∃ w, u = w + 2 := ⟨u - 2, by omega⟩
        have e0 := ih x y (w + 1) v (by omega) hy (by omega)
        have e1 := ih (x - 1) y (w + 2) v (by omega) hy (by omega)
        have e2 := ih (x + 1) y w v (by omega) hy (by omega)
        have e4 := ih x (y + 1) (w + 1) (v + 1) (by omega) (by omega) (by omega)
        rcases Nat.eq_zero_or_pos v with hv | hv
        · have e3 : state n x (y - 1) = T (I n) (w + 1) 1 := by
            rw [show y - 1 = -1 by omega, hnegy n x 1]
            exact ih x 1 (w + 1) 1 (by omega) (by omega) (by omega)
          rw [hstep n x y, e0, e1, e2, e3, e4, hIs n]
          subst hv
          exact (Ka (I n) (hIlt n) w (by omega)).symm
        · have e3 := ih x (y - 1) (w + 1) (v - 1) (by omega) (by omega) (by omega)
          rw [hstep n x y, e0, e1, e2, e3, e4, hIs n]
          exact (Kb (I n) (hIlt n) w (by omega) v (by omega) hv (by omega)).symm
  have L3 : ∀ p : Bool, Nat.testBit 758 (true.toNat + 2 * (p.toNat + true.toNat + true.toNat +
      true.toNat)) = true := by decide
  have L4 : ∀ p q : Bool, Nat.testBit 758 (true.toNat + 2 * (true.toNat + p.toNat + true.toNat +
      q.toNat)) = true := by decide
  have L5 : ∀ p : Bool, Nat.testBit 758 (true.toNat + 2 * (false.toNat + p.toNat + false.toNat +
      p.toNat)) = true := by decide
  have L6 : ∀ p : Bool, Nat.testBit 758 (true.toNat + 2 * (false.toNat + p.toNat + true.toNat +
      true.toNat)) = true := by decide
  have hF : ∀ n, 5 ≤ n → state n 0 0 = true ∧ state n 1 0 = false ∧ state n 2 0 = true ∧
      state n 2 1 = true ∧ (∀ x : ℤ, 2 ≤ x → x + 4 ≤ n → state n x 0 = true) ∧
      (∀ x : ℤ, 1 ≤ x → x + 4 ≤ n → state n x 1 = true) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have h5 : I 5 = 5 := hIid 5 (by omega)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [htip 5 0 0 7 0 (by omega) (by omega) (by omega), h5]; exact K5.1
      · rw [htip 5 1 0 6 0 (by omega) (by omega) (by omega), h5]; exact K5.2.1
      · rw [htip 5 2 0 5 0 (by omega) (by omega) (by omega), h5]; exact K5.2.2.1
      · rw [htip 5 2 1 5 1 (by omega) (by omega) (by omega), h5]; exact K5.2.2.2.1
      · intro x h1 h2; omega
      · intro x h1 h2
        have hx : x = 1 := by omega
        rw [hx, htip 5 1 1 6 1 (by omega) (by omega) (by omega), h5]; exact K5.2.2.2.2
    | succ n hn ih =>
      obtain ⟨ha, hb, he, hf, hc, hd⟩ := ih
      have hm1 : state n (-1) 0 = false := by rw [hneg n 1 0]; exact hb
      have h01 : state n 0 1 = false := by rw [hswap n 0 1]; exact hb
      have h0m : state n 0 (-1) = false := by rw [hnegy n 0 1]; exact h01
      have h11 : state n 1 1 = true := hd 1 (by omega) (by omega)
      have h1m : state n 1 (-1) = true := by rw [hnegy n 1 1]; exact h11
      have h2m : state n 2 (-1) = true := by rw [hnegy n 2 1]; exact hf
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hstep' n 0 0 (-1) 1 (-1) 1 (by omega) (by omega) (by omega) (by omega), ha, hm1, hb,
          h0m, h01]
        decide
      · rw [hstep' n 1 0 0 2 (-1) 1 (by omega) (by omega) (by omega) (by omega), hb, ha, he,
          h1m, h11]
        decide
      · rw [hstep' n 2 0 1 3 (-1) 1 (by omega) (by omega) (by omega) (by omega), he, hb, h2m,
          hf]
        exact L6 _
      · rw [hstep' n 2 1 1 3 0 2 (by omega) (by omega) (by omega) (by omega), hf, h11, he]
        exact L4 _ _
      · intro x h1 h2
        rcases lt_or_ge (n : ℤ) (x + 5) with h | h
        · have hI6 : 6 ≤ I (n + 1) := hIge (n + 1) 6 (by omega) (by omega)
          obtain ⟨k1, -, k3⟩ := Kc (I (n + 1)) (hIlt (n + 1)) hI6
          rcases (by omega : x = (n : ℤ) - 3 ∨ x = (n : ℤ) - 4) with hx | hx
          · rw [htip (n + 1) x 0 6 0 (by omega) (by omega) (by omega)]; exact k1
          · rw [htip (n + 1) x 0 7 0 (by omega) (by omega) (by omega)]
            exact k3 (hIge (n + 1) 7 (by omega) (by omega))
        · rw [hstep' n x 0 (x - 1) (x + 1) (-1) 1 (by omega) (by omega) (by omega) (by omega),
            hc x h1 (by omega), hc (x + 1) (by omega) (by omega), hnegy n x 1,
            hd x (by omega) (by omega)]
          exact L3 _
      · intro x h1 h2
        rcases lt_or_ge (n : ℤ) (x + 4) with h | h
        · have hI6 : 6 ≤ I (n + 1) := hIge (n + 1) 6 (by omega) (by omega)
          rw [htip (n + 1) x 1 6 1 (by omega) (by omega) (by omega)]
          exact (Kc (I (n + 1)) (hIlt (n + 1)) hI6).2.1
        · rcases (by omega : x = 1 ∨ 2 ≤ x) with hx | hx
          · rw [hx, hstep' n 1 1 0 2 0 2 (by omega) (by omega) (by omega) (by omega), h11, h01,
              hb, hswap n 1 2]
            exact L5 _
          · rw [hstep' n x 1 (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega) (by omega),
              hd x h1 (by omega), hd (x - 1) (by omega) (by omega), hc x hx (by omega)]
            exact L4 _ _
  have hadef : ∀ n, a n =
      ∑ i ∈ Finset.range (n + 1), (state n (i : ℤ) 0).toNat * 10 ^ (n - i) := fun n => rfl
  have hdec : ∀ m, 2 ≤ m → a (m + 3) =
      ∑ i ∈ Finset.range m, (decide (i ≠ 1)).toNat * 10 ^ (m + 3 - i) +
        (T (I (m + 3)) 5 0).toNat * 10 ^ 3 + (T (I (m + 3)) 4 0).toNat * 10 ^ 2 +
        (T (I (m + 3)) 3 0).toNat * 10 ^ 1 + (T (I (m + 3)) 2 0).toNat * 10 ^ 0 := by
    intro m hm
    obtain ⟨hFa, hFb, -, -, hFc, -⟩ := hF (m + 3) (by omega)
    have hhead : ∀ i ∈ Finset.range m, (state (m + 3) (i : ℤ) 0).toNat * 10 ^ (m + 3 - i) =
        (decide (i ≠ 1)).toNat * 10 ^ (m + 3 - i) := by
      intro i hi
      have hi' : i < m := Finset.mem_range.mp hi
      have hs : state (m + 3) (i : ℤ) 0 = decide (i ≠ 1) := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with h | h | h
        · rw [decide_eq_true (by omega : i ≠ 1), h, Nat.cast_zero]; exact hFa
        · rw [decide_eq_false (by omega : ¬ i ≠ 1), h, Nat.cast_one]; exact hFb
        · rw [decide_eq_true (by omega : i ≠ 1)]; exact hFc (i : ℤ) (by omega) (by omega)
      rw [hs]
    have c0 : state (m + 3) ((m : ℕ) : ℤ) 0 = T (I (m + 3)) 5 0 :=
      htip (m + 3) (m : ℤ) 0 5 0 (by omega) (by omega) (by omega)
    have c1 : state (m + 3) ((m + 1 : ℕ) : ℤ) 0 = T (I (m + 3)) 4 0 :=
      htip (m + 3) ((m + 1 : ℕ) : ℤ) 0 4 0 (by omega) (by omega) (by omega)
    have c2 : state (m + 3) ((m + 1 + 1 : ℕ) : ℤ) 0 = T (I (m + 3)) 3 0 :=
      htip (m + 3) ((m + 1 + 1 : ℕ) : ℤ) 0 3 0 (by omega) (by omega) (by omega)
    have c3 : state (m + 3) ((m + 1 + 1 + 1 : ℕ) : ℤ) 0 = T (I (m + 3)) 2 0 :=
      htip (m + 3) ((m + 1 + 1 + 1 : ℕ) : ℤ) 0 2 0 (by omega) (by omega) (by omega)
    rw [hadef, show m + 3 + 1 = m + 1 + 1 + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, c0, c1, c2, c3,
      show m + 3 - m = 3 by omega, show m + 3 - (m + 1) = 2 by omega,
      show m + 3 - (m + 1 + 1) = 1 by omega, show m + 3 - (m + 1 + 1 + 1) = 0 by omega,
      Finset.sum_congr rfl hhead]
  have hone : ∀ n n', 5 ≤ n → n' = n + 1 → (n % 4 = 0 → a n' = 10 * a n + 1) ∧
      (n % 4 = 1 → a n' = 10 * a n + 991) ∧ (n % 4 = 2 → a n' + 999 = 10 * a n) ∧
      (n % 4 = 3 → a n' = 10 * a n + 10991) := by
    intro n n' hn hn'
    subst hn'
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have D1 := hdec m (by omega)
    have D2 := hdec (m + 1) (by omega)
    rw [show m + 1 + 3 = m + 3 + 1 by omega, Finset.sum_range_succ,
      decide_eq_true (by omega : m ≠ 1), Bool.toNat_true,
      show m + 3 + 1 - m = 4 by omega] at D2
    have hS : ∑ i ∈ Finset.range m, (decide (i ≠ 1)).toNat * 10 ^ (m + 3 + 1 - i) =
        10 * ∑ i ∈ Finset.range m, (decide (i ≠ 1)).toNat * 10 ^ (m + 3 - i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < m := Finset.mem_range.mp hi
      rw [show m + 3 + 1 - i = (m + 3 - i) + 1 by omega, pow_succ]
      ring
    rw [hS] at D2
    have t1 := Kt (I (m + 3)) (hIlt (m + 3)) (hIge (m + 3) 5 (by omega) (by omega))
    have t2 := Kt (I (m + 3 + 1)) (hIlt (m + 3 + 1)) (hIge (m + 3 + 1) 5 (by omega) (by omega))
    have r1 := hImod (m + 3)
    have r2 := hImod (m + 3 + 1)
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega
  have hsm : ∀ n, n < 6 → a n =
      ([1, 11, 101, 1011, 10101, 101011, 1011101, 10110011, 101111101] : List ℕ).getD n 0 := by
    intro n hn
    rw [hadef, ← Ks n hn]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < n + 1 := Finset.mem_range.mp hi
    rw [htip n (i : ℤ) 0 (n + 2 - i) 0 (by omega) (by omega) (by omega), hIid n (by omega)]
  have v4 : a 4 = 10101 := hsm 4 (by omega)
  have v5 : a 5 = 101011 := hsm 5 (by omega)
  have v6 : a 6 = 1011101 := by
    obtain ⟨-, p1, -, -⟩ := hone 5 6 (by omega) (by omega)
    omega
  have v7 : a 7 = 10110011 := by
    obtain ⟨-, -, p2, -⟩ := hone 6 7 (by omega) (by omega)
    omega
  have v8 : a 8 = 101111101 := by
    obtain ⟨-, -, -, p3⟩ := hone 7 8 (by omega) (by omega)
    omega
  have hone4 : ∀ n n', 4 ≤ n → n' = n + 1 → (n % 4 = 0 → a n' = 10 * a n + 1) ∧
      (n % 4 = 1 → a n' = 10 * a n + 991) ∧ (n % 4 = 2 → a n' + 999 = 10 * a n) ∧
      (n % 4 = 3 → a n' = 10 * a n + 10991) := by
    intro n n' hn hn'
    rcases Nat.lt_or_ge n 5 with h | h
    · have h4 : n = 4 := by omega
      have h5 : n' = 5 := by omega
      subst h4 h5
      exact ⟨fun _ => by norm_num [v4, v5], fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · exact hone n n' h hn'
  have hrec : ∀ n : ℕ, 8 < n → (a n : ℤ) = 10 * a (n - 1) + a (n - 4) - 10 * a (n - 5) := by
    intro n hn
    obtain ⟨p0, p1, p2, p3⟩ := hone4 (n - 1) n (by omega) (by omega)
    obtain ⟨q0, q1, q2, q3⟩ := hone4 (n - 5) (n - 4) (by omega) (by omega)
    omega
  have hv : ∀ m, m ≤ 8 → a m =
      ([1, 11, 101, 1011, 10101, 101011, 1011101, 10110011, 101111101] : List ℕ).getD m 0 := by
    intro m hm
    rcases Nat.lt_or_ge m 6 with h | h
    · exact hsm m h
    · rcases (by omega : m = 6 ∨ m = 7 ∨ m = 8) with h' | h' | h'
      · rw [h']; exact v6
      · rw [h']; exact v7
      · rw [h']; exact v8
  have h9 : (C (9 : ℤ) : ℤ⟦X⟧) = 9 := map_ofNat (C : ℤ →+* ℤ⟦X⟧) 9
  have h10 : (C (10 : ℤ) : ℤ⟦X⟧) = 10 := map_ofNat (C : ℤ →+* ℤ⟦X⟧) 10
  have h1000 : (C (1000 : ℤ) : ℤ⟦X⟧) = 1000 := map_ofNat (C : ℤ →+* ℤ⟦X⟧) 1000
  have h11000 : (C (11000 : ℤ) : ℤ⟦X⟧) = 11000 := map_ofNat (C : ℤ →+* ℤ⟦X⟧) 11000
  have hgf : PowerSeries.mk (fun n => (a n : ℤ)) *
      ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + X ^ 2)) =
      1 + X - 9 * X ^ 2 + X ^ 3 - 10 * X ^ 4 + 1000 * X ^ 6 - 1000 * X ^ 7 + 11000 * X ^ 8 := by
    have hP : PowerSeries.mk (fun n => (a n : ℤ)) *
        ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + X ^ 2)) =
        PowerSeries.mk (fun n => (a n : ℤ)) -
          C (10 : ℤ) * (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 1) -
          PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 4 +
          C (10 : ℤ) * (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 5) := by
      rw [h10]; ring
    have hR : (1 + X - 9 * X ^ 2 + X ^ 3 - 10 * X ^ 4 + 1000 * X ^ 6 - 1000 * X ^ 7 +
        11000 * X ^ 8 : ℤ⟦X⟧) =
        1 + X ^ 1 - X ^ 2 * C (9 : ℤ) + X ^ 3 - X ^ 4 * C (10 : ℤ) + X ^ 6 * C (1000 : ℤ) -
          X ^ 7 * C (1000 : ℤ) + X ^ 8 * C (11000 : ℤ) := by
      rw [h9, h10, h1000, h11000]; ring
    rw [hP, hR]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow,
      coeff_one, coeff_mk]
    rcases Nat.lt_or_ge 8 n with hn | hn
    · have hr := hrec n hn
      rw [if_pos (by omega : 1 ≤ n), if_pos (by omega : 4 ≤ n), if_pos (by omega : 5 ≤ n)]
      split_ifs <;> omega
    · rw [hv n hn, hv (n - 1) (by omega), hv (n - 4) (by omega), hv (n - 5) (by omega)]
      interval_cases n <;> decide +kernel
  exact ⟨hgf, hrec⟩
