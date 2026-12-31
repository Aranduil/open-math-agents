import OMAStatements.S_oeis_a283348_c2

open OMA.S_oeis_a283348_c2
open Finset PowerSeries


private theorem far (n : ℕ) (hn : 0 < n) (x y : ℤ)
    (h : (n : ℤ) < x + y ∨ (n : ℤ) < x - y) : state n x y = true := by
  induction n generalizing x y with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have h₀ : ¬ (x = 0 ∧ y = 0) := by omega
      have h₁ : ¬ (x - 1 = 0 ∧ y = 0) := by omega
      have h₂ : ¬ (x + 1 = 0 ∧ y = 0) := by omega
      have h₃ : ¬ (x = 0 ∧ y - 1 = 0) := by omega
      have h₄ : ¬ (x = 0 ∧ y + 1 = 0) := by omega
      simp [state, step, h₀, h₁, h₂, h₃, h₄]
    | succ n =>
      rw [state]
      unfold step
      rw [ih (by omega) x y (by omega), ih (by omega) (x-1) y (by omega),
        ih (by omega) (x+1) y (by omega), ih (by omega) x (y-1) (by omega),
        ih (by omega) x (y+1) (by omega)]
      rfl

private def masks : List (List ℕ) :=
  [[], [1,3,1,0,0,0], [1,0,4,0,1,0], [1,3,5,14,5,3],
   [1,0,0,2,17,2], [1,3,1,2,22,57], [1,0,4,0,16,2],
   [1,3,5,14,20,58], [1,0,0,2,0,8], [1,3,1,2,6,10],
   [1,0,4,0,0,2], [1,3,5,14,4,2], [1,0,0,2,16,0], [1,3,1,2,22,58]]

private def band (p : ℕ) (k y : ℤ) : Bool :=
  if k < 0 then true else !((masks[p]?.getD [])[k.toNat]?.getD 0).testBit y.natAbs

private def nextPhase (p : ℕ) : ℕ := if p = 13 then 6 else p + 1
private def phase (n : ℕ) : ℕ := if n < 6 then n else 6 + (n - 6) % 8

private theorem phase_next (n : ℕ) : phase (n+1) = nextPhase (phase n) := by
  unfold phase nextPhase
  split <;> split <;> split <;> omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem band_step (p : Fin 13) (k : Fin 6) (j : Fin 11) :
    band (nextPhase (p.val+1)) k.val ((j.val : ℤ)-5) =
      step (fun x y => band (p.val+1) (-x) y) (1-(k.val : ℤ)) ((j.val : ℤ)-5) := by
  have h : ∀ (p : Fin 13) (k : Fin 6) (j : Fin 11),
    band (nextPhase (p.val+1)) k.val ((j.val : ℤ)-5) =
      step (fun x y => band (p.val+1) (-x) y) (1-(k.val : ℤ)) ((j.val : ℤ)-5) := by decide
  exact h p k j

private theorem band_base (k : Fin 6) (j : Fin 11) :
    state 1 (1-(k.val : ℤ)) ((j.val : ℤ)-5) =
      band 1 k.val ((j.val : ℤ)-5) := by
  have h : ∀ (k : Fin 6) (j : Fin 11), state 1 (1-(k.val : ℤ)) ((j.val : ℤ)-5) =
      band 1 k.val ((j.val : ℤ)-5) := by decide
  exact h k j

private theorem front (n : ℕ) (hn : 0 < n) (k y : ℤ) (hk : k ≤ 5) :
    state n ((n : ℤ)-k) y = band (phase n) k y := by
  induction n generalizing k y with
  | zero => omega
  | succ n ih =>
    have hp : phase (n+1) < 14 := by unfold phase; split <;> omega
    by_cases h₀ : k < 0
    · rw [far (n+1) hn _ _ (by omega)]
      simp [band, h₀]
    by_cases h₁ : y < -5 ∨ 5 < y
    · rw [far (n+1) hn _ _ (by omega)]
      have hb : ∀ (p : Fin 14) (k : Fin 6),
          ((masks[p.val]?.getD [])[k.val]?.getD 0) < 2^6 := by decide
      have hb' := hb ⟨phase (n+1),hp⟩ ⟨k.toNat,by omega⟩
      have hbit := Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le hb' (Nat.pow_le_pow_right (by decide) (show 6 ≤ y.natAbs by omega)))
      simp only [band, if_neg h₀, hbit]
      rfl
    let K : Fin 6 := ⟨k.toNat, by omega⟩
    let J : Fin 11 := ⟨(y+5).toNat, by omega⟩
    have hK : (K.val : ℤ) = k := by dsimp [K]; omega
    have hJ : (J.val : ℤ)-5 = y := by dsimp [J]; omega
    by_cases hn₀ : n = 0
    · subst n
      have h := band_base K J
      rw [hK, hJ] at h
      exact h
    have hs (k' y' : ℤ) (hk' : k' ≤ 5) :=
      ih (by omega) k' y' hk'
    let P : Fin 13 := ⟨phase n-1, by unfold phase; split <;> omega⟩
    have hP : P.val+1 = phase n := by dsimp [P]; unfold phase; split <;> omega
    have h := band_step P K J
    rw [hP, hK, hJ] at h
    rw [phase_next, h, state]
    unfold step
    push_cast
    rw [show (n : ℤ)+1-k = (n : ℤ)-(k-1) by omega,
      show (n : ℤ)-(k-1)-1 = (n : ℤ)-k by omega,
      show (n : ℤ)-(k-1)+1 = (n : ℤ)-(k-2) by omega,
      hs (k-1) y (by omega), hs k y hk, hs (k-2) y (by omega),
      hs (k-1) (y-1) (by omega), hs (k-1) (y+1) (by omega)]
    simp only [show -(1-k) = k-1 by omega, show -(1-k-1) = k by omega,
      show -(1-k+1) = k-2 by omega]

private theorem reflect (n : ℕ) (x y : ℤ) : state n x (-y) = state n x y := by
  induction n generalizing x y with
  | zero => simp [state]
  | succ n ih =>
    simp only [state, step, show -y-1 = -(y+1) by ring,
      show -y+1 = -(y-1) by ring, ih]
    congr 2 <;> ac_rfl

private theorem swap (n : ℕ) (x y : ℤ) : state n y x = state n x y := by
  induction n generalizing x y with
  | zero => simp [state, and_comm]
  | succ n ih =>
    simp only [state, step, ih y x, ih (y-1) x, ih (y+1) x, ih y (x-1), ih y (x+1)]
    congr 2 <;> ac_rfl

private def gap (n : ℕ) : ℕ := if n % 2 = 0 then 1 else 3

private theorem band_axis (n : ℕ) (hn : 6 ≤ n) (k : ℤ) (hk : 0 ≤ k) (hk' : k ≤ 5) :
    state n ((n : ℤ)-k) 0 = decide ((gap n : ℤ) ≤ k) := by
  have h : ∀ (p : Fin 8) (j : Fin 6),
      band (6+p.val) j.val 0 = decide (gap (6+p.val) ≤ j.val) := by decide
  let p : Fin 8 := ⟨(n-6)%8, Nat.mod_lt _ (by decide)⟩
  have hm : (6+p.val) % 2 = n % 2 := by dsimp [p]; omega
  have hp : gap (6+p.val) = gap n := by simp only [gap, hm]
  have hh := h p ⟨k.toNat, by omega⟩
  simp only at hh
  have hc : (k.toNat : ℤ) = k := by omega
  rw [front n (by omega) _ _ hk', phase, if_neg (by omega)]
  change band (6+p.val) k 0 = _
  rw [← hc, hh, hp]
  by_cases hp' : gap n ≤ k.toNat
  · have h' : (gap n : ℤ) ≤ (k.toNat : ℤ) := by omega
    exact (decide_eq_true hp').trans (decide_eq_true h').symm
  · have h' : ¬ ((gap n : ℤ) ≤ (k.toNat : ℤ)) := by omega
    exact (decide_eq_false hp').trans (decide_eq_false h').symm

private theorem center (n : ℕ) (hn : 6 ≤ n) :
    state n 0 0 = false ∧ state n 1 1 = false ∧
      ∀ x : ℤ, 1 ≤ x → x ≤ (n : ℤ)-3 → state n x 0 = true := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+6 := ⟨n-6, by omega⟩
  induction m with
  | zero =>
    refine ⟨by decide, by decide, ?_⟩
    intro x hx hx'
    interval_cases x <;> decide
  | succ m ih =>
    specialize ih (by omega)
    obtain ⟨ho, hd, hi⟩ := ih
    have h₁ := hi 1 (by omega) (by omega)
    have h₂ := hi 2 (by omega) (by omega)
    have hv : state (m+6) 0 1 = true := (swap _ 1 0).trans h₁
    have hv' : state (m+6) 0 (-1) = true := (reflect _ 0 1).trans hv
    have hh : state (m+6) (-1) 0 = true := (swap _ 0 (-1)).trans hv'
    change state (m+6+1) 0 0 = false ∧ state (m+6+1) 1 1 = false ∧ _
    refine ⟨?_, ?_, ?_⟩
    · rw [state]
      simp only [step, zero_sub, zero_add, ho, hh, h₁, hv', hv]
      rfl
    · rw [state]
      simp only [step, sub_self, hv, h₁, hd,
        show (1:ℤ)+1 = 2 by decide, swap (m+6) 1 2]
      cases state (m+6) 1 2 <;> rfl
    · intro x hx hx'
      by_cases hf : (m : ℤ)+2 ≤ x
      · have h := band_axis (m+6+1) (by omega) ((m+6+1 : ℕ)-x) (by omega) (by omega)
        rw [show ((m+6+1 : ℕ) : ℤ)-(((m+6+1 : ℕ) : ℤ)-x) = x by omega] at h
        rw [h, decide_eq_true_eq]
        unfold gap
        split <;> omega
      by_cases hxo : x = 1
      · subst x
        rw [state]
        have hh' : state (m+6) 1 (-1) = false := (reflect _ 1 1).trans hd
        simp only [step, sub_self, ho, h₁, show (1:ℤ)+1 = 2 by decide, h₂,
          zero_sub, zero_add, hh', hd]
        rfl
      have hl := hi (x-1) (by omega) (by omega)
      have hr := hi (x+1) (by omega) (by omega)
      have hc := hi x hx (by omega)
      rw [state]
      simp only [step, hl, hr, hc, zero_sub, zero_add, reflect]
      cases state (m+6) x 1 <;> rfl

private theorem digit (n i : ℕ) (hn : 6 ≤ n) (hi : i ≤ n) :
    state n i 0 = decide (0 < i ∧ i ≤ n-gap n) := by
  obtain ⟨ho, _, hc⟩ := center n hn
  by_cases h₀ : i = 0
  · subst i
    simpa using ho
  have hg : gap n ≤ 3 := by unfold gap; split <;> omega
  by_cases hh : i ≤ n-3
  · rw [hc i (by omega) (by omega), eq_comm, decide_eq_true_eq]
    omega
  have h := band_axis n hn ((n : ℤ)-i) (by omega) (by omega)
  rw [show (n : ℤ)-((n : ℤ)-i) = i by omega] at h
  rw [h]
  by_cases h' : (gap n : ℤ) ≤ (n : ℤ)-i
  · have h'' : 0 < i ∧ i ≤ n-gap n := by omega
    exact (decide_eq_true h').trans (decide_eq_true h'').symm
  · have h'' : ¬ (0 < i ∧ i ≤ n-gap n) := by omega
    exact (decide_eq_false h').trans (decide_eq_false h'').symm

private theorem geom (n m : ℕ) (hm : m ≤ n) :
    9 * (∑ j ∈ range m, (10:ℤ)^(n-(j+1))) = 10^n-10^(n-m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih (by omega)]
    rw [show n-m = (n-(m+1))+1 by omega, pow_succ]
    ring

private theorem values :
    a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 110 ∧ a 3 = 1000 ∧
      a 4 = 1110 ∧ a 5 = 11000 ∧ a 6 = 111110 := by decide

private theorem scaled (n : ℕ) (hn : 3 < n) :
    9 * (a n : ℤ) = 10^n-10^(gap n) := by
  by_cases hh : n < 6
  · obtain ⟨_, _, _, _, h₄, h₅, _⟩ := values
    interval_cases n <;> norm_num [h₄, h₅, gap]
  have he : (a n : ℤ) = ∑ j ∈ range (n-gap n), (10:ℤ)^(n-(j+1)) := by
    unfold a
    push_cast
    rw [sum_range_succ']
    simp only [Nat.cast_zero, (center n (by omega)).1, Bool.toNat_false, zero_mul, add_zero]
    symm
    calc
      _ = ∑ j ∈ range (n-gap n), (state n ((j+1 : ℕ) : ℤ) 0).toNat * (10:ℤ)^(n-(j+1)) := by
        apply sum_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        have hb := digit n (j+1) (by omega) (by omega)
        rw [hb, decide_eq_true (by omega)]
        simp
      _ = _ := by
        apply sum_subset (range_mono (Nat.sub_le ..))
        intro j hj hno
        have hj' := mem_range.mp hj
        have hb := digit n (j+1) (by omega) (by omega)
        have hh' : ¬ (0 < j+1 ∧ j+1 ≤ n-gap n) := by simp only [mem_range] at hno; omega
        rw [hb, decide_eq_false hh']
        simp
  have hg : gap n ≤ n := by unfold gap; split <;> omega
  rw [he, geom n _ (Nat.sub_le ..), Nat.sub_sub_self hg]

private theorem recur (n : ℕ) (hn : 6 < n) :
    (a n : ℤ) = 10*a (n-1) + a (n-2) - 10*a (n-3) := by
  have h₀ := scaled n (by omega)
  have h₁ := scaled (n-1) (by omega)
  have h₂ := scaled (n-2) (by omega)
  have h₃ := scaled (n-3) (by omega)
  have hg₂ : gap (n-2) = gap n := by
    unfold gap
    split <;> split <;> omega
  have hg₃ : gap (n-3) = gap (n-1) := by
    unfold gap
    split <;> split <;> omega
  rw [hg₂] at h₂
  rw [hg₃] at h₃
  have pow_step (k : ℕ) (hk : 0 < k) : (10:ℤ)^k = 10 * 10^(k-1) := by
    conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ, mul_comm]
  rw [pow_step n (by omega)] at h₀
  rw [pow_step (n-2) (by omega), show n-2-1 = n-3 by omega] at h₂
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a283348_c2.main := by
  refine ⟨?_, ?_, ?_, recur⟩
  · let f : PowerSeries ℤ := PowerSeries.mk (fun n => (a n : ℤ))
    let X' : PowerSeries ℤ := X
    change f * ((1-X')*(1+X')*(1-10*X')) =
      1-10*X'+109*X'^2-90*X'^3-9000*X'^4+10000*X'^6
    rw [show f * ((1-X')*(1+X')*(1-10*X')) =
      f - 10*(f*X'^1) - f*X'^2 + 10*(f*X'^3) by ring]
    have hc (m : ℕ) : PowerSeries.C (m : ℤ) = (m : PowerSeries ℤ) := by simp
    rw [← (show C (10 : ℤ) = (10 : PowerSeries ℤ) from hc 10),
        ← (show C (109 : ℤ) = (109 : PowerSeries ℤ) from hc 109),
        ← (show C (90 : ℤ) = (90 : PowerSeries ℤ) from hc 90),
        ← (show C (9000 : ℤ) = (9000 : PowerSeries ℤ) from hc 9000),
        ← (show C (10000 : ℤ) = (10000 : PowerSeries ℤ) from hc 10000)]
    apply PowerSeries.ext
    intro n
    dsimp only [X']
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk,
      coeff_one, coeff_X, coeff_C, f]
    by_cases hn : n ≤ 6
    · obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := values
      interval_cases n <;> norm_num [h₀, h₁, h₂, h₃, h₄, h₅, h₆]
    · simp only [if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
        if_neg (show n-2 ≠ 0 by omega), if_neg (show n-3 ≠ 0 by omega),
        if_neg (show n-4 ≠ 0 by omega), if_neg (show n-6 ≠ 0 by omega),
        if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
        if_pos (show 3 ≤ n by omega)]
      have h := recur n (by omega)
      omega
  · intro n hn h
    have hs := scaled n hn
    rw [gap, if_pos h] at hs
    norm_num at hs
    omega
  · intro n hn h
    have hs := scaled n hn
    rw [gap, if_neg (by omega)] at hs
    norm_num at hs
    omega
