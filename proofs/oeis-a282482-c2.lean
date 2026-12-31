import OMAStatements.S_oeis_a282482_c2

open OMA.S_oeis_a282482_c2 PowerSeries
open scoped BigOperators

private def tag (x : ℤ) : ℤ :=
  if x < 2 then x else 2 + (x - 2) % 4

private def frontDepth (d : ℤ) : ℤ :=
  if d < 0 then -1 else if d < 6 then d else 6 + d % 2

private def form (x y d : ℤ) : Option Bool :=
  if d < 0 then some false
  else if d = 0 then some true
  else if x = 0 ∨ y = 0 then some (
    if d = 1 then true
    else if d = 2 ∨ d = 4 then decide ((x + y) % 2 = 1)
    else if d = 3 then decide ((x + y) % 2 = 0)
    else if d = 5 then decide ((x + y) % 4 = 1 ∨ (x + y) % 4 = 2)
    else decide ((x + y) % 4 ≠ if d = 6 then 2 else 0))
  else if d = 1 then some (decide ((x + y) % 2 = 1))
  else if d = 2 then some (decide (x = 1 ∨ y = 1 ∨ (x + y) % 2 = 0))
  else if (x = 1 ∨ y = 1) ∧ d = 3 then some (decide (2 ≤ (max x y) % 4))
  else if (x = 1 ∨ y = 1) ∧ d = 4 then some true
  else none

private def band (x y d : ℤ) : Option Bool := form (tag x) (tag y) (frontDepth d)

private def rule (c l r b u : Bool) : Bool :=
  Nat.testBit 478 (c.toNat + 2 * (l.toNat + r.toNat + b.toNat + u.toNat))

private abbrev agrees (o : Option Bool) (b : Bool) : Prop := o.getD b = b

private def update (x y d : ℤ) (c l r b u : Bool) : Bool :=
  let right := (band (x + 1) y (d - 2)).getD r
  let up := (band x (y + 1) (d - 2)).getD u
  rule ((band x y (d - 1)).getD c)
    (if x = 0 then right else (band (x - 1) y d).getD l) right
    (if y = 0 then up else (band x (y - 1) d).getD b) up

private def choices (o : Option Bool) (f : Bool → Bool) : Bool :=
  match o with
  | some b => f b
  | none => f false && f true

private theorem choice {o : Option Bool} {f : Bool → Bool} (h : choices o f = true)
    (b : Bool) : f (o.getD b) = true := by
  cases o <;> cases b <;> simp_all [choices]

private def trial (x y d : ℤ) : Bool :=
  if x = 0 ∧ y = 0 ∧ d = 0 then true else
  match band x y d with
  | none => true
  | some t =>
    choices (band x y (d-1)) fun c =>
    choices (if x = 0 then some false else band (x-1) y d) fun l =>
    choices (band (x+1) y (d-2)) fun r =>
    choices (if y = 0 then some false else band x (y-1) d) fun b =>
    choices (band x (y+1) (d-2)) fun u =>
      rule c (if x = 0 then r else l) r (if y = 0 then u else b) u == t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked (x : ℤ) (hx : 0 ≤ x) (hX : x ≤ 6) :
    ((List.range 7).all fun y => (List.range 11).all fun k =>
      trial x (y : ℤ) ((k : ℤ) - 1)) = true := by
  interval_cases x <;> decide_cbv

private theorem verify (x y d : ℤ) (hx : 0 ≤ x) (hX : x ≤ 6)
    (hy : 0 ≤ y) (hY : y ≤ 6) (hd : -1 ≤ d) (hD : d ≤ 9) : trial x y d = true := by
  have hy' : y.toNat ∈ List.range 7 := List.mem_range.mpr (by omega)
  have hd' : (d + 1).toNat ∈ List.range 11 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp (List.all_eq_true.mp (checked x hx hX) _ hy') _ hd'
  simpa only [Int.toNat_of_nonneg hy, Int.toNat_of_nonneg (show 0 ≤ d+1 by omega),
    add_sub_cancel_right] using h

private theorem table (x y d : ℤ) (hx : 0 ≤ x) (hX : x ≤ 6)
    (hy : 0 ≤ y) (hY : y ≤ 6) (hd : -1 ≤ d) (hD : d ≤ 9) (c l r b u : Bool) :
    x = 0 ∧ y = 0 ∧ d = 0 ∨ agrees (band x y d) (update x y d c l r b u) := by
  by_cases h₀ : x = 0 ∧ y = 0 ∧ d = 0
  · exact Or.inl h₀
  right
  have h := verify x y d hx hX hy hY hd hD
  simp only [trial, if_neg h₀] at h
  cases he : band x y d with
  | none => rfl
  | some t =>
    rw [he] at h
    have ht := choice (choice (choice (choice (choice h c) l) r) b) u
    simp only [agrees, Option.getD_some]
    symm
    apply beq_iff_eq.mp
    by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0 <;>
      simpa [update, hx0, hy0] using ht

private def rep (x : ℤ) : ℤ := if x < 3 then x else 3 + (x - 3) % 4
private def depth (d : ℤ) : ℤ := if d < 0 then -1 else if d < 8 then d else 8 + d % 2

private theorem rep_eq (x : ℤ) (hx : 0 ≤ x) :
    0 ≤ rep x ∧ rep x ≤ 6 ∧ (rep x = 0 ↔ x = 0) ∧
      ∀ j : ℤ, -1 ≤ j → j ≤ 1 → tag (rep x + j) = tag (x + j) := by
  unfold rep
  split
  · exact ⟨by omega, by omega, Iff.rfl, fun _ _ _ => rfl⟩
  · refine ⟨by omega, by omega, by omega, ?_⟩
    intro j hj hJ
    unfold tag
    split <;> split <;> omega

private theorem depth_eq (d : ℤ) :
    -1 ≤ depth d ∧ depth d ≤ 9 ∧ (depth d = 0 ↔ d = 0) ∧
      ∀ j : ℤ, 0 ≤ j → j ≤ 2 → frontDepth (depth d - j) = frontDepth (d - j) := by
  unfold depth
  split
  · refine ⟨by omega, by omega, by omega, ?_⟩
    intro j hj hJ
    simp [frontDepth, show -1 - j < 0 by omega, show d - j < 0 by omega]
  · split
    · exact ⟨by omega, by omega, Iff.rfl, fun _ _ _ => rfl⟩
    · refine ⟨by omega, by omega, by omega, ?_⟩
      intro j hj hJ
      unfold frontDepth
      repeat' first | split | omega

private theorem transition (x y d : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ¬ (x = 0 ∧ y = 0 ∧ d = 0)) (c l r b u : Bool) :
    agrees (band x y d) (update x y d c l r b u) := by
  obtain ⟨hx', hX, zx, tx⟩ := rep_eq x hx
  obtain ⟨hy', hY, zy, ty⟩ := rep_eq y hy
  obtain ⟨hd, hD, zd, td⟩ := depth_eq d
  have h' := (table (rep x) (rep y) (depth d) hx' hX hy' hY hd hD c l r b u).resolve_left
    (fun ⟨a, b, c⟩ => h ⟨zx.mp a, zy.mp b, zd.mp c⟩)
  have tx0 : tag (rep x) = tag x := by simpa using tx 0 (by decide) (by decide)
  have ty0 : tag (rep y) = tag y := by simpa using ty 0 (by decide) (by decide)
  have td0 : frontDepth (depth d) = frontDepth d := by simpa using td 0 (by decide) (by decide)
  have txm : tag (rep x - 1) = tag (x - 1) := tx (-1) (by decide) (by decide)
  have tym : tag (rep y - 1) = tag (y - 1) := ty (-1) (by decide) (by decide)
  simpa only [update, band, zx, zy, tx0, ty0, td0, txm, tym,
    tx 1 (by decide) (by decide), ty 1 (by decide) (by decide),
    td 1 (by decide) (by decide), td 2 (by decide) (by decide)] using h'

private theorem reflX (n : ℕ) (x y : ℤ) : state n (-x) y = state n x y := by
  induction n generalizing x y with
  | zero => simp [state]
  | succ n ih =>
    simp only [state, step, show -x - 1 = -(x + 1) by ring,
      show -x + 1 = -(x - 1) by ring, ih]
    exact congrArg (Nat.testBit 478) (by ac_rfl)

private theorem reflY (n : ℕ) (x y : ℤ) : state n x (-y) = state n x y := by
  induction n generalizing x y with
  | zero => simp [state]
  | succ n ih =>
    simp only [state, step, show -y - 1 = -(y + 1) by ring,
      show -y + 1 = -(y - 1) by ring, ih]
    exact congrArg (Nat.testBit 478) (by ac_rfl)

private theorem band_state (n : ℕ) (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    agrees (band x y ((n : ℤ) - x - y)) (state n x y) := by
  induction n generalizing x y with
  | zero =>
    by_cases h : x = 0 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := h
      decide
    · have hd : -x < y := by omega
      simp [agrees, band, frontDepth, form, state, h, hd]
  | succ n ih =>
    let d : ℤ := (n : ℤ) + 1 - x - y
    have hc : (n : ℤ) - x - y = d - 1 := by dsimp [d]; ring
    have hr : (n : ℤ) - (x+1) - y = d - 2 := by dsimp [d]; ring
    have hu : (n : ℤ) - x - (y+1) = d - 2 := by dsimp [d]; ring
    have hl : (n : ℤ) - (x-1) - y = d := by dsimp [d]; ring
    have hb : (n : ℤ) - x - (y-1) = d := by dsimp [d]; ring
    have C := ih x y hx hy
    have R := ih (x+1) y (by omega) hy
    have U := ih x (y+1) hx (by omega)
    rw [hc] at C
    rw [hr] at R
    rw [hu] at U
    have L : (if x = 0 then state n (x+1) y
        else (band (x-1) y d).getD (state n (x-1) y)) = state n (x-1) y := by
      split
      · subst x
        simpa using (reflX n 1 y).symm
      · simpa only [agrees, hl] using ih (x-1) y (by omega) hy
    have B : (if y = 0 then state n x (y+1)
        else (band x (y-1) d).getD (state n x (y-1))) = state n x (y-1) := by
      split
      · subst y
        simpa using (reflY n x 1).symm
      · simpa only [agrees, hb] using ih x (y-1) hx (by omega)
    simp only [agrees] at C R U
    have h := transition x y d hx hy (by dsimp [d]; omega)
      (state n x y) (state n (x-1) y) (state n (x+1) y)
      (state n x (y-1)) (state n x (y+1))
    simpa only [update, C, R, U, L, B, rule, state, step, Nat.cast_succ] using h

private def digit (n x : ℕ) : Bool := (band x 0 ((n : ℤ) - (x : ℤ))).getD false

private theorem axis (x d : ℤ) :
    band x 0 d = some ((band x 0 d).getD false) := by
  by_cases h : frontDepth d < 0 <;> by_cases k : frontDepth d = 0 <;>
    simp [band, form, tag, h, k]

private theorem digits (n : ℕ) :
    a n = ∑ x ∈ Finset.range (n + 1), (digit n x).toNat * 10 ^ x := by
  unfold a
  rw [← Finset.sum_range_reflect _ (n+1)]
  apply Finset.sum_congr rfl
  intro x hx
  have h : x ≤ n := by simpa using Finset.mem_range.mp hx
  have hs := band_state n x 0 (by omega) (by omega)
  simp only [agrees, sub_zero] at hs
  rw [axis (x : ℤ) ((n : ℤ) - (x : ℤ)), Option.getD_some] at hs
  rw [show n + 1 - 1 - x = n - x by omega,
      show ((n - x : ℕ) : ℤ) - (n : ℤ) = -(x : ℤ) by omega,
      show n - (n - x) = x by omega, reflX]
  rw [← hs]
  rfl

private theorem shiftDigit (n x : ℕ) : digit (n + 4) (4 + x) = digit n x := by
  have h : (((n + 4 : ℕ) : ℤ) - ((4 + x : ℕ) : ℤ)) = (n : ℤ) - (x : ℤ) := by omega
  have p (z : ℤ) : tag z % 4 = z % 4 ∧ tag z % 2 = z % 2 := by
    unfold tag
    split <;> omega
  unfold digit
  rw [h]
  simp only [band, form, show tag 0 = 0 by decide, or_true, if_true, add_zero]
  have h4 : tag ((4 + x : ℕ) : ℤ) % 4 = tag (x : ℤ) % 4 := by
    rw [(p _).1, (p _).1]
    omega
  have h2 : tag ((4 + x : ℕ) : ℤ) % 2 = tag (x : ℤ) % 2 := by
    rw [(p _).2, (p _).2]
    omega
  rw [h4, h2]

private def tailDigits (n : ℕ) : ℕ :=
  ∑ x ∈ Finset.range 4, (digit n x).toNat * 10 ^ x

private theorem shift (n : ℕ) : a (n + 4) = tailDigits (n + 4) + a n * 10000 := by
  rw [digits (n+4), show n + 4 + 1 = 4 + (n + 1) by omega,
    Finset.sum_range_add, tailDigits, digits n, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [shiftDigit, pow_add]
  ring

private theorem tail_period (n : ℕ) (hn : 9 ≤ n) : tailDigits (n+2) = tailDigits n := by
  apply Finset.sum_congr rfl
  intro x hx
  have hx' := Finset.mem_range.mp hx
  have ha : (6 : ℤ) ≤ (n : ℤ) - (x : ℤ) := by omega
  have hb : (6 : ℤ) ≤ ((n+2 : ℕ) : ℤ) - (x : ℤ) := by omega
  have h : frontDepth (((n+2 : ℕ) : ℤ) - (x : ℤ)) =
      frontDepth ((n : ℤ) - (x : ℤ)) := by
    unfold frontDepth
    repeat' first | split | omega
  simp only [digit, band, h]

private theorem recurrence (n : ℕ) (hn : 10 < n) :
    (a n : ℤ) = a (n-2) + 10000 * a (n-4) - 10000 * a (n-6) := by
  have h₁ : a n = tailDigits n + a (n-4) * 10000 := by
    simpa only [show n-4+4 = n by omega] using shift (n-4)
  have h₂ : a (n-2) = tailDigits n + a (n-6) * 10000 := by
    have ht := tail_period (n-2) (by omega)
    rw [show n-2+2 = n by omega] at ht
    rw [ht]
    simpa only [show n-6+4 = n-2 by omega] using shift (n-6)
  zify at h₁ h₂
  omega

private def seed : ℕ → ℕ
  | 0 => 1
  | 1 => 11
  | 2 => 110
  | 3 => 1111
  | 4 => 11000
  | 5 => 111110
  | 6 => 1100011
  | 7 => 11111110
  | 8 => 110000011
  | 9 => 1111101110
  | _ => 11000111011

set_option maxRecDepth 4096 in
private theorem initial (n : ℕ) (hn : n ≤ 10) : a n = seed n := by
  interval_cases n <;> rw [digits] <;>
    norm_num [Finset.sum_range_succ, digit, band, tag, frontDepth, form, seed] <;> decide_cbv

private def series : PowerSeries ℤ := PowerSeries.mk fun n => (a n : ℤ)

private theorem shiftedCoeff (n k : ℕ) :
    coeff n (series * X ^ k) = if k ≤ n then (a (n-k) : ℤ) else 0 := by
  rw [coeff_mul_X_pow']
  simp [series, coeff_mk]

set_option maxHeartbeats 2500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a282482_c2.main := by
  refine ⟨recurrence, ?_⟩
  change series * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) *
    (1 + 100 * X ^ 2)) = _
  have h₁ : series * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) *
      (1 + 100 * X ^ 2)) =
      series - series * X^2 - C 10000 * (series * X^4) + C 10000 * (series * X^6) := by
    norm_num [map_ofNat]
    ring
  rw [h₁]
  have h₂ : (1 + 11 * X + 109 * X ^ 2 + 1100 * X ^ 3 + 890 * X ^ 4 - X ^ 5 -
      989 * X ^ 6 + 1000 * X ^ 10 : PowerSeries ℤ) =
      C 1 * X^0 + C 11 * X^1 + C 109 * X^2 + C 1100 * X^3 + C 890 * X^4 -
        C 1 * X^5 - C 989 * X^6 + C 1000 * X^10 := by
    norm_num [map_ofNat]
  rw [h₂]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, coeff_C_mul_X_pow, coeff_C_mul, coeff_X_pow, shiftedCoeff,
    show coeff n series = (a n : ℤ) by exact coeff_mk _ _]
  by_cases hn : 10 < n
  · simp only [if_pos (show 2 ≤ n by omega), if_pos (show 4 ≤ n by omega),
      if_pos (show 6 ≤ n by omega)]
    have hr := recurrence n hn
    split_ifs <;> omega
  · have I (k : ℕ) (hk : k ≤ 10) : (a k : ℤ) = (seed k : ℤ) := by rw [initial k hk]
    rw [I n (by omega), I (n-2) (by omega), I (n-4) (by omega), I (n-6) (by omega)]
    interval_cases n <;> decide_cbv
