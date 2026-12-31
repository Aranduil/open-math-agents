import OMAStatements.S_oeis_a280607_c2

open OMA.S_oeis_a280607_c2

namespace OMA

private def rule (c r l u d : Bool) : Bool :=
  (294 : ℕ).testBit (c.toNat + 2 * (r.toNat + l.toNat + u.toNat + d.toNat))

private abbrev C := cell 294

private theorem step (t : ℕ) (x y : ℤ) :
    C (t+1) x y = rule (C t x y) (C t (x+1) y) (C t (x-1) y)
      (C t x (y+1)) (C t x (y-1)) := rfl

private theorem reflect (t : ℕ) (x y : ℤ) : C t x (-y) = C t x y := by
  induction t generalizing x y with
  | zero => simp [C, cell]
  | succ t ih =>
    rw [step, step, show -y+1 = -(y-1) by omega,
      show -y-1 = -(y+1) by omega, ih x y, ih (x+1) y, ih (x-1) y,
      ih x (y-1), ih x (y+1)]
    simp [rule, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem swap (t : ℕ) (x y : ℤ) : C t x y = C t y x := by
  induction t generalizing x y with
  | zero => simp [C, cell, and_comm]
  | succ t ih =>
    rw [step, step]
    conv_lhs =>
      rw [ih x y, ih (x+1) y, ih (x-1) y, ih x (y+1), ih x (y-1)]
    simp [rule, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem outside (t : ℕ) (x y : ℤ) (h : (t : ℤ) < x+y) :
    C t x y = false := by
  induction t generalizing x y with
  | zero =>
    have hn : ¬ (x = 0 ∧ y = 0) := by omega
    simp [C, cell, hn]
  | succ t ih =>
    rw [step, ih x y (by omega), ih (x+1) y (by omega), ih (x-1) y (by omega),
      ih x (y+1) (by omega), ih x (y-1) (by omega)]
    rfl

private def edge (p : Bool) (x y : ℤ) : Bool :=
  decide ((x = 0 ∧ y = 0) ∨
    (p = false ∧ x = -3 ∧ (y = -1 ∨ y = 1)) ∨
    (p = true ∧ x = -2 ∧ (y = -2 ∨ y = 2)))

private def evolve (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  rule (s x y) (s (x+1) y) (s (x-1) y) (s x (y+1)) (s x (y-1))

private theorem edge_evolve (p : Bool) (x y : ℤ) (hx : -3 ≤ x) (hu : x+y ≤ 0)
    (hd : x-y ≤ 0) : evolve (evolve (edge p)) (x+2) y = edge (!p) x y := by
  have hy : -3 ≤ y ∧ y ≤ 3 := by omega
  have hxx : x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 := by omega
  have hyy : y = -3 ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
  rcases hxx with rfl|rfl|rfl|rfl <;>
    rcases hyy with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases p <;> decide

private theorem shift (t : ℕ) (b x y : ℤ) (s : ℤ → ℤ → Bool)
    (h : ∀ u v, x-1 ≤ u → C t (b+u) v = s u v) :
    C (t+1) (b+x) y = evolve s x y := by
  rw [step, evolve, add_assoc, add_sub_assoc,
    h x y (by omega), h (x+1) y (by omega), h (x-1) y (by omega),
    h x (y+1) (by omega), h x (y-1) (by omega)]

private theorem edge_data (m : ℕ) (x y : ℤ) (hx : -3 ≤ x) :
    C (4+2*m) ((4+2*(m:ℤ))+x) y = edge (decide (m % 2 = 1)) x y := by
  induction m generalizing x y with
  | zero =>
    by_cases hu : x+y ≤ 0
    · by_cases hd : x-y ≤ 0
      · have hxx : x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 := by omega
        have hyy : y = -3 ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
        rcases hxx with rfl|rfl|rfl|rfl <;>
          rcases hyy with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | omega | decide
      · rw [← reflect, outside _ _ _ (by push_cast; omega)]
        symm
        simp only [edge, decide_eq_false_iff_not]
        omega
    · rw [outside _ _ _ (by push_cast; omega)]
      symm
      simp only [edge, decide_eq_false_iff_not]
      omega
  | succ m ih =>
    by_cases hu : x+y ≤ 0
    · by_cases hd : x-y ≤ 0
      · change C (4+2*m+1+1) _ _ = _
        rw [show (4+2*((m+1:ℕ):ℤ))+x = (4+2*(m:ℤ))+(x+2) by push_cast; ring]
        rw [shift _ _ _ _ _ (fun u v h => shift _ _ _ _ _ (fun a b ha => ih a b (by omega))),
          edge_evolve _ _ _ hx hu hd]
        congr 1
        by_cases hm : m % 2 = 1 <;> simp [hm, show ((m+1)%2 = 1) ↔ ¬ m%2 = 1 by omega]
      · rw [← reflect, outside _ _ _ (by push_cast; omega)]
        symm
        simp only [edge, decide_eq_false_iff_not]
        omega
    · rw [outside _ _ _ (by push_cast; omega)]
      symm
      simp only [edge, decide_eq_false_iff_not]
      omega

private theorem stay (t : ℕ) (x y : ℤ) (h : x%2 = y%2)
    (off : ∀ u v : ℤ, u%2 ≠ v%2 → C t u v = false) :
    C (t+1) x y = C t x y := by
  rw [step, off (x+1) y (by omega), off (x-1) y (by omega),
    off x (y+1) (by omega), off x (y-1) (by omega)]
  cases C t x y <;> rfl

private theorem two_off (t : ℕ) (off : ∀ u v : ℤ, u%2 ≠ v%2 → C t u v = false)
    (x y : ℤ) (h : x%2 ≠ y%2) : C (t+1+1) x y = false := by
  rw [step, stay t (x+1) y (by omega) off, stay t (x-1) y (by omega) off,
    stay t x (y+1) (by omega) off, stay t x (y-1) (by omega) off, step, off _ _ h]
  cases C t (x+1) y <;> cases C t (x-1) y <;>
    cases C t x (y+1) <;> cases C t x (y-1) <;> rfl

private theorem along (t : ℕ) (x : ℤ) (off : C t x 0 = false) :
    C (t+1) x 0 = rule false (C t (x+1) 0) (C t (x-1) 0) (C t x 1) (C t x 1) := by
  rw [step, off]
  congr 1
  exact reflect t x 1

private theorem xreflect (t : ℕ) (x y : ℤ) : C t (-x) y = C t x y := by
  rw [swap t (-x) y, reflect, swap t y x]

private theorem line_step (t : ℕ) (ht : 4 ≤ t) (te : (t : ℤ)%2 = 0)
    (off : ∀ u v : ℤ, u%2 ≠ v%2 → C t u v = false)
    (diag : C t 1 1 = true)
    (line : ∀ x : ℤ, 0 ≤ x → C t x 0 = decide (x = 0 ∨ x = t))
    (near : C t ((t:ℤ)-1) 1 = false)
    (x : ℤ) (hx : 0 ≤ x) :
    C (t+1) x 0 = decide (x = 0 ∨ x = (t:ℤ)-1 ∨ x = t ∨ x = (t:ℤ)+1) := by
  by_cases he : x%2 = 0
  · rw [stay _ _ _ (by omega) off, line x hx]
    simp only [show (x = 0 ∨ x = (t:ℤ)-1 ∨ x = t ∨ x = (t:ℤ)+1) ↔ (x = 0 ∨ x = t) by omega]
  · rw [along _ _ (off _ _ (by omega)), line _ (by omega), line _ (by omega)]
    by_cases x1 : x = 1
    · subst x
      simp [diag, show (t:ℤ) ≠ 2 by omega, show (2:ℤ) ≠ t by omega,
        show (1:ℤ) ≠ (t:ℤ)-1 by omega, show (1:ℤ) ≠ t by omega,
        show (1:ℤ) ≠ (t:ℤ)+1 by omega]
      rfl
    by_cases hl : x = (t:ℤ)-1
    · subst x
      rw [near]
      simp [show (t:ℤ)-1+1 = t by omega, show (t:ℤ)-1-1 ≠ 0 by omega,
        show (t:ℤ)-1-1 ≠ t by omega]
      rfl
    by_cases hr : x = (t:ℤ)+1
    · subst x
      rw [outside t _ _ (by omega)]
      simp [show (t:ℤ)+1-1 = t by omega, show (t:ℤ)+1+1 ≠ 0 by omega,
        show (t:ℤ)+1+1 ≠ t by omega]
      rfl
    have f₁ : ¬ (x+1 = 0 ∨ x+1 = (t:ℤ)) := by omega
    have f₂ : ¬ (x-1 = 0 ∨ x-1 = (t:ℤ)) := by omega
    have f₃ : ¬ (x = 0 ∨ x = (t:ℤ)-1 ∨ x = t ∨ x = (t:ℤ)+1) := by omega
    simp only [f₁, f₂, f₃, decide_false]
    cases C t x 1 <;> rfl

private def T (m : ℕ) : ℕ := 4+2*m

private theorem edgeAt (m : ℕ) (u y : ℤ) (h : -3 ≤ u) :
    C (T m) ((T m:ℕ)+u) y = edge (decide (m%2=1)) u y := by
  simpa [T, Nat.cast_add, Nat.cast_mul] using edge_data m u y h

private theorem even_line (m : ℕ) :
    (∀ u v : ℤ, u%2 ≠ v%2 → C (T m) u v = false) ∧
    C (T m) 1 1 = true ∧
    (∀ x : ℤ, 0 ≤ x → C (T m) x 0 = decide (x = 0 ∨ x = T m)) := by
  induction m with
  | zero =>
    have p (u v : ℤ) (h : u%2 ≠ v%2) : C 4 u v = false := by
      have bound (x y : ℤ) (hh : 4 < x+y) : C 4 x y = false := outside 4 x y hh
      by_cases h₁ : u+v ≤ 4
      · by_cases h₂ : u-v ≤ 4
        · by_cases h₃ : -u+v ≤ 4
          · by_cases h₄ : -u-v ≤ 4
            · have ul : -4 ≤ u := by omega
              have uu : u ≤ 4 := by omega
              have vl : -4 ≤ v := by omega
              have vu : v ≤ 4 := by omega
              interval_cases u <;> interval_cases v <;> first | omega | decide
            · rw [← xreflect, ← reflect]
              exact bound _ _ (by omega)
          · rw [← xreflect]
            exact bound _ _ (by omega)
        · rw [← reflect]
          exact bound _ _ (by omega)
      · exact bound _ _ (by omega)
    refine ⟨p, by decide, ?_⟩
    intro x hx
    change C 4 x 0 = decide (x = 0 ∨ x = 4)
    by_cases h : 4 < x
    · rw [outside 4 x 0 (by omega)]
      symm
      simp only [decide_eq_false_iff_not, T]
      omega
    · interval_cases x <;> decide
  | succ m ih =>
    obtain ⟨off, diag, line⟩ := ih
    let t := T m
    change (∀ u v : ℤ, u%2 ≠ v%2 → C (t+1+1) u v = false) ∧
      C (t+1+1) 1 1 = true ∧
      (∀ x : ℤ, 0 ≤ x → C (t+1+1) x 0 = decide (x = 0 ∨ x = (t+1+1:ℕ)))
    have ht : 4 ≤ t := by simp [t, T]
    have te : (t:ℤ)%2 = 0 := by dsimp [t, T]; push_cast; omega
    have near : C t ((t:ℤ)-1) 1 = false := by
      simpa [t, edge, sub_eq_add_neg] using edgeAt m (-1) 1 (by omega)
    have odd := line_step t ht te off diag line near
    have h₁ : C (t+1) 1 0 = false := by
      rw [odd 1 (by omega)]
      exact decide_eq_false (by omega)
    have h₀ : C (t+1) 0 0 = true := by rw [odd 0 (by omega)]; simp
    refine ⟨two_off t off, ?_, ?_⟩
    · rw [step, stay t 1 1 (by decide) off, diag]
      change rule true (C (t+1) 2 1) (C (t+1) 0 1) (C (t+1) 1 2) (C (t+1) 1 0) = true
      rw [swap (t+1) 1 2, swap (t+1) 0 1, h₁]
      cases C (t+1) 2 1 <;> rfl
    · intro x hx
      by_cases hor : x = 0
      · subst x
        rw [step, h₀]
        change rule true (C (t+1) 1 0) (C (t+1) (-1) 0) (C (t+1) 0 1)
          (C (t+1) 0 (-1)) = _
        rw [xreflect (t+1) 1 0, reflect (t+1) 0 1, swap (t+1) 0 1, h₁]
        rfl
      by_cases hb : (t:ℤ) ≤ x
      · have e := edgeAt (m+1) (x-(t+1+1:ℕ)) 0 (by push_cast; omega)
        rw [show ((T (m+1):ℕ):ℤ)+(x-(t+1+1:ℕ)) = x by simp [t, T]; push_cast; ring] at e
        change C (t+1+1) x 0 = _ at e
        rw [e]
        simp [edge, hor, sub_eq_zero]
      by_cases hp : x%2 = 0
      · have hmid : C (t+1) x 0 = false := by
          rw [stay _ _ _ (by omega) off, line x hx]
          exact decide_eq_false (by omega)
        rw [step, hmid]
        change rule false (C (t+1) (x+1) 0) (C (t+1) (x-1) 0)
          (C (t+1) x 1) (C (t+1) x (-1)) = _
        rw [reflect (t+1) x 1, odd (x+1) (by omega), odd (x-1) (by omega)]
        have f₁ : ¬ (x-1 = 0 ∨ x-1 = (t:ℤ)-1 ∨ x-1 = t ∨ x-1 = (t:ℤ)+1) := by omega
        have f₂ : ¬ (x = 0 ∨ x = ((t+1+1:ℕ):ℤ)) := by push_cast; omega
        simp only [f₁, f₂, decide_false]
        by_cases htip : x = (t:ℤ)-2
        · have a₁ : C t (x+1) 1 = false := by
            rw [show x+1 = (t:ℤ)-1 by omega, near]
          have a₂ : C t (x-1) 1 = edge (decide (m%2=1)) (-3) 1 := by
            rw [show x-1 = (t:ℤ)+(-3) by omega]
            exact edgeAt m (-3) 1 (by omega)
          have a₃ : C t x 2 = edge (decide (m%2=1)) (-2) 2 := by
            rw [show x = (t:ℤ)+(-2) by omega]
            exact edgeAt m (-2) 2 (by omega)
          have a₄ : C t x 0 = false := by rw [line x hx]; exact decide_eq_false (by omega)
          rw [step, off x 1 (by omega), a₁, a₂,
            show (1:ℤ)+1 = 2 by decide, show (1:ℤ)-1 = 0 by decide, a₃, a₄]
          have hright : x+1 = (t:ℤ)-1 := by omega
          by_cases hm : m%2=1 <;> simp [hright, edge, hm, rule] <;> decide
        · have f₃ : ¬ (x+1 = 0 ∨ x+1 = (t:ℤ)-1 ∨ x+1 = t ∨ x+1 = (t:ℤ)+1) := by omega
          simp only [f₃, decide_false]
          cases C (t+1) x 1 <;> rfl
      · rw [two_off t off x 0 (by omega)]
        symm
        exact decide_eq_false (by push_cast; omega)

private theorem digits (n k : ℕ) (hn : 3 < n) :
    C n (k:ℤ) 0 = decide (k = 0 ∨ k = n ∨
      (n%2 = 1 ∧ (k = n-1 ∨ k = n-2))) := by
  by_cases hp : n%2 = 0
  · obtain ⟨m, hm⟩ : ∃ m, n = T m := ⟨(n-4)/2, by unfold T; omega⟩
    rw [hm, (even_line m).2.2 _ (by omega)]
    simp only [show (k = 0 ∨ k = T m ∨ (T m%2 = 1 ∧ (k = T m-1 ∨ k = T m-2))) ↔
      ((k:ℤ) = 0 ∨ (k:ℤ) = T m) by omega]
  · obtain ⟨m, hm⟩ : ∃ m, n = T m+1 := ⟨(n-5)/2, by unfold T; omega⟩
    have ht : 4 ≤ T m := by simp [T]
    have te : ((T m:ℕ):ℤ)%2 = 0 := by unfold T; push_cast; omega
    have near : C (T m) ((T m:ℕ)- (1:ℤ)) 1 = false := by
      simpa [edge, sub_eq_add_neg] using edgeAt m (-1) 1 (by omega)
    obtain ⟨off, diag, line⟩ := even_line m
    rw [hm, line_step _ ht te off diag line near _ (by omega)]
    simp only [show (k = 0 ∨ k = T m+1 ∨ ((T m+1)%2 = 1 ∧
      (k = T m+1-1 ∨ k = T m+1-2))) ↔
      ((k:ℤ) = 0 ∨ (k:ℤ) = (T m:ℕ)-1 ∨ (k:ℤ) = T m ∨ (k:ℤ) = (T m:ℕ)+1) by
        omega]

private theorem digit_sum (n : ℕ) (hn : 3 < n) :
    a n = 10^n + 1 + (if n%2 = 1 then 10 else 0) + (if n%2 = 1 then 100 else 0) := by
  unfold a
  calc
    _ = ∑ k ∈ Finset.range (n+1),
        ((if k = 0 then (10:ℤ)^n else 0) + (if k = n then 1 else 0) +
        (if k = n-1 then if n%2 = 1 then 10 else 0 else 0) +
        (if k = n-2 then if n%2 = 1 then 100 else 0 else 0)) := by
      apply Finset.sum_congr rfl
      intro k hk
      change (if C n (k:ℤ) 0 = true then (10:ℤ)^(n-k) else 0) = _
      rw [digits n k hn]
      by_cases hp : n%2 = 1 <;> simp only [hp, if_true, if_false, true_and, false_and, or_false,
        decide_eq_true_eq]
      all_goals
        split_ifs <;> first
        | omega
        | rw [show n-k = n by omega]; simp
        | rw [show n-k = 0 by omega]; rfl
        | rw [show n-k = 1 by omega]; rfl
        | rw [show n-k = 2 by omega]; rfl
    _ = _ := by
      simp [Finset.sum_add_distrib, show n-1 < n+1 by omega, show n-2 < n+1 by omega]

private theorem closed (n : ℕ) (hn : 3 < n) : (a n : ℚ) = 56 - 55 * (-1)^n + 10^n := by
  have hs : (-1:ℚ)^n = (-1:ℚ)^(n%2) := by
    conv_lhs => rw [show n = 2*(n/2)+n%2 by omega, pow_add, pow_mul]
    norm_num
  rw [digit_sum n hn, hs]
  have hp : n%2 = 0 ∨ n%2 = 1 := by omega
  rcases hp with hp|hp <;> simp [hp] <;> ring

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a280607_c2.main := by
  refine ⟨closed, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k+3 := ⟨n-3, by omega⟩
  rw [show k+3-1 = k+2 by omega, show k+3-2 = k+1 by omega, show k+3-3 = k by omega,
    closed (k+3) (by omega), closed (k+2) (by omega), closed (k+1) (by omega),
    closed k (by omega)]
  simp only [pow_add]
  ring
