import OMAStatements.S_perrin_padovan_perfect_powers
-- Credit: @Qwert-ly

/-!
# Perrin and Padovan powers

We exclude every Perrin power for which index and exponent share a factor.
Trace congruences constrain all proper divisors with odd cofactor. Forward
dyadic lifting and certified finite sieves further restrict both sequences.
The four remaining hypotheses are stated near the end of the file.

The Perrin gap proof uses only integer recurrences.
The reverse zero argument follows the dyadic idea of @micmor624 in R1.
The multiple-index problem suggested by @perturbedmuffin is handled by
bounds for consecutive ratios, so there is no upper bound on the exponent.
-/

namespace OMA.R_perrin_padovan_perfect_powers_R2

open OMA.S_perrin_padovan_perfect_powers

/-! Reverse Perrin terms.  The shift by 28 is the identity modulo 8.
On doubling the shift the first nonzero binary digit moves up one place. -/

theorem reverseFourteen (f : ℕ → ℤ) (hf : ∀ t, f (t+3) = f t - f (t+2))
    (t : ℕ) : f (t+14) = -3*f t + 4*f (t+1) := by
  have seven : ∀ i, f (i+7) = -f i + 2*f (i+2) := by
    intro i
    have a : f (i+4) = f (i+1) - f (i+3) := hf (i+1)
    have b : f (i+5) = f (i+2) - f (i+4) := hf (i+2)
    have c : f (i+6) = f (i+3) - f (i+5) := hf (i+3)
    have d : f (i+7) = f (i+4) - f (i+6) := hf (i+4)
    have := hf i
    omega
  have a : f (t+14) = -f (t+7) + 2*f (t+9) := seven (t+7)
  have b : f (t+9) = -f (t+2) + 2*f (t+4) := seven (t+2)
  have c : f (t+4) = f (t+1) - f (t+3) := hf (t+1)
  have := hf t
  have := seven t
  omega

theorem reverseSeed (f : ℕ → ℤ) (hf : ∀ t, f (t+3) = f t - f (t+2)) :
    ∃ g : ℕ → ℤ, (∀ t, g (t+3) = g t - g (t+2)) ∧
      (∀ t, f (t+28) = f t + 4*2*g t) ∧
      (f 0 = 0 → f 1 = 3 → f 2 = -1 → ∃ b : ℤ, g 0 = 1+2*b) := by
  have fourteen := reverseFourteen f hf
  refine ⟨fun t => f t - 3*f (t+1) + 2*f (t+2), ?_, ?_, ?_⟩
  · intro t
    have a := hf t
    have b := hf (t+1)
    have c := hf (t+2)
    dsimp
    simp only [Nat.add_assoc, Nat.reduceAdd] at b c ⊢
    omega
  · intro t
    have a : f (t+28) = -3*f (t+14) + 4*f (t+15) := fourteen (t+14)
    have b : f (t+15) = -3*f (t+1) + 4*f (t+2) := fourteen (t+1)
    have := fourteen t
    dsimp
    omega
  · intro e₀ e₁ e₂
    exact ⟨-6, by dsimp; omega⟩

theorem doubleStep (s : ℕ) (d : ℤ)
    (step : ∀ f : ℕ → ℤ, (∀ t, f (t+3) = f t - f (t+2)) →
      ∃ g : ℕ → ℤ, (∀ t, g (t+3) = g t - g (t+2)) ∧
        (∀ t, f (t+s) = f t + 4*d*g t) ∧
        (f 0 = 0 → f 1 = 3 → f 2 = -1 → ∃ b : ℤ, g 0 = 1+2*b)) :
    ∀ f : ℕ → ℤ, (∀ t, f (t+3) = f t - f (t+2)) →
      ∃ g : ℕ → ℤ, (∀ t, g (t+3) = g t - g (t+2)) ∧
        (∀ t, f (t+2*s) = f t + 4*(2*d)*g t) ∧
        (f 0 = 0 → f 1 = 3 → f 2 = -1 → ∃ b : ℤ, g 0 = 1+2*b) := by
  intro f hf
  obtain ⟨g,hg,eg,og⟩ := step f hf
  obtain ⟨h,hh,eh,_⟩ := step g hg
  refine ⟨fun t => g t + 2*d*h t, ?_, ?_, ?_⟩
  · intro t
    dsimp
    rw [hg, hh]
    ring
  · intro t
    dsimp
    rw [show t+2*s = t+s+s by omega, eg (t+s), eg t, eh t]
    ring
  · intro e₀ e₁ e₂
    obtain ⟨b,hb⟩ := og e₀ e₁ e₂
    exact ⟨b+d*h 0, by dsimp; rw [hb]; ring⟩

theorem shiftMultiple (f g : ℕ → ℤ) (s : ℕ) (d : ℤ)
    (h : ∀ t, f (t+s) = f t + 4*d*g t) (r j : ℕ) :
    ∃ b : ℤ, f (r+s*j) = f r + 4*d*b := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b + g (r+s*j), ?_⟩
    rw [Nat.mul_succ, ← Nat.add_assoc, h, hb]
    ring

theorem descendZero (f : ℕ → ℤ) (hf : ∀ t, f (t+3) = f t - f (t+2))
    (e₀ : f 0 = 0) (e₁ : f 1 = 3) (e₂ : f 2 = -1)
    (k s : ℕ) (d : ℤ) (hd : 0 < d) (he : f (s*k) = 0)
    (step : ∀ F : ℕ → ℤ, (∀ t, F (t+3) = F t - F (t+2)) →
      ∃ g : ℕ → ℤ, (∀ t, g (t+3) = g t - g (t+2)) ∧
        (∀ t, F (t+s) = F t + 4*d*g t) ∧
        (F 0 = 0 → F 1 = 3 → F 2 = -1 → ∃ b : ℤ, g 0 = 1+2*b)) : k = 0 := by
  induction k using Nat.strong_induction_on generalizing s d with
  | h k ih =>
    by_cases hz : k = 0
    · exact hz
    obtain ⟨g,hg,eg,og⟩ := step f hf
    obtain ⟨v,_,ev,_⟩ := step g hg
    obtain ⟨u,hu⟩ := og e₀ e₁ e₂
    have val : ∀ j : ℕ, ∃ b : ℤ, f (s*j) = 4*d*(j+2*b) := by
      intro j
      induction j with
      | zero => exact ⟨0, by simp [e₀]⟩
      | succ j hj =>
        obtain ⟨b,hb⟩ := hj
        obtain ⟨w,hw⟩ := shiftMultiple g v s d ev 0 j
        rw [Nat.zero_add, hu] at hw
        refine ⟨b+u+2*d*w, ?_⟩
        rw [Nat.mul_succ, eg, hb, hw, Nat.cast_succ]
        ring
    obtain ⟨b,hb⟩ := val k
    have hk : (k : ℤ) + 2*b = 0 :=
      (mul_eq_zero.mp (hb.symm.trans he)).resolve_left (by positivity)
    have eq : k = 2*(k/2) := by omega
    have h' : f (2*s*(k/2)) = 0 := by
      rw [mul_comm 2 s, mul_assoc, ← eq]
      exact he
    have := ih (k/2) (Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide))
      (2*s) (2*d) (by positivity) h' (doubleStep s d step)
    omega

/-- The negative-index Perrin sequence exists and never vanishes.
The last clause provides the five initial estimates for the size induction. -/
theorem reversePerrin :
    ∃ q : ℕ → ℤ, (∀ t, q (t+3) = q t - q (t+2)) ∧
      q 0 = 3 ∧ q 1 = -1 ∧ q 2 = 1 ∧ (∀ t, q t ≠ 0) ∧
      ∀ i : Fin 5, 3*(|q (11+i.val)|+1) ≤ (perrin (11+i.val) : ℤ) := by
  let v := Nat.rec (motive := fun _ => ℤ × ℤ × ℤ) (0,3,-1)
    (fun _ x => (x.2.1,x.2.2,x.1-x.2.2))
  let f := fun i => (v i).1
  have hf : ∀ t, f (t+3) = f t - f (t+2) := fun _ => rfl
  refine ⟨fun i => f (i+1), fun i => hf (i+1), rfl, rfl, by dsimp only [f, v]; decide, ?_, ?_⟩
  · intro t ht
    change f (t+1) = 0 at ht
    have init : ∀ i : Fin 28, f i.val % 8 = 0 → i.val = 0 := by
      dsimp only [f, v]
      decide
    obtain ⟨g,_,eg,_⟩ := reverseSeed f hf
    obtain ⟨b,hb⟩ := shiftMultiple f g 28 2 eg ((t+1)%28) ((t+1)/28)
    rw [Nat.mod_add_div, ht] at hb
    have hr := init ⟨(t+1)%28, by omega⟩ (by dsimp; omega)
    have eq : 28*((t+1)/28) = t+1 := by dsimp at hr; omega
    have := descendZero f hf rfl rfl rfl ((t+1)/28) 28 2 (by decide)
      (by rw [eq, ht]) reverseSeed
    omega
  · dsimp only [f, v]
    decide

/-! Integer trace identities.  The bilinear expression below is unchanged
when a shift is transferred from the first argument to the second.  It makes
the defect at every fixed offset satisfy the reverse recurrence. -/

section Trace

variable (r : ℕ → ℤ) (hr : ∀ i, r (i+3) = r (i+1) + r i)
  (r₀ : r 0 = 3) (r₁ : r 1 = 0) (r₂ : r 2 = 2)

include hr r₀ r₁ r₂ in
theorem transfer (m n : ℕ) :
    r m * r (n+1) + r (m+1) * r n + r (m+1) * r (n+1) + r (m+2) * r (n+2) =
    2*r (m+n+2) + 3*r (m+n+1) := by
  induction m generalizing n with
  | zero => simp only [Nat.zero_add, r₀, r₁, r₂]; ring
  | succ m ih =>
    have h := ih (n+1)
    rw [show m.succ+n = m+(n+1) by omega]
    simp only [Nat.add_assoc, Nat.reduceAdd] at h ⊢
    rw [hr n] at h
    rw [hr m]
    linear_combination h

include hr in
theorem shiftSix (i : ℕ) : r (i+6) + r (i+4) - r i = 2*r (i+2) + 3*r (i+1) := by
  have a := hr i
  have b : r (i+4) = r (i+2) + r (i+1) := hr (i+1)
  have c : r (i+6) = r (i+4) + r (i+3) := hr (i+3)
  omega

include hr r₀ r₁ r₂ in
theorem reverseDefect :
    ∃ d : ℕ → ℕ → ℤ, (∀ m t, d m t = r m * r (m+t) - r (m+(m+t))) ∧
      ∀ m t, d (m+3) t = d m t - d (m+2) t := by
  refine ⟨fun m t => r m * r (m+t) - r (m+(m+t)), fun _ _ => rfl, ?_⟩
  intro m t
  dsimp only
  rw [show m+3+(m+3+t) = m+(m+t)+6 by omega,
      show m+2+(m+2+t) = m+(m+t)+4 by omega,
      show m+3+t = m+t+3 by omega, show m+2+t = m+t+2 by omega,
      hr m, hr (m+t)]
  linear_combination transfer r hr r₀ r₁ r₂ m (m+t) - shiftSix r hr (m+(m+t))

include hr r₀ r₁ r₂ in
theorem traceLaws (q : ℕ → ℤ) (hq : ∀ i, q (i+3) = q i - q (i+2))
    (q₀ : q 0 = 3) (q₁ : q 1 = -1) (q₂ : q 2 = 1) :
    (∀ m, r (2*m) = r m ^ 2 - 2*q m) ∧
    (∀ m t, r (3*m+t) = r m * r (2*m+t) - q m * r (m+t) + r t) := by
  obtain ⟨d,hd,step⟩ := reverseDefect r hr r₀ r₁ r₂
  have diag : ∀ m, d m 0 = 2*q m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      match m with
      | 0 => rw [hd, q₀, r₀]; decide
      | 1 => rw [hd, q₁]; norm_num [r₁,r₂]
      | 2 =>
        have e : r 4 = r 2 + r 1 := hr 1
        rw [hd, q₂]
        norm_num [e, r₁, r₂]
      | m+3 => rw [step, ih m (by omega), ih (m+2) (by omega), hq]; ring
  have moving : ∀ m t, d m (m+t) = q m * r (m+t) - r t := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro t
      match m with
      | 0 => rw [hd]; simp only [Nat.zero_add, q₀, r₀]
      | 1 =>
        rw [hd, q₁, r₁, show 1+(1+(1+t)) = t+3 by omega,
          show 1+t = t+1 by omega, hr t]
        ring
      | 2 =>
        have e : r (t+4) = r (t+2) + r (t+1) := hr (t+1)
        have f : r (t+6) = r (t+4) + r (t+3) := hr (t+3)
        rw [hd, q₂, r₂, show 2+(2+(2+t)) = t+6 by omega, show 2+(2+t) = t+4 by omega,
          show 2+t = t+2 by omega, f, e, hr t]
        ring
      | m+3 =>
        have a := ih m (by omega) (t+3)
        have b := ih (m+2) (by omega) (t+1)
        rw [show m+(t+3) = m+3+t by omega] at a
        rw [show m+2+(t+1) = m+3+t by omega] at b
        rw [step, a, b, hq, hr t]
        ring
  constructor
  · intro m
    have e := diag m
    rw [hd, Nat.add_zero] at e
    rw [two_mul, sq]
    omega
  · intro m t
    have e := moving m t
    rw [hd, show m+(m+(m+t)) = 3*m+t by omega, show m+(m+t) = 2*m+t by omega] at e
    omega

end Trace

/-! Growth estimates and the gap between consecutive powers. -/

theorem perrinStep (n : ℕ) :
    (perrin (n+3) : ℤ) = (perrin (n+1) : ℤ) + perrin n := by
  rw [perrin, Nat.cast_add]

theorem perrinIncr (n : ℕ) (hn : 4 ≤ n) : (perrin n : ℤ) ≤ perrin (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 7
    · interval_cases n <;> decide
    obtain ⟨i,rfl⟩ : ∃ i, n = i+3 := ⟨n-3, by omega⟩
    have a := ih i (by omega) (by omega)
    have b := ih (i+1) (by omega) (by omega)
    have c := perrinStep i
    have d := perrinStep (i+1)
    simp only [Nat.add_assoc, Nat.reduceAdd] at b d ⊢
    omega

theorem smallReverse (q : ℕ → ℤ) (hq : ∀ i, q (i+3) = q i - q (i+2))
    (init : ∀ i : Fin 5, 3*(|q (11+i.val)|+1) ≤ (perrin (11+i.val) : ℤ))
    (m : ℕ) (hm : 11 ≤ m) : 3*(|q m|+1) ≤ (perrin m : ℤ) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m < 16
    · have a := init ⟨m-11, by omega⟩
      simpa only [Nat.add_sub_of_le hm] using a
    obtain ⟨t,rfl⟩ : ∃ t, m = t+5 := ⟨m-5, by omega⟩
    have a := ih t (by omega) (by omega)
    have b := ih (t+1) (by omega) (by omega)
    have rev : q (t+5) = q t - q (t+1) := by
      have e := hq t
      have f := hq (t+1)
      have g := hq (t+2)
      simp only [Nat.add_assoc, Nat.reduceAdd] at f g
      omega
    rw [rev]
    have c : |q t - q (t+1)| ≤ |q t| + |q (t+1)| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (q t) (-q (t+1))
    have d := perrinStep t
    have e := perrinStep (t+2)
    simp only [Nat.add_assoc, Nat.reduceAdd] at e
    omega

/-- A lower bound for every shift by m, including shifts of the exceptional
initial terms. -/
theorem perrinGrowth (m : ℕ) (hm : 4 ≤ m) (w : ℤ)
    (_hw : 0 ≤ w) (h : 3*w ≤ (perrin m : ℤ)) (t : ℕ) :
    w * (perrin t : ℤ) ≤ perrin (m+t) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    match t with
    | 0 =>
      rw [show (perrin 0 : ℤ) = 3 by decide, mul_comm]
      exact h
    | 1 =>
      rw [show (perrin 1 : ℤ) = 0 by decide, mul_zero]
      exact Int.natCast_nonneg _
    | 2 =>
      have a := perrinIncr m hm
      have b := perrinIncr (m+1) (by omega)
      rw [show (perrin 2 : ℤ) = 2 by decide]
      simp only [Nat.add_assoc, Nat.reduceAdd] at b
      omega
    | t+3 =>
      rw [← Nat.add_assoc m t 3, perrinStep, perrinStep, mul_add]
      exact add_le_add (ih (t+1) (by omega)) (ih t (by omega))

theorem chooseGap (x q : ℤ) (hne : q ≠ 0) (h : 3*(|q|+1) ≤ x) :
    ∃ a : ℤ, 1 ≤ a ∧ a ≤ x ∧ x ≤ a+1 ∧ a^2 < x^2 - 2*q ∧ x^2 - 2*q < (a+1)^2 ∧
      ∀ A B C : ℤ, 0 ≤ C → (|q|+1)*C ≤ B → (|q|+1)*B ≤ A →
        a*A + B ≤ x*A - q*B + C ∧ 2*(x*A - q*B + C) + B ≤ 2*((a+1)*A) := by
  have cmp : ∀ B C : ℤ, 0 ≤ C → (|q|+1)*C ≤ B → 2*C ≤ B := by
    intro B C hc hbc
    have hq : 0 < |q| := abs_pos.mpr hne
    exact (mul_le_mul_of_nonneg_right (show 2 ≤ |q|+1 by omega) hc).trans hbc
  rcases lt_or_gt_of_ne hne with hn|hp
  · rw [abs_of_neg hn] at h
    refine ⟨x, by omega, le_rfl, by omega, by linarith, by linarith, ?_⟩
    intro A B C hc hbc hab
    have cb := cmp B C hc hbc
    have qb := mul_le_mul_of_nonneg_right (show q ≤ -1 by omega) (show 0 ≤ B by omega)
    rw [abs_of_neg hn] at hab
    constructor <;> linarith only [cb,qb,hc,hab]
  · rw [abs_of_pos hp] at h
    refine ⟨x-1, by omega, by omega, by omega, by linarith, by linarith, ?_⟩
    intro A B C hc hbc hab
    have cb := cmp B C hc hbc
    have qb := mul_le_mul_of_nonneg_right (show 1 ≤ q by omega) (show 0 ≤ B by omega)
    rw [abs_of_pos hp] at hab
    constructor <;> linarith only [cb,qb,hc,hab]

theorem propagateGap (u : ℕ → ℕ) (m j : ℕ) (a : ℤ) (ha : 1 ≤ a)
    (seed : a^j < (u (j*m) : ℤ) ∧ (u (j*m) : ℤ) < (a+1)^j)
    (step : ∀ n, j*m ≤ n →
      a*(u n : ℤ) ≤ u (n+m) ∧ (u (n+m) : ℤ) ≤ (a+1)*u n)
    (k : ℕ) (hk : j ≤ k) :
    a^k < (u (k*m) : ℤ) ∧ (u (k*m) : ℤ) < (a+1)^k := by
  induction k, hk using Nat.le_induction with
  | base => exact seed
  | succ k hk ih =>
    obtain ⟨lo,hi⟩ := step (k*m) (Nat.mul_le_mul_right m hk)
    rw [Nat.succ_mul, pow_succ', pow_succ']
    exact ⟨(mul_lt_mul_of_pos_left ih.1 (by omega : 0 < a)).trans_le lo,
      hi.trans_lt (mul_lt_mul_of_pos_left ih.2 (by omega : 0 < a+1))⟩

theorem largeEstimates (m : ℕ) (hm : 11 ≤ m) :
    ∃ a : ℤ, 1 ≤ a ∧ a ≤ perrin m ∧ (perrin m : ℤ) ≤ a+1 ∧
      (a^2 < (perrin (2*m) : ℤ) ∧ (perrin (2*m) : ℤ) < (a+1)^2) ∧
      ∀ t, a*(perrin (2*m+t) : ℤ) + perrin (m+t) ≤ perrin (3*m+t) ∧
        2*(perrin (3*m+t) : ℤ) + perrin (m+t) ≤ 2*((a+1)*perrin (2*m+t)) := by
  obtain ⟨q,hq,q₀,q₁,q₂,nz,initial⟩ := reversePerrin
  obtain ⟨doubling,shift⟩ := traceLaws (fun i => (perrin i : ℤ)) perrinStep
    (by decide) (by decide) (by decide) q hq q₀ q₁ q₂
  have h := smallReverse q hq initial m hm
  have bound := perrinGrowth m (by omega) (|q m|+1) (by positivity) h
  obtain ⟨a,ha,ax,xa,lo,hi,step⟩ := chooseGap _ _ (nz m) h
  refine ⟨a,ha,ax,xa,?_,?_⟩
  · rw [doubling]
    exact ⟨lo,hi⟩
  · intro t
    have aux := bound (m+t)
    rw [show m+(m+t) = 2*m+t by omega] at aux
    rw [shift]
    exact step _ _ _ (Int.natCast_nonneg (perrin t)) (bound t) aux

theorem largeGap (m : ℕ) (hm : 11 ≤ m) :
    ∃ a : ℤ, 1 ≤ a ∧ ∀ k : ℕ, 2 ≤ k →
      a^k < (perrin (k*m) : ℤ) ∧ (perrin (k*m) : ℤ) < (a+1)^k := by
  obtain ⟨a,ha,_,_,seed,step⟩ := largeEstimates m hm
  refine ⟨a,ha,propagateGap perrin m 2 a ha seed ?_⟩
  intro n hn
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2*m+t+m = 3*m+t by omega]
  have := step t
  omega

theorem extendRatios (u : ℕ → ℕ)
    (hu : ∀ t, (u (t+3) : ℤ) = (u (t+1) : ℤ) + u t) (b m : ℕ) (a : ℤ)
    (init : ∀ i : Fin 3, a*(u (b+i.val) : ℤ) ≤ u (b+i.val+m) ∧
      (u (b+i.val+m) : ℤ) ≤ (a+1)*u (b+i.val)) :
    ∀ n, b ≤ n → a*(u n : ℤ) ≤ u (n+m) ∧
      (u (n+m) : ℤ) ≤ (a+1)*u n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < b+3
    · have e := init ⟨n-b, by omega⟩
      simpa only [Nat.add_sub_of_le hn] using e
    obtain ⟨t,rfl⟩ : ∃ t, n = t+3 := ⟨n-3, by omega⟩
    obtain ⟨p,q⟩ := ih (t+1) (by omega) (by omega)
    obtain ⟨r,s⟩ := ih t (by omega) (by omega)
    rw [show t+3+m = t+m+3 by omega, hu t, hu (t+m),
      show t+m+1 = t+1+m by omega, mul_add, mul_add]
    exact ⟨add_le_add p r, add_le_add q s⟩

theorem smallGapData (m : ℕ) (h₁ : 2 ≤ m) (h₂ : m ≤ 10) :
    ∃ a : ℤ, 1 ≤ a ∧
      (a^2 < (perrin (2*m) : ℤ) ∧ (perrin (2*m) : ℤ) < (a+1)^2) ∧
      (a^3 < (perrin (3*m) : ℤ) ∧ (perrin (3*m) : ℤ) < (a+1)^3) ∧
      ∀ i : Fin 3, a*(perrin (3*m+i.val) : ℤ) ≤ perrin (3*m+i.val+m) ∧
        (perrin (3*m+i.val+m) : ℤ) ≤ (a+1)*perrin (3*m+i.val) := by
  interval_cases m
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨12, by decide⟩
  · exact ⟨16, by decide⟩

/-- For each step m at least two, one pair of consecutive integers works
simultaneously for all exponents. -/
theorem perrinGap (m : ℕ) (hm : 2 ≤ m) :
    ∃ a : ℤ, 1 ≤ a ∧ ∀ k : ℕ, 2 ≤ k →
      a^k < (perrin (k*m) : ℤ) ∧ (perrin (k*m) : ℤ) < (a+1)^k := by
  by_cases h : 11 ≤ m
  · exact largeGap m h
  obtain ⟨a,ha,sqBound,cbBound,initial⟩ := smallGapData m hm (by omega)
  refine ⟨a,ha,?_⟩
  intro k hk
  rcases hk.eq_or_lt with e|h'
  · subst k
    exact sqBound
  · exact propagateGap perrin m 3 a ha cbBound (extendRatios perrin perrinStep (3*m) m a initial) k h'

theorem perrinUpper (n : ℕ) (hn : 1 ≤ n) : perrin n < 2^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 3
    · interval_cases n <;> decide
    obtain ⟨i,rfl⟩ : ∃ i, n = i+3 := ⟨n-3, by omega⟩
    have a := ih i (by omega) (by omega)
    have b := ih (i+1) (by omega) (by omega)
    rw [perrin, pow_add]
    rw [pow_succ] at b
    omega

theorem gapNe (a : ℤ) (y k u : ℕ) (ha : 1 ≤ a)
    (h : a^k < (u : ℤ) ∧ (u : ℤ) < (a+1)^k) : u ≠ y^k := by
  intro e
  rw [e, Nat.cast_pow] at h
  by_cases hy : (y : ℤ) ≤ a
  · exact h.1.not_ge (pow_le_pow_left₀ (Int.natCast_nonneg y) hy k)
  · exact h.2.not_ge (pow_le_pow_left₀ (by omega : 0 ≤ a+1) (by omega : a+1 ≤ y) k)

/-- Full exclusion at multiples of the exponent, including m = 0 and 1. -/
theorem noMultiplePower (m y k : ℕ) (hy : 2 ≤ y) (hk : 2 ≤ k) :
    perrin (k*m) ≠ y^k := by
  by_cases h : 2 ≤ m
  · obtain ⟨a,ha,g⟩ := perrinGap m h
    exact gapNe a y k _ ha (g k hk)
  have hm : m ≤ 1 := by omega
  interval_cases m
  · have h₁ := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk
    have h₂ := Nat.pow_le_pow_left hy k
    rw [Nat.mul_zero, perrin]
    omega
  · rw [Nat.mul_one]
    exact (lt_of_lt_of_le (perrinUpper k (by omega)) (Nat.pow_le_pow_left hy k)).ne

theorem noEvenIndexSquare (m y : ℕ) : perrin (2*m) ≠ y^2 := by
  by_cases h : 2 ≤ m
  · obtain ⟨a,ha,g⟩ := perrinGap m h
    exact gapNe a y 2 _ ha (g 2 le_rfl)
  have hm : m ≤ 1 := by omega
  interval_cases m <;> exact gapNe 1 y 2 _ le_rfl (by decide)

/-- A perfect power in the Perrin sequence must have index coprime to its
exponent.  Neither the base nor the exponent has an upper bound. -/
theorem perrinCoprime (n y k : ℕ) (hy : 2 ≤ y) (hk : 2 ≤ k)
    (e : perrin n = y^k) : n.Coprime k := by
  by_contra h
  have hd : 2 ≤ n.gcd k := by
    have h₀ := Nat.gcd_pos_of_pos_right n (show 0 < k by omega)
    change n.gcd k ≠ 1 at h
    omega
  obtain ⟨m,hm⟩ := Nat.gcd_dvd_left n k
  obtain ⟨t,ht⟩ := Nat.gcd_dvd_right n k
  have hp : 1 ≤ t := by
    by_contra! h'
    rw [show t = 0 by omega, mul_zero] at ht
    omega
  have hb : 2 ≤ y^t := hy.trans (by
    simpa using (Nat.pow_le_pow_right (show 0 < y by omega) hp))
  apply noMultiplePower m (y^t) (n.gcd k) hb hd
  rw [← hm, e, ← pow_mul, Nat.mul_comm t, ← ht]

theorem noCommonFactorPower (n y k : ℕ) (hy : 2 ≤ y) (hk : 2 ≤ k)
    (hg : 1 < n.gcd k) : perrin n ≠ y^k := by
  intro e
  exact hg.ne' (perrinCoprime n y k hy hk e)

/-! The second sequence.  For short steps the Padovan subsequences
are in fixed gaps from the seventeenth power on.  For longer steps
we use the extra summand in the lower Perrin ratio estimate. -/

theorem padovanStep (n : ℕ) :
    (padovan (n+3) : ℤ) = (padovan (n+1) : ℤ) + padovan n := by
  rw [padovan, Nat.cast_add]

theorem compareSequences (n : ℕ) (hn : 6 ≤ n) :
    2*(perrin n : ℤ) < 3*padovan n ∧ (padovan n : ℤ) < perrin n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 8
    · interval_cases n <;> decide
    obtain ⟨t,rfl⟩ : ∃ t, n = t+3 := ⟨n-3, by omega⟩
    have a := ih t (by omega) (by omega)
    have b := ih (t+1) (by omega) (by omega)
    rw [perrinStep, padovanStep]
    omega

theorem shortPadovanData (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 10) :
    ∃ a : ℤ, 1 ≤ a ∧
      (a^17 < (padovan (17*m) : ℤ) ∧ (padovan (17*m) : ℤ) < (a+1)^17) ∧
      ∀ i : Fin 3, a*(padovan (10+i.val) : ℤ) ≤ padovan (10+i.val+m) ∧
        (padovan (10+i.val+m) : ℤ) ≤ (a+1)*padovan (10+i.val) := by
  interval_cases m
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨2, by decide +kernel⟩
  · exact ⟨3, by decide +kernel⟩
  · exact ⟨4, by decide +kernel⟩
  · exact ⟨5, by decide +kernel⟩
  · exact ⟨7, by decide +kernel⟩
  · exact ⟨9, by decide +kernel⟩
  · exact ⟨12, by decide +kernel⟩
  · exact ⟨16, by decide +kernel⟩

theorem shortPadovan (m y k : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 10) (hk : 17 ≤ k) :
    padovan (k*m) ≠ y^k := by
  obtain ⟨a,ha,hb,hc⟩ := shortPadovanData m hm hm'
  have h := extendRatios padovan padovanStep 10 m a hc
  exact gapNe a y k _ ha (propagateGap padovan m 17 a ha hb
    (fun n hn => h n (by omega)) k hk)

/-- The lower comparison accumulates a positive contribution at every step. -/
theorem accumulatedGain (u : ℕ → ℤ) (a : ℤ) (ha : 1 ≤ a)
    (h₁ : a ≤ u 1) (h₂ : a^2 < u 2)
    (step : ∀ j, a*u (j+2) + u (j+1) ≤ u (j+3)) :
    ∀ j : ℕ, a^(j+2) + ((j:ℤ)+1)*a^j ≤ u (j+2) := by
  have pos : 0 < a := by omega
  have aux : ∀ j : ℕ, a^(j+1) ≤ u (j+1) ∧
      a^(j+2) + ((j:ℤ)+1)*a^j ≤ u (j+2) := by
    intro j
    induction j with
    | zero => norm_num; omega
    | succ j ih =>
      have a₀ : 0 ≤ ((j:ℤ)+1)*a^j := by positivity
      constructor
      · exact le_trans (le_add_of_nonneg_right a₀) ih.2
      · calc
          _ = a * (a^(j+2) + ((j:ℤ)+1)*a^j) + a^(j+1) := by
            rw [Nat.cast_succ, show j.succ+2 = j+2+1 by omega]
            simp only [pow_succ]
            ring
          _ ≤ a*u (j+2) + u (j+1) :=
            add_le_add (mul_le_mul_of_nonneg_left ih.2 pos.le) ih.1
          _ ≤ u (j+3) := step j
  exact fun j => (aux j).2

/-- If the Padovan index is a multiple of the exponent, the base cannot be
above the lower endpoint of the Perrin gap.  The gain also bounds the exponent. -/
theorem longPadovanBound (m y k : ℕ) (hm : 11 ≤ m) (hy : 2 ≤ y) (hk : 2 ≤ k)
    (e : padovan (k*m) = y^k) :
    2*(k-1) < y^2 ∧ (y+1 < perrin m → 2*k < y) := by
  obtain ⟨a,ha,ax,xa,seed,step⟩ := largeEstimates m hm
  have gap := propagateGap perrin m 2 a ha seed (by
    intro n hn
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 2*m+t+m = 3*m+t by omega]
    have := step t
    omega) k hk
  have hn : 6 ≤ k*m := (by decide : 6 ≤ 2*11).trans (Nat.mul_le_mul hk hm)
  obtain ⟨lo,hi⟩ := compareSequences (k*m) hn
  rw [e, Nat.cast_pow] at lo hi
  have ya : (y:ℤ) ≤ a := by
    by_contra! h
    have h' := pow_le_pow_left₀ (by omega : 0 ≤ a+1) (show a+1 ≤ (y:ℤ) by omega) k
    exact (hi.trans gap.2).not_ge h'
  constructor
  · obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2, by omega⟩
    have x₁ : (y:ℤ) ≤ perrin (1*m) := by
      rw [one_mul]
      exact ya.trans ax
    have x₂ := (pow_le_pow_left₀ (Int.natCast_nonneg y) ya 2).trans_lt seed.1
    have x₃ : ∀ i : ℕ, (y:ℤ)*perrin ((i+2)*m) + perrin ((i+1)*m) ≤ perrin ((i+3)*m) := by
      intro i
      have v := (step (i*m)).1
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, one_mul, add_comm (i*m) (2*m),
        add_comm (i*m) m, add_comm (i*m) (3*m)]
      exact le_trans (add_le_add (mul_le_mul_of_nonneg_right ya (Int.natCast_nonneg _)) le_rfl) v
    have gain := accumulatedGain (fun i => (perrin (i*m) : ℤ)) y (by omega) x₁ x₂ x₃ j
    have le : (2*((j:ℤ)+1))*(y:ℤ)^j < (y:ℤ)^2*(y:ℤ)^j := by
      rw [pow_add] at gain lo
      linarith only [gain,lo]
    have cmp := lt_of_mul_lt_mul_right le (by positivity : (0:ℤ) ≤ (y:ℤ)^j)
    have : 2*(j+1) < y^2 := by exact_mod_cast cmp
    omega
  · intro h
    have ya' : (y:ℤ)+1 ≤ a := by omega
    have hpow := pow_le_pow_left₀ (by positivity : (0:ℤ) ≤ (y:ℤ)+1) ya' k
    have approx : 2*((y:ℤ)+1)^k < 3*(y:ℤ)^k := by linarith only [gap.1,hpow,lo]
    have bern : ∀ j : ℕ, (y:ℤ)^j*((y:ℤ)+j) ≤ (y:ℤ)*((y:ℤ)+1)^j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, pow_succ, Nat.cast_succ]
        have h₁ := mul_le_mul_of_nonneg_right ih (show 0 ≤ (y:ℤ)+1 by positivity)
        have h₂ : 0 ≤ (y:ℤ)^j*j := by positivity
        linarith only [h₁,h₂]
    have ll : (2*(k:ℤ))*(y:ℤ)^k < (y:ℤ)*(y:ℤ)^k := by
      have hm₁ := mul_lt_mul_of_pos_left approx (show 0 < (y:ℤ) by omega)
      linarith only [bern k,hm₁]
    exact_mod_cast lt_of_mul_lt_mul_right ll (by positivity : (0:ℤ) ≤ (y:ℤ)^k)

/-- Sharp separation of the short and long steps in the Padovan case. -/
theorem padovanMultipleRestriction (n y k : ℕ) (hy : 2 ≤ y) (hk : 2 ≤ k)
    (hn : 2560 < n) (e : padovan n = y^k) (hd : k ∣ n) :
    10*k < n ∧ 2*(k-1) < y^2 ∧ (y+1 < perrin (n/k) → 2*k < y) := by
  have h := Nat.mul_div_cancel' hd
  have hm : 11 ≤ n/k := by
    by_contra! h'
    have pos : 1 ≤ n/k := by
      by_contra! hz
      rw [Nat.lt_one_iff.mp hz,mul_zero] at h
      omega
    have high : 17 ≤ k := by
      by_contra! hl
      have := Nat.mul_le_mul (show k ≤ 16 by omega) (show n/k ≤ 10 by omega)
      omega
    exact shortPadovan (n/k) y k pos (by omega) high (by rwa [h])
  have lower := Nat.mul_le_mul_left k hm
  exact ⟨by omega,longPadovanBound (n/k) y k hm hy hk (by rwa [h])⟩

/-! A divisor obstruction for odd-index Perrin squares.
Modulo R_d Q_d - 1 the two other roots in the step recurrence cancel
in odd power sums.  Quadratic reciprocity can then be applied at any
divisor d of the index.  No primality assumption on the modulus is needed. -/

theorem jacobiOfDifference {a b : ℤ} {m : ℕ} (h : (m:ℤ) ∣ b-a) :
    jacobiSym a m = jacobiSym b m :=
  jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr h)

theorem jacobiThree (x z : ℤ) (hx : x%4 = 3) (hz : z%4 = 2)
    (hs : 0 ≤ x ∨ 0 ≤ z) : jacobiSym x (x*z-1).natAbs = -1 := by
  let b := (x*z-1).natAbs
  have hb : (x*z)%4 = 2 := by rw [Int.mul_emod, hx, hz]; decide
  change jacobiSym x b = -1
  by_cases h : 0 ≤ x
  · let a := x.toNat
    have ha : (a:ℤ) = x := Int.toNat_of_nonneg h
    have ha₄ : a%4 = 3 := by omega
    rw [← ha]
    by_cases v : 0 ≤ x*z-1
    · have e : (b:ℤ) = x*z-1 := by dsimp [b]; omega
      have ba : jacobiSym (b:ℤ) a = jacobiSym (-1) a := by
        apply jacobiOfDifference
        exact ⟨-z, by rw [ha,e]; ring⟩
      have ho : Odd a := Nat.odd_iff.mpr (by omega)
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' ho (by omega : b%4 = 1),
        ba, jacobiSym.at_neg_one ho, ZMod.χ₄_nat_three_mod_four ha₄]
    · have e : (b:ℤ) = 1-x*z := by dsimp [b]; omega
      have ba : jacobiSym (b:ℤ) a = jacobiSym 1 a := by
        apply jacobiOfDifference
        exact ⟨z, by rw [ha,e]; ring⟩
      rw [jacobiSym.quadratic_reciprocity_three_mod_four ha₄ (by omega : b%4 = 3),
        ba, jacobiSym.one_left]
  · have hz' : 0 ≤ z := by omega
    have hxz : x*z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) hz'
    have e : (b:ℤ) = 1-x*z := by dsimp [b]; omega
    have hb₄ : b%4 = 3 := by omega
    have ho : Odd b := Nat.odd_iff.mpr (by omega)
    let a := (-x).toNat
    have ha : (a:ℤ) = -x := Int.toNat_of_nonneg (by omega)
    have ha₄ : a%4 = 1 := by omega
    have ba : jacobiSym (b:ℤ) a = jacobiSym 1 a := by
      apply jacobiOfDifference
      exact ⟨-z, by rw [ha,e]; ring⟩
    rw [show x = -(a:ℤ) by omega, jacobiSym.neg _ ho,
      ZMod.χ₄_nat_three_mod_four hb₄, jacobiSym.quadratic_reciprocity_one_mod_four ha₄ ho,
      ba, jacobiSym.one_left, mul_one]

theorem jacobiObstruction (r q : ℤ) (hr : 0 ≤ r)
    (h : (r%4 = 3 ∧ q%4 = 2) ∨ (r%4 = 2 ∧ q%4 = 3)) :
    jacobiSym r (r*q-1).natAbs = -1 := by
  rcases h with h|h
  · exact jacobiThree r q h.1 h.2 (Or.inl hr)
  · have j := jacobiThree q r h.2 h.1 (Or.inr hr)
    rw [mul_comm q r] at j
    have eq : jacobiSym 1 (r*q-1).natAbs = jacobiSym (r*q) (r*q-1).natAbs :=
      jacobiOfDifference (Int.natAbs_dvd.mpr (dvd_refl _))
    rw [jacobiSym.one_left, jacobiSym.mul_left, j] at eq
    omega

theorem oddTracePower (u : ℕ → ℤ) (r q : ℤ) (h₀ : u 0 = 3) (h₁ : u 1 = r)
    (h₂ : u 2 = r^2 - 2*q)
    (recU : ∀ i, u (i+3) = r*u (i+2) - q*u (i+1) + u i) (j : ℕ) :
    ∃ a : ℤ, u (2*j+1) = r^(2*j+1) + (r*q-1)*a := by
  have diff : ∀ i : ℕ, ∃ b : ℤ, u (2*i+3) = r^2*u (2*i+1) + (r*q-1)*b := by
    intro i
    induction i with
    | zero =>
      refine ⟨-3, ?_⟩
      change u 3 = r^2*u 1 + (r*q-1)*(-3)
      rw [recU 0,h₀,h₁,h₂]
      ring
    | succ i ih =>
      obtain ⟨b,hb⟩ := ih
      let s := 2*i+1
      have e : u (s+2) = r^2*u s + (r*q-1)*b := hb
      have g : u (s+4) = r*u (s+3) - q*u (s+2) + u (s+1) := recU (s+1)
      refine ⟨-q*b-r*u s-u (s+1), ?_⟩
      rw [show 2*(i+1)+3 = s+4 by dsimp [s]; omega,
        show 2*(i+1)+1 = s+2 by dsimp [s]; omega, g, recU s, e]
      ring
  induction j with
  | zero => exact ⟨0, by simp [h₁]⟩
  | succ j ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := diff j
    refine ⟨r^2*a+b, ?_⟩
    rw [show 2*(j+1)+1 = 2*j+3 by omega, hb, ha,
      show 2*j+3 = (2*j+1)+2 by omega, pow_add]
    ring

theorem perrinOddTrace (d j : ℕ) (q : ℕ → ℤ)
    (hq : ∀ t, q (t+3) = q t - q (t+2))
    (q₀ : q 0 = 3) (q₁ : q 1 = -1) (q₂ : q 2 = 1) :
    (perrin d : ℤ)^(2*j+1) ≡ perrin ((2*j+1)*d) [ZMOD (perrin d : ℤ)*q d-1] := by
  obtain ⟨dob,law⟩ := traceLaws (fun i => (perrin i : ℤ)) perrinStep
    (by decide) (by decide) (by decide) q hq q₀ q₁ q₂
  let u := fun i => (perrin (i*d) : ℤ)
  have hu : ∀ i, u (i+3) = (perrin d : ℤ)*u (i+2) - q d*u (i+1) + u i := by
    intro i
    dsimp only [u]
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, one_mul,
      add_comm (i*d) (3*d), add_comm (i*d) (2*d), add_comm (i*d) d]
    exact law d (i*d)
  obtain ⟨a,ha⟩ := oddTracePower u (perrin d) (q d)
    (by simp [u,perrin]) (by simp [u]) (dob d) hu j
  dsimp only [u] at ha
  exact Int.modEq_iff_add_fac.mpr ⟨a,ha⟩

theorem descendPower (r q y : ℤ) (t k : ℕ) (hk : 2 ≤ k) (ht : t.Coprime k)
    (h : r^t ≡ y^k [ZMOD r*q-1]) :
    ∃ z : ℤ, z^k ≡ r [ZMOD r*q-1] := by
  obtain ⟨a,_,ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime ht hk
  let b := t*a/k
  have ex : t*a = 1+b*k := by
    have hb := Nat.mod_add_div (t*a) k
    rw [ha, mul_comm k] at hb
    exact hb.symm
  have inv : r*q ≡ 1 [ZMOD r*q-1] := (Int.modEq_iff_dvd.mpr (dvd_refl _)).symm
  refine ⟨y^a*q^b, ?_⟩
  rw [mul_pow, ← pow_mul, mul_comm a k, pow_mul]
  have he := (h.symm.pow a).mul_right ((q^b)^k)
  apply he.trans
  rw [← pow_mul, ex, pow_add, pow_one, mul_assoc, ← pow_mul, ← mul_pow]
  simpa only [one_pow, mul_one] using (inv.pow (b*k)).mul_left r

/-- An odd cofactor lets a power descend to a residue at the divisor.
The modulus is R_d Q_d - 1 with Q_d computed by the doubling law. -/
theorem perrinDivisorPower (n y k : ℕ) (hy : 2 ≤ y) (hk : 2 ≤ k)
    (e : perrin n = y^k) (d t : ℕ) (hn : n = t*d) (ht : Odd t) :
    let r := (perrin d : ℤ)
    ∃ z : ℤ, z^k ≡ r [ZMOD r*((r^2-perrin (2*d))/2)-1] := by
  have cop := Nat.Coprime.of_dvd_left (show t ∣ n from ⟨d,hn⟩) (perrinCoprime n y k hy hk e)
  obtain ⟨q,hq,q₀,q₁,q₂,_,_⟩ := reversePerrin
  have dob := (traceLaws (fun i => (perrin i : ℤ)) perrinStep
    (by decide) (by decide) (by decide) q hq q₀ q₁ q₂).1 d
  have hq' : ((perrin d : ℤ)^2-perrin (2*d))/2 = q d := by omega
  dsimp only
  rw [hq']
  apply descendPower _ _ y t k hk cop
  obtain ⟨j,rfl⟩ := ht
  have v := perrinOddTrace d j q hq q₀ q₁ q₂
  rw [← hn,e,Nat.cast_pow] at v
  exact v

theorem squareAtOddMultiple (d j y : ℕ) (q : ℕ → ℤ)
    (hq : ∀ t, q (t+3) = q t - q (t+2))
    (q₀ : q 0 = 3) (q₁ : q 1 = -1) (q₂ : q 2 = 1)
    (e : perrin ((2*j+1)*d) = y^2) :
    jacobiSym (perrin d : ℤ) ((perrin d : ℤ)*q d-1).natAbs ≠ -1 := by
  obtain ⟨a,ha⟩ := Int.modEq_iff_add_fac.mp (perrinOddTrace d j q hq q₀ q₁ q₂)
  rw [e, Nat.cast_pow] at ha
  have h : jacobiSym ((perrin d : ℤ)^(2*j+1)) ((perrin d : ℤ)*q d-1).natAbs =
      jacobiSym ((y:ℤ)^2) ((perrin d : ℤ)*q d-1).natAbs := by
    apply jacobiOfDifference
    rw [ha, add_sub_cancel_left]
    exact Int.natAbs_dvd.mpr (dvd_mul_right _ _)
  intro neg
  rw [jacobiSym.pow_left, neg, pow_succ, pow_mul, neg_one_sq, one_pow,
    jacobiSym.pow_left] at h
  have := sq_nonneg (jacobiSym (y:ℤ) ((perrin d : ℤ)*q d-1).natAbs)
  norm_num at h
  omega

theorem perrinFourteen (t : ℕ) : perrin (t+14) % 4 = perrin t % 4 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    match t with
    | 0 | 1 | 2 => decide
    | t+3 =>
      have fw : ∀ i, perrin (i+3) = perrin (i+1) + perrin i := fun _ => by rw [perrin]
      rw [show t+3+14 = t+14+3 by omega, fw (t+14), fw t,
        Nat.add_mod, Nat.add_mod (perrin (t+1)), show t+14+1 = t+1+14 by omega,
        ih (t+1) (by omega), ih t (by omega)]

theorem residueFour (d : ℕ) (q : ℕ → ℤ)
    (hq : ∀ t, q (t+3) = q t - q (t+2)) :
    (perrin d : ℤ)%4 = (perrin (d%14) : ℤ)%4 ∧ q d%4 = q (d%14)%4 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d < 14
    · rw [Nat.mod_eq_of_lt h]
      exact ⟨rfl,rfl⟩
    obtain ⟨i,rfl⟩ : ∃ i, d = i+14 := ⟨d-14, by omega⟩
    obtain ⟨p₁,p₂⟩ := ih i (by omega)
    have a := perrinFourteen i
    have b := reverseFourteen q hq i
    rw [Nat.add_mod_right]
    omega

theorem badDivisorResidues (d : ℕ) (q : ℕ → ℤ)
    (hq : ∀ t, q (t+3) = q t - q (t+2))
    (q₀ : q 0 = 3) (q₁ : q 1 = -1) (q₂ : q 2 = 1)
    (hd : d%14 = 3 ∨ d%14 = 11) :
    jacobiSym (perrin d : ℤ) ((perrin d : ℤ)*q d-1).natAbs = -1 := by
  have h₃ : q 3 = q 0 - q 2 := hq 0
  have h₄ : q 4 = q 1 - q 3 := hq 1
  have h₅ : q 5 = q 2 - q 4 := hq 2
  have h₆ : q 6 = q 3 - q 5 := hq 3
  have h₇ : q 7 = q 4 - q 6 := hq 4
  have h₈ : q 8 = q 5 - q 7 := hq 5
  have h₉ : q 9 = q 6 - q 8 := hq 6
  have h₁₀ : q 10 = q 7 - q 9 := hq 7
  have h₁₁ : q 11 = q 8 - q 10 := hq 8
  obtain ⟨r,s⟩ := residueFour d q hq
  apply jacobiObstruction _ _ (Int.natCast_nonneg _)
  rcases hd with h|h
  · rw [h] at r s
    exact Or.inl ⟨r.trans (by decide), by omega⟩
  · rw [h] at r s
    exact Or.inr ⟨r.trans (by decide), by omega⟩

/-- Every divisor of the index of a square satisfies a residue restriction.
This includes divisors of composite indices even when the index itself passes. -/
theorem perrinSquareDivisors (n y : ℕ) (e : perrin n = y^2)
    (d : ℕ) (hd : d ∣ n) : d%7 = 1 ∨ d%7 = 2 ∨ d%7 = 5 ∨ d%7 = 6 := by
  have odd : Odd n := Nat.odd_iff.mpr (by
    by_contra h
    have ne := noEvenIndexSquare (n/2) y
    exact ne (by rw [show 2*(n/2) = n by omega, e]))
  have od := Nat.odd_iff.mp (odd.of_dvd_nat hd)
  obtain ⟨q,hq,q₀,q₁,q₂,_,_⟩ := reversePerrin
  have h₇ : d%7 ≠ 0 := by
    intro hz
    have dvd := dvd_trans (Nat.dvd_of_mod_eq_zero hz) hd
    have mod₇ := Nat.mod_eq_zero_of_dvd dvd
    have o := Nat.odd_iff.mp odd
    have hn : n%14 = 7 := by omega
    have v := (residueFour n q hq).1
    rw [hn,e,Nat.cast_pow,show (perrin 7 : ℤ) = 7 by decide, sq, Int.mul_emod] at v
    have f : ∀ i : Fin 4, ((i.val:ℤ)*i.val)%4 ≠ (7:ℤ)%4 := by decide
    exact f ⟨y%4, by omega⟩ (by dsimp only; push_cast; exact v)
  by_contra! h
  have hbad : d%14 = 3 ∨ d%14 = 11 := by
    have r : d%7 = 3 ∨ d%7 = 4 := by omega
    have a : d%14%7 = 3 ∨ d%14%7 = 4 := by
      rwa [Nat.mod_mod_of_dvd d (by decide : 7 ∣ 14)]
    have b : d%14%2 = 1 := by rwa [Nat.mod_mod_of_dvd d (by decide : 2 ∣ 14)]
    have t : ∀ i : Fin 14, (i.val%7 = 3 ∨ i.val%7 = 4) → i.val%2 = 1 →
        i.val = 3 ∨ i.val = 11 := by decide
    exact t ⟨d%14,by omega⟩ a b
  obtain ⟨k,hk⟩ := hd
  rw [mul_comm] at hk
  have ok := odd.of_dvd_nat (show k ∣ n from ⟨d,hk⟩)
  obtain ⟨j,hj⟩ := ok
  rw [hk,hj] at e
  exact squareAtOddMultiple d j y q hq q₀ q₁ q₂ e (badDivisorResidues d q hq q₀ q₁ q₂ hbad)

/-! Exact powers of two at the zeros of the extended sequences.
The shift now runs forward. Retaining two bits of the normalized difference
treats both simple and double initial divisibility by two. -/

theorem forward28 (f : ℕ → ℤ) (hf : ∀ i, f (i+3) = f (i+1)+f i) (t : ℕ) :
    f (t+28) = f t + 8*(58*f t + 102*f (t+1) + 77*f (t+2)) := by
  have seven : ∀ i, f (i+7) = f i + 2*f (i+1) + 2*f (i+2) := by
    intro i
    have h₄ : f (i+4) = f (i+2)+f (i+1) := hf (i+1)
    have h₅ : f (i+5) = f (i+3)+f (i+2) := hf (i+2)
    have h₇ : f (i+7) = f (i+5)+f (i+4) := hf (i+4)
    have := hf i
    omega
  have fourteen : ∀ i, f (i+14) = 9*f i + 16*f (i+1) + 12*f (i+2) := by
    intro i
    have h : f (i+14) = f (i+7)+2*f (i+8)+2*f (i+9) := seven (i+7)
    have h₈ : f (i+8) = f (i+1)+2*f (i+2)+2*f (i+3) := seven (i+1)
    have h₉ : f (i+9) = f (i+2)+2*f (i+3)+2*f (i+4) := seven (i+2)
    have h₄ : f (i+4) = f (i+2)+f (i+1) := hf (i+1)
    have := hf i
    have := seven i
    omega
  have h : f (t+28) = 9*f (t+14)+16*f (t+15)+12*f (t+16) := fourteen (t+14)
  have a : f (t+15) = 9*f (t+1)+16*f (t+2)+12*f (t+3) := fourteen (t+1)
  have b : f (t+16) = 9*f (t+2)+16*f (t+3)+12*f (t+4) := fourteen (t+2)
  have h₄ : f (t+4) = f (t+2)+f (t+1) := hf (t+1)
  have := hf t
  have := fourteen t
  omega

theorem forwardLift (a : ℕ) (f : ℕ → ℤ) (hf : ∀ i, f (i+3) = f (i+1)+f i) :
    ∃ g : ℕ → ℤ, (∀ i, g (i+3) = g (i+1)+g i) ∧
      (∀ i, f (i+28*2^a) = f i + 8*2^a*g i) ∧
      ∃ b : ℤ, g 0 = 58*f 0 + 102*f 1 + 77*f 2 + 4*b := by
  induction a generalizing f with
  | zero =>
    refine ⟨fun i => 58*f i + 102*f (i+1) + 77*f (i+2), ?_, ?_, 0, by simp⟩
    · intro i
      dsimp only
      have h₄ : f (i+4) = f (i+2)+f (i+1) := hf (i+1)
      have h₅ : f (i+5) = f (i+3)+f (i+2) := hf (i+2)
      simp only [Nat.add_assoc,Nat.reduceAdd]
      have := hf i
      omega
    · intro i
      simpa using forward28 f hf i
  | succ a ih =>
    obtain ⟨g,hg,eg,b,hb⟩ := ih f hf
    obtain ⟨h,hh,eh,_⟩ := ih g hg
    refine ⟨fun i => g i + 4*2^a*h i, ?_, ?_, b+2^a*h 0, ?_⟩
    · intro i
      dsimp only
      rw [hg, hh]
      ring
    · intro i
      have s : 28*2^(a+1) = 28*2^a + 28*2^a := by rw [pow_succ]; ring
      dsimp only
      rw [s, ← Nat.add_assoc, eg (i+28*2^a), eg i, eh i, pow_succ]
      ring
    · dsimp only
      rw [hb]
      ring

theorem oddShift (f : ℕ → ℤ) (hf : ∀ i, f (i+3) = f (i+1)+f i) (h₀ : f 0 = 0)
    (a t : ℕ) :
    ∃ b : ℤ, f (28*2^a*t) = 8*2^a*((102*f 1+77*f 2)*t+4*b) := by
  obtain ⟨g,hg,eg,d,hd⟩ := forwardLift a f hf
  obtain ⟨v,_,ev,_⟩ := forwardLift a g hg
  rw [h₀] at hd
  induction t with
  | zero => exact ⟨0,by simp [h₀]⟩
  | succ t ih =>
    obtain ⟨b,hb⟩ := ih
    have step : ∀ i, g (i+28*2^a) = g i + 4*(2*2^a)*v i := by
      intro i
      rw [ev]
      ring
    obtain ⟨w,hw⟩ := shiftMultiple g v (28*2^a) (2*2^a) step 0 t
    rw [Nat.zero_add,hd] at hw
    refine ⟨b+d+2*2^a*w, ?_⟩
    rw [Nat.mul_succ, eg, hb, hw, Nat.cast_succ]
    ring

theorem oddExponentUnique (i j : ℕ) (x y : ℤ) (hx : Odd x) (hy : Odd y)
    (eq : (2:ℤ)^i*x = 2^j*y) : i = j := by
  have no : ∀ a b : ℕ, ∀ u v : ℤ, Odd u → (2:ℤ)^a*u = 2^b*v → ¬ a < b := by
    intro a b u v hu he lt
    obtain ⟨c,hc⟩ : ∃ c, b = a+(c+1) := ⟨b-a-1,by omega⟩
    rw [hc,pow_add, mul_assoc] at he
    have h := mul_left_cancel₀ (by positivity : (2:ℤ)^a ≠ 0) he
    rw [pow_succ',mul_assoc] at h
    obtain ⟨w,hw⟩ := hu
    omega
  exact le_antisymm (le_of_not_gt (no j i y x hy eq.symm)) (le_of_not_gt (no i j x y hx eq))

theorem zeroClassPower (f : ℕ → ℤ) (hf : ∀ i, f (i+3) = f (i+1)+f i) (h₀ : f 0 = 0)
    (e : ℕ) (hc : (e = 0 ∧ (102*f 1+77*f 2)%2 = 1) ∨ (e = 1 ∧ (102*f 1+77*f 2)%4 = 2))
    (t y k : ℕ) (hy : 2 ≤ y) (he : f (28*t) = (y:ℤ)^k) :
    ∃ j b : ℕ, 1 ≤ j ∧ Odd b ∧ 8*2^e*t = 2^(j*k)*b := by
  have ht : t ≠ 0 := by
    intro hz
    rw [hz,mul_zero,h₀] at he
    exact (by positivity : (y:ℤ)^k ≠ 0) he.symm
  obtain ⟨a,b,hb,rfl⟩ := Nat.exists_eq_two_pow_mul_odd ht
  obtain ⟨j,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : y ≠ 0)
  obtain ⟨d,hd⟩ := oddShift f hf h₀ a b
  obtain ⟨z,hz,hz'⟩ : ∃ z : ℤ, Odd z ∧
      (102*f 1+77*f 2)*b+4*d = (2:ℤ)^e*z := by
    have hb' : (b:ℤ)%2 = 1 := by exact_mod_cast Nat.odd_iff.mp hb
    rcases hc with ⟨rfl,h⟩|⟨rfl,h⟩
    · refine ⟨_,?_,(one_mul _).symm⟩
      rw [Int.odd_iff,Int.add_emod,Int.mul_emod,h,hb']
      omega
    · let x := (102*f 1+77*f 2)*b+4*d
      have h' : x%4 = 2 := by
        dsimp only [x]
        rw [Int.add_emod,Int.mul_emod,h]
        omega
      exact ⟨x/2,Int.odd_iff.mpr (by omega),by rw [pow_one]; change x = _; omega⟩
  rw [← mul_assoc 28,hd,hz',Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,← pow_mul] at he
  have eq : (2:ℤ)^(3+e+a)*z = (2:ℤ)^(j*k)*(m:ℤ)^k := by
    rw [← he,pow_add,pow_add]
    ring
  have hj := oddExponentUnique _ _ _ _ hz ((show Odd (m:ℤ) by exact_mod_cast hm).pow) eq
  refine ⟨j,b,?_,hb,?_⟩
  · by_contra! h
    rw [show j = 0 by omega,zero_mul] at hj
    omega
  · rw [← hj,pow_add,pow_add]
    ring

theorem periodEight (u : ℕ → ℕ)
    (hu : ∀ i, (u (i+3) : ℤ) = (u (i+1) : ℤ)+u i) (n : ℕ) (h : 8 ∣ u n) :
    u (n%28)%8 = 0 := by
  obtain ⟨g,_,hg,_⟩ := forwardLift 0 (fun i => (u i : ℤ)) hu
  have hs : ∀ i, (u (i+28) : ℤ) = (u i : ℤ) + 4*2*g i := by
    intro i
    simpa using hg i
  obtain ⟨b,hb⟩ := shiftMultiple (fun i => (u i : ℤ)) g 28 2 hs (n%28) (n/28)
  rw [Nat.mod_add_div] at hb
  have := Nat.mod_eq_zero_of_dvd h
  omega

theorem perrinDyadic (n y k : ℕ) (hy : 2 ≤ y) (he : perrin n = y^k) (hv : 8 ∣ y^k) :
    ∃ t j b : ℕ, n = 28*t+1 ∧ 1 ≤ j ∧ Odd b ∧ 8*t = 2^(j*k)*b := by
  have small : ∀ i : Fin 28, perrin i.val%8 = 0 → i.val = 1 := by decide +kernel
  have h : n%28 = 1 := small ⟨n%28,by omega⟩ (periodEight perrin perrinStep n (by rwa [he]))
  have hn : n = 28*(n/28)+1 := by omega
  obtain ⟨j,b,hj,hb,eq⟩ := zeroClassPower (fun t => (perrin (t+1) : ℤ))
    (fun i => by rw [show i+3+1 = i+1+3 by omega, perrinStep]) (by decide)
    0 (by decide) (n/28) y k hy (by rw [← hn,he,Nat.cast_pow])
  exact ⟨n/28,j,b,hn,hj,hb,by simpa using eq⟩

theorem padovanShiftZero (r e : ℕ)
    (h : (r,e) ∈ ([(1,0),(3,1),(4,0),(8,0),(17,1)] : List (ℕ × ℕ))) :
    ∃ f : ℕ → ℤ, (∀ i, f (i+3) = f (i+1)+f i) ∧ f 0 = 0 ∧
      ((e = 0 ∧ (102*f 1+77*f 2)%2 = 1) ∨ (e = 1 ∧ (102*f 1+77*f 2)%4 = 2)) ∧
      ∀ n, f (n+r) = padovan n := by
  let v := Nat.rec (motive := fun _ => ℤ × ℤ × ℤ)
    (0, if r = 17 then -3 else if r = 4 then 0 else 1,
      if r = 17 then 4 else if r = 8 then -1 else if r = 3 then 0 else 1)
    (fun _ x => (x.2.1,x.2.2,x.2.1+x.1))
  let f := fun i => (v i).1
  have hf : ∀ i, f (i+3) = f (i+1)+f i := fun _ => rfl
  have init : ((e = 0 ∧ (102*f 1+77*f 2)%2 = 1) ∨
      (e = 1 ∧ (102*f 1+77*f 2)%4 = 2)) ∧
      ∀ i : Fin 3, f (i.val+r) = padovan i.val := by
    dsimp only [f,v]
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  refine ⟨f,hf,rfl,init.1,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h₃ : n < 3
    · exact init.2 ⟨n,h₃⟩
    obtain ⟨i,rfl⟩ : ∃ i, n = i+3 := ⟨n-3,by omega⟩
    rw [show i+3+r = i+r+3 by omega, hf, show i+r+1 = i+1+r by omega,
      ih (i+1) (by omega), ih i (by omega),padovanStep]

theorem padovanDyadic (n y k : ℕ) (hy : 2 ≤ y) (he : padovan n = y^k) (hv : 8 ∣ y^k) :
    ∃ r e t j b : ℕ, (r,e) ∈ ([(1,0),(3,1),(4,0),(8,0),(17,1)] : List (ℕ × ℕ)) ∧
      n+r = 28*t ∧ 1 ≤ j ∧ Odd b ∧ 8*2^e*t = 2^(j*k)*b := by
  have small : ∀ i : Fin 28, padovan i.val%8 = 0 →
      i.val = 27 ∨ i.val = 25 ∨ i.val = 24 ∨ i.val = 20 ∨ i.val = 11 := by decide +kernel
  have h : n%28 = 27 ∨ n%28 = 25 ∨ n%28 = 24 ∨ n%28 = 20 ∨ n%28 = 11 :=
    small ⟨n%28,by omega⟩ (periodEight padovan padovanStep n (by rwa [he]))
  obtain ⟨r,e,hr,hn⟩ : ∃ r e : ℕ, (r,e) ∈ ([(1,0),(3,1),(4,0),(8,0),(17,1)] :
      List (ℕ × ℕ)) ∧ n+r = 28*(n/28+1) := by
    have div := Nat.mod_add_div n 28
    rcases h with h|h|h|h|h
    · exact ⟨1,0,by decide,by omega⟩
    · exact ⟨3,1,by decide,by omega⟩
    · exact ⟨4,0,by decide,by omega⟩
    · exact ⟨8,0,by decide,by omega⟩
    · exact ⟨17,1,by decide,by omega⟩
  obtain ⟨f,hf,h₀,hc,eq⟩ := padovanShiftZero r e hr
  obtain ⟨j,b,hj,hb,hd⟩ := zeroClassPower f hf h₀ e hc (n/28+1) y k hy
    (by rw [← hn,eq,he,Nat.cast_pow])
  exact ⟨r,e,n/28+1,j,b,hr,hn,hj,hb,hd⟩

/-! Finite verification without bounds on the base or exponent.
If d is the gcd with the primorial, a p-th power must be divisible by d^p.
When d = 1, a nontrivial base exceeds every prime in the primorial.
For the remaining prime exponents we check Euler tests at auxiliary primes. -/

theorem eulerResidue {u y p q c : ℕ} (hq : q.Prime) (he : p*c+1 = q)
    (hu : u ≡ y^p [MOD q]) : u%q = 0 ∨ (u%q)^c%q = 1 := by
  by_cases h : q ∣ y
  · have hp : p ≠ 0 := by
      intro e
      rw [e, zero_mul, zero_add] at he
      exact hq.ne_one he.symm
    have hzero := hu.trans (Nat.modEq_zero_iff_dvd.mpr (h.trans (dvd_pow_self y hp)))
    exact Or.inl (Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.mp hzero))
  have f := Nat.ModEq.pow_card_sub_one_eq_one hq (hq.coprime_iff_not_dvd.mpr h).symm
  have g := ((Nat.mod_modEq u q).trans hu).pow c
  rw [← pow_mul, show p*c = q-1 by omega] at g
  have z : (u%q)^c%q = 1%q := g.trans f
  exact Or.inr (z.trans (Nat.mod_eq_of_lt hq.one_lt))

theorem primorialTest (M W y p u : ℕ) (hw : W = primorial M) (hy : 2 ≤ y)
    (hp : p.Prime) (he : u = y^p) :
    u.gcd W ∣ y ∧ (u.gcd W = 1 → M+1 ≤ y) := by
  subst W
  have sqf := (squarefree_primorial M).squarefree_of_dvd (Nat.gcd_dvd_right u _)
  have hdiv := Nat.gcd_dvd_left u (primorial M)
  constructor
  · exact (sqf.dvd_pow_iff_dvd hp.ne_zero).mp (by rwa [← he])
  · intro hg
    by_contra! h
    obtain ⟨q,hq,hqy⟩ := Nat.exists_prime_and_dvd (show y ≠ 1 by omega)
    have qm := (Nat.le_of_dvd (by omega : 0 < y) hqy).trans (show y ≤ M by omega)
    have qu : q ∣ u := he.symm ▸ hqy.trans (dvd_pow_self y hp.ne_zero)
    have hqg := Nat.dvd_gcd qu (hq.dvd_primorial_iff.mpr qm)
    rw [hg] at hqg
    exact hq.not_dvd_one hqg

theorem verifiedTable (M W L : ℕ) (tests : List (ℕ × List ℕ))
    (hw : W = primorial M)
    (cover : ∀ i : Fin L, i.val.Prime → i.val ∈ tests.map Prod.fst)
    (primes : ∀ t ∈ tests, ∀ c ∈ t.2, (t.1*c+1).Prime) :
    let check := fun u : ℕ =>
      let d := u.gcd W
      decide (u % (d*d) ≠ 0) ||
      ((decide (u % (d^L) ≠ 0) || decide (u < (M+1)^L ∧ d = 1)) &&
        tests.all (fun t =>
          decide (u % (d^t.1) ≠ 0) || decide (u < (M+1)^t.1 ∧ d = 1) ||
          t.2.any (fun c =>
            let q := t.1*c+1
            decide (u%q ≠ 0 ∧ (u%q)^c%q ≠ 1))))
    ∀ u : ℕ, check u = true → ∀ y p : ℕ, 2 ≤ y → p.Prime → u ≠ y^p := by
  intro check u hc y p hy hp he
  obtain ⟨dvy,large⟩ := primorialTest M W y p u hw hy hp he
  have possible (s : ℕ) (hs : s ≤ p) :
      u % ((u.gcd W)^s) = 0 ∧ (u.gcd W = 1 → (M+1)^s ≤ u) := by
    have hb : y^s ∣ u := he.symm ▸ Nat.pow_dvd_pow y hs
    exact ⟨Nat.mod_eq_zero_of_dvd ((pow_dvd_pow_of_dvd dvy s).trans hb),
      fun hz => (Nat.pow_le_pow_left (large hz) s).trans
        (he.symm ▸ Nat.pow_le_pow_right (by omega : 0 < y) hs)⟩
  simp only [check, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true] at hc
  rcases hc with h|⟨hL,h⟩
  · exact h (by simpa only [sq] using (possible 2 hp.two_le).1)
  have lt : p < L := by
    by_contra! h'
    obtain ⟨a,b⟩ := possible L h'
    rcases hL with h₁|⟨h₁,h₂⟩
    · exact h₁ a
    · exact h₁.not_ge (b h₂)
  obtain ⟨t,ht,et⟩ := List.mem_map.mp (cover ⟨p,lt⟩ hp)
  have et' : t.1 = p := et
  have v := h t ht
  rw [et'] at v
  obtain ⟨a,b⟩ := possible p le_rfl
  rcases v with (h₁|⟨h₁,h₂⟩)|⟨c,hc,h₀,hc'⟩
  · exact h₁ a
  · exact h₁.not_ge (b h₂)
  · have hq := primes t ht c hc
    rw [et'] at hq
    exact (eulerResidue (u := u) (y := y) (p := p) (c := c) hq rfl
      (by rw [he])).elim h₀ hc'

/-- Kernel reduction of a tail-recursive check certifies a whole index interval. -/
theorem verifiedRange (check : ℕ → Bool)
    (ok : ∀ u : ℕ, check u = true → ∀ y p : ℕ, 2 ≤ y → p.Prime → u ≠ y^p)
    (u : ℕ → ℕ) (hu : ∀ t, u (t+3) = u (t+1) + u t) (s len : ℕ)
    (data : Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
      (fun _ _ _ => true) (fun _ next x y z => check x && next y z (y+x))
      len (u s) (u (s+1)) (u (s+2)) = true) :
    ∀ n, s ≤ n → n < s+len → ∀ y p : ℕ, 2 ≤ y → p.Prime → u n ≠ y^p := by
  induction len generalizing s with
  | zero => intro n hn hn'; omega
  | succ len ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp data
    intro n hn hn'
    rcases hn.eq_or_lt with hn|hn
    · subst n
      exact ok _ first
    · rw [← hu s] at rest
      exact ih (s+1) rest n hn (by omega)

theorem finitePrimeExclusion (n y p : ℕ) (hn : 16 ≤ n) (hn' : n ≤ 2560)
    (hy : 2 ≤ y) (hp : p.Prime) : perrin n ≠ y^p ∧ padovan n ≠ y^p := by
  let tests : List (ℕ × List ℕ) := [
    (2, [1,2,3,5,6,8,9,11,14,15,18,20]),
    (3, [2,4,6,10,12,14,20,22]),
    (5, [2,6,8,12,14]),
    (7, [4,6,10,16]),
    (11, [2,6,8]),
    (13, [4,6,10]),
    (17, [6,8,14]),
    (19, [10,12]),
    (23, [2,6]),
    (29, [2,8]),
    (31, [10,12]),
    (37, [4,6]),
    (41, [2,18]),
    (43, [4,10]),
    (47, [6,14]),
    (53, [2,14]),
    (59, [12,14]),
    (61, [6,12]),
    (67, [4,24]),
    (71, [8,12]),
    (73, [4,6]),
    (79, [4,18]),
    (83, [2,6]),
    (89, [2,12]),
    (97, [4]),
    (101, [6,8,12]),
    (103, [6,10]),
    (107, [6]),
    (109, [10]),
    (113, [2])]
  have hw : 31964081287196888554640742530273949712805599189441373009521636182430667982828077742788853029807931798207106885718293402541861369758591699412090677759187666930105491469725350718941073722934985042092154205321144030 =
      primorial 511 := by decide +kernel
  have hcover : ∀ i : Fin 116, i.val.Prime → i.val ∈ tests.map Prod.fst := by
    dsimp only [tests]
    decide +kernel
  have hprime : ∀ t ∈ tests, ∀ c ∈ t.2, (t.1*c+1).Prime := by
    dsimp only [tests]
    decide +kernel
  have ok := verifiedTable 511 _ 116 tests hw hcover hprime
  constructor
  · exact verifiedRange _ ok perrin (fun i => by rw [perrin]) 16 2545
      (by decide +kernel) n hn (by omega) y p hy hp
  · exact verifiedRange _ ok padovan (fun i => by rw [padovan]) 16 2545
      (by decide +kernel) n hn (by omega) y p hy hp

/-! Reduction to prime exponents and exact treatment of the initial segment. -/

theorem primePower (y k : ℕ) (hy : 2 ≤ y) (hk : 2 ≤ k) :
    ∃ z p : ℕ, 2 ≤ z ∧ p.Prime ∧ y^k = z^p := by
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  obtain ⟨a,rfl⟩ := d
  have ha : 1 ≤ a := by
    by_contra! h
    have : a = 0 := by omega
    simp [this] at hk
  exact ⟨y^a,p,hy.trans (by simpa using (Nat.pow_le_pow_right (show 0 < y by omega) ha)),hp,
    by rw [mul_comm p a,pow_mul]⟩

theorem earlyPower (n y k : ℕ) (hn : n < 16) (hy : 2 ≤ y) (hk : 2 ≤ k) :
    perrin n ≠ y^k ∧ (padovan n = y^k →
      (n, y, k) ∈ ({(6, 2, 2), (9, 3, 2), (11, 2, 4), (11, 4, 2), (15, 7, 2)} :
        Finset (ℕ × ℕ × ℕ))) := by
  have limits : ∀ i : Fin 16, perrin i.val ≤ 68 ∧ padovan i.val ≤ 68 := by decide +kernel
  obtain ⟨hr,hp⟩ : perrin n ≤ 68 ∧ padovan n ≤ 68 := limits ⟨n,hn⟩
  by_cases hv : y^k ≤ 68
  · have byy : y < 9 := by
      by_contra! h
      have b := (Nat.pow_le_pow_left h 2).trans
        ((Nat.pow_le_pow_right (show 0 < y by omega) hk).trans hv)
      exact (by decide : ¬ (9:ℕ)^2 ≤ 68) b
    have bkk : k < 7 := by
      by_contra! h
      have b := (Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) h).trans
        ((Nat.pow_le_pow_left hy k).trans hv)
      exact (by decide : ¬ (2:ℕ)^7 ≤ 68) b
    have table : ∀ i : Fin 16, ∀ a : Fin 9, ∀ b : Fin 7, 2 ≤ a.val → 2 ≤ b.val →
        perrin i.val ≠ a.val^b.val ∧ (padovan i.val = a.val^b.val →
          (i.val,a.val,b.val) ∈ ({(6,2,2),(9,3,2),(11,2,4),(11,4,2),(15,7,2)} :
            Finset (ℕ × ℕ × ℕ))) := by decide +kernel
    exact table ⟨n,hn⟩ ⟨y,byy⟩ ⟨k,bkk⟩ hy hk
  · exact ⟨by omega,fun h => False.elim (by omega)⟩

theorem solutions (n y k : ℕ)
    (h : (n, y, k) ∈ ({(6, 2, 2), (9, 3, 2), (11, 2, 4), (11, 4, 2), (15, 7, 2)} :
      Finset (ℕ × ℕ × ℕ))) : padovan n = y^k := by
  simp only [Finset.mem_insert,Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

theorem boundedPowers (n y k : ℕ) (hn : n ≤ 2560) (hy : 2 ≤ y) (hk : 2 ≤ k) :
    perrin n ≠ y^k ∧ (padovan n = y^k ↔
      (n, y, k) ∈ ({(6, 2, 2), (9, 3, 2), (11, 2, 4), (11, 4, 2), (15, 7, 2)} :
        Finset (ℕ × ℕ × ℕ))) := by
  by_cases h : n < 16
  · obtain ⟨a,b⟩ := earlyPower n y k h hy hk
    exact ⟨a, b, solutions n y k⟩
  obtain ⟨z,p,hz,hp,r⟩ := primePower y k hy hk
  obtain ⟨a,b⟩ := finitePrimeExclusion n z p (by omega) hn hz hp
  exact ⟨fun e => a (e.trans r),fun e => (b (e.trans r)).elim,solutions n y k⟩

/-! Period sieve.  A shift is represented by the three coordinates of
X^n modulo X^3 - X - 1 and q.  Repeated squaring avoids evaluating large
recurrence terms. -/

theorem shiftSquare {u : ℕ → ℕ} (hu : ∀ t, u (t+3) = u (t+1) + u t)
    {q n x y z : ℕ}
    (h : ∀ t, u (n+t) ≡ x*u t + y*u (t+1) + z*u (t+2) [MOD q]) (t : ℕ) :
    u (2*n+t) ≡ ((x*x+2*y*z)%q)*u t + ((2*x*y+2*y*z+z*z)%q)*u (t+1) +
      ((2*x*z+y*y+z*z)%q)*u (t+2) [MOD q] := by
  rw [two_mul n, Nat.add_assoc n n t]
  refine (h (n+t)).trans ?_
  refine (((h t).mul_left x |>.add ((h (t+1)).mul_left y)).add
    ((h (t+2)).mul_left z)).trans ?_
  have h₄ : u (t+4) = u (t+2) + u (t+1) := hu (t+1)
  refine Nat.ModEq.trans ?_
    ((((Nat.mod_modEq (x*x+2*y*z) q).symm.mul_right (u t)).add
      ((Nat.mod_modEq (2*x*y+2*y*z+z*z) q).symm.mul_right (u (t+1)))).add
      ((Nat.mod_modEq (2*x*z+y*y+z*z) q).symm.mul_right (u (t+2))))
  simp only [Nat.add_assoc, Nat.reduceAdd, h₄, hu t]
  unfold Nat.ModEq
  congr 1
  ring

theorem shiftOne {u : ℕ → ℕ} (hu : ∀ t, u (t+3) = u (t+1) + u t)
    {q n x y z : ℕ}
    (h : ∀ t, u (n+t) ≡ x*u t + y*u (t+1) + z*u (t+2) [MOD q]) (t : ℕ) :
    u (n+1+t) ≡ z*u t + ((x+z)%q)*u (t+1) + y*u (t+2) [MOD q] := by
  rw [show n+1+t = n+(t+1) by omega]
  refine (h (t+1)).trans ?_
  refine Nat.ModEq.trans ?_
    (((Nat.mod_modEq (x+z) q).symm.mul_right (u (t+1))).add_left (z*u t) |>.add_right (y*u (t+2)))
  simp only [Nat.add_assoc, Nat.reduceAdd, hu t]
  unfold Nat.ModEq
  congr 1
  ring

theorem shiftEvaluator :
    let square := fun (q : ℕ) (v : ℕ × ℕ × ℕ) =>
      let x := v.1
      let y := v.2.1
      let z := v.2.2
      ((x*x+2*y*z)%q,(2*x*y+2*y*z+z*z)%q,(2*x*z+y*y+z*z)%q)
    let loop := fun q : ℕ =>
      Nat.rec (motive := fun _ => ℕ → ℕ × ℕ × ℕ) (fun _ => (1,0,0))
        (fun _ prev n =>
          let v := square q (prev (n/2))
          if n%2 = 0 then v else (v.2.2,(v.1+v.2.2)%q,v.2.1))
    let coeff := fun q n : ℕ => loop q (n.log2+1) n
    ∀ u : ℕ → ℕ, (∀ t, u (t+3) = u (t+1) + u t) → ∀ q n t,
      u (n+t) ≡ (coeff q n).1*u t + (coeff q n).2.1*u (t+1) +
        (coeff q n).2.2*u (t+2) [MOD q] := by
  intro square loop coeff u hu q
  have calcLoop : ∀ b n : ℕ, n < 2^b → ∀ t,
      u (n+t) ≡ (loop q b n).1*u t + (loop q b n).2.1*u (t+1) +
        (loop q b n).2.2*u (t+2) [MOD q] := by
    intro b
    induction b with
    | zero =>
      intro n hn t
      have h : n = 0 := by simpa using hn
      subst n
      simp [loop, Nat.ModEq]
    | succ b ih =>
      intro n hn
      rw [pow_succ] at hn
      have h := shiftSquare hu (ih (n/2) ((Nat.div_lt_iff_lt_mul (by decide)).mpr hn))
      let v := square q (loop q b (n/2))
      by_cases he : n%2 = 0
      · have e : loop q (b+1) n = v := if_pos he
        rw [e]
        intro t
        rw [show n+t = 2*(n/2)+t by omega]
        exact h t
      · have e : loop q (b+1) n = (v.2.2,(v.1+v.2.2)%q,v.2.1) := if_neg he
        rw [e]
        intro t
        rw [show n+t = 2*(n/2)+1+t by omega]
        exact shiftOne hu h t
  exact fun n => calcLoop (n.log2+1) n Nat.lt_log2_self

theorem periodicValue {u : ℕ → ℕ} {q d : ℕ}
    (shift : ∀ t, u (d+t) ≡ u t [MOD q]) (n : ℕ) :
    u n ≡ u (n%d) [MOD q] := by
  suffices h : ∀ j : ℕ, u (n%d+d*j) ≡ u (n%d) [MOD q] by
    simpa only [Nat.mod_add_div] using h (n/d)
  intro j
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    rw [Nat.mul_succ, show n%d+(d*j+d) = d+(n%d+d*j) by omega]
    exact (shift _).trans ih

theorem modularPowers :
    let loop := fun q x : ℕ =>
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1%q)
        (fun _ prev n => ((prev (n/64))^64 * x^(n%64))%q)
    let powm := fun q x n : ℕ => loop q x (n.log2/6+1) n
    ∀ q x n : ℕ, powm q x n = x^n%q := by
  intro loop powm q x
  have bound : ∀ b n : ℕ, n < 64^b → loop q x b n = x^n%q := by
    intro b
    induction b with
    | zero =>
      intro n hn
      have h : n = 0 := by simpa using hn
      rw [h,pow_zero]
      rfl
    | succ b ih =>
      intro n hn
      rw [pow_succ] at hn
      have h := ih (n/64) ((Nat.div_lt_iff_lt_mul (by decide)).mpr hn)
      change ((loop q x b (n/64))^64 * x^(n%64))%q = x^n%q
      rw [h]
      have hm := ((Nat.mod_modEq (x^(n/64)) q).pow 64).mul_right (x^(n%64))
      have ex : n/64*64+n%64 = n := by omega
      rw [← pow_mul, ← pow_add, ex] at hm
      exact hm
  intro n
  apply bound (n.log2/6+1) n
  rw [show 64 = (2:ℕ)^6 by decide, ← pow_mul]
  exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem factorialPrime (q : ℕ) (h : 2 ≤ q) (hg : q.gcd q.sqrt.factorial = 1) :
    q.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h, ?_⟩
  intro d hd hs hdiv
  have v := Nat.dvd_gcd hdiv (Nat.dvd_factorial (by omega : 0 < d) hs)
  rw [hg, Nat.dvd_one] at v
  omega

theorem residueChecks (powm : ℕ → ℕ → ℕ → ℕ)
    (hpow : ∀ q x n : ℕ, powm q x n = x^n%q)
    (coeff : ℕ → ℕ → ℕ × ℕ × ℕ)
    (hc : ∀ u : ℕ → ℕ, (∀ t, u (t+3) = u (t+1) + u t) → ∀ q n t,
      u (n+t) ≡ (coeff q n).1*u t + (coeff q n).2.1*u (t+1) +
        (coeff q n).2.2*u (t+2) [MOD q])
    (u : ℕ → ℕ) (hu : ∀ t, u (t+3) = u (t+1) + u t)
    (n y e : ℕ) (power : u n = y^e) :
    let valid := fun (D : ℕ) (z : ℕ × ℕ) =>
      let d := z.1
      let q := z.2
      decide (d ∣ D ∧ (if q ≤ 64 then 0 < q else
        q.gcd q.sqrt.factorial = 1 ∧ e*((q-1)/e)+1 = q) ∧
        coeff q d = (1,0,0))
    let passes := fun (r : ℕ) (z : ℕ × ℕ) =>
      let q := z.2
      let v := coeff q (r%z.1)
      let b := (v.1*u 0 + v.2.1*u 1 + v.2.2*u 2)%q
      if q ≤ 64 then (List.range q).any (fun a => decide (b = a^e%q))
      else decide (b = 0 ∨ powm q b ((q-1)/e) = 1)
    ∀ D z r, valid D z = true → r = n%D → passes r z = true := by
  intro valid passes D z r hz hr
  subst r
  obtain ⟨d,q⟩ := z
  change decide (d ∣ D ∧ (if q ≤ 64 then 0 < q else
        q.gcd q.sqrt.factorial = 1 ∧ e*((q-1)/e)+1 = q) ∧
        coeff q d = (1,0,0)) = true at hz
  obtain ⟨hd,hq,identity⟩ := of_decide_eq_true hz
  have shift : ∀ t, u (d+t) ≡ u t [MOD q] := by
    intro t
    have h := hc u hu q d t
    simpa only [identity, one_mul,zero_mul, add_zero] using h
  have vf := hc u hu q ((n%D)%d) 0
  rw [Nat.mod_mod_of_dvd n hd, Nat.add_zero] at vf
  have v := vf.symm.trans (periodicValue shift n).symm
  rw [power] at v
  dsimp only [passes]
  rw [Nat.mod_mod_of_dvd n hd]
  split
  next ht =>
    rw [if_pos ht] at hq
    refine List.any_eq_true.mpr ⟨y%q, List.mem_range.mpr (Nat.mod_lt y hq), ?_⟩
    exact decide_eq_true (v.trans ((Nat.mod_modEq y q).pow e).symm)
  next ht =>
    rw [if_neg ht] at hq
    rw [hpow]
    exact decide_eq_true (eulerResidue (factorialPrime q (by omega) hq.1) hq.2 v)

theorem liftedResidue (n M f : ℕ) (hm : 0 < M) (hf : 0 < f) (S : List ℕ)
    (h : n%M ∈ S) : n%(M*f) ∈ S.flatMap (fun r =>
      (List.range f).map (fun j => r+M*j)) := by
  let a := n%(M*f)
  have ha : a < M*f := Nat.mod_lt _ (Nat.mul_pos hm hf)
  have har : a%M = n%M := Nat.mod_mod_of_dvd n (dvd_mul_right _ _)
  refine List.mem_flatMap.mpr ⟨a%M, by rwa [har], List.mem_map.mpr ⟨a/M,?_,?_⟩⟩
  · exact List.mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr (by rwa [Nat.mul_comm]))
  · exact Nat.mod_add_div a M

theorem liftSieve (n : ℕ) (valid passes : ℕ → ℕ × ℕ → Bool)
    (check : ∀ D z r, valid D z = true → r = n%D → passes r z = true) :
    let update := fun (s : ℕ × List ℕ) (stage : ℕ × List (ℕ × ℕ)) =>
      let f := stage.1
      let D := s.1*f
      if 0 < f ∧ stage.2.all (valid D) = true then
        (D,(s.2.flatMap (fun r => (List.range f).map (fun j => r+s.1*j))).filter
          (fun r => stage.2.all (passes r)))
      else s
    ∀ (stages : List (ℕ × List (ℕ × ℕ))) (s : ℕ × List ℕ),
      0 < s.1 → n%s.1 ∈ s.2 →
      0 < (stages.foldl update s).1 ∧
        n%(stages.foldl update s).1 ∈ (stages.foldl update s).2 := by
  intro update stages
  induction stages with
  | nil => exact fun _ hm hn => ⟨hm,hn⟩
  | cons a tail ih =>
    intro s hm hn
    have h : 0 < (update s a).1 ∧ n%(update s a).1 ∈ (update s a).2 := by
      dsimp only [update]
      split
      next h =>
        refine ⟨Nat.mul_pos hm h.1, List.mem_filter.mpr ⟨liftedResidue n _ _ hm h.1 _ hn,?_⟩⟩
        exact List.all_eq_true.mpr fun z hz => check _ z _ (List.all_eq_true.mp h.2 z hz) rfl
      next => exact ⟨hm,hn⟩
    exact ih _ h.1 h.2

theorem certifiedLifts (n : ℕ)
    (update : ℕ × List ℕ → ℕ × List (ℕ × ℕ) → ℕ × List ℕ)
    (ok : ∀ (stages : List (ℕ × List (ℕ × ℕ))) (s : ℕ × List ℕ),
      0 < s.1 → n%s.1 ∈ s.2 →
      0 < (stages.foldl update s).1 ∧
        n%(stages.foldl update s).1 ∈ (stages.foldl update s).2)
    (M : ℕ) (S : List ℕ) (hm : 0 < M) (h : n%M ∈ S)
    (stages : List (ℕ × List (ℕ × ℕ))) (D : ℕ) (T : List ℕ)
    (data : stages.foldl update (M,S) = (D,T)) : n%D ∈ T := by
  have h' := (ok stages (M,S) hm h).2
  rw [data] at h'
  exact h'

/-! Checking the low prime exponents. Period lifting uses small lists of
period and modulus pairs. Each period and each discarded lift is checked
in the kernel. The modular approach is inspired by @PythonProgrammer77. -/

theorem oddPerrinResidues (n y : ℕ) (ho : n%2 = 1) (he : perrin n = y^2) :
    n%899510451840 ∈ ([1,899510451835] : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator perrin (fun _ => by rw [perrin]) n y 2 he
  have valid := liftSieve n _ _ aux
  have h₀ : n%2 ∈ ([1] : List ℕ) := by simp [ho]
  have h₁ := certifiedLifts n _ valid 2 _ (by decide) h₀
    [
        (12,[(24,5)]),
        (2,[(48,7)]),
        (5,[(120,11)])]
    240 [1,49,97,29,125,173,61,157,205,17,65,209,139,187,235,71,167,215] (by decide +kernel)
  have h₂ := certifiedLifts n _ valid 240 _ (by decide) h₁
    [
        (14,[(210,211),(224,449),(3360,3361)])]
    3360 [1,1681,3169,2017,2497,2669,2909,1325,653,893,3293,1501,1597,257,2657,3089,1099,2539,1387,1867,1675,3355,887,695,1895] (by decide +kernel)
  have h₃ := certifiedLifts n _ valid 3360 _ (by decide) h₂
    [
        (33,[(231,463),(231,43),(288,17),(3960,89),(4620,9241),(180,19),(990,991)])]
    110880 [1,14765,105485,90977,1099,54859,91819,101899,2539,12619,86539,5227,55435,110875,84695] (by decide +kernel)
  have h₄ := certifiedLifts n _ valid 110880 _ (by decide) h₃
    [
        (17,[(4488,67),(1785,3571),(5236,5237),(2380,2381),(6120,6121),(1870,1871),(16830,16831)])]
    1884960 [1,942475,1884955] (by decide +kernel)
  have h₅ := certifiedLifts n _ valid 1884960 _ (by decide) h₄
    [
        (7,[(882,883),(4998,4999)]),
        (23,[(391,137),(690,691),(6762,6763),(828,829)])]
    303478560 [1,151739275,303478555] (by decide +kernel)
  have h₆ := certifiedLifts n _ valid 303478560 _ (by decide) h₅
    [
        (13,[(13,3),(598,599),(2392,2393),(11466,11467)]),
        (6,[(1404,53),(3136,97),(270,271),(8640,8641)]),
        (38,[(1368,37),(4256,113),(23598,23599),(7296,191),(1026,2053),(4992,4993)])]
    899510451840 [1,899510451835] (by decide +kernel)
  exact h₆

theorem oddPerrinLongStep1 (n y : ℕ) (he : perrin n = y^2)
    (h : n%899510451840 ∈ ([1,899510451835] : List ℕ)) :
    n%1645622888775465600 ∈ ([1,1645622888775465595] : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator perrin (fun _ => by rw [perrin]) n y 2 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 899510451840 _ (by decide) h
    [
        (11,[(726,1453),(3388,3389),(27830,55661)]),
        (5,[(100,101),(1150,1151),(3800,19001),(5850,5851)]),
        (29,[(58,59),(725,1451),(3306,3307),(4930,4931)]),
        (37,[(111,223),(925,149),(592,593),(1480,1481),(2886,2887),(15318,15319)]),
        (31,[(403,1613),(930,61),(1116,1117),(7068,7069),(6138,12277),(8866,8867)])]
    _ _ (by decide +kernel)

theorem oddPerrinLongStep2 (n y : ℕ) (he : perrin n = y^2)
    (h : n%1645622888775465600 ∈ ([1,1645622888775465595] : List ℕ)) :
    n%1872644794396484956848000 ∈ ([1,1872644794396484956847995] : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator perrin (fun _ => by rw [perrin]) n y 2 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 1645622888775465600 _ (by decide) h
    [
        (13,[(4732,4733),(11830,11831),(8619,17239),(9633,19267),(54418,54419)]),
        (7,[(7546,7547),(24696,24697),(21266,42533),(54880,54881)]),
        (5,[(7000,21001),(27750,27751),(7125,114001)]),
        (61,[(183,13),(2257,47),(1708,15373),(8052,8053),(12688,12689),(14518,14519)]),
        (41,[(410,1231),(820,821),(2296,83),(2706,2707),(5658,5659),(6970,6971),(10168,10169),(15990,15991),(32062,32063)])]
    _ _ (by decide +kernel)

theorem oddPerrinLongStep3 (n y : ℕ) (he : perrin n = y^2)
    (h : n%1872644794396484956848000 ∈ ([1,1872644794396484956847995] : List ℕ)) :
    n%1732508954888551031269393492176000 ∈ ([1,1732508954888551031269393492175995] : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator perrin (fun _ => by rw [perrin]) n y 2 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 1872644794396484956848000 _ (by decide) h
    [
        (53,[(1696,1697),(2862,107),(2968,2969),(3922,3923),(7950,7951),(4240,12721),(15582,15583),(12296,24593)]),
        (67,[(871,29),(5226,5227),(5896,5897),(8911,163),(7638,7639),(7370,22111),(9112,27337)]),
        (43,[(172,173),(3655,14621),(7740,7741),(13416,13417),(9030,18061),(29670,29671),(31476,31477)]),
        (83,[(166,167),(996,997),(1162,1163),(7968,31873),(9296,18593),(14940,29881),(31540,31541)]),
        (73,[(876,877),(3358,3359),(6132,293),(4964,9929),(8322,24967),(8395,33581),(18250,18251),(30222,30223)])]
    _ _ (by decide +kernel)

theorem oddPerrinLongStep4 (n y : ℕ) (he : perrin n = y^2)
    (h : n%1732508954888551031269393492176000 ∈ ([1,1732508954888551031269393492175995] : List ℕ)) :
    n%867464813397687522050794638189814630128000 ∈ ([1,867464813397687522050794638189814630127995] : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator perrin (fun _ => by rw [perrin]) n y 2 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 1732508954888551031269393492176000 _ (by decide) h
    [
        (59,[(1180,1181),(1888,1889),(4720,4721),(11800,11801),(13098,13099),(9735,19471),(29146,29147),(33748,33749)]),
        (17,[(13872,13873),(8959,35837),(22542,22543),(18785,37571),(39882,39883),(130050,130051)]),
        (79,[(316,317),(7268,14537),(9796,29389),(17538,17539),(38710,38711),(59092,59093)]),
        (71,[(852,853),(1775,10651),(7952,23857),(12496,12497),(12780,12781),(8591,17183),(19596,19597),(8378,75403)]),
        (89,[(3738,7477),(4272,4273),(9790,9791),(11392,11393),(30260,60521),(46992,46993)])]
    _ _ (by decide +kernel)

theorem oddPerrinLongStep5 (n y : ℕ) (he : perrin n = y^2)
    (h : n%867464813397687522050794638189814630128000 ∈ ([1,867464813397687522050794638189814630127995] : List ℕ)) :
    n%174551775483868894038886252709828564536285524624000 ∈ ([1,174551775483868894038886252709828564536285524623995] : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator perrin (fun _ => by rw [perrin]) n y 2 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 867464813397687522050794638189814630128000 _ (by decide) h
    [
        (101,[(606,607),(808,809),(3636,3637),(7878,7879),(7373,14747),(11110,33331),(23028,23029),(26260,26261)]),
        (97,[(1552,1553),(4462,4463),(6790,6791),(10476,10477),(44620,44621),(38315,76631)]),
        (47,[(1786,1787),(2538,2539),(6768,13537),(16450,16451),(19552,19553),(23829,47659),(31161,62323),(44650,44651)]),
        (23,[(16928,33857),(55545,111091),(68770,68771),(88872,88873),(90988,90989)]),
        (19,[(10830,21661),(31046,155231),(72922,72923),(21299,170393),(253422,253423)])]
    _ _ (by decide +kernel)

theorem oddPerrinLongStep6 (n y : ℕ) (he : perrin n = y^2)
    (h : n%174551775483868894038886252709828564536285524624000 ∈ ([1,174551775483868894038886252709828564536285524623995] : List ℕ)) :
    n%255672062571286239994302658168973991157771738697312584560000 ∈ ([1,255672062571286239994302658168973991157771738697312584559995] : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator perrin (fun _ => by rw [perrin]) n y 2 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 174551775483868894038886252709828564536285524624000 _ (by decide) h
    [
        (5,[(28750,28751),(115000,115001),(122500,122501),(142500,142501)]),
        (113,[(2938,2939),(2825,5651),(3616,3617),(2260,9041),(6328,6329),(16272,16273),(14238,28477),(26668,26669),(29832,29833)]),
        (137,[(1096,1097),(2740,2741),(6028,6029),(9042,9043),(15618,15619),(10275,20551),(21646,21647),(24112,24113)]),
        (127,[(7620,7621),(13462,13463),(18288,18289),(18796,18797),(19558,19559),(33528,33529),(53848,53849)]),
        (149,[(1788,1789),(4619,9239),(10132,10133),(15496,15497),(25628,51257),(40528,40529),(44700,44701)])]
    _ _ (by decide +kernel)

theorem oddPerrinLongStep7 (n y : ℕ) (he : perrin n = y^2)
    (h : n%255672062571286239994302658168973991157771738697312584560000 ∈ ([1,255672062571286239994302658168973991157771738697312584559995] : List ℕ)) :
    n%115790285713072599235606473915289021017701027236399388397348685680000 ∈ ([1,115790285713072599235606473915289021017701027236399388397348685679995] : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator perrin (fun _ => by rw [perrin]) n y 2 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 255672062571286239994302658168973991157771738697312584560000 _ (by decide) h
    [
        (103,[(7210,7211),(8446,8447),(11742,11743),(13596,13597),(17922,17923),(25338,25339),(42642,42643),(46350,46351),(49852,49853)]),
        (107,[(1926,3853),(4922,14767),(9202,9203),(12412,12413),(20758,20759),(36808,36809),(46438,46439),(43121,86243),(68908,68909)]),
        (109,[(6976,6977),(9810,9811),(10246,10247),(26596,26597),(16895,33791),(22563,45127),(16786,50359),(35098,35099),(47742,47743)]),
        (29,[(13456,13457),(34481,68963),(65598,65599),(54665,109331),(37845,151381),(92510,185021),(103443,206887)]),
        (13,[(103259,206519),(166972,166973),(404248,404249),(408642,408643)])]
    _ _ (by decide +kernel)

theorem oddPerrinLongStep8 (n y : ℕ) (he : perrin n = y^2)
    (h : n%115790285713072599235606473915289021017701027236399388397348685680000 ∈ ([1,115790285713072599235606473915289021017701027236399388397348685679995] : List ℕ)) :
    n%120068496273747205725573520771812628289008426427750775797101018322655842640000 ∈ ([1,120068496273747205725573520771812628289008426427750775797101018322655842639995] : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator perrin (fun _ => by rw [perrin]) n y 2 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 115790285713072599235606473915289021017701027236399388397348685680000 _ (by decide) h
    [
        (11,[(23958,47917),(55902,55903),(314116,314117),(354046,354047),(423258,423259)]),
        (31,[(136462,136463),(121086,242173),(294066,294067),(239289,478579),(442060,442061),(470890,470891)]),
        (131,[(4061,8123),(7205,14411),(6943,27773),(23580,23581),(28558,28559),(37990,37991),(57640,57641),(40086,80173)]),
        (139,[(834,1669),(11676,11677),(23908,23909),(25576,25577),(35862,35863),(36696,36697),(56712,56713),(62272,62273),(12788,153457)]),
        (167,[(2338,2339),(26386,26387),(19539,39079),(26720,53441),(29559,59119),(34402,34403),(36072,36073),(49432,49433)])]
    _ _ (by decide +kernel)

theorem oddPerrinLongStep9 (n y : ℕ) (he : perrin n = y^2)
    (h : n%120068496273747205725573520771812628289008426427750775797101018322655842640000 ∈ ([1,120068496273747205725573520771812628289008426427750775797101018322655842639995] : List ℕ)) :
    n%511257540489933015592572604548895990073384041142257763132070193967766388097409360000 ∈ ([1,511257540489933015592572604548895990073384041142257763132070193967766388097409359995] : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator perrin (fun _ => by rw [perrin]) n y 2 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 120068496273747205725573520771812628289008426427750775797101018322655842640000 _ (by decide) h
    [
        (173,[(173,347),(2422,2423),(4152,4153),(21106,21107),(20241,40483),(21798,43597),(40828,40829),(22317,89269),(41174,82349),(51900,103801)]),
        (151,[(15100,15101),(10872,54361),(39562,39563),(55870,55871),(47565,95131),(55719,111439),(72480,72481)]),
        (163,[(2282,18257),(5868,5869),(5216,15649),(13692,13693),(40750,40751),(42380,84761),(61125,122251),(89976,89977),(103668,103669)])]
    _ _ (by decide +kernel)

theorem oddPerrinLongStep10 (n y : ℕ) (he : perrin n = y^2)
    (h : n%511257540489933015592572604548895990073384041142257763132070193967766388097409360000 ∈ ([1,511257540489933015592572604548895990073384041142257763132070193967766388097409359995] : List ℕ)) :
    n%15331079866671621338574474692607744054330567241732883543041388906511410679877014478320000 ∈ ([1,15331079866671621338574474692607744054330567241732883543041388906511410679877014478319995] : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator perrin (fun _ => by rw [perrin]) n y 2 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 511257540489933015592572604548895990073384041142257763132070193967766388097409360000 _ (by decide) h
    [
        (191,[(1910,3821),(3056,6113),(17572,17573),(22156,22157),(17572,70289),(40492,40493),(41256,41257),(23302,233021)]),
        (157,[(7536,7537),(24178,24179),(4710,94201),(30458,60917),(35796,35797),(43018,43019),(46943,93887),(115552,115553)])]
    _ _ (by decide +kernel)

theorem oddPerrinLongStep11 (n y : ℕ) (he : perrin n = y^2)
    (h : n%15331079866671621338574474692607744054330567241732883543041388906511410679877014478320000 ∈ ([1,15331079866671621338574474692607744054330567241732883543041388906511410679877014478319995] : List ℕ)) :
    n%618808376658466652088881522017726373264944685578064378447779580433520069271875935388430160000 ∈ ([1,618808376658466652088881522017726373264944685578064378447779580433520069271875935388430159995] : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator perrin (fun _ => by rw [perrin]) n y 2 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 15331079866671621338574474692607744054330567241732883543041388906511410679877014478320000 _ (by decide) h
    [
        (223,[(2676,2677),(13380,13381),(9143,18287),(16056,16057),(28098,28099),(46830,46831),(56196,56197),(32112,96337)]),
        (181,[(5430,5431),(7602,7603),(25702,25703),(26969,53939),(45612,45613),(56472,56473),(57558,57559),(20272,121633),(155298,155299)])]
    _ _ (by decide +kernel)

theorem oddPerrinLongStep12 (n y : ℕ) (he : perrin n = y^2)
    (h : n%618808376658466652088881522017726373264944685578064378447779580433520069271875935388430160000 ∈ ([1,618808376658466652088881522017726373264944685578064378447779580433520069271875935388430159995] : List ℕ)) :
    n%24259144790141868161840422307660927011105626508716857828288302891735287275665352295032627562480000 ∈ ([1,24259144790141868161840422307660927011105626508716857828288302891735287275665352295032627562479995] : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator perrin (fun _ => by rw [perrin]) n y 2 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 618808376658466652088881522017726373264944685578064378447779580433520069271875935388430160000 _ (by decide) h
    [
        (199,[(11940,11941),(13930,13931),(20298,40597),(47362,47363),(37611,75223),(47163,94327),(77212,77213)]),
        (197,[(7486,7487),(15760,15761),(21276,21277),(4728,89833),(26398,26399),(27580,27581),(27974,55949),(29550,88651),(66586,66587)])]
    _ _ (by decide +kernel)

theorem oddPerrinLongStep13 (n y : ℕ) (he : perrin n = y^2)
    (h : n%24259144790141868161840422307660927011105626508716857828288302891735287275665352295032627562480000 ∈ ([1,24259144790141868161840422307660927011105626508716857828288302891735287275665352295032627562479995] : List ℕ)) :
    n%916243639578868218604550910138045552282448407607727003316620911917950065114604690831087310407307120000 ∈ ([1,916243639578868218604550910138045552282448407607727003316620911917950065114604690831087310407307119995] : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator perrin (fun _ => by rw [perrin]) n y 2 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 24259144790141868161840422307660927011105626508716857828288302891735287275665352295032627562480000 _ (by decide) h
    [
        (179,[(6802,6803),(4654,13963),(8950,8951),(19332,19333),(23628,23629),(4475,89501),(18795,37591),(21122,63367),(56206,56207),(91290,91291),(134608,134609)]),
        (211,[(6119,12239),(15192,15193),(21522,21523),(23632,23633),(28696,28697),(32283,64567),(35448,35449),(101280,101281),(103390,103391)])]
    _ _ (by decide +kernel)

theorem oddPerrinLong (n y : ℕ) (ho : n%2 = 1) (he : perrin n = y^2) :
    n%916243639578868218604550910138045552282448407607727003316620911917950065114604690831087310407307120000 ∈ ([1,916243639578868218604550910138045552282448407607727003316620911917950065114604690831087310407307119995] : List ℕ) := by
  have h0 : n%899510451840 ∈ ([1,899510451835] : List ℕ) := oddPerrinResidues n y ho he
  have h1 := oddPerrinLongStep1 n y he h0
  have h2 := oddPerrinLongStep2 n y he h1
  have h3 := oddPerrinLongStep3 n y he h2
  have h4 := oddPerrinLongStep4 n y he h3
  have h5 := oddPerrinLongStep5 n y he h4
  have h6 := oddPerrinLongStep6 n y he h5
  have h7 := oddPerrinLongStep7 n y he h6
  have h8 := oddPerrinLongStep8 n y he h7
  have h9 := oddPerrinLongStep9 n y he h8
  have h10 := oddPerrinLongStep10 n y he h9
  have h11 := oddPerrinLongStep11 n y he h10
  have h12 := oddPerrinLongStep12 n y he h11
  have h13 := oddPerrinLongStep13 n y he h12
  exact h13

theorem padovanSquareSeedStep1 (n y : ℕ) (he : padovan n = y^2)
    (h : n%1 ∈ ([0] : List ℕ)) :
    n%120 ∈ ([0,24,72,112,60,84,108,44,92,116,2,26,50,18,42,90,6,78,102,70,94,118,1,49,97,9,105,17,41,65,89,113,117,11,107,91,115,103,15,63,87,119] : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator padovan (fun _ => by rw [padovan]) n y 2 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 1 _ (by decide) h
    [
        (2,[]),
        (2,[]),
        (2,[]),
        (3,[(24,5)]),
        (5,[(120,11),(120,25)])]
    _ _ (by decide +kernel)

theorem padovanSquareSeedStep2 (n y : ℕ) (he : padovan n = y^2)
    (h : n%120 ∈ ([0,24,72,112,60,84,108,44,92,116,2,26,50,18,42,90,6,78,102,70,94,118,1,49,97,9,105,17,41,65,89,113,117,11,107,91,115,103,15,63,87,119] : List ℕ)) :
    n%10080 ∈ ([0,2512,5872,10072,4980,8340,6708,10068,5204,8564,2684,6044,212,6932,3332,6692,10052,6716,10076,2,3362,6722,642,4002,7362,3330,6690,10050,6,6726,366,3726,7086,3558,6918,1038,4398,7758,4422,7782,2742,6102,9462,3342,6702,10062,3454,6814,8494,4534,7894,2854,6214,3334,10054,6478,838,4198,3358,10078,1,3361,5761,9121,1729,5089,5929,9289,6937,457,3817,6337,9697,9,3369,6129,9489,3129,6489,225,6945,1065,7785,6705,10065,1889,8609,7049,2009,8729,2849,6209,5609,3329,10049,3593,1313,8033,2993,6353,6713,10073,3357,6717,10077,11,3371,1451,4811,3131,6491,10067,3355,10075,6463,6703,10063,15,3375,6735,3327,6687,10047,2879,6239,6479,3359,10079] : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator padovan (fun _ => by rw [padovan]) n y 2 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 120 _ (by decide) h
    [
        (7,[(56,16),(210,211)]),
        (2,[(336,49),(112,32)]),
        (2,[(224,449),(3360,3361),(224,64)]),
        (3,[(288,17),(180,19)])]
    _ _ (by decide +kernel)

theorem padovanSquareSeedStep3 (n y : ℕ) (he : padovan n = y^2)
    (h : n%10080 ∈ ([0,2512,5872,10072,4980,8340,6708,10068,5204,8564,2684,6044,212,6932,3332,6692,10052,6716,10076,2,3362,6722,642,4002,7362,3330,6690,10050,6,6726,366,3726,7086,3558,6918,1038,4398,7758,4422,7782,2742,6102,9462,3342,6702,10062,3454,6814,8494,4534,7894,2854,6214,3334,10054,6478,838,4198,3358,10078,1,3361,5761,9121,1729,5089,5929,9289,6937,457,3817,6337,9697,9,3369,6129,9489,3129,6489,225,6945,1065,7785,6705,10065,1889,8609,7049,2009,8729,2849,6209,5609,3329,10049,3593,1313,8033,2993,6353,6713,10073,3357,6717,10077,11,3371,1451,4811,3131,6491,10067,3355,10075,6463,6703,10063,15,3375,6735,3327,6687,10047,2879,6239,6479,3359,10079] : List ℕ)) :
    n%171360 ∈ ((let m : ℕ := 171360; [0,42832,103312,60472,m-8,65460,m-12,m-28,141116,m-4,2,154562,71202,14082,44322,158562,13410,m-30,6,50406,106902,m-18,33694,97534,147934,119374,127174,m-26,117358,71398,14278,3358,104158,60478,m-2,1,50401,114241,76489,54217,144937,16417,120577,130657,9,131049,73929,53529,37185,108585,m-15,102689,99449,113729,m-31,m-7,114237,57117,m-3,11,23531,114251,134411,65291,m-13,23515,m-5,107503,m-17,15,57135,147855,33567,6687,m-33,66719,13439,m-1]) : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator padovan (fun _ => by rw [padovan]) n y 2 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 10080 _ (by decide) h
    [
        (17,[(306,307),(1785,3571),(2380,2381),(6120,6121),(17136,34273),(2142,2143)])]
    _ _ (by decide +kernel)

theorem padovanSquareSeedStep4 (n y : ℕ) (he : padovan n = y^2)
    (h : n%171360 ∈ ((let m : ℕ := 171360; [0,42832,103312,60472,m-8,65460,m-12,m-28,141116,m-4,2,154562,71202,14082,44322,158562,13410,m-30,6,50406,106902,m-18,33694,97534,147934,119374,127174,m-26,117358,71398,14278,3358,104158,60478,m-2,1,50401,114241,76489,54217,144937,16417,120577,130657,9,131049,73929,53529,37185,108585,m-15,102689,99449,113729,m-31,m-7,114237,57117,m-3,11,23531,114251,134411,65291,m-13,23515,m-5,107503,m-17,15,57135,147855,33567,6687,m-33,66719,13439,m-1]) : List ℕ)) :
    n%1884960 ∈ ((let m : ℕ := 1884960; [0,m-8,m-12,m-28,m-4,2,m-30,6,m-18,m-26,m-2,1,9,m-15,m-31,m-7,m-3,11,m-13,m-5,m-17,15,m-33,m-1]) : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator padovan (fun _ => by rw [padovan]) n y 2 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 171360 _ (by decide) h
    [
        (11,[(231,463),(1870,1871),(990,991),(4620,9241),(4488,67),(3960,89),(231,43),(16830,16831),(5236,5237),(209440,209441)])]
    _ _ (by decide +kernel)

theorem padovanSquareSeedStep5 (n y : ℕ) (he : padovan n = y^2)
    (h : n%1884960 ∈ ((let m : ℕ := 1884960; [0,m-8,m-12,m-28,m-4,2,m-30,6,m-18,m-26,m-2,1,9,m-15,m-31,m-7,m-3,11,m-13,m-5,m-17,15,m-33,m-1]) : List ℕ)) :
    n%216770400 ∈ ((let m : ℕ := 216770400; [0,m-8,m-12,m-28,m-4,2,m-30,6,m-18,130062214,m-26,m-2,1,9,m-15,m-31,m-7,m-3,11,m-13,m-5,m-17,15,m-33,m-1]) : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator padovan (fun _ => by rw [padovan]) n y 2 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 1884960 _ (by decide) h
    [
        (23,[(391,137),(506,23),(690,691),(828,829),(1518,3037),(2346,2347),(3312,3313),(3036,9109),(4830,4831)]),
        (5,[(100,101),(1150,1151),(11550,34651),(18700,18701),(27600,55201)])]
    _ _ (by decide +kernel)

theorem padovanSquareSeedStep6 (n y : ℕ) (he : padovan n = y^2)
    (h : n%216770400 ∈ ((let m : ℕ := 216770400; [0,m-8,m-12,m-28,m-4,2,m-30,6,m-18,130062214,m-26,m-2,1,9,m-15,m-31,m-7,m-3,11,m-13,m-5,m-17,15,m-33,m-1]) : List ℕ)) :
    n%53542288800 ∈ ((let m : ℕ := 53542288800; [0,m-8,m-12,m-28,m-4,2,m-30,6,m-18,m-26,m-2,1,9,m-15,m-31,m-7,m-3,11,m-13,m-5,m-17,15,m-33,m-1]) : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator padovan (fun _ => by rw [padovan]) n y 2 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 216770400 _ (by decide) h
    [
        (13,[(13,3),(598,599),(3120,79),(3536,103),(2392,2393),(3432,3433),(5850,5851),(5850,17551),(11050,33151)]),
        (19,[(1368,37),(1463,2927),(2185,229),(1748,8741),(4256,113),(3800,19001),(2717,48907),(20748,20749)])]
    _ _ (by decide +kernel)

theorem padovanSquareSeedStep7 (n y : ℕ) (he : padovan n = y^2)
    (h : n%53542288800 ∈ ((let m : ℕ := 53542288800; [0,m-8,m-12,m-28,m-4,2,m-30,6,m-18,m-26,m-2,1,9,m-15,m-31,m-7,m-3,11,m-13,m-5,m-17,15,m-33,m-1]) : List ℕ)) :
    n%185524030692000 ∈ ((let m : ℕ := 185524030692000; [0,m-8,m-12,m-28,m-4,2,m-30,6,m-18,m-26,m-2,1,9,m-15,m-31,m-7,m-3,11,m-13,m-5,m-17,15,m-33,m-1]) : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator padovan (fun _ => by rw [padovan]) n y 2 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 53542288800 _ (by decide) h
    [
        (3,[(270,271),(1404,53),(1026,2053),(3672,3673),(8721,17443),(23598,23599)]),
        (7,[(882,883),(1323,2647),(4998,4999),(6762,6763),(5586,11173),(8820,8821),(11466,11467),(44982,44983)]),
        (11,[(726,1453),(3388,3389),(6050,12101),(17424,34849),(27830,55661),(62920,62921),(100188,100189),(130680,130681)]),
        (3,[(810,4051),(2754,8263),(4212,21061),(23166,23167),(409860,409861)]),
        (5,[(7000,21001),(7125,114001),(47250,47251),(38000,76001),(132000,132001),(154000,154001)])]
    _ _ (by decide +kernel)

theorem padovanSquareSeedStep8 (n y : ℕ) (he : padovan n = y^2)
    (h : n%185524030692000 ∈ ((let m : ℕ := 185524030692000; [0,m-8,m-12,m-28,m-4,2,m-30,6,m-18,m-26,m-2,1,9,m-15,m-31,m-7,m-3,11,m-13,m-5,m-17,15,m-33,m-1]) : List ℕ)) :
    n%6864389135604000 ∈ ((let m : ℕ := 6864389135604000; [0,m-8,m-12,m-28,m-4,2,m-30,6,m-18,m-26,m-2,1,9,m-15,m-31,m-7,m-3,11,m-13,m-5,m-17,15,m-33,m-1]) : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator padovan (fun _ => by rw [padovan]) n y 2 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 185524030692000 _ (by decide) h
    [
        (37,[(111,223),(925,149),(592,593),(1480,1481),(2886,2887),(2553,5107),(15318,15319),(11655,23311),(30821,61643)])]
    _ _ (by decide +kernel)

theorem padovanSquareSeedStep9 (n y : ℕ) (he : padovan n = y^2)
    (h : n%6864389135604000 ∈ ((let m : ℕ := 6864389135604000; [0,m-8,m-12,m-28,m-4,2,m-30,6,m-18,m-26,m-2,1,9,m-15,m-31,m-7,m-3,11,m-13,m-5,m-17,15,m-33,m-1]) : List ℕ)) :
    n%48050723949228000 ∈ ((let m : ℕ := 48050723949228000; [0,m-8,m-12,m-28,m-4,2,m-30,6,m-18,m-26,m-2,1,9,m-15,m-31,m-7,m-3,11,m-13,m-5,m-17,15,m-33,m-1]) : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator padovan (fun _ => by rw [padovan]) n y 2 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 6864389135604000 _ (by decide) h
    [
        (7,[(7546,7547),(24696,24697),(34300,34301),(54880,54881),(80262,80263),(34986,174931),(139601,279203)])]
    _ _ (by decide +kernel)

theorem padovanSquareSeedStep10 (n y : ℕ) (he : padovan n = y^2)
    (h : n%48050723949228000 ∈ ((let m : ℕ := 48050723949228000; [0,m-8,m-12,m-28,m-4,2,m-30,6,m-18,m-26,m-2,1,9,m-15,m-31,m-7,m-3,11,m-13,m-5,m-17,15,m-33,m-1]) : List ℕ)) :
    n%5573883978110448000 ∈ ((let m : ℕ := 5573883978110448000; [0,m-8,m-12,m-28,m-4,2,m-30,6,m-18,m-26,m-2,1,9,m-15,m-31,m-7,m-3,11,m-13,m-5,m-17,15,m-33,m-1]) : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator padovan (fun _ => by rw [padovan]) n y 2 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 48050723949228000 _ (by decide) h
    [
        (29,[(58,59),(725,1451),(3306,3307),(4930,4931),(8352,8353),(13920,13921),(9744,19489),(10179,20359),(10353,41413)]),
        (2,[(3136,97),(2112,6337),(5440,5441),(8640,8641),(9280,9281),(13248,13249)]),
        (2,[(7296,191),(4992,4993),(9856,9857),(137088,137089)])]
    _ _ (by decide +kernel)

theorem padovanSquareSeed (n y : ℕ) (he : padovan n = y^2) :
    n%5573883978110448000 ∈ ((let m : ℕ := 5573883978110448000; [0,m-8,m-12,m-28,m-4,2,m-30,6,m-18,m-26,m-2,1,9,m-15,m-31,m-7,m-3,11,m-13,m-5,m-17,15,m-33,m-1]) : List ℕ) := by
  have h0 : n%1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 := padovanSquareSeedStep1 n y he h0
  have h2 := padovanSquareSeedStep2 n y he h1
  have h3 := padovanSquareSeedStep3 n y he h2
  have h4 := padovanSquareSeedStep4 n y he h3
  have h5 := padovanSquareSeedStep5 n y he h4
  have h6 := padovanSquareSeedStep6 n y he h5
  have h7 := padovanSquareSeedStep7 n y he h6
  have h8 := padovanSquareSeedStep8 n y he h7
  have h9 := padovanSquareSeedStep9 n y he h8
  have h10 := padovanSquareSeedStep10 n y he h9
  exact h10

theorem perrinCubeSeedStep1 (n y : ℕ) (he : perrin n = y^3)
    (h : n%1 ∈ ([0] : List ℕ)) :
    n%1349265677760 ∈ ((let m : ℕ := 1349265677760; [1,m-11,m-29,m-2,m-7,m-1]) : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator perrin (fun _ => by rw [perrin]) n y 3 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 1 _ (by decide) h
    [
        (3,[]),
        (7,[]),
        (11,[(231,43),(231,463)]),
        (2,[]),
        (5,[(210,211)]),
        (2,[(4620,9241)]),
        (3,[(180,19),(990,991)]),
        (17,[(306,307),(1785,3571),(2142,2143),(16830,16831)]),
        (2,[(4488,67),(6120,6121)]),
        (2,[(48,7),(17136,34273)]),
        (2,[(3360,3361)]),
        (7,[(882,883),(4998,4999),(8820,8821),(70560,211681)]),
        (3,[(270,271),(1323,2647)]),
        (3,[(810,4051),(2754,8263)]),
        (2,[(3136,97),(2112,6337),(8640,8641)]),
        (23,[(690,691),(828,829),(1518,3037),(3312,3313)]),
        (13,[(3120,79),(3536,103),(3432,3433),(11466,11467),(21528,21529)]),
        (19,[(1368,37),(1026,2053),(2185,229),(5586,11173),(8721,17443)])]
    _ _ (by decide +kernel)

theorem perrinCubeSeedStep2 (n y : ℕ) (he : perrin n = y^3)
    (h : n%1349265677760 ∈ ((let m : ℕ := 1349265677760; [1,m-11,m-29,m-2,m-7,m-1]) : List ℕ)) :
    n%12342171665815992000 ∈ ((let m : ℕ := 12342171665815992000; [1,m-11,m-29,m-2,m-7,m-1]) : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator perrin (fun _ => by rw [perrin]) n y 3 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 1349265677760 _ (by decide) h
    [
        (11,[(726,1453),(17424,34849),(98010,98011)]),
        (5,[(5850,5851),(5850,17551),(11050,33151),(11550,34651)]),
        (31,[(930,61),(1116,1117),(7068,7069),(6138,12277),(8370,25111)]),
        (5,[(7000,21001),(7125,114001),(46500,93001)]),
        (29,[(3306,3307),(8352,8353),(13920,13921),(9744,19489),(10353,41413)]),
        (37,[(111,223),(2886,2887),(2553,5107),(15318,15319),(11655,23311),(24420,24421),(27750,27751)])]
    _ _ (by decide +kernel)

theorem perrinCubeSeed (n y : ℕ) (he : perrin n = y^3) :
    n%12342171665815992000 ∈ ((let m : ℕ := 12342171665815992000; [1,m-11,m-29,m-2,m-7,m-1]) : List ℕ) := by
  have h0 : n%1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 := perrinCubeSeedStep1 n y he h0
  have h2 := perrinCubeSeedStep2 n y he h1
  exact h2

theorem padovanCubeSeedStep1 (n y : ℕ) (he : padovan n = y^3)
    (h : n%1 ∈ ([0] : List ℕ)) :
    n%13860 ∈ ([0,9240,4158,8778,5775,10395,1008,5628,10248,9228,13848,12927,13851,7848,12468,6924,13854,228,9468,1614,8544,9237,13857,1,9241,274,4894,4432,9052,13672,592,5212,1285,12163,1075,5695,2692,7312,11932,11743,2965,11281,4603,9223,13843,745,9985,5155,9775,8620,13240,4234,8854,4003,8623,685,13852,16,10180,3250,2956,12196,5035,9655,7135,11755,3670,8290,9214,13834,1150,5770,1843,13855,6277,7474,11170,4240,8419,4261,8881,8650,2077,6697,9238,13858,2,4607,9227,13847,13853,8081,9236,13856,13859] : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator padovan (fun _ => by rw [padovan]) n y 3 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 1 _ (by decide) h
    [
        (3,[]),
        (7,[]),
        (11,[(231,43),(231,463)]),
        (2,[]),
        (5,[(210,211)]),
        (2,[(4620,9241)]),
        (3,[(990,991),(180,19)])]
    _ _ (by decide +kernel)

theorem padovanCubeSeedStep2 (n y : ℕ) (he : padovan n = y^3)
    (h : n%13860 ∈ ([0,9240,4158,8778,5775,10395,1008,5628,10248,9228,13848,12927,13851,7848,12468,6924,13854,228,9468,1614,8544,9237,13857,1,9241,274,4894,4432,9052,13672,592,5212,1285,12163,1075,5695,2692,7312,11932,11743,2965,11281,4603,9223,13843,745,9985,5155,9775,8620,13240,4234,8854,4003,8623,685,13852,16,10180,3250,2956,12196,5035,9655,7135,11755,3670,8290,9214,13834,1150,5770,1843,13855,6277,7474,11170,4240,8419,4261,8881,8650,2077,6697,9238,13858,2,4607,9227,13847,13853,8081,9236,13856,13859] : List ℕ)) :
    n%1884960 ∈ ((let m : ℕ := 1884960; [0,m-12,m-9,m-6,m-3,1,m-17,m-8,m-26,942475,m-5,942478,m-2,2,942482,m-13,m-7,942476,m-4,942479,m-1]) : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator padovan (fun _ => by rw [padovan]) n y 3 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 13860 _ (by decide) h
    [
        (17,[(1785,3571),(306,307),(2142,2143),(16830,16831)]),
        (2,[(4488,67),(6120,6121)]),
        (2,[(48,7),(314160,314161),(17136,34273)]),
        (2,[(3360,3361)])]
    _ _ (by decide +kernel)

theorem padovanCubeSeedStep3 (n y : ℕ) (he : padovan n = y^3)
    (h : n%1884960 ∈ ((let m : ℕ := 1884960; [0,m-12,m-9,m-6,m-3,1,m-17,m-8,m-26,942475,m-5,942478,m-2,2,942482,m-13,m-7,942476,m-4,942479,m-1]) : List ℕ)) :
    n%1045680900264000 ∈ ((let m : ℕ := 1045680900264000; [0,m-12,m-9,m-6,m-3,1,m-17,m-8,m-26,m-5,m-2,2,m-13,m-7,m-4,m-1]) : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator padovan (fun _ => by rw [padovan]) n y 3 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 1884960 _ (by decide) h
    [
        (23,[(690,691),(828,829),(1518,3037),(2346,2347),(3312,3313),(3036,9109),(3864,11593),(121440,121441),(77280,386401)]),
        (7,[(882,883),(4998,4999),(6762,6763),(8820,8821)]),
        (3,[(270,271),(1323,2647),(3672,3673),(10584,21169),(44982,44983)]),
        (2,[(3136,97),(2112,6337),(8640,8641)]),
        (3,[(810,4051),(2754,8263),(11340,56701),(88128,88129)]),
        (13,[(3120,79),(3536,103),(3432,3433),(4212,21061)]),
        (19,[(1368,37),(1026,2053),(2185,229),(5586,11173),(2717,48907)]),
        (5,[(5850,5851),(5850,17551),(11050,33151),(11550,34651),(27600,55201)]),
        (31,[(930,61),(1116,1117),(7068,7069),(6138,12277),(8370,25111)]),
        (5,[(7000,21001),(7125,114001),(47250,47251),(46500,93001)])]
    _ _ (by decide +kernel)

theorem padovanCubeSeedStep4 (n y : ℕ) (he : padovan n = y^3)
    (h : n%1045680900264000 ∈ ((let m : ℕ := 1045680900264000; [0,m-12,m-9,m-6,m-3,1,m-17,m-8,m-26,m-5,m-2,2,m-13,m-7,m-4,m-1]) : List ℕ)) :
    n%16163089675380648000 ∈ ((let m : ℕ := 16163089675380648000; [0,m-12,m-9,m-6,m-3,1,m-17,m-8,m-26,m-5,m-2,2,m-13,m-7,m-4,m-1]) : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator padovan (fun _ => by rw [padovan]) n y 3 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 1045680900264000 _ (by decide) h
    [
        (13,[(8619,17239),(9633,19267),(24336,24337),(46644,233221),(167310,167311)]),
        (41,[(410,1231),(2706,2707),(5658,5659),(15990,15991),(16728,16729),(4797,76753)]),
        (29,[(3306,3307),(8352,8353),(13920,13921),(9744,19489),(10179,20359),(10353,41413),(25578,25579)])]
    _ _ (by decide +kernel)

theorem padovanCubeSeed (n y : ℕ) (he : padovan n = y^3) :
    n%16163089675380648000 ∈ ((let m : ℕ := 16163089675380648000; [0,m-12,m-9,m-6,m-3,1,m-17,m-8,m-26,m-5,m-2,2,m-13,m-7,m-4,m-1]) : List ℕ) := by
  have h0 : n%1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 := padovanCubeSeedStep1 n y he h0
  have h2 := padovanCubeSeedStep2 n y he h1
  have h3 := padovanCubeSeedStep3 n y he h2
  have h4 := padovanCubeSeedStep4 n y he h3
  exact h4

theorem perrinFifthSeedStep1 (n y : ℕ) (he : perrin n = y^5)
    (h : n%1 ∈ ([0] : List ℕ)) :
    n%963761198400 ∈ ((let m : ℕ := 963761198400; [m-2,1,m-29,m-11,m-7,m-1]) : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator perrin (fun _ => by rw [perrin]) n y 5 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 1 _ (by decide) h
    [
        (2,[]),
        (3,[]),
        (5,[]),
        (7,[(210,211)]),
        (17,[(1785,3571)]),
        (2,[(2380,2381)]),
        (2,[(120,11)]),
        (3,[(6120,6121)]),
        (11,[(990,991),(4620,9241),(16830,16831)]),
        (2,[(314160,314161)]),
        (2,[(3360,3361),(209440,209441)]),
        (2,[(5440,5441)]),
        (5,[(100,101),(11550,34651)]),
        (3,[(270,271),(8640,8641),(91800,91801)]),
        (3,[(810,4051)]),
        (13,[(5850,5851),(5850,17551),(4212,21061),(11050,33151)]),
        (23,[(690,691),(1150,1151),(4830,4831),(5520,5521)]),
        (19,[(1748,8741),(3800,19001),(17290,17291)])]
    _ _ (by decide +kernel)

theorem perrinFifthSeedStep2 (n y : ℕ) (he : perrin n = y^5)
    (h : n%963761198400 ∈ ((let m : ℕ := 963761198400; [m-2,1,m-29,m-11,m-7,m-1]) : List ℕ)) :
    n%1314361138437547200 ∈ ((let m : ℕ := 1314361138437547200; [m-2,1,m-29,m-11,m-7,m-1]) : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator perrin (fun _ => by rw [perrin]) n y 5 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 963761198400 _ (by decide) h
    [
        (29,[(725,1451),(4930,4931),(9280,9281),(13920,13921)]),
        (41,[(410,1231),(820,821),(6970,6971),(15990,15991),(18040,18041)]),
        (31,[(930,61),(8370,25111),(10695,21391),(21700,21701),(23560,23561)]),
        (37,[(1480,1481),(11655,23311),(24420,24421),(20424,102121)])]
    _ _ (by decide +kernel)

theorem perrinFifthSeed (n y : ℕ) (he : perrin n = y^5) :
    n%1314361138437547200 ∈ ((let m : ℕ := 1314361138437547200; [m-2,1,m-29,m-11,m-7,m-1]) : List ℕ) := by
  have h0 : n%1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 := perrinFifthSeedStep1 n y he h0
  have h2 := perrinFifthSeedStep2 n y he h1
  exact h2

theorem padovanFifthSeedStep1 (n y : ℕ) (he : padovan n = y^5)
    (h : n%1 ∈ ([0] : List ℕ)) :
    n%367567200 ∈ ((let m : ℕ := 367567200; [0,m-12,m-6,2,m-4,m-26,m-8,m-2,1,m-17,m-5,m-9,m-3,m-13,m-7,m-1]) : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator padovan (fun _ => by rw [padovan]) n y 5 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 1 _ (by decide) h
    [
        (2,[]),
        (3,[]),
        (5,[]),
        (7,[(210,211)]),
        (17,[(1785,3571)]),
        (2,[(2380,2381)]),
        (2,[(120,11)]),
        (11,[(1870,1871),(4620,9241)]),
        (2,[(314160,314161)]),
        (2,[(3360,3361),(209440,209441)]),
        (3,[(990,991),(16830,16831)]),
        (5,[(100,101),(11550,34651),(18700,18701)]),
        (3,[(270,271),(91800,91801)]),
        (13,[(5850,5851),(5850,17551),(11050,33151)])]
    _ _ (by decide +kernel)

theorem padovanFifthSeedStep2 (n y : ℕ) (he : padovan n = y^5)
    (h : n%367567200 ∈ ((let m : ℕ := 367567200; [0,m-12,m-6,2,m-4,m-26,m-8,m-2,1,m-17,m-5,m-9,m-3,m-13,m-7,m-1]) : List ℕ)) :
    n%3035507085376365600 ∈ ((let m : ℕ := 3035507085376365600; [0,m-12,m-6,2,m-4,m-26,m-8,m-2,1,m-17,m-5,m-9,m-3,m-13,m-7,m-1]) : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator padovan (fun _ => by rw [padovan]) n y 5 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 367567200 _ (by decide) h
    [
        (23,[(690,691),(1150,1151),(4830,4831),(14950,14951)]),
        (19,[(1748,8741),(3800,19001),(17290,17291),(25840,25841)]),
        (7,[(8820,8821),(99960,99961),(135240,135241)]),
        (7,[(34300,34301),(54880,54881),(34986,174931)]),
        (29,[(725,1451),(4930,4931),(13920,13921),(26680,26681)]),
        (31,[(930,61),(8370,25111),(10695,21391),(21700,21701)]),
        (11,[(6050,12101),(27830,55661),(62920,62921),(70180,70181)]),
        (3,[(810,4051),(4212,21061),(93150,186301)]),
        (13,[(11830,11831),(37180,37181),(71825,143651),(148720,148721)])]
    _ _ (by decide +kernel)

theorem padovanFifthSeed (n y : ℕ) (he : padovan n = y^5) :
    n%3035507085376365600 ∈ ((let m : ℕ := 3035507085376365600; [0,m-12,m-6,2,m-4,m-26,m-8,m-2,1,m-17,m-5,m-9,m-3,m-13,m-7,m-1]) : List ℕ) := by
  have h0 : n%1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 := padovanFifthSeedStep1 n y he h0
  have h2 := padovanFifthSeedStep2 n y he h1
  exact h2

theorem perrinSeventhSeedStep1 (n y : ℕ) (he : perrin n = y^7)
    (h : n%1 ∈ ([0] : List ℕ)) :
    n%2453624157600 ∈ ((let m : ℕ := 2453624157600; [1,m-11,m-29,1226812078798,m-2,m-7,m-1]) : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator perrin (fun _ => by rw [perrin]) n y 7 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 1 _ (by decide) h
    [
        (3,[]),
        (7,[]),
        (11,[(231,463),(231,43)]),
        (2,[]),
        (5,[(210,211)]),
        (2,[(4620,9241)]),
        (17,[(1785,3571),(2380,2381),(5236,5237)]),
        (2,[]),
        (2,[(314160,314161)]),
        (2,[(224,449),(209440,209441)]),
        (3,[(17136,34273)]),
        (7,[(882,883),(4998,4999)]),
        (7,[(7546,7547),(24696,24697)]),
        (7,[(14406,14407),(72030,72031)]),
        (5,[(11550,34651),(34300,34301)]),
        (23,[(3864,11593),(4830,4831),(4830,9661)]),
        (11,[(3388,3389),(77924,155849)]),
        (3,[(1323,2647),(44982,44983)])]
    _ _ (by decide +kernel)

theorem perrinSeventhSeedStep2 (n y : ℕ) (he : perrin n = y^7)
    (h : n%2453624157600 ∈ ((let m : ℕ := 2453624157600; [1,m-11,m-29,1226812078798,m-2,m-7,m-1]) : List ℕ)) :
    n%3427185418973316000 ∈ ((let m : ℕ := 3427185418973316000; [1,1142395139657771989,m-11,m-29,1713592709486657998,m-2,m-7,m-1]) : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator perrin (fun _ => by rw [perrin]) n y 7 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 2453624157600 _ (by decide) h
    [
        (3,[(11340,56701)]),
        (19,[(1463,2927),(4256,113),(5586,11173),(30590,91771)]),
        (29,[(9744,19489),(10353,41413),(25578,25579)]),
        (13,[(11466,11467),(17290,17291),(20748,20749),(63336,63337)]),
        (13,[(4732,4733),(11830,11831),(54418,54419)]),
        (5,[(7000,21001),(47250,47251),(432250,432251)])]
    _ _ (by decide +kernel)

theorem perrinSeventhSeed (n y : ℕ) (he : perrin n = y^7) :
    n%3427185418973316000 ∈ ((let m : ℕ := 3427185418973316000; [1,1142395139657771989,m-11,m-29,1713592709486657998,m-2,m-7,m-1]) : List ℕ) := by
  have h0 : n%1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 := perrinSeventhSeedStep1 n y he h0
  have h2 := perrinSeventhSeedStep2 n y he h1
  exact h2

theorem padovanSeventhSeedStep1 (n y : ℕ) (he : padovan n = y^7)
    (h : n%1 ∈ ([0] : List ℕ)) :
    n%921321324000 ∈ ((let m : ℕ := 921321324000; [0,m-12,m-9,m-6,m-3,1,m-17,m-8,m-26,m-5,m-2,2,m-13,m-7,m-4,m-1]) : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator padovan (fun _ => by rw [padovan]) n y 7 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 1 _ (by decide) h
    [
        (3,[]),
        (7,[]),
        (11,[(231,463),(231,43)]),
        (2,[]),
        (5,[(210,211)]),
        (2,[(4620,9241)]),
        (17,[(1785,3571),(2380,2381),(5236,5237)]),
        (2,[]),
        (2,[(314160,314161)]),
        (2,[(224,449),(3360,3361)]),
        (3,[(17136,34273)]),
        (7,[(882,883),(4998,4999),(8820,8821),(99960,99961)]),
        (7,[(7546,7547),(24696,24697),(54880,54881)]),
        (7,[(14406,14407),(72030,72031)]),
        (3,[(1323,2647),(10584,21169),(44982,44983)]),
        (19,[(1463,2927),(4256,113),(5586,11173),(36176,72353)]),
        (5,[(11550,34651),(34300,34301),(56525,113051)]),
        (5,[(7000,21001),(47250,47251),(154000,154001)])]
    _ _ (by decide +kernel)

theorem padovanSeventhSeedStep2 (n y : ℕ) (he : padovan n = y^7)
    (h : n%921321324000 ∈ ((let m : ℕ := 921321324000; [0,m-12,m-9,m-6,m-3,1,m-17,m-8,m-26,m-5,m-2,2,m-13,m-7,m-4,m-1]) : List ℕ)) :
    n%3219477211762812000 ∈ ((let m : ℕ := 3219477211762812000; [0,m-12,m-9,m-6,m-3,1,m-17,m-8,m-26,m-5,m-2,2,m-13,m-7,m-4,m-1]) : List ℕ) := by
  have aux := residueChecks _ modularPowers _ shiftEvaluator padovan (fun _ => by rw [padovan]) n y 7 he
  have valid := liftSieve n _ _ aux
  exact certifiedLifts n _ valid 921321324000 _ (by decide) h
    [
        (23,[(3864,11593),(4830,4831),(4830,9661),(6762,6763)]),
        (13,[(11466,11467),(17290,17291),(20748,20749),(18564,74257),(27027,108109)]),
        (13,[(4732,4733),(11830,11831),(54418,54419),(331240,331241)]),
        (29,[(9744,19489),(10353,41413),(25578,25579)]),
        (31,[(14973,29947),(21700,21701),(28210,28211),(21266,42533)])]
    _ _ (by decide +kernel)

theorem padovanSeventhSeed (n y : ℕ) (he : padovan n = y^7) :
    n%3219477211762812000 ∈ ((let m : ℕ := 3219477211762812000; [0,m-12,m-9,m-6,m-3,1,m-17,m-8,m-26,m-5,m-2,2,m-13,m-7,m-4,m-1]) : List ℕ) := by
  have h0 : n%1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 := padovanSeventhSeedStep1 n y he h0
  have h2 := padovanSeventhSeedStep2 n y he h1
  exact h2

theorem residueBound (n D L : ℕ) (S : List ℕ) (hn : 16 ≤ n) (h : n%D ∈ S)
    (hd : L < D) (hs : S.all (fun r => decide (r < 16 ∨ L < r)) = true) :
    L < n := by
  by_contra! h'
  rw [Nat.mod_eq_of_lt (h'.trans_lt hd)] at h
  have := of_decide_eq_true (List.all_eq_true.mp hs n h)
  omega

theorem smallOddExclusion (n y p : ℕ) (hn : 16 ≤ n) (hn' : n ≤ 10^18)
    (hp : p = 3 ∨ p = 5 ∨ p = 7) : perrin n ≠ y^p ∧ padovan n ≠ y^p := by
  rcases hp with rfl|rfl|rfl
  · constructor
    · intro he
      exact hn'.not_gt (residueBound n _ _ _ hn (perrinCubeSeed n y he) (by decide) (by decide +kernel))
    · intro he
      exact hn'.not_gt (residueBound n _ _ _ hn (padovanCubeSeed n y he) (by decide) (by decide +kernel))
  · constructor
    · intro he
      exact hn'.not_gt (residueBound n _ _ _ hn (perrinFifthSeed n y he) (by decide) (by decide +kernel))
    · intro he
      exact hn'.not_gt (residueBound n _ _ _ hn (padovanFifthSeed n y he) (by decide) (by decide +kernel))
  · constructor
    · intro he
      exact hn'.not_gt (residueBound n _ _ _ hn (perrinSeventhSeed n y he) (by decide) (by decide +kernel))
    · intro he
      exact hn'.not_gt (residueBound n _ _ _ hn (padovanSeventhSeed n y he) (by decide) (by decide +kernel))

theorem perrinSquareBound (n y : ℕ) (hn : 16 ≤ n) (he : perrin n = y^2) :
    10^100 < n := by
  have ho : n%2 = 1 := by
    by_contra h
    exact noEvenIndexSquare (n/2) y (by rw [show 2*(n/2) = n by omega,he])
  exact residueBound n _ _ _ hn (oddPerrinLong n y ho he) (by decide) (by decide +kernel)

theorem padovanSquareBound (n y : ℕ) (hn : 16 ≤ n) (he : padovan n = y^2) :
    10^18 < n :=
  residueBound n _ _ _ hn (padovanSquareSeed n y he) (by decide) (by decide +kernel)

/-! Consequences of the bounds, and the four residual problems. -/

theorem oddPrimeList (p : ℕ) (hp : p.Prime) (h : 2 < p) (h' : p ≤ 7) :
    p = 3 ∨ p = 5 ∨ p = 7 := by
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two h.ne')
  omega

theorem smallPrimeExclusion (n y p : ℕ) (hn : 16 ≤ n) (hn' : n ≤ 10^18)
    (hp : p.Prime) (hl : p ≤ 7) : perrin n ≠ y^p ∧ padovan n ≠ y^p := by
  rcases hp.two_le.eq_or_lt with rfl|h
  · exact ⟨fun e => (show n ≤ 10^100 from hn'.trans (by decide)).not_gt
      (perrinSquareBound n y hn e), fun e => hn'.not_gt (padovanSquareBound n y hn e)⟩
  · exact smallOddExclusion n y p hn hn' (oddPrimeList p hp h hl)

/-- In this range every exponent divisible by 2, 3, 5 or 7 is covered. -/
theorem smallFactorPowers (n y k : ℕ) (hn : n ≤ 10^18) (hy : 2 ≤ y) (hk : 2 ≤ k)
    (hp : ∃ p : ℕ, p.Prime ∧ p ≤ 7 ∧ p ∣ k) :
    perrin n ≠ y^k ∧ (padovan n = y^k ↔
      (n, y, k) ∈ ({(6, 2, 2), (9, 3, 2), (11, 2, 4), (11, 4, 2), (15, 7, 2)} :
        Finset (ℕ × ℕ × ℕ))) := by
  by_cases h : n < 16
  · exact boundedPowers n y k (by omega) hy hk
  obtain ⟨p,hp,hl,t,rfl⟩ := hp
  obtain ⟨a,b⟩ := smallPrimeExclusion n (y^t) p (by omega) hn hp hl
  rw [Nat.mul_comm p t,pow_mul]
  exact ⟨a,fun e => (b e).elim,fun h => by
    have e := solutions n y (t*p) h
    rwa [pow_mul] at e⟩

theorem perrinEvenPowerBound (n y k : ℕ) (hn : n ≤ 10^100)
    (hy : 2 ≤ y) (hk : 2 ≤ k) (hev : 2 ∣ k) : perrin n ≠ y^k := by
  by_cases h : n < 16
  · exact (earlyPower n y k h hy hk).1
  obtain ⟨t,rfl⟩ := hev
  rw [Nat.mul_comm 2 t,pow_mul]
  exact fun e => hn.not_gt (perrinSquareBound n (y^t) (by omega) e)

/-- Odd-index Perrin squares. All divisors obey the restriction modulo seven.
The two surviving index classes correspond to 1 and -5. -/
def H1 : Prop :=
  ∀ n y : ℕ, 2 ≤ y → 10^100 < n →
    (let D : ℕ := 916243639578868218604550910138045552282448407607727003316620911917950065114604690831087310407307120000
     n%D = 1 ∨ n%D = D-5) →
    (∀ d : ℕ, d ∣ n → d%7 = 1 ∨ d%7 = 2 ∨ d%7 = 5 ∨ d%7 = 6) →
    (4 ∣ y → ∃ t j b : ℕ, n = 28*t+1 ∧ 1 ≤ j ∧ Odd b ∧ 8*t = 2^(j*2)*b) →
    perrin n ≠ y^2

/-- Odd prime powers in the Perrin sequence. The exponent is coprime to the
index and every proper divisor with odd cofactor passes a local power test. -/
def H2 : Prop :=
  ∀ n y p : ℕ, 2 ≤ y → p.Prime → 2 < p → 2560 < n → (p ≤ 7 → 10^18 < n) →
    n.Coprime p →
    (∀ d t : ℕ, d < n → n = t*d → Odd t →
      let r := (perrin d : ℤ)
      ∃ z : ℤ, z^p ≡ r [ZMOD r*((r^2-perrin (2*d))/2)-1]) →
    (2 ∣ y → ∃ t j b : ℕ, n = 28*t+1 ∧ 1 ≤ j ∧ Odd b ∧ 8*t = 2^(j*p)*b) →
    perrin n ≠ y^p

/-- Padovan squares after the verified initial segment, with an extra
condition on the five classes where the term is divisible by eight. -/
def H3 : Prop :=
  ∀ n y : ℕ, 2 ≤ y → 10^18 < n →
    (let m : ℕ := 5573883978110448000
     n%m ∈ ([0,m-8,m-12,m-28,m-4,2,m-30,6,m-18,m-26,m-2,1,9,m-15,m-31,m-7,m-3,
       11,m-13,m-5,m-17,15,m-33,m-1] : List ℕ)) →
    (4 ∣ y → ∃ r e t j b : ℕ, (r,e) ∈ ([(1,0),(3,1),(4,0),(8,0),(17,1)] : List (ℕ × ℕ)) ∧
      n+r = 28*t ∧ 1 ≤ j ∧ Odd b ∧ 8*2^e*t = 2^(j*2)*b) →
    padovan n ≠ y^2

/-- Odd prime powers in the Padovan sequence. A multiple index must have
a long step, with an exponent bounded in terms of the base. -/
def H4 : Prop :=
  ∀ n y p : ℕ, 2 ≤ y → p.Prime → 2 < p → 2560 < n → (p ≤ 7 → 10^18 < n) →
    (p ∣ n → 10*p < n ∧ 2*(p-1) < y^2 ∧ (y+1 < perrin (n/p) → 2*p < y)) →
    (2 ∣ y → ∃ r e t j b : ℕ, (r,e) ∈ ([(1,0),(3,1),(4,0),(8,0),(17,1)] : List (ℕ × ℕ)) ∧
      n+r = 28*t ∧ 1 ≤ j ∧ Odd b ∧ 8*2^e*t = 2^(j*p)*b) →
    padovan n ≠ y^p

theorem evenEight (y p : ℕ) (h : 2 ∣ y) (hp : 2 < p) : 8 ∣ y^p :=
  (pow_dvd_pow_of_dvd h 3).trans (pow_dvd_pow y hp)

theorem fourEight (y : ℕ) (h : 4 ∣ y) : 8 ∣ y^2 :=
  (by decide : 8 ∣ (4:ℕ)^2).trans (pow_dvd_pow_of_dvd h 2)

theorem perrinSquares (h : H1) (n y : ℕ) (hy : 2 ≤ y) : perrin n ≠ y^2 := by
  intro e
  by_cases hs : n < 16
  · exact (earlyPower n y 2 hs hy le_rfl).1 e
  have ho : n%2 = 1 := by
    by_contra h'
    exact noEvenIndexSquare (n/2) y (by rw [show 2*(n/2) = n by omega, e])
  have res := oddPerrinLong n y ho e
  simp only [List.mem_cons,List.not_mem_nil,or_false] at res
  exact h n y hy (perrinSquareBound n y (by omega) e) res (perrinSquareDivisors n y e)
    (fun hv => perrinDyadic n y 2 hy e (fourEight y hv)) e

theorem fromH1 (h : H1) : ∀ n y : ℕ, 2 ≤ y → perrin (2*n+1) ≠ y^2 :=
  fun n y hy => perrinSquares h (2*n+1) y hy

theorem fromH2 (h : H2) : ∀ n y p : ℕ, 2 ≤ y → p.Prime → 2 < p → perrin n ≠ y^p := by
  intro n y p hy hp hl e
  have hn : 2560 < n := by
    by_contra! hn
    exact (boundedPowers n y p hn hy hp.two_le).1 e
  have low : p ≤ 7 → 10^18 < n := by
    intro h₇
    by_contra! hi
    exact (smallPrimeExclusion n y p (by omega) hi hp h₇).1 e
  exact h n y p hy hp hl hn low (perrinCoprime n y p hy hp.two_le e)
    (fun d t _ eq ht => perrinDivisorPower n y p hy hp.two_le e d t eq ht)
    (fun hv => perrinDyadic n y p hy e (evenEight y p hv hl)) e

theorem padovanSquares (h : H3) (n y : ℕ) (hy : 2 ≤ y) (hn : 16 ≤ n) :
    padovan n ≠ y^2 := by
  intro e
  exact h n y hy (padovanSquareBound n y hn e) (padovanSquareSeed n y e)
    (fun hv => padovanDyadic n y 2 hy e (fourEight y hv)) e

theorem fromH3 (h : H3) : ∀ n y : ℕ, 2 ≤ y → padovan n = y^2 →
    n = 6 ∨ n = 9 ∨ n = 11 ∨ n = 15 := by
  intro n y hy e
  by_cases hn : n < 16
  · have a := (earlyPower n y 2 hn hy le_rfl).2 e
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at a
    omega
  · exact (padovanSquares h n y hy (by omega) e).elim

theorem fromH4 (h : H4) : ∀ n y p : ℕ, 2 ≤ y → p.Prime → 2 < p → padovan n ≠ y^p := by
  intro n y p hy hp hl e
  have hn : 2560 < n := by
    by_contra! hn
    by_cases hs : n < 16
    · have a := (earlyPower n y p hs hy hp.two_le).2 e
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at a
      have hp4 : p ≠ 4 := fun e4 => (by decide : ¬ Nat.Prime 4) (e4 ▸ hp)
      omega
    · exact (finitePrimeExclusion n y p (by omega) hn hy hp).2 e
  have low : p ≤ 7 → 10^18 < n := by
    intro h₇
    by_contra! hi
    exact (smallPrimeExclusion n y p (by omega) hi hp h₇).2 e
  exact h n y p hy hp hl hn low (padovanMultipleRestriction n y p hy hp.two_le hn e)
    (fun hv => padovanDyadic n y p hy e (evenEight y p hv hl)) e

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_perrin_padovan_perfect_powers.main := by
  intro h₁ h₂ h₃ h₄
  constructor
  · intro n y k hy hk e
    obtain ⟨z,p,hz,hp,r⟩ := primePower y k hy hk
    rcases hp.two_le.eq_or_lt with rfl|h
    · exact perrinSquares h₁ n z hz (e.trans r)
    · exact fromH2 h₂ n z p hz hp h (e.trans r)
  · intro n y k hy hk
    refine ⟨?_,solutions n y k⟩
    intro e
    by_cases hs : n < 16
    · exact (earlyPower n y k hs hy hk).2 e
    obtain ⟨z,p,hz,hp,r⟩ := primePower y k hy hk
    rcases hp.two_le.eq_or_lt with rfl|h
    · exact (padovanSquares h₃ n z hz (by omega) (e.trans r)).elim
    · exact (fromH4 h₄ n z p hz hp h (e.trans r)).elim

end OMA.R_perrin_padovan_perfect_powers_R2
