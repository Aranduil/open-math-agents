import OMAStatements.S_oeis_a285644_c2

open OMA.S_oeis_a285644_c2

namespace A285644

def step (f : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  (65 : ℕ).testBit ((f x y).toNat + 2 * ((f (x-1) y).toNat + (f (x+1) y).toNat +
      (f x (y-1)).toNat + (f x (y+1)).toNat))

def E (k x y : ℤ) : Bool :=
  if (x = 0 ∧ -k ≤ y ∧ y ≤ k) ∨ (y = 0 ∧ -k ≤ x ∧ x ≤ k) ∨
    (3 ≤ k ∧ (x = 1 ∨ x = -1) ∧ (y = 1 ∨ y = -1)) then true else false

def H (k x y : ℤ) : Bool :=
  if (x = 0 ∧ -k-1 ≤ y ∧ y ≤ k+1) ∨ (y = 0 ∧ -k-1 ≤ x ∧ x ≤ k+1) ∨
    (-1 ≤ x ∧ x ≤ 1 ∧ -k ≤ y ∧ y ≤ k) ∨
    (-1 ≤ y ∧ y ≤ 1 ∧ -k ≤ x ∧ x ≤ k) then false else true

def Sym (f : ℤ → ℤ → Bool) : Prop :=
  (∀ x y, f (-x) y = f x y) ∧ (∀ x y, f x y = f y x)

theorem eSym (k : ℤ) : Sym (E k) := by
  constructor <;> intro x y <;> unfold E <;> split <;> split <;> first | rfl | omega

theorem hSym (k : ℤ) : Sym (H k) := by
  constructor <;> intro x y <;> unfold H <;> split <;> split <;> first | rfl | omega

theorem stepSym {f : ℤ → ℤ → Bool} (hf : Sym f) : Sym (step f) := by
  rcases hf with ⟨hn, hs⟩
  constructor
  · intro x y
    unfold step
    rw [show -x - 1 = -(x+1) by omega, show -x+1 = -(x-1) by omega]
    simp only [hn]
    ac_rfl
  · intro x y
    unfold step
    rw [hs x y, hs (x-1) y, hs (x+1) y, hs x (y-1), hs x (y+1)]
    ac_rfl

theorem ordered {f g : ℤ → ℤ → Bool} (hf : Sym f) (hg : Sym g)
    (h : ∀ x y, 0 ≤ y → y ≤ x → f x y = g x y) : f = g := by
  have hy (f : ℤ → ℤ → Bool) (hf : Sym f) (x y : ℤ) : f x (-y) = f x y :=
    (hf.2 _ _).trans ((hf.1 _ _).trans (hf.2 _ _))
  have hx (x y : ℤ) (hX : 0 ≤ x) (hY : 0 ≤ y) : f x y = g x y := by
    by_cases hxy : y ≤ x
    · exact h x y hY hxy
    · rw [hf.2 x y, hg.2 x y]
      exact h y x hX (by omega)
  ext x y
  by_cases hX : 0 ≤ x <;> by_cases hY : 0 ≤ y
  · exact hx x y hX hY
  · rw [← hy f hf x y, ← hy g hg x y]
    exact hx x (-y) hX (by omega)
  · rw [← hf.1 x y, ← hg.1 x y]
    exact hx (-x) y (by omega) hY
  · rw [← hf.1 x y, ← hg.1 x y, ← hy f hf (-x) y, ← hy g hg (-x) y]
    exact hx (-x) (-y) (by omega) (by omega)

set_option maxHeartbeats 0 in
theorem evenStep (k : ℤ) (hk : 0 ≤ k) : step (E k) = H k := by
  apply ordered (stepSym (eSym k)) (hSym k)
  intro x y hy hxy
  have ky : y = 0 ∨ y = 1 ∨ y = 2 ∨ 3 ≤ y := by omega
  have kx : x = 0 ∨ x = 1 ∨ x = 2 ∨ 3 ≤ x := by omega
  have kr : x < k ∨ x = k ∨ x = k+1 ∨ x = k+2 ∨ k+3 ≤ x := by omega
  have kk : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
  rcases ky with hy0|hy1|hy2|hy3 <;> rcases kx with hx0|hx1|hx2|hx3 <;>
    rcases kr with hr0|hr1|hr2|hr3|hr4 <;> rcases kk with hk0|hk1|hk2|hk3 <;>
    first | omega | (simp (disch := omega) only [step, E, H, if_pos, if_neg]; rfl)

set_option maxHeartbeats 0 in
theorem oddStep (k : ℤ) (hk : 0 ≤ k) : step (H k) = E (k+1) := by
  apply ordered (stepSym (hSym k)) (eSym (k+1))
  intro x y hy hxy
  have ky : y = 0 ∨ y = 1 ∨ y = 2 ∨ 3 ≤ y := by omega
  have kx : x = 0 ∨ x = 1 ∨ x = 2 ∨ 3 ≤ x := by omega
  have kr : x < k ∨ x = k ∨ x = k+1 ∨ x = k+2 ∨ k+3 ≤ x := by omega
  have kk : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
  rcases ky with hy0|hy1|hy2|hy3 <;> rcases kx with hx0|hx1|hx2|hx3 <;>
    rcases kr with hr0|hr1|hr2|hr3|hr4 <;> rcases kk with hk0|hk1|hk2|hk3 <;>
    first | omega | (simp (disch := omega) only [step, E, H, if_pos, if_neg]; rfl)

theorem states (k : ℕ) :
    state 65 (2*k) = E k ∧ state 65 (2*k+1) = H k := by
  have he : state 65 (2*k) = E k := by
    induction k with
    | zero =>
      ext x y
      change decide (x = 0 ∧ y = 0) = E 0 x y
      unfold E
      split <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] <;> omega
    | succ k ih =>
      rw [show 2*(k+1) = (2*k+1)+1 by omega]
      change step (step (state 65 (2*k))) = E (↑(k+1) : ℤ)
      rw [ih, evenStep _ (by omega), oddStep _ (by omega), Nat.cast_add, Nat.cast_one]
  exact ⟨he, by change step (state 65 (2*k)) = H k; rw [he, evenStep _ (by omega)]⟩

theorem evenValue (n : ℕ) (hn : 4 < n) (hp : n % 2 = 0) :
    a n = 11 * 10 ^ (n-1) := by
  have hs : state 65 n = E (n/2 : ℕ) := by
    conv_lhs => rw [show n = 2*(n/2) by omega]
    exact (states (n/2)).1
  unfold a digits
  rw [hs]
  calc
    _ = ∑ i ∈ Finset.range (n+1),
      ((if i = 0 then (10:ℤ)^n else 0) + (if i = 1 then (10:ℤ)^(n-1) else 0)) := by
      apply Finset.sum_congr rfl
      intro i hi
      unfold E
      by_cases h0 : i = 0
      · subst i
        split <;> first | omega | simp
      · by_cases h1 : i = 1
        · subst i
          split <;> first | omega | simp
        · simp (disch := omega) [h0, h1]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_range,
        if_pos (by omega : 0 < n+1), if_pos (by omega : 1 < n+1)]
      rw [show (10:ℤ)^n = 10^(n-1)*10 by
        nth_rewrite 1 [show n = (n-1)+1 by omega]
        exact pow_succ _ _]
      ring

def tailSum (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n+1), if 2 ≤ i then 10 ^ (n-i) else 0

theorem tailStep (n : ℕ) (hn : 1 ≤ n) : tailSum (n+1) = 10 * tailSum n + 1 := by
  unfold tailSum
  rw [Finset.sum_range_succ, Finset.mul_sum, if_pos (by omega : 2 ≤ n+1),
    Nat.sub_self, pow_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hil := Finset.mem_range.mp hi
  by_cases h : 2 ≤ i
  · rw [if_pos h, if_pos h, show n+1-i = (n-i)+1 by omega, pow_succ, mul_comm]
  · simp [h]

theorem tailValue (n : ℕ) (hn : 1 ≤ n) : 90 * tailSum n = 10^n - 10 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 1 ≤ n
    · rw [tailStep _ h, pow_succ]
      linear_combination 10 * ih h
    · have : n = 0 := by omega
      subst n
      decide

theorem oddValue (n : ℕ) (hn : 2 < n) (hp : n % 2 = 1) :
    90 * a n = 10 ^ n - 10 := by
  have hs : state 65 n = H (n/2 : ℕ) := by
    conv_lhs => rw [show n = 2*(n/2)+1 by omega]
    exact (states (n/2)).2
  have ht : a n = tailSum n := by
    unfold a digits tailSum
    rw [hs]
    apply Finset.sum_congr rfl
    intro i hi
    unfold H
    by_cases h : 2 ≤ i <;> split <;> first | omega | simp [h]
  rw [ht]
  exact tailValue n (by omega)

theorem recur (n : ℕ) (hn : 8 < n) :
    a n = 101 * a (n-2) - 100 * a (n-4) := by
  by_cases hp : n % 2 = 0
  · rw [evenValue n (by omega) hp, evenValue (n-2) (by omega) (by omega),
        evenValue (n-4) (by omega) (by omega)]
    rw [show n-1 = (n-4-1)+4 by omega, show n-2-1 = (n-4-1)+2 by omega,
      pow_add, pow_add]
    ring
  · have h0 := oddValue n (by omega) (by omega)
    have h2 := oddValue (n-2) (by omega) (by omega)
    have h4 := oddValue (n-4) (by omega) (by omega)
    have p0 : (10:ℤ)^n = 10^(n-4) * 10^4 := by
      nth_rewrite 1 [show n = (n-4)+4 by omega]
      exact pow_add _ _ _
    have p2 : (10:ℤ)^(n-2) = 10^(n-4) * 10^2 := by
      rw [show n-2 = (n-4)+2 by omega, pow_add]
    rw [p0] at h0
    rw [p2] at h2
    have hz : 90 * (a n - (101 * a (n-2) - 100 * a (n-4))) = 0 := by
      linear_combination h0 - 101*h2 + 100*h4
    linarith

theorem init : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 100 ∧ a 3 = 11 ∧ a 4 = 10000 := by
  decide

open PowerSeries in
theorem series :
    (mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X))) =
      1 + X - X ^ 2 - 90 * X ^ 3 + 100 * X ^ 5 + 100000 * X ^ 6 - 100000 * X ^ 8 := by
  have h (c : ℕ) : C (c : ℤ) = (c : ℤ⟦X⟧) := map_natCast C c
  have hd : (1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) =
      (1 - (C 101 : ℤ⟦X⟧) * X^2 + C 100 * X^4) := by
    rw [show (101 : ℤ) = (↑(101 : ℕ) : ℤ) by rfl, h,
      show (100 : ℤ) = (↑(100 : ℕ) : ℤ) by rfl, h]
    norm_num
    ring
  rw [hd, mul_add, mul_sub, mul_one, mul_left_comm (mk a) (C 101),
    mul_left_comm (mk a) (C 100)]
  rw [show (90 : ℤ⟦X⟧) = C 90 from (h 90).symm,
    show (100 : ℤ⟦X⟧) = C 100 from (h 100).symm,
    show (100000 : ℤ⟦X⟧) = C 100000 from (h 100000).symm]
  ext n
  simp only [map_add, map_sub, coeff_one, coeff_X, coeff_X_pow, coeff_C_mul,
    coeff_mul_X_pow', coeff_C_mul_X_pow, coeff_C, coeff_mk]
  by_cases hn : 8 < n
  · have hr := recur n hn
    simp (disch := omega) only [if_pos, if_neg]
    linarith
  · have h5 := oddValue 5 (by decide) (by decide)
    have h6 := evenValue 6 (by decide) (by decide)
    have h7 := oddValue 7 (by decide) (by decide)
    have h8 := evenValue 8 (by decide) (by decide)
    obtain ⟨h0, h1, h2, h3, h4⟩ := init
    have h5' : a 5 = 1111 := by norm_num at h5; omega
    have h6' : a 6 = 1100000 := h6.trans (by norm_num)
    have h7' : a 7 = 111111 := by norm_num at h7; omega
    have h8' : a 8 = 110000000 := h8.trans (by norm_num)
    interval_cases n <;> norm_num [coeff_C, h0, h1, h2, h3, h4, h5', h6', h7', h8']

end A285644

open A285644

theorem OMA.solution : type_of% @OMA.S_oeis_a285644_c2.main := by
  refine ⟨series, evenValue, ?_, recur⟩
  intro n hn hp
  have hz := oddValue n (by omega) hp
  have hq : (90:ℚ) * (a n : ℚ) = 10^n - 10 := by exact_mod_cast hz
  linarith
