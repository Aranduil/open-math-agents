import OMAStatements.S_oeis_a282827_c2

/-!
Proof for oeis-a282827-c2 (two-dimensional Rule 521).

Idea: write s = t + 2 - x - y for the distance of the cell (x, y) of the first quadrant from the edge at time t. A finite table,
indexed by the classes of x, y and s (exact below 16, then modulo 8), gives the state of the cells near the axis and near the
edge; entries that are not needed are left unknown. `good` checks that every known entry is forced by known entries one step
earlier, whatever the unknown ones are, so the table is right at all times. On the x-axis everything is known, hence the number
read there satisfies a linear shift relation, and both claims follow from it and a finite evaluation.
-/

open OMA.S_oeis_a282827_c2

namespace OMA.P_oeis_a282827_c2

/-! ### A general tool for two-dimensional outer-totalistic rules started from one ON cell -/

/-- The next state of a cell. -/
def nx (R : ℕ) (c l r d u : Bool) : Bool :=
  Nat.testBit R (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

/-- The first quadrant of the pattern; the neighbour of a cell on an axis is its mirror image. -/
def q (R : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | t + 1, x, y => nx R (q R t x y) (q R t (x - 1 + (1 - x)) y) (q R t (x + 1) y)
      (q R t x (y - 1 + (1 - y))) (q R t x (y + 1))

lemma q_symm (R : ℕ) : ∀ t x y, q R t x y = q R t y x := by
  intro t
  induction t with
  | zero => intro x y; simp only [q, and_comm]
  | succ t ih =>
    intro x y
    simp only [q, nx]
    rw [ih x y, ih _ y, ih (x + 1) y, ih x _, ih x (y + 1)]
    congr 2; ring

/-- A state on the plane with the same rule is the unfolded quadrant. -/
lemma unfold_q (R : ℕ) (s : ℕ → ℤ → ℤ → Bool) (h0 : ∀ x y, s 0 x y = decide (x = 0 ∧ y = 0))
    (h1 : ∀ t x y, s (t + 1) x y = Nat.testBit R ((s t x y).toNat + 2 * ((s t (x - 1) y).toNat +
      (s t (x + 1) y).toNat + (s t x (y - 1)).toNat + (s t x (y + 1)).toNat))) :
    ∀ t x y, s t x y = q R t x.natAbs y.natAbs := by
  intro t
  induction t with
  | zero =>
    intro x y
    rw [h0, q]
    exact decide_eq_decide.mpr (by omega)
  | succ t ih =>
    intro x y
    rw [h1, q, nx, ih, ih, ih, ih, ih]
    have hx : ((q R t (x - 1).natAbs y.natAbs).toNat + (q R t (x + 1).natAbs y.natAbs).toNat) =
        ((q R t (x.natAbs - 1 + (1 - x.natAbs)) y.natAbs).toNat + (q R t (x.natAbs + 1) y.natAbs).toNat) := by
      rcases lt_trichotomy x 0 with h | h | h
      · rw [show (x - 1).natAbs = x.natAbs + 1 by omega, show (x + 1).natAbs = x.natAbs - 1 + (1 - x.natAbs) by omega,
          Nat.add_comm]
      · subst h; simp
      · rw [show (x - 1).natAbs = x.natAbs - 1 + (1 - x.natAbs) by omega, show (x + 1).natAbs = x.natAbs + 1 by omega]
    have hy : ((q R t x.natAbs (y - 1).natAbs).toNat + (q R t x.natAbs (y + 1).natAbs).toNat) =
        ((q R t x.natAbs (y.natAbs - 1 + (1 - y.natAbs))).toNat + (q R t x.natAbs (y.natAbs + 1)).toNat) := by
      rcases lt_trichotomy y 0 with h | h | h
      · rw [show (y - 1).natAbs = y.natAbs + 1 by omega, show (y + 1).natAbs = y.natAbs - 1 + (1 - y.natAbs) by omega,
          Nat.add_comm]
      · subst h; simp
      · rw [show (y - 1).natAbs = y.natAbs - 1 + (1 - y.natAbs) by omega, show (y + 1).natAbs = y.natAbs + 1 by omega]
    congr 2
    omega

/-- All cases of a bounded check, evaluated by a simple recursion. -/
def allB : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allB n f

lemma allB_iff (n : ℕ) (f : ℕ → Bool) (h : allB n f = true) : ∀ i < n, f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    simp only [allB, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | h'
    · exact ih h.2 i h'
    · rw [h']; exact h.1

/-- Representative of `n` in its class: exact below `K`, then periodic with period `p`. -/
def rp (K p n : ℕ) : ℕ := if n < K then n else K + (n - K) % p

lemma rp_lt (K p n : ℕ) (hp : 0 < p) : rp K p n < K + p := by
  unfold rp
  have := Nat.mod_lt (n - K) hp
  split_ifs <;> omega

lemma rp_add (K p n c : ℕ) : rp K p (rp K p n + c) = rp K p (n + c) := by
  by_cases h : n < K
  · rw [show rp K p n = n from if_pos h]
  · have e : rp K p n = K + (n - K) % p := if_neg h
    rw [e]
    unfold rp
    rw [if_neg (by omega), if_neg (by omega), show K + (n - K) % p + c - K = (n - K) % p + c by omega,
      show n + c - K = n - K + c by omega, Nat.mod_add_mod]

lemma rp_rp (K p n : ℕ) : rp K p (rp K p n) = rp K p n := rp_add K p n 0

lemma rp_per (K p n : ℕ) (h : K ≤ n) : rp K p (n + p) = rp K p n := by
  unfold rp
  rw [if_neg (by omega), if_neg (by omega), show n + p - K = n - K + p by omega, Nat.add_mod_right]

lemma rp_zero (K p n : ℕ) (hK : 0 < K) : (rp K p n == 0) = (n == 0) := by
  by_cases h : n < K
  · rw [show rp K p n = n from if_pos h]
  · have e : rp K p n = K + (n - K) % p := if_neg h
    rw [e, Bool.eq_iff_iff]
    simp only [beq_iff_eq]
    omega

section Tables
variable (R K p kn vl bm : ℕ)

/-- Position of a cell in the table. -/
def pos (a b c : ℕ) : ℕ := (a * (K + p) + b) * (K + p) + c

/-- `b` is compatible with entry `i` (entries not in `kn` are unknown). -/
def ok (i : ℕ) (b : Bool) : Bool := !(Nat.testBit kn i) || (b == Nat.testBit vl i)

/-- `f` holds for every value that is compatible with entry `i`. -/
def opt (i : ℕ) (f : Bool → Bool) : Bool :=
  if Nat.testBit kn i then f (Nat.testBit vl i) else f true && f false

lemma opt_ok (i : ℕ) (f : Bool → Bool) (h : opt kn vl i f = true) (b : Bool) (hb : ok kn vl i b = true) : f b = true := by
  unfold opt at h
  unfold ok at hb
  split_ifs at h with hk
  · rw [hk] at hb
    simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hb
    rw [hb]; exact h
  · rw [Bool.and_eq_true] at h
    cases b
    · exact h.2
    · exact h.1

/-- One entry follows from its neighbours one step earlier. -/
def ck (zx zy zs : Bool) (xl x xr yd y yu s0 s1 s2 : ℕ) : Bool :=
  if !(zx && zy && zs) && Nat.testBit kn (pos K p x y s2) then
    opt kn vl (pos K p x y s1) fun c => opt kn vl (pos K p xr y s0) fun r => opt kn vl (pos K p x yu s0) fun u =>
      (if zx then (fun g => g r) else opt kn vl (pos K p xl y s2)) fun l =>
        (if zy then (fun g => g u) else opt kn vl (pos K p x yd s2)) fun d =>
          (nx R c l r d u == Nat.testBit vl (pos K p x y s2))
  else true

def ckn (x y s : ℕ) : Bool :=
  ck R K p kn vl (x == 0) (y == 0) (s == 0) (rp K p (x - 1)) (rp K p x) (rp K p (x + 1))
    (rp K p (y - 1)) (rp K p y) (rp K p (y + 1)) (rp K p s) (rp K p (s + 1)) (rp K p (s + 2))

/-- All checks of a table. -/
def good : Bool :=
  (allB (K + p + 1) fun x => allB (K + p + 1) fun y => allB (K + p) fun s => ckn R K p kn vl x y s) &&
  (allB (K + p) fun x => allB (K + p) fun y => allB 2 fun s =>
    (x + y + s < 2 : Bool) || ok kn vl (pos K p x y s) (Nat.testBit bm (rp K p (x + y + s)))) &&
  (allB 3 fun x => allB (3 - x) fun y => ok kn vl (pos K p (rp K p x) (rp K p y) (rp K p (2 - x - y))) (x == 0 && y == 0)) &&
  (allB (K + p) fun n => (n < 2 : Bool) || (Nat.testBit bm (rp K p (n + 1)) ==
    nx R (Nat.testBit bm n) (Nat.testBit bm n) (Nat.testBit bm n) (Nat.testBit bm n) (Nat.testBit bm n))) &&
  !(Nat.testBit bm (rp K p 2)) && (2 ≤ K : Bool) && (1 ≤ p : Bool)

variable {R K p kn vl bm}

lemma out (h : good R K p kn vl bm = true) : ∀ t x y, t < x + y → q R t x y = Nat.testBit bm (rp K p (t + 2)) := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h4⟩, h5⟩, hK⟩, hp⟩ := h
  intro t
  induction t with
  | zero =>
    intro x y hxy
    rw [h5, q]
    exact decide_eq_false (by omega)
  | succ t ih =>
    intro x y hxy
    rw [q, ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega)]
    have := allB_iff _ _ h4 (rp K p (t + 2)) (rp_lt K p _ hp)
    have g : ¬ rp K p (t + 2) < 2 := by unfold rp; split_ifs <;> omega
    simp only [g, decide_false, Bool.false_or, beq_iff_eq] at this
    rw [rp_add] at this
    exact this.symm

/-- A table that passes the checks describes the pattern at all times. -/
theorem table (h : good R K p kn vl bm = true) :
    ∀ t x y s, x + y + s = t + 2 → ok kn vl (pos K p (rp K p x) (rp K p y) (rp K p s)) (q R t x y) = true := by
  have hout := out h
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hK⟩, hp⟩ := h
  intro t
  induction t with
  | zero =>
    intro x y s hs
    have := allB_iff _ _ (allB_iff _ _ h3 x (by omega)) y (by omega)
    rw [show s = 2 - x - y by omega, q]
    have e : (x == 0 && y == 0) = decide (x = 0 ∧ y = 0) := by
      rw [Bool.eq_iff_iff]; simp
    rw [← e]; exact this
  | succ t ih =>
    intro x y s hs
    by_cases hs2 : s < 2
    · rw [hout (t + 1) x y (by omega)]
      have := allB_iff _ _ (allB_iff _ _ (allB_iff _ _ h2 (rp K p x) (rp_lt K p _ hp)) (rp K p y) (rp_lt K p _ hp)) s hs2
      have g : ¬ rp K p x + rp K p y + s < 2 := by unfold rp; split_ifs <;> omega
      simp only [g, decide_false, Bool.false_or] at this
      rw [add_assoc, rp_add, show x + (rp K p y + s) = rp K p y + (x + s) by ring, rp_add,
        show y + (x + s) = t + 1 + 2 by omega] at this
      rw [show rp K p s = s from if_pos (by omega)]
      exact this
    · obtain ⟨s, rfl⟩ : ∃ s', s = s' + 2 := ⟨s - 2, by omega⟩
      have key : ckn R K p kn vl x y s = true := by
        obtain ⟨x', hx', x0, x1, x2, x3⟩ : ∃ x', x' < K + p + 1 ∧ (x' == 0) = (x == 0) ∧ rp K p (x' - 1) = rp K p (x - 1) ∧
            rp K p x' = rp K p x ∧ rp K p (x' + 1) = rp K p (x + 1) := by
          rcases x with _ | x
          · exact ⟨0, by omega, rfl, rfl, rfl, rfl⟩
          · refine ⟨rp K p x + 1, by have := rp_lt K p x hp; omega, rfl, rp_rp K p x, rp_add K p x 1, ?_⟩
            rw [add_assoc, rp_add, add_assoc]
        obtain ⟨y', hy', y0, y1, y2, y3⟩ : ∃ y', y' < K + p + 1 ∧ (y' == 0) = (y == 0) ∧ rp K p (y' - 1) = rp K p (y - 1) ∧
            rp K p y' = rp K p y ∧ rp K p (y' + 1) = rp K p (y + 1) := by
          rcases y with _ | y
          · exact ⟨0, by omega, rfl, rfl, rfl, rfl⟩
          · refine ⟨rp K p y + 1, by have := rp_lt K p y hp; omega, rfl, rp_rp K p y, rp_add K p y 1, ?_⟩
            rw [add_assoc, rp_add, add_assoc]
        have := allB_iff _ _ (allB_iff _ _ (allB_iff _ _ h1 x' hx') y' hy') (rp K p s) (rp_lt K p _ hp)
        unfold ckn at this ⊢
        rw [x0, x1, x2, x3, y0, y1, y2, y3, rp_rp, rp_add, rp_add, rp_zero K p s (by omega)] at this
        exact this
      unfold ckn ck at key
      by_cases hk : Nat.testBit kn (pos K p (rp K p x) (rp K p y) (rp K p (s + 2))) = true
      · have z : (!((x == 0) && (y == 0) && (s == 0))) = true := by
          rw [Bool.not_eq_true', Bool.eq_false_iff]
          simp only [ne_eq, Bool.and_eq_true, beq_iff_eq]
          omega
        rw [z, hk, Bool.and_self, if_pos rfl] at key
        have k1 := opt_ok _ _ _ _ key _ (ih x y (s + 1) (by omega))
        have k2 := opt_ok _ _ _ _ k1 _ (ih (x + 1) y s (by omega))
        have k3 := opt_ok _ _ _ _ k2 _ (ih x (y + 1) s (by omega))
        have k4 : (if (y == 0) = true then (fun g : Bool → Bool => g (q R t x (y + 1))) else
            opt kn vl (pos K p (rp K p x) (rp K p (y - 1)) (rp K p (s + 2)))) (fun d =>
              (nx R (q R t x y) (q R t (x - 1 + (1 - x)) y) (q R t (x + 1) y) d (q R t x (y + 1)) ==
                Nat.testBit vl (pos K p (rp K p x) (rp K p y) (rp K p (s + 2))))) = true := by
          rcases x with _ | x
          · exact k3
          · rw [if_neg (by simp)] at k3
            rw [show x + 1 - 1 + (1 - (x + 1)) = x by omega]
            exact opt_ok _ _ _ _ k3 _ (ih x y (s + 2) (by omega))
        have k5 : (nx R (q R t x y) (q R t (x - 1 + (1 - x)) y) (q R t (x + 1) y) (q R t x (y - 1 + (1 - y)))
            (q R t x (y + 1)) == Nat.testBit vl (pos K p (rp K p x) (rp K p y) (rp K p (s + 2)))) = true := by
          rcases y with _ | y
          · exact k4
          · rw [if_neg (by simp)] at k4
            rw [show y + 1 - 1 + (1 - (y + 1)) = y by omega]
            exact opt_ok _ _ _ _ k4 _ (ih x y (s + 2) (by omega))
        unfold ok
        rw [q, k5, Bool.or_true]
      · unfold ok
        rw [Bool.not_eq_true] at hk
        rw [hk]; rfl

end Tables

/-! ### Reading the pattern as a number -/

/-- A plain recursive sum, convenient for evaluation. -/
def sm : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => sm n f + f n

lemma sm_eq (n : ℕ) (f : ℕ → ℤ) : sm n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sm, ih, Finset.sum_range_succ]

/-- The digit sum of a word whose digit `u` depends only on the classes of `u` and `n - u`. -/
def V (f : ℕ → ℕ → ℤ) (B : ℤ) (n : ℕ) : ℤ := sm (n + 1) fun u => f u (n - u) * B ^ u

lemma V_shift (f : ℕ → ℕ → ℤ) (B : ℤ) (K p : ℕ) (h1 : ∀ a b, K ≤ a → f (a + p) b = f a b)
    (h2 : ∀ a b, K ≤ b → f a (b + p) = f a b) (n : ℕ) (hn : 2 * K ≤ n) :
    V f B (n + 2 * p) = (B ^ p + 1) * V f B (n + p) - B ^ p * V f B n := by
  have key : ∀ n, 2 * K ≤ n → V f B (n + p) - B ^ p * V f B n =
      ∑ u ∈ Finset.range (K + p), f u (n + p - u) * B ^ u - B ^ p * ∑ u ∈ Finset.range K, f u (n - u) * B ^ u := by
    intro n hn
    unfold V
    rw [sm_eq, sm_eq]
    have s1 : ∑ u ∈ Finset.range (n + p + 1), f u (n + p - u) * B ^ u = ∑ u ∈ Finset.range (K + p), f u (n + p - u) * B ^ u +
        ∑ v ∈ Finset.range (n + 1 - K), f (K + p + v) (n + p - (K + p + v)) * B ^ (K + p + v) := by
      rw [← Finset.sum_range_add (fun u => f u (n + p - u) * B ^ u), show K + p + (n + 1 - K) = n + p + 1 by omega]
    have s2 : ∑ u ∈ Finset.range (n + 1), f u (n - u) * B ^ u = ∑ u ∈ Finset.range K, f u (n - u) * B ^ u +
        ∑ v ∈ Finset.range (n + 1 - K), f (K + v) (n - (K + v)) * B ^ (K + v) := by
      rw [← Finset.sum_range_add (fun u => f u (n - u) * B ^ u), show K + (n + 1 - K) = n + 1 by omega]
    have e : ∑ v ∈ Finset.range (n + 1 - K), f (K + p + v) (n + p - (K + p + v)) * B ^ (K + p + v) =
        B ^ p * ∑ v ∈ Finset.range (n + 1 - K), f (K + v) (n - (K + v)) * B ^ (K + v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [show K + p + v = K + v + p by ring, h1 _ _ (by omega), show n + p - (K + v + p) = n - (K + v) by omega, pow_add]
      ring
    rw [s1, s2, e]; ring
  have a := key n hn
  have b := key (n + p) (by omega)
  have c : ∑ u ∈ Finset.range (K + p), f u (n + p + p - u) * B ^ u = ∑ u ∈ Finset.range (K + p), f u (n + p - u) * B ^ u := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have := Finset.mem_range.mp hu
    rw [show n + p + p - u = n + p - u + p by omega, h2 _ _ (by omega)]
  have d : ∑ u ∈ Finset.range K, f u (n + p - u) * B ^ u = ∑ u ∈ Finset.range K, f u (n - u) * B ^ u := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have := Finset.mem_range.mp hu
    rw [show n + p - u = n - u + p by omega, h2 _ _ (by omega)]
  rw [c, d] at b
  rw [show n + 2 * p = n + p + p by ring]
  linarith

/-- Coefficients of a product with a polynomial given by its coefficient list. -/
def cv (a : ℕ → ℤ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | d :: _, 0 => d * a 0
  | d :: D, n + 1 => d * a (n + 1) + cv a D n

/-- The polynomial with a given coefficient list. -/
noncomputable def pl : List ℤ → PowerSeries ℤ
  | [] => 0
  | d :: D => PowerSeries.C d + PowerSeries.X * pl D

lemma cv_coeff (a : ℕ → ℤ) (D : List ℤ) : ∀ n, PowerSeries.coeff n (PowerSeries.mk a * pl D) = cv a D n := by
  induction D with
  | nil => intro n; simp [pl, cv]
  | cons d D ih =>
    intro n
    rw [pl, show PowerSeries.mk a * (PowerSeries.C d + PowerSeries.X * pl D) =
      PowerSeries.C d * PowerSeries.mk a + (PowerSeries.mk a * pl D) * PowerSeries.X by ring, map_add, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk]
    rcases n with _ | n
    · simp [cv]
    · rw [PowerSeries.coeff_succ_mul_X, ih, cv]

lemma pl_coeff (N : List ℤ) : ∀ n, PowerSeries.coeff n (pl N) = N.getD n 0 := by
  induction N with
  | nil => intro n; simp [pl]
  | cons d N ih =>
    intro n
    rw [pl, map_add, mul_comm]
    rcases n with _ | n
    · simp
    · rw [PowerSeries.coeff_succ_mul_X, ih, PowerSeries.coeff_C, if_neg (by omega), zero_add]; rfl

lemma gf_of (a : ℕ → ℤ) (D N : List ℤ) (h : ∀ n, cv a D n = N.getD n 0) : PowerSeries.mk a * pl D = pl N := by
  ext n
  rw [cv_coeff, pl_coeff, h]

lemma cv_lin (a : ℕ → ℤ) (Q : ℤ) (n0 P : ℕ) (h : ∀ n, n0 ≤ n → a (n + 2 * P) = (Q + 1) * a (n + P) - Q * a n) (D : List ℤ) :
    ∀ n, n0 + D.length ≤ n → cv a D (n + 2 * P) = (Q + 1) * cv a D (n + P) - Q * cv a D n := by
  induction D with
  | nil => intro n _; simp [cv]
  | cons d D ih =>
    intro n hn
    rw [List.length_cons] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show n + 1 + 2 * P = n + 2 * P + 1 by ring, show n + 1 + P = n + P + 1 by ring, cv, cv, cv, ih n (by omega),
      show n + 2 * P + 1 = n + 1 + 2 * P by ring, h _ (by omega), show n + 1 + P = n + P + 1 by ring]
    ring

lemma zero_of (c : ℕ → ℤ) (Q : ℤ) (n0 P : ℕ) (hP : 0 < P) (h : ∀ n, n0 ≤ n → c (n + 2 * P) = (Q + 1) * c (n + P) - Q * c n)
    (h0 : ∀ n, n0 ≤ n → n < n0 + 2 * P → c n = 0) : ∀ n, n0 ≤ n → c n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h' : n < n0 + 2 * P
    · exact h0 n hn h'
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 * P := ⟨n - 2 * P, by omega⟩
      rw [h m (by omega), ih m (by omega) (by omega), ih (m + P) (by omega) (by omega)]
      ring

/-- The product identity, from the shift relation and a finite check. -/
theorem cv_all (a b : ℕ → ℤ) (hab : ∀ n, a n = b n) (Q : ℤ) (n0 P : ℕ) (hP : 0 < P)
    (h : ∀ n, n0 ≤ n → a (n + 2 * P) = (Q + 1) * a (n + P) - Q * a n) (D N : List ℤ) (hN : N.length ≤ n0 + D.length)
    (h0 : (allB (n0 + D.length + 2 * P) fun n => cv b D n == N.getD n 0) = true) : ∀ n, cv a D n = N.getD n 0 := by
  obtain rfl : a = b := funext hab
  have f : ∀ n, n < n0 + D.length + 2 * P → cv a D n = N.getD n 0 := fun n hn => by
    have := allB_iff _ _ h0 n hn
    simpa using this
  have z : ∀ n, n0 + D.length ≤ n → N.getD n 0 = 0 := fun n hn => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  intro n
  by_cases hn : n < n0 + D.length
  · exact f n (by omega)
  · rw [z n (by omega)]
    exact zero_of (cv a D) Q (n0 + D.length) P hP (cv_lin a Q n0 P h D) (fun n h1 h2 => by rw [f n h2, z n h1]) n (by omega)

/-- Closed forms built from 1, (-1)^n, B^n and (-B)^n. -/
theorem closed (a b : ℕ → ℤ) (hab : ∀ n, a n = b n) (B : ℤ) (n0 P : ℕ) (hP : 0 < P) (hE : Even P)
    (h : ∀ n, n0 ≤ n → a (n + 2 * P) = (B ^ P + 1) * a (n + P) - B ^ P * a n) (lo : ℕ) (d c0 c1 c2 c3 : ℤ) (hl : lo ≤ n0)
    (h0 : (allB (n0 + 2 * P) fun n => (n < lo : Bool) ||
      (d * b n == c0 + c1 * (-1) ^ n + c2 * B ^ n + c3 * (-B) ^ n)) = true) :
    ∀ n, lo ≤ n → d * a n = c0 + c1 * (-1) ^ n + c2 * B ^ n + c3 * (-B) ^ n := by
  obtain rfl : a = b := funext hab
  have f : ∀ n, lo ≤ n → n < n0 + 2 * P → d * a n = c0 + c1 * (-1) ^ n + c2 * B ^ n + c3 * (-B) ^ n := fun n h1 h2 => by
    have := allB_iff _ _ h0 n h2
    simpa [show ¬ n < lo by omega] using this
  intro n hn
  by_cases hn' : n < n0
  · exact f n hn (by omega)
  have e1 : (-1 : ℤ) ^ P = 1 := hE.neg_one_pow
  have e2 : (-B) ^ P = B ^ P := hE.neg_pow B
  have : d * a n - (c0 + c1 * (-1) ^ n + c2 * B ^ n + c3 * (-B) ^ n) = 0 := zero_of (fun n => d * a n - (c0 + c1 * (-1) ^ n + c2 * B ^ n + c3 * (-B) ^ n)) (B ^ P) n0 P hP (fun n hn => by
    beta_reduce; rw [h n hn]; simp only [two_mul, pow_add, e1, e2]; ring) (fun n h1 h2 => by simp only [f n (by omega) h2]; ring) n (by omega)
  linarith

section Axis
variable {R K p kn vl bm : ℕ}

/-- The axis entries of the table, as numbers. -/
def ax (K p vl a b : ℕ) : ℤ := if Nat.testBit vl (pos K p (rp K p a) (rp K p 0) (rp K p b)) then 1 else 0

lemma ax_a (a b : ℕ) (h : K ≤ a) : ax K p vl (a + p) b = ax K p vl a b := by unfold ax; rw [rp_per K p a h]
lemma ax_b (a b : ℕ) (h : K ≤ b) : ax K p vl a (b + p) = ax K p vl a b := by unfold ax; rw [rp_per K p b h]

lemma axis_eq (h : good R K p kn vl bm = true) (hk : (allB (K + p) fun a => allB (K + p) fun b =>
    Nat.testBit kn (pos K p a (rp K p 0) b)) = true) (hp : 0 < p) (n u : ℕ) (hu : u ≤ n) :
    ((q R n u 0).toNat : ℤ) = ax K p vl u (n - u + 2) := by
  have a := table h n u 0 (n - u + 2) (by omega)
  have b := allB_iff _ _ (allB_iff _ _ hk (rp K p u) (rp_lt K p _ hp)) (rp K p (n - u + 2)) (rp_lt K p _ hp)
  unfold ok at a
  rw [b] at a
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at a
  rw [a, ax]
  generalize Nat.testBit vl (pos K p (rp K p u) (rp K p 0) (rp K p (n - u + 2))) = z
  cases z <;> rfl

/-- Reading from the edge to the origin: the origin is the unit digit. -/
lemma left_eq (h : good R K p kn vl bm = true) (hk : (allB (K + p) fun a => allB (K + p) fun b =>
    Nat.testBit kn (pos K p a (rp K p 0) b)) = true) (hp : 0 < p) (B : ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), ((q R n (n - i) 0).toNat : ℤ) * B ^ (n - i) = V (fun a b => ax K p vl a (b + 2)) B n := by
  unfold V
  rw [sm_eq, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [show n - (n + 1 - 1 - i) = i by omega, axis_eq h hk hp n i (by omega)]

/-- Reading from the origin to the edge: the edge is the unit digit. -/
lemma right_eq (h : good R K p kn vl bm = true) (hk : (allB (K + p) fun a => allB (K + p) fun b =>
    Nat.testBit kn (pos K p a (rp K p 0) b)) = true) (hp : 0 < p) (B : ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), ((q R n i 0).toNat : ℤ) * B ^ (n - i) = V (fun a b => ax K p vl b (a + 2)) B n := by
  unfold V
  rw [sm_eq, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [show n + 1 - 1 - i = n - i by omega, axis_eq h hk hp n (n - i) (by omega), show n - (n - i) = i by omega]

lemma left_shift (B : ℤ) (n : ℕ) (hn : 2 * K ≤ n) : V (fun a b => ax K p vl a (b + 2)) B (n + 2 * p) =
    (B ^ p + 1) * V (fun a b => ax K p vl a (b + 2)) B (n + p) - B ^ p * V (fun a b => ax K p vl a (b + 2)) B n := by
  refine V_shift (fun a b => ax K p vl a (b + 2)) B K p ?_ ?_ n hn
  · intro a b h
    beta_reduce
    rw [ax_a a _ h]
  · intro a b h
    beta_reduce
    rw [show b + p + 2 = b + 2 + p by ring, ax_b _ _ (by omega)]

lemma right_shift (B : ℤ) (n : ℕ) (hn : 2 * K ≤ n) : V (fun a b => ax K p vl b (a + 2)) B (n + 2 * p) =
    (B ^ p + 1) * V (fun a b => ax K p vl b (a + 2)) B (n + p) - B ^ p * V (fun a b => ax K p vl b (a + 2)) B n := by
  refine V_shift (fun a b => ax K p vl b (a + 2)) B K p ?_ ?_ n hn
  · intro a b h
    beta_reduce
    rw [show a + p + 2 = a + 2 + p by ring, ax_b _ _ (by omega)]
  · intro a b h
    beta_reduce
    rw [ax_a b _ h]

end Axis

/-! ### The table for this rule -/

def kn : ℕ := 69685417303271147414757401932164549180629663832117286505447406069358983417588260139101184378074052442910912293170526246687206304331979867470201945978068578558183794779749542244663251175748766821742516982730068496176259294764543583669178054629477839871596920251267602097928258257411450974290898689146892654723143411999778030228874914758735678932425701244553905940511990967160334614452032958005812689235759483845780950962821200312177037975034259304888990611558360200171028388266153766597781352642256916872760120537175704420828825421095378496632314959060204051963057475543691853882091102924083092547771656642492994394391731412616190674721441146943895677529154618513742883845387996806757319169028515868211930455919646037921597432504861177990517558898646882403270572269128559346005538529391302371216633200317718379592859331953344315005890193386189154028981836630978995102632595639039557249143281908544786130535784285339109737331166382943800130767774231677442468034672539400871073048119093644672553540772466011774506078814169602799845514069285579612048456446156122191368923368245375570455337508347887451279448356230111895567495678845703086008339164546505939493884931601138873245997112993073548126661946891209126454252154503107714530077060767013516244568319608072829616886580429317589482514503216859515540436352695050919809266989445148097454192399048294382176137780276099754301910485464843609573920354875363798564943623005999420384392803325181907518790984708442749924417687446048381874189852497020892339140751929360059834950094047101683900918546735267592618410521914192202959655102529618648586236195094248879493293226433991567757275429000440877241441065739714807229987950059730975357500942315613286206681470166434160729718639695077104470178641981092879668471130685339869759206000108746707607079566248920756700826755476679931404051908911162548905094878517817884970197493552808610479514622022030359582919788339311735516868906801796464630262499151145902539234517585456447448843911926002511609248536991925207999921661171895532900870092050254649016748257617065995966222563516924614541673249113132866080105318709825823260027698207701190033475830765619024283302328112482517651708892411761189940318517044263644621733549147031267510538114206472627546529490272977604727139554389693568091073026178610035217452642325984695797445247174355289767798042187589259395098909144331975676934506857716890872401602423699216149719016652678324619411400679904838180243550954624996972961709560939071337376924387047734835236030552226742355036064867901699588682391793249229207599663197857162568702552986157698730837234797954971701335175927133954365979674755059571764403748367987874072176557089911395946353025914347446252467083909319144571476899909005658844861818959218436022241432220821586402910159496019972583625866713613808682785294580610344292353266329349204303999608589409078402780502365877809317412654988059504596340554227862530850418664980207320023619003344547520891900138743547437362096680890682115209409283736878055718061354379902890214136423371972689400409764226771198470888139752849583221070416058205376770804522218533334188476966632527498582847383632059962638867756633025317739249318943017444539386621880177364479343970406564655350390247683435395444188517327848100996971860115937319501021787700096037456449701712563514125433960429975001241718151679923434368842123417526910557184063301120753788421341018198072904147460450936978118148416944762246930512947799934827826059967466789264390626375356869215092385865083854482554296271315313869761190233023879253575996177225145069702563116316183300024383874804094982854884137470977135477350123956478223524209818166675032854491771950930747665581750007708131380692417616931261039996359630507971434025679820454063794705324202581768452675785936111808425889664807906456218205296235683368385188231138381447017093114974132020236804226328188256597601207811583295243212527946430688367041155977888734064959519996462371433087905541792344599958700691845251917826596850913518668264451712316991163584534257055091124855106519674301552155424718847
def vl : ℕ := 69685400688972969870593705475884467747486858202313404805124609508021842572839183177760259146045891912576427155810718391994127093536784197032150142872604827979020796232966176451271387333324993434248015360985191496655008067764404290360514318882176953976615366601368041117613794505896159168989346986111885025071642147681895543601690006511163900607623532405920773544702429257443242697520688100196478229738085809541459887253888335579022507324580482959925404372685780791239784410901306893039691299984090967838587658353852425488582503300750429201263200603422545240398323935992967620574898486162542089308224772700553769867128307852863376956022519603747822754029565377721935018316690875840079816697478796882126292246816485580557139816054792306892553355830357252295884693666805051448878756148595701512464246258390227196467380943613116191298507616601815735356459053391903369249524368664897139449119084745578635362275145969864592053670311228491573638018030391626311115993198749189414250753661104380372897850797716063817340350507332679118525741399823780183802507422057082139668482755778211593623476159347391785319607930298840226331378205429648966656908911397973078182902285152002460153587954749582249061331847265878604132222374520976010678232409003528033668930362873349834271112003977250132525351321001545976881402440113602143076981890780155231284974599849694976655786959540774865518860932933240724504727180247482990174906626303484153813955959646170112673396921398876262751746309896978109354634758653317465814486129829307070821564345281527051657485682341980850863389272196404716553059493063062773017006324869778351359792468757890849723520754675656291213501218316682745165603874676530167157585404759303008476397122315169525551732887822322975834645991178873000392360879535103945845146268218883666625916968937224670248361804377917035161170627625486716056729771347758103273666862370497030084959603725055419145887468462068370896005518314830055532899857869831089693447102023608191521530074942169478872523630775097879159217183818371573388749068386936022437029226016125607326416471545029220709586826154398082917874382785731440872620895312571077615743409278017204469386110986092719676160064199582112908105604024834656905706016556374402872353272043777538730839509443467745343499748801807515728046246424722769345156650836568155245048675194023824543217545703609135144151541628846811667945712935147217246009347362784662671444062319863495027916709788746586390575962238875376438748247569619901460865625353786947255863961788599700183399881768414835356826460114099575932272309912154890157746203265904551102586910110518150164665555061768822136188934027726433646131809553084353739502018259304639550519660722424135664230157837710707372217167483339317726000071886406851313327085139114200693256675890371865753586717800997947729186552196787236854722629727013970025550293606728636905244997523645467903809003430869498163086183268365549346037559636666012098140054368209309464403376036316148881483515905366008310766106324563645149551943391215751064742943760477397528964949031689273181036379144992178513810328661881863638543645944137371657281054531563438146074436232718353445324459870844741220527473308765304706950073735894695075261612847973664082593606046108693818902780807076041072918894626465448333342635064051475669697941681124878172250860724158711573469524491319913686973977967694028593915587644042069377142209522811673740224139198238709913242624413935450654273236696623220111277862344458178933360325797786729018765393105008836889333215009014837995589744609874127209140851459683657506137098464310178989062262953018207212022248659050489672123644513763173831474940013289114570380446640893260937484693603872960576841912553511482727947467095785388583793648931084660682731485903226918516725686324886322861926338561563390265121194903096697093418784141992061793312768219995146646799271823325765430036450306963290411721018669323256631637203738980719401813590708180556232609171758843298553713857331588038648467233703796436153149288088647085055169270513037849856796943622842908990879181395412

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma tab : good 521 16 8 kn vl 16777208 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma known : (allB (16 + 8) fun a => allB (16 + 8) fun b =>
    Nat.testBit kn (pos 16 8 a (rp 16 8 0) b)) = true := by decide +kernel

lemma st : ∀ t x y, state t x y = q 521 t x.natAbs y.natAbs :=
  unfold_q 521 state (fun x y => rfl) (fun t x y => by first | rfl | (rw [state, ca, Nat.add_comm]))

def aZ (n : ℕ) : ℤ := (a n : ℤ)
def F : ℕ → ℕ → ℤ := fun a b => ax 16 8 vl b (a + 2)
def D : List ℤ := [1, 0, -100, 0, 0, 0, 0, 0, -1, 0, 100]
def N : List ℤ := [1, 0, 0, 0, 1100, 111000, -99900, -11100000, 101099, 11111000, -10099900, -1111100000, 910100000, 110101000000, -1100000000, 10000000, 0, -1000000000000]

lemma a_V (n : ℕ) : aZ n = V F 10 n := by
  have h := right_eq tab known (by norm_num) (10 : ℤ) n
  refine Eq.trans ?_ h
  unfold aZ a
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [st, show (((i : ℕ) : ℤ)).natAbs = i by omega]
  first
  | rfl
  | (simp only [Int.natAbs_zero]; done)
  | (simp only [Int.natAbs_zero]; generalize q 521 n _ 0 = z; cases z <;> simp)

lemma sh (n : ℕ) (hn : 32 ≤ n) : aZ (n + 2 * 8) = ((10 : ℤ) ^ 8 + 1) * aZ (n + 8) - (10 : ℤ) ^ 8 * aZ n := by
  rw [a_V, a_V, a_V]
  exact right_shift (K := 16) (p := 8) (vl := vl) (10 : ℤ) n hn

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma hc : ∀ n, cv aZ D n = N.getD n 0 :=
  cv_all aZ (V F 10) a_V ((10 : ℤ) ^ 8) 32 8 (by norm_num) sh D N (by decide) (by decide +kernel)

open PowerSeries in
theorem result :
    (∀ n : ℕ, 17 < n → a n = 100 * a (n - 2) + a (n - 8) - 100 * a (n - 10)) ∧
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + X ^ 2) * (1 + X ^ 4)) =
      (1 + 1100 * X ^ 4 + 111000 * X ^ 5 - 99900 * X ^ 6 - 11100000 * X ^ 7 + 101099 * X ^ 8
       + 11111000 * X ^ 9 - 10099900 * X ^ 10 - 1111100000 * X ^ 11 + 910100000 * X ^ 12
       + 110101000000 * X ^ 13 - 1100000000 * X ^ 14 + 10000000 * X ^ 15 - 1000000000000 * X ^ 17 : PowerSeries ℤ)) := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 18 := ⟨n - 18, by omega⟩
    have h := hc (t + 18)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp only [N, List.length_cons, List.length_nil]; omega)] at h
    have h' : (1) * aZ (t + 18) + ((0) * aZ (t + 17) + ((-100) * aZ (t + 16) + ((0) * aZ (t + 15) + ((0) * aZ (t + 14) + ((0) * aZ (t + 13) + ((0) * aZ (t + 12) + ((0) * aZ (t + 11) + ((-1) * aZ (t + 10) + ((0) * aZ (t + 9) + ((100) * aZ (t + 8) + (0))))))))))) = 0 := h
    simp only [aZ] at h'
    simp only [show t + 18 - 2 = t + 16 by omega, show t + 18 - 8 = t + 10 by omega, show t + 18 - 10 = t + 8 by omega]
    linarith
  · have h := gf_of aZ D N hc
    have e1 : pl D = (1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + X ^ 2) * (1 + X ^ 4) := by
      simp only [D, pl, map_neg, map_ofNat, map_one, map_zero]; ring
    have e2 : pl N = 1 + 1100 * X ^ 4 + 111000 * X ^ 5 - 99900 * X ^ 6 - 11100000 * X ^ 7 + 101099 * X ^ 8
       + 11111000 * X ^ 9 - 10099900 * X ^ 10 - 1111100000 * X ^ 11 + 910100000 * X ^ 12
       + 110101000000 * X ^ 13 - 1100000000 * X ^ 14 + 10000000 * X ^ 15 - 1000000000000 * X ^ 17 := by
      simp only [N, pl, map_neg, map_ofNat, map_one, map_zero]; ring
    rw [e1, e2] at h
    exact h

end OMA.P_oeis_a282827_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a282827_c2.main :=
  OMA.P_oeis_a282827_c2.result
