import OMAStatements.S_oeis_a284175_c2

/-!
Proof for oeis-a284175-c2 (two-dimensional Rule 809).

Idea: write s = t + 2 - x - y for the distance of the cell (x, y) of the first quadrant from the edge at time t. A finite table,
indexed by the classes of x, y and s (exact below 18, then modulo 16), gives the state of the cells near the axis and near the
edge; entries that are not needed are left unknown. `good` checks that every known entry is forced by known entries one step
earlier, whatever the unknown ones are, so the table is right at all times. On the x-axis everything is known, hence the number
read there satisfies a linear shift relation, and both claims follow from it and a finite evaluation.
-/

open OMA.S_oeis_a284175_c2

namespace OMA.P_oeis_a284175_c2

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

def kn : ℕ := 85057670738776015854963002796785524789289219878419313452792557077059975435229883795532997694899469643338414616856818650816338291467347960331415997441398251944004370210673726142533183370637732538968159463982639140781365727327220345822264504824131876276528753768517369928721702872843369831085529091943899974065943892270223543032341282556375688322704568149565263751617819438589452911771898053137203209330531077768012796909571094503550832486952943861874453053965333694348764416674338638800914977728838956022949606520618205756409992685307904159618115673686595675420626514672746971949378260298012349152962392719567143461989397062577440279088864916142579057400468394014743469999238618101783285812926317827621519967275387655354504048079395800287847699033324384061121359457312756539889909669111616297358328093119677972509560706946184947649456921778273847203920124057806579761969357484018335165813445967999728816027268905859480973564906311307753778282618491285293864505236018091683215937744067037140541081100523416408921294791568898167310355870335371795063080552588302512681341757732511892282358156618407716181825951799834501185748791002038145204246045430897781197902670980142039340726680816062736585198134497568630425029074916156072859244509069049455775888690002571892375780287648529591748930816569374493811199031531160420726262322143997424126223386412339748405154741724933962999689305160028341708093782436053025436566281711031782025516580795704789359104933330179752246526762048095785022871090584421712523808335882631887359010595116888338515478131145324996904258029650760739302699388552293209672027919143888022194607465140747349920105467902118404810012355951834523302196894182452403631281558981033117109842723412223215642435945470997882164176801738075681950496940280181135811811694388456133080286988859396682713067325533934161600280448425822697706220821135583793592944218339139193144386400808238489954675032227745420812582356603319749273611156830652876470720275759280595270233282619736654142860697540143008237761143386998379618370983078389297084632718044711521776414641727036121064359247450555937752651515268578672772227955890692784410261394568088197008700060032390434457625818499320526397028764845436632232399078080925662896121101680102855841615468422481866626857773047425174375604501309792672943327764118086429570259453667990040293923789806664294139559511130699913257246312058415360736962170975481617820598831615138969420489789555120434446623250359316864084903436274514840484937070738392653585427333306881377352139190918811306620547060145452359953521699906665879386308586018826027515262378269725321230732257734727938494118923317973967162071157960368228212292919723665894510960630902388432881242038300295589982651660203575430177651568856810082359446248386911147146280861833032617263262292282216649408327941854956277646465121619649934629369946328750941478118403827504736826266853594251276643122537016535698076244887122849441770033508784278911812918986825362797336522492930788199213598507965499495782758042754666641285374243671319929392107352645198138979789614469694473011528184149850183667191701324657849369246071561070744303097100678909696910182800451249761309882862145282651802673930489380374956197363372910479906593365096412569276025603633719212663294919789252441760256210618971001649456511446147759798154777040808062544233075955968946810006675045272049646009830160581260223429269461910404925544464649762118222502442321411000711446240922727191248117505087382545058719201762954422564730160331038646720904678409692963340336324860322646917395716960941642410005414243301988600366195727176499058253656470361313600214056783677018614776258756385818270701024760496311667742024928464319268801062661298146954266600870530764185366990163372359142662236812811883688271001866940158245562299238593622080241766610422361634624700377190650304699330048424101451528998139234767900953414996084766480084946681449813366475032802604679650659942140333674039196997912688160477091607913710025697006593642685730087729337257051621958241596950731942103310863993018703382415412103778446428856634818764710688557871521893749691751918044462256312682417784695415528667439542499814476691358798142994624254509634843203979957407707062694593212311937611853038367839853883095270821585747152480900300567457530976708460201199462821810100730052586681456971544015881589681429777447793947235897044589975411352142903514836443119544446782445514911716603769477278259079751283858267289782853848937863826914143798824907954206091986069427846323438689699012120157060151334947893155376869943623047294162961532870052852446328628795856151728736145605092593270283607099975550824960815774173923754463313311824646471826496828988491960074179462933827756817900137951789605051539576440419191997369860209534667648731009418229563201467432397850843003268868771147766893793415516411134390541456570567556826077812528426028283522252175653492951625397505277243922206379901888124451829878837157399171110232348120148845214361041816720164943020772376269066334523435242290046406273050407732038284066235761775646313451600610854060557394827174292125378019837214246364619695984601282985124616754970364080196236197882058655951055651015772498944434387731514596127191233853141252851357610318758563098162494101720530568931112437505345592461670078404693265612147468941890994156971338941716843874344529306203612272166535447460340304678141260121032481062495982842522455921067170381467431101311170073353788785297540605917830241841079029105783383766044994131671292028605056379380415587843198972087548484758258074000428390492402716603792485804144130545384485310316416592320106829161035548330861487772921892399754368164883565570206214983990425272900648961720998861502190808364495409703125227206097644502109971511141564516700409600322173980088775800489129124780919862114454969194149634061589663879476737233420359819574547720556394112659172963575852890818505779279597901957159087988297849843183150950197012391061055452413369053788778947990161853526289479750021506220224874317403583637380500519740523522552570203956499000812864491027182414299347525743230566625628273987948878747900416261859047934773243692812254683143468027448748022255964337028273942978453078197205707422164822731060977984825653346021879156484108244315611026623460171257269722476739822980257266928630662500724957372190494444796871878377106827007606346124871281199748366438600502635330345757981622436397061795616682035673356957150731212384363940049989843550982019551955224925390105365604552344535841558990383455538655464256409116368264532891169815170870614981945555949020309155413937110229382033790776103533842371710977998410818169498248751385908924151346941924827695548908520643793322318043792139656114652395982695870323129781976055784222733189851686264036347523568005003700839157212285658900478303886195131687244237377883722672331368561175140588135584492644598068661524857074627013750912955025729138178897560318944339921150110405466647746422322457061061184311801030994641119161558817727242648696930488112007308344366240210110230676135171189192637143944172332486259075720033630947479183553417642566829347116657762596187867238777274024337361330538163308605332286208740336127060959139594801391958236244841405003543142690976196063080893563644210040657181021711410573088675702427212107806034851710260341267836620768730279670386852688511996109205875069617357985936262412143600965312443876077854959514748796473014211693587482609517158814484702450575923995823331480477812199082400866205091840647962191026693789882175068840120312215369613461734200485699936318041331680154968540345423651546365534264817842408546514377559547527306602326454307028560366745145931770345002030620989995015364050547587364080024930272597651453220528270767558472868259075836701939765282504542892947695870469914685756882468237973365121319428106600894804909796146085878285395798365046674761642720759531022017970124977570330535539743841738036474945064164901183491839455303003655294954424570467228438096569004949984476564947585661968835133424955130199113778875133191225390327442907071439366618570682869354814454354492546292903932961452947805661673940865808103463309093182780782648227612205430500959263383370184330737674330015859390278557567675163169540664768426622875625989024491565343400651001158408189407841276213291871228913787901653588369589422527864953289890559982620780396152736091310949535882391164339899695338880074269618314395619904828347901659202772903634498330841348494008918734815374585028571710326467049067594550591564625632328450011598091140920414404612924407349650595192070169284538913254976812454765826982141179623717990221929903365679139658388747974604967288160620272134441175191045967729183533721791773503904717954545083286506342672406480794972481233086679020564178540426025462945378843196236252350859333308686215505211276399559048470203567217033261852897724653824131577680746827148802252682752486863765097638417664508227409757195362830509613681617170691837854348228062240269559381913313024235984327431649097254386471763071983577369738476411820207513067103750275149631921709265670320085322314518814598247014715005942686104431677275301365597596365585591875555642656335163057937733051829544141652287689484126627794798069520544803610433476857344882565937704692912684927081304610201558688918968454360796853471347743240535756989427477789718241485271523162650448712559686490974110115038643361871266569857094773096012068379203891294613915407084037055413987614012968295810657106561323992615820882062244987641582735547986558017857948112466892626528707231576109316452633763522840608789244362136297001338928714556017225109331463766275759203424207338432511937047407643990296336615428617986565707558867303439742178407733291617595824839231493263558302316217128389245078206928064406152642342459195651703839788454339040903951869153495455783583181905884161125084970079281533272800178597049240264860011064660139632502481825706096530482899687709300509387501590565148630643191485118893096934616140173401164776632845076048564558387091759781125115968890058014132560996150822376986033257384101085272654393632790346110933384932084877013799913446493842847943721460207899794897434919682970865899900004696522403824670004306595171509134337218641283167027998347806283586036307137563262475884795075778908136518217283936988488259422386346173993415780790117333361019528396638470303168960918573390660262763392632353225838218620416422098379071876728635837440478062720853106342246984827368723124180657109840952802209711506975931015035310910689381748039571994570248224423473311989420924543796268925714040885067684709135215856688404232275729987404152885855561117522127266239073716729846348787050171972785593088869816390159797082825957902603553955122314168103097073204401144992693084846536068320393957999485419442809417507049172527061883414009550425656151641826054117371428262673167077346220846055399698064122990145370902811248113711517385086569261211276832244311984617798127363544311136767894608795932967177826448677284904002189514173897476693062114909636992296121546088852950345749268898756206813035992473686326538579417372002086716733081436808598787698890954984105263786439744298003544083874477728210554046420763761736877147633910884642762668123331238814855161784821875649052339528760207161478872143023550404285868376112091385520688393451466986740578594335716101615623221070749401750576090911899714025392747147734206113640833185478689853221466173742784112525704858186514194103397857019168621972379983429580515400069078750655322670338985489091286939709277902697091070628951093425909128186414570886251571941352427185363314463034642391657512936539892131167475908094895167068983542758743053343672002670927192967588525658434014820696063
def vl : ℕ := 85057670738776015843051290077100756783827097300263151430274785658941685263874691353084391653771323548893066902897259530064398106434321256026651386220122532209324981024262959477918134043387059712256329523797176515543490494866292177084195054394722928300358121478816814518500169832446351689719165965179962666120536747823459957911814553938029201231861597273677984435522843461043596026057778300129842996072021145678404982111564904720773313462034963668682310549080682641816177248552106136914880716692213331578055043217371733841662791374209735615268223775419854724717421288583322178479812734955972186428111578439053924478594751000887428763889207889210093393632797106761388847037758596582881936900176424913038885418712327994819702974739810074967735671784804858501540200756345179991026829636284158934671294493139834057937760415362945245489696140438079625164097241091743088583733475293484186115243470217680098372031483133902812677092315132938084466881135974331511608501547097237919019998636041425411945904979474725445761076887766320434159906488801670437475852288842703967362515068033743737290286640330094780534133790571184351385288679713737058982702404689163380256563631882403765813438819117764459980772002709109760466531448306394240374279359179440021310422141371606465057595652210689992754056959254587454883053966694760180758211707218207467718940615967045366697664996612252205597249661397141590585307298832424000457203617733256412121683918010400670683727963288372776605128645051777382816352613555719932617405591233488728377972809927833844345432686672848555491378475954987011133780448214130753328398337720244389452518720757070333226380647661632000686075766244086807973721592460681869210800411725126267202577164943213830004105818193618247298956583592062384926280933308622464794000120673917837242077641376053718559399816414839846581718974203024118266478592495353754656157528744970893118851648194204281667495057620460275018221630224337340111130334864710509398269469023784936683660774916027557638030275399900146351097673045760537284833434528880719416902919568104868607803388962570176724590795026336069672332967742327193325215271880000744856095534446653332000443614496556696187278984587866732121429663527406816876543047659545385537138839090056003129262441472317205298434502098028078366798004996342559765576349326760040480337546112601461322838524344554150623886878198113218864980624976889028861268797798878008055557301047548422265231859477965760485955651981825745788434931033472212179745997539379260000884094707138540090188389133127852520648337794954393570512793547303889741182094091006726807205087199182955647705466364456693390045340077004072711002981253053353666807403940738486900731407190518021529642357202540529022259704951670319813115345712493558791747316481582697805354241587704446054955102143881965188410285672445279439457435322489739310255394443331049716359120669889513449999220472964844750414352469484743363369585831036282188106150592819517326571532828100471333746330374499915660124557064468952727257628409516028535927737759797061911431179620074979733986325689052597238857886381953578793030920521430520967505371414796233473385511775616258888698527891217839885697743440147558806910217410311841165937096150004660708492775905710348152345617667321687016910945383937262486983080114063752676254504999166324896826865408403277929545884312132407748948090052082177620222033337344031399648315703122210243468506675603972057560629249943141929163937738424537388592433405221140088557567373207165963101610926238627756718702470927209527616891160626038757665745515284855361529617596200692569464800004806852986224593498495422650275534064166442693902896432735756310276194304625888095000508599954791676770999039680665701345754738972111140786824453548890066228472253096415058939881312089130587676437410868500074277008852185277979059317707984391948708120643143989928920207984969909214757869564986032995745641226145848495728428342335227744298287830865807861888219867080070939545955630678555241827718502435290173023851391161683006553572914674201208447562601638990203198618235019519585965965432841733795734472099519752178024223757216771903496789127986312619647013488722344066201304778722599580631305231195725252423322037731560164300786859656552384424182471237939756648214440505059970432821986712914968054543399918669704864112788670970826880940348230970114349667142313976793662173302861649499263231293815910421524758150542275301815594993740709327812228522245273553956421814497249422255984065182473937361475302314275040666348510156741199607382861214815906035199905076522024279862053053817781509455527555806316154570750203156190962249354260833536950093684293799727133457626562462774447525544282028085938030337515316719119252051618047708233563587754474652767368386893025931091010615644004756807611405756160576755306605729987956849713702709635667549685595575673374177642973185596299954351742209071221853956181776712669473051424312404326307609775611861659629106315096477460850214014935567690678052226109664095873038950422375388913233013810921398376358088144261905013570469980318082726308837890973795413800866454341550707925467428011700946181341613365760492413937971293904223000969479526568219640355301216302779972134431902209472464808811816086408585650506438531203559154539432267356151686016179942885385322058188610429864541280623824672736585003750367292977652504551625678757146858785625986078922479529097092383316332716366354601399487412092330656721501944422046194988819926326917279832790650194855030718405058788200620709331728213621395897208267924598505285614994551371778509544824992843204817745528767862232600629709602934235449028442175039126384486063194183477951951147269326130070038034342000670958348772041029466692963379232221292824809265035811625122692028120922578053172850326403238607962855023454322407642478521858380095890481138770011191826156942918005367266898929480763757359504367341375382391816031907933119107114265689057367747096556987858943728150832776772443709869378335688910128608907538107364297551940356776765669310342019891548097435230177550755230034864758078466436386967531162223101518655250013711511765078600891155612024729971941119359353076880013891124665606389191902935664132907669453189787085992904236737999543906639622074661583035786998560694921948036467552927994282233548212028492845523741307546630758700928570664365492062068972613823717092160321881393026097589997879020079720370466579184051088958662631502251105945163537044119607386894870613720416735930296612777469760019795103192628126234543635372614350535133016219549545204646855006834497852790457309862693162706061588849291620612818750389270562018245872687148924926256829732597974689720188504027968567106632171382906653552392295998654099597949806124405696390181008112429044232737341859435010816375229187379303732754284432021957584224312521642920290692444980031743202931779684868990814755912145991547193656899074024060257344210726553551844608649204512722632934351327384561523010191267931140292783746253617828391701485416185524159421058986846536234559538531211942760696097665585266024273940802192522452198029432866658156921794927251835799325046998991578300078226982714207604503963465600097340524066515951662595897516028365547180921318343782623468770527690082674532568063121133803730015948703214468263476630275543747329963598222455428977899418863026421053632625853556707694249764707383382891659147634977557127630691358043345141410267274344257461207645612471860235996847266159775951966821546841096061752943073657597516836663542628378654234038375574226786863332926846621647932393584064846507230540741510349247079947371988922311999114280980179496729546834440661474677717136231104535481876649317572860231260163126885742214889811315421938769357623111813844875060774091875324662531545384153552217175690639377749571838314486744753158351422133342787243033642307022032804622592021417097334651195915418775920509496683629318770822240352001184461298510287541666112070651195362744235038654154370578966427512976105309350471902015565294461788699315686216503287483634656326979341212594682950287409002033563351083989158143853737730820692759916683368368506463644713437141414967452921438975773531107341282706707998705390597996852141745993230321691380312441083002416874988816887938889103036338112548943444201717024744266814104290202451683122846120495495048289909822458657385006582291018355445188133292379414947928020290741507667219328629849628720146912803345783611750414445437004620800691438018392778972667173034378271826719415711639295738029222875383525228077354746714878440520202225631258868584361179112936334080619832193303347798958029129814166388117037806239598362351562666162928053727554542854807243190577771598627211535623278604902805204493379591874203481072820216946823206295007705261814473569326937927997407526998224727380776271379394549358012207737548860165358996545468025667315033677233429013473028801251480143526009938653586750273219859425785100257956257521009527326909080036402341875243640226413670474986094333584937169733432847507494854736027998992965877718116391005145662851988892752371739634588167228800139879657378526634288228258395895882707241187104637270072114629633986641738922595008546038440091214427760951463662389054433221350026796071870263239507984658386125221873415494617482998673621637799689062245341012766976412865223842689850496447096032330887358263230578610450348327082174095286480007646822443360540353868120240812177321202641745721449451876803736333647146216515003054892818465624102626116071852302365595952461218744250594148169784603941754982573568396421522565154661432797228808630163881608949741720620654294386039259531447106575043865501146628912199218683910570466524099298512572850045636867800718140707025093842229486400438656333637502374637851253547322280664158162055493070234851222905961945546678856681912069682621586395052874953658285773450791958324046512105201297278515831215851050324728699386144296585773717754863140269813534551878000133444955186291561152247829105654656016472470727728407919971069697875678959367917219483335450786225047099437978374534057682132260754326754047059127340430265274232570570843663930035609414373712529841522165542920028196585069219811305338582401182813570728456188890277664549794311440214739433590545441373644437578355853886858143913197782875079633839592859549800384443180474636329297889676988056304325403216867968772745170976063850944849661400184660947864894477335471069884342964898359275953832462516098823644000327645640851663085201875786975428508270632210869805079056366919198364483938426196031146944630928675764538629383385185144989141365977118914658343957488556904852896265598864847426193606366388611547415161830549656665279232667992959323498011269453387249347138279056528555639658267831197456124879342731693085105612956495466762313988350737605520312404628262157290923025860554427975216860796583231094060904312886835346390659885497737654160619278927091113290117924791795654908547748135631989211421435152295184478364568138845253157305401247475447193149010922273984974646386171932467358409190756638227170054809765941633333307829255777690855849995552142100673751869061054146427538630330341190947354531384968556860784801891098474134306156402449990667787826824565446464819273353935682795340279324983612748761747023546823374832823203786050339981608635523573632488861433760220356461004907350181490695419672456749832925499089978047253256915359683432881769219991463310150385209601224930839585831332660552617857472364026641413887151011909834478496238749888885727699802157332887563251308931366752405365638361141997556630263550160159777970787452177142436499550739184434284956805160716384602861239081146002570434216397325309274782806989639341178488038658366104645534498510164

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma tab : good 809 18 16 kn vl 17179869176 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma known : (allB (18 + 16) fun a => allB (18 + 16) fun b =>
    Nat.testBit kn (pos 18 16 a (rp 18 16 0) b)) = true := by decide +kernel

lemma st : ∀ t x y, state t x y = q 809 t x.natAbs y.natAbs :=
  unfold_q 809 state (fun x y => rfl) (fun t x y => by first | rfl | (rw [state, ca, Nat.add_comm]))

def aZ (n : ℕ) : ℤ := (a n : ℤ)
def F : ℕ → ℕ → ℤ := fun a b => ax 18 16 vl a (b + 2)
def D : List ℤ := [1, 0, -1, 0, 0, 0, 0, 0, -100000000, 0, 100000000]
def N : List ℤ := [1, 0, 0, 0, 100, 0, 10000, 1000, -99009100, 0, 100000000, 10000000, -91000000, 100000, 100000, 0, 0, 1000000000]

lemma a_V (n : ℕ) : aZ n = V F 10 n := by
  have h := left_eq tab known (by norm_num) (10 : ℤ) n
  refine Eq.trans ?_ h
  unfold aZ a
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [st, show (((i : ℕ) : ℤ) - (n : ℤ)).natAbs = n - i by omega]
  first
  | rfl
  | (simp only [Int.natAbs_zero]; done)
  | (simp only [Int.natAbs_zero]; generalize q 809 n _ 0 = z; cases z <;> simp)

lemma sh (n : ℕ) (hn : 36 ≤ n) : aZ (n + 2 * 16) = ((10 : ℤ) ^ 16 + 1) * aZ (n + 16) - (10 : ℤ) ^ 16 * aZ n := by
  rw [a_V, a_V, a_V]
  exact left_shift (K := 18) (p := 16) (vl := vl) (10 : ℤ) n hn

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma hc : ∀ n, cv aZ D n = N.getD n 0 :=
  cv_all aZ (V F 10) a_V ((10 : ℤ) ^ 16) 36 16 (by norm_num) sh D N (by decide) (by decide +kernel)

open PowerSeries in
theorem result :
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2) * (1 + 10000 * X ^ 4)) =
      (1 + 100 * X ^ 4 + 10000 * X ^ 6 + 1000 * X ^ 7 - 99009100 * X ^ 8 + 100000000 * X ^ 10
       + 10000000 * X ^ 11 - 91000000 * X ^ 12 + 100000 * X ^ 13 + 100000 * X ^ 14
       + 1000000000 * X ^ 17 : PowerSeries ℤ)) ∧
    (∀ n : ℕ, 17 < n → a n = a (n - 2) + 100000000 * a (n - 8) - 100000000 * a (n - 10)) := by
  refine ⟨?_, ?_⟩
  · have h := gf_of aZ D N hc
    have e1 : pl D = (1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2) * (1 + 10000 * X ^ 4) := by
      simp only [D, pl, map_neg, map_ofNat, map_one, map_zero]; ring
    have e2 : pl N = 1 + 100 * X ^ 4 + 10000 * X ^ 6 + 1000 * X ^ 7 - 99009100 * X ^ 8 + 100000000 * X ^ 10
       + 10000000 * X ^ 11 - 91000000 * X ^ 12 + 100000 * X ^ 13 + 100000 * X ^ 14
       + 1000000000 * X ^ 17 := by
      simp only [N, pl, map_neg, map_ofNat, map_one, map_zero]; ring
    rw [e1, e2] at h
    exact h
  · intro n hn
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 18 := ⟨n - 18, by omega⟩
    have h := hc (t + 18)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp only [N, List.length_cons, List.length_nil]; omega)] at h
    have h' : (1) * aZ (t + 18) + ((0) * aZ (t + 17) + ((-1) * aZ (t + 16) + ((0) * aZ (t + 15) + ((0) * aZ (t + 14) + ((0) * aZ (t + 13) + ((0) * aZ (t + 12) + ((0) * aZ (t + 11) + ((-100000000) * aZ (t + 10) + ((0) * aZ (t + 9) + ((100000000) * aZ (t + 8) + (0))))))))))) = 0 := h
    simp only [aZ] at h'
    simp only [show t + 18 - 2 = t + 16 by omega, show t + 18 - 8 = t + 10 by omega, show t + 18 - 10 = t + 8 by omega]
    linarith

end OMA.P_oeis_a284175_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a284175_c2.main :=
  OMA.P_oeis_a284175_c2.result
