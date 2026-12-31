import OMAStatements.S_oeis_a284180_c2

/-!
Proof for oeis-a284180-c2 (two-dimensional Rule 813).

Idea: write s = t + 2 - x - y for the distance of the cell (x, y) of the first quadrant from the edge at time t. A finite table,
indexed by the classes of x, y and s (exact below 12, then modulo 8), gives the state of the cells near the axis and near the
edge; entries that are not needed are left unknown. `good` checks that every known entry is forced by known entries one step
earlier, whatever the unknown ones are, so the table is right at all times. On the x-axis everything is known, hence the number
read there satisfies a linear shift relation, and both claims follow from it and a finite evaluation.
-/

open OMA.S_oeis_a284180_c2

namespace OMA.P_oeis_a284180_c2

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

def kn : ℕ := 57922399164315988781939359974602089903038530974146515253560152885225938539448744356165101881894872306229233733996206468013871649987542791209483639492493676971607769400631646624100357395441089020552459766795639217747169940528850297888958090232648466288424932947606389363737088308881037911370816750669997275345694098002902392013886903015841984336775235906443000665726038063256734780854690354089154283298523990731670301530527018929850655066289038131516234501252797813029691912793795490350385975476091422856324857060049590844549311439705499863350441850006779576296172579174511807526845090872593540958825357828749146945107608147243756410392318175475365495691807141848025000359963520625410327111264791243486524436152702044155999724185522483503511474284555293414614778932369150639490833578748548612924631512358832711089458395354666475707597724860710520203642602948655052450378675776148580504693257160609684631659232522328889145959546114347844962515810521167859948064830958290395216237732381592164308077574911718972234723464520257642076449900745144745493266320927130624776566836351613611050010509413402398906403241832918250650232442675988995204159936907359806035638488242207373328965755624019544396302056709111173838817593379741743030835508991989128441602516132265483200958924854825515959486449617238842311097715341897115221791057053375567546823688224763389374143082425505361497759693132466881199568095014649215393058194517126028412468947694003161034326924946552633977340195344742469319693708491714737237211893947103815717230734657001359497735163790935925748065293616080276984698857638742961061700818240277848732929922873399256144105500943800137593844375926053402034716956202452352843574989016491595673306859305231863557347640909584859809048768305306764672050838517295460888599925106094936808739943462189586739111183911534086306816829637489887339026533082236752720071718411549297586752224001505226732205424069373775298373466365416469086483010900791006695193631351541395439323786623449401281930049347558644332237185814650887026115330155089233704646715426109375426278203223158877586006194179948410663942458033162193897863035029858980163068152231050548448017759751918717656934756071205962196573223967089618278277507736455968932440392915557916612430378404484657239751088340511477246741093506893550888547224091063069609208800415697698988552233338615450111588662662421028382982415667426979762968237496889290902002889392127
def vl : ℕ := 57922399164315988781939359974602089903038530974146515253560152885225938539448744353302790230442433907061788414153532456311818543434028603219551348918215972930443207689396836653182297813948873453730009304898562072243382962200741710953586430832088989436772402214300153619450226668116345655675099648247357846306522469889804738394411414748625974568379045051866771824273253583439933075140125424512876090651450740799891943136810748754623669659513678342392804599016485641209611084037291140431545668357146334479078551280396949908288170446621465450205030661479784576203816772322860881675981635711469011894491893158109287377311860187344815757169034525121141557450390738303802080337575378104604131528121353557074477818991619094252668475059950166216808551384291817976379876829843281410145993489455868379712577684394386506247498411571578245018704349624670684634017663783983025207328879866017697534723522398773534321789585890735250527682162142834245458070118346940957879576266386350846747369436358825440679822241874479058318163476452699208456864003938508427804970047815378843509246576923240859002020796256735833671993942418212902849410529439897382258430100281090662888674497515714911777926050959823917243327748510382616080469056375151489659140099846417336584558180105707435555685011355516349246144281006171704784186555958872369117380436056001509972965883619022975904503047365726402458041247040433168934510075546229702566205578396254952810273748784612211296253337462016934840082686449968557606965514384294261585590455146629319900456479187088720386544654320827584212084546223205584736882176769998152085157250669820883176853671799617748254245480853403953018369531334293960458130379078680719636187976391396932840653454027879348930274176432873379595715976513955772762353654385591364274753975541411405580453961934277655002765232469088925783520626997462588991705600300854688165854136879837217301033492318780582102031941095949248575631456079964672058031410309374117782406983270784410595602104448866903841325480562107627670767961071802996930618417094321835456862885388425979290027862418025549687651749715482367763483064159276307585720578398013559342433657389978466011015696757787713169080483013407075813657559777167791200489595218985507940464618701149071297777226754018233841561320770581350373953905497456468447122541055383243004783775703891168394228636075799474421345021161392128724571286454386161077320023552420883174187340920788

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma tab : good 813 12 8 kn vl 1048568 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma known : (allB (12 + 8) fun a => allB (12 + 8) fun b =>
    Nat.testBit kn (pos 12 8 a (rp 12 8 0) b)) = true := by decide +kernel

lemma st : ∀ t x y, state t x y = q 813 t x.natAbs y.natAbs :=
  unfold_q 813 state (fun x y => rfl) (fun t x y => by first | rfl | (rw [state, ca, Nat.add_comm]))

def aZ (n : ℕ) : ℤ := (a n : ℤ)
def F : ℕ → ℕ → ℤ := fun a b => ax 12 8 vl b (a + 2)
def D : List ℤ := [1, -10, 0, 0, -1, 10]
def N : List ℤ := [1, -9, 91, -909, 10090, 100, -1000, -90000, -9000000, -900000000, 10000000000, 0, 0, 1000000000, -10000000000]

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
  | (simp only [Int.natAbs_zero]; generalize q 813 n _ 0 = z; cases z <;> simp)

lemma sh (n : ℕ) (hn : 24 ≤ n) : aZ (n + 2 * 8) = ((10 : ℤ) ^ 8 + 1) * aZ (n + 8) - (10 : ℤ) ^ 8 * aZ n := by
  rw [a_V, a_V, a_V]
  exact right_shift (K := 12) (p := 8) (vl := vl) (10 : ℤ) n hn

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma hc : ∀ n, cv aZ D n = N.getD n 0 :=
  cv_all aZ (V F 10) a_V ((10 : ℤ) ^ 8) 24 8 (by norm_num) sh D N (by decide) (by decide +kernel)

open PowerSeries in
theorem result :
    PowerSeries.mk (fun n => (a n : ℤ)) *
      ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + X ^ 2)) =
      1 - 9 * X + 91 * X ^ 2 - 909 * X ^ 3 + 10090 * X ^ 4 + 100 * X ^ 5 - 1000 * X ^ 6 -
      90000 * X ^ 7 - 9000000 * X ^ 8 - 900000000 * X ^ 9 + 10000000000 * X ^ 10 +
      1000000000 * X ^ 13 - 10000000000 * X ^ 14 ∧
    (∀ n : ℕ, 14 < n → (a n : ℤ) = 10 * a (n - 1) + a (n - 4) - 10 * a (n - 5)) := by
  refine ⟨?_, ?_⟩
  · have h := gf_of aZ D N hc
    have e1 : pl D = (1 - X) * (1 + X) * (1 - 10 * X) * (1 + X ^ 2) := by
      simp only [D, pl, map_neg, map_ofNat, map_one, map_zero]; ring
    have e2 : pl N = 1 - 9 * X + 91 * X ^ 2 - 909 * X ^ 3 + 10090 * X ^ 4 + 100 * X ^ 5 - 1000 * X ^ 6 -
      90000 * X ^ 7 - 9000000 * X ^ 8 - 900000000 * X ^ 9 + 10000000000 * X ^ 10 +
      1000000000 * X ^ 13 - 10000000000 * X ^ 14 := by
      simp only [N, pl, map_neg, map_ofNat, map_one, map_zero]; ring
    rw [e1, e2] at h
    exact h
  · intro n hn
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 15 := ⟨n - 15, by omega⟩
    have h := hc (t + 15)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp only [N, List.length_cons, List.length_nil]; omega)] at h
    have h' : (1) * aZ (t + 15) + ((-10) * aZ (t + 14) + ((0) * aZ (t + 13) + ((0) * aZ (t + 12) + ((-1) * aZ (t + 11) + ((10) * aZ (t + 10) + (0)))))) = 0 := h
    simp only [aZ] at h'
    simp only [show t + 15 - 1 = t + 14 by omega, show t + 15 - 4 = t + 11 by omega, show t + 15 - 5 = t + 10 by omega]
    linarith

end OMA.P_oeis_a284180_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a284180_c2.main :=
  OMA.P_oeis_a284180_c2.result
