import OMAStatements.S_oeis_a285612_c2

/-!
Proof for oeis-a285612-c2 (two-dimensional Rule 62).

Known result: @chalu72 posted an earlier Lean proof of the corrected statement in
https://github.com/lefttosolve2/open-math-agents/issues/149148
(branch a285612-corrected). The proof below was written independently, by a different method.

Idea: write s = t + 2 - x - y for the distance of the cell (x, y) of the first quadrant from the edge at time t. A finite table,
indexed by the classes of x, y and s (exact below 8, then modulo 2), gives the state of cells of the pattern; entries that
follow no such law are left unknown. `good` checks that every known entry is forced by known entries one step earlier,
whatever the unknown ones are, so the table is right at all times. On the diagonal everything is known. Its cells beyond the edge
have the background state, so the number read there satisfies a shift relation with factors 1, q and q^2, and all claims follow
from it and a finite evaluation.
-/

open OMA.S_oeis_a285612_c2

namespace OMA.P_oeis_a285612_c2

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

/-! ### Third order shift relations -/

/-- The shift relation with step `P` whose factors are 1, `q` and `q ^ 2`. -/
def Rel (a : ℕ → ℤ) (q : ℤ) (n0 P : ℕ) : Prop := ∀ n, n0 ≤ n →
  a (n + 3 * P) = (1 + q + q ^ 2) * a (n + 2 * P) - (q + q ^ 2 + q ^ 3) * a (n + P) + q ^ 3 * a n

lemma Rel.of_split {a c e : ℕ → ℤ} {q : ℤ} {n0 P : ℕ} (h : ∀ n, n0 ≤ n → a (n + P) = q * a n + (c n + e n))
    (hc : ∀ n, n0 ≤ n → c (n + P) = c n) (he : ∀ n, n0 ≤ n → e (n + P) = q ^ 2 * e n) : Rel a q n0 P := by
  intro n hn
  have a1 := h n hn
  have a2 := h (n + P) (by omega)
  have a3 := h (n + P + P) (by omega)
  rw [hc _ (by omega), hc _ hn, he _ (by omega), he _ hn] at a3
  rw [hc _ hn, he _ hn] at a2
  rw [show n + 3 * P = n + P + P + P by ring, show n + 2 * P = n + P + P by ring]
  linear_combination a3 - (1 + q ^ 2) * a2 + q ^ 2 * a1

lemma cv_lin3 (a : ℕ → ℤ) (q : ℤ) (n0 P : ℕ) (h : Rel a q n0 P) (D : List ℤ) : Rel (cv a D) q (n0 + D.length) P := by
  induction D with
  | nil => intro n _; simp [cv]
  | cons d D ih =>
    intro n hn
    rw [List.length_cons] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := h (n + 1) (by omega)
    have h2 := ih n (by omega)
    rw [show n + 1 + 3 * P = n + 3 * P + 1 by ring, show n + 1 + 2 * P = n + 2 * P + 1 by ring,
      show n + 1 + P = n + P + 1 by ring] at h1 ⊢
    rw [cv, cv, cv, cv, h2, h1]
    ring

/-- Two sequences with the same shift relation agree once they agree on a finite range. -/
theorem eq3 (a b : ℕ → ℤ) (q : ℤ) (n0 P : ℕ) (hP : 0 < P) (ha : Rel a q n0 P) (hb : Rel b q n0 P)
    (h0 : ∀ n, n0 ≤ n → n < n0 + 3 * P → a n = b n) : ∀ n, n0 ≤ n → a n = b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h' : n < n0 + 3 * P
    · exact h0 n hn h'
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 * P := ⟨n - 3 * P, by omega⟩
      rw [ha m (by omega), hb m (by omega), ih m (by omega) (by omega), ih (m + P) (by omega) (by omega),
        ih (m + 2 * P) (by omega) (by omega)]

/-- The product identity, from the shift relation and a finite check. -/
theorem cv_all3 (a b : ℕ → ℤ) (hab : ∀ n, a n = b n) (q : ℤ) (n0 P : ℕ) (hP : 0 < P) (h : Rel a q n0 P)
    (D N : List ℤ) (hN : N.length ≤ n0 + D.length)
    (h0 : (allB (n0 + D.length + 3 * P) fun n => cv b D n == N.getD n 0) = true) : ∀ n, cv a D n = N.getD n 0 := by
  obtain rfl : a = b := funext hab
  have f : ∀ n, n < n0 + D.length + 3 * P → cv a D n = N.getD n 0 := fun n hn => by
    have := allB_iff _ _ h0 n hn
    simpa using this
  have z : ∀ n, n0 + D.length ≤ n → N.getD n 0 = 0 := fun n hn => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  intro n
  by_cases hn : n < n0 + D.length
  · exact f n (by omega)
  · rw [z n (by omega)]
    exact eq3 (cv a D) (fun _ => 0) q (n0 + D.length) P hP (cv_lin3 a q n0 P h D) (fun n _ => by ring)
      (fun n h1 h2 => by rw [f n h2, z n h1]) n (by omega)

/-- A closed form, from the shift relation and a finite check. -/
theorem closed3 (a b c : ℕ → ℤ) (hab : ∀ n, a n = b n) (d q : ℤ) (n0 P lo : ℕ) (hP : 0 < P) (hl : lo ≤ n0) (h : Rel a q n0 P)
    (hc : Rel c q n0 P) (h0 : (allB (n0 + 3 * P) fun n => (n < lo : Bool) || (d * b n == c n)) = true) :
    ∀ n, lo ≤ n → d * a n = c n := by
  obtain rfl : a = b := funext hab
  have f : ∀ n, lo ≤ n → n < n0 + 3 * P → d * a n = c n := fun n h1 h2 => by
    have := allB_iff _ _ h0 n h2
    simpa [show ¬ n < lo by omega] using this
  intro n hn
  by_cases hn' : n < n0
  · exact f n hn (by omega)
  · refine eq3 (fun n => d * a n) c q n0 P hP (fun n hn => ?_) hc (fun n h1 h2 => f n (by omega) h2) n (by omega)
    beta_reduce; rw [h n hn]; ring

/-- A sequence given by two formulas, one for each parity. -/
lemma Rel.par (E O : ℕ → ℤ) (q : ℤ) (n0 p : ℕ)
    (hE : ∀ m, E (m + 3 * p) = (1 + q + q ^ 2) * E (m + 2 * p) - (q + q ^ 2 + q ^ 3) * E (m + p) + q ^ 3 * E m)
    (hO : ∀ m, O (m + 3 * p) = (1 + q + q ^ 2) * O (m + 2 * p) - (q + q ^ 2 + q ^ 3) * O (m + p) + q ^ 3 * O m) :
    Rel (fun n => if n % 2 = 0 then E (n / 2) else O (n / 2)) q n0 (2 * p) := by
  intro n _
  beta_reduce
  rw [show (n + 3 * (2 * p)) % 2 = n % 2 by omega, show (n + 2 * (2 * p)) % 2 = n % 2 by omega,
    show (n + 2 * p) % 2 = n % 2 by omega, show (n + 3 * (2 * p)) / 2 = n / 2 + 3 * p by omega,
    show (n + 2 * (2 * p)) / 2 = n / 2 + 2 * p by omega, show (n + 2 * p) / 2 = n / 2 + p by omega]
  split_ifs
  · exact hE _
  · exact hO _

/-! ### Reading the diagonal as a number -/

section Diag

/-- The word `g 0 n, ..., g n n` with `g 0 n` as unit digit. -/
def WL (g : ℕ → ℕ → ℤ) (B : ℤ) (n : ℕ) : ℤ := sm (n + 1) fun u => g u n * B ^ u

/-- The word `g 0 n, ..., g n n` with `g n n` as unit digit. -/
def WR (g : ℕ → ℕ → ℤ) (B : ℤ) (n : ℕ) : ℤ := sm (n + 1) fun u => g u n * B ^ (n - u)

variable (g : ℕ → ℕ → ℤ) (B : ℤ) (K p : ℕ)

lemma WL_rel (h1 : ∀ u n, K ≤ u → K ≤ n → g (u + p) (n + 2 * p) = g u n)
    (h2 : ∀ u n, 2 * u + K ≤ n + 2 → g u (n + 2 * p) = g u n)
    (h4 : ∀ u n, K ≤ n → n < u → g (u + 2 * p) (n + 2 * p) = g u n) :
    Rel (WL g B) (B ^ p) (3 * K) (2 * p) := by
  refine Rel.of_split (c := fun n => ∑ u ∈ Finset.range (K + p), g u (n + 2 * p) * B ^ u -
    B ^ p * ∑ u ∈ Finset.range K, g u n * B ^ u) (e := fun n => B ^ p * ∑ j ∈ Finset.range p, g (n + 1 + j) n * B ^ (n + 1 + j)) ?_ ?_ ?_
  · intro n hn
    unfold WL
    rw [sm_eq, sm_eq, show n + 2 * p + 1 = K + p + ((n + 1 - K) + p) by omega,
      Finset.sum_range_add (fun u => g u (n + 2 * p) * B ^ u) (K + p), Finset.sum_range_add _ (n + 1 - K) p]
    conv_rhs => rw [show n + 1 = K + (n + 1 - K) by omega, Finset.sum_range_add (fun u => g u n * B ^ u) K]
    have e1 : ∑ v ∈ Finset.range (n + 1 - K), g (K + p + v) (n + 2 * p) * B ^ (K + p + v) =
        B ^ p * ∑ v ∈ Finset.range (n + 1 - K), g (K + v) n * B ^ (K + v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [show K + p + v = K + v + p by ring, h1 _ _ (by omega) (by omega), pow_add]; ring
    have e2 : ∑ j ∈ Finset.range p, g (K + p + (n + 1 - K + j)) (n + 2 * p) * B ^ (K + p + (n + 1 - K + j)) =
        B ^ p * ∑ j ∈ Finset.range p, g (K + (n + 1 - K) + j) n * B ^ (K + (n + 1 - K) + j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show K + p + (n + 1 - K + j) = K + (n + 1 - K) + j + p by ring, h1 _ _ (by omega) (by omega), pow_add]; ring
    rw [e1, e2]; ring
  · intro n hn
    beta_reduce
    congr 1
    · refine Finset.sum_congr rfl fun u hu => ?_
      have := Finset.mem_range.mp hu
      rw [h2 u (n + 2 * p) (by omega)]
    · congr 1
      refine Finset.sum_congr rfl fun u hu => ?_
      have := Finset.mem_range.mp hu
      rw [h2 u n (by omega)]
  · intro n hn
    beta_reduce
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show n + 2 * p + 1 + j = n + 1 + j + 2 * p by ring, h4 _ _ (by omega) (by omega), pow_add, two_mul, pow_add]; ring

lemma WR_rel (h1 : ∀ u n, K ≤ u → K ≤ n → g (u + p) (n + 2 * p) = g u n)
    (h2 : ∀ u n, 2 * u + K ≤ n + 2 → g u (n + 2 * p) = g u n)
    (h4 : ∀ u n, K ≤ n → n < u → g (u + 2 * p) (n + 2 * p) = g u n) :
    Rel (WR g B) (B ^ p) (3 * K) (2 * p) := by
  refine Rel.of_split (c := fun n => ∑ j ∈ Finset.range p, g (n + 1 + j) n * B ^ (p - 1 - j))
    (e := fun n => ∑ u ∈ Finset.range (K + p), g u (n + 2 * p) * B ^ (n + 2 * p - u) -
      B ^ p * ∑ u ∈ Finset.range K, g u n * B ^ (n - u)) ?_ ?_ ?_
  · intro n hn
    unfold WR
    rw [sm_eq, sm_eq, show n + 2 * p + 1 = K + p + ((n + 1 - K) + p) by omega,
      Finset.sum_range_add (fun u => g u (n + 2 * p) * B ^ (n + 2 * p - u)) (K + p), Finset.sum_range_add _ (n + 1 - K) p]
    conv_rhs => rw [show n + 1 = K + (n + 1 - K) by omega, Finset.sum_range_add (fun u => g u n * B ^ (n - u)) K]
    have e1 : ∑ v ∈ Finset.range (n + 1 - K), g (K + p + v) (n + 2 * p) * B ^ (n + 2 * p - (K + p + v)) =
        B ^ p * ∑ v ∈ Finset.range (n + 1 - K), g (K + v) n * B ^ (n - (K + v)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have := Finset.mem_range.mp hv
      rw [show K + p + v = K + v + p by ring, h1 _ _ (by omega) (by omega),
        show n + 2 * p - (K + v + p) = p + (n - (K + v)) by omega, pow_add]; ring
    have e2 : ∑ j ∈ Finset.range p, g (K + p + (n + 1 - K + j)) (n + 2 * p) * B ^ (n + 2 * p - (K + p + (n + 1 - K + j))) =
        ∑ j ∈ Finset.range p, g (K + (n + 1 - K) + j) n * B ^ (p - 1 - j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show K + p + (n + 1 - K + j) = K + (n + 1 - K) + j + p by ring, h1 _ _ (by omega) (by omega),
        show n + 2 * p - (K + (n + 1 - K) + j + p) = p - 1 - j by omega]
    rw [e1, e2]; ring
  · intro n hn
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show n + 2 * p + 1 + j = n + 1 + j + 2 * p by ring, h4 _ _ (by omega) (by omega)]
  · intro n hn
    beta_reduce
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun u hu => ?_
      have := Finset.mem_range.mp hu
      rw [h2 u (n + 2 * p) (by omega), show n + 2 * p + 2 * p - u = p + p + (n + 2 * p - u) by omega, pow_add, pow_add]; ring
    · refine Finset.sum_congr rfl fun u hu => ?_
      have := Finset.mem_range.mp hu
      rw [h2 u n (by omega), show n + 2 * p - u = p + p + (n - u) by omega, pow_add, pow_add]; ring

variable {R K p} {kn vl bm : ℕ}

/-- The diagonal entries of the table, as numbers; beyond the edge the background. -/
def dgn (K p vl bm u n : ℕ) : ℤ :=
  if (if 2 * u ≤ n then Nat.testBit vl (pos K p (rp K p u) (rp K p u) (rp K p (n + 2 - 2 * u))) else
    Nat.testBit bm (rp K p (n + 2))) then 1 else 0

lemma rp_per2 (n : ℕ) (h : K ≤ n) : rp K p (n + 2 * p) = rp K p n := by
  rw [show n + 2 * p = n + p + p by ring, rp_per K p _ (by omega), rp_per K p _ h]

lemma dgn1 (u n : ℕ) (hu : K ≤ u) (hn : K ≤ n) : dgn K p vl bm (u + p) (n + 2 * p) = dgn K p vl bm u n := by
  unfold dgn
  rw [rp_per K p u hu, show n + 2 * p + 2 = n + 2 + 2 * p by ring, rp_per2 (n + 2) (by omega)]
  by_cases h : 2 * u ≤ n
  · rw [if_pos h, if_pos (show 2 * (u + p) ≤ n + 2 * p by omega), show n + 2 + 2 * p - 2 * (u + p) = n + 2 - 2 * u by omega]
  · rw [if_neg h, if_neg (show ¬ 2 * (u + p) ≤ n + 2 * p by omega)]

lemma dgn2 (hK : 2 ≤ K) (u n : ℕ) (h : 2 * u + K ≤ n + 2) : dgn K p vl bm u (n + 2 * p) = dgn K p vl bm u n := by
  unfold dgn
  rw [if_pos (show 2 * u ≤ n by omega), if_pos (show 2 * u ≤ n + 2 * p by omega),
    show n + 2 * p + 2 - 2 * u = n + 2 - 2 * u + 2 * p by omega, rp_per2 (n + 2 - 2 * u) (by omega)]

lemma dgn4 (u n : ℕ) (hn : K ≤ n) (h : n < u) : dgn K p vl bm (u + 2 * p) (n + 2 * p) = dgn K p vl bm u n := by
  unfold dgn
  rw [if_neg (show ¬ 2 * u ≤ n by omega), if_neg (show ¬ 2 * (u + 2 * p) ≤ n + 2 * p by omega),
    show n + 2 * p + 2 = n + 2 + 2 * p by ring, rp_per2 (n + 2) (by omega)]

lemma diag_eq (h : good R K p kn vl bm = true) (hk : (allB (K + p) fun a => allB (K + p) fun c =>
    (2 * a + c < 2 : Bool) || Nat.testBit kn (pos K p a a c)) = true) (n u : ℕ) :
    ((q R n u u).toNat : ℤ) = dgn K p vl bm u n := by
  have hp : 0 < p ∧ 2 ≤ K := by
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.2, h.1.2⟩
  have e : q R n u u = (if 2 * u ≤ n then Nat.testBit vl (pos K p (rp K p u) (rp K p u) (rp K p (n + 2 - 2 * u))) else
      Nat.testBit bm (rp K p (n + 2))) := by
    split_ifs with hu
    · have a := table h n u u (n + 2 - 2 * u) (by omega)
      have b := allB_iff _ _ (allB_iff _ _ hk (rp K p u) (rp_lt K p _ hp.1)) (rp K p (n + 2 - 2 * u)) (rp_lt K p _ hp.1)
      have z : ¬ 2 * rp K p u + rp K p (n + 2 - 2 * u) < 2 := by unfold rp; split_ifs <;> omega
      simp only [z, decide_false, Bool.false_or] at b
      unfold ok at a
      rw [b] at a
      simpa using a
    · exact out h n u u (by omega)
  rw [e, dgn]
  generalize (if 2 * u ≤ n then Nat.testBit vl (pos K p (rp K p u) (rp K p u) (rp K p (n + 2 - 2 * u))) else
      Nat.testBit bm (rp K p (n + 2))) = z
  cases z <;> rfl

/-- Reading the diagonal from the corner to the origin: the origin is the unit digit. -/
lemma dleft_eq (h : good R K p kn vl bm = true) (hk : (allB (K + p) fun a => allB (K + p) fun c =>
    (2 * a + c < 2 : Bool) || Nat.testBit kn (pos K p a a c)) = true) (B : ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), ((q R n (n - i) (n - i)).toNat : ℤ) * B ^ (n - i) = WL (dgn K p vl bm) B n := by
  unfold WL
  rw [sm_eq, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [show n - (n + 1 - 1 - i) = i by omega, diag_eq h hk n i]

/-- Reading the diagonal from the origin to the corner: the corner is the unit digit. -/
lemma dright_eq (h : good R K p kn vl bm = true) (hk : (allB (K + p) fun a => allB (K + p) fun c =>
    (2 * a + c < 2 : Bool) || Nat.testBit kn (pos K p a a c)) = true) (B : ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), ((q R n i i).toNat : ℤ) * B ^ (n - i) = WR (dgn K p vl bm) B n := by
  unfold WR
  rw [sm_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [diag_eq h hk n i]

lemma dleft_rel (hK : 2 ≤ K) (B : ℤ) : Rel (WL (dgn K p vl bm) B) (B ^ p) (3 * K) (2 * p) :=
  WL_rel _ B K p (fun u n a b => dgn1 u n a b) (fun u n a => dgn2 hK u n a) (fun u n a b => dgn4 u n a b)

lemma dright_rel (hK : 2 ≤ K) (B : ℤ) : Rel (WR (dgn K p vl bm) B) (B ^ p) (3 * K) (2 * p) :=
  WR_rel _ B K p (fun u n a b => dgn1 u n a b) (fun u n a => dgn2 hK u n a) (fun u n a b => dgn4 u n a b)

end Diag

/-! ### Binary digits read in base 10 -/

lemma bd_odd (m : ℕ) : Nat.ofDigits 10 (Nat.digits 2 (2 * m + 1)) = 10 * Nat.ofDigits 10 (Nat.digits 2 m) + 1 := by
  have h : Nat.digits 2 (2 * m + 1) = ((2 * m + 1) % 2) :: Nat.digits 2 ((2 * m + 1) / 2) := Nat.digits_add_two_add_one 0 (2 * m)
  rw [h, Nat.ofDigits_cons, show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]
  push_cast; ring

lemma bd_even (m : ℕ) (hm : 0 < m) : Nat.ofDigits 10 (Nat.digits 2 (2 * m)) = 10 * Nat.ofDigits 10 (Nat.digits 2 m) := by
  rw [Nat.digits_of_two_le_of_pos (by norm_num) (by omega), Nat.ofDigits_cons, show 2 * m % 2 = 0 by omega,
    show 2 * m / 2 = m by omega]
  simp

lemma bd_ones (k : ℕ) : 9 * Nat.ofDigits 10 (Nat.digits 2 (2 ^ k - 1)) + 1 = 10 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : 0 < 2 ^ k := by positivity
    rw [show 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 by rw [pow_succ]; omega, bd_odd, pow_succ]
    omega

lemma bd_three (k : ℕ) : 9 * Nat.ofDigits 10 (Nat.digits 2 (3 * 2 ^ k - 1)) + 1 = 91 * 10 ^ k := by
  induction k with
  | zero => norm_num [Nat.ofDigits_cons]
  | succ k ih =>
    have : 0 < 2 ^ k := by positivity
    rw [show 3 * 2 ^ (k + 1) - 1 = 2 * (3 * 2 ^ k - 1) + 1 by rw [pow_succ]; omega, bd_odd, pow_succ]
    omega

/-! ### The table for this rule -/

def kn : ℕ := 10715086071862673209484250482485414107370229933083396978113407513718450923231417987327414890021988470015229615814502010318163571046419506550894506154229024170860105208486256365402269454161597085176087267511092766629420455416613096112917134903888006874167401753638314664695136851650833586300521814163455
def vl : ℕ := 10673363070235307217815248087565579771865927328590752810885274474158919399735537304916267693521913752655035796638579679068106026406835666190982906309006701277562516262429115149330480647030985307904244022069911612744365871641477763822824322341511202493062011674009825063765510229906298436687733400481804

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma tab : good 62 8 2 kn vl 0 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma known : (allB (8 + 2) fun a => allB (8 + 2) fun c =>
    (2 * a + c < 2 : Bool) || Nat.testBit kn (pos 8 2 a a c)) = true := by decide +kernel

lemma st : ∀ t x y, state t x y = q 62 t x.natAbs y.natAbs :=
  unfold_q 62 state (fun x y => rfl) (fun t x y => by first | rfl | (rw [state, ca, Nat.add_comm]))

def aZ (n : ℕ) : ℤ := (a n : ℤ)
def G : ℕ → ℕ → ℤ := dgn 8 2 vl 0

lemma a_W (n : ℕ) : aZ n = WL G 10 n := by
  refine Eq.trans ?_ (dleft_eq tab known (10 : ℤ) n)
  unfold aZ a
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [st, show (((i : ℕ) : ℤ) - (n : ℤ)).natAbs = n - i by omega] <;> first
  | rfl
  | (rcases Bool.eq_false_or_eq_true (q 62 n (n - i) (n - i)) with hz | hz <;> simp [hz])

lemma rl : Rel aZ 100 24 4 := by
  rw [show aZ = WL G 10 from funext a_W]
  exact dleft_rel (K := 8) (p := 2) (vl := vl) (bm := 0) (by norm_num) (10 : ℤ)

def D : List ℤ := [1, -1, -10, 10]
def N : List ℤ := [1, 0, -1, 0, 10]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma hc : ∀ n, cv aZ D n = N.getD n 0 :=
  cv_all3 aZ (WL G 10) a_W 100 24 4 (by norm_num) rl D N (by decide) (by decide +kernel)

def Ev (m : ℕ) : ℤ := 10 * (10 ^ m - 1)
def Od (m : ℕ) : ℤ := 10 * 10 ^ m - 10

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma cl : ∀ n, 2 ≤ n → 9 * aZ n = (fun n => if n % 2 = 0 then Ev (n / 2) else Od (n / 2)) n :=
  closed3 aZ (WL G 10) _ a_W 9 100 24 4 2 (by norm_num) (by norm_num) rl
    (Rel.par Ev Od 100 24 2 (fun m => by unfold Ev; ring) (fun m => by unfold Od; ring)) (by decide +kernel)

lemma cle (m : ℕ) (hm : 2 ≤ 2 * m) : 9 * aZ (2 * m) = 10 * (10 ^ m - 1) := by
  have h := cl (2 * m) hm
  beta_reduce at h
  rw [if_pos (by omega), show 2 * m / 2 = m by omega] at h
  exact h

lemma clo (m : ℕ) (hm : 2 ≤ 2 * m + 1) : 9 * aZ (2 * m + 1) = 10 * 10 ^ m - 10 := by
  have h := cl (2 * m + 1) hm
  beta_reduce at h
  rw [if_neg (by omega), show (2 * m + 1) / 2 = m by omega] at h
  exact h

open PowerSeries in
theorem result :
    (PowerSeries.mk a * ((1 - X) * (1 - 10 * X ^ 2)) =
      (1 - X ^ 2 + 10 * X ^ 4 : PowerSeries ℤ)) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 0 → (a n : ℚ) = 10 * (10 ^ (n / 2) - 1) / 9) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 1 → (a n : ℚ) = (10 ^ ((n + 1) / 2) - 10) / 9) ∧
    (∀ n : ℕ, 4 < n → a n = a (n - 1) + 10 * a (n - 2) - 10 * a (n - 3)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := gf_of aZ D N hc
    have e1 : pl D = (1 - X) * (1 - 10 * X ^ 2) := by
      simp only [D, pl, map_neg, map_ofNat, map_one, map_zero]; ring
    have e2 : pl N = 1 - X ^ 2 + 10 * X ^ 4 := by
      simp only [N, pl, map_neg, map_ofNat, map_one, map_zero]; ring
    rw [e1, e2] at h
    exact h
  · intro n hn h2
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    have h := cle m (by omega)
    rw [show 2 * m / 2 = m by omega]
    have h' : (9 : ℚ) * (a (2 * m) : ℚ) = 10 * (10 ^ m - 1) := by exact_mod_cast h
    linarith
  · intro n hn h2
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    have h := clo m (by omega)
    rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
    have h' : (9 : ℚ) * (a (2 * m + 1) : ℚ) = 10 * 10 ^ m - 10 := by exact_mod_cast h
    rw [pow_succ]
    linarith
  · intro n hn
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 5 := ⟨n - 5, by omega⟩
    have h := hc (t + 5)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp only [N, List.length_cons, List.length_nil]; omega)] at h
    have h' : (1) * aZ (t + 5) + ((-1) * aZ (t + 4) + ((-10) * aZ (t + 3) + ((10) * aZ (t + 2) + (0)))) = 0 := h
    simp only [aZ] at h'
    simp only [show t + 5 - 1 = t + 4 by omega, show t + 5 - 2 = t + 3 by omega, show t + 5 - 3 = t + 2 by omega]
    linarith

end OMA.P_oeis_a285612_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a285612_c2.main :=
  OMA.P_oeis_a285612_c2.result
