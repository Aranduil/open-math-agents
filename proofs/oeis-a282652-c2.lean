import OMAStatements.S_oeis_a282652_c2

/-!
Proof for oeis-a282652-c2 (two-dimensional Rule 491).

Known result: @chalu72 posted an earlier Lean proof of the corrected statement in
https://github.com/lefttosolve2/open-math-agents/issues/148589
(branch a282652-corrected). The proof below was written independently.

Idea: write s = t + 2 - x - y for the distance of the cell (x, y) of the first quadrant from the edge at time t. For each
class of (x, y, s) (exact below 8, then modulo 4) a finite table lists which patterns can occur there, a pattern being the
state of the cell together with its number of ON neighbours. One step of the rule is checked for every class and all states of the 13
cells at distance at most 2 (`chk`, with truth tables stored as numbers), so only listed patterns ever occur (`allowed`). On the
x-axis the listed patterns fix the state, so the number read there satisfies a linear shift relation, and all claims follow from it
and a finite evaluation.
-/

open OMA.S_oeis_a282652_c2

namespace OMA.P_oeis_a282652_c2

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

/-- One entry follows from its neighbours one step earlier. If `e` holds, the cell is on the diagonal, and the pattern is symmetric. -/
def ck (zx zy zs e : Bool) (xl x xr yd y yu s0 s1 s2 : ℕ) : Bool :=
  if !(zx && zy && zs) && Nat.testBit kn (pos K p x y s2) then
    opt kn vl (pos K p x y s1) fun c => opt kn vl (pos K p xr y s0) fun r => (if e then (fun g => g r) else opt kn vl (pos K p x yu s0)) fun u =>
      (if zx then (fun g => g r) else opt kn vl (pos K p xl y s2)) fun l =>
        (if e then (fun g => g l) else if zy then (fun g => g u) else opt kn vl (pos K p x yd s2)) fun d =>
          (nx R c l r d u == Nat.testBit vl (pos K p x y s2))
  else true

def ckn (x y s : ℕ) : Bool :=
  ck R K p kn vl (x == 0) (y == 0) (s == 0) (x == y && x < K) (rp K p (x - 1)) (rp K p x) (rp K p (x + 1))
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
      obtain ⟨x', hx', x0, x1, x2, x3, x4⟩ : ∃ x', x' < K + p + 1 ∧ (x' == 0) = (x == 0) ∧ rp K p (x' - 1) = rp K p (x - 1) ∧
          rp K p x' = rp K p x ∧ rp K p (x' + 1) = rp K p (x + 1) ∧ (x' < K → x' = x) := by
        rcases x with _ | x
        · exact ⟨0, by omega, rfl, rfl, rfl, rfl, fun _ => rfl⟩
        · refine ⟨rp K p x + 1, by have := rp_lt K p x hp; omega, rfl, rp_rp K p x, rp_add K p x 1, ?_, ?_⟩
          · rw [add_assoc, rp_add, add_assoc]
          · intro h; unfold rp at h ⊢; split_ifs at h ⊢ <;> omega
      obtain ⟨y', hy', y0, y1, y2, y3, y4⟩ : ∃ y', y' < K + p + 1 ∧ (y' == 0) = (y == 0) ∧ rp K p (y' - 1) = rp K p (y - 1) ∧
          rp K p y' = rp K p y ∧ rp K p (y' + 1) = rp K p (y + 1) ∧ (y' < K → y' = y) := by
        rcases y with _ | y
        · exact ⟨0, by omega, rfl, rfl, rfl, rfl, fun _ => rfl⟩
        · refine ⟨rp K p y + 1, by have := rp_lt K p y hp; omega, rfl, rp_rp K p y, rp_add K p y 1, ?_, ?_⟩
          · rw [add_assoc, rp_add, add_assoc]
          · intro h; unfold rp at h ⊢; split_ifs at h ⊢ <;> omega
      obtain ⟨e, he, key⟩ : ∃ e : Bool, (e = true → x = y) ∧ ck R K p kn vl (x == 0) (y == 0) (s == 0) e (rp K p (x - 1)) (rp K p x)
          (rp K p (x + 1)) (rp K p (y - 1)) (rp K p y) (rp K p (y + 1)) (rp K p s) (rp K p (s + 1)) (rp K p (s + 2)) = true := by
        refine ⟨x' == y' && decide (x' < K), ?_, ?_⟩
        · intro h
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
          rw [← x4 h.2, ← y4 (h.1 ▸ h.2), h.1]
        · have := allB_iff _ _ (allB_iff _ _ (allB_iff _ _ h1 x' hx') y' hy') (rp K p s) (rp_lt K p _ hp)
          unfold ckn at this
          rw [x0, x1, x2, x3, y0, y1, y2, y3, rp_rp, rp_add, rp_add, rp_zero K p s (by omega)] at this
          exact this
      unfold ck at key
      by_cases hk : Nat.testBit kn (pos K p (rp K p x) (rp K p y) (rp K p (s + 2))) = true
      · have z : (!((x == 0) && (y == 0) && (s == 0))) = true := by
          rw [Bool.not_eq_true', Bool.eq_false_iff]
          simp only [ne_eq, Bool.and_eq_true, beq_iff_eq]
          omega
        rw [z, hk, Bool.and_self, if_pos rfl] at key
        have k1 := opt_ok _ _ _ _ key _ (ih x y (s + 1) (by omega))
        have k2 := opt_ok _ _ _ _ k1 _ (ih (x + 1) y s (by omega))
        have k5 : (nx R (q R t x y) (q R t (x - 1 + (1 - x)) y) (q R t (x + 1) y) (q R t x (y - 1 + (1 - y)))
            (q R t x (y + 1)) == Nat.testBit vl (pos K p (rp K p x) (rp K p y) (rp K p (s + 2)))) = true := by
          cases e with
          | true =>
            obtain rfl := he rfl
            simp only [if_true] at k2
            rw [q_symm R t x (x - 1 + (1 - x)), q_symm R t x (x + 1)]
            rcases x with _ | x
            · exact k2
            · rw [if_neg (by simp)] at k2
              rw [show x + 1 - 1 + (1 - (x + 1)) = x by omega]
              exact opt_ok _ _ _ _ k2 _ (ih x (x + 1) (s + 2) (by omega))
          | false =>
            simp only [Bool.false_eq_true, if_false] at k2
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

/-- A second order relation is also a third order one. -/
lemma Rel.of2 {a : ℕ → ℤ} {q : ℤ} {n0 P : ℕ} (h : ∀ n, n0 ≤ n → a (n + 2 * P) = (q + 1) * a (n + P) - q * a n) : Rel a q n0 P := by
  intro n hn
  have a1 := h n hn
  have a2 := h (n + P) (by omega)
  rw [show n + P + 2 * P = n + 3 * P by ring, show n + P + P = n + 2 * P by ring] at a2
  linear_combination a2 - q ^ 2 * a1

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

/-! ### Truth tables

A number below 2 ^ 8192 is read as the truth table of a statement about 13 unknown cells; the bit operations treat all cases at once. -/

/-- `f n`, with `n` evaluated first. -/
def fc {α : Type} (n : ℕ) (f : ℕ → α) : α := match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

lemma fc_eq {α : Type} (n : ℕ) (f : ℕ → α) : fc n f = f n := by cases n <;> rfl

def FF : ℕ := 1090748135619415929462984244733782862448264161996232692431832786189721331849119295216264234525201987223957291796157025273109870820177184063610979765077554799078906298842192989538609825228048205159696851613591638196771886542609324560121290553901886301017900252535799917200010079600026535836800905297805880952350501630195475653911005312364560014847426035293551245843928918752768696279344088055617515694349945406677825140814900616105920256438504578013326493565836047242407382442812245131517757519164899226365743722432277368075027627883045206501792761700945699168497257879683851737049996900961120515655050115561271491492515342105748966629547032786321505730828430221664970324396138635251626409516168005427623435996308921691446181187406395310665404885739434832877428167407495370993511868756359970390117021823616749458620969857006263612082706715408157066575137281027022310927564910276759160520878304632411049364568754920967322982459184763427383790272448438018526977764941072715611580434690827459339991961414242741410599117426060556483763756314527611362658628383368621157993638020878537675545336789915694234433955666315070087213535470255670312004130725495834508357439653828936077080978550578912967907352780054935621561090795845172954115972927479877527738560008204118558930004777748727761853813510493840581861598652211605960308356405941821189714037868726219481498727603653616298856174822413033485438785324024751419417183012281078209729303537372804574372095228703622776363945290869806258422355148507571039619387449629866808188769662815778153079393179093143648340761738581819563002994422790754955061288818308430079648693232179158765918035565216157115402992120276155607873107937477466841528362987708699450152031231862594203085693838944657061346236704234026821102958954951197087076546186622796294536451620756509351018906023773821539532776208676978589731966330308893304665169436185078350641568336944530051437491311298834367265238595404904273455928723949525227184617404367854754610474377019768025576605881038077270707717942221977090385438585844095492116099852538903974655703943973086090930596963360767529964938414598185705963754561497355827813623833288906309004288017321424808663962671333528009232758350873059614118723781422101460198615747386855096896089189180441339558524822867541113212638793675567650340362970031930023397828465318547238244232028015189689660418822976000815437610652254270163595650875433851147123214227266605403581781469090806576468950587661997186505665475715792895

/-- The table of the unknown number `i`. -/
def cl13 (i : ℕ) : ℕ := FF / (2 ^ 2 ^ i + 1) * 2 ^ 2 ^ i

/-- One of the two halves of a pattern mask. -/
def sel (b : Bool) (n : ℕ) : ℕ := if b then n else 0

/-- The table of: the pattern (cell `c`, neighbours `a b d e`) belongs to the mask `m`. -/
def NT (m c a b d e : ℕ) : ℕ := fc m fun m =>
  fc (a ^^^ b) fun p => fc (a &&& b) fun g => fc (d ^^^ e) fun q => fc (d &&& e) fun h => fc (p &&& q) fun k => fc (g ^^^ h) fun w =>
  fc (p ^^^ q) fun s0 => fc (w ^^^ k) fun s1 => fc ((g &&& h) ||| (k &&& w)) fun s2 =>
  fc (FF ^^^ c) fun nc => fc (FF ^^^ s0) fun n0 => fc (FF ^^^ s1) fun n1 => fc (FF ^^^ s2) fun n2 =>
  (((n0 &&& n1) &&& n2) &&& (sel (Nat.testBit m 0) nc ||| sel (Nat.testBit m 1) c)) |||
  ((((s0 &&& n1) &&& n2) &&& (sel (Nat.testBit m 2) nc ||| sel (Nat.testBit m 3) c)) |||
  ((((n0 &&& s1) &&& n2) &&& (sel (Nat.testBit m 4) nc ||| sel (Nat.testBit m 5) c)) |||
  ((((s0 &&& s1) &&& n2) &&& (sel (Nat.testBit m 6) nc ||| sel (Nat.testBit m 7) c)) |||
  (s2 &&& (sel (Nat.testBit m 8) nc ||| sel (Nat.testBit m 9) c)))))

lemma tb_FF (J : ℕ) (hJ : J < 8192) : Nat.testBit FF J = true := by
  rw [show FF = 2 ^ 8192 - 1 by decide +kernel, Nat.testBit_two_pow_sub_one]; simpa using hJ

lemma tb_sel (b : Bool) (n J : ℕ) : Nat.testBit (sel b n) J = (b && Nat.testBit n J) := by cases b <;> simp [sel]

lemma NT_val (m c a b d e J : ℕ) (hJ : J < 8192) : Nat.testBit (NT m c a b d e) J =
    Nat.testBit m ((Nat.testBit c J).toNat + 2 * ((Nat.testBit a J).toNat + (Nat.testBit b J).toNat + (Nat.testBit d J).toNat +
      (Nat.testBit e J).toNat)) := by
  unfold NT
  simp only [fc_eq, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, tb_FF J hJ, tb_sel]
  generalize Nat.testBit c J = c
  generalize Nat.testBit a J = a
  generalize Nat.testBit b J = b
  generalize Nat.testBit d J = d
  generalize Nat.testBit e J = e
  cases c <;> cases a <;> cases b <;> cases d <;> cases e <;> simp

/-- Position numbers of the 13 cells at distance at most 2, from the offsets (each increased by 2). -/
def idn (u v : ℕ) : ℕ := (1856967521130395684923507968 >>> (4 * (5 * u + v))) % 16
def ofx (i : ℕ) : ℕ := (898378913424146 >>> (4 * i)) % 16
def ofy (i : ℕ) : ℕ := (865401586258466 >>> (4 * i)) % 16

lemma id_ck : ∀ u < 5, ∀ v < 5, (2 ≤ u + v ∧ u + v ≤ 6 ∧ u ≤ v + 2 ∧ v ≤ u + 2) →
    idn u v < 13 ∧ ofx (idn u v) = u ∧ ofy (idn u v) = v := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma cl_ck : (allB 13 fun i => fc (cl13 i) fun c => allB 8192 fun J => Nat.testBit c J == Nat.testBit J i) = true := by decide +kernel

lemma cl_val (i J : ℕ) (hi : i < 13) (hJ : J < 8192) : Nat.testBit (cl13 i) J = Nat.testBit J i := by
  have h := allB_iff _ _ cl_ck i hi
  rw [fc_eq] at h
  exact beq_iff_eq.mp (allB_iff _ _ h J hJ)

/-- The mirrored left (or lower) neighbour. -/
def mr (x : ℕ) : ℕ := x - 1 + (1 - x)

/-- The pattern around a cell: its state plus twice the number of ON neighbours. -/
def code (R t x y : ℕ) : ℕ := (q R t x y).toNat + 2 * ((q R t (mr x) y).toNat + (q R t (x + 1) y).toNat + (q R t x (mr y)).toNat +
  (q R t x (y + 1)).toNat)

lemma q_code (R t x y : ℕ) : q R (t + 1) x y = Nat.testBit R (code R t x y) := rfl

/-! ### The table of possible patterns for Rule 491 -/

/-- Ten bits for each class (x, y, s): which patterns can occur there. -/
def tbl : ℕ := 419633492511309299773333641636588311625720049139317170293547163969445728979977291048675373547377263115508390605106519506734845381783487229744654040725978749123271483148742400392620322240939578670335597542131337930181507492552585727809164836753260536185083940537348406695476396321648746656832162670518922359537412605243103734462109542994236733718340528365086107090245654522903419981592312184564745067109469856994313658324905119267587392634845401558460101782512963151455183965195147481786857996318924185151859812985862463654240317230807035999016250003992128644402567929433592045493502390108866123314250574092012491770799082583613318307087488008441336007143253659447643267961176099224058007520028189358074844382027200841650260081788576487619527217058793922577524978605128874525184712280985707262944256198979654845068067423100309483262121129828936301086456002464094093204772750567105381960794176542594046455492866391216094310172992297184563174757400025564309852843239509711497964020276893867593437897017719144052137727284479325302824442951681306671288768496878489669338963515561699193742067904477753521337986936148540716955098122184689780265743148622574717219663341439279466562516364730911358378386727812095873146218044050655040870584320671576459104593000245320098472408547484169974609969483627692355736467348149257245896294909179372607350817884901578810249574683021560405205581441702843973814969760193962218797381721327606474296924040474921829251237667707102927936254570150099650945165065589317559369624376484217192798505628286660913163057905696058750845873512521511781357543269493417930322242301143105939972335556833449164512135528909292104001696078184508471528772316799730404699746442397878015798591711684473325991653794167855494827557915266369146124057519506563045132949120349780104208712612419459919070307736035880807312576043149862427279999803843430713432037689843399213885747589467447230645666347639503339561573682964189864672457799317131708194399452967736455159553999412137841698069811788700670453373797162553073967862459988217850561682166944273137795341523376152857221128273887167081446584689010470308320750938664202680920986125807868959336222526873485996381868813165813152842281863806789504095023674039154468407486850318741232840024675844831461484135810798876808617509779232951857035151683963607539844060136170048337665560780856050594743139447076913213364501203991075527396130891096506303176445181226297209870445430703855462878801741648482968249166216604886152638280851882099802660017281071699185038247549723337495304478442266505760728405904624049205280993916314321709578349416719803399583633360163001935264948265706065167898087671844566723029099618549538122500529699301995698540024273687858241287889414620096162382146000760842549340654296362544998945788598073197571562645158710869456428214573577087507287169115709504246996128178430122481843955445272532943752493845615922268308533724991294859111082248048567257986134648057618733068729441728915767546415381581331424659952939654571127952888498314084103444586713741473052963360344703410979756450492899745346670187599693023942824872684058860977234279251316627290914805232128228715164049369762124843118567664408508707375001874303895175759943431685930754500496866288875367303066533853797421007414093667724649208409719017951805084612664147007003080086077246500261382921259055006177694677760379861639525068154553870372116632386378512319150152569353851138885006854559522483432944210176083815329204734544998068162723177031447895290570151649951190918153338909294779663065810903131472333388915779054334429265860033735370039815128577297801812669954066063073808663842324727412371350551040721680374910447554391734441607586994941874599136585111149892338735340458599687321093282962353827397482802867611288464608635497781756824852752276053075737234333234012555998792950617599058741123711861850988634193870671624988998766004076066177731344075225069195254104094068939125762789325379605996918502332110902358532593223390622975814782969230640453743353813223822549580844684528702131771368576118931685135304635498438852229188957616239559717044125770239390452283813545611661317748613648720136084109991235725889144057081508527441783342687180998176471266668205575699782545954573809246466544832588795377589948194793831527230259189516012822779244234910996834806916403249909563828675271483139640190827621580853346949892298411972658351140661035490156982551292758217160842192846963890251043344755157321927358742651212577694092526694151426878609672240660599493832335270543259490178460341905363679983924845616775475762590645534250150441606167374964903608971413619138756711481466148266624524213114223137547708398501908252568358823242154257551478876370212480743428215529785746737887417274329992089842138739787941860475536762304493071471576478144928574680368521953242635391171382918977050068069277186644573557874922885150977831497094719490170320474007007347420103494544134267155871688156312770984638288084042220611688146610314844069636933745552489034157515784865842032367004578729327864988159094114593297687335974441193192140156646269583380058206917106118611412905257824894452060125772414410526555943212502985327027125466612248369607647214347906758243696703991776882105887778467217408

/-- State values on the x-axis. -/
def vl : ℕ := 1851469948821863521850980920178175158964091477696111335536538498529343290712940316509487184090074430310775288817885487719281371186828289059328509239407143364511251318331644970804660575408381451918045487892981654030547334182317337929420028702700447169000096491467467843174392867547218007903421423718981373338269269513460934699797950094696098177749356496153450933420341577631753970538019356654744652879901417041700360476078685874573106433171325396328285173030721838354813257653421404

/-- The patterns allowed around (x, y) at time t. -/
def MK (t x y : ℕ) : ℕ := if x + y < t + 2 then (tbl >>> (10 * pos 8 4 (rp 8 4 x) (rp 8 4 y) (rp 8 4 (t + 2 - x - y)))) % 1024
  else if Nat.testBit 2728 (rp 8 4 (t + 2)) then 512 else 1

/-- The truth table of the cell (a, b), seen from (x, y). -/
def EE (t x y a b : ℕ) : ℕ := fc (MK t a b) fun m => if m &&& 341 == 0 then FF else if m &&& 682 == 0 then 0 else
  cl13 (idn (a + 2 - x) (b + 2 - y))

/-- Whatever allowed patterns there are around (x, y) and its neighbours at time t, the new pattern at (x, y) is allowed. -/
def chk (t x y : ℕ) : Bool :=
  fc t fun t => fc (mr x) fun x1 => fc (x + 1) fun x2 => fc (mr y) fun y1 => fc (y + 1) fun y2 =>
  fc (EE t x y x y) fun e0 => fc (EE t x y x1 y) fun e1 => fc (EE t x y x2 y) fun e2 => fc (EE t x y x y1) fun e3 =>
  fc (EE t x y x y2) fun e4 =>
  fc (EE t x y (mr x1) y) fun f1 => fc (EE t x y (x1 + 1) y) fun f2 => fc (EE t x y x1 y1) fun f3 => fc (EE t x y x1 y2) fun f4 =>
  fc (EE t x y (mr x2) y) fun g1 => fc (EE t x y (x2 + 1) y) fun g2 => fc (EE t x y x2 y1) fun g3 => fc (EE t x y x2 y2) fun g4 =>
  fc (EE t x y x (mr y1)) fun h3 => fc (EE t x y x (y1 + 1)) fun h4 =>
  fc (EE t x y x (mr y2)) fun k3 => fc (EE t x y x (y2 + 1)) fun k4 =>
  fc (NT (MK t x y) e0 e1 e2 e3 e4 &&& (NT (MK t x1 y) e1 f1 f2 f3 f4 &&& (NT (MK t x2 y) e2 g1 g2 g3 g4 &&&
    (NT (MK t x y1) e3 f3 g3 h3 h4 &&& NT (MK t x y2) e4 f4 g4 k3 k4)))) fun c =>
  fc (NT 491 e0 e1 e2 e3 e4) fun n0 => fc (NT 491 e1 f1 f2 f3 f4) fun n1 => fc (NT 491 e2 g1 g2 g3 g4) fun n2 =>
  fc (NT 491 e3 f3 g3 h3 h4) fun n3 => fc (NT 491 e4 f4 g4 k3 k4) fun n4 =>
  c &&& (FF ^^^ NT (MK (t + 1) x y) n0 n1 n2 n3 n4) == 0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ck0 : (allB 15 fun y => allB 15 fun s => (s < 1 : Bool) || (0 + y + s < 3 : Bool) || chk (0 + y + s - 3) 0 y) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ck1 : (allB 15 fun y => allB 15 fun s => (s < 1 : Bool) || (1 + y + s < 3 : Bool) || chk (1 + y + s - 3) 1 y) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ck2 : (allB 15 fun y => allB 15 fun s => (s < 1 : Bool) || (2 + y + s < 3 : Bool) || chk (2 + y + s - 3) 2 y) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ck3 : (allB 15 fun y => allB 15 fun s => (s < 1 : Bool) || (3 + y + s < 3 : Bool) || chk (3 + y + s - 3) 3 y) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ck4 : (allB 15 fun y => allB 15 fun s => (s < 1 : Bool) || (4 + y + s < 3 : Bool) || chk (4 + y + s - 3) 4 y) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ck5 : (allB 15 fun y => allB 15 fun s => (s < 1 : Bool) || (5 + y + s < 3 : Bool) || chk (5 + y + s - 3) 5 y) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ck6 : (allB 15 fun y => allB 15 fun s => (s < 1 : Bool) || (6 + y + s < 3 : Bool) || chk (6 + y + s - 3) 6 y) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ck7 : (allB 15 fun y => allB 15 fun s => (s < 1 : Bool) || (7 + y + s < 3 : Bool) || chk (7 + y + s - 3) 7 y) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ck8 : (allB 15 fun y => allB 15 fun s => (s < 1 : Bool) || (8 + y + s < 3 : Bool) || chk (8 + y + s - 3) 8 y) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ck9 : (allB 15 fun y => allB 15 fun s => (s < 1 : Bool) || (9 + y + s < 3 : Bool) || chk (9 + y + s - 3) 9 y) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ck10 : (allB 15 fun y => allB 15 fun s => (s < 1 : Bool) || (10 + y + s < 3 : Bool) || chk (10 + y + s - 3) 10 y) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ck11 : (allB 15 fun y => allB 15 fun s => (s < 1 : Bool) || (11 + y + s < 3 : Bool) || chk (11 + y + s - 3) 11 y) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ck12 : (allB 15 fun y => allB 15 fun s => (s < 1 : Bool) || (12 + y + s < 3 : Bool) || chk (12 + y + s - 3) 12 y) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ck13 : (allB 15 fun y => allB 15 fun s => (s < 1 : Bool) || (13 + y + s < 3 : Bool) || chk (13 + y + s - 3) 13 y) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ck14 : (allB 15 fun y => allB 15 fun s => (s < 1 : Bool) || (14 + y + s < 3 : Bool) || chk (14 + y + s - 3) 14 y) = true := by decide +kernel

lemma chk_all (x y s : ℕ) (hx : x < 15) (hy : y < 15) (hs : s < 15) (h : 1 ≤ s) (h3 : 3 ≤ x + y + s) :
    chk (x + y + s - 3) x y = true := by
  have c : (allB 15 fun y => allB 15 fun s => (s < 1 : Bool) || (x + y + s < 3 : Bool) || chk (x + y + s - 3) x y) = true := by
    interval_cases x
    · exact ck0
    · exact ck1
    · exact ck2
    · exact ck3
    · exact ck4
    · exact ck5
    · exact ck6
    · exact ck7
    · exact ck8
    · exact ck9
    · exact ck10
    · exact ck11
    · exact ck12
    · exact ck13
    · exact ck14
  have := allB_iff _ _ (allB_iff _ _ c y hy) s hs
  simpa [show ¬ s < 1 by omega, show ¬ x + y + s < 3 by omega] using this

lemma bg_ck : (allB 12 fun n => (n < 2 : Bool) || (Nat.testBit 2728 (rp 8 4 (n + 1)) ==
    nx 491 (Nat.testBit 2728 n) (Nat.testBit 2728 n) (Nat.testBit 2728 n) (Nat.testBit 2728 n) (Nat.testBit 2728 n))) = true := by decide +kernel

lemma outM : ∀ t x y, t < x + y → q 491 t x y = Nat.testBit 2728 (rp 8 4 (t + 2)) := by
  intro t
  induction t with
  | zero =>
    intro x y h
    rw [q, decide_eq_false (by omega)]; decide +kernel
  | succ t ih =>
    intro x y h
    rw [q, ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega)]
    have := allB_iff _ _ bg_ck (rp 8 4 (t + 2)) (rp_lt 8 4 _ (by norm_num))
    have g : ¬ rp 8 4 (t + 2) < 2 := by unfold rp; split_ifs <;> omega
    simp only [g, decide_false, Bool.false_or, beq_iff_eq] at this
    rw [rp_add] at this
    exact this.symm

lemma out_code (t x y : ℕ) (h : t + 2 ≤ x + y) : Nat.testBit (MK t x y) (code 491 t x y) = true := by
  unfold code mr MK
  rw [outM t x y (by omega), outM t _ y (by omega), outM t (x + 1) y (by omega), outM t x _ (by omega), outM t x (y + 1) (by omega),
    if_neg (by omega)]
  cases Nat.testBit 2728 (rp 8 4 (t + 2)) <;> decide

/-- Two coordinates that behave in the same way. -/
def Sm (n m : ℕ) : Prop := n = m ∨ (11 ≤ n ∧ 11 ≤ m ∧ n % 4 = m % 4)

lemma ex_rep (n : ℕ) : ∃ m < 15, Sm m n := by
  by_cases h : n < 11
  · exact ⟨n, by omega, Or.inl rfl⟩
  · exact ⟨11 + (n - 11) % 4, by omega, Or.inr (by omega)⟩

lemma MK_sm {t t' x x' y y' s s' : ℕ} (hx : Sm x' x) (hy : Sm y' y) (hs : Sm s' s) (ht : t + 3 = x + y + s) (ht' : t' + 3 = x' + y' + s')
    (h1 : 1 ≤ s) (a b a' b' : ℕ) (ha : a' + x = a + x') (hb : b' + y = b + y') (ha1 : x ≤ a + 2 ∧ a ≤ x + 2) (hb1 : y ≤ b + 2 ∧ b ≤ y + 2)
    (hab : x + y ≤ a + b + 2 ∧ a + b ≤ x + y + 2) :
    MK t' a' b' = MK t a b := by
  unfold Sm at hx hy hs
  have e1 : rp 8 4 a' = rp 8 4 a := by unfold rp; split_ifs <;> omega
  have e2 : rp 8 4 b' = rp 8 4 b := by unfold rp; split_ifs <;> omega
  have e3 : rp 8 4 (t' + 2 - a' - b') = rp 8 4 (t + 2 - a - b) := by
    have f : (t' + 2 - a' - b') + s = (t + 2 - a - b) + s' ∨ (t' + 2 - a' - b' = 0 ∧ t + 2 - a - b = 0) := by omega
    have f1 : s ≤ (t + 2 - a - b) + 3 := by omega
    generalize t' + 2 - a' - b' = z' at *
    generalize t + 2 - a - b = z at *
    clear ha hb ha1 hb1 hab ht ht' hx hy e1 e2
    unfold rp; split_ifs <;> omega
  have e4 : rp 8 4 (t' + 2) = rp 8 4 (t + 2) := by
    have : t' = t ∨ (8 ≤ t' + 2 ∧ 8 ≤ t + 2 ∧ t' % 4 = t % 4) := by omega
    clear ha hb ha1 hb1 hab hx hy hs e1 e2 e3
    unfold rp; split_ifs <;> omega
  unfold MK
  rw [e1, e2, e3, e4]
  by_cases h : a + b < t + 2
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

lemma EE_val {t t' x x' y y' s s' J : ℕ} (hx : Sm x' x) (hy : Sm y' y) (hs : Sm s' s) (ht : t + 3 = x + y + s)
    (ht' : t' + 3 = x' + y' + s') (h1 : 1 ≤ s) (hI : ∀ a b, Nat.testBit (MK t a b) (code 491 t a b) = true) (hJ : J < 8192)
    (hJ2 : ∀ i < 13, Nat.testBit J i = q 491 t (x + ofx i - 2) (y + ofy i - 2))
    (a b a' b' : ℕ) (ha : a' + x = a + x') (hb : b' + y = b + y')
    (hd : x + y ≤ a + b + 2 ∧ a + b ≤ x + y + 2 ∧ a + y ≤ b + x + 2 ∧ b + x ≤ a + y + 2) :
    Nat.testBit (EE t' x' y' a' b') J = q 491 t a b := by
  have hb1 : (x ≤ a + 2 ∧ a ≤ x + 2) ∧ (y ≤ b + 2 ∧ b ≤ y + 2) := by omega
  rw [EE, fc_eq, MK_sm hx hy hs ht ht' h1 a b a' b' ha hb hb1.1 hb1.2 ⟨hd.1, hd.2.1⟩]
  have h := hI a b
  unfold code at h
  have hn : (q 491 t (mr a) b).toNat + (q 491 t (a + 1) b).toNat + (q 491 t a (mr b)).toNat + (q 491 t a (b + 1)).toNat ≤ 4 := by
    have z : ∀ c : Bool, c.toNat ≤ 1 := Bool.toNat_le
    have := z (q 491 t (mr a) b); have := z (q 491 t (a + 1) b); have := z (q 491 t a (mr b)); have := z (q 491 t a (b + 1))
    omega
  generalize MK t a b = m at h ⊢
  generalize (q 491 t (mr a) b).toNat + (q 491 t (a + 1) b).toNat + (q 491 t a (mr b)).toNat + (q 491 t a (b + 1)).toNat = n at h hn
  split_ifs with c1 c2
  · rw [tb_FF J hJ]
    cases hq : q 491 t a b with
    | true => rfl
    | false =>
      exfalso
      rw [hq] at h
      have e := congrArg (fun z => Nat.testBit z (2 * n)) (beq_iff_eq.mp c1)
      simp only [Nat.testBit_and, Nat.zero_testBit] at e
      rw [show (false.toNat + 2 * n) = 2 * n by simp] at h
      rw [h, Bool.true_and] at e
      clear h
      revert e; interval_cases n <;> decide
  · rw [Nat.zero_testBit]
    cases hq : q 491 t a b with
    | false => rfl
    | true =>
      exfalso
      rw [hq] at h
      have e := congrArg (fun z => Nat.testBit z (1 + 2 * n)) (beq_iff_eq.mp c2)
      simp only [Nat.testBit_and, Nat.zero_testBit] at e
      rw [show (true.toNat + 2 * n) = 1 + 2 * n by simp] at h
      rw [h, Bool.true_and] at e
      clear h
      revert e; interval_cases n <;> decide
  · have k := id_ck (a' + 2 - x') (by omega) (b' + 2 - y') (by omega) (by omega)
    rw [cl_val _ _ k.1 hJ, hJ2 _ k.1, k.2.1, k.2.2, show x + (a' + 2 - x') - 2 = a by omega, show y + (b' + 2 - y') - 2 = b by omega]

lemma chk_sound {t t' x x' y y' s s' : ℕ} (hx : Sm x' x) (hy : Sm y' y) (hs : Sm s' s) (ht : t + 3 = x + y + s)
    (ht' : t' + 3 = x' + y' + s') (h1 : 1 ≤ s) (hI : ∀ a b, Nat.testBit (MK t a b) (code 491 t a b) = true)
    (c : chk t' x' y' = true) : Nat.testBit (MK (t' + 1) x' y') (code 491 (t + 1) x y) = true := by
  obtain ⟨J, hJ, hJ2⟩ : ∃ J < 8192, ∀ i < 13, Nat.testBit J i = q 491 t (x + ofx i - 2) (y + ofy i - 2) := by
    refine ⟨Nat.ofBits fun i : Fin 13 => q 491 t (x + ofx i - 2) (y + ofy i - 2), ?_, ?_⟩
    · exact Nat.ofBits_lt_two_pow _
    · intro i hi
      rw [Nat.testBit_ofBits_lt _ i hi]
  have hx' := hx
  have hy' := hy
  unfold Sm at hx' hy'
  have v := EE_val hx hy hs ht ht' h1 hI hJ hJ2
  have w := MK_sm hx hy hs ht ht' h1
  unfold chk at c
  simp only [fc_eq] at c
  have z := congrArg (fun n => Nat.testBit n J) (beq_iff_eq.mp c)
  simp only [Nat.testBit_and, Nat.testBit_xor, NT_val _ _ _ _ _ _ J hJ, tb_FF J hJ, Nat.zero_testBit] at z
  have m1 : mr x' + x = mr x + x' := by unfold mr; omega
  have m2 : mr y' + y = mr y + y' := by unfold mr; omega
  have m3 : mr (mr x') + x = mr (mr x) + x' := by unfold mr; omega
  have m4 : mr (mr y') + y = mr (mr y) + y' := by unfold mr; omega
  have m5 : mr (x' + 1) + x = mr (x + 1) + x' := by unfold mr; omega
  have m6 : mr (y' + 1) + y = mr (y + 1) + y' := by unfold mr; omega
  have n1 : x ≤ mr x + 1 ∧ mr x ≤ x + 1 := by unfold mr; omega
  have n2 : y ≤ mr y + 1 ∧ mr y ≤ y + 1 := by unfold mr; omega
  have n3 : x ≤ mr (mr x) + 2 ∧ mr (mr x) ≤ x + 2 := by unfold mr; omega
  have n4 : y ≤ mr (mr y) + 2 ∧ mr (mr y) ≤ y + 2 := by unfold mr; omega
  have n5 : mr (x + 1) = x := by unfold mr; omega
  have n6 : mr (y + 1) = y := by unfold mr; omega
  rw [v x y x' y' (by omega) (by omega) (by omega), v (mr x) y (mr x') y' (by omega) (by omega) (by omega),
    v (x + 1) y (x' + 1) y' (by omega) (by omega) (by omega), v x (mr y) x' (mr y') (by omega) (by omega) (by omega),
    v x (y + 1) x' (y' + 1) (by omega) (by omega) (by omega),
    v (mr (mr x)) y (mr (mr x')) y' (by omega) (by omega) (by omega), v (mr x + 1) y (mr x' + 1) y' (by omega) (by omega) (by omega),
    v (mr x) (mr y) (mr x') (mr y') (by omega) (by omega) (by omega), v (mr x) (y + 1) (mr x') (y' + 1) (by omega) (by omega) (by omega),
    v (mr (x + 1)) y (mr (x' + 1)) y' (by omega) (by omega) (by omega), v (x + 1 + 1) y (x' + 1 + 1) y' (by omega) (by omega) (by omega),
    v (x + 1) (mr y) (x' + 1) (mr y') (by omega) (by omega) (by omega), v (x + 1) (y + 1) (x' + 1) (y' + 1) (by omega) (by omega) (by omega),
    v x (mr (mr y)) x' (mr (mr y')) (by omega) (by omega) (by omega), v x (mr y + 1) x' (mr y' + 1) (by omega) (by omega) (by omega),
    v x (mr (y + 1)) x' (mr (y' + 1)) (by omega) (by omega) (by omega), v x (y + 1 + 1) x' (y' + 1 + 1) (by omega) (by omega) (by omega),
    w x y x' y' (by omega) (by omega) (by omega) (by omega) (by omega),
    w (mr x) y (mr x') y' (by omega) (by omega) (by omega) (by omega) (by omega),
    w (x + 1) y (x' + 1) y' (by omega) (by omega) (by omega) (by omega) (by omega),
    w x (mr y) x' (mr y') (by omega) (by omega) (by omega) (by omega) (by omega),
    w x (y + 1) x' (y' + 1) (by omega) (by omega) (by omega) (by omega) (by omega)] at z
  have i0 := hI x y
  have i1 := hI (mr x) y
  have i2 := hI (x + 1) y
  have i3 := hI x (mr y)
  have i4 := hI x (y + 1)
  unfold code at i0 i1 i2 i3 i4
  rw [i0, i1, i2, i3, i4] at z
  rw [code, q_code, q_code, q_code, q_code, q_code]
  unfold code
  simpa using z

/-- At all times only allowed patterns occur. -/
theorem allowed : ∀ t x y, Nat.testBit (MK t x y) (code 491 t x y) = true := by
  intro t
  induction t with
  | zero =>
    intro x y
    by_cases h : x + y < 2
    · have c : (allB 2 fun x => allB 2 fun y => (2 ≤ x + y : Bool) || Nat.testBit (MK 0 x y) (code 491 0 x y)) = true := by decide +kernel
      have := allB_iff _ _ (allB_iff _ _ c x (by omega)) y (by omega)
      simpa [show ¬ 2 ≤ x + y by omega] using this
    · exact out_code 0 x y (by omega)
  | succ t ih =>
    intro x y
    by_cases h : x + y < t + 3
    · obtain ⟨x', lx, hx⟩ := ex_rep x
      obtain ⟨y', ly, hy⟩ := ex_rep y
      obtain ⟨s', ls, hs⟩ := ex_rep (t + 3 - x - y)
      have h1 : 1 ≤ s' ∧ 3 ≤ x' + y' + s' := by unfold Sm at hx hy hs; omega
      have c := chk_sound (t' := x' + y' + s' - 3) hx hy hs (by omega) (by omega) (by omega) ih (chk_all x' y' s' lx ly ls h1.1 h1.2)
      have e : MK (x' + y' + s' - 3 + 1) x' y' = MK (t + 1) x y := by
        unfold Sm at hx hy hs
        have e1 : rp 8 4 x' = rp 8 4 x := by unfold rp; split_ifs <;> omega
        have e2 : rp 8 4 y' = rp 8 4 y := by unfold rp; split_ifs <;> omega
        have e3 : rp 8 4 s' = rp 8 4 (t + 3 - x - y) := by unfold rp; split_ifs <;> omega
        unfold MK
        rw [if_pos (by omega), if_pos (by omega), e1, e2, show x' + y' + s' - 3 + 1 + 2 - x' - y' = s' by omega, e3,
          show t + 1 + 2 - x - y = t + 3 - x - y by omega]
      rw [e] at c
      exact c
    · exact out_code (t + 1) x y (by omega)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ax_ck : (allB 12 fun a => allB 12 fun c => (a + c < 2 : Bool) ||
    fc ((tbl >>> (10 * pos 8 4 a (rp 8 4 0) c)) % 1024) fun m =>
      if Nat.testBit vl (pos 8 4 a (rp 8 4 0) c) then m &&& 341 == 0 else m &&& 682 == 0) = true := by decide +kernel

lemma ax_val (n u : ℕ) (hu : u ≤ n) : ((q 491 n u 0).toNat : ℤ) = ax 8 4 vl u (n - u + 2) := by
  have h := allowed n u 0
  have g : ¬ rp 8 4 u + rp 8 4 (n - u + 2) < 2 := by unfold rp; split_ifs <;> omega
  have c := allB_iff _ _ (allB_iff _ _ ax_ck (rp 8 4 u) (rp_lt 8 4 _ (by norm_num))) (rp 8 4 (n - u + 2))
    (rp_lt 8 4 _ (by norm_num))
  simp only [g, decide_false, Bool.false_or, fc_eq] at c
  unfold MK at h
  rw [if_pos (by omega), show n + 2 - u - 0 = n - u + 2 by omega] at h
  rw [ax]
  generalize (tbl >>> (10 * pos 8 4 (rp 8 4 u) (rp 8 4 0) (rp 8 4 (n - u + 2)))) % 1024 = m at h c
  unfold code at h
  have hn : (q 491 n (mr u) 0).toNat + (q 491 n (u + 1) 0).toNat + (q 491 n u (mr 0)).toNat + (q 491 n u (0 + 1)).toNat ≤ 4 := by
    have z : ∀ c : Bool, c.toNat ≤ 1 := Bool.toNat_le
    have := z (q 491 n (mr u) 0); have := z (q 491 n (u + 1) 0); have := z (q 491 n u (mr 0)); have := z (q 491 n u (0 + 1))
    omega
  generalize (q 491 n (mr u) 0).toNat + (q 491 n (u + 1) 0).toNat + (q 491 n u (mr 0)).toNat + (q 491 n u (0 + 1)).toNat = k at h hn
  split_ifs at c ⊢ with b
  · cases hq : q 491 n u 0 with
    | true => rfl
    | false =>
      exfalso
      rw [hq] at h
      have e := congrArg (fun z => Nat.testBit z (2 * k)) (beq_iff_eq.mp c)
      simp only [Nat.testBit_and, Nat.zero_testBit] at e
      rw [show (false.toNat + 2 * k) = 2 * k by simp] at h
      rw [h, Bool.true_and] at e
      clear h
      revert e; interval_cases k <;> decide
  · cases hq : q 491 n u 0 with
    | false => rfl
    | true =>
      exfalso
      rw [hq] at h
      have e := congrArg (fun z => Nat.testBit z (1 + 2 * k)) (beq_iff_eq.mp c)
      simp only [Nat.testBit_and, Nat.zero_testBit] at e
      rw [show (true.toNat + 2 * k) = 1 + 2 * k by simp] at h
      rw [h, Bool.true_and] at e
      clear h
      revert e; interval_cases k <;> decide

/-- Reading from the edge to the origin: the origin is the unit digit. -/
lemma leftM (B : ℤ) (n : ℕ) : ∑ i ∈ Finset.range (n + 1), ((q 491 n (n - i) 0).toNat : ℤ) * B ^ (n - i) =
    V (fun a b => ax 8 4 vl a (b + 2)) B n := by
  unfold V
  rw [sm_eq, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [show n - (n + 1 - 1 - i) = i by omega, ax_val n i (by omega)]

/-- Reading from the origin to the edge: the edge is the unit digit. -/
lemma rightM (B : ℤ) (n : ℕ) : ∑ i ∈ Finset.range (n + 1), ((q 491 n i 0).toNat : ℤ) * B ^ (n - i) =
    V (fun a b => ax 8 4 vl b (a + 2)) B n := by
  unfold V
  rw [sm_eq, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [show n + 1 - 1 - i = n - i by omega, ax_val n (n - i) (by omega), show n - (n - i) = i by omega]

lemma st : ∀ t x y, state 491 t x y = q 491 t x.natAbs y.natAbs :=
  unfold_q 491 (state 491) (fun x y => rfl) (fun t x y => by
    first | rfl | (rw [state, ca, Nat.add_comm]) | (simp only [cell]; congr 1; ring))

def aZ (n : ℕ) : ℤ := (a n : ℤ)
def F : ℕ → ℕ → ℤ := fun a b => ax 8 4 vl a (b + 2)

lemma a_V (n : ℕ) : aZ n = V F 10 n := by
  refine Eq.trans ?_ (leftM (10 : ℤ) n)
  unfold aZ a digits
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [st, show (((i : ℕ) : ℤ) - (n : ℤ)).natAbs = n - i by omega] <;> first
  | rfl
  | (simp only [Int.natAbs_zero]; done)
  | (rcases Bool.eq_false_or_eq_true (q 491 n (n - i) (0)) with hz | hz <;> simp [hz])

lemma rl : Rel aZ (10000) 16 4 := by
  rw [show aZ = V F 10 from funext a_V]
  exact Rel.of2 fun n hn => left_shift (K := 8) (p := 4) (vl := vl) (10 : ℤ) n hn

def D : List ℤ := [1, 0, -1, 0, -10000, 0, 10000]
def N : List ℤ := [1, 1, 110, 99, 1000, -100, 0, 100, 0, 0, 0, 10000]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma hc : ∀ n, cv aZ D n = N.getD n 0 :=
  cv_all3 aZ (V F 10) a_V 10000 16 4 (by norm_num) rl D N (by decide) (by decide +kernel)

open PowerSeries in
theorem result :
    (∀ n : ℕ, 11 < n → a n = a (n - 2) + 10000 * a (n - 4) - 10000 * a (n - 6)) ∧
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2)) =
      1 + X + 110 * X ^ 2 + 99 * X ^ 3 + 1000 * X ^ 4 - 100 * X ^ 5 + 100 * X ^ 7 + 10000 * X ^ 11) := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 12 := ⟨n - 12, by omega⟩
    have h := hc (t + 12)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp only [N, List.length_cons, List.length_nil]; omega)] at h
    have h' : (1) * aZ (t + 12) + ((0) * aZ (t + 11) + ((-1) * aZ (t + 10) + ((0) * aZ (t + 9) + ((-10000) * aZ (t + 8) + ((0) * aZ (t + 7) + ((10000) * aZ (t + 6) + (0))))))) = 0 := h
    simp only [aZ] at h'
    simp only [show t + 12 - 2 = t + 10 by omega, show t + 12 - 4 = t + 8 by omega, show t + 12 - 6 = t + 6 by omega]
    linarith
  · have h := gf_of aZ D N hc
    have e1 : pl D = (1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2) := by
      simp only [D, pl, map_neg, map_ofNat, map_one, map_zero]; ring
    have e2 : pl N = 1 + X + 110 * X ^ 2 + 99 * X ^ 3 + 1000 * X ^ 4 - 100 * X ^ 5 + 100 * X ^ 7 + 10000 * X ^ 11 := by
      simp only [N, pl, map_neg, map_ofNat, map_one, map_zero]; ring
    rw [e1, e2] at h
    exact h

end OMA.P_oeis_a282652_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a282652_c2.main :=
  OMA.P_oeis_a282652_c2.result
