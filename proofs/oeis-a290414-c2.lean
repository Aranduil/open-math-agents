import OMAStatements.S_oeis_a290414_c2

/-!
Proof for oeis-a290414-c2 (two-dimensional Rule 785).

Known result: @chalu72 posted an earlier Lean proof of the corrected statement in
https://github.com/lefttosolve2/open-math-agents/issues/171300
(branch a290414-corrected). The proof below was written independently.

Idea: at every odd stage from 5 on, inside the edge, the cells with x + y odd are OFF and the cells with x and y odd are ON (`Inv`);
the cells with x and y even are left open, except on the diagonal. One step later a cell with x + y odd compares its two neighbours
with even coordinates. Around a cell with odd coordinates these comparisons run along the sides of a square, so an even number of
them holds, whatever the open cells are, and the description comes back after two steps. So the diagonal is all ON at odd stages
and is ON exactly beyond the edge at even stages, which gives closed forms and from them the claims.
-/

open OMA.S_oeis_a290414_c2

namespace OMA.P_oeis_a290414_c2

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

/-! ### Reading the pattern as a number -/

/-- A plain recursive sum, convenient for evaluation. -/
def sm : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => sm n f + f n

lemma sm_eq (n : ℕ) (f : ℕ → ℤ) : sm n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sm, ih, Finset.sum_range_succ]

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

/-! ### Rule 785 -/

/-- Beyond the edge every cell is ON after stage 0. -/
lemma out785 : ∀ t x y, t + 1 < x + y → q 785 (t + 1) x y = true := by
  intro t
  induction t with
  | zero =>
    intro x y h
    have z : ∀ a b, 0 < a + b → q 785 0 a b = false := fun a b h => decide_eq_false (by omega)
    rw [q, z _ _ (by omega), z _ _ (by omega), z _ _ (by omega), z _ _ (by omega), z _ _ (by omega)]
    rfl
  | succ t ih =>
    intro x y h
    rw [q, ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega)]
    rfl

/-- The pattern at an odd stage: cells of odd x + y are OFF inside the edge, cells with both coordinates odd are ON, and so is the
diagonal. Nothing is claimed about the other cells with both coordinates even. -/
structure Inv (t : ℕ) : Prop where
  par : t % 2 = 1
  mixed : ∀ x y, (x + y) % 2 = 1 → q 785 t x y = decide (t < x + y)
  odd : ∀ x y, x % 2 = 1 → y % 2 = 1 → q 785 t x y = true
  diag : ∀ x, q 785 t x x = true
  out : ∀ x y, t < x + y → q 785 t x y = true

variable {t : ℕ}

lemma m1 (h : Inv t) (x y : ℕ) (hx : x % 2 = 1) (hy : y % 2 = 0) :
    q 785 (t + 1) x y = (q 785 t (x - 1) y == q 785 t (x + 1) y) := by
  have hp := h.par
  rw [q, show x - 1 + (1 - x) = x - 1 by omega, h.odd x (y - 1 + (1 - y)) hx (by omega), h.odd x (y + 1) hx (by omega), h.mixed x y (by omega)]
  by_cases g : t < x + y
  · rw [h.out (x - 1) y (by omega), h.out (x + 1) y (by omega), decide_eq_true g]; rfl
  · rw [decide_eq_false g]
    generalize q 785 t (x - 1) y = a
    generalize q 785 t (x + 1) y = b
    revert a b; decide

lemma m2 (h : Inv t) (x y : ℕ) (hx : x % 2 = 0) (hy : y % 2 = 1) :
    q 785 (t + 1) x y = (q 785 t x (y - 1) == q 785 t x (y + 1)) := by
  rw [q_symm, m1 h y x hy hx, q_symm 785 t (y - 1), q_symm 785 t (y + 1)]

lemma m3 (h : Inv t) (x y : ℕ) (hx : x % 2 = 1) (hy : y % 2 = 1) :
    q 785 (t + 1) x y = decide (t + 1 < x + y) := by
  have hp := h.par
  rw [q, h.odd x y hx hy, h.mixed (x - 1 + (1 - x)) y (by omega), h.mixed (x + 1) y (by omega), h.mixed x (y - 1 + (1 - y)) (by omega), h.mixed x (y + 1) (by omega)]
  rcases (show x + y + 1 ≤ t ∨ x + y = t + 1 ∨ t + 3 ≤ x + y by omega) with g | g | g
  · rw [decide_eq_false (show ¬ t < x - 1 + (1 - x) + y by omega), decide_eq_false (show ¬ t < x + 1 + y by omega),
      decide_eq_false (show ¬ t < x + (y - 1 + (1 - y)) by omega), decide_eq_false (show ¬ t < x + (y + 1) by omega),
      decide_eq_false (show ¬ t + 1 < x + y by omega)]; rfl
  · rw [decide_eq_false (show ¬ t < x - 1 + (1 - x) + y by omega), decide_eq_true (show t < x + 1 + y by omega),
      decide_eq_false (show ¬ t < x + (y - 1 + (1 - y)) by omega), decide_eq_true (show t < x + (y + 1) by omega),
      decide_eq_false (show ¬ t + 1 < x + y by omega)]; rfl
  · rw [decide_eq_true (show t < x - 1 + (1 - x) + y by omega), decide_eq_true (show t < x + 1 + y by omega),
      decide_eq_true (show t < x + (y - 1 + (1 - y)) by omega), decide_eq_true (show t < x + (y + 1) by omega),
      decide_eq_true (show t + 1 < x + y by omega)]; rfl

lemma m4 (h : Inv t) (x y : ℕ) (hx : x % 2 = 0) (hy : y % 2 = 0) :
    q 785 (t + 1) x y = (!q 785 t x y || decide (t + 1 < x + y)) := by
  have hp := h.par
  rw [q, h.mixed (x - 1 + (1 - x)) y (by omega), h.mixed (x + 1) y (by omega), h.mixed x (y - 1 + (1 - y)) (by omega), h.mixed x (y + 1) (by omega)]
  rcases (show x + y + 1 ≤ t ∨ x + y = t + 1 ∨ t + 3 ≤ x + y by omega) with g | g | g
  · rw [decide_eq_false (show ¬ t < x - 1 + (1 - x) + y by omega), decide_eq_false (show ¬ t < x + 1 + y by omega),
      decide_eq_false (show ¬ t < x + (y - 1 + (1 - y)) by omega), decide_eq_false (show ¬ t < x + (y + 1) by omega),
      decide_eq_false (show ¬ t + 1 < x + y by omega)]
    generalize q 785 t x y = a
    revert a; decide
  · rw [h.out x y (by omega), decide_eq_true (show t < x + 1 + y by omega), decide_eq_true (show t < x + (y + 1) by omega),
      decide_eq_false (show ¬ t + 1 < x + y by omega)]
    rcases Nat.eq_zero_or_pos x with hx0 | hx0
    · rw [decide_eq_false (show ¬ t < x + (y - 1 + (1 - y)) by omega)]
      generalize decide (t < x - 1 + (1 - x) + y) = a
      revert a; decide
    · rw [decide_eq_false (show ¬ t < x - 1 + (1 - x) + y by omega)]
      generalize decide (t < x + (y - 1 + (1 - y))) = a
      revert a; decide
  · rw [h.out x y (by omega), decide_eq_true (show t < x - 1 + (1 - x) + y by omega), decide_eq_true (show t < x + 1 + y by omega),
      decide_eq_true (show t < x + (y - 1 + (1 - y)) by omega), decide_eq_true (show t < x + (y + 1) by omega),
      decide_eq_true (show t + 1 < x + y by omega)]; rfl

lemma mixed2 (h : Inv t) (x y : ℕ) (hx : x % 2 = 1) (hy : y % 2 = 0) :
    q 785 (t + 2) x y = decide (t + 2 < x + y) := by
  have hp := h.par
  rw [q, m1 h x y hx hy, show x - 1 + (1 - x) = x - 1 by omega, m4 h (x - 1) y (by omega) hy, m4 h (x + 1) y (by omega) hy,
    m3 h x (y - 1 + (1 - y)) hx (by omega), m3 h x (y + 1) hx (by omega)]
  rcases (show x + y ≤ t ∨ x + y = t + 2 ∨ t + 4 ≤ x + y by omega) with g | g | g
  · rw [decide_eq_false (show ¬ t + 1 < x - 1 + y by omega), decide_eq_false (show ¬ t + 1 < x + 1 + y by omega),
      decide_eq_false (show ¬ t + 1 < x + (y - 1 + (1 - y)) by omega), decide_eq_false (show ¬ t + 1 < x + (y + 1) by omega),
      decide_eq_false (show ¬ t + 2 < x + y by omega)]
    generalize q 785 t (x - 1) y = a
    generalize q 785 t (x + 1) y = b
    revert a b; decide
  · rw [h.out (x - 1) y (by omega), h.out (x + 1) y (by omega), decide_eq_false (show ¬ t + 1 < x - 1 + y by omega),
      decide_eq_true (show t + 1 < x + 1 + y by omega), decide_eq_true (show t + 1 < x + (y + 1) by omega),
      decide_eq_false (show ¬ t + 2 < x + y by omega)]
    generalize decide (t + 1 < x + (y - 1 + (1 - y))) = a
    revert a; decide
  · rw [h.out (x - 1) y (by omega), h.out (x + 1) y (by omega), decide_eq_true (show t + 1 < x - 1 + y by omega),
      decide_eq_true (show t + 1 < x + 1 + y by omega), decide_eq_true (show t + 1 < x + (y - 1 + (1 - y)) by omega),
      decide_eq_true (show t + 1 < x + (y + 1) by omega), decide_eq_true (show t + 2 < x + y by omega)]; rfl

/-- Around a cell with odd coordinates the four neighbours compare the corners of a square, so an even number of them is ON. -/
lemma odd2 (h : Inv t) (x y : ℕ) (hx : x % 2 = 1) (hy : y % 2 = 1) : q 785 (t + 2) x y = true := by
  have hp := h.par
  rw [q, m3 h x y hx hy, show x - 1 + (1 - x) = x - 1 by omega, show y - 1 + (1 - y) = y - 1 by omega,
    m2 h (x - 1) y (by omega) hy, m2 h (x + 1) y (by omega) hy, m1 h x (y - 1) hx (by omega), m1 h x (y + 1) hx (by omega)]
  by_cases g : t + 1 < x + y
  · rw [h.out (x - 1) (y - 1) (by omega), h.out (x - 1) (y + 1) (by omega), h.out (x + 1) (y - 1) (by omega),
      h.out (x + 1) (y + 1) (by omega), decide_eq_true g]; rfl
  · rw [decide_eq_false g]
    generalize q 785 t (x - 1) (y - 1) = a
    generalize q 785 t (x - 1) (y + 1) = b
    generalize q 785 t (x + 1) (y - 1) = c
    generalize q 785 t (x + 1) (y + 1) = d
    revert a b c d; decide

lemma dg1 (h : Inv t) (x : ℕ) : q 785 (t + 1) x x = decide (t + 1 < x + x) := by
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx
  · rw [m4 h x x hx hx, h.diag]; rfl
  · exact m3 h x x hx hx

lemma dg2 (h : Inv t) (x : ℕ) : q 785 (t + 2) x x = true := by
  by_cases g : t + 1 < x + x
  · have hp := h.par
    exact out785 (t + 1) x x (by omega)
  · rw [q, dg1 h, decide_eq_false g, q_symm 785 (t + 1) x (x - 1 + (1 - x)), q_symm 785 (t + 1) x (x + 1)]
    generalize q 785 (t + 1) (x - 1 + (1 - x)) x = a
    generalize q 785 (t + 1) (x + 1) x = b
    revert a b; decide

lemma Inv.next (h : Inv t) : Inv (t + 2) where
  par := by have := h.par; omega
  mixed x y hxy := by
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · rw [q_symm, mixed2 h y x (by omega) hx, Nat.add_comm y x]
    · exact mixed2 h x y hx (by omega)
  odd := odd2 h
  diag := dg2 h
  out x y hxy := out785 (t + 1) x y hxy

lemma inv5 : Inv 5 where
  par := rfl
  mixed x y hxy := by
    by_cases g : 5 < x + y
    · rw [out785 4 x y g, decide_eq_true g]
    · have c : (allB 6 fun x => allB 6 fun y => (5 < x + y : Bool) || ((x + y) % 2 == 0) || !(q 785 5 x y)) = true := by decide +kernel
      have := allB_iff _ _ (allB_iff _ _ c x (by omega)) y (by omega)
      rw [decide_eq_false g] at this ⊢
      simpa [hxy] using this
  odd x y hx hy := by
    by_cases g : 5 < x + y
    · exact out785 4 x y g
    · have c : (allB 6 fun x => allB 6 fun y => (x % 2 == 0) || (y % 2 == 0) || (5 < x + y : Bool) || q 785 5 x y) = true := by decide +kernel
      have := allB_iff _ _ (allB_iff _ _ c x (by omega)) y (by omega)
      simpa [hx, hy, g] using this
  diag x := by
    by_cases g : 5 < x + x
    · exact out785 4 x x g
    · have c : (allB 3 fun x => q 785 5 x x) = true := by decide +kernel
      exact allB_iff _ _ c x (by omega)
  out x y h := out785 4 x y h

lemma invAll : ∀ k, Inv (2 * k + 5)
  | 0 => inv5
  | k + 1 => (invAll k).next

/-- The digits of the diagonal from stage 5 on. -/
lemma diag785 (n x : ℕ) (hn : 5 ≤ n) : q 785 n x x = (decide (n % 2 = 1) || decide (n < 2 * x)) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 5 + 1 := ⟨(n - 6) / 2, by omega⟩
    rw [dg1 (invAll k), ← two_mul, h]; simp
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 5 := ⟨(n - 5) / 2, by omega⟩
    rw [(invAll k).diag, h]; simp

/-- Digit value `u` of the diagonal read towards the origin, and its reading towards the corner. -/
def wl (B : ℤ) (n : ℕ) : ℤ := sm (n + 1) fun u => ((q 785 n u u).toNat : ℤ) * B ^ u
def wr (B : ℤ) (n : ℕ) : ℤ := sm (n + 1) fun u => ((q 785 n u u).toNat : ℤ) * B ^ (n - u)

lemma wl_odd (B : ℤ) (m : ℕ) (hm : 5 ≤ 2 * m + 1) : (B - 1) * wl B (2 * m + 1) = B ^ (2 * m + 2) - 1 := by
  rw [wl, sm_eq, ← geom_sum_mul B (2 * m + 2), mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [diag785 _ _ hm, show (2 * m + 1) % 2 = 1 by omega]; simp

lemma wr_odd (B : ℤ) (m : ℕ) (hm : 5 ≤ 2 * m + 1) : (B - 1) * wr B (2 * m + 1) = B ^ (2 * m + 2) - 1 := by
  rw [← wl_odd B m hm, wl, wr, sm_eq, sm_eq, ← Finset.sum_range_reflect]
  congr 1
  refine Finset.sum_congr rfl fun u hu => ?_
  have := Finset.mem_range.mp hu
  rw [diag785 _ _ hm, diag785 _ _ hm, show (2 * m + 1) % 2 = 1 by omega, show 2 * m + 1 - (2 * m + 1 + 1 - 1 - u) = u by omega]; simp

lemma wl_even (B : ℤ) (m : ℕ) (hm : 5 ≤ 2 * m) : (B - 1) * wl B (2 * m) = B ^ (m + 1) * (B ^ m - 1) := by
  rw [wl, sm_eq, ← geom_sum_mul B m, show 2 * m + 1 = m + 1 + m by ring, Finset.sum_range_add]
  have a : ∑ u ∈ Finset.range (m + 1), ((q 785 (2 * m) u u).toNat : ℤ) * B ^ u = 0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    have := Finset.mem_range.mp hu
    rw [diag785 _ _ hm, show 2 * m % 2 = 0 by omega, decide_eq_false (show ¬ 2 * m < 2 * u by omega)]; simp
  have b : ∑ u ∈ Finset.range m, ((q 785 (2 * m) (m + 1 + u) (m + 1 + u)).toNat : ℤ) * B ^ (m + 1 + u) =
      B ^ (m + 1) * ∑ u ∈ Finset.range m, B ^ u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [diag785 _ _ hm, decide_eq_true (show 2 * m < 2 * (m + 1 + u) by omega), Bool.or_true, pow_add]; simp
  rw [a, b]; ring

lemma wr_even (B : ℤ) (m : ℕ) (hm : 5 ≤ 2 * m) : (B - 1) * wr B (2 * m) = B ^ m - 1 := by
  rw [wr, sm_eq, ← geom_sum_mul B m, ← Finset.sum_range_reflect, show 2 * m + 1 = m + (m + 1) by ring, Finset.sum_range_add]
  have a : ∑ u ∈ Finset.range (m + 1), ((q 785 (2 * m) (m + (m + 1) - 1 - (m + u)) (m + (m + 1) - 1 - (m + u))).toNat : ℤ) *
      B ^ (2 * m - (m + (m + 1) - 1 - (m + u))) = 0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    have := Finset.mem_range.mp hu
    rw [diag785 _ _ hm, show 2 * m % 2 = 0 by omega,
      decide_eq_false (show ¬ 2 * m < 2 * (m + (m + 1) - 1 - (m + u)) by omega)]; simp
  have b : ∑ u ∈ Finset.range m, ((q 785 (2 * m) (m + (m + 1) - 1 - u) (m + (m + 1) - 1 - u)).toNat : ℤ) *
      B ^ (2 * m - (m + (m + 1) - 1 - u)) = ∑ u ∈ Finset.range m, B ^ u := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have := Finset.mem_range.mp hu
    rw [diag785 _ _ hm, decide_eq_true (show 2 * m < 2 * (m + (m + 1) - 1 - u) by omega), Bool.or_true,
      show 2 * m - (m + (m + 1) - 1 - u) = u by omega]; simp
  rw [a, b]; ring

/-! ### The sequence -/

lemma st : ∀ t x y, state 785 t x y = q 785 t x.natAbs y.natAbs :=
  unfold_q 785 (state 785) (fun x y => rfl) (fun t x y => rfl)

def aZ (n : ℕ) : ℤ := (a n : ℤ)
def D : List ℤ := [1, -2, -3, 6, 2, -4]
def N : List ℤ := [1, 0, -2, 4, -4, 1, -3, 0, 6, -4]
def Ev (m : ℕ) : ℤ := 2 ^ (m + 1) * (2 ^ m - 1)
def Od (m : ℕ) : ℤ := 2 ^ (2 * m + 2) - 1
def Cf (n : ℕ) : ℤ := if n % 2 = 0 then Ev (n / 2) else Od (n / 2)

lemma a_w (n : ℕ) : aZ n = wl 2 n := by
  unfold wl
  rw [sm_eq, ← Finset.sum_range_reflect]
  unfold aZ a digits
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [st, show (((i : ℕ) : ℤ) - (n : ℤ)).natAbs = n - i by omega]

lemma cle (m : ℕ) (hm : 5 ≤ 2 * m) : 1 * aZ (2 * m) = 2 ^ (m + 1) * (2 ^ m - 1) := by
  have h := wl_even 2 m hm
  rw [a_w, ← h]; norm_num

lemma clo (m : ℕ) (hm : 5 ≤ 2 * m + 1) : 1 * aZ (2 * m + 1) = 2 ^ (2 * m + 2) - 1 := by
  have h := wl_odd 2 m hm
  rw [a_w, ← h]; norm_num

lemma cl (n : ℕ) (hn : 5 ≤ n) : 1 * aZ n = Cf n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [cle m hn, Cf, if_pos (by omega), show 2 * m / 2 = m by omega, Ev]
  · rw [clo m hn, Cf, if_neg (by omega), show (2 * m + 1) / 2 = m by omega, Od]

lemma rl : Rel aZ 2 5 2 := by
  have h : Rel Cf 2 5 (2 * 1) := Rel.par Ev Od 2 5 1 (fun m => by unfold Ev; ring) (fun m => by unfold Od; ring)
  intro n hn
  have e := h n hn
  rw [← cl _ (by omega), ← cl _ (by omega), ← cl _ (by omega), ← cl _ hn] at e
  linarith

/-- The same values in a form that is quick to evaluate. -/
def b (n : ℕ) : ℤ := if n < 5 then wl 2 n else Cf n / 1

lemma ab (n : ℕ) : aZ n = b n := by
  unfold b
  split_ifs with h
  · exact a_w n
  · rw [← cl n (by omega)]; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma hc : ∀ n, cv aZ D n = N.getD n 0 :=
  cv_all3 aZ b ab 2 5 2 (by norm_num) rl D N (by decide) (by decide +kernel)

open PowerSeries in
theorem result :
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 - 2 * X ^ 2)) =
      1 - 2 * X ^ 2 + 4 * X ^ 3 - 4 * X ^ 4 + X ^ 5 - 3 * X ^ 6 + 6 * X ^ 8 - 4 * X ^ 9) ∧
    (∀ n : ℕ, 4 < n → n % 2 = 0 → (a n : ℚ) = 2 ^ (n / 2 + 1) * (2 ^ (n / 2) - 1)) ∧
    (∀ n : ℕ, 4 < n → n % 2 = 1 → a n = 2 ^ (n + 1) - 1) ∧
    (∀ n : ℕ, 9 < n → a n = 2 * a (n - 1) + 3 * a (n - 2) - 6 * a (n - 3) - 2 * a (n - 4) + 4 * a (n - 5)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := gf_of aZ D N hc
    have e1 : pl D = (1 - X) * (1 + X) * (1 - 2 * X) * (1 - 2 * X ^ 2) := by
      simp only [D, pl, map_neg, map_ofNat, map_one, map_zero]; ring
    have e2 : pl N = 1 - 2 * X ^ 2 + 4 * X ^ 3 - 4 * X ^ 4 + X ^ 5 - 3 * X ^ 6 + 6 * X ^ 8 - 4 * X ^ 9 := by
      simp only [N, pl, map_neg, map_ofNat, map_one, map_zero]; ring
    rw [e1, e2] at h
    exact h
  · intro n hn h2
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    have h := cle m (by omega)
    rw [show 2 * m / 2 = m by omega]
    have h' : (a (2 * m) : ℤ) = 2 ^ (m + 1) * (2 ^ m - 1) := by
      unfold aZ at h; push_cast at h ⊢; linarith
    exact_mod_cast h'
  · intro n hn h2
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    have h := clo m (by omega)
    unfold aZ at h
    push_cast at h
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring]
    linarith
  · intro n hn
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 10 := ⟨n - 10, by omega⟩
    have h := hc (t + 10)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp only [N, List.length_cons, List.length_nil]; omega)] at h
    have h' : (1) * aZ (t + 10) + ((-2) * aZ (t + 9) + ((-3) * aZ (t + 8) + ((6) * aZ (t + 7) + ((2) * aZ (t + 6) + ((-4) * aZ (t + 5) + (0)))))) = 0 := h
    simp only [aZ] at h'
    simp only [show t + 10 - 1 = t + 9 by omega, show t + 10 - 2 = t + 8 by omega, show t + 10 - 3 = t + 7 by omega, show t + 10 - 4 = t + 6 by omega, show t + 10 - 5 = t + 5 by omega]
    linarith

end OMA.P_oeis_a290414_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a290414_c2.main :=
  OMA.P_oeis_a290414_c2.result
