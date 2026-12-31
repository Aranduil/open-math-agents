import OMAStatements.S_oeis_a288763_c2

/-!
Proof for oeis-a288763-c2 (two-dimensional Rule 501).

Known result: @chalu72 posted an earlier Lean proof of the corrected statement in
https://github.com/lefttosolve2/open-math-agents/issues/172818
(branch a288763-corrected). The proof below was written independently.

Idea: from stage 12 on, the state of (x, y) depends only on the stage modulo 2 and on the classes of x and y, where a class says
whether a coordinate is near 0, near half the stage number, between, or beyond (`ix`). The early stages are checked one by one, and one
step of the rule is checked on representatives of all classes (`rx`, `late_step`). So the digits of the diagonal are explicit, the
number read there satisfies a shift relation with factors 1, q and q^2, and all claims follow from it and a finite evaluation.
-/

open OMA.S_oeis_a288763_c2

namespace OMA.P_oeis_a288763_c2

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

end Diag

/-! ### Reading a diagonal that is known explicitly -/

lemma sumL (R : ℕ) (G : ℕ → ℕ → ℤ) (hG : ∀ n u, ((q R n u u).toNat : ℤ) = G u n) (B : ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), ((q R n (n - i) (n - i)).toNat : ℤ) * B ^ (n - i) = WL G B n := by
  unfold WL
  rw [sm_eq, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [show n - (n + 1 - 1 - i) = i by omega, hG n i]

lemma sumR (R : ℕ) (G : ℕ → ℕ → ℤ) (hG : ∀ n u, ((q R n u u).toNat : ℤ) = G u n) (B : ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), ((q R n i i).toNat : ℤ) * B ^ (n - i) = WR G B n := by
  unfold WR
  rw [sm_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [hG n i]

/-! ### The explicit description for Rule 501 -/

/-- The first stages, as a bit table. -/
def bmap : ℕ := 747700485678250059137311491811102641266124971818214414470948243948021667425784470647827497577162586456792175021078772834026070024038333513843739443330235592307884985066480705774977717621956129767730410618108142514537189111030263272443522521455901633809664432748168296778865030006690597556003735609389573024620609124325156827129512299012843731853054608244522320965491047255614991532113680148997855391353259274870202722136695002337942473363182633758859132626551892064145911218533269713359083200768755398295033524283962332024983900723396428009965013269397897626702095549510414823155037363106722256831886622402246065823381750081517203633883324333168517772947168860497811783744411542988825674869134091616745922435629868130349673608180663068354830807846471892717066987463693562693309477620615079242733107684041315472169661048589805463753921134593

/-- The pattern for t ≤ 12; beyond the edge the background. -/
def early (t x y : ℕ) : Bool := if x + y ≤ t then Nat.testBit bmap ((t * 15 + x) * 15 + y) else Nat.testBit 2730 t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma early_ck : (allB 12 fun t => (allB 15 fun x => allB 15 fun y => (t + 1 < x + y : Bool) ||
    (nx 501 (early t x y) (early t (x - 1 + (1 - x)) y) (early t (x + 1) y) (early t x (y - 1 + (1 - y))) (early t x (y + 1)) ==
      early (t + 1) x y)) && (nx 501 (Nat.testBit 2730 t) (Nat.testBit 2730 t) (Nat.testBit 2730 t) (Nat.testBit 2730 t)
        (Nat.testBit 2730 t) == Nat.testBit 2730 (t + 1))) = true := by decide +kernel

lemma early_eq : ∀ t, t ≤ 12 → ∀ x y, q 501 t x y = early t x y := by
  intro t
  induction t with
  | zero =>
    intro _ x y
    by_cases h : x + y ≤ 0
    · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := by omega
      decide +kernel
    · rw [early, if_neg h, q, decide_eq_false (by omega)]
      decide +kernel
  | succ t ih =>
    intro ht x y
    have c := allB_iff _ _ early_ck t (by omega)
    rw [Bool.and_eq_true] at c
    rw [q, ih (by omega), ih (by omega), ih (by omega), ih (by omega), ih (by omega)]
    by_cases h : x + y ≤ t + 1
    · have d := allB_iff _ _ (allB_iff _ _ c.1 x (by omega)) y (by omega)
      rw [decide_eq_false (by omega), Bool.false_or, beq_iff_eq] at d
      exact d
    · unfold early
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact beq_iff_eq.mp c.2

/-- The class of a coordinate `x` when the half-speed front is at `k`: exact near 0 and near `k`, otherwise only between or beyond. -/
def ix (x k : ℕ) : ℕ := if x < 2 then x else if x + 0 < k then 2 else if x ≤ k + 0 then 3 + (x + 0 - k) else 4

def late (t x y : ℕ) : Bool := Nat.testBit 1124762277416175 ((t % 2 * 5 + ix x (t / 2)) * 5 + ix y (t / 2))

/-- Every position at a late time looks like one at a fixed time. -/
lemma rx (t : ℕ) (ht : 12 ≤ t) (x : ℕ) : ∃ x' < 11, ix x' ((12 + (t - 12) % 2) / 2) = ix x (t / 2) ∧
    ix (x' - 1 + (1 - x')) ((12 + (t - 12) % 2) / 2) = ix (x - 1 + (1 - x)) (t / 2) ∧
    ix (x' + 1) ((12 + (t - 12) % 2) / 2) = ix (x + 1) (t / 2) ∧
    ix x' ((12 + (t - 12) % 2 + 1) / 2) = ix x ((t + 1) / 2) := by
  generalize hs : 12 + (t - 12) % 2 = s
  have h1 : 12 ≤ s ∧ s < 12 + 2 ∧ s % 2 = t % 2 := by omega
  by_cases c1 : x ≤ 2
  · refine ⟨x, by omega, ?_, ?_, ?_, ?_⟩ <;> unfold ix <;> split_ifs <;> omega
  · by_cases c2 : x + 1 < t / 2
    · refine ⟨3 + (x - 3) % 1, by omega, ?_, ?_, ?_, ?_⟩ <;> unfold ix <;> split_ifs <;> omega
    · by_cases c3 : x ≤ t / 2 + 2
      · refine ⟨x + s / 2 - t / 2, by omega, ?_, ?_, ?_, ?_⟩ <;> unfold ix <;> split_ifs <;> omega
      · refine ⟨s / 2 + 3, by omega, ?_, ?_, ?_, ?_⟩ <;> unfold ix <;> split_ifs <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma late_ck : (allB 2 fun e => allB 11 fun x => allB 11 fun y => nx 501 (late (12 + e) x y)
    (late (12 + e) (x - 1 + (1 - x)) y) (late (12 + e) (x + 1) y) (late (12 + e) x (y - 1 + (1 - y)))
    (late (12 + e) x (y + 1)) == late (12 + e + 1) x y) = true := by decide +kernel

lemma late_step (t : ℕ) (ht : 12 ≤ t) (x y : ℕ) : nx 501 (late t x y) (late t (x - 1 + (1 - x)) y) (late t (x + 1) y)
    (late t x (y - 1 + (1 - y))) (late t x (y + 1)) = late (t + 1) x y := by
  obtain ⟨x', hx, a0, a1, a2, a3⟩ := rx t ht x
  obtain ⟨y', hy, b0, b1, b2, b3⟩ := rx t ht y
  have c := beq_iff_eq.mp (allB_iff _ _ (allB_iff _ _ (allB_iff _ _ late_ck ((t - 12) % 2) (by omega)) x' hx) y' hy)
  unfold late at c ⊢
  rw [a0, a1, a2, a3, b0, b1, b2, b3, show (12 + (t - 12) % 2) % 2 = t % 2 by omega,
    show (12 + (t - 12) % 2 + 1) % 2 = (t + 1) % 2 by omega] at c
  exact c

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma join_ck : (allB 15 fun x => allB 15 fun y => early 12 x y == late 12 x y) = true := by decide +kernel

lemma late_eq : ∀ m x y, q 501 (12 + m) x y = late (12 + m) x y := by
  intro m
  induction m with
  | zero =>
    intro x y
    have c := beq_iff_eq.mp (allB_iff _ _ (allB_iff _ _ join_ck (min x (12 + 1)) (by omega)) (min y (12 + 1)) (by omega))
    have e : early 12 x y = early 12 (min x (12 + 1)) (min y (12 + 1)) := by
      by_cases h : x ≤ 12 ∧ y ≤ 12
      · rw [show min x (12 + 1) = x by omega, show min y (12 + 1) = y by omega]
      · unfold early; rw [if_neg (by omega), if_neg (by omega)]
    have f : ∀ z, ix (min z (12 + 1)) (12 / 2) = ix z (12 / 2) := fun z => by
      by_cases h : z ≤ 12
      · rw [show min z (12 + 1) = z by omega]
      · rw [show min z (12 + 1) = 12 + 1 by omega]; unfold ix; split_ifs <;> omega
    rw [Nat.add_zero, early_eq _ le_rfl, e, c, late, late, f, f]
  | succ m ih =>
    intro x y
    rw [← Nat.add_assoc, q, ih, ih, ih, ih, ih]
    exact late_step _ (by omega) x y

/-- The digits of the diagonal. -/
def G (u n : ℕ) : ℤ := if (if n < 12 then early n u u else late n u u) then 1 else 0

lemma hG (n u : ℕ) : ((q 501 n u u).toNat : ℤ) = G u n := by
  have e : q 501 n u u = (if n < 12 then early n u u else late n u u) := by
    split_ifs with h
    · exact early_eq n (by omega) u u
    · obtain ⟨m, rfl⟩ : ∃ m, n = 12 + m := ⟨n - 12, by omega⟩
      exact late_eq m u u
  rw [e, G]
  generalize (if n < 12 then early n u u else late n u u) = z
  cases z <;> rfl

lemma G1 (u n : ℕ) (hu : 12 ≤ u) (hn : 12 ≤ n) : G (u + 1) (n + 2 * 1) = G u n := by
  have e : ix (u + 1) ((n + 2 * 1) / 2) = ix u (n / 2) := by unfold ix; split_ifs <;> omega
  unfold G late
  rw [if_neg (show ¬ n + 2 * 1 < 12 by omega), if_neg (show ¬ n < 12 by omega), e, show (n + 2 * 1) % 2 = n % 2 by omega]

lemma G2 (u n : ℕ) (h : 2 * u + 12 ≤ n + 2) : G u (n + 2 * 1) = G u n := by
  by_cases h' : n < 12
  · obtain ⟨rfl, hn⟩ : u = 0 ∧ (n = 10 ∨ n = 11) := by omega
    rcases hn with rfl | rfl <;> decide +kernel
  · have e : ix u ((n + 2 * 1) / 2) = ix u (n / 2) := by unfold ix; split_ifs <;> omega
    unfold G late
    rw [if_neg (show ¬ n + 2 * 1 < 12 by omega), if_neg h', e, show (n + 2 * 1) % 2 = n % 2 by omega]

lemma G4 (u n : ℕ) (hn : 12 ≤ n) (h : n < u) : G (u + 2 * 1) (n + 2 * 1) = G u n := by
  have e : ix (u + 2 * 1) ((n + 2 * 1) / 2) = ix u (n / 2) := by unfold ix; split_ifs <;> omega
  unfold G late
  rw [if_neg (show ¬ n + 2 * 1 < 12 by omega), if_neg (show ¬ n < 12 by omega), e, show (n + 2 * 1) % 2 = n % 2 by omega]

lemma st : ∀ t x y, state t x y = q 501 t x.natAbs y.natAbs :=
  unfold_q 501 state (fun x y => rfl) (fun t x y => by
    first | rfl | (rw [state, ca, Nat.add_comm]) | (simp only [cell]; congr 1; ring))

def aZ (n : ℕ) : ℤ := (a n : ℤ)


lemma a_W (n : ℕ) : aZ n = WR G 2 n := by
  refine Eq.trans ?_ (sumR 501 G hG (2 : ℤ) n)
  unfold aZ a
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [st, show (((i : ℕ) : ℤ)).natAbs = i by omega] <;> first
  | rfl
  | (simp only [Int.natAbs_zero]; done)
  | (rcases Bool.eq_false_or_eq_true (q 501 n (i) (i)) with hz | hz <;> simp [hz])

lemma rl : Rel aZ (2) 36 2 := by
  rw [show aZ = WR G 2 from funext a_W]
  exact WR_rel G (2 : ℤ) 12 1 G1 G2 G4

def D : List ℤ := [1, 0, -5, 0, 4]
def N : List ℤ := [1, 1, -1, 2, 8, 0, -8, -64, 0, 64]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma hc : ∀ n, cv aZ D n = N.getD n 0 :=
  cv_all3 aZ (WR G 2) a_W 2 36 2 (by norm_num) rl D N (by decide) (by decide +kernel)

def Ev (m : ℕ) : ℤ := 3 * 4 ^ m + 0
def Od (m : ℕ) : ℤ := 2 * 4 ^ m - 2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma cl : ∀ n, 6 ≤ n → 2 * aZ n = (fun n => if n % 2 = 0 then Ev (n / 2) else Od (n / 2)) n :=
  closed3 aZ (WR G 2) _ a_W 2 2 36 2 6 (by norm_num) (by norm_num) rl
    (Rel.par Ev Od 2 36 1 (fun m => by unfold Ev; ring) (fun m => by unfold Od; ring)) (by decide +kernel)

lemma cle (m : ℕ) (hm : 6 ≤ 2 * m) : 2 * aZ (2 * m) = 3 * 4 ^ m + 0 := by
  have h := cl (2 * m) hm
  beta_reduce at h
  rw [if_pos (by omega), show 2 * m / 2 = m by omega] at h
  exact h

lemma clo (m : ℕ) (hm : 6 ≤ 2 * m + 1) : 2 * aZ (2 * m + 1) = 2 * 4 ^ m - 2 := by
  have h := cl (2 * m + 1) hm
  beta_reduce at h
  rw [if_neg (by omega), show (2 * m + 1) / 2 = m by omega] at h
  exact h

open PowerSeries in
theorem result :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X)) =
      1 + X - X ^ 2 + 2 * X ^ 3 + 8 * X ^ 4 - 8 * X ^ 6 - 64 * X ^ 7 + 64 * X ^ 9 ∧
    (∀ n : ℕ, 5 < n → n % 2 = 0 → a n = 3 * 2 ^ (n - 1)) ∧
    (∀ n : ℕ, 5 < n → n % 2 = 1 → a n = 2 ^ (n - 1) - 1) ∧
    (∀ n : ℕ, 9 < n → (a n : ℤ) = 5 * a (n - 2) - 4 * a (n - 4)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := gf_of aZ D N hc
    have e1 : pl D = (1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) := by
      simp only [D, pl, map_neg, map_ofNat, map_one, map_zero]; ring
    have e2 : pl N = 1 + X - X ^ 2 + 2 * X ^ 3 + 8 * X ^ 4 - 8 * X ^ 6 - 64 * X ^ 7 + 64 * X ^ 9 := by
      simp only [N, pl, map_neg, map_ofNat, map_one, map_zero]; ring
    rw [e1, e2] at h
    exact h
  · intro n hn h2
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    have h := cle m (by omega)
    unfold aZ at h
    have e0 : (2 : ℕ) * (2 : ℕ) ^ (2 * m - 1) = 4 ^ m := by rw [← pow_succ', show 2 * m - 1 + 1 = 2 * m by omega, pow_mul]; norm_num
    have h' : 2 * a (2 * m) + 0 = 3 * 4 ^ m := by zify; linarith
    omega
  · intro n hn h2
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    have h := clo m (by omega)
    unfold aZ at h
    have e0 : (2 : ℕ) ^ (2 * m + 1 - 1) = 4 ^ m := by rw [show 2 * m + 1 - 1 = 2 * m by omega, pow_mul]; norm_num
    have h' : 2 * a (2 * m + 1) + 2 = 2 * 4 ^ m := by zify; linarith
    omega
  · intro n hn
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 10 := ⟨n - 10, by omega⟩
    have h := hc (t + 10)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp only [N, List.length_cons, List.length_nil]; omega)] at h
    have h' : (1) * aZ (t + 10) + ((0) * aZ (t + 9) + ((-5) * aZ (t + 8) + ((0) * aZ (t + 7) + ((4) * aZ (t + 6) + (0))))) = 0 := h
    simp only [aZ] at h'
    simp only [show t + 10 - 2 = t + 8 by omega, show t + 10 - 4 = t + 6 by omega]
    linarith

end OMA.P_oeis_a288763_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a288763_c2.main :=
  OMA.P_oeis_a288763_c2.result
