import OMAReductions.R_oeis_a177356_R8

/-!
# Two finite binary windows for the irrational shift problem

Source: https://oeis.org/A177356 and the R7 and R8 reductions in open-math-agents.
The two-boundary strategy is related to Henry He, Boundary returns and dyadic
expansions for the binary rumor sequence, aiXiv:2612.11438.

M denotes the coefficient of the fractional part, two more than the offset.
The window has length floor(log₂ M) + 3. Its test uses only the digits after
the shift (for an irrational, the complementary digits are flipped).
Integrality is imposed once, at the start of each subproblem.

For M ≥ 12 the lower window detects X ≤ 2. The reflected window
detects M+1-X ≤ 2. A survivor therefore cannot hit the upper window.
At a lower hit after at least two steps, X = 1 has even M, while X = 2
has odd M and can be pulled back to a unit seed at M-1 by prepending 0.
The lemmas converse and main prove equivalence with the pair of tests.
Neither universal window-hitting assertion is claimed here.
-/

namespace OMA.R_oeis_a177356_R8_H1_R1

/-- At a dyadic checkpoint plus one, an even initial value must eventually
pass the window test at one of the two endpoints. -/
def H1 : Prop :=
  ∀ k : ℕ, 16 ≤ 2 ^ k → ∀ A : ℝ, 0 < A → A < 1 → Irrational A →
    (∃ r : ℕ, ((2 ^ k + 1 : ℕ) : ℝ) * A +
      (∑' j : ℕ, Int.fract (2 ^ (j + 1) * A) / 2 ^ (j + 1)) = 2 * r) →
    ∃ t : ℕ,
      let M := 2 ^ k + 1 + t
      let D := (2 : ℝ) ^ (Nat.log 2 M + 3)
      let u := Int.fract (2 ^ t * A)
      (⌊D * u⌋ : ℝ) * M < 2 * D ∨ (⌊D * (1 - u)⌋ : ℝ) * M < 2 * D

/-- From a unit initial value at an even coefficient only the upper
endpoint is needed. -/
def H2 : Prop :=
  ∀ m : ℕ, 12 ≤ m → Even m → ∀ A : ℝ, 0 < A → A < 1 → Irrational A →
    (m : ℝ) * A + (∑' j : ℕ, Int.fract (2 ^ (j + 1) * A) / 2 ^ (j + 1)) = 1 →
    ∃ t : ℕ,
      let M := m + t
      let D := (2 : ℝ) ^ (Nat.log 2 M + 3)
      (⌊D * (1 - Int.fract (2 ^ t * A))⌋ : ℝ) * M < 2 * D

lemma shift_add (a : ℝ) (t j : ℕ) :
    Int.fract (2 ^ j * Int.fract (2 ^ t * a)) = Int.fract (2 ^ (t+j) * a) := by
  have e : (2 : ℝ) ^ j * Int.fract (2 ^ t * a) =
      2 ^ (t+j) * a - (((2 : ℤ) ^ j * ⌊2 ^ t * a⌋ : ℤ) : ℝ) := by
    rw [Int.fract, pow_add]
    push_cast
    ring
  rw [e, Int.fract_sub_intCast]

lemma shift_irr {a : ℝ} (ha : Irrational a) (t : ℕ) :
    Irrational (Int.fract (2 ^ t * a)) := by
  have h : Irrational (2 ^ t * a) := by
    simpa using ha.natCast_mul (show (2 : ℕ) ^ t ≠ 0 by positivity)
  exact h.sub_intCast _

-- The geometric tail is strictly inside the unit interval.
lemma tail_step (u : ℕ → ℝ) (hu : ∀ i, 0 < u i ∧ u i < 1) (t : ℕ) :
    let v := fun s : ℕ => ∑' j : ℕ, u (s + j + 1) / 2 ^ (j+1)
    0 < v t ∧ v t < 1 ∧ 2 * v t = u (t+1) + v (t+1) := by
  let g := fun j : ℕ => (1 : ℝ) / 2 ^ (j+1)
  have hg : HasSum g 1 := by
    have h := (hasSum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left
      ((2 : ℝ)⁻¹)
    norm_num at h
    have e : g = fun i : ℕ => (1 / 2 : ℝ) * (1 / 2) ^ i := by
      funext j
      dsimp [g]
      rw [pow_succ', one_div, one_div, mul_inv, inv_pow]
    rw [e]
    exact h
  let f := fun s j : ℕ => u (s+j+1) / 2 ^ (j+1)
  have lt (j : ℕ) : f t j < g j := div_lt_div_of_pos_right (hu _).2 (by positivity)
  have pos (j : ℕ) : 0 < f t j := div_pos (hu _).1 (by positivity)
  have hs : Summable (f t) :=
    Summable.of_nonneg_of_le (fun j => (pos j).le) (fun j => (lt j).le) hg.summable
  refine ⟨(pos 0).trans_le (hs.le_tsum 0 fun j _ => (pos j).le),
    (hs.tsum_lt_tsum (i := 0) (fun j => (lt j).le) (lt 0) hg.summable).trans_eq hg.tsum_eq, ?_⟩
  change 2 * (∑' j, f t j) = _ + ∑' j, f (t+1) j
  rw [hs.tsum_eq_zero_add, mul_add, ← tsum_mul_left]
  congr 1
  · simp [f]; ring
  · apply tsum_congr
    intro j
    dsimp [f]
    rw [show t + (j+1) + 1 = t + 1 + j + 1 by omega, pow_succ' _ (j+1)]
    ring

/-- For an integer X = M u + v with v ≤ u + 1/2, a short prefix
already distinguishes the two smallest positive values from the rest. -/
lemma prefix_iff {M : ℕ} (hm : 12 ≤ M) (u v : ℝ) (x : ℕ)
    (hv : 0 < v) (hb : v ≤ u + 1/2) (hx : (x : ℝ) = M * u + v) :
    let D := (2 : ℝ) ^ (Nat.log 2 M + 3)
    (⌊D * u⌋ : ℝ) * M < 2 * D ↔ x ≤ 2 := by
  let D := (2 : ℝ) ^ (Nat.log 2 M + 3)
  have d : 4 * (M : ℝ) < D := by
    have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) M
    have he : (M : ℝ) < 2 ^ (Nat.log 2 M + 1) := by exact_mod_cast h
    unfold D
    rw [show Nat.log 2 M + 3 = Nat.log 2 M + 1 + 2 by omega, pow_add _ _ 2]
    linarith
  have hd : 0 < D := by positivity
  have hm' : (12 : ℝ) ≤ M := by exact_mod_cast hm
  constructor
  · intro h
    have bound : (M : ℝ) * u < 9/4 := by
      apply lt_of_mul_lt_mul_left _ hd.le
      have hh := mul_le_mul_of_nonneg_right (Int.lt_floor_add_one (D*u)).le
        (Nat.cast_nonneg (α := ℝ) M)
      change (⌊D*u⌋ : ℝ) * M < 2 * D at h
      linarith
    have hu : u < 1/4 := by nlinarith
    have : (x : ℝ) < 3 := by linarith
    have : x < 3 := by exact_mod_cast this
    omega
  · intro h
    have hh := mul_le_mul_of_nonneg_right (Int.floor_le (D*u)) (Nat.cast_nonneg (α := ℝ) M)
    have hx' : (x : ℝ) ≤ 2 := by exact_mod_cast h
    have hmu : (M : ℝ) * u < 2 := by linarith
    change (⌊D*u⌋ : ℝ) * M < 2 * D
    linarith [mul_lt_mul_of_pos_left hmu hd]

lemma digit_step (a : ℝ) (t : ℕ) :
    let u := fun i : ℕ => Int.fract (2 ^ i * a)
    ∃ d : ℕ, d ≤ 1 ∧ u (t+1) = 2 * u t - d := by
  let u := fun i : ℕ => Int.fract (2 ^ i * a)
  have hu : 0 ≤ u t := Int.fract_nonneg _
  have hv : u t < 1 := Int.fract_lt_one _
  have hs : u (t+1) = Int.fract (2 * u t) := by
    simpa [u] using (shift_add a t 1).symm
  let d := ⌊2 * u t⌋
  have h0 : 0 ≤ d := Int.floor_nonneg.mpr (by linarith)
  have h2 : d < 2 := Int.floor_lt.mpr (by push_cast; linarith)
  refine ⟨d.toNat, by omega, ?_⟩
  change u (t+1) = 2 * u t - d.toNat
  rw [hs, Int.fract, ← Int.cast_natCast, Int.toNat_of_nonneg h0]

/-- A single integral starting value propagates, even without any
hypothesis about avoiding the endpoint windows. -/
lemma integral_propagation (m : ℕ) (a : ℝ) (ha : Irrational a) :
    let u := fun i : ℕ => Int.fract (2 ^ i * a)
    let v := fun s : ℕ => ∑' j : ℕ, u (s+j+1) / 2 ^ (j+1)
    let X := fun t : ℕ => ((m+t : ℕ) : ℝ) * u t + v t
    (∃ z : ℤ, X 0 = z) → ∀ t, ∃ z : ℤ, X t = z := by
  intro u v X hz t
  have hu (i : ℕ) : 0 < u i ∧ u i < 1 :=
    ⟨lt_of_le_of_ne (Int.fract_nonneg _) (shift_irr ha i).ne_zero.symm, Int.fract_lt_one _⟩
  induction t with
  | zero => exact hz
  | succ t ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨d, _, hd⟩ := digit_step a t
    have hv : 2 * v t = u (t+1) + v (t+1) := (tail_step u hu t).2.2
    change u (t+1) = 2 * u t - d at hd
    refine ⟨2 * z - (m + (t : ℤ)) * d, ?_⟩
    push_cast
    rw [← hz]
    unfold X
    push_cast
    rw [show v (t+1) = 2 * v t - u (t+1) by linarith, hd]
    ring

lemma prefix_miss {M : ℕ} (hm : 12 ≤ M) (u v : ℝ) (x : ℕ)
    (hv : v < 1) (hb : u - 1/2 ≤ v) (hx : (x : ℝ) = M * u + v) (hl : x + 2 ≤ M) :
    let D := (2 : ℝ) ^ (Nat.log 2 M + 3)
    ¬ (⌊D * (1-u)⌋ : ℝ) * M < 2 * D := by
  have he : ((M+1-x : ℕ) : ℝ) = M * (1-u) + (1-v) := by
    rw [Nat.cast_sub (by omega : x ≤ M + 1)]
    push_cast
    rw [hx]
    ring
  rw [show (let D := (2 : ℝ) ^ (Nat.log 2 M + 3)
            ¬ (⌊D * (1-u)⌋ : ℝ) * M < 2 * D) ↔ ¬ (M+1-x ≤ 2) from
    not_congr (prefix_iff hm (1-u) (1-v) _ (by linarith) (by linarith) he)]
  omega

-- An upper hit from the unit seed. For x = 2 prepend a zero bit.
lemma unit_window (h : H2) (M : ℕ) (hm : 13 ≤ M) (a : ℝ)
    (ha : 0 < a) (ha' : a < 1) (hi : Irrational a)
    (hx : let X := (M : ℝ) * a + ∑' j : ℕ, Int.fract (2 ^ (j+1) * a) / 2 ^ (j+1)
          (X = 1 ∧ Even M) ∨ (X = 2 ∧ Even (M-1))) :
    ∃ t : ℕ,
      let D := (2 : ℝ) ^ (Nat.log 2 (M+t) + 3)
      (⌊D * (1 - Int.fract (2 ^ t * a))⌋ : ℝ) * (M+t : ℕ) < 2 * D := by
  rcases hx with ⟨hx, he⟩ | ⟨hx, he⟩
  · exact h M (by omega) he a ha ha' hi hx
  let u := fun i : ℕ => Int.fract (2 ^ i * (a/2))
  have hi' : Irrational (a/2) := by
    simpa using hi.div_natCast (show (2 : ℕ) ≠ 0 by decide)
  have hu (i : ℕ) : 0 < u i ∧ u i < 1 :=
    ⟨lt_of_le_of_ne (Int.fract_nonneg _) (shift_irr hi' i).ne_zero.symm, Int.fract_lt_one _⟩
  have hs (i : ℕ) : u (i+1) = Int.fract (2 ^ i * a) := by
    unfold u
    rw [pow_succ, show (2 : ℝ) ^ i * 2 * (a/2) = 2 ^ i * a by ring]
  have hx' : ((M-1 : ℕ) : ℝ) * (a/2) +
      (∑' j : ℕ, u (j+1) / 2 ^ (j+1)) = 1 := by
    have hv := (tail_step u hu 0).2.2
    simp only [zero_add, show u 1 = a by
      simpa [Int.fract_eq_self.mpr ⟨ha.le,ha'⟩] using hs 0] at hv
    have ht : (∑' j : ℕ, u (1+j+1) / 2 ^ (j+1)) =
        ∑' j : ℕ, Int.fract (2 ^ (j+1) * a) / 2 ^ (j+1) := by
      apply tsum_congr
      intro j
      rw [hs, Nat.add_comm 1 j]
    rw [ht] at hv
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    linarith
  obtain ⟨t, ht⟩ := h (M-1) (by omega) he (a/2) (by linarith) (by linarith) hi' hx'
  cases t with
  | zero =>
    dsimp only at ht
    rw [pow_zero, one_mul, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩] at ht
    let D := (2 : ℝ) ^ (Nat.log 2 (M-1+0) + 3)
    have hd : 1 ≤ D := one_le_pow₀ (by norm_num)
    have hf := Int.lt_floor_add_one (D * (1-a/2))
    have hD : 8 ≤ D := by
      unfold D
      rw [pow_add]
      have := one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := Nat.log 2 (M-1+0))
      linarith
    have hL : D/4 ≤ (⌊D * (1-a/2)⌋ : ℝ) := by nlinarith
    have hM : (12 : ℝ) ≤ ((M-1+0 : ℕ) : ℝ) := by exact_mod_cast (show 12 ≤ M-1+0 by omega)
    change (⌊D * (1-a/2)⌋ : ℝ) * ((M-1+0 : ℕ) : ℝ) < 2 * D at ht
    nlinarith
  | succ t =>
    refine ⟨t, ?_⟩
    dsimp only at ht ⊢
    rw [show M-1+t.succ = M+t by omega, show Int.fract (2 ^ t.succ * (a/2)) =
      Int.fract (2 ^ t * a) from hs t] at ht
    exact ht

-- Two successive steps suffice to determine the parity needed for
-- the unit reduction. The value 2 at an even M would have come from 1
-- at an odd coefficient, impossible one step earlier.
lemma boundary_parity (m x y z d e : ℕ) (he : e ≤ 1)
    (hy : y + m*d = 2*x) (hz : z + (m+1)*e = 2*y)
    (hl : 0 < z) (hu : z ≤ 2) :
    (z = 1 ∧ Even (m+2)) ∨ (z = 2 ∧ Even (m+1)) := by
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · rw [mul_zero] at hz
    have ho : ¬ Even m := by
      rintro ⟨r, hr⟩
      have hmd : m * d = 2 * (r * d) := by rw [hr]; ring
      rw [hmd] at hy
      omega
    exact Or.inr ⟨by omega, Nat.even_add_one.mpr ho⟩
  · rw [mul_one] at hz
    simp only [Nat.even_iff]
    omega

/-- The reverse implication works for every integral value, not only the
two starting families. Missing each finite upper window recovers the
full strict inequality and the entire range condition of R8. -/
lemma upper_window_of_exclusion (h : OMA.R_oeis_a177356_R8.H1)
    (m : ℕ) (hm : 4 ≤ m) (a : ℝ) (ha : 0 < a) (ha' : a < 1) (hi : Irrational a)
    (hz : ∃ z : ℤ, (m : ℝ) * a +
      (∑' j : ℕ, Int.fract (2 ^ (j+1) * a) / 2 ^ (j+1)) = z) :
    ∃ t : ℕ,
      let D := (2 : ℝ) ^ (Nat.log 2 (m+t) + 3)
      (⌊D * (1 - Int.fract (2 ^ t * a))⌋ : ℝ) * (m+t : ℕ) < 2 * D := by
  let u := fun t : ℕ => Int.fract (2 ^ t * a)
  let v := fun t : ℕ => ∑' j : ℕ, u (t+j+1) / 2 ^ (j+1)
  have hu (t : ℕ) : 0 < u t ∧ u t < 1 :=
    ⟨lt_of_le_of_ne (Int.fract_nonneg _) (shift_irr hi t).ne_zero.symm, Int.fract_lt_one _⟩
  have init : ∃ z : ℤ, ((m+0 : ℕ) : ℝ) * u 0 + v 0 = z := by
    have e : u 0 = a := by simp [u, Int.fract_eq_self.mpr ⟨ha.le, ha'⟩]
    rw [e, Nat.add_zero]
    simpa only [v, u, zero_add] using hz
  by_contra no
  apply h (m-2) (by omega) a ha ha' hi
  intro t
  rw [show m-2+t+2 = m+t by omega]
  let M := m+t
  let D := (2 : ℝ) ^ (Nat.log 2 M + 3)
  have hd : 0 < D := by positivity
  have hm' : (0 : ℝ) < M := by
    exact_mod_cast (show 0 < M by unfold M; omega)
  have miss : 2*D ≤ (⌊D * (1-u t)⌋ : ℝ) * M :=
    le_of_not_gt fun hit => no ⟨t, hit⟩
  have bound : 2 ≤ (M : ℝ) * (1-u t) := by
    apply le_of_mul_le_mul_left _ hd
    linarith [mul_le_mul_of_nonneg_right (Int.floor_le (D * (1-u t))) hm'.le]
  obtain ⟨z, he⟩ := integral_propagation m a hi init t
  change (M : ℝ) * u t + v t = z at he
  have hv : 0 < v t ∧ v t < 1 := ⟨(tail_step u hu t).1, (tail_step u hu t).2.1⟩
  have hz0 : (0 : ℝ) < z := by linarith [mul_pos hm' (hu t).1, hv.1]
  have hzm : (z : ℝ) < (M : ℝ) - 1 := by linarith [hv.2]
  have pos : 0 < z := by exact_mod_cast hz0
  have lt : z < (M : ℤ) - 1 := by exact_mod_cast hzm
  have ub : (z : ℝ) + 2 ≤ M := by exact_mod_cast (show z + 2 ≤ (M : ℤ) by omega)
  refine ⟨(hu t).1, ?_, z.toNat, by omega, ?_, ?_⟩
  · change (2 : ℝ) / M < 1 - u t
    rw [div_lt_iff₀ hm']
    linarith [hv.1]
  · unfold M at lt
    omega
  · change (z.toNat : ℝ) = (M : ℝ) * u t + v t
    rw [he, ← Int.cast_natCast, Int.toNat_of_nonneg pos.le]

lemma converse (h : OMA.R_oeis_a177356_R8.H1) : H1 ∧ H2 := by
  constructor
  · intro k hk a ha ha' hi hx
    obtain ⟨r, hr⟩ := hx
    obtain ⟨t, ht⟩ := upper_window_of_exclusion h (2 ^ k + 1) (by omega) a ha ha' hi
      ⟨2 * (r : ℤ), by rw [hr]; norm_cast⟩
    exact ⟨t, Or.inr ht⟩
  · intro m hm _ a ha ha' hi hx
    exact upper_window_of_exclusion h m (by omega) a ha ha' hi ⟨1, by rw [Int.cast_one]; exact hx⟩

theorem main : H1 → H2 → OMA.R_oeis_a177356_R8.H1 := by
  intro h1 h2 n hn a ha ha' hi bad
  let u := fun t : ℕ => Int.fract (2 ^ t * a)
  let v := fun t : ℕ => ∑' j : ℕ, u (t+j+1) / 2 ^ (j+1)
  let M := fun t : ℕ => n+t+2
  have hu (t : ℕ) : 0 < u t ∧ u t < 1 := ⟨(bad t).1, Int.fract_lt_one _⟩
  have hv (t : ℕ) : 0 < v t ∧ v t < 1 ∧ 2*v t = u (t+1) + v (t+1) :=
    tail_step u hu t
  choose x hx using fun t : ℕ => (bad t).2.2
  have eq (t : ℕ) : (x t : ℝ) = (M t : ℝ) * u t + v t := (hx t).2.2
  have ms (t : ℕ) : M (t+1) = M t + 1 := by unfold M; omega
  have tail (t : ℕ) :
      (∑' j : ℕ, Int.fract (2 ^ (j+1) * u t) / 2 ^ (j+1)) = v t := by
    apply tsum_congr
    intro j
    unfold u
    rw [shift_add, ← Nat.add_assoc]
  have step (t : ℕ) : ∃ d : ℕ, d ≤ 1 ∧ x (t+1) + M t * d = 2*x t := by
    obtain ⟨d, hd, he⟩ := digit_step a t
    change u (t+1) = 2 * u t - d at he
    refine ⟨d, hd, ?_⟩
    have hh : (x (t+1) : ℝ) + (M t : ℝ) * d = 2 * (x t : ℝ) := by
      rw [eq, eq, ms]
      push_cast
      rw [show v (t+1) = 2 * v t - u (t+1) by linarith [(hv t).2.2], he]
      ring
    exact_mod_cast hh
  have vb (t : ℕ) : u t - 1/2 ≤ v t ∧ v t ≤ u t + 1/2 := by
    obtain ⟨d, hd, he⟩ := digit_step a t
    change u (t+1) = 2 * u t - d at he
    have hd' : (d : ℝ) ≤ 1 := by exact_mod_cast hd
    have := (hv t).2.2
    constructor <;> linarith [(hv (t+1)).1, (hv (t+1)).2.1, Nat.cast_nonneg (α := ℝ) d]
  have miss (t : ℕ) (hm : 12 ≤ M t) :
      let D := (2 : ℝ) ^ (Nat.log 2 (M t) + 3)
      ¬ (⌊D * (1 - u t)⌋ : ℝ) * M t < 2*D :=
    prefix_miss hm _ _ _ (hv t).2.1 (vb t).1 (eq t)
      (Nat.add_le_add_right (hx t).2.1 2)
  -- Move to a dyadic modulus. The state there is automatically even.
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (n+16) (show (1 : ℕ) < 2 by decide)
  let p := 2 ^ k - (n+2)
  have hp : M p = 2 ^ k := by unfold p M; omega
  have heven : Even (2 ^ k : ℕ) := by
    apply Even.pow_of_ne_zero (by decide : Even (2 : ℕ))
    intro h
    rw [h, pow_zero] at hk
    omega
  have xe : Even (x (p+1)) := by
    obtain ⟨d, _, hd⟩ := step p
    rw [hp] at hd
    obtain ⟨r, hr⟩ := heven
    rw [hr, add_mul] at hd
    simp only [Nat.even_iff]
    omega
  obtain ⟨r, hr⟩ := xe
  have init : ((2 ^ k + 1 : ℕ) : ℝ) * u (p+1) +
      (∑' j : ℕ, Int.fract (2 ^ (j+1) * u (p+1)) / 2 ^ (j+1)) = 2 * r := by
    rw [tail, ← hp, ← ms, ← eq, hr]
    push_cast
    ring
  obtain ⟨t, hit⟩ := h1 k (by omega) (u (p+1)) (hu _).1 (hu _).2 (shift_irr hi _) ⟨r, init⟩
  let s := p+1+t
  have hm : M s = 2 ^ k + 1 + t := by unfold s M p; omega
  have large : 13 ≤ M s := by omega
  dsimp only at hit
  rw [← hm, show Int.fract (2 ^ t * u (p+1)) = u s from shift_add a (p+1) t] at hit
  have small : x s ≤ 2 :=
    (prefix_iff (by omega : 12 ≤ M s) _ _ _ (hv s).1 (vb s).2 (eq s)).mp
      (hit.resolve_right (miss s (by omega)))
  have pair : (x s = 1 ∧ Even (M s)) ∨ (x s = 2 ∧ Even (M s - 1)) := by
    let q := s - 2
    have hq : s = q+1+1 := by unfold q s p; omega
    obtain ⟨d, _, hd⟩ := step q
    obtain ⟨e, he, hz⟩ := step (q+1)
    rw [ms, ← hq] at hz
    have hh := boundary_parity _ _ _ _ _ _ he hd hz (hx s).1 small
    rwa [show M s = M q + 2 by rw [hq, ms, ms], show M q + 2 - 1 = M q + 1 by omega]
  have unit := unit_window h2 (M s) large (u s) (hu s).1 (hu s).2 (shift_irr hi s)
  dsimp only at unit
  rw [tail, ← eq] at unit
  obtain ⟨j, hj⟩ := unit (by exact_mod_cast pair)
  have hms : M (s+j) = M s + j := by unfold M; omega
  rw [← hms, show Int.fract (2 ^ j * u s) = u (s+j) from shift_add a s j] at hj
  exact miss (s+j) (by omega) hj

end OMA.R_oeis_a177356_R8_H1_R1
