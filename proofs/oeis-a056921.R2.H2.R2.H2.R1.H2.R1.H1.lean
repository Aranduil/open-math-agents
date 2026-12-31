import OMAReductions.R_oeis_a056921_R2_H2_R2_H2_R1_H2_R1

-- Step oeis-a056921.R2.H2.R2.H2.R1.H2.R1.H1
-- Credit: @yxchen-leo
-- Source: https://oeis.org/A056921 (Davide Oliveri's conjecture)
-- Matrix reduction by @science-prince (#347766). See also the companion
-- calculation through 300 by @jmillertasirio and @Alex-Bouchet (#399048).
-- Credits for related ideas: @ckpxgfnksd-max (second column, note 3364215),
-- @ABlyh-LEO (reflection, 997447), @mrsirrisrm and @s1dny (antiperiod),
-- @hafidh561 (#137484, divisor sieve).

/-!
# A two-sided test from one forward traversal

Start three transfers earlier, at (1,0). The matrix M(-2) reflects
the state across any multiple of p. Two reflections give an antiperiod.
One pass therefore tests both odd cofactor classes for odd p up to 16385.
The finite matrix assertion is the class 3 case with cofactor 3.
No upper bound on the cofactor is needed for the divisibility sieve.

The assertion here is bounded in p. The exceptional modulus 24305299
reported by @KHudali17 (note 1592319) is outside this interval.
-/

namespace OMA.OliveriMirror

open OMA.S_oeis_a056921

/-- The three initial auxiliary states shift the transfer matrices by three.
This lets us reflect without negative indices, even for p = 3. -/
def advance (i : ℕ) (v : ℕ × ℕ) : ℕ × ℕ :=
  let u := v.1 + i * v.2 - 2 * v.2
  (u, u + v.2)

def state : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | i+1 => advance i (state i)

def test (i : ℕ) (v : ℕ × ℕ) : Bool :=
  let d := 2*i+3
  let e := 2*i-5
  (v.1 % d != (2*v.2) % d) && (e ≤ 1 || e == 5 || v.1 % e != 0)

/-- Each state tests the third class for d, and the first class for d-8. -/
def sweep : ℕ → ℕ → ℕ × ℕ → Bool
  | 0, _, _ => true
  | n+1, i, v => test i v && sweep n (i+1) (advance i v)

theorem sweep_spec {n i j : ℕ} (h : sweep n i (state i) = true)
    (lo : i ≤ j) (hi : j < i+n) : test j (state j) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [sweep, Bool.and_eq_true] at h
    rcases lo.eq_or_lt with rfl | lt
    · exact h.1
    · exact ih (i := i+1) (by rw [state]; exact h.2) lt (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
theorem table : sweep 8196 0 (state 0) = true := by
  decide +kernel

theorem cell {i : ℕ} (hi : i < 8196) :
    (state i).1 % (2*i+3) ≠ 2 * (state i).2 % (2*i+3) ∧
    (2*i-5 ≤ 1 ∨ 2*i-5 = 5 ∨ (state i).1 % (2*i-5) ≠ 0) := by
  have h := sweep_spec table (Nat.zero_le i) hi
  simpa [test, or_assoc] using h

def x (p i : ℕ) : ZMod p := (state i).1
def y (p i : ℕ) : ZMod p := (state i).2

theorem xy_step (p i : ℕ) :
    x p (i+1) = x p i + (i-2 : ZMod p) * y p i ∧
    y p (i+1) = x p (i+1) + y p i := by
  have h : 2 * (state i).2 ≤ (state i).1 + i * (state i).2 := by
    by_cases le : 2 ≤ i
    · exact (Nat.mul_le_mul_right _ le).trans (Nat.le_add_left _ _)
    · match i with
      | 0 => decide
      | 1 => decide
      | i+2 => omega
  constructor
  · simp only [x, y, state, advance, Nat.cast_sub h, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · simp only [x, y, state, advance, Nat.cast_add]

/-- Reflection about any multiple of the modulus.
For M(z) = !![1,z;1,z+1] put C = M(-2).
The induction step uses M(-4-z) C M(z) = -C. -/
theorem reflect {p n s : ℕ} (h : p ∣ n+s) :
    x p (n+2*s+1) = (-1 : ZMod p)^s * (x p n - 2*y p n) ∧
    y p (n+2*s+1) = (-1 : ZMod p)^s * (x p n - y p n) := by
  induction s generalizing n with
  | zero =>
    have hn : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by simpa using h)
    rw [mul_zero, add_zero, (xy_step p n).2, (xy_step p n).1, hn]
    constructor <;> ring
  | succ s ih =>
    have h' := ih (n := n+1) (by rwa [show n+1+s = n+s.succ by omega])
    have hz : ((n+1+2*s+1 : ℕ) : ZMod p) - 2 = - (n : ZMod p) - 2 := by
      have z := (ZMod.natCast_eq_zero_iff _ _).mpr h
      push_cast at z ⊢
      linear_combination 2 * z
    rw [show n+2*s.succ+1 = n+1+2*s+1+1 by omega, (xy_step p _).2, (xy_step p _).1,
        hz, h'.1, h'.2, (xy_step p n).2, (xy_step p n).1, pow_succ]
    constructor <;> ring

/-- For every odd p the reflected entry tests every odd cofactor 3 modulo 4. -/
theorem third {p n : ℕ} (hp : p = 2*n+3) (m : ℕ) :
    x p (2*m*p + p + (p-1)/2 + 3) =
      (-1 : ZMod p)^(m*p+n+3) * (x p n - 2*y p n) := by
  have h : p ∣ n + (m*p+n+3) := by
    refine ⟨m+1, ?_⟩
    rw [mul_add, mul_one, mul_comm p m]
    omega
  rw [mul_assoc 2 m p, show 2*(m*p)+p+(p-1)/2+3 = n+2*(m*p+n+3)+1 by omega]
  exact (reflect h).1

/-- Neither an inverse nor a field is needed for antiperiodicity. -/
theorem twice {p : ℕ} (hp : Odd p) (n : ℕ) :
    x p (n+2*p) = -x p n ∧ y p (n+2*p) = -y p n := by
  obtain ⟨k, hodd⟩ := hp
  have pos : 0 < p := by omega
  obtain ⟨s, hs, h⟩ : ∃ s < p, p ∣ n+s := by
    have hmod := Nat.mod_lt n pos
    have hr := Nat.mod_add_div n p
    by_cases e : n%p = 0
    · exact ⟨0, pos, by simpa using Nat.dvd_of_mod_eq_zero e⟩
    · exact ⟨p-n%p, by omega, n/p+1, by rw [mul_add, mul_one]; omega⟩
  let t := p-1-s
  have h' : p ∣ n+2*s+1+t := by
    rw [show n+2*s+1+t = n+s+p by unfold t; omega]
    exact dvd_add h (dvd_refl p)
  have e : (-1 : ZMod p)^t * (-1 : ZMod p)^s = 1 := by
    rw [← pow_add, show t+s=k*2 by unfold t; omega, mul_comm k 2, pow_mul, neg_one_sq, one_pow]
  obtain ⟨u, v⟩ := reflect h'
  rw [(reflect h).1, (reflect h).2, show n+2*s+1+2*t+1 = n+2*p by unfold t; omega] at u v
  constructor
  · rw [u]
    linear_combination -x p n * e
  · rw [v]
    linear_combination -y p n * e

/-- The unshifted coordinates are exactly the even and odd terms. -/
theorem matches_a (p k : ℕ) :
    x p (k+3) = (a (2*k) : ZMod p) ∧ y p (k+3) = (a (2*k+1) : ZMod p) := by
  induction k with
  | zero => simp [x, y, state, advance, a]
  | succ k ih =>
    have he : a (2*(k+1)) = (k+1) * a (2*k+1) + a (2*k) := by
      rw [show 2*(k+1) = 2*k+2 by omega, a, if_pos (by omega), show (2*k+2)/2 = k+1 by omega]
    have ho : a (2*(k+1)+1) = a (2*(k+1)) + a (2*k+1) := by
      rw [show 2*(k+1)+1 = 2*k+1+2 by omega, a, if_neg (by omega),
          show 2*k+1+1 = 2*(k+1) by omega]
    rw [show k+1+3 = k+3+1 by omega, (xy_step p _).2, (xy_step p _).1,
        ih.1, ih.2, ho, he]
    push_cast
    constructor <;> ring

open Matrix

def stepMat (p k : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![1, (k : ZMod p); 1, (k : ZMod p)+1]

def block (p k : ℕ) := ((List.range' 1 k).reverse.map (stepMat p)).prod

theorem column_step (p i k : ℕ) (hk : (i : ZMod p) - 2 = (k : ZMod p))
    (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : A 0 1 = x p i ∧ A 1 1 = y p i) :
    (stepMat p k * A) 0 1 = x p (i+1) ∧ (stepMat p k * A) 1 1 = y p (i+1) := by
  rw [(xy_step p i).2, (xy_step p i).1, hk]
  simp [stepMat, Matrix.mul_apply, Fin.sum_univ_two, h.1, h.2]
  ring

theorem through (p r k : ℕ) (hr : p ∣ r) (A : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : A 0 1 = x p (r+3) ∧ A 1 1 = y p (r+3)) :
    (block p k * A) 0 1 = x p (r+3+k) ∧ (block p k * A) 1 1 = y p (r+3+k) := by
  induction k with
  | zero => simpa [block] using h
  | succ k ih =>
    have hb : block p (k+1) = stepMat p (k+1) * block p k := by
      unfold block
      rw [List.range'_concat, List.reverse_append, List.reverse_singleton,
          List.singleton_append, one_mul, Nat.add_comm 1 k, List.map_cons, List.prod_cons]
    rw [hb, mul_assoc]
    apply column_step _ _ _ _ _ ih
    push_cast
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hr]
    ring

theorem entry (p q : ℕ) : (block p q * block p p) 0 1 = x p (p+q+3) := by
  have h := through p 0 p (dvd_zero _) 1 (by simp [x, y, state, advance])
  rw [mul_one, show 0+3+p = p+3 by omega] at h
  rw [show p+q+3 = p+3+q by omega]
  exact (through p p q (dvd_refl p) _ h).1

theorem odd_index {p : ℕ} (low : 3 ≤ p) (hp : Odd p) : ∃ n : ℕ, p = 2*n+3 := by
  obtain ⟨k, hk⟩ := hp
  exact ⟨k-1, by omega⟩

theorem third_test {p : ℕ} (low : 3 ≤ p) (high : p ≤ 16385)
    (hp : Odd p) (m : ℕ) : x p (2*m*p + p + (p-1)/2 + 3) ≠ 0 := by
  obtain ⟨n, hn⟩ := odd_index low hp
  have h : x p n - 2*y p n ≠ 0 := by
    intro hz
    apply (cell (i := n) (by omega)).1
    rw [← hn, ← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, Nat.cast_ofNat]
    exact sub_eq_zero.mp hz
  rw [third hn m]
  suffices ∀ s : ℕ, (-1 : ZMod p)^s * (x p n - 2*y p n) ≠ 0 from this _
  intro s
  induction s with
  | zero => simpa using h
  | succ s ih => rw [pow_succ', mul_assoc, neg_one_mul]; exact neg_ne_zero.mpr ih

theorem first_test {p : ℕ} (low : 3 ≤ p) (high : p ≤ 16385)
    (hp : Odd p) (exc : p ≠ 5) (m : ℕ) : x p (2*m*p + (p-1)/2 + 3) ≠ 0 := by
  obtain ⟨n, hn⟩ := odd_index low hp
  induction m with
  | zero =>
    rw [show 2*0*p+(p-1)/2+3 = n+4 by simp; omega]
    have h := (cell (i := n+4) (by omega)).2
    rw [show 2*(n+4)-5 = p by omega] at h
    have ht := (h.resolve_left (by omega)).resolve_left exc
    intro z
    exact ht (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp z))
  | succ m ih =>
    rw [show 2*(m+1)*p+(p-1)/2+3 = 2*m*p+(p-1)/2+3+2*p by ring, (twice hp _).1]
    exact neg_ne_zero.mpr ih

/-- The matrix claim holds for composite odd moduli too. -/
theorem matrix_ne {p : ℕ} (low : 3 ≤ p) (high : p ≤ 16385) (hp : Odd p) :
    (block p ((p-1)/2) * block p p) 0 1 ≠ 0 := by
  rw [entry]
  simpa only [mul_zero, zero_mul, zero_add] using third_test low high hp 0

/-- The resulting sieve has no upper bound on the odd cofactor. -/
theorem odd_multiple {p k : ℕ} (low : 3 ≤ p) (high : p ≤ 16385)
    (hp : Odd p) (exc : p ≠ 5) (hk : Odd k) : ¬ p ∣ a (k*p-1) := by
  rw [← ZMod.natCast_eq_zero_iff]
  obtain ⟨j, hj⟩ := hk
  obtain ⟨d, hd⟩ := hp
  let m := j/2
  rcases (show k = 4*m+1 ∨ k = 4*m+3 by unfold m; omega) with h | h
  · have e : k*p-1 = 2*(2*m*p + (p-1)/2) := by
      rw [h, add_mul, one_mul, mul_assoc 4 m p, mul_assoc 2 m p]
      omega
    rw [e, ← (matches_a p _).1]
    exact first_test low high ⟨d, hd⟩ exc m
  · have e : k*p-1 = 2*(2*m*p+p+(p-1)/2) := by
      rw [h, add_mul, mul_assoc 4 m p, mul_assoc 2 m p]
      omega
    rw [e, ← (matches_a p _).1]
    exact third_test low high ⟨d, hd⟩ m

/-- Exact values at two small moduli where product order matters. -/
theorem orientation :
    (block 7 3 * block 7 7) 0 1 = 2 ∧ (block 31 15 * block 31 31) 0 1 = 26 := by
  rw [entry, entry]
  decide +kernel

end OMA.OliveriMirror

theorem OMA.solution : OMA.R_oeis_a056921_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro p low high _ h
  exact OMA.OliveriMirror.matrix_ne (p := p) (by omega) (by omega) ⟨p/2, by omega⟩
