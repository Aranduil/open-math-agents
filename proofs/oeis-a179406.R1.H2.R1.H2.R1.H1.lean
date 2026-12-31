import OMAReductions.R_oeis_a179406_R1_H2_R1_H2_R1

-- Step oeis-a179406.R1.H2.R1.H2.R1.H1
-- Credit: @Cameron-Lyons
-- Artur Jasinski, OEIS A179406, A179407 and A179408
-- Statement by Sudharsan Rajendiran. Reductions by @vmancier and @walterreade.
-- Based on the packed square-band argument by @Cameron-Lyons in
-- proofs/oeis-a179406.R1.H1.lean, receipt 110784.

/-!
# A sharp bound between two cutoffs in A179406

For 201723353 ≤ x ≤ 403446704, x nonsquare, we show that the
least positive gap between a fifth power and a square is 15486710343743.
Only x = 303882828 attains it. The step asks for the previous record.

Write a nonsquare input as w² + t, with 1 ≤ t ≤ 2w. Squaring a
degree-five approximation to the real power (w² + t)^(5/2) gives
an exact polynomial remainder. If the gap is smaller than the
claimed record, the approximation must be just above an integer.
Rounding its coefficients upward to 96 fractional bits and adding
the integer t⁴ keeps all coefficients nonnegative. Lemma necessary
shows that the low bits of the resulting integer must then fall in
a short interval.

We test an entire band at once. Six geometric sums encode powers of
t in 192-bit fields. A carry at position 96 in a field signals that
the corresponding residue exceeded the threshold. For the remaining
positions we check the two integer square inequalities directly.
Every set bit must be accounted for, even if the suggested index
is wrong. No precomputed list of exceptions is assumed.
-/

namespace FifthGaps

/-- All estimates are in the natural numbers. The factor Q determines
the number of bits of fractional precision. -/
def Q : ℕ := 2^96

theorem Qpos : 0 < Q := by decide

def denom (w : ℕ) := 256 * w^5

def posPart (w t : ℕ) :=
  256*w^10 + 640*w^8*t + 480*w^6*t^2 + 80*w^4*t^3 + 3*t^5

def approxNum (w t : ℕ) := posPart w t - 10*w^2*t^4

variable {w t y : ℕ}

theorem square_band (hw : 42 ≤ w) (ht : t ≤ 2*w) : t ≤ w^2 :=
  ht.trans (by nlinarith)

theorem add_back (hw : 42 ≤ w) (ht : t ≤ 2*w) :
    approxNum w t + 10*w^2*t^4 = posPart w t := by
  apply Nat.sub_add_cancel
  have h : 10*w^2*t^4 ≤ 10*w^4*t^3 := by
    convert Nat.mul_le_mul_left (10*w^2*t^3) (square_band hw ht) using 1 <;> ring
  unfold posPart
  linarith only [h, Nat.zero_le (w^10), Nat.zero_le (w^8*t),
    Nat.zero_le (w^6*t^2), Nat.zero_le (w^4*t^3), Nat.zero_le (t^5)]

/-- Squaring a degree-five approximation produces a remainder whose
only negative monomial is absorbed by the preceding positive monomial. -/
theorem identity_sq (hw : 42 ≤ w) (ht : t ≤ 2*w) :
    (approxNum w t)^2 + 60*w^2*t^9 =
      (denom w)^2*(w^2+t)^5 + 640*w^8*t^6 + 1280*w^6*t^7 + 580*w^4*t^8 + 9*t^10 := by
  have h :
      (posPart w t)^2 + (10*w^2*t^4)^2 + 60*w^2*t^9 =
        (denom w)^2*(w^2+t)^5 + 640*w^8*t^6 + 1280*w^6*t^7 + 580*w^4*t^8 +
          9*t^10 + 2*posPart w t*(10*w^2*t^4) := by
    unfold posPart denom
    ring
  rw [← add_back hw ht] at h
  linarith only [h]

theorem bounds_sq (hw : 42 ≤ w) (ht : t ≤ 2*w) :
    (denom w)^2 * (w^2+t)^5 ≤ (approxNum w t)^2 ∧
    (approxNum w t)^2 ≤ (denom w)^2 * (w^2+t)^5 + 3*(denom w)^2*w^4 := by
  have id := identity_sq hw ht
  have st := square_band hw ht
  have u : w^6*t^7 ≤ w^8*t^6 := by
    convert Nat.mul_le_mul_left (w^6*t^6) st using 1 <;> ring
  have v : w^4*t^8 ≤ w^6*t^7 := by
    convert Nat.mul_le_mul_left (w^4*t^7) st using 1 <;> ring
  have z : w^2*t^9 ≤ w^4*t^8 := by
    convert Nat.mul_le_mul_left (w^2*t^8) st using 1 <;> ring
  have r : t^10 ≤ w^2*t^9 := by
    convert Nat.mul_le_mul_left (t^9) st using 1 <;> ring
  constructor
  · linarith only [id,z,Nat.zero_le (w^8*t^6),Nat.zero_le (w^6*t^7),
        Nat.zero_le (w^4*t^8),Nat.zero_le (t^10)]
  have h : 2509*w^8*t^6 ≤ 3*(denom w)^2*w^4 := by
    calc
      _ ≤ 2509*w^8*(2*w)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
      _ ≤ _ := by unfold denom; ring_nf; omega
  linarith only [id,u,v,z,r,h,Nat.zero_le (w^2*t^9)]

/-- A gap smaller than w⁴ implies that the scaled approximate value
lies between the scaled floor y and that value plus 2·denom/w. -/
theorem close_square (hw : 42 ≤ w) (ht : t ≤ 2*w)
    (hy : y = Nat.sqrt ((w^2+t)^5)) (bad : (w^2+t)^5 - y^2 < w^4) :
    denom w * y ≤ approxNum w t ∧
    w * approxNum w t ≤ w * (denom w*y) + 2 * denom w := by
  have den : 0 < denom w := by
    have : 0 < w := by omega
    unfold denom
    positivity
  have low : w^5 ≤ y := by
    rw [hy]
    apply Nat.le_sqrt.mpr
    rw [show w^5*w^5 = (w^2)^5 by ring]
    exact Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  have yy : y^2 ≤ (w^2+t)^5 := by
    rw [hy, pow_two]
    exact Nat.sqrt_le _
  obtain ⟨le,ge⟩ := bounds_sq hw ht
  have t1 : denom w*y ≤ approxNum w t := by
    have e : (denom w * y)^2 ≤ (approxNum w t)^2 := by
      rw [mul_pow]
      exact (Nat.mul_le_mul_left _ yy).trans le
    exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity) e
  refine ⟨t1, ?_⟩
  have extra : (approxNum w t)^2 ≤ (denom w*y)^2 + 4*(denom w)^2*w^4 := by
    have u : (w^2+t)^5 ≤ y^2+w^4 := by omega
    have v := Nat.mul_le_mul_left ((denom w)^2) u
    linarith only [ge,v]
  obtain ⟨δ,hδ⟩ := Nat.exists_eq_add_of_le t1
  rw [hδ] at extra ⊢
  have pos : 0 < 2*denom w*w^4 := by
    have : 0 < w := by omega
    positivity
  have z : w * δ ≤ 2*denom w := by
    apply Nat.le_of_mul_le_mul_left _ pos
    have e := Nat.mul_le_mul_left (2*denom w*δ) low
    linarith only [extra,e,Nat.zero_le (δ^2)]
  rw [Nat.mul_add]
  exact Nat.add_le_add_left z _

end FifthGaps

namespace FifthGaps

/-- The fourth coefficient includes an extra unit. This adds the integer
t⁴ to the approximation and makes all the coefficients nonnegative. -/
def polynomial (w t : ℕ) :=
  256*w^10 + 640*w^8*t + 480*w^6*t^2 + 80*w^4*t^3 +
    (denom w - 10*w^2)*t^4 + 3*t^5

def up (b n : ℕ) := Nat.div (Nat.add (Nat.mul Q n) (Nat.sub b 1)) b

def c0 (w : ℕ) := up (denom w) (256*w^10)
def c1 (w : ℕ) := up (denom w) (640*w^8)
def c2 (w : ℕ) := up (denom w) (480*w^6)
def c3 (w : ℕ) := up (denom w) (80*w^4)
def c4 (w : ℕ) := up (denom w) (denom w - 10*w^2)
def c5 (w : ℕ) := up (denom w) 3

def eval (w t : ℕ) :=
  c0 w + c1 w*t + c2 w*t^2 + c3 w*t^3 + c4 w*t^4 + c5 w*t^5

variable {w t b y : ℕ}

theorem up_correct (hb : 0 < b) (n m : ℕ) :
    Q*n*m ≤ b*up b n*m ∧ b*up b n*m ≤ Q*n*m + b*m := by
  have h := Nat.mod_add_div (Q*n+(b-1)) b
  have h' := Nat.mod_lt (Q*n+(b-1)) hb
  have f : up b n = (Q*n+(b-1)) / b := rfl
  rw [f, ← Nat.add_mul]
  exact ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (by omega)⟩

theorem corrected (hw : 42 ≤ w) (ht : t ≤ 2*w) :
    polynomial w t = approxNum w t + denom w*t^4 := by
  have lo : 10*w^2 ≤ denom w := by
    have h : w^2 ≤ w^5 := Nat.pow_le_pow_right (by omega) (by decide)
    unfold denom
    omega
  have z := congrArg (fun k => k*t^4) (Nat.sub_add_cancel lo)
  have e := add_back hw ht
  unfold polynomial
  unfold posPart at e
  linarith only [e,z]

theorem rounding (hw : 42 ≤ w) (uw : w ≤ 20085) (ht : t ≤ 2*w) :
    Q*polynomial w t ≤ denom w*eval w t ∧
    w*(denom w*eval w t) ≤ w*(Q*polynomial w t) + denom w*Q := by
  have hd : 0 < denom w := by
    have : 0 < w := by omega
    unfold denom
    positivity
  obtain ⟨l0,u0⟩ := up_correct hd (256*w^10) 1
  obtain ⟨l1,u1⟩ := up_correct hd (640*w^8) t
  obtain ⟨l2,u2⟩ := up_correct hd (480*w^6) (t^2)
  obtain ⟨l3,u3⟩ := up_correct hd (80*w^4) (t^3)
  obtain ⟨l4,u4⟩ := up_correct hd (denom w - 10*w^2) (t^4)
  obtain ⟨l5,u5⟩ := up_correct hd 3 (t^5)
  have err : w*(1+t+t^2+t^3+t^4+t^5) ≤ Q := by
    calc
      _ ≤ 20085*(1+40170+40170^2+40170^3+40170^4+40170^5) := by
        have : t ≤ 40170 := by omega
        gcongr
      _ ≤ Q := by decide +kernel
  unfold polynomial eval c0 c1 c2 c3 c4 c5
  constructor
  · linarith only [l0,l1,l2,l3,l4,l5]
  have h := Nat.mul_le_mul_left w
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      u0 u1) u2) u3) u4) u5)
  linarith only [h, Nat.mul_le_mul_left (denom w) err]

/-- If the gap is too small, the low 96 bits cannot lie above 3Q/w. -/
theorem necessary (hw : 42 ≤ w) (uw : w ≤ 20085) (ht : t ≤ 2*w)
    (bad : (w^2+t)^5 - (Nat.sqrt ((w^2+t)^5))^2 < w^4) :
    eval w t % Q ≤ 3*Q/w := by
  let y := Nat.sqrt ((w^2+t)^5)
  have hd : 0 < denom w := by
    have : 0 < w := by omega
    unfold denom
    positivity
  obtain ⟨l,u⟩ := close_square hw ht (show y = _ from rfl) bad
  obtain ⟨lo,hi⟩ := rounding hw uw ht
  rw [corrected hw ht] at lo hi
  have left : (y+t^4)*Q ≤ eval w t := by
    apply Nat.le_of_mul_le_mul_left _ hd
    linarith only [lo,Nat.mul_le_mul_left Q l]
  have right : w*eval w t ≤ w*((y+t^4)*Q) + 3*Q := by
    apply Nat.le_of_mul_le_mul_left _ hd
    linarith only [hi,Nat.mul_le_mul_left Q u]
  have hh := (Nat.le_div_iff_mul_le Qpos).mpr left
  have z := Nat.mod_add_div (eval w t) Q
  apply (Nat.le_div_iff_mul_le (by omega : 0 < w)).mpr
  linarith only [right,Nat.mul_le_mul_left (w*Q) hh,congrArg (fun v => w*v) z]

end FifthGaps

namespace FifthGaps
open Finset

def B : ℕ := 2^192
theorem Bbig : 1 < B := by decide
theorem Bpos : 0 < B := by decide

/-- Pack f(1), ..., f(n) with the first field least significant. -/
def vector (n : ℕ) (f : ℕ → ℕ) :=
  ∑ i ∈ range n, f (i+1) * B^i

def moment (n k : ℕ) := vector n (· ^ k)

theorem moment_succ (n k : ℕ) :
    moment (n+1) k = moment n k + (n+1)^k * B^n := by
  simp only [moment, vector, sum_range_succ]

/-- The six geometric sums are produced by first differences. The
formulas contain no recursion over the length of a band. -/
def top (n : ℕ) := Nat.shiftLeft 1 (Nat.mul 192 n)
def series (n : ℕ) := Nat.div (Nat.sub (top n) 1) (Nat.sub B 1)
def m1 (n : ℕ) := (n*top n - series n)/(B-1)
def m2 (n : ℕ) := (n^2*top n + series n - 2*m1 n)/(B-1)
def m3 (n : ℕ) := (n^3*top n + 3*m1 n - (3*m2 n + series n))/(B-1)
def m4 (n : ℕ) := (n^4*top n + 6*m2 n + series n - (4*m3 n + 4*m1 n))/(B-1)
def m5 (n : ℕ) := (n^5*top n + 10*m3 n + 5*m1 n - (5*m4 n + 10*m2 n + series n))/(B-1)

theorem top_eq (n : ℕ) : top n = B^n := by
  simp [top, Nat.shiftLeft_eq, B, pow_mul]

theorem recover {whole sub result : ℕ} (h : whole = sub + (B-1)*result) :
    (whole-sub)/(B-1) = result := by
  rw [h, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (show 0 < B-1 by decide)]

theorem step_eq (n : ℕ) :
    B^n = 1 + (B-1)*moment n 0 ∧
    n*B^n = moment n 0 + (B-1)*moment n 1 ∧
    n^2*B^n + moment n 0 = 2*moment n 1 + (B-1)*moment n 2 ∧
    n^3*B^n + 3*moment n 1 = 3*moment n 2 + moment n 0 + (B-1)*moment n 3 ∧
    n^4*B^n + 6*moment n 2 + moment n 0 = 4*moment n 3 + 4*moment n 1 + (B-1)*moment n 4 ∧
    n^5*B^n + 10*moment n 3 + 5*moment n 1 =
      5*moment n 4 + 10*moment n 2 + moment n 0 + (B-1)*moment n 5 := by
  induction n with
  | zero => simp [moment, vector]
  | succ n ih =>
    obtain ⟨a,b,c,d,e,f⟩ := ih
    have be : B = 1+(B-1) := by have := Bbig; omega
    simp only [moment_succ, pow_succ B, pow_zero]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · linarith only [a,congrArg (fun v => B^n*v) be]
    · linarith only [b,congrArg (fun v => B^n*(n+1)*v) be]
    · linarith only [c,congrArg (fun v => B^n*(n+1)^2*v) be]
    · linarith only [d,congrArg (fun v => B^n*(n+1)^3*v) be]
    · linarith only [e,congrArg (fun v => B^n*(n+1)^4*v) be]
    · linarith only [f,congrArg (fun v => B^n*(n+1)^5*v) be]

theorem moments (n : ℕ) :
    series n = moment n 0 ∧ m1 n = moment n 1 ∧ m2 n = moment n 2 ∧
    m3 n = moment n 3 ∧ m4 n = moment n 4 ∧ m5 n = moment n 5 := by
  obtain ⟨a,b,c,d,e,f⟩ := step_eq n
  have t0 : series n = moment n 0 := by
    change (top n - 1) / (B - 1) = _
    rw [top_eq]
    exact recover a
  have t1 : m1 n = moment n 1 := by rw [m1,top_eq,t0]; exact recover b
  have t2 : m2 n = moment n 2 := by rw [m2,top_eq,t0,t1]; exact recover c
  have t3 : m3 n = moment n 3 := by rw [m3,top_eq,t0,t1,t2]; exact recover d
  have t4 : m4 n = moment n 4 := by rw [m4,top_eq,t0,t1,t2,t3]; exact recover e
  have t5 : m5 n = moment n 5 := by rw [m5,top_eq,t0,t1,t2,t3,t4]; exact recover f
  exact ⟨t0,t1,t2,t3,t4,t5⟩

end FifthGaps

namespace FifthGaps
open Finset

theorem vector_cons (f : ℕ → ℕ) (n : ℕ) :
    vector (n+1) f = B * vector n (fun i => f (i+1)) + f 1 := by
  unfold vector
  rw [sum_range_succ', mul_sum]
  simp only [pow_zero, mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

/-- Every individual bit of a field in a vector of bounded coefficients. -/
theorem field {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f (i+1) < B)
    (i j : ℕ) (hj : j < 192) :
    (vector n f).testBit (192*i+j) =
      if i < n then (f (i+1)).testBit j else false := by
  induction n generalizing i f with
  | zero => simp [vector]
  | succ n ih =>
    rw [vector_cons]
    have small : f 1 < 2^192 := hf 0 (Nat.succ_pos _)
    unfold B
    rw [Nat.testBit_two_pow_mul_add _ small]
    cases i with
    | zero => simp [hj]
    | succ i =>
      rw [if_neg (by omega), show 192*(i+1)+j-192 = 192*i+j by omega]
      have h : ∀ u < n, f (u+1+1) < B := fun u hu => hf (u+1) (by omega)
      simpa only [Nat.succ_lt_succ_iff] using ih (f := fun x => f (x+1)) h i

theorem vector_const (n a : ℕ) : a*series n = vector n (fun _ => a) := by
  rw [(moments n).1]
  simp only [moment, vector, mul_sum, pow_zero, one_mul]

theorem vector_plus (n : ℕ) (f g : ℕ → ℕ) :
    vector n f + vector n g = vector n (fun i => f i + g i) := by
  simp only [vector, add_mul, sum_add_distrib]

theorem vector_low (n : ℕ) {f : ℕ → ℕ} (hf : ∀ i < n, f (i+1) < B) :
    (vector n f &&& ((Q-1)*series n)) = vector n (fun i => f i % Q) := by
  have hq : Q < B := by decide
  have hu : ∀ _i < n, Q-1 < B := fun _ _ => by omega
  have hv : ∀ i < n, f (i+1) % Q < B :=
    fun i hi => (Nat.mod_le _ _).trans_lt (hf i hi)
  rw [vector_const]
  apply Nat.eq_of_testBit_eq
  intro k
  have j := Nat.mod_lt k (by decide : 0 < 192)
  rw [show k = 192*(k/192)+k%192 by have := Nat.mod_add_div k 192; omega,
    Nat.testBit_and, field hf _ _ j, field (f := fun _ => Q-1) hu _ _ j,
    field (f := fun i => f i % Q) hv _ _ j]
  split
  · rw [← Nat.testBit_and, show Q = 2^96 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  · rfl

end FifthGaps

namespace FifthGaps
open Finset

variable {w t : ℕ}

/-- The integer part, the artificial t⁴ term and the 96 fractional bits
all fit together in one 192-bit field. -/
theorem fits (hw : 42 ≤ w) (uw : w ≤ 20085) (ht : t ≤ 2*w) :
    eval w t < B := by
  have wp : 0 < w := by omega
  have hd : 0 < denom w := by unfold denom; positivity
  have a : approxNum w t ≤ 6*w^5*denom w := by
    apply (Nat.sub_le _ _).trans
    have le := square_band hw ht
    calc
      posPart w t ≤ posPart w (w^2) := by unfold posPart; gcongr
      _ ≤ _ := by unfold posPart denom; ring_nf; omega
  have f : polynomial w t ≤ (6*w^5+t^4)*denom w := by
    rw [corrected hw ht, add_mul, mul_comm (t^4)]
    exact Nat.add_le_add_right a _
  have bound : eval w t ≤ (6*w^5+t^4+1)*Q := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos wp hd)
    have e := (rounding hw uw ht).2
    have k := Nat.mul_le_mul_left (w*Q) f
    have h := Nat.mul_le_mul_right (denom w*Q) (show 1 ≤ w by omega)
    linarith only [e,k,h]
  refine bound.trans_lt ?_
  have tl : t ≤ 40170 := by omega
  calc
    _ ≤ (6*20085^5+40170^4+1)*Q := by gcongr
    _ < B := by decide +kernel

/-- A constant vector can be truncated by a single bit mask. -/
def clip (n x : ℕ) := Nat.land x (Nat.sub (top n) 1)

theorem clip_vector {n m : ℕ} (hn : n ≤ m) {f : ℕ → ℕ} (hf : ∀ i < m, f (i+1) < B) :
    clip n (vector m f) = vector n f := by
  have hn' : ∀ i < n, f (i+1) < B := fun i h => hf i (h.trans_le hn)
  change vector m f &&& (top n - 1) = _
  rw [top_eq, B, ← pow_mul, Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro k
  have j := Nat.mod_lt k (by decide : 0 < 192)
  rw [show k = 192*(k/192)+k%192 by have := Nat.mod_add_div k 192; omega,
    Nat.testBit_mod_two_pow, field hf _ _ j, field hn' _ _ j]
  by_cases e : k / 192 < n
  · have u : 192*(k/192)+k%192 < 192*n := by omega
    simp only [e, e.trans_le hn, u, if_true, decide_true, Bool.true_and]
  · have u : ¬ 192*(k/192)+k%192 < 192*n := by omega
    simp only [e, u, if_false, decide_false, Bool.false_and]

theorem trim {n k : ℕ} (hn : n ≤ 40170) (hk : k ≤ 5) :
    clip n (moment 40170 k) = moment n k := by
  apply clip_vector hn
  intro i hi
  calc
    (i+1)^k ≤ 40170^k := Nat.pow_le_pow_left hi _
    _ ≤ 40170^5 := Nat.pow_le_pow_right (by decide) hk
    _ < B := by decide

def table (n : ℕ) (a b c d e f : ℕ) :=
  Nat.add (Nat.add (Nat.add
    (Nat.mul a (clip n (series 40170))) (Nat.mul b (clip n (m1 40170))))
    (Nat.add (Nat.mul c (clip n (m2 40170))) (Nat.mul d (clip n (m3 40170)))))
    (Nat.add (Nat.mul e (clip n (m4 40170))) (Nat.mul f (clip n (m5 40170))))

theorem table_eq (w n : ℕ) (hn : n ≤ 40170) :
    table n (c0 w) (c1 w) (c2 w) (c3 w) (c4 w) (c5 w) = vector n (eval w) := by
  obtain ⟨u0,u1,u2,u3,u4,u5⟩ := moments 40170
  unfold table
  rw [u0,u1,u2,u3,u4,u5,trim hn (by decide : 0 ≤ 5),trim hn (by decide : 1 ≤ 5),
    trim hn (by decide : 2 ≤ 5),trim hn (by decide : 3 ≤ 5),
    trim hn (by decide : 4 ≤ 5),trim hn (by decide : 5 ≤ 5)]
  change c0 w * moment n 0 + c1 w * moment n 1 + (c2 w * moment n 2 + c3 w * moment n 3) +
    (c4 w * moment n 4 + c5 w * moment n 5) = _
  simp only [moment,vector,mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold eval
  ring

end FifthGaps

namespace FifthGaps

def cutoff (w : ℕ) := Nat.add (Nat.div (Nat.mul 3 Q) w) 1

def entry (i : ℕ) := Nat.add (Nat.mul 192 i) 96

/-- The carry into bit 96 records a residue at least as large as
cutoff. Retain precisely those positions which did not carry. -/
def flags (w : ℕ) :=
  let n := Nat.mul 2 w
  let u := clip n (series 40170)
  let mark := Nat.mul Q u
  let v := table n (c0 w) (c1 w) (c2 w) (c3 w) (c4 w) (c5 w)
  let low := Nat.land v (Nat.mul (Nat.sub Q 1) u)
  let sum := Nat.add low (Nat.mul (Nat.sub Q (cutoff w)) u)
  Nat.xor mark (Nat.land mark sum)

variable {w i : ℕ}

theorem flag_formula (hw : 42 ≤ w) (uw : w ≤ 20085) :
    flags w =
      let mark := vector (2*w) (fun _ => Q)
      let data := vector (2*w) (fun t => eval w t % Q + (Q-cutoff w))
      mark ^^^ (mark &&& data) := by
  have hn : 2*w ≤ 40170 := by omega
  have bit : ∀ i < 2*w, eval w (i+1) < B := fun _ hi => fits hw uw hi
  have ones : clip (2*w) (series 40170) = series (2*w) := by
    rw [(moments 40170).1, (moments (2*w)).1, trim hn (by decide : 0 ≤ 5)]
  change
    let u := clip (2*w) (series 40170)
    let mark := Q*u
    let v := table (2*w) (c0 w) (c1 w) (c2 w) (c3 w) (c4 w) (c5 w)
    mark ^^^ (mark &&& ((v &&& ((Q-1)*u)) + (Q-cutoff w)*u)) = _
  dsimp only
  rw [ones, table_eq _ _ hn, vector_low _ bit, vector_const, vector_const, vector_plus]

theorem flagged (hw : 42 ≤ w) (uw : w ≤ 20085) (hi : i < 2*w)
    (low : eval w (i+1) % Q ≤ 3*Q/w) : (flags w).testBit (entry i) = true := by
  have hq : Q < B := by decide
  have h2 : 2*Q < B := by decide
  have mask : ∀ _i < 2*w, Q < B := fun _ _ => hq
  have lim : cutoff w ≤ Q := by
    change 3*Q/w+1 ≤ Q
    have h : 3*Q/w < Q := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < w)).mpr
      have hh := Nat.mul_le_mul_left Q hw
      have := Qpos
      omega
    omega
  have vr : ∀ k < 2*w, eval w (k+1) % Q + (Q-cutoff w) < B := by
    intro k _
    have := Nat.mod_lt (eval w (k+1)) Qpos
    omega
  have near : eval w (i+1) % Q + (Q-cutoff w) < 2^96 := by
    change eval w (i+1) % Q + (Q-cutoff w) < Q
    have : cutoff w = 3*Q/w+1 := rfl
    omega
  have high : Q.testBit 96 = true := by decide
  change (flags w).testBit (192*i+96) = true
  rw [flag_formula hw uw]
  dsimp only
  rw [Nat.testBit_xor, Nat.testBit_and,
    field (f := fun _ => Q) mask _ _ (by decide : 96 < 192),
    field (f := fun t => eval w t % Q + (Q-cutoff w)) vr _ _ (by decide : 96 < 192),
    if_pos hi, if_pos hi, high, Nat.testBit_lt_two_pow near]
  rfl

end FifthGaps


namespace FifthGaps

/-- At the proposed minimizer equality is allowed. The first and last
bands extend beyond the cutoffs and impose no condition there. -/
def demand (x : ℕ) : ℕ :=
  if 201723352 < x ∧ x ≤ 403446704 then
    if x = 303882828 then 15486710343743 else 15486710343744
  else 0

/-- A rounded value suggests a square root. The check itself uses the
two exact integer inequalities that certify a lower bound on the gap. -/
def point (w t : ℕ) : Bool :=
  let x := Nat.add (Nat.mul w w) t
  let n := Nat.pow x 5
  let q := Nat.sub (Nat.shiftRight (eval w t) 96) (Nat.pow t 4)
  let r := bif Nat.ble (Nat.mul q q) n then q else Nat.sub q 1
  Nat.ble (Nat.add n 1) (Nat.mul (Nat.add r 1) (Nat.add r 1)) &&
    Nat.ble (demand x) (Nat.sub n (Nat.mul r r))


theorem point_ok {w t : ℕ} (h : point w t = true) :
    demand (w^2+t) ≤ (w^2+t)^5 - (Nat.sqrt ((w^2+t)^5))^2 := by
  let x := w*w+t
  let n := x^5
  let q := Nat.shiftRight (eval w t) 96 - t^4
  let r := bif Nat.ble (q*q) n then q else q-1
  unfold point at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  rw [pow_two]
  change n+1 ≤ (r+1)*(r+1) ∧ demand x ≤ n-r*r at h
  have hi : n+1 ≤ (r+1)^2 := by rw [sq]; exact h.1
  have hr : demand x ≤ n-r^2 := by rw [sq]; exact h.2
  have le : Nat.sqrt n ≤ r := by
    by_contra! e
    have h' := Nat.pow_le_pow_left (show r+1 ≤ Nat.sqrt n from e) 2
    have h'' : (Nat.sqrt n)^2 ≤ n := by simpa only [sq] using Nat.sqrt_le n
    omega

  exact hr.trans (Nat.sub_le_sub_left (Nat.pow_le_pow_left le 2) _)

/-- A nonzero mask suggests a field to check. For a singleton bit
at 192i+96, reducing modulo (2^24-1)² recovers its index by the
binomial formula. Soundness is independent of the suggestion. -/
def guess (z : ℕ) :=
  let v := Nat.sub z (Nat.land z (Nat.sub z 1))
  Nat.div (Nat.mod v 281474943156225) 134217720

def clear (z j : ℕ) := Nat.xor z (Nat.shiftLeft 1 (entry j))

def scan (w : ℕ) : ℕ → ℕ → Bool
  | 0, z => Nat.beq z 0
  | k+1, z =>
    Nat.beq z 0 ||
    (point w (Nat.add (guess z) 1) && scan w k (clear z (guess z)))

theorem other {z j i : ℕ} (ne : j ≠ i) (h : z.testBit (entry i) = true) :
    (clear z j).testBit (entry i) = true := by
  have neq : entry j ≠ entry i := by
    change 192*j+96 ≠ 192*i+96
    omega
  change (z ^^^ (1 <<< entry j)).testBit (entry i) = true
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_xor, h, Nat.testBit_two_pow_of_ne neq]
  rfl

theorem scan_ok {w i z k : ℕ} (h : scan w k z = true) (hz : z.testBit (entry i) = true) :
    point w (i+1) = true := by
  induction k generalizing z with
  | zero =>
    have he : z = 0 := Nat.eq_of_beq_eq_true h
    simp [he] at hz
  | succ k ih =>
    rw [scan, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h|⟨test,rest⟩
    · have he := Nat.eq_of_beq_eq_true h
      simp [he] at hz
    by_cases e : guess z = i
    · rw [← e]; exact test
    exact ih rest (other e hz)

def check (w : ℕ) := scan w 48 (flags w)

end FifthGaps

namespace FifthGaps



theorem band {w x : ℕ} (fine : check w = true)
    (hw : 14202 ≤ w) (uw : w ≤ 20085) (low : w^2 < x) (high : x < (w+1)^2) :
    demand x ≤ x^5 - (Nat.sqrt (x^5))^2 := by
  have ht : x ≤ w^2 + 2*w := by nlinarith
  obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le low.le
  subst x
  have le : t ≤ 2*w := by omega
  have bound : demand (w^2+t) ≤ w^4 := by
    apply le_trans _ (Nat.pow_le_pow_left hw 4)
    unfold demand
    split_ifs <;> decide
  by_contra! small
  have hw' : 42 ≤ w := by omega
  have near := necessary hw' uw le (small.trans_le bound)
  cases t with
  | zero => omega
  | succ i =>
    have hit := flagged hw' uw (show i < 2*w by omega) near
    exact small.not_ge (point_ok (scan_ok fine hit))

def batch : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, w => check w && batch k (Nat.add w 1)

theorem batch_ok {k w r : ℕ} (h : batch k w = true) (hr : w ≤ r) (hu : r < w+k) :
    check r = true := by
  induction k generalizing w with
  | zero => omega
  | succ k ih =>
    rw [batch, Bool.and_eq_true] at h
    by_cases t : w = r
    · rw [← t]; exact h.1
    exact ih h.2 (by change w+1 ≤ r; omega) (by change r < w+1+k; omega)

def Checked (u v : ℕ) := ∀ w : ℕ, u ≤ w → w < v → check w = true

theorem concat {u v t : ℕ} (h : Checked u v) (k : Checked v t) : Checked u t := by
  intro w h1 h2
  exact if hv : w < v then h w h1 hv else k w (by omega) h2

theorem packaged {u k : ℕ} (h : batch k u = true) : Checked u (u+k) :=
  fun _ h1 h2 => batch_ok h h1 h2


theorem result (verified : Checked 14202 20086) (x : ℕ)
    (hx : 201723352 < x) (hu : x ≤ 403446704) (hns : ¬ IsSquare x) :
    demand x ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2 := by
  let w := Nat.sqrt x
  have hw : 14202 ≤ w := by
    apply Nat.le_sqrt.mpr
    omega
  have uw : w < 20086 := by
    by_contra! h
    have := Nat.le_sqrt.mp h
    omega
  have low : w^2 < x := by
    have he : w^2 ≤ x := by simpa only [sq] using Nat.sqrt_le x
    exact lt_of_le_of_ne he (fun h => hns ⟨w, by rw [← h, sq]⟩)
  have high : x < (w+1)^2 := by simpa only [sq] using Nat.lt_succ_sqrt x
  exact band (verified w hw uw) hw (by omega) low high

theorem witness :
    ¬ IsSquare (303882828 : ℕ) ∧
    303882828 ^ 5 - (Nat.sqrt (303882828 ^ 5)) ^ 2 = 15486710343743 := by
  constructor
  · rintro ⟨r, hr⟩
    by_cases h : r ≤ 17432
    · nlinarith
    · nlinarith
  · decide +kernel

theorem optimal (verified : Checked 14202 20086) (x : ℕ)
    (hx : 201723352 < x) (hu : x ≤ 403446704) (hns : ¬ IsSquare x) :
    15486710343743 ≤ x^5 - (Nat.sqrt (x^5))^2 ∧
    (x^5 - (Nat.sqrt (x^5))^2 = 15486710343743 ↔ x = 303882828) := by
  have h := result verified x hx hu hns
  rw [demand, if_pos ⟨hx,hu⟩] at h
  by_cases e : x = 303882828
  · subst x; rw [witness.2]; simp
  · rw [if_neg e] at h
    omega

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14202_14224 : Checked 14202 14224 :=
  packaged (u := 14202) (k := 22) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14224_14247 : Checked 14224 14247 :=
  packaged (u := 14224) (k := 23) (by decide +kernel)

theorem run14202_14247 : Checked 14202 14247 := concat run14202_14224 run14224_14247

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14247_14270 : Checked 14247 14270 :=
  packaged (u := 14247) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14270_14293 : Checked 14270 14293 :=
  packaged (u := 14270) (k := 23) (by decide +kernel)

theorem run14247_14293 : Checked 14247 14293 := concat run14247_14270 run14270_14293

theorem run14202_14293 : Checked 14202 14293 := concat run14202_14247 run14247_14293

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14293_14316 : Checked 14293 14316 :=
  packaged (u := 14293) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14316_14339 : Checked 14316 14339 :=
  packaged (u := 14316) (k := 23) (by decide +kernel)

theorem run14293_14339 : Checked 14293 14339 := concat run14293_14316 run14316_14339

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14339_14362 : Checked 14339 14362 :=
  packaged (u := 14339) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14362_14385 : Checked 14362 14385 :=
  packaged (u := 14362) (k := 23) (by decide +kernel)

theorem run14339_14385 : Checked 14339 14385 := concat run14339_14362 run14362_14385

theorem run14293_14385 : Checked 14293 14385 := concat run14293_14339 run14339_14385

theorem run14202_14385 : Checked 14202 14385 := concat run14202_14293 run14293_14385

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14385_14408 : Checked 14385 14408 :=
  packaged (u := 14385) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14408_14431 : Checked 14408 14431 :=
  packaged (u := 14408) (k := 23) (by decide +kernel)

theorem run14385_14431 : Checked 14385 14431 := concat run14385_14408 run14408_14431

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14431_14454 : Checked 14431 14454 :=
  packaged (u := 14431) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14454_14477 : Checked 14454 14477 :=
  packaged (u := 14454) (k := 23) (by decide +kernel)

theorem run14431_14477 : Checked 14431 14477 := concat run14431_14454 run14454_14477

theorem run14385_14477 : Checked 14385 14477 := concat run14385_14431 run14431_14477

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14477_14500 : Checked 14477 14500 :=
  packaged (u := 14477) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14500_14523 : Checked 14500 14523 :=
  packaged (u := 14500) (k := 23) (by decide +kernel)

theorem run14477_14523 : Checked 14477 14523 := concat run14477_14500 run14500_14523

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14523_14546 : Checked 14523 14546 :=
  packaged (u := 14523) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14546_14569 : Checked 14546 14569 :=
  packaged (u := 14546) (k := 23) (by decide +kernel)

theorem run14523_14569 : Checked 14523 14569 := concat run14523_14546 run14546_14569

theorem run14477_14569 : Checked 14477 14569 := concat run14477_14523 run14523_14569

theorem run14385_14569 : Checked 14385 14569 := concat run14385_14477 run14477_14569

theorem run14202_14569 : Checked 14202 14569 := concat run14202_14385 run14385_14569

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14569_14592 : Checked 14569 14592 :=
  packaged (u := 14569) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14592_14615 : Checked 14592 14615 :=
  packaged (u := 14592) (k := 23) (by decide +kernel)

theorem run14569_14615 : Checked 14569 14615 := concat run14569_14592 run14592_14615

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14615_14638 : Checked 14615 14638 :=
  packaged (u := 14615) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14638_14661 : Checked 14638 14661 :=
  packaged (u := 14638) (k := 23) (by decide +kernel)

theorem run14615_14661 : Checked 14615 14661 := concat run14615_14638 run14638_14661

theorem run14569_14661 : Checked 14569 14661 := concat run14569_14615 run14615_14661

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14661_14684 : Checked 14661 14684 :=
  packaged (u := 14661) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14684_14707 : Checked 14684 14707 :=
  packaged (u := 14684) (k := 23) (by decide +kernel)

theorem run14661_14707 : Checked 14661 14707 := concat run14661_14684 run14684_14707

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14707_14730 : Checked 14707 14730 :=
  packaged (u := 14707) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14730_14753 : Checked 14730 14753 :=
  packaged (u := 14730) (k := 23) (by decide +kernel)

theorem run14707_14753 : Checked 14707 14753 := concat run14707_14730 run14730_14753

theorem run14661_14753 : Checked 14661 14753 := concat run14661_14707 run14707_14753

theorem run14569_14753 : Checked 14569 14753 := concat run14569_14661 run14661_14753

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14753_14776 : Checked 14753 14776 :=
  packaged (u := 14753) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14776_14799 : Checked 14776 14799 :=
  packaged (u := 14776) (k := 23) (by decide +kernel)

theorem run14753_14799 : Checked 14753 14799 := concat run14753_14776 run14776_14799

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14799_14822 : Checked 14799 14822 :=
  packaged (u := 14799) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14822_14845 : Checked 14822 14845 :=
  packaged (u := 14822) (k := 23) (by decide +kernel)

theorem run14799_14845 : Checked 14799 14845 := concat run14799_14822 run14822_14845

theorem run14753_14845 : Checked 14753 14845 := concat run14753_14799 run14799_14845

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14845_14868 : Checked 14845 14868 :=
  packaged (u := 14845) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14868_14891 : Checked 14868 14891 :=
  packaged (u := 14868) (k := 23) (by decide +kernel)

theorem run14845_14891 : Checked 14845 14891 := concat run14845_14868 run14868_14891

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14891_14914 : Checked 14891 14914 :=
  packaged (u := 14891) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14914_14937 : Checked 14914 14937 :=
  packaged (u := 14914) (k := 23) (by decide +kernel)

theorem run14891_14937 : Checked 14891 14937 := concat run14891_14914 run14914_14937

theorem run14845_14937 : Checked 14845 14937 := concat run14845_14891 run14891_14937

theorem run14753_14937 : Checked 14753 14937 := concat run14753_14845 run14845_14937

theorem run14569_14937 : Checked 14569 14937 := concat run14569_14753 run14753_14937

theorem run14202_14937 : Checked 14202 14937 := concat run14202_14569 run14569_14937

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14937_14960 : Checked 14937 14960 :=
  packaged (u := 14937) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14960_14983 : Checked 14960 14983 :=
  packaged (u := 14960) (k := 23) (by decide +kernel)

theorem run14937_14983 : Checked 14937 14983 := concat run14937_14960 run14960_14983

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14983_15006 : Checked 14983 15006 :=
  packaged (u := 14983) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15006_15029 : Checked 15006 15029 :=
  packaged (u := 15006) (k := 23) (by decide +kernel)

theorem run14983_15029 : Checked 14983 15029 := concat run14983_15006 run15006_15029

theorem run14937_15029 : Checked 14937 15029 := concat run14937_14983 run14983_15029

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15029_15052 : Checked 15029 15052 :=
  packaged (u := 15029) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15052_15075 : Checked 15052 15075 :=
  packaged (u := 15052) (k := 23) (by decide +kernel)

theorem run15029_15075 : Checked 15029 15075 := concat run15029_15052 run15052_15075

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15075_15098 : Checked 15075 15098 :=
  packaged (u := 15075) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15098_15121 : Checked 15098 15121 :=
  packaged (u := 15098) (k := 23) (by decide +kernel)

theorem run15075_15121 : Checked 15075 15121 := concat run15075_15098 run15098_15121

theorem run15029_15121 : Checked 15029 15121 := concat run15029_15075 run15075_15121

theorem run14937_15121 : Checked 14937 15121 := concat run14937_15029 run15029_15121

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15121_15144 : Checked 15121 15144 :=
  packaged (u := 15121) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15144_15167 : Checked 15144 15167 :=
  packaged (u := 15144) (k := 23) (by decide +kernel)

theorem run15121_15167 : Checked 15121 15167 := concat run15121_15144 run15144_15167

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15167_15190 : Checked 15167 15190 :=
  packaged (u := 15167) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15190_15213 : Checked 15190 15213 :=
  packaged (u := 15190) (k := 23) (by decide +kernel)

theorem run15167_15213 : Checked 15167 15213 := concat run15167_15190 run15190_15213

theorem run15121_15213 : Checked 15121 15213 := concat run15121_15167 run15167_15213

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15213_15236 : Checked 15213 15236 :=
  packaged (u := 15213) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15236_15259 : Checked 15236 15259 :=
  packaged (u := 15236) (k := 23) (by decide +kernel)

theorem run15213_15259 : Checked 15213 15259 := concat run15213_15236 run15236_15259

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15259_15282 : Checked 15259 15282 :=
  packaged (u := 15259) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15282_15305 : Checked 15282 15305 :=
  packaged (u := 15282) (k := 23) (by decide +kernel)

theorem run15259_15305 : Checked 15259 15305 := concat run15259_15282 run15282_15305

theorem run15213_15305 : Checked 15213 15305 := concat run15213_15259 run15259_15305

theorem run15121_15305 : Checked 15121 15305 := concat run15121_15213 run15213_15305

theorem run14937_15305 : Checked 14937 15305 := concat run14937_15121 run15121_15305

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15305_15328 : Checked 15305 15328 :=
  packaged (u := 15305) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15328_15351 : Checked 15328 15351 :=
  packaged (u := 15328) (k := 23) (by decide +kernel)

theorem run15305_15351 : Checked 15305 15351 := concat run15305_15328 run15328_15351

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15351_15374 : Checked 15351 15374 :=
  packaged (u := 15351) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15374_15397 : Checked 15374 15397 :=
  packaged (u := 15374) (k := 23) (by decide +kernel)

theorem run15351_15397 : Checked 15351 15397 := concat run15351_15374 run15374_15397

theorem run15305_15397 : Checked 15305 15397 := concat run15305_15351 run15351_15397

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15397_15420 : Checked 15397 15420 :=
  packaged (u := 15397) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15420_15443 : Checked 15420 15443 :=
  packaged (u := 15420) (k := 23) (by decide +kernel)

theorem run15397_15443 : Checked 15397 15443 := concat run15397_15420 run15420_15443

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15443_15466 : Checked 15443 15466 :=
  packaged (u := 15443) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15466_15489 : Checked 15466 15489 :=
  packaged (u := 15466) (k := 23) (by decide +kernel)

theorem run15443_15489 : Checked 15443 15489 := concat run15443_15466 run15466_15489

theorem run15397_15489 : Checked 15397 15489 := concat run15397_15443 run15443_15489

theorem run15305_15489 : Checked 15305 15489 := concat run15305_15397 run15397_15489

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15489_15512 : Checked 15489 15512 :=
  packaged (u := 15489) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15512_15535 : Checked 15512 15535 :=
  packaged (u := 15512) (k := 23) (by decide +kernel)

theorem run15489_15535 : Checked 15489 15535 := concat run15489_15512 run15512_15535

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15535_15558 : Checked 15535 15558 :=
  packaged (u := 15535) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15558_15581 : Checked 15558 15581 :=
  packaged (u := 15558) (k := 23) (by decide +kernel)

theorem run15535_15581 : Checked 15535 15581 := concat run15535_15558 run15558_15581

theorem run15489_15581 : Checked 15489 15581 := concat run15489_15535 run15535_15581

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15581_15604 : Checked 15581 15604 :=
  packaged (u := 15581) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15604_15627 : Checked 15604 15627 :=
  packaged (u := 15604) (k := 23) (by decide +kernel)

theorem run15581_15627 : Checked 15581 15627 := concat run15581_15604 run15604_15627

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15627_15650 : Checked 15627 15650 :=
  packaged (u := 15627) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15650_15673 : Checked 15650 15673 :=
  packaged (u := 15650) (k := 23) (by decide +kernel)

theorem run15627_15673 : Checked 15627 15673 := concat run15627_15650 run15650_15673

theorem run15581_15673 : Checked 15581 15673 := concat run15581_15627 run15627_15673

theorem run15489_15673 : Checked 15489 15673 := concat run15489_15581 run15581_15673

theorem run15305_15673 : Checked 15305 15673 := concat run15305_15489 run15489_15673

theorem run14937_15673 : Checked 14937 15673 := concat run14937_15305 run15305_15673

theorem run14202_15673 : Checked 14202 15673 := concat run14202_14937 run14937_15673

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15673_15695 : Checked 15673 15695 :=
  packaged (u := 15673) (k := 22) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15695_15718 : Checked 15695 15718 :=
  packaged (u := 15695) (k := 23) (by decide +kernel)

theorem run15673_15718 : Checked 15673 15718 := concat run15673_15695 run15695_15718

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15718_15741 : Checked 15718 15741 :=
  packaged (u := 15718) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15741_15764 : Checked 15741 15764 :=
  packaged (u := 15741) (k := 23) (by decide +kernel)

theorem run15718_15764 : Checked 15718 15764 := concat run15718_15741 run15741_15764

theorem run15673_15764 : Checked 15673 15764 := concat run15673_15718 run15718_15764

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15764_15787 : Checked 15764 15787 :=
  packaged (u := 15764) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15787_15810 : Checked 15787 15810 :=
  packaged (u := 15787) (k := 23) (by decide +kernel)

theorem run15764_15810 : Checked 15764 15810 := concat run15764_15787 run15787_15810

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15810_15833 : Checked 15810 15833 :=
  packaged (u := 15810) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15833_15856 : Checked 15833 15856 :=
  packaged (u := 15833) (k := 23) (by decide +kernel)

theorem run15810_15856 : Checked 15810 15856 := concat run15810_15833 run15833_15856

theorem run15764_15856 : Checked 15764 15856 := concat run15764_15810 run15810_15856

theorem run15673_15856 : Checked 15673 15856 := concat run15673_15764 run15764_15856

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15856_15879 : Checked 15856 15879 :=
  packaged (u := 15856) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15879_15902 : Checked 15879 15902 :=
  packaged (u := 15879) (k := 23) (by decide +kernel)

theorem run15856_15902 : Checked 15856 15902 := concat run15856_15879 run15879_15902

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15902_15925 : Checked 15902 15925 :=
  packaged (u := 15902) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15925_15948 : Checked 15925 15948 :=
  packaged (u := 15925) (k := 23) (by decide +kernel)

theorem run15902_15948 : Checked 15902 15948 := concat run15902_15925 run15925_15948

theorem run15856_15948 : Checked 15856 15948 := concat run15856_15902 run15902_15948

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15948_15971 : Checked 15948 15971 :=
  packaged (u := 15948) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15971_15994 : Checked 15971 15994 :=
  packaged (u := 15971) (k := 23) (by decide +kernel)

theorem run15948_15994 : Checked 15948 15994 := concat run15948_15971 run15971_15994

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run15994_16017 : Checked 15994 16017 :=
  packaged (u := 15994) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16017_16040 : Checked 16017 16040 :=
  packaged (u := 16017) (k := 23) (by decide +kernel)

theorem run15994_16040 : Checked 15994 16040 := concat run15994_16017 run16017_16040

theorem run15948_16040 : Checked 15948 16040 := concat run15948_15994 run15994_16040

theorem run15856_16040 : Checked 15856 16040 := concat run15856_15948 run15948_16040

theorem run15673_16040 : Checked 15673 16040 := concat run15673_15856 run15856_16040

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16040_16063 : Checked 16040 16063 :=
  packaged (u := 16040) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16063_16086 : Checked 16063 16086 :=
  packaged (u := 16063) (k := 23) (by decide +kernel)

theorem run16040_16086 : Checked 16040 16086 := concat run16040_16063 run16063_16086

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16086_16109 : Checked 16086 16109 :=
  packaged (u := 16086) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16109_16132 : Checked 16109 16132 :=
  packaged (u := 16109) (k := 23) (by decide +kernel)

theorem run16086_16132 : Checked 16086 16132 := concat run16086_16109 run16109_16132

theorem run16040_16132 : Checked 16040 16132 := concat run16040_16086 run16086_16132

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16132_16155 : Checked 16132 16155 :=
  packaged (u := 16132) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16155_16178 : Checked 16155 16178 :=
  packaged (u := 16155) (k := 23) (by decide +kernel)

theorem run16132_16178 : Checked 16132 16178 := concat run16132_16155 run16155_16178

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16178_16201 : Checked 16178 16201 :=
  packaged (u := 16178) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16201_16224 : Checked 16201 16224 :=
  packaged (u := 16201) (k := 23) (by decide +kernel)

theorem run16178_16224 : Checked 16178 16224 := concat run16178_16201 run16201_16224

theorem run16132_16224 : Checked 16132 16224 := concat run16132_16178 run16178_16224

theorem run16040_16224 : Checked 16040 16224 := concat run16040_16132 run16132_16224

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16224_16247 : Checked 16224 16247 :=
  packaged (u := 16224) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16247_16270 : Checked 16247 16270 :=
  packaged (u := 16247) (k := 23) (by decide +kernel)

theorem run16224_16270 : Checked 16224 16270 := concat run16224_16247 run16247_16270

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16270_16293 : Checked 16270 16293 :=
  packaged (u := 16270) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16293_16316 : Checked 16293 16316 :=
  packaged (u := 16293) (k := 23) (by decide +kernel)

theorem run16270_16316 : Checked 16270 16316 := concat run16270_16293 run16293_16316

theorem run16224_16316 : Checked 16224 16316 := concat run16224_16270 run16270_16316

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16316_16339 : Checked 16316 16339 :=
  packaged (u := 16316) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16339_16362 : Checked 16339 16362 :=
  packaged (u := 16339) (k := 23) (by decide +kernel)

theorem run16316_16362 : Checked 16316 16362 := concat run16316_16339 run16339_16362

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16362_16385 : Checked 16362 16385 :=
  packaged (u := 16362) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16385_16408 : Checked 16385 16408 :=
  packaged (u := 16385) (k := 23) (by decide +kernel)

theorem run16362_16408 : Checked 16362 16408 := concat run16362_16385 run16385_16408

theorem run16316_16408 : Checked 16316 16408 := concat run16316_16362 run16362_16408

theorem run16224_16408 : Checked 16224 16408 := concat run16224_16316 run16316_16408

theorem run16040_16408 : Checked 16040 16408 := concat run16040_16224 run16224_16408

theorem run15673_16408 : Checked 15673 16408 := concat run15673_16040 run16040_16408

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16408_16431 : Checked 16408 16431 :=
  packaged (u := 16408) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16431_16454 : Checked 16431 16454 :=
  packaged (u := 16431) (k := 23) (by decide +kernel)

theorem run16408_16454 : Checked 16408 16454 := concat run16408_16431 run16431_16454

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16454_16477 : Checked 16454 16477 :=
  packaged (u := 16454) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16477_16500 : Checked 16477 16500 :=
  packaged (u := 16477) (k := 23) (by decide +kernel)

theorem run16454_16500 : Checked 16454 16500 := concat run16454_16477 run16477_16500

theorem run16408_16500 : Checked 16408 16500 := concat run16408_16454 run16454_16500

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16500_16523 : Checked 16500 16523 :=
  packaged (u := 16500) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16523_16546 : Checked 16523 16546 :=
  packaged (u := 16523) (k := 23) (by decide +kernel)

theorem run16500_16546 : Checked 16500 16546 := concat run16500_16523 run16523_16546

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16546_16569 : Checked 16546 16569 :=
  packaged (u := 16546) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16569_16592 : Checked 16569 16592 :=
  packaged (u := 16569) (k := 23) (by decide +kernel)

theorem run16546_16592 : Checked 16546 16592 := concat run16546_16569 run16569_16592

theorem run16500_16592 : Checked 16500 16592 := concat run16500_16546 run16546_16592

theorem run16408_16592 : Checked 16408 16592 := concat run16408_16500 run16500_16592

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16592_16615 : Checked 16592 16615 :=
  packaged (u := 16592) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16615_16638 : Checked 16615 16638 :=
  packaged (u := 16615) (k := 23) (by decide +kernel)

theorem run16592_16638 : Checked 16592 16638 := concat run16592_16615 run16615_16638

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16638_16661 : Checked 16638 16661 :=
  packaged (u := 16638) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16661_16684 : Checked 16661 16684 :=
  packaged (u := 16661) (k := 23) (by decide +kernel)

theorem run16638_16684 : Checked 16638 16684 := concat run16638_16661 run16661_16684

theorem run16592_16684 : Checked 16592 16684 := concat run16592_16638 run16638_16684

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16684_16707 : Checked 16684 16707 :=
  packaged (u := 16684) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16707_16730 : Checked 16707 16730 :=
  packaged (u := 16707) (k := 23) (by decide +kernel)

theorem run16684_16730 : Checked 16684 16730 := concat run16684_16707 run16707_16730

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16730_16753 : Checked 16730 16753 :=
  packaged (u := 16730) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16753_16776 : Checked 16753 16776 :=
  packaged (u := 16753) (k := 23) (by decide +kernel)

theorem run16730_16776 : Checked 16730 16776 := concat run16730_16753 run16753_16776

theorem run16684_16776 : Checked 16684 16776 := concat run16684_16730 run16730_16776

theorem run16592_16776 : Checked 16592 16776 := concat run16592_16684 run16684_16776

theorem run16408_16776 : Checked 16408 16776 := concat run16408_16592 run16592_16776

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16776_16799 : Checked 16776 16799 :=
  packaged (u := 16776) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16799_16822 : Checked 16799 16822 :=
  packaged (u := 16799) (k := 23) (by decide +kernel)

theorem run16776_16822 : Checked 16776 16822 := concat run16776_16799 run16799_16822

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16822_16845 : Checked 16822 16845 :=
  packaged (u := 16822) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16845_16868 : Checked 16845 16868 :=
  packaged (u := 16845) (k := 23) (by decide +kernel)

theorem run16822_16868 : Checked 16822 16868 := concat run16822_16845 run16845_16868

theorem run16776_16868 : Checked 16776 16868 := concat run16776_16822 run16822_16868

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16868_16891 : Checked 16868 16891 :=
  packaged (u := 16868) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16891_16914 : Checked 16891 16914 :=
  packaged (u := 16891) (k := 23) (by decide +kernel)

theorem run16868_16914 : Checked 16868 16914 := concat run16868_16891 run16891_16914

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16914_16937 : Checked 16914 16937 :=
  packaged (u := 16914) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16937_16960 : Checked 16937 16960 :=
  packaged (u := 16937) (k := 23) (by decide +kernel)

theorem run16914_16960 : Checked 16914 16960 := concat run16914_16937 run16937_16960

theorem run16868_16960 : Checked 16868 16960 := concat run16868_16914 run16914_16960

theorem run16776_16960 : Checked 16776 16960 := concat run16776_16868 run16868_16960

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16960_16983 : Checked 16960 16983 :=
  packaged (u := 16960) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run16983_17006 : Checked 16983 17006 :=
  packaged (u := 16983) (k := 23) (by decide +kernel)

theorem run16960_17006 : Checked 16960 17006 := concat run16960_16983 run16983_17006

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17006_17029 : Checked 17006 17029 :=
  packaged (u := 17006) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17029_17052 : Checked 17029 17052 :=
  packaged (u := 17029) (k := 23) (by decide +kernel)

theorem run17006_17052 : Checked 17006 17052 := concat run17006_17029 run17029_17052

theorem run16960_17052 : Checked 16960 17052 := concat run16960_17006 run17006_17052

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17052_17075 : Checked 17052 17075 :=
  packaged (u := 17052) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17075_17098 : Checked 17075 17098 :=
  packaged (u := 17075) (k := 23) (by decide +kernel)

theorem run17052_17098 : Checked 17052 17098 := concat run17052_17075 run17075_17098

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17098_17121 : Checked 17098 17121 :=
  packaged (u := 17098) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17121_17144 : Checked 17121 17144 :=
  packaged (u := 17121) (k := 23) (by decide +kernel)

theorem run17098_17144 : Checked 17098 17144 := concat run17098_17121 run17121_17144

theorem run17052_17144 : Checked 17052 17144 := concat run17052_17098 run17098_17144

theorem run16960_17144 : Checked 16960 17144 := concat run16960_17052 run17052_17144

theorem run16776_17144 : Checked 16776 17144 := concat run16776_16960 run16960_17144

theorem run16408_17144 : Checked 16408 17144 := concat run16408_16776 run16776_17144

theorem run15673_17144 : Checked 15673 17144 := concat run15673_16408 run16408_17144

theorem run14202_17144 : Checked 14202 17144 := concat run14202_15673 run15673_17144

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17144_17166 : Checked 17144 17166 :=
  packaged (u := 17144) (k := 22) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17166_17189 : Checked 17166 17189 :=
  packaged (u := 17166) (k := 23) (by decide +kernel)

theorem run17144_17189 : Checked 17144 17189 := concat run17144_17166 run17166_17189

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17189_17212 : Checked 17189 17212 :=
  packaged (u := 17189) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17212_17235 : Checked 17212 17235 :=
  packaged (u := 17212) (k := 23) (by decide +kernel)

theorem run17189_17235 : Checked 17189 17235 := concat run17189_17212 run17212_17235

theorem run17144_17235 : Checked 17144 17235 := concat run17144_17189 run17189_17235

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17235_17258 : Checked 17235 17258 :=
  packaged (u := 17235) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17258_17281 : Checked 17258 17281 :=
  packaged (u := 17258) (k := 23) (by decide +kernel)

theorem run17235_17281 : Checked 17235 17281 := concat run17235_17258 run17258_17281

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17281_17304 : Checked 17281 17304 :=
  packaged (u := 17281) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17304_17327 : Checked 17304 17327 :=
  packaged (u := 17304) (k := 23) (by decide +kernel)

theorem run17281_17327 : Checked 17281 17327 := concat run17281_17304 run17304_17327

theorem run17235_17327 : Checked 17235 17327 := concat run17235_17281 run17281_17327

theorem run17144_17327 : Checked 17144 17327 := concat run17144_17235 run17235_17327

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17327_17350 : Checked 17327 17350 :=
  packaged (u := 17327) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17350_17373 : Checked 17350 17373 :=
  packaged (u := 17350) (k := 23) (by decide +kernel)

theorem run17327_17373 : Checked 17327 17373 := concat run17327_17350 run17350_17373

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17373_17396 : Checked 17373 17396 :=
  packaged (u := 17373) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17396_17419 : Checked 17396 17419 :=
  packaged (u := 17396) (k := 23) (by decide +kernel)

theorem run17373_17419 : Checked 17373 17419 := concat run17373_17396 run17396_17419

theorem run17327_17419 : Checked 17327 17419 := concat run17327_17373 run17373_17419

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17419_17442 : Checked 17419 17442 :=
  packaged (u := 17419) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17442_17465 : Checked 17442 17465 :=
  packaged (u := 17442) (k := 23) (by decide +kernel)

theorem run17419_17465 : Checked 17419 17465 := concat run17419_17442 run17442_17465

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17465_17488 : Checked 17465 17488 :=
  packaged (u := 17465) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17488_17511 : Checked 17488 17511 :=
  packaged (u := 17488) (k := 23) (by decide +kernel)

theorem run17465_17511 : Checked 17465 17511 := concat run17465_17488 run17488_17511

theorem run17419_17511 : Checked 17419 17511 := concat run17419_17465 run17465_17511

theorem run17327_17511 : Checked 17327 17511 := concat run17327_17419 run17419_17511

theorem run17144_17511 : Checked 17144 17511 := concat run17144_17327 run17327_17511

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17511_17534 : Checked 17511 17534 :=
  packaged (u := 17511) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17534_17557 : Checked 17534 17557 :=
  packaged (u := 17534) (k := 23) (by decide +kernel)

theorem run17511_17557 : Checked 17511 17557 := concat run17511_17534 run17534_17557

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17557_17580 : Checked 17557 17580 :=
  packaged (u := 17557) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17580_17603 : Checked 17580 17603 :=
  packaged (u := 17580) (k := 23) (by decide +kernel)

theorem run17557_17603 : Checked 17557 17603 := concat run17557_17580 run17580_17603

theorem run17511_17603 : Checked 17511 17603 := concat run17511_17557 run17557_17603

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17603_17626 : Checked 17603 17626 :=
  packaged (u := 17603) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17626_17649 : Checked 17626 17649 :=
  packaged (u := 17626) (k := 23) (by decide +kernel)

theorem run17603_17649 : Checked 17603 17649 := concat run17603_17626 run17626_17649

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17649_17672 : Checked 17649 17672 :=
  packaged (u := 17649) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17672_17695 : Checked 17672 17695 :=
  packaged (u := 17672) (k := 23) (by decide +kernel)

theorem run17649_17695 : Checked 17649 17695 := concat run17649_17672 run17672_17695

theorem run17603_17695 : Checked 17603 17695 := concat run17603_17649 run17649_17695

theorem run17511_17695 : Checked 17511 17695 := concat run17511_17603 run17603_17695

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17695_17718 : Checked 17695 17718 :=
  packaged (u := 17695) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17718_17741 : Checked 17718 17741 :=
  packaged (u := 17718) (k := 23) (by decide +kernel)

theorem run17695_17741 : Checked 17695 17741 := concat run17695_17718 run17718_17741

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17741_17764 : Checked 17741 17764 :=
  packaged (u := 17741) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17764_17787 : Checked 17764 17787 :=
  packaged (u := 17764) (k := 23) (by decide +kernel)

theorem run17741_17787 : Checked 17741 17787 := concat run17741_17764 run17764_17787

theorem run17695_17787 : Checked 17695 17787 := concat run17695_17741 run17741_17787

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17787_17810 : Checked 17787 17810 :=
  packaged (u := 17787) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17810_17833 : Checked 17810 17833 :=
  packaged (u := 17810) (k := 23) (by decide +kernel)

theorem run17787_17833 : Checked 17787 17833 := concat run17787_17810 run17810_17833

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17833_17856 : Checked 17833 17856 :=
  packaged (u := 17833) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17856_17879 : Checked 17856 17879 :=
  packaged (u := 17856) (k := 23) (by decide +kernel)

theorem run17833_17879 : Checked 17833 17879 := concat run17833_17856 run17856_17879

theorem run17787_17879 : Checked 17787 17879 := concat run17787_17833 run17833_17879

theorem run17695_17879 : Checked 17695 17879 := concat run17695_17787 run17787_17879

theorem run17511_17879 : Checked 17511 17879 := concat run17511_17695 run17695_17879

theorem run17144_17879 : Checked 17144 17879 := concat run17144_17511 run17511_17879

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17879_17902 : Checked 17879 17902 :=
  packaged (u := 17879) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17902_17925 : Checked 17902 17925 :=
  packaged (u := 17902) (k := 23) (by decide +kernel)

theorem run17879_17925 : Checked 17879 17925 := concat run17879_17902 run17902_17925

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17925_17948 : Checked 17925 17948 :=
  packaged (u := 17925) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17948_17971 : Checked 17948 17971 :=
  packaged (u := 17948) (k := 23) (by decide +kernel)

theorem run17925_17971 : Checked 17925 17971 := concat run17925_17948 run17948_17971

theorem run17879_17971 : Checked 17879 17971 := concat run17879_17925 run17925_17971

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17971_17994 : Checked 17971 17994 :=
  packaged (u := 17971) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run17994_18017 : Checked 17994 18017 :=
  packaged (u := 17994) (k := 23) (by decide +kernel)

theorem run17971_18017 : Checked 17971 18017 := concat run17971_17994 run17994_18017

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18017_18040 : Checked 18017 18040 :=
  packaged (u := 18017) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18040_18063 : Checked 18040 18063 :=
  packaged (u := 18040) (k := 23) (by decide +kernel)

theorem run18017_18063 : Checked 18017 18063 := concat run18017_18040 run18040_18063

theorem run17971_18063 : Checked 17971 18063 := concat run17971_18017 run18017_18063

theorem run17879_18063 : Checked 17879 18063 := concat run17879_17971 run17971_18063

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18063_18086 : Checked 18063 18086 :=
  packaged (u := 18063) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18086_18109 : Checked 18086 18109 :=
  packaged (u := 18086) (k := 23) (by decide +kernel)

theorem run18063_18109 : Checked 18063 18109 := concat run18063_18086 run18086_18109

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18109_18132 : Checked 18109 18132 :=
  packaged (u := 18109) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18132_18155 : Checked 18132 18155 :=
  packaged (u := 18132) (k := 23) (by decide +kernel)

theorem run18109_18155 : Checked 18109 18155 := concat run18109_18132 run18132_18155

theorem run18063_18155 : Checked 18063 18155 := concat run18063_18109 run18109_18155

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18155_18178 : Checked 18155 18178 :=
  packaged (u := 18155) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18178_18201 : Checked 18178 18201 :=
  packaged (u := 18178) (k := 23) (by decide +kernel)

theorem run18155_18201 : Checked 18155 18201 := concat run18155_18178 run18178_18201

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18201_18224 : Checked 18201 18224 :=
  packaged (u := 18201) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18224_18247 : Checked 18224 18247 :=
  packaged (u := 18224) (k := 23) (by decide +kernel)

theorem run18201_18247 : Checked 18201 18247 := concat run18201_18224 run18224_18247

theorem run18155_18247 : Checked 18155 18247 := concat run18155_18201 run18201_18247

theorem run18063_18247 : Checked 18063 18247 := concat run18063_18155 run18155_18247

theorem run17879_18247 : Checked 17879 18247 := concat run17879_18063 run18063_18247

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18247_18270 : Checked 18247 18270 :=
  packaged (u := 18247) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18270_18293 : Checked 18270 18293 :=
  packaged (u := 18270) (k := 23) (by decide +kernel)

theorem run18247_18293 : Checked 18247 18293 := concat run18247_18270 run18270_18293

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18293_18316 : Checked 18293 18316 :=
  packaged (u := 18293) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18316_18339 : Checked 18316 18339 :=
  packaged (u := 18316) (k := 23) (by decide +kernel)

theorem run18293_18339 : Checked 18293 18339 := concat run18293_18316 run18316_18339

theorem run18247_18339 : Checked 18247 18339 := concat run18247_18293 run18293_18339

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18339_18362 : Checked 18339 18362 :=
  packaged (u := 18339) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18362_18385 : Checked 18362 18385 :=
  packaged (u := 18362) (k := 23) (by decide +kernel)

theorem run18339_18385 : Checked 18339 18385 := concat run18339_18362 run18362_18385

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18385_18408 : Checked 18385 18408 :=
  packaged (u := 18385) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18408_18431 : Checked 18408 18431 :=
  packaged (u := 18408) (k := 23) (by decide +kernel)

theorem run18385_18431 : Checked 18385 18431 := concat run18385_18408 run18408_18431

theorem run18339_18431 : Checked 18339 18431 := concat run18339_18385 run18385_18431

theorem run18247_18431 : Checked 18247 18431 := concat run18247_18339 run18339_18431

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18431_18454 : Checked 18431 18454 :=
  packaged (u := 18431) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18454_18477 : Checked 18454 18477 :=
  packaged (u := 18454) (k := 23) (by decide +kernel)

theorem run18431_18477 : Checked 18431 18477 := concat run18431_18454 run18454_18477

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18477_18500 : Checked 18477 18500 :=
  packaged (u := 18477) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18500_18523 : Checked 18500 18523 :=
  packaged (u := 18500) (k := 23) (by decide +kernel)

theorem run18477_18523 : Checked 18477 18523 := concat run18477_18500 run18500_18523

theorem run18431_18523 : Checked 18431 18523 := concat run18431_18477 run18477_18523

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18523_18546 : Checked 18523 18546 :=
  packaged (u := 18523) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18546_18569 : Checked 18546 18569 :=
  packaged (u := 18546) (k := 23) (by decide +kernel)

theorem run18523_18569 : Checked 18523 18569 := concat run18523_18546 run18546_18569

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18569_18592 : Checked 18569 18592 :=
  packaged (u := 18569) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18592_18615 : Checked 18592 18615 :=
  packaged (u := 18592) (k := 23) (by decide +kernel)

theorem run18569_18615 : Checked 18569 18615 := concat run18569_18592 run18592_18615

theorem run18523_18615 : Checked 18523 18615 := concat run18523_18569 run18569_18615

theorem run18431_18615 : Checked 18431 18615 := concat run18431_18523 run18523_18615

theorem run18247_18615 : Checked 18247 18615 := concat run18247_18431 run18431_18615

theorem run17879_18615 : Checked 17879 18615 := concat run17879_18247 run18247_18615

theorem run17144_18615 : Checked 17144 18615 := concat run17144_17879 run17879_18615

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18615_18637 : Checked 18615 18637 :=
  packaged (u := 18615) (k := 22) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18637_18660 : Checked 18637 18660 :=
  packaged (u := 18637) (k := 23) (by decide +kernel)

theorem run18615_18660 : Checked 18615 18660 := concat run18615_18637 run18637_18660

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18660_18683 : Checked 18660 18683 :=
  packaged (u := 18660) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18683_18706 : Checked 18683 18706 :=
  packaged (u := 18683) (k := 23) (by decide +kernel)

theorem run18660_18706 : Checked 18660 18706 := concat run18660_18683 run18683_18706

theorem run18615_18706 : Checked 18615 18706 := concat run18615_18660 run18660_18706

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18706_18729 : Checked 18706 18729 :=
  packaged (u := 18706) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18729_18752 : Checked 18729 18752 :=
  packaged (u := 18729) (k := 23) (by decide +kernel)

theorem run18706_18752 : Checked 18706 18752 := concat run18706_18729 run18729_18752

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18752_18775 : Checked 18752 18775 :=
  packaged (u := 18752) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18775_18798 : Checked 18775 18798 :=
  packaged (u := 18775) (k := 23) (by decide +kernel)

theorem run18752_18798 : Checked 18752 18798 := concat run18752_18775 run18775_18798

theorem run18706_18798 : Checked 18706 18798 := concat run18706_18752 run18752_18798

theorem run18615_18798 : Checked 18615 18798 := concat run18615_18706 run18706_18798

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18798_18821 : Checked 18798 18821 :=
  packaged (u := 18798) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18821_18844 : Checked 18821 18844 :=
  packaged (u := 18821) (k := 23) (by decide +kernel)

theorem run18798_18844 : Checked 18798 18844 := concat run18798_18821 run18821_18844

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18844_18867 : Checked 18844 18867 :=
  packaged (u := 18844) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18867_18890 : Checked 18867 18890 :=
  packaged (u := 18867) (k := 23) (by decide +kernel)

theorem run18844_18890 : Checked 18844 18890 := concat run18844_18867 run18867_18890

theorem run18798_18890 : Checked 18798 18890 := concat run18798_18844 run18844_18890

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18890_18913 : Checked 18890 18913 :=
  packaged (u := 18890) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18913_18936 : Checked 18913 18936 :=
  packaged (u := 18913) (k := 23) (by decide +kernel)

theorem run18890_18936 : Checked 18890 18936 := concat run18890_18913 run18913_18936

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18936_18959 : Checked 18936 18959 :=
  packaged (u := 18936) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18959_18982 : Checked 18959 18982 :=
  packaged (u := 18959) (k := 23) (by decide +kernel)

theorem run18936_18982 : Checked 18936 18982 := concat run18936_18959 run18959_18982

theorem run18890_18982 : Checked 18890 18982 := concat run18890_18936 run18936_18982

theorem run18798_18982 : Checked 18798 18982 := concat run18798_18890 run18890_18982

theorem run18615_18982 : Checked 18615 18982 := concat run18615_18798 run18798_18982

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run18982_19005 : Checked 18982 19005 :=
  packaged (u := 18982) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19005_19028 : Checked 19005 19028 :=
  packaged (u := 19005) (k := 23) (by decide +kernel)

theorem run18982_19028 : Checked 18982 19028 := concat run18982_19005 run19005_19028

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19028_19051 : Checked 19028 19051 :=
  packaged (u := 19028) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19051_19074 : Checked 19051 19074 :=
  packaged (u := 19051) (k := 23) (by decide +kernel)

theorem run19028_19074 : Checked 19028 19074 := concat run19028_19051 run19051_19074

theorem run18982_19074 : Checked 18982 19074 := concat run18982_19028 run19028_19074

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19074_19097 : Checked 19074 19097 :=
  packaged (u := 19074) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19097_19120 : Checked 19097 19120 :=
  packaged (u := 19097) (k := 23) (by decide +kernel)

theorem run19074_19120 : Checked 19074 19120 := concat run19074_19097 run19097_19120

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19120_19143 : Checked 19120 19143 :=
  packaged (u := 19120) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19143_19166 : Checked 19143 19166 :=
  packaged (u := 19143) (k := 23) (by decide +kernel)

theorem run19120_19166 : Checked 19120 19166 := concat run19120_19143 run19143_19166

theorem run19074_19166 : Checked 19074 19166 := concat run19074_19120 run19120_19166

theorem run18982_19166 : Checked 18982 19166 := concat run18982_19074 run19074_19166

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19166_19189 : Checked 19166 19189 :=
  packaged (u := 19166) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19189_19212 : Checked 19189 19212 :=
  packaged (u := 19189) (k := 23) (by decide +kernel)

theorem run19166_19212 : Checked 19166 19212 := concat run19166_19189 run19189_19212

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19212_19235 : Checked 19212 19235 :=
  packaged (u := 19212) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19235_19258 : Checked 19235 19258 :=
  packaged (u := 19235) (k := 23) (by decide +kernel)

theorem run19212_19258 : Checked 19212 19258 := concat run19212_19235 run19235_19258

theorem run19166_19258 : Checked 19166 19258 := concat run19166_19212 run19212_19258

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19258_19281 : Checked 19258 19281 :=
  packaged (u := 19258) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19281_19304 : Checked 19281 19304 :=
  packaged (u := 19281) (k := 23) (by decide +kernel)

theorem run19258_19304 : Checked 19258 19304 := concat run19258_19281 run19281_19304

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19304_19327 : Checked 19304 19327 :=
  packaged (u := 19304) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19327_19350 : Checked 19327 19350 :=
  packaged (u := 19327) (k := 23) (by decide +kernel)

theorem run19304_19350 : Checked 19304 19350 := concat run19304_19327 run19327_19350

theorem run19258_19350 : Checked 19258 19350 := concat run19258_19304 run19304_19350

theorem run19166_19350 : Checked 19166 19350 := concat run19166_19258 run19258_19350

theorem run18982_19350 : Checked 18982 19350 := concat run18982_19166 run19166_19350

theorem run18615_19350 : Checked 18615 19350 := concat run18615_18982 run18982_19350

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19350_19373 : Checked 19350 19373 :=
  packaged (u := 19350) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19373_19396 : Checked 19373 19396 :=
  packaged (u := 19373) (k := 23) (by decide +kernel)

theorem run19350_19396 : Checked 19350 19396 := concat run19350_19373 run19373_19396

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19396_19419 : Checked 19396 19419 :=
  packaged (u := 19396) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19419_19442 : Checked 19419 19442 :=
  packaged (u := 19419) (k := 23) (by decide +kernel)

theorem run19396_19442 : Checked 19396 19442 := concat run19396_19419 run19419_19442

theorem run19350_19442 : Checked 19350 19442 := concat run19350_19396 run19396_19442

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19442_19465 : Checked 19442 19465 :=
  packaged (u := 19442) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19465_19488 : Checked 19465 19488 :=
  packaged (u := 19465) (k := 23) (by decide +kernel)

theorem run19442_19488 : Checked 19442 19488 := concat run19442_19465 run19465_19488

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19488_19511 : Checked 19488 19511 :=
  packaged (u := 19488) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19511_19534 : Checked 19511 19534 :=
  packaged (u := 19511) (k := 23) (by decide +kernel)

theorem run19488_19534 : Checked 19488 19534 := concat run19488_19511 run19511_19534

theorem run19442_19534 : Checked 19442 19534 := concat run19442_19488 run19488_19534

theorem run19350_19534 : Checked 19350 19534 := concat run19350_19442 run19442_19534

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19534_19557 : Checked 19534 19557 :=
  packaged (u := 19534) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19557_19580 : Checked 19557 19580 :=
  packaged (u := 19557) (k := 23) (by decide +kernel)

theorem run19534_19580 : Checked 19534 19580 := concat run19534_19557 run19557_19580

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19580_19603 : Checked 19580 19603 :=
  packaged (u := 19580) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19603_19626 : Checked 19603 19626 :=
  packaged (u := 19603) (k := 23) (by decide +kernel)

theorem run19580_19626 : Checked 19580 19626 := concat run19580_19603 run19603_19626

theorem run19534_19626 : Checked 19534 19626 := concat run19534_19580 run19580_19626

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19626_19649 : Checked 19626 19649 :=
  packaged (u := 19626) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19649_19672 : Checked 19649 19672 :=
  packaged (u := 19649) (k := 23) (by decide +kernel)

theorem run19626_19672 : Checked 19626 19672 := concat run19626_19649 run19649_19672

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19672_19695 : Checked 19672 19695 :=
  packaged (u := 19672) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19695_19718 : Checked 19695 19718 :=
  packaged (u := 19695) (k := 23) (by decide +kernel)

theorem run19672_19718 : Checked 19672 19718 := concat run19672_19695 run19695_19718

theorem run19626_19718 : Checked 19626 19718 := concat run19626_19672 run19672_19718

theorem run19534_19718 : Checked 19534 19718 := concat run19534_19626 run19626_19718

theorem run19350_19718 : Checked 19350 19718 := concat run19350_19534 run19534_19718

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19718_19741 : Checked 19718 19741 :=
  packaged (u := 19718) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19741_19764 : Checked 19741 19764 :=
  packaged (u := 19741) (k := 23) (by decide +kernel)

theorem run19718_19764 : Checked 19718 19764 := concat run19718_19741 run19741_19764

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19764_19787 : Checked 19764 19787 :=
  packaged (u := 19764) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19787_19810 : Checked 19787 19810 :=
  packaged (u := 19787) (k := 23) (by decide +kernel)

theorem run19764_19810 : Checked 19764 19810 := concat run19764_19787 run19787_19810

theorem run19718_19810 : Checked 19718 19810 := concat run19718_19764 run19764_19810

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19810_19833 : Checked 19810 19833 :=
  packaged (u := 19810) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19833_19856 : Checked 19833 19856 :=
  packaged (u := 19833) (k := 23) (by decide +kernel)

theorem run19810_19856 : Checked 19810 19856 := concat run19810_19833 run19833_19856

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19856_19879 : Checked 19856 19879 :=
  packaged (u := 19856) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19879_19902 : Checked 19879 19902 :=
  packaged (u := 19879) (k := 23) (by decide +kernel)

theorem run19856_19902 : Checked 19856 19902 := concat run19856_19879 run19879_19902

theorem run19810_19902 : Checked 19810 19902 := concat run19810_19856 run19856_19902

theorem run19718_19902 : Checked 19718 19902 := concat run19718_19810 run19810_19902

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19902_19925 : Checked 19902 19925 :=
  packaged (u := 19902) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19925_19948 : Checked 19925 19948 :=
  packaged (u := 19925) (k := 23) (by decide +kernel)

theorem run19902_19948 : Checked 19902 19948 := concat run19902_19925 run19925_19948

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19948_19971 : Checked 19948 19971 :=
  packaged (u := 19948) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19971_19994 : Checked 19971 19994 :=
  packaged (u := 19971) (k := 23) (by decide +kernel)

theorem run19948_19994 : Checked 19948 19994 := concat run19948_19971 run19971_19994

theorem run19902_19994 : Checked 19902 19994 := concat run19902_19948 run19948_19994

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run19994_20017 : Checked 19994 20017 :=
  packaged (u := 19994) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run20017_20040 : Checked 20017 20040 :=
  packaged (u := 20017) (k := 23) (by decide +kernel)

theorem run19994_20040 : Checked 19994 20040 := concat run19994_20017 run20017_20040

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run20040_20063 : Checked 20040 20063 :=
  packaged (u := 20040) (k := 23) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run20063_20086 : Checked 20063 20086 :=
  packaged (u := 20063) (k := 23) (by decide +kernel)

theorem run20040_20086 : Checked 20040 20086 := concat run20040_20063 run20063_20086

theorem run19994_20086 : Checked 19994 20086 := concat run19994_20040 run20040_20086

theorem run19902_20086 : Checked 19902 20086 := concat run19902_19994 run19994_20086

theorem run19718_20086 : Checked 19718 20086 := concat run19718_19902 run19902_20086

theorem run19350_20086 : Checked 19350 20086 := concat run19350_19718 run19718_20086

theorem run18615_20086 : Checked 18615 20086 := concat run18615_19350 run19350_20086

theorem run17144_20086 : Checked 17144 20086 := concat run17144_18615 run18615_20086

theorem run14202_20086 : Checked 14202 20086 := concat run14202_17144 run17144_20086


theorem sharp :
    ∀ x : ℕ, 201723352 < x → x ≤ 403446704 → ¬ IsSquare x →
    15486710343743 ≤ x^5 - (Nat.sqrt (x^5))^2 ∧
      (x^5 - (Nat.sqrt (x^5))^2 = 15486710343743 ↔ x = 303882828) :=
  optimal run14202_20086

end FifthGaps

theorem OMA.solution : OMA.R_oeis_a179406_R1_H2_R1_H2_R1.H1 := by
  intro x hx hu hns
  exact le_trans (by decide : 11189593811932 ≤ 15486710343743)
    (FifthGaps.sharp x hx hu hns).1
