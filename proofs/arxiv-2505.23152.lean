import OMAStatements.S_arxiv_2505_23152
import Mathlib

-- Problem: Provable Benefit of Random Permutations over Uniform Sampling in Stochastic Coordinate Descent
-- Upstream: statements/arxiv-2505.23152.lean
-- Credit: @ywb10150011
/-!
# Random-permutation coordinate descent

Kim, Lee and Yun, arXiv:2505.23152, Conjecture 4.1. All dimensions are included.

For the covariance viewpoint and its realization in Lean see the reduction
by @romechenko and the proof of its first step by @go6602. Here the proof
works on the symmetric tensor space. It needs only an upper Rayleigh bound.
The convergence argument removes negative spectral values by positive
linear combinations of successive terms of the expected energy sequence.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/beb707d228e20b2bdda379c96832fd146e8e1818/reductions/arxiv-2505.23152.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/beb707d228e20b2bdda379c96832fd146e8e1818/proofs/arxiv-2505.23152.R1.H1.lean (via LTS Wiki)

/-!
## Guide to the proof

* Job.rate and Job.conclude assemble the result. Job.orbit identifies the
  covariance after one random sweep. Job.recorded handles independent sweeps.
* For the main range, Job.high_modes uses OrderFlow.perm_bound. The latter
  bounds the permutation average of products of complementary projections.
  Its input Feasible is a static quadratic inequality. Frame.aggregate proves
  it for the projections associated with the unit columns of the square root.
* To obtain the permutation estimate we interpolate the symmetrized products
  by partialMean. Alternating sums over subsets satisfy a differential system
  coupled only across adjacent cardinalities. OrderFlow.actual and chained
  connect this system to the finite hierarchy Stack.
* Time.comparison combines the variational estimate with Net.landing.
  Time.variational tests the even and odd parts under time reversal separately.
  Stack.second controls the response starting at the two-element subsets.
  Time.via_time optimizes the time profile separately for each eigenvalue.
* For the small dimensions outside the main range, a separate one-sweep
  estimate uses Price.law to average a triangular sum over all orders.
* Both polynomial certificates are proved by exact integer computations
  in the kernel, with their interpretations in real arithmetic proved below.
-/

/-! ## Exact coefficient extraction for finite polynomial certificates -/

namespace RPCD.Cert

open Finset

def half (p : ℕ) : ℕ := 2 ^ p
def rad (p : ℕ) : ℕ := 2 ^ (p+1)
def pad (p n : ℕ) : ℕ := half p * ((rad p ^ n - 1) / (rad p - 1))

lemma rad_eq (p : ℕ) : rad p = half p * 2 := pow_succ _ _
lemma half_pos (p : ℕ) : 0 < half p := by unfold half; positivity
lemma pad_eq (p n : ℕ) :
    pad p n = ∑ i ∈ range n, half p * rad p ^ i := by
  have hp := half_pos p
  have hr : 1 < rad p := by rw [rad_eq]; omega
  have h : (∑ i ∈ range n, rad p ^ i) * (rad p - 1) = rad p ^ n - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : 1 ≤ rad p ^ n := Nat.one_le_pow n _ (by omega)
      have h2 : rad p ^ n ≤ rad p ^ n * rad p := Nat.le_mul_of_pos_right _ (by omega)
      rw [sum_range_succ, add_mul, ih, Nat.mul_sub, mul_one, pow_succ]
      omega
  rw [pad, ← h, Nat.mul_div_cancel _ (by omega), mul_sum]

lemma digit {b : ℕ} (hb : 0 < b) (n : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i, f i < b) (k : ℕ) (hk : k < n) :
    (∑ i ∈ range n, f i * b^i) / b^k % b = f k := by
  induction k generalizing n f with
  | zero =>
    obtain _ | n := n
    · omega
    rw [sum_range_succ', add_comm, pow_zero, mul_one, Nat.div_one]
    have e : (∑ i ∈ range n, f (i+1)*b^(i+1)) = b * (∑ i ∈ range n, f (i+1)*b^i) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
  | succ k ih =>
    obtain _ | n := n
    · omega
    rw [sum_range_succ', add_comm, pow_zero, mul_one, pow_succ' b k, ← Nat.div_div_eq_div_mul]
    have e : (∑ i ∈ range n, f (i+1)*b^(i+1)) = b * (∑ i ∈ range n, f (i+1)*b^i) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
    rw [e, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hf 0), zero_add]
    exact ih n (fun i => f (i+1)) (fun i => hf _) (by omega)

lemma digit_bit (p n : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i, f i < rad p) (k : ℕ) (hk : k < n) :
    Nat.testBit (∑ i ∈ range n, f i * rad p^i) (p+(p+1)*k) = true ↔
    half p ≤ f k := by
  rw [← Nat.testBit_div_two_pow, pow_mul, Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_eq, ← Nat.mod_mul_right_div_self]
  change (_ / rad p ^ k % (half p * 2)) / half p = 1 ↔ _
  rw [← rad_eq, digit (by unfold rad; positivity) n f hf k hk]
  have h := hf k
  rw [rad_eq] at h
  constructor
  · intro he
    by_contra! hlt
    rw [Nat.div_eq_of_lt hlt] at he
    contradiction
  · intro he
    exact Nat.div_eq_of_lt_le (by simpa using he) (by simpa [mul_comm] using h)

def high (p n : ℕ) (c : ℤ) : Bool :=
  decide ((((c + ↑(pad p n)).toNat) &&& pad p n) = pad p n)

lemma high_ok {p n : ℕ} (f : ℕ → ℤ) (hf : ∀ i, (f i).natAbs < half p)
    (h : high p n (∑ i ∈ range n, f i * (rad p : ℤ)^i) = true)
    {k : ℕ} (hk : k < n) : 0 ≤ f k := by
  let g (i : ℕ) := (f i + ↑(half p)).toNat
  have hg (i : ℕ) : g i < rad p := by
    have := hf i
    rw [rad_eq]
    unfold g
    omega
  have hcast :
      ((∑ i ∈ range n, f i * (rad p : ℤ)^i) + ↑(pad p n)).toNat =
      ∑ i ∈ range n, g i * rad p ^ i := by
    have he : (∑ i ∈ range n, f i * (rad p : ℤ)^i) + ↑(pad p n) =
        ↑(∑ i ∈ range n, g i * rad p ^ i) := by
      rw [pad_eq, Nat.cast_sum, ← sum_add_distrib, Nat.cast_sum]
      refine sum_congr rfl fun i _ => ?_
      have hh : 0 ≤ f i + ↑(half p) := by have := hf i; omega
      simp only [Nat.cast_mul, Nat.cast_pow, ← add_mul, g, Int.toNat_of_nonneg hh]
    rw [he, Int.toNat_natCast]
  have hpad : Nat.testBit (pad p n) (p+(p+1)*k) = true := by
    have hp := half_pos p
    rw [pad_eq]
    exact (digit_bit p n (fun _ => half p) (fun _ => by rw [rad_eq]; omega) k hk).mpr le_rfl
  rw [high, decide_eq_true_eq, hcast] at h
  have hh := congrArg (fun t => Nat.testBit t (p+(p+1)*k)) h
  simp only [Nat.testBit_and, hpad, Bool.and_true] at hh
  have hgk := (digit_bit p n g hg k hk).mp hh
  have := half_pos p
  unfold g at hgk
  omega

end RPCD.Cert

namespace RPCD.Cert

structure Ix where
  i0 : ℕ
  i1 : ℕ
  i2 : ℕ
  i3 : ℕ
  i4 : ℕ
  i5 : ℕ
  i6 : ℕ
  i7 : ℕ
  deriving DecidableEq

structure Point where
  i0 : ℝ
  i1 : ℝ
  i2 : ℝ
  i3 : ℝ
  i4 : ℝ
  i5 : ℝ
  i6 : ℝ
  i7 : ℝ

def maxD (x y : Ix) : Ix := ⟨max x.i0 y.i0, max x.i1 y.i1, max x.i2 y.i2, max x.i3 y.i3, max x.i4 y.i4, max x.i5 y.i5, max x.i6 y.i6, max x.i7 y.i7⟩
def addD (x y : Ix) : Ix := ⟨x.i0+y.i0, x.i1+y.i1, x.i2+y.i2, x.i3+y.i3, x.i4+y.i4, x.i5+y.i5, x.i6+y.i6, x.i7+y.i7⟩
def origin : Ix := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def Fits (x y : Ix) : Prop := x.i0 ≤ y.i0 ∧ x.i1 ≤ y.i1 ∧ x.i2 ≤ y.i2 ∧ x.i3 ≤ y.i3 ∧ x.i4 ≤ y.i4 ∧ x.i5 ≤ y.i5 ∧ x.i6 ≤ y.i6 ∧ x.i7 ≤ y.i7
def within (x y : Ix) : Bool := (x.i0 ≤ y.i0) && (x.i1 ≤ y.i1) && (x.i2 ≤ y.i2) && (x.i3 ≤ y.i3) && (x.i4 ≤ y.i4) && (x.i5 ≤ y.i5) && (x.i6 ≤ y.i6) && (x.i7 ≤ y.i7)
lemma fits_of {x y : Ix} (h : within x y = true) : Fits x y := by
  simp only [within, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
lemma Fits.trans {a b d : Ix} (ha : Fits a b) (hb : Fits b d) : Fits a d := by
  simp only [Fits] at *
  omega
lemma Fits.self (x : Ix) : Fits x x := by simp [Fits]
lemma fits_left (x y : Ix) : Fits x (maxD x y) := by simp [Fits, maxD]
lemma fits_right (x y : Ix) : Fits y (maxD x y) := by simp [Fits, maxD]
lemma fits_add {a b c d : Ix} (u : Fits a b) (v : Fits c d) : Fits (addD a c) (addD b d) := by
  simp only [Fits, addD] at *
  omega

def ixnum (d x : Ix) : ℕ := x.i0 + (d.i0+1)*(x.i1 + (d.i1+1)*(x.i2 + (d.i2+1)*(x.i3 + (d.i3+1)*(x.i4 + (d.i4+1)*(x.i5 + (d.i5+1)*(x.i6 + (d.i6+1)*(x.i7)))))))
def countD (d : Ix) : ℕ := ixnum d d + 1
def ev (x : Point) (a : Ix) : ℝ := x.i0^a.i0 * x.i1^a.i1 * x.i2^a.i2 * x.i3^a.i3 * x.i4^a.i4 * x.i5^a.i5 * x.i6^a.i6 * x.i7^a.i7
def Pos (x : Point) : Prop := 0 ≤ x.i0 ∧ 0 ≤ x.i1 ∧ 0 ≤ x.i2 ∧ 0 ≤ x.i3 ∧ 0 ≤ x.i4 ∧ 0 ≤ x.i5 ∧ 0 ≤ x.i6 ∧ 0 ≤ x.i7
lemma ixnum_add (d a b : Ix) : ixnum d (addD a b) = ixnum d a + ixnum d b := by
  simp only [ixnum, addD, mul_add]
  ac_rfl

lemma ev_add (x : Point) (a b : Ix) : ev x (addD a b) = ev x a * ev x b := by
  simp only [ev, addD, pow_add]
  ac_rfl

lemma ev_pos (x : Point) (hx : Pos x) (a : Ix) : 0 ≤ ev x a := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  unfold ev
  positivity

lemma ixnum_lt {a d : Ix} (h : Fits a d) : ixnum d a < countD d := by
  apply Nat.lt_succ_of_le
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  unfold ixnum
  refine Nat.add_le_add (by assumption) (Nat.mul_le_mul_left _ ?_)
  refine Nat.add_le_add (by assumption) (Nat.mul_le_mul_left _ ?_)
  refine Nat.add_le_add (by assumption) (Nat.mul_le_mul_left _ ?_)
  refine Nat.add_le_add (by assumption) (Nat.mul_le_mul_left _ ?_)
  refine Nat.add_le_add (by assumption) (Nat.mul_le_mul_left _ ?_)
  refine Nat.add_le_add (by assumption) (Nat.mul_le_mul_left _ ?_)
  refine Nat.add_le_add (by assumption) (Nat.mul_le_mul_left _ ?_)
  exact h7

lemma split_ix {x y m x' y' : ℕ} (hx : x ≤ m) (hy : y ≤ m)
    (h : x + (m+1)*x' = y + (m+1)*y') : x = y ∧ x' = y' := by
  have h1 := congrArg (fun k => k % (m+1)) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hx),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hy)] at h1
  rw [h1] at h
  exact ⟨h1, Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) (Nat.add_left_cancel h)⟩

lemma ixnum_inj {d a b : Ix} (ha : Fits a d) (hb : Fits b d)
    (h : ixnum d a = ixnum d b) : a = b := by
  obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ := ha
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hb
  unfold ixnum at h
  obtain ⟨h0, h⟩ := split_ix ha0 hb0 h
  obtain ⟨h1, h⟩ := split_ix ha1 hb1 h
  obtain ⟨h2, h⟩ := split_ix ha2 hb2 h
  obtain ⟨h3, h⟩ := split_ix ha3 hb3 h
  obtain ⟨h4, h⟩ := split_ix ha4 hb4 h
  obtain ⟨h5, h⟩ := split_ix ha5 hb5 h
  obtain ⟨h6, h⟩ := split_ix ha6 hb6 h
  cases a; cases b; congr

end RPCD.Cert

namespace RPCD.Cert

structure Pack where
  lim : Ix
  wt : ℕ
  bin : ℤ

abbrev Word := Ix × ℤ

def tag (p : ℕ) (d : Ix) (w : Word) : ℤ := w.2 * (rad p : ℤ) ^ ixnum d w.1
def wgt (w : Word) : ℕ := w.2.natAbs
def val (x : Point) (w : Word) : ℝ := w.2 * ev x w.1

def Rel (p : ℕ) (d : Ix) (x : Point) (s : Pack) (r : ℝ) : Prop :=
  ∃ l : List Word,
    (∀ w ∈ l, Fits w.1 s.lim) ∧
    (l.map wgt).sum = s.wt ∧
    (l.map (tag p d)).sum = s.bin ∧
    (l.map (val x)).sum = r

def single (p : ℕ) (d i : Ix) (m : ℤ) : Pack := ⟨i,m.natAbs,tag p d (i,m)⟩
def plus (r s : Pack) : Pack := ⟨maxD r.lim s.lim, r.wt+s.wt, r.bin+s.bin⟩
def times (r s : Pack) : Pack := ⟨addD r.lim s.lim, r.wt*s.wt, r.bin*s.bin⟩

variable {p : ℕ} {d : Ix} {x : Point} {r s : Pack} {a b : ℝ}

lemma rsingle (i : Ix) (m : ℤ) : Rel p d x (single p d i m) (m * ev x i) := by
  exact ⟨[(i,m)], by simp [single, Fits.self], by simp [wgt, single],
    by simp [single], by simp [val]⟩

lemma rnum (m : ℤ) : Rel p d x (single p d origin m) m := by
  simpa only [ev, origin, pow_zero, mul_one] using rsingle (p:=p) (d:=d) (x:=x) origin m

lemma rvar (i : Ix) : Rel p d x (single p d i 1) (ev x i) := by
  simpa only [Int.cast_one, one_mul] using rsingle (p:=p) (d:=d) (x:=x) i 1

lemma Rel.plus (hr : Rel p d x r a) (hs : Rel p d x s b) : Rel p d x (plus r s) (a+b) := by
  obtain ⟨l,hl,lw,lt,lv⟩ := hr
  obtain ⟨u,hu,uw,ut,uv⟩ := hs
  refine ⟨l++u, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rcases List.mem_append.mp hw with h|h
    · exact (hl w h).trans (fits_left _ _)
    · exact (hu w h).trans (fits_right _ _)
  all_goals simp only [List.map_append,List.sum_append,Cert.plus,lw,lt,lv,uw,ut,uv]

def monprod (u v : Word) : Word := (addD u.1 v.1, u.2 * v.2)

lemma dist {S : Type} [Semiring S] (f : Word → S)
    (h : ∀ a b, f (monprod a b) = f a * f b) (l u : List Word) :
    ((l.flatMap fun a => u.map (monprod a)).map f).sum = (l.map f).sum * (u.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons, add_mul, List.map_map]
    congr 1
    simpa only [Function.comp_def,h] using List.sum_map_mul_left u f (f a)

lemma Rel.times (hr : Rel p d x r a) (hs : Rel p d x s b) :
    Rel p d x (times r s) (a*b) := by
  obtain ⟨l,hl,lw,lt,lv⟩ := hr
  obtain ⟨u,hu,uw,ut,uv⟩ := hs
  refine ⟨l.flatMap fun a => u.map (monprod a), ?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hw
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact fits_add (hl a ha) (hu b hb)
  · rw [dist wgt (fun i j => Int.natAbs_mul _ _), lw, uw]; rfl
  · rw [dist (tag p d) (by
      intro i j
      simp only [tag, monprod, ixnum_add, pow_add]
      ring), lt, ut]; rfl
  · rw [dist (val x) (by
      intro i j
      simp only [val, monprod, Int.cast_mul, ev_add]
      ring), lv, uv]

end RPCD.Cert

namespace RPCD.Cert

open Finset

noncomputable def scale (x : Point) (d : Ix) (k : ℕ) : ℝ := by
  classical
  exact if h : ∃ a, Fits a d ∧ ixnum d a = k then ev x h.choose else 0

lemma scale_ok {x : Point} {d a : Ix} (ha : Fits a d) :
    scale x d (ixnum d a) = ev x a := by
  have h : ∃ b, Fits b d ∧ ixnum d b = ixnum d a := ⟨_,ha,rfl⟩
  rw [scale, dif_pos h]
  exact congrArg _ (ixnum_inj h.choose_spec.1 ha h.choose_spec.2)

lemma scale_pos {x : Point} (hx : Pos x) (d : Ix) (i : ℕ) : 0 ≤ scale x d i := by
  unfold scale
  split
  · exact ev_pos _ hx _
  · exact le_rfl

def coeff (d : Ix) (l : List Word) (k : ℕ) : ℤ :=
  (l.map fun v => if ixnum d v.1 = k then v.2 else 0).sum

lemma coeff_le (d : Ix) (l : List Word) (k : ℕ) :
    (coeff d l k).natAbs ≤ (l.map wgt).sum := by
  induction l with
  | nil => simp [coeff]
  | cons a l ih =>
    simp only [coeff,List.map_cons,List.sum_cons] at *
    apply (Int.natAbs_add_le _ _).trans (Nat.add_le_add _ ih)
    unfold wgt
    split <;> simp

lemma group {S : Type} [Ring S] {d : Ix} {l : List Word} (f : ℕ → S)
    (hl : ∀ w ∈ l, Fits w.1 d) :
    (l.map fun w => (w.2 : S) * f (ixnum d w.1)).sum =
    ∑ i ∈ range (countD d), (coeff d l i : S) * f i := by
  induction l with
  | nil => simp [coeff]
  | cons w l ih =>
    have h := hl w (by simp)
    have hw := ixnum_lt h
    have e : ∀ i, coeff d (w::l) i =
        (if ixnum d w.1 = i then w.2 else 0) + coeff d l i := by intro i; simp [coeff]
    rw [List.map_cons,List.sum_cons,ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))]
    simp only [e,Int.cast_add,add_mul,sum_add_distrib]
    congr 1
    rw [sum_eq_single_of_mem _ (mem_range.mpr hw)]
    · simp
    · intro b _ hne
      simp [Ne.symm hne]

def flag (p : ℕ) (d : Ix) (r : Pack) : Bool :=
  within r.lim d && decide (r.wt < half p) && high p (countD d) r.bin

def exactZero (p : ℕ) (d : Ix) (r : Pack) : Bool :=
  within r.lim d && decide (r.wt < half p) && decide (r.bin = 0)

variable {p : ℕ} {d : Ix} {x : Point} {r : Pack} {a : ℝ}

lemma Rel.unroll (hr : Rel p d x r a) (h : within r.lim d = true) :
    ∃ f : ℕ → ℤ, (∀ i, (f i).natAbs ≤ r.wt) ∧
      r.bin = ∑ i ∈ range (countD d), f i * (rad p : ℤ)^i ∧
      a = ∑ i ∈ range (countD d), (f i : ℝ) * scale x d i := by
  obtain ⟨l,hl,lw,lt,lv⟩ := hr
  have hd : ∀ w ∈ l, Fits w.1 d := fun w hw => (hl w hw).trans (fits_of h)
  refine ⟨coeff d l, fun i => lw ▸ coeff_le d l i, ?_, ?_⟩
  · rw [← lt]
    unfold tag
    simpa only [Int.cast_id] using group (fun i => (rad p : ℤ)^i) hd
  rw [← lv, ← group (scale x d) hd]
  exact congrArg _ (List.map_congr_left fun w hw => by rw [scale_ok (hd w hw)]; rfl)

lemma Rel.nonneg (hr : Rel p d x r a) (hx : Pos x) (h : flag p d r = true) :
    0 ≤ a := by
  simp only [flag,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨f,hf,hb,ha⟩ := hr.unroll h.1.1
  have hh := h.2
  rw [hb] at hh
  rw [ha]
  refine sum_nonneg fun i hi => mul_nonneg ?_ (scale_pos hx d i)
  exact_mod_cast (high_ok f (fun i => (hf i).trans_lt h.1.2) hh (mem_range.mp hi))

lemma Rel.zero (hr : Rel p d x r a) (h : exactZero p d r = true) : a = 0 := by
  simp only [exactZero,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨f,hf,hb,ha⟩ := hr.unroll h.1.1
  have hh : high p (countD d) 0 = true := by simp [high]
  have h0 : (∑ i ∈ range (countD d), f i * (rad p : ℤ)^i) = 0 := hb.symm.trans h.2
  rw [ha]
  refine sum_eq_zero fun i hi => ?_
  have hm := mem_range.mp hi
  have h1 := high_ok f (fun i => (hf i).trans_lt h.1.2) (h0.symm ▸ hh) hm
  have h2 := high_ok (p:=p) (fun i => - f i) (fun i => by
    simpa using (hf i).trans_lt h.1.2) (by simpa [neg_mul,sum_neg_distrib,h0] using hh) hm
  simp [show f i = 0 by omega]

end RPCD.Cert

namespace RPCD.Cert

def e0 : Ix := ⟨1,0,0,0,0,0,0,0⟩
def e1 : Ix := ⟨0,1,0,0,0,0,0,0⟩
def e2 : Ix := ⟨0,0,1,0,0,0,0,0⟩
def e3 : Ix := ⟨0,0,0,1,0,0,0,0⟩
def e4 : Ix := ⟨0,0,0,0,1,0,0,0⟩
def e5 : Ix := ⟨0,0,0,0,0,1,0,0⟩
def e6 : Ix := ⟨0,0,0,0,0,0,1,0⟩
def e7 : Ix := ⟨0,0,0,0,0,0,0,1⟩

structure QuotP where
  top : Pack
  den : ℕ
  a : ℕ
  b : ℕ
  c : ℕ

def monoPow (p : ℕ) (d i : Ix) : ℕ → Pack
  | 0 => single p d origin 1
  | n+1 => times (monoPow p d i n) (plus (single p d origin 1) (single p d i 1))

lemma monoPow_rel (p : ℕ) (d i : Ix) (x : Point) (n : ℕ) :
    Rel p d x (monoPow p d i n) ((1+ev x i)^n) := by
  induction n with
  | zero => simpa only [pow_zero, Int.cast_one, monoPow] using rnum (p:=p) (d:=d) (x:=x) 1
  | succ n ih =>
    simpa only [pow_succ, monoPow, Int.cast_one] using ih.times ((rnum 1).plus (rvar i))

def qmul (s t : QuotP) : QuotP :=
  ⟨times s.top t.top, s.den*t.den, s.a+t.a,s.b+t.b,s.c+t.c⟩

def liftTo (p : ℕ) (d : Ix) (s : QuotP) (m i j k : ℕ) : Pack :=
  times s.top (times (single p d origin (m / s.den : ℕ))
    (times (monoPow p d e0 (i-s.a)) (times (monoPow p d e1 (j-s.b)) (monoPow p d e2 (k-s.c)))))

def qadd (p : ℕ) (d : Ix) (s t : QuotP) : QuotP :=
  let m := s.den.lcm t.den
  let i := max s.a t.a
  let j := max s.b t.b
  let k := max s.c t.c
  ⟨plus (liftTo p d s m i j k) (liftTo p d t m i j k), m, i, j, k⟩

noncomputable def denom (x : Point) (m i j k : ℕ) : ℝ :=
  m * (1+x.i0)^i * (1+x.i1)^j * (1+x.i2)^k

def RQ (p : ℕ) (d : Ix) (x : Point) (s : QuotP) (v : ℝ) : Prop :=
  0 < s.den ∧ Rel p d x s.top (v * denom x s.den s.a s.b s.c)

variable {p : ℕ} {d : Ix} {x : Point} {s t : QuotP} {u v : ℝ}

lemma RQ.mul (hs : RQ p d x s u) (ht : RQ p d x t v) :
    RQ p d x (qmul s t) (u*v) := by
  refine ⟨Nat.mul_pos hs.1 ht.1, ?_⟩
  have h := hs.2.times ht.2
  simp only [qmul, denom, Nat.cast_mul, pow_add] at h ⊢
  convert h using 1
  ring

lemma RQ.liftTo_rel (hs : RQ p d x s u) {m i j k : ℕ}
    (hm : s.den ∣ m) (hi : s.a ≤ i) (hj : s.b ≤ j) (hk : s.c ≤ k) :
    Rel p d x (liftTo p d s m i j k) (u * denom x m i j k) := by
  have h := hs.2.times ((rnum (m / s.den : ℕ)).times
    ((monoPow_rel p d e0 x (i-s.a)).times ((monoPow_rel p d e1 x (j-s.b)).times
      (monoPow_rel p d e2 x (k-s.c)))))
  have h0 : ev x e0 = x.i0 := by simp [ev,e0]
  have h1 : ev x e1 = x.i1 := by simp [ev,e1]
  have h2 : ev x e2 = x.i2 := by simp [ev,e2]
  rw [h0,h1,h2,Int.cast_natCast] at h
  unfold liftTo
  convert h using 1
  unfold denom
  have hh : (s.den : ℝ) * ↑(m / s.den) = (m : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hm
  conv_lhs =>
    rw [← hh, ← Nat.add_sub_of_le hi, ← Nat.add_sub_of_le hj, ← Nat.add_sub_of_le hk]
  simp only [pow_add]
  ring

lemma RQ.add (hs : RQ p d x s u) (ht : RQ p d x t v) :
    RQ p d x (qadd p d s t) (u+v) := by
  refine ⟨Nat.lcm_pos hs.1 ht.1, ?_⟩
  rw [add_mul]
  exact (hs.liftTo_rel (Nat.dvd_lcm_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)).plus
    (ht.liftTo_rel (Nat.dvd_lcm_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _))

end RPCD.Cert

namespace RPCD.Cert

inductive E
  | num (m : ℤ) (n : ℕ)
  | unit0 | unit1 | unit2
  | mon (i : Ix)
  | add (u v : E)
  | mul (u v : E)

instance : Add E := ⟨E.add⟩
instance : Mul E := ⟨E.mul⟩
instance : Sub E := ⟨fun a b => .add a (.mul (.num (-1) 0) b)⟩
def nC (i : ℤ) : E := .num i 0
def invC (n : ℕ) : E := .num 1 (n-1)
def sqr (v : E) := v*v

noncomputable def sval (x : Point) : E → ℝ
  | .num m n => (m : ℝ) / (↑(n+1 : ℕ) : ℝ)
  | .unit0 => x.i0/(1+x.i0)
  | .unit1 => x.i1/(1+x.i1)
  | .unit2 => x.i2/(1+x.i2)
  | .mon i => ev x i
  | .add u v => sval x u + sval x v
  | .mul u v => sval x u * sval x v

def code (p : ℕ) (d : Ix) : E → QuotP
  | .num m n => ⟨single p d origin m,n+1,0,0,0⟩
  | .unit0 => ⟨single p d e0 1,1,1,0,0⟩
  | .unit1 => ⟨single p d e1 1,1,0,1,0⟩
  | .unit2 => ⟨single p d e2 1,1,0,0,1⟩
  | .mon i => ⟨single p d i 1,1,0,0,0⟩
  | .add u v => qadd p d (code p d u) (code p d v)
  | .mul u v => qmul (code p d u) (code p d v)

lemma code_rel (p : ℕ) (d : Ix) (x : Point)
    (h0 : 0 ≤ x.i0) (h1 : 0 ≤ x.i1) (h2 : 0 ≤ x.i2) (v : E) :
    RQ p d x (code p d v) (sval x v) := by
  induction v with
  | add u v hu hv => exact hu.add hv
  | mul u v hu hv => exact hu.mul hv
  | mon i =>
    simp only [code, RQ, Nat.one_pos, true_and, denom, pow_zero, Nat.cast_one, mul_one, sval]
    exact rvar _
  | num m n =>
    simp only [code, RQ, Nat.succ_pos, true_and, denom, pow_zero, mul_one, sval,
      div_mul_cancel₀ _ (show (↑(n+1 : ℕ) : ℝ) ≠ 0 by positivity)]
    exact rnum _
  | unit0 =>
    simp only [code,RQ,Nat.one_pos,true_and,denom,Nat.cast_one,pow_one,pow_zero,mul_one,one_mul,
      sval,div_mul_cancel₀ _ (show 1+x.i0 ≠ 0 by positivity)]
    simpa [ev,e0] using rvar (p:=p) (x:=x) (d:=d) e0
  | unit1 =>
    simp only [code,RQ,Nat.one_pos,true_and,denom,Nat.cast_one,pow_one,pow_zero,mul_one,one_mul,
      sval,div_mul_cancel₀ _ (show 1+x.i1 ≠ 0 by positivity)]
    simpa [ev,e1] using rvar (p:=p) (x:=x) (d:=d) e1
  | unit2 =>
    simp only [code,RQ,Nat.one_pos,true_and,denom,Nat.cast_one,pow_one,pow_zero,mul_one,one_mul,
      sval,div_mul_cancel₀ _ (show 1+x.i2 ≠ 0 by positivity)]
    simpa [ev,e2] using rvar (p:=p) (x:=x) (d:=d) e2

def posCheck (p : ℕ) (d : Ix) (v : E) := flag p d (code p d v).top

lemma positive_of_check {p : ℕ} {d : Ix} {e : E} (h : posCheck p d e = true)
    (x : Point) (hx : Pos x) : 0 ≤ sval x e := by
  have h0 := hx.1
  have h1 := hx.2.1
  have h2 := hx.2.2.1
  have H := code_rel p d x h0 h1 h2 e
  have H' := H.2.nonneg hx h
  have Hd := H.1
  exact nonneg_of_mul_nonneg_left H' (by unfold denom; positivity)

lemma s_add (x : Point) (a b : E) : sval x (a+b) = sval x a + sval x b := rfl
lemma s_mul (x : Point) (a b : E) : sval x (a*b) = sval x a * sval x b := rfl
lemma s_sub (x : Point) (a b : E) : sval x (a-b) = sval x a - sval x b := by
  change sval x a + ((↑(-1 : ℤ) : ℝ) / (↑(0+1 : ℕ) : ℝ)) * sval x b = _
  simp [sub_eq_add_neg]
lemma s_nC (x : Point) (n : ℤ) : sval x (nC n) = n := by simp [nC,sval]
lemma s_invC (x : Point) (n : ℕ) (h : 0 < n) : sval x (invC n) = 1/(n:ℝ) := by
  simp [invC,sval,Nat.sub_add_cancel h]
lemma s_sqr (x : Point) (a : E) : sval x (sqr a) = (sval x a)^2 := by rw [sqr,s_mul,pow_two]

end RPCD.Cert

/-! ## The local scalar certificate and its two parameter regions -/

namespace RPCD.Cert

def ratC (m : ℤ) (n : ℕ) : E := E.num m (n-1)
lemma s_ratC (x : Point) (m : ℤ) (n : ℕ) (h : 0 < n) :
    sval x (ratC m n) = (m:ℝ)/(n:ℝ) := by simp [ratC,sval,Nat.sub_add_cancel h]

structure Four where
  bb : E
  jj : E
  pp : E
  dd : E

def template (r s a t : E) : Four :=
  let w := nC 1 + ratC 3 10 * sqr s - invC 2 * s * r
  let c := nC 2 * s * w
  let h := sqr w - sqr s
  let H := nC 2 * h
  let B := H - c
  let N := w + s
  let A := h - c + invC 2 * sqr (a*N)
  let theta := invC 2 * (nC 1-s)
  let b := B * (nC 1-theta)
  let G := A - B * sqr theta
  let J := H * G - (nC 1-a) * sqr b
  let l := s+t
  let L := N - ratC 3 2 * s * l
  let E1 := L + ratC 3 4 * (nC 1-a)*a*N*l
  let R := nC 1 + ratC 5 4*l + ratC 3 4*sqr l - invC 2*a +
    invC 2*(a+sqr (nC 1-a))*sqr (nC 1 - ratC 3 2*l) +
    invC 2*sqr a*(nC 1-a)
  let P := R*(H*l-c)+a*l*sqr L
  let D := s*J*P + (a-s)*t*(a*l*sqr (H*E1-b*L)-a*c*H*sqr E1-R*c*sqr b)
  let L1 := nC 0 - ratC 3 2 * s
  let E2 := L1 + ratC 3 4 * (nC 1-a)*a*N
  let D4 := (a-s)*a*sqr (H*E2-b*L1)*sqr (sqr t)
  ⟨B,J,(nC 1+t)*(P-invC 10000*sqr s), (nC 1+t)*(D-D4)⟩

def sample (extra : Bool) : Four :=
  let r := (if extra then invC 5 else invC 3)*E.unit1
  let s := if extra then invC 2 + ratC 7 50 * r * E.unit0 else invC 2 * E.unit0
  let a0 := s*(nC 1+ratC 19 20*r)
  template r s (a0+(nC 1-a0)*E.unit2) (.mon e3)

def dom (a b c d : ℕ) : Ix := ⟨a,b,c,d,0,0,0,0⟩

end RPCD.Cert

namespace RPCD.Cert

set_option maxHeartbeats 2400000 in
theorem check_bb0 : posCheck 22 (dom 4 2 0 0) (sample false).bb = true := by decide +kernel

set_option maxHeartbeats 2400000 in
theorem check_jj0 : posCheck 68 (dom 11 6 2 0) (sample false).jj = true := by decide +kernel

set_option maxHeartbeats 2400000 in
theorem check_pp0 : posCheck 62 (dom 9 5 3 4) (sample false).pp = true := by decide +kernel

set_option maxHeartbeats 2400000 in
theorem check_dd0 : posCheck 141 (dom 21 12 6 5) (sample false).dd = true := by decide +kernel

set_option maxHeartbeats 2400000 in
theorem check_bb1 : posCheck 49 (dom 4 4 0 0) (sample true).bb = true := by decide +kernel

set_option maxHeartbeats 2400000 in
theorem check_jj1 : posCheck 142 (dom 11 12 2 0) (sample true).jj = true := by decide +kernel

set_option maxHeartbeats 2400000 in
theorem check_pp1 : posCheck 127 (dom 9 11 3 4) (sample true).pp = true := by decide +kernel

set_option maxHeartbeats 2400000 in
theorem check_dd1 : posCheck 302 (dom 21 27 6 5) (sample true).dd = true := by decide +kernel

end RPCD.Cert

namespace RPCD.Cert

def QuadPos (x : Point) (v : Four) : Prop :=
  0 ≤ sval x v.bb ∧ 0 ≤ sval x v.jj ∧ 0 ≤ sval x v.pp ∧ 0 ≤ sval x v.dd

def ScalarCert (r s a t : ℝ) : Prop :=
  let w := 1 + 3/10 * s^2 - 1/2*s*r
  let c := 2*s*w
  let h := w^2-s^2
  let H := 2*h
  let B := H-c
  let N := w+s
  let A := h-c+1/2*(a*N)^2
  let θ := 1/2*(1-s)
  let b := B*(1-θ)
  let G := A-B*θ^2
  let J := H*G-(1-a)*b^2
  let l := s+t
  let L := N-3/2*s*l
  let E1 := L+3/4*(1-a)*a*N*l
  let R := 1+5/4*l+3/4*l^2-1/2*a+
    1/2*(a+(1-a)^2)*(1-3/2*l)^2+1/2*a^2*(1-a)
  let P := R*(H*l-c)+a*l*L^2
  let D := s*J*P+(a-s)*t*(a*l*(H*E1-b*L)^2-a*c*H*E1^2-R*c*b^2)
  let L1 := 0-3/2*s
  let E2 := L1+3/4*(1-a)*a*N
  let D4 := (a-s)*a*(H*E2-b*L1)^2*(t^2)^2
  0 ≤ B ∧ 0 ≤ J ∧ 0 ≤ (1+t)*(P-1/10000*s^2) ∧ 0 ≤ (1+t)*(D-D4)

set_option maxHeartbeats 1500000 in
lemma template_pos (x : Point) (r s a t : E) (hv : QuadPos x (template r s a t)) :
    ScalarCert (sval x r) (sval x s) (sval x a) (sval x t) := by
  simp only [QuadPos, template, s_add, s_sub, s_mul, s_sqr, s_nC,
    s_invC _ 2 (by decide), s_invC _ 10000 (by decide),
    s_ratC _ _ 10 (by decide), s_ratC _ _ 2 (by decide), s_ratC _ _ 4 (by decide),
    Nat.cast_ofNat, Int.cast_ofNat, Int.cast_zero, Int.cast_one] at hv
  exact hv

lemma sample_pos (x : Point) (hx : Pos x) (e : Bool) : QuadPos x (sample e) := by
  cases e
  · exact ⟨positive_of_check check_bb0 x hx,positive_of_check check_jj0 x hx,
    positive_of_check check_pp0 x hx,positive_of_check check_dd0 x hx⟩
  · exact ⟨positive_of_check check_bb1 x hx,positive_of_check check_jj1 x hx,
    positive_of_check check_pp1 x hx,positive_of_check check_dd1 x hx⟩

def UnitCert (e : Bool) (i j k t : ℝ) : Prop :=
  let r := (if e then (1:ℝ)/5 else 1/3)*j
  let s := if e then 1/2 + 7/50*r*i else 1/2*i
  let a0 := s*(1+19/20*r)
  ScalarCert r s (a0+(1-a0)*k) t

lemma sample_real (x : Point) (hx : Pos x) (e : Bool) :
    UnitCert e (x.i0/(1+x.i0)) (x.i1/(1+x.i1)) (x.i2/(1+x.i2)) x.i3 := by
  have h := sample_pos x hx e
  unfold sample at h
  dsimp only at h
  have h' := template_pos _ _ _ _ _ h
  cases e <;> simp only [Bool.false_eq_true, ↓reduceIte, s_add, s_mul, s_sub, s_nC,
    s_invC _ 2 (by decide), s_invC _ 5 (by decide), s_invC _ 3 (by decide),
    s_ratC _ _ 50 (by decide), s_ratC _ _ 20 (by decide), Int.cast_ofNat, Int.cast_one,
    Nat.cast_ofNat, sval, e3, ev, pow_zero, pow_one, mul_one, one_mul] at h' <;> exact h'

end RPCD.Cert

namespace RPCD.Cert

lemma unit_of_lt {i : ℝ} (h : i ∈ Set.Ico (0:ℝ) 1) :
    ∃ x : ℝ, 0 ≤ x ∧ x/(1+x)=i := by
  have h1 : 0 < 1-i := sub_pos.mpr h.2
  refine ⟨i/(1-i),div_nonneg h.1 h1.le,?_⟩
  have h2 := div_nonneg h.1 h1.le
  rw [div_eq_iff (show 1+i/(1-i) ≠ 0 by positivity)]
  field_simp
  ring

lemma unit_of_ico (e : Bool) {i j k t : ℝ}
    (hi : i ∈ Set.Ico (0:ℝ) 1) (hj : j ∈ Set.Ico (0:ℝ) 1) (hk : k ∈ Set.Ico (0:ℝ) 1)
    (ht : 0 ≤ t) : UnitCert e i j k t := by
  obtain ⟨a,ha,rfl⟩ := unit_of_lt hi
  obtain ⟨b,hb,rfl⟩ := unit_of_lt hj
  obtain ⟨c,hc,rfl⟩ := unit_of_lt hk
  exact sample_real ⟨a,b,c,t,0,0,0,0⟩ ⟨ha,hb,hc,ht,le_rfl,le_rfl,le_rfl,le_rfl⟩ e

set_option maxHeartbeats 3000000 in
lemma closed_scalar (r s a t : ℝ → ℝ) (hr : Continuous r) (hs : Continuous s)
    (ha : Continuous a) (ht : Continuous t) :
    IsClosed {x : ℝ | ScalarCert (r x) (s x) (a x) (t x)} := by
  unfold ScalarCert
  simp only [Set.setOf_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  all_goals exact isClosed_le continuous_const (by fun_prop)

lemma closed_unit (e : Bool) (i j k : ℝ → ℝ) (t : ℝ)
    (hi : Continuous i) (hj : Continuous j) (hk : Continuous k) :
    IsClosed {x : ℝ | UnitCert e (i x) (j x) (k x) t} := by
  cases e <;> simp only [UnitCert, Bool.false_eq_true, ↓reduceIte] <;>
    apply closed_scalar <;> fun_prop

lemma unit_of_icc (e : Bool) {i j k t : ℝ}
    (hi : i ∈ Set.Icc (0:ℝ) 1) (hj : j ∈ Set.Icc (0:ℝ) 1) (hk : k ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 ≤ t) : UnitCert e i j k t := by
  rw [← closure_Ico zero_ne_one] at hi hj hk
  refine closure_minimal ?_ (closed_unit e id (fun _ => j) (fun _ => k) t
    continuous_id continuous_const continuous_const) hi
  intro x hx
  refine closure_minimal ?_ (closed_unit e (fun _ => x) id (fun _ => k) t
    continuous_const continuous_id continuous_const) hj
  intro y hy
  refine closure_minimal ?_ (closed_unit e (fun _ => x) (fun _ => y) id t
    continuous_const continuous_const continuous_id) hk
  exact fun _ hz => unit_of_ico e hx hy hz ht

end RPCD.Cert

/-! ## Bounds for the comparison parameters -/

namespace RPCD
noncomputable section

structure Box (r s : ℝ) : Prop where
  rp : 0 < r
  sp : 0 < s
  rt : r ≤ 1/3
  dom : s ≤ 1/2 ∨ (r ≤ 1/5 ∧ s ≤ 1/2+7/50*r)

def base (r s : ℝ) := 1+3/10*s^2-1/2*s*r
def rateC (r s : ℝ) := 2*s/base r s
def minA (r s : ℝ) := s*(1+19/20*r)
variable {r s a l : ℝ}

lemma Box.st (h : Box r s) : s ≤ 66/125 := by
  rcases h.dom with hh|⟨h1,h2⟩ <;> linarith

lemma Box.base_pos (h : Box r s) : 0 < base r s := by
  unfold base
  nlinarith [h.sp,h.st,mul_le_mul_of_nonneg_left h.rt h.sp.le]

lemma Box.coef_pos (h : Box r s) : 0 < rateC r s :=
  div_pos (by have := h.sp; positivity) h.base_pos

lemma Box.coef_le (h : Box r s) : rateC r s ≤ 21/20 := by
  rw [rateC, div_le_iff₀ h.base_pos, base]
  rcases h.dom with h1|⟨h1,h2⟩
  · nlinarith [sq_nonneg (s-1/2), mul_le_mul_of_nonneg_left h.rt h.sp.le]
  · nlinarith [sq_nonneg (s-1/2), mul_le_mul_of_nonneg_left h1 h.sp.le, h.st]

lemma Box.lt_min (h : Box r s) : s < minA r s := by
  unfold minA
  nlinarith [mul_pos h.sp h.rp]

lemma Box.min_lt (h : Box r s) : minA r s < 1 := by
  unfold minA
  nlinarith [mul_le_mul_of_nonneg_left h.rt h.sp.le,h.st]

lemma Box.raw (h : Box r s) (ha : minA r s ≤ a) (ha' : a ≤ 1) (hl : s ≤ l) :
    Cert.ScalarCert r s a (l-s) := by
  let k := (a-minA r s)/(1-minA r s)
  have h1 := sub_pos.mpr h.min_lt
  have hk : k ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ha) h1.le,(div_le_one h1).mpr (by linarith)⟩
  have he : minA r s+(1-minA r s)*k=a := by
    rw [show k = _ from rfl, mul_div_cancel₀ _ h1.ne']
    ring
  rw [← he]
  rcases le_or_gt s (1/2) with h2|h2
  · have hx : 2*s ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [h.sp],by linarith⟩
    have hy : 3*r ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [h.rp],by linarith [h.rt]⟩
    have hh := Cert.unit_of_icc false hx hy hk (sub_nonneg.mpr hl)
    simp only [Cert.UnitCert,Bool.false_eq_true,↓reduceIte,
      show 1/3*(3*r)=r by ring, show 1/2*(2*s)=s by ring] at hh
    exact hh
  obtain ⟨h3,h4⟩ := h.dom.resolve_left h2.not_ge
  have hh : 0 < 7/50*r := by have := h.rp; positivity
  have hx : (s-1/2)/(7/50*r) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith) hh.le,(div_le_one hh).mpr (by linarith)⟩
  have hy : 5*r ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [h.rp],by linarith⟩
  have hp := Cert.unit_of_icc true hx hy hk (sub_nonneg.mpr hl)
  simp only [Cert.UnitCert,↓reduceIte,show 1/5*(5*r)=r by ring,
    mul_div_cancel₀ _ hh.ne',add_sub_cancel] at hp
  exact hp

end
end RPCD

/-! ## The local quadratic inequality and the Schur complement -/

namespace RPCD.Loc
noncomputable section

def H (c : ℝ) := 2*(1-c^2/4)
def B (c : ℝ) := H c-c
def N (c : ℝ) := 1+c/2
def g (c a : ℝ) := a*N c
def A0 (c a : ℝ) := H c/2-c+(g c a)^2/2
def θ (s : ℝ) := 1/2*(1-s)
def β (s c : ℝ) := B c*(1-θ s)
def G (s c a : ℝ) := A0 c a-B c*(θ s)^2
def J (s c a : ℝ) := H c*G s c a-(1-a)*(β s c)^2
def L (c l : ℝ) := N c-3/4*c*l
def E (c a l : ℝ) := L c l+3/4*(1-a)*a*N c*l
def R (a l : ℝ) := 1+5/4*l+3/4*l^2-1/2*a+
    1/2*(a+(1-a)^2)*(1-3/2*l)^2+1/2*a^2*(1-a)
def P (c a l : ℝ) := R a l*(H c*l-c)+a*l*(L c l)^2
def det (s c a l : ℝ) :=
  s*J s c a*P c a l+(a-s)*(l-s)*(a*l*(H c*E c a l-β s c*L c l)^2
    -a*c*H c*(E c a l)^2-R a l*c*(β s c)^2)

structure Good (s c a : ℝ) : Prop where
  sp : 0 < s
  sa : s < a
  a1 : a ≤ 1
  hp : 0 < H c
  bn : 0 ≤ B c
  jn : 0 ≤ J s c a
  pp : ∀ l, s ≤ l → 0 < P c a l
  dn : ∀ l, s ≤ l → 0 ≤ det s c a l

variable {s c a l w r : ℝ}

lemma rpos (h : Good s c a) (hl : s ≤ l) : 0 < R a l := by
  have ha := h.sp.trans h.sa
  have h1 := sub_nonneg.mpr h.a1
  have hp : 0 < l := h.sp.trans_le hl
  have hb : 0 < 1+5/4*l+3/4*l^2-1/2*a := by nlinarith [h.a1]
  unfold R
  positivity

lemma rescale {w s c : ℝ} (hw : 0 < w) (hc : c = 2*s/w) :
    2*(w^2-s^2) = H c*w^2 ∧
    2*s*w = c*w^2 ∧ w+s=N c*w := by
  rw [hc,H,N]
  constructor
  · field_simp; ring
  constructor
  · field_simp
  · field_simp

end
end RPCD.Loc

namespace RPCD.Loc
noncomputable section

variable {s c a l w r : ℝ}

set_option maxHeartbeats 1500000 in
lemma good_parts (hw : 0 < w) (hs : 0 < s) (hs' : s < a) (hl : s ≤ l)
    (hc : c = 2*s/w) (hr : w = base r s)
    (hp : Cert.ScalarCert r s a (l-s)) :
    0 ≤ B c ∧ 0 ≤ J s c a ∧ 0 < P c a l ∧ 0 ≤ det s c a l := by
  obtain ⟨hH,hc',hn⟩ := rescale hw hc
  have hh : w^2-s^2 = H c/2*w^2 := by linear_combination hH / 2
  have hB : H c*w^2-c*w^2=B c*w^2 := by rw [B]; ring
  have hA : H c/2*w^2-c*w^2+1/2*(a*(N c*w))^2=A0 c a*w^2 := by rw [A0,g];ring
  have hb : B c*w^2*(1-1/2*(1-s))=β s c*w^2 := by rw [β,θ];ring
  have hG : A0 c a*w^2-B c*w^2*(1/2*(1-s))^2=G s c a*w^2 := by rw [G,θ];ring
  have hJ : H c*w^2*(G s c a*w^2)-(1-a)*(β s c*w^2)^2=J s c a*w^4 := by rw [J];ring
  have hL : N c*w-3/2*s*l=L c l*w := by
    have he : 2*s=c*w := (eq_div_iff hw.ne').mp hc |>.symm
    rw [L]; linear_combination -3/4*l*he
  have hE : L c l*w+3/4*(1-a)*a*(N c*w)*l=E c a l*w := by rw [E];ring
  have hP : R a l*(H c*w^2*l-c*w^2)+a*l*(L c l*w)^2=P c a l*w^2 := by rw [P];ring
  have hD : s*(J s c a*w^4)*(P c a l*w^2)+(a-s)*(l-s)*
      (a*l*(H c*w^2*(E c a l*w)-β s c*w^2*(L c l*w))^2
      -a*(c*w^2)*(H c*w^2)*(E c a l*w)^2-R a l*(c*w^2)*(β s c*w^2)^2)
      = det s c a l*w^6 := by rw [det];ring
  have hw0 : 1+3/10*s^2-1/2*s*r = w := hr.symm
  have he : s+(l-s)=l := add_sub_cancel _ _
  simp only [Cert.ScalarCert,hw0,he,hH,hc',hn] at hp
  -- Only the isolated factor w^2-s^2 still needs the half of the first identity.
  have hh0 : 2*(H c/2*w^2)=H c*w^2 := by ring
  unfold R at hP hD
  simp only [hh,hh0,hB,hA,hb,hG,hJ,hL,hE,hP,hD] at hp
  obtain ⟨h1,h2,h3,h4⟩ := hp
  have ht : 0 < 1+(l-s) := by linarith
  have h5 := nonneg_of_mul_nonneg_right h3 ht
  have h6 := nonneg_of_mul_nonneg_right h4 ht
  exact ⟨nonneg_of_mul_nonneg_left h1 (by positivity),
    nonneg_of_mul_nonneg_left h2 (by positivity),
    pos_of_mul_pos_left ((show 0 < 1/10000*s^2 by positivity).trans_le (sub_nonneg.mp h5))
      (by positivity),
    by
      have hh6 := sub_nonneg.mp h6
      apply nonneg_of_mul_nonneg_left _ (show 0 < w^6 by positivity)
      apply le_trans _ hh6
      have := sub_pos.mpr hs'
      have := hs.trans hs'
      positivity⟩

end
end RPCD.Loc

namespace RPCD.Loc
noncomputable section
variable {s c a l r : ℝ}

theorem good_of_box (h : Box r s) (ha : minA r s ≤ a) (h1 : a ≤ 1) :
    Good s (rateC r s) a := by
  have h2 := h.lt_min.trans_le ha
  have hs (l : ℝ) (hl : s ≤ l) :=
    good_parts h.base_pos h.sp h2 hl (c:=rateC r s) rfl rfl (h.raw ha h1 hl)
  refine ⟨h.sp,h2,h1,?_,(hs s le_rfl).1,(hs s le_rfl).2.1,
    fun l hl => (hs l hl).2.2.1,fun l hl => (hs l hl).2.2.2⟩
  unfold H
  nlinarith [h.coef_pos,h.coef_le]

def K0 (s c : ℝ) := β s c ^ 2/H c
def K1 (s c a : ℝ) := s*J s c a/(H c*(a-s))

lemma k1nonneg (h : Good s c a) : 0 ≤ K1 s c a :=
  div_nonneg (mul_nonneg h.sp.le h.jn) (mul_nonneg h.hp.le (sub_pos.mpr h.sa).le)

lemma ksum (h : Good s c a) :
    K0 s c*(1-a)+K1 s c a*((a-s)/s) = G s c a := by
  have h1 := h.hp
  have h2 := h.sp
  have h3 := sub_pos.mpr h.sa
  unfold K0 K1 J
  field_simp
  ring

lemma schur {x y z : ℝ} (hx : 0 < x) (h : 0 ≤ x*z-y^2) (u v : ℝ) :
    0 ≤ x*u^2+2*y*u*v+z*v^2 := by
  apply nonneg_of_mul_nonneg_right _ hx
  linear_combination (v^2)*h + sq_nonneg (x*u+y*v)

lemma discrim {a B L E R c H s l J : ℝ} (ha : s < a) (hl : s < l)
    (hr : 0 < R) (hp : 0 < l) (hh : 0 < H)
    (h : 0 ≤ s*J*(R*(H*l-c)+a*l*L^2)+(a-s)*(l-s)*
      (a*l*(H*E-B*L)^2-a*c*H*E^2-R*c*B^2)) :
    0 ≤ ((H-c/l)+a/R*L^2) * (a/R*E^2 + (B^2/H+s*J/(H*(a-s))/(l-s)))
      -(B+a/R*L*E)^2 := by
  have h1 := sub_pos.mpr ha
  have h2 := sub_pos.mpr hl
  have eq : (((H-c/l)+a/R*L^2) * (a/R*E^2 + (B^2/H+s*J/(H*(a-s))/(l-s)))
      -(B+a/R*L*E)^2) * (R*l*H*(a-s)*(l-s)) =
      s*J*(R*(H*l-c)+a*l*L^2)+(a-s)*(l-s)*
      (a*l*(H*E-B*L)^2-a*c*H*E^2-R*c*B^2) := by
    field_simp
    ring
  rw [← eq] at h
  exact nonneg_of_mul_nonneg_left h (by positivity)

theorem one_mode (h : Good s c a) (hl : s ≤ l)
    (d v y : ℝ) (hv : s=l → v=0) :
    0 ≤ (H c-c/l)*y^2+2*β s c*d*v*y
     +a/R a l*(L c l*y+E c a l*v*d)^2
     +(K0 s c+K1 s c a/(l-s))*v^2*d^2 := by
  have hp := h.sp.trans_le hl
  have hr := rpos h hl
  have hq : 0 < (H c-c/l)+a/R a l*L c l^2 := by
    have ht := h.pp l hl
    unfold P at ht
    field_simp
    linarith only [ht]
  rcases hl.eq_or_lt with he|he
  · rw [hv he]
    linear_combination y^2*hq.le
  have hh := discrim h.sa he hr hp h.hp (h.dn l hl)
  unfold K0 K1
  linear_combination schur hq hh y (v*d)

end
end RPCD.Loc

namespace RPCD.Loc
noncomputable section
variable {s c a l : ℝ} {ι : Type} [Fintype ι]

def part (c a d l v y z : ℝ) :=
  (H c-c/l)*y^2+√a*(L c l*y+E c a l*v*d)*z-R a l*z^2/4

lemma mode_aux (h : Good s c a) (hl : s ≤ l) (d v y : ℝ) (hv : s=l → v=0) :
    ∃ z, 0 ≤ part c a d l v y z + 2*β s c*d*(v*y)
         +K0 s c*d^2*v^2+K1 s c a*d^2*(v^2/(l-s)) := by
  have hr := rpos h hl
  let w := L c l*y+E c a l*v*d
  refine ⟨2*√a*w/R a l, ?_⟩
  have he : √a*w*(2*√a*w/R a l)-R a l*(2*√a*w/R a l)^2/4=a/R a l*w^2 := by
    field_simp
    linear_combination 4*w^2 * Real.sq_sqrt (h.sp.trans h.sa).le
  dsimp [w] at he
  unfold part
  dsimp [w]
  linear_combination one_mode h hl d v y hv - he

theorem modes (h : Good s c a) (d : ℝ) (l v y : ι → ℝ)
    (hl : ∀ j, s ≤ l j) (hv : ∀ j, s=l j → v j=0)
    (hn : ∑ j, v j^2=1-a) (hm : ∑ j, v j^2/(l j-s) ≤ (a-s)/s) :
    ∃ z : ι → ℝ, 0 ≤ A0 c a*d^2+2*B c*d*(∑ j, v j*y j)
                         +B c*(∑ j, v j*y j)^2+
                     ∑ j, part c a d (l j) (v j) (y j) (z j) := by
  choose z hz using fun j => mode_aux h (hl j) d (v j) (y j) (hv j)
  refine ⟨z,?_⟩
  have hh := Finset.sum_nonneg (s := Finset.univ) fun j _ => hz j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hn] at hh
  have h1 := mul_le_mul_of_nonneg_left hm (mul_nonneg (k1nonneg h) (sq_nonneg d))
  have h2 := mul_nonneg h.bn (sq_nonneg ((∑ j, v j*y j)+θ s*d))
  have h3 := ksum h
  unfold G at h3
  unfold β at hh
  linear_combination hh + h1 + h2 + d^2*h3

end
end RPCD.Loc

namespace RPCD.Loc
noncomputable section

def mix (a d z vq hq : ℝ) := a*d*z+√a*(hq+d*vq)
def proj (a z vq qq : ℝ) :=
  (2*a-a^2)*z^2+2*(1-a)*√a*z*vq+a*qq/2+(1-2*a)*vq^2/2
def charge (z qq qD DD : ℝ) := z^2/2+qq/4+5*qD/16+3*DD/16
def gain (c a d z vq hq vr hr qq rr qD DD : ℝ) :=
  mix a d z vq hq + c/2*mix a d z vr hr - charge z qq qD DD
  + (proj a z vq qq-proj a z vr rr)/4
def remn (c a d z hh hY vq hq vr hr qq rr qD DD : ℝ) :=
  H c*hh-c*hY+√a*(hq+d*vq+c/2*(hr+d*vr))
   +(1-a)*√a*z*(vq-vr)/2-(qq/4+5*qD/16+3*DD/16)
   +a*(qq-rr)/8-(a^2*(1-a)*qq+(1-a)^2*rr)/8

variable {c a d z l v y Y q r : ℝ}

lemma remn_eq (c a d : ℝ) (hl : 0 < l) (hr : r=q-3/2*(l*q)) (hy : y=l*Y) :
    remn c a d (g c a*d) (y^2) (y*Y) (v*q) (y*q) (v*r) (y*r) (q^2)
        (r^2) (q*(l*q)) ((l*q)^2) = part c a d l v y q := by
  rw [hr,hy]
  unfold remn part R E L g N
  field_simp
  ring

lemma gain_lower {p hh hY vq hq vr hr qq rr qD DD : ℝ} (ha : 0 ≤ a)
    (hq' : vq^2 ≤ (1-a)*qq) (hr' : vr^2 ≤ (1-a)*rr)
    (ha' : a ≤ 1) (hz : z=g c a*d) :
    A0 c a*d^2+2*B c*d*p+B c*p^2+remn c a d z hh hY vq hq vr hr qq rr qD DD ≤
    (1-c^2/4)*(d^2+4*d*p+2*p^2+2*hh)+gain c a d z vq hq vr hr qq rr qD DD
      -c*((d+p)^2+hY) := by
  rw [hz]
  unfold A0 B remn H gain mix proj charge g N
  have := sub_nonneg.mpr ha'
  linear_combination
    a^2/8 * hq' + (1-a)/8 * hr' +
      vq^2/8 * sq_nonneg (1-a) + vr^2/8 * ha

theorem part_sum {ι : Type} [Fintype ι] (c a d : ℝ) (l v y Y q r : ι → ℝ)
    (hl : ∀ j, 0 < l j) (hr : ∀ j, r j=q j-3/2*(l j*q j)) (hy : ∀ j, y j=l j*Y j) :
    ∑ j, part c a d (l j) (v j) (y j) (q j) =
      remn c a d (g c a*d) (∑ j, y j^2) (∑ j, y j*Y j) (∑ j, v j*q j) (∑ j, y j*q j)
        (∑ j, v j*r j) (∑ j, y j*r j) (∑ j, q j^2) (∑ j, r j^2)
        (∑ j, q j*(l j*q j)) (∑ j, (l j*q j)^2) := by
  simp_rw [← fun j => remn_eq (v:=v j) c a d (hl j) (hr j) (hy j)]
  simp only [remn,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_div]

end
end RPCD.Loc

/-! ## Orthogonal coordinates and spectral decomposition -/

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι]

def coor (b : OrthonormalBasis ι ℝ E) (x : E) (i : ι) := ⟪b i,x⟫
def syn (b : OrthonormalBasis ι ℝ E) (f : ι → ℝ) := ∑ i, f i • b i

lemma co_syn (b : OrthonormalBasis ι ℝ E) (f : ι → ℝ) (i : ι) :
    coor b (syn b f) i = f i := by
  classical
  simp [syn,coor,inner_sum,real_inner_smul_right,b.inner_eq_ite]

lemma parsev (b : OrthonormalBasis ι ℝ E) (x y : E) :
    ∑ i, coor b x i * coor b y i = ⟪x,y⟫ := by
  simpa only [coor,real_inner_comm x] using b.sum_inner_mul_inner x y

lemma parsev_sq (b : OrthonormalBasis ι ℝ E) (x : E) :
    ∑ i, coor b x i ^ 2 = ⟪x,x⟫ := by
  simpa only [sq] using parsev b x x

lemma unit_co (b : OrthonormalBasis ι ℝ E) (i : ι) : ⟪b i,b i⟫=1 := by
  classical
  simp [b.inner_eq_ite]

structure Modes (T : E →ₗ[ℝ] E) (ι : Type) [Fintype ι] where
  b : OrthonormalBasis ι ℝ E
  l : ι → ℝ
  sym : T.IsSymmetric
  eig : ∀ i, T (b i) = (l i) • b i

variable {T : E →ₗ[ℝ] E}

def spec [FiniteDimensional ℝ E] (hT : T.IsSymmetric) :
    Modes T (Fin (Module.finrank ℝ E)) :=
  ⟨hT.eigenvectorBasis rfl, hT.eigenvalues rfl, hT, hT.apply_eigenvectorBasis rfl⟩

lemma Modes.dia (M : Modes T ι) (x : E) (i : ι) :
    coor M.b (T x) i = M.l i * coor M.b x i := by
  rw [coor,← M.sym,M.eig,real_inner_smul_left]
  rfl

lemma Modes.ene (M : Modes T ι) (i : ι) : ⟪M.b i,T (M.b i)⟫=M.l i := by
  rw [M.eig,real_inner_smul_right,unit_co,mul_one]

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι]
variable {T : E →ₗ[ℝ] E} {s a : ℝ} {v : E}

def Reserve (T : E →ₗ[ℝ] E) (s a : ℝ) (v : E) :=
  ∀ y, s*⟪v,y⟫^2 ≤ (a-s)*(⟪y,T y⟫-s*⟪y,y⟫)

lemma Reserve.bound (M : Modes T ι) (h : Reserve T s a v) (hs : 0 < s)
    (ha : s < a) (j : ι) : s ≤ M.l j ∧ (s=M.l j → coor M.b v j=0) := by
  have ht := h (M.b j)
  rw [M.ene,unit_co,mul_one, real_inner_comm (M.b j)] at ht
  have h1 := (mul_nonneg hs.le (sq_nonneg _)).trans ht
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right h1 (sub_pos.mpr ha)), fun he => ?_⟩
  rw [← he,sub_self,mul_zero] at ht
  exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right ht hs) (sq_nonneg _))

lemma Reserve.mass (M : Modes T ι) (h : Reserve T s a v) (hs : 0 < s)
    (ha : s < a) :
    ∑ i, (coor M.b v i)^2/(M.l i-s) ≤ (a-s)/s := by
  let x := syn M.b (fun i => coor M.b v i/(M.l i-s))
  have h1 : ⟪v,x⟫ = ∑ i, (coor M.b v i)^2/(M.l i-s) := by
    rw [← parsev M.b]
    simp [x,co_syn,sq,← mul_div_assoc]
  have h2 : ⟪x,T x⟫-s*⟪x,x⟫ = ⟪v,x⟫ := by
    rw [← parsev M.b,← parsev M.b,← parsev M.b,
      Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [M.dia,x,co_syn]
    by_cases hi : M.l i=s
    · simp [hi]
    · have := sub_ne_zero.mpr hi
      field_simp
  have h3 := h x
  rw [h2] at h3
  rw [← h1, le_div_iff₀ hs]
  by_cases h4 : 0 < ⟪v,x⟫
  · apply le_of_mul_le_mul_left _ h4
    linarith
  · exact (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h4) hs.le).trans (sub_pos.mpr ha).le

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι] {T : E →ₗ[ℝ] E} {s c a : ℝ} {v : E}

theorem reserve_step (M : Modes T ι) (h : Loc.Good s c a) (h0 : Reserve T s a v)
    (hv : ⟪v,v⟫=1-a) (d : ℝ) (y Y : E) (hY : y=T Y) :
    ∃ q : E, let r := q-(3/2:ℝ) • T q
             let z := Loc.g c a*d
             let p := ⟪v,y⟫
             c*((d+p)^2+⟪y,Y⟫) ≤ (1-c^2/4)*(d^2+4*d*p+2*p^2+2*⟪y,y⟫)
               + Loc.gain c a d z ⟪v,q⟫ ⟪y,q⟫ ⟪v,r⟫ ⟪y,r⟫ ⟪q,q⟫ ⟪r,r⟫
                 ⟪q,T q⟫ ⟪T q,T q⟫ := by
  have hu := Reserve.bound M h0 h.sp h.sa
  obtain ⟨f,hf⟩ := Loc.modes h d M.l (coor M.b v) (coor M.b y)
    (fun i => (hu i).1) (fun i => (hu i).2) ((parsev_sq _ _).trans hv)
      (Reserve.mass M h0 h.sp h.sa)
  let q := syn M.b f
  let r := q-(3/2:ℝ) • T q
  have hr (j : ι) : coor M.b r j = coor M.b q j-3/2*(M.l j*coor M.b q j) := by
    rw [← M.dia]
    simp only [coor,r,inner_sub_right,real_inner_smul_right]
  have hw (j : ι) : coor M.b y j=M.l j * coor M.b Y j := by rw [hY,M.dia]
  have hq : f = coor M.b q := funext fun i => (co_syn M.b f i).symm
  rw [hq, Loc.part_sum c a d M.l (coor M.b v) (coor M.b y) (coor M.b Y)
    (coor M.b q) (coor M.b r) (fun i => h.sp.trans_le (hu i).1) hr hw] at hf
  simp only [← M.dia, parsev_sq, parsev] at hf
  have huq (x : E) : ⟪v,x⟫^2 ≤ (1-a)*⟪x,x⟫ := by
    rw [← hv,sq]
    exact real_inner_mul_inner_self_le v x
  refine ⟨q,?_⟩
  exact sub_nonneg.mp <| hf.trans <| Loc.gain_lower (h.sp.trans h.sa).le
    (huq q) (huq r) h.a1 rfl

end
end RPCD

/-! ## Unit vectors, dual vectors and a lower frame bound -/

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def dy (u v : E) : E →ₗ[ℝ] E := (innerₗ E v).smulRight u
lemma dy_apply (u v x : E) : dy u v x = ⟪v,x⟫ • u := rfl
lemma dy_pair (u v x y : E) : ⟪x,dy u v y⟫ = ⟪x,u⟫*⟪v,y⟫ := by
  rw [dy_apply, real_inner_smul_right,mul_comm]
lemma dy_sym (u : E) : (dy u u).IsSymmetric := by
  intro x y
  rw [dy_apply,dy_pair,real_inner_smul_left,real_inner_comm u x]

structure Frame (ι E : Type) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (s : ℝ) where
  u : ι → E
  w : ι → E
  unit : ∀ i, ⟪u i,u i⟫=1
  bi : ∀ i j, ⟪u i,w j⟫=if i=j then 1 else 0
  full : ∀ x, ∑ i, ⟪w i,x⟫ • u i=x
  lo : ∀ x, s*⟪x,x⟫ ≤ ∑ i, ⟪u i,x⟫^2
  dim : Module.finrank ℝ E=Fintype.card ι

namespace Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s : ℝ} (F : Frame ι E s)

def A : E →ₗ[ℝ] E := ∑ i, dy (F.u i) (F.u i)
def D (i : ι) := F.A-dy (F.u i) (F.u i)
def rev (x : E) := ∑ i, ⟪F.w i,x⟫ • F.w i

lemma A_sym : F.A.IsSymmetric := by
  intro x y
  simp only [A,LinearMap.sum_apply,sum_inner,inner_sum]
  exact Finset.sum_congr rfl fun i _ => dy_sym (F.u i) x y

lemma D_sym (i : ι) : (F.D i).IsSymmetric :=
  F.A_sym.sub (dy_sym _)

lemma A_pair (x : E) : ⟪x,F.A x⟫ = ∑ i, ⟪F.u i,x⟫^2 := by
  simp only [A,LinearMap.sum_apply,inner_sum,dy_pair,real_inner_comm x,sq]

lemma lower (x : E) : s*⟪x,x⟫ ≤ ⟪x,F.A x⟫ := by rw [F.A_pair]; exact F.lo x

lemma A_w (i : ι) : F.A (F.w i)=F.u i := by
  simp [A,LinearMap.sum_apply,dy_apply,F.bi]

lemma A_rev (x : E) : F.A (F.rev x) = x := by
  simp only [rev,map_sum,map_smul,F.A_w,F.full]

lemma rev_pair (x : E) : ⟪x,F.rev x⟫ = ∑ i, ⟪F.w i,x⟫^2 := by
  simp only [rev,inner_sum,real_inner_smul_right,real_inner_comm x,sq]

lemma D_w (i : ι) : F.D i (F.w i) = 0 := by
  simp [D,F.A_w,dy_apply,F.bi]

end Frame

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Frame
variable {s : ℝ} (F : Frame ι E s)

def topl (n s : ℝ) := s+n*(1-s)

lemma spectrum {κ : Type} [Fintype κ] (M : Modes F.A κ) (hd : Fintype.card κ=Fintype.card ι)
    (j : κ) : s ≤ M.l j ∧ M.l j ≤ topl (Fintype.card ι) s := by
  have h1 (i : κ) : s ≤ M.l i := by
    simpa only [unit_co,M.ene,mul_one] using F.lower (M.b i)
  have hsum : ∑ i, M.l i = (Fintype.card ι : ℝ) := by
    simp_rw [← M.ene,F.A_pair]
    rw [Finset.sum_comm]
    have hh (i : ι) : ∑ z, ⟪F.u i,M.b z⟫^2=1 := by
      simpa only [coor,real_inner_comm (F.u i),F.unit] using parsev_sq M.b (F.u i)
    simp [hh]
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun i => M.l i-s)
      (fun i _ => sub_nonneg.mpr (h1 i)) (Finset.mem_univ j)
  rw [Finset.sum_sub_distrib,hsum,Finset.sum_const,Finset.card_univ,hd,nsmul_eq_mul] at h
  exact ⟨h1 j,by unfold topl; linarith⟩

variable [FiniteDimensional ℝ E]

lemma chord (x : E) :
    let U := topl (Fintype.card ι) s
    0 ≤ (s+U)*⟪x,F.A x⟫-⟪F.A x,F.A x⟫-s*U*⟪x,x⟫ := by
  let M := spec F.A_sym
  have hd : Fintype.card (Fin (Module.finrank ℝ E))=Fintype.card ι := by
    rw [Fintype.card_fin,F.dim]
  dsimp only
  rw [← parsev M.b,← parsev_sq M.b,← parsev_sq M.b,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [M.dia]
  have ⟨h₀,h₁⟩ := F.spectrum M hd i
  linear_combination (coor M.b x i)^2*mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h₁)

def a (i : ι) := 1/⟪F.w i,F.w i⟫
lemma wu (i : ι) : ⟪F.w i,F.u i⟫=1 := by rw [real_inner_comm,F.bi,if_pos rfl]
lemma wsize (i : ι) : 1 ≤ ⟪F.w i,F.w i⟫ := by
  simpa only [F.unit,F.wu,mul_one] using real_inner_mul_inner_self_le (F.w i) (F.u i)

lemma a1 (i : ι) : F.a i ≤ 1 := by
  exact one_div_le_one_div_of_le zero_lt_one (F.wsize i) |>.trans (by norm_num)

lemma min_aux {n s : ℝ} (hn : 0 < n) (h : Box (1/n) s) :
    minA (1/n) s*(s+topl n s-1) ≤ s*topl n s := by
  have hp := h.sp
  have ht := h.st
  have hr := h.rt
  have h1 : 0 ≤ 1-s-19*(1/n)*(2*s-1) := by
    nlinarith [mul_le_mul_of_nonneg_left (show 2*s-1 ≤ 2*(66/125)-1 by linarith) h.rp.le]
  unfold minA topl
  have h2 : 1/n*n=1 := by field_simp
  linear_combination s/20*h1 + (19/20*s*(1-s))*h2

lemma amin (h : Box (1/(Fintype.card ι:ℝ)) s) (i : ι) :
    minA (1/(Fintype.card ι:ℝ)) s ≤ F.a i := by
  have hn : (0:ℝ) < Fintype.card ι := by
    haveI : Nonempty ι := ⟨i⟩
    positivity
  have hc := F.chord (F.w i)
  dsimp only at hc
  rw [F.A_w,F.wu,F.unit] at hc
  have hm := min_aux hn h
  have hh := h.sp.trans h.lt_min
  have hw := zero_lt_one.trans_le (F.wsize i)
  rw [a,le_div_iff₀ hw]
  have ht : 0 < s * topl (Fintype.card ι) s := by
    have := h.sp
    have : 0 < 1-s := by linarith [h.st]
    unfold topl
    positivity
  apply le_of_mul_le_mul_left _ ht
  linear_combination minA (1/(Fintype.card ι:ℝ)) s * hc + hm

end Frame

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Frame
variable {s : ℝ} (F : Frame ι E s)

variable [FiniteDimensional ℝ E]

def e (i : ι) := √(F.a i) • F.w i
lemma ap (i : ι) : 0 < F.a i := one_div_pos.mpr (zero_lt_one.trans_le (F.wsize i))

lemma ee (i : ι) : ⟪F.e i,F.e i⟫=1 := by
  rw [e,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,Real.sq_sqrt (F.ap i).le,a]
  exact div_mul_cancel₀ _ (zero_lt_one.trans_le (F.wsize i)).ne'

lemma eu (i : ι) : ⟪F.e i,F.u i⟫=√(F.a i) := by rw [e,real_inner_smul_left,F.wu,mul_one]
lemma De (i : ι) : F.D i (F.e i)=0 := by rw [e,map_smul,F.D_w,smul_zero]
lemma eD (i : ι) (y : E) : ⟪F.e i,F.D i y⟫=0 := by rw [← F.D_sym,F.De,inner_zero_left]

def W (i : ι) := LinearMap.ker (innerₗ E (F.e i))
lemma mem_W {i : ι} {x : E} : x ∈ F.W i ↔ ⟪F.e i,x⟫=0 := Iff.rfl

def skip (i : ι) (x : E) : F.W i :=
  ⟨x-⟪F.e i,x⟫ • F.e i,F.mem_W.mpr (by rw [inner_sub_right,real_inner_smul_right,F.ee,mul_one,sub_self])⟩
lemma skip_coe (i : ι) (x : E) : (F.skip i x : E)=x-⟪F.e i,x⟫ • F.e i := rfl
lemma skip_left (i : ι) (x : E) (y : F.W i) : ⟪F.skip i x,y⟫=⟪x,(y:E)⟫ := by
  rw [Submodule.coe_inner,skip_coe,inner_sub_left,real_inner_smul_left,F.mem_W.mp y.2,mul_zero,sub_zero]

lemma skip_sq (i : ι) : ⟪F.skip i (F.u i),F.skip i (F.u i)⟫=1-F.a i := by
  rw [skip_left,skip_coe,inner_sub_right,real_inner_smul_right,F.unit,real_inner_comm (F.e i),
    F.eu,← sq,Real.sq_sqrt (F.ap i).le]

def drop (i : ι) : F.W i →ₗ[ℝ] F.W i :=
  (F.D i).restrict fun x _ => F.mem_W.mpr (F.eD i x)
lemma drop_coe (i : ι) (x : F.W i) : (F.drop i x : E)=F.D i (x:E) := rfl
lemma drop_sym (i : ι) : (F.drop i).IsSymmetric := fun x y => F.D_sym i x y

lemma drop_skip (i : ι) (x : E) : (F.drop i (F.skip i x) : E)=F.D i x := by
  rw [drop_coe,skip_coe,map_sub,map_smul,F.De,smul_zero,sub_zero]

lemma A_eq (i : ι) (x : E) : F.A x=⟪F.u i,x⟫ • F.u i+F.D i x := by
  rw [D,LinearMap.sub_apply,dy_apply,add_sub_cancel]

end Frame

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Frame
variable {s : ℝ} (F : Frame ι E s)
variable [FiniteDimensional ℝ E]

lemma quadratic (i : ι) (t : ℝ) (y : E) (hy : ⟪F.e i,y⟫=0) :
    0 ≤ (F.a i-s)*t^2+2*√(F.a i)*⟪F.u i,y⟫*t+(⟪y,F.D i y⟫-s*⟪y,y⟫+⟪F.u i,y⟫^2) := by
  have h := F.lower (t • F.e i+y)
  rw [F.A_eq i,map_add,map_smul,F.De,smul_zero,zero_add] at h
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (F.e i) y,real_inner_comm (F.e i) (F.u i),real_inner_comm (F.u i) y,F.eu,
    F.ee,hy,F.eD] at h
  linear_combination h + t^2 * Real.sq_sqrt (F.ap i).le

lemma reserve_aux {a b z L : ℝ} (ha : s<a) (hb : b^2=a)
    (h : ∀ t : ℝ, 0 ≤ (a-s)*t^2+2*b*z*t+L) :
    s*z^2 ≤ (a-s)*(L-z^2) := by
  have ht := sub_pos.mpr ha
  have hh := h (-b*z/(a-s))
  field_simp at hh
  linear_combination hh - z^2*hb

lemma reserve (i : ι) (ha : s < F.a i) :
    Reserve (F.drop i) s (F.a i) (F.skip i (F.u i)) := by
  intro y
  rw [F.skip_left, Submodule.coe_inner, F.drop_coe, Submodule.coe_inner]
  have hh (t : ℝ) := F.quadratic i t y (F.mem_W.mp y.2)
  simpa only [add_sub_cancel_right] using reserve_aux ha (Real.sq_sqrt (F.ap i).le) hh

end Frame

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Frame
variable {s : ℝ} (F : Frame ι E s)
variable [FiniteDimensional ℝ E]

theorem locate {c : ℝ} (i : ι) (hc : Loc.Good s c (F.a i)) (x : E) :
    ∃ (d z : ℝ) (y q : E), x=(d+⟪F.u i,y⟫) • F.u i+y ∧ ⟪F.e i,y⟫=0 ∧ ⟪F.e i,q⟫=0 ∧
      let r := q-(3/2:ℝ) • F.D i q
      c*⟪x,F.rev x⟫ ≤ (1-c^2/4)*(2*⟪x,x⟫-⟪F.u i,x⟫^2)
        +Loc.gain c (F.a i) d z ⟪F.u i,q⟫ ⟪y,q⟫ ⟪F.u i,r⟫ ⟪y,r⟫ ⟪q,q⟫ ⟪r,r⟫
          ⟪q,F.D i q⟫ ⟪F.D i q,F.D i q⟫ := by
  let Y := F.rev x
  let y := F.drop i (F.skip i Y)
  let t := ⟪F.u i,Y⟫
  let d := t-⟪F.u i,(y:E)⟫
  have hx : x=t • F.u i+(y:E) := by
    dsimp only [y,t]
    rw [F.drop_skip,← F.A_eq]
    exact (F.A_rev _).symm
  have he : d+⟪F.u i,(y:E)⟫=t := sub_add_cancel _ _
  obtain ⟨q,hq⟩ := reserve_step (spec (F.drop_sym i)) hc (F.reserve i hc.sa)
    (F.skip_sq i) d y (F.skip i Y) rfl
  refine ⟨d,Loc.g c (F.a i)*d,y,q,by rw [he,hx],F.mem_W.mp y.2,F.mem_W.mp q.2,?_⟩
  have e1 : ⟪x,F.rev x⟫=t^2+⟪y,F.skip i Y⟫ := by
    change ⟪x,Y⟫=_
    rw [real_inner_comm (F.skip i Y),F.skip_left,hx,inner_add_left,real_inner_smul_left,
      real_inner_comm Y (y:E)]
    exact congrArg (fun u => u + ⟪Y,(y:E)⟫) (sq t).symm
  have e2 : 2*⟪x,x⟫-⟪F.u i,x⟫^2 =
      d^2+4*d*⟪F.u i,(y:E)⟫+2*⟪F.u i,(y:E)⟫^2+2*⟪y,y⟫ := by
    rw [hx,Submodule.coe_inner]
    simp only [d,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm (F.u i) (y:E),F.unit]
    ring
  dsimp only at hq ⊢
  rw [F.skip_left,he,F.skip_left,F.skip_left] at hq
  rw [e1,e2]
  exact hq

end Frame

end
end RPCD

/-! ## Symmetric tensors and the projections induced by a coordinate update -/

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped TensorProduct

def ev : TensorProduct ℝ E E →ₗ[ℝ] E →ₗ[ℝ] E :=
  TensorProduct.lift (LinearMap.mk₂ ℝ dy
    (by intros; ext; simp only [LinearMap.add_apply,dy_apply,smul_add])
    (by intros; ext; rw [LinearMap.smul_apply,dy_apply,dy_apply,smul_comm])
    (by intros; ext; simp only [LinearMap.add_apply,dy_apply,inner_add_left,add_smul])
    (by intros; ext; simp only [LinearMap.smul_apply,dy_apply,real_inner_smul_left,mul_smul]))

lemma ev_pure (u v : E) : ev (u ⊗ₜ[ℝ] v) = dy u v := by
  rw [ev,TensorProduct.lift.tmul]
  rfl

lemma ev_pair (X : TensorProduct ℝ E E) (x y : E) : ⟪x,ev X y⟫=⟪x ⊗ₜ[ℝ] y,X⟫ := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => rw [ev_pure,dy_pair,TensorProduct.inner_tmul,real_inner_comm y]
  | add u v hu hv => rw [map_add,LinearMap.add_apply,inner_add_right,inner_add_right,hu,hv]

def Sym (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Submodule ℝ (TensorProduct ℝ E E) where
  carrier := {X | (ev X).IsSymmetric}
  zero_mem' := by intro x y; simp
  add_mem' := by
    intro x y hx hy
    change (ev (x+y)).IsSymmetric
    rw [map_add]
    exact LinearMap.IsSymmetric.add hx hy
  smul_mem' := by
    intro c x hx u v
    rw [map_smul,LinearMap.smul_apply,LinearMap.smul_apply,
      real_inner_smul_left,real_inner_smul_right]
    exact congrArg (c * ·) ((show (ev x).IsSymmetric from hx) u v)

def act : Sym E →ₗ[ℝ] E →ₗ[ℝ] E := ev.comp (Sym E).subtype

lemma act_sym (X : Sym E) : (act X).IsSymmetric := X.2

lemma act_ext {X Y : Sym E} (h : ∀ x, act X x = act Y x) : X=Y := by
  apply Subtype.ext
  apply ext_inner_left ℝ
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => rw [← ev_pair,← ev_pair]; exact congrArg (⟪u,·⟫) (h v)
  | add u v hu hv => rw [inner_add_left,inner_add_left,hu,hv]

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped TensorProduct

def fold (u v : E) : Sym E :=
  ⟨((1/2:ℝ) • (u ⊗ₜ[ℝ] v + v ⊗ₜ[ℝ] u)), by
    change (ev ((1/2:ℝ) • (u ⊗ₜ[ℝ] v + v ⊗ₜ[ℝ] u))).IsSymmetric
    intro x y
    simp only [map_smul,map_add,ev_pure,LinearMap.smul_apply,LinearMap.add_apply,
      real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,dy_apply,
      real_inner_comm x,real_inner_comm y]
    ring⟩

lemma fold_apply (u v x : E) : act (fold u v) x =
    (1/2:ℝ) • (⟪v,x⟫ • u+⟪u,x⟫ • v) := by
  change ev ((1/2:ℝ) • (u ⊗ₜ[ℝ] v + v ⊗ₜ[ℝ] u)) x=_
  rw [map_smul,map_add,ev_pure,ev_pure,LinearMap.smul_apply,LinearMap.add_apply,
    dy_apply,dy_apply]

def vee (u : E) : E →ₗ[ℝ] Sym E where
  toFun := fold u
  map_add' := by
    intro x y
    apply act_ext
    intro t
    rw [map_add,LinearMap.add_apply,fold_apply,fold_apply,fold_apply,inner_add_left]
    module
  map_smul' := by
    intro c x
    apply act_ext
    intro t
    simp only [RingHom.id_apply,map_smul,LinearMap.smul_apply,fold_apply,real_inner_smul_left]
    module

lemma vee_apply (u v x : E) : act (vee u v) x =
    (1/2:ℝ) • (⟪v,x⟫ • u+⟪u,x⟫ • v) := fold_apply _ _ _

lemma vee_pair (u v : E) (X : Sym E) : ⟪vee u v,X⟫=⟪v,act X u⟫ := by
  rw [Submodule.coe_inner]
  change ⟪(1/2:ℝ) • (u ⊗ₜ[ℝ] v + v ⊗ₜ[ℝ] u),X.val⟫=_
  refine (real_inner_smul_left (u ⊗ₜ[ℝ] v + v ⊗ₜ[ℝ] u) X.val (1/2)).trans ?_
  rw [inner_add_left,← ev_pair,← ev_pair]
  change (1/2:ℝ)*(⟪u,act X v⟫+⟪v,act X u⟫)=_
  rw [← act_sym X,real_inner_comm v]
  ring

lemma vee_self (u x : E) : act (vee u u) x=⟪u,x⟫ • u := by
  rw [vee_apply]
  module

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure OP (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  D : E →ₗ[ℝ] E
  sym : D.IsSymmetric
  idem : ∀ x, D (D x) = D x

lemma OP.self (P : OP E) (x y : E) : ⟪P.D x,P.D y⟫=⟪x,P.D y⟫ := by
  rw [P.sym,P.idem]

lemma OP.norm (P : OP E) (x : E) : ⟪P.D x,P.D x⟫ ≤ ⟪x,x⟫ := by
  have h : 0 ≤ ⟪x-P.D x,x-P.D x⟫ := real_inner_self_nonneg
  rw [inner_sub_left,inner_sub_right,inner_sub_right,P.sym,P.self] at h
  rw [P.self]
  linarith

def cut (u : E) : Sym E →ₗ[ℝ] Sym E where
  toFun X := vee u ((2:ℝ) • act X u - ⟪u,act X u⟫ • u)
  map_add' := by
    intro x y
    simp only [map_add,LinearMap.add_apply,inner_add_right]
    rw [← map_add]
    congr 1
    module
  map_smul' := by
    intro c x
    simp only [map_smul,LinearMap.smul_apply,RingHom.id_apply,real_inner_smul_right]
    rw [← map_smul (vee u)]
    congr 1
    module

lemma cut_def (u : E) (X : Sym E) : cut u X = vee u ((2:ℝ) • act X u - ⟪u,act X u⟫ • u) := rfl

lemma cut_pair (u : E) (X Y : Sym E) :
    ⟪cut u X,Y⟫=2*⟪act X u,act Y u⟫-⟪u,act X u⟫*⟪u,act Y u⟫ := by
  rw [cut_def,vee_pair,inner_sub_left,real_inner_smul_left,real_inner_smul_left]

lemma cut_sym (u : E) : LinearMap.IsSymmetric (𝕜:=ℝ) (E:=↥(Sym E)) (cut u) := by
  intro X Y
  rw [cut_pair,real_inner_comm (cut u Y),cut_pair,real_inner_comm (act X u) (act Y u),mul_comm ⟪u,act Y u⟫]

lemma cut_fix (u : E) (hu : ⟪u,u⟫=1) (X : Sym E) : act (cut u X) u=act X u := by
  rw [cut_def,vee_apply,inner_sub_left,real_inner_smul_left,real_inner_smul_left,hu,
    real_inner_comm u]
  module

def block (u : E) (hu : ⟪u,u⟫=1) : OP (Sym E) :=
  ⟨cut u,cut_sym u,fun x => by rw [cut_def u (cut u x),cut_fix u hu,← cut_def]⟩

lemma cut_norm (u : E) (hu : ⟪u,u⟫=1) (X : Sym E) :
    ⟪cut u X,cut u X⟫ = 2*⟪act X u,act X u⟫-⟪u,act X u⟫^2 := by
  rw [cut_pair,cut_fix u hu,sq]

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {u e y q : E}
def trial (e : E) (z : ℝ) (q : E) := vee e (z • e+q)
lemma trial_u (he : ⟪e,u⟫=0) (z : ℝ) (q : E) :
    act (trial e z q) u = (1/2:ℝ) • ⟪u,q⟫ • e := by
  rw [trial,vee_apply,inner_add_left,real_inner_smul_left,he,real_inner_comm u q]
  module

lemma cut_trial (he : ⟪e,u⟫=0) (z : ℝ) (q : E) :
    cut u (trial e z q)=vee e (dy u u q) := by
  apply ext_inner_right ℝ
  intro X
  rw [cut_pair,trial_u he,vee_pair,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_right,real_inner_comm e u,he,
    dy_apply,real_inner_smul_left,← act_sym X,real_inner_comm u (act X e)]
  ring

lemma trial_pair (he : ⟪e,e⟫=1) (hq : ⟪e,q⟫=0) (hy : ⟪e,y⟫=0) (z b : ℝ) :
    ⟪trial e z q, trial e b y⟫=z*b+⟪q,y⟫/2 := by
  rw [trial,trial,vee_pair,vee_apply]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm e q,real_inner_comm e y,he,hq,hy]
  ring

lemma trial_cut {a : ℝ} (ha : 0 ≤ a) (he : ⟪e,e⟫=1) (hu : ⟪u,u⟫=1)
    (he' : ⟪e,u⟫=√a) (hq : ⟪e,q⟫=0) (z : ℝ) :
    ⟪cut u (trial e z q),cut u (trial e z q)⟫=Loc.proj a z ⟪u,q⟫ ⟪q,q⟫ := by
  rw [cut_norm u hu,trial,vee_apply,Loc.proj]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm e u,real_inner_comm u q,real_inner_comm e q,he,he',hq]
  ring_nf
  simp only [show √a ^ 4=a^2 by rw [show 4=2*2 by rfl,pow_mul,Real.sq_sqrt ha],
    show √a ^ 3=a*√a by rw [pow_succ,Real.sq_sqrt ha],Real.sq_sqrt ha]
  ring

lemma trial_mix {a : ℝ} (ha : 0 ≤ a) (he : ⟪e,e⟫=1) (hu : ⟪u,u⟫=1)
    (he' : ⟪e,u⟫=√a) (hq : ⟪e,q⟫=0) (hy : ⟪e,y⟫=0) {X : Sym E} {d : ℝ}
    (hx : act X u=(d+⟪u,y⟫) • u+y) (z : ℝ) :
    ⟪cut u X,trial e z q⟫=Loc.mix a d z ⟪u,q⟫ ⟪y,q⟫ := by
  rw [cut_pair,trial,vee_apply,hx,Loc.mix]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm e u,real_inner_comm u q,real_inner_comm e y,he,he',hu,hq,hy]
  linear_combination z*d*Real.sq_sqrt ha

lemma trial_eta (e q p : E) (z : ℝ) :
    trial e z q-(3/2:ℝ) • vee e p = trial e z (q-(3/2:ℝ) • p) := by
  rw [trial,trial,← map_smul,← map_sub,add_sub_assoc]

lemma vee_zero (e p : E) : trial e 0 p=vee e p := by simp [trial]

end
end RPCD

/-! ## Local trial tensors and summation over the dual frame -/

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Frame
variable {s : ℝ} (F : Frame ι E s)

def sweepD (i : ι) := block (F.u i) (F.unit i)

end Frame

def tail (P : ι → OP E) (i : ι) : E →ₗ[ℝ] E :=
  ∑ j ∈ Finset.univ.erase i, (P j).D

def burden (x y : E) := ⟪x,x⟫/2+5/8*⟪x,y⟫+3/8*⟪y,y⟫
def income (c : ℝ) (P : OP E) (X x y : E) :=
  let b := P.D X
  let r := x-(3/2:ℝ) • y
  ⟪b,b⟫+⟪b,x⟫-burden x y + ⟪P.D x,P.D x⟫/4
    -⟪c • b-P.D r,c • b-P.D r⟫/4

lemma income_eq (c : ℝ) (P : OP E) (X x y : E) :
    let b := P.D X
    let r := x-(3/2:ℝ) • y
    income c P X x y =
      (1-c^2/4)*⟪b,b⟫+(⟪b,x⟫+c/2*⟪b,r⟫-burden x y+
        (⟪P.D x,P.D x⟫-⟪P.D r,P.D r⟫)/4) := by
  dsimp only [income]
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm (P.D X) (P.D (x-(3/2:ℝ) • y)),
    ← P.sym (P.D X) (x-(3/2:ℝ) • y),P.idem]
  ring

namespace Frame
variable {s : ℝ} (F : Frame ι E s) [FiniteDimensional ℝ E]

lemma D_alt (i : ι) :
    F.D i = ∑ j ∈ Finset.univ.erase i, dy (F.u j) (F.u j) := by
  rw [D,A,Finset.sum_erase_eq_sub (Finset.mem_univ i)]

lemma e_off (i j : ι) (h : j ≠ i) : ⟪F.e i,F.u j⟫=0 := by
  rw [e,real_inner_smul_left,real_inner_comm,F.bi,if_neg h,mul_zero]

lemma other (i : ι) (z : ℝ) (q : E) :
    tail F.sweepD i (trial (F.e i) z q)=vee (F.e i) (F.D i q) := by
  rw [tail,F.D_alt,LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  exact cut_trial (F.e_off i j (Finset.mem_erase.mp hj).1) z q

lemma trial_burden (i : ι) (z : ℝ) (q : E) (hq : ⟪F.e i,q⟫=0) :
    burden (trial (F.e i) z q) (vee (F.e i) (F.D i q)) =
      Loc.charge z ⟪q,q⟫ ⟪q,F.D i q⟫ ⟪F.D i q,F.D i q⟫ := by
  rw [← vee_zero,burden,trial_pair (F.ee i) hq hq,trial_pair (F.ee i) hq (F.eD i q),
    trial_pair (F.ee i) (F.eD i q) (F.eD i q),Loc.charge]
  ring

theorem single (i : ι) {c : ℝ} (hc : Loc.Good s c (F.a i)) (X : Sym E) :
    ∃ ξ, c*⟪act X (F.u i),F.rev (act X (F.u i))⟫ ≤
      income c (F.sweepD i) X ξ (tail F.sweepD i ξ) := by
  obtain ⟨d,z,y,q,hx,hy,hq,hh⟩ := F.locate i hc (act X (F.u i))
  refine ⟨trial (F.e i) z q,?_⟩
  have hr : ⟪F.e i,q-(3/2:ℝ) • F.D i q⟫=0 := by
    rw [inner_sub_right,real_inner_smul_right,F.eD,hq,mul_zero,sub_zero]
  rw [F.other,income_eq]
  dsimp only [sweepD,block]
  have hp := (F.ap i).le
  have he := F.ee i
  have hu := F.unit i
  have hv := F.eu i
  rw [trial_eta,cut_norm _ hu,trial_mix hp he hu hv hq hy hx,
    trial_mix hp he hu hv hr hy hx,trial_cut hp he hu hv hq,trial_cut hp he hu hv hr,
    F.trial_burden i z q hq]
  exact hh

end Frame

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Frame
variable {s : ℝ} (F : Frame ι E s)

lemma trace_pair (X Y : TensorProduct ℝ E E) :
    ⟪X,Y⟫ = ∑ i, ⟪ev X (F.u i),ev Y (F.w i)⟫ := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add,LinearMap.add_apply,inner_add_left,Finset.sum_add_distrib,hx,hy]
  | tmul a b =>
    rw [ev_pure,← ev_pair]
    have ht : ∑ i, ⟪b,F.u i⟫ • F.w i=b := by
      apply ext_inner_right ℝ
      intro z
      have he := congrArg (fun t => ⟪b,t⟫) (F.full z)
      simp only [inner_sum,real_inner_smul_right] at he
      rw [← he,sum_inner]
      simp only [real_inner_smul_left,mul_comm]
    calc
      _ = ⟪a,ev Y (∑ i, ⟪b,F.u i⟫ • F.w i)⟫ := by rw [ht]
      _ = _ := by simp only [map_sum,map_smul,inner_sum,real_inner_smul_right,dy_apply,real_inner_smul_left]

def coef (X : Sym E) (i j : ι) := ⟪F.w j,act X (F.u i)⟫

lemma trace_sym (X : Sym E) :
    ⟪X,X⟫ = ∑ i, ∑ j, F.coef X i j * F.coef X j i := by
  refine (F.trace_pair X.val X.val).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  change ⟪act X (F.u i),act X (F.w i)⟫=_
  conv_lhs => lhs; rw [← F.full (act X (F.u i))]
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_left,← act_sym X (F.u j),real_inner_comm (F.w i)]
  rfl

lemma tr_bound (X : Sym E) :
    ⟪X,X⟫ ≤ ∑ i, ⟪act X (F.u i),F.rev (act X (F.u i))⟫ := by
  let f := F.coef X
  rw [F.trace_sym]
  simp_rw [F.rev_pair]
  change ∑ i, ∑ j, f i j*f j i ≤ ∑ i, ∑ j, f i j^2
  have he : ∑ i, ∑ j, f i j^2 = ∑ i, ∑ j, f j i^2 := Finset.sum_comm
  have hh : 0 ≤ ∑ i, ∑ j, (f i j^2+f j i^2-2*(f i j*f j i)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by nlinarith [sq_nonneg (f i j-f j i)]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at hh
  linarith

theorem aggregate [FiniteDimensional ℝ E] (h : Box (1/(Fintype.card ι:ℝ)) s) (X : Sym E) :
    let c := rateC (1/(Fintype.card ι:ℝ)) s
    ∃ ξ : ι → Sym E, c*⟪X,X⟫ ≤ ∑ i, income c (F.sweepD i) X (ξ i) (tail F.sweepD i (ξ i)) := by
  choose ξ hξ using fun i => F.single i (Loc.good_of_box h (F.amin h i) (F.a1 i)) X
  exact ⟨ξ, (mul_le_mul_of_nonneg_left (F.tr_bound X) h.coef_pos.le).trans <|
    (Finset.mul_sum _ _ _).le.trans (Finset.sum_le_sum fun i _ => hξ i)⟩

end Frame

end
end RPCD

/-! ## Static quadratic forms and elimination at their stationary point -/

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Net (E H : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  U : H →ₗ[ℝ] E
  S : E →ₗ[ℝ] H
  V : OP H
  T : H →ₗ[ℝ] H
  adj : ∀ x y, ⟪U x,y⟫=⟪x,S y⟫
  sym : T.IsSymmetric
  nn : ∀ x, 0 ≤ ⟪x,T x⟫
  fix : ∀ y, V.D (S y)=S y

namespace Net
variable (N : Net E H)
def G := N.S.comp N.U
def K := LinearMap.id - (3/2:ℝ) • N.T
def M := (1/2:ℝ) • (LinearMap.id : H →ₗ[ℝ] H)+(5/8:ℝ) • N.T+
  (3/8:ℝ) • N.T.comp N.T
def C := N.V.D.comp N.K
def Ct := N.K.comp N.V.D

lemma rev (x : E) (y : H) : ⟪N.S x,y⟫=⟪x,N.U y⟫ := by
  rw [real_inner_comm,← N.adj,real_inner_comm]

lemma gram (x y : H) : ⟪x,N.G y⟫=⟪N.U x,N.U y⟫ := (N.adj _ _).symm
lemma gs : N.G.IsSymmetric := by
  intro x y
  rw [N.gram,real_inner_comm y,N.gram,real_inner_comm]

lemma k (x : H) : N.K x=x-(3/2:ℝ) • N.T x := rfl
lemma ks : N.K.IsSymmetric := by
  intro x y
  rw [N.k,N.k,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,N.sym]

lemma cs (x y : H) : ⟪N.C x,y⟫=⟪x,N.Ct y⟫ := by
  rw [C,Ct,LinearMap.comp_apply,LinearMap.comp_apply,N.V.sym,N.ks]

lemma m (x : H) : N.M x=(1/2:ℝ) • x+(5/8:ℝ) • N.T x+(3/8:ℝ) • N.T (N.T x) := rfl
lemma ms : N.M.IsSymmetric := by
  intro x y
  rw [N.m,N.m]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  rw [N.sym x y,N.sym (N.T x) y,N.sym x (N.T y)]

lemma burdenM (x : H) : ⟪x,N.M x⟫=burden x (N.T x) := by
  rw [N.m,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,← N.sym x (N.T x),burden]
  ring

lemma m_le (x : H) : ⟪x,x⟫/2 ≤ ⟪x,N.M x⟫ := by
  rw [N.burdenM,burden]
  linarith only [N.nn x,real_inner_self_nonneg (x:=N.T x)]
end Net

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Col (ι E : Type) := PiLp 2 (fun _ : ι => E)
variable {ι : Type} [Fintype ι]

def col (f : ι → E) : Col ι E := WithLp.toLp 2 f
lemma col_at (f : ι → E) (i : ι) : col f i=f i := rfl
lemma col_pair (x y : Col ι E) : ⟪x,y⟫=∑ i, ⟪x i,y i⟫ := PiLp.inner_apply _ _

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def diagL (f : ι → E →ₗ[ℝ] H) : Col ι E →ₗ[ℝ] Col ι H where
  toFun x := col fun i => f i (x i)
  map_add' x y := PiLp.ext fun i => (f i).map_add _ _
  map_smul' c x := PiLp.ext fun i => (f i).map_smul _ _

lemma diagL_at (f : ι → E →ₗ[ℝ] H) (x : Col ι E) (i : ι) :
    diagL f x i=f i (x i) := rfl

def collect (f : ι → E →ₗ[ℝ] H) : E →ₗ[ℝ] Col ι H where
  toFun x := col fun i => f i x
  map_add' x y := PiLp.ext fun i => (f i).map_add _ _
  map_smul' c x := PiLp.ext fun i => (f i).map_smul _ _
lemma collect_at (f : ι → E →ₗ[ℝ] H) (x : E) (i : ι) :
    collect f x i=f i x := rfl

def gather (f : ι → E →ₗ[ℝ] H) : Col ι E →ₗ[ℝ] H where
  toFun x := ∑ i, f i (x i)
  map_add' x y := by simp only [PiLp.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' c x := by simp only [PiLp.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply]
lemma gather_at (f : ι → E →ₗ[ℝ] H) (x : Col ι E) :
    gather f x=∑ i, f i (x i) := rfl

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (P : ι → OP E)
lemma tail_apply (i : ι) (x : E) :
    tail P i x=∑ j ∈ Finset.univ.erase i, (P j).D x := LinearMap.sum_apply _ _ _
lemma tail_sym (i : ι) (x y : E) :
    ⟪tail P i x,y⟫=⟪x,tail P i y⟫ := by
  rw [tail_apply,tail_apply,sum_inner,inner_sum]
  exact Finset.sum_congr rfl fun j _ => (P j).sym x y

def diagOP : OP (Col ι E) where
  D := diagL (fun i => (P i).D)
  sym := by
    intro x y
    rw [col_pair,col_pair]
    exact Finset.sum_congr rfl fun i _ => (P i).sym (x i) (y i)
  idem x := PiLp.ext fun i => (P i).idem (x i)

def systemN : Net E (Col ι E) where
  U := gather (fun i => (P i).D)
  S := collect (fun i => (P i).D)
  V := diagOP P
  T := diagL (tail P)
  adj x y := by
    rw [gather_at,sum_inner,col_pair]
    exact Finset.sum_congr rfl fun i _ => (P i).sym (x i) y
  sym := by
    intro x y
    rw [col_pair,col_pair]
    exact Finset.sum_congr rfl fun i _ => tail_sym P i (x i) (y i)
  nn x := by
    rw [col_pair]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [diagL_at,tail_apply,inner_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [← (P j).self]
    exact real_inner_self_nonneg
  fix y := PiLp.ext fun i => (P i).idem y

def Feasible {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : Net E H) (c : ℝ) :=
  ∀ L : E, ∃ ξ : H, c*⟪L,L⟫ ≤
    ⟪N.S L,N.S L⟫ + ⟪N.S L,ξ⟫ - ⟪ξ,N.M ξ⟫ + ⟪N.V.D ξ,N.V.D ξ⟫/4
       - ⟪c • N.S L-N.C ξ,c • N.S L-N.C ξ⟫/4

lemma from_income {c : ℝ} (h : ∀ L, ∃ ξ : ι → E,
    c*⟪L,L⟫ ≤ ∑ i, income c (P i) L (ξ i) (tail P i (ξ i))) :
    Feasible (systemN P) c := by
  intro L
  obtain ⟨ξ,hξ⟩ := h L
  refine ⟨col ξ,hξ.trans_eq ?_⟩
  rw [Net.burdenM]
  simp only [income,burden,col_pair,PiLp.sub_apply,PiLp.smul_apply,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div]
  rfl

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Net
variable (N : Net E H) {c : ℝ}

def sys (c : ℝ) : H × H × H →ₗ[ℝ] H × H × H where
  toFun v := let (p,x,z) := v
    (p+(1/2:ℝ) • N.G p-(1/2:ℝ) • N.V.D x+N.G z,
     N.M x-(1/2:ℝ) • N.V.D p-N.Ct z, (4:ℝ) • z + c • N.G z-N.G p+N.C x)
  map_add' := by
    rintro ⟨p,x,z⟩ ⟨q,y,w⟩
    simp only [Prod.mk_add_mk,map_add,Prod.mk.injEq]
    constructor
    · module
    constructor <;> module
  map_smul' := by
    rintro b ⟨p,x,z⟩
    simp only [Prod.smul_mk,map_smul,RingHom.id_apply,Prod.mk.injEq]
    constructor
    · module
    constructor <;> module

lemma sys_apply (c : ℝ) (p x z : H) : N.sys c (p,x,z) =
    (p+(1/2:ℝ) • N.G p-(1/2:ℝ) • N.V.D x+N.G z,
     N.M x-(1/2:ℝ) • N.V.D p-N.Ct z, (4:ℝ) • z + c • N.G z-N.G p+N.C x) := rfl

lemma quadratic (c : ℝ) (p x z : H) :
    let v := N.sys c (p,x,z)
    ⟪p,v.1⟫ + ⟪x,v.2.1⟫ + ⟪z,v.2.2⟫ =
      ⟪p,p⟫+⟪N.U p,N.U p⟫/2-⟪x,N.V.D p⟫ + ⟪x,N.M x⟫ +
        4*⟪z,z⟫+c*⟪N.U z,N.U z⟫ := by
  dsimp only [sys_apply]
  simp only [inner_add_right,inner_sub_right,real_inner_smul_right,N.gram]
  rw [← N.V.sym p x,real_inner_comm x (N.V.D p),
    ← N.cs,real_inner_comm z (N.C x),real_inner_comm (N.U p) (N.U z)]
  ring

lemma pos_max (p x : H) :
    ⟪p,p⟫/4+⟪x,x⟫/6 ≤ ⟪p,p⟫-⟪x,N.V.D p⟫+⟪x,N.M x⟫ := by
  have h : 0 ≤ ⟪(2:ℝ) • x-(3:ℝ) • N.V.D p,(2:ℝ) • x-(3:ℝ) • N.V.D p⟫ := real_inner_self_nonneg
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm x (N.V.D p)] at h
  linarith only [h,N.V.norm p,N.m_le x]

lemma sys_inj (hc : 0 ≤ c) : Function.Injective (N.sys c) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨p,x,z⟩ h
  have h1 := N.quadratic c p x z
  rw [h] at h1
  simp only [Prod.fst_zero,Prod.snd_zero,inner_zero_right,add_zero] at h1
  have h2 : ⟪p,p⟫/4+⟪x,x⟫/6+4*⟪z,z⟫ ≤ 0 := by
    linarith only [h1,N.pos_max p x,real_inner_self_nonneg (x:=N.U p),
      mul_nonneg hc (real_inner_self_nonneg (x:=N.U z))]
  have hp := real_inner_self_nonneg (x:=p)
  have hx := real_inner_self_nonneg (x:=x)
  have hz := real_inner_self_nonneg (x:=z)
  rw [Prod.mk_eq_zero,Prod.mk_eq_zero,← inner_self_eq_zero (𝕜:=ℝ) (x:=p),
    ← inner_self_eq_zero (𝕜:=ℝ) (x:=x),← inner_self_eq_zero (𝕜:=ℝ) (x:=z)]
  constructor
  · linarith
  constructor <;> linarith

theorem solve [FiniteDimensional ℝ H] (hc : 0 ≤ c) (X : E) :
    ∃ p x z : H, N.sys c (p,x,z)=(N.S X,0,0) := by
  obtain ⟨⟨p,x,z⟩,he⟩ := LinearMap.surjective_of_injective (N.sys_inj hc) (N.S X,0,0)
  exact ⟨p,x,z,he⟩

end Net

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Net
variable (N : Net E H) {c : ℝ}

lemma m_square (x y : H) :
    2*⟪N.M x,y⟫-⟪y,N.M y⟫-⟪N.V.D x,N.V.D y⟫/2+⟪N.V.D y,N.V.D y⟫/4
    ≤ ⟪N.M x,x⟫-⟪N.V.D x,N.V.D x⟫/4 := by
  have h : ⟪N.V.D (x-y),N.V.D (x-y)⟫/4 ≤ ⟪x-y,N.M (x-y)⟫ := by
    linarith only [N.V.norm (x-y),N.m_le (x-y), real_inner_self_nonneg (x:=x-y)]
  simp only [map_sub,inner_sub_left,inner_sub_right] at h
  rw [← N.ms x y,real_inner_comm (N.M x) y,real_inner_comm (N.V.D x) (N.V.D y),
    real_inner_comm (N.M x) x] at h
  linarith only [h]

lemma max_primal (w p x y z : H) (hw : N.V.D w=w)
    (hp : p=w+(1/2:ℝ) • N.V.D x) (hx : N.M x=(1/2:ℝ) • N.V.D p+N.Ct z) :
    ⟪w,w⟫+⟪w,y⟫-⟪y,N.M y⟫+⟪N.V.D y,N.V.D y⟫/4+2*⟪z,N.C y⟫ ≤
      ⟪w,p⟫+⟪z,N.C x⟫ := by
  have e (v : H) : ⟪N.M x,v⟫=⟪w,v⟫/2+⟪N.V.D x,N.V.D v⟫/4+⟪z,N.C v⟫ := by
    rw [hx,hp,map_add,hw,map_smul,N.V.idem,inner_add_left,real_inner_smul_left,inner_add_left,
      real_inner_smul_left,N.V.self,← N.V.sym x v,real_inner_comm v (N.Ct z),← N.cs,real_inner_comm z]
    ring
  have h := N.m_square x y
  rw [e x,e y] at h
  rw [hp,inner_add_right,real_inner_smul_right,← N.V.sym w x,hw]
  linarith only [h]

lemma min_dual (d z : H) :
    -⟪d,d⟫/4 ≤ 4*⟪z,z⟫-2*⟪z,d⟫ := by
  have h : 0 ≤ ⟪d-(4:ℝ) • z,d-(4:ℝ) • z⟫ := real_inner_self_nonneg
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm z d] at h
  linarith only [h]

lemma apply_feasible (hf : Feasible N c) (L : E) (p x z : H)
    (hp : p=N.S L+(1/2:ℝ) • N.V.D x)
    (hx : N.M x=(1/2:ℝ) • N.V.D p+N.Ct z)
    (hz : (4:ℝ) • z+c • N.G z=N.G p-N.C x) :
    c*⟪L+N.U z,L+N.U z⟫ ≤ ⟪L+N.U z,N.U p⟫ := by
  obtain ⟨y,hy⟩ := hf L
  have h1 := N.max_primal (N.S L) p x y z (N.fix _) hp hx
  have h2 := min_dual (c • N.S L-N.C y) z
  have h3 := congrArg (fun t => ⟪z,t⟫) hz
  rw [inner_add_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    N.gram,N.gram] at h3
  rw [inner_sub_right z,real_inner_smul_right z,← N.adj z,real_inner_comm L (N.U z)] at h2
  rw [N.rev L p] at h1
  rw [inner_add_left,inner_add_left,inner_add_right,inner_add_right,real_inner_comm L (N.U z)]
  linarith only [h1,h2,h3,hy]

lemma complete (X a : E) (hc : 0 ≤ c)
    (h : c*⟪X-(1/2:ℝ) • a,X-(1/2:ℝ) • a⟫ ≤ ⟪X-(1/2:ℝ) • a,a⟫) :
    2*c/(2+c)*⟪X,X⟫ ≤ ⟪a,X⟫ := by
  have hh : 0 ≤ ⟪(2+c) • a-(2*c) • X,(2+c) • a-(2*c) • X⟫ := real_inner_self_nonneg
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm X a] at h hh ⊢
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : (0:ℝ)<2+c)]
  linear_combination (2+c)*h + hh/4

end Net

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Net
variable (N : Net E H) {c : ℝ}

def achieved (X : E) (p x z : H) (c : ℝ) :=
  2*⟪N.U p,X⟫-⟪N.U p,N.U p⟫/2-⟪p,p⟫+⟪x,N.V.D p⟫-⟪x,N.M x⟫-
    (4*⟪z,z⟫+c*⟪N.U z,N.U z⟫)

theorem landing [FiniteDimensional ℝ H] (hf : Feasible N c) (hc : 0 ≤ c) (X : E) :
    ∃ p x z : H, (4:ℝ) • z+c • N.G z=N.G p-N.C x ∧
      2*c/(2+c)*⟪X,X⟫ ≤ N.achieved X p x z c := by
  obtain ⟨p,x,z,hh⟩ := N.solve hc X
  have h := N.quadratic c p x z
  rw [hh] at h
  simp only [inner_zero_right,add_zero,← N.adj] at h
  rw [sys_apply,Prod.mk.injEq,Prod.mk.injEq] at hh
  obtain ⟨hp,hx,hz⟩ := hh
  have hz' : (4:ℝ) • z+c • N.G z=N.G p-N.C x := by
    rw [eq_sub_iff_add_eq]
    exact sub_eq_zero.mp (by rw [← hz]; abel)
  refine ⟨p,x,z,hz',?_⟩
  have hv : N.achieved X p x z c=⟪N.U p,X⟫ := by unfold achieved; linarith only [h]
  rw [hv]
  apply complete X (N.U p) hc
  have he := N.apply_feasible hf (X-(1/2:ℝ) • N.U p-N.U z) p x z (by
    rw [map_sub,map_sub,map_smul,← hp]
    change p = _-(1/2:ℝ) • N.G p-N.G z+(1/2:ℝ) • N.V.D x
    abel) (by
      rw [sub_eq_iff_eq_add.mp (sub_eq_zero.mp hx), add_comm]) hz'
  rw [sub_add_cancel] at he
  exact he

end Net

end
end RPCD

/-! ## A polynomial storage inequality on a single spectral mode -/

namespace RPCD.Cert

abbrev Coeff := ℕ → ℕ → ℤ
def tailV {α : Type} (x : ℕ → α) := fun i => x (i+1)
def minorC (A : Coeff) : Coeff := fun i j => A (i+1) (j+1)
def rowC (A : Coeff) := tailV (A 0)
def shiftC (p : ℤ) (v : ℕ → ℤ) (A : Coeff) : Coeff :=
  fun i j => p*A i j - v i*v j

def zeroV : ℕ → (ℕ → ℤ) → Bool
  | 0, _ => true
  | n+1, v => (v 0 == 0) && zeroV n (tailV v)

def psd : ℕ → Coeff → Bool
  | 0, _ => true
  | n+1, A =>
    let p := A 0 0
    if p=0 then zeroV n (rowC A) && psd n (minorC A)
    else decide (0 < p) && psd n (shiftC p (rowC A) (minorC A))

noncomputable def linC : ℕ → (ℕ → ℤ) → (ℕ → ℝ) → ℝ
  | 0, _, _ => 0
  | n+1,v,x => (v 0:ℝ)*x 0 + linC n (tailV v) (tailV x)
noncomputable def form : ℕ → Coeff → (ℕ → ℝ) → ℝ
  | 0,_,_ => 0
  | n+1,A,x => (A 0 0:ℝ)*x 0^2+2*x 0*linC n (rowC A) (tailV x)+
    form n (minorC A) (tailV x)

lemma lin_zero {n : ℕ} {v : ℕ → ℤ} (h : zeroV n v=true) (x : ℕ → ℝ) :
    linC n v x=0 := by
  induction n generalizing v x with
  | zero => rfl
  | succ n ih =>
    simp only [zeroV,Bool.and_eq_true,beq_iff_eq] at h
    rw [linC,h.1,ih h.2,Int.cast_zero,zero_mul,zero_add]

lemma lin_shift (n : ℕ) (u v : ℕ → ℤ) (p q : ℤ) (x : ℕ → ℝ) :
    linC n (fun i => p*u i-q*v i) x = p*linC n u x-q*linC n v x := by
  induction n generalizing u v x with
  | zero => simp [linC]
  | succ n ih =>
    rw [linC,linC,linC,Int.cast_sub,Int.cast_mul,Int.cast_mul]
    rw [show tailV (fun i => p*u i-q*v i) = (fun i => p*tailV u i-q*tailV v i) from rfl,ih]
    ring

lemma form_shift (n : ℕ) (A : Coeff) (p : ℤ) (v : ℕ → ℤ) (x : ℕ → ℝ) :
    form n (shiftC p v A) x=p*form n A x-(linC n v x)^2 := by
  induction n generalizing A v x with
  | zero => simp [form,linC]
  | succ n ih =>
    rw [form,form,linC,show minorC (shiftC p v A) = shiftC p (tailV v) (minorC A) from rfl,
      show rowC (shiftC p v A) = (fun i => p*rowC A i - v 0*tailV v i) from rfl,
      ih,lin_shift,shiftC,Int.cast_sub,Int.cast_mul,Int.cast_mul]
    ring

lemma psd_ok {n : ℕ} {A : Coeff} (h : psd n A = true) (x : ℕ → ℝ) : 0 ≤ form n A x := by
  induction n generalizing A x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [psd] at h
    rw [form]
    split at h
    · rename_i he
      obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
      rw [he,Int.cast_zero,lin_zero h1,zero_mul,mul_zero,zero_add,zero_add]
      exact ih h2 _
    · obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
      have hp : (0:ℝ) < A 0 0 := by exact_mod_cast of_decide_eq_true h1
      apply nonneg_of_mul_nonneg_right _ hp
      have hh := ih h2 (tailV x)
      rw [form_shift] at hh
      linear_combination hh + sq_nonneg ((A 0 0:ℝ)*x 0+linC n (rowC A) (tailV x))

end RPCD.Cert

namespace RPCD.Cert

def linE : ℕ → (ℕ → ℤ) → (ℕ → E) → E
  | 0,_,_ => nC 0
  | n+1,v,x => nC (v 0)*x 0 + linE n (tailV v) (tailV x)
def quadE : ℕ → Coeff → (ℕ → E) → E
  | 0,_,_ => nC 0
  | n+1,A,x => nC (A 0 0)*sqr (x 0)+nC 2*x 0*linE n (rowC A) (tailV x)+
      quadE n (minorC A) (tailV x)

lemma linE_eval (n : ℕ) (v : ℕ → ℤ) (z : ℕ → E) (x : Point) :
    sval x (linE n v z) = linC n v (sval x ∘ z) := by
  induction n generalizing v z with
  | zero => simp [linC,linE,s_nC]
  | succ n ih =>
    rw [linE,linC,s_add,s_mul,s_nC,ih]; rfl
lemma quad_eval (n : ℕ) (A : Coeff) (z : ℕ → E) (x : Point) :
    sval x (quadE n A z) = form n A (sval x ∘ z) := by
  induction n generalizing A z with
  | zero => simp [form,quadE,s_nC]
  | succ n ih =>
    rw [quadE,form,s_add,s_add,s_mul,s_mul,s_mul,s_nC,s_nC,s_sqr,linE_eval,ih]
    norm_num
    rfl

def raw : E → Bool
  | .unit0 | .unit1 | .unit2 => false
  | .add a b | .mul a b => raw a && raw b
  | _ => true

def validEq (p : ℕ) (d : Ix) (f : E) :=
  let t := code p d f
  raw f && (t.a == 0) && (t.b == 0) && (t.c == 0) && exactZero p d t.top

lemma raw_rel (p : ℕ) (d : Ix) (x : Point) (v : E) (hv : raw v=true) :
    RQ p d x (code p d v) (sval x v) := by
  induction v with
  | add u v hu hv' =>
    simp only [raw,Bool.and_eq_true] at hv
    exact (hu hv.1).add (hv' hv.2)
  | mul u v hu hv' =>
    simp only [raw,Bool.and_eq_true] at hv
    exact (hu hv.1).mul (hv' hv.2)
  | mon i =>
    simp only [code,RQ,Nat.one_pos,true_and,denom,pow_zero,Nat.cast_one,mul_one,sval]
    exact rvar _
  | num m n =>
    simp only [code,RQ,Nat.succ_pos,true_and,denom,pow_zero,mul_one,sval,
      div_mul_cancel₀ _ (show (↑(n+1 : ℕ) : ℝ) ≠ 0 by positivity)]
    exact rnum _
  | unit0 | unit1 | unit2 => simp [raw] at hv

theorem valid_eq {p : ℕ} {d : Ix} {f g : E} (h : validEq p d (f-g) = true) (x : Point) :
    sval x f=sval x g := by
  simp only [validEq,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hr,h1⟩,h2⟩,h3⟩,hh⟩ := h
  have ht := raw_rel p d x (f-g) hr
  have ha := ht.2.zero hh
  rw [denom,h1,h2,h3,pow_zero,pow_zero,pow_zero,mul_one,mul_one,mul_one,s_sub] at ha
  exact sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right (by exact_mod_cast ht.1.ne'))

end RPCD.Cert

namespace RPCD.Cert

def getM (n : ℕ) (A : List ℤ) : Coeff :=
  fun i j => A.getD (n*i-i*(i+1)/2+j) 0

structure Piece where
  i : ℕ
  j : ℕ
  a : List ℤ

def checkB (n : ℕ) (a : List Piece) : Bool :=
  a.all fun t => psd n (getM n t.a)

def ex : E := .mon e6
def ey : E := .mon e7
def vars : ℕ → E
  | 0 => .mon e0
  | 1 => .mon e1
  | 2 => .mon e2
  | 3 => .mon e3
  | 4 => .mon e4
  | _ => .mon e5

def xp (x : E) : ℕ → E
  | 0 => nC 1
  | n+1 => x*xp x n

def bern (n i : ℕ) (x : E) := xp x i*xp (nC 1-x) (n-i)
def expand (n d e : ℕ) (z : ℕ → E) : List Piece → E
  | [] => nC 0
  | t::ts => bern d t.i ex * bern e t.j ey * quadE n (getM n t.a) z + expand n d e z ts

lemma exp_eval (x : Point) (f : E) (i : ℕ) : sval x (xp f i)=sval x f ^ i := by
  induction i with
  | zero => simp [xp,s_nC]
  | succ i ih => rw [xp,s_mul,ih,pow_succ']

lemma bern_pos {x : Point} {f : E} (h : sval x f ∈ Set.Icc (0:ℝ) 1) (d i : ℕ) :
    0 ≤ sval x (bern d i f) := by
  rw [bern,s_mul,exp_eval,exp_eval,s_sub,s_nC,Int.cast_one]
  exact mul_nonneg (pow_nonneg h.1 _) (pow_nonneg (sub_nonneg.mpr h.2) _)

lemma expand_ok {n : ℕ} {ts : List Piece} (d e : ℕ) (z : ℕ → E)
    (h : checkB n ts=true) {x : Point} (hx : sval x ex ∈ Set.Icc (0:ℝ) 1)
    (hy : sval x ey ∈ Set.Icc (0:ℝ) 1) : 0 ≤ sval x (expand n d e z ts) := by
  induction ts with
  | nil => simp [expand,s_nC]
  | cons t ts ih =>
    simp only [checkB,List.all_cons,Bool.and_eq_true] at h
    rw [expand,s_add,s_mul,s_mul,quad_eval]
    exact add_nonneg (mul_nonneg (mul_nonneg (bern_pos hx _ _) (bern_pos hy _ _))
      (psd_ok h.1 _)) (ih h.2)

end RPCD.Cert

namespace RPCD.Cert

def potDen : ℕ := 18000000
def gapDen : ℕ := 588000000

def potTable : List Piece := [
  ⟨0,0,[5017086,-64089,12982914,-2447757,2262042,-8935911,11927421,-12982914,8447757,-5962032]⟩,
  ⟨0,1,[268758,-477630,-34329285,6307740,774954,69925140,-13002444,-141354342,11169774,701028]⟩,
  ⟨0,2,[186678,604476,34120143,-5973264,-2509326,-63496116,11307546,314832582,-42117984,5017572]⟩,
  ⟨0,3,[-487440,-62757,-12773772,2113281,1912824,19969191,-3501090,-164416500,23062728,-3008502]⟩,
  ⟨1,0,[25629624,-42513660,-34629624,11838348,85677984,60513660,-35752140,34629624,-20838348,14096808]⟩,
  ⟨1,1,[-104479848,152428500,109763532,-29809944,-238731624,-240110676,65377368,561268008,-47204748,-4272912]⟩,
  ⟨1,2,[123802776,-181024848,-144134316,29657664,276360984,292433760,-61636788,-1444428504,188264952,-21083760]⟩,
  ⟨1,3,[-44727552,71110008,69000408,-11686068,-107581680,-121949856,21398436,917507016,-130658940,17851176]⟩,
  ⟨2,0,[-43756848,101030976,43756848,-16973334,-231275520,-110030976,47300220,-43756848,19973334,-14206968]⟩,
  ⟨2,1,[277732152,-426440376,-119399994,41243094,730734372,411173766,-111735450,-879438060,90873162,7405020]⟩,
  ⟨2,2,[-272065068,493622586,165379320,-35589132,-837832896,-538819560,110635794,2506301028,-339229206,35009820]⟩,
  ⟨2,3,[94239072,-168213186,-89736174,11319372,303643080,256889376,-39592638,-1736550252,252896442,-33978852]⟩,
  ⟨3,0,[32262480,-90401004,-32262480,8377164,217631736,90401004,-31829004,32262480,-8377164,8216424]⟩,
  ⟨3,1,[-222663816,410465880,42099804,-19241064,-757369008,-319450932,86684472,632326824,-82533168,-5275800]⟩,
  ⟨3,2,[191949696,-427908204,-50768856,6778080,823657248,440797248,-86564052,-1908657216,275099544,-26154144]⟩,
  ⟨3,3,[-76390632,107843328,40931532,4085820,-260220456,-233001828,31288140,1366692120,-204884136,26606952]⟩,
  ⟨4,0,[-10119222,28186551,10119222,-794421,-84206160,-28186551,9494244,-10119222,794421,-2142576]⟩,
  ⟨4,1,[52675380,-124855317,-1855872,547236,287183880,86978475,-26954424,-168669108,28725759,1699704]⟩,
  ⟨4,2,[-48638394,105161922,-435483,6844014,-282595716,-126357543,26930907,528657084,-83801763,6711876]⟩,
  ⟨4,3,[28598238,-8493156,-7827867,-6596829,67183560,77627061,-9891513,-384070608,60337575,-7229178]⟩]

def gapTable : List Piece := [
  ⟨0,0,[163891476,-2093574,-163891476,81945738,-243743640,0,73893372,2093574,-1046787,-70753011,0,163891476,-81945738,243743640,0,41299650,-122688993,0,441000000,0,0]⟩,
  ⟨0,1,[1638914760,-16748592,977512074,130091178,-1460028402,432000000,443360232,-2256057216,410664492,-426429360,0,12461345820,-1988197491,860375565,0,408050244,-620466714,0,2646000000,0,288000000]⟩,
  ⟨0,2,[6429566556,-123080454,2594598804,272810538,-3672880848,2592000000,1215687060,-4898801754,915391197,-1018499643,0,22148006076,-3466937376,1048042674,0,756808038,-1338688575,0,6615000000,0,1728000000]⟩,
  ⟨0,3,[13366066728,-319014696,1656933432,685861134,-4940177550,6480000000,1618099560,-3096106944,614825589,-1284175683,0,10143766752,-1667599556,436875768,0,562682190,-1593048849,0,8820000000,0,4320000000]⟩,
  ⟨0,4,[16055191236,-360793860,384870696,699547422,-3727376982,8640000000,1072834812,-530505360,131369490,-944527626,0,3585532860,-593815908,-30027690,0,313372836,-1111347342,0,6615000000,0,5760000000]⟩,
  ⟨0,5,[11170607616,-185683932,306427086,273972132,-1488064536,6480000000,380678256,-75049380,20223819,-402898041,0,4008409524,-603269625,-17927973,0,173477934,-432102825,0,2646000000,0,4320000000]⟩,
  ⟨0,6,[4178323884,-35479332,125294568,35620746,-244269018,2592000000,79722804,0,0,-79722804,0,716091684,-116367650,17564736,0,32729844,-72893478,0,441000000,0,1728000000]⟩,
  ⟨0,7,[651384048,0,0,0,0,432000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,288000000]⟩,
  ⟨1,0,[1147240332,149236458,-1147240332,376572252,-1638331758,0,513066456,-149236458,93272676,-917962668,0,1147240332,-376572252,1638331758,0,128785524,-604978794,0,3381000000,0,0]⟩,
  ⟨1,1,[18234349224,-6882001980,821906694,738478608,-9668385216,2500108524,10845759960,-7189272846,1910450808,-5199386472,2093574,25053938532,-4781722134,7519877316,-424108524,1133380584,-3392149068,79960062,20286000000,0,1464000000]⟩,
  ⟨1,2,[57012143076,-13150255734,6634098828,969270372,-24119012358,14991871716,21469150080,-18291655998,5092059420,-12008729880,28164024,60648819588,-11568260844,13907687346,-1423227834,2866787532,-7960213170,273707532,50715000000,0,8784000000]⟩,
  ⟨1,3,[92309265048,-3919939632,4213185816,2325567342,-32516528478,37451632572,14252422044,-14681779644,5103596568,-14787262140,89670294,66475462704,-12929311598,13407763866,-1869102648,3494827980,-10035092004,364263354,67620000000,0,21960000000]⟩,
  ⟨1,4,[99861228348,3008878320,-3738131208,3201758196,-24944387076,49905906648,5473161036,-2201805396,2159150112,-10533831840,120962478,45990219492,-8530552002,7400964312,-1309026180,2371364604,-7190805762,250145490,50715000000,0,29280000000]⟩,
  ⟨1,5,[71144018064,481981248,-4572400014,1870936326,-10303302618,37425013812,2915255196,1526049630,383130216,-4251640428,75102300,16763078556,-2897035428,2439990378,-583113132,831205620,-2786315616,102530736,20286000000,0,21960000000]⟩,
  ⟨1,6,[28256108916,-327819408,-1286034792,387381456,-1786485120,14980130532,558059628,297694992,52695384,-777764652,17739666,506200380,-132684062,420648144,-144070290,92476524,-457558962,22901130,3381000000,0,8784000000]⟩,
  ⟨1,7,[4589088336,0,0,0,0,2501153988,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1464000000]⟩,
  ⟨2,0,[4871111364,-1817727030,-4871111364,661185126,-5596016580,0,5716079124,1817727030,516619299,-2405870061,0,4871111364,-661185126,5596016580,0,209521746,-1426491381,0,10878000000,0,0]⟩,
  ⟨2,1,[59702498856,-26434503144,-18685259082,3526677882,-34042563702,5166416760,43117991784,-1994805288,2970179100,-13030158204,1401341004,19925750628,-4638229995,26570959569,-1413416760,1409312520,-8419400892,93041004,65268000000,0,3096000000]⟩,
  ⟨2,2,[175486905972,-41952496698,-30250379124,8503394634,-88549887636,34358832360,71365161924,-16409570310,6842896893,-28624595139,3522330504,84900249252,-18670993026,52909161984,-5337569412,5028889698,-20919870909,295720488,163170000000,0,18576000000]⟩,
  ⟨2,3,[293293756728,-15804342792,-41242448772,14748796062,-125838348930,90217097496,44333464224,-13116901140,6555304917,-33903401007,2386538532,155951115768,-30969668646,56789311950,-7465756032,8037033018,-27791570835,284930100,217560000000,0,46440000000]⟩,
  ⟨2,4,[354042937332,-7578535608,-50521319856,17162045082,-102701109294,122165039856,20683737900,6457998708,2057993532,-24176163312,39042612,115585731324,-21928082022,34682310936,-4506019224,5863126752,-20652125256,10877412,163170000000,0,61920000000]⟩,
  ⟨2,5,[282058710192,-14287876092,-34117182666,10425001860,-45450003312,91284606792,12534246648,7508808216,70480179,-10424933505,1086624,32517027396,-6407090991,11354635593,-897964200,1941281118,-8070965469,-115358544,65268000000,0,46440000000]⟩,
  ⟨2,6,[121846319028,-5177962692,-8402080176,2373850962,-8483902434,36146822760,2220723708,530946360,178454472,-2151864204,227593044,3036801852,-754729458,1527417612,66451644,286088460,-1283449650,-43985340,10878000000,0,18576000000]⟩,
  ⟨2,7,[21192307920,0,0,0,0,6002573928,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3096000000]⟩,
  ⟨3,0,[10775338140,-6923648550,-10775338140,946129632,-11278591170,0,15852750480,6923648550,585426618,-1765747242,0,10775338140,-946129632,11278591170,0,315817152,-1999854444,0,19110000000,0,0]⟩,
  ⟨3,1,[95749065048,-39727106916,-59230252830,8521862832,-70304511060,4879846308,69075061272,16474848894,885709692,-10599210972,3674956194,41289318252,-6829562964,52646833134,-2134846308,1740531744,-12034135008,-179733666,114660000000,0,3525000000]⟩,
  ⟨3,2,[288619186716,-53615355570,-125971193124,23411793888,-189331537374,37139844636,94760559432,12828426282,649253430,-23644371114,11317506480,126248814972,-24117652020,105649878726,-10015371954,5715825696,-30931600644,-647511480,286650000000,0,21150000000]⟩,
  ⟨3,3,[564135974136,-36601696992,-167971595652,37284887430,-278540731770,101076395148,60634047852,16875267780,-481993890,-27652653630,14609383614,187582309992,-34866118462,116490994662,-16633488060,8727978000,-42679937370,-1296159858,382200000000,0,52875000000]⟩,
  ⟨3,4,[777967089228,-49068658212,-161102957736,38427519312,-233499214116,134969929800,37997563716,26818658244,-2152997280,-20597635296,12672673902,124330073364,-23119001934,72863175420,-11156695536,6436950660,-32793741666,-1800747354,286650000000,0,70500000000]⟩,
  ⟨3,5,[654053972544,-45700004448,-90676665702,21715015518,-104851374138,96652170252,22876418124,13492865106,-1178987922,-10413222750,8412441912,49113914220,-9639219534,23290263108,-1800183168,2745514296,-13102525422,-1404392724,114660000000,0,52875000000]⟩,
  ⟨3,6,[286721663676,-12421146024,-20029025184,4736322948,-19587274308,36279986364,3974653620,272248704,143045112,-2657333700,2706601338,16631315988,-3152117374,2636445588,603549954,745430532,-2091401046,-432027414,19110000000,0,21150000000]⟩,
  ⟨3,7,[50144266032,0,0,0,0,5781349092,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3525000000]⟩,
  ⟨4,0,[12590527656,-8167693968,-12590527656,1247581356,-13287771588,0,16271276532,8167693968,47607420,1005857496,0,12590527656,-1247581356,13287771588,0,348622848,-1674356754,0,19845000000,0,0]⟩,
  ⟨4,1,[91041180720,-30985216248,-74549792562,9862395522,-84586236084,1683480432,49885690680,22521623040,-1472741109,1641145779,3681385680,69961931676,-9818969517,62487199089,-1833480432,1870224552,-10336101552,-323797488,119070000000,0,2340000000]⟩,
  ⟨4,2,[303890840316,-46148435298,-176014167336,26134124814,-232739639244,15038727840,61455334500,25410516138,-3557980503,-169394715,14920046064,148198520988,-22087388715,126455771421,-10202164560,4266383940,-27300993174,-1086482880,297675000000,0,14040000000]⟩,
  ⟨4,3,[691086333672,-59548341720,-250636776054,38972629122,-346595284644,38656708416,53196789240,25702554570,-3891887769,-1765979943,27597621240,146883295524,-20905945207,140062965189,-18667681704,4954350996,-38747207268,-1932193872,396900000000,0,35100000000]⟩,
  ⟨4,4,[1007921121396,-73337474154,-233701994148,36415370670,-289893805488,43020146928,43494801588,24840319014,-3342309453,-2957976189,30086444136,92870463420,-13218829323,87009684111,-13124862072,3828986028,-30681326970,-2515659216,297675000000,0,46800000000]⟩,
  ⟨4,5,[839063266272,-46703746908,-122344532604,18622863756,-127755763128,22255262208,21419779248,10613087478,-1591527546,-3466175328,18653280408,63618631776,-10460018436,26944192422,-1887935112,2601069156,-12690637596,-1961680896,119070000000,0,35100000000]⟩,
  ⟨4,6,[357367692192,-9583701456,-25224412080,3660811560,-23016067536,4984160688,3280846548,418735968,-103473888,-1469496084,4925797128,26804346912,-4631133766,2741129580,937929384,981651888,-2117269518,-615530160,19845000000,0,14040000000]⟩,
  ⟨4,7,[60579400896,0,0,0,0,447584400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2340000000]⟩,
  ⟨5,0,[8063783784,-3751534080,-8063783784,915374880,-8860854240,0,6555403260,3751534080,-110948544,2297362452,0,8063783784,-915374880,8860854240,0,207643968,-803619894,0,12201000000,0,0]⟩,
  ⟨5,1,[56556112032,-16322367852,-46921298382,5508843228,-58123416330,-663535560,15902701668,11152356390,-924306894,7975880136,2055665640,47286576036,-5849517198,43521292458,-794464440,966784896,-5213983572,-136030272,73206000000,0,918000000]⟩,
  ⟨5,2,[214665211908,-39552620562,-119744042040,13127336964,-162045696078,-4317998004,26653771872,11306358000,-1801314774,12281379012,10209987018,91480999428,-9868490142,90273781332,-4464280926,1760563728,-14259503916,-384957720,183015000000,0,5508000000]⟩,
  ⟨5,3,[517429149048,-59803627212,-184907427138,17628668064,-240333324966,-16068131676,41500198572,5587854552,-2081160732,11971643544,20803228614,90554345532,-7143908058,100040160276,-7464204594,1920891336,-20836086642,-557958492,244020000000,0,13770000000]⟩,
  ⟨5,4,[735630792876,-48577301010,-175547181852,14206382820,-197047148130,-31432197228,35378011368,3575144664,-2075440374,7525021140,21706420134,73931160996,-6484991436,60777903816,-3551572626,2022447168,-17036773740,-724431876,183015000000,0,18360000000]⟩,
  ⟨5,5,[580875554448,-16851567852,-89124461244,5984142444,-83825149464,-31114748268,12689425728,2359580202,-1156814442,2165401728,11564774298,54073105632,-7256882556,18089115282,1404667026,1736414568,-7355104722,-634667796,73206000000,0,13770000000]⟩,
  ⟨5,6,[234139452624,-1096107264,-17598179088,872559072,-14328192312,-14596654896,1505139468,466754400,-174578376,9162804,2507261400,18438082992,-2981451354,1738028628,1161851544,633435936,-1305277386,-219266964,12201000000,0,5508000000]⟩,
  ⟨5,7,[37638425664,0,0,0,0,-2500434624,0,0,0,0,0,0,0,0,0,0,0,0,0,0,918000000]⟩,
  ⟨6,0,[2837982000,-695871540,-2837982000,252411936,-3116460564,0,1688728356,695871540,-39145806,1531008822,0,2837982000,-252411936,3116460564,0,68694864,-222180210,0,4116000000,0,0]⟩,
  ⟨6,1,[22406139840,-7599770640,-15599079342,1404795210,-21283462620,-713559840,4829655600,3270029112,-150393789,5570956755,772855440,13310087364,-1142178093,16410157281,-105440160,182392308,-1468825470,-5047392,24696000000,0,204000000]⟩,
  ⟨6,2,[91766012436,-23398845246,-42436057608,2888450334,-59453093952,-5179732488,11463059412,4284400554,-401540643,8693551629,3487193388,27717324516,-1731460521,35343778743,-235075932,343898856,-4133535336,63130032,61740000000,0,1224000000]⟩,
  ⟨6,3,[211967533176,-29633838192,-69898083990,2887394286,-86369906448,-15536500056,18466735056,735692958,-873358017,8413274373,5856457068,38878874580,-2088783809,39297296703,654847956,735669144,-6251656866,256954824,82320000000,0,3060000000]⟩,
  ⟨6,4,[275932923252,-14945307426,-66916495044,1380222690,-68478873372,-23914875432,14172305868,-1883323134,-990594927,5822948565,4374765276,39485155500,-3175693185,23183882001,2320597860,1024682904,-5309310132,341610360,61740000000,0,4080000000]⟩,
  ⟨6,5,[199153504368,-760857300,-32915463840,142559424,-27941853492,-19619553240,4780736352,-1011039246,-450184266,2511549684,1264655700,23680440504,-2814458178,6498965844,2263548924,718161444,-2386744920,190113336,24696000000,0,3060000000]⟩,
  ⟨6,6,[74119274544,1045558080,-6222092520,-86336040,-4546794672,-8023177008,753033372,-102266136,-42654696,448271796,32009544,5828940432,-885854438,562298520,727434792,198946272,-442201578,37280376,4116000000,0,1224000000]⟩,
  ⟨6,7,[11129014848,0,0,0,0,-1248171792,0,0,0,0,0,0,0,0,0,0,0,0,0,0,204000000]⟩,
  ⟨7,0,[477150240,-157439940,-477150240,5047392,-466215204,0,828757188,157439940,-43716624,446590704,0,477150240,-5047392,466215204,0,15892464,-37264206,0,588000000,0,0]⟩,
  ⟨7,1,[4249207872,-2104761876,-2526974394,154775124,-3275978202,-148081920,2453175396,1102857210,-114144912,1578232278,122866716,2029282668,-126772800,2640688596,1081920,29282400,-204526980,0,3528000000,0,21000000]⟩,
  ⟨7,2,[17276783580,-5304625830,-7024868928,290379096,-8919255870,-1003890636,2615761512,2543416344,-141231132,2252784114,373912434,4585466844,-402376632,5925407418,128070810,52803576,-541770264,31129308,8820000000,0,126000000]⟩,
  ⟨7,3,[35839302072,-4980273564,-11454538410,55557768,-12353132358,-2642590188,1228419612,2443896756,-135557226,1927989966,338334318,7244934396,-692659100,6647530806,488205522,146038032,-832367802,99546048,11760000000,0,315000000]⟩,
  ⟨7,4,[40493062764,-1585030146,-10366667556,-178474464,-9310415814,-3533327868,574944048,692491716,-74253816,1350727434,195510,7275429252,-781875066,3803805810,707010906,199406088,-732788532,111862296,8820000000,0,420000000]⟩,
  ⟨7,5,[25372543392,131426820,-4697225064,-105697116,-3655858248,-2562120036,634341456,-342687870,1664334,717004260,-133295778,3874410792,-491699712,960497118,456278886,120855168,-336505050,49603680,3528000000,0,315000000]⟩,
  ⟨7,6,[8394384432,93487296,-810051144,-12316248,-589081920,-963655560,296473716,-189281904,11163768,173124252,-46202688,810581520,-121832522,53288088,110484612,28073472,-61576830,6158124,588000000,0,126000000]⟩,
  ⟨7,7,[1180327680,0,0,0,0,-148081920,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21000000]⟩]

def endTable : List Piece := [
  ⟨0,0,[66240,-66240,0,66240,0,3312]⟩,
  ⟨0,1,[7263972,-7642350,-1905876,8465364,2061558,524016]⟩,
  ⟨0,2,[4800600,-6764364,-377028,10141956,554202,40824]⟩,
  ⟨0,3,[66240,0,0,66384,-18,3312]⟩]

end RPCD.Cert

namespace RPCD.Cert

def sumP : List Piece → E
  | [] => nC 0
  | t::ts => xp ex t.i * xp ey t.j * quadE 4 (getM 4 t.a) vars + sumP ts
def pot := invC potDen * sumP potTable

def ep := vars 2+vars 4
def eb := (invC 2-invC 2*ex)*vars 4-ex*vars 1+(invC 2*ex-invC 2)*vars 3
def et := nC 1-ey
def ea := invC 392 * sqr (nC 12-nC 5*ex)
def ed := invC 49*(nC 12-nC 5*ex)
def eS :=
  et*(sqr ep-sqr eb-ex*(ep-eb)*vars 0-invC 3*vars 3*vars 2+invC 8*sqr (vars 3))+
    nC 2*ey*(nC 2*ea*vars 0*vars 5+(ed-ex*ea)*sqr (vars 5))

def dv0 := et*(ep+eb-vars 0)-nC 2*ey*(vars 0-invC 2*ex*vars 5)
def dv1 := et*(vars 4-vars 1)
def dv6 := et*ex
def dv7 := sqr et*ey

def symD (i : Ix) : E :=
  if i=e0 then dv0 else if i=e1 then dv1 else if i=e6 then dv6 else if i=e7 then dv7 else nC 0
def derivE : E → E
  | .add u v => derivE u + derivE v
  | .mul u v => derivE u * v + u * derivE v
  | .mon i => symD i
  | _ => nC 0
def supportE : E → Bool
  | .add u v | .mul u v => supportE u && supportE v
  | .mon i => decide (i=e0 ∨ i=e1 ∨ i=e2 ∨ i=e3 ∨ i=e6 ∨ i=e7)
  | .num _ _ => true
  | _ => false
def plug : E → E
  | .add u v => plug u + plug v
  | .mul u v => plug u * plug v
  | .mon i => if i=e6 then nC 1 else if i=e1 then nC 0 else .mon i
  | t => t

def endVars : ℕ → E
  | 0 => vars 0
  | 1 => vars 2
  | _ => vars 3

def gap := eS - (et*pot+derivE pot)
def target := invC gapDen * expand 6 7 7 vars gapTable
def term := nC 2 * plug pot - sqr (vars 0)
def termTarget := invC potDen * expand 3 0 3 endVars endTable
def gapDim : Ix := ⟨2,2,2,2,2,2,7,7⟩
def endDim : Ix := ⟨2,0,2,2,0,0,0,3⟩

end RPCD.Cert

namespace RPCD.Cert

set_option maxHeartbeats 4000000 in
theorem gap_psd : checkB 6 gapTable=true := by decide +kernel
theorem end_psd : checkB 3 endTable=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem pot_valid : supportE pot=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem end_eq : validEq 72 endDim (term-termTarget) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem time_eq : validEq 72 gapDim (gap-target) = true := by decide +kernel

end RPCD.Cert

namespace RPCD.Cert

lemma etop (x : Point) : sval x ex=x.i6 := by simp [ex,sval,ev,e6]
lemma ebot (x : Point) : sval x ey=x.i7 := by simp [ey,sval,ev,e7]
lemma pot_den (x : Point) : 0 ≤ sval x (invC potDen) := by
  rw [s_invC _ _ (by unfold potDen; decide)]
  positivity

lemma gap_positive {x : Point} (hx : x.i6 ∈ Set.Icc (0:ℝ) 1)
    (hy : x.i7 ∈ Set.Icc (0:ℝ) 1) : 0 ≤ sval x gap := by
  rw [valid_eq time_eq,target,s_mul,s_invC _ _ (by unfold gapDen; decide)]
  refine mul_nonneg (by positivity) (expand_ok _ _ _ gap_psd ?_ ?_)
  · rwa [etop]
  · rwa [ebot]

lemma end_positive {x : Point} (hx : x.i6 ∈ Set.Icc (0:ℝ) 1)
    (hy : x.i7 ∈ Set.Icc (0:ℝ) 1) : 0 ≤ sval x term := by
  rw [valid_eq end_eq,termTarget,s_mul]
  refine mul_nonneg (pot_den _) (expand_ok _ _ _ end_psd ?_ ?_)
  · rwa [etop]
  · rwa [ebot]

lemma sval_plug (f : E) (x : Point) (hf : supportE f=true) (h1 : x.i6=1) (h2 : x.i1=0) :
    sval x (plug f)=sval x f := by
  induction f with
  | num m n => rfl
  | mul u v hu hv =>
    simp only [supportE,Bool.and_eq_true] at hf
    rw [plug,s_mul,hu hf.1,hv hf.2,sval]
  | add u v hu hv =>
    simp only [supportE,Bool.and_eq_true] at hf
    rw [plug,s_add,hu hf.1,hv hf.2,sval]
  | mon i =>
    rw [plug]
    split
    · subst i; simp [s_nC,sval,ev,e6,h1]
    split
    · subst i; simp [s_nC,sval,ev,e1,h2]
    rfl
  | unit0 | unit1 | unit2 => simp [supportE] at hf

theorem terminal {x : Point} (h1 : x.i6=1) (h2 : x.i1=0) (hy : x.i7 ∈ Set.Icc (0:ℝ) 1) :
    x.i0^2/2 ≤ sval x pot := by
  have h := end_positive (x:=x) (by rw [h1]; exact ⟨zero_le_one,le_rfl⟩) hy
  rw [term,s_sub,s_mul,s_sqr,s_nC,sval_plug pot x pot_valid h1 h2] at h
  have h0 : sval x (vars 0)=x.i0 := by simp [sval,vars,ev,e0]
  rw [h0] at h
  norm_num at h
  linarith

end RPCD.Cert

namespace RPCD.Cert

abbrev StateSlot (i : Ix) : Prop :=
  i=e0 ∨ i=e1 ∨ i=e2 ∨ i=e3 ∨ i=e6 ∨ i=e7

def Motion (p : ℝ → Point) (x : Point) (t r : ℝ) : Prop :=
  ∀ i, StateSlot i → ev (p t) i=ev x i ∧
    ∃ d, HasDerivAt (fun u => ev (p u) i) d t ∧ r*d = sval x (symD i)

lemma Motion.eval {p : ℝ → Point} {x : Point} {t r : ℝ} (h : Motion p x t r)
    (f : E) (hf : supportE f=true) :
    sval (p t) f = sval x f ∧
    ∃ d, HasDerivAt (fun u => sval (p u) f) d t ∧ r*d = sval x (derivE f) := by
  induction f with
  | num m n =>
    refine ⟨rfl,0,hasDerivAt_const _ _,?_⟩
    simp [derivE,s_nC]
  | mon i => exact h i (of_decide_eq_true hf)
  | add u v hu hv =>
    simp only [supportE,Bool.and_eq_true] at hf
    obtain ⟨au,a,da,ha⟩ := hu hf.1
    obtain ⟨bv,b,db,hb⟩ := hv hf.2
    refine ⟨by rw [sval,sval,au,bv],_,da.add db,?_⟩
    rw [derivE,s_add,mul_add,ha,hb]
  | mul u v hu hv =>
    simp only [supportE,Bool.and_eq_true] at hf
    obtain ⟨au,a,da,ha⟩ := hu hf.1
    obtain ⟨bv,b,db,hb⟩ := hv hf.2
    refine ⟨by rw [sval,sval,au,bv],_,da.mul db,?_⟩
    rw [derivE,s_add,s_mul,s_mul,← ha,← hb,au,bv]
    ring
  | unit0 | unit1 | unit2 => simp [supportE] at hf

open Filter
lemma support_limit {p : ℝ → Point} {x : Point} {l : Filter ℝ}
    (h : ∀ i, StateSlot i → Tendsto (fun t => ev (p t) i) l (nhds (ev x i)))
    (f : E) (hf : supportE f=true) :
    Tendsto (fun t => sval (p t) f) l (nhds (sval x f)) := by
  induction f with
  | num m n => exact tendsto_const_nhds
  | mon i => exact h i (of_decide_eq_true hf)
  | add u v hu hv =>
    simp only [supportE,Bool.and_eq_true] at hf
    exact (hu hf.1).add (hv hf.2)
  | mul u v hu hv =>
    simp only [supportE,Bool.and_eq_true] at hf
    exact (hu hf.1).mul (hv hf.2)
  | unit0 | unit1 | unit2 => simp [supportE] at hf

end RPCD.Cert

namespace RPCD.Cert

noncomputable section
def numAt (t y Z q a l f h : ℝ) : Point := ⟨Z,q,a,l,f,h,2*t,y⟩
def alpha (t : ℝ) := (12-10*t)^2/392
def eta (t : ℝ) := (12-10*t)/49
def btime (t f Q l : ℝ) := -(t-1/2)*f-2*Q+(t-1/2)*l
def source (t a l f Q z : ℝ) :=
  let b := btime t f Q l
  (a+f)^2-b^2-2*(a+f-b)*z-l*a/3+l^2/8

lemma vars_val (X : Point) :
    sval X (vars 0)=X.i0 ∧ sval X (vars 1)=X.i1 ∧ sval X (vars 2)=X.i2 ∧
    sval X (vars 3)=X.i3 ∧ sval X (vars 4)=X.i4 ∧ sval X (vars 5)=X.i5 := by
  simp [vars,sval,ev,e0,e1,e2,e3,e4,e5]

lemma val_b (t y Z q a l f h : ℝ) :
    sval (numAt t y Z q a l f h) eb = btime t f (t*q) l := by
  let x := numAt t y Z q a l f h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := vars_val x
  change sval x eb=_
  simp only [eb,s_add,s_sub,s_mul,s_invC x 2 (by decide),etop,v1,v3,v4,btime]
  norm_num [x,numAt]
  ring

lemma val_S (t y Z q a l f h : ℝ) :
    sval (numAt t y Z q a l f h) eS =
    (1-y)*source t a l f (t*q) (t*Z)+
    2*y*(2*alpha t*Z*h+(eta t-2*t*alpha t)*h^2) := by
  let x := numAt t y Z q a l f h
  have hb : sval x eb=_ := val_b t y Z q a l f h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := vars_val x
  change sval x eS=_
  simp only [eS,ea,ed,et,ep,s_add,s_sub,s_mul,s_sqr,s_nC,s_invC x 392 (by decide),
    s_invC x 49 (by decide),s_invC x 3 (by decide),s_invC x 8 (by decide),
    etop,ebot,v0,v1,v2,v3,v4,v5,hb,source,alpha,eta]
  norm_num [x,numAt]
  ring

lemma val_d0 (t y Z q a l f h : ℝ) :
    sval (numAt t y Z q a l f h) dv0 =
    (1-y)*(a+f+btime t f (t*q) l-Z)-2*y*(Z-t*h) := by
  let x := numAt t y Z q a l f h
  have hb : sval x eb=_ := val_b t y Z q a l f h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := vars_val x
  change sval x dv0=_
  simp only [dv0,et,ep,s_add,s_sub,s_mul,s_nC,s_invC x 2 (by decide),
    etop,ebot,v0,v2,v4,v5,hb]
  norm_num [x,numAt]
  ring_nf
  tauto

lemma val_d1 (t y Z q a l f h : ℝ) :
    sval (numAt t y Z q a l f h) dv1 = (1-y)*(f-q) := by
  simp [dv1,et,s_sub,s_mul,s_nC,ebot,vars,sval,ev,e7,e4,e1,numAt]

lemma val_d6 (t y Z q a l f h : ℝ) :
    sval (numAt t y Z q a l f h) dv6 = (1-y)*(2*t) := by
  simp [dv6,et,s_sub,s_mul,s_nC,etop,ebot,numAt]
lemma val_d7 (t y Z q a l f h : ℝ) :
    sval (numAt t y Z q a l f h) dv7 = (1-y)^2*y := by
  simp [dv7,et,s_sub,s_sqr,s_mul,s_nC,ebot,numAt]
end

end RPCD.Cert

namespace RPCD.Cert
noncomputable section
open Filter
open scoped Topology

def ratio (k t : ℝ) := k*t/(2+k*t)
def path (k a l : ℝ) (z Q : ℝ → ℝ) (t : ℝ) :=
  numAt t (ratio k t) (z t/t) (Q t/t) a l 0 0
def stock (k a l : ℝ) (z Q : ℝ → ℝ) (t : ℝ) := t*sval (path k a l z Q t) pot
def W (t : ℝ) := alpha t/t^2
def R (t : ℝ) := eta t/t^3-2*W t
def extra (t k z h : ℝ) := 2*W t*(k*t^2*h)*z+R t*(k*t^4*h^2)

variable {t k : ℝ}

lemma ratio_range (hk : 0 ≤ k) (ht : 0 ≤ t) : ratio k t ∈ Set.Ico (0:ℝ) 1 := by
  unfold ratio
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

lemma field_ratio (hk : 0 ≤ k) (ht : 0 < t) : (1-ratio k t)*(k*t) = 2*ratio k t := by
  unfold ratio
  have : 0 < 2+k*t := by positivity
  field_simp
  ring

lemma der_ratio (hk : 0 ≤ k) (ht : 0 < t) :
    ∃ d, HasDerivAt (ratio k) d t ∧ t*(1-ratio k t)*d=(1-ratio k t)^2*(ratio k t) := by
  have h : 0 < 2+k*t := by positivity
  have d := (hasDerivAt_id' t).const_mul k
  refine ⟨_,d.div (d.const_add (2:ℝ)) h.ne',?_⟩
  unfold ratio
  field_simp

lemma raw0 (a l f h z Q : ℝ) (hk : 0 ≤ k) (ht : 0 < t) :
    t*(1-ratio k t)*(((a+f+btime t f Q l-k*z+k*t^2*h)*t-z*1)/t^2) =
    (1-ratio k t)*(a+f+btime t f (t*(Q/t)) l-z/t)-2*ratio k t*(z/t-t*h) := by
  rw [mul_div_cancel₀ _ ht.ne',← field_ratio hk ht]
  field_simp
  ring

lemma follows {a l f h : ℝ} {z Q : ℝ → ℝ} (hk : 0 ≤ k) (ht : 0 < t)
    (hz : HasDerivAt z (a+f+btime t f (Q t) l-k*z t+k*t^2*h) t)
    (hQ : HasDerivAt Q f t) :
    Motion (path k a l z Q)
      (numAt t (ratio k t) (z t/t) (Q t/t) a l f h) t (t*(1-ratio k t)) := by
  intro i hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    refine ⟨by simp [ev,path,numAt,e0,e1,e2,e3,e6,e7],?_⟩
  · rw [show symD e0=dv0 from rfl,val_d0]
    simp only [path,numAt,ev,e0,pow_zero,pow_one,mul_one]
    exact ⟨_,hz.div (hasDerivAt_id' t) ht.ne', raw0 _ _ _ _ _ _ hk ht⟩
  · rw [show symD e1=dv1 from rfl,val_d1]
    simp only [path,numAt,ev,e1,pow_zero,pow_one,mul_one,one_mul]
    refine ⟨_,hQ.div (hasDerivAt_id' t) ht.ne',?_⟩
    field_simp
  · rw [show symD e2=nC 0 from rfl,s_nC,Int.cast_zero]
    simp only [path,numAt,ev,e2,pow_zero,pow_one,mul_one,one_mul]
    exact ⟨0,hasDerivAt_const _ _,mul_zero _⟩
  · rw [show symD e3=nC 0 from rfl,s_nC,Int.cast_zero]
    simp only [path,numAt,ev,e3,pow_zero,pow_one,mul_one,one_mul]
    exact ⟨0,hasDerivAt_const _ _,mul_zero _⟩
  · rw [show symD e6=dv6 from rfl,val_d6]
    simp only [path,numAt,ev,e6,pow_zero,pow_one,mul_one,one_mul]
    exact ⟨_,(hasDerivAt_id' t).const_mul _,by ring⟩
  · rw [show symD e7=dv7 from rfl,val_d7]
    simp only [path,numAt,ev,e7,pow_zero,pow_one,mul_one,one_mul]
    exact der_ratio hk ht

end
end RPCD.Cert

namespace RPCD.Cert
noncomputable section
open Filter
open scoped Topology

variable {t k a l f h : ℝ} {z Q : ℝ → ℝ}
lemma source_eq (a l f h z Q : ℝ) (hk : 0 ≤ k) (ht : 0 < t) :
    sval (numAt t (ratio k t) (z/t) (Q/t) a l f h) eS =
      (1-ratio k t)*(source t a l f Q z+extra t k z h) := by
  rw [val_S,mul_div_cancel₀ _ ht.ne',mul_div_cancel₀ _ ht.ne',← field_ratio hk ht]
  unfold extra R W
  field_simp

theorem stock_der (hk : 0 ≤ k) (ht : 0 < t) (hm : t ≤ 1/2)
    (hz : HasDerivAt z (a+f+btime t f (Q t) l-k*z t+k*t^2*h) t)
    (hQ : HasDerivAt Q f t) :
    ∃ d, HasDerivAt (stock k a l z Q) d t ∧ d ≤ source t a l f (Q t) (z t)+extra t k (z t) h := by
  let x := numAt t (ratio k t) (z t/t) (Q t/t) a l f h
  obtain ⟨hv,d,hd,he⟩ := (follows hk ht hz hQ).eval pot pot_valid
  refine ⟨_,(hasDerivAt_id' t).mul hd,?_⟩
  have h1 := ratio_range hk ht.le
  have h2 := gap_positive (x:=x)
      (show 2*t ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩) ⟨h1.1,h1.2.le⟩
  dsimp only [x] at h2
  rw [gap,s_sub,s_add,s_mul,et,s_sub,s_nC,Int.cast_one,ebot,source_eq _ _ _ _ _ _ hk ht,← he] at h2
  rw [hv]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h1.2)
  dsimp only [numAt] at h2 ⊢
  linear_combination h2

lemma stock_end (hk : 0 ≤ k) (hQ : Q (1/2)=0) :
    z (1/2)^2 ≤ stock k a l z Q (1/2) := by
  have hh := ratio_range hk (show (0:ℝ) ≤ 1/2 by norm_num)
  have h' := terminal (x:=path k a l z Q (1/2)) (show (2:ℝ)*(1/2)=1 by norm_num)
    (show Q (1/2)/(1/2)=0 by rw [hQ,zero_div]) ⟨hh.1,hh.2.le⟩
  change (z (1/2)/(1/2))^2/2 ≤ _ at h'
  unfold stock
  linarith only [h']

lemma stock_zero (k a l : ℝ) {u v : ℝ} (hz : HasDerivAt z u 0) (hQ : HasDerivAt Q v 0)
    (h1 : z 0=0) (h2 : Q 0=0) :
    Tendsto (stock k a l z Q) (𝓝[>] 0) (𝓝 0) := by
  have rz : Tendsto (fun t => z t/t) (𝓝[>] 0) (𝓝 u) := by
    simpa only [zero_add,h1,sub_zero,smul_eq_mul,div_eq_inv_mul] using hz.tendsto_slope_zero_right
  have rq : Tendsto (fun t => Q t/t) (𝓝[>] 0) (𝓝 v) := by
    simpa only [zero_add,h2,sub_zero,smul_eq_mul,div_eq_inv_mul] using hQ.tendsto_slope_zero_right
  have ry : Tendsto (ratio k) (𝓝[>] 0) (𝓝 0) := by
    have hh : ContinuousAt (ratio k) 0 := by unfold ratio; fun_prop (disch := norm_num)
    simpa [ratio] using hh.continuousWithinAt (s:=Set.Ioi (0:ℝ)) |>.tendsto
  have rs := support_limit (p:=path k a l z Q) (x:=numAt 0 0 u v a l 0 0) (l:=𝓝[>] 0)
    (by
      intro i hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [path,numAt,ev,e0,e1,e2,e3,e6,e7,pow_zero,pow_one,mul_one,one_mul]
      · exact rz
      · exact rq
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds.mul nhdsWithin_le_nhds
      · exact ry) pot pot_valid
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := hid.mul rs
  rw [zero_mul] at h
  exact h

end
end RPCD.Cert

/-! ## Couplings and spectral reduction of the differential inequality -/

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Link (E H : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  f : E →ₗ[ℝ] H
  b : H →ₗ[ℝ] E
  adj : ∀ x y, ⟪f x,y⟫=⟪x,b y⟫

namespace Link
variable (B : Link E H)
def T := B.b.comp B.f

lemma rev (x : H) (y : E) : ⟪B.b x,y⟫=⟪x,B.f y⟫ := by
  rw [real_inner_comm,← B.adj,real_inner_comm]
lemma gram (x y : E) : ⟪x,B.T y⟫=⟪B.f x,B.f y⟫ := (B.adj _ _).symm
lemma sym : B.T.IsSymmetric := by
  intro x y
  exact (B.rev (B.f x) y).trans (B.gram x y).symm

variable {ι : Type} [Fintype ι] (M : Modes B.T ι)
lemma pos (i : ι) : 0 ≤ M.l i := by
  rw [← M.ene,B.gram]
  exact real_inner_self_nonneg

lemma solve_coord (c : H) {t : ℝ} (ht : 0 < t) :
    ∃ h : ι → ℝ, (∀ i, coor M.b (B.b c) i=M.l i*t^2*h i) ∧
      ∑ i, M.l i*t^4*(h i)^2 ≤ ⟪c,c⟫ := by
  have sol (i : ι) : ∃ u : ℝ, coor M.b (B.b c) i=M.l i*t^2*u := by
    by_cases hi : M.l i=0
    · have h1 : B.f (M.b i)=0 := inner_self_eq_zero (𝕜:=ℝ) |>.mp (by rw [← B.gram,M.ene,hi])
      exact ⟨0, by rw [coor,← B.adj,h1,inner_zero_left,mul_zero]⟩
    exact ⟨_,(mul_div_cancel₀ _ (mul_ne_zero hi (pow_ne_zero 2 ht.ne'))).symm⟩
  choose h hh using sol
  let u := syn M.b (fun i => t^2*h i)
  have he : ⟪B.f u,c⟫=∑ i, M.l i*t^4*(h i)^2 := by
    rw [B.adj,← parsev M.b]
    apply Finset.sum_congr rfl
    intro i _
    rw [hh]
    simp only [u,co_syn]
    ring
  have hn : ⟪B.f u,B.f u⟫=∑ i, M.l i*t^4*(h i)^2 := by
    rw [← B.gram,← parsev M.b]
    apply Finset.sum_congr rfl
    intro i _
    rw [M.dia]
    simp only [u,co_syn]
    ring
  refine ⟨h,hh,?_⟩
  have hv : 0 ≤ ⟪c-B.f u,c-B.f u⟫ := real_inner_self_nonneg
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm (B.f u) c,he,hn] at hv
  linarith

end Link

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Cert
variable {ι : Type} [Fintype ι]
def tau (t : ℝ) := t-1/2
def twist (t : ℝ) (f Q l : E) := (-tau t) • f-(2:ℝ) • Q+tau t • l

def fuel (t : ℝ) (a l f Q z : E) :=
  let b := twist t f Q l
  ⟪a+f,a+f⟫-⟪b,b⟫-2*⟪a+f-b,z⟫-⟪l,a⟫/3+⟪l,l⟫/8

lemma twist_coor (b : OrthonormalBasis ι ℝ E) (t : ℝ) (f Q l : E) (i : ι) :
    coor b (twist t f Q l) i = btime t (coor b f i) (coor b Q i) (coor b l i) := by
  simp only [coor,btime,twist,tau,inner_add_right,inner_sub_right,real_inner_smul_right]

lemma fuel_sum (b : OrthonormalBasis ι ℝ E) (t : ℝ) (a l f Q z : E) :
    ∑ i, source t (coor b a i) (coor b l i) (coor b f i) (coor b Q i) (coor b z i) =
      fuel t a l f Q z := by
  have h (x y : E) (i : ι) : coor b (x+y) i = coor b x i+coor b y i := inner_add_right _ _ _
  have h' (x y : E) (i : ι) : coor b (x-y) i = coor b x i-coor b y i := inner_sub_right _ _ _
  simp only [fuel,source,← twist_coor,← h,← h',mul_assoc,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum,parsev_sq,parsev]

lemma Rpos {t : ℝ} (ht : 0 < t) (hm : t ≤ 1/2) : 0 ≤ R t := by
  unfold R W alpha eta
  have h1 : 0 ≤ 12-10*t := by linarith
  have h2 : 0 ≤ 4-t*(12-10*t) := by nlinarith [sq_nonneg (t-1/2)]
  field_simp
  nlinarith only [mul_nonneg h1 h2]

lemma extra_sum (B : Link E H) (M : Modes B.T ι) (c : H)
    {t : ℝ} (ht : 0 < t) (hm : t ≤ 1/2) (z : E) (h : ι → ℝ)
    (hh : ∀ i, coor M.b (B.b c) i=M.l i*t^2*h i)
    (hn : ∑ i, M.l i*t^4*(h i)^2 ≤ ⟪c,c⟫) :
    ∑ i, extra t (M.l i) (coor M.b z i) (h i) ≤
      2*W t*⟪c,B.f z⟫+R t*⟪c,c⟫ := by
  simp only [extra,Finset.sum_add_distrib,← hh,← mul_assoc (2:ℝ),mul_assoc (2*W t),
    ← Finset.mul_sum,parsev,B.rev]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (Rpos ht hm))

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open Filter Cert
open scoped Topology
variable {ι : Type} [Fintype ι]

def Slopes (F : ℝ → ℝ) (t L : ℝ) : Prop := ∃ d, HasDerivAt F d t ∧ d ≤ L

def chan (B : Link E H) (M : Modes B.T ι) (a l : E) (z Q : ℝ → E) (t : ℝ) :=
  ∑ i, stock (M.l i) (coor M.b a i) (coor M.b l i)
    (fun t => coor M.b (z t) i) (fun t => coor M.b (Q t) i) t

lemma deriv_inner {t : ℝ} {z : ℝ → E} {v : E} (u : E) (h : HasDerivAt z v t) :
    HasDerivAt (fun t => ⟪u,z t⟫) ⟪u,v⟫ t := by
  simpa only [inner_zero_left,add_zero] using (hasDerivAt_const t u).inner ℝ h

variable (B : Link E H) (M : Modes B.T ι) {a l f : E} {z Q : ℝ → E}

lemma chan_end (hQ : Q (1/2)=0) :
    ⟪z (1/2),z (1/2)⟫ ≤ chan B M a l z Q (1/2) := by
  rw [← parsev_sq M.b,chan]
  exact Finset.sum_le_sum fun i _ => stock_end (z:=fun t => coor M.b (z t) i)
    (Q:=fun t => coor M.b (Q t) i) (B.pos M i) (by simp only [hQ,coor,inner_zero_right])

lemma chan_zero {u v : E} (hz : HasDerivAt z u 0) (hQ : HasDerivAt Q v 0)
    (h1 : z 0=0) (h2 : Q 0=0) :
    Tendsto (chan B M a l z Q) (𝓝[>] 0) (𝓝 0) := by
  have hh (i : ι) (_ : i ∈ Finset.univ) :=
    stock_zero (M.l i) (coor M.b a i) (coor M.b l i)
      (deriv_inner (M.b i) hz) (deriv_inner (M.b i) hQ)
      (by simp only [h1,inner_zero_right]) (by simp only [h2,inner_zero_right])
  have hs := tendsto_finsetSum Finset.univ hh
  rw [Finset.sum_const_zero] at hs
  exact hs

lemma chan_der {t : ℝ} (ht : 0 < t) (hm : t ≤ 1/2) (c : H)
    (hz : HasDerivAt z (a+f+twist t f (Q t) l - B.b (B.f (z t)-c)) t)
    (hq : HasDerivAt Q f t) :
    Slopes (chan B M a l z Q) t
      (fuel t a l f (Q t) (z t)+ (2*W t*⟪c,B.f (z t)⟫+R t*⟪c,c⟫)) := by
  obtain ⟨h,hh,hn⟩ := B.solve_coord M c ht
  have hd (i : ι) : HasDerivAt (fun t => coor M.b (z t) i)
      (coor M.b a i+coor M.b f i+btime t (coor M.b f i) (coor M.b (Q t) i) (coor M.b l i)
        -M.l i * coor M.b (z t) i+M.l i*t^2*h i) t := by
    rw [← twist_coor,← M.dia,← hh i]
    have h0 := deriv_inner (M.b i) hz
    simp only [coor,map_sub,inner_sub_right,inner_add_right,Link.T,LinearMap.comp_apply,sub_sub_eq_add_sub] at h0 ⊢
    rw [add_sub_right_comm] at h0
    exact h0
  choose d hd' hb using fun i => stock_der (B.pos M i) ht hm (hd i) (deriv_inner (M.b i) hq)
  refine ⟨_,HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => hd' i),?_⟩
  refine (Finset.sum_le_sum (fun i _ => hb i)).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (fuel_sum M.b t a l f (Q t) (z t)).le (extra_sum B M c ht hm (z t) h hh hn)

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Link
variable (B : Link E H)

def flip : Link H E := ⟨B.b,B.f,B.rev⟩

lemma complement [FiniteDimensional ℝ H] (h : ∀ x, ⟪B.b x,B.b x⟫ ≤ ⟪x,x⟫) :
    ∃ J : H →ₗ[ℝ] H, ∀ x y, ⟪B.b x,B.b y⟫+⟪J x,J y⟫ = ⟪x,y⟫ := by
  let M := spec B.flip.sym
  let J : H →ₗ[ℝ] H := ∑ i, √(1-M.l i) • dy (M.b i) (M.b i)
  refine ⟨J,fun x y => ?_⟩
  have ht (i) : M.l i ≤ 1 := by
    rw [← M.ene,B.flip.gram,← unit_co M.b i]
    exact h _
  have hk (z : H) (i) : coor M.b (J z) i = √(1-M.l i)*coor M.b z i := by
    have he : J z=syn M.b (fun j => √(1-M.l j)*coor M.b z j) := by
      simp only [J,LinearMap.sum_apply,LinearMap.smul_apply,dy_apply,coor,syn,mul_smul]
    rw [he,co_syn]
  change ⟪B.flip.f x,B.flip.f y⟫+_=_
  rw [← B.flip.gram,← parsev M.b,← parsev M.b (J x),← parsev M.b x y,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [M.dia,hk,hk]
  linear_combination coor M.b x i*coor M.b y i*Real.sq_sqrt (sub_nonneg.mpr (ht i))
end Link

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open Filter Cert
open scoped Topology
variable {ι : Type} [Fintype ι]

def idle (a l : E) (Q : ℝ → E) (t : ℝ) :=
  2*⟪a,Q t⟫+2*(tau t)^2*⟪l,Q t⟫+(2-6*t)*⟪Q t,Q t⟫+
  (tau t/12-tau t^3/3)*⟪l,l⟫

def idleD (a l Q f : E) (t : ℝ) :=
  2*⟪a,f⟫+4*tau t*⟪l,Q⟫+2*tau t^2*⟪l,f⟫-6*⟪Q,Q⟫+
    2*(2-6*t)*⟪f,Q⟫+(1/12-tau t^2)*⟪l,l⟫

lemma idle_aux (f Q : E) {t : ℝ} (ht : 0 < t) (hm : t ≤ 1/2) :
    0 ≤ (1-tau t^2)*⟪f,f⟫ + 2*⟪Q,Q⟫+(8*t-2)*⟪f,Q⟫ := by
  have h1 : 0 ≤ ⟪f-(2:ℝ) • Q,f-(2:ℝ) • Q⟫ := real_inner_self_nonneg
  have h2 : 0 ≤ ⟪f+(2:ℝ) • Q,f+(2:ℝ) • Q⟫ := real_inner_self_nonneg
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm f Q] at h1 h2
  have h3 : 0 ≤ 1/2-tau t^2 := by unfold tau; nlinarith
  have h4 : 0 ≤ 1/2-t := by linarith
  linear_combination (1/2-t)*h1 + t*h2 + (1/2-tau t^2)*real_inner_self_nonneg (x:=f)

lemma idle_le (a l f Q : E) {t : ℝ} (ht : 0 < t) (hm : t ≤ 1/2) :
    idleD a l Q f t ≤ fuel t a l f Q 0 := by
  have ha : 0 ≤ ⟪a-(1/6:ℝ) • l,a-(1/6:ℝ) • l⟫ := real_inner_self_nonneg
  have hf := idle_aux f Q ht hm
  simp only [fuel,twist,idleD,tau,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,inner_zero_right,real_inner_comm a l,
    real_inner_comm a f,real_inner_comm f Q,real_inner_comm l Q,real_inner_comm l f] at ha hf ⊢
  linear_combination ha + hf + real_inner_self_nonneg (x:=l)/72

lemma der_tau (t : ℝ) : HasDerivAt tau 1 t := (hasDerivAt_id' t).sub_const _

lemma idle_der (a l : E) {Q : ℝ → E} {f : E} {t : ℝ} (h : HasDerivAt Q f t) :
    HasDerivAt (idle a l Q) (idleD a l (Q t) f t) t := by
  unfold idle
  have d := der_tau t
  have dh := (hasDerivAt_id' t).const_mul (6:ℝ)
  have hh := ((((deriv_inner a h).const_mul 2).add
      (((d.pow 2).const_mul 2).mul (deriv_inner l h))).add
    ((dh.const_sub 2).mul (h.inner ℝ h))).add
      (((d.div_const 12).sub ((d.pow 3).div_const 3)).mul_const ⟪l,l⟫)
  convert hh using 1
  all_goals try rfl
  simp only [idleD,real_inner_comm f (Q t)]
  norm_num
  ring

lemma idle_of_zero (a l : E) {Q : ℝ → E} (h : Q 0=0) : idle a l Q 0=0 := by
  simp only [idle,h,inner_zero_right,tau]
  ring

lemma idle_of_half (a l : E) {Q : ℝ → E} (h : Q (1/2)=0) : idle a l Q (1/2)=0 := by
  simp only [idle,h,inner_zero_right,tau]
  ring

lemma map_twist (L : E →ₗ[ℝ] H) (t : ℝ) (f Q l : E) :
    L (twist t f Q l) = twist t (L f) (L Q) (L l) := by
  simp only [twist,map_add,map_sub,map_smul]

lemma fuel_split (B : Link E H) (J : H →ₗ[ℝ] H)
    (h : ∀ x y, ⟪B.b x,B.b y⟫+⟪J x,J y⟫=⟪x,y⟫)
    (t : ℝ) (a l f Q : H) (z : E) :
    fuel t (B.b a) (B.b l) (B.b f) (B.b Q) z + fuel t (J a) (J l) (J f) (J Q) 0 =
    fuel t a l f Q (B.f z) := by
  simp only [fuel,← map_twist,← map_add,← map_sub,inner_zero_right,B.rev _ z]
  linear_combination h (a+f) (a+f) - h (twist t f Q l) (twist t f Q l) - h l a/3 + h l l/8

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open Filter Cert
open scoped Topology
variable {ι : Type} [Fintype ι]

lemma lin_der [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] H) {t : ℝ} {z : ℝ → E} {v : E}
    (h : HasDerivAt z v t) : HasDerivAt (fun x => T (z x)) (T v) t :=
  T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]

theorem certify (C : Link E H) (B : Link E Y) (hc : ∀ x, ⟪C.b x,C.b x⟫ ≤ ⟪x,x⟫)
    (a l : H) (z : ℝ → E) (Q : ℝ → H) (f : ℝ → H) (c : ℝ → Y)
    (hz : ∀ t, HasDerivAt z (C.b (a+f t+twist t (f t) (Q t) l)-B.b (B.f (z t)-c t)) t)
    (hq : ∀ t, HasDerivAt Q (f t) t)
    (h0 : z 0=0) (h1 : Q 0=0) (h2 : Q (1/2)=0) :
    ∃ F : ℝ → ℝ, Tendsto F (𝓝[>] 0) (𝓝 0) ∧ ⟪z (1/2),z (1/2)⟫ ≤ F (1/2) ∧
    ∀ t, 0 < t → t ≤ 1/2 →
      Slopes F t (fuel t a l (f t) (Q t) (C.f (z t))+
        (2*W t*⟪c t,B.f (z t)⟫+R t*⟪c t,c t⟫)) := by
  obtain ⟨J,hJ⟩ := C.complement hc
  let M := spec B.sym
  let P := chan B M (C.b a) (C.b l) z (fun t => C.b (Q t))
  let I := idle (J a) (J l) (fun t => J (Q t))
  have ih (t) := idle_der (J a) (J l) (lin_der J (hq t))
  refine ⟨fun t => P t+I t,?_,?_,?_⟩
  · have hp : Tendsto P (𝓝[>] 0) (𝓝 0) :=
      chan_zero B M (hz 0) (lin_der C.b (hq 0)) h0 (by rw [h1,map_zero])
    have hi : Tendsto I (𝓝[>] 0) (𝓝 0) := by
      have hi : ContinuousAt I 0 := (ih 0).continuousAt
      have he : I 0=0 := idle_of_zero (J a) (J l) (Q:=fun t => J (Q t)) (by rw [h1,map_zero])
      have hti := (hi.continuousWithinAt (s:=Set.Ioi (0:ℝ))).tendsto
      rw [he] at hti
      exact hti
    simpa only [add_zero] using hp.add hi
  · have he : I (1/2)=0 := idle_of_half (J a) (J l) (Q:=fun t => J (Q t)) (by rw [h2,map_zero])
    change _ ≤ P (1/2)+I (1/2)
    rw [he,add_zero]
    exact chan_end B M (Q:=fun t => C.b (Q t)) (by rw [h2,map_zero])
  intro t ht hm
  have dz := hz t
  rw [map_add,map_add,map_twist] at dz
  obtain ⟨d,hd,hle⟩ := chan_der B M ht hm (c t) dz (lin_der C.b (hq t))
  refine ⟨_,hd.add (ih t),?_⟩
  rw [← fuel_split C J hJ]
  have hu := idle_le (J a) (J l) (J (f t)) (J (Q t)) ht hm
  linarith only [hle,hu]

end
end RPCD

/-! ## Weights for successive levels of the finite hierarchy -/

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open Filter Cert
open scoped Topology
variable {ι : Type} [Fintype ι]

structure Scale where
  start : ℕ
  b : ℝ
  sign : ℝ
  w : ℝ → ℝ
  d : ℝ → ℝ
  r : ℝ → ℝ
  p : ℝ → ℝ
  rho : ℝ
  bp : 0 < b
  wd : ∀ t, 0 < t → t ≤ b → HasDerivAt w (-d t) t
  rd : ∀ t, 0 < t → t ≤ b → HasDerivAt r (-p t) t
  init : Tendsto (fun t => t^2*w t) (𝓝[>] 0) (𝓝 rho)
  r0 : ContinuousAt r 0
  pos : ∀ t, 0 < t → t ≤ b → 0 ≤ w t ∧ 0 ≤ d t ∧ 0 < r t ∧ 0 ≤ p t
  base : ∀ t, 0 < t → t ≤ b →
    (start+1:ℝ)*w t*(1+r t)^2 ≤ 2*d t*r t+2*w t*p t
  step : ∀ t, 0 < t → t ≤ b → (1+r t)^2 ≤ 2*p t
  finish : ∀ n : ℕ, sign*(-1)^n ≤ w b*r b^n

namespace Scale
variable (s : Scale) (n : ℕ) {t : ℝ}
def wt (t : ℝ) := s.w t*s.r t^n
def loss (t : ℝ) := s.d t*s.r t^n + n*s.w t*s.p t*s.r t^(n-1)
def coeff := s.sign*(-1)^n

lemma first (t : ℝ) : s.wt 0 t=s.w t := by simp [wt]
lemma first_d (t : ℝ) : s.loss 0 t=s.d t := by simp [loss]
lemma parity : s.coeff (n+1)= -s.coeff n := by rw [coeff,coeff,pow_succ]; ring
lemma wdif (ht : 0<t) (hb : t ≤ s.b) : HasDerivAt (s.wt n) (-s.loss n t) t := by
  have h := (s.wd t ht hb).mul ((s.rd t ht hb).pow n)
  unfold wt loss
  convert h using 1
  all_goals try rfl
  rw [Pi.pow_apply]
  ring

lemma positive (ht : 0<t) (hb : t ≤ s.b) : 0 ≤ s.wt n t ∧ 0 ≤ s.loss n t := by
  obtain ⟨h1,h2,h3,h4⟩ := s.pos t ht hb
  unfold wt loss
  constructor <;> positivity

lemma ok (ht : 0<t) (hb : t ≤ s.b) :
    ((s.start+n+1 : ℕ) : ℝ)*(s.wt n t+s.wt (n+1) t)^2 ≤ 2*s.wt n t*s.loss (n+1) t := by
  obtain ⟨h1,h2,h3,h4⟩ := s.pos t ht hb
  simp only [wt,loss,pow_succ,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  linear_combination (s.w t*(s.r t^n)^2) * s.base t ht hb +
    ((n:ℝ)*(s.w t)^2*(s.r t^n)^2)*s.step t ht hb

lemma vanishes {y : ℝ → E} {u : E} (hy : HasDerivAt y u 0) (h0 : y 0=0)
    (hz : s.rho=0 ∨ u=0) :
    Tendsto (fun t => s.wt n t*⟪y t,y t⟫) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun t => t⁻¹ • y t) (𝓝[>] 0) (𝓝 u) := by
    simpa only [zero_add,h0,sub_zero] using hy.tendsto_slope_zero_right
  have hr := (s.r0.continuousWithinAt (s:=Set.Ioi (0:ℝ))).tendsto
  have hh := (s.init.mul (hr.pow n)).mul (h.inner (𝕜:=ℝ) h)
  have he : s.rho*s.r 0^n*⟪u,u⟫=0 := by
    rcases hz with h1|h1 <;> simp [h1]
  rw [he] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  rw [real_inner_smul_left,real_inner_smul_right,wt]
  field_simp
end Scale

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open Filter Cert
open scoped Topology
variable {ι : Type} [Fintype ι]

def lowW (t : ℝ) := (1-t)/t
def lowD (t : ℝ) := 1/t^2
def lowR (t : ℝ) := (3-2*t)/(1+2*t)
def lowP (t : ℝ) := 8/(1+2*t)^2

lemma low_initial : Tendsto (fun t => t^2*lowW t) (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt (fun t : ℝ => t*(1-t)) 0 := by fun_prop
  have hh := (h.continuousWithinAt (s:=Set.Ioi (0:ℝ))).tendsto
  simp only [zero_mul] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  unfold lowW
  field_simp

def low (k : ℕ) (hk : k ≤ 2) : Scale where
  start := k
  b := 1
  sign := 0
  w := lowW
  d := lowD
  r := lowR
  p := lowP
  rho := 0
  bp := zero_lt_one
  wd t ht _ := by
    have hd := hasDerivAt_id' t
    convert (hd.const_sub 1).div hd ht.ne' using 1
    all_goals try rfl
    unfold lowD
    ring
  rd t ht _ := by
    have hd := (hasDerivAt_id' t).const_mul (2:ℝ)
    convert (hd.const_sub 3).div (hd.const_add 1) (by positivity) using 1
    all_goals try rfl
    unfold lowP
    ring
  init := low_initial
  r0 := by unfold lowR; fun_prop (disch := norm_num)
  pos t ht hb := by
    have h : 0 ≤ 1-t := by linarith
    have h' : 0 < 3-2*t := by linarith
    unfold lowW lowD lowR lowP
    exact ⟨by positivity,by positivity,by positivity,by positivity⟩
  base t ht hb := by
    have hk' : (k:ℝ) ≤ 2 := by exact_mod_cast hk
    have hw : 0 ≤ lowW t := div_nonneg (by linarith) ht.le
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add_left hk' 1) hw) (sq_nonneg _))
    unfold lowW lowD lowR lowP
    field_simp
    nlinarith [sq_nonneg (2*t-1)]
  step t ht _ := by
    unfold lowR lowP
    field_simp
    linarith
  finish n := by simp [lowW]

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open Filter Cert
open scoped Topology
variable {ι : Type} [Fintype ι]

def hiR (t : ℝ) := (152-100*t)/(1+100*t)
def hiP (t : ℝ) := 15300/(1+100*t)^2
def hiD (t : ℝ) := 3*(eta t/t^3)

lemma hi_initial : Tendsto (fun t => t^2*W t) (𝓝[>] 0) (𝓝 (alpha 0)) := by
  have h : ContinuousAt alpha 0 := by unfold alpha; fun_prop
  refine (h.continuousWithinAt (s:=Set.Ioi (0:ℝ))).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  exact (mul_div_cancel₀ _ (pow_ne_zero 2 hp.ne')).symm

lemma hi_base {t : ℝ} (ht : 0<t) (hb : t ≤ 1/2) :
    (3+1:ℝ)*W t*(1+hiR t)^2 ≤ 2*hiD t*hiR t+2*W t*hiP t := by
  unfold W alpha hiD eta hiR hiP
  have ht' : 0 < 12-10*t := by linarith
  field_simp
  nlinarith [sq_nonneg (t-1/6)]

lemma hi_end (n : ℕ) : (-1:ℝ)*(-1)^n ≤ W (1/2)*hiR (1/2)^n := by
  have h1 : hiR (1/2)=2 := by norm_num [hiR]
  have h2 : W (1/2)=1/2 := by norm_num [W,alpha]
  rw [h1,h2]
  cases n with
  | zero => norm_num
  | succ n =>
    have h : (-1:ℝ)*(-1)^(n+1) ≤ 1 := by
      apply (le_abs_self _).trans
      simp
    rw [pow_succ (2:ℝ)]
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=n)]

def upper : Scale where
  start := 3
  b := 1/2
  sign := -1
  w := W
  d := hiD
  r := hiR
  p := hiP
  rho := alpha 0
  bp := by norm_num
  wd t ht _ := by
    have d := hasDerivAt_id' t
    have hh := (((d.const_mul 10).const_sub 12).pow 2).div_const 392
    convert hh.div (d.pow 2) (pow_ne_zero 2 ht.ne') using 1
    all_goals try rfl
    norm_num [hiD,eta]
    field_simp
    ring
  rd t ht _ := by
    have hd := (hasDerivAt_id' t).const_mul (100:ℝ)
    convert (hd.const_sub 152).div (hd.const_add 1) (by positivity) using 1
    all_goals try rfl
    unfold hiP
    ring
  init := hi_initial
  r0 := by unfold hiR; fun_prop (disch := norm_num)
  pos t ht hb := by
    have h : 0 < 12-10*t := by linarith
    have h' : 0 < 152-100*t := by linarith
    unfold W alpha hiD eta hiR hiP
    exact ⟨by positivity,by positivity,by positivity,by positivity⟩
  base t ht hb := by push_cast; exact hi_base ht hb
  step t ht _ := by
    unfold hiR hiP
    field_simp
    linarith
  finish := hi_end

end
end RPCD

/-! ## Energy and time reversal for the coupled differential equations -/

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

abbrev Flow (E : Type) := (ℝ → E) → (ℝ → E) → Prop

def plain : Flow E := fun u y => y 0=0 ∧ ∀ t, HasDerivAt y (u t) t
def line (B : Link E H) (C : Link Y H) (y : ℝ → E) (z : ℝ → Y) (t : ℝ) :=
  B.f (y t)-C.f (z t)
def tap (C : Link Y H) (e : ℝ → H) (t : ℝ) := -C.b (e t)
def chain (B : Link E H) (C : Link Y H) (R : Flow Y) : Flow E :=
  fun u y => y 0=0 ∧ ∃ z, R (tap C (line B C y z)) z ∧
    ∀ t, HasDerivAt y (u t-B.b (line B C y z t)) t

inductive Stack : ℕ → {E : Type} → [NormedAddCommGroup E] → [InnerProductSpace ℝ E] →
    [FiniteDimensional ℝ E] → Flow E → Prop where
  | leaf {k : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] : Stack k (plain (E:=E))
  | grow {k : ℕ} {E H Y : Type}
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
      (B : Link E H) (C : Link Y H) {R : Flow Y}
      (h : ∀ x, ⟪C.f x,C.f x⟫ ≤ (k+1:ℝ)*⟪x,x⟫)
      (hR : Stack (k+1) R) : Stack k (chain B C R)

variable [FiniteDimensional ℝ E] {R : Flow E} {k : ℕ} {u y : ℝ → E}
lemma Stack.reg (h : Stack k R) (hr : R u y) :
    y 0=0 ∧ HasDerivAt y (u 0) 0 ∧ Differentiable ℝ y := by
  induction h with
  | leaf => exact ⟨hr.1,hr.2 _,fun t => (hr.2 t).differentiableAt⟩
  | grow B C h hR ih =>
    obtain ⟨h0,z,hz,hy⟩ := hr
    refine ⟨h0,?_,fun t => (hy t).differentiableAt⟩
    have h1 := (ih hz).1
    simpa only [line,h0,h1,map_zero,sub_zero] using hy 0

lemma Stack.cont (h : Stack k R) (hr : R u y) : Continuous y := (h.reg hr).2.2.continuous

lemma Stack.sub {v x : ℝ → E} (h : Stack k R) (hr : R u y) (hs : R v x) :
    R (u-v) (y-x) := by
  induction h with
  | leaf =>
    refine ⟨by rw [Pi.sub_apply,hr.1,hs.1,sub_zero],fun t => ?_⟩
    exact (hr.2 t).sub (hs.2 t)
  | grow B C h hR ih =>
    obtain ⟨h0,z,hz,hy⟩ := hr
    obtain ⟨h1,w,hw,hx⟩ := hs
    refine ⟨by rw [Pi.sub_apply,h0,h1,sub_zero], z-w,?_,fun t => ?_⟩
    · have eq : tap C (line B C (y-x) (z-w)) =
          tap C (line B C y z) - tap C (line B C x w) := by
        funext t
        simp only [tap,line,Pi.sub_apply,map_sub]
        abel
      rw [eq]
      exact ih hz hw
    · convert (hy t).sub (hx t) using 1
      all_goals try rfl
      simp only [Pi.sub_apply,line,map_sub]
      abel

lemma Stack.scale (h : Stack k R) (hr : R u y) (a : ℝ) :
    R (a • u) (a • y) := by
  induction h with
  | leaf =>
    refine ⟨by rw [Pi.smul_apply,hr.1,smul_zero],fun t => ?_⟩
    exact (hr.2 t).const_smul a
  | grow B C h hR ih =>
    obtain ⟨h0,z,hz,hy⟩ := hr
    refine ⟨by rw [Pi.smul_apply,h0,smul_zero], a • z,?_,fun t => ?_⟩
    · have eq : tap C (line B C (a • y) (a • z)) = a • tap C (line B C y z) := by
        funext t
        simp only [tap,line,Pi.smul_apply,map_smul,← smul_sub,smul_neg]
      rw [eq]
      exact ih hz
    · convert (hy t).const_smul a using 1
      all_goals try rfl
      simp only [Pi.smul_apply,line,map_smul,← smul_sub]

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def spin (u y v x : ℝ → E) (t : ℝ) := ⟪y (1-t),v t⟫-⟪u (1-t),x t⟫
def turn (u y v x : ℝ → E) (b : ℝ) := ∫ t in (0:ℝ)..b, spin u y v x t

lemma spin_cont {u y v x : ℝ → E} (hu : Continuous u) (hy : Continuous y)
    (hv : Continuous v) (hx : Continuous x) : Continuous (spin u y v x) := by
  unfold spin
  fun_prop

lemma line_cont [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y] (B : Link E H) (C : Link Y H)
    {y : ℝ → E} {z : ℝ → Y} (hy : Continuous y) (hz : Continuous z) :
    Continuous (line B C y z) :=
  (B.f.continuous_of_finiteDimensional.comp hy).sub (C.f.continuous_of_finiteDimensional.comp hz)

lemma tap_cont [FiniteDimensional ℝ H] (C : Link Y H) {e : ℝ → H} (he : Continuous e) :
    Continuous (tap C e) := (C.b.continuous_of_finiteDimensional.comp he).neg

lemma turn_base {u y v x : ℝ → E} (hu : Continuous u) (hv : Continuous v)
    (h : plain u y) (g : plain v x) (b : ℝ) :
    turn u y v x b=⟪y (1-b),x b⟫ := by
  have hy : Continuous y := continuous_iff_continuousAt.mpr fun t => (h.2 t).continuousAt
  have hx : Continuous x := continuous_iff_continuousAt.mpr fun t => (g.2 t).continuousAt
  have hd (t : ℝ) : HasDerivAt (fun t => ⟪y (1-t),x t⟫) (spin u y v x t) t := by
    simpa only [inner_neg_left,sub_eq_add_neg,spin] using
      (HasDerivAt.comp_const_sub 1 t (h.2 (1-t))).inner ℝ (g.2 t)
  rw [turn,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((spin_cont hu hy hv hx).intervalIntegrable _ _),g.1,inner_zero_right,sub_zero]

lemma spin_step {u y v x : ℝ → E} (B : Link E H) (C : Link Y H)
    (z w : ℝ → Y) (t : ℝ) :
    spin (fun t => u t-B.b (line B C y z t)) y (fun t => v t-B.b (line B C x w t)) x t =
      spin u y v x t +
      spin (tap C (line B C y z)) z (tap C (line B C x w)) w t := by
  simp only [spin,tap,inner_sub_left,inner_sub_right,inner_neg_left,inner_neg_right,
    ← B.adj, B.rev, ← C.adj, C.rev]
  simp only [line,inner_sub_right,inner_sub_left]
  ring

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] [FiniteDimensional ℝ Y]
lemma turn_step {u y v x : ℝ → E} (B : Link E H) (C : Link Y H)
    {z w : ℝ → Y} (hu : Continuous u) (hv : Continuous v) (hz : Continuous z) (hw : Continuous w)
    (h : plain (fun t => u t-B.b (line B C y z t)) y)
    (g : plain (fun t => v t-B.b (line B C x w t)) x) (b : ℝ) :
    turn u y v x b + turn (tap C (line B C y z)) z (tap C (line B C x w)) w b =
      ⟪y (1-b),x b⟫ := by
  have hy : Continuous y := (Stack.leaf (k:=0)).cont h
  have hx : Continuous x := (Stack.leaf (k:=0)).cont g
  have i1 := line_cont B C hy hz
  have i2 := line_cont B C hx hw
  have j := B.b.continuous_of_finiteDimensional
  rw [← turn_base (hu.sub (j.comp i1)) (hv.sub (j.comp i2)) h g b]
  unfold turn
  rw [← intervalIntegral.integral_add ((spin_cont hu hy hv hx).intervalIntegrable _ _)
    ((spin_cont (tap_cont C i1) hz (tap_cont C i2) hw).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun t _ => (spin_step B C z w t).symm

lemma Stack.recip {k : ℕ} {R : Flow E} {u y v x : ℝ → E} (h : Stack k R)
    (hu : Continuous u) (hv : Continuous v) (hr : R u y) (hs : R v x) :
    turn u y v x 1=0 := by
  induction h with
  | leaf =>
    rw [turn_base hu hv hr hs,sub_self,hr.1,inner_zero_left]
  | grow B C h hR ih =>
    obtain ⟨h0,z,hz,hy⟩ := hr
    obtain ⟨h1,w,hw,hx⟩ := hs
    have cz := hR.cont hz
    have cw := hR.cont hw
    have cy := continuous_iff_continuousAt.mpr (fun t => (hy t).continuousAt)
    have cx := continuous_iff_continuousAt.mpr (fun t => (hx t).continuousAt)
    have hf := tap_cont C (line_cont B C cy cz)
    have hg := tap_cont C (line_cont B C cx cw)
    have he := turn_step B C hu hv cz cw ⟨h0,hy⟩ ⟨h1,hx⟩ 1
    rw [ih hf hg hz hw,add_zero,sub_self,h0,inner_zero_left] at he
    exact he

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

namespace Scale
variable (s : Scale) (n : ℕ) {t : ℝ}
lemma edge {k : ℕ} (he : k=s.start+n) (ht : 0<t) (hb : t ≤ s.b)
    (x y : H) (z : Y) (h : ⟪y,y⟫ ≤ (k+1:ℝ)*⟪z,z⟫) :
    -2*s.wt n t*⟪x,x-y⟫-2*s.wt (n+1) t*⟪y,x-y⟫ ≤ s.loss (n+1) t*⟪z,z⟫ := by
  obtain ⟨ha,_⟩ := s.positive n ht hb
  obtain ⟨hc,hd⟩ := s.positive (n+1) ht hb
  have h0 := s.ok n ht hb
  rw [← he,Nat.cast_add,Nat.cast_one] at h0
  have hh := mul_le_mul_of_nonneg_right h0 (real_inner_self_nonneg (x:=z))
  have hm := mul_le_mul_of_nonneg_left h (sq_nonneg (s.wt n t+s.wt (n+1) t))
  rcases ha.eq_or_lt with hf|hf
  · rw [← hf] at h0 ⊢
    have h1 : 0 < (k:ℝ)+1 := by positivity
    have h2 : s.wt (n+1) t=0 := by
      have h3 : (k+1:ℝ)*s.wt (n+1) t^2 ≤ 0 := by simpa using h0
      exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right h3 h1) (sq_nonneg _))
    simpa only [h2,mul_zero,zero_mul,sub_zero] using mul_nonneg hd (real_inner_self_nonneg (x:=z))
  let v := (2*s.wt n t) • (x-y)+(s.wt n t+s.wt (n+1) t) • y
  have hq : 0 ≤ ⟪v,v⟫ := real_inner_self_nonneg
  simp only [v,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm x y] at hq ⊢
  apply le_of_mul_le_mul_left _ (mul_pos (show (0:ℝ)<2 by norm_num) hf)
  linear_combination hq + hh + hm

lemma cap (h : s.sign=0 ∨ s.b=1/2) (y : ℝ → E) :
    s.coeff n*⟪y (1-s.b),y s.b⟫ ≤ s.wt n s.b*⟪y s.b,y s.b⟫ := by
  rcases h with h|h
  · rw [coeff,h,zero_mul,zero_mul]
    exact mul_nonneg (s.positive n s.bp le_rfl).1 real_inner_self_nonneg
  rw [show 1-s.b=s.b by linarith]
  exact mul_le_mul_of_nonneg_right (s.finish n) real_inner_self_nonneg

def inc (u y : ℝ → E) (t : ℝ) :=
  2*s.wt n t*⟪u t,y t⟫ - s.loss n t*⟪y t,y t⟫

def store (y : ℝ → E) (t : ℝ) := s.wt n t*⟪y t,y t⟫
lemma store_der (ht : 0<t) (hb : t ≤ s.b) {u y : ℝ → E} (hd : HasDerivAt y (u t) t) :
    HasDerivAt (s.store n y) (s.inc n u y t) t := by
  convert (s.wdif n ht hb).mul (hd.inner ℝ hd) using 1
  all_goals try rfl
  rw [inc,real_inner_comm (u t) (y t)]
  ring

lemma inc_step {k : ℕ} (he : k=s.start+n) (ht : 0<t) (hb : t ≤ s.b)
    (B : Link E H) (C : Link Y H) (hc : ∀ z, ⟪C.f z,C.f z⟫ ≤ (k+1:ℝ)*⟪z,z⟫)
    (u y : ℝ → E) (z : ℝ → Y) :
    s.inc n (fun t => u t-B.b (line B C y z t)) y t +
      s.inc (n+1) (tap C (line B C y z)) z t ≤ s.inc n u y t := by
  simp only [inc,tap,inner_sub_left,inner_neg_left,B.rev,C.rev]
  rw [real_inner_comm (B.f (y t)) (line B C y z t),real_inner_comm (C.f (z t)) (line B C y z t)]
  unfold line
  linear_combination s.edge n he ht hb (B.f (y t)) (C.f (z t)) (z t) (hc _)
end Scale

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open Filter Cert
open scoped Topology
variable {ι : Type} [Fintype ι]

variable [FiniteDimensional ℝ E] {k : ℕ} {R : Flow E} {u y : ℝ → E}

lemma Stack.energy (s : Scale) (hb : s.sign=0 ∨ s.b=1/2) (h : Stack k R)
    (n : ℕ) (he : k=s.start+n) (hr : R u y) (hu : Continuous u) (hz : s.rho=0 ∨ u 0=0) :
    ∃ F : ℝ → ℝ, Tendsto F (𝓝[>] 0) (𝓝 0) ∧ s.coeff n*turn u y u y s.b ≤ F s.b ∧
      ∀ t, 0 < t → t ≤ s.b → Slopes F t (s.inc n u y t) := by
  induction h generalizing n with
  | leaf =>
    refine ⟨s.store n y,s.vanishes n (hr.2 0) hr.1 hz,?_,fun t ht ht' => ?_⟩
    · rw [turn_base hu hu hr hr]
      exact s.cap n hb y
    · exact ⟨_,s.store_der n ht ht' (hr.2 t),le_rfl⟩
  | grow B C h hR ih =>
    obtain ⟨h0,z,hz',hy⟩ := hr
    have h1 := (hR.reg hz').1
    have cy := continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt
    have cz := hR.cont hz'
    have hv := tap_cont C (line_cont B C cy cz)
    have h2 : tap C (line B C y z) 0=0 := by simp [tap,line,h0,h1]
    obtain ⟨F,hF,hF',dF⟩ := ih (n+1) (by omega) hz' hv (.inr h2)
    have h3 : HasDerivAt y (u 0) 0 := by simpa only [line,h0,h1,map_zero,sub_zero] using hy 0
    have h4 := (s.vanishes n h3 h0 hz).add hF
    rw [zero_add] at h4
    refine ⟨fun t => s.store n y t+F t,h4,?_,fun t ht ht' => ?_⟩
    · have h5 := turn_step B C hu hu cz cz ⟨h0,hy⟩ ⟨h0,hy⟩ s.b
      have h6 := s.cap n hb y
      rw [← h5] at h6
      rw [s.parity] at hF'
      change _ ≤ s.wt n s.b*⟪y s.b,y s.b⟫+F s.b
      linear_combination hF' + h6
    · obtain ⟨d,hd,hle⟩ := dF t ht ht'
      have hd' := s.store_der n ht ht' (u:=fun t => u t-B.b (line B C y z t)) (hy t)
      exact ⟨_,hd'.add hd,(add_le_add le_rfl hle).trans (s.inc_step n he ht ht' B C h u y z)⟩

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open Filter Cert
open scoped Topology
variable {ι : Type} [Fintype ι]

def prim (f : ℝ → E) (t : ℝ) := ∫ x in (0:ℝ)..t, f x
lemma prim_zero (f : ℝ → E) : prim f 0=0 := intervalIntegral.integral_same

lemma prim_der [FiniteDimensional ℝ E] {f : ℝ → E} (h : Continuous f) (t : ℝ) :
    HasDerivAt (prim f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

lemma slopes_int {G F : ℝ → ℝ} {b : ℝ} (hb : 0<b)
    (hg : Tendsto G (𝓝[>] 0) (𝓝 0)) (hc : Continuous F)
    (hd : ∀ t, 0 < t → t ≤ b → Slopes G t (F t)) :
    G b ≤ prim F b := by
  let J := fun t => prim F t-G t
  have hu (t : ℝ) (ht : t ∈ Set.Ioc 0 b) :
      DifferentiableAt ℝ J t ∧ 0 ≤ deriv J t := by
    obtain ⟨d,hd',hle⟩ := hd t ht.1 ht.2
    have he := (prim_der hc t).sub hd'
    exact ⟨he.differentiableAt,he.deriv.symm ▸ sub_nonneg.mpr hle⟩
  have hm : MonotoneOn J (Set.Ioc 0 b) :=
    monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
      (fun t ht => (hu t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (hu t (interior_subset ht)).1.differentiableWithinAt)
      (fun t ht => (hu t (interior_subset ht)).2)
  have h0 := (((prim_der hc 0).continuousAt.continuousWithinAt
    (s:=Set.Ioi (0:ℝ))).tendsto).sub hg
  rw [prim_zero,sub_zero] at h0
  apply sub_nonneg.mp
  change 0 ≤ J b
  apply le_of_tendsto h0
  filter_upwards [Ioc_mem_nhdsGT hb] with t ht
  exact hm ht ⟨hb,le_rfl⟩ ht.2

lemma pass_bound {k : ℕ} (hk : k ≤ 2) {t : ℝ} (ht : 0<t)
    (u y : ℝ → E) :
    (low k hk).inc 0 u y t ≤ ⟪u t,u t⟫-2*⟪u t,y t⟫ := by
  rw [Scale.inc,Scale.first,Scale.first_d]
  change 2*lowW t*⟪u t,y t⟫-lowD t*⟪y t,y t⟫ ≤ _
  have h : 0 ≤ ⟪u t-t⁻¹ • y t,u t-t⁻¹ • y t⟫ := real_inner_self_nonneg
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (u t) (y t)] at h
  rw [show lowW t=t⁻¹-1 by unfold lowW; field_simp]
  unfold lowD
  linear_combination h

lemma Stack.pass [FiniteDimensional ℝ E] {k : ℕ} {R : Flow E} {u y : ℝ → E}
    (h : Stack k R) (hk : k ≤ 2) (hr : R u y) (hu : Continuous u) :
    2*(∫ t in (0:ℝ)..1, ⟪u t,y t⟫) ≤ ∫ t in (0:ℝ)..1, ⟪u t,u t⟫ := by
  obtain ⟨F,h0,he,hf⟩ := h.energy (low k hk) (.inl rfl) 0 rfl hr hu (.inl rfl)
  have hy := h.cont hr
  have hs (t : ℝ) (ht : 0<t) (hb : t ≤ 1) :
      Slopes F t (⟪u t,u t⟫-2*⟪u t,y t⟫) := by
    obtain ⟨d,hd,hle⟩ := hf t ht hb
    exact ⟨d,hd,hle.trans (pass_bound hk ht u y)⟩
  have hc : Continuous (fun t => ⟪u t,u t⟫-2*⟪u t,y t⟫) := by fun_prop
  have hq := slopes_int zero_lt_one h0 hc hs
  change 0*(-1:ℝ)^0*_ ≤ F 1 at he
  rw [zero_mul,zero_mul] at he
  rw [prim,intervalIntegral.integral_sub ((hu.inner (𝕜:=ℝ) hu).intervalIntegrable _ _)
      (by exact Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul] at hq
  exact sub_nonneg.mp (he.trans hq)

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open Filter Cert
open scoped Topology
variable {ι : Type} [Fintype ι]

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

lemma carried (B : Link E H) (C : Link Y H) (hc : ∀ z, ⟪C.f z,C.f z⟫ ≤ 3*⟪z,z⟫)
    (y : ℝ → E) (z : ℝ → Y) {t : ℝ} (ht : 0<t) (hb : t ≤ 1/2) :
    upper.inc 0 (tap C (line B C y z)) z t +
    (2*W t*⟪C.f (z t),B.f (y t)⟫+R t*⟪C.f (z t),C.f (z t)⟫) ≤ 0 := by
  rw [Scale.inc,Scale.first,Scale.first_d]
  change 2*W t*⟪-C.b (B.f (y t)-C.f (z t)),z t⟫-hiD t*⟪z t,z t⟫+_ ≤ _
  have h1 : 0 ≤ eta t/t^3 := by
    unfold eta
    have : 0 < 12-10*t := by linarith
    positivity
  rw [inner_neg_left,C.rev,inner_sub_left,real_inner_comm (C.f (z t)) (B.f (y t)),hiD,R]
  linear_combination (eta t/t^3) * hc (z t)

lemma twist_cont {f Q : ℝ → E} (hf : Continuous f) (hQ : Continuous Q) (l : E) :
    Continuous fun t => twist t (f t) (Q t) l := by
  unfold twist tau
  fun_prop

lemma fuel_cont {f Q z : ℝ → E} (hf : Continuous f) (hQ : Continuous Q) (hz : Continuous z)
    (a l : E) : Continuous fun t => fuel t a l (f t) (Q t) (z t) := by
  have hb := twist_cont hf hQ l
  unfold fuel
  fun_prop

def pulse (a l : E) (f Q : ℝ → E) (t : ℝ) := a+f t+twist t (f t) (Q t) l
lemma pulse_cont {f Q : ℝ → E} (hf : Continuous f) (hQ : Continuous Q) (a l : E) :
    Continuous (pulse a l f Q) :=
  (continuous_const.add hf).add (twist_cont hf hQ l)

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open Filter Cert
open scoped Topology
variable {ι : Type} [Fintype ι]
variable {Y A : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
  [FiniteDimensional ℝ Y] [FiniteDimensional ℝ A]

theorem storage (D : Link E A) (B : Link E H) (C : Link Y H) {S : Flow Y}
    (hd : ∀ x, ⟪D.b x,D.b x⟫ ≤ ⟪x,x⟫)
    (hc : ∀ z, ⟪C.f z,C.f z⟫ ≤ 3*⟪z,z⟫) (hS : Stack 3 S)
    {a l : A} {f Q : ℝ → A} {z : ℝ → E} (hf : Continuous f)
    (hq : ∀ t, HasDerivAt Q (f t) t) (h1 : Q 0=0) (h2 : Q (1/2)=0)
    {u : ℝ → E} (hu : u = fun t => D.b (pulse a l f Q t)) (hz : chain B C S u z) :
    turn u z u z (1/2) ≤
      ∫ t in (0:ℝ)..1/2, fuel t a l (f t) (Q t) (D.f (z t)) := by
  have cq := continuous_iff_continuousAt.mpr fun t => (hq t).continuousAt
  have cu : Continuous u := hu.symm ▸ (D.b.continuous_of_finiteDimensional.comp
    (pulse_cont hf cq a l))
  obtain ⟨h0,y,hy,dh⟩ := hz
  have cz := continuous_iff_continuousAt.mpr fun t => (dh t).continuousAt
  have cy := hS.cont hy
  have cy0 := (hS.reg hy).1
  let r := tap C (line B C z y)
  have r0 : r 0=0 := by simp [r,tap,line,cy0,h0]
  have cr : Continuous r := tap_cont _ (line_cont _ _ cz cy)
  obtain ⟨G,hg,eg,dg⟩ := hS.energy upper (.inr rfl) 0 rfl hy cr (.inr r0)
  have de (t : ℝ) : HasDerivAt z
      (D.b (a+f t+twist t (f t) (Q t) l)-B.b (B.f (z t)-C.f (y t))) t := by
    specialize dh t
    rw [hu] at dh
    exact dh
  obtain ⟨F,hh,ef,df⟩ := certify D B hd a l z Q f (fun t => C.f (y t)) de hq h0 h1 h2
  let supply := fun t => fuel t a l (f t) (Q t) (D.f (z t))
  have cs : Continuous supply := fuel_cont hf cq (D.f.continuous_of_finiteDimensional.comp cz) a l
  have d (t : ℝ) (ht : 0<t) (hb : t ≤ 1/2) : Slopes (fun x => F x+G x) t (supply t) := by
    obtain ⟨v,hv,lv⟩ := df t ht hb
    obtain ⟨w,hw,lw⟩ := dg t ht hb
    refine ⟨_,hv.add hw,?_⟩
    dsimp only [supply]
    linear_combination lv + lw + carried B C hc z y ht hb
  have hl := hh.add hg
  rw [zero_add] at hl
  have hj := slopes_int (by norm_num : (0:ℝ)<1/2) hl cs d
  apply le_trans _ hj
  have he := turn_step B C cu cu cy cy ⟨h0,dh⟩ ⟨h0,dh⟩ (1/2)
  rw [show (1:ℝ)-1/2=1/2 by norm_num] at he
  change (-1:ℝ)*(-1)^0*turn r y r y (1/2) ≤ G (1/2) at eg
  change turn u z u z (1/2)+turn r y r y (1/2)=_ at he
  change _ ≤ F (1/2)+G (1/2)
  linarith only [ef,eg,he]

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open Filter Cert
open scoped Topology
variable {ι : Type} [Fintype ι]

def Mirror (f : ℝ → E) := ∀ t, f (1-t)=f t
def Anti (f : ℝ → E) := ∀ t, f (1-t) = -f t

lemma anti_half {f : ℝ → E} (hf : Anti f) : f (1/2)=0 := by
  have h := hf (1/2)
  rw [show (1:ℝ)-1/2=1/2 by norm_num] at h
  apply ext_inner_right ℝ
  intro y
  have hh := congrArg (fun z => ⟪z,y⟫) h
  rw [inner_neg_left] at hh
  rw [inner_zero_left]; linarith

lemma tau_flip (t : ℝ) : tau (1-t) = -tau t := by unfold tau; ring
lemma twist_anti {f Q : ℝ → E} (hf : Mirror f) (hQ : Anti Q) (l : E) :
    Anti (fun t => twist t (f t) (Q t) l) := by
  intro t
  simp only [twist,hf t,hQ t,tau_flip]
  module

lemma half_int {F : ℝ → ℝ} (hF : Continuous F) :
    (∫ t in (0:ℝ)..1, F t) = ∫ t in (0:ℝ)..1/2, F t+F (1-t) := by
  have hr : Continuous fun t => F (1-t) := by fun_prop
  rw [intervalIntegral.integral_add (hF.intervalIntegrable _ _) (hr.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left,sub_zero,show (1:ℝ)-1/2=1/2 by norm_num]
  exact (intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _)
    (hF.intervalIntegrable _ _)).symm

def pay (l a : E) := ⟪l,a⟫/3-⟪l,l⟫/8
def diffOut (D : Link E H) (e : ℝ → H) (z : ℝ → E) (t : ℝ) :=
  e t-(2:ℝ) • D.f (z t)

lemma across (D : Link E H) (a l : H) {f Q : ℝ → H}
    (hf : Mirror f) (hQ : Anti Q) (z : ℝ → E) (t : ℝ) :
    let e := pulse a l f Q
    let u := fun t => D.b (e t)
    let out := diffOut D e z
    ⟪e (1-t),out t⟫+⟪e (1-(1-t)),out (1-t)⟫=
      2*(fuel t a l (f t) (Q t) (D.f (z t))-spin u z u z t+pay l a) := by
  have hb : twist (1-t) (f (1-t)) (Q (1-t)) l = -twist t (f t) (Q t) l := twist_anti hf hQ l t
  simp only [diffOut,spin,inner_sub_right,real_inner_smul_right,real_inner_comm (D.b _) (z _),
    D.rev, sub_sub_cancel,pulse,hb]
  simp only [hf t]
  simp only [fuel,pay,inner_add_left,inner_add_right,inner_sub_left,inner_neg_left,inner_neg_right,
    real_inner_comm (a) (twist t (f t) (Q t) l),real_inner_comm (f t) (twist t (f t) (Q t) l)]
  ring

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open Filter Cert
open scoped Topology
variable {ι : Type} [Fintype ι]
variable {Y A : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
  [FiniteDimensional ℝ Y] [FiniteDimensional ℝ A]

lemma zero_store (D : Link E A)
    (hd : ∀ x, ⟪D.b x,D.b x⟫ ≤ ⟪x,x⟫) {a l : A} {f Q : ℝ → A} {z : ℝ → E} (hf : Continuous f)
    (hq : ∀ t, HasDerivAt Q (f t) t) (h1 : Q 0=0) (h2 : Q (1/2)=0)
    {u : ℝ → E} (hu : u = fun t => D.b (pulse a l f Q t)) (hz : plain u z) :
    turn u z u z (1/2) ≤
      ∫ t in (0:ℝ)..1/2, fuel t a l (f t) (Q t) (D.f (z t)) := by
  let B : Link E E := ⟨0,0,fun x y => by simp⟩
  refine storage D B B hd (fun v => ?_) Stack.leaf hf hq h1 h2 hu
    ⟨hz.1,0,⟨rfl,?_⟩,?_⟩
  · simpa only [B,LinearMap.zero_apply,inner_zero_left] using
      mul_nonneg (by norm_num : (0:ℝ)≤3) (real_inner_self_nonneg (x:=v))
  · intro t
    simp only [B,tap,LinearMap.zero_apply,neg_zero]
    exact hasDerivAt_const _ _
  · intro t
    simp only [B,LinearMap.zero_apply,sub_zero]
    exact hz.2 t

lemma Stack.mid {R : Flow E} (hr : Stack 2 R) (D : Link E A)
    (hd : ∀ x, ⟪D.b x,D.b x⟫ ≤ ⟪x,x⟫) {a l : A} {f Q : ℝ → A} {z : ℝ → E} (hf : Continuous f)
    (hq : ∀ t, HasDerivAt Q (f t) t) (h1 : Q 0=0) (h2 : Q (1/2)=0)
    {u : ℝ → E} (hu : u = fun t => D.b (pulse a l f Q t)) (hz : R u z) :
    turn u z u z (1/2) ≤
      ∫ t in (0:ℝ)..1/2, fuel t a l (f t) (Q t) (D.f (z t)) := by
  cases hr with
  | leaf => exact zero_store D hd hf hq h1 h2 hu hz
  | grow B C h hR =>
    exact storage D B C hd (by norm_num at h ⊢; exact h) hR hf hq h1 h2 hu hz

def reflected (f g : ℝ → E) := ∫ t in (0:ℝ)..1, ⟪f (1-t),g t⟫

theorem Stack.second {R : Flow E} (hr : Stack 2 R) (D : Link E A)
    (hd : ∀ x, ⟪D.b x,D.b x⟫ ≤ ⟪x,x⟫) {a l : A} {f Q : ℝ → A} {z : ℝ → E}
    (hf : Continuous f) (mf : Mirror f) (aq : Anti Q)
    (hq : ∀ t, HasDerivAt Q (f t) t) (h1 : Q 0=0)
    (hz : R (fun t => D.b (pulse a l f Q t)) z) :
    pay l a ≤ reflected (pulse a l f Q) (diffOut D (pulse a l f Q) z) := by
  let e := pulse a l f Q
  let u := fun t => D.b (e t)
  have cq := continuous_iff_continuousAt.mpr fun t => (hq t).continuousAt
  have ce : Continuous e := pulse_cont hf cq a l
  have cu : Continuous u := D.b.continuous_of_finiteDimensional.comp ce
  have cz := hr.cont hz
  have co : Continuous (diffOut D e z) :=
    ce.sub (continuous_const.smul (D.f.continuous_of_finiteDimensional.comp cz))
  have hh := hr.mid D hd hf hq h1 (anti_half aq) rfl hz
  let F := fun t => fuel t a l (f t) (Q t) (D.f (z t))
  have cf : Continuous F := fuel_cont hf cq (D.f.continuous_of_finiteDimensional.comp cz) a l
  have cs := spin_cont cu cz cu cz
  have cc : Continuous (fun t => ⟪e (1-t),diffOut D e z t⟫) :=
    (ce.comp (continuous_const.sub continuous_id')).inner co
  rw [reflected,half_int cc]
  have hx : (fun t => ⟪e (1-t),diffOut D e z t⟫+⟪e (1-(1-t)),diffOut D e z (1-t)⟫) =
       fun t => 2*(F t-spin u z u z t+pay l a) := funext (across D a l mf aq z)
  rw [show (∫ t in (0:ℝ)..1/2, ⟪e (1-t),diffOut D e z t⟫+⟪e (1-(1-t)),diffOut D e z (1-t)⟫) =
       ∫ t in (0:ℝ)..1/2, 2*(F t-spin u z u z t+pay l a) from
         intervalIntegral.integral_congr (fun t _ => congrFun hx t)]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
        ((show Continuous (fun t => F t-spin u z u z t) from cf.sub cs).intervalIntegrable _ _) (g:=fun _ => pay l a) intervalIntegrable_const,
      intervalIntegral.integral_sub (cf.intervalIntegrable _ _) (cs.intervalIntegrable _ _),
      intervalIntegral.integral_const,smul_eq_mul]
  change (∫ t in (0:ℝ)..1/2, spin u z u z t) ≤ ∫ t in (0:ℝ)..1/2, F t at hh
  linarith only [hh]

end
end RPCD

/-! ## Existence of responses to continuous inputs -/

namespace RPCD
open NormedSpace
noncomputable section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

lemma ode (A : X →ₗ[ℝ] X) {f : ℝ → X} (hc : Continuous f) :
    ∃ z : ℝ → X, z 0=0 ∧ ∀ t, HasDerivAt z (A (z t)+f t) t := by
  let M := A.toContinuousLinearMap
  let g (t : ℝ) := exp (t • (-M)) (f t)
  let y (t : ℝ) := ∫ x in (0:ℝ)..t, g x
  have he : Continuous fun u : ℝ => exp (u • (-M)) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_exp_smul_const (-M) u).continuousAt
  have hg : Continuous g := he.clm_apply hc
  have dh (t : ℝ) : HasDerivAt y (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  refine ⟨fun t => exp (t • M) (y t),by simp [y],fun t => ?_⟩
  have d := (hasDerivAt_exp_smul_const M t).clm_apply (dh t)
  letI := NormedAlgebra.restrictScalars ℚ ℝ (X →L[ℝ] X)
  have hh : exp (t • M)*exp (t • (-M))=1 := by
    rw [smul_neg,← exp_add_of_commute (Commute.refl _).neg_right,add_neg_cancel,exp_zero]
  rw [((Commute.refl M).smul_left t).exp_left.eq] at d
  have ht : exp (t • M) (g t)=f t := by
    rw [show g t=exp (t • (-M)) (f t) from rfl,← ContinuousLinearMap.mul_apply,hh,
      ContinuousLinearMap.one_apply]
  rw [ht,ContinuousLinearMap.mul_apply] at d
  exact d

def Model {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : Flow E)
    (M : X →ₗ[ℝ] X) (I : E →ₗ[ℝ] X) (O : X →ₗ[ℝ] E) : Prop :=
  ∀ (u : ℝ → E) (z : ℝ → X), z 0=0 → (∀ t, HasDerivAt z (M (z t)+I (u t)) t) →
      R u (fun t => O (z t))

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def Realized (R : Flow E) :=
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : FiniteDimensional ℝ X)
    (M : X →ₗ[ℝ] X) (I : E →ₗ[ℝ] X) (O : X →ₗ[ℝ] E), Model R M I O

lemma lift_model (B : Link E H) (C : Link Y H) {R : Flow Y} [FiniteDimensional ℝ E]
    (h : Realized R) : Realized (chain B C R) := by
  obtain ⟨X,nX,aX,dX,M,I,O,hM⟩ := h
  let F := LinearMap.fst ℝ E X
  let S := LinearMap.snd ℝ E X
  let G := B.f.comp F - C.f.comp (O.comp S)
  let D := (-B.b.comp G).prod (M.comp S - I.comp (C.b.comp G))
  let L : E →ₗ[ℝ] E × X := LinearMap.id.prod 0
  refine ⟨E × X,inferInstance,inferInstance,inferInstance,D,L,F,?_⟩
  intro u x hx hd
  let y := fun t => (x t).1
  let z := fun t => O (x t).2
  refine ⟨by simp only [hx,map_zero], z, hM (tap C (line B C y z)) (fun t => (x t).2)
    (by rw [hx];rfl) (fun t => ?_),fun t => ?_⟩
  · have d := (ContinuousLinearMap.snd ℝ E X).hasFDerivAt.comp_hasDerivAt t (hd t)
    change HasDerivAt (fun t => (x t).2)
      (M (x t).2-I (C.b (G (x t)))+0) t at d
    rw [add_zero,sub_eq_add_neg,← map_neg] at d
    exact d
  · have d := (ContinuousLinearMap.fst ℝ E X).hasFDerivAt.comp_hasDerivAt t (hd t)
    change HasDerivAt (fun t => (x t).1) (-B.b (G (x t))+u t) t at d
    rw [add_comm,← sub_eq_add_neg] at d
    exact d

lemma Stack.real [FiniteDimensional ℝ E] {R : Flow E} {k : ℕ} (h : Stack k R) : Realized R := by
  induction h with
  | @leaf k E _ _ _ =>
    refine ⟨E,inferInstance,inferInstance,inferInstance,0,LinearMap.id,LinearMap.id,?_⟩
    intro u z hz hd
    refine ⟨hz, fun t => ?_⟩
    simpa only [LinearMap.zero_apply,zero_add,LinearMap.id_apply] using hd t
  | grow B C _ _ ih => exact lift_model B C ih

theorem Stack.exists_response [FiniteDimensional ℝ E] {R : Flow E} {k : ℕ} (h : Stack k R)
    (u : ℝ → E) (hu : Continuous u) : ∃ y, R u y := by
  obtain ⟨X,nX,aX,dX,M,I,O,hM⟩ := h.real
  obtain ⟨z,h0,hd⟩ := ode M (I.continuous_of_finiteDimensional.comp hu)
  exact ⟨_,hM u z h0 hd⟩

end
end RPCD

/-! ## Continuous paths, integration, and reflection about the midpoint -/

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Time

abbrev Track (E : Type) [TopologicalSpace E] := C(ℝ,E)

def flat : E →ₗ[ℝ] Track E where
  toFun := ContinuousMap.const ℝ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rev : Track E →ₗ[ℝ] Track E where
  toFun f := ⟨fun t => f (1-t), by fun_prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def clock : Track E →ₗ[ℝ] Track E where
  toFun f := ⟨fun t => tau t • f t, by unfold tau; fun_prop⟩
  map_add' f g := ContinuousMap.ext fun t => smul_add _ (f t) (g t)
  map_smul' c f := ContinuousMap.ext fun t => smul_comm (tau t) c (f t)

def liftL [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] H) : Track E →ₗ[ℝ] Track H where
  toFun f := ⟨fun t => T (f t),T.continuous_of_finiteDimensional.comp f.continuous⟩
  map_add' f g := ContinuousMap.ext fun t => T.map_add (f t) (g t)
  map_smul' c f := ContinuousMap.ext fun t => T.map_smul c (f t)

lemma flat_at (x : E) (t : ℝ) : flat x t=x := rfl
lemma rev_at (f : Track E) (t : ℝ) : rev f t=f (1-t) := rfl
lemma clock_at (f : Track E) (t : ℝ) : clock f t=tau t • f t := rfl
lemma lift_at [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] H) (f : Track E) (t : ℝ) :
    liftL T f t=T (f t) := rfl

def pair (f g : Track E) := ∫ t in (0:ℝ)..1, ⟪f t,g t⟫
lemma pair_eq (f g : Track E) : reflected f g=pair (rev f) g := rfl

lemma con (f g : Track E) : Continuous fun t => ⟪f t,g t⟫ := f.continuous.inner g.continuous
lemma symm (f g : Track E) : pair f g=pair g f :=
  intervalIntegral.integral_congr fun t _ => real_inner_comm _ _
lemma pos (f : Track E) : 0 ≤ pair f f :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => real_inner_self_nonneg

lemma addL (f h g : Track E) : pair (f+h) g=pair f g+pair h g := by
  simp only [pair,ContinuousMap.add_apply,inner_add_left]
  exact intervalIntegral.integral_add ((con f g).intervalIntegrable _ _) ((con h g).intervalIntegrable _ _)
lemma subL (f h g : Track E) : pair (f-h) g=pair f g-pair h g := by
  simp only [pair,ContinuousMap.sub_apply,inner_sub_left]
  exact intervalIntegral.integral_sub ((con f g).intervalIntegrable _ _) ((con h g).intervalIntegrable _ _)
lemma mulL (f g : Track E) (c : ℝ) : pair (c • f) g=c*pair f g := by
  simp only [pair,ContinuousMap.smul_apply,real_inner_smul_left]
  exact intervalIntegral.integral_const_mul _ _
lemma negL (f g : Track E) : pair (-f) g= -pair f g := by
  simp only [pair,ContinuousMap.neg_apply,inner_neg_left,intervalIntegral.integral_neg]
lemma zeroL (g : Track E) : pair 0 g=0 := by simp [pair]
lemma addR (f g h : Track E) : pair f (g+h)=pair f g+pair f h := by
  rw [symm,addL,symm g,symm h]
lemma subR (f g h : Track E) : pair f (g-h)=pair f g-pair f h := by
  rw [symm,subL,symm g,symm h]
lemma mulR (f g : Track E) (c : ℝ) : pair f (c • g)=c*pair f g := by
  rw [symm,mulL,symm g]
lemma negR (f g : Track E) : pair f (-g)= -pair f g := by rw [symm,negL,symm g]
lemma zeroR (f : Track E) : pair f 0=0 := by rw [symm,zeroL]

end Time

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Time

lemma rev_rev (f : Track E) : rev (rev f)=f :=
  ContinuousMap.ext fun t => by rw [rev_at,rev_at,sub_sub_cancel]
lemma rev_flat (x : E) : rev (flat x)=flat x := rfl
lemma rev_clock (f : Track E) : rev (clock f)= -clock (rev f) := by
  ext t
  rw [rev_at,clock_at,tau_flip,neg_smul,ContinuousMap.neg_apply,clock_at,rev_at]

lemma rev_pair (f g : Track E) : pair (rev f) (rev g)=pair f g := by
  have h := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1)
    (fun t => ⟪f t,g t⟫) 1
  rw [sub_self,sub_zero] at h
  exact h

lemma flip_pair (f g : Track E) : pair (rev f) g=pair f (rev g) := by
  rw [← rev_pair f (rev g),rev_rev]

lemma clock_pair (f g : Track E) : pair (clock f) g=pair f (clock g) := by
  simp only [pair,clock_at,real_inner_smul_left,real_inner_smul_right]

lemma flats (x y : E) : pair (flat x) (flat y)=⟪x,y⟫ := by
  simp only [pair,flat_at,intervalIntegral.integral_const,sub_zero,one_smul]

lemma disjoint {f g : Track E} (hf : rev f=f) (hg : rev g= -g) : pair f g=0 := by
  have h := rev_pair f g
  rw [hf,hg,negR] at h
  linarith only [h]

variable [FiniteDimensional ℝ E]
lemma lift_rev (T : E →ₗ[ℝ] H) (f : Track E) : rev (liftL T f)=liftL T (rev f) := rfl
lemma lift_flat (T : E →ₗ[ℝ] H) (x : E) : liftL T (flat x)=flat (T x) := rfl
lemma lift_clock (T : E →ₗ[ℝ] H) (f : Track E) : liftL T (clock f)=clock (liftL T f) := by
  ext t
  rw [lift_at,clock_at,map_smul,clock_at,lift_at]

lemma lift_sym {T : E →ₗ[ℝ] E} (h : T.IsSymmetric) (f g : Track E) :
    pair (liftL T f) g=pair f (liftL T g) :=
  intervalIntegral.integral_congr fun t _ => h _ _

lemma lift_adj [FiniteDimensional ℝ H] {T : E →ₗ[ℝ] H} {S : H →ₗ[ℝ] E}
    (h : ∀ x y, ⟪T x,y⟫=⟪x,S y⟫) (f : Track E) (g : Track H) :
    pair (liftL T f) g=pair f (liftL S g) :=
  intervalIntegral.integral_congr fun t _ => h _ _

lemma lift_le {T : E →ₗ[ℝ] H} (h : ∀ x, ⟪T x,T x⟫ ≤ ⟪x,x⟫) (f : Track E) :
    pair (liftL T f) (liftL T f) ≤ pair f f :=
  intervalIntegral.integral_mono_on zero_le_one ((con _ _).intervalIntegrable _ _)
    ((con _ _).intervalIntegrable _ _) fun t _ => h (f t)

end Time

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Time
variable [FiniteDimensional ℝ E]

def cum : Track E →ₗ[ℝ] Track E where
  toFun f := ⟨prim f,continuous_iff_continuousAt.mpr fun t => (prim_der f.continuous t).continuousAt⟩
  map_add' f g := ContinuousMap.ext fun t =>
    intervalIntegral.integral_add (f.continuous.intervalIntegrable _ _) (g.continuous.intervalIntegrable _ _)
  map_smul' c f := ContinuousMap.ext fun t => intervalIntegral.integral_smul c f

def avg : Track E →ₗ[ℝ] E where
  toFun f := cum f 1
  map_add' f g := by rw [map_add,ContinuousMap.add_apply]
  map_smul' c f := by rw [map_smul,ContinuousMap.smul_apply]; rfl

lemma cum_at (f : Track E) (t : ℝ) : cum f t=∫ x in (0:ℝ)..t, f x := rfl
lemma cum_0 (f : Track E) : cum f 0=0 := prim_zero _
lemma cum_1 (f : Track E) : cum f 1=avg f := rfl
lemma cum_der (f : Track E) (t : ℝ) : HasDerivAt (cum f) (f t) t := prim_der f.continuous _
lemma avg_eq (f : Track E) : avg f=∫ x in (0:ℝ)..1, f x := rfl

lemma cum_of {y f : Track E} (h : ∀ t, HasDerivAt y (f t) t) :
    cum f=y-flat (y 0) := by
  ext t
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (f.continuous.intervalIntegrable _ _)
lemma avg_flat (x : E) : avg (flat x)=x := by
  simp only [avg_eq,flat_at,intervalIntegral.integral_const,sub_zero,one_smul]
lemma avg_rev (f : Track E) : avg (rev f)=avg f := by
  simp only [avg_eq,rev_at,intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]
lemma flatL (x : E) (f : Track E) : pair (flat x) f=⟪x,avg f⟫ :=
  (innerSL ℝ x).intervalIntegral_comp_comm (f.continuous.intervalIntegrable _ _)
lemma flatR (x : E) (f : Track E) : pair f (flat x)=⟪avg f,x⟫ := by
  rw [symm,flatL,real_inner_comm]
lemma flat_avg (f g : Track E) : pair f (flat (avg g))=⟪avg f,avg g⟫ := flatR _ _

lemma cum_rev (f : Track E) : cum (rev f) = flat (avg f)-rev (cum f) := by
  ext t
  rw [cum_at,ContinuousMap.sub_apply,flat_at,rev_at,cum_at,avg_eq]
  simp only [rev_at,intervalIntegral.integral_comp_sub_left,sub_zero]
  exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
    (f.continuous.intervalIntegrable _ _) (f.continuous.intervalIntegrable _ _))

lemma cum_lift [FiniteDimensional ℝ H] (T : E →ₗ[ℝ] H) (f : Track E) :
    cum (liftL T f)=liftL T (cum f) := ContinuousMap.ext fun t =>
  T.toContinuousLinearMap.intervalIntegral_comp_comm (f.continuous.intervalIntegrable _ _)

lemma avg_lift [FiniteDimensional ℝ H] (T : E →ₗ[ℝ] H) (f : Track E) :
    avg (liftL T f)=T (avg f) := by rw [← cum_1,cum_lift,lift_at,cum_1]

end Time

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Time
variable [FiniteDimensional ℝ E]

def Der (f g : Track E) : Prop := ∀ t, HasDerivAt f (g t) t

lemma Der.of_cum (f : Track E) : Der (cum f) f := cum_der _
lemma Der.lift [FiniteDimensional ℝ H] {f g : Track E} (h : Der f g) (T : E →ₗ[ℝ] H) :
    Der (liftL T f) (liftL T g) := fun t => lin_der T (h t)
lemma Der.rev' {f g : Track E} (h : Der f g) :
    Der (rev f) (-rev g) := fun t => (h (1-t)).comp_const_sub _ _
lemma Der.add' {f g p q : Track E} (h : Der f g) (h' : Der p q) :
    Der (f+p) (g+q) := fun t => (h t).add (h' t)
lemma Der.sub' {f g p q : Track E} (h : Der f g) (h' : Der p q) :
    Der (f-p) (g-q) := fun t => (h t).sub (h' t)
lemma Der.clock' {f g : Track E} (h : Der f g) : Der (clock f) (f+clock g) := by
  intro t
  have hh := (der_tau t).smul (h t)
  rw [one_smul,add_comm] at hh
  exact hh
lemma Der.flat' (x : E) : Der (flat x) 0 := fun t => hasDerivAt_const _ _

lemma ibp {f g p q : Track E} (h : Der f g) (k : Der p q) :
    pair f q + pair g p=⟪f 1,p 1⟫-⟪f 0,p 0⟫ := by
  unfold pair
  rw [← intervalIntegral.integral_add ((con f q).intervalIntegrable _ _)
    ((con g p).intervalIntegrable _ _)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (h t).inner ℝ (k t))
    (((con f q).add (con g p)).intervalIntegrable _ _)

lemma cum_sum (f g : Track E) :
    pair (cum f) g + pair f (cum g)=⟪avg f,avg g⟫ := by
  rw [ibp (Der.of_cum f) (Der.of_cum g),cum_1,cum_1,cum_0,inner_zero_left,sub_zero]

lemma cum_self (f : Track E) : pair f (cum f)=⟪avg f,avg f⟫/2 := by
  have h := cum_sum f f
  rw [symm (cum f)] at h
  linarith only [h]
lemma cum_pos (f : Track E) : 0 ≤ pair f (cum f) := by
  rw [cum_self]
  exact div_nonneg real_inner_self_nonneg (by norm_num)

lemma cum_symm (f g : Track E) :
    pair (rev f) (cum g)=pair (rev g) (cum f) := by
  have h := cum_sum (rev f) g
  rw [cum_rev,subL,flatL,flip_pair,symm (cum f),avg_rev] at h
  linarith only [h]

end Time

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Time
variable [FiniteDimensional ℝ E]

lemma tau_sq : (∫ t in (0:ℝ)..1, tau t^2)=1/12 := by
  have h : ∀ t : ℝ, HasDerivAt (fun x => tau x^3/3) (tau t^2) t := by
    intro t
    convert ((der_tau t).pow 3).div_const 3 using 1
    all_goals try rfl
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    (Continuous.intervalIntegrable (by unfold tau;fun_prop) _ _)]
  norm_num [tau]

lemma clock_flat (x y : E) : pair (clock (flat x)) (clock (flat y))=⟪x,y⟫/12 := by
  calc
    _ = ∫ t in (0:ℝ)..1, ⟪x,y⟫*tau t^2 := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [clock_at,flat_at,real_inner_smul_left,real_inner_smul_right]
      ring
    _ = _ := by rw [intervalIntegral.integral_const_mul,tau_sq]; ring

lemma clock_le (f : Track E) : pair (clock f) (clock f) ≤ pair f f/4 := by
  rw [pair,pair,div_eq_inv_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one ((con _ _).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro t ht
  rw [clock_at,real_inner_smul_left,real_inner_smul_right,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ real_inner_self_nonneg
  unfold tau
  nlinarith [ht.1,ht.2]

lemma avg_anti {f : Track E} (h : rev f= -f) : avg f=0 := by
  have hh := avg_rev f
  rw [h,map_neg] at hh
  apply ext_inner_right ℝ
  intro y
  have he := congrArg (fun z => ⟪z,y⟫) hh
  rw [inner_neg_left] at he
  rw [inner_zero_left]
  linarith only [he]

lemma cum_const (x : E) : cum (flat x) = clock (flat x)+(1/2:ℝ) • flat x := by
  ext t
  rw [cum_at,ContinuousMap.add_apply,ContinuousMap.smul_apply,clock_at,flat_at]
  simp only [flat_at,intervalIntegral.integral_const,tau]
  module

lemma blank {f : Track E} (h : rev f=f) (h0 : avg f=0) : rev (cum f)= -cum f := by
  have he := cum_rev f
  rw [h,h0,map_zero,zero_sub] at he
  exact (neg_eq_iff_eq_neg.mpr he).symm

lemma odd_test {c : E} {f b : Track E} (hf : rev f=f) (h0 : avg f=0)
    (hb : rev b= -b) :
    pair (rev (flat c+f+b)) (cum (flat c+f+b)) =
      ⟪c,c⟫/2-2*pair b (clock (flat c)+cum f) := by
  have h1 := cum_symm (flat c+f) b
  have h2 : rev (flat c+f) =flat c+f := by rw [map_add,rev_flat,hf]
  rw [h2,hb,negL] at h1
  have h3 := cum_self (flat c+f)
  rw [map_add avg,avg_flat,h0,add_zero] at h3
  have h4 := cum_self b
  rw [avg_anti hb,inner_zero_left,zero_div] at h4
  rw [map_add rev,h2,hb,map_add cum,← sub_eq_add_neg,subL,addR,addR,h3,h4,h1]
  rw [map_add cum,cum_const,addR,addR,mulR,flatR,avg_anti hb,inner_zero_left,addR]
  ring

end Time

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Time
variable [FiniteDimensional ℝ E]

def combo (f : Track E) := clock f+(2:ℝ) • cum f
def offset (f : Track E) := clock f-cum f

lemma vanishing {f : Track E} (h0 : avg f=0) (w : E) :
    pair (combo f) (clock (flat w))=0 := by
  have h := ibp (Der.of_cum f).clock' (Der.flat' w).clock'
  rw [map_zero,add_zero,addL,clock_pair (cum f),clock_at,cum_1,h0,smul_zero,inner_zero_left,
    clock_at,cum_0,smul_zero,inner_zero_left] at h
  unfold combo
  rw [addL,mulL]
  linarith only [h]

lemma ibp_cross {f : Track E} (h0 : avg f=0) (g : Track E) :
    pair (cum f) (cum g) + pair (clock f) (cum g) + pair (cum f) (clock g)=0 := by
  have h := ibp (Der.of_cum f).clock' (Der.of_cum g)
  rw [addL,clock_pair (cum f),clock_at,cum_1,h0,smul_zero,inner_zero_left,
    clock_at,cum_0,smul_zero,inner_zero_left] at h
  linarith only [h]

lemma half_self {f : Track E} (h0 : avg f=0) :
    pair (clock f) (cum f) = -pair (cum f) (cum f)/2 := by
  have h := ibp_cross h0 f
  rw [symm (cum f) (clock f)] at h
  linarith only [h]

lemma combo_own {f : Track E} (h0 : avg f=0) :
    pair (combo f) (cum f) = 3/2*pair (cum f) (cum f) := by
  rw [combo,addL,mulL,half_self h0]; ring

lemma combo_other {f : Track E} (h0 : avg f=0) (g : Track E) :
    pair (combo f) (cum g) = -pair (cum f) (offset g) := by
  rw [combo,offset,addL,mulL,subR]
  linarith only [ibp_cross h0 g]

lemma half_sym {f : Track E} (h0 : avg f=0) {T : E →ₗ[ℝ] E} (h : T.IsSymmetric) :
    pair (clock f) (liftL T (cum f))= -pair (cum f) (liftL T (cum f))/2 := by
  have hu := ibp_cross h0 (liftL T f)
  rw [cum_lift,← lift_clock,← lift_sym h (cum f) (clock f),symm (liftL T (cum f)) (clock f)] at hu
  linarith only [hu]

end Time

end
end RPCD

/-! ## Quadratic comparisons in time -/

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Time
variable [FiniteDimensional ℝ E]

variable {R : Flow E} {k : ℕ}

lemma response (h : Stack k R) (u : Track E) : ∃ y : Track E, R u y := by
  obtain ⟨y,hy⟩ := h.exists_response u u.continuous
  exact ⟨⟨y,h.cont hy⟩,hy⟩

lemma recip (h : Stack k R) {u v y x : Track E} (hu : R u y) (hv : R v x) :
    pair (rev u) x=pair (rev v) y := by
  have hh := h.recip u.continuous v.continuous hu hv
  change (∫ t in (0:ℝ)..1, ⟪rev y t,v t⟫-⟪rev u t,x t⟫)=0 at hh
  rw [intervalIntegral.integral_sub ((con (rev y) v).intervalIntegrable _ _)
    ((con (rev u) x).intervalIntegrable _ _)] at hh
  rw [symm (rev v),← flip_pair]
  exact (sub_eq_zero.mp hh).symm

lemma half_gain (h : Stack k R) (hk : k ≤ 2) {u y : Track E} (hu : R u y) :
    2*pair u y ≤ pair u u := h.pass hk hu u.continuous

def even (f : Track E) := (1/2:ℝ) • (f+rev f)
def odd (f : Track E) := (1/2:ℝ) • (f-rev f)
lemma even_odd (f : Track E) : even f+odd f=f := by unfold even odd;module
lemma even_rev (f : Track E) : rev (even f)=even f := by
  rw [even,map_smul,map_add,rev_rev,add_comm]
lemma odd_rev (f : Track E) : rev (odd f)= -odd f := by
  rw [odd,map_smul,map_sub,rev_rev]; module

def Centered (d : Track E) := rev d=d ∧ avg d=0
def center (g : Track E) := even g-flat (avg (even g))

lemma center_ok (g : Track E) : Centered (center g) := by
  unfold Centered center
  rw [map_sub,map_sub avg,even_rev,rev_flat,avg_flat,sub_self]; exact ⟨rfl,rfl⟩
lemma center_eq (g : Track E) : flat (avg (even g))+center g=even g := by
  rw [center,add_sub_cancel]
lemma centered_lift [FiniteDimensional ℝ H] (T : E →ₗ[ℝ] H)
    {d : Track E} (h : Centered d) : Centered (liftL T d) := by
  unfold Centered
  rw [lift_rev,avg_lift,h.1,h.2,map_zero]
  exact ⟨rfl,rfl⟩

end Time

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Time
variable [FiniteDimensional ℝ E]
variable [FiniteDimensional ℝ H]

variable {R : Flow H} (N : Net E H)

def ray (r y : Track H) := r+cum (liftL N.G r)-liftL N.V.D y
def quad (r y : Track H) := pair (rev r) (ray N r y)

lemma ray_pair (a r y : Track H) :
    pair (rev a) (ray N r y) =
      pair (rev a) r + pair (rev (liftL N.U a)) (cum (liftL N.U r))
      - pair (rev (liftL N.V.D a)) y := by
  rw [ray,subR,addR,lift_rev,lift_rev,lift_sym N.V.sym,cum_lift,cum_lift,lift_adj N.adj]
  rfl

lemma ray_polar (h : Stack 1 R) {r y a z : Track H}
    (hr : R (liftL N.V.D r) y) (ha : R (liftL N.V.D a) z) :
    pair (rev a) (ray N r y)=pair (rev r) (ray N a z) := by
  rw [ray_pair,ray_pair,recip h ha hr,cum_symm,flip_pair,symm a (rev r)]

lemma ray_pos (h : Stack 1 R) {r y : Track H}
    (hr : R (liftL N.V.D r) y) (he : rev r = r) :
    0 ≤ quad N r y := by
  rw [quad,ray_pair,lift_rev,lift_rev,he]
  linarith only [half_gain h (by decide) hr,lift_le N.V.norm r,pos r,cum_pos (liftL N.U r)]

lemma first_test (h : Stack 1 R) {X : E} {r y a z : Track H}
    (hr : R (liftL N.V.D r) y) (ha : R (liftL N.V.D a) z)
    (ht : ray N r y=flat (N.S X)) (he : rev (a-r)=a-r) :
    2*⟪N.U (avg a),X⟫-quad N a z ≤ ⟪N.U (avg r),X⟫ := by
  have hh := h.sub ha hr
  have hs : R (liftL N.V.D (a-r)) (z-y) := by rw [map_sub]; exact hh
  have hq := ray_pos N h (y:=z-y) hs he
  have hd : ray N (a-r) (z-y) = ray N a z - ray N r y := by
    simp only [ray,map_sub]
    abel
  rw [quad,map_sub rev,hd,subL,subR,subR,← ray_polar N h hr ha,ht,
    flatR,flatR,avg_rev,avg_rev,← N.adj,← N.adj] at hq
  unfold quad
  linarith only [hq]

def mainTest (p : H) (d o : Track H) := flat p+d+o
lemma main_avg (p : H) {d o : Track H} (hd : Centered d) (ho : rev o= -o) :
    avg (mainTest p d o) = p := by
  rw [mainTest,map_add,map_add,avg_anti ho,hd.2,avg_flat,add_zero,add_zero]

lemma even_change (p : H) {d : Track H} (hd : Centered d) (r : Track H) :
    rev (mainTest p d (odd r)-r)=mainTest p d (odd r)-r := by
  have he : mainTest p d (odd r)-r=flat p+d-even r := by
    unfold mainTest
    conv_lhs => rhs; rw [← even_odd r]
    abel
  rw [he,map_sub,map_add,rev_flat,hd.1,even_rev]

lemma main_balance (p : H) {d o : Track H} (hd : Centered d) (ho : rev o= -o) :
    pair (rev (mainTest p d o)) (mainTest p d o) = ⟪p,p⟫+pair d d-pair o o := by
  rw [mainTest,map_add,map_add,rev_flat,hd.1,ho]
  have h := flatL p d
  rw [hd.2,inner_zero_right] at h
  simp only [addL,addR,negL,flats,h,symm d (flat p),symm o (flat p),symm o d]
  ring

lemma main_quad (p : H) {d o : Track H} (hd : Centered d) (ho : rev o= -o) (y : Track H) :
    quad N (mainTest p d o) y =
    (⟪p,p⟫+pair d d-pair o o) + (⟪N.U p,N.U p⟫/2-
        2*pair o (clock (flat (N.G p))+liftL N.G (cum d)))-
      pair (rev (liftL N.V.D (mainTest p d o))) y := by
  have hδ := centered_lift N.U hd
  have hu : rev (liftL N.U o)= -liftL N.U o := by rw [lift_rev,ho,map_neg]
  rw [quad,ray_pair,main_balance p hd ho]
  have he : liftL N.U (mainTest p d o) =
      flat (N.U p)+liftL N.U d+liftL N.U o := by rw [mainTest,map_add,map_add,lift_flat]
  rw [he,odd_test hδ.1 hδ.2 hu, lift_adj N.adj,map_add,lift_clock,lift_flat,cum_lift]
  rfl

end Time

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Time
variable [FiniteDimensional ℝ E]
variable [FiniteDimensional ℝ H]

variable (D : Link E H) {R : Flow E}
def port (e : Track H) (z : Track E) := e-(2:ℝ) • liftL D.f z

lemma port_recip (h : Stack 2 R) {e g : Track H} {z w : Track E}
    (he : R (liftL D.b e) z) (hg : R (liftL D.b g) w) :
    pair (rev e) (port D g w)=pair (rev g) (port D e z) := by
  rw [port,port,subR,subR,mulR,mulR,← lift_adj D.rev,← lift_adj D.rev (rev g),
    ← lift_rev,← lift_rev,recip h he hg,flip_pair,symm e (rev g)]

lemma port_pos (h : Stack 2 R) (hd : ∀ x, ⟪D.b x,D.b x⟫ ≤ ⟪x,x⟫)
    {e : Track H} {z : Track E} (he : R (liftL D.b e) z) : 0 ≤ pair e (port D e z) := by
  rw [port,subR,mulR,← lift_adj D.rev]
  exact sub_nonneg.mpr ((half_gain h (by decide) he).trans (lift_le hd e))

lemma port_test (h : Stack 2 R) (hd : ∀ x, ⟪D.b x,D.b x⟫ ≤ ⟪x,x⟫)
    {e g : Track H} {z w : Track E} (he : R (liftL D.b e) z) (hg : R (liftL D.b g) w)
    (ha : rev (e-g)= -(e-g)) :
    pair (rev e) (port D e z)-2*pair (rev e) (port D g w)+pair (rev g) (port D g w) ≤ 0 := by
  have hs : R (liftL D.b (e-g)) (z-w) := by rw [map_sub];exact h.sub he hg
  have hb : pair (rev (e-g)) (port D (e-g) (z-w)) ≤ 0 := by
    rw [ha,negL,neg_nonpos]
    exact port_pos D h hd (z:=z-w) hs
  have ht : port D (e-g) (z-w)=port D e z-port D g w := by
    simp only [port,map_sub]
    module
  rw [map_sub rev,ht,subL,subR,subR,← port_recip D h he hg] at hb
  linarith only [hb]

lemma cum_test {a b : Track E} (h : rev (a-b)= -(a-b)) :
    pair (rev a) (cum a)-2*pair (rev a) (cum b)+pair (rev b) (cum b) ≤ 0 := by
  have hh : pair (rev (a-b)) (cum (a-b)) ≤ 0 := by
    rw [h,negL,neg_nonpos]
    exact cum_pos _
  rw [map_sub rev,map_sub cum,subL,subR,subR,← cum_symm a b] at hh
  linarith only [hh]

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
lemma second_test (B : Link Y H) (h : Stack 2 R) (hd : ∀ x, ⟪D.b x,D.b x⟫ ≤ ⟪x,x⟫)
    {e g : Track H} {z w : Track E} (he : R (liftL D.b e) z) (hg : R (liftL D.b g) w)
    (ha : rev (e-g)= -(e-g)) {u y : Track Y}
    (hy : y=cum (u-liftL B.b g)) (hs : liftL B.f y=port D g w) :
    pair (rev (u-liftL B.b e)) (cum (u-liftL B.b e)) +
      pair (rev e) (port D e z) ≤ pair (rev u) y := by
  have h1 := port_test D h hd he hg ha
  have h2 : rev ((u-liftL B.b e)-(u-liftL B.b g))= -((u-liftL B.b e)-(u-liftL B.b g)) := by
    rw [show (u-liftL B.b e)-(u-liftL B.b g)= -liftL B.b (e-g) by rw [map_sub];abel,
      map_neg,lift_rev,ha,map_neg]
  have h3 := cum_test h2
  rw [← hy,map_sub rev,lift_rev,map_sub rev,lift_rev,subL (rev u) _ y,
    subL (rev u) _ y,lift_adj B.rev,lift_adj B.rev,hs] at h3
  rw [map_sub rev,lift_rev]
  linarith only [h1,h3]

end Time

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Time
variable [FiniteDimensional ℝ E]
variable [FiniteDimensional ℝ H]
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

def unitF (C : Link E H) : Link E H where
  f := √(1/2:ℝ) • C.f
  b := √(1/2:ℝ) • C.b
  adj x y := by
    rw [LinearMap.smul_apply,LinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,C.adj]

lemma unit_norm {C : Link E H} (hc : ∀ z, ⟪C.f z,C.f z⟫ ≤ 2*⟪z,z⟫) (x : H) :
    ⟪(unitF C).b x,(unitF C).b x⟫ ≤ ⟪x,x⟫ := by
  let D := unitF C
  have hd (z : E) : ⟪D.f z,D.f z⟫ ≤ ⟪z,z⟫ := by
    rw [show D.f z = √(1/2:ℝ) • C.f z from rfl,real_inner_smul_left,real_inner_smul_right,
      ← mul_assoc,← sq,Real.sq_sqrt (by norm_num)]
    linarith only [hc z]
  change ⟪D.b x,D.b x⟫ ≤ _
  have h : 0 ≤ ⟪x-D.f (D.b x),x-D.f (D.b x)⟫ := real_inner_self_nonneg
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm x (D.f (D.b x)),
    ← D.rev x] at h
  linarith only [h,hd (D.b x)]

lemma interface_aux (B : Link Y H) (C : Link E H)
    (y : Track Y) (g : Track H) (w : Track E) (he : g=liftL B.f y-liftL C.f w) :
    liftL B.f y=port (unitF C) g ((-√(1/2:ℝ)) • w) := by
  ext t
  rw [port,he,ContinuousMap.sub_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
    lift_at,lift_at,lift_at,ContinuousMap.smul_apply]
  simp only [unitF,LinearMap.smul_apply,map_smul,smul_smul]
  rw [neg_mul,← sq,Real.sq_sqrt (by norm_num)]
  module

lemma interface {R : Flow E} (h : Stack 2 R) (B : Link Y H) (C : Link E H)
    {u y : Track Y} (hy : chain B C R u y) :
    ∃ (g : Track H) (w : Track E), R (liftL (unitF C).b g) w ∧
      y=cum (u-liftL B.b g) ∧ liftL B.f y=port (unitF C) g w := by
  obtain ⟨h0,z,hz,dy⟩ := hy
  let w : Track E := ⟨z,h.cont hz⟩
  let g := liftL B.f y-liftL C.f w
  refine ⟨g,(-√(1/2:ℝ)) • w,?_,?_,interface_aux B C y g w rfl⟩
  · have h1 : ⇑(liftL (unitF C).b g) = (-√(1/2:ℝ)) • tap C (line B C y z) := by
      funext t
      rw [Pi.smul_apply,tap,neg_smul,smul_neg,neg_neg]
      rfl
    rw [h1]
    exact h.scale hz _
  · have h1 : Der y (u-liftL B.b g) := dy
    rw [cum_of h1,h0,map_zero,sub_zero]

end Time

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Time
variable [FiniteDimensional ℝ E]
variable [FiniteDimensional ℝ H]
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

def test (a l : H) (f : Track H) := flat a+f-combo f+clock (flat l)
lemma test_def (a l : H) (f : Track H) : ⇑(test a l f) = pulse a l f (cum f) := by
  funext t
  simp only [test,combo,clock_at,flat_at,pulse,twist,ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.neg_apply,ContinuousMap.zero_apply]
  module
lemma combo_rev {f : Track H} (h : Centered f) : rev (combo f)= -combo f := by
  rw [combo,map_add,rev_clock,h.1,map_smul,blank h.1 h.2]; module
lemma test_odd (g : Track H) (l : H) :
    rev (test (avg (even g)) l (center g)-g)= -(test (avg (even g)) l (center g)-g) := by
  have hh : test (avg (even g)) l (center g)-g =
      -odd g-combo (center g)+clock (flat l) := by
    rw [test,center_eq]
    have h : even g+odd g=g := even_odd g
    linear_combination (norm := abel) h
  rw [hh,map_add,map_sub,map_neg,odd_rev,combo_rev (center_ok g),rev_clock,rev_flat]
  abel

lemma edge_trial (B : Link Y H) (C : Link E H) {R : Flow E} (h : Stack 2 R)
    (hc : ∀ z, ⟪C.f z,C.f z⟫ ≤ 2*⟪z,z⟫)
    {u y : Track Y} (hy : chain B C R u y) (l : H) :
    ∃ (a : H) (f : Track H), Centered f ∧
      let b := u-liftL B.b (test a l f)
      pair (rev b) (cum b)+pay l a ≤ pair (rev u) y := by
  obtain ⟨g,w,hw,h1,h2⟩ := interface h B C hy
  let D := unitF C
  let e := test (avg (even g)) l (center g)
  obtain ⟨z,hz⟩ := response h (liftL D.b e)
  have hh := second_test D B h (unit_norm hc) (e:=e) (z:=z) (g:=g) (w:=w) hz hw
    (test_odd g l) h1 h2
  refine ⟨avg (even g),center g,center_ok g, (add_le_add le_rfl ?_).trans hh⟩
  have hf := center_ok g
  have hp : Mirror (center g) := fun t => DFunLike.congr_fun hf.1 t
  have hq : Anti (cum (center g)) := fun t => DFunLike.congr_fun (blank hf.1 hf.2) t
  have hz' : R (fun t => D.b (pulse (avg (even g)) l (center g) (cum (center g)) t)) z := by
    rw [← test_def]
    exact hz
  have ht := h.second D (unit_norm hc) (center g).continuous hp hq
    (cum_der _) (cum_0 _) hz'
  rw [← test_def] at ht
  exact ht

end Time

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Time
variable [FiniteDimensional ℝ E]

def combined (w : E) (j z L : Track E) := flat w+(j-z)+(L+combo z)
def val2 (w : E) (j z L : Track E) :=
  ⟪w,w⟫/2-2*pair L (clock (flat w)+cum j)+
    3*pair (cum z) (cum z)+2*pair (cum z) (L+offset j)

lemma form2 (w : E) {j z L : Track E} (hj : Centered j) (hz : Centered z)
    (hL : rev L= -L) :
    pair (rev (combined w j z L)) (cum (combined w j z L))=val2 w j z L := by
  have h1 : Centered (j-z) := by
    unfold Centered
    rw [map_sub,map_sub avg,hj.1,hz.1,hj.2,hz.2,sub_zero]
    exact ⟨rfl,rfl⟩
  have h2 : rev (L+combo z)= -(L+combo z) := by
    rw [map_add,hL,combo_rev hz]; abel
  rw [combined,odd_test h1.1 h1.2 h2,map_sub cum,val2]
  rw [addL,addR,addR,subR,subR,vanishing hz.2,combo_other hz.2,combo_own hz.2,addR,addR,
    symm L (cum z)]
  ring

lemma square (x y : Track E) :
    -pair y y/3 ≤ 3*pair x x+2*pair x y := by
  have h := pos ((3:ℝ) • x+y)
  simp only [addL,addR,mulL,mulR] at h
  rw [symm y x] at h
  linarith only [h]

lemma z_elim (w : E) (j z L : Track E) :
    ⟪w,w⟫/2-2*pair L (clock (flat w)+cum j)
      -pair (L+offset j) (L+offset j)/3 ≤ val2 w j z L := by
  unfold val2
  linarith only [square (cum z) (L+offset j)]

end Time

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Time
variable [FiniteDimensional ℝ E]
variable [FiniteDimensional ℝ H]
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable (N : Net E H)
def resOdd (o : Track H) (x : H) := liftL N.V.D o-(3:ℝ) • clock (flat (N.T x))

lemma res_rev {o : Track H} (x : H) (h : rev o= -o) : rev (resOdd N o x)= -resOdd N o x := by
  rw [resOdd,map_sub,lift_rev,h,map_neg,map_smul,rev_clock,rev_flat]
  module

lemma combo_lift (T : Y →ₗ[ℝ] H) (f : Track Y) :
    liftL T (combo f)=combo (liftL T f) := by
  rw [combo,combo,map_add,lift_clock,map_smul,cum_lift]

lemma row_eq (B : Link H Y) (hT : N.T=B.T) (p x : H) (d o : Track H) (a : Y) (f : Track Y) :
    liftL N.V.D (mainTest p d o)-liftL B.b (test a ((3:ℝ) • B.f x) f)=
    combined (N.V.D p-B.b a) (liftL N.V.D d) (liftL B.b f) (resOdd N o x) := by
  simp only [mainTest,test,resOdd,combined,map_sub,map_add,map_smul,combo_lift,lift_flat,
    lift_clock,hT,Link.T,LinearMap.comp_apply]
  abel

lemma pay_eq (B : Link H Y) (hT : N.T=B.T) (p x : H) (a : Y) :
    pay ((3:ℝ) • B.f x) a =
      ⟪x,N.V.D p-(N.V.D p-B.b a)⟫-9/8*⟪x,N.T x⟫ := by
  rw [pay,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,hT,
    B.gram,B.adj x a,sub_sub_cancel]
  ring

def stage (p x w : H) (d o : Track H) :=
  let L := resOdd N o x
  let j := liftL N.V.D d
  ⟪w,w⟫/2-2*pair L (clock (flat w)+cum j) - pair (L+offset j) (L+offset j)/3
    + (⟪x,N.V.D p-w⟫-9/8*⟪x,N.T x⟫)

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
theorem stage_test (B : Link H Y) (C : Link F Y) (hT : N.T=B.T)
    {R : Flow F} (h : Stack 2 R) (hc : ∀ z, ⟪C.f z,C.f z⟫ ≤ 2*⟪z,z⟫)
    (p x : H) {d o y : Track H} (hd : Centered d) (ho : rev o= -o)
    (hy : chain B C R (liftL N.V.D (mainTest p d o)) y) :
    ∃ w : H, stage N p x w d o ≤ pair (rev (liftL N.V.D (mainTest p d o))) y := by
  obtain ⟨a,f,hf,he⟩ := edge_trial B C h hc hy ((3:ℝ) • B.f x)
  let w := N.V.D p-B.b a
  let j := liftL N.V.D d
  let z := liftL B.b f
  let L := resOdd N o x
  have hj := centered_lift N.V.D hd
  have hz := centered_lift B.b hf
  dsimp only at he
  rw [row_eq N B hT,form2 w hj hz (res_rev N x ho),pay_eq N B hT] at he
  exact ⟨w,(add_le_add (z_elim w j z L) le_rfl).trans he⟩

end Time

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Time
variable [FiniteDimensional ℝ E]
variable [FiniteDimensional ℝ H]
variable (N : Net E H)

lemma w_elim (w g : H) (o : Track H) :
    -⟪g,g⟫/2-2*pair o (clock (flat g))-pair o o/6 ≤
    ⟪w,w⟫/2-⟪g,w⟫-2*pair o (clock (flat w)) := by
  have h := pos (o-(6:ℝ) • clock (flat (w-g)))
  rw [subL,subR,subR,mulL,mulR,mulL,mulR,symm (clock _) o,clock_flat,
    inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm g w,
    map_sub flat,map_sub clock,subR] at h
  linarith only [h]

lemma offset_lift (T : H →ₗ[ℝ] H) (d : Track H) :
    offset (liftL T d) = liftL T (offset d) := by
  rw [offset,offset,cum_lift,map_sub,lift_clock]

lemma residual (x : H) (d o : Track H) :
    let L := resOdd N o x
    let j := liftL N.V.D d
    let Z := clock (flat (N.T x))
    (-pair (o+offset d) (o+offset d)/3+2*pair (liftL N.V.D o+offset j) Z -⟪N.T x,N.T x⟫/4) ≤
    -pair (L+offset j) (L+offset j)/3 := by
  dsimp only [resOdd]
  let Z := clock (flat (N.T x))
  let u := liftL N.V.D o + offset (liftL N.V.D d)
  have h : pair u u ≤ pair (o+offset d) (o+offset d) := by
    dsimp only [u]
    rw [offset_lift,← map_add]
    exact lift_le N.V.norm _
  rw [show liftL N.V.D o-(3:ℝ) • Z+offset (liftL N.V.D d)=u-(3:ℝ) • Z by
    dsimp only [u];abel]
  rw [subL,subR,subR,mulL,mulR,mulL,mulR,symm Z u]
  have ht : pair Z Z=⟪N.T x,N.T x⟫/12 := clock_flat _ _
  change -_ /3+2*pair u Z-_ ≤ _
  linarith only [h,ht]

lemma cancel (v : H) {j : Track H} (h : avg j=0) :
    6*pair (clock (flat v)) (cum j)+2*pair (offset j) (clock (flat v))=0 := by
  have hh := vanishing h v
  rw [combo,addL,mulL] at hh
  rw [offset,subL,symm (clock (flat v)) (cum j)]
  linarith only [hh]

lemma offset_cancel (x : H) {d : Track H} (hd : Centered d) :
    6*pair (clock (flat (N.T x))) (cum (liftL N.V.D d))+
      2*pair (offset (liftL N.V.D d)) (clock (flat (N.T x)))=0 :=
  cancel _ (centered_lift N.V.D hd).2

lemma wM (x w : H) (o : Track H) :
    -⟪x,N.M x⟫ - 2*pair o (clock (flat (N.K x))) - pair o o/6 ≤
      ⟪w,w⟫/2 - ⟪x,w⟫ - 9/8*⟪x,N.T x⟫
      -2*pair (o-(3:ℝ) • clock (flat (N.T x))) (clock (flat w))
      +2*pair o (clock (flat (N.T x))) - ⟪N.T x,N.T x⟫/4 := by
  have h := w_elim w (x-(1/2:ℝ) • N.T x) o
  rw [N.burdenM,burden,N.k]
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    map_sub,map_smul,subL,subR,mulL,mulR,clock_flat] at h ⊢
  rw [real_inner_comm x (N.T x)] at h
  linarith only [h]

lemma vfix {o : Track H} (ho : liftL N.V.D o=o) (x : H) (d : Track H) :
    pair (liftL N.V.D o) (cum (liftL N.V.D d))=pair o (cum d) ∧
    pair (liftL N.V.D o) (clock (flat (N.K x)))=pair o (clock (flat (N.C x))) ∧
    pair (liftL N.V.D o) (liftL N.V.D o)=pair o o := by
  rw [cum_lift,ho,← lift_sym N.V.sym o (cum d),ho]
  refine ⟨rfl,?_,rfl⟩
  rw [show N.C x=N.V.D (N.K x) from rfl,← lift_flat N.V.D,← lift_clock N.V.D,← lift_sym N.V.sym,ho]

end Time

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Time
variable [FiniteDimensional ℝ E]
variable [FiniteDimensional ℝ H]
variable (N : Net E H)

lemma stage_le (p x w : H) {d o : Track H} (hd : Centered d)
    (ho : liftL N.V.D o=o) :
    ⟪x,N.V.D p⟫-⟪x,N.M x⟫-pair (offset d) (offset d)/3-pair o o/2-
      2*pair o (clock (flat (N.C x))+cum d+(1/3:ℝ) • offset d)
       ≤ stage N p x w d o := by
  have h1 := residual N x d o
  have h2 := offset_cancel N x hd
  have h3 := wM N x w (liftL N.V.D o)
  obtain ⟨h4,h5,h6⟩ := vfix N ho x d
  rw [h5,h6] at h3
  dsimp only [stage]
  rw [addR,inner_sub_right,addR,addR,mulR]
  dsimp only at h1
  rw [addL,addR,addR,symm (offset d) o,addL] at h1
  unfold resOdd at h1 ⊢
  rw [subL (liftL N.V.D o) _ (cum _),mulL,h4]
  linarith only [h1,h2,h3]

def diff (p x : H) := N.G p-N.C x
def aim (D : H) (d : Track H) :=
  clock (flat D)+liftL N.G (cum d)-cum d-(1/3:ℝ) • offset d
def cost (D : H) (d : Track H) :=
  pair d d+pair (offset d) (offset d)/3+2*pair (aim N D d) (aim N D d)

lemma odd_min (p x : H) (d o : Track H) :
    -2*pair (aim N (diff N p x) d) (aim N (diff N p x) d) ≤
    pair o o/2 + 2*pair o (clock (flat (N.G p))+liftL N.G (cum d)) -
      2*pair o (clock (flat (N.C x))+cum d+(1/3:ℝ) • offset d) := by
  let v := aim N (diff N p x) d
  have h := pos (o+(2:ℝ) • v)
  rw [addL,addR,addR,mulL,mulL,mulR,mulR,symm v o] at h
  have he : v=clock (flat (N.G p))+liftL N.G (cum d) -
      (clock (flat (N.C x))+cum d+(1/3:ℝ) • offset d) := by
    unfold v aim diff
    rw [map_sub flat,map_sub clock]
    abel
  change -2*pair v v ≤ _
  rw [add_sub_assoc,← mul_sub,← subR,← he] -- group the linear terms
  linarith only [h]

lemma trial_bound (p x : H) {d o y : Track H} (hd : Centered d) (ho : rev o= -o)
    (hv : liftL N.V.D o=o)
    (h : ∃ w : H, stage N p x w d o ≤ pair (rev (liftL N.V.D (mainTest p d o))) y) :
    quad N (mainTest p d o) y ≤
       ⟪N.U p,N.U p⟫/2+⟪p,p⟫-⟪x,N.V.D p⟫+⟪x,N.M x⟫+cost N (diff N p x) d := by
  obtain ⟨w,hw⟩ := h
  rw [main_quad N p hd ho,cost]
  linarith only [hw,stage_le N p x w hd hv,odd_min N p x d o]

end Time

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Time
variable [FiniteDimensional ℝ E]
variable [FiniteDimensional ℝ H]
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable (N : Net E H)
theorem variational (B : Link H Y) (C : Link F Y) (hT : N.T=B.T)
    {R : Flow F} (h : Stack 2 R) (hc : ∀ z, ⟪C.f z,C.f z⟫ ≤ 2*⟪z,z⟫)
    {X : E} {r y : Track H}
    (hr : chain B C R (liftL N.V.D r) y)
    (ht : ray N r y=flat (N.S X)) (hv : liftL N.V.D r=r)
    (p x : H) {d : Track H} (hd : Centered d) :
    2*⟪N.U p,X⟫-⟪N.U p,N.U p⟫/2-⟪p,p⟫+⟪x,N.V.D p⟫-⟪x,N.M x⟫-
       cost N (diff N p x) d ≤ ⟪N.U (avg r),X⟫ := by
  let o := odd r
  have ho := odd_rev r
  have hv' : liftL N.V.D o=o := by
    unfold o odd
    rw [map_smul,map_sub,← lift_rev,hv]
  have h1 : Stack 1 (chain B C R) :=
    Stack.grow B C (by norm_num at hc ⊢; exact hc) h
  obtain ⟨z,hz⟩ := response h1 (liftL N.V.D (mainTest p d o))
  have hh := first_test N h1 (a:=mainTest p d o) (r:=r) (y:=y) (z:=z)
    hr hz ht (even_change p hd r)
  rw [main_avg p hd ho] at hh
  have hj := trial_bound N p x hd ho hv' (y:=z)
    (stage_test N B C hT h hc p x hd ho (y:=z) hz)
  linarith only [hh,hj]

end Time

end
end RPCD

/-! ## Spectral optimization of the time-dependent trial -/

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Time
variable [FiniteDimensional ℝ E]
variable [FiniteDimensional ℝ H]
variable (N : Net E H)

def price (D : H) (d : Track H) :=
  let Z := cum d
  let Y := liftL N.G Z
  ⟪D,D⟫/6+41/36*pair d d +
    2*(pair Y Y-pair Z Y+5/9*pair Z Z)+4*pair (clock (flat D)) Y

lemma cost_le (D : H) {d : Track H} (hd : Centered d) : cost N D d ≤ price N D d := by
  let X := clock (flat D)
  let Y := liftL N.G (cum d)
  have h0 := vanishing hd.2 D
  rw [combo,addL,mulL] at h0
  have h1 := half_self hd.2
  have h2 := half_sym hd.2 N.gs
  have h3 := clock_flat D D
  have h4 := clock_le d
  simp only [cost,price,aim,offset,subL,subR,addL,addR,mulL,mulR]
  linarith only [h0,h1,h2,h3,h4,symm X Y,symm X (cum d),symm X (clock d),
    symm Y (clock d),symm Y (cum d),symm (cum d) (clock d)]

end Time

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Time
variable [FiniteDimensional ℝ E]
variable [FiniteDimensional ℝ H]
variable (N : Net E H)

variable {ι : Type} [Fintype ι]

def readB (b : OrthonormalBasis ι ℝ H) (i : ι) := liftL (innerₗ H (b i))
lemma read_at (b : OrthonormalBasis ι ℝ H) (i : ι) (f : Track H) (t : ℝ) :
    readB b i f t=coor b (f t) i := rfl

lemma read_pair (b : OrthonormalBasis ι ℝ H) (f g : Track H) :
    ∑ i, pair (readB b i f) (readB b i g) = pair f g := by
  unfold pair
  rw [← intervalIntegral.integral_finsetSum (f:=fun i t => ⟪readB b i f t, readB b i g t⟫)
    (fun i _ => (con _ _).intervalIntegrable _ _)]
  simp only [Real.inner_apply,read_at,parsev]

lemma syn_modes (b : OrthonormalBasis ι ℝ H) (d : ι → Track ℝ)
    (h : ∀ i, Centered (d i)) :
    ∃ y : Track H, Centered y ∧ ∀ i, readB b i y=d i := by
  have he : Continuous (fun t => syn b (fun i => d i t)) := by
    unfold syn
    fun_prop
  let y : Track H := ⟨_,he⟩
  have hr (i : ι) : readB b i y=d i := by
    ext t
    exact co_syn b (fun j => d j t) i
  refine ⟨y,⟨?_,?_⟩,hr⟩
  · ext t
    change syn b (fun i => d i (1-t))=syn b (fun i => d i t)
    exact congrArg (syn b) (funext fun i => DFunLike.congr_fun (h i).1 t)
  · apply (inner_self_eq_zero (𝕜:=ℝ)).mp
    rw [← parsev_sq b]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : coor b (avg y) i=avg (readB b i y) :=
      (avg_lift (innerₗ H (b i)) y).symm
    rw [h1,hr,(h i).2];norm_num

def mode_cost (h D : ℝ) (d : Track ℝ) :=
  D^2/6+41/36*pair d d+2*(h^2-h+5/9)*pair (cum d) (cum d)+
    4*h*D*pair (clock (flat (1:ℝ))) (cum d)

lemma price_sum (M : Modes N.G ι) (D : H) (d : Track H) :
    ∑ i, mode_cost (M.l i) (coor M.b D i) (readB M.b i d) = price N D d := by
  have h1 (i : ι) : readB M.b i (liftL N.G (cum d))= M.l i • cum (readB M.b i d) := by
    rw [readB,cum_lift]
    ext t
    exact M.dia (cum d t) i
  have h2 (i : ι) : readB M.b i (clock (flat D)) =
      coor M.b D i • clock (flat (1:ℝ)) := by
    ext t
    rw [read_at,clock_at,coor,real_inner_smul_right,flat_at,
      ContinuousMap.smul_apply,clock_at,flat_at,smul_eq_mul,smul_eq_mul,coor]
    ring
  have h3 (i : ι) : readB M.b i (cum d)=cum (readB M.b i d) :=
    (cum_lift (innerₗ H (M.b i)) d).symm
  dsimp only [price]
  rw [← parsev_sq M.b D,← read_pair M.b d,← read_pair M.b (liftL N.G (cum d)),
    ← read_pair M.b (cum d),← read_pair M.b (cum d),← read_pair M.b (clock (flat D))]
  simp only [Finset.sum_div, Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mode_cost,h1,h2,h3,mulL,mulR,mulR,mulL]
  ring

end Time

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Time

def wave (n : ℕ) : Track ℝ := ⟨fun t => (2*t + (-1))^n, by fun_prop⟩
lemma wave_at (n : ℕ) (t : ℝ) : wave n t=(2*t+(-1))^n := rfl

lemma wave_mean {n : ℕ} (h : Even n) : avg (wave n)=1/((n:ℝ)+1) := by
  rw [avg_eq]
  have he := intervalIntegral.integral_comp_mul_add (a:=(0:ℝ)) (b:=1)
    (fun x : ℝ => x^n) (by norm_num : (2:ℝ)≠0) (-1)
  simp only [wave_at]
  rw [he,integral_pow,smul_eq_mul]
  norm_num [pow_succ,h.neg_one_pow]
  ring

lemma wave_pair {m n : ℕ} (h : Even (m+n)) : pair (wave m) (wave n) =
    1/((m:ℝ)+n+1) := by
  have he := wave_mean h
  rw [avg_eq,Nat.cast_add] at he
  rw [← he]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [Real.inner_apply,wave_at,pow_add]

lemma wave_rev {n : ℕ} (h : Even n) : rev (wave n)=wave n := by
  ext t
  rw [rev_at,wave_at,wave_at,show 2*(1-t)+(-1) = -(2*t+(-1)) by ring,h.neg_pow]

lemma wave_int {n : ℕ} (h : Even n) :
    cum (((n:ℝ)+1) • wave n)=(1/2:ℝ) • (wave (n+1)+wave 0) := by
  let g : Track ℝ := (1/2:ℝ) • (wave (n+1)+wave 0)
  have h0 : g 0=0 := by
    simp only [g,ContinuousMap.smul_apply,ContinuousMap.add_apply,wave_at,mul_zero,zero_add,
      h.add_one.neg_one_pow,pow_zero,neg_add_cancel,smul_zero]
  have h1 : Der g (((n:ℝ)+1) • wave n) := by
    intro t
    have d := ((((hasDerivAt_id' t).const_mul 2).add_const (-1)).pow (n+1)).add_const 1
    have e := d.const_smul (1/2:ℝ)
    convert e using 1
    · ext t
      simp [g,wave_at];ring
    simp only [ContinuousMap.smul_apply,wave_at,smul_eq_mul,Nat.cast_add,Nat.cast_one,
      Nat.add_sub_cancel]
    ring
  rw [cum_of h1,h0,map_zero,sub_zero]

end Time

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Time

def pulseD (n : ℕ) := wave 0 - ((n:ℝ)+1) • wave n

lemma pulseD_ok {n : ℕ} (h : Even n) : Centered (pulseD n) := by
  constructor
  · rw [pulseD,map_sub,map_smul,wave_rev h,wave_rev Even.zero]
  rw [pulseD,map_sub,map_smul,wave_mean h,wave_mean Even.zero,smul_eq_mul,
    mul_div_cancel₀ _ (by positivity)]
  norm_num

lemma pulseD_int {n : ℕ} (h : Even n) :
    cum (pulseD n)=(1/2:ℝ) • (wave 1-wave (n+1)) := by
  have h0 : cum (wave 0)=(1/2:ℝ) • (wave 1+wave 0) := by
    simpa only [Nat.cast_zero,zero_add,one_smul] using wave_int Even.zero
  rw [pulseD,map_sub,h0,wave_int h]
  module

lemma base_clock : clock (flat (1:ℝ))=(1/2:ℝ) • wave 1 := by
  ext t
  rw [clock_at,flat_at,ContinuousMap.smul_apply,wave_at,smul_eq_mul,smul_eq_mul,pow_one,tau]
  ring

def normD (m : ℝ) := (m-1)^2/(2*m-1)
def normJ (m : ℝ) := (m-1)^2/(6*(m+2)*(2*m+1))
def momJ (m : ℝ) := (m-1)/(12*(m+2))

lemma wavesD {n : ℕ} (h : Even n) :
    pair (pulseD n) (pulseD n) = normD ((n:ℝ)+1) := by
  rw [pulseD,subL,subR,subR,mulL,mulR,mulL,mulR,wave_pair (Even.zero.add Even.zero),
    wave_pair (Even.zero.add h),wave_pair (h.add Even.zero),wave_pair (h.add h)]
  simp only [normD,Nat.cast_zero,zero_add,add_zero]
  rw [show 2*((n:ℝ)+1)-1=n+n+1 by ring]
  field_simp
  ring

lemma wavesJ {n : ℕ} (h : Even n) :
    pair (cum (pulseD n)) (cum (pulseD n)) = normJ ((n:ℝ)+1) := by
  rw [pulseD_int h,mulL,mulR,subL,subR,subR,wave_pair (odd_one.add_odd odd_one),
    wave_pair (odd_one.add_odd h.add_one),wave_pair (h.add_one.add_odd odd_one),
    wave_pair (h.add_one.add_odd h.add_one)]
  simp only [normJ,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

lemma wavesT {n : ℕ} (h : Even n) :
    pair (clock (flat (1:ℝ))) (cum (pulseD n)) = momJ ((n:ℝ)+1) := by
  rw [base_clock,pulseD_int h,mulL,mulR,subR,wave_pair (odd_one.add_odd odd_one),
    wave_pair (odd_one.add_odd h.add_one)]
  simp only [momJ,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

end Time

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Time

def freq (h : ℝ) := h^2-h+5/9
def energy (m h : ℝ) := 41/36*normD m+2*freq h*normJ m
def den (m h : ℝ) :=
  41*(m+2)^2/(2*m-1)+12*freq h*(m+2)/(2*m+1)
def tune (m h D : ℝ) := -2*h*D*momJ m/energy m h

lemma tune_value {m : ℝ} (hm : 1 < m) (h D : ℝ) :
    D^2/6 + energy m h*tune m h D^2 + 4*h*D*momJ m*tune m h D =
    (1/6-h^2/den m h)*D^2 := by
  have h1 : 0 < 2*m-1 := by linarith
  have h2 : 0 < m := by linarith
  have h3 : 0 < freq h := by unfold freq; nlinarith [sq_nonneg (h-1/2)]
  have h4 : 0 < den m h := by unfold den; positivity
  have h5 : 0 < momJ m := by unfold momJ; have := sub_pos.mpr hm; positivity
  have h6 : energy m h=4*(momJ m)^2*den m h := by
    unfold energy normD normJ momJ den
    field_simp
    ring
  unfold tune
  rw [h6]
  field_simp
  ring

lemma tuned {n : ℕ} (hp : Even n) (hn : 0<n) (h D : ℝ) :
    ∃ d : Track ℝ, Centered d ∧ mode_cost h D d = (1/6-h^2/den ((n:ℝ)+1) h)*D^2 := by
  let m := (n:ℝ)+1
  have hm : 1 < m := by unfold m; exact lt_add_of_pos_left _ (by positivity)
  let b := tune m h D
  refine ⟨b • pulseD n,⟨?_,?_⟩,?_⟩
  · rw [map_smul,(pulseD_ok hp).1]
  · rw [map_smul,(pulseD_ok hp).2,smul_zero]
  rw [mode_cost,map_smul,mulL,mulR,mulL,mulR,mulR,wavesD hp,wavesJ hp,wavesT hp,
    ← tune_value hm]
  unfold energy freq
  dsimp only [b,m]
  ring

end Time

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Time

def pol (m h : ℝ) := 6*(4+21/20*h)*h^2*(2*m-1)*(2*m+1)-
  (21/20*h-2)*(41*(m+2)^2*(2*m+1)+12*freq h*(m+2)*(2*m-1))

lemma pol_small {h : ℝ} (hh : h ≤ 4) : 0 ≤ pol 3 h := by
  let x := 4-h
  have he : pol 3 h=189*x^3/2+621*x^2-4781*x/4+10441/3 := by
    unfold x pol freq;ring
  rw [he]
  have hx : 0 ≤ x := sub_nonneg.mpr hh
  nlinarith [pow_nonneg hx 3,sq_nonneg (x-1)]

lemma pol_big {h m : ℝ} (hh : 4 ≤ h) (hm : h/2+1 ≤ m) (hm' : m ≤ h/2+3) :
    0 ≤ pol m h := by
  let x := h-4
  let y := (m-h/2-1)/2
  have hx : 0 ≤ x := sub_nonneg.mpr hh
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hz : y ≤ 1 := by dsimp [y]; linarith
  have h1 : y^2 ≤ y := by nlinarith
  have h2 : y^3 ≤ y := by nlinarith [mul_le_mul_of_nonneg_left h1 hy]
  have ha : 0 ≤ -3444*y^3/5-2827*y^2/5+48152*y/15+54873/20 := by linarith
  have hb : 0 ≤ -7216*y^3/5+3028*y^2/15+30968*y/5+10441/3 := by linarith [sq_nonneg y]
  have he : pol m h = 1011/80*x^4+(2673*y/20+20077/80)*x^3+
      (801*y^2/5+13307*y/10+16931/12)*x^2+
      (-3444*y^3/5-2827*y^2/5+48152*y/15+54873/20)*x+
      (-7216*y^3/5+3028*y^2/15+30968*y/5+10441/3) := by
    unfold pol freq x y;ring
  rw [he]
  positivity

lemma exists_pol {h : ℝ} (hh : 0 ≤ h) : ∃ n : ℕ, Even n ∧ 0<n ∧ 0 ≤ pol ((n:ℝ)+1) h := by
  rcases le_total h 4 with ht|ht
  · exact ⟨2,by decide,by decide,by norm_num;exact pol_small ht⟩
  let k := ⌊h/4⌋₊
  have h1 : (k:ℝ) ≤ h/4 := Nat.floor_le (by positivity)
  have h2 : h/4 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨2*(k+1),even_two_mul _,by omega,?_⟩
  push_cast
  exact pol_big ht (by linarith) (by linarith)

lemma poly_bound {m h : ℝ} (hm : 1 < m) (hh : 0 ≤ h) (he : 0 ≤ pol m h) :
    1/6-h^2/den m h ≤ 1/(4+21/20*h) := by
  have h1 : 0 < 2*m-1 := by linarith
  have h2 : 0 < m := by linarith
  have h3 : 0 < freq h := by unfold freq; nlinarith [sq_nonneg (h-1/2)]
  have h4 : 0 < den m h := by unfold den; positivity
  have ht : 0 ≤ 6*(4+21/20*h)*h^2-(21/20*h-2)*den m h := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < (2*m-1)*(2*m+1) by positivity)
    suffices (6*(4+21/20*h)*h^2-(21/20*h-2)*den m h)*((2*m-1)*(2*m+1)) =
        pol m h by rw [this]; exact he
    unfold den pol
    field_simp
  field_simp
  linarith only [ht]

lemma mode_le {h c : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ c) (hb : c ≤ 21/20) (D : ℝ) :
    ∃ d : Track ℝ, Centered d ∧ mode_cost h D d ≤ D^2/(4+c*h) := by
  obtain ⟨n,hn,hp,he⟩ := exists_pol hh
  obtain ⟨d,hd,hv⟩ := tuned hn hp h D
  refine ⟨d,hd,?_⟩
  rw [hv,div_eq_inv_mul (D^2)]
  have hm : (1:ℝ)<(n:ℝ)+1 := by simp [hp]
  have hw := poly_bound hm hh he
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← one_div]
  exact hw.trans (one_div_le_one_div_of_le (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb hh)))

end Time

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Time
variable [FiniteDimensional ℝ E]
variable [FiniteDimensional ℝ H]
variable (N : Net E H)

lemma split_c (c : ℝ) (z : H) {ι : Type} [Fintype ι] (M : Modes N.G ι) :
    ∑ i, coor M.b ((4:ℝ) • z+c • N.G z) i ^ 2 / (4+c*M.l i) =
      4*⟪z,z⟫+c*⟪N.U z,N.U z⟫ := by
  rw [← N.gram,← parsev_sq M.b z,← parsev M.b z,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h1 : coor M.b ((4:ℝ) • z+c • N.G z) i=(4+c*M.l i)*coor M.b z i := by
    have h := M.dia z i
    simp only [coor,inner_add_right,real_inner_smul_right] at h ⊢
    rw [h];ring
  rw [h1,M.dia,mul_pow]
  by_cases h : 4+c*M.l i=0
  · rw [h,div_zero]
    linear_combination -coor M.b z i ^ 2*h
  field_simp

theorem via_time {c : ℝ} (hc : 0 ≤ c) (hb : c ≤ 21/20) {D z : H}
    (he : (4:ℝ) • z+c • N.G z=D) :
    ∃ d : Track H, Centered d ∧ cost N D d ≤ 4*⟪z,z⟫+c*⟪N.U z,N.U z⟫ := by
  let M := spec N.gs
  have hp (i) : 0 ≤ M.l i := by rw [← M.ene,N.gram];exact real_inner_self_nonneg
  choose f hf hq using fun i => mode_le (hp i) hc hb (coor M.b D i)
  obtain ⟨d,hd,hd'⟩ := syn_modes M.b f hf
  refine ⟨d,hd,(cost_le N D hd).trans ?_⟩
  rw [← price_sum N M,← split_c N c z M,he]
  exact Finset.sum_le_sum fun i _ => by rw [hd']; exact hq _

variable {Y F : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem comparison (B : Link H Y) (C : Link F Y) (hT : N.T=B.T)
    {R : Flow F} (h : Stack 2 R) (hc : ∀ z, ⟪C.f z,C.f z⟫ ≤ 2*⟪z,z⟫)
    {X : E} {r y : Track H} (hr : chain B C R (liftL N.V.D r) y)
    (ht : ray N r y=flat (N.S X)) (hv : liftL N.V.D r=r)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 21/20) (hf : Feasible N c) :
    2*c/(2+c)*⟪X,X⟫ ≤ ⟪N.U (avg r),X⟫ := by
  obtain ⟨p,x,z,he,hl⟩ := N.landing hf hc0 X
  obtain ⟨d,hd,hv'⟩ := via_time N hc0 hc1 (D:=diff N p x) he
  apply hl.trans
  apply le_trans _ (variational N B C hT h hc hr ht hv p x hd)
  exact sub_le_sub_left hv' _

end Time

end
end RPCD

/-! ## Interpolation of a uniform average without replacement -/

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [FiniteDimensional ℝ E]
namespace OrderFlow
open Time

open Finset
variable (P : ι → OP E) (X : E)

def partialMean (s : Finset ι) : Track E :=
  s.strongInductionOn (p:=fun _ => Track E) fun t f =>
    flat X + cum (∑ i ∈ t.attach, liftL (-(P i.val).D) (f _ (erase_ssubset i.property)))

def slopeF (s : Finset ι) := ∑ i ∈ s, liftL (-(P i).D) (partialMean P X (s.erase i))
lemma mean_eq (s : Finset ι) :
    partialMean P X s=flat X+cum (slopeF P X s) := by
  conv_lhs => rw [partialMean,strongInductionOn_eq]
  unfold slopeF
  rw [← sum_attach s]
  rfl

lemma start (s : Finset ι) : partialMean P X s 0=X := by
  rw [mean_eq,ContinuousMap.add_apply,cum_0,add_zero,flat_at]

lemma mean_empty : partialMean P X ∅=flat X := by
  rw [mean_eq,slopeF,sum_empty,map_zero,add_zero]

lemma der (s : Finset ι) : Der (partialMean P X s) (slopeF P X s) := by
  rw [mean_eq]
  simpa only [zero_add] using (Der.flat' X).add' (Der.of_cum (slopeF P X s))

lemma slope_at (s : Finset ι) (t : ℝ) :
    slopeF P X s t=∑ i ∈ s, -(P i).D (partialMean P X (s.erase i) t) := by
  simp only [slopeF,ContinuousMap.sum_apply,lift_at,LinearMap.neg_apply]

lemma der_sum {s : Finset ι} {f g : ι → Track E}
    (h : ∀ i ∈ s, Der (f i) (g i)) : Der (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro t
  rw [ContinuousMap.sum_apply]
  convert HasDerivAt.fun_sum (u:=s) (A:=fun i => ⇑(f i)) (A':=fun i => g i t)
    (fun i hi => h i hi t) using 1
  funext u
  rw [ContinuousMap.sum_apply]

def sec (s : Finset ι) := ∑ i ∈ s, liftL (-(P i).D) (slopeF P X (s.erase i))

lemma d2 (s : Finset ι) : Der (slopeF P X s) (sec P X s) :=
  der_sum fun i _ => (der P X (s.erase i)).lift _

lemma sum_flip (s : Finset ι) (g : ι → ι → E) :
    ∑ i ∈ s, ∑ j ∈ s.erase i, g i j =
      ∑ j ∈ s, ∑ i ∈ s.erase j, g i j := by
  have h1 : (∑ i ∈ s, ∑ j ∈ s.erase i, g i j) =
      ∑ i ∈ s, ((∑ j ∈ s,g i j)-g i i) :=
    sum_congr rfl fun i hi => sum_erase_eq_sub hi
  have h2 : (∑ j ∈ s, ∑ i ∈ s.erase j, g i j) =
      ∑ j ∈ s, ((∑ i ∈ s,g i j)-g j j) :=
    sum_congr rfl fun j hj => sum_erase_eq_sub hj
  rw [h1,h2,sum_sub_distrib,sum_sub_distrib,sum_comm]

lemma flip_der (s : Finset ι) (t : ℝ) :
    ∑ i ∈ s, slopeF P X (s.erase i) t=
    ∑ j ∈ s, -(P j).D (∑ i ∈ s.erase j, partialMean P X ((s.erase j).erase i) t) := by
  simp only [slope_at,map_sum,← sum_neg_distrib]
  rw [sum_flip]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [erase_right_comm]

def rhs (s : Finset ι) (t : ℝ) :=
  (∑ i ∈ s, partialMean P X (s.erase i) t)+t • slopeF P X s t

lemma rhs_der (s : Finset ι) (t : ℝ) : HasDerivAt (rhs P X s)
    ((∑ i ∈ s, slopeF P X (s.erase i) t)+(t • sec P X s t + slopeF P X s t)) t := by
  have hd := (hasDerivAt_id' t).smul (d2 P X s t)
  rw [one_smul] at hd
  exact (HasDerivAt.fun_sum (u:=s) (A:=fun i => ⇑(partialMean P X (s.erase i)))
    (A':=fun i => slopeF P X (s.erase i) t) (fun i _ => der P X _ t)).add hd

end OrderFlow

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [FiniteDimensional ℝ E]
namespace OrderFlow
open Time

open Finset
variable (P : ι → OP E) (X : E)

lemma count_eq (s : Finset ι) (t : ℝ) :
    rhs P X s t=(s.card:ℝ) • partialMean P X s t := by
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    have hd (u : ℝ) : HasDerivAt (fun v => rhs P X s v-(s.card:ℝ) • partialMean P X s v) 0 u := by
      have hh : (∑ i ∈ s, slopeF P X (s.erase i) u)+u • sec P X s u=
          ((s.card:ℝ)-1) • slopeF P X s u := by
        rw [flip_der,sec,ContinuousMap.sum_apply,slope_at P X s,smul_sum,smul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro j hj
        have hei := ih _ (erase_ssubset hj) u
        have hp : 1 ≤ s.card := card_pos.mpr ⟨j,hj⟩
        rw [card_erase_of_mem hj, Nat.cast_sub hp,Nat.cast_one] at hei
        rw [lift_at,LinearMap.neg_apply,smul_neg,smul_neg,← map_smul (P j).D,← map_smul (P j).D,← neg_add,← map_add,← hei]
        rfl
      have h := (rhs_der P X s u).sub ((der P X s u).const_smul (s.card:ℝ))
      rw [← add_assoc,hh,sub_smul,one_smul,sub_add_cancel,sub_self] at h
      exact h
    have h := is_const_of_deriv_eq_zero (f:=fun v => rhs P X s v-(s.card:ℝ) • partialMean P X s v)
      (fun v => (hd v).differentiableAt) (fun v => (hd v).deriv) t 0
    apply sub_eq_zero.mp
    rw [h]
    simp [rhs,start,Nat.cast_smul_eq_nsmul]

def step (i : ι) := LinearMap.id (R:=ℝ) (M:=E) - (P i).D

lemma last (s : Finset ι) : (s.card:ℝ) • partialMean P X s 1=
    ∑ i ∈ s, step P i (partialMean P X (s.erase i) 1) := by
  rw [← count_eq,rhs,one_smul,slope_at,← sum_add_distrib]
  simp only [step,LinearMap.add_apply,LinearMap.neg_apply,LinearMap.id_apply,sub_eq_add_neg]

end OrderFlow

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [FiniteDimensional ℝ E]
namespace OrderFlow
open Time

open Finset
variable (P : ι → OP E) (X : E)

lemma kept {s : Finset ι} {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (π : Equiv.Perm ι) :
    s.map (π * Equiv.swap i j).toEmbedding=s.map π.toEmbedding := by
  ext z
  rw [mem_map_equiv,mem_map_equiv]
  change (Equiv.swap i j).symm (π.symm z) ∈ s ↔ _
  rw [Equiv.symm_swap]
  by_cases hz : π.symm z=i
  · rw [hz,Equiv.swap_apply_left]; exact iff_of_true hj hi
  by_cases hz' : π.symm z=j
  · rw [hz',Equiv.swap_apply_right]; exact iff_of_true hi hj
  rw [Equiv.swap_apply_of_ne_of_ne hz hz']

def action (s : Finset ι) (W : Equiv.Perm ι → E →ₗ[ℝ] E) (i : ι) (π : Equiv.Perm ι) :=
  W π (step P (π i) (partialMean P X ((s.map π.toEmbedding).erase (π i)) 1))

def Stable (s : Finset ι) (W : Equiv.Perm ι → E →ₗ[ℝ] E) : Prop :=
  ∀ (π : Equiv.Perm ι) i j, i ∈ s → j ∈ s → W (π * Equiv.swap i j)=W π

lemma same_vote {s : Finset ι} {W : Equiv.Perm ι → E →ₗ[ℝ] E} (hw : Stable s W) {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) :
    ∑ π, action P X s W i π = ∑ π, action P X s W j π := by
  rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (action P X s W i)]
  apply sum_congr rfl
  intro π _
  change action P X s W i (π * Equiv.swap i j) = _
  unfold action
  rw [hw π i j hi hj,kept hi hj,Equiv.Perm.mul_apply,Equiv.swap_apply_left]

lemma vote_last {s : Finset ι} {W : Equiv.Perm ι → E →ₗ[ℝ] E} (hw : Stable s W)
    {i : ι} (hi : i ∈ s) :
    ∑ π, W π (partialMean P X (s.map π.toEmbedding) 1)=∑ π, action P X s W i π := by
  have h0 : (s.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨i,hi⟩).ne'
  apply smul_right_injective E h0
  dsimp only
  calc
    _ = ∑ π, ∑ j ∈ s, action P X s W j π := by
      rw [smul_sum]
      apply sum_congr rfl
      intro π _
      rw [← map_smul (W π),← card_map π.toEmbedding,last,map_sum,sum_map]
      rfl
    _ = _ := by
      rw [sum_comm]
      trans ∑ _j ∈ s, ∑ π, action P X s W i π
      · exact sum_congr rfl fun j hj => same_vote P X hw hj hi
      rw [sum_const,Nat.cast_smul_eq_nsmul]

end OrderFlow

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [FiniteDimensional ℝ E]
namespace OrderFlow
open Time

open Finset
variable (P : ι → OP E) (X : E)

def lap (L : List ι) (π : Equiv.Perm ι) : E →ₗ[ℝ] E :=
  L.foldr (fun i A => (step P (π i)).comp A) LinearMap.id

lemma cons (i : ι) (L : List ι) (π : Equiv.Perm ι) :
    lap P (i::L) π X=step P (π i) (lap P L π X) := rfl

lemma symmetrize (L : List ι) (hl : L.Nodup)
    {W : Equiv.Perm ι → E →ₗ[ℝ] E} (hw : Stable L.toFinset W) :
    ∑ π, W π (partialMean P X (L.toFinset.map π.toEmbedding) 1)=
      ∑ π, W π (lap P L π X) := by
  induction L generalizing W with
  | nil => simp [lap,mean_empty,flat_at]
  | cons i L ih =>
    rw [List.nodup_cons] at hl
    have hi : i ∈ (i::L).toFinset := by simp
    rw [vote_last P X hw hi]
    let T (π : Equiv.Perm ι) := (W π).comp (step P (π i))
    have hs : Stable L.toFinset T := by
      intro π j k hj hk
      have hj' : i ≠ j := fun e => hl.1 (e.symm ▸ List.mem_toFinset.mp hj)
      have hk' : i ≠ k := fun e => hl.1 (e.symm ▸ List.mem_toFinset.mp hk)
      unfold T
      rw [hw π j k (by rw [List.toFinset_cons]; exact mem_insert_of_mem hj)
        (by rw [List.toFinset_cons];exact mem_insert_of_mem hk),Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne hj' hk']
    refine Eq.trans ?_ (ih hl.2 hs)
    apply sum_congr rfl
    intro π _
    have h0 : i ∉ L.toFinset := by simpa using hl.1
    unfold action
    rw [List.toFinset_cons]
    have he := map_erase π.toEmbedding (insert i L.toFinset) i
    rw [erase_insert h0] at he
    simp only [Equiv.toEmbedding_apply] at he
    rw [← he]
    rfl

lemma mean_full (L : List ι) (hl : L.Nodup) (ha : L.toFinset=univ) :
    partialMean P X univ 1=(Fintype.card (Equiv.Perm ι):ℝ)⁻¹ • ∑ π, lap P L π X := by
  have h := symmetrize P X L hl (W:=fun _ => LinearMap.id) (fun _ _ _ _ _ => rfl)
  simp only [LinearMap.id_apply,ha,map_univ_equiv,sum_const,card_univ] at h
  rw [← h,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀]
  positivity

end OrderFlow

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [FiniteDimensional ℝ E]
namespace OrderFlow
open Time

open Finset
variable (P : ι → OP E) (X : E)

lemma lap_run (L : List ι) (π : Equiv.Perm ι) :
    lap P L π X=L.foldr (fun i z => step P (π i) z) X := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [cons,ih,List.foldr_cons]

lemma lap_fwd (L : List ι) (π : Equiv.Perm ι) :
    lap P L.reverse π X=L.foldl (fun z i => step P (π i) z) X := by
  rw [lap_run,List.foldr_reverse]

lemma lap_adj (L : List ι) (π : Equiv.Perm ι) (Y : E) :
    ⟪lap P L π X,Y⟫=⟪X,lap P L.reverse π Y⟫ := by
  induction L generalizing Y with
  | nil => rfl
  | cons i L ih =>
    have h : (step P (π i)).IsSymmetric := LinearMap.IsSymmetric.id.sub (P (π i)).sym
    rw [cons,h,ih,lap_fwd,lap_fwd,List.foldl_cons]

def Z := (Fintype.card (Equiv.Perm ι):ℝ)⁻¹ • ∑ π, lap P (univ.toList) π

lemma Z_at : Z P X=partialMean P X univ 1 := by
  rw [mean_full P X univ.toList (nodup_toList _) (toList_toFinset _)]
  simp only [Z,LinearMap.smul_apply,LinearMap.sum_apply]

lemma Z_sym : (Z P).IsSymmetric := by
  intro x y
  let L := (univ : Finset ι).toList
  have hd : L.Nodup := nodup_toList _
  have he : L.toFinset=univ := toList_toFinset _
  have hr : L.reverse.toFinset=univ := by simp [he]
  rw [Z_at,Z_at,mean_full P x L hd he,mean_full P y L.reverse (by simpa using hd) hr,
    real_inner_smul_left,real_inner_smul_right,sum_inner,inner_sum]
  congr 1
  exact sum_congr rfl fun π _ => lap_adj P _ _ _ _

end OrderFlow

end
end RPCD

/-! ## Alternating subset sums and the nearest-level coupling -/

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [FiniteDimensional ℝ E]
namespace OrderFlow
open Time

open Finset

def alt (f : Finset ι → E) (s : Finset ι) :=
  ∑ a ∈ s.powerset, ((-1:ℝ)^a.card) • f aᶜ

lemma alt_empty (f : Finset ι → E) : alt f ∅=f univ := by simp [alt]

lemma alt_insert (f : Finset ι → E) {s : Finset ι} {i : ι} (hi : i ∉ s) :
    alt f (insert i s)=alt f s-alt (fun b => f (b.erase i)) s := by
  unfold alt
  rw [sum_powerset_insert hi,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro a ha
  have h : i ∉ a := fun h => hi (mem_powerset.mp ha h)
  rw [card_insert_of_notMem h,pow_succ,mul_neg_one,neg_smul,compl_insert]

lemma alt_const (X : E) {s : Finset ι} (hs : s.Nonempty) :
    alt (fun _ => X) s=0 := by
  obtain ⟨i,hi⟩ := hs
  rw [← insert_erase hi,alt_insert _ (notMem_erase i s),sub_self]

def missing (f : Finset ι → E) (i : ι) (s : Finset ι) :=
  if i ∈ s then f (s.erase i) else 0

lemma alt_skip (f : Finset ι → E) {s : Finset ι} {i : ι} (hi : i ∉ s) :
    alt (missing f i) s=alt f s-alt f (insert i s) := by
  rw [alt_insert f hi,sub_sub_cancel]
  apply sum_congr rfl
  intro a ha
  have h : i ∈ aᶜ := mem_compl.mpr fun h => hi (mem_powerset.mp ha h)
  rw [missing,if_pos h]

lemma alt_missing (f : Finset ι → E) (s : Finset ι) (i : ι) :
    alt (missing f i) s=alt f (s.erase i)-alt f (insert i s) := by
  by_cases hi : i ∈ s
  · have he : alt (missing f i) (insert i (s.erase i))=alt (missing f i) (s.erase i) := by
      rw [alt_insert _ (notMem_erase i s)]
      simp [missing,alt]
    rw [insert_erase hi] at he
    rw [he,alt_skip _ (notMem_erase i s),insert_erase hi,insert_eq_of_mem hi]
  rw [erase_eq_of_notMem hi,alt_skip _ hi]

end OrderFlow

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [FiniteDimensional ℝ E]
namespace OrderFlow
open Time

open Finset
variable (P : ι → OP E) (X : E)

def z (s : Finset ι) (t : ℝ) := -alt (fun a => partialMean P X a t) s

lemma z_empty (t : ℝ) : z P X ∅ t= -partialMean P X univ t := by
  rw [z,alt_empty]

lemma z_zero {s : Finset ι} (h : s.Nonempty) : z P X s 0=0 := by
  simp only [z,start,alt_const _ h,neg_zero]

lemma slope_univ (s : Finset ι) (t : ℝ) :
    slopeF P X s t = ∑ i, -(P i).D (missing (fun a => partialMean P X a t) i s) := by
  rw [slope_at]
  simp only [missing,apply_ite (fun x => _),map_zero,neg_ite,neg_zero,sum_ite_mem,univ_inter]

lemma alt_slope (s : Finset ι) (t : ℝ) :
    -alt (fun a => slopeF P X a t) s =
      ∑ i, (P i).D (z P X (insert i s) t-z P X (s.erase i) t) := by
  unfold z
  conv_lhs => unfold alt
  simp only [slope_univ,smul_sum,smul_neg, sum_neg_distrib,neg_neg,neg_sub_neg]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← alt_missing]
  simp only [alt,map_sum,map_smul]

lemma z_der (s : Finset ι) (t : ℝ) :
    HasDerivAt (z P X s)
      (∑ i, (P i).D (z P X (insert i s) t-z P X (s.erase i) t)) t := by
  rw [← alt_slope]
  exact (HasDerivAt.fun_sum (u:=s.powerset)
    (A:=fun a v => ((-1:ℝ)^a.card) • partialMean P X aᶜ v)
    (A':=fun a => ((-1:ℝ)^a.card) • slopeF P X aᶜ t)
    (fun a _ => (der P X aᶜ t).const_smul _)).neg

end OrderFlow

end
end RPCD

/-! ## Operators on adjacent levels of the subset lattice -/

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [FiniteDimensional ℝ E]
namespace OrderFlow
open Time

open Finset
variable (P : ι → OP E) (k : ℕ)

abbrev Deck (ι E : Type) := Col (Finset ι) E
abbrev Rows (ι E : Type) := Col (Finset ι × ι) E

lemma edge_reindex (f : Finset ι → ι → ℝ) :
    (∑ s : Finset ι, ∑ i, if s.card=k ∧ i ∉ s then f s i else 0)=
     ∑ s : Finset ι, ∑ i, if s.card=k+1 ∧ i ∈ s then f (s.erase i) i else 0 := by
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter,← sum_filter]
  refine sum_bij' (fun s _ => insert i s) (fun s _ => s.erase i) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨_,hc,h⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_univ _, by rw [card_insert_of_notMem h,hc],mem_insert_self ..⟩
  · intro s hs
    obtain ⟨_,hc,h⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_univ _, by rw [card_erase_of_mem h,hc,Nat.add_sub_cancel],notMem_erase i s⟩
  · intro s hs
    exact erase_insert (mem_filter.mp hs).2.2
  · intro s hs
    exact insert_erase (mem_filter.mp hs).2.2
  · intro s hs
    rw [erase_insert (mem_filter.mp hs).2.2]

lemma col_der {J : Type} [Fintype J] {y : ℝ → Col J E} {v : Col J E} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun u => y u i) (v i) t) : HasDerivAt y v t := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J => E))
  have hd : HasDerivAt (fun u => L (y u)) (L v) t := hasDerivAt_pi.mpr h
  exact L.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd

end OrderFlow

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [FiniteDimensional ℝ E]
namespace OrderFlow
open Time

open Finset
variable (P : ι → OP E) (k : ℕ)

def launch (a : Finset ι → ι → Finset ι) : Deck ι E →ₗ[ℝ] Rows ι E where
  toFun x := col fun w =>
    if w.1.card=k ∧ w.2 ∉ w.1 then (P w.2).D (x (a w.1 w.2)) else 0
  map_add' x y := by
    apply PiLp.ext
    rintro ⟨s,i⟩
    simp only [col_at,PiLp.add_apply,map_add]
    split <;> simp
  map_smul' c x := by
    apply PiLp.ext
    rintro ⟨s,i⟩
    simp only [col_at,PiLp.smul_apply,RingHom.id_apply,map_smul]
    split <;> simp

def arrive (a : Finset ι → ι → Finset ι)
    (p : Finset ι → ι → Prop) [DecidableRel' : ∀ s i, Decidable (p s i)] :
    Rows ι E →ₗ[ℝ] Deck ι E where
  toFun x := col fun s => ∑ i, if p s i then (P i).D (x (a s i,i)) else 0
  map_add' x y := by
    apply PiLp.ext
    intro s
    simp only [col_at,PiLp.add_apply,map_add,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> simp
  map_smul' c x := by
    apply PiLp.ext
    intro s
    simp only [col_at,PiLp.smul_apply,RingHom.id_apply,map_smul,smul_sum]
    apply sum_congr rfl
    intro i _
    split <;> simp

lemma launch_pair (a : Finset ι → ι → Finset ι) (x : Deck ι E) (y : Rows ι E) :
    ⟪launch P k a x,y⟫=∑ s : Finset ι, ∑ i, if s.card=k ∧ i ∉ s then
      ⟪x (a s i),(P i).D (y (s,i))⟫ else 0 := by
  rw [col_pair,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro i _
  change ⟪if s.card=k ∧ i ∉ s then (P i).D (x (a s i)) else 0,y (s,i)⟫=_
  split
  · exact (P i).sym _ _
  rw [inner_zero_left]

lemma arrive_pair (a : Finset ι → ι → Finset ι)
    (p : Finset ι → ι → Prop) [DecidableRel' : ∀ s i, Decidable (p s i)]
    (x : Deck ι E) (y : Rows ι E) :
    ⟪x,arrive P a p y⟫=∑ s, ∑ i, if p s i then ⟪x s,(P i).D (y (a s i,i))⟫ else 0 := by
  rw [col_pair]
  apply sum_congr rfl
  intro s _
  change ⟪x s,∑ i, if p s i then (P i).D (y (a s i,i)) else 0⟫=_
  rw [inner_sum]
  apply sum_congr rfl
  intro i _
  split
  · rfl
  rw [inner_zero_right]

end OrderFlow

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [FiniteDimensional ℝ E]
namespace OrderFlow
open Time

open Finset
variable (P : ι → OP E) (k : ℕ)

def lower : Link (Deck ι E) (Rows ι E) where
  f := launch P k (fun s _ => s)
  b := arrive P (fun s _ => s) (fun s i => s.card=k ∧ i ∉ s)
  adj x y := by rw [launch_pair,arrive_pair]

def upper : Link (Deck ι E) (Rows ι E) where
  f := launch P k (fun s i => insert i s)
  b := arrive P (fun s i => s.erase i) (fun s i => s.card=k+1 ∧ i ∈ s)
  adj x y := by
    rw [launch_pair,arrive_pair,edge_reindex k (fun s i => ⟪x (insert i s),(P i).D (y (s,i))⟫)]
    apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro i _
    split
    next h => rw [insert_erase h.2]
    rfl

lemma lower_f (x : Deck ι E) (s : Finset ι) (i : ι) :
    (lower P k).f x (s,i)=if s.card=k ∧ i ∉ s then (P i).D (x s) else 0 := rfl
lemma upper_f (x : Deck ι E) (s : Finset ι) (i : ι) :
    (upper P k).f x (s,i)=if s.card=k ∧ i ∉ s then (P i).D (x (insert i s)) else 0 := rfl
lemma lower_b (y : Rows ι E) (s : Finset ι) :
    (lower P k).b y s=∑ i, if s.card=k ∧ i ∉ s then (P i).D (y (s,i)) else 0 := rfl
lemma upper_b (y : Rows ι E) (s : Finset ι) :
    (upper P k).b y s=∑ i, if s.card=k+1 ∧ i ∈ s then
      (P i).D (y (s.erase i,i)) else 0 := rfl

lemma upper_norm (x : Deck ι E) : ⟪(upper P k).f x,(upper P k).f x⟫ ≤
    (k+1:ℝ)*⟪x,x⟫ := by
  rw [col_pair,col_pair,Fintype.sum_prod_type]
  calc
    _ ≤ ∑ s : Finset ι, ∑ i, if s.card=k ∧ i ∉ s then
          ⟪x (insert i s),x (insert i s)⟫ else 0 := by
      refine sum_le_sum fun s _ => sum_le_sum fun i _ => ?_
      rw [upper_f]
      split
      · exact (P i).norm _
      rw [inner_zero_left]
    _ ≤ _ := by
      rw [edge_reindex k (fun s i => ⟪x (insert i s),x (insert i s)⟫),mul_sum]
      apply sum_le_sum
      intro s _
      by_cases h : s.card=k+1
      · simp only [h,true_and,sum_ite_mem,univ_inter]
        rw [sum_congr (s₂:=s) (g:=fun _ => ⟪x s,x s⟫) rfl
          (by intro i hi; rw [insert_erase hi]),sum_const,nsmul_eq_mul,h,Nat.cast_add,Nat.cast_one]
      simp only [h,false_and,if_false,sum_const_zero]
      exact mul_nonneg (by positivity) real_inner_self_nonneg

end OrderFlow

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [FiniteDimensional ℝ E]
namespace OrderFlow
open Time

open Finset
variable (P : ι → OP E) (k : ℕ)

def loc : Col ι E →ₗ[ℝ] Deck ι E where
  toFun x := col fun s => ∑ i, if s={i} then x i else 0
  map_add' x y := by
    apply PiLp.ext
    intro s
    simp only [col_at,PiLp.add_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> simp
  map_smul' c x := by
    apply PiLp.ext
    intro s
    simp only [col_at,PiLp.smul_apply,RingHom.id_apply,smul_sum]
    apply sum_congr rfl
    intro i _
    split <;> simp

def readOne : Deck ι E →ₗ[ℝ] Col ι E where
  toFun x := col fun i => x {i}
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma loc_at (x : Col ι E) (i : ι) : loc x {i}=x i := by
  change (∑ j, if ({i}:Finset ι)={j} then x j else 0)=x i
  simp

lemma loc_adj (x : Col ι E) (y : Deck ι E) :
    ⟪loc x,y⟫=⟪x,readOne y⟫ := by
  rw [col_pair,col_pair]
  change (∑ s, ⟪∑ i, if s=({i}:Finset ι) then x i else 0,y s⟫)=∑ i, ⟪x i,y {i}⟫
  have he (s : Finset ι) (i : ι) : ⟪if s={i} then x i else 0,y s⟫=if s={i} then ⟪x i,y s⟫ else 0 := by split <;> simp
  simp only [sum_inner,he]
  rw [sum_comm]
  simp

def first : Link (Col ι E) (Rows ι E) where
  f := (lower P 1).f.comp loc
  b := readOne.comp (lower P 1).b
  adj x y := by rw [LinearMap.comp_apply,(lower P 1).adj,loc_adj];rfl

lemma first_T : (systemN P).T=(first P).T := by
  ext x i
  change tail P i (x i)= (lower P 1).b ((lower P 1).f (loc x)) {i}
  rw [tail_apply,lower_b]
  have he : univ.erase i=univ.filter (fun j => j ≠ i) := by ext j;simp
  rw [he,sum_filter]
  apply sum_congr rfl
  intro j _
  simp only [lower_f,card_singleton,true_and,mem_singleton,loc_at]
  split
  · rw [(P j).idem]
  rfl

end OrderFlow

end
end RPCD

/-! ## Realizing the hierarchy for the actual permutation average -/

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [FiniteDimensional ℝ E]
namespace OrderFlow
open Time

open Finset
variable (P : ι → OP E) (X : E)

def tier (k : ℕ) (t : ℝ) : Deck ι E :=
  col fun s => if s.card=k then z P X s t else 0

lemma tier_at {s : Finset ι} {k : ℕ} (hs : s.card=k) (t : ℝ) :
    tier P X k t s=z P X s t := if_pos hs

lemma tier_start (k : ℕ) : tier P X (k+1) 0=0 := by
  apply PiLp.ext
  intro s
  change (if s.card=k+1 then z P X s 0 else 0)=0
  split
  next hs => exact z_zero P X (card_pos.mp (by omega))
  rfl

def wire (k : ℕ) := line (lower P k) (upper P k) (tier P X k) (tier P X (k+1))

lemma wire_at (k : ℕ) (s : Finset ι) (i : ι) (t : ℝ) :
    wire P X k t (s,i)=if s.card=k ∧ i ∉ s then
      (P i).D (z P X s t-z P X (insert i s) t) else 0 := by
  rw [wire,line,PiLp.sub_apply,lower_f,upper_f]
  split
  next h => rw [tier_at P X h.1,tier_at P X (show (insert i s).card=k+1 by
    rw [card_insert_of_notMem h.2,h.1]),map_sub]
  rw [sub_zero]

def feed (k : ℕ) := tap (upper P k) (wire P X k)
def pull (k : ℕ) (t : ℝ) := (lower P k).b (wire P X k t)

lemma feed_at (k : ℕ) (t : ℝ) (s : Finset ι) :
    feed P X k t s = ∑ i, if s.card=k+1 ∧ i ∈ s then
      (P i).D (z P X s t-z P X (s.erase i) t) else 0 := by
  rw [feed,tap,PiLp.neg_apply,upper_b,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  split
  next h =>
    have h1 : (s.erase i).card=k := by rw [card_erase_of_mem h.2,h.1,Nat.add_sub_cancel]
    rw [wire_at,if_pos ⟨h1,notMem_erase i s⟩,insert_erase h.2,(P i).idem,← map_neg,neg_sub]
  rw [neg_zero]

lemma pull_at (k : ℕ) (t : ℝ) (s : Finset ι) :
    pull P X k t s = ∑ i, if s.card=k ∧ i ∉ s then
      (P i).D (z P X s t-z P X (insert i s) t) else 0 := by
  rw [pull,lower_b]
  apply sum_congr rfl
  intro i _
  rw [wire_at]
  split
  · rw [(P i).idem]
  rfl

end OrderFlow

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [FiniteDimensional ℝ E]
namespace OrderFlow
open Time

open Finset
variable (P : ι → OP E) (X : E)

lemma tier_der (k : ℕ) (t : ℝ) : HasDerivAt (tier P X (k+1))
    (feed P X k t-pull P X (k+1) t) t := by
  apply col_der
  intro s
  rw [PiLp.sub_apply,feed_at,pull_at,← sum_sub_distrib]
  change HasDerivAt (fun u => if s.card=k+1 then z P X s u else 0) _ t
  by_cases hs : s.card=k+1
  · simp only [hs,true_and,if_true]
    convert z_der P X s t using 1
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ s
    · rw [if_pos hi,if_neg (not_not.mpr hi),sub_zero,insert_eq_of_mem hi]
    rw [if_neg hi,if_pos hi,zero_sub,← map_neg,neg_sub,erase_eq_of_notMem hi]
  simp only [hs,false_and,if_false,sub_zero,sum_const_zero]
  exact hasDerivAt_const t _

lemma pull_end {k : ℕ} (h : Fintype.card ι ≤ k) (t : ℝ) : pull P X k t=0 := by
  apply PiLp.ext
  intro s
  rw [pull_at,PiLp.zero_apply]
  apply sum_eq_zero
  intro i _
  apply if_neg
  rintro ⟨hs,hi⟩
  have he := card_le_univ (insert i s)
  rw [card_insert_of_notMem hi,hs] at he
  omega

lemma actual (k : ℕ) :
    ∃ R : Flow (Deck ι E), Stack (k+1) R ∧ R (feed P X k) (tier P X (k+1)) := by
  by_cases h : Fintype.card ι ≤ k+1
  · refine ⟨plain,Stack.leaf,tier_start P X k,fun t => ?_⟩
    simpa only [pull_end P X h,sub_zero] using tier_der P X k t
  obtain ⟨R,hR,hr⟩ := actual (k+1)
  exact ⟨_, Stack.grow (lower P (k+1)) (upper P (k+1)) (upper_norm P _) hR,
    tier_start P X k,_,hr,tier_der P X k⟩
termination_by Fintype.card ι - k
decreasing_by omega

end OrderFlow

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [FiniteDimensional ℝ E]
namespace OrderFlow
open Time

open Finset
variable (P : ι → OP E) (X : E)

def singlePath : Track (Col ι E) :=
  ⟨fun t => readOne (tier P X 1 t),continuous_iff_continuousAt.mpr fun t =>
    (lin_der readOne (tier_der P X 0 t)).continuousAt⟩

lemma single_at (t : ℝ) (i : ι) : singlePath P X t i=z P X {i} t :=
  tier_at P X (card_singleton _) t

lemma wire_first :
    line (first P) (upper P 1) (singlePath P X) (tier P X 2)=wire P X 1 := by
  funext t
  unfold wire line
  apply congrArg (fun x => x-(upper P 1).f (tier P X 2 t))
  apply PiLp.ext
  rintro ⟨s,i⟩
  change (lower P 1).f (loc (singlePath P X t)) (s,i) = _
  rw [lower_f,lower_f]
  split
  next h =>
    obtain ⟨j,rfl⟩ := card_eq_one.mp h.1
    rw [loc_at,single_at,tier_at P X (card_singleton _)]
  rfl

def fast := liftL (systemN P).S (partialMean P X univ)+liftL (systemN P).V.D (singlePath P X)

lemma fast_at (t : ℝ) (i : ι) :
    fast P X t i=(P i).D (z P X {i} t-z P X ∅ t) := by
  change (P i).D (partialMean P X univ t)+(P i).D (singlePath P X t i)=_
  rw [single_at,z_empty,sub_neg_eq_add,map_add,add_comm]

lemma carried : liftL (systemN P).V.D (fast P X)=fast P X := by
  apply ContinuousMap.ext
  intro t
  apply PiLp.ext
  intro i
  change (P i).D (fast P X t i)=fast P X t i
  rw [fast_at,(P i).idem]

lemma feed_first (t : ℝ) : readOne (feed P X 0 t)=fast P X t := by
  apply PiLp.ext
  intro i
  change feed P X 0 t {i} = _
  rw [feed_at,fast_at]
  simp

lemma chained :
    ∃ R : Flow (Deck ι E), Stack 2 R ∧
      chain (first P) (upper P 1) R (liftL (systemN P).V.D (fast P X)) (singlePath P X) := by
  obtain ⟨R,hR,hr⟩ := actual P X 1
  rw [carried]
  refine ⟨R,hR,?_,tier P X 2,?_,fun t => ?_⟩
  · change readOne (tier P X 1 0)=0
    rw [tier_start P X 0,map_zero]
  · rw [wire_first]
    exact hr
  · rw [wire_first,← feed_first]
    have h := lin_der readOne (tier_der P X 0 t)
    rw [map_sub] at h
    exact h

end OrderFlow

end
end RPCD

namespace RPCD
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [FiniteDimensional ℝ E]
namespace OrderFlow
open Time

open Finset
variable (P : ι → OP E) (X : E)

lemma fast_reduce (t : ℝ) (i : ι) : fast P X t i=(P i).D (partialMean P X (univ.erase i) t) := by
  rw [fast_at,z,z,show ({i}:Finset ι)=insert i ∅ from rfl,
    alt_insert _ (notMem_empty _),alt_empty,alt_empty]
  congr 1
  abel

lemma recovered : liftL (systemN P).U (fast P X)= -slopeF P X univ := by
  apply ContinuousMap.ext
  intro t
  change ∑ i, (P i).D (fast P X t i)= -(slopeF P X univ t)
  rw [slope_at,sum_neg_distrib,neg_neg]
  apply sum_congr rfl
  intro i _
  rw [fast_reduce,(P i).idem]

lemma primitive : liftL (systemN P).U (cum (fast P X))=flat X-partialMean P X univ := by
  rw [← cum_lift,recovered,map_neg,cum_of (der P X univ),start,neg_sub]

lemma ray_top : ray (systemN P) (fast P X) (singlePath P X)=flat ((systemN P).S X) := by
  have hh : cum (liftL (systemN P).G (fast P X))=liftL (systemN P).S (flat X-partialMean P X univ) := by
    rw [cum_lift,← primitive]
    rfl
  rw [ray,hh,fast,map_sub]
  have h : liftL (systemN P).S (flat X)=flat ((systemN P).S X) := rfl
  rw [h]
  abel

theorem perm_bound {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 21/20)
    (hf : Feasible (systemN P) c) :
    ⟪Z P X,X⟫ ≤ (2-c)/(2+c)*⟪X,X⟫ := by
  obtain ⟨R,hR,hr⟩ := chained P X
  have h := comparison (systemN P) (first P) (upper P 1) (first_T P) hR
    (by intro z; convert upper_norm P 1 z using 2;norm_num) hr (ray_top P X) (carried P X) hc0 hc1 hf
  have he : (systemN P).U (avg (fast P X))=X-Z P X := by
    rw [← cum_1,← lift_at,primitive,ContinuousMap.sub_apply,flat_at,Z_at]
  rw [he,inner_sub_left] at h
  rw [show (2-c)/(2+c)=1-2*c/(2+c) by field_simp;ring]
  linarith

end OrderFlow

end
end RPCD

/-! ## Comparison with the requested contraction factor -/

namespace RPCD
noncomputable section

variable {r s u : ℝ}

def barrier (r u : ℝ) :=
  2/r*Real.log (1-u*r)+Real.log (base r u+u)-Real.log (base r u-u)

def growth (r u : ℝ) :=
  2/r*(-r/(1-u*r))+(3/5*u-r/2+1)/(base r u+u)-(3/5*u-r/2-1)/(base r u-u)

lemma reserves (h : Box r s) (hu : u ∈ Set.Icc 0 s) :
    0 < 1-u*r ∧ 0 < base r u-u ∧ 0 < base r u+u := by
  have hat := mul_le_mul_of_nonneg_left h.rt hu.1
  have hv := hu.2.trans h.st
  unfold base
  exact ⟨by nlinarith,by nlinarith,by nlinarith [hu.1]⟩

lemma barrier_der (h : Box r s) (hu : u ∈ Set.Icc 0 s) :
    HasDerivAt (barrier r) (growth r u) u := by
  obtain ⟨h1,h2,h3⟩ := reserves h hu
  have hi := hasDerivAt_id' u
  have hd : HasDerivAt (base r) (3/5*u-r/2) u := by
    convert (((hi.pow 2).const_mul (3/10)).const_add 1).sub
      ((hi.const_mul (1/2)).mul_const r) using 1 <;> try rfl
    norm_num;ring
  have ha : HasDerivAt (fun v => 1-v*r) (-r) u := by
    simpa only [one_mul] using (hi.mul_const r).const_sub (1:ℝ)
  exact (((ha.log h1.ne').const_mul (2/r)).add ((hd.add hi).log h3.ne')).sub
    ((hd.sub hi).log h2.ne')

lemma growth_nn (h : Box r s) (hu : u ∈ Set.Icc 0 s) : 0 ≤ growth r u := by
  obtain ⟨h1,h2,h3⟩ := reserves h hu
  have h0 : 0 ≤ 1/10-r^2/4+3*u*r/5-9*u^2/100 := by
    nlinarith [h.rp,h.rt,hu.1,hu.2.trans h.st,mul_nonneg hu.1 h.rp.le]
  have he : growth r u=2*u^2*(1/10-r^2/4+3*u*r/5-9*u^2/100) /
      ((1-u*r)*(base r u+u)*(base r u-u)) := by
    have := h.rp
    have h4 : 0 < 1-r*u := by rw [mul_comm];exact h1
    unfold growth
    field_simp [h1.ne',h2.ne',h3.ne',h.rp.ne']
    try field_simp [h4.ne']
    unfold base
    ring
  rw [he]
  positivity

end
end RPCD

namespace RPCD
noncomputable section

variable {r s u : ℝ}

lemma Box.barrier_le (h : Box r s) : 0 ≤ barrier r s := by
  have hm : MonotoneOn (barrier r) (Set.Icc 0 s) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun u hu => (barrier_der h hu).continuousAt.continuousWithinAt)
      (fun u hu => (barrier_der h (interior_subset hu)).hasDerivWithinAt)
      (fun u hu => growth_nn h (interior_subset hu))
  have ha := hm (Set.left_mem_Icc.mpr h.sp.le) (Set.right_mem_Icc.mpr h.sp.le) h.sp.le
  rwa [show barrier r 0=0 by simp [barrier,base]] at ha

lemma Box.scalar (h : Box r s) {n : ℕ} (hn : r=1/(n:ℝ)) :
    (2-rateC r s)/(2+rateC r s) ≤ (1-s/(n:ℝ))^(2*n) := by
  obtain ⟨h1,h2,h3⟩ := reserves h (Set.right_mem_Icc.mpr h.sp.le)
  have he : (2-rateC r s)/(2+rateC r s)=(base r s-s)/(base r s+s) := by
    have hv := h.base_pos
    have hw : 0 < 2*base r s+2*s := by linarith
    rw [rateC,div_eq_div_iff (by have := h.sp;positivity) h3.ne']
    field_simp
  have ha : (2/r:ℝ)=↑(2*n:ℕ) := by rw [hn,one_div,div_inv_eq_mul];push_cast;rfl
  rw [he,show s/(n:ℝ)=s*r by rw [hn];ring,
    ← Real.log_le_log_iff (div_pos h2 h3) (pow_pos h1 _),
    Real.log_pow,Real.log_div h2.ne' h3.ne',← ha]
  have hb := h.barrier_le
  unfold barrier at hb
  linarith

def target (n : ℕ) (σ : ℝ) :=
  max ((1-1/(n:ℝ))^n) ((1-σ/(n:ℝ))^(2*n))

lemma target_nn {n : ℕ} {σ : ℝ} : 0 ≤ target n σ := by
  apply le_max_of_le_right
  rw [pow_mul]
  positivity

end
end RPCD

namespace RPCD
noncomputable section

variable {r s u : ℝ}

lemma pick {n : ℕ} {σ : ℝ} (hn : 3 ≤ n) (hs : 0 < σ) (hg : σ ≤ 1/2 ∨ 5 ≤ n) :
    ∃ s : ℝ, s ≤ σ ∧ Box (1/(n:ℝ)) s ∧ (1-s/(n:ℝ))^(2*n) ≤ target n σ := by
  let r : ℝ := 1/n
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr : 0 < r := by unfold r;positivity
  have hr' : r ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) hn'
  have case1 (h : σ ≤ 1/2 ∨ (r ≤ 1/5 ∧ σ ≤ 1/2+7/50*r)) :
      Box r σ := ⟨hr,hs,hr',h⟩
  rcases hg with h|h
  · exact ⟨σ,le_rfl,case1 (.inl h),le_max_right _ _⟩
  have hv : r ≤ 1/5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
  let t := 1/2+7/50*r
  by_cases hd : σ ≤ t
  · exact ⟨σ,le_rfl,case1 (.inr ⟨hv,hd⟩),le_max_right _ _⟩
  have ht : 0 < t := by unfold t;positivity
  have hb : Box r t := ⟨hr,ht,hr',.inr ⟨hv,le_rfl⟩⟩
  refine ⟨t,(not_le.mp hd).le,hb,le_max_of_le_left ?_⟩
  rw [pow_mul,show t/(n:ℝ)=t*r by unfold r;ring]
  apply pow_le_pow_left₀ (sq_nonneg _) _ _
  change (1-t*r)^2 ≤ 1-r
  have hl : t^2 ≤ 7/25 := by nlinarith [hb.st]
  have hh : 2*t=1+7/25*r := by unfold t;ring
  nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg r),congrArg (fun u => u*r) hh]

end
end RPCD

/-! ## The unit-diagonal positive definite matrix and its square root -/

namespace RPCD
noncomputable section
open scoped RealInnerProductSpace MatrixOrder
open Matrix Finset
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
def square {n : ℕ} (x : Vec n) := ∑ i, (x i)^2

structure Job (n : ℕ) where
  A : Matrix (Fin n) (Fin n) ℝ
  σ : ℝ
  pd : A.PosDef
  dim : 0 < n
  unit : ∀ i, A i i=1
  pos : 0 < σ
  bd : σ ≤ 1
  small : IsLeast (Set.range pd.isHermitian.eigenvalues) σ

namespace Job
variable {n : ℕ} (D : Job n)

def axes (n : ℕ) := EuclideanSpace.basisFun (Fin n) ℝ

lemma axes_at (i : Fin n) (v : Space n) : ⟪axes n i,v⟫=v i := by
  rw [axes,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left,map_one,one_mul]

lemma axes_at' (i : Fin n) : axes n i=col (Pi.single i 1) := by
  rw [axes,EuclideanSpace.basisFun_apply]
  rfl

lemma axes_sq (v : Space n) : square v.ofLp=⟪v,v⟫ := by
  simpa only [coor,axes_at,square] using parsev_sq (axes n) v

def modes : Modes D.A.toEuclideanLin (Fin n) where
  b := D.pd.isHermitian.eigenvectorBasis
  l := D.pd.isHermitian.eigenvalues
  sym := Matrix.isHermitian_iff_isSymmetric.mp D.pd.isHermitian
  eig i := by
    ext j
    have h := congr_fun (D.pd.isHermitian.mulVec_eigenvectorBasis i) j
    simpa [Matrix.toLpLin_apply] using h

def B := (CFC.sqrt D.A).toEuclideanLin
lemma B_sym : D.B.IsSymmetric :=
  Matrix.isHermitian_iff_isSymmetric.mp (CFC.sqrt_nonneg D.A).posSemidef.isHermitian

lemma B_sq (x : Space n) : D.B (D.B x)=D.A.toEuclideanLin x := by
  simp only [B,Matrix.toLpLin_apply,WithLp.ofLp_toLp,mulVec_mulVec]
  rw [show CFC.sqrt D.A * CFC.sqrt D.A=D.A from CFC.sqrt_mul_sqrt_self D.A D.pd.posSemidef.nonneg]

lemma B_low (x : Space n) : D.σ*⟪x,x⟫ ≤ ⟪D.B x,D.B x⟫ := by
  rw [D.B_sym,D.B_sq,← parsev_sq D.modes.b,← parsev D.modes.b,mul_sum]
  apply sum_le_sum
  intro i _
  rw [D.modes.dia,← mul_left_comm (D.modes.l i),sq]
  exact mul_le_mul_of_nonneg_right (D.small.2 ⟨i,rfl⟩) (mul_self_nonneg _)

lemma B_inj : Function.Injective D.B := by
  intro x y he
  have hh := D.B_low (x-y)
  rw [map_sub,he,sub_self,inner_zero_left] at hh
  apply sub_eq_zero.mp
  exact (inner_self_eq_zero (𝕜:=ℝ)).mp
    (le_antisymm (nonpos_of_mul_nonpos_right hh D.pos) real_inner_self_nonneg)

end Job
end
end RPCD

namespace RPCD
noncomputable section
open scoped RealInnerProductSpace MatrixOrder
open Matrix Finset
namespace Job
variable {n : ℕ} (D : Job n)

def iso := LinearEquiv.ofInjectiveEndo D.B D.B_inj
def u (i : Fin n) := D.B (axes n i)
def w (i : Fin n) := D.iso.symm (axes n i)

lemma bi (i j : Fin n) : ⟪D.u i,D.w j⟫=if i=j then 1 else 0 := by
  rw [u,D.B_sym,show D.B (D.w j)=axes n j from D.iso.apply_symm_apply _,(axes n).inner_eq_ite]

lemma full (x : Space n) : ∑ i, ⟪D.w i,x⟫ • D.u i=x := by
  obtain ⟨v,rfl⟩ := D.iso.surjective x
  have h (i : Fin n) : ⟪D.w i,D.iso v⟫=⟪axes n i,v⟫ := by
    change ⟪D.w i,D.B v⟫=_
    rw [← D.B_sym,show D.B (D.w i)=axes n i from D.iso.apply_symm_apply _]
  simp only [h,u,← map_smul D.B,← map_sum,(axes n).sum_repr']
  rfl

lemma gram_x (i : Fin n) (x : Vec n) : ⟪D.u i,D.B (col x)⟫=(D.A *ᵥ x) i := by
  rw [u,D.B_sym,D.B_sq,axes_at]
  rfl

lemma gram (i j : Fin n) : ⟪D.u i,D.u j⟫=D.A i j := by
  conv_lhs => rhs; rw [u,axes_at']
  rw [D.gram_x,Matrix.mulVec_single_one]
  rfl

lemma unit_u (i : Fin n) : ⟪D.u i,D.u i⟫=1 := by rw [D.gram,D.unit]

def frame {s : ℝ} (hs : s ≤ D.σ) : Frame (Fin n) (Space n) s where
  u := D.u
  w := D.w
  unit := D.unit_u
  bi := D.bi
  full := D.full
  lo x := by
    have hh (i : Fin n) : ⟪D.u i,x⟫=D.B x i := by rw [u,D.B_sym,axes_at]
    simp only [hh]
    exact (mul_le_mul_of_nonneg_right hs real_inner_self_nonneg).trans
      ((D.B_low x).trans_eq (axes_sq (D.B x)).symm)
  dim := by simp [Space]

end Job
end
end RPCD

namespace RPCD
noncomputable section
open scoped RealInnerProductSpace MatrixOrder
open Matrix Finset
namespace Job
variable {n : ℕ} (D : Job n)

def vec (x : Vec n) := D.B (col x)
def heat (x : Vec n) := ⟪D.vec x,D.vec x⟫

lemma gram_vec (i : Fin n) (x : Vec n) : ⟪D.u i,D.vec x⟫=(D.A *ᵥ x) i :=
  D.gram_x _ _

lemma heat_nn (x : Vec n) : 0 ≤ D.heat x := real_inner_self_nonneg

lemma heat_low (x : Vec n) : D.σ*square x ≤ D.heat x := by
  rw [show square x=⟪(col x : Space n),col x⟫ from axes_sq (col x)]
  exact D.B_low _

lemma vec_sum (x : Vec n) : ∑ i, x i • D.u i=D.vec x := by
  have h := (axes n).sum_repr' (col x)
  simp only [axes_at,col_at] at h
  simp only [vec,u,← map_smul D.B,← map_sum,h]

lemma heat_sum (x : Vec n) : D.heat x=∑ i, x i*⟪D.u i,D.vec x⟫ := by
  simp only [← real_inner_smul_left,← sum_inner,D.vec_sum,heat]

lemma heat_high (x : Vec n) : D.heat x ≤ (n:ℝ)*square x := by
  have ht : 0 ≤ square x := sum_nonneg fun _ _ => sq_nonneg _
  by_cases h : 0 < D.heat x
  · apply le_of_mul_le_mul_right _ h
    calc
      _ = (∑ i, x i*⟪D.u i,D.vec x⟫)^2 := by rw [← heat_sum,sq]
      _ ≤ square x * ∑ i, ⟪D.u i,D.vec x⟫^2 :=
        sum_mul_sq_le_sq_mul_sq univ x (fun i => ⟪D.u i,D.vec x⟫)
      _ ≤ square x * ∑ _i : Fin n, D.heat x := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) ht
        simpa only [D.unit_u,one_mul,heat,sq] using real_inner_mul_inner_self_le (D.u i) (D.vec x)
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring
  exact le_trans (not_lt.mp h) (by positivity)

def tick (x : Vec n) (i : Fin n) := Function.update x i (x i-(D.A *ᵥ x) i)
def sweep (x : Vec n) (p : Perm n) := (List.ofFn fun i => p i).foldl D.tick x

lemma vec_tick (x : Vec n) (i : Fin n) :
    D.vec (D.tick x i)=D.vec x-⟪D.u i,D.vec x⟫ • D.u i := by
  have h : (col (D.tick x i) : Space n)=col x-(D.A *ᵥ x) i • axes n i := by
    rw [axes_at']
    apply PiLp.ext
    intro j
    by_cases hj : j=i
    · subst j;simp [tick,col_at]
    simp [tick,col_at,hj]
  rw [D.gram_vec,vec,h,map_sub,map_smul]
  rfl

end Job
end
end RPCD

namespace RPCD
noncomputable section
open scoped RealInnerProductSpace MatrixOrder
open Matrix Finset
namespace Job
variable {n : ℕ} (D : Job n)

open OrderFlow

def proj (i : Fin n) := block (D.u i) (D.unit_u i)
def state (x : Vec n) := vee (D.vec x) (D.vec x)
def transfer := Z D.proj

lemma drop (x : Vec n) (i : Fin n) : D.heat (D.tick x i)=D.heat x-⟪D.u i,D.vec x⟫^2 := by
  rw [heat,D.vec_tick,heat]
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (D.vec x) (D.u i),D.unit_u]
  ring

lemma once (x : Vec n) (i : Fin n) :
    step D.proj i (D.state x)=D.state (D.tick x i) := by
  change vee (D.vec x) (D.vec x)-cut (D.u i) (D.state x)=_
  rw [cut_def,state,vee_self,state,D.vec_tick]
  apply act_ext
  intro t
  simp only [map_sub,LinearMap.sub_apply,vee_self,vee_apply,inner_sub_left,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm (D.vec x) (D.u i)]
  module

lemma path (L : List (Fin n)) (π : Perm n) (x : Vec n) :
    lap D.proj L.reverse π (D.state x) =
      D.state ((L.map π).foldl D.tick x) := by
  rw [lap_fwd,List.foldl_map]
  induction L generalizing x with
  | nil => rfl
  | cons i L ih =>
    rw [List.foldl_cons,List.foldl_cons,D.once]
    exact ih _

lemma orbit (x : Vec n) :
    D.transfer (D.state x)=((n.factorial:ℝ)⁻¹) • ∑ π, D.state (D.sweep x π) := by
  let L := List.ofFn (id : Fin n → Fin n)
  have he : L.reverse.toFinset=univ := by
    ext i
    simp [L,List.mem_ofFn]
  have hd : L.reverse.Nodup := by simp [L,List.nodup_ofFn,Function.injective_id]
  rw [transfer,Z_at,mean_full D.proj _ L.reverse hd he,Fintype.card_perm,Fintype.card_fin]
  congr 1
  apply sum_congr rfl
  intro π _
  rw [D.path]
  unfold L
  rw [List.map_ofFn]
  rfl

lemma high_modes (hn : 3 ≤ n) (hh : D.σ ≤ 1/2 ∨ 5 ≤ n) (X : Sym (Space n)) :
    ⟪D.transfer X,X⟫ ≤ target n D.σ*⟪X,X⟫ := by
  obtain ⟨s,hs,hb,hq⟩ := pick hn D.pos hh
  have hd : Box (1/(Fintype.card (Fin n):ℝ)) s := by rwa [Fintype.card_fin]
  have hF := from_income (D.frame hs).sweepD ((D.frame hs).aggregate hd)
  rw [Fintype.card_fin] at hF
  exact (perm_bound D.proj X hb.coef_pos.le hb.coef_le hF).trans
    (mul_le_mul_of_nonneg_right ((hb.scalar rfl).trans hq) real_inner_self_nonneg)

end Job
end
end RPCD

/-! ## Root limits under comparison with a nonincreasing spectral sequence -/

namespace RPCD.Rates
open Filter Finset
open scoped Topology
noncomputable section
variable {q ρ C : ℝ} {a f : ℕ → ℝ} {s : Finset ℝ}

def limitOf (f : ℕ → ℝ) (q : ℝ) :=
  ∃ r : ℝ, Tendsto (fun k : ℕ => (f k) ^ (1/(k:ℝ))) atTop (𝓝 r) ∧ r ≤ q

def fits (a f : ℕ → ℝ) :=
  ∃ d e : ℝ, 0 < d ∧ 0 < e ∧ ∀ k, d*a k ≤ f k ∧ f k ≤ e*a k

lemma scaled (hp : 0 < ρ) (hC : 0 < C)
    (ha : Tendsto (fun k : ℕ => a k / ρ^k) atTop (𝓝 C)) (h : ∀ k, 0 ≤ a k) :
    Tendsto (fun k : ℕ => a k ^ (1/(k:ℝ))) atTop (𝓝 ρ) := by
  have ho : Tendsto (fun k : ℕ => (1:ℝ)/k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun k : ℕ => (a k / ρ^k)^(1/(k:ℝ))*ρ) atTop (𝓝 ρ) := by
    simpa using (ha.rpow ho (Or.inl hC.ne')).mul (tendsto_const_nhds (x:=ρ))
  apply hc.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk' : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Real.div_rpow (h k) (pow_nonneg hp.le _),← Real.rpow_natCast_mul hp.le,
    mul_one_div_cancel hk',Real.rpow_one,div_mul_cancel₀ _ hp.ne']

lemma finish (hp : 0 < ρ) (hC : 0 < C) (h : ∀ k, 0 ≤ a k)
    (ha : Tendsto (fun k : ℕ => a k / ρ^k) atTop (𝓝 C)) (hf : fits a f) (hr : ρ ≤ q) :
    limitOf f q := by
  obtain ⟨d,e,hd,he,hb⟩ := hf
  have hs (z : ℝ) (hz : 0 < z) :
      Tendsto (fun k : ℕ => (z*a k)^(1/(k:ℝ))) atTop (𝓝 ρ) :=
    scaled (a:=fun k => z*a k) hp (mul_pos hz hC)
      (by simpa only [mul_div_assoc] using (tendsto_const_nhds (x:=z)).mul ha)
      (fun k => mul_nonneg hz.le (h k))
  refine ⟨ρ,tendsto_of_tendsto_of_tendsto_of_le_of_le (hs d hd) (hs e he) ?_ ?_,hr⟩
  · exact fun k => Real.rpow_le_rpow (mul_nonneg hd.le (h k)) (hb k).1 (by positivity)
  · exact fun k => Real.rpow_le_rpow ((mul_nonneg hd.le (h k)).trans (hb k).1) (hb k).2
      (by positivity)

lemma zero_of_tail (h : ∀ k : ℕ, k ≠ 0 → a k=0) (hf : fits a f) (hq : 0 ≤ q) :
    limitOf f q := by
  obtain ⟨d,e,_,_,hb⟩ := hf
  refine ⟨0,(tendsto_const_nhds (x:=(0:ℝ))).congr' ?_,hq⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  have h0 : k ≠ 0 := by omega
  have hm := hb k
  rw [h k h0,mul_zero,mul_zero] at hm
  exact (show f k ^ (1/(k:ℝ))=0 by rw [le_antisymm hm.2 hm.1,
    Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr h0))]).symm

end
end RPCD.Rates

namespace RPCD.Rates
open Filter Finset
open scoped Topology
noncomputable section
variable {q ρ C : ℝ} {a f : ℕ → ℝ} {s : Finset ℝ}

def Budget (s : Finset ℝ) (q : ℝ) (a : ℕ → ℝ) :=
  (∀ x ∈ s, x ≤ q) ∨ ∀ k, a (k+1) ≤ q*a k

lemma step_lim (hp : 0 < ρ) (hC : 0 < C) (h : ∀ k, a (k+1) ≤ q*a k)
    (ha : Tendsto (fun k : ℕ => a k / ρ^k) atTop (𝓝 C)) : ρ ≤ q := by
  apply le_of_mul_le_mul_right _ hC
  refine le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x:=ρ)).mul
    (ha.comp (tendsto_add_atTop_nat 1))) ((tendsto_const_nhds (x:=q)).mul ha) ?_
  intro k
  change ρ*(a (k+1)/ρ^(k+1)) ≤ q*(a k/ρ^k)
  rw [pow_succ',← mul_div_assoc,mul_div_mul_left _ _ hp.ne',← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h k) (pow_nonneg hp.le _)

lemma top_term (c : ℝ → ℝ) (h : ∀ x ∈ s, 0 ≤ x)
    (hρ : ρ ∈ s) (hp : 0 < ρ) (hu : ∀ x ∈ s,x ≤ ρ)
    (he : ∀ k, a k=∑ x ∈ s,c x*x^k) :
    Tendsto (fun k : ℕ => a k / ρ^k) atTop (𝓝 (c ρ)) := by
  have hl (x : ℝ) (hx : x ∈ s.erase ρ) :
      Tendsto (fun k : ℕ => c x*(x/ρ)^k) atTop (𝓝 0) := by
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    have hr := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (h x hx) hp.le)
      ((div_lt_one hp).mpr ((hu x hx).lt_of_ne hne))
    simpa using (tendsto_const_nhds (x:=c x)).mul hr
  have hh := (tendsto_const_nhds (x:=c ρ)).add (tendsto_finsetSum (s.erase ρ) hl)
  rw [sum_const_zero,add_zero] at hh
  apply hh.congr'
  exact Eventually.of_forall fun k => by
    dsimp only
    rw [he,← add_sum_erase _ _ hρ,add_div,sum_div,mul_div_cancel_right₀ _ (pow_ne_zero _ hp.ne')]
    simp only [div_pow,mul_div_assoc]

lemma no_neg (c : ℝ → ℝ) (h : ∀ x ∈ s, 0 ≤ x) (hc : ∀ x ∈ s, c x ≠ 0)
    (he : ∀ k, a k=∑ x ∈ s,c x*x^k) (ha : ∀ k, 0 ≤ a k)
    (hf : fits a f) (hb : Budget s q a) (hq : 0 ≤ q) :
    limitOf f q := by
  by_cases hh : ∃ x ∈ s, 0 < x
  · obtain ⟨y,hy,hy'⟩ := hh
    have hn : s.Nonempty := ⟨y,hy⟩
    have hm := s.max'_mem hn
    have hp := hy'.trans_le (s.le_max' _ hy)
    have hl := top_term c h hm hp (fun x hx => s.le_max' x hx) he
    have hc' := lt_of_le_of_ne (ge_of_tendsto hl
      (Eventually.of_forall fun k => div_nonneg (ha k) (pow_nonneg hp.le _))) (hc _ hm).symm
    apply finish hp hc' ha hl hf
    exact hb.elim (fun g => g _ hm) (fun g => step_lim hp hc' g hl)
  push Not at hh
  apply zero_of_tail _ hf hq
  intro k hk
  rw [he]
  exact sum_eq_zero fun x hx => by
    rw [le_antisymm (hh x hx) (h x hx),zero_pow hk,mul_zero]

end
end RPCD.Rates

namespace RPCD.Rates
open Filter Finset
open scoped Topology
noncomputable section
variable {q ρ C : ℝ} {a f : ℕ → ℝ} {s : Finset ℝ}

lemma remove_negative (hρ : ρ < 0) (ha : ∀ k, 0 ≤ a k) (hs : ∀ k, a (k+1) ≤ a k)
    (hf : fits a f) (hb : Budget s q a) :
    let b := fun k => a (k+1)+(-ρ)*a k
    (∀ k, 0 ≤ b k) ∧ (∀ k, b (k+1) ≤ b k) ∧ fits b f ∧ Budget (s.erase ρ) q b := by
  obtain ⟨d,e,hd,he,hg⟩ := hf
  have hp := neg_pos.mpr hρ
  have hu : 0 < 1+(-ρ) := by positivity
  refine ⟨fun k => add_nonneg (ha _) (mul_nonneg hp.le (ha k)),
    fun k => add_le_add (hs _) (mul_le_mul_of_nonneg_left (hs k) hp.le),
    ⟨d/(1+(-ρ)),e/(-ρ),div_pos hd hu,div_pos he hp,fun k => ?_⟩,?_⟩
  · constructor
    · apply le_trans _ (hg k).1
      rw [div_mul_eq_mul_div,div_le_iff₀ hu]
      linear_combination d * hs k
    apply le_trans (hg k).2
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    linear_combination e * ha (k+1)
  · rcases hb with h|h
    · exact .inl fun x hx => h x (mem_erase.mp hx).2
    right
    intro k
    dsimp only
    linear_combination h (k+1)+(-ρ)*h k

/-- A negative support point is killed by adding a positive multiple of the
sequence to its shift. Both sequences are comparable by monotonicity. -/
lemma support (s : Finset ℝ) (c : ℝ → ℝ) (hc : ∀ x ∈ s, c x ≠ 0)
    (he : ∀ k, a k=∑ x ∈ s,c x*x^k) (ha : ∀ k, 0 ≤ a k) (hs : ∀ k, a (k+1) ≤ a k)
    (hf : fits a f) (hb : Budget s q a) (hq : 0 ≤ q) :
    limitOf f q := by
  induction s using Finset.strongInductionOn generalizing c a with
  | _ s ih =>
    by_cases hn : ∀ x ∈ s, 0 ≤ x
    · exact no_neg c hn hc he ha hf hb hq
    push Not at hn
    obtain ⟨x,hx,hx'⟩ := hn
    obtain ⟨h1,h2,h3,h4⟩ := remove_negative hx' ha hs hf hb
    refine ih _ (erase_ssubset hx) (fun y => c y*(y-x)) ?_ ?_ h1 h2 h3 h4
    · intro y hy
      obtain ⟨hne,hy⟩ := mem_erase.mp hy
      exact mul_ne_zero (hc y hy) (sub_ne_zero.mpr hne)
    intro k
    rw [he,he,mul_sum,← sum_add_distrib,← add_sum_erase _ _ hx]
    rw [show c x*x^(k+1) + -x*(c x*x^k)=0 by ring,zero_add]
    exact sum_congr rfl fun y _ => by ring

end
end RPCD.Rates

namespace RPCD.Rates
open Filter Finset
open scoped Topology
noncomputable section
variable {q ρ C : ℝ} {a f : ℕ → ℝ} {s : Finset ℝ}

theorem expansion {ι : Type} [Fintype ι] (c μ : ι → ℝ)
    (he : ∀ k, a k=∑ i,c i*(μ i)^k) (ha : ∀ k, 0 ≤ a k) (hs : ∀ k, a (k+1) ≤ a k)
    (hf : fits a f) (hb : (∀ i, μ i ≤ q) ∨ (∀ k, a (k+1) ≤ q*a k)) (hq : 0 ≤ q) :
    limitOf f q := by
  let S := univ.image μ
  let w (x : ℝ) := ∑ i with μ i=x,c i
  refine support (S.filter (fun x => w x ≠ 0)) w (fun _ hx => (mem_filter.mp hx).2)
    ?_ ha hs hf ?_ hq
  · intro k
    rw [he]
    symm
    trans ∑ x ∈ S, w x*x^k
    · refine sum_subset (filter_subset _ _) fun x hx h => ?_
      have hz : w x=0 := by simpa [hx] using h
      rw [hz,zero_mul]
    apply sum_image' (fun i => c i*(μ i)^k)
    intro i _
    unfold w
    rw [sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [(mem_filter.mp hj).2]
  rcases hb with h|h
  · left
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
    exact h _
  exact .inr h

open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma power {T : E →ₗ[ℝ] E} {ι : Type} [Fintype ι] (M : Modes T ι)
    (x : E) (k : ℕ) (i : ι) : coor M.b ((T^k) x) i=(M.l i)^k*coor M.b x i := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',Module.End.mul_apply,M.dia,ih,pow_succ',mul_assoc]

theorem spectral {T : E →ₗ[ℝ] E} (ht : T.IsSymmetric) (x y : E)
    (he : ∀ k, a k=⟪y,(T^k) x⟫) (ha : ∀ k, 0 ≤ a k) (hs : ∀ k, a (k+1) ≤ a k)
    (hf : fits a f) (hb : (∀ v, ⟪T v,v⟫ ≤ q*⟪v,v⟫) ∨ (∀ k, a (k+1) ≤ q*a k))
    (hq : 0 ≤ q) : limitOf f q := by
  let M := spec ht
  refine expansion (fun i => coor M.b y i*coor M.b x i) M.l ?_ ha hs hf ?_ hq
  · intro k
    rw [he,← parsev M.b]
    apply sum_congr rfl
    intro i _
    rw [power M]
    ring
  apply hb.imp_left
  intro h i
  have h1 := h (M.b i)
  rwa [real_inner_comm (M.b i) (T (M.b i)),M.ene,unit_co,mul_one] at h1

end
end RPCD.Rates

/-! ## Independent permutations and expected energy -/

namespace RPCD
noncomputable section
open scoped RealInnerProductSpace MatrixOrder
open Matrix Finset
namespace Job
variable {n : ℕ} (D : Job n)

def trial (x : Vec n) {k : ℕ} (o : Fin k → Perm n) :=
  (List.ofFn o).foldl D.sweep x

lemma trial_snoc (x : Vec n) {k : ℕ} (p : Perm n) (o : Fin k → Perm n) :
    D.trial x (Fin.snocEquiv (fun _ : Fin (k+1) => Perm n) (p,o)) =
      D.sweep (D.trial x o) p := by
  unfold trial
  rw [List.ofFn_succ',List.concat_eq_append,List.foldl_append]
  simp

variable {H : Type} [AddCommGroup H] [Module ℝ H]
def onceAvg (g : Vec n → H) (x : Vec n) :=
  (n.factorial:ℝ)⁻¹ • ∑ p, g (D.sweep x p)
def expect (x : Vec n) (k : ℕ) (g : Vec n → H) :=
  ((n.factorial:ℝ)^k)⁻¹ • ∑ o : Fin k → Perm n, g (D.trial x o)

lemma expect_succ (x : Vec n) (k : ℕ) (g : Vec n → H) :
    D.expect x (k+1) g=D.expect x k (D.onceAvg g) := by
  let e := Fin.snocEquiv (fun _ : Fin (k+1) => Perm n)
  unfold expect onceAvg
  rw [← e.sum_comp,Fintype.sum_prod_type,sum_comm,← smul_sum,smul_smul,pow_succ,mul_inv]
  simp only [e,D.trial_snoc]

lemma propagated (x : Vec n) (k : ℕ) :
    D.expect x k D.state=(D.transfer ^ k) (D.state x) := by
  induction k with
  | zero => simp [expect,trial]
  | succ k ih =>
    rw [expect_succ,pow_succ',Module.End.mul_apply,← ih,expect,expect,map_smul,map_sum]
    simp only [D.orbit,onceAvg]

def eye (n : ℕ) : Sym (Space n) := ∑ i, vee (axes n i) (axes n i)

lemma measure (x : Vec n) : ⟪eye n,D.state x⟫=D.heat x := by
  rw [eye,sum_inner (𝕜:=ℝ) (E:=↥(Sym (Space n))),state,heat,← parsev_sq (axes n)]
  apply sum_congr rfl
  intro i _
  rw [vee_pair,vee_self,real_inner_smul_right,real_inner_comm (axes n i) (D.vec x),coor,sq]

lemma recorded (x : Vec n) (k : ℕ) :
    D.expect x k D.heat=⟪eye n,(D.transfer ^ k) (D.state x)⟫ := by
  rw [← D.propagated,expect,expect,real_inner_smul_right (eye n),inner_sum (𝕜:=ℝ) (E:=↥(Sym (Space n)))]
  simp only [D.measure,smul_eq_mul]

end Job
end
end RPCD

namespace RPCD
noncomputable section
open scoped RealInnerProductSpace MatrixOrder
open Matrix Finset
namespace Job
variable {n : ℕ} (D : Job n)

lemma drop_list (L : List (Fin n)) (x : Vec n) : D.heat (L.foldl D.tick x) ≤ D.heat x := by
  induction L generalizing x with
  | nil => exact le_rfl
  | cons i L ih =>
    rw [List.foldl_cons]
    exact (ih _).trans (by rw [D.drop]; exact sub_le_self _ (sq_nonneg _))

lemma once_drop (x : Vec n) : D.onceAvg D.heat x ≤ D.heat x := by
  unfold onceAvg
  rw [smul_eq_mul,inv_mul_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _p : Perm n,D.heat x := sum_le_sum fun _ _ => D.drop_list _ _
    _ = _ := by rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

lemma exp_le (x : Vec n) (k : ℕ) {f g : Vec n → ℝ} {c : ℝ} (h : ∀ v, f v ≤ c*g v) :
    D.expect x k f ≤ c*D.expect x k g := by
  rw [expect,expect,smul_eq_mul,smul_eq_mul,mul_left_comm c, Finset.mul_sum _ _ c]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => h _) (by positivity)

lemma decay (x : Vec n) (k : ℕ) : D.expect x (k+1) D.heat ≤ D.expect x k D.heat := by
  rw [expect_succ]
  simpa only [one_mul] using D.exp_le x k (f:=D.onceAvg D.heat) (g:=D.heat) (c:=1)
    (fun v => by rw [one_mul];exact D.once_drop v)

lemma exp_nn (x : Vec n) (k : ℕ) : 0 ≤ D.expect x k D.heat := by
  rw [expect,smul_eq_mul]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => D.heat_nn _)

def query (x : Vec n) (k : ℕ) :=
  ((∑ o : Fin k → Perm n,square (D.trial x o)) / (n.factorial:ℝ)^k) / square x

lemma eq_query (x : Vec n) (k : ℕ) : D.query x k=D.expect x k square / square x := by
  unfold query expect
  rw [smul_eq_mul,div_eq_inv_mul _ ((n.factorial:ℝ)^k)]

lemma fitted {x : Vec n} (hx : x ≠ 0) :
    Rates.fits (fun k => D.expect x k D.heat) (D.query x) := by
  have hn : (0:ℝ) < n := by exact_mod_cast D.dim
  have hv : 0 < square x := by
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
  have hs := D.pos
  refine ⟨1/(n:ℝ)/square x,1/D.σ/square x,by positivity,by positivity,fun k => ?_⟩
  dsimp only
  rw [D.eq_query,div_mul_eq_mul_div _ (square x),div_mul_eq_mul_div _ (square x)]
  constructor
  · apply div_le_div_of_nonneg_right _ hv.le
    rw [one_div,inv_mul_le_iff₀ hn]
    exact D.exp_le x k D.heat_high
  apply div_le_div_of_nonneg_right _ hv.le
  rw [one_div,le_inv_mul_iff₀ hs]
  unfold expect
  rw [smul_eq_mul,smul_eq_mul,mul_left_comm D.σ,Finset.mul_sum _ _ D.σ]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => D.heat_low _) (by positivity)

end Job
end
end RPCD

namespace RPCD
noncomputable section
open scoped RealInnerProductSpace MatrixOrder
open Matrix Finset
namespace Job
variable {n : ℕ} (D : Job n)

def OneBound := ∀ v, D.onceAvg D.heat v ≤ target n D.σ*D.heat v

theorem conclude {x : Vec n} (hx : x ≠ 0)
    (hc : (3 ≤ n ∧ (D.σ ≤ 1/2 ∨ 5 ≤ n)) ∨ D.OneBound) :
    Rates.limitOf (D.query x) (target n D.σ) := by
  refine @Rates.spectral (target n D.σ) (fun k => D.expect x k D.heat) (D.query x)
    (↥(Sym (Space n))) (inferInstance) (inferInstance) (inferInstance) D.transfer (OrderFlow.Z_sym D.proj)
    (D.state x) (eye n) (D.recorded x)
    (D.exp_nn x) (D.decay x) (D.fitted hx) ?_ target_nn
  rcases hc with ⟨hn,hh⟩ | hh
  · exact .inl (D.high_modes hn hh)
  right
  intro k
  rw [D.expect_succ]
  exact D.exp_le _ _ hh

end Job
end
end RPCD

/-! ## A complementary one-sweep argument for small dimensions -/

namespace RPCD.Price
noncomputable section
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (g : ι → ι → ℝ) (s : Finset ι)

def m (i : ι) := ∑ j ∈ s,g i j
def d (i : ι) := ∑ j ∈ s,(g i j)^2
def row (i : ι) := m g s i ^ 2/3+d g s i/6
def pot := ∑ i ∈ s,row g s i

lemma erase_row (i : ι) {j : ι} (hj : j ∈ s) :
    row g (s.erase j) i=row g s i- (2*m g s i/3*g i j-(g i j)^2/6) := by
  have hm : m g (s.erase j) i=m g s i-g i j := sum_erase_eq_sub hj
  have hd : d g (s.erase j) i=d g s i-(g i j)^2 := sum_erase_eq_sub hj
  rw [row,hm,hd,row]
  ring

lemma erase_pot (hg : ∀ i,g i i=0) {j : ι} (hj : j ∈ s) :
    pot g s-pot g (s.erase j)=row g s j+
      ∑ i ∈ s,(2*m g s i/3*g i j-(g i j)^2/6) := by
  have h : pot g (s.erase j)=(∑ i ∈ s, row g (s.erase j) i)-row g (s.erase j) j :=
    sum_erase_eq_sub hj
  rw [h]
  simp only [erase_row g s _ hj,hg j,sum_sub_distrib,pot]
  ring

lemma law (hg : ∀ i,g i i=0) : (s.card:ℝ)*pot g s=
    ∑ j ∈ s,(m g s j ^ 2+pot g (s.erase j)) := by
  have h : ∑ j ∈ s,(pot g s-pot g (s.erase j)) = ∑ i ∈ s,m g s i ^ 2 := by
    calc
      _ = ∑ j ∈ s,(row g s j+∑ i ∈ s,(2*m g s i/3*g i j-(g i j)^2/6)) :=
        sum_congr rfl fun j hj => erase_pot g s hg hj
      _ = _ := by
        rw [sum_add_distrib,sum_comm (s:=s) (t:=s),← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        rw [sum_sub_distrib,← mul_sum,← sum_div,row]
        unfold m d
        ring
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  rw [sum_add_distrib,← h,sub_add_cancel]

end
end RPCD.Price

namespace RPCD.Price
noncomputable section
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (g : ι → ι → ℝ) (s : Finset ι)

def pay (i : ι) (π : Equiv.Perm ι) :=
  m g (s.map π.toEmbedding) (π i)^2+pot g ((s.map π.toEmbedding).erase (π i))

lemma equally {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    ∑ π,pay g s i π=∑ π,pay g s j π := by
  rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (pay g s i)]
  apply sum_congr rfl
  intro π _
  change pay g s i (π * Equiv.swap i j)=_
  unfold pay
  rw [OrderFlow.kept hi hj,Equiv.Perm.mul_apply,Equiv.swap_apply_left]

lemma expected (hg : ∀ i, g i i=0) {i : ι} (hi : i ∈ s) :
    ∑ π : Equiv.Perm ι,pot g (s.map π.toEmbedding)=∑ π,pay g s i π := by
  have h0 : (s.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨i,hi⟩).ne'
  apply mul_left_cancel₀ h0
  calc
    _ = ∑ π,∑ j ∈ s,pay g s j π := by
      rw [mul_sum]
      apply sum_congr rfl
      intro π _
      rw [← card_map π.toEmbedding,law _ _ hg,sum_map]
      rfl
    _ = _ := by
      rw [sum_comm]
      trans ∑ _j ∈ s, ∑ π,pay g s i π
      · exact sum_congr rfl fun j hj => equally g s hj hi
      rw [sum_const,nsmul_eq_mul]

lemma insert_mean (hg : ∀ i,g i i=0) {i : ι} (hi : i ∉ s) :
    ∑ π : Equiv.Perm ι,pot g ((insert i s).map π.toEmbedding)=
    ∑ π : Equiv.Perm ι,(m g (s.map π.toEmbedding) (π i)^2+pot g (s.map π.toEmbedding)) := by
  rw [expected g _ hg (mem_insert_self i s)]
  apply sum_congr rfl
  intro π _
  have h : π.toEmbedding i ∉ s.map π.toEmbedding := by rwa [mem_map']
  unfold pay
  rw [map_insert]
  change m g _ (π.toEmbedding i)^2+pot g ((insert (π.toEmbedding i)
    (s.map π.toEmbedding)).erase (π.toEmbedding i))=_
  rw [erase_insert h,m,sum_insert h,hg,zero_add]
  rfl

end
end RPCD.Price

namespace RPCD
noncomputable section
open scoped RealInnerProductSpace MatrixOrder
open Matrix Finset
namespace Job
variable {n : ℕ} (D : Job n)

open Price
variable (x : Vec n) (t : ℝ)

def price (i j : Fin n) := if j=i then 0 else x j*⟪D.u i,D.u j⟫
def subtotal (s : Finset (Fin n)) := ∑ j ∈ s, x j • D.u j
def gap (s : Finset (Fin n)) (v : Vec n) :=
  ⟪D.vec v-t • D.subtotal x s,D.vec v-t • D.subtotal x s⟫

lemma diagonal (i : Fin n) : D.price x i i=0 := if_pos rfl

lemma cross {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) :
    ⟪D.u i,D.subtotal x s⟫=m (D.price x) s i := by
  rw [subtotal,inner_sum]
  apply sum_congr rfl
  intro j hj
  have h : j ≠ i := by rintro rfl;contradiction
  rw [price,if_neg h,real_inner_smul_right]

lemma distance_step (a y u : Space n) (hu : ⟪u,u⟫=1) (b : ℝ) :
    ⟪y-⟪u,y⟫ • u-t • a,y-⟪u,y⟫ • u-t • a⟫ ≤
      ⟪y-t • (b • u+a),y-t • (b • u+a)⟫+t^2*⟪u,a⟫^2 := by
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    inner_add_left,inner_add_right,hu,real_inner_comm y u,real_inner_comm a u,
    real_inner_comm y a]
  nlinarith only [sq_nonneg (⟪y,u⟫-t*⟪a,u⟫-t*b)]

lemma gap_tick {i : Fin n} {s : Finset (Fin n)} (hi : i ∉ s) (v : Vec n) :
    D.gap x t s (D.tick v i) ≤
      D.gap x t (insert i s) v+t^2*m (D.price x) s i^2 := by
  have he : D.subtotal x (insert i s)=x i • D.u i+D.subtotal x s := sum_insert hi
  rw [gap,gap,he,D.vec_tick,← D.cross x hi]
  exact distance_step t _ _ _ (D.unit_u i) _

end Job
end
end RPCD

namespace RPCD
noncomputable section
open scoped RealInnerProductSpace MatrixOrder
open Matrix Finset
namespace Job
variable {n : ℕ} (D : Job n)

open Price
variable (x : Vec n) (t : ℝ)

lemma trial_bound (L : List (Fin n)) (h : L.Nodup) (v : Perm n → Vec n) :
    ∑ π : Perm n,D.heat ((L.map π).foldl D.tick (v π)) ≤
      (∑ π : Perm n,D.gap x t (L.toFinset.map π.toEmbedding) (v π))+
        t^2*∑ π : Perm n,pot (D.price x) (L.toFinset.map π.toEmbedding) := by
  induction L generalizing v with
  | nil => simp [gap,subtotal,pot,heat]
  | cons i L ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    have hi' : i ∉ L.toFinset := by simpa
    have hm := ih hl (fun π => D.tick (v π) (π i))
    simp only [List.map_cons,List.foldl_cons,List.toFinset_cons]
    apply hm.trans
    rw [insert_mean _ _ (D.diagonal x) hi',sum_add_distrib,mul_add,← add_assoc]
    apply add_le_add_left
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro π _
    have hp : π.toEmbedding i ∉ L.toFinset.map π.toEmbedding := by rwa [mem_map']
    rw [map_insert]
    exact D.gap_tick x t hp _

lemma one_cost :
    D.onceAvg D.heat x ≤ (1-t)^2*D.heat x+t^2*pot (D.price x) univ := by
  let L := List.ofFn (id : Fin n → Fin n)
  have hd : L.Nodup := List.nodup_ofFn.mpr Function.injective_id
  have he : L.toFinset=univ := by ext i;simp [L,List.mem_ofFn]
  have h := D.trial_bound x t L hd (fun _ => x)
  have hg : D.gap x t univ x=(1-t)^2*D.heat x := by
    have hu : D.subtotal x univ=D.vec x := D.vec_sum _
    rw [gap,hu,show D.vec x-t • D.vec x=(1-t) • D.vec x by rw [sub_smul,one_smul],
      real_inner_smul_left,real_inner_smul_right,heat,sq,mul_assoc]
  simp only [he,map_univ_equiv,hg,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
    nsmul_eq_mul] at h
  unfold onceAvg
  rw [smul_eq_mul,inv_mul_le_iff₀ (by positivity)]
  simp only [L,List.map_ofFn] at h
  apply h.trans
  exact le_of_eq (by ring)

end Job
end
end RPCD

namespace RPCD
noncomputable section
open scoped RealInnerProductSpace MatrixOrder
open Matrix Finset
namespace Job
variable {n : ℕ} (D : Job n)

open Price
variable (x : Vec n) (t : ℝ)

lemma discriminant {c p y : ℝ} (hc : 0 ≤ c)
    (h : ∀ r : ℝ, 0 ≤ y-2*r*p+c*r^2) : p^2 ≤ c*y := by
  rcases hc.eq_or_lt with h0|h0
  · subst c
    by_cases hp : p=0
    · rw [hp,zero_pow (by decide),zero_mul]
    have hb := h ((y+1)/(2*p))
    rw [zero_mul,add_zero] at hb
    have he : 2*((y+1)/(2*p))*p=y+1 := by field_simp
    linarith
  have hh := mul_nonneg h0.le (h (p/c))
  have he : c*(y-2*(p/c)*p+c*(p/c)^2)=c*y-p^2 := by field_simp;ring
  rwa [he,sub_nonneg] at hh

variable {s : ℝ}
lemma row_bound (hs : s ≤ D.σ) (v : Space n) (i : Fin n) :
    (⟪D.u i,D.B v⟫-s*v i)^2 ≤ (1-s)*(⟪D.B v,D.B v⟫-s*⟪v,v⟫) := by
  have hl (y : Space n) : 0 ≤ ⟪D.B y,D.B y⟫-s*⟪y,y⟫ :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hs real_inner_self_nonneg).trans (D.B_low _))
  refine discriminant (sub_nonneg.mpr (hs.trans D.bd)) (fun r => ?_)
  have hh := hl (v-r • axes n i)
  rw [map_sub,map_smul,← show D.u i=D.B (axes n i) from rfl] at hh
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    D.unit_u,unit_co,real_inner_comm (D.u i) (D.B v),real_inner_comm (axes n i) v,
    axes_at] at hh
  linear_combination hh

lemma price_bd (hs : s ≤ D.σ) (i j : Fin n) :
    D.price x i j ^ 2 ≤ if j=i then 0 else (x j)^2*(1-s)^2 := by
  rw [price]
  split
  · simp
  next h =>
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hh := D.row_bound hs (axes n j) i
    have he : (axes n j) i=0 := by rw [← axes_at,(axes n).inner_eq_ite,if_neg (Ne.symm h)]
    change (⟪D.u i,D.u j⟫-s*(axes n j) i)^2 ≤ (1-s)*(⟪D.u j,D.u j⟫-s*⟪axes n j,axes n j⟫) at hh
    simpa only [he,D.unit_u,unit_co,mul_zero,sub_zero,mul_one,sq] using hh

end Job
end
end RPCD

namespace RPCD
noncomputable section
open scoped RealInnerProductSpace MatrixOrder
open Matrix Finset
namespace Job
variable {n : ℕ} (D : Job n)

open Price
variable (x : Vec n) (t : ℝ)

variable {s : ℝ}

lemma off_total (i : Fin n) : m (D.price x) univ i=⟪D.u i,D.vec x⟫-x i := by
  have h : m (D.price x) univ i=∑ j ∈ univ.erase i,x j*⟪D.u i,D.u j⟫ := by
    rw [m,← add_sum_erase _ _ (mem_univ i),D.diagonal,zero_add]
    exact sum_congr rfl fun j hj => if_neg (mem_erase.mp hj).1
  rw [h,sum_erase_eq_sub (mem_univ i),D.unit_u,mul_one]
  simp only [← real_inner_smul_right,← inner_sum,D.vec_sum]

lemma sum_small (hs : s ≤ D.σ) :
    ∑ i,m (D.price x) univ i ^ 2 ≤
    (n:ℝ)*((1-s)*(D.heat x-s*square x))+2*(s-1)*D.heat x+(1-s^2)*square x := by
  calc
    _ ≤ ∑ i,((1-s)*(D.heat x-s*square x)
          +2*(s-1)*(x i*⟪D.u i,D.vec x⟫)+(1-s^2)*(x i)^2) := by
      apply sum_le_sum
      intro i _
      have hh := D.row_bound hs (col x) i
      rw [← axes_sq (col x)] at hh
      change (⟪D.u i,D.vec x⟫-s*x i)^2 ≤ (1-s)*(D.heat x-s*square x) at hh
      rw [off_total]
      linear_combination hh
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← mul_sum,← mul_sum,← D.heat_sum]
      rfl

lemma sum_diag (hs : s ≤ D.σ) :
    ∑ i,d (D.price x) univ i ≤ ((n:ℝ)-1)*(1-s)^2*square x := by
  unfold d
  rw [sum_comm,square,mul_sum]
  apply sum_le_sum
  intro j _
  calc
    _ ≤ ∑ i : Fin n, if j=i then 0 else (x j)^2*(1-s)^2 :=
      sum_le_sum fun i _ => D.price_bd x hs i j
    _ = _ := by
      have he : ∀ i : Fin n,(if j=i then 0 else (x j)^2*(1-s)^2)=
          (x j)^2*(1-s)^2-(if j=i then (x j)^2*(1-s)^2 else 0) := by
        intro i;split <;> simp
      simp only [he,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [sum_ite_eq,if_pos (mem_univ j)]
      ring

end Job
end
end RPCD

namespace RPCD
noncomputable section
open scoped RealInnerProductSpace MatrixOrder
open Matrix Finset
namespace Job
variable {n : ℕ} (D : Job n)

open Price
variable (x : Vec n) (t : ℝ)

lemma sufficient {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ y, pot (D.price y) univ ≤ p*D.heat y)
    (hc : p/(1+p) ≤ target n D.σ) : D.OneBound := by
  intro v
  apply (D.one_cost v (1/(1+p))).trans
  calc
    _ ≤ (1-1/(1+p))^2*D.heat v+(1/(1+p))^2*(p*D.heat v) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (h v) (sq_nonneg _))
    _ = p/(1+p)*D.heat v := by field_simp;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (D.heat_nn _)

lemma total_price {s : ℝ} (hs : s ≤ D.σ) :
    pot (D.price x) univ ≤
      ((n:ℝ)-2)*(1-s)/3*D.heat x+(1-s)*((n:ℝ)+1-3*(n-1)*s)/6*square x := by
  simp only [pot,Price.row,sum_add_distrib,← sum_div]
  linear_combination 1/3*D.sum_small x hs+1/6*D.sum_diag x hs

lemma trivial_size (hn : n=1) : D.OneBound := by
  subst n
  refine D.sufficient (p:=0) le_rfl ?_ (by simpa using (target_nn (σ:=D.σ) (n:=1)))
  intro y
  simp [pot,Price.row,d,m,D.diagonal]

lemma double_size (hn : n=2) : D.OneBound := by
  subst n
  have hp := D.pos
  refine D.sufficient (p:=(1-D.σ)^2/(2*D.σ)) (by positivity) (fun y => ?_) ?_
  · have h := D.total_price y (s:=D.σ) le_rfl
    norm_num at h
    apply h.trans
    rw [div_mul_eq_mul_div _ (2*D.σ),le_div_iff₀ (by positivity)]
    linear_combination (1-D.σ)^2 * D.heat_low y
  apply le_max_of_le_right
  norm_num
  calc
    _ = (1-D.σ)^2/(1+D.σ^2) := by field_simp;ring
    _ ≤ (1-D.σ)^2 := div_le_self (sq_nonneg _) (by nlinarith)
    _ ≤ _ := by
      rw [show 4=2*2 by rfl,pow_mul]
      exact pow_le_pow_left₀ (by linarith [D.bd]) (by nlinarith [sq_nonneg D.σ]) _

lemma triple_size (hn : n=3) (hs : 1/2 ≤ D.σ) : D.OneBound := by
  subst n
  refine D.sufficient (p:=1/3) (by norm_num) (fun y => ?_)
    (le_max_of_le_left (by norm_num))
  have h := D.total_price y hs
  norm_num at h
  have hb := D.heat_low y
  have hc := mul_le_mul_of_nonneg_right hs (show 0 ≤ square y from sum_nonneg fun _ _ => sq_nonneg _)
  linarith

lemma four_size (hn : n=4) (hs : 1/2 ≤ D.σ) : D.OneBound := by
  subst n
  refine D.sufficient (p:=5/12) (by norm_num) (fun y => ?_)
    (le_max_of_le_left (by norm_num))
  have h := D.total_price y hs
  norm_num at h
  have hb := D.heat_low y
  have hc := mul_le_mul_of_nonneg_right hs (show 0 ≤ square y from sum_nonneg fun _ _ => sq_nonneg _)
  linarith

end Job
end
end RPCD

/-! ## Assembly for all positive dimensions -/

namespace RPCD
noncomputable section
open scoped RealInnerProductSpace MatrixOrder
open Matrix Finset
namespace Job
variable {n : ℕ} (D : Job n)

theorem rate {x : Vec n} (hx : x ≠ 0) : Rates.limitOf (D.query x) (target n D.σ) := by
  apply D.conclude hx
  have hh := D.dim
  by_cases h1 : n=1
  · exact .inr (D.trivial_size h1)
  by_cases h2 : n=2
  · exact .inr (D.double_size h2)
  by_cases h3 : D.σ ≤ 1/2 ∨ 5 ≤ n
  · exact .inl ⟨by omega,h3⟩
  push Not at h3
  rcases (show n=3 ∨ n=4 by omega) with h|h
  · exact .inr (D.triple_size h h3.1.le)
  exact .inr (D.four_size h h3.1.le)

end Job
end
end RPCD

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_23152.main := by
  intro n A hA sigma hn hdiag hpos hle hmin x hx
  let D : RPCD.Job n := ⟨A,sigma,hA,hn,hdiag,hpos,hle,hmin⟩
  exact D.rate hx
