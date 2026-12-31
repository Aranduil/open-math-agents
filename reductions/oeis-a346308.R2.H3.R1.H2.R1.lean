import OMAReductions.R_oeis_a346308_R2_H3_R1

-- Reduction oeis-a346308.R2.H3.R1.H2.R1 of step oeis-a346308.R2.H3.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1_H2_R1

open Real Finset OMA.R_oeis_a346308_R2_H3_R1
open scoped Classical

/-!
Write X_t(i) for the fractional part of i times t and T(n) for the sum
over i < n of the products of the two forward differences of X. At the first return
q = Q(r), mixed_control gives

  | W(q) - T(rq)/r - Z(r)/(2 r (q-1)) | ≤ 20/r,

where W(q) = 2 sum_{i<q} T(i)/(q-1) - (a+b). We use the reflection
and column formulas of the parent reduction by @MonMothma1ABY. Pairing
i and q-i off narrower strips bounds the individual sawtooth sums.

The first two hypotheses concern all new minima of the simultaneous
distance D, without selecting integer scales. Each record has weight
equal to the relative decrease in the minimum. Within (A,2A] there is
at most one per quadrant, since the difference of two such returns
would contradict minimality. Records skipped by the integer scales
have weight at most 2/r at the first scale reaching or passing them.

Put V = W/(1+|W|). If Z has constant strict sign s on a tail, the
endpoint bound H3 gives s V ≥ -2/7 at all large selected records.
On either kind of record w(V^6 - s V^5) ≤ 1/320. Adding over n
doubling intervals costs at most n/80, whereas H1 and H2 together
force at least n/72 on arbitrarily late windows. This excludes both
constant signs. The two moment estimates and the endpoint bound remain open.
-/

/-- Lower bound for an even moment of the smoothed correlation on record denominators. -/
def H1 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let w := fun q : ℕ => if h : (Ico 1 q).Nonempty then
    (Ico 1 q).inf' h (fun j => max 0 (D j - D q) / D j) else (0:ℝ)
  let X := fun (t : ℝ) (i : ℕ) => Int.fract (i*t)
  let d := fun (t : ℝ) (i : ℕ) => X t (i+1) - X t i
  let T := fun n => ∑ i ∈ range n, d a i * d b i
  let W := fun q : ℕ => 2*(∑ i ∈ range q, T i) / ((q:ℝ)-1) - (a+b)
  let V := fun q => W q / (1+|W q|)
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    (n:ℝ)/24 ≤ ∑ q ∈ Ioc (2^n) (2^(n+n)), w q * V q ^ 6

/-- A subsequence bound for the odd moment on the same logarithmic windows. -/
def H2 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let w := fun q : ℕ => if h : (Ico 1 q).Nonempty then
    (Ico 1 q).inf' h (fun j => max 0 (D j - D q) / D j) else (0:ℝ)
  let X := fun (t : ℝ) (i : ℕ) => Int.fract (i*t)
  let d := fun (t : ℝ) (i : ℕ) => X t (i+1) - X t i
  let T := fun n => ∑ i ∈ range n, d a i * d b i
  let W := fun q : ℕ => 2*(∑ i ∈ range q, T i) / ((q:ℝ)-1) - (a+b)
  let V := fun q => W q / (1+|W q|)
  ∀ B : ℕ, ∃ n > B,
    |∑ q ∈ Ioc (2^n) (2^(n+n)), w q * V q ^ 5| ≤ (n:ℝ)/36

/-- Endpoint correlation on the single sparse sequence of return multiples. -/
def H3 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let Q := fun r : ℕ => sInf {j : ℕ | 0 < j ∧
    (∃ h : ℤ, |j*a-h| < 1 / (16*(r:ℝ)^2)) ∧
    (∃ k : ℤ, |j*b-k| < 1 / (16*(r:ℝ)^2))}
  let X := fun (t : ℝ) (i : ℕ) => Int.fract (i*t)
  let d := fun (t : ℝ) (i : ℕ) => X t (i+1) - X t i
  let T := fun n => ∑ i ∈ range n, d a i * d b i
  ∃ B : ℕ, ∀ r : ℕ, B ≤ r → |T (r * Q r) / r| ≤ 1/3

lemma one_step {a : ℝ} (ha : 0 < a) (ha' : a < 1) (i : ℕ) :
    (if ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ then (1:ℝ) else 0) =
      a - (Int.fract ((i+1:ℕ)*a) - Int.fract (i*a)) := by
  have h : ⌊i*a⌋ ≤ ⌊(i+1:ℕ)*a⌋ := Int.floor_mono (by push_cast; linarith)
  have h' : ⌊(i+1:ℕ)*a⌋ < ⌊i*a⌋ + 2 := Int.floor_lt.mpr (by
    push_cast; linarith [Int.lt_floor_add_one (i*a)])
  split
  · have hd : ⌊(i+1:ℕ)*a⌋ = ⌊i*a⌋ + 1 := by omega
    unfold Int.fract
    rw [hd]
    push_cast
    ring
  · have hd : ⌊(i+1:ℕ)*a⌋ = ⌊i*a⌋ := by omega
    unfold Int.fract
    rw [hd]
    push_cast
    ring

lemma centered_count {a b : ℝ} (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) :
  let hit := fun i : ℕ =>
    ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
  let d := fun (t : ℝ) (i : ℕ) => Int.fract ((i+1:ℕ)*t) - Int.fract (i*t)
  ∀ n : ℕ, (Nat.count hit n:ℝ) =
    (∑ i ∈ range n, d a i * d b i) + n*a*b -
      a * Int.fract (n*b) - b * Int.fract (n*a) := by
  intro hit d n
  induction n with
  | zero => simp
  | succ n ih =>
    have ev : (if hit n then (1:ℝ) else 0) = (a-d a n)*(b-d b n) := by
      change _ = (a-(Int.fract ((n+1:ℕ)*a)-Int.fract (n*a))) *
        (b-(Int.fract ((n+1:ℕ)*b)-Int.fract (n*b)))
      rw [← one_step ha ha',← one_step hb hb']
      unfold hit
      by_cases h : ⌊(n:ℝ)*a⌋ < ⌊(n+1:ℕ)*a⌋
      · simp only [h, true_and, if_true, one_mul]
      · simp only [h, false_and, if_false, zero_mul]
    rw [Nat.count_succ,sum_range_succ]
    push_cast
    rw [ih,ev]
    dsimp only [d]
    push_cast
    ring

lemma triangular (n : ℕ) (hn : 0 < n) :
    2 * (∑ i ∈ range n, (i:ℝ)) = n * ((n:ℝ)-1) := by
  have h := congrArg (fun m : ℕ => (m:ℝ)) (sum_range_id_mul_two n)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn] at h
  push_cast at h
  linarith

lemma mixed_identity {a b : ℝ} (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) :
    let hit := fun i : ℕ =>
      ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
    let C := fun n => (Nat.count hit n:ℝ)
    let X := fun (t : ℝ) (i : ℕ) => Int.fract (i*t)
    let d := fun (t : ℝ) (i : ℕ) => X t (i+1) - X t i
    let T := fun n => ∑ i ∈ range n, d a i * d b i
    ∀ q r : ℕ, 0 < q →
      2*r*(∑ i ∈ range q, C i) - ((q:ℝ)-1)*C (r*q) =
        2*r*(∑ i ∈ range q, T i) - ((q:ℝ)-1)*T (r*q) -
        a*(2*r*(∑ i ∈ range q, X b i) - ((q:ℝ)-1)*X b (r*q)) -
        b*(2*r*(∑ i ∈ range q, X a i) - ((q:ℝ)-1)*X a (r*q)) := by
  intro hit C X d T q r hq
  have count (n : ℕ) : C n = T n + n*a*b - a*X b n - b*X a n :=
    centered_count ha ha' hb hb' n
  simp_rw [count, sum_sub_distrib, sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [Nat.cast_mul]
  linear_combination (r:ℝ)*a*b * triangular q hq

lemma pair_shift (t : ℝ) (q : ℕ) :
    let X := fun i : ℕ => Int.fract (i*t)
    (∑ i ∈ range q, (X i + X (q-i) - 1)) =
      2*(∑ i ∈ range q, X i) + X q - q := by
  intro X
  have hz : X 0 = 0 := by simp [X]
  have he : (∑ i ∈ range q, X (q-i)) = (∑ i ∈ range q, X i) + X q := by
    have a := sum_range_reflect X (q+1)
    rw [sum_range_succ, sum_range_succ X, show q+1-1 = q by omega,
      Nat.sub_self,hz,add_zero] at a
    exact a
  rw [sum_sub_distrib,sum_add_distrib,he,sum_const,card_range,nsmul_eq_mul]
  ring

lemma sum_frac_near {t e : ℝ} {q : ℕ} {z : ℤ}
    (he : 0 < e) (hz : |q*t-z| < e) :
    let E := (range q).filter (fun i : ℕ => ∃ h : ℤ, |i*t-h| < e)
    |2 * (∑ i ∈ range q, Int.fract ((i:ℕ)*t)) - ((q:ℝ)-1)| ≤ q*e + E.card + 1 := by
  intro E
  let X := fun i : ℕ => Int.fract (i*t)
  let u := fun i : ℕ => X i + X (q-i) - 1
  have point (i : ℕ) (hi : i ∈ range q) :
      |u i| ≤ e + (if i ∈ E then 1 else 0) := by
    split
    · unfold u X
      apply abs_le.mpr
      constructor <;> linarith [Int.fract_nonneg ((i:ℝ)*t),
        Int.fract_nonneg (((q-i:ℕ):ℝ)*t),Int.fract_lt_one ((i:ℝ)*t),
        Int.fract_lt_one (((q-i:ℕ):ℝ)*t)]
    · rename_i hn
      have hs := complement_band e t i (fun h => hn (mem_filter.mpr ⟨hi,h⟩))
      have il := (mem_range.mp hi).le
      have h : u i = q*t-z := by
        unfold u X Int.fract
        rw [outside_band il hz hs.1 hs.2, Nat.cast_sub il]
        push_cast
        ring
      rw [h,add_zero]
      exact hz.le
  have hu : |∑ i ∈ range q, u i| ≤ q * e + E.card := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum point).trans ?_)
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    have hh : (∑ i ∈ range q, (if i ∈ E then (1:ℝ) else 0)) = E.card := by
      rw [← sum_filter,show (range q).filter (fun i => i ∈ E) = E from
        Finset.ext (fun i => by
          rw [mem_filter]
          exact and_iff_right_of_imp (fun hi => (mem_filter.mp hi).1))]
      simp
    rw [hh]
  have id : (∑ i ∈ range q, u i) =
      2*(∑ i ∈ range q, Int.fract (i*t)) + Int.fract (q*t) - q := pair_shift t q
  rw [id,abs_le] at hu
  rw [abs_le]
  constructor <;> linarith [Int.fract_nonneg ((q:ℝ)*t),Int.fract_lt_one ((q:ℝ)*t)]

lemma frac_control {d q r : ℕ} (hi : Irrational (√(d:ℝ)))
    (hd : 0 < √(d:ℝ)) (hd' : √(d:ℝ) ≤ 2) (hr : 0 < r) (hq : r^2 < q)
    (hit : ∃ h : ℤ, |q*(1/√(d:ℝ))-h| < 1/(16*(r:ℝ)^2)) :
    |2 * (∑ i ∈ range q, Int.fract ((i:ℕ)*(1/√(d:ℝ)))) - ((q:ℝ)-1)| ≤
      9 * (((q:ℝ)-1) / r^2) := by
  let t := 1/√(d:ℝ)
  let e := 1/(16*(r:ℝ)^2)
  let near := fun i : ℕ => ∃ h : ℤ, |i*t-h| < e
  let E := (range q).filter near
  obtain ⟨z,hz⟩ := hit
  have hcnt : E.card ≤ 2 * (q/r^2 + 1) := by
    have b := band_card (q:=q) (r:=r^2) hi hd hd' (by positivity)
    push_cast at b
    refine (card_le_card ?_).trans b
    intro i hi
    obtain ⟨hm,he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hm, Or.inl he⟩
  have hqr : (r:ℝ)^2 + 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hp : 0 < (r:ℝ)^2 := by positivity
  have h1 : 1 ≤ ((q:ℝ)-1)/r^2 := (one_le_div hp).mpr (by linarith)
  have h2 : (q:ℝ)/r^2 ≤ 2*(((q:ℝ)-1)/r^2) := by
    rw [← mul_div_assoc]
    have h3 : 1 ≤ (r:ℝ)^2 := by exact_mod_cast Nat.one_le_pow 2 _ hr
    exact div_le_div_of_nonneg_right (by linarith) hp.le
  have hc : (E.card:ℝ) ≤ 2 * ((q:ℝ)/r^2 + 1) := by
    have hl : (E.card:ℝ) ≤ 2 * ((↑(q/r^2:ℕ):ℝ) + 1) := by exact_mod_cast hcnt
    have he : (↑(q/r^2:ℕ):ℝ) ≤ (q:ℝ)/r^2 := by
      apply (le_div_iff₀ hp).mpr
      exact_mod_cast Nat.div_mul_le_self q (r^2)
    linarith
  have he : (q:ℝ)*(1/(16*(r:ℝ)^2)) = (q:ℝ)/r^2/16 := by ring
  have hx : |2 * (∑ i ∈ range q, Int.fract ((i:ℕ)*t)) - ((q:ℝ)-1)| ≤
      q*(1/(16*(r:ℝ)^2)) + E.card + 1 :=
    sum_frac_near (t:=t) (q:=q) (e:=e) (by unfold e; positivity) hz
  exact hx.trans (by linarith)

lemma saw_bound {d r q : ℕ} (hi : Irrational (√(d:ℝ)))
    (hd : 0 < √(d:ℝ)) (hd' : √(d:ℝ) ≤ 2) (hr : 0 < r) (hq : r^2 < q)
    (hit : ∃ h : ℤ, |q*(1/√(d:ℝ))-h| < 1/(16*(r:ℝ)^2)) :
    let t := 1/√(d:ℝ)
    let X := fun i : ℕ => Int.fract (i*t)
    |2*r*(∑ i ∈ range q, X i) - ((q:ℝ)-1)*X (r*q) - r*((q:ℝ)-1)| ≤
      10*((q:ℝ)-1) := by
  intro t X
  have h := frac_control hi hd hd' hr hq hit
  let y := 2*(∑ i ∈ range q, X i) - ((q:ℝ)-1)
  change |y| ≤ 9*(((q:ℝ)-1)/(r:ℝ)^2) at h
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hq
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hrr : (r:ℝ) ≤ (r:ℝ)^2 := by nlinarith
  have hy : |(r:ℝ)*y| ≤ 9*((q:ℝ)-1) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (r:ℝ))]
    calc
      _ ≤ (r:ℝ)^2 * |y| := mul_le_mul_of_nonneg_right hrr (abs_nonneg _)
      _ ≤ (r:ℝ)^2 * (9*(((q:ℝ)-1)/(r:ℝ)^2)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp
  have hx : 0 ≤ X (r*q) := Int.fract_nonneg _
  have hu : X (r*q) < 1 := Int.fract_lt_one _
  rw [abs_le] at hy ⊢
  unfold y at hy
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hq') hx,
    mul_nonneg (sub_nonneg.mpr hq') (sub_nonneg.mpr hu.le)]

lemma scalar_error {a b q r sa sb xa xb ta tb z : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (hxa : |2*r*sa - q*xa - r*q| ≤ 10*q) (hxb : |2*r*sb - q*xb - r*q| ≤ 10*q)
    (hz : z = 2*r*ta - q*tb - a*(2*r*sb - q*xb) - b*(2*r*sa - q*xa)) :
    |r*(2*ta - (a+b)*q) - q*tb - z| ≤ 20*q := by
  rw [show r*(2*ta - (a+b)*q) - q*tb - z =
      a*(2*r*sb - q*xb - r*q) + b*(2*r*sa - q*xa - r*q) by rw [hz]; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hb]
  exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) ha'.le).trans hxb)
    ((mul_le_of_le_one_left (abs_nonneg _) hb'.le).trans hxa)).trans (by linarith)

/- Uses first_return, aligned, col_count and sparse_formula of the parent reduction. -/
set_option maxHeartbeats 1600000 in
lemma boundary_counts :
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let hit := fun i : ℕ =>
    ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
  let v := fun i : ℕ => if hit i then (1:ℤ) else 0
  let Z := fun r : ℕ =>
    let e : ℝ := 1/(16*(r:ℝ)^2)
    let q := sInf {j : ℕ | 0 < j ∧ (∃ h : ℤ, |j*a-h| < e) ∧ (∃ k : ℤ, |j*b-k| < e)}
    let edge := fun (t : ℝ) (i : ℕ) => ∃ z : ℤ, |i*t-z| < 1/(16*(r:ℝ))
    let E := (range q).filter (fun i =>
      (edge a i ∨ edge a (i+1)) ∨ (edge b i ∨ edge b (i+1)))
    let ok := fun (t : ℝ) (i l : ℕ) =>
      let x := i*t + l*(q*t - ⌊q*t+1/2⌋)
      let k := ⌊((i:ℝ)+1)*t+1/16⌋
      x < k ∧ (k:ℝ) ≤ x+t
    let L := fun i => ((range r).filter (fun l => ok a i l ∧ ok b i l)).card
    ∑ i ∈ E, ((r:ℤ)*((q:ℤ)-1-2*i)*(v i-v (q-1-i)) -
      2*((q:ℤ)-1)*((L i:ℤ)-r*v i))
  let Q := fun r : ℕ => sInf {j : ℕ | 0 < j ∧
    (∃ h : ℤ, |j*a-h| < 1 / (16*(r:ℝ)^2)) ∧
    (∃ k : ℤ, |j*b-k| < 1 / (16*(r:ℝ)^2))}
  ∀ r : ℕ, 0 < r →
    Z r = 4 * (r:ℤ) * (∑ n ∈ range (Q r), (Nat.count hit n:ℤ)) -
      2 * ((Q r:ℤ)-1) * (Nat.count hit (r * Q r):ℤ) := by
  intro a b hit v Z Q r hr
  let e : ℝ := 1/(16*(r:ℝ)^2)
  let q := sInf {j : ℕ | 0 < j ∧ (∃ h : ℤ, |j*a-h| < e) ∧ (∃ k : ℤ, |j*b-k| < e)}
  let edge := fun (t : ℝ) (i : ℕ) => ∃ z : ℤ, |i*t-z| < 1/(16*(r:ℝ))
  let E := (range q).filter (fun i =>
    (edge a i ∨ edge a (i+1)) ∨ (edge b i ∨ edge b (i+1)))
  let ok := fun (t : ℝ) (i l : ℕ) =>
    let x := i*t + l*(q*t - ⌊q*t+1/2⌋)
    let k := ⌊((i:ℝ)+1)*t+1/16⌋
    x < k ∧ (k:ℝ) ≤ x+t
  let L := fun i => ((range r).filter (fun l => ok a i l ∧ ok b i l)).card
  have hq : r^2 < q ∧ q ≤ (16*r^2)*(16*r^2) ∧ 0 < q ∧
      (∃ z : ℤ, |q*a-z| < e) ∧ (∃ z : ℤ, |q*b-z| < e) := first_return r hr
  obtain ⟨_,_,_,xa,xb⟩ := hq
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hs (i : ℕ) (hi : i < q) (hne : i ∉ E) :
      (hit i ↔ hit (q-1-i)) ∧ (∀ l < r, hit (l*q+i) ↔ hit i) := by
    have he : ¬((edge a i ∨ edge a (i+1)) ∨ (edge b i ∨ edge b (i+1))) :=
      fun h => hne (mem_filter.mpr ⟨mem_range.mpr hi,h⟩)
    have ha1 := aligned hr hi xa (not_or.mp he).1
    have hb1 := aligned hr hi xb (not_or.mp he).2
    exact ⟨and_congr ha1.1 hb1.1,fun l hl => and_congr (ha1.2 l hl) (hb1.2 l hl)⟩
  have hh (x : ℝ) (h : 2 ≤ x) : 1/√x ≤ (3:ℝ)/4 := by
    have hx : 0 < x := by linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt hx.le,Real.sqrt_nonneg x]
  have h := sparse_formula hit r q 0 E (filter_subset _ _) hs
  let u := fun i => if hit i then (1:ℝ) else 0
  have hZ : (Z r:ℝ) = 4*r*(∑ n ∈ range q, (Nat.count hit n:ℝ)) -
      2*((q:ℝ)-1)*(Nat.count hit (r*q):ℝ) := by
    simp only [mul_zero,sub_zero] at h
    rw [← h]
    change ((∑ i ∈ E, ((r:ℤ)*((q:ℤ)-1-2*i)*(v i-v (q-1-i)) -
      2*((q:ℤ)-1)*((L i:ℤ)-r*v i)):ℤ):ℝ) = _
    rw [Int.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    have row : (L i:ℝ) - r * u i = ∑ l ∈ range r, (u (l*q+i)-u i) :=
      col_count hr ha (hh 2 le_rfl) hb (hh 3 (by norm_num)) xa xb i
    dsimp only [u] at row
    rw [← row]
    simp [v]
  apply Int.cast_injective (α:=ℝ)
  push_cast
  exact hZ

lemma normalize_return {q r s t a z : ℝ}
    (hq : 0 < q) (hr : 0 < r)
    (h : |r*(2*s - a*q) - q*t - z/2| ≤ 20*q) :
    |2*s/q - a - t/r - z/(2*r*q)| ≤ 20/r := by
  have he : 2*s/q - a - t/r - z/(2*r*q) =
      (r*(2*s - a*q) - q*t - z/2)/(r*q) := by field_simp
  rw [he, abs_div,abs_of_pos (mul_pos hr hq), div_le_iff₀ (mul_pos hr hq)]
  apply h.trans_eq
  field_simp

set_option maxHeartbeats 1400000 in
lemma mixed_control :
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let hit := fun i : ℕ =>
    ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
  let v := fun i : ℕ => if hit i then (1:ℤ) else 0
  let Z := fun r : ℕ =>
    let e : ℝ := 1/(16*(r:ℝ)^2)
    let q := sInf {j : ℕ | 0 < j ∧ (∃ h : ℤ, |j*a-h| < e) ∧ (∃ k : ℤ, |j*b-k| < e)}
    let edge := fun (t : ℝ) (i : ℕ) => ∃ z : ℤ, |i*t-z| < 1/(16*(r:ℝ))
    let E := (range q).filter (fun i =>
      (edge a i ∨ edge a (i+1)) ∨ (edge b i ∨ edge b (i+1)))
    let ok := fun (t : ℝ) (i l : ℕ) =>
      let x := i*t + l*(q*t - ⌊q*t+1/2⌋)
      let k := ⌊((i:ℝ)+1)*t+1/16⌋
      x < k ∧ (k:ℝ) ≤ x+t
    let L := fun i => ((range r).filter (fun l => ok a i l ∧ ok b i l)).card
    ∑ i ∈ E, ((r:ℤ)*((q:ℤ)-1-2*i)*(v i-v (q-1-i)) -
      2*((q:ℤ)-1)*((L i:ℤ)-r*v i))

  let Q := fun r : ℕ => sInf {j : ℕ | 0 < j ∧
    (∃ h : ℤ, |j*a-h| < 1 / (16*(r:ℝ)^2)) ∧
    (∃ k : ℤ, |j*b-k| < 1 / (16*(r:ℝ)^2))}

  let X := fun (t : ℝ) (i : ℕ) => Int.fract (i*t)
  let d := fun (t : ℝ) (i : ℕ) => X t (i+1) - X t i
  let T := fun n => ∑ i ∈ range n, d a i * d b i
  let W := fun r : ℕ => 2*(∑ i ∈ range (Q r), T i) / ((Q r:ℝ)-1) - (a+b)
  ∀ r : ℕ, 0 < r →
    0 < ((Q r:ℝ)-1) ∧
    |W r - T (r * Q r) / r - (Z r:ℝ)/(2*r*((Q r:ℝ)-1))| ≤ 20/(r:ℝ) := by
  intro a b hit v Z Q X d T W r hr
  let q := Q r
  have hq : r^2 < q ∧ q ≤ (16*r^2)*(16*r^2) ∧ 0 < q ∧
      (∃ z : ℤ, |q*a-z| < 1/(16*(r:ℝ)^2)) ∧ (∃ z : ℤ, |q*b-z| < 1/(16*(r:ℝ)^2)) :=
    first_return r hr
  obtain ⟨hl,_,hp,xa,xb⟩ := hq
  have hqq : 0 < (q:ℝ)-1 := sub_pos.mpr (by
    exact_mod_cast (Nat.one_le_pow 2 _ hr).trans_lt hl)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have ha' : a < 1 := by
    unfold a
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hb' : b < 1 := by
    unfold b
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have la : |2*r*(∑ i ∈ range q, X a i) - ((q:ℝ)-1)*X a (r*q) - r*((q:ℝ)-1)| ≤
      10*((q:ℝ)-1) := by
    have hi := irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (2:ℕ) by decide +kernel)
    simpa [X,a] using saw_bound (d:=2) (q:=q) hi (by positivity)
      (by norm_num) hr hl (by simpa [a] using xa)
  have lb : |2*r*(∑ i ∈ range q, X b i) - ((q:ℝ)-1)*X b (r*q) - r*((q:ℝ)-1)| ≤
      10*((q:ℝ)-1) := by
    have hi := irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (3:ℕ) by decide +kernel)
    simpa [X,b] using saw_bound (d:=3) (q:=q) hi (by positivity)
      (by norm_num; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]) hr hl
      (by simpa [b] using xb)
  refine ⟨hqq, normalize_return (s:=∑ i ∈ range q, T i) (a:=a+b) hqq
    (by positivity) (scalar_error ha ha' hb hb' la lb ?_)⟩
  have h : Z r = 4*(r:ℤ)*(∑ n ∈ range q, (Nat.count hit n:ℤ)) -
      2*((q:ℤ)-1)*(Nat.count hit (r*q):ℤ) := boundary_counts r hr
  have h' := congrArg (fun n : ℤ => (n:ℝ)) h
  push_cast at h'
  rw [h']
  have hc : 2*r*(∑ i ∈ range q, (Nat.count hit i:ℝ)) -
      ((q:ℝ)-1)*(Nat.count hit (r*q):ℝ) =
      2*r*(∑ i ∈ range q, T i) - ((q:ℝ)-1)*T (r*q) -
      a*(2*r*(∑ i ∈ range q, X b i) - ((q:ℝ)-1)*X b (r*q)) -
      b*(2*r*(∑ i ∈ range q, X a i) - ((q:ℝ)-1)*X a (r*q)) :=
    mixed_identity ha ha' hb hb' q r hp
  rw [← hc]
  ring

lemma round_nearest (x : ℝ) (k : ℤ) : |x - ⌊x+1/2⌋| ≤ |x-k| := by
  by_cases h : |x-k| < 1/2
  · rw [show ⌊x+1/2⌋ = k by
      rw [Int.floor_eq_iff]
      rw [abs_lt] at h
      constructor <;> linarith]
  · exact le_trans (abs_le.mpr (by
      constructor <;> linarith [Int.floor_le (x+1/2),Int.lt_floor_add_one (x+1/2)]))
      (le_of_not_gt h)

lemma quadrant_distance {p z t : ℝ} (hp : |p| ≤ t) (hz : |z| ≤ t)
    (hs : decide (p < 0) = decide (z < 0)) : |z-p| ≤ t := by
  rw [abs_le] at hp hz ⊢
  by_cases h : p < 0
  · have h' : z < 0 := by simpa [h] using hs.symm
    constructor <;> linarith
  · have h' : ¬ z < 0 := by simpa [h] using hs.symm
    constructor <;> linarith

lemma closer {a : ℝ} {i j : ℕ} {t : ℝ} (h : i < j) :
  let u := fun i : ℕ => i*a - ⌊i*a+1/2⌋
  |u i| ≤ t → |u j| ≤ t → decide (u i < 0) = decide (u j < 0) →
    |u (j-i)| ≤ t := by
  intro u hi hj hs
  have hh := quadrant_distance hi hj hs
  apply (round_nearest ((j-i:ℕ)*a) (⌊j*a+1/2⌋-⌊i*a+1/2⌋)).trans
  rw [Nat.cast_sub h.le,Int.cast_sub]
  rw [show ((j:ℝ)-i)*a - ((⌊j*a+1/2⌋:ℝ)-(⌊i*a+1/2⌋:ℝ)) =
    u j - u i by unfold u; ring]
  exact hh

lemma weights (D : ℕ → ℝ) (hd : ∀ i, 0 ≤ D i) :
  let w := fun q : ℕ => if h : (Ico 1 q).Nonempty then
    (Ico 1 q).inf' h (fun j => max 0 (D j - D q) / D j) else (0:ℝ)
  ∀ q, 0 ≤ w q ∧ w q ≤ 1 ∧
    (∀ j, 0 < j → j < q → w q * D j ≤ max 0 (D j - D q)) ∧
    (0 < w q → ∀ j, 0 < j → j < q → D q < D j) := by
  intro w q
  unfold w
  split
  · rename_i h
    let V := fun j => max 0 (D j - D q) / D j
    have he (j : ℕ) (hj : j ∈ Ico 1 q) : (Ico 1 q).inf' h V ≤ V j := inf'_le V hj
    refine ⟨le_inf' h _ (fun i _ => div_nonneg (le_max_left _ _) (hd i)),?_,?_,?_⟩
    · obtain ⟨j,hj⟩ := h
      apply (he j hj).trans
      rcases (hd j).eq_or_lt with hz|hp
      · simp [V,← hz]
      exact (div_le_iff₀ hp).mpr (by rw [one_mul]; exact max_le hp.le (sub_le_self _ (hd _)))
    · intro j hj hl
      rcases (hd j).eq_or_lt with hz|hp
      · rw [← hz, mul_zero]
        exact le_max_left _ _
      exact (le_div_iff₀ hp).mp (he j (mem_Ico.mpr ⟨hj,hl⟩))
    · intro hp j hj hl
      have hh : 0 < V j := hp.trans_le (he j (mem_Ico.mpr ⟨hj,hl⟩))
      by_contra! hc
      simp [V,max_eq_left (sub_nonpos.mpr hc)] at hh
  · simp

lemma pack (a b : ℝ) :
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  ∀ (w : ℕ → ℝ),
    (∀ q, 0 < w q → ∀ j, 0 < j → j < q → D q < D j) →
    ∀ A : ℕ, ((Ioc A (2*A)).filter (fun i => 0 < w i)).card ≤ 4 := by
  intro u D w hw A
  let s := (Ioc A (2*A)).filter (fun i => 0 < w i)
  let color := fun i => (decide (u a i < 0),decide (u b i < 0))
  have ne (i j : ℕ) (hi : i ∈ s) (hj : j ∈ s) (h : i < j) : color i ≠ color j := by
    intro he
    obtain ⟨is,wi⟩ := mem_filter.mp hi
    obtain ⟨js,wj⟩ := mem_filter.mp hj
    rw [mem_Ioc] at is js
    have old : D i < D (j-i) := hw i wi (j-i) (by omega) (by omega)
    have new : D j < D i := hw j wj i (by omega) h
    have a1 : |u a i| ≤ D i := le_max_left _ _
    have a2 : |u a j| ≤ D i := (le_max_left _ _).trans new.le
    have b1 : |u b i| ≤ D i := le_max_right _ _
    have b2 : |u b j| ≤ D i := (le_max_right _ _).trans new.le
    exact old.not_ge (max_le (closer h a1 a2 (congrArg Prod.fst he))
      (closer h b1 b2 (congrArg Prod.snd he)))
  have hin : Set.InjOn color ↑s := by
    intro i hi j hj h
    rcases lt_trichotomy i j with h'|h'|h'
    · exact (ne i j hi hj h' h).elim
    · exact h'
    · exact (ne j i hj hi h' h.symm).elim
  have hm : Set.MapsTo color ↑s ↑(univ : Finset (Bool × Bool)) := fun _ _ => mem_univ _
  simpa using card_le_card_of_injOn color hm hin

lemma pack_many {w : ℕ → ℝ}
    (hw : ∀ A : ℕ, ((Ioc A (2*A)).filter (fun i => 0 < w i)).card ≤ 4)
    (n m : ℕ) :
    ((Ioc (2^n) (2^(n+m))).filter (fun i => 0 < w i)).card ≤ 4*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have lo : (2:ℕ)^n ≤ 2^(n+m) := by gcongr <;> omega
    have hi : (2:ℕ)^(n+m) ≤ 2^(n+(m+1)) := by gcongr <;> omega
    rw [← Ioc_union_Ioc_eq_Ioc lo hi, filter_union]
    apply (card_union_le _ _).trans
    rw [← Nat.add_assoc, pow_succ, mul_comm (2^(n+m):ℕ) 2, Nat.mul_succ]
    exact Nat.add_le_add ih (hw _)

lemma miss_bound {r x y w : ℝ} (hr : 1 < r) (hxy : x < y)
    (hx : 1/(16*r^2) ≤ x) (hy : y < 1/(16*(r-1)^2)) (hw : w*y ≤ y-x) :
    w ≤ 2/r := by
  have hr' : 0 < r := by linarith
  have hy' : 0 < y := (lt_of_lt_of_le (by positivity) hx).trans hxy
  rw [div_le_iff₀ (by positivity)] at hx
  have hr1 : 0 < r-1 := by linarith
  rw [lt_div_iff₀ (by positivity)] at hy
  apply (le_div_iff₀ hr').mpr
  apply le_of_mul_le_mul_right _ (mul_pos hr' hy')
  linarith only [hy, hx, mul_le_mul_of_nonneg_left hw (sq_nonneg r), hy']

lemma missed_or_realized :
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let Q := fun r : ℕ => sInf {j : ℕ | 0 < j ∧
    (∃ h : ℤ, |j*a-h| < 1 / (16*(r:ℝ)^2)) ∧
    (∃ k : ℤ, |j*b-k| < 1 / (16*(r:ℝ)^2))}

  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let w := fun q : ℕ => if h : (Ico 1 q).Nonempty then
    (Ico 1 q).inf' h (fun j => max 0 (D j - D q) / D j) else (0:ℝ)
  ∀ q R : ℕ, 1 ≤ R → 256*R^4 < q → 0 < w q →
    ∃ r > R, Q r = q ∨ w q ≤ 2 / (r:ℝ) := by
  intro a b Q u D w q R hR hq hw
  have hp : 0 < q := by omega
  let P := fun r => R ≤ r ∧ q ≤ Q r
  have ht : ∃ r, P r := by
    have h1 : R ≤ R^4 := Nat.le_self_pow (by decide) R
    have h2 : q^2 < Q q := (first_return q hp).1
    exact ⟨q,by unfold P; constructor <;> nlinarith [Nat.le_self_pow (show 2 ≠ 0 by decide) q]⟩
  let r := Nat.find ht
  have hh : P r := Nat.find_spec ht
  have hrg : R < r := by
    refine lt_of_le_of_ne hh.1 ?_
    intro eq
    have h := hh.2
    rw [← eq] at h
    have hx : Q R ≤ (16*R^2)*(16*R^2) := (first_return R hR).2.1
    nlinarith
  refine ⟨r,hrg,?_⟩
  rcases hh.2.eq_or_lt with h|h
  · exact Or.inl h.symm
  right
  let j := Q (r-1)
  have hg : 0 < r-1 := by omega
  have hj : j < q := lt_of_not_ge fun hh =>
    Nat.find_min ht (show r-1 < r by omega) ⟨by omega,hh⟩
  have hj' : 0 < j ∧
      (∃ z : ℤ, |j*a-z| < 1/(16*((r-1:ℕ):ℝ)^2)) ∧
      (∃ z : ℤ, |j*b-z| < 1/(16*((r-1:ℕ):ℝ)^2)) := (first_return (r-1) hg).2.2
  have hy : D j < 1/(16*((r:ℝ)-1)^2) := by
    have e := max_lt (rounded hg hj'.2.1) (rounded hg hj'.2.2)
    rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one] at e
    exact e
  have hx : 1/(16*(r:ℝ)^2) ≤ D q := by
    by_contra! hc
    have hm := max_lt_iff.mp hc
    have le : Q r ≤ q := Nat.sInf_le
      ⟨hp,⟨⌊q*a+1/2⌋,hm.1⟩,⟨⌊q*b+1/2⌋,hm.2⟩⟩
    exact h.not_ge le
  have wt := weights D (fun i => (abs_nonneg _).trans (le_max_left _ _)) q
  have hxy := wt.2.2.2 hw j hj'.1 hj
  refine miss_bound (by exact_mod_cast (show 1 < r by omega)) hxy hx hy ?_
  simpa only [max_eq_right (sub_nonneg.mpr hxy.le)] using wt.2.2.1 j hj'.1 hj

lemma soft_unit (x : ℝ) : |x/(1+|x|)| ≤ 1 := by
  rw [abs_div,abs_of_pos (show 0 < 1+|x| by positivity),div_le_iff₀ (by positivity)]
  linarith

lemma soft_low {x : ℝ} (hx : -(2/5:ℝ) ≤ x) :
    -(2/7:ℝ) ≤ x/(1+|x|) := by
  rw [le_div_iff₀ (by positivity)]
  linarith [neg_le_abs x]

lemma small_fifth {w x : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1)
    (hx : |x| ≤ 1) (h : -(2/7:ℝ) ≤ x ∨ w ≤ 1/1024) :
    w*x^6 - w*x^5 ≤ 1/320 := by
  rcases h with h|h
  · rcases le_total 0 x with hl|hl
    · have hy : w*x^5 * x ≤ w*x^5 := mul_le_of_le_one_right (by positivity) (abs_le.mp hx).2
      rw [show w*x^6 = w*x^5*x by ring]
      linarith
    · have hu' : -x ≤ (2/7:ℝ) := by linarith
      have a := pow_le_pow_left₀ (neg_nonneg.mpr hl) hu' 6
      have b := pow_le_pow_left₀ (neg_nonneg.mpr hl) hu' 5
      have hc : w*((-x)^6 + (-x)^5) ≤ 1*((2/7:ℝ)^6+(2/7)^5) :=
        mul_le_mul hu (add_le_add a b)
          (add_nonneg (by positivity) (pow_nonneg (neg_nonneg.mpr hl) _)) (by norm_num)
      linarith
  · have a : |x|^6 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
    have b : |x|^5 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
    rw [← abs_pow] at a b
    have h1 : x^6-x^5 ≤ 2 := by linarith [(abs_le.mp a).2,(abs_le.mp b).1]
    have h2 : w*(x^6-x^5) ≤ w*2 := mul_le_mul_of_nonneg_left h1 hw
    linarith

lemma small_signed {s w x : ℝ} (hs : s = 1 ∨ s = -1) (hw : 0 ≤ w) (hu : w ≤ 1)
    (hx : |x| ≤ 1) (h : -(2/7:ℝ) ≤ s*x ∨ w ≤ 1/1024) :
    w*x^6 - s*(w*x^5) ≤ 1/320 := by
  rcases hs with rfl|rfl
  · rw [one_mul] at h ⊢
    exact small_fifth hw hu hx h
  · rw [neg_one_mul] at h
    have hh := small_fifth hw hu (by simpa using hx : |-x| ≤ 1) h
    linarith

lemma controls_sign {s p t u r : ℝ} (hs : s = 1 ∨ s = -1) (hr : 2048 ≤ r)
    (ht : |t| ≤ 1/3) (hu : 0 ≤ s*u) (he : |p-t-u| ≤ 20/r) :
    -(2/7:ℝ) ≤ s*(p/(1+|p|)) := by
  have hi : 20/r ≤ 1/15 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  rw [abs_le] at ht he
  rcases hs with rfl|rfl
  · rw [one_mul]
    apply soft_low
    linarith
  · have h' := soft_low (x:=-p) (by linarith)
    simpa [neg_div] using h'

lemma no_fixed_sign {w V : ℕ → ℝ} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ A : ℕ, ((Ioc A (2*A)).filter (fun i => 0 < w i)).card ≤ 4)
    (ha : ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    (n:ℝ)/24 ≤ ∑ q ∈ Ioc (2^n) (2^(n+n)), w q * V q ^ 6)
    (hb : ∀ B : ℕ, ∃ n > B,
    |∑ q ∈ Ioc (2^n) (2^(n+n)), w q * V q ^ 5| ≤ (n:ℝ)/36)
    (R : ℕ) (hc : ∀ q > R, 0 < w q → w q * V q ^ 6 - s*(w q * V q ^ 5) ≤ 1/320) :
    False := by
  obtain ⟨B,hB⟩ := ha
  obtain ⟨n,hn,hsum⟩ := hb (max R B)
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hnr := (le_max_left R B).trans_lt hn
  have hnv := hB n ((le_max_right R B).trans hn.le)
  let I : Finset ℕ := Ioc (2^n) (2^(n+n))
  let J := I.filter (fun i => 0 < w i)
  let f := fun i => w i * V i ^ 6 - s*(w i * V i ^ 5)
  have hf : ∑ i ∈ I, f i = ∑ i ∈ J, f i := by
    unfold J
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    split
    · rfl
    · rename_i hi
      have hz := (hw i).antisymm (le_of_not_gt hi)
      simp [f, ← hz]
  have he : (∑ i ∈ I, f i) ≤ (4*(n:ℝ)) * (1/320) := by
    rw [hf]
    have hcard : (J.card:ℝ) ≤ 4*(n:ℝ) := by exact_mod_cast pack_many hp n n
    have hfull : ∀ i ∈ J, f i ≤ 1/320 := by
      intro i hi
      obtain ⟨hm,hw⟩ := mem_filter.mp hi
      exact hc i ((hnr.trans (Nat.lt_two_pow_self)).trans (mem_Ioc.mp hm).1) hw
    refine (sum_le_sum hfull).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by norm_num)
  unfold f I at he
  rw [sum_sub_distrib,← mul_sum] at he
  rw [abs_le] at hsum
  rcases hs with rfl|rfl <;> linarith

lemma sign_cross {z : ℕ → ℤ}
    (hlo : ∀ R : ℕ, ∃ r > R, z r ≤ 0)
    (hhi : ∀ R : ℕ, ∃ r > R, 0 ≤ z r) :
    ∀ R : ℕ, ∃ r > R, z r * z (r+1) ≤ 0 := by
  intro R
  obtain ⟨i,hi,hi'⟩ := hlo R
  obtain ⟨j,hj,hj'⟩ := hhi i
  by_contra! hn
  have hneg (k : ℕ) (hk : i ≤ k) : z k < 0 := by
    induction k, hk using Nat.le_induction with
    | base =>
      exact lt_of_le_of_ne hi' fun he => by simpa [he] using hn i hi
    | succ k hk ih =>
      by_contra! h
      exact (hn k (hi.trans_le hk)).not_ge (mul_nonpos_of_nonpos_of_nonneg ih.le h)
  exact (hneg j hj.le).not_ge hj'

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a346308_R2_H3_R1.H2 := by
  intro h1 h2 h3
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let hit := fun i : ℕ =>
    ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
  let v := fun i : ℕ => if hit i then (1:ℤ) else 0
  let Z := fun r : ℕ =>
    let e : ℝ := 1/(16*(r:ℝ)^2)
    let q := sInf {j : ℕ | 0 < j ∧ (∃ h : ℤ, |j*a-h| < e) ∧ (∃ k : ℤ, |j*b-k| < e)}
    let edge := fun (t : ℝ) (i : ℕ) => ∃ z : ℤ, |i*t-z| < 1/(16*(r:ℝ))
    let E := (range q).filter (fun i =>
      (edge a i ∨ edge a (i+1)) ∨ (edge b i ∨ edge b (i+1)))
    let ok := fun (t : ℝ) (i l : ℕ) =>
      let x := i*t + l*(q*t - ⌊q*t+1/2⌋)
      let k := ⌊((i:ℝ)+1)*t+1/16⌋
      x < k ∧ (k:ℝ) ≤ x+t
    let L := fun i => ((range r).filter (fun l => ok a i l ∧ ok b i l)).card
    ∑ i ∈ E, ((r:ℤ)*((q:ℤ)-1-2*i)*(v i-v (q-1-i)) -
      2*((q:ℤ)-1)*((L i:ℤ)-r*v i))

  let Q := fun r : ℕ => sInf {j : ℕ | 0 < j ∧
    (∃ h : ℤ, |j*a-h| < 1 / (16*(r:ℝ)^2)) ∧
    (∃ k : ℤ, |j*b-k| < 1 / (16*(r:ℝ)^2))}
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let w := fun q : ℕ => if h : (Ico 1 q).Nonempty then
    (Ico 1 q).inf' h (fun j => max 0 (D j - D q) / D j) else (0:ℝ)
  let X := fun (t : ℝ) (i : ℕ) => Int.fract (i*t)
  let d := fun (t : ℝ) (i : ℕ) => X t (i+1) - X t i
  let T := fun n => ∑ i ∈ range n, d a i * d b i
  let W := fun q : ℕ => 2*(∑ i ∈ range q, T i) / ((q:ℝ)-1) - (a+b)
  let V := fun q => W q / (1+|W q|)
  obtain ⟨B,hB⟩ : ∃ B : ℕ, ∀ r : ℕ, B ≤ r → |T (r * Q r) / r| ≤ 1/3 := h3
  have hd (i : ℕ) : 0 ≤ D i := (abs_nonneg _).trans (le_max_left _ _)
  have hw (i : ℕ) : 0 ≤ w i := (weights D hd i).1
  have hu (i : ℕ) : w i ≤ 1 := (weights D hd i).2.1
  have pkg : ∀ A : ℕ, ((Ioc A (2*A)).filter (fun i => 0 < w i)).card ≤ 4 :=
    pack a b w (fun i => (weights D hd i).2.2.2)
  have both (s : ℝ) (hs : s = 1 ∨ s = -1) (M : ℕ) :
      ∃ r > M, s*(Z r:ℝ) ≤ 0 := by
    by_contra! h
    let R := 2048 + B + M
    apply no_fixed_sign (w:=w) (V:=V) hs hw pkg h1 h2 (256*R^4)
    intro q hq hpos
    apply small_signed hs (hw q) (hu q) (soft_unit (W q))
    obtain ⟨r,hr,hq'⟩ := missed_or_realized q R (by unfold R; omega) hq hpos
    have hr' : 2048 ≤ (r:ℝ) := by exact_mod_cast (show 2048 ≤ r by unfold R at hr; omega)
    rcases hq' with he|he
    · left
      rw [← he]
      have hh : 0 < ((Q r:ℝ)-1) ∧
          |W (Q r) - T (r * Q r) / r - (Z r:ℝ)/(2*r*((Q r:ℝ)-1))| ≤ 20/(r:ℝ) :=
        mixed_control r (by omega)
      refine controls_sign hs hr' (hB r (by unfold R at hr; omega)) ?_ hh.2
      rw [← mul_div_assoc]
      exact div_nonneg (h r (by unfold R at hr; omega)).le
        (mul_nonneg (by positivity) hh.1.le)
    · right
      exact he.trans ((div_le_iff₀ (by linarith : (0:ℝ)<r)).mpr (by linarith))
  change ∀ R : ℕ, ∃ r > R, Z r * Z (r+1) ≤ 0
  apply sign_cross
  · intro R
    obtain ⟨r,hr,he⟩ := both 1 (Or.inl rfl) R
    rw [one_mul] at he
    exact ⟨r,hr,by exact_mod_cast he⟩
  · intro R
    obtain ⟨r,hr,he⟩ := both (-1) (Or.inr rfl) R
    rw [neg_one_mul,neg_nonpos] at he
    exact ⟨r,hr,by exact_mod_cast he⟩

end OMA.R_oeis_a346308_R2_H3_R1_H2_R1
