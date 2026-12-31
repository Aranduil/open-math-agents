import OMAReductions.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a346308.R2.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step oeis-a346308.R2.H3.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset Real
open scoped Classical
open OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.R_oeis_a346308_R2_H3_R1 OMA.R_oeis_a346308_R2_H3_R1_H2_R1
  OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1

/-!
# Counting first returns via simultaneous approximations and cosine sums

Fix D(q) as the larger distance of q/√2 and q/√3 to an integer.
A m consists of all q in (1,4^m] with D(q) floor(√q) < 1.
Neither estimate requires choosing a first return. Both estimates are open.

Write n = floor(log₂ K)+1 and R for the distinct first returns at the
radii in (1024,K]. Dirichlet's bound gives R ⊆ A n. In the other
direction, a return q that occurs at many dyadic radii produces many
distinct multiples in A n. For a group of size d we use the first
64(d-16) positive multiples, with truncated subtraction. No multiple
is counted twice, since its distance scales exactly and the distances
of successive records decrease strictly. This proves
  64(n-11) ≤ 1024 |R| + |A n|.
Thus H1 implies 48n ≤ 1024 |R| + O(1), even when a single return
persists through a long range of radii.

Take width 1277. Let E be its positive strip in R. Count ordered pairs
of indices below q whose absolute difference is a joint hit. The
result S is V plus twice the ordinary joint count. Subtracting the
product of the two marginal counts gives a quantity of absolute value
at most 1282q on E. Thus the phase T in H2 satisfies M |T| ≤ 1
there, with M = 4194304.

The sum of cos((i-j)T) over i,j below M is a sum of two squares,
and on E it is at least M²/2. Sum this inequality over the pairs
(m,q) with n ≤ m ≤ 2n and q in A m. Every element of E occurs n+1
times. H1 bounds the diagonal and H2 bounds the terms off the
diagonal, one frequency at a time. This gives
  2097152 |E| ≤ 96n + O(1).
Combining the two bounds gives 1024 |E| ≤ |R| + O(1).

Uses joint, round_nearest, return_geometry, arith_return and sqrt_floor
of @MonMothma1ABY from the imported reductions.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e09ad5baf4344e5c6315debece403708ab15b764/reductions/oeis-a346308.R2.H3.R1.H2.R1.H2.R1.H2.R1.lean#L554-L582 (via LTS Wiki)

/-- A logarithmic upper bound for the number of simultaneous approximations. -/
def H1 : Prop :=
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u (1/√2) i| |u (1/√3) i|
  let A := fun n : ℕ => (Ioc 1 (4^n)).filter fun q => D q * Nat.sqrt q < 1
  ∃ B : ℕ, ∀ n : ℕ, (A n).card ≤ 16*n+B

/-- One-sided cosine bounds averaged over a range of cutoffs. -/
def H2 : Prop :=
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u (1/√2) i| |u (1/√3) i|
  let A := fun n : ℕ => (Ioc 1 (4^n)).filter fun q => D q * Nat.sqrt q < 1
  let L := fun d i : ℕ => Nat.sqrt (i^2/d)
  let hit := fun i => L 2 i < L 2 (i+1) ∧ L 3 i < L 3 (i+1)
  let T := fun q : ℕ =>
    let S := ∑ i ∈ range q, ∑ j ∈ range q, if hit (Nat.dist i j) then (1:ℕ) else 0
    ((S:ℝ) - (L 2 q * L 3 q : ℕ)) / (8589934592 * q)
  ∃ B : ℕ, ∀ n h : ℕ, 0 < h → h < 4194304 →
    131072 * (∑ m ∈ Icc n (2*n), ∑ q ∈ A m, Real.cos (h * T q)) ≤
      ((n:ℝ)+1)*(2*n+B)

lemma count_row (hit : ℕ → Prop) [DecidablePred hit] (hz : ¬ hit 0) (q : ℕ) :
    (∑ i ∈ range q, if hit (q-i) then (1:ℕ) else 0) = Nat.count hit (q+1) := by
  have hc (n : ℕ) : Nat.count hit n = ∑ i ∈ range n, if hit i then (1:ℕ) else 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.count_succ,ih,sum_range_succ]
  rw [hc,← sum_range_reflect (fun i => if hit i then (1:ℕ) else 0) (q+1),
    sum_range_succ (n:=q)]
  simp only [Nat.add_sub_cancel,Nat.sub_self,if_neg hz, add_zero]

lemma pair_count (hit : ℕ → Prop) [DecidablePred hit] (hz : ¬ hit 0) (q : ℕ) :
    (∑ i ∈ range q, ∑ j ∈ range q, if hit (Nat.dist i j) then (1:ℕ) else 0) =
       2 * ∑ i ∈ range q, Nat.count hit i + 2 * Nat.count hit q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hrow : (∑ i ∈ range q, if hit (Nat.dist i q) then (1:ℕ) else 0) =
        Nat.count hit (q+1) := by
      rw [← count_row hit hz]
      exact sum_congr rfl fun i hi => by
        have h := mem_range.mp hi
        rw [Nat.dist, Nat.sub_eq_zero_of_le h.le,zero_add]
    have hcol : (∑ j ∈ range q, if hit (Nat.dist q j) then (1:ℕ) else 0) =
        Nat.count hit (q+1) := by
      simpa only [Nat.dist_comm q] using hrow
    rw [sum_range_succ,sum_range_succ (fun i => Nat.count hit i)]
    simp only [sum_range_succ (n:=q),sum_add_distrib, ih,hrow,hcol,Nat.dist_self,if_neg hz]
    omega

lemma product_band {q p r f : ℕ} (hq : 1 < q) {a b : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hp : (p:ℝ) ≤ q*a) (hp' : (q:ℝ)*a < p+1)
    (hr : (r:ℝ) ≤ q*b) (hr' : (q:ℝ)*b < r+1)
    (hf : (f:ℝ) ≤ q*((q:ℝ)-1)*(a*b)) (hf' : (q:ℝ)*(q-1)*(a*b) < f+1) :
    p*r ≤ f+2*q ∧ f ≤ p*r+3*q := by
  have h : (1:ℝ) < q := by exact_mod_cast hq
  have hi : (q:ℝ)*(a*b) ≤ q := mul_le_of_le_one_right (by positivity)
    (mul_le_one₀ ha.2 hb.1 hb.2)
  have hj : 0 ≤ (q:ℝ)*(a*b) := mul_nonneg (by positivity) (mul_nonneg ha.1 hb.1)
  have hlo := mul_le_mul hp hr (Nat.cast_nonneg r) (mul_nonneg (Nat.cast_nonneg q) ha.1)
  have hup := mul_le_mul hp'.le hr'.le (mul_nonneg (Nat.cast_nonneg q) hb.1) (by positivity)
  have hu := hp.trans (mul_le_of_le_one_right (by positivity) ha.2)
  have hv := hr.trans (mul_le_of_le_one_right (by positivity) hb.2)
  constructor
  · have l : (p:ℝ)*r ≤ f+2*q := by linarith
    exact_mod_cast l
  · have l : (f:ℝ) ≤ p*r+3*q := by linarith
    exact_mod_cast l

lemma pair_phase_bound (hit : ℕ → Prop) [DecidablePred hit] (hz : ¬ hit 0)
    {q p r f : ℕ} (hq : 1 < q) (hb : p*r ≤ f+2*q ∧ f ≤ p*r+3*q)
    (hpos : f < 2 * ∑ i ∈ range q, Nat.count hit i)
    (hsmall : 2 * ∑ i ∈ range q, Nat.count hit i ≤ f + 1277*(q-1)) :
    |((∑ i ∈ range q, ∑ j ∈ range q, if hit (Nat.dist i j) then (1:ℕ) else 0 : ℕ) : ℝ)
       - (p*r:ℕ)| ≤ 1282*(q:ℝ) := by
  rw [pair_count hit hz, abs_sub_le_iff]
  have hc := Nat.count_le hit (n:=q)
  constructor <;> rw [sub_le_iff_le_add] <;> norm_cast <;> omega

lemma kernel_sq (M : ℕ) (x : ℝ) :
    0 ≤ ∑ i ∈ range M, ∑ j ∈ range M, cos (((i:ℝ)-j)*x) := by
  simp_rw [sub_mul,cos_sub,sum_add_distrib, ← mul_sum, ← sum_mul]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

lemma kernel_peak (M : ℕ) (x : ℝ) (hx : M*|x| ≤ 1) :
    (M:ℝ)^2/2 ≤ ∑ i ∈ range M, ∑ j ∈ range M, cos (((i:ℝ)-j)*x) := by
  have h (i : ℕ) (hi : i ∈ range M) (j : ℕ) (hj : j ∈ range M) :
      (1:ℝ)/2 ≤ cos (((i:ℝ)-j)*x) := by
    have hi' : (i:ℝ) < M := by exact_mod_cast mem_range.mp hi
    have hj' : (j:ℝ) < M := by exact_mod_cast mem_range.mp hj
    have e : |(i:ℝ)-j| ≤ M := abs_sub_le_iff.mpr
      ⟨by linarith [Nat.cast_nonneg (α:=ℝ) j],by linarith [Nat.cast_nonneg (α:=ℝ) i]⟩
    have s : |((i:ℝ)-j)*x| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right e (abs_nonneg x)).trans hx
    apply le_trans _ Real.one_sub_sq_div_two_le_cos
    have hh := mul_self_le_mul_self (abs_nonneg _) s
    rw [← sq, sq_abs] at hh
    linarith
  have b := sum_le_sum (s:=range M) (fun i hi => sum_le_sum (h i hi))
  simp only [sum_const,card_range,nsmul_eq_mul] at b
  linarith

lemma kernel_off {α : Type} {A : Finset α} {T : α → ℝ} {M : ℕ} {B : ℝ}
    (h : ∀ k : ℕ, 0 < k → k < M → (∑ q ∈ A, cos (k * T q)) ≤ B)
    (i : ℕ) (hi : i ∈ range M) (j : ℕ) (hj : j ∈ range M) (hne : i ≠ j) :
    (∑ q ∈ A, cos (((i:ℝ)-j)*T q)) ≤ B := by
  rw [mem_range] at hi hj
  rcases lt_or_gt_of_ne hne with lt|gt
  · have a := h (j-i) (by omega) (by omega)
    simp only [Nat.cast_sub lt.le] at a
    simpa only [← neg_sub (j:ℝ) (i:ℝ),neg_mul,cos_neg] using a
  · have a := h (i-j) (by omega) (by omega)
    simpa only [Nat.cast_sub gt.le] using a

lemma kernel_majorant {α : Type} (A E : Finset α) (T : α → ℝ) (M : ℕ) (B : ℝ)
    (hb : 0 ≤ B) (hsub : E ⊆ A) (hsmall : ∀ q ∈ E, M * |T q| ≤ 1)
    (h : ∀ k : ℕ, 0 < k → k < M → (∑ q ∈ A, cos (k * T q)) ≤ B) :
    E.card * (M:ℝ)^2/2 ≤ (M:ℝ)*A.card + M^2*B := by
  let G := fun (q : α) (i j : ℕ) => cos (((i:ℝ)-j)*T q)
  have bound (i : ℕ) (hi : i ∈ range M) (j : ℕ) (hj : j ∈ range M) :
      (∑ q ∈ A, G q i j) ≤ (if i = j then (A.card:ℝ) else 0) + B := by
    by_cases he : i = j
    · simp [G,he,hb]
    rw [if_neg he,zero_add]
    exact kernel_off h i hi j hj he
  have up := sum_le_sum (s:=range M) fun i hi => sum_le_sum (bound i hi)
  have one (i : ℕ) (hi : i ∈ range M) :
      (∑ j ∈ range M, ((if i = j then (A.card:ℝ) else 0) + B)) =
        A.card + M*B := by
    rw [sum_add_distrib,sum_ite_eq, if_pos hi, sum_const,card_range,nsmul_eq_mul]
  rw [sum_congr rfl one,sum_const,card_range,nsmul_eq_mul] at up
  have lo : E.card * (M:ℝ)^2/2 ≤ ∑ q ∈ E, ∑ i ∈ range M, ∑ j ∈ range M, G q i j := by
    have he := sum_le_sum (s:=E) fun q hq => kernel_peak M (T q) (hsmall q hq)
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc] at he
    exact he
  have step := lo.trans (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => kernel_sq M (T q)))
  rw [sum_comm] at step
  simp only [show ∀ i, (∑ q ∈ A, ∑ j ∈ range M, G q i j) =
      ∑ j ∈ range M, ∑ q ∈ A, G q i j from fun _ => sum_comm] at step
  linarith

lemma exact_scale (t : ℝ) (l q : ℕ) :
    let u := fun i : ℕ => i*t - ⌊i*t+1/2⌋
    (l:ℝ)*|u q| < 1/2 → u (l*q) = l*u q := by
  intro u h
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) l),← abs_mul,abs_lt] at h
  unfold u at *
  have he : ⌊((l*q:ℕ):ℝ)*t+1/2⌋ = (l:ℤ)*⌊q*t+1/2⌋ := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [he]
  push_cast
  ring

lemma scale_distance (a b : ℝ) :
    let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
    let D := fun i => max |u a i| |u b i|
    ∀ l q : ℕ, (l:ℝ)*D q < 1/2 → D (l*q) = l*D q := by
  intro u D l q h
  have h1 : (l:ℝ)*|u a q| < 1/2 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg l)).trans_lt h
  have h2 : (l:ℝ)*|u b q| < 1/2 :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg l)).trans_lt h
  have ea : u a (l*q) = l*u a q := exact_scale a l q h1
  have eb : u b (l*q) = l*u b q := exact_scale b l q h2
  unfold D
  rw [ea,eb,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) l),
    mul_max_of_nonneg _ _ (Nat.cast_nonneg l)]

lemma scale_unique {D : ℕ → ℝ} {q r l v : ℕ}
    (hq : 0 < q) (hr : 0 < r) (hl : 0 < l) (hv : 0 < v)
    (hd : ∀ i, 0 ≤ D i)
    (hs : ∀ i, 0 < i → i < q → D q < D i)
    (ht : ∀ i, 0 < i → i < r → D r < D i)
    (he : l*q = v*r) (ha : (l:ℝ)*D q = v*D r) : q = r := by
  rcases lt_trichotomy q r with h|h|h
  · have hh : v ≤ l := le_of_not_gt fun h' =>
      (Nat.mul_lt_mul_of_lt_of_le h' h.le hr).ne he
    have h1 : (v:ℝ)*D r < l*D q :=
      (mul_lt_mul_of_pos_left (ht q hq h) (by exact_mod_cast hv : (0:ℝ) < v)).trans_le
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (hd q))
    exact (h1.ne ha.symm).elim
  · exact h
  · have hh : l ≤ v := le_of_not_gt fun h' =>
      (Nat.mul_lt_mul_of_lt_of_le h' h.le hq).ne he.symm
    have h1 : (l:ℝ)*D q < v*D r :=
      (mul_lt_mul_of_pos_left (hs r hr h) (by exact_mod_cast hl : (0:ℝ) < l)).trans_le
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (hd r))
    exact (h1.ne ha).elim

lemma linear_square (d : ℕ) : (64*(d+1))^2 ≤ 2^(16+d) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rcases d with _|d
    · norm_num
    rcases d with _|d
    · norm_num
    rw [← Nat.add_assoc, pow_succ 2]
    nlinarith [Nat.zero_le d, Nat.zero_le (d^2)]

lemma scales_bound {J : Finset ℕ} {l : ℕ}
    (hl : 0 < l) (hu : l ≤ 64*(J.card-16)) :
    ∃ r ∈ J, ∃ s ∈ J, l^2 * 2^r ≤ 2^s := by
  have hn : J.Nonempty := card_pos.mp (by omega)
  let r := J.min' hn
  let s := J.max' hn
  refine ⟨r, J.min'_mem hn, s, J.max'_mem hn, ?_⟩
  have sub : J ⊆ Icc r s := fun i hi => mem_Icc.mpr ⟨J.min'_le i hi,J.le_max' i hi⟩
  have hc := card_le_card sub
  rw [Nat.card_Icc] at hc
  let d := J.card - 17
  have hd : l ≤ 64*(d+1) := by unfold d; omega
  have he : 16+d+r ≤ s := by unfold d; omega
  have hs : l^2 ≤ 2^(16+d) := (Nat.pow_le_pow_left hd 2).trans (linear_square d)
  apply (Nat.mul_le_mul_right (2^r) hs).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) he

lemma sqrt_control {l q t : ℕ} (hl : 0 < l) (hq : q ≤ t*t) :
    l*q ≤ (l*t)*(l*t) ∧ Nat.sqrt (l*q) ≤ l*t := by
  have a : l*q ≤ (l*t)*(l*t) := by
    calc
      _ ≤ l*(t*t) := Nat.mul_le_mul_left _ hq
      _ ≤ l*(l*(t*t)) := Nat.le_mul_of_pos_left _ hl
      _ = _ := by ring
  refine ⟨a, ?_⟩
  by_contra! h
  have hlt := Nat.mul_lt_mul_of_lt_of_le h h.le (Nat.zero_le _ |>.trans_lt h)
  exact hlt.not_ge ((Nat.sqrt_le _).trans a)

lemma within_window {l q r s n : ℕ} {d : ℝ} (hl : 0 < l) (hr : 10 < r)
    (hs : s ≤ n) (he : l^2 * 2^r ≤ 2^s)
    (hq : q ≤ 2^r * 2^r) (hd : 0 ≤ d) (ht : d < 1/((2^s:ℕ):ℝ)) :
    l*q ≤ 4^n ∧ (l:ℝ) * d < 1/2 ∧ (l:ℝ) * d * Nat.sqrt (l*q) < 1 := by
  obtain ⟨a,b⟩ := sqrt_control hl hq
  have hl' : l * 2^r ≤ 2^s := by
    apply le_trans _ he
    rw [sq]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hl)
  have hle := hl'.trans (Nat.pow_le_pow_right (by decide) hs)
  have h₁ : 2*l ≤ 2^s := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left l (show 2 ≤ 2^r from Nat.one_lt_two_pow (by omega))).trans hl'
  have h₂ : Nat.sqrt (l*q) * l ≤ 2^s := by
    apply (Nat.mul_le_mul_right l b).trans
    rw [show (l * 2^r)*l = l^2*2^r by ring]
    exact he
  have aux (v : ℕ) (hv : v ≤ 2^s) : (v:ℝ)*d < 1 := by
    have hi := (lt_div_iff₀ (by positivity : (0:ℝ) < ((2^s:ℕ):ℝ))).mp ht
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hv) hd).trans_lt hi
  refine ⟨a.trans ((Nat.mul_le_mul hle hle).trans_eq ?_),?_,?_⟩
  · rw [← mul_pow]; norm_num
  · have h := aux _ h₁
    push_cast at h
    linarith
  · have h := aux _ h₂
    rw [Nat.cast_mul] at h
    linarith

lemma many_multiples {D : ℕ → ℝ} (hd : ∀ i, 0 ≤ D i)
    (hD : ∀ l q : ℕ, (l:ℝ)*D q < 1/2 → D (l*q) = l*D q)
    {q n l : ℕ} (hq : 1 < q) (J : Finset ℕ)
    (hJ : ∀ i ∈ J, 10 < i ∧ i ≤ n ∧ q ≤ 2^i * 2^i ∧ D q < 1/((2^i:ℕ):ℝ))
    (hl : l ∈ Ioc 0 (64*(J.card-16))) :
    l*q ∈ (Ioc 1 (4^n)).filter (fun j => D j * Nat.sqrt j < 1) ∧
      D (l*q) = l*D q := by
  obtain ⟨hp,hu⟩ := mem_Ioc.mp hl
  obtain ⟨r,hr,s,hs,he⟩ := scales_bound hp hu
  obtain ⟨a,_,b,_⟩ := hJ r hr
  obtain ⟨_,c,_,d⟩ := hJ s hs
  obtain ⟨f,g,h⟩ := within_window hp a c he b (hd q) d
  have eq := hD l q g
  refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq.trans_le (Nat.le_mul_of_pos_left _ hp),f⟩,?_⟩,eq⟩
  rw [eq]
  exact h

lemma charge_bound (D : ℕ → ℝ) (hd : ∀ i, 0 ≤ D i)
    (hD : ∀ l q : ℕ, (l:ℝ)*D q < 1/2 → D (l*q) = l*D q)
    (n : ℕ) (I R : Finset ℕ) (Q : ℕ → ℕ)
    (hr : ∀ q ∈ R, 1 < q ∧ ∀ j, 0 < j → j < q → D q < D j)
    (hi : ∀ i ∈ I, Q i ∈ R ∧ 10 < i ∧ i ≤ n ∧
      Q i ≤ 2^i * 2^i ∧ D (Q i) < 1/((2^i:ℕ):ℝ)) :
    64*I.card ≤ 1024*R.card + ((Ioc 1 (4^n)).filter fun q => D q * Nat.sqrt q < 1).card := by
  let A := (Ioc 1 (4^n)).filter fun q => D q * Nat.sqrt q < 1
  let J := fun q => I.filter fun i => Q i = q
  let L := fun q => Ioc 0 (64*((J q).card-16))
  let P := fun q => (L q).image (fun l => l*q)
  have hm (q : ℕ) (hq : q ∈ R) (l : ℕ) (hl : l ∈ L q) :
      l*q ∈ A ∧ D (l*q) = l*D q := by
    refine many_multiples hd hD (hr q hq).1 (J q) ?_ hl
    intro i h
    obtain ⟨hi',he⟩ := mem_filter.mp h
    rw [← he]
    exact (hi i hi').2
  have sub : R.biUnion P ⊆ A := by
    intro x hx
    obtain ⟨q,hq,hp⟩ := mem_biUnion.mp hx
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hp
    exact (hm _ hq _ hl).1
  have dis : (↑R : Set ℕ).PairwiseDisjoint P := by
    intro q hq r hr' hne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,e⟩ := mem_image.mp hy
    have h1 := (hm _ hq _ hl).2
    have h2 := (hm _ hr' _ hv).2
    rw [e] at h2
    apply hne
    exact scale_unique (lt_trans Nat.zero_lt_one (hr q hq).1)
      (lt_trans Nat.zero_lt_one (hr r hr').1) (mem_Ioc.mp hl).1 (mem_Ioc.mp hv).1
      hd (hr q hq).2 (hr r hr').2 e.symm (h1.symm.trans h2)
  have lo (q : ℕ) (hq : q ∈ R) :
      64 * (J q).card ≤ 1024 + (P q).card := by
    have hin : Function.Injective (fun l => l*q) := fun _ _ eq =>
      Nat.eq_of_mul_eq_mul_right (lt_trans Nat.zero_lt_one (hr q hq).1) eq
    unfold P L
    rw [card_image_of_injective _ hin, Nat.card_Ioc]
    omega
  have ht : (∑ q ∈ R, (J q).card) = I.card := by
    have hh := sum_fiberwise_of_maps_to (s:=I) (t:=R) (g:=Q) (fun i h => (hi i h).1)
      (fun _ => (1:ℕ))
    simpa [J] using hh
  have hb := sum_le_sum lo
  rw [← mul_sum,ht,sum_add_distrib,sum_const,smul_eq_mul,← card_biUnion dis] at hb
  have ha := card_le_card sub
  change 64*I.card ≤ 1024*R.card + A.card
  omega

lemma upper_first {D : ℕ → ℝ} {k q n : ℕ} (hk : 0 < k) (hu : k ≤ 2^n)
    (hq : 1 < q) (hle : q ≤ k*k) (hd : 0 ≤ D q)
    (ht : D q < 1/(k:ℝ)) :
    q ∈ (Ioc 1 (4^n)).filter (fun j => D j * Nat.sqrt j < 1) := by
  have hs : Nat.sqrt q ≤ k := by
    simpa using (sqrt_control (l:=1) Nat.zero_lt_one hle).2
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq, hle.trans ((Nat.mul_le_mul hu hu).trans_eq ?_)⟩,?_⟩
  · rw [← mul_pow]; norm_num
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hs : (Nat.sqrt q:ℝ) ≤ k) hd).trans_lt
    ((lt_div_iff₀ (by positivity : (0:ℝ) < k)).mp ht)

lemma window_counts (D : ℕ → ℝ) (Q : ℕ → ℕ)
    (hd : ∀ i, 0 ≤ D i)
    (hD : ∀ l q : ℕ, (l:ℝ)*D q < 1/2 → D (l*q) = l*D q)
    (hq : ∀ k : ℕ, 1024 < k → 1 < Q k ∧ Q k ≤ k*k ∧ D (Q k) < 1/(k:ℝ) ∧
      ∀ i : ℕ, 0 < i → i < Q k → D (Q k) < D i)
    (K : ℕ) :
    let n := K.log2+1
    let A := (Ioc 1 (4^n)).filter fun q => D q * Nat.sqrt q < 1
    let R := (Ioc 1024 K).image Q
    R ⊆ A ∧ 64*(n-11) ≤ 1024*R.card + A.card := by
  intro n A R
  have hr : ∀ q ∈ R, 1 < q ∧ ∀ j, 0 < j → j < q → D q < D j := by
    intro q hm
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
    obtain ⟨hp,_,_,hs⟩ := hq k (mem_Ioc.mp hk).1
    exact ⟨hp,hs⟩
  constructor
  · intro q hm
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hk
    obtain ⟨hp,hs,ht,_⟩ := hq k hl
    exact upper_first (by omega) (hu.trans Nat.lt_log2_self.le) hp hs (hd _) ht
  let I := Ioc 10 K.log2
  have hi : I.card = n-11 := by unfold I n; rw [Nat.card_Ioc]; omega
  rw [← hi]
  refine charge_bound D hd hD n I R (fun i => Q (2^i)) hr ?_
  intro i hm
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
  have hp : 1024 < 2^i := lt_of_lt_of_le (show (1024:ℕ) < 2^11 by decide)
    (Nat.pow_le_pow_right (by decide) hl)
  have hk : K ≠ 0 := by
    intro eq
    rw [eq] at hu
    norm_num at hu
    omega
  have hu' := (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) hu).trans (Nat.log2_self_le hk)
  obtain ⟨_,hs,ht,_⟩ := hq _ hp
  exact ⟨mem_image_of_mem Q (mem_Ioc.mpr ⟨hp,hu'⟩),hl,hu.trans (Nat.le_succ _),hs,ht⟩

lemma finish_count {A : ℕ → Finset ℕ} {E R : Finset ℕ} {T : ℕ → ℝ} {n b c : ℕ}
    (ha : ∀ m, (A m).card ≤ 16*m+b)
    (hc : ∀ k : ℕ, 0 < k → k < 4194304 →
      131072 * (∑ m ∈ Icc n (2*n), ∑ q ∈ A m, cos (k * T q)) ≤
        ((n:ℝ)+1)*(2*n+c))
    (hR : 64*(n-11) ≤ 1024*R.card + (A n).card)
    (hsub : ∀ m, n ≤ m → E ⊆ A m)
    (hsmall : ∀ q ∈ E, (4194304:ℕ) * |T q| ≤ 1) :
    1024*E.card ≤ R.card + 1024*(b+c+1) := by
  let I := Icc n (2*n)
  let S := I.sigma (α:=fun _ => ℕ) A
  let W := I.sigma (α:=fun _ => ℕ) (fun _ => E)
  let U := fun z : (Σ _ : ℕ, ℕ) => T z.2
  have hi : I.card = n+1 := by unfold I; rw [Nat.card_Icc]; omega
  have hW : W.card = (n+1)*E.card := by
    unfold W
    rw [card_sigma,sum_const,smul_eq_mul,hi]
  have hS : S.card ≤ (n+1)*(32*n+b) := by
    have hb := sum_le_sum (s:=I) fun i hx =>
      (ha i).trans (show 16*i+b ≤ 32*n+b by have := (mem_Icc.mp hx).2; omega)
    rw [sum_const,smul_eq_mul,hi] at hb
    unfold S
    rw [card_sigma]
    exact hb
  have sw : W ⊆ S := by
    intro z hz
    obtain ⟨hm,hq⟩ := mem_sigma.mp hz
    exact mem_sigma.mpr ⟨hm,hsub _ (mem_Icc.mp hm).1 hq⟩
  have pk : ∀ z ∈ W, (4194304:ℕ) * |U z| ≤ 1 :=
    fun _ hz => hsmall _ (mem_sigma.mp hz).2
  have hc' : ∀ k : ℕ, 0 < k → k < 4194304 →
      (∑ z ∈ S, cos (k * U z)) ≤ ((n:ℝ)+1)*(2*n+c)/131072 := by
    intro k h₀ h₁
    unfold S
    rw [sum_sigma,le_div_iff₀ (by norm_num),mul_comm]
    exact hc k h₀ h₁
  have hk := kernel_majorant S W U 4194304 (((n:ℝ)+1)*(2*n+c)/131072) (by positivity) sw pk hc'
  norm_num at hk
  have he : 2097152*(W.card:ℝ) ≤ S.card + 32*((n:ℝ)+1)*(2*n+c) := by linarith
  have hnat : 2097152*W.card ≤ S.card + 32*(n+1)*(2*n+c) := by exact_mod_cast he
  rw [hW] at hnat
  have hh : 2097152*E.card ≤ 32*n+b+32*(2*n+c) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    nlinarith only [hnat,hS]
  have := ha n
  omega

lemma small_phase {q : ℕ} {x : ℝ} (hq : 1 < q) (hx : |x| ≤ 1282*q) :
    (4194304:ℕ) * |x/(8589934592*q)| ≤ 1 := by
  have h : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 8589934592*q),
    ← mul_div_assoc,div_le_iff₀ (by positivity)]
  norm_num
  linarith

lemma floor_product (q : ℕ) (hq : 1 < q) :
    let p := Nat.sqrt (q^2/2)
    let r := Nat.sqrt (q^2/3)
    let f := Nat.sqrt ((q*(q-1))^2/6)
    p*r ≤ f+2*q ∧ f ≤ p*r+3*q := by
  intro p r f
  have aux (d : ℕ) (hd : 1 < d) :
      (1/√(d:ℝ)) ∈ Set.Icc (0:ℝ) 1 ∧
      (Nat.sqrt (q^2/d):ℝ) ≤ q*(1/√(d:ℝ)) ∧
      (q:ℝ)*(1/√(d:ℝ)) < (Nat.sqrt (q^2/d):ℝ)+1 := by
    have dp : (1:ℝ) < d := by exact_mod_cast hd
    rw [sqrt_floor q d (by omega),← mul_div_assoc,mul_one]
    refine ⟨⟨by positivity,?_⟩,Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩
    rw [div_le_iff₀ (by positivity),one_mul]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ d by positivity), Real.sqrt_nonneg (d:ℝ)]
  obtain ⟨ha,hp,hp'⟩ := aux 2 (by decide)
  obtain ⟨hb,hr,hr'⟩ := aux 3 (by decide)
  have e : (q:ℝ)*(q-1)*(1/√(2:ℕ)*(1/√(3:ℕ))) =
      ((q*(q-1):ℕ):ℝ)/√(6:ℕ) := by
    rw [Nat.cast_mul,Nat.cast_sub hq.le]
    push_cast
    rw [show (6:ℝ) = 2*3 by norm_num,Real.sqrt_mul (by norm_num)]
    ring
  apply product_band hq ha hb hp hp' hr hr'
  · rw [e]
    unfold f
    rw [sqrt_floor _ _ (by decide)]
    exact Nat.floor_le (by positivity)
  · rw [e]
    unfold f
    rw [sqrt_floor _ _ (by decide)]
    exact Nat.lt_floor_add_one _

lemma first_properties :
    let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
    let D := fun i => max |u (1/√2) i| |u (1/√3) i|
    let Q := fun k : ℕ => sInf {j : ℕ | 0 < j ∧ D j < 1/(k:ℝ)}
    ∀ k : ℕ, 1024 < k → 1 < Q k ∧ Q k ≤ k*k ∧ D (Q k) < 1/(k:ℝ) ∧
      ∀ i : ℕ, 0 < i → i < Q k → D (Q k) < D i := by
  intro u D Q k hk
  obtain ⟨_,h,hbig,_⟩ := return_geometry
  have hkp : 0 < k := by omega
  obtain ⟨_,ht,hs⟩ := h k hkp
  refine ⟨hbig k hk,?_,ht,fun i hi hl => ht.trans_le (hs i hi hl)⟩
  obtain ⟨r,hr,hr',⟨a,ha⟩,⟨b,hb⟩⟩ := joint (1/√2) (1/√3) k hkp
  have hm : D r < 1/(k:ℝ) := max_lt ((round_nearest _ a).trans_lt ha)
    ((round_nearest _ b).trans_lt hb)
  exact le_trans (le_of_not_gt fun hh => hm.not_ge (hs r hr hh)) hr'

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨b,hb⟩ := h1
  obtain ⟨c,hc⟩ := h2
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u (1/√2) i| |u (1/√3) i|
  let Q := fun k : ℕ => sInf {j : ℕ | 0 < j ∧ D j < 1/(k:ℝ)}
  let L := fun d i : ℕ => Nat.sqrt (i^2/d)
  let hit := fun i => L 2 i < L 2 (i+1) ∧ L 3 i < L 3 (i+1)
  let T := fun q : ℕ =>
    let S := ∑ i ∈ range q, ∑ j ∈ range q, if hit (Nat.dist i j) then (1:ℕ) else 0
    ((S:ℝ) - (L 2 q * L 3 q : ℕ)) / (8589934592 * q)
  let V := fun q => 2 * ∑ i ∈ range q, Nat.count hit i
  let F := fun q : ℕ => Nat.sqrt ((q*(q-1))^2/6)
  have hz : ¬hit 0 := by decide
  have hd (q : ℕ) : 0 ≤ D q := (abs_nonneg _).trans (le_max_left _ _)
  unfold OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H2_R1.H2
  dsimp only
  rw [arith_return]
  refine ⟨b+c+1,fun K => ⟨1277,le_rfl,Or.inl rfl,?_⟩⟩
  let n := K.log2+1
  let R := (Ioc 1024 K).image Q
  let A := (Ioc 1 (4^n)).filter fun q => D q * Nat.sqrt q < 1
  let E := R.filter fun q => F q < V q ∧ V q ≤ F q + 1277*(q-1)
  have wc : R ⊆ A ∧ 64*(n-11) ≤ 1024*R.card + A.card :=
    window_counts D Q hd (scale_distance _ _) first_properties K
  have hs : E ⊆ A := (filter_subset _ _).trans wc.1
  change 1024*E.card ≤ R.card + 1024*(b+c+1)
  refine finish_count (T:=T) hb (hc n) wc.2 ?_ ?_
  · intro m hm q hq
    obtain ⟨hq',hd'⟩ := mem_filter.mp (hs hq)
    obtain ⟨hp,hu⟩ := mem_Ioc.mp hq'
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp,hu.trans (Nat.pow_le_pow_right (by decide) hm)⟩,hd'⟩
  · intro q hq
    have hq' := (mem_Ioc.mp (mem_filter.mp (hs hq)).1).1
    obtain ⟨_,hl,hu⟩ := mem_filter.mp hq
    exact small_phase hq' (pair_phase_bound hit hz hq' (floor_product q hq') hl hu)

end OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
