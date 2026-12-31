import OMAReductions.R_oeis_a346308_R2_H3_R1_H2_R1

-- Reduction oeis-a346308.R2.H3.R1.H2.R1.H1.R1 of step oeis-a346308.R2.H3.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1

open OMA.R_oeis_a346308_R2_H3_R1_H2_R1
open Real Finset
open scoped Classical

/-!
Use the first visit Q(k) to the open square of radius 2^(-k).
Write x = 2^k D(Q(k)). We give this visit mass min(2/5, x, 1-x).
A return can occur at several scales. At a fixed denominator q the
uncapped mass is the increase of min(1, 2^k D(q)) from k to k+1.
The increases telescope, and minimality at the first such scale bounds
their sum by the relative improvement w(q).

Let C(q) count common floor jumps with multiplicity q-1-i at index i.
By the triangular identity and control of the individual fractional
parts we have J(q) / q ≤ |W(q)| + 1/10 at the relevant returns, where
J(q) is the absolute difference of 2 C(q) and floor(q(q-1)ab).
Each passed integer threshold among 3,4,6,9,13 accounts for 1/8 in
the normalized sixth power. Each missed test costs at most (2/5)/8.
The resulting lower bound is (5/8)(7n/60) - (1/20)(5n/8) = n/24.

H1 concerns the locations of first visits alone. H2 counts failures
of integer comparisons on the same scales, with no record weights.
Both asymptotic estimates remain open.

Uses joint, count_sum and weighted_sum from the preceding reduction
and weights, round_nearest, centered_count, triangular and frac_control
from the parent, all by @MonMothma1ABY.
-/

private lemma charge_sum (x : ℝ) (hx : 0 ≤ x) (A : Finset ℕ) (a b : ℕ)
    (ha : ∀ i ∈ A, a ≤ i) (hb : ∀ i ∈ A, i < b) (hab : a ≤ b)
    (hu : ∀ i ∈ A, 2^i * x < 1) (hx' : 2^a * x < 1) :
    ∑ i ∈ A, min (2^i*x) (1-2^i*x) ≤ 1-2^a*x := by
  let F := fun i : ℕ => min (2^i*x) 1
  have hm (i : ℕ) : 0 ≤ F (i+1) - F i := by
    dsimp only [F]
    rw [pow_succ]
    exact sub_nonneg.mpr (min_le_min (by nlinarith [show 0 ≤ (2:ℝ)^i * x by positivity]) le_rfl)
  calc
    _ = ∑ i ∈ A, (F (i+1) - F i) := by
      refine sum_congr rfl fun i hi => ?_
      dsimp only [F]
      rw [min_eq_left (hu i hi).le, pow_succ]
      rcases le_total (2^i*2*x) 1 with h|h
      · rw [min_eq_left h, min_eq_left (show 2^i*x ≤ 1-2^i*x by linarith)]
        ring
      rw [min_eq_right h, min_eq_right (show 1-2^i*x ≤ 2^i*x by linarith)]
    _ ≤ ∑ i ∈ Ico a b, (F (i+1) - F i) :=
      sum_le_sum_of_subset_of_nonneg (fun i hi => mem_Ico.mpr ⟨ha i hi,hb i hi⟩)
        (fun i _ _ => hm i)
    _ = F b - F a := sum_Ico_sub F hab
    _ ≤ 1-2^a*x := by
      dsimp only [F]
      rw [min_eq_left hx'.le]
      gcongr
      exact min_le_right _ _

private lemma charge_fiber (D : ℕ → ℝ) (Q : ℕ → ℕ)
    (hd : ∀ i, 0 ≤ D i)
    (hit : ∀ k, 2^k * D (Q k) < 1)
    (early : ∀ k j, 0 < j → j < Q k → 1 ≤ 2^k * D j) :
    let w := fun q : ℕ => if h : (Ico 1 q).Nonempty then
      (Ico 1 q).inf' h (fun j => max 0 (D j - D q) / D j) else (0:ℝ)
    ∀ (A : Finset ℕ) (q : ℕ), 1 < q → (∀ k ∈ A, Q k = q) → 0 ≤ w q →
      ∑ k ∈ A, min (2^k*D q) (1-2^k*D q) ≤ w q := by
  intro w A q hq hA hw
  rcases A.eq_empty_or_nonempty with he|hne
  · simpa [he] using hw
  let a := A.min' hne
  let b := A.max' hne + 1
  have ha : a ∈ A := A.min'_mem hne
  have lo (k) (hk : k ∈ A) : a ≤ k := A.min'_le k hk
  have hi (k) (hk : k ∈ A) : k < b := Nat.lt_succ_of_le (A.le_max' k hk)
  have hu (k) (hk : k ∈ A) : 2^k * D q < 1 := by rw [← hA k hk]; exact hit k
  refine (charge_sum _ (hd q) A a b lo hi (hi a ha).le hu (hu a ha)).trans ?_
  have hs : (Ico 1 q).Nonempty := ⟨1,mem_Ico.mpr ⟨le_rfl,hq⟩⟩
  dsimp only [w]
  rw [dif_pos hs]
  refine le_inf' hs _ fun j hj => ?_
  rw [mem_Ico] at hj
  have he := early a j hj.1 (by rw [hA a ha]; exact hj.2)
  have hp : 0 < D j := pos_of_mul_pos_right (by linarith : 0 < 2^a * D j) (by positivity)
  rw [le_div_iff₀ hp]
  refine le_trans ?_ (le_max_right _ _)
  nlinarith [mul_le_mul_of_nonneg_right he (hd q)]

private lemma power_test (x : ℝ) {q J : ℤ} (hq : 0 < q)
    (he : (J:ℝ) ≤ q * (|x| + 1/10)) {c : ℤ} {r : ℝ}
    (hc : 1 ≤ c) (hr : r ≤ (((c:ℝ) - 1/10) / (1 + (c - 1/10:ℝ)))^6)
    (h : c*q ≤ J) : r ≤ (x / (1 + |x|))^6 := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hc' : 1 ≤ (c:ℝ) := by exact_mod_cast hc
  have h' : (c:ℝ) * q ≤ (J:ℝ) := by exact_mod_cast h
  have hz : (c:ℝ) - 1/10 ≤ |x| := by
    apply le_of_mul_le_mul_left _ hq'
    linarith
  rw [← Even.pow_abs (show Even 6 by decide), abs_div, abs_of_pos (show 0 < 1 + |x| by positivity)]
  refine hr.trans (pow_le_pow_left₀ (by exact div_nonneg (by linarith) (by linarith)) ?_ 6)
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  linarith

set_option maxHeartbeats 600000 in
private lemma five_tests (x : ℝ) {q J : ℤ} (hq : 0 < q)
    (he : (J:ℝ) ≤ q * (|x| + 1/10)) :
    let b := (({3,4,6,9,13} : Finset ℤ).filter (fun c => J < c*q)).card
    5 ≤ 8 * (x / (1 + |x|))^6 + (b : ℝ) := by
  intro b
  have hb : (b : ℝ) =
      ((if J < 3*q then (1:ℝ) else 0) +
      ((if J < 4*q then (1:ℝ) else 0) +
      ((if J < 6*q then (1:ℝ) else 0) +
      ((if J < 9*q then (1:ℝ) else 0) +
      (if J < 13*q then (1:ℝ) else 0))))) := by
    dsimp only [b]
    rw [← sum_boole]
    simp only [sum_insert (show (3:ℤ) ∉ ({4,6,9,13} : Finset ℤ) by decide),
      sum_insert (show (4:ℤ) ∉ ({6,9,13} : Finset ℤ) by decide),
      sum_insert (show (6:ℤ) ∉ ({9,13} : Finset ℤ) by decide),
      sum_insert (show (9:ℤ) ∉ ({13} : Finset ℤ) by decide), sum_singleton]
  rw [hb]
  by_cases h3 : J < 3*q
  · rw [if_pos h3,
        if_pos (show J < 4*q by omega),
        if_pos (show J < 6*q by omega),
        if_pos (show J < 9*q by omega),
        if_pos (show J < 13*q by omega)]
    linarith [show 0 ≤ (x / (1 + |x|))^6 by positivity]
  rw [if_neg h3]
  by_cases h4 : J < 4*q
  · rw [if_pos h4,
        if_pos (show J < 6*q by omega),
        if_pos (show J < 9*q by omega),
        if_pos (show J < 13*q by omega)]
    linarith [power_test x hq he (r:=1/8) (c:=3) (by decide) (by norm_num) (by omega)]
  rw [if_neg h4]
  by_cases h6 : J < 6*q
  · rw [if_pos h6,
        if_pos (show J < 9*q by omega),
        if_pos (show J < 13*q by omega)]
    linarith [power_test x hq he (r:=2/8) (c:=4) (by decide) (by norm_num) (by omega)]
  rw [if_neg h6]
  by_cases h9 : J < 9*q
  · rw [if_pos h9,
        if_pos (show J < 13*q by omega)]
    linarith [power_test x hq he (r:=3/8) (c:=6) (by decide) (by norm_num) (by omega)]
  rw [if_neg h9]
  by_cases h13 : J < 13*q
  · rw [if_pos h13]
    linarith [power_test x hq he (r:=4/8) (c:=9) (by decide) (by norm_num) (by omega)]
  rw [if_neg h13]
  linarith [power_test x hq he (r:=5/8) (c:=13) (by decide) (by norm_num) (by omega)]

private lemma discrepancy_scalar {q a b T A B : ℝ} {C : ℤ}
    (hq : 1024 < q) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (he : 2 * (C:ℝ) = 2*T + q*(q-1)*a*b - 2*a*B - 2*b*A)
    (haS : |2*A - (q-1)| ≤ 9*((q-1)/32^2))
    (hbS : |2*B - (q-1)| ≤ 9*((q-1)/32^2)) :
    let W := 2*T/(q-1) - (a+b)
    ((|2*C - ⌊q*(q-1)*a*b⌋|:ℤ):ℝ) ≤ q * (|W| + 1/10) := by
  intro W
  let Z := q*(q-1)*a*b
  have hq' : 0 < q-1 := by linarith
  have hw : (q-1)*W = 2*T - (q-1)*(a+b) := by
    dsimp only [W]
    rw [mul_sub, mul_div_cancel₀ _ hq'.ne']
  have hza := Int.floor_le Z
  have hzb := Int.lt_floor_add_one Z
  have hsa : |b * (2*A - (q-1))| ≤ 9*((q-1)/32^2) := by
    rw [abs_mul, abs_of_pos hb]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb'.le).trans haS
  have hsb : |a * (2*B - (q-1))| ≤ 9*((q-1)/32^2) := by
    rw [abs_mul, abs_of_pos ha]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha'.le).trans hbS
  have hsw : |(q-1)*W| ≤ q*|W| := by
    rw [abs_mul, abs_of_pos hq']
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  rw [abs_le] at hsa hsb hsw
  push_cast
  dsimp only [Z] at hza hzb
  rw [abs_le]
  constructor <;> linarith
 
private lemma transfer_sum (D : ℕ → ℝ) (Q : ℕ → ℕ)
    (hd : ∀ i, 0 ≤ D i)
    (hit : ∀ k, 2^k * D (Q k) < 1)
    (early : ∀ k j, 0 < j → j < Q k → 1 ≤ 2^k * D j) :
    let w := fun q : ℕ => if h : (Ico 1 q).Nonempty then
      (Ico 1 q).inf' h (fun j => max 0 (D j - D q) / D j) else (0:ℝ)
    let f := fun k => min (2/5) (min (2^k*D (Q k)) (1-2^k*D (Q k)))
    ∀ (S E : Finset ℕ) (W : ℕ → ℝ) (b : ℕ → ℕ), (∀ q, 0 ≤ w q) →
      (∀ q ∈ E, 1 < q) → (∀ k ∈ S, Q k ∈ E) →
      (∀ k ∈ S, 5 ≤ 8 * (W (Q k)/(1+|W (Q k)|))^6 + (b k : ℝ)) →
      5 * (∑ k ∈ S, f k) ≤
        8 * (∑ q ∈ E, w q * (W q / (1+|W q|))^6) + 2/5 * ∑ k ∈ S, (b k:ℝ) := by
  intro w f S E W b hw hE hS hW
  let g := fun q => (W q / (1+|W q|))^6
  have h1 : (∑ k ∈ S, f k * g (Q k)) ≤ ∑ q ∈ E, w q * g q := by
    rw [← sum_fiberwise_of_maps_to hS]
    refine sum_le_sum fun q hq => ?_
    let A := S.filter (fun k => Q k = q)
    have hA (k : ℕ) (hk : k ∈ A) : Q k = q := (mem_filter.mp hk).2
    have h2 : ∑ k ∈ A, min (2^k*D q) (1-2^k*D q) ≤ w q :=
      charge_fiber D Q hd hit early A q (hE q hq) hA (hw q)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (show 0 ≤ g q by dsimp [g]; positivity))
    rw [sum_mul]
    refine sum_le_sum fun k hk => ?_
    dsimp only [f]
    rw [hA k hk]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by dsimp [g]; positivity)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 8 by norm_num)) le_rfl)
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  have h0 : 0 ≤ f k := le_min (by norm_num)
    (le_min (mul_nonneg (by positivity) (hd _)) (sub_nonneg.mpr (hit k).le))
  have h2 : f k ≤ 2/5 := min_le_left _ _
  have h3 : 5 ≤ 8*g (Q k) + (b k:ℝ) := hW k hk
  nlinarith [mul_le_mul_of_nonneg_right h3 h0,
    mul_le_mul_of_nonneg_right h2 (show 0 ≤ (b k:ℝ) by positivity)]

private lemma dyadic_returns (a b : ℝ) :
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let Q := fun k : ℕ => sInf {j : ℕ | 0 < j ∧ 2^k * D j < 1}
  ∀ k, Q k ≤ 2^(k+k) ∧ 2^k * D (Q k) < 1 ∧
    ∀ j, 0 < j → j < Q k → 1 ≤ 2^k * D j := by
  intro u D Q k
  obtain ⟨q,hq,hb,⟨z,hz⟩,⟨v,hv⟩⟩ := OMA.R_oeis_a346308_R2_H3_R1.joint a b (2^k) (by positivity)
  push_cast at hz hv
  have hq' : q ∈ {j : ℕ | 0 < j ∧ 2^k * D j < 1} := by
    refine ⟨hq, (lt_div_iff₀' (by positivity : 0 < (2:ℝ)^k)).mp ?_⟩
    exact max_lt ((round_nearest (q*a) z).trans_lt hz) ((round_nearest (q*b) v).trans_lt hv)
  have h : Q k ∈ {j : ℕ | 0 < j ∧ 2^k * D j < 1} :=
    Nat.sInf_mem (show {j : ℕ | 0 < j ∧ 2^k * D j < 1}.Nonempty from ⟨q,hq'⟩)
  rw [pow_add]
  refine ⟨(Nat.sInf_le hq').trans hb,h.2,?_⟩
  intro j hj he
  by_contra! hlt
  exact he.not_ge (Nat.sInf_le (show j ∈ {i : ℕ | 0 < i ∧ 2^k*D i < 1} from ⟨hj,hlt⟩))

private lemma compare_counts {a b : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) :
  let hit := fun i : ℕ =>
    ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
  let C := fun q : ℕ => ∑ i ∈ range q with hit i, ((q:ℤ)-1-(i:ℤ))
  let J := fun q : ℕ => |2*C q - ⌊(q:ℝ)*(q-1)*a*b⌋|
  let X := fun (t : ℝ) (i : ℕ) => Int.fract (i*t)
  let d := fun (t : ℝ) (i : ℕ) => X t (i+1) - X t i
  let T := fun n => ∑ i ∈ range n, d a i * d b i
  let W := fun q : ℕ => 2*(∑ i ∈ range q, T i) / ((q:ℝ)-1) - (a+b)
  ∀ q : ℕ, 1024 < q →
    |2 * (∑ i ∈ range q, X a i) - ((q:ℝ)-1)| ≤ 9*(((q:ℝ)-1)/32^2) →
    |2 * (∑ i ∈ range q, X b i) - ((q:ℝ)-1)| ≤ 9*(((q:ℝ)-1)/32^2) →
    (J q:ℝ) ≤ q * (|W q| + 1/10) := by
  intro hit C J X d T W q hq hsa hsb
  have hc (i : ℕ) : (Nat.count hit i:ℝ) =
      T i + i*a*b - a*X b i - b*X a i := centered_count ha ha' hb hb' i
  have hc' : (C q:ℝ) = ∑ i ∈ range q, (Nat.count hit i:ℝ) := by
    dsimp only [C]
    push_cast
    simp_rw [OMA.R_oeis_a346308_R2_H3_R1.count_sum hit]
    rw [OMA.R_oeis_a346308_R2_H3_R1.weighted_sum, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split <;> simp
  have hsum : (C q:ℝ) = (∑ i ∈ range q, T i) + (∑ i ∈ range q, (i:ℝ))*a*b -
      a*(∑ i ∈ range q, X b i) - b*(∑ i ∈ range q, X a i) := by
    rw [hc']
    simp_rw [hc, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← Finset.mul_sum]
  have ht := triangular q (by omega)
  have hq' : 1024 < (q:ℝ) := by exact_mod_cast hq
  apply discrepancy_scalar (T:=∑ i ∈ range q, T i) (C:=C q) hq' ha ha' hb hb' _ hsa hsb
  rw [hsum]
  linear_combination a*b * ht

private lemma near_fractions {d q k : ℕ} (hir : Irrational (√(d:ℝ)))
    (hd : 0 < √(d:ℝ)) (hd' : √(d:ℝ) ≤ 2) (hq : 1024 < q)
    (hk : 14 ≤ k) {z : ℤ} (h : 2^k * |q*(1/√(d:ℝ)) - z| < 1) :
    |2 * (∑ i ∈ range q, Int.fract (i*(1/√(d:ℝ)))) - ((q:ℝ)-1)| ≤
      9*(((q:ℝ)-1)/32^2) := by
  have hk' : 16 * (32:ℝ)^2 ≤ 2^k := by
    calc
      _ = (2:ℝ)^14 := by norm_num
      _ ≤ _ := by gcongr; norm_num
  have he : |q*(1/√(d:ℝ))-z| < 1/(16*(32:ℝ)^2) := by
    rw [lt_div_iff₀' (by norm_num : 0 < 16*(32:ℝ)^2)]
    exact (mul_le_mul_of_nonneg_right hk' (abs_nonneg _)).trans_lt h
  have hf := frac_control (q:=q) (r:=32) hir hd hd' (by decide)
    (by norm_num; exact hq) ⟨z,by push_cast; exact he⟩
  push_cast at hf
  exact hf

/-- Depth of the first simultaneous hit inside each dyadic square. -/
def H1 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let Q := fun k : ℕ => sInf {j : ℕ | 0 < j ∧ 2^k * D j < 1}
  let x := fun k : ℕ => 2^k * D (Q k)
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    7*(n:ℝ)/60 ≤ ∑ k ∈ Ioc (n/2) n with 2^n < Q k, min (2/5) (min (x k) (1-x k))

/-- Count of the five integer bands containing the signed triangular count error. -/
def H2 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let Q := fun k : ℕ => sInf {j : ℕ | 0 < j ∧ 2^k * D j < 1}
  let hit := fun i : ℕ =>
    ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
  let C := fun q : ℕ => ∑ i ∈ range q with hit i, ((q:ℤ)-1-(i:ℤ))
  let J := fun q : ℕ => |2*C q - ⌊(q:ℝ)*(q-1)*a*b⌋|
  let bad := fun k => (({3,4,6,9,13} : Finset ℤ).filter (fun c => J (Q k) < c * Q k)).card
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n → 8 * (∑ k ∈ Ioc (n/2) n, bad k) ≤ 5*n

set_option maxHeartbeats 1300000 in
theorem main : H1 → H2 → OMA.R_oeis_a346308_R2_H3_R1_H2_R1.H1 := by
  intro hdep hband
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let Q := fun k : ℕ => sInf {j : ℕ | 0 < j ∧ 2^k * D j < 1}
  let hit := fun i : ℕ =>
    ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
  let C := fun q : ℕ => ∑ i ∈ range q with hit i, ((q:ℤ)-1-(i:ℤ))
  let J := fun q : ℕ => |2*C q - ⌊(q:ℝ)*(q-1)*a*b⌋|
  let bad := fun k => (({3,4,6,9,13} : Finset ℤ).filter (fun c => J (Q k) < c * Q k)).card
  let X := fun (t : ℝ) (i : ℕ) => Int.fract (i*t)
  let d := fun (t : ℝ) (i : ℕ) => X t (i+1) - X t i
  let T := fun n => ∑ i ∈ range n, d a i * d b i
  let W := fun q : ℕ => 2*(∑ i ∈ range q, T i) / ((q:ℝ)-1) - (a+b)
  let w := fun q : ℕ => if h : (Ico 1 q).Nonempty then
    (Ico 1 q).inf' h (fun j => max 0 (D j - D q) / D j) else (0:ℝ)
  let f := fun k => min (2/5) (min (2^k*D (Q k)) (1-2^k*D (Q k)))
  let S := fun n : ℕ => (Ioc (n/2) n).filter (fun k => 2^n < Q k)
  change ∃ B : ℕ, ∀ n : ℕ, B ≤ n → 7*(n:ℝ)/60 ≤ ∑ k ∈ S n, f k at hdep
  change ∃ B : ℕ, ∀ n : ℕ, B ≤ n → 8 * (∑ k ∈ Ioc (n/2) n, bad k) ≤ 5*n at hband
  change ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    (n:ℝ)/24 ≤ ∑ q ∈ Ioc (2^n) (2^(n+n)), w q * (W q / (1+|W q|))^6
  obtain ⟨N,hN⟩ := hdep
  obtain ⟨M,hM⟩ := hband
  refine ⟨N+M+32,fun n hn => ?_⟩
  have h1 := hN n (by omega)
  have h2 : 8 * (∑ k ∈ S n, bad k) ≤ 5*n := by
    apply le_trans _ (hM n (by omega))
    exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun i _ _ => Nat.zero_le _))
  have h2' : 8 * (∑ k ∈ S n, (bad k:ℝ)) ≤ 5*(n:ℝ) := by exact_mod_cast h2
  have hd (i : ℕ) : 0 ≤ D i := (abs_nonneg _).trans (le_max_left _ _)
  have hw (i : ℕ) : 0 ≤ w i := (weights D hd i).1
  have ht (k) : Q k ≤ 2^(k+k) ∧ 2^k * D (Q k) < 1 ∧
      ∀ j, 0 < j → j < Q k → 1 ≤ 2^k * D j := dyadic_returns a b k
  have hpow : 1024 ≤ (2:ℕ)^n := by
    calc
      _ = 2^10 := by norm_num
      _ ≤ _ := by gcongr <;> omega
  let E : Finset ℕ := Ioc (2^n) (2^(n+n))
  have hE (q : ℕ) (hq : q ∈ E) : 1 < q := by
    have := (mem_Ioc.mp hq).1
    omega
  have hS (k : ℕ) (hk : k ∈ S n) : Q k ∈ E := by
    obtain ⟨hk,he⟩ := mem_filter.mp hk
    have hkn := (mem_Ioc.mp hk).2
    refine mem_Ioc.mpr ⟨he,(ht k).1.trans ?_⟩
    gcongr
    omega
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb : 0 < b := by dsimp only [b]; positivity
  have ha' : a < 1 := (div_lt_one (by positivity : 0 < √2)).mpr
    (by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)])
  have hb' : b < 1 := (div_lt_one (by positivity : 0 < √3)).mpr
    (by nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)])
  have test (k : ℕ) (hk : k ∈ S n) :
      5 ≤ 8 * (W (Q k) / (1+|W (Q k)|))^6 + (bad k:ℝ) := by
    obtain ⟨hk,he⟩ := mem_filter.mp hk
    have hk' : 14 ≤ k := by have := (mem_Ioc.mp hk).1; omega
    have hq : 1024 < Q k := lt_of_le_of_lt hpow he
    have qa : 2^k * |u a (Q k)| < 1 :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans_lt (ht k).2.1
    have qb : 2^k * |u b (Q k)| < 1 :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans_lt (ht k).2.1
    have hir2 := irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (2:ℕ) by decide +kernel)
    have hir3 := irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (3:ℕ) by decide +kernel)
    have fa := near_fractions hir2 (by positivity) (by norm_num) hq hk'
      (z:=⌊(Q k:ℝ)*a+1/2⌋) (by push_cast; exact qa)
    have fb := near_fractions hir3 (by positivity)
      (by push_cast; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]) hq hk'
      (z:=⌊(Q k:ℝ)*b+1/2⌋) (by push_cast; exact qb)
    push_cast at fa fb
    have hj : (J (Q k):ℝ) ≤ (Q k:ℝ) * (|W (Q k)| + 1/10) :=
      compare_counts ha ha' hb hb' (Q k) hq fa fb
    have hi : 0 < (Q k:ℤ) := by omega
    have hg := five_tests (W (Q k)) hi (J:=J (Q k)) (by push_cast; exact hj)
    exact hg
  have h3 : 5 * (∑ k ∈ S n, f k) ≤
      8 * (∑ q ∈ E, w q * (W q / (1+|W q|))^6) + 2/5 * ∑ k ∈ S n, (bad k:ℝ) :=
    transfer_sum D Q hd (fun k => (ht k).2.1) (fun k => (ht k).2.2) (S n) E W bad hw hE hS test
  change (n:ℝ)/24 ≤ ∑ q ∈ E, w q * (W q / (1+|W q|))^6
  linarith

end OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1
