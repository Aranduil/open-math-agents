import OMAReductions.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1

-- Reduction oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H2.R1 of step oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H2_R1

open Real Finset
open scoped Classical
open OMA.R_oeis_a346308_R2_H3_R1
open OMA.R_oeis_a346308_R2_H3_R1_H2_R1

/-!
At the first return q for scale k take r = 2^((k-4)/2). Then
q ≤ 1024 r^4. If N counts common jumps before r q, H1 bounds
the error N - r q a b by r/16 for all large k. The plain rectangle
estimate in H1 is suggested by the Kronecker discrepancy result
discussed by Dick, Goda, Larcher, Pillichshammer and Suzuki,
arXiv:2502.06202, pp. 29-30, around (25). Here 1, a, b are
algebraic and linearly independent over the rationals. The Lean proof is conditional.

Write C for the triangular count. Reflection and translation give
Z = 4 r C - 2 (q-1) N as a sum on at most 4 (q/r + 1) columns.
In each column the row constraints are affine. The formulas in
cut_le and row_count evaluate the two endpoints with the strict
edge on the correct side for either sign of the displacement.

H2 concerns seven cosine modes on these boundary data alone.
For X = Z / (52 r q), a missed band c forces 26 |X| ≤ c + 1/8.
The factorization of 4 + P(X) as 32 times a square gives a
nonnegative majorant. Bounding the three cosines from below on
each band pays for all five comparisons with the factor 27/160.
The constant term and the H2 allowance together suffice even on
odd windows of length (n+1)/2. Both estimates remain hypotheses.

Uses joint, obstruct, edge_card, aligned, count_sum, weighted_sum,
sparse_formula and col_count from oeis-a346308.R2.H3.R1 and
round_nearest from oeis-a346308.R2.H3.R1.H2.R1 by @MonMothma1ABY.
-/

private lemma cut_le (e z : ℝ) (he : e ≠ 0) (l : ℕ) :
    (if 0 < e then ⌈z/e⌉₊ else (⌊z/e⌋+1).toNat) ≤ l ↔
      if 0 < e then z ≤ l*e else l*e < z := by
  by_cases h : 0 < e
  · rw [if_pos h, if_pos h, Nat.ceil_le, div_le_iff₀ h]
  rw [if_neg h,if_neg h,← div_lt_iff_of_neg (lt_of_le_of_ne (le_of_not_gt h) he)]
  rw [Int.toNat_le, show (l:ℝ) = ((l:ℤ):ℝ) by norm_cast, ← Int.floor_lt]
  omega

private lemma interval_cut (e z t : ℝ) (he : e ≠ 0) (l : ℕ) :
    let cut := fun (e z : ℝ) => if 0 < e then ⌈z/e⌉₊ else (⌊z/e⌋+1).toNat
    let I := if 0 < e then (cut e (z-t), cut e z) else (cut e z, cut e (z-t))
    ((l:ℝ)*e < z ∧ z ≤ l*e + t) ↔ I.1 ≤ l ∧ l < I.2 := by
  intro cut I
  have f (w : ℝ) : cut e w ≤ l ↔ if 0 < e then w ≤ l*e else l*e < w := cut_le _ _ he _
  dsimp only [I]
  rw [← not_le (b:=l)]
  by_cases h : 0 < e
  · simp only [if_pos h, f, not_le]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  · simp only [if_neg h, f, not_lt]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith


private lemma row_count {q r : ℕ} {a b : ℝ}
    (ha : Irrational a) (hb : Irrational b) (hq : 0 < q) (i : ℕ) :
  let u := fun (t : ℝ) (j : ℕ) => j*t - ⌊j*t+1/2⌋
  let cut := fun (e z : ℝ) => if 0 < e then ⌈z/e⌉₊ else (⌊z/e⌋+1).toNat
  let I := fun (t : ℝ) (i : ℕ) =>
    let e := u t q
    let z := (⌊((i:ℝ)+1)*t+1/16⌋:ℝ) - i*t
    if 0 < e then (cut e (z-t), cut e z) else (cut e z, cut e (z-t))
  let ok := fun (t : ℝ) (l : ℕ) =>
    let x := (i:ℝ)*t+l*u t q
    let j := ⌊((i:ℝ)+1)*t+1/16⌋
    x < j ∧ (j:ℝ) ≤ x+t
  ((range r).filter (fun l => ok a l ∧ ok b l)).card =
    min r (min (I a i).2 (I b i).2) - max (I a i).1 (I b i).1 := by
  intro u cut I ok
  have rule (t : ℝ) (ht : Irrational t) (l : ℕ) :
      ok t l ↔ (I t i).1 ≤ l ∧ l < (I t i).2 := by
    have hn : u t q ≠ 0 := sub_ne_zero.mpr ((ht.natCast_mul hq.ne').ne_int _)
    let z := (⌊((i:ℝ)+1)*t+1/16⌋:ℝ) - i*t
    refine Iff.trans ?_ (interval_cut (u t q) z t hn l)
    dsimp only [ok,z]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  rw [← Nat.card_Ico]
  congr 1
  ext l
  simp only [mem_filter,mem_range,rule a ha,rule b hb,mem_Ico,lt_min_iff,max_le_iff]
  tauto

private lemma box_hit (t : ℝ) (i : ℕ) :
    1-t ≤ Int.fract (i*t) ↔ ⌊i*t⌋ < ⌊(i+1:ℕ)*t⌋ := by
  rw [← Int.add_one_le_iff,Int.le_floor]
  push_cast
  unfold Int.fract
  constructor <;> intro h <;> linarith

private lemma scaled_power {r q K : ℕ} (hr : 2^34*K ≤ r) (h : q ≤ 1024*r^4)
    (x : ℝ) (hx : |x|^6 ≤ (K:ℝ)*((r*q:ℕ):ℝ)) : |x| ≤ (r:ℝ)/16 := by
  have hn : 16^6*(K*(r*q)) ≤ r^6 := by
    calc
      _ ≤ 16^6*(K*(r*(1024*r^4))) := by gcongr
      _ = 2^34*K*r^5 := by ring
      _ ≤ r*r^5 := Nat.mul_le_mul_right _ hr
      _ = _ := by ring
  have hh : (16:ℝ)^6*((K:ℝ)*((r*q:ℕ):ℝ)) ≤ (r:ℝ)^6 := by exact_mod_cast hn
  apply le_of_pow_le_pow_left₀ (n:=6) (by decide) (by positivity)
  rw [div_pow, le_div_iff₀ (by norm_num),mul_comm]
  exact (mul_le_mul_of_nonneg_left hx (by norm_num)).trans hh

private lemma dyadic_power {k q : ℕ} (hq : q ≤ 2^k*2^k) :
    q ≤ 1024*((2:ℕ)^((k-4)/2))^4 := by
  refine hq.trans ?_
  rw [← pow_add,← pow_mul,show (1024:ℕ) = 2^10 by decide, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma first_bounds :
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let Q := fun k : ℕ => sInf {j : ℕ | 0 < j ∧ 2^k * D j < 1}
  let R := fun k : ℕ => (2:ℕ)^((k-4)/2)
  ∀ k ≥ 8, 16 ≤ Q k ∧ Q k ≤ 2^k*2^k ∧
    (∃ h : ℤ, |Q k*a-h| < 1/(16*(R k:ℝ)^2)) ∧
    (∃ h : ℤ, |Q k*b-h| < 1/(16*(R k:ℝ)^2)) := by
  intro a b u D Q R k hk
  obtain ⟨j,hj,hju,⟨h,hh⟩,⟨l,hl⟩⟩ := joint a b (2^k) (by positivity)
  push_cast at hh hl
  have hj' : j ∈ {i : ℕ | 0 < i ∧ 2^k * D i < 1} := by
    refine ⟨hj,(lt_div_iff₀' (show 0 < (2:ℝ)^k by positivity)).mp ?_⟩
    exact max_lt ((round_nearest _ h).trans_lt hh) ((round_nearest _ l).trans_lt hl)
  have hq : Q k ∈ {i : ℕ | 0 < i ∧ 2^k * D i < 1} :=
    Nat.sInf_mem (show {i : ℕ | 0 < i ∧ 2^k * D i < 1}.Nonempty from ⟨j,hj'⟩)
  have hd : D (Q k) < 1/(2:ℝ)^k := (lt_div_iff₀' (by positivity)).mpr hq.2
  have ha : |u a (Q k)| < 1/(2:ℝ)^k := (le_max_left _ _).trans_lt hd
  have hb : |u b (Q k)| < 1/(2:ℝ)^k := (le_max_right _ _).trans_lt hd
  have hr : 16*(R k:ℝ)^2 ≤ (2:ℝ)^k := by
    dsimp only [R]
    push_cast
    rw [← pow_mul, show (16:ℝ) = 2^4 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hrr := one_div_le_one_div_of_le (by dsimp only [R]; positivity) hr
  refine ⟨?_,(Nat.sInf_le hj').trans hju,⟨_,ha.trans_le hrr⟩,⟨_,hb.trans_le hrr⟩⟩
  have hi := irrational_sqrt_natCast_iff.mpr (show ¬ IsSquare (2:ℕ) by decide +kernel)
  apply le_of_lt (obstruct (r:=16) (z:=⌊Q k*a+1/2⌋) hi (by positivity)
    (by norm_num) hq.1 (by decide) ?_)
  push_cast
  exact ha.trans_le ((one_div_le_one_div_of_le (show 0 < (2:ℝ)^8 by positivity)
    (pow_le_pow_right₀ (by norm_num) hk)).trans (by norm_num))

set_option maxHeartbeats 800000 in
private lemma phase_formula {q r : ℕ} (hr : 0 < r) (hq : 0 < q) :
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (j : ℕ) => j*t - ⌊j*t+1/2⌋
  let hit := fun i : ℕ =>
    ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
  let v := fun i => if hit i then (1:ℝ) else 0
  let cut := fun (e z : ℝ) => if 0 < e then ⌈z/e⌉₊ else (⌊z/e⌋+1).toNat
  let near := fun (t : ℝ) (i : ℕ) => |u t i| < 1/(16*(r:ℝ))
  let E := (range q).filter (fun i =>
    (near a i ∨ near a (i+1)) ∨ (near b i ∨ near b (i+1)))
  let I := fun (t : ℝ) (i : ℕ) =>
    let e := u t q
    let z := (⌊((i:ℝ)+1)*t+1/16⌋:ℝ) - i*t
    if 0 < e then (cut e (z-t), cut e z) else (cut e z, cut e (z-t))
  let L := fun i => min r (min (I a i).2 (I b i).2) - max (I a i).1 (I b i).1
  let C := ∑ i ∈ range q with hit i, ((q:ℤ)-1-(i:ℤ))
  (∃ h : ℤ, |q*a-h| < 1/(16*(r:ℝ)^2)) →
  (∃ h : ℤ, |q*b-h| < 1/(16*(r:ℝ)^2)) →
  E.card ≤ 4*(q/r+1) ∧
  (∑ i ∈ E, ((r:ℝ)*((q:ℝ)-1-2*i)*(v i-v (q-1-i)) -
      2*((q:ℝ)-1)*((L i:ℝ)-r*v i))) =
    4*r*(C:ℝ) - 2*((q:ℝ)-1)*Nat.count hit (r*q) := by
  intro a b u hit v cut near E I L C hqa hqb
  let edge := fun (t : ℝ) (j : ℕ) => ∃ z : ℤ, |j*t-z| < 1/(16*(r:ℝ))
  have ed (t j) : near t j ↔ edge t j := by
    constructor
    · exact fun h => ⟨⌊j*t+1/2⌋,h⟩
    · rintro ⟨z,h⟩
      exact (round_nearest _ z).trans_lt h
  have hE : E = (range q).filter (fun i =>
      (edge a i ∨ edge a (i+1)) ∨ (edge b i ∨ edge b (i+1))) := by
    simp only [E, ed]
  refine ⟨by rw [hE]; exact edge_card q r hr, ?_⟩
  have hskip : ∀ i < q, i ∉ E →
      (hit i ↔ hit (q-1-i)) ∧ (∀ l < r, hit (l*q+i) ↔ hit i) := by
    intro i hi h
    rw [hE] at h
    obtain ⟨hn,hm⟩ := not_or.mp (fun he => h (mem_filter.mpr ⟨mem_range.mpr hi,he⟩))
    obtain ⟨ma,sa⟩ := aligned hr hi hqa hn
    obtain ⟨mb,sb⟩ := aligned hr hi hqb hm
    exact ⟨and_congr ma mb,fun l hl => and_congr (sa l hl) (sb l hl)⟩
  have hc : (C:ℝ) = ∑ i ∈ range q, (Nat.count hit i:ℝ) := by
    dsimp only [C]
    push_cast
    simp_rw [count_sum hit]
    rw [weighted_sum, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split <;> simp
  have h := sparse_formula hit r q 0 E (filter_subset _ _) hskip
  simp only [mul_zero,sub_zero, ← hc] at h
  refine Eq.trans ?_ h
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have ha' : a ≤ 3/4 := by
    unfold a
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sqrt_nonneg 2,sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hb' : b ≤ 3/4 := by
    unfold b
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sqrt_nonneg 3,sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have ia : Irrational a := by
    simpa [a,one_div] using (irrational_sqrt_natCast_iff.mpr
      (show ¬ IsSquare (2:ℕ) by decide +kernel)).inv
  have ib : Irrational b := by
    simpa [b,one_div] using (irrational_sqrt_natCast_iff.mpr
      (show ¬ IsSquare (3:ℕ) by decide +kernel)).inv
  refine sum_congr rfl fun i _ => ?_
  have hw : (L i:ℝ)-r*v i = ∑ l ∈ range r, (v (l*q+i)-v i) := by
    have hrow := row_count (r:=r) ia ib hq i
    change _ = L i at hrow
    rw [← hrow]
    exact col_count hr ha ha' hb hb' hqa hqb i
  rw [hw]

private lemma band_transfer {q r C N : ℝ} {F : ℤ} {Z g : ℝ}
    (hq : 16 ≤ q) (hr : 0 < r)
    (hf : F = ⌊q*(q-1)*g⌋)
    (he : |N-r*q*g| ≤ r/16)
    (hz : Z = 4*r*C-2*(q-1)*N)
    (c : ℝ) (hc : |2*C-(F:ℝ)| < c*q) :
    |Z/(52*r*q)| ≤ (c+1/8)/26 := by
  have ht : 0 ≤ q-1 := by linarith
  have hh := abs_le.mp he
  have hs := abs_lt.mp hc
  have h1 := Int.floor_le (q*(q-1)*g)
  have h2 := Int.lt_floor_add_one (q*(q-1)*g)
  rw [← hf] at h1 h2
  have he' := mul_le_mul_of_nonneg_left hh.1 ht
  have he'' := mul_le_mul_of_nonneg_left hh.2 ht
  have hu : 0 < 52*r*q := by
    have : 0 < q := by linarith
    positivity
  rw [abs_div,abs_of_pos hu,div_le_iff₀ hu,hz, abs_le]
  constructor <;> linarith [mul_lt_mul_of_pos_left hs.1 hr, mul_lt_mul_of_pos_left hs.2 hr,
    mul_le_mul_of_nonneg_left h1 hr.le, mul_lt_mul_of_pos_left h2 hr, mul_le_mul_of_nonneg_left hq hr.le]

private lemma aggregate {n : ℕ} (hn : 54 ≤ n) (P : ℕ → ℝ) (b : ℕ → ℕ)
    (hp : (∑ k ∈ Ioc (n/2) n, P k) ≤ 5*(n:ℝ)/3)
    (ht : ∀ k ∈ Ioc (n/2) n, 160*(b k:ℝ) ≤ 27*(4 + P k)) :
    8*(∑ k ∈ Ioc (n/2) n, b k) ≤ 5*n := by
  have h := sum_le_sum ht
  rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Ioc] at h
  have hi : 2*((n-n/2:ℕ):ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show 2*(n-n/2) ≤ n+1 by omega)
  have hn' : 54 ≤ (n:ℝ) := by exact_mod_cast hn
  have h' : 8*(∑ k ∈ Ioc (n/2) n, (b k:ℝ)) ≤ 5*(n:ℝ) := by linarith
  exact_mod_cast h'

private lemma kernel_identity (x : ℝ) :
    4 + (7*cos x + 6*cos (2*x) + 5*cos (3*x) + 4*cos (4*x) +
      3*cos (5*x) + 2*cos (6*x) + cos (7*x)) =
      32 * (cos (x/2) * cos x * cos (2*x))^2 := by
  have h (t : ℝ) : cos t ^ 2 = (1 + cos (2*t))/2 := by rw [cos_two_mul]; ring
  have m (u v : ℝ) : cos (u+v) + cos (u-v) = 2*cos u*cos v := by
    rw [cos_add,cos_sub]; ring
  have h1 := m (2*x) x
  have h2 := m (4*x) x
  have h3 := m (4*x) (2*x)
  have h4 := m (4*x) (3*x)
  rw [show 2*x+x=3*x by ring, show 2*x-x=x by ring] at h1
  rw [show 4*x+x=5*x by ring, show 4*x-x=3*x by ring] at h2
  rw [show 4*x+2*x=6*x by ring, show 4*x-2*x=2*x by ring] at h3
  rw [show 4*x+3*x=7*x by ring, show 4*x-3*x=x by ring] at h4
  rw [mul_pow, mul_pow, h, h, h, show 2*(x/2)=x by ring, show 2*(2*x)=4*x by ring]
  linear_combination 2*(1+cos (4*x))*h1 + 3*h2 + 2*h3 + h4

private lemma cos_lower_aux (t : ℝ) : 1 - t^2/2 ≤ cos t := by
  have hs := sq_le_sq.mpr (abs_sin_le_abs (x:=t/2))
  have ht := cos_two_mul (t/2)
  rw [show 2*(t/2)=t by ring] at ht
  nlinarith [sin_sq_add_cos_sq (t/2)]


private lemma cos_product_lb (x d : ℝ) (hx : |x| ≤ d) (hd : d ≤ 3/5) :
    (1-d^2/8)*(1-d^2/2)*(2*(1-d^2/2)^2-1) ≤ cos (x/2) * cos x * cos (2*x) := by
  have hd0 := (abs_nonneg _).trans hx
  have hh : x^2 ≤ d^2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hd0])
  have h1 : 1-d^2/8 ≤ cos (x/2) := by linarith [cos_lower_aux (x/2)]
  have h2 : 1-d^2/2 ≤ cos x := by linarith [cos_lower_aux x]
  have hp : 4/5 ≤ 1-d^2/2 := by nlinarith
  have h3 : 2*(1-d^2/2)^2-1 ≤ cos (2*x) := by
    rw [cos_two_mul]
    nlinarith
  have h4 : 0 ≤ 2*(1-d^2/2)^2-1 := by nlinarith
  have h5 : 0 ≤ 1-d^2/8 := by linarith
  have h6 : 0 ≤ 1-d^2/2 := by linarith
  exact mul_le_mul (mul_le_mul h1 h2 h6 (h5.trans h1)) h3 h4
    (mul_nonneg (h5.trans h1) (h6.trans h2))

private lemma pass_bound (x d m : ℝ) (hx : |x| ≤ d) (hd : d ≤ 3/5)
    (h0 : 0 ≤ (1-d^2/8)*(1-d^2/2)*(2*(1-d^2/2)^2-1))
    (hr : 160*m ≤ 27*(32*((1-d^2/8)*(1-d^2/2)*(2*(1-d^2/2)^2-1))^2)) :
    160*m ≤ 27*(32*(cos (x/2) * cos x * cos (2*x))^2) :=
  hr.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ h0 (cos_product_lb _ _ hx hd) 2) (by norm_num)) (by norm_num))


set_option maxHeartbeats 550000 in
private lemma five_bands (x : ℝ) (J q : ℤ)
    (hs : ∀ c : ℤ, J < c*q → |x| ≤ ((c:ℝ)+1/8)/26) :
    let b := (({3,4,6,9,13} : Finset ℤ).filter (fun c => J < c*q)).card
    160*(b:ℝ) ≤ 27*(4 + (7*cos x + 6*cos (2*x) + 5*cos (3*x) + 4*cos (4*x) +
      3*cos (5*x) + 2*cos (6*x) + cos (7*x))) := by
  intro b
  rw [kernel_identity]
  let A := ({3,4,6,9,13} : Finset ℤ).filter (fun c => J < c*q)
  change 160*(A.card:ℝ) ≤ _
  have bound (s : Finset ℤ) (m : ℕ) (hm : s.card = m) (h : A ⊆ s) :
      160*(A.card:ℝ) ≤ 160*(m:ℝ) := by
    have := (card_le_card h).trans hm.le
    gcongr
  have mem (c : ℤ) (hc : c ∈ A) :
      (c = 3 ∨ c = 4 ∨ c = 6 ∨ c = 9 ∨ c = 13) ∧ J < c*q := by
    simpa only [A, mem_filter, mem_insert, mem_singleton] using hc
  by_cases h3 : J < 3*q
  · refine (bound {3,4,6,9,13} 5 (by decide) ?_).trans
      (pass_bound x _ _ (hs 3 h3) (by norm_num) (by norm_num) (by norm_num))
    intro z hz
    obtain ⟨he,ht⟩ := mem z hz
    rcases he with rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide
  by_cases h4 : J < 4*q
  · refine (bound {4,6,9,13} 4 (by decide) ?_).trans
      (pass_bound x _ _ (hs 4 h4) (by norm_num) (by norm_num) (by norm_num))
    intro z hz
    obtain ⟨he,ht⟩ := mem z hz
    rcases he with rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide
  by_cases h6 : J < 6*q
  · refine (bound {6,9,13} 3 (by decide) ?_).trans
      (pass_bound x _ _ (hs 6 h6) (by norm_num) (by norm_num) (by norm_num))
    intro z hz
    obtain ⟨he,ht⟩ := mem z hz
    rcases he with rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide
  by_cases h9 : J < 9*q
  · refine (bound {9,13} 2 (by decide) ?_).trans
      (pass_bound x _ _ (hs 9 h9) (by norm_num) (by norm_num) (by norm_num))
    intro z hz
    obtain ⟨he,ht⟩ := mem z hz
    rcases he with rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide
  by_cases h13 : J < 13*q
  · refine (bound {13} 1 (by decide) ?_).trans
      (pass_bound x _ _ (hs 13 h13) (by norm_num) (by norm_num) (by norm_num))
    intro z hz
    obtain ⟨he,ht⟩ := mem z hz
    rcases he with rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide
  have he : A = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨he,ht⟩ := mem z hz
    rcases he with rfl|rfl|rfl|rfl|rfl <;> contradiction
  rw [he,card_empty, Nat.cast_zero,mul_zero]
  positivity

/-- Ordinary unweighted discrepancy for a fixed rectangle. -/
def H1 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let box := fun i : ℕ => 1-a ≤ Int.fract (i*a) ∧ 1-b ≤ Int.fract (i*b)
  ∃ K : ℕ, ∀ m : ℕ, |(Nat.count box m:ℝ) - m*a*b|^6 ≤ (K:ℝ)*m

/-- One upper bound for a trigonometric polynomial on the exceptional columns. -/
def H2 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let Q := fun k : ℕ => sInf {j : ℕ | 0 < j ∧ 2^k * D j < 1}
  let R := fun k : ℕ => (2:ℕ)^((k-4)/2)
  let hit := fun i : ℕ =>
    ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
  let v := fun i => if hit i then (1:ℝ) else 0
  let cut := fun (e z : ℝ) => if 0 < e then ⌈z/e⌉₊ else (⌊z/e⌋+1).toNat
  let X := fun k =>
    let q := Q k
    let r := R k
    let near := fun (t : ℝ) (i : ℕ) => |u t i| < 1/(16*(r:ℝ))
    let E := (range q).filter (fun i =>
      (near a i ∨ near a (i+1)) ∨ (near b i ∨ near b (i+1)))
    let I := fun (t : ℝ) (i : ℕ) =>
      let e := u t q
      let z := (⌊((i:ℝ)+1)*t+1/16⌋:ℝ) - i*t
      if 0 < e then (cut e (z-t), cut e z) else (cut e z, cut e (z-t))
    let L := fun i => min r (min (I a i).2 (I b i).2) - max (I a i).1 (I b i).1
    (∑ i ∈ E, ((r:ℝ)*((q:ℝ)-1-2*i)*(v i-v (q-1-i)) -
      2*((q:ℝ)-1)*((L i:ℝ)-r*v i))) / (52*r*q)
  let P := fun x : ℝ => 7*cos x + 6*cos (2*x) + 5*cos (3*x) + 4*cos (4*x) +
    3*cos (5*x) + 2*cos (6*x) + cos (7*x)
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n → (∑ k ∈ Ioc (n/2) n, P (X k)) ≤ 5*(n:ℝ)/3

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1.H2 := by
  intro hcount hcos
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let Q := fun k : ℕ => sInf {j : ℕ | 0 < j ∧ 2^k * D j < 1}
  let R := fun k : ℕ => (2:ℕ)^((k-4)/2)
  let hit := fun i : ℕ =>
    ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
  let v := fun i => if hit i then (1:ℝ) else 0
  let cut := fun (e z : ℝ) => if 0 < e then ⌈z/e⌉₊ else (⌊z/e⌋+1).toNat
  let X := fun k =>
    let q := Q k
    let r := R k
    let near := fun (t : ℝ) (i : ℕ) => |u t i| < 1/(16*(r:ℝ))
    let E := (range q).filter (fun i =>
      (near a i ∨ near a (i+1)) ∨ (near b i ∨ near b (i+1)))
    let I := fun (t : ℝ) (i : ℕ) =>
      let e := u t q
      let z := (⌊((i:ℝ)+1)*t+1/16⌋:ℝ) - i*t
      if 0 < e then (cut e (z-t), cut e z) else (cut e z, cut e (z-t))
    let L := fun i => min r (min (I a i).2 (I b i).2) - max (I a i).1 (I b i).1
    (∑ i ∈ E, ((r:ℝ)*((q:ℝ)-1-2*i)*(v i-v (q-1-i)) -
      2*((q:ℝ)-1)*((L i:ℝ)-r*v i))) / (52*r*q)
  let P := fun x : ℝ => 7*cos x + 6*cos (2*x) + 5*cos (3*x) + 4*cos (4*x) +
    3*cos (5*x) + 2*cos (6*x) + cos (7*x)
  let C := fun q : ℕ => ∑ i ∈ range q with hit i, ((q:ℤ)-1-(i:ℤ))
  let J := fun q : ℕ => |2*C q - ⌊(q:ℝ)*(q-1)*a*b⌋|
  let bad := fun k => (({3,4,6,9,13} : Finset ℤ).filter (fun c => J (Q k) < c * Q k)).card
  let box := fun i : ℕ => 1-a ≤ Int.fract (i*a) ∧ 1-b ≤ Int.fract (i*b)
  have eqcount (m : ℕ) : Nat.count box m = Nat.count hit m := by
    simp only [box, hit, box_hit]
  change ∃ K : ℕ, ∀ m : ℕ, |(Nat.count box m:ℝ) - m*a*b|^6 ≤ (K:ℝ)*m at hcount
  simp only [eqcount] at hcount
  change ∃ B : ℕ, ∀ n : ℕ, B ≤ n → (∑ k ∈ Ioc (n/2) n, P (X k)) ≤ 5*(n:ℝ)/3 at hcos
  change ∃ B : ℕ, ∀ n : ℕ, B ≤ n → 8*(∑ k ∈ Ioc (n/2) n, bad k) ≤ 5*n
  obtain ⟨A,he⟩ := hcount
  obtain ⟨B,hp⟩ := hcos
  refine ⟨4*(2^34*A)+B+54, fun n hn => ?_⟩
  refine aggregate (by omega) (fun k => P (X k)) bad (hp n (by omega)) ?_
  intro k hk
  have hk' := (mem_Ioc.mp hk).1
  have hb : 16 ≤ Q k ∧ Q k ≤ 2^k*2^k ∧
      (∃ h : ℤ, |Q k*a-h| < 1/(16*(R k:ℝ)^2)) ∧
      (∃ h : ℤ, |Q k*b-h| < 1/(16*(R k:ℝ)^2)) := first_bounds k (by omega)
  obtain ⟨hq,hqu,ha,hb⟩ := hb
  have hqr : 16 ≤ (Q k:ℝ) := by exact_mod_cast hq
  have hr : 0 < R k := by dsimp only [R]; positivity
  have hr' : 0 < (R k:ℝ) := by exact_mod_cast hr
  have hz := (phase_formula (q:=Q k) hr (by omega) ha hb).2
  have hcount' : |(Nat.count hit (R k * Q k):ℝ) - (R k:ℝ)*(Q k:ℝ)*(a*b)| ≤
      (R k:ℝ)/16 := by
    rw [← mul_assoc, ← Nat.cast_mul]
    have hR : 2^34*A ≤ R k := by
      apply (Nat.lt_two_pow_self (n:=2^34*A)).le.trans
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact scaled_power hR (dyadic_power hqu) _ (he _)
  refine five_bands (X k) (J (Q k)) (Q k) ?_
  intro c hc
  have hh : |2*(C (Q k):ℝ) - (⌊(Q k:ℝ)*(Q k-1)*a*b⌋:ℝ)| < (c:ℝ)*Q k := by
    dsimp only [J] at hc
    exact_mod_cast hc
  exact band_transfer hqr hr' (g:=a*b) (by rw [mul_assoc _ a b]) hcount' hz (c:ℝ) hh

end OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H2_R1

