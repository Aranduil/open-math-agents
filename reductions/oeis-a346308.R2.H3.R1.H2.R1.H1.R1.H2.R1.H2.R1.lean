import OMAReductions.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H2_R1

-- Reduction oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1 of step oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
For the least return q at scale k and r = 2^((k-4)/2), let N be the number
of common jumps in [0,rq) and C the triangular count up to q. The row formula
of @MonMothma1ABY gives X = (4rC - 2(q-1)N)/(52rq). Set
Y = (2C/q - (q-1)ab)/26. The ordinary count bound H2 gives
|Y - X| at most 1/3328. The value of Y depends on q alone.

The polynomial is 16(1+c)c²(2c²-1)² - 4 with c = cos X.
We bound the sidelobes and use three thresholds on the central lobe.
Exceeding each threshold forces floor(15 Y / π) into the corresponding
interval [-j,j) modulo 30 for j = 1,2,3. This also handles
negative phases and intervals wrapping through zero.

H1 lets us omit at most n/256 initial scales. The rest have
2^n < q ≤ 2^(2n). Let M(q) be the largest simultaneous depth attained
by denominators at most q, capped at q. For each such denominator all
its first-return scales lie in (M(q-1), M(q)]. We therefore count
marked increases of M, testing one residue per denominator.
The resulting upper bound divided by n is
-1 + 30/256 + ((19/2)·3 + 14·2 + 13/2)/25 < 5/3.

H1 is suggested by Schmidt's simultaneous approximation theorem
(Acta Math. 119, DOI 10.1007/BF02392078), H2 by the Kronecker
discrepancy estimate around (25) in Dick et al., arXiv:2502.06202.
H3 is a separate arithmetic estimate on weighted record counts.
Its allowance is j n / 25. Uniform residues on a total depth gain
of n/2 would give j n / 30. This heuristic is only motivation.
All three estimates remain hypotheses.
-/

open Real Finset
open scoped Classical
open OMA.R_oeis_a346308_R2_H3_R1
open OMA.R_oeis_a346308_R2_H3_R1_H2_R1

private lemma small_error {q r N g : ℝ} (hr : 0 < r) (hq : q ≤ 1024*r^4)
    (he : 1024*(128*|N-r*q*g|)^5 ≤ r*q) :
    |N-r*q*g| ≤ r/128 := by
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 128)]
  apply le_of_pow_le_pow_left₀ (n:=5) (by decide) hr.le
  linarith [mul_le_mul_of_nonneg_left hq hr.le]

private lemma phase_error {q r C N g x : ℝ} (hq : 64 ≤ q) (hr : 0 < r)
    (hx : x = (4*r*C - 2*(q-1)*N)/(52*r*q))
    (he : |N-r*q*g| ≤ r/128) :
    |(2*C/q-(q-1)*g)/26 - x| ≤ 1/3328 := by
  have hq0 : 0 < q := by linarith
  have ht : 0 ≤ q-1 := by linarith
  have e : (2*C/q-(q-1)*g)/26 - x = (q-1)*(N-r*q*g)/(26*r*q) := by
    rw [hx]
    field_simp
    ring
  rw [e, abs_div, abs_mul, abs_of_nonneg ht, abs_of_pos (by positivity : 0 < 26*r*q)]
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left he ht]

private lemma cap_power (k : ℕ) (hk : 8 ≤ k) : 16*k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

-- Adapted from @MonMothma1ABY, reductions/oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H2.R1.lean
-- https://github.com/lefttosolve2/open-math-agents/pull/413924
private lemma dyadic_power {k q : ℕ} (hq : q ≤ 2^k*2^k) :
    q ≤ 1024*((2:ℕ)^((k-4)/2))^4 := by
  refine hq.trans ?_
  rw [← pow_add,← pow_mul,show (1024:ℕ) = 2^10 by decide, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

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

private lemma first_bounds :
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let Q := fun k : ℕ => sInf {j : ℕ | 0 < j ∧ 2^k * D j < 1}
  let R := fun k : ℕ => (2:ℕ)^((k-4)/2)
  ∀ k ≥ 8, k ≤ Q k ∧ 2^k * D (Q k) < 1 ∧ Q k ≤ 2^k*2^k ∧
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
  refine ⟨?_,hq.2,(Nat.sInf_le hj').trans hju,⟨_,ha.trans_le hrr⟩,⟨_,hb.trans_le hrr⟩⟩
  have hi := irrational_sqrt_natCast_iff.mpr (show ¬ IsSquare (2:ℕ) by decide +kernel)
  have hk' : 0 < k := by omega
  apply le_of_lt (obstruct (r:=k) (z:=⌊Q k*a+1/2⌋) hi (by positivity)
    (by norm_num) hq.1 hk' ?_)
  push_cast
  have hh : 16*(k:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast cap_power k hk
  exact ha.trans_le ((one_div_le_one_div_of_le (by positivity) hh).trans
    (by gcongr; norm_num))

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

private lemma cosine_upper (x : ℝ) :
    7*cos x + 6*cos (2*x) + 5*cos (3*x) + 4*cos (4*x) +
      3*cos (5*x) + 2*cos (6*x) + cos (7*x) =
    16*(1+cos x)*cos x^2*(2*cos x^2-1)^2 - 4 := by
  have h := kernel_identity x
  have h' : cos (x/2)^2 = (1+cos x)/2 := by
    have ht := cos_two_mul (x/2)
    rw [show 2*(x/2)=x by ring] at ht
    linarith
  rw [mul_pow, mul_pow, h', cos_two_mul x] at h
  rw [cos_two_mul x]
  linear_combination h

private lemma small_square (u : ℝ) (hu : u ≤ 1/2) :
    u*(2*u-1)^2 ≤ 2/27 := by
  nlinarith [mul_nonneg (show 0 ≤ 2/3-u by linarith) (sq_nonneg (u-1/6))]

private lemma low_sidelobe (x : ℝ) (hx : -1 ≤ x) (hu : x ≤ 81/100) :
    16*(1+x)*x^2*(2*x^2-1)^2 ≤ 2 := by
  have pos : 0 ≤ 1+x := by linarith
  by_cases hlo : x^2 ≤ 1/2
  · by_cases ht : x ≤ 2/3
    · rw [mul_assoc (16*(1+x))]
      nlinarith [mul_le_mul_of_nonneg_left (small_square (x^2) hlo) pos]
    have h : (2*x^2-1)^2 ≤ (1/9:ℝ)^2 := by
      rw [sq_le_sq,abs_of_pos (show (0:ℝ)<1/9 by norm_num),abs_le]
      constructor <;> nlinarith
    refine le_trans (b:=16*(1+81/100)*(1/2)*(1/9:ℝ)^2) ?_ (by norm_num)
    gcongr
  have hpos : 0 ≤ 2*x^2-1 := by linarith
  by_cases hn : x ≤ -(7/8)
  · have hh : x^2 ≤ 1 := by nlinarith
    have hl : 2*x^2-1 ≤ 1 := by linarith
    refine le_trans (b:=16*(1+ -(7/8))*1*(1:ℝ)^2) ?_ (by norm_num)
    gcongr
  by_cases hp : x < 0
  · have he : x ≤ -(7/10) := by nlinarith
    have hh : x^2 ≤ (7/8:ℝ)^2 := by nlinarith
    have hl : 2*x^2-1 ≤ 2*(7/8:ℝ)^2-1 := by linarith
    refine le_trans (b:=16*(1+ -(7/10))*(7/8)^2*(2*(7/8:ℝ)^2-1)^2) ?_ (by norm_num)
    gcongr
  have h0 : 0 ≤ x := le_of_not_gt hp
  refine le_trans (b:=16*(1+81/100)*(81/100)^2*(2*(81/100:ℝ)^2-1)^2) ?_ (by norm_num)
  gcongr

private lemma high_arc (x c : ℝ) (hl : 81/100 ≤ x) (hu : x ≤ c) :
    16*(1+x)*x^2*(2*x^2-1)^2 ≤ 16*(1+c)*c^2*(2*c^2-1)^2 := by
  have h : 0 ≤ x := by linarith
  have hc : 0 ≤ c := h.trans hu
  have h' : 0 ≤ 2*x^2-1 := by nlinarith
  gcongr

private lemma envelope (x : ℝ) (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    16*(1+x)*x^2*(2*x^2-1)^2 - 4 ≤
      -2 + (if 81/100 < x then 19/2 else 0) + (if 9139/10000 < x then 14 else 0)
        + (if 9789/10000 < x then 13/2 else 0) := by
  split_ifs with a b c <;> try linarith
  · have := high_arc x 1 a.le h2
    norm_num at this
    linarith
  · have := high_arc x _ a.le (le_of_not_gt c)
    norm_num at this
    linarith
  · have := high_arc x _ a.le (le_of_not_gt b)
    norm_num at this
    linarith
  · linarith [low_sidelobe x h1 (le_of_not_gt a)]
private lemma arc_bound (d y : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1) (hy : |y| ≤ π)
    (h : d ≤ |y|) : cos y ≤ 1 - 2*(d/2-(d/2)^3/6)^2 := by
  rw [← Real.cos_abs]
  refine (cos_le_cos_of_nonneg_of_le_pi hd hy h).trans ?_
  have hpos : 0 ≤ d/2-(d/2)^3/6 := by
    have hh : (d/2)^3 ≤ d/2 := pow_le_of_le_one (by positivity) (by linarith) (by decide)
    linarith
  have hh := pow_le_pow_left₀ hpos (Real.sin_ge_sub_cube (show 0 ≤ d/2 by positivity)) 2
  have ht := Real.cos_two_mul (d/2)
  rw [show 2*(d/2)=d by ring] at ht
  linarith [Real.sin_sq_add_cos_sq (d/2)]

private lemma nearest_phase (x : ℝ) : ∃ m : ℤ, |x - m*(2*π)| ≤ π := by
  let m := ⌊x/(2*π)+1/2⌋
  have lo : (m:ℝ) ≤ x/(2*π)+1/2 := Int.floor_le _
  have hi : x/(2*π)+1/2 < (m:ℝ) + 1 := Int.lt_floor_add_one _
  have hl := (le_div_iff₀ (show (0:ℝ)<2*π by positivity)).mp
    (show (m:ℝ)-1/2 ≤ x/(2*π) by linarith)
  have hu := (div_lt_iff₀ (show (0:ℝ)<2*π by positivity)).mp
    (show x/(2*π)<(m:ℝ)+1/2 by linarith)
  refine ⟨m,abs_le.mpr ?_⟩
  constructor <;> linarith

private lemma residue {y : ℝ} {m : ℤ} {j : ℕ} (h : |y-m*(2*π)| < (j:ℝ)*π/15) :
    (⌊15*y/π⌋+(j:ℤ)) % 30 < 2*(j:ℤ) := by
  have hl : ((30*m-(j:ℤ):ℤ):ℝ) ≤ 15*y/π := by
    rw [le_div_iff₀ pi_pos]
    push_cast
    linarith [(abs_lt.mp h).1]
  have hu : 15*y/π < ((30*m+(j:ℤ):ℤ):ℝ) := by
    rw [div_lt_iff₀ pi_pos]
    push_cast
    linarith [(abs_lt.mp h).2]
  have a := Int.le_floor.mpr hl
  have b := Int.floor_lt.mpr hu
  omega

private lemma arc_test {x y : ℝ} {m : ℤ} {d t : ℝ} {j : ℕ}
    (he : |y-x| ≤ 1/3328)
    (hm : |x-m*(2*π)| ≤ π)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (ht : 1-2*(d/2-(d/2)^3/6)^2 ≤ t)
    (hj : d + 1/3328 ≤ (j:ℝ)*3.14/15) (hc : t < cos x) :
    (⌊15*y/π⌋+(j:ℤ)) % 30 < 2*(j:ℤ) := by
  have ha : |x-m*(2*π)| < d := by
    by_contra! hh
    have h := arc_bound d _ hd hd' hm hh
    rw [cos_sub_int_mul_two_pi] at h
    exact (not_lt_of_ge (h.trans ht)) hc
  apply residue (m:=m)
  refine (abs_sub_le y x _).trans_lt ?_
  linarith [mul_le_mul_of_nonneg_left pi_gt_d2.le (Nat.cast_nonneg (α:=ℝ) j)]

private lemma arc_envelope {x y : ℝ} (he : |y-x| ≤ 1/3328) :
    let p := fun j : ℕ => (⌊15*y/π⌋+(j:ℤ)) % 30 < 2*(j:ℤ)
    16*(1+cos x)*cos x^2*(2*cos x^2-1)^2 - 4 ≤
      -2 + (if p 3 then 19/2 else 0) + (if p 2 then 14 else 0)
        + (if p 1 then 13/2 else 0) := by
  intro p
  obtain ⟨m,hm⟩ := nearest_phase x
  have h3 (h : 81/100 < cos x) : p 3 :=
    arc_test (j:=3) (d:=6275/10000) he hm (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
  have h2 (h : 9139/10000 < cos x) : p 2 :=
    arc_test (j:=2) (d:=41825/100000) he hm (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
  have h1 (h : 9789/10000 < cos x) : p 1 :=
    arc_test (j:=1) (d:=2085/10000) he hm (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
  apply (envelope _ (neg_one_le_cos x) (cos_le_one x)).trans
  refine add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_
  · split_ifs <;> norm_num; tauto
  · split_ifs <;> norm_num; tauto
  · split_ifs <;> norm_num; tauto

private lemma depth_interval (D : ℕ → ℝ) (hd : ∀ i, 0 ≤ D i)
    {k q : ℕ} (hk : 0 < k) (hcap : k ≤ q) (hh : 2^k * D q < 1)
    (hmin : ∀ i : ℕ, 0 < i → 2^k*D i < 1 → q ≤ i) :
    let M := fun n : ℕ => (range (n+1)).sup
      (fun j => if ∃ i ∈ Icc 1 n, 2^j*D i < 1 then j else 0)
    k ∈ Ioc (M (q-1)) (M q) := by
  intro M
  refine mem_Ioc.mpr ⟨?_,?_⟩
  · have le : M (q-1) ≤ k-1 := by
      apply Finset.sup_le_iff.mpr
      intro j _
      split
      · next h =>
          obtain ⟨i,hi,ht⟩ := h
          obtain ⟨il,iu⟩ := mem_Icc.mp hi
          by_contra! hn
          have hle : 2^k * D i ≤ 2^j * D i :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (hd i)
          have := hmin i il (hle.trans_lt ht)
          omega
      · omega
    omega
  · have h : ∃ i ∈ Icc 1 q, 2^k*D i < 1 := ⟨q,mem_Icc.mpr ⟨by omega,le_rfl⟩,hh⟩
    have h' := le_sup (f:=fun j : ℕ => if ∃ i ∈ Icc 1 q, 2^j*D i < 1 then j else 0)
      (mem_range.mpr (show k < q+1 by omega))
    rw [if_pos h] at h'
    exact h'

private lemma tally {s t : Finset ℕ} (Q M : ℕ → ℕ) (p : ℕ → Prop) [DecidablePred p]
    (hQ : ∀ k ∈ s, Q k ∈ t)
    (hw : ∀ k ∈ s, k ∈ Ioc (M (Q k-1)) (M (Q k))) :
    (s.filter (fun k => p (Q k))).card ≤
      ∑ q ∈ t with p q, (M q - M (q-1)) := by
  let A := s.filter (fun k => p (Q k))
  have ht : ∀ k ∈ A, Q k ∈ t.filter p := by
    intro k hk
    exact mem_filter.mpr ⟨hQ k (mem_filter.mp hk).1,(mem_filter.mp hk).2⟩
  have he := sum_fiberwise_of_maps_to ht (fun _ => (1:ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at he
  change A.card ≤ _
  rw [← he]
  refine sum_le_sum fun q _ => ?_
  rw [← Nat.card_Ioc]
  apply card_le_card
  intro k hk
  obtain ⟨ha,rfl⟩ := mem_filter.mp hk
  exact hw k (mem_filter.mp ha).1

private lemma aggregate {n : ℕ} (s : Finset ℕ) (f : ℕ → ℝ)
    (p : ℕ → ℕ → Prop) [∀ j, DecidablePred (p j)]
    (hs : s = Ioc (n/2) n)
    (hp : ∀ k ∈ s, f k ≤ -2 + (if k ≤ n/2+n/256 then 30 else 0)
         + (if p 3 k then 19/2 else 0) + (if p 2 k then 14 else 0)
         + (if p 1 k then 13/2 else 0))
    (hc : ∀ j ∈ Icc 1 3, 25*(s.filter (p j)).card ≤ j*n) :
    ∑ k ∈ s, f k ≤ 5*(n:ℝ)/3 := by
  have h := sum_le_sum hp
  have he : (s.filter (fun k => k ≤ n/2+n/256)).card ≤ n/256 := by
    refine le_trans (b:=(Ioc (n/2) (n/2+n/256)).card) (card_le_card ?_) ?_
    · intro k hk
      rw [hs, mem_filter, mem_Ioc] at hk
      exact mem_Ioc.mpr ⟨hk.1.1,hk.2⟩
    · rw [Nat.card_Ioc]; omega
  have m : n ≤ 2*s.card := by rw [hs, Nat.card_Ioc]; omega
  have m' : (n:ℝ) ≤ 2*(s.card:ℝ) := by exact_mod_cast m
  have he' : 256*((s.filter (fun k => k ≤ n/2+n/256)).card:ℝ) ≤ n := by
    exact_mod_cast (show 256*(s.filter (fun k => k ≤ n/2+n/256)).card ≤ n by omega)
  have h' (j : ℕ) (hj : j ∈ Icc 1 3) : 25*((s.filter (p j)).card:ℝ) ≤ (j:ℝ)*n :=
    by exact_mod_cast hc j hj
  simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at h
  have h1 := h' 1 (by decide)
  have h2 := h' 2 (by decide)
  have h3 := h' 3 (by decide)
  norm_num at h1 h2 h3
  linarith [Nat.cast_nonneg (α:=ℝ) n]

/-- Exclude exceptionally accurate simultaneous approximations below the annulus. -/
def H1 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n → ∀ i ∈ Icc 1 (2^n),
    1 ≤ 2^(n/2+n/256+1)*D i

/-- Ordinary discrepancy for a fixed rectangle, with an explicit eventual allowance. -/
def H2 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let hit := fun i : ℕ =>
    ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
  ∃ B : ℕ, ∀ m : ℕ, B ≤ m →
    1024*(128*|(Nat.count hit m:ℝ) - m*(a*b)|)^5 ≤ m

/-- Three residue counts weighted by the increase in attained depth. -/
def H3 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let M := fun q : ℕ => (range (q+1)).sup
    (fun k => if ∃ i ∈ Icc 1 q, 2^k*D i < 1 then k else 0)
  let hit := fun i : ℕ =>
    ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
  let C := fun q : ℕ => ∑ i ∈ range q with hit i, ((q:ℤ)-1-(i:ℤ))
  let digit := fun q : ℕ => ⌊15*((2*(C q:ℝ)/q-((q:ℝ)-1)*(a*b))/26)/π⌋
  let band := fun (j q : ℕ) => (digit q + (j:ℤ)) % 30 < 2*(j:ℤ)
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n → ∀ j ∈ Icc 1 3,
    25 * (∑ q ∈ Ioc (2^n) (2^n*2^n) with band j q, (M q - M (q-1))) ≤ j*n

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro hgeo hcount hband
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
  let M := fun q : ℕ => (range (q+1)).sup
    (fun k => if ∃ i ∈ Icc 1 q, 2^k*D i < 1 then k else 0)
  let C := fun q : ℕ => ∑ i ∈ range q with hit i, ((q:ℤ)-1-(i:ℤ))
  let digit := fun q : ℕ => ⌊15*((2*(C q:ℝ)/q-((q:ℝ)-1)*(a*b))/26)/π⌋
  let band := fun (j q : ℕ) => (digit q + (j:ℤ)) % 30 < 2*(j:ℤ)
  change ∃ B : ℕ, ∀ n : ℕ, B ≤ n → ∀ i ∈ Icc 1 (2^n),
    1 ≤ 2^(n/2+n/256+1)*D i at hgeo
  change ∃ B : ℕ, ∀ m : ℕ, B ≤ m →
    1024*(128*|(Nat.count hit m:ℝ) - m*(a*b)|)^5 ≤ m at hcount
  change ∃ B : ℕ, ∀ n : ℕ, B ≤ n → ∀ j ∈ Icc 1 3,
    25 * (∑ q ∈ Ioc (2^n) (2^n*2^n) with band j q, (M q - M (q-1))) ≤ j*n at hband
  change ∃ B : ℕ, ∀ n : ℕ, B ≤ n → (∑ k ∈ Ioc (n/2) n, P (X k)) ≤ 5*(n:ℝ)/3
  obtain ⟨A,ha⟩ := hgeo
  obtain ⟨B,hb⟩ := hcount
  obtain ⟨F,hf⟩ := hband
  refine ⟨A+2*B+F+128, fun n hn => ?_⟩
  let s := Ioc (n/2) n
  let t := Ioc (2^n) (2^n*2^n)
  let late := s.filter (fun k => n/2+n/256 < k)
  let mark := fun j k => n/2+n/256 < k ∧ band j (Q k)
  have bounds (k : ℕ) (hk : k ∈ s) :
      k ≤ Q k ∧ 2^k*D (Q k) < 1 ∧ Q k ≤ 2^k*2^k ∧
      (∃ z : ℤ, |Q k*a-z| < 1/(16*(R k:ℝ)^2)) ∧
      (∃ z : ℤ, |Q k*b-z| < 1/(16*(R k:ℝ)^2)) := by
    have := (mem_Ioc.mp hk).1
    exact first_bounds k (by omega)
  have hd (i : ℕ) : 0 ≤ D i := (abs_nonneg _).trans (le_max_left _ _)
  have shell (k : ℕ) (hk : k ∈ late) : Q k ∈ t := by
    obtain ⟨hs,hl⟩ := mem_filter.mp hk
    obtain ⟨hq,hr,hu,_⟩ := bounds k hs
    have hk' := (mem_Ioc.mp hs).2
    refine mem_Ioc.mpr ⟨?_,hu.trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) hk') (Nat.pow_le_pow_right (by decide) hk'))⟩
    by_contra! h
    have he := ha n (by omega) (Q k) (mem_Icc.mpr ⟨by omega,h⟩)
    exact (not_lt_of_ge (he.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (show n/2+n/256+1 ≤ k by omega)) (hd _)))) hr
  have hw (k : ℕ) (hk : k ∈ late) : k ∈ Ioc (M (Q k-1)) (M (Q k)) := by
    obtain ⟨hs,hl⟩ := mem_filter.mp hk
    obtain ⟨hq,hr,_⟩ := bounds k hs
    refine depth_interval D hd (by omega) hq hr ?_
    intro i hi hi'
    exact Nat.sInf_le (s:={j : ℕ | 0 < j ∧ 2^k*D j < 1}) ⟨hi,hi'⟩
  refine aggregate s (fun k => P (X k)) mark rfl ?_ ?_
  · intro k hk
    by_cases h : k ≤ n/2+n/256
    · have hle : P (X k) ≤ 28 := by
        dsimp only [P]
        linarith [cos_le_one (X k),cos_le_one (2*X k),cos_le_one (3*X k),
          cos_le_one (4*X k),cos_le_one (5*X k),cos_le_one (6*X k),cos_le_one (7*X k)]
      simp only [mark, if_pos h, not_lt_of_ge h, false_and, if_false]
      linarith
    have hl := lt_of_not_ge h
    obtain ⟨hlo,_,hu,hit₁,hit₂⟩ := bounds k hk
    have hq : 64 ≤ (Q k:ℝ) := by exact_mod_cast (show 64 ≤ Q k by omega)
    have hr : 0 < R k := by dsimp only [R]; positivity
    have hr' : 0 < (R k:ℝ) := by exact_mod_cast hr
    have hB : B ≤ R k * Q k := le_trans (by omega : B ≤ Q k)
      (Nat.le_mul_of_pos_left _ hr)
    have hb' := hb (R k*Q k) hB
    rw [Nat.cast_mul] at hb'
    have hu' : (Q k:ℝ) ≤ 1024*(R k:ℝ)^4 := by exact_mod_cast dyadic_power hu
    have he := small_error hr' hu' hb'
    have hz : X k = (4*(R k:ℝ)*(C (Q k):ℝ) -
        2*((Q k:ℝ)-1)*(Nat.count hit (R k*Q k):ℝ))/(52*R k*Q k) :=
      congrArg (fun z : ℝ => z/(52*R k*Q k))
        (phase_formula (q:=Q k) hr (by omega) hit₁ hit₂).2
    have hY := phase_error hq hr' hz he
    simp only [mark, if_neg h, hl, true_and, add_zero]
    dsimp only [P]
    rw [cosine_upper]
    exact arc_envelope hY
  · intro j hj
    have h := tally Q M (band j) shell hw
    have he : s.filter (mark j) = late.filter (fun k => band j (Q k)) := by
      ext k
      simp only [late, mem_filter, mark, and_assoc]
    rw [he]
    exact (Nat.mul_le_mul_left 25 h).trans (hf n (by omega) j hj)

end OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
