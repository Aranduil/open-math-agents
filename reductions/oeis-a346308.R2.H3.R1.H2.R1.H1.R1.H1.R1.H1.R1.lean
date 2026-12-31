import OMAReductions.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1

-- Reduction oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1 of step oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1

open Real Finset
open scoped Classical
open OMA.R_oeis_a346308_R2_H3_R1_H2_R1

/-!
## Central visits from logarithmic record gaps

Write D(q) for the maximum of the two distances to the nearest integer.
The time t(q) is minus its logarithm to base two. For q > 0 the distance
is positive. The auxiliary t(0) is zero under the convention for log 0.

At integer time k, q is a visit exactly when k < t(q). Put p(q) equal
to the largest earlier time and u(q) = t(q) - log₂(5/4). Then the interval

    [max (u(q) - 2) p(q), u(q))

gives first visits in the central annulus. Indeed k ≥ p(q) excludes every
earlier visit, while u(q) - 2 ≤ k < u(q) means 1/5 ≤ 2^k D(q) < 4/5.
We retain only whole intervals lying in the requested window. They are
disjoint in denominator order. Their lengths are the successive record
increments after subtracting log₂(5/4), clipped to [0,2].

Counting integers in a half-open interval introduces a signed difference
of endpoint fractional parts. This vanishes identically at length two.
The continuous estimate gives 618 units of n/2000. Rounding loses
at most 5 of these units.

A first visit q determines the earliest admissible height. Any later
visit i in that prefix must share its cell, with index (128q - 1) / 4^k
using integer division. If 0 < i - q < q then i - q cannot be a visit.
Thus two exceptional sets suffice, one for very early visits and one
for pairs with a central first member and a noncentral second member.
Neither test needs to identify the least denominator. Allowing 4 and 9
units for these sets leaves 600 units, giving the required 3n/10.

The four asymptotic estimates below remain open.
-/

-- The integer normalization lemmas through scaled_box are from the defining
-- reduction by @MonMothma1ABY, copied here because they are private.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/414740
private lemma scaled_root_bin (n M q : ℕ) (hn : 0 < n) :
    let v := Nat.sqrt ((M*q)^2 / n)
    (v:ℝ) ≤ (M:ℝ) * (q * (1/√(n:ℝ))) ∧
      (M:ℝ) * (q * (1/√(n:ℝ))) < v + 1 := by
  intro v
  have hlo : v^2 * n ≤ (M*q)^2 :=
    (Nat.le_div_iff_mul_le hn).mp (by rw [sq]; exact Nat.sqrt_le _)
  have hhi : (M*q)^2 < (v+1)^2 * n :=
    (Nat.div_lt_iff_lt_mul hn).mp (by rw [sq (v+1)]; exact Nat.lt_succ_sqrt _)
  have hlo' : (v:ℝ)^2 * n ≤ ((M:ℝ)*q)^2 := by exact_mod_cast hlo
  have hhi' : ((M:ℝ)*q)^2 < ((v:ℝ)+1)^2 * n := by exact_mod_cast hhi
  rw [← mul_assoc, ← div_eq_mul_one_div]
  have hp : 0 < √(n:ℝ) := by positivity
  rw [le_div_iff₀ hp, div_lt_iff₀ hp]
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow, Real.sq_sqrt (by positivity)]
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rwa [mul_pow (_+1 : ℝ), Real.sq_sqrt (by positivity)]

private lemma scaled_fold (M v : ℕ) (hM : 0 < M) (x : ℝ) (h : (v:ℝ) < M*x)
    (h' : (M:ℝ)*x < v + 1) :
    let r := v % M
    let t := min r (M - 1 - r)
    (t:ℝ) < M * |x - ⌊x + 1/2⌋| ∧ M * |x - ⌊x + 1/2⌋| < t + 1 := by
  intro r t
  let m := v / M
  have hr : r < M := Nat.mod_lt _ hM
  have hc : (↑(M - 1 - r) : ℝ) + 1 + r = (M:ℝ) := by
    exact_mod_cast (show M - 1 - r + 1 + r = M by omega)
  have hv : (r:ℝ) + M * (m:ℝ) = v := by exact_mod_cast Nat.mod_add_div v M
  have hp : (0:ℝ) < M := by positivity
  let y := (M:ℝ) * (x - m)
  have h1 : (r:ℝ) < y := by dsimp only [y]; linarith
  have h2 : y < r + 1 := by dsimp only [y]; linarith
  have h3 : (↑(M-1-r):ℝ) < M - y := by linarith
  have h4 : (M:ℝ) - y < ↑(M-1-r) + 1 := by linarith
  have hx : (m:ℝ) < x := by
    apply lt_of_mul_lt_mul_left _ hp.le
    dsimp only [y] at h1
    linarith [(Nat.cast_nonneg (α:=ℝ) r)]
  have hx' : x < (m:ℝ)+1 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    dsimp only [y] at h3
    linarith [(Nat.cast_nonneg (α:=ℝ) (M-1-r))]
  have he : (M:ℝ) * |x - ⌊x + 1/2⌋| = min y (M-y) := by
    by_cases hmid : x < (m:ℝ)+1/2
    · have hz : ⌊x + 1/2⌋ = (m:ℤ) := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
      rw [hz,Int.cast_natCast, abs_of_pos (by linarith : 0 < x - m), min_eq_left]
      dsimp only [y]
      nlinarith
    · have hz : ⌊x + 1/2⌋ = (m:ℤ)+1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
      rw [hz,Int.cast_add,Int.cast_natCast,Int.cast_one,abs_of_neg (by linarith : x - (m+1:ℝ) < 0),
        min_eq_right]
      · dsimp only [y]; ring
      dsimp only [y]
      nlinarith
  rw [he]
  dsimp only [t]
  rw [Nat.cast_min, ← min_add_add_right]
  exact ⟨lt_min ((min_le_left _ _).trans_lt h1) ((min_le_right _ _).trans_lt h3),
    lt_min ((min_le_left _ _).trans_lt h2) ((min_le_right _ _).trans_lt h4)⟩

private lemma residual_bin (n M q : ℕ) (hn : 0 < n)
    (hi : Irrational √(n:ℝ)) (hM : 0 < M) (hq : 0 < q) :
    let x := (q:ℝ) * (1/√(n:ℝ))
    let r := Nat.sqrt ((M*q)^2 / n) % M
    let t := min r (M - 1 - r)
    (t:ℝ) < M * |x - ⌊x + 1/2⌋| ∧ M * |x - ⌊x + 1/2⌋| < t + 1 := by
  intro x r t
  have hx : Irrational x := by
    dsimp only [x]
    rw [one_div]
    exact hi.inv.natCast_mul hq.ne'
  obtain ⟨hl,hu⟩ := scaled_root_bin n M q hn
  exact scaled_fold M _ hM x (hl.lt_of_ne ((hx.natCast_mul hM.ne').ne_nat _).symm) hu

private lemma joint_bin (k q : ℕ) (hq : 0 < q) :
    let M := 320 * 2^k
    let e := fun d : ℕ =>
      let r := Nat.sqrt ((M*q)^2 / d) % M
      min r (M - 1 - r)
    let v := max (e 2) (e 3)
    let u := fun t : ℝ => q*t - ⌊q*t+1/2⌋
    let D := max |u (1/√2)| |u (1/√3)|
    (v:ℝ) < 320 * (2^k * D) ∧ 320 * (2^k * D) < v + 1 := by
  intro M e v u D
  have hm : 0 < M := by dsimp [M]; positivity
  have ha := residual_bin 2 M q (by decide)
    (irrational_sqrt_natCast_iff.mpr (by decide +kernel)) hm hq
  have hb := residual_bin 3 M q (by decide)
    (irrational_sqrt_natCast_iff.mpr (by decide +kernel)) hm hq
  norm_num only [Nat.cast_ofNat] at ha hb
  change ((e 2:ℝ) < M * |u (1/√2)| ∧ M * |u (1/√2)| < e 2 + 1) at ha
  change ((e 3:ℝ) < M * |u (1/√3)| ∧ M * |u (1/√3)| < e 3 + 1) at hb
  have hM : (M:ℝ) = 320 * 2^k := by dsimp only [M]; push_cast; rfl
  rw [← mul_assoc, ← hM]
  dsimp only [v,D]
  rw [Nat.cast_max, mul_max_of_nonneg _ _ (by positivity), ← max_add_add_right]
  exact ⟨max_lt (ha.1.trans_le (le_max_left _ _)) (hb.1.trans_le (le_max_right _ _)),
    max_lt (ha.2.trans_le (le_max_left _ _)) (hb.2.trans_le (le_max_right _ _))⟩

private lemma root_bounds {d : ℕ} (hd : 0 < d) (y : ℕ) :
    let z := Nat.sqrt (y^2 / d)
    z^2*d ≤ y^2 ∧ y^2 < (z+1)^2*d ∧ z ≤ y := by
  intro z
  have h : z^2*d ≤ y^2 := (Nat.le_div_iff_mul_le hd).mp (by
    rw [sq]
    exact Nat.sqrt_le _)
  refine ⟨h,(Nat.div_lt_iff_lt_mul hd).mp ?_, ?_⟩
  · rw [sq (z+1)]
    exact Nat.lt_succ_sqrt _
  · by_contra! hl
    have h1 : y^2 < z^2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr hl
    exact h1.not_ge (le_trans (Nat.le_mul_of_pos_right _ hd) h)

private lemma fixed_stride (M H q d : ℕ) (hM : 0 < M) (hH : 0 < H)
    (hq : 0 < q) (h : q ≤ H) (hd : 0 < d) (hd' : d ≤ 3) :
    let L := 16*M*H^2
    let A := Nat.sqrt ((M*L)^2/d)
    q*(A+1) / L = Nat.sqrt ((M*q)^2/d) := by
  intro L A
  let B := Nat.sqrt ((M*q)^2/d)
  have hL : 0 < L := by dsimp only [L]; positivity
  have hA : A^2*d ≤ (M*L)^2 ∧ (M*L)^2 < (A+1)^2*d ∧ A ≤ M*L := root_bounds hd _
  have hB : B^2*d ≤ (M*q)^2 ∧ (M*q)^2 < (B+1)^2*d ∧ B ≤ M*q := root_bounds hd _
  have hlow : (B*L)^2*d < (q*(A+1))^2*d := by
    calc
      _ = B^2*d * L^2 := by ring
      _ ≤ (M*q)^2 * L^2 := Nat.mul_le_mul_right _ hB.1
      _ = (M*L)^2 * q^2 := by ring
      _ < (A+1)^2*d * q^2 := Nat.mul_lt_mul_of_pos_right hA.2.1 (by positivity)
      _ = _ := by ring
  have he : (2*A+1)*d*q^2 < L^2 := by
    calc
      _ ≤ (3*(M*L))*3*H^2 := by
        have hsmall : 2*A+1 ≤ 3*(M*L) := by
          have h₁ := hA.2.2
          have h₂ : 0 < M*L := by positivity
          omega
        gcongr
      _ = 9*M*H^2*L := by ring
      _ < 16*M*H^2*L := by gcongr; norm_num
      _ = L^2 := (sq L).symm
  have hhigh : (q*(A+1))^2*d < ((B+1)*L)^2*d := by
    calc
      _ = A^2*d*q^2 + (2*A+1)*d*q^2 := by ring
      _ < (M*L)^2*q^2 + L^2 := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hA.1) he
      _ = ((M*q)^2+1)*L^2 := by ring
      _ ≤ (B+1)^2*d*L^2 := Nat.mul_le_mul_right _ hB.2.1
      _ = _ := by ring
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hL]
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (lt_of_mul_lt_mul_right hhigh (by omega))
  · apply (Nat.le_div_iff_mul_le hL).mpr
    exact ((Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      (lt_of_mul_lt_mul_right hlow (by omega))).le

private lemma scaled_box :
  let V := fun (k q : ℕ) =>
    let M := 320 * 2^k
    let L := 16 * M * (2^(k+k))^2
    let e := fun d : ℕ =>
      let A := Nat.sqrt ((M*L)^2 / d) + 1
      let r := q*A / L % M
      min r (M-1-r)
    max (e 2) (e 3)
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  ∀ k q : ℕ, 0 < q → q ≤ 2^(k+k) →
    (V k q:ℝ) < 320 * (2^k * D q) ∧ 320 * (2^k * D q) < V k q + 1 := by
  intro V a b u D k q hq h
  let M := 320 * 2^k
  have hM : 0 < M := by dsimp [M]; positivity
  have h2 := fixed_stride M (2^(k+k)) q 2 hM (by positivity) hq h (by decide) (by decide)
  have h3 := fixed_stride M (2^(k+k)) q 3 hM (by positivity) hq h (by decide) (by decide)
  dsimp only [V]
  rw [h2,h3]
  exact joint_bin k q hq

-- The existence argument uses joint and round_nearest by @MonMothma1ABY
-- in the imported ancestors R2.H3.R1 and R2.H3.R1.H2.R1.
private lemma distance_facts :
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let r := fun (s : ℝ) (q : ℕ) => q*s - ⌊q*s+1/2⌋
  let D := fun q => max |r a q| |r b q|
  (∀ q, 0 < q → 0 < D q) ∧ (∀ k : ℕ, ∃ q ∈ Ioc 0 (2^(k+k)), 2^k * D q < 1) := by
  intro a b r D
  constructor
  · intro q hq
    have ha : Irrational a := by
      dsimp only [a]
      rw [one_div]
      exact (irrational_sqrt_two).inv
    exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr
      ((ha.natCast_mul hq.ne').ne_int ⌊q*a+1/2⌋))) (le_max_left _ _)
  · intro k
    obtain ⟨q,hq,hb,⟨z,hz⟩,⟨v,hv⟩⟩ := OMA.R_oeis_a346308_R2_H3_R1.joint a b (2^k) (by positivity)
    push_cast at hz hv
    refine ⟨q,mem_Ioc.mpr ⟨hq,by rw [pow_add]; exact hb⟩,
      (lt_div_iff₀' (by positivity : 0 < (2:ℝ)^k)).mp ?_⟩
    exact max_lt ((round_nearest (q*a) z).trans_lt hz) ((round_nearest (q*b) v).trans_lt hv)

private lemma ceil_phase {x : ℝ} (hx : 0 ≤ x) :
    (⌈x⌉₊ : ℝ) = x + Int.fract (-x) := by
  rw [← Int.ceil_toNat, Int.fract, Int.floor_neg,
    ← Int.cast_natCast, Int.toNat_of_nonneg (Int.ceil_nonneg hx), Int.cast_neg]
  ring

private lemma interval_count {p u : ℝ} (hu : 2 ≤ u) (hp : p < u) :
    (#(Ico ⌈max (u-2) p⌉₊ ⌈u⌉₊) : ℝ) =
      min 2 (u-p) - (if u-2 < p then Int.fract (-p) - Int.fract (-u) else 0) := by
  have hb : 0 ≤ max (u-2) p := le_max_of_le_left (by linarith)
  have hc : max (u-2) p ≤ u := max_le (by linarith) hp.le
  rw [Nat.card_Ico, Nat.cast_sub (Nat.ceil_mono hc), ceil_phase (hb.trans hc), ceil_phase hb]
  split
  · next h => rw [max_eq_right h.le, min_eq_right (by linarith : u-p ≤ 2)]; ring
  · next h =>
      have he : Int.fract (-(u-2)) = Int.fract (-u) := by
        convert Int.fract_add_intCast (-u) 2 using 2
        norm_num
        ring
      rw [max_eq_left (le_of_not_gt h), min_eq_left (by linarith : 2 ≤ u-p),he]
      ring

private lemma log_hit (d : ℝ) (hd : 0 < d) (k : ℕ) :
    (2^k*d < 1 ↔ (k:ℝ) < -logb 2 d) ∧
    ((k:ℝ) < -logb 2 d - logb 2 (5/4) → 5 * (2^k*d) < 4) ∧
    (-logb 2 d - logb 2 (5/4) - 2 ≤ (k:ℝ) → 1 ≤ 5 * (2^k*d)) := by
  have h : logb 2 2 = 1 := by
    rw [Real.logb, div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  have h1 : logb 2 (2^k*d) = k + logb 2 d := by
    rw [Real.logb_mul (by positivity) hd.ne', Real.logb_pow,h,mul_one]
  have h2 : logb 2 (5/4*(2^k*d)) = logb 2 (5/4) + (k + logb 2 d) := by
    rw [Real.logb_mul (by norm_num) (by positivity),h1]
  have h3 : logb 2 (1/4) = -2 := by
    rw [show (1:ℝ)/4 = ((2:ℝ)^2)⁻¹ by norm_num,Real.logb_inv,Real.logb_pow,h]
    norm_num
  refine ⟨?_,?_,?_⟩
  · rw [← not_le, ← Real.logb_le_logb (b:=2) (by norm_num) (by norm_num) (by positivity),
      Real.logb_one,h1]
    constructor <;> intro hh <;> linarith
  · intro hh
    have hlt : 5/4*(2^k*d) < 1 := by
      rw [← not_le, ← Real.logb_le_logb (b:=2) (by norm_num) (by norm_num) (by positivity),
        Real.logb_one,h2]
      linarith
    linarith
  · intro hh
    have hlo : 1/4 ≤ 5/4*(2^k*d) := by
      rw [← Real.logb_le_logb (b:=2) (by norm_num) (by norm_num) (by positivity),h3,h2]
      linarith
    linarith

private lemma count_intervals (n : ℕ) (A : Finset ℕ) (p u : ℕ → ℝ)
    (W : ℕ → Prop) [DecidablePred W]
    (params : ∀ q ∈ A, (↑(n/2 : ℕ):ℝ) + 2 < u q ∧ u q ≤ (n:ℝ)+1 ∧ p q < u q)
    (sep : ∀ i ∈ A, ∀ j ∈ A, i < j → u i ≤ p j)
    (test : ∀ q ∈ A, ∀ k : ℕ, max (u q-2) (p q) ≤ k → (k:ℝ) < u q → W k) :
    (∑ q ∈ A, min 2 (u q-p q)) -
      (∑ q ∈ A with u q-2 < p q, (Int.fract (-p q) - Int.fract (-u q))) ≤
      (#((Ioc (n/2) n).filter W) : ℝ) := by
  let I := fun q => Ico ⌈max (u q-2) (p q)⌉₊ ⌈u q⌉₊
  have mem {q k : ℕ} (hk : k ∈ I q) : max (u q-2) (p q) ≤ (k:ℝ) ∧ (k:ℝ) < u q :=
    ⟨Nat.ceil_le.mp (mem_Ico.mp hk).1, Nat.lt_ceil.mp (mem_Ico.mp hk).2⟩
  have ord (i j k : ℕ) (hi : i ∈ A) (hj : j ∈ A) (hik : k ∈ I i) (hjk : k ∈ I j) :
      ¬ i < j := by
    intro lt
    exact (mem hik).2.not_ge ((sep i hi j hj lt).trans ((le_max_right _ _).trans (mem hjk).1))
  have disj : (A : Set ℕ).PairwiseDisjoint I := by
    intro i hi j hj hne
    exact disjoint_left.mpr (fun {k} hik hjk =>
      hne (le_antisymm (le_of_not_gt (ord j i k hj hi hjk hik)) (le_of_not_gt (ord i j k hi hj hik hjk))))
  have sub : A.biUnion I ⊆ (Ioc (n/2) n).filter W := by
    refine biUnion_subset.mpr ?_
    intro i hi k hk
    obtain ⟨hl,hu⟩ := mem hk
    obtain ⟨ha,hb,_⟩ := params i hi
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,test i hi k hl hu⟩
    · have he : (↑(n/2 : ℕ):ℝ) < k := by linarith [(le_max_left _ _).trans hl]
      exact_mod_cast he
    · have he : (k:ℝ) < n+1 := hu.trans_le hb
      exact Nat.le_of_lt_succ (by exact_mod_cast he)
  have hh : (#(A.biUnion I) : ℝ) ≤ (#((Ioc (n/2) n).filter W) : ℝ) :=
    by exact_mod_cast card_le_card sub
  rw [card_biUnion disj, Nat.cast_sum] at hh
  rw [sum_filter, ← sum_sub_distrib]
  apply le_of_eq_of_le _ hh
  refine sum_congr rfl ?_
  intro i hi
  have hl := (params i hi).1
  have hu : 2 ≤ u i := by linarith [Nat.cast_nonneg (α:=ℝ) (n/2)]
  exact (interval_count hu (params i hi).2.2).symm

private lemma record_count (D : ℕ → ℝ) (hpos : ∀ q, 0 < q → 0 < D q) (n : ℕ) :
  let t := fun q => -logb 2 (D q)
  let u := fun q => t q - logb 2 (5/4)
  let p := fun q => (insert 0 (range q)).sup' (insert_nonempty _ _) t
  let A := fun n : ℕ => (Ioc 0 (2^(n+n))).filter (fun q =>
    (↑(n/2 : ℕ):ℝ) + 2 < u q ∧ u q ≤ (n:ℝ)+1 ∧ p q < u q)
  let first := fun k : ℕ => ∃ q : ℕ, 0 < q ∧
    1 ≤ 5 * (2^k * D q) ∧ 5 * (2^k * D q) < 4 ∧
    ∀ i : ℕ, 0 < i → i < q → 1 ≤ 2^k * D i
  (∑ q ∈ A n, min 2 (u q - p q)) -
    (∑ q ∈ A n with u q-2 < p q, (Int.fract (-p q) - Int.fract (-u q))) ≤
    (#((Ioc (n/2) n).filter first) : ℝ) := by
  intro t u p A first
  have old {i j : ℕ} (h : i < j) : t i ≤ p j :=
    le_sup' t (mem_insert_of_mem (mem_range.mpr h))
  apply count_intervals n (A n) p u first (fun _ h => (mem_filter.mp h).2)
  · intro i _ j _ hij
    have hb : 0 < logb 2 (5/4) := by
      rw [← Real.logb_one (b:=2)]
      exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
    exact (sub_le_self (t i) hb.le).trans (old hij)
  intro q hq k hl hu
  have hq' : 0 < q := (mem_Ioc.mp (mem_filter.mp hq).1).1
  have hc := log_hit (D q) (hpos q hq') k
  refine ⟨q,hq',hc.2.2 ((le_max_left _ _).trans hl),hc.2.1 hu,?_⟩
  intro i hi hiq
  exact le_of_not_gt (fun hi' => ((log_hit (D i) (hpos i hi) k).1.mp hi').not_ge
    ((old hiq).trans ((le_max_right _ _).trans hl)))

private lemma first_cell_iff (V : ℕ → ℕ) (H q : ℕ) (hH : 0 < H) (hq : 0 < q) (hB : q ≤ H)
    (hv : V q < 320) (hmin : ∀ i, 0 < i → V i < 320 → q ≤ i) :
    (∃ h ∈ Ioc 0 128,
      let S := (Ioc 0 (h * H / 128)).filter (fun i => V i < 320)
      S.Nonempty ∧ ∀ i ∈ S, H / 1024 < i ∧ 64 ≤ V i ∧ V i < 256) ↔
    H / 1024 < q ∧ ∀ i, q ≤ i → V i < 320 →
      (128*i-1)/H = (128*q-1)/H → 64 ≤ V i ∧ V i < 256 := by
  have eq (i j : ℕ) (hi : 0 < i) : i ≤ j*H/128 ↔ (128*i-1)/H < j := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 128), Nat.div_lt_iff_lt_mul hH]
    omega
  constructor
  · rintro ⟨h,_,⟨j,hj⟩,hall⟩
    obtain ⟨hj,hv'⟩ := mem_filter.mp hj
    obtain ⟨hj1,hj2⟩ := mem_Ioc.mp hj
    have hq' := (hmin j hj1 hv').trans hj2
    refine ⟨(hall q (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq,hq'⟩,hv⟩)).1,?_⟩
    intro i hqi hi he
    have hp := hq.trans_le hqi
    exact (hall i (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp,(eq i h hp).mpr
      (he ▸ (eq q h hq).mp hq')⟩,hi⟩)).2
  · rintro ⟨hl,hall⟩
    let h := (128*q-1)/H + 1
    have hq' : q ≤ h*H/128 := (eq q h hq).mpr (Nat.lt_succ_self _)
    have hh : h ≤ 128 := (eq q 128 hq).mp (by
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 128)]
      exact hB)
    refine ⟨h,mem_Ioc.mpr ⟨Nat.succ_pos _,hh⟩,
      ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq,hq'⟩,hv⟩⟩,?_⟩
    intro i hi
    obtain ⟨hi,hv'⟩ := mem_filter.mp hi
    obtain ⟨hp,hu⟩ := mem_Ioc.mp hi
    have hqi := hmin i hp hv'
    exact ⟨hl.trans_le hqi,hall i hqi hv' (le_antisymm
      (Nat.le_of_lt_succ ((eq i h hp).mp hu)) (Nat.div_le_div_right (by omega)))⟩

private lemma bins {x : ℝ} {v : ℕ} (hv : (v:ℝ) < 320*x ∧ 320*x < v+1) :
    (v < 320 ↔ x < 1) ∧ (64 ≤ v ∧ v < 256 ↔ 1 ≤ 5*x ∧ 5*x < 4) := by
  have up (b : ℕ) : v < b ↔ 320*x < b := by
    constructor
    · intro h
      exact hv.2.trans_le (by exact_mod_cast (show v+1 ≤ b by omega))
    · intro h
      exact_mod_cast hv.1.trans h
  rw [up 320,← not_lt,up 64,up 256]
  norm_num
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

private lemma count_exceptions (D : ℕ → ℝ) (V : ℕ → ℕ → ℕ) (n : ℕ)
    (hit : ∀ k : ℕ, ∃ q ∈ Ioc 0 (2^(k+k)), 2^k * D q < 1)
    (bin : ∀ k q, 0 < q → q ≤ 2^(k+k) →
      (V k q:ℝ) < 320 * (2^k * D q) ∧ 320 * (2^k * D q) < V k q + 1) :
  let first := fun k : ℕ => ∃ q : ℕ, 0 < q ∧
    1 ≤ 5 * (2^k * D q) ∧ 5 * (2^k * D q) < 4 ∧
    ∀ i : ℕ, 0 < i → i < q → 1 ≤ 2^k * D i
  let early := fun k : ℕ => ∃ q : ℕ, 0 < q ∧ 1024*q ≤ 2^(k+k) ∧ 2^k * D q < 1
  let pair := fun k : ℕ =>
    let H := 2^(k+k)
    let x := fun q => 2^k * D q
    ∃ q ∈ Ioc (H/1024) H, ∃ i ∈ Ioc q H,
      (128*i-1)/H = (128*q-1)/H ∧
      1 ≤ 5*x q ∧ 5*x q < 4 ∧ x i < 1 ∧ (5*x i < 1 ∨ 4 ≤ 5*x i) ∧
      (q ≤ i-q ∨ 1 ≤ x (i-q))
  let middle := fun k : ℕ => ∃ h ∈ Ioc 0 128,
    let S := (Ioc 0 (h * 2^(k+k) / 128)).filter (fun q => V k q < 320)
    S.Nonempty ∧ ∀ i ∈ S, 2^(k+k) / 1024 < i ∧ 64 ≤ V k i ∧ V k i < 256
  let W := Ioc (n/2) n
  ((W.filter first).card ≤ (W.filter middle).card + (W.filter early).card + (W.filter pair).card) := by
  intro first early pair middle W
  suffices sub : W.filter first ⊆ W.filter middle ∪ W.filter early ∪ W.filter pair from
    (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le (W.filter middle) (W.filter early)) (W.filter pair).card))
  intro k hk
  obtain ⟨hW,q,hq,hl,hu,hfirst⟩ := mem_filter.mp hk
  by_cases he : early k
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hW,he⟩))
  by_cases hc : pair k
  · exact mem_union_right _ (mem_filter.mpr ⟨hW,hc⟩)
  refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hW,?_⟩))
  let H := 2^(k+k)
  have hH : 0 < H := by dsimp [H]; positivity
  have hb : q ≤ H := by
    obtain ⟨j,hj,hh⟩ := hit k
    obtain ⟨hp,hj'⟩ := mem_Ioc.mp hj
    exact (le_of_not_gt fun h => hh.not_ge (hfirst j hp h)).trans hj'
  have hqv : 2^k * D q < 1 := by linarith
  have hmin (i : ℕ) (hi : 0 < i) (hv : V k i < 320) : q ≤ i := by
    by_contra! hs
    exact ((bins (bin k i hi (hs.le.trans hb))).1.mp hv).not_ge (hfirst i hi hs)
  apply (first_cell_iff (V k) H q hH hq hb ((bins (bin k q hq hb)).1.mpr hqv) hmin).mpr
  have hlate : H/1024 < q := lt_of_not_ge fun h => he ⟨q,hq,show 1024*q ≤ H by omega,hqv⟩
  refine ⟨hlate,?_⟩
  intro i hqi hv hcell
  have hib : i ≤ H := by
    have lo : (128*q-1)/H < 128 := (Nat.div_lt_iff_lt_mul hH).mpr (by omega)
    have hi := (Nat.div_lt_iff_lt_mul hH).mp (hcell.trans_lt lo)
    omega
  have hz := bins (bin k i (hq.trans_le hqi) hib)
  rw [hz.2]
  rcases hqi.eq_or_lt with rfl | hlt
  · exact ⟨hl,hu⟩
  by_contra! h
  apply hc
  refine ⟨q,mem_Ioc.mpr ⟨hlate,hb⟩,i,mem_Ioc.mpr ⟨hlt,hib⟩,hcell,hl,hu,hz.1.mp hv,?_,?_⟩
  · exact or_iff_not_imp_left.mpr fun hi => h (le_of_not_gt hi)
  · exact or_iff_not_imp_left.mpr fun hi => hfirst (i-q) (by omega) (lt_of_not_ge hi)

private lemma collect_counts (D : ℕ → ℝ) (V : ℕ → ℕ → ℕ) (n : ℕ)
    (hpos : ∀ q, 0 < q → 0 < D q)
    (hit : ∀ k : ℕ, ∃ q ∈ Ioc 0 (2^(k+k)), 2^k * D q < 1)
    (bin : ∀ k q, 0 < q → q ≤ 2^(k+k) →
      (V k q:ℝ) < 320 * (2^k * D q) ∧ 320 * (2^k * D q) < V k q + 1) :
  let t := fun q => -logb 2 (D q)
  let u := fun q => t q - logb 2 (5/4)
  let p := fun q => (insert 0 (range q)).sup' (insert_nonempty _ _) t
  let A := fun n : ℕ => (Ioc 0 (2^(n+n))).filter (fun q =>
    (↑(n/2 : ℕ):ℝ) + 2 < u q ∧ u q ≤ (n:ℝ)+1 ∧ p q < u q)
  let early := fun k : ℕ => ∃ q : ℕ, 0 < q ∧ 1024*q ≤ 2^(k+k) ∧ 2^k * D q < 1
  let pair := fun k : ℕ =>
    let H := 2^(k+k)
    let x := fun q => 2^k * D q
    ∃ q ∈ Ioc (H/1024) H, ∃ i ∈ Ioc q H,
      (128*i-1)/H = (128*q-1)/H ∧
      1 ≤ 5*x q ∧ 5*x q < 4 ∧ x i < 1 ∧ (5*x i < 1 ∨ 4 ≤ 5*x i) ∧
      (q ≤ i-q ∨ 1 ≤ x (i-q))
  let middle := fun k : ℕ => ∃ h ∈ Ioc 0 128,
    let S := (Ioc 0 (h * 2^(k+k) / 128)).filter (fun q => V k q < 320)
    S.Nonempty ∧ ∀ i ∈ S, 2^(k+k) / 1024 < i ∧ 64 ≤ V k i ∧ V k i < 256
  618 * (n:ℝ) ≤ 2000 * (∑ q ∈ A n, min 2 (u q - p q)) →
  2000 * (∑ q ∈ A n with u q-2 < p q, (Int.fract (-p q) - Int.fract (-u q))) ≤ 5 * (n:ℝ) →
  2000 * #((Ioc (n/2) n).filter early) ≤ 4*n →
  2000 * #((Ioc (n/2) n).filter pair) ≤ 9*n →
  3*n ≤ 10 * #((Ioc (n/2) n).filter middle) := by
  intro t u p A early pair middle h₁ h₂ h₃ h₄
  let first := fun k : ℕ => ∃ q : ℕ, 0 < q ∧
    1 ≤ 5 * (2^k * D q) ∧ 5 * (2^k * D q) < 4 ∧
    ∀ i : ℕ, 0 < i → i < q → 1 ≤ 2^k * D i
  let W := Ioc (n/2) n
  have hlen : (∑ q ∈ A n, min 2 (u q - p q)) -
      (∑ q ∈ A n with u q-2 < p q, (Int.fract (-p q) - Int.fract (-u q))) ≤
      (#(W.filter first) : ℝ) := record_count D hpos n
  have hcount : 613*n ≤ 2000 * #(W.filter first) := by
    have h : 613*(n:ℝ) ≤ 2000 * (#(W.filter first) : ℝ) := by linarith only [h₁,h₂,hlen]
    exact_mod_cast h
  have hex : (W.filter first).card ≤ (W.filter middle).card + (W.filter early).card +
      (W.filter pair).card := count_exceptions D V n hit bin
  change 2000 * #(W.filter early) ≤ 4*n at h₃
  change 2000 * #(W.filter pair) ≤ 9*n at h₄
  change 3*n ≤ 10 * #(W.filter middle)
  omega

/-- Continuous coverage by truncated logarithmic gaps between successive records. -/
def H1 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let r := fun (s : ℝ) (q : ℕ) => q*s - ⌊q*s+1/2⌋
  let D := fun q => max |r a q| |r b q|
  let t := fun q => -logb 2 (D q)
  let u := fun q => t q - logb 2 (5/4)
  let p := fun q => (insert 0 (range q)).sup' (insert_nonempty _ _) t
  let A := fun n : ℕ => (Ioc 0 (2^(n+n))).filter (fun q =>
    (↑(n/2 : ℕ):ℝ) + 2 < u q ∧ u q ≤ (n:ℝ)+1 ∧ p q < u q)
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    618 * (n:ℝ) ≤ 2000 * (∑ q ∈ A n, min 2 (u q - p q))

/-- One-sided rounding loss on the intervals of length strictly less than two. -/
def H2 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let r := fun (s : ℝ) (q : ℕ) => q*s - ⌊q*s+1/2⌋
  let D := fun q => max |r a q| |r b q|
  let t := fun q => -logb 2 (D q)
  let u := fun q => t q - logb 2 (5/4)
  let p := fun q => (insert 0 (range q)).sup' (insert_nonempty _ _) t
  let A := fun n : ℕ => (Ioc 0 (2^(n+n))).filter (fun q =>
    (↑(n/2 : ℕ):ℝ) + 2 < u q ∧ u q ≤ (n:ℝ)+1 ∧ p q < u q)
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    2000 * (∑ q ∈ A n with u q-2 < p q, (Int.fract (-p q) - Int.fract (-u q))) ≤ 5 * (n:ℝ)

/-- Scales admitting a visit in the initial 1/1024 of the denominator range. -/
def H3 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let r := fun (s : ℝ) (q : ℕ) => q*s - ⌊q*s+1/2⌋
  let D := fun q => max |r a q| |r b q|
  let early := fun k : ℕ => ∃ q : ℕ, 0 < q ∧ 1024*q ≤ 2^(k+k) ∧ 2^k * D q < 1
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    2000 * #((Ioc (n/2) n).filter early) ≤ 4*n

/-- Scales admitting an ordered pair of opposite bin types in one height cell. -/
def H4 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let r := fun (s : ℝ) (q : ℕ) => q*s - ⌊q*s+1/2⌋
  let D := fun q => max |r a q| |r b q|
  let pair := fun k : ℕ =>
    let H := 2^(k+k)
    let x := fun q => 2^k * D q
    ∃ q ∈ Ioc (H/1024) H, ∃ i ∈ Ioc q H,
      (128*i-1)/H = (128*q-1)/H ∧
      1 ≤ 5*x q ∧ 5*x q < 4 ∧ x i < 1 ∧ (5*x i < 1 ∨ 4 ≤ 5*x i) ∧
      (q ≤ i-q ∨ 1 ≤ x (i-q))
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    2000 * #((Ioc (n/2) n).filter pair) ≤ 9*n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h₁ h₂ h₃ h₄
  obtain ⟨b₁,h₁⟩ := h₁
  obtain ⟨b₂,h₂⟩ := h₂
  obtain ⟨b₃,h₃⟩ := h₃
  obtain ⟨b₄,h₄⟩ := h₄
  refine ⟨b₁+b₂+b₃+b₄,?_⟩
  intro n hn
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let r := fun (s : ℝ) (q : ℕ) => q*s - ⌊q*s+1/2⌋
  let D := fun q => max |r a q| |r b q|
  let V := fun (k q : ℕ) =>
    let M := 320 * 2^k
    let L := 16 * M * (2^(k+k))^2
    let e := fun d : ℕ =>
      let A := Nat.sqrt ((M*L)^2 / d) + 1
      let r := q*A / L % M
      min r (M-1-r)
    max (e 2) (e 3)
  exact collect_counts D V n distance_facts.1 distance_facts.2 scaled_box
    (h₁ n (by omega)) (h₂ n (by omega)) (h₃ n (by omega)) (h₄ n (by omega))

end OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
