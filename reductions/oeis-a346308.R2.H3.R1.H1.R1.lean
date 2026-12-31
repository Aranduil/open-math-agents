import OMAReductions.R_oeis_a346308_R2_H3_R1

-- Reduction oeis-a346308.R2.H3.R1.H1.R1 of step oeis-a346308.R2.H3.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1_H1_R1

open Real Finset
open scoped Classical

-- The remaining arithmetic inputs are special cases of Schmidt and Roth.
-- See J.-H. Evertse, Notes on Diophantine Approximation (2007), chapter 10,
-- Theorems 10.1.2 and 10.1.1, respectively. For background on discrepancy
-- of algebraic rotations see H. Mishou, J. Math. Soc. Japan 66 (2014),
-- Lemma 3. The finite Fourier argument and exceptional-plane descent below
-- are given explicitly.
--
-- Form determinant -1, exponent 1/60 in sup height. Clear denominators
-- in one nonzero rational equation for each exceptional subspace.
def H1 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  ∃ P : Finset (ℤ × ℤ × ℤ), (0,0,0) ∉ P ∧
    ∀ u v z : ℤ, u ≠ 0 → v ≠ 0 →
      (|(u:ℝ)| * |(v:ℝ)| * |u*a+v*b-z|)^60 *
        max (max |(u:ℝ)| |(v:ℝ)|) |(z:ℝ)| < 1 →
      ∃ p ∈ P, p.1*u + p.2.1*v + p.2.2*z = 0

-- A weak Roth bound, approximation exponent 3, restricted to ratios in
-- the indicated three-dimensional span. The nonvanishing conditions say
-- precisely that the quotient is defined and irrational.
def H2 : Prop :=
  let L := fun p : ℤ × ℤ × ℤ => (p.1:ℝ)*(1/√2)+p.2.1*(1/√3)-p.2.2
  ∀ p q : ℤ × ℤ × ℤ, L q ≠ 0 →
    (∀ i j : ℤ, i ≠ 0 → (i:ℝ)*L p + j*L q ≠ 0) →
    ∃ K : ℝ, 0 < K ∧ ∀ i j : ℤ, i ≠ 0 →
      1 ≤ K * (i:ℝ)^2 * |i*L p + j*L q|

lemma jump (x y : ℝ) :
    ⌊x⌋ < ⌊x+y⌋ ↔ 1-y ≤ Int.fract x := by
  rw [Int.fract, ← Int.add_one_le_iff, Int.le_floor, Int.cast_add, Int.cast_one]
  constructor <;> intro h <;> linarith
lemma eadd (x y : ℝ) : (fourierChar (x+y) : ℂ) =
    (fourierChar x : ℂ) * (fourierChar y : ℂ) := by
  rw [AddChar.map_add_eq_mul, Circle.coe_mul]

lemma ezero : (fourierChar 0 : ℂ) = 1 := by simp

lemma eneg (x : ℝ) : (fourierChar (-x) : ℂ) = (starRingEnd ℂ) (fourierChar x : ℂ) := by
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

lemma eint (j : ℤ) : (fourierChar (j:ℝ) : ℂ) = 1 := by
  rw [fourierChar_apply]
  push_cast
  rw [show 2*(π:ℂ)*j*Complex.I = j*(2*(π:ℂ)*Complex.I) by ring,Complex.exp_int_mul_two_pi_mul_I]

lemma eperiod (x : ℝ) (j : ℤ) :
    (fourierChar (x-j) : ℂ) = (fourierChar x : ℂ) := by
  rw [sub_eq_add_neg,eadd,eneg,eint,map_one,mul_one]

lemma emag (x : ℝ) : ‖(fourierChar x : ℂ)‖ = 1 := by
  rw [fourierChar_apply,Complex.norm_exp_ofReal_mul_I]

lemma epow (x : ℝ) (m : ℕ) :
    (fourierChar ((m:ℝ)*x) : ℂ) = (fourierChar x : ℂ)^m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ,add_mul,one_mul,eadd,ih,pow_succ]

lemma chord (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    4*x ≤ ‖(fourierChar x : ℂ) - 1‖ := by
  have hs : 2*x ≤ sin (π*x) := by
    have h := Real.mul_le_sin (x:=π*x) (by positivity)
      (by nlinarith [Real.pi_pos])
    rwa [show 2/π*(π*x)=2*x by field_simp] at h
  have e : ‖(fourierChar x : ℂ) - 1‖^2 = (2*sin (π*x))^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
      emag,Complex.normSq_one,map_one,mul_one,fourierChar_apply,
      Complex.exp_ofReal_mul_I_re,mul_assoc,Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (π*x)]
  nlinarith [norm_nonneg ((fourierChar x : ℂ) - 1)]

lemma geom_est (n : ℕ) (x : ℝ) :
    ‖∑ t ∈ range n, (fourierChar ((t:ℝ)*x) : ℂ)‖ * ‖(fourierChar x : ℂ) - 1‖ ≤ 2 := by
  simp_rw [epow]
  rw [← norm_mul,geom_sum_mul,← epow]
  exact (norm_sub_le _ _).trans (by rw [emag,norm_one];norm_num)

lemma chord_abs (x : ℝ) (hx : |x| ≤ 1/2) :
    4*|x| ≤ ‖(fourierChar x : ℂ) - 1‖ := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at hx ⊢
    exact chord x h hx
  · rw [abs_of_nonpos h] at hx ⊢
    have q := chord (-x) (by linarith) hx
    rw [eneg,← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj] at q
    exact q

lemma chord_far (x d : ℝ) (h : ∀ z : ℤ, d ≤ |x-z|) :
    4*d ≤ ‖(fourierChar x : ℂ) - 1‖ := by
  let z := ⌊x+1/2⌋
  have t : |x-z| ≤ 1/2 := by
    unfold z
    exact abs_le.mpr ⟨by linarith [Int.floor_le (x+1/2)],
      by linarith [Int.lt_floor_add_one (x+1/2)]⟩
  have hc := chord_abs (x-z) t
  rw [eperiod] at hc
  linarith [h z]

lemma chord_arc (x : ℝ) (_h : |x| ≤ 1) :
    4*|x| *(1-|x|) ≤ ‖(fourierChar x : ℂ)-1‖ := by
  rw [mul_assoc]
  apply chord_far
  intro z
  by_cases hz : z = 0
  · rw [hz,Int.cast_zero,sub_zero]
    nlinarith [sq_nonneg |x|]
  have hz' : (1:ℝ) ≤ |(z:ℝ)| := by
    have : (1:ℤ) ≤ |z| := by rw [← Int.natCast_natAbs];omega
    exact_mod_cast this
  have hr : |(z:ℝ)| ≤ |x-z| + |x| := by
    rw [abs_sub_comm x]
    simpa only [sub_zero] using abs_sub_le (z:ℝ) x 0
  nlinarith [sq_nonneg (1-|x|)]

lemma triangular_weights (M : ℕ) :
    ∃ W : ℤ → ℕ, W 0 = M ∧
      (∀ z ∈ Icc (-(M:ℤ)) (M:ℤ), (W z:ℝ) + |(z:ℝ)| ≤ M) ∧
      ∀ f : ℤ → ℂ, (∑ j ∈ range M, ∑ k ∈ range M, f ((j:ℤ)-k)) =
        ∑ z ∈ Icc (-(M:ℤ)) (M:ℤ), W z * f z := by
  let D := range M ×ˢ range M
  let g := fun p : ℕ × ℕ => (p.1:ℤ)-p.2
  let S := fun z : ℤ => D.filter (fun p => g p = z)
  have mem (p : ℕ × ℕ) (z : ℤ) :
      p ∈ S z ↔ p.1 < M ∧ p.2 < M ∧ (p.1:ℤ)-p.2 = z := by
    simp [S,D,g,and_assoc]
  refine ⟨fun z => (S z).card,?_,?_,?_⟩
  · have h : S 0 = (range M).diag := by
      ext p
      rw [mem,mem_diag,mem_range]
      omega
    change (S 0).card = M
    rw [h,diag_card,card_range]
  · intro z hz
    have h := mem_Icc.mp hz
    have cap : (S z).card ≤ (range (M-z.natAbs)).card := by
      apply card_le_card_of_injOn (fun p : ℕ × ℕ => min p.1 p.2)
      · intro p hp
        have hs := (mem p z).mp hp
        apply mem_range.mpr
        change min p.1 p.2 < M-z.natAbs
        omega
      · intro p hp q hq e
        have hp' := (mem p z).mp hp
        have hq' := (mem q z).mp hq
        change min p.1 p.2 = min q.1 q.2 at e
        exact Prod.ext (by omega) (by omega)
    rw [card_range] at cap
    have i : ((S z).card:ℤ) + |z| ≤ (M:ℤ) := by rw [← Int.natCast_natAbs]; omega
    exact_mod_cast i
  · intro f
    have lt : ∀ p ∈ D, g p ∈ Icc (-(M:ℤ)) (M:ℤ) := by
      intro p hp
      simp only [D,mem_product,mem_range] at hp
      rw [mem_Icc]
      unfold g
      omega
    have regroup := sum_fiberwise_of_maps_to lt (fun p => f (g p))
    unfold D at regroup
    rw [sum_product] at regroup
    refine regroup.symm.trans ?_
    refine sum_congr rfl fun z _ => ?_
    change (∑ p ∈ S z, f (g p)) = ((S z).card : ℂ)*f z
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun p hp => congrArg f (mem_filter.mp hp).2

lemma grid_sums (M : ℕ) (hm : 0 < M) (z : ℤ) (hz : |(z:ℝ)| < M) (hn : z ≠ 0) :
    ∑ j ∈ range M, (fourierChar ((j:ℝ)*(-(z:ℝ)/M)) : ℂ) = 0 := by
  have hm' : (0:ℝ) < M := by positivity
  have hb : |-(z:ℝ)/M| < 1 := by
    rwa [abs_div,abs_neg,abs_of_pos hm',div_lt_one hm']
  have hg := chord_arc (-(z:ℝ)/M) hb.le
  have hpos : 0 < |-(z:ℝ)/M| :=
    abs_pos.mpr (div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hn)) hm'.ne')
  have hn1 : (fourierChar (-(z:ℝ)/M) : ℂ) - 1 ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by have := sub_pos.mpr hb; positivity) hg)
  simp_rw [epow]
  apply (mul_eq_zero.mp (show (∑ i ∈ range M, (fourierChar (-(z:ℝ)/M) : ℂ)^i) *
      ((fourierChar (-(z:ℝ)/M) : ℂ) - 1) = 0 from ?_)).resolve_right hn1
  rw [geom_sum_mul,← epow,show (M:ℝ)*(-(z:ℝ)/M) = ((-z:ℤ):ℝ) by push_cast;field_simp,
    eint,sub_self]

lemma grid_estimate {M W : ℕ} (hm : 0 < M) {z : ℤ}
    (hw : (W:ℝ) + |(z:ℝ)| ≤ M) (B : ℕ) :
    ((W:ℝ) / M^2) * ‖∑ j ∈ range B, (fourierChar ((j:ℝ)*(-(z:ℝ)/M)) : ℂ)‖ *
        |(z:ℝ)| ≤ 1 := by
  have hm' : (0:ℝ) < M := by positivity
  have hb : |-(z:ℝ)/M| ≤ 1 := by
    rw [abs_div,abs_neg,abs_of_pos hm',div_le_one hm']
    linarith [Nat.cast_nonneg (α:=ℝ) W]
  let t := ‖∑ j ∈ range B, (fourierChar ((j:ℝ)*(-(z:ℝ)/M)) : ℂ)‖
  have ht : 0 ≤ t := norm_nonneg _
  have lo := chord_arc (-(z:ℝ)/M) hb
  rw [abs_div,abs_neg,abs_of_pos hm'] at lo
  have h : t*(4*(|(z:ℝ)| / M)*(1-|(z:ℝ)| / M)) ≤ 2 :=
    (mul_le_mul_of_nonneg_left lo ht).trans (geom_est _ _)
  field_simp at h
  change ((W:ℝ) / M^2) * t * |(z:ℝ)| ≤ 1
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hw (show 0 ≤ t * |(z:ℝ)| by positivity)]

lemma square_expansion (M : ℕ) (x : ℝ) :
    ((‖∑ j ∈ range M, (fourierChar ((j:ℝ)*x) : ℂ)‖^2 : ℝ) : ℂ) =
    ∑ j ∈ range M, ∑ k ∈ range M, (fourierChar (((j:ℤ)-k:ℤ)*x) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← eneg,← eadd]
  push_cast
  rw [sub_mul,sub_eq_add_neg]

lemma kernel_series (M : ℕ) (hm : 0 < M) :
    let K := fun x : ℝ => ‖∑ j ∈ range M, (fourierChar ((j:ℝ)*x) : ℂ)‖^2/(M:ℝ)^2
    let D := Icc (-(M:ℤ)) (M:ℤ)
    ∃ c : ℕ → ℤ → ℂ,
      (∀ B x, ((∑ j ∈ range B, K (x-j/M) : ℝ) : ℂ) =
        ∑ z ∈ D, c B z * (fourierChar ((z:ℝ)*x) : ℂ)) ∧
      (∀ B, c B 0 = (B:ℂ)/M) ∧
      (∀ B, ∀ z ∈ D, ‖c B z‖ * |(z:ℝ)| ≤ 1) ∧
      (∀ z ∈ D, z ≠ 0 → c M z = 0) := by
  intro K D
  obtain ⟨W,h0,hw,he⟩ := triangular_weights M
  let c := fun (B : ℕ) (z : ℤ) =>
    ((W z : ℂ)/M^2) * ∑ j ∈ range B, (fourierChar ((j:ℝ)*(-(z:ℝ)/M)) : ℂ)
  have hm' : (M:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨c,?_,?_,?_,?_⟩
  · intro B x
    rw [Complex.ofReal_sum]
    unfold c
    simp_rw [mul_sum,sum_mul]
    rw [sum_comm (s:=D)]
    refine sum_congr rfl fun j _ => ?_
    unfold K
    rw [Complex.ofReal_div,square_expansion]
    rw [Complex.ofReal_pow,Complex.ofReal_natCast]
    let f := fun z : ℤ => (fourierChar ((z:ℝ)*(x-j/M)) : ℂ)
    change (∑ a ∈ range M, ∑ b ∈ range M, f ((a:ℤ)-b)) / (M:ℂ)^2 = _
    rw [he f,Finset.sum_div]
    refine sum_congr rfl fun z _ => ?_
    unfold f
    rw [show (z:ℝ)*(x-j/M) = (j:ℝ)*(-(z:ℝ)/M) + (z:ℝ)*x by ring,eadd]
    ring
  · intro B
    unfold c
    simp only [h0,Int.cast_zero,neg_zero,zero_div,mul_zero,ezero,sum_const,card_range,nsmul_eq_mul]
    field_simp
  · intro B z hz
    unfold c
    rw [norm_mul,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
    exact grid_estimate hm (hw z hz) B
  · intro z hz hn
    unfold c
    have h := hw z hz
    by_cases eq : W z = 0
    · simp [eq]
    rw [grid_sums M hm z (by linarith [show (0:ℝ)< W z by exact_mod_cast Nat.pos_of_ne_zero eq]) hn,
      mul_zero]

lemma kernel_tail {M R : ℕ} (hr : 0 < R) (hm : 256 * R^3 ≤ M)
    (x : ℝ) (sep : ∀ z : ℤ, 1/(16*(R:ℝ)) ≤ |x-z|) :
    ‖∑ j ∈ range M, (fourierChar ((j:ℝ)*x) : ℂ)‖^2/(M:ℝ)^2 ≤ 1/((M:ℝ)*R) := by
  have hr' : (0:ℝ) < R := by positivity
  have hM : (256:ℝ)*R^3 ≤ M := by exact_mod_cast hm
  have hm' : (0:ℝ) < M := lt_of_lt_of_le (by positivity) hM
  let y := ‖∑ j ∈ range M, (fourierChar ((j:ℝ)*x) : ℂ)‖
  have hy : 0 ≤ y := norm_nonneg _
  have h : y * (4*(1/(16*(R:ℝ)))) ≤ 2 :=
    (mul_le_mul_of_nonneg_left (chord_far _ _ sep) hy).trans (geom_est _ _)
  field_simp at h
  change y^2/(M:ℝ)^2 ≤ _
  field_simp
  have hy' : y^2 ≤ 256 * (R:ℝ)^2 := by nlinarith [sq_nonneg (R:ℝ)]
  nlinarith [mul_le_mul_of_nonneg_right hy' hr'.le]

lemma normalize_series {M : ℕ} (hm : 0 < M) (c : ℤ → ℂ)
    (h0 : c 0 = (M:ℂ)/M)
    (h : ∀ z ∈ Icc (-(M:ℤ)) (M:ℤ), z ≠ 0 → c z = 0) (x : ℝ) :
    ∑ z ∈ Icc (-(M:ℤ)) (M:ℤ), c z * (fourierChar ((z:ℝ)*x) : ℂ) = 1 := by
  rw [sum_eq_single_of_mem 0 (by simp)]
  · rw [h0,div_self (by exact_mod_cast hm.ne'),Int.cast_zero,zero_mul,ezero,mul_one]
  · exact fun z hz hn => by rw [h z hz hn,zero_mul]

lemma miss_far (x t s d : ℝ) (hs : 0 ≤ s) (hs' : s < 1)
    (h : ∀ z : ℤ, d ≤ |x-z|) (h' : ∀ z : ℤ, d ≤ |x+t-z|)
    (disagrees : (s < 1-t ∧ 1-t ≤ Int.fract x) ∨ (1-t ≤ s ∧ Int.fract x < 1-t)) :
    ∀ z : ℤ, d ≤ |x-s-z| := by
  have le := Int.floor_le x
  have lt := Int.lt_floor_add_one x
  have a := h ⌊x⌋
  have b := h (⌊x⌋+1)
  have c := h' (⌊x⌋+1)
  rw [abs_of_nonneg (by linarith)] at a
  push_cast at b c
  rw [abs_of_nonpos (by linarith)] at b
  unfold Int.fract at disagrees
  intro z
  rcases disagrees with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · rw [abs_of_nonneg (by linarith)] at c
    by_cases hz : z ≤ ⌊x⌋
    · have h0 : (z:ℝ) ≤ ⌊x⌋ := by exact_mod_cast hz
      exact le_trans (by linarith) (le_abs_self _)
    · have h1 : (⌊x⌋:ℝ)+1 ≤ z := by exact_mod_cast (show ⌊x⌋+1 ≤ z by omega)
      exact le_trans (by linarith) (neg_le_abs _)
  · rw [abs_of_nonpos (by linarith)] at c
    by_cases hz : z < ⌊x⌋
    · have h0 : (z:ℝ)+1 ≤ ⌊x⌋ := by exact_mod_cast (show z+1 ≤ ⌊x⌋ by omega)
      exact le_trans (by linarith) (le_abs_self _)
    · have h1 : (⌊x⌋:ℝ) ≤ z := by exact_mod_cast (show ⌊x⌋ ≤ z by omega)
      exact le_trans (by linarith) (neg_le_abs _)

lemma sampled_indicator (M R : ℕ) (hr : 0 < R) (hm : 256*R^3 ≤ M)
    (a x : ℝ) (ha : 0 ≤ a)
    (h : ∀ z : ℤ, 1/(16*(R:ℝ)) ≤ |x-z|)
    (h' : ∀ z : ℤ, 1/(16*(R:ℝ)) ≤ |x+a-z|) :
    let K := fun x : ℝ => ‖∑ j ∈ range M, (fourierChar ((j:ℝ)*x) : ℂ)‖^2/(M:ℝ)^2
    let B := ⌈(1-a)*M⌉₊
    (∑ j ∈ range M, K (x-j/M)) = 1 →
    |(1-∑ j ∈ range B, K (x-j/M)) - (if ⌊x⌋ < ⌊x+a⌋ then 1 else 0)| ≤ 1/(R:ℝ) := by
  intro K B mass
  let f := fun j : ℕ => K (x-j/M)
  have hm' : (0:ℝ) < M := by exact_mod_cast (lt_of_lt_of_le (by positivity) hm)
  have hr' : (0:ℝ) < R := by positivity
  have sub : range B ⊆ range M :=
    range_mono (Nat.ceil_le.mpr (by nlinarith))
  have iffB (j : ℕ) : j < B ↔ (j:ℝ)/M < 1-a := by
    unfold B
    rw [Nat.lt_ceil,div_lt_iff₀ hm']
  have pos (j : ℕ) : 0 ≤ f j := by unfold f K; positivity
  have small (J : Finset ℕ) (hj : J ⊆ range M) (bad : ∀ j ∈ J,
      ((j:ℝ)/M < 1-a ∧ 1-a ≤ Int.fract x) ∨ (1-a ≤ (j:ℝ)/M ∧ Int.fract x < 1-a)) :
      ∑ j ∈ J, f j ≤ 1/(R:ℝ) := by
    have hb : (J.card:ℝ) ≤ M := by exact_mod_cast (card_le_card hj).trans (card_range _).le
    have pt : ∀ j ∈ J, f j ≤ 1/((M:ℝ)*R) := by
      intro j hJ
      have hu : (j:ℝ)/M < 1 := (div_lt_one hm').mpr (by exact_mod_cast mem_range.mp (hj hJ))
      exact kernel_tail hr hm _ (miss_far x a _ _ (by positivity) hu h h' (bad j hJ))
    refine (sum_le_card_nsmul J f _ pt).trans ?_
    rw [nsmul_eq_mul]
    field_simp
    exact hb
  simp only [jump]
  change |(1-∑ j ∈ range B, f j) - (if 1-a ≤ Int.fract x then 1 else 0)| ≤ _
  by_cases hit : 1-a ≤ Int.fract x
  · have hb := small (range B) sub fun j hj => Or.inl ⟨(iffB j).mp (mem_range.mp hj),hit⟩
    rw [if_pos hit,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (sum_nonneg (fun j _ => pos j))]
    exact hb
  · have hb := small (range M \ range B) sdiff_subset fun j hj => Or.inr
      ⟨le_of_not_gt (fun hh => (mem_sdiff.mp hj).2 (mem_range.mpr ((iffB j).mpr hh))),lt_of_not_ge hit⟩
    have eq := sum_sdiff_eq_sub (f:=f) sub
    change (∑ j ∈ range M, f j) = 1 at mass
    rw [mass] at eq
    rw [if_neg hit,sub_zero,← eq,abs_of_nonneg (sum_nonneg (fun j _ => pos j))]
    exact hb

lemma one_axis (M R : ℕ) (hr : 0 < R) (hm : 256*R^3 ≤ M)
    (a : ℝ) (ha : 0 < a) (ha' : a < 1)
    (sep : ∀ i : ℕ, 0 < i → i ≤ R → ∀ z : ℤ, 1/(16*(R:ℝ)) ≤ |i*a-z|) :
    let D := Icc (-(M:ℤ)) (M:ℤ)
    ∃ X : ℕ → ℝ, ∃ C : ℤ → ℂ,
      C 0 = (a:ℂ) ∧ (∀ z ∈ D, ‖C z‖ * max 1 |(z:ℝ)| ≤ 1) ∧
      (∀ i : ℕ, (X i:ℂ) = ∑ z ∈ D, C z * (fourierChar ((z:ℝ)*(i*a)) : ℂ)) ∧
      (∀ i, |X i| ≤ 2) ∧
      ∀ i < R, |X i - (if ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ then 1 else 0)| ≤ 2/(R:ℝ) := by
  intro D
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hm
  have hMp : (0:ℝ) < M := by positivity
  let K := fun x : ℝ => ‖∑ j ∈ range M, (fourierChar ((j:ℝ)*x) : ℂ)‖^2/(M:ℝ)^2
  let B := ⌈(1-a)*M⌉₊
  have bpos : 0 < B := Nat.lt_ceil.mpr (by rw [Nat.cast_zero];exact mul_pos (by linarith) hMp)
  have bmax : B ≤ M := Nat.ceil_le.mpr (by nlinarith)
  let f := fun (x : ℝ) (j : ℕ) => K (x-j/M)
  have nonneg (x : ℝ) (j : ℕ) : 0 ≤ f x j := by unfold f K; positivity
  obtain ⟨c,expansion,center,bound,vanish⟩ := kernel_series M hM
  have mass (x : ℝ) : ∑ j ∈ range M, f x j = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_one]
    exact (expansion M x).trans (normalize_series hM (c M) (center M) vanish x)
  let P := fun x : ℝ => ∑ j ∈ range B, f x j
  have small (x : ℝ) : P x ≤ 1 := by
    exact (sum_le_sum_of_subset_of_nonneg (range_mono bmax)
      (fun j _ _ => nonneg x j)).trans (mass x).le
  have atzero : P 0 = 1 := by
    have h : f 0 0 = 1 := by
      unfold f K
      simp [hM.ne']
    exact le_antisymm (small 0) (h ▸ single_le_sum
      (s:=range B) (f:=f 0) (fun j _ => nonneg 0 j) (mem_range.mpr bpos))
  let X := fun i : ℕ => a+(B:ℝ)/M-P (i*a)
  let C := fun z : ℤ => (if z = 0 then (a:ℂ)+(B:ℂ)/M else 0) - c B z
  have origin : C 0 = (a:ℂ) := by simp [C,center]
  refine ⟨X,C,origin,?_,?_,?_,?_⟩
  · intro z hz
    by_cases e : z = 0
    · rw [e,origin,Int.cast_zero,abs_zero,max_eq_left (by norm_num),mul_one,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
      exact ha'.le
    have hh : 1 ≤ |(z:ℝ)| := by
      have : (1:ℤ) ≤ |z| := by rw [← Int.natCast_natAbs];omega
      exact_mod_cast this
    simp only [C,if_neg e,zero_sub,norm_neg,max_eq_right hh]
    exact bound B z hz
  · intro i
    unfold X C
    rw [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_div,
      Complex.ofReal_natCast,Complex.ofReal_natCast]
    have hp : (P (i*a):ℂ) = ∑ z ∈ D, c B z * (fourierChar ((z:ℝ)*(i*a)) : ℂ) :=
      expansion B _
    simp_rw [sub_mul]
    rw [sum_sub_distrib,hp]
    congr 1
    simp [ite_mul,D]
  · intro i
    have hp : 0 ≤ P (i*a) := sum_nonneg fun j _ => nonneg _ j
    have hb : (B:ℝ)/M ≤ 1 := (div_le_one hMp).mpr (by exact_mod_cast bmax)
    unfold X
    exact abs_le.mpr ⟨by linarith [small (i*a),show (0:ℝ) ≤ B/M by positivity],by linarith⟩
  · intro i hi
    have aux : |(1-P (i*a)) - (if ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ then 1 else 0)| ≤ 1/(R:ℝ) := by
      by_cases h : i = 0
      · subst i
        have h0 : ⌊a⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨ha.le,ha'⟩
        simp [atzero,h0]
      have hj := sep (i+1) (by omega) hi
      simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hj ⊢
      exact sampled_indicator M R hr hm a (i*a) ha.le
        (sep i (by omega) hi.le) hj (mass _)
    have hR : R ≤ M := by
      have hz : R ≤ R^3 := Nat.le_self_pow (by decide) _
      omega
    have hδ : |a+(B:ℝ)/M-1| ≤ 1/(R:ℝ) := by
      apply le_trans _ (one_div_le_one_div_of_le (by positivity : (0:ℝ) < R)
        (show (R:ℝ) ≤ M by exact_mod_cast hR))
      have h0 : (1-a)*(M:ℝ) ≤ B := Nat.le_ceil _
      have h1 : (B:ℝ) < (1-a)*M+1 := Nat.ceil_lt_add_one (by nlinarith)
      rw [abs_le]
      constructor <;> field_simp <;> nlinarith
    unfold X
    rw [show 2/(R:ℝ)=1/(R:ℝ)+1/(R:ℝ) by ring]
    rw [abs_le] at aux hδ ⊢
    constructor <;> linarith

lemma mul_error {R : ℕ} (hR : 0 < R) (x y p q : ℝ)
    (hy : |y| ≤ 2) (hp : |p| ≤ 1)
    (hx : |x-p| ≤ 2/(R:ℝ)) (hq : |y-q| ≤ 2/(R:ℝ)) :
    |p*q-x*y| ≤ 6/(R:ℝ) := by
  have a := mul_le_mul hx hy (abs_nonneg _) (by positivity)
  have b := mul_le_mul hq hp (abs_nonneg _) (by positivity)
  rw [← abs_mul] at a b
  rw [abs_le] at a b ⊢
  rw [show 6/(R:ℝ)=2/(R:ℝ)*2+2/(R:ℝ)*1 by ring]
  constructor <;> linarith

lemma block_error {R n : ℕ} {a b : ℝ} (hR : 0 < R) (hn : n ≤ R)
    (X Y : ℕ → ℝ) (hy : ∀ i, |Y i| ≤ 2)
    (hx : ∀ i < R, |X i - (if ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ then 1 else 0)| ≤ 2/(R:ℝ))
    (hz : ∀ i < R, |Y i - (if ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋ then 1 else 0)| ≤ 2/(R:ℝ)) :
    let hit := fun i : ℕ => ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
    let u := fun i : ℕ => if hit i then (1:ℝ) else 0
    |(∑ i ∈ range n, u i) - ∑ i ∈ range n, X i * Y i| ≤ 6 := by
  intro hit u
  let p := fun (v : ℝ) (i : ℕ) => if ⌊i*v⌋ < ⌊(i+1:ℕ)*v⌋ then (1:ℝ) else 0
  have hp (i : ℕ) : |p a i| ≤ 1 := by unfold p; split <;> norm_num
  have hu (i : ℕ) : u i = p a i * p b i := by
    simp only [u,hit,p]
    split_ifs <;> try norm_num
    all_goals tauto
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have le : ∀ i ∈ range n, |u i - X i * Y i| ≤ 6/(R:ℝ) := by
    intro i hi
    have hi' := (mem_range.mp hi).trans_le hn
    rw [hu]
    exact mul_error hR _ _ _ _ (hy i) (hp i) (hx i hi') (hz i hi')
  refine (sum_le_card_nsmul _ _ _ le).trans ?_
  rw [nsmul_eq_mul,card_range]
  calc
    _ ≤ (R:ℝ)*(6/R) := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    _ = 6 := by field_simp

lemma remove_origin (D : Finset ℤ) (hD : 0 ∈ D)
    (n : ℕ) (a b : ℝ) (X Y : ℕ → ℝ) (A B : ℤ → ℂ)
    (ha : A 0 = (a:ℂ)) (hb : B 0 = (b:ℂ))
    (hx : ∀ i : ℕ, (X i:ℂ) = ∑ z ∈ D, A z * (fourierChar ((z:ℝ)*(i*a)) : ℂ))
    (hy : ∀ i : ℕ, (Y i:ℂ) = ∑ z ∈ D, B z * (fourierChar ((z:ℝ)*(i*b)) : ℂ)) :
    let U := (D ×ˢ D).erase (0,0)
    let f := fun p : ℤ × ℤ => (p.1:ℝ)*a+(p.2:ℝ)*b
    |(∑ i ∈ range n, X i * Y i) - n*(a*b)| ≤
      ∑ p ∈ U, ‖A p.1‖ * ‖B p.2‖ *
        ‖∑ j ∈ range n, (fourierChar ((j:ℝ)*f p) : ℂ)‖ := by
  intro U f
  let F := fun p : ℤ × ℤ => A p.1 * B p.2 *
      ∑ j ∈ range n, (fourierChar ((j:ℝ)*f p) : ℂ)
  have h0 : F (0,0) = (n:ℂ)*(a*b:ℝ) := by simp [F,f,ha,hb]; ring
  have eq : ((∑ i ∈ range n, X i * Y i : ℝ) : ℂ) = ∑ p ∈ D ×ˢ D, F p := by
    rw [Complex.ofReal_sum]
    unfold F
    simp_rw [mul_sum]
    rw [sum_comm (s:=D ×ˢ D)]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_mul,hx,hy,Finset.sum_product,sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    dsimp only [f]
    rw [show (i:ℝ)*(u*a+v*b) = u*(i*a)+v*(i*b) by ring,eadd]
    ring
  have fin : (((∑ i ∈ range n, X i * Y i) - n*(a*b) : ℝ) : ℂ) = ∑ p ∈ U, F p := by
    rw [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast,eq,← h0]
    exact (sum_erase_eq_sub (mem_product.mpr ⟨hD,hD⟩)).symm
  have norm := norm_sum_le U F
  rw [← fin,Complex.norm_real,Real.norm_eq_abs] at norm
  simpa only [F,norm_mul] using norm

lemma reciprocal_sum {α : Type} (s : Finset α) (g : α → ℕ) (L : ℕ)
    (hs : s.card ≤ 2^L) (inj : Set.InjOn g ↑s) :
    ∑ i ∈ s, 1 / ((g i : ℝ)+1) ≤ L + (2:ℝ) := by
  let f := fun j : ℕ => 1 / ((j:ℝ)+1)
  let t := s.image g
  let N := 2^L
  have hN : (0:ℝ) < N := by unfold N; positivity
  have h1 : ∑ j ∈ range N, f j ≤ 1 + (L:ℝ) := by
    have h := harmonic_le_one_add_log N
    have eq : (harmonic N : ℝ) = ∑ j ∈ range N, f j := by
      simp [harmonic,f,one_div]
    rw [← eq]
    refine h.trans (add_le_add le_rfl ?_)
    unfold N
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α:=ℝ) L]
  have ht : t.card ≤ N := card_image_le.trans hs
  have h2 : ∑ j ∈ t \ range N, f j ≤ 1 := by
    have hle : ∀ j ∈ t \ range N, f j ≤ 1/(N:ℝ) := by
      intro j hj
      have hnj := le_of_not_gt (fun h => (mem_sdiff.mp hj).2 (mem_range.mpr h))
      exact one_div_le_one_div_of_le hN (by linarith [show (N:ℝ) ≤ j by exact_mod_cast hnj])
    refine (sum_le_card_nsmul _ _ _ hle).trans ?_
    have hk : (((t \ range N).card:ℕ):ℝ) ≤ N :=
      by exact_mod_cast (card_le_card (sdiff_subset (s:=t) (t:=range N))).trans ht
    rw [nsmul_eq_mul]
    field_simp
    exact hk
  have h0 : t ⊆ t \ range N ∪ range N := by
    intro j hj
    by_cases h : j ∈ range N
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hj,h⟩)
  change ∑ i ∈ s, f (g i) ≤ _
  rw [← sum_image inj]
  refine (sum_le_sum_of_subset_of_nonneg h0 (fun i _ _ => by unfold f;positivity)).trans ?_
  rw [sum_union sdiff_disjoint]
  linarith

lemma separated_sum {α : Type} (s : Finset α) (f : α → ℝ) (L : ℕ) (B : ℝ)
    (hB : 0 < B) (hs : s.card ≤ 2^L)
    (zero : ∀ p ∈ s, ∀ z : ℤ, 1 ≤ B * |f p - z|)
    (sep : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → ∀ z : ℤ, 1 ≤ B * |f p - f q - z|) :
    ∑ p ∈ s, 1/(2*Int.fract (f p)) ≤ B*(L+2) := by
  let v := fun p => B * Int.fract (f p)
  let g := fun p => ⌊v p⌋₊
  have hv (p : α) : 0 ≤ v p := mul_nonneg hB.le (Int.fract_nonneg _)
  have hv' (p : α) (hp : p ∈ s) : 1 ≤ v p := by
    have h := zero p hp ⌊f p⌋
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))] at h
    exact h
  have inj : Set.InjOn g ↑s := by
    intro p hp q hq e
    by_contra ne
    have h := sep p hp q hq ne (⌊f p⌋ - ⌊f q⌋)
    have he : |v p-v q| < 1 := by
      have h1 : (g p:ℝ) ≤ v p := Nat.floor_le (hv p)
      have h2 : (g q:ℝ) ≤ v q := Nat.floor_le (hv q)
      have h3 : v p < (g p:ℝ) + 1 := Nat.lt_floor_add_one _
      have h4 : v q < (g q:ℝ) + 1 := Nat.lt_floor_add_one _
      rw [e] at h1 h3
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    unfold v at he
    rw [← mul_sub,abs_mul,abs_of_pos hB] at he
    rw [Int.cast_sub,show f p - f q - ((⌊f p⌋:ℝ)-⌊f q⌋) =
      Int.fract (f p)-Int.fract (f q) by unfold Int.fract;ring] at h
    exact (not_lt.mpr h) he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (reciprocal_sum s g L hs inj) hB.le)
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have h1 := hv' p hp
  have h2 : (g p:ℝ) ≤ v p := Nat.floor_le (hv p)
  have h3 : 0 < Int.fract (f p) := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one h1) hB.le
  unfold v at h1 h2
  field_simp
  nlinarith

lemma geom_frac (x : ℝ) (n : ℕ) (hn : 0 < Int.fract x) :
    ‖∑ j ∈ range n, (fourierChar ((j:ℝ)*x) : ℂ)‖ ≤
      1/(2*Int.fract x) + 1/(2*Int.fract (-x)) := by
  have neg := Int.fract_neg hn.ne'
  have hp : 0 < Int.fract (-x) := by rw [neg]; linarith [Int.fract_lt_one x]
  have h := geom_est n x
  let t := ‖∑ j ∈ range n, (fourierChar ((j:ℝ)*x) : ℂ)‖
  have ht : 0 ≤ t := norm_nonneg _
  have e (j : ℤ) (hj : |x-j| ≤ 1/2) : t*(4*|x-j|) ≤ 2 := by
    have hc := chord_abs (x-j) hj
    rw [eperiod] at hc
    exact (mul_le_mul_of_nonneg_left hc ht).trans h
  rcases le_total (Int.fract x) (1/2) with hle|hle
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hw : 0 ≤ x - ⌊x⌋ := hn.le
    have he := e ⌊x⌋ (by rw [abs_of_nonneg hw];exact hle)
    rw [abs_of_nonneg hw] at he
    change t * (4*Int.fract x) ≤ 2 at he
    exact (le_div_iff₀ (by positivity)).mpr (by change t*(2*Int.fract x) ≤ 1;linarith)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have hw : |x-((⌊x⌋+1:ℤ):ℝ)| = Int.fract (-x) := by
      rw [neg,Int.cast_add,Int.cast_one,abs_of_neg (by linarith [Int.lt_floor_add_one x])]
      unfold Int.fract
      ring
    have he := e (⌊x⌋+1) (by rw [hw,neg];linarith)
    rw [hw] at he
    exact (le_div_iff₀ (by positivity)).mpr (by change t*(2*Int.fract (-x)) ≤ 1;linarith)

lemma geom_packing {α : Type} (s : Finset α) (f : α → ℝ) (L n : ℕ) (B : ℝ)
    (hB : 0 < B) (hs : s.card ≤ 2^L)
    (zero : ∀ p ∈ s, ∀ z : ℤ, 1 ≤ B * |f p - z|)
    (sep : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → ∀ z : ℤ, 1 ≤ B * |f p - f q - z|) :
    ∑ p ∈ s, ‖∑ j ∈ range n, (fourierChar ((j:ℝ)*f p) : ℂ)‖ ≤ 2*B*(L+2) := by
  have hpos (p : α) (hp : p ∈ s) : 0 < Int.fract (f p) := by
    have h := zero p hp ⌊f p⌋
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))] at h
    exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one h) hB.le
  have neg : ∀ p ∈ s, ∀ z : ℤ, 1 ≤ B * |-f p - z| := by
    intro p hp z
    have h := zero p hp (-z)
    rw [Int.cast_neg,← abs_neg (f p - -(z:ℝ)),show -(f p - -(z:ℝ)) = -f p - z by ring] at h
    exact h
  have sepn : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → ∀ z : ℤ, 1 ≤ B * |-f p - -f q - z| := by
    intro p hp q hq ne z
    rw [show -f p - -f q - z = f q - f p - z by ring]
    exact sep q hq p hp ne.symm z
  refine (sum_le_sum (fun p hp => geom_frac (f p) n (hpos p hp))).trans ?_
  rw [sum_add_distrib]
  have a := separated_sum s f L B hB hs zero sep
  have b := separated_sum s (fun p => -f p) L B hB hs neg sepn
  linarith

lemma level_bounds (j : ℤ) :
    let u := Nat.log 2 (max 1 j.natAbs)
    (2:ℝ)^u ≤ max 1 |(j:ℝ)| ∧ max 1 |(j:ℝ)| ≤ 2*2^u := by
  intro u
  have h : ((max 1 j.natAbs:ℕ):ℝ) = max 1 |(j:ℝ)| := by
    rw [Nat.cast_max,Nat.cast_one,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [← h]
  constructor
  · exact_mod_cast Nat.pow_log_le_self 2 (show max 1 j.natAbs ≠ 0 by omega)
  · have h' := Nat.lt_pow_succ_log_self (b:=2) (by decide) (max 1 j.natAbs)
    rw [pow_succ,mul_comm] at h'
    exact_mod_cast h'.le

lemma local_spacing {M : ℕ} {C a b U V : ℝ} (hc : 0 < C)
    (sep : ∀ u v : ℤ, (u,v) ≠ (0,0) → u.natAbs ≤ 2*M → v.natAbs ≤ 2*M →
      ∀ z : ℤ, 1 ≤ C * max 1 |(u:ℝ)| * max 1 |(v:ℝ)| * |u*a+v*b-z|)
    (u v : ℤ) (hne : (u,v) ≠ (0,0)) (hu : u.natAbs ≤ 2*M) (hv : v.natAbs ≤ 2*M)
    (hw : max 1 |(u:ℝ)| ≤ 4*U) (ht : max 1 |(v:ℝ)| ≤ 4*V) (z : ℤ) :
    1 ≤ 16*C*U*V * |u*a+v*b-z| := by
  refine (sep u v hne hu hv z).trans ?_
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  calc
    _ ≤ C * (4*U) * (4*V) := by
      have : 0 < U := by linarith [le_max_left (1:ℝ) |(u:ℝ)|]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hw hc.le) ht (by positivity) (by positivity)
    _ = _ := by ring

lemma box_sum (n L M : ℕ) (a b C U V : ℝ) (hC : 0 < C) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (A B : ℤ → ℂ) (s : Finset (ℤ × ℤ)) (hs : s.card ≤ 2^L)
    (sep : ∀ u v : ℤ, (u,v) ≠ (0,0) → u.natAbs ≤ 2*M → v.natAbs ≤ 2*M →
      ∀ z : ℤ, 1 ≤ C * max 1 |(u:ℝ)| * max 1 |(v:ℝ)| * |u*a+v*b-z|)
    (sel : ∀ p ∈ s, p ≠ (0,0) ∧ p.1.natAbs ≤ M ∧ p.2.natAbs ≤ M ∧
      |(p.1:ℝ)| ≤ 2*U ∧ |(p.2:ℝ)| ≤ 2*V ∧ ‖A p.1‖ * U ≤ 1 ∧ ‖B p.2‖ * V ≤ 1) :
    let f := fun p : ℤ × ℤ => (p.1:ℝ)*a+(p.2:ℝ)*b
    ∑ p ∈ s, ‖A p.1‖ * ‖B p.2‖ *
      ‖∑ j ∈ range n, (fourierChar ((j:ℝ)*f p) : ℂ)‖ ≤ 32*C*(L+2) := by
  intro f
  have hu : 0 < U := by linarith
  have hv : 0 < V := by linarith
  let S := 16*C*U*V
  have hz (p : ℤ × ℤ) (hp : p ∈ s) (z : ℤ) : 1 ≤ S * |f p-z| := by
    obtain ⟨e,hi,hj,hx,hy,_⟩ := sel p hp
    exact local_spacing hC sep p.1 p.2 e (by omega) (by omega)
      (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith)) z
  have hd (p : ℤ × ℤ) (hp : p ∈ s) (q : ℤ × ℤ) (hq : q ∈ s) (ne : p ≠ q)
      (z : ℤ) : 1 ≤ S * |f p - f q - z| := by
    obtain ⟨_,hi,hj,hx,hy,_⟩ := sel p hp
    obtain ⟨_,hi',hj',hx',hy',_⟩ := sel q hq
    have he : (p.1-q.1,p.2-q.2) ≠ (0,0) :=
      fun eq => ne (Prod.ext (by have := congrArg Prod.fst eq;dsimp at this;omega)
        (by have := congrArg Prod.snd eq;dsimp at this;omega))
    rw [show f p - f q = ((p.1-q.1:ℤ):ℝ)*a + ((p.2-q.2:ℤ):ℝ)*b by unfold f;push_cast;ring]
    apply local_spacing hC sep _ _ he
    · omega
    · omega
    · rw [Int.cast_sub]
      exact max_le (by linarith) ((abs_sub _ _).trans (by linarith))
    · rw [Int.cast_sub]
      exact max_le (by linarith) ((abs_sub _ _).trans (by linarith))
  have total := geom_packing s f L n S (by unfold S;positivity) hs hz hd
  apply le_of_mul_le_mul_right _ (mul_pos hu hv)
  rw [sum_mul]
  refine le_trans ?_ (total.trans (le_of_eq (by unfold S; ring)))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨_,_,_,_,_,ha,hb⟩ := sel p hp
  have bound : ‖A p.1‖ * U * (‖B p.2‖ * V) ≤ 1 :=
    (mul_le_mul ha hb (by positivity) zero_le_one).trans (by norm_num)
  let t := ‖∑ j ∈ range n, (fourierChar ((j:ℝ)*f p) : ℂ)‖
  have h := mul_le_mul_of_nonneg_right bound (show 0 ≤ t from norm_nonneg _)
  change ‖A p.1‖ * ‖B p.2‖ * t * (U*V) ≤ t
  linarith

lemma dyadic_sum (n L M : ℕ) (a b C : ℝ) (hC : 0 < C) (hM : M ≤ 2^L)
    (A B : ℤ → ℂ)
    (sep : ∀ u v : ℤ, (u,v) ≠ (0,0) → u.natAbs ≤ 2*M → v.natAbs ≤ 2*M →
      ∀ z : ℤ, 1 ≤ C * max 1 |(u:ℝ)| * max 1 |(v:ℝ)| * |u*a+v*b-z|) :
    let D := Icc (-(M:ℤ)) (M:ℤ)
    let T := (D ×ˢ D).erase (0,0)
    let f := fun p : ℤ × ℤ => (p.1:ℝ)*a+(p.2:ℝ)*b
    (∀ z ∈ D, ‖A z‖ * max 1 |(z:ℝ)| ≤ 1) →
    (∀ z ∈ D, ‖B z‖ * max 1 |(z:ℝ)| ≤ 1) →
    ∑ p ∈ T, ‖A p.1‖ * ‖B p.2‖ *
      ‖∑ j ∈ range n, (fourierChar ((j:ℝ)*f p) : ℂ)‖ ≤ 64*C*(L+3)^3 := by
  intro D T f hA hB
  let g := fun z : ℤ => Nat.log 2 (max 1 z.natAbs)
  let level := fun p : ℤ × ℤ => (g p.1,g p.2)
  let bins := range (L+1) ×ˢ range (L+1)
  let F := fun p : ℤ × ℤ => ‖A p.1‖ * ‖B p.2‖ *
      ‖∑ j ∈ range n, (fourierChar ((j:ℝ)*f p) : ℂ)‖
  have size (z : ℤ) (hz : z ∈ D) : z.natAbs ≤ M := by
    have := mem_Icc.mp hz
    omega
  have inside (z : ℤ) (hz : z ∈ D) : g z < L+1 := by
    have bound : max 1 z.natAbs ≤ 2^L := max_le (by exact Nat.one_le_two_pow) ((size z hz).trans hM)
    have h := Nat.log_mono_right (b:=2) bound
    rw [Nat.log_pow (by decide : 1 < 2)] at h
    exact Nat.lt_succ_of_le h
  have idx : ∀ p ∈ T, level p ∈ bins := by
    intro p hp
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_erase.mp hp).2
    exact mem_product.mpr ⟨mem_range.mpr (inside p.1 hu),mem_range.mpr (inside p.2 hv)⟩
  have cd : D.card ≤ 2^(L+2) := by
    unfold D
    rw [Int.card_Icc,pow_add]
    have : 0 < 2^L := by positivity
    omega
  have ct : T.card ≤ 2^(L+2+(L+2)) := by
    rw [pow_add]
    refine (card_le_card (erase_subset _ _)).trans ?_
    rw [card_product]
    exact Nat.mul_le_mul cd cd
  let E := L+2+(L+2)
  have bin (p : ℕ × ℕ) :
      ∑ q ∈ T with level q = p, F q ≤ 32*C*((E:ℝ)+2) := by
    refine box_sum n E M a b C (2^p.1) (2^p.2) hC
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)) A B _
      ((card_le_card (filter_subset _ _)).trans ct) sep ?_
    intro q hq
    obtain ⟨ht,hp⟩ := mem_filter.mp hq
    obtain ⟨ne,hd⟩ := mem_erase.mp ht
    obtain ⟨hu,hv⟩ := mem_product.mp hd
    change (g q.1,g q.2) = p at hp
    have u := (Prod.mk.inj (show (g q.1,g q.2) = (p.1,p.2) from hp)).1
    have v := (Prod.mk.inj (show (g q.1,g q.2) = (p.1,p.2) from hp)).2
    rw [← u,← v]
    obtain ⟨u0,u1⟩ := level_bounds q.1
    obtain ⟨v0,v1⟩ := level_bounds q.2
    exact ⟨ne,size _ hu,size _ hv,(le_max_right _ _).trans u1,(le_max_right _ _).trans v1,
      (mul_le_mul_of_nonneg_left u0 (norm_nonneg _)).trans (hA _ hu),
      (mul_le_mul_of_nonneg_left v0 (norm_nonneg _)).trans (hB _ hv)⟩
  change ∑ p ∈ T, F p ≤ _
  rw [← sum_fiberwise_of_maps_to idx F]
  refine (sum_le_card_nsmul bins _ _ (fun p _ => bin p)).trans ?_
  unfold bins E
  rw [card_product,card_range,nsmul_eq_mul]
  push_cast
  have aux : 0 ≤ C * ((L:ℝ)+3)*((L:ℝ)+2) := by positivity
  nlinarith [show 0 ≤ C * ((L:ℝ)+3) by positivity]

lemma poly_scale : ∃ Q : ℝ, 0 < Q ∧ ∀ t : ℕ,
    (↑(32+30*t:ℕ)+3:ℝ)^3 ≤ Q*2^t := by
  obtain ⟨K,hK⟩ := (tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1:ℝ) < 2)).bddAbove_range
  have aux (t : ℕ) : (t:ℝ)^3 ≤ K*2^t :=
    (div_le_iff₀ (by positivity)).mp (hK (Set.mem_range_self t))
  have pos : 0 < K := by have h := aux 1; norm_num at h; linarith
  refine ⟨35^3*K*2,by positivity,?_⟩
  intro t
  calc
    _ ≤ (35*((t:ℝ)+1))^3 := by
      push_cast
      exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) t]) _
    _ = 35^3*((↑(t+1:ℕ):ℝ)^3) := by push_cast;ring
    _ ≤ 35^3*(K*2^(t+1)) := mul_le_mul_of_nonneg_left (aux _) (by positivity)
    _ = _ := by ring

lemma grid_scale {r t : ℕ} (h : r ≤ 4^t) :
    256*(256*r^5)^3 ≤ 2^(32+30*t) := by
  calc
    _ ≤ 256*(256*(4^t)^5)^3 := by gcongr
    _ = _ := by
      rw [show 4 = (2:ℕ)^2 by decide,show 256 = (2:ℕ)^8 by decide,← pow_mul,← pow_mul,
        ← pow_add,← pow_mul,← pow_add]
      congr 1
      ring

lemma linear_to_box (M L R n : ℕ) (a b C : ℝ) (hR : 0 < R) (hn : n ≤ R)
    (hm : 256*R^3 ≤ M) (hm' : M ≤ 2^L) (hc : 0 < C)
    (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (sa : ∀ i : ℕ, 0 < i → i ≤ R → ∀ z : ℤ, 1/(16*(R:ℝ)) ≤ |i*a-z|)
    (sb : ∀ i : ℕ, 0 < i → i ≤ R → ∀ z : ℤ, 1/(16*(R:ℝ)) ≤ |i*b-z|)
    (sep : ∀ u v : ℤ, (u,v) ≠ (0,0) → u.natAbs ≤ 2*M → v.natAbs ≤ 2*M →
      ∀ z : ℤ, 1 ≤ C * max 1 |(u:ℝ)| * max 1 |(v:ℝ)| * |u*a+v*b-z|) :
    let hit := fun i : ℕ => ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
    let u := fun i : ℕ => if hit i then (1:ℝ) else 0
    |(∑ i ∈ range n, u i) - n*(a*b)| ≤ 6+64*C*(L+3)^3 := by
  intro hit u
  obtain ⟨X,A,x0,xa,xe,_,xp⟩ := one_axis M R hR hm a ha ha' sa
  obtain ⟨Y,B,y0,yb,ye,hy,yp⟩ := one_axis M R hR hm b hb hb' sb
  let D := Icc (-(M:ℤ)) (M:ℤ)
  have tail := (remove_origin D (by simp [D]) n a b X Y A B x0 y0 xe ye).trans
    (dyadic_sum n L M a b C hc hm' A B sep xa yb)
  have near := block_error hR hn X Y hy xp yp
  exact (abs_sub_le _ (∑ i ∈ range n, X i * Y i) _).trans (add_le_add near tail)

lemma sep_sqrt (d R : ℕ) (hd : Irrational √(d:ℝ)) (h : 0 < √(d:ℝ))
    (h' : √(d:ℝ) ≤ 2) (hr : 0 < R) :
    ∀ i : ℕ, 0 < i → i ≤ R → ∀ z : ℤ, 1/(16*(R:ℝ)) ≤ |i*(1/√(d:ℝ))-z| := by
  intro i hi hi' z
  by_contra! hc
  exact (Nat.not_lt.mpr hi') (OMA.R_oeis_a346308_R2_H3_R1.obstruct hd h h' hi hr
    (z:=z) (hc.trans (div_lt_div_of_pos_right (by norm_num) (by positivity))))

lemma absorb_log (L r t : ℕ) (C Q : ℝ) (hc : 0 < C) (hq : 0 < Q) (hr : 0 < r)
    (hL : ((L:ℝ)+3)^3 ≤ Q*2^t) (b2 : (4:ℝ)^t ≤ 4*r) :
    6+64*(C*2^t)*((L:ℝ)+3)^3 ≤ r*(6+256*C*Q) := by
  calc
    _ ≤ 6 + 64*(C*2^t)*(Q*2^t) := by gcongr
    _ = 6 + 64*C*Q*(4:ℝ)^t := by
      rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
      ring
    _ ≤ 6 + 64*C*Q*(4*r) := by gcongr
    _ ≤ _ := by nlinarith [show (1:ℝ) ≤ r by exact_mod_cast hr]

set_option maxHeartbeats 450000 in
lemma to_target (C : ℝ) (hc : 0 < C)
    (forms : ∀ t : ℕ, ∀ u v : ℤ, (u,v) ≠ (0,0) → u.natAbs ≤ 2^(33+30*t) →
      v.natAbs ≤ 2^(33+30*t) → ∀ z : ℤ,
      1 ≤ (C*2^t) * max 1 |(u:ℝ)| * max 1 |(v:ℝ)| * |u*(1/√2)+v*(1/√3)-z|) :
    OMA.R_oeis_a346308_R2_H3_R1.H1 := by
  unfold OMA.R_oeis_a346308_R2_H3_R1.H1
  intro a b hit u
  have low2 : 1 < √2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have low3 : 1 < √3 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  have hab : a*b = 1/√6 := by
    unfold a b
    rw [div_mul_div_comm,one_mul,← Real.sqrt_mul (by norm_num)]
    norm_num
  obtain ⟨Q,hq,hscale⟩ := poly_scale
  refine ⟨6+256*C*Q,by positivity,?_⟩
  intro r hr n hn
  let t := Nat.log 4 r + 1
  let R := 256*r^5
  let M := 256*R^3
  let L := 32+30*t
  have r0 : 0 < R := by unfold R;positivity
  have b1 : r ≤ 4^t := (Nat.lt_pow_succ_log_self (by decide : 1 < 4) r).le
  have b2 : (4:ℝ)^t ≤ 4*r := by
    have bl := Nat.pow_log_le_self 4 hr.ne'
    have bound : 4^t ≤ 4*r := by unfold t; rw [pow_succ,mul_comm];gcongr
    exact_mod_cast bound
  have hM : M ≤ 2^L := grid_scale b1
  have dM : 2*M ≤ 2^(33+30*t) := by
    rw [show 33+30*t = L+1 by unfold L; omega,pow_succ,mul_comm]
    exact Nat.mul_le_mul_right _ hM
  have s2 := sep_sqrt 2 R (by simpa using irrational_sqrt_two) (by positivity)
      (by norm_num) r0
  have s3 := sep_sqrt 3 R (Nat.Prime.irrational_sqrt (by decide)) (by positivity)
      (by norm_num; nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]) r0
  norm_num only [Nat.cast_ofNat] at s2 s3
  have bound := linear_to_box M L R n a b (C*2^t) r0 hn le_rfl hM (by positivity)
    (by unfold a;positivity) ((div_lt_one (by positivity : (0:ℝ)<√2)).mpr low2)
    (by unfold b;positivity) ((div_lt_one (by positivity : (0:ℝ)<√3)).mpr low3) s2 s3
    (fun i j ne hi hj => forms t i j ne (hi.trans dM) (hj.trans dM))
  rw [← hab]
  refine bound.trans ?_
  have hL : ((L:ℝ)+3)^3 ≤ Q*2^t := hscale t
  exact absorb_log L r t C Q hc hq hr hL b2

lemma independent_roots (u v z : ℤ) (h : (u:ℝ)*(1/√2)+v*(1/√3)-z=0) :
    u = 0 ∧ v = 0 ∧ z = 0 := by
  by_cases hv : v = 0
  · subst v
    simp only [Int.cast_zero, zero_mul, add_zero, sub_eq_zero, one_div] at h
    have hu : u = 0 := by
      by_contra hu
      exact (irrational_sqrt_two.inv.intCast_mul hu).ne_int z h
    subst u
    simp at h
    exact ⟨rfl,rfl,by exact_mod_cast h.symm⟩
  have hu : u ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, zero_mul, zero_add, sub_eq_zero, one_div] at h
    have hb : Irrational √3 := by
      simpa using Nat.Prime.irrational_sqrt (by decide : Nat.Prime 3)
    exact (hb.inv.intCast_mul hv).ne_int z h
  have h6 : Irrational √6 := by
    have hc : ¬IsSquare (6:ℕ) := by
      rintro ⟨k,hk⟩
      have hk' : k ≤ 2 := by nlinarith
      interval_cases k <;> norm_num at hk
    simpa using irrational_sqrt_natCast_iff.mpr hc
  have ha : ((1:ℝ)/√2)^2=1/2 := by rw [div_pow,one_pow,Real.sq_sqrt (by norm_num)]
  have hb : ((1:ℝ)/√3)^2=1/3 := by rw [div_pow,one_pow,Real.sq_sqrt (by norm_num)]
  have hab : (1:ℝ)/√2*(1/√3) = √6/6 := by
    rw [div_mul_div_comm,← Real.sqrt_mul (by norm_num)]
    norm_num
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  exfalso
  apply (h6.intCast_mul (show 2*u*v ≠ 0 by exact mul_ne_zero (mul_ne_zero (by norm_num) hu) hv)).ne_int
    (6*z^2-3*u^2-2*v^2)
  push_cast
  rw [← sub_eq_zero.mp h]
  linear_combination -6*(u:ℝ)^2*ha - 6*(v:ℝ)^2*hb - 12*(u:ℝ)*v*hab

lemma binary_approx (hr : H2) (p q : ℤ × ℤ × ℤ)
    (ind : ∀ i j : ℤ, i*p.1+j*q.1 = 0 → i*p.2.1+j*q.2.1 = 0 →
      i*p.2.2+j*q.2.2 = 0 → i=0 ∧ j=0) :
    let L := fun p : ℤ × ℤ × ℤ => (p.1:ℝ)*(1/√2)+p.2.1*(1/√3)-p.2.2
    ∃ K : ℝ, 0 < K ∧ ∀ i j : ℤ, i ≠ 0 →
      1 ≤ K * (i:ℝ)^2 * |i*L p + j*L q| := by
  intro L
  have inj : ∀ i j : ℤ, (i:ℝ)*L p+j*L q=0 → i=0 ∧ j=0 := by
    intro i j hij
    have h := independent_roots (i*p.1+j*q.1) (i*p.2.1+j*q.2.1) (i*p.2.2+j*q.2.2)
    have he : ((↑(i*p.1+j*q.1)):ℝ)*(1/√2)+↑(i*p.2.1+j*q.2.1)*(1/√3)-↑(i*p.2.2+j*q.2.2) = 0 := by
      rw [← hij]
      unfold L
      push_cast
      ring
    exact ind i j (h he).1 (h he).2.1 (h he).2.2
  refine hr p q ?_ ?_
  · intro h
    exact one_ne_zero (inj 0 1 (by change L q = 0 at h; simp [h])).2
  · intro i j hi he
    exact hi (inj i j he).1

lemma binary_product (hr : H2) (p q : ℤ × ℤ × ℤ)
    (ind : ∀ i j : ℤ, i*p.1+j*q.1 = 0 → i*p.2.1+j*q.2.1 = 0 →
      i*p.2.2+j*q.2.2 = 0 → i=0 ∧ j=0) :
    let L := fun p : ℤ × ℤ × ℤ => (p.1:ℝ)*(1/√2)+p.2.1*(1/√3)-p.2.2
    ∃ K : ℝ, 0 < K ∧ ∀ i j : ℤ, i ≠ 0 → j ≠ 0 →
      1 ≤ K * (|(i:ℝ)| * |(j:ℝ)|) * |i*L p + j*L q| := by
  intro L
  obtain ⟨K,hk,hk'⟩ := binary_approx hr p q ind
  obtain ⟨J,hj,hj'⟩ := binary_approx hr q p (by
    intro i j a b c
    rw [add_comm] at a b c
    exact (ind j i a b c).symm)
  refine ⟨K+J,by positivity,?_⟩
  intro i j hi hj0
  rcases le_total |(i:ℝ)| |(j:ℝ)| with h|h
  · have g := hk' i j hi
    rw [← sq_abs, sq] at g
    refine g.trans ?_
    have hkJ : K ≤ K+J := le_add_of_nonneg_right hj.le
    gcongr
  · have g := hj' j i hj0
    rw [← sq_abs, sq,add_comm ((j:ℝ)*_)] at g
    refine g.trans ?_
    have hjK : J ≤ K+J := le_add_of_nonneg_left hk.le
    gcongr

lemma plane_bound (hr : H2) (A B C : ℤ) (hp : (A,B,C) ≠ (0,0,0)) :
    ∃ K : ℝ, 0 < K ∧ ∀ u v z : ℤ, u ≠ 0 → v ≠ 0 → A*u+B*v+C*z=0 →
      1 ≤ K * (|(u:ℝ)| * |(v:ℝ)| * |u*(1/√2)+v*(1/√3)-z|) := by
  by_cases hc : C = 0
  · subst C
    by_cases hb : B = 0
    · subst B
      have ha : A ≠ 0 := by rintro rfl; exact hp rfl
      refine ⟨1,one_pos,?_⟩
      intro u v z hu _ eq
      simp [ha, hu] at eq
    obtain ⟨K,hk,hform⟩ := binary_approx hr (B,-A,0) (0,0,B) (by
      intro i j e _ f
      simp [hb] at e f
      exact ⟨e,f⟩)
    have hb' : (B:ℝ) ≠ 0 := by exact_mod_cast hb
    refine ⟨K*|(B:ℝ)|^2,by positivity,?_⟩
    intro u v z hu hv eq
    simp only [zero_mul,add_zero] at eq
    have ha : A ≠ 0 := by
      rintro rfl
      simp [hb,hv] at eq
    have ham : (1:ℝ) ≤ |(A:ℝ)| := by exact_mod_cast Int.one_le_abs ha
    have e : (A:ℝ)*u+B*v=0 := by exact_mod_cast eq
    have ub : |(u:ℝ)| ≤ |(B:ℝ)| * |(v:ℝ)| := by
      calc
        _ ≤ |(A:ℝ)| * |(u:ℝ)| := le_mul_of_one_le_left (abs_nonneg _) ham
        _ = _ := by rw [← abs_mul,← abs_mul,show (A:ℝ)*u = -(B*v) by linarith,abs_neg]
    have h := hform u z hu
    simp only [Int.cast_zero, Int.cast_neg, zero_mul, add_zero, sub_zero, zero_sub] at h
    have ee : (u:ℝ)*(B*(1/√2)+ -(A:ℝ)*(1/√3))+z*(-(B:ℝ)) =
        B*(u*(1/√2)+v*(1/√3)-z) := by
      linear_combination -(1/√3)*e
    rw [ee,abs_mul,← sq_abs,sq] at h
    refine h.trans ?_
    calc
      _ ≤ K * (|(u:ℝ)| * (|(B:ℝ)| * |(v:ℝ)|)) *
           (|(B:ℝ)| * |u*(1/√2)+v*(1/√3)-z|) := by gcongr
      _ = _ := by ring
  obtain ⟨K,hk,hform⟩ := binary_product hr (C,0,-A) (0,C,-B) (by
    intro i j e f _
    simp [hc] at e f
    exact ⟨e,f⟩)
  have hc' : (C:ℝ) ≠ 0 := by exact_mod_cast hc
  refine ⟨K*|(C:ℝ)|,by positivity,?_⟩
  intro u v z hu hv eq
  have e : (A:ℝ)*u+B*v+C*z=0 := by exact_mod_cast eq
  have h := hform u v hu hv
  simp only [Int.cast_zero, Int.cast_neg, zero_mul, add_zero, sub_neg_eq_add, zero_add] at h
  have ee : (u:ℝ)*(C*(1/√2)+A)+v*(C*(1/√3)+B) =
      C*(u*(1/√2)+v*(1/√3)-z) := by
    linear_combination e
  rw [ee,abs_mul] at h
  refine h.trans_eq ?_
  ring

lemma box_power (t : ℕ) (u : ℤ) (h : u.natAbs ≤ 2^(33+30*t)) :
    |(u:ℝ)| ≤ (2:ℝ)^(33+30*t) := by
  have hq : (u.natAbs:ℝ) ≤ (2:ℝ)^(33+30*t) := by exact_mod_cast h
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs] at hq
  exact hq

lemma height_test (u v z : ℤ) (t : ℕ) (un : u ≠ 0) (vn : v ≠ 0)
    (hu : u.natAbs ≤ 2^(33+30*t)) (hv : v.natAbs ≤ 2^(33+30*t))
    (hb : (2*2^t) * (|(u:ℝ)| * |(v:ℝ)| * |u*(1/√2)+v*(1/√3)-z|) < 1) :
    (|(u:ℝ)| * |(v:ℝ)| * |u*(1/√2)+v*(1/√3)-z|)^60 *
      max (max |(u:ℝ)| |(v:ℝ)|) |(z:ℝ)| < 1 := by
  let R : ℝ := 2^(33+30*t)
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hU : |(u:ℝ)| ≤ R := box_power t u hu
  have hV : |(v:ℝ)| ≤ R := box_power t v hv
  have ha : |(u:ℝ)*(1/√2)| ≤ R := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ)<1/√2)]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((div_le_iff₀ (by positivity)).mpr (by norm_num))).trans hU
  have hc : |(v:ℝ)*(1/√3)| ≤ R := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ)<1/√3)]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((div_le_iff₀ (by positivity)).mpr (by norm_num))).trans hV
  have small : |(u:ℝ)*(1/√2)+v*(1/√3)-z| ≤ 1 := by
    have uv : (1:ℝ) ≤ |(u:ℝ)| * |(v:ℝ)| :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast Int.one_le_abs un)
        (by exact_mod_cast Int.one_le_abs vn)
    have t0 : (1:ℝ) ≤ 2*2^t :=
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
    exact (le_mul_of_one_le_left (abs_nonneg _) uv).trans
      ((le_mul_of_one_le_left (by positivity) t0).trans hb.le)
  have hZ : |(z:ℝ)| ≤ 4*R := by
    rw [abs_le] at ha hc small ⊢
    constructor <;> linarith
  have hl : R ≤ 4*R := by linarith
  have hbig : 4*R ≤ (2*2^t:ℝ)^60 := by
    unfold R
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_add,← pow_succ',← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have pos : 0 ≤ (|(u:ℝ)| * |(v:ℝ)| * |u*(1/√2)+v*(1/√3)-z|)^60 :=
    pow_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) _
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((max_le (max_le (hU.trans hl) (hV.trans hl)) hZ).trans hbig) pos) ?_
  rw [← mul_pow,mul_comm _ (2*2^t)]
  exact pow_lt_one₀ (by positivity) hb (by decide)

lemma mixed_form (hs : H1) (hr : H2) :
    ∃ D : ℝ, 16 ≤ D ∧ ∀ t : ℕ, ∀ u v z : ℤ, u ≠ 0 → v ≠ 0 →
      u.natAbs ≤ 2^(33+30*t) → v.natAbs ≤ 2^(33+30*t) →
      1 ≤ D*2^t * (|(u:ℝ)| * |(v:ℝ)| * |u*(1/√2)+v*(1/√3)-z|) := by
  obtain ⟨P,hp,he⟩ := hs
  have incl : ∀ p ∈ P, ∃ K : ℝ, 0 < K ∧ ∀ u v z : ℤ, u ≠ 0 → v ≠ 0 →
      p.1*u+p.2.1*v+p.2.2*z=0 →
      1 ≤ K * (|(u:ℝ)| * |(v:ℝ)| * |u*(1/√2)+v*(1/√3)-z|) := by
    rintro ⟨A,B,C⟩ hm
    exact plane_bound hr A B C (by intro eq; rw [eq] at hm;exact hp hm)
  choose! K hK hbound using incl
  let D := 16 + ∑ p ∈ P, K p
  have hD : 16 ≤ D := le_add_of_nonneg_right (sum_nonneg fun p h => (hK p h).le)
  refine ⟨D,hD,?_⟩
  intro t u v z hu hv h1 h2
  let x := |(u:ℝ)| * |(v:ℝ)| * |u*(1/√2)+v*(1/√3)-z|
  have hx : 0 ≤ x := by unfold x; positivity
  by_cases hb : 1 ≤ 2*2^t*x
  · exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : (2:ℝ) ≤ D) (by positivity)) hx)
  obtain ⟨p,hm,hpz⟩ := he u v z hu hv (height_test u v z t hu hv h1 h2 (lt_of_not_ge hb))
  have hpk : K p ≤ D := by
    have hle : K p ≤ ∑ y ∈ P, K y := single_le_sum (fun q h => (hK q h).le) hm
    exact hle.trans (le_add_of_nonneg_left (by norm_num))
  have hD' : D ≤ D*2^t := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))
  exact (hbound p hm u v z hu hv hpz).trans (mul_le_mul_of_nonneg_right (hpk.trans hD') hx)

lemma axis_form (d : ℕ) (hd : Irrational √(d:ℝ)) (h : 0 < √(d:ℝ))
    (h' : √(d:ℝ) ≤ 2) (u z : ℤ) (hu : u ≠ 0) (D : ℝ) (hD : 16 ≤ D) :
    1 ≤ D * |(u:ℝ)| * |u*(1/√(d:ℝ))-z| := by
  have hn : 0 < u.natAbs := Int.natAbs_pos.mpr hu
  have h0 (y : ℤ) := sep_sqrt d u.natAbs hd h h' hn _ hn le_rfl y
  have h1 (y : ℤ) : 1 ≤ D * |(u:ℝ)| * |(|(u:ℝ)|) * (1/√(d:ℝ))-y| := by
    have b := (div_le_iff₀ (by positivity : 0 < 16*(u.natAbs:ℝ))).mp (h0 y)
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,mul_comm _ (16*_)] at b
    refine b.trans ?_
    gcongr
  rcases le_total 0 (u:ℝ) with hp|hp
  · have h2 := h1 z
    rw [abs_of_nonneg hp] at h2 ⊢
    exact h2
  · have h2 := h1 (-z)
    rw [abs_of_nonpos hp,Int.cast_neg,show -(u:ℝ)*(1/√(d:ℝ))- -z = -((u:ℝ)*(1/√(d:ℝ))-z) by ring,abs_neg] at h2
    rw [abs_of_nonpos hp]
    exact h2

theorem main : H1 → H2 → OMA.R_oeis_a346308_R2_H3_R1.H1 := by
  intro hs hr
  obtain ⟨D,hD,hmix⟩ := mixed_form hs hr
  apply to_target D (by linarith)
  intro t u v hu h1 h2 z
  have hD' : 16 ≤ D*2^t :=
    hD.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num)))
  by_cases h : u = 0
  · subst u
    have hv : v ≠ 0 := by rintro rfl; exact hu rfl
    have g := axis_form 3 (Nat.Prime.irrational_sqrt (by decide)) (by positivity)
      (by norm_num; nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]) v z hv _ hD'
    norm_num only [Nat.cast_ofNat] at g
    rw [Int.cast_zero,zero_mul,zero_add,abs_zero,max_eq_left (by norm_num : (0:ℝ) ≤ 1),mul_one,
        max_eq_right (show (1:ℝ) ≤ |(v:ℝ)| by exact_mod_cast Int.one_le_abs hv)]
    exact g
  by_cases hv : v = 0
  · subst v
    have g := axis_form 2 (by simpa using irrational_sqrt_two) (by positivity)
      (by norm_num) u z h _ hD'
    norm_num only [Nat.cast_ofNat] at g
    rw [Int.cast_zero,zero_mul,add_zero,abs_zero,max_eq_left (by norm_num : (0:ℝ) ≤ 1),mul_one,
        max_eq_right (show (1:ℝ) ≤ |(u:ℝ)| by exact_mod_cast Int.one_le_abs h)]
    exact g
  rw [max_eq_right (show (1:ℝ) ≤ |(u:ℝ)| by exact_mod_cast Int.one_le_abs h),
      max_eq_right (show (1:ℝ) ≤ |(v:ℝ)| by exact_mod_cast Int.one_le_abs hv)]
  refine (hmix t u v z h hv h1 h2).trans_eq ?_
  ring

end OMA.R_oeis_a346308_R2_H3_R1_H1_R1

