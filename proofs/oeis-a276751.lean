import OMAStatements.S_oeis_a276751

open OMA.S_oeis_a276751 Filter Topology Finset

namespace ExponentialCoefficients

private def area (n : ℕ) := n^2/4

private lemma rectangle (a b : ℕ) : a*b ≤ area (a+b) := by
  apply (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr
  nlinarith [sq_nonneg ((a:ℤ)-b)]

private lemma areaAdd (a b : ℕ) : area a + area b ≤ area (a+b) := by
  apply (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr
  unfold area
  nlinarith only [Nat.div_mul_le_self (a^2) 4,Nat.div_mul_le_self (b^2) 4,Nat.zero_le (a*b)]

private lemma pointwise (k : ℕ) : k*2 ≤ 2^k := by
  cases k with
  | zero => decide
  | succ k => rw [pow_succ];have := Nat.lt_two_pow_self (n:=k);omega

private lemma listBound (L : List ℕ) : L.prod*2^L.length ≤ 2^L.sum := by
  induction L with
  | nil => decide
  | cons k L ih =>
    simp only [List.prod_cons,List.length_cons,List.sum_cons,pow_succ,pow_add]
    calc
      _ = (k*2)*(L.prod*2^L.length) := by ring
      _ ≤ _ := Nat.mul_le_mul (pointwise k) ih

private lemma weightUpper {n : ℕ} (c : Composition n) : weight c ≤ 4^area n := by
  have le := c.length_le
  have P : c.blocks.prod ≤ 2^(n-c.length) := by
    apply Nat.le_of_mul_le_mul_right (c:=2^c.length) _ (by positivity)
    rw [←pow_add,Nat.sub_add_cancel le]
    simpa [Composition.blocks_length] using listBound c.blocks
  have R : (n-c.length)*c.length ≤ area n := by
    simpa only [Nat.sub_add_cancel le] using rectangle (n-c.length) c.length
  calc
    weight c ≤ (2^(n-c.length))^(2*c.length-1) := Nat.pow_le_pow_left P _
    _ = 2^((n-c.length)*(2*c.length-1)) := (pow_mul _ _ _).symm
    _ ≤ 2^(2*area n) := by
      apply Nat.pow_le_pow_right (by decide)
      have E := Nat.mul_le_mul_left (n-c.length) (show 2*c.length-1 ≤ 2*c.length by omega)
      nlinarith only [E,R]
    _ = _ := by rw [pow_mul]; rfl

private lemma witness (n : ℕ) : ∃ c : Composition n, 4^area n ≤ 4^n*weight c := by
  -- Split into twos and at most one singleton.
  refine ⟨⟨List.replicate (n/2) 2 ++ List.replicate (n%2) 1,by simp;grind,by simp;omega⟩,?_⟩
  simp only [weight,Composition.length,List.prod_append,List.prod_replicate,one_pow,mul_one,
    List.length_append,List.length_replicate]
  rw [show 4=2^2 by decide,←pow_mul,←pow_mul,←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h : n^2 = (2*(n/2)+n%2)^2 := congrArg (·^2) (by omega)
  have u : n%2 ≤ 1 := by omega
  have e := Nat.mul_le_mul_left (n%2) u
  have p : 2*(n/2+n%2) ≤ (2*(n/2+n%2)-1)+1 := by omega
  have q := Nat.mul_le_mul_left (n/2) p
  unfold area
  nlinarith [Nat.div_mul_le_self (n^2) 4]

private lemma bounded {n : ℕ} {M : ℝ} {w : Composition n → ℝ} (h : 0 ≤ M)
    (hw : ∀ c, w c ≤ M) : ∑ c, w c ≤ 2^n*M := by
  calc
    _ ≤ ∑ _c : Composition n, M := sum_le_sum fun i _ => hw i
    _ = (2:ℝ)^(n-1)*M := by simp [composition_card]
    _ ≤ _ := by gcongr <;> norm_num <;> omega

private lemma logNonneg (n : ℕ) : 0 ≤ logCoeff n := by
  unfold logCoeff
  exact sum_nonneg (fun _ _ => by positivity)

private lemma logBounds (n : ℕ) :
    logCoeff n ≤ (2:ℝ)^n*4^area n ∧
    (0<n → (4:ℝ)^area n ≤ (4:ℝ)^(2*n)*logCoeff n) := by
  classical
  have upper (c : Composition n) : (weight c:ℝ)/c.length ≤ (4:ℝ)^area n := by
    by_cases h : c.length=0
    · simp [h]
    · have hlen : (1:ℝ)≤c.length := by exact_mod_cast (Nat.pos_of_ne_zero h)
      exact (div_le_self (by positivity) hlen).trans (by exact_mod_cast weightUpper c)
  constructor
  · exact bounded (by positivity) upper
  · intro hn
    obtain ⟨c,hc⟩ := witness n
    have p : (0:ℝ)<c.length := by exact_mod_cast c.length_pos_of_pos hn
    have size : (c.length:ℝ) ≤ (4:ℝ)^n := by
      exact_mod_cast (c.length_le.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2≤4) n)))
    have sub : (weight c:ℝ)/c.length ≤ logCoeff n :=
      single_le_sum (f:=fun d : Composition n => (weight d:ℝ)/d.length)
        (fun _ _ => by positivity) (mem_univ c)
    rw [two_mul,pow_add,mul_assoc]
    refine le_trans (show (4:ℝ)^area n ≤ 4^n*(weight c:ℝ) by exact_mod_cast hc) ?_
    have w := (div_le_iff₀ p).mp sub
    rw [mul_comm (logCoeff n)] at w
    exact mul_le_mul_of_nonneg_left (w.trans (mul_le_mul_of_nonneg_right size (logNonneg n))) (by positivity)

private lemma prodNN (l : List ℕ) : 0 ≤ (l.map logCoeff).prod :=
  List.prod_nonneg fun x hx => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx; exact logNonneg i

private lemma outerBound (L : List ℕ) :
    (L.map logCoeff).prod ≤ (2:ℝ)^L.sum*4^area L.sum := by
  induction L with
  | nil => norm_num [area]
  | cons k L ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    calc
      _ ≤ ((2:ℝ)^k*4^area k)*((2:ℝ)^L.sum*4^area L.sum) :=
        mul_le_mul (logBounds k).1 ih
          (prodNN _)
          (by positivity)
      _ = (2:ℝ)^(k+L.sum)*4^(area k+area L.sum) := by rw [pow_add,pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (areaAdd k L.sum)) (by positivity)

private lemma coefficientBounds (n : ℕ) (hn : 0<n) :
    (4:ℝ)^area n ≤ (4:ℝ)^(2*n)*term n ∧ term n ≤ (4:ℝ)^n*4^area n ∧ 0 ≤ term n := by
  classical
  have nonneg (c : Composition n) := prodNN c.blocks
  have onePart : logCoeff n ≤ term n := by
    let c : Composition n := ⟨[n],by simpa using hn,by simp⟩
    have h := single_le_sum (f:=fun d : Composition n =>
      (d.blocks.map logCoeff).prod/(d.length.factorial:ℝ))
      (fun d _ => div_nonneg (nonneg d) (by positivity)) (mem_univ c)
    simpa [c,Composition.length,term] using h
  refine ⟨((logBounds n).2 hn).trans (mul_le_mul_of_nonneg_left onePart (by positivity)),?_,?_⟩
  · have h (c : Composition n) : (c.blocks.map logCoeff).prod/(c.length.factorial:ℝ) ≤
        (2:ℝ)^n*4^area n := by
      have fact : (1:ℝ) ≤ c.length.factorial := by exact_mod_cast Nat.factorial_pos c.length
      exact (div_le_self (nonneg c) fact).trans (by simpa using outerBound c.blocks)
    have hb := bounded (by positivity) h
    rw [← mul_assoc,← mul_pow] at hb
    norm_num at hb
    exact hb
  · exact (logNonneg n).trans onePart

private lemma asymptotic : Tendsto (fun n : ℕ => (term n)^(1/(n:ℝ)^2)) atTop
    (𝓝 ((4:ℝ)^((1:ℝ)/4))) := by
  have inv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have p := Real.continuous_const_rpow (by norm_num : (4:ℝ)≠0)
  have low := (p.tendsto _).comp
    (((tendsto_const_nhds (x:=(1:ℝ)/4)).sub (inv.pow 2)).sub (inv.const_mul 2))
  have high := ((p.tendsto _).comp inv).mul_const ((4:ℝ)^((1:ℝ)/4))
  simp only [Function.comp_def, zero_pow (by decide : (2:ℕ)≠0), mul_zero, sub_zero,
    Real.rpow_zero, one_mul] at low high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have baseLo : (4:ℝ)^((area n:ℝ)-((2*n:ℕ):ℝ)) ≤ term n := by
      rw [Real.rpow_sub (by norm_num),Real.rpow_natCast,Real.rpow_natCast,div_le_iff₀ (by positivity)]
      simpa only [mul_comm] using (coefficientBounds n hn).1
    have h := Real.rpow_le_rpow (by positivity) baseLo (by positivity : (0:ℝ)≤1/(n:ℝ)^2)
    rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤4)] at h
    apply le_trans _ h
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have rem : n^2 < (area n+1)*4 := by unfold area; omega
    have remR : (n:ℝ)^2 < ((area n:ℝ)+1)*4 := by exact_mod_cast rem
    push_cast
    field_simp
    nlinarith only [remR]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨_,hi,nonneg⟩ := coefficientBounds n hn
    have h := Real.rpow_le_rpow nonneg hi (by positivity : (0:ℝ)≤1/(n:ℝ)^2)
    rw [← pow_add,← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤4)] at h
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<4)]
    apply h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) _)
    have remR : (area n:ℝ)*4 ≤ (n:ℝ)^2 := by exact_mod_cast Nat.div_mul_le_self (n^2) 4
    push_cast;field_simp;linarith

end ExponentialCoefficients

theorem OMA.solution : type_of% @OMA.S_oeis_a276751.main := by
  have E : (4:ℝ)^((1:ℝ)/4) = Real.sqrt 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),Real.sqrt_eq_rpow]
    norm_num
  rw [←E]
  exact ExponentialCoefficients.asymptotic
