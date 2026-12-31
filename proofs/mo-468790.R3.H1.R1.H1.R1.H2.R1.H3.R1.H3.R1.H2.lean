import OMAReductions.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1

/-!
OpenAI, openai/math (Apache-2.0)
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
部分 Lean 移植来自 laurilehtinen，https://github.com/lefttosolve2/open-math-agents/pull/383012
本文按依赖裁剪、重组并修改证明，缩写原命名空间 OAI.NumberTheory.Transcendence 为 OAT。
-/

-- CurvePeriods.Core.PumpBound
section
section
noncomputable section
namespace OAT.CurvePeriods
open MvPolynomial
open Real (exp)
open scoped NNReal
variable {ι ℓ σ:Type*} [Fintype ι]
  (e:ι ↪ ℓ)
section Mass
variable [Fintype σ]
public def selectedDegree (d:ℓ × σ →₀ ℕ):ℕ :=
  ∑ i,blockDeg e d i
lemma selectedDegree_le [Fintype ℓ] (d:ℓ × σ →₀ ℕ) :
    selectedDegree e d ≤ d.degree:= by
  classical
  rw [Finsupp.degree_eq_sum,Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sum_eq_block_add_off e]
  exact Nat.le_add_right ..
lemma SameGrade.selectedDegree_eq {e:ι ↪ ℓ} {a b:ℓ × σ →₀ ℕ}
    (h:SameGrade e a b):selectedDegree e a = selectedDegree e b:= by
  unfold selectedDegree
  rw [h.block]
lemma card_le_exp_of_sameGrade {s:Finset (ℓ × σ →₀ ℕ)} {d:ℓ × σ →₀ ℕ}
    (h:∀ a ∈ s,SameGrade e a d) :
    (s.card:ℝ) ≤ exp (Fintype.card ι * (selectedDegree e d:ℝ)):= by
  classical
  let f (a:↥s) (i:σ) (j:ι):Fin (blockDeg e d i + 1):= ⟨a.val (e j,i),by
    rw [← (h _ a.property).block]
    exact Nat.lt_succ_of_le
      (Finset.single_le_sum (f:= fun k => a.val (e k,i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))⟩
  have hi:Function.Injective f:= by
    intro a b hab
    apply Subtype.ext
    ext ⟨l,i⟩
    by_cases hl:l ∈ Set.range e
    · obtain ⟨j,rfl⟩:= hl
      exact congrArg Fin.val (congrFun (congrFun hab i) j)
    · rw [(h _ a.property).off l hl,(h _ b.property).off l hl]
  have hsize:= Fintype.card_le_of_injective f hi
  simp only [Fintype.card_coe,Fintype.card_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hsize
  refine (Nat.cast_le (α:= ℝ)).mpr hsize |>.trans ?_
  unfold selectedDegree
  rw [Nat.cast_sum,Finset.mul_sum,Real.exp_sum,Nat.cast_prod]
  refine Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
  rw [Real.exp_nat_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
variable (w:σ→ ℕ)
lemma selectedDegree_mul_le_blockMass {b:ℝ} (hw:∀ i,b ≤ w i)
    (d:ℓ × σ →₀ ℕ) :
    b * (selectedDegree e d:ℝ) ≤ blockMass e w d:= by
  rw [blockMass_eq_sum,selectedDegree,Nat.cast_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i) (Nat.cast_nonneg _)
lemma charge_mono {μ ν:ι→ ℝ} (h:∀ j,μ j ≤ ν j) (d:ℓ × σ →₀ ℕ) :
    charge e w μ d ≤ charge e w ν d :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h j) (laneMass_nonneg ..)
lemma charge_const (c:ℝ) (d:ℓ × σ →₀ ℕ) :
    charge e w (fun _ => c) d = c * blockMass e w d:= by
  rw [charge,blockMass,Finset.mul_sum]
lemma charge_ite [DecidableEq ι] (j:ι) (c:ℝ) (d:ℓ × σ →₀ ℕ) :
    charge e w (fun k => if k = j then c else 0) d = c * laneMass w d (e j):= by
  simp [charge,ite_mul]
lemma charge_neg (ν:ι→ ℝ) (d:ℓ × σ →₀ ℕ) :
    charge e w (fun j => -ν j) d = -charge e w ν d:= by simp [charge]
lemma charge_add (ν:ι→ ℝ) (a b:ℓ × σ →₀ ℕ) :
    charge e w ν (a + b) = charge e w ν a + charge e w ν b:= by
  simp [charge,laneMass_add,mul_add,Finset.sum_add_distrib]
lemma charge_single (ν:ι→ ℝ) (i:σ) (j:ι) (n:ℕ) :
    charge e w ν (Finsupp.single (e j,i) n) = ν j * (w i * (n:ℝ)):= by
  classical
  rw [charge,Finset.sum_eq_single j]
  · simp [laneMass,Finsupp.single_apply]
  · intro k _ hkj
    simp [laneMass,hkj.symm]
  · simp
end Mass
section Algebra
variable {R:Type*} [CommRing R] (M:σ→ Matrix ι ι R)
lemma pump_mem_coeffsSubring {s:Subring R}
    (hM:∀ i j k,M i j k ∈ s)
    {f:MvPolynomial (ℓ × σ) R} (hf:f ∈ coeffsSubring _ s) :
    pump e M f ∈ coeffsSubring _ s:= by
  have hp:pump e M = bind₁ (fun x => pump e M (X x)) :=
    algHom_ext fun x => by rw [bind₁_X_right]
  rw [hp]
  refine bind₁_mem_coeffsSubring hf ?_
  rintro ⟨l,i⟩
  by_cases hl:l ∈ Set.range e
  · obtain ⟨j,rfl⟩:= hl
    rw [pump_X]
    exact sum_mem fun k _ =>
      mul_mem (C_mem_coeffsSubring.mpr (hM ..)) (X_mem_coeffsSubring _)
  · rw [pump_X_off _ _ hl]
    exact X_mem_coeffsSubring _
lemma charge_eq_of_pump_monomial [Fintype σ]
    (w:σ→ ℕ) (ν:ι→ ℝ) (hM:∀ i j k,ν j ≠ ν k→ M i j k = 0)
    {a d:ℓ × σ →₀ ℕ} {r:R} (h:coeff d (pump e M (monomial a r)) ≠ 0) :
    charge e w ν a = charge e w ν d:= by
  obtain ⟨c,hc,he⟩:= mem_support_pump_rel e M
    (fun x y => charge e w ν x = charge e w ν y)
    (fun _ => rfl)
    (fun h1 h2 => by rw [charge_add,charge_add,h1,h2])
    (fun i j k h => by
      have hν:ν j = ν k:= of_not_not fun hn => h (hM _ _ _ hn)
      rw [charge_single,charge_single,hν])
    (mem_support_iff.mpr h)
  exact eq_of_mem_support_monomial hc ▸ he
end Algebra
section Norm
variable {R:Type*} [CommRing R] (v:AbsoluteValue R ℝ)
  (M:σ→ Matrix ι ι R)
lemma l1_pump_le {F:Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
    {v:F} (hone:v 1 = 1) {r s:ℓ × σ→ ℝ≥0}
    (hM:∀ i j,∑ k,v (M i j k) * (s (e k,i):ℝ) ≤ r (e j,i))
    (hoff:∀ l,l ∉ Set.range e→ ∀ i,s (l,i) ≤ r (l,i))
    (f:MvPolynomial (ℓ × σ) R) :
    l1 v s (pump e M f) ≤ l1 v r f:= by
  have hp:pump e M = bind₁ (fun x => pump e M (X x)) :=
    algHom_ext fun x => by rw [bind₁_X_right]
  rw [hp]
  refine l1_bind₁_le ?_ f
  rintro ⟨l,i⟩
  by_cases hl:l ∈ Set.range e
  · obtain ⟨j,rfl⟩:= hl
    rw [pump_X]
    exact (map_sum_le_sum ..).trans (by
      simpa [C_mul_X_eq_monomial,l1_monomial,radiusWeight_single] using hM i j)
  · rw [pump_X_off _ _ hl,l1_X,hone,one_mul]
    exact hoff l hl i
local instance:RingSeminormClass (AbsoluteValue R ℝ) R ℝ where
  map_zero:= map_zero
  map_add_le_add:= fun v => v.add_le
  map_neg_eq_map:= fun v => v.map_neg
  map_mul_le_mul:= fun v a b => (map_mul v a b).le
variable (w:σ→ ℕ)
omit [Fintype ι] in
private def chargeRadius (C:ℝ) (ν:ι→ ℝ) (x:ℓ × σ):ℝ≥0 :=
  Function.extend e
    (fun j => ⟨exp (C - ν j * w x.2),(Real.exp_pos _).le⟩)
    (fun _ => 1) x.1
omit [Fintype ι] in
private lemma chargeRadius_apply (C:ℝ) (ν:ι→ ℝ) (j:ι) (i:σ) :
    (chargeRadius e w C ν (e j,i):ℝ) = exp (C - ν j * w i):= by
  unfold chargeRadius
  erw [e.injective.extend_apply]
  rfl
omit [Fintype ι] in
private lemma chargeRadius_off (C:ℝ) (ν:ι→ ℝ) {l:ℓ}
    (hl:l ∉ Set.range e) (i:σ) :
    chargeRadius e w C ν (l,i) = 1 :=
  Function.extend_apply' _ _ _ hl
variable [Fintype σ] [Fintype ℓ]
private lemma radiusWeight_chargeRadius (C:ℝ) (ν:ι→ ℝ) (a:ℓ × σ →₀ ℕ) :
    radiusWeight (chargeRadius e w C ν) a =
      exp (C * selectedDegree e a - charge e w ν a):= by
  classical
  simp only [selectedDegree,blockDeg,charge,laneMass,Nat.cast_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_sub_distrib,Real.exp_sum,
    radiusWeight,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_prod_type]
  rw [← Finset.prod_mul_prod_compl (Finset.univ.map e),Finset.prod_map]
  rw [Finset.prod_eq_one (s:= (Finset.univ.map e)ᶜ),mul_one]
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib,Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [chargeRadius_apply,← Real.exp_nat_mul]
    congr 1
    ring
  · intro l hl
    have:l ∉ Set.range e:= by simpa [Set.mem_range] using hl
    simp [chargeRadius_off _ _ _ _ this]
variable [Nontrivial R] {M} {R₀:ℝ}
lemma abv_coeff_pump_monomial (ν χ:ι→ ℝ)
    (hM:∀ i j k,v (M i j k) ≤ exp (R₀ + (χ k - ν j) * w i))
    (a d:ℓ × σ →₀ ℕ) :
    v (coeff d (pump e M (monomial a 1))) ≤
      exp ((R₀ + Fintype.card ι) * selectedDegree e a -
        charge e w ν a + charge e w χ d):= by
  let C:ℝ:= R₀ + Fintype.card ι
  have hl:= coeff_weight_le_l1 v (chargeRadius e w 0 χ) d (pump e M (monomial a 1))
  have hl':l1 v (chargeRadius e w 0 χ) (pump e M (monomial a 1)) ≤
      l1 v (chargeRadius e w C ν) (monomial a 1):= by
    refine l1_pump_le e M (map_one v) ?_ ?_ _
    · intro i j
      simp only [chargeRadius_apply]
      calc
        _ ≤ ∑ _k:ι,exp (R₀ - ν j * w i):= by
          refine Finset.sum_le_sum fun k _ =>
            (mul_le_mul_of_nonneg_right (hM i j k) (Real.exp_pos _).le).trans ?_
          rw [← Real.exp_add]
          exact le_of_eq (congrArg exp (by ring))
        _ ≤ _:= by
          rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
            show C = (Fintype.card ι:ℝ) + R₀ from add_comm ..,add_sub_assoc,
            Real.exp_add]
          exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _ |>.trans' (le_add_of_nonneg_right zero_le_one))
            (Real.exp_pos _).le
    · intro l hl i
      simp [chargeRadius_off _ _ _ _ hl]
  rw [radiusWeight_chargeRadius,zero_mul,zero_sub,Real.exp_neg,← div_eq_mul_inv] at hl
  rw [l1_monomial,map_one v,one_mul,radiusWeight_chargeRadius] at hl'
  rw [Real.exp_add]
  exact (div_le_iff₀ (Real.exp_pos _)).mp (hl.trans hl')
variable {d:ℓ × σ →₀ ℕ} {f:MvPolynomial (ℓ × σ) R} {B:ℝ}
omit [Nontrivial R] [Fintype ℓ] in
lemma abv_coeff_pump_of_term_le
    (hf:∀ a ∈ f.support,SameGrade e a d →
      coeff d (pump e M (monomial a 1)) ≠ 0 →
      v (coeff a f * coeff d (pump e M (monomial a 1))) ≤ exp B) :
    v (coeff d (pump e M f)) ≤ exp (Fintype.card ι * (selectedDegree e d:ℝ) + B):= by
  classical
  let s:= f.support.filter fun a => coeff d (pump e M (monomial a 1)) ≠ 0
  rw [coeff_pump,← Finset.sum_subset (show s ⊆ f.support from Finset.filter_subset ..)]
  · have hgrade a (ha:a ∈ s):= sameGrade_of_pump_monomial (Finset.mem_filter.mp ha).2
    rw [Real.exp_add]
    refine (v.sum_le ..).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (card_le_exp_of_sameGrade e hgrade)
      (Real.exp_pos _).le)
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun a ha =>
      hf a (Finset.mem_filter.mp ha).1 (hgrade a ha) (Finset.mem_filter.mp ha).2
  · intro a ha h
    have:coeff d (pump e M (monomial a 1)) = 0:= by
      by_contra hn
      exact h (Finset.mem_filter.mpr ⟨ha,hn⟩)
    rw [this,mul_zero]
lemma abv_coeff_pump_charge (ν χ:ι→ ℝ)
    (hM:∀ i j k,v (M i j k) ≤ exp (R₀ + (χ k - ν j) * w i))
    (hf:∀ a ∈ f.support,SameGrade e a d →
      coeff d (pump e M (monomial a 1)) ≠ 0 →
      v (coeff a f) ≤ exp (B + charge e w ν a)) :
    v (coeff d (pump e M f)) ≤
      exp (B + charge e w χ d + (R₀ + 2 * Fintype.card ι) * selectedDegree e d):= by
  have heq:B + charge e w χ d + (R₀ + 2 * Fintype.card ι) * selectedDegree e d =
      Fintype.card ι * (selectedDegree e d:ℝ) +
      (B + charge e w χ d + (R₀ + Fintype.card ι) * selectedDegree e d):= by ring
  rw [heq]
  refine abv_coeff_pump_of_term_le _ _ ?_
  intro a ha hgr hne
  rw [map_mul]
  refine (mul_le_mul (hf a ha hgr hne) (abv_coeff_pump_monomial e v w ν χ hM a d)
    (v.nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,hgr.selectedDegree_eq]
  exact le_of_eq (congrArg exp (by ring))
lemma abv_coeff_pump {A:ℝ}
    (hM:∀ i j k,v (M i j k) ≤ exp (R₀ + A * w i))
    (hf:∀ a ∈ f.support,SameGrade e a d →
      coeff d (pump e M (monomial a 1)) ≠ 0→ v (coeff a f) ≤ exp B) :
    v (coeff d (pump e M f)) ≤
      exp (B + A * blockMass e w d + (R₀ + 2 * Fintype.card ι) * selectedDegree e d):= by
  rw [← charge_const]
  refine abv_coeff_pump_charge e v w (fun _ => 0) _ ?_ ?_
  · simpa only [sub_zero] using hM
  · simpa only [charge_const,zero_mul,add_zero] using hf
lemma abv_coeff_pump_fixed
    (hM:∀ i j k,v (M i j k) ≤ exp R₀)
    (hf:∀ a ∈ f.support,SameGrade e a d →
      coeff d (pump e M (monomial a 1)) ≠ 0→ v (coeff a f) ≤ exp B) :
    v (coeff d (pump e M f)) ≤
      exp (B + (R₀ + 2 * Fintype.card ι) * selectedDegree e d):= by
  simpa using abv_coeff_pump (A:= 0) (R₀:= R₀) e v (fun _ => 0) (by simpa using hM) hf
end Norm
section Damp
lemma _root_.Finsupp.sum_pow_degree_le [Fintype σ] {r:ℝ}
    (h0:0 ≤ r) (h1:r < 1) (s:Finset (σ →₀ ℕ)) :
    ∑ d ∈ s,r ^ d.degree ≤ ((1 - r)⁻¹)^Fintype.card σ:= by
  classical
  let t (i:σ):= Finset.range (s.sup (fun d => d i) + 1)
  let emb:(σ →₀ ℕ) ↪ (σ→ ℕ):= ⟨_,DFunLike.coe_injective⟩
  calc
    _ = ∑ x ∈ s.map emb,∏ i,r ^ x i:= by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finsupp.degree_eq_sum,Finset.prod_pow_eq_pow_sum]
      rfl
    _ ≤ ∑ x ∈ Fintype.piFinset t,∏ i,r ^ x i:= by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro x hx
      obtain ⟨d,hd,rfl⟩:= Finset.mem_map.mp hx
      exact Fintype.mem_piFinset.mpr fun i =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:= fun d => d i) hd))
    _ ≤ _:= by
      rw [← Finset.prod_univ_sum t (fun _ n => r ^ n),← Finset.card_univ,
        ← Finset.prod_const]
      refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg h0 _) fun i _ => ?_
      rw [inv_eq_one_div,le_div_iff₀ (sub_pos.mpr h1)]
      unfold t
      rw [geom_sum_mul_neg]
      exact sub_le_self _ (pow_nonneg h0 _)
open scoped OAT.MvPolynomialNorm
variable {R:Type*} [SeminormedCommRing R] {b:ℝ}
public def damp (b:ℝ):RingSeminorm (MvPolynomial σ R) :=
  l1 (SeminormedRing.toRingSeminorm R) (fun _ => (⟨exp (-b),(Real.exp_pos _).le⟩:ℝ≥0))
lemma damp_C (b:ℝ) (r:R) :
    damp b (C r:MvPolynomial σ R) = ‖r‖ :=
  l1_C ..
lemma damp_le_norm (hb:0 ≤ b) (f:MvPolynomial σ R) :
    damp b f ≤ ‖f‖:= by
  rw [damp,norm_eq_l1]
  refine (l1_le_of_radiusWeight_le (A:= 1) _ ?_).trans (mul_one _).le
  intro d _
  erw [radiusWeight_const]
  exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb))
lemma norm_coeff_le_of_damp {f:MvPolynomial σ R} {A:ℝ}
    (h:damp b f ≤ exp A) (d:σ →₀ ℕ) :
    ‖coeff d f‖ ≤ exp (A + b * d.degree):= by
  unfold damp at h
  have he:= (coeff_weight_le_l1 _ _ d f).trans h
  erw [radiusWeight_const] at he
  change ‖coeff d f‖ * exp (-b) ^ d.degree ≤ exp A at he
  rw [Real.exp_neg,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at he
  rwa [Real.exp_add,mul_comm b,Real.exp_nat_mul]
lemma damp_le_exp_card [Fintype σ] (hb:1 ≤ b)
    {f:MvPolynomial σ R} (hf:∀ d,‖coeff d f‖ ≤ 1) :
    damp b f ≤ exp (Fintype.card σ):= by
  have htwo:(2:ℝ) ≤ exp 1:= by simpa [one_add_one_eq_two] using Real.add_one_le_exp 1
  have hr:exp (-b) ≤ 2⁻¹:= by
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr (htwo.trans (Real.exp_le_exp.mpr hb))
  erw [damp,l1_apply]
  refine le_trans (b:= ∑ d ∈ f.support,exp (-b) ^ d.degree) ?_ ?_
  · refine Finset.sum_le_sum fun d _ => ?_
    erw [radiusWeight_const]
    exact mul_le_of_le_one_left (pow_nonneg (Real.exp_pos _).le _) (hf d)
  · refine (Finsupp.sum_pow_degree_le (Real.exp_pos _).le (by linarith) _).trans ?_
    have hpos:0 < 1 - exp (-b):= by linarith
    have h:(1 - exp (-b))⁻¹ ≤ 2:= by
      rw [inv_eq_one_div,div_le_iff₀ hpos]
      linarith
    simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by positivity)
      (h.trans htwo) (Fintype.card σ)
lemma damp_pump_le [NormOneClass R] {M:σ→ Matrix ι ι R} (hb:0 ≤ b)
    (hM:∀ i j,∑ k,‖M i j k‖ ≤ exp b)
    (f:MvPolynomial (ℓ × σ) R) :
    damp b (pump e M f) ≤ ‖f‖:= by
  rw [damp,norm_eq_l1]
  refine l1_pump_le e M (by exact norm_one) ?_ ?_ _
  · intro i j
    rw [← Finset.sum_mul]
    change (∑ k,‖M i j k‖) * exp (-b) ≤ 1
    rw [Real.exp_neg,← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr (hM i j)
  · intro l _ i
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb)
end Damp
lemma norm_coeff_pump_of_damp {K:Type*} [NormedField K] [Fintype ℓ] [Fintype σ]
    {M:σ→ Matrix ι ι K} {R A b:ℝ} (w:σ→ ℕ)
    (hM:∀ i j k,‖M i j k‖ ≤ exp (R + A * w i))
    {f:MvPolynomial (ℓ × σ) K} {B:ℝ} (hf:damp b f ≤ exp B)
    (d:ℓ × σ →₀ ℕ) :
    ‖coeff d (pump e M f)‖ ≤
      exp (B + b * d.degree + A * blockMass e w d +
        (R + 2 * Fintype.card ι) * selectedDegree e d):= by
  refine abv_coeff_pump e (NormedField.toAbsoluteValue K) w hM ?_
  intro a _ hgr _
  rw [← hgr.degree_eq]
  exact norm_coeff_le_of_damp hf a
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Boost.Stage
section
section
noncomputable section
namespace OAT.CurvePeriods.Boost
open NumberField OAT.Arith MvPolynomial Pace
open Real (exp)
open scoped OAT.MvPolynomialNorm
variable {K:Type} [Field K] [NumberField K] {i:RootI K}
  {n:Type} [Fintype n] [DecidableEq n]
  {cmp:Comparison K n} {S:Marks K}
public structure FinAdj (D:KeyData i cmp S) (lo:ℕ) (R:ℝ)
    (p:S.finite) (J:Matrix n n K) (c:K):Prop where
  integral j k:IsIntegral ℤ (J j k)
  cancels:J * (c • D.finiteTest p) = 1
  scale:p.val.abv c ≤ exp R
  compat v:RespectsWeight (D.wt (S.fin p))
    (D.Low lo (v,S.fin p) * J.map (i.embedding v))
  bound v j k:‖(D.Low lo (v,S.fin p) * J.map (i.embedding v)) j k‖ ≤ exp R
public structure Bounds (D:KeyData i cmp S) (hi lo:ℕ) (R:ℝ):Prop where
  lo_pos:0 < lo
  one_le:1 ≤ R
  kappa:D.κ ≤ R
  card:(Fintype.card n:ℝ) ≤ R
  big:D.A ≤ R / 2
  abswt u j:|D.wt u j| ≤ R / 2
  high j:∑ k,‖D.High hi j k‖ ≤ exp R
  low t j k:‖(D.Low lo t)⁻¹ j k‖ ≤ exp R
  finite (p:S.finite):∃ J c,FinAdj D lo R p J c
section Bounds
open Filter
private lemma eventually_finAdj (D:KeyData i cmp S) (lo:ℕ) (p:S.finite) :
    ∀ᶠ R:ℝ in atTop,∃ J c,FinAdj D lo R p J c:= by
  let M:= D.finiteTest p
  obtain ⟨b,hb,_,h⟩:= Place.exists_denominator
    (fun jk:n × n => M⁻¹ jk.1 jk.2) (Set.finite_range _)
  let J:= (b:K) • M⁻¹
  let c:= (b:K)⁻¹
  have hscale:∀ᶠ R in atTop,p.val.abv c ≤ exp R :=
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  have hbound:∀ᶠ R in atTop,∀ v j k,
      ‖(D.Low lo (v,S.fin p) * J.map (i.embedding v)) j k‖ ≤ exp R:= by
    simp only [eventually_all]; intros
    exact Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hscale,hbound] with R hs hd
  refine ⟨J,c,fun j k => h (j,k),?_,hs,?_,hd⟩
  · let:= (D.unit_finiteTest p).invertible
    change ((b:K) • M⁻¹) * ((b:K)⁻¹ • M) = _
    rw [smul_mul_assoc,mul_smul_comm,smul_inv_smul₀ (by exact_mod_cast hb.ne'),
      Matrix.inv_mul_of_invertible]
  · intro v
    have:J.map (i.embedding v) = (b:ℂ) • (M.map (i.embedding v))⁻¹:= by
      rw [← map_matrix_inv]
      ext; simp [J]
    rw [this,mul_smul_comm]
    exact (D.Low_compat lo v p).smul _
lemma eventually_bounds (D:KeyData i cmp S) (hi:ℕ) {lo:ℕ} (hlo:0 < lo) :
    ∀ᶠ R:ℝ in atTop,Bounds D hi lo R:= by
  have hw:∀ᶠ R:ℝ in atTop,∀ u j,|D.wt u j| ≤ R / 2:= by
    simp only [eventually_all]
    intro u j
    filter_upwards [eventually_ge_atTop (2 * |D.wt u j|)] with R h
    linarith
  have hh:∀ᶠ R in atTop,∀ j,∑ k,‖D.High hi j k‖ ≤ exp R :=
    eventually_all.mpr fun j => Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  have hl:∀ᶠ R in atTop,∀ t j k,‖(D.Low lo t)⁻¹ j k‖ ≤ exp R:= by
    simp only [eventually_all]; intros
    exact Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  have hf:∀ᶠ R in atTop,∀ p,∃ J c,FinAdj D lo R p J c :=
    eventually_all.mpr (eventually_finAdj D lo)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop D.κ,
      eventually_ge_atTop (Fintype.card n:ℝ),eventually_ge_atTop (2 * D.A),
      hw,hh,hl,hf]
    with R h1 hk hc hA hw hh hl hf
  exact ⟨hlo,h1,hk,hc,by linarith only [hA],hw,hh,hl,hf⟩
end Bounds
private lemma vanish {x:qbar} {a:ℝ} (ha:a < 0)
    (ha':∀ σ:qbar →+* ℂ,RootI.Good σ→ ‖σ x‖ ≤ exp a)
    (hf:∀ v:Emb qbar,v.base ≠ none→ v.abv x ≤ 1) :
    x = 0:= by
  by_contra hx
  apply not_le.mpr ha
  rw [← Emb.product_formula x,← Emb.mean_arch (K:= ↥qbar) a]
  refine Emb.mean_mono (Emb.light_log x) (Emb.light_arch a) fun v => ?_
  rw [Real.log_le_iff_le_exp (v.abv.pos hx),Emb.arch]
  split
  · rename_i hv
    obtain ⟨base,σ⟩:= v
    change base = none at hv
    subst base
    by_cases hσ:RootI.Good σ
    · exact ha' σ hσ
    · have h:= ha' _ (RootI.good_conj hσ)
      rw [RingHom.comp_apply,Complex.norm_conj] at h
      exact h
  · rw [Real.exp_zero]
    exact hf v ‹_›
variable {D:KeyData i cmp S} {hi lo:ℕ} {R:ℝ} {L:ℕ}
public structure Stage (D:KeyData i cmp S) (hi lo:ℕ) (R:ℝ) (p:Pace L)
    (X:Samples L→ Matrix n n K) (e:n ↪ Lane L)
    (d:Vars L →₀ ℕ) (G:ℝ):Prop extends Bounds D hi lo R where
  sample j:D.Sample (p.w j) (X j)
  mass:blockMass e p.w d = G
  pos:0 < G
  deg:R * d.degree ≤ D.κ / 64 * G
  last:R * laneMass p.w d (e D.k) ≤ D.κ / 16 * G
variable {p:Pace L} {X:Samples L→ Matrix n n K} {e:n ↪ Lane L}
  {d:Vars L →₀ ℕ} {G:ℝ}
namespace Stage
variable (st:Stage D hi lo R p X e d G)
include st
lemma Rpos:0 < R:= zero_lt_one.trans_le st.one_le
lemma kGpos:0 < D.κ * G:= mul_pos D.κ_pos st.pos
lemma kG_le:D.κ * G ≤ R * G:= mul_le_mul_of_nonneg_right st.kappa st.pos.le
lemma cost :
    (R + 2 * Fintype.card n) * selectedDegree e d ≤ (3 / 64) * D.κ * G:= by
  have h:= mul_le_mul
    (show R + 2 * Fintype.card n ≤ 3 * R by linarith only [st.card])
    (Nat.cast_le.mpr (selectedDegree_le e d)) (Nat.cast_nonneg _) (by linarith only [st.Rpos])
  linarith only [h,st.deg]
lemma operator_bound {M:Samples L→ Matrix n n ℂ}
    (hM:∀ j a b,‖M j a b‖ ≤ exp (R + R * p.w j))
    {b:Vars L →₀ ℕ} (hb:SameGrade e d b)
    {f:MvPolynomial (Vars L) ℂ} {C:ℝ} (hf:damp R f ≤ exp C) :
    ‖coeff b (pump e M f)‖ ≤ exp (C + 2 * R * G):= by
  refine (norm_coeff_pump_of_damp e p.w hM hf b).trans (Real.exp_le_exp.mpr ?_)
  rw [← hb.blockMass_eq,st.mass,← hb.degree_eq,← hb.selectedDegree_eq]
  linarith only [st.deg,st.cost,st.kG_le,st.kGpos]
lemma high_entries (j:Samples L) (a b:n) :
    ‖((X j).map (i.embedding D.star)) a b‖ ≤ exp (R + R * p.w j):= by
  rw [Matrix.map_apply,i.norm_embedding]
  refine ((st.sample j).bound (S.inf D.star) a b).trans (Real.exp_le_exp.mpr ?_)
  have hAR:D.A ≤ R:= by linarith only [st.big,st.Rpos]
  exact (mul_le_mul_of_nonneg_right hAR (Nat.cast_nonneg _)).trans
    (le_add_of_nonneg_left st.Rpos.le)
lemma low_entries (t:InfinitePlace K × S) (j:Samples L) (a b:n) :
    ‖(D.Low lo t)⁻¹ a b‖ ≤ exp (R + R * p.w j) :=
  (st.low t a b).trans (Real.exp_le_exp.mpr
    (le_add_of_nonneg_right (mul_nonneg st.Rpos.le (Nat.cast_nonneg _))))
private lemma decay {F:Type} [Field F] (v:AbsoluteValue F ℝ)
    (u:S) {M:Samples L→ Matrix n n F}
    (hM:∀ j a b,v (M j a b) ≤ exp R * ‖D.eval i u (X j) a b‖)
    {f:MvPolynomial (Vars L) F}
    (hf:∀ a,SameGrade e d a→ v (coeff a f) ≤ exp (D.κ / 4 * G))
    (htiny:∀ a,SameGrade e d a→ charge e p.w (D.wt u) a ≤ D.κ / 2 * G →
      v (coeff a f) ≤ exp (-2 * R * G)) :
    v (coeff d (pump e M f)) ≤ exp (-D.κ / 8 * G):= by
  let χ (b:n):= if b = D.k then R else 0
  have hentry j a b:v (M j a b) ≤ exp (R + (χ b - D.wt u a) * p.w j):= by
    rw [Real.exp_add]
    refine (hM ..).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    by_cases h:b = D.k
    · have:D.A ≤ χ b - D.wt u a:= by
        simp only [χ,h,↓reduceIte]
        linarith only [st.big,(abs_le.mp (st.abswt u a)).2]
      exact ((st.sample j).eval_le u a b).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)))
    · simpa [χ,h] using (st.sample j).small u a b h
  have hcoeff a (ha:SameGrade e d a) :
      v (coeff a f) ≤ exp (-D.κ / 4 * G + charge e p.w (D.wt u) a):= by
    by_cases h:charge e p.w (D.wt u) a ≤ D.κ / 2 * G
    · have hwt (j:n):-R ≤ D.wt u j:= by
        linarith only [(abs_le.mp (st.abswt u j)).1,st.Rpos]
      have hl:= charge_mono e p.w hwt a
      rw [charge_const,← ha.blockMass_eq,st.mass] at hl
      exact (htiny a ha h).trans
        (Real.exp_le_exp.mpr (by linarith only [hl,st.kG_le,st.kGpos]))
    · exact (hf a ha).trans (Real.exp_le_exp.mpr (by linarith only [h]))
  refine (abv_coeff_pump_charge e v p.w (D.wt u) χ hentry
    (fun a _ ha _ => hcoeff a ha.symm)).trans (Real.exp_le_exp.mpr ?_)
  unfold χ
  rw [charge_ite]
  linarith only [st.cost,st.last,st.kGpos]
lemma via_low (t:InfinitePlace K × S) (M:Samples L→ Matrix n n ℂ)
    (f:MvPolynomial (Vars L) ℂ) :
    pump e M f =
      pump e (fun j => D.Low lo t * M j)
        (pump e (fun _ => (D.Low lo t)⁻¹) f):= by
  let:= (D.unit_Low st.lo_pos t).invertible
  rw [pump_pump]
  congr 2
  funext j
  rw [Pi.mul_apply,← mul_assoc,Matrix.inv_mul_of_invertible,one_mul]
variable {P:MvPolynomial (Vars L) qbar}
  (hint:∀ a,IsIntegral ℤ (coeff a P))
  (hhouse:∀ σ:qbar →+* ℂ,damp R (map σ P) ≤ exp (D.κ / 8 * G))
  (htiny:∀ σ t,D.views σ t→ ∀ a,
    SameGrade e d a→ charge e p.w (D.wt t.2) a ≤ D.κ / 2 * G →
      ‖coeff a (pump e (fun _ => (D.Low lo t)⁻¹) (map σ P))‖ ≤ exp (-2 * R * G))
include hhouse htiny in
private lemma decay_arch (σ:qbar →+* ℂ) (hσ:RootI.Good σ) :
    ‖σ (coeff d (pump e (fun j => (X j).map (i.embedQ D.star)) P))‖ ≤
      exp (-D.κ / 8 * G):= by
  let v:= i.move D.star σ
  let t:= (v,S.inf v)
  rw [← coeff_map,map_pump,st.via_low t]
  refine st.decay (NormedField.toAbsoluteValue ℂ) (S.inf v) ?_ ?_
    (htiny σ t ⟨hσ,rfl⟩)
  · intro j a b
    have hmap:((X j).map (i.embedQ D.star)).map σ = (X j).map (i.embedding v):= by
      rw [i.embedding_move _ hσ]; rfl
    rw [hmap,D.norm_eval_inf,KeyData.Low,smul_mul_assoc,Matrix.smul_apply]
    change ‖(lo:ℂ)⁻¹ • (_:ℂ)‖ ≤ _
    rw [norm_smul,norm_inv,Complex.norm_natCast]
    have h1:(1:ℝ) ≤ lo:= by exact_mod_cast st.lo_pos
    exact mul_le_mul_of_nonneg_right
      ((inv_le_one_of_one_le₀ h1).trans (Real.one_le_exp st.Rpos.le)) (norm_nonneg _)
  · intro a ha
    have hM (j:Samples L) z b:‖(D.Low lo t)⁻¹ z b‖ ≤ exp (R + 0 * p.w j):= by
      simpa using st.low t z b
    refine (norm_coeff_pump_of_damp e p.w hM (hhouse σ) a).trans (Real.exp_le_exp.mpr ?_)
    rw [← ha.degree_eq,← ha.selectedDegree_eq]
    linarith only [st.deg,st.cost,st.kGpos]
include htiny
private lemma vanish_finite {u:S.finite} {J:Matrix n n K} {c:K}
    (hj:FinAdj D lo R u J c)
    (a:Vars L →₀ ℕ) (ha:SameGrade e d a)
    (hw:charge e p.w (D.wt (S.fin u)) a ≤ D.κ / 2 * G)
    (haint:IsIntegral ℤ (coeff a (pump e (fun _ => J.map (i.embedQ D.star)) P))) :
    coeff a (pump e (fun _ => J.map (i.embedQ D.star)) P) = 0:= by
  apply vanish (a:= -(D.κ * G)) (neg_neg_of_pos st.kGpos) _
    (fun v hv => abv_le_one_of_isIntegral (v.isNonarchimedean hv) haint)
  intro σ hσ
  let v:= i.move D.star σ
  let t:= (v,S.fin u)
  have hmap:(J.map (i.embedQ D.star)).map σ = J.map (i.embedding v):= by
    rw [i.embedding_move _ hσ]; rfl
  rw [← coeff_map,map_pump]
  simp only [hmap]
  rw [st.via_low t]
  refine (abv_coeff_pump_fixed e (NormedField.toAbsoluteValue ℂ)
    (B:= -2 * R * G) (fun _ => hj.bound v) ?_).trans (Real.exp_le_exp.mpr ?_)
  · intro b _ hb hne
    have hq:= charge_eq_of_pump_monomial e _ p.w (D.wt (S.fin u))
      (fun _ _ _ h => hj.compat v h) hne
    exact htiny σ t ⟨hσ,rfl⟩ b (ha.trans hb.symm) (hq.le.trans hw)
  · rw [← ha.selectedDegree_eq]
    linarith only [st.cost,st.kG_le,st.kGpos]
include hint
private lemma decay_finite (v:Emb qbar) (hv:v.base ≠ none)
    (u:S.finite)
    (habv:∀ x,v.abv (i.embedQ D.star x) = u.val.abv x) :
    v.abv (coeff d (pump e (fun j => (X j).map (i.embedQ D.star)) P)) ≤
      exp (-D.κ / 8 * G):= by
  obtain ⟨J,c,hj⟩:= st.finite u
  let τ:= i.embedQ D.star
  let M (j:Samples L):= ((c • D.finiteTest u) * X j).map τ
  have hM (j:Samples L) (a b:n) :
      v.abv (M j a b) ≤ exp R * ‖D.eval i (S.fin u) (X j) a b‖:= by
    unfold M
    rw [smul_mul_assoc,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,
      habv,map_mul,D.norm_eval_fin]
    exact mul_le_mul_of_nonneg_right hj.scale (u.val.abv.nonneg _)
  have hprod:(fun _ => J.map τ) * M = (fun j => (X j).map τ):= by
    funext j
    unfold M
    rw [Pi.mul_apply,← Matrix.map_mul,← mul_assoc,hj.cancels,one_mul]
  have hJint:∀ a,IsIntegral ℤ (coeff a (pump e (fun _ => J.map τ) P)) :=
    pump_mem_coeffsSubring e (fun _ => J.map τ)
      (s:= (integralClosure ℤ (↥qbar)).toSubring)
      (fun _ a b => (hj.integral a b).map τ.toIntAlgHom) hint
  rw [← hprod,← pump_pump]
  refine st.decay v.abv (S.fin u) hM ?_ ?_
  · intro a _
    exact (abv_le_one_of_isIntegral (v.isNonarchimedean hv) (hJint a)).trans
      (Real.one_le_exp (by linarith only [st.kGpos]))
  · intro a ha hw
    rw [st.vanish_finite htiny hj a ha hw (hJint a),map_zero]
    exact (Real.exp_pos _).le
private lemma decay_nonarch (v:Emb qbar) (hv:v.base ≠ none) :
    v.abv (coeff d (pump e (fun j => (X j).map (i.embedQ D.star)) P)) ≤ 1:= by
  let τ:= i.embedQ D.star
  let w:= (v.comap τ).place
  have habv x:v.abv (τ x) = w.abv x:= by simp [w]
  by_cases hw:w ∈ S
  · have hbase:w.base ≠ none:= by simpa [w] using hv
    cases he:w with
    | inf _ =>
      rw [he] at hbase
      exact (hbase rfl).elim
    | fin u =>
      rw [he] at hw habv
      exact (st.decay_finite hint htiny v hv ⟨u,hw⟩ habv).trans
        (Real.exp_le_one_iff.mpr (by linarith only [st.kGpos]))
  · let A:Subring (↥qbar) :=
      { carrier:= {x | v.abv x ≤ 1}
        zero_mem':= show v.abv 0 ≤ 1 by simp
        one_mem':= show v.abv 1 ≤ 1 by simp
        add_mem':= fun {_ _} h g => (v.isNonarchimedean hv ..).trans (max_le h g)
        neg_mem':= fun {x} h => (v.abv.map_neg x).le.trans h
        mul_mem':= fun {x y} h g =>
          (map_mul v.abv x y).le.trans ((mul_le_of_le_one_left (v.abv.nonneg _) h).trans g) }
    exact pump_mem_coeffsSubring e (fun j => (X j).map τ) (s:= A)
      (fun j a b => (habv _).le.trans ((st.sample j).integral hw a b))
      (fun a => abv_le_one_of_isIntegral (v.isNonarchimedean hv) (hint a)) d
omit htiny
include hhouse
theorem propagate
    (hne:coeff d (pump e (fun j => (X j).map (i.embedding D.star))
      (map (algebraMap qbar ℂ) P)) ≠ 0) :
    ∃ σ t,D.views σ t ∧ ∃ a,SameGrade e d a ∧
      charge e p.w (D.wt t.2) a ≤ D.κ / 2 * G ∧
      exp (-2 * R * G) ≤
        ‖coeff a (pump e (fun _ => (D.Low lo t)⁻¹) (map σ P))‖:= by
  by_contra! h
  apply hne
  have hneg:-D.κ / 8 * G < 0:= by linarith only [st.kGpos]
  have he:= vanish hneg (st.decay_arch hhouse
      (fun σ t hv a ha hw => (h σ t hv a ha hw).le))
    (st.decay_nonarch hint (fun σ t hv a ha hw => (h σ t hv a ha hw).le))
  have hh:= congrArg (algebraMap qbar ℂ) he
  rw [map_zero,← coeff_map,map_pump] at hh
  exact hh
end Stage
open Filter
public structure Active (D:KeyData i cmp S) (hi lo:ℕ) (R:ℝ) (p:Pace L)
    (X:Samples L→ Matrix n n K) (e:n ↪ Lane L)
    (d:Vars L →₀ ℕ) (G:ℝ) (k:ℕ):Prop extends Stage D hi lo R p X e d G where
  budget_one:1 ≤ budget p
  budget_le:budget p ≤ height p
  vars:(Fintype.card (Vars L):ℝ) ≤ height p
  small:height p * k ≤ D.κ / 64 * G
  saving:100 * R * G < precision p * (k / (2 * (m L:ℝ)))
public structure Ready (D:KeyData i cmp S) (hi lo:ℕ) (p:Pace L)
    (X:Samples L→ Matrix n n K):Prop where
  budget_one:1 ≤ budget p
  start (e:n ↪ Lane L) {k:ℕ} (hk:0 < k) {β:Vars L →₀ ℕ}
    (hmin:lam L ^ 2 * k * p.N ≤ blockMass e p.w β)
    (hmax:∑ l,laneMass p.w β l ≤ (m L:ℝ)^2 * k * p.N)
    (f:MvPolynomial (Vars L) ℂ) (hne:coeff β f ≠ 0)
    (hint:f ∈ coeffsSubring _ ⊥)
    (hb:‖f‖ ≤ exp (4 * budget p * k)) :
    ∃ R d G,Active D hi lo R p X e d G k ∧ SameGrade e β d ∧
      exp (-R * G) ≤ ‖coeff d (pump e (fun j => D.HighX hi (X j)) f)‖
private lemma eventually_light (L:ℕ) {a:ℝ} (ha:0 < a) (b:ℝ) :
    ∀ᶠ p in fast L,b * p.light ≤ a * p.N:= by
  have ht:= tendsto_natCast_atTop_atTop (R:= ℝ).comp (tendsto_T L)
  filter_upwards [ht.eventually (eventually_ge_atTop (b / a))] with p hp
  change b / a ≤ p.T at hp
  calc
    _ ≤ (a * p.T) * p.light :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀' ha).mp hp) p.light_pos.le
    _ = _:= by rw [mul_assoc,mul_comm (p.T:ℝ),p.light_mul]
private lemma w_le_light (p:Pace L) (j:Samples L) :
    (p.w j:ℝ) ≤ p.light:= by
  rw [Pace.light,le_div_iff₀ (by exact_mod_cast p.T_pos),← p.wD j]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (p.T_le_D j)) (Nat.cast_nonneg _)
private lemma ordinary_degree (p:Pace L) {β:Vars L →₀ ℕ} {k:ℕ}
    (hmax:∑ l,laneMass p.w β l ≤ (m L:ℝ)^2 * k * p.N) :
    (β.degree:ℝ) ≤ (m L:ℝ)^2 * k * p.light:= by
  rw [Pace.light,← mul_div_assoc,le_div_iff₀ (by exact_mod_cast p.T_pos)]
  refine le_trans ?_ hmax
  rw [Finsupp.degree_eq_sum,Fintype.sum_prod_type,mul_comm]
  simp only [Nat.cast_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (p.T_le_w j)) (Nat.cast_nonneg _)
omit [DecidableEq n] in
private lemma block_le_total (e:n ↪ Lane L) (p:Pace L) (β:Vars L →₀ ℕ) :
    blockMass e p.w β ≤ ∑ l,laneMass p.w β l:= by
  rw [sum_eq_block_add_off e]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => laneMass_nonneg ..)
private lemma saving {k:ℕ} (hk:0 < k) (hR:0 ≤ R) (hm:200 * R < (m L:ℝ)^7)
    (hG:G ≤ (m L:ℝ)^2 * k * p.N) :
    100 * R * G < precision p * (k / (2 * (m L:ℝ))):= by
  have hm0:0 < (m L:ℝ):= by exact_mod_cast m_pos L
  have hN:0 < (p.N:ℝ):= by exact_mod_cast p.N_pos
  rw [precision,← mul_div_assoc,lt_div_iff₀ (by positivity)]
  calc
    _ ≤ 100 * R * ((m L:ℝ)^2 * k * p.N) * (2 * m L):= by gcongr
    _ = 200 * R * ((m L:ℝ)^3 * k * p.N):= by ring
    _ < (m L:ℝ)^7 * ((m L:ℝ)^3 * k * p.N) :=
      mul_lt_mul_of_pos_right hm (by positivity)
    _ = _:= by ring
theorem eventually_ready [JetEstimate] (D:KeyData i cmp S)
    {hi lo:ℕ} (hhi:0 < hi) (hlo:0 < lo) :
    ∀ᶠ L in atTop,∀ᶠ p in fast L,∀ X,
      (∀ j,D.Sample (p.w j) (X j))→ Ready D hi lo p X:= by
  obtain ⟨C,_,hjet⟩:= JetEstimate.detect D hi hhi
  obtain ⟨R,bounds,hC⟩:= ((eventually_bounds D hi hlo).and (eventually_ge_atTop C)).exists
  have hR:0 < R:= zero_lt_one.trans_le bounds.one_le
  have hκ:= D.κ_pos
  have hm:∀ᶠ L in atTop,200 * R < (m L:ℝ)^7 :=
    ((tendsto_pow_atTop (n:= 7) (by decide)).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_m)).eventually (eventually_gt_atTop _)
  filter_upwards [eventually_ge_atTop 1,hm,
    tendsto_lam.eventually (ge_mem_nhds (show 0 < D.κ / 64 by positivity))]
    with L hL hm hsmall
  change lam L ≤ D.κ / 64 at hsmall
  let δ:= (D.κ / 16) / R
  obtain ⟨c,hc,_,B,hB,test⟩:= hjet (m L) δ (by unfold δ; positivity)
  have hlam:= lam_pos L
  have ht:= tendsto_natCast_atTop_atTop (R:= ℝ) |>.comp (tendsto_T L)
  filter_upwards [ht.eventually (eventually_ge_atTop B),
    eventually_light L (pow_pos hlam 3) (L^100),
    eventually_light L (pow_pos hlam 3) (Fintype.card (Vars L)),
    eventually_light L (pow_pos hlam 2) B,
    eventually_light L (mul_pos hc (pow_pos hlam 2)) (4 * L^100),
    eventually_light L (mul_pos (show 0 < D.κ / 64 by positivity) (pow_pos hlam 2))
      (R * (m L:ℝ)^2)]
    with p hT hbudget hvars hlight hc' hdeg X hX
  change B ≤ p.T at hT
  have hb:1 ≤ budget p :=
    one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by exact_mod_cast hL)) p.light_ge_one
  refine ⟨hb,?_⟩
  intro e k hk β hmin hmax f hne hint hf
  let G:= blockMass e p.w β
  change _ ≤ G at hmin
  have hk':1 ≤ (k:ℝ):= by exact_mod_cast hk
  have hN:0 < (p.N:ℝ):= by exact_mod_cast p.N_pos
  have hG:0 < G:= lt_of_lt_of_le (by positivity) hmin
  have hlight':B * p.light ≤ G:= by
    refine hlight.trans (le_trans ?_ hmin)
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) hk') hN.le
  have hsmallprobe:4 * budget p * k ≤ c * G:= by
    calc
      _ = 4 * (L:ℝ)^100 * p.light * k:= by rw [budget,← mul_assoc]
      _ ≤ c * lam L ^ 2 * p.N * k :=
        mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg _)
      _ = c * (lam L ^ 2 * k * p.N):= by ring
      _ ≤ _:= by gcongr
  have sep (j k:Samples L) (hjk:j < k):B * p.w j ≤ (p.w k:ℝ) :=
    (mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg _)).trans (by exact_mod_cast p.sep hjk)
  have hB0:0 ≤ B:= zero_le_one.trans hB
  obtain ⟨d,hd,hlast,hcoef⟩:= test p.w X hX
    (fun j => hT.trans (Nat.cast_le.mpr (p.T_le_w j))) sep e β G rfl
    ((le_mul_of_one_le_right hB0 p.light_ge_one).trans hlight')
    (fun j => (mul_le_mul_of_nonneg_left (w_le_light p j) hB0).trans hlight')
    f hne
    (fun a => by simpa [eq_comm] using Subring.mem_bot.mp (mem_coeffsSubring.mp hint a))
    (fun a => (norm_coeff_le a f).trans (hf.trans (Real.exp_le_exp.mpr hsmallprobe)))
  refine ⟨R,d,G,?_,hd,(Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hC) hG.le)).trans hcoef⟩
  refine
    { toBounds:= bounds
      sample:= hX
      mass:= (hd.blockMass_eq p.w).symm
      pos:= hG
      deg:= ?_
      last:= ?_
      budget_one:= hb
      budget_le:= hbudget
      vars:= (le_mul_of_one_le_right (Nat.cast_nonneg _) p.light_ge_one).trans hvars
      small:= ?_
      saving:= saving hk hR.le hm ((block_le_total ..).trans hmax) }
  · rw [← hd.degree_eq]
    calc
      _ ≤ R * ((m L:ℝ)^2 * k * p.light) :=
        mul_le_mul_of_nonneg_left (ordinary_degree p hmax) hR.le
      _ = R * (m L:ℝ)^2 * p.light * k:= by ring
      _ ≤ D.κ / 64 * lam L ^ 2 * p.N * k :=
        mul_le_mul_of_nonneg_right hdeg (Nat.cast_nonneg _)
      _ = D.κ / 64 * (lam L ^ 2 * k * p.N):= by ring
      _ ≤ _:= by gcongr
  · refine (mul_le_mul_of_nonneg_left hlast hR.le).trans ?_
    rw [← mul_assoc]
    rw [show R * δ = D.κ / 16 from mul_div_cancel₀ _ hR.ne']
  · calc
      _ = lam L * (lam L ^ 2 * k * p.N):= by unfold height; ring
      _ ≤ _:= by gcongr
end OAT.CurvePeriods.Boost
end
end
end

-- CurvePeriods.Boost.Transfer
section
noncomputable section
namespace OAT.CurvePeriods.Boost
open NumberField OAT.Tensor.Dual
open Real (exp)
variable {L:ℕ} {p:Pace L}
  {I:Type} [Fintype I] {k:ℕ} {f:(Fin k→ I)→ ℤ}
section Estimates
variable {R:Type} [CommRing R]
open Finset
private lemma mem_splitDot {A E:I→ R} {S:Subring R}
    (ha:∀ z,A z ∈ S) (he:∀ z,E z ∈ S) (j:ℕ) :
    splitDot f j A E ∈ S:= by
  rw [splitDot_sum]
  refine S.sum_mem fun i _ => S.mul_mem (intCast_mem S _) ?_
  rw [splitPower_sum]
  exact S.sum_mem fun _ _ => S.mul_mem (S.prod_mem fun _ _ => he _) (S.prod_mem fun _ _ => ha _)
variable {v:RingSeminorm R}
private lemma bound_mul {x y:R} {a b:ℝ}
    (hx:v x ≤ exp a) (hy:v y ≤ exp b) :
    v (x * y) ≤ exp (a + b):= by
  rw [Real.exp_add]
  exact (map_mul_le_mul ..).trans (mul_le_mul hx hy (apply_nonneg ..) (Real.exp_pos _).le)
private lemma bound_sum {J:Type} {s:Finset J} {g:J→ R} {a b:ℝ}
    (hs:(s.card:ℝ) ≤ exp a) (h:∀ j ∈ s,v (g j) ≤ exp b) :
    v (∑ j ∈ s,g j) ≤ exp (a + b):= by
  refine ((MvPolynomial.map_sum_le_sum ..).trans (sum_le_sum h)).trans ?_
  rw [sum_const,nsmul_eq_mul,Real.exp_add]
  exact mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
private lemma bound_prod {J:Type} (hv:v 1 = 1) {g:J→ R} {a:ℝ}
    (h:∀ j,v (g j) ≤ exp a) (s:Finset J) :
    v (∏ j ∈ s,g j) ≤ exp (a * s.card):= by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hv]
  | @insert j s hj ih =>
    rw [prod_insert hj,card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,
      add_comm _ (1:ℝ),mul_add,mul_one]
    exact bound_mul (h j) ih
private lemma bound_cast (hv:v 1 = 1) (z:ℤ) :
    v z ≤ |(z:ℝ)|:= by
  let:= v.toSeminormedRing
  have:‖(1:R)‖ = 1:= hv
  change ‖(z:R)‖ ≤ _
  simpa [this,Int.norm_eq_abs] using norm_zsmul_le z (1:R)
private lemma two_le_exp {a:ℝ} (ha:1 ≤ a):2 ≤ exp a:= by
  linarith only [Real.add_one_le_exp a,ha]
private lemma SmallProbe.estimate (hf:SmallProbe p f)
    (hv:v 1 = 1) {a:ℝ} (ha:1 ≤ a) (hb:budget p ≤ a)
    {A E:I→ R} (hA:∀ z,v (A z) ≤ exp a) (hE:∀ z,v (E z) ≤ exp a)
    (j:ℕ) :
    v (splitDot f j A E) ≤ exp (4 * a * k):= by
  have hc:((univ:Finset (Fin k→ I)).card:ℝ) ≤ exp (a * k):= by
    simpa [Fintype.card_fun,mul_comm a,Real.exp_nat_mul] using
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hf.card.trans (Real.exp_le_exp.mpr hb)) k
  have hs:(((univ:Finset (Fin k)).powersetCard j).card:ℝ) ≤ exp (a * k):= by
    rw [card_powersetCard,card_univ,Fintype.card_fin,mul_comm,Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast Nat.choose_le_two_pow k j)
      (pow_le_pow_left₀ (by norm_num) (two_le_exp ha) k)
  rw [splitDot_sum,show 4 * a * k = a*k + (a*k + (a*k + a*k)) by ring]
  refine bound_sum hc fun i _ => bound_mul ?_ ?_
  · exact ((bound_cast hv _).trans (hf.bound i)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)))
  · rw [splitPower_sum_ite]
    refine bound_sum hs fun s _ => ?_
    have h (l:Fin k):v (if l ∈ s then E (i l) else A (i l)) ≤ exp a:= by
      split
      · exact hE _
      · exact hA _
    simpa using bound_prod hv h univ
end Estimates
section Shift
open Polynomial
variable {R:Type} [CommRing R] [Algebra ℂ R]
private lemma shift (J:R →ₗ[ℂ] ℂ) (j:ℕ) (A U E:I→ R) :
    ∃ (h:ℕ) (t:ℂ),‖t‖ = 1 ∧
      ‖J (splitDot f j (A + U) E)‖ ≤
        exp k * ‖J (splitDot f h A (U + algebraMap ℂ R t • E))‖:= by
  let P (h:ℕ):= splitDot f h (C ∘ A) (C ∘ U + (X:R[X]) • (C ∘ E))
  obtain ⟨h,-,hmax⟩:= Finset.exists_max_image (Finset.range (k+1))
    (fun h => ‖J ((P h).coeff j)‖) (by simp)
  obtain ⟨t,ht,hroot⟩:= (P h).exists_root_norm_ge_coeff j J
  have he:evalRingHom (algebraMap ℂ R t) (P h) =
      splitDot f h A (U + algebraMap ℂ R t • E):= by
    unfold P
    rw [map_splitDot]
    congr 1 <;> funext <;> simp
    rw [Algebra.smul_def,mul_comm]
  refine ⟨h,t,ht.norm_eq_one,?_⟩
  rw [splitDot_translate,_root_.map_sum,← he]
  refine (norm_sum_le_of_le _ hmax).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul (Real.add_one_le_exp k) hroot (norm_nonneg _) (Real.exp_pos _).le
private lemma shift_scaled (J:R →ₗ[ℂ] ℂ) (j:ℕ) (A U E:I→ R) (z:ℂ) :
    ∃ (h:ℕ) (t:ℂ),‖t‖ = 1 ∧
      ‖z‖ ^ j * ‖J (splitDot f j (A + algebraMap ℂ R z • U) E)‖ ≤
        exp k * (‖z‖ ^ h * ‖J (splitDot f h A (U + algebraMap ℂ R t • E))‖):= by
  obtain ⟨h,t,ht,hle⟩:= shift (f:= f) J j A (algebraMap ℂ R z • U) (algebraMap ℂ R z • E)
  rw [smul_comm _ _ E,← smul_add] at hle
  simp only [splitDot_smul_right,← _root_.map_pow,← Algebra.smul_def,
    _root_.map_smul,norm_smul,norm_pow] at hle
  exact ⟨h,t,ht,hle⟩
end Shift
open MvPolynomial Pace
open scoped OAT.MvPolynomialNorm
section Specialize
variable {A T:Type} [CommRing A] [Algebra ℂ A]
private lemma root_grid (P:MvPolynomial T A) (a:T →₀ ℕ) (J:A →ₗ[ℂ] ℂ) :
    ∃ q:T→ qbar,(∀ t,IsOfFinOrder (q t)) ∧ ‖J (coeff a P)‖ ≤
      ‖J (eval (fun t => algebraMap ℂ A (q t:ℂ)) P)‖:= by
  obtain ⟨z,hz,h⟩:= P.exists_root_norm_ge_coeff a J
  have hq t:z t ∈ qbar:= mem_algebraicClosure_iff.mpr
    ((isIntegral_root (hz t)).tower_top.isAlgebraic)
  refine ⟨fun t => ⟨z t,hq t⟩,fun t => ?_,h⟩
  obtain ⟨n,hn,he⟩:= (hz t).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,Subtype.ext he⟩
private lemma root_grid_ne (P:MvPolynomial T A) (J:A →ₗ[ℂ] ℂ)
    (y:T→ ℂ) (hy:J (eval (fun t => algebraMap ℂ A (y t)) P) ≠ 0) :
    ∃ q:T→ qbar,(∀ t,IsOfFinOrder (q t)) ∧
      J (eval (fun t => algebraMap ℂ A (q t:ℂ)) P) ≠ 0:= by
  obtain ⟨a,ha⟩:∃ a,J (coeff a P) ≠ 0:= by
    by_contra! h
    apply hy
    rw [P.as_sum,map_sum,map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [eval_monomial,Finsupp.prod]
    simp only [← map_pow,← map_prod]
    rw [mul_comm,← Algebra.smul_def,map_smul,h,smul_zero]
  obtain ⟨q,hq,h⟩:= root_grid P a J
  exact ⟨q,hq,norm_pos_iff.mp ((norm_pos_iff.mpr ha).trans_le h)⟩
private lemma arith_direction {V:Type} (J:MvPolynomial V ℂ →ₗ[ℂ] ℂ)
    {H E:I→ MvPolynomial V ℂ} {j:ℕ} (h:J (splitDot f j H E) ≠ 0) :
    ∃ W:I→ MvPolynomial V qbar,
      (∀ z a,IsIntegral ℤ (coeff a (W z))) ∧
      (∀ (σ:qbar →+* ℂ) z a,‖σ (coeff a (W z))‖ ≤ 1) ∧
      J (splitDot f j H (map (algebraMap qbar ℂ) ∘ W)) ≠ 0:= by
  classical
  let D (z:I):MvPolynomial (I × (V →₀ ℕ)) (MvPolynomial V ℂ) :=
    ∑ a ∈ (E z).support,X (z,a) * C (monomial a 1)
  let P:= splitDot f j (C ∘ H) D
  have evalP (u:I × (V →₀ ℕ)→ ℂ) :
      eval (fun t => C (u t)) P =
        splitDot f j H (fun z => ∑ a ∈ (E z).support,monomial a (u (z,a))):= by
    unfold P
    rw [map_splitDot]
    congr 1 <;> funext <;> simp [D,C_mul_monomial]
  let y (t:I × (V →₀ ℕ)):= coeff t.2 (E t.1)
  have hy:J (eval (fun t => C (y t)) P) ≠ 0:= by
    rw [evalP]
    simpa only [y,← as_sum] using h
  obtain ⟨q,hq,hne⟩:= root_grid_ne P J y hy
  let W (z:I):= ∑ a ∈ (E z).support,monomial a (q (z,a))
  have hc z a:coeff a (W z) = if a ∈ (E z).support then q (z,a) else 0:= by
    simp only [W,coeff_sum,coeff_monomial,Finset.sum_ite_eq']
  refine ⟨W,fun z a => ?_,fun σ z a => ?_,?_⟩
  · rw [hc]
    split
    · exact isIntegral_root (hq _)
    · exact isIntegral_zero
  · rw [hc]
    split
    · exact (σ.toMonoidHom.isOfFinOrder (hq _)).norm_eq_one.le
    · simp
  · change J (eval (fun t => C (q t:ℂ)) P) ≠ 0 at hne
    rw [evalP (fun t => (q t:ℂ))] at hne
    simpa [Function.comp_def,W,map_monomial] using hne
end Specialize
variable {K:Type} [Field K] [NumberField K] {i:Arith.RootI K}
  {n:Type} [Fintype n] [DecidableEq n]
  {cmp:Comparison K n} {S:Marks K}
  {D:KeyData i cmp S} {hi lo:ℕ} {R:ℝ}
  {X:Samples L→ Matrix n n K} {e:n ↪ Lane L}
  {d:Vars L →₀ ℕ} {G:ℝ}
private abbrev Poly (L:ℕ):= MvPolynomial (Vars L) ℂ
private def observe (e:n ↪ Lane L) (M:Samples L→ Matrix n n ℂ)
    (a:Vars L →₀ ℕ):Poly L →ₗ[ℂ] ℂ :=
  (lcoeff ℂ a).comp (pump e M).toLinearMap
private lemma damp_one:damp R (1:Poly L) = 1:= by
  simpa using damp_C (σ:= Vars L) R (1:ℂ)
private lemma precision_nonneg (p:Pace L):0 ≤ precision p:= by
  unfold precision
  positivity
namespace Active
variable (s:Active D hi lo R p X e d G k)
include s
private lemma hone:1 ≤ height p:= s.budget_one.trans s.budget_le
private lemma double:exp (height p) ≤ exp (2 * height p) :=
  Real.exp_le_exp.mpr (by linarith only [s.hone])
private lemma double_plus:1 + exp (height p) ≤ exp (2 * height p):= by
  rw [two_mul,Real.exp_add]
  have h:= two_le_exp s.hone
  linarith only [h,mul_le_mul_of_nonneg_right h (Real.exp_pos (height p)).le]
private lemma direction_bound (t:ℂ) (ht:‖t‖ = 1)
    (z:ℂ) (hz:‖z‖ = exp (-precision p))
    {u w:Poly L} (hu:‖u‖ ≤ exp (-precision p))
    (hw:damp R w ≤ exp (height p)) :
    damp R (C z⁻¹ * u + C t * w) ≤ exp (2 * height p):= by
  refine le_trans ?_ s.double_plus
  refine (map_add_le_add ..).trans (add_le_add ((map_mul_le_mul ..).trans ?_)
    ((map_mul_le_mul ..).trans ?_))
  · rw [damp_C,norm_inv,hz,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
    exact (damp_le_norm s.Rpos.le _).trans hu
  · rw [damp_C,ht,one_mul]
    exact hw
private lemma order_le (j h:ℕ) {M:ℝ}
    (hle:exp (-precision p) ^ j * exp (-3 * R * G) ≤
      exp k * (exp (-precision p) ^ h * M))
    (hb:M ≤ exp (4 * (2 * height p) * k + 2 * R * G)) :
    (h:ℝ) ≤ j + k / (2 * (m L:ℝ)):= by
  have hle':= hle.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (by positivity)) (Real.exp_pos _).le)
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,
    ← Real.exp_add,← Real.exp_add,Real.exp_le_exp] at hle'
  have hk:= le_mul_of_one_le_left (Nat.cast_nonneg k) s.hone
  by_contra! h
  linarith only [mul_le_mul_of_nonneg_left h.le (precision_nonneg p),hle',hk,
    s.small,s.saving,s.kG_le,s.kGpos]
private lemma displace (hf:SmallProbe p f)
    {M:Samples L→ Matrix n n ℂ}
    (hM:∀ l a b,‖M l a b‖ ≤ exp (R + R * p.w l))
    {b:Vars L →₀ ℕ} (hb:SameGrade e d b)
    {j:ℕ} {A B E:I→ Poly L}
    (hlarge:exp (-3 * R * G) ≤ ‖observe e M b (splitDot f j A E)‖)
    (hclose:∀ i,‖A i - B i‖ ≤ exp (-precision p))
    (hB:∀ i,‖B i‖ ≤ exp (2 * height p))
    (hE:∀ i,damp R (E i) ≤ exp (height p)) :
    ∃ h E',observe e M b (splitDot f h B E') ≠ 0 ∧
      (h:ℝ) ≤ j + k / (2 * (m L:ℝ)):= by
  let z:ℂ:= exp (-precision p)
  have hz:‖z‖ = exp (-precision p):= Complex.norm_of_nonneg (Real.exp_pos _).le
  have hz0:z ≠ 0:= by unfold z; exact_mod_cast (Real.exp_pos _).ne'
  let U:= algebraMap ℂ (Poly L) z⁻¹ • (A - B)
  have hA:B + algebraMap ℂ (Poly L) z • U = A:= by
    unfold U
    rw [smul_smul,← map_mul,mul_inv_cancel₀ hz0,map_one,one_smul,add_sub_cancel]
  obtain ⟨h,t,ht,hle⟩:= shift_scaled (f:= f) (observe e M b) j B U E z
  rw [hA,hz] at hle
  have hle':= (mul_le_mul_of_nonneg_left hlarge
    (pow_nonneg (Real.exp_pos _).le _)).trans hle
  refine ⟨h,U + algebraMap ℂ (Poly L) t • E,?_,s.order_le _ _ hle' ?_⟩
  · intro h0
    rw [h0,norm_zero,mul_zero,mul_zero] at hle'
    exact not_lt_of_ge hle' (by positivity)
  · exact s.operator_bound hM hb (hf.estimate damp_one (by linarith only [s.hone])
      (by linarith only [s.hone,s.budget_le])
      (fun i => (damp_le_norm s.Rpos.le _).trans (hB i))
      (fun i => s.direction_bound t ht z hz (hclose i) (hE i)) h)
omit s in
private def Goal (_s:Active D hi lo R p X e d G k)
    (model:InfinitePlace K × S→ (I→ Poly L)→ Prop)
    (f:(Fin k→ I)→ ℤ) (j:ℕ):Prop :=
  ∃ t Y E' j' β',
    model t (fun z => pump e (fun _ => D.Low lo t) (Y z)) ∧
    coeff β' (splitDot f j' Y E') ≠ 0 ∧
    (j':ℝ) ≤ j + k / (m L:ℝ) ∧
    SameGrade e d β' ∧
    charge e p.w (D.wt t.2) β' ≤ D.κ / 2 * G
omit s in
private def jet (_s:Active D hi lo R p X e d G k):Poly L →ₗ[ℂ] ℂ :=
  observe e (fun l => (X l).map (i.embedding D.star)) d
omit s in
private def lowObs (_s:Active D hi lo R p X e d G k)
    (t:InfinitePlace K × S) (b:Vars L →₀ ℕ):Poly L →ₗ[ℂ] ℂ :=
  observe e (fun _ => (D.Low lo t)⁻¹) b
private lemma via_den {P:MvPolynomial (Vars L) qbar} (den:qbar) (hd:den ≠ 0)
    (hd':∀ σ:qbar →+* ℂ,‖σ den‖ ≤ exp (height p * k))
    (hint:∀ a,IsIntegral ℤ (coeff a (C den * P)))
    (hb:∀ σ:qbar →+* ℂ,damp R (map σ P) ≤ exp (4 * height p * k))
    (hne:s.jet (map (algebraMap qbar ℂ) P) ≠ 0) :
    ∃ σ t,D.views σ t ∧ ∃ b,SameGrade e d b ∧
      charge e p.w (D.wt t.2) b ≤ D.κ / 2 * G ∧
      exp (-3 * R * G) ≤ ‖s.lowObs t b (map σ P)‖:= by
  have he (σ:qbar →+* ℂ):map σ (C den * P) = σ den • map σ P:= by
    rw [map_mul,map_C,Algebra.smul_def]
    rfl
  have hne':s.jet (map (algebraMap qbar ℂ) (C den * P)) ≠ 0:= by
    rw [he,map_smul,smul_eq_mul]
    exact mul_ne_zero ((map_ne_zero _).mpr hd) hne
  have hb' (σ:qbar →+* ℂ):damp R (map σ (C den * P)) ≤ exp (D.κ / 8 * G):= by
    rw [map_mul,map_C]
    have:damp R (C (σ den):Poly L) ≤ exp (height p * k) :=
      (damp_C ..).le.trans (hd' σ)
    exact (bound_mul this (hb σ)).trans (Real.exp_le_exp.mpr
      (by linarith only [s.small,s.kGpos]))
  obtain ⟨σ,t,hv,b,hb,hc,h⟩:= s.propagate hint hb' hne'
  refine ⟨σ,t,hv,b,hb,hc,?_⟩
  change _ ≤ ‖s.lowObs t b _‖ at h
  rw [he,map_smul,norm_smul] at h
  apply le_of_mul_le_mul_left _ (Real.exp_pos (height p * k))
  rw [← Real.exp_add]
  refine le_trans (Real.exp_le_exp.mpr ?_)
    (h.trans (mul_le_mul_of_nonneg_right (hd' σ) (norm_nonneg _)))
  linarith only [s.small,s.kGpos,s.kG_le]
variable {model:InfinitePlace K × S→ (I→ Poly L)→ Prop}
  {T:I→ Poly L} {den:qbar} {H:I→ MvPolynomial (Vars L) qbar} {j h:ℕ}
private lemma of_low (hf:SmallProbe p f)
    (ha:ArithApprox D.views model (height p) (precision p) T den H)
    (hh:(h:ℝ) ≤ j + k / (2 * (m L:ℝ)))
    {σ t} (hv:D.views σ t) {b} (hb:SameGrade e d b)
    (hc:charge e p.w (D.wt t.2) b ≤ D.κ / 2 * G)
    {E:I→ Poly L}
    (hlarge:exp (-3 * R * G) ≤
      ‖s.lowObs t b (splitDot f h (map σ ∘ H) E)‖)
    (hE:∀ i,damp R (E i) ≤ exp (height p)) :
    s.Goal model f j:= by
  obtain ⟨B,hm,he⟩:= ha.low σ t hv
  have hbnd z:‖B z‖ ≤ exp (2 * height p):= by
    rw [← sub_add_cancel (B z) (map σ (H z))]
    refine ((norm_add_le ..).trans (add_le_add ?_ (ha.house σ z))).trans s.double_plus
    rw [norm_sub_rev]
    exact (he z).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (precision_nonneg p)))
  obtain ⟨h',E',hne,hle⟩:= s.displace hf (s.low_entries t) hb hlarge he hbnd hE
  let φ:Poly L →+* Poly L:= (pump e (fun _ => (D.Low lo t)⁻¹)).toRingHom
  refine ⟨t,φ ∘ B,φ ∘ E',h',b,?_,?_,?_,hb,hc⟩
  · have hcancel:(fun z => pump e (fun _ => D.Low lo t) ((φ ∘ B) z)) = B:= by
      funext z
      change pump _ _ (pump _ _ _) = _
      rw [pump_pump]
      refine Eq.trans ?_ (pump_one e (B z))
      congr 2
      let:= (D.unit_Low s.lo_pos t).invertible
      funext l
      exact Matrix.inv_mul_of_invertible _
    rwa [hcancel]
  · rw [← map_splitDot]
    exact hne
  · rw [mul_comm 2,div_mul_eq_div_div] at hh hle
    linarith only [hh,hle]
private lemma of_arith (hf:SmallProbe p f)
    (ha:ArithApprox D.views model (height p) (precision p) T den H)
    (hh:(h:ℝ) ≤ j + k / (2 * (m L:ℝ))) {E:I→ Poly L}
    (hne:s.jet (splitDot f h (map (algebraMap qbar ℂ) ∘ H) E) ≠ 0) :
    s.Goal model f j:= by
  obtain ⟨W,hint,hc,hne⟩:= arith_direction s.jet hne
  have hw (σ:qbar →+* ℂ) (z:I):damp R (map σ (W z)) ≤ exp (height p):= by
    refine (damp_le_exp_card s.one_le ?_).trans (Real.exp_le_exp.mpr s.vars)
    simpa only [coeff_map] using hc σ z
  have hb (σ:qbar →+* ℂ) :
      damp R (map σ (splitDot f h H W)) ≤ exp (4 * height p * k):= by
    rw [map_splitDot]
    exact hf.estimate damp_one s.hone s.budget_le
      (fun z => (damp_le_norm s.Rpos.le _).trans (ha.house σ z)) (hw σ) h
  have hi:∀ a,IsIntegral ℤ (coeff a (C (den ^ (k-h)) * splitDot f h H W)):= by
    rw [map_pow,← splitDot_smul_left]
    change splitDot _ _ _ _ ∈ coeffsSubring _ (integralClosure ℤ (↥qbar)).toSubring
    apply mem_splitDot _ hint
    intro z a
    rw [Pi.smul_apply,smul_eq_mul,coeff_C_mul_apply]
    exact ha.integral z a
  have hd (σ:qbar →+* ℂ):‖σ (den ^ (k-h))‖ ≤ exp (height p * k):= by
    rw [map_pow,norm_pow,mul_comm,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) (ha.house_den σ) (k-h)).trans
      (pow_le_pow_right₀ (Real.one_le_exp (zero_le_one.trans s.hone)) (Nat.sub_le _ _))
  rw [← map_splitDot] at hne
  obtain ⟨σ,t,hv,b,hb,hc,hn⟩:= s.via_den _ (pow_ne_zero _ ha.ne) hd hi hb hne
  rw [map_splitDot] at hn
  exact s.of_low hf ha hh hv hb hc hn (hw σ)
private lemma of_deform (hf:SmallProbe p f)
    (hd:Deform D.views model (height p) (precision p) T)
    {E:I→ Poly L} (hE:∀ i,damp R (E i) ≤ exp (height p))
    (hlarge:exp (-R * G) ≤ ‖s.jet (splitDot f j T E)‖) :
    s.Goal model f j:= by
  obtain ⟨curve,h0,ha⟩:= hd
  let val (x:Poly L) (z:I):= (curve z).eval x
  let P:= splitDot f j curve (Polynomial.C ∘ E)
  have evalP x:P.eval x = splitDot f j (val x) E:= by
    change Polynomial.evalRingHom x (splitDot _ _ _ _) = _
    rw [map_splitDot]
    congr 1
    funext; simp
  obtain ⟨z,hz,h⟩:= P.exists_root_norm_ge_coeff 0 s.jet
  rw [Polynomial.coeff_zero_eq_eval_zero,evalP,evalP,show val 0 = T from funext h0] at h
  obtain ⟨den,H,ha⟩:= ha z hz.norm_eq_one
  have hlarge':exp (-3 * R * G) ≤ ‖s.jet (splitDot f j (val (C z)) E)‖ :=
    (Real.exp_le_exp.mpr (by linarith only [s.kGpos,s.kG_le])).trans (hlarge.trans h)
  let incl:= algebraMap qbar ℂ
  have hc i:‖val (C z) i - (map incl ∘ H) i‖ ≤ exp (-precision p) :=
    (norm_sub_rev ..).le.trans (ha.high i)
  obtain ⟨h,E',hne,hh⟩:= s.displace hf s.high_entries (.refl _ _) hlarge' hc
    (fun i => (ha.house _ i).trans s.double) hE
  exact s.of_arith hf ha hh hne
private lemma of_family (hf:SmallProbe p f) {Param:Type}
    {A E:I→ MvPolynomial Param (Poly L)} (hE:SmallFamily p E)
    (hd:∀ q:Param→ qbar,(∀ a,IsOfFinOrder (q a)) →
      Deform D.views model (height p) (precision p)
        (fun z => pump e (fun _ => D.High hi) (eval (fun a => C (q a:ℂ)) (A z))))
    (a:Param →₀ ℕ)
    (hlarge:exp (-R * G) ≤ ‖coeff d (pump e (fun l => D.HighX hi (X l))
      (coeff a (splitDot f j A E)))‖) :
    s.Goal model f j:= by
  obtain ⟨q,hq,h⟩:= root_grid (splitDot f j A E) a
    (observe e (fun l => D.HighX hi (X l)) d)
  let φ:MvPolynomial Param (Poly L) →+* Poly L :=
    (pump e (fun _ => D.High hi)).toRingHom.comp (eval (fun a => C (q a:ℂ)))
  have hd':Deform D.views model (height p) (precision p) (φ ∘ A):= hd q hq
  apply s.of_deform hf hd' (E:= φ ∘ E)
  · intro z
    refine (damp_pump_le e s.Rpos.le (fun _ => s.high) _).trans ?_
    refine (norm_eval_le ?_ _).trans ((hE.norm z).trans (Real.exp_le_exp.mpr s.budget_le))
    intro a
    exact (norm_C _).le.trans (hq a).norm_eq_one.le
  · rw [← map_splitDot]
    change _ ≤ ‖coeff d (pump e (fun l => (X l).map (i.embedding D.star))
      (pump e (fun _ => D.High hi) (eval (fun a => C (q a:ℂ)) (splitDot f j A E))))‖
    rw [pump_pump]
    exact hlarge.trans h
end Active
private theorem Ready.works (r:Ready D hi lo p X):Works D hi lo p:= by
  constructor
  intro e I _ k f hf Param A E hA hE model hd j β hmin hmax hne
  obtain ⟨a,ha⟩:= hne
  have hint:coeff a (splitDot f j A E) ∈ coeffsSubring _ ⊥ :=
    mem_coeffsSubring.mp (mem_splitDot hA.integer hE.integer j) a
  have hb:‖splitDot f j A E‖ ≤ exp (4 * budget p * k) :=
    hf.estimate (v:= SeminormedRing.toRingSeminorm (MvPolynomial Param (Poly L)))
      (by simp) r.budget_one le_rfl hA.norm hE.norm j
  obtain ⟨R,d,G,s,hs,h⟩:= r.start e hf.pos hmin hmax _ ha hint
    ((norm_coeff_le ..).trans hb)
  obtain ⟨t,Y,E',j',β',hm,hne,hj,hs',hc⟩:= s.of_family hf hE hd a h
  rw [hs.blockMass_eq,s.mass]
  exact ⟨t,Y,E',j',β',hm,hne,hj,hs.trans hs',hc⟩
theorem Results.assemblyStep [JetEstimate]:Results:= by
  constructor
  intro K _ _ i n _ _ cmp S D hi lo hhi hlo
  filter_upwards [eventually_ready D hhi hlo] with L h
  filter_upwards [h] with p h sample
  choose X hX using sample
  exact (h X hX).works
end OAT.CurvePeriods.Boost
end
end

-- CurvePeriods.Jets.SlabPeak
section
section
noncomputable section
namespace OAT.CurvePeriods.Slab
open Real (exp)
open fwdDiff
section degree
variable {G H:Type*} [AddCommMonoid G] [AddCommMonoid H]
public def Degree (f:G→ ℤ) (h:G) (d:ℝ):Prop :=
  ∀ n:ℕ,d < n→ (Δ_[h])^[n] f = 0
namespace Degree
variable {f g:G→ ℤ} {h:G} {d e:ℝ}
lemma mono (hf:Degree f h d) (hle:d ≤ e):Degree f h e :=
  fun n hn => hf n (hle.trans_lt hn)
lemma comp (hf:Degree f h d) (p:H→ G) (k:H) (hk:∀ x,p (x+k) = p x + h) :
    Degree (fun x => f (p x)) k d:= by
  have t:Function.Semiconj (fun m:G→ ℤ => fun x => m (p x)) Δ_[h] Δ_[k]:= by
    intro m
    ext x
    simp [fwdDiff,hk]
  intro n hn
  rw [← t.iterate_right,hf n hn]
  rfl
lemma shift (hf:Degree f h d) (z:G) :
    Degree (fun x => f (x + z)) h d :=
  hf.comp _ _ fun _ => add_right_comm ..
lemma diff (hf:Degree f h d):Degree (Δ_[h] f) h (d-1):= by
  intro n hn
  rw [← Function.iterate_succ_apply]
  apply hf
  push_cast
  linarith
lemma zero (h:G) (d:ℝ):Degree (0:G→ ℤ) h d:= by
  intro n _
  rw [← fwdDiff_aux.coe_fwdDiffₗ_pow,map_zero]
lemma invariant (f:G→ ℤ) (h:G) (hf:∀ x,f (x+h) = f x):Degree f h 0:= by
  have e:Δ_[h] f = 0:= by ext; simp [fwdDiff,hf]
  rintro (_|n) hn
  · simp at hn
  · rw [Function.iterate_succ_apply,e]
    exact zero h (-1) n (by linarith)
lemma smul (hf:Degree f h d) (a:ℤ):Degree (a • f) h d:= by
  intro n hn
  rw [fwdDiff_iter_const_smul,hf n hn,smul_zero]
lemma sum {ι:Type*} (s:Finset ι) (a:ι→ G→ ℤ)
    (ha:∀ i ∈ s,Degree (a i) h d):Degree (∑ i ∈ s,a i) h d:= by
  intro n hn
  rw [fwdDiff_iter_finsetSum]
  exact Finset.sum_eq_zero fun i hi => ha i hi n hn
lemma mul (hf:Degree f h d) (hg:Degree g h e):Degree (f * g) h (d+e):= by
  intro n
  induction n generalizing d e f g with
  | zero =>
    intro hn
    push_cast at hn
    have:d < 0 ∨ e < 0:= by contrapose! hn; linarith
    rw [Function.iterate_zero_apply]
    rcases this with hd|he
    · rw [show f = 0 from hf 0 (by simpa),zero_mul]
    · rw [show g = 0 from hg 0 (by simpa),mul_zero]
  | succ n ih =>
    intro hn
    have:Δ_[h] (f * g) = (fun x => f (x+h)) * Δ_[h] g + Δ_[h] f * g:= by
      ext
      simp only [fwdDiff,Pi.add_apply,Pi.mul_apply]
      ring
    push_cast at hn
    rw [Function.iterate_succ_apply,this,fwdDiff_iter_add,
      ih (hf.shift h) hg.diff (by linarith),ih hf.diff hg (by linarith),add_zero]
end Degree
end degree
private def bump (a:ℤ) (k:ℕ) (z:ℤ):ℤ :=
  Ring.choose (z+a) k * Ring.choose (-(z + -a)) k
private lemma degree_bump (a:ℤ) (k:ℕ):Degree (bump a k) 1 (2*k):= by
  have h (k:ℕ):Degree (fun z:ℤ => Ring.choose z k) 1 k:= by
    induction k with
    | zero =>
      simp only [Ring.choose_zero_right,Nat.cast_zero]
      exact Degree.invariant _ _ fun _ => rfl
    | succ k ih =>
      rintro (_|n) hn
      · simp at hn; linarith
      · have e:Δ_[1] (fun z:ℤ => Ring.choose z (k+1)) =
            fun z => Ring.choose z k:= by
          ext z
          simp [fwdDiff,Ring.choose_succ_succ]
        rw [Function.iterate_succ_apply,e]
        exact ih n (by simpa using hn)
  rw [two_mul]
  refine ((h k).shift a).mul ?_
  simp_rw [Ring.choose_neg,sub_eq_add_neg,add_assoc]
  exact ((h k).shift _).smul _
private lemma nat_choose_bound (n k:ℕ) {t:ℝ} (ht:0 < t) :
    (n.choose k:ℝ) ≤ exp (t * n + (1/t) * k):= by
  by_cases h:n < k
  · rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero]
    positivity
  have b:t ^ k * (n.choose k:ℝ) ≤ (t+1)^n:= by
    rw [add_pow]
    simpa using Finset.single_le_sum (f:= fun i => t ^ i * 1^(n-i) * (n.choose i:ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (show k < n+1 by omega))
  calc
    _ = (t ^ k * (n.choose k:ℝ)) * (1/t)^k:= by rw [div_pow,one_pow]; field_simp
    _ ≤ (exp t)^n * (exp (1/t))^k:= by
      gcongr
      · exact b.trans (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _)
      · linarith [Real.add_one_le_exp (1/t)]
    _ = _:= by rw [Real.exp_add,mul_comm t,mul_comm (1/t),Real.exp_nat_mul,Real.exp_nat_mul]
private lemma choose_norm_of_nonneg (z:ℤ) (k:ℕ) (hz:0 ≤ z) :
    ‖Ring.choose z k‖ = z.toNat.choose k:= by
  nth_rw 1 [← Int.toNat_of_nonneg hz]
  rw [Ring.choose_natCast]
  simp
private lemma choose_bound (z:ℤ) (k:ℕ) {t:ℝ} (ht:0 < t) :
    ‖Ring.choose z k‖ ≤ exp (t * (‖z‖+k) + (1/t) * k):= by
  by_cases hz:0 ≤ z
  · rw [choose_norm_of_nonneg z k hz]
    refine (nat_choose_bound _ _ ht).trans ?_
    gcongr
    have e:= Int.toNat_of_nonneg hz
    rify at e
    rw [e,Int.norm_eq_abs]
    exact (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))
  · have hu (u:ℤˣ) (x:ℤ):‖u • x‖ = ‖x‖:= by
      rcases Int.units_eq_one_or u with rfl|rfl <;> simp
    nth_rw 1 [← neg_neg z]
    have hz':0 ≤ -z + k - 1:= by omega
    rw [Ring.choose_neg,hu,choose_norm_of_nonneg _ _ hz']
    refine (nat_choose_bound _ _ ht).trans ?_
    gcongr
    have e:= Int.toNat_of_nonneg hz'
    rify at e
    rw [e,Int.norm_eq_abs]
    linarith [neg_le_abs (z:ℝ)]
private lemma bump_bound (a:ℤ) (k:ℕ) (z:ℤ) {D t:ℝ} (ht:0 < t)
    (ha:‖a‖ ≤ 4*D) (hk:(k:ℝ) ≤ D) (hz:‖z‖ ≤ D) :
    ‖bump a k z‖ ≤ exp (12*t*D + 2*(1/t)*k):= by
  unfold bump
  rw [norm_mul]
  refine (mul_le_mul (choose_bound _ _ ht) (choose_bound _ _ ht)
    (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp,norm_neg]
  have hc:(‖z+a‖+k) + (‖z + -a‖+k) ≤ 12*D:= by
    linarith [norm_add_le z a,norm_add_le z (-a),norm_neg a]
  linarith only [mul_le_mul_of_nonneg_left hc ht.le]
private lemma desc_prod (z:ℤ) (k:ℕ) (hz:(k:ℤ) ≤ z) :
    (k.factorial:ℝ) * ‖Ring.choose z k‖ =
      ∏ i ∈ Finset.range k,((z:ℝ) - i):= by
  rw [choose_norm_of_nonneg z k (by omega),← Nat.cast_mul,
    ← Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_prod_range,
    Nat.cast_prod]
  refine Finset.prod_congr rfl ?_
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Nat.cast_sub (by omega)]
  congr 1
  exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ z by omega)
private lemma bump_decay {a z:ℤ} {k:ℕ} {s:ℝ} (hs:0 ≤ s)
    (hle:‖z‖ + k ≤ (a:ℝ)) (hz:s*a ≤ ‖z‖) :
    ‖bump a k z‖ ≤ ‖bump a k 0‖ * exp (k * (-(s^2))):= by
  rw [Int.norm_eq_abs] at hle hz
  have ha:(k:ℤ) ≤ a:= by rify; linarith [abs_nonneg (z:ℝ)]
  have hp:(k:ℤ) ≤ z+a:= by rify; linarith [neg_le_abs (z:ℝ)]
  have hm:(k:ℤ) ≤ -(z + -a):= by rify; linarith [le_abs_self (z:ℝ)]
  have hf:(0:ℝ) < k.factorial:= by positivity
  apply le_of_mul_le_mul_left _ (mul_pos hf hf)
  simp only [bump,norm_mul,zero_add,neg_neg]
  rw [← mul_assoc _ _ (exp _)]
  rw [mul_mul_mul_comm (k.factorial:ℝ),desc_prod _ k hp,desc_prod _ k hm]
  rw [mul_mul_mul_comm (k.factorial:ℝ),desc_prod _ k ha]
  rw [Real.exp_nat_mul,show exp (-(s^2)) ^ k =
    ∏ _i ∈ Finset.range k,exp (-(s^2)) by simp]
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show (i:ℤ) ≤ z+a by omega)))
      (sub_nonneg.mpr (by exact_mod_cast (show (i:ℤ) ≤ -(z + -a) by omega)))
  · intro i hi
    rw [Finset.mem_range] at hi
    have ia:(i:ℝ) ≤ (a:ℝ):= by exact_mod_cast (show (i:ℤ) ≤ a by omega)
    have le:(s*(a-i))^2 ≤ |(z:ℝ)|^2:= by
      apply pow_le_pow_left₀ (mul_nonneg hs (sub_nonneg.mpr ia))
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hs).trans hz
    rw [sq_abs] at le
    push_cast
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
      (mul_self_nonneg _))
    linarith only [le]
private lemma bump_kill (k:ℕ) (z:ℤ) (hz:‖z‖ ≤ k) (hne:z ≠ 0) :
    bump k k z = 0:= by
  have hz':-(k:ℤ) ≤ z ∧ z ≤ k:= by
    rw [← abs_le]
    rw [Int.norm_eq_abs] at hz
    exact_mod_cast hz
  have zero (a:ℤ) (ha:0 ≤ a) (hl:a < k):Ring.choose a k = 0:= by
    rw [← Int.toNat_of_nonneg ha,Ring.choose_natCast,Nat.choose_eq_zero_of_lt (by omega)]
    simp
  unfold bump
  rcases lt_or_gt_of_ne hne with h|h
  · exact mul_eq_zero_of_left (zero _ (by omega) (by omega)) _
  · exact mul_eq_zero_of_right _ (zero _ (by omega) (by omega))
private lemma bump_at_zero (a k:ℕ) :
    bump a k 0 = (a.choose k:ℤ)^2:= by
  simp [bump,Ring.choose_natCast,sq]
theorem peak {α δ:ℝ} (hα:0 < α) (hδ:0 < δ) (hδ1:δ ≤ 1) :
    ∃ c > (0:ℝ),∃ e > (0:ℝ),∃ B:ℝ,∀ D:ℝ,B ≤ D →
      ∃ f:ℤ→ ℤ,f 0 ≠ 0 ∧ Degree f 1 (δ*D) ∧
        (∀ z,‖z‖ ≤ D→ ‖f z‖ ≤ exp (28*D)) ∧
        (∀ z,‖z‖ ≤ c*D→ z ≠ 0→ f z = 0) ∧
        (∀ z,‖z‖ ≤ D→ α*D ≤ ‖z‖→ ‖f z‖ ≤ ‖f 0‖ * exp (-e*D)):= by
  let s:= α/4
  have hs:0 < s:= by positivity
  let e:= s^2 * δ / 32
  have he:0 < e:= by positivity
  let t:= e/24
  have ht:0 < t:= by positivity
  let c:= min (δ/8) (e*t/4)
  have hc:0 < c:= by positivity
  refine ⟨c,hc,e,he,max 1 (16/δ),?_⟩
  intro D hD
  obtain ⟨hD1,hDδ⟩:= max_le_iff.mp hD
  have hD0:0 < D:= by linarith only [hD1]
  rw [div_le_iff₀ hδ] at hDδ
  let a:= ⌈2*D⌉₊
  have ha₁:2*D ≤ (a:ℝ):= Nat.le_ceil _
  have ha₂:(a:ℝ) ≤ 4*D:= by
    calc (a:ℝ) ≤ 2*D+1:= (Nat.ceil_lt_add_one (by positivity)).le
         _ ≤ _:= by linarith only [hD1]
  let k:= ⌈δ*D/16⌉₊
  have hk₁:δ*D/16 ≤ (k:ℝ):= Nat.le_ceil _
  have hk₂:(k:ℝ) ≤ δ/8*D:= by
    calc (k:ℝ) ≤ δ*D/16+1:= (Nat.ceil_lt_add_one (by positivity)).le
         _ ≤ _:= by linarith only [hDδ]
  let j:= ⌊c*D⌋₊
  have hj₁:(j:ℝ) ≤ c*D:= Nat.floor_le (by positivity)
  have hj₂:(j:ℝ) ≤ δ/8*D:= hj₁.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hD0.le)
  have hdD:δ/8*D ≤ D:= mul_le_of_le_one_left hD0.le (by linarith only [hδ1])
  have hk:= hk₂.trans hdD
  have hj:= hj₂.trans hdD
  have ha':‖(a:ℤ)‖ ≤ 4*D:= by simpa using ha₂
  have hj':‖(j:ℤ)‖ ≤ 4*D:= by simp; linarith only [hj,hD0]
  have hj0:bump j j 0 = 1:= by simp [bump_at_zero]
  refine ⟨bump a k * bump j j,?_,?_,?_,?_,?_⟩
  · rw [Pi.mul_apply,hj0,mul_one,bump_at_zero]
    exact pow_ne_zero _ (by exact_mod_cast (Nat.choose_pos (show k ≤ a by rify; linarith only [hk,ha₁,hD0])).ne')
  · exact ((degree_bump _ _).mul (degree_bump _ _)).mono (by linarith only [hk₂,hj₂,hDδ])
  · intro z hz
    rw [Pi.mul_apply,norm_mul]
    refine (mul_le_mul (bump_bound _ _ _ zero_lt_one ha' hk hz)
      (bump_bound _ _ _ zero_lt_one hj' hj hz) (by positivity) (by positivity)).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [hk,hj]
  · intro z hz hne
    have hz':‖z‖ ≤ j:= by
      have:z.natAbs ≤ j:= Nat.le_floor (by simpa [Int.norm_eq_abs] using hz)
      simpa [Int.norm_eq_abs] using (Nat.cast_le (α:= ℝ)).mpr this
    rw [Pi.mul_apply,bump_kill j z hz' hne,mul_zero]
  · intro z hz hzα
    have hzs:s * ((a:ℤ):ℝ) ≤ ‖z‖:= by
      push_cast
      calc
        _ ≤ s * (4*D):= by gcongr
        _ = α*D:= by dsimp [s]; ring
        _ ≤ _:= hzα
    rw [Pi.mul_apply,Pi.mul_apply,hj0,mul_one,norm_mul]
    refine (mul_le_mul (bump_decay hs.le (by push_cast; linarith only [hz,hk,ha₁]) hzs)
      (bump_bound _ _ _ ht hj' hj hz) (by positivity) (by positivity)).trans ?_
    rw [mul_assoc,← Real.exp_add]
    gcongr
    have kj:(j:ℝ) ≤ e*t/4*D :=
      hj₁.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hD0.le)
    have jcost:2*(1/t)*j ≤ e*D/2:= by
      rw [show 2*(1/t)*j = (2*j)/t by ring,div_le_iff₀ ht]
      linarith only [kj]
    dsimp [t,e] at jcost ⊢
    linarith only [jcost,mul_le_mul_of_nonneg_right hk₁ (sq_nonneg s)]
end OAT.CurvePeriods.Slab
end
end
end

-- CurvePeriods.Jets.SlabExact
section
section
noncomputable section
namespace OAT.CurvePeriods.Slab
open Real (exp)
variable {m:ℕ}
public def level (D:Fin m→ ℝ) (z:Fin m→ ℤ):ℝ :=
  ∑ i,(z i:ℝ) / D i
public def InBox (D:Fin m→ ℝ) (r:ℝ) (z:Fin m→ ℤ):Prop :=
  ∀ i,‖z i‖ ≤ r * D i
public def slab (D:Fin m→ ℝ) (c r:ℝ):Finset (Fin m→ ℤ) :=
  let b:Fin m→ ℤ:= fun i => ⌊r * D i⌋
  (Finset.Icc (-b) b).filter (fun z => |level D z| ≤ r*c)
variable {D:Fin m→ ℝ} {c r s:ℝ} {x y:Fin m→ ℤ}
lemma mem_slab:x ∈ slab D c r ↔ InBox D r x ∧ |level D x| ≤ r*c:= by
  unfold slab
  rw [Finset.mem_filter,Finset.mem_Icc]
  apply and_congr_left'
  rw [Pi.le_def,Pi.le_def,← forall_and]
  refine forall_congr' fun i => ?_
  rw [Pi.neg_apply,← abs_le,Int.le_floor,Int.cast_abs,Int.norm_eq_abs]
lemma InBox.add (hx:InBox D r x) (hy:InBox D s y) :
    InBox D (r+s) (x+y):= by
  intro i
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hx i) (hy i))
lemma add_slab (hx:x ∈ slab D c r) (hy:y ∈ slab D c s) :
    x + y ∈ slab D c (r+s):= by
  rw [mem_slab] at hx hy ⊢
  refine ⟨hx.1.add hy.1,?_⟩
  have:level D (x+y) = level D x + level D y:= by
    simp [level,add_div,Finset.sum_add_distrib]
  rw [this,add_mul]
  exact (abs_add_le _ _).trans (add_le_add hx.2 hy.2)
lemma neg_slab (hx:x ∈ slab D c r):-x ∈ slab D c r:= by
  simpa [mem_slab,InBox,level,neg_div] using hx
lemma zero_slab (hD:∀ i,0 < D i) (hc:0 < c) (hr:0 < r) :
    (0:Fin m→ ℤ) ∈ slab D c r:= by
  rw [mem_slab]
  constructor
  · intro i; simpa using (mul_pos hr (hD i)).le
  · simpa [level] using (mul_pos hr hc).le
lemma slab_card_ratio (D:Fin m→ ℝ) (c:ℝ) :
    (slab D c 2).card ≤ 4^m * (slab D c 1).card:= by
  let f:(Fin m→ ℤ)→ Fin m→ Fin 4 :=
    fun x i => ⟨(x i % 4).toNat,by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise (f:= f) (t:= Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  calc
    _ ≤ ∑ _z:Fin m→ Fin 4,(slab D c 1).card:= ?_
    _ = _:= by simp
  refine Finset.sum_le_sum fun z _ => ?_
  let S:= (slab D c 2).filter (fun x => f x = z)
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with hp | ⟨y,hy⟩
  · simp [hp]
  obtain ⟨hy',fy⟩:= Finset.mem_filter.mp hy
  let g (x:Fin m→ ℤ) (i):= (x i - y i) / 4
  have eq (x) (hx:x ∈ S) (i):(x + -y) i = 4 * g x i:= by
    have:= congrArg Fin.val (congrFun ((Finset.mem_filter.mp hx).2.trans fy.symm) i)
    simp only [f] at this
    simp only [Pi.add_apply,Pi.neg_apply,g]
    omega
  apply Finset.card_le_card_of_injOn g
  · intro x hx
    have H:= mem_slab.mp (add_slab (Finset.mem_filter.mp hx).1 (neg_slab hy'))
    apply mem_slab.mpr
    constructor
    · intro i
      have h:= H.1 i
      rw [eq x hx,norm_mul] at h
      norm_num [Int.norm_eq_abs] at h ⊢
      linarith only [h]
    · have e:level D (x + -y) = 4 * level D (g x):= by
        unfold level
        simp_rw [eq x hx,Int.cast_mul,Int.cast_ofNat,mul_div_assoc,Finset.mul_sum]
      have h:= H.2
      rw [e,abs_mul] at h
      norm_num at h
      linarith only [h]
  · intro x hx x' hx' he
    ext i
    have h:= eq x hx i
    rw [he,← eq x' hx'] at h
    exact add_right_cancel h
lemma slab_card_le (hD:∀ i,0 < D i) (c:ℝ)
    {T:ℝ} (hT:∀ i,D i ≤ T) :
    ((slab D c 2).card:ℝ) ≤ (4*T+1)^m:= by
  unfold slab
  refine (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans ?_
  rw [Pi.card_Icc,Nat.cast_prod]
  rw [show (4*T+1)^m = ∏ _i:Fin m,(4*T+1) by simp]
  apply Finset.prod_le_prod (by intros; positivity)
  intro i _
  rw [Pi.neg_apply]
  let b:= ⌊2 * D i⌋
  have h:0 ≤ b:= Int.floor_nonneg.mpr (mul_pos (by norm_num) (hD i)).le
  have e:= Int.card_Icc_of_le (-b) b (by omega)
  rify at e
  change ((Finset.Icc (-b) b).card:ℝ) ≤ _
  have:(b:ℝ) ≤ 2 * D i:= Int.floor_le _
  linarith [hT i]
section siegel
noncomputable local instance {m n:Type*} [Fintype m] [Fintype n]:SeminormedAddCommGroup (Matrix m n ℤ):= Matrix.seminormedAddCommGroup
private lemma short_kernel {I J:Type} [Fintype I] [Fintype J] (A:Matrix I J ℤ)
    {H R:ℝ} (hH:0 ≤ H) (hR:0 ≤ R)
    (hlt:Fintype.card I < Fintype.card J)
    (hratio:(Fintype.card I:ℝ) ≤ R * (Fintype.card J - Fintype.card I:ℝ))
    (hsize:(Fintype.card J:ℝ) ≤ exp H)
    (hA:∀ i j,‖A i j‖ ≤ exp H) :
    ∃ t:J→ ℤ,t ≠ 0 ∧ A.mulVec t = 0 ∧ ∀ j,‖t j‖ ≤ exp (2*H*R):= by
  by_cases hI:0 < Fintype.card I
  · obtain ⟨t,hne,ht,hb⟩:= Int.Matrix.exists_ne_zero_int_vec_norm_le A hlt hI
    refine ⟨t,hne,ht,(pi_norm_le_iff_of_nonneg (by positivity)).mp (hb.trans ?_)⟩
    have ha:max 1 ‖A‖ ≤ exp H :=
      max_le (Real.one_le_exp hH) ((Matrix.norm_le_iff (by positivity)).mpr hA)
    have d:0 < (Fintype.card J - Fintype.card I:ℝ) :=
      sub_pos.mpr (by exact_mod_cast hlt)
    rw [Real.exp_mul,two_mul,Real.exp_add]
    refine (Real.rpow_le_rpow (by positivity) (mul_le_mul hsize ha
      (by positivity) (by positivity)) (div_nonneg (by positivity) d.le)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp hH) (Real.one_le_exp hH)) ((div_le_iff₀ d).mpr hratio)
  · have:IsEmpty I:= Fintype.card_eq_zero_iff.mp (by omega)
    have:Nonempty J:= Fintype.card_pos_iff.mp (by omega)
    exact ⟨1,one_ne_zero,Subsingleton.elim ..,by simp [Real.one_le_exp_iff]; positivity⟩
end siegel
private lemma diagonal {I:Type} [Fintype I] {t:I→ ℤ} (ht:t ≠ 0)
    {ε:ℝ} (hε:0 < ε) (hcard:(Fintype.card I:ℝ) * ε < 1)
    (a:I→ I→ ℤ) (ha:∀ i,a i i ≠ 0)
    (hoff:∀ i j,i ≠ j→ ‖a i j‖ ≤ ε * ‖a i i‖) :
    ∃ i,∑ j,a i j * t j ≠ 0:= by
  classical
  obtain ⟨z,hz⟩:= Function.ne_iff.mp ht
  obtain ⟨i,hi,hm⟩:= Finset.exists_max_image Finset.univ (fun j => ‖t j‖)
    ⟨z,Finset.mem_univ _⟩
  have hj:0 < ‖t i‖:= (norm_pos_iff.mpr hz).trans_le (hm z (Finset.mem_univ _))
  refine ⟨i,fun hh => ?_⟩
  rw [← Finset.sum_erase_add _ _ hi,add_eq_zero_iff_neg_eq] at hh
  have h:= calc
    ‖a i i * t i‖ = ‖∑ j ∈ Finset.univ.erase i,a i j * t j‖:= by rw [← hh,norm_neg]
    _ ≤ ∑ _j ∈ Finset.univ.erase i,ε * ‖a i i‖ * ‖t i‖:= by
      apply norm_sum_le_of_le
      intro j hj'
      obtain ⟨hne,hj''⟩:= Finset.mem_erase.mp hj'
      rw [norm_mul]
      exact mul_le_mul (hoff i j hne.symm) (hm j hj'') (by positivity) (by positivity)
    _ ≤ ∑ _j:I,ε * ‖a i i‖ * ‖t i‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ..)
        (by intros; positivity)
    _ < ‖a i i * t i‖:= by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,norm_mul,
        ← mul_assoc,← mul_assoc,mul_assoc _ ‖a i i‖]
      exact mul_lt_of_lt_one_left (mul_pos (norm_pos_iff.mpr (ha i)) hj) hcard
  exact lt_irrefl _ h
public def Detects (D:Fin m→ ℝ) (c δ M:ℝ) (f:(Fin m→ ℤ)→ ℤ):Prop :=
  f 0 ≠ 0 ∧
    (∀ i,Degree f (Pi.single i 1) (δ * D i)) ∧
    (∀ x,InBox D 1 x→ ‖f x‖ ≤ exp M) ∧
    ∀ x ∈ slab D c 1,x ≠ 0→ f x = 0
private lemma finish {δ M:ℝ} {f:(Fin m→ ℤ)→ ℤ}
    (hne:∃ x ∈ slab D c 2,f x ≠ 0)
    (hcore:∀ x ∈ slab D c 2,f x ≠ 0→ x ∈ slab D c 1)
    (hdeg:∀ i,Degree f (Pi.single i 1) (δ/2 * D i))
    (hb:∀ x,InBox D 2 x→ ‖f x‖ ≤ exp M) :
    ∃ g,Detects D c δ (M+M) g:= by
  let support:= (slab D c 2).filter (fun x => f x ≠ 0)
  have hs:support.Nonempty:= by
    obtain ⟨x,hx⟩:= hne
    exact ⟨x,Finset.mem_filter.mpr hx⟩
  obtain ⟨u,hu,hu'⟩:= Finset.exists_min_image support toLex hs
  obtain ⟨v,hv,hv'⟩:= Finset.exists_max_image support toLex hs
  obtain ⟨hu,hfu⟩:= Finset.mem_filter.mp hu
  obtain ⟨hv,hfv⟩:= Finset.mem_filter.mp hv
  have hu1:= hcore u hu hfu
  have hv1:= hcore v hv hfv
  refine ⟨fun x => f (x+u) * f (x+v),?_,?_,?_,?_⟩
  · simpa using mul_ne_zero hfu hfv
  · intro i
    rw [show δ * D i = δ/2 * D i + δ/2 * D i by ring]
    exact ((hdeg i).shift u).mul ((hdeg i).shift v)
  · intro x hx
    rw [norm_mul,Real.exp_add]
    exact mul_le_mul (hb _ (by simpa only [one_add_one_eq_two] using hx.add (mem_slab.mp hu1).1))
      (hb _ (by simpa only [one_add_one_eq_two] using hx.add (mem_slab.mp hv1).1))
      (by positivity) (by positivity)
  · intro x hx hx0
    rw [mul_eq_zero]
    by_contra! h
    have h₁:= hu' (x+u) (Finset.mem_filter.mpr ⟨by simpa only [one_add_one_eq_two] using add_slab hx hu1,h.1⟩)
    have h₂:= hv' (x+v) (Finset.mem_filter.mpr ⟨by simpa only [one_add_one_eq_two] using add_slab hx hv1,h.2⟩)
    rw [toLex_add,le_add_iff_nonneg_left] at h₁
    rw [toLex_add,add_le_iff_nonpos_left] at h₂
    exact hx0 (toLex.injective (h₂.antisymm h₁))
theorem exactify {δ H ε:ℝ} {p:(Fin m→ ℤ)→ ℤ}
    (hD:∀ i,0 < D i) (hc:0 < c) (hH:0 ≤ H) (hε:0 < ε)
    (hsize:((slab D c 2).card:ℝ) ≤ exp H)
    (hsmall:((slab D c 2).card:ℝ) * ε < 1)
    (hne:p 0 ≠ 0)
    (hdeg:∀ i,Degree p (Pi.single i 1) (δ/2 * D i))
    (hb:∀ x,InBox D 4 x→ ‖p x‖ ≤ exp H)
    (hoff:∀ x ∈ slab D c 4,x ≠ 0→ ‖p x‖ ≤ ε * ‖p 0‖) :
    ∃ f,Detects D c δ ((4+4*4^m)*H) f:= by
  let S:= slab D c 2
  let T:= slab D c 1
  have ht0:0 ∈ T:= zero_slab hD hc (by norm_num)
  have hst:T ⊆ S:= by
    intro x hx
    simpa only [add_zero,one_add_one_eq_two] using add_slab hx ht0
  let U:= S \ T
  have card:Fintype.card U + T.card = Fintype.card S:= by
    simp only [U,Fintype.card_coe]
    rw [Finset.card_sdiff_of_subset hst,Nat.sub_add_cancel (Finset.card_le_card hst)]
  have lt:Fintype.card U < Fintype.card S:= by
    have:0 < T.card:= Finset.card_pos.mpr ⟨_,ht0⟩
    omega
  have ratio:(Fintype.card U:ℝ) ≤ 4^m * (Fintype.card S - Fintype.card U:ℝ):= by
    have e:(Fintype.card S - Fintype.card U:ℝ) = T.card:= by
      rify at card
      linarith only [card]
    rw [e]
    exact_mod_cast lt.le.trans (by rw [Fintype.card_coe]; exact slab_card_ratio D c)
  have size:(Fintype.card S:ℝ) ≤ exp H:= by rwa [Fintype.card_coe]
  let shift (y:S) (x:Fin m→ ℤ):= p (x + -y.val)
  have sub {x y} (hx:x ∈ S) (hy:y ∈ S):x + -y ∈ slab D c 4:= by
    simpa only [show (2:ℝ)+2=4 by norm_num] using add_slab hx (neg_slab hy)
  obtain ⟨t,ht,ht0',htb⟩:= short_kernel
    (Matrix.of fun x:U => fun y:S => shift y x.val)
    hH (by positivity) lt ratio size
    (fun x y => hb _ (mem_slab.mp (sub (Finset.mem_sdiff.mp x.property).1 y.property)).1)
  let f:= ∑ y:S,t y • shift y
  have hf (x):f x = ∑ y:S,shift y x * t y:= by
    simp [f,mul_comm]
  rw [show (4+4*4^m)*H = (2*H+2*H*4^m) + (2*H+2*H*4^m) by ring]
  apply finish (f:= f)
  · obtain ⟨i,hi⟩:= diagonal ht hε (by rwa [Fintype.card_coe]) (fun i j => shift j i.val)
      (by intro i; simpa [shift]) (by
        intro i j hij
        have ne:i.val + -j.val ≠ 0:= fun e =>
          hij (Subtype.ext (sub_eq_zero.mp e))
        simpa [shift] using hoff _ (sub i.property j.property) ne)
    exact ⟨i.val,i.property,by rwa [hf]⟩
  · intro x hx hn
    by_contra h
    rw [hf] at hn
    exact hn (congrFun ht0' ⟨x,Finset.mem_sdiff.mpr ⟨hx,h⟩⟩)
  · intro i
    exact Degree.sum _ _ fun y _ => ((hdeg i).shift _).smul _
  · intro x hx
    rw [hf]
    calc
      _ ≤ ∑ _y:S,exp H * exp (2*H*4^m):= by
        apply norm_sum_le_of_le
        intro y _
        have hy:= (mem_slab.mp (neg_slab y.property)).1
        rw [norm_mul]
        exact mul_le_mul (hb _ (by
          simpa only [show (2:ℝ)+2=4 by norm_num] using hx.add hy))
          (htb _) (by positivity) (by positivity)
      _ ≤ exp H * (exp H * exp (2*H*4^m)):= by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right size (by positivity)
      _ = _:= by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
lemma Detects.mono {δ δ' M M':ℝ} {f:(Fin m→ ℤ)→ ℤ}
    (hf:Detects D c δ M f) (hD:∀ i,0 < D i)
    (hδ:δ ≤ δ') (hM:M ≤ M'):Detects D c δ' M' f :=
  ⟨hf.1,fun i => (hf.2.1 i).mono (mul_le_mul_of_nonneg_right hδ (hD i).le),
    fun x hx => (hf.2.2.1 x hx).trans (Real.exp_le_exp.mpr hM),hf.2.2.2⟩
private lemma combine {δ e β γ:ℝ} (he:0 < e)
    (hβ:0 < β) (hγ:0 < γ) (D:Fin (m+1)→ ℝ)
    (hD:∀ i,0 < D i) (hmax:∀ i,D i ≤ D 0)
    (hcard:(4*D 0+1)^(m+1) < exp (e * D 0))
    {q:(Fin m→ ℤ)→ ℤ}
    (hq:Detects (fun i => 4 * D i.succ) β (δ/8) (e * D 0) q)
    {p:ℤ→ ℤ}
    (hp0:p 0 ≠ 0) (hpdeg:Degree p 1 (δ/8 * (4*D 0)))
    (hpb:∀ z,‖z‖ ≤ 4*D 0→ ‖p z‖ ≤ exp (28*(4*D 0)))
    (hpkill:∀ z,‖z‖ ≤ γ*(4*D 0)→ z ≠ 0→ p z = 0)
    (hpdecay:∀ z,‖z‖ ≤ 4*D 0→ β/2 * (4*D 0) ≤ ‖z‖ →
      ‖p z‖ ≤ ‖p 0‖ * exp (-e*(4*D 0))) :
    ∃ f,Detects D (min γ (β/2)) δ ((4+4*4^(m+1)) * ((112+e)*D 0)) f:= by
  let tail (x:Fin (m+1)→ ℤ) (i:Fin m):= x i.succ
  let c:= min γ (β/2)
  have hc:0 < c:= by positivity
  have hD0:= hD 0
  have htb (x) (hx:InBox D 4 x) :
      InBox (fun i => 4 * D i.succ) 1 (tail x):= by
    intro i
    simpa using hx i.succ
  have hsmall:= (slab_card_le hD c hmax).trans_lt hcard
  refine exactify (p:= fun x => p (x 0) * q (tail x)) (ε:= exp (-(e * D 0)))
    hD hc (by positivity) (by positivity)
    (hsmall.le.trans (Real.exp_le_exp.mpr (by linarith only [hD0])))
    ?_ (mul_ne_zero hp0 hq.1) ?_ ?_ ?_
  · rwa [Real.exp_neg,← div_eq_mul_inv,div_lt_one (by positivity)]
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [show δ/2 * D 0 = δ/8 * (4 * D 0) + 0 by ring]
      refine (hpdeg.comp (fun x:Fin (m+1)→ ℤ => x 0) (Pi.single 0 1) (by simp)).mul
        (Degree.invariant _ _ ?_)
      intro x
      congr 1
      ext i
      simp [tail]
    · rw [show δ/2 * D j.succ = 0 + δ/8 * (4 * D j.succ) by ring]
      refine (Degree.invariant _ _ ?_).mul ((hq.2.1 j).comp tail _ ?_)
      · intro x
        simp
      · intro x
        ext i
        simp [tail,Pi.single_apply]
  · intro x hx
    rw [norm_mul]
    refine (mul_le_mul (hpb _ (hx 0)) (hq.2.2.1 _ (htb x hx))
      (by positivity) (by positivity)).trans ?_
    rw [← Real.exp_add]
    exact le_of_eq (by congr 1; ring)
  · intro x hx hx0
    obtain ⟨hxbox,hxl⟩:= mem_slab.mp hx
    rw [norm_mul,Pi.zero_apply,show tail 0 = 0 from rfl,norm_mul]
    by_cases hfar:β/2 * (4*D 0) ≤ ‖x 0‖
    · refine (mul_le_mul (hpdecay _ (hxbox 0) hfar) (hq.2.2.1 _ (htb x hxbox))
        (by positivity) (by positivity)).trans ?_
      rw [mul_assoc,← Real.exp_add,mul_comm ‖p 0‖]
      apply mul_le_mul
      · apply Real.exp_le_exp.mpr
        linarith only [mul_pos he hD0]
      · apply le_mul_of_one_le_right (norm_nonneg _)
        rw [Int.norm_eq_abs]
        exact_mod_cast (show (1:ℤ) ≤ |q 0| by have:= abs_pos.mpr hq.1; omega)
      · positivity
      · positivity
    · have leq:level D x = (x 0:ℝ) / D 0 +
          4 * level (fun i => 4 * D i.succ) (tail x):= by
        unfold level tail
        rw [Fin.sum_univ_succ,Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      rw [leq] at hxl
      by_cases ht0:tail x = 0
      · have hx00:x 0 ≠ 0:= by
          intro he'
          apply hx0
          ext i
          exact Fin.cases he' (fun j => congrFun ht0 j) i
        have hz:‖x 0‖ ≤ γ * (4*D 0):= by
          rw [ht0,show level _ 0 = 0 by simp [level],mul_zero,add_zero,
            abs_div,abs_of_pos hD0,div_le_iff₀ hD0] at hxl
          rw [Int.norm_eq_abs]
          exact hxl.trans (by
            rw [← mul_assoc γ,mul_comm γ]
            gcongr
            exact min_le_left ..)
        rw [hpkill _ hz hx00,norm_zero,zero_mul]
        positivity
      · have zle:|(x 0:ℝ) / D 0| ≤ β/2*4:= by
          rw [abs_div,abs_of_pos hD0,div_le_iff₀ hD0,mul_assoc,← Int.norm_eq_abs]
          exact (lt_of_not_ge hfar).le
        rw [abs_le] at zle hxl
        have hmem:tail x ∈ slab (fun i => 4 * D i.succ) β 1:= by
          refine mem_slab.mpr ⟨htb x hxbox,abs_le.mpr ?_⟩
          have:c ≤ β/2:= min_le_right _ _
          constructor <;> linarith only [this,hxl,zle]
        rw [hq.2.2.2 _ hmem ht0,norm_zero,mul_zero]
        positivity
open Filter in
lemma eventually_poly_lt_exp (m:ℕ) {e:ℝ} (he:0 < e) :
    ∀ᶠ x:ℝ in atTop,(4*x+1)^m < exp (e*x):= by
  have t:Tendsto (fun x => (5*x)^m * exp (-(e*x))) atTop (nhds 0):= by
    have h:= ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
      (tendsto_id.const_mul_atTop he)).const_mul ((5/e)^m)
    rw [mul_zero] at h
    refine h.congr (fun x => ?_)
    change (5/e)^m * ((e*x)^m * _) = _
    rw [← mul_assoc,← mul_pow,← mul_assoc (5/e),div_mul_cancel₀ _ he.ne']
    rfl
  filter_upwards [t.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop 1] with x hx hx1
  change (5*x)^m * _ < 1 at hx
  rw [Real.exp_neg,← div_eq_mul_inv,div_lt_one (by positivity)] at hx
  exact lt_of_le_of_lt (pow_le_pow_left₀ (by linarith) (by linarith) _) hx
theorem detector (m:ℕ) {δ:ℝ} (hδ:0 < δ) (hδ1:δ ≤ 1) :
    ∃ c > (0:ℝ),∃ C > (0:ℝ),∃ B ≥ (1:ℝ),
      ∀ (D:Fin m→ ℝ) (T:ℝ),0 ≤ T→ (∀ i,B ≤ D i) →
        (∀ i j,i < j→ B * D j ≤ D i)→ (∀ i,D i ≤ T) →
        ∃ f,Detects D c δ (C*T) f:= by
  induction m generalizing δ with
  | zero =>
    refine ⟨1,zero_lt_one,1,zero_lt_one,1,le_rfl,?_⟩
    intro D T hT _ _ _
    exact ⟨fun _ => 1,one_ne_zero,fun i => Fin.elim0 i,
      fun _ _ => by simpa using Real.one_le_exp hT,
      fun x _ hx => (hx (Subsingleton.elim ..)).elim⟩
  | succ m ih =>
    have hδ':0 < δ/8:= by positivity
    have hδ1':δ/8 ≤ 1:= by linarith
    obtain ⟨β,hβ,C,hC,B,hB,ih⟩:= ih hδ' hδ1'
    obtain ⟨γ,hγ,e,he,B₁,hpeak⟩:= peak (half_pos hβ) hδ' hδ1'
    obtain ⟨B₂,hcard⟩:= Filter.eventually_atTop.1 (eventually_poly_lt_exp (m+1) he)
    let L:= max (max B B₁) (max B₂ (4*C/e))
    have hLB:B ≤ L:= le_max_of_le_left (le_max_left ..)
    have hLB₁:B₁ ≤ L:= le_max_of_le_left (le_max_right ..)
    have hLB₂:B₂ ≤ L:= le_max_of_le_right (le_max_left ..)
    have hLC:4*C/e ≤ L:= le_max_of_le_right (le_max_right ..)
    have hL:= hB.trans hLB
    refine ⟨min γ (β/2),by positivity,
      (4+4*4^(m+1))*(112+e),by positivity,L,hL,?_⟩
    intro D T _ hD hr hDT
    have hp (i):0 < D i:= zero_lt_one.trans_le (hL.trans (hD i))
    have hp₀:= hp 0
    have hmax (i):D i ≤ D 0:= by
      rcases (Fin.zero_le i).eq_or_lt with h|h
      · rw [← h]
      · exact (le_mul_of_one_le_left (hp i).le hL).trans (hr _ _ h)
    let tailD (i:Fin m):= 4 * D i.succ
    have hqr (i j:Fin m) (h:i < j):B * tailD j ≤ tailD i:= by
      have r:= (mul_le_mul_of_nonneg_right hLB (hp j.succ).le).trans
        (hr i.succ j.succ (by simpa))
      unfold tailD
      linarith only [r]
    have hqt (i:Fin m):tailD i ≤ e * D 0 / C:= by
      have r:= (mul_le_mul_of_nonneg_right hLC (hp i.succ).le).trans
        (hr _ _ i.succ_pos)
      rw [div_mul_eq_mul_div,div_le_iff₀ he] at r
      unfold tailD
      rw [le_div_iff₀ hC]
      linarith only [r]
    obtain ⟨q,hq⟩:= ih tailD (e * D 0 / C) (by positivity)
      (fun i => by unfold tailD; linarith only [hLB,hD i.succ,hp i.succ]) hqr hqt
    rw [mul_div_cancel₀ _ hC.ne'] at hq
    obtain ⟨p,hp0,hpdeg,hpb,hpk,hpd⟩ :=
      hpeak (4*D 0) (by linarith only [hp₀,hD 0,hLB₁])
    obtain ⟨f,hf⟩:= combine he hβ hγ D hp hmax
      (hcard _ (hLB₂.trans (hD 0))) hq hp0 hpdeg hpb hpk hpd
    exact ⟨f,hf.mono hp le_rfl (by rw [← mul_assoc]; gcongr; exact hDT 0)⟩
end OAT.CurvePeriods.Slab
end
end
end

-- CurvePeriods.Jets.RestrictedOperator
section
section
noncomputable section
namespace OAT.CurvePeriods.Jets
open MvPolynomial fwdDiff
open scoped Classical
variable {n Λ K:Type} {m:ℕ}
public structure Slice (n Λ:Type) where
  lane:n ↪ Λ
  y:n
  z:n
  ne:y ≠ z
namespace Slice
variable (S:Slice n Λ)
section algebra
variable [Field K]
public def tail (d:((Λ × Fin m →₀ ℕ))):((Λ × Fin m →₀ ℕ)) :=
  d.filter (fun s => s.1 ≠ S.lane S.z ∧ s.1 ≠ S.lane S.y)
public def last (d:((Λ × Fin m →₀ ℕ))):((Fin m→ ℤ)) :=
  fun i => d (S.lane S.z,i)
lemma eq_of_tail_last [Fintype n] {d e:((Λ × Fin m →₀ ℕ))}
    (hsum:∀ i,∑ j:n,d (S.lane j,i) = ∑ j:n,e (S.lane j,i))
    (ht:S.tail d = S.tail e) (hz:S.last d = S.last e) :
    d = e:= by
  ext ⟨l,i⟩
  have eq (a:Λ) (ha:a ≠ S.lane S.y):d (a,i) = e (a,i):= by
    by_cases h:a = S.lane S.z
    · subst a
      simpa [last] using congrFun hz i
    · simpa [tail,Finsupp.filter_apply,h,ha] using DFunLike.congr_fun ht (a,i)
  by_cases h:l = S.lane S.y
  · subst l
    specialize hsum i
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ S.y),
      ← Finset.sum_erase_add Finset.univ (fun j => e (S.lane j,i)) (Finset.mem_univ S.y)]
      at hsum
    rw [Finset.sum_congr rfl (fun j hj => eq (S.lane j)
      (S.lane.injective.ne (Finset.mem_erase.mp hj).1))] at hsum
    exact add_left_cancel hsum
  · exact eq _ h
public def diagFun (q:((Fin m→ ℤ))→ ℤ) (p:(MvPolynomial (Λ × Fin m) K)):(MvPolynomial (Λ × Fin m) K) :=
  ∑ d ∈ p.support,monomial d (coeff d p * (q (S.last d):K))
lemma coeff_diagFun (q:((Fin m→ ℤ))→ ℤ) (p:(MvPolynomial (Λ × Fin m) K)) (d:((Λ × Fin m →₀ ℕ))) :
    coeff d (S.diagFun q p) = coeff d p * (q (S.last d):K):= by
  simp [diagFun,coeff_sum,coeff_monomial]
  exact Or.inl
public def diag (q:((Fin m→ ℤ))→ ℤ):(MvPolynomial (Λ × Fin m) K) →ₗ[K] (MvPolynomial (Λ × Fin m) K) where
  toFun:= S.diagFun q
  map_add':= by intros; ext; simp [coeff_diagFun,coeff_add_apply,add_mul]
  map_smul':= by intros; ext; simp [coeff_diagFun,mul_assoc]
lemma coeff_diag (q:((Fin m→ ℤ))→ ℤ) (p:(MvPolynomial (Λ × Fin m) K)) (d:((Λ × Fin m →₀ ℕ))) :
    coeff d (S.diag q p) = coeff d p * (q (S.last d):K) :=
  coeff_diagFun ..
lemma support_diag (q:((Fin m→ ℤ))→ ℤ) (p:(MvPolynomial (Λ × Fin m) K)) :
    (S.diag q p).support ⊆ p.support:= by
  intro d hd
  rw [mem_support_iff] at hd
  change coeff d (S.diag q p) ≠ 0 at hd
  rw [coeff_diag] at hd
  exact mem_support_iff.mpr (left_ne_zero_of_mul hd)
lemma diag_X_mul (q:((Fin m→ ℤ))→ ℤ) (p:(MvPolynomial (Λ × Fin m) K)) (j:n) (i:Fin m) :
    S.diag q (X (S.lane j,i) * p) =
      X (S.lane j,i) * S.diag q p +
        (if j = S.z then X (S.lane j,i) * S.diag (Δ_[Pi.single i 1] q) p else 0):= by
  ext d
  change coeff d (S.diag q (X (S.lane j,i) * p)) =
    coeff d (X (S.lane j,i) * S.diag q p +
      (if j = S.z then X (S.lane j,i) * S.diag (Δ_[Pi.single i 1] q) p else 0))
  by_cases h:(S.lane j,i) ∈ d.support
  · obtain ⟨d,rfl⟩:∃ e:((Λ × Fin m →₀ ℕ)),d = Finsupp.single (S.lane j,i) 1 + e :=
      exists_add_of_le (Finsupp.single_le_iff.mpr
        (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h)))
    have hx (f:(MvPolynomial (Λ × Fin m) K)) :
        coeff (Finsupp.single (S.lane j,i) 1 + d) (X (S.lane j,i) * f) = coeff d f :=
      coeff_X_mul d _ f
    rw [coeff_diag,hx,coeff_add_apply,hx,coeff_diag]
    by_cases hj:j = S.z
    · rw [if_pos hj,hx,coeff_diag]
      have e:S.last (Finsupp.single (S.lane j,i) 1 + d) = S.last d + Pi.single i 1:= by
        ext k
        by_cases hk:i = k
        · simp [last,hj,hk,add_comm]
        · simp [last,Ne.symm hk]
      rw [e,fwdDiff,Int.cast_sub]
      ring
    · have e:S.last (Finsupp.single (S.lane j,i) 1 + d) = S.last d:= by
        ext k
        simp [last,hj]
      rw [if_neg hj,coeff_zero_apply,add_zero,e]
  · split <;> simp only [coeff_diag,coeff_X_mul_apply,h,ite_false,zero_mul,
      coeff_add_apply,add_zero]
variable [Fintype n]
public def form (i:Fin m) (a:n→ K):(MvPolynomial (Λ × Fin m) K) :=
  ∑ j,a j • X (S.lane j,i)
lemma diag_form_mul (q:((Fin m→ ℤ))→ ℤ) (p:(MvPolynomial (Λ × Fin m) K)) (i:Fin m) (a:n→ K) :
    S.diag q (S.form i a * p) =
      S.form i a * S.diag q p +
      a S.z • X (S.lane S.z,i) * S.diag (Δ_[Pi.single i 1] q) p:= by
  simp [form,Finset.sum_mul,diag_X_mul,smul_add,smul_ite,
    Finset.sum_add_distrib]
public def slope (a:n→ K):K:= -(a S.y / a S.z)
public def liftZ (i:Fin m) (a:n→ K):(MvPolynomial (Λ × Fin m) K) :=
  ∑ j ∈ Finset.univ.erase S.z,
    (-(a j / a S.z)) • if j = S.y then 1 else X (S.lane j,i)
lemma liftZ_constantCoeff (i:Fin m) (a:n→ K) :
    constantCoeff (S.liftZ i a) = S.slope a:= by
  simp [liftZ,smul_eq_C_mul,slope,apply_ite constantCoeff,Ne.symm S.ne]
public def subst (a:Fin m→ n→ K) (x:Λ × Fin m):(MvPolynomial (Λ × Fin m) K) :=
  if x.1 = S.lane S.z then S.liftZ x.2 (a x.2)
  else if x.1 = S.lane S.y then 1 else X x
public def restrict (a:Fin m→ n→ K):(MvPolynomial (Λ × Fin m) K) →ₐ[K] (MvPolynomial (Λ × Fin m) K) :=
  bind₁ (S.subst a)
lemma restrict_form (a:Fin m→ n→ K) (i:Fin m) (ha:a i S.z ≠ 0) :
    S.restrict a (S.form i (a i)) = 0:= by
  unfold restrict form
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ S.z)]
  simp only [map_add,map_sum,map_smul,bind₁_X_right,subst,S.lane.injective.eq_iff,
    ite_true,liftZ,Finset.smul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [if_neg (Finset.mem_erase.mp hj).1,smul_smul,mul_neg,mul_div_cancel₀ _ ha,neg_smul,
    add_neg_cancel]
public def op (a:Fin m→ n→ K) (q:((Fin m→ ℤ))→ ℤ):(MvPolynomial (Λ × Fin m) K) →ₗ[K] (MvPolynomial (Λ × Fin m) K) :=
  (S.restrict a).toLinearMap.comp (S.diag q)
lemma op_kills (a:Fin m→ n→ K) (q:((Fin m→ ℤ))→ ℤ) (p:(MvPolynomial (Λ × Fin m) K))
    (i:Fin m) (ha:a i S.z ≠ 0)
    (d:ℕ) (hd:(Δ_[Pi.single i 1])^[d] q = 0)
    (hp:S.form i (a i) ^ d ∣ p) :
    S.op a q p = 0:= by
  change S.restrict a (S.diag q p) = 0
  induction d generalizing q p with
  | zero =>
    change q = 0 at hd
    have eq:S.diag q p = 0:= by ext; simp [hd,coeff_diag]
    rw [eq,map_zero]
  | succ d ih =>
    obtain ⟨f,rfl⟩:= hp
    rw [pow_succ',mul_assoc,diag_form_mul,map_add,map_mul,restrict_form _ _ _ ha,
      zero_mul,zero_add,map_mul,ih _ _ hd (dvd_mul_right _ _),mul_zero]
variable [Fintype Λ]
lemma restrict_monomial (a:Fin m→ n→ K) (d:((Λ × Fin m →₀ ℕ))) (c:K) :
    S.restrict a (monomial d c) =
      monomial (S.tail d) c * ∏ i,S.liftZ i (a i) ^ d (S.lane S.z,i):= by
  rw [restrict,bind₁_monomial,← Finsupp.prod,Finsupp.prod_fintype _ _ (by simp),
    monomial_eq,Finsupp.prod_fintype _ _ (by simp),mul_assoc,
    Fintype.prod_prod_type_right,Fintype.prod_prod_type_right,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (S.lane S.z))]
  apply congrArg₂ (· * ·)
  · symm
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (S.lane S.z))]
    have hz:S.tail d (S.lane S.z,i) = 0:= by simp [tail]
    rw [hz,pow_zero,mul_one]
    refine Finset.prod_congr rfl fun l hl => ?_
    by_cases h:l = S.lane S.y <;>
      simp only [tail,Finsupp.filter_apply,Ne,(Finset.mem_erase.mp hl).1,subst] <;>
      simp [h]
  · simp [subst]
lemma coeff_op_minimal (a:Fin m→ n→ K) (q:((Fin m→ ℤ))→ ℤ) (p:(MvPolynomial (Λ × Fin m) K)) (t:((Λ × Fin m →₀ ℕ)))
    (hmin:∀ d ∈ p.support,S.tail d ≤ t→ S.tail d = t) :
    coeff t (S.op a q p) =
      ∑ d ∈ p.support.filter (fun d => S.tail d = t),
        (coeff d p * (q (S.last d):K)) * ∏ i,S.slope (a i) ^ d (S.lane S.z,i):= by
  change coeff t (S.restrict a (S.diagFun q p)) = _
  rw [diagFun,map_sum,coeff_sum_apply,Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [restrict_monomial]
  have coeffMul (s:((Λ × Fin m →₀ ℕ))) (r:K) (f:(MvPolynomial (Λ × Fin m) K)) :
      coeff t (monomial s r * f) = if s ≤ t then r * coeff (t - s) f else 0 :=
    coeff_monomial_mul' t s r f
  rw [coeffMul]
  by_cases h:S.tail d ≤ t
  · have hc (f:(MvPolynomial (Λ × Fin m) K)):constantCoeff f = coeff 0 f:= congrFun constantCoeff_eq f
    rw [if_pos h,if_pos (hmin d hd h),hmin d hd h,tsub_self,← hc,map_prod]
    simp_rw [map_pow,liftZ_constantCoeff]
  · rw [if_neg h,if_neg (ne_of_not_ge h).symm]
end algebra
open Real (exp)
lemma last_sub_inBox {D:Fin m→ ℝ} (hD:∀ i,0 < D i) {d e:((Λ × Fin m →₀ ℕ))}
    (hd:Slab.level D (S.last d) ≤ 1) (he:Slab.level D (S.last e) ≤ 1) :
    Slab.InBox D 1 (S.last d - S.last e):= by
  have pos (b:((Λ × Fin m →₀ ℕ))) (i):(0:ℝ) ≤ S.last b i:= by simp [last]
  have le (b:((Λ × Fin m →₀ ℕ))) (h:Slab.level D (S.last b) ≤ 1) (i) :
      (S.last b i:ℝ) ≤ 1 * D i:= by
    rw [← div_le_iff₀ (hD i)]
    exact (Finset.single_le_sum (f:= fun j => (S.last b j:ℝ) / D j)
      (fun j _ => div_nonneg (pos b j) (hD j).le) (Finset.mem_univ i)).trans h
  intro i
  rw [Int.norm_eq_abs,Pi.sub_apply,Int.cast_sub,abs_le]
  constructor <;> linarith only [le d hd i,le e he i,pos d i,pos e i]
variable [NormedField K]
lemma norm_intCast_le (z:ℤ):‖(z:K)‖ ≤ ‖z‖:= by
  simpa using norm_zsmul_le z (1:K)
public def IntegerBound (K:Type) [NormedField K] :=
  ∀ z:ℤ,z ≠ 0→ 1 ≤ ‖(z:K)‖ * ‖z‖
lemma IntegerBound.exp_le_norm (h:IntegerBound K) {z:ℤ} (hz:z ≠ 0)
    {A:ℝ} (hb:‖z‖ ≤ exp A):exp (-A) ≤ ‖(z:K)‖:= by
  rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  exact (h z hz).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
private lemma sum_large {ι:Type} (s:Finset ι) (f:ι→ K) {x:ι} (hx:x ∈ s)
    {A L:ℝ} (hA:1 ≤ A) (hcard:(s.card:ℝ) ≤ exp A)
    (hmain:exp (-2*A + L) ≤ ‖f x‖)
    (hoff:∀ y ∈ s,y ≠ x→ ‖f y‖ ≤ exp (-4*A + L)) :
    exp (-3*A + L) ≤ ‖∑ y ∈ s,f y‖:= by
  have hrest:‖∑ y ∈ s.erase x,f y‖ ≤ exp (-3*A + L):= by
    refine (norm_sum_le_of_le _ (fun y hy =>
      hoff y (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,show -3*A + L = A + (-4*A + L) by ring,
      Real.exp_add A]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card
      (Finset.erase_subset ..))).trans hcard) (by positivity)
  have hbig:2 * exp (-3*A + L) ≤ ‖f x‖:= by
    refine le_trans ?_ hmain
    rw [show -2*A + L = A + (-3*A + L) by ring,Real.exp_add A]
    gcongr
    linarith only [hA,Real.add_one_le_exp A]
  have h:= norm_sub_le (∑ y ∈ s,f y) (∑ y ∈ s.erase x,f y)
  have e:= Finset.sum_erase_add s f hx
  rw [← e,add_sub_cancel_left] at h
  rw [e] at h
  linarith only [hrest,hbig,h]
lemma op_large [Fintype n] [Fintype Λ]
    (hint:IntegerBound K) {D:Fin m→ ℝ} (hD:∀ i,0 < D i)
    {A L c δ:ℝ} (hA:1 ≤ A) (hL:0 ≤ L) (hsep:6*A ≤ L*c)
    {r:((Fin m→ ℤ))→ ℤ} (hr:Slab.Detects D c δ A r)
    (a:Fin m→ n→ K) (hslope:∀ i,‖S.slope (a i)‖ = exp (-L / D i))
    (p:(MvPolynomial (Λ × Fin m) K)) (hne:p ≠ 0)
    (hsum:∀ d ∈ p.support,∀ e ∈ p.support,
      ∀ i,∑ j,d (S.lane j,i) = ∑ j,e (S.lane j,i))
    (hlevel:∀ d ∈ p.support,Slab.level D (S.last d) ≤ 1)
    (hcard:(p.support.card:ℝ) ≤ exp A)
    (hb:∀ d,∃ z:ℤ,coeff d p = z ∧ ‖z‖ ≤ exp A) :
    ∃ q:((Fin m→ ℤ))→ ℤ,(∀ i,Slab.Degree q (Pi.single i 1) (δ * D i)) ∧
      (∀ d:((Λ × Fin m →₀ ℕ)),Slab.level D (S.last d) ≤ 1→ ‖q (S.last d)‖ ≤ exp A) ∧
      ∃ t:((Λ × Fin m →₀ ℕ)),exp (-3*A-L) ≤ ‖coeff t (S.op a q p)‖:= by
  obtain ⟨b,hbmem,hbt⟩:= p.support.exists_minimalFor S.tail
    (support_nonempty.mpr hne)
  let t:= S.tail b
  let s:= p.support.filter (fun d => S.tail d = t)
  let w (d:((Λ × Fin m →₀ ℕ))):= Slab.level D (S.last d)
  obtain ⟨x,hx,hxmin⟩:= Finset.exists_min_image s w
    ⟨b,Finset.mem_filter.mpr ⟨hbmem,rfl⟩⟩
  obtain ⟨hxp,hxt⟩:= Finset.mem_filter.mp hx
  let q (z:((Fin m→ ℤ))):= r (z - S.last x)
  have hqb (d:((Λ × Fin m →₀ ℕ))) (hd:w d ≤ 1):‖q (S.last d)‖ ≤ exp A :=
    hr.2.2.1 _ (S.last_sub_inBox hD hd (hlevel x hxp))
  refine ⟨q,fun i => (hr.2.1 i).shift (-S.last x),hqb,t,?_⟩
  have wt (d:((Λ × Fin m →₀ ℕ))) :
      ‖∏ i,S.slope (a i) ^ d (S.lane S.z,i)‖ = exp (-L * w d):= by
    simp only [norm_prod,norm_pow,hslope,← Real.exp_nat_mul,← Real.exp_sum]
    unfold w last Slab.level
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  rw [S.coeff_op_minimal a q p t (fun _ hd h => h.antisymm (hbt hd h))]
  refine (le_trans ?_ (sum_large s _ hx hA ((Nat.cast_le.mpr
    (Finset.card_filter_le ..)).trans hcard) (L:= -L * w x) ?_ ?_))
  · have h:w x ≤ 1:= hlevel x hxp
    rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left h hL]
  ·
    obtain ⟨z,hz,hzb⟩:= hb x
    rw [norm_mul,wt,norm_mul,hz,Real.exp_add (-2*A),show -2*A = -A + -A by ring,
      Real.exp_add (-A)]
    have hz0:z ≠ 0:= by
      intro e
      rw [e,Int.cast_zero] at hz
      exact mem_support_iff.mp hxp hz
    have hq0:q (S.last x) ≠ 0:= by simpa [q] using hr.1
    gcongr
    · exact hint.exp_le_norm hz0 hzb
    · exact hint.exp_le_norm hq0 (hqb x (hlevel x hxp))
  · intro y hy hyx
    obtain ⟨hyp,hyt⟩:= Finset.mem_filter.mp hy
    have hylevel:= hlevel y hyp
    by_cases hclose:w y - w x ≤ c
    · have hk:q (S.last y) = 0:= by
        apply hr.2.2.2
        · refine Slab.mem_slab.mpr ⟨S.last_sub_inBox hD hylevel (hlevel x hxp),?_⟩
          rw [show Slab.level D (S.last y - S.last x) = w y - w x by
            simp [Slab.level,w,sub_div,Finset.sum_sub_distrib]]
          rwa [abs_of_nonneg (sub_nonneg.mpr (hxmin y hy)),one_mul]
        · exact fun h => hyx (S.eq_of_tail_last (hsum y hyp x hxp)
            (hyt.trans hxt.symm) (sub_eq_zero.mp h))
      rw [hk,Int.cast_zero,mul_zero,zero_mul,norm_zero]
      positivity
    ·
      obtain ⟨z,hz,hzb⟩:= hb y
      rw [norm_mul,wt,norm_mul,hz]
      calc
        _ ≤ exp A * exp A * exp (-L * w y):= by
          gcongr
          · exact (norm_intCast_le z).trans hzb
          · exact (norm_intCast_le _).trans (hqb y hylevel)
        _ ≤ _:= by
          rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
          linarith only [hsep,mul_le_mul_of_nonneg_left (lt_of_not_ge hclose).le hL]
open Real (log)
theorem large_restriction (hint:IntegerBound K) (m:ℕ)
    {u v δ:ℝ} (hu:0 < u) (hv:0 < v) (hδ:0 < δ) :
    ∃ b:ℝ,0 < b ∧ b ≤ 1 ∧ ∃ B ≥ (1:ℝ),
      ∀ (w:Fin m→ ℝ) (G:ℝ),(∀ i,B ≤ w i) →
      (∀ i j,i < j→ B * w i ≤ w j)→ (∀ i,B * w i ≤ G)→ B ≤ G →
      ∀ {n Λ:Type} [Fintype n] [Fintype Λ] (S:Slice n Λ) (a:Fin m→ n→ K),
      (∀ i,exp (-v * w i) ≤ ‖S.slope (a i)‖ ∧ ‖S.slope (a i)‖ ≤ exp (-u * w i)) →
      ∀ p:MvPolynomial (Λ × Fin m) K,p ≠ 0 →
      (∀ d ∈ p.support,∀ e ∈ p.support,
        ∀ i,∑ j,d (S.lane j,i) = ∑ j,e (S.lane j,i)) →
      (∀ d ∈ p.support,∑ i,w i * d (S.lane S.z,i) ≤ G) →
      (p.support.card:ℝ) ≤ exp (b*G) →
      (∀ d,∃ z:ℤ,coeff d p = z ∧ ‖z‖ ≤ exp (b*G)) →
      ∃ q:(Fin m→ ℤ)→ ℤ,
        (∀ i,Slab.Degree q (Pi.single i 1) (δ*G / w i)) ∧
        (∀ d:Λ × Fin m →₀ ℕ,∑ i,w i * d (S.lane S.z,i) ≤ G →
          ‖q (S.last d)‖ ≤ exp (b*G)) ∧
        ∃ t,exp (-(3+v)*G) ≤ ‖coeff t (S.op a q p)‖:= by
  let ρ:= min 1 (δ*u/v)
  have hρ:0 < ρ:= by positivity
  have hρ':ρ*v ≤ δ*u:= (le_div_iff₀ hv).mp (min_le_right ..)
  obtain ⟨c,hc,C,hC,R,hR,hdet⟩:= Slab.detector m hρ (min_le_left ..)
  let b:= min 1 (v*c/6)
  have hb:0 < b:= by positivity
  have hb1:b ≤ 1:= min_le_left ..
  have hb':6*b ≤ v*c:= (le_div_iff₀' (by norm_num)).mp (min_le_right ..)
  let B:= max (max R (R*v/u)) (max (1/b) (C*v/(b*u)))
  have BR:R ≤ B:= le_max_of_le_left (le_max_left ..)
  have BR':R*v ≤ B*u :=
    (div_le_iff₀ hu).mp (le_max_of_le_left (le_max_right ..))
  have Bb:1/b ≤ B:= le_max_of_le_right (le_max_left ..)
  have BC:C*v ≤ B * (b*u) :=
    (div_le_iff₀ (by positivity)).mp (le_max_of_le_right (le_max_right ..))
  have B1:= hR.trans BR
  refine ⟨b,hb,hb1,B,B1,?_⟩
  intro w G hw hr hgw hg n Λ _ _ S a hs p hp hsum hd hcard hcoeff
  have wp (i):0 < w i:= zero_lt_one.trans_le (B1.trans (hw i))
  have gp:0 < G:= zero_lt_one.trans_le (B1.trans hg)
  have hA:1 ≤ b*G:= (div_le_iff₀' hb).mp (Bb.trans hg)
  let s (i:Fin m):= -log ‖S.slope (a i)‖
  have es (i):‖S.slope (a i)‖ = exp (- s i):= by
    rw [show - s i = log ‖S.slope (a i)‖ from neg_neg _,
      Real.exp_log ((Real.exp_pos _).trans_le (hs i).1)]
  have slo (i):u*w i ≤ s i:= by
    have:= (hs i).2
    rwa [es i,Real.exp_le_exp,neg_mul,neg_le_neg_iff] at this
  have shi (i):s i ≤ v*w i:= by
    have:= (hs i).1
    rwa [es i,Real.exp_le_exp,neg_mul,neg_le_neg_iff] at this
  have sp (i):0 < s i:= (mul_pos hu (wp i)).trans_le (slo i)
  let L:= v*G
  have hL:0 < L:= by positivity
  let D (i:Fin m):= L / s i
  have hD (i):R ≤ D i:= by
    rw [show D i = L/s i from rfl,le_div_iff₀ (sp i)]
    calc
      _ ≤ B * (v*w i):= by
        have:= sp i
        gcongr
        exact shi i
      _ = v * (B*w i):= by ring
      _ ≤ _:= mul_le_mul_of_nonneg_left (hgw i) hv.le
  have dp (i):0 < D i:= div_pos hL (sp i)
  have hDr (i j) (hij:i < j):R * D j ≤ D i:= by
    unfold D
    rw [← mul_div_assoc,div_le_div_iff₀ (sp j) (sp i),
      mul_comm R L,mul_assoc,mul_le_mul_iff_right₀ hL]
    calc
      _ ≤ R * (v*w i):= mul_le_mul_of_nonneg_left (shi i) (by positivity)
      _ ≤ u * (B*w i):= by
        linarith only [mul_le_mul_of_nonneg_right BR' (wp i).le]
      _ ≤ _:= (mul_le_mul_of_nonneg_left (hr i j hij) hu.le).trans (slo j)
  have hDT (i):D i ≤ (b*G)/C:= by
    rw [show D i = v*G / s i from rfl,div_le_div_iff₀ (sp i) hC]
    have:u*B ≤ s i:= (mul_le_mul_of_nonneg_left (hw i) hu.le).trans (slo i)
    linarith only [mul_le_mul_of_nonneg_right BC gp.le,
      mul_le_mul_of_nonneg_left this (mul_pos hb gp).le]
  obtain ⟨r,hr⟩:= hdet D _ (by positivity) hD hDr hDT
  rw [mul_div_cancel₀ _ hC.ne'] at hr
  have hlev (d:Λ × Fin m →₀ ℕ)
      (h:∑ i,w i * d (S.lane S.z,i) ≤ G) :
      Slab.level D (S.last d) ≤ 1:= by
    rw [← mul_le_mul_iff_right₀ hL,mul_one,Slab.level,Finset.mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h hv.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [last,Int.cast_natCast,D]
    rw [div_div_eq_mul_div,mul_div_cancel₀ _ hL.ne',← mul_assoc,
      mul_comm _ (s i)]
    exact mul_le_mul_of_nonneg_right (shi i) (by positivity)
  have sep:6 * (b*G) ≤ L*c:= by
    unfold L
    linarith only [mul_le_mul_of_nonneg_right hb' gp.le]
  have slope (i):‖S.slope (a i)‖ = exp (-L / D i):= by
    unfold D
    rw [neg_div,div_div_cancel₀ hL.ne',← es]
  obtain ⟨q,hqd,hqb,t,ht⟩:= S.op_large hint dp hA hL.le sep hr a slope p hp hsum
    (fun d hd' => hlev d (hd d hd')) hcard hcoeff
  refine ⟨q,fun i => (hqd i).mono ?_,fun d h => hqb d (hlev d h),t,
    le_trans (Real.exp_le_exp.mpr ?_) ht⟩
  · unfold D L
    rw [← mul_div_assoc,div_le_div_iff₀ (sp i) (wp i)]
    linarith only [mul_le_mul_of_nonneg_right hρ' (mul_pos gp (wp i)).le,
      mul_le_mul_of_nonneg_left (slo i) (mul_pos hδ gp).le]
  · unfold L
    linarith only [mul_le_mul_of_nonneg_right hb1 gp.le]
end Slice
end OAT.CurvePeriods.Jets
end
end
end

-- CurvePeriods.Jets.Local
section
namespace OAT.CurvePeriods.Jets
open MvPolynomial
open Real (exp)
open scoped Classical MvPolynomialNorm
variable {K n ℓ:Type} [NormedField K] [Fintype n] {m:ℕ}
private lemma component (e:n ↪ ℓ) (β:((ℓ × Fin m →₀ ℕ))) (f:(MvPolynomial (ℓ × Fin m) K)) (hf:coeff β f ≠ 0)
    (M:Fin m→ Matrix n n K) :
    ∃ p:(MvPolynomial (ℓ × Fin m) K),p ≠ 0 ∧ (∀ d ∈ p.support,SameGrade e d β) ∧
      (∀ d,coeff d p = 0 ∨ coeff d p = coeff d f) ∧
      ∀ d,SameGrade e d β→ coeff d (pump e M p) = coeff d (pump e M f):= by
  let p:(MvPolynomial (ℓ × Fin m) K):= ∑ d ∈ f.support.filter (fun d ↦ SameGrade e d β),monomial d (coeff d f)
  have hp (d):coeff d p = if SameGrade e d β then coeff d f else 0:= by
    by_cases h:coeff d f = 0 <;> simp [p,coeff_sum,coeff_monomial,h]
  refine ⟨p,fun h ↦ hf ?_,fun d hd ↦ ?_,fun d ↦ ?_,fun d hd ↦ ?_⟩
  · simpa [SameGrade.refl,h] using (hp β).symm
  · by_contra h
    exact mem_support_iff.mp hd ((hp d).trans (if_neg h))
  · rw [hp]; split <;> simp
  · rw [← sub_eq_zero,← coeff_sub,← map_sub]
    by_contra h
    obtain ⟨d',hd',hgr⟩:= mem_support_pump (mem_support_iff.mpr h)
    apply mem_support_iff.mp hd'
    exact (coeff_sub_apply d' p f).trans (sub_eq_zero.mpr ((hp d').trans (if_pos (hgr.trans hd))))
namespace Slice
variable (S:Slice n ℓ)
private lemma exponent_le {M:Fin m→ Matrix n n K} {k:n}
    {q:((Fin m→ ℤ))→ ℤ} {d:((ℓ × Fin m →₀ ℕ))} {c:K}
    (hn:S.op (fun i ↦ M i k) q (pump S.lane M (monomial d c)) ≠ 0)
    (i:Fin m) (hz:M i k S.z ≠ 0) {x:ℝ}
    (hdeg:Slab.Degree q (Pi.single i 1) x) :
    (d (S.lane k,i):ℝ) ≤ x:= by
  by_contra! hd
  apply hn
  apply S.op_kills (i:= i) (ha:= hz) (hd:= hdeg _ hd)
  obtain ⟨b,hb⟩:= exists_add_of_le
    (Finsupp.single_le_iff.mpr (le_refl (d (S.lane k,i))))
  conv_rhs => rw [hb,add_comm,monomial_add_single]
  rw [map_mul,map_pow,pump_X,form]
  simp_rw [smul_eq_C_mul]
  exact dvd_mul_left ..
private lemma liftZ_le (a:n→ K)
    (hm:∀ j,‖a j‖ ≤ ‖a S.z‖) (i:Fin m) :
    ‖S.liftZ i a‖ ≤ exp ((Fintype.card n:ℝ)):= by
  calc
    _ ≤ ∑ _j ∈ Finset.univ.erase S.z,(1:ℝ):= by
      apply norm_sum_le_of_le
      intro j _
      rw [norm_smul,norm_neg,norm_div]
      split <;> simpa using div_le_one_of_le₀ (hm j) (norm_nonneg _)
    _ ≤ ((Fintype.card n:ℝ)):= by simp
    _ ≤ _:= by linarith only [Real.add_one_le_exp ((Fintype.card n:ℝ))]
variable [Fintype ℓ]
private lemma restrict_monomial_le (a:Fin m→ n→ K)
    (hm:∀ i j,‖a i j‖ ≤ ‖a i S.z‖) (d:((ℓ × Fin m →₀ ℕ))) (c:K) :
    ‖S.restrict a (monomial d c)‖ ≤ ‖c‖ * exp (((Fintype.card n:ℝ)) * selectedDegree S.lane d):= by
  rw [restrict_monomial]
  refine (norm_mul_le ..).trans ?_
  rw [norm_monomial]
  refine mul_le_mul_of_nonneg_left ((Finset.norm_prod_le ..).trans ?_) (norm_nonneg _)
  rw [selectedDegree,Nat.cast_sum,Finset.mul_sum,Real.exp_sum]
  refine Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  rw [mul_comm,Real.exp_nat_mul]
  refine (norm_pow_le ..).trans ((pow_le_pow_left₀ (norm_nonneg _)
    (S.liftZ_le _ (hm i) i) _).trans (pow_le_pow_right₀ (Real.one_le_exp (by positivity)) ?_))
  exact Finset.single_le_sum (f:= fun j ↦ d (S.lane j,i))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ S.z)
private lemma op_pump_monomial_le {w:Fin m→ ℕ} {M:Fin m→ Matrix n n K}
    {A G:ℝ} (hM:∀ i j k,‖M i j k‖ ≤ exp (A * w i))
    (a:Fin m→ n→ K) (hm:∀ i j,‖a i j‖ ≤ ‖a i S.z‖)
    (d:((ℓ × Fin m →₀ ℕ))) (hG:blockMass S.lane w d = G)
    (hd:((Fintype.card n:ℝ)) * selectedDegree S.lane d ≤ G) (c:K)
    (q:((Fin m→ ℤ))→ ℤ)
    (hq:∀ b,SameGrade S.lane b d→ ‖q (S.last b)‖ ≤ exp G) :
    ‖S.op a q (pump S.lane M (monomial d c))‖ ≤ ‖c‖ * exp ((A + 4) * G):= by
  rw [show monomial d c = c • monomial d (1:K) by rw [smul_eq_C_mul,C_mul_monomial,mul_one],
      map_smul,map_smul,norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  let p:= pump S.lane M (monomial d (1:K))
  change ‖S.restrict a (S.diagFun q p)‖ ≤ _
  have grade b (hb:b ∈ p.support):SameGrade S.lane b d :=
    (sameGrade_of_pump_monomial (mem_support_iff.mp hb)).symm
  have hcard:= (card_le_exp_of_sameGrade _ grade).trans (Real.exp_le_exp.mpr hd)
  rw [show (A + 4) * G = G + ((G + A*G) + G + G) by ring,Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le)
  rw [diagFun,map_sum,← nsmul_eq_mul,← Finset.sum_const]
  refine norm_sum_le_of_le _ fun b hb ↦ ?_
  refine (S.restrict_monomial_le a hm _ _).trans ?_
  have g:= grade b hb
  rw [norm_mul,g.selectedDegree_eq,Real.exp_add _ G,Real.exp_add (G + A*G) G]
  gcongr
  · refine (abv_coeff_pump_monomial S.lane (NormedField.toAbsoluteValue K)
      (M:= M) (R₀:= 0) w (fun _ ↦ 0) (fun _ ↦ A) ?_ d b).trans ?_
    · simp only [sub_zero,zero_add]
      exact hM
    rw [charge_const,charge_const,g.blockMass_eq,hG,zero_mul,sub_zero,zero_add]
    gcongr
  · exact (norm_intCast_le _).trans (hq b g)
private lemma extract {w:Fin m→ ℕ} {M:Fin m→ Matrix n n K}
    (hw:∀ i,0 < (w i:ℝ))
    {A G L δ:ℝ} (hM:∀ i j k,‖M i j k‖ ≤ exp (A * w i))
    (k:n) (hm:∀ i j,‖M i k j‖ ≤ ‖M i k S.z‖)
    (hz:∀ i,M i k S.z ≠ 0)
    (β:((ℓ × Fin m →₀ ℕ))) (hG:blockMass S.lane w β = G)
    (hd:((Fintype.card n:ℝ)) * selectedDegree S.lane β ≤ G)
    (p:(MvPolynomial (ℓ × Fin m) K)) (hgr:∀ d ∈ p.support,SameGrade S.lane d β)
    (q:((Fin m→ ℤ))→ ℤ) (hδ:0 ≤ δ * G)
    (hdeg:∀ i,Slab.Degree q (Pi.single i 1) (δ/(m+1)*G / w i))
    (hq:∀ d,SameGrade S.lane d β→ ‖q (S.last d)‖ ≤ exp G)
    (hl:exp (-L * G) ≤ ‖S.op (fun i ↦ M i k) q (pump S.lane M p)‖) :
    ∃ d,SameGrade S.lane d β ∧ laneMass w d (S.lane k) ≤ δ * G ∧
      exp (-(L+A+5)*G) ≤ ‖coeff d p‖:= by
  let a i:= M i k
  let T d:= S.op a q (pump S.lane M (monomial d (coeff d p)))
  have hs:exp (-L * G) ≤ ∑ d ∈ p.support,‖T d‖:= by
    rw [p.as_sum,map_sum,map_sum] at hl
    exact hl.trans (norm_sum_le ..)
  have hs':∑ _d ∈ p.support,exp (-(L+1)*G) ≤ ∑ d ∈ p.support,‖T d‖:= by
    refine le_trans ?_ hs
    rw [Finset.sum_const,nsmul_eq_mul,show -L*G = G + (-(L+1)*G) by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right
      ((card_le_exp_of_sameGrade _ hgr).trans (Real.exp_le_exp.mpr hd)) (by positivity)
  obtain ⟨d,hd',hdT⟩:= Finset.exists_le_of_sum_le
    (Finset.nonempty_of_sum_ne_zero ((Real.exp_pos _).trans_le hs).ne') hs'
  have g:= hgr d hd'
  refine ⟨d,g,?_,?_⟩
  · have hn:= norm_pos_iff.mp ((Real.exp_pos _).trans_le hdT)
    calc
      _ ≤ ∑ _i:Fin m,δ/(m+1)*G :=
        Finset.sum_le_sum fun i _ ↦
          (le_div_iff₀' (hw i)).mp (S.exponent_le hn i (hz i) (hdeg i))
      _ ≤ _:= by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,
          nsmul_eq_mul,div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ (by positivity)]
        linarith only [hδ]
  · rw [← mul_le_mul_iff_left₀ (Real.exp_pos ((A + 4) * G)),← Real.exp_add,
      show -(L+A+5)*G + (A+4)*G = -(L+1)*G by ring]
    exact hdT.trans (S.op_pump_monomial_le hM a hm _ ((g.blockMass_eq w).trans hG)
      (by rwa [g.selectedDegree_eq]) _ q (fun _ h ↦ hq _ (h.trans g)))
theorem detect (hint:IntegerBound K) (n:Type) [Fintype n] [DecidableEq n]
    {u v:ℝ} (hu:0 < u) (hv:0 < v) (A:ℝ)
    (m:ℕ) {δ:ℝ} (hδ:0 < δ) :
    ∃ c:ℝ,0 < c ∧ c ≤ 1 ∧ ∃ B:ℝ,1 ≤ B ∧
    ∀ (w:Fin m→ ℕ),
      (∀ j,B ≤ w j) →
      (∀ j k,j < k→ B * w j ≤ (w k:ℝ)) →
    ∀ {ℓ:Type} [Fintype ℓ] (S:Slice n ℓ) (k:n) (H M:Fin m→ Matrix n n K),
      (∀ i,H i * M i = 1) →
      (∀ i j k,‖M i j k‖ ≤ exp (A * w i)) →
      (∀ i j,‖M i k j‖ ≤ ‖M i k S.z‖) →
      (∀ i,exp (-v * w i) ≤ ‖M i k S.y‖ / ‖M i k S.z‖ ∧
        ‖M i k S.y‖ / ‖M i k S.z‖ ≤ exp (-u * w i)) →
    ∀ (β:ℓ × Fin m →₀ ℕ) (G:ℝ),
      G = blockMass S.lane w β →
      B ≤ G →
      (∀ i,B * w i ≤ G) →
    ∀ f:MvPolynomial (ℓ × Fin m) K,
      coeff β f ≠ 0 →
      (∀ d,∃ z:ℤ,coeff d f = z ∧ ‖z‖ ≤ exp (c * G)) →
    ∃ d,SameGrade S.lane β d ∧ laneMass w d (S.lane k) ≤ δ * G ∧
      exp (-(3+v+A+5) * G) ≤ ‖coeff d (pump S.lane H f)‖:= by
  obtain ⟨c,hc,hc1,B,hB,h⟩:= large_restriction hint m hu hv (δ:= δ/(m+1))
    (by positivity)
  refine ⟨c,hc,hc1,max B (Fintype.card n / c),le_max_of_le_left hB,?_⟩
  intro w hw hr ℓ _ S k H M hinv hM hm ht β G hG hg hgw f hβ hf
  have wb i:= (le_max_left ..).trans (hw i)
  have wp i:= zero_lt_one.trans_le (hB.trans (wb i))
  have gb:= (le_max_left ..).trans hg
  have gp:= zero_lt_one.trans_le (hB.trans gb)
  have dc:Fintype.card n * (selectedDegree S.lane β:ℝ) ≤ c * G:= by
    rw [← div_le_iff₀' hc,← div_mul_eq_mul_div,hG]
    exact selectedDegree_mul_le_blockMass _ _ (fun i ↦ (le_max_right ..).trans (hw i)) _
  have cl:c * G ≤ G:= mul_le_of_le_one_left gp.le hc1
  obtain ⟨p,hp,hgr,hcoeff,hjet⟩:= component S.lane β f hβ H
  have lane d (hd:SameGrade S.lane d β):laneMass w d (S.lane S.z) ≤ G:= by
    rw [hG,← hd.blockMass_eq]
    exact laneMass_le_blockMass ..
  have hb d:∃ z:ℤ,coeff d p = z ∧ ‖z‖ ≤ exp (c * G):= by
    rcases hcoeff d with h' | h' <;> rw [h']
    · exact ⟨0,by simp,by simpa using (Real.exp_pos _).le⟩
    · exact hf d
  obtain ⟨q,hd,hq,t,hl⟩:= h (fun i ↦ w i) G wb
    (fun i j hij ↦ (mul_le_mul_of_nonneg_right (le_max_left ..) (wp i).le).trans (hr i j hij))
    (fun i ↦ (mul_le_mul_of_nonneg_right (le_max_left ..) (wp i).le).trans (hgw i)) gb
    S (fun i ↦ M i k) (fun i ↦ by simpa only [slope,norm_neg,norm_div] using ht i)
    p hp (fun d hd d' hd' ↦ congrFun ((hgr d hd).block.trans (hgr d' hd').symm.block))
    (fun d hd ↦ lane d (hgr d hd))
    ((card_le_exp_of_sameGrade _ hgr).trans (Real.exp_le_exp.mpr dc)) hb
  obtain ⟨d,g,hd',hc'⟩:= S.extract wp hM k hm (by
      intro i hi
      have:= (Real.exp_pos _).trans_le (ht i).1
      simp [hi] at this) β hG.symm (dc.trans cl)
    (pump S.lane H p) (fun b hb ↦ by
      obtain ⟨a,ha,g⟩:= mem_support_pump hb
      exact g.symm.trans (hgr a ha)) q (mul_pos hδ gp).le hd
    (fun d g ↦ (hq d (lane d g)).trans (Real.exp_le_exp.mpr cl))
    (L:= 3+v) (by
      rw [pump_pump,show H * M = 1 from funext hinv,pump_one]
      exact hl.trans (norm_coeff_le ..))
  exact ⟨d,g.symm,hd',(hjet d g) ▸ hc'⟩
end Slice
end OAT.CurvePeriods.Jets
end

-- CurvePeriods.Jets.Global
section
namespace OAT.CurvePeriods
open Arith NumberField MvPolynomial
open Real (exp)
namespace KeyData
open Jets
noncomputable section
variable {K:Type} [Field K] [NumberField K] {n:Type} [Fintype n] [DecidableEq n]
    {i:RootI K} {cmp:Comparison K n} {S:Marks K} (D:KeyData i cmp S)
omit [DecidableEq n] in
private lemma abv_left {F:Type} [Field F] (v:AbsoluteValue F ℝ)
    (P:Matrix n n F) {A:ℝ} (hA:0 < A) :
    ∃ B:ℝ,0 < B ∧ ∀ (z:ℝ),1 ≤ z→ ∀ X:Matrix n n F,
      (∀ j k,v (X j k) ≤ exp (A * z))→ ∀ j k,
      v ((P * X) j k) ≤ exp (B * z):= by
  obtain ⟨b,hb⟩:= Finite.exists_le fun j ↦ ∑ k,v (P j k)
  refine ⟨max 0 b + A,by positivity,?_⟩
  intro z hz X hX j k
  have h:∑ t,v (P j t) ≤ exp (max 0 b * z) :=
    (hb j).trans <| (le_max_right ..).trans <|
      (le_mul_of_one_le_right (le_max_left ..) hz).trans <|
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [add_mul,Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
  rw [Matrix.mul_apply,Finset.sum_mul]
  exact (v.sum_le ..).trans (Finset.sum_le_sum fun t _ ↦
    (map_mul v _ _).le.trans (mul_le_mul_of_nonneg_left (hX t k) (v.nonneg _)))
private def localHigh (H:ℕ) (u:S) (X:Matrix n n K):Matrix n n u.val.Completion :=
  (H:u.val.Completion) • D.eval i u X
private def normalHigh (H:ℕ) (X:Matrix n n K) :
    Matrix n n D.tilt.val.Completion :=
  (H:D.tilt.val.Completion)⁻¹ • (D.eval i D.tilt X)⁻¹
private lemma normalHigh_bound (H:ℕ) :
    ∃ A:ℝ,0 < A ∧ ∀ {w X},D.Sample w X→ ∀ j k,
      ‖D.normalHigh H X j k‖ ≤ exp (A * w):= by
  let P:= (H:D.tilt.val.Completion)⁻¹ • (D.test i D.tilt)⁻¹
  obtain ⟨A,hA,h⟩:= abv_left (NormedField.toAbsoluteValue _) P.transpose D.A_pos
  refine ⟨A,hA,fun {w X} hX j k ↦ ?_⟩
  rw [normalHigh,Betti.eval,Matrix.mul_inv_rev,← mul_smul_comm,← map_matrix_inv]
  change ‖Matrix.transpose _ k j‖ ≤ _
  rw [Matrix.transpose_mul]
  refine h w (by exact_mod_cast hX.pos) _ ?_ _ _
  intro j k
  rw [Matrix.transpose_apply,Matrix.map_apply]
  change ‖(_:D.tilt.val.Completion)‖ ≤ _
  rw [Place.norm_algebraMap]
  exact hX.bound_inv _ _ _
private lemma high_mul {H:ℕ} (hH:0 < H)
    {w X} (hX:D.Sample w X) :
    D.localHigh H D.tilt X * D.normalHigh H X = 1:= by
  have h0:(H:D.tilt.val.Completion) ≠ 0:= by exact_mod_cast hH.ne'
  rw [localHigh,normalHigh,smul_mul_assoc,mul_smul_comm,smul_smul,
      mul_inv_cancel₀ h0,one_smul,Matrix.mul_nonsing_inv]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (D.unit_eval i _ hX.unit)
private lemma normalHigh_norm (H:ℕ) (X:Matrix n n K) (j:n) :
    ‖D.normalHigh H X D.k j‖ =
      ‖(H:D.tilt.val.Completion)‖⁻¹ * D.tiltAbs X j:= by
  simp [normalHigh,tiltAbs]
open Filter
private lemma exists_lower (P:Matrix n n K) (v:Place K) :
    ∃ A:ℝ,∀ {ℓ:Type} [Fintype ℓ] (e:n ↪ ℓ)
      (m:ℕ) (w:Fin m→ ℕ) (X:Fin m→ Matrix n n K),
      (∀ j,D.Sample (w j) (X j)) →
    ∀ d G,G = blockMass e w d →
    ∀ f:MvPolynomial (ℓ × Fin m) K,
      (∀ d,∃ z:ℤ,coeff d f = z ∧ ‖z‖ ≤ exp G) →
      coeff d (pump e (fun j ↦ P * X j) f) ≠ 0 →
      exp (-A * G) ≤ v.abv (coeff d (pump e (fun j ↦ P * X j) f)):= by
  let R (u:Place K) (C:ℝ):= ∀ {ℓ:Type} [Fintype ℓ] (e:n ↪ ℓ)
    (m:ℕ) (w:Fin m→ ℕ) (X:Fin m→ Matrix n n K),
    (∀ j,D.Sample (w j) (X j)) →
    ∀ d G,G = blockMass e w d →
    ∀ f:MvPolynomial (ℓ × Fin m) K,
    (∀ d,∃ z:ℤ,coeff d f = z ∧ ‖z‖ ≤ exp G) →
    u.abv (coeff d (pump e (fun j ↦ P * X j) f)) ≤ exp (G * C)
  have hall (u):∃ C,R u C:= by
    obtain ⟨A,-,hA⟩:= abv_left u.abv P D.A_pos
    refine ⟨1 + A + 2*Fintype.card n,?_⟩
    intro ℓ _ e m w X hX d G hG f hf
    have wp (j):(1:ℝ) ≤ w j:= by exact_mod_cast (hX j).pos
    refine (abv_coeff_pump (A:= A) (R₀:= 0) (B:= G) e u.abv w ?_ ?_).trans ?_
    · intro j a b
      rw [zero_add]
      apply hA _ (wp j)
      by_cases hu:u ∈ S
      · exact (hX j).bound ⟨_,hu⟩
      · intro a b
        exact ((hX j).integral hu a b).trans
          (Real.one_le_exp (mul_nonneg D.A_pos.le (Nat.cast_nonneg _)))
    · intro a _ _ _
      obtain ⟨z,hz,h⟩:= hf a
      rw [hz]
      exact (u.abv_intCast_le z).trans h
    · have hd:= selectedDegree_mul_le_blockMass e _ wp d
      rw [one_mul,← hG] at hd
      rw [← hG,zero_add,Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:= ℝ) (Fintype.card n))]
  have he:∀ᶠ u in cofinite,R u 0:= by
    have ns:∀ᶠ u in cofinite,u ∉ S:= by simpa [eventually_cofinite] using S.finite_set
    have hp:∀ᶠ u:Place K in cofinite,∀ j k,u.abv (P j k) ≤ 1:= by
      simp only [eventually_all]
      exact fun j k ↦ Place.eventually_le_one _
    filter_upwards [ns,hp] with u hu hpu
    intro ℓ _ e m w X hX d G hG f hf
    have hn:= u.isNonarchimedean (mt S.mem_of_isInf hu)
    let s:Subring K :=
      { carrier:= {x | u.abv x ≤ 1}
        one_mem':= (map_one u.abv).le
        mul_mem':= fun {x y} h g ↦ (map_mul u.abv x y).le.trans
          ((mul_le_of_le_one_left (u.abv.nonneg _) h).trans g)
        zero_mem':= (map_zero u.abv).le.trans zero_le_one
        add_mem':= fun h g ↦ (hn _ _).trans (max_le h g)
        neg_mem':= fun h ↦ (u.abv.map_neg _).le.trans h }
    rw [mul_zero,Real.exp_zero]
    refine pump_mem_coeffsSubring e _ (s:= s) ?_ ?_ d
    · intro j a b
      rw [Matrix.mul_apply]
      exact sum_mem (fun t _ ↦ mul_mem (hpu a t) ((hX j).integral hu t b))
    · intro a
      obtain ⟨z,hz,-⟩:= hf a
      rw [hz]; exact intCast_mem s z
  obtain ⟨E,hE,h⟩:= Gauge.exists_light_of_eventually hall he
  refine ⟨Gauge.mean E / v.weight - E v,?_⟩
  intro ℓ _ e m w X hX d G hG f hf hne
  refine le_trans ?_ ((hE.hasMean.const_mul G).lower_bound
    (fun u ↦ h u e m w X hX d G hG f hf) hne v)
  exact (congrArg exp (by ring)).le
omit [Fintype n] [DecidableEq n] in
private lemma map_scale {F L:Type} [Field F] [Field L]
    (g:F →+* L) (H:ℕ) (P:Matrix n n F) :
    ((H:F) • P).map g = (H:L) • P.map g:= by
  ext; simp
private lemma transfer (H:ℕ) (C:ℝ) (hC:0 < C) :
    ∃ A:ℝ,0 < A ∧
    ∀ {ℓ:Type} [Fintype ℓ] (e:n ↪ ℓ) (m:ℕ) (w:Fin m→ ℕ)
      (X:Fin m→ Matrix n n K),
      (∀ j,D.Sample (w j) (X j)) →
    ∀ d G,G = blockMass e w d →
    ∀ f:MvPolynomial (ℓ × Fin m) K,
      (∀ d,∃ z:ℤ,coeff d f = z ∧ ‖z‖ ≤ exp G) →
      exp (-C * G) ≤
        ‖coeff d (pump e (fun j ↦ D.localHigh H D.tilt (X j)) (map (algebraMap K _) f))‖ →
      exp (-A * G) ≤
        ‖coeff d (pump e (fun j ↦ D.HighX H (X j)) (map (i.embedding D.star) f))‖:= by
  rcases D.tilt_case with ht | ⟨hcmp,p,ht⟩
  · refine ⟨C,hC,?_⟩
    intro ℓ _ e m w X _ d G _ f _ h
    let g:= (i.equiv D.star).toRingHom
    have eq:(fun j ↦ D.HighX H (X j)) =
        (fun j ↦ (D.localHigh H (S.inf D.star) (X j)).map g):= by
      funext j
      rw [HighX,High,ht,smul_mul_assoc,localHigh,map_scale,← D.eval_inf]
      rfl
    rw [eq,
        show i.embedding D.star = g.comp (algebraMap K _) from rfl,← MvPolynomial.map_map,
        ← map_pump,coeff_map_apply]
    rw [ht] at h
    exact h.trans_eq (i.norm_equiv D.star _).symm
  · let P:= (H:K) • D.finiteTest p
    obtain ⟨A,hA⟩:= D.exists_lower P (.inf D.star)
    refine ⟨max C A,hC.trans_le (le_max_left ..),?_⟩
    intro ℓ _ e m w X hX d G hG f hf h
    have el:(fun j ↦ D.localHigh H (S.fin p) (X j)) =
        (fun j ↦ (P * X j).map (algebraMap K _)):= by
      funext j
      rw [localHigh,D.eval_fin]
      unfold P
      rw [smul_mul_assoc,map_scale]
    have ec:(fun j ↦ D.HighX H (X j)) =
        (fun j ↦ (P * X j).map (i.embedding D.star)):= by
      have cm:cmp.mat D.star = 1:= by rw [congrArg Comparison.mat hcmp,Comparison.mat_one]
      funext j
      unfold P
      rw [HighX,High,ht,Betti.chart,cm,Matrix.transpose_one,mul_one,
        Matrix.map_mul,map_scale,D.map_finiteTest]
    rw [ht,el,← map_pump,coeff_map_apply] at h
    rw [ec,← map_pump,coeff_map_apply,i.norm_embedding]
    refine le_trans ?_ (hA e m w X hX d G hG f hf ?_)
    · have h0:0 ≤ G:= hG ▸ blockMass_nonneg ..
      gcongr
      exact le_max_right ..
    · intro hz
      rw [hz,map_zero,norm_zero] at h
      exact (Real.exp_pos _).not_ge h
end
end KeyData
open Jets
theorem JetEstimate.assemblyStep:JetEstimate where
  detect:= by
    intro K _ _ n _ _ i cmp S D H hH
    obtain ⟨A,hA,hb⟩:= D.normalHigh_bound H
    obtain ⟨C,hC,ht⟩:= D.transfer H (3+D.A+A+5) (by have:= D.A_pos; positivity)
    refine ⟨C,hC,?_⟩
    intro m δ hδ
    have hint:Slice.IntegerBound D.tilt.val.Completion:= by
      intro z hz
      simpa only [← Place.norm_algebraMap,map_intCast]
        using D.tilt.val.one_le_abv_intCast_mul hz
    obtain ⟨c,hc,hc1,B,hB,h⟩ :=
      Slice.detect hint n D.a_pos D.A_pos A m hδ
    refine ⟨c,hc,hc1,B,hB,?_⟩
    intro w X hX hw hr ℓ _ e β G hG hg hgw f hβ hf hf'
    obtain ⟨f,rfl⟩:f ∈ (map (i.embedding D.star)).range:= by
      rw [range_map_eq_coeffsSubring]
      intro d
      obtain ⟨z,hz⟩:= hf d
      rw [hz]
      exact ⟨(z:K),map_intCast _ _⟩
    have hcoeff d:∃ z:ℤ,coeff d f = z ∧ ‖z‖ ≤ exp (c*G):= by
      obtain ⟨z,hz⟩:= hf d
      refine ⟨z,(i.embedding D.star).injective ?_,?_⟩
      · rw [← coeff_map_apply,hz,map_intCast]
      · simpa [hz,Int.norm_eq_abs] using hf' d
    let g:= map (algebraMap K D.tilt.val.Completion) f
    have hgcoeff d:∃ z:ℤ,coeff d g = z ∧ ‖z‖ ≤ exp (c*G):= by
      obtain ⟨z,hz,hz'⟩:= hcoeff d
      exact ⟨z,by rw [show g = map _ f from rfl,coeff_map_apply,hz,map_intCast],hz'⟩
    have hgβ:coeff β g ≠ 0:= by
      simpa [g,coeff_map_apply] using hβ
    obtain ⟨d,hd,hlane,hloc⟩:= h w hw hr ⟨e,D.y,D.z,D.yz⟩ D.k
      _ _ (fun j ↦ D.high_mul hH (hX j)) (fun j ↦ hb (hX j))
      (fun j a ↦ by
        rw [D.normalHigh_norm,D.normalHigh_norm]
        exact mul_le_mul_of_nonneg_left ((hX j).tilt_max a) (by positivity))
      (fun j ↦ by
        have h0:(H:D.tilt.val.Completion) ≠ 0:= by exact_mod_cast hH.ne'
        rw [D.normalHigh_norm,D.normalHigh_norm,mul_div_mul_left _ _ (by simp [h0])]
        exact ⟨(hX j).tilt_lo,(hX j).tilt_hi⟩)
      β G hG hg hgw g hgβ hgcoeff
    refine ⟨d,hd,hlane,ht e m w X hX d G (hG.trans (hd.blockMass_eq w)) f ?_ hloc⟩
    intro a
    obtain ⟨z,hz,hm⟩:= hcoeff a
    exact ⟨z,hz,hm.trans (Real.exp_le_exp.mpr (mul_le_of_le_one_left (by linarith) hc1))⟩
end OAT.CurvePeriods
end

theorem OMA.solution : OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  exact @OAT.CurvePeriods.Boost.Results.assemblyStep OAT.CurvePeriods.JetEstimate.assemblyStep
