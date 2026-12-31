import OMAStatements.S_oeis_a250337

namespace OMA.S_oeis_a250337
open Finset
open Finset renaming univ → uF, range → rF, orderIsoOfFin → oF, mem_univ → mU
open Function renaming Surjective → sF, Injective → iF


open PowerSeries

def pn (k : ℕ) : ℕ :=
  (uF.filter (λ y : Fin 6 → Fin k => sF y ∧
    good (λ i ↦ (y i : ℕ)))).card

-- An order embedding preserves the twenty possible splits.
lemma same {k m : ℕ} (e : Fin k ↪o Fin m) (y : Fin 6 → Fin k) :
    good (λ i ↦ ((e ∘ y) i : ℕ)) ↔ good (λ i ↦ (y i : ℕ)) := by
  simp only [good,split33,Function.comp_apply,← Fin.coe_max,← Fin.coe_min,
    Fin.val_inj,← e.monotone.map_max,← e.monotone.map_min,e.injective.eq_iff]

-- Group by image size and then by the image. Replace each value by its rank.
lemma group (n : ℕ) : a n = ∑ k ∈ rF 7, (n+1).choose k * pn k := by
  classical
  unfold a
  rw [card_eq_sum_card_fiberwise (f := λ x : Fin 6 → Fin (n+1) => (uF.image x).card) (t := rF 7)]
  · apply sum_congr rfl
    intro k _
    rw [card_eq_sum_card_fiberwise (f := λ x : Fin 6 → Fin (n+1) => uF.image x)
      (t := powersetCard k (uF : Finset (Fin (n+1))))]
    · have h : (powersetCard k (uF : Finset (Fin (n+1)))).card = (n+1).choose k := by
        simp [card_powersetCard]
      rw [← h,← smul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro S hs
      have H := (mem_powersetCard.mp hs).2
      let e := S.orderEmbOfFin H
      have full (y : Fin 6 → Fin k) : uF.image (e ∘ y) = S ↔ sF y := by
        constructor
        · intro f j
          have hj : e j ∈ uF.image (e ∘ y) := by rw [f]; exact orderEmbOfFin_mem S H j
          obtain ⟨i,_,hi⟩ := mem_image.mp hj
          exact ⟨i,e.injective hi⟩
        · intro f
          rw [← image_image,image_univ_of_surjective f]
          exact image_orderEmbOfFin_univ S H
      symm
      unfold pn
      apply card_bij (λ y _ ↦ e ∘ y)
      · intro y hy
        obtain ⟨f,g⟩ := (mem_filter.mp hy).2
        have hy' := (full y).mpr f
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mU _,(same e y).mpr g⟩,
          by rw [hy',H]⟩,hy'⟩
      · exact λ x _ y _ h ↦ funext λ i ↦ e.injective (congrFun h i)
      · intro x hx
        simp only [mem_filter,mU,true_and] at hx
        have hg (i) : x i ∈ S := by rw [← hx.2]; exact mem_image_of_mem _ (mU _)
        let y := λ i ↦ (oF S H).symm ⟨x i,hg i⟩
        have he : e ∘ y = x := funext λ i ↦ congrArg Subtype.val
          ((oF S H).apply_symm_apply ⟨x i,hg i⟩)
        refine ⟨y,mem_filter.mpr ⟨mU _,(full y).mp ?_,(same e y).mp ?_⟩,he⟩
        · rw [he]; exact hx.2
        · rw [he]; exact hx.1.1
    · exact λ x hx ↦ mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hx).2⟩
  · intro x _
    have h := card_image_le (s := (uF : Finset (Fin 6))) (f := x)
    simp at h
    exact mem_range.mpr (Nat.lt_succ_of_le h)

def digit (k t j : ℕ) : ℕ := t / k^j % k

def covers (k t : ℕ) : Prop :=
  ∀ i < k, ∃ j < 6, digit k t j = i

private instance (k t : ℕ) : Decidable (covers k t) := by
  unfold covers
  infer_instance

def weight (k t : ℕ) : ℕ :=
  if covers k t ∧
      good (λ j ↦ digit k t j.val) then 1 else 0

lemma covers_iff (k : ℕ) (t : Fin (k^6)) :
    sF ((finFunctionFinEquiv (m := k) (n := 6)).symm t) ↔ covers k t.val := by
  constructor
  · intro h i hi
    obtain ⟨j,hj⟩ := h ⟨i,hi⟩
    exact ⟨j.val,j.isLt,congrArg Fin.val hj⟩
  · intro h i
    obtain ⟨j,hj,he⟩ := h i.val i.isLt
    exact ⟨⟨j,hj⟩,Fin.ext he⟩

lemma eqW (k : ℕ) :
    pn k = ∑ t ∈ rF (k^6), weight k t := by
  unfold pn
  rw [Finset.card_filter, ← Fin.sum_univ_eq_sum_range (weight k)]
  apply Fintype.sum_equiv (finFunctionFinEquiv (m := k) (n := 6))
  intro y
  have he (t : Fin (k^6)) :
      (sF ((finFunctionFinEquiv (m := k) (n := 6)).symm t) ∧
          good (λ j ↦ (((finFunctionFinEquiv (m := k) (n := 6)).symm t) j).val)) ↔
        (covers k t.val ∧ good (λ j ↦ digit k t.val j.val)) :=
      and_congr (covers_iff k t) Iff.rfl
  have hh := he (finFunctionFinEquiv y)
  rw [Equiv.symm_apply_apply] at hh
  unfold weight
  rw [if_congr hh rfl rfl]

-- Blocks of k^4 words give the kernel a bounded computation for each count.
lemma ec {k a p : ℕ} (q : ℕ) (prior : ∑ i ∈ rF a, weight k i = p)
    (block : ∑ i ∈ rF (k^4), weight k (a+i) = q := by decide +kernel) :
    ∑ i ∈ rF (a+k^4), weight k i = p+q := by
  rw [Finset.sum_range_add,prior,block]

lemma ez (k : ℕ) : ∑ i ∈ rF 0, weight k i = 0 := by simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000000 in
lemma census : pn 0=0 ∧ pn 1=1 ∧ pn 2=42 ∧ pn 3=300 ∧ pn 4=600 ∧ pn 5=360 := by
  simp only [eqW]
  have b1 := ec 1 (ez 1)
  have b2 := ec 11 (ec 10 (ec 10 (ec 11 (ez 2))))
  have b3 := ec 42 (ec 39 (ec 29 (ec 39 (ec 22 (ez 3)))))
  have b3 := ec 22 (ec 39 (ec 29 (ec 39 b3)))
  have b4 := ec 46 (ec 32 (ec 40 (ec 46 (ec 12 (ez 4)))))
  have b4 := ec 48 (ec 40 (ec 40 (ec 48 (ec 36 b4))))
  have b4 := ec 46 (ec 40 (ec 32 (ec 46 (ec 36 b4))))
  have b4 := ec 12 b4
  have b5 := ec 12 (ec 12 (ec 24 (ec 12 (ec 0 (ez 5)))))
  have b5 := ec 12 (ec 12 (ec 24 (ec 0 (ec 12 b5))))
  have b5 := ec 24 (ec 24 (ec 24 (ec 24 (ec 24 b5))))
  have b5 := ec 12 (ec 0 (ec 24 (ec 12 (ec 12 b5))))
  have b5 := ec 0 (ec 12 (ec 24 (ec 12 (ec 12 b5))))
  exact ⟨ez 0,b1,b2,b3,b4,b5⟩

set_option maxHeartbeats 2500000 in
lemma pn6 : pn 6 = 0 := by
  rw [pn, Finset.card_eq_zero]
  ext y
  simp only [Finset.mem_filter, mU, true_and, Finset.notMem_empty, iff_false]
  rintro ⟨sur,h⟩
  have inj : iF y := Finite.injective_iff_surjective.mpr sur
  simp only [good,split33,max_def,min_def] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals split_ifs at h <;> exact absurd (inj (Fin.ext h)) (by decide)

lemma values (n : ℕ) : a n = 1 * (n+1).choose 1 + 42 * (n+1).choose 2 + 300 * (n+1).choose 3 + 600 * (n+1).choose 4 + 360 * (n+1).choose 5 := by
  obtain ⟨d0,d1,d2,d3,d4,d5⟩ := census
  simpa [sum_range_succ,d0,d1,d2,d3,d4,d5,pn6,Nat.mul_comm] using group n

def cs (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (λ n ↦ ((n+1).choose (k+1) : ℤ))

lemma shifted_choose (k : ℕ) :
    cs k = X ^ k * PowerSeries.mk (λ n ↦ ((k+1+n).choose (k+1) : ℤ)) := by
  ext n
  rw [cs, coeff_mk, coeff_X_pow_mul']
  split_ifs with hn
  · rw [coeff_mk, show k + 1 + (n-k) = n+1 by omega]
  · rw [Nat.choose_eq_zero_of_lt (by omega : n+1 < k+1), Nat.cast_zero]

lemma killC (k d : ℕ) (hk : k+2 ≤ d) :
    cs k * (1-X)^d = X^k * (1-X)^(d-(k+2)) := by
  have h := PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one ℤ (k+1)
  have he : (1-X : PowerSeries ℤ)^d =
      (1-X)^(k+2) * (1-X)^(d-(k+2)) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [shifted_choose,he,mul_assoc,← mul_assoc _ ((1-X)^(k+2)),h,one_mul]

def ssG : PowerSeries ℤ :=
  PowerSeries.mk (λ n ↦ if n = 0 then (0 : ℤ) else (a n : ℤ))

lemma series_eq : ssG = C (1:ℤ) * cs 0 + C (42:ℤ) * cs 1 + C (300:ℤ) * cs 2 + C (600:ℤ) * cs 3 + C (360:ℤ) * cs 4 - 1 := by
  ext n
  simp only [ssG, cs, coeff_mk, coeff_C_mul, map_add, map_sub]
  by_cases hn : n = 0
  · subst n; norm_num [coeff_one, Nat.choose_eq_zero_of_lt]
  · simp [hn, coeff_one, values]

lemma gf : ssG * (1-X)^6 = X * (44 + 165 * X + 142 * X ^ 2 + 4 * X ^ 3 + 6 * X ^ 4 - X ^ 5) := by
  rw [series_eq]
  simp only [add_mul, sub_mul, mul_assoc, one_mul, killC 0 6 (by decide), killC 1 6 (by decide), killC 2 6 (by decide), killC 3 6 (by decide), killC 4 6 (by decide)]
  simp only [map_ofNat, map_one]
  ring

end OMA.S_oeis_a250337

open OMA.S_oeis_a250337 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a250337.main := by
  refine ⟨?_, gf⟩
  intro n hn
  have hd : (1 - X : PowerSeries ℤ)^6 = 1 - C (6 : ℤ) * X^1 + C (15 : ℤ) * X^2 - C (20 : ℤ) * X^3 + C (15 : ℤ) * X^4 - C (6 : ℤ) * X^5 + X^6 := by
    simp only [map_ofNat]
    ring
  have he : (X * (44 + 165 * X + 142 * X ^ 2 + 4 * X ^ 3 + 6 * X ^ 4 - X ^ 5) : PowerSeries ℤ) = C (44 : ℤ) * X^1 + C (165 : ℤ) * X^2 + C (142 : ℤ) * X^3 + C (4 : ℤ) * X^4 + C (6 : ℤ) * X^5 - X^6 := by
    simp only [map_ofNat]
    ring
  have hc (c : ℤ) (k : ℕ) :
      coeff n (ssG * (C c * X^k)) =
        c * (if k ≤ n then coeff (n-k) ssG else 0) := by
    rw [mul_left_comm,coeff_C_mul,coeff_mul_X_pow']
  have h := congrArg (coeff n) gf
  rw [hd,he] at h
  simp only [mul_add,mul_sub,mul_one,map_add,map_sub,hc] at h
  simp (disch := omega) only [coeff_C_mul,coeff_X_pow,coeff_C,coeff_X,coeff_mul_X_pow',
    ssG,coeff_mk,if_pos,if_neg] at h
  linarith