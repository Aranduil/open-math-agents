import OMAReductions.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @surjray
/-
# Erdős 810 via a sharp quartic penalty on Latin squares

H1 is a finite variational formula for independence in any four-uniform
hypergraph. Redistribute mass on one edge, preserving the sum and dropping
one vertex. The product cost of that edge pays for the diagonal increase.
Every other squarefree product decreases or stays constant in expectation.
Indicator weights give the reverse bound. A single edge forces the
coefficient 148/27.

H2 asks for a low-cost nonnegative weight function on a full Latin square.
Each rectangle with a repeated symbol on a diagonal is charged once.
There are no support constraints. The converse completes the parent's
chosen entries of order q to a Latin square of order 2q using regular
matchings. H2 remains open.
-/

namespace OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

/-- Exact extraction for every finite four-uniform hypergraph. -/
def H1 : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (F : Finset (Finset α)),
    (∀ A ∈ F, A.card = 4) → ∀ w : α → ℝ, (∀ x, 0 ≤ w x) →
    ∃ S : Finset α, (∀ A ∈ F, ¬ A ⊆ S) ∧
      (∑ x, w x) ^ 4 ≤ (S.card : ℝ) ^ 3 *
        ((∑ x, w x ^ 4) + 148 / 27 * ∑ A ∈ F, ∏ x ∈ A, w x)

/-- Only the even orders are needed. F counts each offending four-set once. -/
def H2 : Prop :=
  ∃ K k : ℕ, 0 < K ∧ 0 < k ∧
    ∀ q : ℕ, k ≤ q →
    let n := 2 * q
    ∃ (L : Fin n → Fin n → Fin n) (w : Fin n × Fin n → ℝ),
      (∀ i, Function.Injective (L i)) ∧ (∀ j, Function.Injective (fun i => L i j)) ∧
      (∀ e, 0 ≤ w e) ∧ 0 < (∑ e, w e) ∧
      let F := (powersetCard 4 (univ : Finset (Fin n × Fin n))).filter
        (fun A => ∃ e ∈ A, ∃ f ∈ A, e ≠ f ∧ L e.1 e.2 = L f.1 f.2 ∧
          (e.1,f.2) ∈ A ∧ (f.1,e.2) ∈ A)
      (n : ℝ) ^ 6 * ((∑ e, w e ^ 4) + 148 / 27 * ∑ A ∈ F, ∏ e ∈ A, w e)
        ≤ (K : ℝ) ^ 3 * (∑ e, w e) ^ 4

/-- An explicit sum of six nonnegative terms after imposing the sum constraint. -/
private theorem sharp_four (x y z t : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (hs : x + (y + (z + t)) = 1) :
    27 * (3 - ((1-x)^4 + ((1-y)^4 + ((1-z)^4 + (1-t)^4)))) ≤
      148 * ((1-x) * ((1-y) * ((1-z) * (1-t)))) := by
  let q := fun a b c d : ℝ =>
    (a-b)^2 * (80*a*b + 107*(c^2+d^2) + 102*c*d)
  have hn : 0 ≤ q x y z t + q x z y t + q x t y z +
      q y z x t + q y t x z + q z t x y := by
    dsimp [q]
    positivity
  have he : 296 * ((1-x) * ((1-y) * ((1-z) * (1-t)))) -
      54 * (3 * (1 : ℝ)^4 - ((1-x)^4 + ((1-y)^4 + ((1-z)^4 + (1-t)^4)))) =
      q x y z t + q x z y t + q x t y z +
      q y z x t + q y t x z + q z t x y := by
    rw [← hs]
    dsimp [q]
    ring
  rw [one_pow, mul_one] at he
  linarith only [hn, he]

theorem sharp_scalar {α : Type} [DecidableEq α] (A : Finset α) (h : A.card = 4)
    (p : α → ℝ) (hp : ∀ i ∈ A, 0 ≤ p i) (hs : ∑ i ∈ A, p i = 1) :
    27 * (3 - ∑ i ∈ A, (1 - p i)^4) ≤ 148 * ∏ i ∈ A, (1 - p i) := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := card_eq_four.mp h
  simp [hab, hac, had, hbc, hbd, hcd] at hs ⊢
  exact sharp_four (p a) (p b) (p c) (p d)
    (hp a (by simp)) (hp b (by simp)) (hp c (by simp)) (hp d (by simp)) hs

/-- Raise the small weights to one common level, with total deletion probability one. -/
theorem threshold {α : Type} [DecidableEq α] (A : Finset α) (ha : A.card = 4)
    (w : α → ℝ) (pos : ∀ i ∈ A, 0 < w i) :
    ∃ (t : ℝ) (p h : α → ℝ), 0 < t ∧ (∀ i, 0 ≤ p i) ∧ (∑ i ∈ A, p i = 1) ∧
      (∀ i, i ∉ A → p i = 0) ∧ (∀ i, w i = (1 - p i) * h i) ∧
      (∀ i ∈ A, t ≤ h i) ∧ ∀ i, p i ≠ 0 → h i = t := by
  have hn : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, haA, hmin⟩ := exists_min_image A w hn
  obtain ⟨b, hbA, hmax⟩ := exists_max_image A w hn
  have hpa := pos a haA
  have hpb := pos b hbA
  let f := fun t : ℝ => (∑ i ∈ A, (t - min (w i) t)) - t
  have hc : Continuous f := by
    apply Continuous.sub _ continuous_id
    exact continuous_finsetSum _ fun i _ =>
      continuous_id.sub (continuous_const.min continuous_id)
  have hlo : f (w a) ≤ 0 := by
    have hzero : (∑ i ∈ A, (w a - min (w i) (w a))) = 0 :=
      sum_eq_zero fun i hi => by rw [min_eq_right (hmin i hi), sub_self]
    change (∑ i ∈ A, (w a - min (w i) (w a))) - w a ≤ 0
    linarith
  have hhi : 0 ≤ f (2 * w b) := by
    have hsum : (∑ _i ∈ A, w b) ≤ ∑ i ∈ A, (2 * w b - min (w i) (2 * w b)) := by
      apply sum_le_sum
      intro i hi
      linarith [min_le_left (w i) (2 * w b), hmax i hi]
    rw [sum_const, ha, nsmul_eq_mul, Nat.cast_ofNat] at hsum
    unfold f
    linarith
  have hab : w a ≤ 2 * w b := by linarith [hmin b hbA]
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hab hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f (w a)) (f (2 * w b)) from ⟨hlo, hhi⟩)
  have htpos : 0 < t := lt_of_lt_of_le hpa ht.1
  let p := fun i => if i ∈ A then (t - min (w i) t) / t else 0
  let h := fun i => if i ∈ A then max (w i) t else w i
  refine ⟨t, p, h, htpos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ A
    · simp only [p, if_pos hi]
      exact div_nonneg (sub_nonneg.mpr (min_le_right _ _)) htpos.le
    · simp [p, hi]
  · calc
      (∑ i ∈ A, p i) = ∑ i ∈ A, (t - min (w i) t) / t :=
        sum_congr rfl fun i hi => if_pos hi
      _ = 1 := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
        have hs : (∑ i ∈ A, (t - min (w i) t)) = t := sub_eq_zero.mp ht0
        rw [hs, mul_inv_cancel₀ htpos.ne']
  · intro i hi
    simp [p, hi]
  · intro i
    by_cases hi : i ∈ A
    · rcases le_total (w i) t with hw | hw
      · simp only [p, h, if_pos hi, min_eq_left hw, max_eq_right hw]
        rw [sub_mul, one_mul, div_mul_cancel₀ _ htpos.ne']
        ring
      · simp [p, h, hi, min_eq_right hw, max_eq_left hw]
    · simp [p, h, hi]
  · intro i hi
    simpa only [h, if_pos hi] using le_max_right (w i) t
  · intro i hne
    by_cases hi : i ∈ A
    · rcases le_total (w i) t with hw | hw
      · simp [h, hi, max_eq_right hw]
      · simp [p, hi, min_eq_right hw] at hne
    · simp [p, hi] at hne

/-- Dropping exactly one index with prescribed probabilities makes every
squarefree product no larger in expectation than with independent drops.
The whole designated product is lost. -/
theorem many_products {α : Type} [DecidableEq α] (F : Finset (Finset α))
    (A : Finset α) (ha : A ∈ F) (p h : α → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i ∈ A, p i = 1) (out : ∀ i, i ∉ A → p i = 0) (hn : ∀ i, 0 ≤ h i) :
    let w := fun i => (1 - p i) * h i
    let u := fun i j => if j = i then (0 : ℝ) else h j
    (∑ i ∈ A, p i * ∑ B ∈ F, ∏ j ∈ B, u i j) + (∏ j ∈ A, w j) ≤
      ∑ B ∈ F, ∏ j ∈ B, w j := by
  intro w u
  have bound (i : α) : p i ≤ 1 := by
    by_cases hi : i ∈ A
    · exact (single_le_sum (f := p) (fun j _ => hp j) hi).trans_eq hs
    · rw [out i hi]
      exact zero_le_one
  have avoid (B : Finset α) : 1 - ∑ j ∈ B, p j ≤ ∏ j ∈ B, (1 - p j) := by
    induction B using Finset.induction_on with
    | empty => simp
    | @insert i B hi ih =>
      rw [sum_insert hi,prod_insert hi]
      calc
        _ ≤ 1 - (p i + ∑ j ∈ B, p j) + p i * (∑ j ∈ B, p j) :=
          le_add_of_nonneg_right (mul_nonneg (hp i) (sum_nonneg (fun j _ => hp j)))
        _ = (1 - p i) * (1 - ∑ j ∈ B, p j) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (bound i))
  have mean (B : Finset α) : (∑ i ∈ A, p i * ∏ j ∈ B, u i j) =
      (1 - ∑ j ∈ B, p j) * (∏ j ∈ B, h j) := by
    have meet : ∑ i ∈ A, (if i ∈ B then p i else 0) = ∑ i ∈ B, p i := by
      rw [← sum_filter]
      apply sum_subset (fun i hi => (mem_filter.mp hi).2)
      exact fun i hi no => out i (fun a => no (mem_filter.mpr ⟨a,hi⟩))
    rw [← hs,← meet,← sum_sub_distrib,sum_mul]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ B
    · have zero : (∏ j ∈ B, u i j) = 0 := prod_eq_zero hi (by simp [u])
      simp [zero,hi]
    · have eq : (∏ j ∈ B, u i j) = ∏ j ∈ B, h j :=
        prod_congr rfl (fun j hj => if_neg (fun e : j = i => hi (e ▸ hj)))
      simp [eq,hi]
  simp_rw [mul_sum]
  rw [sum_comm,← sum_erase_add F (fun B => ∑ i ∈ A, p i * ∏ j ∈ B, u i j) ha,
    ← sum_erase_add F (fun B => ∏ j ∈ B, w j) ha,mean A,hs,sub_self,zero_mul,add_zero]
  apply add_le_add_left
  apply sum_le_sum
  intro B _
  rw [mean B]
  unfold w
  rw [prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (avoid B) (prod_nonneg (fun j _ => hn j))

/-- Removing one position subtracts exactly its previous contribution. -/
theorem erase_power {α : Type} [Fintype α] [DecidableEq α] (h : α → ℝ)
    (i : α) (m : ℕ) (hm : m ≠ 0) :
    (∑ j, (if j = i then (0 : ℝ) else h j) ^ m) = (∑ j, h j ^ m) - h i ^ m := by
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j => h j ^ m) (mem_univ i)]
  have eq : ∑ j ∈ univ.erase i, (if j = i then (0 : ℝ) else h j) ^ m =
      ∑ j ∈ univ.erase i, h j ^ m := by
    apply sum_congr rfl
    intro j hj
    rw [if_neg (mem_erase.mp hj).1]
  rw [eq, if_pos rfl,zero_pow hm,add_zero,add_sub_cancel_right]

/-- The changes are supported where the deletion probability is positive.
On this set every new nonzero weight is the same threshold. -/
theorem change_power {α : Type} [Fintype α] [DecidableEq α] (A : Finset α)
    (w p h : α → ℝ) (t : ℝ) (out : ∀ i, i ∉ A → p i = 0)
    (form : ∀ i, w i = (1 - p i) * h i) (flat : ∀ i, p i ≠ 0 → h i = t) (m : ℕ) :
    (∑ i, h i ^ m) - (∑ i, w i ^ m) =
      t ^ m * (A.card - ∑ i ∈ A, (1 - p i) ^ m) := by
  rw [← sum_sub_distrib]
  have small : (∑ i ∈ A, (h i ^ m - w i ^ m)) = ∑ i, (h i ^ m - w i ^ m) := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    simp [form i,out i hi]
  rw [← small]
  have count : (A.card : ℝ) = ∑ _i ∈ A, (1 : ℝ) := by simp
  rw [count,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases z : p i = 0
  · simp [form i,z]
  · rw [form i,flat i z,mul_pow]
    ring

/-- Use the fourth-power estimate once. The product on A pays for
all the expected increase in the diagonal terms. -/
theorem diagonal {α : Type} [Fintype α] [DecidableEq α]
    (A : Finset α) (size : A.card = 4) (w p h : α → ℝ) (t : ℝ)
    (ht : 0 < t) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i ∈ A, p i = 1)
    (out : ∀ i, i ∉ A → p i = 0) (form : ∀ i, w i = (1 - p i) * h i)
    (lower : ∀ i ∈ A, t ≤ h i) (flat : ∀ i, p i ≠ 0 → h i = t) :
    let u := fun i j => if j = i then (0 : ℝ) else h j
    (∑ i ∈ A, p i * ∑ j, (u i j) ^ 4) ≤ (∑ j, w j ^ 4) + 148 / 27 * ∏ j ∈ A, w j := by
  intro u
  have avg : (∑ i ∈ A, p i * ∑ j, (u i j) ^ 4) = (∑ j, h j ^ 4) - t ^ 4 := by
    calc
      _ = ∑ i ∈ A, p i * ((∑ j, h j ^ 4) - t ^ 4) := by
        apply sum_congr rfl
        intro i _
        by_cases z : p i = 0
        · simp [z]
        · exact congrArg (fun r => p i * r) (by rw [erase_power h i 4 (by decide), flat i z])
      _ = _ := by rw [← sum_mul, hs,one_mul]
  have pay : t ^ 4 * (∏ i ∈ A, (1 - p i)) ≤ ∏ i ∈ A, w i := by
    rw [← size, ← prod_const, ← prod_mul_distrib]
    apply prod_le_prod
    · intro i hi
      exact mul_nonneg ht.le (sub_nonneg.mpr ((single_le_sum (fun j _ => hp j) hi).trans_eq hs))
    intro i hi
    rw [form i,mul_comm]
    exact mul_le_mul_of_nonneg_left (lower i hi)
      (sub_nonneg.mpr ((single_le_sum (fun j _ => hp j) hi).trans_eq hs))
  have change4 := change_power A w p h t out form flat 4
  rw [size,Nat.cast_ofNat] at change4
  rw [avg]
  linarith only [pay,change4,mul_le_mul_of_nonneg_left
    (sharp_scalar A size p (fun i _ => hp i) hs) (show 0 ≤ t ^ 4 by positivity)]

/-- One of the outcomes with positive probability costs at most the target. -/
theorem choose_deletion {α : Type} (A : Finset α) (p f : α → ℝ) (c : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i ∈ A, p i = 1) (low : ∑ i ∈ A, p i * f i ≤ c) :
    ∃ i ∈ A, p i ≠ 0 ∧ f i ≤ c := by
  by_contra! bad
  have term (i) (hi : i ∈ A) (pos : p i ≠ 0) : p i * c < p i * f i :=
    mul_lt_mul_of_pos_left (bad i hi pos) (lt_of_le_of_ne (hp i) (Ne.symm pos))
  obtain ⟨i,hi,pi⟩ : ∃ i ∈ A, p i ≠ 0 := by
    by_contra! none
    exact zero_ne_one ((sum_eq_zero none).symm.trans hs)
  have bigger : ∑ j ∈ A, p j * c < ∑ j ∈ A, p j * f j := by
    apply sum_lt_sum _ ⟨i,hi,term i hi pi⟩
    intro j hj
    by_cases z : p j = 0
    · simp [z]
    · exact (term j hj z).le
  rw [← sum_mul,hs,one_mul] at bigger
  exact bigger.not_ge low

/-- Redistribute on one positive edge. The selected outcome preserves
total mass, shrinks the support and has no larger quartic cost. -/
theorem contract {α : Type} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (A : Finset α) (ha : A ∈ F) (size : A.card = 4) (pos : ∀ i ∈ A, 0 < w i) :
    let P (v : α → ℝ) := (∑ i, v i ^ 4) + 148 / 27 * ∑ B ∈ F, ∏ i ∈ B, v i
    ∃ u : α → ℝ, (∀ i, 0 ≤ u i) ∧ (∑ i, u i) = ∑ i, w i ∧ P u ≤ P w ∧
      univ.filter (fun i => u i ≠ 0) ⊂ univ.filter (fun i => w i ≠ 0) := by
  intro P
  obtain ⟨t,p,h,ht,hp,hs,out,form,lower,flat⟩ := threshold A size w pos
  let u := fun i j => if j = i then (0 : ℝ) else h j
  have same (j) (hj : j ∉ A) : w j = h j := by simp [form j,out j hj]
  have hn (j) : 0 ≤ h j := by
    by_cases a : j ∈ A
    · exact ht.le.trans (lower j a)
    · rw [← same j a]
      exact hw j
  have prod := many_products F A ha p h hp hs out hn
  have eq : (fun j => (1 - p j) * h j) = w := (funext form).symm
  dsimp only at prod
  rw [eq] at prod
  have d := diagonal A size w p h t ht hp hs out form lower flat
  have low : ∑ i ∈ A, p i * P (u i) ≤ P w := by
    unfold P
    simp only [mul_add,sum_add_distrib]
    simp_rw [show ∀ i, p i * (148 / 27 * ∑ B ∈ F, ∏ j ∈ B, u i j) =
      148 / 27 * (p i * ∑ B ∈ F, ∏ j ∈ B, u i j) from fun i => mul_left_comm _ _ _]
    rw [← mul_sum]
    dsimp only [u] at *
    linarith only [d,prod]
  obtain ⟨i,hi,pi,cheap⟩ := choose_deletion A p (fun j => P (u j)) (P w) hp hs low
  refine ⟨u i,fun j => by unfold u; split <;> [exact le_rfl; exact hn j],?_,cheap,?_⟩
  · have m := change_power A w p h t out form flat 1
    simp only [pow_one,sum_sub_distrib,sum_const,nsmul_eq_mul,size,hs] at m
    have z := erase_power h i 1 (by decide)
    simp only [pow_one,flat i pi] at z
    exact z.trans (by linarith only [m])
  · constructor
    · intro j hj
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_cases a : j ∈ A
      · exact (pos j a).ne'
      have ne : j ≠ i := fun e => a (e.symm ▸ hi)
      rw [same j a]
      simpa only [u,if_neg ne] using (mem_filter.mp hj).2
    · intro sub
      have z := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ i,(pos i hi).ne'⟩))).2
      simp [u] at z

/-- Two applications of Cauchy on the final support. -/
theorem fourth_moment {α : Type} (S : Finset α) (w : α → ℝ) :
    (∑ x ∈ S, w x) ^ 4 ≤ (S.card : ℝ) ^ 3 * ∑ x ∈ S, w x ^ 4 := by
  have one (g : α → ℝ) : (∑ x ∈ S, g x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, g x ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) g
  calc
    _ = ((∑ x ∈ S, w x) ^ 2) ^ 2 := by ring
    _ ≤ ((S.card : ℝ) * ∑ x ∈ S, w x ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (one w) _
    _ = (S.card : ℝ) ^ 2 * (∑ x ∈ S, w x ^ 2) ^ 2 := mul_pow _ _ _
    _ ≤ (S.card : ℝ) ^ 2 * (S.card * ∑ x ∈ S, (w x ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_left (one (fun x => w x ^ 2)) (sq_nonneg _)
    _ = _ := by simp only [← pow_mul]; ring

theorem extraction : H1 := by
  classical
  intro α _ _ F sizes w hw
  generalize ht : univ.filter (fun i => w i ≠ 0) = T
  induction T using Finset.strongInductionOn generalizing w with
  | _ T ih =>
    by_cases ind : ∀ A ∈ F, ¬ A ⊆ T
    · refine ⟨T,ind,?_⟩
      have mass : (∑ i ∈ T, w i) = ∑ i, w i := by
        rw [← ht,sum_filter_ne_zero]
      rw [← mass]
      apply (fourth_moment T w).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans (b := ∑ i, w i ^ 4)
      · exact sum_le_univ_sum_of_nonneg (fun i => by positivity)
      · exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
          (sum_nonneg (fun A _ => prod_nonneg (fun i _ => hw i))))
    push Not at ind
    obtain ⟨A,ha,sub⟩ := ind
    have pos (i) (hi : i ∈ A) : 0 < w i := by
      have j := sub hi
      rw [← ht] at j
      exact lt_of_le_of_ne (hw i) (Ne.symm (mem_filter.mp j).2)
    obtain ⟨u,nonneg,total,low,less⟩ := contract F w hw A ha (sizes _ ha) pos
    rw [ht] at less
    obtain ⟨S,indep,ineq⟩ := ih _ less u nonneg rfl
    refine ⟨S,indep,?_⟩
    rw [total] at ineq
    exact ineq.trans (mul_le_mul_of_nonneg_left low (by positivity))

/-- Decompose a regular relation into pairwise disjoint perfect matchings. -/
theorem factor_regular {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (F : V → Finset V) (rows : ∀ i, (F i).card = k)
    (cols : ∀ y, (univ.filter (fun i => y ∈ F i)).card = k) :
    ∃ P : Fin k → V → V, (∀ l, Function.Injective (P l)) ∧
      (∀ i, Function.Injective (fun l => P l i)) ∧ ∀ l i, P l i ∈ F i := by
  induction k generalizing F with
  | zero =>
    exact ⟨Fin.elim0, fun l => Fin.elim0 l, fun _ l => Fin.elim0 l, fun l => Fin.elim0 l⟩
  | succ k ih =>
    have hall (s : Finset V) : s.card ≤ (s.biUnion F).card := by
      let T := s.biUnion F
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
      calc
        s.card * (k + 1) = ∑ i ∈ s, (T.filter (fun y => y ∈ F i)).card := by
          have eq (i) (hi : i ∈ s) : T.filter (fun y => y ∈ F i) = F i := by
            ext y
            exact ⟨fun h => (mem_filter.mp h).2, fun h =>
              mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,h⟩,h⟩⟩
          rw [← show (∑ _i ∈ s, (k + 1)) = s.card * (k + 1) by simp]
          exact sum_congr rfl (fun i hi => by rw [eq i hi,rows])
        _ = ∑ y ∈ T, (s.filter (fun i => y ∈ F i)).card := by
          simp_rw [card_filter]
          rw [sum_comm]
        _ ≤ ∑ _y ∈ T, (k + 1) := by
          apply sum_le_sum
          intro y _
          rw [← cols y]
          apply card_le_card
          exact fun i hi => mem_filter.mpr ⟨mem_univ i,(mem_filter.mp hi).2⟩
        _ = (s.biUnion F).card * (k + 1) := by simp [T]
    obtain ⟨h,inj,hit⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp hall
    let G (i) := (F i).erase (h i)
    have row (i) : (G i).card = k := by simp [G,card_erase_of_mem (hit i),rows]
    have col (y) : (univ.filter (fun i => y ∈ G i)).card = k := by
      obtain ⟨j,rfl⟩ := Finite.surjective_of_injective inj y
      have eq : univ.filter (fun i => h j ∈ G i) =
          (univ.filter (fun i => h j ∈ F i)).erase j := by
        ext i
        simp [G,inj.eq_iff,ne_comm]
      rw [eq,card_erase_of_mem (mem_filter.mpr ⟨mem_univ j,hit j⟩),cols,Nat.add_sub_cancel]
    obtain ⟨P,one,two,mem⟩ := ih G row col
    refine ⟨Fin.cases h P, ?_, ?_, ?_⟩
    · intro l
      cases l using Fin.cases with
      | zero => exact inj
      | succ l => exact one l
    · intro i l m eq
      cases l using Fin.cases <;> cases m using Fin.cases
      · rfl
      · exact ((mem_erase.mp (mem _ i)).1 eq.symm).elim
      · exact ((mem_erase.mp (mem _ i)).1 eq).elim
      · exact congrArg Fin.succ (two i eq)
    · intro l i
      cases l using Fin.cases with
      | zero => exact hit i
      | succ l => exact (mem_erase.mp (mem l i)).2


/-- Use a spare alphabet on every unmarked position in the original block. -/
theorem latin_block {q : ℕ} (S : Finset (Fin q × Fin q)) (g : Fin q × Fin q → Fin q)
    (safe : ∀ e ∈ S, ∀ f ∈ S, g e = g f → (e.1,f.2) ∈ S → (f.1,e.2) ∈ S → e = f) :
    ∃ B : Fin q → Fin q → Fin q ⊕ Fin q, (∀ i, Function.Injective (B i)) ∧
      (∀ j, Function.Injective (fun i => B i j)) ∧ ∀ e ∈ S, B e.1 e.2 = Sum.inl (g e) := by
  obtain ⟨P,pr,pc,_⟩ := factor_regular (k := q) (fun _ : Fin q => univ)
    (by simp) (by simp)
  let B (i j : Fin q) : Fin q ⊕ Fin q :=
    if (i,j) ∈ S then Sum.inl (g (i,j)) else Sum.inr (P i j)
  refine ⟨B,?_,?_,fun e he => by simp [B,he]⟩
  · intro i j l eq
    change B i j = B i l at eq
    unfold B at eq
    split_ifs at eq with h t t <;> try contradiction
    · exact (Prod.mk.inj (safe _ h _ t (Sum.inl_injective eq) t h)).2
    · exact pr i (Sum.inr_injective eq)
  · intro j i l eq
    change B i j = B l j at eq
    unfold B at eq
    split_ifs at eq with h t t <;> try contradiction
    · exact (Prod.mk.inj (safe _ h _ t (Sum.inl_injective eq) h t)).1
    · exact pc j (Sum.inr_injective eq)

/-- Complete the first q rows. The second copy of each row asks for exactly
the symbols the first copy already has. This makes the relation regular. -/
theorem latin_top {q : ℕ} (B : Fin q → Fin q → Fin q ⊕ Fin q)
    (br : ∀ i, Function.Injective (B i)) (bc : ∀ j, Function.Injective (fun i => B i j)) :
    ∃ T : Fin q → Fin q ⊕ Fin q → Fin q ⊕ Fin q, (∀ i, Function.Injective (T i)) ∧
      (∀ j, Function.Injective (fun i => T i j)) ∧ ∀ i j, T i (Sum.inl j) = B i j := by
  let A (i) := univ.image (B i)
  let F : Fin q ⊕ Fin q → Finset (Fin q ⊕ Fin q) := Sum.elim (fun i => (A i)ᶜ) A
  have size (i) : (A i).card = q := by simp [A,card_image_of_injective _ (br i)]
  have row (i) : (F i).card = q := by
    cases i with
    | inl i => simp [F,card_compl,size]
    | inr i => exact size i
  have col (y) : (univ.filter (fun i => y ∈ F i)).card = q := by
    rw [card_filter,Fintype.sum_sum_type,← sum_add_distrib]
    calc
      _ = ∑ _i : Fin q, 1 := by
        apply sum_congr rfl
        intro i _
        by_cases h : y ∈ A i <;> simp [F,h]
      _ = q := by simp
  obtain ⟨P,pr,pc,hit⟩ := factor_regular F row col
  let T (i) := Sum.elim (B i) (fun j => P j (Sum.inl i))
  have miss (i j k) : B i j ≠ P k (Sum.inl i) := by
    have t : P k (Sum.inl i) ∈ (A i)ᶜ := hit k (Sum.inl i)
    intro eq
    exact mem_compl.mp t (mem_image.mpr ⟨j,mem_univ _,eq⟩)
  refine ⟨T,?_,?_,fun _ _ => rfl⟩
  · intro i j l eq
    cases j with
    | inl j =>
      cases l with
      | inl l => exact congrArg Sum.inl (br i eq)
      | inr l => exact (miss i j l eq).elim
    | inr j =>
      cases l with
      | inl l => exact (miss i l j eq.symm).elim
      | inr l => exact congrArg Sum.inr (pc (Sum.inl i) eq)
  · intro j i k eq
    cases j with
    | inl j => exact bc j eq
    | inr j => exact Sum.inl_injective (pr j eq)


/-- Each symbol now occurs in q columns since the top rows are permutations
and the entries in each column are distinct. Factor the unused relation. -/
theorem latin_full {q : ℕ} (T : Fin q → Fin q ⊕ Fin q → Fin q ⊕ Fin q)
    (tr : ∀ i, Function.Injective (T i)) (tc : ∀ j, Function.Injective (fun i => T i j)) :
    ∃ L : Fin q ⊕ Fin q → Fin q ⊕ Fin q → Fin q ⊕ Fin q, (∀ i, Function.Injective (L i)) ∧
      (∀ j, Function.Injective (fun i => L i j)) ∧ ∀ i j, L (Sum.inl i) j = T i j := by
  let A (j) := univ.image (fun i => T i j)
  let F (j) := (A j)ᶜ
  have row (j) : (F j).card = q := by
    simp [F,card_compl,A,card_image_of_injective _ (tc j)]
  have col (y) : (univ.filter (fun j => y ∈ F j)).card = q := by
    choose c hc using fun i => Finite.surjective_of_injective (tr i) y
    have inj : Function.Injective c := by
      intro i k eq
      apply tc (c i)
      change T i (c i) = T k (c i)
      rw [hc,eq,hc]
    have eq : univ.filter (fun j => y ∈ F j) = (univ.image c)ᶜ := by
      ext j
      simp only [mem_filter,mem_univ,true_and,F,mem_compl,A,mem_image]
      apply not_congr
      exact ⟨fun ⟨i,h⟩ => ⟨i,tr i ((hc i).trans h.symm)⟩,
        fun ⟨i,h⟩ => ⟨i,h ▸ hc i⟩⟩
    rw [eq,card_compl,card_image_of_injective _ inj]
    simp
  obtain ⟨P,pr,pc,hit⟩ := factor_regular F row col
  let L := Sum.elim T P
  have miss (i j k) : T i j ≠ P k j := by
    intro eq
    exact mem_compl.mp (hit k j) (mem_image.mpr ⟨i,mem_univ _,eq⟩)
  refine ⟨L,?_,?_,fun _ _ => rfl⟩
  · intro i
    cases i with
    | inl i => exact tr i
    | inr i => exact pr i
  · intro j i k eq
    cases i with
    | inl i =>
      cases k with
      | inl k => exact congrArg Sum.inl (tc j eq)
      | inr k => exact (miss i j k eq).elim
    | inr i =>
      cases k with
      | inl k => exact (miss k j i eq.symm).elim
      | inr k => exact congrArg Sum.inr (pc j eq)

/-- Embed the marked cells of a safe board into a Latin square of twice
the order. The same embedding is used on all three coordinates. -/
theorem completion {q : ℕ} (S : Finset (Fin q × Fin q)) (g : Fin q × Fin q → Fin q)
    (safe : ∀ e ∈ S, ∀ f ∈ S, g e = g f → (e.1,f.2) ∈ S → (f.1,e.2) ∈ S → e = f) :
    ∃ (u : Fin q → Fin (2*q)) (L : Fin (2*q) → Fin (2*q) → Fin (2*q)),
      Function.Injective u ∧ (∀ i, Function.Injective (L i)) ∧
        (∀ j, Function.Injective (fun i => L i j)) ∧
        ∀ e ∈ S, L (u e.1) (u e.2) = u (g e) := by
  obtain ⟨B,br,bc,bm⟩ := latin_block S g safe
  obtain ⟨T,tr,tc,tm⟩ := latin_top B br bc
  obtain ⟨L,lr,lc,lm⟩ := latin_full T tr tc
  let E : Fin q ⊕ Fin q ≃ Fin (2*q) := Fintype.equivOfCardEq (by simp [two_mul])
  refine ⟨fun i => E (Sum.inl i),fun i j => E (L (E.symm i) (E.symm j)),
    E.injective.comp Sum.inl_injective,?_,?_,?_⟩
  · intro i
    exact E.injective.comp ((lr (E.symm i)).comp E.symm.injective)
  · intro j
    exact E.injective.comp ((lc (E.symm j)).comp E.symm.injective)
  · intro e he
    simp only [Equiv.symm_apply_apply,lm,tm,bm e he]

/-- Indicator weights on any independent set give exactly its cardinality. -/
theorem indicator {α : Type} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) (S : Finset α) (avoid : ∀ A ∈ F, ¬ A ⊆ S) :
    let w := fun i => if i ∈ S then (1 : ℝ) else 0
    (∑ i, w i) = S.card ∧
      (∑ i, w i ^ 4) + 148 / 27 * (∑ A ∈ F, ∏ i ∈ A, w i) = S.card := by
  intro w
  have nop : (∑ A ∈ F, ∏ i ∈ A, w i) = 0 := by
    apply sum_eq_zero
    intro A ha
    obtain ⟨i,hi,out⟩ := not_subset.mp (avoid A ha)
    exact prod_eq_zero hi (if_neg out)
  have eq (i) : w i ^ 4 = w i := by by_cases h : i ∈ S <;> simp [w,h]
  have sum : (∑ i, w i) = S.card := by simp [w]
  exact ⟨sum,by simp only [eq,sum,nop,mul_zero,add_zero]⟩

/-- With four unit weights on one forbidden edge, no smaller coefficient
can give the same extraction inequality for all hypergraphs. -/
theorem necessary {c : ℝ}
    (h : ∃ S : Finset (Fin 4), ¬ (univ : Finset (Fin 4)) ⊆ S ∧
      (∑ _ : Fin 4, (1 : ℝ)) ^ 4 ≤ (S.card : ℝ) ^ 3 *
        ((∑ _ : Fin 4, (1 : ℝ) ^ 4) + c * ∏ _ : Fin 4, (1 : ℝ))) :
    148 / 27 ≤ c := by
  obtain ⟨S,avoid,b⟩ := h
  have lt := card_lt_card (show S ⊂ univ from ⟨subset_univ _,avoid⟩)
  simp only [card_univ,Fintype.card_fin] at lt
  norm_num at b
  interval_cases S.card <;> norm_num at b <;> linarith

/-- The Latin conditions ensure four distinct cells. A rectangle repeated
on both diagonals is still a single element of the family. -/
theorem rectangles {n : ℕ} (L : Fin n → Fin n → Fin n)
    (lr : ∀ i, Function.Injective (L i)) (lc : ∀ j, Function.Injective (fun i => L i j))
    (S : Finset (Fin n × Fin n)) :
    let F := (powersetCard 4 (univ : Finset (Fin n × Fin n))).filter
      (fun A => ∃ e ∈ A, ∃ f ∈ A, e ≠ f ∧ L e.1 e.2 = L f.1 f.2 ∧
        (e.1,f.2) ∈ A ∧ (f.1,e.2) ∈ A)
    (∀ A ∈ F, ¬ A ⊆ S) ↔
      ∀ e ∈ S, ∀ f ∈ S, L e.1 e.2 = L f.1 f.2 → (e.1,f.2) ∈ S → (f.1,e.2) ∈ S → e = f := by
  intro F
  constructor
  · rintro avoid ⟨i,j⟩ he ⟨k,l⟩ hf eq a b
    by_contra ne
    change L i j = L k l at eq
    have r : i ≠ k := by
      rintro rfl
      exact ne (Prod.ext rfl (lr _ eq))
    have c : j ≠ l := by
      rintro rfl
      exact ne (Prod.ext (lc _ eq) rfl)
    let A := ({(i,j),(k,l),(i,l),(k,j)} : Finset (Fin n × Fin n))
    have sz : A.card = 4 := by
      simp [A,r,c,Ne.symm r,Ne.symm c]
    have ha : A ∈ F := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,sz⟩,
      (i,j),by simp [A],(k,l),by simp [A],ne,eq,by simp [A],by simp [A]⟩
    apply avoid A ha
    exact insert_subset he (insert_subset hf (insert_subset a (singleton_subset_iff.mpr b)))
  intro safe A ha sub
  obtain ⟨e,he,f,hf,ne,eq,a,b⟩ := (mem_filter.mp ha).2
  exact ne (safe e (sub he) f (sub hf) eq (sub a) (sub b))

/-- Fit the even board and one marker per row into the required order. -/
theorem main : H1 → H2 → OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro take ⟨K,k,hK,hk,boards⟩
  refine ⟨4 ^ 3 * K ^ 2,4 * k,Nat.mul_pos (by decide) (Nat.pow_pos hK),by omega,?_⟩
  intro n hn
  let q := n / 4
  let s := 2 * q
  have hq : k ≤ q := by unfold q; omega
  have hs : 0 < s := by unfold s; omega
  have fit : 2 * s ≤ n := by unfold s q; omega
  have bound : n ≤ 4 * s := by unfold s q; omega
  obtain ⟨L,w,lr,lc,hw,pos,cost⟩ := boards q hq
  let F := (powersetCard 4 (univ : Finset (Fin s × Fin s))).filter
    (fun A => ∃ e ∈ A, ∃ f ∈ A, e ≠ f ∧ L e.1 e.2 = L f.1 f.2 ∧
      (e.1,f.2) ∈ A ∧ (f.1,e.2) ∈ A)
  have four (A) (ha : A ∈ F) : A.card = 4 :=
    (mem_powersetCard.mp (mem_filter.mp ha).1).2
  obtain ⟨S,ind,ineq⟩ := take _ F four w hw
  have safe := (rectangles L lr lc S).mp ind
  let P := (∑ e, w e ^ 4) + 148 / 27 * ∑ A ∈ F, ∏ e ∈ A, w e
  have big : s ^ 2 ≤ K * S.card := by
    have z : (s : ℝ) ^ 2 ≤ (K : ℝ) * S.card := by
      apply (pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) (by decide : 3 ≠ 0)).mp
      apply le_of_mul_le_mul_right _ (pow_pos pos 4)
      calc
        _ ≤ ((s : ℝ) ^ 2) ^ 3 * ((S.card : ℝ) ^ 3 * P) :=
          mul_le_mul_of_nonneg_left ineq (by positivity)
        _ = (S.card : ℝ) ^ 3 * ((s : ℝ) ^ 6 * P) := by ring
        _ ≤ (S.card : ℝ) ^ 3 * ((K : ℝ) ^ 3 * (∑ e, w e) ^ 4) :=
          mul_le_mul_of_nonneg_left cost (by positivity)
        _ = _ := by ring
    exact_mod_cast z
  obtain ⟨D,loops,dir,score⟩ :=
    OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.encode_rows
      fit S (fun e => L e.1 e.2) safe
  let I := (univ : Finset (Fin n × Fin n)).image (fun p => (D p.1 p.2,p.1))
  let c := ∑ e ∈ I, (I.filter (fun f => f.1 = e.1)).card
  refine ⟨D,loops,dir,?_⟩
  change n ^ 3 ≤ 4 ^ 3 * K ^ 2 * c
  apply Nat.le_of_mul_le_mul_left _ hs
  calc
    _ ≤ s * (4 * s) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)
    _ = 4 ^ 3 * (s ^ 2) ^ 2 := by ring
    _ ≤ 4 ^ 3 * (K * S.card) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left big _)
    _ = 4 ^ 3 * K ^ 2 * S.card ^ 2 := by ring
    _ ≤ 4 ^ 3 * K ^ 2 * (s * c) := Nat.mul_le_mul_left _ score
    _ = _ := by ring

/-- Complete the parent's chosen records and mark only the original cells. -/
theorem converse : OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 → H2 := by
  rintro ⟨K,k,hK,hk,boards⟩
  refine ⟨4 * K,k,by omega,hk,?_⟩
  intro q hq
  have pos := hk.trans_le hq
  obtain ⟨D,loops,dir,many⟩ := boards q hq
  obtain ⟨S,g,big,safe⟩ := OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.records
    OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.capture pos D loops dir many
  obtain ⟨u,L,iu,lr,lc,mark⟩ := completion S g safe
  let z (e : Fin q × Fin q) := (u e.1,u e.2)
  let T := S.image z
  have inj : Function.Injective z := fun e f h =>
    Prod.ext (iu (Prod.mk.inj h).1) (iu (Prod.mk.inj h).2)
  have size : T.card = S.card := card_image_of_injective _ inj
  have old (i j) (h : (u i,u j) ∈ T) : (i,j) ∈ S := by
    obtain ⟨e,he,eq⟩ := mem_image.mp h
    exact (inj (show z e = z (i,j) from eq)) ▸ he
  have rule : ∀ e ∈ T, ∀ f ∈ T, L e.1 e.2 = L f.1 f.2 → (e.1,f.2) ∈ T →
      (f.1,e.2) ∈ T → e = f := by
    intro e he f hf eq a b
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hf
    have same := iu ((mark x hx).symm.trans (eq.trans (mark y hy)))
    exact congrArg z (safe _ hx _ hy same (old _ _ a) (old _ _ b))
  let w := fun e => if e ∈ T then (1 : ℝ) else 0
  let F := (powersetCard 4 (univ : Finset (Fin (2*q) × Fin (2*q)))).filter
    (fun A => ∃ e ∈ A, ∃ f ∈ A, e ≠ f ∧ L e.1 e.2 = L f.1 f.2 ∧
      (e.1,f.2) ∈ A ∧ (f.1,e.2) ∈ A)
  obtain ⟨mass,energy⟩ := indicator F T ((rectangles L lr lc T).mpr rule)
  have tb : (2 * q) ^ 2 ≤ 4 * K * T.card := by
    rw [size]
    calc
      _ = 4 * q ^ 2 := by ring
      _ ≤ 4 * (K * S.card) := Nat.mul_le_mul_left _ big
      _ = _ := by ring
  refine ⟨L,w,lr,lc,fun e => by unfold w; split <;> norm_num,?_,?_⟩
  · have tpos : 0 < T.card := by
      by_contra! h
      have zt : T.card = 0 := by omega
      rw [zt,mul_zero] at tb
      exact (Nat.pow_pos (show 0 < 2 * q by omega)).not_ge tb
    exact lt_of_lt_of_eq (Nat.cast_pos.mpr tpos) mass.symm
  have r : ((↑(2 * q) : ℝ) ^ 2) ≤ (↑(4 * K) : ℝ) * T.card := by exact_mod_cast tb
  change (↑(2*q) : ℝ) ^ 6 * ((∑ e, w e ^ 4) + 148 / 27 * ∑ A ∈ F, ∏ e ∈ A, w e)
    ≤ (↑(4*K) : ℝ) ^ 3 * (∑ e, w e) ^ 4
  rw [energy,mass]
  calc
    _ = ((↑(2*q) : ℝ) ^ 2) ^ 3 * T.card := by ring
    _ ≤ ((↑(4*K) : ℝ) * T.card) ^ 3 * T.card :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) r 3) (by positivity)
    _ = _ := by ring

end OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
