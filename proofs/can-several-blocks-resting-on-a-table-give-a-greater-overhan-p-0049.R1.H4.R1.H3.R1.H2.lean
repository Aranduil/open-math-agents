import OMAReductions.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1_H3_R1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Common support and virtual velocities for a fixed upper stack.

We use @0thomas's finite separation, reaction interpolation and tower
constructions from R2. We retain the clipped reaction budget in the
original geometry. If the stated virtual velocity certificate fails,
the top layers can send their terminal resultants to a common interval.
We show that its terminals number at most two and use the interpolation
bound to reassemble the stack. The original table may have any width
of contact to its left.
-/
namespace UpperStack
open OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049
open Finset

variable {N : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R2.lean#L462-L559 (via LTS Wiki)
-- Credit: @0thomas
/-- Elimination of one scalar variable. Rows with opposite leading signs
give the compatibility conditions between lower and upper bounds. -/
lemma fit {J: Type} (R: Finset J) (u v: J → ℝ)
    (h0: ∀ a ∈ R, u a = 0 → 0 ≤ v a)
    (h: ∀ a ∈ R, ∀ b ∈ R, u a < 0 → 0 < u b → u a * v b ≤ u b * v a) :
    ∃ t:ℝ, ∀ a ∈ R, u a * t ≤ v a := by
  classical
  by_cases hn: (R.filter fun a => u a < 0).Nonempty
  · obtain ⟨a,ha,hm⟩ := exists_max_image _ (fun b => v b / u b) hn
    obtain ⟨har,na⟩ := mem_filter.mp ha
    refine ⟨v a / u a, fun b hb => ?_⟩
    rcases lt_trichotomy (u b) 0 with nb|eb|pb
    · rw [mul_comm]
      exact (div_le_iff_of_neg nb).mp (hm b (mem_filter.mpr ⟨hb,nb⟩))
    · rw [eb,zero_mul]
      exact h0 b hb eb
    rw [← mul_div_assoc,div_le_iff_of_neg na]
    linarith only [h a har b hb na pb]
  obtain ⟨t,ht⟩ := (R.image (fun a => v a / u a)).bddBelow
  refine ⟨t,fun a ha => ?_⟩
  have n: 0 ≤ u a := le_of_not_gt fun hlt => hn ⟨a,mem_filter.mpr ⟨ha,hlt⟩⟩
  rcases n.eq_or_lt with z|p
  · rw [← z,zero_mul]
    exact h0 a ha z.symm
  rw [mul_comm,← le_div_iff₀ p]
  exact ht (mem_image.mpr ⟨a,ha,rfl⟩)

/-- A finite form of the theorem of alternatives. The rows may be
represented by any type equipped with a nonnegative mixing operation.
Costs need only be sublinear. -/
lemma separate {I J: Type} (V: Finset I) (A: J → I → ℝ) (cost: J → ℝ)
    (mix:ℝ → J → ℝ → J → J)
    (valid: J → Prop)
    (combine: ∀ r a s b, 0 ≤ r → valid a → 0 ≤ s → valid b →
      valid (mix r a s b) ∧ cost (mix r a s b) ≤ r * cost a + s * cost b ∧
        ∀ i, A (mix r a s b) i = r * A a i + s * A b i)
    (zero: ∀ a, valid a → (∀ i ∈ V, A a i = 0) → 0 ≤ cost a)
    (R: Finset J) (hr: ∀ a ∈ R, valid a) :
    ∃ x: I → ℝ, ∀ a ∈ R, ∑ i ∈ V, A a i * x i ≤ cost a := by
  classical
  induction V using Finset.induction_on generalizing valid R with
  | empty =>
    exact ⟨fun _ => 0,fun a ha => by simpa using zero a (hr a ha) (by simp)⟩
  | @insert i V hi ih =>
    let Z := R.filter fun a => A a i = 0
    let L := R.filter fun a => A a i < 0
    let U := R.filter fun a => 0 < A a i
    let squash := fun p: J × J => mix (A p.2 i) p.1 (-A p.1 i) p.2
    let T := Z ∪ (L ×ˢ U).image squash
    let ok := fun a => valid a ∧ A a i = 0
    have comp: ∀ r a s b, 0 ≤ r → ok a → 0 ≤ s → ok b →
        ok (mix r a s b) ∧ cost (mix r a s b) ≤ r * cost a + s * cost b ∧
        ∀ j, A (mix r a s b) j = r * A a j + s * A b j := by
      intro r a s b p ha q hb
      obtain ⟨h1,h2,h3⟩ := combine r a s b p ha.1 q hb.1
      exact ⟨⟨h1, by rw [h3 i,ha.2,hb.2]; ring⟩,h2,h3⟩
    have tozero: ∀ a, ok a → (∀ j ∈ V, A a j = 0) → 0 ≤ cost a := by
      intro a ha e
      exact zero a ha.1 (by simpa only [forall_mem_insert] using And.intro ha.2 e)
    have ts: ∀ a ∈ T, ok a := by
      intro a ha
      rcases mem_union.mp ha with z|t
      · obtain ⟨m,e⟩ := mem_filter.mp z
        exact ⟨hr _ m,e⟩
      obtain ⟨⟨l,u⟩,m,rfl⟩ := mem_image.mp t
      obtain ⟨ml,mu⟩ := mem_product.mp m
      obtain ⟨hl,nl⟩ := mem_filter.mp ml
      obtain ⟨hu,pu⟩ := mem_filter.mp mu
      obtain ⟨h1,_,h3⟩ := combine (A u i) l (-A l i) u pu.le (hr l hl)
        (neg_nonneg.mpr nl.le) (hr u hu)
      exact ⟨h1, by dsimp [squash]; rw [h3]; ring⟩
    obtain ⟨x,hx⟩ := ih ok comp tozero T ts
    let d := fun a => cost a - ∑ j ∈ V, A a j * x j
    have hd0: ∀ a ∈ R, A a i = 0 → 0 ≤ d a := by
      intro a ha z
      exact sub_nonneg.mpr (hx a (mem_union_left _ (mem_filter.mpr ⟨ha,z⟩)))
    have hd: ∀ a ∈ R, ∀ b ∈ R, A a i < 0 → 0 < A b i →
        A a i * d b ≤ A b i * d a := by
      intro a ha b hb na pb
      have m: (a,b) ∈ L ×ˢ U := mem_product.mpr ⟨mem_filter.mpr ⟨ha,na⟩,
        mem_filter.mpr ⟨hb,pb⟩⟩
      have e := hx _ (mem_union_right Z (mem_image_of_mem squash m))
      obtain ⟨_,h2,h3⟩ := combine (A b i) a (-A a i) b pb.le (hr a ha)
        (neg_nonneg.mpr na.le) (hr b hb)
      dsimp only [squash] at e
      have p := e.trans h2
      simp only [h3,add_mul,mul_assoc,sum_add_distrib,← mul_sum] at p
      dsimp only [d]
      linarith only [p]
    obtain ⟨t,ht⟩ := fit R (fun a => A a i) d hd0 hd
    refine ⟨fun j => if j = i then t else x j, fun a ha => ?_⟩
    simp only [sum_insert hi]
    have w: (∑ j ∈ V, A a j * (if j = i then t else x j)) =
        ∑ j ∈ V, A a j * x j := by
      exact sum_congr rfl fun j hj => by rw [if_neg (ne_of_mem_of_not_mem hj hi)]
    rw [w,← le_sub_iff_add_le]
    exact ht a ha


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R2.lean#L970-L983 (via LTS Wiki)
-- Credit: @0thomas
lemma arm_iff (z:ℝ) (hz: 0 < z) (x p:ℝ) :
    |z*x-z*p| ≤ z/2 ↔ p ∈ Set.Icc (x-1/2) (x+1/2) := by
  rw [← mul_sub,abs_mul,abs_of_pos hz,show z/2=z*(1/2) by ring,mul_le_mul_iff_right₀ hz,
    abs_le,Set.mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith


lemma to_contact (w x m:ℝ) (_hw: 0 ≤ w) (h: |w*x-m| ≤ w/2) :
    w*(m/w) = m := by
  by_cases e: w = 0
  · rw [e] at h ⊢
    simp only [zero_mul,zero_sub,abs_neg,zero_div,abs_nonpos_iff] at h
    rw [zero_mul,h]
  exact mul_div_cancel₀ _ e

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R2.lean#L1135-L1244 (via LTS Wiki)
-- Credit: @0thomas
section
lemma regroup {V: Type} [Fintype V] (L: V → ℕ) (F: V → Option V → ℝ)
    (G: V → Option V → ℝ)
    (bot: ∀ i, G i none = ∑ j, if L j = 1 then F i (some j) else 0)
    (int: ∀ i j, G i (some j) = if L j = 1 then 0 else F i (some j)) (i: V) :
    (∑ j, G i j) = ∑ j, F i (some j) := by
  rw [Fintype.sum_option,bot,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [int]; split <;> simp

lemma aggregate {V: Type} [Fintype V] (w z: V → ℝ) (c:ℝ)
    (h: ∀ i, |w i*c-z i| ≤ w i/2) :
    |(∑ i, w i)*c - ∑ i, z i| ≤ (∑ i, w i)/2 := by
  rw [sum_mul,← sum_sub_distrib,div_eq_mul_inv,sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by simpa only [div_eq_mul_inv] using h i)

variable {N:ℕ} {S: Stack N} {F p: Fin N → Option (Fin N) → ℝ}

/-- Cap the moment of each contact with the bottom row at the left
endpoint of its rightmost member. -/
lemma capped (valid: IsValidPlacement S) (nn: ∀ i j, 0 ≤ F i j)
    (edge: ∀ i j, F i j ≠ 0 → S.layer i = supportLayer S.layer j + 1 ∧
        p i j ∈ supportInterval S.x (some i) ∧ p i j ∈ supportInterval S.x j)
    (torque: ∀ i, ∑ j, F i j*p i j = S.x i + ∑ k, F k (some i)*p k (some i))
    (b: Fin N) (hb: S.layer b = 1)
    (right: ∀ j, S.layer j = 1 → S.x j ≤ S.x b)
    (w z: Fin N → ℝ)
    (hw: ∀ i, w i = ∑ j, if S.layer j = 1 then F i (some j) else 0)
    (hz: ∀ i, z i = ∑ j, if S.layer j = 1 then F i (some j)*p i (some j) else 0) :
    ∃ e: Fin N → ℝ, (∀ i, z i ≤ e i) ∧ (∀ i, |e i-w i*S.x b| ≤ w i/2) ∧
      S.x b + ∑ i, e i ≤ 0 := by
  classical
  let c := S.x b-1/2
  have far: ∀ j, S.layer j = 1 → j ≠ b → S.x j+1/2 ≤ c := by
    intro j h ne
    have d := valid.2 j b ne (h.trans hb.symm)
    rw [abs_of_nonpos (sub_nonpos.mpr (right j h))] at d
    dsimp only [c]
    linarith
  have base: S.x b + (∑ i, F i (some b)*p i (some b)) ≤ 0 := by
    rw [← torque]
    apply sum_nonpos
    intro j _
    by_cases h: F b j = 0
    · simp [h]
    obtain ⟨le,_,mem⟩ := edge b j h
    cases j with
    | none => exact mul_nonpos_of_nonneg_of_nonpos (nn b none) mem
    | some j =>
      have := (valid.1 j).1
      change S.layer b = S.layer j+1 at le
      omega
  have pos: ∀ i, 0 ≤ F i (some b)*(p i (some b)-c) := by
    intro i
    by_cases h: F i (some b) = 0
    · simp [h]
    exact mul_nonneg (nn i _) (sub_nonneg.mpr (edge i _ h).2.2.1)
  have pay: S.x b + (∑ i, F i (some b)*(p i (some b)-c)) +
      (∑ i, F i (some b))*c ≤ 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul]
    linarith only [base]
  have neg: c ≤ 0 := by
    by_contra ng
    have posc := lt_of_not_ge ng
    have a := sum_nonneg (s := univ) (fun i _ => pos i)
    have g := mul_nonneg (sum_nonneg (s := univ) (fun i _ => nn i (some b))) posc.le
    have h: S.x b > 0 := by dsimp only [c] at posc; linarith
    linarith only [pay,a,g,h]
  have big: ∀ i, F i (some b) ≤ w i := by
    intro i
    rw [hw]
    have aux: ∀ j, 0 ≤ if S.layer j = 1 then F i (some j) else 0 :=
      fun j => by split; exact nn _ _; exact le_rfl
    simpa only [hb,if_true] using single_le_sum (f := fun j =>
      if S.layer j = 1 then F i (some j) else 0) (fun j _ => aux j) (mem_univ b)
  let e := fun i => w i*c + F i (some b)*(p i (some b)-c)
  refine ⟨e,?_,?_,?_⟩
  · intro i
    dsimp only [e]
    rw [hz,hw,sum_mul]
    have r: F i (some b)*(p i (some b)-c) =
        ∑ j, if j = b then F i (some j)*(p i (some j)-c) else 0 := by simp
    rw [r,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases je: j = b
    · subst j
      simp only [hb,if_true]
      exact le_of_eq (by ring)
    rw [if_neg je,add_zero]
    by_cases hj: S.layer j = 1
    · simp only [hj,if_true]
      by_cases zero: F i (some j) = 0
      · simp [zero]
      exact mul_le_mul_of_nonneg_left ((edge i _ zero).2.2.2.trans (far j hj je)) (nn _ _)
    simp [hj]
  · intro i
    have hi: F i (some b)*(p i (some b)-c) ≤ F i (some b) := by
      by_cases h: F i (some b) = 0
      · simp [h]
      have m: p i (some b) ≤ S.x b+1/2 := (edge i _ h).2.2.2
      have l: p i (some b)-c ≤ 1 := by dsimp [c]; linarith
      simpa only [mul_one] using mul_le_mul_of_nonneg_left l (nn i (some b))
    dsimp only [e,c] at *
    rw [abs_le]
    constructor <;> linarith [pos i,big i]
  · dsimp only [e]
    rw [sum_add_distrib,← sum_mul]
    have mul := mul_le_mul_of_nonpos_right (sum_le_sum (s := univ) fun i _ => big i) neg
    linarith only [pay,mul]
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R2.lean#L1397-L1591 (via LTS Wiki)
-- Credit: @0thomas
/-- An aligned tower arranged so that its base alone attains the largest
possible reach of any block on the table. -/
lemma tower (hN: 0 < N): ∃ T: Stack N, IsBalanced T ∧ HasSingleBase T ∧
    1 - (1/2)/(N:ℝ) ≤ overhang hN T := by
  let δ:ℝ := (1/2)/(N:ℝ)
  let L: Fin N → ℕ := fun i => i.val+1
  let x: Fin N → ℝ := fun i => if i.val = 0 then 1/2-δ else -δ
  let F: Fin N → Option (Fin N) → ℝ :=
    fun i j => if supportLayer L j = i.val then (N:ℝ) - i.val else 0
  let p: Fin N → Option (Fin N) → ℝ := fun _ j => j.elim 0 (fun _ => -δ)
  let b: Fin N := ⟨0,hN⟩
  have pos: 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have dp: 0 ≤ δ := div_nonneg (by norm_num) pos.le
  have dh: δ ≤ 1/2 := by
    have e: (1:ℝ) ≤ N := by exact_mod_cast hN
    rw [show δ=(1/2)/(N:ℝ) by rfl,div_le_iff₀ pos]
    linarith
  have pay: (N:ℝ)*δ = 1/2 := mul_div_cancel₀ _ pos.ne'
  have prev (i: Fin N): ∑ j, F i j = (N:ℝ)-i.val := by
    obtain ⟨j,e⟩: ∃ j, supportLayer L j = i.val := by
      by_cases h: i.val = 0
      · exact ⟨none,h.symm⟩
      exact ⟨some ⟨i.val-1,by omega⟩,by simp [supportLayer,L]; omega⟩
    rw [sum_eq_single j]
    · simp [F,e]
    · intro k _ h
      exact if_neg fun a => h (by
        have b1 := a.trans e.symm
        cases j <;> cases k <;> simp [supportLayer,L,Fin.ext_iff] at b1 ⊢; omega)
    simp
  have inc (i: Fin N): ∑ k, F k (some i) = (N:ℝ)-i.val-1 := by
    by_cases h: i.val+1 < N
    · let j: Fin N := ⟨i.val+1,h⟩
      rw [sum_eq_single j]
      · simp [F,supportLayer,L,j]
        ring
      · intro k _ e
        exact if_neg fun a => e (Fin.ext a.symm)
      simp
    have e: N = i.val+1 := by omega
    rw [sum_eq_zero]
    · have h1 := congrArg (fun k:ℕ => (k:ℝ)) e
      simp only [Nat.cast_add,Nat.cast_one] at h1
      linarith
    intro k _
    exact if_neg (by simp only [supportLayer,L]; omega)
  have interval (i: Fin N): -δ ∈ supportInterval x (some i) := by
    change x i - 1/2 ≤ -δ ∧ -δ ≤ x i + 1/2
    unfold x
    split <;> constructor <;> linarith
  refine ⟨⟨x,L⟩,⟨⟨fun i => ⟨Nat.succ_pos _,i.isLt⟩,?_⟩,F,p,?_,?_,?_,?_⟩,
    ⟨b,rfl,?_⟩,?_⟩
  · intro i j ne e
    exact (ne (Fin.ext (Nat.succ.inj e))).elim
  · intro i j
    unfold F
    split
    · exact sub_nonneg.mpr (Nat.cast_le.mpr i.isLt.le)
    exact le_rfl
  · intro i j h
    have e: supportLayer L j = i.val := by
      by_contra ng
      exact h (if_neg ng)
    refine ⟨congrArg Nat.succ e.symm,?_⟩
    cases j with
    | none =>
      have k: i.val = 0 := e.symm
      refine ⟨?_,(show (0:ℝ) ≤ 0 from le_rfl)⟩
      change x i - 1/2 ≤ 0 ∧ 0 ≤ x i + 1/2
      rw [show x i = 1/2-δ from if_pos k]
      constructor <;> linarith
    | some j => exact ⟨interval i,interval j⟩
  · intro i
    rw [prev,inc]
    ring
  · intro i
    change (∑ j, F i j * p i j) = x i + ∑ k, F k (some i) * (-δ)
    rw [← sum_mul,inc]
    by_cases h: i.val = 0
    · have e (k: Fin N): F i (some k) = 0 := by simp [F,supportLayer,L,h]
      simp only [Fintype.sum_option,p,Option.elim_none,Option.elim_some,e,mul_zero,
        zero_mul,sum_const_zero,add_zero,x,h,if_true,Nat.cast_zero]
      linarith
    have e: F i none = 0 := if_neg (Ne.symm h)
    have m := prev i
    rw [Fintype.sum_option,e,zero_add] at m
    simp only [Fintype.sum_option,p,Option.elim_none,Option.elim_some,mul_zero,
      zero_add,← sum_mul,m,x,if_neg h]
    ring
  · intro i h
    exact Fin.ext (Nat.succ.inj h)
  · refine le_trans ?_ (le_sup' (fun i => x i+1/2) (mem_univ b))
    change 1-δ ≤ x b+1/2
    rw [show x b = 1/2-δ from if_pos rfl]
    linarith

lemma base_reach {N:ℕ} (hN: 0 < N) (S: Stack N) (good: IsBalanced S)
    (u: Fin N) (hu: S.layer u = 1) :
    S.x u + 1/2 ≤ 1 - (1/2)/(N:ℝ) := by
  obtain ⟨valid,F,p,nn,edge,mass,torque⟩ := good
  have act: ∀ j, F u (some j) = 0 := by
    intro j
    by_contra ng
    have d: S.layer u = S.layer j+1 := (edge _ _ ng).1
    have := (valid.1 j).1
    omega
  have total: ∑ i, F i none = (N:ℝ) := by
    have h := sum_congr (s₁ := univ) rfl (fun i _ => mass i)
    simp only [Fintype.sum_option,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one] at h
    have sw: (∑ i, ∑ j, F j (some i)) = ∑ i, ∑ j, F i (some j) := sum_comm
    rw [sw] at h
    exact add_right_cancel h
  have lim: F u none ≤ (N:ℝ) := total ▸
    single_le_sum (f := fun i => F i none) (fun i _ => nn i none) (mem_univ u)
  have w := mass u
  have t := torque u
  simp only [Fintype.sum_option,act,zero_mul,sum_const_zero,add_zero] at w t
  have low: (∑ i, F i (some u)) * (S.x u-1/2) ≤ ∑ i, F i (some u)*p i (some u) := by
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    by_cases h: F i (some u) = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left (edge i _ h).2.2.1 (nn _ _)
  have nz: F u none ≠ 0 := by
    have := sum_nonneg (s := univ) (fun i _ => nn i (some u))
    linarith
  have h: p u none ≤ 0 := (edge u none nz).2.2
  have pay: (1:ℝ)/2 ≤ (1/2 - S.x u)*F u none := by
    rw [w]
    linarith only [t,low,mul_nonpos_of_nonneg_of_nonpos (nn u none) h]
  have z: 0 ≤ 1/2-S.x u := by
    by_contra ng
    linarith only [pay,mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ng) (nn u none)]
  have g: (1/2)/(N:ℝ) ≤ 1/2-S.x u :=
    (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr (pay.trans (mul_le_mul_of_nonneg_left lim z))
  linarith

lemma filled_layers (L: Fin N → ℕ) (f: Fin N → Option (Fin N) → ℝ)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
        L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i)) :
    ∀ i, L i + (univ.filter fun k => L k = 0).card ≤ N := by
  let A := univ.filter fun k => ¬ L k = 0
  have lower: ∀ i, 1 < L i → ∃ j, L i = L j + 1 := by
    intro i hi
    have ne: ∑ j, f i j ≠ 0 := by
      rw [mass, if_neg (by omega: L i ≠ 0)]
      exact (add_pos_of_pos_of_nonneg zero_lt_one
        (sum_nonneg fun j _ => (contact j (some i)).1)).ne'
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero ne
    have e := ((contact i j).2 hj).1
    cases j with
    | none => simp only [supportLayer] at e; omega
    | some j => exact ⟨j,e⟩
  have covers: ∀ k, ∀ i, L i = k → range k ⊆ A.image (fun j => L j-1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro i e d hd
      have hd' := mem_range.mp hd
      by_cases last: d = k
      · exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩,by omega⟩
      obtain ⟨j,ej⟩ := lower i (by omega)
      exact ih j (by omega) (mem_range.mpr (by omega))
  intro i
  have hi: L i ≤ A.card := by
    simpa only [card_range] using (card_le_card (covers _ i rfl)).trans card_image_le
  have eq: (univ.filter fun i => L i = 0).card + A.card = N := by
    simpa only [card_univ,Fintype.card_fin] using
      (card_filter_add_card_filter_not (s := univ) (fun i => L i = 0))
  omega

lemma size_force (L: Fin N → ℕ) (f: Fin N → Option (Fin N) → ℝ)
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i)) :
    ∑ i, f i none = ((N - (univ.filter fun i => L i = 0).card:ℕ):ℝ) := by
  let A := univ.filter fun i => L i = 0
  let B := univ.filter fun i => ¬ L i = 0
  have eq: A.card + B.card = N := by
    simpa only [card_univ,Fintype.card_fin] using
      (card_filter_add_card_filter_not (s := univ) (fun i => L i = 0))
  have sw: (∑ i, ∑ j, f j (some i)) = ∑ i, ∑ j, f i (some j) := sum_comm
  have c: ∑ i, (if L i = 0 then (0:ℝ) else 1) = (B.card:ℝ) := by
    have e: ∀ i, (if L i = 0 then (0:ℝ) else 1) = if ¬ L i = 0 then 1 else 0 := by
      intro i
      by_cases p: L i = 0 <;> simp [p]
    simp only [e,← sum_filter,sum_const,nsmul_eq_mul,mul_one,B]
  have h := sum_congr (s₁ := univ) rfl (fun i _ => mass i)
  simp only [Fintype.sum_option,sum_add_distrib,sw,c] at h
  have k: N - A.card = B.card := by omega
  rw [k]
  exact add_right_cancel h


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R2.lean#L2331-L2368 (via LTS Wiki)
-- Credit: @0thomas
/-- A coordinate description using unnormalized contact moments,
allowing an arbitrary table endpoint P. -/
lemma move_table (L: Fin N → ℕ) (x: Fin N → ℝ)
    (F M: Fin N → Option (Fin N) → ℝ) (P:ℝ)
    (level: ∀ i, 1 ≤ L i ∧ L i ≤ N)
    (apart: ∀ i j, i ≠ j → L i = L j → 1 ≤ |x i-x j|)
    (down: ∀ i j, 0 ≤ F i j ∧ (F i j ≠ 0 → L i = supportLayer L j + 1))
    (mass: ∀ i, ∑ j, F i j = 1 + ∑ k, F k (some i))
    (price: ∀ i, M i none ≤ F i none*P)
    (out: ∀ i j, |F i j*x i-M i j| ≤ F i j/2)
    (inc: ∀ i k, |F k (some i)*x i-M k (some i)| ≤ F k (some i)/2)
    (eq: ∀ i, ∑ j, M i j = x i + ∑ k, M k (some i)) :
    IsBalanced (Stack.mk (fun i => x i-P) L) := by
  let p := fun i j => M i j/F i j-P
  have pm (i: Fin N) (j: Option (Fin N)): F i j*p i j = M i j-F i j*P := by
    rw [show p i j = M i j/F i j-P from rfl,mul_sub,to_contact _ _ _ (down i j).1 (out i j)]
  refine ⟨⟨level,?_⟩,F,p,fun i j => (down i j).1,?_,mass,?_⟩
  · intro i j ne e
    simpa only [sub_sub_sub_cancel_right] using apart i j ne e
  · intro i j nz
    have pos := lt_of_le_of_ne (down i j).1 (Ne.symm nz)
    refine ⟨(down i j).2 nz,?_,?_⟩
    · apply (arm_iff (F i j) pos (x i-P) (p i j)).mp
      rw [pm,mul_sub,sub_sub_sub_cancel_right]
      exact out i j
    cases j with
    | none =>
      change M i none/F i none-P ≤ 0
      exact sub_nonpos.mpr ((div_le_iff₀ pos).mpr ((price i).trans_eq (mul_comm _ _)))
    | some k =>
      apply (arm_iff (F i (some k)) pos (x k-P) (p i (some k))).mp
      rw [pm,mul_sub,sub_sub_sub_cancel_right]
      exact inc k i
  · intro i
    change (∑ j, F i j*p i j) = x i-P+∑ k, F k (some i)*p k (some i)
    simp only [pm,sum_sub_distrib,← sum_mul,eq,mass]
    ring


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R2.lean#L2483-L2652 (via LTS Wiki)
-- Credit: @0thomas
section
variable {N:ℕ} {E: Type} [Fintype E]

lemma collect_flux (s t: E → Fin N) (f: E → ℝ)
    (b: Fin N) (c:ℝ) (x: Fin N → ℝ)
    (work: ∀ a: Fin N → ℝ, c*a b+(∑ e, f e*(a (s e)-a (t e))) = ∑ i, x i*a i) :
    let g := fun (i: Fin N) (j: Option (Fin N)) =>
      j.elim (if b = i then c else 0)
        (fun k => ∑ e, if s e = i ∧ t e = k then f e else 0)
    ∀ i, ∑ j, g i j = x i + ∑ k, g k (some i) := by
  intro g i
  have a := work (fun j => if j = i then 1 else 0)
  have so (e: E): (∑ k, if s e = i ∧ t e = k then f e else 0) =
      if s e = i then f e else 0 := by
    by_cases h: s e = i <;> simp [h]
  have ti (e: E): (∑ k, if s e = k ∧ t e = i then f e else 0) =
      if t e = i then f e else 0 := by
    by_cases h: t e = i <;> simp [h]
  simp only [mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,ite_true] at a
  simp only [g,Fintype.sum_option,Option.elim_none,Option.elim_some]
  rw [sum_comm (s := univ) (t := univ) (f := fun k e => if s e = i ∧ t e = k then f e else 0),
    sum_comm (s := univ) (t := univ) (f := fun k e => if s e = k ∧ t e = i then f e else 0)]
  simp only [so,ti]
  linarith only [a]

/-- Merge all parallel contacts of a multigraph. This includes
zero-weight terms and point contacts. -/
lemma collect_contact (s t: E → Fin N) (f m: E → ℝ) (x: Fin N → ℝ)
    (L: Fin N → ℕ)
    (phys: ∀ e, 0 ≤ f e ∧ (f e ≠ 0 → L (s e) = L (t e)+1) ∧
      |f e*x (s e)-m e| ≤ f e/2 ∧ |f e*x (t e)-m e| ≤ f e/2) (i j: Fin N) :
    let w := ∑ e, if s e = i ∧ t e = j then f e else 0
    let z := ∑ e, if s e = i ∧ t e = j then m e else 0
    0 ≤ w ∧ (w ≠ 0 → L i = L j+1) ∧ |w*x i-z| ≤ w/2 ∧ |w*x j-z| ≤ w/2 := by
  intro w z
  refine ⟨sum_nonneg fun e _ => ?_,?_,?_,?_⟩
  · split
    · exact (phys e).1
    exact le_rfl
  · intro hn
    obtain ⟨e,_,ne⟩ := exists_ne_zero_of_sum_ne_zero hn
    by_cases ok: s e = i ∧ t e = j
    · rw [if_pos ok] at ne
      simpa only [ok.1,ok.2] using (phys e).2.1 ne
    simp [ok] at ne
  · apply aggregate
    intro e
    by_cases h: s e = i ∧ t e = j
    · rw [if_pos h,if_pos h,← h.1]
      exact (phys e).2.2.1
    simp [h]
  apply aggregate
  intro e
  by_cases h: s e = i ∧ t e = j
  · rw [if_pos h,if_pos h,← h.2]
    exact (phys e).2.2.2
  simp [h]
end

section
variable {N:ℕ} {E: Type} [Fintype E]

lemma stack_edges (s t: E → Fin N) (f m: E → ℝ) (x: Fin N → ℝ)
    (L: Fin N → ℕ) (b: Fin N) (T P:ℝ)
    (layers: ∀ i, 0 < L i)
    (root: ∀ i, L i = 1 ↔ i = b)
    (sep: ∀ i j, i ≠ j → L i = L j → 1 ≤ |x i-x j|)
    (phys: ∀ e, 0 ≤ f e ∧ (f e ≠ 0 → L (s e) = L (t e)+1) ∧
      |f e*x (s e)-m e| ≤ f e/2 ∧ |f e*x (t e)-m e| ≤ f e/2)
    (force: ∀ a: Fin N → ℝ, N*a b+(∑ e, f e*(a (s e)-a (t e))) = ∑ i, a i)
    (torque: ∀ a: Fin N → ℝ, T*a b+(∑ e, m e*(a (s e)-a (t e))) = ∑ i, x i*a i)
    (room: |N*x b-T| ≤ (N:ℝ)/2) (pay: T ≤ N*P) :
    let S := Stack.mk (fun i => x i-P) L
    IsBalanced S ∧ HasSingleBase S := by
  let G := fun (i: Fin N) (j: Option (Fin N)) =>
    j.elim (if b = i then (N:ℝ) else 0)
      (fun k => ∑ e, if s e = i ∧ t e = k then f e else 0)
  let R := fun (i: Fin N) (j: Option (Fin N)) =>
    j.elim (if b = i then T else 0)
      (fun k => ∑ e, if s e = i ∧ t e = k then m e else 0)
  have mass: ∀ i, ∑ j, G i j = 1 + ∑ k, G k (some i) :=
    collect_flux s t f b N (fun _ => 1) (fun a => by simpa only [one_mul] using force a)
  have moment: ∀ i, ∑ j, R i j = x i + ∑ k, R k (some i) :=
    collect_flux s t m b T x torque
  have info := collect_contact s t f m x L phys
  have down: ∀ i j, 0 ≤ G i j ∧ (G i j ≠ 0 → L i = supportLayer L j + 1) := by
    intro i j
    cases j with
    | none =>
      by_cases e: b = i
      · subst i
        simp [G,supportLayer,(root b).mpr rfl]
      simp [G,e]
    | some j => exact ⟨(info i j).1,(info i j).2.1⟩
  have size := filled_layers L G (fun i j => ⟨(down i j).1,fun nz => ⟨(down i j).2 nz,by
    cases j with
    | none => exact Or.inl rfl
    | some j => exact Or.inr (layers j)⟩⟩) (fun i => by
      rw [if_neg (layers i).ne']; exact mass i)
  refine ⟨move_table L x G R P (fun i => ⟨layers i,(Nat.le_add_right _ _).trans (size i)⟩)
    sep down mass ?_ ?_ (fun i k => (info k i).2.2.2) moment,?_⟩
  · intro i
    by_cases h: b = i
    · simpa [R,G,h] using pay
    simp [G,R,h]
  · intro i j
    cases j with
    | none =>
      by_cases h: b = i
      · subst i
        simpa [G,R] using room
      simp [G,R,h]
    | some j => exact (info i j).2.2.1
  exact ⟨b,(root b).mpr rfl,fun j e => (root j).mp e⟩
end

section
variable {N:ℕ} {V E: Type} [Fintype V] [Fintype E]

/-- Force conservation determines the new label count. The vertex set
can be any finite type and multiple parallel contacts are allowed. -/
lemma network (s t: E → V) (f m: E → ℝ) (x: V → ℝ)
    (L: V → ℕ) (b: V) (T P:ℝ)
    (layers: ∀ i, 0 < L i)
    (root: ∀ i, L i = 1 ↔ i = b)
    (sep: ∀ i j, i ≠ j → L i = L j → 1 ≤ |x i-x j|)
    (phys: ∀ e, 0 ≤ f e ∧ (f e ≠ 0 → L (s e) = L (t e)+1) ∧
      |f e*x (s e)-m e| ≤ f e/2 ∧ |f e*x (t e)-m e| ≤ f e/2)
    (force: ∀ a: V → ℝ, N*a b+(∑ e, f e*(a (s e)-a (t e))) = ∑ i, a i)
    (torque: ∀ a: V → ℝ, T*a b+(∑ e, m e*(a (s e)-a (t e))) = ∑ i, x i*a i)
    (room: |N*x b-T| ≤ (N:ℝ)/2) (pay: T ≤ N*P) :
    ∃ S: Stack N, IsBalanced S ∧ HasSingleBase S ∧ ∀ i, ∃ j, S.x j = x i-P := by
  have count: Fintype.card V = N := by
    have e: (N:ℝ) = Fintype.card V := by simpa using force (fun _ => 1)
    exact_mod_cast e.symm
  let e: V ≃ Fin N := Fintype.equivOfCardEq (by rw [count,Fintype.card_fin])
  obtain ⟨bal,one⟩ := stack_edges (fun j => e (s j)) (fun j => e (t j)) f m
    (fun i => x (e.symm i)) (fun i => L (e.symm i)) (e b) T P (fun i => layers _) (by
      intro i
      rw [root]
      exact e.symm_apply_eq) (fun i j ne eq => sep _ _ (fun h => ne (e.symm.injective h)) eq)
    (fun j => by simpa only [e.symm_apply_apply] using phys j)
    (by
      intro a
      rw [← e.sum_comp a]
      exact force (fun i => a (e i)))
    (by
      intro a
      have h := torque (fun i => a (e i))
      exact h.trans (Fintype.sum_equiv e _ _ fun i => by simp))
    (by simpa only [e.symm_apply_apply] using room) pay
  exact ⟨_,bal,one,fun i => ⟨e i,by simp⟩⟩
end

section
variable {V: Type} [Fintype V]

lemma matrix_accounts (f: V → Option V → ℝ) (a: V → ℝ) (b:ℝ) :
    (∑ i, ∑ j: Option V, f i j*(a i-j.elim b a)) =
      (∑ i, ((∑ j, f i j)-(∑ k, f k (some i)))*a i) - (∑ i, f i none)*b := by
  have sw: (∑ i, ∑ k, f i (some k)*a k) = ∑ k, ∑ i, f i (some k)*a k := sum_comm
  simp only [mul_sub,sum_sub_distrib,sub_mul]
  have h: (∑ i, ∑ j, f i j*(Option.elim j b a)) =
      (∑ i, f i none)*b+(∑ i, (∑ k, f k (some i))*a i) := by
    simp only [Fintype.sum_option,Option.elim_none,Option.elim_some,sum_add_distrib,sw,sum_mul]
  rw [h]
  simp only [← sum_mul]
  ring


end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R2.lean#L2735-L2861 (via LTS Wiki)
-- Credit: @0thomas
section
variable {N:ℕ} {V: Type} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1500000 in
/-- Retain Q and add one new block per level from zero through H.
Original and supplementary reactions are independent edges of the
new network, so they may coincide even on both endpoints. -/
lemma fuse (L: V → ℕ) (Q: Finset V) (H:ℕ)
    (f m: V → Option V → ℝ) (e r:ℕ → ℝ) (x: V → ℝ) (c:ℕ → ℝ) (T P:ℝ)
    (top: ∀ i, i ∉ Q → L i ≤ H) (pos: ∀ i ∈ Q, 0 < L i)
    (apart: ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → L i = L j → 1 ≤ |x i-x j|)
    (clear: ∀ i ∈ Q, L i ≤ H → c (L i)+1 ≤ x i)
    (phys: ∀ i (j: Option V), 0 ≤ f i j ∧ (f i j ≠ 0 → L i = j.elim 0 L + 1) ∧
      let z := fun i => if i ∈ Q then x i else c (L i)
      |f i j*z i-m i j| ≤ f i j/2 ∧ |f i j*j.elim (c 0) z-m i j| ≤ f i j/2)
    (extra: ∀ k, k < H → 0 ≤ e (k+1) ∧
      |e (k+1)*c (k+1)-r (k+1)| ≤ e (k+1)/2 ∧
      |e (k+1)*c k-r (k+1)| ≤ e (k+1)/2)
    (force: ∀ (a: V → ℝ) (b:ℕ → ℝ), (∀ i, i ∉ Q → a i = b (L i)) →
      N*b 0 + ((∑ i, ∑ j: Option V, f i j*(a i-j.elim (b 0) a)) +
        ∑ k ∈ range H, e (k+1)*(b (k+1)-b k)) =
      (∑ i ∈ Q, a i) + ∑ k ∈ range (H+1), b k)
    (torque: ∀ (a: V → ℝ) (b:ℕ → ℝ), (∀ i, i ∉ Q → a i = b (L i)) →
      T*b 0 + ((∑ i, ∑ j: Option V, m i j*(a i-j.elim (b 0) a)) +
        ∑ k ∈ range H, r (k+1)*(b (k+1)-b k)) =
      (∑ i ∈ Q, x i*a i) + ∑ k ∈ range (H+1), c k*b k)
    (room: |N*c 0-T| ≤ (N:ℝ)/2) (pay: T ≤ N*P) :
    ∃ S: Stack N, IsBalanced S ∧ HasSingleBase S ∧
      ∀ i, ∃ j, S.x j = (if i ∈ Q then x i else c (L i))-P := by
  let W := (↥Q ⊕ Fin (H+1))
  let B:ℕ → W := fun k => Sum.inr ⟨min k H,by omega⟩
  let A: V → W := fun i => if h: i ∈ Q then Sum.inl ⟨i,h⟩ else B (L i)
  let Y: W → ℝ := Sum.elim (fun i => x i.val) (fun k => c k.val)
  let U: W → ℕ := Sum.elim (fun i => L i.val+1) (fun k => k.val+1)
  have bu (k:ℕ) (h: k ≤ H): U (B k) = k+1 := by simp [U,B,min_eq_left h]
  have by' (k:ℕ) (h: k ≤ H): Y (B k) = c k := by simp [Y,B,min_eq_left h]
  have au (i: V): U (A i) = L i+1 := by
    by_cases h: i ∈ Q
    · simp [A,h,U]
    simpa [A,h] using bu (L i) (top i h)
  have ay (i: V): Y (A i) = if i ∈ Q then x i else c (L i) := by
    by_cases h: i ∈ Q
    · simp [A,h,Y]
    simpa [A,h] using by' (L i) (top i h)
  let E := (V × Option V) ⊕ Fin H
  let s: E → W := Sum.elim (fun p => A p.1) (fun k => B (k.val+1))
  let t: E → W := Sum.elim (fun p => p.2.elim (B 0) A) (fun k => B k.val)
  let F: E → ℝ := Sum.elim (fun p => f p.1 p.2) (fun k => e (k.val+1))
  let M: E → ℝ := Sum.elim (fun p => m p.1 p.2) (fun k => r (k.val+1))
  have small: 0 ≤ H := Nat.zero_le _
  have gap (i: ↥Q) (j: Fin (H+1)) (h: L i.val+1 = j.val+1) :
      1 ≤ x i.val-c j.val := by rw [← Nat.succ.inj h]; linarith only [clear _ i.property (by omega)]
  have same (a: W → ℝ) (i: V) (hi: i ∉ Q): a (A i) = a (B (L i)) := by simp [A,hi]
  have verts (a: W → ℝ): ∑ i, a i = (∑ i ∈ Q, a (A i)) + ∑ k ∈ range (H+1), a (B k) := by
    rw [Fintype.sum_sum_type, Q.sum_subtype (p := fun i => i ∈ Q) (fun _ => Iff.rfl),
      ← Fin.sum_univ_eq_sum_range (fun k => a (B k)) (H+1)]
    congr 1
    · apply sum_congr rfl
      intro i _
      simp [A,i.property]
    apply sum_congr rfl
    intro k _
    simp [B,min_eq_left (show k.val ≤ H from Nat.le_of_lt_succ k.isLt)]
  have bundle (a: W → ℝ) (q: V → Option V → ℝ) (h:ℕ → ℝ) :
      (∑ j: E, (Sum.elim (fun p: V × Option V => q p.1 p.2)
        (fun k: Fin H => h (k.val+1)) j)*(a (s j)-a (t j))) =
        (∑ i, ∑ j: Option V, q i j*(a (A i)-j.elim (a (B 0)) (fun k => a (A k)))) +
          ∑ k ∈ range H, h (k+1)*(a (B (k+1))-a (B k)) := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type,
      ← Fin.sum_univ_eq_sum_range (fun k => h (k+1)*(a (B (k+1))-a (B k))) H]
    congr 1
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    cases j <;> rfl
  suffices claim: ∃ S: Stack N, IsBalanced S ∧ HasSingleBase S ∧ ∀ i, ∃ j, S.x j = Y i-P by
    obtain ⟨S,bal,one,h⟩ := claim
    exact ⟨S,bal,one,fun i => by simpa only [ay] using h (A i)⟩
  apply network s t F M Y U (B 0) T P
  · intro i
    cases i <;> exact Nat.succ_pos _
  · intro i
    cases i with
    | inl i => simp [U,B,(pos _ i.property).ne']
    | inr j =>
      change j.val+1=1 ↔ Sum.inr j = B 0
      rw [show B 0 = Sum.inr ⟨0,by omega⟩ by simp [B],Sum.inr.injEq,Fin.ext_iff]
      exact ⟨Nat.succ.inj,congrArg Nat.succ⟩
  · intro i j ne eq
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        exact apart i i.property j j.property (fun e => ne (congrArg Sum.inl (Subtype.ext e))) (Nat.succ.inj eq)
      | inr j => exact (gap _ _ eq).trans (le_abs_self _)
    | inr i =>
      cases j with
      | inl j => rw [abs_sub_comm]; exact (gap _ _ eq.symm).trans (le_abs_self _)
      | inr j => exact False.elim (ne (congrArg Sum.inr (Fin.ext (Nat.succ.inj eq))))
  · intro j
    cases j with
    | inl v =>
      obtain ⟨i,j⟩ := v
      have p := phys i j
      cases j <;> simpa only [s,t,F,M,Sum.elim_inl,Option.elim_none,Option.elim_some,
        ay,au,by' 0 small,bu 0 small,Nat.succ.injEq] using p
    | inr k =>
      have l := Nat.le_of_lt k.isLt
      have u: k.val+1 ≤ H := k.isLt
      simp only [s,t,F,M,Sum.elim_inr,by' _ l,by' _ u,bu _ l,bu _ u,imp_true_iff,true_and]
      exact extra _ k.isLt
  · intro a
    rw [verts a,show (∑ j, F j*(a (s j)-a (t j))) = _ from bundle a f e]
    exact force (fun i => a (A i)) (fun k => a (B k)) (same a)
  · intro a
    rw [verts (fun i => Y i*a i),show (∑ j, M j*(a (s j)-a (t j))) = _ from bundle a m r]
    have q: (∑ i ∈ Q, Y (A i)*a (A i)) = ∑ i ∈ Q, x i*a (A i) :=
      sum_congr rfl fun i hi => by rw [ay,if_pos hi]
    have z: (∑ k ∈ range (H+1), Y (B k)*a (B k)) = ∑ k ∈ range (H+1), c k*a (B k) :=
      sum_congr rfl fun k hk => by rw [by' k (Nat.le_of_lt_succ (mem_range.mp hk))]
    rw [q,z]
    exact torque (fun i => a (A i)) (fun k => a (B k)) (same a)
  · rw [by' _ small]
    exact room
  exact pay
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R2.lean#L3659-L3850 (via LTS Wiki)
-- Credit: @0thomas
set_option maxHeartbeats 1600000 in
/-- Place a new block below the original base with its right
endpoint at the original pressure point. -/
lemma deeper (S: Stack N) (hs: IsBalanced S) (one: HasSingleBase S) :
    ∃ T: Stack (N+1), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, S.x i + (1/2)/(1+N) ≤ T.x j := by
  obtain ⟨valid,F,p,nn,edge,mass,torque⟩ := hs
  obtain ⟨b,_,only⟩ := one
  let q := min (p b none) 0
  let z := q-1/2
  let P := q-(1/2)/(1+N)
  let V := Option (Fin N)
  let L: V → ℕ := fun i => i.elim 1 (fun j => S.layer j+1)
  let x: V → ℝ := fun i => i.elim z S.x
  let m := fun i j => F i j*p i j
  have act (i) (nz: F i none ≠ 0): p i none = q := by
    have e: i = b := only _ (edge _ _ nz).1
    subst i
    exact (min_eq_left (show p b none ≤ 0 from (edge _ _ nz).2.2)).symm
  have total: ∑ i, F i none = (N:ℝ) := by
    have h := size_force S.layer F (fun i => by rw [if_neg (show 0 < S.layer i from (valid.1 i).1).ne']; exact mass i)
    have z: (univ.filter fun i => S.layer i = 0) = ∅ :=
      filter_eq_empty_iff.mpr (fun i _ => (show 0 < S.layer i from (valid.1 i).1).ne')
    simpa [z] using h
  have first: ∑ i, m i none = N*q := by
    rw [← total,sum_mul]
    apply sum_congr rfl
    intro i _
    by_cases h: F i none = 0
    · simp [m,h]
    simp [m,act i h]
  have claim: ∃ T: Stack (N+1), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i: V, ∃ j, T.x j = x i-P := by
    apply network (fun a: Fin N × V => some a.1) Prod.snd
      (fun a => F a.1 a.2) (fun a => m a.1 a.2) x L none (z+N*q) P
    · intro i
      cases i with
      | none => exact Nat.zero_lt_one
      | some i => exact Nat.succ_pos _
    · intro i
      cases i with
      | none => simp [L]
      | some i => simp [L,(show 0 < S.layer i from (valid.1 i).1).ne']
    · intro i j ne e
      cases i <;> cases j <;> simp only [L,Option.elim_none,Option.elim_some] at e
      · exact False.elim (ne rfl)
      · rename_i j
        have := (valid.1 j).1
        omega
      · rename_i i
        have := (valid.1 i).1
        omega
      exact valid.2 _ _ (fun h => ne (congrArg some h)) (Nat.succ.inj e)
    · rintro ⟨i,j⟩
      change 0 ≤ F i j ∧ (F i j ≠ 0 → S.layer i+1 = L j+1) ∧
        |F i j*S.x i-m i j| ≤ F i j/2 ∧ |F i j*x j-m i j| ≤ F i j/2
      by_cases h: F i j = 0
      · simp [h,m]
      obtain ⟨e,hi,hj⟩ := edge i j h
      have arm (y:ℝ) (hy: p i j ∈ Set.Icc (y-1/2) (y+1/2)) :
          |F i j*y-m i j| ≤ F i j/2 := by
        dsimp only [m]
        rw [abs_le]
        constructor <;> linarith only [mul_le_mul_of_nonneg_left hy.1 (nn i j),
          mul_le_mul_of_nonneg_left hy.2 (nn i j)]
      refine ⟨nn i j,fun _ => ?_,arm _ hi,arm _ ?_⟩
      · cases j <;> exact congrArg Nat.succ e
      cases j with
      | some j => exact hj
      | none =>
        change p i none ∈ Set.Icc (q-1/2-1/2) (q-1/2+1/2)
        rw [act i h]
        constructor <;> linarith
    · intro a
      rw [Fintype.sum_prod_type,Fintype.sum_option]
      have h := matrix_accounts F (fun i => a (some i)) (a none)
      have e: ∀ j: V, j.elim (a none) (fun i => a (some i)) = a j := by
        intro j; cases j <;> rfl
      simp only [mass,add_sub_cancel_right,one_mul,e,total] at h
      simp only [Nat.cast_add,Nat.cast_one]
      linarith only [h]
    · intro a
      rw [Fintype.sum_prod_type,Fintype.sum_option]
      have h := matrix_accounts m (fun i => a (some i)) (a none)
      have e: ∀ j: V, j.elim (a none) (fun i => a (some i)) = a j := by
        intro j; cases j <;> rfl
      have t (i): ∑ j, m i j = S.x i + ∑ k, m k (some i) := torque i
      simp only [t,add_sub_cancel_right,e,first] at h
      simp only [x,Option.elim_none,Option.elim_some]
      linarith only [h]
    · simp only [Nat.cast_add,Nat.cast_one,x,Option.elim_none,z,abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) N]
    · have hp: (0:ℝ) < 1+N := by positivity
      simp only [P,z,Nat.cast_add,Nat.cast_one]
      have e := div_mul_cancel₀ ((1:ℝ)/2) hp.ne'
      linarith only [e]
  obtain ⟨T,bt,st,hit⟩ := claim
  refine ⟨T,bt,st,fun i => ?_⟩
  obtain ⟨j,hj⟩ := hit (some i)
  refine ⟨j,?_⟩
  rw [hj]
  simp only [x,Option.elim_some,P]
  linarith only [show q ≤ 0 from min_le_right _ _]

set_option maxHeartbeats 1500000 in
/-- Use one additional label to support an arbitrary set of active
vertices whenever the terminal resultants fit a unit interval. -/
lemma pack_one (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (u: Fin N) (c P:ℝ)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (live: 0 < L u)
    (cap: ∀ i, |m i none-f i none*c| ≤ f i none/2)
    (pay: c+(∑ i, m i none) ≤ (1+∑ i, f i none)*P) :
    let n := N - (univ.filter fun i => L i = 0).card + 1
    ∃ (S: Stack n) (i: Fin n), IsBalanced S ∧ HasSingleBase S ∧ x u-P ≤ S.x i := by
  intro n
  let Q := univ.filter (fun i => L i ≠ 0)
  have active (i): i ∈ Q ↔ L i ≠ 0 := by simp [Q]
  have count: (n:ℝ) = 1+∑ i, f i none := by
    unfold n
    rw [size_force L f mass,Nat.cast_succ,add_comm]
  let T := c+∑ i, m i none
  let z := fun i => if i ∈ Q then x i else c
  have phys (i j): 0 ≤ f i j ∧ (f i j ≠ 0 → L i = j.elim 0 L + 1) ∧
        |f i j*z i-m i j| ≤ f i j/2 ∧ |f i j*j.elim c z-m i j| ≤ f i j/2 := by
    by_cases h: f i j = 0
    · have a := out i j
      simp only [h,zero_mul] at a
      simp only [h,zero_mul]
      exact ⟨le_rfl,fun g => (g rfl).elim,a,a⟩
    obtain ⟨l,t⟩ := (contact i j).2 h
    have e: z i = x i := if_pos ((active _).mpr (by omega))
    rw [e]
    refine ⟨(contact i j).1,fun _ => ?_,out i j,?_⟩
    · cases j <;> exact l
    cases j with
    | none => rw [Option.elim_none,abs_sub_comm]; exact cap i
    | some j =>
      have lj: 0 < L j := t.resolve_left (by simp)
      rw [Option.elim_some,show z j=x j from if_pos ((active j).mpr lj.ne'),abs_sub_comm]
      exact inc j i
  have counts (a: Fin N → ℝ): ∑ i, ((∑ j, f i j)-(∑ j, f j (some i)))*a i =
      ∑ i ∈ Q, a i := by
    simp [Q,sum_filter,mass,ite_mul]
  have weights (a: Fin N → ℝ): ∑ i, ((∑ j, m i j)-(∑ j, m j (some i)))*a i =
      ∑ i ∈ Q, x i*a i := by
    rw [show Q = univ.filter (fun i => L i ≠ 0) from rfl,sum_filter]
    apply sum_congr rfl
    intro i _
    have hi := eq i
    simp only [sum_sub_distrib,← sum_mul,mass] at hi
    by_cases zero: L i = 0
    · rw [if_neg (not_not.mpr zero)]
      rw [if_pos zero] at hi
      rw [show (∑ j, m i j)-(∑ j, m j (some i)) = 0 by linarith only [hi],zero_mul]
    rw [if_pos zero]
    rw [if_neg zero] at hi
    rw [show (∑ j, m i j)-(∑ j, m j (some i)) = x i by linarith only [hi]]
  have room: |n*c-T| ≤ (n:ℝ)/2 := by
    have h := abs_sum_le_sum_abs (fun i => m i none-f i none*c) univ
    have le := h.trans (sum_le_sum (fun i _ => cap i))
    rw [sum_sub_distrib,← sum_mul,show (∑ i, f i none/2) = (∑ i, f i none)/2 by
      simp only [div_eq_mul_inv,← sum_mul]] at le
    rw [count,show (1+∑ i, f i none)*c-T =
        (∑ i, f i none)*c-(∑ i, m i none) by unfold T; ring,abs_sub_comm]
    linarith only [le]
  have claim: ∃ S: Stack n, IsBalanced S ∧ HasSingleBase S ∧
       ∀ i, ∃ j, S.x j = z i-P := by
    apply fuse L Q 0 f m (fun _ => 0) (fun _ => 0) x (fun _ => c) T P
      (fun i hi => by rw [active] at hi; omega)
      (fun i hi => Nat.pos_of_ne_zero ((active i).mp hi))
      (fun i hi j _ ne => apart i j ne (Nat.pos_of_ne_zero ((active i).mp hi)))
      (fun i hi eq => by rw [active] at hi; omega)
      phys (fun k hk => by omega) _ _ room (by rw [count]; exact pay)
    · intro a b _
      rw [matrix_accounts,counts,count]
      simp only [range_zero,sum_empty,add_zero,sum_range_succ]
      ring
    intro a b _
    rw [matrix_accounts,weights]
    simp only [range_zero,sum_empty,add_zero,sum_range_succ,T]
    ring
  obtain ⟨S,bal,one,hit⟩ := claim
  obtain ⟨j,hj⟩ := hit u
  exact ⟨S,j,bal,one,by rw [hj,show z u=x u from if_pos ((active u).mpr live.ne')]⟩


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R2.lean#L3962-L4013 (via LTS Wiki)
-- Credit: @0thomas
section
variable {V E: Type} [Fintype V] [Fintype E]

/-- Nonnegative representation in the cone of finitely many vectors. -/
lemma conic (v: E → V → ℝ) (u: V → ℝ)
    (test: ∀ a: V → ℝ, (∀ e, 0 ≤ ∑ i, v e i*a i) → 0 ≤ ∑ i, u i*a i) :
    ∃ f: E → ℝ, (∀ e, 0 ≤ f e) ∧ ∀ i, ∑ e, v e i*f e = u i := by
  classical
  let J := (V → ℝ) × (E → ℝ)
  let A := fun (y: J) e => (∑ i, v e i*y.1 i)-y.2 e
  let C := fun (y: J) => ∑ i, u i*y.1 i
  let valid := fun y: J => ∀ e, 0 ≤ y.2 e
  let mix := fun (r:ℝ) (y: J) (s:ℝ) (z: J) =>
    ((fun i => r*y.1 i+s*z.1 i),fun e => r*y.2 e+s*z.2 e)
  have comb: ∀ r y s z, 0 ≤ r → valid y → 0 ≤ s → valid z →
      valid (mix r y s z) ∧ C (mix r y s z) ≤ r*C y+s*C z ∧
        ∀ e, A (mix r y s z) e = r*A y e+s*A z e := by
    intro r y s z p hy q hz
    have eq (a: V → ℝ): ∑ i, a i*(r*y.1 i+s*z.1 i) =
        r*(∑ i, a i*y.1 i)+s*(∑ i, a i*z.1 i) := by
      simp only [mul_add,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    exact ⟨fun e => add_nonneg (mul_nonneg p (hy e)) (mul_nonneg q (hz e)),
      (eq u).le,fun e => by simp only [A,mix,eq]; ring⟩
  have zero: ∀ y, valid y → (∀ e ∈ univ, A y e = 0) → 0 ≤ C y := by
    intro y h he
    exact test y.1 fun e => (h e).trans_eq (sub_eq_zero.mp (he e (mem_univ _))).symm
  let d:ℝ → V → J := fun r i => (fun j => if i = j then r else 0, fun _ => 0)
  let b: E → J := fun e => (fun _ => 0,fun j => if e = j then 1 else 0)
  let R := univ.image (d 1) ∪ univ.image (d (-1)) ∪ univ.image b
  have vr: ∀ y ∈ R, valid y := by
    intro y hy
    simp only [R,mem_union,mem_image,mem_univ,true_and] at hy
    rcases hy with (⟨i,rfl⟩|⟨i,rfl⟩)|⟨e,rfl⟩
    · exact fun _ => le_rfl
    · exact fun _ => le_rfl
    intro j
    simp only [b]
    split <;> norm_num
  obtain ⟨f,h⟩ := separate univ A C mix valid comb zero R vr
  refine ⟨f,?_,?_⟩
  · intro e
    have z := h (b e) (mem_union_right _ (mem_image_of_mem b (mem_univ e)))
    simpa [A,C,b,ite_mul] using z
  intro i
  have pos := h (d 1 i)
    (mem_union_left _ (mem_union_left _ (mem_image_of_mem (d 1) (mem_univ i))))
  have neg := h (d (-1) i)
    (mem_union_left _ (mem_union_right _ (mem_image_of_mem (d (-1)) (mem_univ i))))
  simp [A,C,d,mul_ite] at pos neg
  exact le_antisymm pos neg
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R2.lean#L4660-L4666 (via LTS Wiki)
-- Credit: @0thomas
lemma affine_high (l r x a b c d:ℝ)
    (lo: l ≤ x) (hi: x ≤ r) (first: a+b*l ≤ c+d*l) (last: a+b*r ≤ c+d*r) :
    a+b*x ≤ c+d*x := by
  rcases le_total b d with h|h
  · linarith only [first,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr lo)]
  linarith only [last,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hi)]


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R2.lean#L4877-L5164 (via LTS Wiki)
-- Credit: @0thomas
/-- On a chord of a quadratic sublevel set one need only move
until the square of the horizontal distance reaches the initial
deficit. -/
lemma chord (W X u z v y:ℝ)
    (deficit: 0 ≤ u^2+W*z-(X+W)*u)
    (fits: v^2+W*y-(X+W)*v ≤ 0) :
    ∃ t:ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      let a := (1-t)*u+t*v
      let b := (1-t)*z+t*y
      a^2+W*b-(X+W)*a ≤ 0 ∧ (u-a)^2 ≤ u^2+W*z-(X+W)*u := by
  let D := u^2+W*z-(X+W)*u
  by_cases h: (u-v)^2 ≤ D
  · exact ⟨1,zero_le_one,le_rfl,by simpa using And.intro fits h⟩
  let t := D/(u-v)^2
  have p := lt_of_le_of_lt deficit (lt_of_not_ge h)
  have nn: 0 ≤ t := div_nonneg deficit p.le
  have le: t ≤ 1 := (div_le_one p).mpr (le_of_not_ge h)
  have eq: t*(u-v)^2 = D := div_mul_cancel₀ _ p.ne'
  refine ⟨t,nn,le,?_⟩
  dsimp only
  constructor
  · have de: ((1-t)*u+t*v)^2+W*((1-t)*z+t*y)-(X+W)*((1-t)*u+t*v) =
        (1-t)*(D-t*(u-v)^2) + t*(v^2+W*y-(X+W)*v) := by unfold D; ring
    rw [de,eq,sub_self,mul_zero,zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos nn fits
  rw [show (u-((1-t)*u+t*v))^2 = t*(t*(u-v)^2) by ring,eq]
  exact mul_le_of_le_one_left deficit le

set_option maxHeartbeats 1500000 in
/-- Weighted interpolation loses at most 1/(4M) in total moment
relative to the one-sided price, where M = W+1. -/
lemma quarter (W X P u q a p:ℝ)
    (pos: 0 < W) (pu: 0 < u) (small: u ≤ W) (pa: 0 < a)
    (pay: (W+1)*(q-1)+u+1/2 ≤ (W+1)*P)
    (fit: a^2+W*(a*p)-(X+W)*a ≤ 0)
    (near: (u-a)^2 ≤ u^2+W*(u*q)-(X+W)*u) :
    X+p-1/2 ≤ (W+1)*P+1/(4*(W+1)) := by
  let M := W+1
  let E := W*q+u-X-W
  have mp: 0 < M := by unfold M; linarith
  have ip: 0 < 4*M := by positivity
  have high: W*p+a ≤ X+W := by
    apply le_of_mul_le_mul_left _ pa
    linarith only [fit]
  have low: W*(X+p-1/2-(W+1)*P) ≤ (u-a)-M*E := by
    unfold E M
    linarith only [high,mul_le_mul_of_nonneg_left pay pos.le]
  have c: (u-a)-M*E ≤ W/(4*M) := by
    rw [le_div_iff₀ ip]
    apply le_of_mul_le_mul_left _ pu
    have d: (u-a)^2 ≤ u*E := by unfold E; linarith only [near]
    linarith only [sq_nonneg (2*M*(u-a)-u),mul_le_mul_of_nonneg_left d (sq_nonneg M),
      mul_le_mul_of_nonneg_left small pu.le]
  have z := low.trans c
  rw [← sub_le_iff_le_add']
  apply le_of_mul_le_mul_left _ pos
  rw [mul_one_div]
  exact z

set_option maxHeartbeats 1500000 in
/-- Contact forces and first moments form a convex set when the
centres are held fixed. This includes zero-width contacts. -/
lemma blend (L: Fin N → ℕ) (x: Fin N → ℝ)
    (f m g z: Fin N → Option (Fin N) → ℝ)
    (t:ℝ) (p: 0 ≤ t) (q: t ≤ 1) :
    let valid := fun (F M: Fin N → Option (Fin N) → ℝ) =>
      (∀ i j, 0 ≤ F i j ∧ (F i j ≠ 0 →
        L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j))) ∧
      (∀ i, ∑ j, F i j = (if L i = 0 then 0 else 1) + ∑ k, F k (some i)) ∧
      (∀ i j, |F i j*x i-M i j| ≤ F i j/2) ∧
      (∀ i k, |M k (some i)-F k (some i)*x i| ≤ F k (some i)/2) ∧
      (∀ i, (∑ j, (F i j*x i-M i j)) + (∑ k, (M k (some i)-F k (some i)*x i)) = 0)
    valid f m → valid g z →
    valid (fun i j => (1-t)*f i j+t*g i j) (fun i j => (1-t)*m i j+t*z i j) := by
  rintro valid ⟨cf,mf,of',if',ef⟩ ⟨cg,mg,og,ig,eg⟩
  have pq: 0 ≤ 1-t := sub_nonneg.mpr q
  have arm (r a w b y:ℝ) (u: |r*y-a| ≤ r/2) (v: |w*y-b| ≤ w/2) :
      |((1-t)*r+t*w)*y-((1-t)*a+t*b)| ≤ ((1-t)*r+t*w)/2 := by
    rw [show ((1-t)*r+t*w)*y-((1-t)*a+t*b) = (1-t)*(r*y-a)+t*(w*y-b) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg pq,abs_of_nonneg p]
    linarith only [mul_le_mul_of_nonneg_left u pq,mul_le_mul_of_nonneg_left v p]
  refine ⟨?_,?_,fun i j => arm _ _ _ _ _ (of' i j) (og i j),?_,?_⟩
  · intro i j
    refine ⟨add_nonneg (mul_nonneg pq (cf i j).1) (mul_nonneg p (cg i j).1),fun nz => ?_⟩
    by_cases h: f i j = 0
    · exact (cg i j).2 fun e => nz (by simp [h,e])
    exact (cf i j).2 h
  · intro i
    simp only [sum_add_distrib,← mul_sum,mf,mg]
    ring
  · intro i k
    rw [abs_sub_comm]
    have a := if' i k
    have b := ig i k
    rw [abs_sub_comm] at a b
    exact arm _ _ _ _ _ a b
  intro i
  have a := ef i
  have b := eg i
  simp only [sum_sub_distrib,← sum_mul,sum_add_distrib,← mul_sum] at a b ⊢
  linear_combination (1-t)*a+t*b

lemma moments_total (L: Fin N → ℕ) (x: Fin N → ℝ)
    (f m: Fin N → Option (Fin N) → ℝ)
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i)-f k (some i)*x i)) = 0) :
    (∑ i, m i none) = ∑ i, if L i=0 then 0 else x i := by
  have total := matrix_accounts m (fun _ => 1) 0
  have a (i): (∑ j, m i j)-(∑ j, m j (some i)) = if L i=0 then 0 else x i := by
    have b := eq i
    simp only [sum_sub_distrib,← sum_mul,mass,add_mul,ite_mul,zero_mul,one_mul] at b
    linarith only [b]
  simp only [a,mul_one,mul_zero,sub_zero] at total
  simpa [Fintype.sum_option] using total

set_option maxHeartbeats 1500000 in
/-- With two terminals the unit-span test is one convex quadratic
inequality on the right force and moment alone. -/
lemma pair_metric (L: Fin N → ℕ) (x: Fin N → ℝ)
    (r l: Fin N) (f m: Fin N → Option (Fin N) → ℝ)
    (pair: ∀ i, L i=1 ↔ i=r ∨ i=l) (sep: x l+1 ≤ x r)
    (ct: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i-m i j| ≤ f i j/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i)-f k (some i)*x i)) = 0) :
    let W := ((N-(univ.filter fun i => L i = 0).card:ℕ):ℝ)
    let X := ∑ i, if L i=0 then 0 else x i
    let u := f r none
    let z := m r none
    let q := z/u
    0 < u ∧ u < W ∧
    (u^2+W*z-(X+W)*u ≤ 0 ↔
      ∀ i, |m i none-f i none*(q-1/2)| ≤ f i none/2) ∧
    (∀ c, (∀ i, |m i none-f i none*c| ≤ f i none/2) → u^2+W*z-(X+W)*u ≤ 0) ∧
    ((∀ i, m i none ≤ f i none/2) →
      (W+1)*(q-1)+u+1/2 ≤ ∑ i, max (m i none) (-(f i none/2))) := by
  intro W X u z q
  have act (i) (p: L i = 1): 0 < f i none := by
    have off (j): f i (some j) = 0 := by
      by_contra nz
      obtain ⟨le,t⟩ := (ct i _).2 nz
      simp only [supportLayer,reduceCtorEq,false_or] at le t
      omega
    have e := mass i
    simp only [Fintype.sum_option,off,sum_const_zero,add_zero,p,one_ne_zero,if_false] at e
    rw [e]
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun k _ => (ct k _).1)
  have pu: 0 < u := act r ((pair r).mpr (Or.inl rfl))
  have pv := act l ((pair l).mpr (Or.inr rfl))
  have qr: u*q = z := mul_div_cancel₀ _ pu.ne'
  have rlim: x r-1/2 ≤ q := (le_div_iff₀ pu).mpr (by
    change (x r-1/2)*f r none ≤ m r none
    linarith only [(abs_le.mp (out r none)).2])
  have llim: m l none ≤ f l none*q := by
    linarith only [(abs_le.mp (out l none)).1,
      mul_le_mul_of_nonneg_left (show x l+1/2 ≤ q by linarith only [sep,rlim]) pv.le]
  have singles (i) (hi: i ≠ r) (hj: i ≠ l): f i none = 0 ∧ m i none = 0 := by
    have h: f i none = 0 := by
      by_contra no
      exact ((pair i).mp ((ct i none).2 no).1).elim hi hj
    exact ⟨h,by simpa [h] using out i none⟩
  have ne: r ≠ l := by
    intro e
    rw [e] at sep
    linarith
  have total (b: Fin N → ℝ) (off: ∀ i, i ≠ r → i ≠ l → b i=0) :
      ∑ i, b i = b r+b l := by
    rw [← sum_subset (subset_univ ({r,l}: Finset (Fin N))) (by
      intro i _ h
      simp only [mem_insert,mem_singleton,not_or] at h
      exact off i h.1 h.2),sum_pair ne]
  have w: W = u+f l none := (size_force L f mass).symm.trans
    (total (fun i => f i none) fun i a b => (singles i a b).1)
  have xx: X = z+m l none := (moments_total L x f m mass eq).symm.trans
    (total (fun i => m i none) fun i a b => (singles i a b).2)
  have cond: u^2+W*z-(X+W)*u ≤ 0 ↔ f l none*(q-1) ≤ m l none := by
    rw [w,xx,← qr]
    have cmp: u*(f l none*(q-1)) ≤ u*m l none ↔ f l none*(q-1) ≤ m l none :=
      mul_le_mul_iff_right₀ pu
    rw [← cmp]
    constructor <;> intro H <;> linarith only [H]
  refine ⟨pu,by linarith only [w,pv],?_,?_,?_⟩
  · rw [cond]
    constructor
    · intro H i
      by_cases a: i=r
      · subst i
        change |z-u*(q-1/2)| ≤ u/2
        rw [abs_le]
        constructor <;> linarith only [qr,pu]
      by_cases b: i=l
      · subst i
        rw [abs_le]
        constructor <;> linarith only [H,llim]
      simp [(singles i a b).1,(singles i a b).2]
    intro H
    linarith only [(abs_le.mp (H l)).1]
  · intro c arm
    have hr: z-u*c ≤ u/2 := (abs_le.mp (arm r)).2
    have low: q ≤ c+1/2 := le_of_mul_le_mul_left (by linarith only [qr,hr]) pu
    rw [cond]
    linarith only [mul_le_mul_of_nonneg_left low pv.le,(abs_le.mp (arm l)).1]
  intro cap
  have high: q ≤ 1/2 := (div_le_iff₀ pu).mpr (by
    change m r none ≤ (1/2)*f r none
    linarith only [cap r])
  rw [total _ (fun i a b => by simp [(singles i a b).1,(singles i a b).2]),w]
  have ar: z ≤ max (m r none) (-(f r none/2)) := le_max_left _ _
  have al := le_max_right (m l none) (-(f l none/2))
  linarith only [ar,al,qr,high,mul_le_mul_of_nonneg_left high pv.le]

set_option maxHeartbeats 2400000 in
/-- Any reassignment of reactions on the fixed geometry that fits one
unit interval suffices. There is no cost restriction on the witness.
Interpolating with the original forces attains the full price using
a new base and one more harmonic step. -/
lemma rebalance (L: Fin N → ℕ) (x: Fin N → ℝ)
    (r l k: Fin N) (f m g z: Fin N → Option (Fin N) → ℝ) (P:ℝ)
    (pair: ∀ i, L i=1 ↔ i=r ∨ i=l) (sep: x l+1 ≤ x r)
    (apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (live: 0 < L k) :
    let a := N-(univ.filter fun i => L i = 0).card
    let W := (a:ℝ)
    let X := ∑ i, if L i=0 then 0 else x i
    let valid := fun (F M: Fin N → Option (Fin N) → ℝ) =>
      (∀ i j, 0 ≤ F i j ∧ (F i j ≠ 0 →
        L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j))) ∧
      (∀ i, ∑ j, F i j = (if L i = 0 then 0 else 1) + ∑ j, F j (some i)) ∧
      (∀ i j, |F i j*x i-M i j| ≤ F i j/2) ∧
      (∀ i k, |M k (some i)-F k (some i)*x i| ≤ F k (some i)/2) ∧
      (∀ i, (∑ j, (F i j*x i-M i j)) + (∑ k, (M k (some i)-F k (some i)*x i)) = 0)
    valid f m → valid g z →
    (∀ i, m i none ≤ f i none/2) →
    (∑ i, max (m i none) (-(f i none/2))) ≤ (W+1)*P →
    (g r none)^2+W*z r none-(X+W)*g r none ≤ 0 →
    ∃ (S: Stack (a+2)) (i: Fin (a+2)), IsBalanced S ∧ HasSingleBase S ∧
      x k-P < S.x i := by
  intro a W X valid h hc cap price fit
  obtain ⟨cf,mf,fo,fi,fe⟩ := h
  obtain ⟨pu,small,old,_,fee⟩ := pair_metric L x r l f m pair sep cf mf fo fe
  have pos: 0 < W := pu.trans small
  have Xle: X ≤ (W+1)*P := by
    rw [show X = ∑ i, m i none from (moments_total L x f m mf fe).symm]
    exact (sum_le_sum (fun i _ => le_max_left (m i none) (-(f i none/2)))).trans price
  let G := fun u Z:ℝ => u^2+W*Z-(X+W)*u
  have move: ∃ (F M: Fin N → Option (Fin N) → ℝ), valid F M ∧
      G (F r none) (M r none) ≤ 0 ∧
      X + M r none/F r none - 1/2 ≤ (W+1)*P+1/(4*(W+1)) := by
    by_cases fine: G (f r none) (m r none) ≤ 0
    · have lo: m r none/f r none ≤ 1/2 :=
        (div_le_iff₀ pu).mpr (by linarith only [cap r])
      have extra: 0 < 1/(4*(W+1)) := by positivity
      exact ⟨f,m,⟨cf,mf,fo,fi,fe⟩,fine,by linarith only [lo,extra,Xle]⟩
    obtain ⟨t,nn,le,yes,near⟩ := chord W X (f r none) (m r none) (g r none) (z r none)
      (le_of_not_ge fine) fit
    let F := fun i j => (1-t)*f i j+t*g i j
    let M := fun i j => (1-t)*m i j+t*z i j
    have mix: valid F M := blend L x f m g z t nn le ⟨cf,mf,fo,fi,fe⟩ hc
    have pos': 0 < F r none := (pair_metric L x r l F M pair sep mix.1 mix.2.1
      mix.2.2.1 mix.2.2.2.2).1
    refine ⟨F,M,mix,yes,?_⟩
    apply quarter W X P (f r none) (m r none/f r none) _ _ pos pu small.le pos'
      ((fee cap).trans price)
    · rw [mul_div_cancel₀ _ pos'.ne']
      exact yes
    rw [mul_div_cancel₀ _ pu.ne']
    exact near
  obtain ⟨F,M,⟨c,w,o,i,e⟩,ok,pay⟩ := move
  have arms := (pair_metric L x r l F M pair sep c w o e).2.2.1.mp ok
  let d := (1/(4*(W+1)))/(W+1)
  have pd: 0 < W+1 := by positivity
  have cost: M r none/F r none-1/2+(∑ i, M i none) ≤ (1+∑ i, F i none)*(P+d) := by
    rw [size_force L F w,moments_total L x F M w e]
    change M r none/F r none-1/2+X ≤ (1+W)*(P+d)
    rw [add_comm 1 W,mul_add,show (W+1)*d = 1/(4*(W+1)) from mul_div_cancel₀ _ pd.ne']
    linarith only [pay]
  obtain ⟨S,j,bs,os,hj⟩ := pack_one L F M x k _ (P+d) c w o i e apart live arms cost
  obtain ⟨T,bt,ot,hit⟩ := deeper S bs os
  obtain ⟨v,hv⟩ := hit j
  have gain: d < (1/2)/(1+(↑(a+1:ℕ):ℝ)) := by
    rw [Nat.cast_add,Nat.cast_one]
    change d < (1/2)/(1+(W+1))
    unfold d
    field_simp
    linarith only [pos,sq_nonneg W]
  exact ⟨T,v,bt,ot,by linarith only [gain,hj,hv]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R2.lean#L5264-L5363 (via LTS Wiki)
-- Credit: @0thomas
section
variable {V E: Type} [Fintype V] [Fintype E]

lemma cost_cone (v: E → V → ℝ) (u: V → ℝ) (c: E → ℝ) (M:ℝ)
    (test: ∀ (a: V → ℝ) (r:ℝ), 0 ≤ r →
      (∀ e, ∑ i, v e i*a i ≤ c e*r) → ∑ i, u i*a i ≤ M*r) :
    ∃ f: E → ℝ, (∀ e, 0 ≤ f e) ∧ (∀ i, ∑ e, v e i*f e = u i) ∧ ∑ e, c e*f e ≤ M := by
  let w: Option E → Option V → ℝ := fun e => e.elim
    (fun i => i.elim 1 (fun _ => 0))
    (fun j i => i.elim (c j) (fun k => -v j k))
  let t: Option V → ℝ := fun i => i.elim M (fun j => -u j)
  have suff (b: Option V → ℝ) (good: ∀ e, 0 ≤ ∑ i, w e i*b i): 0 ≤ ∑ i, t i*b i := by
    have pos: 0 ≤ b none := by simpa [Fintype.sum_option,w] using good none
    have arms (e: E): (∑ i, v e i*b (some i)) ≤ c e*b none := by
      have z := good (some e)
      simp only [Fintype.sum_option,w,Option.elim_some,Option.elim_none,neg_mul,sum_neg_distrib] at z
      linarith only [z]
    have r := test (fun i => b (some i)) _ pos arms
    simp only [Fintype.sum_option,t,Option.elim_some,Option.elim_none,neg_mul,sum_neg_distrib]
    linarith only [r]
  obtain ⟨f,nn,repr⟩ := conic w t suff
  refine ⟨fun e => f (some e),fun e => nn _,?_,?_⟩
  · intro i
    simpa [Fintype.sum_option,t,w] using repr (some i)
  have h := repr none
  simp only [Fintype.sum_option,t,w,Option.elim_some,Option.elim_none,one_mul] at h
  exact (le_add_of_nonneg_left (nn none)).trans_eq h

set_option maxHeartbeats 1500000 in
lemma virtual_cost (s: E → V) (t: E → Option V) (p c: E → ℝ)
    (w z: V → ℝ) (M:ℝ)
    (test: ∀ (b a: V → ℝ) (r:ℝ), 0 ≤ r →
      (∀ e, b (s e)+a (s e)*p e ≤ (t e).elim 0 b+(t e).elim 0 a*p e+c e*r) →
      ∑ i, (w i*b i+z i*a i) ≤ M*r) :
    ∃ f: E → ℝ, (∀ e, 0 ≤ f e) ∧
      (∀ b: V → ℝ, ∑ e, f e*(b (s e)-(t e).elim 0 b) = ∑ i, w i*b i) ∧
      (∀ a: V → ℝ, ∑ e, f e*p e*(a (s e)-(t e).elim 0 a) = ∑ i, z i*a i) ∧
      ∑ e, c e*f e ≤ M := by
  classical
  let I := V ⊕ V
  let d := fun (e: E) (i: V) => (if s e=i then (1:ℝ) else 0)-(if t e=some i then 1 else 0)
  let v: E → I → ℝ := fun e => Sum.elim (d e) (fun i => p e*d e i)
  let u: I → ℝ := Sum.elim w z
  have act (e: E) (g: V → ℝ): ∑ i, d e i*g i = g (s e)-(t e).elim 0 g := by
    cases he: t e <;> simp [d,he,sub_mul,sum_sub_distrib,ite_mul]
  have work (e: E) (g: I → ℝ): ∑ i, v e i*g i =
      g (.inl (s e))-(t e).elim 0 (fun i => g (.inl i))+
        p e*(g (.inr (s e))-(t e).elim 0 (fun i => g (.inr i))) := by
    rw [Fintype.sum_sum_type]
    simp only [v,Sum.elim_inl,Sum.elim_inr,mul_assoc,← mul_sum]
    rw [act e (fun i => g (.inl i)), act e (fun i => g (.inr i))]
  have good (g: I → ℝ) (r:ℝ) (nn: 0 ≤ r)
      (h: ∀ e, ∑ i, v e i*g i ≤ c e*r): ∑ i, u i*g i ≤ M*r := by
    rw [Fintype.sum_sum_type,← sum_add_distrib]
    apply test (fun i => g (.inl i)) (fun i => g (.inr i)) r nn
    intro e
    have := h e
    rw [work] at this
    linarith only [this]
  obtain ⟨f,nn,repr,cost⟩ := cost_cone v u c M good
  have total (g: I → ℝ): ∑ e, f e*(g (.inl (s e))-(t e).elim 0 (fun i => g (.inl i))+
        p e*(g (.inr (s e))-(t e).elim 0 (fun i => g (.inr i)))) =
      (∑ i: V, w i*g (.inl i))+(∑ i: V, z i*g (.inr i)) := by
    have h: (∑ i, u i*g i) = (∑ i: V, w i*g (.inl i))+(∑ i: V, z i*g (.inr i)) :=
      Fintype.sum_sum_type _
    rw [← h]
    simp only [← work,← repr,mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have nil (j: Option V): j.elim (0:ℝ) (fun _ => 0) = 0 := by cases j <;> rfl
  refine ⟨f,nn,fun b => ?_,fun a => ?_,cost⟩
  · simpa [nil] using total (Sum.elim b (fun _ => 0))
  simpa only [Sum.elim_inl,Sum.elim_inr,nil,sub_zero,zero_add,mul_zero,
    sum_const_zero,mul_assoc] using total (Sum.elim (fun _ => 0) a)
end

section
variable {N:ℕ} {E: Type} [Fintype E]

lemma transfer_cost (s: E → Fin N) (t: E → Option (Fin N)) (f: E → ℝ)
    (w: Fin N → ℝ)
    (eq: ∀ a: Fin N → ℝ, ∑ e, f e*(a (s e)-(t e).elim 0 a) = ∑ i, w i*a i) :
    let F := fun i j => ∑ e, if s e = i ∧ t e = j then f e else 0
    ∀ i, ∑ j, F i j = w i + ∑ k, F k (some i) := by
  intro F i
  have a := eq (fun j => if j=i then 1 else 0)
  have sw (e): ∑ j, (if s e=i ∧ t e=j then f e else 0) = if s e=i then f e else 0 := by
    by_cases h: s e=i <;> simp [h]
  have tw (e): ∑ k, (if s e=k ∧ t e=some i then f e else 0) =
      if t e=some i then f e else 0 := by
    by_cases h: t e=some i <;> simp [h]
  have b (e): (t e).elim (0:ℝ) (fun j => if j=i then 1 else 0) =
      if t e=some i then 1 else 0 := by cases z: t e <;> simp
  simp only [b,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,ite_true] at a
  unfold F
  rw [sum_comm (f := fun j e => if s e=i ∧ t e=j then f e else 0),
    sum_comm (f := fun k e => if s e=k ∧ t e=some i then f e else 0)]
  simp only [sw,tw]
  linarith only [a]

end

def Balance (L : Fin N → ℕ) (x : Fin N → ℝ)
    (F M : Fin N → Option (Fin N) → ℝ) : Prop :=
      (∀ i j, 0 ≤ F i j ∧ (F i j ≠ 0 →
        L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j))) ∧
      (∀ i, ∑ j, F i j = (if L i = 0 then 0 else 1) + ∑ k, F k (some i)) ∧
      (∀ i j, |F i j*x i-M i j| ≤ F i j/2) ∧
      (∀ i k, |M k (some i)-F k (some i)*x i| ≤ F k (some i)/2) ∧
      (∀ i, (∑ j, (F i j*x i-M i j)) + (∑ k, (M k (some i)-F k (some i)*x i)) = 0)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R2.lean#L1250-L1389 (via LTS Wiki)
-- Credit: @0thomas
/- Adapt the collapse calculation, retaining the original moments and
the bounding certificate at the rightmost base. -/
set_option maxHeartbeats 1500000 in
lemma peel (S: Stack N) (bal: IsBalanced S)
    (b: Fin N) (hb: S.layer b = 1) (right: ∀ j, S.layer j = 1 → S.x j ≤ S.x b) :
    let L := fun i => S.layer i - 1
    ∃ (f m : Fin N → Option (Fin N) → ℝ) (e : Fin N → ℝ),
      Balance L S.x f m ∧ (∀ i, m i none ≤ e i) ∧
      (∀ i, |e i-f i none*S.x b| ≤ f i none/2) ∧ S.x b + ∑ i, e i ≤ 0 := by
  intro L
  obtain ⟨valid,F,p,nn,edge,mass,torque⟩ := bal
  let w := fun i => ∑ j, if S.layer j = 1 then F i (some j) else 0
  let z := fun i => ∑ j, if S.layer j = 1 then F i (some j)*p i (some j) else 0
  let f := fun (i: Fin N) (j: Option (Fin N)) =>
    j.elim (w i) (fun k => if S.layer k = 1 then 0 else F i (some k))
  let m := fun (i: Fin N) (j: Option (Fin N)) =>
    j.elim (z i) (fun k => if S.layer k = 1 then 0 else F i (some k)*p i (some k))
  have wnn: ∀ i, 0 ≤ w i := by
    intro i
    exact sum_nonneg fun j _ => by split; exact nn _ _; exact le_rfl
  have g: ∀ i, ∑ j, f i j = ∑ j, F i (some j) :=
    regroup S.layer F f (fun _ => rfl) (fun _ _ => rfl)
  have q: ∀ i, ∑ j, m i j = ∑ j, F i (some j) * p i (some j) :=
    regroup S.layer (fun i j => F i j*p i j) m (fun _ => rfl) (fun _ _ => rfl)
  have lowest: ∀ i, S.layer i = 1 → ∀ j, F i (some j) = 0 := by
    intro i hi j
    by_contra nz
    have := (valid.1 j).1
    have e: S.layer i = S.layer j+1 := (edge _ _ nz).1
    omega
  have top: ∀ i, S.layer i ≠ 1 → F i none = 0 := by
    intro i hi
    by_contra nz
    exact hi (edge _ _ nz).1
  have out0: ∀ i j, |F i j*S.x i - F i j*p i j| ≤ F i j/2 := by
    intro i j
    by_cases h: F i j = 0
    · simp [h]
    exact (arm_iff _ (lt_of_le_of_ne (nn _ _) (Ne.symm h)) _ _).mpr (edge i j h).2.1
  have out: ∀ i j, |f i j*S.x i-m i j| ≤ f i j/2 := by
    intro i j
    cases j with
    | none =>
      change |w i*S.x i-z i| ≤ w i/2
      apply aggregate
      intro j
      split
      · exact out0 i _
      · simp
    | some j =>
      by_cases h: S.layer j = 1
      · simp [f,m,h]
      simpa only [f,m,Option.elim_some,if_neg h] using out0 i (some j)
  have inc: ∀ i k, |m k (some i)-f k (some i)*S.x i| ≤ f k (some i)/2 := by
    intro i k
    by_cases hi: S.layer i = 1
    · simp [f,m,hi]
    simp only [f,m,Option.elim_some,if_neg hi]
    by_cases nz: F k (some i) = 0
    · simp [nz]
    rw [abs_sub_comm]
    exact (arm_iff _ (lt_of_le_of_ne (nn _ _) (Ne.symm nz)) _ _).mpr (edge k _ nz).2.2
  have eq: ∀ i, (∑ j, (f i j*S.x i-m i j)) +
      (∑ k, (m k (some i)-f k (some i)*S.x i)) = 0 := by
    intro i
    rw [sum_sub_distrib,← sum_mul,g,q]
    by_cases hi: S.layer i = 1
    · simp [f,m,hi,lowest i hi]
    have e := mass i
    have h := torque i
    simp only [Fintype.sum_option,top i hi,zero_mul,zero_add] at e h
    simp only [f,m,Option.elim_some,if_neg hi,sum_sub_distrib,← sum_mul,e,h]
    ring
  obtain ⟨e,he,bound,room⟩ := capped valid nn edge torque b hb right w z
    (fun _ => rfl) (fun _ => rfl)
  refine ⟨f,m,e,⟨?_,?_,out,inc,eq⟩,he,bound,room⟩
  · intro i j
    cases j with
    | none =>
      refine ⟨wnn i,fun nz => ⟨?_,Or.inl rfl⟩⟩
      have l: S.layer i = 2 := by
        by_contra no
        apply nz
        change w i = 0
        apply sum_eq_zero
        intro j _
        split
        · rename_i h
          by_contra e
          have a: S.layer i = S.layer j+1 := (edge _ _ e).1
          omega
        · rfl
      simp only [L,l,supportLayer]
    | some j =>
      dsimp only [f,Option.elim_some]
      by_cases hj: S.layer j = 1
      · simp [hj]
      rw [if_neg hj]
      refine ⟨nn _ _,fun h => ⟨?_,Or.inr ?_⟩⟩
      · have d: S.layer i = S.layer j+1 := (edge _ _ h).1
        have := (valid.1 j).1
        simp only [supportLayer,L]
        omega
      · have := (valid.1 j).1
        simp only [supportLayer,L]
        omega
  · intro i
    rw [g]
    by_cases h: S.layer i = 1
    · simp [f,L,h,lowest i h]
    have a: L i ≠ 0 := by have := (valid.1 i).1; dsimp only [L]; omega
    have e := mass i
    rw [Fintype.sum_option,top i h,zero_add] at e
    simpa only [f,Option.elim_some,if_neg h,if_neg a] using e

/-- Unit weight places the resultant strictly inside the supported block,
even when all incoming contacts are at the same endpoint. -/
lemma strict_arm (L : Fin N → ℕ) (x : Fin N → ℝ)
    (g z : Fin N → Option (Fin N) → ℝ)
    (ct : ∀ i j, 0 ≤ g i j ∧ (g i j ≠ 0 →
        L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (bal : ∀ i, ∑ j, g i j = (if L i = 0 then 0 else 1) + ∑ j, g j (some i))
    (out : ∀ i j, |g i (some j)*x i-z i (some j)| ≤ g i (some j)/2)
    (inc : ∀ i k, |z k (some i)-g k (some i)*x i| ≤ g k (some i)/2)
    (eq : ∀ i, (∑ j, (g i j*x i-z i j)) + (∑ k, (z k (some i)-g k (some i)*x i)) = 0)
    (i : Fin N) (hi : L i = 1) :
    |g i none*x i-z i none| < g i none/2 := by
  have off (j) : g i (some j) = 0 := by
    by_contra nz
    obtain ⟨u,v⟩ := (ct i _).2 nz
    simp only [supportLayer,reduceCtorEq,false_or] at u v
    omega
  have nil (j) : z i (some j) = 0 := by simpa [off] using out i j
  have a := eq i
  have w := bal i
  simp only [Fintype.sum_option,nil,off,hi,one_ne_zero,if_false,zero_mul,sub_self,
    sum_const_zero,add_zero] at a w
  have lim := (abs_sum_le_sum_abs (fun k => z k (some i)-g k (some i)*x i) univ).trans
    (sum_le_sum (fun k _ => inc i k))
  rw [show (∑ k, g k (some i)/2) = (∑ k, g k (some i))/2 by
    simp only [div_eq_mul_inv,← sum_mul]] at lim
  rw [eq_neg_of_add_eq_zero_left a,abs_neg]
  linarith only [lim,w]

section
variable {E : Type} [Fintype E]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R2.lean#L5365-L5427 (via LTS Wiki)
-- Credit: @0thomas
set_option maxHeartbeats 1500000 in
lemma resultant (L: Fin N → ℕ) (x: Fin N → ℝ)
    (s: E → Fin N) (t: E → Option (Fin N)) (p f: E → ℝ)
    (c : ℝ)
    (edges: ∀ e, L (s e) = supportLayer L (t e) + 1 ∧
      (t e = none ∨ 0 < supportLayer L (t e)) ∧
      (t e = none → |p e-c| ≤ 1/2) ∧
      ∀ j, t e = some j → |p e-x (s e)| ≤ 1/2 ∧ |p e-x j| ≤ 1/2)
    (nn: ∀ e, 0 ≤ f e)
    (mass: ∀ a: Fin N → ℝ, ∑ e, f e*(a (s e)-(t e).elim 0 a) =
      ∑ i, (if L i=0 then 0 else 1)*a i)
    (work: ∀ a: Fin N → ℝ, ∑ e, f e*p e*(a (s e)-(t e).elim 0 a) =
      ∑ i, (if L i=0 then 0 else x i)*a i)
    : ∃ g z: Fin N → Option (Fin N) → ℝ, Balance L x g z ∧
      ∀ i, |z i none-g i none*c| ≤ g i none/2 := by
  let g := fun i j => ∑ e, if s e=i ∧ t e=j then f e else 0
  let z := fun i j => ∑ e, if s e=i ∧ t e=j then f e*p e else 0
  have bal: ∀ i, ∑ j, g i j = (if L i = 0 then 0 else 1) + ∑ j, g j (some i) :=
    transfer_cost s t f _ mass
  have eq: ∀ i, ∑ j, z i j = (if L i=0 then 0 else x i) + ∑ j, z j (some i) :=
    transfer_cost s t (fun e => f e*p e) _ work
  have arm (e) (y) (h: |p e-y| ≤ 1/2): |f e*y-f e*p e| ≤ f e/2 := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (nn e),abs_sub_comm]
    linarith only [mul_le_mul_of_nonneg_left h (nn e)]
  have ct : ∀ i j, 0 ≤ g i j ∧ (g i j ≠ 0 →
        L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)) := by
    intro i j
    refine ⟨sum_nonneg fun e _ => ?_,fun nz => ?_⟩
    · split
      · exact nn _
      exact le_rfl
    obtain ⟨e,_,ne⟩ := exists_ne_zero_of_sum_ne_zero nz
    by_cases h: s e=i ∧ t e=j
    · simpa only [h.1,h.2] using And.intro (edges e).1 (edges e).2.1
    simp [h] at ne
  have out : ∀ i j, |g i (some j)*x i-z i (some j)| ≤ g i (some j)/2 := by
    intro i j
    apply aggregate
    intro e
    by_cases h: s e=i ∧ t e=some j
    · rw [if_pos h,if_pos h,← h.1]
      exact arm e _ ((edges e).2.2.2 j h.2).1
    simp [h]
  have inc : ∀ i k, |z k (some i)-g k (some i)*x i| ≤ g k (some i)/2 := by
    intro i k
    rw [abs_sub_comm]
    apply aggregate
    intro e
    by_cases h: s e=k ∧ t e=some i
    · simp only [if_pos h]
      exact arm e _ ((edges e).2.2.2 i h.2).2
    simp [h]
  have turn : ∀ i, (∑ j, (g i j*x i-z i j)) + (∑ k, (z k (some i)-g k (some i)*x i)) = 0 := by
    intro i
    simp only [sum_sub_distrib,← sum_mul,bal,eq]
    split <;> ring
  refine ⟨g,z,⟨ct,bal,?_,inc,turn⟩,?_⟩
  · rintro i (_|j)
    · by_cases h : L i = 1
      · exact (strict_arm L x g z ct bal out inc turn i h).le
      have off (e) : ¬ (s e=i ∧ t e=none) := by
        rintro ⟨rfl,q⟩
        exact h (by simpa [q,supportLayer] using (edges e).1)
      simp [g,z,off]
    exact out i j
  intro i
  rw [abs_sub_comm]
  apply aggregate
  intro e
  by_cases h: s e=i ∧ t e=none
  · rw [if_pos h,if_pos h]
    exact arm e _ ((edges e).2.2.1 h.2)
  simp [h]
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R2.lean#L5429-L5511 (via LTS Wiki)
-- Credit: @0thomas
/- Adapt the endpoint representation. Here the bottom pair of endpoints
is prescribed and may lie outside the block. Only the resultant matters. -/
set_option maxHeartbeats 1600000 in
lemma duality (L : Fin N → ℕ) (x : Fin N → ℝ) (z : ℝ)
    (test : ∀ b a : Fin N → ℝ,
      (∀ i j, 0 < L j → L i = L j + 1 → ∀ p : ℝ,
        |p-x i| ≤ 1/2 → |p-x j| ≤ 1/2 → b i+a i*p ≤ b j+a j*p) →
      (∀ i, L i=1 → b i+a i*z ≤ 0 ∧ b i+a i*(z+1) ≤ 0) →
      ∑ i, (if L i=0 then 0 else b i+a i*x i) ≤ 0) :
    ∃ g m, Balance L x g m ∧ ∀ i, |m i none-g i none*(z+1/2)| ≤ g i none/2 := by
  classical
  let l := fun i (j : Option (Fin N)) => j.elim z (fun k => max (x i-1/2) (x k-1/2))
  let h := fun i (j : Option (Fin N)) => j.elim (z+1) (fun k => min (x i+1/2) (x k+1/2))
  let E := {e: Fin N × Option (Fin N) × Bool //
    L e.1 = supportLayer L e.2.1+1 ∧ (e.2.1=none ∨ 0 < supportLayer L e.2.1) ∧
    l e.1 e.2.1 ≤ h e.1 e.2.1}
  let s := fun i: E => i.val.1
  let t := fun i: E => i.val.2.1
  let p := fun i: E => if i.val.2.2 then l (s i) (t i) else h (s i) (t i)
  let w := fun i => if L i=0 then (0:ℝ) else 1
  let m := fun i => if L i=0 then 0 else x i
  have good (e: E): L (s e) = supportLayer L (t e) + 1 ∧
      (t e = none ∨ 0 < supportLayer L (t e)) ∧
      (t e = none → |p e-(z+1/2)| ≤ 1/2) ∧
      ∀ j, t e = some j → |p e-x (s e)| ≤ 1/2 ∧ |p e-x j| ≤ 1/2 := by
    have low: l (s e) (t e) ≤ p e := by unfold p; split; exact le_rfl; exact e.property.2.2
    have high: p e ≤ h (s e) (t e) := by unfold p; split; exact e.property.2.2; exact le_rfl
    refine ⟨e.property.1,e.property.2.1,?_,?_⟩
    · intro q
      simp only [q,l,h,Option.elim_none] at low high
      rw [abs_le]
      constructor <;> linarith only [low,high]
    intro j q
    simp only [q,l,h,Option.elim_some,max_le_iff,le_min_iff] at low high
    rw [abs_le,abs_le]
    constructor <;> constructor <;> linarith only [low,high]
  have suff (b a: Fin N → ℝ) (q:ℝ) (_pos: 0 ≤ q) (H: ∀ e, b (s e)+a (s e)*p e ≤
      (t e).elim 0 b+(t e).elim 0 a*p e+(0:ℝ)*q) :
      ∑ i, (w i*b i+m i*a i) ≤ 0*q := by
    have conv (i): w i*b i+m i*a i = if L i=0 then 0 else b i+a i*x i := by
      unfold w m
      split <;> ring
    simp only [conv,zero_mul]
    apply test b a
    · intro i j lj ij y yi yj
      rw [abs_le] at yi yj
      have lo: l i (some j) ≤ y := max_le (by linarith only [yi]) (by linarith only [yj])
      have hi: y ≤ h i (some j) := le_min (by linarith only [yi]) (by linarith only [yj])
      have ep (v: Bool) := H ⟨(i,some j,v),ij,Or.inr lj,lo.trans hi⟩
      exact affine_high _ _ _ _ _ _ _ lo hi
        (by simpa [p,s,t] using ep true) (by simpa [p,s,t] using ep false)
    intro i li
    have ep (v : Bool) := H ⟨(i,none,v),li,Or.inl rfl,show z ≤ z+1 by linarith⟩
    exact ⟨by simpa [p,s,t,l] using ep true, by simpa [p,s,t,h] using ep false⟩
  obtain ⟨f,nn,mass,torque,_⟩ := virtual_cost s t p (fun _ => 0) w m 0 suff
  exact resultant L x s t p f (z+1/2) good nn mass torque

/-- The separating velocities need only be defined on the retained labels. -/
def Motion (S : Stack N) (z : ℝ) : Prop :=
  let U := univ.filter (fun j => 1 < S.layer j)
  ∃ c v : U → ℝ,
    (∀ j k : U, S.layer j.1 = S.layer k.1 + 1 →
      ∀ x ∈ Set.Icc (S.x j.1-1/2) (S.x j.1+1/2),
      x ∈ Set.Icc (S.x k.1-1/2) (S.x k.1+1/2) →
        c j+x*v j ≤ c k+x*v k) ∧
    (∀ j : U, S.layer j.1 = 2 → c j+z*v j ≤ 0 ∧ c j+(z+1)*v j ≤ 0) ∧
    0 < ∑ j : U, (c j+S.x j.1*v j)

lemma reaction (S : Stack N) (z : ℝ) (bad : ¬Motion S z) :
    let L := fun i => S.layer i - 1
    ∃ g m, Balance L S.x g m ∧ ∀ i, |m i none-g i none*(z+1/2)| ≤ g i none/2 := by
  intro L
  apply duality L S.x z
  intro b a edges low
  apply le_of_not_gt
  intro pos
  let U := univ.filter (fun j => 1 < S.layer j)
  apply bad
  refine ⟨fun i : U => b i.val, fun i : U => a i.val, ?_,?_,?_⟩
  · intro i j hij t hi hj
    have up : 1 < S.layer j.val := (mem_filter.mp j.property).2
    have e := edges i.val j.val (by unfold L; omega) (by unfold L; omega) t
      (by rw [abs_le]; constructor <;> linarith only [hi.1,hi.2])
      (by rw [abs_le]; constructor <;> linarith only [hj.1,hj.2])
    simpa only [mul_comm t] using e
  · intro i h
    obtain ⟨left,right⟩ := low i.val (by dsimp [L]; omega)
    exact ⟨by rwa [mul_comm z],by rwa [mul_comm (z+1)]⟩
  have sum : (∑ j ∈ U, (b j + S.x j*a j)) =
       ∑ j : U, (b j.val+S.x j.val*a j.val) :=
    sum_subtype U (fun _ => Iff.rfl) (fun j => b j+S.x j*a j)
  rw [← sum,show U = univ.filter (fun j => 1 < S.layer j) from rfl,sum_filter]
  apply pos.trans_eq
  apply sum_congr rfl
  intro i _
  by_cases hi : 1 < S.layer i
  · have ne : L i ≠ 0 := by unfold L; omega
    rw [if_neg ne,if_pos hi,mul_comm (a i)]
  have e : L i = 0 := by unfold L; omega
  rw [if_pos e,if_neg hi]

/-- One open interval of length two contains the centres of all terminals.
Non-overlap excludes a third centre, even when endpoints touch. -/
lemma terminals (L : Fin N → ℕ) (x : Fin N → ℝ)
    (sep : ∀ i j, i ≠ j → 0 < L i → L i=L j → 1 ≤ |x i-x j|)
    (k : Fin N) (live : 0 < L k)
    (g z : Fin N → Option (Fin N) → ℝ) (v : Balance L x g z)
    (c : ℝ) (cap : ∀ i, |z i none - g i none*c| ≤ g i none/2) :
    (∃ r, ∀ i, L i=1 ↔ i=r) ∨
    (∃ r l, (∀ i, L i=1 ↔ i=r ∨ i=l) ∧ x l+1 ≤ x r) := by
  obtain ⟨ct,bal,out,inc,eq⟩ := v
  have inside (i) (hi : L i=1) : c-1 < x i ∧ x i < c+1 := by
    have a := strict_arm L x g z ct bal (fun i j => out i (some j)) inc eq i hi
    have pos : 0 < g i none := by linarith only [a,abs_nonneg (g i none*x i-z i none)]
    have b := abs_le.mp (cap i)
    have d := abs_lt.mp a
    constructor <;> apply lt_of_mul_lt_mul_left _ pos.le <;> linarith only [b,d]
  have existsOne : ∃ i, L i=1 := by
    obtain ⟨i,hi,least⟩ := exists_min_image (univ.filter (fun i => 0 < L i)) L
      ⟨k,mem_filter.mpr ⟨mem_univ _,live⟩⟩
    have li := (mem_filter.mp hi).2
    have nz : ∑ j, g i j ≠ 0 := by
      rw [bal,if_neg li.ne']
      exact (add_pos_of_pos_of_nonneg zero_lt_one
        (sum_nonneg fun j _ => (ct j (some i)).1)).ne'
    obtain ⟨j,_,h⟩ := exists_ne_zero_of_sum_ne_zero nz
    obtain ⟨q,t⟩ := (ct i j).2 h
    refine ⟨i,?_⟩
    cases j with
    | none => exact q
    | some j =>
      simp only [supportLayer,reduceCtorEq,false_or] at q t
      have := least j (mem_filter.mpr ⟨mem_univ _,t⟩)
      omega
  let A := univ.filter fun i => L i=1
  have mem (i) : i ∈ A ↔ L i=1 := by simp [A]
  obtain ⟨i,hi⟩ := existsOne
  have ne : A.Nonempty := ⟨i,(mem i).mpr hi⟩
  obtain ⟨l,hl,lo⟩ := exists_min_image A x ne
  obtain ⟨r,hr,up⟩ := exists_max_image A x ne
  have ll := (mem l).mp hl
  have rr := (mem r).mp hr
  have left (j) (hj : L j=1) (nj : j ≠ l) : x l+1 ≤ x j := by
    have h := sep j l nj (by omega) (hj.trans ll.symm)
    rw [abs_of_nonneg (sub_nonneg.mpr (lo j ((mem j).mpr hj)))] at h
    linarith only [h]
  by_cases e : r=l
  · left
    refine ⟨l,fun j => ⟨fun hj => ?_,fun q => q.symm ▸ ll⟩⟩
    by_contra ng
    have h := up j ((mem j).mpr hj)
    rw [e] at h
    linarith only [h,left j hj ng]
  right
  refine ⟨r,l,?_,left r rr e⟩
  intro j
  constructor
  · intro hj
    by_contra! bad
    have h := sep r j (Ne.symm bad.1) (by omega) (rr.trans hj.symm)
    rw [abs_of_nonneg (sub_nonneg.mpr (up j ((mem j).mpr hj)))] at h
    linarith only [h,left j hj bad.2,(inside l ll).1,(inside r rr).2]
  rintro (rfl|rfl)
  · exact rr
  exact ll

/-- Work relative to the centre of the old rightmost table block. -/
lemma translate (L : Fin N → ℕ) (x : Fin N → ℝ)
    (g z : Fin N → Option (Fin N) → ℝ) (v : Balance L x g z) (d : ℝ) :
    Balance L (fun i => x i-d) g (fun i j => z i j-g i j*d) := by
  obtain ⟨ct,bal,out,inc,eq⟩ := v
  have e (f t y : ℝ) : f*(y-d)-(t-f*d) = f*y-t := by ring
  refine ⟨ct,bal,?_,?_,?_⟩
  · intro i j
    rw [e]
    exact out i j
  · intro i j
    rw [abs_sub_comm,e,abs_sub_comm]
    exact inc i j
  intro i
  simp only [e,show ∀ t f y : ℝ, t-f*d-f*(y-d)=t-f*y from by intros; ring]
  exact eq i

lemma budget (L : Fin N → ℕ) (x : Fin N → ℝ) (f m : Fin N → Option (Fin N) → ℝ)
    (bal : Balance L x f m) (e : Fin N → ℝ) (d : ℝ)
    (ge : ∀ i, m i none ≤ e i) (lim : ∀ i, |e i - f i none*d| ≤ f i none/2)
    (room : d + ∑ i, e i ≤ 0) :
    let M := fun i j => m i j - f i j*d
    (∀ i, M i none ≤ f i none/2) ∧
      (∑ i, max (M i none) (-(f i none/2))) ≤
        (((N-(univ.filter fun i => L i=0).card : ℕ):ℝ)+1)*(-d) := by
  intro M
  constructor
  · intro i
    unfold M
    linarith only [ge i,(abs_le.mp (lim i)).2]
  have fee : (∑ i, max (M i none) (-(f i none/2))) ≤ ∑ i, (e i-f i none*d) := by
    refine sum_le_sum fun i _ => max_le (by unfold M; linarith only [ge i]) (abs_le.mp (lim i)).1
  rw [sum_sub_distrib,← sum_mul,size_force L f bal.2.1] at fee
  linarith only [fee,room]

def Reach (n : ℕ) (a : ℝ) : Prop :=
  ∃ (T : Stack n) (i : Fin n), IsBalanced T ∧ HasSingleBase T ∧ a ≤ T.x i

lemma extend {n : ℕ} {a : ℝ} (le : n ≤ N) (hit : Reach n a) : Reach N a := by
  induction N, le using Nat.le_induction with
  | base => exact hit
  | succ m _ ih =>
    obtain ⟨S,i,h,o,d⟩ := ih
    obtain ⟨T,b,p,v⟩ := deeper S h o
    obtain ⟨j,q⟩ := v i
    exact ⟨T,j,b,p,d.trans ((le_add_of_nonneg_right (by positivity)).trans q)⟩

/-- In the one-terminal case place the new base as far left as that
terminal's pressure permits. Its centre is at most the old rightmost
base centre, so the cost is paid out of the original moment budget. -/
lemma lone (L : Fin N → ℕ) (x : Fin N → ℝ)
    (f m : Fin N → Option (Fin N) → ℝ) (b : Balance L x f m)
    (apart : ∀ i j, i ≠ j → 0 < L i → L i=L j → 1 ≤ |x i-x j|)
    (k : Fin N) (live : 0 < L k)
    (two : 2 ≤ (univ.filter fun i => L i = 0).card)
    (r : Fin N) (one : ∀ i, L i = 1 ↔ i=r)
    (e : Fin N → ℝ) (d : ℝ) (ge : ∀ i, m i none ≤ e i)
    (lim : ∀ i, |e i-f i none*d| ≤ f i none/2) (room : d + ∑ i, e i ≤ 0) :
    Reach N (x k) := by
  obtain ⟨ct,bal,out,inc,eq⟩ := b
  have ar := strict_arm L x f m ct bal (fun i j => out i (some j)) inc eq r
    ((one r).mpr rfl)
  have pos : 0 < f r none := by linarith only [ar,abs_nonneg (f r none*x r-m r none)]
  let c := m r none / f r none - 1/2
  have prod : f r none*c = m r none-f r none/2 := by
    unfold c
    rw [mul_sub,mul_div_cancel₀ _ pos.ne']
    ring
  have le : c ≤ d := le_of_mul_le_mul_left
    (by linarith only [prod,ge r,(abs_le.mp (lim r)).2]) pos
  have fit : ∀ i, |m i none-f i none*c| ≤ f i none/2 := by
    intro i
    by_cases h : i=r
    · subst i
      rw [prod,sub_sub_cancel,abs_of_nonneg (half_pos pos).le]
    have z : f i none=0 := by
      by_contra nz
      exact h ((one i).mp ((ct i none).2 nz).1)
    have zm : m i none=0 := by simpa [z] using out i none
    simp [z,zm]
  have cost : c + (∑ i, m i none) ≤ (1+∑ i, f i none)*(0:ℝ) := by
    rw [mul_zero]
    exact (add_le_add le (sum_le_sum fun i _ => ge i)).trans room
  obtain ⟨T,j,h,o,q⟩ := pack_one L f m x k c 0 ct bal out inc eq apart live fit cost
  have size := filled_layers L f ct bal k
  exact extend (n := N - (univ.filter fun i => L i=0).card + 1) (by omega)
    ⟨T,j,h,o,by simpa only [sub_zero] using q⟩

set_option maxHeartbeats 1600000 in
lemma replace (L : Fin N → ℕ) (x : Fin N → ℝ)
    (f m : Fin N → Option (Fin N) → ℝ) (b : Balance L x f m)
    (apart : ∀ i j, i ≠ j → 0 < L i → L i=L j → 1 ≤ |x i-x j|)
    (k : Fin N) (live : 0 < L k)
    (two : 2 ≤ (univ.filter fun i => L i = 0).card)
    (e : Fin N → ℝ) (d : ℝ) (ge : ∀ i, m i none ≤ e i)
    (lim : ∀ i, |e i-f i none*d| ≤ f i none/2) (room : d + ∑ i, e i ≤ 0)
    (g z : Fin N → Option (Fin N) → ℝ) (v : Balance L x g z)
    (c : ℝ) (cap : ∀ i, |z i none-g i none*c| ≤ g i none/2) :
    Reach N (x k) := by
  rcases terminals L x apart k live g z v c cap with ⟨r,one⟩ | ⟨r,l,pair,sep⟩
  · exact lone L x f m b apart k live two r one e d ge lim room
  let X := fun i => x i-d
  let M := fun i j => m i j-f i j*d
  let Z := fun i j => z i j-g i j*d
  have old : Balance L X f M := translate L x f m b d
  have new : Balance L X g Z := translate L x g z v d
  have apart' : ∀ i j, i ≠ j → 0 < L i → L i=L j → 1 ≤ |X i-X j| := by
    intro i j ne hi h
    simpa only [X,sub_sub_sub_cancel_right] using apart i j ne hi h
  have order : X l+1 ≤ X r := by unfold X; linarith only [sep]
  have span : ∀ i, |Z i none-g i none*(c-d)| ≤ g i none/2 := by
    intro i
    simp only [Z,mul_sub,sub_sub_sub_cancel_right]
    exact cap i
  have fit := (pair_metric L X r l g Z pair order new.1 new.2.1 new.2.2.1
    new.2.2.2.2).2.2.2.1 (c-d) span
  obtain ⟨high,fee⟩ := budget L x f m b e d ge lim room
  obtain ⟨T,j,h,o,q⟩ := rebalance L X r l k f M g Z (-d) pair order apart' live
    old new high fee fit
  have size := filled_layers L f b.1 b.2.1 k
  exact extend (n := N - (univ.filter fun i => L i=0).card + 2) (by omega)
    ⟨T,j,h,o,by simpa only [X,sub_neg_eq_add,sub_add_cancel] using q.le⟩

end UpperStack

open UpperStack
open OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049
open Finset

-- Credit: @PythonProgrammer77
-- Uses the bottom-row selection from @0thomas and the motion target from @jobiweiss.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R2.lean#L10691-L10725 (via LTS Wiki)
theorem OMA.solution : OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1_H3_R1.H2 := by
  intro N hN S u hs
  change (∃ T : Stack N, IsBalanced T ∧ HasSingleBase T ∧ S.x u + 1/2 ≤ overhang hN T) ∨
    ∀ z : ℝ, Motion S z
  by_cases root : S.layer u = 1
  · obtain ⟨T,ht,st,gt⟩ := tower hN
    exact Or.inl ⟨T,ht,st,(base_reach hN S hs u root).trans gt⟩
  by_cases ok : HasSingleBase S
  · exact Or.inl ⟨S,hs,ok,le_sup' (fun j => S.x j + 1/2) (mem_univ u)⟩
  by_cases mot : ∀ z : ℝ, Motion S z
  · exact Or.inr mot
  obtain ⟨z,nz⟩ := not_forall.mp mot
  obtain ⟨g,y,v,cap⟩ := reaction S z nz
  have above: 1 < S.layer u := by have := (hs.1.1 u).1; omega
  have lower: (univ.filter fun i => S.layer i = 1).Nonempty := by
    obtain ⟨i,_,mi⟩ := exists_min_image univ S.layer ⟨u,mem_univ u⟩
    refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    obtain ⟨_,F,_,nn,edge,mass,_⟩ := hs
    by_contra ng
    have z: ∀ j, F i j = 0 := by
      intro j
      by_contra nz
      have e := (edge i j nz).1
      cases j with
      | none => exact ng e
      | some j =>
        have a := mi j (mem_univ _)
        change S.layer i = S.layer j+1 at e
        omega
    have pm := sum_nonneg (s := univ) (fun j _ => nn j (some i))
    have w := mass i
    simp only [z,sum_const_zero] at w
    linarith
  obtain ⟨b,hb,right⟩ := exists_max_image _ S.x lower
  have rb := (mem_filter.mp hb).2
  obtain ⟨f,m,e,bal,ge,lim,room⟩ :=
    peel S hs b rb (fun j h => right j (mem_filter.mpr ⟨mem_univ _,h⟩))
  let L := fun i => S.layer i-1
  have two: 2 ≤ (univ.filter fun i => L i = 0).card := by
    have e: ∃ j, S.layer j = 1 ∧ j ≠ b := by
      by_contra no
      exact ok ⟨b,rb,fun j hj => by by_contra ne; exact no ⟨j,hj,ne⟩⟩
    obtain ⟨j,hj,ne⟩ := e
    have sub: ({j,b}: Finset (Fin N)) ⊆ univ.filter (fun i => L i = 0) := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl <;> simp [L,hj,rb]
    simpa [ne] using card_le_card sub
  have live : 0 < L u := by unfold L; omega
  have apart : ∀ i j, i ≠ j → 0 < L i → L i=L j → 1 ≤ |S.x i-S.x j| := by
    intro i j ne pos same
    apply hs.1.2 i j ne
    unfold L at pos same
    omega
  obtain ⟨T,j,bt,ot,hit⟩ := UpperStack.replace L S.x f m bal apart u live two
    e (S.x b) ge lim room g y v (z+1/2) cap
  exact Or.inl ⟨T,bt,ot,(add_le_add hit le_rfl).trans
    (le_sup' (fun a => T.x a + 1/2) (mem_univ j))⟩
