import OMAReductions.R_oeis_a055190_R3
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A055190
-- Using the support and count monotonicity of @qtyan0721's R3.
namespace OMA.R_oeis_a055190_R3_H1_R1
open OMA.S_oeis_a055190
open OMA.R_oeis_a055190_R3 (support_mono count_growth)
open Finset

lemma support (w : List ℕ) :
    w.reverse.dedup.reverse.toFinset=w.toFinset := by ext; simp

lemma report (w : List ℕ) (x : ℕ) :
    (nextSeg w).count x =
    (w.toFinset.filter fun y => w.count y=x).card + if x ∈ w then 1 else 0 := by
  let f := fun y => [w.count y,y]
  have h : ∀ y, (f y).count x=(if w.count y=x then 1 else 0)+(if y=x then 1 else 0) := by
    intro y
    simp [f,List.count_cons,add_comm]
  unfold nextSeg
  rw [List.count_flatMap]
  change (w.reverse.dedup.reverse.map (List.count x ∘ f)).sum=_
  rw [← List.sum_toFinset _ (show w.reverse.dedup.reverse.Nodup by simp [List.nodup_dedup]),support]
  simp only [Function.comp_apply,h,sum_add_distrib,← card_filter]
  by_cases a : x ∈ w
  · have t : {y ∈ w.toFinset | y=x} = {x} := by ext y;by_cases g : y=x <;> simp [g,a]
    simp [t,a]
  · have t : {y ∈ w.toFinset | y=x} = ∅ := by ext y;by_cases g : y=x <;> simp [g,a]
    simp [t,a]

lemma segment (w : List ℕ) :
    (nextSeg w).sum=w.length+(∑ x ∈ w.toFinset,x) ∧
    (nextSeg w).length=2*w.toFinset.card := by
  have q (l : List ℕ) :
      (l.flatMap fun x => [w.count x,x]).sum = (l.map w.count).sum+(l.map id).sum ∧
      (l.flatMap fun x => [w.count x,x]).length=2*l.length := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.flatMap_cons,List.sum_append,List.length_append,List.sum_cons,List.sum_nil,
        List.map_cons,List.length_cons,List.length_nil,id_eq]
      omega
  have a := q w.reverse.dedup.reverse
  have nd : w.reverse.dedup.reverse.Nodup := by simp [List.nodup_dedup]
  rw [← List.sum_toFinset _ nd,← List.sum_toFinset id nd,← List.toFinset_card_of_nodup nd,
    support,List.sum_toFinset_count_eq_length] at a
  exact a

lemma seed (t : ℕ) : 4 ∈ written t :=
  List.mem_toFinset.mp (support_mono (Nat.zero_le _) (List.mem_toFinset.mpr (by simp [written])))

lemma visible (t : ℕ) : t ≤ (written t).toFinset.card := by
  conv_lhs => rw [← card_range t]
  apply card_le_card_of_injOn (fun j => (written j).count 4)
  · intro j hj
    have lt : j<t := mem_range.mp hj
    have vis : (written j).count 4 ∈ written (j+1) := by
      rw [written]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨4,by simpa using seed j,by simp⟩)
    exact support_mono lt (List.mem_toFinset.mpr vis)
  intro i _ j _ e
  dsimp at e
  rcases le_total i j with h|h
  · have := count_growth (seed i) h
    omega
  have := count_growth (seed j) h
  omega

lemma lengthFloor (t : ℕ) : 1+t*(t-1) ≤ (written t).length := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [written,List.length_append,(segment _).2,Nat.add_sub_cancel]
    cases t with
    | zero => decide
    | succ t =>
      rw [Nat.add_sub_cancel] at ih
      linarith [visible (t+1)]

lemma lengthExact (t : ℕ) : (written t).length = 1+2*∑ j ∈ range t,(written j).toFinset.card := by
  induction t with
  | zero => simp [written]
  | succ t ih => rw [written,List.length_append,(segment _).2,ih,sum_range_succ]; ring

-- Each label can report a given count v at most once. Pay for
-- a report by moving that label into the strict upper level set.
lemma reportsBound (v t : ℕ) :
    (written t).count v ≤ t+1+
      ((written t).toFinset.filter fun x => v < (written t).count x).card := by
  induction t with
  | zero =>
    have h : (written 0).count v ≤ 1 := List.count_le_length
    omega
  | succ t ih =>
    let s := (written t).toFinset
    let l := s.filter fun x => v < (written t).count x
    let r := s.filter fun x => (written t).count x=v
    have dis : Disjoint l r := by
      apply disjoint_left.mpr
      intro x hl hr
      exact (mem_filter.mp hl).2.ne (mem_filter.mp hr).2.symm
    have sub : l ∪ r ⊆ (written (t+1)).toFinset.filter fun x => v < (written (t+1)).count x := by
      intro x hx
      have h : x ∈ s ∧ v ≤ (written t).count x := by
        rcases mem_union.mp hx with a|a
        · exact ⟨(mem_filter.mp a).1,(mem_filter.mp a).2.le⟩
        exact ⟨(mem_filter.mp a).1,(mem_filter.mp a).2.ge⟩
      exact mem_filter.mpr ⟨support_mono (by omega : t ≤ t+1) h.1,
        h.2.trans_lt (OMA.R_oeis_a055190_R3.count_rise (List.mem_toFinset.mp h.1))⟩
    have k := card_le_card sub
    rw [card_union_of_disjoint dis] at k
    conv_lhs => rw [written,List.count_append,report]
    unfold l r s at k
    split <;> omega

lemma width (t : ℕ) : ∀ x ∈ written t, x ≤ 4+t+(written t).toFinset.card := by
  induction t with
  | zero => simp [written]
  | succ t ih =>
    intro x hx
    have grow := card_le_card (support_mono (show t ≤ t+1 by omega))
    rw [written,List.mem_append] at hx
    rcases hx with h|h
    · have := ih _ h
      omega
    obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · have k := (reportsBound y t).trans (Nat.add_le_add_left (card_filter_le _ _) _)
      omega
    have := ih x (by simpa using hy)
    omega

lemma weightBound (t : ℕ) (ht : 4 ≤ t) :
    (written t).sum ≤ 9*t*(written t).toFinset.card^2 := by
  let n := (written t).toFinset.card
  have low : t ≤ n := visible t
  have le : ∑ j ∈ range t, (written j).toFinset.card ≤ t*n := by
    simpa using sum_le_card_nsmul (range t) (fun j => (written j).toFinset.card) n
      (fun j hj => card_le_card (support_mono (mem_range.mp hj).le))
  have len : (written t).length ≤ 3*(t*n) := by
    rw [lengthExact]
    have : 1 ≤ t*n := Nat.mul_pos (by omega) (by omega)
    omega
  have z := List.sum_le_card_nsmul _ (4+t+n) (width t)
  rw [smul_eq_mul] at z
  exact z.trans ((Nat.mul_le_mul len (show 4+t+n ≤ 3*n by omega)).trans (by
    change _ ≤ 9*t*n^2
    apply le_of_eq;ring))

lemma addWeight (t : ℕ) :
    (written (t+1)).sum = (written t).sum + ((written t).length+∑ i ∈ (written t).toFinset,i) := by
  rw [written,List.sum_append,(segment _).1]

lemma baseWeight : 65536 ≤ (written 64).sum := by
  have b (t : ℕ) : t^3 ≤ 3*(written t).sum+3*t^2 := by
    induction t with
    | zero => decide
    | succ t ih =>
      have g : t^2+1 ≤ (written t).length+t := by
        have h := lengthFloor t
        cases t with
        | zero => decide
        | succ t =>
          rw [Nat.add_sub_cancel] at h
          linarith
      rw [addWeight]
      linarith only [ih,g,Nat.zero_le (∑ i ∈ (written t).toFinset,i)]
  have := b 64
  omega

lemma ratio (t : ℕ) :
    (2*t)^2*(t+1+2)^7 ≤ (2*t+7)^2*(t+2)^7 := by
  ring_nf
  omega

lemma stepGrowth (t w v : ℕ) (ht : 64 ≤ t)
    (old : 65536^2*(t+2)^7 ≤ 66^7*w^2)
    (step : (2*t+7)*w ≤ 2*t*v) :
    65536^2*(t+1+2)^7 ≤ 66^7*v^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < (2*t)^2*(t+2)^7 by positivity)
  calc
    _ = (2*t)^2*(t+1+2)^7*(65536^2*(t+2)^7) := by ring
    _ ≤ (2*t+7)^2*(t+2)^7*(66^7*w^2) := Nat.mul_le_mul (ratio t) old
    _ = (66^7*(t+2)^7)*((2*t+7)*w)^2 := by ring
    _ ≤ (66^7*(t+2)^7)*(2*t*v)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left step 2)
    _ = _ := by ring

lemma extract (t w n : ℕ) (ht : 64 ≤ t)
    (growth : 65536^2*(t+2)^7 ≤ 66^7*w^2) (bound : w ≤ 9*t*n^2) :
    t^5 ≤ 103000*n^4 := by
  apply le_of_mul_le_mul_left _ (show 0 < 65536^2*t^2 by positivity)
  calc
    _ = 65536^2*t^7 := by ring
    _ ≤ 65536^2*(t+2)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ ≤ 66^7*w^2 := growth
    _ ≤ 66^7*(9*t*n^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)
    _ = 66^7*81*(t^2*n^4) := by ring
    _ ≤ 65536^2*103000*(t^2*n^4) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

lemma doubleWindow (t : ℕ) :
    t*(written t).toFinset.card ≤ ∑ i ∈ range (2*t),(written i).toFinset.card := by
  let f := fun i => (written i).toFinset.card
  have le : ∑ _ ∈ range t, f t ≤ ∑ i ∈ range t, f (t+i) := by
    exact sum_le_sum (fun i _ => card_le_card (support_mono (Nat.le_add_right t i)))
  rw [sum_const,card_range,smul_eq_mul] at le
  change _ ≤ ∑ i ∈ range (2*t), f i
  rw [two_mul,sum_range_add]
  exact le.trans (Nat.le_add_left _ _)

lemma massSplit (l : List ℕ) (t : ℕ) :
    (l.filter fun x => decide (x ≤ t)).sum+(l.filter fun x => decide (t < x)).sum=l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rcases le_or_gt x t with h|h
    · simp [h,not_lt.mpr h,add_assoc,ih]
    simp only [List.filter_cons,decide_eq_true_eq,h,not_le.mpr h,
      if_true,if_false,List.sum_cons]
    omega

-- At a fixed stage split all entries by value, at the stage index.
-- Compare the lower part with the length, and the upper part with
-- the sum of distinct labels. Neither test involves a time average.
def H1 : Prop :=
  ∀ t : ℕ, 64 ≤ t →
    7*((written t).filter fun x => decide (x ≤ t)).sum ≤ 2*t*(written t).length

def H2 : Prop :=
  ∀ t : ℕ, 64 ≤ t →
    7*((written t).filter fun x => decide (t < x)).sum ≤ 2*t*(∑ x ∈ (written t).toFinset,x)

lemma growGeneral (W : ℕ → ℕ) (init : 65536 ≤ W 64)
    (up : ∀ t : ℕ, 64 ≤ t → (2*t+7)*W t ≤ 2*t*W (t+1)) (t : ℕ) (ht : 64 ≤ t) :
    65536^2*(t+2)^7 ≤ 66^7*(W t)^2 := by
  induction t, ht using Nat.le_induction with
  | base =>
    rw [show (64:ℕ)+2=66 by rfl,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left init 2)
  | succ t ht ih => exact stepGrowth t _ _ ht ih (up t ht)

lemma lower (lo : H1) (hi : H2) (t : ℕ) (ht : 64 ≤ t) :
    t^5 ≤ 103000*(written t).toFinset.card^4 := by
  apply extract t (written t).sum _ ht _ (weightBound t (by omega))
  refine growGeneral (fun j => (written j).sum) baseWeight ?_ t ht
  intro j hj
  rw [addWeight]
  linarith only [lo j hj,hi j hj,massSplit (written j) j]

theorem main : H1 → H2 → OMA.R_oeis_a055190_R3.H1 := by
  intro lo hi C
  let t := 64 + 103000*(4*C)^4
  have ht : 64 ≤ t := by unfold t;omega
  have h := lower lo hi t ht
  have nt : 4*C*t < (written t).toFinset.card := by
    by_contra! hn
    have u := h.trans (Nat.mul_le_mul_left 103000 (Nat.pow_le_pow_left hn 4))
    have z : 103000*(4*C)^4 < t := by unfold t;omega
    have e := Nat.mul_lt_mul_of_pos_right z (show 0 < t^4 by positivity)
    linarith only [e,u]
  refine ⟨2*t,?_⟩
  apply lt_of_lt_of_le _ (doubleWindow t)
  linarith only [Nat.mul_lt_mul_of_pos_left nt (by omega : 0<t)]

end OMA.R_oeis_a055190_R3_H1_R1
