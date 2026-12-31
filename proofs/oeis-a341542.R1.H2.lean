import OMAReductions.R_oeis_a341542_R1

-- Step oeis-a341542.R1.H2: hypothesis H2 of reduction oeis-a341542.R1
-- Credit: @PythonProgrammer77
-- H2 := ∃ u d : ℕ → ℕ, Chart u d

open OMA.S_oeis_a341542
open Finset

namespace Spiral341542

lemma start_succ (j : ℕ) : start (j+1) = start j + (j / 2 + 1) := by
  simp only [start, sum_range_succ]

lemma increasing : StrictMono start :=
  strictMono_nat_of_lt_succ (fun j => by rw [start_succ]; omega)

lemma segment (s : ℕ) : start (seg s) ≤ s ∧ s < start (seg s+1) := by
  let j := Nat.findGreatest (fun k => start k ≤ s) s
  have hj : start j ≤ s := Nat.findGreatest_spec (P := fun k => start k ≤ s)
    (Nat.zero_le s) (by simp [start])
  have hnext : s < start (j+1) := by
    by_contra! h
    exact (Nat.not_succ_le_self j) (Nat.le_findGreatest (P := fun k => start k ≤ s)
      ((increasing.id_le _).trans h) h)
  have eq : ((range (s+1)).filter fun k => start k ≤ s) = range (j+1) := by
    ext k
    simp only [mem_filter, mem_range]
    constructor
    · intro hk
      exact increasing.lt_iff_lt.mp (hk.2.trans_lt hnext)
    · intro hk
      have ht := (increasing.monotone (Nat.le_of_lt_succ hk)).trans hj
      exact ⟨Nat.lt_succ_of_le ((increasing.id_le k).trans ht),ht⟩
  have hseg : seg s = j := by rw [seg,eq,card_range,Nat.add_sub_cancel]
  rw [hseg]
  exact ⟨hj,hnext⟩

lemma advance (s : ℕ) : pos (s+1+1) = pos (s+1) + vec (seg s) := by
  simp only [pos,Nat.add_sub_cancel,sum_range_succ]

lemma walk (j r : ℕ) (hr : r ≤ j / 2 + 1) :
    pos (start j + r + 1) =
      ((pos (start j+1)).1 + r * (vec j).1, (pos (start j+1)).2 + r * (vec j).2) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have sj : seg (start j+r) = j := by
      obtain ⟨hl,hu⟩ := segment (start j+r)
      have h₁ := increasing.lt_iff_lt.mp (lt_of_le_of_lt (Nat.le_add_right (start j) r) hu)
      have h₂ := increasing.lt_iff_lt.mp (hl.trans_lt
        (show start j+r < start (j+1) by rw [start_succ]; omega))
      omega
    rw [← Nat.add_assoc,advance,sj,ih (by omega)]
    ext <;> simp <;> ring

lemma corner (j : ℕ) :
    pos (start (j+1)+1) =
      ((pos (start j+1)).1 + (↑(j/2+1 : ℕ) : ℤ) * (vec j).1,
       (pos (start j+1)).2 + (↑(j/2+1 : ℕ) : ℤ) * (vec j).2) := by
  rw [start_succ]
  exact walk j _ le_rfl

lemma v₀ (k : ℕ) : vec (4*k) = (1,0) := by simp [vec]
lemma v₁ (k : ℕ) : vec (4*k+1) = (0,1) := by simp [vec, Nat.add_mod]
lemma v₂ (k : ℕ) : vec (4*k+2) = (-1,0) := by simp [vec, Nat.add_mod]
lemma v₃ (k : ℕ) : vec (4*k+3) = (0,-1) := by simp [vec, Nat.add_mod]

lemma base (k : ℕ) : pos (start (4*k)+1) = (-(k:ℤ),-(k:ℤ)) := by
  induction k with
  | zero => simp [start,pos]; rfl
  | succ k ih =>
    rw [show 4*(k+1) = 4*k+3+1 by omega,corner,
        show 4*k+3 = 4*k+2+1 by omega,corner,
        show 4*k+2 = 4*k+1+1 by omega,corner,corner,
        v₀,v₁,v₂,v₃,ih]
    simp only [Prod.mk.injEq, mul_one, mul_zero, mul_neg, Nat.cast_add, Nat.cast_one]
    constructor <;> omega

/-- A turn takes the bottom, right, top and left edges in this order.
The initial corner of each segment belongs to it, the final corner does not. -/
lemma sides (s : ℕ) :
    ∃ k r : ℕ,
      (s = start (4*k) + r ∧ r ≤ 2*k ∧
        pos (s+1) = (-(k:ℤ)+r,-(k:ℤ))) ∨
      (s = start (4*k+1) + r ∧ r ≤ 2*k ∧
        pos (s+1) = ((k:ℤ)+1,-(k:ℤ)+r)) ∨
      (s = start (4*k+2) + r ∧ r ≤ 2*k+1 ∧
        pos (s+1) = ((k:ℤ)+1-r,(k:ℤ)+1)) ∨
      (s = start (4*k+3) + r ∧ r ≤ 2*k+1 ∧
        pos (s+1) = (-(k:ℤ)-1,(k:ℤ)+1-r)) := by
  obtain ⟨hl,hu⟩ := segment s
  rw [start_succ] at hu
  let k := seg s / 4
  let r := s - start (seg s)
  have hs : s = start (seg s)+r := by unfold r; omega
  have hr : r ≤ seg s/2 := by omega
  have hw : pos (s+1) =
      ((pos (start (seg s)+1)).1 + r * (vec (seg s)).1,
       (pos (start (seg s)+1)).2 + r * (vec (seg s)).2) :=
    congrArg (fun t => pos (t+1)) hs |>.trans (walk _ _ (by omega))
  refine ⟨k,r,?_⟩
  have hc : seg s = 4*k ∨ seg s = 4*k+1 ∨ seg s = 4*k+2 ∨ seg s = 4*k+3 := by
    unfold k; omega
  rcases hc with h|h|h|h <;> rw [h] at hs hr hw
  · refine Or.inl ⟨hs,by omega,?_⟩
    rw [hw,v₀,base]; simp
  · refine Or.inr (Or.inl ⟨hs,by omega,?_⟩)
    rw [hw,v₁,corner,v₀,base]
    simp only [Prod.mk.injEq, mul_one, mul_zero, Nat.cast_add, Nat.cast_one]
    constructor <;> omega
  · refine Or.inr (Or.inr (Or.inl ⟨hs,by omega,?_⟩))
    rw [hw,v₂,show 4*k+2 = 4*k+1+1 by omega,corner,v₁,corner,v₀,base]
    simp only [Prod.mk.injEq, mul_one, mul_zero, mul_neg, Nat.cast_add, Nat.cast_one]
    constructor <;> omega
  · refine Or.inr (Or.inr (Or.inr ⟨hs,by omega,?_⟩))
    rw [hw,v₃,show 4*k+3 = 4*k+2+1 by omega,corner,v₂,
        show 4*k+2 = 4*k+1+1 by omega,corner,v₁,corner,v₀,base]
    simp only [Prod.mk.injEq, mul_one, mul_zero, mul_neg, Nat.cast_add, Nat.cast_one]
    constructor <;> omega

/-- The coordinates recover the turn and then the offset. -/
lemma unique : Function.Injective (fun s : ℕ => pos (s+1)) := by
  intro s t he
  change pos (s+1) = pos (t+1) at he
  obtain ⟨k,r,h⟩ := sides s
  obtain ⟨l,q,g⟩ := sides t
  rcases h with ⟨hs,hr,es⟩|⟨hs,hr,es⟩|⟨hs,hr,es⟩|⟨hs,hr,es⟩ <;>
    rcases g with ⟨ht,hq,et⟩|⟨ht,hq,et⟩|⟨ht,hq,et⟩|⟨ht,hq,et⟩ <;>
    rw [es,et,Prod.mk.injEq] at he <;>
    try omega
  all_goals
    have kl : k = l := by omega
    subst l
    omega

lemma unit (n : ℕ) (hn : 1 ≤ n) :
    |(pos (n+1)).1 - (pos n).1| + |(pos (n+1)).2 - (pos n).2| = 1 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [advance]
  simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left, vec]
  split_ifs <;> norm_num

lemma two_more (S : Finset ℕ) (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (hc : #S ≤ 4) : ∃ u d : ℕ, ∀ m ∈ S, m = x ∨ m = y ∨ m = u ∨ m = d := by
  let L := (S.erase x).erase y
  have hl : #L ≤ 2 := by
    have h := mem_erase.mpr ⟨hne.symm,hy⟩
    unfold L
    rw [card_erase_of_mem h, card_erase_of_mem hx]
    omega
  suffices ∃ u d : ℕ, ∀ m ∈ L, m = u ∨ m = d by
    obtain ⟨u,d,h⟩ := this
    refine ⟨u,d,fun m hm => ?_⟩
    by_cases a : m = x
    · exact .inl a
    by_cases b : m = y
    · exact .inr (.inl b)
    exact .inr (.inr (h m (mem_erase.mpr ⟨b,mem_erase.mpr ⟨a,hm⟩⟩)))
  by_cases hh : L.Nonempty
  · obtain ⟨u,hu⟩ := hh
    by_cases hg : (L.erase u).Nonempty
    · obtain ⟨d,hd⟩ := hg
      have h : #(L.erase u) ≤ 1 := by rw [card_erase_of_mem hu]; omega
      refine ⟨u,d,fun m hm => or_iff_not_imp_left.mpr fun hmu => ?_⟩
      exact card_le_one.mp h m (mem_erase.mpr ⟨hmu,hm⟩) d hd
    · exact ⟨u,u,fun m hm => or_iff_not_imp_left.mpr fun hmu =>
        (hg ⟨m,mem_erase.mpr ⟨hmu,hm⟩⟩).elim⟩
  · exact ⟨0,0,fun m hm => (hh ⟨m,hm⟩).elim⟩

lemma local_chart (n : ℕ) : ∃ u d : ℕ, 2 ≤ n → ∀ m : ℕ, 1 ≤ m →
    |(pos m).1 - (pos n).1| + |(pos m).2 - (pos n).2| = 1 →
    m = n - 1 ∨ m = n + 1 ∨ m = u ∨ m = d := by
  by_cases hn : 2 ≤ n
  case neg => exact ⟨0,0,fun h => (hn h).elim⟩
  let label := fun p => Function.invFun (fun s => pos (s+1)) p + 1
  have restore (m : ℕ) (hm : 1 ≤ m) : label (pos m) = m := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    exact congrArg (· + 1) (Function.leftInverse_invFun unique s)
  let x := (pos n).1
  let y := (pos n).2
  let S : Finset ℕ := {label (x+1,y),label (x-1,y),label (x,y+1),label (x,y-1)}
  have has (m : ℕ) (hm : 1 ≤ m)
      (ha : |(pos m).1 - x| + |(pos m).2 - y| = 1) : m ∈ S := by
    have h : pos m = (x+1,y) ∨ pos m = (x-1,y) ∨ pos m = (x,y+1) ∨ pos m = (x,y-1) := by
      simp only [Prod.ext_iff]
      simp only [abs_eq_max_neg] at ha
      omega
    rw [← restore m hm]
    rcases h with h|h|h|h <;> rw [h] <;> simp [S]
  have hp : n-1 ∈ S := by
    apply has _ (by omega)
    have h := unit (n-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
    rw [abs_sub_comm, abs_sub_comm (pos (n-1)).2]
    exact h
  have hq := has (n+1) (by omega) (unit n (by omega))
  have hcard : #S ≤ 4 := by
    unfold S
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)))
  obtain ⟨u,d,h⟩ := two_more S _ _ hp hq (by omega) hcard
  exact ⟨u,d,fun _ m hm ha => h m (has m hm ha)⟩

end Spiral341542

theorem OMA.solution : OMA.R_oeis_a341542_R1.H2 := by
  choose u d h using Spiral341542.local_chart
  exact ⟨u,d,h⟩
