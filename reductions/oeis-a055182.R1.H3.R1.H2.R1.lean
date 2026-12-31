import OMAReductions.R_oeis_a055182_R1_H3_R1
import Mathlib

/-!
# Two kinds of repetition in high count reports
Credit: @Zihanbubu. Source: https://oeis.org/A055182.
Source for the count update and persistence: @winsid96, PR #358592.
Use the seed 4 convention of the statement. Freeze any cutoff m.
J indexes all reports above m in a single segment, and F is the set
of different values reported there. The mass in the parent counts
all such reports, while support growth counts exactly those in F that
were not already present. We prove both identities for every cutoff.
The two open estimates concern simultaneous repetitions and old values,
respectively, with the cutoff frozen at each observation time.
-/

namespace OMA.R_oeis_a055182_R1_H3_R1_H2_R1
open OMA.S_oeis_a055182
open OMA.R_oeis_a055182_R1_H3_R1
open Finset
open scoped Classical

private theorem visits (n x : ℕ) :
    ((range n).filter fun i => x ∈ (stage i).toFinset).card ≤ (stage n).count x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [count_step, range_add_one, filter_insert]
    have h : n ∉ (range n).filter fun i => x ∈ (stage i).toFinset := by simp
    by_cases e : x ∈ stage n
    · rw [if_pos (List.mem_toFinset.mpr e), card_insert_of_notMem h, if_pos e]
      omega
    · rw [if_neg (by simpa using e : x ∉ (stage n).toFinset)]
      omega

private theorem update (s x : ℕ) :
    let R := fun t => (stage t).count x -
      ((range t).filter fun i => x ∈ (stage i).toFinset).card
    R (s+1) = R s + ((stage s).toFinset.filter fun j => (stage s).count j = x).card := by
  dsimp only
  rw [count_step, range_add_one, filter_insert]
  have h : s ∉ (range s).filter fun i => x ∈ (stage i).toFinset := by simp
  have v := visits s x
  by_cases e : x ∈ stage s
  · rw [if_pos (List.mem_toFinset.mpr e), card_insert_of_notMem h, if_pos e]
    omega
  · rw [if_neg (by simpa using e : x ∉ (stage s).toFinset), if_neg e]
    omega

private theorem rows (m s : ℕ) :
  let S := fun t => (stage t).toFinset
  let c := fun t x => (stage t).count x
  let J := fun m s => (S s).filter fun j => m < c s j
  let F := fun m s => (J m s).image (c s)
  let U := fun m t => (S t).filter fun x => m < x
  let R := fun t x => c t x - ((range t).filter fun i => x ∈ S i).card
  (∑ x ∈ U m (s+1), R (s+1) x) = (∑ x ∈ U m s, R s x) + (J m s).card ∧
  (U m (s+1)).card + (F m s ∩ S s).card = (U m s).card + (F m s).card := by
  let S := fun t => (stage t).toFinset
  let c := fun t x => (stage t).count x
  let J := (S s).filter fun j => m < c s j
  let F := J.image (c s)
  let U := fun t => (S t).filter fun x => m < x
  let R := fun t x => c t x - ((range t).filter fun i => x ∈ S i).card
  have sub : U s ⊆ U (s+1) := by
    intro x hx
    obtain ⟨h,h'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨stage_subset (Nat.le_succ s) h,h'⟩
  have img : F ⊆ U (s+1) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨h,h'⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨emitted s j h,h'⟩
  have parts : U (s+1) = F ∪ U s := by
    apply Subset.antisymm _ (union_subset img sub)
    intro x hx
    obtain ⟨h,gt⟩ := mem_filter.mp hx
    by_cases e : x ∈ stage s
    · exact mem_union_right _ (mem_filter.mpr ⟨List.mem_toFinset.mpr e,gt⟩)
    have h1 : 0 < (stage (s+1)).count x := List.count_pos_iff.mpr (List.mem_toFinset.mp h)
    rw [count_step, List.count_eq_zero_of_not_mem e, if_neg e] at h1
    have hp : 0 < ((S s).filter fun j => c s j = x).card := by
      simpa only [zero_add] using h1
    obtain ⟨j,hj⟩ := card_pos.mp hp
    obtain ⟨hj,eq⟩ := mem_filter.mp hj
    exact mem_union_left _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,eq.symm ▸ gt⟩,eq⟩)
  have old : F ∩ S s = F ∩ U s := by
    ext x
    simp only [mem_inter]
    constructor
    · exact fun h => ⟨h.1,mem_filter.mpr ⟨h.2,(mem_filter.mp (img h.1)).2⟩⟩
    · exact fun h => ⟨h.1,(mem_filter.mp h.2).1⟩
  constructor
  · change (∑ x ∈ U (s+1), R (s+1) x) = (∑ x ∈ U s, R s x) + J.card
    have keep : (∑ x ∈ U s, R s x) = ∑ x ∈ U (s+1), R s x := by
      apply sum_subset sub
      intro x hx h
      have e : x ∉ stage s := fun he => h (mem_filter.mpr
        ⟨List.mem_toFinset.mpr he,(mem_filter.mp hx).2⟩)
      dsimp only [R,c]
      rw [List.count_eq_zero_of_not_mem e, Nat.zero_sub]
    have flip : (∑ x ∈ U (s+1), ((S s).filter fun j => c s j = x).card) = J.card := by
      simp only [J, card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      have iff : c s j ∈ U (s+1) ↔ m < c s j :=
        ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨emitted s j hj,h⟩⟩
      simp [iff]
    rw [keep, ← flip, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => update s x
  · change (U (s+1)).card + (F ∩ S s).card = (U s).card + F.card
    rw [parts, old, card_union_add_card_inter, Nat.add_comm]

def H1 : Prop :=
  let S := fun t => (stage t).toFinset
  let c := fun t x => (stage t).count x
  let J := fun m s => (S s).filter fun j => m < c s j
  let F := fun m s => (J m s).image (c s)
  let U := fun m t => (S t).filter fun x => m < x
  let R := fun t x => c t x - ((range t).filter fun i => x ∈ S i).card
  ∀ m t : ℕ,
    (∑ x ∈ U m t, R t x) = (U m 0).card + ∑ s ∈ range t, (J m s).card ∧
    (U m t).card + (∑ s ∈ range t, (F m s ∩ S s).card) =
      (U m 0).card + ∑ s ∈ range t, (F m s).card

def H2 : Prop :=
  let S := fun t => (stage t).toFinset
  let c := fun t x => (stage t).count x
  let J := fun m s => (S s).filter fun j => m < c s j
  let F := fun m s => (J m s).image (c s)
  ∃ K : ℕ, ∀ N ≥ K,
    8*(∑ t ∈ range N, ∑ s ∈ range t, (J (S t).card s).card) ≤
    9*(∑ t ∈ range N, ∑ s ∈ range t, (F (S t).card s).card)

def H3 : Prop :=
  let S := fun t => (stage t).toFinset
  let c := fun t x => (stage t).count x
  let J := fun m s => (S s).filter fun j => m < c s j
  let F := fun m s => (J m s).image (c s)
  ∀ B : ℕ, ∃ N ≥ B,
    4*(∑ t ∈ range N, ∑ s ∈ range t, (F (S t).card s ∩ S s).card) ≤
    ∑ t ∈ range N, ∑ s ∈ range t, (F (S t).card s).card

theorem reports : H1 := by
  intro m t
  let S := fun t => (stage t).toFinset
  let c := fun t x => (stage t).count x
  let J := fun m s => (S s).filter fun j => m < c s j
  let F := fun m s => (J m s).image (c s)
  let U := fun m t => (S t).filter fun x => m < x
  let R := fun t x => c t x - ((range t).filter fun i => x ∈ S i).card
  induction t with
  | zero =>
    have init : (∑ x ∈ U m 0, R 0 x) = (U m 0).card := by
      calc
        _ = ∑ _x ∈ U m 0, (1:ℕ) := by
          apply sum_congr rfl
          intro x hx
          have hm : x ∈ S 0 := (mem_filter.mp hx).1
          have : x = 4 := by simpa [S,stage] using hm
          simp [this,R,c,stage]
        _ = _ := by simp
    exact ⟨by simpa only [sum_range_zero, add_zero] using init,by simp⟩
  | succ t ih =>
    obtain ⟨h,g⟩ := rows m t
    change (∑ x ∈ U m (t+1), R (t+1) x) =
        (U m 0).card + ∑ s ∈ range (t+1), (J m s).card ∧
      (U m (t+1)).card + (∑ s ∈ range (t+1), (F m s ∩ S s).card) =
        (U m 0).card + ∑ s ∈ range (t+1), (F m s).card
    simp only [sum_range_succ]
    constructor
    · exact h.trans (by rw [ih.1, add_assoc])
    · have hrow : (U m (t+1)).card + (F m t ∩ S t).card =
          (U m t).card + (F m t).card := g
      rw [← add_assoc, add_right_comm, hrow, add_right_comm, ih.2]
      exact add_assoc _ _ _

theorem main : H1 → H2 → H3 → OMA.R_oeis_a055182_R1_H3_R1.H2 := by
  intro track simultaneous old B
  obtain ⟨K,hK⟩ := simultaneous
  obtain ⟨N,hn,ho⟩ := old (max B K)
  refine ⟨N,le_trans (le_max_left _ _) hn,?_⟩
  have hs := hK N (le_trans (le_max_right _ _) hn)
  let S := fun t => (stage t).toFinset
  let c := fun t x => (stage t).count x
  let J := fun m s => (S s).filter fun j => m < c s j
  let F := fun m s => (J m s).image (c s)
  let U := fun m t => (S t).filter fun x => m < x
  let R := fun t x => c t x - ((range t).filter fun i => x ∈ S i).card
  have first :
      (∑ t ∈ range N, ∑ x ∈ U (S t).card t, R t x) =
      (∑ t ∈ range N, (U (S t).card 0).card) +
        ∑ t ∈ range N, ∑ s ∈ range t, (J (S t).card s).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun t _ => (track (S t).card t).1
  have second :
      (∑ t ∈ range N, (U (S t).card t).card) +
      (∑ t ∈ range N, ∑ s ∈ range t, (F (S t).card s ∩ S s).card) =
      (∑ t ∈ range N, (U (S t).card 0).card) +
        ∑ t ∈ range N, ∑ s ∈ range t, (F (S t).card s).card := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => (track (S t).card t).2
  change 2*(∑ t ∈ range N, ∑ x ∈ U (S t).card t, R t x) ≤
    3*(∑ t ∈ range N, (U (S t).card t).card)
  change 8*(∑ t ∈ range N, ∑ s ∈ range t, (J (S t).card s).card) ≤
    9*(∑ t ∈ range N, ∑ s ∈ range t, (F (S t).card s).card) at hs
  change 4*(∑ t ∈ range N, ∑ s ∈ range t, (F (S t).card s ∩ S s).card) ≤
    ∑ t ∈ range N, ∑ s ∈ range t, (F (S t).card s).card at ho
  omega

end OMA.R_oeis_a055182_R1_H3_R1_H2_R1
