import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Credit: @drdedge. Root problem by @Hennyrick.
/-!
Process a list of demands from small radii to large. For every subset,
maintain a packing that pays for the weight currently in the subset.
The new ball only receives its deficit, so it suffices to retain the
old packing outside the ball. This avoids summing bounds over scales.
-/
open Finset
open scoped Classical
noncomputable section
namespace BallDemands

variable {I E : Type} [Fintype I] [PseudoMetricSpace E] (x : I → E) (a : ℕ)

private def Mass (w : I → ℝ) (i : I) (r : ℝ) :=
  ∑ j, if dist (x i) (x j) < r then w j else 0

private def Paid (D : Finset (I × ℝ)) (w : I → ℝ) :=
  ∀ U : Finset I, ∃ (S : Finset I) (r : I → ℝ), S ⊆ U ∧
    (∀ i ∈ S, (i,r i) ∈ D) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → r i ≤ dist (x i) (x j)) ∧
    ∑ j ∈ U, w j ≤ ∑ j ∈ S, r j ^ a

private theorem increase (w : I → ℝ) (i : I) (r : ℝ) (hr : 0 < r)
    (nw : ∀ j, 0 ≤ w j)
    {D : Finset (I × ℝ)} (old : Paid x a D w)
    (last : ∀ p ∈ D, p.2 ≤ r) (gap : Mass x w i r < r^a) :
    ∃ v : I → ℝ, (∀ j, w j ≤ v j) ∧ r^a ≤ Mass x v i r ∧
      Paid x a (insert (i,r) D) v := by
  let δ := r^a - Mass x w i r
  let v := fun j => w j + if j = i then δ else 0
  have le : ∀ j, w j ≤ v j := by
    intro j
    dsimp [v]
    exact le_add_of_nonneg_right (ite_nonneg (sub_nonneg.mpr gap.le) le_rfl)
  have eq : Mass x v i r = r^a := by
    unfold Mass
    rw [← Finset.sum_filter]
    simp only [v, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_filter,
      Finset.mem_univ, true_and, dist_self, hr, ↓reduceIte]
    rw [Finset.sum_filter]
    exact add_sub_cancel _ _
  refine ⟨v,le,eq.ge,?_⟩
  intro U
  by_cases inside : i ∈ U
  · let T := U.filter (fun j => ¬ dist (x i) (x j) < r)
    obtain ⟨S,b,sub,mem,sep,pay⟩ := old T
    have outside (j) (h : j ∈ T) := (Finset.mem_filter.mp h).2
    have ni : i ∉ T := fun h => outside i h (by simpa using hr)
    have ns : i ∉ S := fun h => ni (sub h)
    let c := fun j => if j = i then r else b j
    have co (j) (hj : j ∈ S) : c j = b j := by simp [c, ne_of_mem_of_not_mem hj ns]
    have ci : c i = r := by simp [c]
    refine ⟨insert i S,c,Finset.insert_subset inside
      (sub.trans (Finset.filter_subset _ _)), ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · rw [ci]
        exact Finset.mem_insert_self _ _
      · rw [co j h]
        exact Finset.mem_insert_of_mem (mem j h)
    · intro j hj k hk ne
      rcases Finset.mem_insert.mp hj with hj|hj <;>
        rcases Finset.mem_insert.mp hk with hk|hk
      · exact (ne (hj.trans hk.symm)).elim
      · rw [hj,ci]
        exact le_of_not_gt (outside k (sub hk))
      · rw [hk,co j hj,dist_comm]
        exact (last _ (mem j hj)).trans (le_of_not_gt (outside j (sub hj)))
      · rw [co j hj]
        exact sep j hj k hk ne
    · rw [Finset.sum_insert ns, ci, Finset.sum_congr rfl
        (show ∀ j ∈ S, c j ^ a = b j ^ a from fun j hj => by rw [co j hj])]
      rw [← Finset.sum_filter_add_sum_filter_not U (fun j => dist (x i) (x j) < r)]
      apply add_le_add
      · rw [← eq, Mass, ← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact fun j hj => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
        · exact fun j _ _ => (nw j).trans (le j)
      · apply le_trans _ pay
        apply le_of_eq
        apply Finset.sum_congr rfl
        intro j hj
        simp [v, ne_of_mem_of_not_mem (show j ∈ T from hj) ni]
  · obtain ⟨S,b,sub,mem,sep,pay⟩ := old U
    refine ⟨S,b,sub,fun j h => Finset.mem_insert_of_mem (mem j h),sep,?_⟩
    apply le_trans _ pay
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro j hj
    simp [v, ne_of_mem_of_not_mem hj inside]

private theorem build (D : Finset (I × ℝ)) (pos : ∀ p ∈ D, 0 < p.2) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ Paid x a D w ∧
      ∀ p ∈ D, p.2 ^ a ≤ Mass x w p.1 p.2 := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases hd : D.Nonempty
    · obtain ⟨⟨i,r⟩,hi,hm⟩ := D.exists_max_image Prod.snd hd
      let T := D.erase (i,r)
      have sub : T ⊆ D := Finset.erase_subset _ _
      obtain ⟨w,nw,pay,low⟩ := ih T (Finset.erase_ssubset hi) (fun p h => pos p (sub h))
      have last : ∀ p ∈ T, p.2 ≤ r := fun p h => hm p (sub h)
      have eq : insert (i,r) T = D := Finset.insert_erase hi
      by_cases ok : r^a ≤ Mass x w i r
      · refine ⟨w,nw,?_,?_⟩
        · intro U
          obtain ⟨S,b,h,m,s,v⟩ := pay U
          exact ⟨S,b,h,fun j hj => sub (m j hj),s,v⟩
        · intro p hp
          by_cases e : p = (i,r)
          · subst p
            exact ok
          exact low p (Finset.mem_erase.mpr ⟨e,hp⟩)
      obtain ⟨v,le,lb,pv⟩ := increase x a w i r (pos _ hi) nw pay last (lt_of_not_ge ok)
      rw [eq] at pv
      refine ⟨v,fun j => (nw j).trans (le j),pv,?_⟩
      intro p hp
      by_cases e : p = (i,r)
      · subst p
        exact lb
      apply (low p (Finset.mem_erase.mpr ⟨e,hp⟩)).trans
      apply Finset.sum_le_sum
      intro j _
      split
      · exact le j
      · exact le_rfl
    · rw [Finset.not_nonempty_iff_eq_empty.mp hd]
      exact ⟨fun _ => 0,fun _ => le_rfl, fun _ => ⟨∅,fun _ => 0,by simp⟩,by simp⟩

end BallDemands

open BallDemands
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro N k x t C ht _ pack
  let B := insert (1 : ℝ) (Finset.univ.image
    (fun p : Fin N × Fin N => dist (x p.1) (x p.2)))
  let R := B.filter (fun r => t ≤ r ∧ r ≤ 1)
  let D := (Finset.univ : Finset (Fin N)) ×ˢ R
  have bounds (p) (h : p ∈ D) : t ≤ p.2 ∧ p.2 ≤ 1 :=
    (Finset.mem_filter.mp (Finset.mem_product.mp h).2).2
  obtain ⟨w,nw,pay,low⟩ := build x (2*k) D (fun p h => ht.trans_le (bounds p h).1)
  refine ⟨w,nw,?_,?_⟩
  · obtain ⟨S,r,_,mem,sep,p⟩ := pay Finset.univ
    exact p.trans (pack S r (fun i h => bounds _ (mem i h)) sep)
  intro i r tr ro
  let L := R.filter (fun s => r ≤ s)
  have one : (1 : ℝ) ∈ L := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, tr.trans ro,le_rfl⟩,ro⟩
  let s := L.min' ⟨1,one⟩
  obtain ⟨sr,rs⟩ := Finset.mem_filter.mp (show s ∈ L from Finset.min'_mem _ _)
  have so := (Finset.mem_filter.mp sr).2.2
  apply (pow_le_pow_left₀ (ht.le.trans tr) rs (2*k)).trans
  apply (low (i,s) (Finset.mem_product.mpr ⟨Finset.mem_univ _,sr⟩)).trans
  apply Finset.sum_le_sum
  intro j _
  have iff : dist (x i) (x j) < s ↔ dist (x i) (x j) < r := by
    refine ⟨fun h => ?_,fun h => h.trans_le rs⟩
    by_contra! no
    have mem : dist (x i) (x j) ∈ B :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)
    exact h.not_ge (Finset.min'_le L _ (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨mem,tr.trans no,h.le.trans so⟩,no⟩))
  simp only [iff,le_refl]
