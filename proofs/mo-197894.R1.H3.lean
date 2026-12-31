import OMAReductions.R_mo_197894_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/218239
/-! Retain the original deletion and averaging argument. For the pointwise
inequality, take an optimal subsequence A on the entire interval and B on its
interior. Cut just before the earliest member of B that cannot be followed
by a later member of A. If there is no obstruction, cut at the last index.
The obstruction gives the comparison needed for the opposite splice. -/

namespace OMASolution
open Finset OMA.S_mo_197894
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/799c32a50c82521c1ed5a36d42508e56882ca478/proofs/mo-197894.R1.H3.lean#L14-L16 (via LTS Wiki)
private noncomputable def best {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (s : Finset α) : ℕ :=
  s.powerset.sup (fun t => if StrictMonoOn f (t : Set α) then t.card else 0)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/799c32a50c82521c1ed5a36d42508e56882ca478/proofs/mo-197894.R1.H3.lean#L18-L23 (via LTS Wiki)
private theorem card_le_best {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} {s t : Finset α} (ht : t ⊆ s) (h : StrictMonoOn f (t : Set α)) :
    t.card ≤ best f s := by
  have b := Finset.le_sup (f := fun u : Finset α =>
    if StrictMonoOn f (u : Set α) then u.card else 0) (Finset.mem_powerset.mpr ht)
  simpa [best, h] using b

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/799c32a50c82521c1ed5a36d42508e56882ca478/proofs/mo-197894.R1.H3.lean#L25-L33 (via LTS Wiki)
private theorem best_witness {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (s : Finset α) :
    ∃ t ⊆ s, StrictMonoOn f (t : Set α) ∧ t.card = best f s := by
  let F := fun t : Finset α => if StrictMonoOn f (t : Set α) then t.card else 0
  obtain ⟨t, ht, h⟩ := s.powerset.exists_mem_eq_sup ⟨∅, Finset.mem_powerset.mpr (empty_subset _)⟩ F
  by_cases hm : StrictMonoOn f (t : Set α)
  · exact ⟨t, Finset.mem_powerset.mp ht, hm, by simpa [best, F, hm] using h.symm⟩
  · refine ⟨∅, empty_subset _, by intro a ha; simp at ha, ?_⟩
    simpa [best, F, hm] using h.symm

/-- Combine the left part of one increasing subsequence and the right
part of another, using a strict cut to preserve cardinality. -/
private theorem stitch {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} {A B S : Finset α}
    (ha : StrictMonoOn f (A : Set α)) (hb : StrictMonoOn f (B : Set α)) (t : α)
    (left : ∀ a ∈ A, a < t → a ∈ S) (right : ∀ b ∈ B, t ≤ b → b ∈ S)
    (sep : ∀ a ∈ A, a < t → ∀ b ∈ B, t ≤ b → f a < f b) :
    (A.filter (· < t)).card + (B.filter (t ≤ ·)).card ≤ best f S := by
  rw [← card_union_of_disjoint (show Disjoint (A.filter (· < t)) (B.filter (t ≤ ·)) from
    disjoint_left.mpr fun _ x y => not_lt.mpr (mem_filter.mp y).2 (mem_filter.mp x).2)]
  apply card_le_best
  · intro a h
    simp only [mem_union,mem_filter] at h
    exact h.elim (fun x => left _ x.1 x.2) (fun x => right _ x.1 x.2)
  intro a ha' b hb' lt
  simp only [mem_coe, mem_union, mem_filter] at ha' hb'
  rcases ha' with ⟨aA,at'⟩|⟨aB,ta⟩ <;> rcases hb' with ⟨bA,bt⟩|⟨bB,tb⟩
  · exact ha aA bA lt
  · exact sep a aA at' b bB tb
  · exact (not_lt.mpr ta (lt.trans bt)).elim
  · exact hb aB bB lt

private theorem four_scores {β : Type*} [LinearOrder β] {n : ℕ} (f : Fin (n+2) → β) :
    best f univ + best f ((univ.erase (0 : Fin (n+2))).erase (Fin.last (n+1))) ≤
      best f (univ.erase (0 : Fin (n+2))) + best f (univ.erase (Fin.last (n+1))) := by
  let r := Fin.last (n+1)
  obtain ⟨A,_,ha,eA⟩ := best_witness f univ
  obtain ⟨B,hB,hb,eB⟩ := best_witness f ((univ.erase (0 : Fin (n+2))).erase r)
  have inside (b) (h : b ∈ B) : 0 < b ∧ b < r := by
    have := hB h
    simp only [mem_erase, mem_univ] at this
    exact ⟨Fin.pos_of_ne_zero this.2.1, lt_of_le_of_ne (Fin.le_last _) this.1⟩
  let D := B.filter fun b => ∃ a ∈ A, b < a ∧ f a ≤ f b
  let C := insert r D
  have hr : r ∈ C := mem_insert_self ..
  let t := C.min' ⟨r,hr⟩
  have tmem : t ∈ C := min'_mem ..
  have tr : t ≤ r := min'_le C _ hr
  have tp : 0 < t := by
    rcases mem_insert.mp tmem with e|u
    · rw [e]; exact Fin.lt_def.mpr (Nat.succ_pos _)
    · exact (inside _ (mem_filter.mp u).1).1
  have left := stitch (S := univ.erase (0 : Fin (n+2))) hb ha t
    (fun b h _ => mem_erase.mpr ⟨(inside b h).1.ne',mem_univ _⟩)
    (fun a _ h => mem_erase.mpr ⟨(tp.trans_le h).ne',mem_univ _⟩)
    (by
      intro b h bt a ha' ta
      by_contra! fail
      have d : b ∈ D := mem_filter.mpr ⟨h,a,ha',bt.trans_le ta,fail⟩
      exact not_le.mpr bt (min'_le C b (mem_insert_of_mem d)))
  have right := stitch (S := univ.erase r) ha hb t
    (fun a _ h => mem_erase.mpr ⟨(h.trans_le tr).ne,mem_univ _⟩)
    (fun b h _ => mem_erase.mpr ⟨(inside b h).2.ne,mem_univ _⟩)
    (by
      intro a aA at' b bB tb
      have hD := (mem_insert.mp tmem).resolve_left (tb.trans_lt (inside _ bB).2).ne
      obtain ⟨tB,z,zA,tz,hz⟩ := mem_filter.mp hD
      exact ((ha aA zA (at'.trans tz)).trans_le hz).trans_le (hb.monotoneOn tB bB tb))
  have split (S : Finset (Fin (n+2))) :
      (S.filter (· < t)).card + (S.filter (t ≤ ·)).card = S.card := by
    simpa using card_filter_add_card_filter_not (s := S) (fun x => x < t)
  rw [← eA, ← eB]
  exact (show A.card + B.card = _ by linarith only [split A,split B]).le.trans
    (Nat.add_le_add left right)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/799c32a50c82521c1ed5a36d42508e56882ca478/proofs/mo-197894.R1.H3.lean#L231-L235 (via LTS Wiki)
private def deletePerm {n : ℕ} (j : Fin (n+1)) (p : Equiv.Perm (Fin (n+1))) :
    Equiv.Perm (Fin n) :=
  (finSuccAboveEquiv j).trans <|
    (Equiv.subtypeEquiv p (fun _ => (not_congr p.injective.eq_iff).symm)).trans
      (finSuccAboveEquiv (p j)).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/799c32a50c82521c1ed5a36d42508e56882ca478/proofs/mo-197894.R1.H3.lean#L237-L244 (via LTS Wiki)
private theorem delete_apply {n : ℕ} (j : Fin (n+1))
    (p : Equiv.Perm (Fin (n+1))) (a : Fin n) :
    (p j).succAbove (deletePerm j p a) = p (j.succAbove a) := by
  have h := (finSuccAboveEquiv (p j)).apply_symm_apply
    ((Equiv.subtypeEquiv p (fun _ => (not_congr p.injective.eq_iff).symm)) (finSuccAboveEquiv j a))
  have := congrArg Subtype.val h
  simpa only [deletePerm, Equiv.trans_apply, finSuccAboveEquiv_apply, Equiv.subtypeEquiv_apply]
    using this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/799c32a50c82521c1ed5a36d42508e56882ca478/proofs/mo-197894.R1.H3.lean#L246-L248 (via LTS Wiki)
private def insertPerm {n : ℕ} (j t : Fin (n+1)) (p : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv' j).trans ((Equiv.optionCongr p).trans (finSuccEquiv' t).symm)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/799c32a50c82521c1ed5a36d42508e56882ca478/proofs/mo-197894.R1.H3.lean#L250-L251 (via LTS Wiki)
private theorem insert_at {n : ℕ} (j t : Fin (n+1)) (p : Equiv.Perm (Fin n)) :
    insertPerm j t p j = t := by simp [insertPerm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/799c32a50c82521c1ed5a36d42508e56882ca478/proofs/mo-197894.R1.H3.lean#L253-L255 (via LTS Wiki)
private theorem insert_above {n : ℕ} (j t : Fin (n+1)) (p : Equiv.Perm (Fin n))
    (a : Fin n) : insertPerm j t p (j.succAbove a) = t.succAbove (p a) := by
  simp [insertPerm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/799c32a50c82521c1ed5a36d42508e56882ca478/proofs/mo-197894.R1.H3.lean#L257-L277 (via LTS Wiki)
private def splitPerm {n : ℕ} (j : Fin (n+1)) :
    Equiv.Perm (Fin (n+1)) ≃ Fin (n+1) × Equiv.Perm (Fin n) where
  toFun p := (p j, deletePerm j p)
  invFun z := insertPerm j z.1 z.2
  left_inv p := by
    apply Equiv.ext
    intro x
    change insertPerm j (p j) (deletePerm j p) x = p x
    refine Fin.succAboveCases j ?_ (fun a => ?_) x
    · exact insert_at _ _ _
    · rw [insert_above, delete_apply]
  right_inv := by
    rintro ⟨t,p⟩
    apply Prod.ext
    · exact insert_at j t p
    · apply Equiv.ext
      intro a
      change deletePerm j (insertPerm j t p) a = p a
      have E := delete_apply j (insertPerm j t p) a
      rw [insert_at, insert_above] at E
      exact (Fin.succAbove_right_injective (p := t)) E

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/799c32a50c82521c1ed5a36d42508e56882ca478/proofs/mo-197894.R1.H3.lean#L279-L285 (via LTS Wiki)
private theorem sum_delete {n : ℕ} (j : Fin (n+1)) (F : Equiv.Perm (Fin n) → ℝ) :
    (∑ p : Equiv.Perm (Fin (n+1)), F (deletePerm j p)) =
      (n+1 : ℝ) * ∑ p : Equiv.Perm (Fin n), F p := by
  calc
    _ = ∑ z : Fin (n+1) × Equiv.Perm (Fin n), F z.2 :=
      Fintype.sum_equiv (splitPerm j) _ _ (fun _ => rfl)
    _ = _ := by rw [Fintype.sum_prod_type]; simp [nsmul_eq_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/799c32a50c82521c1ed5a36d42508e56882ca478/proofs/mo-197894.R1.H3.lean#L287-L306 (via LTS Wiki)
private theorem best_image {α β γ δ : Type*}
    [LinearOrder α] [LinearOrder β] [LinearOrder γ] [LinearOrder δ]
    (e : α ↪o β) (g : α → γ) (f : β → δ) (s : Finset α)
    (h : ∀ a b, g a < g b ↔ f (e a) < f (e b)) : best f (s.image e) = best g s := by
  have grows (t : Finset α) : StrictMonoOn f (↑(t.image e) : Set β) ↔ StrictMonoOn g (t : Set α) := by
    constructor
    · intro hm a ha b hb ha'
      exact (h a b).mpr (hm (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) (e.strictMono ha'))
    · intro hm a ha b hb hab
      obtain ⟨a, ha', rfl⟩ := mem_image.mp ha
      obtain ⟨b, hb', rfl⟩ := mem_image.mp hb
      exact (h a b).mp (hm ha' hb' (e.lt_iff_lt.mp hab))
  apply le_antisymm
  · obtain ⟨t, ht, hm, E⟩ := best_witness f (s.image e)
    obtain ⟨v, hv, rfl⟩ := Finset.subset_image_iff.mp ht
    rw [← E, Finset.card_image_of_injective _ e.injective]
    exact card_le_best hv ((grows v).mp hm)
  · obtain ⟨t, ht, hm, E⟩ := best_witness g s
    rw [← E, ← Finset.card_image_of_injective t e.injective]
    exact card_le_best (Finset.image_subset_image ht) ((grows t).mpr hm)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/799c32a50c82521c1ed5a36d42508e56882ca478/proofs/mo-197894.R1.H3.lean#L308-L317 (via LTS Wiki)
private theorem best_delete {n : ℕ} (p : Equiv.Perm (Fin (n+1)))
    (j : Fin (n+1)) (s : Finset (Fin n)) :
    best p (s.image j.succAbove) = best (deletePerm j p) s := by
  apply best_image (Fin.succAboveOrderEmb j)
  intro a b
  have h := (Fin.succAboveOrderEmb (p j)).lt_iff_lt
    (a := deletePerm j p a) (b := deletePerm j p b)
  change (p j).succAbove (deletePerm j p a) < (p j).succAbove (deletePerm j p b) ↔ _ at h
  change deletePerm j p a < deletePerm j p b ↔ p (j.succAbove a) < p (j.succAbove b)
  simpa only [delete_apply] using h.symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/799c32a50c82521c1ed5a36d42508e56882ca478/proofs/mo-197894.R1.H3.lean#L319-L324 (via LTS Wiki)
private theorem best_lis {n : ℕ} (p : Equiv.Perm (Fin n)) : best p univ = lis p := by
  have h : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by ext; simp
  unfold best lis
  apply Finset.sup_congr h
  intro t _
  split_ifs <;> simp_all

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/799c32a50c82521c1ed5a36d42508e56882ca478/proofs/mo-197894.R1.H3.lean#L326-L329 (via LTS Wiki)
private theorem univ_image_above {n : ℕ} (j : Fin (n+1)) :
    (Finset.univ : Finset (Fin n)).image j.succAbove = univ.erase j := by
  ext a
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/799c32a50c82521c1ed5a36d42508e56882ca478/proofs/mo-197894.R1.H3.lean#L331-L338 (via LTS Wiki)
private theorem middle_image (n : ℕ) :
    ((Finset.univ : Finset (Fin (n+1))).erase (Fin.last n)).image
        (0 : Fin (n+2)).succAbove =
      (univ.erase (0 : Fin (n+2))).erase (Fin.last (n+1)) := by
  have H := univ_image_above (0 : Fin (n+2))
  rw [Finset.image_erase (Fin.succAbove_right_injective (p := (0 : Fin (n+2))))]
  rw [H]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/799c32a50c82521c1ed5a36d42508e56882ca478/proofs/mo-197894.R1.H3.lean#L340-L376 (via LTS Wiki)
private theorem adjacent_mean (n : ℕ) : mean (n+2) + mean n ≤ 2 * mean (n+1) := by
  let j : Fin (n+2) := 0
  let t : Fin (n+2) := Fin.last (n+1)
  let r : Fin (n+1) := Fin.last n
  have point (p : Equiv.Perm (Fin (n+2))) :
      (lis p : ℝ) + lis (deletePerm r (deletePerm j p)) ≤
        (lis (deletePerm j p) : ℝ) + lis (deletePerm t p) := by
    have H := four_scores (⇑p)
    change best p univ + best p ((univ.erase j).erase t) ≤ _ + _ at H
    have A (a : Fin (n+2)) : best p (univ.erase a) = lis (deletePerm a p) := by
      rw [← univ_image_above, best_delete, best_lis]
    have B : best p ((univ.erase j).erase t) = lis (deletePerm r (deletePerm j p)) := by
      rw [← middle_image n, best_delete]
      change best (deletePerm j p) (univ.erase r) = _
      rw [← univ_image_above, best_delete, best_lis]
    rw [best_lis, B, A j, A t] at H
    exact_mod_cast H
  have H := Finset.sum_le_sum (s := (univ : Finset (Equiv.Perm (Fin (n+2)))))
    (fun p _ => point p)
  simp only [Finset.sum_add_distrib] at H
  rw [sum_delete j (fun p => (lis (deletePerm r p) : ℝ)),
    sum_delete r (fun p => (lis p : ℝ)), sum_delete j (fun p => (lis p : ℝ)),
    sum_delete t (fun p => (lis p : ℝ))] at H
  let b := ∑ p : Equiv.Perm (Fin n), (lis p : ℝ)
  let c := ∑ p : Equiv.Perm (Fin (n+1)), (lis p : ℝ)
  let d := ∑ p : Equiv.Perm (Fin (n+2)), (lis p : ℝ)
  change d + (↑(n+1)+1) * ((↑n+1) * b) ≤ (↑(n+1)+1) * c + (↑(n+1)+1) * c at H
  have hp : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  change d / ((n+2).factorial : ℝ) + b / (n.factorial : ℝ) ≤
    2 * (c / ((n+1).factorial : ℝ))
  rw [Nat.factorial_succ (n+1), Nat.factorial_succ n]
  push_cast
  have hp₁ : (0 : ℝ) < (n:ℝ)+1 := by positivity
  have hp₂ : (0 : ℝ) < (n:ℝ)+1+1 := by positivity
  field_simp
  push_cast at H
  nlinarith only [H]

end OMASolution

theorem OMA.solution : OMA.R_mo_197894_R1.H3 := by
  unfold OMA.R_mo_197894_R1.H3
  apply antitone_nat_of_succ_le
  intro n
  have h := OMASolution.adjacent_mean n
  linarith
