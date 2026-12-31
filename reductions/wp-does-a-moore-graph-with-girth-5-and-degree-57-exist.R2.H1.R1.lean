import OMAReductions.R_wp_does_a_moore_graph_with_girth_5_and_degree_57_exist_R2

-- Credit: @qixingyiguan
namespace OMA.R_wp_does_a_moore_graph_with_girth_5_and_degree_57_exist_R2_H1_R1

open Finset

/-- Between two different branches, reach every label directly or through
a third branch. Only the leaf matchings are unknown. -/
def H1 : Prop :=
  ∃ P : Fin 57 → Fin 57 → Equiv.Perm (Fin 56),
    (∀ i j, i ≠ j → ∀ a, P j i (P i j a) = a) ∧
    ∀ i j, i ≠ j → ∀ a b, P i j a ≠ b →
      ∃ k, k ≠ i ∧ k ≠ j ∧ P k j (P i k a) = b

/-- Saturation by counting. The row sums of the left side are d*d+d,
exactly the sum of the diagonal d and the d*d required positive terms. -/
def H2 : Prop :=
  ∀ (d : ℕ) (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = d*d+1 →
    ∀ N : V → Finset V, (∀ x, (N x).card = d) → (∀ x, x ∉ N x) →
      (∀ x y, y ∈ N x → x ∈ N y) →
      (∀ x y, x ≠ y → y ∈ N x ∨ ∃ z, z ∈ N x ∧ z ∈ N y) →
      ∀ x y, (N x ∩ N y).card + (if y ∈ N x then 1 else 0) = if x = y then d else 1

lemma indicator {V : Type} [DecidableEq V] [Fintype V] (S T : Finset V) :
    (∑ z : V, (if z ∈ S then 1 else 0 : ℕ) * (if z ∈ T then 1 else 0)) =
      (S ∩ T).card := by
  have h : S ∩ T = univ.filter (fun z => z ∈ S ∩ T) := by ext; simp
  conv => rhs; rw [h, card_eq_sum_ones, sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases hs : z ∈ S <;> by_cases ht : z ∈ T <;> simp [hs,ht]

theorem main : H1 → H2 → OMA.R_wp_does_a_moore_graph_with_girth_5_and_degree_57_exist_R2.H1 := by
  classical
  rintro ⟨P,inv,reach⟩ count
  let N : (Option (Fin 57 × Option (Fin 56))) → Finset (Option (Fin 57 × Option (Fin 56))) := fun x =>
    match x with
    | none => univ.image (fun i => some (i,none))
    | some (i,none) => insert none (univ.image (fun a => some (i,some a)))
    | some (i,some a) => insert (some (i,none))
        ((univ.erase i).image (fun j => some (j,some (P i j a))))
  have deg : ∀ x, (N x).card = 57 := by
    rintro (_ | ⟨i, _ | a⟩)
    · simp only [N, card_image_of_injective _ (show Function.Injective
        (fun j : Fin 57 => (some (j,none) : (Option (Fin 57 × Option (Fin 56))))) by intro j k h; simpa using h),
        card_univ,Fintype.card_fin]
    · simp only [N]
      rw [card_insert_of_notMem (by simp), card_image_of_injective _ (by
        intro j k h; simpa using h),card_univ,Fintype.card_fin]
    · simp only [N]
      rw [card_insert_of_notMem (by simp),card_image_of_injective _ (by
        intro j k h; simp only [Option.some.injEq,Prod.mk.injEq] at h; exact h.1),
        card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  have loop : ∀ x, x ∉ N x := by
    rintro (_ | ⟨i, _ | a⟩) <;> simp [N]
  have sym : ∀ x y, y ∈ N x → x ∈ N y := by
    rintro (_ | ⟨i, _ | a⟩) (_ | ⟨j, _ | b⟩) <;> simp [N]
    intro h eab
    subst b
    exact ⟨Ne.symm h,inv _ _ (Ne.symm h) _⟩
  let hit := fun x y => y ∈ N x ∨ ∃ z, z ∈ N x ∧ z ∈ N y
  have flip (x y) : hit x y → hit y x := by
    rintro (h|⟨z,h,k⟩)
    · exact Or.inl (sym x y h)
    · exact Or.inr ⟨z,k,h⟩
  have root : ∀ y : (Option (Fin 57 × Option (Fin 56))), y ≠ none → hit none y := by
    rintro (_ | ⟨i, _ | a⟩) h
    · exact (h rfl).elim
    · exact Or.inl (by simp [N])
    · exact Or.inr ⟨some (i,none),by simp [N],by simp [N]⟩
  have cross (i j : Fin 57) (b : Fin 56) : hit (some (i,none)) (some (j,some b)) := by
    by_cases h : i = j
    · subst j; exact Or.inl (by simp [N])
    · exact Or.inr ⟨some (i,some (P j i b)),by simp [N],by simp [N,h]⟩
  have cov : ∀ x y, x ≠ y → hit x y := by
    rintro (_ | ⟨i, _ | a⟩) y h
    · exact root y h.symm
    · rcases y with _ | ⟨j, _ | b⟩
      · exact flip none (some (i,none)) (root _ h)
      · exact Or.inr ⟨none,by simp [N],by simp [N]⟩
      · exact cross i j b
    · rcases y with _ | ⟨j, _ | b⟩
      · exact flip none (some (i,some a)) (root _ h)
      · exact flip (some (j,none)) (some (i,some a)) (cross j i a)
      by_cases ij : i = j
      · subst j; exact Or.inr ⟨some (i,none),by simp [N],by simp [N]⟩
      by_cases direct : P i j a = b
      · exact Or.inl (by simp [N,Ne.symm ij,direct])
      obtain ⟨k,ki,kj,e⟩ := reach i j ij a b direct
      have back : P j k b = P i k a := by rw [← e, inv k j kj]
      exact Or.inr ⟨some (k,some (P i k a)),by simp [N,ki],by simp [N,kj,back]⟩
  have size : Fintype.card (Option (Fin 57 × Option (Fin 56))) = 3250 := by simp
  let e : Fin 3250 ≃ (Option (Fin 57 × Option (Fin 56))) := Fintype.equivOfCardEq (by rw [size,Fintype.card_fin])
  let M := fun i => (N (e i)).map e.symm.toEmbedding
  have mem (i j) : j ∈ M i ↔ e j ∈ N (e i) := mem_map_equiv
  have eq := count 57 (Option (Fin 57 × Option (Fin 56))) size N deg loop sym cov
  let A := fun i j => if j ∈ M i then 1 else 0
  have gram (i j) : (∑ k, A i k * A j k) + A i j = if i = j then 57 else 1 := by
    have inter : M i ∩ M j = (N (e i) ∩ N (e j)).map e.symm.toEmbedding := by
      ext k
      simp only [M,mem_inter,mem_map_equiv]
    unfold A
    rw [indicator,inter,card_map,if_congr (mem i j) rfl rfl,eq]
    exact if_congr e.injective.eq_iff rfl rfl
  refine ⟨A,fun i => by rw [gram,if_pos rfl],?_⟩
  intro i j
  rw [gram]
  split <;> rfl

end OMA.R_wp_does_a_moore_graph_with_girth_5_and_degree_57_exist_R2_H1_R1
