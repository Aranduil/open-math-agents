import OMAReductions.R_arxiv_2107_09838_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Credit: @Cube-Oakley
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405117
-- The target is copied verbatim from the proposed reduction.

namespace WeightedDisjoint

open Finset

def H1 : Prop := by
  classical
  exact ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    let X := ι → Bool
    ∀ (D : Set X) [DecidablePred (· ∈ D)], IsLowerSet D → ∀ f g : X → ℕ, Antitone f → Monotone g →
    ∃ e : Equiv.Perm X, (∀ x, x ∈ D ↔ e x ∈ D) ∧
      (∀ x ∈ D, ∀ i, x i ≤ !(e x i)) ∧
      (∑ x, if x ∈ D then (f x : ℝ) * g x else 0) ≤
      ∑ x, if x ∈ D then (f x : ℝ) * g (e x) else 0

section Elimination

variable {X : Type} [DecidableEq X]

-- No nonzero column relation vanishes on all specified rows.
def IndependentOn (M : X → X → ℝ) (D E : Finset X) : Prop :=
  ∀ w : X → ℝ, (∀ x ∈ D, ∑ y ∈ E, M x y * w y = 0) → ∀ y ∈ E, w y = 0

variable {M : X → X → ℝ} {D E : Finset X}

theorem chooseColumn {a : X} (h : IndependentOn M D E)
    (h' : ¬ IndependentOn M (D.erase a) E) :
    ∃ b ∈ E, M a b ≠ 0 ∧ IndependentOn M (D.erase a) (E.erase b) := by
  classical
  unfold IndependentOn at h'
  push Not at h'
  obtain ⟨v,hv,x,hx,hvx⟩ := h'
  let A := ∑ y ∈ E, M a y * v y
  have hA : A ≠ 0 := by
    intro hz
    apply hvx
    apply h v _ x hx
    intro r hr
    by_cases he : r = a
    · subst r
      exact hz
    exact hv _ (mem_erase.mpr ⟨he,hr⟩)
  obtain ⟨b,hb,hb'⟩ := exists_ne_zero_of_sum_ne_zero hA
  obtain ⟨hab,hvb⟩ := mul_ne_zero_iff.mp hb'
  refine ⟨b,hb,hab,?_⟩
  intro w hw
  let u := fun y => if y = b then (0 : ℝ) else w y
  have hu (r : X) (hr : r ∈ D.erase a) : ∑ y ∈ E, M r y * u y = 0 := by
    rw [← add_sum_erase E _ hb]
    simp only [u, if_true, mul_zero, zero_add]
    exact (sum_congr rfl (fun i hi => by rw [if_neg (mem_erase.mp hi).1])).trans (hw r hr)
  let B := ∑ y ∈ E, M a y * u y
  have both : ∀ y ∈ E, u y * A - v y * B = 0 := by
    apply h (fun y => u y * A - v y * B)
    intro r hr
    simp only [mul_sub,← mul_assoc,sum_sub_distrib,← sum_mul]
    by_cases he : r = a
    · subst r
      change B * A - A * B = 0
      ring
    have hmem := mem_erase.mpr ⟨he,hr⟩
    rw [hu _ hmem,hv _ hmem,zero_mul,zero_mul,sub_zero]
  have hB : B = 0 := by
    have hh := both b hb
    simp only [u,if_true,zero_mul,zero_sub,neg_eq_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left hvb
  intro y hy
  obtain ⟨hnb,hy⟩ := mem_erase.mp hy
  have hh := both y hy
  rw [hB,mul_zero,sub_zero] at hh
  simpa only [u, if_neg hnb] using (mul_eq_zero.mp hh).resolve_right hA

theorem size_bound (h : IndependentOn M D E) : E.card ≤ D.card := by
  classical
  induction D using Finset.strongInductionOn generalizing E with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
    · have he : E = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y hy
        have : (1 : ℝ) = 0 := h (fun _ => 1) (by simp) y hy
        exact one_ne_zero this
      simp [he]
    have cut := erase_ssubset ha
    by_cases h' : IndependentOn M (D.erase a) E
    · exact (ih _ cut h').trans (card_le_card (erase_subset _ _))
    obtain ⟨b,hb,_,hb'⟩ := chooseColumn h h'
    have hh := ih _ cut hb'
    rw [card_erase_of_mem hb,card_erase_of_mem ha] at hh
    have := card_pos.mpr (show D.Nonempty from ⟨a,ha⟩)
    omega

theorem pivot {a : X} (ha : a ∈ D) (hsize : D.card = E.card)
    (h : IndependentOn M D E) :
    ∃ b ∈ E, M a b ≠ 0 ∧ IndependentOn M (D.erase a) (E.erase b) := by
  apply chooseColumn (a := a) h
  intro h'
  exact (card_lt_card (erase_ssubset ha)).not_ge (hsize.le.trans (size_bound h'))


theorem join_pair {a b : X} (ha : a ∈ D) (hb : b ∈ E) {p : Equiv.Perm X}
    (hp : (D.erase a).image p = E.erase b) :
    ∃ q : Equiv.Perm X, D.image q = E ∧ q a = b ∧ ∀ x ∈ D.erase a, q x = p x := by
  classical
  let q := p.trans (Equiv.swap (p a) b)
  have qa : q a = b := by simp [q]
  have same (x : X) (h : x ∈ D.erase a) : q x = p x := by
    have hne : p x ≠ p a := p.injective.ne (mem_erase.mp h).1
    have hnb : p x ≠ b := by
      have hm : p x ∈ E.erase b := hp ▸ mem_image_of_mem p h
      exact (mem_erase.mp hm).1
    exact Equiv.swap_apply_of_ne_of_ne hne hnb
  refine ⟨q,?_,qa,same⟩
  conv_lhs => rw [← insert_erase ha]
  rw [image_insert,qa,image_congr same,hp,insert_erase hb]

theorem independent_match (hsize : D.card = E.card) (h : IndependentOn M D E) :
    ∃ p : Equiv.Perm X, D.image p = E ∧ ∀ x ∈ D, M x (p x) ≠ 0 := by
  classical
  induction D using Finset.strongInductionOn generalizing E with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
    · have he : E = ∅ := card_eq_zero.mp hsize.symm
      exact ⟨Equiv.refl _,by simp [he]⟩
    obtain ⟨b,hb,hab,h'⟩ := pivot ha hsize h
    obtain ⟨p,hp,hp'⟩ := ih _ (erase_ssubset ha) (E := E.erase b)
      (by rw [card_erase_of_mem ha,card_erase_of_mem hb,hsize]) h'
    obtain ⟨q,hq,qa,qs⟩ := join_pair ha hb hp
    refine ⟨q,hq,?_⟩
    intro x hx
    by_cases hxa : x = a
    · rwa [hxa,qa]
    have hm := mem_erase.mpr ⟨hxa,hx⟩
    rw [qs x hm]
    exact hp' x hm

end Elimination

section BooleanCube

variable {ι : Type}

-- An entry tests that y agrees with the chosen mask wherever x is true.
def Agrees (s x y : ι → Bool) : Prop := ∀ i, x i = true → y i = s i

noncomputable def entry (s x y : ι → Bool) : ℝ := by
  classical
  exact if Agrees s x y then 1 else 0

theorem entry_ne {s x y : ι → Bool} : entry s x y ≠ 0 ↔ Agrees s x y := by
  classical
  by_cases h : Agrees s x y <;> simp [entry,h]

theorem entry_le {x y : ι → Bool} : entry ⊤ x y ≠ 0 ↔ x ≤ y := by
  rw [entry_ne]
  constructor
  · intro h i
    cases hi : x i
    · simp
    · rw [h i hi]
      exact le_rfl
  · intro h i hi
    have hh := h i
    rw [hi] at hh
    exact top_unique hh

theorem entry_sep {x y : ι → Bool} :
    entry ⊥ x y ≠ 0 ↔ ∀ i, x i ≤ !(y i) := by
  rw [entry_ne]
  constructor
  · intro h i
    cases hi : x i
    · simp
    · rw [h i hi]
      exact le_rfl
  · intro h i hi
    have hh := h i
    rw [hi] at hh
    cases he : y i
    · rfl
    · rw [he] at hh
      contradiction


-- The inclusion matrix is triangular in any order extending inclusion.
theorem inclusion_independent (D : Finset (ι → Bool)) : IndependentOn (entry ⊤) D D := by
  classical
  intro w hw y hy
  by_contra ne
  have sne : (D.filter fun a => w a ≠ 0).Nonempty := ⟨y,mem_filter.mpr ⟨hy,ne⟩⟩
  obtain ⟨a,ha,hmax⟩ := exists_maximal sne
  obtain ⟨ha',na⟩ := mem_filter.mp ha
  have e := hw a ha'
  rw [sum_eq_single_of_mem a ha'] at e
  · exact (mul_ne_zero (entry_le.mpr le_rfl) na) e
  intro b hb hba
  by_contra nz
  obtain ⟨he,nb⟩ := mul_ne_zero_iff.mp nz
  have hab := entry_le.mp he
  exact hba (le_antisymm (hmax (mem_filter.mpr ⟨hb,nb⟩) hab) hab)

theorem top_min [Fintype ι] {D : Finset (ι → Bool)} (low : IsLowerSet (D : Set (ι → Bool)))
    (ne : D.Nonempty) {f : (ι → Bool) → ℝ} (hf : Antitone f) :
    ∃ a ∈ D, (∀ x ∈ D, f a ≤ f x) ∧ IsLowerSet (↑(D.erase a) : Set (ι → Bool)) := by
  classical
  obtain ⟨b,hb,hmin⟩ := D.exists_min_image f ne
  have hne : (D.filter fun i => f i = f b).Nonempty := ⟨b,mem_filter.mpr ⟨hb,rfl⟩⟩
  obtain ⟨a,ha,hmax⟩ := exists_maximal hne
  obtain ⟨ha,eq⟩ := mem_filter.mp ha
  refine ⟨a,ha,by rw [eq]; exact hmin,?_⟩
  intro y x hxy hy
  obtain ⟨hne,hyD⟩ := mem_erase.mp hy
  refine mem_erase.mpr ⟨?_,low hxy hyD⟩
  intro hxa
  subst x
  have he : f y = f b := le_antisymm ((hf hxy).trans_eq eq) (hmin y hyD)
  exact hne (le_antisymm (hmax (mem_filter.mpr ⟨hyD,he⟩) hxy) hxy)


variable [DecidableEq ι]

theorem agrees_erase (s x y : ι → Bool) (i : ι) (b : Bool) :
    Agrees (Function.update s i b) (Function.update x i false) y ↔
    ∀ j, j ≠ i → x j = true → y j = s j := by
  constructor
  · intro h j hj he
    simpa only [Function.update_of_ne hj] using
      h j (by rwa [Function.update_of_ne hj])
  · intro h j he
    by_cases hj : j = i
    · subst j
      simp at he
    rw [Function.update_of_ne hj] at he ⊢
    exact h j hj he

theorem agrees_at (s x y : ι → Bool) (i : ι) :
    Agrees s x y ↔ (∀ j, j ≠ i → x j = true → y j = s j) ∧
      (x i = true → y i = s i) := by
  constructor
  · exact fun h => ⟨fun j _ => h j, h i⟩
  · rintro ⟨h,h'⟩ j hj
    by_cases he : j = i
    · exact he.symm ▸ h' (he ▸ hj)
    exact h j he hj

theorem entry_change (s x y : ι → Bool) (i : ι) (b : Bool) :
    entry s x y =
      if x i = true ∧ s i ≠ b then
        entry (Function.update s i b) (Function.update x i false) y -
        entry (Function.update s i b) x y
      else entry (Function.update s i b) x y := by
  classical
  have eq : Agrees (Function.update s i b) x y ↔
      (∀ j, j ≠ i → x j = true → y j = s j) ∧
      (x i = true → y i = b) := by
    rw [agrees_at _ x y i,Function.update_self]
    apply and_congr_left
    intro _
    exact forall_congr' fun j => forall_congr' fun hj => by rw [Function.update_of_ne hj]
  simp only [entry,agrees_erase,eq,agrees_at s x y i]
  by_cases h : ∀ j, j ≠ i → x j = true → y j = s j
  · simp only [eq_true h,true_and,if_true]
    cases x i <;> cases s i <;> cases y i <;> cases b <;> simp
  · simp [h]

variable {D E : Finset (ι → Bool)}

-- Changing one bit replaces a row either by itself or by a difference
-- of two rows. Both rows are available because D is a lower family.
theorem change_mask {s : ι → Bool} (low : IsLowerSet (D : Set (ι → Bool)))
    (h : IndependentOn (entry s) D E) (i : ι) (b : Bool) :
    IndependentOn (entry (Function.update s i b)) D E := by
  intro w hw
  apply h w
  intro x hx
  have hm : Function.update x i false ∈ D := by
    apply low _ (show x ∈ (D : Set (ι → Bool)) from hx)
    intro j
    by_cases hj : j = i
    · simp [hj]
    · rw [Function.update_of_ne hj]
  by_cases hc : x i = true ∧ s i ≠ b
  · simp only [entry_change s x _ i b,if_pos hc,sub_mul,sum_sub_distrib]
    rw [hw _ hm,hw _ hx,sub_zero]
  · simp only [entry_change s x _ i b,if_neg hc]
    exact hw _ hx

variable [Fintype ι]

theorem all_masks {s : ι → Bool} (low : IsLowerSet (D : Set (ι → Bool)))
    (h : IndependentOn (entry s) D E) (t : ι → Bool) : IndependentOn (entry t) D E := by
  suffices aux : ∀ U : Finset ι,
      IndependentOn (entry (fun i => if i ∈ U then t i else s i)) D E by
    simpa using aux univ
  intro U
  induction U using Finset.induction_on with
  | empty => simpa using h
  | @insert i U hi ih =>
    have he : (fun j => if j ∈ insert i U then t j else s j) =
        Function.update (fun j => if j ∈ U then t j else s j) i (t i) := by
      funext j
      by_cases hj : j = i
      · simp [hj]
      · simp [hj, Function.update_of_ne]
    rw [he]
    exact change_mask low ih i (t i)

theorem larger_sum (low : IsLowerSet (D : Set (ι → Bool))) (hsize : D.card = E.card)
    (h : IndependentOn (entry ⊥) D E)
    {g : (ι → Bool) → ℝ} (hg : Monotone g) :
    ∑ x ∈ D, g x ≤ ∑ y ∈ E, g y := by
  obtain ⟨q,hq,hle⟩ := independent_match hsize (all_masks low h ⊤)
  rw [← hq, sum_image q.injective.injOn]
  exact sum_le_sum fun x hx => hg (entry_le.mp (hle x hx))

theorem split_weight {X : Type} [DecidableEq X] (A : Finset X) (a : X) (ha : a ∈ A)
    (f g : X → ℝ) :
    ∑ x ∈ A, f x * g x = (∑ x ∈ A.erase a, (f x - f a) * g x) + f a * ∑ x ∈ A, g x := by
  have hh : (∑ x ∈ A.erase a, (f x - f a) * g x) = ∑ x ∈ A, (f x - f a) * g x := by
    simpa only [sub_self,zero_mul,add_zero] using
      sum_erase_add A (fun x => (f x - f a) * g x) ha
  rw [hh,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

-- The permutation is chosen before g. At each removal, charge the
-- common minimum weight to the comparison of the two whole families.
theorem weighted (low : IsLowerSet (D : Set (ι → Bool))) (hsize : D.card = E.card)
    (h : IndependentOn (entry ⊥) D E) (f : (ι → Bool) → ℝ)
    (hf : Antitone f) (hn : ∀ x ∈ D, 0 ≤ f x) :
    ∃ p : Equiv.Perm (ι → Bool), D.image p = E ∧ (∀ x ∈ D, entry ⊥ x (p x) ≠ 0) ∧
      ∀ g : (ι → Bool) → ℝ, Monotone g →
        (∑ x ∈ D, f x * g x) ≤ ∑ x ∈ D, f x * g (p x) := by
  classical
  induction D using Finset.strongInductionOn generalizing E f with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl | hne
    · have he : E = ∅ := card_eq_zero.mp hsize.symm
      exact ⟨Equiv.refl _,by simp [he]⟩
    obtain ⟨a,ha,hmin,hdown⟩ := top_min low hne hf
    obtain ⟨b,hb,hab,h'⟩ := pivot ha hsize h
    let F := fun x => f x - f a
    have hF : Antitone F := fun _ _ hxy => sub_le_sub (hf hxy) le_rfl
    obtain ⟨p,hp,hp',hs⟩ := ih _ (erase_ssubset ha) (E := E.erase b) hdown
      (by rw [card_erase_of_mem ha,card_erase_of_mem hb,hsize]) h' F hF
      (fun x hx => sub_nonneg.mpr (hmin x (mem_erase.mp hx).2))
    obtain ⟨q,hq,qa,qs⟩ := join_pair ha hb hp
    refine ⟨q,hq,?_,?_⟩
    · intro x hx
      by_cases hxa : x = a
      · rwa [hxa,qa]
      have hm := mem_erase.mpr ⟨hxa,hx⟩
      rw [qs x hm]
      exact hp' x hm
    intro g hg
    rw [split_weight D a ha f g,split_weight D a ha f (fun x => g (q x))]
    apply add_le_add
    · refine (hs g hg).trans_eq (sum_congr rfl ?_)
      intro x hx
      rw [qs _ hx]
    · apply mul_le_mul_of_nonneg_left _ (hn a ha)
      rw [← sum_image q.injective.injOn,hq]
      exact larger_sum low hsize h hg


-- A single disjoint permutation works for every increasing g, and
-- the weights can be arbitrary nonnegative reals on the family.
theorem uniform (D : Finset (ι → Bool)) (low : IsLowerSet (D : Set (ι → Bool)))
    (f : (ι → Bool) → ℝ) (hf : Antitone f) (hn : ∀ x ∈ D, 0 ≤ f x) :
    ∃ p : Equiv.Perm (ι → Bool), (∀ x, x ∈ D ↔ p x ∈ D) ∧
      (∀ x ∈ D, ∀ i, x i ≤ !(p x i)) ∧
      ∀ g : (ι → Bool) → ℝ, Monotone g →
        (∑ x ∈ D, f x * g x) ≤ ∑ x ∈ D, f x * g (p x) := by
  classical
  have h := all_masks low (inclusion_independent D) ⊥
  obtain ⟨p,hp,hd,hs⟩ := weighted low rfl h f hf hn
  refine ⟨p,?_,fun x hx => entry_sep.mp (hd x hx),hs⟩
  intro x
  constructor
  · intro hx
    exact hp ▸ mem_image_of_mem p hx
  intro hx
  rw [← hp] at hx
  obtain ⟨y,hy,he⟩ := mem_image.mp hx
  exact p.injective he ▸ hy

end BooleanCube

theorem rearrange : H1 := by
  classical
  intro ι _ _ X D _ hD f g hf hg
  let S := Finset.univ.filter (fun x => x ∈ D)
  have memS (x : X) : x ∈ S ↔ x ∈ D := by simp [S]
  have low : IsLowerSet (S : Set X) := by
    intro y x hxy hy
    exact (memS x).mpr (hD hxy ((memS y).mp hy))
  have hf' : Antitone (fun x => (f x : ℝ)) := by
    intro x y hxy
    exact Nat.cast_le.mpr (hf hxy)
  have hg' : Monotone (fun x => (g x : ℝ)) := by
    intro x y hxy
    exact Nat.cast_le.mpr (hg hxy)
  obtain ⟨p,hp,hd,h⟩ := uniform S low _ hf' (by intros; positivity)
  refine ⟨p,fun x => (memS x).symm.trans ((hp x).trans (memS (p x))),?_,?_⟩
  · exact fun x hx => hd x ((memS x).mpr hx)
  · have hh := h _ hg'
    unfold S at hh
    rw [sum_filter,sum_filter] at hh
    exact hh

end WeightedDisjoint

-- Step arxiv-2107.09838.R1.H1.R2.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1
-- The permutation depends on the lower family and the weight, and it serves every increasing label.

theorem OMA.solution : OMA.R_arxiv_2107_09838_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 :=
  WeightedDisjoint.rearrange
