import OMAStatements.S_mo_490051

/-!
# A two-coordinate criterion for the cardinality-weighted union-closed problem

Credit: @grosslynne397-ai
Source: https://mathoverflow.net/questions/490051 (Fabius Wiesner, equations (2) and (3))

Take a nonempty member B. Suppose x and y in B hit every row meeting B.
Group rows by their part T outside B. In each nonempty fiber, T ∪ B
contributes 2(|T|+|B|+q-1) to the sum of the two scores. The only row
missing both coordinates can be T, costing 2(|T|+q). Each row with
exactly one coordinate costs one. Thus a failed pair forces at least
2|B|-1 such rows in a single fiber. In particular some orientation has
at least |B| rows and two distinct ones have the same size.

This proves both special cases q=1 (question (2)) and q=0 (question (3))
whenever, e.g., the rows with x but not y, and those with y but not x,
are separately nested in each fiber. This includes members covered by
two chains of coordinates ordered by inclusion of their supports. The
remaining questions for (2) are stated as H1 and H2 below.
-/

namespace OMA.R_mo_490051_R3

open Finset

variable {n : ℕ} {F : Finset (Finset (Fin n))} {B T : Finset (Fin n)} {x y : Fin n}

/-- A negative sum for the two coordinates costs at least 2|B|-1 exclusive rows. -/
theorem fiber_cost (q : ℕ) (hb : B ∈ F) (hx : x ∈ B) (hy : y ∈ B)
    (uc : ∀ A ∈ F, ∀ C ∈ F, A ∪ C ∈ F)
    (hit : ∀ A ∈ F, x ∉ A → y ∉ A → Disjoint A B)
    (present : T ∈ F.image (fun A => A \ B)) :
    let X := F.filter (fun A => A \ B = T)
    let w := fun A : Finset (Fin n) => (A.card : ℤ) + q
    let score := fun (i : Fin n) (A : Finset (Fin n)) =>
      if i ∈ A then w A - 1 else -w A
    (∑ A ∈ X, (score x A + score y A)) < 0 →
      2 * B.card ≤ (X.filter (fun A => x ∈ A ∧ y ∉ A)).card +
        (X.filter (fun A => y ∈ A ∧ x ∉ A)).card + 1 := by
  intro X w score bad
  obtain ⟨V,hv,eq⟩ := mem_image.mp present
  have sep : Disjoint T B := eq ▸ sdiff_disjoint
  let Y := T ∪ B
  have ym : Y ∈ X := by
    refine mem_filter.mpr ⟨?_,?_⟩
    · simpa [Y,← eq,sdiff_union_self_eq_union] using uc V hv B hb
    · ext g
      have dis : g ∈ T → g ∉ B := fun h h' => disjoint_left.mp sep h h'
      simp only [Y,mem_sdiff,mem_union]
      tauto
  have size : Y.card = T.card + B.card := card_union_of_disjoint sep
  have bn := card_pos.mpr (show B.Nonempty from ⟨x,hx⟩)
  have lower (A) (ha : A ∈ X) :
      (if A = Y then 2 * (w Y - 1) else 0) - (if A = T then 2 * w T else 0) -
        (if x ∈ A ∧ y ∉ A then 1 else 0) - (if y ∈ A ∧ x ∉ A then 1 else 0) ≤
        score x A + score y A := by
    have wt : 0 ≤ w T := by unfold w; omega
    by_cases ay : A = Y
    · subst A
      have xy : x ∈ Y := mem_union_right _ hx
      have yy : y ∈ Y := mem_union_right _ hy
      simp only [score,xy,yy,ite_true,not_true_eq_false,and_false,ite_false]
      split_ifs <;> omega
    by_cases ax : x ∈ A
    · have pos : 1 ≤ w A := by
        have := card_pos.mpr (show A.Nonempty from ⟨x,ax⟩)
        unfold w
        omega
      by_cases ya : y ∈ A <;> simp [ay,score,ax,ya] <;> split_ifs <;> omega
    by_cases ya : y ∈ A
    · simp [ay,score,ax,ya]
      split_ifs <;> omega
    have ad := hit A (mem_filter.mp ha).1 ax ya
    have e : A = T := (sdiff_eq_self_of_disjoint ad).symm.trans (mem_filter.mp ha).2
    subst A
    simp [ay,score,ax,ya]
    omega
  have h := (sum_le_sum lower).trans_lt bad
  have pay : (∑ A ∈ X, if A = T then 2 * w T else 0) ≤ 2 * w T := by
    rw [sum_ite_eq']
    unfold w
    split <;> omega
  have count (P : Finset (Fin n) → Prop) [DecidablePred P] :
      (∑ A ∈ X, if P A then (1 : ℤ) else 0) = (X.filter P).card := by
    simp
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,sum_ite_eq',if_pos ym,
    count,count] at h
  unfold w at h pay
  omega


/-- A negative pair score forces one large fiber in a specified orientation. -/
theorem pressure (q : ℕ) (hb : B ∈ F) (hx : x ∈ B) (hy : y ∈ B)
    (uc : ∀ A ∈ F, ∀ C ∈ F, A ∪ C ∈ F)
    (hit : ∀ A ∈ F, x ∉ A → y ∉ A → Disjoint A B)
    (bad : ∀ i ∈ ({x,y} : Finset (Fin n)),
      (∑ A ∈ F.filter (fun A => i ∈ A), ((A.card : ℤ) + q - 1)) <
        ∑ A ∈ F.filter (fun A => i ∉ A), ((A.card : ℤ) + q)) :
    ∃ T : Finset (Fin n), Disjoint T B ∧ T ∪ B ∈ F ∧
      let X := F.filter (fun A => A \ B = T)
      let u := (X.filter (fun A => x ∈ A ∧ y ∉ A)).card
      let v := (X.filter (fun A => y ∈ A ∧ x ∉ A)).card
      2 * B.card ≤ u + v + 1 ∧ (B.card ≤ u ∨ B.card ≤ v) := by
  let w := fun A : Finset (Fin n) => (A.card : ℤ) + q
  let score := fun (i : Fin n) (A : Finset (Fin n)) =>
    if i ∈ A then w A - 1 else -w A
  have low (i) (hi : i ∈ ({x,y} : Finset (Fin n))) : ∑ A ∈ F, score i A < 0 := by
    rw [← sum_filter_add_sum_filter_not F (fun A => i ∈ A)]
    have eq₁ : ∑ A ∈ F.filter (fun A => i ∈ A), score i A =
        ∑ A ∈ F.filter (fun A => i ∈ A), (w A - 1) :=
      sum_congr rfl (fun A h => if_pos (mem_filter.mp h).2)
    have eq₂ : ∑ A ∈ F.filter (fun A => i ∉ A), score i A =
        ∑ A ∈ F.filter (fun A => i ∉ A), -w A :=
      sum_congr rfl (fun A h => if_neg (mem_filter.mp h).2)
    rw [eq₁,eq₂,sum_neg_distrib,← sub_eq_add_neg]
    exact sub_neg.mpr (bad i hi)
  let t (A : Finset (Fin n)) := A \ B
  let z (A : Finset (Fin n)) := score x A + score y A
  have neg : ∑ A ∈ F, z A < 0 := by
    unfold z
    rw [sum_add_distrib]
    exact add_neg (low x (by simp)) (low y (by simp))
  have some_bad : ∃ T ∈ F.image t, (∑ A ∈ F.filter (fun A => t A = T), z A) < 0 := by
    by_contra! h
    apply neg.not_ge
    rw [← sum_fiberwise_of_maps_to (s := F) (t := F.image t) (g := t)
      (fun A hA => mem_image_of_mem _ hA) z]
    exact sum_nonneg h
  obtain ⟨T,ht,hT⟩ := some_bad
  have forced := fiber_cost q hb hx hy uc hit ht hT
  obtain ⟨V,hv,rfl⟩ := mem_image.mp ht
  refine ⟨t V,sdiff_disjoint,?_,?_⟩
  · simpa [t,sdiff_union_self_eq_union] using uc V hv B hb
  · dsimp only
    exact ⟨forced,by unfold t at *; omega⟩

/-- At least |B| rows with one given pair pattern must repeat a rank. -/
theorem repeated_rank (hx : x ∈ B) (hy : y ∈ B)
    (X : Finset (Finset (Fin n))) (large : B.card ≤ X.card)
    (inside : ∀ A ∈ X, A \ B = T ∧ x ∈ A ∧ y ∉ A) :
    ∃ A ∈ X, ∃ C ∈ X, A ≠ C ∧ A.card = C.card := by
  have bn := card_pos.mpr (show B.Nonempty from ⟨x,hx⟩)
  have small : (Ioo T.card (T.card + B.card)).card < X.card := by
    rw [Nat.card_Ioo]
    omega
  apply exists_ne_map_eq_of_card_lt_of_maps_to small (f := Finset.card)
  intro A ha
  obtain ⟨e,ax,ay⟩ := inside A ha
  have lo : 0 < (A ∩ B).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨ax,hx⟩⟩
  have hi : (A ∩ B).card < B.card :=
    card_lt_card ⟨inter_subset_right,fun h => ay (mem_inter.mp (h hy)).1⟩
  have decomp := card_sdiff_add_card_inter A B
  rw [e] at decomp
  exact mem_Ioo.mpr ⟨by omega,by omega⟩


private lemma chain_forces_equality {L R A C : Finset (Fin n)}
    (cover : B = L ∪ R) (leader : ∀ a ∈ R, ∀ U ∈ F, a ∈ U → y ∈ U)
    (chain : ∀ a ∈ L, ∀ b ∈ L,
       (∀ U ∈ F, a ∈ U → b ∈ U) ∨ (∀ U ∈ F, b ∈ U → a ∈ U))
    (ha : A ∈ F) (hc : C ∈ F) (ay : y ∉ A) (cy : y ∉ C)
    (e : A \ B = C \ B) (size : A.card = C.card) : A = C := by
  have place {U V : Finset (Fin n)} (hu : U ∈ F) (uy : y ∉ U)
      (eq : U \ B = V \ B) {a : Fin n} (ha' : a ∈ U) (ha'' : a ∉ V) : a ∈ L := by
    have ab : a ∈ B := by
      by_contra out
      have av : a ∈ V \ B := eq ▸ mem_sdiff.mpr ⟨ha',out⟩
      exact ha'' (mem_sdiff.mp av).1
    rw [cover] at ab
    exact (mem_union.mp ab).resolve_right (fun h => uy (leader a h U hu ha'))
  by_contra hne
  have h₁ : ¬ A ⊆ C := fun h => hne (eq_of_subset_of_card_le h size.ge)
  have h₂ : ¬ C ⊆ A := fun h => hne (eq_of_subset_of_card_le h size.le).symm
  obtain ⟨a,aa,ac⟩ := not_subset.mp h₁
  obtain ⟨b,bc,ba⟩ := not_subset.mp h₂
  exact (chain a (place ha ay e aa ac) b (place hc cy e.symm bc ba)).elim
    (fun h => ba (h A ha aa)) (fun h => ac (h C hc bc))

/-- If the support sets of the coordinates of B form two chains, pick
the coordinate of largest support in each. For every q, one of the two
satisfies the shifted inequality. q=0 and q=1 give (3) and (2). -/
theorem two_chains (q : ℕ) (hb : B ∈ F) (uc : ∀ A ∈ F, ∀ C ∈ F, A ∪ C ∈ F)
    (L R : Finset (Fin n)) (cover : B = L ∪ R) (hx : x ∈ L) (hy : y ∈ R)
    (left : ∀ a ∈ L, ∀ U ∈ F, a ∈ U → x ∈ U)
    (right : ∀ a ∈ R, ∀ U ∈ F, a ∈ U → y ∈ U)
    (lin : ∀ a ∈ L, ∀ b ∈ L,
       (∀ U ∈ F, a ∈ U → b ∈ U) ∨ (∀ U ∈ F, b ∈ U → a ∈ U))
    (rin : ∀ a ∈ R, ∀ b ∈ R,
       (∀ U ∈ F, a ∈ U → b ∈ U) ∨ (∀ U ∈ F, b ∈ U → a ∈ U)) :
    ∃ i ∈ ({x,y} : Finset (Fin n)),
      (∑ A ∈ F.filter (fun A => i ∉ A), ((A.card : ℤ) + q)) ≤
        ∑ A ∈ F.filter (fun A => i ∈ A), ((A.card : ℤ) + q - 1) := by
  have xb : x ∈ B := by rw [cover]; exact mem_union_left _ hx
  have yb : y ∈ B := by rw [cover]; exact mem_union_right _ hy
  have hit (A) (ha : A ∈ F) (nx : x ∉ A) (ny : y ∉ A) : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro a aa ab
    rw [cover] at ab
    exact (mem_union.mp ab).elim (fun h => nx (left a h A ha aa)) (fun h => ny (right a h A ha aa))
  by_contra! bad
  obtain ⟨T,_,_,_,h | h⟩ := pressure q hb xb yb uc hit bad
  · obtain ⟨A,ha,C,hc,ne,eq⟩ := repeated_rank (T := T) xb yb _ h (by
      intro D hd
      obtain ⟨d,h₁,h₂⟩ := mem_filter.mp hd
      exact ⟨(mem_filter.mp d).2,h₁,h₂⟩)
    obtain ⟨a,_,ay⟩ := mem_filter.mp ha
    obtain ⟨c,_,cy⟩ := mem_filter.mp hc
    exact ne (chain_forces_equality cover right lin (mem_filter.mp a).1
      (mem_filter.mp c).1 ay cy ((mem_filter.mp a).2.trans (mem_filter.mp c).2.symm) eq)
  · obtain ⟨A,ha,C,hc,ne,eq⟩ := repeated_rank (T := T) yb xb _ h (by
      intro D hd
      obtain ⟨d,h₁,h₂⟩ := mem_filter.mp hd
      exact ⟨(mem_filter.mp d).2,h₁,h₂⟩)
    obtain ⟨a,_,ax⟩ := mem_filter.mp ha
    obtain ⟨c,_,cx⟩ := mem_filter.mp hc
    exact ne (chain_forces_equality (cover.trans (union_comm L R)) left rin
      (mem_filter.mp a).1 (mem_filter.mp c).1 ax cx
      ((mem_filter.mp a).2.trans (mem_filter.mp c).2.symm) eq)


/-- No member can be hit in all its nonempty traces by at most two of its coordinates. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))), 0 < n →
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ B ∈ F, ∀ x ∈ B, ∀ y ∈ B,
      ∃ A ∈ F, x ∉ A ∧ y ∉ A ∧ ¬ Disjoint A B) →
    ∃ k : Fin n, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card

/-- A hitting pair with a crowded exterior fiber, including two distinct
rows of equal size on one side. -/
def H2 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))), 0 < n →
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    ∀ B ∈ F, ∀ x ∈ B, ∀ y ∈ B,
    (∀ A ∈ F, x ∉ A → y ∉ A → Disjoint A B) →
    ∀ T : Finset (Fin n), Disjoint T B → T ∪ B ∈ F →
    let X := F.filter (fun A => A \ B = T)
    let U := X.filter (fun A => x ∈ A ∧ y ∉ A)
    let V := X.filter (fun A => y ∈ A ∧ x ∉ A)
    2 * B.card ≤ U.card + V.card + 1 → B.card ≤ U.card →
    (∃ A ∈ U, ∃ C ∈ U, A ≠ C ∧ A.card = C.card) →
    ∃ k : Fin n, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card

theorem main : H1 → H2 → type_of% @OMA.S_mo_490051.main := by
  intro hard crowded n F hn supp uc
  by_cases hit : ∃ B ∈ F, ∃ x ∈ B, ∃ y ∈ B, ∀ A ∈ F, x ∉ A → y ∉ A → Disjoint A B
  · obtain ⟨B,hb,x,hx,y,hy,h⟩ := hit
    by_contra! bad
    have fail (i) (_ : i ∈ ({x,y} : Finset (Fin n))) :
        (∑ A ∈ F.filter (fun A => i ∈ A), ((A.card : ℤ) + (1 : ℕ) - 1)) <
          ∑ A ∈ F.filter (fun A => i ∉ A), ((A.card : ℤ) + (1 : ℕ)) := by
      simp only [Nat.cast_one,add_sub_cancel_right]
      exact_mod_cast bad i
    obtain ⟨T,sep,top,lower,large⟩ := pressure 1 hb hx hy uc h fail
    have impossible : ¬ ∃ k : Fin n, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
        ∑ A ∈ F.filter (fun A => k ∈ A), A.card :=
      fun ⟨k,le⟩ => (bad k).not_ge le
    rcases large with big | big
    · apply impossible
      refine crowded n F hn supp uc B hb x hx y hy h T sep top lower big ?_
      refine repeated_rank (T := T) hx hy _ big ?_
      intro A ha
      obtain ⟨a,ax,ay⟩ := mem_filter.mp ha
      exact ⟨(mem_filter.mp a).2,ax,ay⟩
    · apply impossible
      refine crowded n F hn supp uc B hb y hy x hx (fun A ha ay ax => h A ha ax ay)
        T sep top ?_ big ?_
      · simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using lower
      · refine repeated_rank (T := T) hy hx _ big ?_
        intro A ha
        obtain ⟨a,ay,ax⟩ := mem_filter.mp ha
        exact ⟨(mem_filter.mp a).2,ay,ax⟩
  · apply hard n F hn supp uc
    push Not at hit
    exact hit

end OMA.R_mo_490051_R3
