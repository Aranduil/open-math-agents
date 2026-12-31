import OMAReductions.R_mo_514705_R1_H2_R1_H2_R1_H2_R2_H1_R1

-- Step mo-514705.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2
-- Credit: @Aranduil
/-!
We prove the entire weighted five-point case in codimensionFive below.
The complement formulation and the forced_support dichotomy are due to
@KishanBagaria in PR 219330. The remaining implications form disjoint stars
after collapsing twin columns. We handle two cases.

If two leaves have the same center, all leaves of this center can be given
weight one, except possibly one leaf. Each pair of leaves has nonnegative
total score whenever both occur in the window. For windows with a single
chosen leaf, compare sections of the intersection-closed family, then
couple two- and three-subset measures by a weight-preserving exchange.

If all centers are distinct, use weight 6 on nonleaf representatives and
independently choose weight 8 or 9 on each leaf. Price the five-point
intersection inequalities according to how many of the remaining three
points are neighbors of the center. Log-concavity of the four layer masses
makes at least one of the two choices feasible. All charges are explicit
and their inequalities checked in the kernel.
-/

namespace ForestFive
open Finset OMA.FiveTransport
open scoped Classical
variable {α : Type} [DecidableEq α]

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387245 (via LTS Wiki)
-- Credit: @Aranduil. Basic score, core and representative lemmas, with the
-- single-target restriction removed from the elementary core lemma.
def mass (U : Finset α) (x : α → ℝ) (T : Finset α) := ∏ i ∈ U \ T, x i
lemma mass_pos (U : Finset α) {x : α → ℝ} (hx : ∀ i, 0 ≤ x i) (T : Finset α) :
    0 ≤ mass U x T := prod_nonneg (fun i _ => hx i)

def score (D : Finset (Finset α)) (i : α) : ℤ :=
  (D.card : ℤ) - 2 * ((D.filter (i ∈ ·)).card : ℤ)

def impliesIn (D : Finset (Finset α)) (i j : α) := ∀ X ∈ D, i ∈ X → j ∈ X

noncomputable def core (D : Finset (Finset α)) (U : Finset α) (i : α) :=
  U.filter (impliesIn D i)

def compactForm (D : Finset (Finset α)) (U : Finset α) :=
  ∀ i ∈ U, (core D U i).card ≤ 3 ∧
    (3 ≤ (core D U i).card → ∀ j ∈ core D U i, impliesIn D j i)

lemma core_exists (D : Finset (Finset α)) (U : Finset α)
    (sub : ∀ X ∈ D, X ⊆ U) (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    {i : α} {X : Finset α} (xd : X ∈ D) (ix : i ∈ X) :
    core D U i ∈ D ∧ core D U i ⊆ X := by
  obtain ⟨h,prop⟩ := OMA.ZeroSinks.properties D meet i
  obtain ⟨e,k⟩ := prop X xd ix
  have eq : core D U i = _ := show core D U i = (if z : (D.filter (i ∈ ·)).Nonempty then
      Classical.choose ((D.filter (i ∈ ·)).exists_min_image Finset.card z) else {i}) from by
    refine Subset.antisymm (fun j hj => (mem_filter.mp hj).2 _ e h) ?_
    intro j hj
    exact mem_filter.mpr ⟨sub _ e hj,fun A ad ia => (prop A ad ia).2 hj⟩
  rw [eq]
  exact ⟨e,k⟩

lemma directed_pair (D : Finset (Finset α)) (U : Finset α)
    (sub : ∀ X ∈ D, X ⊆ U) (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (shape : compactForm D U) (size : 5 < U.card)
    {i j : α} (iu : i ∈ U) (ju : j ∈ U) (ij : impliesIn D i j) (ji : ¬ impliesIn D j i) :
    {j} ∈ D ∧ {j,i} ∈ D := by
  have ne : j ≠ i := by rintro rfl; contradiction
  have jj : j ∈ core D U i := mem_filter.mpr ⟨ju,ij⟩
  have ii : i ∈ core D U i := mem_filter.mpr ⟨iu,fun _ _ h => h⟩
  have cap : (core D U i).card ≤ 2 :=
    Nat.le_of_not_gt fun h => ji ((shape i iu).2 h j jj)
  have eq : ({j,i} : Finset α) = core D U i :=
    eq_of_subset_of_card_le (insert_subset jj (singleton_subset_iff.mpr ii))
      (by simpa [ne] using cap)
  have pair : ({j,i} : Finset α) ∈ D := by
    rw [eq]
    by_cases some : ∃ X ∈ D, i ∈ X
    · obtain ⟨X,hX,h⟩ := some
      exact (core_exists D U sub meet hX h).1
    · exact False.elim (by
        have all : U ⊆ core D U i := fun z hz =>
          mem_filter.mpr ⟨hz,fun X xd ix => (some ⟨X,xd,ix⟩).elim⟩
        have := card_le_card all
        omega)
  unfold impliesIn at ji
  push Not at ji
  obtain ⟨X,xd,jx,ix⟩ := ji
  have sing : ({j,i} : Finset α) ∩ X = {j} := by
    ext z
    simp only [mem_inter,mem_insert,mem_singleton]
    grind
  exact ⟨sing ▸ meet _ pair _ xd,pair⟩

def Separates (D : Finset (Finset α)) (J : Finset α) :=
  ∀ X ∈ D, ∀ Y ∈ D, X ∩ J = Y ∩ J → X = Y

lemma representatives {n : ℕ} (D : Finset (Finset (Fin n))) (U : Finset (Fin n))
    (sub : ∀ X ∈ D, X ⊆ U) :
    ∃ J ⊆ U, Separates D J ∧
      ∀ i ∈ J, ∀ j ∈ J, impliesIn D i j → impliesIn D j i → i = j := by
  let R (i) (j) := ∀ X ∈ D, i ∈ X ↔ j ∈ X
  let J := U.filter fun i => ∀ j ∈ U, R i j → i ≤ j
  have rep (i) (iu : i ∈ U) : ∃ j ∈ J, R i j := by
    let A := U.filter (R i)
    have ne : A.Nonempty := ⟨i,mem_filter.mpr ⟨iu,fun X _ => Iff.rfl⟩⟩
    have mem := mem_filter.mp (min'_mem A ne)
    refine ⟨A.min' ne,mem_filter.mpr ⟨mem.1,?_⟩,mem.2⟩
    intro k ku kr
    exact min'_le A _ (mem_filter.mpr ⟨ku,fun X xd => (mem.2 X xd).trans (kr X xd)⟩)
  refine ⟨J,filter_subset _ _,?_,?_⟩
  · intro X xd Y yd eq
    ext i
    by_cases h : i ∈ U
    · obtain ⟨j,jm,r⟩ := rep i h
      rw [r X xd,r Y yd]
      simpa only [mem_inter,jm,and_true] using
        (show j ∈ X ∩ J ↔ j ∈ Y ∩ J by rw [eq])
    · exact iff_of_false (fun hx => h (sub _ xd hx)) (fun hy => h (sub _ yd hy))
  · intro i hi j hj ij ji
    exact le_antisymm
      ((mem_filter.mp hi).2 j (mem_filter.mp hj).1 (fun X xd => ⟨ij X xd,ji X xd⟩))
      ((mem_filter.mp hj).2 i (mem_filter.mp hi).1 (fun X xd => ⟨ji X xd,ij X xd⟩))

lemma image_score (E : Finset (Finset α)) (J : Finset α)
    (sep : Separates E J) (i : α) (ij : i ∈ J) :
    score (E.image fun X => X ∩ J) i = score E i := by
  let f (X : Finset α) := X ∩ J
  have inj : Set.InjOn f E := fun X hX Y hY he => sep X hX Y hY he
  have small : Set.InjOn f ↑(E.filter (i ∈ ·)) :=
    fun X hx Y hy h => sep _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 h
  have eq : (E.image f).filter (i ∈ ·) = (E.filter (i ∈ ·)).image f := by
    ext A
    constructor
    · intro h
      obtain ⟨e,ia⟩ := mem_filter.mp h
      obtain ⟨X,hx,rfl⟩ := mem_image.mp e
      exact mem_image.mpr ⟨X,mem_filter.mpr ⟨hx,(mem_inter.mp ia).1⟩,rfl⟩
    · intro h
      obtain ⟨X,hx,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hx).1,
        mem_inter.mpr ⟨(mem_filter.mp hx).2,ij⟩⟩
  change score (E.image f) i = _
  rw [score,eq,card_image_of_injOn inj,card_image_of_injOn small]
  rfl

def gain (D : Finset (Finset α)) (T : Finset α) (w : α → ℕ) :=
  ∑ i ∈ T, (w i : ℤ) * score (D.filter (· ⊆ T)) i

/-- Product-weighted variant of weighted_transfer_nonzero from
    @KishanBagaria. We only require a nonnegative aggregate score. -/
lemma aggregate {U : Finset α} (F : Finset (Finset α)) (hsub : ∀ A ∈ F, A ⊆ U)
    (m : ℕ) (size : U.card = m+5) (w : α → ℕ) (hw : ∃ k ∈ U, 0 < w k)
    (x : α → ℝ)
    (bound : 0 ≤ ∑ T ∈ U.powersetCard 5, mass U x T *
      (gain (F.image fun A => U \ A) T w : ℝ)) :
    ∃ k ∈ U,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i := by
  let c (B : Finset α) := ∏ i ∈ B, x i
  let balance (B : Finset α) (k : α) := ((F.filter (B ⊆ ·)).card : ℤ) -
    2*((F.filter (fun A => B ⊆ A ∧ k ∉ A)).card : ℤ)
  let f (k : α) (B : Finset α) :=
    (w k : ℝ) * (c B * (if k ∈ B then 0 else (balance B k : ℝ)))
  by_contra! neg
  have bad (k) (hk : k ∈ U) : (∑ B ∈ U.powersetCard m, f k B) ≤ 0 := by
    unfold f
    rw [← mul_sum,← point_excess F hsub m c]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_neg.mpr (neg k hk)).le
  have serious : ∃ k ∈ U, (∑ B ∈ U.powersetCard m, f k B) < 0 := by
    obtain ⟨k,hk,pos⟩ := hw
    refine ⟨k,hk,?_⟩
    unfold f
    rw [← mul_sum,← point_excess F hsub m c]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast pos) (sub_neg.mpr (neg k hk))
  have hneg := sum_neg' bad serious
  rw [sum_comm] at hneg
  apply (not_lt_of_ge bound)
  refine lt_of_eq_of_lt ?_ hneg
  symm
  apply sum_bij' (fun B _ => U \ B) (fun T _ => U \ T)
  · intro B hb
    obtain ⟨bu,bc⟩ := mem_powersetCard.mp hb
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset bu,size,bc];omega⟩
  · intro T ht
    obtain ⟨tu,tc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset tu,size,tc];omega⟩
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1
  intro B hB
  have bu := (mem_powersetCard.mp hB).1
  have eq : gain (F.image fun A => U \ A) (U \ B) w =
      ∑ i ∈ U \ B, (w i : ℤ) * balance B i := by
    refine sum_congr rfl fun i hi => ?_
    exact congrArg (fun z : ℤ => (w i : ℤ) * z) (complement_score hsub bu (mem_sdiff.mp hi).1)
  rw [eq,mass,Finset.sdiff_sdiff_eq_self bu,Int.cast_sum,mul_sum,sdiff_eq_filter,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases ib : i ∈ B
  · simp [f,ib]
  · simp [f,c,ib]; ring


structure Frame (D : Finset (Finset α)) (U : Finset α) : Prop where
  sub : ∀ X ∈ D, X ⊆ U
  bot : ∅ ∈ D
  meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D
  shape : compactForm D U
  size : 5 < U.card

noncomputable def leaves (D : Finset (Finset α)) (U : Finset α) (b : α) :=
  U.filter fun i => i ≠ b ∧ {b} ∈ D ∧ impliesIn D i b

def extra (U L : Finset α) (b : α) := U \ insert b L
def value (D : Finset (Finset α)) (T : Finset α) (i : α) := score (D.filter (· ⊆ T)) i

variable {D : Finset (Finset α)} {U : Finset α} {i j b : α}

lemma leaf_mem : i ∈ leaves D U b ↔ i ∈ U ∧ i ≠ b ∧ {b} ∈ D ∧ impliesIn D i b :=
  mem_filter

lemma leaf_ne (h : i ∈ leaves D U b) : i ≠ b := (leaf_mem.mp h).2.1

lemma leaf_imp (h : i ∈ leaves D U b) : impliesIn D i b := (leaf_mem.mp h).2.2.2

lemma center_present (h : i ∈ leaves D U b) : {b} ∈ D := (leaf_mem.mp h).2.2.1

lemma Frame.center (f : Frame D U) (h : i ∈ leaves D U b) : b ∈ U :=
  f.sub _ (center_present h) (mem_singleton_self _)

lemma Frame.pair (f : Frame D U) (h : i ∈ leaves D U b) : {b,i} ∈ D := by
  apply (directed_pair D U f.sub f.meet f.shape f.size (leaf_mem.mp h).1
    (f.center h) (leaf_imp h) ?_).2
  exact fun g => leaf_ne h (mem_singleton.mp (g _ (center_present h) (mem_singleton_self _)))

lemma Frame.unique (f : Frame D U) (h : i ∈ leaves D U b)
    (k : i ∈ leaves D U j) : b = j := by
  have e := leaf_imp k _ (f.pair h) (by simp)
  have := leaf_ne k
  simp only [mem_insert,mem_singleton] at e
  grind

lemma Frame.leaf_max (f : Frame D U) (h : i ∈ leaves D U b)
    (ju : j ∈ U) (ji : impliesIn D j i) : j = i := by
  by_contra ne
  by_cases ij : impliesIn D i j
  · have e := ij _ (f.pair h) (by simp)
    simp only [mem_insert,mem_singleton] at e
    have eq : j = b := e.resolve_right ne
    subst j
    exact leaf_ne h (mem_singleton.mp (ji _ (center_present h) (mem_singleton_self _)))
  have sing := (directed_pair D U f.sub f.meet f.shape f.size ju (leaf_mem.mp h).1 ji ij).1
  exact leaf_ne h (mem_singleton.mp (leaf_imp h _ sing (mem_singleton_self _))).symm

lemma Frame.outside (f : Frame D U) (bd : {b} ∈ D) (je : j ∈ extra U (leaves D U b) b) :
    core D U j ⊆ extra U (leaves D U b) b := by
  obtain ⟨ju,no⟩ := mem_sdiff.mp je
  intro i hi
  obtain ⟨iu,ji⟩ := mem_filter.mp hi
  refine mem_sdiff.mpr ⟨iu,?_⟩
  intro h
  rcases mem_insert.mp h with rfl|il
  · have ne : j ≠ i := fun e => no (mem_insert.mpr (Or.inl e))
    exact no (mem_insert_of_mem (leaf_mem.mpr ⟨ju,ne,bd,ji⟩))
  · have eq := f.leaf_max il ju ji
    exact no (mem_insert_of_mem (eq.symm ▸ il))

end ForestFive

namespace ForestFive
open Finset OMA.FiveTransport
open scoped Classical
variable {α : Type} [DecidableEq α]
variable {D : Finset (Finset α)} {U X Y Z : Finset α} {i j b e : α}

/-- Sections of D, with X fixed and Y varying. -/
def part (D : Finset (Finset α)) (X Y : Finset α) :=
  Y.powerset.filter fun S => X ∪ S ∈ D

def num (D : Finset (Finset α)) (X Y : Finset α) : ℕ := (part D X Y).card

lemma part_mem {V : Finset α} : V ∈ part D X Y ↔ V ⊆ Y ∧ X ∪ V ∈ D := by
  simp only [part, mem_filter,mem_powerset]

lemma part_empty : part D ∅ Y = D.filter (· ⊆ Y) := by
  ext
  simp [part_mem,and_comm]

lemma num_ge (h : X ∈ D) (Y : Finset α) : 1 ≤ num D X Y := by
  exact card_pos.mpr ⟨∅,part_mem.mpr ⟨empty_subset _,by simp [h]⟩⟩

lemma num_le (D : Finset (Finset α)) (X Y : Finset α) : num D X Y ≤ 2^Y.card := by
  simpa only [num,card_powerset] using
    (card_le_card (show part D X Y ⊆ Y.powerset from filter_subset _ _))

lemma lower_slice (ei : e ∉ Y) :
    (part D X (insert e Y)).filter (e ∉ ·) = part D X Y := by
  ext V
  simp only [mem_filter,part_mem]
  constructor
  · rintro ⟨⟨sub,vd⟩,ee⟩
    exact ⟨fun z hz => (mem_insert.mp (sub hz)).resolve_left (by rintro rfl; contradiction),vd⟩
  · exact fun h => ⟨⟨h.1.trans (subset_insert _ _),h.2⟩,fun a => ei (h.1 a)⟩

lemma upper_slice (ei : e ∉ Y) :
    ((part D X (insert e Y)).filter (e ∈ ·)).card = num D (insert e X) Y := by
  apply card_bij' (fun V _ => V.erase e) (fun W _ => insert e W)
  · exact fun V hv => insert_erase (mem_filter.mp hv).2
  · exact fun W hw => erase_insert (fun h => ei ((part_mem.mp hw).1 h))
  · intro V hv
    obtain ⟨h,ev⟩ := mem_filter.mp hv
    obtain ⟨sub,vd⟩ := part_mem.mp h
    refine part_mem.mpr ⟨fun z hz => (mem_insert.mp (sub (mem_erase.mp hz).2)).resolve_left
      (mem_erase.mp hz).1,?_⟩
    have eq : insert e X ∪ V.erase e = X ∪ V := by
      ext z
      simp only [mem_union,mem_insert,mem_erase]
      grind
    rwa [eq]
  · intro W hw
    obtain ⟨sub,wd⟩ := part_mem.mp hw
    refine mem_filter.mpr ⟨part_mem.mpr ⟨insert_subset_insert e sub,?_⟩,mem_insert_self _ _⟩
    have eq : X ∪ insert e W = insert e X ∪ W := by ext; simp
    rwa [eq]

lemma num_insert (D : Finset (Finset α)) (X : Finset α) (ei : e ∉ Y) :
    num D X (insert e Y) = num D X Y + num D (insert e X) Y := by
  have t := card_filter_add_card_filter_not (s := part D X (insert e Y)) (e ∈ ·)
  rw [lower_slice ei,upper_slice ei] at t
  exact t.symm.trans (Nat.add_comm _ _)

lemma value_insert (D : Finset (Finset α)) (ei : e ∉ Y) :
    value D (insert e Y) e = (num D ∅ Y : ℤ) - num D {e} Y := by
  have h := upper_slice (D := D) (X := ∅) ei
  rw [part_empty] at h
  change _ = num D {e} Y at h
  have r := num_insert D ∅ ei
  unfold value score
  change _ - 2 * (_ : ℤ) = _
  rw [h,← part_empty]
  change (num D ∅ (insert e Y) : ℤ) - _ = _
  rw [r,insert_empty_eq,Nat.cast_add]
  ring

lemma pair_value (D : Finset (Finset α)) (hi : i ∉ Y) (hj : j ∉ Y) (ne : i ≠ j) :
    value D (insert i (insert j Y)) i + value D (insert i (insert j Y)) j =
      2 * ((num D ∅ Y : ℤ) - num D {i,j} Y) := by
  rw [value_insert D (by simp [hi,ne]),insert_comm i j,
    value_insert D (by simp [hj,Ne.symm ne])]
  rw [num_insert _ ∅ hj,num_insert _ {i} hj,num_insert _ ∅ hi,num_insert _ {j} hi]
  simp only [insert_empty_eq,Nat.cast_add,show ({j,i} : Finset α) = {i,j} by ext; simp; tauto]
  ring

end ForestFive

namespace ForestFive
open Finset OMA.FiveTransport
open scoped Classical
variable {α : Type} [DecidableEq α]
variable {D : Finset (Finset α)} {U X Y Z : Finset α} {i j b e : α}

lemma num_mono (D : Finset (Finset α)) (X : Finset α) (h : Z ⊆ Y) :
    num D X Z ≤ num D X Y :=
  card_le_card (fun _ hz => part_mem.mpr ⟨(part_mem.mp hz).1.trans h,(part_mem.mp hz).2⟩)

/-- Each variable point has a witness set in D, contained in the variable part.
    Encode a projection by its nontrivial witness sets. -/
lemma Frame.encode (f : Frame D U) (by' : Z ⊆ Y)
    (fixed : ∀ V ∈ part D X Y, Z ⊆ V)
    (isolated : ∀ V ∈ part D X Y, ∀ z ∈ V, core D U z ⊆ V) :
    num D X Y ≤ 2 ^ (num D ∅ Y - num D ∅ Z) := by
  let code (V : Finset α) := part D ∅ V \ part D ∅ Z
  have invariant (V W : Finset α) (hv : V ∈ part D X Y) (hw : W ∈ part D X Y)
      (eq : code V = code W) : V ⊆ W := by
    intro z zv
    by_cases hz : z ∈ Z
    · exact fixed _ hw hz
    obtain ⟨sub,vd⟩ := part_mem.mp hv
    have zt := mem_union_right X zv
    have real := (core_exists D U f.sub f.meet vd zt).1
    have own : z ∈ core D U z := mem_filter.mpr ⟨f.sub _ vd zt,fun _ _ h => h⟩
    have hc : core D U z ∈ code V := mem_sdiff.mpr ⟨part_mem.mpr
      ⟨isolated V hv z zv,by simpa using real⟩,fun h => hz ((part_mem.mp h).1 own)⟩
    rw [eq] at hc
    exact (part_mem.mp (mem_sdiff.mp hc).1).1 own
  have h : num D X Y ≤ (code Y).powerset.card := by
    apply card_le_card_of_injOn code
    · intro V hv
      exact mem_powerset.mpr (fun S hs => mem_sdiff.mpr ⟨part_mem.mpr
        ⟨(part_mem.mp (mem_sdiff.mp hs).1).1.trans (part_mem.mp hv).1,
          (part_mem.mp (mem_sdiff.mp hs).1).2⟩,(mem_sdiff.mp hs).2⟩)
    · exact fun V hv W hw he => Subset.antisymm
        (invariant V W hv hw he) (invariant W V hw hv he.symm)
  have incl : part D ∅ Z ⊆ part D ∅ Y := fun V hv =>
    part_mem.mpr ⟨(part_mem.mp hv).1.trans by',(part_mem.mp hv).2⟩
  rw [card_powerset,show code Y = part D ∅ Y \ part D ∅ Z from rfl,card_sdiff_of_subset incl] at h
  exact h

lemma Frame.external_core (f : Frame D U) (bd : {b} ∈ D)
    (ys : Y ⊆ extra U (leaves D U b) b) (xs : X ⊆ insert b (leaves D U b))
    (V : Finset α) (hv : V ∈ part D X Y) (z : α) (zv : z ∈ V) :
    core D U z ⊆ V := by
  obtain ⟨sub,vd⟩ := part_mem.mp hv
  intro t ht
  have p := f.outside bd (ys (sub zv)) ht
  exact (mem_union.mp ((core_exists D U f.sub f.meet vd (mem_union_right X zv)).2 ht)).resolve_left
    (fun tx => (mem_sdiff.mp p).2 (xs tx))

lemma Frame.ext_count (f : Frame D U) (bd : {b} ∈ D)
    (ys : Y ⊆ extra U (leaves D U b) b) (xs : X ⊆ insert b (leaves D U b)) :
    num D X Y ≤ 2 ^ (num D ∅ Y - 1) := by
  have n0 : num D ∅ ∅ = 1 := by
    have := num_ge f.bot (∅ : Finset α)
    have h := num_le D ∅ ∅
    simp at h
    omega
  rw [← n0]
  exact f.encode (empty_subset _) (fun _ _ => empty_subset _) (f.external_core bd ys xs)

lemma Frame.equal_ext (f : Frame D U) (bd : {b} ∈ D)
    (ys : insert e Z ⊆ extra U (leaves D U b) b)
    (xs : X ⊆ insert b (leaves D U b))
    (eq : num D ∅ (insert e Z) = num D ∅ Z) :
    num D X (insert e Z) = num D X Z := by
  have ss : part D ∅ Z ⊆ part D ∅ (insert e Z) := fun V hv =>
    part_mem.mpr ⟨(part_mem.mp hv).1.trans (subset_insert _ _),(part_mem.mp hv).2⟩
  have he := eq_of_subset_of_card_le ss eq.le
  apply Nat.le_antisymm _ (num_mono _ _ (subset_insert _ _))
  apply card_le_card
  intro V hv
  obtain ⟨sub,vd⟩ := part_mem.mp hv
  refine part_mem.mpr ⟨?_,vd⟩
  intro z zv
  have xz := mem_union_right X zv
  have hd := (core_exists D U f.sub f.meet vd xz).1
  have p : core D U z ∈ part D ∅ (insert e Z) := part_mem.mpr
    ⟨(f.external_core bd ys xs V hv z zv).trans sub,by simpa using hd⟩
  rw [←he] at p
  exact (part_mem.mp p).1 (mem_filter.mpr ⟨f.sub _ vd xz,fun _ _ h => h⟩)

end ForestFive

namespace ForestFive
open Finset OMA.FiveTransport
open scoped Classical
variable {α : Type} [DecidableEq α]
variable {D : Finset (Finset α)} {U X Y Z : Finset α} {i j b e : α}

lemma Frame.meet_count (f : Frame D U) (X Z Y : Finset α) :
    num D X Y + num D Z Y ≤ 2^Y.card + num D (X ∩ Z) Y := by
  let P := part D X Y
  let Q := part D Z Y
  have a : (P ∪ Q).card ≤ 2^Y.card := by
    rw [← card_powerset]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have h : (P ∩ Q).card ≤ num D (X ∩ Z) Y := by
    apply card_le_card
    intro V hv
    obtain ⟨px,pz⟩ := mem_inter.mp hv
    refine part_mem.mpr ⟨(part_mem.mp px).1,?_⟩
    rw [inter_union_distrib_right]
    exact f.meet _ (part_mem.mp px).2 _ (part_mem.mp pz).2
  exact (card_union_add_card_inter P Q).symm.le.trans (Nat.add_le_add a h)

lemma forced_zero (il : i ∈ leaves D U b) (hi : i ∈ X) (hb : b ∉ X) (hy : b ∉ Y) :
    num D X Y = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro V hv
  obtain ⟨sub,vd⟩ := part_mem.mp hv
  exact hy (sub ((mem_union.mp (leaf_imp il _ vd (mem_union_left V hi))).resolve_left hb))

lemma forced_reduce (il : i ∈ leaves D U b) (hi : i ∈ X) (hb : b ∉ X) (hy : b ∉ Y) :
    num D X (insert b Y) = num D (insert b X) Y := by
  rw [num_insert _ _ hy,forced_zero il hi hb hy,zero_add]

lemma Frame.siblings (f : Frame D U) (il : i ∈ leaves D U b) (jl : j ∈ leaves D U b)
    (ij : i ≠ j) (T : Finset α) (sz : T.card = 5) (bt : b ∈ T) (it : i ∈ T) (jt : j ∈ T) :
    0 ≤ value D T i + value D T j := by
  let W := (T.erase i).erase j
  have iw : i ∉ W := by simp [W]
  have jw : j ∉ W := by simp [W]
  have ew : T = insert i (insert j W) := by
    rw [show W = (T.erase i).erase j from rfl,insert_erase (mem_erase.mpr ⟨Ne.symm ij,jt⟩),insert_erase it]
  rw [ew,pair_value _ iw jw ij]
  have bw : b ∈ W := mem_erase.mpr ⟨(leaf_ne jl).symm,mem_erase.mpr ⟨(leaf_ne il).symm,bt⟩⟩
  have wc : (W.erase b).card = 2 := by
    rw [card_erase_of_mem bw,show W = (T.erase i).erase j from rfl,
      card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ij,jt⟩),card_erase_of_mem it,sz]
  have fixed (V : Finset α) (hv : V ∈ part D {i,j} W) : {b} ⊆ V := by
    apply singleton_subset_iff.mpr
    have h := leaf_imp il _ (part_mem.mp hv).2 (by simp)
    exact (mem_union.mp h).resolve_left (by simp [(leaf_ne il).symm,(leaf_ne jl).symm])
  have isolated (V : Finset α) (hv : V ∈ part D {i,j} W) (z : α) (zv : z ∈ V) :
      core D U z ⊆ V := by
    obtain ⟨sub,vd⟩ := part_mem.mp hv
    have zh : z ∈ ({i,j} : Finset α) ∪ V := mem_union_right _ zv
    have zu := f.sub _ vd zh
    intro t ht
    apply (mem_union.mp ((core_exists D U f.sub f.meet vd zh).2 ht)).resolve_left
    intro h
    rcases mem_insert.mp h with rfl|e
    · exact iw (f.leaf_max il zu (mem_filter.mp ht).2 ▸ sub zv)
    · rw [mem_singleton.mp e] at ht
      exact jw (f.leaf_max jl zu (mem_filter.mp ht).2 ▸ sub zv)
  have bound := f.encode (singleton_subset_iff.mpr bw) fixed isolated
  have lower : 2 ≤ num D ∅ {b} := by
    have z := num_insert D ∅ (notMem_empty b)
    rw [insert_empty_eq] at z
    have h := num_ge f.bot (∅ : Finset α)
    have k := num_ge (center_present il) (∅ : Finset α)
    omega
  have base := num_mono D ∅ (singleton_subset_iff.mpr bw)
  have cap : num D {i,j} W ≤ 4 := by
    have t := num_le D {b,i,j} (W.erase b)
    rw [wc] at t
    have h := forced_reduce il (X := {i,j}) (by simp) (by simp [(leaf_ne il).symm,(leaf_ne jl).symm])
      (notMem_erase b W)
    rw [insert_erase bw] at h
    exact h.le.trans t
  by_cases ge : 4 ≤ num D ∅ W
  · omega
  have d : num D ∅ W - num D ∅ {b} ≤ 1 := by omega
  have k := bound.trans (Nat.pow_le_pow_right (by decide : 0 < 2) d)
  omega

end ForestFive

namespace ForestFive
open Finset OMA.FiveTransport
open scoped Classical
variable {α : Type} [DecidableEq α]
variable {D : Finset (Finset α)} {U X Y Z : Finset α} {i j b e : α}

def unary (D : Finset (Finset α)) (b i : α) (Y : Finset α) :=
  value D (insert i (insert b Y)) i

def binary (D : Finset (Finset α)) (b i j : α) (Y : Finset α) :=
  value D (insert j (insert i (insert b Y))) j

lemma leaf_out (il : i ∈ leaves D U b) (ys : Y ⊆ extra U (leaves D U b) b) : i ∉ Y :=
  fun h => (mem_sdiff.mp (ys h)).2 (mem_insert_of_mem il)

lemma center_out (ys : Y ⊆ extra U (leaves D U b) b) : b ∉ Y :=
  fun h => (mem_sdiff.mp (ys h)).2 (mem_insert_self _ _)

lemma unary_eq (il : i ∈ leaves D U b) (ys : Y ⊆ extra U (leaves D U b) b) :
    unary D b i Y = (num D ∅ Y : ℤ) + num D {b} Y - num D {b,i} Y := by
  have bi := leaf_ne il
  have iy := leaf_out il ys
  have by' := center_out ys
  unfold unary
  rw [value_insert _ (by simp [bi,iy]),num_insert _ ∅ by',Nat.cast_add,
    forced_reduce il (mem_singleton_self _) (by simp [Ne.symm bi]) by']
  rfl

lemma binary_eq (il : i ∈ leaves D U b) (jl : j ∈ leaves D U b) (ij : i ≠ j)
    (ys : Y ⊆ extra U (leaves D U b) b) :
    binary D b i j Y = (num D ∅ Y : ℤ) + num D {b} Y + num D {b,i} Y -
      (num D {b,j} Y + (num D {b,i,j} Y : ℤ)) := by
  have bi := leaf_ne il
  have bj := leaf_ne jl
  have iy := leaf_out il ys
  have jy := leaf_out jl ys
  have by' := center_out ys
  have si : i ∉ insert b Y := by simp [bi,iy]
  unfold binary
  rw [value_insert _ (by simp [Ne.symm ij,bj,jy]),num_insert _ ∅ si,num_insert _ {j} si,
    num_insert _ ∅ by',insert_empty_eq,insert_empty_eq,
    forced_reduce il (mem_singleton_self _) (by simp [Ne.symm bi]) by',
    forced_reduce jl (mem_singleton_self _) (by simp [Ne.symm bj]) by',
    forced_reduce il (mem_insert_self _ _) (by simp [Ne.symm bi,Ne.symm bj]) by']
  simp only [Nat.cast_add]

lemma Frame.short (f : Frame D U) (bd : {b} ∈ D)
    (ys : Y ⊆ extra U (leaves D U b) b) (xs : X ⊆ insert b (leaves D U b))
    (h : num D ∅ Y ≤ 3) : num D X Y ≤ num D ∅ Y + 1 := by
  have n := num_ge f.bot Y
  have r := f.ext_count bd ys xs
  interval_cases g : num D ∅ Y <;> norm_num at r ⊢ <;> omega

lemma Frame.two_unary (f : Frame D U) (il : i ∈ leaves D U b) (jl : j ∈ leaves D U b)
    (ij : i ≠ j) (ys : Y ⊆ extra U (leaves D U b) b) (size : Y.card = 3) :
    0 ≤ unary D b i Y + unary D b j Y := by
  rw [unary_eq il ys,unary_eq jl ys]
  have bd := center_present il
  have qb := num_ge bd Y
  by_cases h : num D ∅ Y ≤ 3
  · have ri := f.short bd ys (X := {b,i}) (by simp [il]) h
    have rj := f.short bd ys (X := {b,j}) (by simp [jl]) h
    omega
  have r := f.meet_count {b,i} {b,j} Y
  have eq : ({b,i} : Finset α) ∩ {b,j} = {b} := by
    ext z
    simp only [mem_inter,mem_insert,mem_singleton]
    grind
  rw [eq,size] at r
  omega

lemma Frame.cross (f : Frame D U) (il : i ∈ leaves D U b) (jl : j ∈ leaves D U b)
    (ij : i ≠ j) (ys : insert e Z ⊆ extra U (leaves D U b) b)
    (ez : e ∉ Z) (size : Z.card = 2) :
    0 ≤ unary D b i (insert e Z) + binary D b i j Z := by
  have zs := (subset_insert _ _).trans ys
  rw [unary_eq il ys,binary_eq il jl ij zs]
  have bd := center_present il
  have nz := num_ge f.bot Z
  have qz := num_ge bd Z
  have qy := num_ge bd (insert e Z)
  have nx := num_mono D ∅ (subset_insert e Z)
  have hc : ({b,i,j} : Finset α) ⊆ insert b (leaves D U b) := insert_subset_insert _ (insert_subset il (singleton_subset_iff.mpr jl))
  have hij := num_le D {b,i,j} Z
  have hj := num_le D {b,j} Z
  rw [size] at hij hj
  have u := f.ext_count bd zs hc
  by_cases eq : num D ∅ (insert e Z) = num D ∅ Z
  · rw [f.equal_ext bd ys (X := {b,i}) (by simp [il]) eq,eq]
    by_cases h : num D ∅ Z ≤ 3
    · have h1 := f.short bd zs hc h
      have h2 := f.short bd zs (X := {b,j}) (by simp [jl]) h
      omega
    omega
  by_cases small : num D ∅ (insert e Z) ≤ 2
  · have t := f.ext_count bd ys (X := {b,i}) (by simp [il])
    have v := f.ext_count bd zs (X := {b,j}) (by simp [jl])
    rw [show num D ∅ Z = 1 by omega] at u v
    rw [show num D ∅ (insert e Z) = 2 by omega] at t
    omega
  have r := f.meet_count {e,b,i} {b,j} Z
  have je : j ≠ e := fun g => leaf_out jl ys (mem_insert.mpr (Or.inl g))
  have g : ({e,b,i} : Finset α) ∩ {b,j} = {b} := by
    ext z
    simp only [mem_inter,mem_insert,mem_singleton]
    grind
  rw [size,g] at r
  rw [num_insert _ {b,i} ez]
  by_cases h : 3 ≤ num D ∅ Z
  · omega
  have v := u.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : num D ∅ Z - 1 ≤ 1))
  by_cases hz : 2 ≤ num D ∅ Z
  · omega
  rw [show num D ∅ Z = 1 by omega] at u
  omega

end ForestFive

namespace ForestFive
open Finset OMA.FiveTransport
open scoped Classical
variable {α : Type} [DecidableEq α]
variable {D : Finset (Finset α)} {U X Y Z : Finset α} {i j b e : α}

/-- Product weights for external labels after fixing the leaves in a window. -/
def layerSum (E : Finset α) (x : α → ℝ) (k : ℕ) (g : Finset α → ℤ) :=
  ∑ Y ∈ E.powersetCard k, mass E x Y * (g Y : ℝ)

abbrev Route (α : Type) := Σ _ : Finset α × Finset α, α

def routes (E : Finset α) :=
  (E.powersetCard 3 ×ˢ E.powersetCard 2).sigma fun p => p.1 \ p.2

def reverseRoute (p : Route α) : Route α :=
  ⟨(insert p.2 p.1.2,p.1.1.erase p.2),p.2⟩

lemma route_mem {E : Finset α} {p : Route α} (hp : p ∈ routes E) :
    reverseRoute p ∈ routes E ∧ reverseRoute (reverseRoute p) = p := by
  rcases p with ⟨⟨Y,Z⟩,e⟩
  simp only [routes,mem_sigma,mem_product,mem_powersetCard,mem_sdiff] at hp
  obtain ⟨⟨⟨ys,yc⟩,zs,zc⟩,ey,ez⟩ := hp
  constructor
  · simp only [reverseRoute,routes,mem_sigma,mem_product,mem_powersetCard,mem_sdiff]
    exact ⟨⟨⟨insert_subset (ys ey) zs,by rw [card_insert_of_notMem ez,zc]⟩,
      (erase_subset _ _).trans ys,by rw [card_erase_of_mem ey,yc]⟩,
      mem_insert_self _ _,notMem_erase _ _⟩
  · simp [reverseRoute,insert_erase ey,erase_insert ez]

noncomputable def fare (E : Finset α) (x : α → ℝ) (p : Route α) : ℝ :=
  mass E x p.1.1 * mass E x p.1.2 / ((p.1.1 \ p.1.2).card : ℝ)

lemma route_fare {E : Finset α} (x : α → ℝ) {p : Route α} (hp : p ∈ routes E) :
    fare E x p = fare E x (reverseRoute p) := by
  rcases p with ⟨⟨Y,Z⟩,e⟩
  simp only [routes,mem_sigma,mem_product,mem_powersetCard,mem_sdiff] at hp
  obtain ⟨⟨⟨ys,yc⟩,zs,zc⟩,ey,ez⟩ := hp
  have eq : insert e Z ∩ Y.erase e = Y ∩ Z := by
    ext z
    simp only [mem_inter,mem_insert,mem_erase]
    grind
  have card : (Y \ Z).card = (insert e Z \ Y.erase e).card := by
    have a := card_sdiff_add_card_inter Y Z
    have b := card_sdiff_add_card_inter (insert e Z) (Y.erase e)
    rw [eq,card_insert_of_notMem ez] at b
    omega
  have eq1 : E \ Y.erase e = insert e (E \ Y) := by
    ext z
    have := ys ey
    simp only [mem_sdiff,mem_insert,mem_erase]
    grind
  have eq2 : E \ Z = insert e (E \ insert e Z) := by
    ext z
    have := ys ey
    simp only [mem_sdiff,mem_insert]
    grind
  simp only [fare,reverseRoute,mass,eq1,eq2,card]
  rw [prod_insert (by simp ), prod_insert (by simp [ey])]
  ring

lemma route_sum (E : Finset α) (x : α → ℝ) (g : Finset α → Finset α → ℝ) :
    (∑ p ∈ routes E, fare E x p * g p.1.1 p.1.2) =
    ∑ Y ∈ E.powersetCard 3, ∑ Z ∈ E.powersetCard 2,
      mass E x Y * mass E x Z * g Y Z := by
  rw [routes,sum_sigma,sum_product]
  refine sum_congr rfl fun Y hy => sum_congr rfl fun Z hz => ?_
  have nonempty : 0 < (Y \ Z).card := by
    have a := (mem_powersetCard.mp hy).2
    have b := (mem_powersetCard.mp hz).2
    have c := card_sdiff_add_card_inter Y Z
    have d := card_le_card (inter_subset_right (s₁ := Y) (s₂ := Z))
    omega
  have ne : ((Y \ Z).card : ℝ) ≠ 0 := by positivity
  simp only [fare,sum_const,nsmul_eq_mul]
  rw [← mul_assoc,mul_div_cancel₀ _ ne]

/-- A coupling of the weighted two- and three-subset measures. A singleton
    exchange reverses each marked pair and preserves its product weight. -/
lemma coupled (E : Finset α) (x : α → ℝ) (nn : ∀ i, 0 ≤ x i)
    (u v : Finset α → ℤ)
    (uv : ∀ Y ∈ E.powersetCard 3, ∀ e ∈ Y, 0 ≤ u Y + v (Y.erase e))
    (negative : layerSum E x 3 u < 0) : 0 ≤ layerSum E x 2 v := by
  let W (k) := ∑ T ∈ E.powersetCard k, mass E x T
  have ws : ∀ k, 0 ≤ W k := fun k => sum_nonneg fun T _ => mass_pos _ nn T
  have p3 : 0 < W 3 := by
    by_contra! h
    have eq := le_antisymm h (ws 3)
    have z := (sum_eq_zero_iff_of_nonneg (fun T _ => mass_pos E nn T)).mp eq
    exact negative.ne (sum_eq_zero fun T ht => by rw [z T ht,zero_mul])
  have good : 0 ≤ ∑ p ∈ routes E,
      (fare E x p * (u p.1.1 : ℝ) + fare E x p * (v (p.1.1.erase p.2) : ℝ) ) := by
    refine sum_nonneg fun p hp => ?_
    have h := mem_sigma.mp hp
    have pos : 0 ≤ fare E x p := div_nonneg
      (mul_nonneg (mass_pos _ nn _) (mass_pos _ nn _)) (Nat.cast_nonneg _)
    rw [← mul_add]
    refine mul_nonneg pos ?_
    exact_mod_cast uv _ (mem_product.mp h.1).1 _ (mem_sdiff.mp h.2).1
  have eq : (∑ p ∈ routes E, fare E x p * (v (p.1.1.erase p.2) : ℝ)) =
      ∑ p ∈ routes E, fare E x p * (v p.1.2 : ℝ) := by
    apply sum_bij' (fun p _ => reverseRoute p) (fun p _ => reverseRoute p)
      (fun p hp => (route_mem hp).1) (fun p hp => (route_mem hp).1)
      (fun p hp => (route_mem hp).2) (fun p hp => (route_mem hp).2)
    intro p hp
    rw [route_fare x hp]
    rfl
  rw [sum_add_distrib,eq,route_sum E x (fun Y _ => u Y),route_sum E x (fun _ Z => v Z)] at good
  have bound : 0 ≤ layerSum E x 3 u * W 2 + W 3 * layerSum E x 2 v := by
    apply good.trans_eq
    simp only [layerSum,W,mul_sum,sum_mul]
    congr 1
    · rw [sum_comm (s := E.powersetCard 2)]
      exact sum_congr rfl fun Y _ => sum_congr rfl fun Z _ => by ring
    · rw [sum_comm (s := E.powersetCard 2)]
      exact sum_congr rfl fun Y _ => sum_congr rfl fun Z _ => by ring
  exact nonneg_of_mul_nonneg_right
    (by linarith [mul_nonpos_of_nonpos_of_nonneg negative.le (ws 2)]) p3

end ForestFive

namespace ForestFive
open Finset OMA.FiveTransport
open scoped Classical
variable {α : Type} [DecidableEq α]
variable {D : Finset (Finset α)} {U X Y Z : Finset α} {i j b e : α}

def restricted (D : Finset (Finset α)) (U : Finset α) (x : α → ℝ)
    (b : α) (L H : Finset α) (j : α) :=
  ∑ T ∈ (U.powersetCard 5).filter (fun T => b ∈ T ∧ T ∩ L = H),
    mass U x T * (value D T j : ℝ)

lemma restrict_nn (D : Finset (Finset α)) (x : α → ℝ) (nn : ∀ i, 0 ≤ x i)
    {L H : Finset α} (lu : L ⊆ U) (bu : b ∈ U) (bl : b ∉ L)
    (hl : H ⊆ L) {k : ℕ} (size : H.card + 1 + k = 5)
    (j : α) (g : Finset α → ℤ)
    (eq : ∀ Y, value D (H ∪ insert b Y) j = g Y)
    (bound : 0 ≤ layerSum (extra U L b) x k g) :
    0 ≤ restricted D U x b L H j := by
  let E := extra U L b
  let R := (U.powersetCard 5).filter (fun T => b ∈ T ∧ T ∩ L = H)
  have fwd (Y) (hy : Y ∈ E.powersetCard k) :
      H ∪ insert b Y ∈ R ∧ (H ∪ insert b Y) ∩ E = Y := by
    obtain ⟨ys,yc⟩ := mem_powersetCard.mp hy
    have by' : b ∉ Y := fun h => (mem_sdiff.mp (ys h)).2 (mem_insert_self _ _)
    have dis : Disjoint H (insert b Y) := disjoint_left.mpr (by
      intro i ih h
      rcases mem_insert.mp h with e|iy
      · exact bl (e ▸ hl ih)
      exact (mem_sdiff.mp (ys iy)).2 (mem_insert_of_mem (hl ih)))
    constructor
    · refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (hl.trans lu)
        (insert_subset bu (ys.trans sdiff_subset)),?_⟩,by simp,?_⟩
      · rw [card_union_of_disjoint dis,card_insert_of_notMem by',yc]
        omega
      · ext i
        simp only [mem_inter,mem_union,mem_insert]
        have : i ∈ Y → i ∉ L := fun h il => (mem_sdiff.mp (ys h)).2 (mem_insert_of_mem il)
        grind
    · ext i
      simp only [mem_inter,mem_union,mem_insert]
      have h : i ∈ E → i ≠ b ∧ i ∉ L := fun ie => by
        simpa only [mem_insert,not_or] using (mem_sdiff.mp ie).2
      grind
  have bwd (T) (ht : T ∈ R) :
      T ∩ E ∈ E.powersetCard k ∧ H ∪ insert b (T ∩ E) = T := by
    obtain ⟨ts,bt,tl⟩ := mem_filter.mp ht
    obtain ⟨tu,tc⟩ := mem_powersetCard.mp ts
    have te : T ∩ E = T \ insert b L := by
      ext i
      simp only [E,extra,mem_inter,mem_sdiff]
      grind
    have ti : T ∩ insert b L = insert b H := by
      rw [← tl]
      ext i
      simp only [mem_inter,mem_insert]
      grind
    constructor
    · have r := card_sdiff_add_card_inter T (insert b L)
      rw [ti,card_insert_of_notMem (show b ∉ H from fun h => bl (hl h))] at r
      exact mem_powersetCard.mpr ⟨inter_subset_right,by rw [te]; omega⟩
    · rw [te,←tl]
      ext i
      simp only [mem_union,mem_inter,mem_sdiff,mem_insert]
      grind
  have mass_eq (Y) (hy : Y ∈ E.powersetCard k) :
      mass U x (H ∪ insert b Y) = (∏ i ∈ L \ H, x i) * mass E x Y := by
    have ys := (mem_powersetCard.mp hy).1
    have dis : Disjoint (L \ H) (E \ Y) := disjoint_left.mpr (by
      intro i h t
      exact (mem_sdiff.mp (mem_sdiff.mp t).1).2 (mem_insert_of_mem (mem_sdiff.mp h).1))
    have s : U \ (H ∪ insert b Y) = (L \ H) ∪ (E \ Y) := by
      ext i
      have h : i ∈ Y → i ≠ b ∧ i ∉ L := fun iy => by
        simpa only [mem_insert,not_or] using (mem_sdiff.mp (ys iy)).2
      simp only [E,extra,mem_sdiff,mem_union,mem_insert]
      grind
    rw [mass,mass,s,prod_union dis]
  have co : 0 ≤ ∏ i ∈ L \ H, x i := prod_nonneg fun i _ => nn i
  refine (mul_nonneg co bound).trans_eq ?_
  rw [layerSum,mul_sum]
  apply sum_bij' (fun Y _ => H ∪ insert b Y) (fun T _ => T ∩ E)
    (fun Y h => (fwd Y h).1) (fun T h => (bwd T h).1)
    (fun Y h => (fwd Y h).2) (fun T h => (bwd T h).2)
  intro Y hy
  rw [mass_eq Y hy,eq,mul_assoc]

lemma two_restrictions (D : Finset (Finset α)) (U : Finset α) (x : α → ℝ)
    (b : α) {L : Finset α} (il : i ∈ L) (ij : i ≠ j) :
    restricted D U x b (L.erase i) {j} j =
      restricted D U x b L {j} j + restricted D U x b L {i,j} j := by
  simp only [restricted,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  have h : T ∩ L.erase i = (T ∩ L).erase i := by ext; simp [and_left_comm]
  rw [h]
  by_cases it : i ∈ T
  · have a : T ∩ L ≠ {j} := fun eq => ij (mem_singleton.mp (eq ▸ mem_inter.mpr ⟨it,il⟩))
    have e : (T ∩ L).erase i = {j} ↔ T ∩ L = {i,j} := by
      constructor
      · intro hh
        rw [← hh,insert_erase (mem_inter.mpr ⟨it,il⟩)]
      · intro eq
        rw [eq,erase_insert (by simp [ij])]
    simp only [a,e,and_false,if_false,zero_add]
  · have a : T ∩ L ≠ {i,j} := fun eq =>
      it (mem_inter.mp (eq.symm ▸ (mem_insert_self i ({j} : Finset α)))).1
    simp [a,erase_eq_of_notMem (show i ∉ T ∩ L by simp [it])]

end ForestFive

namespace ForestFive
open Finset OMA.FiveTransport
open scoped Classical
variable {α : Type} [DecidableEq α]
variable {D : Finset (Finset α)} {U X Y Z : Finset α} {i j b e : α}

lemma Frame.pick (f : Frame D U) (x : α → ℝ) (nn : ∀ i, 0 ≤ x i)
    (many : 2 ≤ (leaves D U b).card) :
    ∃ M ⊆ leaves D U b, M.Nonempty ∧ ∀ j ∈ M, 0 ≤ restricted D U x b M {j} j := by
  let L := leaves D U b
  let E := extra U L b
  let test (i) := layerSum E x 3 (unary D b i)
  have lu : L ⊆ U := fun _ h => (leaf_mem.mp h).1
  have bl : b ∉ L := fun h => leaf_ne h rfl
  have ne : L.Nonempty := by apply card_pos.mp; unfold L; omega
  have bu := f.center ne.choose_spec
  have one (j) (jl : j ∈ L) (p : 0 ≤ test j) : 0 ≤ restricted D U x b L {j} j := by
    refine restrict_nn D x nn lu bu bl (singleton_subset_iff.mpr jl) (k := 3)
      (by simp) _ (unary D b j) ?_ p
    intro Y
    simp [unary,insert_comm]
  by_cases all : ∀ i ∈ L, 0 ≤ test i
  · exact ⟨L,Subset.rfl,ne,fun j jl => one j jl (all j jl)⟩
  push Not at all
  obtain ⟨i,il,negative⟩ := all
  have en : (L.erase i).Nonempty := by apply card_pos.mp; rw [card_erase_of_mem il]; unfold L; omega
  refine ⟨L.erase i,erase_subset _ _,en,?_⟩
  intro j hj
  obtain ⟨ji,jl⟩ := mem_erase.mp hj
  have ij := Ne.symm ji
  have pj : 0 ≤ test j := by
    have s : 0 ≤ test i + test j := by
      simp only [test,layerSum,← sum_add_distrib,← mul_add]
      refine sum_nonneg fun Y hy => mul_nonneg (mass_pos _ nn _) ?_
      obtain ⟨ys,yc⟩ := mem_powersetCard.mp hy
      exact_mod_cast f.two_unary il jl ij ys yc
    linarith
  have v : 0 ≤ layerSum E x 2 (binary D b i j) := by
    refine coupled E x nn (unary D b i) (binary D b i j) ?_ negative
    intro Y hy e ey
    obtain ⟨ys,yc⟩ := mem_powersetCard.mp hy
    have p := f.cross il jl ij (e := e) (Z := Y.erase e)
      (by rwa [insert_erase ey]) (notMem_erase _ _) (by rw [card_erase_of_mem ey,yc])
    rwa [insert_erase ey] at p
  rw [two_restrictions _ _ _ _ il ij]
  refine add_nonneg (one j jl pj) (restrict_nn D x nn lu bu bl
    (insert_subset il (singleton_subset_iff.mpr jl)) (k := 2) (by simp [ij])
    _ (binary D b i j) ?_ v)
  intro Y
  simp [binary,insert_comm]

lemma add_pairs (S : Finset α) (v : α → ℤ)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 ≤ v i + v j)
    (not_one : ∀ i, S ≠ {i}) : 0 ≤ ∑ i ∈ S, v i := by
  by_cases all : ∀ i ∈ S, 0 ≤ v i
  · exact sum_nonneg all
  push Not at all
  obtain ⟨i,hi,neg⟩ := all
  have ne : (S.erase i).Nonempty := by
    by_contra! e
    have r := insert_erase hi
    rw [e] at r
    exact not_one i r.symm
  obtain ⟨j,hj⟩ := ne
  have p := h i hi j (mem_erase.mp hj).2 (Ne.symm (mem_erase.mp hj).1)
  have q : 0 ≤ ∑ k ∈ (S.erase i).erase j, v k := by
    refine sum_nonneg fun k hk => ?_
    have t := mem_erase.mp (mem_erase.mp hk).2
    have := h i hi k t.2 t.1.symm
    omega
  rw [← add_sum_erase _ _ hi,← add_sum_erase _ _ hj]
  omega

lemma Frame.total (f : Frame D U) {M : Finset α} (ms : M ⊆ leaves D U b)
    (T : Finset α) (tc : T.card = 5) :
    (∑ j ∈ M, if b ∈ T ∧ T ∩ M = {j} then value D T j else 0) ≤
    gain D T (fun j => if j ∈ M then 1 else 0) := by
  have eq : gain D T (fun j => if j ∈ M then 1 else 0) =
      ∑ i ∈ T ∩ M, value D T i := by
    simp only [gain,value,apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero,ite_mul,
      one_mul,zero_mul,← sum_filter]
    rw [filter_mem_eq_inter]
  rw [eq]
  by_cases bt : b ∈ T
  · by_cases s : ∃ i, T ∩ M = {i}
    · obtain ⟨i,h⟩ := s
      have im := (mem_inter.mp (h.symm ▸ mem_singleton_self i)).2
      simp [bt,h,im]
    push Not at s
    simp only [s,and_false,if_false,sum_const_zero]
    exact add_pairs _ _ (fun i hi j hj ne => f.siblings (ms (mem_inter.mp hi).2)
      (ms (mem_inter.mp hj).2) ne T tc bt (mem_inter.mp hi).1 (mem_inter.mp hj).1) s
  simp only [bt,false_and,if_false,sum_const_zero]
  refine sum_nonneg fun i hi => ?_
  have e : (D.filter (· ⊆ T)).filter (i ∈ ·) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro X hx
    obtain ⟨m,ix⟩ := mem_filter.mp hx
    exact bt ((mem_filter.mp m).2 (leaf_imp (ms (mem_inter.mp hi).2) _ (mem_filter.mp m).1 ix))
  simp [value,score,e]

lemma Frame.fork (f : Frame D U) (x : α → ℝ) (nn : ∀ i, 0 ≤ x i)
    (many : 2 ≤ (leaves D U b).card) :
    ∃ w : α → ℕ, (∃ i ∈ U, 0 < w i) ∧
      0 ≤ ∑ T ∈ U.powersetCard 5, mass U x T * (gain D T w : ℝ) := by
  obtain ⟨M,ms,⟨j,jm⟩,ok⟩ := f.pick x nn many
  refine ⟨fun i => if i ∈ M then 1 else 0,
    ⟨j,(leaf_mem.mp (ms jm)).1,by simp [jm]⟩,?_⟩
  have h := sum_nonneg ok
  simp only [restricted,sum_filter] at h
  rw [sum_comm] at h
  refine h.trans (sum_le_sum fun T ht => ?_)
  have p := mul_le_mul_of_nonneg_left (Int.cast_le (R := ℝ) |>.mpr
    (f.total ms T (mem_powersetCard.mp ht).2)) (mass_pos U nn T)
  simpa only [Int.cast_sum,apply_ite Int.cast,Int.cast_zero,mul_sum,mul_ite,mul_zero] using p

end ForestFive

namespace ForestFive
open Finset OMA.FiveTransport
open scoped Classical
variable {α : Type} [DecidableEq α]
variable {D : Finset (Finset α)} {U X Y Z : Finset α} {i j b e : α}

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387245 (via LTS Wiki)
-- Credit: @Aranduil. Checker and rearrangement with general coefficient vector.
/- A cell of a certificate prices the intersection inequality with the indicated
two masks. Repeating the same mask prices its upper bound one. -/
abbrev Charge := ℕ × ℕ × ℕ
abbrev Certificate := ℕ × List Charge

def delta (p : Charge) (s : ℕ) : ℤ :=
  (if s = p.2.1 then (p.1 : ℤ) else 0) +
  (if s = p.2.2 then (p.1 : ℤ) else 0) -
  (if s = (p.2.1 &&& p.2.2) then (p.1 : ℤ) else 0)

def changeBy (ps : List Charge) (s : ℕ) : ℤ :=
  (ps.map (fun p => delta p s)).sum

def budget (ps : List Charge) : ℤ := (ps.map (fun p => (p.1 : ℤ))).sum

def validPrices (ps : List Charge) : Bool :=
  ps.all (fun p => decide (p.2.1 < 32 ∧ p.2.2 < 32))

lemma priced (v : ℕ → ℤ)
    (meet : ∀ s t : ℕ, v s + v t ≤ 1 + v (s &&& t))
    (ps : List Charge) (h : validPrices ps = true) :
    (∑ s ∈ range 32, changeBy ps s * v s) ≤ budget ps := by
  induction ps with
  | nil => simp [changeBy,budget]
  | cons p ps ih =>
    simp [validPrices] at h
    have old := ih (by simpa [validPrices] using h.2)
    have z : (∑ s ∈ range 32, delta p s * v s) ≤ (p.1 : ℤ) := by
      have ha := h.1.1
      have hb := h.1.2
      have hc : p.2.1 &&& p.2.2 < 32 := lt_of_le_of_lt Nat.and_le_left ha
      simp only [delta,add_mul,sub_mul,sum_sub_distrib,sum_add_distrib,ite_mul,zero_mul,
        sum_ite_eq',mem_range,ha,hb,hc,if_true]
      have hmul := mul_le_mul_of_nonneg_left (meet p.2.1 p.2.2) (Int.natCast_nonneg p.1)
      simpa only [mul_add,mul_one,sub_le_iff_le_add] using hmul
    simpa only [changeBy,budget,List.map_cons,List.sum_cons,add_mul,sum_add_distrib]
      using add_le_add z old

def residual (c : ℕ → ℤ) (p : Certificate) (s : ℕ) : ℤ :=
  (p.1 : ℤ) * c s + changeBy p.2 s

def contribution (yes : ℕ → Bool) (c : ℕ → ℤ) (p : Certificate) (s : ℕ) : ℤ :=
  if yes s then residual c p s else 0

def checkLocal (yes no : ℕ → Bool) (c : ℕ → ℤ) (p : Certificate) : Bool :=
  decide (0 < p.1) && validPrices p.2 &&
  (List.range 32).all (fun s => decide (0 ≤ residual c p s) || yes s || no s) &&
  decide (budget p.2 ≤ ((List.range 32).map (contribution yes c p)).sum)

lemma certified (yes no : ℕ → Bool) (c : ℕ → ℤ) (p : Certificate)
    (hc : checkLocal yes no c p = true)
    (v : ℕ → ℤ) (pos : ∀ s, 0 ≤ v s)
    (meet : ∀ s t : ℕ, v s + v t ≤ 1 + v (s &&& t))
    (hyes : ∀ s, yes s = true → v s = 1)
    (hno : ∀ s, no s = true → v s = 0) :
    0 ≤ ∑ s ∈ range 32, c s * v s := by
  simp only [checkLocal,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,Bool.or_eq_true] at hc
  obtain ⟨⟨⟨hp,hvalid⟩,hcases⟩,hcost⟩ := hc
  have hbase : budget p.2 ≤ ∑ s ∈ range 32, contribution yes c p s := by
    rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
    exact hcost
  have htotal : budget p.2 ≤ ∑ s ∈ range 32, residual c p s * v s := by
    apply hbase.trans
    refine sum_le_sum fun s hs => ?_
    unfold contribution
    by_cases h : yes s = true
    · simp [h,hyes s h]
    rw [if_neg h]
    rcases hcases s (mem_range.mp hs) with (hn|hy)|hn
    · exact mul_nonneg hn (pos s)
    · contradiction
    · simp [hno s hn]
  simp only [residual,add_mul,mul_assoc,sum_add_distrib,← mul_sum] at htotal
  have hpriced := priced v meet p.2 hvalid
  have hscale : 0 < (p.1 : ℤ) := by exact_mod_cast hp
  apply nonneg_of_mul_nonneg_right _ hscale
  omega
def mask (s : ℕ) : Finset (Fin 5) := univ.filter (fun i => s.testBit i.val)
lemma mask_meet (s t : ℕ) : mask (s &&& t) = mask s ∩ mask t := by
  ext i
  simp [mask,Nat.testBit_and]

def hit (D : Finset (Finset α)) (f : Fin 5 ↪ α) (s : ℕ) : ℤ :=
  if (mask s).map f ∈ D then 1 else 0

lemma hit_meet {D : Finset (Finset α)}
    (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D) (f : Fin 5 ↪ α) (s t : ℕ) :
    hit D f s + hit D f t ≤ 1 + hit D f (s &&& t) := by
  simp only [hit,mask_meet,map_inter]
  split_ifs with a b c <;> first | omega | exact (c (meet _ a _ b)).elim

lemma zero_mask : mask 0 = ∅ := by decide +kernel

def cost (w : Fin 5 → ℕ) (z : ℤ) (s : ℕ) : ℤ :=
  (∑ i : Fin 5, (w i : ℤ) * (if i ∈ mask s then -1 else 1)) -
    if s = 0 then z else 0

lemma applyBounds (D : Finset (Finset α)) (bot : ∅ ∈ D)
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (T : Finset α) (sub : ∀ X ∈ D, X ⊆ T)
    (f : Fin 5 ↪ α) (hf : univ.map f = T)
    (weights : α → ℕ) (w : Fin 5 → ℕ) (z : ℤ) (we : ∀ i, weights (f i) = w i)
    (yes no : ℕ → Bool) (p : Certificate)
    (hc : checkLocal yes no (cost w z) p = true)
    (hy : ∀ s, yes s = true → (mask s).map f ∈ D)
    (hn : ∀ s, no s = true → (mask s).map f ∉ D) :
    z ≤ ∑ i ∈ T, (weights i : ℤ) * score D i := by
  let L := (univ : Finset (Finset (Fin 5))).filter fun X => X.map f ∈ D
  have lm (X : Finset (Fin 5)) : X ∈ L ↔ X.map f ∈ D := by simp [L]
  have es : L.map (mapEmbedding f).toEmbedding = D := by
    ext A
    constructor
    · intro h
      obtain ⟨X,hX,rfl⟩ := mem_map.mp h
      exact (lm _).mp hX
    · intro hD
      have hT := sub _ hD
      rw [← hf] at hT
      obtain ⟨X,_,rfl⟩ := subset_map_iff.mp hT
      exact mem_map.mpr ⟨X,(lm _).mpr hD,rfl⟩
  have bij : ∀ s ∈ range 32, ∀ t ∈ range 32, mask s = mask t → s = t := by decide +kernel
  have total : (range 32).image mask = (univ : Finset (Finset (Fin 5))) := by decide +kernel
  let g (X : Finset (Fin 5)) :=
    ∑ i : Fin 5, (w i : ℤ) * (if i ∈ X then -1 else 1)
  have st : (∑ s ∈ range 32, g (mask s) * hit D f s) =
      ∑ i ∈ T, (weights i : ℤ) * score D i := by
    calc
      _ = ∑ s ∈ range 32, if (mask s).map f ∈ D then g (mask s) else 0 := by
        simp only [hit,mul_ite,mul_zero,mul_one]
      _ = ∑ X : Finset (Fin 5), if X.map f ∈ D then g X else 0 := by
        rw [← total,sum_image (fun s hs t ht he => bij s hs t ht he)]
      _ = ∑ X ∈ L, g X := by rw [← sum_filter]
      _ = _ := by
        unfold g
        rw [sum_comm,← es,← hf,sum_map]
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_sum,we]
        exact congrArg (fun z : ℤ => (w i : ℤ) * z)
          ((score_map f L i).trans (score_as_sum L i)).symm
  have first : hit D f 0 = 1 := by simp [hit,zero_mask,bot]
  have nn (s) : 0 ≤ hit D f s := by unfold hit; split <;> omega
  have r := certified _ _ _ _ hc _ nn (hit_meet closed f)
    (fun s h => if_pos (hy s h)) (fun s h => if_neg (hn s h))
  simp only [cost,sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq',mem_range,
    show 0 < 32 by decide,if_true,first,mul_one] at r
  change 0 ≤ (∑ s ∈ range 32, g (mask s) * hit D f s) - z at r
  rwa [st,sub_nonneg] at r

end ForestFive

namespace ForestFive
open Finset

def floorScore (u : Bool) (k : ℕ) : ℤ :=
  if u then (if k = 0 then -3 else if k = 3 then 0 else 2)
  else (if k = 0 then 0 else if k = 3 then -4 else 2)

lemma floor_le (u : Bool) (k : ℕ) : floorScore u k ≤ 2 := by
  unfold floorScore
  split_ifs <;> decide

def leafWeight (u : Bool) : ℕ := if u then 9 else 8

/- The first two positions are the center and its leaf. For the other three,
   zero means unused, one means an ordinary singleton, and two means that
   the pair with the center is present as well. -/
def reqOne (r : Fin 5 → Fin 3) (s : ℕ) : Bool :=
  decide (s = 0 ∨ mask s = {0} ∨ mask s = {0,1} ∨
    (∃ i : Fin 5, 2 ≤ i ∧ r i ≠ 0 ∧ mask s = {i}) ∨
    (∃ i : Fin 5, 2 ≤ i ∧ r i = 2 ∧ mask s = {0,i}))

def banOne (r : Fin 5 → Fin 3) (s : ℕ) : Bool :=
  decide (1 ∈ mask s ∧ 0 ∉ mask s ∨
    (∃ i : Fin 5, 2 ≤ i ∧ r i = 0 ∧ i ∈ mask s) ∨
    (∃ i : Fin 5, 2 ≤ i ∧ r i = 1 ∧ mask s = {0,i}))

def oneWeight (r : Fin 5 → Fin 3) (u : Bool) (i : Fin 5) : ℕ :=
  if i = 1 then leafWeight u else if r i = 0 then 0 else 6

def oneTarget (r : Fin 5 → Fin 3) (u : Bool) : ℤ :=
  if ∀ i, r i ≠ 0 then floorScore u (univ.filter fun i => r i = 2).card else 2

def pricesOne (a b c : Fin 3) (u : Bool) : Certificate :=
  match a.val,b.val,c.val,u with
  | 0,0,0,false => (1,[])
  | 0,0,0,true => (1,[])
  | 0,0,1,false => (1,[(20, 19, 19)])
  | 0,0,1,true => (1,[(21, 19, 19)])
  | 0,0,2,false => (1,[(20, 19, 19)])
  | 0,0,2,true => (1,[(21, 19, 19)])
  | 0,1,0,false => (1,[(20, 11, 11)])
  | 0,1,0,true => (1,[(21, 11, 11)])
  | 0,1,1,false => (1,[(10, 19, 25), (14, 11, 11), (4, 19, 19), (26, 27, 27)])
  | 0,1,1,true => (1,[(9, 19, 25), (15, 11, 11), (6, 19, 19), (27, 27, 27)])
  | 0,1,2,false => (1,[(10, 11, 25), (4, 11, 11), (14, 19, 19), (26, 27, 27)])
  | 0,1,2,true => (1,[(9, 11, 25), (6, 11, 11), (15, 19, 19), (27, 27, 27)])
  | 0,2,0,false => (1,[(20, 11, 11)])
  | 0,2,0,true => (1,[(21, 11, 11)])
  | 0,2,1,false => (1,[(10, 19, 25), (14, 11, 11), (4, 19, 19), (26, 27, 27)])
  | 0,2,1,true => (1,[(9, 19, 25), (15, 11, 11), (6, 19, 19), (27, 27, 27)])
  | 0,2,2,false => (1,[(14, 11, 11), (14, 19, 19), (10, 25, 25), (26, 27, 27)])
  | 0,2,2,true => (1,[(15, 11, 11), (15, 19, 19), (9, 25, 25), (27, 27, 27)])
  | 1,0,0,false => (1,[(20, 7, 7)])
  | 1,0,0,true => (1,[(21, 7, 7)])
  | 1,0,1,false => (1,[(10, 19, 21), (14, 7, 7), (4, 19, 19), (26, 23, 23)])
  | 1,0,1,true => (1,[(9, 19, 21), (15, 7, 7), (6, 19, 19), (27, 23, 23)])
  | 1,0,2,false => (1,[(10, 7, 21), (4, 7, 7), (14, 19, 19), (26, 23, 23)])
  | 1,0,2,true => (1,[(9, 7, 21), (6, 7, 7), (15, 19, 19), (27, 23, 23)])
  | 1,1,0,false => (1,[(10, 11, 13), (14, 7, 7), (4, 11, 11), (26, 15, 15)])
  | 1,1,0,true => (1,[(9, 11, 13), (15, 7, 7), (6, 11, 11), (27, 15, 15)])
  | 1,1,1,false => (1,[(4, 7, 13), (4, 7, 21), (8, 11, 29), (4, 15, 25), (4, 15, 28), (8, 19, 29), (12, 15, 15), (20, 23, 23), (20, 27, 27), (32, 31, 31)])
  | 1,1,1,true => (1,[(3, 7, 13), (3, 7, 21), (3, 7, 29), (3, 11, 25), (6, 11, 29), (3, 15, 28), (6, 19, 29), (18, 15, 15), (3, 19, 19), (21, 23, 23), (21, 27, 27), (33, 31, 31)])
  | 1,1,2,false => (1,[(8, 7, 29), (8, 11, 29), (4, 13, 27), (4, 15, 21), (4, 15, 25), (4, 27, 28), (12, 15, 15), (8, 19, 19), (20, 23, 23), (12, 27, 27), (32, 31, 31)])
  | 1,1,2,true => (1,[(9, 7, 29), (6, 11, 29), (3, 13, 27), (3, 15, 21), (3, 15, 25), (3, 27, 28), (3, 11, 11), (15, 15, 15), (9, 19, 19), (21, 23, 23), (15, 27, 27), (33, 31, 31)])
  | 1,2,0,false => (1,[(10, 7, 13), (4, 7, 7), (14, 11, 11), (26, 15, 15)])
  | 1,2,0,true => (1,[(9, 7, 13), (6, 7, 7), (15, 11, 11), (27, 15, 15)])
  | 1,2,1,false => (1,[(4, 7, 13), (4, 7, 29), (4, 19, 21), (4, 19, 25), (12, 23, 25), (4, 27, 28), (12, 27, 29), (8, 11, 11), (20, 15, 15), (8, 23, 23), (4, 27, 27), (32, 31, 31)])
  | 1,2,1,true => (1,[(3, 7, 13), (6, 7, 29), (3, 19, 21), (3, 19, 25), (9, 19, 29), (6, 23, 27), (3, 27, 28), (9, 11, 11), (21, 15, 15), (15, 23, 23), (12, 27, 27), (33, 31, 31)])
  | 1,2,2,false => (1,[(16, 7, 29), (4, 13, 23), (4, 15, 21), (8, 15, 23), (4, 23, 28), (8, 11, 11), (8, 15, 15), (8, 19, 19), (4, 23, 23), (4, 25, 25), (20, 27, 27), (32, 31, 31)])
  | 1,2,2,true => (1,[(15, 7, 29), (3, 13, 23), (3, 15, 21), (6, 15, 23), (3, 23, 28), (9, 11, 11), (12, 15, 15), (9, 19, 19), (9, 23, 23), (3, 25, 25), (21, 27, 27), (33, 31, 31)])
  | 2,0,0,false => (1,[(20, 7, 7)])
  | 2,0,0,true => (1,[(21, 7, 7)])
  | 2,0,1,false => (1,[(10, 19, 21), (14, 7, 7), (4, 19, 19), (26, 23, 23)])
  | 2,0,1,true => (1,[(9, 19, 21), (15, 7, 7), (6, 19, 19), (27, 23, 23)])
  | 2,0,2,false => (1,[(14, 7, 7), (14, 19, 19), (10, 21, 21), (26, 23, 23)])
  | 2,0,2,true => (1,[(15, 7, 7), (15, 19, 19), (9, 21, 21), (27, 23, 23)])
  | 2,1,0,false => (1,[(10, 11, 13), (14, 7, 7), (4, 11, 11), (26, 15, 15)])
  | 2,1,0,true => (1,[(9, 11, 13), (15, 7, 7), (6, 11, 11), (27, 15, 15)])
  | 2,1,1,false => (1,[(4, 11, 13), (4, 11, 29), (4, 19, 21), (4, 19, 25), (12, 23, 25), (4, 27, 28), (12, 27, 29), (8, 7, 7), (20, 15, 15), (8, 23, 23), (4, 27, 27), (32, 31, 31)])
  | 2,1,1,true => (1,[(3, 11, 13), (6, 11, 29), (3, 19, 21), (3, 19, 25), (9, 19, 29), (6, 23, 27), (3, 27, 28), (9, 7, 7), (21, 15, 15), (15, 23, 23), (12, 27, 27), (33, 31, 31)])
  | 2,1,2,false => (1,[(8, 11, 29), (4, 13, 27), (12, 15, 25), (4, 23, 28), (8, 27, 29), (8, 7, 7), (8, 15, 15), (8, 19, 19), (4, 21, 21), (16, 23, 23), (8, 27, 27), (32, 31, 31)])
  | 2,1,2,true => (1,[(9, 11, 29), (3, 13, 27), (9, 15, 25), (3, 23, 28), (6, 27, 29), (9, 7, 7), (12, 15, 15), (9, 19, 19), (3, 21, 21), (18, 23, 23), (12, 27, 27), (33, 31, 31)])
  | 2,2,0,false => (1,[(14, 7, 7), (14, 11, 11), (10, 13, 13), (26, 15, 15)])
  | 2,2,0,true => (1,[(15, 7, 7), (15, 11, 11), (9, 13, 13), (27, 15, 15)])
  | 2,2,1,false => (1,[(4, 19, 21), (4, 19, 29), (16, 23, 25), (4, 23, 28), (12, 27, 29), (8, 7, 7), (8, 11, 11), (4, 13, 13), (20, 15, 15), (8, 27, 27), (32, 31, 31)])
  | 2,2,1,true => (1,[(3, 19, 21), (6, 19, 29), (12, 23, 25), (3, 23, 28), (9, 27, 29), (9, 7, 7), (9, 11, 11), (3, 13, 13), (21, 15, 15), (6, 23, 23), (12, 27, 27), (33, 31, 31)])
  | 2,2,2,false => (1,[(4, 27, 28), (8, 7, 7), (8, 11, 11), (4, 13, 13), (20, 15, 15), (8, 19, 19), (4, 21, 21), (20, 23, 23), (4, 25, 25), (16, 27, 27), (16, 29, 29), (32, 31, 31)])
  | 2,2,2,true => (1,[(3, 27, 28), (9, 7, 7), (9, 11, 11), (3, 13, 13), (21, 15, 15), (9, 19, 19), (3, 21, 21), (21, 23, 23), (3, 25, 25), (18, 27, 27), (15, 29, 29), (33, 31, 31)])
  | _,_,_,_ => (1,[])

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checkedOne : ∀ a b c : Fin 3, ∀ u : Bool,
    let r : Fin 5 → Fin 3 := ![1,1,a,b,c]
    checkLocal (reqOne r) (banOne r) (cost (oneWeight r u) (oneTarget r u))
      (pricesOne a b c u) = true := by decide +kernel

/-- Two active pairs occupy the first four positions. -/
def reqTwo (t : Bool) (s : ℕ) : Bool :=
  decide (s = 0 ∨ mask s = {0} ∨ mask s = {0,1} ∨ mask s = {2} ∨
    mask s = {2,3} ∨ (t = true ∧ mask s = {4}))

def banTwo (t : Bool) (s : ℕ) : Bool :=
  decide (1 ∈ mask s ∧ 0 ∉ mask s ∨ 3 ∈ mask s ∧ 2 ∉ mask s ∨
    (t = false ∧ 4 ∈ mask s))

def twoWeight (u v t : Bool) : Fin 5 → ℕ :=
  ![6,leafWeight u,6,leafWeight v,if t then 6 else 0]

def pricesTwo (u v t : Bool) : Certificate :=
  match u,v,t with
  | false,false,false => (1,[(12, 7, 13), (8, 5, 5), (28, 15, 15)])
  | false,false,true => (1,[(6, 7, 13), (4, 15, 21), (6, 19, 29), (6, 23, 28), (2, 23, 29), (18, 15, 15), (10, 23, 23), (10, 29, 29), (34, 31, 31)])
  | false,true,false => (1,[(5, 7, 13), (6, 7, 7), (8, 13, 13), (29, 15, 15)])
  | false,true,true => (1,[(5, 7, 13), (2, 13, 23), (4, 15, 21), (5, 19, 29), (7, 23, 28), (3, 23, 29), (19, 15, 15), (5, 23, 23), (11, 29, 29), (35, 31, 31)])
  | true,false,false => (1,[(5, 7, 13), (8, 7, 7), (6, 13, 13), (29, 15, 15)])
  | true,false,true => (1,[(5, 7, 13), (2, 7, 29), (4, 15, 21), (7, 19, 29), (5, 23, 28), (3, 23, 29), (19, 15, 15), (11, 23, 23), (5, 29, 29), (35, 31, 31)])
  | true,true,false => (1,[(12, 7, 13), (6, 5, 5), (30, 15, 15)])
  | true,true,true => (1,[(6, 7, 13), (6, 15, 21), (6, 19, 29), (6, 23, 28), (6, 23, 29), (18, 15, 15), (6, 23, 23), (6, 29, 29), (36, 31, 31)])

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checkedTwo : ∀ u v t : Bool, checkLocal (reqTwo t) (banTwo t)
    (cost (twoWeight u v t) 4) (pricesTwo u v t) = true := by decide +kernel

end ForestFive

namespace ForestFive
open Finset OMA.FiveTransport
open scoped Classical
variable {α : Type} [DecidableEq α]
variable {D : Finset (Finset α)} {U X Y Z : Finset α} {i j b e : α}

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387245 (via LTS Wiki)
-- Credit: @Aranduil. Apply the exchange with one point removed, for a
-- layer containing the second endpoint of the pair and k marked points.
def layer (U L : Finset α) (b : α) (k : ℕ) :=
  (U.powersetCard 4).filter (fun T => b ∈ T ∧ (T ∩ L).card = k)

def volume (U L : Finset α) (b : α) (x : α → ℝ) (k : ℕ) :=
  ∑ T ∈ layer U L b k, mass U x T

lemma layer_mem {U L T : Finset α} {b : α} {k : ℕ} : T ∈ layer U L b k ↔
    (T ⊆ U ∧ T.card = 4) ∧ b ∈ T ∧ (T ∩ L).card = k := by
  simp only [layer,mem_filter,mem_powersetCard]

def choices (L : Finset α) (b : α) (p : Finset α × Finset α) : Finset (α × α) :=
  ((p.1 ∩ L) \ p.2) ×ˢ ((p.2 \ insert b L) \ p.1)

def moves (U L : Finset α) (b : α) (i j : ℕ) :=
  ((layer U L b (i+1)) ×ˢ (layer U L b j)).sigma (choices L b)

abbrev Move (α : Type) := Σ _ : Finset α × Finset α, α × α

def turn (p : Move α) : Move α :=
  ⟨(insert p.2.1 (p.1.2.erase p.2.2), insert p.2.2 (p.1.1.erase p.2.1)),p.2⟩

lemma swap_layer {U L T : Finset α} {b a z : α} {k : ℕ}
    (ht : T ∈ layer U L b k) (at' : a ∈ T) (an : a ≠ b) (zu : z ∈ U) (zt : z ∉ T) :
    insert z (T.erase a) ∈ layer U L b
      (k - (if a ∈ L then 1 else 0) + (if z ∈ L then 1 else 0)) := by
  obtain ⟨⟨sub,sz⟩,bt,hk⟩ := layer_mem.mp ht
  have zo : z ∉ T.erase a := fun h => zt (mem_erase.mp h).2
  refine layer_mem.mpr ⟨⟨insert_subset zu ((erase_subset _ _).trans sub),?_⟩,
    mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm an,bt⟩),?_⟩
  · rw [card_insert_of_notMem zo,card_erase_of_mem at',sz]
  have e : T.erase a ∩ L = (T ∩ L).erase a := by ext; simp
  have h : (T.erase a ∩ L).card = k - (if a ∈ L then 1 else 0) := by
    rw [e]
    split
    · rw [card_erase_of_mem (mem_inter.mpr ⟨at',by assumption⟩),hk]
    · rw [erase_eq_of_notMem (by simp [*]),hk,Nat.sub_zero]
  by_cases hz : z ∈ L
  · have eq : insert z (T.erase a) ∩ L = insert z (T.erase a ∩ L) := by
      ext t
      by_cases tz : t = z
      · subst t; simp [hz]
      · simp [tz,and_assoc]
    rw [eq,card_insert_of_notMem (by simp [zt]),h,if_pos hz]
  · have eq : insert z (T.erase a) ∩ L = T.erase a ∩ L := by
      ext t
      by_cases tz : t = z
      · subst t; simp [hz]
      · simp [tz,and_assoc]
    rw [eq,h,if_neg hz,add_zero]

lemma move_turn {U L : Finset α} {b : α} (hb : b ∉ L) {i j : ℕ}
    {p : Move α} (hp : p ∈ moves U L b i j) :
    turn p ∈ moves U L b j i ∧ turn (turn p) = p := by
  rcases p with ⟨⟨T,S⟩,a,z⟩
  simp only [moves,mem_sigma,mem_product,choices,mem_sdiff,mem_inter,mem_insert,
    not_or] at hp
  obtain ⟨⟨ht,hs⟩,⟨⟨ha,al⟩,ao⟩,⟨hz,zn,zl⟩,zo⟩ := hp
  have an : a ≠ b := by rintro rfl; contradiction
  have ne : a ≠ z := by rintro rfl; contradiction
  constructor
  · have v := swap_layer ht ha an ((layer_mem.mp hs).1.1 hz) zo
    have w := swap_layer hs hz zn ((layer_mem.mp ht).1.1 ha) ao
    simp only [if_pos al,if_neg zl, Nat.add_sub_cancel, add_zero, Nat.sub_zero] at v w
    simp only [moves,mem_sigma,mem_product,turn,choices,mem_sdiff,mem_inter,mem_insert,not_or]
    exact ⟨⟨w,v⟩,⟨⟨Or.inl True.intro,al⟩,by simp [ne]⟩,⟨Or.inl True.intro,zn,zl⟩,by simp [Ne.symm ne]⟩
  · simp [turn,erase_insert (show z ∉ T.erase a by simp [zo]),
      erase_insert (show a ∉ S.erase z by simp [ao]),insert_erase ha,insert_erase hz]

lemma mass_exchange {U T : Finset α} (x : α → ℝ) {a z : α}
    (at' : a ∈ T) (au : a ∈ U) (zu : z ∈ U) (zo : z ∉ T) :
    mass U x T = x z * ∏ i ∈ (U \ T).erase z, x i ∧
    mass U x (insert z (T.erase a)) = x a * ∏ i ∈ (U \ T).erase z, x i := by
  have eq : U \ insert z (T.erase a) = insert a ((U \ T).erase z) := by
    ext t
    by_cases h : t = a
    · subst t
      have ne : a ≠ z := by rintro rfl; contradiction
      simp [au,ne]
    · simp [h,and_left_comm]
  unfold mass
  rw [eq,prod_insert (by simp [at']),mul_prod_erase _ _ (mem_sdiff.mpr ⟨zu,zo⟩)]
  exact ⟨rfl,rfl⟩
lemma total_moves {U L : Finset α} {b : α} (hb : b ∉ L) (x : α → ℝ) (i j : ℕ) :
    (∑ p ∈ moves U L b i j, mass U x p.1.1 * mass U x p.1.2) =
      ∑ p ∈ moves U L b j i, mass U x p.1.1 * mass U x p.1.2 := by
  apply sum_bij' (fun p _ => turn p) (fun p _ => turn p)
    (fun p h => (move_turn hb h).1) (fun p h => (move_turn hb h).1)
    (fun p h => (move_turn hb h).2) (fun p h => (move_turn hb h).2)
  rintro ⟨⟨T,S⟩,a,z⟩ hp
  simp only [moves,mem_sigma,mem_product,choices,mem_sdiff,mem_inter] at hp
  obtain ⟨⟨ht,hs⟩,⟨⟨ha,_⟩,ao⟩,⟨hz,_⟩,zo⟩ := hp
  have au := (layer_mem.mp ht).1.1 ha
  have zu := (layer_mem.mp hs).1.1 hz
  obtain ⟨h1,h2⟩ := mass_exchange x ha au zu zo
  obtain ⟨h3,h4⟩ := mass_exchange x hz zu au ao
  simp only [turn,h1,h2,h3,h4]
  ring

lemma number_choices {U L T S : Finset α} {b : α} (hb : b ∉ L) {i j : ℕ}
    (ht : T ∈ layer U L b i) (hs : S ∈ layer U L b j) :
    (i-j)*(i-j) ≤ (choices L b (T,S)).card ∧ (choices L b (T,S)).card ≤ i*(3-j) := by
  obtain ⟨⟨_,tc⟩,bt,tl⟩ := layer_mem.mp ht
  obtain ⟨⟨_,sc⟩,bs,sl⟩ := layer_mem.mp hs
  have sz (W : Finset α) (w : W.card = 4) (bw : b ∈ W) :
      (W \ insert b L).card + 1 + (W ∩ L).card = 4 := by
    have e : W ∩ insert b L = insert b (W ∩ L) := by
      ext t
      by_cases tb : t = b
      · subst t; simp [bw]
      · simp [tb]
    have z := card_sdiff_add_card_inter W (insert b L)
    rw [e,card_insert_of_notMem (by simp [hb])] at z
    omega
  have s := sz S sc bs
  have t := sz T tc bt
  simp only [choices,card_product]
  constructor
  · apply Nat.mul_le_mul
    · have h := card_sdiff_add_card_inter (T ∩ L) S
      have l : ((T ∩ L) ∩ S).card ≤ (S ∩ L).card :=
        card_le_card (fun _ hx => mem_inter.mpr ⟨(mem_inter.mp hx).2,(mem_inter.mp (mem_inter.mp hx).1).2⟩)
      omega
    · have h := card_sdiff_add_card_inter (S \ insert b L) T
      have l : ((S \ insert b L) ∩ T).card ≤ (T \ insert b L).card :=
        card_le_card (fun _ hx => mem_sdiff.mpr ⟨(mem_inter.mp hx).2,(mem_sdiff.mp (mem_inter.mp hx).1).2⟩)
      omega
  · exact Nat.mul_le_mul ((card_le_card sdiff_subset).trans_eq tl)
      ((card_le_card sdiff_subset).trans_eq (show (S \ insert b L).card = 3-j by omega))
lemma log_concave (U L : Finset α) (b : α) (hb : b ∉ L)
    (x : α → ℝ) (hx : ∀ i, 0 ≤ x i) :
    9 * (volume U L b x 3 * volume U L b x 0) ≤
      (volume U L b x 1 * volume U L b x 2) := by
  let w (p : Finset α × Finset α) := mass U x p.1 * mass U x p.2
  have hw (p : Finset α × Finset α) : 0 ≤ w p := mul_nonneg (mass_pos U hx _) (mass_pos U hx _)
  have both (i j : ℕ) :
      (((i+1-j)*(i+1-j) : ℕ) : ℝ) * (volume U L b x (i+1) * volume U L b x j) ≤
        (∑ p ∈ moves U L b i j, mass U x p.1.1 * mass U x p.1.2) ∧
      (∑ p ∈ moves U L b i j, mass U x p.1.1 * mass U x p.1.2) ≤
        (((i+1)*(3-j) : ℕ) : ℝ) * (volume U L b x (i+1) * volume U L b x j) := by
    have eq : volume U L b x (i+1) * volume U L b x j =
        ∑ p ∈ (layer U L b (i+1)) ×ˢ (layer U L b j), w p := by
      rw [sum_product]
      simp only [volume,w,sum_mul,mul_sum]
      rw [sum_comm]
    rw [eq,moves,sum_sigma,mul_sum,mul_sum]
    constructor
    · refine sum_le_sum fun p hp => ?_
      obtain ⟨ht,hs⟩ := mem_product.mp hp
      dsimp only
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (number_choices hb ht hs).1) (hw p)
    · refine sum_le_sum fun p hp => ?_
      obtain ⟨ht,hs⟩ := mem_product.mp hp
      dsimp only
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (number_choices hb ht hs).2) (hw p)
  have h := (both 2 0).1.trans ((total_moves hb x 2 0).le.trans (both 0 2).2)
  norm_num at h
  exact h

lemma one_test (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : 9*(d*a) ≤ b*c) :
    0 ≤ 2*b + 2*c - 4*d ∨ 0 ≤ -3*a + 2*b + 2*c := by
  by_contra! e
  have u : b < 2*d := by linarith
  have v : c < 2*a := by linarith
  have dp : 0 < d := by linarith
  have r := (mul_le_mul_of_nonneg_right u.le hc).trans_lt (mul_lt_mul_of_pos_left v (by positivity))
  nlinarith [mul_nonneg hd ha]

def budgetSum (V : ℕ → ℝ) (u : Bool) :=
  (floorScore u 0 : ℝ) * V 0 + (floorScore u 1 : ℝ) * V 1 +
  (floorScore u 2 : ℝ) * V 2 + (floorScore u 3 : ℝ) * V 3

lemma choose_test (U L : Finset α) (b : α) (hb : b ∉ L)
    (x : α → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ u, 0 ≤ budgetSum (volume U L b x) u := by
  let V := volume U L b x
  have pos (i) : 0 ≤ V i := sum_nonneg fun T _ => mass_pos U hx T
  rcases one_test _ _ _ _ (pos 0) (pos 1) (pos 2) (pos 3)
      (log_concave U L b hb x hx) with h|h
  · refine ⟨false,?_⟩
    change 0 ≤ budgetSum V false
    norm_num [budgetSum,floorScore]
    linarith
  · refine ⟨true,?_⟩
    change 0 ≤ budgetSum V true
    norm_num [budgetSum,floorScore]
    linarith

lemma partition_mass (U L : Finset α) (b : α) (hb : b ∉ L) (x : α → ℝ) (u : Bool) :
    budgetSum (volume U L b x) u =
      ∑ T ∈ U.powersetCard 4, mass U x T *
        ((if b ∈ T then floorScore u (T ∩ L).card else 0 : ℤ) : ℝ) := by
  simp only [budgetSum,volume,layer,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun T ht => ?_
  by_cases bt : b ∈ T
  · have sub : T ∩ L ⊆ T.erase b := by
      intro i hi
      obtain ⟨it,il⟩ := mem_inter.mp hi
      exact mem_erase.mpr ⟨fun h => hb (h ▸ il),it⟩
    have cap := card_le_card sub
    rw [card_erase_of_mem bt,(mem_powersetCard.mp ht).2] at cap
    have opt : (T ∩ L).card = 0 ∨ (T ∩ L).card = 1 ∨ (T ∩ L).card = 2 ∨
        (T ∩ L).card = 3 := by omega
    rcases opt with e|e|e|e <;> simp [bt,e,mul_comm]
  · simp [bt]

def adjacent (D : Finset (Finset α)) (U : Finset α) (b a : α) :=
  U.filter fun i => i ≠ b ∧ i ≠ a ∧ {b,i} ∈ D

def due (D : Finset (Finset α)) (U : Finset α) (b a : α) (u : Bool) (T : Finset α) :=
  if b ∈ T ∧ a ∈ T then floorScore u (T ∩ adjacent D U b a).card else 0

lemma due_bound (D : Finset (Finset α)) (U : Finset α) (b a : α) (u : Bool) (T : Finset α) :
    due D U b a u T ≤ 2 := by
  unfold due
  split
  · exact floor_le _ _
  · decide

lemma due_global (D : Finset (Finset α)) (U : Finset α) (b a : α) (bu : b ∈ U) (ab : a ≠ b)
    (x : α → ℝ) (nn : ∀ i, 0 ≤ x i) :
    ∃ u : Bool, 0 ≤ ∑ T ∈ U.powersetCard 5, mass U x T * (due D U b a u T : ℝ) := by
  let L := adjacent D U b a
  have na : a ∉ L := fun h => (mem_filter.mp h).2.2.1 rfl
  have nb : b ∉ L := fun h => (mem_filter.mp h).2.1 rfl
  obtain ⟨u,h⟩ := choose_test (U.erase b) L a na x nn
  rw [partition_mass _ _ _ na] at h
  refine ⟨u,h.trans_eq ?_⟩
  let S := (U.powersetCard 5).filter (b ∈ ·)
  have filter_eq : (∑ T ∈ U.powersetCard 5, mass U x T * (due D U b a u T : ℝ)) =
      ∑ T ∈ S, mass U x T * (due D U b a u T : ℝ) := by
    symm
    exact sum_subset (filter_subset _ _) fun t ht hno => by
      have bt : b ∉ t := fun k => hno (mem_filter.mpr ⟨ht,k⟩)
      simp [due,bt]
  rw [filter_eq]
  have no (T) (ht : T ∈ (U.erase b).powersetCard 4) : b ∉ T :=
    fun h => (mem_erase.mp ((mem_powersetCard.mp ht).1 h)).1 rfl
  refine sum_bij' (fun T _ => insert b T) (fun T _ => T.erase b) ?_ ?_ ?_ ?_ ?_
  · intro T ht
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset bu (sub.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem (no _ ht),sz]⟩,mem_insert_self _ _⟩
  · intro T ht
    obtain ⟨sub,bt⟩ := mem_filter.mp ht
    obtain ⟨tu,sz⟩ := mem_powersetCard.mp sub
    exact mem_powersetCard.mpr ⟨fun z hz => mem_erase.mpr
      ⟨(mem_erase.mp hz).1,tu (mem_erase.mp hz).2⟩,by rw [card_erase_of_mem bt,sz]⟩
  · exact fun T ht => erase_insert (no _ ht)
  · exact fun T ht => insert_erase (mem_filter.mp ht).2
  intro T ht
  have eq : U.erase b \ T = U \ insert b T := by ext; simp; tauto
  have t : insert b T ∩ L = T ∩ L := by
    ext z
    simp only [mem_inter,mem_insert]
    grind
  unfold due
  change _ = _ * (↑(if b ∈ insert b T ∧ a ∈ insert b T then
    floorScore u (insert b T ∩ L).card else 0 : ℤ) : ℝ)
  simp [mass,eq,t,ab]

end ForestFive

namespace ForestFive
open Finset OMA.FiveTransport
open scoped Classical
variable {α : Type} [DecidableEq α]
variable {D : Finset (Finset α)} {U X Y Z : Finset α} {i j b e : α}

structure Matching (D : Finset (Finset α)) (U J L : Finset α) (p : α → α) : Prop where
  ju : J ⊆ U
  lj : L ⊆ J
  sep : Separates D J
  parent : ∀ i ∈ L, i ∈ leaves D U (p i)
  center : ∀ i ∈ L, p i ∈ J ∧ p i ∉ L
  unique : ∀ i ∈ L, ∀ j ∈ L, p i = p j → i = j
  atom : ∀ i ∈ J, i ∉ L → ∀ X ∈ D, i ∈ X → ∃ V ∈ D, V ⊆ X ∧ V ∩ J = {i}

lemma Frame.matching {n : ℕ} {D : Finset (Finset (Fin n))} {U : Finset (Fin n)}
    (f : Frame D U) (light : ∀ b, (leaves D U b).card ≤ 1) :
    ∃ J L p, Matching D U J L p := by
  obtain ⟨J,ju,sep,rep⟩ := representatives D U f.sub
  let L := U.filter fun i => ∃ b, i ∈ leaves D U b
  let p (i) := if h : ∃ b, i ∈ leaves D U b then h.choose else i
  have parent (i) (il : i ∈ L) : i ∈ leaves D U (p i) := by
    have e := (mem_filter.mp il).2
    rw [show p i = e.choose from dif_pos e]
    exact e.choose_spec
  have cen (i) (il : i ∈ L) : p i ∈ J ∧ p i ∉ L := by
    have bd := center_present (parent i il)
    constructor
    · by_contra h
      have e : ({p i} : Finset (Fin n)) ∩ J = ∅ ∩ J := by simp [h]
      have := sep _ bd _ f.bot e
      simp at this
    · intro k
      have e := parent _ k
      exact leaf_ne e (mem_singleton.mp (leaf_imp e _ bd (mem_singleton_self _))).symm
  have lj : L ⊆ J := by
    intro i il
    have h := parent _ il
    by_contra no
    have e : ({p i,i} : Finset (Fin n)) ∩ J = {p i} ∩ J := by
      ext z
      simp only [mem_inter,mem_insert,mem_singleton]
      grind
    have q := sep _ (f.pair h) _ (center_present h) e
    have r : i ∈ ({p i,i} : Finset (Fin n)) := by simp
    rw [q] at r
    exact leaf_ne h (mem_singleton.mp r)
  refine ⟨J,L,p,ju,lj,sep,parent,cen,?_,?_⟩
  · intro i il j jl eq
    exact card_le_one.mp (light (p j)) i (eq ▸ parent _ il) j (parent _ jl)
  · intro i ij il X xd ix
    obtain ⟨d,k⟩ := core_exists D U f.sub f.meet xd ix
    refine ⟨_,d,k,?_⟩
    ext j
    rw [mem_inter,mem_singleton]
    constructor
    · rintro ⟨hj,jj⟩
      have g := (mem_filter.mp hj).2
      by_cases ji : impliesIn D j i
      · exact rep j jj i ij ji g
      have sing := (directed_pair D U f.sub f.meet f.shape f.size (ju ij) (ju jj) g ji).1
      have ne : i ≠ j := by rintro rfl; contradiction
      exact (il (mem_filter.mpr ⟨ju ij,j,leaf_mem.mpr ⟨ju ij,ne,sing,g⟩⟩)).elim
    · rintro rfl
      exact ⟨mem_filter.mpr ⟨ju ij,fun _ _ h => h⟩,ij⟩

variable {J L A T : Finset α} {G : Finset (Finset α)} {p : α → α}

def weight (J L : Finset α) (u : α → Bool) (i : α) : ℕ :=
  if i ∈ J then if i ∈ L then leafWeight (u i) else 6 else 0

/-- The active labels A are the representatives occurring in some member of
    the five-point trace. The active arrows have both endpoints in A. -/
structure Window (D G : Finset (Finset α)) (T A L : Finset α) (p : α → α) : Prop where
  sz : T.card = 5
  sub : A ⊆ T
  supp : ∀ X ∈ G, X ⊆ A
  bot : ∅ ∈ G
  meet : ∀ X ∈ G, ∀ Y ∈ G, X ∩ Y ∈ G
  sing : ∀ i ∈ A, i ∉ L → {i} ∈ G
  active : ∀ i ∈ L, i ∈ A ↔ p i ∈ T ∧ i ∈ T
  pair : ∀ i ∈ L, i ∈ A → {p i,i} ∈ G
  force : ∀ X ∈ G, ∀ i ∈ X, i ∈ L → p i ∈ X
  full : A = T → ∀ X ⊆ T, X ∈ G ↔ X ∈ D

lemma Matching.trace (m : Matching D U J L p) (f : Frame D U)
    (T : Finset α) (sz : T.card = 5) (u : α → Bool) :
    ∃ G A, Window D G T A L p ∧
      (∑ i ∈ T, (weight A L u i : ℤ) * score G i) ≤ gain D T (weight J L u) := by
  let E := D.filter (· ⊆ T)
  let G := E.image fun X => X ∩ J
  let A := J.filter fun i => ∃ X ∈ E, i ∈ X
  have ge (X) (h : X ∈ E) : X ∩ J ∈ G := mem_image_of_mem _ h
  have sub : A ⊆ T := by
    intro i hi
    obtain ⟨_,X,xe,ix⟩ := mem_filter.mp hi
    exact (mem_filter.mp xe).2 ix
  have showup (X) (h : X ∈ G) : X ⊆ A := by
    obtain ⟨V,hv,rfl⟩ := mem_image.mp h
    intro i hi
    exact mem_filter.mpr ⟨(mem_inter.mp hi).2,V,hv,(mem_inter.mp hi).1⟩
  have pair (i) (il : i ∈ L) (bt : p i ∈ T) (it : i ∈ T) : {p i,i} ∈ G := by
    have h := ge {p i,i} (mem_filter.mpr ⟨f.pair (m.parent _ il),
      insert_subset bt (singleton_subset_iff.mpr it)⟩)
    rwa [inter_eq_left.mpr (insert_subset (m.center _ il).1 (singleton_subset_iff.mpr (m.lj il)))] at h
  have active (i) (il : i ∈ L) : i ∈ A ↔ p i ∈ T ∧ i ∈ T := by
    constructor
    · intro ia
      obtain ⟨_,X,xe,ix⟩ := mem_filter.mp ia
      exact ⟨(mem_filter.mp xe).2 (leaf_imp (m.parent _ il) _ (mem_filter.mp xe).1 ix),sub ia⟩
    · exact fun h => showup _ (pair _ il h.1 h.2) (by simp)
  have gb : ∅ ∈ G := by simpa using ge ∅ (mem_filter.mpr ⟨f.bot,empty_subset _⟩)
  refine ⟨G,A,⟨sz,sub,showup,gb,?_,?_,active,?_,?_,?_⟩,?_⟩
  · intro X h Y k
    obtain ⟨V,hv,rfl⟩ := mem_image.mp h
    obtain ⟨W,hw,rfl⟩ := mem_image.mp k
    have e : V ∩ J ∩ (W ∩ J) = V ∩ W ∩ J := by ext; simp
    rw [e]
    exact ge _ (mem_filter.mpr ⟨f.meet _ (mem_filter.mp hv).1 _ (mem_filter.mp hw).1,
      inter_subset_left.trans (mem_filter.mp hv).2⟩)
  · intro i ia il
    obtain ⟨ij,X,xe,ix⟩ := mem_filter.mp ia
    obtain ⟨V,vd,vx,eq⟩ := m.atom i ij il X (mem_filter.mp xe).1 ix
    rw [← eq]
    exact ge _ (mem_filter.mpr ⟨vd,vx.trans (mem_filter.mp xe).2⟩)
  · intro i il ia
    exact pair _ il ((active _ il).mp ia).1 (sub ia)
  · intro X xg i ix il
    obtain ⟨V,ve,rfl⟩ := mem_image.mp xg
    exact mem_inter.mpr ⟨leaf_imp (m.parent _ il) _ (mem_filter.mp ve).1 (mem_inter.mp ix).1,
      (m.center _ il).1⟩
  · intro eq X xt
    have tj : T ⊆ J := eq ▸ (show A ⊆ J from filter_subset _ _)
    constructor
    · intro h
      obtain ⟨V,ve,rfl⟩ := mem_image.mp h
      rw [inter_eq_left.mpr ((mem_filter.mp ve).2.trans tj)]
      exact (mem_filter.mp ve).1
    · intro h
      have r := ge X (mem_filter.mpr ⟨h,xt⟩)
      rwa [inter_eq_left.mpr (xt.trans tj)] at r
  · refine sum_le_sum fun i _ => ?_
    change (weight A L u i : ℤ) * score G i ≤ (weight J L u i : ℤ) * score E i
    by_cases ia : i ∈ A
    · have se : Separates E J := fun X h Y k => m.sep X (mem_filter.mp h).1 Y (mem_filter.mp k).1
      have ij := (mem_filter.mp ia).1
      rw [show weight A L u i = weight J L u i by simp [weight,ia,ij],image_score E J se i ij]
    · rw [show weight A L u i = 0 by simp [weight,ia],Nat.cast_zero,zero_mul]
      by_cases ij : i ∈ J
      · have h : E.filter (i ∈ ·) = ∅ := eq_empty_iff_forall_notMem.mpr fun X h =>
          ia (mem_filter.mpr ⟨ij,X,(mem_filter.mp h).1,(mem_filter.mp h).2⟩)
        rw [score,h,card_empty,Nat.cast_zero,mul_zero,sub_zero]
        exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      · simp [weight,ij]

end ForestFive

namespace ForestFive
open Finset OMA.FiveTransport
open scoped Classical
variable {α : Type} [DecidableEq α]
variable {D : Finset (Finset α)} {U X Y Z : Finset α} {i j b e : α}

variable {J L A T : Finset α} {G : Finset (Finset α)} {p : α → α}

/-- Put the active pairs first, without imposing any order on the remaining labels. -/
lemma label {a b c d e : α} (distinct : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧
    b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e) :
    ∃ f : Fin 5 ↪ α, univ.map f = {a,b,c,d,e} ∧ f 0 = a ∧ f 1 = b ∧ f 2 = c ∧ f 3 = d := by
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := distinct
  let f : Fin 5 ↪ α := ⟨![a,b,c,d,e],by
    intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (ab h).elim | exact (ac h).elim | exact (ad h).elim | exact (ae h).elim
      | exact (bc h).elim | exact (bd h).elim | exact (be h).elim
      | exact (cd h).elim | exact (ce h).elim | exact (de h).elim
      | exact (ab h.symm).elim | exact (ac h.symm).elim | exact (ad h.symm).elim | exact (ae h.symm).elim
      | exact (bc h.symm).elim | exact (bd h.symm).elim | exact (be h.symm).elim
      | exact (cd h.symm).elim | exact (ce h.symm).elim | exact (de h.symm).elim⟩
  refine ⟨f,?_,rfl,rfl,rfl,rfl⟩
  have eq : (univ : Finset (Fin 5)) = {0,1,2,3,4} := by decide +kernel
  rw [eq,map_insert,map_insert,map_insert,map_insert,map_singleton]
  rfl

lemma first_pair {a b : α} (sz : T.card = 5) (at' : a ∈ T) (bt : b ∈ T) (ab : a ≠ b) :
    ∃ f : Fin 5 ↪ α, univ.map f = T ∧ f 0 = a ∧ f 1 = b := by
  let R := (T.erase a).erase b
  have br : b ∈ T.erase a := mem_erase.mpr ⟨ab.symm,bt⟩
  have r : R.card = 3 := by
    rw [show R = (T.erase a).erase b from rfl,card_erase_of_mem br,card_erase_of_mem at',sz]
  obtain ⟨c,d,e,cd,ce,de,eq⟩ := card_eq_three.mp r
  have ar : a ∉ R := by simp [R]
  have nbr : b ∉ R := by simp [R]
  rw [eq] at ar nbr
  simp only [mem_insert,mem_singleton,not_or] at ar nbr
  obtain ⟨f,h,ha,hb,_⟩ := label (a := a) (b := b) (c := c) (d := d) (e := e) (by grind)
  refine ⟨f,?_,ha,hb⟩
  rw [h,← eq,show R = (T.erase a).erase b from rfl,insert_erase br,insert_erase at']

lemma two_pairs {a b c d : α} (sz : T.card = 5) (at' : a ∈ T) (bt : b ∈ T)
    (ct : c ∈ T) (dt : d ∈ T)
    (ne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    ∃ f : Fin 5 ↪ α, univ.map f = T ∧ f 0 = a ∧ f 1 = b ∧ f 2 = c ∧ f 3 = d := by
  let R : Finset α := {a,b,c,d}
  have sub : R ⊆ T := insert_subset at' (insert_subset bt
    (insert_subset ct (singleton_subset_iff.mpr dt)))
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := ne
  have rc : R.card = 4 := by simp [R,ab,ac,ad,bc,bd,cd]
  have one : (T \ R).card = 1 := by rw [card_sdiff_of_subset sub,sz,rc]
  obtain ⟨e,he⟩ := card_eq_one.mp one
  have er := (mem_sdiff.mp (show e ∈ T \ R by rw [he];simp)).2
  simp only [R,mem_insert,mem_singleton,not_or] at er
  have eq : T = {a,b,c,d,e} := by
    rw [← union_sdiff_of_subset sub,he]
    ext
    simp [R]
  rw [eq]
  exact label (by grind)

omit [DecidableEq α] in
lemma label_mem {f : Fin 5 ↪ α} (hf : univ.map f = T) (k : Fin 5) : f k ∈ T := by
  rw [← hf]
  exact mem_map.mpr ⟨k,mem_univ _,rfl⟩

lemma Window.center (w : Window D G T A L p) (il : i ∈ L) (ia : i ∈ A) :
    p i ∈ A := w.supp _ (w.pair _ il ia) (mem_insert_self _ _)

lemma Window.card (w : Window D G T A L p) (m : Matching D U J L p) :
    (A ∩ L).card ≤ 2 := by
  let C := A ∩ L
  have d : Disjoint C (C.image p) := disjoint_left.mpr (by
    intro i hi h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact (m.center _ (mem_inter.mp hj).2).2 (mem_inter.mp hi).2)
  have s : C ∪ C.image p ⊆ T := by
    refine union_subset (inter_subset_left.trans w.sub) ?_
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact w.sub (w.center (mem_inter.mp hi).2 (mem_inter.mp hi).1)
  have z := card_le_card s
  rw [w.sz,card_union_of_disjoint d,card_image_of_injOn
    (show Set.InjOn p C from fun i hi j hj => m.unique i (mem_inter.mp hi).2 j (mem_inter.mp hj).2)] at z
  change C.card ≤ _
  omega

end ForestFive

namespace ForestFive
open Finset OMA.FiveTransport
open scoped Classical
variable {α : Type} [DecidableEq α]
variable {D : Finset (Finset α)} {U X Y Z : Finset α} {i j b e : α}

variable {J L A T : Finset α} {G : Finset (Finset α)} {p : α → α}

lemma Window.one (w : Window D G T A L p) (m : Matching D U J L p) (tu : T ⊆ U)
    (u : α → Bool) (alone : A ∩ L = {i}) :
    due D U (p i) i (u i) T ≤ ∑ j ∈ T, (weight A L u j : ℤ) * score G j := by
  obtain ⟨ia,il⟩ := mem_inter.mp (show i ∈ A ∩ L by rw [alone]; simp)
  have ba := w.center il ia
  have bn := (m.center _ il).2
  obtain ⟨f,ft,f0,f1⟩ := first_pair w.sz (w.sub ba) (w.sub ia) (leaf_ne (m.parent _ il)).symm
  let r (k : Fin 5) : Fin 3 :=
    if k < 2 then 1 else if f k ∈ A then if {p i,f k} ∈ G then 2 else 1 else 0
  have fmem := label_mem ft
  have r0 : r 0 = 1 := by simp [r]
  have r1 : r 1 = 1 := by simp [r]
  have uses (k : Fin 5) : r k ≠ 0 ↔ f k ∈ A := by
    by_cases small : k < 2
    · have h : k = 0 ∨ k = 1 := by omega
      rcases h with rfl|rfl
      · simp [r0,f0,ba]
      · simp [r1,f1,ia]
    · simp only [r,small,if_false]
      split_ifs <;> grind
  have pair (k : Fin 5) (lk : 2 ≤ k) : r k = 2 ↔ f k ∈ A ∧ {p i,f k} ∈ G := by
    simp only [r,if_neg (not_lt.mpr lk)]
    split_ifs <;> grind
  have ordinary (k : Fin 5) (lk : 2 ≤ k) (ak : f k ∈ A) : f k ∉ L := by
    intro h
    have mem : f k ∈ A ∩ L := mem_inter.mpr ⟨ak,h⟩
    rw [alone] at mem
    have eq := f.injective ((mem_singleton.mp mem).trans f1.symm)
    omega
  have table := checkedOne (r 2) (r 3) (r 4) (u i)
  have re : ![1,1,r 2,r 3,r 4] = r := by
    funext k
    fin_cases k
    · exact r0.symm
    · exact r1.symm
    all_goals rfl
  dsimp only at table
  rw [re] at table
  have coeff (k : Fin 5) : weight A L u (f k) = oneWeight r (u i) k := by
    by_cases h : k < 2
    · have hx : k = 0 ∨ k = 1 := by omega
      rcases hx with rfl|rfl
      · simp [weight,oneWeight,f0,r0,ba,bn]
      · simp [weight,oneWeight,f1,ia,il]
    have ne : k ≠ 1 := by omega
    by_cases mem : f k ∈ A
    · simp [weight,oneWeight,mem,ordinary k (le_of_not_gt h) mem,ne,(uses k).mpr mem]
    have z : r k = 0 := Classical.byContradiction fun t => mem ((uses k).mp t)
    simp [weight,oneWeight,mem,ne,z]
  have yes (s) (hy : reqOne r s = true) : (mask s).map f ∈ G := by
    rcases of_decide_eq_true hy with h|h|h|⟨k,lk,a,h⟩|⟨k,lk,q,h⟩
    · simpa only [h,zero_mask,map_empty] using w.bot
    · rw [h,map_singleton,f0]
      exact w.sing _ ba bn
    · rw [h,map_insert,map_singleton,f0,f1]
      exact w.pair _ il ia
    · rw [h,map_singleton]
      exact w.sing _ ((uses k).mp a) (ordinary k lk ((uses k).mp a))
    · rw [h,map_insert,map_singleton,f0]
      exact ((pair k lk).mp q).2
  have no (s) (hn : banOne r s = true) : (mask s).map f ∉ G := by
    intro g
    rcases of_decide_eq_true hn with ⟨a,b⟩|⟨k,_,z,h⟩|⟨k,lk,z,h⟩
    · have im : i ∈ (mask s).map f := mem_map.mpr ⟨1,a,f1⟩
      have bc := w.force _ g i im il
      rw [←f0,mem_map'] at bc
      exact b bc
    · exact (uses k).mpr (w.supp _ g (mem_map.mpr ⟨k,h,rfl⟩)) z
    · rw [h,map_insert,map_singleton,f0] at g
      have ak := w.supp _ g (show f k ∈ ({p i,f k} : Finset α) by simp)
      have := (pair k lk).mpr ⟨ak,g⟩
      omega
  have localBound := applyBounds G w.bot w.meet T (fun X h => (w.supp _ h).trans w.sub)
    f ft (weight A L u) _ _ coeff _ _ _ table yes no
  apply le_trans _ localBound
  unfold oneTarget
  split
  · rename_i all
    have eq : A = T := by
      refine Subset.antisymm w.sub ?_
      intro j jt
      rw [←ft] at jt
      obtain ⟨k,_,rfl⟩ := mem_map.mp jt
      exact (uses k).mp (all k)
    have count : (univ.filter fun k => r k = 2).card = (T ∩ adjacent D U (p i) i).card := by
      rw [← card_map f]
      refine congrArg Finset.card (show _ = _ from ?_)
      ext j
      constructor
      · intro h
        obtain ⟨k,hk,rfl⟩ := mem_map.mp h
        have q := (mem_filter.mp hk).2
        have lk : 2 ≤ k := by
          by_contra! e
          have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl|rfl <;> omega
        have g := ((pair k lk).mp q).2
        have kp : f k ≠ p i := fun e => (by omega : k ≠ 0) (f.injective (e.trans f0.symm))
        have ki : f k ≠ i := fun e => (by omega : k ≠ 1) (f.injective (e.trans f1.symm))
        exact mem_inter.mpr ⟨fmem k,mem_filter.mpr ⟨tu (fmem k),kp,ki,
          (w.full eq _ ((w.supp _ g).trans w.sub)).mp g⟩⟩
      · intro h
        obtain ⟨jt,n⟩ := mem_inter.mp h
        obtain ⟨_,jp,ji,gd⟩ := mem_filter.mp n
        rw [←ft] at jt
        obtain ⟨k,_,rfl⟩ := mem_map.mp jt
        have lk : 2 ≤ k := by
          have x : k ≠ 0 := by rintro rfl; contradiction
          have y : k ≠ 1 := by rintro rfl; contradiction
          omega
        have g := (w.full eq _ (insert_subset (w.sub ba) (singleton_subset_iff.mpr (fmem k)))).mpr gd
        have q := (pair k lk).mpr ⟨eq.symm ▸ fmem k,g⟩
        exact mem_map.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,q⟩,rfl⟩
    rw [count,due,if_pos ⟨w.sub ba,w.sub ia⟩]
  · exact due_bound _ _ _ _ _ _

end ForestFive

namespace ForestFive
open Finset OMA.FiveTransport
open scoped Classical
variable {α : Type} [DecidableEq α]
variable {D : Finset (Finset α)} {U X Y Z : Finset α} {i j b e : α}

variable {J L A T : Finset α} {G : Finset (Finset α)} {p : α → α}

lemma Window.two (w : Window D G T A L p) (m : Matching D U J L p)
    (u : α → Bool) (ij : i ≠ j) (both : A ∩ L = {i,j}) :
    (4 : ℤ) ≤ ∑ k ∈ T, (weight A L u k : ℤ) * score G k := by
  obtain ⟨ia,il⟩ := mem_inter.mp (show i ∈ A ∩ L by rw [both]; simp)
  obtain ⟨ja,jl⟩ := mem_inter.mp (show j ∈ A ∩ L by rw [both]; simp)
  have ba := w.center il ia
  have da := w.center jl ja
  have bn := (m.center _ il).2
  have dn := (m.center _ jl).2
  have bd := mt (m.unique i il j jl) ij
  obtain ⟨f,ft,f0,f1,f2,f3⟩ := two_pairs w.sz (w.sub ba) (w.sub ia) (w.sub da) (w.sub ja)
    (by grind)
  let t := decide (f 4 ∈ A)
  have fa : t = true ↔ f 4 ∈ A := decide_eq_true_iff
  have fn : f 4 ∉ A ∨ f 4 ∉ L := by
    by_contra! h
    have e : f 4 ∈ A ∩ L := mem_inter.mpr h
    rw [both,mem_insert,mem_singleton] at e
    rcases e with e|e
    · exact (by decide : (4 : Fin 5) ≠ 1) (f.injective (e.trans f1.symm))
    · exact (by decide : (4 : Fin 5) ≠ 3) (f.injective (e.trans f3.symm))
  have coeff (k : Fin 5) : weight A L u (f k) = twoWeight (u i) (u j) t k := by
    fin_cases k
    · change weight A L u (f 0) = 6
      simp [weight,f0,ba,bn]
    · change weight A L u (f 1) = leafWeight (u i)
      simp [weight,f1,ia,il]
    · change weight A L u (f 2) = 6
      simp [weight,f2,da,dn]
    · change weight A L u (f 3) = leafWeight (u j)
      simp [weight,f3,ja,jl]
    · change weight A L u (f 4) = if t then 6 else 0
      by_cases h : f 4 ∈ A
      · simp [weight,h,fn.resolve_left (not_not.mpr h),fa]
      · simp [weight,h,fa]
  have yes (s) (hy : reqTwo t s = true) : (mask s).map f ∈ G := by
    rcases of_decide_eq_true hy with h|h|h|h|h|⟨tt,h⟩
    · simpa only [h,zero_mask,map_empty] using w.bot
    · rw [h,map_singleton,f0]
      exact w.sing _ ba bn
    · rw [h,map_insert,map_singleton,f0,f1]
      exact w.pair _ il ia
    · rw [h,map_singleton,f2]
      exact w.sing _ da dn
    · rw [h,map_insert,map_singleton,f2,f3]
      exact w.pair _ jl ja
    · rw [h,map_singleton]
      exact w.sing _ (fa.mp tt) (fn.resolve_left (not_not.mpr (fa.mp tt)))
  have no (s) (hn : banTwo t s = true) : (mask s).map f ∉ G := by
    intro g
    rcases of_decide_eq_true hn with ⟨a,b⟩|⟨a,b⟩|⟨off,h⟩
    · have im : i ∈ (mask s).map f := mem_map.mpr ⟨1,a,f1⟩
      have bc := w.force _ g i im il
      rw [←f0,mem_map'] at bc
      exact b bc
    · have jm : j ∈ (mask s).map f := mem_map.mpr ⟨3,a,f3⟩
      have dc := w.force _ g j jm jl
      rw [←f2,mem_map'] at dc
      exact b dc
    · have on := fa.mpr (w.supp _ g (mem_map.mpr ⟨4,h,rfl⟩))
      rw [off] at on; cases on
  exact applyBounds G w.bot w.meet T (fun X h => (w.supp _ h).trans w.sub)
    f ft (weight A L u) _ _ coeff _ _ _ (checkedTwo (u i) (u j) t) yes no

lemma Window.none (w : Window D G T A L p) (u : α → Bool) (empty : A ∩ L = ∅) :
    (0 : ℤ) ≤ ∑ k ∈ T, (weight A L u k : ℤ) * score G k := by
  have out (i) (ia : i ∈ A) : i ∉ L := fun il =>
    notMem_empty i (empty ▸ mem_inter.mpr ⟨ia,il⟩)
  have s (i) (ia : i ∈ A) := w.sing _ ia (out _ ia)
  have r : 0 ≤ ∑ k ∈ A, score G k := OMA.ZeroSinks.small_scores A G
    ((card_le_card w.sub).trans_eq w.sz) w.supp w.bot s w.meet
  have z : 0 ≤ (6 : ℤ) * ∑ k ∈ A, score G k := mul_nonneg (by decide) r
  refine z.trans_eq ?_
  rw [mul_sum]
  have e : (∑ k ∈ A, (weight A L u k : ℤ) * score G k) =
      ∑ k ∈ T, (weight A L u k : ℤ) * score G k :=
    sum_subset w.sub (fun i _ h => by simp [weight,h])
  rw [←e]
  exact sum_congr rfl fun k hk => by simp [weight,hk,out k hk]

lemma Window.cert (w : Window D G T A L p) (m : Matching D U J L p) (tu : T ⊆ U)
    (u : α → Bool) :
    (∑ i ∈ L, due D U (p i) i (u i) T) ≤
      ∑ k ∈ T, (weight A L u k : ℤ) * score G k := by
  have e : (∑ i ∈ A ∩ L, due D U (p i) i (u i) T) =
      ∑ i ∈ L, due D U (p i) i (u i) T := by
    refine sum_subset inter_subset_right fun i il h => ?_
    exact if_neg (fun z => h (mem_inter.mpr ⟨(w.active i il).mpr z,il⟩))
  rw [← e]
  have cap := w.card m
  have options : (A ∩ L).card = 0 ∨ (A ∩ L).card = 1 ∨ (A ∩ L).card = 2 := by omega
  rcases options with h|h|h
  · have r := card_eq_zero.mp h
    rw [r,sum_empty]
    exact w.none u r
  · obtain ⟨i,r⟩ := card_eq_one.mp h
    rw [r,sum_singleton]
    exact w.one m tu u r
  · obtain ⟨i,j,ne,r⟩ := card_eq_two.mp h
    rw [r,sum_insert (by simp [ne]),sum_singleton]
    exact (show _ ≤ (4 : ℤ) from (add_le_add (due_bound D U (p i) i (u i) T)
      (due_bound D U (p j) j (u j) T))).trans (w.two m u ne r)

end ForestFive

namespace ForestFive
open Finset OMA.FiveTransport
open scoped Classical
variable {α : Type} [DecidableEq α]
variable {D : Finset (Finset α)} {U X Y Z : Finset α} {i j b e : α}

variable {J L A T : Finset α} {G : Finset (Finset α)} {p : α → α}

lemma Matching.positive (m : Matching D U J L p) (f : Frame D U) : J.Nonempty := by
  obtain ⟨i,iu⟩ := card_pos.mp (lt_trans (by decide : 0 < 5) f.size)
  by_contra! empty
  have all : U ⊆ core D U i := by
    intro z zu
    refine mem_filter.mpr ⟨zu,?_⟩
    intro X xd ix
    have eq := m.sep X xd ∅ f.bot (by simp [empty])
    exact (notMem_empty i (eq ▸ ix)).elim
  exact (not_lt_of_ge ((card_le_card all).trans (f.shape i iu).1))
    (lt_trans (by decide : 3 < 5) f.size)

lemma Matching.gain (m : Matching D U J L p) (f : Frame D U)
    (x : α → ℝ) (nn : ∀ i, 0 ≤ x i) :
    ∃ w : α → ℕ, (∃ i ∈ U, 0 < w i) ∧
      0 ≤ ∑ T ∈ U.powersetCard 5, mass U x T * (gain D T w : ℝ) := by
  have choice (i : α) : ∃ t : Bool, i ∈ L →
      0 ≤ ∑ T ∈ U.powersetCard 5, mass U x T * (due D U (p i) i t T : ℝ) := by
    by_cases h : i ∈ L
    · obtain ⟨u,ok⟩ := due_global D U (p i) i (m.ju (m.center _ h).1)
        (leaf_ne (m.parent _ h)) x nn
      exact ⟨u,fun _ => ok⟩
    · exact ⟨false,fun t => (h t).elim⟩
  choose u hu using choice
  obtain ⟨j,hj⟩ := m.positive f
  refine ⟨weight J L u,⟨j,m.ju hj,?_⟩,?_⟩
  · simp only [weight,hj,if_true,leafWeight]
    split_ifs <;> decide
  have s := sum_nonneg hu
  rw [sum_comm] at s
  refine s.trans (sum_le_sum fun T ht => ?_)
  rw [← mul_sum,← Int.cast_sum]
  obtain ⟨tu,sz⟩ := mem_powersetCard.mp ht
  obtain ⟨G,A,w,z⟩ := m.trace f T sz u
  exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr ((w.cert m tu u).trans z)) (mass_pos _ nn _)

/-- The weighted coordinate inequality holds for all union-closed families
    of codimension five with m positive. No frequencies of coatoms, minimum
    member sizes or ordering hypotheses on the weights are needed. -/
theorem codimensionFive {n m : ℕ} (F : Finset (Finset (Fin n))) (x : Fin n → ℝ)
    (pos : 0 < m) (U : Finset (Fin n)) (hU : U ∈ F) (size : U.card = m + 5)
    (hsub : ∀ A ∈ F, A ⊆ U) (unions : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (nn : ∀ i, 0 ≤ x i) :
    ∃ k ∈ U,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i := by
  let D := F.image fun A => U \ A
  have sub : ∀ X ∈ D, X ⊆ U := by
    intro X hX
    obtain ⟨A,_,rfl⟩ := mem_image.mp hX
    exact sdiff_subset
  have bot : ∅ ∈ D := complement_empty hU
  have meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D := complement_closed unions
  rcases OMA.ZeroSinks.forced_support U D sub bot meet with ⟨i,iu,win⟩ | shape
  · let w (j) := if j = i then 1 else 0
    refine aggregate F hsub m size w ⟨i,iu,by simp [w]⟩ x ?_
    refine sum_nonneg fun T ht => mul_nonneg (mass_pos U nn _) ?_
    rw [← Int.cast_zero (R := ℝ),Int.cast_le]
    refine sum_nonneg fun j _ => ?_
    by_cases h : j = i
    · subst j
      exact mul_nonneg (Int.natCast_nonneg _) (win T (mem_powersetCard.mp ht).2)
    · simp [w,h]
  -- Source: https://github.com/lefttosolve2/open-math-agents/pull/387245 (via LTS Wiki)
  -- Credit: @Aranduil. Identify the implication cores in forced_support.
  have compact : compactForm D U := by
    intro i hi
    have replace (C : Finset (Fin n))
        (hc : C.card ≤ 3 ∧ (3 ≤ C.card → ∀ j ∈ C, ∀ X ∈ D, j ∈ X → i ∈ X))
        (eq : core D U i = C) : (core D U i).card ≤ 3 ∧
          (3 ≤ (core D U i).card → ∀ j ∈ core D U i, impliesIn D j i) := by
      rw [eq]
      exact hc
    apply replace _ (shape i hi)
    ext j
    simp only [core,mem_filter,impliesIn]
  have frame : Frame D U := ⟨sub,bot,meet,compact,by omega⟩
  by_cases light : ∀ b, (leaves D U b).card ≤ 1
  · obtain ⟨J,L,p,matchingCase⟩ := frame.matching light
    obtain ⟨w,hw,hg⟩ := matchingCase.gain frame x nn
    exact aggregate F hsub m size w hw x hg
  push Not at light
  obtain ⟨b,hb⟩ := light
  obtain ⟨w,hw,hg⟩ := frame.fork x nn (b := b) hb
  exact aggregate F hsub m size w hw x hg

end ForestFive

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H2_R1_H2_R2_H1_R1.H2 := by
  intro n m F x pos top unions _ nn
  obtain ⟨U,hU,size,hsub,_⟩ := top
  obtain ⟨k,_,hk⟩ := ForestFive.codimensionFive F x pos U hU size hsub unions nn
  exact ⟨k,hk⟩
