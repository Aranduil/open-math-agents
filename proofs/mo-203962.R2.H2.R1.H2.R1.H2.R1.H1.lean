import OMAReductions.R_mo_203962_R2_H2_R1_H2_R1_H2_R1
-- Credit: @KirAnRumyantsev1
-- The rank and matching toolbox includes material from our merged step mo-203962.R2.H1.

-- Effective-disjoint sharp corners: construct the reserve on both arms of an actual Young diagram.
-- Shared rank/matching toolbox also appears in our preceding sharp-rainbow H1.
-- New proof disregards fully forbidden columns/rows only during old-color detachment,
-- proving a direct rank extension even when old colors repeat in the corner.
-- A tight cut gives the lower bound on every aggregate cut; recolor old labels with disjoint prohibitions,
-- retain the first arm, and add an unused matching to preserve every smaller optimum.
-- The first-four theorem and missing-diagonal framework are from T. Y. Chow and M. G. Tiefenbruck,
-- The Latin Tableau Conjecture, arXiv:2408.04086. The Hall/min-cut implementation and
-- fixed-fourth-diagonal, residual-matching constructions below were independently formalized.

section
namespace FerrersFirst4
open Classical
def Stable {D : YoungDiagram} (S : Finset D.cells) : Prop :=
  (∀ x ∈ S,∀ y∈S, x.val.1=y.val.1 → x = y) ∧
  (∀ x ∈ S,∀ y∈S, x.val.2=y.val.2 → x = y)
set_option maxHeartbeats 1500000 in
theorem exists_gap (D : YoungDiagram) : ∃ k : ℕ, ∃ i j : ℕ, i+j = k ∧ (i,j)∉D :=
  ⟨D.rowLen 0,0,D.rowLen 0, by omega, by
    rw [YoungDiagram.mem_iff_lt_rowLen]
    exact lt_irrefl _⟩
noncomputable def mainK (D : YoungDiagram) : ℕ := Nat.find (exists_gap D)
set_option maxHeartbeats 1500000 in
theorem gap_at (D : YoungDiagram) : ∃ i j, i+j = mainK D ∧ (i,j)∉D :=
  Nat.find_spec (exists_gap D)
set_option maxHeartbeats 1500000 in
theorem below_main (D : YoungDiagram) {i j : ℕ} (h : i+j < mainK D) : (i,j)∈D := by
  by_contra hn
  exact (Nat.find_min (exists_gap D) h) ⟨i,j,rfl,hn⟩
set_option maxHeartbeats 1500000 in
theorem gap_covers {D : YoungDiagram} {i j : ℕ} (hgap : (i,j)∉D) (x : D.cells) :
    x.val.1 < i ∨ x.val.2 < j := by
  by_contra! h
  exact hgap (D.up_left_mem h.1 h.2 x.property)
set_option maxHeartbeats 1500000 in
theorem gap_stable_bound {D : YoungDiagram} {i j : ℕ}
    (hgap : (i,j)∉D) {S : Finset D.cells} (hS : Stable S) : S.card ≤ i+j := by
  let f (x : S) : Fin i ⊕ Fin j :=
    if h : x.val.val.1 < i then Sum.inl ⟨x.val.val.1,h⟩
    else Sum.inr ⟨x.val.val.2, (gap_covers hgap x.val).resolve_left h⟩
  have hf : Function.Injective f := by
    intro x y he
    dsimp only [f] at he
    split at he <;> split at he
    · injection he with he'
      apply Subtype.ext
      exact hS.1 x.val x.property y.val y.property (congrArg Fin.val he')
    · contradiction
    · contradiction
    · injection he with he'
      apply Subtype.ext
      exact hS.2 x.val x.property y.val y.property (congrArg Fin.val he')
  simpa using Fintype.card_le_of_injective f hf
set_option maxHeartbeats 1500000 in
theorem stable_bound {D : YoungDiagram} {S : Finset D.cells} (hS : Stable S) :
    S.card ≤ mainK D := by
  obtain ⟨i,j,hi,hg⟩ := gap_at D
  rw [←hi]
  exact gap_stable_bound hg hS
noncomputable def mainCell (D : YoungDiagram) (i : Fin (mainK D)) : D.cells :=
  ⟨(i.val,mainK D-1-i.val),below_main D (by have := i.isLt; omega)⟩
set_option maxHeartbeats 1500000 in
theorem mainCell_inj (D : YoungDiagram) : Function.Injective (mainCell D) := by
  intro i j h
  exact Fin.ext (congrArg (fun x : D.cells => x.val.1) h)
set_option maxHeartbeats 1500000 in
theorem main_stable (D : YoungDiagram) :
    ∃ S : Finset D.cells, Stable S ∧ S.card = mainK D := by
  classical
  let S := Finset.univ.image (mainCell D)
  refine ⟨S, ?_, ?_⟩
  · constructor <;> intro x hx y hy he
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      exact congrArg (mainCell D) (Fin.ext he)
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      have h : mainK D-1-i.val=mainK D-1-j.val := he
      have hi := i.isLt
      have hj := j.isLt
      exact congrArg (mainCell D) (Fin.ext (by omega))
  · simp [S, Finset.card_image_of_injective _ (mainCell_inj D)]

def FamilyGood {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) : Prop :=
  (∀ i, Stable (F i)) ∧ ∀ i j, i ≠ j → Disjoint (F i) (F j)
def familySize {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) : ℕ :=
  ∑ i, (F i).card
noncomputable def candidates (D : YoungDiagram) (n : ℕ) :
    Finset (Fin n → Finset D.cells) :=
  Finset.univ.filter FamilyGood
noncomputable def alpha (D : YoungDiagram) (n : ℕ) : ℕ :=
  (candidates D n).sup familySize
set_option maxHeartbeats 1500000 in
theorem empty_good (D : YoungDiagram) (n : ℕ) :
    FamilyGood (fun _ : Fin n => (∅ : Finset D.cells)) := by
  constructor
  · intro i
    simp [Stable]
  · intros; simp
set_option maxHeartbeats 1500000 in
theorem exists_alpha (D : YoungDiagram) (n : ℕ) :
    ∃ F : Fin n → Finset D.cells, FamilyGood F ∧ familySize F = alpha D n := by
  classical
  have hn : (candidates D n).Nonempty :=
    ⟨fun _ => ∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, empty_good D n⟩⟩
  obtain ⟨F,hF,he⟩ := Finset.exists_mem_eq_sup (candidates D n) hn familySize
  exact ⟨F,(Finset.mem_filter.mp hF).2,he.symm⟩
set_option maxHeartbeats 1500000 in
theorem size_le_alpha {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : FamilyGood F) : familySize F ≤ alpha D n := by
  classical
  apply Finset.le_sup
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hF⟩
set_option maxHeartbeats 1500000 in
theorem family_card_union {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells)
    (hF : FamilyGood F) (s : Finset (Fin n)) :
    (s.biUnion F).card = ∑ i ∈ s, (F i).card := by
  classical
  apply Finset.card_biUnion
  intro i hi j hj hne
  exact hF.2 i j hne
def Proper {D : YoungDiagram} (c : D.cells → ℕ) : Prop :=
  ∀ x y, x ≠ y → (x.val.1=y.val.1 ∨ x.val.2=y.val.2) → c x ≠ c y
noncomputable def colorFamily {D : YoungDiagram} (n : ℕ) (c : D.cells → ℕ) :
    Fin n → Finset D.cells :=
  fun i => Finset.univ.filter fun x => c x = i.val
set_option maxHeartbeats 1500000 in
theorem color_good {D : YoungDiagram} {c : D.cells → ℕ} (hp : Proper c) (n : ℕ) :
    FamilyGood (colorFamily n c) := by
  classical
  constructor
  · intro i
    constructor <;> intro x hx y hy he
    · have hcx := (Finset.mem_filter.mp hx).2
      have hcy := (Finset.mem_filter.mp hy).2
      by_contra hn
      exact hp x y hn (Or.inl he) (hcx.trans hcy.symm)
    · have hcx := (Finset.mem_filter.mp hx).2
      have hcy := (Finset.mem_filter.mp hy).2
      by_contra hn
      exact hp x y hn (Or.inr he) (hcx.trans hcy.symm)
  · intro i j hne
    rw [Finset.disjoint_left]
    intro x hx hy
    exact hne (Fin.ext ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2))
noncomputable def pCount {D : YoungDiagram} (c : D.cells → ℕ) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun x => c x < n).card
set_option maxHeartbeats 1500000 in
theorem colorFamily_size {D : YoungDiagram} {c : D.cells → ℕ} (hp : Proper c) (n : ℕ) :
    familySize (colorFamily n c) = pCount c n := by
  classical
  have hEq : Finset.univ.biUnion (colorFamily n c) = Finset.univ.filter (fun x => c x < n) := by
    ext x
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_filter,colorFamily]
    constructor
    · rintro ⟨i,hi⟩
      exact hi ▸ i.isLt
    · intro hx
      exact ⟨⟨c x,hx⟩,rfl⟩
  unfold pCount
  rw [← hEq, family_card_union _ (color_good hp n)]
  rfl
set_option maxHeartbeats 1500000 in
theorem color_count_le {D : YoungDiagram} {c : D.cells → ℕ} (hp : Proper c) (n : ℕ) :
    pCount c n ≤ alpha D n := by
  rw [← colorFamily_size hp n]
  exact size_le_alpha (color_good hp n)

set_option maxHeartbeats 1500000 in
theorem family_unique {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : FamilyGood F) {x : D.cells} {i j : Fin n}
    (hi : x ∈ F i) (hj : x ∈ F j) : i = j := by
  by_contra hn
  exact Finset.disjoint_left.mp (hF.2 i j hn) hi hj
noncomputable def complete {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells)
    (x : D.cells) : ℕ :=
  if h : ∃ i, x ∈ F i then (Classical.choose h).val
  else n+(Fintype.equivFin D.cells x).val
set_option maxHeartbeats 1500000 in
theorem complete_iff {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : FamilyGood F) (x : D.cells) (i : Fin n) : complete F x = i.val ↔ x ∈ F i := by
  classical
  by_cases h : ∃ j, x ∈ F j
  · rw [complete,dif_pos h]
    constructor
    · intro he
      have hh : Classical.choose h = i := Fin.ext he
      simpa only [hh] using Classical.choose_spec h
    · intro hi
      exact congrArg Fin.val (family_unique hF (Classical.choose_spec h) hi)
  · rw [complete,dif_neg h]
    constructor
    · intro he
      have hi := i.isLt
      omega
    · intro hi
      exact (h ⟨i,hi⟩).elim
set_option maxHeartbeats 1500000 in
theorem complete_proper {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : FamilyGood F) : Proper (complete F) := by
  classical
  intro x y hne hxy he
  by_cases hx : ∃ i, x ∈ F i
  · obtain ⟨i,hi⟩ := hx
    have hc := (complete_iff hF x i).2 hi
    have hj := (complete_iff hF y i).1 (he.symm.trans hc)
    rcases hxy with hr | hs
    · exact hne ((hF.1 i).1 x hi y hj hr)
    · exact hne ((hF.1 i).2 x hi y hj hs)
  · by_cases hy : ∃ i, y∈F i
    · obtain ⟨i,hi⟩ := hy
      have hc := (complete_iff hF y i).2 hi
      exact hx ⟨i,(complete_iff hF x i).1 (he.trans hc)⟩
    · rw [complete,dif_neg hx,complete,dif_neg hy] at he
      exact hne ((Fintype.equivFin D.cells).injective (Fin.ext (by omega)))
set_option maxHeartbeats 1500000 in
theorem complete_prefix {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : FamilyGood F) {k : ℕ} (hk : k ≤ n) :
    pCount (complete F) k = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (F i).card := by
  classical
  let s := Finset.univ.filter (fun i : Fin n => i.val < k)
  have he : Finset.univ.filter (fun x => complete F x < k) = s.biUnion F := by
    ext x
    simp only [s,Finset.mem_filter,Finset.mem_biUnion,Finset.mem_univ,true_and]
    constructor
    · intro hx
      let i : Fin n := ⟨complete F x,hx.trans_le hk⟩
      exact ⟨i,hx,(complete_iff hF x i).1 rfl⟩
    · rintro ⟨i,hi,hx⟩
      rwa [(complete_iff hF x i).2 hx]
  unfold pCount
  rw [he,family_card_union F hF]
set_option maxHeartbeats 1500000 in
theorem exists_color_alpha (D : YoungDiagram) (n : ℕ) :
    ∃ c : D.cells → ℕ, Proper c ∧ pCount c n = alpha D n := by
  obtain ⟨F,hF,hsize⟩ := exists_alpha D n
  exact ⟨complete F,complete_proper hF,by
    rw [complete_prefix hF (le_refl n)]
    simpa [familySize] using hsize⟩

noncomputable def forbiddenRow {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) (r : ℕ) :
    Finset ℕ :=
  Finset.univ.biUnion (fun i => ((F i).filter (fun x => x.val.1=r)).image (fun x => x.val.2))
set_option maxHeartbeats 1500000 in
theorem card_forbiddenRow {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : FamilyGood F) (r : ℕ) : (forbiddenRow F r).card ≤ n := by
  classical
  unfold forbiddenRow
  calc
    _ ≤ ∑ i : Fin n, (((F i).filter (fun x => x.val.1=r)).image (fun x => x.val.2)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin n, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.card_image_le.trans
      apply Finset.card_le_one.mpr
      intro x hx y hy
      exact (hF.1 i).1 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    _ = n := by simp
set_option maxHeartbeats 1500000 in
theorem mem_forbiddenRow {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    {x : D.cells} {i : Fin n} (hx : x ∈ F i) :
    x.val.2 ∈ forbiddenRow F x.val.1 := by
  classical
  apply Finset.mem_biUnion.mpr
  refine ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ?_⟩
  exact ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩,rfl⟩
set_option maxHeartbeats 1500000 in
theorem greedy_aux {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : FamilyGood F) (p : ℕ) (hp : p ≤ mainK D-n) :
    ∃ T : Finset D.cells, Stable T ∧ T.card = p ∧
      (∀ i, Disjoint T (F i)) ∧ ∀ x ∈ T, mainK D-n-p ≤ x.val.1 := by
  classical
  induction p with
  | zero =>
    exact ⟨∅,by simp [Stable],by simp,by simp,by simp⟩
  | succ p ih =>
    obtain ⟨T,hT,hcard,hdis,hrows⟩ := ih (by omega)
    let r := mainK D-n-(p+1)
    let ban := forbiddenRow F r ∪ T.image (fun x => x.val.2)
    have hcardT : (T.image (fun x : D.cells => x.val.2)).card ≤ p := by
      exact Finset.card_image_le.trans (le_of_eq hcard)
    have hban : ban.card ≤ n+p := by
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add (card_forbiddenRow hF r) hcardT)
    have hlt : n+p < mainK D-r := by
      dsimp [r]
      omega
    have hex : ∃ c ∈ Finset.range (mainK D-r), c ∉ ban := by
      by_contra! h
      have hh : Finset.range (mainK D-r)  ⊆  ban := h
      have hc := Finset.card_le_card hh
      simp only [Finset.card_range] at hc
      omega
    obtain ⟨c,hc,hnb⟩ := hex
    have hcd : c < mainK D-r := Finset.mem_range.mp hc
    let x : D.cells := ⟨(r,c),below_main D (by omega)⟩
    have hxF (i : Fin n) : x ∉ F i := by
      intro hx
      have hm : x.val.2 ∈ forbiddenRow F x.val.1 :=
        mem_forbiddenRow (F := F) (x := x) (i := i) hx
      change c ∈ forbiddenRow F r at hm
      apply hnb
      exact Finset.mem_union.mpr (Or.inl hm)
    have hxT : x ∉ T := by
      intro hx
      have h := hrows x hx
      change mainK D-n-p ≤ r at h
      dsimp [r] at h
      omega
    refine ⟨insert x T, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro u hu v hv he
        rcases Finset.mem_insert.mp hu with rfl | hu <;>
          rcases Finset.mem_insert.mp hv with rfl | hv
        · rfl
        · have hh := hrows v hv
          change r = v.val.1 at he
          dsimp [r] at he
          omega
        · have hh := hrows u hu
          change u.val.1 = r at he
          dsimp [r] at he
          omega
        · exact hT.1 u hu v hv he
      · intro u hu v hv he
        rcases Finset.mem_insert.mp hu with rfl | hu <;>
          rcases Finset.mem_insert.mp hv with rfl | hv
        · rfl
        · exfalso
          have he' : v.val.2 = c := he.symm
          apply hnb
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨v,hv,he'⟩))
        · exfalso
          have he' : u.val.2 = c := he
          apply hnb
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨u,hu,he'⟩))
        · exact hT.2 u hu v hv he
    · rw [Finset.card_insert_of_notMem hxT,hcard]
    · intro i
      rw [Finset.disjoint_left]
      intro u hu huf
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hxF i huf
      · exact Finset.disjoint_left.mp (hdis i) hu huf
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · change mainK D-n-(p+1) ≤ r
        exact le_rfl
      · have hh := hrows u hu
        omega
set_option maxHeartbeats 1500000 in
theorem greedy_extend {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : FamilyGood F) :
    ∃ T : Finset D.cells, Stable T ∧ T.card = mainK D-n ∧ ∀ i, Disjoint T (F i) := by
  obtain ⟨T,ht,hc,hd,_⟩ := greedy_aux hF (mainK D-n) (le_refl _)
  exact ⟨T,ht,hc,hd⟩

def appendFamily {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) (T : Finset D.cells) :
    Fin (n+1) → Finset D.cells := Fin.lastCases T F
set_option maxHeartbeats 1500000 in
theorem append_good {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells} {T : Finset D.cells}
    (hF : FamilyGood F) (hT : Stable T) (hdis : ∀ i, Disjoint T (F i)) :
    FamilyGood (appendFamily F T) := by
  constructor
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [appendFamily] using hT
    · simpa [appendFamily] using hF.1 j
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · intro h
        exact (h rfl).elim
      · intro _
        simpa [appendFamily] using hdis j
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · intro _
        simpa [appendFamily] using (hdis i).symm
      · intro h
        have hn : i ≠ j := fun e => h (congrArg Fin.castSucc e)
        simpa [appendFamily] using hF.2 i j hn
set_option maxHeartbeats 1500000 in
theorem append_size {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) (T : Finset D.cells) :
    familySize (appendFamily F T) = familySize F+T.card := by
  unfold familySize appendFamily
  rw [Fin.sum_univ_castSucc]
  simp
set_option maxHeartbeats 1500000 in
theorem alpha_greedy (D : YoungDiagram) (n : ℕ) :
    alpha D n+(mainK D-n) ≤ alpha D (n+1) := by
  obtain ⟨F,hF,hsize⟩ := exists_alpha D n
  obtain ⟨T,hT,hcard,hdis⟩ := greedy_extend hF
  have H := size_le_alpha (append_good hF hT hdis)
  rw [append_size,hsize,hcard] at H
  exact H
set_option maxHeartbeats 1500000 in
theorem alpha_zero (D : YoungDiagram) : alpha D 0 = 0 := by
  obtain ⟨F,hF,hsize⟩ := exists_alpha D 0
  rw [←hsize]
  simp [familySize]
set_option maxHeartbeats 1500000 in
theorem alpha_one (D : YoungDiagram) : alpha D 1 = mainK D := by
  apply le_antisymm
  · obtain ⟨F,hF,hsize⟩ := exists_alpha D 1
    rw [←hsize]
    simpa [familySize] using stable_bound (hF.1 0)
  · simpa [alpha_zero] using alpha_greedy D 0
set_option maxHeartbeats 1500000 in
theorem alpha_upper (D : YoungDiagram) (n : ℕ) : alpha D n ≤ n*mainK D := by
  obtain ⟨F,hF,hsize⟩ := exists_alpha D n
  rw [←hsize]
  unfold familySize
  calc
    _ ≤ ∑ _ : Fin n, mainK D := by
      exact Finset.sum_le_sum (fun i _ => stable_bound (hF.1 i))
    _ = _ := by simp
end FerrersFirst4
namespace FerrersRegular
open Finset
set_option maxHeartbeats 1500000 in
theorem regular_matching {m n : ℕ} (w : Fin m → Fin m → ℕ) (hn : 0 < n)
    (hr : ∀ i, ∑ j, w i j = n) (hc : ∀ j, ∑ i, w i j = n) :
    ∃ g : Fin m → Fin m, Function.Bijective g ∧ ∀ i, 0 < w i (g i) := by
  classical
  let R (i j : Fin m) := 0 < w i j
  letI : DecidableRel R := fun i j => Classical.propDecidable (R i j)
  have hHall (s : Finset (Fin m)) :
      s.card ≤ (Finset.univ.filter fun j => ∃ i ∈ s,R i j).card := by
    let N := Finset.univ.filter fun j => ∃ i ∈ s,R i j
    have hrowS (i : Fin m) (hi : i ∈ s) : ∑ j ∈ N,w i j = n := by
      rw [←hr i]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j hj hnj
      have hw : ¬ 0 < w i j := by
        intro h
        exact hnj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨i,hi,h⟩⟩)
      omega
    apply Nat.le_of_mul_le_mul_right (c := n) _ hn
    calc
      s.card*n = ∑ _∈s,n := by simp
      _ = ∑ i ∈ s,∑ j ∈ N,w i j := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hrowS i hi).symm
      _ = ∑ j ∈ N,∑ i ∈ s,w i j := Finset.sum_comm
      _ ≤ ∑ j ∈ N,n := by
        apply Finset.sum_le_sum
        intro j hj
        rw [←hc j]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = N.card*n := by simp
  have hH := (Fintype.all_card_le_filter_rel_iff_exists_injective R)
  obtain ⟨g,hg,hR⟩ := hH.mp (by
    intro A
    convert hHall A using 1
    congr 1
    ext b
    simp)
  exact ⟨g,⟨hg,Finite.surjective_of_injective hg⟩,hR⟩
set_option maxHeartbeats 1500000 in
theorem regular_slots {m n : ℕ} (w : Fin m → Fin m → ℕ)
    (hr : ∀ i, ∑ j, w i j = n) (hc : ∀ j, ∑ i, w i j = n) :
    ∃ f : Fin n → Fin m → Fin m, (∀ t, Function.Bijective (f t)) ∧
      ∀ i j, (Finset.univ.filter fun t => f t i = j).card = w i j := by
  classical
  induction n generalizing w with
  | zero =>
    refine ⟨fun t => t.elim0,fun t => t.elim0,?_⟩
    intro i j
    have h := Finset.single_le_sum (f := w i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [hr i] at h
    simp [Nat.eq_zero_of_le_zero h]
  | succ n ih =>
    obtain ⟨g,hg,hw⟩ := regular_matching w (Nat.succ_pos n) hr hc
    let v (i j : Fin m) := w i j - if g i = j then 1 else 0
    have he (i j : Fin m) : v i j + (if g i = j then 1 else 0) = w i j := by
      dsimp [v]
      split
      · have := hw i
        rename_i h
        rw [h] at this
        omega
      · simp
    have hrV (i : Fin m) : ∑ j,v i j = n := by
      have hsum : ∑ j, (v i j + (if g i = j then 1 else 0)) = n+1 := by
        simpa [he] using hr i
      rw [Finset.sum_add_distrib] at hsum
      have hOne : ∑ j : Fin m, (if g i = j then (1:ℕ) else 0)=1 := by
        simp [eq_comm]
      rw [hOne] at hsum
      omega
    have hcV (j : Fin m) : ∑ i,v i j = n := by
      have hsum : ∑ i,(v i j + (if g i = j then 1 else 0))=n+1 := by
        simpa [he] using hc j
      rw [Finset.sum_add_distrib] at hsum
      obtain ⟨i0,hi0⟩ := hg.2 j
      have hOne : ∑ i : Fin m, (if g i = j then (1:ℕ) else 0)=1 := by
        rw [←hi0]
        simp [hg.1.eq_iff]
      rw [hOne] at hsum
      omega
    obtain ⟨f,hf,hfreq⟩ := ih v hrV hcV
    let F : Fin (n+1) → Fin m → Fin m := Fin.cases g f
    refine ⟨F,?_,?_⟩
    · intro t
      refine Fin.cases ?_ (fun t => ?_) t
      · simpa [F] using hg
      · simpa [F] using hf t
    · intro i j
      have hsum : (∑ t : Fin (n+1), (if F t i = j then 1 else 0 : ℕ)) =
          (Finset.univ.filter fun t => F t i = j).card := by simp
      rw [←hsum,Fin.sum_univ_succ]
      have hzero : (if F 0 i = j then (1:ℕ) else 0) = (if g i=j then 1 else 0) := by rfl
      have hnext (t : Fin n) : (if F t.succ i=j then (1:ℕ) else 0) =
          (if f t i = j then 1 else 0) := by rfl
      rw [hzero]
      simp_rw [hnext]
      have hsum2 : (∑ t : Fin n, (if f t i = j then 1 else 0 : ℕ)) = v i j := by
        simpa using hfreq i j
      rw [hsum2, Nat.add_comm]
      exact he i j

set_option maxHeartbeats 1500000 in
theorem transport_pad {m : ℕ} (a b : Fin m → ℕ)
    (h : ∑ i, a i = ∑ j, b j) :
    ∃ p : Fin m → Fin m → ℕ, (∀ i, ∑ j,p i j = a i) ∧ (∀ j, ∑ i,p i j = b j) := by
  classical
  let A := Σ i : Fin m, Fin (a i)
  let B := Σ j : Fin m, Fin (b j)
  have he : Fintype.card A = Fintype.card B := by
    simpa [A,B,Fintype.card_sigma] using h
  let e : A ≃ B := Fintype.equivOfCardEq he
  let p (i j : Fin m) : ℕ := ∑ t : Fin (a i), if (e ⟨i,t⟩).1 = j then 1 else 0
  refine ⟨p,?_,?_⟩
  · intro i
    unfold p
    rw [Finset.sum_comm]
    simp
  · intro j
    unfold p
    calc
      _ = ∑ t : A, (if (e t).1=j then (1:ℕ) else 0) := by
        rw [Fintype.sum_sigma]
      _ = ∑ t : B, (if t.1 = j then (1:ℕ) else 0) := by
        apply Fintype.sum_equiv e
        intro x
        rfl
      _ = b j := by
        rw [Fintype.sum_sigma]
        calc
          _ = ∑ x : Fin m, (if x = j then b x else 0) := by
            apply Finset.sum_congr rfl
            intro x hx
            by_cases hxj : x = j <;> simp [hxj]
          _ = b j := by simp
set_option maxHeartbeats 1500000 in
theorem pad_to_regular {m n : ℕ} (w : Fin m → Fin m → ℕ)
    (hr : ∀ i, ∑ j,w i j ≤ n) (hc : ∀ j, ∑ i,w i j ≤ n) :
    ∃ W : Fin m → Fin m → ℕ, (∀ i j, w i j ≤ W i j) ∧
      (∀ i, ∑ j,W i j = n) ∧ ∀ j, ∑ i,W i j = n := by
  classical
  let a i := n - ∑ j,w i j
  let b j := n - ∑ i,w i j
  have ha (i : Fin m) : a i + ∑ j,w i j = n := Nat.sub_add_cancel (hr i)
  have hb (j : Fin m) : b j + ∑ i,w i j = n := Nat.sub_add_cancel (hc j)
  have hEq : ∑ i, a i = ∑ j, b j := by
    have H1 : (∑ i, a i) + ∑ i,∑ j,w i j = m*n := by
      rw [←Finset.sum_add_distrib]
      simp [ha]
    have H2 : (∑ j, b j) + ∑ j,∑ i,w i j = m*n := by
      rw [←Finset.sum_add_distrib]
      simp [hb]
    rw [Finset.sum_comm] at H1
    omega
  obtain ⟨p,hp,hpc⟩ := transport_pad a b hEq
  refine ⟨fun i j => w i j+p i j,fun _ _ => Nat.le_add_right _ _,?_,?_⟩
  · intro i
    rw [Finset.sum_add_distrib,hp,Nat.add_comm]
    exact ha i
  · intro j
    rw [Finset.sum_add_distrib,hpc,Nat.add_comm]
    exact hb j
set_option maxHeartbeats 1500000 in
theorem subregular_slots {m n : ℕ} (w : Fin m → Fin m → ℕ)
    (hr : ∀ i, ∑ j,w i j ≤ n) (hc : ∀ j, ∑ i,w i j ≤ n) :
    ∃ f : Fin n → Fin m → Fin m, (∀ t, Function.Bijective (f t)) ∧
      ∀ i j, w i j ≤ (Finset.univ.filter fun t => f t i = j).card := by
  obtain ⟨W,hw,hrW,hcW⟩ := pad_to_regular w hr hc
  obtain ⟨f,hf,hfreq⟩ := regular_slots W hrW hcW
  exact ⟨f,hf,fun i j => (hfreq i j).symm ▸ hw i j⟩
end FerrersRegular
namespace FerrersFirst4
open Classical
noncomputable def axisN (D : YoungDiagram) := max (D.colLen 0) (D.rowLen 0)
def rowIndex {D : YoungDiagram} (x : D.cells) : Fin (axisN D) :=
  ⟨x.val.1,(YoungDiagram.mem_iff_lt_colLen.mp x.property).trans_le
    ((D.colLen_anti 0 x.val.2 (Nat.zero_le _)).trans (le_max_left _ _))⟩
def colIndex {D : YoungDiagram} (x : D.cells) : Fin (axisN D) :=
  ⟨x.val.2,(YoungDiagram.mem_iff_lt_rowLen.mp x.property).trans_le
    ((D.rowLen_anti 0 x.val.1 (Nat.zero_le _)).trans (le_max_right _ _))⟩
set_option maxHeartbeats 1500000 in
theorem coords_inj {D : YoungDiagram} {x y : D.cells} (hr : rowIndex x=rowIndex y)
    (hc : colIndex x=colIndex y) : x = y := by
  apply Subtype.ext
  exact Prod.ext (congrArg Fin.val hr) (congrArg Fin.val hc)
def DegreeCap {D : YoungDiagram} (S : Finset D.cells) (n : ℕ) : Prop :=
  (∀ i : Fin (axisN D), (S.filter fun x=>rowIndex x = i).card ≤ n) ∧
  ∀ j : Fin (axisN D), (S.filter fun x=>colIndex x = j).card ≤ n
set_option maxHeartbeats 1500000 in
theorem family_of_degreeCap_sub {D : YoungDiagram} {S : Finset D.cells} {n : ℕ}
    (hS : DegreeCap S n) :
    ∃ F : Fin n → Finset D.cells, FamilyGood F ∧ familySize F = S.card ∧ ∀ i,F i ⊆ S := by
  classical
  let w (i j : Fin (axisN D)) :=
    (S.filter fun x => rowIndex x = i ∧ colIndex x = j).card
  have hr (i : Fin (axisN D)) : ∑ j,w i j ≤ n := by
    have H := Finset.card_eq_sum_card_fiberwise
      (f := fun x : D.cells => colIndex x) (s := S.filter fun x=>rowIndex x = i)
      (t := Finset.univ) (by simp)
    have H' : (S.filter fun x=>rowIndex x = i).card = ∑ j,w i j := by
      simpa [w,Finset.filter_filter,and_comm] using H
    exact H'.symm ▸ hS.1 i
  have hc (j : Fin (axisN D)) : ∑ i,w i j ≤ n := by
    have H := Finset.card_eq_sum_card_fiberwise
      (f := fun x : D.cells => rowIndex x) (s := S.filter fun x=>colIndex x = j)
      (t := Finset.univ) (by simp)
    have H' : (S.filter fun x=>colIndex x = j).card = ∑ i,w i j := by
      simpa [w,Finset.filter_filter,and_comm] using H
    exact H'.symm ▸ hS.2 j
  obtain ⟨f,hf,hw⟩ := FerrersRegular.subregular_slots w hr hc
  have havail (x : S) : ∃ t : Fin n, f t (rowIndex x.val) = colIndex x.val := by
    have hx : x.val ∈ S.filter (fun y=>rowIndex y=rowIndex x.val ∧ colIndex y=colIndex x.val) :=
      Finset.mem_filter.mpr ⟨x.property,rfl,rfl⟩
    have hpos : 0 < w (rowIndex x.val) (colIndex x.val) :=
      Finset.card_pos.mpr ⟨_,hx⟩
    have hh := hpos.trans_le (hw (rowIndex x.val) (colIndex x.val))
    obtain ⟨t,ht⟩ := Finset.card_pos.mp hh
    exact ⟨t,(Finset.mem_filter.mp ht).2⟩
  choose t ht using havail
  let F (i : Fin n) : Finset D.cells := S.filter fun x=>∃ h : x ∈ S, t ⟨x,h⟩ = i
  have hm (i : Fin n) {x : D.cells} (hx : x ∈ F i) :
      f i (rowIndex x)=colIndex x := by
    obtain ⟨h,hh⟩ := (Finset.mem_filter.mp hx).2
    exact hh ▸ ht ⟨x,h⟩
  have hF : FamilyGood F := by
    constructor
    · intro i
      constructor
      · intro x hx y hy he
        have hr : rowIndex x = rowIndex y := Fin.ext he
        apply coords_inj hr
        rw [←hm i hx,←hm i hy,hr]
      · intro x hx y hy he
        have hc : colIndex x = colIndex y := Fin.ext he
        apply coords_inj _ hc
        exact (hf i).1 ((hm i hx).trans (hc.trans (hm i hy).symm))
    · intro i j hne
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨h,hh⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨h',hh'⟩ := (Finset.mem_filter.mp hy).2
      exact hne (hh.symm.trans hh')
  refine ⟨F,hF,?_,?_⟩
  · have hU : Finset.univ.biUnion F = S := by
      ext x
      simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,F,Finset.mem_filter]
      constructor
      · rintro ⟨i,hx,_⟩
        exact hx
      · intro hx
        exact ⟨t ⟨x,hx⟩,hx,⟨hx,rfl⟩⟩
    unfold familySize
    rw [←family_card_union F hF Finset.univ,hU]
  · intro i
    exact Finset.filter_subset _ _
set_option maxHeartbeats 1500000 in
theorem family_of_degreeCap {D : YoungDiagram} {S : Finset D.cells} {n : ℕ}
    (hS : DegreeCap S n) :
    ∃ F : Fin n → Finset D.cells, FamilyGood F ∧ familySize F = S.card := by
  obtain ⟨F,hF,hs,_⟩ := family_of_degreeCap_sub hS
  exact ⟨F,hF,hs⟩
set_option maxHeartbeats 1500000 in
theorem degreeCap_le_alpha {D : YoungDiagram} {S : Finset D.cells} {n : ℕ} (hS : DegreeCap S n) :
    S.card ≤ alpha D n := by
  obtain ⟨F,hF,he⟩ := family_of_degreeCap hS
  rw [←he]
  exact size_le_alpha hF
end FerrersFirst4

namespace FerrersFirst4
open Classical
noncomputable def cutVal (D : YoungDiagram) (n : ℕ) (R C : Finset (Fin (axisN D))) : ℕ :=
  n*(R.card+C.card)+(Finset.univ.filter fun x : D.cells => rowIndex x ∉ R ∧ colIndex x ∉ C).card
abbrev LeftSlot (D : YoungDiagram) (n : ℕ) := (Fin (axisN D) × Fin n) ⊕ D.cells
abbrev RightSlot (D : YoungDiagram) (n d : ℕ) := ((Fin (axisN D) × Fin n) ⊕ D.cells) ⊕ Fin d
def gadgetRel {D : YoungDiagram} {n d : ℕ} : LeftSlot D n → RightSlot D n d → Prop
  | _, .inr _ => True
  | .inl r, .inl (.inr x) => r.1 = rowIndex x
  | .inr x, .inl (.inl c) => colIndex x = c.1
  | .inr x, .inl (.inr y) => x = y
  | .inl _, .inl (.inl _) => False
set_option maxHeartbeats 1500000 in
theorem gadget_arith {m n b r c l k e : ℕ}
    (hr : r ≤ m) (hb : b ≤ m*n) (hl : l ≤ r*n)
    (hcut : b ≤ n*(m-r+c)+e) :
    l+k ≤ c*n+e+k+(m*n-b) := by
  have hh : n*(m-r+c)+r*n=m*n+c*n := by
    rw [Nat.mul_add,Nat.mul_sub_left_distrib]
    have hm := Nat.mul_le_mul_left n hr
    rw [Nat.mul_comm m n,Nat.mul_comm c n,Nat.mul_comm r n]
    omega
  omega

set_option maxHeartbeats 1500000 in
theorem gadget_b_le (D : YoungDiagram) (n b : ℕ)
    (hcut : ∀ R C : Finset (Fin (axisN D)), b ≤ cutVal D n R C) :
    b ≤ axisN D*n := by
  classical
  have hh := hcut Finset.univ ∅
  simpa [cutVal,Nat.mul_comm] using hh
set_option maxHeartbeats 1500000 in
theorem gadget_hall (D : YoungDiagram) (n b : ℕ)
    (hcut : ∀ R C : Finset (Fin (axisN D)), b ≤ cutVal D n R C)
    (s : Finset (LeftSlot D n)) :
    s.card ≤ (Finset.univ.filter fun y : RightSlot D n (axisN D*n-b) =>
      ∃ x ∈ s,gadgetRel x y).card := by
  classical
  let m := axisN D
  let d := m*n-b
  let N := Finset.univ.filter fun y : RightSlot D n d => ∃ x ∈ s,gadgetRel x y
  change s.card ≤ N.card
  by_cases hs : s.Nonempty
  · obtain ⟨x0,hx0⟩ := hs
    let rs := s.toLeft.image Prod.fst
    let es := s.toRight
    let cs := es.image colIndex
    let Rcells := Finset.univ.filter fun e : D.cells => rowIndex e ∈ rs
    let U := Rcells ∪ es
    let W := cs.product (Finset.univ : Finset (Fin n))
    let ec : D.cells ↪ RightSlot D n d :=
      ⟨fun x=>Sum.inl (Sum.inr x),by intro x y h; injection h with h'; injection h'⟩
    let ew : (Fin m × Fin n) ↪ RightSlot D n d :=
      ⟨fun x=>Sum.inl (Sum.inl x),by intro x y h; injection h with h'; injection h'⟩
    let ed : Fin d ↪ RightSlot D n d :=
      ⟨fun x=>Sum.inr x,by intro x y h; injection h⟩
    let NC := U.map ec
    let NW := W.map ew
    let ND := (Finset.univ : Finset (Fin d)).map ed
    have hcN : NC ⊆ N := by
      intro y hy
      obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hy
      rcases Finset.mem_union.mp he with he | he
      · have hr := (Finset.mem_filter.mp he).2
        obtain ⟨p,hp,hrow⟩ := Finset.mem_image.mp hr
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _,⟨Sum.inl p,Finset.mem_toLeft.mp hp,hrow⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨Sum.inr e,Finset.mem_toRight.mp he,rfl⟩⟩
    have hwN : NW ⊆ N := by
      intro y hy
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hy
      have hh := (Finset.mem_product.mp hp).1
      obtain ⟨e,he,hcol⟩ := Finset.mem_image.mp hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨Sum.inr e,Finset.mem_toRight.mp he,hcol⟩⟩
    have hdN : ND ⊆ N := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨x0,hx0,trivial⟩⟩
    have hcw : Disjoint NC NW := by
      rw [Finset.disjoint_left]
      intro y hy hy'
      obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨p,hp,hEq⟩ := Finset.mem_map.mp hy'
      change (Sum.inl (Sum.inl p) : RightSlot D n d) = Sum.inl (Sum.inr e) at hEq
      have hh : (Sum.inl p : (Fin m × Fin n) ⊕ D.cells) = Sum.inr e := Sum.inl.inj hEq
      exact Sum.inl_ne_inr hh
    have hcd : Disjoint (NC ∪ NW) ND := by
      rw [Finset.disjoint_left]
      intro y hy hy'
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hy'
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨e,he,hEq⟩ := Finset.mem_map.mp hy
        change Sum.inl (Sum.inr e) = Sum.inr i at hEq
        contradiction
      · obtain ⟨p,hp,hEq⟩ := Finset.mem_map.mp hy
        change Sum.inl (Sum.inl p) = Sum.inr i at hEq
        contradiction
    have hN : U.card+cs.card*n+d ≤ N.card := by
      have hsub : (NC ∪ NW) ∪ ND ⊆ N := Finset.union_subset (Finset.union_subset hcN hwN) hdN
      have H := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hcd,Finset.card_union_of_disjoint hcw] at H
      simpa [NC,NW,ND,W] using H
    have hL : s.toLeft.card≤rs.card*n := by
      have hsub : s.toLeft ⊆ rs.product (Finset.univ : Finset (Fin n)) := by
        intro p hp
        exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p,hp,rfl⟩,Finset.mem_univ _⟩
      simpa using Finset.card_le_card hsub
    let rem := Finset.univ.filter fun x : D.cells => rowIndex x ∉ rsᶜ ∧ colIndex x ∉ cs
    have hrem : rem ⊆ Rcells\es := by
      intro e he
      have h := (Finset.mem_filter.mp he).2
      have hr : rowIndex e ∈ rs := by simpa using h.1
      have hc : e ∉ es := by
        intro hh
        exact h.2 (Finset.mem_image.mpr ⟨e,hh,rfl⟩)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩,hc⟩
    have hu : rem.card+es.card ≤ U.card := by
      rw [←Finset.card_sdiff_add_card Rcells es]
      exact Nat.add_le_add_right (Finset.card_le_card hrem) _
    have hcut' : b ≤ n*(m-rs.card+cs.card)+rem.card := by
      have hh := hcut rsᶜ cs
      unfold cutVal at hh
      rw [Finset.card_compl] at hh
      simpa [rem,m] using hh
    have hr : rs.card ≤ m := by
      simpa [m] using Finset.card_le_univ rs
    have hb : b ≤ m*n := gadget_b_le D n b hcut
    have hA := gadget_arith (k := es.card) hr hb hL hcut'
    rw [←Finset.card_toLeft_add_card_toRight]
    change s.toLeft.card+es.card ≤ N.card
    exact hA.trans (by omega)
  · have he := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [he]

set_option maxHeartbeats 1500000 in
theorem gadget_extract (D : YoungDiagram) (n b : ℕ) (hb : b ≤ axisN D*n)
    (g : LeftSlot D n → RightSlot D n (axisN D*n-b))
    (hg : Function.Injective g) (hs : ∀ a, gadgetRel a (g a)) :
    ∃ S : Finset D.cells, DegreeCap S n ∧ b ≤ S.card := by
  classical
  let m := axisN D
  let d := m*n-b
  let inc (x : D.cells) : Prop :=
    ∃ p : Fin m × Fin n, g (.inl p) = .inl (.inr x)
  let out (x : D.cells) : Prop :=
    ∃ p : Fin m × Fin n, g (.inr x) = .inl (.inl p)
  let S := Finset.univ.filter fun x => inc x ∧ out x
  have rowReal (p : Fin m × Fin n) (hd : ¬∃ i : Fin d,g (.inl p)=.inr i) :
      ∃ x : D.cells, g (.inl p)=.inl (.inr x) := by
    rcases h : g (Sum.inl p) with (q|x)|i
    · have hR := hs (.inl p)
      rw [h] at hR
      exact False.elim hR
    · exact ⟨x,rfl⟩
    · exact (hd ⟨i,h⟩).elim
  have cellSel (x : D.cells) (hi : inc x) (hd : ¬∃ i : Fin d,g (.inr x)=.inr i) :
      x ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,?_⟩
    rcases h : g (Sum.inr x) with (q|y)|i
    · exact ⟨q,h⟩
    · have hR := hs (.inr x)
      rw [h] at hR
      change x = y at hR
      subst y
      obtain ⟨p,hp⟩ := hi
      have hh := hg (hp.trans h.symm)
      contradiction
    · exact (hd ⟨i,h⟩).elim
  let realEnc : (a : LeftSlot D n) → (¬∃ i : Fin d,g a=.inr i) → D.cells ⊕ S
    | .inl p,hd => .inl (Classical.choose (rowReal p hd))
    | .inr x,hd => if hi : inc x then .inr ⟨x,cellSel x hi hd⟩ else .inl x
  let enc (a : LeftSlot D n) : Fin d ⊕ (D.cells ⊕ S) :=
    if h : ∃ i : Fin d,g a=.inr i then .inl (Classical.choose h)
    else .inr (realEnc a h)
  have heI : Function.Injective enc := by
    intro a b he
    by_cases ha : ∃ i : Fin d,g a=.inr i
    · by_cases hb' : ∃ i : Fin d,g b=.inr i
      · have hh : Classical.choose ha=Classical.choose hb' := by
          simpa [enc,ha,hb'] using he
        exact hg ((Classical.choose_spec ha).trans ((congrArg Sum.inr hh).trans (Classical.choose_spec hb').symm))
      · simp [enc,ha,hb'] at he
    · by_cases hb' : ∃ i : Fin d,g b=.inr i
      · simp [enc,ha,hb'] at he
      · have hh : realEnc a ha=realEnc b hb' := by
          simpa [enc,ha,hb'] using he
        rcases a with p|x <;> rcases b with q|y
        · change Sum.inl (Classical.choose (rowReal p ha)) =
            Sum.inl (Classical.choose (rowReal q hb')) at hh
          have hq := Sum.inl.inj hh
          exact hg ((Classical.choose_spec (rowReal p ha)).trans
            ((congrArg (fun z : D.cells => Sum.inl (Sum.inr z)) hq).trans
              (Classical.choose_spec (rowReal q hb')).symm))
        · by_cases hi : inc y
          · simp [realEnc,hi] at hh
          · have hy : Classical.choose (rowReal p ha)=y := by
              simpa [realEnc,hi] using hh
            exfalso
            exact hi ⟨p,(Classical.choose_spec (rowReal p ha)).trans
              (congrArg (fun z : D.cells => Sum.inl (Sum.inr z)) hy)⟩
        · by_cases hi : inc x
          · simp [realEnc,hi] at hh
          · have hx : x=Classical.choose (rowReal q hb') := by
              simpa [realEnc,hi] using hh
            exfalso
            exact hi ⟨q,(Classical.choose_spec (rowReal q hb')).trans
              (congrArg (fun z : D.cells => Sum.inl (Sum.inr z)) hx.symm)⟩
        · by_cases hx : inc x <;> by_cases hy : inc y
          · have H : (⟨x,cellSel x hx ha⟩ : S) = ⟨y,cellSel y hy hb'⟩ := by
              simpa [realEnc,hx,hy] using hh
            exact congrArg Sum.inr (congrArg Subtype.val H)
          · simp [realEnc,hx,hy] at hh
          · simp [realEnc,hx,hy] at hh
          · have H : x = y := by simpa [realEnc,hx,hy] using hh
            exact congrArg Sum.inr H
  have hcard := Fintype.card_le_of_injective enc heI
  have hsize : b ≤ S.card := by
    simp [LeftSlot,Fintype.card_sum,Fintype.card_prod,m,d] at hcard
    omega
  have hDegree : DegreeCap S n := by
    constructor
    · intro i
      let A := S.filter (fun x => rowIndex x = i)
      have hinc (x : A) : inc x.val := ((Finset.mem_filter.mp (Finset.mem_filter.mp x.property).1).2).1
      choose p hp using hinc
      have hpRow (x : A) : (p x).1=i := by
        have hR := hs (.inl (p x))
        rw [hp x] at hR
        change (p x).1=rowIndex x.val at hR
        exact hR.trans (Finset.mem_filter.mp x.property).2
      have hI : Function.Injective (fun x : A => (p x).2) := by
        intro x y he
        have hh : p x = p y := Prod.ext ((hpRow x).trans (hpRow y).symm) he
        apply Subtype.ext
        have hEq := (hp x).symm.trans ((congrArg (fun z => g (.inl z)) hh).trans (hp y))
        injection hEq with hEq'
        injection hEq'
      have HH := Fintype.card_le_of_injective (fun x : A => (p x).2) hI
      rw [Fintype.card_coe, Fintype.card_fin] at HH
      exact HH
    · intro j
      let A := S.filter (fun x => colIndex x = j)
      have hout (x : A) : out x.val := ((Finset.mem_filter.mp (Finset.mem_filter.mp x.property).1).2).2
      choose p hp using hout
      have hpCol (x : A) : (p x).1=j := by
        have hR := hs (.inr x.val)
        rw [hp x] at hR
        change colIndex x.val=(p x).1 at hR
        exact hR.symm.trans (Finset.mem_filter.mp x.property).2
      have hI : Function.Injective (fun x : A => (p x).2) := by
        intro x y he
        have hh : p x = p y := Prod.ext ((hpCol x).trans (hpCol y).symm) he
        apply Subtype.ext
        have hEq := hg ((hp x).trans ((congrArg (fun z => Sum.inl (Sum.inl z)) hh).trans (hp y).symm))
        injection hEq
      have HH := Fintype.card_le_of_injective (fun x : A => (p x).2) hI
      rw [Fintype.card_coe, Fintype.card_fin] at HH
      exact HH
  exact ⟨S,hDegree,hsize⟩

set_option maxHeartbeats 1500000 in
theorem stable_row_subset_bound {D : YoungDiagram} {S : Finset D.cells}
    (hS : Stable S) (R : Finset (Fin (axisN D))) :
    (S.filter fun x => rowIndex x ∈ R).card ≤ R.card := by
  classical
  let T := S.filter fun x => rowIndex x ∈ R
  have he : (T.image rowIndex).card = T.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    exact hS.1 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 (congrArg Fin.val he)
  rw [←he]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
  exact (Finset.mem_filter.mp hx).2
set_option maxHeartbeats 1500000 in
theorem stable_col_subset_bound {D : YoungDiagram} {S : Finset D.cells}
    (hS : Stable S) (C : Finset (Fin (axisN D))) :
    (S.filter fun x => colIndex x ∈ C).card ≤ C.card := by
  classical
  let T := S.filter fun x => colIndex x ∈ C
  have he : (T.image colIndex).card = T.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    exact hS.2 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 (congrArg Fin.val he)
  rw [←he]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
  exact (Finset.mem_filter.mp hx).2
set_option maxHeartbeats 1500000 in
theorem family_le_cut {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : FamilyGood F) (R C : Finset (Fin (axisN D))) :
    familySize F ≤ cutVal D n R C := by
  classical
  let Z (i : Fin n) := (F i).filter fun x=>rowIndex x ∉ R ∧ colIndex x ∉ C
  let E := Finset.univ.filter fun x : D.cells => rowIndex x ∉ R ∧ colIndex x ∉ C
  have hi (i : Fin n) : (F i).card ≤ R.card+C.card+(Z i).card := by
    let A := (F i).filter fun x=>rowIndex x ∈ R
    let B := (F i).filter fun x=>colIndex x ∈ C
    have hs : F i ⊆ (A∪B)∪Z i := by
      intro x hx
      by_cases hr : rowIndex x ∈ R
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hx,hr⟩))))
      · by_cases hc : colIndex x ∈ C
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hx,hc⟩))))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hx,hr,hc⟩))
    calc
      _ ≤ ((A∪B)∪Z i).card := Finset.card_le_card hs
      _ ≤ (A∪B).card+(Z i).card := Finset.card_union_le _ _
      _ ≤ A.card+B.card+(Z i).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add (stable_row_subset_bound (hF.1 i) R)
        (stable_col_subset_bound (hF.1 i) C)) _
  have hdis : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint Z := by
    intro i hi j hj hne
    exact (hF.2 i j hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hz : ∑ i,(Z i).card ≤ E.card := by
    rw [←Finset.card_biUnion hdis]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨i,hi,hx'⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx').2⟩
  unfold familySize cutVal
  calc
    _ ≤ ∑ i : Fin n, (R.card+C.card+(Z i).card) := Finset.sum_le_sum (fun i _ => hi i)
    _ = n*(R.card+C.card)+∑ i,(Z i).card := by
      rw [Finset.sum_add_distrib]
      simp
    _ ≤ n*(R.card+C.card)+E.card := Nat.add_le_add_left hz _
set_option maxHeartbeats 1500000 in
theorem alpha_le_cut (D : YoungDiagram) (n : ℕ) (R C : Finset (Fin (axisN D))) :
    alpha D n ≤ cutVal D n R C := by
  obtain ⟨F,hF,hsize⟩ := exists_alpha D n
  rw [←hsize]
  exact family_le_cut hF R C

set_option maxHeartbeats 1500000 in
theorem alpha_ge_of_cut (D : YoungDiagram) (n b : ℕ)
    (hcut : ∀ R C : Finset (Fin (axisN D)), b ≤ cutVal D n R C) : b ≤ alpha D n := by
  classical
  let R : LeftSlot D n → RightSlot D n (axisN D*n-b) → Prop := gadgetRel
  letI : DecidableRel R := fun x y => Classical.propDecidable (R x y)
  have H (s : Finset (LeftSlot D n)) :
      s.card ≤ (Finset.univ.filter fun y=>∃ x ∈ s,R x y).card := by
    convert gadget_hall D n b hcut s using 1
  have HH := Fintype.all_card_le_filter_rel_iff_exists_injective R
  obtain ⟨g,hg,hR⟩ := HH.mp (by
    intro s
    convert H s using 1)
  obtain ⟨S,hS,hb⟩ := gadget_extract D n b (gadget_b_le D n b hcut) g hg hR
  exact hb.trans (degreeCap_le_alpha hS)
set_option maxHeartbeats 1500000 in
theorem alpha_concave (D : YoungDiagram) (n : ℕ) :
    alpha D n + alpha D (n+2) ≤ 2*alpha D (n+1) := by
  let b := (alpha D n + alpha D (n+2)+1)/2
  have hc (R C : Finset (Fin (axisN D))) : b ≤ cutVal D (n+1) R C := by
    have H1 := alpha_le_cut D n R C
    have H2 := alpha_le_cut D (n+2) R C
    have he : cutVal D n R C+cutVal D (n+2) R C = 2*cutVal D (n+1) R C := by
      unfold cutVal
      ring
    dsimp [b]
    omega
  have h := alpha_ge_of_cut D (n+1) b hc
  dsimp [b] at h
  omega
set_option maxHeartbeats 1500000 in
theorem exists_tight_cut (D : YoungDiagram) (n : ℕ) :
    ∃ R C : Finset (Fin (axisN D)), cutVal D n R C = alpha D n := by
  by_contra! h
  have hh (R C : Finset (Fin (axisN D))) : alpha D n+1 ≤ cutVal D n R C := by
    have H := alpha_le_cut D n R C
    have ne := h R C
    omega
  have := alpha_ge_of_cut D n (alpha D n+1) hh
  omega
end FerrersFirst4
namespace FerrersFirst4
open Classical
set_option maxHeartbeats 1500000 in
theorem reindex_good {D : YoungDiagram} {m n : ℕ} {F : Fin n → Finset D.cells}
    (hF : FamilyGood F) (e : Fin m → Fin n) (he : Function.Injective e) :
    FamilyGood (F ∘ e) := by
  constructor
  · intro i
    exact hF.1 (e i)
  · intro i j hn
    exact hF.2 (e i) (e j) (he.ne hn)
set_option maxHeartbeats 1500000 in
theorem subset_sum_le_alpha {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : FamilyGood F) (s : Finset (Fin n)) :
    ∑ i ∈ s,(F i).card ≤ alpha D s.card := by
  classical
  let e : Fin s.card ≃ s := (Finset.equivFin s).symm
  let G (i : Fin s.card) := F (e i).val
  have hG : FamilyGood G := reindex_good hF (fun i => (e i).val) (Subtype.val_injective.comp e.injective)
  have heq : familySize G = ∑ i ∈ s,(F i).card := by
    unfold familySize G
    calc
      _ = ∑ i : s,(F i.val).card := by
        apply Fintype.sum_equiv e
        intro x
        rfl
      _ = _ := by
        change ∑ i ∈ s.attach, (F i.val).card = ∑ i ∈ s, (F i).card
        exact Finset.sum_attach s (fun i => (F i).card)
  rw [←heq]
  exact size_le_alpha hG
noncomputable def sortFamily {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) :
    Fin n → Finset D.cells :=
  F ∘ Tuple.sort (α := OrderDual ℕ) (fun i => OrderDual.toDual (F i).card)
set_option maxHeartbeats 1500000 in
theorem sort_good {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells} (hF : FamilyGood F) :
    FamilyGood (sortFamily F) :=
  reindex_good hF _ (Tuple.sort (α := OrderDual ℕ) (fun i => OrderDual.toDual (F i).card)).injective
set_option maxHeartbeats 1500000 in
theorem sort_size {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) :
    familySize (sortFamily F) = familySize F := by
  unfold familySize sortFamily
  apply Fintype.sum_equiv (Tuple.sort (α := OrderDual ℕ) (fun i => OrderDual.toDual (F i).card))
  intro x
  rfl
set_option maxHeartbeats 1500000 in
theorem sort_antitone {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) :
    Antitone (fun i => (sortFamily F i).card) :=
  (Tuple.monotone_sort (α := OrderDual ℕ) (fun i => OrderDual.toDual (F i).card))
set_option maxHeartbeats 1500000 in
theorem sorted_optimum (D : YoungDiagram) (n : ℕ) :
    ∃ F : Fin n → Finset D.cells, FamilyGood F ∧ familySize F = alpha D n ∧ Antitone (fun i => (F i).card) := by
  obtain ⟨F,hF,hs⟩ := exists_alpha D n
  exact ⟨sortFamily F,sort_good hF,(sort_size F).trans hs,sort_antitone F⟩
end FerrersFirst4
namespace FerrersFirst4
set_option maxHeartbeats 1500000 in
theorem numeric2 {k a b A : ℕ} (h1:a≤k)(h2:b≤a)(h3:a+b = A)
    (h4:k+(k-1)≤A) : a = k := by omega
set_option maxHeartbeats 1500000 in
theorem numeric3 {k a b c A B : ℕ} (h1:a≤k)(h2:b≤a)(h3:c≤b)
    (hs:a+b+c = B)(hpair:a+b≤A)(hlo:k+(k-1)≤A)(hhi:A≤2*k)
    (hcon:k+B≤2*A)(hgreedy:B>A+(k-2)) : a = k ∧ a+b = A := by omega
set_option maxHeartbeats 1500000 in
theorem numeric4 {k a b c d A B C : ℕ} (h1:a≤k)(h2:b≤a)(h3:c≤b)(h4:d≤c)
    (hs:a+b+c+d=C)(hpair:a+b≤A)(htriple:a+b+c≤B)
    (hlo:k+(k-1)≤A)(hhi:A≤2*k)
    (hcon1:k+B≤2*A)(hcon2:A+C≤2*B)
    (hgreedy:C>B+(k-2)) : a = k ∧ a+b = A ∧ a+b+c = B := by omega
end FerrersFirst4
namespace FerrersFirst4
open Classical
noncomputable def prefixSize {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) (k : ℕ) :=
  ∑ i : Fin n, if i.val < k then (F i).card else 0
def BestFamily {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) : Prop :=
  FamilyGood F ∧ ∀ k ≤ n,prefixSize F k = alpha D k
set_option maxHeartbeats 1500000 in
theorem prefixSize_zero {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) :
    prefixSize F 0 = 0 := by simp [prefixSize]
set_option maxHeartbeats 1500000 in
theorem prefixSize_full {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) :
    prefixSize F n = familySize F := by
  simp [prefixSize,familySize,Fin.isLt]
set_option maxHeartbeats 1500000 in
theorem prefixSize_append {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells)
    (T : Finset D.cells) {k : ℕ} (hk : k ≤ n) :
    prefixSize (appendFamily F T) k=prefixSize F k := by
  unfold prefixSize appendFamily
  rw [Fin.sum_univ_castSucc]
  simp [Nat.not_lt.mpr hk]
set_option maxHeartbeats 1500000 in
theorem bestSize {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells} (hF : BestFamily F) :
    familySize F = alpha D n := by
  rw [←prefixSize_full]
  exact hF.2 n (le_refl _)
set_option maxHeartbeats 1500000 in
theorem append_best_greedy {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : BestFamily F) (he : alpha D (n+1)=alpha D n+(mainK D-n)) :
    ∃ G : Fin (n+1) → Finset D.cells, BestFamily G := by
  obtain ⟨T,hT,hcard,hdis⟩ := greedy_extend hF.1
  refine ⟨appendFamily F T,append_good hF.1 hT hdis,?_⟩
  intro k hk
  by_cases hk' : k ≤ n
  · rw [prefixSize_append _ _ hk']
    exact hF.2 k hk'
  · have hh : k=n+1 := by omega
    subst k
    rw [prefixSize_full,append_size,bestSize hF,hcard,he]
set_option maxHeartbeats 1500000 in
theorem best_two (D : YoungDiagram) : ∃ F : Fin 2 → Finset D.cells, BestFamily F := by
  obtain ⟨F,hF,hs,ha⟩ := sorted_optimum D 2
  have H0 := stable_bound (hF.1 0)
  have H1 := ha (show (0:Fin 2)≤1 by decide)
  have Hs : (F 0).card+(F 1).card=alpha D 2 := by
    simpa [familySize,Fin.sum_univ_two] using hs
  have Hlow := alpha_greedy D 1
  rw [alpha_one] at Hlow
  have H := numeric2 H0 H1 Hs Hlow
  refine ⟨F,hF,?_⟩
  intro k hk
  have cases : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases cases with rfl|rfl|rfl
  · simp [prefixSize_zero,alpha_zero]
  · simpa [prefixSize,Fin.sum_univ_two,alpha_one] using H
  · exact (prefixSize_full F).trans hs
set_option maxHeartbeats 1500000 in
theorem best_three (D : YoungDiagram) : ∃ F : Fin 3 → Finset D.cells, BestFamily F := by
  by_cases he : alpha D 3=alpha D 2+(mainK D-2)
  · obtain ⟨F,hF⟩ := best_two D
    exact append_best_greedy hF he
  · obtain ⟨F,hF,hs,ha⟩ := sorted_optimum D 3
    have H0 := stable_bound (hF.1 0)
    have H1 := ha (show (0:Fin 3)≤1 by decide)
    have H2 := ha (show (1:Fin 3)≤2 by decide)
    have Hs : (F 0).card+(F 1).card+(F 2).card=alpha D 3 := by
      simpa [familySize,Fin.sum_univ_succ,Nat.add_assoc] using hs
    have Hpair : (F 0).card+(F 1).card≤alpha D 2 := by
      have hh := subset_sum_le_alpha hF ({0,1}:Finset (Fin 3))
      simpa using hh
    have Hlow := alpha_greedy D 1
    rw [alpha_one] at Hlow
    have Hhi := alpha_upper D 2
    have Hcon := alpha_concave D 1
    rw [alpha_one] at Hcon
    have Hg := alpha_greedy D 2
    norm_num at Hg
    have Hg' : alpha D 3>alpha D 2+(mainK D-2) := by omega
    obtain ⟨Hone,Htwo⟩ := numeric3 H0 H1 H2 Hs Hpair Hlow Hhi Hcon Hg'
    refine ⟨F,hF,?_⟩
    intro k hk
    have cases : k=0∨k=1∨k=2∨k=3 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · simp [prefixSize_zero,alpha_zero]
    · simpa [prefixSize,Fin.sum_univ_succ,alpha_one] using Hone
    · simpa [prefixSize,Fin.sum_univ_succ,Nat.add_assoc] using Htwo
    · exact (prefixSize_full F).trans hs
set_option maxHeartbeats 1500000 in
theorem best_four_easy (D : YoungDiagram) (he : alpha D 4=alpha D 3+(mainK D-3) ∨
    alpha D 4>alpha D 3+(mainK D-2)) :
    ∃ F : Fin 4 → Finset D.cells, BestFamily F := by
  rcases he with he|he
  · obtain ⟨F,hF⟩ := best_three D
    exact append_best_greedy hF he
  · obtain ⟨F,hF,hs,ha⟩ := sorted_optimum D 4
    have H0 := stable_bound (hF.1 0)
    have H1 := ha (show (0:Fin 4)≤1 by decide)
    have H2 := ha (show (1:Fin 4)≤2 by decide)
    have H3 := ha (show (2:Fin 4)≤3 by decide)
    have Hs : (F 0).card+(F 1).card+(F 2).card+(F 3).card=alpha D 4 := by
      simpa [familySize,Fin.sum_univ_succ,Nat.add_assoc] using hs
    have Hpair : (F 0).card+(F 1).card≤alpha D 2 := by
      have hh := subset_sum_le_alpha hF ({0,1}:Finset (Fin 4))
      simpa using hh
    have Htriple : (F 0).card+(F 1).card+(F 2).card≤alpha D 3 := by
      have hh := subset_sum_le_alpha hF ({0,1,2}:Finset (Fin 4))
      simpa [Nat.add_assoc] using hh
    have Hlow := alpha_greedy D 1
    rw [alpha_one] at Hlow
    have Hhi := alpha_upper D 2
    have Hcon1 := alpha_concave D 1
    rw [alpha_one] at Hcon1
    have Hcon2 := alpha_concave D 2
    obtain ⟨Hone,Htwo,Hthree⟩ := numeric4 H0 H1 H2 H3 Hs Hpair Htriple Hlow Hhi Hcon1 Hcon2 he
    refine ⟨F,hF,?_⟩
    intro k hk
    have cases : k=0∨k=1∨k=2∨k=3∨k=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · simp [prefixSize_zero,alpha_zero]
    · simpa [prefixSize,Fin.sum_univ_succ,alpha_one] using Hone
    · simpa [prefixSize,Fin.sum_univ_succ,Nat.add_assoc] using Htwo
    · simpa [prefixSize,Fin.sum_univ_succ,Nat.add_assoc] using Hthree
    · exact (prefixSize_full F).trans hs
set_option maxHeartbeats 1500000 in
theorem best_completes {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : BestFamily F) :
    ∃ c : D.cells → ℕ, Proper c ∧ ∀ other : D.cells→ℕ, Proper other →
      ∀ k ≤ n,pCount other k≤pCount c k := by
  refine ⟨complete F,complete_proper hF.1,?_⟩
  intro other ho k hk
  apply (color_count_le ho k).trans
  rw [complete_prefix hF.1 hk]
  rw [Finset.sum_filter]
  exact le_of_eq (hF.2 k hk).symm
end FerrersFirst4
namespace FerrersFirst4
open Classical
def corner (D : YoungDiagram) (r c : ℕ) : Finset D.cells :=
  Finset.univ.filter fun x => r ≤ x.val.1 ∧ c ≤ x.val.2
set_option maxHeartbeats 1500000 in
theorem alpha_le_corner (D : YoungDiagram) (n r c : ℕ) :
    alpha D n ≤ n*(r+c)+(corner D r c).card := by
  classical
  let R : Finset (Fin (axisN D)) := Finset.univ.filter fun x=>x.val<r
  let C : Finset (Fin (axisN D)) := Finset.univ.filter fun x=>x.val<c
  have hr : R.card≤r := by
    have H : (R.image Fin.val).card=R.card := Finset.card_image_of_injective _ Fin.val_injective
    rw [←H,←Finset.card_range r]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  have hc : C.card≤c := by
    have H : (C.image Fin.val).card=C.card := Finset.card_image_of_injective _ Fin.val_injective
    rw [←H,←Finset.card_range c]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  have he : (Finset.univ.filter fun x : D.cells => rowIndex x ∉ R ∧ colIndex x ∉ C)=corner D r c := by
    ext x
    simp [corner,R,C,rowIndex,colIndex,not_lt]
  have H := alpha_le_cut D n R C
  rw [cutVal,he] at H
  exact H.trans (Nat.add_le_add_right (Nat.mul_le_mul_left n (Nat.add_le_add hr hc)) _)
set_option maxHeartbeats 1500000 in
theorem fin_prefix_card (k m : ℕ) (hm : m ≤ k) :
    ((Finset.univ : Finset (Fin k)).filter fun c=>c.val < m).card=m := by
  classical
  let A := (Finset.univ : Finset (Fin k)).filter fun c=>c.val < m
  let f (c : Fin m) : A := ⟨⟨c.val,c.isLt.trans_le hm⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,c.isLt⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      exact Fin.ext (congrArg (fun x : A=>x.val.val) he)
    · intro x
      exact ⟨⟨x.val.val,(Finset.mem_filter.mp x.property).2⟩,Subtype.ext (Fin.ext rfl)⟩
  simpa only [Fintype.card_fin,Fintype.card_coe] using (Fintype.card_of_bijective hf).symm
end FerrersFirst4
namespace FerrersGeneric
open Classical
variable (E : Type*) [Fintype E] (M : ℕ) (row col : E  →  Fin M)
def DegreeCap (S : Finset E) (n : ℕ) :=
  (∀ i : Fin M,(S.filter fun x=>row x=i).card ≤ n) ∧
  ∀ j : Fin M,(S.filter fun x=>col x=j).card ≤ n
def cutVal (n : ℕ) (R C : Finset (Fin (M))) : ℕ :=
  n*(R.card+C.card)+(Finset.univ.filter fun x : E => row x ∉ R ∧ col x ∉ C).card
abbrev LeftSlot (n : ℕ) := (Fin (M) × Fin n) ⊕ E
abbrev RightSlot (n d : ℕ) := ((Fin (M) × Fin n) ⊕ E) ⊕ Fin d
def gadgetRel  {n d : ℕ} : LeftSlot E M n  →  RightSlot E M n d  →  Prop
  | _, .inr _ => True
  | .inl r, .inl (.inr x) => r.1 = row x
  | .inr x, .inl (.inl c) => col x = c.1
  | .inr x, .inl (.inr y) => x = y
  | .inl _, .inl (.inl _) => False
set_option maxHeartbeats 1500000 in
theorem gadget_arith {m n b r c l k e : ℕ}
    (hr : r ≤ m) (hb : b ≤ m*n) (hl : l ≤ r*n)
    (hcut : b ≤ n*(m-r+c)+e) :
    l+k ≤ c*n+e+k+(m*n-b) := by
  have hh : n*(m-r+c)+r*n=m*n+c*n := by
    rw [Nat.mul_add,Nat.mul_sub_left_distrib]
    have hm := Nat.mul_le_mul_left n hr
    rw [Nat.mul_comm m n,Nat.mul_comm c n,Nat.mul_comm r n]
    omega
  omega

set_option maxHeartbeats 1500000 in
theorem gadget_b_le  (n b : ℕ)
    (hcut : ∀ R C : Finset (Fin (M)), b ≤ cutVal E M row col n R C) :
    b ≤ M*n := by
  classical
  have hh := hcut Finset.univ ∅
  simpa [cutVal,Nat.mul_comm] using hh
set_option maxHeartbeats 1500000 in
theorem gadget_hall  (n b : ℕ)
    (hcut : ∀ R C : Finset (Fin (M)), b ≤ cutVal E M row col n R C)
    (s : Finset (LeftSlot E M n)) :
    s.card ≤ (Finset.univ.filter fun y : RightSlot E M n (M*n-b) =>
      ∃ x ∈ s,gadgetRel E M row col x y).card := by
  classical
  let m := M
  let d := m*n-b
  let N := Finset.univ.filter fun y : RightSlot E M n d => ∃ x ∈ s,gadgetRel E M row col x y
  change s.card ≤ N.card
  by_cases hs : s.Nonempty
  · obtain ⟨x0,hx0⟩ := hs
    let rs := s.toLeft.image Prod.fst
    let es := s.toRight
    let cs := es.image col
    let Rcells := Finset.univ.filter fun e : E => row e ∈ rs
    let U := Rcells ∪ es
    let W := cs.product (Finset.univ : Finset (Fin n))
    let ec : E ↪ RightSlot E M n d :=
      ⟨fun x=>Sum.inl (Sum.inr x),by intro x y h; injection h with h'; injection h'⟩
    let ew : (Fin m × Fin n) ↪ RightSlot E M n d :=
      ⟨fun x=>Sum.inl (Sum.inl x),by intro x y h; injection h with h'; injection h'⟩
    let ed : Fin d ↪ RightSlot E M n d :=
      ⟨fun x=>Sum.inr x,by intro x y h; injection h⟩
    let NC := U.map ec
    let NW := W.map ew
    let ND := (Finset.univ : Finset (Fin d)).map ed
    have hcN : NC ⊆ N := by
      intro y hy
      obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hy
      rcases Finset.mem_union.mp he with he | he
      · have hr := (Finset.mem_filter.mp he).2
        obtain ⟨p,hp,hrow⟩ := Finset.mem_image.mp hr
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _,⟨Sum.inl p,Finset.mem_toLeft.mp hp,hrow⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨Sum.inr e,Finset.mem_toRight.mp he,rfl⟩⟩
    have hwN : NW ⊆ N := by
      intro y hy
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hy
      have hh := (Finset.mem_product.mp hp).1
      obtain ⟨e,he,hcol⟩ := Finset.mem_image.mp hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨Sum.inr e,Finset.mem_toRight.mp he,hcol⟩⟩
    have hdN : ND ⊆ N := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨x0,hx0,trivial⟩⟩
    have hcw : Disjoint NC NW := by
      rw [Finset.disjoint_left]
      intro y hy hy'
      obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨p,hp,hEq⟩ := Finset.mem_map.mp hy'
      change (Sum.inl (Sum.inl p) : RightSlot E M n d) = Sum.inl (Sum.inr e) at hEq
      have hh : (Sum.inl p : (Fin m × Fin n) ⊕ E) = Sum.inr e := Sum.inl.inj hEq
      exact Sum.inl_ne_inr hh
    have hcd : Disjoint (NC ∪ NW) ND := by
      rw [Finset.disjoint_left]
      intro y hy hy'
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hy'
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨e,he,hEq⟩ := Finset.mem_map.mp hy
        change Sum.inl (Sum.inr e) = Sum.inr i at hEq
        contradiction
      · obtain ⟨p,hp,hEq⟩ := Finset.mem_map.mp hy
        change Sum.inl (Sum.inl p) = Sum.inr i at hEq
        contradiction
    have hN : U.card+cs.card*n+d ≤ N.card := by
      have hsub : (NC ∪ NW) ∪ ND ⊆ N := Finset.union_subset (Finset.union_subset hcN hwN) hdN
      have H := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hcd,Finset.card_union_of_disjoint hcw] at H
      simpa [NC,NW,ND,W] using H
    have hL : s.toLeft.card≤rs.card*n := by
      have hsub : s.toLeft ⊆ rs.product (Finset.univ : Finset (Fin n)) := by
        intro p hp
        exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p,hp,rfl⟩,Finset.mem_univ _⟩
      simpa using Finset.card_le_card hsub
    let rem := Finset.univ.filter fun x : E => row x ∉ rsᶜ ∧ col x ∉ cs
    have hrem : rem ⊆ Rcells\es := by
      intro e he
      have h := (Finset.mem_filter.mp he).2
      have hr : row e ∈ rs := by simpa using h.1
      have hc : e ∉ es := by
        intro hh
        exact h.2 (Finset.mem_image.mpr ⟨e,hh,rfl⟩)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩,hc⟩
    have hu : rem.card+es.card ≤ U.card := by
      rw [←Finset.card_sdiff_add_card Rcells es]
      exact Nat.add_le_add_right (Finset.card_le_card hrem) _
    have hcut' : b ≤ n*(m-rs.card+cs.card)+rem.card := by
      have hh := hcut rsᶜ cs
      unfold cutVal at hh
      rw [Finset.card_compl] at hh
      simpa [rem,m] using hh
    have hr : rs.card ≤ m := by
      simpa [m] using Finset.card_le_univ rs
    have hb : b ≤ m*n := gadget_b_le E M row col n b hcut
    have hA := gadget_arith (k := es.card) hr hb hL hcut'
    rw [←Finset.card_toLeft_add_card_toRight]
    change s.toLeft.card+es.card ≤ N.card
    exact hA.trans (by omega)
  · have he := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [he]

set_option maxHeartbeats 1500000 in
theorem gadget_extract  (n b : ℕ) (hb : b ≤ M*n)
    (g : LeftSlot E M n  →  RightSlot E M n (M*n-b))
    (hg : Function.Injective g) (hs : ∀ a, gadgetRel E M row col a (g a)) :
    ∃ S : Finset E, DegreeCap E M row col S n ∧ b ≤ S.card := by
  classical
  let m := M
  let d := m*n-b
  let inc (x : E) : Prop :=
    ∃ p : Fin m × Fin n, g (.inl p) = .inl (.inr x)
  let out (x : E) : Prop :=
    ∃ p : Fin m × Fin n, g (.inr x) = .inl (.inl p)
  let S := Finset.univ.filter fun x => inc x ∧ out x
  have rowReal (p : Fin m × Fin n) (hd : ¬∃ i : Fin d,g (.inl p)=.inr i) :
      ∃ x : E, g (.inl p)=.inl (.inr x) := by
    rcases h : g (Sum.inl p) with (q|x)|i
    · have hR := hs (.inl p)
      rw [h] at hR
      exact False.elim hR
    · exact ⟨x,rfl⟩
    · exact (hd ⟨i,h⟩).elim
  have cellSel (x : E) (hi : inc x) (hd : ¬∃ i : Fin d,g (.inr x)=.inr i) :
      x ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,?_⟩
    rcases h : g (Sum.inr x) with (q|y)|i
    · exact ⟨q,h⟩
    · have hR := hs (.inr x)
      rw [h] at hR
      change x = y at hR
      subst y
      obtain ⟨p,hp⟩ := hi
      have hh := hg (hp.trans h.symm)
      contradiction
    · exact (hd ⟨i,h⟩).elim
  let realEnc : (a : LeftSlot E M n)  →  (¬∃ i : Fin d,g a=.inr i)  →  E ⊕ S
    | .inl p,hd => .inl (Classical.choose (rowReal p hd))
    | .inr x,hd => if hi : inc x then .inr ⟨x,cellSel x hi hd⟩ else .inl x
  let enc (a : LeftSlot E M n) : Fin d ⊕ (E ⊕ S) :=
    if h : ∃ i : Fin d,g a=.inr i then .inl (Classical.choose h)
    else .inr (realEnc a h)
  have heI : Function.Injective enc := by
    intro a b he
    by_cases ha : ∃ i : Fin d,g a=.inr i
    · by_cases hb' : ∃ i : Fin d,g b=.inr i
      · have hh : Classical.choose ha=Classical.choose hb' := by
          simpa [enc,ha,hb'] using he
        exact hg ((Classical.choose_spec ha).trans ((congrArg Sum.inr hh).trans (Classical.choose_spec hb').symm))
      · simp [enc,ha,hb'] at he
    · by_cases hb' : ∃ i : Fin d,g b=.inr i
      · simp [enc,ha,hb'] at he
      · have hh : realEnc a ha=realEnc b hb' := by
          simpa [enc,ha,hb'] using he
        rcases a with p|x <;> rcases b with q|y
        · change Sum.inl (Classical.choose (rowReal p ha)) =
            Sum.inl (Classical.choose (rowReal q hb')) at hh
          have hq := Sum.inl.inj hh
          exact hg ((Classical.choose_spec (rowReal p ha)).trans
            ((congrArg (fun z : E => Sum.inl (Sum.inr z)) hq).trans
              (Classical.choose_spec (rowReal q hb')).symm))
        · by_cases hi : inc y
          · simp [realEnc,hi] at hh
          · have hy : Classical.choose (rowReal p ha)=y := by
              simpa [realEnc,hi] using hh
            exfalso
            exact hi ⟨p,(Classical.choose_spec (rowReal p ha)).trans
              (congrArg (fun z : E => Sum.inl (Sum.inr z)) hy)⟩
        · by_cases hi : inc x
          · simp [realEnc,hi] at hh
          · have hx : x=Classical.choose (rowReal q hb') := by
              simpa [realEnc,hi] using hh
            exfalso
            exact hi ⟨q,(Classical.choose_spec (rowReal q hb')).trans
              (congrArg (fun z : E => Sum.inl (Sum.inr z)) hx.symm)⟩
        · by_cases hx : inc x <;> by_cases hy : inc y
          · have H : (⟨x,cellSel x hx ha⟩ : S) = ⟨y,cellSel y hy hb'⟩ := by
              simpa [realEnc,hx,hy] using hh
            exact congrArg Sum.inr (congrArg Subtype.val H)
          · simp [realEnc,hx,hy] at hh
          · simp [realEnc,hx,hy] at hh
          · have H : x = y := by simpa [realEnc,hx,hy] using hh
            exact congrArg Sum.inr H
  have hcard := Fintype.card_le_of_injective enc heI
  have hsize : b ≤ S.card := by
    simp [LeftSlot,Fintype.card_sum,Fintype.card_prod,m,d] at hcard
    omega
  have hDegree : DegreeCap E M row col S n := by
    constructor
    · intro i
      let A := S.filter (fun x => row x = i)
      have hinc (x : A) : inc x.val := ((Finset.mem_filter.mp (Finset.mem_filter.mp x.property).1).2).1
      choose p hp using hinc
      have hpRow (x : A) : (p x).1=i := by
        have hR := hs (.inl (p x))
        rw [hp x] at hR
        change (p x).1=row x.val at hR
        exact hR.trans (Finset.mem_filter.mp x.property).2
      have hI : Function.Injective (fun x : A => (p x).2) := by
        intro x y he
        have hh : p x = p y := Prod.ext ((hpRow x).trans (hpRow y).symm) he
        apply Subtype.ext
        have hEq := (hp x).symm.trans ((congrArg (fun z => g (.inl z)) hh).trans (hp y))
        injection hEq with hEq'
        injection hEq'
      have HH := Fintype.card_le_of_injective (fun x : A => (p x).2) hI
      rw [Fintype.card_coe, Fintype.card_fin] at HH
      exact HH
    · intro j
      let A := S.filter (fun x => col x = j)
      have hout (x : A) : out x.val := ((Finset.mem_filter.mp (Finset.mem_filter.mp x.property).1).2).2
      choose p hp using hout
      have hpCol (x : A) : (p x).1=j := by
        have hR := hs (.inr x.val)
        rw [hp x] at hR
        change col x.val=(p x).1 at hR
        exact hR.symm.trans (Finset.mem_filter.mp x.property).2
      have hI : Function.Injective (fun x : A => (p x).2) := by
        intro x y he
        have hh : p x = p y := Prod.ext ((hpCol x).trans (hpCol y).symm) he
        apply Subtype.ext
        have hEq := hg ((hp x).trans ((congrArg (fun z => Sum.inl (Sum.inl z)) hh).trans (hp y).symm))
        injection hEq
      have HH := Fintype.card_le_of_injective (fun x : A => (p x).2) hI
      rw [Fintype.card_coe, Fintype.card_fin] at HH
      exact HH
  exact ⟨S,hDegree,hsize⟩


set_option maxHeartbeats 1500000 in
theorem factor (n b : ℕ)
    (hcut : ∀ R C : Finset (Fin M),b ≤ cutVal E M row col n R C) :
    ∃ S : Finset E, DegreeCap E M row col S n ∧ b ≤ S.card := by
  classical
  let R : LeftSlot E M n  →  RightSlot E M n (M*n-b)  →  Prop := gadgetRel E M row col
  letI : DecidableRel R := fun x y => Classical.propDecidable (R x y)
  have H (s : Finset (LeftSlot E M n)) :
      s.card ≤ (Finset.univ.filter fun y=>∃ x ∈ s,R x y).card := by
    convert gadget_hall E M row col n b hcut s using 1
  obtain ⟨g,hg,hR⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp (by
    intro s
    convert H s using 1)
  exact gadget_extract E M row col n b (gadget_b_le E M row col n b hcut) g hg hR
end FerrersGeneric
namespace FerrersFirst4
set_option maxHeartbeats 1500000 in
theorem pCount_set {D : YoungDiagram} (c : D.cells → ℕ) (n : ℕ) :
    pCount c n = ({x : D.cells | c x < n}:Set D.cells).ncard := by
  classical
  unfold pCount
  have he : (↑(Finset.univ.filter (fun x : D.cells=>c x < n)):Set D.cells)={x | c x < n} := by
    ext x
    simp
  rw [←he,Set.ncard_coe_finset]
end FerrersFirst4

namespace SmallFerrersTwoVacancies
open Classical
variable {R C K : Type*} [Fintype R] [Fintype C] [Fintype K]
def Good (P : R→Finset C) (allowed : K→Finset C) (f : R→K→C) : Prop :=
  (∀ i a,f i a∈P i ∧ f i a∈allowed a) ∧ (∀ i,Function.Injective (f i)) ∧
  ∀ a,Function.Injective (fun i=>f i a)
def Vacant (P : R→Finset C) (f : R→K→C) (i : R) (j : C) : Prop :=
  j∈P i ∧ ∀ a,f i a≠j
end SmallFerrersTwoVacancies

namespace FerrersVariableSlots
open Classical
variable (L C E : Type*) [Fintype L] [Fintype C] [Fintype E]
  (row : E → L) (col : E → C) (cap : L → ℕ) (rightCap : C → ℕ)
abbrev LS := (Σ l : L, Fin (cap l)) ⊕ E
abbrev RS := (Σ j : C, Fin (rightCap j)) ⊕ E
def rel : LS L E cap → RS C E rightCap → Prop
  | .inl p,.inr e => p.1=row e
  | .inr e,.inl p => col e=p.1
  | .inr e,.inr f => e=f
  | .inl _,.inl _ => False
set_option maxHeartbeats 1500000 in
theorem hall (hcut : ∀ A : Finset L,∀ B : Finset C,
    (∑ l∈A,cap l) ≤ (∑ j∈B,rightCap j) + (Finset.univ.filter fun e : E=>row e∈A ∧ col e∉B).card)
    (s : Finset (LS L E cap)) :
    s.card≤(Finset.univ.filter fun y : RS C E rightCap=>∃ x∈s,rel L C E row col cap rightCap x y).card := by
  classical
  let A := s.toLeft.image Sigma.fst
  let B := s.toRight.image col
  let Q := Finset.univ.filter fun e : E=>row e∈A
  let U := Q∪s.toRight
  let W := (Finset.univ : Finset (Σ j : C, Fin (rightCap j))).filter fun p=>p.1∈B
  let N := Finset.univ.filter fun y : RS C E rightCap=>∃ x∈s,rel L C E row col cap rightCap x y
  let iE : E ↪ RS C E rightCap := ⟨Sum.inr,Sum.inr_injective⟩
  let iW : (Σ j : C, Fin (rightCap j)) ↪ RS C E rightCap := ⟨Sum.inl,Sum.inl_injective⟩
  have hU : U.map iE⊆N := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hy
    rcases Finset.mem_union.mp he with he|he
    · obtain ⟨p,hp,hh⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Sum.inl p,Finset.mem_toLeft.mp hp,hh⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Sum.inr e,Finset.mem_toRight.mp he,rfl⟩
  have hW : W.map iW⊆N := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨e,he,hh⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Sum.inr e,Finset.mem_toRight.mp he,hh⟩
  have hd : Disjoint (U.map iE) (W.map iW) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨p,hp,h⟩ := Finset.mem_map.mp hy'
    exact Sum.inl_ne_inr h
  have hWcard : W.card=∑ j∈B,rightCap j := by
    have H := Finset.card_eq_sum_card_fiberwise
      (f:=fun p : (Σ j : C, Fin (rightCap j))=>p.1) (s:=W) (t:=B)
      (by intro p hp; exact (Finset.mem_filter.mp hp).2)
    rw [H]
    apply Finset.sum_congr rfl
    intro j hj
    have he : W.filter (fun p=>p.1=j)=Finset.univ.image (fun k : Fin (rightCap j)=>Sigma.mk j k) := by
      ext p
      obtain ⟨a,u⟩ := p
      simp only [W,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
      constructor
      · rintro ⟨ha,rfl⟩
        exact ⟨u,rfl⟩
      · rintro ⟨v,hv⟩
        have h : j=a := congrArg Sigma.fst hv
        exact ⟨h ▸ hj,h.symm⟩
    rw [he,Finset.card_image_of_injective,Finset.card_univ,Fintype.card_fin]
    intro x y he
    exact (Sigma.mk.inj_iff.mp he).2.eq
  have hN : U.card+(∑ j∈B,rightCap j)≤N.card := by
    have H := Finset.card_le_card (Finset.union_subset hU hW)
    rwa [Finset.card_union_of_disjoint hd,Finset.card_map,Finset.card_map,hWcard] at H
  have hL : s.toLeft.card≤∑ l∈A,cap l := by
    have H := Finset.card_eq_sum_card_fiberwise
      (f := fun p : (Σ l : L, Fin (cap l)) => p.1) (s := s.toLeft) (t := A)
      (by intro p hp; exact Finset.mem_image.mpr ⟨p,hp,rfl⟩)
    rw [H]
    apply Finset.sum_le_sum
    intro l hl
    let V := s.toLeft.filter fun p=>p.1=l
    let f (p : V) : Fin (cap l) := (Finset.mem_filter.mp p.property).2 ▸ p.val.2
    have hf : Function.Injective f := by
      intro p q hh
      obtain ⟨⟨a,u⟩,hp⟩ := p
      obtain ⟨⟨b,v⟩,hq⟩ := q
      have ha := (Finset.mem_filter.mp hp).2
      have hb := (Finset.mem_filter.mp hq).2
      change a=l at ha
      change b=l at hb
      subst a
      subst b
      have hh' : u=v := by simpa [f] using hh
      exact Subtype.ext (by subst v; rfl)
    have HH := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe,Fintype.card_fin] at HH
    exact HH
  let rem := Finset.univ.filter fun e : E=>row e∈A ∧ col e∉B
  have hrem : rem⊆Q\s.toRight := by
    intro e he
    have H := (Finset.mem_filter.mp he).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.1⟩,
      fun hh=>H.2 (Finset.mem_image.mpr ⟨e,hh,rfl⟩)⟩
  have hu : rem.card+s.toRight.card≤U.card := by
    rw [←Finset.card_sdiff_add_card Q s.toRight]
    exact Nat.add_le_add_right (Finset.card_le_card hrem) _
  have H := hcut A B
  change (∑ l∈A,cap l)≤(∑ j∈B,rightCap j)+rem.card at H
  have HC : s.toLeft.card+s.toRight.card=s.card := Finset.card_toLeft_add_card_toRight
  change s.card≤N.card
  omega
set_option maxHeartbeats 1500000 in
theorem extract (g : LS L E cap → RS C E rightCap) (hg : Function.Injective g)
    (hrel : ∀ x,rel L C E row col cap rightCap x (g x)) :
    ∃ S : Finset E,(∀ l,(S.filter fun e=>row e=l).card=cap l) ∧
      ∀ j,(S.filter fun e=>col e=j).card≤rightCap j := by
  classical
  have H (p : Σ l : L, Fin (cap l)) : ∃ e,g (.inl p)=.inr e := by
    rcases h:g (.inl p) with a|e
    · have hh:=hrel (.inl p)
      rw [h] at hh
      exact hh.elim
    · exact ⟨e,rfl⟩
  choose f hf using H
  have hi : Function.Injective f := by
    intro p q he
    exact Sum.inl.inj (hg ((hf p).trans ((congrArg Sum.inr he).trans (hf q).symm)))
  let S := Finset.univ.image f
  have hrw (p : Σ l : L, Fin (cap l)) : row (f p)=p.1 := by
    have h:=hrel (.inl p)
    rw [hf] at h
    exact h.symm
  have Hout (e : S) : ∃ p : Σ j : C, Fin (rightCap j),g (.inr e.val)=.inl p := by
    rcases h:g (.inr e.val) with p|a
    · exact ⟨p,rfl⟩
    · have H := hrel (.inr e.val)
      rw [h] at H
      change e.val=a at H
      obtain ⟨q,hq,hEq⟩ := Finset.mem_image.mp e.property
      have hbad : g (.inl q)=g (.inr e.val) := by rw [hf,hEq,h,H]
      exact False.elim (Sum.inl_ne_inr (hg hbad))
  choose p hp using Hout
  refine ⟨S,?_,?_⟩
  · intro l
    have he : S.filter (fun e=>row e=l)=(Finset.univ : Finset (Fin (cap l))).image (fun u=>f ⟨l,u⟩) := by
      ext e
      simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and,S]
      constructor
      · rintro ⟨⟨⟨a,u⟩,rfl⟩,he⟩
        have ha : a=l := (hrw ⟨a,u⟩).symm.trans he
        subst a
        exact ⟨u,rfl⟩
      · rintro ⟨u,rfl⟩
        exact ⟨⟨⟨l,u⟩,rfl⟩,hrw _⟩
    rw [he,Finset.card_image_of_injective,Finset.card_univ,Fintype.card_fin]
    intro u v huv
    exact (Sigma.mk.inj_iff.mp (hi huv)).2.eq
  · intro j
    let A := S.filter fun e=>col e=j
    have hcol (e : A) : (p ⟨e.val,(Finset.mem_filter.mp e.property).1⟩).1=j := by
      have hh := hrel (.inr e.val)
      rw [hp ⟨e.val,(Finset.mem_filter.mp e.property).1⟩] at hh
      exact hh.symm.trans (Finset.mem_filter.mp e.property).2
    let f' (e : A) : Fin (rightCap j) :=
      ⟨(p ⟨e.val,(Finset.mem_filter.mp e.property).1⟩).2.val,by
        exact (p ⟨e.val,(Finset.mem_filter.mp e.property).1⟩).2.isLt.trans_le
          (le_of_eq (congrArg rightCap (hcol e)))⟩
    have hI : Function.Injective f' := by
      intro a b hh
      have ha := hcol a
      have hb := hcol b
      have he : p ⟨a.val,(Finset.mem_filter.mp a.property).1⟩ =
          p ⟨b.val,(Finset.mem_filter.mp b.property).1⟩ := by
        apply Sigma.ext ((ha.trans hb.symm))
        apply (Fin.heq_ext_iff (congrArg rightCap (ha.trans hb.symm))).2
        exact congrArg Fin.val hh
      have H := hg ((hp ⟨a.val,(Finset.mem_filter.mp a.property).1⟩).trans
        ((congrArg Sum.inl he).trans (hp ⟨b.val,(Finset.mem_filter.mp b.property).1⟩).symm))
      exact Subtype.ext (Sum.inr.inj H)
    have HH := Fintype.card_le_of_injective f' hI
    rw [Fintype.card_coe,Fintype.card_fin] at HH
    exact HH
set_option maxHeartbeats 1500000 in
theorem factor (hcut : ∀ A : Finset L,∀ B : Finset C,
    (∑ l∈A,cap l) ≤ (∑ j∈B,rightCap j) + (Finset.univ.filter fun e : E=>row e∈A ∧ col e∉B).card) :
    ∃ S : Finset E,(∀ l,(S.filter fun e=>row e=l).card=cap l) ∧
      ∀ j,(S.filter fun e=>col e=j).card≤rightCap j := by
  classical
  let R := rel L C E row col cap rightCap
  letI : DecidableRel R := fun x y=>Classical.propDecidable (R x y)
  obtain ⟨g,hg,hrel⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp
    (by intro s; exact hall L C E row col cap rightCap hcut s)
  exact extract L C E row col cap rightCap g hg hrel
end FerrersVariableSlots

namespace FerrersArmRegular
open Finset
set_option maxHeartbeats 1500000 in
theorem regular_matching {m n : ℕ} (w : Fin m → Fin m → ℕ) (hn : 0 < n)
    (hr : ∀ i, ∑ j, w i j = n) (hc : ∀ j, ∑ i, w i j = n) :
    ∃ g : Fin m → Fin m, Function.Bijective g ∧ ∀ i, 0 < w i (g i) := by
  classical
  let R (i j : Fin m) := 0 < w i j
  letI : DecidableRel R := fun i j => Classical.propDecidable (R i j)
  have hHall (s : Finset (Fin m)) :
      s.card ≤ (Finset.univ.filter fun j => ∃ i ∈ s,R i j).card := by
    let N := Finset.univ.filter fun j => ∃ i ∈ s,R i j
    have hrowS (i : Fin m) (hi : i ∈ s) : ∑ j ∈ N,w i j = n := by
      rw [←hr i]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j hj hnj
      have hw : ¬ 0 < w i j := by
        intro h
        exact hnj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨i,hi,h⟩⟩)
      omega
    apply Nat.le_of_mul_le_mul_right (c := n) _ hn
    calc
      s.card*n = ∑ _∈s,n := by simp
      _ = ∑ i ∈ s,∑ j ∈ N,w i j := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hrowS i hi).symm
      _ = ∑ j ∈ N,∑ i ∈ s,w i j := Finset.sum_comm
      _ ≤ ∑ j ∈ N,n := by
        apply Finset.sum_le_sum
        intro j hj
        rw [←hc j]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = N.card*n := by simp
  have hH := (Fintype.all_card_le_filter_rel_iff_exists_injective R)
  obtain ⟨g,hg,hR⟩ := hH.mp (by
    intro A
    convert hHall A using 1
    congr 1
    ext b
    simp)
  exact ⟨g,⟨hg,Finite.surjective_of_injective hg⟩,hR⟩
set_option maxHeartbeats 1500000 in
theorem regular_slots {m n : ℕ} (w : Fin m → Fin m → ℕ)
    (hr : ∀ i, ∑ j, w i j = n) (hc : ∀ j, ∑ i, w i j = n) :
    ∃ f : Fin n → Fin m → Fin m, (∀ t, Function.Bijective (f t)) ∧
      ∀ i j, (Finset.univ.filter fun t => f t i = j).card = w i j := by
  classical
  induction n generalizing w with
  | zero =>
    refine ⟨fun t => t.elim0,fun t => t.elim0,?_⟩
    intro i j
    have h := Finset.single_le_sum (f := w i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [hr i] at h
    simp [Nat.eq_zero_of_le_zero h]
  | succ n ih =>
    obtain ⟨g,hg,hw⟩ := regular_matching w (Nat.succ_pos n) hr hc
    let v (i j : Fin m) := w i j - if g i = j then 1 else 0
    have he (i j : Fin m) : v i j + (if g i = j then 1 else 0) = w i j := by
      dsimp [v]
      split
      · have := hw i
        rename_i h
        rw [h] at this
        omega
      · simp
    have hrV (i : Fin m) : ∑ j,v i j = n := by
      have hsum : ∑ j, (v i j + (if g i = j then 1 else 0)) = n+1 := by
        simpa [he] using hr i
      rw [Finset.sum_add_distrib] at hsum
      have hOne : ∑ j : Fin m, (if g i = j then (1:ℕ) else 0)=1 := by
        simp [eq_comm]
      rw [hOne] at hsum
      omega
    have hcV (j : Fin m) : ∑ i,v i j = n := by
      have hsum : ∑ i,(v i j + (if g i = j then 1 else 0))=n+1 := by
        simpa [he] using hc j
      rw [Finset.sum_add_distrib] at hsum
      obtain ⟨i0,hi0⟩ := hg.2 j
      have hOne : ∑ i : Fin m, (if g i = j then (1:ℕ) else 0)=1 := by
        rw [←hi0]
        simp [hg.1.eq_iff]
      rw [hOne] at hsum
      omega
    obtain ⟨f,hf,hfreq⟩ := ih v hrV hcV
    let F : Fin (n+1) → Fin m → Fin m := Fin.cases g f
    refine ⟨F,?_,?_⟩
    · intro t
      refine Fin.cases ?_ (fun t => ?_) t
      · simpa [F] using hg
      · simpa [F] using hf t
    · intro i j
      have hsum : (∑ t : Fin (n+1), (if F t i = j then 1 else 0 : ℕ)) =
          (Finset.univ.filter fun t => F t i = j).card := by simp
      rw [←hsum,Fin.sum_univ_succ]
      have hzero : (if F 0 i = j then (1:ℕ) else 0) = (if g i=j then 1 else 0) := by rfl
      have hnext (t : Fin n) : (if F t.succ i=j then (1:ℕ) else 0) =
          (if f t i = j then 1 else 0) := by rfl
      rw [hzero]
      simp_rw [hnext]
      have hsum2 : (∑ t : Fin n, (if f t i = j then 1 else 0 : ℕ)) = v i j := by
        simpa using hfreq i j
      rw [hsum2, Nat.add_comm]
      exact he i j

set_option maxHeartbeats 1500000 in
theorem transport_pad {m : ℕ} (a b : Fin m → ℕ)
    (h : ∑ i, a i = ∑ j, b j) :
    ∃ p : Fin m → Fin m → ℕ, (∀ i, ∑ j,p i j = a i) ∧ (∀ j, ∑ i,p i j = b j) := by
  classical
  let A := Σ i : Fin m, Fin (a i)
  let B := Σ j : Fin m, Fin (b j)
  have he : Fintype.card A = Fintype.card B := by
    simpa [A,B,Fintype.card_sigma] using h
  let e : A ≃ B := Fintype.equivOfCardEq he
  let p (i j : Fin m) : ℕ := ∑ t : Fin (a i), if (e ⟨i,t⟩).1 = j then 1 else 0
  refine ⟨p,?_,?_⟩
  · intro i
    unfold p
    rw [Finset.sum_comm]
    simp
  · intro j
    unfold p
    calc
      _ = ∑ t : A, (if (e t).1=j then (1:ℕ) else 0) := by
        rw [Fintype.sum_sigma]
      _ = ∑ t : B, (if t.1 = j then (1:ℕ) else 0) := by
        apply Fintype.sum_equiv e
        intro x
        rfl
      _ = b j := by
        rw [Fintype.sum_sigma]
        calc
          _ = ∑ x : Fin m, (if x = j then b x else 0) := by
            apply Finset.sum_congr rfl
            intro x hx
            by_cases hxj : x = j <;> simp [hxj]
          _ = b j := by simp
set_option maxHeartbeats 1500000 in
theorem pad_to_regular {m n : ℕ} (w : Fin m → Fin m → ℕ)
    (hr : ∀ i, ∑ j,w i j ≤ n) (hc : ∀ j, ∑ i,w i j ≤ n) :
    ∃ W : Fin m → Fin m → ℕ, (∀ i j, w i j ≤ W i j) ∧
      (∀ i, ∑ j,W i j = n) ∧ ∀ j, ∑ i,W i j = n := by
  classical
  let a i := n - ∑ j,w i j
  let b j := n - ∑ i,w i j
  have ha (i : Fin m) : a i + ∑ j,w i j = n := Nat.sub_add_cancel (hr i)
  have hb (j : Fin m) : b j + ∑ i,w i j = n := Nat.sub_add_cancel (hc j)
  have hEq : ∑ i, a i = ∑ j, b j := by
    have H1 : (∑ i, a i) + ∑ i,∑ j,w i j = m*n := by
      rw [←Finset.sum_add_distrib]
      simp [ha]
    have H2 : (∑ j, b j) + ∑ j,∑ i,w i j = m*n := by
      rw [←Finset.sum_add_distrib]
      simp [hb]
    rw [Finset.sum_comm] at H1
    omega
  obtain ⟨p,hp,hpc⟩ := transport_pad a b hEq
  refine ⟨fun i j => w i j+p i j,fun _ _ => Nat.le_add_right _ _,?_,?_⟩
  · intro i
    rw [Finset.sum_add_distrib,hp,Nat.add_comm]
    exact ha i
  · intro j
    rw [Finset.sum_add_distrib,hpc,Nat.add_comm]
    exact hb j
set_option maxHeartbeats 1500000 in
theorem subregular_slots {m n : ℕ} (w : Fin m → Fin m → ℕ)
    (hr : ∀ i, ∑ j,w i j ≤ n) (hc : ∀ j, ∑ i,w i j ≤ n) :
    ∃ f : Fin n → Fin m → Fin m, (∀ t, Function.Bijective (f t)) ∧
      ∀ i j, w i j ≤ (Finset.univ.filter fun t => f t i = j).card := by
  obtain ⟨W,hw,hrW,hcW⟩ := pad_to_regular w hr hc
  obtain ⟨f,hf,hfreq⟩ := regular_slots W hrW hcW
  exact ⟨f,hf,fun i j => (hfreq i j).symm ▸ hw i j⟩
end FerrersArmRegular

namespace ElasticFerrersIntervalSlots
open Classical
variable {E : Type*}
set_option maxHeartbeats 1500000 in
theorem fiber_count {I : Type*} [DecidableEq I] (X : Finset E) (f : E→I) (S : Finset I) :
    (X.filter fun p=>f p∈S).card=∑ i∈S,(X.filter fun p=>f p=i).card := by
  classical
  let A := X.filter fun p=>f p∈S
  have H := Finset.card_eq_sum_card_fiberwise (f:=f) (s:=A) (t:=S)
    (by intro p hp;exact (Finset.mem_filter.mp hp).2)
  change A.card=_
  rw [H]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  ext p
  simp [A,hi,and_assoc]
  aesop
end ElasticFerrersIntervalSlots
namespace FerrersExterior
open Classical
open SmallFerrersTwoVacancies
variable {R C K : Type*} [Fintype R] [Fintype C] [Fintype K]
noncomputable def cap (allowed : K→Finset C) (j : C) : ℕ :=
  (Finset.univ.filter fun a : K=>j∈allowed a).card
noncomputable def degree (P : R→Finset C) (S : Finset R) (j : C) : ℕ :=
  (S.filter fun i=>j∈P i).card
noncomputable def rank (P : R→Finset C) (allowed : K→Finset C) (S : Finset R) : ℕ :=
  ∑ j : C,min (cap allowed j) (degree P S j)
noncomputable def occ (f : R→K→C) (S : Finset R) (j : C) : Finset (R×K) :=
  (S.product Finset.univ).filter fun z=>f z.1 z.2=j
set_option maxHeartbeats 1500000 in
theorem occ_label_inj (f : R→K→C) (hf : ∀ a,Function.Injective fun i=>f i a) (S : Finset R) (j : C) :
    Set.InjOn Prod.snd (↑(occ f S j) : Set (R×K)) := by
  intro x hx y hy he
  have Hx : f x.1 x.2=j := (Finset.mem_filter.mp hx).2
  have Hy : f y.1 y.2=j := (Finset.mem_filter.mp hy).2
  change x.2=y.2 at he
  exact Prod.ext (hf x.2 (Hx.trans (he.symm ▸ Hy.symm))) he
set_option maxHeartbeats 1500000 in
theorem occ_row_inj (f : R→K→C) (hf : ∀ i,Function.Injective (f i)) (S : Finset R) (j : C) :
    Set.InjOn Prod.fst (↑(occ f S j) : Set (R×K)) := by
  intro x hx y hy he
  have Hx : f x.1 x.2=j := (Finset.mem_filter.mp hx).2
  have Hy : f y.1 y.2=j := (Finset.mem_filter.mp hy).2
  change x.1=y.1 at he
  exact Prod.ext he (hf x.1 (Hx.trans (he.symm ▸ Hy.symm)))
set_option maxHeartbeats 1500000 in
theorem occ_bounds (P : R→Finset C) (allowed : K→Finset C) (f : R→K→C)
    (hf : Good P allowed f) (S : Finset R) (j : C) :
    (occ f S j).card ≤ min (cap allowed j) (degree P S j) := by
  classical
  have h1 : (occ f S j).image Prod.snd⊆Finset.univ.filter fun a : K=>j∈allowed a := by
    intro a ha
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2 ▸ (hf.1 z.1 z.2).2⟩
  have h2 : (occ f S j).image Prod.fst⊆S.filter fun i=>j∈P i := by
    intro i hi
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hi
    have H:=Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp H.1).1,H.2 ▸ (hf.1 z.1 z.2).1⟩
  have H1:=Finset.card_le_card h1
  have H2:=Finset.card_le_card h2
  rw [Finset.card_image_of_injOn (occ_label_inj f hf.2.2 S j)] at H1
  rw [Finset.card_image_of_injOn (occ_row_inj f hf.2.1 S j)] at H2
  exact le_min H1 H2
set_option maxHeartbeats 1500000 in
theorem occ_sum (f : R→K→C) (S : Finset R) :
    ∑ j : C,(occ f S j).card=Fintype.card K*S.card := by
  classical
  have H:=ElasticFerrersIntervalSlots.fiber_count (S.product (Finset.univ : Finset K)) (fun z=>f z.1 z.2) (Finset.univ : Finset C)
  have H' : (S.product (Finset.univ : Finset K)).card=∑ j,(occ f S j).card := by simpa [occ] using H
  rw [←H'];simp [Nat.mul_comm]
end FerrersExterior



namespace FerrersReachPalette
open Classical
variable {R C K : Type*} [Fintype R] [Fintype C] [Fintype K]
def Matching (E : Finset (R×C)) : Prop :=
  (∀ i,(E.filter fun p=>p.1=i).card≤1) ∧ (∀ j,(E.filter fun p=>p.2=j).card≤1)
noncomputable def opEdges (t : R→Option C) : Finset (R×C) :=
  Finset.univ.filter fun p=>t p.1=some p.2
set_option maxHeartbeats 1500000 in
theorem opEdges_row (t : R→Option C) (i : R) :
    (opEdges t |>.filter fun p=>p.1=i).card=if t i=none then 0 else 1 := by
  classical
  cases h : t i with
  | none =>
    have H : (opEdges t).filter (fun p=>p.1=i)=∅ := by
      ext p
      simp only [opEdges,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
      rintro ⟨hp,hi⟩
      rw [hi,h] at hp
      contradiction
    simp [H,h]
  | some j =>
    have H : (opEdges t).filter (fun p=>p.1=i)={(i,j)} := by
      ext p
      rcases p with ⟨x,y⟩
      simp only [opEdges,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,Prod.mk.injEq]
      constructor
      · rintro ⟨hp,hi⟩
        subst x
        rw [h] at hp
        exact ⟨rfl,(Option.some.inj hp).symm⟩
      · rintro ⟨rfl,rfl⟩;exact ⟨h,rfl⟩
    simp [H,h]
set_option maxHeartbeats 1500000 in
theorem opEdges_match (t : R→Option C) (ht : ∀ i k j,t i=some j→t k=some j→i=k) :
    Matching (opEdges t) := by
  classical
  refine ⟨fun i=>by rw [opEdges_row];split_ifs <;> omega,?_⟩
  intro j
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have Hx := Finset.mem_filter.mp hx
  have Hy := Finset.mem_filter.mp hy
  have hx' := (Finset.mem_filter.mp Hx.1).2
  have hy' := (Finset.mem_filter.mp Hy.1).2
  exact Prod.ext (ht _ _ j (Hx.2 ▸ hx') (Hy.2 ▸ hy')) (Hx.2.trans Hy.2.symm)
set_option maxHeartbeats 1500000 in
theorem opEdges_card (t : R→Option C) :
    (opEdges t).card=((Finset.univ : Finset R).filter fun i=>t i≠none).card := by
  classical
  have H := ElasticFerrersIntervalSlots.fiber_count (opEdges t) Prod.fst (Finset.univ : Finset R)
  have he : (opEdges t).card=∑ i,(opEdges t |>.filter fun p=>p.1=i).card := by simpa using H
  rw [he]
  simp_rw [opEdges_row]
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : t i=none <;> simp [h]
end FerrersReachPalette

namespace FerrersQuotaReserve
open Classical
variable {C : Type*} [Fintype C]
set_option maxHeartbeats 1500000 in
theorem top_quota_cut (m:C→ℕ) (l k B:ℕ) (D:Finset C) (hD:D.card=k)
    (hTop:∀ j∈D,∀ j'∉D,m j'≤ m j)
    (hOld:∀ J:Finset C,(∑ j∈J,(m j-l))≤B)
    (hStrong:k+(∑ j:C,(m j-(l+1)))≤B) (J:Finset C) :
    (∑ j∈J,m j)+(D\J).card≤l*J.card+B := by
  classical
  by_cases H:∀ j∈D,l< m j
  · have hJ : (∑ j∈J,m j)≤l*J.card+∑ j∈J,(m j-l) := by
      calc
        _ ≤ ∑ j∈J,(l+(m j-l)) := Finset.sum_le_sum (fun j _=>by omega)
        _ = _ := by rw [Finset.sum_add_distrib];simp [Nat.mul_comm]
    have hD1:(D\J).card≤∑ j∈D\J,(m j-l) := by
      calc
        _ = ∑ _j∈D\J,(1:ℕ) := by simp
        _ ≤ _ := Finset.sum_le_sum (fun j hj=>by have HH:=H j (Finset.mem_sdiff.mp hj).1;omega)
    have hB:=hOld (J∪D)
    have hDis:Disjoint J (D\J) := Finset.disjoint_left.mpr (fun j hj hk=>(Finset.mem_sdiff.mp hk).2 hj)
    have hEq:J∪(D\J)=J∪D := by ext j;simp
    rw [←hEq,Finset.sum_union hDis] at hB
    omega
  · push_neg at H
    obtain ⟨d,hd,hdm⟩:=H
    have H0 (j:C):m j≤l+(m j-(l+1))+(if j∈D then 1 else 0) := by
      by_cases hj:j∈D
      · simp [hj];omega
      · have hjm:=hTop d hd j hj
        simp [hj];omega
    have H1:(∑ j∈J,m j)≤l*J.card+(∑ j∈J,(m j-(l+1)))+(J∩D).card := by
      calc
        _ ≤ ∑ j∈J,(l+(m j-(l+1))+(if j∈D then 1 else 0)) := Finset.sum_le_sum (fun j _=>H0 j)
        _ = _ := by
          rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
          simp [Nat.mul_comm,Finset.sum_ite_mem]
    have H2:(∑ j∈J,(m j-(l+1)))≤∑ j:C,(m j-(l+1)) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) (fun _ _ _=>Nat.zero_le _)
    have H3:(D\J).card+(J∩D).card=k := by rw [Finset.inter_comm,Finset.card_sdiff_add_card_inter,hD]
    omega
end FerrersQuotaReserve
namespace FerrersQuotaReserve
open Classical
variable {R C : Type*} [Fintype R] [Fintype C]
set_option maxHeartbeats 1500000 in
theorem reserved_quota_hall
    (v:R→ℕ) (m:C→ℕ) (T:Finset R) (τ:T→C) (hτ:Function.Injective τ)
    (hPos:∀ i∈T,0<v i)
    (hRank:∀ z:ℕ,(T.filter fun i=>v i≤z).card=T.card-(Finset.univ.filter fun i:R=>z<v i).card)
    (hTop:∀ z:ℕ,∀ i:T,v i.val≤z → ∀ j:C,(∀ k:T,v k.val≤z→τ k≠j)→m j≤ m (τ i))
    (hOld:∀ S:Finset R,∀ J:Finset C,(∑ j∈J,(m j-(Fintype.card R-S.card)))≤∑ i∈S,v i)
    (hStrong:∀ S:Finset R,T.card+(∑ j:C,(m j-(Fintype.card R-S.card+1)))≤
      Fintype.card R-S.card+(∑ i∈S,v i))
    (J:Finset C) (hJ:∀ j∈J,0< m j) :
    let TC:=T.attach.image τ
    (∑ j∈J,(m j-(if j∈TC then 1 else 0))) ≤
      ∑ i:R,min (v i-(if i∈T then 1 else 0)) (J.card-(if ∃ h:i∈T,τ ⟨i,h⟩∈J then 1 else 0)) := by
  classical
  dsimp only
  let TC:=T.attach.image τ
  let t:=J.card
  let S:Finset R:=Finset.univ.filter fun i=>v i≤t
  let l:=Fintype.card R-S.card
  let B:=∑ i∈S,v i
  let D:Finset C:=(T.attach.filter fun i:T=>v i.val≤t).image τ
  let k:=T.card-l
  have hL : (Finset.univ.filter fun i:R=>t<v i).card=l := by
    have H:=Finset.card_filter_add_card_filter_not (s:=(Finset.univ:Finset R)) (fun i=>v i≤t)
    change S.card+(Finset.univ.filter fun i=>¬v i≤t).card=Fintype.card R at H
    simp only [not_le] at H
    omega
  have hDcard : D.card=k := by
    have HE : (T.attach.filter fun i:T=>v i.val≤t).image Subtype.val=T.filter fun i=>v i≤t := by
      ext i
      constructor
      · intro hi
        obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
        exact Finset.mem_filter.mpr ⟨j.property,(Finset.mem_filter.mp hj).2⟩
      · intro hi
        exact Finset.mem_image.mpr ⟨⟨i,(Finset.mem_filter.mp hi).1⟩,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,(Finset.mem_filter.mp hi).2⟩,rfl⟩
    change ((T.attach.filter fun i:T=>v i.val≤t).image τ).card=k
    rw [Finset.card_image_of_injective _ hτ,←Finset.card_image_of_injective _ Subtype.val_injective,HE,hRank,hL]
  have hDtop : ∀ j∈D,∀ j'∉D,m j'≤ m j := by
    intro j hj j' hj'
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
    exact hTop t i (Finset.mem_filter.mp hi).2 j' (fun k hk he=>hj' (Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hk⟩,he⟩))
  have hB : k+(∑ j:C,(m j-(l+1)))≤B := by
    by_cases H:l≤T.card
    · have H0:=hStrong S
      change T.card+(∑ j:C,(m j-(l+1)))≤l+B at H0
      omega
    · have H0:=hOld S (Finset.univ:Finset C)
      change (∑ j:C,(m j-l))≤B at H0
      have H1:(∑ j:C,(m j-(l+1)))≤∑ j:C,(m j-l) := Finset.sum_le_sum (fun j _=>by omega)
      have hk:k=0:=Nat.sub_eq_zero_of_le (Nat.le_of_not_ge H)
      omega
  have Hcut := top_quota_cut m l k B D hDcard hDtop (hOld S) hB J
  let inJ (i:R):Prop:=∃ h:i∈T,τ ⟨i,h⟩∈J
  let outSmall (i:R):Prop:=∃ h:i∈T,v i≤t∧τ ⟨i,h⟩∉J
  let X:Finset R:=Finset.univ.filter inJ
  let Y:Finset R:=Finset.univ.filter outSmall
  have hX : X.card=(J∩TC).card := by
    let A:T→Prop:=fun i=>τ i∈J
    let Z:=T.attach.filter A
    have H0:Z.image Subtype.val=X := by
      ext i
      constructor
      · intro hi
        obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.property,(Finset.mem_filter.mp hj).2⟩
      · intro hi
        obtain ⟨h,hh⟩:=(Finset.mem_filter.mp hi).2
        exact Finset.mem_image.mpr ⟨⟨i,h⟩,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hh⟩,rfl⟩
    have H1:Z.image τ=J∩TC := by
      ext j
      constructor
      · intro hj
        obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
        exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2,Finset.mem_image.mpr ⟨i,Finset.mem_attach _ _,rfl⟩⟩
      · intro hj
        obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp (Finset.mem_inter.mp hj).2
        exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,(Finset.mem_inter.mp hj).1⟩,rfl⟩
    rw [←H0,←H1,Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_image_of_injective _ hτ]
  have hY:Y.card=(D\J).card := by
    let Z:=T.attach.filter fun i:T=>v i.val≤t∧τ i∉J
    have H0:Z.image Subtype.val=Y := by
      ext i
      constructor
      · intro hi
        obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.property,(Finset.mem_filter.mp hj).2⟩
      · intro hi
        obtain ⟨h,hh⟩:=(Finset.mem_filter.mp hi).2
        exact Finset.mem_image.mpr ⟨⟨i,h⟩,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hh⟩,rfl⟩
    have H1:Z.image τ=D\J := by
      ext j
      constructor
      · intro hj
        obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
        have H: v i.val≤t∧τ i∉J:=(Finset.mem_filter.mp hi).2
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,H.1⟩,rfl⟩,H.2⟩
      · intro hj
        obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp (Finset.mem_sdiff.mp hj).1
        exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,(Finset.mem_filter.mp hi).2,(Finset.mem_sdiff.mp hj).2⟩,rfl⟩
    rw [←H0,←H1,Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_image_of_injective _ hτ]
  have hDemand : (∑ j∈J,(m j-(if j∈TC then 1 else 0)))+X.card=∑ j∈J,m j := by
    have H0 : (∑ j∈J,(if j∈TC then 1 else 0 : ℕ))=(J∩TC).card := by simp [Finset.sum_ite_mem]
    rw [hX,←H0,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hp:=hJ j hj
    by_cases H:j∈TC <;> simp [H] <;> omega
  have hMin (i:R):
      min (v i-(if i∈T then 1 else 0)) (t-(if inJ i then 1 else 0))+
      (if inJ i then 1 else 0)+(if outSmall i then 1 else 0)=min (v i) t := by
    by_cases hi:i∈T
    · have hp:=hPos i hi
      by_cases hj:τ ⟨i,hi⟩∈J
      · have hJp:0<t:=Finset.card_pos.mpr ⟨τ ⟨i,hi⟩,hj⟩
        have hI:inJ i:=⟨hi,hj⟩
        have hO:¬outSmall i:=fun ⟨h,hh⟩=>hh.2 hj
        simp [hi,hI,hO]
        omega
      · have hI:¬inJ i:=fun ⟨h,hh⟩=>hj hh
        by_cases hv:v i≤t
        · have hO:outSmall i:=⟨hi,hv,hj⟩
          simp [hi,hI,hO]
          omega
        · have hO:¬outSmall i:=fun ⟨h,hh⟩=>hv hh.1
          simp [hi,hI,hO]
          omega
    · have hI:¬inJ i:=fun ⟨h,_⟩=>hi h
      have hO:¬outSmall i:=fun ⟨h,_⟩=>hi h
      simp [hi,hI,hO]
  have hCombined : (∑ i:R,min (v i-(if i∈T then 1 else 0)) (t-(if inJ i then 1 else 0)))+X.card+Y.card=∑ i:R,min (v i) t := by
    have HX : X.card=∑ i:R,(if inJ i then 1 else 0 : ℕ) := Finset.card_filter _ _
    have HY : Y.card=∑ i:R,(if outSmall i then 1 else 0 : ℕ) := Finset.card_filter _ _
    rw [HX,HY,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>hMin i)
  have hTotal : (∑ i:R,min (v i) t)=l*t+B := by
    rw [←Finset.sum_filter_add_sum_filter_not (s:=(Finset.univ:Finset R)) (p:=fun i=>v i≤t)]
    have H0: (∑ i∈S,min (v i) t)=B := Finset.sum_congr rfl (fun i hi=>min_eq_left (Finset.mem_filter.mp hi).2)
    have H1: (∑ i∈Finset.univ.filter (fun i:R=>¬v i≤t),min (v i) t)=l*t := by
      calc
        _ = ∑ _i∈Finset.univ.filter (fun i:R=>¬v i≤t),t := Finset.sum_congr rfl (fun i hi=>min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2)))
        _ = _ := by simp [not_le,hL]
    change (∑ i∈S,min (v i) t)+(∑ i∈Finset.univ.filter (fun i:R=>¬v i≤t),min (v i) t)=l*t+B
    rw [H0,H1,Nat.add_comm]
  change (∑ j∈J,(m j-(if j∈TC then 1 else 0))) ≤
      ∑ i:R,min (v i-(if i∈T then 1 else 0)) (t-(if inJ i then 1 else 0))
  rw [←hY,←hTotal] at Hcut
  omega
end FerrersQuotaReserve

namespace FerrersQuotaReserve
open Classical
variable {R C : Type*} [Fintype R] [Fintype C]
set_option maxHeartbeats 1500000 in
theorem reserve_quota_factor
    (v:R→ℕ) (m:C→ℕ) (T:Finset R) (τ:T→C) (hτ:Function.Injective τ)
    (hPos:∀ i∈T,0<v i)
    (hRank:∀ z:ℕ,(T.filter fun i=>v i≤z).card=T.card-(Finset.univ.filter fun i:R=>z<v i).card)
    (hTop:∀ z:ℕ,∀ i:T,v i.val≤z → ∀ j:C,(∀ k:T,v k.val≤z→τ k≠j)→m j≤ m (τ i))
    (hOld:∀ S:Finset R,∀ J:Finset C,(∑ j∈J,(m j-(Fintype.card R-S.card)))≤∑ i∈S,v i)
    (hStrong:∀ S:Finset R,T.card+(∑ j:C,(m j-(Fintype.card R-S.card+1)))≤
      Fintype.card R-S.card+(∑ i∈S,v i))
    : ∃ (M:R→Finset C),
      (∀ i,(M i).card≤v i-(if i∈T then 1 else 0))∧
      (∀ j,(Finset.univ.filter fun i:R=>j∈M i).card=
        m j-(if j∈T.attach.image τ then 1 else 0))∧
      ∀ i:T,τ i∉M i.val := by
  classical
  let TC:=T.attach.image τ
  let d (j:C):ℕ:=m j-(if j∈TC then 1 else 0)
  let b (i:R):ℕ:=v i-(if i∈T then 1 else 0)
  let E:=(Finset.univ : Finset (C×R)).filter fun p=>∀ h:p.2∈T,p.1≠τ ⟨p.2,h⟩
  let A:=↥E
  let row (p:A):C:=p.val.1
  let col (p:A):R:=p.val.2
  have hEdge (j:C) (i:R):(j,i)∈E↔∀ h:i∈T,j≠τ ⟨i,h⟩ := by simp [E]
  have hCount (J:Finset C) (i:R):
      ((Finset.univ : Finset A).filter fun p=>row p∈J∧col p=i).card =
      J.card-(if ∃ h:i∈T,τ ⟨i,h⟩∈J then 1 else 0) := by
    let W:=(Finset.univ : Finset A).filter fun p=>row p∈J∧col p=i
    let Z:=J.filter fun j=>∀ h:i∈T,j≠τ ⟨i,h⟩
    have H:W.image row=Z := by
      ext j
      constructor
      · intro hj
        obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hj
        have Hp:row p∈J∧col p=i:=(Finset.mem_filter.mp hp).2
        have HE:=p.property
        have HP:(row p,i)∈E := Hp.2 ▸ HE
        exact Finset.mem_filter.mpr ⟨Hp.1,(hEdge (row p) i).mp HP⟩
      · intro hj
        obtain ⟨hj0,hj1⟩:=Finset.mem_filter.mp hj
        let p:A:=⟨(j,i),(hEdge j i).mpr hj1⟩
        exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj0,rfl⟩,rfl⟩
    have hInj:Set.InjOn row (↑W:Set A) := by
      intro p hp z hz he
      have HP:(p.val.1∈J∧p.val.2=i):=(Finset.mem_filter.mp hp).2
      have HZ:(z.val.1∈J∧z.val.2=i):=(Finset.mem_filter.mp hz).2
      exact Subtype.ext (Prod.ext he (HP.2.trans HZ.2.symm))
    change W.card=_
    rw [←Finset.card_image_of_injOn hInj,H]
    by_cases hi:i∈T
    · have HE:Z=J.erase (τ ⟨i,hi⟩) := by ext j;simp [Z,hi,and_comm]
      rw [HE]
      by_cases hj:τ ⟨i,hi⟩∈J
      · have H0:∃ h:i∈T,τ ⟨i,h⟩∈J:=⟨hi,hj⟩
        simp [H0,Finset.card_erase_of_mem hj]
      · have H0:¬∃ h:i∈T,τ ⟨i,h⟩∈J:=fun ⟨h,hh⟩=>hj hh
        simp [H0,Finset.erase_eq_of_notMem hj]
    · have HE:Z=J:=by ext j;simp [Z,hi]
      simp [HE,hi]
  have hCut (J:Finset C) (S:Finset R):
      (∑ j∈J,d j)≤(∑ i∈S,b i)+((Finset.univ : Finset A).filter fun p=>row p∈J∧col p∉S).card := by
    let J0:=J.filter fun j=>0< m j
    have hJ0:J0⊆J:=Finset.filter_subset _ _
    have hDem:(∑ j∈J,d j)=(∑ j∈J0,d j) := by
      symm
      apply Finset.sum_subset hJ0
      intro j hj hnot
      have H:¬0< m j:=fun h=>hnot (Finset.mem_filter.mpr ⟨hj,h⟩)
      simp [d,Nat.eq_zero_of_not_pos H]
    have HH:=reserved_quota_hall v m T τ hτ hPos hRank hTop hOld hStrong J0 (fun j hj=>(Finset.mem_filter.mp hj).2)
    change (∑ j∈J0,d j)≤∑ i:R,min (b i) (J0.card-(if ∃ h:i∈T,τ ⟨i,h⟩∈J0 then 1 else 0)) at HH
    let c (i:R):ℕ:=((Finset.univ : Finset A).filter fun p=>row p∈J0∧col p=i).card
    have HH0: (∑ j∈J0,d j)≤∑ i:R,min (b i) (c i) := by
      exact HH.trans_eq (Finset.sum_congr rfl (fun i _=>congrArg (min (b i)) (hCount J0 i).symm))
    have HB:(∑ i:R,min (b i) (c i))≤(∑ i∈S,b i)+(∑ i∈Finset.univ\S,c i) := by
      have Hdis:Disjoint (Finset.univ\S) S:=Finset.disjoint_left.mpr (fun i hi hj=>(Finset.mem_sdiff.mp hi).2 hj)
      have Hunion:(Finset.univ\S)∪S=Finset.univ:=by ext i;simp
      have Hsum:=Finset.sum_union (f:=fun i=>min (b i) (c i)) Hdis
      rw [Hunion] at Hsum
      rw [Hsum]
      have HL: (∑ i∈S,min (b i) (c i))≤∑ i∈S,b i:=Finset.sum_le_sum (fun i _=>min_le_left _ _)
      have HR: (∑ i∈Finset.univ\S,min (b i) (c i))≤∑ i∈Finset.univ\S,c i:=Finset.sum_le_sum (fun i _=>min_le_right _ _)
      omega
    let W:Finset A:=Finset.univ.filter fun p=>row p∈J0∧col p∉S
    have hWS:∀ p∈W,col p∈Finset.univ\S:=fun p hp=>Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2.2⟩
    have hWC:=Finset.card_eq_sum_card_fiberwise (f:=col) (s:=W) (t:=Finset.univ\S) hWS
    have HE:W.card=∑ i∈Finset.univ\S,c i := by
      rw [hWC]
      apply Finset.sum_congr rfl
      intro i hi
      have H:(W.filter fun p=>col p=i)=(Finset.univ.filter fun p:A=>row p∈J0∧col p=i) := by
        ext p
        simp only [W,Finset.mem_filter,Finset.mem_univ,true_and]
        constructor
        · rintro ⟨⟨h0,_⟩,h1⟩;exact ⟨h0,h1⟩
        · rintro ⟨h0,h1⟩;exact ⟨⟨h0,h1.symm ▸ (Finset.mem_sdiff.mp hi).2⟩,h1⟩
      rw [H]
    have hSub : W⊆Finset.univ.filter fun p:A=>row p∈J∧col p∉S := by
      intro p hp
      have H:row p∈J0∧col p∉S:=(Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hJ0 H.1,H.2⟩
    rw [hDem]
    exact HH0.trans (HB.trans (Nat.add_le_add_left (HE.symm ▸ Finset.card_le_card hSub) _))
  obtain ⟨X,hXR,hXC⟩:=FerrersVariableSlots.factor C R A row col d b hCut
  let M (i:R):Finset C:=(X.filter fun p=>col p=i).image row
  have hM (i:R) (j:C):j∈M i↔∃ p∈X,row p=j∧col p=i := by
    constructor
    · intro hj
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hj
      exact ⟨p,(Finset.mem_filter.mp hp).1,rfl,(Finset.mem_filter.mp hp).2⟩
    · rintro ⟨p,hp,rfl,hi⟩
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hi⟩,rfl⟩
  refine ⟨M,?_,?_,?_⟩
  · intro i
    exact Finset.card_image_le.trans (hXC i)
  · intro j
    have H:(Finset.univ.filter fun i:R=>j∈M i)=(X.filter fun p=>row p=j).image col := by
      ext i
      constructor
      · intro hi
        obtain ⟨p,hp,hpj,hpi⟩:=(hM i j).mp (Finset.mem_filter.mp hi).2
        exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hpj⟩,hpi⟩
      · intro hi
        obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hM (col p) j).mpr ⟨p,(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2,rfl⟩⟩
    have hInj:Set.InjOn col (↑(X.filter fun p=>row p=j):Set A) := by
      intro p hp z hz he
      exact Subtype.ext (Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hz).2.symm) he)
    rw [H,Finset.card_image_of_injOn hInj,hXR]
  · intro i hi
    obtain ⟨p,hp,hpj,hpi⟩:=(hM i.val (τ i)).mp hi
    have HE:(τ i,i.val)∈E := by
      have H:(p.val)=(τ i,i.val):=Prod.ext hpj hpi
      exact H ▸ p.property
    exact (hEdge (τ i) i.val).mp HE i.property rfl
end FerrersQuotaReserve

namespace FerrersQuotaReserve
open Classical
set_option maxHeartbeats 1500000 in
theorem prefix_card {r q:ℕ} (hq:q≤ r):
    ((Finset.univ : Finset (Fin r)).filter fun i=> i.val< q).card=q := by
  classical
  let T:=(Finset.univ : Finset (Fin r)).filter fun i=> i.val< q
  let e:T≃Fin q :=
    { toFun := fun i=>⟨i.val.val,(Finset.mem_filter.mp i.property).2⟩
      invFun := fun i=>⟨⟨i.val,i.isLt.trans_le hq⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩⟩
      left_inv := fun i=> Subtype.ext (Fin.ext rfl)
      right_inv := fun i=> Fin.ext rfl }
  have H:=Fintype.card_congr e
  rw [Fintype.card_coe,Fintype.card_fin] at H
  exact H
set_option maxHeartbeats 1500000 in
theorem ordered_quota_reserve_selection {r M:ℕ} (v:Fin r→ℕ) (m:Fin M→ℕ)
    (base q:ℕ) (hq:q≤ r) (hqM:base+q≤ M)
    (hv:∀ i j:Fin r,i.val≤ j.val→v j≤ v i)
    (hm:∀ i j:Fin M,base≤ i.val→i.val≤ j.val→m j≤ m i)
    (hBefore:∀ j:Fin M,j.val< base→m j=0)
    (hEligible:q≤(Finset.univ.filter fun i:Fin r=>0< v i).card) :
    ∃ (T:Finset (Fin r)) (τ:T→Fin M),T.card=q∧Function.Injective τ∧
      (∀ i∈T,0< v i) ∧ (∀ i:T,base≤(τ i).val∧(τ i).val< base+q) ∧
      (∀ z:ℕ,(T.filter fun i=> v i≤ z).card=T.card-(Finset.univ.filter fun i:Fin r=> z< v i).card) ∧
      ∀ z:ℕ,∀ i:T,v i.val≤ z → ∀ j:Fin M,(∀ k:T,v k.val≤ z→τ k≠j)→m j≤ m (τ i) := by
  classical
  let T:=(Finset.univ : Finset (Fin r)).filter fun i=> i.val< q
  let τ (i:T):Fin M:=⟨base+q-1-i.val.val,by have H: i.val.val< q:=(Finset.mem_filter.mp i.property).2;omega⟩
  have hτ (i:T):(τ i).val=base+q-1-i.val.val:=rfl
  have ht (i:T):i.val.val< q:=(Finset.mem_filter.mp i.property).2
  have hTc:T.card=q:=prefix_card hq
  have hPos (i:Fin r) (hi:i∈T):0< v i := by
    by_contra! h
    have H:(Finset.univ.filter fun k:Fin r=>0< v k)⊆(Finset.univ.filter fun k:Fin r=> k.val< i.val) := by
      intro k hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      by_contra! H0
      have H1:=hv i k H0
      have H2:0< v k:=(Finset.mem_filter.mp hk).2
      omega
    have H0:=Finset.card_le_card H
    rw [prefix_card i.isLt.le] at H0
    have H1:i.val< q:=(Finset.mem_filter.mp hi).2
    omega
  have hInj:Function.Injective τ := by
    intro i j h
    have HH:=congrArg Fin.val h
    rw [hτ,hτ] at HH
    exact Subtype.ext (Fin.ext (by have hi:=ht i;have hj:=ht j;omega))
  have hrank (z:ℕ):(T.filter fun i=> v i≤ z).card=T.card-(Finset.univ.filter fun i:Fin r=> z< v i).card := by
    let L:Finset (Fin r):=Finset.univ.filter fun i=> z< v i
    have H:T.filter (fun i=> v i≤ z)=T\L := by
      ext i
      simp [L,not_lt]
    rw [H]
    by_cases h:L⊆T
    · exact Finset.card_sdiff_of_subset h
    · have hEx:∃ i∈L,i∉T:=by
        by_contra! H
        exact h H
      obtain ⟨i,hi,hin⟩:=hEx
      have hI:q≤ i.val:=by simpa [T] using hin
      have HT:T⊆L := by
        intro j hj
        have hJ:j.val< q:=(Finset.mem_filter.mp hj).2
        have H:=hv j i (by omega)
        have H0:z< v i:=(Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
      rw [Finset.sdiff_eq_empty_iff_subset.mpr HT,Finset.card_empty,Nat.sub_eq_zero_of_le (Finset.card_le_card HT)]
  have hTop (z:ℕ) (i:T) (hi:v i.val≤ z) (j:Fin M) (hj:∀ k:T,v k.val≤ z→τ k≠j):m j≤ m (τ i) := by
    by_cases h:j.val< base
    · rw [hBefore j h];exact Nat.zero_le _
    · have H0:base≤(τ i).val:=by rw [hτ];have H:=ht i;omega
      by_cases h':(τ i).val≤ j.val
      · exact hm (τ i) j H0 h'
      · let k0:=base+q-1-j.val
        have hkq:k0< q:=by
          unfold k0
          have H:=ht i
          rw [hτ] at h'
          omega
        let k:Fin r:=⟨k0,hkq.trans_le hq⟩
        let k1:T:=⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hkq⟩⟩
        have hki:i.val.val≤ k.val := by
          change i.val.val≤ k0
          unfold k0
          rw [hτ] at h'
          have H:=ht i
          omega
        have hkv:v k≤ z:=(hv i.val k hki).trans hi
        have hke:τ k1=j := by
          apply Fin.ext
          rw [hτ]
          change base+q-1-k0=j.val
          unfold k0
          rw [hτ] at h'
          have H:=ht i
          omega
        exact False.elim (hj k1 hkv hke)
  exact ⟨T,τ,hTc,hInj,hPos,fun i=> by rw [hτ];have H:=ht i;omega,hrank,hTop⟩
end FerrersQuotaReserve
namespace FerrersQuotaReserve
open Classical
open SmallFerrersTwoVacancies
open FerrersExterior
variable {R C K : Type*} [Fintype R] [Fintype C] [Fintype K]
set_option maxHeartbeats 1500000 in
theorem quota_cuts_of_arm (P:R→Finset C) (allowed:K→Finset C)
    (f:R→K→C) (hf:Good P allowed f) (hRows:Fintype.card R≤ Fintype.card K)
    (hCommon:∀ j,cap allowed j< Fintype.card R→∀ i,j∈P i) (q:ℕ)
    (hStrong:∀ S:Finset R,Fintype.card K*Fintype.card R+q≤
      (Fintype.card K+1)*(Fintype.card R-S.card)+∑ j:C,min (cap allowed j+1) (degree P S j)) :
    let v (i:R):=(P i).card-Fintype.card K
    let m (j:C):=Fintype.card R-cap allowed j
    (∀ S:Finset R,∀ J:Finset C,(∑ j∈J,(m j-(Fintype.card R-S.card)))≤∑ i∈S,v i)∧
    (∀ S:Finset R,q+(∑ j:C,(m j-(Fintype.card R-S.card+1)))≤ Fintype.card R-S.card+(∑ i∈S,v i))∧
    q≤ Fintype.card R∧q≤(Finset.univ.filter fun i:R=>0< v i).card := by
  classical
  dsimp only
  let n:=Fintype.card K
  let r:=Fintype.card R
  let v (i:R):=(P i).card-n
  let m (j:C):=r-cap allowed j
  have hWidth (i:R):n≤(P i).card := by
    have H0:(Finset.univ.image (f i))⊆P i := by
      intro c hc
      obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hc
      exact (hf.1 i a).1
    have H1:=Finset.card_le_card H0
    rw [Finset.card_image_of_injective _ (hf.2.1 i),Finset.card_univ] at H1
    exact H1
  have hOld (S:Finset R):n*S.card≤∑ j:C,min (cap allowed j) (degree P S j) := by
    rw [←occ_sum f S]
    exact Finset.sum_le_sum (fun j _=> occ_bounds P allowed f hf S j)
  have hDegSum (S:Finset R):∑ j:C,degree P S j=∑ i∈S,(P i).card := by
    calc
      _ = ∑ j:C,∑ i∈S,(if j∈P i then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro j _
        unfold degree
        rw [Finset.card_filter]
      _ = ∑ i∈S,∑ j:C,(if j∈P i then 1 else 0 : ℕ) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        simp
  have hVSum (S:Finset R):∑ j:C,degree P S j=n*S.card+∑ i∈S,v i := by
    rw [hDegSum]
    calc
      _ = ∑ i∈S,(n+v i) := Finset.sum_congr rfl (fun i _=> by unfold v;have H:=hWidth i;omega)
      _ = _ := by rw [Finset.sum_add_distrib];simp [Nat.mul_comm]
  have hDef (S:Finset R) (j:C) (a:ℕ):
      min (cap allowed j+a) (degree P S j)+(m j-(r-S.card+a))=degree P S j := by
    have hS:S.card≤ r:=Finset.card_le_univ _
    by_cases H:cap allowed j< r
    · have hDeg:degree P S j=S.card := by
        unfold degree
        rw [Finset.filter_eq_self.mpr (fun i _=> hCommon j H i)]
      rw [hDeg]
      unfold m
      omega
    · have hDeg:degree P S j≤ S.card := Finset.card_filter_le _ _
      unfold m
      omega
  have hEq (S:Finset R) (a:ℕ):
      (∑ j:C,min (cap allowed j+a) (degree P S j))+(∑ j:C,(m j-(r-S.card+a)))=
        n*S.card+∑ i∈S,v i := by
    rw [←Finset.sum_add_distrib,←hVSum S]
    exact Finset.sum_congr rfl (fun j _=> hDef S j a)
  have hQuotaOld (S:Finset R) (J:Finset C):(∑ j∈J,(m j-(r-S.card)))≤∑ i∈S,v i := by
    have A:=hEq S 0
    simp only [Nat.add_zero] at A
    have B0:=hOld S
    have H:(∑ j∈J,(m j-(r-S.card)))≤∑ j:C,(m j-(r-S.card)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) (fun _ _ _=> Nat.zero_le _)
    omega
  have hQuotaStrong (S:Finset R):q+(∑ j:C,(m j-(r-S.card+1)))≤ r-S.card+∑ i∈S,v i := by
    have A:=hEq S 1
    have B0:=hStrong S
    change n*r+q≤(n+1)*(r-S.card)+∑ j:C,min (cap allowed j+1) (degree P S j) at B0
    have hS:S.card≤ r:=Finset.card_le_univ _
    have H:(n+1)*(r-S.card)+n*S.card=n*r+(r-S.card) := by
      rw [Nat.add_mul,one_mul]
      have HH:n*(r-S.card)+n*S.card=n*r:=by rw [←Nat.mul_add,Nat.sub_add_cancel hS]
      omega
    omega
  have hqR:q≤ r := by
    have H:=hQuotaStrong ∅
    simp at H
    omega
  let L:Finset R:=Finset.univ.filter fun i=> v i=0
  have hL:(∑ i∈L,v i)=0:=Finset.sum_eq_zero fun i hi=>(Finset.mem_filter.mp hi).2
  have H:=hQuotaStrong L
  rw [hL,Nat.add_zero] at H
  have hPos:(Finset.univ.filter fun i:R=>0< v i).card=r-L.card := by
    have H0:=Finset.card_filter_add_card_filter_not (s:=(Finset.univ:Finset R)) (fun i=> v i=0)
    change L.card+(Finset.univ.filter fun i=> v i≠0).card=r at H0
    simp only [←Nat.pos_iff_ne_zero] at H0
    omega
  refine ⟨hQuotaOld,hQuotaStrong,hqR,?_⟩
  change q≤(Finset.univ.filter fun i:R=>0<v i).card
  omega
end FerrersQuotaReserve

namespace FerrersQuotaReserve
open Classical
open FerrersExterior
open FerrersReachPalette
variable {R C : Type*} [Fintype R] [Fintype C]
set_option maxHeartbeats 1500000 in
theorem fill_reserved_vacancies (P:R→Finset C) (n:ℕ) (cap:C→ℕ)
    (hWidth:∀ i,n≤(P i).card) (hCommon:∀ j,cap j< Fintype.card R→∀ i,j∈P i)
    (T:Finset R) (τ:T→C) (hτ:Function.Injective τ) (hPos:∀ i∈T,n<(P i).card)
    (hUniv:∀ i:T,∀ k:R,τ i∈P k)
    (M:R→Finset C)
    (hMrow:∀ i,(M i).card≤((P i).card-n)-(if i∈T then 1 else 0))
    (hMcol:∀ j,(Finset.univ.filter fun i:R=> j∈M i).card=
       (Fintype.card R-cap j)-(if j∈T.attach.image τ then 1 else 0))
    (hMavoid:∀ i:T,τ i∉M i.val) :
    ∃ (E:Finset (R×C)) (u:R→Option C),
      (∀ p∈E,p.2∈P p.1)∧
      (∀ i,(E.filter fun p=> p.1=i).card=n)∧
      (∀ j,(E.filter fun p=> p.2=j).card≤ cap j)∧
      (∀ i j,u i=some j→j∈P i∧(i,j)∉E)∧
      (∀ i k j,u i=some j→u k=some j→i=k)∧(opEdges u).card=T.card := by
  classical
  let v (i:R):=(P i).card-n
  let m (j:C):=Fintype.card R-cap j
  let TC:=T.attach.image τ
  let V0 (i:R):Finset C:=if h:i∈T then insert (τ ⟨i,h⟩) (M i) else M i
  have hMphys (i:R) (j:C) (hj:j∈M i):j∈P i := by
    have H:0<(Finset.univ.filter fun i:R=> j∈M i).card:=Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
    rw [hMcol] at H
    exact hCommon j (by omega) i
  have hV0 (i:R):V0 i⊆P i := by
    intro j hj
    by_cases h:i∈T
    · have H:j∈insert (τ ⟨i,h⟩) (M i):=by simpa [V0,h] using hj
      rcases Finset.mem_insert.mp H with he|he
      · exact he.symm ▸ hUniv ⟨i,h⟩ i
      · exact hMphys i j he
    · exact hMphys i j (by simpa [V0,h] using hj)
  have hMc (i:R):M i⊆V0 i := by
    by_cases h:i∈T
    · intro j hj;simp [V0,h,hj]
    · simp [V0,h]
  have hV0c (i:R):(V0 i).card≤ v i := by
    have H:=hMrow i
    by_cases h:i∈T
    · rw [show V0 i=insert (τ ⟨i,h⟩) (M i) by simp [V0,h],Finset.card_insert_of_notMem (hMavoid ⟨i,h⟩)]
      have hp:0< v i:=by unfold v;have H0:=hPos i h;omega
      simp only [h,if_true] at H
      change (M i).card+1≤v i
      unfold v at hp ⊢
      omega
    · simpa [V0,h,v] using H
  have hVchoose (i:R):∃ V:Finset C,V0 i⊆V∧V⊆P i∧V.card=v i := by
    have H0:(P i\V0 i).card=(P i).card-(V0 i).card:=Finset.card_sdiff_of_subset (hV0 i)
    have H1:v i-(V0 i).card≤(P i\V0 i).card := by rw [H0];unfold v;omega
    obtain ⟨W,hW,hWc⟩:=Finset.exists_subset_card_eq H1
    have hDis:Disjoint (V0 i) W:=Finset.disjoint_left.mpr (fun j hj hk=>(Finset.mem_sdiff.mp (hW hk)).2 hj)
    refine ⟨V0 i∪W,Finset.subset_union_left,Finset.union_subset (hV0 i) (fun j hj=>(Finset.mem_sdiff.mp (hW hj)).1),?_⟩
    rw [Finset.card_union_of_disjoint hDis,hWc]
    have H:=hV0c i
    omega
  choose V hV using hVchoose
  let A (i:R):Finset C:=P i\V i
  have hAc (i:R):(A i).card=n := by
    unfold A
    rw [Finset.card_sdiff_of_subset (hV i).2.1,(hV i).2.2]
    have H:=hWidth i
    unfold v
    omega
  have hVcol (j:C):m j≤(Finset.univ.filter fun i:R=> j∈V i).card := by
    let B:=Finset.univ.filter fun i:R=> j∈M i
    let W:=Finset.univ.filter fun i:R=> j∈V i
    change m j≤W.card
    have hBW:B⊆W := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hV i).1 (hMc i (Finset.mem_filter.mp hi).2)⟩
    have H0:=hMcol j
    change B.card=m j-(if j∈TC then 1 else 0) at H0
    by_cases hj:j∈TC
    · obtain ⟨i,hi,he⟩:=Finset.mem_image.mp hj
      have hB:i.val∉B:=fun h=> hMavoid i (he.symm ▸ (Finset.mem_filter.mp h).2)
      have hW:i.val∈W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hV i.val).1 (by
        have H:j=τ i:=he.symm
        simp [V0,i.property,H])⟩
      have HH:insert i.val B⊆W:=Finset.insert_subset_iff.mpr ⟨hW,hBW⟩
      have HC:=Finset.card_le_card HH
      rw [Finset.card_insert_of_notMem hB] at HC
      simp [hj] at H0
      omega
    · have HC:=Finset.card_le_card hBW
      simp [hj] at H0
      omega
  have hAcol (j:C):(Finset.univ.filter fun i:R=> j∈A i).card≤ cap j := by
    by_cases H:cap j< Fintype.card R
    · have HE:(Finset.univ.filter fun i:R=> j∈A i)=(Finset.univ.filter fun i:R=> j∉V i) := by
        ext i
        simp [A,hCommon j H i]
      have hSum:=Finset.card_filter_add_card_filter_not (s:=(Finset.univ:Finset R)) (fun i=> j∈V i)
      have HV:=hVcol j
      simp only [Finset.card_univ] at hSum
      unfold m at HV
      rw [HE]
      omega
    · exact (Finset.card_le_univ _).trans (Nat.le_of_not_gt H)
  let E:Finset (R×C):=Finset.univ.filter fun p=> p.2∈A p.1
  let u (i:R):Option C:=if h:i∈T then some (τ ⟨i,h⟩) else none
  have hE (i:R) (j:C):(i,j)∈E↔j∈A i := by simp [E]
  have hER (i:R):(E.filter fun p=> p.1=i).card=n := by
    have H:(E.filter fun p=> p.1=i)=(A i).image fun j=>(i,j) := by
      ext p
      rcases p with ⟨x,j⟩
      simp only [Finset.mem_filter,hE,Finset.mem_image,Prod.mk.injEq]
      constructor
      · rintro ⟨h,rfl⟩;exact ⟨j,h,rfl,rfl⟩
      · rintro ⟨j',h,he,rfl⟩;exact ⟨he ▸ h,he.symm⟩
    rw [H,Finset.card_image_of_injective _ (fun x y h=> congrArg Prod.snd h),hAc]
  have hEC (j:C):(E.filter fun p=> p.2=j).card=(Finset.univ.filter fun i=> j∈A i).card := by
    have H:(E.filter fun p=> p.2=j)=(Finset.univ.filter fun i=> j∈A i).image fun i=>(i,j) := by
      ext p
      rcases p with ⟨i,x⟩
      simp only [Finset.mem_filter,hE,Finset.mem_image,Finset.mem_univ,true_and,Prod.mk.injEq]
      constructor
      · rintro ⟨h,rfl⟩;exact ⟨i,h,rfl,rfl⟩
      · rintro ⟨i',h,rfl,rfl⟩;exact ⟨h,rfl⟩
    rw [H,Finset.card_image_of_injective _ (fun x y h=> congrArg Prod.fst h)]
  have hu (i:R) (j:C):u i=some j↔∃ h:i∈T,τ ⟨i,h⟩=j := by
    by_cases h:i∈T <;> simp [u,h]
  refine ⟨E,u,?_,hER,?_,?_,?_,?_⟩
  · intro p hp
    exact (Finset.mem_sdiff.mp ((hE p.1 p.2).mp hp)).1
  · intro j
    rw [hEC]
    exact hAcol j
  · intro i j h
    obtain ⟨hi,hij⟩:=(hu i j).mp h
    refine ⟨hij ▸ hUniv ⟨i,hi⟩ i,?_⟩
    intro H
    have HV:j∈V i := (hV i).1 (by simp [V0,hi,←hij])
    exact (Finset.mem_sdiff.mp ((hE i j).mp H)).2 HV
  · intro i k j hi hk
    obtain ⟨h0,h1⟩:=(hu i j).mp hi
    obtain ⟨h2,h3⟩:=(hu k j).mp hk
    exact congrArg Subtype.val (hτ (h1.trans h3.symm))
  · rw [opEdges_card]
    congr 1
    ext i
    by_cases hi:i∈T <;> simp [u,hi]
end FerrersQuotaReserve
namespace FerrersQuotaReserve
open Classical
open SmallFerrersTwoVacancies
open FerrersExterior
open FerrersReachPalette
variable {K : Type*} [Fintype K]
set_option maxHeartbeats 1500000 in
theorem ordered_arm_aggregate_reserve {r M:ℕ} (P:Fin r → Finset (Fin M))
    (allowed:K → Finset (Fin M)) (f:Fin r → K → Fin M) (hf:Good P allowed f)
    (hRows:r≤ Fintype.card K) (base:ℕ) (hBase:base+Fintype.card K≤ M)
    (hPorder:∀ i j:Fin r,i.val≤ j.val → (P j).card≤(P i).card)
    (hCapOrder:∀ j k:Fin M,base≤ j.val → j.val≤ k.val → cap allowed j≤ cap allowed k)
    (hBefore:∀ j:Fin M,j.val< base → r≤ cap allowed j)
    (hCommon:∀ j,cap allowed j< r → ∀ i,j∈P i)
    (hPrefix:∀ j:Fin M,base≤ j.val → j.val< base+Fintype.card K → ∀ i,j∈P i)
    (q:ℕ)
    (hStrong:∀ S:Finset (Fin r),Fintype.card K*r+q≤
      (Fintype.card K+1)*(r-S.card)+∑ j:Fin M,min (cap allowed j+1) (degree P S j)) :
    ∃ (E:Finset (Fin r×Fin M)) (u:Fin r → Option (Fin M)),
      (∀ p∈E,p.2∈P p.1)∧
      (∀ i,(E.filter fun p=> p.1=i).card=Fintype.card K)∧
      (∀ j,(E.filter fun p=> p.2=j).card≤ cap allowed j)∧
      (∀ i j,u i=some j → j∈P i∧(i,j)∉E)∧
      (∀ i k j,u i=some j → u k=some j → i=k)∧(opEdges u).card=q := by
  classical
  let n:=Fintype.card K
  let v (i:Fin r):=(P i).card-n
  let m (j:Fin M):=r-cap allowed j
  have H:=quota_cuts_of_arm P allowed f hf (by simpa using hRows) (by simpa using hCommon) q (by simpa using hStrong)
  dsimp only at H
  simp only [Fintype.card_fin] at H
  obtain ⟨hOld,hNew,hqR,hElig⟩:=H
  obtain ⟨T,τ,hTc,hτ,hPos,hRange,hRank,hTop⟩:=
    ordered_quota_reserve_selection v m base q hqR (by omega)
      (fun i j he=> Nat.sub_le_sub_right (hPorder i j he) n)
      (fun j k hb h=> Nat.sub_le_sub_left (hCapOrder j k hb h) r)
      (fun j hj=> Nat.sub_eq_zero_of_le (hBefore j hj)) hElig
  have hOld' : ∀ S:Finset (Fin r),∀ J:Finset (Fin M),(∑ j∈J,(m j-(Fintype.card (Fin r)-S.card)))≤∑ i∈S,v i := by
    simpa [v,m] using hOld
  have hNew' : ∀ S:Finset (Fin r),T.card+(∑ j:Fin M,(m j-(Fintype.card (Fin r)-S.card+1)))≤
      Fintype.card (Fin r)-S.card+(∑ i∈S,v i) := by
    simpa [hTc,v,m] using hNew
  obtain ⟨V,hVr,hVc,hVa⟩:=reserve_quota_factor v m T τ hτ hPos hRank hTop hOld' hNew'
  have hWidth (i:Fin r):n≤(P i).card := by
    have H0:(Finset.univ.image (f i))⊆P i := by
      intro c hc
      obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hc
      exact (hf.1 i a).1
    have H1:=Finset.card_le_card H0
    rw [Finset.card_image_of_injective _ (hf.2.1 i),Finset.card_univ] at H1
    exact H1
  obtain ⟨E,u,hE,hEr,hEc,hu,hI,hCard⟩:=fill_reserved_vacancies P n (cap allowed) hWidth
    (by simpa using hCommon) T τ hτ (fun i hi=> by have H:=hPos i hi;unfold v at H;omega)
    (fun i k=> hPrefix (τ i) (hRange i).1 (by have H:=(hRange i).2;omega) k)
    V hVr (by simpa [m] using hVc) hVa
  refine ⟨E,u,hE,?_,?_,hu,hI,hCard.trans hTc⟩
  · intro i
    convert hEr i using 1 <;> congr 1 <;> ext p <;> simp
  · intro j
    convert hEc j using 1 <;> congr 1 <;> ext p <;> simp
end FerrersQuotaReserve

namespace FerrersMultiEdgeDetach
open Classical
variable {L C E : Type*} [Fintype L] [Fintype C] [Fintype E]
set_option maxHeartbeats 1500000 in
theorem detach_multiedges (row:E→L) (col:E→C) (r:ℕ)
    (hR:∀ l,(Finset.univ.filter fun p:E=>row p=l).card≤r)
    (hC:∀ j,(Finset.univ.filter fun p:E=>col p=j).card≤r) :
    ∃ t:E→Fin r,∀ p q,t p=t q→(row p=row q∨col p=col q)→p=q := by
  classical
  let m:=max (Fintype.card L) (Fintype.card C)
  let a:L↪Fin m := (Fintype.equivFin L).toEmbedding.trans (Fin.castLEEmb (le_max_left _ _))
  let b:C↪Fin m := (Fintype.equivFin C).toEmbedding.trans (Fin.castLEEmb (le_max_right _ _))
  let W (i j:Fin m):Finset E := Finset.univ.filter fun p=>a (row p)=i∧b (col p)=j
  let w (i j:Fin m):ℕ:=(W i j).card
  have hr (i:Fin m):∑ j,w i j≤r := by
    have H := Finset.card_eq_sum_card_fiberwise
      (f:=fun p:E=>b (col p)) (s:=Finset.univ.filter fun p=>a (row p)=i) (t:=Finset.univ) (by simp)
    rw [show (∑ j,w i j)=(Finset.univ.filter fun p:E=>a (row p)=i).card by simpa [w,W,Finset.filter_filter,and_assoc] using H.symm]
    by_cases h:∃ l,a l=i
    · obtain ⟨l,rfl⟩:=h
      simpa [a.injective.eq_iff] using hR l
    · have he:(Finset.univ.filter fun p:E=>a (row p)=i)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        exact h ⟨row p,(Finset.mem_filter.mp hp).2⟩
      simp [he]
  have hc (j:Fin m):∑ i,w i j≤r := by
    have H := Finset.card_eq_sum_card_fiberwise
      (f:=fun p:E=>a (row p)) (s:=Finset.univ.filter fun p=>b (col p)=j) (t:=Finset.univ) (by simp)
    rw [show (∑ i,w i j)=(Finset.univ.filter fun p:E=>b (col p)=j).card by simpa [w,W,Finset.filter_filter,and_assoc,and_comm,and_left_comm] using H.symm]
    by_cases h:∃ l,b l=j
    · obtain ⟨l,rfl⟩:=h
      simpa [b.injective.eq_iff] using hC l
    · have he:(Finset.univ.filter fun p:E=>b (col p)=j)=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        exact h ⟨col p,(Finset.mem_filter.mp hp).2⟩
      simp [he]
  obtain ⟨f,hf,hw⟩:=FerrersArmRegular.subregular_slots w hr hc
  let Slots (i j:Fin m):Finset (Fin r):=Finset.univ.filter fun s=>f s i=j
  have hcard (i j:Fin m):Fintype.card (W i j)≤Fintype.card (Slots i j) := by
    rw [Fintype.card_coe,Fintype.card_coe]
    exact hw i j
  let emb (i j:Fin m):W i j↪Slots i j :=
    (Fintype.equivFin (W i j)).toEmbedding.trans
      ((Fin.castLEEmb (hcard i j)).trans (Fintype.equivFin (Slots i j)).symm.toEmbedding)
  let pW (p:E):W (a (row p)) (b (col p)):=⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,rfl⟩⟩
  let t (p:E):Fin r:=(emb _ _ (pW p)).val
  have ht (p:E):f (t p) (a (row p))=b (col p) := (Finset.mem_filter.mp (emb _ _ (pW p)).property).2
  have tAt (p:E) (i j:Fin m) (hi:a (row p)=i) (hj:b (col p)=j):
      t p=(emb i j ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hj⟩⟩).val := by
    subst i
    subst j
    rfl
  have hPair (p q:E) (h:t p=t q) (hr:row p=row q) (hc:col p=col q):p=q := by
    let i:=a (row p)
    let j:=b (col p)
    have hri:a (row q)=i:=congrArg a hr.symm
    have hcj:b (col q)=j:=congrArg b hc.symm
    let p0:W i j:=pW p
    let q0:W i j:=⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hri,hcj⟩⟩
    have hp:t p=(emb i j p0).val:=rfl
    have hq:t q=(emb i j q0).val:=tAt q i j hri hcj
    exact congrArg Subtype.val ((emb i j).injective (Subtype.ext (hp.symm.trans (h.trans hq))))
  refine ⟨t,?_⟩
  intro p q hh h
  rcases h with hr|hc
  · have H:b (col p)=b (col q):= (ht p).symm.trans (by rw [hh,hr];exact ht q)
    exact hPair p q hh hr (b.injective H)
  · have H:a (row p)=a (row q):=(hf (t p)).1 ((ht p).trans ((congrArg b hc).trans (hh.symm ▸ (ht q).symm)))
    exact hPair p q hh (a.injective H) hc
end FerrersMultiEdgeDetach

namespace FerrersDisjointForbidden
open Classical
open SmallFerrersTwoVacancies
open FerrersMultiEdgeDetach
variable {R C K : Type*} [Fintype R] [Fintype C] [Fintype K]
set_option maxHeartbeats 1500000 in
theorem color_old_disjoint_forbidden (P:R→Finset C) (allowed:K→Finset C) (E:Finset (R×C))
    (hPhys:∀ p∈E,p.2∈P p.1)
    (hR:∀ i,(E.filter fun p=>p.1=i).card=Fintype.card K)
    (F:Finset K) (bad:F→C)
    (hC:∀ j,(E.filter fun p=>p.2=j).card+(Finset.univ.filter fun a:F=>bad a=j).card≤Fintype.card K)
    (hAllow:∀ a j,j∈allowed a↔∀ h:a∈F,bad ⟨a,h⟩≠j) :
    ∃ f:R→K→C,Good P allowed f∧∀ i j,(∃ a,f i a=j)↔(i,j)∈E := by
  classical
  let n:=Fintype.card K
  let E0:=↥E⊕↥F
  let row : E0 → R⊕Unit := fun p=>match p with
    | Sum.inl p => Sum.inl p.val.1
    | Sum.inr _ => Sum.inr ()
  let col : E0 → C := fun p=>match p with
    | Sum.inl p => p.val.2
    | Sum.inr a => bad a
  have fiberR (i:R):(Finset.univ.filter fun p:E=>p.val.1=i).card=(E.filter fun p=>p.1=i).card := by
    have H:(Finset.univ.filter fun p:E=>p.val.1=i).image Subtype.val=E.filter fun p=>p.1=i := by
      ext p
      constructor
      · intro hp
        obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr ⟨q.property,(Finset.mem_filter.mp hq).2⟩
      · intro hp
        exact Finset.mem_image.mpr ⟨⟨p,(Finset.mem_filter.mp hp).1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩,rfl⟩
    rw [←H,Finset.card_image_of_injective _ Subtype.val_injective]
  have fiberC (j:C):(Finset.univ.filter fun p:E=>p.val.2=j).card=(E.filter fun p=>p.2=j).card := by
    have H:(Finset.univ.filter fun p:E=>p.val.2=j).image Subtype.val=E.filter fun p=>p.2=j := by
      ext p
      constructor
      · intro hp
        obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr ⟨q.property,(Finset.mem_filter.mp hq).2⟩
      · intro hp
        exact Finset.mem_image.mpr ⟨⟨p,(Finset.mem_filter.mp hp).1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩,rfl⟩
    rw [←H,Finset.card_image_of_injective _ Subtype.val_injective]
  have hR0 (i:R⊕Unit):(Finset.univ.filter fun p:E0=>row p=i).card≤n := by
    cases i with
    |inl r=>
      have H:(Finset.univ.filter fun p:E0=>row p=Sum.inl r)=(Finset.univ.filter fun p:E=>p.val.1=r).image Sum.inl := by
        ext p
        cases p with
        | inl p=>
          constructor
          · intro hp
            have H0:(p.val).1=r:=Sum.inl.inj (Finset.mem_filter.mp hp).2
            exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,H0⟩,rfl⟩
          · intro hp
            obtain ⟨k,hk,he⟩:=Finset.mem_image.mp hp
            have H0:k=p:=Sum.inl.inj he
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg Sum.inl (H0 ▸ (Finset.mem_filter.mp hk).2)⟩
        | inr p=>simp [row]
      rw [H,Finset.card_image_of_injective _ Sum.inl_injective,fiberR,hR]
    |inr z=>
      cases z
      have H:(Finset.univ.filter fun p:E0=>row p=Sum.inr ())=(Finset.univ : Finset F).image Sum.inr := by
        ext p
        cases p <;> simp [row]
      rw [H,Finset.card_image_of_injective _ Sum.inr_injective,Finset.card_univ,Fintype.card_coe]
      exact Finset.card_le_univ _
  have hC0 (j:C):(Finset.univ.filter fun p:E0=>col p=j).card≤n := by
    let L0:Finset E0:=(Finset.univ.filter fun p:E=>p.val.2=j).image Sum.inl
    let R0:Finset E0:=(Finset.univ.filter fun a:F=>bad a=j).image Sum.inr
    have H:(Finset.univ.filter fun p:E0=>col p=j)=L0∪R0 := by
      ext p
      cases p with
      |inl p=>
        constructor
        · intro hp
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩,rfl⟩))
        · intro hp
          rcases Finset.mem_union.mp hp with hi|hr
          · obtain ⟨k,hk,he⟩:=Finset.mem_image.mp hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Sum.inl.inj he) ▸ (Finset.mem_filter.mp hk).2⟩
          · obtain ⟨k,hk,he⟩:=Finset.mem_image.mp hr
            contradiction
      |inr a=>
        constructor
        · intro hp
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩,rfl⟩))
        · intro hp
          rcases Finset.mem_union.mp hp with hl|hi
          · obtain ⟨k,hk,he⟩:=Finset.mem_image.mp hl
            contradiction
          · obtain ⟨k,hk,he⟩:=Finset.mem_image.mp hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Sum.inr.inj he) ▸ (Finset.mem_filter.mp hk).2⟩
    have hDis:Disjoint L0 R0:=Finset.disjoint_left.mpr (fun x hx hy=>by
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
      obtain ⟨a,ha,he⟩:=Finset.mem_image.mp hy
      contradiction)
    rw [H,Finset.card_union_of_disjoint hDis]
    unfold L0 R0
    rw [Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_image_of_injective _ Sum.inr_injective,fiberC]
    exact hC j
  obtain ⟨t,ht⟩:=detach_multiedges row col n (by intro i;convert hR0 i using 1 <;> congr 1 <;> ext p <;> simp) (by intro j;convert hC0 j using 1 <;> congr 1 <;> ext p <;> simp)
  let slot (a:F):Fin n:=t (Sum.inr a)
  have hslot:Function.Injective slot := fun a b h=>Sum.inr.inj (ht (Sum.inr a) (Sum.inr b) h (Or.inl rfl))
  let rel (s:Fin n) (a:K):Prop:=∀ j:F,slot j=s→j.val=a
  letI : DecidableRel rel:=fun s a=>Classical.propDecidable _
  have hHall (S:Finset (Fin n)):S.card≤(Finset.univ.filter fun a:K=>∃ s∈S,rel s a).card := by
    let N := Finset.univ.filter fun a:K=>∃ s∈S,rel s a
    change S.card≤N.card
    by_cases H:∃ s∈S,∀ j:F,slot j≠s
    · obtain ⟨s,hs,h⟩:=H
      have H0:N=Finset.univ:=Finset.filter_eq_self.mpr (fun a _=>⟨s,hs,fun j he=>False.elim (h j he)⟩)
      rw [H0,Finset.card_univ]
      exact (Finset.card_le_univ S).trans_eq (by simp [n])
    · push_neg at H
      let S0:=(F.attach.filter fun j=>slot j∈S)
      have HS:S0.image slot=S := by
        ext s
        constructor
        · intro hs
          obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hs
          exact (Finset.mem_filter.mp hj).2
        · intro hs
          obtain ⟨j,hj⟩:=H s hs
          exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hj.symm ▸ hs⟩,hj⟩
      have HN:S0.image Subtype.val⊆N := by
        intro a ha
        obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,slot j,(Finset.mem_filter.mp hj).2,fun k h=>congrArg Subtype.val (hslot h)⟩
      rw [←HS,Finset.card_image_of_injective _ hslot]
      exact (Finset.card_image_of_injective _ Subtype.val_injective).ge.trans (Finset.card_le_card HN)
  obtain ⟨τ,hτ,hτR⟩:=(Fintype.all_card_le_filter_rel_iff_exists_injective rel).mp (by
    intro S
    convert hHall S using 1 <;> congr 1 <;> apply Finset.filter_congr_decidable)
  let pUp (p:E):E0:=Sum.inl p
  have hAllowed (p:E):p.val.2∈allowed (τ (t (pUp p))) := by
    apply (hAllow _ _).mpr
    intro h he
    let a:F:=⟨τ (t (pUp p)),h⟩
    have H0:a.val=τ (slot a):=hτR (slot a) a rfl
    have H1:slot a=t (pUp p):=hτ H0.symm
    have H2:=ht (Sum.inr a) (pUp p) H1 (Or.inr he)
    contradiction
  have hRow (i:R) (a:K):∃ p:E,p.val.1=i∧τ (t (pUp p))=a := by
    let S:=E.filter fun p=>p.1=i
    let w (p:S):K := τ (t (pUp ⟨p.val,(Finset.mem_filter.mp p.property).1⟩))
    have hw:Function.Injective w := by
      intro p q he
      have H:=ht (pUp ⟨p.val,(Finset.mem_filter.mp p.property).1⟩) (pUp ⟨q.val,(Finset.mem_filter.mp q.property).1⟩)
        (hτ he) (Or.inl (congrArg Sum.inl ((Finset.mem_filter.mp p.property).2.trans (Finset.mem_filter.mp q.property).2.symm)))
      exact Subtype.ext (congrArg (fun p:E=>p.val) (Sum.inl.inj H))
    have hcard:Fintype.card S=Fintype.card K:=by rw [Fintype.card_coe];exact hR i
    obtain ⟨p,hp⟩:=((Fintype.bijective_iff_injective_and_card w).mpr ⟨hw,hcard⟩).2 a
    exact ⟨⟨p.val,(Finset.mem_filter.mp p.property).1⟩,(Finset.mem_filter.mp p.property).2,hp⟩
  choose v hv using hRow
  let f (i:R) (a:K):=(v i a).val.2
  have hE (i:R) (a:K):(i,f i a)∈E := by
    have H:(v i a).val=(i,f i a):=Prod.ext (hv i a).1 rfl
    exact H ▸ (v i a).property
  have hf:Good P allowed f := by
    refine ⟨?_,?_,?_⟩
    · intro i a
      refine ⟨hPhys (i,f i a) (hE i a),?_⟩
      have H:=hAllowed (v i a)
      rw [(hv i a).2] at H
      exact H
    · intro i a b h
      have H:(v i a).val=(v i b).val:=Prod.ext ((hv i a).1.trans (hv i b).1.symm) h
      exact (hv i a).2.symm.trans (congrArg (fun p:E=>τ (t (pUp p))) (Subtype.ext H) |>.trans (hv i b).2)
    · intro a i j h
      change f i a=f j a at h
      have H:=ht (pUp (v i a)) (pUp (v j a)) (hτ ((hv i a).2.trans (hv j a).2.symm)) (Or.inr h)
      exact (hv i a).1.symm.trans ((congrArg (fun p:E=>p.val.1) (Sum.inl.inj H)).trans (hv j a).1)
  refine ⟨f,hf,?_⟩
  intro i j
  constructor
  · rintro ⟨a,rfl⟩;exact hE i a
  · intro h
    let p:E:=⟨(i,j),h⟩
    have H:=ht (pUp (v i (τ (t (pUp p))))) (pUp p) (hτ (hv i (τ (t (pUp p)))).2) (Or.inl (congrArg Sum.inl (hv i (τ (t (pUp p)))).1))
    exact ⟨τ (t (pUp p)),congrArg (fun p:E=>p.val.2) (Sum.inl.inj H)⟩
end FerrersDisjointForbidden


open Classical
namespace FerrersArmConversion
variable {K C : Type*} [Fintype K] [Fintype C]
set_option maxHeartbeats 1500000 in
theorem palette_interface (A : K → Finset C)
    (h : ∀ a : K, ∀ j k : C, j ∉ A a → k ∉ A a → j = k) :
    ∃ (F : Finset K) (bad : F → C),
      (∀ a j, j ∈ A a ↔ ∀ ha : a ∈ F, bad ⟨a, ha⟩ ≠ j) ∧
      (∀ j, (Finset.univ.filter (fun a : K => j ∈ A a)).card +
            (Finset.univ.filter (fun a : F => bad a = j)).card = Fintype.card K) := by
  classical
  let F : Finset K := Finset.univ.filter (fun a => ∃ j : C, j ∉ A a)
  have ex (a : F) : ∃ j : C, j ∉ A a.val := (Finset.mem_filter.mp a.property).2
  choose bad hb using ex
  have ha (a : K) (j : C) : j ∈ A a ↔ ∀ hx : a ∈ F, bad ⟨a,hx⟩ ≠ j := by
    constructor
    · intro hj hx he
      exact hb ⟨a,hx⟩ (he ▸ hj)
    · intro hx
      by_contra hn
      have hf : a ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hn⟩
      exact hx hf (h a _ j (hb ⟨a,hf⟩) hn)
  refine ⟨F,bad,ha,?_⟩
  intro j
  have eqS : (Finset.univ.filter (fun a : F => bad a = j)).image Subtype.val =
      Finset.univ.filter (fun a : K => j ∉ A a) := by
    ext a
    constructor
    · intro hx
      obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb').2 ▸ hb b⟩
    · intro hx
      have hn := (Finset.mem_filter.mp hx).2
      have hf : a ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hn⟩
      exact Finset.mem_image.mpr ⟨⟨a,hf⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h a _ j (hb ⟨a,hf⟩) hn⟩, rfl⟩
  have hc := congrArg Finset.card eqS
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
  rw [hc]
  exact Finset.card_filter_add_card_filter_not _
end FerrersArmConversion

namespace FerrersQuotaReserve
open Classical
open SmallFerrersTwoVacancies
open FerrersExterior
open FerrersReachPalette
open FerrersDisjointForbidden
variable {K : Type*} [Fintype K]
set_option maxHeartbeats 1500000 in
theorem ordered_arm_disjoint_forbidden {r M:ℕ} (P:Fin r → Finset (Fin M))
    (allowed:K → Finset (Fin M)) (f:Fin r → K → Fin M) (hf:Good P allowed f)
    (hRows:r ≤ Fintype.card K) (base:ℕ) (hBase:base+Fintype.card K ≤ M)
    (hPorder:∀ i j:Fin r,i.val ≤ j.val → (P j).card ≤ (P i).card)
    (hCapOrder:∀ j k:Fin M,base ≤ j.val → j.val ≤ k.val → cap allowed j ≤ cap allowed k)
    (hBefore:∀ j:Fin M,j.val < base → r ≤ cap allowed j)
    (hCommon:∀ j,cap allowed j < r → ∀ i,j∈P i)
    (hPrefix:∀ j:Fin M,base ≤ j.val → j.val < base+Fintype.card K → ∀ i,j∈P i)
    (q:ℕ)
    (hStrong:∀ S:Finset (Fin r),Fintype.card K*r+q ≤ 
      (Fintype.card K+1)*(r-S.card)+∑ j:Fin M,min (cap allowed j+1) (degree P S j))
    (hUnique:∀ a j k,j ∉ allowed a → k ∉ allowed a → j=k) :
    ∃ (g:Fin r → K → Fin M) (u:Fin r → Option (Fin M)),Good P allowed g∧(∀ i k j,u i=some j → u k=some j → i=k)∧(∀ i j,u i=some j → Vacant P g i j)∧(opEdges u).card=q := by
  classical
  obtain ⟨E,u,hE,hEr,hEc,hu,hI,hCard⟩:=ordered_arm_aggregate_reserve P allowed f hf hRows base hBase hPorder hCapOrder hBefore hCommon hPrefix q hStrong
  obtain ⟨F,bad,hAllow,hCount⟩ := FerrersArmConversion.palette_interface allowed hUnique
  have hc (j : Fin M) : (E.filter fun p => p.2=j).card + (Finset.univ.filter fun a:F => bad a=j).card  ≤  Fintype.card K := by
    have H : (E.filter fun p => p.2=j).card ≤ cap allowed j := by
      convert hEc j using 1 <;> congr 1 <;> apply Finset.filter_congr_decidable
    have HH : cap allowed j + (Finset.univ.filter fun a:F => bad a=j).card = Fintype.card K := by
      unfold cap
      convert hCount j using 1 <;> congr 1 <;> congr 1 <;> ext x <;> simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact (Nat.add_le_add_right H _).trans_eq HH
  obtain ⟨g,hg,hgE⟩:=color_old_disjoint_forbidden P allowed E hE (fun i => by
    convert hEr i using 1 <;> congr 1 <;> apply Finset.filter_congr_decidable) F bad (fun j => by
    convert hc j using 1 <;> congr 1 <;> congr 1 <;> apply Finset.filter_congr_decidable) hAllow
  refine ⟨g,u,hg,hI,?_,hCard⟩
  intro i j h
  have H:=hu i j h
  exact ⟨H.1,fun a ha=>H.2 ((hgE i j).mp ⟨a,ha⟩)⟩
end FerrersQuotaReserve
namespace FerrersFirst4
open Classical
set_option maxHeartbeats 1500000 in
theorem alpha_step_mono (D : YoungDiagram) (n : ℕ) : alpha D n ≤ alpha D (n+1) :=
  (Nat.le_add_right _ _).trans (alpha_greedy D n)
noncomputable def delta (D : YoungDiagram) (i : ℕ) := alpha D (i+1)-alpha D i

end FerrersFirst4
namespace FerrersFirst4
open Classical
set_option maxHeartbeats 1500000 in
theorem stable_row_prefix {D : YoungDiagram} {S : Finset D.cells} (hS : Stable S) (r : ℕ) :
    (S.filter fun x=>x.val.1 < r).card ≤ r := by
  classical
  let A := S.filter fun x=>x.val.1 < r
  let f (x : A) : Fin r := ⟨x.val.val.1,(Finset.mem_filter.mp x.property).2⟩
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (hS.1 x.val (Finset.mem_filter.mp x.property).1 y.val
      (Finset.mem_filter.mp y.property).1 (congrArg Fin.val he))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hf
set_option maxHeartbeats 1500000 in
theorem stable_col_prefix {D : YoungDiagram} {S : Finset D.cells} (hS : Stable S) (c : ℕ) :
    (S.filter fun x=>x.val.2 < c).card ≤ c := by
  classical
  let A := S.filter fun x=>x.val.2 < c
  let f (x : A) : Fin c := ⟨x.val.val.2,(Finset.mem_filter.mp x.property).2⟩
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (hS.2 x.val (Finset.mem_filter.mp x.property).1 y.val
      (Finset.mem_filter.mp y.property).1 (congrArg Fin.val he))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hf
set_option maxHeartbeats 1500000 in
theorem stable_row_prefix_full {D : YoungDiagram} {S : Finset D.cells} (hS : Stable S) (r : ℕ)
    (hcard : (S.filter fun x=>x.val.1 < r).card=r) :
    ∀ a < r,∃ x∈S,x.val.1=a := by
  classical
  let A := S.filter fun x=>x.val.1 < r
  let f (x : A) : Fin r := ⟨x.val.val.1,(Finset.mem_filter.mp x.property).2⟩
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (hS.1 x.val (Finset.mem_filter.mp x.property).1 y.val
      (Finset.mem_filter.mp y.property).1 (congrArg Fin.val he))
  have hs : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf,by simpa only [Fintype.card_coe,Fintype.card_fin] using hcard⟩).2
  intro a ha
  obtain ⟨x,hx⟩ := hs ⟨a,ha⟩
  exact ⟨x.val,(Finset.mem_filter.mp x.property).1,congrArg Fin.val hx⟩
set_option maxHeartbeats 1500000 in
theorem stable_col_prefix_full {D : YoungDiagram} {S : Finset D.cells} (hS : Stable S) (c : ℕ)
    (hcard : (S.filter fun x=>x.val.2 < c).card=c) :
    ∀ b < c,∃ x∈S,x.val.2=b := by
  classical
  let A := S.filter fun x=>x.val.2 < c
  let f (x : A) : Fin c := ⟨x.val.val.2,(Finset.mem_filter.mp x.property).2⟩
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (hS.2 x.val (Finset.mem_filter.mp x.property).1 y.val
      (Finset.mem_filter.mp y.property).1 (congrArg Fin.val he))
  have hs : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf,by simpa only [Fintype.card_coe,Fintype.card_fin] using hcard⟩).2
  intro b hb
  obtain ⟨x,hx⟩ := hs ⟨b,hb⟩
  exact ⟨x.val,(Finset.mem_filter.mp x.property).1,congrArg Fin.val hx⟩
set_option maxHeartbeats 1500000 in
theorem filter_family_card {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : FamilyGood F) (P : D.cells → Prop) [DecidablePred P] :
    ((Finset.univ.biUnion F).filter P).card=∑ i,((F i).filter P).card := by
  classical
  let G (i : Fin n) := (F i).filter P
  have he : (Finset.univ.biUnion F).filter P=Finset.univ.biUnion G := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_biUnion,Finset.mem_univ,true_and,G]
    constructor
    · rintro ⟨⟨i,hi⟩,hp⟩
      exact ⟨i,hi,hp⟩
    · rintro ⟨i,hi,hp⟩
      exact ⟨⟨i,hi⟩,hp⟩
  have hd : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint G := by
    intro i hi j hj hne
    exact (hF.2 i j hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [he,Finset.card_biUnion hd]
set_option maxHeartbeats 1500000 in
theorem each_eq_of_sum {n r : ℕ} (f : Fin n → ℕ)
    (h : ∀ i,f i ≤ r) (hs : ∑ i,f i=n*r) : ∀ i,f i=r := by
  intro i
  by_contra hn
  have hi : f i < r := lt_of_le_of_ne (h i) hn
  have H : ∑ i,f i  <  ∑ _ : Fin n,r :=
    Finset.sum_lt_sum (fun j _=>h j) ⟨i,Finset.mem_univ _,hi⟩
  simp [hs] at H
set_option maxHeartbeats 1500000 in
theorem tight_cut_structure {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : FamilyGood F) (hopt : familySize F=alpha D n) {r c : ℕ}
    (ht : alpha D n=n*(r+c)+(corner D r c).card) :
    corner D r c ⊆ Finset.univ.biUnion F ∧
    (∀ x∈Finset.univ.biUnion F, r ≤ x.val.1 ∨ c ≤ x.val.2) ∧
    (∀ i : Fin n,∀ a < r,∃ x∈F i,x.val.1=a) ∧
    (∀ i : Fin n,∀ b < c,∃ x∈F i,x.val.2=b) := by
  classical
  let U := Finset.univ.biUnion F
  let A := U.filter fun x=>x.val.1 < r
  let B := U.filter fun x=>x.val.2 < c
  let E := U.filter fun x=>r ≤ x.val.1 ∧ c ≤ x.val.2
  have hU : U.card=n*(r+c)+(corner D r c).card := by
    rw [show U.card=familySize F by simpa [familySize] using family_card_union F hF Finset.univ,hopt,ht]
  have hCover : (A∪B)∪E=U := by
    ext x
    simp only [A,B,E,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro ((⟨hx,_⟩|⟨hx,_⟩)|⟨hx,_,_⟩) <;> exact hx
    · intro hx
      by_cases hr : x.val.1 < r
      · exact Or.inl (Or.inl ⟨hx,hr⟩)
      · by_cases hc : x.val.2 < c
        · exact Or.inl (Or.inr ⟨hx,hc⟩)
        · exact Or.inr ⟨hx,by omega,by omega⟩
  have hd : Disjoint (A∪B) E := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have H := (Finset.mem_filter.mp hy).2
    rcases Finset.mem_union.mp hx with hx|hx
    · have H' := (Finset.mem_filter.mp hx).2
      omega
    · have H' := (Finset.mem_filter.mp hx).2
      omega
  have hCount : U.card+(A∩B).card=A.card+B.card+E.card := by
    rw [←hCover,Finset.card_union_of_disjoint hd]
    have H := Finset.card_union_add_card_inter A B
    omega
  have hAeq : A.card=∑ i,((F i).filter fun x=>x.val.1 < r).card := filter_family_card hF _
  have hBeq : B.card=∑ i,((F i).filter fun x=>x.val.2 < c).card := filter_family_card hF _
  have hA : A.card ≤ n*r := by
    rw [hAeq]
    calc
      _  ≤  ∑ _ : Fin n,r := Finset.sum_le_sum (fun i _=>stable_row_prefix (hF.1 i) r)
      _= _ := by simp
  have hB : B.card ≤ n*c := by
    rw [hBeq]
    calc
      _  ≤  ∑ _ : Fin n,c := Finset.sum_le_sum (fun i _=>stable_col_prefix (hF.1 i) c)
      _= _ := by simp
  have hEsub : E⊆corner D r c := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩
  have hE := Finset.card_le_card hEsub
  have hAE : A.card=n*r := by rw [Nat.mul_add] at hU;omega
  have hBE : B.card=n*c := by rw [Nat.mul_add] at hU;omega
  have hEE : E.card=(corner D r c).card := by rw [Nat.mul_add] at hU;omega
  have hI : (A∩B).card=0 := by rw [Nat.mul_add] at hU;omega
  have hEeq : E=corner D r c := Finset.eq_of_subset_of_card_le hEsub hEE.ge
  refine ⟨?_,?_,?_,?_⟩
  · rw [←hEeq]
    exact Finset.filter_subset _ _
  · intro x hx
    by_contra! h
    have hmem : x∈A∩B := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hx,h.1⟩,
      Finset.mem_filter.mpr ⟨hx,h.2⟩⟩
    exact (Finset.notMem_empty x) ((Finset.card_eq_zero.mp hI) ▸ hmem)
  · intro i
    have H := each_eq_of_sum (fun i=>((F i).filter fun x=>x.val.1 < r).card)
      (fun i=>stable_row_prefix (hF.1 i) r) (hAeq.symm.trans hAE)
    exact stable_row_prefix_full (hF.1 i) r (H i)
  · intro i
    have H := each_eq_of_sum (fun i=>((F i).filter fun x=>x.val.2 < c).card)
      (fun i=>stable_col_prefix (hF.1 i) c) (hBeq.symm.trans hBE)
    exact stable_col_prefix_full (hF.1 i) c (H i)
end FerrersFirst4

namespace FerrersFirst4
open Classical
def Covered {D : YoungDiagram} (R C : Finset (Fin (axisN D))) (x : D.cells) : Prop :=
  rowIndex x∈R ∨ colIndex x∈C
set_option maxHeartbeats 1500000 in
theorem inside_card_bound {D : YoungDiagram} {S : Finset D.cells}
    (hS : Stable S) (R C : Finset (Fin (axisN D))) :
    (S.filter (Covered R C)).card ≤ R.card+C.card := by
  classical
  let A := S.filter fun x=>rowIndex x∈R
  let B := S.filter fun x=>colIndex x∈C
  have he : S.filter (Covered R C)=A∪B := by
    ext x
    simp [Covered,A,B,and_or_left]
  rw [he]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (stable_row_subset_bound hS R)
    (stable_col_subset_bound hS C))

end FerrersFirst4

namespace FerrersFirst4
open Classical
set_option maxHeartbeats 1500000 in
theorem generic_cap_one_stable {D : YoungDiagram} {A : Finset D.cells} (S : Finset A)
    (hS : FerrersGeneric.DegreeCap A (axisN D) (fun x=>rowIndex x.val) (fun x=>colIndex x.val) S 1) :
    Stable (S.image Subtype.val) := by
  classical
  constructor
  · intro x hx y hy he
    obtain ⟨x',hx',rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y',hy',rfl⟩ := Finset.mem_image.mp hy
    by_contra hn
    have H : x' ≠ y' := fun h=>hn (congrArg Subtype.val h)
    have hsub : ({x',y'}:Finset A)⊆S.filter (fun z=>rowIndex z.val=rowIndex x'.val) := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact Finset.mem_filter.mpr ⟨hx',rfl⟩
      · exact Finset.mem_filter.mpr ⟨hy',Fin.ext he.symm⟩
    have H' := Finset.card_le_card hsub
    rw [Finset.card_pair H] at H'
    have hcap := hS.1 (rowIndex x'.val)
    change (S.filter fun z=>rowIndex z.val=rowIndex x'.val).card ≤ 1 at hcap
    omega
  · intro x hx y hy he
    obtain ⟨x',hx',rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y',hy',rfl⟩ := Finset.mem_image.mp hy
    by_contra hn
    have H : x' ≠ y' := fun h=>hn (congrArg Subtype.val h)
    have hsub : ({x',y'}:Finset A)⊆S.filter (fun z=>colIndex z.val=colIndex x'.val) := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact Finset.mem_filter.mpr ⟨hx',rfl⟩
      · exact Finset.mem_filter.mpr ⟨hy',Fin.ext he.symm⟩
    have H' := Finset.card_le_card hsub
    rw [Finset.card_pair H] at H'
    have hcap := hS.2 (colIndex x'.val)
    change (S.filter fun z=>colIndex z.val=colIndex x'.val).card ≤ 1 at hcap
    omega
set_option maxHeartbeats 1500000 in
theorem residual_min_vertex_cover {D : YoungDiagram} (A T : Finset D.cells)
    (hT : Stable T) (hTA : T⊆A)
    (hmax : ∀ S : Finset D.cells,Stable S → S⊆A → S.card ≤ T.card) :
    ∃ R C : Finset (Fin (axisN D)),R.card+C.card=T.card ∧ ∀ x∈A,Covered R C x := by
  classical
  let row : A → Fin (axisN D) := fun x=>rowIndex x.val
  let col : A → Fin (axisN D) := fun x=>colIndex x.val
  have H : ∃ R C : Finset (Fin (axisN D)),
      FerrersGeneric.cutVal A (axisN D) row col 1 R C ≤ T.card := by
    by_contra! h
    obtain ⟨S,hS,hcard⟩ := FerrersGeneric.factor A (axisN D) row col 1 (T.card+1) (by intro R C;have := h R C;omega)
    let G := S.image Subtype.val
    have hG : Stable G := generic_cap_one_stable S hS
    have hGA : G⊆A := by
      intro x hx
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
      exact z.property
    have hGC : G.card=S.card := Finset.card_image_of_injective _ Subtype.val_injective
    have HH := hmax G hG hGA
    omega
  obtain ⟨R,C,hRC⟩ := H
  let E := Finset.univ.filter fun x : A=>row x∉R ∧ col x∉C
  let R' := R∪E.image row
  have hcov : ∀ x∈A,Covered R' C x := by
    intro x hx
    by_cases hr : rowIndex x∈R
    · exact Or.inl (Finset.mem_union.mpr (Or.inl hr))
    · by_cases hc : colIndex x∈C
      · exact Or.inr hc
      · have he : (⟨x,hx⟩:A)∈E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr,hc⟩
        exact Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨⟨x,hx⟩,he,rfl⟩)))
  have hR : R'.card ≤ R.card+E.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  have hRC' : R.card+C.card+E.card ≤ T.card := by
    simpa [FerrersGeneric.cutVal,E] using hRC
  have hUpper : R'.card+C.card ≤ T.card := by omega
  have hLower : T.card ≤ R'.card+C.card := by
    have he : T.filter (Covered R' C)=T := by
      apply Finset.filter_eq_self.mpr
      intro x hx
      exact hcov x (hTA hx)
    have HH := inside_card_bound hT R' C
    rw [he] at HH
    exact HH
  exact ⟨R',C,le_antisymm hUpper hLower,hcov⟩
end FerrersFirst4

namespace FerrersFirst4
open Classical
noncomputable def matchingRank {D : YoungDiagram} (A : Finset D.cells) : ℕ :=
  (A.powerset.filter Stable).sup Finset.card
set_option maxHeartbeats 1500000 in
theorem matchingRank_exists {D : YoungDiagram} (A : Finset D.cells) :
    ∃ T : Finset D.cells,Stable T ∧ T⊆A ∧ T.card=matchingRank A := by
  classical
  have hn : (A.powerset.filter Stable).Nonempty :=
    ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),by simp [Stable]⟩⟩
  obtain ⟨T,hT,h⟩ := Finset.exists_mem_eq_sup (A.powerset.filter Stable) hn Finset.card
  exact ⟨T,(Finset.mem_filter.mp hT).2,Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1,h.symm⟩
set_option maxHeartbeats 1500000 in
theorem matchingRank_le {D : YoungDiagram} {A T : Finset D.cells}
    (hT : Stable T) (hsub : T⊆A) : T.card ≤ matchingRank A := by
  classical
  apply Finset.le_sup
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,hT⟩
set_option maxHeartbeats 1500000 in
theorem stable_restrict {D : YoungDiagram} {A T : Finset D.cells}
    (hA : Stable A) (hsub : T⊆A) : Stable T := by
  exact ⟨fun x hx y hy=>hA.1 x (hsub hx) y (hsub hy),fun x hx y hy=>hA.2 x (hsub hx) y (hsub hy)⟩
noncomputable def upperArm {D : YoungDiagram} (A : Finset D.cells) (r c : ℕ) :=
  A.filter fun x=>x.val.1<r ∧ c≤x.val.2
noncomputable def lowerArm {D : YoungDiagram} (A : Finset D.cells) (r c : ℕ) :=
  A.filter fun x=>r≤x.val.1 ∧ x.val.2<c
set_option maxHeartbeats 1500000 in
theorem residual_arm_rank {D : YoungDiagram} (A : Finset D.cells) (r c : ℕ)
    (hr : r≤axisN D) (hc : c≤axisN D)
    (hcross : ∀ x∈A,x.val.1<r ∨ x.val.2<c)
    (hbox : ∀ (i j : ℕ),i<r → j<c → ∃ x∈A,x.val=(i,j)) :
    matchingRank A = min (r+matchingRank (lowerArm A r c)) (c+matchingRank (upperArm A r c)) := by
  classical
  obtain ⟨T,hT,hTA,hTR⟩ := matchingRank_exists A
  have hUpper : matchingRank A ≤ r+matchingRank (lowerArm A r c) := by
    let B := T.filter fun x=>x.val.1<r
    let E := T.filter fun x=>¬x.val.1<r
    have hB := stable_row_prefix hT r
    have hE : E⊆lowerArm A r c := by
      intro x hx
      have hh := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hTA hh.1,by omega,(hcross x (hTA hh.1)).resolve_left hh.2⟩
    have hEr := matchingRank_le (stable_restrict hT (Finset.filter_subset _ _ : E⊆T)) hE
    change E.card ≤ matchingRank (lowerArm A r c) at hEr
    have hS := Finset.card_filter_add_card_filter_not (s:=T) (fun x=>x.val.1<r)
    change B.card+E.card=T.card at hS
    change B.card≤r at hB
    omega
  have hLower : matchingRank A ≤ c+matchingRank (upperArm A r c) := by
    let B := T.filter fun x=>x.val.2<c
    let E := T.filter fun x=>¬x.val.2<c
    have hB := stable_col_prefix hT c
    have hE : E⊆upperArm A r c := by
      intro x hx
      have hh := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hTA hh.1,(hcross x (hTA hh.1)).resolve_right hh.2,by omega⟩
    have hEr := matchingRank_le (stable_restrict hT (Finset.filter_subset _ _ : E⊆T)) hE
    change E.card ≤ matchingRank (upperArm A r c) at hEr
    have hS := Finset.card_filter_add_card_filter_not (s:=T) (fun x=>x.val.2<c)
    change B.card+E.card=T.card at hS
    change B.card≤c at hB
    omega
  apply le_antisymm (le_min hUpper hLower)
  obtain ⟨R,C,hRC,hcover⟩ := residual_min_vertex_cover A T hT hTA (fun S hS hSA=>hTR ▸ matchingRank_le hS hSA)
  let R0 := (Finset.univ : Finset (Fin (axisN D))).filter fun a=>a.val<r
  let C0 := (Finset.univ : Finset (Fin (axisN D))).filter fun a=>a.val<c
  have hR0 : R0.card=r := fin_prefix_card _ _ hr
  have hC0 : C0.card=c := fin_prefix_card _ _ hc
  by_cases hR : R0⊆R
  · obtain ⟨L,hL,hLA,hLC⟩ := matchingRank_exists (lowerArm A r c)
    have hcov (x : D.cells) (hx : x∈L) : Covered (R\R0) C x := by
      have H := Finset.mem_filter.mp (hLA hx)
      have hh := hcover x H.1
      rcases hh with hh|hh
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hh,by simp [R0,rowIndex,not_lt,H.2.1]⟩)
      · exact Or.inr hh
    have he : L.filter (Covered (R\R0) C)=L := Finset.filter_eq_self.mpr hcov
    have H := inside_card_bound hL (R\R0) C
    rw [he] at H
    have HH := Finset.card_sdiff_add_card_eq_card hR
    have hn : r+matchingRank (lowerArm A r c)≤ matchingRank A := by omega
    exact (min_le_left _ _).trans hn
  · have hC : C0⊆C := by
      intro j hj
      by_contra hn
      obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hR
      obtain ⟨x,hx,he⟩ := hbox i.val j.val (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      have hrow : rowIndex x=i := Fin.ext (congrArg Prod.fst he)
      have hcol : colIndex x=j := Fin.ext (congrArg Prod.snd he)
      rcases hcover x hx with hh|hh
      · exact hi' (hrow ▸ hh)
      · exact hn (hcol ▸ hh)
    obtain ⟨L,hL,hLA,hLC⟩ := matchingRank_exists (upperArm A r c)
    have hcov (x : D.cells) (hx : x∈L) : Covered R (C\C0) x := by
      have H := Finset.mem_filter.mp (hLA hx)
      rcases hcover x H.1 with hh|hh
      · exact Or.inl hh
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hh,by simp [C0,colIndex,not_lt,H.2.2]⟩)
    have he : L.filter (Covered R (C\C0))=L := Finset.filter_eq_self.mpr hcov
    have H := inside_card_bound hL R (C\C0)
    rw [he] at H
    have HH := Finset.card_sdiff_add_card_eq_card hC
    have hn : c+matchingRank (upperArm A r c)≤ matchingRank A := by omega
    exact (min_le_right _ _).trans hn
set_option maxHeartbeats 1500000 in
theorem tight_cut_residual_arm_rank {D : YoungDiagram} {n : ℕ} (hn : 0<n)
    {F : Fin n → Finset D.cells} (hF : FamilyGood F) (hopt : familySize F=alpha D n) {r c : ℕ}
    (ht : alpha D n=n*(r+c)+(corner D r c).card) :
    let A := Finset.univ\Finset.univ.biUnion F
    matchingRank A = min (r+matchingRank (lowerArm A r c)) (c+matchingRank (upperArm A r c)) := by
  classical
  intro A
  obtain ⟨hE,hI,hR,hC⟩ := tight_cut_structure hF hopt ht
  let i : Fin n := ⟨0,hn⟩
  have hrr : r≤axisN D := by
    by_contra! h
    obtain ⟨x,hx,he⟩ := hR i (axisN D) h
    have H := (rowIndex x).isLt
    change x.val.1<axisN D at H
    omega
  have hcc : c≤axisN D := by
    by_contra! h
    obtain ⟨x,hx,he⟩ := hC i (axisN D) h
    have H := (colIndex x).isLt
    change x.val.2<axisN D at H
    omega
  apply residual_arm_rank A r c hrr hcc
  · intro x hx
    by_contra! h
    exact (Finset.mem_sdiff.mp hx).2 (hE (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1,h.2⟩))
  · intro a b ha hb
    obtain ⟨x,hx,he⟩ := hR i a ha
    have hu := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩
    have hcol := (hI x hu).resolve_left (by omega)
    have hra : a≤x.val.1 := by rw [he]
    have hcb : b≤x.val.2 := by omega
    have hxD : (a,b)∈D := D.up_left_mem hra hcb x.property
    let y : D.cells := ⟨(a,b),hxD⟩
    have hy : y∈A := by
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      intro hh
      have H := hI y hh
      change r≤a ∨ c≤b at H
      omega
    exact ⟨y,hy,rfl⟩
end FerrersFirst4



namespace FerrersFirst4
open Classical
set_option maxHeartbeats 1500000 in
theorem tight_corner_col_cap {D : YoungDiagram} {n : ℕ} {F : Fin n→Finset D.cells}
    (hF : FamilyGood F) (hopt : familySize F=alpha D n) {r c : ℕ}
    (ht : alpha D n=n*(r+c)+(corner D r c).card)
    (j : Fin (axisN D)) :
    ((corner D r c).filter fun x=>colIndex x=j).card≤n := by
  classical
  have H := (tight_cut_structure hF hopt ht).1
  have hsub : ((corner D r c).filter fun x=>colIndex x=j)⊆
      (Finset.univ.biUnion F).filter (fun x=>colIndex x=j) :=
    fun x hx=>Finset.mem_filter.mpr ⟨H (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩
  apply (Finset.card_le_card hsub).trans
  rw [filter_family_card hF]
  calc
    _ ≤ ∑ _ : Fin n,1 := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.card_le_one.mpr
      intro x hx y hy
      exact (hF.1 i).2 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
        (congrArg Fin.val ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))
    _ = _ := by simp
set_option maxHeartbeats 1500000 in
theorem arm_physical_cut {D : YoungDiagram} {n : ℕ} {F : Fin n→Finset D.cells}
    (hF : FamilyGood F) (hopt : familySize F=alpha D n) {r c : ℕ}
    (ht : alpha D n=n*(r+c)+(corner D r c).card)
    (hr : r≤axisN D) (hc : c≤axisN D) (hq : c≤delta D n)
    (S J : Finset (Fin (axisN D)))
    (hS : ∀ i∈S,i.val<r) (hJ : ∀ j∈J,c≤j.val) :
    n*r+(delta D n-c)≤(n+1)*(r-S.card)+
      (∑ j∈J,(n+1-((corner D r c).filter fun x=>colIndex x=j).card))+
      ((upperArm (Finset.univ : Finset D.cells) r c).filter fun x=>rowIndex x∈S ∧ colIndex x∉J).card := by
  classical
  let R0 := (Finset.univ : Finset (Fin (axisN D))).filter fun i=>i.val<r
  let C0 := (Finset.univ : Finset (Fin (axisN D))).filter fun j=>j.val<c
  let R := R0\S
  let C := C0∪J
  let K := corner D r c
  let U := (upperArm (Finset.univ : Finset D.cells) r c).filter fun x=>rowIndex x∈S ∧ colIndex x∉J
  let V := K.filter fun x=>colIndex x∉J
  let W := K.filter fun x=>colIndex x∈J
  let E := (Finset.univ : Finset D.cells).filter fun x=>rowIndex x∉R ∧ colIndex x∉C
  let b (j : Fin (axisN D)) := (K.filter fun x=>colIndex x=j).card
  have hR0 : R0.card=r := fin_prefix_card _ _ hr
  have hC0 : C0.card=c := fin_prefix_card _ _ hc
  have hsub : S⊆R0 := fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS i hi⟩
  have hRc : R.card=r-S.card := by
    have H := Finset.card_sdiff_add_card_eq_card hsub
    change R.card+S.card=R0.card at H
    omega
  have hdis : Disjoint C0 J := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have H := (Finset.mem_filter.mp hx).2
    have HH := hJ x hy
    omega
  have hCc : C.card=c+J.card := by rw [show C=C0∪J from rfl,Finset.card_union_of_disjoint hdis,hC0]
  have hsplit : E=U∪V := by
    ext x
    simp only [E,R,C,R0,C0,U,V,K,corner,upperArm,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_sdiff,Finset.mem_union,not_or,not_and,not_lt,not_not]
    change (x.val.1<r → rowIndex x∈S) ∧ c≤x.val.2 ∧ colIndex x∉J ↔
      (x.val.1<r ∧ c≤x.val.2) ∧ rowIndex x∈S ∧ colIndex x∉J ∨
        (r≤x.val.1 ∧ c≤x.val.2) ∧ colIndex x∉J
    constructor
    · rintro ⟨h,hc',hj⟩
      by_cases hh : x.val.1<r
      · exact Or.inl ⟨⟨hh,hc'⟩,h hh,hj⟩
      · exact Or.inr ⟨⟨Nat.le_of_not_gt hh,hc'⟩,hj⟩
    · rintro (⟨⟨_,hc'⟩,hs,hj⟩|⟨⟨hr',hc'⟩,hj⟩)
      · exact ⟨fun _=>hs,hc',hj⟩
      · exact ⟨fun hh=>(by omega : False).elim,hc',hj⟩
  have hd : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have H := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1
    have HH := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.1
    omega
  have hEc : E.card=U.card+V.card := by rw [hsplit,Finset.card_union_of_disjoint hd]
  have hK : W.card+V.card=K.card := Finset.card_filter_add_card_filter_not (s:=K) (fun x=>colIndex x∈J)
  have hW : W.card=∑ j∈J,b j := by
    have H := Finset.card_eq_sum_card_fiberwise (f:=colIndex) (s:=W) (t:=J)
      (by intro x hx; exact (Finset.mem_filter.mp hx).2)
    rw [H]
    apply Finset.sum_congr rfl
    intro j hj
    have he : W.filter (fun x=>colIndex x=j)=K.filter (fun x=>colIndex x=j) := by
      ext x
      simp only [W,Finset.mem_filter]
      constructor
      · rintro ⟨⟨h,_⟩,he⟩
        exact ⟨h,he⟩
      · rintro ⟨h,he⟩
        exact ⟨⟨h,he.symm ▸ hj⟩,he⟩
    rw [he]
  have hb (j : Fin (axisN D)) : b j≤n := tight_corner_col_cap hF hopt ht j
  have hsum : (∑ j∈J,(n+1-b j))+(∑ j∈J,b j)=(n+1)*J.card := by
    rw [←Finset.sum_add_distrib,Nat.mul_comm,←Finset.sum_const_nat]
    intro j hj
    exact Nat.sub_add_cancel (Nat.le_succ_of_le (hb j))
  have H := alpha_le_cut D (n+1) R C
  rw [cutVal] at H
  change alpha D (n+1)≤(n+1)*(R.card+C.card)+E.card at H
  rw [hRc,hCc,hEc] at H
  -- expand exactly the sum of cover sizes
  rw [Nat.mul_add,Nat.mul_add] at H
  have hopt' : alpha D n=n*r+n*c+K.card := by rw [ht,Nat.mul_add]
  have Hc : (n+1)*c=n*c+c := by rw [Nat.add_mul,Nat.one_mul]
  have Hdelta : delta D n+alpha D n=alpha D (n+1) := Nat.sub_add_cancel (alpha_step_mono D n)
  change n*r+(delta D n-c)≤(n+1)*(r-S.card)+(∑ j∈J,(n+1-b j))+U.card
  rw [Hc] at H
  omega
end FerrersFirst4

namespace FerrersFirst4
open Classical
set_option maxHeartbeats 1500000 in
theorem append_best_residual {D : YoungDiagram} {n : ℕ} {F : Fin n→Finset D.cells}
    (hF : BestFamily F)
    (hRank : delta D n≤ matchingRank (Finset.univ\Finset.univ.biUnion F)) :
    ∃ G : Fin (n+1)→Finset D.cells,BestFamily G := by
  classical
  obtain ⟨T,hT,hsub,hc⟩ := matchingRank_exists (Finset.univ\Finset.univ.biUnion F)
  have hdis (i : Fin n) : Disjoint T (F i) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp (hsub hx)).2 (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hy⟩)
  have hG := append_good hF.1 hT hdis
  have H := size_le_alpha hG
  rw [append_size,bestSize hF] at H
  have he : T.card=delta D n := by unfold delta at *;omega
  refine ⟨appendFamily F T,hG,?_⟩
  intro k hk
  by_cases h : k≤n
  · rw [prefixSize_append _ _ h]
    exact hF.2 k h
  · have Hk : k=n+1 := by omega
    subst k
    rw [prefixSize_full,append_size,bestSize hF,he]
    exact Nat.add_sub_of_le (alpha_step_mono D n)
set_option maxHeartbeats 1500000 in
theorem arm_rank_step_iff {D : YoungDiagram} {n : ℕ} (hn : 0<n) {r c : ℕ}
    (ht : alpha D n=n*(r+c)+(corner D r c).card) :
    (∃ G : Fin (n+1)→Finset D.cells,BestFamily G) ↔
    ∃ F : Fin n→Finset D.cells,BestFamily F ∧
      let A := Finset.univ\Finset.univ.biUnion F
      delta D n≤r+matchingRank (lowerArm A r c) ∧
      delta D n≤c+matchingRank (upperArm A r c) := by
  classical
  constructor
  · rintro ⟨G,hG⟩
    let F (i : Fin n) := G i.castSucc
    let T := G (Fin.last n)
    have hFG : FamilyGood F := by
      exact ⟨fun i=>hG.1.1 _,fun i j h=>hG.1.2 _ _ (by intro he;exact h (Fin.castSucc_injective _ he))⟩
    have he : appendFamily F T=G := by
      funext i
      refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [appendFamily,F,T]
    have hF : BestFamily F := by
      refine ⟨hFG,?_⟩
      intro k hk
      rw [←prefixSize_append F T hk,he]
      exact hG.2 k (hk.trans (Nat.le_succ _))
    let A := Finset.univ\Finset.univ.biUnion F
    have hTA : T⊆A := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
      intro hx'
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx'
      have hne : Fin.last n≠i.castSucc := by
        intro h
        have H := congrArg Fin.val h
        change n=i.val at H
        have := i.isLt
        omega
      exact (Finset.disjoint_left.mp (hG.1.2 _ _ hne)) hx hi
    have H := matchingRank_le (hG.1.1 (Fin.last n)) hTA
    have hcT : T.card=delta D n := by
      have hh := bestSize hG
      rw [←he,append_size,bestSize hF] at hh
      unfold delta
      omega
    have HR := tight_cut_residual_arm_rank hn hF.1 (bestSize hF) ht
    change matchingRank A=min (r+matchingRank (lowerArm A r c)) (c+matchingRank (upperArm A r c)) at HR
    rw [hcT,HR] at H
    exact ⟨F,hF,H.trans (min_le_left _ _),H.trans (min_le_right _ _)⟩
  · rintro ⟨F,hF,hLower,hUpper⟩
    have HR := tight_cut_residual_arm_rank hn hF.1 (bestSize hF) ht
    apply append_best_residual hF
    rw [HR]
    exact le_min hLower hUpper
end FerrersFirst4

namespace FerrersFirst4
open Classical
noncomputable def upperP (D : YoungDiagram) (r c : ℕ) (i : Fin r) : Finset (Fin (axisN D)) :=
  Finset.univ.filter fun j=>c ≤ j.val ∧ (i.val,j.val)∈D
noncomputable def upperAllowed {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) (r : ℕ) (a : Fin n) : Finset (Fin (axisN D)) :=
  Finset.univ.filter fun j=>∀ x∈F a,r ≤ x.val.1 → x.val.2≠j.val
set_option maxHeartbeats 1500000 in
theorem upperP_nested (D : YoungDiagram) (r c : ℕ) : ∀ i k : Fin r,upperP D r c i⊆upperP D r c k∨upperP D r c k⊆upperP D r c i := by
  intro i k
  rcases Nat.le_total i.val k.val with h|h
  · right
    intro j hj
    have H := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.1,D.up_left_mem h (le_refl _) H.2⟩
  · left
    intro j hj
    have H := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.1,D.up_left_mem h (le_refl _) H.2⟩
set_option maxHeartbeats 1500000 in
theorem upper_assignment {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : BestFamily F) {r c : ℕ} (ht : alpha D n=n*(r+c)+(corner D r c).card) :
    ∃ f : Fin r → Fin n → Fin (axisN D),SmallFerrersTwoVacancies.Good (upperP D r c) (upperAllowed F r) f ∧
      ∀ a i,∃ x∈F a,x.val=(i.val,(f i a).val) := by
  classical
  have H := tight_cut_structure hF.1 (bestSize hF) ht
  have ex (i : Fin r) (a : Fin n) : ∃ x∈F a,x.val.1=i.val := H.2.2.1 a i.val i.isLt
  choose x hx using ex
  let f (i : Fin r) (a : Fin n) := colIndex (x i a)
  have hP (i : Fin r) (a : Fin n) : f i a∈upperP D r c i := by
    have hc : c ≤ (x i a).val.2 := (H.2.1 (x i a) (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,(hx i a).1⟩)).resolve_left (by rw [(hx i a).2];omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,by rw [←(hx i a).2];exact (x i a).property⟩
  have ha (i : Fin r) (a : Fin n) : f i a∈upperAllowed F r a := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro y hy hr he
    have Hxy := (hF.1.1 a).2 y hy (x i a) (hx i a).1 he
    have Hr := congrArg (fun z:D.cells=>z.val.1) Hxy
    rw [(hx i a).2] at Hr
    omega
  refine ⟨f,⟨fun i a=>⟨hP i a,ha i a⟩,?_,?_⟩,?_⟩
  · intro i a b he
    by_contra hn
    have Hxy : x i a=x i b := by
      apply Subtype.ext
      exact Prod.ext ((hx i a).2.trans (hx i b).2.symm) (congrArg Fin.val he)
    exact (Finset.disjoint_left.mp (hF.1.2 a b hn)) (hx i a).1 (Hxy.symm ▸ (hx i b).1)
  · intro a i k he
    have Hxy := (hF.1.1 a).2 (x i a) (hx i a).1 (x k a) (hx k a).1 (congrArg Fin.val he)
    exact Fin.ext ((hx i a).2.symm.trans ((congrArg (fun z:D.cells=>z.val.1) Hxy).trans (hx k a).2))
  · intro a i
    exact ⟨x i a,(hx i a).1,Prod.ext (hx i a).2 rfl⟩
set_option maxHeartbeats 1500000 in
theorem upper_replace {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : BestFamily F) {r c : ℕ} (ht : alpha D n=n*(r+c)+(corner D r c).card)
    (f : Fin r → Fin n → Fin (axisN D)) (hf : SmallFerrersTwoVacancies.Good (upperP D r c) (upperAllowed F r) f)
    (q : ℕ) (row : Fin q → Fin r) (col : Fin q → Fin (axisN D))
    (hrow : Function.Injective row) (hcol : Function.Injective col)
    (hVac : ∀ t,SmallFerrersTwoVacancies.Vacant (upperP D r c) f (row t) (col t)) :
    ∃ G : Fin n → Finset D.cells,BestFamily G ∧
      (∀ a,(G a).filter (fun x=>r ≤ x.val.1)=(F a).filter (fun x=>r ≤ x.val.1)) ∧
      q ≤ matchingRank (upperArm (Finset.univ\Finset.univ.biUnion G) r c) := by
  classical
  let z (i : Fin r) (a : Fin n) : D.cells := ⟨(i.val,(f i a).val),(Finset.mem_filter.mp (hf.1 i a).1).2.2⟩
  let A (a : Fin n):=(F a).filter fun x=>r ≤ x.val.1
  let B (a : Fin n):=Finset.univ.image (fun i=>z i a)
  let G (a : Fin n):=A a∪B a
  have hB (a : Fin n) (x : D.cells) : x∈B a↔∃ i : Fin r,x=z i a := by
    constructor
    · intro hx;obtain ⟨i,hi,he⟩:=Finset.mem_image.mp hx;exact ⟨i,he.symm⟩
    · rintro ⟨i,rfl⟩;exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hGA (a : Fin n) (x : D.cells) (hx : x∈G a) (hr : r ≤ x.val.1) : x∈A a := by
    rcases Finset.mem_union.mp hx with hx|hx
    · exact hx
    · obtain ⟨i,rfl⟩:=(hB a x).mp hx
      exact False.elim (Nat.not_lt_of_ge hr i.isLt)
  have hGB (a : Fin n) (x : D.cells) (hx : x∈G a) (hr : x.val.1 < r) : x∈B a := by
    rcases Finset.mem_union.mp hx with hx|hx
    · exact False.elim (Nat.not_lt_of_ge (Finset.mem_filter.mp hx).2 hr)
    · exact hx
  have hStable (a : Fin n) : Stable (G a) := by
    constructor
    · intro x hx y hy he
      by_cases hr:r ≤ x.val.1
      · have hx':=hGA a x hx hr
        have hy':=hGA a y hy (he ▸ hr)
        exact (hF.1.1 a).1 x (Finset.mem_filter.mp hx').1 y (Finset.mem_filter.mp hy').1 he
      · obtain ⟨i,rfl⟩:=(hB a x).mp (hGB a x hx (Nat.lt_of_not_ge hr))
        obtain ⟨k,rfl⟩:=(hB a y).mp (hGB a y hy (he ▸ Nat.lt_of_not_ge hr))
        exact congrArg (fun i=>z i a) (Fin.ext he)
    · intro x hx y hy he
      by_cases hr:r ≤ x.val.1 <;> by_cases hs:r ≤ y.val.1
      · exact (hF.1.1 a).2 x (Finset.mem_filter.mp (hGA a x hx hr)).1 y (Finset.mem_filter.mp (hGA a y hy hs)).1 he
      · obtain ⟨i,rfl⟩:=(hB a y).mp (hGB a y hy (Nat.lt_of_not_ge hs))
        exact False.elim ((Finset.mem_filter.mp (hf.1 i a).2).2 x (Finset.mem_filter.mp (hGA a x hx hr)).1 hr he)
      · obtain ⟨i,rfl⟩:=(hB a x).mp (hGB a x hx (Nat.lt_of_not_ge hr))
        exact False.elim ((Finset.mem_filter.mp (hf.1 i a).2).2 y (Finset.mem_filter.mp (hGA a y hy hs)).1 hs he.symm)
      · obtain ⟨i,rfl⟩:=(hB a x).mp (hGB a x hx (Nat.lt_of_not_ge hr))
        obtain ⟨k,rfl⟩:=(hB a y).mp (hGB a y hy (Nat.lt_of_not_ge hs))
        exact congrArg (fun i=>z i a) (hf.2.2 a (Fin.ext he))
  have hG : FamilyGood G := by
    refine ⟨hStable,?_⟩
    intro a b hab
    rw [Finset.disjoint_left]
    intro x hx hy
    by_cases hr:r ≤ x.val.1
    · exact (Finset.disjoint_left.mp (hF.1.2 a b hab)) (Finset.mem_filter.mp (hGA a x hx hr)).1 (Finset.mem_filter.mp (hGA b x hy hr)).1
    · obtain ⟨i,hi⟩:=(hB a x).mp (hGB a x hx (Nat.lt_of_not_ge hr))
      obtain ⟨k,hk⟩:=(hB b x).mp (hGB b x hy (Nat.lt_of_not_ge hr))
      have he := hi.symm.trans hk
      have hik : i=k := Fin.ext (congrArg (fun x:D.cells=>x.val.1) he)
      subst k
      exact hab (hf.2.1 i (Fin.ext (congrArg (fun x:D.cells=>x.val.2) he)))
  have hBottom (a : Fin n) : (G a).filter (fun x=>r ≤ x.val.1)=A a := by
    ext x
    constructor
    · intro hx
      exact hGA a x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
    · intro hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inl hx),(Finset.mem_filter.mp hx).2⟩
  have hSize (a : Fin n) : (G a).card=(F a).card := by
    have hdis : Disjoint (A a) (B a) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨i,rfl⟩:=(hB a x).mp hy
      exact Nat.not_lt_of_ge (Finset.mem_filter.mp hx).2 i.isLt
    have hBc : (B a).card=r := by
      unfold B
      rw [Finset.card_image_of_injective _ (fun i k he=>Fin.ext (congrArg (fun x:D.cells=>x.val.1) he)),Finset.card_univ,Fintype.card_fin]
    have hOld : ((F a).filter fun x=>x.val.1 < r).card=r := by
      have hle:=stable_row_prefix (hF.1.1 a) r
      let S:=(F a).filter fun x=>x.val.1 < r
      have ex (i : Fin r) : ∃ x∈S,x.val.1=i.val := by
        obtain ⟨x,hx,he⟩:=(tight_cut_structure hF.1 (bestSize hF) ht).2.2.1 a i.val i.isLt
        exact ⟨x,Finset.mem_filter.mpr ⟨hx,he.symm ▸ i.isLt⟩,he⟩
      choose y hy using ex
      let Y (i : Fin r) : S:=⟨y i,(hy i).1⟩
      have hi : Function.Injective Y := by
        intro i k he
        exact Fin.ext ((hy i).2.symm.trans ((congrArg (fun z:S=>z.val.val.1) he).trans (hy k).2))
      have H:=Fintype.card_le_of_injective Y hi
      rw [Fintype.card_fin,Fintype.card_coe] at H
      exact le_antisymm hle H
    have H := Finset.card_filter_add_card_filter_not (s:=F a) (fun x=>x.val.1 < r)
    simp only [not_lt] at H
    change ((F a).filter fun x=>x.val.1 < r).card+(A a).card=(F a).card at H
    rw [hOld] at H
    change (A a∪B a).card=(F a).card
    rw [Finset.card_union_of_disjoint hdis,hBc]
    omega
  have hBest : BestFamily G := by
    refine ⟨hG,?_⟩
    intro k hk
    have H := hF.2 k hk
    unfold prefixSize at *
    simp_rw [hSize]
    exact H
  let Tcell (t : Fin q) : D.cells:=⟨((row t).val,(col t).val),(Finset.mem_filter.mp (hVac t).1).2.2⟩
  let T:=Finset.univ.image Tcell
  have hT : Stable T := by
    constructor
    · intro x hx y hy he
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
      obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hy
      exact congrArg Tcell (hrow (Fin.ext he))
    · intro x hx y hy he
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
      obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hy
      exact congrArg Tcell (hcol (Fin.ext he))
  have hTc : T.card=q := by
    unfold T
    rw [Finset.card_image_of_injective _ (fun i k he=>hrow (Fin.ext (congrArg (fun x:D.cells=>x.val.1) he))),Finset.card_univ,Fintype.card_fin]
  have hTsub : T⊆upperArm (Finset.univ\Finset.univ.biUnion G) r c := by
    intro x hx
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩,(row t).isLt,(Finset.mem_filter.mp (hVac t).1).2.1⟩
    intro H
    obtain ⟨a,ha,ha'⟩:=Finset.mem_biUnion.mp H
    obtain ⟨i,he⟩:=(hB a _).mp (hGB a _ ha' (row t).isLt)
    have hi : row t=i := Fin.ext (congrArg (fun x:D.cells=>x.val.1) he)
    have hc := congrArg (fun x:D.cells=>x.val.2) he
    exact (hVac t).2 a (Fin.ext (hi.symm ▸ hc.symm))
  exact ⟨G,hBest,hBottom,hTc ▸ matchingRank_le hT hTsub⟩
end FerrersFirst4

namespace FerrersFirst4
open Classical
set_option maxHeartbeats 1500000 in
theorem upper_allowed_count {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : BestFamily F) {r c : ℕ} (ht : alpha D n=n*(r+c)+(corner D r c).card)
    (j : Fin (axisN D)) (hj : c ≤ j.val) :
    ((Finset.univ : Finset (Fin n)).filter fun a=>j∈upperAllowed F r a).card=
      n-((corner D r c).filter fun z=>colIndex z=j).card := by
  classical
  let B:=(corner D r c).filter fun z=>colIndex z=j
  let A:=(Finset.univ : Finset (Fin n)).filter fun a=>j∉upperAllowed F r a
  have HC := (tight_cut_structure hF.1 (bestSize hF) ht).1
  have H (z : B) : ∃ a : Fin n,z.val∈F a := by
    exact Finset.mem_biUnion.mp (HC (Finset.mem_filter.mp z.property).1) |>.elim (fun i hi=>⟨i,hi.2⟩)
  choose a ha using H
  have hA (z : B) : a z∈A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro h
    have H := (Finset.mem_filter.mp h).2 z.val (ha z)
      (Finset.mem_filter.mp (Finset.mem_filter.mp z.property).1).2.1
    exact H (congrArg Fin.val (Finset.mem_filter.mp z.property).2)
  let e (z : B) : A := ⟨a z,hA z⟩
  have hi : Function.Injective e := by
    intro z w he
    have h : a z=a w:=congrArg Subtype.val he
    apply Subtype.ext
    apply (hF.1.1 (a z)).2 _ (ha z) _ (h.symm ▸ ha w)
    exact congrArg Fin.val ((Finset.mem_filter.mp z.property).2.trans (Finset.mem_filter.mp w.property).2.symm)
  have hs : Function.Surjective e := by
    intro b
    have H : ∃ z∈F b.val,r ≤ z.val.1 ∧ z.val.2=j.val := by
      by_contra! h
      exact (Finset.mem_filter.mp b.property).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    obtain ⟨z,hz,hr,hj'⟩:=H
    let x : B := ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr,hj' ▸ hj⟩,Fin.ext hj'⟩⟩
    refine ⟨x,Subtype.ext ?_⟩
    by_contra hn
    exact (Finset.disjoint_left.mp (hF.1.2 (a x) b.val hn)) (ha x) hz
  have hcard:=Fintype.card_congr (Equiv.ofBijective e ⟨hi,hs⟩)
  rw [Fintype.card_coe,Fintype.card_coe] at hcard
  have HE : ((Finset.univ : Finset (Fin n)).filter fun a=>j∈upperAllowed F r a)=Finset.univ\A := by
    ext a;simp [A]
  rw [HE,Finset.card_sdiff_of_subset (Finset.subset_univ A),Finset.card_univ,Fintype.card_fin,←hcard]
set_option maxHeartbeats 1500000 in
theorem upper_physical_strong_cut {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : BestFamily F) {r c : ℕ} (ht : alpha D n=n*(r+c)+(corner D r c).card)
    (hr : r ≤ axisN D) (hc : c ≤ axisN D) (hq : c ≤ delta D n) (S : Finset (Fin r)) :
    n*r+(delta D n-c) ≤ (n+1)*(r-S.card)+∑ j : Fin (axisN D),
      min (((Finset.univ : Finset (Fin n)).filter fun a=>j∈upperAllowed F r a).card+1)
        ((S.filter fun i=>j∈upperP D r c i).card) := by
  classical
  let p : Fin r↪Fin (axisN D):=Fin.castLEEmb hr
  let S' := S.map p
  let cap (j : Fin (axisN D)) := ((Finset.univ : Finset (Fin n)).filter fun a=>j∈upperAllowed F r a).card+1
  let deg (j : Fin (axisN D)) := (S.filter fun i=>j∈upperP D r c i).card
  let J := (Finset.univ : Finset (Fin (axisN D))).filter fun j=>cap j < deg j
  have hS (i : Fin (axisN D)) (hi : i∈S') : i.val < r := by
    obtain ⟨k,hk,rfl⟩:=Finset.mem_map.mp hi
    exact k.isLt
  have hJ (j : Fin (axisN D)) (hj : j∈J) : c ≤ j.val := by
    have H : 0 < deg j := Nat.zero_lt_of_lt (Finset.mem_filter.mp hj).2
    obtain ⟨i,hi⟩:=Finset.card_pos.mp H
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2.1
  let U := (upperArm (Finset.univ : Finset D.cells) r c).filter fun x=>rowIndex x∈S' ∧ colIndex x∉J
  have H := arm_physical_cut hF.1 (bestSize hF) ht hr hc hq S' J hS hJ
  have hSCard : S'.card=S.card := Finset.card_map p
  rw [hSCard] at H
  change n*r+(delta D n-c) ≤ (n+1)*(r-S.card)+
    (∑ j∈J,(n+1-((corner D r c).filter fun x=>colIndex x=j).card))+U.card at H
  have hCap (j : Fin (axisN D)) (hj : j∈J) :
      n+1-((corner D r c).filter fun x=>colIndex x=j).card=cap j := by
    have HE := upper_allowed_count hF ht j (hJ j hj)
    have HH := tight_corner_col_cap hF.1 (bestSize hF) ht j
    unfold cap
    omega
  have hSumCap : (∑ j∈J,(n+1-((corner D r c).filter fun x=>colIndex x=j).card))=∑ j∈J,cap j :=
    Finset.sum_congr rfl fun j hj=>hCap j hj
  rw [hSumCap] at H
  have hDeg (j : Fin (axisN D)) (hj : j∉J) : (U.filter fun x=>colIndex x=j).card=deg j := by
    let A:=S.filter fun i=>j∈upperP D r c i
    let B:=U.filter fun x=>colIndex x=j
    let x (i : A) : D.cells := ⟨(i.val.val,j.val),(Finset.mem_filter.mp (Finset.mem_filter.mp i.property).2).2.2⟩
    have hx (i : A) : x i∈B := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.val.isLt,
        (Finset.mem_filter.mp (Finset.mem_filter.mp i.property).2).2.1⟩,?_,hj⟩,Fin.ext rfl⟩
      exact Finset.mem_map.mpr ⟨i.val,(Finset.mem_filter.mp i.property).1,Fin.ext rfl⟩
    let e (i : A):B:=⟨x i,hx i⟩
    have hi : Function.Injective e := by
      intro i k he
      apply Subtype.ext
      apply Fin.ext
      exact congrArg (fun z:B=>z.val.val.1) he
    have hs : Function.Surjective e := by
      intro y
      have hy:=Finset.mem_filter.mp y.property
      have hyU:=Finset.mem_filter.mp hy.1
      have hyArm:=Finset.mem_filter.mp hyU.1
      obtain ⟨i,hi,hie⟩:=Finset.mem_map.mp hyU.2.1
      have hir : i.val=y.val.val.1:=congrArg Fin.val hie
      have hjc : j.val=y.val.val.2:=(congrArg Fin.val hy.2).symm
      let i' : A := ⟨i,Finset.mem_filter.mpr ⟨hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjc.symm ▸ hyArm.2.2,by rw [hir,hjc];exact y.val.property⟩⟩⟩
      exact ⟨i',Subtype.ext (Subtype.ext (Prod.ext hir hjc))⟩
    have H:=Fintype.card_congr (Equiv.ofBijective e ⟨hi,hs⟩)
    rw [Fintype.card_coe,Fintype.card_coe] at H
    exact H.symm
  have hU : U.card=∑ j∈Finset.univ\J,deg j := by
    have H := Finset.card_eq_sum_card_fiberwise (f:=colIndex) (s:=U) (t:=Finset.univ\J)
      (by intro x hx;exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2.2⟩)
    rw [H]
    exact Finset.sum_congr rfl fun j hj=>hDeg j (Finset.mem_sdiff.mp hj).2
  rw [hU] at H
  have hMin : (∑ j,min (cap j) (deg j))=(∑ j∈J,cap j)+(∑ j∈Finset.univ\J,deg j) := by
    rw [←Finset.sum_add_sum_compl J (fun j=>min (cap j) (deg j))]
    congr 1
    · exact Finset.sum_congr rfl fun j hj=>min_eq_left (Nat.le_of_lt (Finset.mem_filter.mp hj).2)
    · apply Finset.sum_congr rfl
      intro j hj
      have H : ¬cap j < deg j := fun h=>(Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      exact min_eq_right (Nat.le_of_not_gt H)
  change n*r+(delta D n-c) ≤ (n+1)*(r-S.card)+∑ j,min (cap j) (deg j)
  rw [hMin]
  omega
end FerrersFirst4

namespace FerrersFirst4
open Classical
def trCell (D : YoungDiagram) : D.cells≃D.transpose.cells where
  toFun x:=⟨x.val.swap,by change x.val.swap∈D.transpose;rw [YoungDiagram.mem_transpose];simpa using x.property⟩
  invFun x:=⟨x.val.swap,YoungDiagram.mem_transpose.mp x.property⟩
  left_inv x:=by apply Subtype.ext; simp
  right_inv x:=by apply Subtype.ext; simp
noncomputable def trSet {D : YoungDiagram} (A : Finset D.cells) : Finset D.transpose.cells := A.map (trCell D).toEmbedding
noncomputable def untrSet {D : YoungDiagram} (A : Finset D.transpose.cells) : Finset D.cells := A.map (trCell D).symm.toEmbedding
set_option maxHeartbeats 1500000 in
theorem mem_trSet {D : YoungDiagram} (A : Finset D.cells) (x : D.cells) :
    trCell D x∈trSet A ↔ x∈A := by simp [trSet]
set_option maxHeartbeats 1500000 in
theorem mem_untrSet {D : YoungDiagram} (A : Finset D.transpose.cells) (x : D.cells) :
    x∈untrSet A ↔ trCell D x∈A := by simp [untrSet]
set_option maxHeartbeats 1500000 in
theorem tr_untr {D : YoungDiagram} (A : Finset D.transpose.cells) : trSet (untrSet A)=A := by
  ext x
  obtain ⟨y,rfl⟩:=(trCell D).surjective x
  rw [mem_trSet,mem_untrSet]
set_option maxHeartbeats 1500000 in
theorem untr_tr {D : YoungDiagram} (A : Finset D.cells) : untrSet (trSet A)=A := by ext x;rw [mem_untrSet,mem_trSet]
set_option maxHeartbeats 1500000 in
theorem tr_stable {D : YoungDiagram} {A : Finset D.cells} (hA : Stable A) : Stable (trSet A) := by
  constructor
  · intro x hx y hy he
    obtain ⟨a,rfl⟩:=(trCell D).surjective x
    obtain ⟨b,rfl⟩:=(trCell D).surjective y
    exact congrArg (trCell D) (hA.2 a ((mem_trSet A a).mp hx) b ((mem_trSet A b).mp hy) he)
  · intro x hx y hy he
    obtain ⟨a,rfl⟩:=(trCell D).surjective x
    obtain ⟨b,rfl⟩:=(trCell D).surjective y
    exact congrArg (trCell D) (hA.1 a ((mem_trSet A a).mp hx) b ((mem_trSet A b).mp hy) he)
set_option maxHeartbeats 1500000 in
theorem untr_stable {D : YoungDiagram} {A : Finset D.transpose.cells} (hA : Stable A) : Stable (untrSet A) := by
  constructor
  · intro x hx y hy he
    exact (trCell D).injective (hA.2 _ ((mem_untrSet A x).mp hx) _ ((mem_untrSet A y).mp hy) he)
  · intro x hx y hy he
    exact (trCell D).injective (hA.1 _ ((mem_untrSet A x).mp hx) _ ((mem_untrSet A y).mp hy) he)
set_option maxHeartbeats 1500000 in
theorem tr_family_good {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells} (hF : FamilyGood F) :
    FamilyGood (fun a=>trSet (F a)) := by
  refine ⟨fun a=>tr_stable (hF.1 a),?_⟩
  intro a b hab
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨z,rfl⟩:=(trCell D).surjective x
  exact (Finset.disjoint_left.mp (hF.2 a b hab)) ((mem_trSet _ _).mp hx) ((mem_trSet _ _).mp hy)
set_option maxHeartbeats 1500000 in
theorem untr_family_good {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.transpose.cells} (hF : FamilyGood F) :
    FamilyGood (fun a=>untrSet (F a)) := by
  refine ⟨fun a=>untr_stable (hF.1 a),?_⟩
  intro a b hab
  rw [Finset.disjoint_left]
  intro x hx hy
  exact (Finset.disjoint_left.mp (hF.2 a b hab)) ((mem_untrSet _ _).mp hx) ((mem_untrSet _ _).mp hy)
set_option maxHeartbeats 1500000 in
theorem alpha_tr (D : YoungDiagram) (n : ℕ) : alpha D.transpose n=alpha D n := by
  obtain ⟨F,hF,hc⟩:=exists_alpha D n
  obtain ⟨G,hG,hd⟩:=exists_alpha D.transpose n
  have H := size_le_alpha (tr_family_good hF)
  have HH := size_le_alpha (untr_family_good hG)
  simp only [familySize,trSet,Finset.card_map] at H
  simp only [familySize,untrSet,Finset.card_map] at HH
  change familySize F ≤ alpha D.transpose n at H
  change familySize G ≤ alpha D n at HH
  omega
set_option maxHeartbeats 1500000 in
theorem delta_tr (D : YoungDiagram) (n : ℕ) : delta D.transpose n=delta D n := by simp [delta,alpha_tr]
set_option maxHeartbeats 1500000 in
theorem axisN_tr (D : YoungDiagram) : axisN D.transpose=axisN D := by simp [axisN,YoungDiagram.rowLen_transpose,YoungDiagram.colLen_transpose,max_comm]
set_option maxHeartbeats 1500000 in
theorem tr_best {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells} (hF : BestFamily F) :
    BestFamily (fun a=>trSet (F a)) := by
  refine ⟨tr_family_good hF.1,?_⟩
  intro k hk
  simp only [prefixSize,trSet,Finset.card_map,alpha_tr]
  exact hF.2 k hk
set_option maxHeartbeats 1500000 in
theorem untr_best {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.transpose.cells} (hF : BestFamily F) :
    BestFamily (fun a=>untrSet (F a)) := by
  refine ⟨untr_family_good hF.1,?_⟩
  intro k hk
  simp only [prefixSize,untrSet,Finset.card_map]
  rw [←alpha_tr D]
  exact hF.2 k hk
set_option maxHeartbeats 1500000 in
theorem tr_corner (D : YoungDiagram) (r c : ℕ) : trSet (corner D r c)=corner D.transpose c r := by
  classical
  ext y
  obtain ⟨x,rfl⟩:=(trCell D).surjective y
  rw [mem_trSet]
  simp [corner,trCell,and_comm]
set_option maxHeartbeats 1500000 in
theorem tr_lower {D : YoungDiagram} (A : Finset D.cells) (r c : ℕ) :
    trSet (lowerArm A r c)=upperArm (trSet A) c r := by
  classical
  ext y
  obtain ⟨x,rfl⟩:=(trCell D).surjective y
  rw [mem_trSet]
  simp only [lowerArm,upperArm,Finset.mem_filter,mem_trSet]
  change (x∈A ∧ r ≤ x.val.1 ∧ x.val.2 < c) ↔ (x∈A ∧ x.val.2 < c ∧ r ≤ x.val.1)
  tauto
set_option maxHeartbeats 1500000 in
theorem tr_residual {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) :
    trSet (Finset.univ\Finset.univ.biUnion F)=Finset.univ\Finset.univ.biUnion (fun a=>trSet (F a)) := by
  classical
  ext y
  obtain ⟨x,rfl⟩:=(trCell D).surjective y
  rw [mem_trSet]
  simp [Finset.mem_biUnion,mem_trSet]
set_option maxHeartbeats 1500000 in
theorem rank_tr {D : YoungDiagram} (A : Finset D.cells) : matchingRank (trSet A)=matchingRank A := by
  classical
  obtain ⟨T,hT,hTA,hTc⟩:=matchingRank_exists A
  obtain ⟨U,hU,hUA,hUc⟩:=matchingRank_exists (trSet A)
  have H := matchingRank_le (tr_stable hT) (Finset.map_subset_map.mpr hTA)
  have Hsub : untrSet U⊆A := by
    intro x hx
    exact (mem_trSet A x).mp (hUA ((mem_untrSet U x).mp hx))
  have HH := matchingRank_le (untr_stable hU) Hsub
  simp only [trSet,Finset.card_map,hTc] at H
  simp only [untrSet,Finset.card_map,hUc] at HH
  exact le_antisymm HH H
set_option maxHeartbeats 1500000 in
theorem tr_upper {D : YoungDiagram} (A : Finset D.cells) (r c : ℕ) :
    trSet (upperArm A r c)=lowerArm (trSet A) c r := by
  classical
  ext y
  obtain ⟨x,rfl⟩:=(trCell D).surjective y
  rw [mem_trSet]
  simp only [lowerArm,upperArm,Finset.mem_filter,mem_trSet]
  change (x∈A ∧ x.val.1 < r ∧ c ≤ x.val.2) ↔ (x∈A ∧ c ≤ x.val.2 ∧ x.val.1 < r)
  tauto

end FerrersFirst4
namespace FerrersFirst4
open Classical FerrersExterior FerrersQuotaReserve FerrersReachPalette SmallFerrersTwoVacancies
set_option maxHeartbeats 1500000 in
theorem corner_col_slice_card (D : YoungDiagram) (r c : ℕ) :
    (Finset.univ.filter fun x : D.cells=>r ≤ x.val.1 ∧ x.val.2=c).card=D.colLen c-r := by
  classical
  let A := Finset.univ.filter fun x : D.cells=>r ≤ x.val.1 ∧ x.val.2=c
  let f (i : Fin (D.colLen c-r)) : A := by
    have H := i.isLt
    have hp : (r+i.val,c)∈D := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    exact ⟨⟨(r+i.val,c),hp⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change r ≤ r+i.val;omega,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j he
      have hh := congrArg (fun z:A=>z.val.val.1) he
      change r+i.val=r+j.val at hh
      exact Fin.ext (by omega)
    · intro x
      have H := (Finset.mem_filter.mp x.property).2
      have H' : x.val.val.1 < D.colLen c := by
        have HH := YoungDiagram.mem_iff_lt_colLen.mp x.val.property
        change x.val.val.1 < D.colLen x.val.val.2 at HH
        rw [H.2] at HH
        exact HH
      have HR : r ≤ x.val.val.1 := H.1
      let i : Fin (D.colLen c-r) := ⟨x.val.val.1-r,by omega⟩
      refine ⟨i,Subtype.ext (Subtype.ext (Prod.ext ?_ H.2.symm))⟩
      change r+(x.val.val.1-r)=x.val.val.1
      omega
  simpa only [Fintype.card_fin,Fintype.card_coe] using (Fintype.card_of_bijective hf).symm

noncomputable def normAllowed {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) (r c : ℕ) (a : Fin n) : Finset (Fin (axisN D)) :=
  Finset.univ.filter fun j => j.val < c ∨ j ∈ upperAllowed F r a
set_option maxHeartbeats 1500000 in
theorem normAllowed_mem {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) (r c : ℕ) (a : Fin n) (j : Fin (axisN D)) :
    j ∈ normAllowed F r c a ↔ j.val < c ∨ j ∈ upperAllowed F r a := by
  classical
  simp [normAllowed]
set_option maxHeartbeats 1500000 in
theorem norm_cap {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells} (hF : BestFamily F)
    {r c : ℕ} (ht : alpha D n = n*(r+c)+(corner D r c).card) (j : Fin (axisN D)) :
    cap (normAllowed F r c) j = if j.val < c then n else n-(D.colLen j.val-r) := by
  classical
  by_cases hj : j.val < c
  · have H : (Finset.univ.filter (fun a : Fin n => j ∈ normAllowed F r c a)) = Finset.univ :=
      Finset.filter_eq_self.mpr fun a _ => (normAllowed_mem F r c a j).mpr (Or.inl hj)
    rw [if_pos hj]
    have he : (Finset.univ : Finset (Fin n)).card = n := by simp
    convert (congrArg Finset.card H).trans he using 1
    unfold cap
    congr 1
    apply Finset.filter_congr_decidable
  · have hh : c ≤ j.val := by omega
    have H : (Finset.univ.filter (fun a : Fin n => j ∈ normAllowed F r c a))=(Finset.univ.filter (fun a : Fin n => j ∈ upperAllowed F r a)) := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,normAllowed_mem,or_iff_right hj]
    have Hc : ((corner D r c).filter fun z => colIndex z=j) = (Finset.univ.filter (fun z:D.cells => r ≤ z.val.1 ∧ z.val.2=j.val)) := by
      ext z
      simp only [Finset.mem_filter,corner,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨⟨hr,_⟩,he⟩
        exact ⟨hr,congrArg Fin.val he⟩
      · rintro ⟨hr,he⟩
        exact ⟨⟨hr,he.symm ▸ hh⟩,Fin.ext he⟩
    rw [if_neg hj]
    have a1 := congrArg Finset.card H
    have a2 := upper_allowed_count hF ht j hh
    have a3 := congrArg Finset.card Hc
    have a4 := corner_col_slice_card D r j.val
    calc
      cap (normAllowed F r c) j = _ := by
        convert a1 using 1
        unfold cap
        congr 1
        apply Finset.filter_congr_decidable
      _ = _ := a2
      _ = _ := congrArg (fun t => n-t) (a3.trans a4)
set_option maxHeartbeats 1500000 in
theorem norm_unique {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells} {r c : ℕ}
    (thin : ∀ a, ((F a) ∩ corner D r c).card ≤ 1) :
    ∀ a : Fin n, ∀ j k : Fin (axisN D), j ∉ normAllowed F r c a → k ∉ normAllowed F r c a → j=k := by
  classical
  have obs (a : Fin n) (j : Fin (axisN D)) (hj : j ∉ normAllowed F r c a) :
      ∃ z ∈ F a ∩ corner D r c, z.val.2 = j.val := by
    have hc : c ≤ j.val := by by_contra! h; exact hj ((normAllowed_mem F r c a j).mpr (Or.inl h))
    have ha : j ∉ upperAllowed F r a := fun h => hj ((normAllowed_mem F r c a j).mpr (Or.inr h))
    simp only [upperAllowed,Finset.mem_filter,Finset.mem_univ,true_and] at ha
    push_neg at ha
    obtain ⟨z,hz,hr,he⟩ := ha
    exact ⟨z,Finset.mem_inter.mpr ⟨hz,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr,he.symm ▸ hc⟩⟩,he⟩
  intro a j k hj hk
  obtain ⟨z,hz,he⟩ := obs a j hj
  obtain ⟨w,hw,hf⟩ := obs a k hk
  have h := Finset.card_le_one.mp (thin a) z hz w hw
  exact Fin.ext (he.symm.trans ((congrArg (fun x : D.cells => x.val.2) h).trans hf))
set_option maxHeartbeats 1500000 in
theorem width_physical {D : YoungDiagram} {n r c : ℕ} (f:Fin r → Fin n → Fin (axisN D)) (allowed : Fin n → Finset (Fin (axisN D)))
    (hf : Good (upperP D r c) allowed f) (i : Fin r) (hn : 0 < n) :
    c+n ≤ D.rowLen i.val := by
  classical
  let g (a:Fin n) := (f i a).val
  have hg : Function.Injective g := fun a b he => hf.2.1 i (Fin.ext he)
  have hsub : Finset.univ.image g ⊆ Finset.Ico c (D.rowLen i.val) := by
    intro x hx
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hx
    have H:=(Finset.mem_filter.mp (hf.1 i a).1).2
    exact Finset.mem_Ico.mpr ⟨H.1,YoungDiagram.mem_iff_lt_rowLen.mp H.2⟩
  have H := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hg,Finset.card_univ,Fintype.card_fin,Nat.card_Ico] at H
  omega
set_option maxHeartbeats 1500000 in
theorem rank_upper_disjoint_corner {D : YoungDiagram} {n : ℕ} (hn : 0 < n)
    {F : Fin n → Finset D.cells} (hF : BestFamily F) {r c : ℕ}
    (ht : alpha D n = n*(r+c)+(corner D r c).card)
    (hr : r ≤ axisN D) (hc : c ≤ axisN D) (hrn : r ≤ n) (hrpos : 0 < r)
    (thin : ∀ a, ((F a) ∩ corner D r c).card ≤ 1) :
    ∃ G : Fin n → Finset D.cells,BestFamily G ∧
      (∀ a,(G a).filter (fun x => r ≤ x.val.1) = (F a).filter (fun x => r ≤ x.val.1)) ∧
      delta D n-c ≤ matchingRank (upperArm (Finset.univ\Finset.univ.biUnion G) r c) := by
  classical
  by_cases hq : c ≤ delta D n
  swap
  · exact ⟨F,hF,fun _ => rfl,by omega⟩
  let P := upperP D r c
  let A := normAllowed F r c
  obtain ⟨f,hf,_⟩ := upper_assignment hF ht
  have hfA : Good P A f := ⟨fun i a => ⟨(hf.1 i a).1,(normAllowed_mem F r c a _).mpr (Or.inr (hf.1 i a).2)⟩,hf.2⟩
  have width := width_physical f (upperAllowed F r) hf
  have base : c+n ≤ axisN D := (width ⟨0,hrpos⟩ hn).trans (by exact le_max_right (D.colLen 0) (D.rowLen 0))
  have pord (i k : Fin r) (h : i.val ≤ k.val) : (P k).card ≤ (P i).card := by
    apply Finset.card_le_card
    intro j hj
    have H := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.1,D.up_left_mem h (le_refl _) H.2⟩
  have cord (j k : Fin (axisN D)) (h : c ≤ j.val) (hk : j.val ≤ k.val) : cap A j ≤ cap A k := by
    rw [show A=normAllowed F r c by rfl, norm_cap hF ht, norm_cap hF ht,if_neg (by omega),if_neg (by omega)]
    exact Nat.sub_le_sub_left (Nat.sub_le_sub_right (D.colLen_anti _ _ hk) _) _
  have before (j : Fin (axisN D)) (h : j.val<c) : r ≤ cap A j := by
    rw [show A=normAllowed F r c by rfl, norm_cap hF ht, if_pos h]
    exact hrn
  have common (j : Fin (axisN D)) (h:cap A j < r) (i : Fin r) : j∈P i := by
    by_cases hj : j.val<c
    · exact False.elim (Nat.not_lt_of_ge (before j hj) h)
    have h' := norm_cap hF ht j
    rw [if_neg hj] at h'
    have h'' : 0 < D.colLen j.val-r := by change cap (normAllowed F r c) j < r at h;omega
    have hrj : (r,j.val)∈D := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,D.up_left_mem (Nat.le_of_lt i.isLt) (le_refl _) hrj⟩
  have hpreCols (j : Fin (axisN D)) (hj : c ≤ j.val) (hk : j.val < c+n) (i : Fin r) : j∈P i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,YoungDiagram.mem_iff_lt_rowLen.mpr (hk.trans_le (width i hn))⟩
  have strong (S : Finset (Fin r)) : n*r+(delta D n-c) ≤ (n+1)*(r-S.card)+∑ j : Fin (axisN D),min (cap A j + 1) (degree P S j) := by
    have H := upper_physical_strong_cut hF ht hr hc hq S
    apply H.trans
    apply Nat.add_le_add_left
    apply Finset.sum_le_sum
    intro j _
    apply min_le_min
    · apply Nat.add_le_add_right
      unfold cap
      apply Finset.card_le_card
      intro a ha
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ha ⊢
      exact (normAllowed_mem F r c a j).mpr (Or.inr ha)
    · apply le_of_eq
      unfold degree
      congr 1
      ext i
      simp only [Finset.mem_filter,P]
  obtain ⟨g,u,hg,hI,hVac,hCount⟩ := ordered_arm_disjoint_forbidden P A f hfA (by simpa using hrn) c
    (by simpa using base) pord cord before common (by simpa using hpreCols) (delta D n-c) (by simpa using strong) (norm_unique thin)
  have hg' : Good P (upperAllowed F r) g := by
    refine ⟨?_,hg.2⟩
    intro i a
    have hphys := (hg.1 i a).1
    have hnon := (Finset.mem_filter.mp hphys).2.1
    exact ⟨hphys,((normAllowed_mem F r c a _).mp (hg.1 i a).2).resolve_left (Nat.not_lt_of_ge hnon)⟩
  let E:=opEdges u
  let p : Fin (delta D n-c) ↪ E := (Fin.castLEEmb (by rw [Fintype.card_coe]; exact le_of_eq hCount.symm)).trans (Fintype.equivFin E).symm.toEmbedding
  let row (t : Fin (delta D n-c)) := (p t).val.1
  let col (t : Fin (delta D n-c)) := (p t).val.2
  have mem (t : Fin (delta D n-c)) : u (row t) = some (col t) := by
    simpa only [E,opEdges,Finset.mem_filter,Finset.mem_univ,true_and,row,col] using (p t).property
  have hrow : Function.Injective row := by
    intro i k h
    have h' : col i=col k := Option.some.inj ((mem i).symm.trans (h ▸ mem k))
    exact p.injective (Subtype.ext (Prod.ext h h'))
  have hcol : Function.Injective col := by
    intro i k h
    have h' : row i=row k := hI _ _ _ (mem i) (h.symm ▸ mem k)
    exact p.injective (Subtype.ext (Prod.ext h' h))
  exact upper_replace hF ht g hg' _ row col hrow hcol (fun i => hVac _ _ (mem i))
end FerrersFirst4

namespace FerrersFirst4
open Classical
set_option maxHeartbeats 1500000 in
theorem thin_tr {D : YoungDiagram} {n r c : ℕ} (F : Fin n → Finset D.cells)
    (thin : ∀ a, ((F a) ∩ corner D r c).card ≤ 1) :
    ∀ a, ((trSet (F a)) ∩ corner D.transpose c r).card ≤ 1 := by
  intro a
  have H : trSet ((F a) ∩ corner D r c) = trSet (F a) ∩ corner D.transpose c r := by
    ext y
    obtain ⟨x,rfl⟩ := (trCell D).surjective y
    rw [← tr_corner D r c,mem_trSet,Finset.mem_inter,Finset.mem_inter,mem_trSet,mem_trSet]
  rw [←H,trSet,Finset.card_map]
  exact thin a
set_option maxHeartbeats 1500000 in
theorem thin_preserved {D : YoungDiagram} {n r c : ℕ} (F G : Fin n → Finset D.cells)
    (eqB : ∀ a, (G a).filter (fun x => r ≤ x.val.1) = (F a).filter (fun x => r ≤ x.val.1))
    (thin : ∀ a, ((F a) ∩ corner D r c).card ≤ 1) :
    ∀ a, ((G a) ∩ corner D r c).card ≤ 1 := by
  intro a
  have eq : G a ∩ corner D r c = F a ∩ corner D r c := by
    ext z
    by_cases hz : z ∈ corner D r c
    · have hrow := (Finset.mem_filter.mp hz).2.1
      have hh := Finset.ext_iff.mp (eqB a) z
      simpa only [Finset.mem_inter,hz,and_true,Finset.mem_filter,hrow] using hh
    · simp [hz]
  rw [eq]
  exact thin a
set_option maxHeartbeats 1500000 in
theorem rank_lower_disjoint_corner {D : YoungDiagram} {n : ℕ} (hn : 0 < n)
    {F : Fin n → Finset D.cells} (hF : BestFamily F) {r c : ℕ}
    (ht : alpha D n = n*(r+c)+(corner D r c).card)
    (hr : r ≤ axisN D) (hc : c ≤ axisN D) (hcn : c ≤ n) (hcpos : 0 < c)
    (thin : ∀ a, ((F a) ∩ corner D r c).card ≤ 1) :
    ∃ G : Fin n → Finset D.cells,BestFamily G ∧ (∀ a,upperArm (G a) r c=upperArm (F a) r c) ∧
      delta D n-r ≤ matchingRank (lowerArm (Finset.univ\Finset.univ.biUnion G) r c) := by
  classical
  have hCt : (corner D.transpose c r).card=(corner D r c).card := by
    rw [←tr_corner D r c,trSet,Finset.card_map]
  have ht' : alpha D.transpose n=n*(c+r)+(corner D.transpose c r).card := by rw [alpha_tr,hCt,ht,Nat.add_comm r c]
  obtain ⟨H,hBest,hEq,hRank⟩ := rank_upper_disjoint_corner hn (tr_best hF) ht'
    (by simpa [axisN_tr] using hc) (by simpa [axisN_tr] using hr) hcn hcpos (thin_tr F thin)
  let G (a : Fin n) := untrSet (H a)
  have eg : ∀ a, trSet (G a) = H a := fun a => tr_untr _
  refine ⟨G,untr_best hBest,?_,?_⟩
  · intro a
    ext z
    by_cases hz : z.val.1 < r ∧ c ≤ z.val.2
    · have h := Finset.ext_iff.mp (hEq a) (trCell D z)
      have hr' : c ≤ (trCell D z).val.1 := hz.2
      rw [← eg a] at h
      simpa only [Finset.mem_filter,hr',and_true,mem_trSet,upperArm,hz.1,hz.2] using h
    · simp only [upperArm,Finset.mem_filter,hz,and_false]
  · have Ht : (fun a=>trSet (G a))=H := funext eg
    have H0 := rank_tr (lowerArm (Finset.univ\Finset.univ.biUnion G) r c)
    rw [tr_lower,tr_residual,Ht] at H0
    rw [←H0,←delta_tr D]
    exact hRank
set_option maxHeartbeats 1500000 in
theorem rank_step_rainbow_corner {D : YoungDiagram} {n : ℕ} (hn : 0 < n)
    {F : Fin n → Finset D.cells} (hF : BestFamily F) {r c : ℕ}
    (ht : alpha D n = n*(r+c)+(corner D r c).card)
    (hr : r ≤ axisN D) (hc : c ≤ axisN D) (hrn : r ≤ n) (hcn : c ≤ n) (hrpos : 0 < r) (hcpos : 0 < c)
    (thin : ∀ a, ((F a) ∩ corner D r c).card ≤ 1) :
    ∃ G : Fin (n+1) → Finset D.cells,BestFamily G := by
  classical
  obtain ⟨G,hG,eG,hU⟩ := rank_upper_disjoint_corner hn hF ht hr hc hrn hrpos thin
  obtain ⟨H,hH,eH,hL⟩ := rank_lower_disjoint_corner hn hG ht hr hc hcn hcpos (thin_preserved F G eG thin)
  have he : upperArm (Finset.univ\Finset.univ.biUnion H) r c =
      upperArm (Finset.univ\Finset.univ.biUnion G) r c := by
    ext z
    simp only [upperArm,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_biUnion,not_exists]
    constructor
    · rintro ⟨h,hr',hc'⟩
      refine ⟨?_,hr',hc'⟩
      intro a ha
      have hh : z∈upperArm (G a) r c:=Finset.mem_filter.mpr ⟨ha,hr',hc'⟩
      rw [←eH a] at hh
      exact h a (Finset.mem_filter.mp hh).1
    · rintro ⟨h,hr',hc'⟩
      refine ⟨?_,hr',hc'⟩
      intro a ha
      have hh : z∈upperArm (H a) r c:=Finset.mem_filter.mpr ⟨ha,hr',hc'⟩
      rw [eH a] at hh
      exact h a (Finset.mem_filter.mp hh).1
  apply (arm_rank_step_iff hn ht).mpr
  refine ⟨H,hH,?_,?_⟩
  · omega
  · rw [he]
    omega
end FerrersFirst4

namespace FerrersFirst4
open Classical
set_option maxHeartbeats 1500000 in
theorem strip_corner_thin {D : YoungDiagram} {r c : ℕ}
    (hs : D.colLen c ≤ r+1 ∨ D.rowLen r ≤ c+1) {S : Finset D.cells} (st : Stable S) :
    (S ∩ corner D r c).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hx' := (Finset.mem_inter.mp hx)
  have hy' := (Finset.mem_inter.mp hy)
  have ⟨rx,cx⟩ := (Finset.mem_filter.mp hx'.2).2
  have ⟨ry,cy⟩ := (Finset.mem_filter.mp hy'.2).2
  rcases hs with h | h
  · have Hx := (YoungDiagram.mem_iff_lt_colLen.mp x.property).trans_le ((D.colLen_anti _ _ cx).trans h)
    have Hy := (YoungDiagram.mem_iff_lt_colLen.mp y.property).trans_le ((D.colLen_anti _ _ cy).trans h)
    exact st.1 x hx'.1 y hy'.1 ((Nat.le_antisymm (Nat.le_of_lt_succ Hx) rx).trans (Nat.le_antisymm (Nat.le_of_lt_succ Hy) ry).symm)
  · have Hx := (YoungDiagram.mem_iff_lt_rowLen.mp x.property).trans_le ((D.rowLen_anti _ _ rx).trans h)
    have Hy := (YoungDiagram.mem_iff_lt_rowLen.mp y.property).trans_le ((D.rowLen_anti _ _ ry).trans h)
    exact st.2 x hx'.1 y hy'.1 ((Nat.le_antisymm (Nat.le_of_lt_succ Hx) cx).trans (Nat.le_antisymm (Nat.le_of_lt_succ Hy) cy).symm)
set_option maxHeartbeats 1500000 in
theorem rank_step_strip_corner {D : YoungDiagram} {n : ℕ} (hn : 0 < n)
    {F : Fin n → Finset D.cells} (hF : BestFamily F) {r c : ℕ}
    (ht : alpha D n = n*(r+c)+(corner D r c).card)
    (hr : r ≤ axisN D) (hc : c ≤ axisN D) (hrn : r ≤ n) (hcn : c ≤ n) (hrpos : 0 < r) (hcpos : 0 < c)
    (hs : D.colLen c ≤ r+1 ∨ D.rowLen r ≤ c+1) : ∃ G : Fin (n+1) → Finset D.cells,BestFamily G :=
  rank_step_rainbow_corner hn hF ht hr hc hrn hcn hrpos hcpos (fun a => strip_corner_thin hs (hF.1.1 a))
end FerrersFirst4

namespace FerrersFirst4
open Classical
def DominatesAt {D : YoungDiagram} (c : D.cells → ℕ) (n : ℕ) : Prop :=
  ∀ other : D.cells → ℕ, Proper other → ∀ k ≤ n,pCount other k ≤ pCount c k
set_option maxHeartbeats 1500000 in
theorem dominant_best {D : YoungDiagram} {n : ℕ} {c : D.cells → ℕ} (hc : Proper c) (hdom : DominatesAt c n) :
    BestFamily (colorFamily n c) := by
  classical
  let F:=colorFamily n c
  have good : FamilyGood F := color_good hc n
  refine ⟨good,?_⟩
  intro k hk
  have eq : pCount (complete F) k=pCount c k := by
    unfold pCount
    congr 1
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h
      let i : Fin n := ⟨complete F x,h.trans_le hk⟩
      have hi : x ∈ F i := (complete_iff good x i).1 rfl
      have H : c x = complete F x := (Finset.mem_filter.mp hi).2
      exact H.symm ▸ h
    · intro h
      let i : Fin n := ⟨c x,h.trans_le hk⟩
      have hi : x ∈ F i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
      have H : complete F x = c x := (complete_iff good x i).2 hi
      exact H.symm ▸ h
  have pk : prefixSize F k = pCount (complete F) k := by rw [complete_prefix good hk,Finset.sum_filter];rfl
  change prefixSize F k = _
  rw [pk,eq]
  obtain ⟨w,hw,hm⟩ := exists_color_alpha D k
  exact Nat.le_antisymm (color_count_le hc k) (hm ▸ hdom w hw k hk)
end FerrersFirst4
end

section
namespace FerrersQuotaReserve
open Classical
open SmallFerrersTwoVacancies
open FerrersExterior
open FerrersReachPalette
open FerrersDisjointForbidden
variable {K : Type*} [Fintype K]
set_option maxHeartbeats 1500000 in
theorem ordered_arm_effective_disjoint {r M:ℕ} (P:Fin r → Finset (Fin M))
    (allowed:K → Finset (Fin M)) (f:Fin r → K → Fin M) (hf:Good P allowed f)
    (hRows:r ≤ Fintype.card K) (base:ℕ) (hBase:base+Fintype.card K ≤ M)
    (hPorder:∀ i j:Fin r,i.val ≤ j.val → (P j).card ≤ (P i).card)
    (hCapOrder:∀ j k:Fin M,base ≤ j.val → j.val ≤ k.val → cap allowed j ≤ cap allowed k)
    (hBefore:∀ j:Fin M,j.val < base → r ≤ cap allowed j)
    (hCommon:∀ j,cap allowed j < r → ∀ i,j∈P i)
    (hPrefix:∀ j:Fin M,base ≤ j.val → j.val < base+Fintype.card K → ∀ i,j∈P i)
    (q:ℕ)
    (hStrong:∀ S:Finset (Fin r),Fintype.card K*r+q ≤ 
      (Fintype.card K+1)*(r-S.card)+∑ j:Fin M,min (cap allowed j+1) (degree P S j))
    (hUnique:∀ a j k,0 < cap allowed j → 0 < cap allowed k → j ∉ allowed a → k ∉ allowed a → j=k) :
    ∃ (g:Fin r → K → Fin M) (u:Fin r → Option (Fin M)),Good P allowed g∧(∀ i k j,u i=some j → u k=some j → i=k)∧(∀ i j,u i=some j → Vacant P g i j)∧(opEdges u).card=q := by
  classical
  obtain ⟨E,u,hE,hEr,hEc,hu,hI,hCard⟩:=ordered_arm_aggregate_reserve P allowed f hf hRows base hBase hPorder hCapOrder hBefore hCommon hPrefix q hStrong
  let A (a:K):Finset (Fin M):=allowed a ∪ (Finset.univ.filter fun j=>cap allowed j=0)
  have allow_mem(a:K)(j:Fin M):j∈A a ↔ j∈allowed a ∨ cap allowed j=0:=by simp [A]
  have spread:∀a j k,j∉A a→k∉A a→j=k:=by
    intro a j k hj hk
    have H:¬(j∈allowed a ∨ cap allowed j=0):=fun h=>hj ((allow_mem a j).mpr h)
    have G:¬(k∈allowed a ∨ cap allowed k=0):=fun h=>hk ((allow_mem a k).mpr h)
    exact hUnique a j k (Nat.pos_of_ne_zero (fun e=>H (Or.inr e))) (Nat.pos_of_ne_zero (fun e=>G (Or.inr e))) (fun e=>H (Or.inl e)) (fun e=>G (Or.inl e))
  have capLe (j:Fin M):cap allowed j≤cap A j:=by
    have H:(Finset.univ.filter (fun a:K=>j∈allowed a)).card ≤ (Finset.univ.filter (fun a:K=>j∈A a)).card:=by
      apply Finset.card_le_card
      intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(allow_mem a j).mpr (Or.inl ((Finset.mem_filter.mp ha).2))⟩
    convert H using 1 <;> unfold cap <;> congr 1 <;> apply Finset.filter_congr_decidable
  obtain ⟨F,bad,hAllow,hCount⟩ := FerrersArmConversion.palette_interface A spread
  have hc (j : Fin M) : (E.filter fun p => p.2=j).card + (Finset.univ.filter fun a:F => bad a=j).card  ≤  Fintype.card K := by
    have H0 : (E.filter fun p => p.2=j).card ≤ cap allowed j := by
      convert hEc j using 1 <;> congr 1 <;> apply Finset.filter_congr_decidable
    have H:=H0.trans (capLe j)
    have HH : cap A j + (Finset.univ.filter fun a:F => bad a=j).card = Fintype.card K := by
      unfold cap
      convert hCount j using 1 <;> congr 1 <;> congr 1 <;> ext x <;> simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact (Nat.add_le_add_right H _).trans_eq HH
  obtain ⟨g,hg,hgE⟩:=color_old_disjoint_forbidden P A E hE (fun i => by
    convert hEr i using 1 <;> congr 1 <;> apply Finset.filter_congr_decidable) F bad (fun j => by
    convert hc j using 1 <;> congr 1 <;> congr 1 <;> apply Finset.filter_congr_decidable) hAllow
  have good:Good P allowed g:=by
    refine ⟨?_,hg.2⟩
    intro i a
    refine ⟨(hg.1 i a).1,?_⟩
    rcases (allow_mem a (g i a)).mp (hg.1 i a).2 with H|H
    · exact H
    · have E1:(i,g i a)∈E:=(hgE i (g i a)).mp ⟨a,rfl⟩
      have E2:(i,g i a)∈E.filter (fun p=>p.2=g i a):=Finset.mem_filter.mpr ⟨E1,rfl⟩
      have pos:0<(E.filter fun p=>p.2=g i a).card:=Finset.card_pos.mpr ⟨_,E2⟩
      have Z : (E.filter fun p=>p.2=g i a).card ≤ cap allowed (g i a) := by
        convert hEc (g i a) using 1 <;> congr 1 <;> apply Finset.filter_congr_decidable
      omega
  refine ⟨g,u,good,hI,?_,hCard⟩
  intro i j h
  have H:=hu i j h
  exact ⟨H.1,fun a ha=>H.2 ((hgE i j).mp ⟨a,ha⟩)⟩
end FerrersQuotaReserve
namespace FerrersFirst4
open Classical FerrersExterior FerrersQuotaReserve FerrersReachPalette SmallFerrersTwoVacancies
set_option maxHeartbeats 1500000 in
theorem norm_effective_unique {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells} {r c : ℕ}
    (hn:0 < n)(hF:BestFamily F)(ht:alpha D n=n*(r+c)+(corner D r c).card)
    (thin : ∀ a, (((F a) ∩ corner D r c).filter fun z=>D.colLen z.val.2 < r+n).card ≤ 1) :
    ∀ a : Fin n, ∀ j k : Fin (axisN D), 0<cap (normAllowed F r c) j → 0<cap (normAllowed F r c) k → j ∉ normAllowed F r c a → k ∉ normAllowed F r c a → j=k := by
  classical
  have obs (a : Fin n) (j : Fin (axisN D)) (hj : j ∉ normAllowed F r c a) :
      ∃ z ∈ F a ∩ corner D r c, z.val.2 = j.val := by
    have hc : c ≤ j.val := by by_contra! h; exact hj ((normAllowed_mem F r c a j).mpr (Or.inl h))
    have ha : j ∉ upperAllowed F r a := fun h => hj ((normAllowed_mem F r c a j).mpr (Or.inr h))
    simp only [upperAllowed,Finset.mem_filter,Finset.mem_univ,true_and] at ha
    push_neg at ha
    obtain ⟨z,hz,hr,he⟩ := ha
    exact ⟨z,Finset.mem_inter.mpr ⟨hz,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr,he.symm ▸ hc⟩⟩,he⟩
  intro a j k cj ck hj hk
  obtain ⟨z,hz,he⟩ := obs a j hj
  obtain ⟨w,hw,hf⟩ := obs a k hk
  have narrow(j:Fin (axisN D))(hj:j∉normAllowed F r c a)(pos:0<cap (normAllowed F r c) j):D.colLen j.val<r+n:=by
    have hc':¬j.val<c:=fun H=>hj ((normAllowed_mem F r c a j).mpr (Or.inl H))
    rw [norm_cap hF ht,if_neg hc'] at pos
    omega
  have Z:z∈((F a)∩corner D r c).filter (fun z=>D.colLen z.val.2<r+n):=Finset.mem_filter.mpr ⟨hz,he.symm ▸ narrow j hj cj⟩
  have W:w∈((F a)∩corner D r c).filter (fun z=>D.colLen z.val.2<r+n):=Finset.mem_filter.mpr ⟨hw,hf.symm ▸ narrow k hk ck⟩
  have h := Finset.card_le_one.mp (thin a) z Z w W
  exact Fin.ext (he.symm.trans ((congrArg (fun x : D.cells => x.val.2) h).trans hf))
set_option maxHeartbeats 1500000 in
theorem rank_upper_effective_corner {D : YoungDiagram} {n : ℕ} (hn : 0 < n)
    {F : Fin n → Finset D.cells} (hF : BestFamily F) {r c : ℕ}
    (ht : alpha D n = n*(r+c)+(corner D r c).card)
    (hr : r ≤ axisN D) (hc : c ≤ axisN D) (hrn : r ≤ n) (hrpos : 0 < r)
    (thin : ∀ a, (((F a) ∩ corner D r c).filter fun z=>D.colLen z.val.2 < r+n).card ≤ 1) :
    ∃ G : Fin n → Finset D.cells,BestFamily G ∧
      (∀ a,(G a).filter (fun x => r ≤ x.val.1) = (F a).filter (fun x => r ≤ x.val.1)) ∧
      delta D n-c ≤ matchingRank (upperArm (Finset.univ\Finset.univ.biUnion G) r c) := by
  classical
  by_cases hq : c ≤ delta D n
  swap
  · exact ⟨F,hF,fun _ => rfl,by omega⟩
  let P := upperP D r c
  let A := normAllowed F r c
  obtain ⟨f,hf,_⟩ := upper_assignment hF ht
  have hfA : Good P A f := ⟨fun i a => ⟨(hf.1 i a).1,(normAllowed_mem F r c a _).mpr (Or.inr (hf.1 i a).2)⟩,hf.2⟩
  have width := width_physical f (upperAllowed F r) hf
  have base : c+n ≤ axisN D := (width ⟨0,hrpos⟩ hn).trans (by exact le_max_right (D.colLen 0) (D.rowLen 0))
  have pord (i k : Fin r) (h : i.val ≤ k.val) : (P k).card ≤ (P i).card := by
    apply Finset.card_le_card
    intro j hj
    have H := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.1,D.up_left_mem h (le_refl _) H.2⟩
  have cord (j k : Fin (axisN D)) (h : c ≤ j.val) (hk : j.val ≤ k.val) : cap A j ≤ cap A k := by
    rw [show A=normAllowed F r c by rfl, norm_cap hF ht, norm_cap hF ht,if_neg (by omega),if_neg (by omega)]
    exact Nat.sub_le_sub_left (Nat.sub_le_sub_right (D.colLen_anti _ _ hk) _) _
  have before (j : Fin (axisN D)) (h : j.val<c) : r ≤ cap A j := by
    rw [show A=normAllowed F r c by rfl, norm_cap hF ht, if_pos h]
    exact hrn
  have common (j : Fin (axisN D)) (h:cap A j < r) (i : Fin r) : j∈P i := by
    by_cases hj : j.val<c
    · exact False.elim (Nat.not_lt_of_ge (before j hj) h)
    have h' := norm_cap hF ht j
    rw [if_neg hj] at h'
    have h'' : 0 < D.colLen j.val-r := by change cap (normAllowed F r c) j < r at h;omega
    have hrj : (r,j.val)∈D := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,D.up_left_mem (Nat.le_of_lt i.isLt) (le_refl _) hrj⟩
  have hpreCols (j : Fin (axisN D)) (hj : c ≤ j.val) (hk : j.val < c+n) (i : Fin r) : j∈P i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,YoungDiagram.mem_iff_lt_rowLen.mpr (hk.trans_le (width i hn))⟩
  have strong (S : Finset (Fin r)) : n*r+(delta D n-c) ≤ (n+1)*(r-S.card)+∑ j : Fin (axisN D),min (cap A j + 1) (degree P S j) := by
    have H := upper_physical_strong_cut hF ht hr hc hq S
    apply H.trans
    apply Nat.add_le_add_left
    apply Finset.sum_le_sum
    intro j _
    apply min_le_min
    · apply Nat.add_le_add_right
      unfold cap
      apply Finset.card_le_card
      intro a ha
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ha ⊢
      exact (normAllowed_mem F r c a j).mpr (Or.inr ha)
    · apply le_of_eq
      unfold degree
      congr 1
      ext i
      simp only [Finset.mem_filter,P]
  obtain ⟨g,u,hg,hI,hVac,hCount⟩ := ordered_arm_effective_disjoint P A f hfA (by simpa using hrn) c
    (by simpa using base) pord cord before common (by simpa using hpreCols) (delta D n-c) (by simpa using strong) (norm_effective_unique hn hF ht thin)
  have hg' : Good P (upperAllowed F r) g := by
    refine ⟨?_,hg.2⟩
    intro i a
    have hphys := (hg.1 i a).1
    have hnon := (Finset.mem_filter.mp hphys).2.1
    exact ⟨hphys,((normAllowed_mem F r c a _).mp (hg.1 i a).2).resolve_left (Nat.not_lt_of_ge hnon)⟩
  let E:=opEdges u
  let p : Fin (delta D n-c) ↪ E := (Fin.castLEEmb (by rw [Fintype.card_coe]; exact le_of_eq hCount.symm)).trans (Fintype.equivFin E).symm.toEmbedding
  let row (t : Fin (delta D n-c)) := (p t).val.1
  let col (t : Fin (delta D n-c)) := (p t).val.2
  have mem (t : Fin (delta D n-c)) : u (row t) = some (col t) := by
    simpa only [E,opEdges,Finset.mem_filter,Finset.mem_univ,true_and,row,col] using (p t).property
  have hrow : Function.Injective row := by
    intro i k h
    have h' : col i=col k := Option.some.inj ((mem i).symm.trans (h ▸ mem k))
    exact p.injective (Subtype.ext (Prod.ext h h'))
  have hcol : Function.Injective col := by
    intro i k h
    have h' : row i=row k := hI _ _ _ (mem i) (h.symm ▸ mem k)
    exact p.injective (Subtype.ext (Prod.ext h' h))
  exact upper_replace hF ht g hg' _ row col hrow hcol (fun i => hVac _ _ (mem i))
set_option maxHeartbeats 1500000 in
theorem effective_tr {D : YoungDiagram} {n r c : ℕ} (F : Fin n → Finset D.cells)
    (thin : ∀ a, (((F a) ∩ corner D r c).filter fun z=>D.rowLen z.val.1 < c+n).card ≤ 1) :
    ∀ a, (((trSet (F a)) ∩ corner D.transpose c r).filter fun z=>D.transpose.colLen z.val.2 < c+n).card ≤ 1 := by
  intro a
  have H : trSet (((F a) ∩ corner D r c).filter fun z=>D.rowLen z.val.1 < c+n) =
      ((trSet (F a)) ∩ corner D.transpose c r).filter (fun z=>D.transpose.colLen z.val.2 < c+n) := by
    ext y
    obtain ⟨x,rfl⟩ := (trCell D).surjective y
    rw [← tr_corner D r c]
    simp only [mem_trSet,Finset.mem_filter,Finset.mem_inter,YoungDiagram.colLen_transpose] <;> rfl
  rw [←H,trSet,Finset.card_map]
  exact thin a
set_option maxHeartbeats 1500000 in
theorem effective_row_preserved {D : YoungDiagram} {n r c : ℕ} (F G : Fin n → Finset D.cells)
    (eqB : ∀ a, (G a).filter (fun x => r ≤ x.val.1) = (F a).filter (fun x => r ≤ x.val.1))
    (thin : ∀ a, (((F a) ∩ corner D r c).filter fun z=>D.rowLen z.val.1 < c+n).card ≤ 1) :
    ∀ a, (((G a) ∩ corner D r c).filter fun z=>D.rowLen z.val.1 < c+n).card ≤ 1 := by
  intro a
  have eq : G a ∩ corner D r c = F a ∩ corner D r c := by
    ext z
    by_cases hz : z ∈ corner D r c
    · have hrow := (Finset.mem_filter.mp hz).2.1
      have hh := Finset.ext_iff.mp (eqB a) z
      simpa only [Finset.mem_inter,hz,and_true,Finset.mem_filter,hrow] using hh
    · simp [hz]
  rw [eq]
  exact thin a
set_option maxHeartbeats 1500000 in
theorem rank_lower_effective_corner {D : YoungDiagram} {n : ℕ} (hn : 0 < n)
    {F : Fin n → Finset D.cells} (hF : BestFamily F) {r c : ℕ}
    (ht : alpha D n = n*(r+c)+(corner D r c).card)
    (hr : r ≤ axisN D) (hc : c ≤ axisN D) (hcn : c ≤ n) (hcpos : 0 < c)
    (thin : ∀ a, (((F a) ∩ corner D r c).filter fun z=>D.rowLen z.val.1 < c+n).card ≤ 1) :
    ∃ G : Fin n → Finset D.cells,BestFamily G ∧ (∀ a,upperArm (G a) r c=upperArm (F a) r c) ∧
      delta D n-r ≤ matchingRank (lowerArm (Finset.univ\Finset.univ.biUnion G) r c) := by
  classical
  have hCt : (corner D.transpose c r).card=(corner D r c).card := by
    rw [←tr_corner D r c,trSet,Finset.card_map]
  have ht' : alpha D.transpose n=n*(c+r)+(corner D.transpose c r).card := by rw [alpha_tr,hCt,ht,Nat.add_comm r c]
  obtain ⟨H,hBest,hEq,hRank⟩ := rank_upper_effective_corner hn (tr_best hF) ht'
    (by simpa [axisN_tr] using hc) (by simpa [axisN_tr] using hr) hcn hcpos (effective_tr F thin)
  let G (a : Fin n) := untrSet (H a)
  have eg : ∀ a, trSet (G a) = H a := fun a => tr_untr _
  refine ⟨G,untr_best hBest,?_,?_⟩
  · intro a
    ext z
    by_cases hz : z.val.1 < r ∧ c ≤ z.val.2
    · have h := Finset.ext_iff.mp (hEq a) (trCell D z)
      have hr' : c ≤ (trCell D z).val.1 := hz.2
      rw [← eg a] at h
      simpa only [Finset.mem_filter,hr',and_true,mem_trSet,upperArm,hz.1,hz.2] using h
    · simp only [upperArm,Finset.mem_filter,hz,and_false]
  · have Ht : (fun a=>trSet (G a))=H := funext eg
    have H0 := rank_tr (lowerArm (Finset.univ\Finset.univ.biUnion G) r c)
    rw [tr_lower,tr_residual,Ht] at H0
    rw [←H0,←delta_tr D]
    exact hRank
set_option maxHeartbeats 1500000 in
theorem rank_step_effective_corner {D : YoungDiagram} {n : ℕ} (hn : 0 < n)
    {F : Fin n → Finset D.cells} (hF : BestFamily F) {r c : ℕ}
    (ht : alpha D n = n*(r+c)+(corner D r c).card)
    (hr : r ≤ axisN D) (hc : c ≤ axisN D) (hrn : r ≤ n) (hcn : c ≤ n) (hrpos : 0 < r) (hcpos : 0 < c)
    (thinC : ∀ a, (((F a) ∩ corner D r c).filter fun z=>D.colLen z.val.2 < r+n).card ≤ 1)
    (thinR : ∀ a, (((F a) ∩ corner D r c).filter fun z=>D.rowLen z.val.1 < c+n).card ≤ 1) :
    ∃ G : Fin (n+1) → Finset D.cells,BestFamily G := by
  classical
  obtain ⟨G,hG,eG,hU⟩ := rank_upper_effective_corner hn hF ht hr hc hrn hrpos thinC
  obtain ⟨H,hH,eH,hL⟩ := rank_lower_effective_corner hn hG ht hr hc hcn hcpos (effective_row_preserved F G eG thinR)
  have he : upperArm (Finset.univ\Finset.univ.biUnion H) r c =
      upperArm (Finset.univ\Finset.univ.biUnion G) r c := by
    ext z
    simp only [upperArm,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_biUnion,not_exists]
    constructor
    · rintro ⟨h,hr',hc'⟩
      refine ⟨?_,hr',hc'⟩
      intro a ha
      have hh : z∈upperArm (G a) r c:=Finset.mem_filter.mpr ⟨ha,hr',hc'⟩
      rw [←eH a] at hh
      exact h a (Finset.mem_filter.mp hh).1
    · rintro ⟨h,hr',hc'⟩
      refine ⟨?_,hr',hc'⟩
      intro a ha
      have hh : z∈upperArm (H a) r c:=Finset.mem_filter.mpr ⟨ha,hr',hc'⟩
      rw [eH a] at hh
      exact h a (Finset.mem_filter.mp hh).1
  apply (arm_rank_step_iff hn ht).mpr
  refine ⟨H,hH,?_,?_⟩
  · omega
  · rw [he]
    omega
end FerrersFirst4
end
-- Step mo-203962.R2.H2.R1.H2.R1.H2.R1.H1
-- Credit: @KirAnRumyantsev1
set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_mo_203962_R2_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro D n r c hn hmax h0r h0c hr hc C hC hbest sharp rowthin colthin
  have B : FerrersFirst4.BestFamily (FerrersFirst4.colorFamily n C) := by
    apply FerrersFirst4.dominant_best hC
    intro W hW k hk
    simpa only [FerrersFirst4.pCount_set,OMA.S_mo_203962.prefixCount] using hbest W hW k hk
  have hmax' : n ≤ FerrersFirst4.axisN D := by rw [FerrersFirst4.axisN,max_comm]; exact hmax
  have low : n*(r+c)+(FerrersFirst4.corner D r c).card ≤ FerrersFirst4.pCount C n := by
    rw [FerrersFirst4.pCount_set]
    exact sharp
  have ht := Nat.le_antisymm (FerrersFirst4.alpha_le_corner D n r c) (low.trans (FerrersFirst4.color_count_le hC n))
  have thinR : ∀ a, (((FerrersFirst4.colorFamily n C a) ∩ FerrersFirst4.corner D r c).filter fun z=>D.rowLen z.val.1 < c+n).card ≤ 1 := by
    intro a
    have eq : ((FerrersFirst4.colorFamily n C a ∩ FerrersFirst4.corner D r c).filter fun z=>D.rowLen z.val.1<c+n) =
        Finset.univ.filter (fun x : D.cells => C x=a.val ∧ r ≤ x.val.1 ∧ c ≤ x.val.2 ∧ D.rowLen x.val.1<c+n) := by
      ext z
      simp only [FerrersFirst4.colorFamily,FerrersFirst4.corner,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and,and_assoc]
    rw [eq]
    exact rowthin a
  have thinC : ∀ a, (((FerrersFirst4.colorFamily n C a) ∩ FerrersFirst4.corner D r c).filter fun z=>D.colLen z.val.2 < r+n).card ≤ 1 := by
    intro a
    have eq : ((FerrersFirst4.colorFamily n C a ∩ FerrersFirst4.corner D r c).filter fun z=>D.colLen z.val.2<r+n) =
        Finset.univ.filter (fun x : D.cells => C x=a.val ∧ r ≤ x.val.1 ∧ c ≤ x.val.2 ∧ D.colLen x.val.2<r+n) := by
      ext z
      simp only [FerrersFirst4.colorFamily,FerrersFirst4.corner,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and,and_assoc]
    rw [eq]
    exact colthin a
  obtain ⟨G,hG⟩ := FerrersFirst4.rank_step_effective_corner hn B ht (hr.trans hmax') (hc.trans hmax') hr hc h0r h0c thinC thinR
  obtain ⟨T,hT,hopt⟩ := FerrersFirst4.best_completes hG
  refine ⟨T,hT,?_⟩
  intro W hW k hk
  simpa only [FerrersFirst4.pCount_set,OMA.S_mo_203962.prefixCount] using hopt W hW k hk
