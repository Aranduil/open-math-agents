import OMAReductions.R_opg_the_4x5_chessboard_complex_is_the_complement_of_a_link_which_link_R2

open OMA.S_opg_the_4x5_chessboard_complex_is_the_complement_of_a_link_which_link
open Set Function
namespace Layered

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
structure Flip where
  a : Cell
  b : Cell
  c : Cell
  d : Cell
  deriving DecidableEq, Repr

namespace Flip
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def start (f : Flip) := [f.a, f.b]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def finish (f : Flip) := [f.c, f.d]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def verts (f : Flip) := f.start ++ f.finish
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def rev (f : Flip) : Flip := ⟨f.c,f.d,f.a,f.b⟩
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def lower (f : Flip) : List (Finset Cell) := [{f.a,f.b,f.c}, {f.a,f.b,f.d}]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def upper (f : Flip) := f.rev.lower
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def patch (f : Flip) (l : List (Finset Cell)) :=
  f.upper ++ l.filter (fun s => !(f.lower.contains s))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def regular (f : Flip) : Bool :=
  f.verts.all (fun i => f.verts.all (fun j => i == j || (i.1 != j.1 && i.2 != j.2))) &&
  decide f.verts.Nodup
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def canFlip (f : Flip) (l : List (Finset Cell)) : Bool :=
  f.regular && f.lower.all (fun s => l.contains s) &&
  l.all (fun s => (!(decide (f.c ∈ s) && decide (f.d ∈ s))) &&
    (!(decide (f.a ∈ s) && decide (f.b ∈ s)) || f.lower.contains s))
end Flip

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def run (l : List (Finset Cell)) : List Flip → List (Finset Cell)
  | [] => l
  | f :: fs => run (f.patch l) fs
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def legal (l : List (Finset Cell)) : List Flip → Bool
  | [] => true
  | f :: fs => f.canFlip l && legal (f.patch l) fs

noncomputable section

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
abbrev X := ↥IdealChessboard
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def Supported (x : X) (s : Finset Cell) := ∀ i, 0 < x.val i → i ∈ s
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def sheet (l : List (Finset Cell)) : Set X := {x | ∃ s ∈ l, Supported x s}
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def region (f : Flip) : Set X := {x | Supported x f.verts.toFinset}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma supported_closed (s : Finset Cell) : IsClosed {x : X | Supported x s} := by
  have h : {x : X | Supported x s} = ⋂ i : Cell, ⋂ (_ : i ∉ s), {x : X | x.val i ≤ 0} := by
    ext x
    simp only [mem_ofPred_eq, Supported, mem_iInter]
    constructor
    · exact fun p i hi => le_of_not_gt fun h' => hi (p i h')
    · exact fun p i hi => Classical.byContradiction fun h' => hi.not_ge (p i h')
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma sheet_closed (l : List (Finset Cell)) : IsClosed (sheet l) := by
  have h : sheet l = ⋃ s ∈ l.toFinset, {x : X | Supported x s} := by
    ext x
    simp [sheet]
  rw [h]
  exact l.toFinset.finite_toSet.isClosed_biUnion fun s _ => supported_closed s

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def Flip.travel (f : Flip) (x : ChessCoordinates) (t : ℝ) : ChessCoordinates :=
  WithLp.toLp 2 fun i => x i +
    (if i = f.c then t else 0) + (if i = f.d then t else 0) -
    (if i = f.a then t else 0) - (if i = f.b then t else 0)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def Flip.width (f : Flip) (x : ChessCoordinates) := min (x f.a) (x f.b)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma Flip.continuous_travel (f : Flip) :
    Continuous (fun p : ChessCoordinates × ℝ => f.travel p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Cell => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  dsimp
  split_ifs <;> fun_prop

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma Flip.continuous_width (f : Flip) : Continuous f.width := by
  unfold width
  fun_prop

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma Flip.travel_zero (f : Flip) (x : ChessCoordinates) : f.travel x 0 = x := by
  ext i
  simp [travel]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma Flip.travel_add (f : Flip) (x : ChessCoordinates) (s t : ℝ) :
    f.travel (f.travel x s) t = f.travel x (s+t) := by
  ext i
  simp only [travel, PiLp.toLp_apply, ite_add_zero]
  ring

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma Flip.travel_rev (f : Flip) (x : ChessCoordinates) (s : ℝ) :
    f.rev.travel x s = f.travel x (-s) := by
  ext i
  have hn (i j : Cell) : (if i = j then -s else 0) = -(if i = j then s else 0) := by
    split <;> simp
  change x i + (if i = f.a then s else 0) + (if i = f.b then s else 0)
    - (if i = f.c then s else 0) - (if i = f.d then s else 0) =
    x i + (if i = f.c then -s else 0) + (if i = f.d then -s else 0)
    - (if i = f.a then -s else 0) - (if i = f.b then -s else 0)
  rw [hn,hn,hn,hn]
  abel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma Flip.sum_travel (f : Flip) (x : ChessCoordinates) (s : ℝ) :
    ∑ i, f.travel x s i = ∑ i, x i := by
  simp [travel, Finset.sum_sub_distrib, Finset.sum_add_distrib]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma Flip.regular_iff (f : Flip) : f.regular = true ↔
    (∀ i ∈ f.verts, ∀ j ∈ f.verts, i ≠ j → i.1 ≠ j.1 ∧ i.2 ≠ j.2) ∧ f.verts.Nodup := by
  simp only [regular, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne, decide_eq_true_eq]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨fun i hi j hj hij => (h i hi j hj).resolve_left hij,k⟩
  · rintro ⟨h,k⟩
    exact ⟨fun i hi j hj => or_iff_not_imp_left.mpr (h i hi j hj),k⟩

namespace Flip

variable {f : Flip}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma distinct (h : f.regular = true) :
    f.a ≠ f.b ∧ f.a ≠ f.c ∧ f.a ≠ f.d ∧ f.b ≠ f.c ∧ f.b ≠ f.d ∧ f.c ≠ f.d := by
  have h' := (f.regular_iff.mp h).2
  simp [verts, start, finish] at h'
  tauto

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma rev_regular (h : f.regular = true) : f.rev.regular = true := by
  have hp : f.rev.verts.Perm f.verts := List.perm_append_comm
  obtain ⟨hr,hn⟩ := regular_iff f |>.mp h
  exact (regular_iff _).mpr ⟨fun i hi j hj =>
    hr i (hp.mem_iff.mp hi) j (hp.mem_iff.mp hj), hp.nodup_iff.mpr hn⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
@[simp] lemma rev_rev (f : Flip) : f.rev.rev = f := rfl

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma at_corners (h : f.regular = true) (x : ChessCoordinates) (s : ℝ) :
    f.travel x s f.a = x f.a - s ∧ f.travel x s f.b = x f.b - s ∧
    f.travel x s f.c = x f.c + s ∧ f.travel x s f.d = x f.d + s := by
  obtain ⟨u,v,w,p,q,r⟩ := distinct h
  simp [travel, u, v, w, p, q, r, u.symm, v.symm, w.symm, p.symm, q.symm, r.symm]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma widths (h : f.regular = true) (x : ChessCoordinates) (s : ℝ) :
    f.width (f.travel x s) = f.width x - s ∧
    f.rev.width (f.travel x s) = f.rev.width x + s := by
  obtain ⟨ha,hb,hc,hd⟩ := at_corners h x s
  change min (f.travel x s f.a) (f.travel x s f.b) = f.width x - s ∧ min (f.travel x s f.c) (f.travel x s f.d) = min (x f.c) (x f.d) + s
  simp only [width, ha, hb, hc, hd, sub_eq_add_neg, min_add_add_right, and_self]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma width_nonneg (f : Flip) (x : X) : 0 ≤ f.width x.val :=
  le_min (x.property.1 _) (x.property.1 _)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma faces (hreg : f.regular = true) (x : X) :
    x ∈ sheet f.lower ↔ x ∈ region f ∧ f.rev.width x.val = 0 := by
  obtain ⟨u,v,w,p,q,r⟩ := distinct hreg
  have hz (j : Cell) := x.property.1 j
  have hh : f.rev.width x.val = 0 ↔ x.val f.c = 0 ∨ x.val f.d = 0 := by
    change min (x.val f.c) (x.val f.d) = 0 ↔ _
    rcases le_total (x.val f.c) (x.val f.d) with u|u
    · rw [min_eq_left u]
      exact ⟨Or.inl, fun h => h.elim id (fun z => le_antisymm (u.trans_eq z) (hz _))⟩
    · rw [min_eq_right u]
      exact ⟨Or.inr, fun h => h.elim (fun z => le_antisymm (u.trans_eq z) (hz _)) id⟩
  rw [hh]
  simp only [sheet, region, Supported, mem_ofPred_eq, lower, List.mem_cons,
    List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, List.mem_toFinset,
    verts, start, finish, List.cons_append, List.nil_append, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro (h|h)
    · refine ⟨fun i hi => ?_, ?_⟩
      · specialize h i hi
        tauto
      · by_cases hd : x.val f.d = 0
        · exact Or.inr hd
        · have hh' := h _ (lt_of_le_of_ne (hz _) (Ne.symm hd))
          grind
    · refine ⟨fun i hi => ?_, ?_⟩
      · specialize h i hi
        tauto
      · by_cases hc : x.val f.c = 0
        · exact Or.inl hc
        · have hh' := h _ (lt_of_le_of_ne (hz _) (Ne.symm hc))
          grind
  · rintro ⟨h, hc|hd⟩
    · right
      intro i hi
      have hne : i ≠ f.c := fun e => hi.ne' (by rw [e, hc])
      specialize h i hi
      tauto
    · left
      intro i hi
      have hne : i ≠ f.d := fun e => hi.ne' (by rw [e, hd])
      specialize h i hi
      tauto

end Flip

namespace Flip
variable {f : Flip}
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma rev_region (f : Flip) : region f.rev = region f := by
  have hp : f.rev.verts.Perm f.verts := List.perm_append_comm
  unfold region
  rw [show f.rev.verts.toFinset = f.verts.toFinset by ext i; simpa using hp.mem_iff (a:=i)]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma travel_valid (h : f.regular = true) (x : X) (hx : x ∈ region f)
    (t : ℝ) (ht : 0 ≤ t) (hw : t ≤ f.width x.val) :
    f.travel x.val t ∈ IdealChessboard ∧
    ∀ i, 0 < f.travel x.val t i → i ∈ f.verts.toFinset := by
  have supp (i) (hi : 0 < f.travel x.val t i) : i ∈ f.verts.toFinset := by
    by_contra hh
    have hv : x.val i ≤ 0 := not_lt.mp fun hp => hh (hx i hp)
    simp [verts,start,finish] at hh
    simp [travel,hh,hv.not_gt] at hi
  obtain ⟨ha,hb,hc,hd⟩ := at_corners h x.val t
  have hz := x.property.1
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hw
  refine ⟨⟨?_, (f.sum_travel x.val t).trans x.property.2.1, ?_, ?_⟩, supp⟩
  · intro i
    by_cases ea : i = f.a
    · rw [ea,ha]
      exact sub_nonneg.mpr h₁
    by_cases eb : i = f.b
    · rw [eb,hb]
      exact sub_nonneg.mpr h₂
    simp only [travel, PiLp.toLp_apply, if_neg ea, if_neg eb, sub_zero]
    exact add_nonneg (add_nonneg (hz i) (ite_nonneg ht le_rfl)) (ite_nonneg ht le_rfl)
  · intro i j hij hi hj
    exact (f.regular_iff.mp h).1 _ (List.mem_toFinset.mp (supp i hi))
      _ (List.mem_toFinset.mp (supp j hj)) hij
  · rcases ht.eq_or_lt with he|hp
    · rw [← he, travel_zero]
      exact x.property.2.2.2
    · exact ⟨f.c,f.d,(distinct h).2.2.2.2.2, hc.symm ▸ add_pos_of_nonneg_of_pos (hz _) hp,
        hd.symm ▸ add_pos_of_nonneg_of_pos (hz _) hp⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def ends (f : Flip) (x : ChessCoordinates) := f.travel x (f.width x)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma continuous_ends (f : Flip) : Continuous f.ends :=
  f.continuous_travel.comp (continuous_id.prodMk f.continuous_width)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma exits (h : f.regular = true) (x : X) (hx : x ∈ region f) :
    ∃ y : X, y ∈ sheet f.upper ∧ y.val = f.ends x.val := by
  obtain ⟨hy,hs⟩ := travel_valid h x hx _ (width_nonneg f x) le_rfl
  refine ⟨⟨_,hy⟩,(faces (rev_regular h) _).mpr ?_, rfl⟩
  rw [rev_region, rev_rev]
  exact ⟨hs,(widths h _ _).1.trans (sub_self _)⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma ends_inverse (h : f.regular = true) (x : X) (hx : x ∈ sheet f.lower) :
    f.rev.ends (f.ends x.val) = x.val := by
  have hz := ((faces h x).mp hx).2
  unfold ends
  rw [(widths h _ _).2, hz, zero_add, travel_rev, travel_add, add_neg_cancel, travel_zero]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def flipMap (h : f.regular = true) (x : ↥(sheet f.lower)) : ↥(sheet f.upper) :=
  ⟨⟨f.ends x.val.val,(travel_valid h x.val ((faces h _).mp x.property).1 _
      (width_nonneg f x.val) le_rfl).1⟩, by
    obtain ⟨y,hy,he⟩ := exits h x.val ((faces h _).mp x.property).1
    exact (show y = (⟨f.ends x.val.val,_⟩ : X) from Subtype.ext he) ▸ hy⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma continuous_flipMap (h : f.regular = true) : Continuous (flipMap h) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  exact f.continuous_ends.comp (continuous_subtype_val.comp continuous_subtype_val)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def switch (h : f.regular = true) : ↥(sheet f.lower) ≃ₜ ↥(sheet f.upper) where
  toFun := flipMap h
  invFun := flipMap (rev_regular h)
  left_inv x := Subtype.ext (Subtype.ext (ends_inverse h x.val x.property))
  right_inv y := Subtype.ext (Subtype.ext (ends_inverse (rev_regular h) y.val y.property))
  continuous_toFun := continuous_flipMap h
  continuous_invFun := continuous_flipMap (rev_regular h)

end Flip

namespace Flip
variable {f : Flip} {l : List (Finset Cell)}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def outside (f : Flip) (l : List (Finset Cell)) :=
  l.filter (fun s => !(f.lower.contains s))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma split_rule (h : f.canFlip l = true) :
    f.regular = true ∧ (∀ s ∈ f.lower, s ∈ l) ∧
    ∀ s ∈ l, ¬ (f.c ∈ s ∧ f.d ∈ s) ∧ (¬ (f.a ∈ s ∧ f.b ∈ s) ∨ s ∈ f.lower) := by
  simpa only [canFlip, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    Bool.or_eq_true, Bool.not_eq_true', Ne, decide_eq_true_eq,
    Bool.eq_false_iff, and_assoc] using h

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma split_sheet (h : f.canFlip l = true) :
    sheet l = sheet f.lower ∪ sheet (f.outside l) := by
  ext x
  change (∃ s ∈ l, Supported x s) ↔ (∃ s ∈ f.lower, Supported x s) ∨
    (∃ s ∈ f.outside l, Supported x s)
  constructor
  · rintro ⟨s,hs,hh⟩
    by_cases he : s ∈ f.lower
    · exact Or.inl ⟨s,he,hh⟩
    · exact Or.inr ⟨s,List.mem_filter.mpr ⟨hs,by simpa using he⟩,hh⟩
  · rintro (⟨s,hs,hh⟩|⟨s,hs,hh⟩)
    · exact ⟨s,(split_rule h).2.1 s hs,hh⟩
    · exact ⟨s,(List.mem_filter.mp hs).1,hh⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma split_patch (f : Flip) (l : List (Finset Cell)) :
    sheet (f.patch l) = sheet f.upper ∪ sheet (f.outside l) := by
  ext x
  simp only [sheet, patch, outside, mem_ofPred_eq, mem_union, List.mem_append]
  grind

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma outside_ends (h : f.canFlip l = true) (x : X) (hx : x ∈ sheet (f.outside l)) :
    f.ends x.val = x.val ∧ f.rev.ends x.val = x.val := by
  obtain ⟨s,hs,hh⟩ := hx
  obtain ⟨hl,hnot⟩ := List.mem_filter.mp hs
  have hm : s ∉ f.lower := by simpa using hnot
  obtain ⟨hcd,hab⟩ := (split_rule h).2.2 s hl
  have hw : f.width x.val = 0 := le_antisymm (not_lt.mp fun hp =>
    (hab.resolve_right hm) ⟨hh _ (lt_min_iff.mp hp).1,hh _ (lt_min_iff.mp hp).2⟩)
    (f.width_nonneg x)
  have hr : f.rev.width x.val = 0 := le_antisymm (not_lt.mp fun hp =>
    hcd ⟨hh _ (lt_min_iff.mp hp).1,hh _ (lt_min_iff.mp hp).2⟩) (f.rev.width_nonneg x)
  simp [ends, hw, hr, travel_zero]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma step_forward (h : f.canFlip l = true) (x : ↥(sheet l)) :
    ∃ y : ↥(sheet (f.patch l)), y.val.val = f.ends x.val.val := by
    have hr := (split_rule h).1
    have hx := x.property
    simp only [split_sheet h] at hx
    rcases hx with h₁|h₂
    · obtain ⟨y,hy,e⟩ := exits hr x.val ((faces hr _).mp h₁).1
      exact ⟨⟨y,by rw [split_patch]; exact Or.inl hy⟩,e⟩
    · exact ⟨⟨x.val,by rw [split_patch]; exact Or.inr h₂⟩,(outside_ends h x.val h₂).1.symm⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def step (h : f.canFlip l = true) : ↥(sheet l) ≃ₜ ↥(sheet (f.patch l)) := by
  have hr := (split_rule h).1
  have hf := step_forward h
  have hg (x : ↥(sheet (f.patch l))) :
      ∃ y : ↥(sheet l), y.val.val = f.rev.ends x.val.val := by
    have hx := x.property
    simp only [split_patch] at hx
    rcases hx with h₁|h₂
    · obtain ⟨y,hy,e⟩ := exits (rev_regular hr) x.val ((faces (rev_regular hr) _).mp h₁).1
      exact ⟨⟨y,by rw [split_sheet h]; exact Or.inl hy⟩,e⟩
    · exact ⟨⟨x.val,by rw [split_sheet h]; exact Or.inr h₂⟩,(outside_ends h x.val h₂).2.symm⟩
  let F := fun x => (hf x).choose
  let G := fun x => (hg x).choose
  have hF (x) : (F x).val.val = f.ends x.val.val := (hf x).choose_spec
  have hG (x) : (G x).val.val = f.rev.ends x.val.val := (hg x).choose_spec
  refine ⟨⟨F,G,?_,?_⟩,?_,?_⟩
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    rw [hG,hF]
    have hx := x.property
    simp only [split_sheet h] at hx
    rcases hx with ha|hb
    · exact ends_inverse hr _ ha
    · rw [(outside_ends h _ hb).1, (outside_ends h _ hb).2]
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    rw [hF,hG]
    have hx := x.property
    simp only [split_patch] at hx
    rcases hx with ha|hb
    · exact ends_inverse (rev_regular hr) _ ha
    · rw [(outside_ends h _ hb).2, (outside_ends h _ hb).1]
  · change Continuous F
    refine continuous_induced_rng.mpr (continuous_induced_rng.mpr ?_)
    simp only [Function.comp_def,hF]
    exact f.continuous_ends.comp (continuous_subtype_val.comp continuous_subtype_val)
  · change Continuous G
    refine continuous_induced_rng.mpr (continuous_induced_rng.mpr ?_)
    simp only [Function.comp_def,hG]
    exact f.rev.continuous_ends.comp (continuous_subtype_val.comp continuous_subtype_val)

end Flip

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def page : List (Finset Cell) := [
  {(0,0),(1,2),(3,1)},
  {(1,2),(2,1),(0,4)},
  {(0,0),(2,3),(1,4)},
  {(0,0),(1,2),(2,1)},
  {(3,4),(2,3),(0,1)},
  {(0,0),(3,2),(2,1)},
  {(2,4),(1,0),(0,3)},
  {(0,0),(3,4),(2,3)},
  {(3,2),(2,1),(0,4)},
  {(1,1),(3,2),(0,4)},
  {(2,2),(1,0),(0,3)},
  {(0,0),(3,4),(1,3)},
  {(3,1),(2,0),(0,2)},
  {(1,2),(3,1),(2,0)},
  {(1,2),(2,0),(0,4)},
  {(0,0),(1,1),(3,2)},
  {(2,4),(3,0),(0,3)},
  {(2,2),(3,3),(1,0)},
  {(3,4),(1,3),(0,1)},
  {(0,0),(2,2),(1,4)},
  {(2,4),(0,1),(3,0)},
  {(2,4),(1,3),(0,1)},
  {(3,3),(1,0),(0,2)},
  {(3,3),(2,0),(0,2)},
  {(1,1),(2,2),(3,3)},
  {(0,0),(1,1),(2,2)},
  {(1,4),(3,0),(0,3)},
  {(2,2),(1,4),(0,3)},
  {(2,3),(0,1),(3,0)},
  {(2,3),(1,4),(3,0)},
  {(0,0),(2,4),(3,1)},
  {(0,0),(2,4),(1,3)},
  {(3,1),(1,0),(0,2)},
  {(2,4),(3,1),(1,0)},
  {(3,3),(2,0),(0,4)},
  {(1,1),(3,3),(0,4)}]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def movie : List Flip := [
  ⟨(0,0),(3,1),(2,4),(1,2)⟩,
  ⟨(2,0),(0,4),(3,3),(1,2)⟩,
  ⟨(2,4),(1,0),(3,1),(0,3)⟩,
  ⟨(1,1),(3,3),(2,2),(0,4)⟩,
  ⟨(1,2),(0,4),(3,3),(2,1)⟩,
  ⟨(1,0),(0,3),(2,2),(3,1)⟩,
  ⟨(2,4),(3,1),(1,2),(0,3)⟩,
  ⟨(2,2),(3,3),(1,0),(0,4)⟩,
  ⟨(1,2),(2,1),(0,0),(3,3)⟩,
  ⟨(2,2),(0,3),(3,1),(1,4)⟩,
  ⟨(1,2),(3,1),(2,0),(0,3)⟩,
  ⟨(2,4),(0,3),(1,2),(3,0)⟩,
  ⟨(3,3),(0,4),(2,1),(1,0)⟩,
  ⟨(2,2),(1,0),(3,1),(0,4)⟩,
  ⟨(0,0),(1,2),(3,3),(2,4)⟩,
  ⟨(2,2),(1,4),(0,0),(3,1)⟩,
  ⟨(3,1),(0,3),(1,4),(2,0)⟩,
  ⟨(2,4),(3,0),(1,2),(0,1)⟩,
  ⟨(3,3),(1,0),(2,1),(0,2)⟩,
  ⟨(2,1),(0,4),(3,2),(1,0)⟩,
  ⟨(0,0),(1,4),(2,3),(3,1)⟩,
  ⟨(3,1),(2,0),(1,4),(0,2)⟩,
  ⟨(0,1),(3,0),(2,3),(1,2)⟩,
  ⟨(2,4),(1,2),(3,3),(0,1)⟩,
  ⟨(2,0),(0,2),(3,3),(1,4)⟩,
  ⟨(3,1),(1,4),(2,3),(0,2)⟩,
  ⟨(2,3),(0,1),(3,4),(1,2)⟩,
  ⟨(3,3),(1,2),(0,1),(2,0)⟩,
  ⟨(3,3),(0,2),(2,1),(1,4)⟩,
  ⟨(3,1),(0,2),(2,3),(1,0)⟩,
  ⟨(2,3),(1,4),(3,0),(0,2)⟩,
  ⟨(3,4),(2,3),(0,0),(1,2)⟩,
  ⟨(3,3),(2,0),(1,4),(0,1)⟩,
  ⟨(1,2),(0,1),(3,4),(2,0)⟩,
  ⟨(3,3),(2,1),(0,0),(1,4)⟩,
  ⟨(3,1),(1,0),(2,3),(0,4)⟩,
  ⟨(1,4),(0,2),(2,1),(3,0)⟩,
  ⟨(0,0),(2,3),(1,2),(3,1)⟩,
  ⟨(1,2),(2,0),(3,4),(0,3)⟩,
  ⟨(3,4),(0,1),(1,3),(2,0)⟩,
  ⟨(0,0),(2,1),(3,2),(1,4)⟩,
  ⟨(1,0),(0,4),(2,3),(3,2)⟩,
  ⟨(1,4),(3,0),(2,1),(0,3)⟩,
  ⟨(2,3),(3,1),(1,2),(0,4)⟩,
  ⟨(3,2),(0,4),(1,1),(2,3)⟩,
  ⟨(3,0),(0,3),(1,2),(2,1)⟩,
  ⟨(2,1),(1,4),(3,2),(0,3)⟩,
  ⟨(2,3),(1,2),(3,0),(0,4)⟩,
  ⟨(1,1),(3,2),(0,0),(2,3)⟩,
  ⟨(1,2),(0,3),(3,4),(2,1)⟩,
  ⟨(3,2),(2,1),(1,0),(0,3)⟩,
  ⟨(1,4),(0,3),(3,2),(2,0)⟩,
  ⟨(2,3),(0,4),(1,1),(3,0)⟩,
  ⟨(1,2),(3,0),(2,1),(0,4)⟩,
  ⟨(0,0),(3,2),(2,3),(1,4)⟩,
  ⟨(3,4),(1,2),(0,0),(2,1)⟩,
  ⟨(2,1),(0,3),(3,4),(1,0)⟩,
  ⟨(1,4),(2,0),(3,2),(0,1)⟩,
  ⟨(2,3),(3,0),(1,1),(0,2)⟩,
  ⟨(1,1),(0,4),(2,2),(3,0)⟩,
  ⟨(0,0),(3,4),(2,1),(1,3)⟩,
  ⟨(2,1),(1,0),(3,4),(0,2)⟩,
  ⟨(0,1),(2,0),(3,2),(1,3)⟩,
  ⟨(3,2),(1,4),(2,3),(0,1)⟩,
  ⟨(3,4),(2,1),(1,3),(0,2)⟩,
  ⟨(1,0),(0,2),(3,4),(2,3)⟩,
  ⟨(1,3),(0,1),(3,2),(2,4)⟩,
  ⟨(2,3),(3,2),(0,1),(1,0)⟩,
  ⟨(3,4),(1,3),(2,0),(0,2)⟩,
  ⟨(2,1),(0,2),(1,3),(3,0)⟩,
  ⟨(2,3),(0,2),(1,1),(3,4)⟩,
  ⟨(2,4),(1,3),(0,0),(3,2)⟩,
  ⟨(3,2),(0,1),(2,4),(1,0)⟩,
  ⟨(2,3),(1,0),(3,4),(0,1)⟩,
  ⟨(2,1),(3,0),(1,3),(0,4)⟩,
  ⟨(1,1),(2,3),(0,0),(3,4)⟩,
  ⟨(3,4),(0,2),(1,1),(2,0)⟩,
  ⟨(0,0),(1,3),(3,2),(2,1)⟩,
  ⟨(3,2),(1,0),(2,4),(0,3)⟩,
  ⟨(2,4),(0,1),(3,3),(1,0)⟩,
  ⟨(3,0),(0,4),(2,2),(1,3)⟩,
  ⟨(0,0),(1,1),(2,2),(3,4)⟩,
  ⟨(3,4),(2,0),(1,1),(0,3)⟩,
  ⟨(2,1),(1,3),(3,2),(0,4)⟩,
  ⟨(2,2),(0,4),(3,1),(1,3)⟩,
  ⟨(2,0),(0,3),(1,1),(3,2)⟩,
  ⟨(1,1),(3,4),(2,2),(0,3)⟩,
  ⟨(3,2),(1,3),(2,0),(0,4)⟩,
  ⟨(2,2),(3,1),(0,0),(1,3)⟩,
  ⟨(3,2),(0,3),(1,1),(2,4)⟩,
  ⟨(3,4),(0,3),(2,2),(1,0)⟩,
  ⟨(1,1),(2,2),(3,0),(0,3)⟩,
  ⟨(3,2),(2,0),(1,1),(0,4)⟩,
  ⟨(1,3),(0,4),(3,1),(2,0)⟩,
  ⟨(0,0),(2,2),(3,4),(1,3)⟩,
  ⟨(3,2),(2,4),(0,0),(1,1)⟩,
  ⟨(3,4),(1,0),(2,2),(0,1)⟩,
  ⟨(1,1),(0,3),(2,4),(3,0)⟩,
  ⟨(1,3),(2,0),(3,1),(0,2)⟩,
  ⟨(3,1),(0,4),(1,2),(2,0)⟩,
  ⟨(0,0),(2,4),(1,1),(3,3)⟩,
  ⟨(0,1),(1,0),(2,2),(3,3)⟩,
  ⟨(2,2),(3,4),(1,3),(0,1)⟩,
  ⟨(1,1),(3,0),(2,4),(0,2)⟩,
  ⟨(3,3),(0,1),(2,2),(1,4)⟩,
  ⟨(2,2),(1,3),(0,1),(3,0)⟩,
  ⟨(3,0),(0,2),(2,4),(1,3)⟩,
  ⟨(1,1),(2,4),(3,3),(0,2)⟩,
  ⟨(3,3),(1,4),(0,0),(2,2)⟩,
  ⟨(2,2),(0,1),(1,4),(3,0)⟩,
  ⟨(1,3),(3,0),(2,4),(0,1)⟩,
  ⟨(1,3),(0,2),(2,4),(3,1)⟩,
  ⟨(3,3),(2,4),(1,0),(0,2)⟩,
  ⟨(1,1),(0,2),(3,3),(2,0)⟩,
  ⟨(0,0),(3,3),(1,1),(2,2)⟩,
  ⟨(2,2),(3,0),(1,4),(0,3)⟩,
  ⟨(1,4),(0,1),(2,3),(3,0)⟩,
  ⟨(3,1),(1,3),(0,0),(2,4)⟩,
  ⟨(2,4),(0,2),(3,1),(1,0)⟩,
  ⟨(1,1),(2,0),(3,3),(0,4)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
def checked : legal page movie = true ∧ (run page movie).isPerm page = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma fill_rooks (x : X) : ∃ σ : Equiv.Perm (Fin 5), ∀ i : Cell, 0 < x.val i →
    σ i.1.castSucc = i.2 := by
  let S := {i : Cell // 0 < x.val i}
  let a (i : S) := i.val.1.castSucc
  let b (i : S) := i.val.2
  have ha : Injective a := by
    intro i j e
    apply Subtype.ext
    by_contra h
    exact (x.property.2.2.1 _ _ h i.property j.property).1 (Fin.castSucc_injective _ e)
  have hb : Injective b := by
    intro i j e
    apply Subtype.ext
    by_contra h
    exact (x.property.2.2.1 _ _ h i.property j.property).2 e
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair a b ha hb
  exact ⟨σ,fun i hi => hσ ⟨i,hi⟩⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def covers (fs : List Flip) : Prop :=
  ∀ i j k l : Fin 5, [i,j,k,l].Nodup →
    ∃ f ∈ fs, ((0,i) : Cell) ∈ f.verts ∧ ((1,j) : Cell) ∈ f.verts ∧
      ((2,k) : Cell) ∈ f.verts ∧ ((3,l) : Cell) ∈ f.verts

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma cover_all {fs : List Flip} (hc : covers fs) (x : X) :
    ∃ f ∈ fs, x ∈ region f := by
  obtain ⟨σ,hσ⟩ := fill_rooks x
  have hn : [σ 0, σ 1, σ 2, σ 3].Nodup := by simp [σ.injective.eq_iff]
  obtain ⟨f,hf,h₀,h₁,h₂,h₃⟩ := hc _ _ _ _ hn
  refine ⟨f,hf,?_⟩
  intro i hi
  rw [List.mem_toFinset]
  obtain ⟨r,c⟩ := i
  have e : σ r.castSucc = c := hσ (r,c) hi
  subst c
  fin_cases r
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
theorem movie_covers : covers movie := by
  have ht : ∀ i j k l : Fin 5, [i,j,k,l].Nodup →
      movie.any (fun f => decide (((0,i) : Cell) ∈ f.verts ∧ ((1,j) : Cell) ∈ f.verts ∧
        ((2,k) : Cell) ∈ f.verts ∧ ((3,l) : Cell) ∈ f.verts)) = true := by decide +kernel
  simpa only [covers, List.any_eq_true, decide_eq_true_eq] using ht

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
theorem all_regions (x : X) : ∃ f ∈ movie, x ∈ region f := cover_all movie_covers x

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def chain {l : List (Finset Cell)} (fs : List Flip) (h : legal l fs = true) :
    ↥(sheet l) ≃ₜ ↥(sheet (run l fs)) :=
  match fs with
  | [] => Homeomorph.refl _
  | f :: fs =>
    (Flip.step (Bool.and_eq_true_iff.mp (show (f.canFlip l && legal (f.patch l) fs) = true from h)).1).trans
      (chain fs (Bool.and_eq_true_iff.mp (show (f.canFlip l && legal (f.patch l) fs) = true from h)).2)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def monodromy : ↥(sheet page) ≃ₜ ↥(sheet page) :=
  (chain movie checked.1).trans (Homeomorph.setCongr (by
    ext x
    simp only [sheet, mem_ofPred_eq, (List.isPerm_iff.mp checked.2).mem_iff]))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def occupied (f : Flip) (x : X) := x ∈ region f ∧ 0 < f.width x.val

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def separated (f g : Flip) : Prop :=
  ¬ (f.a ∈ g.verts ∧ f.b ∈ g.verts ∧ g.a ∈ f.verts ∧ g.b ∈ f.verts)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
instance (f g : Flip) : Decidable (separated f g) := by
  unfold separated
  infer_instance

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def swept (fs : List Flip) (x : X) := ∃ f ∈ fs, occupied f x
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def meets (fs : List Flip) (x : X) := ∃ f ∈ fs, 0 < f.width x.val

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma meeting_swept {l : List (Finset Cell)} {fs : List Flip} {x : X}
    (h : legal l fs = true) (hx : x ∈ sheet l) (hm : meets fs x) : swept fs x := by
  induction fs generalizing l with
  | nil => simp [meets] at hm
  | cons f fs ih =>
    have hh : f.canFlip l = true ∧ legal (f.patch l) fs = true := Bool.and_eq_true_iff.mp h
    by_cases hw : 0 < f.width x.val
    · refine ⟨f,by simp,?_,hw⟩
      rw [Flip.split_sheet hh.1] at hx
      rcases hx with hl | ho
      · exact ((Flip.faces (Flip.split_rule hh.1).1 x).mp hl).1
      · obtain ⟨s,hs,hx'⟩ := ho
        obtain ⟨hl,hn⟩ := List.mem_filter.mp hs
        have hh' := ((Flip.split_rule hh.1).2.2 s hl).2
        have hne : s ∉ f.lower := by simpa using hn
        exact False.elim ((hh'.resolve_right hne)
          ⟨hx' _ (lt_min_iff.mp hw).1,hx' _ (lt_min_iff.mp hw).2⟩)
    have hp : x ∈ sheet (f.patch l) := by
      rw [Flip.split_patch]
      rw [Flip.split_sheet hh.1] at hx
      rcases hx with hl|ho
      · left
        have hr := (Flip.split_rule hh.1).1
        exact (Flip.faces (Flip.rev_regular hr) x).mpr
          ⟨by rw [Flip.rev_region]; exact ((Flip.faces hr x).mp hl).1,
            le_antisymm (not_lt.mp hw) (f.width_nonneg x)⟩
      · exact Or.inr ho
    obtain ⟨g,hg,hg'⟩ := hm
    obtain ⟨k,hk,hk'⟩ := ih hh.2 hp ⟨g,(List.mem_cons.mp hg).resolve_left
      (fun e => hw (e ▸ hg')),hg'⟩
    exact ⟨k,List.mem_cons_of_mem _ hk,hk'⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma exclusive {f g : Flip} {x : X} (h : separated f g)
    (hf : occupied f x) (hg : occupied g x) : False := by
  exact h ⟨List.mem_toFinset.mp (hg.1 _ (lt_min_iff.mp hf.2).1),
    List.mem_toFinset.mp (hg.1 _ (lt_min_iff.mp hf.2).2),
    List.mem_toFinset.mp (hf.1 _ (lt_min_iff.mp hg.2).1),
    List.mem_toFinset.mp (hf.1 _ (lt_min_iff.mp hg.2).2)⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def all_diags (fs : List Flip) : Prop :=
  ∀ i j : Cell, i.1 ≠ j.1 → i.2 ≠ j.2 →
    ∃ f ∈ fs, (f.a = i ∧ f.b = j) ∨ (f.a = j ∧ f.b = i)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma everywhere {fs : List Flip} (hc : all_diags fs) (x : X) : meets fs x := by
  obtain ⟨i,j,hij,hi,hj⟩ := x.property.2.2.2
  obtain ⟨hr,hc'⟩ := x.property.2.2.1 i j hij hi hj
  obtain ⟨f,hf,h⟩ := hc i j hr hc'
  refine ⟨f,hf,?_⟩
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact lt_min hi hj
  · exact lt_min hj hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
theorem movie_diags : all_diags movie := by
  have ht : ∀ a : Fin 4, ∀ b : Fin 5, ∀ c : Fin 4, ∀ d : Fin 5, a ≠ c → b ≠ d →
      movie.any (fun f => decide ((f.a = (a,b) ∧ f.b = (c,d)) ∨
        (f.a = (c,d) ∧ f.b = (a,b)))) = true := by decide +kernel
  rintro ⟨a,b⟩ ⟨c,d⟩ h₁ h₂
  simpa only [List.any_eq_true, decide_eq_true_eq] using ht a b c d h₁ h₂

set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
theorem disjoint_regions : movie.Pairwise separated := by
  decide +kernel


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def duration : List Flip → ChessCoordinates → ℝ
  | [], _ => 0
  | f :: fs, p => f.width p + duration fs (f.ends p)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def sweep : List Flip → ChessCoordinates → ℝ → ChessCoordinates
  | [], p, _ => p
  | f :: fs, p, t => if t ≤ f.width p then f.travel p t
    else sweep fs (f.ends p) (t - f.width p)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma duration_cont (fs : List Flip) : Continuous (duration fs) := by
  induction fs with
  | nil => exact continuous_const
  | cons f fs ih => exact f.continuous_width.add (ih.comp f.continuous_ends)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma step_val {l : List (Finset Cell)} {f : Flip} (h : f.canFlip l = true)
    (p : ↥(sheet l)) : (Flip.step h p).val.val = f.ends p.val.val := by
  exact (Flip.step_forward h p).choose_spec

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma length_nonneg {l : List (Finset Cell)} {fs : List Flip}
    (h : legal l fs = true) (p : ↥(sheet l)) : 0 ≤ duration fs p.val.val := by
  induction fs generalizing l with
  | nil => exact le_rfl
  | cons f fs ih =>
    have hh : f.canFlip l = true ∧ legal (f.patch l) fs = true := Bool.and_eq_true_iff.mp h
    rw [duration, ← step_val hh.1 p]
    exact add_nonneg (f.width_nonneg p.val) (ih hh.2 _)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma zero_sweep {fs : List Flip} {p : ChessCoordinates} (hp : ∀ i, 0 ≤ p i) :
    sweep fs p 0 = p := by
  cases fs with
  | nil => rfl
  | cons f fs =>
    simp [sweep, show 0 ≤ f.width p from le_min (hp _) (hp _), Flip.travel_zero]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma final_sweep {l : List (Finset Cell)} {fs : List Flip} (h : legal l fs = true)
    (p : ↥(sheet l)) : sweep fs p.val.val (duration fs p.val.val) = (chain fs h p).val.val := by
  induction fs generalizing l with
  | nil => rfl
  | cons f fs ih =>
    have hh : f.canFlip l = true ∧ legal (f.patch l) fs = true := Bool.and_eq_true_iff.mp h
    let q := Flip.step hh.1 p
    change _ = (chain fs hh.2 q).val.val
    rw [← ih hh.2 q, sweep, duration, ← show q.val.val = _ from step_val hh.1 p]
    have hq := length_nonneg hh.2 q
    split
    · have hz : duration fs q.val.val = 0 := by linarith
      rw [hz, add_zero, zero_sweep q.val.property.1]
      exact (step_val hh.1 p).symm
    · rw [add_sub_cancel_left]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma sweep_cont {l : List (Finset Cell)} {fs : List Flip} (h : legal l fs = true) :
    Continuous (fun u : ↥(sheet l) × ℝ => sweep fs u.1.val.val u.2) := by
  induction fs generalizing l with
  | nil => exact continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
  | cons f fs ih =>
    have hh : f.canFlip l = true ∧ legal (f.patch l) fs = true := Bool.and_eq_true_iff.mp h
    let B := ↥(sheet l) × ℝ
    have hp : Continuous (fun u : B => u.1.val.val) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
    have hw := f.continuous_width.comp hp
    simp only [sweep]
    refine Continuous.if_le (f.continuous_travel.comp (hp.prodMk continuous_snd)) ?_
      continuous_snd hw ?_
    · have hg := (ih hh.2).comp (((Flip.step hh.1).continuous.comp
        (continuous_fst : Continuous (Prod.fst : B → _))).prodMk (continuous_snd.sub hw))
      simpa only [Function.comp_def,Pi.sub_apply,step_val] using hg
    · intro u hu
      change u.2 = f.width u.1.val.val at hu
      rw [hu, sub_self, ← step_val hh.1 u.1,
        zero_sweep (Flip.step hh.1 u.1).val.property.1, step_val]
      rfl

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma step_pull {l : List (Finset Cell)} {f : Flip} (h : f.canFlip l = true)
    (p : ↥(sheet l)) : f.rev.ends (Flip.step h p).val.val = p.val.val := by
  rw [step_val]
  have hh := p.property
  simp only [Flip.split_sheet h] at hh
  rcases hh with hi|ho
  · exact Flip.ends_inverse (Flip.split_rule h).1 _ hi
  · rw [(Flip.outside_ends h _ ho).1,(Flip.outside_ends h _ ho).2]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma step_active {l : List (Finset Cell)} {f : Flip} (h : f.canFlip l = true)
    (p : ↥(sheet l)) (hw : 0 < f.width p.val.val) :
    p.val ∈ region f ∧ f.rev.width p.val.val = 0 := by
  have hh := p.property
  simp only [Flip.split_sheet h] at hh
  rcases hh with hi|ho
  · exact (Flip.faces (Flip.split_rule h).1 _).mp hi
  · have hn := (Flip.outside_ends h _ ho).1
    have hz := (Flip.widths (Flip.split_rule h).1 p.val.val (f.width p.val.val)).1
    change f.width (f.ends p.val.val) = _ at hz
    rw [hn,sub_self] at hz
    exact False.elim (hw.ne' hz)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma duration_pos {l : List (Finset Cell)} {fs : List Flip}
    (h : legal l fs = true) (p : ↥(sheet l)) (hm : meets fs p.val) :
    0 < duration fs p.val.val := by
  induction fs generalizing l with
  | nil => simp [meets] at hm
  | cons f fs ih =>
    have hh : f.canFlip l = true ∧ legal (f.patch l) fs = true := Bool.and_eq_true_iff.mp h
    rw [duration, ← step_val hh.1 p]
    rcases (f.width_nonneg p.val).eq_or_lt with hw|hw
    · have he : (Flip.step hh.1 p).val = p.val := by
        apply Subtype.ext
        rw [step_val, Flip.ends, ← hw, Flip.travel_zero]
      rw [← hw, zero_add]
      apply ih hh.2
      rw [he]
      obtain ⟨g,hg,hg'⟩ := hm
      exact ⟨g,(List.mem_cons.mp hg).resolve_left (fun e => hw.ge.not_gt (e ▸ hg')),hg'⟩
    · exact add_pos_of_pos_of_nonneg hw (length_nonneg hh.2 _)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma sweep_skip {l : List (Finset Cell)} {f : Flip} {fs : List Flip} (h : f.canFlip l = true)
    (p : ↥(sheet l)) {t : ℝ} (ht : f.width p.val.val ≤ t) :
    sweep (f::fs) p.val.val t =
      sweep fs (Flip.step h p).val.val (t - f.width p.val.val) := by
  rw [sweep]
  rcases ht.eq_or_lt with rfl|hp
  · rw [if_pos le_rfl,sub_self,zero_sweep (Flip.step h p).val.property.1,step_val]
    rfl
  · rw [if_neg hp.not_ge,step_val]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma sweep_hit {l : List (Finset Cell)} {fs : List Flip} (h : legal l fs = true)
    (p : ↥(sheet l)) {t : ℝ} (ht : 0 ≤ t) (hd : t < duration fs p.val.val) :
    ∃ x : X, swept fs x ∧ x.val = sweep fs p.val.val t := by
  induction fs generalizing l t with
  | nil => exact False.elim (ht.not_gt hd)
  | cons f fs ih =>
    have hh : f.canFlip l = true ∧ legal (f.patch l) fs = true := Bool.and_eq_true_iff.mp h
    rw [duration, ← step_val hh.1 p] at hd
    rcases lt_or_ge t (f.width p.val.val) with hw|hw
    · have hp := (step_active hh.1 p (ht.trans_lt hw)).1
      have hr := (Flip.split_rule hh.1).1
      obtain ⟨hv,hs⟩ := Flip.travel_valid hr _ hp _ ht hw.le
      rw [sweep,if_pos hw.le]
      exact ⟨⟨_,hv⟩,⟨f,List.mem_cons_self,hs,
        ((Flip.widths hr _ _).1).symm ▸ sub_pos.mpr hw⟩,rfl⟩
    · rw [sweep_skip hh.1 p hw]
      obtain ⟨x,⟨g,hg,hx⟩,he⟩ :=
        ih hh.2 (Flip.step hh.1 p) (sub_nonneg.mpr hw) (by linarith)
      exact ⟨x,⟨g,List.mem_cons_of_mem _ hg,hx⟩,he⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma sweep_first {l : List (Finset Cell)} {f : Flip} {fs : List Flip}
    (h : f.canFlip l = true) (p : ↥(sheet l)) {t : ℝ} (ht : 0 ≤ t)
    (hw : t < f.width p.val.val) {x : X} (e : x.val = sweep (f::fs) p.val.val t) :
    occupied f x ∧ f.rev.ends x.val = p.val.val ∧ f.rev.width x.val = t := by
  rw [sweep, if_pos hw.le] at e
  obtain ⟨hp,hz⟩ := step_active h p (ht.trans_lt hw)
  have hr := (Flip.split_rule h).1
  have hv := (Flip.travel_valid hr _ hp _ ht hw.le).2
  have he : f.rev.width x.val = t := by rw [e,(Flip.widths hr _ _).2,hz,zero_add]
  refine ⟨⟨?_,?_⟩,?_,he⟩
  · intro i hi
    exact hv i (e ▸ hi)
  · rw [e,(Flip.widths hr _ _).1]
    exact sub_pos.mpr hw
  · rw [Flip.ends, he,e,Flip.travel_rev,Flip.travel_add,add_neg_cancel,Flip.travel_zero]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma sweep_inj {l : List (Finset Cell)} {fs : List Flip} (h : legal l fs = true)
    (hs : fs.Pairwise separated) (p q : ↥(sheet l)) {t u : ℝ}
    (ht : 0 ≤ t) (hd : t < duration fs p.val.val)
    (hu : 0 ≤ u) (he : u < duration fs q.val.val)
    (eq : sweep fs p.val.val t = sweep fs q.val.val u) : p = q ∧ t = u := by
  induction fs generalizing l t u with
  | nil => exact False.elim (ht.not_gt hd)
  | cons f fs ih =>
    have hh : f.canFlip l = true ∧ legal (f.patch l) fs = true := Bool.and_eq_true_iff.mp h
    obtain ⟨hsep,htail⟩ := List.pairwise_cons.mp hs
    have hi := ih hh.2 htail
    have aux (p : ↥(sheet l)) (t : ℝ) (h₁ : f.width p.val.val ≤ t)
        (h₂ : t < duration (f::fs) p.val.val) :
        t - f.width p.val.val < duration fs (Flip.step hh.1 p).val.val := by
      rw [duration, ← step_val hh.1 p] at h₂
      linarith
    rcases lt_or_ge t (f.width p.val.val) with hp|hp <;>
      rcases lt_or_ge u (f.width q.val.val) with hq|hq
    · obtain ⟨x,_,hx⟩ := sweep_hit h p ht hd
      obtain ⟨_,a,b⟩ := sweep_first hh.1 p ht hp hx
      obtain ⟨_,c,d⟩ := sweep_first hh.1 q hu hq (hx.trans eq)
      exact ⟨Subtype.ext (Subtype.ext (a.symm.trans c)),b.symm.trans d⟩
    · rw [sweep_skip hh.1 q hq] at eq
      obtain ⟨x,⟨g,hg,hx⟩,e⟩ := sweep_hit hh.2 _ (sub_nonneg.mpr hq) (aux q u hq he)
      exact False.elim (exclusive (hsep g hg)
        (sweep_first hh.1 p ht hp (e.trans eq.symm)).1 hx)
    · rw [sweep_skip hh.1 p hp] at eq
      obtain ⟨x,⟨g,hg,hx⟩,e⟩ := sweep_hit hh.2 _ (sub_nonneg.mpr hp) (aux p t hp hd)
      exact False.elim (exclusive (hsep g hg)
        (sweep_first hh.1 q hu hq (e.trans eq)).1 hx)
    · rw [sweep_skip hh.1 p hp, sweep_skip hh.1 q hq] at eq
      obtain ⟨a,b⟩ := hi _ _ (sub_nonneg.mpr hp) (aux p t hp hd) (sub_nonneg.mpr hq)
        (aux q u hq he) eq
      have ep := (Flip.step hh.1).injective a
      subst q
      exact ⟨rfl,by linarith⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma local_section {l : List (Finset Cell)} {fs : List Flip} (h : legal l fs = true)
    {f : Flip} (hf : f ∈ fs) :
    ∃ (P : ↥(region f) → ↥(sheet l)) (τ : ↥(region f) → ℝ),
    Continuous P ∧ Continuous τ ∧ ∀ x,
     τ x ∈ Icc 0 (duration fs (P x).val.val) ∧
       sweep fs (P x).val.val (τ x) = x.val.val := by
  induction fs generalizing l with
  | nil => simp at hf
  | cons g fs ih =>
    have hh : g.canFlip l = true ∧ legal (g.patch l) fs = true := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp hf with heq|hf
    · subst g
      have hr := (Flip.split_rule hh.1).1
      have pp (x : ↥(region f)) : ∃ p : ↥(sheet l), p.val.val = f.rev.ends x.val.val := by
        have hx := x.property
        have hx' : x.val ∈ region f.rev := by rw [Flip.rev_region]; exact hx
        obtain ⟨y,hy,he⟩ := Flip.exits (Flip.rev_regular hr) x.val hx'
        exact ⟨⟨y,by rw [Flip.split_sheet hh.1]; exact Or.inl hy⟩,he⟩
      choose P hP using pp
      refine ⟨P, fun x => f.rev.width x.val.val, ?_, ?_, ?_⟩
      · refine continuous_induced_rng.mpr (continuous_induced_rng.mpr ?_)
        simp only [comp_def,hP]
        exact f.rev.continuous_ends.comp (continuous_subtype_val.comp continuous_subtype_val)
      · exact f.rev.continuous_width.comp (continuous_subtype_val.comp continuous_subtype_val)
      · intro x
        have h₀ := f.rev.width_nonneg x.val
        have hw : f.rev.width x.val.val ≤ f.width (P x).val.val := by
          rw [hP,Flip.ends]
          have hr' := (Flip.widths (Flip.rev_regular hr) x.val.val (f.rev.width x.val.val)).2
          rw [Flip.rev_rev] at hr'
          rw [hr']
          exact le_add_of_nonneg_left (f.width_nonneg _)
        refine ⟨⟨h₀,?_⟩,?_⟩
        · rw [duration, ← step_val hh.1 (P x)]
          exact hw.trans (le_add_of_nonneg_right (length_nonneg hh.2 _))
        · rw [sweep,if_pos hw,hP,Flip.ends,Flip.travel_rev,Flip.travel_add,
            neg_add_cancel,Flip.travel_zero]
    · obtain ⟨Q,τ,hQ,hτ,hret⟩ := ih hh.2 hf
      let P := (Flip.step hh.1).symm ∘ Q
      have hP : Continuous P := (Flip.step hh.1).symm.continuous.comp hQ
      refine ⟨P, fun x => g.width (P x).val.val + τ x, hP, ?_, ?_⟩
      · exact (g.continuous_width.comp (continuous_subtype_val.comp
          (continuous_subtype_val.comp hP))).add hτ
      · intro x
        obtain ⟨⟨h₀,h₁⟩,hr⟩ := hret x
        have he : Flip.step hh.1 (P x) = Q x := (Flip.step hh.1).apply_symm_apply _
        dsimp only
        rw [duration, ← step_val hh.1 (P x),he,
          sweep_skip hh.1 (P x) (le_add_of_nonneg_right h₀),he,add_sub_cancel_left]
        exact ⟨⟨add_nonneg (g.width_nonneg _) h₀,add_le_add_right h₁ _⟩,hr⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
abbrev PageSpace := ↥(sheet page)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def lengthAt (p : PageSpace) := duration movie p.val.val

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma lengthAt_cont : Continuous lengthAt :=
  (duration_cont movie).comp (continuous_subtype_val.comp continuous_subtype_val)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma lengthAt_pos (p : PageSpace) : 0 < lengthAt p :=
  duration_pos checked.1 p (everywhere movie_diags _)

open scoped unitInterval

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def point (u : PageSpace × I) : X :=
  ⟨sweep movie u.1.val.val (u.2.val * lengthAt u.1), by
    have h := lengthAt_pos u.1
    rcases u.2.property.2.eq_or_lt with hu|hu
    · rw [hu, one_mul, lengthAt, final_sweep checked.1]
      exact (chain movie checked.1 u.1).val.property
    · obtain ⟨x,_,hx⟩ := sweep_hit checked.1 u.1 (mul_nonneg u.2.property.1 h.le)
        (show u.2.val * lengthAt u.1 < lengthAt u.1 from mul_lt_of_lt_one_left h hu)
      rw [← hx]
      exact x.property⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma point_cont : Continuous point := by
  refine Continuous.subtype_mk ?_ _
  exact (sweep_cont checked.1).comp (continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).mul (lengthAt_cont.comp continuous_fst)))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma point_zero (p : PageSpace) : point (p,0) = p.val := by
  apply Subtype.ext
  change sweep movie _ ((0 : ℝ) * lengthAt p) = _
  rw [zero_mul,zero_sweep p.val.property.1]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma point_one (p : PageSpace) : point (p,1) = (monodromy p).val := by
  apply Subtype.ext
  change sweep movie _ ((1 : ℝ) * lengthAt p) = _
  rw [one_mul,lengthAt,final_sweep checked.1]
  rfl

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma point_inj {p q : PageSpace} {t s : I} (ht : t.val < 1) (hs : s.val < 1)
    (he : point (p,t) = point (q,s)) : p = q ∧ t = s := by
  have hp := lengthAt_pos p
  have hq := lengthAt_pos q
  obtain ⟨a,b⟩ := sweep_inj checked.1 disjoint_regions p q
    (mul_nonneg t.property.1 hp.le) (mul_lt_of_lt_one_left hp ht)
    (mul_nonneg s.property.1 hq.le) (mul_lt_of_lt_one_left hq hs)
    (congrArg Subtype.val he)
  subst q
  exact ⟨rfl,Subtype.ext (mul_right_cancel₀ hp.ne' b)⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma point_section {f : Flip} (hf : f ∈ movie) : ∃ F : ↥(region f) → PageSpace × I,
    Continuous F ∧ ∀ x, point (F x) = x.val := by
  obtain ⟨P,τ,hP,hτ,hr⟩ := local_section checked.1 hf
  have hu (x) : τ x / lengthAt (P x) ∈ I := by
    have hp := lengthAt_pos (P x)
    exact ⟨div_nonneg (hr x).1.1 hp.le,(div_le_one hp).mpr (hr x).1.2⟩
  exact ⟨fun x => (P x,⟨_,hu x⟩), hP.prodMk ((hτ.div (lengthAt_cont.comp hP)
    (fun x => (lengthAt_pos _).ne')).subtype_mk _), fun x => Subtype.ext (by
      change sweep movie _ (τ x / lengthAt (P x) * lengthAt (P x)) = _
      rw [div_mul_cancel₀ _ (lengthAt_pos _).ne']
      exact (hr x).2)⟩

open Topology

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
theorem point_quotient : IsQuotientMap point := by
  refine isQuotientMap_iff_isClosed.mpr ⟨?_, fun s => ⟨fun hs => hs.preimage point_cont, ?_⟩⟩
  · intro x
    obtain ⟨f,hf,hx⟩ := all_regions x
    obtain ⟨F,_,he⟩ := point_section hf
    exact ⟨_,he ⟨x,hx⟩⟩
  · intro hs
    have hc (f : Flip) (hf : f ∈ movie.toFinset) : IsClosed (region f ∩ s) := by
      obtain ⟨F,hF,hFF⟩ := point_section (List.mem_toFinset.mp hf)
      have hr : IsClosed (region f) := supported_closed _
      have he : region f ∩ s = (Subtype.val : ↥(region f) → X) '' (F ⁻¹' (point ⁻¹' s)) := by
        ext x
        constructor
        · rintro ⟨hx,hx'⟩
          exact ⟨⟨x,hx⟩,by simpa only [mem_preimage,hFF] using hx',rfl⟩
        · rintro ⟨y,hy,rfl⟩
          exact ⟨y.property,by simpa only [mem_preimage,hFF] using hy⟩
      rw [he]
      exact hr.isClosedMap_subtype_val _ (hs.preimage hF)
    have he : (⋃ f ∈ movie.toFinset, region f ∩ s) = s := by
      ext x
      simp only [mem_iUnion,List.mem_toFinset,mem_inter_iff]
      obtain ⟨f,hf,hx⟩ := all_regions x
      exact ⟨fun ⟨_,_,_,h'⟩ => h', fun h' => ⟨f,hf,hx,h'⟩⟩
    exact he ▸ movie.toFinset.finite_toSet.isClosed_biUnion hc

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def normalize (u : PageSpace × I) :=
  if u.2.val < 1 then u else (monodromy u.1, (0 : I))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
theorem point_normalize (u : PageSpace × I) : point (normalize u) = point u := by
  rcases u with ⟨p,t⟩
  rcases t.property.2.eq_or_lt with he|he
  · have ht : t = 1 := Subtype.ext he
    subst t
    simp [normalize,point_zero,point_one]
  · exact congrArg point (if_pos he)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
theorem point_kernel (u v : PageSpace × I) :
    point u = point v ↔ normalize u = normalize v := by
  rw [← point_normalize u,← point_normalize v]
  have hn (p : PageSpace × I) : (normalize p).2.val < 1 := by
    unfold normalize
    split
    · assumption
    · exact zero_lt_one
  exact ⟨fun h => Prod.ext (point_inj (hn u) (hn v) h).1 (point_inj (hn u) (hn v) h).2,
    congrArg point⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def mappingTorus := Quotient (Setoid.ker normalize)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
instance : TopologicalSpace mappingTorus := by
  unfold mappingTorus
  infer_instance

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
def realize : X ≃ₜ mappingTorus := by
  have e : Setoid.ker normalize = Setoid.ker point := Setoid.ext fun u v => (point_kernel u v).symm
  change X ≃ₜ Quotient (Setoid.ker normalize)
  rw [e]
  exact (Topology.IsQuotientMap.homeomorph (f := ⟨point,point_cont⟩) point_quotient).symm

end
end Layered
namespace Fiber
open Complex Real Set Topology
noncomputable section
variable {T J : Type} [TopologicalSpace T]

def radiusAngle (r x : ℝ) : ℝ :=
  Real.pi * max 0 (min 1 (2 - x / r))

def spin (r k : ℝ) (c z : ℂ) : ℂ :=
  c + Complex.exp (((k * radiusAngle r ‖z - c‖ : ℝ) : ℂ) * Complex.I) * (z - c)

lemma spin_inv (r k : ℝ) (z c : ℂ) :
    spin r (-k) c (spin r k c z) = z := by
  have hn : ‖spin r k c z - c‖ = ‖z - c‖ := by
    unfold spin
    rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [spin, hn]
  unfold spin
  rw [add_sub_cancel_left,← mul_assoc, ← Complex.exp_add, neg_mul, Complex.ofReal_neg,
      neg_mul, neg_add_cancel, Complex.exp_zero,one_mul,add_sub_cancel]

lemma spin_out {r k : ℝ} (hr : 0 < r) {c z : ℂ} (h : 2*r ≤ dist z c) :
    spin r k c z = z := by
  have h' : 2 ≤ ‖z-c‖ / r := (le_div_iff₀ hr).mpr (by rwa [← dist_eq_norm])
  have ha : radiusAngle r ‖z-c‖ = 0 := by
    unfold radiusAngle
    rw [max_eq_left (le_trans (min_le_right _ _) (sub_nonpos.mpr h')),mul_zero]
  simp [spin,ha]

lemma spin_move {r : ℝ} (hr : 0 < r) {p q : ℂ} (h : dist p q < r) :
    spin r 1 ((p+q)/2) p = q := by
  have h' : ‖p-(p+q)/2‖ / r ≤ 1 := by
    rw [div_le_one hr, show p-(p+q)/2 = (p-q)/2 by ring,norm_div,Complex.norm_ofNat,
      ← dist_eq_norm]
    linarith
  have ha : radiusAngle r ‖p-(p+q)/2‖ = Real.pi := by
    unfold radiusAngle
    rw [min_eq_left (by linarith : 1 ≤ 2 - ‖p-(p+q)/2‖ / r),max_eq_right zero_le_one,mul_one]
  rw [spin,ha,one_mul,Complex.exp_pi_mul_I]
  ring

def rotate (c : T → ℂ) (hc : Continuous c) (r : ℝ) (_hr : 0 < r) :
    (T × ℂ) ≃ₜ (T × ℂ) where
  toFun p := (p.1,spin r 1 (c p.1) p.2)
  invFun p := (p.1,spin r (-1) (c p.1) p.2)
  left_inv p := Prod.ext rfl (spin_inv _ _ _ _)
  right_inv p := Prod.ext rfl (by simpa using spin_inv r (-1) p.2 (c p.1))
  continuous_toFun := by
    unfold spin radiusAngle
    fun_prop (disch := positivity)
  continuous_invFun := by
    unfold spin radiusAngle
    fun_prop (disch := positivity)

def Moves (p q : T → J → ℂ) :=
  ∃ H : T × ℂ ≃ₜ T × ℂ, (∀ z, (H z).1 = z.1) ∧
    (∀ t i, H (t,p t i) = (t,q t i)) ∧
    ∃ R : ℝ, ∀ z : T × ℂ, R ≤ ‖z.2‖ → H z = z

lemma stable_comp {H G : T × ℂ ≃ₜ T × ℂ}
    (h : ∃ R : ℝ, ∀ z : T × ℂ, R ≤ ‖z.2‖ → H z = z)
    (g : ∃ R : ℝ, ∀ z : T × ℂ, R ≤ ‖z.2‖ → G z = z) :
    ∃ R : ℝ, ∀ z : T × ℂ, R ≤ ‖z.2‖ → H.trans G z = z := by
  obtain ⟨R,hR⟩ := h
  obtain ⟨S,hS⟩ := g
  exact ⟨max R S,fun z hz => by rw [Homeomorph.trans_apply,hR _ ((le_max_left _ _).trans hz),
    hS _ ((le_max_right _ _).trans hz)]⟩

lemma Moves.trans {p q u : T → J → ℂ} (h : Moves p q) (g : Moves q u) : Moves p u := by
  obtain ⟨H,h₁,h₂,h₃⟩ := h
  obtain ⟨G,g₁,g₂,g₃⟩ := g
  exact ⟨H.trans G,fun z => (g₁ _).trans (h₁ z),fun t i => by
    rw [Homeomorph.trans_apply,h₂,g₂],stable_comp h₃ g₃⟩

lemma Moves.symm {p q : T → J → ℂ} (h : Moves p q) : Moves q p := by
  obtain ⟨H,h₁,h₂,R,h₃⟩ := h
  refine ⟨H.symm,fun z => ?_,fun t i => ?_,R,fun z hz => ?_⟩
  · simpa using (h₁ (H.symm z)).symm
  · rw [← h₂, H.symm_apply_apply]
  · exact (H.symm_apply_eq.mpr (h₃ z hz).symm)

lemma Moves.refl (p : T → J → ℂ) : Moves p p :=
  ⟨Homeomorph.refl _,fun _ => rfl,fun _ _ => rfl,0,fun _ _ => rfl⟩

variable [CompactSpace T] [Fintype J]

lemma small_move (p q : T → J → ℂ) (hp : ∀ i, Continuous (fun t => p t i))
    (hq : ∀ i, Continuous (fun t => q t i)) {r : ℝ} (hr : 0 < r)
    (sep : ∀ t i j, i ≠ j → 5*r ≤ dist (p t i) (p t j))
    (near : ∀ t i, dist (p t i) (q t i) < r) : Moves p q := by
  classical
  suffices ∀ s : Finset J, Moves p (fun t j => if j ∈ s then q t j else p t j) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Moves.refl p
  | @insert i s hi ih =>
    apply ih.trans
    let c (t : T) := (p t i + q t i)/2
    have hc : Continuous c := ((hp i).add (hq i)).div_const _
    refine ⟨rotate c hc r hr,fun _ => rfl,?_,?_⟩
    · intro t j
      change (t,spin r 1 (c t) (if j ∈ s then q t j else p t j)) = _
      by_cases e : j = i
      · subst j
        simp only [hi,if_false,Finset.mem_insert_self,if_true]
        exact Prod.ext rfl (spin_move hr (near t i))
      · have hc' : dist (p t i) (c t) < r := by
          rw [dist_eq_norm,show p t i - c t = (p t i - q t i)/2 by unfold c; ring,
            norm_div,Complex.norm_ofNat,← dist_eq_norm]
          linarith [near t i]
        have he : ∀ z : ℂ, dist (p t j) z < r → spin r 1 (c t) z = z := by
          intro z hz
          apply spin_out hr
          linarith [sep t j i e,dist_triangle (p t j) z (p t i),
            dist_triangle z (c t) (p t i), dist_comm (p t i) (c t)]
        simp only [Finset.mem_insert,e,false_or]
        rw [he]
        split
        · exact near t j
        · simpa using hr
    · obtain ⟨R,hR⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
      refine ⟨R+2*r,fun z hz => Prod.ext rfl (spin_out hr ?_)⟩
      have hnorm := dist_triangle z.2 (c z.1) 0
      rw [dist_zero_right,dist_zero_right] at hnorm
      linarith [hR z.1 (mem_univ _)]

open scoped unitInterval

lemma moves_path (P : I → T → J → ℂ)
    (hc : ∀ i, Continuous (fun p : I × T => P p.1 p.2 i))
    (hi : ∀ s t, Function.Injective (P s t)) : Moves (P 0) (P 1) := by
  classical
  have cont (u : I) (i : J) : Continuous (fun t => P u t i) :=
    (hc i).comp (continuous_const.prodMk continuous_id)
  have loc (u : I) : ∀ᶠ v in 𝓝 u, Moves (P u) (P v) := by
    let A := {p : ℝ × T | ∀ i j : J, i ≠ j → 5 * p.1 < dist (P u p.2 i) (P u p.2 j)}
    have ho : IsOpen A := by
      simp only [A,ofPred_forall]
      refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_iInter_of_finite fun _ => ?_
      exact isOpen_lt (continuous_const.mul continuous_fst)
        (((cont u i).comp continuous_snd).dist ((cont u j).comp continuous_snd))
    have ha : {(0 : ℝ)} ×ˢ (univ : Set T) ⊆ A := by
      rintro ⟨s,t⟩ ⟨hs,_⟩ i j h
      obtain rfl : s = 0 := hs
      simpa using dist_pos.mpr ((hi u t).ne h)
    obtain ⟨U,_,hU,_,h₀,hT,hUT⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ ho ha
    obtain ⟨r,hr,hru⟩ := (Filter.Eventually.and
      (self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r)
      (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (h₀ (mem_singleton _))))).exists
    let B := {p : I × T | ∀ i, dist (P u p.2 i) (P p.1 p.2 i) < r}
    have hopen : IsOpen B := by
      simp only [B,ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt (((cont u i).comp continuous_snd).dist (hc i)) continuous_const
    have hbase : {u} ×ˢ (univ : Set T) ⊆ B := by
      rintro ⟨s,t⟩ ⟨hs,_⟩ i
      obtain rfl : s = u := hs
      simpa using hr
    obtain ⟨V,W,hV,_,hu,hw,hVW⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hopen hbase
    filter_upwards [hV.mem_nhds (hu (mem_singleton u))] with v hv
    exact small_move _ _ (cont u) (cont v) hr
      (fun t i j h => (hUT (a := (r,t)) ⟨hru,hT (mem_univ t)⟩ i j h).le)
      (fun t => hVW (a := (v,t)) ⟨hv,hw (mem_univ t)⟩)
  let S := {v | Moves (P 0) (P v)}
  have h : IsClopen S := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro u hu
      filter_upwards [loc u] with v hv
      exact fun (he : Moves (P 0) (P v)) => hu (he.trans hv.symm)
    · rw [isOpen_iff_mem_nhds]
      intro u hu
      filter_upwards [loc u] with v hv
      exact Moves.trans hu hv
  exact (show (1 : I) ∈ S from (h.eq_univ ⟨0,Moves.refl _⟩).symm ▸ mem_univ _)

end
end Fiber
namespace BraidChart
open Complex Set Function
open scoped unitInterval
noncomputable section
variable {J : Type}
abbrev Config (J : Type) := {z : J → ℂ // Injective z}

def domain (r : J → ℝ) : Set (J → ℂ) :=
  {z | ∀ i j, r i < r j → (z i).re = (z j).re → (z i).im < (z j).im}

lemma domain_inj {r : J → ℝ} (hr : Injective r) {z} (h : z ∈ domain r) : Injective z := by
  intro i j he
  by_contra hn
  rcases lt_or_gt_of_ne (hr.ne hn) with h'|h'
  · exact (h i j h' (congrArg Complex.re he)).ne (congrArg Complex.im he)
  · exact (h j i h' (congrArg Complex.re he.symm)).ne (congrArg Complex.im he.symm)

def apex (r : J → ℝ) (i : J) := (r i : ℂ) * Complex.I

lemma star (r : J → ℝ) : StarConvex ℝ (apex r) (domain r) := by
  intro z hz a b ha hb hab i j hr he
  simp only [Pi.add_apply,Pi.smul_apply,Complex.add_re,Complex.smul_re,apex,
    Complex.mul_I_re,ofReal_im,neg_zero,mul_zero,zero_add,smul_eq_mul] at he
  simp only [Pi.add_apply,Pi.smul_apply,Complex.add_im,Complex.smul_im,apex,
    Complex.mul_I_im,ofReal_re,smul_eq_mul]
  rcases hb.eq_or_lt with h|h
  · rw [← h] at hab ⊢
    simpa [show a = 1 by linarith] using hr
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hr.le ha)
      (mul_lt_mul_of_pos_left (hz i j hr (mul_left_cancel₀ h.ne' he)) h)

lemma in_chart {r : J → ℝ} (hr : Injective r) {x y : Config J} {p q : Path x y}
    (hp : ∀ t, (p t).val ∈ domain r) (hq : ∀ t, (q t).val ∈ domain r) :
    p.Homotopic q := by
  have hx : x.val ∈ domain r := by simpa using hp 0
  have hy : y.val ∈ domain r := by simpa using hp 1
  let P : Path (⟨x.val,hx⟩ : ↥(domain r)) ⟨y.val,hy⟩ :=
    ⟨⟨fun t => ⟨_,hp t⟩,(continuous_subtype_val.comp p.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg (fun w : Config J => w.val) p.source),Subtype.ext (congrArg (fun w : Config J => w.val) p.target)⟩
  let Q : Path (⟨x.val,hx⟩ : ↥(domain r)) ⟨y.val,hy⟩ :=
    ⟨⟨fun t => ⟨_,hq t⟩,(continuous_subtype_val.comp q.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg (fun w : Config J => w.val) q.source),Subtype.ext (congrArg (fun w : Config J => w.val) q.target)⟩
  let m : C(↥(domain r),Config J) :=
    ⟨fun z => ⟨_,domain_inj hr z.property⟩, continuous_subtype_val.subtype_mk _⟩
  let := (star r).contractibleSpace ⟨_,hx⟩
  exact (SimplyConnectedSpace.paths_homotopic P Q).map m

abbrev Order (J : Type) := J ↪ ℝ

def flat (p : Order J) : Config J :=
  ⟨fun i => (p i : ℂ),fun _ _ h => p.injective (ofReal_injective h)⟩

def wave (p q r : Order J) (t : I) (i : J) : ℂ :=
  ⟨(1-t.val)*p i + t.val*q i,t.val*(1-t.val)*r i⟩

def agree (p q r s : Order J) : Prop :=
  ∀ i j, s i < s j →
   (p i < p j ∧ q i < q j) ∨ (p j < p i ∧ q j < q i) ∨ r i < r j

lemma wave_in {p q r s : Order J} (h : agree p q r s) (t : I) : wave p q r t ∈ domain s := by
  intro i j hs hxy
  have hne := ne_of_apply_ne s hs.ne
  have hp := p.injective.ne hne
  have hq := q.injective.ne hne
  simp only [wave] at hxy ⊢
  have ht : 0 < t.val := lt_of_le_of_ne t.property.1 fun e => hp (by simpa [← e] using hxy)
  have hu : 0 < 1 - t.val := sub_pos.mpr (lt_of_le_of_ne t.property.2 fun e =>
    hq (by simpa [e] using hxy))
  rcases h i j hs with ⟨ha,hb⟩|⟨ha,hb⟩|hh
  · exact False.elim ((add_lt_add (mul_lt_mul_of_pos_left ha hu)
      (mul_lt_mul_of_pos_left hb ht)).ne hxy)
  · exact False.elim ((add_lt_add (mul_lt_mul_of_pos_left ha hu)
      (mul_lt_mul_of_pos_left hb ht)).ne hxy.symm)
  · exact mul_lt_mul_of_pos_left hh (mul_pos ht hu)

def arc (p q r : Order J) : Path (flat p) (flat q) where
  toFun t := ⟨_,domain_inj r.injective (wave_in (p:=p) (q:=q) (r:=r)
    (fun _ _ e => Or.inr (Or.inr e)) t)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    change Continuous (wave p q r)
    rw [continuous_pi_iff]
    intro i
    simp only [wave,Complex.mk_eq_add_mul_I]
    fun_prop
  source' := by ext i; simp [wave,flat, Complex.mk_eq_add_mul_I]
  target' := by ext i; simp [wave,flat, Complex.mk_eq_add_mul_I]

lemma merge {a b c r s u : Order J} (h : agree a b r u) (k : agree b c s u) :
    ((arc a b r).trans (arc b c s)).Homotopic (arc a c u) := by
  apply in_chart u.injective
  · intro t
    have he := Set.mem_range_self (f := ⇑((arc a b r).trans (arc b c s))) t
    rw [Path.trans_range] at he
    rcases he with ⟨t',ht⟩|⟨t',ht⟩
    · rw [← ht]
      exact wave_in h _
    · rw [← ht]
      exact wave_in k _
  · exact fun t => wave_in (p:=a) (q:=c) (r:=u) (fun _ _ e => Or.inr (Or.inr e)) t

end
end BraidChart

namespace Fan
open Topology Filter Set Function

theorem increasing_choice {ι : Type} [Finite ι] (V : ι → ℝ → ℝ)
    (hv : ∀ i, Continuous (V i)) (hs : ∀ i, StrictMono (V i))
    {f : ℝ → ℝ} (hc : Continuous f) (he : ∀ x, ∃ i, f x = V i x) : StrictMono f := by
  have hi (x : ℝ) : ∀ᶠ y in 𝓝[>] x, f x < f y := by
    have hg : ∀ᶠ y in 𝓝 x, ∀ i, f y = V i y → f x = V i x := by
      rw [eventually_all]
      intro i
      by_cases h : f x = V i x
      · exact Eventually.of_forall fun _ _ => h
      · filter_upwards [isOpen_ne_fun hc (hv i) |>.mem_nhds h] with y hy
        exact fun hh => False.elim (hy hh)
    filter_upwards [hg.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hy'
    obtain ⟨i,hi⟩ := he y
    rw [hy i hi, hi]
    exact hs i hy'
  intro a b hab
  by_contra h
  have hmax : ∃ x ∈ Icc a b, x < b ∧ ∀ y ∈ Icc a b, f y ≤ f x := by
    obtain ⟨x,hx,hg⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hc.continuousOn
    rcases hx.2.eq_or_lt with e|e
    · subst x
      exact ⟨a,left_mem_Icc.mpr hab.le,hab,fun y hy => (hg hy).trans (le_of_not_gt h)⟩
    · exact ⟨x,hx,e,fun _ hy => hg hy⟩
  obtain ⟨x,hx,hb,hm⟩ := hmax
  obtain ⟨y,hy,hy',hy''⟩ := ((hi x).and ((show ∀ᶠ y in 𝓝[>] x, x < y from self_mem_nhdsWithin).and
    (show ∀ᶠ y in 𝓝[>] x, y < b from mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)))).exists
  exact hy.not_ge (hm y ⟨hx.1.trans hy'.le,hy''.le⟩)

theorem onto_choice {ι : Type} [Finite ι] (V : ι → ℝ → ℝ)
    (hs : ∀ i, StrictMono (V i)) (ho : ∀ i, Surjective (V i))
    {f : ℝ → ℝ} (hc : Continuous f) (he : ∀ x, ∃ i, f x = V i x) : Surjective f := by
  intro y
  choose p hp using fun i => ho i y
  obtain ⟨a,ha⟩ := (finite_range p).bddBelow
  obtain ⟨b,hb⟩ := (finite_range p).bddAbove
  obtain ⟨i,hi⟩ := he a
  obtain ⟨j,hj⟩ := he b
  have h₁ : f a ≤ y := by
    rw [hi,← hp i]
    exact (hs i).monotone (ha (mem_range_self (f:=p) i))
  have h₂ : y ≤ f b := by
    rw [hj,← hp j]
    exact (hs j).monotone (hb (mem_range_self (f:=p) j))
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc ((ha (mem_range_self (f:=p) i)).trans
    (hb (mem_range_self (f:=p) i))) hc.continuousOn ⟨h₁,h₂⟩
  exact ⟨x,hx⟩

end Fan


namespace ClosedBraid
open Topology Real
open scoped unitInterval
noncomputable section

set_option maxRecDepth 4000 in
def angle (x : ℝ) : Circle := Circle.exp (2 * π * x)

set_option maxRecDepth 4000 in
lemma continuous_angle : Continuous angle := by unfold angle; fun_prop

set_option maxRecDepth 4000 in
def tick (t : I) : Circle := angle t.val

set_option maxRecDepth 4000 in
lemma tick_cont : Continuous tick := continuous_angle.comp continuous_subtype_val

set_option maxRecDepth 4000 in
@[simp] lemma tick_zero : tick 0 = 1 := by simp [tick,angle]
set_option maxRecDepth 4000 in
@[simp] lemma tick_one : tick 1 = 1 := by simp [tick,angle]

set_option maxRecDepth 4000 in
lemma tick_surj : Surjective tick := by
  intro z
  have he := Circle.periodic_exp.image_Icc Real.two_pi_pos 0
  rw [zero_add,Circle.exp_surjective.range_eq] at he
  obtain ⟨x,⟨a,b⟩,hx⟩ := show z ∈ Circle.exp '' Icc 0 (2*π) from he.symm ▸ mem_univ z
  exact ⟨⟨x/(2*π),div_nonneg a Real.two_pi_pos.le,(div_le_one Real.two_pi_pos).mpr b⟩,
    by simpa [tick,angle,mul_div_cancel₀ _ Real.two_pi_pos.ne'] using hx⟩

set_option maxRecDepth 4000 in
lemma tick_inj {t u : I} (h : t.val < 1) (k : u.val < 1) (e : tick t = tick u) : t = u := by
  have hi := Circle.exp_injOn_Ico (a:=0) (b:=2*π) (by simp)
  have hp (s : I) (hs : s.val < 1) : 2*π*s.val ∈ Ico 0 (2*π) :=
    ⟨mul_nonneg Real.two_pi_pos.le s.property.1, mul_lt_of_lt_one_right Real.two_pi_pos hs⟩
  exact Subtype.ext (mul_left_cancel₀ Real.two_pi_pos.ne' (hi (hp t h) (hp u k) e))

set_option maxRecDepth 4000 in
lemma tick_kernel {t u : I} (e : tick t = tick u) : t = u ∨ (t = 0 ∧ u = 1) ∨ (t = 1 ∧ u = 0) := by
  rcases t.property.2.eq_or_lt with h|h <;> rcases u.property.2.eq_or_lt with k|k
  · exact Or.inl (Subtype.ext (h.trans k.symm))
  · have ht : t = 1 := Subtype.ext h
    exact Or.inr (Or.inr ⟨ht,tick_inj k zero_lt_one (by simp [← e,ht])⟩)
  · have hu : u = 1 := Subtype.ext k
    exact Or.inr (Or.inl ⟨tick_inj h zero_lt_one (by simp [e,hu]),hu⟩)
  · exact Or.inl (tick_inj h k e)

set_option maxRecDepth 4000 in
def roll : I × ℂ → Circle × ℂ := Prod.map tick id

set_option maxRecDepth 4000 in
lemma roll_proper : IsProperMap roll := tick_cont.isProperMap.prodMap isProperMap_id

set_option maxRecDepth 4000 in
lemma cut_quotient (S : Set (Circle × ℂ)) : IsQuotientMap (S.restrictPreimage roll) := by
  refine (roll_proper.isClosedMap.restrictPreimage S).isQuotientMap
    roll_proper.continuous.restrictPreimage ?_
  rintro ⟨⟨s,z⟩,hz⟩
  obtain ⟨t,rfl⟩ := tick_surj s
  exact ⟨⟨(t,z),hz⟩,rfl⟩

open Layered

set_option maxRecDepth 4000 in
def close (S : Set (Circle × ℂ)) (E : PageSpace × I ≃ₜ ↥(roll ⁻¹' S))
    (time : ∀ u, (E u).val.1 = u.2)
    (glue : ∀ p, (E (p,1)).val.2 = (E (monodromy p,0)).val.2) : X ≃ₜ ↥S := by
  let f : PageSpace × I → ↥S := S.restrictPreimage roll ∘ E
  have hf : IsQuotientMap f := (cut_quotient S).comp E.isQuotientMap
  have ft (u : PageSpace × I) : (f u).val.1 = tick u.2 := congrArg tick (time u)
  have fn (u : PageSpace × I) : f (Layered.normalize u) = f u := by
    rcases u with ⟨p,t⟩
    rcases t.property.2.eq_or_lt with h|h
    · have ht : t = 1 := Subtype.ext h
      subst t
      simp [Layered.normalize]
      exact Subtype.ext (Prod.ext (by simp only [ft,tick_zero,tick_one]) (glue p).symm)
    · exact congrArg f (if_pos h)
  have hn (u : PageSpace × I) : (Layered.normalize u).2.val < 1 := by
    unfold Layered.normalize
    split
    · assumption
    · exact zero_lt_one
  have e : Setoid.ker Layered.normalize = Setoid.ker f := by
    refine Setoid.ext fun u v => ?_
    change Layered.normalize u = Layered.normalize v ↔ f u = f v
    rw [← fn u,← fn v]
    refine ⟨congrArg f,fun eq => E.injective (Subtype.ext (Prod.ext ?_ ?_))⟩
    · rw [time,time]
      apply tick_inj (hn u) (hn v)
      rw [← ft,← ft,eq]
    · exact congrArg (fun a : ↥S => a.val.2) eq
  refine realize.trans ?_
  change Quotient (Setoid.ker Layered.normalize) ≃ₜ ↥S
  rw [e]
  exact IsQuotientMap.homeomorph (f:=⟨f,hf.continuous⟩) hf

open BraidChart
variable {J : Type}
set_option maxRecDepth 4000 in
def strands {x : Config J} (p : Path x x) : Set (Circle × ℂ) :=
  {z | ∃ t : I, ∃ i : J, z = (tick t,(p t).val i)}

set_option maxRecDepth 4000 in
def graph (p : Circle → J → ℂ) : Set (Circle × ℂ) :=
  {z | ∃ i : J, p z.1 i = z.2}

set_option maxRecDepth 4000 in
lemma graph_eq {x : Config J} (p : Path x x) (f : Circle → J → ℂ)
    (h : ∀ t, f (tick t) = (p t).val) : graph f = strands p := by
  ext ⟨s,z⟩
  constructor
  · rintro ⟨i,hi⟩
    dsimp only at hi
    subst z
    obtain ⟨t,rfl⟩ := tick_surj s
    exact ⟨t,i,by rw [h]⟩
  · rintro ⟨t,i,e⟩
    rw [e]
    exact ⟨i,congrFun (h t) i⟩

set_option maxRecDepth 4000 in
def Isotopic (S T : Set (Circle × ℂ)) :=
  ∃ H : Circle × ℂ ≃ₜ Circle × ℂ, (∀ z, (H z).1 = z.1) ∧ (∀ z, z ∈ S ↔ H z ∈ T) ∧
    ∃ R : ℝ, ∀ z : Circle × ℂ, R ≤ ‖z.2‖ → H z = z

set_option maxRecDepth 4000 in
lemma by_moves {p q : Circle → J → ℂ} (h : Fiber.Moves p q) : Isotopic (graph p) (graph q) := by
  obtain ⟨H,h₁,h₂,h₃⟩ := h
  refine ⟨H,h₁,?_,h₃⟩
  rintro ⟨s,z⟩
  constructor
  · rintro ⟨i,hi⟩
    dsimp only at hi
    subst z
    rw [h₂]
    exact ⟨i,rfl⟩
  · rintro ⟨i,hi⟩
    rw [h₁] at hi
    have he : H (s,p s i) = H (s,z) := by
      rw [h₂]
      exact Prod.ext (h₁ (s,z)).symm hi
    exact ⟨i,congrArg Prod.snd (H.injective he)⟩

set_option maxRecDepth 4000 in
lemma by_homotopy [Fintype J] {x : Config J} {p q : Path x x}
    (h : p.Homotopic q) : Isotopic (strands p) (strands q) := by
  obtain ⟨F⟩ := h
  let f : C(I × I,I × Circle) := ⟨Prod.map id tick,continuous_id.prodMap tick_cont⟩
  have hf : IsQuotientMap f := f.continuous.isClosedMap.isQuotientMap f.continuous
    (fun ⟨s,z⟩ => by obtain ⟨t,rfl⟩ := tick_surj z; exact ⟨(s,t),rfl⟩)
  let g : C(I × I, Config J) := ⟨F,F.continuous⟩
  have hg : FactorsThrough g f := by
    rintro ⟨s,t⟩ ⟨u,v⟩ he
    have hs : s = u := congrArg Prod.fst he
    subst u
    change F (s,t) = F (s,v)
    rcases tick_kernel (t:=t) (u:=v) (congrArg Prod.snd he) with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [e]
    · rw [F.source,F.target]
    · rw [F.source,F.target]
  let G := hf.lift g hg
  have e (s t : I) : G (s,tick t) = F (s,t) := DFunLike.congr_fun (hf.lift_comp g hg) (s,t)
  let P (s : I) (z : Circle) := (G (s,z)).val
  have hm := Fiber.moves_path P (fun i => (continuous_apply i).comp
    (continuous_subtype_val.comp G.continuous)) (fun s z => (G (s,z)).property)
  have a : graph (P 0) = strands p :=
    graph_eq p _ fun t => congrArg Subtype.val ((e 0 t).trans (F.apply_zero t))
  have b : graph (P 1) = strands q :=
    graph_eq q _ fun t => congrArg Subtype.val ((e 1 t).trans (F.apply_one t))
  rw [← a,← b]
  exact by_moves hm

end
end ClosedBraid
namespace Cones
noncomputable section
open Finset
set_option maxHeartbeats 600000 in
abbrev Face := Finset Cell
set_option maxHeartbeats 600000 in
abbrev Tri := List Face
set_option maxHeartbeats 600000 in
abbrev W := Cell → ℝ
set_option maxHeartbeats 600000 in
abbrev V := ℝ × ℝ × ℝ
set_option maxHeartbeats 600000 in
abbrev Rays := Cell → V

set_option maxHeartbeats 600000 in
def eval (r : Rays) (x : W) : V := ∑ i, x i • r i

set_option maxHeartbeats 600000 in
def lives (x : W) (U : Face) := ∀ i, i ∉ U → x i = 0

set_option maxHeartbeats 600000 in
def belongs (l : Tri) (x : W) := (∀ i, 0 ≤ x i) ∧ ∃ s ∈ l, lives x s

set_option maxHeartbeats 600000 in
def Complete (r : Rays) (l : Tri) := ∀ v : V, ∃! x, belongs l x ∧ eval r x = v

set_option maxHeartbeats 600000 in
lemma eval_add (r : Rays) (x d : W) (t : ℝ) :
    eval r (x + t • d) = eval r x + t • eval r d := by
  simp only [eval,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,mul_smul,
    Finset.sum_add_distrib,Finset.smul_sum]

set_option maxHeartbeats 600000 in
lemma eval_shift {r : Rays} {d : W} (hd : eval r d = 0) (x : W) (t : ℝ) :
    eval r (x + t • d) = eval r x := by rw [eval_add,hd,smul_zero,add_zero]

set_option maxHeartbeats 600000 in
def vanishes (x : W) (A : Face) := ∃ i ∈ A, x i = 0

set_option maxHeartbeats 600000 in
lemma unique_shift {x d : W} {A : Face} (hn : ∀ i ∈ A, d i < 0) {t u : ℝ}
    (h : ∀ i, 0 ≤ (x + t • d) i) (hv : vanishes (x+t • d) A)
    (k : ∀ i, 0 ≤ (x + u • d) i) (kv : vanishes (x+u • d) A) : t = u := by
  obtain ⟨i,hi,he⟩ := hv
  obtain ⟨j,hj,hf⟩ := kv
  have hi' := k i
  have hj' := h j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he hf hi' hj'
  exact le_antisymm (le_of_not_gt fun hh => by linarith [mul_lt_mul_of_neg_right hh (hn j hj)])
    (le_of_not_gt fun hh => by linarith [mul_lt_mul_of_neg_right hh (hn i hi)])

set_option maxHeartbeats 600000 in
lemma get_shift {x d : W} {A : Face} (ha : A.Nonempty) (hn : ∀ i ∈ A, d i < 0)
    (hout : ∀ i, i ∉ A → ∀ t : ℝ, (∀ j ∈ A, 0 ≤ x j + t * d j) → 0 ≤ x i + t*d i) :
    ∃ t : ℝ, (∀ i, 0 ≤ (x + t • d) i) ∧ vanishes (x+t • d) A := by
  obtain ⟨i,hi,hm⟩ := A.exists_min_image (fun j => x j / -d j) ha
  let t := x i / -d i
  have h (j : Cell) (hj : j ∈ A) : 0 ≤ x j + t * d j := by
    have he : t * (-d j) ≤ x j := (le_div_iff₀ (neg_pos.mpr (hn j hj))).mp (hm j hj)
    linarith
  refine ⟨t,fun j => ?_,i,hi,?_⟩
  · by_cases hj : j ∈ A
    · exact h j hj
    · exact hout j hj t h
  · change x i + t * d i = 0
    have he : t * (-d i) = x i := div_mul_cancel₀ _ (neg_pos.mpr (hn i hi)).ne'
    linarith

set_option maxHeartbeats 600000 in
def enumFace (A : Face) : List Cell :=
  ((List.finRange 4).flatMap fun i => (List.finRange 5).map fun j => (i,j)).filter
    (fun i => decide (i ∈ A))

set_option maxHeartbeats 600000 in
lemma mem_enumFace {i : Cell} {A : Face} : i ∈ enumFace A ↔ i ∈ A := by
  rcases i with ⟨i,j⟩
  simp [enumFace]

set_option maxHeartbeats 600000 in
def block (U A : Face) : Tri := (enumFace A).map (fun i => U.erase i)

set_option maxHeartbeats 600000 in
lemma in_block {U A : Face} {x : W} :
    (∃ s ∈ block U A, lives x s) ↔ lives x U ∧ vanishes x A := by
  constructor
  · rintro ⟨s,hs,h⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
    exact ⟨fun j hj => h j (fun e => hj (mem_erase.mp e).2),i,mem_enumFace.mp hi,h _ (notMem_erase _ _)⟩
  · rintro ⟨h,i,hi,he⟩
    refine ⟨_,List.mem_map.mpr ⟨i,mem_enumFace.mpr hi,rfl⟩,fun j hj => ?_⟩
    by_cases hji : j = i
    · exact hji.symm ▸ he
    · exact h j (fun e => hj (mem_erase.mpr ⟨hji,e⟩))

set_option maxHeartbeats 600000 in
def missing (l : Tri) (A : Face) := ∀ s ∈ l, ∃ i ∈ A, i ∉ s

set_option maxHeartbeats 600000 in
lemma vanishes_of_block {l : Tri} {U A : Face} {x : W} (hm : missing l A)
    (h : belongs (block U A ++ l) x) : vanishes x A := by
  obtain ⟨_,s,hs,hw⟩ := h
  rcases List.mem_append.mp hs with h|h
  · exact (in_block.mp ⟨s,h,hw⟩).2
  · obtain ⟨i,hi,hni⟩ := hm s h
    exact ⟨i,hi,hw _ hni⟩

set_option maxHeartbeats 600000 in
lemma change_block {l : Tri} {A B : Face} {x d : W} (ha : A.Nonempty)
    (hn : ∀ i ∈ A, d i < 0) (hp : ∀ i ∈ B, 0 < d i)
    (hd : lives d (A ∪ B)) (h : belongs (block (A ∪ B) B ++ l) x) :
    ∃ t : ℝ, belongs (block (A ∪ B) A ++ l) (x+t • d) := by
  obtain ⟨hx,s,hs,hx'⟩ := h
  rcases List.mem_append.mp hs with h|h
  · obtain ⟨hl,i,hi,he⟩ := in_block.mp ⟨s,h,hx'⟩
    obtain ⟨a,ha'⟩ := ha
    obtain ⟨j,hj,hm⟩ := A.exists_min_image (fun j => x j / -d j) ⟨a,ha'⟩
    let t := x j / -d j
    have ht := div_nonneg (hx j) (neg_pos.mpr (hn j hj)).le
    refine ⟨t,?_,?_⟩
    · intro k
      change 0 ≤ x k + t * d k
      by_cases hk : k ∈ A
      · have he : t * (-d k) ≤ x k := (le_div_iff₀ (neg_pos.mpr (hn k hk))).mp (hm k hk)
        linarith
      · apply add_nonneg (hx k)
        apply mul_nonneg ht
        by_cases hb : k ∈ B
        · exact (hp k hb).le
        · exact le_of_eq (hd _ (by simp [hk,hb])).symm
    · have hv : vanishes (x+t • d) A := by
        refine ⟨j,hj,?_⟩
        change x j + t * d j = 0
        have he : t * (-d j) = x j := div_mul_cancel₀ _ (neg_pos.mpr (hn j hj)).ne'
        linarith
      have hs' : lives (x+t • d) (A ∪ B) := fun k hk => by simp [hl k hk,hd k hk]
      obtain ⟨f,hf,hf'⟩ := in_block.mpr ⟨hs',hv⟩
      exact ⟨_,List.mem_append.mpr (.inl hf),hf'⟩
  · exact ⟨0,by simpa using (show belongs (block (A ∪ B) A ++ l) x from
      ⟨hx,s,List.mem_append.mpr (.inr h),hx'⟩)⟩

set_option maxHeartbeats 600000 in
lemma patch {r : Rays} {l : Tri} {A B : Face} {d : W}
    (ha : A.Nonempty) (hb : B.Nonempty) (hn : ∀ i ∈ A, d i < 0) (hp : ∀ i ∈ B, 0 < d i)
    (hd : lives d (A ∪ B)) (he : eval r d = 0) (hm : missing l A)
    (h : Complete r (block (A ∪ B) B ++ l)) : Complete r (block (A ∪ B) A ++ l) := by
  intro v
  obtain ⟨x,⟨hx,hv⟩,hu⟩ := h v
  obtain ⟨t,ht⟩ := change_block ha hn hp hd hx
  refine ⟨_,⟨ht,(eval_shift he x t).trans hv⟩,?_⟩
  rintro y ⟨hy,hy'⟩
  have hneg : lives (-d) (B ∪ A) := by
    rw [Finset.union_comm]
    exact fun i hi => by simp [hd _ hi]
  have ht' := change_block (l:=l) (x:=y) hb (d:=-d)
    (fun i hi => neg_neg_of_pos (hp i hi)) (fun i hi => neg_pos.mpr (hn i hi)) hneg
  rw [Finset.union_comm B A] at ht'
  obtain ⟨u,hu'⟩ := ht' hy
  have hd' : eval r (-d) = 0 := by simpa [eval,Finset.sum_neg_distrib] using congrArg Neg.neg he
  have hh := hu _ ⟨hu',(eval_shift hd' y u).trans hy'⟩
  have hyx : x + u • d = y := by rw [← hh,smul_neg,add_assoc,neg_add_cancel,add_zero]
  have h' : belongs (block (A ∪ B) A ++ l) (x + u • d) := hyx.symm ▸ hy
  have e := unique_shift hn h'.1 (vanishes_of_block hm h') ht.1 (vanishes_of_block hm ht)
  rw [← hyx,e]

end
end Cones

namespace Cones
noncomputable section
open Finset

set_option maxHeartbeats 900000 in
def vol (a b c : V) : ℝ :=
  a.1*(b.2.1*c.2.2-b.2.2*c.2.1)+a.2.1*(b.2.2*c.1-b.1*c.2.2)+a.2.2*(b.1*c.2.1-b.2.1*c.1)

set_option maxHeartbeats 900000 in
lemma vol_add (a b c d : V) : vol (a+b) c d = vol a c d + vol b c d := by
  simp [vol];ring
set_option maxHeartbeats 900000 in
lemma vol_smul (a b c : V) (x : ℝ) : vol (x • a) b c = x * vol a b c := by
  simp [vol];ring
set_option maxHeartbeats 900000 in
lemma vol_cyc (a b c : V) : vol a b c = vol b c a := by unfold vol;ring
set_option maxHeartbeats 900000 in
lemma vol_eq1 (a b : V) : vol a a b = 0 := by unfold vol;ring
set_option maxHeartbeats 900000 in
lemma vol_eq2 (a b : V) : vol a b a = 0 := by unfold vol;ring

set_option maxHeartbeats 900000 in
lemma span_eq (a b c x : V) :
    vol x b c • a + vol x c a • b + vol x a b • c = vol a b c • x := by
  ext <;> simp [vol] <;> ring

set_option maxHeartbeats 900000 in
def tri (a b c : Cell) (x y z : ℝ) : W :=
  fun i => (if i = a then x else 0) + (if i = b then y else 0) + (if i = c then z else 0)

set_option maxHeartbeats 900000 in
lemma three (r : Rays) (a b c : Cell) (x y z : ℝ) :
    eval r (tri a b c x y z) = x • r a + y • r b + z • r c := by
  simp [eval,tri,add_smul,Finset.sum_add_distrib,ite_smul]

set_option maxHeartbeats 900000 in
lemma from_support {x : W} {a b c : Cell} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : lives x {a,b,c}) : x = tri a b c (x a) (x b) (x c) := by
  ext i
  by_cases hi : i = a
  · subst i; simp [tri,hab,hac]
  by_cases hj : i = b
  · subst i; simp [tri,hab.symm,hbc]
  by_cases hk : i = c
  · subst i; simp [tri,hac.symm,hbc.symm]
  simp [tri,hi,hj,hk,h i (by simp [hi,hj,hk])]

set_option maxHeartbeats 900000 in
lemma linear_inj {a b c : V} {x y z : ℝ} (h : vol a b c ≠ 0)
    (e : x • a + y • b + z • c = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have he (p q : V) : x * vol a p q + y * vol b p q + z * vol c p q = 0 := by
    rw [← vol_smul,← vol_smul,← vol_smul,← vol_add,← vol_add,e]
    simp [vol]
  have hx := he b c
  have hy := he c a
  have hz := he a b
  simp only [vol_eq1,vol_eq2,(vol_cyc a b c).symm,vol_cyc c a b,mul_zero,add_zero,zero_add] at hx hy hz
  exact ⟨(mul_eq_zero.mp hx).resolve_right h,(mul_eq_zero.mp hy).resolve_right h,
    (mul_eq_zero.mp hz).resolve_right h⟩

set_option maxHeartbeats 900000 in
lemma eval_sub (r : Rays) (x y : W) : eval r (x-y) = eval r x - eval r y := by
  simp [eval,sub_smul,Finset.sum_sub_distrib]

set_option maxHeartbeats 900000 in
lemma seed {a b c o : Cell} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {r : Rays} {d : W} (h : vol (r a) (r b) (r c) ≠ 0)
    (hd : lives d {a,b,c,o}) (hn : ∀ i ∈ ({a,b,c,o} : Face), d i < 0)
    (he : eval r d = 0) : Complete r (block {a,b,c,o} {a,b,c,o}) := by
  intro v
  let m := vol (r a) (r b) (r c)
  let x := tri a b c (m⁻¹*vol v (r b) (r c)) (m⁻¹*vol v (r c) (r a)) (m⁻¹*vol v (r a) (r b))
  let U : Face := {a,b,c,o}
  have hx : lives x U := by
    intro i hi
    simp [U] at hi
    simp [x,tri,hi.1,hi.2.1,hi.2.2.1]
  have hxv : eval r x = v := by
    unfold x
    rw [three,mul_smul,mul_smul,mul_smul,
      ← smul_add,← smul_add,span_eq,inv_smul_smul₀ h]
  obtain ⟨t,ht,hv⟩ := get_shift (x:=x) (show U.Nonempty from ⟨a,by simp [U]⟩)
    hn (fun i hi t _ => by simp [hx i hi,hd i hi])
  have hl : lives (x+t • d) U := fun i hi => by simp [hx i hi,hd i hi]
  refine ⟨x+t • d,⟨⟨ht,in_block.mpr ⟨hl,hv⟩⟩,(eval_shift he x t).trans hxv⟩,?_⟩
  rintro y ⟨⟨hy,hy'⟩,hvy⟩
  obtain ⟨hl',hv'⟩ := in_block.mp hy'
  let u := (y o - x o) / d o
  have hnon := (hn o (by simp)).ne
  let z := y - (x + u • d)
  have h0 : z o = 0 := by
    simp only [z,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,u,div_mul_cancel₀ _ hnon]
    ring
  have hz : lives z {a,b,c} := by
    intro i hi
    by_cases hio : i = o
    · exact hio.symm ▸ h0
    have hu : i ∉ U := by simp [U] at *;tauto
    simp [z,hl' _ hu,hx _ hu,hd _ hu]
  have hzv : eval r z = 0 := by unfold z;rw [eval_sub,eval_shift he,hvy,hxv,sub_self]
  have ez := from_support hab hac hbc hz
  rw [ez,three] at hzv
  obtain ⟨h1,h2,h3⟩ := linear_inj h hzv
  have e : y = x + u • d := sub_eq_zero.mp (show z = 0 by rw [ez,h1,h2,h3];ext i;simp [tri])
  rw [e] at hy hv' ⊢
  rw [unique_shift hn hy hv' ht hv]

end
end Cones

namespace Cones
open Finset

set_option maxHeartbeats 700000 in
structure Quad where
  a : Cell
  b : Cell
  c : Cell
  o : Cell
  deriving DecidableEq,Repr

namespace Quad
set_option maxHeartbeats 700000 in
def U (q : Quad) : Face := {q.a,q.b,q.c,q.o}
set_option maxHeartbeats 700000 in
def distinct (q : Quad) := q.a ≠ q.b ∧ q.a ≠ q.c ∧ q.a ≠ q.o ∧ q.b ≠ q.c ∧ q.b ≠ q.o ∧ q.c ≠ q.o
set_option maxHeartbeats 700000 in
instance (q : Quad) : Decidable q.distinct := by unfold distinct;infer_instance

noncomputable section
set_option maxHeartbeats 700000 in
def dep (q : Quad) (r : Rays) : W :=
  fun i => tri q.a q.b q.c (vol (r q.o) (r q.b) (r q.c)) (vol (r q.o) (r q.c) (r q.a))
    (vol (r q.o) (r q.a) (r q.b)) i + if i = q.o then -vol (r q.a) (r q.b) (r q.c) else 0

set_option maxHeartbeats 700000 in
lemma zero (q : Quad) (r : Rays) : eval r (q.dep r) = 0 := by
  have h : eval r (q.dep r) =
      eval r (tri q.a q.b q.c (vol (r q.o) (r q.b) (r q.c)) (vol (r q.o) (r q.c) (r q.a))
      (vol (r q.o) (r q.a) (r q.b))) + (-vol (r q.a) (r q.b) (r q.c)) • r q.o := by
    simp [eval,dep,add_smul,ite_smul,Finset.sum_add_distrib]
  rw [h,three,span_eq,neg_smul,add_neg_cancel]

set_option maxHeartbeats 700000 in
lemma support (q : Quad) (r : Rays) : lives (q.dep r) q.U := by
  intro i hi
  simp [U] at hi
  simp [dep,tri,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2]

set_option maxHeartbeats 700000 in
lemma values {q : Quad} (h : q.distinct) (r : Rays) :
    q.dep r q.a = vol (r q.o) (r q.b) (r q.c) ∧
    q.dep r q.b = vol (r q.o) (r q.c) (r q.a) ∧
    q.dep r q.c = vol (r q.o) (r q.a) (r q.b) ∧
    q.dep r q.o = -vol (r q.a) (r q.b) (r q.c) := by
  obtain ⟨ab,ac,ao,bc,bo,co⟩ := h
  simp [dep,tri,ab,ac,ao,bc,bo,co,ab.symm,ac.symm,ao.symm,bc.symm,bo.symm,co.symm]

set_option maxHeartbeats 700000 in
lemma start {q : Quad} (h : q.distinct) {r : Rays} (ha : vol (r q.o) (r q.b) (r q.c) < 0)
    (hb : vol (r q.o) (r q.c) (r q.a) < 0) (hc : vol (r q.o) (r q.a) (r q.b) < 0)
    (ho : 0 < vol (r q.a) (r q.b) (r q.c)) : Complete r (block q.U q.U) := by
  apply seed h.1 h.2.1 h.2.2.2.1 ho.ne' (q.support r) _ (q.zero r)
  obtain ⟨a,b,c,d⟩ := values h r
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact a.symm ▸ ha
  · exact b.symm ▸ hb
  · exact c.symm ▸ hc
  · rw [d];exact neg_neg_of_pos ho

end
end Quad

set_option maxHeartbeats 700000 in
structure Op where
  q : Quad
  ins : Bool
  deriving DecidableEq,Repr

namespace Op
set_option maxHeartbeats 700000 in
def A (f : Op) : Face := if f.ins then {f.q.a,f.q.b,f.q.c} else {f.q.a,f.q.b}
set_option maxHeartbeats 700000 in
def B (f : Op) : Face := if f.ins then {f.q.o} else {f.q.c,f.q.o}
set_option maxHeartbeats 700000 in
def old (f : Op) := block f.q.U f.B
set_option maxHeartbeats 700000 in
def rest (f : Op) (l : Tri) := l.filter (fun s => !(f.old.contains s))
set_option maxHeartbeats 700000 in
def next (f : Op) (l : Tri) := block f.q.U f.A ++ f.rest l
set_option maxHeartbeats 700000 in
def ok (f : Op) (l : Tri) : Bool :=
  decide f.q.distinct && f.old.all (fun s => l.contains s) &&
    (f.rest l).all (fun s => (enumFace f.A).any (fun i => decide (i ∉ s)))

set_option maxHeartbeats 700000 in
lemma eqU (f : Op) : f.A ∪ f.B = f.q.U := by
  ext i
  cases he : f.ins
  · simp [A,B,Quad.U,he]; tauto
  · simp [A,B,Quad.U,he]

set_option maxHeartbeats 700000 in
lemma update {f : Op} {l : Tri} (h : f.ok l = true) {r : Rays} (m : Complete r l)
    (ha : vol (r f.q.o) (r f.q.b) (r f.q.c) < 0)
    (hb : vol (r f.q.o) (r f.q.c) (r f.q.a) < 0)
    (hc : if f.ins then vol (r f.q.o) (r f.q.a) (r f.q.b) < 0 else
      0 < vol (r f.q.o) (r f.q.a) (r f.q.b))
    (ho : vol (r f.q.a) (r f.q.b) (r f.q.c) < 0) :
    Complete r (f.next l) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    List.any_eq_true,mem_enumFace] at h
  obtain ⟨⟨hd,hl⟩,hn⟩ := h
  have eq (s : Face) : s ∈ f.old ++ f.rest l ↔ s ∈ l := by
    simp only [List.mem_append,rest,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem]
    exact ⟨fun h => h.elim (hl s) And.left,fun hs => or_iff_not_imp_left.mpr (fun h => ⟨hs,h⟩)⟩
  have hm : Complete r (f.old ++ f.rest l) := by simpa only [Complete,belongs,eq] using m
  obtain ⟨a,b,c,d⟩ := Quad.values hd r
  have hA : f.A.Nonempty := ⟨f.q.a,by unfold A;split <;> simp⟩
  have hB : f.B.Nonempty := ⟨f.q.o,by unfold B;split <;> simp⟩
  have hneg : ∀ i ∈ f.A, f.q.dep r i < 0 := by
    intro i hi
    cases ht : f.ins <;> simp [A,ht] at hi hc
    · rcases hi with rfl|rfl
      · rwa [a]
      · rwa [b]
    · rcases hi with rfl|rfl|rfl
      · rwa [a]
      · rwa [b]
      · rwa [c]
  have hpos : ∀ i ∈ f.B, 0 < f.q.dep r i := by
    intro i hi
    cases ht : f.ins <;> simp [B,ht] at hi hc
    · rcases hi with rfl|rfl
      · rwa [c]
      · rwa [d,neg_pos]
    · rw [hi,d,neg_pos];exact ho
  have hs := f.q.support r
  unfold old at hm
  unfold next
  rw [← eqU f] at hs hm ⊢
  exact patch hA hB hneg hpos hs (f.q.zero r) hn hm

end Op
end Cones

namespace Cones
open scoped unitInterval
set_option maxHeartbeats 1200000 in
abbrev Frame := Cell → ℤ × ℤ
set_option maxHeartbeats 1200000 in
def depth (i : Cell) : ℤ := if i = (0,0) then -1 else 1
set_option maxHeartbeats 1200000 in
def det (p : Frame) (a b c : Cell) :=
  (p a).1 * ((p b).2 * depth c - depth b * (p c).2) +
  (p a).2 * (depth b * (p c).1 - (p b).1 * depth c) +
  depth a * ((p b).1 * (p c).2 - (p b).2 * (p c).1)
set_option maxHeartbeats 1200000 in
def neg (p q : Frame) (a b c : Cell) :=
  decide (det p a b c < 0 ∧ det q a b c < 0 ∧ det (p+q) a b c < det p a b c + det q a b c)
set_option maxHeartbeats 1200000 in
noncomputable def rays (p q : Frame) (t : I) : Rays := fun i =>
  ((1-t.val)*(p i).1+t.val*(q i).1,(1-t.val)*(p i).2+t.val*(q i).2,depth i)

set_option maxHeartbeats 1200000 in
lemma bernstein (p q : Frame) (a b c : Cell) (t : I) :
    vol (rays p q t a) (rays p q t b) (rays p q t c) =
      (1-t.val)^2 * det p a b c + t.val^2 * det q a b c +
      (1-t.val)*t.val * ((det (p+q) a b c : ℝ)-det p a b c-det q a b c) := by
  simp only [rays,vol,det,Pi.add_apply,Prod.fst_add,Prod.snd_add]
  push_cast
  ring

set_option maxHeartbeats 1200000 in
lemma neg_vol {p q : Frame} {a b c : Cell} (h : neg p q a b c = true) (t : I) :
    vol (rays p q t a) (rays p q t b) (rays p q t c) < 0 := by
  rw [bernstein]
  obtain ⟨hp,hq,hm⟩ := of_decide_eq_true h
  have x : (det p a b c : ℝ) < 0 := by exact_mod_cast hp
  have y : (det q a b c : ℝ) < 0 := by exact_mod_cast hq
  have z : (det (p+q) a b c : ℝ) < det p a b c + det q a b c := by exact_mod_cast hm
  have a₁ := t.property.1
  have a₂ := sub_nonneg.mpr t.property.2
  have aux := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg a₂ a₁)
    (show (det (p+q) a b c : ℝ)-det p a b c-det q a b c ≤ 0 by linarith)
  rcases a₁.eq_or_lt with he|he
  · simpa [← he] using x
  · exact add_neg_of_neg_of_nonpos (add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) x.le)
      (mul_neg_of_pos_of_neg (sq_pos_of_pos he) y)) aux

set_option maxHeartbeats 1200000 in
lemma pos_vol {p q : Frame} {a b c : Cell} (h : neg p q a c b = true) (t : I) :
    0 < vol (rays p q t a) (rays p q t b) (rays p q t c) := by
  have e (u v w : V) : vol u v w = -vol u w v := by unfold vol; ring
  rw [e]
  exact neg_pos.mpr (neg_vol h t)

set_option maxHeartbeats 1200000 in
def testSeed (p q : Frame) (z : Quad) : Bool :=
  decide z.distinct && neg p q z.o z.b z.c && neg p q z.o z.c z.a &&
    neg p q z.o z.a z.b && neg p q z.a z.c z.b

set_option maxHeartbeats 1200000 in
def testOp (p q : Frame) (f : Op) : Bool :=
  neg p q f.q.o f.q.b f.q.c && neg p q f.q.o f.q.c f.q.a &&
    (if f.ins then neg p q f.q.o f.q.a f.q.b else neg p q f.q.o f.q.b f.q.a) &&
    neg p q f.q.a f.q.b f.q.c

set_option maxHeartbeats 1200000 in
def follow (p q : Frame) (goal : Tri) (l : Tri) : List Op → Bool
  | [] => l.isPerm goal
  | f::fs => f.ok l && testOp p q f && follow p q goal (f.next l) fs

set_option maxHeartbeats 1200000 in
lemma follow_sound {p q : Frame} {goal l : Tri} {ops : List Op} (t : I)
    (h : follow p q goal l ops = true) (m : Complete (rays p q t) l) :
    Complete (rays p q t) goal := by
  induction ops generalizing l with
  | nil =>
    have e := List.isPerm_iff.mp h
    simpa only [Complete,belongs,e.mem_iff] using m
  | cons f fs ih =>
    simp only [follow,testOp,Bool.and_eq_true] at h
    obtain ⟨⟨hk,⟨⟨⟨ha,hb⟩,hc⟩,ho⟩⟩,hs⟩ := h
    apply ih hs
    apply Op.update hk m (neg_vol ha t) (neg_vol hb t) _ (neg_vol ho t)
    split at hc <;> simp only [*,↓reduceIte]
    · exact neg_vol hc t
    · exact pos_vol hc t

set_option maxHeartbeats 1200000 in
def testFan (p q : Frame) (l : Tri) (z : Quad) (ops : List Op) :=
  testSeed p q z && follow p q l (block z.U z.U) ops

set_option maxHeartbeats 1200000 in
theorem sound {p q : Frame} {l : Tri} {z : Quad} {ops : List Op}
    (h : testFan p q l z ops = true) (t : I) : Complete (rays p q t) l := by
  simp only [testFan,testSeed,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hd,ha⟩,hb⟩,hc⟩,ho⟩,hh⟩ := h
  exact follow_sound t hh (Quad.start hd (neg_vol ha t) (neg_vol hb t) (neg_vol hc t) (pos_vol ho t))

end Cones

namespace Cones
open Topology
noncomputable section

set_option maxHeartbeats 700000 in
abbrev RayUnit := {v : V // ‖v‖ = 1}
set_option maxHeartbeats 700000 in
def dir (v : V) (h : v ≠ 0) : RayUnit :=
  ⟨‖v‖⁻¹ • v,by rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀
    (norm_ne_zero_iff.mpr h)]⟩

set_option maxHeartbeats 700000 in
lemma cont_dir {T : Type} [TopologicalSpace T] {f : T → V}
    (hf : Continuous f) (h : ∀ x, f x ≠ 0) : Continuous fun x => dir (f x) (h x) :=
  ((hf.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (h x))).smul hf).subtype_mk _

set_option maxHeartbeats 700000 in
lemma dir_smul {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) {a : ℝ} (ha : 0 < a)
    (e : x = a • y) : dir x hx = dir y hy := by
  subst x
  apply Subtype.ext
  change ‖a • y‖⁻¹ • a • y = ‖y‖⁻¹ • y
  rw [norm_smul,Real.norm_of_nonneg ha.le,mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ ha.ne',mul_one]

set_option maxHeartbeats 700000 in
def lift (z : ℂ) : V := (z.re,z.im,1 - (max (‖z‖-40) 0)^2 / 1600)

set_option maxHeartbeats 700000 in
def base (v : V) : ℂ := ⟨v.1,v.2.1⟩

set_option maxHeartbeats 700000 in
def good (v : V) := 0 < v.2.2 ∨ base v ≠ 0

set_option maxHeartbeats 700000 in
lemma lift_ne (z : ℂ) : lift z ≠ 0 := by
  intro h
  have he : z = 0 := congrArg base h
  subst z
  have he := congrArg (fun v : V => v.2.2) h
  norm_num [lift] at he

set_option maxHeartbeats 700000 in
def planar (z : ℂ) := dir (lift z) (lift_ne z)

set_option maxHeartbeats 700000 in
lemma planar_cont : Continuous planar := by
  apply cont_dir
  unfold lift
  fun_prop

set_option maxHeartbeats 700000 in
lemma good_scale {v : V} {a : ℝ} (ha : 0 < a) : good (a • v) ↔ good v := by
  have hb : base (a • v) = a • base v := by apply Complex.ext <;> simp [base]
  simp [good,hb,ha.ne',ha]

set_option maxHeartbeats 700000 in
lemma planar_good (z : ℂ) : good (planar z).val := by
  change good (‖lift z‖⁻¹ • lift z)
  rw [good_scale (inv_pos.mpr (norm_pos_iff.mpr (lift_ne z)))]
  by_cases h : z = 0
  · exact Or.inl (by norm_num [h,lift])
  · exact Or.inr h

set_option maxHeartbeats 700000 in
def factor (v : V) : ℝ :=
  if ‖base v‖ ≤ 40*v.2.2 then v.2.2⁻¹ else (80*‖base v‖-1600*v.2.2) / ‖base v‖^2

set_option maxHeartbeats 700000 in
lemma base_pos {v : V} (h : good v) (e : 40*v.2.2 ≤ ‖base v‖) : 0 < ‖base v‖ := by
  rcases h with h|h
  · linarith
  · exact norm_pos_iff.mpr h

set_option maxHeartbeats 700000 in
lemma north_pos {v : V} (h : good v) (e : ‖base v‖ ≤ 40*v.2.2) : 0 < v.2.2 := by
  rcases h with h|h
  · exact h
  · linarith [norm_pos_iff.mpr h]

set_option maxHeartbeats 700000 in
lemma factor_pos {v : V} (h : good v) : 0 < factor v := by
  unfold factor
  split
  · exact inv_pos.mpr (north_pos h ‹_›)
  · rename_i e
    have hn := base_pos h (le_of_not_ge e)
    exact div_pos (by linarith) (sq_pos_of_pos hn)

set_option maxHeartbeats 700000 in
lemma factor_lift {v : V} (h : good v) : lift (factor v • base v) = factor v • v := by
  have hf := factor_pos h
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [lift,base]
  · simp [lift,base]
  change 1 - (max (‖factor v • base v‖-40) 0)^2 / 1600 = factor v * v.2.2
  rw [norm_smul,Real.norm_of_nonneg hf.le]
  unfold factor
  split
  · rename_i e
    have hu := north_pos h e
    have hd : v.2.2⁻¹ * ‖base v‖ - 40 ≤ 0 :=
      sub_nonpos.mpr ((inv_mul_le_iff₀ hu).mpr (by linarith))
    rw [max_eq_right hd,inv_mul_cancel₀ hu.ne']
    norm_num
  · rename_i he
    have hz := base_pos h (le_of_not_ge he)
    have he' : 0 ≤ (80*‖base v‖-1600*v.2.2) / ‖base v‖^2 * ‖base v‖ - 40 := by
      field_simp
      linarith
    rw [max_eq_left he']
    field_simp
    ring

set_option maxHeartbeats 700000 in
lemma factor_scale {v : V} {a : ℝ} (ha : 0 < a) :
    factor (a • v) * a = factor v := by
  have hb : base (a • v) = a • base v := by apply Complex.ext <;> simp [base]
  have he : ‖base (a • v)‖ ≤ 40*(a • v).2.2 ↔ ‖base v‖ ≤ 40*v.2.2 := by
    rw [hb,norm_smul,Real.norm_of_nonneg ha.le]
    change a * ‖base v‖ ≤ 40*(a*v.2.2) ↔ _
    rw [mul_left_comm, mul_le_mul_iff_right₀ ha]
  unfold factor
  rw [if_congr he rfl rfl]
  have hs : (a • v).2.2 = a * v.2.2 := rfl
  simp only [hb,norm_smul,Real.norm_of_nonneg ha.le,hs]
  split
  · rw [mul_inv_rev,mul_assoc,inv_mul_cancel₀ ha.ne',mul_one]
  · by_cases hn : ‖base v‖ = 0
    · simp [hn]
    · field_simp

set_option maxHeartbeats 700000 in
lemma factor_one (z : ℂ) : factor (lift z) = 1 := by
  have hb : base (lift z) = z := rfl
  unfold factor
  rw [hb]
  change (if ‖z‖ ≤ 40 * (1 - (max (‖z‖-40) 0)^2 / 1600) then
    (1 - (max (‖z‖-40) 0)^2 / 1600)⁻¹ else
    (80*‖z‖-1600*(1 - (max (‖z‖-40) 0)^2 / 1600)) / ‖z‖^2) = _
  rcases le_or_gt ‖z‖ 40 with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),if_pos (by linarith)]
    norm_num
  · rw [max_eq_left (sub_nonneg.mpr h.le),if_neg (by nlinarith [sq_nonneg (‖z‖-40)])]
    have hz : 0 < ‖z‖ := by linarith
    field_simp
    ring

set_option maxHeartbeats 700000 in
def plane (v : V) : ℂ := factor v • base v

set_option maxHeartbeats 700000 in
lemma left (z : ℂ) : plane (planar z).val = z := by
  let a := ‖lift z‖⁻¹
  have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr (lift_ne z))
  have hb : base (a • lift z) = a • z := by apply Complex.ext <;> simp [base,lift]
  change factor (a • lift z) • base (a • lift z) = z
  rw [hb,smul_smul,factor_scale ha,factor_one,one_smul]

set_option maxHeartbeats 700000 in
lemma right (u : RayUnit) (h : good u.val) : planar (plane u.val) = u := by
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by rw [u.property];simp)
  have he := dir_smul (lift_ne (plane u.val)) hu (factor_pos h) (factor_lift h)
  refine he.trans (Subtype.ext ?_)
  change ‖u.val‖⁻¹ • u.val = u.val
  rw [u.property,inv_one,one_smul]

end
end Cones

namespace Cones
noncomputable section
open Topology

set_option maxHeartbeats 700000 in
lemma base_cont : Continuous base := by
  unfold base
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

set_option maxHeartbeats 700000 in
lemma plane_cont {T : Type} [TopologicalSpace T] {f : T → V} (hf : Continuous f)
    (h : ∀ x, good (f x)) : Continuous (fun x => plane (f x)) := by
  have hb := (base_cont.comp hf).norm
  have hc : Continuous (fun x => (f x).2.2) := hf.snd.snd
  refine Continuous.smul (f:=fun x => factor (f x)) ?_ (base_cont.comp hf)
  unfold factor
  refine continuous_if_le hb (continuous_const.mul hc) ?_ ?_ ?_
  · exact hc.continuousOn.inv₀ fun x hx => (north_pos (h x) hx).ne'
  · exact (((continuous_const.mul hb).sub (continuous_const.mul hc)).continuousOn.div
      (hb.pow 2).continuousOn fun x hx => (sq_pos_of_pos (base_pos (h x) hx)).ne')
  · intro x hx
    change ‖base (f x)‖ = _ at hx
    have hp := north_pos (h x) hx.le
    change (f x).2.2⁻¹ = (80 * ‖base (f x)‖ - 1600 * (f x).2.2) / ‖base (f x)‖ ^ 2
    rw [hx]
    field_simp
    ring

set_option maxHeartbeats 700000 in
def simple (l : Tri) : Set W := {x | belongs l x ∧ ∑ i, x i = 1}

set_option maxHeartbeats 700000 in
lemma compact_simple (l : Tri) : IsCompact (simple l) := by
  have h (s : Face) : IsClosed {x : W | lives x s} := by
    simp only [lives,ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  have e : simple l = stdSimplex ℝ Cell ∩ ⋃ s ∈ (l.toFinset : Set Face), {x : W | lives x s} := by
    ext x
    simp only [simple,belongs,mem_ofPred_eq,stdSimplex,mem_inter_iff,mem_iUnion,Finset.mem_coe,
      List.mem_toFinset]
    tauto
  rw [e]
  exact (isCompact_stdSimplex _ _).inter_right (l.toFinset.finite_toSet.isClosed_biUnion fun s _ => h s)

set_option maxHeartbeats 700000 in
lemma zero_of_belongs {l : Tri} {x : W} (h : belongs l x) : belongs l 0 := by
  obtain ⟨_,s,hs,_⟩ := h
  exact ⟨fun _ => le_rfl,_,hs,fun _ _ => rfl⟩

set_option maxHeartbeats 700000 in
lemma scale_belongs {l : Tri} {x : W} (h : belongs l x) {a : ℝ} (ha : 0 ≤ a) :
    belongs l (a • x) := by
  obtain ⟨hx,s,hs,hl⟩ := h
  exact ⟨fun i => mul_nonneg ha (hx i),_,hs,fun i hi => by simp [hl _ hi]⟩

set_option maxHeartbeats 700000 in
lemma eval_scale (r : Rays) (a : ℝ) (x : W) : eval r (a • x) = a • eval r x := by
  simp [eval,Finset.smul_sum,mul_smul]

set_option maxHeartbeats 700000 in
lemma nz {l : Tri} {r : Rays} (h : Complete r l) (x : ↥(simple l)) : eval r x.val ≠ 0 := by
  intro he
  have h0 : eval r 0 = 0 := by simp [eval]
  have hz := (h 0).unique ⟨x.property.1,he⟩ ⟨zero_of_belongs x.property.1,h0⟩
  have he' := x.property.2
  rw [hz] at he'
  simp at he'

set_option maxHeartbeats 700000 in
def radial {l : Tri} {r : Rays} (h : Complete r l) (x : ↥(simple l)) :=
  dir (eval r x.val) (nz h x)

set_option maxHeartbeats 700000 in
lemma radial_bij {l : Tri} {r : Rays} (h : Complete r l) : Bijective (radial h) := by
  constructor
  · intro x y he
    let a := ‖eval r x.val‖⁻¹
    let b := ‖eval r y.val‖⁻¹
    have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr (nz h x))
    have hb : 0 < b := inv_pos.mpr (norm_pos_iff.mpr (nz h y))
    have hx : eval r (a • x.val) = (radial h x).val := eval_scale _ _ _
    have hy : eval r (b • y.val) = (radial h x).val := by rw [he];exact eval_scale _ _ _
    have hz := (h _).unique ⟨scale_belongs x.property.1 ha.le,hx⟩ ⟨scale_belongs y.property.1 hb.le,hy⟩
    have hh := congrArg (fun z : W => ∑ i, z i) hz
    have hab : a = b := by
      simpa only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,x.property.2,y.property.2,mul_one] using hh
    rw [← hab] at hz
    exact Subtype.ext (smul_right_injective _ ha.ne' hz)
  · intro v
    obtain ⟨x,⟨hx,hv⟩,_⟩ := h v.val
    have hp : 0 < ∑ i, x i := by
      have hne : x ≠ 0 := by
        intro e
        have hh := v.property
        rw [← hv,e] at hh
        simp [eval] at hh
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
      exact lt_of_lt_of_le (lt_of_le_of_ne (hx.1 i) hi.symm)
        (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i))
    let a := (∑ i, x i)⁻¹
    have ha : 0 < a := inv_pos.mpr hp
    let y : ↥(simple l) := ⟨a • x,scale_belongs hx ha.le,by
      simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,a,inv_mul_cancel₀ hp.ne']⟩
    have hv' : v.val ≠ 0 := norm_ne_zero_iff.mp (by rw [v.property];simp)
    have hy : eval r y.val = a • v.val := by change eval r (a • x) = _;rw [eval_scale,hv]
    refine ⟨y,(dir_smul (nz h y) hv' ha hy).trans (Subtype.ext ?_)⟩
    change ‖v.val‖⁻¹ • v.val = v.val
    rw [v.property,inv_one,one_smul]

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]

set_option maxHeartbeats 700000 in
def round {l : Tri} {r : T → Rays} (hc : Continuous r) (h : ∀ t, Complete (r t) l) :
    T × ↥(simple l) ≃ₜ T × RayUnit := by
  letI : CompactSpace ↥(simple l) := isCompact_iff_compactSpace.mp (compact_simple l)
  let F : T × ↥(simple l) → T × RayUnit := fun z => (z.1,radial (h z.1) z.2)
  have hi : Injective F := by
    rintro ⟨t,x⟩ ⟨s,y⟩ he
    have ht : t = s := congrArg Prod.fst he
    subst s
    exact Prod.ext rfl ((radial_bij (h t)).1 (congrArg Prod.snd he))
  have hs : Surjective F := by
    rintro ⟨t,v⟩
    obtain ⟨x,hx⟩ := (radial_bij (h t)).2 v
    exact ⟨(t,x),Prod.ext rfl hx⟩
  have hf : Continuous F := by
    apply continuous_fst.prodMk
    apply cont_dir
    unfold eval
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).smul ((continuous_apply i).comp (hc.comp continuous_fst))
  exact Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective F ⟨hi,hs⟩) hf

end
end Cones

namespace Cones
open Topology Layered
noncomputable section

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
def fit (l : Tri) := (∀ i : Cell, ∃ s ∈ l, i ∈ s) ∧
  (∀ s ∈ l, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → i.1 ≠ j.1 ∧ i.2 ≠ j.2)
set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
def double (x : W) := ∃ i j, i ≠ j ∧ 0 < x i ∧ 0 < x j

variable {l : Tri}

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
def vertex (hl : fit l) (i : Cell) : ↥(simple l) :=
  ⟨fun j => if j = i then 1 else 0,
    ⟨fun j => by dsimp only; split <;> norm_num,by
      obtain ⟨s,hs,hi⟩ := hl.1 i
      exact ⟨s,hs,fun j hj => if_neg (fun e : j = i => hj (e.symm ▸ hi))⟩⟩,by simp⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
lemma vertex_val (hl : fit l) (i j : Cell) :
    (vertex hl i).val j = if j = i then 1 else 0 := rfl

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
lemma double_iff (hl : fit l) (x : ↥(simple l)) :
    double x.val ↔ ∀ i, x ≠ vertex hl i := by
  constructor
  · rintro ⟨i,j,hij,hi,hj⟩ k rfl
    rw [vertex_val] at hi hj
    split at hi <;> split at hj <;> first | contradiction | grind
  · intro hn
    have hp : ∃ i, 0 < x.val i := by
      by_contra! he
      have hh := x.property.2
      have hh' : x.val = 0 := funext fun i => le_antisymm (he i) (x.property.1.1 i)
      simp [hh'] at hh
    obtain ⟨i,hi⟩ := hp
    by_contra he
    have hz (j : Cell) (hj : j ≠ i) : x.val j = 0 :=
      le_antisymm (le_of_not_gt fun h => he ⟨j,i,hj,h,hi⟩) (x.property.1.1 _)
    have he' : x.val i = 1 := by
      have hs := x.property.2
      rw [Finset.sum_eq_single i (fun j _ hj => hz j hj) (by simp)] at hs
      exact hs
    apply hn i
    apply Subtype.ext
    ext j
    rw [vertex_val]
    split
    · rwa [‹j=i›]
    · exact hz j ‹_›

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
def flatten (p : ↥(sheet l)) : ↥(simple l) :=
  ⟨fun i => p.val.val i,⟨p.val.property.1,by
    obtain ⟨s,hs,h⟩ := p.property
    exact ⟨s,hs,fun i hi => le_antisymm (le_of_not_gt fun e => hi (h i e)) (p.val.property.1 i)⟩⟩,
      p.val.property.2.1⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
def unflatten (hl : fit l) (x : ↥(simple l)) (hd : double x.val) : ↥(sheet l) :=
  ⟨⟨WithLp.toLp 2 x.val,x.property.1.1,x.property.2,by
    obtain ⟨s,hs,h⟩ := x.property.1.2
    have m (i : Cell) (hi : 0 < x.val i) : i ∈ s := by
      by_contra h'
      exact hi.ne' (h i h')
    exact fun i j hij hi hj => hl.2 s hs i (m i hi) j (m j hj) hij,hd⟩,
    by
      obtain ⟨s,hs,h⟩ := x.property.1.2
      exact ⟨s,hs,fun i hi => by by_contra hh; exact hi.ne' (h i hh)⟩⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
lemma cont_flatten : Continuous (flatten (l:=l)) := by
  unfold flatten
  fun_prop

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
lemma cont_unflatten {T : Type} [TopologicalSpace T] (hl : fit l) {x : T → ↥(simple l)}
    (hx : Continuous x) (hd : ∀ t, double (x t).val) :
    Continuous fun t => unflatten hl (x t) (hd t) :=
  (((PiLp.continuous_toLp 2 (fun _ : Cell => ℝ)).comp
    (continuous_subtype_val.comp hx)).subtype_mk _).subtype_mk _

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
def valid (r : Rays) (z : Cell → ℂ) (o : Cell) :=
  ¬good (r o) ∧ ∀ i, i ≠ o → r i = lift (z i)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
lemma vertex_eval (hl : fit l) (r : Rays) (i : Cell) : eval r (vertex hl i).val = r i := by
  simp [eval,vertex_val,ite_smul]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
lemma vertex_rad {r : Rays} {o : Cell} {z : Cell → ℂ} (hl : fit l) (m : Complete r l)
    (hv : valid r z o) {i : Cell} (hi : i ≠ o) :
    radial m (vertex hl i) = planar (z i) := by
  apply Subtype.ext
  change ‖eval r (vertex hl i).val‖⁻¹ • eval r (vertex hl i).val = _
  rw [vertex_eval,hv.2 i hi];rfl

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
lemma good_iff {r : Rays} (hl : fit l) (m : Complete r l) {o : Cell} (ho : ¬good (r o))
    (x : ↥(simple l)) : good (radial m x).val ↔ x ≠ vertex hl o := by
  have test (v : RayUnit) : ¬good v.val → v.val = (0,0,-1) := by
    intro h
    unfold good at h
    push Not at h
    have hx : v.val.1 = 0 := congrArg Complex.re h.2
    have hy : v.val.2.1 = 0 := congrArg Complex.im h.2
    have hz := v.property
    rw [Prod.norm_def,Prod.norm_def,hx,hy,norm_zero,max_eq_right (norm_nonneg _),
      max_eq_right (norm_nonneg _),Real.norm_eq_abs,abs_of_nonpos h.1] at hz
    exact Prod.ext hx (Prod.ext hy (by change v.val.2.2 = -1;linarith))
  have hn : ¬good (radial m (vertex hl o)).val := by
    change ¬good (‖eval r (vertex hl o).val‖⁻¹ • eval r (vertex hl o).val)
    rw [good_scale (inv_pos.mpr (norm_pos_iff.mpr (nz m _))),vertex_eval]
    exact ho
  refine ⟨fun h he => hn (he ▸ h),fun h => by
    by_contra hh
    exact h ((radial_bij m).1 (Subtype.ext ((test _ hh).trans (test _ hn).symm)))⟩

end
end Cones

namespace Cones
open Topology Layered
noncomputable section
variable {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    {l : Tri} {r : T → Rays} {z : T → Cell → ℂ} {o : Cell}

set_option maxHeartbeats 700000 in
set_option maxRecDepth 3000 in
def outside (z : T → Cell → ℂ) (o : Cell) :=
  {p : T × ℂ | ∀ i, i ≠ o → p.2 ≠ z p.1 i}

set_option maxHeartbeats 700000 in
set_option maxRecDepth 3000 in
lemma tag_free (hl : fit l) {v : Rays} {w : Cell → ℂ} (m : Complete v l)
    (hv : valid v w o) (x : ↥(simple l)) :
    double x.val ↔ good (radial m x).val ∧ ∀ i, i ≠ o → radial m x ≠ planar (w i) := by
  rw [double_iff hl,good_iff hl m hv.1]
  constructor
  · exact fun h => ⟨h o,fun i hi he => h i ((radial_bij m).1 (he.trans (vertex_rad hl m hv hi).symm))⟩
  · rintro ⟨h,k⟩ i
    by_cases e : i = o
    · rwa [e]
    · exact fun he => k i e (by rw [he,vertex_rad hl m hv e])

set_option maxHeartbeats 700000 in
set_option maxRecDepth 3000 in
def picture {l : Tri} (v : Rays) (p : ↥(sheet l)) : ℂ := plane (eval v (flatten p).val)

set_option maxHeartbeats 700000 in
set_option maxRecDepth 3000 in
lemma picture_eq {v : Rays} (m : Complete v l) (p : ↥(sheet l)) :
    picture v p = plane (radial m (flatten p)).val := by
  let x := eval v (flatten p).val
  have hx : 0 < ‖x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (nz m _))
  have he : base (‖x‖⁻¹ • x) = ‖x‖⁻¹ • base x := by apply Complex.ext <;> simp [base]
  change factor x • base x = factor (‖x‖⁻¹ • x) • base (‖x‖⁻¹ • x)
  rw [he,smul_smul,factor_scale hx]

set_option maxHeartbeats 700000 in
set_option maxRecDepth 3000 in
def family (hl : fit l) (hc : Continuous r) (h : ∀ t, Complete (r t) l)
    (hv : ∀ t, valid (r t) (z t) o) : T × ↥(sheet l) ≃ₜ ↥(outside z o) := by
  let E := round hc h
  let F (p : T × ↥(sheet l)) := (p.1,flatten p.2)
  let G (y : ↥(outside z o)) := (y.val.1,planar y.val.2)
  have hF : Continuous F := continuous_fst.prodMk (cont_flatten.comp continuous_snd)
  have hG : Continuous G := continuous_subtype_val.fst.prodMk (planar_cont.comp continuous_subtype_val.snd)
  have hE (x : T × ↥(simple l)) : E x = (x.1,radial (h x.1) x.2) := rfl
  have hEF (p : T × ↥(sheet l)) :
      good (E (F p)).2.val ∧ ∀ i, i ≠ o → (E (F p)).2 ≠ planar (z p.1 i) :=
    (tag_free hl (h p.1) (hv p.1) _).mp p.2.val.property.2.2.2
  have hd (y : ↥(outside z o)) : double (E.symm (G y)).2.val := by
    apply (tag_free hl (h (E.symm (G y)).1) (hv _) _).mpr
    have he := (hE (E.symm (G y))).symm.trans (E.apply_symm_apply (G y))
    have ht := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    change (E.symm (G y)).1 = y.val.1 at ht
    change radial (h (E.symm (G y)).1) (E.symm (G y)).2 = planar y.val.2 at hy
    rw [hy,ht]
    exact ⟨planar_good _,fun i hi he' => y.property i hi (by
      simpa only [left] using congrArg (fun u : RayUnit => plane u.val) he')⟩
  let f : T × ↥(sheet l) → ↥(outside z o) := fun p => ⟨(p.1,plane (E (F p)).2.val),by
    intro i hi he
    exact (hEF p).2 i hi ((right _ (hEF p).1).symm.trans (congrArg planar he))⟩
  let g : ↥(outside z o) → T × ↥(sheet l) := fun y =>
    ((E.symm (G y)).1,unflatten hl _ (hd y))
  have e1 (p) : G (f p) = E (F p) := Prod.ext rfl (right _ (hEF p).1)
  have e2 (y) : F (g y) = E.symm (G y) := rfl
  have hi : Injective F := fun p q he =>
    Prod.ext (show (F p).1 = (F q).1 from congrArg Prod.fst he) (Subtype.ext (Subtype.ext
      (congrArg (fun u : T × ↥(simple l) => WithLp.toLp 2 u.2.val) he)))
  have hj : Injective G := by
    intro x y he
    have e := congrArg (fun u : T × RayUnit => plane u.2.val) he
    change plane (planar x.val.2).val = plane (planar y.val.2).val at e
    rw [left,left] at e
    exact Subtype.ext (Prod.ext (show (G x).1 = (G y).1 from congrArg Prod.fst he) e)
  refine ⟨⟨f,g,fun p => hi ?_,fun y => hj ?_⟩,?_,?_⟩
  · rw [e2,e1,E.symm_apply_apply]
  · rw [e1,e2,E.apply_symm_apply]
  · exact (continuous_fst.prodMk (plane_cont (continuous_subtype_val.comp
      (E.continuous.comp hF).snd) (fun p => (hEF p).1))).subtype_mk _
  · exact (E.symm.continuous.comp hG).fst.prodMk
      (cont_unflatten hl (E.symm.continuous.comp hG).snd hd)

set_option maxHeartbeats 700000 in
set_option maxRecDepth 3000 in
lemma family_map (hl : fit l) (hc : Continuous r) (h : ∀ t, Complete (r t) l)
    (hv : ∀ t, valid (r t) (z t) o) (t : T) (p : ↥(sheet l)) :
    (family hl hc h hv (t,p)).val = (t,picture (r t) p) :=
  Prod.ext rfl (picture_eq (h t) p).symm

end
end Cones

namespace Cones
open Topology Layered
open scoped unitInterval
noncomputable section

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3000 in
abbrev Weight := {w : W // ∀ i, 0 < w i}
set_option maxHeartbeats 750000 in
set_option maxRecDepth 3000 in
def recip (w : Weight) : Weight := ⟨fun i => (w.val i)⁻¹,fun i => inv_pos.mpr (w.property i)⟩
set_option maxHeartbeats 750000 in
set_option maxRecDepth 3000 in
def mass (w : Weight) (x : X) := ∑ i, w.val i * x.val i

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3000 in
lemma mass_pos (w : Weight) (x : X) : 0 < mass w x := by
  obtain ⟨i,_,_,hi,_⟩ := x.property.2.2.2
  exact lt_of_lt_of_le (mul_pos (w.property i) hi)
    (Finset.single_le_sum (f:=fun j => w.val j * x.val j)
      (fun j _ => mul_nonneg (w.property j).le (x.property.1 j)) (Finset.mem_univ i))

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3000 in
def wt (w : Weight) (x : X) : ChessCoordinates :=
  WithLp.toLp 2 fun i => w.val i * x.val i / mass w x

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3000 in
lemma wt_pos (w : Weight) (x : X) (i : Cell) : 0 < wt w x i ↔ 0 < x.val i := by
  change 0 < w.val i * x.val i / mass w x ↔ _
  rw [lt_div_iff₀ (mass_pos w x),zero_mul,mul_pos_iff_of_pos_left (w.property i)]

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3000 in
def adjust (w : Weight) (x : X) : X :=
  ⟨wt w x,by
    refine ⟨fun i => div_nonneg (mul_nonneg (w.property i).le (x.property.1 i)) (mass_pos _ _).le,?_,
      fun i j h hi hj => x.property.2.2.1 _ _ h ((wt_pos _ _ _).mp hi) ((wt_pos _ _ _).mp hj),?_⟩
    · simp only [wt,PiLp.toLp_apply,← Finset.sum_div]
      exact div_self (mass_pos w x).ne'
    · obtain ⟨i,j,h,hi,hj⟩ := x.property.2.2.2
      exact ⟨i,j,h,(wt_pos _ _ _).mpr hi,(wt_pos _ _ _).mpr hj⟩⟩

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3000 in
lemma recip_mass (w : Weight) (x : X) :
    mass (recip w) (adjust w x) = 1 / mass w x := by
  have he (i : Cell) : (recip w).val i * (adjust w x).val i = x.val i / mass w x := by
    change (w.val i)⁻¹ * (w.val i * x.val i / mass w x) = _
    rw [← mul_div_assoc,inv_mul_cancel_left₀ (w.property _).ne']
  unfold mass at * 
  simp_rw [he,← Finset.sum_div,x.property.2.1]

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3000 in
lemma adjust_inv (w : Weight) (x : X) : adjust (recip w) (adjust w x) = x := by
  apply Subtype.ext
  ext i
  change (w.val i)⁻¹ * (w.val i * x.val i / mass w x) / mass (recip w) (adjust w x) = _
  rw [recip_mass,← mul_div_assoc,inv_mul_cancel_left₀ (w.property _).ne']
  have := mass_pos w x
  field_simp

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3000 in
lemma adjust_cont {T : Type} [TopologicalSpace T] {w : T → Weight} {x : T → X}
    (hw : Continuous w) (hx : Continuous x) : Continuous fun t => adjust (w t) (x t) := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 (fun _ : Cell => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  have hw' (j : Cell) : Continuous fun t => (w t).val j :=
    (continuous_apply j).comp (continuous_subtype_val.comp hw)
  have hx' (j : Cell) : Continuous fun t => (x t).val j :=
    (PiLp.continuous_apply 2 (fun _ : Cell => ℝ) j).comp (continuous_subtype_val.comp hx)
  exact ((hw' i).mul (hx' i)).div (continuous_finsetSum _ fun j _ =>
    (hw' j).mul (hx' j)) (fun t => (mass_pos (w t) (x t)).ne')

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3000 in
lemma recip_cont : Continuous recip := by
  unfold recip
  exact (continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).inv₀
    (fun w : Weight => (w.property i).ne')).subtype_mk _

variable {l : Tri}
set_option maxHeartbeats 750000 in
set_option maxRecDepth 3000 in
def stretch (w : Weight) (p : ↥(sheet l)) : ↥(sheet l) :=
  ⟨adjust w p.val,by
    obtain ⟨s,hs,h⟩ := p.property
    exact ⟨s,hs,fun i hi => h i ((wt_pos _ _ i).mp hi)⟩⟩

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3000 in
lemma stretch_inv (w : Weight) (p : ↥(sheet l)) : stretch (recip w) (stretch w p) = p :=
  Subtype.ext (adjust_inv _ _)

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3000 in
lemma inv_stretch (w : Weight) (p : ↥(sheet l)) : stretch w (stretch (recip w) p) = p := by
  have e : recip (recip w) = w := Subtype.ext (funext fun i => inv_inv _)
  simpa only [e] using stretch_inv (recip w) p

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3000 in
lemma stretch_cont {T : Type} [TopologicalSpace T] {w : T → Weight} {p : T → ↥(sheet l)}
    (hw : Continuous w) (hp : Continuous p) : Continuous fun t => stretch (w t) (p t) :=
  (adjust_cont hw (continuous_subtype_val.comp hp)).subtype_mk _

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3000 in
def unity : Weight := ⟨fun _ => 1,fun _ => one_pos⟩
set_option maxHeartbeats 750000 in
set_option maxRecDepth 3000 in
lemma stretch_id (p : ↥(sheet l)) : stretch unity p = p := by
  apply Subtype.ext
  apply Subtype.ext
  ext i
  change 1 * p.val.val i / mass unity p.val = p.val.val i
  simp [mass,unity,p.val.property.2.1]

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3000 in
def ease (w : Weight) (t : I) : Weight :=
  ⟨fun i => (1-t.val)*w.val i + t.val,fun i => by
    rcases t.property.1.eq_or_lt with h|h
    · simpa [← h] using w.property i
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) (w.property i).le) h⟩

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3000 in
def reshape (w : Weight) (l : Tri) : I × ↥(sheet l) ≃ₜ I × ↥(sheet l) where
  toFun p := (p.1,stretch (ease w p.1) p.2)
  invFun p := (p.1,stretch (recip (ease w p.1)) p.2)
  left_inv p := Prod.ext rfl (stretch_inv _ _)
  right_inv p := Prod.ext rfl (inv_stretch _ _)
  continuous_toFun := continuous_fst.prodMk (stretch_cont (by unfold ease;fun_prop) continuous_snd)
  continuous_invFun := continuous_fst.prodMk (stretch_cont
    (recip_cont.comp (by unfold ease;fun_prop)) continuous_snd)

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3000 in
def weightRays (w : Weight) (r : Rays) : Rays := fun i => w.val i • r i

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3000 in
lemma plane_scale {a : ℝ} (ha : 0 < a) (v : V) : plane (a • v) = plane v := by
  have hb : base (a • v) = a • base v := by apply Complex.ext <;> simp [base]
  rw [plane,hb,smul_smul,factor_scale ha];rfl

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3000 in
lemma weight_pic (w : Weight) (r : Rays) (p : ↥(sheet l)) :
    picture r (stretch w p) = picture (weightRays w r) p := by
  have he : eval r (flatten (stretch w p)).val =
      (mass w p.val)⁻¹ • eval (weightRays w r) (flatten p).val := by
    rw [eval,eval,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (w.val i * p.val.val i / mass w p.val) • r i =
      (mass w p.val)⁻¹ • p.val.val i • w.val i • r i
    rw [smul_smul,smul_smul,div_eq_mul_inv]
    congr 1
    ring
  rw [picture,he,plane_scale (inv_pos.mpr (mass_pos _ _))]
  rfl

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3000 in
def balanced (r : Rays) (f : Flip) := r f.c + r f.d = r f.a + r f.b

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3000 in
lemma stable {f : Flip} (hf : f.canFlip l = true) {r : Rays} (h : balanced r f)
    (p : ↥(sheet l)) : picture r (Flip.step hf p) = picture r p := by
  let t := f.width p.val.val
  have he : eval r (flatten (Flip.step hf p)).val =
      eval r (flatten p).val + t • r f.c + t • r f.d - t • r f.a - t • r f.b := by
    unfold eval
    simp only [flatten,step_val hf,Flip.ends,Flip.travel,PiLp.toLp_apply,add_smul,
      sub_smul,ite_smul,zero_smul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    simp [t]
  unfold balanced at h
  rw [picture,he,add_assoc,← smul_add,h,smul_add]
  simp only [← add_assoc,add_sub_cancel_right,add_right_comm _ (t • r f.a) (t • r f.b)]
  rfl

end
end Cones

namespace Cones
open Topology
open scoped unitInterval
noncomputable section

set_option maxHeartbeats 700000 in
def merge {A : Type} (x y : I → A) (t : I) :=
  if h : t.val ≤ 1/2 then x ⟨2*t.val,by constructor <;> linarith [t.property.1]⟩
  else y ⟨2*t.val-1,by constructor <;> linarith [t.property.2]⟩

set_option maxHeartbeats 700000 in
@[simp] lemma merge_zero {A : Type} (x y : I → A) : merge x y 0 = x 0 := by
  unfold merge
  rw [dif_pos (by norm_num)]
  exact congrArg x (Subtype.ext (by simp))

set_option maxHeartbeats 700000 in
@[simp] lemma merge_one {A : Type} (x y : I → A) : merge x y 1 = y 1 := by
  unfold merge
  rw [dif_neg (by norm_num)]
  exact congrArg y (Subtype.ext (by norm_num))

set_option maxHeartbeats 700000 in
def early (t : I) (h : t.val ≤ 1/2) : I := ⟨2*t.val,by constructor <;> linarith [t.property.1]⟩
set_option maxHeartbeats 700000 in
def late (t : I) (h : 1/2 ≤ t.val) : I := ⟨2*t.val-1,by constructor <;> linarith [t.property.2]⟩

set_option maxHeartbeats 700000 in
lemma merge_left {A : Type} (x y : I → A) (t : I) (h : t.val ≤ 1/2) :
    merge x y t = x (early t h) := dif_pos h

set_option maxHeartbeats 700000 in
lemma merge_right {A : Type} {x y : I → A} (e : x 1 = y 0) (t : I) (h : 1/2 ≤ t.val) :
    merge x y t = y (late t h) := by
  rcases h.eq_or_lt with h'|h'
  · rw [merge_left _ _ _ h'.ge,show early t h'.ge = 1 from Subtype.ext (by
      change 2*t.val = 1;linarith),show late t h = 0 from Subtype.ext (by
      change 2*t.val-1 = 0;linarith),e]
  · exact dif_neg h'.not_ge

variable {A : Type} [TopologicalSpace A] {o : Cell}
    {z z' : I → Cell → ℂ} {f g k : A → ℂ}

set_option maxHeartbeats 700000 in
def Phase (o : Cell) (z : I → Cell → ℂ) (f g : A → ℂ) : Prop :=
  ∃ F : I → A → ℂ, F 0 = f ∧ F 1 = g ∧
    (∀ t, Injective (F t)) ∧
    (∀ t v, (∃ a, F t a = v) ↔ ∀ i, i ≠ o → v ≠ z t i) ∧
    (∀ (B : Type) [TopologicalSpace B] (u : B → I) (a : B → A), Continuous u →
       (Continuous a ↔ Continuous (fun b => F (u b) (a b))))

set_option maxHeartbeats 700000 in
lemma phase_of_chart (E : I × A ≃ₜ ↥(outside z o))
    (ht : ∀ t a, (E (t,a)).val.1 = t)
    (h0 : ∀ a, (E (0,a)).val.2 = f a) (h1 : ∀ a, (E (1,a)).val.2 = g a) :
    Phase o z f g := by
  let F (t : I) (a : A) := (E (t,a)).val.2
  refine ⟨F,funext h0,funext h1,?_,?_,?_⟩
  · intro t a b he
    have e : (t,a) = (t,b) := E.injective (Subtype.ext (Prod.ext
      ((ht t a).trans (ht t b).symm) he))
    exact congrArg Prod.snd e
  · intro t v
    constructor
    · rintro ⟨a,rfl⟩
      intro i hi
      have h := (E (t,a)).property i hi
      rw [ht] at h
      exact h
    · intro h
      obtain ⟨⟨s,a⟩,he⟩ := E.surjective ⟨(t,v),h⟩
      have e := ht s a
      rw [he] at e
      change t = s at e
      subst s
      exact ⟨a,congrArg (fun u : ↥(outside z o) => u.val.2) he⟩
  · intro B _ u a hu
    constructor
    · exact fun ha => (continuous_subtype_val.comp (E.continuous.comp (hu.prodMk ha))).snd
    · intro hf
      have he : Continuous fun b => (E (u b,a b)).val := by
        have e : (fun b => (E (u b,a b)).val) = fun b => (u b,F (u b) (a b)) :=
          funext fun b => Prod.ext (ht _ _) rfl
        rw [e]
        exact hu.prodMk hf
      have hn : Continuous fun b => E (u b,a b) := he.subtype_mk _
      simpa [comp_def] using (E.symm.continuous.comp hn).snd

set_option maxHeartbeats 700000 in
lemma Phase.chart (h : Phase o z f g) :
    ∃ E : I × A ≃ₜ ↥(outside z o), (∀ t a, (E (t,a)).val.1 = t) ∧
      (∀ a, (E (0,a)).val.2 = f a) ∧ (∀ a, (E (1,a)).val.2 = g a) := by
  obtain ⟨F,h0,h1,hi,hs,hc⟩ := h
  let H : I × A → ↥(outside z o) := fun p =>
    ⟨(p.1,F p.1 p.2),(hs _ _).mp ⟨p.2,rfl⟩⟩
  have hb : Bijective H := by
    constructor
    · rintro ⟨t,a⟩ ⟨s,b⟩ he
      have e : t = s := congrArg (fun v : ↥(outside z o) => v.val.1) he
      subst s
      exact Prod.ext rfl (hi t (congrArg (fun v : ↥(outside z o) => v.val.2) he))
    · rintro ⟨⟨t,v⟩,hv⟩
      obtain ⟨a,ha⟩ := (hs t v).mpr hv
      exact ⟨(t,a),Subtype.ext (Prod.ext rfl ha)⟩
  let e := Equiv.ofBijective H hb
  have et (y : ↥(outside z o)) : (e.symm y).1 = y.val.1 :=
    congrArg (fun v : ↥(outside z o) => v.val.1) (e.apply_symm_apply y)
  have ef (y : ↥(outside z o)) : F (e.symm y).1 (e.symm y).2 = y.val.2 :=
    congrArg (fun v : ↥(outside z o) => v.val.2) (e.apply_symm_apply y)
  have hu : Continuous fun y => (e.symm y).1 := by
    simp_rw [et]
    exact continuous_subtype_val.fst
  have ha : Continuous fun y => (e.symm y).2 := by
    rw [hc _ _ _ hu]
    simp_rw [ef]
    exact continuous_subtype_val.snd
  exact ⟨⟨e,(continuous_fst.prodMk ((hc _ _ _ continuous_fst).mp continuous_snd)).subtype_mk _,
    hu.prodMk ha⟩,fun _ _ => rfl,congrFun h0,congrFun h1⟩

set_option maxHeartbeats 700000 in
lemma Phase.comp {A' : Type} [TopologicalSpace A'] (e : A' ≃ₜ A)
    (h : Phase o z f g) : Phase o z (f ∘ e) (g ∘ e) := by
  obtain ⟨E,ht,h0,h1⟩ := h.chart
  exact phase_of_chart (((Homeomorph.refl _).prodCongr e).trans E)
    (fun t a => ht t (e a)) (fun a => h0 (e a)) (fun a => h1 (e a))

set_option maxHeartbeats 700000 in
lemma Phase.join (h : Phase o z f g) (h' : Phase o z' g k) (_he : z 1 = z' 0) :
    Phase o (merge z z') f k := by
  obtain ⟨F,h0,h1,hi,hs,hc⟩ := h
  obtain ⟨G,g0,g1,gi,gs,gc⟩ := h'
  refine ⟨merge F G,by rw [merge_zero,h0],by rw [merge_one,g1],?_,?_,?_⟩
  · intro t
    unfold merge
    split
    · exact hi _
    · exact gi _
  · intro t v
    unfold merge
    split
    · exact hs _ _
    · exact gs _ _
  · intro B _ u a hu
    let L := {b : B | (u b).val ≤ 1/2}
    let R := {b : B | 1/2 ≤ (u b).val}
    have le : IsClosed L := isClosed_le (continuous_subtype_val.comp hu) continuous_const
    have re : IsClosed R := isClosed_le continuous_const (continuous_subtype_val.comp hu)
    have test {Y : Type} [TopologicalSpace Y] (v : B → Y) : Continuous v ↔
        Continuous (fun b : ↥L => v b.val) ∧ Continuous (fun b : ↥R => v b.val) := by
      refine ⟨fun hv => ⟨hv.comp continuous_subtype_val,hv.comp continuous_subtype_val⟩,?_⟩
      rintro ⟨l,r⟩
      have l' : ContinuousOn v L := continuousOn_iff_continuous_domRestrict.mpr l
      have r' : ContinuousOn v R := continuousOn_iff_continuous_domRestrict.mpr r
      have e : L ∪ R = univ := Set.eq_univ_of_forall fun b => le_total (u b).val (1/2)
      simpa only [e,continuousOn_univ] using l'.union_of_isClosed r' le re
    rw [test a,test (fun b => merge F G (u b) (a b))]
    have hL : Continuous fun b : ↥L => early (u b.val) b.property := by unfold early;fun_prop
    have hR : Continuous fun b : ↥R => late (u b.val) b.property := by unfold late;fun_prop
    rw [hc _ _ _ hL,gc _ _ _ hR]
    simp only [show (fun b : ↥L => merge F G (u b.val) (a b.val)) =
        (fun b => F (early (u b.val) b.property) (a b.val)) from
          funext fun b => congrFun (merge_left F G _ b.property) _,
      show (fun b : ↥R => merge F G (u b.val) (a b.val)) =
        (fun b => G (late (u b.val) b.property) (a b.val)) from
          funext fun b => congrFun (merge_right (h1.trans g0.symm) _ b.property) _]

end
end Cones

namespace Cones
open Layered Topology
open scoped unitInterval
noncomputable section
variable {l : Tri} {r : Rays} {f : Flip} {fs : List Flip}

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
def coherent (r : Rays) (f : Flip) := ∃ w : Weight, balanced (weightRays w r) f

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
def warp (h : f.canFlip l = true) (w : Weight) :
    I × ↥(sheet l) ≃ₜ I × ↥(sheet (f.patch l)) :=
  ((reshape w l).symm.trans ((Homeomorph.refl I).prodCongr (Flip.step h))).trans
    (reshape w (f.patch l))

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
lemma warp_zero (h : f.canFlip l = true) {w : Weight} (hw : balanced (weightRays w r) f)
    (p : ↥(sheet l)) : picture r (warp h w (0,p)).2 = picture r p := by
  have he : ease w 0 = w := by apply Subtype.ext;ext i;simp [ease]
  change picture r (stretch (ease w 0) (Flip.step h (stretch (recip (ease w 0)) p))) = _
  rw [he,weight_pic,stable h hw,← weight_pic,inv_stretch]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
lemma warp_one (h : f.canFlip l = true) (w : Weight) (p : ↥(sheet l)) :
    warp h w (1,p) = (1,Flip.step h p) := by
  have he : ease w 1 = unity := by apply Subtype.ext;ext i;simp [ease,unity]
  have hi : recip unity = unity := by apply Subtype.ext;ext i;simp [recip,unity]
  change ((1:I),stretch (ease w 1) (Flip.step h (stretch (recip (ease w 1)) p))) = _
  rw [he,hi,stretch_id,stretch_id]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
lemma warps (h : legal l fs = true) (hc : ∀ f ∈ fs, coherent r f) :
    ∃ H : I × ↥(sheet l) ≃ₜ I × ↥(sheet (run l fs)),
      (∀ p, (H p).1 = p.1) ∧ (∀ p, picture r (H (0,p)).2 = picture r p) ∧
      ∀ p, H (1,p) = (1,chain fs h p) := by
  induction fs generalizing l with
  | nil => exact ⟨Homeomorph.refl _,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  | cons f fs ih =>
    have hh := Bool.and_eq_true_iff.mp (show (f.canFlip l && legal (f.patch l) fs) = true from h)
    obtain ⟨w,hw⟩ := hc f (by simp)
    obtain ⟨H,ht,h0,h1⟩ := ih hh.2 (fun a ha => hc a (List.mem_cons_of_mem _ ha))
    refine ⟨(warp hh.1 w).trans H,fun p => ht _,fun p => ?_,fun p => ?_⟩
    · exact (h0 (warp hh.1 w (0,p)).2).trans (warp_zero hh.1 hw p)
    · exact (congrArg H (warp_one hh.1 w p)).trans (h1 _)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
def Track (o : Cell) (z : I → Cell → ℂ) (l : Tri) (fs : List Flip) (r s : Rays) :=
  ∃ h : legal l fs = true, Phase o z (picture (l:=l) r)
    (picture (l:=run l fs) s ∘ chain fs h)

variable {o : Cell} {z : I → Cell → ℂ} {R : I → Rays}

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
lemma track_start (h : legal l fs = true) (hc : ∀ f ∈ fs, coherent (R 0) f)
    (hl : fit (run l fs)) (hr : Continuous R) (hc' : ∀ t, Complete (R t) (run l fs))
    (hv : ∀ t, valid (R t) (z t) o) : Track o z l fs (R 0) (R 1) := by
  obtain ⟨H,ht,h0,h1⟩ := warps h hc
  refine ⟨h,phase_of_chart (H.trans (family hl hr hc' hv)) ?_ ?_ ?_⟩
  · intro t p
    rw [Homeomorph.trans_apply,← Prod.eta (H (t,p)),family_map]
    exact ht _
  · intro p
    rw [Homeomorph.trans_apply,← Prod.eta (H (0,p)),family_map]
    simp only [ht]
    exact h0 _
  · intro p
    rw [Homeomorph.trans_apply,h1,family_map];rfl

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
lemma run_cat (l : Tri) (fs gs : List Flip) :
    run l (fs ++ gs) = run (run l fs) gs := by
  induction fs generalizing l <;> simp [run, *]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
lemma legal_cat {gs : List Flip} (h : legal l fs = true) (k : legal (run l fs) gs = true) :
    legal l (fs++gs) = true := by
  induction fs generalizing l with
  | nil => exact k
  | cons f fs ih =>
    simp only [legal,Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨h.1,ih h.2 k⟩

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
lemma chain_cat {gs : List Flip} (h : legal l fs = true) (k : legal (run l fs) gs = true)
    (p : ↥(sheet l)) : (chain (fs++gs) (legal_cat h k) p).val =
      (chain gs k (chain fs h p)).val := by
  induction fs generalizing l with
  | nil => rfl
  | cons f fs ih =>
    have hh := Bool.and_eq_true_iff.mp (show (f.canFlip l && legal (f.patch l) fs) = true from h)
    exact ih hh.2 k (Flip.step hh.1 p)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
lemma Track.join {s u : Rays} {gs : List Flip} {z' : I → Cell → ℂ}
    (h : Track o z l fs r s) (k : Track o z' (run l fs) gs s u)
    (hz : z 1 = z' 0) : Track o (merge z z') l (fs++gs) r u := by
  obtain ⟨h,h'⟩ := h
  obtain ⟨k,k'⟩ := k
  refine ⟨legal_cat h k,?_⟩
  have he : picture (l:=run l (fs++gs)) u ∘ chain (fs++gs) (legal_cat h k) =
      (picture (l:=run (run l fs) gs) u ∘ chain gs k) ∘ chain fs h := by
    funext p
    change plane (eval u (fun i => (chain (fs++gs) (legal_cat h k) p).val.val i)) =
      plane (eval u (fun i => (chain gs k (chain fs h p)).val.val i))
    rw [chain_cat h k]
  rw [he]
  exact h'.join (k'.comp (chain fs h)) hz

end
end Cones

namespace Cones
open Layered Topology
open scoped unitInterval

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4500 in
def south : Cell := (0,0)
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4500 in
def safe (p : Frame) : Bool :=
  decide (p south = (0,0) ∧ ∀ i, |(p i).1|+|(p i).2| ≤ 40)

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4500 in
def coeff (p : Frame) (f : Flip) (i : Cell) : ℤ :=
  if i = f.a then max 1 |det p f.d f.b f.c|
  else if i = f.b then max 1 |det p f.d f.c f.a|
  else if i = f.c then max 1 |det p f.d f.a f.b|
  else if i = f.d then max 1 |det p f.a f.b f.c|
  else 1

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4500 in
def coord (p : Frame) (i : Cell) : ℤ × ℤ × ℤ := ((p i).1,(p i).2,depth i)
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4500 in
def checkFlip (p : Frame) (f : Flip) : Bool :=
  let g := fun i => coeff p f i • coord p i
  decide (g f.c + g f.d = g f.a + g f.b)

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4500 in
def fits (l : Tri) : Bool :=
  decide (∀ i : Cell, ∃ s ∈ l, i ∈ s) &&
  l.all (fun s => (enumFace s).all (fun i => (enumFace s).all (fun j =>
    decide (i ≠ j → i.1 ≠ j.1 ∧ i.2 ≠ j.2))))

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4500 in
lemma fit_of {l : Tri} (h : fits l = true) : fit l := by
  simpa only [fits,fit,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,mem_enumFace] using h

noncomputable section

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4500 in
def positions (p : Frame) (i : Cell) : ℂ := ⟨(p i).1,(p i).2⟩
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4500 in
def stroke (p q : Frame) (t : I) (i : Cell) :=
  (1-t.val) • positions p i + t.val • positions q i

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4500 in
lemma radius_ok {p : Frame} (h : safe p = true) (i : Cell) : ‖positions p i‖ ≤ 40 := by
  have e := (of_decide_eq_true h).2 i
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [positions]
  exact_mod_cast e

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4500 in
def frame (p : Frame) : Rays := fun i => ((p i).1,(p i).2,depth i)

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4500 in
lemma checkFlip_sound {p : Frame} {f : Flip} (h : checkFlip p f = true) : coherent (frame p) f := by
  have hp (i : Cell) : 0 < coeff p f i := by
    unfold coeff
    split_ifs <;> first | exact lt_of_lt_of_le one_pos (le_max_left _ _) | exact one_pos
  let w : Weight := ⟨fun i => (coeff p f i : ℝ),fun i => by dsimp only;exact_mod_cast hp i⟩
  have he := of_decide_eq_true h
  refine ⟨w,?_⟩
  have e1 := congrArg Prod.fst he
  have e2 := congrArg (fun u : ℤ × ℤ × ℤ => u.2.1) he
  have e3 := congrArg (fun u : ℤ × ℤ × ℤ => u.2.2) he
  simp [coord] at e1 e2 e3
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [weightRays,frame,w]
  · exact_mod_cast e1
  · exact_mod_cast e2
  · exact_mod_cast e3

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4500 in
@[simp] lemma rays_zero (p q : Frame) : rays p q 0 = frame p := by ext i <;> simp [rays,frame]
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4500 in
@[simp] lemma rays_one (p q : Frame) : rays p q 1 = frame q := by ext i <;> simp [rays,frame]
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4500 in
@[simp] lemma stroke_zero (p q : Frame) : stroke p q 0 = positions p := by ext i;simp [stroke]
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4500 in
@[simp] lemma stroke_one (p q : Frame) : stroke p q 1 = positions q := by ext i;simp [stroke]

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4500 in
lemma stroke_valid {p q : Frame} (hp : safe p = true) (hq : safe q = true) (t : I) :
    valid (rays p q t) (stroke p q t) south := by
  have he (i : Cell) : base (rays p q t i) = stroke p q t i := by
    apply Complex.ext <;> simp [base,rays,stroke,positions]
  constructor
  · have h1 := (of_decide_eq_true hp).1
    have h2 := (of_decide_eq_true hq).1
    change ¬ (0 < (depth south : ℝ) ∨ base (rays p q t south) ≠ 0)
    rw [he]
    norm_num [depth,← show south = (0,0) from rfl,stroke,positions,h1,h2,Complex.ext_iff]
  · intro i hi
    have hb : ‖stroke p q t i‖ ≤ 40 := by
      have h := t.property.1
      have k := sub_nonneg.mpr t.property.2
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_of_nonneg k,Real.norm_of_nonneg h]
      linarith [mul_le_mul_of_nonneg_left (radius_ok hp i) k,
        mul_le_mul_of_nonneg_left (radius_ok hq i) h]
    refine Prod.ext (congrArg Complex.re (he i)) (Prod.ext (congrArg Complex.im (he i)) ?_)
    have hd : depth i = 1 := if_neg hi
    change (depth i : ℝ) = 1 - (max (‖stroke p q t i‖ - 40) 0)^2 / 1600
    rw [hd,max_eq_right (sub_nonpos.mpr hb)]
    norm_num

end

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4500 in
structure Scene where
  target : Frame
  steps : List Flip
  origin : Quad
  ops : List Op

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4500 in
def approved (l : Tri) (p : Frame) (u : Scene) :=
  safe p && safe u.target && legal l u.steps && u.steps.all (checkFlip p) &&
  fits (run l u.steps) && testFan p u.target (run l u.steps) u.origin u.ops

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4500 in
lemma validScene {l : Tri} {p : Frame} {u : Scene} (h : approved l p u = true) :
    Track south (stroke p u.target) l u.steps (frame p) (frame u.target) := by
  simp only [approved,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hp,hq⟩,hs⟩,hw⟩,hf⟩,ht⟩ := h
  have hcoh : ∀ f ∈ u.steps, coherent (rays p u.target 0) f := by
    rw [rays_zero]
    exact fun f h => checkFlip_sound (hw f h)
  have hc : Continuous (rays p u.target) := by unfold rays;fun_prop
  simpa only [rays_zero,rays_one] using track_start hs hcoh (fit_of hf) hc (sound ht)
    (stroke_valid hp hq)

end Cones

namespace Cones
open Layered Topology
open scoped unitInterval

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 5000 in
def checks (l : Tri) (p : Frame) (s : Scene) : List Scene → Bool
  | [] => approved l p s
  | u::us => approved l p s && checks (run l s.steps) s.target u us

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 5000 in
def finish (s : Scene) : List Scene → Frame
  | [] => s.target
  | u::us => finish u us

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 5000 in
def moves (s : Scene) : List Scene → List Flip
  | [] => s.steps
  | u::us => s.steps ++ moves u us

noncomputable section

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 5000 in
def film (p : Frame) (s : Scene) : List Scene → I → Cell → ℂ
  | [] => stroke p s.target
  | u::us => merge (stroke p s.target) (film s.target u us)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 5000 in
lemma film_start (p : Frame) (s : Scene) (ss : List Scene) : film p s ss 0 = positions p := by
  cases ss <;> simp [film]

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 5000 in
lemma film_end (p : Frame) (s : Scene) (ss : List Scene) :
    film p s ss 1 = positions (finish s ss) := by
  induction ss generalizing p s with
  | nil => simp [film,finish]
  | cons u us ih => rw [film,merge_one,ih,finish]

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 5000 in
lemma follow_movie {l : Tri} {p : Frame} {s : Scene} {ss : List Scene}
    (h : checks l p s ss = true) :
    Track south (film p s ss) l (moves s ss) (frame p) (frame (finish s ss)) := by
  induction ss generalizing l p s with
  | nil => exact validScene h
  | cons u us ih =>
    simp only [checks,Bool.and_eq_true] at h
    exact (validScene h.1).join (ih h.2) ((stroke_one _ _).trans (film_start _ _ _).symm)

open ClosedBraid
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 5000 in
def traceSet (z : I → Cell → ℂ) : Set (Circle × ℂ) :=
  {v | ∃ t i, i ≠ south ∧ v = (tick t,z t i)}

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 5000 in
lemma cut_eq {z : I → Cell → ℂ} (he : z 1 = z 0) :
    roll ⁻¹' (traceSet z)ᶜ = outside z south := by
  ext ⟨t,x⟩
  constructor
  · exact fun h i hi hx => h ⟨t,i,hi,Prod.ext rfl hx⟩
  · rintro h ⟨s,i,hi,k⟩
    have ht : tick t = tick s := congrArg Prod.fst k
    have hx : x = z s i := congrArg Prod.snd k
    apply h i hi
    change x = z t i
    rw [hx]
    rcases tick_kernel ht with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [he]

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 5000 in
def Ends (P : Set (Circle × ℂ)) :=
  ∃ E : PageSpace × I ≃ₜ ↥(roll ⁻¹' Pᶜ), (∀ u, (E u).val.1 = u.2) ∧
    ∀ p, (E (p,1)).val.2 = (E (monodromy p,0)).val.2

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 5000 in
theorem bridge {p : Frame} {s : Scene} {ss : List Scene} (h : checks page p s ss = true)
    (he : finish s ss = p) (hm : moves s ss = movie) : Ends (traceSet (film p s ss)) := by
  have ht := follow_movie h
  rw [he,hm] at ht
  obtain ⟨hl,H⟩ := ht
  obtain ⟨E,Et,E0,E1⟩ := H.chart
  have ep : film p s ss 1 = film p s ss 0 := by rw [film_start,film_end,he]
  unfold Ends
  rw [cut_eq ep]
  refine ⟨(Homeomorph.prodComm _ _).trans E,fun u => Et _ _,fun x => ?_⟩
  change (E (1,x)).val.2 = (E (0,monodromy x)).val.2
  rw [E1,E0];rfl

end
end Cones
namespace Cones
open Layered
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def initial : Frame := (fun i : Cell => (![![(0,0),(8,12),(-8,2),(6,0),(-10,-8)],![(-2,2),(0,-20),(-20,2),(4,20),(18,-8)],![(-12,0),(-18,-10),(12,-16),(20,4),(-6,18)],![(10,6),(-16,12),(-10,-18),(-4,-6),(14,14)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def first : Scene := ⟨(fun i : Cell => (![![(0,0),(6,12),(-6,0),(4,0),(-8,-10)],![(-2,0),(2,-20),(-20,4),(2,20),(20,-6)],![(-10,0),(-18,-8),(12,-16),(20,6),(-10,18)],![(8,6),(-12,8),(-10,-18),(-4,-6),(12,16)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(0,0),(2,2),(3,3),(2,4)⟩,[⟨⟨(0,0),(2,2),(2,4),(0,3)⟩,true⟩,⟨⟨(2,2),(2,4),(0,3),(3,3)⟩,false⟩,⟨⟨(2,4),(0,0),(0,3),(0,1)⟩,true⟩,⟨⟨(0,0),(2,2),(0,3),(1,4)⟩,true⟩,⟨⟨(0,3),(0,0),(1,4),(0,1)⟩,false⟩,⟨⟨(3,3),(2,4),(0,3),(1,0)⟩,true⟩,⟨⟨(0,3),(3,3),(1,0),(2,2)⟩,false⟩,⟨⟨(0,1),(1,4),(0,3),(3,0)⟩,true⟩,⟨⟨(0,3),(0,1),(3,0),(2,4)⟩,false⟩,⟨⟨(0,0),(1,4),(0,1),(2,3)⟩,true⟩,⟨⟨(1,4),(0,1),(2,3),(3,0)⟩,false⟩,⟨⟨(0,0),(2,3),(0,1),(3,4)⟩,true⟩,⟨⟨(2,4),(0,0),(0,1),(1,3)⟩,true⟩,⟨⟨(0,0),(0,1),(1,3),(3,4)⟩,false⟩,⟨⟨(3,3),(0,0),(2,4),(3,1)⟩,true⟩,⟨⟨(2,4),(3,3),(3,1),(1,0)⟩,false⟩,⟨⟨(3,3),(0,0),(3,1),(0,4)⟩,true⟩,⟨⟨(2,2),(0,0),(3,3),(1,1)⟩,true⟩,⟨⟨(0,0),(3,3),(1,1),(0,4)⟩,false⟩,⟨⟨(0,0),(3,1),(0,4),(1,2)⟩,true⟩,⟨⟨(3,1),(3,3),(0,4),(2,0)⟩,true⟩,⟨⟨(0,4),(3,1),(2,0),(1,2)⟩,false⟩,⟨⟨(0,0),(1,2),(0,4),(2,1)⟩,true⟩,⟨⟨(1,1),(0,0),(0,4),(3,2)⟩,true⟩,⟨⟨(0,0),(0,4),(3,2),(2,1)⟩,false⟩,⟨⟨(3,3),(3,1),(1,0),(0,2)⟩,true⟩,⟨⟨(3,3),(3,1),(0,2),(2,0)⟩,false⟩]⟩
set_option maxRecDepth 32000 in
def sc1 : Scene := ⟨(fun i : Cell => (![![(0,0),(4,14),(-6,-2),(4,0),(-6,-10)],![(0,-4),(2,-20),(-20,4),(-2,20),(20,-4)],![(-10,0),(-18,-8),(14,-16),(18,8),(-14,16)],![(6,6),(-8,2),(-10,-18),(-4,-4),(10,18)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[⟨(0,0),(3,1),(2,4),(1,2)⟩,⟨(2,0),(0,4),(3,3),(1,2)⟩,⟨(2,4),(1,0),(3,1),(0,3)⟩,⟨(1,1),(3,3),(2,2),(0,4)⟩],⟨(0,0),(2,2),(3,1),(0,3)⟩,[⟨⟨(2,2),(0,0),(3,1),(2,0)⟩,true⟩,⟨⟨(2,2),(0,0),(2,0),(0,4)⟩,true⟩,⟨⟨(3,1),(2,2),(2,0),(0,2)⟩,true⟩,⟨⟨(2,2),(2,0),(0,2),(0,4)⟩,false⟩,⟨⟨(0,2),(2,2),(0,4),(3,3)⟩,true⟩,⟨⟨(0,4),(0,2),(3,3),(2,0)⟩,false⟩,⟨⟨(0,0),(3,1),(2,0),(1,2)⟩,true⟩,⟨⟨(2,0),(0,0),(1,2),(0,4)⟩,false⟩,⟨⟨(2,0),(0,4),(1,2),(3,3)⟩,false⟩,⟨⟨(3,1),(0,0),(0,3),(2,4)⟩,true⟩,⟨⟨(3,1),(0,0),(2,4),(1,2)⟩,false⟩,⟨⟨(2,2),(3,1),(0,3),(1,0)⟩,true⟩,⟨⟨(2,2),(3,1),(1,0),(0,2)⟩,false⟩,⟨⟨(2,2),(0,2),(1,0),(3,3)⟩,false⟩,⟨⟨(0,0),(2,2),(0,3),(1,4)⟩,true⟩,⟨⟨(0,3),(0,0),(1,4),(2,4)⟩,false⟩,⟨⟨(2,4),(0,0),(1,4),(2,3)⟩,true⟩,⟨⟨(2,4),(2,3),(1,4),(3,0)⟩,true⟩,⟨⟨(1,4),(2,4),(3,0),(0,3)⟩,false⟩,⟨⟨(2,2),(0,0),(0,4),(1,1)⟩,true⟩,⟨⟨(0,0),(1,2),(0,4),(2,1)⟩,true⟩,⟨⟨(1,1),(0,0),(0,4),(3,2)⟩,true⟩,⟨⟨(0,0),(0,4),(3,2),(2,1)⟩,false⟩,⟨⟨(0,0),(2,3),(2,4),(0,1)⟩,true⟩,⟨⟨(2,3),(2,4),(0,1),(3,0)⟩,false⟩,⟨⟨(0,0),(2,3),(0,1),(3,4)⟩,true⟩,⟨⟨(2,4),(0,0),(0,1),(1,3)⟩,true⟩,⟨⟨(0,0),(0,1),(1,3),(3,4)⟩,false⟩]⟩
def sc2 : Scene := ⟨(fun i : Cell => (![![(0,0),(4,14),(-6,-4),(2,0),(-4,-12)],![(0,-6),(2,-20),(-20,4),(-2,20),(20,-4)],![(-10,-2),(-18,-8),(14,-14),(18,8),(-14,14)],![(6,6),(-6,-2),(-10,-18),(-8,-6),(10,18)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(2,4),(0,0),(1,0),(0,3)⟩,[⟨⟨(0,0),(2,4),(1,0),(2,0)⟩,true⟩,⟨⟨(2,4),(1,0),(2,0),(3,1)⟩,true⟩,⟨⟨(2,4),(1,0),(3,1),(0,3)⟩,false⟩,⟨⟨(0,0),(2,4),(2,0),(1,2)⟩,true⟩,⟨⟨(2,4),(2,0),(1,2),(3,1)⟩,false⟩,⟨⟨(1,0),(0,0),(2,0),(3,3)⟩,true⟩,⟨⟨(0,0),(2,0),(3,3),(1,2)⟩,false⟩,⟨⟨(2,4),(0,0),(0,3),(2,3)⟩,true⟩,⟨⟨(0,0),(1,0),(0,3),(2,2)⟩,true⟩,⟨⟨(0,0),(1,0),(2,2),(3,3)⟩,false⟩,⟨⟨(0,0),(2,2),(0,3),(1,4)⟩,true⟩,⟨⟨(0,3),(0,0),(1,4),(2,3)⟩,false⟩,⟨⟨(2,4),(2,3),(0,3),(3,0)⟩,true⟩,⟨⟨(2,3),(0,3),(3,0),(1,4)⟩,false⟩,⟨⟨(0,0),(2,3),(2,4),(3,4)⟩,true⟩,⟨⟨(3,4),(2,3),(2,4),(0,1)⟩,true⟩,⟨⟨(2,3),(2,4),(0,1),(3,0)⟩,false⟩,⟨⟨(0,0),(3,4),(2,4),(1,3)⟩,true⟩,⟨⟨(3,4),(2,4),(1,3),(0,1)⟩,false⟩,⟨⟨(2,2),(0,0),(3,3),(0,4)⟩,true⟩,⟨⟨(0,0),(3,3),(0,4),(1,2)⟩,false⟩,⟨⟨(1,0),(3,3),(2,0),(0,2)⟩,true⟩,⟨⟨(2,0),(1,0),(0,2),(3,1)⟩,false⟩,⟨⟨(2,2),(0,0),(0,4),(1,1)⟩,true⟩,⟨⟨(0,0),(1,2),(0,4),(2,1)⟩,true⟩,⟨⟨(0,4),(0,0),(2,1),(1,1)⟩,false⟩,⟨⟨(1,1),(0,0),(2,1),(3,2)⟩,true⟩,⟨⟨(2,1),(1,1),(3,2),(0,4)⟩,false⟩]⟩
def sc3 : Scene := ⟨(fun i : Cell => (![![(0,0),(2,14),(-6,-6),(0,0),(-4,-12)],![(-2,-8),(4,-20),(-20,2),(-4,20),(20,-2)],![(-10,-4),(-18,-10),(14,-14),(18,10),(-14,14)],![(6,8),(-4,-4),(-8,-18),(-10,-6),(8,18)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[⟨(1,2),(0,4),(3,3),(2,1)⟩,⟨(1,0),(0,3),(2,2),(3,1)⟩,⟨(2,4),(3,1),(1,2),(0,3)⟩,⟨(2,2),(3,3),(1,0),(0,4)⟩],⟨(0,0),(2,2),(1,2),(3,0)⟩,[⟨⟨(2,2),(1,2),(3,0),(0,3)⟩,true⟩,⟨⟨(1,2),(0,0),(3,0),(2,4)⟩,true⟩,⟨⟨(3,0),(1,2),(2,4),(0,3)⟩,false⟩,⟨⟨(2,2),(1,2),(0,3),(3,1)⟩,true⟩,⟨⟨(2,4),(0,0),(3,0),(1,3)⟩,true⟩,⟨⟨(0,0),(2,2),(3,0),(1,4)⟩,true⟩,⟨⟨(2,2),(3,0),(1,4),(0,3)⟩,false⟩,⟨⟨(2,2),(0,0),(1,2),(3,3)⟩,true⟩,⟨⟨(1,2),(2,2),(3,3),(3,1)⟩,false⟩,⟨⟨(0,0),(1,4),(3,0),(2,3)⟩,true⟩,⟨⟨(3,0),(0,0),(2,3),(1,3)⟩,false⟩,⟨⟨(2,2),(0,0),(3,3),(0,4)⟩,true⟩,⟨⟨(3,3),(1,2),(3,1),(2,0)⟩,true⟩,⟨⟨(2,2),(3,3),(3,1),(1,0)⟩,true⟩,⟨⟨(2,2),(3,3),(1,0),(0,4)⟩,false⟩,⟨⟨(3,3),(3,1),(1,0),(0,2)⟩,true⟩,⟨⟨(3,3),(3,1),(0,2),(2,0)⟩,false⟩,⟨⟨(3,3),(0,0),(1,2),(2,1)⟩,true⟩,⟨⟨(3,3),(0,0),(2,1),(0,4)⟩,false⟩,⟨⟨(1,3),(2,3),(3,0),(0,1)⟩,true⟩,⟨⟨(3,0),(1,3),(0,1),(2,4)⟩,false⟩,⟨⟨(0,0),(2,3),(1,3),(3,4)⟩,true⟩,⟨⟨(2,3),(1,3),(3,4),(0,1)⟩,false⟩,⟨⟨(0,0),(2,1),(0,4),(3,2)⟩,true⟩,⟨⟨(2,2),(0,0),(0,4),(1,1)⟩,true⟩,⟨⟨(0,0),(0,4),(1,1),(3,2)⟩,false⟩]⟩
def sc4 : Scene := ⟨(fun i : Cell => (![![(0,0),(2,14),(-8,-6),(0,0),(0,-12)],![(-4,-10),(6,-18),(-20,4),(-4,20),(20,0)],![(-10,-4),(-14,-12),(16,-12),(16,10),(-14,14)],![(2,8),(0,-6),(-4,-20),(-14,-6),(8,18)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(2,4),(0,0),(2,1),(1,4)⟩,[⟨⟨(0,0),(2,4),(2,1),(1,2)⟩,true⟩,⟨⟨(2,4),(2,1),(1,2),(1,4)⟩,false⟩,⟨⟨(2,1),(1,2),(1,4),(3,3)⟩,true⟩,⟨⟨(1,2),(1,4),(3,3),(2,4)⟩,false⟩,⟨⟨(0,0),(2,1),(1,4),(0,4)⟩,true⟩,⟨⟨(2,1),(1,4),(0,4),(3,3)⟩,false⟩,⟨⟨(3,3),(1,4),(0,4),(1,0)⟩,true⟩,⟨⟨(3,3),(1,4),(1,0),(2,4)⟩,false⟩,⟨⟨(3,3),(2,4),(1,0),(0,2)⟩,true⟩,⟨⟨(3,3),(2,4),(0,2),(2,0)⟩,true⟩,⟨⟨(3,3),(2,4),(2,0),(1,2)⟩,false⟩,⟨⟨(2,4),(1,4),(1,0),(3,1)⟩,true⟩,⟨⟨(1,0),(2,4),(3,1),(0,2)⟩,false⟩,⟨⟨(0,2),(2,4),(3,1),(2,0)⟩,false⟩,⟨⟨(2,0),(2,4),(3,1),(1,2)⟩,false⟩,⟨⟨(1,4),(0,0),(0,4),(2,2)⟩,true⟩,⟨⟨(0,4),(1,4),(2,2),(1,0)⟩,false⟩,⟨⟨(1,0),(1,4),(2,2),(3,1)⟩,false⟩,⟨⟨(3,1),(2,4),(1,4),(0,3)⟩,true⟩,⟨⟨(1,4),(3,1),(0,3),(2,2)⟩,false⟩,⟨⟨(3,1),(2,4),(0,3),(1,2)⟩,false⟩,⟨⟨(0,0),(2,1),(0,4),(3,2)⟩,true⟩,⟨⟨(2,2),(0,0),(0,4),(1,1)⟩,true⟩,⟨⟨(0,0),(0,4),(1,1),(3,2)⟩,false⟩,⟨⟨(2,4),(0,0),(1,4),(3,0)⟩,true⟩,⟨⟨(1,4),(2,4),(3,0),(0,3)⟩,false⟩,⟨⟨(2,4),(0,0),(3,0),(0,1)⟩,true⟩,⟨⟨(0,0),(3,0),(0,1),(1,4)⟩,false⟩,⟨⟨(0,0),(1,4),(0,1),(2,3)⟩,true⟩,⟨⟨(1,4),(0,1),(2,3),(3,0)⟩,false⟩,⟨⟨(2,4),(0,0),(0,1),(1,3)⟩,true⟩,⟨⟨(0,0),(2,3),(0,1),(3,4)⟩,true⟩,⟨⟨(0,1),(0,0),(3,4),(1,3)⟩,false⟩]⟩
def sc5 : Scene := ⟨(fun i : Cell => (![![(0,0),(2,14),(-8,-6),(-2,2),(2,-14)],![(-8,-10),(10,-18),(-20,4),(-4,20),(20,2)],![(-10,-2),(-12,-16),(18,-10),(16,12),(-14,14)],![(0,8),(2,-6),(-2,-20),(-18,-6),(8,18)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[⟨(1,2),(2,1),(0,0),(3,3)⟩,⟨(2,2),(0,3),(3,1),(1,4)⟩,⟨(1,2),(3,1),(2,0),(0,3)⟩,⟨(2,4),(0,3),(1,2),(3,0)⟩,⟨(3,3),(0,4),(2,1),(1,0)⟩,⟨(2,2),(1,0),(3,1),(0,4)⟩],⟨(0,0),(1,2),(1,4),(0,2)⟩,[⟨⟨(1,4),(0,0),(0,2),(0,4)⟩,true⟩,⟨⟨(0,2),(1,4),(0,4),(3,1)⟩,true⟩,⟨⟨(0,2),(1,4),(3,1),(1,2)⟩,false⟩,⟨⟨(0,0),(0,2),(0,4),(2,1)⟩,true⟩,⟨⟨(2,1),(0,2),(0,4),(1,0)⟩,true⟩,⟨⟨(0,2),(0,4),(1,0),(3,1)⟩,false⟩,⟨⟨(0,0),(1,2),(0,2),(3,3)⟩,true⟩,⟨⟨(0,2),(0,0),(3,3),(2,1)⟩,false⟩,⟨⟨(0,2),(2,1),(3,3),(1,0)⟩,false⟩,⟨⟨(1,2),(3,1),(0,2),(2,0)⟩,true⟩,⟨⟨(0,2),(1,2),(2,0),(3,3)⟩,false⟩,⟨⟨(3,1),(1,2),(1,4),(0,3)⟩,true⟩,⟨⟨(3,1),(1,2),(0,3),(2,0)⟩,false⟩,⟨⟨(1,2),(0,0),(1,4),(3,0)⟩,true⟩,⟨⟨(1,4),(1,2),(3,0),(0,3)⟩,false⟩,⟨⟨(0,0),(1,4),(3,0),(2,3)⟩,true⟩,⟨⟨(1,2),(0,0),(3,0),(2,4)⟩,true⟩,⟨⟨(0,0),(3,0),(2,4),(2,3)⟩,false⟩,⟨⟨(0,0),(2,3),(2,4),(1,3)⟩,true⟩,⟨⟨(1,4),(0,0),(0,4),(2,2)⟩,true⟩,⟨⟨(0,4),(1,4),(2,2),(3,1)⟩,false⟩,⟨⟨(2,3),(2,4),(1,3),(0,1)⟩,true⟩,⟨⟨(2,3),(2,4),(0,1),(3,0)⟩,false⟩,⟨⟨(0,0),(2,3),(1,3),(3,4)⟩,true⟩,⟨⟨(2,3),(1,3),(3,4),(0,1)⟩,false⟩,⟨⟨(2,2),(0,0),(0,4),(1,1)⟩,true⟩,⟨⟨(0,0),(2,1),(0,4),(3,2)⟩,true⟩,⟨⟨(0,4),(0,0),(3,2),(1,1)⟩,false⟩]⟩
def sc6 : Scene := ⟨(fun i : Cell => (![![(0,0),(0,14),(-6,-6),(2,4),(4,-14)],![(-4,-10),(8,-18),(-12,6),(-8,18),(20,4)],![(-4,0),(-14,-14),(16,-12),(14,14),(-16,12)],![(4,8),(10,-4),(-4,-20),(-20,-4),(4,20)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(0,0),(1,2),(3,0),(0,4)⟩,[⟨⟨(0,0),(1,2),(0,4),(3,3)⟩,true⟩,⟨⟨(3,3),(1,2),(0,4),(0,2)⟩,true⟩,⟨⟨(1,2),(3,0),(0,4),(0,3)⟩,true⟩,⟨⟨(0,4),(1,2),(0,3),(0,2)⟩,false⟩,⟨⟨(3,0),(0,0),(0,4),(1,4)⟩,true⟩,⟨⟨(0,4),(3,0),(1,4),(0,3)⟩,false⟩,⟨⟨(0,3),(1,4),(0,4),(3,1)⟩,true⟩,⟨⟨(0,4),(0,3),(3,1),(0,2)⟩,false⟩,⟨⟨(0,0),(3,3),(0,4),(2,1)⟩,true⟩,⟨⟨(3,3),(0,4),(2,1),(0,2)⟩,false⟩,⟨⟨(2,1),(0,2),(0,4),(1,0)⟩,true⟩,⟨⟨(0,2),(0,4),(1,0),(3,1)⟩,false⟩,⟨⟨(2,1),(0,2),(1,0),(3,3)⟩,false⟩,⟨⟨(1,2),(0,0),(3,0),(2,4)⟩,true⟩,⟨⟨(0,0),(1,4),(3,0),(2,3)⟩,true⟩,⟨⟨(3,0),(0,0),(2,3),(2,4)⟩,false⟩,⟨⟨(0,2),(1,2),(0,3),(2,0)⟩,true⟩,⟨⟨(0,2),(1,2),(2,0),(3,3)⟩,false⟩,⟨⟨(0,3),(0,2),(2,0),(3,1)⟩,false⟩,⟨⟨(0,0),(2,3),(2,4),(3,4)⟩,true⟩,⟨⟨(2,3),(2,4),(3,4),(3,0)⟩,false⟩,⟨⟨(1,4),(0,0),(0,4),(2,2)⟩,true⟩,⟨⟨(0,4),(1,4),(2,2),(3,1)⟩,false⟩,⟨⟨(0,0),(2,1),(0,4),(3,2)⟩,true⟩,⟨⟨(2,2),(0,0),(0,4),(1,1)⟩,true⟩,⟨⟨(0,0),(0,4),(1,1),(3,2)⟩,false⟩,⟨⟨(2,4),(3,4),(3,0),(0,1)⟩,true⟩,⟨⟨(3,4),(3,0),(0,1),(2,3)⟩,false⟩,⟨⟨(0,0),(3,4),(2,4),(1,3)⟩,true⟩,⟨⟨(3,4),(2,4),(1,3),(0,1)⟩,false⟩]⟩
def sc7 : Scene := ⟨(fun i : Cell => (![![(0,0),(-2,14),(-2,-6),(6,6),(6,-14)],![(0,-10),(4,-20),(-4,6),(-10,18),(18,8)],![(2,2),(-16,-12),(14,-14),(12,16),(-18,10)],![(6,10),(20,-4),(-6,-18),(-20,-2),(0,20)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[⟨(0,0),(1,2),(3,3),(2,4)⟩,⟨(2,2),(1,4),(0,0),(3,1)⟩,⟨(3,1),(0,3),(1,4),(2,0)⟩,⟨(2,4),(3,0),(1,2),(0,1)⟩,⟨(3,3),(1,0),(2,1),(0,2)⟩,⟨(2,1),(0,4),(3,2),(1,0)⟩],⟨(0,0),(3,3),(2,4),(3,1)⟩,[⟨⟨(2,4),(0,0),(3,1),(1,4)⟩,true⟩,⟨⟨(3,1),(2,4),(1,4),(3,3)⟩,false⟩,⟨⟨(0,0),(3,3),(3,1),(3,2)⟩,true⟩,⟨⟨(3,3),(2,4),(1,4),(1,2)⟩,true⟩,⟨⟨(1,4),(3,3),(1,2),(3,1)⟩,false⟩,⟨⟨(3,2),(3,3),(3,1),(0,2)⟩,true⟩,⟨⟨(3,3),(1,2),(3,1),(2,0)⟩,true⟩,⟨⟨(1,2),(3,1),(2,0),(1,4)⟩,false⟩,⟨⟨(3,1),(3,3),(2,0),(0,2)⟩,false⟩,⟨⟨(0,0),(3,3),(3,2),(2,1)⟩,true⟩,⟨⟨(3,3),(3,2),(2,1),(0,2)⟩,false⟩,⟨⟨(3,1),(3,2),(0,2),(1,0)⟩,true⟩,⟨⟨(3,2),(0,2),(1,0),(2,1)⟩,false⟩,⟨⟨(2,4),(0,0),(1,4),(0,1)⟩,true⟩,⟨⟨(1,4),(2,4),(0,1),(1,2)⟩,false⟩,⟨⟨(1,4),(1,2),(0,1),(3,0)⟩,true⟩,⟨⟨(0,1),(1,4),(3,0),(0,0)⟩,false⟩,⟨⟨(0,0),(1,4),(3,0),(2,3)⟩,true⟩,⟨⟨(3,0),(0,0),(2,3),(0,1)⟩,false⟩,⟨⟨(0,0),(3,2),(3,1),(2,2)⟩,true⟩,⟨⟨(3,2),(3,1),(2,2),(1,0)⟩,false⟩,⟨⟨(2,2),(3,2),(1,0),(0,4)⟩,true⟩,⟨⟨(1,0),(2,2),(0,4),(3,1)⟩,false⟩,⟨⟨(0,0),(2,3),(0,1),(3,4)⟩,true⟩,⟨⟨(2,2),(0,0),(3,2),(1,1)⟩,true⟩,⟨⟨(3,2),(2,2),(1,1),(0,4)⟩,false⟩,⟨⟨(2,4),(0,0),(0,1),(1,3)⟩,true⟩,⟨⟨(0,0),(0,1),(1,3),(3,4)⟩,false⟩,⟨⟨(1,2),(1,4),(2,0),(0,3)⟩,true⟩,⟨⟨(1,2),(1,4),(0,3),(3,0)⟩,false⟩]⟩
def sc8 : Scene := ⟨(fun i : Cell => (![![(0,0),(-4,12),(-2,-4),(4,6),(8,-12)],![(2,-10),(8,-18),(-2,6),(-10,18),(12,6)],![(0,2),(-14,-14),(16,-12),(12,16),(-18,8)],![(6,8),(20,0),(-4,-20),(-20,-2),(2,20)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(3,3),(0,0),(3,1),(2,0)⟩,[⟨⟨(0,0),(3,3),(3,1),(0,2)⟩,true⟩,⟨⟨(3,3),(3,1),(0,2),(2,0)⟩,false⟩,⟨⟨(3,3),(0,0),(2,0),(0,1)⟩,true⟩,⟨⟨(0,0),(2,0),(0,1),(3,1)⟩,false⟩,⟨⟨(3,1),(0,0),(0,2),(1,0)⟩,true⟩,⟨⟨(0,0),(0,2),(1,0),(3,3)⟩,false⟩,⟨⟨(0,0),(3,1),(0,1),(1,4)⟩,true⟩,⟨⟨(3,1),(0,1),(1,4),(2,0)⟩,false⟩,⟨⟨(3,3),(0,1),(2,0),(1,2)⟩,true⟩,⟨⟨(0,1),(1,4),(2,0),(0,3)⟩,true⟩,⟨⟨(2,0),(0,1),(0,3),(1,2)⟩,false⟩,⟨⟨(0,0),(3,3),(1,0),(2,1)⟩,true⟩,⟨⟨(3,3),(1,0),(2,1),(0,2)⟩,false⟩,⟨⟨(3,3),(0,0),(0,1),(2,4)⟩,true⟩,⟨⟨(0,1),(3,3),(2,4),(1,2)⟩,false⟩,⟨⟨(3,1),(0,0),(1,0),(0,4)⟩,true⟩,⟨⟨(0,0),(2,1),(1,0),(3,2)⟩,true⟩,⟨⟨(1,0),(0,0),(3,2),(0,4)⟩,false⟩,⟨⟨(0,1),(1,4),(0,3),(3,0)⟩,true⟩,⟨⟨(0,3),(0,1),(3,0),(1,2)⟩,false⟩,⟨⟨(0,0),(1,4),(0,1),(2,3)⟩,true⟩,⟨⟨(1,4),(0,1),(2,3),(3,0)⟩,false⟩,⟨⟨(0,0),(3,2),(0,4),(1,1)⟩,true⟩,⟨⟨(0,4),(0,0),(1,1),(3,1)⟩,false⟩,⟨⟨(2,4),(0,0),(0,1),(1,3)⟩,true⟩,⟨⟨(0,0),(0,1),(1,3),(2,3)⟩,false⟩,⟨⟨(0,0),(1,1),(3,1),(2,2)⟩,true⟩,⟨⟨(1,1),(3,1),(2,2),(0,4)⟩,false⟩,⟨⟨(0,0),(2,3),(1,3),(3,4)⟩,true⟩,⟨⟨(2,3),(1,3),(3,4),(0,1)⟩,false⟩]⟩
def sc9 : Scene := ⟨(fun i : Cell => (![![(0,0),(-6,10),(-2,-2),(2,6),(10,-10)],![(2,-8),(10,-18),(-2,6),(-10,18),(6,6)],![(-2,2),(-14,-14),(18,-8),(14,14),(-18,8)],![(6,8),(20,4),(-2,-20),(-20,-4),(2,20)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[⟨(0,0),(1,4),(2,3),(3,1)⟩,⟨(3,1),(2,0),(1,4),(0,2)⟩,⟨(0,1),(3,0),(2,3),(1,2)⟩,⟨(2,4),(1,2),(3,3),(0,1)⟩],⟨(2,1),(0,0),(3,1),(0,3)⟩,[⟨⟨(2,1),(0,0),(0,3),(3,3)⟩,true⟩,⟨⟨(0,3),(2,1),(3,3),(3,1)⟩,false⟩,⟨⟨(0,0),(3,1),(0,3),(2,3)⟩,true⟩,⟨⟨(0,3),(0,0),(2,3),(3,3)⟩,false⟩,⟨⟨(2,3),(3,1),(0,3),(1,4)⟩,true⟩,⟨⟨(3,1),(0,3),(1,4),(3,3)⟩,false⟩,⟨⟨(2,1),(3,3),(3,1),(0,2)⟩,true⟩,⟨⟨(3,3),(3,1),(0,2),(1,4)⟩,false⟩,⟨⟨(3,3),(0,0),(2,3),(0,1)⟩,true⟩,⟨⟨(2,3),(3,3),(0,1),(0,3)⟩,false⟩,⟨⟨(3,3),(0,1),(0,3),(1,2)⟩,true⟩,⟨⟨(0,1),(0,3),(1,2),(2,3)⟩,false⟩,⟨⟨(3,3),(1,4),(0,2),(2,0)⟩,true⟩,⟨⟨(3,3),(1,4),(2,0),(0,3)⟩,false⟩,⟨⟨(3,3),(0,3),(2,0),(1,2)⟩,false⟩,⟨⟨(2,3),(1,4),(0,3),(3,0)⟩,true⟩,⟨⟨(0,3),(2,3),(3,0),(1,2)⟩,false⟩,⟨⟨(0,0),(2,1),(3,1),(3,2)⟩,true⟩,⟨⟨(3,2),(2,1),(3,1),(1,0)⟩,true⟩,⟨⟨(2,1),(3,1),(1,0),(0,2)⟩,false⟩,⟨⟨(0,0),(3,2),(3,1),(0,4)⟩,true⟩,⟨⟨(3,2),(3,1),(0,4),(1,0)⟩,false⟩,⟨⟨(0,0),(3,2),(0,4),(1,1)⟩,true⟩,⟨⟨(3,1),(0,0),(0,4),(2,2)⟩,true⟩,⟨⟨(0,0),(0,4),(2,2),(1,1)⟩,false⟩,⟨⟨(3,3),(0,0),(0,1),(2,4)⟩,true⟩,⟨⟨(0,0),(2,3),(0,1),(3,4)⟩,true⟩,⟨⟨(0,1),(0,0),(3,4),(2,4)⟩,false⟩,⟨⟨(0,0),(3,4),(2,4),(1,3)⟩,true⟩,⟨⟨(3,4),(2,4),(1,3),(0,1)⟩,false⟩]⟩
def sc10 : Scene := ⟨(fun i : Cell => (![![(0,0),(-7,10),(-1,-2),(1,6),(10,-10)],![(2,-8),(10,-17),(-1,7),(-10,17),(4,6)],![(-3,3),(-13,-15),(18,-8),(13,15),(-18,8)],![(5,9),(20,4),(-2,-20),(-20,-4),(2,20)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(1,2),(0,0),(2,1),(3,1)⟩,[⟨⟨(1,2),(0,0),(3,1),(3,0)⟩,true⟩,⟨⟨(3,1),(1,2),(3,0),(2,1)⟩,false⟩,⟨⟨(3,1),(2,1),(3,0),(1,4)⟩,true⟩,⟨⟨(0,0),(3,1),(3,0),(2,3)⟩,true⟩,⟨⟨(3,0),(0,0),(2,3),(1,2)⟩,false⟩,⟨⟨(3,1),(3,0),(2,3),(1,4)⟩,false⟩,⟨⟨(2,1),(1,2),(3,0),(0,3)⟩,true⟩,⟨⟨(3,0),(2,1),(0,3),(1,4)⟩,false⟩,⟨⟨(2,1),(1,2),(0,3),(2,0)⟩,true⟩,⟨⟨(0,3),(2,1),(2,0),(1,4)⟩,false⟩,⟨⟨(1,4),(2,1),(2,0),(3,1)⟩,false⟩,⟨⟨(0,0),(1,2),(2,1),(3,3)⟩,true⟩,⟨⟨(1,2),(2,1),(3,3),(2,0)⟩,false⟩,⟨⟨(3,1),(2,1),(2,0),(0,2)⟩,true⟩,⟨⟨(2,0),(3,1),(0,2),(1,4)⟩,false⟩,⟨⟨(2,1),(2,0),(0,2),(3,3)⟩,false⟩,⟨⟨(0,0),(2,1),(3,1),(1,0)⟩,true⟩,⟨⟨(2,1),(3,1),(1,0),(0,2)⟩,false⟩,⟨⟨(3,3),(0,0),(1,2),(0,1)⟩,true⟩,⟨⟨(0,0),(1,2),(0,1),(2,3)⟩,false⟩,⟨⟨(3,1),(0,0),(1,0),(0,4)⟩,true⟩,⟨⟨(0,0),(1,0),(0,4),(2,1)⟩,false⟩,⟨⟨(0,0),(2,1),(0,4),(3,2)⟩,true⟩,⟨⟨(2,1),(0,4),(3,2),(1,0)⟩,false⟩,⟨⟨(0,0),(3,2),(0,4),(1,1)⟩,true⟩,⟨⟨(0,4),(0,0),(1,1),(3,1)⟩,false⟩,⟨⟨(0,0),(1,1),(3,1),(2,2)⟩,true⟩,⟨⟨(1,1),(3,1),(2,2),(0,4)⟩,false⟩,⟨⟨(0,0),(2,3),(0,1),(3,4)⟩,true⟩,⟨⟨(3,3),(0,0),(0,1),(2,4)⟩,true⟩,⟨⟨(0,0),(3,4),(0,1),(1,3)⟩,true⟩,⟨⟨(0,1),(0,0),(1,3),(2,4)⟩,false⟩]⟩
def sc11 : Scene := ⟨(fun i : Cell => (![![(0,0),(-8,10),(0,-2),(0,6),(10,-10)],![(2,-8),(10,-16),(0,8),(-10,16),(2,6)],![(-4,4),(-12,-16),(18,-8),(12,16),(-18,8)],![(4,10),(20,4),(-2,-20),(-20,-4),(2,20)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(2,3),(0,0),(0,1),(1,0)⟩,[⟨⟨(0,1),(2,3),(1,0),(1,2)⟩,true⟩,⟨⟨(2,3),(0,0),(1,0),(3,1)⟩,true⟩,⟨⟨(1,0),(2,3),(3,1),(1,2)⟩,false⟩,⟨⟨(0,0),(0,1),(1,0),(3,3)⟩,true⟩,⟨⟨(0,1),(1,0),(3,3),(1,2)⟩,false⟩,⟨⟨(3,3),(1,2),(1,0),(0,2)⟩,true⟩,⟨⟨(1,2),(1,0),(0,2),(3,1)⟩,false⟩,⟨⟨(0,0),(2,3),(0,1),(1,3)⟩,true⟩,⟨⟨(3,3),(0,0),(0,1),(2,4)⟩,true⟩,⟨⟨(0,0),(0,1),(2,4),(1,3)⟩,false⟩,⟨⟨(3,1),(0,0),(1,0),(1,1)⟩,true⟩,⟨⟨(3,1),(1,1),(1,0),(0,4)⟩,true⟩,⟨⟨(3,1),(1,1),(0,4),(0,0)⟩,false⟩,⟨⟨(3,1),(0,0),(0,4),(2,2)⟩,true⟩,⟨⟨(0,0),(0,4),(2,2),(1,1)⟩,false⟩,⟨⟨(0,0),(3,3),(1,0),(2,1)⟩,true⟩,⟨⟨(3,3),(1,0),(2,1),(0,2)⟩,false⟩,⟨⟨(0,0),(2,1),(1,0),(3,2)⟩,true⟩,⟨⟨(1,0),(0,0),(3,2),(1,1)⟩,false⟩,⟨⟨(1,0),(1,1),(3,2),(0,4)⟩,false⟩,⟨⟨(1,2),(3,1),(0,2),(1,4)⟩,true⟩,⟨⟨(1,2),(3,1),(1,4),(2,3)⟩,false⟩,⟨⟨(0,0),(2,3),(1,3),(3,4)⟩,true⟩,⟨⟨(2,3),(1,3),(3,4),(0,1)⟩,false⟩,⟨⟨(3,3),(1,2),(0,2),(2,0)⟩,true⟩,⟨⟨(1,2),(0,2),(2,0),(1,4)⟩,false⟩,⟨⟨(1,2),(1,4),(2,0),(0,3)⟩,true⟩,⟨⟨(1,2),(2,3),(1,4),(3,0)⟩,true⟩,⟨⟨(1,4),(1,2),(3,0),(0,3)⟩,false⟩]⟩
def sc12 : Scene := ⟨(fun i : Cell => (![![(0,0),(-10,10),(0,0),(-2,8),(10,-8)],![(4,-8),(12,-16),(0,12),(-12,16),(-2,6)],![(-6,6),(-12,-16),(18,-6),(12,16),(-18,6)],![(2,10),(20,6),(0,-20),(-20,-6),(0,20)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[⟨(2,0),(0,2),(3,3),(1,4)⟩,⟨(3,1),(1,4),(2,3),(0,2)⟩,⟨(2,3),(0,1),(3,4),(1,2)⟩,⟨(3,3),(1,2),(0,1),(2,0)⟩],⟨(2,1),(0,0),(3,1),(0,1)⟩,[⟨⟨(2,1),(0,0),(0,1),(3,3)⟩,true⟩,⟨⟨(3,1),(2,1),(0,1),(0,2)⟩,true⟩,⟨⟨(2,1),(0,1),(0,2),(3,3)⟩,false⟩,⟨⟨(0,0),(3,1),(0,1),(2,3)⟩,true⟩,⟨⟨(3,1),(0,1),(2,3),(0,2)⟩,false⟩,⟨⟨(0,1),(2,3),(0,2),(1,4)⟩,true⟩,⟨⟨(0,2),(0,1),(1,4),(3,3)⟩,false⟩,⟨⟨(2,3),(1,4),(0,1),(1,2)⟩,true⟩,⟨⟨(1,4),(0,1),(1,2),(3,3)⟩,false⟩,⟨⟨(0,0),(2,1),(3,1),(1,0)⟩,true⟩,⟨⟨(2,1),(3,1),(1,0),(0,2)⟩,false⟩,⟨⟨(0,0),(2,1),(1,0),(3,2)⟩,true⟩,⟨⟨(1,0),(0,0),(3,2),(3,1)⟩,false⟩,⟨⟨(0,0),(3,2),(3,1),(0,4)⟩,true⟩,⟨⟨(3,2),(3,1),(0,4),(1,0)⟩,false⟩,⟨⟨(0,0),(3,2),(0,4),(1,1)⟩,true⟩,⟨⟨(0,4),(0,0),(1,1),(3,1)⟩,false⟩,⟨⟨(3,3),(1,2),(1,4),(2,0)⟩,true⟩,⟨⟨(3,3),(1,2),(2,0),(0,1)⟩,false⟩,⟨⟨(0,0),(1,1),(3,1),(2,2)⟩,true⟩,⟨⟨(1,1),(3,1),(2,2),(0,4)⟩,false⟩,⟨⟨(0,0),(2,3),(0,1),(3,4)⟩,true⟩,⟨⟨(2,3),(0,1),(3,4),(1,2)⟩,false⟩,⟨⟨(3,3),(0,0),(0,1),(2,4)⟩,true⟩,⟨⟨(0,0),(3,4),(0,1),(1,3)⟩,true⟩,⟨⟨(0,1),(0,0),(1,3),(2,4)⟩,false⟩,⟨⟨(1,2),(2,3),(1,4),(3,0)⟩,true⟩,⟨⟨(1,2),(1,4),(2,0),(0,3)⟩,true⟩,⟨⟨(1,2),(1,4),(0,3),(3,0)⟩,false⟩]⟩
def sc13 : Scene := ⟨(fun i : Cell => (![![(0,0),(-10,8),(0,0),(-2,10),(12,-8)],![(6,-6),(12,-16),(2,16),(-14,14),(-4,4)],![(-6,8),(-10,-16),(18,-6),(12,16),(-20,4)],![(2,10),(20,6),(0,-20),(-18,-8),(-4,20)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(2,1),(0,0),(3,1),(0,1)⟩,[⟨⟨(0,0),(3,1),(0,1),(2,3)⟩,true⟩,⟨⟨(3,1),(0,1),(2,3),(2,1)⟩,false⟩,⟨⟨(2,3),(2,1),(0,1),(2,0)⟩,true⟩,⟨⟨(0,0),(2,3),(0,1),(3,4)⟩,true⟩,⟨⟨(2,3),(0,1),(3,4),(2,0)⟩,false⟩,⟨⟨(3,4),(2,3),(2,0),(1,2)⟩,true⟩,⟨⟨(2,0),(3,4),(1,2),(0,1)⟩,false⟩,⟨⟨(2,3),(2,1),(2,0),(1,4)⟩,true⟩,⟨⟨(2,3),(2,1),(1,4),(3,1)⟩,false⟩,⟨⟨(2,0),(2,3),(1,4),(1,2)⟩,false⟩,⟨⟨(2,1),(0,0),(0,1),(3,3)⟩,true⟩,⟨⟨(0,1),(2,1),(3,3),(2,0)⟩,false⟩,⟨⟨(2,0),(2,1),(3,3),(1,4)⟩,false⟩,⟨⟨(3,1),(2,1),(1,4),(0,2)⟩,true⟩,⟨⟨(2,1),(1,4),(0,2),(3,3)⟩,false⟩,⟨⟨(1,4),(3,1),(0,2),(2,3)⟩,false⟩,⟨⟨(0,0),(2,1),(3,1),(1,0)⟩,true⟩,⟨⟨(2,1),(3,1),(1,0),(0,2)⟩,false⟩,⟨⟨(0,0),(2,1),(1,0),(3,2)⟩,true⟩,⟨⟨(3,1),(0,0),(1,0),(0,4)⟩,true⟩,⟨⟨(0,0),(1,0),(0,4),(3,2)⟩,false⟩,⟨⟨(0,0),(3,4),(0,1),(1,3)⟩,true⟩,⟨⟨(0,1),(0,0),(1,3),(3,3)⟩,false⟩,⟨⟨(1,2),(1,4),(2,0),(0,3)⟩,true⟩,⟨⟨(1,2),(1,4),(0,3),(2,3)⟩,false⟩,⟨⟨(0,0),(3,2),(0,4),(1,1)⟩,true⟩,⟨⟨(3,1),(0,0),(0,4),(2,2)⟩,true⟩,⟨⟨(0,0),(0,4),(2,2),(1,1)⟩,false⟩,⟨⟨(3,3),(0,0),(1,3),(2,4)⟩,true⟩,⟨⟨(1,3),(3,3),(2,4),(0,1)⟩,false⟩,⟨⟨(2,3),(1,4),(0,3),(3,0)⟩,true⟩,⟨⟨(0,3),(2,3),(3,0),(1,2)⟩,false⟩]⟩
def sc14 : Scene := ⟨(fun i : Cell => (![![(0,0),(-12,6),(2,0),(-2,10),(12,-8)],![(6,-4),(12,-16),(4,20),(-16,12),(-6,2)],![(-4,12),(-8,-18),(20,-6),(14,14),(-20,0)],![(2,10),(20,6),(2,-20),(-18,-10),(-8,18)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[⟨(3,3),(0,2),(2,1),(1,4)⟩,⟨(3,1),(0,2),(2,3),(1,0)⟩,⟨(2,3),(1,4),(3,0),(0,2)⟩,⟨(3,4),(2,3),(0,0),(1,2)⟩,⟨(3,3),(2,0),(1,4),(0,1)⟩,⟨(1,2),(0,1),(3,4),(2,0)⟩],⟨(0,0),(2,3),(2,1),(0,1)⟩,[⟨⟨(2,3),(2,1),(0,1),(1,4)⟩,true⟩,⟨⟨(2,3),(2,1),(1,4),(0,2)⟩,true⟩,⟨⟨(2,3),(1,4),(0,1),(3,0)⟩,true⟩,⟨⟨(2,3),(1,4),(3,0),(0,2)⟩,false⟩,⟨⟨(0,0),(2,3),(0,1),(1,2)⟩,true⟩,⟨⟨(2,3),(0,1),(1,2),(3,0)⟩,false⟩,⟨⟨(3,0),(0,1),(1,2),(1,4)⟩,false⟩,⟨⟨(2,3),(0,0),(2,1),(0,4)⟩,true⟩,⟨⟨(2,1),(2,3),(0,4),(0,2)⟩,false⟩,⟨⟨(2,1),(0,2),(0,4),(1,0)⟩,true⟩,⟨⟨(0,2),(0,4),(1,0),(2,3)⟩,false⟩,⟨⟨(0,0),(1,2),(0,1),(3,4)⟩,true⟩,⟨⟨(0,0),(2,1),(0,4),(3,2)⟩,true⟩,⟨⟨(2,1),(0,4),(3,2),(1,0)⟩,false⟩,⟨⟨(1,2),(1,4),(0,1),(2,0)⟩,true⟩,⟨⟨(0,1),(1,2),(2,0),(3,4)⟩,false⟩,⟨⟨(2,3),(0,0),(0,4),(3,1)⟩,true⟩,⟨⟨(0,4),(2,3),(3,1),(1,0)⟩,false⟩,⟨⟨(3,1),(0,0),(0,4),(2,2)⟩,true⟩,⟨⟨(0,0),(0,4),(2,2),(3,2)⟩,false⟩,⟨⟨(2,1),(0,0),(0,1),(3,3)⟩,true⟩,⟨⟨(0,1),(2,1),(3,3),(1,4)⟩,false⟩,⟨⟨(1,2),(1,4),(2,0),(0,3)⟩,true⟩,⟨⟨(1,2),(1,4),(0,3),(3,0)⟩,false⟩,⟨⟨(3,3),(0,0),(0,1),(2,4)⟩,true⟩,⟨⟨(0,0),(3,4),(0,1),(1,3)⟩,true⟩,⟨⟨(0,1),(0,0),(1,3),(2,4)⟩,false⟩,⟨⟨(2,2),(0,0),(3,2),(1,1)⟩,true⟩,⟨⟨(3,2),(2,2),(1,1),(0,4)⟩,false⟩]⟩
def sc15 : Scene := ⟨(fun i : Cell => (![![(0,0),(-14,4),(2,-4),(-2,8),(12,-6)],![(6,-8),(14,-14),(6,18),(-14,14),(-10,-6)],![(-8,8),(-6,-18),(20,-4),(10,8),(-20,4)],![(2,4),(18,8),(6,-20),(-18,-8),(-6,20)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(0,0),(2,3),(2,1),(1,4)⟩,[⟨⟨(2,3),(2,1),(1,4),(0,2)⟩,true⟩,⟨⟨(2,3),(0,0),(2,1),(0,4)⟩,true⟩,⟨⟨(2,1),(2,3),(0,4),(1,0)⟩,true⟩,⟨⟨(2,1),(2,3),(1,0),(0,2)⟩,false⟩,⟨⟨(2,3),(0,0),(0,4),(3,1)⟩,true⟩,⟨⟨(0,4),(2,3),(3,1),(1,0)⟩,false⟩,⟨⟨(0,0),(2,3),(1,4),(1,2)⟩,true⟩,⟨⟨(1,2),(2,3),(1,4),(3,0)⟩,true⟩,⟨⟨(2,3),(1,4),(3,0),(0,2)⟩,false⟩,⟨⟨(0,0),(1,2),(1,4),(0,1)⟩,true⟩,⟨⟨(1,4),(0,0),(0,1),(2,1)⟩,false⟩,⟨⟨(0,0),(2,1),(0,4),(3,2)⟩,true⟩,⟨⟨(2,1),(0,4),(3,2),(1,0)⟩,false⟩,⟨⟨(2,1),(0,0),(0,1),(3,3)⟩,true⟩,⟨⟨(0,1),(2,1),(3,3),(1,4)⟩,false⟩,⟨⟨(0,0),(3,2),(0,4),(1,1)⟩,true⟩,⟨⟨(0,4),(0,0),(1,1),(3,1)⟩,false⟩,⟨⟨(0,0),(1,1),(3,1),(2,2)⟩,true⟩,⟨⟨(1,1),(3,1),(2,2),(0,4)⟩,false⟩,⟨⟨(0,0),(1,2),(0,1),(3,4)⟩,true⟩,⟨⟨(3,3),(0,0),(0,1),(2,4)⟩,true⟩,⟨⟨(1,2),(1,4),(0,1),(2,0)⟩,true⟩,⟨⟨(0,1),(1,2),(2,0),(3,4)⟩,false⟩,⟨⟨(0,0),(3,4),(0,1),(1,3)⟩,true⟩,⟨⟨(0,1),(0,0),(1,3),(2,4)⟩,false⟩,⟨⟨(1,2),(1,4),(2,0),(0,3)⟩,true⟩,⟨⟨(1,2),(1,4),(0,3),(3,0)⟩,false⟩]⟩
def sc16 : Scene := ⟨(fun i : Cell => (![![(0,0),(-14,2),(2,-8),(-4,4),(12,-4)],![(6,-10),(16,-10),(8,18),(-14,16),(-14,-16)],![(-10,6),(-2,-20),(20,0),(8,0),(-20,6)],![(0,-4),(16,10),(8,-18),(-20,-6),(-2,20)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[⟨(3,3),(2,1),(0,0),(1,4)⟩,⟨(3,1),(1,0),(2,3),(0,4)⟩,⟨(1,4),(0,2),(2,1),(3,0)⟩,⟨(0,0),(2,3),(1,2),(3,1)⟩,⟨(1,2),(2,0),(3,4),(0,3)⟩,⟨(3,4),(0,1),(1,3),(2,0)⟩],⟨(2,2),(0,0),(1,2),(1,4)⟩,[⟨⟨(1,2),(2,2),(1,4),(3,0)⟩,true⟩,⟨⟨(0,0),(1,2),(1,4),(3,4)⟩,true⟩,⟨⟨(1,2),(1,4),(3,4),(3,0)⟩,false⟩,⟨⟨(1,4),(3,4),(3,0),(0,3)⟩,true⟩,⟨⟨(3,4),(3,0),(0,3),(1,2)⟩,false⟩,⟨⟨(0,0),(3,4),(1,4),(2,0)⟩,true⟩,⟨⟨(3,4),(1,4),(2,0),(0,3)⟩,false⟩,⟨⟨(2,2),(0,0),(1,4),(3,2)⟩,true⟩,⟨⟨(1,4),(2,2),(3,2),(3,0)⟩,false⟩,⟨⟨(1,2),(2,2),(3,0),(2,3)⟩,true⟩,⟨⟨(2,2),(3,0),(2,3),(3,2)⟩,false⟩,⟨⟨(1,4),(0,0),(2,0),(3,3)⟩,true⟩,⟨⟨(0,0),(2,0),(3,3),(3,4)⟩,false⟩,⟨⟨(3,2),(0,0),(1,4),(2,1)⟩,true⟩,⟨⟨(1,4),(3,2),(2,1),(3,0)⟩,false⟩,⟨⟨(3,2),(2,1),(3,0),(0,2)⟩,true⟩,⟨⟨(3,0),(3,2),(0,2),(2,3)⟩,false⟩,⟨⟨(2,3),(3,2),(0,2),(1,0)⟩,true⟩,⟨⟨(3,2),(0,2),(1,0),(2,1)⟩,false⟩,⟨⟨(3,3),(0,0),(3,4),(1,3)⟩,true⟩,⟨⟨(3,4),(3,3),(1,3),(2,0)⟩,false⟩,⟨⟨(2,3),(2,2),(3,2),(0,4)⟩,true⟩,⟨⟨(3,2),(2,3),(0,4),(1,0)⟩,false⟩,⟨⟨(2,2),(0,0),(3,2),(1,1)⟩,true⟩,⟨⟨(3,2),(2,2),(1,1),(0,4)⟩,false⟩,⟨⟨(3,3),(1,3),(2,0),(0,1)⟩,true⟩,⟨⟨(2,0),(3,3),(0,1),(1,4)⟩,false⟩,⟨⟨(0,0),(2,2),(1,2),(3,1)⟩,true⟩,⟨⟨(2,2),(1,2),(3,1),(2,3)⟩,false⟩,⟨⟨(2,2),(2,3),(3,1),(0,4)⟩,false⟩,⟨⟨(3,3),(0,0),(1,3),(2,4)⟩,true⟩,⟨⟨(1,3),(3,3),(2,4),(0,1)⟩,false⟩]⟩
def sc17 : Scene := ⟨(fun i : Cell => (![![(0,0),(-14,-2),(4,-6),(-2,4),(12,-2)],![(4,-10),(16,-12),(8,18),(-14,14),(-10,-16)],![(-10,4),(0,-14),(20,0),(6,0),(-20,4)],![(2,0),(16,12),(8,-18),(-18,-8),(-4,20)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(0,0),(1,2),(2,1),(0,3)⟩,[⟨⟨(1,2),(0,0),(2,1),(2,3)⟩,true⟩,⟨⟨(2,3),(0,0),(2,1),(3,2)⟩,true⟩,⟨⟨(2,3),(3,2),(2,1),(1,0)⟩,true⟩,⟨⟨(2,1),(2,3),(1,0),(1,2)⟩,false⟩,⟨⟨(2,1),(1,2),(1,0),(0,2)⟩,true⟩,⟨⟨(1,2),(1,0),(0,2),(2,3)⟩,false⟩,⟨⟨(2,3),(0,0),(3,2),(0,4)⟩,true⟩,⟨⟨(3,2),(2,3),(0,4),(1,0)⟩,false⟩,⟨⟨(2,3),(0,0),(0,4),(1,2)⟩,false⟩,⟨⟨(1,2),(2,1),(0,3),(3,0)⟩,true⟩,⟨⟨(1,2),(2,1),(3,0),(0,2)⟩,false⟩,⟨⟨(1,2),(0,2),(3,0),(2,3)⟩,false⟩,⟨⟨(2,1),(0,0),(0,3),(1,4)⟩,true⟩,⟨⟨(0,3),(2,1),(1,4),(3,0)⟩,false⟩,⟨⟨(1,4),(0,0),(0,3),(2,0)⟩,true⟩,⟨⟨(0,0),(0,3),(2,0),(1,2)⟩,false⟩,⟨⟨(0,0),(1,2),(2,0),(3,4)⟩,true⟩,⟨⟨(1,2),(2,0),(3,4),(0,3)⟩,false⟩,⟨⟨(0,0),(3,4),(2,0),(1,3)⟩,true⟩,⟨⟨(1,2),(0,0),(0,4),(3,1)⟩,true⟩,⟨⟨(0,4),(1,2),(3,1),(2,3)⟩,false⟩,⟨⟨(1,4),(0,0),(2,0),(0,1)⟩,true⟩,⟨⟨(0,0),(2,0),(0,1),(1,3)⟩,false⟩,⟨⟨(3,1),(0,0),(0,4),(2,2)⟩,true⟩,⟨⟨(0,0),(0,4),(2,2),(3,2)⟩,false⟩,⟨⟨(0,0),(1,3),(0,1),(2,4)⟩,true⟩,⟨⟨(1,4),(0,0),(0,1),(3,3)⟩,true⟩,⟨⟨(0,0),(0,1),(3,3),(2,4)⟩,false⟩,⟨⟨(2,2),(0,0),(3,2),(1,1)⟩,true⟩,⟨⟨(3,2),(2,2),(1,1),(0,4)⟩,false⟩]⟩
def sc18 : Scene := ⟨(fun i : Cell => (![![(0,0),(-14,-4),(4,-4),(-2,2),(12,0)],![(4,-8),(16,-12),(6,18),(-16,12),(-6,-18)],![(-8,2),(2,-8),(20,0),(6,-2),(-20,0)],![(4,2),(16,12),(6,-20),(-16,-12),(-6,20)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[⟨(0,0),(2,1),(3,2),(1,4)⟩,⟨(1,0),(0,4),(2,3),(3,2)⟩,⟨(1,4),(3,0),(2,1),(0,3)⟩,⟨(2,3),(3,1),(1,2),(0,4)⟩],⟨(0,0),(1,2),(2,1),(0,3)⟩,[⟨⟨(1,2),(0,0),(2,1),(0,2)⟩,true⟩,⟨⟨(2,1),(1,2),(0,2),(0,3)⟩,false⟩,⟨⟨(1,2),(0,0),(0,2),(0,4)⟩,true⟩,⟨⟨(0,0),(2,1),(0,2),(3,2)⟩,true⟩,⟨⟨(0,2),(0,0),(3,2),(0,4)⟩,false⟩,⟨⟨(0,2),(1,2),(0,4),(2,3)⟩,true⟩,⟨⟨(0,4),(0,2),(2,3),(3,2)⟩,false⟩,⟨⟨(1,2),(0,2),(0,3),(3,0)⟩,true⟩,⟨⟨(0,2),(0,3),(3,0),(2,1)⟩,false⟩,⟨⟨(1,2),(0,2),(3,0),(2,3)⟩,false⟩,⟨⟨(2,1),(0,0),(0,3),(1,4)⟩,true⟩,⟨⟨(2,1),(0,0),(1,4),(3,2)⟩,false⟩,⟨⟨(0,0),(1,2),(0,3),(3,4)⟩,true⟩,⟨⟨(1,4),(0,0),(0,3),(2,0)⟩,true⟩,⟨⟨(0,0),(0,3),(2,0),(3,4)⟩,false⟩,⟨⟨(3,2),(2,1),(0,2),(1,0)⟩,true⟩,⟨⟨(0,2),(3,2),(1,0),(2,3)⟩,false⟩,⟨⟨(1,4),(0,0),(2,0),(0,1)⟩,true⟩,⟨⟨(0,0),(3,4),(2,0),(1,3)⟩,true⟩,⟨⟨(2,0),(0,0),(1,3),(0,1)⟩,false⟩,⟨⟨(1,4),(0,0),(0,1),(3,3)⟩,true⟩,⟨⟨(0,0),(1,3),(0,1),(2,4)⟩,true⟩,⟨⟨(0,1),(0,0),(2,4),(3,3)⟩,false⟩,⟨⟨(1,2),(0,0),(0,4),(3,1)⟩,true⟩,⟨⟨(0,0),(3,2),(0,4),(1,1)⟩,true⟩,⟨⟨(0,4),(0,0),(1,1),(3,1)⟩,false⟩,⟨⟨(0,0),(1,1),(3,1),(2,2)⟩,true⟩,⟨⟨(1,1),(3,1),(2,2),(0,4)⟩,false⟩]⟩
def sc19 : Scene := ⟨(fun i : Cell => (![![(0,0),(-14,-4),(6,-4),(-2,2),(12,2)],![(6,-8),(16,-12),(6,20),(-16,12),(-6,-20)],![(-8,2),(4,-4),(20,0),(8,-4),(-20,0)],![(6,2),(16,12),(6,-18),(-16,-12),(-6,18)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(3,4),(0,0),(1,4),(1,0)⟩,[⟨⟨(3,4),(0,0),(1,0),(0,2)⟩,true⟩,⟨⟨(1,4),(3,4),(1,0),(2,1)⟩,true⟩,⟨⟨(3,4),(1,0),(2,1),(0,2)⟩,false⟩,⟨⟨(3,4),(0,0),(0,2),(2,3)⟩,true⟩,⟨⟨(0,0),(0,2),(2,3),(1,0)⟩,false⟩,⟨⟨(3,4),(2,1),(1,4),(0,3)⟩,true⟩,⟨⟨(3,4),(2,1),(0,3),(0,2)⟩,false⟩,⟨⟨(3,4),(0,2),(0,3),(2,3)⟩,false⟩,⟨⟨(0,0),(1,4),(1,0),(3,2)⟩,true⟩,⟨⟨(1,0),(0,0),(3,2),(2,3)⟩,false⟩,⟨⟨(1,4),(1,0),(3,2),(2,1)⟩,false⟩,⟨⟨(3,4),(0,0),(2,3),(1,2)⟩,true⟩,⟨⟨(2,3),(3,4),(1,2),(0,3)⟩,false⟩,⟨⟨(1,2),(2,3),(0,3),(3,0)⟩,true⟩,⟨⟨(2,3),(0,3),(3,0),(0,2)⟩,false⟩,⟨⟨(0,2),(0,3),(3,0),(2,1)⟩,false⟩,⟨⟨(0,0),(3,4),(1,4),(2,0)⟩,true⟩,⟨⟨(3,4),(1,4),(2,0),(0,3)⟩,false⟩,⟨⟨(0,0),(2,3),(1,2),(0,4)⟩,true⟩,⟨⟨(0,0),(2,3),(0,4),(3,2)⟩,false⟩,⟨⟨(0,0),(3,4),(2,0),(1,3)⟩,true⟩,⟨⟨(2,0),(0,0),(1,3),(1,4)⟩,false⟩,⟨⟨(1,2),(0,0),(0,4),(3,1)⟩,true⟩,⟨⟨(0,0),(0,4),(3,1),(3,2)⟩,false⟩,⟨⟨(0,0),(1,3),(1,4),(2,4)⟩,true⟩,⟨⟨(2,4),(1,3),(1,4),(0,1)⟩,true⟩,⟨⟨(1,3),(1,4),(0,1),(2,0)⟩,false⟩,⟨⟨(0,0),(3,2),(3,1),(1,1)⟩,true⟩,⟨⟨(3,2),(3,1),(1,1),(0,4)⟩,false⟩,⟨⟨(0,0),(2,4),(1,4),(3,3)⟩,true⟩,⟨⟨(2,4),(1,4),(3,3),(0,1)⟩,false⟩,⟨⟨(0,0),(1,1),(3,1),(2,2)⟩,true⟩,⟨⟨(1,1),(3,1),(2,2),(0,4)⟩,false⟩]⟩
def sc20 : Scene := ⟨(fun i : Cell => (![![(0,0),(-14,-4),(7,-3),(-1,1),(12,3)],![(7,-7),(17,-11),(5,20),(-17,11),(-5,-20)],![(-8,1),(5,-2),(20,1),(9,-5),(-20,-1)],![(7,2),(16,13),(7,-18),(-16,-13),(-7,18)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[⟨(3,2),(0,4),(1,1),(2,3)⟩,⟨(3,0),(0,3),(1,2),(2,1)⟩,⟨(2,1),(1,4),(3,2),(0,3)⟩,⟨(2,3),(1,2),(3,0),(0,4)⟩],⟨(0,0),(2,2),(3,2),(0,3)⟩,[⟨⟨(2,2),(3,2),(0,3),(2,1)⟩,true⟩,⟨⟨(2,2),(3,2),(2,1),(1,0)⟩,true⟩,⟨⟨(0,0),(2,2),(0,3),(3,0)⟩,true⟩,⟨⟨(2,2),(0,3),(3,0),(2,1)⟩,false⟩,⟨⟨(2,1),(2,2),(1,0),(0,2)⟩,true⟩,⟨⟨(2,1),(2,2),(0,2),(3,0)⟩,false⟩,⟨⟨(2,2),(1,0),(0,2),(2,3)⟩,true⟩,⟨⟨(2,2),(1,0),(2,3),(3,2)⟩,false⟩,⟨⟨(0,2),(2,2),(2,3),(3,0)⟩,false⟩,⟨⟨(2,2),(0,0),(3,2),(1,1)⟩,true⟩,⟨⟨(3,2),(2,2),(1,1),(2,3)⟩,false⟩,⟨⟨(2,3),(2,2),(1,1),(3,0)⟩,false⟩,⟨⟨(0,0),(3,0),(0,3),(1,2)⟩,true⟩,⟨⟨(0,0),(3,0),(1,2),(2,2)⟩,false⟩,⟨⟨(2,2),(3,0),(1,2),(1,1)⟩,false⟩,⟨⟨(3,0),(0,3),(1,2),(2,1)⟩,false⟩,⟨⟨(2,2),(1,1),(1,2),(0,4)⟩,true⟩,⟨⟨(1,1),(1,2),(0,4),(3,0)⟩,false⟩,⟨⟨(1,1),(3,0),(0,4),(2,3)⟩,false⟩,⟨⟨(3,2),(0,0),(0,3),(1,4)⟩,true⟩,⟨⟨(1,4),(0,0),(0,3),(1,3)⟩,true⟩,⟨⟨(0,0),(1,2),(0,3),(3,4)⟩,true⟩,⟨⟨(0,3),(0,0),(3,4),(1,3)⟩,false⟩,⟨⟨(0,0),(2,2),(1,2),(3,1)⟩,true⟩,⟨⟨(2,2),(1,2),(3,1),(0,4)⟩,false⟩,⟨⟨(1,4),(1,3),(0,3),(2,0)⟩,true⟩,⟨⟨(1,3),(0,3),(2,0),(3,4)⟩,false⟩,⟨⟨(0,0),(1,3),(1,4),(0,1)⟩,true⟩,⟨⟨(1,3),(1,4),(0,1),(2,0)⟩,false⟩,⟨⟨(1,4),(0,0),(0,1),(3,3)⟩,true⟩,⟨⟨(0,0),(1,3),(0,1),(2,4)⟩,true⟩,⟨⟨(0,1),(0,0),(2,4),(3,3)⟩,false⟩]⟩
def sc21 : Scene := ⟨(fun i : Cell => (![![(0,0),(-14,-4),(8,-2),(0,0),(12,4)],![(8,-6),(18,-10),(4,20),(-18,10),(-4,-20)],![(-8,0),(6,0),(20,2),(10,-6),(-20,-2)],![(8,2),(16,14),(8,-18),(-16,-14),(-8,18)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(1,1),(0,0),(3,4),(1,4)⟩,[⟨⟨(3,4),(1,1),(1,4),(0,3)⟩,true⟩,⟨⟨(1,1),(0,0),(1,4),(3,2)⟩,true⟩,⟨⟨(1,4),(1,1),(3,2),(0,3)⟩,false⟩,⟨⟨(0,0),(1,1),(3,4),(1,2)⟩,true⟩,⟨⟨(1,1),(3,4),(1,2),(0,3)⟩,false⟩,⟨⟨(1,1),(0,3),(1,2),(3,2)⟩,false⟩,⟨⟨(0,0),(1,1),(1,2),(0,4)⟩,true⟩,⟨⟨(1,1),(3,2),(1,2),(2,3)⟩,true⟩,⟨⟨(1,2),(1,1),(2,3),(0,4)⟩,false⟩,⟨⟨(0,0),(3,4),(1,4),(2,0)⟩,true⟩,⟨⟨(3,4),(1,4),(2,0),(0,3)⟩,false⟩,⟨⟨(1,4),(0,0),(2,0),(0,1)⟩,true⟩,⟨⟨(0,0),(2,0),(0,1),(3,4)⟩,false⟩,⟨⟨(0,0),(1,1),(0,4),(2,2)⟩,true⟩,⟨⟨(0,0),(3,4),(0,1),(1,3)⟩,true⟩,⟨⟨(3,4),(0,1),(1,3),(2,0)⟩,false⟩,⟨⟨(1,2),(0,0),(0,4),(3,1)⟩,true⟩,⟨⟨(0,0),(0,4),(3,1),(2,2)⟩,false⟩,⟨⟨(1,2),(3,2),(0,3),(2,1)⟩,true⟩,⟨⟨(1,2),(3,2),(2,1),(2,3)⟩,false⟩,⟨⟨(1,2),(2,3),(2,1),(3,0)⟩,true⟩,⟨⟨(1,2),(2,3),(3,0),(0,4)⟩,false⟩,⟨⟨(2,3),(2,1),(3,0),(0,2)⟩,true⟩,⟨⟨(2,3),(3,2),(2,1),(1,0)⟩,true⟩,⟨⟨(2,1),(2,3),(1,0),(0,2)⟩,false⟩,⟨⟨(0,0),(1,3),(0,1),(2,4)⟩,true⟩,⟨⟨(1,4),(0,0),(0,1),(3,3)⟩,true⟩,⟨⟨(0,0),(0,1),(3,3),(2,4)⟩,false⟩]⟩
def sc22 : Scene := ⟨(fun i : Cell => (![![(0,0),(-14,-6),(8,-4),(0,0),(12,6)],![(8,-6),(18,-6),(2,20),(-18,10),(-4,-20)],![(-8,-2),(4,2),(18,6),(12,-10),(-20,-2)],![(10,0),(12,16),(6,-18),(-14,-14),(-10,18)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(3,4),(0,0),(1,4),(3,0)⟩,[⟨⟨(1,4),(3,4),(3,0),(2,1)⟩,true⟩,⟨⟨(0,0),(1,4),(3,0),(0,2)⟩,true⟩,⟨⟨(1,4),(3,0),(0,2),(2,1)⟩,false⟩,⟨⟨(0,0),(1,4),(0,2),(2,3)⟩,true⟩,⟨⟨(0,2),(0,0),(2,3),(3,0)⟩,false⟩,⟨⟨(2,3),(1,4),(0,2),(1,0)⟩,true⟩,⟨⟨(1,4),(0,2),(1,0),(2,1)⟩,false⟩,⟨⟨(2,3),(0,0),(1,4),(3,2)⟩,true⟩,⟨⟨(1,4),(2,3),(3,2),(1,0)⟩,false⟩,⟨⟨(1,4),(1,0),(3,2),(2,1)⟩,false⟩,⟨⟨(3,4),(0,0),(3,0),(1,2)⟩,true⟩,⟨⟨(3,0),(3,4),(1,2),(2,1)⟩,false⟩,⟨⟨(3,4),(2,1),(1,4),(0,3)⟩,true⟩,⟨⟨(3,4),(2,1),(0,3),(1,2)⟩,false⟩,⟨⟨(2,1),(1,4),(0,3),(3,2)⟩,false⟩,⟨⟨(1,2),(0,0),(3,0),(0,4)⟩,true⟩,⟨⟨(0,0),(3,0),(0,4),(2,3)⟩,false⟩,⟨⟨(0,0),(3,4),(1,4),(0,1)⟩,true⟩,⟨⟨(3,4),(1,4),(0,1),(2,0)⟩,true⟩,⟨⟨(3,4),(1,4),(2,0),(0,3)⟩,false⟩,⟨⟨(0,0),(3,4),(0,1),(1,3)⟩,true⟩,⟨⟨(3,4),(0,1),(1,3),(2,0)⟩,false⟩,⟨⟨(0,0),(2,3),(0,4),(1,1)⟩,true⟩,⟨⟨(0,0),(2,3),(1,1),(3,2)⟩,false⟩,⟨⟨(0,0),(1,1),(0,4),(2,2)⟩,true⟩,⟨⟨(0,4),(0,0),(2,2),(1,2)⟩,false⟩,⟨⟨(0,0),(1,3),(0,1),(2,4)⟩,true⟩,⟨⟨(0,1),(0,0),(2,4),(1,4)⟩,false⟩,⟨⟨(0,0),(2,2),(1,2),(3,1)⟩,true⟩,⟨⟨(2,2),(1,2),(3,1),(0,4)⟩,false⟩,⟨⟨(0,0),(2,4),(1,4),(3,3)⟩,true⟩,⟨⟨(2,4),(1,4),(3,3),(0,1)⟩,false⟩]⟩
def sc23 : Scene := ⟨(fun i : Cell => (![![(0,0),(-14,-6),(10,-4),(0,-2),(10,8)],![(6,-6),(20,-2),(0,20),(-18,8),(-6,-20)],![(-8,-4),(4,4),(18,8),(16,-12),(-20,-4)],![(12,-2),(10,18),(6,-20),(-14,-14),(-12,16)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[⟨(1,1),(3,2),(0,0),(2,3)⟩,⟨(1,2),(0,3),(3,4),(2,1)⟩,⟨(3,2),(2,1),(1,0),(0,3)⟩,⟨(1,4),(0,3),(3,2),(2,0)⟩,⟨(2,3),(0,4),(1,1),(3,0)⟩,⟨(1,2),(3,0),(2,1),(0,4)⟩],⟨(0,0),(3,4),(2,3),(3,2)⟩,[⟨⟨(3,4),(0,0),(2,3),(0,4)⟩,true⟩,⟨⟨(3,4),(2,3),(3,2),(1,0)⟩,true⟩,⟨⟨(2,3),(3,4),(0,4),(0,2)⟩,true⟩,⟨⟨(2,3),(3,4),(0,2),(1,0)⟩,false⟩,⟨⟨(0,2),(3,4),(0,4),(2,1)⟩,true⟩,⟨⟨(0,2),(3,4),(2,1),(1,0)⟩,false⟩,⟨⟨(1,0),(3,4),(2,1),(3,2)⟩,false⟩,⟨⟨(0,0),(2,3),(0,4),(1,1)⟩,true⟩,⟨⟨(2,3),(0,2),(0,4),(3,0)⟩,true⟩,⟨⟨(0,4),(2,3),(3,0),(1,1)⟩,false⟩,⟨⟨(0,2),(0,4),(3,0),(2,1)⟩,false⟩,⟨⟨(0,0),(3,4),(3,2),(0,1)⟩,true⟩,⟨⟨(3,2),(3,4),(2,1),(0,3)⟩,true⟩,⟨⟨(2,1),(3,2),(0,3),(1,0)⟩,false⟩,⟨⟨(3,4),(3,2),(0,1),(2,0)⟩,true⟩,⟨⟨(3,4),(3,2),(2,0),(0,3)⟩,false⟩,⟨⟨(3,4),(0,0),(0,4),(1,2)⟩,true⟩,⟨⟨(0,4),(3,4),(1,2),(2,1)⟩,false⟩,⟨⟨(3,2),(0,0),(0,1),(1,4)⟩,true⟩,⟨⟨(0,1),(3,2),(1,4),(2,0)⟩,false⟩,⟨⟨(1,2),(0,0),(0,4),(3,1)⟩,true⟩,⟨⟨(1,4),(0,0),(0,1),(3,3)⟩,true⟩,⟨⟨(0,0),(1,1),(0,4),(2,2)⟩,true⟩,⟨⟨(0,4),(0,0),(2,2),(3,1)⟩,false⟩,⟨⟨(0,0),(3,4),(0,1),(1,3)⟩,true⟩,⟨⟨(3,4),(0,1),(1,3),(2,0)⟩,false⟩,⟨⟨(0,0),(1,3),(0,1),(2,4)⟩,true⟩,⟨⟨(0,1),(0,0),(2,4),(3,3)⟩,false⟩]⟩
def sc24 : Scene := ⟨(fun i : Cell => (![![(0,0),(-12,-8),(8,-2),(-4,0),(10,10)],![(2,-2),(20,-4),(2,20),(-20,4),(-2,-20)],![(-10,-2),(-2,12),(18,6),(14,-14),(-18,-6)],![(10,2),(12,16),(2,-12),(-12,-16),(-14,14)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(3,4),(0,0),(3,2),(1,2)⟩,[⟨⟨(0,0),(3,2),(1,2),(2,3)⟩,true⟩,⟨⟨(3,2),(1,2),(2,3),(3,4)⟩,false⟩,⟨⟨(2,3),(3,4),(1,2),(2,1)⟩,true⟩,⟨⟨(2,3),(3,4),(2,1),(3,2)⟩,false⟩,⟨⟨(3,2),(3,4),(2,1),(0,3)⟩,true⟩,⟨⟨(0,0),(3,4),(3,2),(2,0)⟩,true⟩,⟨⟨(3,4),(3,2),(2,0),(0,3)⟩,false⟩,⟨⟨(2,3),(3,2),(2,1),(1,0)⟩,true⟩,⟨⟨(3,2),(2,1),(1,0),(0,3)⟩,false⟩,⟨⟨(0,0),(2,3),(1,2),(0,4)⟩,true⟩,⟨⟨(2,3),(1,2),(0,4),(2,1)⟩,false⟩,⟨⟨(2,3),(2,1),(0,4),(3,0)⟩,true⟩,⟨⟨(2,3),(2,1),(3,0),(1,0)⟩,false⟩,⟨⟨(3,2),(0,0),(2,0),(1,4)⟩,true⟩,⟨⟨(0,0),(3,4),(2,0),(1,3)⟩,true⟩,⟨⟨(2,0),(0,0),(1,3),(1,4)⟩,false⟩,⟨⟨(0,0),(2,3),(0,4),(1,1)⟩,true⟩,⟨⟨(2,3),(0,4),(1,1),(3,0)⟩,false⟩,⟨⟨(0,0),(1,3),(1,4),(0,1)⟩,true⟩,⟨⟨(1,3),(1,4),(0,1),(2,0)⟩,false⟩,⟨⟨(0,0),(1,3),(0,1),(2,4)⟩,true⟩,⟨⟨(0,1),(0,0),(2,4),(1,4)⟩,false⟩,⟨⟨(2,3),(1,0),(3,0),(0,2)⟩,true⟩,⟨⟨(1,0),(3,0),(0,2),(2,1)⟩,false⟩,⟨⟨(1,2),(0,0),(0,4),(3,1)⟩,true⟩,⟨⟨(0,0),(1,1),(0,4),(2,2)⟩,true⟩,⟨⟨(0,4),(0,0),(2,2),(3,1)⟩,false⟩,⟨⟨(0,0),(2,4),(1,4),(3,3)⟩,true⟩,⟨⟨(2,4),(1,4),(3,3),(0,1)⟩,false⟩]⟩
def sc25 : Scene := ⟨(fun i : Cell => (![![(0,0),(-10,-8),(6,0),(-8,2),(8,12)],![(-2,2),(18,-8),(4,20),(-20,2),(0,-20)],![(-12,0),(-6,18),(20,4),(12,-16),(-18,-10)],![(10,6),(14,14),(-4,-6),(-10,-18),(-16,12)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[⟨(0,0),(3,2),(2,3),(1,4)⟩,⟨(3,4),(1,2),(0,0),(2,1)⟩,⟨(2,1),(0,3),(3,4),(1,0)⟩,⟨(1,4),(2,0),(3,2),(0,1)⟩,⟨(2,3),(3,0),(1,1),(0,2)⟩,⟨(1,1),(0,4),(2,2),(3,0)⟩],⟨(2,3),(0,0),(2,1),(2,0)⟩,[⟨⟨(2,3),(0,0),(2,0),(1,4)⟩,true⟩,⟨⟨(2,3),(1,4),(2,0),(3,2)⟩,true⟩,⟨⟨(2,1),(2,3),(2,0),(1,0)⟩,true⟩,⟨⟨(2,3),(2,0),(1,0),(3,2)⟩,false⟩,⟨⟨(0,0),(2,3),(2,1),(1,1)⟩,true⟩,⟨⟨(1,4),(0,0),(2,0),(0,1)⟩,true⟩,⟨⟨(2,0),(1,4),(0,1),(3,2)⟩,false⟩,⟨⟨(1,1),(2,3),(2,1),(0,2)⟩,true⟩,⟨⟨(2,3),(2,1),(0,2),(1,0)⟩,false⟩,⟨⟨(0,0),(1,1),(2,1),(0,4)⟩,true⟩,⟨⟨(1,1),(2,1),(0,4),(0,2)⟩,false⟩,⟨⟨(1,1),(0,2),(0,4),(3,0)⟩,true⟩,⟨⟨(0,2),(0,4),(3,0),(2,1)⟩,false⟩,⟨⟨(0,0),(1,1),(0,4),(2,2)⟩,true⟩,⟨⟨(1,1),(0,4),(2,2),(3,0)⟩,false⟩,⟨⟨(2,1),(0,0),(0,4),(1,2)⟩,true⟩,⟨⟨(0,0),(0,4),(1,2),(2,2)⟩,false⟩,⟨⟨(0,0),(2,1),(2,0),(3,4)⟩,true⟩,⟨⟨(2,1),(2,0),(3,4),(1,0)⟩,false⟩,⟨⟨(0,0),(3,4),(2,0),(1,3)⟩,true⟩,⟨⟨(2,0),(0,0),(1,3),(0,1)⟩,false⟩,⟨⟨(0,0),(2,2),(1,2),(3,1)⟩,true⟩,⟨⟨(2,2),(1,2),(3,1),(0,4)⟩,false⟩,⟨⟨(3,4),(1,0),(2,0),(0,3)⟩,true⟩,⟨⟨(1,0),(2,0),(0,3),(3,2)⟩,false⟩,⟨⟨(1,4),(0,0),(0,1),(3,3)⟩,true⟩,⟨⟨(0,0),(1,3),(0,1),(2,4)⟩,true⟩,⟨⟨(0,1),(0,0),(2,4),(3,3)⟩,false⟩]⟩
def sc26 : Scene := ⟨(fun i : Cell => (![![(0,0),(-8,-10),(4,0),(-6,0),(6,12)],![(-2,0),(20,-6),(2,20),(-20,4),(2,-20)],![(-10,0),(-10,18),(20,6),(12,-16),(-18,-8)],![(8,6),(12,16),(-4,-6),(-10,-18),(-12,8)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(2,3),(0,0),(2,1),(1,0)⟩,[⟨⟨(0,0),(2,3),(2,1),(0,2)⟩,true⟩,⟨⟨(2,3),(2,1),(0,2),(1,0)⟩,false⟩,⟨⟨(2,1),(0,0),(0,2),(3,0)⟩,true⟩,⟨⟨(0,0),(2,3),(0,2),(1,1)⟩,true⟩,⟨⟨(0,2),(0,0),(1,1),(3,0)⟩,false⟩,⟨⟨(0,0),(1,1),(3,0),(2,2)⟩,true⟩,⟨⟨(3,0),(0,0),(2,2),(2,1)⟩,false⟩,⟨⟨(2,3),(0,0),(1,0),(3,2)⟩,true⟩,⟨⟨(0,0),(1,0),(3,2),(2,1)⟩,false⟩,⟨⟨(3,2),(0,0),(2,1),(3,4)⟩,true⟩,⟨⟨(2,1),(3,2),(3,4),(1,0)⟩,false⟩,⟨⟨(0,0),(3,4),(3,2),(0,1)⟩,true⟩,⟨⟨(3,2),(0,0),(0,1),(2,3)⟩,false⟩,⟨⟨(0,0),(2,2),(2,1),(3,1)⟩,true⟩,⟨⟨(2,2),(2,1),(3,1),(0,4)⟩,true⟩,⟨⟨(2,2),(2,1),(0,4),(3,0)⟩,false⟩,⟨⟨(2,3),(0,0),(0,1),(1,4)⟩,true⟩,⟨⟨(0,1),(2,3),(1,4),(3,2)⟩,false⟩,⟨⟨(0,0),(3,4),(0,1),(1,3)⟩,true⟩,⟨⟨(1,4),(0,0),(0,1),(3,3)⟩,true⟩,⟨⟨(0,0),(0,1),(3,3),(1,3)⟩,false⟩,⟨⟨(3,3),(0,0),(1,3),(2,4)⟩,true⟩,⟨⟨(1,3),(3,3),(2,4),(0,1)⟩,false⟩,⟨⟨(2,1),(0,0),(3,1),(1,2)⟩,true⟩,⟨⟨(3,1),(2,1),(1,2),(0,4)⟩,false⟩,⟨⟨(3,4),(3,2),(0,1),(2,0)⟩,true⟩,⟨⟨(0,1),(3,4),(2,0),(1,3)⟩,false⟩,⟨⟨(3,2),(3,4),(1,0),(0,3)⟩,true⟩,⟨⟨(3,2),(3,4),(0,3),(2,0)⟩,false⟩]⟩
def sc27 : Scene := ⟨(fun i : Cell => (![![(0,0),(-6,-10),(4,0),(-6,-2),(4,14)],![(0,-4),(20,-4),(-2,20),(-20,4),(2,-20)],![(-10,0),(-14,16),(18,8),(14,-16),(-18,-8)],![(6,6),(10,18),(-4,-4),(-10,-18),(-8,2)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[⟨(0,0),(3,4),(2,1),(1,3)⟩,⟨(2,1),(1,0),(3,4),(0,2)⟩,⟨(0,1),(2,0),(3,2),(1,3)⟩,⟨(3,2),(1,4),(2,3),(0,1)⟩],⟨(3,4),(0,0),(2,3),(0,2)⟩,[⟨⟨(0,0),(3,4),(2,3),(2,0)⟩,true⟩,⟨⟨(2,3),(0,0),(2,0),(0,1)⟩,true⟩,⟨⟨(3,4),(2,3),(2,0),(0,3)⟩,true⟩,⟨⟨(2,3),(2,0),(0,3),(0,1)⟩,false⟩,⟨⟨(2,3),(3,4),(0,2),(1,0)⟩,true⟩,⟨⟨(2,3),(3,4),(1,0),(0,3)⟩,false⟩,⟨⟨(2,3),(0,1),(0,3),(3,2)⟩,true⟩,⟨⟨(0,1),(0,3),(3,2),(2,0)⟩,false⟩,⟨⟨(0,3),(2,3),(3,2),(1,0)⟩,false⟩,⟨⟨(0,0),(3,4),(2,0),(1,3)⟩,true⟩,⟨⟨(2,0),(0,0),(1,3),(0,1)⟩,false⟩,⟨⟨(2,0),(0,1),(1,3),(3,2)⟩,false⟩,⟨⟨(3,4),(0,0),(0,2),(2,1)⟩,true⟩,⟨⟨(3,4),(0,0),(2,1),(1,3)⟩,false⟩,⟨⟨(0,0),(2,3),(0,2),(1,1)⟩,true⟩,⟨⟨(2,1),(0,0),(0,2),(3,0)⟩,true⟩,⟨⟨(0,0),(0,2),(3,0),(1,1)⟩,false⟩,⟨⟨(0,0),(1,1),(3,0),(2,2)⟩,true⟩,⟨⟨(2,1),(0,0),(3,0),(0,4)⟩,true⟩,⟨⟨(0,0),(3,0),(0,4),(2,2)⟩,false⟩,⟨⟨(2,1),(0,0),(0,4),(1,2)⟩,true⟩,⟨⟨(0,0),(2,2),(0,4),(3,1)⟩,true⟩,⟨⟨(0,4),(0,0),(3,1),(1,2)⟩,false⟩,⟨⟨(2,3),(0,0),(0,1),(3,3)⟩,true⟩,⟨⟨(0,0),(3,3),(2,3),(1,4)⟩,true⟩,⟨⟨(3,3),(2,3),(1,4),(0,1)⟩,false⟩,⟨⟨(0,0),(1,3),(0,1),(2,4)⟩,true⟩,⟨⟨(0,1),(0,0),(2,4),(3,3)⟩,false⟩]⟩
def sc28 : Scene := ⟨(fun i : Cell => (![![(0,0),(-4,-12),(2,0),(-6,-4),(4,14)],![(0,-6),(20,-4),(-2,20),(-20,4),(2,-20)],![(-10,-2),(-14,14),(18,8),(14,-14),(-18,-8)],![(6,6),(10,18),(-8,-6),(-10,-18),(-6,-2)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(0,0),(2,2),(3,2),(1,3)⟩,[⟨⟨(0,0),(2,2),(1,3),(2,1)⟩,true⟩,⟨⟨(2,2),(3,2),(1,3),(3,4)⟩,true⟩,⟨⟨(1,3),(2,2),(3,4),(2,1)⟩,false⟩,⟨⟨(2,2),(0,0),(3,2),(1,1)⟩,true⟩,⟨⟨(3,2),(2,2),(1,1),(3,4)⟩,false⟩,⟨⟨(3,4),(2,2),(1,1),(2,1)⟩,false⟩,⟨⟨(1,1),(3,4),(2,1),(0,2)⟩,true⟩,⟨⟨(1,1),(3,4),(0,2),(3,2)⟩,false⟩,⟨⟨(1,1),(0,0),(3,2),(2,3)⟩,true⟩,⟨⟨(3,2),(1,1),(2,3),(0,2)⟩,false⟩,⟨⟨(2,2),(1,1),(2,1),(3,0)⟩,true⟩,⟨⟨(1,1),(2,1),(3,0),(0,2)⟩,false⟩,⟨⟨(2,3),(3,2),(0,2),(1,0)⟩,true⟩,⟨⟨(3,2),(0,2),(1,0),(3,4)⟩,false⟩,⟨⟨(0,0),(2,2),(2,1),(0,4)⟩,true⟩,⟨⟨(2,2),(2,1),(0,4),(3,0)⟩,false⟩,⟨⟨(3,4),(3,2),(1,3),(2,0)⟩,true⟩,⟨⟨(3,4),(3,2),(2,0),(1,0)⟩,false⟩,⟨⟨(0,0),(2,2),(0,4),(3,1)⟩,true⟩,⟨⟨(0,4),(0,0),(3,1),(2,1)⟩,false⟩,⟨⟨(2,3),(0,0),(3,2),(3,3)⟩,true⟩,⟨⟨(0,0),(3,2),(3,3),(1,3)⟩,false⟩,⟨⟨(1,0),(3,2),(2,0),(0,3)⟩,true⟩,⟨⟨(2,0),(1,0),(0,3),(3,4)⟩,false⟩,⟨⟨(2,3),(3,3),(3,2),(0,1)⟩,true⟩,⟨⟨(3,3),(3,2),(0,1),(1,3)⟩,false⟩,⟨⟨(0,0),(3,3),(2,3),(1,4)⟩,true⟩,⟨⟨(3,3),(2,3),(1,4),(0,1)⟩,false⟩,⟨⟨(2,1),(0,0),(3,1),(1,2)⟩,true⟩,⟨⟨(3,1),(2,1),(1,2),(0,4)⟩,false⟩,⟨⟨(3,3),(0,0),(1,3),(2,4)⟩,true⟩,⟨⟨(1,3),(3,3),(2,4),(0,1)⟩,false⟩]⟩
def sc29 : Scene := ⟨(fun i : Cell => (![![(0,0),(-4,-12),(0,0),(-6,-6),(2,14)],![(-2,-8),(20,-2),(-4,20),(-20,2),(4,-20)],![(-10,-4),(-14,14),(18,10),(14,-14),(-18,-10)],![(6,8),(8,18),(-10,-6),(-8,-18),(-4,-4)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[⟨(3,4),(2,1),(1,3),(0,2)⟩,⟨(1,0),(0,2),(3,4),(2,3)⟩,⟨(1,3),(0,1),(3,2),(2,4)⟩,⟨(2,3),(3,2),(0,1),(1,0)⟩],⟨(0,0),(2,2),(2,3),(1,3)⟩,[⟨⟨(2,2),(2,3),(1,3),(0,2)⟩,true⟩,⟨⟨(2,2),(0,0),(2,3),(1,1)⟩,true⟩,⟨⟨(2,3),(2,2),(1,1),(0,2)⟩,false⟩,⟨⟨(0,0),(2,2),(1,3),(2,1)⟩,true⟩,⟨⟨(2,2),(1,3),(2,1),(0,2)⟩,false⟩,⟨⟨(2,2),(0,2),(2,1),(1,1)⟩,false⟩,⟨⟨(2,2),(1,1),(2,1),(3,0)⟩,true⟩,⟨⟨(1,1),(2,1),(3,0),(0,2)⟩,false⟩,⟨⟨(2,3),(0,0),(1,3),(2,4)⟩,true⟩,⟨⟨(2,3),(0,0),(2,4),(0,1)⟩,true⟩,⟨⟨(2,3),(2,4),(1,3),(3,2)⟩,true⟩,⟨⟨(2,3),(2,4),(3,2),(0,1)⟩,false⟩,⟨⟨(0,0),(2,2),(2,1),(3,1)⟩,true⟩,⟨⟨(2,2),(2,1),(3,1),(0,4)⟩,true⟩,⟨⟨(2,2),(2,1),(0,4),(3,0)⟩,false⟩,⟨⟨(2,3),(1,3),(0,2),(3,4)⟩,true⟩,⟨⟨(2,3),(1,3),(3,4),(3,2)⟩,false⟩,⟨⟨(2,3),(0,0),(0,1),(1,4)⟩,true⟩,⟨⟨(0,0),(2,4),(0,1),(3,3)⟩,true⟩,⟨⟨(0,1),(0,0),(3,3),(1,4)⟩,false⟩,⟨⟨(2,1),(0,0),(3,1),(1,2)⟩,true⟩,⟨⟨(3,1),(2,1),(1,2),(0,4)⟩,false⟩,⟨⟨(3,4),(2,3),(3,2),(1,0)⟩,true⟩,⟨⟨(2,3),(3,2),(1,0),(0,1)⟩,false⟩,⟨⟨(3,4),(3,2),(1,3),(2,0)⟩,true⟩,⟨⟨(3,2),(3,4),(1,0),(0,3)⟩,true⟩,⟨⟨(3,2),(3,4),(0,3),(2,0)⟩,false⟩]⟩
def sc30 : Scene := ⟨(fun i : Cell => (![![(0,0),(0,-12),(0,0),(-8,-6),(2,14)],![(-4,-10),(20,0),(-4,20),(-20,4),(6,-18)],![(-10,-4),(-14,14),(16,10),(16,-12),(-14,-12)],![(2,8),(8,18),(-14,-6),(-4,-20),(0,-6)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(0,0),(1,1),(2,4),(2,1)⟩,[⟨⟨(2,4),(0,0),(2,1),(1,3)⟩,true⟩,⟨⟨(2,1),(2,4),(1,3),(1,1)⟩,false⟩,⟨⟨(1,1),(2,4),(1,3),(3,2)⟩,true⟩,⟨⟨(1,3),(1,1),(3,2),(2,1)⟩,false⟩,⟨⟨(1,1),(0,0),(2,4),(0,1)⟩,true⟩,⟨⟨(2,4),(1,1),(0,1),(3,2)⟩,false⟩,⟨⟨(3,2),(1,1),(0,1),(1,0)⟩,true⟩,⟨⟨(3,2),(1,1),(1,0),(2,1)⟩,false⟩,⟨⟨(3,2),(2,1),(1,0),(0,3)⟩,true⟩,⟨⟨(3,2),(2,1),(0,3),(2,0)⟩,true⟩,⟨⟨(3,2),(2,1),(2,0),(1,3)⟩,false⟩,⟨⟨(2,1),(1,1),(1,0),(3,4)⟩,true⟩,⟨⟨(1,0),(2,1),(3,4),(0,3)⟩,false⟩,⟨⟨(0,3),(2,1),(3,4),(2,0)⟩,false⟩,⟨⟨(2,0),(2,1),(3,4),(1,3)⟩,false⟩,⟨⟨(1,1),(0,0),(0,1),(2,3)⟩,true⟩,⟨⟨(0,1),(1,1),(2,3),(1,0)⟩,false⟩,⟨⟨(1,0),(1,1),(2,3),(3,4)⟩,false⟩,⟨⟨(1,1),(3,4),(2,1),(0,2)⟩,true⟩,⟨⟨(3,4),(2,1),(0,2),(1,3)⟩,false⟩,⟨⟨(1,1),(3,4),(0,2),(2,3)⟩,false⟩,⟨⟨(0,0),(1,1),(2,1),(1,2)⟩,true⟩,⟨⟨(1,2),(1,1),(2,1),(0,4)⟩,true⟩,⟨⟨(1,2),(1,1),(0,4),(0,0)⟩,false⟩,⟨⟨(0,0),(1,1),(0,4),(2,2)⟩,true⟩,⟨⟨(0,0),(2,2),(0,4),(3,1)⟩,true⟩,⟨⟨(0,4),(0,0),(3,1),(1,2)⟩,false⟩,⟨⟨(1,1),(2,1),(0,4),(3,0)⟩,true⟩,⟨⟨(0,4),(1,1),(3,0),(2,2)⟩,false⟩,⟨⟨(1,1),(2,1),(3,0),(0,2)⟩,false⟩,⟨⟨(0,0),(2,4),(0,1),(3,3)⟩,true⟩,⟨⟨(0,1),(0,0),(3,3),(2,3)⟩,false⟩,⟨⟨(0,0),(3,3),(2,3),(1,4)⟩,true⟩,⟨⟨(3,3),(2,3),(1,4),(0,1)⟩,false⟩]⟩
def sc31 : Scene := ⟨(fun i : Cell => (![![(0,0),(2,-14),(-2,2),(-8,-6),(2,14)],![(-8,-10),(20,2),(-4,20),(-20,4),(10,-18)],![(-10,-2),(-14,14),(16,12),(18,-10),(-12,-16)],![(0,8),(8,18),(-18,-6),(-2,-20),(2,-6)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[⟨(3,4),(1,3),(2,0),(0,2)⟩,⟨(2,1),(0,2),(1,3),(3,0)⟩,⟨(2,3),(0,2),(1,1),(3,4)⟩,⟨(2,4),(1,3),(0,0),(3,2)⟩,⟨(3,2),(0,1),(2,4),(1,0)⟩,⟨(2,3),(1,0),(3,4),(0,1)⟩],⟨(1,1),(0,0),(1,3),(0,3)⟩,[⟨⟨(1,1),(0,0),(0,3),(2,4)⟩,true⟩,⟨⟨(1,1),(0,0),(2,4),(0,1)⟩,true⟩,⟨⟨(2,4),(1,1),(0,1),(0,3)⟩,false⟩,⟨⟨(0,0),(1,3),(0,3),(3,2)⟩,true⟩,⟨⟨(0,3),(0,0),(3,2),(2,4)⟩,false⟩,⟨⟨(0,1),(2,4),(0,3),(1,0)⟩,true⟩,⟨⟨(2,4),(0,3),(1,0),(3,2)⟩,false⟩,⟨⟨(1,1),(0,1),(0,3),(3,4)⟩,true⟩,⟨⟨(0,1),(0,3),(3,4),(1,0)⟩,false⟩,⟨⟨(1,3),(1,1),(0,3),(2,0)⟩,true⟩,⟨⟨(1,1),(0,3),(2,0),(3,4)⟩,false⟩,⟨⟨(0,3),(1,3),(2,0),(3,2)⟩,false⟩,⟨⟨(1,3),(1,1),(2,0),(0,2)⟩,true⟩,⟨⟨(1,1),(2,0),(0,2),(3,4)⟩,false⟩,⟨⟨(0,0),(1,1),(1,3),(3,0)⟩,true⟩,⟨⟨(1,1),(1,3),(3,0),(0,2)⟩,false⟩,⟨⟨(0,0),(1,1),(3,0),(2,2)⟩,true⟩,⟨⟨(1,3),(0,0),(3,0),(2,1)⟩,true⟩,⟨⟨(0,0),(3,0),(2,1),(2,2)⟩,false⟩,⟨⟨(0,0),(2,2),(2,1),(0,4)⟩,true⟩,⟨⟨(2,2),(2,1),(0,4),(3,0)⟩,false⟩,⟨⟨(0,0),(2,2),(0,4),(3,1)⟩,true⟩,⟨⟨(0,4),(0,0),(3,1),(2,1)⟩,false⟩,⟨⟨(2,1),(0,0),(3,1),(1,2)⟩,true⟩,⟨⟨(3,1),(2,1),(1,2),(0,4)⟩,false⟩,⟨⟨(1,1),(0,0),(0,1),(2,3)⟩,true⟩,⟨⟨(0,1),(1,1),(2,3),(3,4)⟩,false⟩,⟨⟨(2,3),(0,0),(0,1),(1,4)⟩,true⟩,⟨⟨(0,0),(0,1),(1,4),(2,4)⟩,false⟩,⟨⟨(0,0),(2,4),(1,4),(3,3)⟩,true⟩,⟨⟨(2,4),(1,4),(3,3),(0,1)⟩,false⟩]⟩
def sc32 : Scene := ⟨(fun i : Cell => (![![(0,0),(4,-14),(2,4),(-6,-6),(0,14)],![(-4,-10),(20,4),(-8,18),(-12,6),(8,-18)],![(-4,0),(-16,12),(14,14),(16,-12),(-14,-14)],![(4,8),(4,20),(-20,-4),(-4,-20),(10,-4)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(0,0),(3,4),(2,0),(0,4)⟩,[⟨⟨(0,0),(3,4),(0,4),(1,1)⟩,true⟩,⟨⟨(3,4),(0,4),(1,1),(2,0)⟩,false⟩,⟨⟨(1,1),(2,0),(0,4),(3,0)⟩,true⟩,⟨⟨(1,1),(2,0),(3,0),(3,4)⟩,false⟩,⟨⟨(3,4),(2,0),(3,0),(0,2)⟩,true⟩,⟨⟨(3,0),(3,4),(0,2),(1,1)⟩,false⟩,⟨⟨(2,0),(0,0),(0,4),(2,1)⟩,true⟩,⟨⟨(0,4),(2,0),(2,1),(3,0)⟩,false⟩,⟨⟨(3,0),(2,0),(2,1),(0,2)⟩,false⟩,⟨⟨(3,4),(0,0),(2,0),(0,1)⟩,true⟩,⟨⟨(3,4),(0,0),(0,1),(1,1)⟩,false⟩,⟨⟨(1,1),(0,0),(0,1),(2,3)⟩,true⟩,⟨⟨(0,1),(1,1),(2,3),(3,4)⟩,false⟩,⟨⟨(0,0),(2,1),(2,0),(1,3)⟩,true⟩,⟨⟨(2,1),(2,0),(1,3),(0,2)⟩,false⟩,⟨⟨(2,1),(0,2),(1,3),(3,0)⟩,false⟩,⟨⟨(0,1),(0,0),(2,0),(2,4)⟩,true⟩,⟨⟨(2,0),(0,1),(2,4),(3,4)⟩,false⟩,⟨⟨(3,4),(2,4),(2,0),(0,3)⟩,true⟩,⟨⟨(3,4),(2,4),(0,3),(0,1)⟩,false⟩,⟨⟨(2,4),(0,0),(2,0),(3,2)⟩,true⟩,⟨⟨(2,0),(2,4),(3,2),(0,3)⟩,false⟩,⟨⟨(0,0),(2,0),(3,2),(1,3)⟩,false⟩,⟨⟨(0,1),(2,4),(0,3),(1,0)⟩,true⟩,⟨⟨(0,3),(0,1),(1,0),(3,4)⟩,false⟩,⟨⟨(2,4),(0,3),(1,0),(3,2)⟩,false⟩,⟨⟨(0,0),(1,1),(0,4),(2,2)⟩,true⟩,⟨⟨(1,1),(0,4),(2,2),(3,0)⟩,false⟩,⟨⟨(0,0),(2,4),(0,1),(3,3)⟩,true⟩,⟨⟨(2,3),(0,0),(0,1),(1,4)⟩,true⟩,⟨⟨(0,0),(0,1),(1,4),(3,3)⟩,false⟩,⟨⟨(2,1),(0,0),(0,4),(1,2)⟩,true⟩,⟨⟨(0,0),(2,2),(0,4),(3,1)⟩,true⟩,⟨⟨(0,4),(0,0),(3,1),(1,2)⟩,false⟩]⟩
def sc33 : Scene := ⟨(fun i : Cell => (![![(0,0),(6,-14),(6,6),(-2,-6),(-2,14)],![(0,-10),(18,8),(-10,18),(-4,6),(4,-20)],![(2,2),(-18,10),(12,16),(14,-14),(-16,-12)],![(6,10),(0,20),(-20,-2),(-6,-18),(20,-4)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[⟨(2,1),(3,0),(1,3),(0,4)⟩,⟨(1,1),(2,3),(0,0),(3,4)⟩,⟨(3,4),(0,2),(1,1),(2,0)⟩,⟨(0,0),(1,3),(3,2),(2,1)⟩,⟨(3,2),(1,0),(2,4),(0,3)⟩,⟨(2,4),(0,1),(3,3),(1,0)⟩],⟨(0,0),(1,1),(2,4),(2,1)⟩,[⟨⟨(0,0),(1,1),(2,1),(0,4)⟩,true⟩,⟨⟨(1,1),(2,4),(2,1),(1,3)⟩,true⟩,⟨⟨(2,1),(1,1),(1,3),(0,4)⟩,false⟩,⟨⟨(2,4),(0,0),(2,1),(3,2)⟩,true⟩,⟨⟨(2,1),(2,4),(3,2),(1,3)⟩,false⟩,⟨⟨(1,1),(1,3),(0,4),(3,0)⟩,true⟩,⟨⟨(0,4),(1,1),(3,0),(0,0)⟩,false⟩,⟨⟨(1,1),(2,4),(1,3),(2,0)⟩,true⟩,⟨⟨(2,4),(1,3),(2,0),(3,2)⟩,false⟩,⟨⟨(1,1),(0,0),(2,4),(3,4)⟩,true⟩,⟨⟨(2,4),(1,1),(3,4),(2,0)⟩,false⟩,⟨⟨(3,4),(0,0),(2,4),(0,1)⟩,true⟩,⟨⟨(3,4),(2,4),(2,0),(0,3)⟩,true⟩,⟨⟨(2,4),(2,0),(0,3),(3,2)⟩,false⟩,⟨⟨(2,4),(3,4),(0,1),(1,0)⟩,true⟩,⟨⟨(2,4),(3,4),(1,0),(0,3)⟩,false⟩,⟨⟨(1,3),(1,1),(2,0),(0,2)⟩,true⟩,⟨⟨(1,3),(1,1),(0,2),(3,0)⟩,false⟩,⟨⟨(0,0),(1,1),(3,0),(2,2)⟩,true⟩,⟨⟨(3,0),(0,0),(2,2),(0,4)⟩,false⟩,⟨⟨(0,0),(2,4),(0,1),(3,3)⟩,true⟩,⟨⟨(2,4),(0,1),(3,3),(1,0)⟩,false⟩,⟨⟨(2,1),(0,0),(0,4),(1,2)⟩,true⟩,⟨⟨(0,0),(0,4),(1,2),(2,2)⟩,false⟩,⟨⟨(3,4),(0,0),(0,1),(2,3)⟩,true⟩,⟨⟨(0,0),(0,1),(2,3),(3,3)⟩,false⟩,⟨⟨(0,0),(2,2),(1,2),(3,1)⟩,true⟩,⟨⟨(2,2),(1,2),(3,1),(0,4)⟩,false⟩,⟨⟨(0,0),(3,3),(2,3),(1,4)⟩,true⟩,⟨⟨(3,3),(2,3),(1,4),(0,1)⟩,false⟩]⟩
def sc34 : Scene := ⟨(fun i : Cell => (![![(0,0),(8,-12),(4,6),(-2,-4),(-4,12)],![(2,-10),(12,6),(-10,18),(-2,6),(8,-18)],![(0,2),(-18,8),(12,16),(16,-12),(-14,-14)],![(6,8),(2,20),(-20,-2),(-4,-20),(20,0)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(1,1),(0,0),(3,2),(0,3)⟩,[⟨⟨(3,2),(1,1),(0,3),(2,0)⟩,true⟩,⟨⟨(0,0),(1,1),(3,2),(0,4)⟩,true⟩,⟨⟨(1,1),(3,2),(0,4),(2,0)⟩,false⟩,⟨⟨(2,0),(3,2),(0,4),(1,3)⟩,true⟩,⟨⟨(1,1),(2,0),(0,4),(0,2)⟩,true⟩,⟨⟨(2,0),(0,4),(0,2),(1,3)⟩,false⟩,⟨⟨(1,1),(0,2),(0,4),(3,0)⟩,true⟩,⟨⟨(0,2),(0,4),(3,0),(1,3)⟩,false⟩,⟨⟨(0,0),(1,1),(0,4),(2,2)⟩,true⟩,⟨⟨(1,1),(0,4),(2,2),(3,0)⟩,false⟩,⟨⟨(1,1),(0,0),(0,3),(3,4)⟩,true⟩,⟨⟨(0,3),(1,1),(3,4),(2,0)⟩,false⟩,⟨⟨(0,0),(3,2),(0,3),(2,4)⟩,true⟩,⟨⟨(0,3),(0,0),(2,4),(3,4)⟩,false⟩,⟨⟨(3,4),(0,0),(2,4),(3,3)⟩,true⟩,⟨⟨(3,4),(3,3),(2,4),(1,0)⟩,true⟩,⟨⟨(2,4),(3,4),(1,0),(0,3)⟩,false⟩,⟨⟨(3,2),(0,0),(0,4),(2,1)⟩,true⟩,⟨⟨(0,4),(3,2),(2,1),(1,3)⟩,false⟩,⟨⟨(2,1),(0,0),(0,4),(1,2)⟩,true⟩,⟨⟨(0,0),(0,4),(1,2),(2,2)⟩,false⟩,⟨⟨(0,0),(3,3),(3,4),(0,1)⟩,true⟩,⟨⟨(3,3),(3,4),(0,1),(1,0)⟩,false⟩,⟨⟨(0,0),(2,2),(1,2),(3,1)⟩,true⟩,⟨⟨(2,2),(1,2),(3,1),(0,4)⟩,false⟩,⟨⟨(0,0),(3,3),(0,1),(1,4)⟩,true⟩,⟨⟨(3,4),(0,0),(0,1),(2,3)⟩,true⟩,⟨⟨(0,0),(0,1),(2,3),(1,4)⟩,false⟩]⟩
def sc35 : Scene := ⟨(fun i : Cell => (![![(0,0),(10,-10),(2,6),(-2,-2),(-6,10)],![(2,-8),(6,6),(-10,18),(-2,6),(10,-18)],![(-2,2),(-18,8),(14,14),(18,-8),(-14,-14)],![(6,8),(2,20),(-20,-4),(-2,-20),(20,4)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[⟨(3,0),(0,4),(2,2),(1,3)⟩,⟨(0,0),(1,1),(2,2),(3,4)⟩,⟨(3,4),(2,0),(1,1),(0,3)⟩,⟨(2,1),(1,3),(3,2),(0,4)⟩],⟨(0,0),(3,4),(0,3),(0,4)⟩,[⟨⟨(3,4),(0,3),(0,4),(0,2)⟩,true⟩,⟨⟨(0,4),(3,4),(0,2),(0,0)⟩,false⟩,⟨⟨(0,0),(3,4),(0,2),(2,2)⟩,true⟩,⟨⟨(0,2),(0,0),(2,2),(0,4)⟩,false⟩,⟨⟨(0,3),(0,0),(0,4),(3,2)⟩,true⟩,⟨⟨(0,4),(0,3),(3,2),(0,2)⟩,false⟩,⟨⟨(0,2),(3,2),(0,4),(1,3)⟩,true⟩,⟨⟨(0,4),(0,2),(1,3),(2,2)⟩,false⟩,⟨⟨(3,2),(0,2),(0,3),(2,0)⟩,true⟩,⟨⟨(3,2),(0,2),(2,0),(1,3)⟩,false⟩,⟨⟨(2,2),(3,4),(0,2),(1,1)⟩,true⟩,⟨⟨(3,4),(0,2),(1,1),(0,3)⟩,false⟩,⟨⟨(0,3),(0,2),(1,1),(2,0)⟩,false⟩,⟨⟨(2,2),(1,1),(0,2),(3,0)⟩,true⟩,⟨⟨(0,2),(2,2),(3,0),(1,3)⟩,false⟩,⟨⟨(3,4),(0,0),(0,3),(1,0)⟩,true⟩,⟨⟨(0,0),(0,3),(1,0),(3,2)⟩,false⟩,⟨⟨(0,0),(3,2),(1,0),(2,4)⟩,true⟩,⟨⟨(3,2),(1,0),(2,4),(0,3)⟩,false⟩,⟨⟨(0,0),(2,4),(1,0),(3,3)⟩,true⟩,⟨⟨(3,2),(0,0),(0,4),(2,1)⟩,true⟩,⟨⟨(0,0),(2,2),(0,4),(3,1)⟩,true⟩,⟨⟨(0,4),(0,0),(3,1),(2,1)⟩,false⟩,⟨⟨(3,4),(0,0),(1,0),(0,1)⟩,true⟩,⟨⟨(0,0),(1,0),(0,1),(3,3)⟩,false⟩,⟨⟨(2,1),(0,0),(3,1),(1,2)⟩,true⟩,⟨⟨(3,1),(2,1),(1,2),(0,4)⟩,false⟩,⟨⟨(0,0),(3,3),(0,1),(1,4)⟩,true⟩,⟨⟨(3,4),(0,0),(0,1),(2,3)⟩,true⟩,⟨⟨(0,0),(0,1),(2,3),(1,4)⟩,false⟩]⟩
def sc36 : Scene := ⟨(fun i : Cell => (![![(0,0),(10,-10),(1,6),(-1,-2),(-7,10)],![(2,-8),(4,6),(-10,17),(-1,7),(10,-17)],![(-3,3),(-18,8),(13,15),(18,-8),(-13,-15)],![(5,9),(2,20),(-20,-4),(-2,-20),(20,4)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(2,2),(0,0),(3,2),(1,0)⟩,[⟨⟨(3,2),(2,2),(1,0),(1,1)⟩,true⟩,⟨⟨(2,2),(1,1),(3,2),(3,0)⟩,true⟩,⟨⟨(3,2),(2,2),(3,0),(0,0)⟩,false⟩,⟨⟨(1,1),(3,2),(3,0),(0,2)⟩,true⟩,⟨⟨(3,2),(3,0),(0,2),(0,0)⟩,false⟩,⟨⟨(1,1),(3,2),(0,2),(1,0)⟩,false⟩,⟨⟨(1,0),(3,2),(0,2),(2,0)⟩,true⟩,⟨⟨(3,2),(0,2),(2,0),(0,0)⟩,false⟩,⟨⟨(0,2),(1,0),(2,0),(1,1)⟩,false⟩,⟨⟨(2,0),(0,0),(0,2),(1,3)⟩,true⟩,⟨⟨(0,0),(0,2),(1,3),(3,0)⟩,false⟩,⟨⟨(0,0),(3,0),(1,3),(2,2)⟩,false⟩,⟨⟨(2,0),(0,0),(1,3),(3,2)⟩,false⟩,⟨⟨(3,2),(0,0),(1,3),(1,2)⟩,true⟩,⟨⟨(0,0),(1,3),(1,2),(2,2)⟩,false⟩,⟨⟨(1,0),(3,2),(2,0),(0,3)⟩,true⟩,⟨⟨(2,0),(1,0),(0,3),(1,1)⟩,false⟩,⟨⟨(2,2),(0,0),(1,0),(3,4)⟩,true⟩,⟨⟨(1,0),(2,2),(3,4),(1,1)⟩,false⟩,⟨⟨(1,0),(1,1),(3,4),(0,3)⟩,false⟩,⟨⟨(3,2),(1,2),(1,3),(0,4)⟩,true⟩,⟨⟨(1,2),(1,3),(0,4),(2,2)⟩,false⟩,⟨⟨(0,0),(3,2),(1,0),(2,4)⟩,true⟩,⟨⟨(3,2),(1,0),(2,4),(0,3)⟩,false⟩,⟨⟨(3,4),(0,0),(1,0),(0,1)⟩,true⟩,⟨⟨(0,0),(2,4),(1,0),(3,3)⟩,true⟩,⟨⟨(1,0),(0,0),(3,3),(0,1)⟩,false⟩,⟨⟨(0,0),(2,2),(1,2),(3,1)⟩,true⟩,⟨⟨(2,2),(1,2),(3,1),(0,4)⟩,false⟩,⟨⟨(3,4),(0,0),(0,1),(2,3)⟩,true⟩,⟨⟨(0,0),(3,3),(0,1),(1,4)⟩,true⟩,⟨⟨(0,1),(0,0),(1,4),(2,3)⟩,false⟩,⟨⟨(3,2),(0,0),(1,2),(2,1)⟩,true⟩,⟨⟨(1,2),(3,2),(2,1),(0,4)⟩,false⟩]⟩
def sc37 : Scene := ⟨(fun i : Cell => (![![(0,0),(10,-10),(0,6),(0,-2),(-8,10)],![(2,-8),(2,6),(-10,16),(0,8),(10,-16)],![(-4,4),(-18,8),(12,16),(18,-8),(-12,-16)],![(4,10),(2,20),(-20,-4),(-2,-20),(20,4)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(0,0),(3,4),(2,4),(2,0)⟩,[⟨⟨(3,4),(0,0),(2,4),(0,1)⟩,true⟩,⟨⟨(2,4),(3,4),(0,1),(2,0)⟩,false⟩,⟨⟨(0,1),(2,4),(2,0),(0,3)⟩,true⟩,⟨⟨(2,0),(0,1),(0,3),(3,4)⟩,false⟩,⟨⟨(2,4),(0,0),(2,0),(3,2)⟩,true⟩,⟨⟨(2,0),(2,4),(3,2),(0,3)⟩,false⟩,⟨⟨(0,1),(2,4),(0,3),(1,0)⟩,true⟩,⟨⟨(0,3),(0,1),(1,0),(3,4)⟩,false⟩,⟨⟨(0,0),(2,4),(0,1),(3,3)⟩,true⟩,⟨⟨(2,4),(0,1),(3,3),(1,0)⟩,false⟩,⟨⟨(0,0),(3,4),(2,0),(1,1)⟩,true⟩,⟨⟨(3,4),(2,0),(1,1),(0,3)⟩,false⟩,⟨⟨(0,0),(1,1),(2,0),(1,3)⟩,true⟩,⟨⟨(2,0),(0,0),(1,3),(3,2)⟩,false⟩,⟨⟨(1,1),(0,0),(3,4),(2,2)⟩,true⟩,⟨⟨(1,1),(0,0),(2,2),(1,3)⟩,false⟩,⟨⟨(3,4),(0,0),(0,1),(2,3)⟩,true⟩,⟨⟨(0,0),(3,3),(0,1),(1,4)⟩,true⟩,⟨⟨(0,1),(0,0),(1,4),(2,3)⟩,false⟩,⟨⟨(3,2),(0,0),(1,3),(0,4)⟩,true⟩,⟨⟨(0,0),(1,3),(0,4),(2,2)⟩,false⟩,⟨⟨(1,3),(1,1),(2,0),(0,2)⟩,true⟩,⟨⟨(2,2),(1,1),(1,3),(3,0)⟩,true⟩,⟨⟨(1,1),(1,3),(3,0),(0,2)⟩,false⟩,⟨⟨(0,0),(2,2),(0,4),(1,2)⟩,true⟩,⟨⟨(3,2),(0,0),(0,4),(2,1)⟩,true⟩,⟨⟨(0,0),(0,4),(2,1),(1,2)⟩,false⟩,⟨⟨(0,0),(2,2),(1,2),(3,1)⟩,true⟩,⟨⟨(2,2),(1,2),(3,1),(0,4)⟩,false⟩]⟩
def sc38 : Scene := ⟨(fun i : Cell => (![![(0,0),(10,-8),(-2,8),(0,0),(-10,10)],![(4,-8),(-2,6),(-12,16),(0,12),(12,-16)],![(-6,6),(-18,6),(12,16),(18,-6),(-12,-16)],![(2,10),(0,20),(-20,-6),(0,-20),(20,6)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[⟨(2,2),(0,4),(3,1),(1,3)⟩,⟨(2,0),(0,3),(1,1),(3,2)⟩,⟨(1,1),(3,4),(2,2),(0,3)⟩,⟨(3,2),(1,3),(2,0),(0,4)⟩],⟨(2,2),(0,0),(3,2),(1,0)⟩,[⟨⟨(2,2),(0,0),(1,0),(3,4)⟩,true⟩,⟨⟨(3,2),(2,2),(1,0),(0,3)⟩,true⟩,⟨⟨(2,2),(1,0),(0,3),(3,4)⟩,false⟩,⟨⟨(0,0),(3,2),(1,0),(2,4)⟩,true⟩,⟨⟨(3,2),(1,0),(2,4),(0,3)⟩,false⟩,⟨⟨(3,2),(2,2),(0,3),(1,1)⟩,true⟩,⟨⟨(3,2),(2,2),(1,1),(0,0)⟩,false⟩,⟨⟨(0,0),(2,4),(1,0),(3,3)⟩,true⟩,⟨⟨(1,0),(0,0),(3,3),(3,4)⟩,false⟩,⟨⟨(0,0),(3,3),(3,4),(0,1)⟩,true⟩,⟨⟨(3,3),(3,4),(0,1),(1,0)⟩,false⟩,⟨⟨(0,0),(1,1),(3,2),(0,4)⟩,true⟩,⟨⟨(0,0),(1,1),(0,4),(2,2)⟩,false⟩,⟨⟨(0,0),(3,3),(0,1),(1,4)⟩,true⟩,⟨⟨(2,2),(1,1),(0,4),(1,3)⟩,true⟩,⟨⟨(2,2),(1,1),(1,3),(3,0)⟩,true⟩,⟨⟨(3,4),(0,0),(0,1),(2,3)⟩,true⟩,⟨⟨(0,0),(0,1),(2,3),(1,4)⟩,false⟩,⟨⟨(1,1),(3,2),(0,4),(2,0)⟩,true⟩,⟨⟨(0,4),(1,1),(2,0),(1,3)⟩,false⟩,⟨⟨(0,0),(2,2),(0,4),(3,1)⟩,true⟩,⟨⟨(2,2),(0,4),(3,1),(1,3)⟩,false⟩,⟨⟨(0,0),(3,1),(0,4),(1,2)⟩,true⟩,⟨⟨(1,3),(1,1),(2,0),(0,2)⟩,true⟩,⟨⟨(1,3),(1,1),(0,2),(3,0)⟩,false⟩,⟨⟨(3,2),(0,0),(0,4),(2,1)⟩,true⟩,⟨⟨(0,0),(0,4),(2,1),(1,2)⟩,false⟩]⟩
def sc39 : Scene := ⟨(fun i : Cell => (![![(0,0),(12,-8),(-2,10),(0,0),(-10,8)],![(6,-6),(-4,4),(-14,14),(2,16),(12,-16)],![(-6,8),(-20,4),(12,16),(18,-6),(-10,-16)],![(2,10),(-4,20),(-18,-8),(0,-20),(20,6)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(0,0),(2,2),(3,3),(0,4)⟩,[⟨⟨(2,2),(3,3),(0,4),(2,0)⟩,true⟩,⟨⟨(0,0),(2,2),(0,4),(3,1)⟩,true⟩,⟨⟨(2,2),(0,4),(3,1),(2,0)⟩,false⟩,⟨⟨(2,2),(3,3),(2,0),(1,1)⟩,true⟩,⟨⟨(2,0),(2,2),(1,1),(3,1)⟩,false⟩,⟨⟨(2,2),(1,1),(3,1),(1,3)⟩,true⟩,⟨⟨(1,1),(3,1),(1,3),(2,0)⟩,false⟩,⟨⟨(2,0),(3,1),(1,3),(0,4)⟩,false⟩,⟨⟨(3,3),(0,0),(0,4),(3,2)⟩,true⟩,⟨⟨(0,4),(3,3),(3,2),(2,0)⟩,false⟩,⟨⟨(2,0),(3,3),(3,2),(1,1)⟩,false⟩,⟨⟨(1,1),(2,2),(3,3),(0,3)⟩,true⟩,⟨⟨(3,3),(1,1),(0,3),(3,2)⟩,false⟩,⟨⟨(3,3),(0,0),(3,2),(2,4)⟩,true⟩,⟨⟨(3,2),(3,3),(2,4),(0,3)⟩,false⟩,⟨⟨(1,3),(1,1),(2,0),(0,2)⟩,true⟩,⟨⟨(1,3),(1,1),(0,2),(2,2)⟩,false⟩,⟨⟨(2,2),(0,0),(3,3),(3,4)⟩,true⟩,⟨⟨(3,3),(2,2),(3,4),(0,3)⟩,false⟩,⟨⟨(3,4),(3,3),(0,3),(1,0)⟩,true⟩,⟨⟨(3,3),(0,3),(1,0),(2,4)⟩,false⟩,⟨⟨(0,0),(3,3),(3,4),(0,1)⟩,true⟩,⟨⟨(3,3),(3,4),(0,1),(1,0)⟩,false⟩,⟨⟨(0,0),(3,3),(0,1),(1,4)⟩,true⟩,⟨⟨(0,1),(0,0),(1,4),(3,4)⟩,false⟩,⟨⟨(0,0),(3,1),(0,4),(1,2)⟩,true⟩,⟨⟨(0,4),(0,0),(1,2),(3,2)⟩,false⟩,⟨⟨(2,2),(1,1),(0,2),(3,0)⟩,true⟩,⟨⟨(0,2),(2,2),(3,0),(1,3)⟩,false⟩,⟨⟨(3,4),(0,0),(1,4),(2,3)⟩,true⟩,⟨⟨(1,4),(3,4),(2,3),(0,1)⟩,false⟩,⟨⟨(3,2),(0,0),(1,2),(2,1)⟩,true⟩,⟨⟨(1,2),(3,2),(2,1),(0,4)⟩,false⟩]⟩
def sc40 : Scene := ⟨(fun i : Cell => (![![(0,0),(12,-8),(-2,10),(2,0),(-12,6)],![(6,-4),(-6,2),(-16,12),(4,20),(12,-16)],![(-4,12),(-20,0),(14,14),(20,-6),(-8,-18)],![(2,10),(-8,18),(-18,-10),(2,-20),(20,6)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[⟨(2,2),(3,1),(0,0),(1,3)⟩,⟨(3,2),(0,3),(1,1),(2,4)⟩,⟨(3,4),(0,3),(2,2),(1,0)⟩,⟨(1,1),(2,2),(3,0),(0,3)⟩,⟨(3,2),(2,0),(1,1),(0,4)⟩,⟨(1,3),(0,4),(3,1),(2,0)⟩],⟨(0,0),(2,2),(2,4),(0,4)⟩,[⟨⟨(0,0),(2,2),(0,4),(1,3)⟩,true⟩,⟨⟨(2,2),(2,4),(0,4),(1,1)⟩,true⟩,⟨⟨(0,4),(2,2),(1,1),(1,3)⟩,false⟩,⟨⟨(2,2),(0,0),(2,4),(0,1)⟩,true⟩,⟨⟨(2,2),(1,1),(1,3),(3,0)⟩,true⟩,⟨⟨(1,1),(2,2),(2,4),(0,3)⟩,true⟩,⟨⟨(1,1),(2,2),(0,3),(3,0)⟩,false⟩,⟨⟨(2,4),(2,2),(0,1),(1,0)⟩,true⟩,⟨⟨(2,4),(2,2),(1,0),(0,3)⟩,false⟩,⟨⟨(1,3),(1,1),(0,4),(2,0)⟩,true⟩,⟨⟨(1,3),(1,1),(2,0),(0,2)⟩,true⟩,⟨⟨(1,3),(1,1),(0,2),(3,0)⟩,false⟩,⟨⟨(0,0),(2,4),(0,1),(3,3)⟩,true⟩,⟨⟨(2,4),(0,1),(3,3),(1,0)⟩,false⟩,⟨⟨(2,4),(0,0),(0,4),(3,2)⟩,true⟩,⟨⟨(0,4),(2,4),(3,2),(1,1)⟩,false⟩,⟨⟨(0,0),(3,3),(0,1),(1,4)⟩,true⟩,⟨⟨(2,2),(0,0),(0,1),(2,3)⟩,true⟩,⟨⟨(0,0),(0,1),(2,3),(1,4)⟩,false⟩,⟨⟨(0,0),(1,3),(0,4),(3,1)⟩,true⟩,⟨⟨(1,3),(0,4),(3,1),(2,0)⟩,false⟩,⟨⟨(2,2),(0,0),(2,3),(3,4)⟩,true⟩,⟨⟨(2,3),(2,2),(3,4),(0,1)⟩,false⟩,⟨⟨(0,1),(2,2),(3,4),(1,0)⟩,false⟩,⟨⟨(0,0),(3,1),(0,4),(1,2)⟩,true⟩,⟨⟨(3,2),(0,0),(0,4),(2,1)⟩,true⟩,⟨⟨(0,0),(0,4),(2,1),(1,2)⟩,false⟩]⟩
def sc41 : Scene := ⟨(fun i : Cell => (![![(0,0),(12,-6),(-2,8),(2,-4),(-14,4)],![(6,-8),(-10,-6),(-14,14),(6,18),(14,-14)],![(-8,8),(-20,4),(10,8),(20,-4),(-6,-18)],![(2,4),(-6,20),(-18,-8),(6,-20),(18,8)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(0,0),(2,2),(2,4),(0,4)⟩,[⟨⟨(0,0),(2,2),(0,4),(1,3)⟩,true⟩,⟨⟨(2,2),(0,4),(1,3),(2,4)⟩,false⟩,⟨⟨(1,3),(2,4),(0,4),(2,0)⟩,true⟩,⟨⟨(0,0),(1,3),(0,4),(3,1)⟩,true⟩,⟨⟨(1,3),(0,4),(3,1),(2,0)⟩,false⟩,⟨⟨(2,0),(2,4),(0,4),(1,1)⟩,true⟩,⟨⟨(2,0),(2,4),(1,1),(1,3)⟩,false⟩,⟨⟨(2,4),(0,0),(0,4),(3,2)⟩,true⟩,⟨⟨(0,4),(2,4),(3,2),(1,1)⟩,false⟩,⟨⟨(2,2),(2,4),(1,3),(3,0)⟩,true⟩,⟨⟨(2,4),(1,3),(3,0),(1,1)⟩,false⟩,⟨⟨(1,3),(1,1),(2,0),(0,2)⟩,true⟩,⟨⟨(1,3),(1,1),(0,2),(3,0)⟩,false⟩,⟨⟨(2,2),(0,0),(2,4),(0,1)⟩,true⟩,⟨⟨(2,4),(2,2),(0,1),(1,0)⟩,true⟩,⟨⟨(0,0),(3,1),(0,4),(1,2)⟩,true⟩,⟨⟨(0,4),(0,0),(1,2),(3,2)⟩,false⟩,⟨⟨(2,2),(2,4),(3,0),(0,3)⟩,true⟩,⟨⟨(2,4),(3,0),(0,3),(1,1)⟩,false⟩,⟨⟨(2,2),(2,4),(0,3),(1,0)⟩,false⟩,⟨⟨(3,2),(0,0),(1,2),(2,1)⟩,true⟩,⟨⟨(1,2),(3,2),(2,1),(0,4)⟩,false⟩,⟨⟨(2,2),(0,0),(0,1),(3,4)⟩,true⟩,⟨⟨(0,1),(2,2),(3,4),(1,0)⟩,false⟩,⟨⟨(0,0),(2,4),(0,1),(3,3)⟩,true⟩,⟨⟨(2,4),(0,1),(3,3),(1,0)⟩,false⟩,⟨⟨(3,4),(0,0),(0,1),(2,3)⟩,true⟩,⟨⟨(0,0),(3,3),(0,1),(1,4)⟩,true⟩,⟨⟨(0,1),(0,0),(1,4),(2,3)⟩,false⟩]⟩
def sc42 : Scene := ⟨(fun i : Cell => (![![(0,0),(12,-4),(-4,4),(2,-8),(-14,2)],![(6,-10),(-14,-16),(-14,16),(8,18),(16,-10)],![(-10,6),(-20,6),(8,0),(20,0),(-2,-20)],![(0,-4),(-2,20),(-20,-6),(8,-18),(16,10)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[⟨(0,0),(2,2),(3,4),(1,3)⟩,⟨(3,2),(2,4),(0,0),(1,1)⟩,⟨(3,4),(1,0),(2,2),(0,1)⟩,⟨(1,1),(0,3),(2,4),(3,0)⟩,⟨(1,3),(2,0),(3,1),(0,2)⟩,⟨(3,1),(0,4),(1,2),(2,0)⟩],⟨(0,0),(3,4),(2,4),(0,2)⟩,[⟨⟨(0,0),(3,4),(0,2),(1,3)⟩,true⟩,⟨⟨(3,4),(0,2),(1,3),(2,4)⟩,false⟩,⟨⟨(3,4),(2,4),(1,3),(2,2)⟩,true⟩,⟨⟨(2,4),(1,3),(2,2),(0,2)⟩,false⟩,⟨⟨(2,2),(2,4),(0,2),(3,0)⟩,true⟩,⟨⟨(0,2),(2,2),(3,0),(1,3)⟩,false⟩,⟨⟨(2,4),(0,0),(0,2),(1,1)⟩,true⟩,⟨⟨(0,2),(2,4),(1,1),(3,0)⟩,false⟩,⟨⟨(1,1),(0,0),(0,2),(0,4)⟩,true⟩,⟨⟨(0,0),(0,2),(0,4),(1,3)⟩,false⟩,⟨⟨(0,0),(1,3),(0,4),(3,1)⟩,true⟩,⟨⟨(1,3),(0,4),(3,1),(0,2)⟩,false⟩,⟨⟨(3,4),(0,0),(2,4),(0,1)⟩,true⟩,⟨⟨(2,4),(3,4),(0,1),(2,2)⟩,false⟩,⟨⟨(3,1),(0,2),(0,4),(2,0)⟩,true⟩,⟨⟨(0,2),(0,4),(2,0),(1,1)⟩,false⟩,⟨⟨(0,0),(3,1),(0,4),(1,2)⟩,true⟩,⟨⟨(3,1),(0,4),(1,2),(2,0)⟩,false⟩,⟨⟨(0,0),(2,4),(0,1),(3,3)⟩,true⟩,⟨⟨(0,0),(3,3),(0,1),(1,4)⟩,true⟩,⟨⟨(0,1),(0,0),(1,4),(3,4)⟩,false⟩,⟨⟨(2,4),(2,2),(0,1),(1,0)⟩,true⟩,⟨⟨(0,1),(2,4),(1,0),(3,3)⟩,false⟩,⟨⟨(2,2),(2,4),(3,0),(0,3)⟩,true⟩,⟨⟨(2,2),(2,4),(0,3),(1,0)⟩,false⟩,⟨⟨(3,4),(0,0),(1,4),(2,3)⟩,true⟩,⟨⟨(1,4),(3,4),(2,3),(0,1)⟩,false⟩,⟨⟨(1,1),(0,0),(0,4),(3,2)⟩,true⟩,⟨⟨(0,0),(0,4),(3,2),(1,2)⟩,false⟩,⟨⟨(3,2),(0,0),(1,2),(2,1)⟩,true⟩,⟨⟨(1,2),(3,2),(2,1),(0,4)⟩,false⟩]⟩
def sc43 : Scene := ⟨(fun i : Cell => (![![(0,0),(12,-2),(-2,4),(4,-6),(-14,-2)],![(4,-10),(-10,-16),(-14,14),(8,18),(16,-12)],![(-10,4),(-20,4),(6,0),(20,0),(0,-14)],![(2,0),(-4,20),(-18,-8),(8,-18),(16,12)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(2,4),(0,0),(1,3),(0,2)⟩,[⟨⟨(0,0),(2,4),(1,3),(2,2)⟩,true⟩,⟨⟨(2,2),(0,0),(2,4),(3,3)⟩,true⟩,⟨⟨(2,2),(3,3),(2,4),(1,0)⟩,true⟩,⟨⟨(2,4),(2,2),(1,0),(1,3)⟩,false⟩,⟨⟨(2,4),(1,3),(1,0),(0,3)⟩,true⟩,⟨⟨(1,3),(1,0),(0,3),(2,2)⟩,false⟩,⟨⟨(1,3),(2,4),(0,2),(3,0)⟩,true⟩,⟨⟨(1,3),(2,4),(3,0),(0,3)⟩,false⟩,⟨⟨(1,3),(0,3),(3,0),(2,2)⟩,false⟩,⟨⟨(2,2),(0,0),(3,3),(0,1)⟩,true⟩,⟨⟨(3,3),(2,2),(0,1),(1,0)⟩,false⟩,⟨⟨(2,2),(0,0),(0,1),(1,3)⟩,false⟩,⟨⟨(2,4),(0,0),(0,2),(1,1)⟩,true⟩,⟨⟨(0,2),(2,4),(1,1),(3,0)⟩,false⟩,⟨⟨(1,1),(0,0),(0,2),(2,0)⟩,true⟩,⟨⟨(0,0),(0,2),(2,0),(1,3)⟩,false⟩,⟨⟨(0,0),(1,3),(2,0),(3,1)⟩,true⟩,⟨⟨(1,3),(2,0),(3,1),(0,2)⟩,false⟩,⟨⟨(0,0),(3,1),(2,0),(1,2)⟩,true⟩,⟨⟨(1,1),(0,0),(2,0),(0,4)⟩,true⟩,⟨⟨(0,0),(2,0),(0,4),(1,2)⟩,false⟩,⟨⟨(1,1),(0,0),(0,4),(3,2)⟩,true⟩,⟨⟨(0,0),(3,3),(0,1),(1,4)⟩,true⟩,⟨⟨(0,0),(1,2),(0,4),(2,1)⟩,true⟩,⟨⟨(0,4),(0,0),(2,1),(3,2)⟩,false⟩,⟨⟨(1,3),(0,0),(0,1),(3,4)⟩,true⟩,⟨⟨(0,1),(1,3),(3,4),(2,2)⟩,false⟩,⟨⟨(3,4),(0,0),(0,1),(2,3)⟩,true⟩,⟨⟨(0,0),(0,1),(2,3),(1,4)⟩,false⟩]⟩
def sc44 : Scene := ⟨(fun i : Cell => (![![(0,0),(12,0),(-2,2),(4,-4),(-14,-4)],![(4,-8),(-6,-18),(-16,12),(6,18),(16,-12)],![(-8,2),(-20,0),(6,-2),(20,0),(2,-8)],![(4,2),(-6,20),(-16,-12),(6,-20),(16,12)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[⟨(0,0),(2,4),(1,1),(3,3)⟩,⟨(0,1),(1,0),(2,2),(3,3)⟩,⟨(2,2),(3,4),(1,3),(0,1)⟩,⟨(1,1),(3,0),(2,4),(0,2)⟩],⟨(1,3),(0,0),(2,0),(0,3)⟩,[⟨⟨(0,0),(2,0),(0,3),(1,1)⟩,true⟩,⟨⟨(2,0),(0,3),(1,1),(1,3)⟩,false⟩,⟨⟨(1,3),(1,1),(2,0),(0,2)⟩,true⟩,⟨⟨(1,3),(1,1),(0,2),(0,3)⟩,false⟩,⟨⟨(1,3),(0,0),(0,3),(0,1)⟩,true⟩,⟨⟨(0,0),(1,1),(0,3),(3,3)⟩,true⟩,⟨⟨(0,3),(0,0),(3,3),(0,1)⟩,false⟩,⟨⟨(1,3),(0,1),(0,3),(2,2)⟩,true⟩,⟨⟨(0,1),(0,3),(2,2),(3,3)⟩,false⟩,⟨⟨(0,0),(1,3),(2,0),(3,1)⟩,true⟩,⟨⟨(1,3),(2,0),(3,1),(0,2)⟩,false⟩,⟨⟨(1,1),(0,0),(2,0),(0,4)⟩,true⟩,⟨⟨(0,0),(3,1),(2,0),(1,2)⟩,true⟩,⟨⟨(2,0),(0,0),(1,2),(0,4)⟩,false⟩,⟨⟨(1,3),(0,0),(0,1),(3,4)⟩,true⟩,⟨⟨(0,0),(0,1),(3,4),(3,3)⟩,false⟩,⟨⟨(0,0),(3,3),(3,4),(2,3)⟩,true⟩,⟨⟨(3,3),(3,4),(2,3),(0,1)⟩,false⟩,⟨⟨(1,1),(0,0),(0,4),(3,2)⟩,true⟩,⟨⟨(0,0),(1,2),(0,4),(2,1)⟩,true⟩,⟨⟨(0,4),(0,0),(2,1),(3,2)⟩,false⟩,⟨⟨(0,0),(3,3),(2,3),(1,4)⟩,true⟩,⟨⟨(3,3),(2,3),(1,4),(0,1)⟩,false⟩,⟨⟨(3,3),(1,1),(0,3),(2,4)⟩,true⟩,⟨⟨(1,1),(0,3),(2,4),(0,2)⟩,false⟩,⟨⟨(3,3),(2,4),(0,3),(1,0)⟩,true⟩,⟨⟨(0,3),(3,3),(1,0),(2,2)⟩,false⟩,⟨⟨(0,2),(1,3),(0,3),(3,0)⟩,true⟩,⟨⟨(0,3),(0,2),(3,0),(2,4)⟩,false⟩,⟨⟨(1,3),(0,3),(3,0),(2,2)⟩,false⟩]⟩
def sc45 : Scene := ⟨(fun i : Cell => (![![(0,0),(12,2),(-2,2),(6,-4),(-14,-4)],![(6,-8),(-6,-20),(-16,12),(6,20),(16,-12)],![(-8,2),(-20,0),(8,-4),(20,0),(4,-4)],![(6,2),(-6,18),(-16,-12),(6,-18),(16,12)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(0,0),(1,1),(3,1),(1,0)⟩,[⟨⟨(1,1),(3,1),(1,0),(2,4)⟩,true⟩,⟨⟨(3,1),(0,0),(1,0),(0,3)⟩,true⟩,⟨⟨(1,0),(3,1),(0,3),(2,4)⟩,false⟩,⟨⟨(3,1),(0,0),(0,3),(3,0)⟩,true⟩,⟨⟨(0,3),(3,1),(3,0),(2,4)⟩,false⟩,⟨⟨(2,4),(1,1),(3,1),(0,2)⟩,true⟩,⟨⟨(3,1),(2,4),(0,2),(3,0)⟩,false⟩,⟨⟨(3,1),(0,0),(3,0),(1,3)⟩,true⟩,⟨⟨(3,0),(3,1),(1,3),(0,2)⟩,false⟩,⟨⟨(3,0),(0,0),(0,3),(2,2)⟩,true⟩,⟨⟨(3,0),(0,0),(2,2),(1,3)⟩,false⟩,⟨⟨(0,0),(0,3),(2,2),(1,0)⟩,false⟩,⟨⟨(0,0),(1,1),(1,0),(3,3)⟩,true⟩,⟨⟨(1,0),(0,0),(3,3),(2,2)⟩,false⟩,⟨⟨(1,1),(1,0),(3,3),(2,4)⟩,false⟩,⟨⟨(0,0),(2,2),(1,3),(2,3)⟩,true⟩,⟨⟨(0,0),(2,2),(2,3),(3,3)⟩,false⟩,⟨⟨(2,3),(2,2),(1,3),(0,1)⟩,true⟩,⟨⟨(2,3),(2,2),(0,1),(3,3)⟩,false⟩,⟨⟨(0,0),(3,3),(2,3),(1,4)⟩,true⟩,⟨⟨(3,3),(2,3),(1,4),(0,1)⟩,false⟩,⟨⟨(1,1),(0,0),(3,1),(2,0)⟩,true⟩,⟨⟨(3,1),(1,1),(2,0),(0,2)⟩,false⟩,⟨⟨(0,0),(3,1),(2,0),(1,2)⟩,true⟩,⟨⟨(2,0),(0,0),(1,2),(1,1)⟩,false⟩,⟨⟨(1,1),(0,0),(1,2),(0,4)⟩,true⟩,⟨⟨(1,2),(1,1),(0,4),(2,0)⟩,false⟩,⟨⟨(0,0),(1,2),(0,4),(2,1)⟩,true⟩,⟨⟨(0,4),(0,0),(2,1),(1,1)⟩,false⟩,⟨⟨(1,1),(0,0),(2,1),(3,2)⟩,true⟩,⟨⟨(2,1),(1,1),(3,2),(0,4)⟩,false⟩,⟨⟨(0,0),(2,3),(1,3),(3,4)⟩,true⟩,⟨⟨(2,3),(1,3),(3,4),(0,1)⟩,false⟩]⟩
def sc46 : Scene := ⟨(fun i : Cell => (![![(0,0),(12,3),(-1,1),(7,-3),(-14,-4)],![(7,-7),(-5,-20),(-17,11),(5,20),(17,-11)],![(-8,1),(-20,-1),(9,-5),(20,1),(5,-2)],![(7,2),(-7,18),(-16,-13),(7,-18),(16,13)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[⟨(3,3),(0,1),(2,2),(1,4)⟩,⟨(2,2),(1,3),(0,1),(3,0)⟩,⟨(3,0),(0,2),(2,4),(1,3)⟩,⟨(1,1),(2,4),(3,3),(0,2)⟩],⟨(3,3),(0,0),(2,3),(0,2)⟩,[⟨⟨(2,3),(3,3),(0,2),(2,4)⟩,true⟩,⟨⟨(2,3),(3,3),(2,4),(1,0)⟩,true⟩,⟨⟨(2,4),(2,3),(1,0),(0,3)⟩,true⟩,⟨⟨(2,3),(1,0),(0,3),(2,2)⟩,true⟩,⟨⟨(2,3),(1,0),(2,2),(3,3)⟩,false⟩,⟨⟨(2,3),(3,3),(2,2),(0,0)⟩,false⟩,⟨⟨(0,0),(2,3),(0,2),(3,0)⟩,true⟩,⟨⟨(2,3),(0,2),(3,0),(2,4)⟩,false⟩,⟨⟨(2,3),(2,4),(3,0),(0,3)⟩,false⟩,⟨⟨(2,3),(0,3),(3,0),(2,2)⟩,false⟩,⟨⟨(2,2),(0,0),(3,3),(1,4)⟩,true⟩,⟨⟨(2,2),(0,0),(1,4),(2,3)⟩,false⟩,⟨⟨(2,2),(2,3),(1,4),(3,0)⟩,false⟩,⟨⟨(0,0),(3,0),(0,2),(1,3)⟩,true⟩,⟨⟨(0,0),(3,0),(1,3),(2,3)⟩,false⟩,⟨⟨(2,3),(3,0),(1,3),(1,4)⟩,false⟩,⟨⟨(3,0),(0,2),(1,3),(2,4)⟩,false⟩,⟨⟨(1,3),(2,3),(1,4),(0,1)⟩,true⟩,⟨⟨(1,4),(1,3),(0,1),(3,0)⟩,false⟩,⟨⟨(1,4),(3,0),(0,1),(2,2)⟩,false⟩,⟨⟨(3,3),(0,0),(0,2),(2,0)⟩,true⟩,⟨⟨(3,3),(0,0),(2,0),(1,1)⟩,true⟩,⟨⟨(2,0),(3,3),(1,1),(0,2)⟩,false⟩,⟨⟨(0,0),(1,3),(0,2),(3,1)⟩,true⟩,⟨⟨(0,2),(0,0),(3,1),(2,0)⟩,false⟩,⟨⟨(0,0),(3,1),(2,0),(1,2)⟩,true⟩,⟨⟨(1,1),(0,0),(2,0),(0,4)⟩,true⟩,⟨⟨(0,0),(2,0),(0,4),(1,2)⟩,false⟩,⟨⟨(0,0),(1,2),(0,4),(2,1)⟩,true⟩,⟨⟨(1,1),(0,0),(0,4),(3,2)⟩,true⟩,⟨⟨(0,0),(0,4),(3,2),(2,1)⟩,false⟩,⟨⟨(0,0),(2,3),(1,3),(3,4)⟩,true⟩,⟨⟨(2,3),(1,3),(3,4),(0,1)⟩,false⟩]⟩
def sc47 : Scene := ⟨(fun i : Cell => (![![(0,0),(12,4),(0,0),(8,-2),(-14,-4)],![(8,-6),(-4,-20),(-18,10),(4,20),(18,-10)],![(-8,0),(-20,-2),(10,-6),(20,2),(6,0)],![(8,2),(-8,18),(-16,-14),(8,-18),(16,14)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(3,3),(0,0),(1,3),(2,0)⟩,[⟨⟨(0,0),(3,3),(1,3),(0,1)⟩,true⟩,⟨⟨(3,3),(1,3),(0,1),(2,2)⟩,true⟩,⟨⟨(0,0),(3,3),(0,1),(1,4)⟩,true⟩,⟨⟨(3,3),(0,1),(1,4),(2,2)⟩,false⟩,⟨⟨(0,0),(1,4),(0,1),(2,3)⟩,true⟩,⟨⟨(0,1),(0,0),(2,3),(1,3)⟩,false⟩,⟨⟨(1,3),(3,3),(2,0),(0,2)⟩,true⟩,⟨⟨(1,3),(3,3),(0,2),(2,4)⟩,true⟩,⟨⟨(1,3),(3,3),(2,4),(2,2)⟩,false⟩,⟨⟨(0,0),(1,3),(2,0),(3,1)⟩,true⟩,⟨⟨(1,3),(2,0),(3,1),(0,2)⟩,false⟩,⟨⟨(3,3),(0,0),(2,0),(1,1)⟩,true⟩,⟨⟨(2,0),(3,3),(1,1),(0,2)⟩,false⟩,⟨⟨(0,0),(3,1),(2,0),(1,2)⟩,true⟩,⟨⟨(2,0),(0,0),(1,2),(1,1)⟩,false⟩,⟨⟨(2,2),(2,4),(1,3),(3,0)⟩,true⟩,⟨⟨(1,3),(2,2),(3,0),(0,1)⟩,false⟩,⟨⟨(0,0),(2,3),(1,3),(3,4)⟩,true⟩,⟨⟨(2,3),(1,3),(3,4),(0,1)⟩,false⟩,⟨⟨(1,1),(0,0),(1,2),(2,1)⟩,true⟩,⟨⟨(1,2),(1,1),(2,1),(0,4)⟩,true⟩,⟨⟨(1,2),(1,1),(0,4),(2,0)⟩,false⟩,⟨⟨(2,2),(2,4),(3,0),(0,3)⟩,true⟩,⟨⟨(1,1),(0,0),(2,1),(3,2)⟩,true⟩,⟨⟨(2,1),(1,1),(3,2),(0,4)⟩,false⟩,⟨⟨(2,2),(3,3),(2,4),(1,0)⟩,true⟩,⟨⟨(2,4),(2,2),(1,0),(0,3)⟩,false⟩]⟩
def sc48 : Scene := ⟨(fun i : Cell => (![![(0,0),(12,6),(0,0),(8,-4),(-14,-6)],![(8,-6),(-4,-20),(-18,10),(2,20),(18,-6)],![(-8,-2),(-20,-2),(12,-10),(18,6),(4,2)],![(10,0),(-10,18),(-14,-14),(6,-18),(12,16)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(3,3),(0,0),(1,3),(2,0)⟩,[⟨⟨(0,0),(3,3),(1,3),(2,2)⟩,true⟩,⟨⟨(2,2),(3,3),(1,3),(1,0)⟩,true⟩,⟨⟨(3,3),(1,3),(1,0),(2,0)⟩,false⟩,⟨⟨(1,3),(2,2),(1,0),(0,3)⟩,true⟩,⟨⟨(1,3),(2,2),(0,3),(0,0)⟩,false⟩,⟨⟨(1,3),(1,0),(2,0),(0,2)⟩,true⟩,⟨⟨(1,0),(2,0),(0,2),(3,3)⟩,false⟩,⟨⟨(1,3),(1,0),(0,2),(2,4)⟩,true⟩,⟨⟨(1,0),(0,2),(2,4),(3,3)⟩,false⟩,⟨⟨(1,3),(1,0),(2,4),(0,3)⟩,false⟩,⟨⟨(1,3),(0,0),(0,3),(3,0)⟩,true⟩,⟨⟨(0,3),(1,3),(3,0),(2,4)⟩,false⟩,⟨⟨(0,0),(0,3),(3,0),(2,2)⟩,false⟩,⟨⟨(1,3),(0,0),(3,0),(0,1)⟩,true⟩,⟨⟨(0,0),(3,0),(0,1),(2,2)⟩,false⟩,⟨⟨(0,0),(1,3),(2,0),(3,1)⟩,true⟩,⟨⟨(1,3),(2,0),(3,1),(0,2)⟩,false⟩,⟨⟨(0,0),(2,2),(0,1),(1,4)⟩,true⟩,⟨⟨(0,0),(2,2),(1,4),(3,3)⟩,false⟩,⟨⟨(3,3),(0,0),(2,0),(1,1)⟩,true⟩,⟨⟨(2,0),(3,3),(1,1),(0,2)⟩,false⟩,⟨⟨(1,3),(0,0),(0,1),(3,4)⟩,true⟩,⟨⟨(1,1),(0,0),(2,0),(0,4)⟩,true⟩,⟨⟨(0,0),(2,0),(0,4),(3,1)⟩,false⟩,⟨⟨(0,0),(3,1),(0,4),(1,2)⟩,true⟩,⟨⟨(3,1),(0,4),(1,2),(2,0)⟩,false⟩,⟨⟨(0,0),(1,4),(0,1),(2,3)⟩,true⟩,⟨⟨(0,1),(0,0),(2,3),(3,4)⟩,false⟩,⟨⟨(1,1),(0,0),(0,4),(3,2)⟩,true⟩,⟨⟨(0,0),(1,2),(0,4),(2,1)⟩,true⟩,⟨⟨(0,4),(0,0),(2,1),(3,2)⟩,false⟩]⟩
def sc49 : Scene := ⟨(fun i : Cell => (![![(0,0),(10,8),(0,-2),(10,-4),(-14,-6)],![(6,-6),(-6,-20),(-18,8),(0,20),(20,-2)],![(-8,-4),(-20,-4),(16,-12),(18,8),(4,4)],![(12,-2),(-12,16),(-14,-14),(6,-20),(10,18)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[⟨(3,3),(1,4),(0,0),(2,2)⟩,⟨(2,2),(0,1),(1,4),(3,0)⟩,⟨(1,3),(3,0),(2,4),(0,1)⟩,⟨(1,3),(0,2),(2,4),(3,1)⟩,⟨(3,3),(2,4),(1,0),(0,2)⟩,⟨(1,1),(0,2),(3,3),(2,0)⟩],⟨(0,0),(2,2),(3,3),(3,1)⟩,[⟨⟨(0,0),(2,2),(3,1),(0,1)⟩,true⟩,⟨⟨(2,2),(3,1),(0,1),(0,3)⟩,true⟩,⟨⟨(0,1),(2,2),(0,3),(3,0)⟩,true⟩,⟨⟨(3,1),(0,1),(0,3),(2,4)⟩,true⟩,⟨⟨(0,1),(0,3),(2,4),(3,0)⟩,false⟩,⟨⟨(2,2),(3,3),(3,1),(1,0)⟩,true⟩,⟨⟨(3,1),(2,2),(1,0),(0,3)⟩,false⟩,⟨⟨(3,1),(0,3),(1,0),(2,4)⟩,false⟩,⟨⟨(0,0),(2,2),(0,1),(1,4)⟩,true⟩,⟨⟨(2,2),(0,1),(1,4),(3,0)⟩,false⟩,⟨⟨(3,3),(3,1),(1,0),(0,2)⟩,true⟩,⟨⟨(3,1),(1,0),(0,2),(2,4)⟩,false⟩,⟨⟨(3,1),(0,0),(0,1),(1,3)⟩,true⟩,⟨⟨(0,1),(3,1),(1,3),(2,4)⟩,false⟩,⟨⟨(3,3),(0,0),(3,1),(2,0)⟩,true⟩,⟨⟨(3,1),(3,3),(2,0),(0,2)⟩,false⟩,⟨⟨(1,3),(0,0),(0,1),(3,4)⟩,true⟩,⟨⟨(0,0),(0,1),(3,4),(1,4)⟩,false⟩,⟨⟨(3,3),(0,0),(2,0),(1,1)⟩,true⟩,⟨⟨(0,0),(3,1),(2,0),(1,2)⟩,true⟩,⟨⟨(0,0),(1,2),(2,0),(2,1)⟩,true⟩,⟨⟨(2,0),(0,0),(2,1),(1,1)⟩,false⟩,⟨⟨(1,1),(2,1),(2,0),(0,4)⟩,true⟩,⟨⟨(2,1),(2,0),(0,4),(1,2)⟩,false⟩,⟨⟨(3,4),(0,0),(1,4),(2,3)⟩,true⟩,⟨⟨(1,4),(3,4),(2,3),(0,1)⟩,false⟩,⟨⟨(1,1),(0,0),(2,1),(3,2)⟩,true⟩,⟨⟨(2,1),(1,1),(3,2),(0,4)⟩,false⟩]⟩
def sc50 : Scene := ⟨(fun i : Cell => (![![(0,0),(10,10),(-4,0),(8,-2),(-12,-8)],![(2,-2),(-2,-20),(-20,4),(2,20),(20,-4)],![(-10,-2),(-18,-6),(14,-14),(18,6),(-2,12)],![(10,2),(-14,14),(-12,-16),(2,-12),(12,16)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[],⟨(0,0),(3,3),(3,1),(1,3)⟩,[⟨⟨(0,0),(3,3),(1,3),(2,2)⟩,true⟩,⟨⟨(3,3),(1,3),(2,2),(3,1)⟩,false⟩,⟨⟨(2,2),(3,1),(1,3),(2,4)⟩,true⟩,⟨⟨(2,2),(3,1),(2,4),(3,3)⟩,false⟩,⟨⟨(2,4),(3,3),(3,1),(0,2)⟩,true⟩,⟨⟨(2,2),(3,3),(2,4),(1,0)⟩,true⟩,⟨⟨(3,3),(2,4),(1,0),(0,2)⟩,false⟩,⟨⟨(0,0),(2,2),(1,3),(0,1)⟩,true⟩,⟨⟨(2,2),(1,3),(0,1),(2,4)⟩,false⟩,⟨⟨(2,2),(2,4),(0,1),(1,0)⟩,false⟩,⟨⟨(3,3),(0,0),(3,1),(0,4)⟩,true⟩,⟨⟨(3,1),(3,3),(0,4),(2,0)⟩,true⟩,⟨⟨(3,1),(3,3),(2,0),(0,2)⟩,false⟩,⟨⟨(3,3),(0,0),(0,4),(1,1)⟩,true⟩,⟨⟨(0,4),(3,3),(1,1),(2,0)⟩,false⟩,⟨⟨(0,0),(3,1),(0,4),(1,2)⟩,true⟩,⟨⟨(3,1),(0,4),(1,2),(2,0)⟩,false⟩,⟨⟨(1,1),(0,0),(0,4),(3,2)⟩,true⟩,⟨⟨(0,0),(0,4),(3,2),(1,2)⟩,false⟩,⟨⟨(0,1),(2,2),(1,0),(3,0)⟩,true⟩,⟨⟨(1,0),(0,1),(3,0),(2,4)⟩,false⟩,⟨⟨(0,0),(2,2),(0,1),(1,4)⟩,true⟩,⟨⟨(2,2),(0,1),(1,4),(3,0)⟩,false⟩,⟨⟨(1,3),(0,0),(0,1),(3,4)⟩,true⟩,⟨⟨(3,2),(0,0),(1,2),(2,1)⟩,true⟩,⟨⟨(1,2),(3,2),(2,1),(0,4)⟩,false⟩,⟨⟨(0,0),(1,4),(0,1),(2,3)⟩,true⟩,⟨⟨(0,1),(0,0),(2,3),(3,4)⟩,false⟩,⟨⟨(2,2),(1,0),(3,0),(0,3)⟩,true⟩,⟨⟨(1,0),(3,0),(0,3),(2,4)⟩,false⟩]⟩
def sc51 : Scene := ⟨(fun i : Cell => (![![(0,0),(8,12),(-8,2),(6,0),(-10,-8)],![(-2,2),(0,-20),(-20,2),(4,20),(18,-8)],![(-12,0),(-18,-10),(12,-16),(20,4),(-6,18)],![(10,6),(-16,12),(-10,-18),(-4,-6),(14,14)]] : Fin 4 → Fin 5 → ℤ × ℤ) i.1 i.2),[⟨(0,0),(3,3),(1,1),(2,2)⟩,⟨(2,2),(3,0),(1,4),(0,3)⟩,⟨(1,4),(0,1),(2,3),(3,0)⟩,⟨(3,1),(1,3),(0,0),(2,4)⟩,⟨(2,4),(0,2),(3,1),(1,0)⟩,⟨(1,1),(2,0),(3,3),(0,4)⟩],⟨(1,1),(0,0),(2,2),(2,4)⟩,[⟨⟨(1,1),(0,0),(2,4),(2,0)⟩,true⟩,⟨⟨(2,4),(1,1),(2,0),(2,2)⟩,false⟩,⟨⟨(2,4),(2,2),(2,0),(1,0)⟩,true⟩,⟨⟨(2,2),(1,1),(2,0),(3,3)⟩,true⟩,⟨⟨(2,0),(2,2),(3,3),(1,0)⟩,false⟩,⟨⟨(0,0),(2,4),(2,0),(3,1)⟩,true⟩,⟨⟨(2,4),(2,0),(3,1),(1,0)⟩,false⟩,⟨⟨(0,0),(2,2),(2,4),(3,0)⟩,true⟩,⟨⟨(3,1),(1,0),(2,0),(0,2)⟩,true⟩,⟨⟨(1,0),(2,0),(0,2),(3,3)⟩,false⟩,⟨⟨(2,2),(2,4),(3,0),(0,3)⟩,true⟩,⟨⟨(2,2),(2,4),(0,3),(1,0)⟩,false⟩,⟨⟨(0,0),(2,2),(3,0),(1,4)⟩,true⟩,⟨⟨(2,2),(3,0),(1,4),(0,3)⟩,false⟩,⟨⟨(2,4),(0,0),(3,0),(0,1)⟩,true⟩,⟨⟨(0,0),(3,0),(0,1),(1,4)⟩,false⟩,⟨⟨(1,1),(0,0),(2,0),(0,4)⟩,true⟩,⟨⟨(2,0),(1,1),(0,4),(3,3)⟩,false⟩,⟨⟨(0,0),(1,4),(0,1),(2,3)⟩,true⟩,⟨⟨(1,4),(0,1),(2,3),(3,0)⟩,false⟩,⟨⟨(2,4),(0,0),(0,1),(1,3)⟩,true⟩,⟨⟨(0,0),(0,1),(1,3),(2,3)⟩,false⟩,⟨⟨(0,0),(3,1),(2,0),(1,2)⟩,true⟩,⟨⟨(2,0),(0,0),(1,2),(0,4)⟩,false⟩,⟨⟨(0,0),(1,2),(0,4),(2,1)⟩,true⟩,⟨⟨(0,4),(0,0),(2,1),(1,1)⟩,false⟩,⟨⟨(0,0),(2,3),(1,3),(3,4)⟩,true⟩,⟨⟨(2,3),(1,3),(3,4),(0,1)⟩,false⟩,⟨⟨(1,1),(0,0),(2,1),(3,2)⟩,true⟩,⟨⟨(2,1),(1,1),(3,2),(0,4)⟩,false⟩]⟩
set_option maxHeartbeats 0 in
def rest : List Scene := [sc1, sc2, sc3, sc4, sc5, sc6, sc7, sc8, sc9, sc10, sc11, sc12, sc13, sc14, sc15, sc16, sc17, sc18, sc19, sc20, sc21, sc22, sc23, sc24, sc25, sc26, sc27, sc28, sc29, sc30, sc31, sc32, sc33, sc34, sc35, sc36, sc37, sc38, sc39, sc40, sc41, sc42, sc43, sc44, sc45, sc46, sc47, sc48, sc49, sc50, sc51]
private def checksPrefix (l : Tri) (p : Frame) : List Scene → Bool
  | [] => true
  | u :: us => approved l p u && checksPrefix (run l u.steps) u.target us

private def runMany (l : Tri) : List Scene → Tri
  | [] => l
  | u :: us => runMany (run l u.steps) us

private def lastFrame (p : Frame) : List Scene → Frame
  | [] => p
  | u :: us => lastFrame u.target us

private theorem checks_append (l : Tri) (p : Frame) (pre : List Scene) (s : Scene) (us : List Scene) :
    checksPrefix l p pre = true →
    checks (runMany l pre) (lastFrame p pre) s us = true →
    match pre with
    | [] => checks l p s us = true
    | a :: as => checks l p a (as ++ s :: us) = true := by
  induction pre generalizing l p with
  | nil => intro _ h; exact h
  | cons a as ih =>
    intro hpre hrest
    simp only [checksPrefix, Bool.and_eq_true] at hpre
    simp only [runMany, lastFrame] at hrest
    have hsub := ih (run l a.steps) a.target hpre.2 hrest
    cases as with
    | nil =>
      simp only [List.nil_append, checks, Bool.and_eq_true]
      exact ⟨hpre.1, hsub⟩
    | cons b bs =>
      simp only [List.cons_append, checks, Bool.and_eq_true]
      exact ⟨hpre.1, hsub⟩

private def seg0 : List Scene := [first, sc1, sc2, sc3, sc4, sc5, sc6, sc7, sc8]
private def seg1 : List Scene := [sc9, sc10, sc11, sc12, sc13, sc14, sc15, sc16, sc17]
private def seg2 : List Scene := [sc18, sc19, sc20, sc21, sc22, sc23, sc24, sc25, sc26]
private def seg3 : List Scene := [sc27, sc28, sc29, sc30, sc31, sc32, sc33, sc34, sc35]
private def seg4 : List Scene := [sc36, sc37, sc38, sc39, sc40, sc41, sc42, sc43, sc44]
private def seg5_tail : List Scene := [sc46, sc47, sc48, sc49, sc50, sc51]

private def t1 : Tri := runMany page seg0
private def t2 : Tri := runMany t1 seg1
private def t3 : Tri := runMany t2 seg2
private def t4 : Tri := runMany t3 seg3
private def t5 : Tri := runMany t4 seg4

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private def chk0 : checksPrefix page initial seg0 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private def chk1 : checksPrefix t1 sc8.target seg1 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private def chk2 : checksPrefix t2 sc17.target seg2 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private def chk3 : checksPrefix t3 sc26.target seg3 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private def chk4 : checksPrefix t4 sc35.target seg4 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private def chk5 : checks t5 sc44.target sc45 seg5_tail = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem certified : checks page initial first rest = true :=
  checks_append page initial seg0 sc9 (sc10 :: sc11 :: sc12 :: sc13 :: sc14 :: sc15 :: sc16 :: sc17 :: sc18 :: sc19 :: sc20 :: sc21 :: sc22 :: sc23 :: sc24 :: sc25 :: sc26 :: sc27 :: sc28 :: sc29 :: sc30 :: sc31 :: sc32 :: sc33 :: sc34 :: sc35 :: sc36 :: sc37 :: sc38 :: sc39 :: sc40 :: sc41 :: sc42 :: sc43 :: sc44 :: sc45 :: seg5_tail) chk0
    (checks_append t1 sc8.target seg1 sc18 (sc19 :: sc20 :: sc21 :: sc22 :: sc23 :: sc24 :: sc25 :: sc26 :: sc27 :: sc28 :: sc29 :: sc30 :: sc31 :: sc32 :: sc33 :: sc34 :: sc35 :: sc36 :: sc37 :: sc38 :: sc39 :: sc40 :: sc41 :: sc42 :: sc43 :: sc44 :: sc45 :: seg5_tail) chk1
      (checks_append t2 sc17.target seg2 sc27 (sc28 :: sc29 :: sc30 :: sc31 :: sc32 :: sc33 :: sc34 :: sc35 :: sc36 :: sc37 :: sc38 :: sc39 :: sc40 :: sc41 :: sc42 :: sc43 :: sc44 :: sc45 :: seg5_tail) chk2
        (checks_append t3 sc26.target seg3 sc36 (sc37 :: sc38 :: sc39 :: sc40 :: sc41 :: sc42 :: sc43 :: sc44 :: sc45 :: seg5_tail) chk3
          (checks_append t4 sc35.target seg4 sc45 seg5_tail chk4 chk5))))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def path19 := film initial first rest
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def braid19 := traceSet path19
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem verified : Ends braid19 := bridge certified (by rfl) (by rfl)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem toPlane : Nonempty (X ≃ₜ ↥(braid19ᶜ)) := by
  obtain ⟨E,ht,hg⟩ := verified
  exact ⟨ClosedBraid.close _ E ht hg⟩

end Cones
namespace ClosedBraid
open Topology Real BraidChart
open scoped unitInterval
noncomputable section
variable {S T U : Set (Circle × ℂ)}

lemma Isotopic.refl (S : Set (Circle × ℂ)) : Isotopic S S :=
  ⟨Homeomorph.refl _,fun _ => rfl,fun _ => Iff.rfl,0,fun _ _ => rfl⟩

lemma Isotopic.symm (h : Isotopic S T) : Isotopic T S := by
  obtain ⟨H,h₁,h₂,R,h₃⟩ := h
  exact ⟨H.symm,fun z => by simpa using (h₁ (H.symm z)).symm,
    fun z => by simpa using (h₂ (H.symm z)).symm,
    R,fun z hz => H.symm_apply_eq.mpr (h₃ z hz).symm⟩

lemma Isotopic.trans (h : Isotopic S T) (k : Isotopic T U) : Isotopic S U := by
  obtain ⟨H,a,b,c⟩ := h
  obtain ⟨G,d,e,f⟩ := k
  exact ⟨H.trans G,fun z => (d _).trans (a z),fun z => (b z).trans (e _),Fiber.stable_comp c f⟩

variable {J : Type} [Fintype J] {x y : Config J}

omit [Fintype J] in
lemma unwrap_loop (p : Path x x) : ∃ f : C(Circle,Config J), ∀ t, f (tick t) = p t := by
  let t : C(I,Circle) := ⟨tick,tick_cont⟩
  have ht : IsQuotientMap t := tick_cont.isClosedMap.isQuotientMap tick_cont tick_surj
  let g : C(I,Config J) := ⟨p,p.continuous⟩
  have hg : FactorsThrough g t := by
    intro s u h
    change p s = p u
    rcases tick_kernel h with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all
  exact ⟨ht.lift g hg,fun s => DFunLike.congr_fun (ht.lift_comp g hg) s⟩

lemma shift {p : Path x x} {q : Path y y} (a : ℝ) (f : C(Circle,Config J))
    (h : ∀ t, f (tick t) = p t) (k : ∀ t, f (tick t * angle a) = q t) :
    Isotopic (strands p) (strands q) := by
  let g (s : I) (u : Circle) := (f (u * angle (s.val * a))).val
  have hm : Fiber.Moves (g 0) (g 1) := by
    apply Fiber.moves_path
    · intro i
      unfold g
      exact (continuous_apply i).comp (continuous_subtype_val.comp (f.continuous.comp (continuous_snd.mul (continuous_angle.comp (continuous_subtype_val.comp continuous_fst |>.mul continuous_const)) )))
    · exact fun s u => (f _).property
  have hp : graph (g 0) = strands p := graph_eq p _ fun t => by
    simp only [g,show (0:I).val = 0 by rfl,zero_mul,show angle 0 = 1 from tick_zero,mul_one,h]
  have hq : graph (g 1) = strands q := graph_eq q _ fun t => by
    simp only [g,show (1:I).val = 1 by rfl,one_mul,k]
  rw [← hp,← hq]
  exact by_moves hm

lemma cycle (p : Path x y) (q : Path y x) :
    Isotopic (strands (p.trans q)) (strands (q.trans p)) := by
  obtain ⟨f,h⟩ := unwrap_loop (p.trans q)
  refine shift (1/2) f h ?_
  intro t
  have he (s : I) (hs : s.val = t.val + 1/2 ∨ s.val = t.val - 1/2) :
      tick t * angle (1/2) = tick s := by
    unfold tick angle
    rw [← Circle.exp_add,Circle.exp_eq_exp]
    rcases hs with he|he
    · exact ⟨0,by rw [he];push_cast;ring⟩
    · exact ⟨1,by rw [he];push_cast;ring⟩
  rcases le_or_gt t.val (1/2) with h₀|h₀
  · let s : I := ⟨t.val+1/2,by constructor <;> linarith [t.property.1]⟩
    rw [he s (.inl rfl),h,Path.trans_apply,Path.trans_apply,dif_pos h₀]
    have ht : s.val = t.val+1/2 := rfl
    split
    · rename_i hs
      have e : t = 0 := Subtype.ext (by change t.val = 0;linarith [t.property.1])
      have e₁ : ∀ h, (⟨2*s.val,h⟩ : I) = 1 := fun _ => Subtype.ext (by
        change 2*s.val = 1;linarith [t.property.1])
      simp [e₁,e]
    · exact congrArg q (Subtype.ext (by dsimp only;linarith))
  · let s : I := ⟨t.val-1/2,by constructor <;> linarith [t.property.2]⟩
    have ht : s.val = t.val-1/2 := rfl
    have hs : s.val ≤ 1/2 := by linarith [t.property.2]
    rw [he s (.inr rfl),h,Path.trans_apply,Path.trans_apply,dif_pos hs,dif_neg h₀.not_ge]
    exact congrArg p (Subtype.ext (by dsimp only;linarith))

end
end ClosedBraid

namespace Letters
open BraidChart ClosedBraid
open scoped unitInterval

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
structure Edge where
  height : ℕ
  dest : ℕ
  deriving DecidableEq, Repr
set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
abbrev Word := List Edge

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
def rank {n : ℕ} (p : ℕ) (i : Fin n) : ℕ :=
  ((p / 32^i.val) % 32) * n + i.val

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
lemma rank_inj {n : ℕ} (p : ℕ) : Injective (rank (n:=n) p) := by
  have e (i : Fin n) : rank p i % n = i.val := by
    rw [rank,Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt]
  exact fun i j h => Fin.ext (by rw [← e i,h,e])

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
def tab (w : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | m+1, f => (f 0 % 2^w) ||| (tab w m (fun i => f (i+1)) <<< w)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
lemma tab_bit {w m i j : ℕ} (hi : i < m) (hj : j < w) (f : ℕ → ℕ) :
    (tab w m f).testBit (w*i+j) = (f i).testBit j := by
  induction m generalizing i f with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero => simp [tab,Nat.testBit_shiftLeft,hj,hj.not_ge]
    | succ i =>
      have hx : w ≤ w*(i+1)+j := by rw [Nat.mul_succ];omega
      have he : w*(i+1)+j-w = w*i+j := by rw [Nat.mul_succ];omega
      rw [tab,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
        decide_eq_false hx.not_gt,decide_eq_true hx,he]
      simpa using ih (i:=i) (by omega) (fun i => f (i+1))

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
def bits (p i : ℕ) := p / 32^i % 32
set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
def mult (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (mult w k <<< w) + 1

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
def fillBits (w n z : ℕ) := mult w n * (z % 2^w)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
lemma filled (w n z : ℕ) : fillBits w n z = tab w n (fun _ => z) := by
  unfold fillBits
  induction n with
  | zero => simp [tab,mult]
  | succ n ih =>
    rw [tab,mult,Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt z (Nat.two_pow_pos w)),← ih,
        Nat.shiftLeft_eq,Nat.shiftLeft_eq]
    ring

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
def hor (n p : ℕ) := fillBits (5*n) n p
set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
def ver (n p : ℕ) := tab (5*n) n (fun i => fillBits 5 n (bits p i))
set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
def mask (n : ℕ) := tab (5*n) n (fun _ => tab 5 n (fun _ => 1))
set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
def init (n : ℕ) := tab (5*n) n (fun i => tab 5 n (fun j => if i < j then 1 else 0))
set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
def idx {n : ℕ} (i j : Fin n) := 5*n*i.val + 5*j.val
set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
lemma hor_bit {n : ℕ} (p : ℕ) (i j : Fin n) {b : ℕ} (h : b < 5) :
    (hor n p).testBit (b+idx i j) = (bits p j.val).testBit b := by
  rw [show b+idx i j = 5*n*i.val + (5*j.val+b) by unfold idx;omega,hor,filled,
     tab_bit i.isLt (by omega),bits]
  rw [show 32^j.val = 2^(5*j.val) by rw [pow_mul];rfl,show 32 = 2^5 by rfl,
    Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  simp [h,Nat.add_comm]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
lemma ver_bit {n : ℕ} (p : ℕ) (i j : Fin n) {b : ℕ} (h : b < 5) :
    (ver n p).testBit (b+idx i j) = (bits p i.val).testBit b := by
  rw [show b+idx i j = 5*n*i.val + (5*j.val+b) by unfold idx;omega,ver,
     tab_bit i.isLt (by omega),filled,tab_bit j.isLt h]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
lemma mask_bit {n : ℕ} (i j : Fin n) : (mask n).testBit (idx i j) = true := by
  rw [mask,idx,tab_bit i.isLt (by omega),← Nat.add_zero (5*j.val),tab_bit j.isLt (by decide : 0 < 5)]
  rfl

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
lemma init_bit {n : ℕ} (i j : Fin n) :
    (init n).testBit (idx i j) = decide (i.val < j.val) := by
  rw [init,idx,tab_bit i.isLt (by omega),← Nat.add_zero (5*j.val),tab_bit j.isLt (by decide : 0 < 5)]
  split <;> simp_all

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
def bin (x y z : ℕ) : ℕ → ℕ
  | 0 => z
  | k+1 =>
    let a := x >>> k
    let b := y >>> k
    let d := bin x y z k
    d ^^^ ((a ^^^ b) &&& (d ^^^ b))

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
def cmp (n p : ℕ) := bin (ver n p) (hor n p) (init n) 5

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
def binBit (x y : ℕ) (z : Bool) : ℕ → Bool
  | 0 => z
  | k+1 =>
    let a := x.testBit k
    let b := y.testBit k
    let d := binBit x y z k
    d ^^ ((a ^^ b) && (d ^^ b))

set_option maxHeartbeats 0 in
set_option maxRecDepth 3000 in
theorem truth : ∀ x y : Fin 32, ∀ z : Bool,
    binBit x y z 5 = (decide (x.val < y.val) || (decide (x.val = y.val) && z)) := by
  decide +kernel

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
lemma cmp_bit {n : ℕ} (p : ℕ) (i j : Fin n) :
    (cmp n p).testBit (idx i j) = decide (rank p i < rank p j) := by
  have h (k : ℕ) (hk : k ≤ 5) :
      (bin (ver n p) (hor n p) (init n) k).testBit (idx i j) =
      binBit (bits p i.val) (bits p j.val) (decide (i.val < j.val)) k := by
    induction k with
    | zero => exact init_bit i j
    | succ k ih =>
      simp only [bin,binBit,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,
        hor_bit p i j (by omega : k < 5),ver_bit p i j (by omega : k < 5),ih (by omega)]
  rw [cmp,h _ le_rfl,truth ⟨bits p i.val,Nat.mod_lt _ (by decide : 0 < 32)⟩
    ⟨bits p j.val,Nat.mod_lt _ (by decide : 0 < 32)⟩]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  change bits p i.val < bits p j.val ∨ bits p i.val = bits p j.val ∧ i.val < j.val ↔
    bits p i.val * n + i.val < bits p j.val * n + j.val
  rcases lt_trichotomy (bits p i.val) (bits p j.val) with e|e|e
  · have he := Nat.mul_le_mul_right n (Nat.succ_le_of_lt e)
    rw [Nat.succ_mul] at he
    omega
  · rw [e];omega
  · have he := Nat.mul_le_mul_right n (Nat.succ_le_of_lt e)
    rw [Nat.succ_mul] at he
    omega

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
def agrees (n p q r s : ℕ) := r == s ||
  (((cmp n p ^^^ cmp n q) &&& (cmp n r ^^^ cmp n s) &&& mask n) == 0)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
lemma agrees_rank {n p q r s : ℕ} (h : agrees n p q r s = true) :
    ∀ i j : Fin n, rank s i < rank s j →
       (rank p i < rank p j ∧ rank q i < rank q j) ∨
       (rank p j < rank p i ∧ rank q j < rank q i) ∨ rank r i < rank r j := by
  intro i j hs
  rcases Bool.or_eq_true_iff.mp h with e|e
  · exact Or.inr (Or.inr ((eq_of_beq e).symm ▸ hs))
  have a := congrArg (fun x : ℕ => x.testBit (idx i j)) (eq_of_beq e)
  have hn : i ≠ j := ne_of_apply_ne (rank s) hs.ne
  have hp := rank_inj p |>.ne hn
  have hq := rank_inj q |>.ne hn
  by_cases h₁ : rank p i < rank p j <;> by_cases h₂ : rank q i < rank q j <;>
    by_cases h₃ : rank r i < rank r j <;>
    simp [cmp_bit,mask_bit,hs,h₁,h₂,h₃] at a <;> omega
set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
def target (p : ℕ) : Word → ℕ
  | [] => p
  | e::es => target e.dest es

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
def share (n r p : ℕ) : Word → Bool
  | [] => true
  | e::es => agrees n p e.dest e.height r && share n r e.dest es

noncomputable section

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
abbrev Pos (n p : ℕ) : Order (Fin n) :=
  ⟨fun i => (rank p i : ℝ),fun i j h => rank_inj p (by dsimp only at h;exact_mod_cast h)⟩

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
abbrev Spot (n p : ℕ) := flat (Pos n p)
set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
abbrev Hom (n p q : ℕ) := Path.Homotopic.Quotient (Spot n p) (Spot n q)
open Path.Homotopic.Quotient

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
lemma agree_of {n p q r s : ℕ} (h : agrees n p q r s = true) :
    agree (Pos n p) (Pos n q) (Pos n r) (Pos n s) := by
  have hl (a : ℕ) (i j : Fin n) : Pos n a i < Pos n a j ↔ rank a i < rank a j :=
    Nat.cast_lt
  simpa only [agree,hl] using agrees_rank h

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
def letter (n p q r : ℕ) : Hom n p q := mk (arc (Pos n p) (Pos n q) (Pos n r))
set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
def read (n p : ℕ) (w : Word) : Hom n p (target p w) :=
  match w with
  | [] => Path.Homotopic.Quotient.refl _
  | e::es => (letter n p e.dest e.height).trans (read n e.dest es)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
lemma no_letter (n p r : ℕ) : letter n p p r = Path.Homotopic.Quotient.refl _ := by
  apply Path.Homotopic.Quotient.eq.mpr
  refine in_chart (Pos n r).injective (fun t => wave_in (p:=Pos n p) (q:=Pos n p)
    (r:=Pos n r) (fun _ _ h => Or.inr (Or.inr h)) t) ?_
  intro t i j h e
  have he : Pos n p i = Pos n p j := e
  exact False.elim (h.ne (congrArg (Pos n r) ((Pos n p).injective he)))

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
lemma common {n p r : ℕ} {w : Word} (h : share n r p w = true) :
    read n p w = letter n p (target p w) r := by
  induction w generalizing p with
  | nil => exact (no_letter n p r).symm
  | cons e es ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    change (letter n p e.dest e.height).trans (read n e.dest es) = letter n p (target e.dest es) r
    rw [ih b]
    exact Path.Homotopic.Quotient.eq.mpr
      (BraidChart.merge (agree_of a) (fun _ _ e => Or.inr (Or.inr e)))

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
lemma target_append (p : ℕ) (u v : Word) :
    target p (u++v) = target (target p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons e es ih => exact ih e.dest

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
lemma read_append (n p : ℕ) (u v : Word) :
    read n p (u++v) ≍ (read n p u).trans (read n (target p u) v) := by
  induction u generalizing p with
  | nil => exact heq_of_eq (Path.Homotopic.Quotient.refl_trans _).symm
  | cons e es ih =>
    simp only [List.cons_append,read,target,Path.Homotopic.Quotient.trans_assoc]
    have E : ∀ a b : ℕ, ∀ X : Hom n e.dest a, ∀ Y : Hom n e.dest b,
        a = b → X ≍ Y → (letter n p e.dest e.height).trans X ≍ (letter n p e.dest e.height).trans Y := by
      rintro a _ X Y rfl h
      rw [eq_of_heq h]
    exact E _ _ _ _ (target_append _ _ _) (ih e.dest)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
def same (n p : ℕ) (u v : Word) :=
  target p u = target p v ∧ read n p u ≍ read n p v

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
lemma same_chart {n p r : ℕ} {u v : Word} (h : share n r p u = true)
    (k : share n r p v = true) (e : target p u = target p v) : same n p u v := by
  refine ⟨e,?_⟩
  rw [common h,common k,e]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
lemma same.add_right {n p : ℕ} {u v : Word} (h : same n p u v) (w : Word) :
    same n p (u++w) (v++w) := by
  refine ⟨by rw [target_append,target_append,h.1],?_⟩
  have E : ∀ a b : ℕ, ∀ X : Hom n p a, ∀ Y : Hom n p b, a = b → X ≍ Y →
      X.trans (read n a w) ≍ Y.trans (read n b w) := by
    rintro a _ X Y rfl e
    rw [eq_of_heq e]
  exact (read_append n p u w).trans ((E _ _ _ _ h.1 h.2).trans (read_append n p v w).symm)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
lemma same.add_left {n p : ℕ} {u v w : Word} (h : same n (target p w) u v) :
    same n p (w++u) (w++v) := by
  refine ⟨by rw [target_append,target_append,h.1],?_⟩
  have E : ∀ a b : ℕ, ∀ X : Hom n (target p w) a, ∀ Y : Hom n (target p w) b,
      a = b → X ≍ Y → (read n p w).trans X ≍ (read n p w).trans Y := by
    rintro a _ X Y rfl e
    rw [eq_of_heq e]
  exact (read_append n p w u).trans ((E _ _ _ _ h.1 h.2).trans (read_append n p w v).symm)

end
end Letters

namespace Letters
open BraidChart ClosedBraid Path.Homotopic.Quotient

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
structure State where
  start : ℕ
  edges : Word
  deriving DecidableEq, Repr

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
structure Edit where
  idx : ℕ
  len : ℕ
  put : Word
  chart : ℕ
  other : ℕ
  deriving DecidableEq, Repr

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
def rotate (s : State) (i : ℕ) : State :=
  ⟨target s.start (s.edges.take i),s.edges.drop i ++ s.edges.take i⟩

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
def update (s : State) (e : Edit) : State :=
  ⟨s.start,s.edges.take e.idx ++ (e.put ++ (s.edges.drop e.idx).drop e.len)⟩

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
def compat (n p q r s : ℕ) := r == s || agrees n p q r s

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
def localCheck (n p : ℕ) (u v : Word) (r k : ℕ) :=
  target p u == target p v && share n r p u && share n k p v && compat n p (target p u) r k

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
def test (n : ℕ) (s : State) (e : Edit) :=
  localCheck n (target s.start (s.edges.take e.idx)) ((s.edges.drop e.idx).take e.len)
    e.put e.chart e.other

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
abbrev Record := List (Option Edit)
set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
def verify (n : ℕ) (s t : State) : Record → Bool
  | [] => decide (s = t)
  | none::rs => verify n (rotate s 1) t rs
  | some a::rs => test n s a && verify n (update s a) t rs

noncomputable section
variable {n p q r u : ℕ} {s t : State} {S T : Set (Circle × ℂ)}

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
lemma letter_eq (h : compat n p q r u = true) : letter n p q r = letter n p q u := by
  rcases Bool.or_eq_true_iff.mp h with e|e
  · rw [eq_of_beq e]
  · exact Path.Homotopic.Quotient.eq.mpr (in_chart (Pos n u).injective
      (fun x => wave_in (agree_of e) x)
      (fun x => wave_in (p:=Pos n p) (q:=Pos n q) (r:=Pos n u) (fun _ _ a => Or.inr (Or.inr a)) x))

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
lemma check_same {x y : Word} (h : localCheck n p x y r u = true) : same n p x y := by
  simp only [localCheck,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨ht,a⟩,b⟩,c⟩ := h
  refine ⟨ht,?_⟩
  rw [common a,common b,letter_eq c,ht]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
lemma test_same {e : Edit} (h : test n s e = true) : same n s.start s.edges (update s e).edges := by
  have hh := same.add_left (p:=s.start) (w:=s.edges.take e.idx)
    ((check_same (show localCheck n (target s.start (s.edges.take e.idx))
      ((s.edges.drop e.idx).take e.len) e.put e.chart e.other = true from h)).add_right
        ((s.edges.drop e.idx).drop e.len))
  rw [List.take_append_drop,List.take_append_drop] at hh
  exact hh

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
def Models (n : ℕ) (s : State) (S : Set (Circle × ℂ)) :=
  target s.start s.edges = s.start ∧
  ∃ P : Path (Spot n s.start) (Spot n s.start),
    read n s.start s.edges ≍ mk P ∧ Isotopic S (strands P)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
lemma Models.unique (h : Models n s S) (k : Models n s T) : Isotopic S T := by
  obtain ⟨_,P,hp,h₁⟩ := h
  obtain ⟨_,Q,hq,h₂⟩ := k
  have he := Path.Homotopic.Quotient.exact (eq_of_heq (hp.symm.trans hq))
  exact h₁.trans ((by_homotopy he).trans h₂.symm)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
lemma Models.splice {a : Edit} (h : Models n s S) (ha : test n s a = true) :
    Models n (update s a) S := by
  obtain ⟨ht,P,he,hi⟩ := h
  obtain ⟨e,f⟩ := test_same ha
  exact ⟨e.symm.trans ht,P,f.symm.trans he,hi⟩

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
lemma Models.turn (h : Models n s S) (i : ℕ) : Models n (rotate s i) S := by
  rcases s with ⟨p,w⟩
  let a := w.take i
  let b := w.drop i
  have e : a ++ b = w := List.take_append_drop _ _
  obtain ⟨ht,P,he,hi⟩ := h
  change target p w = p at ht
  change read n p w ≍ mk P at he
  rw [← e,target_append] at ht
  rw [← e] at he
  let j := target p a
  obtain ⟨U,hU⟩ := mk_surjective (read n p a)
  have hh : ∃ V : Path (Spot n j) (Spot n p), read n j b ≍ mk V := by
    let γ := (read n j b).cast rfl (congrArg (Spot n) ht.symm)
    obtain ⟨V,hV⟩ := mk_surjective γ
    exact ⟨V,(Path.Homotopic.Quotient.cast_heq rfl (congrArg (Spot n) ht.symm)).symm.trans
      (heq_of_eq hV.symm)⟩
  obtain ⟨V,hV⟩ := hh
  have hcomp {x y z t a b : Config (Fin n)}
      {u : Path.Homotopic.Quotient x y} {v : Path.Homotopic.Quotient y z}
      {u' : Path.Homotopic.Quotient t a} {v' : Path.Homotopic.Quotient a b}
      (ex : x = t) (ey : y = a) (ez : z = b) (hu : u ≍ u') (hv : v ≍ v') :
      u.trans v ≍ u'.trans v' := by
    subst t a b
    rw [eq_of_heq hu,eq_of_heq hv]
  have hu : read n p a ≍ mk U := heq_of_eq hU.symm
  have hv : mk P = mk (U.trans V) :=
    eq_of_heq <| he.symm.trans ((read_append _ _ a b).trans
      (hcomp rfl rfl (congrArg (Spot n) ht) hu hV))
  refine ⟨?_,V.trans U,?_,(hi.trans (by_homotopy (Path.Homotopic.Quotient.exact hv))).trans
    (cycle U V)⟩
  · change target j (b++a) = j
    rw [target_append,show target j b = p from ht]
  · change read n j (b++a) ≍ mk (V.trans U)
    refine (read_append _ _ _ _).trans (hcomp (v:=read n (target j b) a) (v':=mk U)
      rfl (congrArg (Spot n) ht) ?_ hV ?_)
    · rw [show target j b = p from ht]
    · rw [show target j b = p from ht]
      exact hu

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
theorem Models.follow {rs : Record} (h : Models n s S) (k : verify n s t rs = true) :
    Models n t S := by
  induction rs generalizing s with
  | nil => exact (of_decide_eq_true k : s = t) ▸ h
  | cons a rs ih =>
    cases a with
    | none => exact ih (h.turn 1) k
    | some e =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp k
      exact ih (h.splice a) b
end
end Letters

namespace Letters

set_option maxHeartbeats 600000 in
def decode (D : ℕ) (s : State) (x : ℕ) : Option Edit :=
  let i := x % 1024
  let a := target s.start (s.edges.take i)
  let b := target a ((s.edges.drop i).take 1)
  let c := target a ((s.edges.drop i).take 2)
  let m := x / 8192
  match (x / 1024) % 8 with
  | 0 => none
  | 1 => some ⟨i,2,[⟨D-a,c⟩],D-a,D-a⟩
  | 2 => some ⟨i,2,[⟨a,c⟩],a,a⟩
  | 3 => some ⟨i,2,[],a,a⟩
  | 4 => some ⟨i,1,[⟨a,D-a⟩,⟨a,b⟩],a,a⟩
  | 5 => some ⟨i,2,[⟨a,D-a⟩,⟨a,c⟩],b,a⟩
  | 6 => some ⟨i,2,[⟨D-a,D-c⟩,⟨D-c,c⟩],a,D-c⟩
  | _ => some ⟨i,1,[⟨D-a,m⟩,⟨D-m,b⟩],D-a,D-a⟩

set_option maxHeartbeats 600000 in
def trace (n D : ℕ) (s t : State) : List ℕ → Bool
  | [] => decide (s = t)
  | i::is =>
    match decode D s i with
    | none => trace n D (rotate s 1) t is
    | some e => test n s e && trace n D (update s e) t is

set_option maxHeartbeats 600000 in
theorem Models.trace_sound {n D : ℕ} {s t : State} {S : Set (Circle × ℂ)} {steps : List ℕ}
    (h : Models n s S) (k : trace n D s t steps = true) : Models n t S := by
  induction steps generalizing s with
  | nil => exact (of_decide_eq_true k : s = t) ▸ h
  | cons a rs ih =>
    rw [trace] at k
    split at k
    · exact ih (h.turn 1) k
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp k
      exact ih (h.splice a) b

end Letters

namespace Letters
open BraidChart ClosedBraid Path.Homotopic.Quotient
open scoped unitInterval
noncomputable section

variable {n p q r k : ℕ} {u v : Word}
    {a b c : Config (Fin n)} {P : Path a b} {Q : Path b c}

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3500 in
def Route (w : Word) (A : Path (Spot n p) a) (P : Path a b) (B : Path (Spot n q) b) :=
  target p w = q ∧ read n p w ≍ ((mk A).trans (mk P)).trans (mk B).symm

variable {A : Path (Spot n p) a} {B : Path (Spot n q) b} {C : Path (Spot n k) c}

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3500 in
lemma Route.join (h : Route u A P B) (g : Route v B Q C) :
    Route (u++v) A (P.trans Q) C := by
  obtain ⟨rfl,he⟩ := h
  obtain ⟨rfl,ge⟩ := g
  refine ⟨target_append _ _ _,(read_append _ _ u v).trans (heq_of_eq ?_)⟩
  rw [eq_of_heq he,eq_of_heq ge,mk_trans]
  simp only [trans_assoc]
  rw [← trans_assoc (mk B).symm, symm_trans,refl_trans]

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3500 in
lemma Route.change {P' : Path a b} (h : Route u A P B) (e : P.Homotopic P') :
    Route u A P' B := by
  refine ⟨h.1,?_⟩
  rw [← Path.Homotopic.Quotient.eq.mpr e]
  exact h.2

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3500 in
lemma Route.replace (h : Route u A P B) (e : same n p u v) : Route v A P B :=
  ⟨e.1.symm.trans h.1,e.2.symm.trans h.2⟩

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3500 in
lemma Route.close {P : Path a a} (h : Route u A P A) :
    Models n ⟨p,u⟩ (strands P) := by
  let R := A.trans P
  have hr : P.Homotopic (A.symm.trans R) := by
    apply Path.Homotopic.Quotient.eq.mp
    rw [show R = A.trans P from rfl,mk_trans,mk_trans,mk_symm,← trans_assoc,symm_trans,refl_trans]
  refine ⟨h.1,R.trans A.symm,h.2,(by_homotopy hr).trans (cycle _ _)⟩

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3500 in
def Inside (n r : ℕ) {a b : Config (Fin n)} (P : Path a b) :=
  ∀ t, (P t).val ∈ domain (Pos n r)

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3500 in
lemma Inside.join (h : Inside n r P) (g : Inside n r Q) : Inside n r (P.trans Q) := by
  intro t
  rw [Path.trans_apply]
  split
  · exact h _
  · exact g _

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3500 in
lemma Inside.reverse (h : Inside n r P) : Inside n r P.symm := fun t => h _

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3500 in
lemma chart_route (ht : target p u = q) (hs : share n r p u = true)
    (ha : Inside n r A) (hp : Inside n r P) (hb : Inside n r B) : Route u A P B := by
  subst q
  refine ⟨rfl,?_⟩
  rw [common hs]
  exact heq_of_eq (Path.Homotopic.Quotient.eq.mpr
    (in_chart (Pos n r).injective (fun t => wave_in (p:=Pos n p) (q:=Pos n (target p u))
      (r:=Pos n r) (fun _ _ h => Or.inr (Or.inr h)) t)
      ((ha.join hp).join hb.reverse)))

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3500 in
def ordered (p : ℕ) (f : Fin n → ℂ) : Prop :=
  ∀ i j, rank p i < rank p j → (f i).re < (f j).re

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3500 in
lemma ordered.inj {f : Fin n → ℂ} (h : ordered p f) : Injective f := by
  intro i j e
  rcases lt_trichotomy (rank p i) (rank p j) with h'|h'|h'
  · exact False.elim ((h i j h').ne (congrArg Complex.re e))
  · exact rank_inj _ h'
  · exact False.elim ((h j i h').ne (congrArg Complex.re e.symm))

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3500 in
lemma ordered.chart {f : Fin n → ℂ} (h : ordered p f) (r : ℕ) : f ∈ domain (Pos n r) := by
  intro i j h' he
  rcases lt_trichotomy (rank p i) (rank p j) with h₁|h₁|h₁
  · exact False.elim ((h i j h₁).ne he)
  · exact False.elim (h'.ne (congrArg (Pos n r) (rank_inj p h₁)))
  · exact False.elim ((h j i h₁).ne he.symm)

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3500 in
def lin (x y : Fin n → ℂ) (t : I) (i : Fin n) := (1-t.val) • x i + t.val • y i

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3500 in
lemma ordered.lin {x y : Fin n → ℂ} (h : ordered p x) (k : ordered p y) (t : I) :
    ordered p (Letters.lin x y t) := by
  intro i j he
  simp only [Letters.lin,Complex.add_re,Complex.smul_re,smul_eq_mul]
  rcases t.property.1.eq_or_lt with e|e
  · simpa [← e] using h i j he
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (h i j he).le (sub_nonneg.mpr t.property.2))
    (mul_lt_mul_of_pos_left (k i j he) e)

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3500 in
lemma spot_ord (n p : ℕ) : ordered p (Spot n p).val := by
  intro i j h
  change (rank p i : ℝ) < (rank p j : ℝ)
  exact_mod_cast h

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3500 in
def segment {x y : Config (Fin n)} {r : ℕ} (h : ∀ t, lin x.val y.val t ∈ domain (Pos n r)) :
    Path x y where
  toFun t := ⟨_,domain_inj (Pos n r).injective (h t)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    change Continuous (lin x.val y.val)
    unfold lin;fun_prop
  source' := by apply Subtype.ext;ext i;simp [lin]
  target' := by apply Subtype.ext;ext i;simp [lin]

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3500 in
def connector (h : ordered p a.val) : Path (Spot n p) a :=
  segment (r:=p) (fun t => ((spot_ord n p).lin h t).chart p)

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3500 in
lemma connector_in (h : ordered p a.val) (r : ℕ) : Inside n r (connector h) :=
  fun t => ((spot_ord n p).lin h t).chart r

end
end Letters
namespace Reading
open Cones Letters BraidChart ClosedBraid
open scoped unitInterval

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
structure Chunk where
  stop : ℕ
  priority : ℕ
  steps : Word

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
def realPart (x : Frame) (i : Cell) := 101*(x i).1 + (x i).2

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
def atOrder {n : ℕ} (J : Fin n → Cell) (p : ℕ) (x : Frame) :=
  decide (∀ i j, rank p i < rank p j → realPart x (J i) < realPart x (J j))

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
def signs (x y : Frame) (i j : Cell) :=
  let a := realPart x i - realPart x j
  let b := realPart y i - realPart y j
  let u := (x j).2 - (x i).2
  let v := (y j).2 - (y i).2
  decide (0 < a*b ∨ (0 < (b-a)*(b*u-a*v)))

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
def pass {n : ℕ} (J : Fin n → Cell) (x y : Frame) (p : ℕ) (d : Chunk) :=
  atOrder J p x && atOrder J d.stop y &&
  decide (∀ i j, rank d.priority i < rank d.priority j → signs x y (J i) (J j) = true) &&
  share n d.priority p d.steps && target p d.steps == d.stop

noncomputable section
set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
def shear : ℂ ≃ₜ ℂ where
  toFun z := ⟨101*z.re+z.im,z.im⟩
  invFun z := ⟨(z.re-z.im)/101,z.im⟩
  left_inv z := by apply Complex.ext <;> dsimp <;> ring
  right_inv z := by apply Complex.ext <;> dsimp <;> ring
  continuous_toFun := by simp only [Complex.mk_eq_add_mul_I];fun_prop
  continuous_invFun := by simp only [Complex.mk_eq_add_mul_I];fun_prop

variable {n : ℕ} {J : Fin n → Cell} {x y : Frame} {p : ℕ} {d : Chunk}
set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
def drawn {n : ℕ} (J : Fin n → Cell) (x : Frame) (i : Fin n) := shear (positions x (J i))

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
@[simp] lemma drawn_re (i : Fin n) : (drawn J x i).re = realPart x (J i) := by
  change 101*((x (J i)).1 : ℝ) + (x (J i)).2 = _
  unfold realPart;push_cast;rfl
set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
@[simp] lemma drawn_im (i : Fin n) : (drawn J x i).im = (x (J i)).2 := rfl

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
lemma in_order (h : atOrder J p x = true) : ordered p (drawn J x) := by
  intro i j e
  rw [drawn_re,drawn_re]
  exact Int.cast_lt.mpr (of_decide_eq_true h i j e)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
def mark (h : atOrder J p x = true) : Config (Fin n) := ⟨drawn J x,(in_order h).inj⟩
set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
def dock (h : atOrder J p x = true) : Path (Spot n p) (mark h) := connector (in_order h)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
lemma crosses (a b u v : ℝ) (h : 0 < a*b ∨ (0 < (b-a)*(b*u-a*v))) (t : I)
    (e : (1-t.val)*a + t.val*b = 0) : 0 < (1-t.val)*u + t.val*v := by
  rcases h with h|h
  · rcases mul_pos_iff.mp h with ⟨ha,hb⟩|⟨ha,hb⟩
    · rcases t.property.1.eq_or_lt with ht|ht
      · simp [← ht,ha.ne'] at e
      · exact False.elim ((add_pos_of_nonneg_of_pos
         (mul_nonneg (sub_nonneg.mpr t.property.2) ha.le) (mul_pos ht hb)).ne' e)
    · rcases t.property.1.eq_or_lt with ht|ht
      · simp [← ht,ha.ne] at e
      · exact False.elim ((add_neg_of_nonpos_of_neg
         (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.property.2) ha.le)
         (mul_neg_of_pos_of_neg ht hb)).ne e)
  · have he : b*u-a*v = (b-a)*((1-t.val)*u + t.val*v) := by
      linear_combination (u-v) * e
    rw [he,← mul_assoc] at h
    exact pos_of_mul_pos_right h (mul_self_nonneg _)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
lemma pass_info (h : pass J x y p d = true) :
    (atOrder J p x = true ∧ atOrder J d.stop y = true) ∧
     (∀ i j, rank d.priority i < rank d.priority j → signs x y (J i) (J j) = true) ∧
     share n d.priority p d.steps = true ∧ target p d.steps = d.stop := by
  simpa only [pass,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] using h

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
lemma chart (h : pass J x y p d = true) (t : I) :
    lin (drawn J x) (drawn J y) t ∈ domain (Pos n d.priority) := by
  intro i j hr he
  have h' : rank d.priority i < rank d.priority j := Nat.cast_lt.mp hr
  have hg := (pass_info h).2.1 _ _ h'
  unfold signs at hg
  dsimp only at hg
  let a : ℝ := (realPart x (J i) : ℝ) - realPart x (J j)
  let b : ℝ := (realPart y (J i) : ℝ) - realPart y (J j)
  let u : ℝ := ((x (J j)).2 : ℝ) - (x (J i)).2
  let v : ℝ := ((y (J j)).2 : ℝ) - (y (J i)).2
  have hsign : 0 < a*b ∨ 0 < (b-a)*(b*u-a*v) := by
    unfold a b u v
    exact_mod_cast of_decide_eq_true hg
  simp only [lin,Complex.add_re,Complex.smul_re,Complex.add_im,Complex.smul_im,smul_eq_mul,
    drawn_re,drawn_im] at he ⊢
  have hx : (1-t.val)*a + t.val*b = 0 := by unfold a b;linarith
  have ht := crosses a b u v hsign t hx
  unfold u v at ht
  linarith

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
def piece (h : pass J x y p d = true) :
    Path (mark (pass_info h).1.1) (mark (pass_info h).1.2) :=
  Letters.segment (r:=d.priority) (chart h)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
lemma piece_route (h : pass J x y p d = true) :
    Route d.steps (dock (pass_info h).1.1) (piece h) (dock (pass_info h).1.2) :=
  chart_route (pass_info h).2.2.2 (pass_info h).2.2.1 (connector_in _ _) (chart h)
    (connector_in _ _)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
lemma piece_eq (h : pass J x y p d = true) (t : I) (i : Fin n) :
    (piece h t).val i = shear (stroke x y t (J i)) := by
  change lin (drawn J x) (drawn J y) t i = _
  apply Complex.ext <;> simp [lin,drawn,shear,stroke] <;> ring

end
end Reading

namespace Reading
open Cones Letters BraidChart ClosedBraid
open scoped unitInterval

set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
def scan {n : ℕ} (J : Fin n → Cell) (x : Frame) (p : ℕ) (s : Scene)
    (ss : List Scene) (ds : List Chunk) : Bool :=
  match ss,ds with
  | [],[d] => pass J x s.target p d
  | t::ts,d::cs => pass J x s.target p d && scan J s.target d.stop t ts cs
  | _,_ => false

set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
def word (ds : List Chunk) : Word := ds.flatMap Chunk.steps
set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
def done (p : ℕ) : List Chunk → ℕ
  | [] => p
  | d::ds => done d.stop ds

noncomputable section
variable {n : ℕ} {J : Fin n → Cell} {x : Frame} {p : ℕ} {d : Chunk}

set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
lemma read_scan {s : Scene} {ss : List Scene} {ds : List Chunk} (h : scan J x p s ss ds = true) :
    ∃ (h₁ : atOrder J p x = true) (h₂ : atOrder J (done p ds) (finish s ss) = true),
      ∃ P : Path (mark h₁) (mark h₂), Route (word ds) (dock h₁) P (dock h₂) ∧
        ∀ t i, (P t).val i = shear (film x s ss t (J i)) := by
  induction ss generalizing x p s ds with
  | nil =>
    cases ds with
    | nil => simp [scan] at h
    | cons a ds =>
      cases ds with
      | cons b ds => simp [scan] at h
      | nil =>
        have he : pass J x s.target p a = true := h
        refine ⟨(pass_info he).1.1,(pass_info he).1.2,piece he,?_,piece_eq he⟩
        rw [show word [a] = a.steps by simp [word]];exact piece_route he
  | cons s' ss ih =>
    cases ds with
    | nil => simp [scan] at h
    | cons a ds =>
      simp only [scan,Bool.and_eq_true] at h
      obtain ⟨h₁,h₂,P,hr,he⟩ := ih h.2
      refine ⟨(pass_info h.1).1.1,h₂,(piece h.1).trans P,(piece_route h.1).join hr,?_⟩
      intro t i
      erw [Path.trans_apply,film,Cones.merge]
      split
      · exact piece_eq h.1 _ i
      · exact he _ i

set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
def sheared (S : Set (Circle × ℂ)) := (Prod.map id shear) '' S

set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
lemma model {s : Scene} {ss : List Scene} {ds : List Chunk} (h : scan J x p s ss ds = true)
    (hf : finish s ss = x) (he : done p ds = p)
    (hj : (∀ i, J i ≠ south) ∧ (∀ j, j ≠ south → ∃ i, J i = j)) :
    Models n ⟨p,word ds⟩ (sheared (traceSet (film x s ss))) := by
  obtain ⟨h₁,h₂,P,hr,ht⟩ := read_scan h
  have aux {q : ℕ} {y : Frame} (hq : q = p) (hy : y = x)
      (h₂ : atOrder J q y = true) (Q : Path (mark h₁) (mark h₂))
      (hR : Route (word ds) (dock h₁) Q (dock h₂))
      (hT : ∀ t i, (Q t).val i = shear (film x s ss t (J i))) :
      Models n ⟨p,word ds⟩ (sheared (traceSet (film x s ss))) := by
    subst q y
    have eq : sheared (traceSet (film x s ss)) = strands Q := by
      ext z
      constructor
      · rintro ⟨_,⟨t,j,hj',rfl⟩,rfl⟩
        obtain ⟨i,rfl⟩ := hj.2 j hj'
        exact ⟨t,i,Prod.ext rfl (hT t i).symm⟩
      · rintro ⟨t,i,rfl⟩
        exact ⟨_,⟨t,J i,hj.1 i,rfl⟩,Prod.ext rfl (hT t i).symm⟩
    rw [eq]
    exact hR.close
  exact aux he hf h₂ P hr ht

set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
lemma sheared_ends {S : Set (Circle × ℂ)} (h : Ends S) : Ends (sheared S) := by
  obtain ⟨E,ht,he⟩ := h
  let m : I × ℂ ≃ₜ I × ℂ := (Homeomorph.refl _).prodCongr shear
  have hmap : Injective (Prod.map (id : Circle → Circle) shear) :=
    ((Homeomorph.refl Circle).prodCongr shear).injective
  let f : ↥(roll ⁻¹' Sᶜ) ≃ₜ ↥(roll ⁻¹' (sheared S)ᶜ) :=
    m.subtype fun x => not_congr (hmap.mem_set_image (s:=S) (a:=roll x)).symm
  exact ⟨E.trans f,ht,fun p => congrArg shear (he p)⟩

end
end Reading
namespace Letters.C19b
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def h9 : Word := [⟨15027232545106034530865024176,15067127097189346090649291918⟩,⟨7934597503726106759089274308,15067089318257484232999210126⟩,⟨15067089318257484232999210126,15105737165553289409428098190⟩,⟨7895987435362163440310468036,16343677241732157831746291854⟩,⟨16343677241732157831746291854,16343677242883953437520005262⟩,⟨6658047358031499412218560964,16343677242883954502671894670⟩,⟨16343677242883954502671894670,16382362869111622601902753934⟩,⟨6619361731803830247835812292,17620302945290491024188476493⟩,⟨17620302945290491024188476493,17658988534624668846802700428⟩,⟨5342736066290784002935865798,17658988535777590351409514636⟩,⟨17658988535777590351409514636,17658950719952239246828702892⟩,⟨5342773880963213602909863334,17658950718801569540961766573⟩,⟨17658950718801569540961766573,16421010679516189266062642350⟩,⟨6580713921399263583675923876,16421010680670236667355139246⟩,⟨16421010680670236667355139246,10267612460323606241686686928⟩,⟨12734112140591846608051879298,11466868053971813200499674320⟩,⟨11466868053971813200499674320,11466868017078322819732181232⟩,⟨11534856583837130030006384994,13943957021467572097724518640⟩,⟨13943957021467572097724518640,13904062469421415234866057488⟩,⟨9097662131494037614872508738,13904063649977042339630485775⟩,⟨13904063649977042339630485775,13903988092113316424266847567⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def h8 : Word := [⟨9999311275322455422403907984,9999235718611650979401372048⟩,⟨13002488882303801870337194178,11237175757897032319452385648⟩,⟨11237175757897032319452385648,11235966833266366858032189776⟩,⟨11765757767649085991706376450,12473906872551747132931313968⟩,⟨12473906872551747132931313968,12473906873703542705419096304⟩,⟨10527817727211910144319469922,12473906873703542739778834640⟩,⟨12473906873703542739778834640,13750532503476020142875775184⟩,⟨9251192097439432706862791042,14989681468543860350023798992⟩,⟨14989681468543860350023798992,15028404873703389241752849648⟩,⟨7973319727212063607985716578,15028442652635252198914559184⟩,⟨15028442652635252198914559184,15027232545106033431353396432⟩,⟨7974492055809419418385169794,15027232545106034530865024176⟩] ++ h9
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def h7 : Word := [⟨5043960939062296425509660239,5043998717994159382671368783⟩,⟨17957725882921293467067197443,5045207643742842317714989647⟩,⟨5045207643742842317714989647,5045207643742842317715021391⟩,⟨17956516957172610532023544835,6283147682992193828881178191⟩,⟨6283147682992193828881178191,6283186642515676403942563375⟩,⟨16718537958399776445796002851,6281977716696061809127595567⟩,⟨6281977716696061809127595567,6284395569523115400476498479⟩,⟨16717329031392337449262067747,6284357790591253542826416687⟩,⟨6284357790591253542826416687,7522260050979708942048073231⟩,⟨15479464549935743907690492995,8760200089112167712340350448⟩,⟨8760200089112167712340350448,8761409014967811139607761328⟩,⟨14240315585947641710130804898,9999311275322455422403907984⟩] ++ h8
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def h6 : Word := [⟨49729181678865285555402321,129520610096995113948624464⟩,⟨22872203990818457735789941762,129520611249916618555438672⟩,⟨129520611249916618555438672,130730716508230460534632016⟩,⟨22870993884407222389203934210,1368670755793610735400201808⟩,⟨1368670755793610735400201808,1368670755794736635307043408⟩,⟨21633053845120716214431522818,1368708533573678087861906000⟩,⟨1368708533573678087861906000,2606687422854998034530674256⟩,⟨20395037178060454815207891970,3804809648513539279139612240⟩,⟨3804809648513539279139612240,3806018574334276544046016080⟩,⟨19195706026581176305692550146,3806018575487198047579121232⟩,⟨3806018575487198047579121232,5043959758470710892470445647⟩,⟨17957764842444741957268120579,5043960939062296425509660239⟩] ++ h7
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def h5 : Word := [⟨22958011602516298496243667969,43712998399120268634437170⟩,⟨43712998399120268634437170,46055293399602712343262770⟩,⟨22955669307515850137395303456,46093072331465668431230514⟩,⟨46093072331465668431230514,46131994997524078535161425⟩,⟨22955592605917928771203404801,46096577248902555122316881⟩,⟨46096577248902555122316881,48514390841722161412257361⟩,⟨22953210210073730688326308865,48516752024963596167755345⟩,⟨48516752024963596167755345,48478973165158200798163537⟩,⟨22953245627750294648940402689,47309006869027246162915921⟩,⟨47309006869027246162915921,48519039493286297910719057⟩,⟨22953205561422166551827847169,48520220084907015321989713⟩,⟨48520220084907015321989713,49729144786503038075679313⟩,⟨22951995456128949811662886913,49729181678865285555402321⟩] ++ h6
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def h1 : Word := [⟨9251192097439432706862791042,13751741429259605975031517392⟩,⟨9249983171655846874707048834,14989681468543860350023798992⟩,⟨14989681468543860350023798992,15028367094771528483614395600⟩,⟨15028367094771528483614395600,15028367094771527384102767856⟩,⟨15028367094771527384102767856,15028404873703389241752849648⟩,⟨7973319727212063607985716578,15028442652635252198914559184⟩,⟨15028442652635252198914559184,15027233726851666366758816976⟩,⟨15027233726851666366758816976,15027233725698744863225711824⟩,⟨15027233725698744863225711824,15027232545107159330186497232⟩,⟨15027232545107159330186497232,15027232545106033431353396432⟩,⟨7974492055809419418385169794,15027232545106034530865024176⟩,⟨15027232545106034530865024176,15065918171333702664455621776⟩,⟨15065918171333702664455621776,15065918171369731461474585743⟩,⟨15065918171369731461474585743,15067127097189346090649291918⟩,⟨7934597503726106759089274308,15067089318257484232999210126⟩,⟨15067089318257484232999210126,15105737165553289409428098190⟩,⟨7895987435362163440310468036,16343677204838669684327189646⟩,⟨6658047396076783165411376580,16343677241732157831746291854⟩,⟨16343677241732157831746291854,16343677242883953436446296206⟩,⟨16343677242883953436446296206,16343677242883953437520005262⟩,⟨6658047358031499412218560964,16343677242883954502671894670⟩,⟨16343677242883954502671894670,16382362869111622601902753934⟩,⟨6619361731803830247835812292,16382362906005110749321857134⟩,⟨6619361694910342100416709092,16382362906005110749289351278⟩,⟨6619361694910342100449214948,17620302945290491024188475501⟩,⟨5381421655624961825550090725,17620302945290491024188476493⟩,⟨17620302945290491024188476493,17620302945290491024188475501⟩,⟨17620302945290491024188475501,17620302945290491024220981357⟩,⟨17620302945290491024220981357,17620302908397002876801878157⟩,⟨17620302908397002876801878157,17620302908397002877875619980⟩,⟨17620302908397002877875619980,17658988534624669911954589836⟩,⟨17658988534624669911954589836,17658988534624668846802700428⟩,⟨5342736066290784002935865798,17658988535777590351409514636⟩,⟨17658988535777590351409514636,17658988498884102203990412428⟩,⟨17658988498884102203990412428,17658950719952239246828702892⟩,⟨5342773880963213602909863334,17658950719952239245754961069⟩,⟨5342773880963213603983605157,17658950719953365145661770925⟩,⟨5342773880962087704076795301,17658950718801569540961766573⟩,⟨17658950718801569540961766573,16421010679516189266062642350⟩,⟨6580713921399263583675923876,16421010679517315164895743150⟩,⟨6580713921398137684842823076,16421010680670236668428848302⟩,⟨6580713920245216181309717924,16421010680670236667355139246⟩,⟨16421010680670236667355139246,15183070641385982292362857646⟩,⟨15183070641385982292362857646,13945130603253523522070580398⟩,⟨13945130603253523522070580398,12707190563968143247171488942⟩,⟨12707190563968143247171488942,12707190563968142147659861198⟩,⟨12707190563968142147659861198,11469250524682761873834478798⟩,⟨11469250524682761873834478798,11469250487789273726448929998⟩,⟨11469250487789273726448929998,11469249307233681806056590542⟩,⟨11469249307233681806056590542,10269994894175969664748063950⟩,⟨10269994894175969664748063950,10270032673107831522398145742⟩,⟨10270032673107831522398145742,10268823747288216893223439567⟩,⟨10268823747288216893223439567,10268822566696596175812136144⟩,⟨10268822566696596175812136144,10268822566732589788459011280⟩,⟨10268822566732589788459011280,10267613640914101059191147728⟩,⟨10267613640914101059191147728,10267612460323606241686686928⟩,⟨12734112140591846608051879298,10267613640914101059191147728⟩,⟨12734110960001351790547418498,11466868053971813200499674320⟩,⟨11466868053971813200499674320,11466868017078325053081619664⟩,⟨11466868017078325053081619664,11466868017078323953569992912⟩,⟨11466868017078323953569992912,11466868017078322854091919568⟩,⟨11466868017078322854091919568,11466868017078322819732181232⟩,⟨11534856583837130030006384994,12704808056363703093557563632⟩,⟨10296916544551749756181002594,12706016982182191822825427184⟩,⟨10295707618733261026913139042,13943957021467572097724518640⟩,⟨13943957021467572097724518640,13942748095649083368456655088⟩,⟨13942748095649083368456655088,13904062469421415234866057488⟩,⟨9097662131494037614872508738,13904063650013035952277360911⟩,⟨9097660950902416897461205315,13904063649977042339630485775⟩,⟨13904063649977042339630485775,13904063649977042338556743983⟩,⟨13904063649977042338556743983,13904025871045179381395035439⟩,⟨13904025871045179381395035439,13903988092113316424266880303⟩,⟨13903988092113316424266880303,13903988092113316424266847567⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def h4 : Word := [⟨20522020133984073028106095680,3716435617290633614775959058⟩,⟨3716435617290633614775959058,3716435617289507749262376466⟩,⟨19285288983625945100476189760,3716436796728206962066832914⟩,⟨3716436796728206962066832914,3716436795575285457461034514⟩,⟨19285287805340167392277531712,4994271423729343863060807186⟩,⟨4994271423729343863060807186,3716434472438383305954803218⟩,⟨19285290128477069543783763008,3716434472438383340314508818⟩,⟨3716434472438383340314508818,2479665580076783534447345170⟩,⟨20522059020838669315291221056,2479665580079070484239793682⟩,⟨2479665580079070484239793682,2479665543185617521192779282⟩,⟨20522059057729835328545786944,2479665543186743455358729746⟩,⟨2479665543186743455358729746,1241760737222017568120092241⟩,⟨21759963863693435281618473985,1241760774114380915142932049⟩,⟨1241760774114380915142932049,43712924576149261672363601⟩,⟨22958011676339303588066202625,43712998361999656570141265⟩,⟨43712998361999656570141265,43712998399154353494898257⟩] ++ h5
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def h3 : Word := [⟨19242859955728875130349457569,3758864682044072219801598385⟩,⟨3758864682044072219801598385,3757655756152399996622519761⟩,⟨19244068844763052853116046465,3757619193517821502572248529⟩,⟨3757619193517821502572248529,3757543634501174118035307985⟩,⟨19244180966414278731703258241,3757544850797332681239903697⟩,⟨3757544850797332681239903697,3757543669016761696562592241⟩,⟨19244180931898691153175973985,3757543705874221046962731505⟩,⟨3757543705874221046962731505,3757543704648116082837993969⟩,⟨19244180896267336766900572257,3757543705765008790425876977⟩,⟨3757543705765008790425876977,2480913355931887199784974833⟩,⟨20520811244983565649953591393,2480913392824249447297236433⟩,⟨2480913392824249447297236433,2479739884789285137481645521⟩,⟨20521984716126167712256920705,2479777663685119297624391121⟩,⟨2479777663685119297624391121,2479777663683992263913290226⟩,⟨20521946937231460585825276000,2479778844239584184305629682⟩,⟨2479778844239584184305629682,2479778844203485018543537682⟩,⟨20521945756711967831195028544,2479742245863242778793131538⟩,⟨2479742245863242778793131538,2479704466931379821632470546⟩] ++ h4
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def h0 : Word := [⟨2479665469400893094787104274,2479665432507404947368033810⟩,⟨2479665432507404947368033810,2479665395613916799982485010⟩,⟨2479665395613916799982485010,2479664215058324879590145554⟩,⟨2479664215058324879590145554,2479664215058323780078517810⟩,⟨2479664215058323780078517810,1241724175772943506253135410⟩,⟨1241724175772943506253135410,1241724138879455358835080754⟩,⟨1241724138879455358835080754,1241760737219697598585486898⟩,⟨1241760737219697598585486898,1241760737219732782957574706⟩,⟨1241760737219732782957574706,1241760737219766867818035762⟩,⟨1241760737219766867818035762,1241760737219766867818035793⟩,⟨1241760737219766867818035793,1241760737220892767724877393⟩,⟨1241760737220892767724877393,1241760737222017568120092241⟩,⟨21759963863693435281618473985,1241760737220892767724877393⟩,⟨21759963863694560082013688833,1241760774114380915142932049⟩,⟨1241760774114380915142932049,42506361056668773834405457⟩,⟨42506361056668773834405457,43714106284662685597808209⟩,⟨43714106284662685597808209,43712925693041969260246609⟩,⟨43712925693041969260246609,43712924576149261672363601⟩,⟨22958011676339303588066202625,43712961469637409057912401⟩,⟨22958011639445815440680653825,43712961468511509151070801⟩,⟨22958011639446941340587495425,43712998361999656570141265⟩,⟨43712998361999656570141265,43712998363125556476982865⟩,⟨43712998363125556476982865,43712998399154353494898257⟩,⟨22958011602516298496243667969,43712998399120268634437201⟩,⟨22958011602516332581104129025,43712998399120268634437170⟩,⟨43712998399120268634437170,43712998435149065619846706⟩,⟨43712998435149065619846706,44884145322900737632843314⟩,⟨44884145322900737632843314,44846366391037781544875570⟩,⟨44846366391037781544875570,44846366427066578563806770⟩,⟨44846366427066578563806770,44846367579988083169605170⟩,⟨44846367579988083169605170,46055293399602712343262770⟩,⟨22955669307515850137395303456,46093072331465668431230514⟩,⟨46093072331465668431230514,46130851263328625591891506⟩,⟨46130851263328625591891506,46130851263328625591891537⟩,⟨46130851263328625591891537,46130851263362710452352593⟩,⟨46130851263362710452352593,46130851263362711525045841⟩,⟨46130851263362711525045841,46130814405903361124906577⟩,⟨46130814405903361124906577,46131994997524078535161425⟩,⟨22955592605917928771203404801,46133175589144794872723025⟩,⟨22955591425326308054865843201,46096577248902555122316881⟩,⟨46096577248902555122316881,46096540355414407703246417⟩,⟨46096540355414407703246417,47305465022107532271105617⟩,⟨47305465022107532271105617,48514390841722161412257361⟩,⟨22953210210073730688326308865,48514391994643665985549905⟩,⟨22953210208920809183753016321,48515572586264383363298897⟩,⟨22953209028329188466375267329,48516752024963596167755345⟩,⟨48516752024963596167755345,48516752060992358826980945⟩,⟨48516752060992358826980945,48478973129129402739013201⟩,⟨48478973129129402739013201,48478973129129403779200593⟩,⟨48478973129129403779200593,48478973165158200798163537⟩,⟨22953245627750294648940402689,47271227937164289034760785⟩,⟨22954453372978288560703805441,47309006869027246162915921⟩,⟨47309006869027246162915921,47310150567159816155116113⟩,⟨47310150567159816155116113,48519039493286297910719057⟩,⟨22953205561422166551827847169,48520220084907015321989713⟩,⟨48520220084907015321989713,49729145904521644496663121⟩,⟨49729145904521644496663121,49729144751600140963557969⟩,⟨49729144751600140963557969,49729144786503038075679313⟩,⟨22951995456128949811662886913,49729181679991185494749777⟩,⟨22951995419235461664243816449,49729181679991185462243921⟩,⟨22951995419235461664276322305,49729181678865285555402321⟩,⟨49729181678865285555402321,88414807906533419112445521⟩,⟨88414807906533419112445521,88415988498154102164010577⟩,⟨88415988498154102164010577,88415988498154103237719633⟩,⟨88415988498154103237719633,89624914317768698052687441⟩,⟨89624914317768698052687441,89624914317803882424776272⟩,⟨89624914317803882424776272,128310540545472016014325328⟩,⟨128310540545472016014325328,128310503651983869668963920⟩,⟨128310503651983869668963920,128311684242478687173424720⟩,⟨128311684242478687173424720,129520610060967416441288272⟩,⟨129520610060967416441288272,129520610096995113948624464⟩,⟨22872203990818457735789941762,129520611249916618555438672⟩,⟨129520611249916618555438672,129521791841537335966741072⟩,⟨129521791841537335966741072,129521790688615831359926864⟩,⟨129521790688615831359926864,130730716508230460534632016⟩,⟨22870993884407222389203934210,1368670755793610735400201808⟩,⟨1368670755793610735400201808,1368670755794736635307043408⟩,⟨21633053845120716214431522818,1368708533573678087861906000⟩,⟨1368708533573678087861906000,1368709714165297705761581648⟩,⟨1368709714165297705761581648,1368709677271809558342511184⟩,⟨1368709677271809558342511184,2606649716557189833240586832⟩,⟨2606649716557189833240586832,2606687458595564642983193168⟩,⟨2606687458595564642983193168,2606687458595564677342930512⟩,⟨2606687458595564677342930512,2606687422854998034530674256⟩,⟨20395037178060454815207891970,3805941835912710175839200848⟩,⟨19195782765002742673899365378,3805943016468302096231540304⟩,⟨19195781584447150753507025922,3804734090649813366963676752⟩,⟨19196990510265639482774889474,3804771869581676324125353552⟩,⟨19196952731333776525613212674,3804809648513539280213321296⟩,⟨19196914952401913569525244930,3804809648513539279139612240⟩,⟨3804809648513539279139612240,3804809648514664079534827088⟩,⟨3804809648514664079534827088,3806018574334277609197905488⟩,⟨3806018574334277609197905488,3806018574334276544046016080⟩,⟨19195706026581176305692550146,3806018575487198047579121232⟩,⟨3806018575487198047579121232,3806019756078818764990424655⟩,⟨3806019756078818764990424655,5043959758470710892470445647⟩,⟨17957764842444741957268120579,5043960939062296425509660239⟩,⟨5043960939062296425509660239,5043998717994159382671368783⟩,⟨17957725882921293467067197443,5043998717959256485559247439⟩,⟨17957725882956196364179318787,5045207643742842317714989647⟩,⟨5045207643742842317714989647,5045207643742842317715021391⟩,⟨17956516957172610532023544835,5045207643706813555055795791⟩,⟨17956516957208639294682770435,6283147682992193828881178191⟩,⟨6283147682992193828881178191,6283185461924055686531259983⟩,⟨6283185461924055686531259983,6283186642515676403942563375⟩,⟨16718537958399776445796002851,6281977716696061809127595567⟩,⟨6281977716696061809127595567,6283186642515676403942563375⟩,⟨6283186642515676403942563375,6283186643668597908549409327⟩,⟨6283186643668597908549409327,6284395569487086637817272879⟩,⟨6284395569487086637817272879,6284395569523115400476498479⟩,⟨16717329031392337449262067747,6284357790591253542826416687⟩,⟨6284357790591253542826416687,7522297829876633817725539887⟩,⟨7522297829876633817725539887,7522297829876669002097628687⟩,⟨7522297829876669002097628687,7522260050944806044935951887⟩,⟨7522260050944806044935951887,7522260050979708942048073231⟩,⟨15479464549935743907690492995,8760200089112167712340350479⟩,⟨14241524511803285137398215747,8760200089112167712340350448⟩,⟨8760200089112167712340350448,8760200089112167713414091248⟩,⟨8760200089112167713414091248,8761409014931782342588797392⟩,⟨8761409014931782342588797392,8761409014967811139607761328⟩,⟨14240315585947641710130804898,8761409014967812204759650736⟩,⟨14240315585947640644978915490,9999311275321329522497065392⟩,⟨13002413325594123327241500834,9999311275322455422403907984⟩,⟨9999311275322455422403907984,9999273497543513969849045392⟩,⟨9999273497543513969849045392,9999273497543513935489339792⟩,⟨9999273497543513935489339792,9999235718611650979401372048⟩,⟨13002488882303801870337194178,9999235718611652078912999792⟩,⟨13002488882303800770825566434,11237175757897032319452385648⟩,⟨11237175757897032319452385648,11237175757897032319452418384⟩,⟨11237175757897032319452418384,11235966832113446487296676176⟩,⟨11235966832113446487296676176,11235966833266367957543784784⟩,⟨11235966833266367957543784784,11235966833266366858032189776⟩,⟨11765757767649085991706376450,12473906872551747132931313968⟩,⟨12473906872551747132931313968,12473906873704668637538160912⟩,⟨12473906873704668637538160912,12473906873703542737631351056⟩,⟨12473906873703542737631351056,12473906873703542704345354512⟩,⟨12473906873703542704345354512,12473906873703542705419096304⟩,⟨10527817727211910144319469922,12473906873703542739778834640⟩,⟨12473906873703542739778834640,13711846912988921915166331088⟩,⟨13711846912988921915166331088,13711846914141842320261550288⟩,⟨13711846914141842320261550288,13750532503476022306433044688⟩,⟨13750532503476022306433044688,13750532503476021207995158736⟩,⟨13750532503476021207995158736,13750532503476020142843269328⟩,⟨13750532503476020142843269328,13750532503476020142875775184⟩] ++ h1
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def z0 : State := ⟨13903988092113316424266847567,[⟨13903988092113316424266847567,13865302465885648325035988303⟩,⟨13865302465885648325035988303,13826616839657980191445391695⟩,⟨9175107761257472658293174531,13826654618589843148573546831⟩,⟨13826654618589843148573546831,13788006771294037972144658767⟩,⟨13788006771294037972144658767,13788006771330031584791533903⟩,⟨13788006771330031584791533903,13788005590738410867380230480⟩,⟨13788005590738410867380230480,13749319964510742733823187280⟩,⟨13749319964510742733823187280,12511379925225362458924063088⟩,⟨12511379925225362458924063088,12472694298997695424845093232⟩,⟨10529030301917757424893472994,12472694298997696524323166576⟩,⟨10529030301917756325415399650,12472656520065834666673084784⟩,⟨12472656520065834666673084784,11234716480780454391773993328⟩,⟨11234716480780454391773993328,11234716480780454357414255984⟩,⟨11234716480780454357414255984,11234716480780454356340515184⟩,⟨11767008120134998493398051042,11234716480780454389626511728⟩,⟨11767008120134998460112054498,11234716480780455488064397680⟩,⟨11767008120134997361674168546,11234716480780456553216287088⟩,⟨11234716480780456553216287088,11234716479627535048609440144⟩,⟨11234716479627535048609440144,11234678700695672091481285008⟩,⟨11234678700695672091481285008,11234678700695672090441097616⟩,⟨11234678700695672090441097616,11233469774876057461266391472⟩,⟨11768254826039395388472174754,11233469774876058560778018224⟩,⟨11768254826039394288960548002,11233507553807921516865985968⟩,⟨11233507553807921516865985968,9995567514522542341478489520⟩,⟨9995567514522542341478489520,8757627475237162066579366320⟩,⟨14244097125678290783159199906,8757627475237163166090961328⟩,⟨8757627475237163166090961328,8757627475237163166090929584⟩,⟨8757627475237163166090929584,8757627475237163131764745648⟩,⟨8757627475237163131764745648,8757627475236037231857903056⟩,⟨14244097125679415617880663170,9995567514521417506756994512⟩,⟨13006157086394035342981571714,10034253140749085639273850320⟩,⟨12967471460166367210464715906,10035462066567574368541713872⟩,⟨10035462066567574368541713872,10035462066567574367469020624⟩,⟨10035462066567574367469020624,10035462065414653962373801424⟩,⟨10035462065414653962373801424,10035462065414653962407323088⟩,⟨10035462065414653962407323088,10035462064261732457800477136⟩,⟨10035462064261732457800477136,10035462064261697273428388305⟩,⟨10035462064261697273428388305,9996776438034029139838839249⟩,⟨9996776438034029139838839249,8758836398748648864973269457⟩,⟨8758836398748648864973269457,8758836398747524064578054609⟩,⟨8758836398747524064578054609,8758836398746398164671213009⟩,⟨8758836398746398164671213009,8758835218154777447259909617⟩,⟨14242889382760675402478656609,8758835218154777481619615217⟩,⟨8758835218154777481619615217,8757626292335163951956536817⟩,⟨8757626292335163951956536817,8757626292335163917596831217⟩,⟨8757626292335163917596831217,8756417366515549288422126065⟩,⟨14245307234399903561316440161,8756417403409037434767487473⟩,⟨8756417403409037434767487473,8755208477590548705499623921⟩,⟨14246516123324904144238942305,8755246256522411628301595121⟩,⟨8755246256522411628301595121,8755245075930792010401919473⟩,⟨8755245075930792010401919473,7517305036645411735502828017⟩,⟨7517305036645411735502828017,7478619447311231749331333617⟩,⟨7478619447311231749331333617,6240717186957714431593918961⟩,⟨6240717186957714431593918961,6239508262291021307026059761⟩,⟨6239508262291021307026059761,5001568223005641066486673905⟩,⟨18000156377909811783251892321,5001568259899129213904728561⟩,⟨18000156341016323635833837665,5001568259899130313416356305⟩,⟨18000156341016322536322209921,5001568259900256213323197905⟩,⟨18000156341015196636415368321,5001606038832119170484874705⟩,⟨18000118562083333679253691521,5001643817763982127613029841⟩,⟨18000080783151470722125536385,5001643817763982127579508177⟩,⟨5001643817763982127579508177,5001642637173487310075047377⟩,⟨5001642637173487310075047377,5001641456581866592663744977⟩,⟨5001641456581866592663744977,5001640277143167379859288529⟩,⟨18000084323772285469879277697,5001640277143167414185472465⟩,⟨5001640277143167414185472465,5001640277143133329325011409⟩,⟨5001640277143133329325011409,3763700274751241201844990417⟩,⟨19238024326164211647893575809,3763700274751242301356618192⟩,⟨3763700274751242301356618192,3762529127863490629343621584⟩,⟨19239195473051962220394944642,3762529127864616529250464176⟩,⟨19239195473050836320488102050,3762529127864616529250465168⟩,⟨3762529127864616529250465168,3761320202045001900075791760⟩,⟨19240404398870450949662774466,3761320203197923404682638704⟩,⟨19240404397717529445055927522,3761320240091411552068187504⟩,⟨3761320240091411552068187504,3761356838431653791818593648⟩,⟨3761356838431653791818593648,3761356838395626094311257456⟩,⟨19240367762519826755427308770,3761356839548547598918103408⟩,⟨3761356839548547598918103408,3761356838395626094311257456⟩,⟨3761356838395626094311257456,3760147912576011499496289648⟩,⟨3760147912576011499496289648,3760147912574885599589448048⟩,⟨3760147912574885599589448048,3760147911421964094982601104⟩,⟨19241576689493488754755965122,3760111313081721855232194960⟩,⟨3760111313081721855232194960,3758902424155595373476592016⟩,⟨3758902424155595373476592016,3758902424119566576457628049⟩,⟨3758902424119566576457628049,3758864645187703619295951249⟩,⟨3758864645187703619295951249,3758864645186577719389108657⟩,⟨19242859955728875130349457569,3758864682080065832448473521⟩,⟨19242859918835387017290092705,3758864682044072219801598385⟩,⟨3758864682044072219801598385,3757655756224457590660446641⟩,⟨3757655756224457590660446641,3757655756188428793641483697⟩,⟨3757655756188428793641483697,3757655756152399996622519761⟩,⟨19244068844763052853116046465,3757656935591099209426976209⟩,⟨19244067665324353640311590017,3757619193552724399684369873⟩,⟨19244105407362728450054196353,3757619193517821502572248529⟩,⟨3757619193517821502572248529,3757581414585958579770277329⟩,⟨3757581414585958579770277329,3757581413433037075163463121⟩,⟨3757581413433037075163463121,3757543634501174118035307985⟩,⟨19244180966414278731703258241,3757544815056766038427647441⟩,⟨19244179785858686811310918785,3757544850797332681239903697⟩,⟨3757544850797332681239903697,3757544850761303884220972497⟩,⟨3757544850761303884220972497,3757544850761303884220971505⟩,⟨3757544850761303884220971505,3757544849608382413973862897⟩,⟨3757544849608382413973862897,3757543669016761696562592241⟩,⟨19244180931898691153175973985,3757543705874221046962731505⟩,⟨3757543705874221046962731505,3757543705838192284303505905⟩,⟨3757543705838192284303505905,3757543705837066384396696049⟩,⟨3757543705837066384396696049,3757543704684144879823403505⟩,⟨3757543704684144879823403505,3757543704648116082837993969⟩,⟨19244180896267336766900572257,3757543705765008790425876977⟩,⟨3757543705765008790425876977,3757542562066876220433676785⟩,⟨3757542562066876220433676785,3757541381475255537382111729⟩,⟨3757541381475255537382111729,2519601342189875262484036081⟩,⟨2519601342189875262484036081,2519600161598254545106287089⟩,⟨2519600161598254545106287089,2519598982159555332301830641⟩,⟨2519598982159555332301830641,2480913355931887199784974833⟩,⟨20520811244983565649953591393,2480913355931887199784975825⟩,⟨20520811244983565649953590401,2480913392824249447297236433⟩,⟨2480913392824249447297236433,2479704467004634818123578833⟩,⟨2479704467004634818123578833,2479703286449042897731239377⟩,⟨2479703286449042897731239377,2479739884789285137481645521⟩,⟨20521984716126167712256920705,2479777663685119297624391121⟩,⟨2479777663685119297624391121,2479777663685119297624390129⟩,⟨2479777663685119297624390129,2479777663685119263298206193⟩,⟨2479777663685119263298206193,2479777663685118163786578418⟩,⟨2479777663685118163786578418,2479777663683992263913290226⟩,⟨20521946937231460585825276000,2479778844239584184305629682⟩,⟨2479778844239584184305629682,2479778844203555387287714290⟩,⟨2479778844203555387287714290,2479778844203520202915625490⟩,⟨2479778844203520202915625490,2479778844203485018543537682⟩,⟨20521945756711967831195028544,2479742245863242778793131538⟩,⟨2479742245863242778793131538,2479704466931379821632470546⟩,⟨20522020133984073028106095680,2479704503824867969051541010⟩,⟨20522020097090584880687025216,3716435617290633614775959058⟩,⟨3716435617290633614775959058,3716435617289507749228854802⟩,⟨3716435617289507749228854802,3716435617289507749262376466⟩,⟨19285288983625945100476189760,3716436796728206962066832914⟩,⟨3716436796728206962066832914,3716436795575285457461034514⟩,⟨19285287805340167392277531712,4954376834824636935341194770⟩,⟨18047347766090815914397371456,4993062461052305067858050578⟩,⟨18008662139863147781880515648,4993062497945758030905064978⟩,⟨18008662102969694818833501248,4994271423729343863060807186⟩,⟨4994271423729343863060807186,4993062497945758030905064978⟩,⟨4993062497945758030905064978,4954376871718089898388209170⟩,⟨4954376871718089898388209170,3716436832468738420508048914⟩,⟨3716436832468738420508048914,3716436832468703236169514514⟩,⟨3716436832468703236169514514,3716435651877082518759259666⟩,⟨3716435651877082518759259666,3716434472438383305954803218⟩,⟨19285290128477069543783763008,3716434472438383340314508818⟩,⟨3716434472438383340314508818,2479703358972617694590090770⟩,⟨2479703358972617694590090770,2479665580076783534447345170⟩,⟨20522059020838669315291221056,2479665580076818718785879570⟩,⟨20522059020838634130952686656,2479665580077944618692689426⟩,⟨20522059020837508231045876800,2479665580079070484239793682⟩,⟨2479665580079070484239793682,2479665543185617521192779282⟩,⟨20522059057729835328545786944,2479665543186743421066067474⟩,⟨20522059057728709428672498752,2479665543186743455392251410⟩,⟨20522059057728709394346314816,2479665543186743455358729746⟩,⟨2479665543186743455358729746,2479665506294381207846469138⟩,⟨2479665506294381207846469138,2479665469400893094787104274⟩] ++ h0⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def z1 : State := ⟨13903988092113316424266847567,[⟨13903988092113316424266847567,13826616839657980191445391695⟩,⟨9175107761257472658293174531,13826654618589843148573546831⟩,⟨13826654618589843148573546831,12472694298997695424845093232⟩,⟨10529030301917757424893472994,12472656520065834666673084784⟩,⟨12472656520065834666673084784,11234716480780454356340515184⟩,⟨11767008120134998493398051042,11234716480780456553216287088⟩,⟨11234716480780456553216287088,11233469774876057461266391472⟩,⟨11768254826039395388472174754,11233507553807921516865985968⟩,⟨11233507553807921516865985968,8757627475237162066579366320⟩,⟨14244097125678290783159199906,8757627475237163166090961328⟩,⟨8757627475237163166090961328,8757627475236037231857903056⟩,⟨14244097125679415617880663170,10035462066567574368541713872⟩,⟨10035462066567574368541713872,8758835218154777447259909617⟩,⟨14242889382760675402478656609,8758835218154777481619615217⟩,⟨8758835218154777481619615217,8756417366515549288422126065⟩,⟨14245307234399903561316440161,8756417403409037434767487473⟩,⟨8756417403409037434767487473,8755208477590548705499623921⟩,⟨14246516123324904144238942305,8755246256522411628301595121⟩,⟨8755246256522411628301595121,5001568223005641066486673905⟩,⟨18000156377909811783251892321,5001643817763982127579508177⟩,⟨5001643817763982127579508177,5001640277143167379859288529⟩,⟨18000084323772285469879277697,5001640277143167414185472465⟩,⟨5001640277143167414185472465,3763700274751241201844990417⟩,⟨19238024326164211647893575809,3763700274751242301356618192⟩,⟨3763700274751242301356618192,3762529127863490629343621584⟩,⟨19239195473051962220394944642,3762529127864616529250465168⟩,⟨3762529127864616529250465168,3761320202045001900075791760⟩,⟨19240404398870450949662774466,3761320240091411552068187504⟩,⟨3761320240091411552068187504,3761356838395626094311257456⟩,⟨19240367762519826755427308770,3761356839548547598918103408⟩,⟨3761356839548547598918103408,3760147911421964094982601104⟩,⟨19241576689493488754755965122,3760111313081721855232194960⟩,⟨3760111313081721855232194960,3758864645186577719389108657⟩,⟨19242859955728875130349457569,3758864682044072219801598385⟩,⟨3758864682044072219801598385,3757655756152399996622519761⟩,⟨19244068844763052853116046465,3757619193517821502572248529⟩,⟨3757619193517821502572248529,3757543634501174118035307985⟩,⟨19244180966414278731703258241,3757544850797332681239903697⟩,⟨3757544850797332681239903697,3757543669016761696562592241⟩,⟨19244180931898691153175973985,3757543705874221046962731505⟩,⟨3757543705874221046962731505,3757543704648116082837993969⟩,⟨19244180896267336766900572257,3757543705765008790425876977⟩,⟨3757543705765008790425876977,2480913355931887199784974833⟩,⟨20520811244983565649953591393,2480913392824249447297236433⟩,⟨2480913392824249447297236433,2479739884789285137481645521⟩,⟨20521984716126167712256920705,2479777663685119297624391121⟩,⟨2479777663685119297624391121,2479777663683992263913290226⟩,⟨20521946937231460585825276000,2479778844239584184305629682⟩,⟨2479778844239584184305629682,2479778844203485018543537682⟩,⟨20521945756711967831195028544,2479742245863242778793131538⟩,⟨2479742245863242778793131538,2479704466931379821632470546⟩,⟨20522020133984073028106095680,3716435617290633614775959058⟩,⟨3716435617290633614775959058,3716435617289507749262376466⟩,⟨19285288983625945100476189760,3716436796728206962066832914⟩,⟨3716436796728206962066832914,3716436795575285457461034514⟩,⟨19285287805340167392277531712,4994271423729343863060807186⟩,⟨4994271423729343863060807186,3716434472438383305954803218⟩,⟨19285290128477069543783763008,3716434472438383340314508818⟩,⟨3716434472438383340314508818,2479665580076783534447345170⟩,⟨20522059020838669315291221056,2479665580079070484239793682⟩,⟨2479665580079070484239793682,2479665543185617521192779282⟩,⟨20522059057729835328545786944,2479665543186743455358729746⟩,⟨2479665543186743455358729746,2479665469400893094787104274⟩] ++ h0⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def z2 : State := ⟨13903988092113316424266847567,[⟨13903988092113316424266847567,13826616839657980191445391695⟩,⟨9175107761257472658293174531,13826654618589843148573546831⟩,⟨13826654618589843148573546831,12472694298997695424845093232⟩,⟨10529030301917757424893472994,12472656520065834666673084784⟩,⟨12472656520065834666673084784,11234716480780454356340515184⟩,⟨11767008120134998493398051042,11234716480780456553216287088⟩,⟨11234716480780456553216287088,11233469774876057461266391472⟩,⟨11768254826039395388472174754,11233507553807921516865985968⟩,⟨11233507553807921516865985968,8757627475237162066579366320⟩,⟨14244097125678290783159199906,8757627475237163166090961328⟩,⟨8757627475237163166090961328,8757627475236037231857903056⟩,⟨14244097125679415617880663170,10035462066567574368541713872⟩,⟨10035462066567574368541713872,8758835218154777447259909617⟩,⟨14242889382760675402478656609,8758835218154777481619615217⟩,⟨8758835218154777481619615217,8756417366515549288422126065⟩,⟨14245307234399903561316440161,8756417403409037434767487473⟩,⟨8756417403409037434767487473,8755208477590548705499623921⟩,⟨14246516123324904144238942305,8755246256522411628301595121⟩,⟨8755246256522411628301595121,5001568223005641066486673905⟩,⟨18000156377909811783251892321,5001643817763982127579508177⟩,⟨5001643817763982127579508177,5001640277143167379859288529⟩,⟨18000084323772285469879277697,5001640277143167414185472465⟩,⟨5001640277143167414185472465,3763700274751241201844990417⟩,⟨19238024326164211647893575809,3763700274751242301356618192⟩,⟨3763700274751242301356618192,3762529127863490629343621584⟩,⟨19239195473051962220394944642,3762529127864616529250465168⟩,⟨3762529127864616529250465168,3761320202045001900075791760⟩,⟨19240404398870450949662774466,3761320240091411552068187504⟩,⟨3761320240091411552068187504,3761356838395626094311257456⟩,⟨19240367762519826755427308770,3761356839548547598918103408⟩,⟨3761356839548547598918103408,3760147911421964094982601104⟩,⟨19241576689493488754755965122,3760111313081721855232194960⟩,⟨3760111313081721855232194960,3758864645186577719389108657⟩,⟨19242859955728875130349457569,3758864682044072219801598385⟩,⟨3758864682044072219801598385,3757655756152399996622519761⟩,⟨19244068844763052853116046465,3757619193517821502572248529⟩,⟨3757619193517821502572248529,3757543634501174118035307985⟩,⟨19244180966414278731703258241,3757544850797332681239903697⟩,⟨3757544850797332681239903697,3757543669016761696562592241⟩,⟨19244180931898691153175973985,3757543705874221046962731505⟩,⟨3757543705874221046962731505,3757543704648116082837993969⟩,⟨19244180896267336766900572257,3757543705765008790425876977⟩,⟨3757543705765008790425876977,2480913355931887199784974833⟩,⟨20520811244983565649953591393,2480913392824249447297236433⟩,⟨2480913392824249447297236433,2479739884789285137481645521⟩,⟨20521984716126167712256920705,2479777663685119297624391121⟩,⟨2479777663685119297624391121,2479777663683992263913290226⟩,⟨20521946937231460585825276000,2479778844239584184305629682⟩,⟨2479778844239584184305629682,2479778844203485018543537682⟩,⟨20521945756711967831195028544,2479742245863242778793131538⟩,⟨2479742245863242778793131538,2479704466931379821632470546⟩,⟨20522020133984073028106095680,3716435617290633614775959058⟩,⟨3716435617290633614775959058,3716435617289507749262376466⟩,⟨19285288983625945100476189760,3716436796728206962066832914⟩,⟨3716436796728206962066832914,3716436795575285457461034514⟩,⟨19285287805340167392277531712,4994271423729343863060807186⟩,⟨4994271423729343863060807186,3716434472438383305954803218⟩,⟨19285290128477069543783763008,3716434472438383340314508818⟩,⟨3716434472438383340314508818,2479665580076783534447345170⟩,⟨20522059020838669315291221056,2479665580079070484239793682⟩,⟨2479665580079070484239793682,2479665543185617521192779282⟩,⟨20522059057729835328545786944,2479665543186743455358729746⟩,⟨2479665543186743455358729746,1241760737222017568120092241⟩,⟨21759963863693435281618473985,1241760774114380915142932049⟩,⟨1241760774114380915142932049,43712924576149261672363601⟩,⟨22958011676339303588066202625,43712998361999656570141265⟩,⟨43712998361999656570141265,43712998399154353494898257⟩,⟨22958011602516298496243667969,43712998399120268634437170⟩,⟨43712998399120268634437170,46055293399602712343262770⟩,⟨22955669307515850137395303456,46093072331465668431230514⟩,⟨46093072331465668431230514,46131994997524078535161425⟩,⟨22955592605917928771203404801,46096577248902555122316881⟩,⟨46096577248902555122316881,48514390841722161412257361⟩,⟨22953210210073730688326308865,48516752024963596167755345⟩,⟨48516752024963596167755345,48478973165158200798163537⟩,⟨22953245627750294648940402689,47309006869027246162915921⟩,⟨47309006869027246162915921,48519039493286297910719057⟩,⟨22953205561422166551827847169,48520220084907015321989713⟩,⟨48520220084907015321989713,49729144786503038075679313⟩,⟨22951995456128949811662886913,49729181678865285555402321⟩,⟨49729181678865285555402321,129520610096995113948624464⟩,⟨22872203990818457735789941762,129520611249916618555438672⟩,⟨129520611249916618555438672,130730716508230460534632016⟩,⟨22870993884407222389203934210,1368670755793610735400201808⟩,⟨1368670755793610735400201808,1368670755794736635307043408⟩,⟨21633053845120716214431522818,1368708533573678087861906000⟩,⟨1368708533573678087861906000,2606687422854998034530674256⟩,⟨20395037178060454815207891970,3804809648513539279139612240⟩,⟨3804809648513539279139612240,3806018574334276544046016080⟩,⟨19195706026581176305692550146,3806018575487198047579121232⟩,⟨3806018575487198047579121232,5043959758470710892470445647⟩,⟨17957764842444741957268120579,5043960939062296425509660239⟩,⟨5043960939062296425509660239,5043998717994159382671368783⟩,⟨17957725882921293467067197443,5045207643742842317714989647⟩,⟨5045207643742842317714989647,5045207643742842317715021391⟩,⟨17956516957172610532023544835,6283147682992193828881178191⟩,⟨6283147682992193828881178191,6283186642515676403942563375⟩,⟨16718537958399776445796002851,6281977716696061809127595567⟩,⟨6281977716696061809127595567,6284395569523115400476498479⟩,⟨16717329031392337449262067747,6284357790591253542826416687⟩,⟨6284357790591253542826416687,7522260050979708942048073231⟩,⟨15479464549935743907690492995,8760200089112167712340350448⟩,⟨8760200089112167712340350448,8761409014967811139607761328⟩,⟨14240315585947641710130804898,9999311275322455422403907984⟩,⟨9999311275322455422403907984,9999235718611650979401372048⟩,⟨13002488882303801870337194178,11237175757897032319452385648⟩,⟨11237175757897032319452385648,11235966833266366858032189776⟩,⟨11765757767649085991706376450,12473906872551747132931313968⟩,⟨12473906872551747132931313968,12473906873703542705419096304⟩,⟨10527817727211910144319469922,12473906873703542739778834640⟩,⟨12473906873703542739778834640,13750532503476020142875775184⟩] ++ h1⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def z3 : State := ⟨13903988092113316424266847567,[⟨13903988092113316424266847567,9097736508802136425471718659⟩,⟨9097736508802136425471718659,13903988092113316424266847567⟩,⟨9097736508802136425471718659,19195819503889080318663368834⟩,⟨3805905097026372531075197392,12966262534347878481196852354⟩,⟨10035462066567574368541713872,8758835218154777447259909617⟩,⟨14242889382760675402478656609,8758835218154777481619615217⟩,⟨8758835218154777481619615217,8756417366515549288422126065⟩,⟨14245307234399903561316440161,8756417403409037434767487473⟩,⟨8756417403409037434767487473,8755208477590548705499623921⟩,⟨14246516123324904144238942305,8755246256522411628301595121⟩,⟨8755246256522411628301595121,5001568223005641066486673905⟩,⟨18000156377909811783251892321,5001643817763982127579508177⟩,⟨5001643817763982127579508177,5001640277143167379859288529⟩,⟨18000084323772285469879277697,5001640277143167414185472465⟩,⟨5001640277143167414185472465,3763700274751241201844990417⟩,⟨19238024326164211647893575809,3763700274751242301356618192⟩,⟨3763700274751242301356618192,3762529127863490629343621584⟩,⟨19239195473051962220394944642,3762529127864616529250465168⟩,⟨3762529127864616529250465168,3761320202045001900075791760⟩,⟨19240404398870450949662774466,3761320240091411552068187504⟩,⟨3761320240091411552068187504,3761356838395626094311257456⟩,⟨19240367762519826755427308770,3761356839548547598918103408⟩,⟨3761356839548547598918103408,3760147911421964094982601104⟩,⟨19241576689493488754755965122,3760111313081721855232194960⟩,⟨3760111313081721855232194960,3758864645186577719389108657⟩] ++ h3⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def z4 : State := ⟨13903988092113316424266847567,[⟨13903988092113316424266847567,9097736508802136425471718659⟩,⟨9097736508802136425471718659,13903988092113316424266847567⟩,⟨9097736508802136425471718659,9097736508802136425471718659⟩,⟨13903988092113316424266847567,1240740519350036292930355762⟩,⟨21760984081565416556808210464,3758864645186577719389108657⟩] ++ h3⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def z5 : State := ⟨13903988092113316424266847567,[⟨13903988092113316424266847567,9097736508802136425471718659⟩,⟨13903988092113316424266847567,1240739375615910110291280434⟩,⟨21760985225299542739447285792,2479666688035545661489724946⟩,⟨20522057912879907188248841280,2479704466931379821632470546⟩] ++ h4⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def z6 : State := ⟨13903988092113316424266847567,[⟨13903988092113316424266847567,9097736508802136425471718659⟩,⟨9097736508802136425471718659,13903988092113316424266847567⟩,⟨13903988092113316424266847567,9097736508802136425471718659⟩,⟨13903988092113316424266847567,3797659836708387699008455218⟩,⟨19204064764207065150730111008,22958994114197328707130041345⟩,⟨42730486718124142608524881,20481938316253324419171190816⟩,⟨2519786284662128430567375410,42806044764208390796222033⟩,⟨22958918556151244458942344193,43712998399154353494898257⟩] ++ h5⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def z7 : State := ⟨13903988092113316424266847567,[⟨13903988092113316424266847567,9097736508802136425471718659⟩,⟨9097736508802136425471718659,13903988092113316424266847567⟩,⟨9097736508802136425471718659,21760985225299542739447285792⟩,⟨21760985225299542739447285792,1240739375615910110291280434⟩,⟨21760985225299542739447285792,22944365471234738257333007361⟩,⟨57359129680714592405558865,22952033198168450521278813185⟩,⟨49691402747002328459753041,22951995419236587564183163905⟩] ++ h6⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def z8 : State := ⟨13903988092113316424266847567,[⟨13903988092113316424266847567,9097736508802136425471718659⟩,⟨9097736508802136425471718659,13903988092113316424266847567⟩,⟨9097736508802136425471718659,21760985225299542739447285792⟩,⟨21760985225299542739447285792,1240739375615910110291280434⟩,⟨21760985225299542739447285792,12498037537731742369729167374⟩,⟨10503687063183710480009398852,20317777009625867681127539715⟩,⟨2683947591289585168611026511,17957763661853156424228905987⟩] ++ h7⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def z9 : State := ⟨13903988092113316424266847567,[⟨13903988092113316424266847567,9097736508802136425471718659⟩,⟨9097736508802136425471718659,13903988092113316424266847567⟩,⟨9097736508802136425471718659,21760985225299542739447285792⟩,⟨1240739375615910110291280434,11781560615228842713712855173⟩,⟨11220163985686610136025711053,3963030069153206097221552560⟩,⟨19038694531762246752517013666,9999311275322455422403907984⟩] ++ h8⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def z10 : State := ⟨13903988092113316424266847567,[⟨13903988092113316424266847567,9097736508802136425471718659⟩,⟨9097736508802136425471718659,13903988092113316424266847567⟩,⟨9097736508802136425471718659,21760985225299542739447285792⟩,⟨1240739375615910110291280434,11781560615228842713712855173⟩,⟨11220163985686610136025711053,8914790228599436511833131312⟩,⟨8914790228599436511833131312,14086934372316016337905434914⟩,⟨8914790228599436511833131312,7974492055809418318873542050⟩] ++ h9⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def z11 : State := ⟨13903988092113316424266847567,[⟨13903988092113316424266847567,9097736508802136425471718659⟩,⟨9097736508802136425471718659,13903988092113316424266847567⟩,⟨9097736508802136425471718659,21760985225299542739447285792⟩,⟨1240739375615910110291280434,11781560615228842713712855173⟩,⟨11220163985686610136025711053,7794078216074890676955056398⟩,⟨15207646384840562172783509828,17658950718801569540961766573⟩,⟨17658950718801569540961766573,16421010679516189266062642350⟩,⟨6580713921399263583675923876,16421010680670236667355139246⟩,⟨16421010680670236667355139246,10267612460323606241686686928⟩,⟨12734112140591846608051879298,11466868053971813200499674320⟩,⟨11466868053971813200499674320,11466868017078322819732181232⟩,⟨11534856583837130030006384994,13943957021467572097724518640⟩,⟨13943957021467572097724518640,13904062469421415234866057488⟩,⟨9097662131494037614872508738,13904063649977042339630485775⟩,⟨13904063649977042339630485775,13903988092113316424266847567⟩]⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def z12 : State := ⟨22960239638357254880688737312,[⟨22960239638357254880688737312,41484962558197969049828914⟩,⟨41484962558197969049828914,22960239638357254880688737312⟩,⟨22960239638357254880688737312,41484962558197969049828914⟩,⟨22960239638357254880688737312,1240739375615910110291280434⟩,⟨21760985225299542739447285792,11220163985686610136025711053⟩,⟨11781560615228842713712855173,17724669455429062348826264967⟩,⟨5277055145486390500912301259,7752973521914083218828890479⟩,⟨15248751079001369630909675747,22960239638357254880688737312⟩]⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def z13 : State := ⟨22960502872239977127785629728,[⟨22960502872239977127785629728,41221728675475721952936498⟩,⟨41221728675475721952936498,22960502872239977127785629728⟩,⟨41221728675475721952936498,11702792724147205644657068165⟩,⟨11298931876768247205081498061,7872658543008034669337053453⟩,⟨15129066057907418180401512773,22960502872239977127785629728⟩]⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def s0 : List ℕ := [2048,2050,2050,2050,2050,2050,1027,2052,2052,1029,1029,2054,2054,2054,1031,2056,2058,2058,1035,1035,2060,2060,2060,2060,2060,2060,2060,2060,2060,2062,2062,2066,2066,2066,2066,2066,1043,1043,1043,1043,1043,2068,2068,2070,1049,1051,2076,2078,2078,2078,2080,2080,2080,1057,2082,2082,1059,1059,2084,2084,1061,2086,2086,2086,2088,2088,2088,2090,2090,2090,2090,2090,1067,2092,2092,2094,2094,2094,2096,2096,1075,2100,1079,1079,1079,2104,2104,2104,2104,2104,2106,1083,1083,1085,1085,2110]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def c0 : trace 19 23001724600915452849738566226 z0 z1 s0 = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def s1 : List ℕ := [2110,2110,2110,2110,2110,2110,2110,2110,2110,2110,2110,2110,1087,2112,2112,2112,1089,1089,2114,1091,2116,2116,2116,2116,2116,2118,2118,2118,2118,2118,1095,2120,2120,1097,1097,2122,2122,2122,1099,2124,2126,2126,1103,1103,2128,2128,2128,2128,2128,2128,2128,2128,2128,2130,2130,2134,2134,2134,2134,2134,1111,1111,1111,1111,1111,2136,2136,2138,1117,1119,2144,2146,2146,2146,2148,2148,2148,1125,2150,2150,1127,1127,2152,2152,1129,2154,2154,2154,2156,2156,2156,2158,2158,2158,2158,2158]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def c1 : trace 19 23001724600915452849738566226 z1 z2 s1 = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def s2 : List ℕ := [1135,2160,2160,2162,2162,2162,2164,2164,1143,2168,1147,1147,1147,2172,2172,2172,2172,2172,2174,1151,1151,1153,1153,2178,2178,2178,2178,2178,2178,2178,2178,2178,2178,2178,2178,2178,1155,2180,2180,2180,1157,1157,2182,1159,2184,2184,2184,4096,4099,5122,5121,102176002212379299575537156889604,1027,74528657480107101597464319261699,1026,3073,1026,4099,5122,5121,92034797410553464073292746726404,1027,74528657480107101597464319261699,1026,3073,1026,4099,5122,5121,92024893880794447775632949910532,1027,74528657480107101597464319261699,1026,3073,1026,4099,5122,5121,31177974554849267146605131602948,1027,74528657480107101597464319261699,1026,3073,1026,4099,5122,5121,31177974554840043774568017042436,1027,74528657480107101597464319261699,1026,3073,1026,4099,5122,5121]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def c2 : trace 19 23001724600915452849738566226 z2 z3 s2 = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def s3 : List ℕ := [20641238163424052311263442516996,1027,74528657480107101597464319261699,1026,3073,1026,4099,5122,5121,20641238163424052311263442516996,1027,74528657480107101597464319261699,1026,3073,1026,4099,5122,5121,20641238163424052311263442516996,1027,74528657480107101597464319261699,1026,3073,1026,4099,5122,5121,20314654418486275094642270551044,1027,74528657480107101597464319261699,1026,3073,1026,20314654418486275094367661079554,1025,4099,5122,5121,20314635085127117598077010983940,1027,74528657480107101597464319261699,1026,3073,1026,4099,5122,5121,10173740070539973859198107794436,1027,74528657480107101597464319261699,1026,3073,1026,4099,5122,5121,10173740070539973859198107794436,1027,74528657480107101597464319261699,1026,3073,1026,4099,5122,5121,10173740070539973859198107794436,1027,74528657480107101597464319261699,1026,3073,1026,4099,5122,5121,10174049552598325450227373726724,1027,74528657480107101597464319261699,1026,3073,1026,4099,5122,5121,10174049552598325450227373726724,1027,74528657480107101597464319261699,1026,3073,1026,4099,5122,5121,10164146334515497311685474409476,1027,74528657480107101597464319261699,1026]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def c3 : trace 19 23001724600915452849738566226 z3 z4 s3 = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def s4 : List ℕ := [3073,1026,10164146334220637636882273295362,1025,4099,5122,5121,10164146334220637636882273295364,1027,74528657480107101597464319261699,1026,3073,1026,10164155996182461588176380517378,1025,4099,5122,5121,10164155996182461588176380517380,1027,74528657480107101597464319261699,1026,3073,1026,4099,5122,5121,10164155996182461588176380517380,1027,74528657480107101597464319261699,1026,3073,1026,4099,5122,5121,10164155996182461588176380517380,1027,74528657480107101597464319261699,1026,3073,1026,4099,5122,5121,10164136965045535623506169322500,1027,74528657480107101597464319261699,1026,3073,1026,4099,5122,5121,10164136965045535623506169322500,1027,74528657480107101597464319261699,1026,3073,4100,5123,5122,5121,20314029136184591186088301583365,1028,10164136965045535623506169322500,1027,74528657480107101597464319261699,1026,3073,1027,4100,5123,5122,5121,20313709979472488558080301358085,1028,10164136965045535623506169322500,1027,74528657480107101597464319261699,1026,3073,1027,20313429508387190058923826764803,1026,4100,5123,5122,5121,20313429508387190058923826764805,1028,10164136965045535623506169322500,1027,74528657480107101597464319261699,1026,3073]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def c4 : trace 19 23001724600915452849738566226 z4 z5 s4 = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def s5 : List ℕ := [1027,30444731092130197132355284655107,1026,4100,5123,5122,5121,30444731092120974042068016061445,1028,10164136965045535623780778793988,1027,74528657480107101597464319261699,1026,3073,1027,30444740754082797993362123283459,1026,4100,5123,5122,5121,30444740744638065027631422790661,1028,10164136965045535623780778793988,1027,74528657480107101597464319261699,1026,3073,1027,30761653696926289042490647534595,1026,4100,5123,5122,5121,30444721713500562602492376013829,1028,10164136965045535623780778793988,1027,74528657480107101597464319261699,1026,3073,1027,30444721713500562883967084289027,1026,4100,5123,5122,5121,1028,10164136965045535623780778793988,1027,74528657480107101597464319261699,1026,3073,1026,4099,5122,5121,10164136965045535623780778793988,1027,74528657480107101597464319261699,1026,3073,1026,10164136965045535623506169322498,1025,4099,5122,5121,10164446450664649252716579273732,1027,157319698548384277714781069384707,1026,1028,4101,5124,5123,5122,350048147803597516282924776454,1029,157319698548384277714781069384709,1028,113901470450592288147594015276036,1027,3074,1028,350048147194872976249035832324,1027,4101,5124,5123,5122,350667118708395137402650901510,1029,167788038686747233641850395171845]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def c5 : trace 19 23001724600915452849738566226 z5 z6 s5 = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def s6 : List ℕ := [1028,113901470450592288147594015276036,1027,3074,1028,350667118708395137402650647556,1027,4101,5124,5123,5122,469818592757929053380130790406,1029,178265962263119594611885411146757,1028,113901470450592288147594015276036,1027,3074,1028,4101,5124,5123,5122,469885990362851677860784651270,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1028,4101,5124,5123,5122,469885990362851677860784651270,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1028,4101,5124,5123,5122,469885990362851677860784651270,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,387245899261249855772760357893,1028,4102,5125,5124,5123,5122,397158486519180007690763648007,1030,469885990362851677860784651270,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1029,397168157925736924723892861957,1028,4102,5125,5124,5123,5122,407071669081211543122118065159,1030,469885990362851677860784651270,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1029,407071971303443074742296919045,1028,469885990344413940986338229252,1027,4102,5125,5124,5123]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def c6 : trace 19 23001724600915452849738566226 z6 z7 s6 = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def s7 : List ℕ := [5122,1377326517951998634245023734791,1030,4916566309216812614326673783814,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1029,1377326527396731599984045726725,1028,4102,5125,5124,5123,5122,1387239709672838593477597600775,1030,4916566309216812614326673783814,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1029,4102,5125,5124,5123,5122,1387239709682061965514443987975,1030,4916566309235250351201120205830,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1029,4102,5125,5124,5123,5122,11845674816268782511959459896327,1030,86046204421600956252236995402758,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1029,11835780967075131844855341915141,1028,4102,5125,5124,5123,5122,11845684487398611518968602172423,1030,86046204421600956252236995402758,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1029,11845684496843344475911799577605,1028,4102,5125,5124,5123,5122,21986898667844281701261529185287,1030,86046204421600956252236995402758,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1029,4102,5125,5124,5123]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def c7 : trace 19 23001724600915452849738566226 z7 z8 s7 = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def s8 : List ℕ := [5122,22304120812355893371514909228039,1030,86046204421600956252236995402758,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1029,22304120812069968838372411177989,1028,4102,5125,5124,5123,5122,22304120812069968838372411177991,1030,86046204421600956252236995402758,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1029,4102,5125,5124,5123,5122,22621352627988371612839861943303,1030,96514544559954679510735709838342,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1029,22611449107378941228411269544965,1028,4102,5125,5124,5123,5122,22631256148579355816144698211335,1030,96514544559954679510735709838342,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1029,22314034004067798189086796282885,1028,4102,5125,5124,5123,5122,32455238805893633401060413537287,1030,96514544559954679510735709838342,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1029,32455238805893633401060413283333,1028,96514544559954679510735709584388,1027,4102,5125,5124,5123,5122,32465142326503064348438958578695,1030,96514544559954679510735709584390,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1029]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def c8 : trace 19 23001724600915452849738566226 z8 z9 s8 = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def s9 : List ℕ := [82853944191129860835815057398789,1028,4102,5125,5124,5123,5122,82853944191129860554340349123591,1030,96514544559954679510735709584390,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1029,82853944191129869561539603602437,1028,4102,5125,5124,5123,5122,72712739408193490992370863971335,1030,96514544559954679510735709584390,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1029,4102,5125,5124,5123,5122,62571534615803165119013244247047,1030,96514544559954679510735709584390,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1029,4102,5125,5124,5123,5122,72712739427073688551000956607495,1030,96514544559954679510735709584390,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1029,4102,5125,5124,5123,5122,73029961562140540225120970873863,1030,96514544559954679510735709584390,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1029,4102,5125,5124,5123,5122,73029961552686583904937011715079,1030,96514544559954679510735709584390,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1029,4102,5125]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def c9 : trace 19 23001724600915452849738566226 z9 z10 s9 = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def s10 : List ℕ := [5124,5123,5122,63849398221641351409989482306567,1030,96514544559954679510735709584390,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1029,63849088736631548079044389100549,1028,4102,5125,5124,5123,5122,63849088736631548079044389100551,1030,96514544559954679510735709584390,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1029,63849089038863002982701674388485,1028,4102,5125,5124,5123,5122,63849089048298512585199934626823,1030,96514544559954679510735709584390,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1029,4102,5125,5124,5123,5122,63849089048298512585199934626823,1030,96514544559954679510735709584390,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1029,4102,5125,5124,5123,5122,63849089048298512593996027640839,1030,96514544559954679510735709584390,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1029,63849089057743245559735049632773,1028,4102,5125,5124,5123,5122,63849088755511790656077764344839,1030,96514544559954679510735709584390,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1029,63849088746085504425615822019589,1028]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def c10 : trace 19 23001724600915452849738566226 z10 z11 s10 = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def s11 : List ℕ := [4102,5125,5124,5123,5122,63849088746085504425615822019591,1030,96514544559954679510735709584390,1029,178265990965653854121552165215237,1028,113901470450592288147594015276036,1027,3074,1029,63849088755539460737003956591621,1028,4102,5125,5124,5123,5122,63829562186309481556506734369799,1030,127146384364871773302592341359622,1029,178115504415644536550170716896261,1028,1031,63829571857706815101503277243399,1030,4104,5127,5126,5125,5124,5123,63829571555475351190655327149065,1032,127146384364871773302592341359624,1031,178115504415644536550170716896263,1030,10164136965045535623506169322502,1029,74528657480107101597464319261701,1028,3075,1031,63839475075780410860817665367047,1030,127166210748867432004021111569414,1029,4104,5127,5126,5125,5124,5123,63512658905418293840281151609865,1032,155668832317237825163378841164808,1031,183186426284954689084206571953159,1030,10164136965045535623506169322502,1029,74528657480107101597464319261701,1028,3075,1031,63512668576529991082511348136967,1030,4104,5127,5126,5125,5124,5123,63512359091520169728646270811145,1032,145200492178874878761584762616840,1031,91915583370744710234322624953351,1030,10164136965045535623506169322502,1029,74528657480107101597464319261701,1028,3075,339844813276757762456198470659,6146,6145,6144,0,1031]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def c11 : trace 19 23001724600915452849738566226 z11 z12 s11 = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def s12 : List ℕ := [91915583370744710234048015481860,1027,1028,64165693129521730712705203026950,1029,96514544559954679511010319055877,1028,188090283117422631982602136067076,1027,3074,188092439529103968096861613726722,6145,6144,0,1028,96186190646270965991679219252227,1026,64175906134264762660835234528260,1027,188092439529389892630819878738946,6145,6144,0,1028,95869277996213908641030702414851,1026,64492818784321820011209141894148,1027]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def c12 : trace 19 23001724600915452849738566226 z12 z13 s12 = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem result {X : Set (Circle × ℂ)} (h : Models 19 z0 X) : Models 19 z13 X :=
  (((((((((((((h.trace_sound c0).trace_sound c1).trace_sound c2).trace_sound c3).trace_sound c4).trace_sound c5).trace_sound c6).trace_sound c7).trace_sound c8).trace_sound c9).trace_sound c10).trace_sound c11).trace_sound c12)
end Letters.C19b
namespace Reading
open Cones Letters
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
def label : Fin 19 → Cell := ![(2,2),(1,1),(0,4),(1,0),(2,1),(3,2),(3,3),(0,2),(3,1),(2,3),(3,0),(1,4),(0,3),(1,2),(3,4),(2,0),(0,1),(2,4),(1,3)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
def s0 : ℕ := 13903988092113316424266847567
def ck0 : Chunk := ⟨13826654618589843148573546831,20522175051940995996726691872,[⟨13903988092113316424266847567,13865302465885648325035988303⟩,⟨13865302465885648325035988303,13826616839657980191445391695⟩,⟨9175107761257472658293174531,13826654618589843148573546831⟩]⟩
def ck1 : Chunk := ⟨11234716480780454391773993328,19281628190190199165975365664,[⟨13826654618589843148573546831,13788006771294037972144658767⟩,⟨13788006771294037972144658767,13788006771330031584791533903⟩,⟨13788006771330031584791533903,13788005590738410867380230480⟩,⟨13788005590738410867380230480,13749319964510742733823187280⟩,⟨13749319964510742733823187280,12511379925225362458924063088⟩,⟨12511379925225362458924063088,12472694298997695424845093232⟩,⟨10529030301917757424893472994,12472694298997696524323166576⟩,⟨10529030301917756325415399650,12472656520065834666673084784⟩,⟨12472656520065834666673084784,11234716480780454391773993328⟩]⟩
def ck2 : Chunk := ⟨11234716480780456553216287088,19126882105420749740552849440,[⟨11234716480780454391773993328,11234716480780454357414255984⟩,⟨11234716480780454357414255984,11234716480780454356340515184⟩,⟨11767008120134998493398051042,11234716480780454389626511728⟩,⟨11767008120134998460112054498,11234716480780455488064397680⟩,⟨11767008120134997361674168546,11234716480780456553216287088⟩]⟩
def ck3 : Chunk := ⟨11233507553807921516865985968,16576275305426854753318570016,[⟨11234716480780456553216287088,11234716479627535048609440144⟩,⟨11234716479627535048609440144,11234678700695672091481285008⟩,⟨11234678700695672091481285008,11234678700695672090441097616⟩,⟨11234678700695672090441097616,11233469774876057461266391472⟩,⟨11768254826039395388472174754,11233469774876058560778018224⟩,⟨11768254826039394288960548002,11233507553807921516865985968⟩]⟩
def ck4 : Chunk := ⟨10035462066567574368541713872,22882975629363108747844945952,[⟨11233507553807921516865985968,9995567514522542341478489520⟩,⟨9995567514522542341478489520,8757627475237162066579366320⟩,⟨14244097125678290783159199906,8757627475237163166090961328⟩,⟨8757627475237163166090961328,8757627475237163166090929584⟩,⟨8757627475237163166090929584,8757627475237163131764745648⟩,⟨8757627475237163131764745648,8757627475236037231857903056⟩,⟨14244097125679415617880663170,9995567514521417506756994512⟩,⟨13006157086394035342981571714,10034253140749085639273850320⟩,⟨12967471460166367210464715906,10035462066567574368541713872⟩]⟩
def ck5 : Chunk := ⟨8758835218154777481619615217,19083209558668280835205433376,[⟨10035462066567574368541713872,10035462066567574367469020624⟩,⟨10035462066567574367469020624,10035462065414653962373801424⟩,⟨10035462065414653962373801424,10035462065414653962407323088⟩,⟨10035462065414653962407323088,10035462064261732457800477136⟩,⟨10035462064261732457800477136,10035462064261697273428388305⟩,⟨10035462064261697273428388305,9996776438034029139838839249⟩,⟨9996776438034029139838839249,8758836398748648864973269457⟩,⟨8758836398748648864973269457,8758836398747524064578054609⟩,⟨8758836398747524064578054609,8758836398746398164671213009⟩,⟨8758836398746398164671213009,8758835218154777447259909617⟩,⟨14242889382760675402478656609,8758835218154777481619615217⟩]⟩
def ck6 : Chunk := ⟨5001643817763982127579508177,22919473729995791399000573984,[⟨8758835218154777481619615217,8757626292335163951956536817⟩,⟨8757626292335163951956536817,8757626292335163917596831217⟩,⟨8757626292335163917596831217,8756417366515549288422126065⟩,⟨14245307234399903561316440161,8756417403409037434767487473⟩,⟨8756417403409037434767487473,8755208477590548705499623921⟩,⟨14246516123324904144238942305,8755246256522411628301595121⟩,⟨8755246256522411628301595121,8755245075930792010401919473⟩,⟨8755245075930792010401919473,7517305036645411735502828017⟩,⟨7517305036645411735502828017,7478619447311231749331333617⟩,⟨7478619447311231749331333617,6240717186957714431593918961⟩,⟨6240717186957714431593918961,6239508262291021307026059761⟩,⟨6239508262291021307026059761,5001568223005641066486673905⟩,⟨18000156377909811783251892321,5001568259899129213904728561⟩,⟨18000156341016323635833837665,5001568259899130313416356305⟩,⟨18000156341016322536322209921,5001568259900256213323197905⟩,⟨18000156341015196636415368321,5001606038832119170484874705⟩,⟨18000118562083333679253691521,5001643817763982127613029841⟩,⟨18000080783151470722125536385,5001643817763982127579508177⟩]⟩
def ck7 : Chunk := ⟨3761356839548547598918103408,21331744473061277001921405984,[⟨5001643817763982127579508177,5001642637173487310075047377⟩,⟨5001642637173487310075047377,5001641456581866592663744977⟩,⟨5001641456581866592663744977,5001640277143167379859288529⟩,⟨18000084323772285469879277697,5001640277143167414185472465⟩,⟨5001640277143167414185472465,5001640277143133329325011409⟩,⟨5001640277143133329325011409,3763700274751241201844990417⟩,⟨19238024326164211647893575809,3763700274751242301356618192⟩,⟨3763700274751242301356618192,3762529127863490629343621584⟩,⟨19239195473051962220394944642,3762529127864616529250464176⟩,⟨19239195473050836320488102050,3762529127864616529250465168⟩,⟨3762529127864616529250465168,3761320202045001900075791760⟩,⟨19240404398870450949662774466,3761320203197923404682638704⟩,⟨19240404397717529445055927522,3761320240091411552068187504⟩,⟨3761320240091411552068187504,3761356838431653791818593648⟩,⟨3761356838431653791818593648,3761356838395626094311257456⟩,⟨19240367762519826755427308770,3761356839548547598918103408⟩]⟩
def ck8 : Chunk := ⟨3758864682044072219801598385,12749881237560214203152828448,[⟨3761356839548547598918103408,3761356838395626094311257456⟩,⟨3761356838395626094311257456,3760147912576011499496289648⟩,⟨3760147912576011499496289648,3760147912574885599589448048⟩,⟨3760147912574885599589448048,3760147911421964094982601104⟩,⟨19241576689493488754755965122,3760111313081721855232194960⟩,⟨3760111313081721855232194960,3758902424155595373476592016⟩,⟨3758902424155595373476592016,3758902424119566576457628049⟩,⟨3758902424119566576457628049,3758864645187703619295951249⟩,⟨3758864645187703619295951249,3758864645186577719389108657⟩,⟨19242859955728875130349457569,3758864682080065832448473521⟩,⟨19242859918835387017290092705,3758864682044072219801598385⟩]⟩
def ck9 : Chunk := ⟨3757619193517821502572248529,16576017009696113233112434720,[⟨3758864682044072219801598385,3757655756224457590660446641⟩,⟨3757655756224457590660446641,3757655756188428793641483697⟩,⟨3757655756188428793641483697,3757655756152399996622519761⟩,⟨19244068844763052853116046465,3757656935591099209426976209⟩,⟨19244067665324353640311590017,3757619193552724399684369873⟩,⟨19244105407362728450054196353,3757619193517821502572248529⟩]⟩
def ck10 : Chunk := ⟨3757543634501174118035307985,20404945814649738582145730592,[⟨3757619193517821502572248529,3757581414585958579770277329⟩,⟨3757581414585958579770277329,3757581413433037075163463121⟩,⟨3757581413433037075163463121,3757543634501174118035307985⟩]⟩
def ck11 : Chunk := ⟨3757544850797332681239903697,20404761857953228027462780960,[⟨19244180966414278731703258241,3757544815056766038427647441⟩,⟨19244179785858686811310918785,3757544850797332681239903697⟩]⟩
def ck12 : Chunk := ⟨3757543705765008790425876977,15293270021661101401740227616,[⟨3757544850797332681239903697,3757544850761303884220972497⟩,⟨3757544850761303884220972497,3757544850761303884220971505⟩,⟨3757544850761303884220971505,3757544849608382413973862897⟩,⟨3757544849608382413973862897,3757543669016761696562592241⟩,⟨19244180931898691153175973985,3757543705874221046962731505⟩,⟨3757543705874221046962731505,3757543705838192284303505905⟩,⟨3757543705838192284303505905,3757543705837066384396696049⟩,⟨3757543705837066384396696049,3757543704684144879823403505⟩,⟨3757543704684144879823403505,3757543704648116082837993969⟩,⟨19244180896267336766900572257,3757543705765008790425876977⟩]⟩
def ck13 : Chunk := ⟨2480913392824249447297236433,19204261882652058348925564960,[⟨3757543705765008790425876977,3757542562066876220433676785⟩,⟨3757542562066876220433676785,3757541381475255537382111729⟩,⟨3757541381475255537382111729,2519601342189875262484036081⟩,⟨2519601342189875262484036081,2519600161598254545106287089⟩,⟨2519600161598254545106287089,2519598982159555332301830641⟩,⟨2519598982159555332301830641,2480913355931887199784974833⟩,⟨20520811244983565649953591393,2480913355931887199784975825⟩,⟨20520811244983565649953590401,2480913392824249447297236433⟩]⟩
def ck14 : Chunk := ⟨2479777663685119297624391121,19130706155931040686285096992,[⟨2480913392824249447297236433,2479704467004634818123578833⟩,⟨2479704467004634818123578833,2479703286449042897731239377⟩,⟨2479703286449042897731239377,2479739884789285137481645521⟩,⟨20521984716126167712256920705,2479777663685119297624391121⟩]⟩
def ck15 : Chunk := ⟨3716435617290633614775959058,20125500909083864456393467936,[⟨2479777663685119297624391121,2479777663685119297624390129⟩,⟨2479777663685119297624390129,2479777663685119263298206193⟩,⟨2479777663685119263298206193,2479777663685118163786578418⟩,⟨2479777663685118163786578418,2479777663683992263913290226⟩,⟨20521946937231460585825276000,2479778844239584184305629682⟩,⟨2479778844239584184305629682,2479778844203555387287714290⟩,⟨2479778844203555387287714290,2479778844203520202915625490⟩,⟨2479778844203520202915625490,2479778844203485018543537682⟩,⟨20521945756711967831195028544,2479742245863242778793131538⟩,⟨2479742245863242778793131538,2479704466931379821632470546⟩,⟨20522020133984073028106095680,2479704503824867969051541010⟩,⟨20522020097090584880687025216,3716435617290633614775959058⟩]⟩
def ck16 : Chunk := ⟨4994271423729343863060807186,21567636228317556878830077984,[⟨3716435617290633614775959058,3716435617289507749228854802⟩,⟨3716435617289507749228854802,3716435617289507749262376466⟩,⟨19285288983625945100476189760,3716436796728206962066832914⟩,⟨3716436796728206962066832914,3716436795575285457461034514⟩,⟨19285287805340167392277531712,4954376834824636935341194770⟩,⟨18047347766090815914397371456,4993062461052305067858050578⟩,⟨18008662139863147781880515648,4993062497945758030905064978⟩,⟨18008662102969694818833501248,4994271423729343863060807186⟩]⟩
def ck17 : Chunk := ⟨3716434472438383340314508818,21645082889903200914469128224,[⟨4994271423729343863060807186,4993062497945758030905064978⟩,⟨4993062497945758030905064978,4954376871718089898388209170⟩,⟨4954376871718089898388209170,3716436832468738420508048914⟩,⟨3716436832468738420508048914,3716436832468703236169514514⟩,⟨3716436832468703236169514514,3716435651877082518759259666⟩,⟨3716435651877082518759259666,3716434472438383305954803218⟩,⟨19285290128477069543783763008,3716434472438383340314508818⟩]⟩
def ck18 : Chunk := ⟨2479665580079070484239793682,22840892336620702926574290976,[⟨3716434472438383340314508818,2479703358972617694590090770⟩,⟨2479703358972617694590090770,2479665580076783534447345170⟩,⟨20522059020838669315291221056,2479665580076818718785879570⟩,⟨20522059020838634130952686656,2479665580077944618692689426⟩,⟨20522059020837508231045876800,2479665580079070484239793682⟩]⟩
def ck19 : Chunk := ⟨2479665543186743455358729746,17849008849723789150764107808,[⟨2479665580079070484239793682,2479665543185617521192779282⟩,⟨20522059057729835328545786944,2479665543186743421066067474⟩,⟨20522059057728709428672498752,2479665543186743455392251410⟩,⟨20522059057728709394346314816,2479665543186743455358729746⟩]⟩
def ck20 : Chunk := ⟨1241724175772943506253135410,20364830669482111188204619808,[⟨2479665543186743455358729746,2479665506294381207846469138⟩,⟨2479665506294381207846469138,2479665469400893094787104274⟩,⟨2479665469400893094787104274,2479665432507404947368033810⟩,⟨2479665432507404947368033810,2479665395613916799982485010⟩,⟨2479665395613916799982485010,2479664215058324879590145554⟩,⟨2479664215058324879590145554,2479664215058323780078517810⟩,⟨2479664215058323780078517810,1241724175772943506253135410⟩]⟩
def ck21 : Chunk := ⟨1241724138879455358835080754,21682629505851271152643704864,[⟨1241724175772943506253135410,1241724138879455358835080754⟩]⟩
def ck22 : Chunk := ⟨1241760737219697598585486898,21682635224341934002604705824,[⟨1241724138879455358835080754,1241760737219697598585486898⟩]⟩
def ck23 : Chunk := ⟨1241760737222017568120092241,19126882105420749315281830928,[⟨1241760737219697598585486898,1241760737219732782957574706⟩,⟨1241760737219732782957574706,1241760737219766867818035762⟩,⟨1241760737219766867818035762,1241760737219766867818035793⟩,⟨1241760737219766867818035793,1241760737220892767724877393⟩,⟨1241760737220892767724877393,1241760737222017568120092241⟩]⟩
def ck24 : Chunk := ⟨43712998361999656570141265,22760844763656424597329360928,[⟨21759963863693435281618473985,1241760737220892767724877393⟩,⟨21759963863694560082013688833,1241760774114380915142932049⟩,⟨1241760774114380915142932049,42506361056668773834405457⟩,⟨42506361056668773834405457,43714106284662685597808209⟩,⟨43714106284662685597808209,43712925693041969260246609⟩,⟨43712925693041969260246609,43712924576149261672363601⟩,⟨22958011676339303588066202625,43712961469637409057912401⟩,⟨22958011639445815440680653825,43712961468511509151070801⟩,⟨22958011639446941340587495425,43712998361999656570141265⟩]⟩
def ck25 : Chunk := ⟨44846366427066578563806770,14015766757655608552015247372,[⟨43712998361999656570141265,43712998363125556476982865⟩,⟨43712998363125556476982865,43712998399154353494898257⟩,⟨22958011602516298496243667969,43712998399120268634437201⟩,⟨22958011602516332581104129025,43712998399120268634437170⟩,⟨43712998399120268634437170,43712998435149065619846706⟩,⟨43712998435149065619846706,44884145322900737632843314⟩,⟨44884145322900737632843314,44846366391037781544875570⟩,⟨44846366391037781544875570,44846366427066578563806770⟩]⟩
def ck26 : Chunk := ⟨46093072331465668431230514,20404908028763155581081061408,[⟨44846366427066578563806770,44846367579988083169605170⟩,⟨44846367579988083169605170,46055293399602712343262770⟩,⟨22955669307515850137395303456,46093072331465668431230514⟩]⟩
def ck27 : Chunk := ⟨46096540355414407703246417,16571144669802347216093905934,[⟨46093072331465668431230514,46130851263328625591891506⟩,⟨46130851263328625591891506,46130851263328625591891537⟩,⟨46130851263328625591891537,46130851263362710452352593⟩,⟨46130851263362710452352593,46130851263362711525045841⟩,⟨46130851263362711525045841,46130814405903361124906577⟩,⟨46130814405903361124906577,46131994997524078535161425⟩,⟨22955592605917928771203404801,46133175589144794872723025⟩,⟨22955591425326308054865843201,46096577248902555122316881⟩,⟨46096577248902555122316881,46096540355414407703246417⟩]⟩
def ck28 : Chunk := ⟨48516752024963596167755345,19126890415753322225274554400,[⟨46096540355414407703246417,47305465022107532271105617⟩,⟨47305465022107532271105617,48514390841722161412257361⟩,⟨22953210210073730688326308865,48514391994643665985549905⟩,⟨22953210208920809183753016321,48515572586264383363298897⟩,⟨22953209028329188466375267329,48516752024963596167755345⟩]⟩
def ck29 : Chunk := ⟨47309006869027246162915921,16571446679896311372067191840,[⟨48516752024963596167755345,48516752060992358826980945⟩,⟨48516752060992358826980945,48478973129129402739013201⟩,⟨48478973129129402739013201,48478973129129403779200593⟩,⟨48478973129129403779200593,48478973165158200798163537⟩,⟨22953245627750294648940402689,47271227937164289034760785⟩,⟨22954453372978288560703805441,47309006869027246162915921⟩]⟩
def ck30 : Chunk := ⟨49729181678865285555402321,14015400007643799011446997024,[⟨47309006869027246162915921,47310150567159816155116113⟩,⟨47310150567159816155116113,48519039493286297910719057⟩,⟨22953205561422166551827847169,48520220084907015321989713⟩,⟨48520220084907015321989713,49729145904521644496663121⟩,⟨49729145904521644496663121,49729144751600140963557969⟩,⟨49729144751600140963557969,49729144786503038075679313⟩,⟨22951995456128949811662886913,49729181679991185494749777⟩,⟨22951995419235461664243816449,49729181679991185462243921⟩,⟨22951995419235461664276322305,49729181678865285555402321⟩]⟩
def ck31 : Chunk := ⟨129520611249916618555438672,11459640847418431998817272844,[⟨49729181678865285555402321,88414807906533419112445521⟩,⟨88414807906533419112445521,88415988498154102164010577⟩,⟨88415988498154102164010577,88415988498154103237719633⟩,⟨88415988498154103237719633,89624914317768698052687441⟩,⟨89624914317768698052687441,89624914317803882424776272⟩,⟨89624914317803882424776272,128310540545472016014325328⟩,⟨128310540545472016014325328,128310503651983869668963920⟩,⟨128310503651983869668963920,128311684242478687173424720⟩,⟨128311684242478687173424720,129520610060967416441288272⟩,⟨129520610060967416441288272,129520610096995113948624464⟩,⟨22872203990818457735789941762,129520611249916618555438672⟩]⟩
def ck32 : Chunk := ⟨3804809648513539279139612240,15173882689040603567888841760,[⟨129520611249916618555438672,129521791841537335966741072⟩,⟨129521791841537335966741072,129521790688615831359926864⟩,⟨129521790688615831359926864,130730716508230460534632016⟩,⟨22870993884407222389203934210,1368670755793610735400201808⟩,⟨1368670755793610735400201808,1368670755794736635307043408⟩,⟨21633053845120716214431522818,1368708533573678087861906000⟩,⟨1368708533573678087861906000,1368709714165297705761581648⟩,⟨1368709714165297705761581648,1368709677271809558342511184⟩,⟨1368709677271809558342511184,2606649716557189833240586832⟩,⟨2606649716557189833240586832,2606687458595564642983193168⟩,⟨2606687458595564642983193168,2606687458595564677342930512⟩,⟨2606687458595564677342930512,2606687422854998034530674256⟩,⟨20395037178060454815207891970,3805941835912710175839200848⟩,⟨19195782765002742673899365378,3805943016468302096231540304⟩,⟨19195781584447150753507025922,3804734090649813366963676752⟩,⟨19196990510265639482774889474,3804771869581676324125353552⟩,⟨19196952731333776525613212674,3804809648513539280213321296⟩,⟨19196914952401913569525244930,3804809648513539279139612240⟩]⟩
def ck33 : Chunk := ⟨6281977716696061809127595567,11427005852429755977300981263,[⟨3804809648513539279139612240,3804809648514664079534827088⟩,⟨3804809648514664079534827088,3806018574334277609197905488⟩,⟨3806018574334277609197905488,3806018574334276544046016080⟩,⟨19195706026581176305692550146,3806018575487198047579121232⟩,⟨3806018575487198047579121232,3806019756078818764990424655⟩,⟨3806019756078818764990424655,5043959758470710892470445647⟩,⟨17957764842444741957268120579,5043960939062296425509660239⟩,⟨5043960939062296425509660239,5043998717994159382671368783⟩,⟨17957725882921293467067197443,5043998717959256485559247439⟩,⟨17957725882956196364179318787,5045207643742842317714989647⟩,⟨5045207643742842317714989647,5045207643742842317715021391⟩,⟨17956516957172610532023544835,5045207643706813555055795791⟩,⟨17956516957208639294682770435,6283147682992193828881178191⟩,⟨6283147682992193828881178191,6283185461924055686531259983⟩,⟨6283185461924055686531259983,6283186642515676403942563375⟩,⟨16718537958399776445796002851,6281977716696061809127595567⟩]⟩
def ck34 : Chunk := ⟨8760200089112167712340350448,16491382383715752197508581777,[⟨6281977716696061809127595567,6283186642515676403942563375⟩,⟨6283186642515676403942563375,6283186643668597908549409327⟩,⟨6283186643668597908549409327,6284395569487086637817272879⟩,⟨6284395569487086637817272879,6284395569523115400476498479⟩,⟨16717329031392337449262067747,6284357790591253542826416687⟩,⟨6284357790591253542826416687,7522297829876633817725539887⟩,⟨7522297829876633817725539887,7522297829876669002097628687⟩,⟨7522297829876669002097628687,7522260050944806044935951887⟩,⟨7522260050944806044935951887,7522260050979708942048073231⟩,⟨15479464549935743907690492995,8760200089112167712340350479⟩,⟨14241524511803285137398215747,8760200089112167712340350448⟩]⟩
def ck35 : Chunk := ⟨9999311275322455422403907984,20324888595065306304238107168,[⟨8760200089112167712340350448,8760200089112167713414091248⟩,⟨8760200089112167713414091248,8761409014931782342588797392⟩,⟨8761409014931782342588797392,8761409014967811139607761328⟩,⟨14240315585947641710130804898,8761409014967812204759650736⟩,⟨14240315585947640644978915490,9999311275321329522497065392⟩,⟨13002413325594123327241500834,9999311275322455422403907984⟩]⟩
def ck36 : Chunk := ⟨9999235718611650979401372048,20404945807695018917292509216,[⟨9999311275322455422403907984,9999273497543513969849045392⟩,⟨9999273497543513969849045392,9999273497543513935489339792⟩,⟨9999273497543513935489339792,9999235718611650979401372048⟩]⟩
def ck37 : Chunk := ⟨11237175757897032319452385648,22920569322585621052728117280,[⟨13002488882303801870337194178,9999235718611652078912999792⟩,⟨13002488882303800770825566434,11237175757897032319452385648⟩]⟩
def ck38 : Chunk := ⟨12473906873703542739778834640,22765709824862737222744475136,[⟨11237175757897032319452385648,11237175757897032319452418384⟩,⟨11237175757897032319452418384,11235966832113446487296676176⟩,⟨11235966832113446487296676176,11235966833266367957543784784⟩,⟨11235966833266367957543784784,11235966833266366858032189776⟩,⟨11765757767649085991706376450,12473906872551747132931313968⟩,⟨12473906872551747132931313968,12473906873704668637538160912⟩,⟨12473906873704668637538160912,12473906873703542737631351056⟩,⟨12473906873703542737631351056,12473906873703542704345354512⟩,⟨12473906873703542704345354512,12473906873703542705419096304⟩,⟨10527817727211910144319469922,12473906873703542739778834640⟩]⟩
def ck39 : Chunk := ⟨14989681468543860350023798992,19091823516096453522533484576,[⟨12473906873703542739778834640,13711846912988921915166331088⟩,⟨13711846912988921915166331088,13711846914141842320261550288⟩,⟨13711846914141842320261550288,13750532503476022306433044688⟩,⟨13750532503476022306433044688,13750532503476021207995158736⟩,⟨13750532503476021207995158736,13750532503476020142843269328⟩,⟨13750532503476020142843269328,13750532503476020142875775184⟩,⟨9251192097439432706862791042,13751741429259605975031517392⟩,⟨9249983171655846874707048834,14989681468543860350023798992⟩]⟩
def ck40 : Chunk := ⟨15028442652635252198914559184,19127034439823421430131934240,[⟨14989681468543860350023798992,15028367094771528483614395600⟩,⟨15028367094771528483614395600,15028367094771527384102767856⟩,⟨15028367094771527384102767856,15028404873703389241752849648⟩,⟨7973319727212063607985716578,15028442652635252198914559184⟩]⟩
def ck41 : Chunk := ⟨16343677241732157831746291854,12706430520891898200896602609,[⟨15028442652635252198914559184,15027233726851666366758816976⟩,⟨15027233726851666366758816976,15027233725698744863225711824⟩,⟨15027233725698744863225711824,15027232545107159330186497232⟩,⟨15027232545107159330186497232,15027232545106033431353396432⟩,⟨7974492055809419418385169794,15027232545106034530865024176⟩,⟨15027232545106034530865024176,15065918171333702664455621776⟩,⟨15065918171333702664455621776,15065918171369731461474585743⟩,⟨15065918171369731461474585743,15067127097189346090649291918⟩,⟨7934597503726106759089274308,15067089318257484232999210126⟩,⟨15067089318257484232999210126,15105737165553289409428098190⟩,⟨7895987435362163440310468036,16343677204838669684327189646⟩,⟨6658047396076783165411376580,16343677241732157831746291854⟩]⟩
def ck42 : Chunk := ⟨17620302945290491024188476493,14015388009119839145351950368,[⟨16343677241732157831746291854,16343677242883953436446296206⟩,⟨16343677242883953436446296206,16343677242883953437520005262⟩,⟨6658047358031499412218560964,16343677242883954502671894670⟩,⟨16343677242883954502671894670,16382362869111622601902753934⟩,⟨6619361731803830247835812292,16382362906005110749321857134⟩,⟨6619361694910342100416709092,16382362906005110749289351278⟩,⟨6619361694910342100449214948,17620302945290491024188475501⟩,⟨5381421655624961825550090725,17620302945290491024188476493⟩]⟩
def ck43 : Chunk := ⟨17658988535777590351409514636,15293261607306600879136748561,[⟨17620302945290491024188476493,17620302945290491024188475501⟩,⟨17620302945290491024188475501,17620302945290491024220981357⟩,⟨17620302945290491024220981357,17620302908397002876801878157⟩,⟨17620302908397002876801878157,17620302908397002877875619980⟩,⟨17620302908397002877875619980,17658988534624669911954589836⟩,⟨17658988534624669911954589836,17658988534624668846802700428⟩,⟨5342736066290784002935865798,17658988535777590351409514636⟩]⟩
def ck44 : Chunk := ⟨17658950718801569540961766573,17849161073445997543802602513,[⟨17658988535777590351409514636,17658988498884102203990412428⟩,⟨17658988498884102203990412428,17658950719952239246828702892⟩,⟨5342773880963213602909863334,17658950719952239245754961069⟩,⟨5342773880963213603983605157,17658950719953365145661770925⟩,⟨5342773880962087704076795301,17658950718801569540961766573⟩]⟩
def ck45 : Chunk := ⟨16421010680670236667355139246,19126882115844388962415675424,[⟨17658950718801569540961766573,16421010679516189266062642350⟩,⟨6580713921399263583675923876,16421010679517315164895743150⟩,⟨6580713921398137684842823076,16421010680670236668428848302⟩,⟨6580713920245216181309717924,16421010680670236667355139246⟩]⟩
def ck46 : Chunk := ⟨11469249307233681806056590542,22840709530567762873172461600,[⟨16421010680670236667355139246,15183070641385982292362857646⟩,⟨15183070641385982292362857646,13945130603253523522070580398⟩,⟨13945130603253523522070580398,12707190563968143247171488942⟩,⟨12707190563968143247171488942,12707190563968142147659861198⟩,⟨12707190563968142147659861198,11469250524682761873834478798⟩,⟨11469250524682761873834478798,11469250487789273726448929998⟩,⟨11469250487789273726448929998,11469249307233681806056590542⟩]⟩
def ck47 : Chunk := ⟨10269994894175969664748063950,22960502872239977127785629728,[⟨11469249307233681806056590542,10269994894175969664748063950⟩]⟩
def ck48 : Chunk := ⟨10270032673107831522398145742,21682629283300241877340620832,[⟨10269994894175969664748063950,10270032673107831522398145742⟩]⟩
def ck49 : Chunk := ⟨10267612460323606241686686928,19131761566756714362387400736,[⟨10270032673107831522398145742,10268823747288216893223439567⟩,⟨10268823747288216893223439567,10268822566696596175812136144⟩,⟨10268822566696596175812136144,10268822566732589788459011280⟩,⟨10268822566732589788459011280,10267613640914101059191147728⟩,⟨10267613640914101059191147728,10267612460323606241686686928⟩]⟩
def ck50 : Chunk := ⟨13943957021467572097724518640,22768134946890313973532559392,[⟨12734112140591846608051879298,10267613640914101059191147728⟩,⟨12734110960001351790547418498,11466868053971813200499674320⟩,⟨11466868053971813200499674320,11466868017078325053081619664⟩,⟨11466868017078325053081619664,11466868017078323953569992912⟩,⟨11466868017078323953569992912,11466868017078322854091919568⟩,⟨11466868017078322854091919568,11466868017078322819732181232⟩,⟨11534856583837130030006384994,12704808056363703093557563632⟩,⟨10296916544551749756181002594,12706016982182191822825427184⟩,⟨10295707618733261026913139042,13943957021467572097724518640⟩]⟩
def ck51 : Chunk := ⟨13903988092113316424266847567,14218795574104836441130829856,[⟨13943957021467572097724518640,13942748095649083368456655088⟩,⟨13942748095649083368456655088,13904062469421415234866057488⟩,⟨9097662131494037614872508738,13904063650013035952277360911⟩,⟨9097660950902416897461205315,13904063649977042339630485775⟩,⟨13904063649977042339630485775,13904063649977042338556743983⟩,⟨13904063649977042338556743983,13904025871045179381395035439⟩,⟨13904025871045179381395035439,13903988092113316424266880303⟩,⟨13903988092113316424266880303,13903988092113316424266847567⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
def chunks : List Chunk := [ck0, ck1, ck2, ck3, ck4, ck5, ck6, ck7, ck8, ck9, ck10, ck11, ck12, ck13, ck14, ck15, ck16, ck17, ck18, ck19, ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31, ck32, ck33, ck34, ck35, ck36, ck37, ck38, ck39, ck40, ck41, ck42, ck43, ck44, ck45, ck46, ck47, ck48, ck49, ck50, ck51]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
def label_ok : (∀ i, label i ≠ south) ∧ (∀ j, j ≠ south → ∃ i, label i = j) := by
  decide +kernel

private theorem scan_cons {n : ℕ} {J : Fin n → Cell} {x : Frame} {p : ℕ} {s t : Scene}
    {ts : List Scene} {d : Chunk} {cs : List Chunk}
    (h1 : pass J x s.target p d = true)
    (h2 : scan J s.target d.stop t ts cs = true) :
    scan J x p s (t :: ts) (d :: cs) = true := by
  simp only [scan, Bool.and_eq_true]
  exact ⟨h1, h2⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_0 : pass label initial first.target s0 ck0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_1 : pass label first.target sc1.target ck0.stop ck1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_2 : pass label sc1.target sc2.target ck1.stop ck2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_3 : pass label sc2.target sc3.target ck2.stop ck3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_4 : pass label sc3.target sc4.target ck3.stop ck4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_5 : pass label sc4.target sc5.target ck4.stop ck5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_6 : pass label sc5.target sc6.target ck5.stop ck6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_7 : pass label sc6.target sc7.target ck6.stop ck7 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_8 : pass label sc7.target sc8.target ck7.stop ck8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_9 : pass label sc8.target sc9.target ck8.stop ck9 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_10 : pass label sc9.target sc10.target ck9.stop ck10 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_11 : pass label sc10.target sc11.target ck10.stop ck11 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_12 : pass label sc11.target sc12.target ck11.stop ck12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_13 : pass label sc12.target sc13.target ck12.stop ck13 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_14 : pass label sc13.target sc14.target ck13.stop ck14 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_15 : pass label sc14.target sc15.target ck14.stop ck15 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_16 : pass label sc15.target sc16.target ck15.stop ck16 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_17 : pass label sc16.target sc17.target ck16.stop ck17 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_18 : pass label sc17.target sc18.target ck17.stop ck18 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_19 : pass label sc18.target sc19.target ck18.stop ck19 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_20 : pass label sc19.target sc20.target ck19.stop ck20 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_21 : pass label sc20.target sc21.target ck20.stop ck21 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_22 : pass label sc21.target sc22.target ck21.stop ck22 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_23 : pass label sc22.target sc23.target ck22.stop ck23 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_24 : pass label sc23.target sc24.target ck23.stop ck24 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_25 : pass label sc24.target sc25.target ck24.stop ck25 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_26 : pass label sc25.target sc26.target ck25.stop ck26 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_27 : pass label sc26.target sc27.target ck26.stop ck27 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_28 : pass label sc27.target sc28.target ck27.stop ck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_29 : pass label sc28.target sc29.target ck28.stop ck29 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_30 : pass label sc29.target sc30.target ck29.stop ck30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_31 : pass label sc30.target sc31.target ck30.stop ck31 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_32 : pass label sc31.target sc32.target ck31.stop ck32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_33 : pass label sc32.target sc33.target ck32.stop ck33 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_34 : pass label sc33.target sc34.target ck33.stop ck34 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_35 : pass label sc34.target sc35.target ck34.stop ck35 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_36 : pass label sc35.target sc36.target ck35.stop ck36 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_37 : pass label sc36.target sc37.target ck36.stop ck37 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_38 : pass label sc37.target sc38.target ck37.stop ck38 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_39 : pass label sc38.target sc39.target ck38.stop ck39 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_40 : pass label sc39.target sc40.target ck39.stop ck40 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_41 : pass label sc40.target sc41.target ck40.stop ck41 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_42 : pass label sc41.target sc42.target ck41.stop ck42 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_43 : pass label sc42.target sc43.target ck42.stop ck43 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_44 : pass label sc43.target sc44.target ck43.stop ck44 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_45 : pass label sc44.target sc45.target ck44.stop ck45 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_46 : pass label sc45.target sc46.target ck45.stop ck46 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_47 : pass label sc46.target sc47.target ck46.stop ck47 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_48 : pass label sc47.target sc48.target ck47.stop ck48 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_49 : pass label sc48.target sc49.target ck48.stop ck49 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_50 : pass label sc49.target sc50.target ck49.stop ck50 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def pass_51 : pass label sc50.target sc51.target ck50.stop ck51 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem checked : scan label initial s0 first rest chunks = true := (scan_cons pass_0 (scan_cons pass_1 (scan_cons pass_2 (scan_cons pass_3 (scan_cons pass_4 (scan_cons pass_5 (scan_cons pass_6 (scan_cons pass_7 (scan_cons pass_8 (scan_cons pass_9 (scan_cons pass_10 (scan_cons pass_11 (scan_cons pass_12 (scan_cons pass_13 (scan_cons pass_14 (scan_cons pass_15 (scan_cons pass_16 (scan_cons pass_17 (scan_cons pass_18 (scan_cons pass_19 (scan_cons pass_20 (scan_cons pass_21 (scan_cons pass_22 (scan_cons pass_23 (scan_cons pass_24 (scan_cons pass_25 (scan_cons pass_26 (scan_cons pass_27 (scan_cons pass_28 (scan_cons pass_29 (scan_cons pass_30 (scan_cons pass_31 (scan_cons pass_32 (scan_cons pass_33 (scan_cons pass_34 (scan_cons pass_35 (scan_cons pass_36 (scan_cons pass_37 (scan_cons pass_38 (scan_cons pass_39 (scan_cons pass_40 (scan_cons pass_41 (scan_cons pass_42 (scan_cons pass_43 (scan_cons pass_44 (scan_cons pass_45 (scan_cons pass_46 (scan_cons pass_47 (scan_cons pass_48 (scan_cons pass_49 (scan_cons pass_50 pass_51)))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem boardWord : Models 19 C19b.z0 (sheared braid19) := by
  have e : (⟨s0,word chunks⟩ : State) = C19b.z0 := by decide +kernel
  rw [← e]
  exact model checked (by rfl) (by decide +kernel) label_ok
end Reading

namespace Five
open BraidChart ClosedBraid Letters
open scoped unitInterval
noncomputable section

def fixed : Set (Circle × ℂ) :=
  let r (p : ℕ) (i : Fin 19) : ℝ := ↑((p / 32^i.val % 32) * 19 + i.val)
  let move (p q s : ℕ) (t : ℝ) (i : Fin 19) : ℂ :=
    ⟨(1-t)*r p i + t*r q i,t*(1-t)*r s i⟩
  let cat (f g : ℝ → Fin 19 → ℂ) (t : ℝ) :=
    if t ≤ 1/2 then f (2*t) else g (2*t-1)
  let u : ℕ := 22960502872239977127785629728
  let v : ℕ := 41221728675475721952936498
  let w : ℕ := 11702792724147205644657068165
  let x : ℕ := 7872658543008034669337053453
  let loop := cat (move u v u) (cat (move v u v) (cat (move u w v)
    (cat (move w x 11298931876768247205081498061) (cat (move x u 15129066057907418180401512773)
      (fun _ i => (r u i : ℂ))))))
  let braid : Set (Circle × ℂ) :=
    {z | ∃ t : I, ∃ i : Fin 19, z = (Circle.exp (2 * Real.pi * t.val),loop t.val i)}
  braid

def strand (p q s : ℕ) := arc (Pos 19 p) (Pos 19 q) (Pos 19 s)

def join (f g : ℝ → Fin 19 → ℂ) (t : ℝ) :=
  if t ≤ 1/2 then f (2*t) else g (2*t-1)

def run (p q s : ℕ) (t : ℝ) (i : Fin 19) : ℂ :=
  ⟨(1-t)*Pos 19 p i + t*Pos 19 q i,t*(1-t)*Pos 19 s i⟩

lemma pair {x y z : Config (Fin 19)} {P : Path x y} {Q : Path y z}
    {f g : ℝ → Fin 19 → ℂ}
    (h : ∀ t : I, (P t).val = f t.val) (k : ∀ t : I, (Q t).val = g t.val) :
    ∀ t : I, ((P.trans Q) t).val = join f g t.val := by
  intro t
  rw [Path.trans_apply,join]
  split
  · exact h _
  · exact k _

lemma segment (p q s : ℕ) : ∀ t : I, ((strand p q s) t).val = run p q s t.val :=
  fun _ => rfl

def still (p : ℕ) (_ : ℝ) (i : Fin 19) := (Pos 19 p i : ℂ)

lemma stop (p : ℕ) : ∀ t : I, ((Path.refl (Spot 19 p)) t).val =
    still p t.val := fun _ => rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem model : Models 19 C19b.z13 fixed := by
  let P : Path (Spot 19 22960502872239977127785629728) (Spot 19 22960502872239977127785629728) :=
    ((strand 22960502872239977127785629728 41221728675475721952936498 22960502872239977127785629728).trans
      ((strand 41221728675475721952936498 22960502872239977127785629728 41221728675475721952936498).trans
      ((strand 22960502872239977127785629728 11702792724147205644657068165 41221728675475721952936498).trans
      ((strand 11702792724147205644657068165 7872658543008034669337053453 11298931876768247205081498061).trans
      ((strand 7872658543008034669337053453 22960502872239977127785629728 15129066057907418180401512773).trans
      (Path.refl (Spot 19 22960502872239977127785629728)))))))
  have g : strands P = fixed := by
    have e := (pair (segment 22960502872239977127785629728 41221728675475721952936498 22960502872239977127785629728)
      (pair (segment 41221728675475721952936498 22960502872239977127785629728 41221728675475721952936498)
      (pair (segment 22960502872239977127785629728 11702792724147205644657068165 41221728675475721952936498)
      (pair (segment 11702792724147205644657068165 7872658543008034669337053453 11298931876768247205081498061)
      (pair (segment 7872658543008034669337053453 22960502872239977127785629728 15129066057907418180401512773)
      (stop 22960502872239977127785629728))))))
    ext z
    simp only [strands, P, Set.mem_setOf_eq, e] <;>
    rfl
  refine ⟨rfl,P,HEq.rfl,?_⟩
  exact (congrArg (Isotopic fixed) g).mpr (Isotopic.refl fixed)

end
end Five

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem OMA.solution : OMA.R_opg_the_4x5_chessboard_complex_is_the_complement_of_a_link_which_link_R2.H1 := by
  obtain ⟨E,ht,hg⟩ := Reading.sheared_ends Cones.verified
  obtain ⟨H,_,hm,_⟩ := (Letters.C19b.result Reading.boardWord).unique Five.model
  change Nonempty (↥IdealChessboard ≃ₜ ↥(Five.fixedᶜ))
  exact ⟨(ClosedBraid.close _ E ht hg).trans (H.subtype fun z => not_congr (hm z))⟩
