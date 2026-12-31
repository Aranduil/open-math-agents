import OMAReductions.R_e_misr_ptas_R1_H1_R1
/- 
Adapted from Sándor Kisfaludi-Bak, RectangleIndependentSet (5efe457),
Lax-610153, formalized by GPT-6.3 Astra and GPT-6.2 Sol, Apache-2.0.
Includes weighted independent set definitions from Édouard Bonnet, Lax-263307.
Changes: dependency pruning, namespace disambiguation, compatibility with
the full Mathlib import and specialization to the OMA rectangle problem.
-/

namespace Lax610153.Ranking
structure AxisInterval (α : Type*) where
  lo : α
  hi : α
structure Box (α : Type*) where
  x : AxisInterval α
  y : AxisInterval α
end Lax610153.Ranking
namespace Lax610153.Definitions
open Lax610153.Ranking
abbrev Point := ℝ × ℝ
abbrev Region := Set Point
def proper {α : Type} [LT α] (B : Box α) : Prop :=
  B.x.lo < B.x.hi ∧ B.y.lo < B.y.hi
variable {n : ℕ}
end Lax610153.Definitions
namespace Lax610153.Regions
open Lax610153.Ranking Lax610153.Definitions
def boxSet (A : Box ℝ) : Region :=
  Set.Icc A.x.lo A.x.hi ×ˢ Set.Icc A.y.lo A.y.hi
def IsRegion (P : Region) : Prop :=
  ∃ (k : ℕ) (A : Fin k → Box ℝ), (∀ i, proper (A i)) ∧ P = ⋃ i, boxSet (A i)
def IsDisk (P : Region) : Prop :=
  IsRegion P ∧ ∃ γ : ℝ → Point, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = γ 1 ∧
    Set.InjOn γ (Set.Ico 0 1) ∧ γ '' Set.Icc 0 1 = frontier P
def offset (p t : ℝ) (positive : Bool) : ℝ := if positive then p + t else p - t
def quadrant (P : Region) (p : Point) (right up : Bool) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Ioo 0 δ, ∀ y ∈ Set.Ioo 0 δ,
    (offset p.1 x right, offset p.2 y up) ∈ P
end Lax610153.Regions
namespace Lax610153.CellGrid
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
abbrev Site := ℤ × ℤ
def east (p : Site) : Site := (p.1+1,p.2)
def north (p : Site) : Site := (p.1,p.2+1)
def neighbor (p q : Site) := east p = q ∨ north p = q ∨ east q = p ∨ north q = p
def incident (p : Site) (right up : Bool) : Site :=
  (if right then p.1 else p.1-1, if up then p.2 else p.2-1)
def node (f g : ℤ → ℝ) (p : Site) : Point := (f p.1, g p.2)
def square (f g : ℤ → ℝ) (p : Site) : Box ℝ :=
  ⟨⟨f p.1, f (p.1+1)⟩, ⟨g p.2, g (p.2+1)⟩⟩
def mosaic (f g : ℤ → ℝ) (W : Finset Site) : Region :=
  ⋃ i ∈ W, boxSet (square f g i)
end Lax610153.CellGrid
noncomputable section
namespace Lax610153.GridIndex
open Lax610153.CellGrid
open scoped Classical
def hor (W : Finset Site) (p : Site) := ¬ (p ∈ W ↔ (p.1,p.2-1) ∈ W)
def ver (W : Finset Site) (p : Site) := ¬ (p ∈ W ↔ (p.1-1,p.2) ∈ W)
def edge (W : Finset Site) (u v : Site) :=
  (hor W u ∧ v = east u) ∨ (hor W v ∧ u = east v) ∨
  (ver W u ∧ v = north u) ∨ (ver W v ∧ u = north v)
variable {α : Type} (G : α → α → Prop) (fixed : α → Prop) (label c : α → Color)
end Lax610153.GridIndex
noncomputable section
namespace Lax610153.PlaneNet
open Lax610153.CellGrid Lax610153.GridIndex Lax610153.Definitions
open scoped Classical
abbrev Net := Site → Site → Prop
def west (p : Site) : Site := (p.1-1,p.2)
def south (p : Site) : Site := (p.1,p.2-1)
def support (H : Net) : Set Site := {p | ∃ q, H p q}
structure Drawing (H : Net) : Prop where
  sym : ∀ {p q}, H p q → H q p
  unit : ∀ {p q}, H p q → neighbor p q
  fin : (support H).Finite
def evenAt (H : Net) (p : Site) : Prop :=
  (H p (east p) ↔ H p (west p)) ↔ (H p (north p) ↔ H p (south p))
def twoAt (H : Net) (p : Site) : Prop :=
  ∃ a b, a ≠ b ∧ ∀ u, H p u ↔ u = a ∨ u = b
def connected (H : Net) : Prop :=
  ∀ p ∈ support H, ∀ q ∈ support H, Relation.ReflTransGen H p q
def robust (H : Net) : Prop :=
  ∀ v, ∀ p ∈ support H, ∀ q ∈ support H, p ≠ v → q ≠ v →
    Relation.ReflTransGen (fun x y => H x y ∧ x ≠ v ∧ y ≠ v) p q
def cycle (H : Net) : Prop :=
  Drawing H ∧ (support H).Nonempty ∧ connected H ∧ ∀ p ∈ support H, twoAt H p
def lines (f g : ℤ → ℝ) (H : Net) : Region :=
  {z | ∃ p q, H p q ∧ z ∈ Set.uIcc (node f g p) (node f g q)}
def cross (H : Net) (x y : Site) : Prop :=
  (east x = y ∧ H y (north y)) ∨ (north x = y ∧ H y (east y)) ∨
  (east y = x ∧ H x (north x)) ∨ (north y = x ∧ H x (east x))
def uncut (H : Net) (x y : Site) : Prop := neighbor x y ∧ ¬ cross H x y
def chamber (H : Net) (C : Finset Site) : Prop :=
  C.Nonempty ∧ (∀ p ∈ C, ∀ q ∈ C, Relation.ReflTransGen (uncut H) p q) ∧
  ∀ p ∈ C, ∀ q, uncut H p q → q ∈ C
end Lax610153.PlaneNet
noncomputable section
namespace Lax610153.BoundaryTime
open Lax610153.CellGrid Lax610153.GridIndex Lax610153.Definitions
def times (W : Finset Site) (τ : Site → ℝ) (t : ℝ) :=
  ∃ x, (∃ y, edge W x y) ∧ τ x = t
def gap (U : ℝ → Prop) (x y : ℝ) :=
  (∀ u, U u → ¬ (x < u ∧ u < y)) ∨ (∀ v, U v → ¬ (v < x ∨ y < v))
end Lax610153.BoundaryTime
noncomputable section
namespace Lax610153.LinkChains
open Lax610153.Definitions
def aligned (a b : Point) := a.1 = b.1 ∨ a.2 = b.2
def axisChain (P : Region) (n : ℕ) (x : ℕ → Point) :=
  ∀ i < n, aligned (x i) (x (i+1)) ∧ Set.uIcc (x i) (x (i+1)) ⊆ P
def simpleChain (n : ℕ) (x : ℕ → Point) :=
  (∀ i < n, x i ≠ x (i+1)) ∧
  ∀ i j, i < j → j < n → ∀ p ∈ Set.uIcc (x i) (x (i+1)),
    p ∈ Set.uIcc (x j) (x (j+1)) → j = i+1 ∧ p = x j
def trace (n : ℕ) (x : ℕ → Point) : Region :=
  {p | ∃ i < n, p ∈ Set.uIcc (x i) (x (i+1))}
end Lax610153.LinkChains
noncomputable section
namespace Lax610153.Detours
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.LinkChains
open scoped Classical
def arc (p q : Point) (m : ℕ) (K : Region) : Prop :=
  ∃ l ≤ m, ∃ x, axisChain Set.univ l x ∧ simpleChain l x ∧ x 0 = p ∧ x l = q ∧
    insert p (trace l x) = K

end Lax610153.Detours
namespace Lax610153.DiskFaces
open Lax610153.Definitions Lax610153.Regions Lax610153.Detours
structure Faces (P K : Region) (p q : Point) (J : Finset Region) : Prop where
  ne : J.Nonempty
  sub : ∀ C ∈ J, C ⊆ P
  cover : ∀ z ∈ P, ∃ C ∈ J, z ∈ C
  apart : (J : Set Region).PairwiseDisjoint interior
  disks : ∀ C ∈ J, IsDisk C
  conn : ∀ C ∈ J, IsPreconnected (interior C)
  front : ∀ C ∈ J, frontier C ⊆ frontier P ∪ K
  avoid : ∀ C ∈ J, Disjoint K (interior C)
  inheritSide : ∀ A B : Region, IsClosed A → IsClosed B → A ∪ B = frontier P →
    A ∩ B = {p,q} → IsPreconnected A → IsPreconnected B →
    ∀ C ∈ J, frontier C ⊆ A ∪ K ∨ frontier C ⊆ B ∪ K
def DiskSplitting : Prop :=
  ∀ {P K : Region} {p q : Point} {m : ℕ}, IsDisk P →
    p ∈ frontier P → q ∈ frontier P → p ≠ q → arc p q m K → K ⊆ P →
    ∃ J, Faces P K p q J
end Lax610153.DiskFaces
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical
theorem grid_axes (X : Finset ℝ) :
    ∃ f : ℤ → ℝ, StrictMono f ∧ ∀ x ∈ X, ∃ i, f i = x := by
  rcases X.eq_empty_or_nonempty with empty | nonempty
  · subst X
    refine ⟨fun i => i, ?_, by simp⟩
    intro i j hi
    change (i : ℝ) < (j : ℝ)
    exact_mod_cast hi
  have pos := Finset.card_pos.mpr nonempty
  let last := X.card - 1
  have prior : last < X.card := by dsimp [last]; omega
  let rank (i : ℤ) : Fin X.card :=
    ⟨min i.toNat last, (min_le_right _ _).trans_lt prior⟩
  let mid := X.orderEmbOfFin rfl
  let left (i : ℤ) : ℝ := min (i : ℝ) 0
  let right (i : ℤ) : ℝ := max ((i : ℝ) - (last : ℝ)) 0
  let axis (i : ℤ) : ℝ := mid (rank i) + left i + right i
  refine ⟨axis, strictMono_int_of_lt_succ ?_, ?_⟩
  · intro i
    have mRank : rank i ≤ rank (i+1) := by
      change min i.toNat last ≤ min (i+1).toNat last
      exact min_le_min (by omega) le_rfl
    have mMid := mid.monotone mRank
    have castSucc : (i : ℝ) < ((i+1 : ℤ) : ℝ) := by
      exact_mod_cast (show i < i+1 by omega)
    have mLeft : left i ≤ left (i+1) := min_le_min castSucc.le le_rfl
    have mRight : right i ≤ right (i+1) := max_le_max (sub_le_sub_right castSucc.le _) le_rfl
    by_cases neg : i < 0
    · have nonpos : i+1 ≤ 0 := by omega
      have step : left i < left (i+1) := by
        simpa only [left, min_eq_left (show (i : ℝ) ≤ 0 by exact_mod_cast neg.le),
          min_eq_left (show ((i+1 : ℤ) : ℝ) ≤ 0 by exact_mod_cast nonpos)] using castSucc
      exact add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt mMid step) mRight
    by_cases beforeEnd : i < (last : ℤ)
    · have step : mid (rank i) < mid (rank (i+1)) := by
        apply mid.strictMono
        change min i.toNat last < min (i+1).toNat last
        rw [min_eq_left (show i.toNat ≤ last by omega),
          min_eq_left (show (i+1).toNat ≤ last by omega)]
        omega
      exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le step mLeft) mRight
    · have start : (last : ℝ) ≤ (i : ℝ) := by exact_mod_cast (le_of_not_gt beforeEnd)
      have step : right i < right (i+1) := by
        change max ((i : ℝ) - (last : ℝ)) 0 < max (((i+1 : ℤ) : ℝ) - (last : ℝ)) 0
        rw [max_eq_left (sub_nonneg.mpr start),
          max_eq_left (sub_nonneg.mpr (start.trans castSucc.le))]
        exact sub_lt_sub_right castSucc _
      exact add_lt_add_of_le_of_lt (add_le_add mMid mLeft) step
  · intro x hx
    have hit : x ∈ Set.range (X.orderEmbOfFin rfl) := by
      rw [X.range_orderEmbOfFin rfl]
      exact hx
    obtain ⟨j, eq⟩ := Set.mem_range.mp hit
    let i : ℤ := (j.val : ℤ)
    have jle : j.val ≤ last := by
      dsimp [last]
      exact Nat.le_pred_of_lt j.isLt
    have ri : rank i = j := by
      apply Fin.ext
      change min ((j.val : ℤ).toNat) last = j.val
      simpa only [Int.toNat_natCast] using min_eq_left jle
    have li : left i = 0 := by simp [left, i]
    have hi : right i = 0 := by
      apply max_eq_right (sub_nonpos.mpr _)
      change ((j.val : ℤ) : ℝ) ≤ (last : ℝ)
      exact_mod_cast jle
    refine ⟨i, ?_⟩
    simpa only [axis, ri, li, hi, add_zero] using eq
private theorem coordinate_cell {f : ℤ → ℝ} {a b : ℤ}
    (ab : a < b) {x : ℝ} (hx : x ∈ Set.Icc (f a) (f b)) :
    ∃ i ∈ Finset.Ico a b, x ∈ Set.Icc (f i) (f (i+1)) := by
  let H := (Finset.Ico a b).filter fun i => f i ≤ x
  have start : a ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, ab⟩, hx.1⟩
  have nonempty : H.Nonempty := ⟨a, start⟩
  let i := H.max' nonempty
  have hi : i ∈ H := H.max'_mem nonempty
  obtain ⟨cell, left⟩ := Finset.mem_filter.mp hi
  have ib := (Finset.mem_Ico.mp cell).2
  refine ⟨i, cell, left, ?_⟩
  by_cases last : i+1 = b
  · exact last.symm ▸ hx.2
  · by_contra! above
    have next : i+1 ∈ H := Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp cell).1; omega, by omega⟩, above.le⟩
    have impossible := H.le_max' (i+1) next
    change i+1 ≤ i at impossible
    omega
theorem rectangle_mosaic {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {a b c d : ℤ} (ab : a < b) (cd : c < d) :
    mosaic f g ((Finset.Ico a b).product (Finset.Ico c d)) =
      boxSet ⟨⟨f a, f b⟩, ⟨g c, g d⟩⟩ := by
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨⟨i,j⟩, site, loc⟩ := Set.mem_iUnion₂.mp hp
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp site
    have ix := Finset.mem_Ico.mp hi
    have iy := Finset.mem_Ico.mp hj
    exact ⟨⟨(hf.monotone ix.1).trans loc.1.1, loc.1.2.trans (hf.monotone (by omega))⟩,
      ⟨(hg.monotone iy.1).trans loc.2.1, loc.2.2.trans (hg.monotone (by omega))⟩⟩
  · intro p hp
    obtain ⟨i,hi,px⟩ := coordinate_cell ab hp.1
    obtain ⟨j,hj,py⟩ := coordinate_cell cd hp.2
    exact Set.mem_iUnion₂.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,px,py⟩
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions Lax610153.CellGrid
private theorem index_from_interior {f : ℤ → ℝ} (hf : StrictMono f)
    {i j : ℤ} {t : ℝ} (hi : t ∈ Set.Ioo (f i) (f (i + 1)))
    (hj : t ∈ Set.Icc (f j) (f (j + 1))) : i = j := by
  rcases lt_trichotomy i j with ij | eq | ji
  · exact (hi.2.not_ge ((hf.monotone (show i + 1 ≤ j by omega)).trans hj.1)).elim
  · exact eq
  · exact (hi.1.not_ge (hj.2.trans (hf.monotone (show j + 1 ≤ i by omega)))).elim
theorem square_interior_unique {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {p q : Site} {x : Point} (hx : x ∈ interior (boxSet (square f g p)))
    (hy : x ∈ boxSet (square f g q)) : p = q := by
  rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc] at hx
  exact Prod.ext (index_from_interior hf hx.1 hy.1) (index_from_interior hg hx.2 hy.2)
private def axisGap (f : ℤ → ℝ) (p : ℤ) (r : Bool) : ℝ :=
  if r then f (p + 1) - f p else f p - f (p - 1)
private theorem axisGap_pos {f : ℤ → ℝ} (hf : StrictMono f) (p : ℤ) (r : Bool) :
    0 < axisGap f p r := by
  cases r
  · exact sub_pos.mpr (hf (by omega))
  · exact sub_pos.mpr (hf (by omega))
private theorem near_axis {f : ℤ → ℝ} {p : ℤ} {r : Bool} {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (axisGap f p r)) :
    offset (f p) t r ∈ Set.Ioo (f (if r then p else p - 1)) (f ((if r then p else p - 1) + 1)) := by
  obtain ⟨pos, room⟩ := ht
  cases r <;> simp only [axisGap, offset, Bool.false_eq_true, if_false, if_true,
    sub_add_cancel, Set.mem_Ioo] at room ⊢ <;> constructor <;> linarith
theorem cell_quadrant {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (p : Site) (r u : Bool) :
    quadrant (mosaic f g W) (node f g p) r u ↔ incident p r u ∈ W := by
  have gx := axisGap_pos hf p.1 r
  have gy := axisGap_pos hg p.2 u
  have inward {x y : ℝ} (hx : x ∈ Set.Ioo 0 (axisGap f p.1 r))
      (hy : y ∈ Set.Ioo 0 (axisGap g p.2 u)) :
      (offset (node f g p).1 x r, offset (node f g p).2 y u) ∈
        interior (boxSet (square f g (incident p r u))) := by
    rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc]
    exact ⟨near_axis hx, near_axis hy⟩
  constructor
  · rintro ⟨δ, δpos, around⟩
    obtain ⟨x, xpos, xlt⟩ := exists_between (lt_min δpos gx)
    obtain ⟨y, ypos, ylt⟩ := exists_between (lt_min δpos gy)
    obtain ⟨q, hq, atQ⟩ := Set.mem_iUnion₂.mp
      (around x ⟨xpos, xlt.trans_le (min_le_left _ _)⟩ y ⟨ypos, ylt.trans_le (min_le_left _ _)⟩)
    have eq := square_interior_unique hf hg
      (inward ⟨xpos, xlt.trans_le (min_le_right _ _)⟩ ⟨ypos, ylt.trans_le (min_le_right _ _)⟩) atQ
    exact eq.symm ▸ hq
  · intro mem
    refine ⟨min (axisGap f p.1 r) (axisGap g p.2 u), lt_min gx gy, ?_⟩
    intro x hx y hy
    exact Set.mem_iUnion₂.mpr ⟨incident p r u, mem, interior_subset
      (inward ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩ ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩)⟩
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical
variable {P Q : Region} {p x : Point} {r u : Bool}
theorem closed_sector (closed : IsClosed P) (inside : quadrant P p r u) :
    ∃ δ > 0, ∀ a ∈ Set.Icc 0 δ, ∀ b ∈ Set.Icc 0 δ, (offset p.1 a r,offset p.2 b u) ∈ P := by
  obtain ⟨δ,pos,fill⟩ := inside
  let j (z : Point) : Point := (offset p.1 z.1 r,offset p.2 z.2 u)
  have maps : Set.MapsTo j (Set.Ioo 0 δ ×ˢ Set.Ioo 0 δ) P :=
    fun z hz => fill _ hz.1 _ hz.2
  have cont : Continuous j := by
    cases r <;> cases u <;> simp only [j,offset,if_true,if_false,Bool.false_eq_true] <;> fun_prop
  have c := maps.closure cont
  rw [closure_prod_eq,closure_Ioo pos.ne,closed.closure_eq] at c
  exact ⟨δ,pos,fun a ha b hb => c (x := (a,b)) ⟨ha,hb⟩⟩
private theorem offset_window {p a d : ℝ} (ha : a ∈ Set.Ioo (p-d) (p+d)) :
    ∃ r : Bool, ∃ t ∈ Set.Icc 0 d, offset p t r = a := by
  rcases le_total p a with h|h
  · exact ⟨true,a-p,⟨sub_nonneg.mpr h,by linarith [ha.2]⟩,by simp [offset]⟩
  · exact ⟨false,p-a,⟨sub_nonneg.mpr h,by linarith [ha.1]⟩,by simp [offset]⟩
theorem interior_quadrants (closed : IsClosed P) :
    p ∈ interior P ↔ ∀ r u, quadrant P p r u := by
  constructor
  · intro hp r u
    obtain ⟨δ,pos,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    rw [← ball_prod_same p.1 p.2,Real.ball_eq_Ioo,Real.ball_eq_Ioo] at sub
    refine ⟨δ,pos,?_⟩
    intro a ha b hb
    apply sub
    constructor
    · cases r <;> simp only [offset,if_true,if_false,Bool.false_eq_true,Set.mem_Ioo] <;>
        constructor <;> linarith [ha.1,ha.2]
    · cases u <;> simp only [offset,if_true,if_false,Bool.false_eq_true,Set.mem_Ioo] <;>
        constructor <;> linarith [hb.1,hb.2]
  intro all
  choose d pos fill using fun r u => closed_sector closed (all r u)
  obtain ⟨i,_,low⟩ := Finset.exists_min_image (Finset.univ : Finset (Bool × Bool))
    (fun i => d i.1 i.2) Finset.univ_nonempty
  apply mem_interior_iff_mem_nhds.mpr
  refine Metric.mem_nhds_iff.mpr ⟨_,pos i.1 i.2,?_⟩
  rw [← ball_prod_same p.1 p.2,Real.ball_eq_Ioo,Real.ball_eq_Ioo]
  rintro ⟨a,b⟩ ⟨ha,hb⟩
  obtain ⟨r,t,ht,rfl⟩ := offset_window ha
  obtain ⟨u,z,hz,rfl⟩ := offset_window hb
  have le : d i.1 i.2 ≤ d r u := low (r,u) (Finset.mem_univ _)
  exact fill r u _ ⟨ht.1,ht.2.trans le⟩ _ ⟨hz.1,hz.2.trans le⟩
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions
open scoped Classical
theorem region_isClosed {P : Region} (h : IsRegion P) : IsClosed P := by
  obtain ⟨k, boxes, _, rfl⟩ := h
  exact isClosed_iUnion_of_finite fun i =>
    isClosed_Icc.prod isClosed_Icc
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical
variable {f g : ℤ → ℝ} {P : Region}
theorem proper_square (hf : StrictMono f) (hg : StrictMono g) (p : Site) :
    proper (square f g p) :=
  ⟨hf (lt_add_one _),hg (lt_add_one _)⟩
theorem box_regular {Q : Box ℝ} (h : proper Q) : closure (interior (boxSet Q)) = boxSet Q := by
  rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc,closure_prod_eq,
    closure_Ioo h.1.ne,closure_Ioo h.2.ne]
theorem box_open_nonempty {Q : Box ℝ} (h : proper Q) : (interior (boxSet Q)).Nonempty := by
  rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
  exact (Set.nonempty_Ioo.mpr h.1).prod (Set.nonempty_Ioo.mpr h.2)
theorem finite_boxes {α : Type*} (W : Finset α) (R : α → Box ℝ)
    (reg : ∀ i ∈ W, proper (R i)) : IsRegion (⋃ i ∈ W, boxSet (R i)) := by
  let e := (Fintype.equivFin ↥W).symm
  refine ⟨_,fun j => R (e j).val,fun j => reg _ (e j).property,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion.mpr ⟨e.symm ⟨i,hi⟩,by simpa only [Equiv.apply_symm_apply] using hx⟩
  · intro hx
    obtain ⟨j,hx⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion₂.mpr ⟨_,(e j).property,hx⟩
theorem mosaic_region (hf : StrictMono f) (hg : StrictMono g) (W : Finset Site) :
    IsRegion (mosaic f g W) :=
  finite_boxes W (square f g) (fun p _ => proper_square hf hg p)
theorem incident_occupied (hf : StrictMono f) (hg : StrictMono g)
    {W : Finset Site} {p : Site} {x : Point} (hx : x ∈ interior (mosaic f g W))
    (hit : x ∈ boxSet (square f g p)) : p ∈ W := by
  rw [← box_regular (proper_square hf hg p)] at hit
  obtain ⟨y,hy,inCell⟩ := mem_closure_iff.mp hit _ isOpen_interior hx
  obtain ⟨q,hq,inside⟩ := Set.mem_iUnion₂.mp (interior_subset hy)
  exact (square_interior_unique hf hg inCell inside).symm ▸ hq
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions  Lax610153.Ranking
theorem region_enclosing_box {P : Region} (reg : IsRegion P) :
    ∃ B : Box ℝ, proper B ∧ P ⊆ interior (boxSet B) := by
  have compact : IsCompact P := by
    obtain ⟨n,boxes,_,rfl⟩ := reg
    exact isCompact_iUnion fun _ => isCompact_Icc.prod isCompact_Icc
  have projX := compact.image (continuous_fst : Continuous (Prod.fst : Point → ℝ))
  have projY := compact.image (continuous_snd : Continuous (Prod.snd : Point → ℝ))
  obtain ⟨xl,lowX⟩ := projX.bddBelow
  obtain ⟨xu,highX⟩ := projX.bddAbove
  obtain ⟨yl,lowY⟩ := projY.bddBelow
  obtain ⟨yu,highY⟩ := projY.bddAbove
  let B : Box ℝ := ⟨⟨min xl 0 - 1,max xu 0 + 1⟩,⟨min yl 0 - 1,max yu 0 + 1⟩⟩
  have lo_lt (a : ℝ) : min a 0 - 1 < 0 := by linarith [min_le_right a 0]
  have hi_lt (a : ℝ) : 0 < max a 0 + 1 := by linarith [le_max_right a 0]
  have size : proper B := ⟨(lo_lt xl).trans (hi_lt xu),(lo_lt yl).trans (hi_lt yu)⟩
  refine ⟨B,size,?_⟩
  rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
  intro p hp
  have x : p.1 ∈ Prod.fst '' P := Set.mem_image_of_mem _ hp
  have y : p.2 ∈ Prod.snd '' P := Set.mem_image_of_mem _ hp
  have lower {a z : ℝ} (h : a ≤ z) : min a 0 - 1 < z := by linarith [min_le_left a 0]
  have upper {a z : ℝ} (h : z ≤ a) : z < max a 0 + 1 := by linarith [le_max_left a 0]
  exact ⟨⟨lower (lowX x),upper (highX x)⟩,⟨lower (lowY y),upper (highY y)⟩⟩
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.CellGrid Lax610153.GridIndex
open scoped Classical
theorem edge_swap (W : Finset Site) : ∀ x y, edge W x y → edge W y x := by
  intro x y he
  rcases he with eastward | westward | northward | southward
  · exact Or.inr (Or.inl eastward)
  · exact Or.inl westward
  · exact Or.inr (Or.inr (Or.inr northward))
  · exact Or.inr (Or.inr (Or.inl southward))
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open scoped Classical
private theorem axis_cell_index {f : ℤ → ℝ} (hf : StrictMono f) {i j : ℤ} {x : ℝ}
    (inside : x ∈ Set.Ioo (f i) (f (i+1))) (closed : x ∈ Set.Icc (f j) (f (j+1))) : i = j := by
  rcases lt_trichotomy i j with before | same | after
  · exact (not_lt_of_ge ((hf.monotone (show i+1 ≤ j by omega)).trans closed.1) inside.2).elim
  · exact same
  · exact (not_lt_of_ge (closed.2.trans (hf.monotone (show j+1 ≤ i by omega))) inside.1).elim
theorem horizontal_edge_status {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (p : Site) {x : ℝ} (hx : x ∈ Set.Ioo (f p.1) (f (p.1+1))) :
    ((x,g p.2) ∈ mosaic f g W ↔ p ∈ W ∨ (p.1,p.2-1) ∈ W) ∧
    ((x,g p.2) ∈ interior (mosaic f g W) ↔ p ∈ W ∧ (p.1,p.2-1) ∈ W) ∧
    ((x,g p.2) ∈ frontier (mosaic f g W) ↔ ¬ (p ∈ W ↔ (p.1,p.2-1) ∈ W)) := by
  let below : Site := (p.1,p.2-1)
  have higher : g p.2 < g (p.2+1) := hg (by omega)
  have lower : g (p.2-1) < g p.2 := hg (by omega)
  have upBox : (x,g p.2) ∈ boxSet (square f g p) := ⟨⟨hx.1.le,hx.2.le⟩,le_rfl,higher.le⟩
  have downBox : (x,g p.2) ∈ boxSet (square f g below) := by
    refine ⟨⟨hx.1.le,hx.2.le⟩,lower.le,?_⟩
    change g p.2 ≤ g (p.2-1+1)
    rw [sub_add_cancel]
  have mem : (x,g p.2) ∈ mosaic f g W ↔ p ∈ W ∨ below ∈ W := by
    constructor
    · intro hit
      obtain ⟨q,hq,inBox⟩ := Set.mem_iUnion₂.mp hit
      have eqX : p.1 = q.1 := axis_cell_index hf hx inBox.1
      have first : q.2 ≤ p.2 := hg.le_iff_le.mp inBox.2.1
      have last : p.2 ≤ q.2+1 := hg.le_iff_le.mp inBox.2.2
      by_cases same : q.2 = p.2
      · exact Or.inl (Prod.ext eqX.symm same ▸ hq)
      · have eqY : q.2 = p.2-1 := by omega
        have eq : q = below := Prod.ext eqX.symm eqY
        exact Or.inr (eq ▸ hq)
    · rintro (hin | hin)
      · exact Set.mem_iUnion₂.mpr ⟨p,hin,upBox⟩
      · exact Set.mem_iUnion₂.mpr ⟨below,hin,downBox⟩
  have inside : (x,g p.2) ∈ interior (mosaic f g W) ↔ p ∈ W ∧ below ∈ W := by
    constructor
    · intro atPoint
      exact ⟨incident_occupied hf hg atPoint upBox,incident_occupied hf hg atPoint downBox⟩
    · rintro ⟨up,down⟩
      let N := Set.Ioo (f p.1) (f (p.1+1)) ×ˢ Set.Ioo (g (p.2-1)) (g (p.2+1))
      have sub : N ⊆ mosaic f g W := by
        rintro ⟨a,b⟩ ⟨xNear,yNear⟩
        by_cases low : b ≤ g p.2
        · refine Set.mem_iUnion₂.mpr ⟨below,down,⟨xNear.1.le,xNear.2.le⟩,yNear.1.le,?_⟩
          change b ≤ g (p.2-1+1)
          rwa [sub_add_cancel]
        · exact Set.mem_iUnion₂.mpr ⟨p,up,⟨xNear.1.le,xNear.2.le⟩,(le_of_not_ge low),yNear.2.le⟩
      exact (interior_maximal sub (isOpen_Ioo.prod isOpen_Ioo)) ⟨hx,lower,higher⟩
  refine ⟨mem,inside,?_⟩
  change (x,g p.2) ∈ frontier (mosaic f g W) ↔ ¬ (p ∈ W ↔ below ∈ W)
  rw [frontier, (region_isClosed (mosaic_region hf hg W)).closure_eq, Set.mem_sdiff, mem, inside]
  tauto
private def swappedCells (W : Finset Site) : Finset Site := W.image Prod.swap
private theorem swapped_mem (W : Finset Site) (p : Site) : p.swap ∈ swappedCells W ↔ p ∈ W := by
  constructor
  · intro hp
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hp
    have same : q = p := by simpa only [Prod.swap_swap] using congrArg Prod.swap eq
    exact same ▸ hq
  · exact fun hp => Finset.mem_image_of_mem _ hp
private theorem swap_mosaic (f g : ℤ → ℝ) (W : Finset Site) :
    Homeomorph.prodComm ℝ ℝ '' mosaic f g W = mosaic g f (swappedCells W) := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨p,hp,inCell⟩ := Set.mem_iUnion₂.mp hy
    exact Set.mem_iUnion₂.mpr ⟨p.swap,(swapped_mem W p).mpr hp,inCell.2,inCell.1⟩
  · intro hz
    obtain ⟨q,hq,inCell⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨z.swap,Set.mem_iUnion₂.mpr ⟨p,hp,inCell.2,inCell.1⟩,rfl⟩
private theorem image_at {e : Point ≃ₜ Point} {P : Region} {x : Point} :
    e x ∈ e '' P ↔ x ∈ P := by
  constructor
  · rintro ⟨y,hy,eq⟩
    exact e.injective eq ▸ hy
  · exact fun hy => ⟨x,hy,rfl⟩
theorem vertical_edge_status {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (p : Site) {y : ℝ} (hy : y ∈ Set.Ioo (g p.2) (g (p.2+1))) :
    ((f p.1,y) ∈ mosaic f g W ↔ p ∈ W ∨ (p.1-1,p.2) ∈ W) ∧
    ((f p.1,y) ∈ interior (mosaic f g W) ↔ p ∈ W ∧ (p.1-1,p.2) ∈ W) ∧
    ((f p.1,y) ∈ frontier (mosaic f g W) ↔ ¬ (p ∈ W ↔ (p.1-1,p.2) ∈ W)) := by
  let e := Homeomorph.prodComm ℝ ℝ
  let z : Point := (f p.1,y)
  have moved : e '' mosaic f g W = mosaic g f (swappedCells W) := swap_mosaic f g W
  have mem : (y,f p.1) ∈ mosaic g f (swappedCells W) ↔ z ∈ mosaic f g W := by
    rw [← moved]
    exact image_at (e := e) (x := z)
  have inside : (y,f p.1) ∈ interior (mosaic g f (swappedCells W)) ↔ z ∈ interior (mosaic f g W) := by
    rw [← moved, ← e.image_interior]
    exact image_at (e := e) (x := z)
  have rim : (y,f p.1) ∈ frontier (mosaic g f (swappedCells W)) ↔ z ∈ frontier (mosaic f g W) := by
    rw [← moved, ← e.image_frontier]
    exact image_at (e := e) (x := z)
  have status := horizontal_edge_status hg hf (swappedCells W) p.swap hy
  change ((y,f p.1) ∈ mosaic g f (swappedCells W) ↔ p.swap ∈ swappedCells W ∨
    ((p.1-1,p.2) : Site).swap ∈ swappedCells W) ∧
    ((y,f p.1) ∈ interior (mosaic g f (swappedCells W)) ↔ p.swap ∈ swappedCells W ∧
    ((p.1-1,p.2) : Site).swap ∈ swappedCells W) ∧
    ((y,f p.1) ∈ frontier (mosaic g f (swappedCells W)) ↔ ¬ (p.swap ∈ swappedCells W ↔
    ((p.1-1,p.2) : Site).swap ∈ swappedCells W)) at status
  simpa only [mem,inside,rim,swapped_mem,z] using status
theorem horizontal_edge_eq {f g : ℤ → ℝ} (hf : StrictMono f) (p : Site) :
    Set.uIcc (node f g p) (node f g (east p)) =
      Set.Icc (f p.1) (f (p.1+1)) ×ˢ {g p.2} := by
  rw [Set.uIcc_prod_eq]
  change Set.uIcc (f p.1) (f (p.1+1)) ×ˢ Set.uIcc (g p.2) (g p.2) = _
  rw [Set.uIcc_of_le (hf.monotone (by omega)), Set.uIcc_self]
theorem vertical_edge_eq {f g : ℤ → ℝ} (hg : StrictMono g) (p : Site) :
    Set.uIcc (node f g p) (node f g (north p)) =
      {f p.1} ×ˢ Set.Icc (g p.2) (g (p.2+1)) := by
  rw [Set.uIcc_prod_eq]
  change Set.uIcc (f p.1) (f p.1) ×ˢ Set.uIcc (g p.2) (g (p.2+1)) = _
  rw [Set.uIcc_of_le (hg.monotone (by omega)), Set.uIcc_self]
theorem horizontal_frontier {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (p : Site) :
    Set.uIcc (node f g p) (node f g (east p)) ⊆ frontier (mosaic f g W) ↔
      ¬ (p ∈ W ↔ (p.1,p.2-1) ∈ W) := by
  rw [horizontal_edge_eq hf]
  have length : f p.1 < f (p.1+1) := hf (by omega)
  constructor
  · intro sub
    obtain ⟨x,lo,hi⟩ := exists_between length
    exact (horizontal_edge_status hf hg W p ⟨lo,hi⟩).2.2.mp (sub ⟨⟨lo.le,hi.le⟩,rfl⟩)
  · intro mixed
    have closedEdge : closure (Set.Ioo (f p.1) (f (p.1+1)) ×ˢ {g p.2}) =
        Set.Icc (f p.1) (f (p.1+1)) ×ˢ {g p.2} := by
      rw [closure_prod_eq, closure_Ioo length.ne, isClosed_singleton.closure_eq]
    rw [← closedEdge]
    apply closure_minimal _ isClosed_frontier
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact (horizontal_edge_status hf hg W p hx).2.2.mpr mixed
theorem vertical_frontier {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (p : Site) :
    Set.uIcc (node f g p) (node f g (north p)) ⊆ frontier (mosaic f g W) ↔
      ¬ (p ∈ W ↔ (p.1-1,p.2) ∈ W) := by
  rw [vertical_edge_eq hg]
  have length : g p.2 < g (p.2+1) := hg (by omega)
  constructor
  · intro sub
    obtain ⟨y,lo,hi⟩ := exists_between length
    exact (vertical_edge_status hf hg W p ⟨lo,hi⟩).2.2.mp (sub ⟨rfl,lo.le,hi.le⟩)
  · intro mixed
    have closedEdge : closure ({f p.1} ×ˢ Set.Ioo (g p.2) (g (p.2+1))) =
        {f p.1} ×ˢ Set.Icc (g p.2) (g (p.2+1)) := by
      rw [closure_prod_eq, isClosed_singleton.closure_eq, closure_Ioo length.ne]
    rw [← closedEdge]
    apply closure_minimal _ isClosed_frontier
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact (vertical_edge_status hf hg W p hy).2.2.mpr mixed
theorem grid_vertex_interior {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (p : Site) :
    node f g p ∈ interior (mosaic f g W) ↔ ∀ r u, incident p r u ∈ W :=
  (interior_quadrants (region_isClosed (mosaic_region hf hg W))).trans
    (forall_congr' fun r => forall_congr' fun u => cell_quadrant hf hg W p r u)
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open  Lax610153.GridIndex
open scoped Classical
theorem edge_frontier {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {A : Finset Site} {x y : Site} (e : edge A x y) :
    Set.uIcc (node f g x) (node f g y) ⊆ frontier (mosaic f g A) := by
  rcases e with ⟨eastward,rfl⟩ | ⟨westward,rfl⟩ | ⟨northward,rfl⟩ | ⟨southward,rfl⟩
  · exact (horizontal_frontier hf hg A x).mpr eastward
  · rw [Set.uIcc_comm]
    exact (horizontal_frontier hf hg A y).mpr westward
  · exact (vertical_frontier hf hg A x).mpr northward
  · rw [Set.uIcc_comm]
    exact (vertical_frontier hf hg A y).mpr southward
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open Lax610153.GridIndex Lax610153.BoundaryTime
open scoped Classical
open Lax610153.PlaneNet (west south)
private theorem edge_east {W : Finset Site} {x : Site} (h : hor W x) : edge W x (east x) :=
  Or.inl ⟨h,rfl⟩
private theorem edge_north {W : Finset Site} {x : Site} (h : ver W x) : edge W x (north x) :=
  Or.inr (Or.inr (Or.inl ⟨h,rfl⟩))
private theorem edge_west {W : Finset Site} {x : Site} (h : hor W (west x)) : edge W x (west x) :=
  Or.inr (Or.inl ⟨h,by simp [east,west]⟩)
private theorem edge_south {W : Finset Site} {x : Site} (h : ver W (south x)) : edge W x (south x) :=
  Or.inr (Or.inr (Or.inr ⟨h,by simp [north,south]⟩))
private theorem occupied_direction {W : Finset Site} {x : Site} (ex : ∃ y, edge W x y) :
    hor W x ∨ hor W (west x) ∨ ver W x ∨ ver W (south x) := by
  obtain ⟨y,e⟩ := ex
  rcases e with ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl (by simpa [east,west] using h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (by simpa [north,south] using h)))
theorem grid_two (W : Finset Site) (x : Site) (ex : ∃ y, edge W x y) :
    ∃ u v, u ≠ v ∧ edge W x u ∧ edge W x v := by
  by_contra none
  have avoid (u v : Site) (ne : u ≠ v) (hu : edge W x u) : ¬ edge W x v :=
    fun hv => none ⟨u,v,ne,hu,hv⟩
  have ew : east x ≠ west x := by simp [east,west,Prod.ext_iff]; omega
  have en : east x ≠ north x := by simp [east,north,Prod.ext_iff]
  have es : east x ≠ south x := by simp [east,south,Prod.ext_iff]
  have wn : west x ≠ north x := by simp [west,north,Prod.ext_iff]
  have ws : west x ≠ south x := by simp [west,south,Prod.ext_iff]
  have ns : north x ≠ south x := by simp [north,south,Prod.ext_iff]; omega
  let a := x ∈ W
  let b := west x ∈ W
  let c := (x.1-1,x.2-1) ∈ W
  let d := south x ∈ W
  have eastTest : hor W x ↔ ¬ (a ↔ d) := Iff.rfl
  have westTest : hor W (west x) ↔ ¬ (b ↔ c) := Iff.rfl
  have northTest : ver W x ↔ ¬ (a ↔ b) := Iff.rfl
  have southTest : ver W (south x) ↔ ¬ (d ↔ c) := Iff.rfl
  rcases occupied_direction ex with h | h | h | h
  · have w : ¬ hor W (west x) := fun hit => avoid _ _ ew (edge_east h) (edge_west hit)
    have n : ¬ ver W x := fun hit => avoid _ _ en (edge_east h) (edge_north hit)
    have s : ¬ ver W (south x) := fun hit => avoid _ _ es (edge_east h) (edge_south hit)
    rw [eastTest] at h
    rw [westTest,not_not] at w
    rw [northTest,not_not] at n
    rw [southTest,not_not] at s
    exact h (n.trans (w.trans s.symm))
  · have e : ¬ hor W x := fun hit => avoid _ _ ew.symm (edge_west h) (edge_east hit)
    have n : ¬ ver W x := fun hit => avoid _ _ wn (edge_west h) (edge_north hit)
    have s : ¬ ver W (south x) := fun hit => avoid _ _ ws (edge_west h) (edge_south hit)
    rw [westTest] at h
    rw [eastTest,not_not] at e
    rw [northTest,not_not] at n
    rw [southTest,not_not] at s
    exact h (n.symm.trans (e.trans s))
  · have e : ¬ hor W x := fun hit => avoid _ _ en.symm (edge_north h) (edge_east hit)
    have w : ¬ hor W (west x) := fun hit => avoid _ _ wn.symm (edge_north h) (edge_west hit)
    have s : ¬ ver W (south x) := fun hit => avoid _ _ ns (edge_north h) (edge_south hit)
    rw [northTest] at h
    rw [eastTest,not_not] at e
    rw [westTest,not_not] at w
    rw [southTest,not_not] at s
    exact h (e.trans (s.trans w.symm))
  · have e : ¬ hor W x := fun hit => avoid _ _ es.symm (edge_south h) (edge_east hit)
    have w : ¬ hor W (west x) := fun hit => avoid _ _ ws.symm (edge_south h) (edge_west hit)
    have n : ¬ ver W x := fun hit => avoid _ _ ns.symm (edge_south h) (edge_north hit)
    rw [southTest] at h
    rw [eastTest,not_not] at e
    rw [westTest,not_not] at w
    rw [northTest,not_not] at n
    exact h (e.symm.trans (n.trans w))
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.CellGrid Lax610153.GridIndex
theorem grid_edge_frontier {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) {x y : Site} (e : edge W x y) :
    Set.uIcc (node f g x) (node f g y) ⊆ frontier (mosaic f g W) := by
  rcases e with ⟨eh,rfl⟩ | ⟨eh,rfl⟩ | ⟨ev,rfl⟩ | ⟨ev,rfl⟩
  · exact (horizontal_frontier hf hg W _).mpr eh
  · rw [Set.uIcc_comm]
    exact (horizontal_frontier hf hg W _).mpr eh
  · exact (vertical_frontier hf hg W _).mpr ev
  · rw [Set.uIcc_comm]
    exact (vertical_frontier hf hg W _).mpr ev
private theorem horizontal_open_frontier {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (x : Site) {p : Point}
    (relative : p ∈ Set.uIcc (node f g x) (node f g (east x)) \ {node f g x,node f g (east x)})
    (hit : p ∈ frontier (mosaic f g W)) : hor W x := by
  obtain ⟨u,v⟩ := p
  obtain ⟨on,ends⟩ := relative
  rw [horizontal_edge_eq hf] at on
  obtain ⟨bounds,level⟩ := on
  obtain rfl := Set.mem_singleton_iff.mp level
  have lower : f x.1 < u := lt_of_le_of_ne bounds.1 (fun eq =>
    ends (Set.mem_insert_iff.mpr (Or.inl (Prod.ext eq.symm rfl))))
  have upper : u < f (x.1+1) := lt_of_le_of_ne bounds.2 (fun eq =>
    ends (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (Prod.ext eq rfl)))))
  exact (horizontal_edge_status hf hg W x ⟨lower,upper⟩).2.2.mp hit
private theorem vertical_open_frontier {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (x : Site) {p : Point}
    (relative : p ∈ Set.uIcc (node f g x) (node f g (north x)) \ {node f g x,node f g (north x)})
    (hit : p ∈ frontier (mosaic f g W)) : ver W x := by
  obtain ⟨u,v⟩ := p
  obtain ⟨on,ends⟩ := relative
  rw [vertical_edge_eq hg] at on
  obtain ⟨level,bounds⟩ := on
  obtain rfl := Set.mem_singleton_iff.mp level
  have lower : g x.2 < v := lt_of_le_of_ne bounds.1 (fun eq =>
    ends (Set.mem_insert_iff.mpr (Or.inl (Prod.ext rfl eq.symm))))
  have upper : v < g (x.2+1) := lt_of_le_of_ne bounds.2 (fun eq =>
    ends (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (Prod.ext rfl eq)))))
  exact (vertical_edge_status hf hg W x ⟨lower,upper⟩).2.2.mp hit
theorem open_frontier_edge {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) {x y : Site} (adj : neighbor x y) {p : Point}
    (on : p ∈ Set.uIcc (node f g x) (node f g y) \ {node f g x,node f g y})
    (hit : p ∈ frontier (mosaic f g W)) : edge W x y := by
  have opposite : p ∈ Set.uIcc (node f g y) (node f g x) \ {node f g y,node f g x} := by
    rwa [Set.uIcc_comm,Set.pair_comm]
  rcases adj with eastward | northward | westward | southward
  · subst y
    exact Or.inl ⟨horizontal_open_frontier hf hg W x on hit,rfl⟩
  · subst y
    exact Or.inr (Or.inr (Or.inl ⟨vertical_open_frontier hf hg W x on hit,rfl⟩))
  · subst x
    exact Or.inr (Or.inl ⟨horizontal_open_frontier hf hg W y opposite hit,rfl⟩)
  · subst x
    exact Or.inr (Or.inr (Or.inr ⟨vertical_open_frontier hf hg W y opposite hit,rfl⟩))
private theorem occupied_incident {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (x : Site) (hit : node f g x ∈ mosaic f g W) :
    ∃ r u : Bool, incident x r u ∈ W := by
  obtain ⟨p,hp,inCell⟩ := Set.mem_iUnion₂.mp hit
  have xl : p.1 ≤ x.1 := hf.le_iff_le.mp inCell.1.1
  have xr : x.1 ≤ p.1+1 := hf.le_iff_le.mp inCell.1.2
  have yl : p.2 ≤ x.2 := hg.le_iff_le.mp inCell.2.1
  have yr : x.2 ≤ p.2+1 := hg.le_iff_le.mp inCell.2.2
  have xs : p.1 = x.1 ∨ p.1 = x.1-1 := by omega
  have ys : p.2 = x.2 ∨ p.2 = x.2-1 := by omega
  rcases xs with sx | sx <;> rcases ys with sy | sy
  · exact ⟨true,true,(Prod.ext sx sy : p = incident x true true) ▸ hp⟩
  · exact ⟨true,false,(Prod.ext sx sy : p = incident x true false) ▸ hp⟩
  · exact ⟨false,true,(Prod.ext sx sy : p = incident x false true) ▸ hp⟩
  · exact ⟨false,false,(Prod.ext sx sy : p = incident x false false) ▸ hp⟩
theorem node_on_frontier {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (x : Site) :
    node f g x ∈ frontier (mosaic f g W) ↔ ∃ y, edge W x y := by
  constructor
  · intro rim
    have closed := region_isClosed (mosaic_region hf hg W)
    have hit : node f g x ∈ mosaic f g W := closed.closure_eq ▸ rim.1
    obtain ⟨r,u,occ⟩ := occupied_incident hf hg W x hit
    by_contra noEdge
    have eastAgree : (incident x true true ∈ W ↔ incident x true false ∈ W) := by
      by_contra gap
      exact noEdge ⟨east x,Or.inl ⟨by simpa [hor,incident] using gap,rfl⟩⟩
    have northAgree : (incident x true true ∈ W ↔ incident x false true ∈ W) := by
      by_contra gap
      exact noEdge ⟨north x,Or.inr (Or.inr (Or.inl ⟨by simpa [ver,incident] using gap,rfl⟩))⟩
    have done : east (incident x false true) = x := by
      simp [east,incident]
    have westAgree : (incident x false true ∈ W ↔ incident x false false ∈ W) := by
      by_contra gap
      exact noEdge ⟨incident x false true,Or.inr (Or.inl ⟨by simpa [hor,incident] using gap,done.symm⟩)⟩
    have all : ∀ a b, incident x a b ∈ W ↔ incident x true true ∈ W := by
      intro a b
      cases a <;> cases b
      · exact westAgree.symm.trans northAgree.symm
      · exact northAgree.symm
      · exact eastAgree.symm
      · exact Iff.rfl
    have tt := (all r u).mp occ
    exact rim.2 ((grid_vertex_interior hf hg W x).mpr (fun a b => (all a b).mpr tt))
  · rintro ⟨y,e⟩
    exact (grid_edge_frontier hf hg W e) Set.left_mem_uIcc
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open Lax610153.GridIndex Lax610153.BoundaryTime
theorem arc_separation {P : Region} {γ : ℝ → Point}
    (cont : ContinuousOn γ (Set.Icc 0 1)) (ends : γ 0 = γ 1)
    (inj : Set.InjOn γ (Set.Ico 0 1)) (image : γ '' Set.Icc 0 1 = frontier P)
    {a b u v : ℝ} (ha : a ∈ Set.Ico 0 1) (hb : b ∈ Set.Ico 0 1)
    (hu : u ∈ Set.Ico 0 1) (hv : v ∈ Set.Ico 0 1)
    (order : a < u ∧ u < b) (other : v < a ∨ b < v)
    {L : Region} (conn : IsPreconnected L) (sub : L ⊆ frontier P)
    (first : γ a ∈ L) (last : γ b ∈ L) : γ u ∈ L ∨ γ v ∈ L := by
  let l := min u v
  let r := max u v
  let middle : Set ℝ := Set.Icc l r
  let outer : Set ℝ := Set.Icc 0 l ∪ Set.Icc r 1
  let A := γ '' middle
  let B := γ '' outer
  have l0 : 0 ≤ l := le_min hu.1 hv.1
  have r1 : r < 1 := max_lt hu.2 hv.2
  have l_r : l ≤ r := min_le_max
  have middleSub : middle ⊆ Set.Icc 0 1 :=
    fun _ ht => ⟨l0.trans ht.1, ht.2.trans r1.le⟩
  have outerSub : outer ⊆ Set.Icc 0 1 := by
    rintro t (ht | ht)
    · exact ⟨ht.1, ht.2.trans (l_r.trans r1.le)⟩
    · exact ⟨(l0.trans l_r).trans ht.1, ht.2⟩
  have closedA : IsClosed A :=
    (isCompact_Icc.image_of_continuousOn (cont.mono middleSub)).isClosed
  have closedB : IsClosed B :=
    ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn (cont.mono outerSub)).isClosed
  have cover : L ⊆ A ∪ B := by
    intro z hz
    have rim := sub hz
    rw [← image] at rim
    obtain ⟨t,ht,rfl⟩ := rim
    by_cases hl : t ≤ l
    · exact Or.inr ⟨t,Or.inl ⟨ht.1,hl⟩,rfl⟩
    · by_cases hr : r ≤ t
      · exact Or.inr ⟨t,Or.inr ⟨hr,ht.2⟩,rfl⟩
      · exact Or.inl ⟨t,⟨le_of_not_ge hl,le_of_not_ge hr⟩,rfl⟩
  have touches : (L ∩ A).Nonempty ∧ (L ∩ B).Nonempty := by
    rcases other with vu | uv
    · have vu' : v ≤ u := (vu.trans order.1).le
      have midA : a ∈ middle := by
        change min u v ≤ a ∧ a ≤ max u v
        rw [min_eq_right vu',max_eq_left vu']
        exact ⟨vu.le,order.1.le⟩
      have outB : b ∈ outer := by
        refine Or.inr ⟨?_,hb.2.le⟩
        change max u v ≤ b
        rw [max_eq_left vu']
        exact order.2.le
      exact ⟨⟨γ a,first,⟨a,midA,rfl⟩⟩,⟨γ b,last,⟨b,outB,rfl⟩⟩⟩
    · have uv' : u ≤ v := (order.2.trans uv).le
      have midB : b ∈ middle := by
        change min u v ≤ b ∧ b ≤ max u v
        rw [min_eq_left uv',max_eq_right uv']
        exact ⟨order.2.le,uv.le⟩
      have outA : a ∈ outer := by
        refine Or.inl ⟨ha.1,?_⟩
        change a ≤ min u v
        rw [min_eq_left uv']
        exact order.1.le
      exact ⟨⟨γ b,last,⟨b,midB,rfl⟩⟩,⟨γ a,first,⟨a,outA,rfl⟩⟩⟩
  obtain ⟨z,hz,inA,inB⟩ := isPreconnected_closed_iff.mp conn A B closedA closedB cover touches.1 touches.2
  obtain ⟨s,hs,rfl⟩ := inA
  obtain ⟨t,ht,equal⟩ := inB
  have hs' : s ∈ Set.Ico 0 1 := ⟨l0.trans hs.1,hs.2.trans_lt r1⟩
  have isMarked : s = l ∨ s = r := by
    rcases (outerSub ht).2.lt_or_eq with under | lastTime
    · have same := inj ⟨(outerSub ht).1,under⟩ hs' equal
      subst t
      rcases ht with left | right
      · exact Or.inl (le_antisymm left.2 hs.1)
      · exact Or.inr (le_antisymm hs.2 right.1)
    · have zero : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl,zero_lt_one⟩
      have eqZero : γ 0 = γ s := ends.trans (lastTime ▸ equal)
      have timeZero := inj zero hs' eqZero
      exact Or.inl (le_antisymm (timeZero ▸ l0) hs.1)
  rcases le_total u v with uv | vu
  · rcases isMarked with atL | atR
    · exact Or.inl ((atL.trans (min_eq_left uv)) ▸ hz)
    · exact Or.inr ((atR.trans (max_eq_right uv)) ▸ hz)
  · rcases isMarked with atL | atR
    · exact Or.inr ((atL.trans (min_eq_right vu)) ▸ hz)
    · exact Or.inl ((atR.trans (max_eq_left vu)) ▸ hz)
private theorem horizontal_only_nodes {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {p z : Site} (h : node f g z ∈ Set.uIcc (node f g p) (node f g (east p))) :
    z = p ∨ z = east p := by
  rw [horizontal_edge_eq hf] at h
  have y : z.2 = p.2 := hg.injective (Set.mem_singleton_iff.mp h.2)
  have lo : p.1 ≤ z.1 := hf.le_iff_le.mp h.1.1
  have hi : z.1 ≤ p.1+1 := hf.le_iff_le.mp h.1.2
  by_cases x : z.1 = p.1
  · exact Or.inl (Prod.ext x y)
  · exact Or.inr (Prod.ext (show z.1 = p.1+1 by omega) y)
private theorem vertical_only_nodes {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {p z : Site} (h : node f g z ∈ Set.uIcc (node f g p) (node f g (north p))) :
    z = p ∨ z = north p := by
  rw [vertical_edge_eq hg] at h
  have x : z.1 = p.1 := hf.injective (Set.mem_singleton_iff.mp h.1)
  have lo : p.2 ≤ z.2 := hg.le_iff_le.mp h.2.1
  have hi : z.2 ≤ p.2+1 := hg.le_iff_le.mp h.2.2
  by_cases y : z.2 = p.2
  · exact Or.inl (Prod.ext x y)
  · exact Or.inr (Prod.ext x (show z.2 = p.2+1 by omega))
theorem edge_only_nodes {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {W : Finset Site} {x y z : Site} (e : edge W x y)
    (h : node f g z ∈ Set.uIcc (node f g x) (node f g y)) : z = x ∨ z = y := by
  rcases e with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact horizontal_only_nodes hf hg h
  · rw [Set.uIcc_comm] at h
    exact (horizontal_only_nodes hf hg h).symm
  · exact vertical_only_nodes hf hg h
  · rw [Set.uIcc_comm] at h
    exact (vertical_only_nodes hf hg h).symm
theorem edge_preconnected {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {W : Finset Site} {x y : Site} (e : edge W x y) :
    IsPreconnected (Set.uIcc (node f g x) (node f g y)) := by
  rcases e with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
  · rw [horizontal_edge_eq hf]
    exact isPreconnected_Icc.prod isPreconnected_singleton
  · rw [Set.uIcc_comm, horizontal_edge_eq hf]
    exact isPreconnected_Icc.prod isPreconnected_singleton
  · rw [vertical_edge_eq hg]
    exact isPreconnected_singleton.prod isPreconnected_Icc
  · rw [Set.uIcc_comm, vertical_edge_eq hg]
    exact isPreconnected_singleton.prod isPreconnected_Icc
theorem edge_time_gap {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) {γ : ℝ → Point}
    (cont : ContinuousOn γ (Set.Icc 0 1)) (ends : γ 0 = γ 1)
    (inj : Set.InjOn γ (Set.Ico 0 1)) (image : γ '' Set.Icc 0 1 = frontier (mosaic f g W))
    (τ : Site → ℝ)
    (located : ∀ x, (∃ y, edge W x y) → τ x ∈ Set.Ico 0 1 ∧ γ (τ x) = node f g x)
    {x y : Site} (hxy : edge W x y) (lt : τ x < τ y) :
    gap (times W τ) (τ x) (τ y) := by
  classical
  by_cases inner : ∃ u, times W τ u ∧ (τ x < u ∧ u < τ y)
  · right
    intro v hv outside
    obtain ⟨u,hu,order⟩ := inner
    obtain ⟨p,hp,rfl⟩ := hu
    obtain ⟨q,hq,rfl⟩ := hv
    have atX := located x ⟨y,hxy⟩
    have atY := located y ⟨x,edge_swap W x y hxy⟩
    have atP := located p hp
    have atQ := located q hq
    have start : γ (τ x) ∈ Set.uIcc (node f g x) (node f g y) := by
      rw [atX.2]
      exact Set.left_mem_uIcc
    have stop : γ (τ y) ∈ Set.uIcc (node f g x) (node f g y) := by
      rw [atY.2]
      exact Set.right_mem_uIcc
    rcases arc_separation cont ends inj image atX.1 atY.1 atP.1 atQ.1 order outside
        (edge_preconnected hf hg hxy) (edge_frontier hf hg hxy) start stop with inP | inQ
    · rw [atP.2] at inP
      rcases edge_only_nodes hf hg hxy inP with rfl | rfl
      · exact (lt_irrefl _ order.1).elim
      · exact (lt_irrefl _ order.2).elim
    · rw [atQ.2] at inQ
      rcases edge_only_nodes hf hg hxy inQ with rfl | rfl <;> rcases outside with before | after
      · exact lt_irrefl _ before
      · exact (not_lt_of_gt lt) after
      · exact (not_lt_of_gt lt) before
      · exact lt_irrefl _ after
  · exact Or.inl (fun u hu order => inner ⟨u,hu,order⟩)
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open Lax610153.GridIndex Lax610153.BoundaryTime Lax610153.PlaneNet
open scoped Classical
private theorem boundary_from_link {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) {x y : Site} (adj : neighbor x y) {z : Point}
    (on : z ∈ Set.uIcc (node f g x) (node f g y))
    (rim : z ∈ frontier (mosaic f g W)) : z ∈ lines f g (edge W) := by
  have byNode (p : Site) (hp : node f g p ∈ frontier (mosaic f g W)) :
      node f g p ∈ lines f g (edge W) := by
    obtain ⟨q,e⟩ := (node_on_frontier hf hg W p).mp hp
    exact ⟨p,q,e,Set.left_mem_uIcc⟩
  by_cases endpoint : z ∈ ({node f g x,node f g y} : Set Point)
  · rcases Set.mem_insert_iff.mp endpoint with eq | eq
    · subst z
      exact byNode x rim
    · obtain rfl := Set.mem_singleton_iff.mp eq
      exact byNode y rim
  exact ⟨x,y,open_frontier_edge hf hg W adj ⟨on,endpoint⟩ rim,on⟩
theorem boundary_lines {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) : lines f g (edge W) = frontier (mosaic f g W) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p,q,e,hz⟩
    exact edge_frontier hf hg e hz
  intro z rim
  have closed := region_isClosed (mosaic_region hf hg W)
  have hit : z ∈ mosaic f g W := closed.closure_eq ▸ rim.1
  obtain ⟨p,hp,inCell⟩ := Set.mem_iUnion₂.mp hit
  have sub : boxSet (square f g p) ⊆ mosaic f g W :=
    fun _ h => Set.mem_iUnion₂.mpr ⟨p,hp,h⟩
  have cellRim : z ∈ frontier (boxSet (square f g p)) :=
    ⟨subset_closure inCell,fun inside => rim.2 (interior_mono sub inside)⟩
  have hx : f p.1 ≤ f (p.1+1) := hf.monotone (by omega)
  have hy : g p.2 ≤ g (p.2+1) := hg.monotone (by omega)
  change z ∈ frontier (Set.Icc (f p.1) (f (p.1+1)) ×ˢ Set.Icc (g p.2) (g (p.2+1))) at cellRim
  rw [frontier_prod_eq,isClosed_Icc.closure_eq,isClosed_Icc.closure_eq,
    frontier_Icc hx,frontier_Icc hy] at cellRim
  rcases cellRim with ⟨zx,zy⟩ | ⟨zx,zy⟩
  · rcases Set.mem_insert_iff.mp zy with lower | upper
    · apply boundary_from_link hf hg W (Or.inl rfl : neighbor p (east p)) _ rim
      rw [horizontal_edge_eq hf]
      exact ⟨zx,Set.mem_singleton_iff.mpr lower⟩
    · apply boundary_from_link hf hg W (Or.inl rfl : neighbor (north p) (east (north p))) _ rim
      rw [horizontal_edge_eq hf]
      exact ⟨zx,upper⟩
  · rcases Set.mem_insert_iff.mp zx with lower | upper
    · apply boundary_from_link hf hg W (Or.inr (Or.inl rfl) : neighbor p (north p)) _ rim
      rw [vertical_edge_eq hg]
      exact ⟨Set.mem_singleton_iff.mpr lower,zy⟩
    · apply boundary_from_link hf hg W (Or.inr (Or.inl rfl) : neighbor (east p) (north (east p))) _ rim
      rw [vertical_edge_eq hg]
      exact ⟨upper,zy⟩
private def nextTime (U : ℝ → Prop) (a b : ℝ) :=
  (a < b ∧ ∀ v, U v → ¬ (a < v ∧ v < b)) ∨
    (b < a ∧ ∀ v, U v → ¬ (v < b ∨ a < v))
private theorem next_unique {U : ℝ → Prop} {a b c : ℝ} (hb : U b) (hc : U c)
    (ab : nextTime U a b) (ac : nextTime U a c) : b = c := by
  rcases ab with ⟨ab,skipB⟩ | ⟨ba,skipB⟩ <;> rcases ac with ⟨ac,skipC⟩ | ⟨ca,skipC⟩
  · rcases lt_trichotomy b c with lt | rfl | gt
    · exact (skipC b hb ⟨ab,lt⟩).elim
    · rfl
    · exact (skipB c hc ⟨ac,gt⟩).elim
  · exact (skipC b hb (Or.inr ab)).elim
  · exact (skipB c hc (Or.inr ac)).elim
  · rcases lt_trichotomy b c with lt | rfl | gt
    · exact (skipC b hb (Or.inl lt)).elim
    · rfl
    · exact (skipB c hc (Or.inl gt)).elim
private theorem reflect_next {U : ℝ → Prop} {a b : ℝ} (h : nextTime U a b) :
    nextTime (fun t => U (-t)) (-b) (-a) := by
  rcases h with ⟨lt,skip⟩ | ⟨lt,skip⟩
  · refine Or.inl ⟨neg_lt_neg lt,fun v hv h => skip (-v) hv ⟨?_,?_⟩⟩
    · linarith [h.2]
    · linarith [h.1]
  · refine Or.inr ⟨neg_lt_neg lt,fun v hv h => skip (-v) hv ?_⟩
    rcases h with less | more
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
private theorem prev_unique {U : ℝ → Prop} {a b c : ℝ} (hb : U b) (hc : U c)
    (ba : nextTime U b a) (ca : nextTime U c a) : b = c := by
  have eq := next_unique (U := fun v => U (-v)) (a := -a) (b := -b) (c := -c)
    (by simpa using hb) (by simpa using hc) (reflect_next ba) (reflect_next ca)
  exact neg_injective eq
private theorem boundary_edge_ne_BoundaryNet {W : Finset Site} {x y : Site} (h : edge W x y) : x ≠ y := by
  rintro rfl
  simp [edge,east,north,Prod.ext_iff] at h
theorem disk_two {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (disk : IsDisk (mosaic f g W)) :
    ∀ p ∈ support (edge W), twoAt (edge W) p := by
  obtain ⟨_,γ,cont,ends,inj,image⟩ := disk
  have traversal (x : Site) (hx : x ∈ support (edge W)) :
      ∃ t ∈ Set.Ico (0 : ℝ) 1, γ t = node f g x := by
    have hit := (node_on_frontier hf hg W x).mpr hx
    rw [← image] at hit
    obtain ⟨t,ht,eq⟩ := hit
    rcases ht.2.lt_or_eq with before | rfl
    · exact ⟨t,⟨ht.1,before⟩,eq⟩
    · exact ⟨0,⟨le_rfl,zero_lt_one⟩,ends.trans eq⟩
  choose! τ tRange tValue using traversal
  have locate (x : Site) (hx : ∃ y, edge W x y) :
      τ x ∈ Set.Ico 0 1 ∧ γ (τ x) = node f g x := ⟨tRange x hx,tValue x hx⟩
  have clockInj {x y : Site} (hx : x ∈ support (edge W)) (hy : y ∈ support (edge W))
      (eq : τ x = τ y) : x = y := by
    have same := (tValue x hx).symm.trans ((congrArg γ eq).trans (tValue y hy))
    exact Prod.ext (hf.injective (congrArg Prod.fst same)) (hg.injective (congrArg Prod.snd same))
  intro p hp
  let U := times W τ
  have atTime {x : Site} (hx : edge W p x) : U (τ x) := ⟨x,⟨p,edge_swap W p x hx⟩,rfl⟩
  have otherSite {x y : Site} (hx : edge W p x) (hy : edge W p y) (eq : τ x = τ y) : x = y :=
    clockInj ⟨p,edge_swap W p x hx⟩ ⟨p,edge_swap W p y hy⟩ eq
  have around {x : Site} (hx : edge W p x) : nextTime U (τ p) (τ x) ∨ nextTime U (τ x) (τ p) := by
    have ne : τ p ≠ τ x := fun eq => boundary_edge_ne_BoundaryNet hx (clockInj hp ⟨p,edge_swap W p x hx⟩ eq)
    rcases lt_or_gt_of_ne ne with forward | backward
    · rcases edge_time_gap hf hg W cont ends inj image τ locate hx forward with before | after
      · exact Or.inl (Or.inl ⟨forward,before⟩)
      · exact Or.inr (Or.inr ⟨forward,after⟩)
    · rcases edge_time_gap hf hg W cont ends inj image τ locate (edge_swap W p x hx) backward
        with before | after
      · exact Or.inr (Or.inl ⟨backward,before⟩)
      · exact Or.inl (Or.inr ⟨backward,after⟩)
  obtain ⟨u,v,ne,eu,ev⟩ := grid_two W p hp
  have ordered : ∃ a b, a ≠ b ∧ edge W p a ∧ edge W p b ∧
      nextTime U (τ p) (τ a) ∧ nextTime U (τ b) (τ p) := by
    rcases around eu with un | up <;> rcases around ev with vn | vp
    · exact (ne (otherSite eu ev (next_unique (atTime eu) (atTime ev) un vn))).elim
    · exact ⟨u,v,ne,eu,ev,un,vp⟩
    · exact ⟨v,u,ne.symm,ev,eu,vn,up⟩
    · exact (ne (otherSite eu ev (prev_unique (atTime eu) (atTime ev) up vp))).elim
  obtain ⟨a,b,different,ea,eb,an,bp⟩ := ordered
  refine ⟨a,b,different,fun z => ⟨?_,?_⟩⟩
  · intro ez
    rcases around ez with zn | zp
    · exact Or.inl (otherSite ez ea (next_unique (atTime ez) (atTime ea) zn an))
    · exact Or.inr (otherSite ez eb (prev_unique (atTime ez) (atTime eb) zp bp))
  · rintro (rfl | rfl)
    · exact ea
    · exact eb
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical
open Lax610153.GridIndex Lax610153.PlaneNet
variable {H G : Net} {p q v : Site} {W C D : Finset Site}
theorem grid_edge_symm (e : edge W p q) : edge W q p := by unfold edge at *; tauto
theorem grid_edge_unit (e : edge W p q) : neighbor p q := by
  rcases e with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr rfl))
theorem grid_neighbor_iff : neighbor p q ↔
    q = east p ∨ q = west p ∨ q = north p ∨ q = south p := by
  simp only [neighbor,east,west,north,south,Prod.ext_iff]
  omega
theorem grid_no_self (e : neighbor p q) : p ≠ q := by
  intro eq
  subst q
  simp only [neighbor,east,north,Prod.ext_iff] at e
  omega
theorem grid_net (W : Finset Site) : Drawing (edge W) := by
  refine ⟨fun e => grid_edge_symm e,fun e => grid_edge_unit e,?_⟩
  let A := W ∪ (W.image east) ∪ (W.image north)
  let B := A ∪ A.image east ∪ A.image north
  have ho (x : Site) (hx : hor W x) : x ∈ A := by
    by_cases hit : x ∈ W
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hit)
    have mem : south x ∈ W := by
      by_contra no
      exact hx (iff_of_false hit no)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨south x,mem,by simp [south,north]⟩)
  have ve (x : Site) (hx : ver W x) : x ∈ A := by
    by_cases hit : x ∈ W
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hit)
    have mem : west x ∈ W := by
      by_contra no
      exact hx (iff_of_false hit no)
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨west x,mem,by simp [west,east]⟩))
  refine B.finite_toSet.subset ?_
  rintro x ⟨y,⟨hh,rfl⟩ | ⟨hh,rfl⟩ | ⟨vv,rfl⟩ | ⟨vv,rfl⟩⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (ho x hh))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (ho y hh)))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (ve x vv))
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (ve y vv))
@[simp] theorem rim_east (W : Finset Site) (p : Site) :
    edge W p (east p) ↔ ¬(p ∈ W ↔ south p ∈ W) := by
  obtain ⟨x,y⟩ := p
  simp [edge,hor,ver,east,north,south]
  try omega
@[simp] theorem rim_north (W : Finset Site) (p : Site) :
    edge W p (north p) ↔ ¬(p ∈ W ↔ west p ∈ W) := by
  obtain ⟨x,y⟩ := p
  simp [edge,hor,ver,east,north,west]
  try omega
@[simp] theorem rim_west (W : Finset Site) (p : Site) :
    edge W p (west p) ↔ ¬(west p ∈ W ↔ south (west p) ∈ W) := by
  rw [show edge W p (west p) ↔ edge W (west p) p from ⟨grid_edge_symm,grid_edge_symm⟩]
  simpa only [show east (west p) = p by simp [east,west]] using rim_east W (west p)
@[simp] theorem rim_south (W : Finset Site) (p : Site) :
    edge W p (south p) ↔ ¬(south p ∈ W ↔ south (west p) ∈ W) := by
  rw [show edge W p (south p) ↔ edge W (south p) p from ⟨grid_edge_symm,grid_edge_symm⟩]
  simpa only [show north (south p) = p by simp [north,south], show west (south p) = south (west p) by rfl] using rim_north W (south p)
theorem rim_even (W : Finset Site) (p : Site) : evenAt (edge W) p := by
  simp only [evenAt,rim_east,rim_north,rim_west,rim_south]
  tauto
theorem chamber_boundary (face : chamber H C) (net : Drawing H) :
    ∀ p q, edge C p q → H p q := by
  have horEdge (x : Site) (e : hor C x) : H x (east x) := by
    have xy : north (south x) = x := by simp [north,south]
    by_contra no
    have step : ¬cross H (south x) x := by
      obtain ⟨u,v⟩ := x
      simp [cross,north,east,south] at no ⊢
      grind
    have back : ¬cross H x (south x) := by unfold cross at *; tauto
    exact e ⟨fun hx => face.2.2 x hx _ ⟨Or.inr (Or.inr (Or.inr xy)),back⟩,
      fun hy => face.2.2 _ hy _ ⟨Or.inr (Or.inl xy),step⟩⟩
  have verEdge (x : Site) (e : ver C x) : H x (north x) := by
    have xy : east (west x) = x := by simp [east,west]
    by_contra no
    have step : ¬cross H (west x) x := by
      obtain ⟨u,v⟩ := x
      simp [cross,north,east,west] at no ⊢
      grind
    have back : ¬cross H x (west x) := by unfold cross at *; tauto
    exact e ⟨fun hx => face.2.2 x hx _ ⟨Or.inr (Or.inr (Or.inl xy)),back⟩,
      fun hy => face.2.2 _ hy _ ⟨Or.inl xy,step⟩⟩
  intro x y e
  rcases e with ⟨hh,rfl⟩ | ⟨hh,rfl⟩ | ⟨vv,rfl⟩ | ⟨vv,rfl⟩
  · exact horEdge _ hh
  · exact net.sym (horEdge _ hh)
  · exact verEdge _ vv
  · exact net.sym (verEdge _ vv)
theorem shade_constant (face : chamber H C)
    (sub : ∀ x y, edge W x y → H x y)
    (hp : p ∈ C) (hq : q ∈ C) : p ∈ W ↔ q ∈ W := by
  have path := face.2.1 p hp q hq
  clear hp hq
  induction path with
  | refl => rfl
  | @tail x y _ step ih =>
    apply ih.trans
    obtain ⟨move,no⟩ := step
    by_contra diff
    apply no
    rcases move with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl,sub _ _ ((rim_north _ _).mpr (by simpa [west,east,iff_comm] using diff))⟩
    · exact Or.inr (Or.inl ⟨rfl,sub _ _ ((rim_east _ _).mpr (by simpa [south,north,iff_comm] using diff))⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,sub _ _ ((rim_north _ _).mpr (by simpa [west,east] using diff))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,sub _ _ ((rim_east _ _).mpr (by simpa [south,north] using diff))⟩))
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open Lax610153.GridIndex Lax610153.PlaneNet
open scoped Classical
private theorem axis_core_no_node {f : ℤ → ℝ} (hf : StrictMono f) {i j : ℤ} {u : ℝ}
    (h : u ∈ Set.Ioo (f i) (f (i+1))) : u ≠ f j := by
  rintro rfl
  have lo := hf.lt_iff_lt.mp h.1
  have hi := hf.lt_iff_lt.mp h.2
  omega
private def openCore (f g : ℤ → ℝ) (x y : Site) : Prop :=
  ∃ S : Region, S.Nonempty ∧ IsPreconnected S ∧
    closure S = Set.uIcc (node f g x) (node f g y) ∧
    ∀ z ∈ S, ∀ v : Site, z ≠ node f g v
private theorem core_swap {f g : ℤ → ℝ} {x y : Site} (h : openCore f g x y) :
    openCore f g y x := by
  obtain ⟨S,ne,c,eq,out⟩ := h
  exact ⟨S,ne,c,eq.trans (Set.uIcc_comm _ _),out⟩
private theorem edge_core {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {W : Finset Site} {x y : Site} (e : edge W x y) : openCore f g x y := by
  have eastCore (p : Site) : openCore f g p (east p) := by
    have lt : f p.1 < f (p.1+1) := hf (by omega)
    refine ⟨Set.Ioo (f p.1) (f (p.1+1)) ×ˢ {g p.2},
      (Set.nonempty_Ioo.mpr lt).prod (Set.singleton_nonempty _),
      isPreconnected_Ioo.prod isPreconnected_singleton,?_ ,?_⟩
    · rw [horizontal_edge_eq hf,closure_prod_eq,closure_Ioo lt.ne,isClosed_singleton.closure_eq]
    · intro z hz v eq
      exact axis_core_no_node hf hz.1 (congrArg Prod.fst eq)
  have northCore (p : Site) : openCore f g p (north p) := by
    have lt : g p.2 < g (p.2+1) := hg (by omega)
    refine ⟨({f p.1} : Set ℝ) ×ˢ Set.Ioo (g p.2) (g (p.2+1)),
      (Set.singleton_nonempty _).prod (Set.nonempty_Ioo.mpr lt),
      isPreconnected_singleton.prod isPreconnected_Ioo,?_ ,?_⟩
    · rw [vertical_edge_eq hg,closure_prod_eq,closure_Ioo lt.ne,isClosed_singleton.closure_eq]
    · intro z hz v eq
      exact axis_core_no_node hg hz.2 (congrArg Prod.snd eq)
  rcases e with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact eastCore x
  · exact core_swap (eastCore y)
  · exact northCore x
  · exact core_swap (northCore y)
private theorem edge_side {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {W : Finset Site} {p q x y : Site} {A B : Region} (cl : IsClosed A) (cr : IsClosed B)
    (cover : A ∪ B = frontier (mosaic f g W))
    (joint : A ∩ B = {node f g p,node f g q}) (e : edge W x y) :
    let I := Set.uIcc (node f g x) (node f g y)
    (I ⊆ A ∨ I ⊆ B) ∧ ¬ (I ⊆ A ∧ I ⊆ B) := by
  obtain ⟨S,ne,conn,eq,out⟩ := edge_core hf hg e
  let I := Set.uIcc (node f g x) (node f g y)
  have sub : S ⊆ I := by
    dsimp [I]
    rw [← eq]
    exact subset_closure
  have into : S ⊆ A ∪ B := fun _ hz => cover.symm ▸ edge_frontier hf hg e (sub hz)
  have only (z : Point) (hz : z ∈ S) (ha : z ∈ A) (hb : z ∈ B) : False := by
    have ends : z ∈ ({node f g p,node f g q} : Set Point) := joint ▸ ⟨ha,hb⟩
    rcases Set.mem_insert_iff.mp ends with he | he
    · exact out z hz p he
    · exact out z hz q (Set.mem_singleton_iff.mp he)
  refine ⟨?_,?_⟩
  · by_cases sa : S ⊆ A
    · exact Or.inl (eq ▸ closure_minimal sa cl)
    · by_cases sb : S ⊆ B
      · exact Or.inr (eq ▸ closure_minimal sb cr)
      · obtain ⟨u,hu,outA⟩ := Set.not_subset.mp sa
        obtain ⟨v,hv,outB⟩ := Set.not_subset.mp sb
        obtain ⟨z,hz,ha,hb⟩ := isPreconnected_closed_iff.mp conn A B cl cr into
          ⟨v,hv,(into hv).resolve_right outB⟩ ⟨u,hu,(into hu).resolve_left outA⟩
        exact (only z hz ha hb).elim
  · rintro ⟨la,lb⟩
    obtain ⟨z,hz⟩ := ne
    exact only z hz (la (sub hz)) (lb (sub hz))
private theorem subdrawing (f g : ℤ → ℝ) (W : Finset Site) (A : Region) :
    Drawing (fun x y => edge W x y ∧ Set.uIcc (node f g x) (node f g y) ⊆ A) := by
  refine ⟨fun e => ⟨grid_edge_symm e.1,by rw [Set.uIcc_comm]; exact e.2⟩,
    fun e => grid_edge_unit e.1,?_⟩
  exact (grid_net W).fin.subset fun x ⟨y,e,_⟩ => ⟨y,e⟩
private theorem drawing_lines_closed {f g : ℤ → ℝ} {H : Net} (h : Drawing H) :
    IsClosed (lines f g H) := by
  let E : Set (Site × Site) := {e | H e.1 e.2}
  have finite : E.Finite := (h.fin.prod h.fin).subset fun e he =>
    ⟨⟨e.2,he⟩,⟨e.1,h.sym he⟩⟩
  have eq : lines f g H = ⋃ e ∈ E, Set.uIcc (node f g e.1) (node f g e.2) := by
    ext z
    constructor
    · rintro ⟨p,q,e,hz⟩
      exact Set.mem_iUnion₂.mpr ⟨(p,q),e,hz⟩
    · intro hz
      obtain ⟨⟨p,q⟩,e,near⟩ := Set.mem_iUnion₂.mp hz
      exact ⟨p,q,e,near⟩
  rw [eq]
  exact finite.isClosed_biUnion fun _ _ => by
    rw [Set.uIcc_prod_eq]
    exact isClosed_Icc.prod isClosed_Icc
private theorem side_has_edge {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {W : Finset Site} {H : Net} (draw : Drawing H) (under : ∀ x y, H x y → edge W x y)
    {C : Region} {p q : Site} (conn : IsPreconnected C)
    (cover : C ⊆ lines f g H ∪ ({node f g p,node f g q} : Set Point))
    (hp : node f g p ∈ C) (hq : node f g q ∈ C) (ne : p ≠ q) :
    ∃ y, H p y := by
  have diff : node f g p ≠ node f g q := fun eq =>
    ne (Prod.ext (hf.injective (congrArg Prod.fst eq)) (hg.injective (congrArg Prod.snd eq)))
  let L := lines f g H ∪ ({node f g q} : Set Point)
  have split : C ⊆ {node f g p} ∪ L := by
    intro z hz
    rcases cover hz with cut | endp
    · exact Or.inr (Or.inl cut)
    · rcases Set.mem_insert_iff.mp endp with left | right
      · exact Or.inl (Set.mem_singleton_iff.mpr left)
      · exact Or.inr (Or.inr right)
  have closed : IsClosed L := (drawing_lines_closed draw).union isClosed_singleton
  obtain ⟨z,_,eq,whereAt⟩ := isPreconnected_closed_iff.mp conn {node f g p} L
    isClosed_singleton closed split ⟨_,hp,rfl⟩ ⟨_,hq,Or.inr rfl⟩
  obtain rfl := Set.mem_singleton_iff.mp eq
  have pLine : node f g p ∈ lines f g H :=
    whereAt.resolve_right fun eq => diff (Set.mem_singleton_iff.mp eq)
  obtain ⟨a,b,ab,on⟩ := pLine
  rcases edge_only_nodes hf hg (under a b ab) on with rfl | rfl
  · exact ⟨b,ab⟩
  · exact ⟨a,draw.sym ab⟩
private theorem one_odd {H : Net} {p x : Site} (draw : Drawing H)
    (only : ∀ y, H p y ↔ y = x) : ¬ evenAt H p := by
  have adj := draw.unit ((only x).mpr rfl)
  rcases grid_neighbor_iff.mp adj with rfl | rfl | rfl | rfl <;>
    simp [evenAt,only,east,west,north,south,Prod.ext_iff] <;> omega
theorem boundary_side {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {W : Finset Site} {p q : Site} {A B : Region} (disk : IsDisk (mosaic f g W))
    (ne : p ≠ q) (cl : IsClosed A) (cr : IsClosed B)
    (union : A ∪ B = frontier (mosaic f g W))
    (joint : A ∩ B = {node f g p,node f g q}) (ac : IsPreconnected A) (bc : IsPreconnected B) :
    ∃ H : Net, Drawing H ∧ (∀ x y, H x y → edge W x y) ∧
      (∀ x y, H x y → Set.uIcc (node f g x) (node f g y) ⊆ A) ∧
      (∀ x y, edge W x y → ¬H x y → Set.uIcc (node f g x) (node f g y) ⊆ B) ∧
      (∀ v, evenAt H v ↔ v ≠ p ∧ v ≠ q) := by
  let H : Net := fun x y => edge W x y ∧ Set.uIcc (node f g x) (node f g y) ⊆ A
  let J : Net := fun x y => edge W x y ∧ Set.uIcc (node f g x) (node f g y) ⊆ B
  have dH : Drawing H := subdrawing f g W A
  have dJ : Drawing J := subdrawing f g W B
  have assign {x y : Site} (e : edge W x y) := edge_side hf hg cl cr union joint e
  have view (z : Point) (hz : z ∈ A ∪ B) : z ∈ lines f g (edge W) :=
    (boundary_lines hf hg W).symm ▸ union ▸ hz
  have coverA : A ⊆ lines f g H ∪ ({node f g p,node f g q} : Set Point) := by
    intro z hz
    obtain ⟨x,y,e,on⟩ := view z (Or.inl hz)
    rcases (assign e).1 with left | right
    · exact Or.inl ⟨x,y,⟨e,left⟩,on⟩
    · exact Or.inr (joint ▸ ⟨hz,right on⟩)
  have coverB : B ⊆ lines f g J ∪ ({node f g p,node f g q} : Set Point) := by
    intro z hz
    obtain ⟨x,y,e,on⟩ := view z (Or.inr hz)
    rcases (assign e).1 with left | right
    · exact Or.inr (joint ▸ ⟨left on,hz⟩)
    · exact Or.inl ⟨x,y,⟨e,right⟩,on⟩
  have onP : node f g p ∈ A ∩ B := joint.symm ▸ Set.mem_insert _ _
  have onQ : node f g q ∈ A ∩ B := joint.symm ▸ Set.mem_insert_of_mem _ rfl
  have endpointOdd {v w : Site} (diff : v ≠ w)
      (pair : ({node f g p,node f g q} : Set Point) = {node f g v,node f g w})
      (hv : node f g v ∈ A ∩ B) (hw : node f g w ∈ A ∩ B) : ¬ evenAt H v := by
    obtain ⟨a,ha⟩ := side_has_edge hf hg dH (fun _ _ e => e.1) ac
      (pair ▸ coverA) hv.1 hw.1 diff
    obtain ⟨b,hb⟩ := side_has_edge hf hg dJ (fun _ _ e => e.1) bc
      (pair ▸ coverB) hv.2 hw.2 diff
    have neAB : a ≠ b := fun e => (assign ha.1).2 ⟨ha.2,e.symm ▸ hb.2⟩
    obtain ⟨c,d,_,all⟩ := disk_two hf hg W disk v ⟨a,ha.1⟩
    have only (y : Site) (mem : edge W v y) : y = a ∨ y = b := by
      have bc := (all b).mp hb.1
      rcases (all a).mp ha.1 with rfl | rfl
      · have same := bc.resolve_left neAB.symm
        simpa only [← same] using (all y).mp mem
      · have same := bc.resolve_right neAB.symm
        simpa only [← same,or_comm] using (all y).mp mem
    apply one_odd dH
    intro y
    constructor
    · intro ey
      rcases only y ey.1 with eq | eq
      · exact eq
      · exact ((assign hb.1).2 ⟨eq ▸ ey.2,hb.2⟩).elim
    · rintro rfl
      exact ha
  refine ⟨H,dH,fun _ _ h => h.1,fun _ _ h => h.2,?_,?_⟩
  · intro x y e out
    exact (assign e).1.resolve_left (fun on => out ⟨e,on⟩)
  · intro v
    constructor
    · intro even
      exact ⟨fun e => endpointOdd ne rfl onP onQ (e ▸ even),
        fun e => endpointOdd ne.symm (Set.pair_comm _ _) onQ onP (e ▸ even)⟩
    · rintro ⟨vp,vq⟩
      have nodeNe {x y : Site} (diff : x ≠ y) : node f g x ≠ node f g y := fun eq =>
        diff (Prod.ext (hf.injective (congrArg Prod.fst eq)) (hg.injective (congrArg Prod.snd eq)))
      have outside : node f g v ∉ A ∩ B := by
        rw [joint]
        simp [nodeNe vp,nodeNe vq]
      by_cases inA : node f g v ∈ A
      · have full (y : Site) : H v y ↔ edge W v y := by
          refine ⟨fun h => h.1,fun e => ?_⟩
          rcases (assign e).1 with la | lb
          · exact ⟨e,la⟩
          · exact (outside ⟨inA,lb Set.left_mem_uIcc⟩).elim
        simpa only [evenAt,full] using rim_even W v
      · have none (y : Site) : ¬ H v y := fun e => inA (e.2 Set.left_mem_uIcc)
        simp [evenAt,none]
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.CellGrid Lax610153.GridIndex Lax610153.PlaneNet
open scoped Classical
private theorem difference_requires_rim {T W : Finset Site} {x y : Site}
    (diff : ¬ (x ∈ T \ W ↔ y ∈ T \ W))
    (locate : (¬ (x ∈ T ↔ y ∈ T)) → x ∈ W ∨ y ∈ W) :
    ¬ (x ∈ W ↔ y ∈ W) := by
  intro equal
  apply diff
  simp only [Finset.mem_sdiff]
  by_cases left : x ∈ W
  · simp [left,equal.mp left]
  · have right : y ∉ W := fun h => left (equal.mpr h)
    have same : x ∈ T ↔ y ∈ T := by
      by_contra apart
      exact (locate apart).elim left right
    simpa only [left,right,not_false_eq_true,and_true] using same
theorem outer_edges {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {T W : Finset Site} (inside : lines f g (edge T) ⊆ mosaic f g W) :
    ∀ p q, edge (T \ W) p q → edge W p q := by
  have horizontal (p : Site) (e : hor (T \ W) p) : edge W p (east p) := by
    apply (rim_east W p).mpr
    apply difference_requires_rim e
    intro diff
    have eT := (rim_east T p).mpr diff
    obtain ⟨x,hx,hy⟩ := exists_between (hf (show p.1 < p.1+1 by omega))
    have on : (x,g p.2) ∈ Set.uIcc (node f g p) (node f g (east p)) := by
      rw [horizontal_edge_eq hf]
      exact ⟨⟨hx.le,hy.le⟩,rfl⟩
    exact (horizontal_edge_status hf hg W p ⟨hx,hy⟩).1.mp (inside ⟨p,east p,eT,on⟩)
  have vertical (p : Site) (e : ver (T \ W) p) : edge W p (north p) := by
    apply (rim_north W p).mpr
    apply difference_requires_rim e
    intro diff
    have eT := (rim_north T p).mpr diff
    obtain ⟨y,hx,hy⟩ := exists_between (hg (show p.2 < p.2+1 by omega))
    have on : (f p.1,y) ∈ Set.uIcc (node f g p) (node f g (north p)) := by
      rw [vertical_edge_eq hg]
      exact ⟨rfl,hx.le,hy.le⟩
    exact (vertical_edge_status hf hg W p ⟨hx,hy⟩).1.mp (inside ⟨p,north p,eT,on⟩)
  intro p q e
  rcases e with ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩
  · exact horizontal p h
  · exact grid_edge_symm (horizontal q h)
  · exact vertical p h
  · exact grid_edge_symm (vertical q h)
private theorem shared_occupancy {T W C : Finset Site} {a : Prop}
    (tw : T ⊆ W) (cw : C ⊆ W) (const : ∀ x ∈ C, x ∈ T ↔ a) {x y : Site}
    (c : ¬ (x ∈ C ↔ y ∈ C)) (w : ¬ (x ∈ W ↔ y ∈ W)) :
    ¬ (x ∈ T ↔ y ∈ T) ↔ a := by
  by_cases inX : x ∈ C
  · have vacant : y ∉ W := fun hy => w (iff_of_true (cw inX) hy)
    have absent : y ∉ T := fun hy => vacant (tw hy)
    simpa [absent] using const x inX
  · have inY : y ∈ C := by
      by_contra absent
      exact c (iff_of_false inX absent)
    have vacant : x ∉ W := fun hx => w (iff_of_true hx (cw inY))
    have absent : x ∉ T := fun hx => vacant (tw hx)
    simpa [absent] using const y inY
theorem rim_shared {T W C : Finset Site} {a : Prop}
    (tw : T ⊆ W) (cw : C ⊆ W) (const : ∀ x ∈ C, x ∈ T ↔ a)
    {p q : Site} (c : edge C p q) (w : edge W p q) : edge T p q ↔ a := by
  have horizontal (p : Site) (c : hor C p) (w : edge W p (east p)) : edge T p (east p) ↔ a :=
    (rim_east T p).trans (shared_occupancy tw cw const c ((rim_east W p).mp w))
  have vertical (p : Site) (c : ver C p) (w : edge W p (north p)) : edge T p (north p) ↔ a :=
    (rim_north T p).trans (shared_occupancy tw cw const c ((rim_north W p).mp w))
  have symm {x y : Site} : edge T x y ↔ edge T y x := ⟨grid_edge_symm,grid_edge_symm⟩
  rcases c with ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩
  · exact horizontal p e w
  · exact symm.trans (horizontal q e (grid_edge_symm w))
  · exact vertical p e w
  · exact symm.trans (vertical q e (grid_edge_symm w))
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.CellGrid Lax610153.GridIndex Lax610153.PlaneNet
private theorem rim_nonempty_OuterFill {A : Finset Site} (nonempty : A.Nonempty) :
    (support (edge A)).Nonempty := by
  obtain ⟨p, hp, lowest⟩ := Finset.exists_min_image A Prod.snd nonempty
  have below : south p ∉ A := by
    intro hit
    have bound : p.2 ≤ p.2 - 1 := lowest (south p) hit
    omega
  exact ⟨p, east p, (rim_east A p).mpr fun iffMem => below (iffMem.mp hp)⟩
private theorem compare_toggles {a b c d : Prop}
    (below : b ↔ d) (changes : (a ↔ b) ↔ (c ↔ d)) : a ↔ c := by
  tauto
private theorem cells_of_boundary {A B : Finset Site} (same : edge A = edge B) : A = B := by
  classical
  let bad := (A ∪ B).filter fun p => ¬ (p ∈ A ↔ p ∈ B)
  have bad_iff (p : Site) : p ∈ bad ↔ ¬ (p ∈ A ↔ p ∈ B) := by
    simp only [bad, Finset.mem_filter, Finset.mem_union]
    tauto
  ext p
  by_contra differs
  obtain ⟨q, hq, lowest⟩ := Finset.exists_min_image bad Prod.snd ⟨p, (bad_iff p).mpr differs⟩
  have below : south q ∈ A ↔ south q ∈ B := by
    by_contra other
    have bound : q.2 ≤ q.2 - 1 := lowest (south q) ((bad_iff _).mpr other)
    omega
  have sameChange : (¬ (q ∈ A ↔ south q ∈ A)) ↔ ¬ (q ∈ B ↔ south q ∈ B) := by
    rw [← rim_east A q, ← rim_east B q, same]
  have sameParity : (q ∈ A ↔ south q ∈ A) ↔ (q ∈ B ↔ south q ∈ B) := by
    simpa only [Classical.not_not] using sameChange.not
  exact (bad_iff q).mp hq (compare_toggles below sameParity)
private theorem pair_covers {u v a b y : Site} (different : u ≠ v)
    (hu : u = a ∨ u = b) (hv : v = a ∨ v = b) (hy : y = a ∨ y = b) :
    y = u ∨ y = v := by
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact (different (hu.trans hv.symm)).elim
  · exact hy.imp (fun eq => eq.trans hu.symm) (fun eq => eq.trans hv.symm)
  · exact hy.elim (fun eq => Or.inr (eq.trans hv.symm)) (fun eq => Or.inl (eq.trans hu.symm))
  · exact (different (hu.trans hv.symm)).elim
private theorem cycle_subboundary {A W : Finset Site} (cy : cycle (edge W))
    (sub : ∀ x y, edge A x y → edge W x y) (nonempty : (support (edge A)).Nonempty) :
    edge A = edge W := by
  have support_sub {x : Site} (hx : x ∈ support (edge A)) : x ∈ support (edge W) := by
    obtain ⟨y, hit⟩ := hx
    exact ⟨y, sub x y hit⟩
  have at_vertex {x : Site} (hx : x ∈ support (edge A)) (y : Site) (hit : edge W x y) :
      edge A x y := by
    obtain ⟨u, v, different, eu, ev⟩ := grid_two A x hx
    obtain ⟨a, b, _, only⟩ := cy.2.2.2 x (support_sub hx)
    rcases pair_covers different ((only u).mp (sub x u eu)) ((only v).mp (sub x v ev))
      ((only y).mp hit) with rfl | rfl
    · exact eu
    · exact ev
  obtain ⟨p, hp⟩ := nonempty
  have support_back {x : Site} (hx : x ∈ support (edge W)) : x ∈ support (edge A) := by
    have path := cy.2.2.1 p (support_sub hp) x hx
    clear hx
    induction path with
    | refl => exact hp
    | @tail t y _ step ih => exact ⟨t, grid_edge_symm (at_vertex ih y step)⟩
  funext x y
  exact propext ⟨sub x y, fun hit => at_vertex (support_back ⟨y, hit⟩) y hit⟩
theorem outer_fill {T W : Finset Site} (cy : cycle (edge W))
    (sub : ∀ x y, edge (T \ W) x y → edge W x y) : T ⊆ W := by
  apply Finset.sdiff_eq_empty_iff_subset.mp
  apply Finset.not_nonempty_iff_eq_empty.mp
  intro remainder
  have boundary := cycle_subboundary cy sub (rim_nonempty_OuterFill remainder)
  have same := cells_of_boundary boundary
  obtain ⟨p, hp⟩ := remainder
  exact (Finset.mem_sdiff.mp hp).2 (same ▸ hp)
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.CellGrid Lax610153.PlaneNet
def toggleNet (A B : Net) : Net := fun x y => ¬ (A x y ↔ B x y)
private theorem toggle_cases {H G : Net} {p q : Site}
    (hit : toggleNet H G p q) : H p q ∨ G p q := by
  change ¬ (H p q ↔ G p q) at hit
  tauto
private theorem toggle_sub {H G K : Net}
    (left : ∀ x y, H x y → K x y) (right : ∀ x y, G x y → K x y) :
    ∀ x y, toggleNet H G x y → K x y :=
  fun x y hit => (toggle_cases hit).elim (left x y) (right x y)
theorem toggle_draw {H G : Net} (a : Drawing H) (b : Drawing G) :
    Drawing (toggleNet H G) := by
  constructor
  · intro p q hit reverse
    have ah : H p q ↔ H q p := ⟨a.sym, a.sym⟩
    have bh : G p q ↔ G q p := ⟨b.sym, b.sym⟩
    exact hit (ah.trans (reverse.trans bh.symm))
  · exact fun hit => (toggle_cases hit).elim a.unit b.unit
  · apply (a.fin.union b.fin).subset
    rintro p ⟨q, hit⟩
    exact (toggle_cases hit).elim (fun hp => Or.inl ⟨q, hp⟩) (fun hp => Or.inr ⟨q, hp⟩)
private theorem shuffle_iff (a b c d : Prop) :
    ((a ↔ b) ↔ (c ↔ d)) ↔ ((a ↔ c) ↔ (b ↔ d)) := by
  tauto
theorem toggle_even (H G : Net) (v : Site) :
    evenAt (toggleNet H G) v ↔ (evenAt H v ↔ evenAt G v) := by
  simp only [evenAt, toggleNet, not_iff_not]
  rw [shuffle_iff (H v (east v)) (G v (east v)) (H v (west v)) (G v (west v)),
    shuffle_iff (H v (north v)) (G v (north v)) (H v (south v)) (G v (south v))]
  exact shuffle_iff _ _ _ _
private def oneEdge (p q : Site) : Net :=
  fun x y => (x = p ∧ y = q) ∨ (x = q ∧ y = p)
private theorem one_edge_sub {H : Net} (h : Drawing H) {p q : Site} (hit : H p q) :
    ∀ x y, oneEdge p q x y → H x y := by
  rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact hit
  · exact h.sym hit
private theorem one_edge_draw {H : Net} (h : Drawing H) {p q : Site} (hit : H p q) :
    Drawing (oneEdge p q) := by
  constructor
  · rintro x y (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact Or.inr ⟨hy, hx⟩
    · exact Or.inl ⟨hy, hx⟩
  · exact fun e => h.unit (one_edge_sub h hit _ _ e)
  · apply h.fin.subset
    rintro x ⟨y, e⟩
    exact ⟨y, one_edge_sub h hit _ _ e⟩
private theorem one_edge_odd_start {p q : Site} (adj : neighbor p q) :
    ¬ evenAt (oneEdge p q) p := by
  have incident (x : Site) : oneEdge p q p x ↔ x = q := by
    simp [oneEdge, grid_no_self adj]
  simp only [evenAt, incident]
  rcases grid_neighbor_iff.mp adj with rfl | rfl | rfl | rfl <;>
    simp [east, west, north, south, Prod.ext_iff] <;> omega
private theorem one_edge_even {p q : Site} (adj : neighbor p q) (x : Site) :
    evenAt (oneEdge p q) x ↔ (x = p ↔ x = q) := by
  by_cases first : x = p
  · subst x
    exact iff_of_false (one_edge_odd_start adj) (by simp [grid_no_self adj])
  by_cases last : x = q
  · subst x
    have flip : oneEdge p q = oneEdge q p := by
      funext z w
      exact propext Or.comm
    have reverse : neighbor q p := by
      unfold neighbor at *
      tauto
    rw [flip]
    exact iff_of_false (one_edge_odd_start reverse) (by simp [first])
  have absent (z : Site) : ¬ oneEdge p q x z := by simp [oneEdge, first, last]
  simp [evenAt, absent, first, last]
private theorem parity_cancel (a b c : Prop) :
    ((a ↔ b) ↔ (b ↔ c)) ↔ (a ↔ c) := by tauto
private theorem parity_close (a b c : Prop) :
    ((a ↔ b) ↔ (c ↔ a)) ↔ (c ↔ b) := by tauto
private theorem walk_parity {H : Net} (net : Drawing H) {v p q : Site}
    (path : Relation.ReflTransGen (fun x y => H x y ∧ x ≠ v ∧ y ≠ v) p q) :
    ∃ G : Net, Drawing G ∧ (∀ x y, G x y → H x y) ∧ (∀ x, ¬ G v x) ∧
      (∀ x, evenAt G x ↔ (x = p ↔ x = q)) := by
  induction path with
  | refl =>
    let G : Net := fun _ _ => False
    have graph : Drawing G := by
      refine ⟨fun h => h, fun h => h.elim, ?_⟩
      simp [support, G]
    exact ⟨G, graph, fun _ _ h => h.elim, fun _ h => h, by simp [G, evenAt]⟩
  | @tail x y _ step ih =>
    obtain ⟨G, graph, sub, noV, parity⟩ := ih
    obtain ⟨hit, xAvoid, yAvoid⟩ := step
    refine ⟨toggleNet G (oneEdge x y), toggle_draw graph (one_edge_draw net hit),
      toggle_sub sub (one_edge_sub net hit), ?_, ?_⟩
    · intro w present
      exact (toggle_cases present).elim (noV w) (by simp [oneEdge, xAvoid.symm, yAvoid.symm])
    · intro w
      rw [toggle_even, parity, one_edge_even (net.unit hit)]
      exact parity_cancel _ _ _
theorem through_pair {H : Net} {v p q : Site} (net : Drawing H) (openNet : robust H)
    (a : H v p) (b : H v q) (ne : p ≠ q) :
    ∃ G : Net, Drawing G ∧ (∀ x y, G x y → H x y) ∧ (∀ x, evenAt G x) ∧
      (∀ x, G v x ↔ x = p ∨ x = q) := by
  have vp := grid_no_self (net.unit a)
  have vq := grid_no_self (net.unit b)
  have path := openNet v p ⟨v, net.sym a⟩ q ⟨v, net.sym b⟩ vp.symm vq.symm
  obtain ⟨G, graph, sub, noV, parity⟩ := walk_parity net path
  refine ⟨toggleNet (toggleNet G (oneEdge v p)) (oneEdge v q),
    toggle_draw (toggle_draw graph (one_edge_draw net a)) (one_edge_draw net b),
    toggle_sub (toggle_sub sub (one_edge_sub net a)) (one_edge_sub net b), ?_, ?_⟩
  · intro x
    rw [toggle_even, toggle_even, parity, one_edge_even (net.unit a), one_edge_even (net.unit b)]
    exact parity_close _ _ _
  · intro x
    have disjoint : ¬ (x = p ∧ x = q) := fun both => ne (both.1.symm.trans both.2)
    simp only [toggleNet, oneEdge, noV, vp, vq, true_and, false_and, or_false,
      false_iff, not_not]
    tauto
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.CellGrid Lax610153.GridIndex Lax610153.PlaneNet
private def hEdge (H : Net) (x y : ℤ) : Prop := H (x,y) (east (x,y))
private def vEdge (H : Net) (x y : ℤ) : Prop := H (x,y) (north (x,y))
private def rowParity (H : Net) (bottom : ℤ) : ℕ → ℤ → Prop
  | 0, _ => False
  | k+1, x => ¬ (rowParity H bottom k x ↔ hEdge H x (bottom + k))
private def shaded (H : Net) (bottom x y : ℤ) : Prop :=
  rowParity H bottom (y+1-bottom).toNat x
private theorem shaded_below (H : Net) {bottom x y : ℤ} (low : y < bottom) :
    ¬ shaded H bottom x y := by
  have zero : (y+1-bottom).toNat = 0 := by omega
  simp [shaded, zero, rowParity]
private theorem shaded_empty_column {H : Net} (bottom x y : ℤ)
    (empty : ∀ t, ¬ hEdge H x t) : ¬ shaded H bottom x y := by
  have rows (k : ℕ) : ¬ rowParity H bottom k x := by
    induction k with
    | zero => simp [rowParity]
    | succ k ih => simp [rowParity, ih, empty]
  exact rows _
private theorem shaded_horizontal {H : Net} {bottom : ℤ}
    (empty : ∀ x y, y < bottom → ¬ hEdge H x y) (x y : ℤ) :
    hEdge H x y ↔ ¬ (shaded H bottom x y ↔ shaded H bottom x (y-1)) := by
  by_cases low : y < bottom
  · have below := shaded_below H (x := x) low
    have previous := shaded_below H (x := x) (show y-1 < bottom by omega)
    simp [empty x y low, below, previous]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, y = bottom + (k : ℤ) :=
      ⟨(y-bottom).toNat, by omega⟩
    have curr : (bottom + (k : ℤ) + 1 - bottom).toNat = k+1 := by omega
    have prev : (bottom + (k : ℤ) - 1 + 1 - bottom).toNat = k := by omega
    simp only [shaded, curr, prev, rowParity]
    tauto
private theorem vertex_parity (a b c d e : Prop)
    (localParity : ((¬ (a ↔ b)) ↔ (¬ (c ↔ d))) ↔ (e ↔ ¬ (b ↔ d))) :
    e ↔ ¬ (a ↔ c) := by
  tauto
private theorem vertical_step {H : Net} (draw : Drawing H) (even : ∀ p, evenAt H p)
    {A : ℤ → ℤ → Prop}
    (horizontal : ∀ x y, hEdge H x y ↔ ¬ (A x y ↔ A x (y-1))) (x y : ℤ)
    (previous : vEdge H x (y-1) ↔ ¬ (A x (y-1) ↔ A (x-1) (y-1))) :
    vEdge H x y ↔ ¬ (A x y ↔ A (x-1) y) := by
  have westEdge : H (x,y) (west (x,y)) ↔ hEdge H (x-1) y := by
    change H (x,y) (x-1,y) ↔ H (x-1,y) (east (x-1,y))
    have endpt : east (x-1,y) = (x,y) := by simp [east]
    rw [endpt]
    exact ⟨draw.sym, draw.sym⟩
  have southEdge : H (x,y) (south (x,y)) ↔ vEdge H x (y-1) := by
    change H (x,y) (x,y-1) ↔ H (x,y-1) (north (x,y-1))
    have endpt : north (x,y-1) = (x,y) := by simp [north]
    rw [endpt]
    exact ⟨draw.sym, draw.sym⟩
  have localParity := even (x,y)
  change (hEdge H x y ↔ H (x,y) (west (x,y))) ↔
    (vEdge H x y ↔ H (x,y) (south (x,y))) at localParity
  rw [westEdge, southEdge, horizontal, horizontal, previous] at localParity
  exact vertex_parity _ _ _ _ _ localParity
private theorem shaded_vertical {H : Net} (draw : Drawing H) (even : ∀ p, evenAt H p)
    {bottom : ℤ} (empty : ∀ x y, y < bottom → ∀ q, ¬ H (x,y) q) (x y : ℤ) :
    vEdge H x y ↔ ¬ (shaded H bottom x y ↔ shaded H bottom (x-1) y) := by
  have horizontal := shaded_horizontal (fun x y low => empty x y low _)
  have below (t : ℤ) (low : t < bottom) :
      vEdge H x t ↔ ¬ (shaded H bottom x t ↔ shaded H bottom (x-1) t) := by
    have noEdge : ¬ vEdge H x t := empty x t low _
    simp [noEdge, shaded_below H (x := x) low, shaded_below H (x := x-1) low]
  refine Int.inductionOn' (motive := fun y =>
    vEdge H x y ↔ ¬ (shaded H bottom x y ↔ shaded H bottom (x-1) y))
    y (bottom-1) (below _ (by omega)) ?_ ?_
  · intro t _ ih
    exact vertical_step draw even horizontal x (t+1) (by simpa using ih)
  · intro t low _
    exact below _ (by omega)
theorem fill_even {H : Net} (draw : Drawing H) (even : ∀ p, evenAt H p) :
    ∃ W : Finset Site, edge W = H := by
  classical
  obtain ⟨left, leftBound⟩ := (draw.fin.image (Prod.fst : Site → ℤ)).bddBelow
  obtain ⟨right, rightBound⟩ := (draw.fin.image (Prod.fst : Site → ℤ)).bddAbove
  obtain ⟨bottom, bottomBound⟩ := (draw.fin.image (Prod.snd : Site → ℤ)).bddBelow
  obtain ⟨top, topBound⟩ := (draw.fin.image (Prod.snd : Site → ℤ)).bddAbove
  have bounds {p q : Site} (hit : H p q) :
      (left ≤ p.1 ∧ p.1 ≤ right) ∧ (bottom ≤ p.2 ∧ p.2 ≤ top) := by
    have inSupport : p ∈ support H := ⟨q, hit⟩
    exact ⟨⟨leftBound (Set.mem_image_of_mem _ inSupport),
        rightBound (Set.mem_image_of_mem _ inSupport)⟩,
      bottomBound (Set.mem_image_of_mem _ inSupport),
      topBound (Set.mem_image_of_mem _ inSupport)⟩
  have emptyBelow (x y : ℤ) (low : y < bottom) (q : Site) (hit : H (x,y) q) : False :=
    (not_le_of_gt low) (bounds hit).2.1
  have horizontal := shaded_horizontal (fun x y low => emptyBelow x y low _)
  have vertical := shaded_vertical draw even emptyBelow
  have noColumn (x y : ℤ) (outside : x < left ∨ right < x) : ¬ shaded H bottom x y := by
    refine shaded_empty_column bottom x y fun t hit => ?_
    have hx := (bounds hit).1
    exact outside.elim (fun low => (not_le_of_gt low) hx.1) (fun high => (not_le_of_gt high) hx.2)
  have noAbove (x y : ℤ) (high : top < y) : ¬ shaded H bottom x y := by
    have same (t : ℤ) : shaded H bottom t y ↔ shaded H bottom (t-1) y := by
      have noEdge : ¬ vEdge H t y := fun hit => (not_le_of_gt high) (bounds hit).2.2
      exact (vertical t y).not_left.mp noEdge
    refine Int.inductionOn' (motive := fun t => ¬ shaded H bottom t y)
      x (left-1) (noColumn _ _ (Or.inl (by omega))) ?_ ?_
    · intro t _ ih
      exact (same (t+1)).not.mpr (by simpa using ih)
    · intro t low _
      exact noColumn _ _ (Or.inl (by omega))
  let W := ((Finset.Icc left right) ×ˢ (Finset.Icc bottom top)).filter
    fun p => shaded H bottom p.1 p.2
  have mem (x y : ℤ) : (x,y) ∈ W ↔ shaded H bottom x y := by
    simp only [W, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    exact ⟨⟨le_of_not_gt (fun hx => noColumn x y (Or.inl hx) h),
      le_of_not_gt (fun hx => noColumn x y (Or.inr hx) h)⟩,
      le_of_not_gt (fun hy => shaded_below H hy h),
      le_of_not_gt (fun hy => noAbove x y hy h)⟩
  have horEq (p : Site) : hor W p ↔ H p (east p) := by
    rcases p with ⟨x,y⟩
    simpa only [hor, mem, hEdge] using (horizontal x y).symm
  have verEq (p : Site) : ver W p ↔ H p (north p) := by
    rcases p with ⟨x,y⟩
    simpa only [ver, mem, vEdge] using (vertical x y).symm
  refine ⟨W, ?_⟩
  funext p q
  apply propext
  simp only [edge, horEq, verEq]
  constructor
  · rintro (⟨hit, rfl⟩ | ⟨hit, rfl⟩ | ⟨hit, rfl⟩ | ⟨hit, rfl⟩)
    · exact hit
    · exact draw.sym hit
    · exact hit
    · exact draw.sym hit
  · intro hit
    rcases draw.unit hit with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨hit, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hit, rfl⟩))
    · exact Or.inr (Or.inl ⟨draw.sym hit, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨draw.sym hit, rfl⟩))
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical
open Lax610153.GridIndex Lax610153.PlaneNet
variable {H G : Net} {p q v : Site} {W C D : Finset Site}
variable {f g : ℤ → ℝ} {K A B : Region} {m : ℕ}
def overlayNet (H G : Net) : Net := fun x y => H x y ∨ G x y
theorem overlay_drawing (a : Drawing H) (b : Drawing G) : Drawing (overlayNet H G) := by
  refine ⟨fun e => e.imp a.sym b.sym,fun e => e.elim a.unit b.unit,
    (a.fin.union b.fin).subset ?_⟩
  rintro x ⟨y,h⟩
  exact h.imp (fun e => ⟨y,e⟩) (fun e => ⟨y,e⟩)
theorem overlay_lines (f g : ℤ → ℝ) (H G : Net) :
    lines f g (overlayNet H G) = lines f g H ∪ lines f g G := by
  ext z
  constructor
  · rintro ⟨x,y,e,h⟩
    exact e.imp (fun a => ⟨x,y,a,h⟩) (fun a => ⟨x,y,a,h⟩)
  · rintro (⟨x,y,e,h⟩ | ⟨x,y,e,h⟩)
    · exact ⟨x,y,Or.inl e,h⟩
    · exact ⟨x,y,Or.inr e,h⟩
theorem lines_mono (f g : ℤ → ℝ) (sub : ∀ x y, H x y → G x y) :
    lines f g H ⊆ lines f g G := by
  rintro z ⟨x,y,e,h⟩
  exact ⟨x,y,sub x y e,h⟩
theorem inherited_interval (hf : StrictMono f) (hg : StrictMono g)
    (disk : IsDisk (mosaic f g W)) (cy : cycle (edge W))
    (ne : p ≠ q) (draw : Drawing H) (inside : lines f g H ⊆ mosaic f g W)
    (parity : ∀ v, evenAt H v ↔ v ≠ p ∧ v ≠ q)
    (cw : C ⊆ W) (face : chamber (overlayNet (edge W) H) C)
    (cl : IsClosed A) (cr : IsClosed B) (union : A ∪ B = frontier (mosaic f g W))
    (joint : A ∩ B = {node f g p,node f g q}) (ac : IsPreconnected A) (bc : IsPreconnected B) :
    frontier (mosaic f g C) ⊆ A ∪ lines f g H ∨ frontier (mosaic f g C) ⊆ B ∪ lines f g H := by
  obtain ⟨L,part,old,inA,inB,odd⟩ := boundary_side hf hg disk ne cl cr union joint ac bc
  have even (x : Site) : evenAt (toggleNet L H) x :=
    (toggle_even _ _ _).mpr ((odd x).trans (parity x).symm)
  obtain ⟨T,fill⟩ := fill_even (toggle_draw part draw) even
  have sub (x y : Site) (e : edge T x y) : overlayNet (edge W) H x y := by
    rw [fill] at e
    by_cases cut : H x y
    · exact Or.inr cut
    exact Or.inl (old _ _ (by unfold toggleNet at e; tauto))
  have within : lines f g (edge T) ⊆ mosaic f g W := by
    apply (lines_mono f g sub).trans
    rw [overlay_lines, boundary_lines hf hg]
    exact Set.union_subset (region_isClosed disk.1).frontier_subset inside
  have tw := outer_fill cy (outer_edges hf hg within)
  obtain ⟨u,uc⟩ := face.1
  have const (x : Site) (hx : x ∈ C) : x ∈ T ↔ u ∈ T := shade_constant face sub hx uc
  have classify {x y : Site} (e : edge C x y) (notCut : ¬H x y) :
      edge W x y ∧ (L x y ↔ u ∈ T) := by
    have op := chamber_boundary face (overlay_drawing (grid_net W) draw) x y e
    have original := op.resolve_right notCut
    have both := rim_shared tw cw const e original
    rw [fill] at both
    exact ⟨original,by simpa [toggleNet,notCut] using both⟩
  rw [← boundary_lines hf hg C]
  by_cases side : u ∈ T
  · left
    rintro z ⟨x,y,e,hit⟩
    by_cases cut : H x y
    · exact Or.inr ⟨x,y,cut,hit⟩
    exact Or.inl (inA x y ((classify e cut).2.mpr side) hit)
  · right
    rintro z ⟨x,y,e,hit⟩
    by_cases cut : H x y
    · exact Or.inr ⟨x,y,cut,hit⟩
    obtain ⟨original,which⟩ := classify e cut
    exact Or.inl (inB x y original (fun a => side (which.mp a)) hit)
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.CellGrid Lax610153.LinkChains Lax610153.PlaneNet
private def coordinate (v : Bool) (p : Site) : ℤ := if v then p.2 else p.1
private def fixedCoordinate (v : Bool) (p : Site) : ℤ := if v then p.1 else p.2
private def rowSite (v : Bool) (k j : ℤ) : Site := if v then (k,j) else (j,k)
private theorem rowSite_eq {v : Bool} {k j : ℤ} {p : Site} :
    p = rowSite v k j ↔ fixedCoordinate v p = k ∧ coordinate v p = j := by
  cases v
  · exact ⟨fun h => ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩,
      fun h => Prod.ext h.2 h.1⟩
  · exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
      fun h => Prod.ext h.1 h.2⟩
private def straight (v : Bool) (k a b : ℤ) : Net :=
  fun p q => fixedCoordinate v p = k ∧ fixedCoordinate v q = k ∧
    coordinate v p ∈ Set.Icc a b ∧ coordinate v q ∈ Set.Icc a b ∧
    (coordinate v p + 1 = coordinate v q ∨ coordinate v q + 1 = coordinate v p)
private theorem straight_drawing (v : Bool) (k a b : ℤ) : Drawing (straight v k a b) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro p q ⟨pFix,qFix,pIn,qIn,h⟩
    exact ⟨qFix,pFix,qIn,pIn,h.symm⟩
  · rintro p q ⟨pFix,qFix,_,_,h⟩
    rcases v with _ | _ <;>
      rcases h with e | e
    · exact Or.inl (Prod.ext e (pFix.trans qFix.symm))
    · exact Or.inr (Or.inr (Or.inl (Prod.ext e (qFix.trans pFix.symm))))
    · exact Or.inr (Or.inl (Prod.ext (pFix.trans qFix.symm) e))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext (qFix.trans pFix.symm) e)))
  · apply ((Finset.Icc a b).finite_toSet.image (rowSite v k)).subset
    intro p hp
    obtain ⟨q,pFix,_,pIn,_,_⟩ := hp
    exact ⟨coordinate v p, Finset.mem_Icc.mpr pIn, (rowSite_eq.mpr ⟨pFix,rfl⟩).symm⟩
private theorem straight_forward {v : Bool} {k a b : ℤ} {p q : Site}
    (fixed : fixedCoordinate v q = fixedCoordinate v p) (move : coordinate v q = coordinate v p + 1) :
    straight v k a b p q ↔ fixedCoordinate v p = k ∧ a ≤ coordinate v p ∧ coordinate v p < b := by
  constructor
  · rintro ⟨atRow,_,hp,hq,_⟩
    exact ⟨atRow,hp.1,by have top := hq.2; rw [move] at top; omega⟩
  · rintro ⟨atRow,lo,hi⟩
    refine ⟨atRow, fixed.trans atRow, ⟨lo,hi.le⟩, ?_, Or.inl move.symm⟩
    rw [move]
    exact ⟨by omega,by omega⟩
private theorem straight_backward {v : Bool} {k a b : ℤ} {p q : Site}
    (fixed : fixedCoordinate v q = fixedCoordinate v p) (move : coordinate v q = coordinate v p - 1) :
    straight v k a b p q ↔ fixedCoordinate v p = k ∧ a < coordinate v p ∧ coordinate v p ≤ b := by
  simp only [straight, fixed, move, Set.mem_Icc]
  omega
private theorem straight_perp {v : Bool} {k a b : ℤ} {p q : Site}
    (same : coordinate v q = coordinate v p) : ¬ straight v k a b p q := by
  rintro ⟨_,_,_,_,h | h⟩ <;> rw [same] at h <;> omega
private theorem straight_endpoints {a b k j c : ℤ} (ab : a < b) :
    ((c = k ∧ a ≤ j ∧ j < b) ↔ (c = k ∧ a < j ∧ j ≤ b)) ↔
      ¬(c = k ∧ j = a) ∧ ¬(c = k ∧ j = b) := by
  by_cases fixed : c = k
  · simp only [fixed, true_and]
    omega
  · simp [fixed]
private theorem straight_even {v : Bool} {k a b : ℤ} (ab : a < b) (p : Site) :
    evenAt (straight v k a b) p ↔ p ≠ rowSite v k a ∧ p ≠ rowSite v k b := by
  cases v
  · have he := straight_forward (v := false) (k := k) (a := a) (b := b) (p := p) (q := east p) rfl rfl
    have hw := straight_backward (v := false) (k := k) (a := a) (b := b) (p := p) (q := west p) rfl rfl
    have hn := straight_perp (v := false) (k := k) (a := a) (b := b) (p := p) (q := north p) rfl
    have hs := straight_perp (v := false) (k := k) (a := a) (b := b) (p := p) (q := south p) rfl
    simpa [evenAt, he, hw, hn, hs, ne_eq, rowSite_eq, coordinate, fixedCoordinate] using
      (straight_endpoints (k := k) (j := p.1) (c := p.2) ab)
  · have he := straight_perp (v := true) (k := k) (a := a) (b := b) (p := p) (q := east p) rfl
    have hw := straight_perp (v := true) (k := k) (a := a) (b := b) (p := p) (q := west p) rfl
    have hn := straight_forward (v := true) (k := k) (a := a) (b := b) (p := p) (q := north p) rfl rfl
    have hs := straight_backward (v := true) (k := k) (a := a) (b := b) (p := p) (q := south p) rfl rfl
    simpa [evenAt, he, hw, hn, hs, ne_eq, rowSite_eq, coordinate, fixedCoordinate] using
      (straight_endpoints (k := k) (j := p.2) (c := p.1) ab)
private theorem grid_interval_cover {F : ℤ → ℝ} {a b : ℤ}
    (ab : a < b) {z : ℝ} (hz : z ∈ Set.Icc (F a) (F b)) :
    ∃ i : ℤ, a ≤ i ∧ i+1 ≤ b ∧ z ∈ Set.Icc (F i) (F (i+1)) := by
  classical
  let I := (Finset.Icc a (b-1)).filter fun i => F i ≤ z
  have nonempty : I.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩,hz.1⟩⟩
  let i := I.max' nonempty
  obtain ⟨bounds,low⟩ := Finset.mem_filter.mp (I.max'_mem nonempty)
  obtain ⟨iLow,iHigh⟩ := Finset.mem_Icc.mp bounds
  refine ⟨i,iLow,by omega,low,?_⟩
  by_contra! tooHigh
  by_cases endIndex : i+1 = b
  · exact (by simpa only [endIndex] using tooHigh : F b < z).not_ge hz.2
  · have later : i+1 ∈ I := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,tooHigh.le⟩
    have := I.le_max' (i+1) later
    change i+1 ≤ i at this
    omega
private theorem scalar_grid_edge {F : ℤ → ℝ} (hf : StrictMono F) {a b i j : ℤ}
    (hi : i ∈ Set.Icc a b) (hj : j ∈ Set.Icc a b) :
    Set.uIcc (F i) (F j) ⊆ Set.Icc (F a) (F b) := by
  intro z hz
  exact ⟨(le_min (hf.monotone hi.1) (hf.monotone hj.1)).trans hz.1,
    hz.2.trans (max_le (hf.monotone hi.2) (hf.monotone hj.2))⟩
private theorem straight_line {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (v : Bool) (k : ℤ) {a b : ℤ} (ab : a < b) :
    lines f g (straight v k a b) =
      Set.uIcc (node f g (rowSite v k a)) (node f g (rowSite v k b)) := by
  ext z
  cases v
  · simp only [rowSite, Bool.false_eq_true, if_false, node, Set.uIcc_prod_eq, Set.uIcc_self,
      Set.uIcc_of_le (hf.monotone ab.le), Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p,q,⟨pFix,qFix,pIn,qIn,_⟩,onEdge⟩
      rw [Set.uIcc_prod_eq] at onEdge
      have side : z.2 = g k := by simpa [node, show p.2 = k from pFix, show q.2 = k from qFix] using onEdge.2
      exact ⟨scalar_grid_edge hf pIn qIn onEdge.1,side⟩
    · rintro ⟨hz,side⟩
      obtain ⟨i,ai,ib,near⟩ := grid_interval_cover ab hz
      have finish : i ≤ b := by omega
      have start : a ≤ i+1 := by omega
      refine ⟨(i,k),(i+1,k),⟨rfl,rfl,⟨ai,finish⟩,⟨start,ib⟩,Or.inl rfl⟩,?_⟩
      rw [Set.uIcc_prod_eq]
      exact ⟨by simpa [node, Set.uIcc_of_le (hf.monotone (by omega : i ≤ i+1))] using near,
        by simpa [node] using side⟩
  · simp only [rowSite, if_true, node, Set.uIcc_prod_eq, Set.uIcc_self,
      Set.uIcc_of_le (hg.monotone ab.le), Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p,q,⟨pFix,qFix,pIn,qIn,_⟩,onEdge⟩
      rw [Set.uIcc_prod_eq] at onEdge
      have side : z.1 = f k := by simpa [node, show p.1 = k from pFix, show q.1 = k from qFix] using onEdge.1
      exact ⟨side,scalar_grid_edge hg pIn qIn onEdge.2⟩
    · rintro ⟨side,hz⟩
      obtain ⟨i,ai,ib,near⟩ := grid_interval_cover ab hz
      have finish : i ≤ b := by omega
      have start : a ≤ i+1 := by omega
      refine ⟨(k,i),(k,i+1),⟨rfl,rfl,⟨ai,finish⟩,⟨start,ib⟩,Or.inl rfl⟩,?_⟩
      rw [Set.uIcc_prod_eq]
      exact ⟨by simpa [node] using side,
        by simpa [node, Set.uIcc_of_le (hg.monotone (by omega : i ≤ i+1))] using near⟩
private theorem node_injective_ArcNet {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g) :
    Function.Injective (node f g) :=
  fun _ _ eq => Prod.ext (hf.injective (congrArg Prod.fst eq)) (hg.injective (congrArg Prod.snd eq))
private theorem straight_ends {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (v : Bool) (k a b : ℤ) (diff : a ≠ b) :
    ∃ H : Net, Drawing H ∧
      lines f g H = Set.uIcc (node f g (rowSite v k a)) (node f g (rowSite v k b)) ∧
      ∀ p, evenAt H p ↔ node f g p ≠ node f g (rowSite v k a) ∧ node f g p ≠ node f g (rowSite v k b) := by
  have inj := node_injective_ArcNet hf hg
  rcases lt_or_gt_of_ne diff with ab | ba
  · refine ⟨straight v k a b, straight_drawing v k a b, straight_line hf hg v k ab, fun p => ?_⟩
    simpa only [inj.ne_iff] using straight_even (v := v) (k := k) ab p
  · refine ⟨straight v k b a, straight_drawing v k b a, ?_, fun p => ?_⟩
    · rw [straight_line hf hg v k ba, Set.uIcc_comm]
    · simpa only [inj.ne_iff, and_comm] using straight_even (v := v) (k := k) ba p
private theorem link_net {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {p q : Site} (axis : aligned (node f g p) (node f g q)) (diff : node f g p ≠ node f g q) :
    ∃ H : Net, Drawing H ∧ lines f g H = Set.uIcc (node f g p) (node f g q) ∧
      ∀ u, evenAt H u ↔ node f g u ≠ node f g p ∧ node f g u ≠ node f g q := by
  obtain ⟨px,py⟩ := p
  obtain ⟨qx,qy⟩ := q
  rcases axis with aligned | aligned
  · have eq : px = qx := hf.injective aligned
    subst qx
    exact straight_ends hf hg true px py qy (fun eq => diff (by rw [eq]))
  · have eq : py = qy := hg.injective aligned
    subst qy
    exact straight_ends hf hg false py px qx (fun eq => diff (by rw [eq]))
private theorem merge_drawing {H K : Net} (h : Drawing H) (k : Drawing K) :
    Drawing (fun p q => H p q ∨ K p q) := by
  refine ⟨?_,?_,(h.fin.union k.fin).subset ?_⟩
  · intro p q edge
    exact edge.imp h.sym k.sym
  · intro p q edge
    exact edge.elim h.unit k.unit
  · intro p hp
    obtain ⟨q,edge⟩ := hp
    exact edge.imp (fun e => ⟨q,e⟩) (fun e => ⟨q,e⟩)
private theorem merge_lines {f g : ℤ → ℝ} {H K : Net} :
    lines f g (fun p q => H p q ∨ K p q) = lines f g H ∪ lines f g K := by
  ext z
  constructor
  · rintro ⟨p,q,h | k,whereOn⟩
    · exact Or.inl ⟨p,q,h,whereOn⟩
    · exact Or.inr ⟨p,q,k,whereOn⟩
  · rintro (⟨p,q,h,whereOn⟩ | ⟨p,q,k,whereOn⟩)
    · exact ⟨p,q,Or.inl h,whereOn⟩
    · exact ⟨p,q,Or.inr k,whereOn⟩
private theorem iff_union_parity {a b c d : Prop} (left : ¬ (a ∧ c)) (right : ¬ (b ∧ d)) :
    (((a ∨ c) ↔ (b ∨ d)) ↔ ((a ↔ b) ↔ (c ↔ d))) := by
  tauto
private theorem parity_swap {a b c d : Prop} :
    ((a ↔ b) ↔ (c ↔ d)) ↔ ((a ↔ c) ↔ (b ↔ d)) := by
  tauto
private theorem merge_even {H K : Net} (apart : ∀ p q, ¬(H p q ∧ K p q)) (p : Site) :
    evenAt (fun p q => H p q ∨ K p q) p ↔ (evenAt H p ↔ evenAt K p) := by
  unfold evenAt
  exact (iff_congr (iff_union_parity (apart p (east p)) (apart p (west p)))
    (iff_union_parity (apart p (north p)) (apart p (south p)))).trans parity_swap
private theorem no_returns {x : ℕ → Point} {l j : ℕ}
    (simple : simpleChain l x) (pos : 0 < j) (hj : j ≤ l) : x 0 ≠ x j := by
  intro eq
  by_cases first : j = 1
  · subst j
    exact simple.1 0 (by omega) eq
  · have far : 0 < j-1 := by omega
    have finish : x 0 ∈ Set.uIcc (x (j-1)) (x (j-1+1)) := by
      rw [show j-1+1 = j by omega,eq]
      exact Set.right_mem_uIcc
    have adjacent := (simple.2 0 (j-1) far (by omega) _ Set.left_mem_uIcc finish)
    have : j = 2 := by omega
    subst j
    exact simple.1 0 (by omega) adjacent.2
private theorem trace_extend {n : ℕ} {x : ℕ → Point} :
    trace (n+1) x = trace n x ∪ Set.uIcc (x n) (x (n+1)) := by
  ext z
  constructor
  · rintro ⟨i,hi,hz⟩
    by_cases last : i = n
    · subst i
      exact Or.inr hz
    · exact Or.inl ⟨i,by omega,hz⟩
  · rintro (⟨i,hi,hz⟩ | hz)
    · exact ⟨i,by omega,hz⟩
    · exact ⟨n,Nat.lt_succ_self _,hz⟩
private theorem simple_prefix {n : ℕ} {x : ℕ → Point} (simple : simpleChain (n+1) x) :
    simpleChain n x :=
  ⟨fun i hi => simple.1 i (by omega), fun i j hij hj => simple.2 i j hij (by omega)⟩
theorem arc_net {f g : ℤ → ℝ} {l : ℕ} {x : ℕ → Point} (hf : StrictMono f) (hg : StrictMono g)
    (axis : axisChain Set.univ l x) (simp : simpleChain l x) (diff : x 0 ≠ x l)
    (sites : ∀ i ≤ l, ∃ p, node f g p = x i) :
    ∃ H : Net, Drawing H ∧ lines f g H = trace l x ∧
      ∀ p, evenAt H p ↔ node f g p ≠ x 0 ∧ node f g p ≠ x l := by
  induction l with
  | zero => exact (diff rfl).elim
  | succ n ih =>
    have hn : n < n+1 := Nat.lt_succ_self n
    obtain ⟨a,ha⟩ := sites n hn.le
    obtain ⟨b,hb⟩ := sites (n+1) le_rfl
    have alignedLink : aligned (node f g a) (node f g b) := by rw [ha,hb]; exact (axis n hn).1
    have nontrivial : node f g a ≠ node f g b := by rw [ha,hb]; exact simp.1 n hn
    obtain ⟨K,kDraw,kLines,kParity⟩ := link_net hf hg alignedLink nontrivial
    rw [ha,hb] at kLines
    simp only [ha,hb] at kParity
    by_cases empty : n = 0
    · subst n
      refine ⟨K,kDraw,?_,kParity⟩
      rw [kLines, trace_extend]
      have nil : trace 0 x = ∅ := by ext z; simp [trace]
      rw [nil, Set.empty_union]
    have oldDiff := no_returns simp (Nat.pos_of_ne_zero empty) hn.le
    obtain ⟨H,hDraw,hLines,hParity⟩ := ih (fun i hi => axis i (by omega)) (simple_prefix simp)
      oldDiff (fun i hi => sites i (by omega))
    have inter {z : Point} (h : z ∈ lines f g H) (k : z ∈ lines f g K) : z = x n := by
      rw [hLines] at h
      rw [kLines] at k
      obtain ⟨i,hi,onI⟩ := h
      exact (simp.2 i n hi hn z onI k).2
    have apart (p q : Site) : ¬(H p q ∧ K p q) := by
      rintro ⟨h,k⟩
      have start : node f g p = x n := inter ⟨p,q,h,Set.left_mem_uIcc⟩ ⟨p,q,k,Set.left_mem_uIcc⟩
      have finish : node f g q = x n := inter ⟨p,q,h,Set.right_mem_uIcc⟩ ⟨p,q,k,Set.right_mem_uIcc⟩
      have eq := node_injective_ArcNet hf hg (start.trans finish.symm)
      subst q
      have unit := hDraw.unit h
      rcases unit with e | e | e | e
      · have bad : p.1 + 1 = p.1 := congrArg Prod.fst e
        omega
      · have bad : p.2 + 1 = p.2 := congrArg Prod.snd e
        omega
      · have bad : p.1 + 1 = p.1 := congrArg Prod.fst e
        omega
      · have bad : p.2 + 1 = p.2 := congrArg Prod.snd e
        omega
    refine ⟨(fun p q => H p q ∨ K p q), merge_drawing hDraw kDraw, ?_, ?_⟩
    · rw [merge_lines,hLines,kLines,trace_extend]
    · intro p
      rw [merge_even apart, hParity, kParity]
      by_cases shared : node f g p = x n
      · simp [shared, oldDiff.symm, simp.1 n hn]
      · have separate : ¬(node f g p = x 0 ∧ node f g p = x (n+1)) :=
          fun h => diff (h.1.symm.trans h.2)
        tauto
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.CellGrid Lax610153.LinkChains Lax610153.Detours Lax610153.PlaneNet
private theorem region_grid_vertices {P : Region} (reg : IsRegion P) (Z : Finset Point) :
    ∃ (f g : ℤ → ℝ) (W : Finset Site), StrictMono f ∧ StrictMono g ∧
      mosaic f g W = P ∧ ∀ z ∈ Z, ∃ q, node f g q = z := by
  classical
  obtain ⟨n, R, sizes, description⟩ := reg
  let ends (I : Fin n → AxisInterval ℝ) :=
    (Finset.univ.image fun i => (I i).lo) ∪ (Finset.univ.image fun i => (I i).hi)
  have endpoints (I : Fin n → AxisInterval ℝ) (i : Fin n) :
      (I i).lo ∈ ends I ∧ (I i).hi ∈ ends I :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  obtain ⟨f, hf, mapX⟩ := grid_axes (Z.image Prod.fst ∪ ends fun i => (R i).x)
  obtain ⟨g, hg, mapY⟩ := grid_axes (Z.image Prod.snd ∪ ends fun i => (R i).y)
  choose l hl using fun i => mapX _ (Finset.mem_union_right _ (endpoints (fun j => (R j).x) i).1)
  choose r hr using fun i => mapX _ (Finset.mem_union_right _ (endpoints (fun j => (R j).x) i).2)
  choose u hu using fun i => mapY _ (Finset.mem_union_right _ (endpoints (fun j => (R j).y) i).1)
  choose v hv using fun i => mapY _ (Finset.mem_union_right _ (endpoints (fun j => (R j).y) i).2)
  let cells (i : Fin n) := (Finset.Ico (l i) (r i)).product (Finset.Ico (u i) (v i))
  have each (i : Fin n) : mosaic f g (cells i) = boxSet (R i) := by
    have lr : l i < r i := hf.lt_iff_lt.mp (by rw [hl i, hr i]; exact (sizes i).1)
    have uv : u i < v i := hg.lt_iff_lt.mp (by rw [hu i, hv i]; exact (sizes i).2)
    change mosaic f g ((Finset.Ico (l i) (r i)).product (Finset.Ico (u i) (v i))) = boxSet (R i)
    rw [rectangle_mosaic hf hg lr uv, hl i, hr i, hu i, hv i]
  let W := Finset.univ.biUnion cells
  refine ⟨f, g, W, hf, hg, ?_, ?_⟩
  · rw [description]
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp, atP⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
      have inCell : x ∈ mosaic f g (cells i) := Set.mem_iUnion₂.mpr ⟨p, hpi, atP⟩
      exact Set.mem_iUnion.mpr ⟨i, each i ▸ inCell⟩
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      have inCell : x ∈ mosaic f g (cells i) := (each i).symm ▸ hi
      obtain ⟨p, hp, atP⟩ := Set.mem_iUnion₂.mp inCell
      exact Set.mem_iUnion₂.mpr ⟨p, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩, atP⟩
  · intro z hz
    obtain ⟨a, ha⟩ := mapX z.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
    obtain ⟨b, hb⟩ := mapY z.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
    exact ⟨(a,b), Prod.ext ha hb⟩
theorem arc_grid {P K : Region} {a b : Point} {m : ℕ}
    (disk : IsDisk P) (ne : a ≠ b) (arcK : arc a b m K) :
    ∃ (f g : ℤ → ℝ) (W : Finset Site) (p q : Site) (H : Net),
      StrictMono f ∧ StrictMono g ∧ W.Nonempty ∧ mosaic f g W = P ∧
      node f g p = a ∧ node f g q = b ∧ Drawing H ∧ lines f g H = K ∧
      (∀ v, evenAt H v ↔ v ≠ p ∧ v ≠ q) := by
  classical
  obtain ⟨l, _, x, axis, simple, start, finish, traceK⟩ := arcK
  obtain ⟨f, g, W, hf, hg, Warea, grid⟩ :=
    region_grid_vertices disk.1 ((Finset.range (l+1)).image x)
  have sites (i : ℕ) (hi : i ≤ l) : ∃ p, node f g p = x i :=
    grid (x i) (Finset.mem_image_of_mem x (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  obtain ⟨p, hp⟩ := sites 0 (Nat.zero_le _)
  obtain ⟨q, hq⟩ := sites l le_rfl
  have diff : x 0 ≠ x l := fun eq => ne (start.symm.trans (eq.trans finish))
  obtain ⟨H, draw, Harea, parity⟩ := arc_net hf hg axis simple diff sites
  have positive : 0 < l := Nat.pos_of_ne_zero fun zero => diff (congrArg x zero.symm)
  have aTrace : a ∈ trace l x := ⟨0,positive,start ▸ Set.left_mem_uIcc⟩
  have cover : lines f g H = K := by rw [Harea, ← traceK, Set.insert_eq_of_mem aTrace]
  have nonempty : W.Nonempty := by
    by_contra! empty
    have Pempty : P = ∅ := Warea.symm.trans (by simp [mosaic, empty])
    obtain ⟨γ, _, _, _, boundary⟩ := disk.2
    have onBoundary : γ 0 ∈ frontier P := boundary ▸ Set.mem_image_of_mem γ ⟨le_rfl, zero_le_one⟩
    simp [Pempty] at onBoundary
  have injective : Function.Injective (node f g) := fun _ _ eq =>
    Prod.ext (hf.injective (congrArg Prod.fst eq)) (hg.injective (congrArg Prod.snd eq))
  refine ⟨f,g,W,p,q,H,hf,hg,nonempty,Warea,hp.trans start,hq.trans finish,draw,cover,?_⟩
  intro v
  simpa only [← hp, ← hq, injective.ne_iff] using parity v
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid Lax610153.PlaneNet
open Lax610153.Ranking
private theorem adjacent_east_box {f g : ℤ → ℝ} (hf : StrictMono f) (a : Site) :
    ∃ B : Box ℝ, boxSet B = boxSet (square f g a) ∪ boxSet (square f g (east a)) := by
  refine ⟨⟨⟨f a.1, f (a.1+1+1)⟩, ⟨g a.2, g (a.2+1)⟩⟩, ?_⟩
  change Set.Icc (f a.1) (f (a.1+1+1)) ×ˢ Set.Icc (g a.2) (g (a.2+1)) =
    (Set.Icc (f a.1) (f (a.1+1)) ×ˢ Set.Icc (g a.2) (g (a.2+1))) ∪
    (Set.Icc (f (a.1+1)) (f (a.1+1+1)) ×ˢ Set.Icc (g a.2) (g (a.2+1)))
  rw [← Set.union_prod, Set.Icc_union_Icc_eq_Icc (hf.monotone (by omega))
    (hf.monotone (by omega))]
private theorem adjacent_north_box {f g : ℤ → ℝ} (hg : StrictMono g) (a : Site) :
    ∃ B : Box ℝ, boxSet B = boxSet (square f g a) ∪ boxSet (square f g (north a)) := by
  refine ⟨⟨⟨f a.1, f (a.1+1)⟩, ⟨g a.2, g (a.2+1+1)⟩⟩, ?_⟩
  change Set.Icc (f a.1) (f (a.1+1)) ×ˢ Set.Icc (g a.2) (g (a.2+1+1)) =
    (Set.Icc (f a.1) (f (a.1+1)) ×ˢ Set.Icc (g a.2) (g (a.2+1))) ∪
    (Set.Icc (f a.1) (f (a.1+1)) ×ˢ Set.Icc (g (a.2+1)) (g (a.2+1+1)))
  rw [← Set.prod_union, Set.Icc_union_Icc_eq_Icc (hg.monotone (by omega))
    (hg.monotone (by omega))]
private theorem adjacent_box {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {p q : Site} (adj : neighbor p q) :
    ∃ B : Box ℝ, boxSet B = boxSet (square f g p) ∪ boxSet (square f g q) := by
  rcases adj with rfl | rfl | back | back
  · exact adjacent_east_box hf p
  · exact adjacent_north_box hg p
  · subst p
    rw [Set.union_comm]
    exact adjacent_east_box hf q
  · subst p
    rw [Set.union_comm]
    exact adjacent_north_box hg q
private theorem box_interior_preconnected (B : Box ℝ) :
    IsPreconnected (interior (boxSet B)) := by
  rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc]
  exact isPreconnected_Ioo.prod isPreconnected_Ioo
theorem chamber_connected {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {C : Finset Site} {H : Net} (face : chamber H C) : IsPreconnected (interior (mosaic f g C)) := by
  obtain ⟨p, hp⟩ := face.1
  obtain ⟨z, hz⟩ := box_open_nonempty (proper_square hf hg p)
  let U := interior (mosaic f g C)
  let K := connectedComponentIn U z
  have cell_in {a : Site} (ha : a ∈ C) : boxSet (square f g a) ⊆ mosaic f g C :=
    fun y hy => Set.mem_iUnion₂.mpr ⟨a,ha,hy⟩
  have start : interior (boxSet (square f g p)) ⊆ K :=
    (box_interior_preconnected _).subset_connectedComponentIn hz (interior_mono (cell_in hp))
  have step {a b : Site} (ha : a ∈ C) (hb : b ∈ C) (adj : neighbor a b)
      (reached : interior (boxSet (square f g a)) ⊆ K) :
      interior (boxSet (square f g b)) ⊆ K := by
    obtain ⟨B, eq⟩ := adjacent_box hf hg adj
    have box_in : interior (boxSet B) ⊆ U := interior_mono
      (eq.symm ▸ Set.union_subset (cell_in ha) (cell_in hb))
    have intoBoxA : interior (boxSet (square f g a)) ⊆ interior (boxSet B) :=
      interior_mono (eq.symm ▸ Set.subset_union_left)
    have intoBoxB : interior (boxSet (square f g b)) ⊆ interior (boxSet B) :=
      interior_mono (eq.symm ▸ Set.subset_union_right)
    obtain ⟨y, hy⟩ := box_open_nonempty (proper_square hf hg a)
    have same : K = connectedComponentIn U y := connectedComponentIn_eq (reached hy)
    rw [same]
    exact intoBoxB.trans ((box_interior_preconnected B).subset_connectedComponentIn
      (intoBoxA hy) box_in)
  have reached {q : Site} (path : Relation.ReflTransGen (uncut H) p q) :
      q ∈ C ∧ interior (boxSet (square f g q)) ⊆ K := by
    induction path with
    | refl => exact ⟨hp,start⟩
    | @tail a b _ edge ih =>
      have hb := face.2.2 a ih.1 b edge
      exact ⟨hb,step ih.1 hb edge.1 ih.2⟩
  refine isPreconnected_connectedComponentIn.subset_closure
    (connectedComponentIn_subset U z) ?_
  intro y hy
  obtain ⟨q, hq, inCell⟩ := Set.mem_iUnion₂.mp (interior_subset hy)
  have intoK := (reached (face.2.1 p hp q hq)).2
  have inClosure : y ∈ closure (interior (boxSet (square f g q))) :=
    (box_regular (proper_square hf hg q)).symm ▸ inCell
  exact closure_mono intoK inClosure
theorem chamber_apart {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {C D : Finset Site} (dis : Disjoint C D) :
    Disjoint (interior (mosaic f g C)) (interior (mosaic f g D)) := by
  refine Set.disjoint_left.mpr fun z hc hd => ?_
  obtain ⟨p, hp, hit⟩ := Set.mem_iUnion₂.mp (interior_subset hc)
  exact Finset.disjoint_left.mp dis hp (incident_occupied hf hg hd hit)
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.CellGrid Lax610153.PlaneNet
open scoped Classical
theorem partition_image {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {W : Finset Site} {H : Net} {J : Finset (Finset Site)} (ne : J.Nonempty)
    (sub : ∀ C ∈ J, C ⊆ W ∧ chamber H C) (eq : J.biUnion id = W)
    (dis : (J : Set (Finset Site)).PairwiseDisjoint id) :
    let R := J.image (mosaic f g)
    R.Nonempty ∧ (∀ K ∈ R, K ⊆ mosaic f g W) ∧
      (∀ z ∈ mosaic f g W, ∃ K ∈ R, z ∈ K) ∧
      (R : Set Region).PairwiseDisjoint interior ∧ ∀ K ∈ R, IsPreconnected (interior K) := by
  classical
  let R := J.image (mosaic f g)
  change R.Nonempty ∧ (∀ K ∈ R, K ⊆ mosaic f g W) ∧
    (∀ z ∈ mosaic f g W, ∃ K ∈ R, z ∈ K) ∧
    (R : Set Region).PairwiseDisjoint interior ∧ ∀ K ∈ R, IsPreconnected (interior K)
  refine ⟨ne.image _, ?_, ?_, ?_, ?_⟩
  · intro K hK z hz
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨a, ha, inCell⟩ := Set.mem_iUnion₂.mp hz
    exact Set.mem_iUnion₂.mpr ⟨a, (sub C hC).1 ha, inCell⟩
  · intro z hz
    obtain ⟨a, ha, inCell⟩ := Set.mem_iUnion₂.mp hz
    have member : a ∈ J.biUnion id := eq.symm ▸ ha
    obtain ⟨C, hC, inC⟩ := Finset.mem_biUnion.mp member
    exact ⟨mosaic f g C, Finset.mem_image_of_mem _ hC,
      Set.mem_iUnion₂.mpr ⟨a,inC,inCell⟩⟩
  · intro K hK L hL different
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hL
    refine chamber_apart hf hg (dis hC hD ?_)
    exact fun same => different (congrArg (mosaic f g) same)
  · intro K hK
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hK
    exact chamber_connected hf hg (sub C hC).2
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.CellGrid Lax610153.PlaneNet
private abbrev gridLink (f g : ℤ → ℝ) (p q : Site) : Region :=
  Set.uIcc (node f g p) (node f g q)
private theorem grid_east_link {f g : ℤ → ℝ} (hf : StrictMono f) (p : Site) :
    gridLink f g p (east p) = Set.Icc (f p.1) (f (p.1+1)) ×ˢ {g p.2} := by
  rw [gridLink, Set.uIcc_prod_eq]
  change Set.uIcc (f p.1) (f (p.1+1)) ×ˢ Set.uIcc (g p.2) (g p.2) = _
  rw [Set.uIcc_of_le (hf (by omega)).le, Set.uIcc_self]
private theorem grid_north_link {f g : ℤ → ℝ} (hg : StrictMono g) (p : Site) :
    gridLink f g p (north p) = {f p.1} ×ˢ Set.Icc (g p.2) (g (p.2+1)) := by
  rw [gridLink, Set.uIcc_prod_eq]
  change Set.uIcc (f p.1) (f p.1) ×ˢ Set.uIcc (g p.2) (g (p.2+1)) = _
  rw [Set.uIcc_of_le (hg (by omega)).le, Set.uIcc_self]
private theorem index_end {f : ℤ → ℝ} (hf : StrictMono f) {i j : ℤ}
    (h : f j ∈ Set.Icc (f i) (f (i+1))) : j = i ∨ j = i+1 := by
  have lo := hf.le_iff_le.mp h.1
  have hi := hf.le_iff_le.mp h.2
  omega
private theorem unit_meet {f : ℤ → ℝ} (hf : StrictMono f) {i j : ℤ} {x : ℝ}
    (ne : i ≠ j) (hi : x ∈ Set.Icc (f i) (f (i+1)))
    (hj : x ∈ Set.Icc (f j) (f (j+1))) :
    ∃ k, (k = i ∨ k = i+1) ∧ (k = j ∨ k = j+1) ∧ x = f k := by
  have ordered {l r : ℤ} (lr : l < r) (hl : x ∈ Set.Icc (f l) (f (l+1)))
      (hr : x ∈ Set.Icc (f r) (f (r+1))) : l+1 = r ∧ x = f r := by
    have le1 : f (l+1) ≤ f r := hf.monotone (by omega)
    have eq : x = f r := le_antisymm (hl.2.trans le1) hr.1
    exact ⟨hf.injective (le_antisymm le1 (eq ▸ hl.2)), eq⟩
  rcases lt_or_gt_of_ne ne with ij | ji
  · obtain ⟨eq, coord⟩ := ordered ij hi hj
    exact ⟨j, Or.inr eq.symm, Or.inl rfl, coord⟩
  · obtain ⟨eq, coord⟩ := ordered ji hj hi
    exact ⟨i, Or.inl rfl, Or.inr eq.symm, coord⟩
private def forward (p : Site) (v : Bool) : Site := if v then north p else east p
private theorem canonical_link (f g : ℤ → ℝ) {p q : Site} (adj : neighbor p q) :
    ∃ a d, ({p,q} : Set Site) = {a, forward a d} ∧
      gridLink f g p q = gridLink f g a (forward a d) := by
  rcases adj with rfl | rfl | back | back
  · exact ⟨p, false, rfl, rfl⟩
  · exact ⟨p, true, rfl, rfl⟩
  · subst p
    exact ⟨q, false, Set.pair_comm _ _, Set.uIcc_comm _ _⟩
  · subst p
    exact ⟨q, true, Set.pair_comm _ _, Set.uIcc_comm _ _⟩
private theorem horizontal_vertical {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {a b : Site} {z : Point} (ha : z ∈ gridLink f g a (east a))
    (hb : z ∈ gridLink f g b (north b)) :
    ∃ w ∈ ({a,east a} : Set Site), w ∈ ({b,north b} : Set Site) ∧ z = node f g w := by
  rw [grid_east_link hf] at ha
  rw [grid_north_link hg] at hb
  have hx := Set.mem_singleton_iff.mp hb.1
  have hy := Set.mem_singleton_iff.mp ha.2
  have x := index_end hf (hx ▸ ha.1 : f b.1 ∈ Set.Icc (f a.1) (f (a.1+1)))
  have y := index_end hg (hy ▸ hb.2 : g a.2 ∈ Set.Icc (g b.2) (g (b.2+1)))
  refine ⟨(b.1,a.2), ?_, ?_, Prod.ext hx hy⟩
  · rcases x with same | next
    · exact Or.inl (Prod.ext same rfl)
    · exact Or.inr (Prod.ext next rfl)
  · rcases y with same | next
    · exact Or.inl (Prod.ext rfl same)
    · exact Or.inr (Prod.ext rfl next)
private theorem canonical_meet {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {a b : Site} {v w : Bool} {z : Point}
    (ha : z ∈ gridLink f g a (forward a v)) (hb : z ∈ gridLink f g b (forward b w)) :
    ({a,forward a v} : Set Site) = {b,forward b w} ∨
      ∃ u ∈ ({a,forward a v} : Set Site),
        u ∈ ({b,forward b w} : Set Site) ∧ z = node f g u := by
  cases v <;> cases w
  · change z ∈ gridLink f g a (east a) at ha
    change z ∈ gridLink f g b (east b) at hb
    rw [grid_east_link hf] at ha hb
    have za := Set.mem_singleton_iff.mp ha.2
    have zb := Set.mem_singleton_iff.mp hb.2
    have y : a.2 = b.2 := hg.injective (za.symm.trans zb)
    by_cases x : a.1 = b.1
    · left
      rw [show a = b from Prod.ext x y]
    · obtain ⟨k, ka, kb, zk⟩ := unit_meet hf x ha.1 hb.1
      right
      refine ⟨(k,a.2), ?_, ?_, Prod.ext zk za⟩
      · rcases ka with same | next
        · exact Or.inl (Prod.ext same rfl)
        · exact Or.inr (Prod.ext next rfl)
      · rcases kb with same | next
        · exact Or.inl (Prod.ext same y)
        · exact Or.inr (Prod.ext next y)
  · exact Or.inr (horizontal_vertical hf hg ha hb)
  · obtain ⟨u, ub, ua, atU⟩ := horizontal_vertical hf hg hb ha
    exact Or.inr ⟨u, ua, ub, atU⟩
  · change z ∈ gridLink f g a (north a) at ha
    change z ∈ gridLink f g b (north b) at hb
    rw [grid_north_link hg] at ha hb
    have za := Set.mem_singleton_iff.mp ha.1
    have zb := Set.mem_singleton_iff.mp hb.1
    have x : a.1 = b.1 := hf.injective (za.symm.trans zb)
    by_cases y : a.2 = b.2
    · left
      rw [show a = b from Prod.ext x y]
    · obtain ⟨k, ka, kb, zk⟩ := unit_meet hg y ha.2 hb.2
      right
      refine ⟨(a.1,k), ?_, ?_, Prod.ext za zk⟩
      · rcases ka with same | next
        · exact Or.inl (Prod.ext rfl same)
        · exact Or.inr (Prod.ext rfl next)
      · rcases kb with same | next
        · exact Or.inl (Prod.ext x same)
        · exact Or.inr (Prod.ext x next)
private theorem grid_links_meet {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {p q r s : Site} {z : Point} (first : neighbor p q) (second : neighbor r s)
    (hp : z ∈ gridLink f g p q) (hr : z ∈ gridLink f g r s) :
    ({p,q} : Set Site) = {r,s} ∨
      ∃ u ∈ ({p,q} : Set Site), u ∈ ({r,s} : Set Site) ∧ z = node f g u := by
  obtain ⟨a, v, endpointsA, linkA⟩ := canonical_link f g first
  obtain ⟨b, w, endpointsB, linkB⟩ := canonical_link f g second
  rw [endpointsA, endpointsB]
  exact canonical_meet hf hg (linkA ▸ hp) (linkB ▸ hr)
private theorem finite_sublines {H R : Net} (f g : ℤ → ℝ) (draw : Drawing H)
    (sub : ∀ ⦃x y⦄, R x y → H x y) : IsClosed (lines f g R) := by
  classical
  let V := draw.fin.toFinset
  let E := (V ×ˢ V).filter fun (e : Site × Site) => R e.1 e.2
  have eq : lines f g R = ⋃ e ∈ E, gridLink f g e.1 e.2 := by
    ext z
    constructor
    · rintro ⟨p, q, edge, hz⟩
      have inP : p ∈ V := draw.fin.mem_toFinset.mpr ⟨q, sub edge⟩
      have inQ : q ∈ V := draw.fin.mem_toFinset.mpr ⟨p, draw.sym (sub edge)⟩
      exact Set.mem_iUnion₂.mpr ⟨(p,q),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨inP,inQ⟩,edge⟩, hz⟩
    · intro hz
      obtain ⟨⟨p,q⟩, he, hz⟩ := Set.mem_iUnion₂.mp hz
      exact ⟨p,q,(Finset.mem_filter.mp he).2,hz⟩
  rw [eq]
  apply isClosed_biUnion_finset
  intro e _
  rw [gridLink, Set.uIcc_prod_eq]
  exact isClosed_Icc.prod isClosed_Icc
private theorem grid_neighbor_ne {p q : Site} (h : neighbor p q) : p ≠ q := by
  rintro rfl
  rcases h with h | h | h | h
  · have eq := congrArg Prod.fst h
    change p.1 + 1 = p.1 at eq
    omega
  · have eq := congrArg Prod.snd h
    change p.2 + 1 = p.2 at eq
    omega
  · have eq := congrArg Prod.fst h
    change p.1 + 1 = p.1 at eq
    omega
  · have eq := congrArg Prod.snd h
    change p.2 + 1 = p.2 at eq
    omega
private theorem node_inj {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g) :
    Function.Injective (node f g) :=
  fun _ _ h => Prod.ext (hf.injective (congrArg Prod.fst h)) (hg.injective (congrArg Prod.snd h))
private theorem connected_away {H : Net} {f g : ℤ → ℝ} (hf : StrictMono f)
    (hg : StrictMono g) (draw : Drawing H) (B : Set Site)
    (single : ∀ ⦃u v⦄, u ∈ B → v ∈ B → u = v)
    (conn : IsPreconnected (lines f g H \ (node f g '' B)))
    {p q : Site} (hp : p ∈ support H) (hq : q ∈ support H) (np : p ∉ B) (nq : q ∉ B) :
    Relation.ReflTransGen (fun u v => H u v ∧ u ∉ B ∧ v ∉ B) p q := by
  classical
  let G : Net := fun u v => H u v ∧ u ∉ B ∧ v ∉ B
  let reach := Relation.ReflTransGen G p
  let side (test : Site → Prop) : Net := fun u v =>
    H u v ∧ ∃ a ∈ ({u,v} : Set Site), a ∉ B ∧ test a
  change reach q
  by_contra notReach
  have same {x y u v : Site} (edge : H x y)
      (hu : u ∈ ({x,y} : Set Site)) (hv : v ∈ ({x,y} : Set Site))
      (nu : u ∉ B) (nv : v ∉ B) : reach u ↔ reach v := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rfl
    · exact ⟨fun h => h.tail ⟨edge,nu,nv⟩, fun h => h.tail ⟨draw.sym edge,nv,nu⟩⟩
    · exact ⟨fun h => h.tail ⟨draw.sym edge,nu,nv⟩, fun h => h.tail ⟨edge,nv,nu⟩⟩
    · rfl
  have cover : lines f g H \ (node f g '' B) ⊆
      lines f g (side reach) ∪ lines f g (side fun a => ¬ reach a) := by
    rintro z ⟨⟨x,y,edge,onLink⟩,_⟩
    have good : ∃ a ∈ ({x,y} : Set Site), a ∉ B := by
      by_cases nx : x ∈ B
      · exact ⟨y, Or.inr rfl, fun ny => grid_neighbor_ne (draw.unit edge) (single nx ny)⟩
      · exact ⟨x, Or.inl rfl, nx⟩
    obtain ⟨a, ha, na⟩ := good
    by_cases ca : reach a
    · exact Or.inl ⟨x,y,⟨edge,a,ha,na,ca⟩,onLink⟩
    · exact Or.inr ⟨x,y,⟨edge,a,ha,na,ca⟩,onLink⟩
  have endpoint {x : Site} (hx : x ∈ support H) (nx : x ∉ B)
      (test : Site → Prop) (yes : test x) :
      node f g x ∈ (lines f g H \ (node f g '' B)) ∩ lines f g (side test) := by
    obtain ⟨y, edge⟩ := hx
    refine ⟨⟨⟨x,y,edge,Set.left_mem_uIcc⟩, ?_⟩,
      ⟨x,y,⟨edge,x,Or.inl rfl,nx,yes⟩,Set.left_mem_uIcc⟩⟩
    rintro ⟨v,hv,eq⟩
    exact nx (node_inj hf hg eq ▸ hv)
  obtain ⟨z, hz, left, right⟩ := isPreconnected_closed_iff.mp conn _ _
    (finite_sublines f g draw (fun {_ _} h => h.1)) (finite_sublines f g draw (fun {_ _} h => h.1)) cover
    ⟨_, endpoint hp np reach Relation.ReflTransGen.refl⟩
    ⟨_, endpoint hq nq (fun a => ¬ reach a) notReach⟩
  obtain ⟨x, y, ⟨first, a, ha, na, ra⟩, onFirst⟩ := left
  obtain ⟨u, v, ⟨second, b, hb, nb, rb⟩, onSecond⟩ := right
  rcases grid_links_meet hf hg (draw.unit first) (draw.unit second) onFirst onSecond with eq | meet
  · exact rb ((same first ha (eq.symm ▸ hb) na nb).mp ra)
  · obtain ⟨k, hk, hk', eq⟩ := meet
    have nk : k ∉ B := fun mem => hz.2 ⟨k,mem,eq.symm⟩
    exact rb ((same second hk' hb nk nb).mp ((same first ha hk na nk).mp ra))
theorem lines_connected {H : Net} {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (draw : Drawing H) (conn : IsPreconnected (lines f g H)) : connected H := by
  intro p hp q hq
  have away : IsPreconnected (lines f g H \ (node f g '' (∅ : Set Site))) := by
    simpa using conn
  have path := connected_away hf hg draw (∅ : Set Site) (fun {_ _} h _ => h.elim) away
    hp hq (Set.notMem_empty _) (Set.notMem_empty _)
  exact Relation.ReflTransGen.mono (fun _ _ h => h.1) p q path
theorem lines_robust {H : Net} {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (draw : Drawing H)
    (conn : ∀ v ∈ support H, IsPreconnected (lines f g H \ {node f g v}))
    (net : connected H) : robust H := by
  intro v p hp q hq np nq
  by_cases present : v ∈ support H
  · have away : IsPreconnected (lines f g H \ (node f g '' ({v} : Set Site))) := by
      simpa using conn v present
    have singleton (a b : Site) (ha : a ∈ ({v} : Set Site)) (hb : b ∈ ({v} : Set Site)) :
        a = b := (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm
    exact connected_away hf hg draw {v} (fun {_ _} => singleton _ _) away hp hq np nq
  · refine Relation.ReflTransGen.mono ?_ p q (net p hp q hq)
    intro a b h
    exact ⟨h, (fun eq => present ⟨b,eq ▸ h⟩), (fun eq => present ⟨a,eq ▸ draw.sym h⟩)⟩
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical
open Lax610153.GridIndex Lax610153.PlaneNet
variable {H G : Net} {p q v : Site} {W C D : Finset Site}
theorem second_wall (net : Drawing H) (ro : robust H)
    (third : ∀ p q, ∃ z ∈ support H, z ≠ p ∧ z ≠ q)
    (hit : H p q) : ∃ u, H p u ∧ u ≠ q := by
  obtain ⟨z,mem,diff,diff'⟩ := third p q
  have path := ro q p ⟨q,hit⟩ z mem (grid_no_self (net.unit hit)) diff'
  rcases Relation.ReflTransGen.cases_head path with eq | ⟨u,step,_⟩
  · exact (diff eq.symm).elim
  · exact ⟨u,step.1,step.2.2⟩
theorem wall_shade (net : Drawing H) (ro : robust H)
    (third : ∀ p q, ∃ z ∈ support H, z ≠ p ∧ z ≠ q)
    (hit : H p q) : ∃ T : Finset Site, edge T p q ∧ ∀ x y, edge T x y → H x y := by
  obtain ⟨z,hz,diff⟩ := second_wall net ro third hit
  obtain ⟨F,draw,sub,even,through⟩ := through_pair net ro hit hz diff.symm
  obtain ⟨T,rfl⟩ := fill_even draw even
  exact ⟨T,(through q).mpr (Or.inl rfl),sub⟩
theorem separate_wall (net : Drawing H) (ro : robust H)
    (third : ∀ p q, ∃ z ∈ support H, z ≠ p ∧ z ≠ q)
    (face : chamber H C) (x : Site) :
    (H x (east x) → x ∈ C → south x ∉ C) ∧ (H x (north x) → x ∈ C → west x ∉ C) := by
  constructor
  · intro hit hx hy
    obtain ⟨T,e,sub⟩ := wall_shade net ro third hit
    exact (rim_east T x).mp e (shade_constant face sub hx hy)
  · intro hit hx hy
    obtain ⟨T,e,sub⟩ := wall_shade net ro third hit
    exact (rim_north T x).mp e (shade_constant face sub hx hy)
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open Lax610153.GridIndex Lax610153.PlaneNet
open scoped Classical
theorem wall_avoid {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {H : Net} {C : Finset Site} (net : Drawing H) (ro : robust H)
    (third : ∀ p q, ∃ z ∈ support H, z ≠ p ∧ z ≠ q) (face : chamber H C) :
    Disjoint (lines f g H) (interior (mosaic f g C)) := by
  have horizontal (p : Site) (hit : H p (east p)) (z : Point)
      (on : z ∈ Set.uIcc (node f g p) (node f g (east p)))
      (inside : z ∈ interior (mosaic f g C)) : False := by
    rw [horizontal_edge_eq hf] at on
    have y : z.2 = g p.2 := Set.mem_singleton_iff.mp on.2
    have upper : z ∈ boxSet (square f g p) := by
      refine ⟨on.1,?_⟩
      change g p.2 ≤ z.2 ∧ z.2 ≤ g (p.2+1)
      exact ⟨y.ge,y.le.trans (hg.monotone (by omega))⟩
    have lower : z ∈ boxSet (square f g (south p)) := by
      refine ⟨on.1,?_⟩
      change g (p.2-1) ≤ z.2 ∧ z.2 ≤ g (p.2-1+1)
      rw [y,sub_add_cancel]
      exact ⟨hg.monotone (by omega),le_rfl⟩
    exact (separate_wall net ro third face p).1 hit
      (incident_occupied hf hg inside upper) (incident_occupied hf hg inside lower)
  have vertical (p : Site) (hit : H p (north p)) (z : Point)
      (on : z ∈ Set.uIcc (node f g p) (node f g (north p)))
      (inside : z ∈ interior (mosaic f g C)) : False := by
    rw [vertical_edge_eq hg] at on
    have x : z.1 = f p.1 := Set.mem_singleton_iff.mp on.1
    have right : z ∈ boxSet (square f g p) := by
      refine ⟨?_,on.2⟩
      change f p.1 ≤ z.1 ∧ z.1 ≤ f (p.1+1)
      exact ⟨x.ge,x.le.trans (hf.monotone (by omega))⟩
    have left : z ∈ boxSet (square f g (west p)) := by
      refine ⟨?_,on.2⟩
      change f (p.1-1) ≤ z.1 ∧ z.1 ≤ f (p.1-1+1)
      rw [x,sub_add_cancel]
      exact ⟨hf.monotone (by omega),le_rfl⟩
    exact (separate_wall net ro third face p).2 hit
      (incident_occupied hf hg inside right) (incident_occupied hf hg inside left)
  apply Set.disjoint_left.mpr
  rintro z ⟨p,q,hit,on⟩ inside
  rcases net.unit hit with eastward | northward | westward | southward
  · subst q
    exact horizontal p hit z on inside
  · subst q
    exact vertical p hit z on inside
  · subst p
    rw [Set.uIcc_comm] at on
    exact horizontal q (net.sym hit) z on inside
  · subst p
    rw [Set.uIcc_comm] at on
    exact vertical q (net.sym hit) z on inside
theorem third_vertex {W : Finset Site} {H : Net} (ne : W.Nonempty)
    (sub : ∀ x y, edge W x y → H x y) :
    ∀ p q, ∃ z ∈ support H, z ≠ p ∧ z ≠ q := by
  obtain ⟨x,hx,lowest⟩ := Finset.exists_min_image W Prod.snd ne
  have absent : south x ∉ W := by
    intro hit
    have le := lowest (south x) hit
    change x.2 ≤ x.2-1 at le
    omega
  have first : edge W x (east x) :=
    (rim_east W x).mpr (fun eq => absent (eq.mp hx))
  obtain ⟨u,v,uv,xu,xv⟩ := grid_two W x ⟨east x,first⟩
  have xNeU := grid_no_self (grid_edge_unit xu)
  have xNeV := grid_no_self (grid_edge_unit xv)
  have xIn : x ∈ support H := ⟨u,sub _ _ xu⟩
  have uIn : u ∈ support H := ⟨x,sub _ _ (grid_edge_symm xu)⟩
  have vIn : v ∈ support H := ⟨x,sub _ _ (grid_edge_symm xv)⟩
  intro p q
  by_contra none
  have atEnds (z : Site) (hz : z ∈ support H) : z = p ∨ z = q := by
    by_contra! different
    exact none ⟨z,hz,different⟩
  rcases atEnds x xIn with xp | xq <;> rcases atEnds u uIn with up | uq <;>
    rcases atEnds v vIn with vp | vq <;> grind
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical
open Lax610153.GridIndex Lax610153.PlaneNet
variable {H G : Net} {p q v : Site} {W C D : Finset Site}
variable {T : Finset Site}
def aroundSite (v x : Site) := x = v ∨ x = west v ∨ x = south v ∨ x = south (west v)
theorem rim_occupied {v : Site} (hit : v ∈ support (edge C)) :
    ∃ x ∈ C, aroundSite v x := by
  by_contra empty
  have no (x : Site) (d : aroundSite v x) : x ∉ C := fun hx => empty ⟨x,hx,d⟩
  have a := no v (Or.inl rfl)
  have b := no (west v) (Or.inr (Or.inl rfl))
  have c := no (south v) (Or.inr (Or.inr (Or.inl rfl)))
  have d := no (south (west v)) (Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨u,e⟩ := hit
  rcases grid_neighbor_iff.mp (grid_edge_unit e) with rfl | rfl | rfl | rfl <;>
    simp [a,b,c,d] at e
private theorem propagate_iff {X Y U V R a : Prop}
    (h : (¬(X ↔ Y)) ↔ R ∧ ¬(U ↔ V)) (ok : X ↔ (R ∧ U ↔ a)) : Y ↔ (R ∧ V ↔ a) := by
  by_cases hr : R
  · by_cases hu : U <;> by_cases hv : V <;> simp [hr,hu,hv] at h ok ⊢ <;> tauto
  · simp [hr] at h ok ⊢
    tauto
theorem local_sign {R : Site → Prop} (eq : ∀ x y, edge T x y ↔ R x ∧ edge C x y)
    (v : Site) : ∃ a : Prop, ∀ x, aroundSite v x → (x ∈ T ↔ ((R v ∧ x ∈ C) ↔ a)) := by
  let f (x : Site) := R v ∧ x ∈ C
  let a := (v ∈ T ↔ f v)
  have base : v ∈ T ↔ (f v ↔ a) := by unfold a; tauto
  have step (x y : Site) (h : (¬ (x ∈ T ↔ y ∈ T)) ↔ R v ∧ ¬ (x ∈ C ↔ y ∈ C))
      (ok : x ∈ T ↔ (f x ↔ a)) : y ∈ T ↔ (f y ↔ a) := by
    exact propagate_iff h ok
  have vertical := eq v (north v)
  have horizontal := eq v (east v)
  have other := eq v (west v)
  simp only [rim_north,rim_east,rim_west] at vertical horizontal other
  have w := step _ _ vertical base
  refine ⟨a,?_⟩
  rintro x (rfl | rfl | rfl | rfl)
  · exact base
  · exact w
  · exact step _ _ horizontal base
  · exact step _ _ other w
theorem unoccupied_side (net : Drawing H) (ro : robust H)
    (third : ∀ p q, ∃ z ∈ support H, z ≠ p ∧ z ≠ q)
    (face : chamber H C) (pq : H p q) :
    ∃ x, aroundSite p x ∧ aroundSite q x ∧ x ∉ C := by
  rcases grid_neighbor_iff.mp (net.unit pq) with rfl | rfl | rfl | rfl
  · by_cases hit : p ∈ C
    · refine ⟨south p,Or.inr (Or.inr (Or.inl rfl)),?_,(separate_wall net ro third face p).1 pq hit⟩
      simp [aroundSite,west,south,east]
    exact ⟨p,Or.inl rfl,by simp [aroundSite,east,west],hit⟩
  · have e : H (west p) (east (west p)) := by simpa [east,west] using net.sym pq
    by_cases hit : west p ∈ C
    · exact ⟨south (west p),Or.inr (Or.inr (Or.inr rfl)),Or.inr (Or.inr (Or.inl rfl)),
        (separate_wall net ro third face _).1 e hit⟩
    exact ⟨west p,Or.inr (Or.inl rfl),Or.inl rfl,hit⟩
  · by_cases hit : p ∈ C
    · refine ⟨west p,Or.inr (Or.inl rfl),?_,(separate_wall net ro third face p).2 pq hit⟩
      simp [aroundSite,west,south,north]
    exact ⟨p,Or.inl rfl,by simp [aroundSite,north,south],hit⟩
  · have e : H (south p) (north (south p)) := by simpa [north,south] using net.sym pq
    by_cases hit : south p ∈ C
    · exact ⟨west (south p),Or.inr (Or.inr (Or.inr rfl)),Or.inr (Or.inl rfl),
        (separate_wall net ro third face _).2 e hit⟩
    exact ⟨south p,Or.inr (Or.inr (Or.inl rfl)),Or.inl rfl,hit⟩
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.CellGrid Lax610153.GridIndex Lax610153.PlaneNet
private theorem degree_pattern {a b c d : Prop}
    (nonempty : a ∨ b ∨ c ∨ d) (parity : (a ↔ b) ↔ (c ↔ d))
    (notFour : ¬ (a ∧ b ∧ c ∧ d)) :
    (a ∧ b ∧ ¬ c ∧ ¬ d) ∨ (a ∧ ¬ b ∧ c ∧ ¬ d) ∨ (a ∧ ¬ b ∧ ¬ c ∧ d) ∨
      (¬ a ∧ b ∧ c ∧ ¬ d) ∨ (¬ a ∧ b ∧ ¬ c ∧ d) ∨ (¬ a ∧ ¬ b ∧ c ∧ d) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    simp_all
private theorem even_degree_two {G : Net} (draw : Drawing G) {p : Site}
    (someEdge : p ∈ support G) (parity : evenAt G p)
    (notFour : ¬ (G p (east p) ∧ G p (west p) ∧ G p (north p) ∧ G p (south p))) :
    twoAt G p := by
  have directions (q : Site) : G p q ↔
      (q = east p ∧ G p (east p)) ∨ (q = west p ∧ G p (west p)) ∨
      (q = north p ∧ G p (north p)) ∨ (q = south p ∧ G p (south p)) := by
    constructor
    · intro hit
      rcases grid_neighbor_iff.mp (draw.unit hit) with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, hit⟩
      · exact Or.inr (Or.inl ⟨rfl, hit⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hit⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, hit⟩))
    · rintro (⟨rfl, hit⟩ | ⟨rfl, hit⟩ | ⟨rfl, hit⟩ | ⟨rfl, hit⟩) <;> exact hit
  have nonempty : G p (east p) ∨ G p (west p) ∨ G p (north p) ∨ G p (south p) := by
    obtain ⟨q, hq⟩ := someEdge
    rcases grid_neighbor_iff.mp (draw.unit hq) with rfl | rfl | rfl | rfl
    · exact Or.inl hq
    · exact Or.inr (Or.inl hq)
    · exact Or.inr (Or.inr (Or.inl hq))
    · exact Or.inr (Or.inr (Or.inr hq))
  rcases degree_pattern nonempty parity notFour with
    ⟨he, hw, hn, hs⟩ | ⟨he, hw, hn, hs⟩ | ⟨he, hw, hn, hs⟩ |
    ⟨he, hw, hn, hs⟩ | ⟨he, hw, hn, hs⟩ | ⟨he, hw, hn, hs⟩
  · refine ⟨east p, west p, ?_, fun q => by simp [directions q, he, hw, hn, hs]⟩
    simp [east, west, Prod.ext_iff]
    omega
  · refine ⟨east p, north p, ?_, fun q => by simp [directions q, he, hw, hn, hs]⟩
    simp [east, north, Prod.ext_iff]
  · refine ⟨east p, south p, ?_, fun q => by simp [directions q, he, hw, hn, hs]⟩
    simp [east, south, Prod.ext_iff]
  · refine ⟨west p, north p, ?_, fun q => by simp [directions q, he, hw, hn, hs]⟩
    simp [west, north, Prod.ext_iff]
  · refine ⟨west p, south p, ?_, fun q => by simp [directions q, he, hw, hn, hs]⟩
    simp [west, south, Prod.ext_iff]
  · refine ⟨north p, south p, ?_, fun q => by simp [directions q, he, hw, hn, hs]⟩
    simp [north, south, Prod.ext_iff]
    omega
private theorem double_flip {a b c : Prop} (first : ¬ (a ↔ b)) (second : ¬ (b ↔ c)) :
    a ↔ c := by
  tauto
private theorem flip_mem {a b : Prop} (change : ¬ (a ↔ b)) (absent : ¬ a) : b := by
  tauto
private theorem chamber_not_four {C : Finset Site} {H : Net} (net : Drawing H)
    (ro : robust H) (face : chamber H C) (p : Site) :
    ¬ (edge C p (east p) ∧ edge C p (west p) ∧ edge C p (north p) ∧ edge C p (south p)) := by
  rintro ⟨ec, wc, nc, sc⟩
  have sub := chamber_boundary face net
  have ne : east p ≠ west p := by
    simp [east, west, Prod.ext_iff]
    omega
  obtain ⟨G, drawG, subG, evenG, atP⟩ :=
    through_pair net ro (sub _ _ ec) (sub _ _ wc) ne
  obtain ⟨W, rim⟩ := fill_even drawG evenG
  have subW : ∀ x y, edge W x y → H x y := by simpa only [rim] using subG
  have ew : edge W p (east p) := by
    rw [rim]
    exact (atP _).mpr (Or.inl rfl)
  have nw : ¬ edge W p (north p) := by
    rw [rim, atP]
    simp [east, west, north, Prod.ext_iff]
  have sw : ¬ edge W p (south p) := by
    rw [rim, atP]
    simp [east, west, south, Prod.ext_iff]
  have verticalFlip := (rim_east W p).mp ew
  have upperSame := Classical.not_not.mp ((rim_north W p).not.mp nw)
  have lowerSame := Classical.not_not.mp ((rim_south W p).not.mp sw)
  by_cases inNE : p ∈ C
  · have inSW := (double_flip ((rim_east C p).mp ec) ((rim_south C p).mp sc)).mp inNE
    exact verticalFlip ((shade_constant face subW inNE inSW).trans lowerSame.symm)
  · have inNW := flip_mem ((rim_north C p).mp nc) inNE
    have inSE := flip_mem ((rim_east C p).mp ec) inNE
    exact verticalFlip (upperSame.trans (shade_constant face subW inNW inSE))
theorem chamber_degree {C : Finset Site} {H : Net} (net : Drawing H)
    (ro : robust H) (face : chamber H C) : ∀ p ∈ support (edge C), twoAt (edge C) p := by
  intro p hp
  exact even_degree_two (grid_net C) hp (rim_even C p) (chamber_not_four net ro face p)
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical
open Lax610153.GridIndex Lax610153.PlaneNet
variable {H G : Net} {p q v : Site} {W C D : Finset Site}
theorem fill_component (C : Finset Site) (p : Site) :
    ∃ T : Finset Site, ∀ x y, edge T x y ↔ Relation.ReflTransGen (edge C) p x ∧ edge C x y := by
  let R := Relation.ReflTransGen (edge C) p
  let F : Net := fun x y => R x ∧ edge C x y
  have net : Drawing F := by
    refine ⟨fun {x y} h => ⟨h.1.tail h.2,grid_edge_symm h.2⟩,
      fun h => grid_edge_unit h.2, (grid_net C).fin.subset ?_⟩
    rintro x ⟨y,h⟩
    exact ⟨y,h.2⟩
  have even (x : Site) : evenAt F x := by
    by_cases hit : R x
    · simpa [evenAt,F,hit] using rim_even C x
    · simp [evenAt,F,hit]
  obtain ⟨T,eq⟩ := fill_even net even
  refine ⟨T,fun x y => ?_⟩
  rw [eq]
theorem chamber_boundary_connected (net : Drawing H) (conn : connected H) (ro : robust H)
    (third : ∀ p q, ∃ z ∈ support H, z ≠ p ∧ z ≠ q)
    (face : chamber H C) : connected (edge C) := by
  intro p hp q hq
  let R := Relation.ReflTransGen (edge C) p
  obtain ⟨T,eq⟩ := fill_component C p
  choose a sign using local_sign eq
  have shared (x y : Site) (e : H x y) : a x ↔ a y := by
    obtain ⟨z,zx,zy,off⟩ := unoccupied_side net ro third face e
    have sx := sign x z zx
    have sy := sign y z zy
    simp only [off,and_false,false_iff] at sx sy
    exact not_iff_not.mp (sx.symm.trans sy)
  have sub := chamber_boundary face net
  have lift {v : Site} (hv : v ∈ support (edge C)) : v ∈ support H :=
    hv.imp fun y e => sub _ _ e
  have path := conn p (lift hp) q (lift hq)
  have same : a p ↔ a q := by
    clear hq
    induction path with
    | refl => rfl
    | tail _ e ih => exact ih.trans (shared _ _ e)
  obtain ⟨x,xc,xp⟩ := rim_occupied hp
  obtain ⟨y,yc,yq⟩ := rim_occupied hq
  have inside := shade_constant face (W := T)
    (fun i j h => sub _ _ ((eq _ _).mp h).2) xc yc
  have start := sign p x xp
  have finish := sign q y yq
  have here : R p := .refl
  change R q
  change x ∈ T ↔ (R p ∧ x ∈ C ↔ a p) at start
  change y ∈ T ↔ (R q ∧ y ∈ C ↔ a q) at finish
  simp [xc,here,same] at start
  simp [yc] at finish
  by_contra no
  simp [no] at finish
  exact not_iff_self (finish.symm.trans (inside.symm.trans start))
theorem chamber_cycle (net : Drawing H) (conn : connected H) (ro : robust H)
    (third : ∀ p q, ∃ z ∈ support H, z ≠ p ∧ z ≠ q)
    (face : chamber H C) : cycle (edge C) := by
  refine ⟨grid_net C,?_,chamber_boundary_connected net conn ro third face,
    chamber_degree net ro face⟩
  obtain ⟨x,hx,low⟩ := Finset.exists_min_image C (fun x => x.1) face.1
  have no : west x ∉ C := by
    intro mem
    have le := low _ mem
    simp [west] at le
  exact ⟨x,north x,(rim_north _ _).mpr fun e => no (e.mp hx)⟩
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.CellGrid Lax610153.GridIndex Lax610153.PlaneNet
private theorem uncut_flip {H : Net} {p q : Site} (move : uncut H p q) : uncut H q p := by
  unfold uncut neighbor cross at *
  tauto
private theorem chamber_reverse {H : Net} {p q : Site}
    (path : Relation.ReflTransGen (uncut H) p q) : Relation.ReflTransGen (uncut H) q p := by
  induction path with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ move ih => exact ih.head (uncut_flip move)
private theorem uncut_occupancy {H : Net} {W : Finset Site}
    (part : ∀ p q, edge W p q → H p q) {p q : Site} (move : uncut H p q) :
    p ∈ W ↔ q ∈ W := by
  obtain ⟨adj, forbidden⟩ := move
  by_contra different
  apply forbidden
  rcases adj with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨rfl,part _ _ ((rim_north _ _).mpr
      (by simpa [west,east,iff_comm] using different))⟩
  · exact Or.inr (Or.inl ⟨rfl,part _ _ ((rim_east _ _).mpr
      (by simpa [south,north,iff_comm] using different))⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,part _ _ ((rim_north _ _).mpr
      (by simpa [west,east] using different))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl,part _ _ ((rim_east _ _).mpr
      (by simpa [south,north] using different))⟩))
theorem chamber_cover {H : Net} {W : Finset Site} (_net : Drawing H) (ne : W.Nonempty)
    (part : ∀ p q, edge W p q → H p q) :
    ∃ J : Finset (Finset Site), J.Nonempty ∧ (∀ C ∈ J, C ⊆ W ∧ chamber H C) ∧
      J.biUnion id = W ∧ (J : Set (Finset Site)).PairwiseDisjoint id := by
  classical
  let reach := Relation.ReflTransGen (uncut H)
  let group (p : Site) : Finset Site := W.filter (reach p)
  let J := W.image group
  have start {p : Site} (hp : p ∈ W) : p ∈ group p :=
    Finset.mem_filter.mpr ⟨hp,Relation.ReflTransGen.refl⟩
  have inW {p q : Site} (hq : q ∈ group p) : q ∈ W := (Finset.mem_filter.mp hq).1
  have along {p q : Site} (hq : q ∈ group p) : reach p q := (Finset.mem_filter.mp hq).2
  obtain ⟨p,hp⟩ := ne
  refine ⟨J,⟨group p,Finset.mem_image_of_mem _ hp⟩,?_⟩
  refine ⟨?_,?_,?_⟩
  · intro C hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
    refine ⟨fun _ h => inW h,⟨⟨a,start ha⟩,?_,?_⟩⟩
    · intro u hu v hv
      exact (chamber_reverse (along hu)).trans (along hv)
    · intro u hu v move
      exact Finset.mem_filter.mpr ⟨(uncut_occupancy part move).mp (inW hu),
        (along hu).tail move⟩
  · ext q
    rw [Finset.mem_biUnion]
    refine ⟨?_,fun hq => ⟨group q,Finset.mem_image_of_mem _ hq,start hq⟩⟩
    rintro ⟨C,hC,hq⟩
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hC
    exact inW hq
  · intro C hC D hD neCD
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hD
    refine Finset.disjoint_left.mpr (fun {x} hx hx' => neCD ?_)
    have ab : reach a b := (along hx).trans (chamber_reverse (along hx'))
    have ba : reach b a := chamber_reverse ab
    ext y
    exact ⟨fun hy => Finset.mem_filter.mpr ⟨inW hy,ba.trans (along hy)⟩,
      fun hy => Finset.mem_filter.mpr ⟨inW hy,ab.trans (along hy)⟩⟩
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.LinkChains Lax610153.Detours
private def closedTrace (x : ℕ → Point) (a b : ℕ) : Region :=
  {p | p = x a ∨ ∃ i, a ≤ i ∧ i < b ∧ p ∈ Set.uIcc (x i) (x (i+1))}
private theorem link_preconnected (p q : Point) : IsPreconnected (Set.uIcc p q) := by
  rw [Set.uIcc_prod_eq]
  exact isPreconnected_Icc.prod isPreconnected_Icc
private theorem trace_last (x : ℕ → Point) {a b : ℕ} (h : a ≤ b) :
    x b ∈ closedTrace x a b := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact Or.inl rfl
  · refine Or.inr ⟨b-1, by omega, by omega, ?_⟩
    have eq : b-1+1 = b := by omega
    rw [eq]
    exact Set.right_mem_uIcc
private theorem trace_preconnected (x : ℕ → Point) {a b : ℕ} (h : a ≤ b) :
    IsPreconnected (closedTrace x a b) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero =>
    have eq : closedTrace x a (a+0) = {x a} := by
      ext p
      change (p = x a ∨ ∃ i, a ≤ i ∧ i < a+0 ∧ _) ↔ p = x a
      constructor
      · rintro (rfl | ⟨i,lo,hi,_⟩)
        · rfl
        · omega
      · exact Or.inl
    rw [eq]
    exact isPreconnected_singleton
  | succ k ih =>
    have eq : closedTrace x a (a+(k+1)) =
        closedTrace x a (a+k) ∪ Set.uIcc (x (a+k)) (x (a+k+1)) := by
      ext p
      change (p = x a ∨ ∃ i, a ≤ i ∧ i < a+(k+1) ∧ _) ↔
        (p = x a ∨ ∃ i, a ≤ i ∧ i < a+k ∧ _) ∨ p ∈ Set.uIcc (x (a+k)) (x (a+k+1))
      constructor
      · rintro (rfl | ⟨i,lo,hi,on⟩)
        · exact Or.inl (Or.inl rfl)
        · by_cases e : i = a+k
          · subst i
            exact Or.inr on
          · exact Or.inl (Or.inr ⟨i,lo,by omega,on⟩)
      · rintro ((rfl | ⟨i,lo,hi,on⟩) | on)
        · exact Or.inl rfl
        · exact Or.inr ⟨i,lo,by omega,on⟩
        · exact Or.inr ⟨a+k,by omega,by omega,on⟩
    rw [eq]
    exact (ih (by omega)).union' ⟨x (a+k), trace_last x (by omega), Set.left_mem_uIcc⟩
      (link_preconnected _ _)
private theorem partial_meet {a b w t : Point} (axis : aligned a b)
    (hw : w ∈ Set.uIcc a b) (left : t ∈ Set.uIcc a w) (right : t ∈ Set.uIcc w b) : t = w := by
  have comp : a ≤ b ∨ b ≤ a := by
    rcases axis with hx | hy
    · rcases le_total a.2 b.2 with h | h
      · exact Or.inl ⟨hx.le,h⟩
      · exact Or.inr ⟨hx.ge,h⟩
    · rcases le_total a.1 b.1 with h | h
      · exact Or.inl ⟨h,hy.le⟩
      · exact Or.inr ⟨h,hy.ge⟩
  rcases comp with le | ge
  · rw [Set.uIcc_of_le le] at hw
    rw [Set.uIcc_of_le hw.1] at left
    rw [Set.uIcc_of_le hw.2] at right
    exact le_antisymm left.2 right.1
  · rw [Set.uIcc_of_ge ge] at hw
    rw [Set.uIcc_of_ge hw.2] at left
    rw [Set.uIcc_of_ge hw.1] at right
    exact le_antisymm right.2 left.1
private theorem split_meet {l : ℕ} {x : ℕ → Point} (simple : simpleChain l x)
    {i : ℕ} (hi : i < l) {w : Point} (axis : aligned (x i) (x (i+1)))
    (hw : w ∈ Set.uIcc (x i) (x (i+1))) {t : Point}
    (left : t ∈ closedTrace x 0 i ∪ Set.uIcc (x i) w)
    (right : t ∈ Set.uIcc w (x (i+1)) ∪ closedTrace x (i+1) l) : t = w := by
  have partL := Set.uIcc_subset_uIcc Set.left_mem_uIcc hw
  have partR := Set.uIcc_subset_uIcc hw Set.right_mem_uIcc
  have L : t ∈ Set.uIcc (x i) w ∨ ∃ j < i, t ∈ Set.uIcc (x j) (x (j+1)) := by
    rcases left with (rfl | ⟨j,_,hj,on⟩) | on
    · by_cases eq : i = 0
      · subst i
        exact Or.inl Set.left_mem_uIcc
      · exact Or.inr ⟨0,by omega,Set.left_mem_uIcc⟩
    · exact Or.inr ⟨j,hj,on⟩
    · exact Or.inl on
  have R : t ∈ Set.uIcc w (x (i+1)) ∨
      ∃ j, i < j ∧ j < l ∧ t ∈ Set.uIcc (x j) (x (j+1)) := by
    rcases right with on | (rfl | ⟨j,lo,hi',on⟩)
    · exact Or.inl on
    · exact Or.inl Set.right_mem_uIcc
    · exact Or.inr ⟨j,by omega,hi',on⟩
  rcases L with onL | ⟨j,hj,onL⟩ <;> rcases R with onR | ⟨k,ik,hk,onR⟩
  · exact partial_meet axis hw onL onR
  · obtain ⟨eq,rfl⟩ := simple.2 i k ik hk t (partL onL) onR
    apply partial_meet axis hw onL
    rw [eq]
    exact Set.right_mem_uIcc
  · obtain ⟨_,rfl⟩ := simple.2 j i hj hi t onL (partR onR)
    exact partial_meet axis hw Set.left_mem_uIcc onR
  · obtain ⟨eq,_⟩ := simple.2 j k (by omega) hk t onL onR
    omega
theorem punctured_arc {A K : Region} {m : ℕ} {p q z : Point}
    (a : arc p q m K) (pA : p ∈ A) (qA : q ∈ A) (old : IsPreconnected (A \ {z})) :
    IsPreconnected ((A ∪ K) \ {z}) := by
  obtain ⟨l,_,x,path,simple,start,finish,rfl⟩ := a
  have reachesBase : ∀ w ∈ (A ∪ insert p (trace l x)) \ {z},
      ∃ U : Region, U ⊆ (A ∪ insert p (trace l x)) \ {z} ∧ w ∈ U ∧
        (U ∩ (A \ {z})).Nonempty ∧ IsPreconnected U := by
    intro w hw
    obtain ⟨inUnion,nz⟩ := hw
    have base : ∀ w ∈ A \ {z}, ∃ U : Region, U ⊆ (A ∪ insert p (trace l x)) \ {z} ∧
        w ∈ U ∧ (U ∩ (A \ {z})).Nonempty ∧ IsPreconnected U :=
      fun w inA => ⟨A \ {z}, fun _ h => ⟨Or.inl h.1,h.2⟩,inA,⟨w,inA,inA⟩,old⟩
    rcases inUnion with inA | (rfl | ⟨i,hi,on⟩)
    · exact base _ ⟨inA,nz⟩
    · exact base _ ⟨pA,nz⟩
    have addFull : ∀ j < l, Set.uIcc (x j) (x (j+1)) ⊆ insert p (trace l x) :=
      fun j hj t inL => Or.inr ⟨j,hj,inL⟩
    let L : Region := closedTrace x 0 i ∪ Set.uIcc (x i) w
    let R : Region := Set.uIcc w (x (i+1)) ∪ closedTrace x (i+1) l
    have subL : L ⊆ insert p (trace l x) := by
      rintro t ((rfl | ⟨j,_,hj,inL⟩) | inL)
      · exact Or.inl start
      · exact addFull j (hj.trans hi) inL
      · exact addFull i hi (Set.uIcc_subset_uIcc Set.left_mem_uIcc on inL)
    have subR : R ⊆ insert p (trace l x) := by
      rintro t (inR | (rfl | ⟨j,_,hj,inR⟩))
      · exact addFull i hi (Set.uIcc_subset_uIcc on Set.right_mem_uIcc inR)
      · exact addFull i hi Set.right_mem_uIcc
      · exact addFull j hj inR
    by_cases zL : z ∈ L
    · have zR : z ∉ R := fun h => nz (Set.mem_singleton_iff.mpr
        (split_meet simple hi (path i hi).1 on zL h).symm)
      have qR : q ∈ R := Or.inr (finish ▸ trace_last x (Nat.succ_le_of_lt hi))
      refine ⟨R,fun t ht => ⟨Or.inr (subR ht),fun eq => zR ((Set.mem_singleton_iff.mp eq) ▸ ht)⟩,
        Or.inl Set.left_mem_uIcc,⟨q,qR,qA,?_⟩,?_⟩
      · intro eq
        exact zR ((Set.mem_singleton_iff.mp eq) ▸ qR)
      · exact (link_preconnected _ _).union' ⟨x (i+1),Set.right_mem_uIcc,Or.inl rfl⟩
          (trace_preconnected x (Nat.succ_le_of_lt hi))
    · have pL : p ∈ L := Or.inl (Or.inl start.symm)
      refine ⟨L,fun t ht => ⟨Or.inr (subL ht),fun eq => zL ((Set.mem_singleton_iff.mp eq) ▸ ht)⟩,
        Or.inr Set.right_mem_uIcc,⟨p,pL,pA,?_⟩,?_⟩
      · intro eq
        exact zL ((Set.mem_singleton_iff.mp eq) ▸ pL)
      · exact (trace_preconnected x (Nat.zero_le i)).union'
          ⟨x i,trace_last x (Nat.zero_le i),Set.left_mem_uIcc⟩ (link_preconnected _ _)
  by_cases nonempty : (A \ {z}).Nonempty
  · obtain ⟨b,hb⟩ := nonempty
    apply isPreconnected_of_forall b
    intro w hw
    obtain ⟨U,sub,inU,meet,conn⟩ := reachesBase w hw
    refine ⟨U ∪ (A \ {z}), ?_, Or.inr hb, Or.inl inU, conn.union' meet old⟩
    exact Set.union_subset sub (fun _ h => ⟨Or.inl h.1,h.2⟩)
  · have empty : (A ∪ insert p (trace l x)) \ {z} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨_,_,_,⟨v,_,hv⟩,_⟩ := reachesBase w hw
      exact nonempty ⟨v,hv⟩
    rw [empty]
    exact isPreconnected_empty
theorem punctured_disk {P : Region} (disk : IsDisk P) (z : Point) :
    IsPreconnected (frontier P \ {z}) := by
  obtain ⟨_,γ,cont,wrap,inj,image⟩ := disk
  by_cases hit : z ∈ frontier P
  · obtain ⟨u,hu,eq⟩ := image.symm ▸ hit
    have found : ∃ t ∈ Set.Ico (0 : ℝ) 1, γ t = z := by
      by_cases hu1 : u = 1
      · exact ⟨0,⟨le_rfl,zero_lt_one⟩,wrap.trans (hu1 ▸ eq)⟩
      · exact ⟨u,⟨hu.1,lt_of_le_of_ne hu.2 hu1⟩,eq⟩
    obtain ⟨t,ht,eq⟩ := found
    have unique : ∀ u ∈ Set.Ico (0 : ℝ) 1, γ u = z → u = t :=
      fun _ hu he => inj hu ht (he.trans eq.symm)
    by_cases t0 : t = 0
    · subst t
      have exactImage : frontier P \ {z} = γ '' Set.Ioo 0 1 := by
        rw [← image]
        ext y
        constructor
        · rintro ⟨⟨u,hu,rfl⟩,hy⟩
          refine ⟨u,⟨lt_of_le_of_ne hu.1 ?_,lt_of_le_of_ne hu.2 ?_⟩,rfl⟩
          · intro h
            exact hy (Set.mem_singleton_iff.mpr (h.symm ▸ eq))
          · intro h
            exact hy (Set.mem_singleton_iff.mpr (h.symm ▸ wrap.symm.trans eq))
        · rintro ⟨u,hu,rfl⟩
          refine ⟨⟨u,⟨hu.1.le,hu.2.le⟩,rfl⟩,?_⟩
          intro he
          exact hu.1.ne' (unique u ⟨hu.1.le,hu.2⟩ (Set.mem_singleton_iff.mp he))
      rw [exactImage]
      exact isPreconnected_Ioo.image γ (cont.mono fun _ h => ⟨h.1.le,h.2.le⟩)
    · have tpos : 0 < t := lt_of_le_of_ne ht.1 (fun e => t0 e.symm)
      have startNe : γ 0 ≠ z := fun e => t0 (unique 0 ⟨le_rfl,zero_lt_one⟩ e).symm
      have exactImage : frontier P \ {z} =
          (γ '' Set.Ico 0 t) ∪ (γ '' Set.Ioc t 1) := by
        rw [← image]
        ext y
        constructor
        · rintro ⟨⟨u,hu,rfl⟩,hy⟩
          rcases lt_trichotomy u t with h | rfl | h
          · exact Or.inl ⟨u,⟨hu.1,h⟩,rfl⟩
          · exact (hy (Set.mem_singleton_iff.mpr eq)).elim
          · exact Or.inr ⟨u,⟨h,hu.2⟩,rfl⟩
        · rintro (⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩)
          · refine ⟨⟨u,⟨hu.1,(hu.2.trans ht.2).le⟩,rfl⟩,?_⟩
            intro he
            exact hu.2.ne (unique u ⟨hu.1,hu.2.trans ht.2⟩ (Set.mem_singleton_iff.mp he))
          · refine ⟨⟨u,⟨ht.1.trans hu.1.le,hu.2⟩,rfl⟩,?_⟩
            intro he
            by_cases hu1 : u = 1
            · exact startNe (wrap.trans (hu1 ▸ Set.mem_singleton_iff.mp he))
            · exact hu.1.ne' (unique u ⟨ht.1.trans hu.1.le,lt_of_le_of_ne hu.2 hu1⟩
                (Set.mem_singleton_iff.mp he))
      rw [exactImage]
      exact (isPreconnected_Ico.image γ (cont.mono fun _ h => ⟨h.1,(h.2.trans ht.2).le⟩)).union'
        ⟨γ 0,⟨0,⟨le_rfl,tpos⟩,rfl⟩,⟨1,⟨ht.2,le_rfl⟩,wrap.symm⟩⟩
        (isPreconnected_Ioc.image γ (cont.mono fun _ h => ⟨ht.1.trans h.1.le,h.2⟩))
  · have eq : frontier P \ {z} = frontier P := by
      ext p
      exact ⟨fun h => h.1, fun hp => ⟨hp,fun h => hit ((Set.mem_singleton_iff.mp h) ▸ hp)⟩⟩
    rw [eq,← image]
    exact isPreconnected_Icc.image γ cont
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.CellGrid Lax610153.PlaneNet
private theorem cycle_edge_ne {H : Net} (d : Drawing H) {p q : Site} (e : H p q) : p ≠ q := by
  intro same
  subst q
  rcases d.unit e with eastward | northward | westward | southward
  · have bad := congrArg Prod.fst eastward
    change p.1+1 = p.1 at bad
    omega
  · have bad := congrArg Prod.snd northward
    change p.2+1 = p.2 at bad
    omega
  · have bad := congrArg Prod.fst westward
    change p.1+1 = p.1 at bad
    omega
  · have bad := congrArg Prod.snd southward
    change p.2+1 = p.2 at bad
    omega
private theorem other_neighbor {H : Net} {p q : Site} (degree : twoAt H p) (e : H p q) :
    ∃ r, H p r ∧ r ≠ q := by
  obtain ⟨a,b,ne,exactly⟩ := degree
  rcases (exactly q).mp e with rfl | rfl
  · exact ⟨b,(exactly b).mpr (Or.inr rfl),ne.symm⟩
  · exact ⟨a,(exactly a).mpr (Or.inl rfl),ne⟩
private theorem only_neighbors {H : Net} {p a b z : Site} (degree : twoAt H p)
    (ea : H p a) (eb : H p b) (ne : a ≠ b) (ez : H p z) : z = a ∨ z = b := by
  obtain ⟨x,y,_,exactly⟩ := degree
  obtain ax | ay := (exactly a).mp ea <;> obtain bx | by' := (exactly b).mp eb
  · exact (ne (ax.trans bx.symm)).elim
  · exact ((exactly z).mp ez).imp (fun h => h.trans ax.symm) (fun h => h.trans by'.symm)
  · exact ((exactly z).mp ez).elim (fun h => Or.inr (h.trans bx.symm))
      (fun h => Or.inl (h.trans ay.symm))
  · exact (ne (ay.trans by'.symm)).elim
private theorem cycle_walk {H : Net} (d : Drawing H)
    (degree : ∀ p ∈ support H, twoAt H p) {p q : Site} (start : H p q) :
    ∃ x : ℕ → Site, x 0 = p ∧ (∀ i, H (x i) (x (i+1))) ∧ ∀ i, x (i+2) ≠ x i := by
  classical
  have chooseNeighbor (u v : Site) (edge : H u v) : ∃ w, H v w ∧ w ≠ u :=
    other_neighbor (degree v ⟨u,d.sym edge⟩) (d.sym edge)
  let next (u v : Site) : Site :=
    if edge : H u v then (chooseNeighbor u v edge).choose else u
  have nextGood (u v : Site) (edge : H u v) : H v (next u v) ∧ next u v ≠ u := by
    simpa only [next,dif_pos edge] using (chooseNeighbor u v edge).choose_spec
  let state (i : ℕ) : Site × Site :=
    Nat.rec (p,q) (fun _ st => (st.2,next st.1 st.2)) i
  have adjacent (i : ℕ) : H (state i).1 (state i).2 := by
    induction i with
    | zero => exact start
    | succ i ih => exact (nextGood _ _ ih).1
  let x (i : ℕ) := (state i).1
  exact ⟨x,rfl,adjacent,fun i => (nextGood _ _ (adjacent i)).2⟩
private theorem walk_repeat {H : Net} (d : Drawing H) {x : ℕ → Site}
    (step : ∀ i, H (x i) (x (i+1))) : ∃ j : ℕ, ∃ i < j, x i = x j := by
  classical
  by_contra noRepeat
  have injective : Function.Injective x := by
    intro i j eq
    rcases lt_trichotomy i j with ij | same | ji
    · exact (noRepeat ⟨j,i,ij,eq⟩).elim
    · exact same
    · exact (noRepeat ⟨i,j,ji,eq.symm⟩).elim
  let U := d.fin.toFinset
  have mapped : Set.MapsTo x (↑(Finset.range (U.card+1)) : Set ℕ) (↑U : Set Site) :=
    fun i _ => d.fin.mem_toFinset.mpr ⟨x (i+1),step i⟩
  have contradiction := Finset.card_le_card_of_injOn x mapped injective.injOn
  simp only [Finset.card_range] at contradiction
  omega
theorem order_cycle {H : Net} (cy : cycle H) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ x : ℕ → Site, x n = x 0 ∧ Set.InjOn x (Set.Iio n) ∧
      ∀ p q, H p q ↔ ∃ i < n, (p = x i ∧ q = x (i+1)) ∨ (p = x (i+1) ∧ q = x i) := by
  classical
  obtain ⟨drawing,⟨p,q,edge⟩,connected,degree⟩ := cy
  obtain ⟨x,_,steps,turns⟩ := cycle_walk drawing degree edge
  let repeats (j : ℕ) := ∃ i < j, x i = x j
  have existsRepeat : ∃ j, repeats j := walk_repeat drawing steps
  let n := Nat.find existsRepeat
  obtain ⟨i,hin,returned⟩ := Nat.find_spec existsRepeat
  change i < n at hin
  change x i = x n at returned
  have noEarlier {j : ℕ} (hj : j < n) : ¬ repeats j :=
    fun h => hj.not_ge (Nat.find_min' existsRepeat h)
  have injective : Set.InjOn x (Set.Iio n) := by
    intro j hj k hk eq
    rcases lt_trichotomy j k with jk | same | kj
    · exact (noEarlier hk ⟨j,jk,eq⟩).elim
    · exact same
    · exact (noEarlier hj ⟨k,kj,eq.symm⟩).elim
  have distinct (j : ℕ) : x j ≠ x (j+1) := cycle_edge_ne drawing (steps j)
  have supportX (j : ℕ) : x j ∈ support H := ⟨x (j+1),steps j⟩
  have startIndex : i = 0 := by
    by_contra nonzero
    have prior : i-1+1 = i := by omega
    have nPrior : n-1+1 = n := by omega
    have nextBefore : i+1 < n := by
      apply lt_of_le_of_ne (by omega)
      intro nextEnd
      exact distinct i (returned.trans (congrArg x nextEnd).symm)
    have first : H (x i) (x (i-1)) :=
      drawing.sym (by simpa only [prior] using steps (i-1))
    have after : H (x i) (x (i+1)) := steps i
    have last : H (x i) (x (n-1)) := by
      apply drawing.sym
      rw [returned]
      simpa only [nPrior] using steps (n-1)
    have separated : x (i-1) ≠ x (i+1) := by
      have shifted : i-1+2 = i+1 := by omega
      exact fun eq => turns (i-1) ((congrArg x shifted).trans eq.symm)
    rcases only_neighbors (degree _ (supportX i)) first after separated last with same | same
    · have eq := injective (Set.mem_Iio.mpr (by omega : n-1 < n))
        (Set.mem_Iio.mpr (by omega : i-1 < n)) same
      omega
    · have eq := injective (Set.mem_Iio.mpr (by omega : n-1 < n))
        (show i+1 ∈ Set.Iio n from nextBefore) same
      have closes : i+2 = n := by omega
      exact turns i ((congrArg x closes).trans returned.symm)
  have closed : x n = x 0 := returned.symm.trans (congrArg x startIndex)
  have three : 3 ≤ n := by
    by_contra! small
    have positive : 0 < n := by omega
    have cases : n = 1 ∨ n = 2 := by omega
    rcases cases with one | two
    · exact distinct 0 (closed.symm.trans (congrArg x one))
    · exact turns 0 ((congrArg x two).symm.trans closed)
  have lastIndex : n-1+1 = n := by omega
  have lastStep : H (x (n-1)) (x 0) := by simpa only [lastIndex,closed] using steps (n-1)
  have indexedEdges (j : ℕ) (hj : j < n) (z : Site) (ez : H (x j) z) :
      ∃ k < n, (x j = x k ∧ z = x (k+1)) ∨ (x j = x (k+1) ∧ z = x k) := by
    by_cases first : j = 0
    · subst j
      have distinctEnds : x 1 ≠ x (n-1) := by
        intro eq
        have same := injective (Set.mem_Iio.mpr (by omega : 1 < n))
          (Set.mem_Iio.mpr (by omega : n-1 < n)) eq
        omega
      rcases only_neighbors (degree _ (supportX 0)) (steps 0) (drawing.sym lastStep)
          distinctEnds ez with hz | hz
      · exact ⟨0,by omega,Or.inl ⟨rfl,hz⟩⟩
      · exact ⟨n-1,by omega,Or.inr ⟨by rw [lastIndex,closed],hz⟩⟩
    · have prior : j-1+1 = j := by omega
      have er : H (x j) (x (j-1)) := drawing.sym (by simpa only [prior] using steps (j-1))
      have distinctEnds : x (j-1) ≠ x (j+1) := by
        have shifted : j-1+2 = j+1 := by omega
        exact fun eq => turns (j-1) ((congrArg x shifted).trans eq.symm)
      rcases only_neighbors (degree _ (supportX j)) er (steps j) distinctEnds ez with hz | hz
      · exact ⟨j-1,by omega,Or.inr ⟨by rw [prior],hz⟩⟩
      · exact ⟨j,hj,Or.inl ⟨rfl,hz⟩⟩
  let onCycle (p : Site) := ∃ j < n, x j = p
  have neighborIn {a b : Site} (ha : onCycle a) (e : H a b) : onCycle b := by
    obtain ⟨j,hj,rfl⟩ := ha
    obtain ⟨k,hk,ends⟩ := indexedEdges j hj b e
    rcases ends with ⟨_,hb⟩ | ⟨_,hb⟩
    · by_cases last : k+1 = n
      · exact ⟨0,by omega,closed.symm.trans ((congrArg x last).symm.trans hb.symm)⟩
      · exact ⟨k+1,by omega,hb.symm⟩
    · exact ⟨k,hk,hb.symm⟩
  have component (z : Site) (hz : z ∈ support H) : onCycle z := by
    have path := connected (x 0) (supportX 0) z hz
    induction path with
    | refl => exact ⟨0,by omega,rfl⟩
    | tail _ e ih => exact neighborIn (ih ⟨_,e⟩) e
  refine ⟨n,three,x,closed,injective,fun p q => ?_⟩
  constructor
  · intro edge
    obtain ⟨j,hj,rfl⟩ := component p ⟨q,edge⟩
    exact indexedEdges j hj q edge
  · rintro ⟨j,_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact steps j
    · exact drawing.sym (steps j)
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.CellGrid Lax610153.PlaneNet
open scoped Classical
private def step (d : Bool) (p : Site) : Site := if d then north p else east p
private theorem unit_normal {p q : Site} (adj : neighbor p q) :
    ∃ (a : Site) (d : Bool),
      (p = a ∧ q = step d a) ∨ (q = a ∧ p = step d a) := by
  rcases adj with h | h | h | h
  · exact ⟨p,false,Or.inl ⟨rfl,h.symm⟩⟩
  · exact ⟨p,true,Or.inl ⟨rfl,h.symm⟩⟩
  · exact ⟨q,false,Or.inr ⟨rfl,h.symm⟩⟩
  · exact ⟨q,true,Or.inr ⟨rfl,h.symm⟩⟩
private theorem node_injective_ChainCycle {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g) :
    Function.Injective (node f g) :=
  fun _ _ h => Prod.ext (hf.injective (congrArg Prod.fst h)) (hg.injective (congrArg Prod.snd h))
private theorem step_ne (d : Bool) (p : Site) : p ≠ step d p := by
  cases d
  · intro eq
    have h := congrArg Prod.fst eq
    change p.1 = p.1+1 at h
    omega
  · intro eq
    have h := congrArg Prod.snd eq
    change p.2 = p.2+1 at h
    omega
private theorem unit_edge_nodes {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (d : Bool) {p z : Site} (hit : node f g z ∈ Set.uIcc (node f g p) (node f g (step d p))) :
    z = p ∨ z = step d p := by
  cases d
  · change node f g z ∈ Set.uIcc (node f g p) (node f g (east p)) at hit
    rw [horizontal_edge_eq hf] at hit
    have y : z.2 = p.2 := hg.injective (Set.mem_singleton_iff.mp hit.2)
    have lo : p.1 ≤ z.1 := hf.le_iff_le.mp hit.1.1
    have hi : z.1 ≤ p.1+1 := hf.le_iff_le.mp hit.1.2
    by_cases eq : z.1 = p.1
    · exact Or.inl (Prod.ext eq y)
    · exact Or.inr (Prod.ext (by change z.1 = p.1+1; omega) y)
  · change node f g z ∈ Set.uIcc (node f g p) (node f g (north p)) at hit
    rw [vertical_edge_eq hg] at hit
    have x : z.1 = p.1 := hf.injective (Set.mem_singleton_iff.mp hit.1)
    have lo : p.2 ≤ z.2 := hg.le_iff_le.mp hit.2.1
    have hi : z.2 ≤ p.2+1 := hg.le_iff_le.mp hit.2.2
    by_cases eq : z.2 = p.2
    · exact Or.inl (Prod.ext x eq)
    · exact Or.inr (Prod.ext x (by change z.2 = p.2+1; omega))
private theorem cell_index {f : ℤ → ℝ} (hf : StrictMono f) {i j : ℤ} {x : ℝ}
    (hi : x ∈ Set.Ioo (f i) (f (i+1))) (hj : x ∈ Set.Icc (f j) (f (j+1))) : i = j := by
  rcases lt_trichotomy i j with ij | eq | ji
  · exact (hi.2.not_ge ((hf.monotone (show i+1 ≤ j by omega)).trans hj.1)).elim
  · exact eq
  · exact (hi.1.not_ge (hj.2.trans (hf.monotone (show j+1 ≤ i by omega)))).elim
private theorem unit_intersection {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (d e : Bool) {p q : Site} {z : Point}
    (hp : z ∈ Set.uIcc (node f g p) (node f g (step d p)))
    (hq : z ∈ Set.uIcc (node f g q) (node f g (step e q))) :
    (∃ a, z = node f g a) ∨ (p = q ∧ d = e) := by
  by_cases vertex : ∃ a, z = node f g a
  · exact Or.inl vertex
  right
  cases d <;> cases e
  · change z ∈ Set.uIcc (node f g p) (node f g (east p)) at hp
    change z ∈ Set.uIcc (node f g q) (node f g (east q)) at hq
    rw [horizontal_edge_eq hf] at hp hq
    have pY := Set.mem_singleton_iff.mp hp.2
    have qY := Set.mem_singleton_iff.mp hq.2
    have loose (i : ℤ) : z.1 ≠ f i := fun eq => vertex ⟨(i,p.2),Prod.ext eq pY⟩
    have strict : z.1 ∈ Set.Ioo (f p.1) (f (p.1+1)) :=
      ⟨hp.1.1.lt_of_ne (loose _).symm,hp.1.2.lt_of_ne (loose _)⟩
    exact ⟨Prod.ext (cell_index hf strict hq.1) (hg.injective (pY.symm.trans qY)),rfl⟩
  · change z ∈ Set.uIcc (node f g p) (node f g (east p)) at hp
    change z ∈ Set.uIcc (node f g q) (node f g (north q)) at hq
    rw [horizontal_edge_eq hf] at hp
    rw [vertical_edge_eq hg] at hq
    exact (vertex ⟨(q.1,p.2),Prod.ext (Set.mem_singleton_iff.mp hq.1) (Set.mem_singleton_iff.mp hp.2)⟩).elim
  · change z ∈ Set.uIcc (node f g p) (node f g (north p)) at hp
    change z ∈ Set.uIcc (node f g q) (node f g (east q)) at hq
    rw [vertical_edge_eq hg] at hp
    rw [horizontal_edge_eq hf] at hq
    exact (vertex ⟨(p.1,q.2),Prod.ext (Set.mem_singleton_iff.mp hp.1) (Set.mem_singleton_iff.mp hq.2)⟩).elim
  · change z ∈ Set.uIcc (node f g p) (node f g (north p)) at hp
    change z ∈ Set.uIcc (node f g q) (node f g (north q)) at hq
    rw [vertical_edge_eq hg] at hp hq
    have pX := Set.mem_singleton_iff.mp hp.1
    have qX := Set.mem_singleton_iff.mp hq.1
    have loose (i : ℤ) : z.2 ≠ g i := fun eq => vertex ⟨(p.1,i),Prod.ext pX eq⟩
    have strict : z.2 ∈ Set.Ioo (g p.2) (g (p.2+1)) :=
      ⟨hp.2.1.lt_of_ne (loose _).symm,hp.2.2.lt_of_ne (loose _)⟩
    exact ⟨Prod.ext (hf.injective (pX.symm.trans qX)) (cell_index hg strict hq.2),rfl⟩
private theorem planar_line_coords (p q : Point) (t : ℝ) :
    AffineMap.lineMap p q t = (AffineMap.lineMap p.1 q.1 t,AffineMap.lineMap p.2 q.2 t) := by
  ext <;> simp [AffineMap.lineMap_apply_module']
private theorem scalar_line_image (a b : ℝ) :
    AffineMap.lineMap a b '' Set.Icc (0 : ℝ) 1 = Set.uIcc a b :=
  (segment_eq_image_lineMap ℝ a b).symm.trans (segment_eq_uIcc a b)
private theorem aligned_line_image_ChainCycle {p q : Point} (axis : p.1 = q.1 ∨ p.2 = q.2) :
    AffineMap.lineMap p q '' Set.Icc (0 : ℝ) 1 = Set.uIcc p q := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t,ht,rfl⟩
    rw [planar_line_coords, Set.uIcc_prod_eq]
    exact ⟨scalar_line_image p.1 q.1 ▸ Set.mem_image_of_mem _ ht,
      scalar_line_image p.2 q.2 ▸ Set.mem_image_of_mem _ ht⟩
  · intro z hz
    rw [Set.uIcc_prod_eq] at hz
    rcases axis with vertical | horizontal
    · have fixed : z.1 = p.1 := by simpa [← vertical] using hz.1
      obtain ⟨t,ht,eq⟩ := (Set.mem_image _ _ _).mp ((scalar_line_image p.2 q.2).symm ▸ hz.2)
      exact ⟨t,ht,(planar_line_coords _ _ _).trans (Prod.ext (by simp [← vertical,fixed]) eq)⟩
    · have fixed : z.2 = p.2 := by simpa [← horizontal] using hz.2
      obtain ⟨t,ht,eq⟩ := (Set.mem_image _ _ _).mp ((scalar_line_image p.1 q.1).symm ▸ hz.1)
      exact ⟨t,ht,(planar_line_coords _ _ _).trans (Prod.ext eq (by simp [← horizontal,fixed]))⟩
private theorem unit_line_image {f g : ℤ → ℝ} {p q : Site} (h : neighbor p q) :
    AffineMap.lineMap (node f g p) (node f g q) '' Set.Icc (0 : ℝ) 1 =
      Set.uIcc (node f g p) (node f g q) := by
  apply aligned_line_image_ChainCycle
  rcases h with h | h | h | h
  · subst q
    exact Or.inr rfl
  · subst q
    exact Or.inl rfl
  · subst p
    exact Or.inr rfl
  · subst p
    exact Or.inl rfl
private theorem unit_half_open_left {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {p q : Site} (adj : neighbor p q) {t : ℝ} (ht : t < 1) {a : Site}
    (nodeEq : AffineMap.lineMap (node f g p) (node f g q) t = node f g a)
    (hit : node f g a ∈ Set.uIcc (node f g p) (node f g q)) : a = p := by
  obtain ⟨b,d,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ := unit_normal adj
  · rcases unit_edge_nodes hf hg d hit with eq | eq
    · exact eq
    · exfalso
      rw [eq] at nodeEq
      have ne := (node_injective_ChainCycle hf hg).ne (step_ne d p)
      exact ht.ne (AffineMap.lineMap_eq_right_iff.mp nodeEq |>.resolve_left ne)
  · rw [Set.uIcc_comm] at hit
    rcases unit_edge_nodes hf hg d hit with eq | eq
    · exfalso
      rw [eq] at nodeEq
      have ne := (node_injective_ChainCycle hf hg).ne (step_ne d q).symm
      exact ht.ne (AffineMap.lineMap_eq_right_iff.mp nodeEq |>.resolve_left ne)
    · exact eq
private theorem unit_half_open_intersection {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {p q r s : Site} (pq : neighbor p q) (rs : neighbor r s) {t u : ℝ}
    (ht : t ∈ Set.Ico 0 1) (hu : u ∈ Set.Ico 0 1)
    (same : AffineMap.lineMap (node f g p) (node f g q) t =
      AffineMap.lineMap (node f g r) (node f g s) u) :
    p = r ∨ p = s ∧ q = r := by
  let z := AffineMap.lineMap (node f g p) (node f g q) t
  have left : z ∈ Set.uIcc (node f g p) (node f g q) :=
    unit_line_image pq ▸ Set.mem_image_of_mem _ (show t ∈ Set.Icc 0 1 from ⟨ht.1,ht.2.le⟩)
  have right : z ∈ Set.uIcc (node f g r) (node f g s) := by
    change AffineMap.lineMap (node f g p) (node f g q) t ∈ _
    rw [same, ← unit_line_image rs]
    exact Set.mem_image_of_mem _ ⟨hu.1,hu.2.le⟩
  have overlap : (∃ a, z = node f g a) ∨ p = r ∨ p = s ∧ q = r := by
    obtain ⟨a,d,hA⟩ := unit_normal pq
    obtain ⟨b,e,hB⟩ := unit_normal rs
    have atA : z ∈ Set.uIcc (node f g a) (node f g (step d a)) := by
      rcases hA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact left
      · rwa [Set.uIcc_comm] at left
    have atB : z ∈ Set.uIcc (node f g b) (node f g (step e b)) := by
      rcases hB with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact right
      · rwa [Set.uIcc_comm] at right
    rcases unit_intersection hf hg d e atA atB with hit | ⟨rfl,rfl⟩
    · exact Or.inl hit
    · rcases hA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases hB with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
      · exact Or.inr (Or.inl rfl)
  rcases overlap with ⟨a,atA⟩ | done
  · have lp := unit_half_open_left hf hg pq ht.2 atA (atA ▸ left)
    have rp := unit_half_open_left hf hg rs hu.2 (same.symm.trans atA) (atA ▸ right)
    exact Or.inl (lp.symm.trans rp)
  · exact done
private noncomputable def ramp_ChainCycle (t : ℝ) : ℝ := min (max t 0) 1
private theorem ramp_zero_ChainCycle {t : ℝ} (h : t ≤ 0) : ramp_ChainCycle t = 0 := by
  rw [ramp_ChainCycle,max_eq_right h,min_eq_left zero_le_one]
private theorem ramp_one_ChainCycle {t : ℝ} (h : 1 ≤ t) : ramp_ChainCycle t = 1 := by
  rw [ramp_ChainCycle,min_eq_right (h.trans (le_max_left _ _))]
private theorem ramp_middle_ChainCycle {t : ℝ} (h : t ∈ Set.Icc 0 1) : ramp_ChainCycle t = t := by
  rw [ramp_ChainCycle,max_eq_left h.1,min_eq_left h.2]
private theorem continuous_ramp_ChainCycle : Continuous ramp_ChainCycle :=
  (continuous_id.max continuous_const).min continuous_const
private noncomputable def interp (n : ℕ) (v : ℕ → Point) (t : ℝ) : Point :=
  v 0 + ∑ j ∈ Finset.range n, ramp_ChainCycle (t-(j : ℝ)) • (v (j+1)-v j)
private theorem continuous_interp (n : ℕ) (v : ℕ → Point) : Continuous (interp n v) :=
  continuous_const.add (continuous_finsetSum _ fun _j _ =>
    (continuous_ramp_ChainCycle.comp (continuous_id.sub continuous_const)).smul continuous_const)
private theorem interp_on {n : ℕ} (v : ℕ → Point) {i : ℕ} (hi : i < n) {t : ℝ}
    (atI : t ∈ Set.Icc (i : ℝ) ((i : ℝ)+1)) :
    interp n v t = AffineMap.lineMap (v i) (v (i+1)) (t-(i : ℝ)) := by
  let term (j : ℕ) := ramp_ChainCycle (t-(j : ℝ)) • (v (j+1)-v j)
  have prior : (∑ j ∈ Finset.range i, term j) = v i - v 0 := by
    calc
      _ = ∑ j ∈ Finset.range i, (v (j+1)-v j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have le : (j : ℝ)+1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
        have full := ramp_one_ChainCycle (show 1 ≤ t-(j : ℝ) by linarith [atI.1])
        simp only [term,full,one_smul]
      _ = _ := Finset.sum_range_sub v i
  have after : (∑ j ∈ Finset.range (n-(i+1)), term (i+1+j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have le : (i : ℝ)+1 ≤ ((i+1+j : ℕ) : ℝ) := by
      exact_mod_cast (show i+1 ≤ i+1+j by omega)
    have empty := ramp_zero_ChainCycle (show t-((i+1+j : ℕ) : ℝ) ≤ 0 by linarith [atI.2])
    simp only [term,empty,zero_smul]
  have middle : t-(i : ℝ) ∈ Set.Icc 0 1 := ⟨by linarith [atI.1],by linarith [atI.2]⟩
  have split : i+1+(n-(i+1)) = n := Nat.add_sub_of_le (Nat.succ_le_of_lt hi)
  change v 0 + (∑ j ∈ Finset.range n, term j) = _
  calc
    _ = v 0 + ((∑ j ∈ Finset.range (i+1), term j) +
        ∑ j ∈ Finset.range (n-(i+1)), term (i+1+j)) := by
      rw [← Finset.sum_range_add,split]
    _ = _ := by
      rw [after,add_zero,Finset.sum_range_succ,prior]
      change v 0 + (v i - v 0 + ramp_ChainCycle (t-(i : ℝ)) • (v (i+1)-v i)) = _
      rw [ramp_middle_ChainCycle middle,AffineMap.lineMap_apply_module']
      abel
private theorem time_slot {n : ℕ} {t : ℝ} (h : t ∈ Set.Ico 0 (n : ℝ)) :
    ∃ i < n, t ∈ Set.Ico (i : ℝ) ((i : ℝ)+1) := by
  let A := (Finset.range n).filter fun i : ℕ => (i : ℝ) ≤ t
  have npos : 0 < n := by exact_mod_cast h.1.trans_lt h.2
  have A0 : 0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr npos,by simpa using h.1⟩
  let i := A.max' ⟨0,A0⟩
  obtain ⟨bound,lower⟩ := Finset.mem_filter.mp (A.max'_mem ⟨0,A0⟩)
  have hi := Finset.mem_range.mp bound
  refine ⟨i,hi,lower,?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with short | last
  · by_contra! late
    have cast : ((i+1 : ℕ) : ℝ) ≤ t := by simpa using late
    have next : i+1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr short,cast⟩
    have impossible : i+1 ≤ i := A.le_max' _ next
    omega
  · have eq : (i : ℝ)+1 = (n : ℝ) := by exact_mod_cast last
    rw [eq]
    exact h.2
private theorem time_slot_closed {n : ℕ} (pos : 0 < n) {t : ℝ} (h : t ∈ Set.Icc 0 (n : ℝ)) :
    ∃ i < n, t ∈ Set.Icc (i : ℝ) ((i : ℝ)+1) := by
  rcases h.2.lt_or_eq with below | equal
  · obtain ⟨i,hi,held⟩ := time_slot ⟨h.1,below⟩
    exact ⟨i,hi,held.1,held.2.le⟩
  · have last : n-1 < n := by omega
    have top : ((n-1 : ℕ) : ℝ)+1 = (n : ℝ) := by exact_mod_cast (show n-1+1=n by omega)
    exact ⟨n-1,last,by rw [equal]; exact_mod_cast (Nat.sub_le n 1), by rw [equal,top]⟩
private theorem no_cycle_reverse {n : ℕ} (size : 3 ≤ n) {x : ℕ → Site}
    (ends : x n = x 0) (inj : Set.InjOn x (Set.Iio n))
    {i j : ℕ} (hi : i < n) (hj : j < n) (one : x i = x (j+1)) (two : x (i+1) = x j) : False := by
  have forward {a b : ℕ} (ha : a < n) (hb : b < n) (le : a ≤ b)
      (h₁ : x a = x (b+1)) (h₂ : x (a+1) = x b) : False := by
    have n0 : (0 : ℕ) ∈ Set.Iio n := by change 0 < n; omega
    by_cases last : a+1=n
    · have base : x b = x 0 := h₂.symm.trans (last.symm ▸ ends)
      have atZero := inj hb n0 base
      omega
    · have succ : a+1 ∈ Set.Iio n := by change a+1 < n; omega
      have bEq := inj succ hb h₂
      by_cases final : b+1=n
      · have base : x a = x 0 := h₁.trans (final.symm ▸ ends)
        have atZero := inj ha n0 base
        omega
      · have next : b+1 ∈ Set.Iio n := by change b+1 < n; omega
        have impossible := inj ha next h₁
        omega
  rcases le_total i j with le | le
  · exact forward hi hj le one two
  · exact forward hj hi le two.symm one.symm
theorem cycle_curve {H : Net} {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (cy : cycle H) :
    ∃ γ : ℝ → Point, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = γ 1 ∧
      Set.InjOn γ (Set.Ico 0 1) ∧ γ '' Set.Icc 0 1 = lines f g H := by
  obtain ⟨n,size,x,ends,inj,ordered⟩ := order_cycle cy
  have npos : 0 < n := by omega
  have nposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast npos
  have edgeAt (i : ℕ) (hi : i < n) : H (x i) (x (i+1)) :=
    (ordered _ _).mpr ⟨i,hi,Or.inl ⟨rfl,rfl⟩⟩
  have unit (i : ℕ) (hi : i < n) : neighbor (x i) (x (i+1)) := cy.1.unit (edgeAt i hi)
  let v (i : ℕ) := node f g (x i)
  let γ (t : ℝ) := interp n v ((n : ℝ)*t)
  refine ⟨γ,((continuous_interp n v).comp (continuous_const.mul continuous_id)).continuousOn,?_,?_,?_⟩
  · have start : interp n v 0 = v 0 := by
      rw [interp_on v npos (show (0 : ℝ) ∈ Set.Icc ((0 : ℕ) : ℝ) (((0 : ℕ) : ℝ) + 1) from ⟨by simp,by simp⟩)]
      simp
    have last : n-1+1=n := by omega
    have endTime : (n : ℝ) = ((n-1 : ℕ) : ℝ)+1 := by exact_mod_cast last.symm
    have finish : interp n v n = v n := by
      rw [interp_on v (show n-1<n by omega)
        (show (n : ℝ) ∈ Set.Icc ((n-1 : ℕ) : ℝ) (((n-1 : ℕ) : ℝ)+1) from
          ⟨by exact_mod_cast Nat.sub_le n 1,endTime.le⟩)]
      rw [show (n : ℝ)-((n-1 : ℕ) : ℝ) = 1 by linarith, AffineMap.lineMap_apply_one,last]
    change interp n v ((n : ℝ)*0) = interp n v ((n : ℝ)*1)
    rw [mul_zero,mul_one,start,finish]
    exact congrArg (node f g) ends.symm
  · intro a ha b hb same
    have atA : (n : ℝ)*a ∈ Set.Ico 0 (n : ℝ) :=
      ⟨mul_nonneg nposR.le ha.1, by simpa using mul_lt_mul_of_pos_left ha.2 nposR⟩
    have atB : (n : ℝ)*b ∈ Set.Ico 0 (n : ℝ) :=
      ⟨mul_nonneg nposR.le hb.1, by simpa using mul_lt_mul_of_pos_left hb.2 nposR⟩
    obtain ⟨i,hi,ai⟩ := time_slot atA
    obtain ⟨j,hj,bj⟩ := time_slot atB
    change interp n v ((n : ℝ)*a) = interp n v ((n : ℝ)*b) at same
    rw [interp_on v hi ⟨ai.1,ai.2.le⟩,interp_on v hj ⟨bj.1,bj.2.le⟩] at same
    have iTime : (n : ℝ)*a-(i : ℝ) ∈ Set.Ico 0 1 := ⟨by linarith [ai.1],by linarith [ai.2]⟩
    have jTime : (n : ℝ)*b-(j : ℝ) ∈ Set.Ico 0 1 := ⟨by linarith [bj.1],by linarith [bj.2]⟩
    rcases unit_half_open_intersection hf hg (unit i hi) (unit j hj) iTime jTime same with equal | ⟨rev₁,rev₂⟩
    · have eqI := inj hi hj equal
      subst j
      have distinct : v i ≠ v (i+1) := by
        obtain ⟨p,d,(⟨atI,atNext⟩ | ⟨atNext,atI⟩)⟩ := unit_normal (unit i hi)
        · exact (node_injective_ChainCycle hf hg).ne (by rw [atI,atNext]; exact step_ne d p)
        · exact (node_injective_ChainCycle hf hg).ne (by rw [atI,atNext]; exact (step_ne d p).symm)
      have eqT := AffineMap.lineMap_injective ℝ distinct same
      apply mul_left_cancel₀ nposR.ne'
      linarith
    · exact (no_cycle_reverse size ends inj hi hj rev₁ rev₂).elim
  · apply Set.Subset.antisymm
    · rintro _ ⟨t,ht,rfl⟩
      have atT : (n : ℝ)*t ∈ Set.Icc 0 (n : ℝ) :=
        ⟨mul_nonneg nposR.le ht.1, by simpa using mul_le_mul_of_nonneg_left ht.2 nposR.le⟩
      obtain ⟨i,hi,whereT⟩ := time_slot_closed npos atT
      refine ⟨x i,x (i+1),edgeAt i hi,?_⟩
      change interp n v ((n : ℝ)*t) ∈ _
      rw [interp_on v hi whereT,← unit_line_image (unit i hi)]
      exact Set.mem_image_of_mem _ ⟨by linarith [whereT.1],by linarith [whereT.2]⟩
    · rintro z ⟨p,q,pq,loc⟩
      obtain ⟨i,hi,orientation⟩ := (ordered p q).mp pq
      have on : z ∈ Set.uIcc (node f g (x i)) (node f g (x (i+1))) := by
        rcases orientation with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact loc
        · rwa [Set.uIcc_comm] at loc
      rw [← unit_line_image (unit i hi)] at on
      obtain ⟨u,hu,eq⟩ := on
      have aLe : (i : ℝ)+1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hi)
      have atN : (n : ℝ)*(((i : ℝ)+u)/(n : ℝ)) = (i : ℝ)+u := by
        rw [mul_comm,div_mul_cancel₀ _ nposR.ne']
      refine ⟨((i : ℝ)+u)/(n : ℝ),
        ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hu.1) nposR.le,
          (div_le_one nposR).mpr (by linarith [hu.2])⟩,?_⟩
      change interp n v ((n : ℝ)*(((i : ℝ)+u)/(n : ℝ))) = z
      rw [atN,interp_on v hi (show (i : ℝ)+u ∈ Set.Icc (i : ℝ) ((i : ℝ)+1) from
        ⟨by linarith [hu.1],by linarith [hu.2]⟩),add_sub_cancel_left]
      exact eq
end Lax610153Proofs
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical
open Lax610153.GridIndex Lax610153.PlaneNet
variable {H G : Net} {p q v : Site} {W C D : Finset Site}
variable {f g : ℤ → ℝ} {K A B : Region} {m : ℕ}
open Lax610153.DiskFaces Lax610153.Detours
theorem robust_cut (hf : StrictMono f) (hg : StrictMono g) {P : Region} {a b : Point}
    (disk : IsDisk P) (left : a ∈ frontier P) (right : b ∈ frontier P)
    (cut : arc a b m K) (inside : K ⊆ P)
    (net : Drawing H) (image : lines f g H = frontier P ∪ K) :
    connected H ∧ robust H := by
  have after (z : Point) : IsPreconnected (lines f g H \ {z}) := by
    rw [image]
    exact punctured_arc cut left right (punctured_disk disk z)
  obtain ⟨B,_,enclose⟩ := region_enclosing_box disk.1
  let z : Point := (B.x.hi+1,B.y.hi)
  have out : z ∉ P := by
    intro hz
    have loc : z ∈ boxSet B := interior_subset (enclose hz)
    have bad : B.x.hi+1 ≤ B.x.hi := loc.1.2
    linarith
  have all : lines f g H ⊆ P := by
    rw [image]
    exact Set.union_subset (region_isClosed disk.1).frontier_subset inside
  have removeOutside : lines f g H \ {z} = lines f g H :=
    Set.Subset.antisymm Set.sdiff_subset fun _ h =>
      ⟨h,fun eq => out ((Set.mem_singleton_iff.mp eq) ▸ all h)⟩
  have conn := lines_connected hf hg net (by simpa only [removeOutside] using after z)
  exact ⟨conn,lines_robust hf hg net (fun _ _ => after _) conn⟩
theorem parent_cycle (hf : StrictMono f) (hg : StrictMono g) (ne : W.Nonempty)
    (disk : IsDisk (mosaic f g W)) : cycle (edge W) := by
  obtain ⟨z,hz,_⟩ := third_vertex (H := edge W) ne (fun _ _ h => h) (0,0) (0,0)
  refine ⟨grid_net W,⟨z,hz⟩,lines_connected hf hg (grid_net W) ?_,disk_two hf hg W disk⟩
  obtain ⟨_,γ,cont,_,_,image⟩ := disk
  rw [boundary_lines hf hg,← image]
  exact isPreconnected_Icc.image γ cont
theorem grid_faces (hf : StrictMono f) (hg : StrictMono g) (ne : W.Nonempty)
    (disk : IsDisk (mosaic f g W))
    (a : node f g p ∈ frontier (mosaic f g W)) (b : node f g q ∈ frontier (mosaic f g W))
    (diff : p ≠ q) (draw : Drawing H) (cut : arc (node f g p) (node f g q) m (lines f g H))
    (inside : lines f g H ⊆ mosaic f g W)
    (parity : ∀ v, evenAt H v ↔ v ≠ p ∧ v ≠ q) :
    ∃ J, Faces (mosaic f g W) (lines f g H) (node f g p) (node f g q) J := by
  let G := overlayNet (edge W) H
  have old : ∀ x y, edge W x y → G x y := fun _ _ e => Or.inl e
  have third := third_vertex ne old
  have net : Drawing G := overlay_drawing (grid_net W) draw
  have image : lines f g G = frontier (mosaic f g W) ∪ lines f g H := by
    unfold G
    rw [overlay_lines,boundary_lines hf hg]
  obtain ⟨conn,ro⟩ := robust_cut hf hg disk a b cut inside net image
  obtain ⟨J,existsJ,part,eq,dis⟩ := chamber_cover net ne old
  obtain ⟨j,sub,cover,apart,each⟩ := partition_image hf hg existsJ part eq dis
  refine ⟨_,j,sub,cover,apart,?_,each,?_,?_,?_⟩
  · intro L hl
    obtain ⟨C,hc,rfl⟩ := Finset.mem_image.mp hl
    refine ⟨mosaic_region hf hg C,?_⟩
    rw [← boundary_lines hf hg]
    exact cycle_curve hf hg (chamber_cycle net conn ro third (part C hc).2)
  · intro L hl
    obtain ⟨C,hc,rfl⟩ := Finset.mem_image.mp hl
    rw [← boundary_lines hf hg C, ← image]
    exact lines_mono _ _ (chamber_boundary (part C hc).2 net)
  · intro L hl
    obtain ⟨C,hc,rfl⟩ := Finset.mem_image.mp hl
    exact (wall_avoid hf hg net ro third (part C hc).2).mono_left
      (lines_mono _ _ (fun _ _ h => Or.inr h))
  · intro A B cl cr coverAB meet connectedA connectedB L hl
    obtain ⟨C,hc,rfl⟩ := Finset.mem_image.mp hl
    exact inherited_interval hf hg disk (parent_cycle hf hg ne disk) diff draw inside parity
      (part C hc).1 (part C hc).2 cl cr coverAB meet connectedA connectedB
theorem disk_splitting : DiskSplitting := by
  intro P K a b m disk left right diff cut inside
  obtain ⟨f,g,W,p,q,H,hf,hg,ne,rfl,rfl,rfl,draw,rfl,parity⟩ := arc_grid disk diff cut
  exact grid_faces hf hg ne disk left right (fun eq => diff (congrArg (node f g) eq))
    draw cut inside parity
end Lax610153Proofs

open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions Lax610153Proofs
open OMA.R_e_misr_ptas_R1_H1_R1
theorem OMA.solution : OMA.R_e_misr_ptas_R1_H1_R1.H2 := by
  apply Set.eq_univ_iff_forall.mpr
  intro P
  apply (cutDomains.choose_spec P).mpr
  intro A reg disk h p hp q hq ne n x line simple a b K s
  obtain ⟨⟨k,u,v,w,z,big,covers⟩,path⟩ := h
  have good : IsDisk P := ⟨⟨k,fun i => ⟨⟨u i,v i⟩,⟨w i,z i⟩⟩,big,covers⟩,path⟩
  obtain ⟨J,t⟩ := disk_splitting (m:=n) good hp hq ne ⟨n,le_rfl,x,line,simple,a,b,rfl⟩ s
  refine ⟨J,t.ne,t.sub,t.cover,t.apart,?_,t.conn,t.front,t.avoid,t.inheritSide⟩
  intro C hC
  obtain ⟨⟨l,f,ok,pieces⟩,curve⟩ := t.disks C hC
  exact ⟨⟨l,fun i => (f i).x.lo,fun i => (f i).x.hi,
    fun i => (f i).y.lo,fun i => (f i).y.hi,ok,pieces⟩,curve⟩
