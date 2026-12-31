import OMAReductions.R_e_topp38_compatible_tri_R1_H3_R1
import Mathlib

/-!
Compatible triangulations from coherent radial orders

Let P and Q be two lists of n distinct planar points, each in general position.
In each list the hull indices are exactly those below h, where 3 ≤ h and h + 4 ≤ n.
Suppose there are permutations of the lists with the same set of hull ranks
and with both orders radial. An order is radial if for every 0 < i < j,
the points at ranks 0, i, j make a counterclockwise turn.

In either order a chord from rank i to rank j, with 0 < i < j, is clear if every
intervening point lies strictly to its left. Require the same orders to satisfy
the following condition for every 0 < i < x < y < k. If the chord from i to k
is clear in both lists, the chords from i to y and from x to k cannot be clear
exclusively in opposite lists.

Under these hypotheses there are maximal noncrossing straight-line graphs on
the two lists and a bijection of indices preserving hull membership and faces
in both directions. A face is a triangle of graph edges whose closed convex
hull contains no other point of the list.

Scope
This proves H1. It settles neither H2 nor the full compatible triangulations conjecture.

Credit
O. Aichholzer, F. Aurenhammer, F. Hurtado and H. Krasser stated the conjecture
and proved the case of at most three interior points in Towards compatible
triangulations (2003). Hong Duc Bui, in On existence of a compatible triangulation with the
double circle order type (2025), proved the interleaving criterion
for internal polygon diagonals with distinct endpoints and a transfer result
under visibility graph inclusion (Lemma 6.1 and Propositions 6.1–6.2).
The permutation arguments here adapt lemmas from the parent reduction by kkvirani.
No priority is claimed.

Outline
Join the pivot at rank zero to every other point in each order.
Use determinants to test which chords miss the spoke interiors and which cross.
For a common clear base with intermediate ranks, find a shared split rank
by minimizing the distance between two feasible bounds and using coherence.
Recursively select chords between hull ranks and prove maximality in both drawings.
Characterize faces by ranks and adjacency, then undo the two permutations.
-/

namespace OMA.RadialTri
open OMA.S_e_topp38_compatible_tri

abbrev Pt := ℝ × ℝ
noncomputable def D (x y z : Pt) : ℝ :=
  (y.1-x.1)*(z.2-x.2) - (y.2-x.2)*(z.1-x.1)

variable {n : ℕ} [NeZero n] {p q : Fin n → Pt} {a b c d i j k l : Fin n}

def Radial (p : Fin n → Pt) : Prop :=
  ∀ i j : Fin n, 0 < i → i < j → 0 < D (p 0) (p i) (p j)

def Clear (p : Fin n → Pt) (i j : Fin n) : Prop :=
  0 < i ∧ i < j ∧ ∀ t, i < t → t < j → 0 < D (p i) (p j) (p t)

def Both (p q : Fin n → Pt) (i k : Fin n) : Prop := Clear p i k ∧ Clear q i k

-- On a common base, two interleaving chords cannot be exclusive to opposite drawings.
def Coherent (p q : Fin n → Pt) : Prop :=
  ∀ i x y k, Both p q i k → i < x → x < y → y < k →
    (Clear p i y ∧ Clear q x k → Clear q i y ∨ Clear p x k) ∧
    (Clear q i y ∧ Clear p x k → Clear p i y ∨ Clear q x k)

def Matched (P Q : Fin n → Pt) : Prop :=
  ∃ σ τ : Equiv.Perm (Fin n), Radial (P ∘ σ) ∧ Radial (Q ∘ τ) ∧
    (∀ i, OnHull P (σ i) ↔ OnHull Q (τ i)) ∧
    Coherent (P ∘ σ) (Q ∘ τ)

@[local simp] lemma D1 (x y : Pt) : D x y x = 0 := by simp [D]
@[local simp] lemma D2 (x y : Pt) : D x y y = 0 := by unfold D; ring
lemma flip (x y z : Pt) : D x y z = - D x z y := by unfold D; ring
lemma rot (x y z : Pt) : D x y z = D y z x := by unfold D; ring

lemma mix {r s : ℝ} (h : r + s = 1) (u v x y : Pt) :
    D u v (r • x + s • y) = r * D u v x + s * D u v y := by
  rw [show r = 1-s by linarith]
  simp [D]
  ring

omit [NeZero n] in
lemma nonzero (g : GeneralPosition p) (h : a ≠ b) (u : a ≠ c) (v : b ≠ c) :
    D (p a) (p b) (p c) ≠ 0 := by
  intro hz
  apply g.2 a b c h v u
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p a, p b - p a, fun x hx => ?_⟩
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  unfold D at hz
  by_cases e : (p b).1 - (p a).1 = 0
  · have f : (p b).2 - (p a).2 ≠ 0 := by
      intro f
      exact h (g.1 (Prod.ext (sub_eq_zero.mp e).symm (sub_eq_zero.mp f).symm))
    refine ⟨((p c).2 - (p a).2) / ((p b).2 - (p a).2), ?_⟩
    ext <;> simp [vadd_eq_add] <;> field_simp <;> linarith
  · refine ⟨((p c).1 - (p a).1) / ((p b).1 - (p a).1), ?_⟩
    ext <;> simp [vadd_eq_add] <;> field_simp <;> linarith

lemma half {u v : Pt} {s : Set Pt} (h : ∀ x ∈ s, 0 ≤ D u v x) :
    ∀ x ∈ convexHull ℝ s, 0 ≤ D u v x := by
  suffices convexHull ℝ s ⊆ {x | 0 ≤ D u v x} from fun _ hx => this hx
  apply convexHull_min (show s ⊆ {x | 0 ≤ D u v x} from fun x hx => h x hx)
  intro x hx y hy r t hr ht hrt
  change 0 ≤ D u v _
  rw [mix hrt]
  exact add_nonneg (mul_nonneg hr hx) (mul_nonneg ht hy)

lemma sep {x y u v : Pt} (hx : 0 ≤ D u v x) (hy : 0 ≤ D u v y)
    (e : D u v x ≠ 0 ∨ D u v y ≠ 0) {z : Pt} (hz : z ∈ openSegment ℝ x y) :
    0 < D u v z := by
  obtain ⟨r,s,hr,hs,hrs,rfl⟩ := hz
  rw [mix hrs]
  rcases e with e | e
  · exact add_pos_of_pos_of_nonneg (mul_pos hr (lt_of_le_of_ne hx e.symm)) (mul_nonneg hs.le hy)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hr.le hx) (mul_pos hs (lt_of_le_of_ne hy e.symm))

lemma cut {x y u v : Pt}
    (hu : 0 < D x y u) (hv : D x y v < 0) (hx : D u v x < 0) (hy : 0 < D u v y) :
    ∃ z, z ∈ openSegment ℝ x y ∧ z ∈ openSegment ℝ u v := by
  let t := D x y u - D x y v
  have ht : 0 < t := sub_pos.mpr (hv.trans hu)
  have et : D u v y - D u v x = t := by unfold t D; ring
  refine ⟨(D u v y / t) • x + (-D u v x / t) • y, ⟨_, _, div_pos hy ht,
    div_pos (neg_pos.mpr hx) ht, ?_, rfl⟩, -D x y v / t, D x y u / t,
    div_pos (neg_pos.mpr hv) ht, div_pos hu ht, ?_, ?_⟩
  · rw [← add_div, ← sub_eq_add_neg, et, div_self ht.ne']
  · rw [← add_div, add_comm, ← sub_eq_add_neg, div_self ht.ne']
  · ext <;> simp <;> field_simp <;> unfold D <;> ring

lemma inside {o x y z : Pt} (h : 0 < D o x y) (g : 0 < D o y z)
    (t : 0 < D o x z) (v : 0 < D x z y) :
    ∃ w ∈ segment ℝ x z, y ∈ openSegment ℝ o w := by
  let s := D o y z + D o x y
  have hs : 0 < s := add_pos g h
  have et : D x z y + s = D o x z := by unfold s D; ring
  refine ⟨(D o y z / s) • x + (D o x y / s) • z,
    ⟨_, _, (div_pos g hs).le, (div_pos h hs).le, ?_, rfl⟩,
    D x z y / D o x z, s / D o x z, div_pos v t, div_pos hs t, ?_, ?_⟩
  · rw [← add_div, div_self hs.ne']
  · rw [← add_div, et, div_self t.ne']
  · ext <;> simp <;> field_simp <;> simp only [D] <;> ring

lemma spokeInside (r : Radial p) (e : Clear p i k) (h : i < j) (u : j < k) :
    ∃ w ∈ segment ℝ (p i) (p k), p j ∈ openSegment ℝ (p 0) w :=
  inside (r _ _ e.1 h) (r _ _ (e.1.trans h) u) (r _ _ e.1 e.2.1) (e.2.2 j h u)

lemma atEnd {x y z : Pt} (hz : z ∈ segment ℝ x y) :
    z = x ∨ z = y ∨ z ∈ openSegment ℝ x y := by
  obtain ⟨r,s,hr,hs,hrs,rfl⟩ := hz
  rcases hr.eq_or_lt with e|e
  · right; left; rw [← e, show s = 1 by linarith]; simp
  rcases hs.eq_or_lt with f|f
  · left; rw [← f, show r = 1 by linarith]; simp
  exact Or.inr (Or.inr ⟨_,_,e,f,hrs,rfl⟩)

lemma onLine {x y z : Pt} (h : z ∈ segment ℝ x y) : D x y z = 0 := by
  obtain ⟨r,s,_,_,hrs,rfl⟩ := h
  rw [mix hrs]; simp

omit [NeZero n] in
lemma noPoint (g : GeneralPosition p) (h : i ≠ j)
    (u : p k ∈ segment ℝ (p i) (p j)) : k = i ∨ k = j := by
  by_contra! hn
  exact nonzero g h hn.1.symm hn.2.symm (onLine u)

lemma leftOpen {x y : Pt} (h : x ≠ y) (t : x ∈ openSegment ℝ x y) : False := by
  obtain ⟨r,s,hr,hs,hrs,he⟩ := t
  have hz : s • (y-x) = 0 := by
    rw [show r = 1-s by linarith, sub_smul, one_smul] at he
    rw [smul_sub, sub_eq_zero]
    exact add_left_cancel (a := x - s • x) (by rw [he, sub_add_cancel])
  exact h (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hs.ne')).symm

omit [NeZero n] in
lemma noOpen (g : GeneralPosition p) (h : i ≠ j)
    (u : p k ∈ openSegment ℝ (p i) (p j)) : False := by
  have ne := g.1.ne h
  rcases noPoint g h (openSegment_subset_segment ℝ _ _ u) with rfl|rfl
  · exact leftOpen ne u
  · rw [openSegment_symm] at u; exact leftOpen ne.symm u

def Cross (a b c d : Fin n) : Prop :=
  a < c ∧ c < b ∧ b < d ∨ c < a ∧ a < d ∧ d < b

lemma interleave (r : Radial p) (e : Clear p i k) (f : Clear p j l)
    (u : i < j) (v : j < k) (w : k < l) :
    ∃ z, z ∈ openSegment ℝ (p i) (p k) ∧ z ∈ openSegment ℝ (p j) (p l) := by
  have hj := e.2.2 j u v
  have hk := f.2.2 k v w
  have m := r _ _ f.1 v
  apply cut hj _ _ hk
  · apply neg_of_mul_neg_right _ m.le
    have eq : D (p 0) (p j) (p k) * D (p i) (p k) (p l) =
        -(D (p j) (p l) (p k) * D (p 0) (p i) (p k) +
          D (p i) (p k) (p j) * D (p 0) (p k) (p l)) := by unfold D; ring
    rw [eq]
    exact neg_neg_of_pos (add_pos (mul_pos hk (r _ _ e.1 e.2.1))
      (mul_pos hj (r _ _ (f.1.trans v) w)))
  · apply neg_of_mul_neg_right _ m.le
    have eq : D (p 0) (p j) (p k) * D (p j) (p l) (p i) =
        -(D (p j) (p l) (p k) * D (p 0) (p i) (p j) +
          D (p i) (p k) (p j) * D (p 0) (p j) (p l)) := by unfold D; ring
    rw [eq]
    exact neg_neg_of_pos (add_pos (mul_pos hk (r _ _ e.1 u))
      (mul_pos hj (r _ _ f.1 f.2.1)))

lemma ahead (r : Radial p) (u : 0 < i) (v : i ≤ j) : 0 ≤ D (p 0) (p i) (p j) := by
  rcases v.eq_or_lt with e|e
  · simp [e]
  exact (r _ _ u e).le

lemma behind (r : Radial p) (u : i ≤ j) : D (p 0) (p j) (p i) ≤ 0 := by
  rcases (Fin.zero_le i).eq_or_lt with e|e
  · simp [← e]
  rw [flip]
  exact neg_nonpos.mpr (ahead r e u)

lemma wedge (r : Radial p) (e : Clear p i j) {z : Pt}
    (hz : z ∈ openSegment ℝ (p i) (p j)) :
    (∀ t, 0 < t → t ≤ i → 0 < D (p 0) (p t) z) ∧
    (∀ t, j ≤ t → D (p 0) (p t) z < 0) := by
  constructor
  · intro t ht h
    have f := r t j ht (h.trans_lt e.2.1)
    exact sep (ahead r ht h) f.le (.inr f.ne') hz
  intro t h
  obtain ⟨u,v,hu,hv,hh,rfl⟩ := hz
  rw [mix hh]
  have f : D (p 0) (p t) (p i) < 0 := by
    rw [flip]; exact neg_neg_of_pos (r _ _ e.1 (e.2.1.trans_le h))
  exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hu f)
    (mul_nonpos_of_nonneg_of_nonpos hv.le (behind r h))

lemma spokeSafe (r : Radial p) (e : Clear p i j) (h : 0 < b) {z : Pt}
    (x : z ∈ openSegment ℝ (p 0) (p b)) (y : z ∈ openSegment ℝ (p i) (p j)) : False := by
  have hz := onLine (openSegment_subset_segment ℝ _ _ x)
  by_cases lo : b ≤ i
  · exact ((wedge r e y).1 b h lo).ne' hz
  by_cases hi : j ≤ b
  · exact ((wedge r e y).2 b hi).ne hz
  have f : 0 < D (p i) (p j) (p 0) := by rw [← rot]; exact r _ _ e.1 e.2.1
  exact (sep f.le (e.2.2 b (by omega) (by omega)).le (.inl f.ne') x).ne'
    (onLine (openSegment_subset_segment ℝ _ _ y))

lemma nested (e : Clear p i j) (u : i ≤ k) (v : k < l) (w : l ≤ j)
    (ne : s(i,j) ≠ s(k,l)) {z : Pt} (x : z ∈ openSegment ℝ (p i) (p j))
    (y : z ∈ openSegment ℝ (p k) (p l)) : False := by
  have m : 0 ≤ D (p i) (p j) (p k) := by
    rcases u.eq_or_lt with g|g
    · simp [g]
    exact (e.2.2 _ g (v.trans_le w)).le
  have n' : 0 ≤ D (p i) (p j) (p l) := by
    rcases w.eq_or_lt with g|g
    · simp [g]
    exact (e.2.2 _ (u.trans_lt v) g).le
  refine (sep m n' ?_ y).ne' (onLine (openSegment_subset_segment ℝ _ _ x))
  rcases u.eq_or_lt with g|g
  · exact .inr (e.2.2 _ (u.trans_lt v) (lt_of_le_of_ne w
      (fun f => ne (by rw [g,f])))).ne'
  exact .inl (e.2.2 _ g (v.trans_le w)).ne'

lemma safe (r : Radial p) (e : Clear p i j) (f : Clear p k l)
    (nc : ¬ Cross i j k l) (ne : s(i,j) ≠ s(k,l)) {z : Pt}
    (x : z ∈ openSegment ℝ (p i) (p j)) (y : z ∈ openSegment ℝ (p k) (p l)) : False := by
  by_cases h : j ≤ k
  · exact ((wedge r f y).1 k f.1 le_rfl).not_ge ((wedge r e x).2 k h).le
  by_cases t : l ≤ i
  · exact ((wedge r e x).1 i e.1 le_rfl).not_ge ((wedge r f y).2 i t).le
  unfold Cross at nc
  by_cases u : i ≤ k ∧ l ≤ j
  · exact nested e u.1 f.2.1 u.2 ne x y
  exact nested f (by omega) e.2.1 (by omega) (Ne.symm ne) y x

-- The possible third vertices of a clear base meet every interval [a,b]
-- with clear chords i--a and b--k.
lemma splitClear (g : GeneralPosition p) (r : Radial p) (e : Clear p i k)
    (A : Clear p i a) (B : Clear p b k) (ab : a ≤ b) :
    ∃ j, a ≤ j ∧ j ≤ b ∧ Clear p i j ∧ Clear p j k := by
  let score := fun t => D (p i) (p k) (p t) / D (p 0) (p i) (p t)
  obtain ⟨j,hj,hm⟩ := Finset.exists_min_image (Finset.Icc a b) score
    ⟨a, Finset.mem_Icc.mpr ⟨le_rfl,ab⟩⟩
  obtain ⟨l,f⟩ := Finset.mem_Icc.mp hj
  have u := A.2.1.trans_le l
  have v := f.trans_lt B.2.1
  have m := r _ _ e.1 u
  have h : ∀ t, a ≤ t → t ≤ b → t ≠ j → 0 < D (p i) (p j) (p t) := by
    intro t ha hb hn
    have w := A.2.1.trans_le ha
    have he := (div_le_div_iff₀ m (r _ _ e.1 w)).mp (hm t (Finset.mem_Icc.mpr ⟨ha,hb⟩))
    have eq : D (p 0) (p i) (p k) * D (p i) (p j) (p t) =
        D (p i) (p k) (p t) * D (p 0) (p i) (p j) -
        D (p i) (p k) (p j) * D (p 0) (p i) (p t) := by unfold D; ring
    refine lt_of_le_of_ne ?_ (nonzero g u.ne w.ne hn.symm).symm
    apply nonneg_of_mul_nonneg_right _ (r _ _ e.1 e.2.1)
    rw [eq]
    exact sub_nonneg.mpr he
  have h' : ∀ t, j < t → t ≤ b → 0 < D (p j) (p k) (p t) := by
    intro t y z
    apply pos_of_mul_pos_right _ m.le
    rw [show D (p 0) (p i) (p j) * D (p j) (p k) (p t) =
      D (p 0) (p j) (p k) * D (p i) (p j) (p t) +
      D (p 0) (p j) (p t) * D (p i) (p k) (p j) by unfold D; ring]
    exact add_pos (mul_pos (r _ _ (e.1.trans u) v) (h t (l.trans y.le) z y.ne'))
      (mul_pos (r _ _ (e.1.trans u) y) (e.2.2 _ u v))
  refine ⟨j,l,f,⟨e.1,u,fun t x y => ?_⟩,e.1.trans u,v,fun t x y => ?_⟩
  · rcases le_or_gt a t with z|z
    · exact h t z (y.le.trans f) y.ne
    have w := r _ _ e.1 A.2.1
    apply pos_of_mul_pos_right _ w.le
    rw [show D (p 0) (p i) (p a) * D (p i) (p j) (p t) =
      D (p i) (p a) (p t) * D (p 0) (p i) (p j) +
      D (p i) (p j) (p a) * D (p 0) (p i) (p t) by unfold D; ring]
    have ha : 0 ≤ D (p i) (p j) (p a) := by
      rcases l.eq_or_lt with eq|eq
      · simp [eq]
      exact (h _ le_rfl ab eq.ne).le
    exact add_pos_of_pos_of_nonneg (mul_pos (A.2.2 _ x z) m)
      (mul_nonneg ha (r _ _ e.1 x).le)
  · rcases le_or_gt t b with z|z
    · exact h' t x z
    apply pos_of_mul_pos_right _ (r _ _ B.1 B.2.1).le
    rw [show D (p 0) (p b) (p k) * D (p j) (p k) (p t) =
      D (p b) (p k) (p t) * D (p 0) (p j) (p k) +
      D (p j) (p k) (p b) * D (p 0) (p t) (p k) by unfold D; ring]
    have hb : 0 ≤ D (p j) (p k) (p b) := by
      rcases f.eq_or_lt with eq|eq
      · simp [eq]
      exact (h' _ eq le_rfl).le
    exact add_pos_of_pos_of_nonneg (mul_pos (B.2.2 _ z y) (r _ _ (e.1.trans u) v))
      (mul_nonneg hb (r _ _ (B.1.trans z) y).le)

-- Minimize b - a among shared prefix and suffix chords. Different split
-- vertices would shorten this interval by coherence.
lemma jointSplit (g : GeneralPosition p) (r : Radial p) (g' : GeneralPosition q)
    (s : Radial q) (h : Coherent p q) (e : Both p q i k) (mid : ∃ t, i < t ∧ t < k) :
    ∃ j, Both p q i j ∧ Both p q j k := by
  classical
  have ex : ∃ a b, Both p q i a ∧ Both p q b k ∧ a ≤ b := by
    obtain ⟨t,ht⟩ := mid
    let S := Finset.Ioo i k
    have ne : S.Nonempty := ⟨t,Finset.mem_Ioo.mpr ht⟩
    obtain ⟨a,ha,ma⟩ := Finset.exists_min_image S id ne
    obtain ⟨b,hb,mb⟩ := Finset.exists_max_image S id ne
    have A := (Finset.mem_Ioo.mp ha).1
    have B := Finset.mem_Ioo.mp hb
    have u : ∀ t, i < t → t < a → False :=
      fun t x y => y.not_ge (ma t (Finset.mem_Ioo.mpr ⟨x,y.trans (Finset.mem_Ioo.mp ha).2⟩))
    have v : ∀ t, b < t → t < k → False :=
      fun t x y => x.not_ge (mb t (Finset.mem_Ioo.mpr ⟨B.1.trans x,y⟩))
    refine ⟨a,b,⟨⟨e.1.1,A,?_⟩,⟨e.1.1,A,?_⟩⟩,
      ⟨⟨e.1.1.trans B.1,B.2,?_⟩,⟨e.1.1.trans B.1,B.2,?_⟩⟩,ma b hb⟩
    · exact fun t x y => (u t x y).elim
    · exact fun t x y => (u t x y).elim
    · exact fun t x y => (v t x y).elim
    · exact fun t x y => (v t x y).elim
  obtain ⟨a,b,A,B,ab⟩ := ex
  let S := Finset.univ.filter fun z : Fin n × Fin n =>
    Both p q i z.1 ∧ Both p q z.2 k ∧ z.1 ≤ z.2
  obtain ⟨⟨l,t⟩,hz,m⟩ := Finset.exists_min_image S (fun z => z.2.val-z.1.val)
    ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,A,B,ab⟩⟩
  obtain ⟨L,T,W⟩ := (Finset.mem_filter.mp hz).2
  change Both p q i l at L
  change Both p q t k at T
  change l ≤ t at W
  have ml : ∀ j, Both p q i j → j ≤ t → j ≤ l := by
    intro j y z
    have w := m (j,t) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,T,z⟩)
    dsimp at w; omega
  have mr : ∀ j, Both p q j k → l ≤ j → t ≤ j := by
    intro j y z
    have w := m (l,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,L,y,z⟩)
    dsimp at w; omega
  obtain ⟨x,lx,xt,U,V⟩ := splitClear g r e.1 L.1 T.1 W
  obtain ⟨y,ly,yt,X,Y⟩ := splitClear g' s e.2 L.2 T.2 W
  rcases lt_trichotomy x y with z|rfl|z
  · rcases (h i x y k e U.2.1 z Y.2.1).2 ⟨X,V⟩ with f|f
    · exact (z.not_ge ((ml y ⟨f,X⟩ yt).trans lx)).elim
    · exact (z.not_ge (yt.trans (mr x ⟨V,f⟩ lx))).elim
  · exact ⟨x,⟨U,X⟩,V,Y⟩
  · rcases (h i y x k e X.2.1 z V.2.1).1 ⟨U,Y⟩ with f|f
    · exact (z.not_ge ((ml x ⟨U,f⟩ xt).trans ly)).elim
    · exact (z.not_ge (xt.trans (mr y ⟨f,Y⟩ ly))).elim

def Region (p q : Fin n → Pt) (i j : Fin n) (E : Fin n → Fin n → Prop) : Prop :=
  (∀ a b, E a b → i ≤ a ∧ b ≤ j ∧ Both p q a b) ∧
  (∀ a b c d, E a b → E c d → ¬ Cross a b c d) ∧
  (∀ a b, i ≤ a → a < b → b ≤ j → ¬ E a b → ∃ c d, E c d ∧ Cross a b c d) ∧ E i j

lemma buildRegion (g : GeneralPosition p) (r : Radial p)
    (g' : GeneralPosition q) (s : Radial q) (h : Coherent p q) {i k : Fin n} (e : Both p q i k) :
    ∃ E, Region p q i k E := by
  by_cases mid : ∃ t, i < t ∧ t < k
  · obtain ⟨j,u,v⟩ := jointSplit g r g' s h e mid
    obtain ⟨L,lb,lc,lm,le⟩ := buildRegion g r g' s h u
    obtain ⟨R,rb,rc,rm,re⟩ := buildRegion g r g' s h v
    have hj := u.1.2.1
    have hk := v.1.2.1
    refine ⟨fun a b => (a = i ∧ b = k) ∨ L a b ∨ R a b, ?_, ?_, ?_, .inl ⟨rfl,rfl⟩⟩
    · rintro a b (⟨rfl,rfl⟩|x|x)
      · exact ⟨le_rfl,le_rfl,e⟩
      · exact ⟨(lb _ _ x).1, (lb _ _ x).2.1.trans hk.le, (lb _ _ x).2.2⟩
      · exact ⟨hj.le.trans (rb _ _ x).1, (rb _ _ x).2⟩
    · intro a b c d x y
      have lh : ∀ a b, L a b → i ≤ a ∧ a < b ∧ b ≤ j :=
        fun a b t => ⟨(lb a b t).1, (lb a b t).2.2.1.2.1, (lb a b t).2.1⟩
      have rh : ∀ a b, R a b → j ≤ a ∧ a < b ∧ b ≤ k :=
        fun a b t => ⟨(rb a b t).1, (rb a b t).2.2.1.2.1, (rb a b t).2.1⟩
      rcases x with x|x|x <;> rcases y with y|y|y
      · unfold Cross; omega
      · have := lh c d y
        unfold Cross; omega
      · have := rh c d y
        unfold Cross; omega
      · have := lh a b x
        unfold Cross; omega
      · exact lc _ _ _ _ x y
      · have hx := lh a b x
        have hy := rh c d y
        unfold Cross; omega
      · have := rh a b x
        unfold Cross; omega
      · have hx := rh a b x
        have hy := lh c d y
        unfold Cross; omega
      · exact rc _ _ _ _ x y
    · intro a b ha hab hb hn
      by_cases h : b ≤ j
      · obtain ⟨c,d,x,y⟩ := lm a b ha hab h (fun t => hn (.inr (.inl t)))
        exact ⟨c,d,.inr (.inl x),y⟩
      by_cases f : j ≤ a
      · obtain ⟨c,d,x,y⟩ := rm a b f hab hb (fun t => hn (.inr (.inr t)))
        exact ⟨c,d,.inr (.inr x),y⟩
      rcases ha.eq_or_lt with z|z
      · have t : b ≠ k := fun t => hn (.inl ⟨z.symm,t⟩)
        exact ⟨j,k,.inr (.inr re),.inl ⟨by omega,by omega,by omega⟩⟩
      exact ⟨i,j,.inr (.inl le),.inr ⟨z,by omega,by omega⟩⟩
  · push Not at mid
    refine ⟨fun a b => a = i ∧ b = k, ?_, ?_, ?_, rfl, rfl⟩
    · rintro a b ⟨rfl,rfl⟩; exact ⟨le_rfl,le_rfl,e⟩
    · intro a b c d h t; unfold Cross; omega
    · intro a b ha hab hb hn
      have h1 := mid a
      have h2 := mid b
      exact False.elim (hn ⟨by omega,by omega⟩)
termination_by k.val - i.val
decreasing_by all_goals have hu := u.1.2.1; have hv := v.1.2.1; omega

omit [NeZero n] in
lemma exposed {u v w z : Pt} (h : ∀ t, t ≠ i →
    0 < D u v (p t) ∨ D u v (p t) = 0 ∧ 0 < D w z (p t))
    (hx : D u v (p i) = 0) (hy : D w z (p i) = 0) : OnHull p i := by
  let S := {x | 0 < D u v x ∨ D u v x = 0 ∧ (0 < D w z x ∨ x = p i)}
  have sub : convexHull ℝ (Set.range p) ⊆ S := by
    apply convexHull_min
    · rintro _ ⟨t,rfl⟩
      by_cases e : t = i
      · subst t; exact .inr ⟨hx,.inr rfl⟩
      exact (h t e).imp_right fun a => ⟨a.1,.inl a.2⟩
    intro x a y b r s hr hs ht
    rcases hr.eq_or_lt with e|e
    · rw [← e, show s = 1 by linarith]; simpa using b
    rcases hs.eq_or_lt with f|f
    · rw [← f, show r = 1 by linarith]; simpa using a
    have t : r • x + s • y ∈ openSegment ℝ x y := ⟨_,_,e,f,ht,rfl⟩
    rcases a with a | ⟨a,c⟩ <;> rcases b with b | ⟨b,d⟩
    · exact .inl (sep a.le b.le (.inl a.ne') t)
    · exact .inl (sep a.le b.ge (.inl a.ne') t)
    · exact .inl (sep a.ge b.le (.inr b.ne') t)
    refine .inr ⟨by rw [mix ht,a,b]; simp, ?_⟩
    rcases c with c|rfl <;> rcases d with d|rfl
    · exact .inl (sep c.le d.le (.inl c.ne') t)
    · exact .inl (sep c.le hy.ge (.inl c.ne') t)
    · exact .inl (sep hy.ge d.le (.inr d.ne') t)
    · exact .inr (by rw [← add_smul, ht, one_smul])
  refine ⟨subset_convexHull ℝ _ ⟨i,rfl⟩, ?_⟩
  intro x a y b t
  rcases sub a with a|⟨a,c⟩ <;> rcases sub b with b|⟨b,d⟩
  · exact False.elim ((sep a.le b.le (.inl a.ne') t).ne' hx)
  · exact False.elim ((sep a.le b.ge (.inl a.ne') t).ne' hx)
  · exact False.elim ((sep a.ge b.le (.inr b.ne') t).ne' hx)
  rcases c with c|c
  · have hn : 0 ≤ D w z y := by rcases d with d|rfl; exact d.le; exact hy.ge
    exact False.elim ((sep c.le hn (.inl c.ne') t).ne' hy)
  exact c

lemma interior (g : GeneralPosition p) (r : Radial p) (e : Clear p i j)
    {t : Fin n} (u : i < t) (v : t < j) : ¬ OnHull p t := by
  intro h
  obtain ⟨w,hw,y⟩ := spokeInside r e u v
  have f : ∀ a, p a ∈ convexHull ℝ (Set.range p) :=
    fun a => subset_convexHull ℝ _ ⟨a,rfl⟩
  exact g.1.ne (e.1.trans u).ne (h.2 (f 0)
    ((convex_convexHull ℝ _).segment_subset (f i) (f j) hw) y)

def Gap (p : Fin n → Pt) (i j : Fin n) : Prop :=
  Clear p i j ∧ OnHull p i ∧ OnHull p j

-- A maximal clear interval is supported on a hull edge.
lemma maxGap (g : GeneralPosition p) (r : Radial p) (e : Clear p i j)
    (m : ∀ a b, Clear p a b → a ≤ i → j ≤ b → a = i ∧ b = j) : Gap p i j := by
  classical
  have h := r _ _ e.1 e.2.1
  have hn : ∀ t, 0 ≤ D (p i) (p j) (p t) := by
    intro t
    by_contra! bad
    have ht : 0 < t := by
      apply Fin.pos_iff_ne_zero.mpr
      rintro rfl
      rw [← rot] at bad
      exact h.not_ge bad.le
    by_cases u : j < t
    · let S := Finset.univ.filter fun x => j < x ∧ D (p i) (p j) (p x) < 0
      obtain ⟨b,hb,mb⟩ := Finset.exists_min_image S id ⟨t,by simp [S,u,bad]⟩
      obtain ⟨l,f⟩ := (Finset.mem_filter.mp hb).2
      suffices Clear p i b from l.ne' (m i b this le_rfl l.le).2
      refine ⟨e.1,e.2.1.trans l,fun a y z => ?_⟩
      have ha : 0 ≤ D (p i) (p j) (p a) := by
        rcases lt_trichotomy a j with x|x|x
        · exact (e.2.2 _ y x).le
        · simp [x]
        exact le_of_not_gt fun w => z.not_ge (mb a (by simp [S,x,w]))
      apply pos_of_mul_pos_right _ h.le
      rw [show D (p 0) (p i) (p j) * D (p i) (p b) (p a) =
          D (p i) (p j) (p a) * D (p 0) (p i) (p b) +
          -D (p i) (p j) (p b) * D (p 0) (p i) (p a) by unfold D; ring]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha (r _ _ e.1 (y.trans z)).le)
        (mul_pos (neg_pos.mpr f) (r _ _ e.1 y))
    have v : t < i := by
      by_contra! le
      rcases le.eq_or_lt with eq|eq
      · simp [eq] at bad
      rcases (le_of_not_gt u).eq_or_lt with x|x
      · simp [x] at bad
      exact (e.2.2 t eq x).not_ge bad.le
    let S := Finset.univ.filter fun x => 0 < x ∧ x < i ∧ D (p i) (p j) (p x) < 0
    obtain ⟨a,ha,ma⟩ := Finset.exists_max_image S id ⟨t,by simp [S,ht,v,bad]⟩
    obtain ⟨k,l,f⟩ := (Finset.mem_filter.mp ha).2
    suffices Clear p a j from l.ne (m a j this l.le le_rfl).1
    refine ⟨k,l.trans e.2.1,fun b y z => ?_⟩
    have hb : 0 ≤ D (p i) (p j) (p b) := by
      rcases lt_trichotomy i b with x|x|x
      · exact (e.2.2 _ x z).le
      · simp [x]
      exact le_of_not_gt fun w => y.not_ge (ma b (by simp [S,k.trans y,x,w]))
    apply pos_of_mul_pos_right _ h.le
    rw [show D (p 0) (p i) (p j) * D (p a) (p j) (p b) =
        D (p i) (p j) (p b) * D (p 0) (p a) (p j) +
        -D (p i) (p j) (p a) * D (p 0) (p b) (p j) by unfold D; ring]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hb (r _ _ k (y.trans z)).le)
      (mul_pos (neg_pos.mpr f) (r _ _ (k.trans y) z))
  refine ⟨e, exposed ?_ (D1 (p i) (p j)) (D2 (p 0) (p i)),
    exposed ?_ (D2 (p i) (p j)) (D1 (p j) (p 0))⟩
  · intro t ht
    by_cases z : t = j
    · subst t; exact .inr ⟨D2 _ _,h⟩
    exact .inl (lt_of_le_of_ne (hn t) (nonzero g e.2.1.ne ht.symm (Ne.symm z)).symm)
  · intro t ht
    by_cases z : t = i
    · subst t; exact .inr ⟨D1 _ _,by rw [rot]; exact h⟩
    exact .inl (lt_of_le_of_ne (hn t) (nonzero g e.2.1.ne (Ne.symm z) ht.symm).symm)

lemma cover (g : GeneralPosition p) (r : Radial p) (s : Radial q) (g' : GeneralPosition q)
    (h : ∀ t, OnHull p t → OnHull q t) (e : Clear q i j) :
    ∃ a b, Gap p a b ∧ a ≤ i ∧ j ≤ b := by
  classical
  obtain ⟨t,ht,mt⟩ := Finset.exists_min_image (Finset.Ioc i j) id
    ⟨j,Finset.mem_Ioc.mpr ⟨e.2.1,le_rfl⟩⟩
  obtain ⟨l,u⟩ := Finset.mem_Ioc.mp ht
  have y : Clear p i t :=
    ⟨e.1,l,fun a x z => False.elim (z.not_ge (mt a (Finset.mem_Ioc.mpr ⟨x,z.le.trans u⟩)))⟩
  let F := Finset.univ.filter fun z : Fin n × Fin n =>
    Clear p z.1 z.2 ∧ z.1 ≤ i ∧ t ≤ z.2
  obtain ⟨⟨a,b⟩,hab,m⟩ := Finset.exists_max_image F (fun z => z.2.val-z.1.val)
    ⟨(i,t),Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,le_rfl,le_rfl⟩⟩
  obtain ⟨f,v,w⟩ := (Finset.mem_filter.mp hab).2
  have gap : Gap p a b := by
    apply maxGap g r f
    intro c d he hc hd
    have z := m (c,d) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,hc.trans v,w.trans hd⟩)
    have lt := f.2.1
    dsimp at z lt hc hd ⊢
    omega
  refine ⟨a,b,gap,v,le_of_not_gt fun bad => ?_⟩
  exact interior g' s e (l.trans_le w) bad (h b gap.2.2)

def Ready (p : Fin n → Pt) (E : Fin n → Fin n → Prop) : Prop :=
  (∀ i j, E i j → Clear p i j) ∧
  (∀ a b c d, E a b → E c d → ¬ Cross a b c d) ∧
  ∀ a b, Clear p a b → ¬ E a b → ∃ c d, E c d ∧ Cross a b c d

lemma common (g : GeneralPosition p) (r : Radial p) (g' : GeneralPosition q) (s : Radial q)
    (h : ∀ i, OnHull p i ↔ OnHull q i) (coh : Coherent p q) :
    ∃ E, Ready p E ∧ Ready q E := by
  classical
  have reg : ∀ a b, Gap p a b → ∃ E, Region p q a b E :=
    fun a b e => by
      obtain ⟨i,j,f,x,y⟩ := cover g' s r g (fun i => (h i).mpr) e.1
      have lt := e.1.2.1
      have ha : i = a := x.eq_or_lt.resolve_right fun z =>
        interior g' s f.1 z (lt.trans_le y) ((h a).mp e.2.1)
      have hb : b = j := y.eq_or_lt.resolve_right fun z =>
        interior g' s f.1 (x.trans_lt lt) z ((h b).mp e.2.2)
      subst i j
      exact buildRegion g r g' s coh ⟨e.1,f.1⟩
  let L := fun a b (e : Gap p a b) => Classical.choose (reg a b e)
  have H : ∀ a b (e : Gap p a b), Region p q a b (L a b e) :=
    fun a b e => Classical.choose_spec (reg a b e)
  let E := fun i j => ∃ a b, ∃ e : Gap p a b, L a b e i j
  have sub : ∀ i j, E i j → Both p q i j := by
    rintro i j ⟨a,b,e,x⟩
    exact ((H a b e).1 i j x).2.2
  have nc : ∀ i j k l, E i j → E k l → ¬ Cross i j k l := by
    rintro i j k l ⟨a,b,e,x⟩ ⟨c,d,f,y⟩ cr
    obtain ⟨u,v,_⟩ := (H a b e).1 i j x
    obtain ⟨w,z,_⟩ := (H c d f).1 k l y
    have m {z : Fin n} := interior g r e.1 (t := z)
    have t {z : Fin n} := interior g r f.1 (t := z)
    have ab := e.1.2.1
    have cd := f.1.2.1
    have ha : a = c := by
      rcases lt_trichotomy a c with k|k|k
      · exact False.elim (m k (by unfold Cross at cr; omega) f.2.1)
      · exact k
      · exact False.elim (t k (by unfold Cross at cr; omega) e.2.1)
    have hb : b = d := by
      rcases lt_trichotomy b d with k|k|k
      · exact False.elim (t (by omega) k e.2.2)
      · exact k
      · exact False.elim (m (by omega) k f.2.2)
    subst c d
    exact (H a b e).2.1 i j k l x y cr
  have mx (w : Fin n → Pt) (gw : GeneralPosition w) (rw' : Radial w)
      (hw : ∀ i, OnHull p i → OnHull w i) :
      ∀ i j, Clear w i j → ¬ E i j → ∃ c d, E c d ∧ Cross i j c d := by
    intro i j f ne
    obtain ⟨a,b,e,u,v⟩ := cover g r rw' gw hw f
    obtain ⟨c,d,x,y⟩ := (H a b e).2.2.1 i j u f.2.1 v fun x => ne ⟨a,b,e,x⟩
    exact ⟨c,d,⟨a,b,e,x⟩,y⟩
  exact ⟨E,⟨fun i j y => (sub i j y).1,nc,mx p g r (fun _ => id)⟩,
    fun i j y => (sub i j y).2,nc,mx q g' s (fun i => (h i).mp)⟩

variable {E : Fin n → Fin n → Prop} {G : SimpleGraph (Fin n)}

def fan (E : Fin n → Fin n → Prop) : SimpleGraph (Fin n) where
  Adj i j := i < j ∧ (i = 0 ∨ E i j) ∨ j < i ∧ (j = 0 ∨ E j i)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun i => by simp⟩

lemma chord (h : (fan E).Adj i j) (u : 0 < i) (v : i < j) : E i j := by
  rcases h with h|h
  · exact h.2.resolve_left u.ne'
  exact False.elim (v.not_ge h.1.le)

lemma sortEdge {z : Pt} (h : (fan E).Adj a b) (x : z ∈ openSegment ℝ (p a) (p b)) :
    ∃ i j, i < j ∧ (i = 0 ∨ E i j) ∧ s(a,b) = s(i,j) ∧ z ∈ openSegment ℝ (p i) (p j) := by
  rcases h with h|h
  · exact ⟨a,b,h.1,h.2,rfl,x⟩
  exact ⟨b,a,h.1,h.2,Sym2.eq_swap,by rw [openSegment_symm]; exact x⟩

lemma plane (g : GeneralPosition p) (r : Radial p) (H : Ready p E) :
    IsPlaneDrawing (fan E) p := by
  refine ⟨g.1,fun u v w h a b x => (noPoint g h.ne x).elim a b,?_⟩
  intro a b c d u v ne z hz
  obtain ⟨x,y⟩ := hz
  have ends : ∀ {i j : Fin n}, i ≠ j → z ∈ segment ℝ (p i) (p j) →
      (∃ t, z = p t) → z ∈ ({p i,p j} : Set Pt) := by
    rintro i j h e ⟨t,rfl⟩
    rcases noPoint g h e with rfl|rfl <;> simp
  by_cases ex : ∃ t, z = p t
  · exact ⟨ends u.ne x ex,ends v.ne y ex⟩
  exfalso
  obtain ⟨i,j,ij,e,eq,x⟩ := sortEdge u
    (((atEnd x).resolve_left (fun h => ex ⟨a,h⟩)).resolve_left fun h => ex ⟨b,h⟩)
  obtain ⟨k,l,kl,f,eq',y⟩ := sortEdge v
    (((atEnd y).resolve_left (fun h => ex ⟨c,h⟩)).resolve_left fun h => ex ⟨d,h⟩)
  rw [eq,eq'] at ne
  rcases e with rfl|e <;> rcases f with rfl|f
  · have q := onLine (openSegment_subset_segment ℝ _ _ y)
    obtain ⟨a,b,ha,hb,t,rfl⟩ := x
    rw [mix t,D1,mul_zero,zero_add] at q
    exact nonzero g kl.ne ij.ne (fun h => ne (by rw [h])) ((mul_eq_zero.mp q).resolve_left hb.ne')
  · exact spokeSafe r (H.1 _ _ f) ij x y
  · exact spokeSafe r (H.1 _ _ e) kl y x
  · exact safe r (H.1 _ _ e) (H.1 _ _ f) (H.2.1 _ _ _ _ e f) ne x y

omit [NeZero n] in
lemma forbid (g : GeneralPosition p) (d : IsPlaneDrawing G p) (e : G.Adj i j) (f : G.Adj k l)
    (ne : s(i,j) ≠ s(k,l))
    (h : ∃ z, z ∈ openSegment ℝ (p i) (p j) ∧ z ∈ openSegment ℝ (p k) (p l)) : False := by
  obtain ⟨z,x,y⟩ := h
  have hz := (d.2.2 i j k l e f ne
    ⟨openSegment_subset_segment ℝ _ _ x,openSegment_subset_segment ℝ _ _ y⟩).1
  rcases hz with rfl|rfl <;> exact noOpen g e.ne x

lemma maximal (g : GeneralPosition p) (r : Radial p) (H : Ready p E)
    (draw : IsPlaneDrawing G p) (sub : fan E ≤ G) (h : G.Adj i j) (lt : i < j) :
    (fan E).Adj i j := by
  refine Or.inl ⟨lt, or_iff_not_imp_left.mpr fun hi => ?_⟩
  have u := Fin.pos_iff_ne_zero.mpr hi
  have e : Clear p i j := by
    refine ⟨u,lt,fun k l m => ?_⟩
    rcases lt_or_gt_of_ne (nonzero g lt.ne l.ne m.ne') with v|v
    · have sp : G.Adj 0 k := sub (Or.inl ⟨u.trans l,.inl rfl⟩)
      have z : 0 < D (p i) (p j) (p 0) := by rw [← rot]; exact r _ _ u lt
      exact False.elim (forbid g draw h sp (by intro eq; rw [Sym2.eq_iff] at eq; omega)
        (cut z v (by rw [flip]; exact neg_neg_of_pos (r _ _ u l)) (r _ _ (u.trans l) m)))
    exact v
  by_contra hn
  obtain ⟨k,l,x,y⟩ := H.2.2 i j e hn
  have f := H.1 k l x
  have adj : G.Adj k l := sub (Or.inl ⟨f.2.1,.inr x⟩)
  rcases y with ⟨a,b,c⟩|⟨a,b,c⟩
  · exact forbid g draw h adj (by intro eq; rw [Sym2.eq_iff] at eq; omega) (interleave r e f a b c)
  · exact forbid g draw adj h (by intro eq; rw [Sym2.eq_iff] at eq; omega) (interleave r f e a b c)

lemma triangulate (g : GeneralPosition p) (r : Radial p) (H : Ready p E) :
    IsTriangulation p (fan E) := by
  refine ⟨plane g r H,fun i j ne nedge h => ?_⟩
  have a : (fan E ⊔ SimpleGraph.edge i j).Adj i j :=
    (SimpleGraph.sup_adj _ _ _ _).mpr (.inr ((SimpleGraph.edge_adj _ _ _ _).mpr
      ⟨.inl ⟨rfl,rfl⟩,ne⟩))
  rcases lt_or_gt_of_ne ne with t|t
  · exact nedge (maximal g r H h le_sup_left a t)
  exact nedge (maximal g r H h le_sup_left a.symm t).symm

lemma reverseD (x y z : Pt) : D y x z = -D x y z := by unfold D; ring

lemma inThree {x y z u v t : Pt} (h : t ∈ convexHull ℝ ({x,y,z} : Set Pt))
    (a : 0 ≤ D u v x) (b : 0 ≤ D u v y) (c : 0 ≤ D u v z) : 0 ≤ D u v t := by
  refine half ?_ t h
  rintro w (rfl|rfl|rfl)
  · exact a
  · exact b
  · exact c

-- Among triangles with all sides present, the only nonempty ones have
-- the pivot and two nonconsecutive ranks.
lemma sortedFace (r : Radial p) (H : Ready p E) (x : a < b) (y : b < c)
    (ab : (fan E).Adj a b) (bc : (fan E).Adj b c) (ac : (fan E).Adj a c) :
    Face p (fan E) a b c ↔ (a = 0 → ∀ t, b < t → t < c → False) := by
  have hb := (Fin.zero_le a).trans_lt x
  have e := H.1 b c (chord bc hb y)
  constructor
  · rintro ⟨_,_,_,h⟩ rfl t l u
    obtain ⟨w,hw,hz⟩ := spokeInside r e l u
    apply h t (hb.trans l).ne' l.ne' u.ne
    have h0 : p 0 ∈ convexHull ℝ ({p 0,p b,p c} : Set Pt) := subset_convexHull ℝ _ (by simp)
    exact (convex_convexHull ℝ _).segment_subset h0
      (segment_subset_convexHull (by simp) (by simp) hw) (openSegment_subset_segment ℝ _ _ hz)
  intro z
  refine ⟨ab,bc,ac,fun t ta tb tc ht => ?_⟩
  have hi : t < c := by
    by_contra! h
    have bad := inThree (u := p c) (v := p 0) ht
      (by rw [reverseD]; exact neg_nonneg.mpr (behind r (x.trans y).le))
      (by rw [reverseD]; exact neg_nonneg.mpr (behind r y.le)) (by simp)
    rw [reverseD] at bad
    exact (r _ _ (hb.trans y) (lt_of_le_of_ne h tc.symm)).not_ge (neg_nonneg.mp bad)
  by_cases ha : a = 0
  · subst a
    apply z rfl t _ hi
    by_contra! h
    have bad := inThree (u := p 0) (v := p b) ht (by simp) (by simp) (r _ _ hb y).le
    rw [flip] at bad
    exact (r _ _ (Fin.pos_iff_ne_zero.mpr ta) (lt_of_le_of_ne h tb)).not_ge (neg_nonneg.mp bad)
  have lo := Fin.pos_iff_ne_zero.mpr ha
  have m := (H.1 _ _ (chord ac lo (x.trans y))).2.2 b x y
  have n1 := inThree (u := p b) (v := p a) ht (by simp) (by simp)
    (by rw [rot]; exact m.le)
  rw [reverseD] at n1
  have tn : 0 < t := by
    apply Fin.pos_iff_ne_zero.mpr
    rintro rfl
    rw [← rot] at n1
    exact (r _ _ lo x).not_ge (neg_nonneg.mp n1)
  have lt : a < t := by
    by_contra! h
    have bad := inThree (u := p 0) (v := p a) ht (by simp) (r _ _ lo x).le
      (r _ _ lo (x.trans y)).le
    rw [flip] at bad
    exact (r _ _ tn (lt_of_le_of_ne h ta)).not_ge (neg_nonneg.mp bad)
  rcases lt_or_gt_of_ne tb with h|h
  · exact ((H.1 _ _ (chord ab lo x)).2.2 t lt h).not_ge (neg_nonneg.mp n1)
  have n2 := inThree (u := p c) (v := p b) ht (by rw [rot,rot]; exact m.le) (by simp) (by simp)
  rw [reverseD] at n2
  exact (e.2.2 _ h hi).not_ge (neg_nonneg.mp n2)

omit [NeZero n] in
lemma swap12 : Face p G a b c ↔ Face p G b a c := by
  unfold Face
  rw [Set.insert_comm (p a) (p b)]
  exact ⟨fun ⟨x,y,z,t⟩ => ⟨x.symm,z,y,fun i u v => t i v u⟩,
         fun ⟨x,y,z,t⟩ => ⟨x.symm,z,y,fun i u v => t i v u⟩⟩

omit [NeZero n] in
lemma swap23 : Face p G a b c ↔ Face p G a c b := by
  unfold Face
  rw [Set.pair_comm (p b) (p c)]
  exact ⟨fun ⟨x,y,z,t⟩ => ⟨z,y.symm,x,fun i u v w => t i u w v⟩,
         fun ⟨x,y,z,t⟩ => ⟨z,y.symm,x,fun i u v w => t i u w v⟩⟩

lemma moveFace (r : Radial p) (s : Radial q) (H : Ready p E) (K : Ready q E)
    (h : Face p (fan E) a b c) : Face q (fan E) a b c := by
  have sorted {i j k : Fin n} (x : i < j) (y : j < k) (t : Face p (fan E) i j k) :
      Face q (fan E) i j k :=
    (sortedFace s K x y t.1 t.2.1 t.2.2.1).mpr
      ((sortedFace r H x y t.1 t.2.1 t.2.2.1).mp t)
  have orderedPair {i j k : Fin n} (x : i < j) (t : Face p (fan E) i j k) :
      Face q (fan E) i j k := by
    rcases lt_or_gt_of_ne t.2.1.ne with y|y
    · exact sorted x y t
    rcases lt_or_gt_of_ne t.2.2.1.ne with z|z
    · exact swap23.mpr (sorted z y (swap23.mp t))
    exact swap23.mpr (swap12.mpr (sorted z x (swap12.mp (swap23.mp t))))
  rcases lt_or_gt_of_ne h.1.ne with x|x
  · exact orderedPair x h
  exact swap12.mpr (orderedPair x (swap12.mp h))

-- Permutation lemmas adapted from the supplied R1 by @kkvirani.
private lemma generalPosition_comp_perm {n : ℕ} {P : Fin n → ℝ × ℝ} (σ : Equiv.Perm (Fin n))
    (hP : GeneralPosition P) : GeneralPosition (P ∘ σ) := by
  refine ⟨hP.1.comp σ.injective, fun i j k hij hjk hik => ?_⟩
  exact hP.2 (σ i) (σ j) (σ k) (σ.injective.ne hij) (σ.injective.ne hjk) (σ.injective.ne hik)

private lemma range_comp_perm {n : ℕ} (P : Fin n → ℝ × ℝ) (σ : Equiv.Perm (Fin n)) :
    Set.range (P ∘ σ) = Set.range P := by
  rw [Set.range_comp, σ.range_eq_univ, Set.image_univ]

private lemma onHull_comp_perm {n : ℕ} (P : Fin n → ℝ × ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    OnHull (P ∘ σ) i ↔ OnHull P (σ i) := by
  simp only [OnHull, Function.comp_apply, range_comp_perm]

private lemma pullPlane {n : ℕ} {P : Fin n → Pt} {G : SimpleGraph (Fin n)}
    (σ : Equiv.Perm (Fin n)) (h : IsPlaneDrawing G P) : IsPlaneDrawing (G.comap σ) (P ∘ σ) := by
  refine ⟨h.1.comp σ.injective, ?_, ?_⟩
  · intro u v w huv hwu hwv
    exact h.2.1 (σ u) (σ v) (σ w) huv (σ.injective.ne hwu) (σ.injective.ne hwv)
  · intro u v x y huv hxy hne
    apply h.2.2 (σ u) (σ v) (σ x) (σ y) huv hxy
    intro heq
    apply hne
    simpa using congrArg (Sym2.map σ.symm) heq

private lemma pullTri {n : ℕ} {P : Fin n → Pt} {G : SimpleGraph (Fin n)}
    (σ : Equiv.Perm (Fin n)) (h : IsTriangulation P G) :
    IsTriangulation (P ∘ σ) (G.comap σ) := by
  refine ⟨pullPlane σ h.1, fun u v ne hn ha => ?_⟩
  have x := pullPlane σ.symm ha
  have ep : (P ∘ σ) ∘ σ.symm = P := by funext a; simp
  have eg : (G.comap σ ⊔ SimpleGraph.edge u v).comap σ.symm =
      G ⊔ SimpleGraph.edge (σ u) (σ v) := by
    ext a b
    simp [SimpleGraph.edge_adj, Equiv.symm_apply_eq]
  rw [ep,eg] at x
  exact h.2 (σ u) (σ v) (σ.injective.ne ne) hn x

private lemma face_comap_perm {n : ℕ} {P : Fin n → ℝ × ℝ} {G : SimpleGraph (Fin n)}
    (σ : Equiv.Perm (Fin n)) (a b c : Fin n) :
    Face (P ∘ σ) (G.comap σ) a b c ↔ Face P G (σ a) (σ b) (σ c) := by
  unfold Face
  simp only [SimpleGraph.comap_adj, Function.comp_apply]
  constructor
  · rintro ⟨hab, hbc, hac, hemp⟩
    refine ⟨hab, hbc, hac, fun i hia hib hic => ?_⟩
    have := hemp (σ.symm i) (fun h => hia (by simpa using congrArg σ h))
      (fun h => hib (by simpa using congrArg σ h))
      (fun h => hic (by simpa using congrArg σ h))
    simpa using this
  · rintro ⟨hab, hbc, hac, hemp⟩
    exact ⟨hab, hbc, hac, fun i hia hib hic =>
      hemp (σ i) (σ.injective.ne hia) (σ.injective.ne hib) (σ.injective.ne hic)⟩

def Compatible {n : ℕ} (P Q : Fin n → Pt) : Prop :=
  ∃ (G H : SimpleGraph (Fin n)) (φ : Equiv.Perm (Fin n)), IsTriangulation P G ∧
    IsTriangulation Q H ∧ (∀ a b c, Face P G a b c ↔ Face Q H (φ a) (φ b) (φ c)) ∧
    ∀ i, OnHull P i ↔ OnHull Q (φ i)

theorem transfer (g : GeneralPosition p) (g' : GeneralPosition q)
    (h : Matched p q) : Compatible p q := by
  obtain ⟨σ,τ,r,s,hull,coh⟩ := h
  have hh : ∀ i, OnHull (p ∘ σ) i ↔ OnHull (q ∘ τ) i := by
    intro i
    rw [onHull_comp_perm, onHull_comp_perm, hull]
  have u := generalPosition_comp_perm σ g
  have v := generalPosition_comp_perm τ g'
  obtain ⟨E,H,K⟩ := common u r v s hh coh
  have ep : p ∘ σ ∘ σ.symm = p := by funext i; simp
  have eq : q ∘ τ ∘ τ.symm = q := by funext i; simp
  have A := pullTri σ.symm (triangulate u r H)
  have B := pullTri τ.symm (triangulate v s K)
  rw [Function.comp_assoc,ep] at A
  rw [Function.comp_assoc,eq] at B
  refine ⟨_,_,σ.symm.trans τ,A,B,fun a b c => ?_,fun i => ?_⟩
  · have f := face_comap_perm (P := p ∘ σ) (G := fan E) σ.symm a b c
    have t := face_comap_perm (P := q ∘ τ) (G := fan E) τ.symm
      (τ (σ.symm a)) (τ (σ.symm b)) (τ (σ.symm c))
    rw [Function.comp_assoc,ep] at f
    rw [Function.comp_assoc,eq,τ.symm_apply_apply,τ.symm_apply_apply,τ.symm_apply_apply] at t
    exact f.trans (Iff.trans ⟨fun x => moveFace r s H K x,fun x => moveFace s r K H x⟩ t.symm)
  · simpa using hull (σ.symm i)

theorem radialCompatibility : OMA.R_e_topp38_compatible_tri_R1_H3_R1.H1 := by
  intro n h P Q lo hi gP gQ _ _ matched
  let inst : NeZero n := ⟨by omega⟩
  exact transfer gP gQ matched

end OMA.RadialTri

theorem OMA.solution : OMA.R_e_topp38_compatible_tri_R1_H3_R1.H1 := OMA.RadialTri.radialCompatibility
