import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

-- Conditional reduction of wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H3.R1.H2.
-- Credit: @William7743, Apache 2.0.
-- Original statement by @Hennyrick. Parent reduction and normalization from
-- @William7743 #401028. The Alexander–Whitney boundary computation follows
-- #400019 and #402838, with the conventions of #398122 and #400540.

/-!
# Divisor cuts of isotropic middle classes

This reduces the second step of #401028 to four open inputs.

* H1 asks for nonzero rational homology in degree two on projective space.
* H2 is a relative cup product test for a projective pair W ⊆ Z. The
  inclusion of Z minus W contracts in Y. The other row kills cycles on W.
  One expects to use a neighborhood retraction of W and excision.
* H3 is smooth diagonal realization for one small supported cycle.
* H4 is the primitive Hodge–Riemann sign on arbitrary smooth diagonal
  cycles. It allows any rational top generator, so the common sign is
  chosen after that generator. There is no support hypothesis in H4.

The divisor comes from separating a projective two-cycle from boundaries.
Choosing one row of the avoiding system in SmallSupport gives the dimension
drop. On the affine complement, the normalized lifts of the projectors
give an explicit contraction, even for singular Z. The relative test and
linear separation now put the cap in the required smaller support space.

The two caps in the problem use opposite orders of the middle and divisor
rows. On a simplex the homotopy inserts the closed two-row on consecutive
triples and evaluates the other row after deleting the middle vertex. Two
distinct deletions cancel off the diagonal. The tetrahedron identity
leaves precisely the two end faces. Pairing this formula against arbitrary
closed rows, including degree zero, gives equality modulo boundaries on X.
This is proved here on continuous singular chains with no subdivision or
smoothness assumption. A smooth representative is needed only at the
primitive sign step. No inverse Lefschetz correspondence is used.
-/

noncomputable section
namespace Route03.CutOrder
open OMA.S_wp_hodge_conjecture Function Module Submodule
open scoped Classical BigOperators

variable {E : Type} [TopologicalSpace E] {n p : ℕ}

lemma triangles (f : Fin (n+1) → Fin n → ℚ) :
    (∑ i, ∑ j, f i j) = ∑ i : Fin n, ∑ j : Fin n,
      if i ≤ j then f i.castSucc j + f j.succ i else 0 := by
  let a (i : Fin (n+1)) (j : Fin n) := if i.val ≤ j.val then f i j else 0
  let b (i : Fin (n+1)) (j : Fin n) := if j.val < i.val then f i j else 0
  have h (i : Fin (n+1)) (j : Fin n) : f i j = a i j + b i j := by
    simp only [a,b]
    split_ifs <;> first | omega | simp
  have first : (∑ j, b 0 j) = 0 := by simp [b]
  have last : (∑ j, a (Fin.last n) j) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp [a,not_le.mpr j.isLt]
  calc
    _ = (∑ i, ∑ j, a i j) + ∑ i, ∑ j, b i j := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h i j))
    _ = (∑ i : Fin n, ∑ j, a i.castSucc j) + ∑ i : Fin n, ∑ j, b i.succ j := by
      rw [Fin.sum_univ_castSucc (fun i => ∑ j, a i j),last,add_zero,
        Fin.sum_univ_succ (fun i => ∑ j, b i j),first,zero_add]
    _ = _ := by
      rw [Finset.sum_comm (f := fun i j => b (Fin.succ i) j),← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [a,b,Fin.val_castSucc,Fin.val_succ, Nat.lt_succ_iff,Fin.le_def]
      split <;> simp

lemma skip_val (a : Fin (n+1)) (x : Fin n) :
    (a.succAbove x).val = if x.val < a.val then x.val else x.val+1 := by
  simp only [Fin.succAbove,Fin.lt_def,Fin.val_castSucc]
  split <;> rfl

lemma double_face (s : Simplex (n+2) E) (i j : Fin (n+2)) (ij : i ≤ j) :
    simplexFace (simplexFace s i.castSucc) j =
      simplexFace (simplexFace s j.succ) i := by
  have e : i.castSucc.succAbove ∘ j.succAbove = j.succ.succAbove ∘ i.succAbove := by
    funext t
    apply Fin.ext
    simp only [comp_apply,skip_val, Fin.val_castSucc,Fin.val_succ]
    split_ifs <;> omega
  apply ContinuousMap.ext
  intro t
  exact (congrArg s (_root_.stdSimplex.map_comp_apply _ _ _)).trans
    ((congrArg (fun z => s (_root_.stdSimplex.map z t)) e).trans
    (congrArg s (_root_.stdSimplex.map_comp_apply _ _ _)).symm)

lemma boundary_one (s : Simplex (n+1) E) :
    boundary n (Finsupp.single s 1) =
      ∑ i, (-1:ℚ)^i.val • Finsupp.single (simplexFace s i) 1 := by
  simp only [boundary,Finsupp.linearCombination_single,one_smul,
    Finsupp.smul_single,smul_eq_mul,mul_one]

lemma scale_face {l : ℕ} (s : Simplex (n+1) E) (d : Fin (n+2))
    (i : Fin (l+1) → Fin (n+1)) (j : Fin (l+1) → Fin (n+2))
    (e : ∀ v, (d.succAbove (i v)).val = (j v).val) :
    (simplexFace s d).comp ⟨_root_.stdSimplex.map i, _root_.stdSimplex.continuous_map i⟩ =
    s.comp ⟨_root_.stdSimplex.map j, _root_.stdSimplex.continuous_map j⟩ := by
  have eq : d.succAbove ∘ i = j := funext fun w => Fin.ext (e w)
  apply ContinuousMap.ext
  intro t
  exact (congrArg s (_root_.stdSimplex.map_comp_apply i d.succAbove t)).trans
    (congrArg (fun z => s (_root_.stdSimplex.map z t)) eq)

set_option maxHeartbeats 1200000 in
lemma distant (s : Simplex (n+2) E) (h : Simplex 2 E → ℚ) (i j : Fin (n+2)) (ij : i < j) :
  let W : ∀ m : ℕ, Simplex m E → Fin (m+1) → ℚ := fun m z i =>
    if a : 0 < i.val ∧ i.val < m then
      h (z.comp ⟨_root_.stdSimplex.map
        (fun t : Fin 3 => (⟨i.val-1+t.val,by omega⟩ : Fin (m+1))),
        _root_.stdSimplex.continuous_map _⟩) else 0
  W _ s i.castSucc = W _ (simplexFace s j.succ) i ∧
    W _ (simplexFace s i.castSucc) j = W _ s j.succ := by
  intro W
  constructor
  · by_cases e : 0 < i.val
    · simp only [W,Fin.val_castSucc,dif_pos (show 0 < i.val ∧ i.val < n+2 by omega),
        dif_pos (show 0 < i.val ∧ i.val < n+1 by omega)]
      apply congrArg h
      symm
      apply scale_face
      intro v
      simp only [skip_val,Fin.val_succ,Fin.val_castSucc]
      split <;> omega
    · simp only [W,Fin.val_castSucc,dif_neg (show ¬(0 < i.val ∧ i.val < n+2) by omega),
        dif_neg (show ¬(0 < i.val ∧ i.val < n+1) by omega)]
  · by_cases e : j.val < n+1
    · simp only [W,Fin.val_succ,dif_pos (show 0 < j.val ∧ j.val < n+1 by omega),
        dif_pos (show 0 < j.val+1 ∧ j.val+1 < n+2 by omega)]
      apply congrArg h
      apply scale_face
      intro v
      simp only [skip_val,Fin.val_succ,Fin.val_castSucc]
      split <;> omega
    · simp only [W,Fin.val_succ,dif_neg (show ¬(0 < j.val ∧ j.val < n+1) by omega),
        dif_neg (show ¬(0 < j.val+1 ∧ j.val+1 < n+2) by omega)]

lemma tetra (s : Simplex n E) (h : Simplex 2 E → ℚ)
    (a b c d : Fin 3 → Fin (n+1)) (q : Fin 4 → Fin (n+1))
    (ha : ∀ w, (a w).val = (q ((0 : Fin 4).succAbove w)).val)
    (hb : ∀ w, (b w).val = (q ((1 : Fin 4).succAbove w)).val)
    (hc : ∀ w, (c w).val = (q ((2 : Fin 4).succAbove w)).val)
    (hd : ∀ w, (d w).val = (q ((3 : Fin 4).succAbove w)).val)
    (z : ∀ t : Simplex 3 E, (∀ x, ∃ y, t x = s y) →
      (∑ l, (-1:ℚ)^l.val * h (simplexFace t l)) = 0) :
    h (s.comp ⟨_root_.stdSimplex.map a,_root_.stdSimplex.continuous_map a⟩) -
    h (s.comp ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩) +
    h (s.comp ⟨_root_.stdSimplex.map c,_root_.stdSimplex.continuous_map c⟩) -
    h (s.comp ⟨_root_.stdSimplex.map d,_root_.stdSimplex.continuous_map d⟩) = 0 := by
  let T : Simplex 3 E := s.comp ⟨_root_.stdSimplex.map q, _root_.stdSimplex.continuous_map q⟩
  have e (w : Fin 3 → Fin (n+1)) (l : Fin 4)
      (hw : ∀ u, (w u).val = (q (l.succAbove u)).val) :
      s.comp ⟨_root_.stdSimplex.map w,_root_.stdSimplex.continuous_map w⟩ = simplexFace T l := by
    have eq : w = q ∘ l.succAbove := funext fun u => Fin.ext (hw u)
    rw [eq]
    exact ContinuousMap.ext (fun t => congrArg s (_root_.stdSimplex.map_comp_apply _ _ _).symm)
  rw [e _ _ ha,e _ _ hb,e _ _ hc,e _ _ hd]
  have v := z T (fun x => ⟨_root_.stdSimplex.map q x,rfl⟩)
  rw [Fin.sum_univ_four] at v
  change (-1:ℚ)^0 * h (simplexFace T 0) + (-1:ℚ)^1 * h (simplexFace T 1) +
    (-1:ℚ)^2 * h (simplexFace T 2) + (-1:ℚ)^3 * h (simplexFace T 3) = 0 at v
  linear_combination v

lemma lift_step (s : Simplex (n+1) E) (d : Fin (n+2)) (v : Fin 3 → Fin (n+1)) :
    (simplexFace s d).comp ⟨_root_.stdSimplex.map v,_root_.stdSimplex.continuous_map v⟩ =
    s.comp ⟨_root_.stdSimplex.map (d.succAbove ∘ v),_root_.stdSimplex.continuous_map _⟩ :=
  scale_face s d _ _ (fun _ => rfl)

set_option maxHeartbeats 1000000 in
lemma neighbors (s : Simplex (n+2) E) (h : Simplex 2 E → ℚ)
    (z : ∀ t : Simplex 3 E, (∀ x, ∃ y, t x = s y) →
      (∑ l, (-1:ℚ)^l.val * h (simplexFace t l)) = 0)
    (i : Fin (n+2)) :
  let W : ∀ m : ℕ, Simplex m E → Fin (m+1) → ℚ := fun m z i =>
    if a : 0 < i.val ∧ i.val < m then
      h (z.comp ⟨_root_.stdSimplex.map
        (fun t : Fin 3 => (⟨i.val-1+t.val,by omega⟩ : Fin (m+1))),
        _root_.stdSimplex.continuous_map _⟩) else 0
  W _ s i.succ - W _ (simplexFace s i.castSucc) i +
    W _ (simplexFace s i.succ) i - W _ s i.castSucc =
     (if i = 0 then h (s.comp ⟨_root_.stdSimplex.map (fun a : Fin 3 => (⟨a.val,by omega⟩ : Fin (n+3))),
        _root_.stdSimplex.continuous_map _⟩) else 0) -
     (if i = Fin.last (n+1) then h (s.comp ⟨_root_.stdSimplex.map (fun a : Fin 3 => (⟨n+a.val,by omega⟩ : Fin (n+3))),
        _root_.stdSimplex.continuous_map _⟩) else 0) := by
  intro W
  by_cases a : i=0
  · subst i
    have p : (0 : Fin (n+2)) ≠ Fin.last (n+1) := by simp
    simp [W,p,show 1 < n+2 by omega]
  by_cases b : i=Fin.last (n+1)
  · subst i
    simp only [W,Fin.val_succ,Fin.val_last,Fin.val_castSucc,
      dif_neg (show ¬(0 < n+1+1 ∧ n+1+1 < n+2) by omega),
      dif_neg (show ¬(0 < n+1 ∧ n+1 < n+1) by omega),
      dif_pos (show 0 < n+1 ∧ n+1 < n+2 by omega),
      if_neg a,if_pos rfl,sub_zero,add_zero]
    rfl
  have q : i.val < n+1 := by
    have e : i.val ≠ n+1 := fun e => b (Fin.ext e)
    omega
  have p : 0 < i.val := by
    have e : i.val ≠ 0 := fun e => a (Fin.ext e)
    omega
  simp only [W,Fin.val_succ,Fin.val_castSucc,
    dif_pos (show 0 < i.val+1 ∧ i.val+1 < n+2 by omega),
    dif_pos (show 0 < i.val ∧ i.val < n+1 by omega),
    dif_pos (show 0 < i.val ∧ i.val < n+2 by omega),
    if_neg a, if_neg b,sub_zero]
  let r : Fin 3 → Fin (n+2) := fun t => ⟨i.val-1+t.val, by omega⟩
  rw [lift_step s i.castSucc r,lift_step s i.succ r]
  let Q : Fin 4 → Fin (n+3) := fun w => ⟨i.val-1+w.val,by omega⟩
  refine tetra s h _ _ _ _ Q ?_ ?_ ?_ ?_ z
  all_goals
    intro w
    simp only [r,Q,skip_val,comp_apply,Fin.val_castSucc,Fin.val_succ]
    norm_num <;> (try split_ifs) <;> omega

lemma two_faces (s : Simplex (n+2) E) (a : Fin (n+3)) (b : Fin (n+2))
    (Q : Fin (n+1) → Fin (n+3))
    (eq : ∀ i, (a.succAbove (b.succAbove i)).val = (Q i).val) :
    simplexFace (simplexFace s a) b =
      s.comp ⟨_root_.stdSimplex.map Q,_root_.stdSimplex.continuous_map Q⟩ := by
  have e : a.succAbove ∘ b.succAbove = Q := funext fun i => Fin.ext (eq i)
  apply ContinuousMap.ext
  intro t
  exact (congrArg s (_root_.stdSimplex.map_comp_apply b.succAbove a.succAbove t)).trans
    (congrArg (fun z => s (_root_.stdSimplex.map z t)) e)

lemma sign_sq (a : ℕ) : (-1:ℚ)^a * (-1)^a = 1 := by
  rw [← mul_pow]
  norm_num

/- The commutator of a closed two-row and any closed row is a coboundary
on the given support. The weight W vanishes at both endpoints. -/
set_option maxHeartbeats 2800000 in
lemma interchange {X : Set E} (h : Simplex 2 E → ℚ) (v : Simplex n E → ℚ)
    (zh : ∀ s : Simplex 3 E, (∀ t, s t ∈ X) →
      (∑ i, (-1:ℚ)^i.val * h (simplexFace s i)) = 0)
    (zv : ∀ s : Simplex (n+1) E, (∀ t, s t ∈ X) →
      (∑ i, (-1:ℚ)^i.val * v (simplexFace s i)) = 0) :
    ∃ K : Simplex (n+1) E → ℚ, ∀ s : Simplex (n+2) E, (∀ t, s t ∈ X) →
      (∑ i, (-1:ℚ)^i.val * K (simplexFace s i)) =
      h (s.comp ⟨_root_.stdSimplex.map (fun a : Fin 3 => (⟨a.val,by omega⟩ : Fin (n+3))),
        _root_.stdSimplex.continuous_map _⟩) * v (s.comp ⟨_root_.stdSimplex.map (fun a : Fin (n+1) => (⟨2+a.val,by omega⟩ : Fin (n+3))),
        _root_.stdSimplex.continuous_map _⟩) -
      v (s.comp ⟨_root_.stdSimplex.map (fun a : Fin (n+1) => (⟨a.val,by omega⟩ : Fin (n+3))),
        _root_.stdSimplex.continuous_map _⟩) * h (s.comp ⟨_root_.stdSimplex.map (fun a : Fin 3 => (⟨n+a.val,by omega⟩ : Fin (n+3))),
        _root_.stdSimplex.continuous_map _⟩) := by
  let W : ∀ m : ℕ, Simplex m E → Fin (m+1) → ℚ := fun m z i =>
    if a : 0 < i.val ∧ i.val < m then
      h (z.comp ⟨_root_.stdSimplex.map
        (fun t : Fin 3 => (⟨i.val-1+t.val,by omega⟩ : Fin (m+1))),
        _root_.stdSimplex.continuous_map _⟩) else 0
  let K := fun t : Simplex (n+1) E =>
    ∑ i : Fin (n+2), -((-1:ℚ)^i.val * W _ t i * v (simplexFace t i))
  refine ⟨K,?_⟩
  intro s ms
  let A := fun (i : Fin (n+3)) (j : Fin (n+2)) =>
    -((-1:ℚ)^i.val * (-1)^j.val) *
    (W _ s i + W _ (simplexFace s i) j) *
    v (simplexFace (simplexFace s i) j)
  have row (i : Fin (n+3)) :
      (-1:ℚ)^i.val * K (simplexFace s i) = ∑ j, A i j := by
    have e := zv (simplexFace s i) (fun t => ms (_root_.stdSimplex.map i.succAbove t))
    calc
      _ = (-1:ℚ)^i.val * K (simplexFace s i) -
        (-1:ℚ)^i.val * W _ s i *
          (∑ j, (-1:ℚ)^j.val * v (simplexFace (simplexFace s i) j)) := by rw [e,mul_zero,sub_zero]
      _ = _ := by
        dsimp only [K]
        rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [A]
        ring
  have pair (i j : Fin (n+2)) (ij : i ≤ j) :
      A i.castSucc j + A j.succ i =
      ((-1:ℚ)^i.val * (-1)^j.val) *
        (W _ s j.succ - W _ (simplexFace s i.castSucc) j +
          W _ (simplexFace s j.succ) i - W _ s i.castSucc) *
        v (simplexFace (simplexFace s i.castSucc) j) := by
    simp only [A,Fin.val_succ,Fin.val_castSucc,pow_succ,double_face s i j ij]
    ring
  have reduce (i j : Fin (n+2)) :
      (if i ≤ j then A i.castSucc j + A j.succ i else 0) =
      if j=i then A i.castSucc i + A i.succ i else 0 := by
    rcases lt_trichotomy i j with lt|eq|gt
    · rw [if_pos lt.le,if_neg lt.ne',pair _ _ lt.le]
      have d := distant s h i j lt
      change W _ s i.castSucc = W _ (simplexFace s j.succ) i ∧
        W _ (simplexFace s i.castSucc) j = W _ s j.succ at d
      rw [d.1,d.2,sub_self,zero_add,sub_self,mul_zero,zero_mul]
    · subst j; simp
    · rw [if_neg (not_le.mpr gt),if_neg gt.ne]
  have left : simplexFace (simplexFace s (0:Fin (n+2)).castSucc) (0:Fin (n+2)) =
      (s.comp ⟨_root_.stdSimplex.map (fun a : Fin (n+1) => (⟨2+a.val,by omega⟩ : Fin (n+3))),
        _root_.stdSimplex.continuous_map _⟩) := by
    apply two_faces
    intro i
    simp [skip_val] <;> omega
  have right : simplexFace (simplexFace s (Fin.last (n+1)).castSucc) (Fin.last (n+1)) =
      (s.comp ⟨_root_.stdSimplex.map (fun a : Fin (n+1) => (⟨a.val,by omega⟩ : Fin (n+3))),
        _root_.stdSimplex.continuous_map _⟩) := by
    apply two_faces
    intro i
    simp only [skip_val, Fin.val_castSucc, Fin.val_last]
    split_ifs <;> omega
  have z (t : Simplex 3 E) (a : ∀ x, ∃ y, t x = s y) :
      (∑ l, (-1:ℚ)^l.val * h (simplexFace t l)) = 0 := by
    apply zh
    intro x
    obtain ⟨y,r⟩ := a x
    rw [r]
    exact ms y
  simp only [row,triangles A,reduce,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have diag (i : Fin (n+2)) : A i.castSucc i + A i.succ i =
      (if i = 0 then h (s.comp ⟨_root_.stdSimplex.map (fun a : Fin 3 => (⟨a.val,by omega⟩ : Fin (n+3))),
        _root_.stdSimplex.continuous_map _⟩) * v (s.comp ⟨_root_.stdSimplex.map (fun a : Fin (n+1) => (⟨2+a.val,by omega⟩ : Fin (n+3))),
        _root_.stdSimplex.continuous_map _⟩) else 0) -
      (if i = Fin.last (n+1) then v (s.comp ⟨_root_.stdSimplex.map (fun a : Fin (n+1) => (⟨a.val,by omega⟩ : Fin (n+3))),
        _root_.stdSimplex.continuous_map _⟩) * h (s.comp ⟨_root_.stdSimplex.map (fun a : Fin 3 => (⟨n+a.val,by omega⟩ : Fin (n+3))),
        _root_.stdSimplex.continuous_map _⟩) else 0) := by
    rw [pair i i le_rfl,sign_sq,one_mul]
    have f := neighbors s h z i
    change W _ s i.succ - W _ (simplexFace s i.castSucc) i +
      W _ (simplexFace s i.succ) i - W _ s i.castSucc = _ at f
    rw [f,sub_mul]
    by_cases g : i=0
    · subst i
      rw [left]
      simp
    by_cases d : i=Fin.last (n+1)
    · subst i
      simp [right,mul_comm]
    simp [g,d]
  simp only [diag,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]


variable {q m : ℕ}
lemma part_part (s : Simplex n E) (I : Fin (m+1) → Fin (n+1)) (J : Fin (p+1) → Fin (m+1)) :
    (s.comp ⟨_root_.stdSimplex.map I,_root_.stdSimplex.continuous_map I⟩).comp
        ⟨_root_.stdSimplex.map J,_root_.stdSimplex.continuous_map J⟩ =
      s.comp ⟨_root_.stdSimplex.map (I ∘ J),_root_.stdSimplex.continuous_map _⟩ := by
  apply ContinuousMap.ext
  exact fun t => congrArg s (_root_.stdSimplex.map_comp_apply J I t)

lemma face_part (s : Simplex (n+1) E) (i : Fin (n+2)) :
    simplexFace s i = s.comp
      ⟨_root_.stdSimplex.map i.succAbove,_root_.stdSimplex.continuous_map _⟩ := rfl

lemma split_face_sum (e : n=q+p) (f : Fin (n+2) → ℚ) :
    ∑ i, f i = (∑ i : Fin (p+1), f ⟨i.val,by omega⟩)
      + ∑ i : Fin (q+1), f ⟨p+1+i.val,by omega⟩ := by
  let F : Fin (p+1+(q+1)) ≃ Fin (n+2) := finCongr (by omega)
  rw [← Equiv.sum_comp F f,Fin.sum_univ_add]
  rfl

-- Scalar Alexander–Whitney boundary identity. Adapted from @William7743
-- (#400019, #402838), with explicit front and back cuts in each degree.
set_option maxHeartbeats 2200000 in
lemma scalar_boundary (e : n=q+p) (a : Simplex p E → ℚ) (b : Simplex q E → ℚ)
    (s : Simplex (n+1) E) :
    let I : Fin (p+1) → Fin (n+1) := fun i => ⟨i.val,by omega⟩
    let J : Fin (q+1) → Fin (n+1) := fun i => ⟨p+i.val,by omega⟩
    let R : Fin (p+2) → Fin (n+2) := fun i => ⟨i.val,by omega⟩
    let T : Fin (q+1) → Fin (n+2) := fun i => ⟨p+1+i.val,by omega⟩
    let U : Fin (p+1) → Fin (n+2) := fun i => ⟨i.val,by omega⟩
    let V : Fin (q+2) → Fin (n+2) := fun i => ⟨p+i.val,by omega⟩
    let f := fun t : Simplex n E =>
      a (t.comp ⟨_root_.stdSimplex.map I,_root_.stdSimplex.continuous_map I⟩) *
        b (t.comp ⟨_root_.stdSimplex.map J,_root_.stdSimplex.continuous_map J⟩)
    ∑ i, (-1:ℚ)^i.val * f (simplexFace s i) =
      (∑ i, (-1:ℚ)^i.val * a (simplexFace
        (s.comp ⟨_root_.stdSimplex.map R,_root_.stdSimplex.continuous_map R⟩) i)) *
        b (s.comp ⟨_root_.stdSimplex.map T,_root_.stdSimplex.continuous_map T⟩) +
      (-1:ℚ)^p * (a (s.comp ⟨_root_.stdSimplex.map U,_root_.stdSimplex.continuous_map U⟩) *
        ∑ i, (-1:ℚ)^i.val * b (simplexFace
          (s.comp ⟨_root_.stdSimplex.map V,_root_.stdSimplex.continuous_map V⟩) i)) := by
  intro I J R T U V f

  let L (i : Fin (p+2)) :=
    (-1:ℚ)^i.val * a (simplexFace
        (s.comp ⟨_root_.stdSimplex.map R,_root_.stdSimplex.continuous_map R⟩) i) *
        b (s.comp ⟨_root_.stdSimplex.map T,_root_.stdSimplex.continuous_map T⟩)
  let D (i : Fin (q+2)) :=
    a (s.comp ⟨_root_.stdSimplex.map U,_root_.stdSimplex.continuous_map U⟩) *
      ((-1:ℚ)^i.val * b (simplexFace
        (s.comp ⟨_root_.stdSimplex.map V,_root_.stdSimplex.continuous_map V⟩) i))
  have e₁ (i : Fin (p+1)) : (U i).succAbove ∘ I = R ∘ i.castSucc.succAbove := by
    funext t
    apply Fin.ext
    simp only [comp_apply,skip_val,U,I,R,Fin.val_castSucc]
  have e₂ (i : Fin (p+1)) : (U i).succAbove ∘ J = T := by
    funext t
    apply Fin.ext
    simp only [comp_apply,skip_val,U,J,T]
    split <;> omega
  have e₃ (i : Fin (q+1)) : (T i).succAbove ∘ I = U := by
    funext t
    apply Fin.ext
    simp only [comp_apply,skip_val,T,I,U]
    split <;> omega
  have e₄ (i : Fin (q+1)) : (T i).succAbove ∘ J = V ∘ i.succ.succAbove := by
    funext t
    apply Fin.ext
    simp only [comp_apply,skip_val,T,J,V,Fin.val_succ]
    split_ifs <;> omega
  have e₅ : R ∘ (Fin.last (p+1)).succAbove = U := by
    rw [Fin.succAbove_last]
    rfl
  have e₆ : V ∘ (0 : Fin (q+2)).succAbove = T := by
    rw [Fin.succAbove_zero]
    funext t
    apply Fin.ext
    simp only [T,V,comp_apply,Fin.val_succ]
    omega
  have edge : L (Fin.last (p+1)) = -((-1:ℚ)^p * D 0) := by
    simp only [L,D,face_part,part_part,e₅,e₆,Fin.val_last,Fin.val_zero,pow_zero,pow_succ]
    ring
  have l (i : Fin (p+1)) : (-1:ℚ)^(U i).val * f (simplexFace s (U i)) = L i.castSucc := by
    simp only [f,L,face_part,part_part,e₁,e₂,Fin.val_castSucc]
    change (-1:ℚ)^i.val * _ = _
    ring
  have r (i : Fin (q+1)) : (-1:ℚ)^(T i).val * f (simplexFace s (T i)) = (-1:ℚ)^p * D i.succ := by
    have t : (T i).val = p + i.succ.val := by simp only [T,Fin.val_succ]; omega
    simp only [f,D,face_part,part_part,e₃,e₄,t,pow_add]
    ring
  rw [split_face_sum e,Finset.sum_mul,Finset.mul_sum]
  change (∑ i, (-1:ℚ)^(U i).val * f (simplexFace s (U i))) +
    (∑ i, (-1:ℚ)^(T i).val * f (simplexFace s (T i))) = ∑ i, L i + (-1:ℚ)^p * ∑ i, D i
  rw [Fin.sum_univ_castSucc L,Fin.sum_univ_succ D,edge,mul_add,Finset.mul_sum]
  simp only [l,r]
  abel

lemma linear_on_chain {X : Set E} {u : Chain n E} (hu : ChainIn X u)
    (P Q : Dual ℚ (Chain n E))
    (h : ∀ s : Simplex n E, (∀ t, s t ∈ X) →
      P (Finsupp.single s 1) = Q (Finsupp.single s 1)) :
    P u = Q u := by
  have dec : (∑ s ∈ u.support, u s • Finsupp.single s 1) = u := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact Finsupp.sum_single u
  rw [← dec,map_sum,map_sum]
  exact Finset.sum_congr rfl fun s hs => by
    rw [map_smul,map_smul,h s (hu s (Finsupp.mem_support_iff.mp hs))]

lemma closed_on_simplex {X : Set E} (v : Dual ℚ (Chain n E))
    (hv : v∈(span ℚ {x : Chain n E | ∃ z, ChainIn X z ∧ boundary n z=x}).dualAnnihilator)
    (s : Simplex (n+1) E) (hs : ∀ t, s t ∈ X) :
    (∑ i, (-1:ℚ)^i.val * v (Finsupp.single (simplexFace s i) 1)) = 0 := by
  have h : ChainIn X (Finsupp.single s 1) := by
    intro w nw
    have a : s = w := by
      by_contra e
      exact nw (Finsupp.single_eq_of_ne (Ne.symm e))
    rwa [← a]
  have r := (mem_dualAnnihilator _).mp hv _ (subset_span
    (show boundary n (Finsupp.single s 1) ∈ {x : Chain n E | ∃ z, ChainIn X z ∧ boundary n z=x}
      from ⟨_,h,rfl⟩))
  simpa only [boundary_one,map_sum,map_smul,smul_eq_mul] using r

set_option maxHeartbeats 1700000 in
lemma scalar_cycle {X : Set E} (e : n=q+p)
    (a : Simplex p E → ℚ) (b : Simplex q E → ℚ)
    (hb : ∀ s : Simplex (q+1) E, (∀ t, s t ∈ X) →
      (∑ i, (-1:ℚ)^i.val * b (simplexFace s i)) = 0)
    (u : Chain (n+1) E) (xu : ChainIn X u) (zu : IsCycle u)
    (P Q : Dual ℚ (Chain (n+1) E))
    (h : ∀ s : Simplex (n+1) E, (∀ t, s t ∈ X) →
      let R : Fin (p+2) → Fin (n+2) := fun i => ⟨i.val,by omega⟩
      let T : Fin (q+1) → Fin (n+2) := fun i => ⟨p+1+i.val,by omega⟩
      P (Finsupp.single s 1) - Q (Finsupp.single s 1) =
        (∑ i, (-1:ℚ)^i.val * a (simplexFace
          (s.comp ⟨_root_.stdSimplex.map R,_root_.stdSimplex.continuous_map R⟩) i)) *
          b (s.comp ⟨_root_.stdSimplex.map T,_root_.stdSimplex.continuous_map T⟩)) :
    P u = Q u := by
  let I : Fin (p+1) → Fin (n+1) := fun i => ⟨i.val,by omega⟩
  let J : Fin (q+1) → Fin (n+1) := fun i => ⟨p+i.val,by omega⟩
  let f := fun t : Simplex n E =>
    a (t.comp ⟨_root_.stdSimplex.map I,_root_.stdSimplex.continuous_map I⟩) *
      b (t.comp ⟨_root_.stdSimplex.map J,_root_.stdSimplex.continuous_map J⟩)
  let F := Finsupp.linearCombination ℚ f
  have diff : (P-Q) u = (F.comp (boundary n)) u := by
    apply linear_on_chain xu
    intro s hs
    let V : Fin (q+2) → Fin (n+2) := fun i => ⟨p+i.val,by omega⟩
    have c := hb (s.comp ⟨_root_.stdSimplex.map V,_root_.stdSimplex.continuous_map V⟩)
      (fun t => hs (_root_.stdSimplex.map V t))
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,boundary_one,map_sum,map_smul,
      smul_eq_mul,F,Finsupp.linearCombination_single,one_smul,one_mul]
    rw [h s hs]
    have d := scalar_boundary e a b s
    dsimp only at d
    rw [c,mul_zero,mul_zero,add_zero] at d
    exact d.symm
  change boundary n u = 0 at zu
  rw [LinearMap.sub_apply,LinearMap.comp_apply,zu,map_zero] at diff
  exact sub_eq_zero.mp diff

lemma reindex {X : Set E} (e : n=m) (u : Chain n E)
    (hu : ChainIn X u ∧ IsCycle u ∧ ¬∃ z, ChainIn X z ∧ boundary n z=u) :
    ∃ t : Chain m E, (ChainIn X t ∧ IsCycle t ∧ ¬∃ z, ChainIn X z ∧ boundary m z=t) ∧
    ∀ P : Dual ℚ (Chain m E), ∃ Q : Dual ℚ (Chain n E), P t = Q u ∧
      ∀ s : Simplex n E, ∀ r : Fin (m+1) → Fin (n+1), (∀ i, (r i).val = i.val) →
        Q (Finsupp.single s 1) =
        P (Finsupp.single (s.comp ⟨_root_.stdSimplex.map r,_root_.stdSimplex.continuous_map r⟩) 1) := by
  subst m
  refine ⟨u,hu,fun P => ⟨P,rfl,?_⟩⟩
  intro s r hr
  have a : r = id := funext (fun i => Fin.ext (hr i))
  subst r
  have d : s.comp ⟨_root_.stdSimplex.map (id : Fin (n+1) → Fin (n+1)),
       _root_.stdSimplex.continuous_map _⟩ = s :=
    ContinuousMap.ext fun t => congrArg s (_root_.stdSimplex.map_id_apply t)
  rw [d]

set_option maxHeartbeats 4300000 in
lemma commute (X : Set E) (u : Chain (q+2+(q+2)) E)
    (hu : ChainIn X u ∧ IsCycle u ∧ ¬∃ z, ChainIn X z ∧ boundary (q+2+(q+2)) z=u)
    (v : Dual ℚ (Chain (q+2) E)) (h : Dual ℚ (Chain 2 E)) :
  let B := fun i => span ℚ {x : Chain i E | ∃ z, ChainIn X z ∧ boundary i z=x}
  let cap := fun i j : ℕ =>
    let a : Fin (j+1) → Fin (i+j+1) := fun t => ⟨t.val,by omega⟩
    let b : Fin (i+1) → Fin (i+j+1) := fun t => ⟨j+t.val,by omega⟩
    Finsupp.linearCombination ℚ (fun s : Simplex (i+j) E =>
      (Dual.eval ℚ (Chain j E) (Finsupp.single
        (s.comp ⟨_root_.stdSimplex.map a,_root_.stdSimplex.continuous_map a⟩) 1)).smulRight
        (Finsupp.single
          (s.comp ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩) (1:ℚ)))
  v ∈ (B (q+2)).dualAnnihilator → h ∈ (B 2).dualAnnihilator →
  ∃ t : Chain (q+(q+2+2)) E,
    (ChainIn X t ∧ IsCycle t ∧ ¬∃ z, ChainIn X z ∧ boundary (q+(q+2+2)) z=t) ∧
    cap q (q+2+2) t (v.comp ((cap (q+2) 2).flip h)) -
      cap q 2 (cap (q+2) (q+2) u v) h ∈ B q := by
  intro B cap hv hh
  obtain ⟨t,ht,transport⟩ :=
    reindex (show q+2+(q+2) = q+(q+2+2) by omega) u hu
  refine ⟨t,ht,(Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp ?_⟩
  intro g hg
  rw [map_sub,sub_eq_zero]
  let h' := fun s => h (Finsupp.single s 1)
  let v' := fun s => v (Finsupp.single s 1)
  let g' := fun s => g (Finsupp.single s 1)
  obtain ⟨K,eqK⟩ := interchange (X := X) h' v'
    (closed_on_simplex h hh) (closed_on_simplex v hv)
  let P := g.comp ((cap q (q+2+2)).flip (v.comp ((cap (q+2) 2).flip h)))
  let Q := (g.comp ((cap q 2).flip h)).comp ((cap (q+2) (q+2)).flip v)
  obtain ⟨P',d,a⟩ := transport P
  change P t = Q u
  rw [d]
  refine scalar_cycle (n:=q+2+(q+1)) (q:=q) (p:=q+2+1) (by omega) K g'
    (closed_on_simplex g hg) u hu.1 hu.2.1 P' Q ?_
  intro s hs R T
  let r : Fin (q+(q+2+2)+1) → Fin (q+2+(q+2)+1) := fun i => ⟨i.val,by omega⟩
  rw [a s r (fun _ => rfl),eqK _ (fun y => hs (_root_.stdSimplex.map R y))]
  simp only [P,Q,h',v',g',cap,LinearMap.comp_apply,LinearMap.flip_apply,
    Finsupp.linearCombination_single,one_smul,LinearMap.smulRight_apply,
    Dual.eval_apply,map_smul,smul_eq_mul,one_mul,LinearMap.smul_apply,part_part]
  simp only [R,T,r,comp_def]
  ring_nf

open Route04.SectionZero

lemma hyperplane_section {k : ℕ} {Z : Set (HSpace n)} (a : SmallSupport n (k+1) Z) :
    ∃ l : Fin (n+1) → ℂ, SmallSupport n k
      (Z ∩ {x | ∃ z, z≠0 ∧ projPt z=x ∧ ∑ i, l i*z i=0}) := by
  obtain ⟨⟨A,hom,desc⟩,L,hL⟩ := a
  let l := L 0
  let p : MvPolynomial (Fin (n+1)) ℂ := ∑ i, MvPolynomial.C (l i) * MvPolynomial.X i
  have ev (z : Fin (n+1) → ℂ) : MvPolynomial.eval z p = ∑ i, l i * z i := by
    simp [p]
  refine ⟨l,⟨insert p A,?_,?_⟩,fun j => L j.succ,?_⟩
  · rintro f (rfl|hf)
    · exact ⟨1,MvPolynomial.IsHomogeneous.sum _ _ _
        (fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ _)⟩
    · exact hom f hf
  · intro x
    constructor
    · rintro ⟨hx,w,nw,eq,hw⟩
      obtain ⟨z,nz,ze,d⟩ := (desc x).mp hx
      refine ⟨z,nz,ze,?_⟩
      rintro f (rfl|hf)
      · rw [ev]
        exact dot_eq_zero_of_projPt_eq nz (eq.trans ze.symm) _ hw
      · exact d _ hf
    · rintro ⟨z,nz,ze,d⟩
      refine ⟨(desc x).mpr ⟨z,nz,ze,fun f hf => d f (Set.mem_insert_of_mem _ hf)⟩,z,nz,ze,?_⟩
      rw [← ev]
      exact d p (Set.mem_insert _ _)
  · rintro z nz ⟨hz,w,nw,we,hw⟩
    obtain ⟨j,hj⟩ := hL z nz hz
    cases j using Fin.cases with
    | zero => exact (hj (dot_eq_zero_of_projPt_eq nz we l hw)).elim
    | succ j => exact ⟨j,hj⟩

lemma boundaries_mono {X Y : Set E} (e : X ⊆ Y) (i : ℕ) :
    span ℚ {x : Chain i E | ∃ z, ChainIn X z ∧ boundary i z=x} ≤
    span ℚ {x : Chain i E | ∃ z, ChainIn Y z ∧ boundary i z=x} := by
  apply span_mono
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z,fun s hs t => e (hz s hs t),rfl⟩

set_option maxHeartbeats 2000000 in
lemma cap_boundaries (X : Set E) (h : Dual ℚ (Chain p E)) :
  let B := fun i => span ℚ {x : Chain i E | ∃ z, ChainIn X z ∧ boundary i z=x}
  let cap := fun i j : ℕ =>
    let a : Fin (j+1) → Fin (i+j+1) := fun t => ⟨t.val,by omega⟩
    let b : Fin (i+1) → Fin (i+j+1) := fun t => ⟨j+t.val,by omega⟩
    Finsupp.linearCombination ℚ (fun s : Simplex (i+j) E =>
      (Dual.eval ℚ (Chain j E) (Finsupp.single
        (s.comp ⟨_root_.stdSimplex.map a,_root_.stdSimplex.continuous_map a⟩) 1)).smulRight
        (Finsupp.single
          (s.comp ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩) (1:ℚ)))
  h ∈ (B p).dualAnnihilator →
  ∀ y ∈ B (q+p), cap q p y h ∈ B q := by
  intro B cap hh
  have pair (g : Dual ℚ (Chain q E)) (hg : g ∈ (B q).dualAnnihilator) :
      g.comp ((cap q p).flip h) ∈ (B (q+p)).dualAnnihilator := by
    rw [mem_dualAnnihilator]
    intro y hy
    change y ∈ span ℚ {x : Chain (q+p) E | ∃ z, ChainIn X z ∧ boundary (q+p) z=x} at hy
    change y ∈ LinearMap.ker (g.comp ((cap q p).flip h))
    refine (span_le.mpr ?_ : span ℚ {x : Chain (q+p) E | ∃ z, ChainIn X z ∧ boundary (q+p) z=x}
       ≤ LinearMap.ker (g.comp ((cap q p).flip h))) hy
    rintro _ ⟨z,hz,rfl⟩
    let A := (g.comp ((cap q p).flip h)).comp (boundary (q+p))
    change A z = 0
    suffices A z = (0 : Dual ℚ _) z from this
    apply linear_on_chain hz
    intro s hs
    let R : Fin (p+2) → Fin (q+p+2) := fun i => ⟨i.val,by omega⟩
    let V : Fin (q+2) → Fin (q+p+2) := fun i => ⟨p+i.val,by omega⟩
    have D := scalar_boundary (show q+p=q+p from rfl)
      (fun w => h (Finsupp.single w 1)) (fun w => g (Finsupp.single w 1)) s
    have c := closed_on_simplex h hh
      (s.comp ⟨_root_.stdSimplex.map R,_root_.stdSimplex.continuous_map R⟩)
      (fun t => hs (_root_.stdSimplex.map R t))
    have d := closed_on_simplex g hg
      (s.comp ⟨_root_.stdSimplex.map V,_root_.stdSimplex.continuous_map V⟩)
      (fun t => hs (_root_.stdSimplex.map V t))
    dsimp only at D
    rw [c,d,zero_mul,mul_zero,mul_zero,add_zero] at D
    simp only [A,LinearMap.comp_apply,boundary_one,map_sum,map_smul,
      LinearMap.flip_apply,cap,Finsupp.linearCombination_single,one_smul,LinearMap.smulRight_apply,
      Dual.eval_apply,smul_eq_mul,one_mul,LinearMap.smul_apply,LinearMap.zero_apply]
    exact D
  intro y hy
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro g hg
  exact (mem_dualAnnihilator _).mp (pair g hg) _ hy

-- Normalize using the projector formula of Route04.SectionZero.meets,
-- then interpolate between normalized lifts, including singular supports.
set_option maxHeartbeats 1600000 in
lemma collapse {Z : Set (HSpace n)} (s : ProjAlg n Z) (l : Fin (n+1) → ℂ) :
    let X := Z \ (Z ∩ {x | ∃ z, z≠0 ∧ projPt z=x ∧ ∑ i, l i*z i=0})
    ∀ b∈X, ∃ F : ℝ × HSpace n → HSpace n, ∀ x∈X,
      F (0,x)=x ∧ F (1,x)=b ∧ ∀ t, ContinuousAt F (t,x) ∧
        ∃ z, z ≠ 0 ∧ projPt z=F (t,x) := by
  intro X b hb
  let f := fun z : Fin (n+1) → ℂ => ∑ i, l i*z i
  have no (z : Fin (n+1) → ℂ) (nz : z≠0) (q : projPt z∈X) : f z≠0 :=
    fun he => q.2 ⟨q.1,z,nz,rfl,he⟩
  let P := fun x : HSpace n => fun i => ∑ j, x (i,j)*star (l j)
  have form (z : Fin (n+1) → ℂ) :
      P (projPt z)=(star (f z)/(∑ j, z j*star (z j))) • z := by
    funext i
    simp only [P,projPt,f,star_sum,star_mul,Pi.smul_apply,smul_eq_mul,
      div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  let N := fun x : HSpace n => (f (P x))⁻¹ • P x
  have normalize (z : Fin (n+1) → ℂ) (nz : z≠0) (q : projPt z∈X) :
      f (P (projPt z))≠0 ∧ N (projPt z)=(f z)⁻¹ • z := by
    let c := star (f z)/(∑ j, z j*star (z j))
    have a : c≠0 := div_ne_zero (star_ne_zero.mpr (no z nz q)) (normSum_ne_zero' nz)
    have b : f (c • z) = c*f z := by
      simp only [f,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have eq : P (projPt z)=c • z := form z
    unfold N
    rw [eq,b,smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ a,mul_one]
    exact ⟨mul_ne_zero a (no z nz q),rfl⟩
  have nz (x : HSpace n) (hx : x∈X) : f (P x)≠0 := by
    obtain ⟨_,_,eq⟩ := s
    obtain ⟨z,nz,rfl,_⟩ := (eq x).mp hx.1
    exact (normalize z nz hx).1
  have cf : Continuous f := continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply _)
  have cp : Continuous P :=
    continuous_pi fun i => continuous_finsetSum _ fun j _ => (continuous_apply (i,j)).mul continuous_const
  have cn (x) (hx : x∈X) : ContinuousAt N x :=
    ((cf.comp cp).continuousAt.inv₀ (nz x hx)).smul cp.continuousAt
  have idn (x) (hx : x∈X) : projPt (N x) = x := by
    obtain ⟨_,_,eq⟩ := s
    obtain ⟨z,nz,rfl,_⟩ := (eq x).mp hx.1
    rw [(normalize z nz hx).2,projPt_smul _ (inv_ne_zero (no z nz hx))]
  have fn (x) (hx : x∈X) : f (N x) = 1 := by
    have lin (z : Fin (n+1) → ℂ) (c : ℂ) : f (c • z) = c*f z := by
      simp only [f,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    exact (lin _ _).trans (inv_mul_cancel₀ (nz x hx))
  let D := fun y : ℝ × HSpace n =>
    (1-(y.1:ℂ)) • N y.2 + (y.1:ℂ) • N b
  refine ⟨fun y => projPt (D y),?_⟩
  intro x hx
  refine ⟨by simp [D,idn x hx],by simp [D,idn b hb],?_⟩
  intro t
  have val : f (D (t,x)) = (1-(t:ℂ))*f (N x) + (t:ℂ)*f (N b) := by
    simp only [D,f,Finset.mul_sum,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  have ne : D (t,x) ≠ 0 := by
    rw [fn x hx,fn b hb] at val
    intro e
    rw [e] at val
    simp [f] at val
  refine ⟨?_,_,ne,rfl⟩
  have c : ContinuousAt (fun y : ℝ × HSpace n => (y.1:ℂ)) (t,x) := by fun_prop
  have cnx : ContinuousAt (fun y : ℝ × HSpace n => N y.2) (t,x) := by
    have a : ContinuousAt (@Prod.snd ℝ (HSpace n)) (t,x) := continuousAt_snd
    exact ContinuousAt.comp (g := N) (cn x hx) a
  have cd : ContinuousAt D (t,x) :=
    ((continuousAt_const.sub c).smul cnx).add (c.smul continuousAt_const)
  have cpj : ContinuousAt projPt (D (t,x)) := by
    apply continuousAt_pi.mpr
    intro ij
    exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
      (continuous_finsetSum _ (fun i _ =>
        (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' ne)
  exact cpj.comp cd

lemma chain_add {X : Set E} {x y : Chain n E} (a : ChainIn X x) (b : ChainIn X y) :
    ChainIn X (x+y) := by
  intro s hs
  by_cases e : x s = 0
  · apply b
    simpa [e] using hs
  · exact a s e

lemma chain_scale {X : Set E} {x : Chain n E} (a : ChainIn X x) (c : ℚ) :
    ChainIn X (c • x) := by
  intro s hs
  apply a
  intro e
  exact hs (by simp [e])

lemma bound_span {X : Set E} {x : Chain n E}
    (m : x ∈ span ℚ {y : Chain n E | ∃ z, ChainIn X z ∧ boundary n z=y}) :
    ∃ z, ChainIn X z ∧ boundary n z=x := by
  induction m using span_induction with
  | mem _ hx => exact hx
  | zero => exact ⟨0,fun s hs => (hs rfl).elim,map_zero _⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨z,a,rfl⟩ := hx
    obtain ⟨w,b,rfl⟩ := hy
    exact ⟨z+w,chain_add a b,map_add _ _ _⟩
  | smul c _ _ hx =>
    obtain ⟨z,a,rfl⟩ := hx
    exact ⟨c • z,chain_scale a c,map_smul _ _ _⟩

lemma period_add (ω : AmbientForm (HSpace n) q) (x y : Chain q (HSpace n)) :
    period ω (x+y) = period ω x + period ω y := by
  unfold period
  exact Finsupp.sum_add_index' (by intros; simp) (by intros; simp [add_mul])

lemma period_scale (ω : AmbientForm (HSpace n) q) (c : ℚ) (x : Chain q (HSpace n)) :
    period ω (c • x) = (c:ℂ) * period ω x := by
  unfold period
  rw [Finsupp.sum_smul_index (by intros; simp)]
  simp only [Finsupp.sum,Finset.mul_sum,Rat.cast_mul,mul_assoc]

lemma ambient_pos {X : Set (HSpace n)} (k : ℕ) (s : SmoothProj n (2*(k+1)) X) :
    0 < n := by
  cases n with
  | zero =>
    obtain ⟨z,hz,_,e⟩ := meets (d:=2*k+1) s (fun _ => 1)
    exfalso
    apply hz
    funext i
    fin_cases i
    simpa [Fin.sum_univ_one] using e
  | succ n => omega

lemma ambient_cover {X : Set (HSpace n)} (h : ProjAlg n X) :
    X ⊆ {x | ∃ z, z≠0 ∧ projPt z=x} := by
  obtain ⟨_,_,d⟩ := h
  intro x hx
  obtain ⟨z,nz,e,_⟩ := (d x).mp hx
  exact ⟨z,nz,e⟩

lemma smooth_span {k : ℕ} {X : Set (HSpace n)} :
    let C := Chain (2*(k+1)) (HSpace n)
    let B := span ℚ {x : C | ∃ z, ChainIn X z ∧ boundary (2*(k+1)) z=x}
    let G := {x : C | ∃ Z ⊆ X, SmallSupport n (k+1) Z ∧ ChainIn Z x ∧ IsCycle x}
    let Q := fun y : C => ChainIn X y ∧ IsSmoothChain y ∧ IsCycle y ∧
        ∀ ω, OffDiagonalTest X (2*(k+1)) (k+1) ω → period ω y=0
    (∀ x ∈ G, ∃ y, Q y ∧ x-y ∈ B) →
    ∀ x ∈ B ⊔ span ℚ G, ∃ y, Q y ∧ x-y ∈ B := by
  intro C B G Q hg
  have qzero : Q 0 := by
    refine ⟨fun _ h => (h rfl).elim,fun _ h => (h rfl).elim,?_,?_⟩
    · exact map_zero (boundary (2*k+1))
    · intros; simp [period]
  have qadd {x y : C} (hx : Q x) (hy : Q y) : Q (x+y) := by
    refine ⟨chain_add hx.1 hy.1,?_,?_,?_⟩
    · intro s hs
      change x s + y s ≠ 0 at hs
      by_cases e : x s = 0
      · exact hy.2.1 s (by simpa [e] using hs)
      · exact hx.2.1 s e
    · have a : boundary (2*k+1) x=0 := hx.2.2.1
      have b : boundary (2*k+1) y=0 := hy.2.2.1
      change boundary (2*k+1) (x+y)=0
      rw [map_add,a,b,add_zero]
    · intro ω hω
      rw [period_add,hx.2.2.2 ω hω,hy.2.2.2 ω hω,add_zero]
  have qsmul (c : ℚ) {x : C} (hx : Q x) : Q (c • x) := by
    refine ⟨chain_scale hx.1 c,?_,?_,?_⟩
    · intro s hs
      apply hx.2.1
      intro e
      exact hs (by change c*x s=0; rw [e,mul_zero])
    · have a : boundary (2*k+1) x=0 := hx.2.2.1
      change boundary (2*k+1) (c • x)=0
      rw [map_smul,a,smul_zero]
    · intro ω hω
      rw [period_scale,hx.2.2.2 ω hω,mul_zero]
  have gen (x) (hx : x ∈ span ℚ G) : ∃ y, Q y ∧ x-y ∈ B := by
    induction hx using span_induction with
    | mem x hx => exact hg x hx
    | zero => exact ⟨0,qzero,by simp⟩
    | add x y _ _ a b =>
      obtain ⟨v,hv,rv⟩ := a
      obtain ⟨w,hw,rw⟩ := b
      refine ⟨v+w,qadd hv hw,?_⟩
      rw [show x+y-(v+w) = (x-v)+(y-w) by abel]
      exact B.add_mem rv rw
    | smul c x _ a =>
      obtain ⟨y,hy,d⟩ := a
      exact ⟨c • y,qsmul c hy,by rw [← smul_sub]; exact B.smul_mem c d⟩
  intro x hx
  obtain ⟨r,hr,z,hz,rfl⟩ := mem_sup.mp hx
  obtain ⟨y,hy,dy⟩ := gen z hz
  exact ⟨y,hy,by rw [add_sub_assoc]; exact B.add_mem hr dy⟩

end Route03.CutOrder

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R1_H2_R1
open OMA.S_wp_hodge_conjecture Module Submodule Function Route03.CutOrder
open scoped Classical BigOperators

/-- Degree two on the projective space itself. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
  let Y := {x : HSpace n | ∃ z, z≠0 ∧ projPt z=x}
  ∃ c : Chain 2 (HSpace n), ChainIn Y c ∧ IsCycle c ∧
    ¬∃ z, ChainIn Y z ∧ boundary 2 z=c

/-- Relative cup vanishing. Outside W the inclusion in Y contracts.
The second cochain is only required to vanish on cycles in W. -/
def H2 : Prop :=
  ∀ (n q : ℕ) (Y Z W : Set (HSpace n)), Z ⊆ Y → W ⊆ Z → ProjAlg n Z → ProjAlg n W →
  (∀ b∈Z \ W, ∃ F : ℝ × HSpace n → HSpace n, ∀ x∈Z \ W,
    F (0,x)=x ∧ F (1,x)=b ∧ ∀ t, ContinuousAt F (t,x) ∧ F (t,x)∈Y) →
  let B := fun i (A : Set (HSpace n)) =>
    span ℚ {x : Chain i (HSpace n) | ∃ z, ChainIn A z ∧ boundary i z=x}
  ∀ h ∈ (B 2 Y).dualAnnihilator, ∀ g ∈ (B q Z).dualAnnihilator,
  (∀ w, ChainIn W w → IsCycle w → g w=0) →
  let a : Fin 3 → Fin (q+2+1) := fun i => ⟨i.val,by omega⟩
  let b : Fin (q+1) → Fin (q+2+1) := fun i => ⟨2+i.val,by omega⟩
  let cup := Finsupp.linearCombination ℚ (fun s : Simplex (q+2) (HSpace n) =>
    h (Finsupp.single (s.comp ⟨_root_.stdSimplex.map a,_root_.stdSimplex.continuous_map a⟩) 1) *
    g (Finsupp.single (s.comp ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩) 1))
  ∀ u, ChainIn Z u → IsCycle u → cup u=0

/-- One supported cycle admits a smooth representative of diagonal type. -/
def H3 : Prop :=
  ∀ n i X, SmoothProj n (2*i) X → 0 < i → ∀ Z ⊆ X, SmallSupport n i Z →
  ∀ x : Chain (2*i) (HSpace n), ChainIn Z x → IsCycle x →
  ∃ y, ChainIn X y ∧ IsSmoothChain y ∧ IsCycle y ∧
    (∀ ω, OffDiagonalTest X (2*i) i ω → period ω y=0) ∧
    ∃ z, ChainIn X z ∧ boundary (2*i) z=x-y

/-- Primitive middle Hodge–Riemann sign with an arbitrary generator u at the top.
The smooth cycle y need not have algebraic support. -/
def H4 : Prop :=
  ∀ n k X, SmoothProj n (2*(k+1)) X →
  let p := 2*(k+1)
  let Y := {x : HSpace n | ∃ z, z≠0 ∧ projPt z=x}
  let B := fun i (A : Set (HSpace n)) =>
    span ℚ {x : Chain i (HSpace n) | ∃ z, ChainIn A z ∧ boundary i z=x}
  let cap := fun i j : ℕ =>
    let a : Fin (j+1) → Fin (i+j+1) := fun t => ⟨t.val,by omega⟩
    let b : Fin (i+1) → Fin (i+j+1) := fun t => ⟨j+t.val,by omega⟩
    Finsupp.linearCombination ℚ (fun s : Simplex (i+j) (HSpace n) =>
      (Dual.eval ℚ (Chain j (HSpace n)) (Finsupp.single
        (s.comp ⟨_root_.stdSimplex.map a,_root_.stdSimplex.continuous_map a⟩) 1)).smulRight
        (Finsupp.single
          (s.comp ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩) (1:ℚ)))
  ∀ u : Chain (p+p) (HSpace n), ChainIn X u → IsCycle u →
    (¬∃ z, ChainIn X z ∧ boundary (p+p) z=u) →
  ∃ ε : ℚ, ∀ h∈(B 2 Y).dualAnnihilator,
    (∃ c, ChainIn Y c ∧ IsCycle c ∧ h c≠0) →
  ∀ v∈(B p X).dualAnnihilator, ∀ y, ChainIn X y → IsSmoothChain y → IsCycle y →
    (∀ ω, OffDiagonalTest X (2*(k+1)) (k+1) ω → period ω y=0) →
    cap p p u v-y∈B p X → cap (2*k) 2 y h∈B (2*k) X → y∉B p X → 0 < ε * v y

set_option maxHeartbeats 3200000 in
lemma stability (loc : H2) {n : ℕ} (k : ℕ) {X : Set (HSpace n)} (hx : ProjAlg n X)
    (h : Dual ℚ (Chain 2 (HSpace n))) :
  let Y := {x : HSpace n | ∃ z, z≠0 ∧ projPt z=x}
  let B := fun i (A : Set (HSpace n)) =>
    span ℚ {x : Chain i (HSpace n) | ∃ z, ChainIn A z ∧ boundary i z=x}
  let S := fun i => B (2*i) X ⊔ span ℚ {x : Chain (2*i) (HSpace n) |
    ∃ Z ⊆ X, SmallSupport n i Z ∧ ChainIn Z x ∧ IsCycle x}
  let cap := fun i j : ℕ =>
    let a : Fin (j+1) → Fin (i+j+1) := fun t => ⟨t.val,by omega⟩
    let b : Fin (i+1) → Fin (i+j+1) := fun t => ⟨j+t.val,by omega⟩
    Finsupp.linearCombination ℚ (fun s : Simplex (i+j) (HSpace n) =>
      (Dual.eval ℚ (Chain j (HSpace n)) (Finsupp.single
        (s.comp ⟨_root_.stdSimplex.map a,_root_.stdSimplex.continuous_map a⟩) 1)).smulRight
        (Finsupp.single
          (s.comp ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩) (1:ℚ)))
  h ∈ (B 2 Y).dualAnnihilator →
  ∀ y∈S (k+1), cap (2*k) 2 y h∈S k := by
  intro Y B S cap hh
  let L := (cap (2*k) 2).flip h
  have ch : h∈(B 2 X).dualAnnihilator :=
    (mem_dualAnnihilator _).mpr fun x m =>
      (mem_dualAnnihilator _).mp hh x (boundaries_mono (ambient_cover hx) 2 m)
  suffices S (k+1) ≤ (S k).comap L from fun _ hy => this hy
  apply sup_le
  · intro x m
    exact (le_sup_left : B (2*k) X ≤ S k) (cap_boundaries (q:=2*k) X h ch x m)
  apply span_le.mpr
  rintro y ⟨Z,zx,sm,iy,cy⟩
  obtain ⟨l,hl⟩ := hyperplane_section sm
  let W := Z ∩ {x | ∃ z, z ≠ 0 ∧ projPt z=x ∧ ∑ i, l i*z i=0}
  change cap (2*k) 2 y h ∈ S k
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro g hg
  have kill := (mem_dualAnnihilator _).mp hg
  have cg : g ∈ (B (2*k) Z).dualAnnihilator :=
    (mem_dualAnnihilator _).mpr fun z m =>
      kill z ((le_sup_left : B (2*k) X ≤ S k) (boundaries_mono zx (2*k) m))
  have gw (w) (iw : ChainIn W w) (cw : IsCycle w) : g w=0 :=
    kill w ((le_sup_right : span ℚ {x : Chain (2*k) (HSpace n) |
      ∃ T ⊆ X, SmallSupport n k T ∧ ChainIn T x ∧ IsCycle x} ≤ S k)
        (subset_span ⟨W,Set.inter_subset_left.trans zx,hl,iw,cw⟩))
  have val := loc n (2*k) Y Z W (ambient_cover sm.1) Set.inter_subset_left sm.1 hl.1
    (collapse sm.1 l) h hh g cg gw y iy cy
  let a : Fin 3 → Fin (2*k+2+1) := fun i => ⟨i.val,by omega⟩
  let b : Fin (2*k+1) → Fin (2*k+2+1) := fun i => ⟨2+i.val,by omega⟩
  let cup := Finsupp.linearCombination ℚ (fun s : Simplex (2*k+2) (HSpace n) =>
    h (Finsupp.single (s.comp ⟨_root_.stdSimplex.map a,_root_.stdSimplex.continuous_map a⟩) 1) *
    g (Finsupp.single (s.comp ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩) 1))
  change (g.comp L) y=0
  refine Eq.trans (linear_on_chain iy (g.comp L) cup ?_) val
  intro s _
  simp only [cup,L,cap,LinearMap.comp_apply,LinearMap.flip_apply,
    Finsupp.linearCombination_single,one_smul,LinearMap.smulRight_apply,
    Dual.eval_apply,map_smul,smul_eq_mul,one_mul]
  rfl

set_option maxHeartbeats 5400000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R1.H2 := by
  intro cyc loc rep pol
  let C := fun n i => Chain (2*i) (HSpace n)
  let B := fun n i (X : Set (HSpace n)) =>
    span ℚ {x : C n i | ∃ z, ChainIn X z ∧ boundary (2*i) z=x}
  let S := fun n i (X : Set (HSpace n)) => B n i X ⊔ span ℚ {x : C n i |
    ∃ Z ⊆ X, SmallSupport n i Z ∧ ChainIn Z x ∧ IsCycle x}
  let cut := fun n m i j (E : Type) [TopologicalSpace E]
      (F : C(E,HSpace n)) (G : C(E,HSpace m)) =>
    let a : Fin (2*j+1) → Fin (2*i+2*j+1) := fun t => ⟨t.val,by omega⟩
    let b : Fin (2*i+1) → Fin (2*i+2*j+1) := fun t => ⟨2*j+t.val,by omega⟩
    Finsupp.linearCombination ℚ (fun s : Simplex (2*i+2*j) E =>
      (Dual.eval ℚ (C n j) (Finsupp.single (F.comp
        (s.comp ⟨_root_.stdSimplex.map a,_root_.stdSimplex.continuous_map a⟩)) 1)).smulRight
        (Finsupp.single (G.comp
          (s.comp ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩)) (1:ℚ)))
  let cap := fun n => fun i j => cut n n i j (HSpace n) (ContinuousMap.id _) (ContinuousMap.id _)
  intro n i X hx hi
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  intro u hu v hv x sx nx iso
  let Y := {x : HSpace n | ∃ z, z≠0 ∧ projPt z=x}
  obtain ⟨c,ic,zc,nc⟩ := cyc n (ambient_pos k hx)
  have nc' : c∉B n 1 Y := fun m => nc (bound_span m)
  obtain ⟨h,hh,nh⟩ : ∃ h∈(B n 1 Y).dualAnnihilator, h c≠0 := by
    by_contra! e
    exact nc' ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp e)
  have ch : h∈(B n 1 X).dualAnnihilator :=
    (mem_dualAnnihilator _).mpr fun y m =>
      (mem_dualAnnihilator _).mp hh y (boundaries_mono (ambient_cover hx.1) 2 m)
  obtain ⟨t,ht,eq⟩ := commute (q:=2*k) X u hu v h hv ch
  let L := (cap n (k+1) 1).flip h
  let D := (cap n k 1).flip h
  let z := cap n k (k+2) t (v.comp L)
  change z - D x ∈ B n k X at eq
  refine ⟨k,rfl,t,ht,h,ch,?_,?_,?_⟩
  · exact stability loc (k+1) hx.1 h hh
  · change z ∈ S n k X
    have cutx : D x ∈ S n k X := stability loc k hx.1 h hh x sx
    simpa only [sub_add_cancel] using
      (S n k X).add_mem ((le_sup_left : B n k X ≤ S n k X) eq) cutx
  · change z ∉ B n k X
    intro zb
    have dx : D x ∈ B n k X := by
      simpa only [sub_sub_cancel] using (B n k X).sub_mem zb eq
    have source : ∀ w ∈ {w : C n (k+1) |
        ∃ Z ⊆ X, SmallSupport n (k+1) Z ∧ ChainIn Z w ∧ IsCycle w},
        ∃ y, (ChainIn X y ∧ IsSmoothChain y ∧ IsCycle y ∧
          ∀ ω, OffDiagonalTest X (2*(k+1)) (k+1) ω → period ω y=0) ∧ w-y ∈ B n (k+1) X := by
      rintro w ⟨Z,zx,sm,iw,cw⟩
      obtain ⟨y,iy,sy,cy,py,byw⟩ := rep n (k+1) X hx hi Z zx sm w iw cw
      exact ⟨y,⟨iy,sy,cy,py⟩,subset_span byw⟩
    obtain ⟨y,⟨iy,sy,cy,py⟩,xy⟩ := smooth_span (k:=k) (X:=X) source x sx
    have ny : y∉B n (k+1) X := by
      intro byy
      apply nx
      simpa only [sub_add_cancel] using (B n (k+1) X).add_mem xy byy
    have dy : D y ∈ B n k X := by
      have d : D (x-y) ∈ B n k X := cap_boundaries (q:=2*k) X h ch _ xy
      rw [map_sub] at d
      simpa only [sub_sub_cancel] using (B n k X).sub_mem dx d
    have vy : v y = 0 := by
      have d := (mem_dualAnnihilator _).mp hv _ xy
      rw [map_sub,iso,zero_sub,neg_eq_zero] at d
      exact d
    obtain ⟨ε,he⟩ := pol n k X hx u hu.1 hu.2.1 hu.2.2
    have pos := he h hh ⟨c,ic,zc,nh⟩ v hv y iy sy cy py xy dy ny
    rw [vy,mul_zero] at pos
    exact (lt_irrefl _ pos)

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R1_H2_R1
end
