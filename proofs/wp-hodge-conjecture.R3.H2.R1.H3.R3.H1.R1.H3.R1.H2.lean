import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1_H3_R1

-- Step wp-hodge-conjecture.R3.H2.R1.H3.R3.H1.R1.H3.R1.H2
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402894
-- Credit: @drdedge and @William7743 for the prism and cap constructions.
-- Vertex maps follow the W863 work by @tharunekam.
-- We use the graph in the product to keep both projections during cap.
namespace Solo396137
namespace VerifiedStokes.W863BernsteinNatural
open OMA.S_wp_hodge_conjecture
noncomputable def vertexMap {j l : ℕ} (u : Fin (j+1) → Fin (l+1)) :
    C(BarySimplex j, BarySimplex l) :=
  ⟨_root_.stdSimplex.map u, _root_.stdSimplex.continuous_map u⟩
end VerifiedStokes.W863BernsteinNatural
noncomputable section
namespace Route04.Prism
section
open scoped BigOperators
variable {j : ℕ}
/- H3PrismIndices -/
/-!
## An elementary signed prism

On the ith simplex duplicate vertex i. Its two middle faces differ by
the time switch at that vertex. Every other face corresponds to one
simplex of one side prism. The side permutation is an involution.
-/
def time (i : Fin (j+1)) (a : Fin (j+2)) : Fin 2 := if a.val ≤ i.val then 0 else 1
def cutTime (i : Fin (j+2)) (a : Fin (j+1)) : Fin 2 := if a.val < i.val then 0 else 1
def side (i : Fin (j+1)) (l : Fin j) : Fin (j+2) := i.castSucc.succAbove (i.succAbove l)

lemma succ_val (p : Fin (j+1)) (i : Fin j) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val+1 := by
  by_cases h : i.val < p.val
  · rw [Fin.succAbove_of_castSucc_lt p i h,if_pos h,Fin.val_castSucc]
  · have nh : ¬ i.castSucc < p := h
    rw [Fin.succAbove,if_neg nh,if_neg h,Fin.val_succ]

lemma pred_val (p : Fin j) (i : Fin (j+1)) :
    (p.predAbove i).val = if p.val < i.val then i.val-1 else i.val := by
  by_cases h : p.val < i.val
  · rw [Fin.predAbove_of_castSucc_lt p i h,if_pos h,Fin.val_pred]
  · have le : i ≤ p.castSucc := le_of_not_gt h
    rw [Fin.predAbove_of_le_castSucc p i le,if_neg h]
    rfl

lemma mid_left (i : Fin (j+1)) : i.predAbove ∘ i.castSucc.succAbove = id :=
  funext (Fin.predAbove_succAbove i)

lemma mid_right (i : Fin (j+1)) : i.predAbove ∘ i.succ.succAbove = id := by
  funext a
  apply Fin.ext
  simp only [Function.comp_apply,id_eq,pred_val,succ_val,Fin.val_succ]
  split_ifs <;> omega

lemma time_left (i : Fin (j+1)) : time i ∘ i.castSucc.succAbove = cutTime i.castSucc := by
  funext a
  simp only [Function.comp_apply,time,cutTime,succ_val,Fin.val_castSucc]
  split_ifs <;> first | rfl | omega

lemma time_right (i : Fin (j+1)) : time i ∘ i.succ.succAbove = cutTime i.succ := by
  funext a
  simp only [Function.comp_apply,time,cutTime,succ_val,Fin.val_succ]
  split_ifs <;> first | rfl | omega

lemma side_val (i : Fin (j+1)) (l : Fin j) :
    (side i l).val = if l.val < i.val then l.val else l.val + 2 := by
  simp only [side,succ_val,Fin.val_castSucc]
  split_ifs <;> omega

lemma side_sign (i : Fin (j+1)) (l : Fin j) :
    i.val + (side i l).val = (i.succAbove l).val + (l.predAbove i).val + 1 := by
  simp only [side_val,succ_val,pred_val]
  split_ifs <;> omega

lemma side_space (i : Fin (j+2)) (l : Fin (j+1)) :
    i.predAbove ∘ (side i l).succAbove =
      (i.succAbove l).succAbove ∘ (l.predAbove i).predAbove := by
  funext a
  apply Fin.ext
  simp only [Function.comp_apply,pred_val,succ_val,side_val]
  split_ifs <;> omega

lemma side_time (i : Fin (j+2)) (l : Fin (j+1)) :
    time i ∘ (side i l).succAbove = time (l.predAbove i) := by
  funext a
  simp only [Function.comp_apply,time,pred_val,succ_val,side_val]
  split_ifs <;> first | rfl | omega

def swapSide (p : Fin (j+1) × Fin j) : Fin (j+1) × Fin j :=
  (p.1.succAbove p.2,p.2.predAbove p.1)

lemma involution : Function.Involutive (swapSide (j := j)) := by
  rintro ⟨i,l⟩
  exact Prod.ext (Fin.succAbove_succAbove_predAbove i l) (Fin.predAbove_predAbove_succAbove i l)

lemma sign_mid (i : Fin (j+1)) : (-1:ℚ)^(i.val+i.val) = 1 := by
  rw [← two_mul,pow_mul,neg_one_sq,one_pow]

lemma sign_next (i : Fin (j+1)) : (-1:ℚ)^(i.val+i.succ.val) = -1 := by
  rw [Fin.val_succ,← add_assoc,pow_succ,sign_mid,one_mul]

lemma signed_side (i : Fin (j+1)) (l : Fin j) :
    (-1:ℚ)^(i.val+(side i l).val) =
      -((-1:ℚ)^((i.succAbove l).val+(l.predAbove i).val)) := by
  rw [side_sign,pow_succ,mul_neg_one]

variable {A : Type} [AddCommGroup A]

theorem sum_middle (P : Fin (j+2) → A) :
    (∑ i : Fin (j+1), (P i.castSucc - P i.succ)) = P 0 - P (Fin.last (j+1)) := by
  have e : P 0 + ∑ i : Fin (j+1), P i.succ =
      (∑ i : Fin (j+1), P i.castSucc) + P (Fin.last (j+1)) :=
    (Fin.sum_univ_succ P).symm.trans (Fin.sum_univ_castSucc P)
  rw [Finset.sum_sub_distrib,sub_eq_sub_iff_add_eq_add]
  simpa only [add_comm] using e.symm

theorem sum_prism (F : Fin (j+1) → Fin (j+2) → A)
    (P : Fin (j+2) → A) (G : Fin (j+1) → Fin j → A)
    (left : ∀ i, F i i.castSucc = P i.castSucc)
    (right : ∀ i, F i i.succ = -P i.succ)
    (sides : ∀ i l, F i (side i l) = - G (i.succAbove l) (l.predAbove i)) :
    (∑ i, ∑ a, F i a) = P 0 - P (Fin.last (j+1)) - ∑ k, ∑ l, G k l := by
  have each (i : Fin (j+1)) :
      (∑ a, F i a) = (P i.castSucc - P i.succ) - ∑ l, G (i.succAbove l) (l.predAbove i) := by
    rw [Fin.sum_univ_succAbove _ i.castSucc,left,
      Fin.sum_univ_succAbove _ i,Fin.succAbove_castSucc_of_le i i le_rfl,right]
    have h (l : Fin j) : F i (i.castSucc.succAbove (i.succAbove l)) =
        - G (i.succAbove l) (l.predAbove i) := sides i l
    simp only [h,Finset.sum_neg_distrib,sub_eq_add_neg,add_assoc]
  have reindex : (∑ i : Fin (j+1), ∑ l : Fin j, G (i.succAbove l) (l.predAbove i)) = ∑ k, ∑ l, G k l := by
    let f := fun p : Fin (j+1) × Fin j => G p.1 p.2
    have h := Equiv.sum_comp (involution (j := j)).toPerm f
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
    exact h
  simp_rw [each]
  rw [Finset.sum_sub_distrib,sum_middle,reindex]
end
section
open OMA.S_wp_hodge_conjecture
section
open scoped Classical BigOperators Topology
variable {E : Type} [TopologicalSpace E] {j q : ℕ}
/- H3PrismPath -/
/-!
## A prism on the actual set of allowed simplices

We require continuity only along the permitted range. This covers a
rational projective contraction with a base locus disjoint from the chain.
-/
structure Motion (E : Type) [TopologicalSpace E] where
  domain : Set E
  move : ℝ × E → E
  continuous : ∀ r, ∀ x ∈ domain, ContinuousAt move (r,x)
  start : ∀ x ∈ domain, move (0,x) = x

variable (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain)

def target (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain) : Simplex j E :=
  ⟨fun v => H.move (1,s v),continuous_iff_continuousAt.mpr fun t =>
    (H.continuous 1 _ (hs t)).comp (f := fun x => ((1:ℝ),s x)) (x := t)
      (continuousAt_const.prodMk s.continuous.continuousAt)⟩

def walk (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain)
    (π : Fin (q+1) → Fin (j+1)) (τ : Fin (q+1) → Fin 2) : Simplex q E :=
  ⟨fun t => H.move (((_root_.stdSimplex.map τ t).val 1),s (_root_.stdSimplex.map π t)), by
    have a : Continuous (fun t : BarySimplex q => (_root_.stdSimplex.map τ t).val 1) :=
      (continuous_apply (1 : Fin 2)).comp
        (continuous_subtype_val.comp (_root_.stdSimplex.continuous_map (S := ℝ) τ))
    have b := s.continuous.comp (_root_.stdSimplex.continuous_map (S := ℝ) π)
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (H.continuous _ _ (hs _)).comp
      (f := fun x => ((_root_.stdSimplex.map τ x).val 1,s (_root_.stdSimplex.map π x)))
      (x := t) (a.prodMk b).continuousAt⟩

def piece (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain)
    (i : Fin (j+1)) : Simplex (j+1) E :=
  walk H s hs i.predAbove (time i)

def middle (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain)
    (i : Fin (j+2)) : Simplex j E := walk H s hs id (cutTime i)

lemma face_piece (i : Fin (j+1)) (a : Fin (j+2)) :
    simplexFace (piece H s hs i) a =
      walk H s hs (i.predAbove ∘ a.succAbove) (time i ∘ a.succAbove) := by
  apply ContinuousMap.ext
  intro x
  simp only [simplexFace,piece,walk,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    _root_.stdSimplex.map_comp_apply]

lemma face_left (i : Fin (j+1)) :
    simplexFace (piece H s hs i) i.castSucc = middle H s hs i.castSucc := by
  rw [face_piece,mid_left,time_left]
  rfl

lemma face_right (i : Fin (j+1)) :
    simplexFace (piece H s hs i) i.succ = middle H s hs i.succ := by
  rw [face_piece,mid_right,time_right]
  rfl

lemma inside_face {s : Simplex (j+1) E} {D : Set E} (inside : ∀ t, s t ∈ D)
    (i : Fin (j+2)) : ∀ t, simplexFace s i t ∈ D :=
  fun _ => inside _

lemma face_side (s : Simplex (j+1) E) (hs : ∀ u, s u ∈ H.domain)
    (i : Fin (j+2)) (l : Fin (j+1)) :
    simplexFace (piece H s hs i) (side i l) =
      piece H (simplexFace s (i.succAbove l)) (inside_face hs _) (l.predAbove i) := by
  rw [face_piece,side_space,side_time]
  apply ContinuousMap.ext
  intro x
  simp only [simplexFace,piece,walk,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    _root_.stdSimplex.map_comp_apply]

/-- The endpoint mass computation is also used by @William7743 in the
H2 candidate, W863NaturalCylinder.constant_mass, lines 2133–2137. -/
private lemma mass (a : Fin 2) (v : BarySimplex j) :
    (_root_.stdSimplex.map (fun _ : Fin (j+1) => a) v).val 1 = if a = 1 then 1 else 0 := by
  change (FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (j+1) => a) v.val) 1 = _
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases eq : a = 1 <;> simp [eq,v.property.2]

lemma first : middle H s hs 0 = target H s hs := by
  have eq : cutTime (0 : Fin (j+2)) = fun _ => 1 := by funext i; simp [cutTime]
  apply ContinuousMap.ext
  intro t
  simp only [middle,walk,target,ContinuousMap.coe_mk,eq,mass,if_true,_root_.stdSimplex.map_id_apply]

lemma last : middle H s hs (Fin.last (j+1)) = s := by
  have eq : cutTime (Fin.last (j+1)) = fun _ => 0 := by
    funext i
    simp only [cutTime,Fin.val_last,if_pos i.isLt]
  apply ContinuousMap.ext
  intro t
  simp only [middle,walk,ContinuousMap.coe_mk,eq,mass,if_neg (by decide : (0:Fin 2) ≠ 1),
    _root_.stdSimplex.map_id_apply,H.start _ (hs t)]

lemma target_face (s : Simplex (j+1) E) (hs : ∀ u, s u ∈ H.domain) (i : Fin (j+2)) :
    simplexFace (target H s hs) i = target H (simplexFace s i) (inside_face hs i) := rfl
end
section
open scoped BigOperators Classical
variable {E : Type} [TopologicalSpace E] {j : ℕ} (H : Motion E)
/- H3PrismChain -/
/-!
## A supported singular homotopy formula

Simplices outside the domain receive arbitrary zero images. Faces of
each allowed simplex stay in the domain, so the formula on chains in the
domain is unaffected by that choice.
-/
def point (s : Simplex j E) : Chain j E := Finsupp.single s 1

def send (H : Motion E) (j : ℕ) : Chain j E →ₗ[ℚ] Chain j E :=
  Finsupp.linearCombination ℚ fun s : Simplex j E =>
    if h : ∀ x, s x ∈ H.domain then point (target H s h) else 0

def prism (H : Motion E) (j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+1) E :=
  Finsupp.linearCombination ℚ fun s : Simplex j E =>
    if h : ∀ x, s x ∈ H.domain then
      ∑ i : Fin (j+1), (-1:ℚ)^i.val • point (piece H s h i)
    else 0

lemma send_point {s : Simplex j E} (hs : ∀ x, s x ∈ H.domain) :
    send H j (point s) = point (target H s hs) := by
  rw [send,point,Finsupp.linearCombination_single,one_smul,dif_pos hs]

lemma prism_point {s : Simplex j E} (hs : ∀ x, s x ∈ H.domain) :
    prism H j (point s) = ∑ i, (-1:ℚ)^i.val • point (piece H s hs i) := by
  rw [prism,point,Finsupp.linearCombination_single,one_smul,dif_pos hs]

lemma boundary_point (s : Simplex (j+1) E) :
    boundary j (point s) = ∑ i, (-1:ℚ)^i.val • point (simplexFace s i) := by
  simp only [point,boundary,Finsupp.linearCombination_single,one_smul,
    Finsupp.smul_single,smul_eq_mul,mul_one]

lemma send_boundary_point (s : Simplex (j+1) E) (hs : ∀ x, s x ∈ H.domain) :
    boundary j (send H (j+1) (point s)) = send H j (boundary j (point s)) := by
  rw [send_point H hs,boundary_point,boundary_point,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,send_point H (inside_face hs i),target_face]

lemma boundary_point_formula (s : Simplex j E) (hs : ∀ x, s x ∈ H.domain)
    (G : Fin (j+1) → Fin j → Chain j E)
    (sides : ∀ i l, (-1:ℚ)^(i.val+(side i l).val) •
       point (simplexFace (piece H s hs i) (side i l)) = - G (i.succAbove l) (l.predAbove i)) :
    boundary j (prism H j (point s)) =
      send H j (point s) - point s - ∑ k, ∑ l, G k l := by
  let F := fun (i : Fin (j+1)) (a : Fin (j+2)) => (-1:ℚ)^(i.val+a.val) •
    point (simplexFace (piece H s hs i) a)
  let P := fun k => point (middle H s hs k)
  have left (i) : F i i.castSucc = P i.castSucc := by
    dsimp only [F,P]
    rw [Fin.val_castSucc,sign_mid,one_smul,face_left]
  have right (i) : F i i.succ = -P i.succ := by
    dsimp only [F,P]
    rw [sign_next,neg_one_smul,face_right]
  have h := sum_prism F P G left right sides
  have hp : P 0 = point (target H s hs) := congrArg point (first H s hs)
  have he : P (Fin.last (j+1)) = point s := congrArg point (last H s hs)
  rw [hp,he] at h
  rw [prism_point H hs,map_sum,send_point H hs]
  simp only [map_smul,boundary_point,Finset.smul_sum,smul_smul,← pow_add]
  exact h

lemma prism_zero_point (s : Simplex 0 E) (hs : ∀ x, s x ∈ H.domain) :
    boundary 0 (prism H 0 (point s)) = send H 0 (point s) - point s := by
  simpa using boundary_point_formula H s hs (fun _ _ => 0)
    (fun _ l => Fin.elim0 l)

lemma prism_succ_point (s : Simplex (j+1) E) (hs : ∀ x, s x ∈ H.domain) :
    boundary (j+1) (prism H (j+1) (point s)) =
      send H (j+1) (point s) - point s - prism H j (boundary j (point s)) := by
  let G := fun (k : Fin (j+2)) (l : Fin (j+1)) =>
    (-1:ℚ)^(k.val+l.val) • point (piece H (simplexFace s k) (inside_face hs k) l)
  have sides (i : Fin (j+2)) (l : Fin (j+1)) :
      (-1:ℚ)^(i.val+(side i l).val) • point (simplexFace (piece H s hs i) (side i l)) =
        - G (i.succAbove l) (l.predAbove i) := by
    dsimp only [G]
    rw [signed_side,neg_smul,face_side]
  rw [boundary_point_formula H s hs G sides,boundary_point,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,prism_point H (inside_face hs k),Finset.smul_sum]
  exact Finset.sum_congr rfl (fun l _ => by rw [smul_smul,← pow_add])

lemma expand (c : Chain j E) :
    (∑ s ∈ c.support, c s • point s) = c := by
  simp only [point,Finsupp.smul_single,smul_eq_mul,mul_one]
  exact Finsupp.sum_single c

lemma on_chain {W : Type} [AddCommGroup W] [Module ℚ W]
    (P Q : Chain j E →ₗ[ℚ] W) (h : ∀ s : Simplex j E, (∀ x, s x ∈ H.domain) → P (point s) = Q (point s))
    {c : Chain j E} (hc : ChainIn H.domain c) : P c = Q c := by
  rw [← expand c,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [map_smul,map_smul,h s (hc s (Finsupp.mem_support_iff.mp hs))]

lemma send_cycle {c : Chain j E} (hc : ChainIn H.domain c) (zc : IsCycle c) :
    IsCycle (send H j c) := by
  cases j with
  | zero => trivial
  | succ j =>
    have h : boundary j (send H (j+1) c) = send H j (boundary j c) :=
      on_chain H ((boundary j).comp (send H (j+1))) ((send H j).comp (boundary j))
        (send_boundary_point H) hc
    change boundary j c = 0 at zc
    change boundary j _ = 0
    rw [h,zc,map_zero]

lemma boundary_prism {c : Chain j E} (hc : ChainIn H.domain c) (zc : IsCycle c) :
    boundary j (prism H j c) = send H j c - c := by
  cases j with
  | zero =>
    exact on_chain H ((boundary 0).comp (prism H 0)) (send H 0 - LinearMap.id)
      (prism_zero_point H) hc
  | succ j =>
    have h : boundary (j+1) (prism H (j+1) c) = send H (j+1) c - c - prism H j (boundary j c) :=
      on_chain H ((boundary (j+1)).comp (prism H (j+1)))
        (send H (j+1) - LinearMap.id - (prism H j).comp (boundary j)) (prism_succ_point H) hc
    change boundary j c = 0 at zc
    rwa [zc,map_zero,sub_zero] at h
end
section
open scoped Classical BigOperators
variable {E : Type} [TopologicalSpace E] {j : ℕ} {X Y : Set E} (H : Motion E)
/- H3PrismSupport -/
/-! The projected cycle and the signed filling stay in their respective supports. -/
def allowed (j : ℕ) (X : Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∀ x, s x ∈ X}

lemma allowed_iff {c : Chain j E} : c ∈ allowed j X ↔ ChainIn X c := by
  rw [allowed,Finsupp.mem_supported]
  exact ⟨fun h s hs => h (Finsupp.mem_support_iff.mpr hs),
    fun h _ hs => h _ (Finsupp.mem_support_iff.mp hs)⟩

lemma point_allowed {s : Simplex j E} (inside : ∀ x, s x ∈ X) : point s ∈ allowed j X :=
  Finsupp.single_mem_supported ℚ 1 inside

lemma send_inside {c : Chain j E} (hc : ChainIn H.domain c)
    (toY : ∀ x ∈ H.domain, H.move (1,x) ∈ Y) : ChainIn Y (send H j c) := by
  apply allowed_iff.mp
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro s hs
  have h := hc s (Finsupp.mem_support_iff.mp hs)
  rw [map_smul,send_point H h]
  exact Submodule.smul_mem _ _ (point_allowed fun x => toY _ (h x))

lemma prism_inside {c : Chain j E} (hc : ChainIn H.domain c)
    (toX : ∀ r, ∀ x ∈ H.domain, H.move (r,x) ∈ X) : ChainIn X (-prism H j c) := by
  apply allowed_iff.mp
  apply Submodule.neg_mem
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro s hs
  have h := hc s (Finsupp.mem_support_iff.mp hs)
  rw [map_smul,prism_point H h]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (point_allowed fun x => toX _ _ (h _))

theorem move_cycle {c : Chain j E} (hc : ChainIn H.domain c) (zc : IsCycle c)
    (toX : ∀ r, ∀ x ∈ H.domain, H.move (r,x) ∈ X)
    (toY : ∀ x ∈ H.domain, H.move (1,x) ∈ Y) :
    ∃ a : Chain j E, ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = c - a :=
  ⟨send H j c,send_inside H hc toY,send_cycle H hc zc,-prism H j c,
    prism_inside H hc toX,by rw [map_neg,boundary_prism H hc zc,neg_sub]⟩
end
end
end Route04.Prism
end
noncomputable section
namespace Route04.Prism
open OMA.S_wp_hodge_conjecture Function Set
open scoped Classical BigOperators Topology
variable {E F G : Type} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    {X : Set E} {Y : Set F} {j : ℕ}
/- H3GraphPrism -/
/-!
## A homotopy with different source and target

Use the graph of the first map in the product. Only values on the
allowed set need agree with the global maps, and the motion only
needs to be continuous at points above that set.
-/
def act (j : ℕ) (f : C(E,F)) : Chain j E →ₗ[ℚ] Chain j F :=
  Finsupp.lmapDomain ℚ ℚ (fun v : Simplex j E => f.comp v)

lemma act_point (f : C(E,F)) (v : Simplex j E) : act j f (point v) = point (f.comp v) := by
  rw [act,point,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
  rfl

lemma act_eq {W : Type} [AddCommGroup W] [Module ℚ W]
    (P Q : Chain j E →ₗ[ℚ] W) (h : ∀ s : Simplex j E, (∀ x, s x ∈ X) → P (point s) = Q (point s))
    {c : Chain j E} (hc : ChainIn X c) : P c = Q c := by
  rw [← expand c,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [map_smul,map_smul,h s (hc s (Finsupp.mem_support_iff.mp hs))]

lemma act_boundary (f : C(E,F)) (b : Chain (j+1) E) :
    boundary j (act (j+1) f b) = act j f (boundary j b) := by
  refine act_eq ((boundary j).comp (act (j+1) f)) ((act j f).comp (boundary j))
    ?_ (show ChainIn univ b from fun _ _ _ => mem_univ _)
  intro s _
  simp only [LinearMap.comp_apply,act_point,boundary_point,map_sum,map_smul]
  rfl

lemma act_in {f : C(E,F)} (h : MapsTo f X Y) {c : Chain j E} (hc : ChainIn X c) :
    ChainIn Y (act j f c) := by
  apply allowed_iff.mp
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro s hs
  rw [map_smul,act_point]
  exact Submodule.smul_mem _ _ (point_allowed fun x => h (hc s (Finsupp.mem_support_iff.mp hs) x))

lemma act_cycle (f : C(E,F)) {c : Chain j E} (zc : IsCycle c) : IsCycle (act j f c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at zc
    change boundary j _ = 0
    rw [act_boundary,zc,map_zero]

lemma act_comp (f : C(E,F)) (g : C(F,G)) (a : C(E,G)) (e : ∀ x ∈ X, g (f x) = a x)
    {c : Chain j E} (hc : ChainIn X c) : act j g (act j f c) = act j a c := by
  refine act_eq ((act j g).comp (act j f)) (act j a) ?_ hc
  intro s h
  simp only [LinearMap.comp_apply,act_point]
  exact congrArg point (ContinuousMap.ext fun x => e _ (h x))

theorem graph_prism (f g : C(E,F)) (H : ℝ × E → F)
    (cont : ∀ t, ∀ x ∈ X, ContinuousAt H (t,x))
    (start : ∀ x ∈ X, H (0,x) = f x) (stop : ∀ x ∈ X, H (1,x) = g x)
    (sendY : ∀ t, ∀ x ∈ X, H (t,x) ∈ Y)
    {c : Chain j E} (hc : ChainIn X c) (zc : IsCycle c) :
    ∃ b : Chain (j+1) F, ChainIn Y b ∧ boundary j b = act j f c - act j g c := by
  let h : C(E,E × F) := ⟨fun x => (x,f x),continuous_id.prodMk f.continuous⟩
  let π : C(E × F,F) := ⟨Prod.snd, continuous_snd⟩
  let K : Motion (E × F) := {
    domain := h '' X
    move := fun p => (p.2.1,H (p.1,p.2.1))
    continuous := by
      rintro t _ ⟨x,hx,rfl⟩
      exact continuous_snd.fst.continuousAt.prodMk
        ((cont t _ hx).comp (f:=fun p : ℝ × E × F => (p.1,p.2.1))
          (x:=(t,h x)) (continuous_fst.prodMk continuous_snd.fst).continuousAt)
    start := by
      rintro _ ⟨x,hx,rfl⟩
      exact Prod.ext rfl (start x hx) }
  have into : ChainIn K.domain (act j h c) := act_in (mapsTo_image h X) hc
  have mov (t) (z) (hz : z ∈ K.domain) : K.move (t,z) ∈ π ⁻¹' Y := by
    obtain ⟨x,hx,rfl⟩ := hz
    exact sendY t x hx
  have end_eq : act j π (send K j (act j h c)) = act j g c := by
    refine act_eq ((act j π).comp ((send K j).comp (act j h))) (act j g) ?_ hc
    intro s hs
    have im (x) : (h.comp s) x ∈ K.domain := ⟨_,hs x,rfl⟩
    simp only [LinearMap.comp_apply,act_point,send_point K im]
    exact congrArg point (ContinuousMap.ext fun x => stop _ (hs x))
  refine ⟨act (j+1) π (-prism K j (act j h c)),act_in (mapsTo_preimage π Y)
    (prism_inside K into mov),?_⟩
  rw [act_boundary,map_neg,boundary_prism K into (act_cycle _ zc),neg_sub,map_sub,
    end_eq,act_comp h π f (fun _ _ => rfl) hc]
end Route04.Prism
end
noncomputable section
namespace Route04.Cap
open OMA.S_wp_hodge_conjecture
open Set Function
open scoped Classical BigOperators Topology
variable {D E F : Type} {j k p δ : ℕ} {s t r ε : ℝ}
section
/- H3CapFaces -/
/-! Vertex injections and their identities under each deleted vertex. -/
open VerifiedStokes.W863BernsteinNatural

variable {n : ℕ}

def first (h : n=j+p) (i : Fin (p+1)) : Fin (n+1) := ⟨i.val,by omega⟩
def last (h : n=j+p) (i : Fin (j+1)) : Fin (n+1) := ⟨p+i.val,by omega⟩
def left (h : n=j+p) (i : Fin (p+1)) : Fin (n+2) := ⟨i.val,by omega⟩
def right (h : n=j+p) (i : Fin (j+1)) : Fin (n+2) := ⟨p+1+i.val,by omega⟩
lemma inc₁ (h : n=j+p) : n+1=j+(p+1) := by omega
lemma inc₂ (h : n=j+p) : n+1=j+1+p := by omega

lemma sum_split {G : Type} [AddCommMonoid G] (h : n=j+p) (g : Fin (n+2) → G) :
    ∑ i, g i = (∑ i, g (left h i)) + ∑ i, g (right h i) := by
  let e : Fin (p+1+(j+1)) ≃ Fin (n+2) := finCongr (by omega)
  rw [← Equiv.sum_comp e g,Fin.sum_univ_add]
  rfl

lemma above_val {m : ℕ} (i : Fin (m+1)) (a : Fin m) :
    (i.succAbove a).val = if a.val < i.val then a.val else a.val+1 := by
  simp only [Fin.succAbove,Fin.lt_def,Fin.val_castSucc]
  split <;> rfl

lemma left_first (h : n=j+p) (i) :
    (left h i).succAbove ∘ first h = first (inc₁ h) ∘ i.castSucc.succAbove := by
  funext a
  apply Fin.ext
  simp only [comp_apply,above_val,first,left,Fin.val_castSucc]

lemma left_last (h : n=j+p) (i) :
    (left h i).succAbove ∘ last h = last (inc₁ h) := by
  funext a
  apply Fin.ext
  simp only [comp_apply,above_val,last,left]
  split <;> omega

lemma right_first (h : n=j+p) (i) :
    (right h i).succAbove ∘ first h = first (inc₂ h) := by
  funext a
  apply Fin.ext
  simp only [comp_apply,above_val,first,right]
  split <;> omega

lemma right_last (h : n=j+p) (i) :
    (right h i).succAbove ∘ last h = last (inc₂ h) ∘ i.succ.succAbove := by
  funext a
  apply Fin.ext
  simp only [comp_apply,above_val,last,right,Fin.val_succ]
  split_ifs <;> omega

lemma first_end (h : n=j+p) :
    first (inc₁ h) ∘ (Fin.last (p+1)).succAbove = first (inc₂ h) := by
  rw [Fin.succAbove_last]
  rfl

lemma last_start (h : n=j+p) :
    last (inc₂ h) ∘ (0 : Fin (j+2)).succAbove = last (inc₁ h) := by
  rw [Fin.succAbove_zero]
  funext i
  apply Fin.ext
  simp only [last,comp_apply,Fin.val_succ]; omega

variable [TopologicalSpace E]

def part (s : Simplex n E) (v : Fin (j+1) → Fin (n+1)) := s.comp (vertexMap v)
lemma part_part (s : Simplex n E) (v : Fin (j+1) → Fin (n+1))
    (w : Fin (p+1) → Fin (j+1)) :
    part (part s v) w = part s (v ∘ w) := by
  apply ContinuousMap.ext
  exact fun x => congrArg s (_root_.stdSimplex.map_comp_apply w v x)

lemma part_face (s : Simplex (n+1) E) (i : Fin (n+2)) :
    simplexFace s i = part s i.succAbove := rfl
end
section
open Prism
section
variable {n : ℕ} [TopologicalSpace E]
variable {A B G : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup G] [Module ℚ G]
/- H3CapLeibniz -/
def eval (f : Simplex n E → A) : Chain n E →ₗ[ℚ] A := Finsupp.linearCombination ℚ f

@[simp] lemma eval_point (f : Simplex n E → A) (v : Simplex n E) :
    eval f (point v) = f v := by
  rw [eval,point,Finsupp.linearCombination_single,one_smul]

def cob (f : Simplex n E → A) (v : Simplex (n+1) E) : A :=
  ∑ i, (-1:ℚ)^i.val • f (simplexFace v i)

lemma cob_eq (f : Simplex n E → A) (v : Simplex (n+1) E) :
    cob f v = eval f (boundary n (point v)) := by
  simp [cob,boundary_point]

def join (h : n=j+p) (b : A →ₗ[ℚ] B →ₗ[ℚ] G)
    (φ : Simplex p E → A) (ψ : Simplex j E → B) (v : Simplex n E) :=
  b (φ (part v (first h))) (ψ (part v (last h)))

theorem leibniz (h : n=j+p) (b : A →ₗ[ℚ] B →ₗ[ℚ] G)
    (φ : Simplex p E → A) (ψ : Simplex j E → B) (v : Simplex (n+1) E) :
    cob (join h b φ ψ) v =
      join (inc₁ h) b (cob φ) ψ v + (-1:ℚ)^p • join (inc₂ h) b φ (cob ψ) v := by
  let L (i : Fin (p+2)) :=
    (-1:ℚ)^i.val • b (φ (simplexFace (part v (first (inc₁ h))) i))
      (ψ (part v (last (inc₁ h))))
  let R (i : Fin (j+2)) :=
    (-1:ℚ)^i.val • b (φ (part v (first (inc₂ h))))
      (ψ (simplexFace (part v (last (inc₂ h))) i))
  have l : join (inc₁ h) b (cob φ) ψ v = ∑ i, L i := by
    simp only [join,cob,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,L]
  have r : join (inc₂ h) b φ (cob ψ) v = ∑ i, R i := by
    simp only [join,cob,map_sum,map_smul,R]
  have edge : L (Fin.last (p+1)) = -((-1:ℚ)^p • R 0) := by
    simp only [L,R,part_face,part_part,first_end h,last_start h,Fin.val_last,Fin.val_zero,
      pow_zero,one_smul,pow_succ,mul_neg_one,neg_smul]
  have a (i : Fin (p+1)) : (-1:ℚ)^(left h i).val •
      join h b φ ψ (simplexFace v (left h i)) = L i.castSucc := by
    simp only [join,L,part_face,part_part,left_first,left_last,Fin.val_castSucc]
    rfl
  have d (i : Fin (j+1)) : (-1:ℚ)^(right h i).val •
      join h b φ ψ (simplexFace v (right h i)) = (-1:ℚ)^p • R i.succ := by
    have e : (right h i).val = p + i.succ.val := by simp only [right,Fin.val_succ]; omega
    simp only [join,R,part_face,part_part,right_first,right_last,e,pow_add,mul_smul]
  rw [cob,sum_split h,l,r,Fin.sum_univ_castSucc L,Fin.sum_univ_succ R,edge,smul_add,
    Finset.smul_sum]
  simp only [a,d]
  abel
end
section
variable {n : ℕ} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace D]
    {X : Set E} {Y : Set F} {φ : Simplex p E → ℚ}
/- H3CapClip -/
def Cocy (X : Set E) (φ : Simplex p E → ℚ) :=
  ∀ v : Simplex (p+1) E, (∀ t, v t ∈ X) → cob φ v = 0

def pre (f : C(F,E)) (φ : Simplex p E → ℚ) (v : Simplex p F) := φ (f.comp v)

def clip (h : n=j+p) (φ : Simplex p E → ℚ) : Chain n E →ₗ[ℚ] Chain j E :=
  eval (join h (LinearMap.lsmul ℚ _) φ point)

lemma clip_point (h : n=j+p) (φ : Simplex p E → ℚ) (v : Simplex n E) :
    clip h φ (point v) = φ (part v (first h)) • point (part v (last h)) := by
  rw [clip,eval_point]; rfl

lemma clip_act (h : n=j+p) (φ : Simplex p E → ℚ) (g : C(F,E)) (c : Chain n F) :
    clip h φ (act n g c) = act j g (clip h (pre g φ) c) := by
  refine act_eq ((clip h φ).comp (act n g)) ((act j g).comp (clip h (pre g φ))) ?_
    (show ChainIn univ c from fun _ _ _ => mem_univ _)
  intro v _
  rw [LinearMap.comp_apply,LinearMap.comp_apply,act_point,clip_point,clip_point,map_smul,act_point]
  rfl

lemma clip_inside (h : n=j+p) (φ : Simplex p E → ℚ) {c : Chain n E}
    (hc : ChainIn X c) : ChainIn X (clip h φ c) := by
  apply allowed_iff.mp
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro v hv
  rw [map_smul,clip_point]
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  exact point_allowed fun _ => hc v (Finsupp.mem_support_iff.mp hv) _

lemma clip_boundary (h : n=j+p) (z : Cocy X φ) {c : Chain (n+1) E}
    (hc : ChainIn X c) :
    clip h φ (boundary n c) = (-1:ℚ)^p • boundary j (clip (inc₂ h) φ c) := by
  refine act_eq ((clip h φ).comp (boundary n))
    ((-1:ℚ)^p • ((boundary j).comp (clip (inc₂ h) φ))) ?_ hc
  intro v hv
  rw [LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.comp_apply,clip_point,map_smul,clip,
    ← cob_eq,leibniz]
  have a : cob φ (part v (first (inc₁ h))) = 0 := z _ (fun _ => hv _)
  have e (s : Simplex (j+1) E) : cob point s = boundary j (point s) := (boundary_point s).symm
  rw [join,a,map_zero,LinearMap.zero_apply,zero_add,join,e]
  rfl
end
end
end Route04.Cap
end
end Solo396137

open OMA.S_wp_hodge_conjecture
open Solo396137.Route04.Prism Solo396137.Route04.Cap

-- A pencil of idempotents gives a prism in X times the idempotent
-- locus. Cap there, so the projection to X retains the original faces.
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1_H3_R1.H2 := by
  classical
  intro n t k X _hk V u hu zu a b cap r L E F G rel h closed
  let D := Prod V E
  let T : Set D := {p | And (Membership.mem X p.1) (p.2 * p.2 = p.2)}
  let pr : ContinuousMap D V := ContinuousMap.fst
  let op : ContinuousMap D E := ContinuousMap.snd
  let graph (f : ContinuousMap V E) := (ContinuousMap.id V).prodMk f
  let scalar := algebraMap Complex E
  have cs : Continuous scalar := continuous_algebraMap Complex E
  let H : Prod Real V -> D :=
    fun p => (p.2, F p.2 + scalar (Complex.ofReal p.1) * (G p.2 - F p.2))
  have path : Continuous H :=
    continuous_snd.prodMk ((F.continuous.comp continuous_snd).add
      ((cs.comp (Complex.continuous_ofReal.comp continuous_fst)).mul ((G.continuous.comp continuous_snd).sub
        (F.continuous.comp continuous_snd))))
  have inside (w : Real) (x : V) (hx : Membership.mem X x) :
      Membership.mem T (H (w,x)) := by
    have e := rel x hx
    have gf : G x * F x = F x + G x - F x * G x :=
      eq_sub_of_add_eq ((add_comm _ _).trans e.2.2)
    have mixed : F x * (G x - F x) + (G x - F x) * F x = G x - F x := by
      rw [mul_sub, sub_mul, e.1, gf]
      abel
    have nil : (G x - F x) * (G x - F x) = 0 := by
      rw [sub_mul, mul_sub, mul_sub, e.1, e.2.1, gf]
      abel
    refine And.intro hx ?_
    change (F x + scalar (Complex.ofReal w) * (G x - F x)) * (F x + scalar (Complex.ofReal w) * (G x - F x)) =
      F x + scalar (Complex.ofReal w) * (G x - F x)
    let c := scalar (Complex.ofReal w)
    have swap (p q : E) : p * (c * q) = c * (p * q) := by
      have comm : c * p = p * c := Algebra.commutes (Complex.ofReal w) p
      rw [<- mul_assoc, <- comm, mul_assoc]
    rw [add_mul, mul_add, mul_assoc c, mul_add, swap, swap, nil, mul_zero,
      add_zero, e.1, add_assoc, <- mul_add, mixed]
  have start (x : V) (_ : Membership.mem X x) : H (0,x) = graph F x := by
    exact Prod.ext rfl (by simp [H, graph, scalar])
  have stop (x : V) (_ : Membership.mem X x) : H (1,x) = graph G x := by
    exact Prod.ext rfl (by simp [H, graph, scalar])
  refine (graph_prism (graph F) (graph G) H (fun _ _ _ => path.continuousAt)
    start stop inside hu zu).elim fun c hc => ?_
  let test := fun s : Simplex k D => h (point (op.comp s))
  have coc : Cocy T test := by
    intro v hv
    have carried : ChainIn T (point v) := allowed_iff.mp (point_allowed hv)
    rw [cob_eq]
    have eq : eval test (boundary k (point v)) =
        (h.comp (act k op)) (boundary k (point v)) := by
      refine act_eq _ _ ?_ (show ChainIn Set.univ _ from fun _ _ _ => Set.mem_univ _)
      intro s _
      rw [eval_point, LinearMap.comp_apply, act_point]
    rw [eq, LinearMap.comp_apply, <- act_boundary]
    exact closed _ (act_in (fun _ hp => hp.2) carried)
  have readout (J : ContinuousMap V E) :
      act t pr (clip (show t+k = t+k from rfl) test (act (t+k) (graph J) u)) =
        cap (h.comp (act k J)) := by
    unfold cap
    refine act_eq (c := u) ((act t pr).comp ((clip (show t+k = t+k from rfl) test).comp
      (act (t+k) (graph J)))) _ ?_ hu
    intro s _
    rw [LinearMap.comp_apply, LinearMap.comp_apply, act_point, clip_point, map_smul, act_point]
    conv_rhs => rw [point, Finsupp.linearCombination_single, one_smul, LinearMap.comp_apply]
    rw [point, Finsupp.smul_single, smul_eq_mul, mul_one]
    simp only [act, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, test, point]
    rfl
  have sign := clip_boundary (show t+k = t+k from rfl) coc hc.1
  let deg : (t+k)+1 = (t+1)+k := by omega
  let w := clip deg test c
  have iw : ChainIn T w := clip_inside deg test hc.1
  let z := act (t+1) pr (HSMul.hSMul ((-1 : Rat)^k) w)
  refine Exists.intro z (And.intro ?_ ?_)
  . exact act_in (fun _ hT => hT.1) (allowed_iff.mp
      ((allowed (t+1) T).smul_mem _ (allowed_iff.mpr iw)))
  . unfold z w
    rw [act_boundary, map_smul, <- sign, hc.2, map_sub, map_sub, readout, readout]
    rfl
