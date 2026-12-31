import OMAReductions.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1_H3_R1

-- Credit: Xavier Butler (@PhantasticUniverse) for the first proof.
-- Credit: @sashaMSU
-- Source: the prism construction in Hatcher, Algebraic Topology §2.1, as suggested by @Zihanbubu.
-- The two vertex maps forget the time coordinate and record the time coordinate.
-- We sum all signed faces by the omitted vertex, cancelling the two internal diagonals.
namespace OMA.Prism
open OMA.S_wp_hodge_conjecture
noncomputable section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {k : ℕ}

def proj (i : Fin (k+1)) (j : Fin (k+2)) : Fin (k+1) :=
  ⟨if j.val ≤ i.val then j.val else j.val - 1, by split <;> omega⟩

def up (i : Fin (k+1)) (j : Fin (k+2)) : Bool := decide (i.val < j.val)

def stair (H : C(ℝ × E,F)) (s : Simplex k E) (i : Fin (k+1)) : Simplex (k+1) F :=
  H.comp ⟨fun x => ((stdSimplex.map (up i) x).val true, s (stdSimplex.map (proj i) x)),
    (((continuous_apply true).comp continuous_subtype_val).comp
      (stdSimplex.continuous_map (up i))).prodMk
        (s.continuous.comp (stdSimplex.continuous_map (proj i)))⟩

theorem faceEval (H : C(ℝ × E,F)) (s : Simplex k E) (i : Fin (k+1))
    (j : Fin (k+2)) (x : BarySimplex k) :
    simplexFace (stair H s i) j x =
    H ((stdSimplex.map (up i ∘ j.succAbove) x).val true,
      s (stdSimplex.map (proj i ∘ j.succAbove) x)) := by
  simp only [simplexFace, stair, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    stdSimplex.map_comp_apply]

theorem diag (H : C(ℝ × E,F)) (s : Simplex k E) (i : Fin (k+1)) (x : BarySimplex k) :
    simplexFace (stair H s i) i.castSucc x =
      H ((stdSimplex.map (fun a : Fin (k+1) => decide (i.val ≤ a.val)) x).val true, s x) ∧
    simplexFace (stair H s i) i.succ x =
      H ((stdSimplex.map (fun a : Fin (k+1) => decide (i.val < a.val)) x).val true, s x) := by
  have p : proj i ∘ i.castSucc.succAbove = id := by
    funext a
    apply Fin.ext
    simp only [Function.comp_apply, Fin.succAbove, proj, id_eq]
    simp only [Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
  have q : proj i ∘ i.succ.succAbove = id := by
    funext a
    apply Fin.ext
    simp only [Function.comp_apply, Fin.succAbove, proj, id_eq]
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
  have u : up i ∘ i.castSucc.succAbove = (fun a => decide (i.val ≤ a.val)) := by
    funext a
    simp only [Function.comp_apply, Fin.succAbove, up]
    simp only [Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, decide_eq_decide] at * <;> omega
  have v : up i ∘ i.succ.succAbove = (fun a => decide (i.val < a.val)) := by
    funext a
    simp only [Function.comp_apply, Fin.succAbove, up]
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, decide_eq_decide] at *
    all_goals omega
  simp only [faceEval, p,q,u,v,stdSimplex.map_id_apply, and_self]
end
end OMA.Prism
namespace OMA.Prism
open OMA.S_wp_hodge_conjecture
noncomputable section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {k : ℕ}

set_option maxHeartbeats 800000 in
theorem side (H : C(ℝ × E,F)) (s : Simplex (k+1) E) (j : Fin (k+2)) (a : Fin (k+1)) :
    let i := j.succAbove a
    simplexFace (stair H s i) (i.castSucc.succAbove j) = stair H (simplexFace s j) a := by
  intro i
  let u := i.castSucc.succAbove j
  have iv : i.val = if a.val < j.val then a.val else a.val + 1 := by
    unfold i
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val,Fin.val_succ]
  have uv : u.val = if j.val < i.val then j.val else j.val + 1 := by
    unfold u
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val,Fin.val_succ]
  have av (t : Fin (k+2)) : (u.succAbove t).val =
      if t.val < u.val then t.val else t.val+1 := by
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val,Fin.val_succ]
  have h : up i ∘ u.succAbove = up a := by
    funext t
    simp only [Function.comp_apply, up, decide_eq_decide, av]
    split_ifs at * <;> omega
  have p : proj i ∘ u.succAbove = j.succAbove ∘ proj a := by
    funext t
    apply Fin.ext
    have jv (l : Fin (k+1)) : (j.succAbove l).val =
        if l.val < j.val then l.val else l.val + 1 := by
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val,Fin.val_succ]
    simp only [Function.comp_apply, jv, proj, av]
    split_ifs at * <;> omega
  ext x
  rw [faceEval]
  change H ((stdSimplex.map (up i ∘ u.succAbove) x).val true,
    s (stdSimplex.map (proj i ∘ u.succAbove) x)) = _
  rw [h,p,← stdSimplex.map_comp_apply]
  rfl

theorem ends (H : C(ℝ × E,F)) (s : Simplex k E) (x : BarySimplex k) :
    simplexFace (stair H s 0) 0 x = H (1,s x) ∧
    simplexFace (stair H s (Fin.last k)) (Fin.last k).succ x = H (0,s x) := by
  have a := (diag H s 0 x).1
  have b := (diag H s (Fin.last k) x).2
  have l (y : Fin (k+1)) : ¬ k < y.val := by omega
  have eval (f : Fin (k+1) → Bool) : (stdSimplex.map f x).val true =
      ∑ y : Fin (k+1) with f y = true, x.val y := FunOnFinite.linearMap_apply_apply ℝ ℝ f x.val true
  simp [eval,x.property.2,l] at a b
  exact ⟨a,b⟩
end
end OMA.Prism
namespace OMA.Prism
variable {M : Type} [AddCommGroup M] {k : ℕ}

theorem splitFaces (B : Fin (k+1) → Fin (k+2) → M)
    (cancel : ∀ a : Fin k, B a.succ a.succ.castSucc = -B a.castSucc a.castSucc.succ) :
    (∑ i, ∑ j, B i j) =
      B 0 0 + B (Fin.last k) (Fin.last k).succ +
      ∑ j : Fin (k+1), ∑ a : Fin k, B (j.succAbove a) ((j.succAbove a).castSucc.succAbove j) := by
  let R (i j : Fin (k+1)) := if i = j then (0:M) else B i (i.castSucc.succAbove j)
  have pick (i : Fin (k+1)) :
      ∑ j, B i j = B i i.castSucc + B i i.succ + ∑ j, R i j := by
    rw [Fin.sum_univ_succAbove (B i) i.castSucc, Fin.sum_univ_succAbove (R i) i,
      Fin.sum_univ_succAbove (fun j => B i (i.castSucc.succAbove j)) i]
    simp [R, Fin.ne_succAbove, add_assoc]
  simp_rw [pick]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_comm (f := R)]
  congr 1
  · rw [Fin.sum_univ_succ (fun i => B i i.castSucc),
        Fin.sum_univ_castSucc (fun i => B i i.succ)]
    simp_rw [cancel, Finset.sum_neg_distrib]
    change B 0 0 + -_ + (_ + _) = _
    rw [add_assoc, ← add_assoc (-_),neg_add_cancel,zero_add]
  · apply Finset.sum_congr rfl
    intro j _
    rw [Fin.sum_univ_succAbove _ j]
    simp [R,Fin.succAbove_ne]
end OMA.Prism
namespace OMA.Prism
open OMA.S_wp_hodge_conjecture
noncomputable section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {k : ℕ}

def tile (H : C(ℝ × E,F)) (s : Simplex k E) : Chain (k+1) F :=
  ∑ i : Fin (k+1), Finsupp.single (stair H s i) ((-1:ℚ)^i.val)

def piece (H : C(ℝ × E,F)) (s : Simplex k E) (i : Fin (k+1)) (j : Fin (k+2)) :
    Chain k F := Finsupp.single (simplexFace (stair H s i) j)
      ((-1:ℚ)^i.val * (-1:ℚ)^j.val)

theorem sq (i : ℕ) : (-1:ℚ)^i * (-1:ℚ)^i = 1 := by rw [← mul_pow];simp

theorem formula (H : C(ℝ × E,F)) (s : Simplex k E) (f g : C(E,F))
    (hf : ∀ x, H (0,s x) = f (s x)) (hg : ∀ x, H (1,s x) = g (s x)) :
    boundary k (tile H s) =
      Finsupp.single (g.comp s) (1:ℚ) - Finsupp.single (f.comp s) (1:ℚ) +
      ∑ j : Fin (k+1), ∑ a : Fin k, piece H s (j.succAbove a)
        ((j.succAbove a).castSucc.succAbove j) := by
  have c (a : Fin k) : piece H s a.succ a.succ.castSucc =
      -piece H s a.castSucc a.castSucc.succ := by
    have e : simplexFace (stair H s a.succ) a.succ.castSucc =
        simplexFace (stair H s a.castSucc) a.castSucc.succ := by
      ext x
      rw [(diag H s a.succ x).1,(diag H s a.castSucc x).2]
      simp only [Fin.val_succ, Fin.val_castSucc,Nat.succ_le_iff]
    simp only [piece,e,Fin.val_castSucc,Fin.val_succ,← Finsupp.single_neg]
    congr 1
    rw [pow_succ]
    ring
  have b : boundary k (tile H s) = ∑ i, ∑ j, piece H s i j := by
    simp only [tile, boundary,map_sum,Finsupp.linearCombination_single,Finset.smul_sum,
      Finsupp.smul_single,smul_eq_mul,piece]
  have e₁ : simplexFace (stair H s 0) 0 = g.comp s := by
    ext x
    exact (ends H s x).1.trans (hg x)
  have e₀ : simplexFace (stair H s (Fin.last k)) (Fin.last k).succ = f.comp s := by
    ext x
    exact (ends H s x).2.trans (hf x)
  rw [b,splitFaces _ c]
  congr 1
  unfold piece
  rw [e₁,e₀]
  simp [pow_succ, sq, sub_eq_add_neg]

theorem sign (j : Fin (k+2)) (a : Fin (k+1)) :
    (-1:ℚ)^(j.succAbove a).val * (-1:ℚ)^((j.succAbove a).castSucc.succAbove j).val =
      -((-1:ℚ)^j.val * (-1:ℚ)^a.val) := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val,Fin.val_succ]
  split_ifs <;> first | omega | (simp only [pow_succ];ring)

def prism (H : C(ℝ × E,F)) (k : ℕ) : Chain k E →ₗ[ℚ] Chain (k+1) F :=
  Finsupp.linearCombination ℚ (tile H)

theorem sideSum (H : C(ℝ × E,F)) (s : Simplex (k+1) E) :
    (∑ j : Fin (k+2), ∑ a : Fin (k+1), piece H s (j.succAbove a)
        ((j.succAbove a).castSucc.succAbove j)) =
      -prism H k (boundary k (Finsupp.single s 1)) := by
  simp only [prism,boundary,Finsupp.linearCombination_single,one_smul,map_sum,tile,
    Finset.smul_sum,Finsupp.smul_single,smul_eq_mul,piece,side,sign,
    Finsupp.single_neg,Finset.sum_neg_distrib]
end
end OMA.Prism
namespace OMA.Prism
open OMA.S_wp_hodge_conjecture
noncomputable section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {k : ℕ}

def wall (H : C(ℝ × E,F)) : ∀ n : ℕ, Chain n E →ₗ[ℚ] Chain n F
  | 0 => 0
  | n+1 => (prism H n).comp (boundary n)

theorem supported (H : C(ℝ × E,F)) (S : Set E) (T : Set F)
    (h : ∀ z ∈ S, ∀ t ∈ Set.Icc (0:ℝ) 1, H (t,z) ∈ T)
    (c : Chain k E) (hc : ChainIn S c) : ChainIn T (-prism H k c) := by
  intro t ht x
  by_contra hn
  apply ht
  simp only [prism, Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.neg_apply,
    Finsupp.finsetSum_apply, neg_eq_zero]
  apply Finset.sum_eq_zero
  intro s hs
  rw [Finsupp.smul_apply]
  suffices tile H s t = 0 by rw [this,smul_zero]
  rw [tile,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply Finsupp.single_eq_of_ne
  rintro rfl
  apply hn
  let w := stdSimplex.map (up i) x
  have hw := w.property.2
  rw [Fintype.sum_bool] at hw
  exact h _ (hc s (Finsupp.mem_support_iff.mp hs) _) _
    ⟨w.property.1 true, hw ▸ le_add_of_nonneg_right (w.property.1 false)⟩

theorem onSupport (c : Chain k E) (A B : Chain k E →ₗ[ℚ] Chain k F)
    (h : ∀ s, c s ≠ 0 → A (Finsupp.single s 1) = B (Finsupp.single s 1)) :
    A c = B c := by
  rw [← c.sum_single]
  simp only [Finsupp.sum,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  simpa only [← map_smul,Finsupp.smul_single,smul_eq_mul,mul_one] using
    congrArg (fun y => c s • y) (h s (Finsupp.mem_support_iff.mp hs))

theorem result (S : Set E) (T : Set F) (c : Chain k E) (hc : ChainIn S c)
    (cy : IsCycle c) (f g : C(E,F)) (H : C(ℝ × E,F))
    (h : ∀ z ∈ S, H (0,z) = f z ∧ H (1,z) = g z ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, H (t,z) ∈ T) :
    ∃ b : Chain (k+1) F, ChainIn T b ∧ boundary k b =
      (Finsupp.linearCombination ℚ (fun s : Simplex k E => Finsupp.single (f.comp s) (1:ℚ))) c -
      (Finsupp.linearCombination ℚ (fun s : Simplex k E => Finsupp.single (g.comp s) (1:ℚ))) c := by
  refine ⟨_,supported H S T (fun z hz => (h z hz).2.2) c hc,?_⟩
  let push (u : C(E,F)) : Chain k E →ₗ[ℚ] Chain k F :=
    Finsupp.linearCombination ℚ (fun s => Finsupp.single (u.comp s) (1:ℚ))
  have hz : wall H k c = 0 := by
    cases k with
    | zero => rfl
    | succ n =>
      change boundary n c = 0 at cy
      change prism H n (boundary n c) = 0
      rw [cy,map_zero]
  have eq : ((boundary k).comp (prism H k)) c = (push g - push f - wall H k) c := by
    apply onSupport
    intro s hs
    simp only [LinearMap.comp_apply,LinearMap.sub_apply,push,prism,Finsupp.linearCombination_single,
      one_smul]
    rw [formula H s f g (fun x => (h _ (hc s hs x)).1) (fun x => (h _ (hc s hs x)).2.1)]
    cases k with
    | zero => simp [wall]
    | succ n => rw [sideSum,wall,LinearMap.comp_apply,sub_eq_add_neg,sub_eq_add_neg]
  simp only [LinearMap.comp_apply,LinearMap.sub_apply,hz,sub_zero] at eq
  rw [map_neg,eq,neg_sub]
end
end OMA.Prism
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1_H3_R1.H2 := by
  intro E F _ _ S T k c
  exact OMA.Prism.result S T c
