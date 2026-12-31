import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R3_H1_R1
import Mathlib

-- Reduction wp-hodge-conjecture.R1.H3.R1.H2.R3.H1.R1.H2.R1 of step wp-hodge-conjecture.R1.H3.R1.H2.R3.H1.R1.H2
-- Credit: @Zihanbubu

/-!
Relative period separation for the second step of #405992.
Original Hodge problem #36594. This is a conditional reduction.

Use neighborhood retractions to move the obstruction out to open
subsets of Euclidean space. A singular prism compares the two maps
on a small neighborhood of Y. Thus even adding ANY chain in that
neighborhood to a boundary in the larger one cannot give c.
Rational duality gives a cocycle annihilating both summands, taking
value one on c. Apply absolute integration surjectivity, then use
absolute injectivity on the smaller open set to kill the form near
Y by an exact shift. Stokes preserves its normalization.

H1 concerns projective sets alone. H2 and H3 concern separate open
sets, without a relative cycle hypothesis. H4 concerns smooth cycles.
See Hatcher, Algebraic Topology, Section 2.1 for prism conventions.
Coordinates and compactness adapted from #327251, #399891 and #110080.
The prism argument is shared with my work on #405629 and #408290.
-/

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3_H1_R1_H2_R1

open OMA.S_wp_hodge_conjecture
open Set Filter Topology Metric

-- Euclidean neighborhood retractions of projective algebraic sets.
def H1 : Prop :=
  ∀ n Z, ProjAlg n Z → ∃ p : C(HSpace n,HSpace n),
    ∀ z ∈ Z, p z = z ∧ ∀ᶠ y in 𝓝 z, p y ∈ Z

-- Surjectivity of integration on open sets, near a compact subset.
def H2 : Prop :=
  ∀ n j (U K : Set (HSpace n)), IsOpen U → IsCompact K → K ⊆ U →
    ∀ L : Chain j (HSpace n) →ₗ[ℚ] ℚ,
    (∀ b, ChainIn U b → L (boundary j b)=0) →
    ∃ (ω : AmbientForm (HSpace n) j) (W : Set (HSpace n)),
      (∀ r : ℕ, ContDiff ℝ r ω) ∧ IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧
      (∀ x ∈ W, extDeriv ω x = 0) ∧
      ∀ c, ChainIn W c → IsSmoothChain c → IsCycle c → period ω c = (L c : ℂ)

-- Injectivity on open sets, with a primitive cut off near a compact set.
def H3 : Prop :=
  ∀ n j (V K : Set (HSpace n)), IsOpen V → IsCompact K → K ⊆ V →
    ∀ ω : AmbientForm (HSpace n) (j+1), (∀ r : ℕ, ContDiff ℝ r ω) →
    (∀ x ∈ V, extDeriv ω x=0) →
    (∀ c, ChainIn V c → IsSmoothChain c → IsCycle c → period ω c=0) →
    ∃ (η : AmbientForm (HSpace n) j) (W : Set (HSpace n)), (∀ r : ℕ, ContDiff ℝ r η) ∧
      (∀ r : ℕ, ContDiff ℝ r (extDeriv η)) ∧ IsOpen W ∧ K ⊆ W ∧
      ∀ x ∈ W, ω x + extDeriv η x = 0

-- Stokes on smooth cycles, in the form of invariance under an exact shift.
def H4 : Prop :=
  ∀ n j (c : Chain (j+1) (HSpace n)), IsSmoothChain c → IsCycle c →
    ∀ (ω : AmbientForm (HSpace n) (j+1)) (η : AmbientForm (HSpace n) j),
      (∀ r : ℕ, ContDiff ℝ r ω) → (∀ r : ℕ, ContDiff ℝ r η) →
      period (ω + extDeriv η) c = period ω c

noncomputable section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {k : ℕ}
private def idx (i : Fin (k+1)) (j : Fin (k+2)) : Fin (k+1) :=
  ⟨if j.val ≤ i.val then j.val else j.val-1,by split <;> omega⟩
private def ht (i : Fin (k+1)) (j : Fin (k+2)) : Fin 2 :=
  ⟨if j.val ≤ i.val then 1 else 0,by split <;> omega⟩

private def stepP (H : C(ℝ × E,F)) (s : Simplex k E) (i : Fin (k+1)) :
    Simplex (k+1) F := ⟨fun x => H ((stdSimplex.map (ht i) x).val 1,
      s (stdSimplex.map (idx i) x)), by
    have e := stdSimplex.continuous_map (S:=ℝ) (idx i)
    have h := stdSimplex.continuous_map (S:=ℝ) (ht i)
    exact H.continuous.comp (((continuous_apply 1).comp (continuous_subtype_val.comp h)).prodMk (s.continuous.comp e))⟩

private lemma upval (i : Fin (k+1)) (j : Fin k) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val+1 := by
  split
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def,Fin.val_castSucc]; omega)]; rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simp only [Fin.le_def,Fin.val_castSucc]; omega)]; rfl

private lemma middleP (H : C(ℝ × E,F)) (s : Simplex k E) (i : Fin k) :
    simplexFace (stepP H s i.castSucc) i.castSucc.succ =
      simplexFace (stepP H s i.succ) i.succ.castSucc := by
  have a : (ht i.castSucc).comp i.castSucc.succ.succAbove =
      (ht i.succ).comp i.succ.castSucc.succAbove := by
    funext j
    apply Fin.ext
    simp only [Function.comp_apply,ht,upval,Fin.val_succ,Fin.val_castSucc]
    split_ifs <;> omega
  have b : (idx i.castSucc).comp i.castSucc.succ.succAbove =
      (idx i.succ).comp i.succ.castSucc.succAbove := by
    funext j
    apply Fin.ext
    simp only [Function.comp_apply,idx,upval,Fin.val_succ,Fin.val_castSucc]
    split_ifs <;> omega
  apply ContinuousMap.ext
  intro x
  simp only [simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,stepP,
    stdSimplex.map_comp_apply,a,b]

private def swapP (x : Fin (k+2) × Fin (k+1)) : Fin (k+2) × Fin (k+1) :=
  (x.1.succAbove x.2,⟨if x.2.val < x.1.val then x.1.val-1 else x.1.val,by split <;> omega⟩)
private lemma swapTwice : Function.Involutive (swapP (k:=k)) := by
  rintro ⟨i,j⟩
  apply Prod.ext <;> apply Fin.ext <;> simp only [swapP,upval] <;> split_ifs <;> omega

set_option maxHeartbeats 750000 in
private lemma skipP (H : C(ℝ × E,F)) (s : Simplex (k+1) E)
    (i : Fin (k+2)) (j : Fin (k+1)) :
    simplexFace (stepP H s i) (i.succ.succAbove (i.succAbove j)) =
      stepP H (simplexFace s (swapP (i,j)).1) (swapP (i,j)).2 := by
  have a : (ht i).comp (i.succ.succAbove (i.succAbove j)).succAbove =
      ht (swapP (i,j)).2 := by
    funext v
    apply Fin.ext
    simp only [Function.comp_apply,ht,swapP,upval,Fin.val_succ]
    split_ifs <;> omega
  have b : (idx i).comp (i.succ.succAbove (i.succAbove j)).succAbove =
      (swapP (i,j)).1.succAbove.comp (idx (swapP (i,j)).2) := by
    funext v
    apply Fin.ext
    simp only [Function.comp_apply,idx,swapP,upval,Fin.val_succ]
    split_ifs <;> omega
  apply ContinuousMap.ext
  intro x
  simp only [simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,stepP,
    stdSimplex.map_comp_apply,a,b]


private lemma endsP (H : C(ℝ × E,F)) (s : Simplex k E) (f g : C(E,F))
    (ha : ∀ x, H (0,s x) = f (s x)) (hb : ∀ x, H (1,s x) = g (s x)) :
    simplexFace (stepP H s 0) 0 = f.comp s ∧
    simplexFace (stepP H s (Fin.last k)) (Fin.last (k+1)) = g.comp s := by
  have a : (ht (0:Fin (k+1))).comp (0:Fin (k+2)).succAbove = fun _ => 0 := by
    funext j
    apply Fin.ext
    simp [ht]
  have b : (idx (0:Fin (k+1))).comp (0:Fin (k+2)).succAbove = id := by
    funext j
    apply Fin.ext
    simp [idx]
  have c : (ht (Fin.last k)).comp (Fin.last (k+1)).succAbove = fun _ => 1 := by
    funext j
    apply Fin.ext
    simp only [Function.comp_apply,ht,upval,Fin.val_last,Fin.val_one]
    split_ifs <;> omega
  have d : (idx (Fin.last k)).comp (Fin.last (k+1)).succAbove = id := by
    funext j
    apply Fin.ext
    simp only [Function.comp_apply,idx,upval,Fin.val_last,id_eq]
    split_ifs <;> omega
  constructor
  · ext1 x
    simp only [simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,stepP,
      stdSimplex.map_comp_apply,a,b,stdSimplex.map_id_apply]
    have e : (stdSimplex.map (fun _ : Fin (k+1) => (0:Fin 2)) x).val 1 = 0 := by
      change FunOnFinite.linearMap ℝ ℝ _ x.val (1:Fin 2) = 0
      simp [FunOnFinite.linearMap_apply_apply]
    rw [e]
    exact ha _
  · ext1 x
    simp only [simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,stepP,
      stdSimplex.map_comp_apply,c,d,stdSimplex.map_id_apply]
    have e : (stdSimplex.map (fun _ : Fin (k+1) => (1:Fin 2)) x).val 1 = 1 := by
      change FunOnFinite.linearMap ℝ ℝ _ x.val (1:Fin 2) = 1
      simp [FunOnFinite.linearMap_apply_apply,x.property.2]
    rw [e]
    exact hb _

private abbrev oneP {D : Type} [TopologicalSpace D] {j : ℕ} (s : Simplex j D) :=
  Finsupp.single s (1:ℚ)

private def prism (H : C(ℝ × E,F)) (j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+1) F :=
  Finsupp.linearCombination ℚ (fun s =>
    ∑ i, (-1:ℚ)^i.val • oneP (stepP H s i))

private lemma prism_gen (H : C(ℝ × E,F)) (s : Simplex k E) :
    prism H k (oneP s) = ∑ i, (-1:ℚ)^i.val • oneP (stepP H s i) := by
  simp [prism,oneP,Finsupp.linearCombination_single]

private lemma bd_gen {D : Type} [TopologicalSpace D] (s : Simplex (k+1) D) :
    boundary k (oneP s) = ∑ i, (-1:ℚ)^i.val • oneP (simplexFace s i) := by
  simp [boundary,oneP,Finsupp.linearCombination_single,Finsupp.smul_single]

private lemma prism_mem (H : C(ℝ × E,F)) (s : Simplex k E)
    (T : Set F) (h : ∀ x, ∀ t ∈ Icc (0:ℝ) 1, H (t,s x) ∈ T) :
    ChainIn T (prism H k (oneP s)) := by
  intro r hr y
  by_contra hy
  apply hr
  rw [prism_gen,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have e : r ≠ stepP H s i := by
    rintro rfl
    apply hy
    apply h
    let t := stdSimplex.map (ht i) y
    refine ⟨t.property.1 _,?_⟩
    have z := t.property.2
    rw [Fin.sum_univ_two] at z
    exact (le_add_of_nonneg_left (t.property.1 0)).trans z.le
  simp [oneP,Finsupp.single_eq_of_ne e]

private lemma weightedFace (H : C(ℝ × E,F)) (s : Simplex k E)
    (i : Fin (k+1)) :
    (-1:ℚ)^i.val • boundary k (oneP (stepP H s i)) =
    oneP (simplexFace (stepP H s i) i.castSucc) -
    oneP (simplexFace (stepP H s i) i.succ) +
    ∑ j : Fin k, (-1:ℚ)^(i.val+(i.succ.succAbove (i.succAbove j)).val) •
      oneP (simplexFace (stepP H s i) (i.succ.succAbove (i.succAbove j))) := by
  have e : (-1:ℚ)^i.val * (-1:ℚ)^i.val = 1 := by rw [← mul_pow]; norm_num
  have ei : i.succ.succAbove i = i.castSucc :=
    Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ]; omega)
  rw [bd_gen,Fin.sum_univ_succAbove _ i.succ,Fin.sum_univ_succAbove _ i,ei]
  simp only [smul_add,Fin.val_succ,Fin.val_castSucc,Finset.smul_sum,smul_smul,
    pow_succ,← mul_assoc,e,one_smul,one_mul,neg_one_smul,pow_add]
  abel

private lemma outerP (H : C(ℝ × E,F)) (s : Simplex k E) (f g : C(E,F))
    (ha : ∀ x, H (0,s x) = f (s x)) (hb : ∀ x, H (1,s x) = g (s x)) :
    (∑ i : Fin (k+1), (oneP (simplexFace (stepP H s i) i.castSucc) -
         oneP (simplexFace (stepP H s i) i.succ))) = oneP (f.comp s) - oneP (g.comp s) := by
  obtain ⟨h0,h1⟩ := endsP H s f g ha hb
  rw [Finset.sum_sub_distrib,Fin.sum_univ_succ,
    Fin.sum_univ_castSucc (fun i => oneP (simplexFace (stepP H s i) i.succ))]
  have hc : (∑ i : Fin k, oneP (simplexFace (stepP H s i.castSucc) i.castSucc.succ)) =
      ∑ i : Fin k, oneP (simplexFace (stepP H s i.succ) i.succ.castSucc) :=
    Finset.sum_congr rfl (fun i _ => congrArg _ (middleP H s i))
  rw [hc, show (0:Fin (k+1)).castSucc = 0 from rfl,
    show (Fin.last k).succ = Fin.last (k+1) from rfl,h0,h1]
  abel

private lemma signP (i : Fin (k+2)) (j : Fin (k+1)) :
    (-1:ℚ)^(i.val+(i.succ.succAbove (i.succAbove j)).val) =
    -((-1:ℚ)^(swapP (i,j)).1.val * (-1:ℚ)^(swapP (i,j)).2.val) := by
  rw [← pow_add]
  rw [show i.val+(i.succ.succAbove (i.succAbove j)).val =
        (swapP (i,j)).1.val+(swapP (i,j)).2.val+1 by
          simp only [swapP,upval,Fin.val_succ];split_ifs <;> omega,pow_succ]
  ring

private lemma prism_eq (H : C(ℝ × E,F)) (s : Simplex (k+1) E) (f g : C(E,F))
    (ha : ∀ x, H (0,s x) = f (s x)) (hb : ∀ x, H (1,s x) = g (s x)) :
    boundary (k+1) (prism H (k+1) (oneP s)) =
      oneP (f.comp s) - oneP (g.comp s) - prism H k (boundary k (oneP s)) := by
  let e : Equiv.Perm (Fin (k+2) × Fin (k+1)) := ⟨swapP,swapP,swapTwice,swapTwice⟩
  let v := fun x : Fin (k+2) × Fin (k+1) => ((-1:ℚ)^x.1.val * (-1:ℚ)^x.2.val) •
    oneP (stepP H (simplexFace s x.1) x.2)
  have aux : (∑ i, ∑ j, v (swapP (i,j))) = ∑ i, ∑ j, v (i,j) := by
    have e' := Equiv.sum_comp e v
    simp only [Fintype.sum_prod_type] at e'
    exact e'
  rw [prism_gen,map_sum]
  simp only [map_smul,weightedFace,Finset.sum_add_distrib,outerP H s f g ha hb,
    skipP,signP,neg_smul,Finset.sum_neg_distrib]
  rw [bd_gen,map_sum]
  simp only [map_smul,prism_gen,Finset.smul_sum,smul_smul]
  rw [aux,sub_eq_add_neg (oneP (f.comp s) - oneP (g.comp s))]


private def imageP (f : C(E,F)) (k : ℕ) : Chain k E →ₗ[ℚ] Chain k F :=
  Finsupp.linearCombination ℚ (fun s : Simplex k E => oneP (f.comp s))

private lemma imageP_gen (f : C(E,F)) (s : Simplex k E) :
    imageP f k (oneP s) = oneP (f.comp s) := by
  simp [imageP,oneP,Finsupp.linearCombination_single]

private lemma apply_supported {S : Set E} {G : Type} [AddCommGroup G] [Module ℚ G]
    (c : Chain k E) (hc : ChainIn S c) (f g : Chain k E →ₗ[ℚ] G)
    (h : ∀ s : Simplex k E, (∀ x, s x ∈ S) → f (oneP s)=g (oneP s)) :
    f c = g c := by
  have e : c = ∑ s ∈ c.support, c s • oneP s := by
    classical
    ext x
    simp [oneP,Finsupp.smul_single,Finsupp.finsetSum_apply,Finsupp.single_apply,
      Finsupp.mem_support_iff]
  rw [e,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [map_smul,map_smul,h _ (hc s (Finsupp.mem_support_iff.mp hs))]



private def cut {a b : ℕ} (f : Fin (a+1) → Fin (b+1)) :
    C(BarySimplex a,BarySimplex b) :=
  ⟨stdSimplex.map f, stdSimplex.continuous_map _⟩

private lemma cutCut {a b c d : ℕ} {E : Type} [TopologicalSpace E]
    (s : Simplex c E) (f : Fin (b+1) → Fin (c+1)) (g : Fin (a+1) → Fin (b+1))
    (h : Fin (d+1) → Fin (c+1)) (k : Fin (a+1) → Fin (d+1))
    (p : ∀ i, f (g i) = h (k i)) :
    (s.comp (cut f)).comp (cut g) = (s.comp (cut h)).comp (cut k) := by
  apply ContinuousMap.ext
  intro x
  change s (stdSimplex.map f (stdSimplex.map g x)) =
    s (stdSimplex.map h (stdSimplex.map k x))
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply,
    show f.comp g = h.comp k from funext p]




private lemma bd_sq_gen (s : Simplex (k+2) E) :
    boundary k (boundary (k+1) (oneP s)) = 0 := by
  let e : Equiv.Perm (Fin (k+3) × Fin (k+2)) := ⟨swapP,swapP,swapTwice,swapTwice⟩
  let v := fun x : Fin (k+3) × Fin (k+2) => ((-1:ℚ)^x.1.val * (-1:ℚ)^x.2.val) •
    oneP (simplexFace (simplexFace s x.1) x.2)
  have aux (x : Fin (k+3) × Fin (k+2)) : v (e x) = -v x := by
    obtain ⟨i,j⟩ := x
    have a : simplexFace (simplexFace s (swapP (i,j)).1) (swapP (i,j)).2 =
        simplexFace (simplexFace s i) j := by
      apply cutCut
      intro l
      apply Fin.ext
      simp only [swapP,upval]
      split_ifs <;> omega
    have b : (-1:ℚ)^(swapP (i,j)).1.val * (-1:ℚ)^(swapP (i,j)).2.val =
        -((-1:ℚ)^i.val * (-1:ℚ)^j.val) := by
      rw [← pow_add,← pow_add]
      by_cases u : j.val < i.val
      · rw [show i.val+j.val = (swapP (i,j)).1.val+(swapP (i,j)).2.val+1 by
          simp only [swapP,upval];split_ifs <;> omega,pow_succ]
        ring
      · rw [show (swapP (i,j)).1.val+(swapP (i,j)).2.val = i.val+j.val+1 by
          simp only [swapP,upval];split_ifs <;> omega,pow_succ]
        ring
    change v (swapP (i,j)) = _
    simp only [v,a,b,neg_smul]
  have q := Equiv.sum_comp e v
  simp only [aux,Finset.sum_neg_distrib] at q
  have u : (2:ℚ) • (∑ i, v i) = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp q
  have w := (smul_eq_zero.mp u).resolve_left (by norm_num)
  simp only [bd_gen,map_sum,map_smul,Finset.smul_sum,smul_smul]
  rw [Fintype.sum_prod_type] at w
  exact w

private lemma bd_sq (c : Chain (k+2) E) :
    boundary k (boundary (k+1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy,add_zero]
  | single s a =>
    rw [show Finsupp.single s a = a • oneP s by simp [oneP,Finsupp.smul_single],
      map_smul,map_smul,bd_sq_gen,smul_zero]

private def allOn {K : Type} (p : K → Prop) (c : K →₀ ℚ) := ∀ s, c s ≠ 0 → p s
section Closure
variable {K D : Type} {p : K → Prop} {a b : K →₀ ℚ}
private lemma onAdd (x : allOn p a) (y : allOn p b) : allOn p (a+b) := by
  intro s h
  by_cases u : a s = 0
  · exact y s (by simpa [u] using h)
  exact x s u
private lemma onSum (t : Finset D) (f : D → K →₀ ℚ)
    (h : ∀ i ∈ t, allOn p (f i)) : allOn p (∑ i ∈ t, f i) := by
  intro s hs
  by_contra hn
  apply hs
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero (fun i hi => Classical.byContradiction fun ne => hn (h i hi s ne))
private lemma onSmul (r : ℚ) (h : allOn p a) : allOn p (r • a) := by
  intro s hs
  exact h s (fun z => hs (by simp [z]))
private lemma onApply {c : D →₀ ℚ} (f : (D →₀ ℚ) →ₗ[ℚ] K →₀ ℚ)
    (h : ∀ s, c s ≠ 0 → allOn p (f (Finsupp.single s 1))) : allOn p (f c) := by
  have z : c = ∑ s ∈ c.support, c s • Finsupp.single s (1:ℚ) := by
    classical
    ext x
    simp [Finsupp.smul_single,Finsupp.finsetSum_apply,Finsupp.single_apply,Finsupp.mem_support_iff]
  rw [z,map_sum]
  apply onSum
  intro i hi
  rw [map_smul]
  exact onSmul _ (h i (Finsupp.mem_support_iff.mp hi))
end Closure

private lemma onOne {p : Simplex k E → Prop} {s : Simplex k E} (h : p s) :
    allOn p (oneP s) := by
  intro t ht
  by_cases e : t = s
  · exact e.symm ▸ h
  · exact (ht (Finsupp.single_eq_of_ne e)).elim

private lemma push_bd (f : C(E,F)) (c : Chain (k+1) E) :
    boundary k (imageP f _ c) = imageP f _ (boundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single s a =>
    rw [show Finsupp.single s a = a • oneP s by simp [oneP,Finsupp.smul_single]]
    simp only [map_smul,imageP_gen,bd_gen,map_sum]
    rfl

private lemma push_support {X : Set E} {Y : Set F} (f : C(E,F)) (h : MapsTo f X Y)
    {c : Chain k E} (hc : ChainIn X c) : ChainIn Y (imageP f _ c) := by
  change allOn (fun s : Simplex k F => ∀ y, s y ∈ Y) (imageP f k c)
  apply onApply
  intro s hs
  rw [imageP_gen]
  exact onOne (fun x => h (hc _ hs x))

-- The singular prism lemma. No algebraicity, finiteness of a cover,
-- differential forms, or constraints on diameters are involved.
private def GeneralPrism : Prop :=
  ∀ (E F : Type) [TopologicalSpace E] [TopologicalSpace F]
    (S : Set E) (T : Set F) (k : ℕ) (c : Chain k E),
    ChainIn S c → IsCycle c →
    ∀ (f g : C(E,F)) (H : C(ℝ × E,F)),
    (∀ z ∈ S, H (0,z) = f z ∧ H (1,z) = g z ∧ ∀ t ∈ Icc (0:ℝ) 1, H (t,z) ∈ T) →
    ∃ b : Chain (k+1) F, ChainIn T b ∧ boundary k b =
      (Finsupp.linearCombination ℚ (fun s : Simplex k E => Finsupp.single (f.comp s) (1:ℚ))) c -
      (Finsupp.linearCombination ℚ (fun s : Simplex k E => Finsupp.single (g.comp s) (1:ℚ))) c

private theorem singularPrism : GeneralPrism := by
  intro E F te tf S T k c hc cy f g H h
  refine ⟨prism H k c,?_,?_⟩
  · intro r hr y
    by_contra hy
    apply hr
    rw [prism,Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro s hs
    have z := prism_mem H s T (fun x => (h _ (hc _ (Finsupp.mem_support_iff.mp hs) x)).2.2)
    have v : prism H k (oneP s) r = 0 := by
      by_contra hn
      exact hy (z r hn y)
    rw [prism_gen] at v
    rw [Finsupp.smul_apply,v,smul_zero]
  change boundary k (prism H k c) = imageP f k c - imageP g k c
  cases k with
  | zero =>
    apply apply_supported c hc ((boundary 0).comp (prism H 0)) (imageP f 0 - imageP g 0)
    intro s hs
    rw [LinearMap.comp_apply,LinearMap.sub_apply,imageP_gen,imageP_gen,prism_gen,map_sum]
    simp only [map_smul,weightedFace,Fin.sum_univ_zero,add_zero]
    exact outerP H s f g (fun x => (h _ (hs x)).1) (fun x => (h _ (hs x)).2.1)
  | succ k =>
    have z := apply_supported c hc ((boundary (k+1)).comp (prism H (k+1)))
      (imageP f (k+1) - imageP g (k+1) - (prism H k).comp (boundary k)) (by
        intro s hs
        rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.sub_apply,imageP_gen,imageP_gen,
          LinearMap.comp_apply]
        exact prism_eq H s f g (fun x => (h _ (hs x)).1) (fun x => (h _ (hs x)).2.1))
    change boundary k c=0 at cy
    simpa only [LinearMap.comp_apply,LinearMap.sub_apply,cy,map_zero,sub_zero] using z

end

-- Neighborhood retract property, with an ambient continuous extension.

private lemma normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

private lemma eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

private lemma cont_proj {n : ℕ} {z : Fin (n+1) → ℂ} (nz : z ≠ 0) : ContinuousAt projPt z := by
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)

private lemma same_line {n : ℕ} {z w : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
  projPt z = projPt w → ∃ α : ℂ, α ≠ 0 ∧ ∀ i, z i = α * w i := by
  intro h
  have hex : ∃ j₀ : Fin (n + 1), w j₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hw (funext h0)
  obtain ⟨j₀, hwj⟩ := hex
  have hNz : (∑ j, z j * star (z j)) ≠ 0 := normSum_ne_zero' hz
  have hNw : (∑ j, w j * star (w j)) ≠ 0 := normSum_ne_zero' hw
  have hdiag : z j₀ * star (z j₀) / (∑ j, z j * star (z j)) =
      w j₀ * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (j₀, j₀)
  have hzj : z j₀ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_div] at hdiag
    exact (div_ne_zero (mul_ne_zero hwj (star_ne_zero.mpr hwj)) hNw) hdiag.symm
  have hsz : star (z j₀) ≠ 0 := star_ne_zero.mpr hzj
  have hsw : star (w j₀) ≠ 0 := star_ne_zero.mpr hwj
  refine ⟨(star (w j₀) * ∑ j, z j * star (z j)) / (star (z j₀) * ∑ j, w j * star (w j)),
    div_ne_zero (mul_ne_zero hsw hNz) (mul_ne_zero hsz hNw), fun i => ?_⟩
  have hij : z i * star (z j₀) / (∑ j, z j * star (z j)) =
      w i * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (i, j₀)
  field_simp [hNz, hNw, hsz] at hij ⊢
  linear_combination hij

private lemma projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']


private lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  exact (cont_proj nz).continuousWithinAt



variable {n j : ℕ}

private def supportedChains (j : ℕ) (X : Set (HSpace n)) : Submodule ℚ (Chain j (HSpace n)) where
  carrier := {c | ChainIn X c}
  zero_mem' := by intro s h; exact (h rfl).elim
  add_mem' := fun ha hb => onAdd (p:=fun s : Simplex j (HSpace n) => ∀ y, s y ∈ X) ha hb
  smul_mem' := fun r _ ha => onSmul (p:=fun s : Simplex j (HSpace n) => ∀ y, s y ∈ X) r ha

private lemma prohibit (ret : H1) {X Y : Set (HSpace n)} (px : ProjAlg n X) (py : ProjAlg n Y)
    (sub : Y ⊆ X) (c : Chain (j+1) (HSpace n)) (hc : ChainIn X c) (cy : IsCycle c)
    (bad : ¬ ∃ a : Chain (j+1) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b, ChainIn X b ∧ boundary (j+1) b = c - a) :
    ∃ U V : Set (HSpace n), IsOpen U ∧ X ⊆ U ∧ IsOpen V ∧ Y ⊆ V ∧
      c ∉ (supportedChains (j+2) U).map (boundary (j+1)) ⊔ supportedChains (j+1) V := by
  obtain ⟨p,hp⟩ := ret n X px
  obtain ⟨q,hq⟩ := ret n Y py
  let U := interior (p ⁻¹' X)
  have xu : X ⊆ U := fun x hx => mem_interior_iff_mem_nhds.mpr (hp x hx).2
  let V := {x | q x ∈ Y ∧ ∀ t ∈ Icc (0:ℝ) 1, p ((1-t) • x+t • q x) ∈ X}
  have ss : Y ⊆ interior V := by
    intro x hx
    obtain ⟨ex,nx⟩ := hq x hx
    obtain ⟨r,hr,br⟩ := Metric.eventually_nhds_iff.mp (hp x (sub hx)).2
    rw [mem_interior_iff_mem_nhds]
    have bx : ball x r ∈ 𝓝 x := ball_mem_nhds _ hr
    have bq : ∀ᶠ y in 𝓝 x, q y ∈ ball x r :=
      q.continuous.continuousAt.eventually (show ball x r ∈ 𝓝 (q x) by rwa [ex])
    filter_upwards [bx,nx,bq] with y hy hy' uq
    refine ⟨hy',fun t ht => ?_⟩
    exact br (mem_ball.mp ((convex_ball x r) hy uq (sub_nonneg.mpr ht.2) ht.1 (by ring)))
  refine ⟨U,interior V,isOpen_interior,xu,isOpen_interior,ss,?_⟩
  intro mem
  obtain ⟨_,⟨b,hb,rfl⟩,a,ha,eq⟩ := Submodule.mem_sup.mp mem
  change ChainIn U b at hb
  change ChainIn (interior V) a at ha
  change boundary j c = 0 at cy
  have ca : boundary j a = 0 := by rw [← eq,map_add,bd_sq,zero_add] at cy; exact cy
  let H : C(ℝ × HSpace n,HSpace n) :=
    ⟨fun z => p ((1-z.1) • z.2 + z.1 • q z.2),by fun_prop⟩
  have g : MapsTo q (interior V) Y := fun _ hx => (interior_subset hx).1
  obtain ⟨t,ht,et⟩ := singularPrism _ _ _ X (j+1) a ha ca p q H (by
    intro x hx
    exact ⟨by simp [H],by simpa [H] using (hp (q x) (sub (g hx))).1,(interior_subset hx).2⟩)
  change boundary (j+1) t = imageP p _ a - imageP q _ a at et
  have pc : imageP p _ c = c := by
    apply apply_supported c hc (imageP p _) LinearMap.id
    intro s hs
    rw [imageP_gen,show p.comp s = s from ContinuousMap.ext fun x => (hp _ (hs x)).1]
    rfl
  apply bad
  refine ⟨imageP q _ a,push_support q g ha,?_,imageP p _ b+t,?_,?_⟩
  · change boundary j _=0
    rw [push_bd,ca,map_zero]
  · exact onAdd (p:=fun s : Simplex (j+2) (HSpace n) => ∀ y, s y ∈ X)
      (push_support p (show MapsTo p U X from fun y hx => show y ∈ p ⁻¹' X from interior_subset hx) hb) ht
  rw [map_add,et,push_bd,← add_sub_assoc,← map_add,eq,pc]

private lemma rationalSeparation (U V : Set (HSpace n))
    (c : Chain j (HSpace n))
    (bad : c ∉ (supportedChains (j+1) U).map (boundary j) ⊔ supportedChains j V) :
    ∃ L : Chain j (HSpace n) →ₗ[ℚ] ℚ, L c = 1 ∧
      (∀ b, ChainIn U b → L (boundary j b)=0) ∧ ∀ v, ChainIn V v → L v = 0 := by
  let A := (supportedChains (j+1) U).map (boundary j) ⊔ supportedChains j V
  obtain ⟨f,hf,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem bad inferInstance
  have kill (x) (hx : x ∈ A) : f x=0 := by
    have h : f x ∈ A.map f := ⟨x,hx,rfl⟩
    unfold A at h
    rw [hz] at h
    exact h
  refine ⟨(f c)⁻¹ • f,by simp [hf],?_,?_⟩
  · intro b hb
    rw [LinearMap.smul_apply,kill _ (Submodule.mem_sup_left ⟨b,hb,rfl⟩),smul_zero]
  · intro v hv
    rw [LinearMap.smul_apply,kill _ (Submodule.mem_sup_right hv),smul_zero]

private lemma separateForm (ret : H1) (realize : H2) (prim : H3) (stokes : H4)
    {X Y : Set (HSpace n)} (px : ProjAlg n X) (py : ProjAlg n Y)
    (sub : Y ⊆ X) (c : Chain (j+1) (HSpace n)) (hc : ChainIn X c) (sc : IsSmoothChain c)
    (cy : IsCycle c)
    (bad : ¬ ∃ a : Chain (j+1) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b, ChainIn X b ∧ boundary (j+1) b = c - a) :
    ∃ β : AmbientForm (HSpace n) (j+1), period β c = 1 ∧ (∀ r : ℕ, ContDiff ℝ r β) ∧
      (∀ x ∈ X, extDeriv β x=0) ∧ ∃ V, IsOpen V ∧ Y ⊆ V ∧ ∀ x ∈ V, β x=0 := by
  obtain ⟨U,V,ou,xu,ov,yv,notin⟩ := prohibit ret px py sub c hc cy bad
  obtain ⟨L,one,cycle,zero⟩ := rationalSeparation _ _ _ notin
  obtain ⟨ω,W,sω,ow,xw,_,dw,p⟩ := realize n (j+1) U X ou (projective_compact px) xu L cycle
  have h (a : Chain (j+1) (HSpace n)) (ha : ChainIn (V ∩ W) a) (sa : IsSmoothChain a)
      (ca : IsCycle a) : period ω a = 0 := by
    rw [p _ (fun s hs y => (ha s hs y).2) sa ca,zero _ (fun s hs y => (ha s hs y).1)]
    simp
  obtain ⟨η,O,sη,sd,o,yO,hO⟩ := prim n j (V ∩ W) Y (ov.inter ow)
    (projective_compact py) (subset_inter yv (sub.trans xw)) ω sω (fun x hx => dw x hx.2) h
  refine ⟨ω + extDeriv η,?_,fun r => (sω r).add (sd r),?_,O,o,yO,hO⟩
  · rw [stokes n j c sc cy ω η sω sη,p c (fun s hs y => xw (hc s hs y)) sc cy,one]
    simp
  · intro x hx
    have d2 := extDeriv_extDeriv (sη 2) (by simp)
    rw [extDeriv_add ((sω 1).differentiable (by simp) _)
      ((sd 1).differentiable (by simp) _),dw x (xw hx),d2]
    simp

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3_H1_R1.H2 := by
  intro ret realize prim stokes n k X Y sm hk sub hy c hc sc cy bad
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨β,b,s,d,v⟩ := separateForm ret realize prim stokes sm.1 hy.1 sub c hc sc cy bad
    refine ⟨β,⟨b,s,?_⟩,v⟩
    intro U g h u hu f z
    rw [d _ (h.2.2 u hu).2]
    rfl

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3_H1_R1_H2_R1
