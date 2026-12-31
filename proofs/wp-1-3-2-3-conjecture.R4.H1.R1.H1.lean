import OMAReductions.R_wp_1_3_2_3_conjecture_R4_H1_R1
import Mathlib
/- 依据 Andres Aguilera 的 Lean 形式化修改、合并，
   A gap above one third in the balance constants of finite posets
   https://doi.org/10.5281/zenodo.25307968 (2026-12-16).
   Original contributions by Andres Aguilera. All rights reserved.
   下列局部修改适配 Lean 4.33.1。 -/
/- Alexandrov–Fenchel 证明来自 Julius Chandler 的 AFEquality 项目。
   Copyright (c) 2026 XTT. All rights reserved.
   Released under Apache 2.0 license. https://www.apache.org/licenses/LICENSE-2.0
   https://github.com/xttglobal/alexandrov-fenchel-equality/tree/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5
   本文件将 44 个模块合并，调整私有声明名和版本相关的 API。 -/

section
noncomputable section
namespace GapKS
open MeasureTheory Set 
open scoped ENNReal
variable {α : Type} [Fintype α]
theorem rankEquiv {β : Type} [LinearOrder β] {p : α → β} (hp : Function.Injective p) :
    ∃ e : Fin (Fintype.card α) ≃ α, ∀ i j, p (e i) < p (e j) ↔ i < j := by
  let := LinearOrder.lift' p hp
  let e := Fintype.orderIsoFinOfCardEq α rfl
  exact ⟨e.toEquiv, fun _ _ => e.lt_iff_lt⟩
theorem sortExists {p : α → ℕ} (hp : Function.Injective p) {z : α → ℝ}
    (hz : Function.Injective z) :
    ∃ σ : Equiv.Perm α, ∀ i j, p i < p j → z (σ i) ≤ z (σ j) := by
  obtain ⟨f,hf⟩ := rankEquiv hp
  obtain ⟨g,hg⟩ := rankEquiv hz
  refine ⟨f.symm.trans g, ?_⟩
  intro i j h
  change z (g (f.symm i)) ≤ z (g (f.symm j))
  exact ((hg _ _).mpr ((hf _ _).mp (by simpa using h))).le
theorem sortUnique {p : α → ℕ} (hp : Function.Injective p) {z : α → ℝ}
    (hz : Function.Injective z) {σ τ : Equiv.Perm α}
    (s : ∀ i j, p i < p j → z (σ i) ≤ z (σ j))
    (t : ∀ i j, p i < p j → z (τ i) ≤ z (τ j)) : σ = τ := by
  have cmp (e : Equiv.Perm α) (he : ∀ i j, p i < p j → z (e i) ≤ z (e j))
      (i j : α) : z (e i) ≤ z (e j) ↔ p i ≤ p j := by
    constructor
    · intro a
      by_contra! h
      have b := e.injective (hz (le_antisymm a (he _ _ h)))
      exact h.ne (congrArg p b.symm)
    · intro a
      rcases a.eq_or_lt with h|h
      · rw [hp h]
      exact he _ _ h
  let := LinearOrder.lift' p hp
  let r : α ≃o α :=
    { toEquiv := σ.trans τ.symm
      map_rel_iff' := by
        intro a b
        change p (τ.symm (σ a)) ≤ p (τ.symm (σ b)) ↔ p a ≤ p b
        rw [← cmp τ t,Equiv.apply_symm_apply,Equiv.apply_symm_apply,cmp σ s] }
  have e : r = OrderIso.refl α := Subsingleton.elim _ _
  ext i
  have d : τ.symm (σ i) = i := congrArg (fun w : α ≃o α => w i) e
  exact (τ.symm_apply_eq).mp d
theorem coordinate_ne (i j : α) (d : i ≠ j) (c : ℝ) :
    ∀ᵐ z : α → ℝ, z i ≠ z j + c := by
  classical
  let L : (α → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun z => z i - z j
    map_add' := by intros; simp; ring
    map_smul' := by intros; simp; ring }
  let v : α → ℝ := fun a => if a = i then 1 else 0
  have full : LinearMap.ker L ≠ ⊤ := by
    intro h
    have e : v ∈ LinearMap.ker L := by rw [h]; trivial
    have m := LinearMap.mem_ker.mp e
    change v i - v j = 0 at m
    simp [v,Ne.symm d] at m
  let b : α → ℝ := fun a => if a = i then c else 0
  have m := Measure.addHaar_submodule volume _ full
  have u := (measurePreserving_sub_right volume b).measure_preimage
    (show IsClosed (↑(LinearMap.ker L) : Set (α → ℝ)) from isClosed_eq L.continuous_of_finiteDimensional (continuous_const (y := (0:ℝ)))).measurableSet.nullMeasurableSet
  rw [m] at u
  rw [ae_iff]
  apply measure_mono_null _ u
  intro z a
  change ¬ z i ≠ z j + c at a
  change z - b ∈ LinearMap.ker L
  rw [LinearMap.mem_ker]
  change (z i - b i) - (z j - b j) = 0
  simp [b, Ne.symm d, not_not.mp a]
theorem ae_inj : ∀ᵐ z : α → ℝ, Function.Injective z := by
  have h : ∀ᵐ z : α → ℝ, ∀ i j : α, i ≠ j → z i ≠ z j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases e : i = j
    · exact Filter.Eventually.of_forall fun _ h => (h e).elim
    filter_upwards [coordinate_ne i j e 0] with z h _
    simpa using h
  filter_upwards [h] with z h
  exact fun {i j} e => by_contra fun a => h i j a e
end GapKS
end
end

section
noncomputable section
namespace GapKS
open MeasureTheory Set 
open scoped ENNReal
variable {α β : Type} [Fintype α] [Fintype β]
theorem partition {S : Set (α → ℝ)} (C : β → Set (α → ℝ))
    (meas : ∀ i, MeasurableSet (C i)) (bound : ∀ i, volume (C i) ≠ ∞)
    (sub : ∀ i, C i ⊆ S)
    (cover : ∀ᵐ z : α → ℝ, z ∈ S → ∃! i, z ∈ C i) :
    volume.real S = ∑ i, volume.real (C i) := by
  have ae : S =ᵐ[volume] ⋃ i, C i := by
    filter_upwards [cover] with z h
    apply propext
    constructor
    · intro a
      obtain ⟨i,e,-⟩ := h a
      exact mem_iUnion.mpr ⟨i,e⟩
    · intro a
      obtain ⟨i,e⟩ := mem_iUnion.mp a
      exact sub i e
  have dis : Pairwise (Function.onFun (AEDisjoint volume) C) := by
    intro i j d
    change volume (C i ∩ C j) = 0
    have a : ∀ᵐ z : α → ℝ, z ∉ C i ∩ C j := by
      filter_upwards [cover] with z h k
      exact d ((h (sub i k.1)).unique k.1 k.2)
    rw [ae_iff] at a
    simpa only [not_not, Set.ofPred_mem_eq] using a
  simp only [measureReal_def]
  rw [measure_congr ae, measure_iUnion₀ dis (fun i => (meas i).nullMeasurableSet),
      tsum_fintype, ENNReal.toReal_sum (fun i _ => bound i)]
def cell (p : α → ℕ) (u : ℝ) : Set (α → ℝ) :=
  {z | (∀ i, 0 ≤ z i ∧ z i ≤ u) ∧ ∀ i j, p i < p j → z i ≤ z j}
omit [Fintype α] in
theorem cellClosed (p : α → ℕ) (u : ℝ) : IsClosed (cell p u) := by
  unfold cell
  simp only [ofPred_and, ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun i => ?_) (isClosed_iInter fun i =>
    isClosed_iInter fun j => isClosed_iInter fun _ => ?_)
  · exact (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)
  · exact isClosed_le (continuous_apply i) (continuous_apply j)
omit [Fintype α] in
theorem cellSub (p : α → ℕ) (u : ℝ) :
    cell p u ⊆ Icc (fun _ => 0) (fun _ => u) :=
  fun _ h => ⟨fun i => (h.1 i).1,fun i => (h.1 i).2⟩
theorem cellVolume {p : α → ℕ} (hp : Function.Injective p) {u : ℝ} (hu : 0 ≤ u) :
    volume.real (cell p u) = u ^ Fintype.card α / ((Fintype.card α).factorial : ℝ) := by
  classical
  let S : Set (α → ℝ) := Icc (fun _ => 0) (fun _ => u)
  let C (σ : Equiv.Perm α) : Set (α → ℝ) := {z | z ∘ σ ∈ cell p u}
  have rule (σ : Equiv.Perm α) :
      MeasurePreserving (fun z : α → ℝ => z ∘ σ) volume volume := by
    exact (volume_measurePreserving_piCongrLeft (fun _ : α => ℝ) σ).symm
  have sub (σ : Equiv.Perm α) : C σ ⊆ S := by
    intro z h
    have d (i : α) : 0 ≤ z i ∧ z i ≤ u := by
      simpa using h.1 (σ.symm i)
    exact ⟨fun i => (d i).1,fun i => (d i).2⟩
  have cover : ∀ᵐ z : α → ℝ, z ∈ S → ∃! σ, z ∈ C σ := by
    filter_upwards [ae_inj] with z hz h
    obtain ⟨σ,s⟩ := sortExists hp hz
    refine ⟨σ,⟨fun i => ⟨h.1 (σ i),h.2 (σ i)⟩,s⟩,?_⟩
    intro τ a
    exact sortUnique hp hz a.2 s
  have meas := (cellClosed p u).measurableSet
  have e := partition C (fun σ => meas.preimage (rule σ).measurable)
    (fun σ => ((measure_mono (sub σ)).trans_lt isCompact_Icc.measure_lt_top).ne) sub cover
  have v (σ) : volume.real (C σ) = volume.real (cell p u) :=
    congrArg ENNReal.toReal ((rule σ).measure_preimage meas.nullMeasurableSet)
  have vs : volume.real S = u ^ Fintype.card α := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal (fun _ => hu)]
    simp
  simp only [vs,v,Finset.sum_const,Finset.card_univ,Fintype.card_perm,nsmul_eq_mul] at e
  exact (eq_div_iff (by positivity)).mpr (by rw [mul_comm];exact e.symm)
end GapKS
end
end

section
noncomputable section
namespace GapKS
open MeasureTheory Set 
open scoped ENNReal
variable {α : Type} [Fintype α] (B : α → Prop) [DecidablePred B]
  (x : Subtype B) (p : α → ℕ) (u t : ℝ) (v : Subtype B → ℝ)
def boxes : Set (α → ℝ) :=
  {z | (fun i : Subtype B => z i - v i) ∈ cell (fun i : Subtype B => p i) u ∧
       (fun i : {i // ¬B i} => z i - z x) ∈ cell (fun i : {i // ¬B i} => p i) t}
def term (u : ℝ) (k : ℕ) : ℝ := u^k / (k.factorial : ℝ)
theorem boxesVolume (hp : Function.Injective p) (hu : 0 ≤ u) (ht : 0 ≤ t) :
    volume.real (boxes B x p u t v) =
    term u (Fintype.card (Subtype B)) * term t (Fintype.card {i // ¬B i}) := by
  let δ : (Subtype B → ℝ) → ({i // ¬B i} → ℝ) → ({i // ¬B i} → ℝ) :=
    fun a b => b - (fun _ => a x)
  have m : Measurable (Function.uncurry δ) := by
    refine measurable_pi_lambda _ fun i => ?_
    exact ((measurable_pi_apply i).comp measurable_snd).sub
      ((measurable_pi_apply x).comp measurable_fst)
  have sp := (measurePreserving_sub_right volume v).skew_product
    (μc := volume) (μd := volume) m (Filter.Eventually.of_forall fun a =>
      (measurePreserving_sub_right volume (fun _ : {i // ¬B i} => a x)).map_eq)
  have pr := sp.comp (volume_preserving_piEquivPiSubtypeProd (fun _ : α => ℝ) B)
  let A := cell (fun i : Subtype B => p i) u
  let D := cell (fun i : {i // ¬B i} => p i) t
  have h : volume (boxes B x p u t v) = (volume.prod volume) (A ×ˢ D) :=
    pr.measure_preimage (((cellClosed _ _).measurableSet.prod
      (cellClosed _ _).measurableSet).nullMeasurableSet)
  rw [measureReal_def,h,Measure.prod_prod, ENNReal.toReal_mul]
  change volume.real A * volume.real D = _
  unfold A D
  exact congrArg₂ (· * ·) (cellVolume (hp.comp (Subtype.val_injective (p := B))) hu)
    (cellVolume (hp.comp (Subtype.val_injective (p := fun i => ¬B i))) ht)
end GapKS
end
end

section
noncomputable section
namespace GapKS
open MeasureTheory Set 
open scoped ENNReal
variable {α : Type}
def liftAt (x : α) (t : ℝ) (z : α → ℝ) : Option α → ℝ
  | none => z x + t
  | some i => z i
def outer (x : α) (p : Option α → ℕ) (i : α) : Prop :=
  p (some i) ≤ p (some x) ∨ p none ≤ p (some i)
instance outerDec (x : α) (p : Option α → ℕ) : DecidablePred (outer x p) :=
  fun i => by unfold outer; infer_instance
def shift (p : Option α → ℕ) (t : ℝ) (i : α) : ℝ :=
  if p none ≤ p (some i) then t else 0
def chamber (x : α) (p : Option α → ℕ) (u t : ℝ) : Set (α → ℝ) :=
  {z | liftAt x t z ∈ cell p (u+t)}
theorem inside_iff {p : Option α → ℕ} {x i : α} :
    ¬outer x p i ↔ p (some x) < p (some i) ∧ p (some i) < p none := by
  simp [outer]
theorem reduce_outer {p : Option α → ℕ} {x i : α} {u t : ℝ} {z : α → ℝ}
    (c : z ∈ chamber x p u t) (h : outer x p i)
    (inj : Function.Injective p) :
    0 ≤ z i - shift p t i ∧ z i - shift p t i ≤ u := by
  have a : 0 ≤ z i ∧ z i ≤ u+t := c.1 (some i)
  have b : 0 ≤ z x := (c.1 (some x)).1
  have d : z x + t ≤ u+t := (c.1 none).2
  unfold shift
  split
  next q =>
    have e : z x + t ≤ z i := c.2 _ _ (q.lt_of_ne (by intro w;cases inj w))
    constructor <;> linarith
  next q =>
    have e : z i ≤ z x := by
      rcases (h.resolve_right q).eq_or_lt with k|k
      · rw [Option.some.inj (inj k)]
      exact c.2 _ _ k
    constructor <;> linarith
theorem order_outer {p : Option α → ℕ} {x i j : α} {u t : ℝ} {z : α → ℝ}
    (c : z ∈ chamber x p u t) (h : outer x p i) (inj : Function.Injective p)
    (ij : p (some i) < p (some j)) : z i - shift p t i ≤ z j - shift p t j := by
  have a : z i ≤ z j := c.2 _ _ ij
  by_cases q : p none ≤ p (some i)
  · simp only [shift, if_pos q,if_pos (le_trans q ij.le)]
    exact sub_le_sub a le_rfl
  by_cases r : p none ≤ p (some j)
  · have e : z i ≤ z x := by
      rcases (h.resolve_right q).eq_or_lt with k|k
      · rw [Option.some.inj (inj k)]
      exact c.2 _ _ k
    have d : z x + t ≤ z j := c.2 _ _ (r.lt_of_ne (by intro w;cases inj w))
    simp only [shift,if_neg q,if_pos r]
    linarith
  simpa only [shift,if_neg q,if_neg r,sub_zero] using a
def divide (x : α) (p : Option α → ℕ) (u t : ℝ) : Set (α → ℝ) :=
  boxes (outer x p) ⟨x,Or.inl le_rfl⟩ (fun i => p (some i)) u t (fun i => shift p t i)
theorem splitChamber {p : Option α → ℕ} {x : α} {u t : ℝ}
    (inj : Function.Injective p) :
    chamber x p u t ⊆ divide x p u t := by
  intro z c
  refine ⟨⟨fun i => reduce_outer c i.property inj,fun i j => order_outer c i.property inj⟩,
    ⟨?_,?_⟩⟩
  · intro i
    obtain ⟨h,g⟩ := inside_iff.mp i.property
    have a : z x ≤ z i := c.2 _ _ h
    have b : z i ≤ z x + t := c.2 _ _ g
    change 0 ≤ z i - z x ∧ z i - z x ≤ t
    constructor <;> linarith
  · intro i j h
    have a : z i ≤ z j := c.2 _ _ h
    exact sub_le_sub a le_rfl
end GapKS
end
end

section
noncomputable section
namespace GapKS
open MeasureTheory Set 
open scoped ENNReal
variable {α : Type} {x : α} {p : Option α → ℕ} {u t : ℝ} {z : α → ℝ}
theorem rejoin (r : p (some x) < p none) (ht : 0 ≤ t) (inj : Function.Injective p) :
    divide x p u t ⊆ chamber x p u t := by
  intro z h
  have xd : shift p t x = 0 := by simp [shift,not_le.mpr r]
  have x0 : 0 ≤ z x ∧ z x ≤ u := by
    have d : 0 ≤ z x - shift p t x ∧ z x - shift p t x ≤ u :=
      h.1.1 ⟨x,.inl le_rfl⟩
    rwa [xd,sub_zero] at d
  have cmp (i j : α) (a : outer x p i) (b : outer x p j) (d : p (some i) ≤ p (some j)) :
      z i - shift p t i ≤ z j - shift p t j := by
    rcases d.eq_or_lt with k|k
    · rw [Option.some.inj (inj k)]
    exact h.1.2 ⟨i,a⟩ ⟨j,b⟩ k
  have left (i : α) (a : p (some i) ≤ p (some x)) : z i ≤ z x := by
    have m := cmp i x (.inl a) (.inl le_rfl) a
    simpa [shift,not_le.mpr (a.trans_lt r),not_le.mpr r] using m
  have right (i : α) (a : p none ≤ p (some i)) : z x + t ≤ z i := by
    have m := cmp x i (.inl le_rfl) (.inr a) (r.le.trans a)
    rw [xd,sub_zero,show shift p t i = t by simp [shift,a]] at m
    exact le_sub_iff_add_le.mp m
  have middle (i : α) (a : ¬outer x p i) : z x ≤ z i ∧ z i ≤ z x + t := by
    have d : 0 ≤ z i-z x ∧ z i-z x ≤ t := h.2.1 ⟨i,a⟩
    constructor <;> linarith
  constructor
  · intro i
    cases i with
    | none =>
      change 0 ≤ z x+t ∧ z x+t ≤ u+t
      constructor <;> linarith
    | some i =>
      change 0 ≤ z i ∧ z i ≤ u+t
      by_cases a : outer x p i
      · have d : 0 ≤ z i-shift p t i ∧ z i-shift p t i ≤ u := h.1.1 ⟨i,a⟩
        unfold shift at d
        split at d <;> constructor <;> linarith
      have m := middle i a
      constructor <;> linarith
  · intro i j ij
    cases i with
    | none =>
      cases j with
      | none => exact le_rfl
      | some j => exact right _ ij.le
    | some i =>
      cases j with
      | none =>
        change z i ≤ z x+t
        by_cases a : outer x p i
        · exact (left i (a.resolve_right (not_le.mpr ij))).trans (le_add_of_nonneg_right ht)
        exact (middle i a).2
      | some j =>
        change z i ≤ z j
        by_cases a : outer x p i <;> by_cases b : outer x p j
        · have e := cmp _ _ a b ij.le
          have d : shift p t i ≤ shift p t j := by
            unfold shift
            split <;> split
            · exact le_rfl
            · omega
            · exact ht
            · exact le_rfl
          linarith
        · exact (left i (a.resolve_right (not_le.mpr
            (ij.trans (inside_iff.mp b).2)))).trans (middle j b).1
        · exact (middle i a).2.trans (right j (b.resolve_left (not_le.mpr
            ((inside_iff.mp a).1.trans ij))))
        · have d : z i-z x ≤ z j-z x := h.2.2 ⟨i,a⟩ ⟨j,b⟩ ij
          linarith
theorem chamberVol [Fintype α] (r : p (some x) < p none)
    (hu : 0 ≤ u) (ht : 0 ≤ t) (inj : Function.Injective p) :
    volume.real (chamber x p u t) =
      term u (Fintype.card (Subtype (outer x p))) *
      term t (Fintype.card {i // ¬outer x p i}) := by
  rw [Set.Subset.antisymm (splitChamber inj) (rejoin r ht inj)]
  exact boxesVolume _ _ _ _ _ _ (inj.comp (Option.some_injective α)) hu ht
end GapKS
end
end

section
noncomputable section
namespace GapKS
open MeasureTheory Set 
open scoped ENNReal
variable {α : Type}
def allowed (r : Option α → Option α → Prop) (h : ℝ) (v : Option α → ℝ) : Prop :=
  (∀ i, 0 ≤ v i ∧ v i ≤ h) ∧ (∀ i j, r i j → v i ≤ v j)
def slice (x : α) (r : Option α → Option α → Prop) (u t : ℝ) : Set (α → ℝ) :=
  {z | allowed r (u+t) (liftAt x t z)}
variable {x : α} {r : Option α → Option α → Prop} {u t : ℝ} {a b : α → ℝ}
theorem liftCont (x : α) (t : ℝ) (i : Option α) :
    Continuous (fun z : α → ℝ => liftAt x t z i) := by
  cases i with
  | none => exact (continuous_apply _).add continuous_const
  | some i => exact continuous_apply _
theorem sliceClosed (x : α) (r : Option α → Option α → Prop) (u t : ℝ) :
    IsClosed (slice x r u t) := by
  unfold slice allowed
  simp only [ofPred_and, ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun i => ?_) (isClosed_iInter fun i =>
    isClosed_iInter fun j => isClosed_iInter fun _ => ?_)
  · exact (isClosed_le continuous_const (liftCont x t i)).inter
      (isClosed_le (liftCont x t i) continuous_const)
  · exact isClosed_le (liftCont x t i) (liftCont x t j)
theorem sliceSub (x : α) (r : Option α → Option α → Prop) (u t : ℝ) :
    slice x r u t ⊆ Icc (fun _ => 0) (fun _ => u+t) :=
  fun _ h => ⟨fun i => (h.1 (some i)).1, fun i => (h.1 (some i)).2⟩
theorem sliceConvex (x : α) (r : Option α → Option α → Prop) (u t : ℝ) :
    Convex ℝ (slice x r u t) := by
  intro a ha b hb k l hk hl h
  have e (i) : liftAt x t (k • a + l • b) i =
      k * liftAt x t a i + l * liftAt x t b i := by
    cases i with
    | none =>
      change k * a x + l * b x + t = k*(a x+t) + l*(b x+t)
      linear_combination -t * h
    | some i => rfl
  constructor
  · intro i
    rw [e]
    refine ⟨add_nonneg (mul_nonneg hk (ha.1 i).1) (mul_nonneg hl (hb.1 i).1),?_⟩
    refine (add_le_add (mul_le_mul_of_nonneg_left (ha.1 i).2 hk)
      (mul_le_mul_of_nonneg_left (hb.1 i).2 hl)).trans ?_
    rw [←add_mul,h,one_mul]
  · intro i j ij
    rw [e,e]
    exact add_le_add (mul_le_mul_of_nonneg_left (ha.2 _ _ ij) hk)
      (mul_le_mul_of_nonneg_left (hb.2 _ _ ij) hl)
theorem sliceZero (x : α) (r : Option α → Option α → Prop) (hu : 0 ≤ u) :
    (0 : α → ℝ) ∈ slice x r u 0 := by
  have h (i) : liftAt x 0 (0 : α → ℝ) i = 0 := by cases i <;> simp [liftAt]
  simp [slice,allowed,h,hu]
theorem sliceAdd (ha : a ∈ slice x r u 0) (hb : b ∈ slice x r 0 t) :
    a + b ∈ slice x r u t := by
  have e (i) : liftAt x t (a+b) i = liftAt x 0 a i + liftAt x t b i := by
    cases i <;> simp [liftAt,add_assoc]
  constructor
  · intro i
    rw [e]
    exact ⟨add_nonneg (ha.1 i).1 (hb.1 i).1, by simpa using add_le_add (ha.1 i).2 (hb.1 i).2⟩
  · intro i j ij
    rw [e,e]
    exact add_le_add (ha.2 _ _ ij) (hb.2 _ _ ij)
theorem sliceScale (h : a ∈ slice x r u t) {s : ℝ} (hs : 0 ≤ s) :
    s • a ∈ slice x r (s*u) (s*t) := by
  have e (i) : liftAt x (s*t) (s • a) i = s * liftAt x t a i := by
    cases i <;> simp [liftAt,mul_add]
  constructor
  · intro i
    rw [e,←mul_add]
    exact ⟨mul_nonneg hs (h.1 i).1,mul_le_mul_of_nonneg_left (h.1 i).2 hs⟩
  · intro i j ij
    rw [e,e]
    exact mul_le_mul_of_nonneg_left (h.2 _ _ ij) hs
theorem zeroSlice (h : a ∈ slice x r 0 0) : a = 0 := by
  ext i
  have k := h.1 (some i)
  exact le_antisymm (by simpa [liftAt] using k.2) k.1
end GapKS
end
end

section
noncomputable section
namespace GapKS
open MeasureTheory Set 
open scoped ENNReal
variable {α Ω : Type} [Fintype α] {x : α} {r : Option α → Option α → Prop}
structure Catalogue (x : α) (r : Option α → Option α → Prop) (Ω : Type) where
  pos : Ω → Option α → ℕ
  inj : ∀ w, Function.Injective (pos w)
  upper : ∀ w i, pos w i < Fintype.card α + 1
  xy : ∀ w, pos w (some x) < pos w none
  extendsR : ∀ w i j, r i j → pos w i < pos w j
  unique : ∀ v w, (∀ i j, pos v i < pos v j → pos w i < pos w j) → v = w
  realize : ∀ z : Option α → ℝ, z (some x) ≤ z none →
    (∀ i j, r i j → z i ≤ z j) → ∃ w, ∀ i j, pos w i < pos w j → z i ≤ z j
variable (A : Catalogue x r Ω)
def Catalogue.off (w : Ω) : ℕ := A.pos w none - A.pos w (some x) - 1
theorem Catalogue.sum_off (w : Ω) : A.off w + A.pos w (some x) + 1 = A.pos w none := by
  have := A.xy w
  unfold off
  omega
theorem Catalogue.reaches (w : Ω) (i : ℕ) (h : i < Fintype.card α+1) : ∃ b, A.pos w b = i := by
  let f : Option α → Fin (Fintype.card α + 1) := fun b => ⟨A.pos w b,A.upper w b⟩
  have bij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,by simp⟩
    exact fun _ _ e => A.inj w (congrArg Fin.val e)
  obtain ⟨b,e⟩ := bij.2 ⟨i,h⟩
  exact ⟨b,congrArg Fin.val e⟩
theorem Catalogue.size_in (w : Ω) :
    Fintype.card {i // ¬outer x (A.pos w) i} = A.off w := by
  let S := Finset.Ioo (A.pos w (some x)) (A.pos w none)
  have e : S.card = A.off w := Nat.card_Ioo _ _
  rw [←e,←Finset.card_univ]
  refine Finset.card_bij (fun i _ => A.pos w (some i.val)) ?_ ?_ ?_
  · exact fun i _ => Finset.mem_Ioo.mpr (inside_iff.mp i.property)
  · intro i _ j _ h
    exact Subtype.ext (Option.some.inj (A.inj _ h))
  · intro i m
    obtain ⟨a,b⟩ := Finset.mem_Ioo.mp m
    obtain ⟨c,k⟩ := A.reaches w i (b.trans (A.upper w none))
    cases c with
    | none => exact (b.ne k.symm).elim
    | some j =>
      have mem : ¬outer x (A.pos w) j := inside_iff.mpr (k.symm ▸ And.intro a b)
      exact ⟨⟨j,mem⟩,Finset.mem_univ _,k⟩
theorem Catalogue.size_out (w : Ω) :
    Fintype.card (Subtype (outer x (A.pos w))) = Fintype.card α - A.off w := by
  have e := A.size_in w
  rw [Fintype.card_subtype_compl] at e
  have h := Fintype.card_le_of_injective (fun i : Subtype (outer x (A.pos w)) => i.val)
    Subtype.val_injective
  rw [← e]
  exact (Nat.sub_sub_self h).symm
include A in
theorem Catalogue.feasible [Nonempty Ω] :
    (slice x r 0 1).Nonempty := by
  classical
  let w := Classical.arbitrary Ω
  let v (i : Option α) : ℝ := if A.pos w i < A.pos w none then 0 else 1
  let z (i : α) := v (some i)
  have e (i) : liftAt x 1 z i = v i := by
    cases i with
    | none => simp [liftAt,z,v,A.xy]
    | some j => rfl
  refine ⟨z,⟨?_,?_⟩⟩
  · intro i
    rw [e]
    unfold v
    split <;> norm_num
  · intro i j h
    rw [e,e]
    have ord := A.extendsR w i j h
    unfold v
    split <;> split <;> norm_num
    omega
end GapKS
end
end

section
namespace Balance
variable {α : Type} [DecidableEq α]
structure Strict (r : α → α → Prop) : Prop where
  irrefl : ∀ a, ¬r a a
  trans : ∀ {a b c}, r a b → r b c → r a c
def Top (r : α → α → Prop) (xs : List α) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, r a b → xs.idxOf a < xs.idxOf b
def Ext (r : α → α → Prop) (xs w : List α) : Prop :=
  w.Perm xs ∧ Top r w
structure Uniform (r : α → α → Prop) (xs : List α) (W : List (List α)) : Prop where
  points : xs.Nodup
  unique : W.Nodup
  all : ∀ w, w ∈ W ↔ Ext r xs w
def before (a b : α) (w : List α) := decide (w.idxOf a < w.idxOf b)
def count (W : List (List α)) (a b : α) := W.countP (before a b)
def Low (W : List (List α)) (a b : α) : Prop :=
  3 * count W b a ≤ W.length
def Ordered (r : α → α → Prop) (xs : List α) (W : List (List α)) : Prop :=
  Uniform r xs W ∧ Top r xs ∧ xs.Pairwise (Low W)
variable {r : α → α → Prop} {xs w : List α} {W : List (List α)} {a b : α}
theorem distinct_index (h : a ∈ xs) (l : b ∈ xs) (e : a ≠ b) :
    xs.idxOf a ≠ xs.idxOf b := by
  intro t
  have x := List.getElem_idxOf (List.idxOf_lt_length_of_mem h)
  have y := List.getElem_idxOf (List.idxOf_lt_length_of_mem l)
  simp only [t] at x
  exact e (x.symm.trans y)
theorem at_pair {p : α → α → Prop} (d : xs.Pairwise p) (h : a ∈ xs) (l : b ∈ xs)
    (lt : xs.idxOf a < xs.idxOf b) : p a b := by
  have t := List.pairwise_iff_getElem.mp d _ _
    (List.idxOf_lt_length_of_mem h) (List.idxOf_lt_length_of_mem l) lt
  simpa only [List.getElem_idxOf] using t
theorem top_iff (s : Strict r) (nd : xs.Nodup) :
    Top r xs ↔ xs.Pairwise (fun a b => ¬r b a) := by
  constructor
  · intro t
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt h
    have e := t _ (List.getElem_mem hj) _ (List.getElem_mem hi) h
    rw [nd.idxOf_getElem,nd.idxOf_getElem] at e
    omega
  · intro p a ha b hb u
    have d := distinct_index ha hb (show a ≠ b by intro e; exact s.irrefl b (e ▸ u))
    apply Classical.byContradiction
    intro x
    exact at_pair p hb ha (by omega) u
theorem Uniform.replace (u : Uniform r xs W) {ys : List α} (e : ys.Perm xs) :
    Uniform r ys W := by
  refine ⟨e.nodup_iff.mpr u.points,u.unique,?_⟩
  intro v
  rw [u.all]
  exact ⟨fun h => ⟨h.1.trans e.symm,h.2⟩,fun h => ⟨h.1.trans e,h.2⟩⟩
theorem Uniform.perm (u : Uniform r xs W) {w} (m : w ∈ W) : w.Perm xs :=
  ((u.all _).mp m).1
theorem Uniform.position (u : Uniform r xs W) {w} (m : w ∈ W) : Top r w :=
  ((u.all _).mp m).2
theorem Uniform.sees (u : Uniform r xs W) {w} (m : w ∈ W) (h : a ∈ xs) : a ∈ w :=
  (u.perm m).symm.subset h
theorem Uniform.zero (u : Uniform r xs W) (h : a ∈ xs) (l : b ∈ xs)
    (p : r a b) : count W b a = 0 := by
  have n : ¬0 < count W b a := by
    intro t
    obtain ⟨v,m,e⟩ := List.countP_pos_iff.mp t
    have f := u.position m a (u.sees m h) b (u.sees m l) p
    have g : v.idxOf b < v.idxOf a := of_decide_eq_true e
    omega
  omega
theorem Uniform.flip (u : Uniform r xs W) (h : a ∈ xs) (l : b ∈ xs)
    (ne : a ≠ b) : count W a b + count W b a = W.length := by
  have h' (v) (m : v ∈ W) : v.idxOf a ≠ v.idxOf b :=
    distinct_index (u.sees m h) (u.sees m l) ne
  clear u
  unfold count
  induction W with
  | nil => rfl
  | cons w W ih =>
    have e := h' w (by simp)
    have t := ih (fun v m => h' v (by simp [m]))
    simp only [List.countP_cons,before,decide_eq_true_eq,List.length_cons]
    split <;> split <;> omega
end Balance
end

section
namespace Balance
variable {α : Type} [DecidableEq α]
variable {r : α → α → Prop} {xs : List α} {W : List (List α)} {a b c : α}
theorem sorted {p : α → α → Prop} (x : List α)
    (tr : ∀ a ∈ x, ∀ b ∈ x, ∀ c ∈ x, p a b → p b c → p a c)
    (all : ∀ a ∈ x, ∀ b ∈ x, p a b ∨ p b a) :
    ∃ y : List α, y.Perm x ∧ y.Pairwise p := by
  classical
  let le (a b : α) := decide (b ∈ x → a ∈ x ∧ p a b)
  have f : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    intro a b c
    simp only [le,decide_eq_true_eq]
    intro ab bc z
    obtain ⟨y,h⟩ := bc z
    obtain ⟨w,g⟩ := ab y
    exact ⟨w,tr a w b y c z g h⟩
  have g : ∀ a b, (le a b || le b a) = true := by
    intro a b
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    by_cases h : a ∈ x
    · by_cases k : b ∈ x
      · simpa only [h,k,true_and,true_implies] using all a h b k
      · exact .inl (fun u => False.elim (k u))
    exact .inr (fun u => False.elim (h u))
  have m := List.mergeSort_perm x le
  refine ⟨_,m,List.Pairwise.imp_of_mem ?_ (List.pairwise_mergeSort f g x)⟩
  intro a b _ i q
  exact (of_decide_eq_true q (m.subset i)).2
end Balance
end

section
noncomputable section
namespace GapKS
open Balance
structure Chart (d : ℕ) (p : List ℕ) (x y : ℕ) where
  lab : Option (Fin d) → ℕ
  root : Fin d
  first : lab (some root) = x
  last : lab none = y
  inj : Function.Injective lab
  mem : ∀ i, lab i ∈ p
  onto : ∀ j ∈ p, ∃ i, lab i = j
  size : p.length = d+1
variable {d x y : ℕ} {p : List ℕ} {r : ℕ → ℕ → Prop} {W : List (List ℕ)}
theorem makeChart (nd : p.Nodup) (sx : x ∈ p) (sy : y ∈ p) (ne : x ≠ y)
    (len : p.length = d+1) : Nonempty (Chart d p x y) := by
  let T := ↥p.toFinset
  have eq : Fintype.card (Option (Fin d)) = Fintype.card T := by
    unfold T
    rw [Fintype.card_option,Fintype.card_fin,Fintype.card_coe,List.toFinset_card_of_nodup nd,len]
  let e := Fintype.equivOfCardEq eq
  let a : T := ⟨x,List.mem_toFinset.mpr sx⟩
  let b : T := ⟨y,List.mem_toFinset.mpr sy⟩
  let g := e.trans (Equiv.swap (e none) b)
  have last : g none = b := by simp [g]
  obtain ⟨i,h⟩ := g.surjective a
  cases i with
  | none => exact (ne (congrArg Subtype.val (h.symm.trans last))).elim
  | some i =>
    refine ⟨⟨fun j => (g j).val,i,congrArg Subtype.val h,congrArg Subtype.val last,?_,?_,?_,len⟩⟩
    · exact Subtype.val_injective.comp g.injective
    · exact fun j => List.mem_toFinset.mp (g j).property
    · intro j hj
      obtain ⟨k,hk⟩ := g.surjective ⟨j,List.mem_toFinset.mpr hj⟩
      exact ⟨k,congrArg Subtype.val hk⟩
def hits (W : List (List ℕ)) (x y : ℕ) :=
  (W.filter (Balance.before x y)).toFinset
theorem hit_mem {w} : w ∈ hits W x y ↔ w ∈ W ∧ w.idxOf x < w.idxOf y := by
  simp [hits, Balance.before]
variable (C : Chart d p x y) (U : Balance.Uniform r p W)
def Chart.pull (r : ℕ → ℕ → Prop) (i j : Option (Fin d)) := r (C.lab i) (C.lab j)
theorem agree (a b : List ℕ) (ha : a.Nodup) (hb : b.Nodup) (ab : a.Perm b)
    (e : ∀ i ∈ a, ∀ j ∈ a, a.idxOf i < a.idxOf j → b.idxOf i < b.idxOf j) :
    a = b := by
  let rel (i j : ℕ) := b.idxOf i < b.idxOf j
  apply List.Perm.eq_of_pairwise (le := rel) _ _ _ ab
  · intro i j _ _ h g
    exact (lt_asymm h g).elim
  · rw [List.pairwise_iff_get]
    intro i j ij
    apply e _ (List.get_mem ..) _ (List.get_mem ..)
    rw [List.get_idxOf ha,List.get_idxOf ha]
    exact ij
  · rw [List.pairwise_iff_get]
    intro i j ij
    unfold rel
    rw [List.get_idxOf hb,List.get_idxOf hb]
    exact ij
include U in
theorem sortedWord (w₀ : ↥(hits W x y)) (f : ℕ → ℝ)
    (hx : x ∈ p) (hy : y ∈ p) (fxy : f x ≤ f y)
    (mono : ∀ i ∈ p, ∀ j ∈ p, r i j → f i ≤ f j) :
    ∃ w : ↥(hits W x y), ∀ i ∈ p, ∀ j ∈ p, w.val.idxOf i < w.val.idxOf j → f i ≤ f j := by
  let key (i) : ℝ ×ₗ ℕ := toLex (f i,w₀.val.idxOf i)
  let rel (i j) := key i ≤ key j
  obtain ⟨w,perm,q⟩ := Balance.sorted (p := rel) p (fun _ _ _ _ _ _ => le_trans)
    (fun _ _ _ _ => le_total _ _)
  have ord (i) (a : i ∈ p) (j) (b : j ∈ p)
      (h : f i ≤ f j) (g : w₀.val.idxOf i < w₀.val.idxOf j) : w.idxOf i < w.idxOf j := by
    have d := distinct_index (perm.symm.subset a) (perm.symm.subset b)
      (show i ≠ j from fun e => g.ne (congrArg w₀.val.idxOf e))
    by_contra! l
    have u := Balance.at_pair q (perm.symm.subset b) (perm.symm.subset a)
      (l.lt_of_ne (Ne.symm d))
    have v : key i < key j := Prod.Lex.lt_iff.mpr (h.eq_or_lt.symm.imp_right fun e => ⟨e,g⟩)
    exact v.not_ge u
  obtain ⟨mem,xy⟩ := hit_mem.mp w₀.property
  have top : Top r w := by
    intro i a j b ij
    have ma := perm.subset a
    have mb := perm.subset b
    exact ord i ma j mb (mono _ ma _ mb ij)
      (U.position mem i (U.sees mem ma) j (U.sees mem mb) ij)
  refine ⟨⟨w,hit_mem.mpr ⟨(U.all _).mpr ⟨perm,top⟩,ord x hx y hy fxy xy⟩⟩,?_⟩
  intro i a j b ij
  have k := Balance.at_pair q (perm.symm.subset a) (perm.symm.subset b) ij
  exact (Prod.Lex.le_iff.mp k).elim (fun h => le_of_lt h) (fun h => le_of_eq h.1)
end GapKS
end
end

section
namespace AFEquality
open Set
open scoped Pointwise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable def support (K : ConvexBody E) (u : E →L[ℝ] ℝ) : ℝ :=
  sSup (u '' (K : Set E))
theorem le_support (K : ConvexBody E) (u : E →L[ℝ] ℝ) {x : E} (hx : x ∈ K) :
    u x ≤ support K u :=
  le_csSup (K.isCompact.bddAbove_image u.continuous.continuousOn) ⟨x, hx, rfl⟩
theorem support_le (K : ConvexBody E) (u : E →L[ℝ] ℝ) {b : ℝ} :
    support K u ≤ b ↔ ∀ x ∈ K, u x ≤ b := by
  refine ⟨fun h x hx => (le_support K u hx).trans h, fun h => ?_⟩
  apply csSup_le (K.nonempty.image u)
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx
theorem support_attained (K : ConvexBody E) (u : E →L[ℝ] ℝ) :
    ∃ x ∈ K, u x = support K u := by
  obtain ⟨x, hx, hmax⟩ := K.isCompact.exists_isMaxOn K.nonempty u.continuous.continuousOn
  exact ⟨x, hx, le_antisymm (le_support K u hx) ((support_le K u).2 hmax)⟩
theorem support_add (K L : ConvexBody E) (u : E →L[ℝ] ℝ) :
    support (K + L) u = support K u + support L u := by
  apply le_antisymm
  · apply (support_le _ _).2
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [map_add]
    exact add_le_add (le_support K u hx) (le_support L u hy)
  · obtain ⟨x, hx, hK⟩ := support_attained K u
    obtain ⟨y, hy, hL⟩ := support_attained L u
    rw [← hK, ← hL, ← map_add]
    exact le_support _ u (Set.add_mem_add hx hy)
theorem mem_iff_le_support (K : ConvexBody E) (x : E) :
    x ∈ K ↔ ∀ u : E →L[ℝ] ℝ, u x ≤ support K u := by
  refine ⟨fun hx u => le_support K u hx, fun hall => ?_⟩
  by_contra hx
  obtain ⟨u, b, hK, hbx⟩ := geometric_hahn_banach_closed_point K.convex K.isCompact.isClosed hx
  exact hbx.not_ge <| (hall u).trans <| (support_le K u).2 fun y hy => (hK y hy).le
theorem support_injective : Function.Injective (support (E := E)) := by
  intro K L h
  apply SetLike.ext
  intro x
  rw [mem_iff_le_support, mem_iff_le_support, h]
end AFEquality
end

section
noncomputable section
namespace AFEquality
open Set
open scoped RealInnerProductSpace Pointwise
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Body (n : ℕ) := ConvexBody (Space n)
abbrev Sphere (n : ℕ) := Metric.sphere (0 : Space n) 1
variable {n : ℕ}
def pointBody (x : Space n) : Body n :=
  ⟨{x}, convex_singleton _, isCompact_singleton, singleton_nonempty _⟩
def ballBody (n : ℕ) : Body n :=
  ⟨Metric.closedBall 0 1, convex_closedBall _ _, isCompact_closedBall _ _,
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
def h (K : Body n) (u : Space n) : ℝ := support K (innerSL ℝ u)
theorem continuous_h (K : Body n) : Continuous (h K) :=
  K.isCompact.continuous_sSup (f := fun u x => ⟪u, x⟫) continuous_inner
def sphereSupport (K : Body n) : C(Sphere n, ℝ) :=
  ⟨fun u => h K u, (continuous_h K).comp continuous_subtype_val⟩
@[simp] theorem h_add (K L : Body n) (u : Space n) :
    h (K + L) u = h K u + h L u := support_add ..
@[simp] theorem h_point (x u : Space n) : h (pointBody x) u = ⟪u, x⟫ := by
  simp [h, support, pointBody, innerSL_apply_apply]
@[simp] theorem h_zero (u : Space n) : h (0 : Body n) u = 0 := by
  change h (pointBody 0) u = 0
  simp
theorem h_smul {a : ℝ} (ha : 0 ≤ a) (K : Body n) (u : Space n) :
    h (a • K) u = a * h K u := by
  let l := innerSL ℝ u
  apply le_antisymm
  · apply (support_le _ _).2
    rintro _ ⟨x, hx, rfl⟩
    simpa [h, l] using mul_le_mul_of_nonneg_left (le_support K l hx) ha
  · obtain ⟨x, hx, he⟩ := support_attained K l
    simpa [h, l, map_smul, ← he] using le_support (a • K) l (Set.smul_mem_smul_set hx)
@[simp] theorem h_unitBall (u : Sphere n) : h (ballBody n) u = 1 := by
  have hu : ‖(u : Space n)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  apply le_antisymm
  · apply (support_le _ _).2
    intro x hx
    have hx' : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    simpa [hu] using (real_inner_le_norm (u : Space n) x).trans
      (mul_le_mul_of_nonneg_left hx' (norm_nonneg _))
  · simpa [h, innerSL_apply_apply, real_inner_self_eq_norm_sq, hu] using
      (le_support (ballBody n) (innerSL ℝ (u : Space n))
        (show (u : Space n) ∈ ballBody n from Metric.sphere_subset_closedBall u.property))
theorem sphereSupport_eqOn_closure {K L : Body n} {s : Set (Sphere n)} :
    EqOn (sphereSupport K) (sphereSupport L) (closure s) ↔
      EqOn (sphereSupport K) (sphereSupport L) s :=
  ⟨fun hKL => hKL.mono subset_closure,
    fun hKL => hKL.closure (sphereSupport K).continuous (sphereSupport L).continuous⟩
def exposedFace (K : Body n) (u : Space n) : Set (Space n) :=
  {x | x ∈ K ∧ ⟪u, x⟫ = h K u}
theorem exposedFace_nonempty (K : Body n) (u : Space n) : (exposedFace K u).Nonempty := by
  obtain ⟨x, hx, hmax⟩ := support_attained K (innerSL ℝ u)
  exact ⟨x, hx, hmax⟩
def faceNormalCone (K : Body n) (u : Space n) : Set (Space n) :=
  {w | exposedFace K u ⊆ exposedFace K w}
def touchingCone (K : Body n) (u : Space n) : Set (Space n) :=
  ⋂₀ {F | Convex ℝ F ∧ IsExtreme ℝ (faceNormalCone K u) F ∧ u ∈ F}
theorem mem_touchingCone (K : Body n) (u : Space n) : u ∈ touchingCone K u :=
  fun _ hF => hF.2.2
def extremeDirections {m : ℕ} (C : Fin m → Body n) : Set (Sphere n) :=
  {u | ∀ I : Finset (Fin m), I.Nonempty →
    I.card ≤ Module.finrank ℝ (Submodule.span ℝ (touchingCone (∑ i ∈ I, C i) u))ᗮ}
end AFEquality
end
end

section
noncomputable section
namespace AFEquality
open MeasureTheory
open scoped Pointwise NNReal
variable {n : ℕ}
def bodyVolume (K : Body n) : ℝ := volume.real (K : Set (Space n))
def volumeDifferences (Ks : List (Body n)) : Body n → ℝ :=
  Ks.foldr fwdDiff bodyVolume
def mixedVolume (Ks : Fin n → Body n) : ℝ :=
  volumeDifferences (List.ofFn Ks) 0 / n.factorial
theorem volumeDifferences_perm {Ks Ls : List (Body n)} (p : Ks.Perm Ls) :
    volumeDifferences Ks = volumeDifferences Ls := by
  induction p with
  | nil => rfl
  | cons a p ih => exact congrArg (fwdDiff a) ih
  | swap a b l =>
    funext K
    simp [volumeDifferences, fwdDiff, add_right_comm]
    abel
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
theorem mixedVolume_perm (Ks : Fin n → Body n) (σ : Equiv.Perm (Fin n)) :
    mixedVolume (Ks ∘ σ) = mixedVolume Ks := by
  unfold mixedVolume
  rw [volumeDifferences_perm (σ.ofFn_comp_perm Ks)]
theorem bodyVolume_nsmul (K : Body n) (j : ℕ) :
    bodyVolume (j • K) = (j : ℝ) ^ n * bodyVolume K := by
  have hh : j • K = (j : ℝ≥0) • K := (Nat.cast_smul_eq_nsmul ℝ≥0 j K).symm
  rw [hh]
  change (volume ((j : ℝ) • (K : Set (Space n)))).toReal = _
  rw [Measure.addHaar_smul_of_nonneg _ (Nat.cast_nonneg j), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [bodyVolume, measureReal_def, finrank_euclideanSpace]
private theorem volumeDifferences_repeated (K : Body n) (k j : ℕ) :
    volumeDifferences (List.replicate k K) (j • K) =
      (fwdDiff (1 : ℝ))^[k] (fun t : ℝ => (bodyVolume K) • t ^ n) (j : ℝ) := by
  induction k generalizing j with
  | zero => simp [volumeDifferences, bodyVolume_nsmul, mul_comm]
  | succ k ih =>
    rw [List.replicate_succ, Function.iterate_succ_apply', fwdDiff]
    change volumeDifferences (List.replicate k K) (j • K + K) -
        volumeDifferences (List.replicate k K) (j • K) = _
    rw [← succ_nsmul, ih, ih, Nat.cast_succ]
theorem mixedVolume_self (K : Body n) : mixedVolume (fun _ => K) = bodyVolume K := by
  have h := volumeDifferences_repeated K n 0
  simp only [zero_nsmul, Nat.cast_zero] at h
  unfold mixedVolume
  rw [List.ofFn_const, h]
  change ((fwdDiff (1 : ℝ))^[n] (bodyVolume K • (fun t : ℝ => t ^ n))) 0 / _ = _
  rw [fwdDiff_iter_const_smul, fwdDiff_iter_eq_factorial]
  simp [Pi.smul_apply, smul_eq_mul, Nat.factorial_ne_zero]
theorem bodyVolume_add_point (K : Body n) (v : Space n) :
    bodyVolume (K + pointBody v) = bodyVolume K := by
  change (volume ((K : Set (Space n)) + {v})).toReal = _
  simp [Set.add_singleton, bodyVolume, measureReal_def, Set.image_add_right]
theorem volumeDifferences_add_point (Ks : List (Body n)) (K : Body n) (v : Space n) :
    volumeDifferences Ks (K + pointBody v) = volumeDifferences Ks K := by
  induction Ks generalizing K with
  | nil => exact bodyVolume_add_point K v
  | cons b bs ih =>
    change volumeDifferences bs (K + pointBody v + b) - volumeDifferences bs (K + pointBody v) = _
    rw [add_right_comm, ih, ih]
    rfl
theorem volumeDifferences_point {Ks : List (Body n)} {v : Space n} (hv : pointBody v ∈ Ks) :
    volumeDifferences Ks = 0 := by
  induction Ks with
  | nil => simp at hv
  | cons a as ih =>
    rcases List.mem_cons.mp hv with rfl | hmem
    · funext K
      exact sub_eq_zero.mpr (volumeDifferences_add_point as K v)
    · change fwdDiff a (volumeDifferences as) = _
      rw [ih hmem]
      ext x
      simp [fwdDiff]
theorem mixedVolume_point {Ks : Fin n → Body n} (i : Fin n) (v : Space n)
    (hv : Ks i = pointBody v) : mixedVolume Ks = 0 := by
  have hmem : pointBody v ∈ List.ofFn Ks := List.mem_ofFn.mpr ⟨i, hv⟩
  simp [mixedVolume, volumeDifferences_point hmem]
end AFEquality
end
end

section
noncomputable section
namespace GapKS
open MeasureTheory Set 
open scoped ENNReal
open AFEquality
variable {d : ℕ}
theorem axis (B K : Body d) (f : Body d → ℝ) (g : ℝ → ℝ)
    (h : ∀ i : ℕ, f (B + i • K) = g i) (k : ℕ) :
    (fwdDiff K)^[k] f B = (fwdDiff (1 : ℝ))^[k] g 0 := by
  rw [fwdDiff_iter_eq_sum_shift,fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [zero_add,nsmul_eq_mul,mul_one,h]
def delta (n j : ℕ) : ℝ := ((fwdDiff (1 : ℝ))^[n] (fun u => term u j)) 0
theorem delta_lt {n j : ℕ} (h : j < n) : delta n j = 0 := by
  have e : (fun u => term u j) = ((j.factorial:ℝ)⁻¹) • (fun u : ℝ => u^j) := by
    funext u
    simp [term, div_eq_mul_inv, mul_comm]
  unfold delta
  rw [e,fwdDiff_iter_const_smul,fwdDiff_iter_pow_eq_zero_of_lt h]
  simp
theorem delta_self (j : ℕ) : delta j j = 1 := by
  have e : (fun u => term u j) = ((j.factorial:ℝ)⁻¹) • (fun u : ℝ => u^j) := by
    funext u
    simp [term, div_eq_mul_inv, mul_comm]
  unfold delta
  rw [e,fwdDiff_iter_const_smul,fwdDiff_iter_eq_factorial]
  simp [Nat.factorial_ne_zero]
theorem delta_cross {d i j l : ℕ} (e : i+j=d) (h : l ≤ d) :
    delta i (d-l) * delta j l = if l = j then 1 else 0 := by
  rcases lt_trichotomy l j with a|a|a
  · rw [delta_lt a,mul_zero,if_neg a.ne]
  · subst l
    rw [show d-j=i by omega,delta_self,delta_self,mul_one,if_pos rfl]
  · rw [delta_lt (n:=i) (j:=d-l) (by omega),zero_mul,if_neg a.ne']
theorem axisSum {Ω : Type} [Fintype Ω] (K B : Body d) (f : Body d → ℝ)
    (k : ℕ) (g : Ω → ℕ) (c : Ω → ℝ)
    (h : ∀ i : ℕ, f (B+i • K) = ∑ w, c w * term i (g w)) :
    (fwdDiff K)^[k] f B = ∑ w, c w * delta k (g w) := by
  let G (w : Ω) : ℝ → ℝ := c w • (fun u => term u (g w))
  have a (i : ℕ) : f (B+i • K) = (∑ w, G w) i := by
    simpa only [Finset.sum_apply,G, Pi.smul_apply,smul_eq_mul] using h i
  rw [axis _ _ _ _ a, fwdDiff_iter_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold G
  rw [fwdDiff_iter_const_smul]
  rfl
theorem axes (K L : Body d) (i j : ℕ) :
    volumeDifferences (List.replicate i K ++ List.replicate j L) 0 =
    (fwdDiff K)^[i] ((fwdDiff L)^[j] bodyVolume) 0 := by
  have rep (k : ℕ) (A : Body d) (f : Body d → ℝ) :
      (List.replicate k A).foldr fwdDiff f = (fwdDiff A)^[k] f := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,List.foldr_cons,Function.iterate_succ_apply',ih]
  rw [volumeDifferences,List.foldr_append,rep,rep]
theorem extract {Ω : Type} [Fintype Ω] (K L : Body d) (i j : ℕ) (e : i+j=d)
    (l : Ω → ℕ) (b : ∀ w, l w ≤ d) (h : ∀ u t : ℕ, bodyVolume (u • K + t • L) =
      ∑ w : Ω, term u (d-l w) * term t (l w)) :
    volumeDifferences (List.replicate i K ++ List.replicate j L) 0 =
      ∑ w : Ω, if l w = j then (1:ℝ) else 0 := by
  have p (u : ℕ) : (fwdDiff L)^[j] bodyVolume (0+u • K) =
      ∑ w : Ω, delta j (l w) * term u (d-l w) := by
    rw [zero_add,axisSum L _ bodyVolume j l (fun w => term u (d-l w)) (h u)]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [axes,axisSum K 0 _ i (fun w => d-l w) (fun w => delta j (l w)) p]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mul_comm,delta_cross e (b w)]
end GapKS
end
end

section
noncomputable section
namespace GapKS
open MeasureTheory Set 
open scoped ENNReal
variable {α : Type} {x : α} {r : Option α → Option α → Prop} {u t : ℝ} {a : α → ℝ}
def window (s t d : ℝ) : ℝ := min t (max 0 (d-s))
theorem windowBound {s d : ℝ} (hs : 0 ≤ s) (hu : s ≤ u) (ht : 0 ≤ t)
    (hd : 0 ≤ d ∧ d ≤ u+t) : (0 ≤ d - window s t d ∧ d - window s t d ≤ u) ∧
    (0 ≤ window s t d ∧ window s t d ≤ t) := by
  refine ⟨?_,?_⟩
  · unfold window
    rw [min_def,max_def]
    split_ifs <;> constructor <;> linarith
  · exact ⟨le_min ht (le_max_left _ _),min_le_left _ _⟩
theorem windowOrder (s t d e : ℝ) (h : d ≤ e) :
    d-window s t d ≤ e-window s t e ∧ window s t d ≤ window s t e := by
  refine ⟨?_, min_le_min le_rfl (max_le_max le_rfl (sub_le_sub h le_rfl))⟩
  unfold window
  simp only [min_def, max_def]
  split_ifs <;> linarith
theorem sliceSplit (h : a ∈ slice x r u t) (ht : 0 ≤ t) :
    ∃ b ∈ slice x r u 0, ∃ c ∈ slice x r 0 t, b+c=a := by
  let c : α → ℝ := fun i => window (a x) t (a i)
  have hc : c x = 0 := by simp [c,window,ht]
  have e (i) : liftAt x t c i = window (a x) t (liftAt x t a i) := by
    cases i with
    | none => simp [liftAt,hc,window,ht]
    | some i => rfl
  have d (i) : liftAt x 0 (a-c) i = liftAt x t a i - window (a x) t (liftAt x t a i) := by
    cases i with
    | none => simp [liftAt,hc,window,ht]
    | some i => rfl
  have lo : 0 ≤ a x := (h.1 (some x)).1
  have hi : a x ≤ u := le_of_add_le_add_right ((h.1 none).2 : a x + t ≤ u + t)
  have lim (i) := windowBound lo hi ht (h.1 i)
  refine ⟨a-c,⟨?_,?_⟩,c,⟨?_,?_⟩,sub_add_cancel _ _⟩
  · intro i
    rw [d,add_zero]
    exact (lim i).1
  · intro i j ij
    rw [d,d]
    exact (windowOrder _ _ _ _ (h.2 _ _ ij)).1
  · intro i
    rw [e,zero_add]
    exact (lim i).2
  · intro i j ij
    rw [e,e]
    exact (windowOrder _ _ _ _ (h.2 _ _ ij)).2
theorem rescale {s : ℝ} (h : a ∈ slice x r (s*u) (s*t)) (hs : 0 ≤ s)
    (ne : (slice x r u t).Nonempty) : ∃ b ∈ slice x r u t, s • b = a := by
  rcases hs.eq_or_lt with f|f
  · subst s
    obtain ⟨b,hb⟩ := ne
    rw [zero_mul,zero_mul] at h
    exact ⟨b,hb,by rw [zero_smul,zeroSlice h]⟩
  refine ⟨s⁻¹ • a,?_,smul_inv_smul₀ f.ne' _⟩
  simpa only [inv_mul_cancel_left₀ f.ne'] using sliceScale h (inv_nonneg.mpr hs)
end GapKS
end
end

section
noncomputable section
namespace GapKS
open MeasureTheory Set 
open scoped ENNReal
open AFEquality
open scoped NNReal Pointwise
variable {d : ℕ} {x : Fin d} {r : Option (Fin d) → Option (Fin d) → Prop} {u t : ℝ}
def sliceBody (ne : (slice x r u t).Nonempty) : Body d where
  carrier := WithLp.ofLp ⁻¹' slice x r u t
  convex' := by
    intro a ha b hb k l hk hl h
    exact sliceConvex x r u t ha hb hk hl h
  isCompact' := by
    have cp : IsCompact (slice x r u t) :=
      isCompact_Icc.of_isClosed_subset (sliceClosed _ _ _ _) (sliceSub _ _ _ _)
    have e : (WithLp.ofLp ⁻¹' slice x r u t : Set (Space d)) =
        WithLp.toLp 2 '' slice x r u t := by
      ext z
      exact ⟨fun h => ⟨z.ofLp,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩
    rw [e]
    exact cp.image (PiLp.continuous_toLp _ _)
  nonempty' := by
    obtain ⟨z,h⟩ := ne
    exact ⟨WithLp.toLp 2 z,h⟩
theorem memberScale (ne : (slice x r u t).Nonempty) (m : ℕ) (z : Space d) :
    z ∈ m • sliceBody ne ↔ z.ofLp ∈ slice x r ((m:ℝ)*u) ((m:ℝ)*t) := by
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0]
  change z ∈ (↑(m : ℝ≥0) : ℝ) • (sliceBody ne : Set (Space d)) ↔ _
  rw [Set.mem_smul_set]
  simp only [NNReal.coe_natCast]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact sliceScale (a := w.ofLp) hw (by positivity)
  · intro h
    obtain ⟨w,hw,e⟩ := rescale h (by positivity) ne
    exact ⟨WithLp.toLp 2 w,hw,congrArg (WithLp.toLp 2) e⟩
theorem bodySum (nu : (slice x r 1 0).Nonempty) (nt : (slice x r 0 1).Nonempty)
    (j k : ℕ) : (↑(j • sliceBody nu + k • sliceBody nt) : Set (Space d)) =
      WithLp.ofLp ⁻¹' slice x r j k := by
  have U (w : Space d) : w ∈ j • sliceBody nu ↔ w.ofLp ∈ slice x r j 0 := by
    simpa using memberScale nu j w
  have T (w : Space d) : w ∈ k • sliceBody nt ↔ w.ofLp ∈ slice x r 0 k := by
    simpa using memberScale nt k w
  ext z
  rw [ConvexBody.coe_add, Set.mem_add,mem_preimage]
  constructor
  · rintro ⟨v,hv,w,hw,rfl⟩
    exact sliceAdd ((U _).mp hv) ((T _).mp hw)
  · intro h
    obtain ⟨v,hv,w,hw,e⟩ := sliceSplit h (by positivity)
    exact ⟨WithLp.toLp 2 v,(U _).mpr hv,WithLp.toLp 2 w,(T _).mpr hw,congrArg (WithLp.toLp 2) e⟩
theorem bodySumVolume (nu : (slice x r 1 0).Nonempty) (nt : (slice x r 0 1).Nonempty)
    (j k : ℕ) : bodyVolume (j • sliceBody nu + k • sliceBody nt) =
       volume.real (slice x r j k) := by
  unfold bodyVolume
  rw [bodySum,measureReal_def,measureReal_def]
  exact congrArg ENNReal.toReal ((PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (sliceClosed _ _ _ _).measurableSet.nullMeasurableSet)
end GapKS
end
end

section
noncomputable section
namespace GapKS
open MeasureTheory Set 
open scoped ENNReal
variable {α Ω : Type} [Fintype α] {x : α} {r : Option α → Option α → Prop}
    (A : Catalogue x r Ω) {u t : ℝ}
theorem generic (x : α) (t : ℝ) :
    ∀ᵐ z : α → ℝ, Function.Injective z ∧ ∀ i, i ≠ x → z i ≠ z x+t := by
  refine ae_inj.and (ae_all_iff.mpr fun i => ?_)
  by_cases e : i = x
  · exact Filter.Eventually.of_forall fun _ h => (h e).elim
  exact (coordinate_ne i x e t).mono fun _ m _ => m
theorem chamberMeasurable (x : α) (p : Option α → ℕ) (u t : ℝ) :
    MeasurableSet (chamber x p u t) := by
  have hc : Continuous (liftAt x t) := continuous_pi fun i => liftCont x t i
  exact ((cellClosed p (u+t)).preimage hc).measurableSet
theorem Catalogue.sub (w : Ω) : chamber x (A.pos w) u t ⊆ slice x r u t :=
  fun _ h => ⟨h.1,fun i j d => h.2 _ _ (A.extendsR w i j d)⟩
theorem Catalogue.disjoint {z : α → ℝ} (hz : Function.Injective z)
    (diff : ∀ i, i ≠ x → z i ≠ z x+t) {v w : Ω}
    (a : z ∈ chamber x (A.pos v) u t) (b : z ∈ chamber x (A.pos w) u t) : v = w := by
  apply A.unique
  intro i j ij
  by_contra! h
  have neq : i ≠ j := fun e => ij.ne (congrArg (A.pos v) e)
  have ji := h.lt_of_ne (fun e => neq (A.inj w e.symm))
  have eq := le_antisymm (a.2 i j ij) (b.2 j i ji)
  cases i with
  | none =>
    cases j with
    | none => exact neq rfl
    | some j =>
      have d : j ≠ x := fun e => by subst j;exact (A.xy v).not_ge ij.le
      exact diff j d eq.symm
  | some i =>
    cases j with
    | none =>
      have d : i ≠ x := fun e => by subst i;exact (A.xy w).not_ge ji.le
      exact diff i d eq
    | some j => exact neq (congrArg some (hz eq))
theorem Catalogue.sliceVolume [Fintype Ω] (hu : 0 ≤ u) (ht : 0 ≤ t) :
    volume.real (slice x r u t) =
       ∑ w : Ω, term u (Fintype.card α - A.off w) * term t (A.off w) := by
  have cover : ∀ᵐ z : α → ℝ, z ∈ slice x r u t → ∃! w : Ω, z ∈ chamber x (A.pos w) u t := by
    filter_upwards [generic x t] with z d h
    obtain ⟨w,hw⟩ := A.realize (liftAt x t z) (le_add_of_nonneg_right ht) h.2
    have e : z ∈ chamber x (A.pos w) u t := ⟨h.1,hw⟩
    exact ⟨w,e,fun _ m => A.disjoint d.1 d.2 m e⟩
  have fin (w : Ω) : volume (chamber x (A.pos w) u t) ≠ ∞ :=
    ((measure_mono ((A.sub w).trans (sliceSub _ _ u t))).trans_lt isCompact_Icc.measure_lt_top).ne
  rw [partition (fun w => chamber x (A.pos w) u t) (fun w => chamberMeasurable _ _ _ _)
    fin (fun w => A.sub w) cover]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [chamberVol (A.xy w) hu ht (A.inj w),A.size_in,A.size_out]
end GapKS
end
end

section
noncomputable section
namespace AFEquality
open MeasureTheory Set
def IsMixedAreaMeasure {m : ℕ} (C : Fin m → Body (m+1)) (μ : Measure (Sphere (m+1))) : Prop :=
  IsFiniteMeasure μ ∧ ∀ K : Body (m+1),
    ∫ u, sphereSupport K u ∂μ = ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons K C)
variable {k : ℕ}
def afVolume (K L : Body (k+2)) (C : Fin k → Body (k+2)) : ℝ :=
  mixedVolume (Fin.cons K (Fin.cons L C))
def DegeneratePair (C : Fin k → Body (k+2)) (M N : Body (k+2)) : Prop :=
  (¬ ∃ v, M = N + pointBody v) ∧ afVolume M N C = 0 ∧
    afVolume M (ballBody _) C = afVolume N (ballBody _) C
def EqualityOn (C : Fin k → Body (k+2)) (K L : Body (k+2)) (s : Set (Sphere (k+2))) : Prop :=
  ∃ (a : ℝ) (_ : 0 < a) (v : Space (k+2)) (m : ℕ) (M N : Fin m → Body (k+2)),
    (∀ i, DegeneratePair C (M i) (N i)) ∧
      EqOn (sphereSupport (K + ∑ i, N i))
        (sphereSupport (a • L + pointBody v + ∑ i, M i)) s
theorem equalityOn_closure (C : Fin k → Body (k+2)) (K L : Body (k+2)) (s : Set (Sphere (k+2))) :
    EqualityOn C K L (closure s) ↔ EqualityOn C K L s := by
  simp only [EqualityOn, sphereSupport_eqOn_closure]
def AFEqualityCase (K L : Body (k+2)) (C : Fin k → Body (k+2)) : Prop :=
  afVolume K L C ^ 2 = afVolume K K C * afVolume L L C
def SupportedClassification : Prop :=
  ∀ (d : ℕ) (C : Fin (d+1) → Body (d+3)),
    ∃ μ : Measure (Sphere (d+3)), IsMixedAreaMeasure (Fin.cons (ballBody _) C) μ ∧
      ∀ K L : Body (d+3), 0 < afVolume K L C →
        (AFEqualityCase K L C ↔ EqualityOn C K L μ.support)
def SchneiderFor {m : ℕ} (C : Fin m → Body (m+1)) : Prop :=
  ∃ μ : Measure (Sphere (m+1)), IsMixedAreaMeasure C μ ∧ μ.support = closure (extremeDirections C)
def SchneiderFour : Prop := ∀ C : Fin 3 → Body 4, SchneiderFor C
def BallSupportFive : Prop :=
  ∀ C : Fin 3 → Body 5, SchneiderFor (Fin.cons (ballBody 5) C)
def ExtremeClassificationThroughFive : Prop :=
  ∀ (d : ℕ), d ≤ 2 → ∀ (C : Fin (d+1) → Body (d+3)) (K L : Body (d+3)),
    0 < afVolume K L C →
      (AFEqualityCase K L C ↔ EqualityOn C K L (extremeDirections (Fin.cons (ballBody _) C)))
end AFEquality
end
end

section
noncomputable section
namespace AFEquality
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {n : ℕ}
def hullPair (K L : Body n) : Body n where
  carrier := closure (convexHull ℝ ((K : Set (Space n)) ∪ L))
  convex' := (convex_convexHull _ _).closure
  isCompact' := isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(totallyBounded_convexHull.mpr (K.isCompact.union L.isCompact).totallyBounded).closure,
      isClosed_closure.isComplete⟩
  nonempty' := (K.nonempty.mono subset_union_left).convexHull.closure
theorem h_hullPair (K L : Body n) (u : Space n) :
    h (hullPair K L) u = max (h K u) (h L u) := by
  let l := innerSL ℝ u
  let t := max (h K u) (h L u)
  have hsub : (K : Set (Space n)) ∪ L ⊆ {x | l x ≤ t} := by
    rintro x (hx | hx)
    · exact (le_support K l hx).trans (le_max_left ..)
    · exact (le_support L l hx).trans (le_max_right ..)
  apply le_antisymm
  · apply (support_le _ _).2
    exact closure_minimal (convexHull_min hsub (convex_halfSpace_le l.toLinearMap.isLinear _))
      (isClosed_le l.continuous continuous_const)
  · have hinc : (K : Set (Space n)) ∪ L ⊆ hullPair K L :=
      (subset_convexHull ℝ _).trans subset_closure
    exact max_le ((support_le _ _).2 fun x hx => le_support _ l (hinc (Or.inl hx)))
      ((support_le _ _).2 fun x hx => le_support _ l (hinc (Or.inr hx)))
def supportDifferences (n : ℕ) : Set C(Sphere n, ℝ) :=
  {f | ∃ K L : Body n, f = sphereSupport K - sphereSupport L}
private theorem neg_mem_diff {f : C(Sphere n, ℝ)} (hf : f ∈ supportDifferences n) :
    -f ∈ supportDifferences n := by
  obtain ⟨K,L,rfl⟩ := hf
  exact ⟨L, K, neg_sub ..⟩
private theorem sphereSupport_hullPair (K L : Body n) :
    sphereSupport (hullPair K L) = sphereSupport K ⊔ sphereSupport L :=
  ContinuousMap.ext fun u => h_hullPair K L u
private theorem sphereSupport_add (K L : Body n) :
    sphereSupport (K + L) = sphereSupport K + sphereSupport L :=
  ContinuousMap.ext fun u => h_add K L u
private theorem max_diff (a b c d : ℝ) : max (a-b) (c-d) = max (a+d) (c+b) - (b+d) := by
  by_cases e : a-b ≤ c-d
  · rw [max_eq_right e, max_eq_right (by linarith : a+d ≤ c+b)]
    ring
  · rw [max_eq_left (le_of_not_ge e), max_eq_left (by linarith : c+b ≤ a+d)]
    ring
private theorem sup_mem_diff {f g : C(Sphere n, ℝ)}
    (hf : f ∈ supportDifferences n) (hg : g ∈ supportDifferences n) :
    f ⊔ g ∈ supportDifferences n := by
  obtain ⟨A,B,rfl⟩ := hf
  obtain ⟨C,D,rfl⟩ := hg
  refine ⟨hullPair (A+D) (C+B), B+D, ?_⟩
  rw [sphereSupport_hullPair, sphereSupport_add, sphereSupport_add, sphereSupport_add]
  exact ContinuousMap.ext fun u =>
    max_diff (sphereSupport A u) (sphereSupport B u) (sphereSupport C u) (sphereSupport D u)
private theorem affine_mem_diff (w : Space n) (c : ℝ) :
    ∃ f ∈ supportDifferences n, ∀ u, f u = ⟪(u : Space n), w⟫ + c := by
  let K := pointBody w + max c 0 • ballBody n
  let L := max (-c) 0 • ballBody n
  refine ⟨sphereSupport K - sphereSupport L, ⟨K,L,rfl⟩, ?_⟩
  intro u
  change h K u - h L u = _
  simp only [K, L, h_add, h_point, h_smul (le_max_right _ _), h_unitBall, mul_one]
  grind
private theorem supportDifferences_separate : (supportDifferences n).SeparatesPointsStrongly := by
  intro v x y
  by_cases e : x = y
  · subst y
    obtain ⟨f,hf,hval⟩ := affine_mem_diff (0 : Space n) (v x)
    exact ⟨f, hf, by simp [hval], by simp [hval]⟩
  let w : Space n := x.val - y.val
  have hw : w ≠ 0 := sub_ne_zero.mpr (fun hxy => e (Subtype.ext hxy))
  have d : ⟪x.val, w⟫ - ⟪y.val, w⟫ ≠ 0 := by
    rw [← inner_sub_left]
    exact (real_inner_self_pos.mpr hw).ne'
  let a := (v x - v y) / (⟪x.val, w⟫ - ⟪y.val, w⟫)
  obtain ⟨f,hf,hval⟩ := affine_mem_diff (a • w) (v x - a * ⟪x.val, w⟫)
  refine ⟨f, hf, ?_, ?_⟩
  · simp only [hval, real_inner_smul_right]
    ring
  · simp only [hval, real_inner_smul_right, a]
    field_simp
    ring
theorem dense_supportDifferences (n : ℕ) : Dense (supportDifferences n) := by
  apply dense_iff_closure_eq.mpr
  apply ContinuousMap.sublattice_closure_eq_top
  · exact ⟨_, 0, 0, rfl⟩
  · intro f hf g hg
    simpa only [neg_sup, neg_neg] using neg_mem_diff (sup_mem_diff (neg_mem_diff hf) (neg_mem_diff hg))
  · exact fun _ hf _ hg => sup_mem_diff hf hg
  · exact supportDifferences_separate
theorem continuous_sphere_integral (μ : Measure (Sphere n)) [IsFiniteMeasure μ] :
    Continuous (fun f : C(Sphere n, ℝ) => ∫ u, f u ∂μ) := by
  have h := (MeasureTheory.continuous_integral (μ := μ) (G := ℝ)).comp
    (ContinuousMap.toLp (E := ℝ) 1 μ ℝ).continuous
  exact h.congr fun f => integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) μ f)
theorem measure_ext_support {μ ν : Measure (Sphere n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (heq : ∀ K : Body n, ∫ u, sphereSupport K u ∂μ = ∫ u, sphereSupport K u ∂ν) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hd : EqOn (fun g : C(Sphere n, ℝ) => ∫ u, g u ∂μ)
      (fun g : C(Sphere n, ℝ) => ∫ u, g u ∂ν) (supportDifferences n) := by
    rintro _ ⟨K, L, rfl⟩
    simp only [ContinuousMap.sub_apply]
    rw [integral_sub, integral_sub, heq, heq] <;>
      exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  exact hd.closure (continuous_sphere_integral μ) (continuous_sphere_integral ν)
    ((dense_supportDifferences n) f.toContinuousMap)
theorem IsMixedAreaMeasure.unique {m : ℕ} {C : Fin m → Body (m+1)} {μ ν : Measure (Sphere (m+1))}
    (hμ : IsMixedAreaMeasure C μ) (hν : IsMixedAreaMeasure C ν) : μ = ν := by
  letI := hμ.1
  letI := hν.1
  exact measure_ext_support fun K => (hμ.2 K).trans (hν.2 K).symm
end AFEquality
end
end

section
noncomputable section
namespace AFEquality
open Set Filter Metric MeasureTheory
open scoped Topology Pointwise
variable {n : ℕ}
private def radiusBall (r : ℝ) (hr : 0 ≤ r) : Body n :=
  ⟨closedBall 0 r, convex_closedBall _ _, isCompact_closedBall _ _,
    ⟨0, mem_closedBall_self hr⟩⟩
private theorem nearby_point {K L : Body n} {r : ℝ} (hd : dist K L < r)
    {x : Space n} (hx : x ∈ K) : ∃ y ∈ L, dist x y < r :=
  exists_dist_lt_of_hausdorffDist_lt hx hd ConvexBody.hausdorffEDist_ne_top
private theorem le_add_ball_of_dist_lt {K L : Body n} {r : ℝ} (hd : dist K L < r) :
    K ≤ L + radiusBall r (dist_nonneg.trans hd.le) := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := nearby_point hd hx
  exact ⟨y, hy, x-y, mem_closedBall_zero_iff.mpr (by simpa [dist_eq_norm] using hxy.le),
    by abel_nf⟩
private theorem cancel_common_body {K L Q : Body n} (hinc : K + Q ≤ L + Q) : K ≤ L := by
  intro x hx
  apply (mem_iff_le_support L x).mpr
  intro l
  have he : support (K+Q) l ≤ support (L+Q) l :=
    (support_le _ _).mpr fun y hy => le_support _ l (hinc hy)
  simp only [support_add, add_le_add_iff_right] at he
  exact (le_support _ l hx).trans he
theorem eventually_mem_of_interior {K : Body n} {x : Space n} (hx : x ∈ interior (K : Set _)) :
    ∀ᶠ L in 𝓝 K, x ∈ L := by
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  filter_upwards [ball_mem_nhds K hr] with L hL
  have hd : dist K L < r := (dist_comm L K) ▸ hL
  let Q : Body n := radiusBall r hr.le
  have hsub : pointBody x + Q ≤ K := by
    rintro _ ⟨_, ha, b, hb, rfl⟩
    change _ ∈ ({x} : Set (Space n)) at ha
    obtain rfl := mem_singleton_iff.mp ha
    apply hball
    simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using
      (mem_closedBall_zero_iff.mp hb)
  exact cancel_common_body (hsub.trans (le_add_ball_of_dist_lt hd))
    (show x ∈ pointBody x from rfl)
private theorem eventually_notMem {K : Body n} {x : Space n} (hx : x ∉ K) :
    ∀ᶠ L in 𝓝 K, x ∉ L := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp K.isClosed.isOpen_compl x hx
  filter_upwards [ball_mem_nhds K hr] with L hL hxL
  obtain ⟨y, hy, hxy⟩ := nearby_point hL hxL
  exact hball (by simpa [dist_comm] using hxy : y ∈ ball x r) hy
theorem continuous_bodyVolume (n : ℕ) : Continuous (bodyVolume (n := n)) := by
  classical
  rw [continuous_iff_continuousAt]
  intro K
  let Q : Body n := radiusBall 1 zero_le_one
  let B := (↑(K + Q) : Set (Space n))
  let ind (L : Body n) := (↑L : Set (Space n)).indicator (1 : Space n → ℝ)
  have hvol (L : Body n) : (∫ x, ind L x) = bodyVolume L := integral_indicator_one L.isClosed.measurableSet
  change Tendsto (fun L => bodyVolume L) (𝓝 K) (𝓝 (bodyVolume K))
  simp_rw [← hvol]
  apply tendsto_integral_filter_of_dominated_convergence (B.indicator (1 : Space n → ℝ))
  · exact .of_forall fun L => (measurable_one.indicator L.isClosed.measurableSet).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds K zero_lt_one] with L hL
    have hs : L ≤ K + Q := le_add_ball_of_dist_lt hL
    exact .of_forall fun x => by
      by_cases hx : x ∈ L
      · simp [ind, hx, show x ∈ B from hs hx]
      · by_cases hB : x ∈ B <;> simp [ind, hx, hB]
  · exact (integrableOn_const (K + Q).isCompact.measure_ne_top).integrable_indicator (K+Q).isClosed.measurableSet
  · have hfr : ∀ᵐ x ∂(volume : Measure (Space n)), x ∉ frontier (K : Set _) :=
      compl_mem_ae_iff.mpr (K.convex.addHaar_frontier volume)
    filter_upwards [hfr] with x hx
    apply tendsto_const_nhds.congr'
    by_cases hm : x ∈ K
    · have hi : x ∈ interior (K : Set _) := by
        by_contra hc
        exact hx ⟨subset_closure hm, hc⟩
      filter_upwards [eventually_mem_of_interior hi] with L hL
      simp [ind, hm, hL]
    · filter_upwards [eventually_notMem hm] with L hL
      simp [ind, hm, hL]
private theorem nearby_sum {K L K' L' : Body n} {r : ℝ} (hK : dist K K' < r)
    (hL : dist L L' < r) {x : Space n} (hx : x ∈ K + L) :
    ∃ y ∈ K' + L', dist x y ≤ r+r := by
  rcases hx with ⟨a, ha, b, hb, rfl⟩
  obtain ⟨a', ha', haa⟩ := nearby_point hK ha
  obtain ⟨b', hb', hbb⟩ := nearby_point hL hb
  exact ⟨a'+b', Set.add_mem_add ha' hb', (dist_add_add_le ..).trans (add_le_add haa.le hbb.le)⟩
theorem continuous_body_add (n : ℕ) :
    Continuous fun p : Body n × Body n => p.1 + p.2 := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε/3, by positivity, fun q hq => ?_⟩
  have h := max_lt_iff.mp (show max (dist q.1 p.1) (dist q.2 p.2) < ε/3 from hq)
  apply lt_of_le_of_lt (b := ε/3+ε/3) _ (by linarith)
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · exact fun _ hx => nearby_sum h.1 h.2 hx
  · exact fun _ hx => nearby_sum (by simpa only [dist_comm p.1 q.1] using h.1) (by simpa only [dist_comm p.2 q.2] using h.2) hx
private theorem continuous_differences {X : Type*} [TopologicalSpace X]
    (k : ℕ) (C : Fin k → X → Body n) (hc : ∀ i, Continuous (C i))
    (K : X → Body n) (hK : Continuous K) :
    Continuous fun x => volumeDifferences (List.ofFn (fun i => C i x)) (K x) := by
  induction k generalizing K with
  | zero => simpa [volumeDifferences, Function.comp_def] using (continuous_bodyVolume n).comp hK
  | succ k ih =>
    simp only [List.ofFn_succ, volumeDifferences, List.foldr_cons, fwdDiff]
    exact (ih (fun i => C i.succ) (fun i => hc i.succ) _
      ((continuous_body_add n).comp (hK.prodMk (hc 0)))).sub
      (ih (fun i => C i.succ) (fun i => hc i.succ) K hK)
theorem continuous_mixedVolume (n : ℕ) : Continuous (mixedVolume (n := n)) :=
  (continuous_differences (X := Fin n → Body n) n (fun i C => C i) continuous_apply (fun _ => 0) continuous_const).div_const _
end AFEquality
end
end

section
noncomputable section
namespace AFEquality
open Set Metric MeasureTheory
open scoped Topology RealInnerProductSpace NNReal
variable {n m : ℕ}
def IsPolytope (P : Body n) : Prop :=
  ∃ t : Set (Space n), t.Finite ∧ (P : Set (Space n)) = convexHull ℝ t
theorem dense_polytopes (n : ℕ) : Dense {P : Body n | IsPolytope P} := by
  rw [Metric.dense_iff]
  intro K ε hε
  obtain ⟨t, htK, ht, hnet⟩ := finite_approx_of_totallyBounded K.isCompact.totallyBounded
    (ε/2) (by positivity)
  have cover (x : Space n) (hx : x ∈ K) : ∃ y ∈ t, dist x y < ε/2 := by
    simpa only [mem_iUnion, exists_prop, mem_ball] using hnet hx
  obtain ⟨x,hx⟩ := K.nonempty
  obtain ⟨y,hy,-⟩ := cover x hx
  let P : Body n := ⟨convexHull ℝ t, convex_convexHull _ _, ht.isCompact_convexHull ℝ,
    ⟨y, subset_convexHull ℝ t hy⟩⟩
  refine ⟨P, ?_, ⟨t, ht, rfl⟩⟩
  change dist P K < ε
  rw [dist_comm]
  apply lt_of_le_of_lt (b := ε/2) _ (by linarith)
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · intro x hx
    obtain ⟨y, hy, hdist⟩ := cover x hx
    exact ⟨y, subset_convexHull ℝ t hy, hdist.le⟩
  · intro y hy
    exact ⟨y, convexHull_min htK K.convex hy, by rw [dist_self]; positivity⟩
private theorem support_sub_le_dist (K L : Body n) (u : Sphere n) :
    h K u - h L u ≤ dist K L := by
  obtain ⟨x,hx,hmax⟩ := support_attained K (innerSL ℝ u.val)
  obtain ⟨y,hy,hnear⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty x
  have hd := infDist_le_hausdorffDist_of_mem hx (ConvexBody.hausdorffEDist_ne_top (K := K) (L := L))
  have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hinner := real_inner_le_norm u.val (x-y)
  rw [hu, one_mul, inner_sub_right] at hinner
  change ⟪u.val, x⟫ = h K u at hmax
  have hle : ⟪u.val, y⟫ ≤ h L u := le_support L (innerSL ℝ u.val) hy
  rw [hnear, dist_eq_norm, ConvexBody.hausdorffDist_coe] at hd
  linarith
theorem lipschitz_sphereSupport (n : ℕ) : LipschitzWith 1 (sphereSupport (n := n)) := by
  apply LipschitzWith.of_dist_le_mul
  intro K L
  rw [NNReal.coe_one, one_mul, ContinuousMap.dist_le dist_nonneg]
  intro u
  rw [Real.dist_eq, abs_le]
  have h₁ := support_sub_le_dist K L u
  have h₂ := support_sub_le_dist L K u
  rw [dist_comm L K] at h₂
  change -(dist K L) ≤ h K u - h L u ∧ h K u - h L u ≤ dist K L
  constructor <;> linarith
def areaValue (K : Body (m+1)) (C : Fin m → Body (m+1)) :=
  ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons K C)
theorem continuous_areaValue (K : Body (m+1)) : Continuous (areaValue K) := by
  apply continuous_const.mul
  apply (continuous_mixedVolume _).comp
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_const
  · exact continuous_apply j
theorem continuous_areaValue_body (C : Fin m → Body (m+1)) :
    Continuous (fun K => areaValue K C) := by
  apply continuous_const.mul
  apply (continuous_mixedVolume _).comp
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_id
  · exact continuous_const
theorem isMixedAreaMeasure_of_polytope_tests {C : Fin m → Body (m+1)}
    (μ : FiniteMeasure (Sphere (m+1))) (hpoly : ∀ P : Body (m+1), IsPolytope P →
      ∫ u, sphereSupport P u ∂μ = ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons P C)) :
    IsMixedAreaMeasure C μ := by
  refine ⟨inferInstance, fun K => ?_⟩
  have he : EqOn (fun P : Body (m+1) => ∫ u, sphereSupport P u ∂μ) (fun P => areaValue P C)
      {P | IsPolytope P} := fun _ hp => hpoly _ hp
  exact he.closure ((continuous_sphere_integral (μ : Measure (Sphere (m+1)))).comp (lipschitz_sphereSupport (m+1)).continuous)
    (continuous_areaValue_body C) ((dense_polytopes _) K)
theorem closed_represented_bounded_in (R : ℝ≥0) (F : Set (FiniteMeasure (Sphere (m+1))))
    (hF : IsClosed F) :
    IsClosed {C : Fin m → Body (m+1) | ∃ μ : FiniteMeasure (Sphere (m+1)),
      μ.mass ≤ R ∧ μ ∈ F ∧ IsMixedAreaMeasure C μ} := by
  let S := {μ : FiniteMeasure (Sphere (m+1)) | μ.mass ≤ R}
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_setOf_finiteMeasure_le_of_compactSpace _ R)
  let T := {p : (Fin m → Body (m+1)) × S | ∀ K : Body (m+1),
    ∫ u, sphereSupport K u ∂(p.2.val) = areaValue K p.1}
  have hT : IsClosed T := by
    change IsClosed {p : (Fin m → Body (m+1)) × S | ∀ K, _}
    simp only [setOf_forall]
    exact isClosed_iInter fun K => isClosed_eq
      ((FiniteMeasure.continuous_integral_continuousMap (sphereSupport K)).comp
        (continuous_subtype_val.comp continuous_snd))
      ((continuous_areaValue K).comp continuous_fst)
  have hImage := isClosedMap_fst_of_compactSpace _ (hT.inter
    (hF.preimage (continuous_subtype_val.comp continuous_snd)))
  convert hImage using 1
  ext C
  constructor
  · rintro ⟨μ,hR,hμF,hμ⟩
    exact ⟨(C,⟨μ,hR⟩), ⟨hμ.2,hμF⟩, rfl⟩
  · rintro ⟨⟨C,μ⟩,⟨hp,hF⟩,rfl⟩
    exact ⟨μ.val,μ.property,hF,inferInstance,hp⟩
private theorem closed_represented_bounded (R : ℝ≥0) :
    IsClosed {C : Fin m → Body (m+1) | ∃ μ : FiniteMeasure (Sphere (m+1)),
      μ.mass ≤ R ∧ IsMixedAreaMeasure C μ} := by
  simpa using closed_represented_bounded_in (m := m) R univ isClosed_univ
theorem mass_eq_ball_area {D : Fin m → Body (m+1)} {μ : FiniteMeasure (Sphere (m+1))}
    (hμ : IsMixedAreaMeasure D μ) : (μ.mass : ℝ) = areaValue (ballBody _) D := by
  have mass := hμ.2 (ballBody _)
  have hb : sphereSupport (ballBody (m+1)) = (1 : C(Sphere (m+1), ℝ)) :=
    ContinuousMap.ext fun u => h_unitBall u
  simp only [hb,ContinuousMap.one_apply,integral_const,smul_eq_mul,mul_one] at mass
  rw [← ENNReal.coe_toReal,FiniteMeasure.ennreal_mass]
  exact mass
theorem existsUnique_area_of_dense_references (P : Set (Fin m → Body (m+1))) (denseP : Dense P)
    (hp : ∀ D ∈ P, ∃ μ : FiniteMeasure (Sphere (m+1)), IsMixedAreaMeasure D μ)
    (C : Fin m → Body (m+1)) : ∃! μ : Measure (Sphere (m+1)), IsMixedAreaMeasure C μ := by
  let R : ℝ≥0 := ⟨|areaValue (ballBody _) C|+1, by positivity⟩
  let U := {D : Fin m → Body (m+1) | areaValue (ballBody _) D < R}
  have hU : IsOpen U := isOpen_lt (continuous_areaValue _) continuous_const
  have hC : C ∈ U := by
    change areaValue _ C < |areaValue _ C|+1
    linarith [le_abs_self (areaValue (ballBody _) C)]
  have hin : P ∩ U ⊆ {D : Fin m → Body (m+1) | ∃ μ : FiniteMeasure (Sphere (m+1)),
      μ.mass ≤ R ∧ IsMixedAreaMeasure D μ} := by
    rintro D ⟨hD, hDU⟩
    obtain ⟨μ,H⟩ := hp D hD
    refine ⟨μ, ?_, H⟩
    exact_mod_cast ((mass_eq_ball_area H).trans_le (le_of_lt hDU) : (μ.mass : ℝ) ≤ (R : ℝ))
  obtain ⟨μ, -, hμ⟩ := closure_minimal hin (closed_represented_bounded R)
    (hU.closure_inter ⟨denseP C, hC⟩)
  exact ⟨μ,hμ,fun _ hν => hν.unique hμ⟩
theorem existsUnique_area_of_polytope_formula
    (hp : ∀ C : Fin m → Body (m+1), (∀ i, IsPolytope (C i)) →
      ∃ μ : FiniteMeasure (Sphere (m+1)), ∀ P : Body (m+1), IsPolytope P →
        ∫ u, sphereSupport P u ∂μ = ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons P C))
    (C : Fin m → Body (m+1)) : ∃! μ : Measure (Sphere (m+1)), IsMixedAreaMeasure C μ := by
  let P := Set.univ.pi (fun _ : Fin m => {K : Body (m+1) | IsPolytope K})
  apply existsUnique_area_of_dense_references P (dense_pi _ (fun _ _ => dense_polytopes _)) _ C
  intro D hD
  obtain ⟨μ,hμ⟩ := hp D fun i => hD i trivial
  exact ⟨μ,isMixedAreaMeasure_of_polytope_tests μ hμ⟩
end AFEquality
end
end

section
noncomputable section
namespace AFEquality
open Set MeasureTheory
open scoped Pointwise Topology RealInnerProductSpace
variable {m : ℕ}
theorem IsPolytope.add {K L : Body m} (hK : IsPolytope K) (hL : IsPolytope L) :
    IsPolytope (K+L) := by
  obtain ⟨V,hV,hK⟩ := hK
  obtain ⟨W,hW,hL⟩ := hL
  refine ⟨V+W, hV.add hW, ?_⟩
  rw [ConvexBody.coe_add, hK, hL, convexHull_add]
theorem IsPolytope.smul {K : Body m} (hK : IsPolytope K) (t : ℝ) :
    IsPolytope (t • K) := by
  obtain ⟨V,hV,hK⟩ := hK
  refine ⟨t • V, hV.smul_set, ?_⟩
  change t • (K : Set (Space m)) = _
  rw [hK, convexHull_smul]
theorem isExposed_exposedFace (K : Body m) (u : Space m) :
    IsExposed ℝ (K : Set (Space m)) (exposedFace K u) := by
  intro _
  refine ⟨innerSL ℝ u, ?_⟩
  ext x
  change (x ∈ K ∧ (innerSL ℝ u) x = support K (innerSL ℝ u)) ↔
    x ∈ K ∧ ∀ y ∈ K, (innerSL ℝ u) y ≤ (innerSL ℝ u) x
  constructor
  · rintro ⟨hx, he⟩
    exact ⟨hx, fun y hy ↦ he ▸ le_support K _ hy⟩
  · rintro ⟨hx, he⟩
    exact ⟨hx, le_antisymm (le_support _ _ hx) ((support_le _ _).mpr he)⟩
theorem exposedFace_eq_convexHull_generators {K : Body m} {V : Set (Space m)}
    (hV : V.Finite) (hK : (K : Set (Space m)) = convexHull ℝ V) (u : Space m) :
    exposedFace K u = convexHull ℝ (V ∩ exposedFace K u) := by
  let F := exposedFace K u
  have he := isExposed_exposedFace K u
  have hf : IsCompact F := he.isCompact K.isCompact
  have hv : Convex ℝ F := he.convex K.convex
  have sub : F.extremePoints ℝ ⊆ V ∩ F := by
    intro x hx
    have h := he.isExtreme.extremePoints_subset_extremePoints hx
    rw [hK] at h
    exact ⟨extremePoints_convexHull_subset h, hx.1⟩
  change F = convexHull ℝ (V ∩ F)
  apply Subset.antisymm
  · conv_lhs => rw [← closure_convexHull_extremePoints hf hv]
    exact closure_minimal (convexHull_mono sub)
      ((hV.subset inter_subset_left).isCompact_convexHull ℝ).isClosed
  · exact convexHull_min inter_subset_right hv
theorem finite_exposedFaces {K : Body m} (hK : IsPolytope K) :
    (Set.range (exposedFace K)).Finite := by
  obtain ⟨V, hV, hK⟩ := hK
  refine (hV.powerset.image (convexHull ℝ)).subset ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨V ∩ exposedFace K u, inter_subset_left, (exposedFace_eq_convexHull_generators hV hK u).symm⟩
theorem exists_normal_of_mem_frontier {K : Body m} (hI : (interior (K : Set (Space m))).Nonempty)
    {x : Space m} (hx : x ∈ frontier (K : Set (Space m))) :
    ∃ u : Space m, u ≠ 0 ∧ x ∈ exposedFace K u := by
  obtain ⟨f, hf, hmax⟩ := geometric_hahn_banach_of_nonempty_interior_point K.convex hx.2 hI
  let u := (InnerProductSpace.toDual ℝ (Space m)).symm f
  have huf (y : Space m) : (innerSL ℝ u) y = f y := by
    simpa only [innerSL_apply_apply, u] using
      (InnerProductSpace.toDual_symm_apply (x := y) (y := f))
  have hne : u ≠ 0 := by
    intro h
    apply hf
    ext y
    rw [← huf, h]
    simp
  have hxK : x ∈ K := K.isCompact.isClosed.closure_subset_iff.mpr Subset.rfl hx.1
  refine ⟨u, hne, hxK, le_antisymm (le_support K (innerSL ℝ u) hxK) ?_⟩
  apply (support_le K _).mpr
  intro y hy
  change (innerSL ℝ u) y ≤ (innerSL ℝ u) x
  simpa only [huf] using hmax y hy
theorem exists_radial_exposedFace {K : Body m} (h₀ : (0 : Space m) ∈ interior (K : Set (Space m)))
    {x : Space m} (hx : x ∈ K) (hx₀ : x ≠ 0) :
    ∃ (u y : Space m) (t : ℝ), u ≠ 0 ∧ y ∈ exposedFace K u ∧
      t ∈ Ioc (0 : ℝ) 1 ∧ x = t • y := by
  let t := gauge (K : Set (Space m)) x
  have hN := mem_interior_iff_mem_nhds.mp h₀
  have ht : 0 < t :=
    (gauge_pos (absorbent_nhds_zero hN) (K.isCompact.isVonNBounded ℝ)).mpr hx₀
  have hfront : t⁻¹ • x ∈ frontier (K : Set (Space m)) := by
    apply (gauge_eq_one_iff_mem_frontier K.convex hN).mp
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr ht.le), smul_eq_mul]
    exact inv_mul_cancel₀ ht.ne'
  obtain ⟨u,hu,hy⟩ := exists_normal_of_mem_frontier ⟨0,h₀⟩ hfront
  exact ⟨u, t⁻¹ • x, t, hu, hy, ⟨ht, gauge_le_one_of_mem hx⟩,
    by simp [smul_smul, ht.ne']⟩
theorem support_pos_of_zero_mem_interior {K : Body m}
    (h₀ : (0 : Space m) ∈ interior (K : Set (Space m))) {u : Space m} (hu : u ≠ 0) :
    0 < h K u := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h₀)
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let a := ε / (2 * ‖u‖)
  have ha : 0 < a := div_pos hε (by positivity)
  have hau : ‖a • u‖ = ε/2 := by
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    dsimp [a]
    field_simp
  have hx : a • u ∈ K := hb (Metric.mem_ball.mpr (by
    rw [dist_zero_right, hau]
    linarith))
  have hsup := le_support K (innerSL ℝ u) hx
  change ⟪u, a • u⟫ ≤ h K u at hsup
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hsup
  exact (mul_pos ha (sq_pos_of_pos hnu)).trans_le hsup
def facePyramid (F : Set (Space m)) : Set (Space m) :=
  (fun q : ℝ × Space m ↦ q.1 • q.2) '' (Icc 0 1 ×ˢ F)
theorem isCompact_facePyramid {F : Set (Space m)} (hF : IsCompact F) :
    IsCompact (facePyramid F) :=
  (isCompact_Icc.prod hF).image (by fun_prop)
private def normalForm (K : Body m) (u : Space m) : Space m →ₗ[ℝ] ℝ :=
  (h K u)⁻¹ • (innerSL ℝ u).toLinearMap
private theorem normalForm_le {K : Body m} {u x : Space m}
    (hu : 0 < h K u) (hx : x ∈ K) : normalForm K u x ≤ 1 := by
  have hx' := le_support K (innerSL ℝ u) hx
  change (innerSL ℝ u) x ≤ h K u at hx'
  change (h K u)⁻¹ * (innerSL ℝ u) x ≤ 1
  simpa [hu.ne'] using mul_le_mul_of_nonneg_left hx' (inv_nonneg.mpr hu.le)
private theorem exposedFace_iff_normalForm {K : Body m} {u x : Space m} (hu : 0 < h K u) :
    x ∈ exposedFace K u ↔ x ∈ K ∧ normalForm K u x = 1 := by
  change (x ∈ K ∧ (innerSL ℝ u) x = h K u) ↔
    x ∈ K ∧ (h K u)⁻¹ * (innerSL ℝ u) x = 1
  rw [inv_mul_eq_div, div_eq_one_iff_eq hu.ne']
theorem aeDisjoint_facePyramids {K : Body m} {u v : Space m}
    (hu : 0 < h K u) (hv : 0 < h K v) (hne : exposedFace K u ≠ exposedFace K v) :
    AEDisjoint volume (facePyramid (exposedFace K u)) (facePyramid (exposedFace K v)) := by
  let f := normalForm K u - normalForm K v
  have hf : f ≠ 0 := by
    intro he
    have eqv : normalForm K u = normalForm K v := sub_eq_zero.mp he
    apply hne
    ext x
    rw [exposedFace_iff_normalForm hu, exposedFace_iff_normalForm hv, eqv]
  apply measure_mono_null (t := (LinearMap.ker f : Set (Space m))) _ (Measure.addHaar_submodule
    volume _ (fun h ↦ hf (LinearMap.ker_eq_top.mp h)))
  rintro x ⟨⟨⟨t,a⟩, ⟨ht, ha⟩, htx⟩, ⟨⟨s,b⟩, ⟨hs,hb⟩, hsx⟩⟩
  change t • a = x at htx
  change s • b = x at hsx
  have hua : normalForm K u a = 1 := ((exposedFace_iff_normalForm hu).mp ha).2
  have hvb : normalForm K v b = 1 := ((exposedFace_iff_normalForm hv).mp hb).2
  have hux : normalForm K u x = t := by rw [← htx, map_smul, hua, smul_eq_mul, mul_one]
  have hvx : normalForm K v x = s := by rw [← hsx, map_smul, hvb, smul_eq_mul, mul_one]
  have hts : t ≤ s := by
    rw [← hux, ← hsx, map_smul, smul_eq_mul]
    exact mul_le_of_le_one_right hs.1 (normalForm_le hu hb.1)
  have hst : s ≤ t := by
    rw [← hvx, ← htx, map_smul, smul_eq_mul]
    exact mul_le_of_le_one_right ht.1 (normalForm_le hv ha.1)
  change normalForm K u x - normalForm K v x = 0
  rw [hux, hvx, le_antisymm hts hst, sub_self]
def polytopeFaces (K : Body m) (hK : IsPolytope K) : Finset (Set (Space m)) :=
  ((finite_exposedFaces hK).subset
    (show {F | ∃ u : Space m, u ≠ 0 ∧ F = exposedFace K u} ⊆ range (exposedFace K) from
      fun _ ⟨u, _, hu⟩ ↦ ⟨u,hu.symm⟩)).toFinset
theorem mem_polytopeFaces {K : Body m} {hK : IsPolytope K} {F : Set (Space m)} :
    F ∈ polytopeFaces K hK ↔ ∃ u : Space m, u ≠ 0 ∧ F = exposedFace K u :=
  Set.Finite.mem_toFinset _
theorem polytope_eq_union_facePyramids {K : Body (m+1)} (hK : IsPolytope K)
    (h₀ : (0 : Space (m+1)) ∈ interior (K : Set (Space (m+1)))) :
    (K : Set (Space (m+1))) = ⋃ F ∈ polytopeFaces K hK, facePyramid F := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · intro hx
    by_cases hz : x = 0
    · subst x
      obtain ⟨u,hu⟩ := exists_ne (0 : Space (m+1))
      obtain ⟨y,hy⟩ := exposedFace_nonempty K u
      exact ⟨exposedFace K u, mem_polytopeFaces.mpr ⟨u,hu,rfl⟩,
        (0,y), ⟨⟨le_rfl, zero_le_one⟩,hy⟩, zero_smul _ _⟩
    · obtain ⟨u,y,t,hu,hy,ht,he⟩ := exists_radial_exposedFace h₀ hx hz
      exact ⟨exposedFace K u, mem_polytopeFaces.mpr ⟨u,hu,rfl⟩,
        (t,y), ⟨⟨ht.1.le,ht.2⟩,hy⟩,he.symm⟩
  · rintro ⟨F, hF, ⟨t,y⟩, ⟨ht,hy⟩, rfl⟩
    obtain ⟨u,_,rfl⟩ := mem_polytopeFaces.mp hF
    simpa using K.convex (interior_subset h₀) hy.1 (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
theorem bodyVolume_eq_sum_facePyramids {K : Body (m+1)} (hK : IsPolytope K)
    (h₀ : (0 : Space (m+1)) ∈ interior (K : Set (Space (m+1)))) :
    bodyVolume K = ∑ F ∈ polytopeFaces K hK, volume.real (facePyramid F) := by
  have hc (F) (hF : F ∈ polytopeFaces K hK) : IsCompact (facePyramid F) := by
    obtain ⟨u, _, rfl⟩ := mem_polytopeFaces.mp hF
    exact isCompact_facePyramid ((isExposed_exposedFace K u).isCompact K.isCompact)
  unfold bodyVolume
  rw [polytope_eq_union_facePyramids hK h₀]
  apply measureReal_biUnion_finset₀
  · intro F hF G hG hne
    obtain ⟨u,hu,rfl⟩ := mem_polytopeFaces.mp hF
    obtain ⟨v,hv,rfl⟩ := mem_polytopeFaces.mp hG
    exact aeDisjoint_facePyramids (support_pos_of_zero_mem_interior h₀ hu)
      (support_pos_of_zero_mem_interior h₀ hv) hne
  · exact fun F hF ↦ (hc F hF).measurableSet.nullMeasurableSet
  · exact fun F hF ↦ (hc F hF).measure_lt_top.ne
def normalPyramid (H : ℝ) (B : Set (Space m)) : Set (ℝ × Space m) :=
  {q | q.1 ∈ Icc 0 H ∧ q.2 ∈ (q.1 / H) • B}
theorem isCompact_normalPyramid {B : Set (Space m)} (hB : IsCompact B) (H : ℝ) :
    IsCompact (normalPyramid H B) := by
  let p := fun q : ℝ × Space m ↦ (q.1, (q.1 / H) • q.2)
  have he : normalPyramid H B = p '' (Icc 0 H ×ˢ B) := by
    ext q
    constructor
    · rintro ⟨ht, b, hb, he⟩
      exact ⟨(q.1, b), ⟨ht, hb⟩, Prod.ext rfl he⟩
    · rintro ⟨⟨t,b⟩, ⟨ht,hb⟩, rfl⟩
      exact ⟨ht,b,hb,rfl⟩
  rw [he]
  exact (isCompact_Icc.prod hB).image (by dsimp [p]; fun_prop)
theorem normalPyramid_eq_convexHull {H : ℝ} (hH : 0 < H) {B : Set (Space m)}
    (hv : Convex ℝ B) (hne : B.Nonempty) :
    normalPyramid H B = convexHull ℝ (insert (0 : ℝ × Space m) ({H} ×ˢ B)) := by
  rw [convexHull_insert ((singleton_nonempty H).prod hne),
    ((convex_singleton H).prod hv).convexHull_eq]
  ext q
  rw [mem_convexJoin]
  constructor
  · rintro ⟨ht, b, hb, he⟩
    refine ⟨0, rfl, (H, b), ⟨rfl, hb⟩, 1 - q.1/H, q.1/H,
      sub_nonneg.mpr ((div_le_one hH).mpr ht.2), div_nonneg ht.1 hH.le, by ring, ?_⟩
    rw [smul_zero, zero_add]
    exact Prod.ext (div_mul_cancel₀ _ hH.ne') he
  · rintro ⟨_, rfl, ⟨t,b⟩, ⟨ht,hb⟩, a, c, ha, hc, hac, rfl⟩
    have ht' : t = H := ht
    subst t
    simp only [smul_zero, zero_add]
    change c * H ∈ Icc 0 H ∧ _ ∈ (c * H / H) • B
    rw [mul_div_cancel_right₀ _ hH.ne']
    exact ⟨⟨mul_nonneg hc hH.le, by nlinarith⟩, b, hb, rfl⟩
theorem volume_normalPyramid {H : ℝ} (hH : 0 < H) {B : Set (Space m)} (hB : IsCompact B) :
    volume.real (normalPyramid H B) = H * volume.real B / (m + 1 : ℝ) := by
  classical
  let T := normalPyramid H B
  have hc : IsCompact T := isCompact_normalPyramid hB H
  have hi : Integrable (T.indicator (1 : ℝ × Space m → ℝ)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, integrable_indicator_iff hc.measurableSet]
    exact integrableOn_const hc.measure_lt_top.ne
  have per (t : ℝ) :
      (∫ x : Space m, T.indicator (1 : ℝ × Space m → ℝ) (t,x)) =
        (Icc 0 H).indicator (fun r : ℝ ↦ (r/H)^m * volume.real B) t := by
    by_cases ht : t ∈ Icc 0 H
    · rw [indicator_of_mem ht]
      have he : (fun x : Space m ↦ T.indicator (1 : ℝ × Space m → ℝ) (t,x)) =
          ((t/H) • B).indicator (1 : Space m → ℝ) := by
        ext x
        simp [T, normalPyramid, indicator, ht.1, ht.2]
      rw [he, integral_indicator_one (hB.smul (t/H)).measurableSet, measureReal_def,
        Measure.addHaar_smul_of_nonneg _ (div_nonneg ht.1 hH.le),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (div_nonneg ht.1 hH.le) _)]
      simp [measureReal_def, finrank_euclideanSpace]
    · have hn : ¬ (0 ≤ t ∧ t ≤ H) := ht
      simp [T, normalPyramid, indicator, hn]
  change volume.real T = _
  rw [← integral_indicator_one hc.measurableSet, Measure.volume_eq_prod,
    integral_prod _ hi]
  simp_rw [per]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hH.le, intervalIntegral.integral_mul_const]
  simp_rw [div_pow]
  rw [intervalIntegral.integral_div, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, pow_succ]
  field_simp [hH.ne']
private def localRotatenormal (u : Sphere (m+1)) : Space (m+1) ≃ₗᵢ[ℝ] Space (m+1) :=
  Submodule.reflection (ℝ ∙ (u.val - EuclideanSpace.single 0 (1 : ℝ)))ᗮ
private theorem localRotatenormal_self (u : Sphere (m+1)) :
    localRotatenormal u u.val = EuclideanSpace.single 0 (1 : ℝ) := by
  apply Submodule.reflection_sub
  simp
private def localNormalcoordinates (u : Sphere (m+1)) : Space (m+1) →ₗ[ℝ] (ℝ × Space m) where
  toFun x := ((localRotatenormal u x) 0, WithLp.toLp 2 (fun j ↦ (localRotatenormal u x) ((0 : Fin (m+1)).succAbove j)))
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl
private theorem localNormalcoordinates_fst (u : Sphere (m+1)) (x : Space (m+1)) :
    (localNormalcoordinates u x).1 = ⟪u.val,x⟫ := by
  rw [← (localRotatenormal u).inner_map_map u.val x, localRotatenormal_self, EuclideanSpace.inner_single_left]
  simp [localNormalcoordinates]
private theorem localNormalcoordinates_volume (u : Sphere (m+1)) (T : Set (Space (m+1))) :
    volume (localNormalcoordinates u '' T) = volume T := by
  let e₁ := (localRotatenormal u).toHomeomorph.toMeasurableEquiv
  let e₂ := (MeasurableEquiv.toLp 2 (Fin (m+1) → ℝ)).symm
  let e₃ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) ↦ ℝ) 0
  let e₄ := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ))
  let e := ((e₁.trans e₂).trans e₃).trans e₄
  have hp₄ : MeasurePreserving e₄ volume volume := by
    exact (MeasurePreserving.id (μ := (volume : Measure ℝ))).prod (PiLp.volume_preserving_toLp (Fin m))
  have hp : MeasurePreserving e volume volume :=
    hp₄.comp ((volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) 0).comp
      ((PiLp.volume_preserving_ofLp (Fin (m+1))).comp (localRotatenormal u).measurePreserving))
  change volume (e '' T) = _
  rw [MeasurableEquiv.image_eq_preimage_symm]
  exact hp.symm.measure_preimage_equiv T
def exposedFaceArea (K : Body (m+1)) (u : Sphere (m+1)) : ℝ :=
  volume.real ((fun x ↦ (localNormalcoordinates u x).2) '' exposedFace K u)
private def localTangentcoordinates (u : Sphere (m+1)) : Space (m+1) →ₗ[ℝ] Space m :=
  (LinearMap.snd ℝ ℝ (Space m)).comp (localNormalcoordinates u)
def projectedFace (K : Body (m+1)) (u : Sphere (m+1)) : Body m :=
  let F := exposedFace K u.val
  let A := localTangentcoordinates u
  let he := isExposed_exposedFace K u.val
  ⟨A '' F, (he.convex K.convex).linear_image A,
    (he.isCompact K.isCompact).image A.continuous_of_finiteDimensional,
    (exposedFace_nonempty K u.val).image _⟩
theorem projectedFace_isPolytope {K : Body (m+1)} (hK : IsPolytope K) (u : Sphere (m+1)) :
    IsPolytope (projectedFace K u) := by
  obtain ⟨V,hV,hK⟩ := hK
  refine ⟨localTangentcoordinates u '' (V ∩ exposedFace K u.val),
    (hV.subset inter_subset_left).image _, ?_⟩
  change localTangentcoordinates u '' exposedFace K u.val = _
  conv_lhs => rw [exposedFace_eq_convexHull_generators hV hK u.val]
  exact (localTangentcoordinates u).image_convexHull _
theorem exposedFace_add (K L : Body m) (u : Space m) :
    exposedFace (K+L) u = exposedFace K u + exposedFace L u := by
  ext x
  constructor
  · rintro ⟨⟨a,ha,b,hb,rfl⟩, he⟩
    rw [inner_add_right, h_add] at he
    have hak : ⟪u,a⟫ ≤ h K u := le_support K (innerSL ℝ u) ha
    have hbl : ⟪u,b⟫ ≤ h L u := le_support L (innerSL ℝ u) hb
    exact ⟨a,⟨ha,by linarith⟩,b,⟨hb,by linarith⟩,rfl⟩
  · rintro ⟨a,⟨ha,he⟩,b,⟨hb,hf⟩,rfl⟩
    exact ⟨⟨a,ha,b,hb,rfl⟩, by rw [inner_add_right, he, hf, h_add]⟩
private theorem add_mem_exposedFace_iff {K L : Body m} {x y : Space m}
    (hx : x ∈ K) (hy : y ∈ L) (u : Space m) :
    x+y ∈ exposedFace (K+L) u ↔ x ∈ exposedFace K u ∧ y ∈ exposedFace L u := by
  constructor
  · intro hxy
    have he := hxy.2
    rw [inner_add_right, h_add] at he
    have hk : ⟪u,x⟫ ≤ h K u := le_support K (innerSL ℝ u) hx
    have hl : ⟪u,y⟫ ≤ h L u := le_support L (innerSL ℝ u) hy
    exact ⟨⟨hx,by linarith⟩,⟨hy,by linarith⟩⟩
  · rintro ⟨hku,hlu⟩
    rw [exposedFace_add]
    exact Set.add_mem_add hku hlu
theorem faceNormalCone_add (K L : Body m) (u : Space m) :
    faceNormalCone (K+L) u = faceNormalCone K u ∩ faceNormalCone L u := by
  ext v
  change (exposedFace (K+L) u ⊆ exposedFace (K+L) v) ↔
    (exposedFace K u ⊆ exposedFace K v) ∧ (exposedFace L u ⊆ exposedFace L v)
  constructor
  · intro hsum
    obtain ⟨a,ha⟩ := exposedFace_nonempty K u
    obtain ⟨b,hb⟩ := exposedFace_nonempty L u
    constructor
    · intro x hx
      exact ((add_mem_exposedFace_iff hx.1 hb.1 v).mp
        (hsum ((add_mem_exposedFace_iff hx.1 hb.1 u).mpr ⟨hx,hb⟩))).1
    · intro y hy
      exact ((add_mem_exposedFace_iff ha.1 hy.1 v).mp
        (hsum ((add_mem_exposedFace_iff ha.1 hy.1 u).mpr ⟨ha,hy⟩))).2
  · rintro ⟨hK,hL⟩
    rw [exposedFace_add, exposedFace_add]
    exact Set.add_subset_add hK hL
theorem exposedFace_smul_body (K : Body m) (u : Space m) {c : ℝ} (hc : 0 < c) :
    exposedFace (c • K) u = c • exposedFace K u := by
  ext x
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,he⟩
    rw [h_smul hc.le, real_inner_smul_right, mul_right_inj' hc.ne'] at he
    exact ⟨y,⟨hy,he⟩,rfl⟩
  · rintro ⟨y,⟨hy,he⟩,rfl⟩
    exact ⟨Set.smul_mem_smul_set hy, by rw [h_smul hc.le, real_inner_smul_right, he]⟩
theorem projectedFace_add (K L : Body (m+1)) (u : Sphere (m+1)) :
    projectedFace (K+L) u = projectedFace K u + projectedFace L u := by
  apply SetLike.coe_injective
  change localTangentcoordinates u '' exposedFace (K+L) u.val =
    localTangentcoordinates u '' exposedFace K u.val + localTangentcoordinates u '' exposedFace L u.val
  rw [exposedFace_add, Set.image_add]
theorem projectedFace_smul (K : Body (m+1)) (u : Sphere (m+1)) {c : ℝ} (hc : 0 < c) :
    projectedFace (c • K) u = c • projectedFace K u := by
  apply SetLike.coe_injective
  change localTangentcoordinates u '' exposedFace (c • K) u.val = c • (localTangentcoordinates u '' exposedFace K u.val)
  rw [exposedFace_smul_body K u.val hc]
  ext x
  constructor
  · rintro ⟨_, ⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_, ⟨y,hy,rfl⟩, (map_smul _ _ _).symm⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨c • y, smul_mem_smul_set hy, map_smul _ _ _⟩
private theorem exposedFace_add_eq_iff (K L : Body m) (u v : Space m) :
    exposedFace (K+L) u = exposedFace (K+L) v ↔
      exposedFace K u = exposedFace K v ∧ exposedFace L u = exposedFace L v := by
  have inc (a b : Space m) :
      exposedFace (K+L) a ⊆ exposedFace (K+L) b ↔
        (exposedFace K a ⊆ exposedFace K b) ∧ (exposedFace L a ⊆ exposedFace L b) :=
    Set.ext_iff.mp (faceNormalCone_add K L a) b
  constructor
  · intro he
    obtain ⟨ha,hb⟩ := (inc u v).mp he.subset
    obtain ⟨ha',hb'⟩ := (inc v u).mp he.symm.subset
    exact ⟨ha.antisymm ha', hb.antisymm hb'⟩
  · rintro ⟨hK,hL⟩
    rw [exposedFace_add, exposedFace_add, hK, hL]
theorem exposedFace_pencil_eq_iff (K L : Body m) (u v : Space m) {t : ℝ} (ht : 0 < t) :
    exposedFace (K+t • L) u = exposedFace (K+t • L) v ↔
      exposedFace (K+L) u = exposedFace (K+L) v := by
  rw [exposedFace_add_eq_iff, exposedFace_add_eq_iff, exposedFace_smul_body L u ht,
    exposedFace_smul_body L v ht]
  congr! 1
  constructor
  · intro he
    have hs := congrArg (fun S : Set (Space m) ↦ t⁻¹ • S) he
    simpa only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] using hs
  · exact congrArg (fun S : Set (Space m) ↦ t • S)
theorem projectedFace_volume (K : Body (m+1)) (u : Sphere (m+1)) :
    bodyVolume (projectedFace K u) = exposedFaceArea K u := rfl
theorem exposedFaceArea_eq_zero_of_finrank_lt (K : Body (m+1)) (u : Sphere (m+1))
    (hd : Module.finrank ℝ (affineSpan ℝ (exposedFace K u.val)).direction < m) :
    exposedFaceArea K u = 0 := by
  let L := localTangentcoordinates u
  let S := affineSpan ℝ (exposedFace K u.val)
  let T := S.map L.toAffineMap
  have hne : T ≠ ⊤ := by
    intro he
    have hdim : Module.finrank ℝ T.direction ≤ Module.finrank ℝ S.direction := by
      change Module.finrank ℝ (S.map L.toAffineMap).direction ≤ _
      rw [AffineSubspace.map_direction]
      exact Submodule.finrank_map_le _ _
    rw [he, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace] at hdim
    exact (not_le_of_gt (show Module.finrank ℝ S.direction < m from hd))
      (by simpa only [Fintype.card_fin] using hdim)
  have hsub : L '' exposedFace K u.val ⊆ (T : Set (Space m)) :=
    image_mono (subset_affineSpan ℝ _)
  change (volume (L '' exposedFace K u.val)).toReal = 0
  rw [measure_mono_null hsub (Measure.addHaar_affineSubspace volume T hne), ENNReal.toReal_zero]
theorem volume_facePyramid_eq_support_mul_area (K : Body (m+1)) (u : Sphere (m+1))
    (hu : 0 < h K u.val) :
    volume.real (facePyramid (exposedFace K u.val)) =
      h K u.val * exposedFaceArea K u / (m+1 : ℝ) := by
  let H := h K u.val
  let F := exposedFace K u.val
  let A := localNormalcoordinates u
  let B := (fun x ↦ (A x).2) '' F
  have hc : IsCompact B := ((isExposed_exposedFace K u.val).isCompact K.isCompact).image
    (continuous_snd.comp A.continuous_of_finiteDimensional)
  have hxF (x) (hx : x ∈ F) : (A x).1 = H := (localNormalcoordinates_fst _ x).trans hx.2
  have he : A '' (facePyramid F) = normalPyramid H B := by
    ext q
    constructor
    · rintro ⟨_, ⟨⟨t,x⟩, ⟨ht,hx⟩, rfl⟩, rfl⟩
      change (A (t • x)).1 ∈ Icc 0 H ∧ (A (t • x)).2 ∈ ((A (t • x)).1 / H) • B
      rw [map_smul]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hxF x hx]
      exact ⟨⟨mul_nonneg ht.1 hu.le, mul_le_of_le_one_left hu.le ht.2⟩, (A x).2, ⟨x,hx,rfl⟩,
        congrArg (fun r : ℝ ↦ r • (A x).2) (mul_div_cancel_right₀ t hu.ne')⟩
    · rintro ⟨ht, _, ⟨x,hx,rfl⟩, he⟩
      have ht' : q.1/H ∈ Icc 0 1 := ⟨div_nonneg ht.1 hu.le, (div_le_one hu).mpr ht.2⟩
      refine ⟨(q.1/H) • x, ⟨(q.1/H,x),⟨ht',hx⟩,rfl⟩, ?_⟩
      rw [map_smul]
      apply Prod.ext
      · change (q.1/H) * (A x).1 = q.1
        rw [hxF x hx, div_mul_cancel₀ _ hu.ne']
      · exact he
  change (volume (facePyramid F)).toReal = H * volume.real B / _
  rw [← localNormalcoordinates_volume u (facePyramid F), show localNormalcoordinates u '' facePyramid F =
    normalPyramid H B from he]
  exact volume_normalPyramid hu hc
theorem h_smul_normal (K : Body m) (u : Space m) {c : ℝ} (hc : 0 ≤ c) :
    h K (c • u) = c * h K u := by
  apply le_antisymm
  · apply (support_le K (innerSL ℝ (c • u))).mpr
    intro y hy
    change ⟪c • u,y⟫ ≤ c * h K u
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (le_support K (innerSL ℝ u) hy) hc
  · obtain ⟨x, hx, hmax⟩ := support_attained K (innerSL ℝ u)
    have hs := le_support K (innerSL ℝ (c • u)) hx
    change ⟪c • u,x⟫ ≤ h K (c • u) at hs
    change ⟪u,x⟫ = h K u at hmax
    rwa [real_inner_smul_left, hmax] at hs
theorem exists_unitNormal_of_mem_polytopeFaces {K : Body m} {hK : IsPolytope K}
    {F : Set (Space m)} (hF : F ∈ polytopeFaces K hK) :
    ∃ u : Sphere m, F = exposedFace K u.val := by
  obtain ⟨u,hu,rfl⟩ := mem_polytopeFaces.mp hF
  have hnu := norm_pos_iff.mpr hu
  let c := ‖u‖⁻¹
  have hc : 0 < c := inv_pos.mpr hnu
  have hh : ‖c • u‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg hc.le, inv_mul_cancel₀ hnu.ne']
  refine ⟨⟨c • u, mem_sphere_zero_iff_norm.mpr hh⟩, ?_⟩
  ext x
  change (x ∈ K ∧ ⟪u,x⟫ = h K u) ↔ (x ∈ K ∧ ⟪c • u,x⟫ = h K (c • u))
  rw [h_smul_normal K u hc.le, real_inner_smul_left, mul_right_inj' hc.ne']
theorem polytope_eq_iInter_face_halfspaces {K : Body (m+1)} (hK : IsPolytope K)
    (h₀ : (0 : Space (m+1)) ∈ interior (K : Set (Space (m+1))))
    (u : (F : polytopeFaces K hK) → Sphere (m+1))
    (hu : ∀ F, F.val = exposedFace K (u F).val) :
    (K : Set (Space (m+1))) = ⋂ F, {x | ⟪(u F).val,x⟫ ≤ h K (u F).val} := by
  ext x
  rw [mem_iInter]
  constructor
  · exact fun hx F ↦ le_support K (innerSL ℝ (u F).val) hx
  intro htests
  by_contra hx
  let t := gauge (K : Set (Space (m+1))) x
  have hn := mem_interior_iff_mem_nhds.mp h₀
  have ht : 1 < t := by
    apply lt_of_not_ge
    intro hle
    apply hx
    exact K.isCompact.isClosed.closure_subset_iff.mpr Subset.rfl
      ((gauge_le_one_iff_mem_closure K.convex hn).mp hle)
  have ht₀ := zero_lt_one.trans ht
  let y := t⁻¹ • x
  have hfront : y ∈ frontier (K : Set (Space (m+1))) := by
    apply (gauge_eq_one_iff_mem_frontier K.convex hn).mp
    rw [show y = t⁻¹ • x from rfl, gauge_smul_of_nonneg (inv_nonneg.mpr ht₀.le), smul_eq_mul]
    exact inv_mul_cancel₀ ht₀.ne'
  obtain ⟨v,hv,hy⟩ := exists_normal_of_mem_frontier ⟨0,h₀⟩ hfront
  let F : polytopeFaces K hK := ⟨exposedFace K v, mem_polytopeFaces.mpr ⟨v,hv,rfl⟩⟩
  have hyF : y ∈ exposedFace K (u F).val := by
    rw [← hu F]
    exact hy
  have hp : 0 < h K (u F).val := by
    apply support_pos_of_zero_mem_interior h₀
    exact fun h ↦ zero_ne_one (by simpa only [h, norm_zero] using mem_sphere_zero_iff_norm.mp (u F).property)
  have htest : ⟪(u F).val,x⟫ ≤ h K (u F).val := htests F
  have hxy : t • y = x := by simp [y, smul_smul, ht₀.ne']
  rw [← hxy, real_inner_smul_right, hyF.2] at htest
  nlinarith [mul_pos (sub_pos.mpr ht) hp]
theorem facet_pyramid_formula {K : Body (m+1)} (hK : IsPolytope K)
    (h₀ : (0 : Space (m+1)) ∈ interior (K : Set (Space (m+1)))) :
    ∃ u : (F : polytopeFaces K hK) → Sphere (m+1),
      (∀ F, F.val = exposedFace K (u F).val) ∧
      (m+1 : ℝ) * bodyVolume K = ∑ F, h K (u F).val * exposedFaceArea K (u F) := by
  classical
  choose u hu using fun F : polytopeFaces K hK ↦ exists_unitNormal_of_mem_polytopeFaces F.property
  refine ⟨u,hu,?_⟩
  rw [bodyVolume_eq_sum_facePyramids hK h₀, ← Finset.sum_coe_sort, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F _
  have hn : (u F).val ≠ 0 := by
    intro he
    have hh := mem_sphere_zero_iff_norm.mp (u F).property
    rw [he, norm_zero] at hh
    exact zero_ne_one hh
  rw [hu F, volume_facePyramid_eq_support_mul_area K (u F) (support_pos_of_zero_mem_interior h₀ hn)]
  field_simp
theorem exists_facet_measure_diagonal {K : Body (m+1)} (hK : IsPolytope K)
    (h₀ : (0 : Space (m+1)) ∈ interior (K : Set (Space (m+1)))) :
    ∃ (μ : FiniteMeasure (Sphere (m+1))) (u : (F : polytopeFaces K hK) → Sphere (m+1)),
      (∀ F, F.val = exposedFace K (u F).val) ∧
      (∀ P : Body (m+1), ∫ v, sphereSupport P v ∂μ =
        ∑ F, h P (u F).val * bodyVolume (projectedFace K (u F))) ∧
      ∫ v, sphereSupport K v ∂μ = (m+1 : ℝ) * mixedVolume (fun _ ↦ K) := by
  classical
  obtain ⟨u,hu,hvol⟩ := facet_pyramid_formula hK h₀
  let w (F : polytopeFaces K hK) : NNReal :=
    ⟨exposedFaceArea K (u F), ENNReal.toReal_nonneg⟩
  let atom (F : polytopeFaces K hK) : FiniteMeasure (Sphere (m+1)) :=
    w F • ⟨Measure.dirac (u F), inferInstance⟩
  let μ := ∑ F, atom F
  have hint (P : Body (m+1)) (F : polytopeFaces K hK) :
      Integrable (sphereSupport P) (atom F : Measure (Sphere (m+1))) := by
    change Integrable _ ((w F) • Measure.dirac (u F))
    exact (integrable_dirac (by simp)).smul_measure_nnreal
  have hsum (P : Body (m+1)) : ∫ v, sphereSupport P v ∂μ =
      ∑ F, h P (u F).val * bodyVolume (projectedFace K (u F)) := by
    rw [show (μ : Measure (Sphere (m+1))) =
        ∑ F : polytopeFaces K hK, (atom F : Measure (Sphere (m+1))) from
        FiniteMeasure.toMeasure_sum (s := Finset.univ) (ν := atom),
      integral_finsetSum_measure (fun i _ ↦ hint P i)]
    apply Finset.sum_congr rfl
    intro F _
    change (∫ v, sphereSupport P v ∂((w F) • Measure.dirac (u F))) = _
    rw [integral_smul_nnreal_measure, integral_dirac, projectedFace_volume, mul_comm]
    rfl
  exact ⟨μ,u,hu,hsum, by
    rw [hsum K, mixedVolume_self, hvol]
    simp only [projectedFace_volume]⟩
theorem facet_pencil_formula {K L : Body (m+1)} (hK : IsPolytope K) (hL : IsPolytope L)
    (h₀ : (0 : Space (m+1)) ∈ interior (K : Set (Space (m+1)))) (hL₀ : 0 ∈ L) :
    ∃ u : (F : polytopeFaces (K+L) (hK.add hL)) → Sphere (m+1),
      (∀ F, F.val = exposedFace (K+L) (u F).val) ∧
      ∀ t : ℝ, 0 < t →
        ((K+t • L : Body (m+1)) : Set (Space (m+1))) =
          (⋂ F, {x | ⟪(u F).val,x⟫ ≤ h K (u F).val + t * h L (u F).val}) ∧
        (m+1 : ℝ) * bodyVolume (K+t • L) =
          ∑ F, (h K (u F).val + t * h L (u F).val) *
            bodyVolume (projectedFace K (u F) + t • projectedFace L (u F)) := by
  classical
  let faces := polytopeFaces (K+L) (hK.add hL)
  choose u hu using fun F : faces ↦ exists_unitNormal_of_mem_polytopeFaces F.property
  refine ⟨u, hu, ?_⟩
  intro t ht
  let Q := K+t • L
  have hQ : IsPolytope Q := hK.add (hL.smul t)
  have h₀Q : (0 : Space (m+1)) ∈ interior (Q : Set (Space (m+1))) := by
    apply interior_mono (t := (Q : Set (Space (m+1)))) (s := (K : Set (Space (m+1)))) _ h₀
    intro x hx
    exact ⟨x,hx,t • (0 : Space (m+1)),smul_mem_smul_set hL₀,by simp⟩
  have hnu (F : faces) : (u F).val ≠ 0 := by
    intro he
    have hh := mem_sphere_zero_iff_norm.mp (u F).property
    simp only [he,norm_zero,zero_ne_one] at hh
  let f (F : faces) : polytopeFaces Q hQ :=
    ⟨exposedFace Q (u F).val, mem_polytopeFaces.mpr ⟨_,hnu F,rfl⟩⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro F G he
      apply Subtype.ext
      rw [hu F, hu G]
      exact (exposedFace_pencil_eq_iff K L _ _ ht).mp (congrArg Subtype.val he)
    · intro G
      obtain ⟨v,hv,hG⟩ := mem_polytopeFaces.mp G.property
      let F : faces := ⟨exposedFace (K+L) v, mem_polytopeFaces.mpr ⟨v,hv,rfl⟩⟩
      refine ⟨F, Subtype.ext ?_⟩
      rw [hG]
      exact (exposedFace_pencil_eq_iff K L _ _ ht).mpr (hu F).symm
  let e := Equiv.ofBijective f hbij
  constructor
  · let v (G : polytopeFaces Q hQ) := u (e.symm G)
    have hv (G : polytopeFaces Q hQ) : G.val = exposedFace Q (v G).val := by
      exact congrArg Subtype.val (e.apply_symm_apply G).symm
    rw [polytope_eq_iInter_face_halfspaces hQ h₀Q v hv]
    ext x
    simp only [mem_iInter, mem_setOf_eq]
    constructor
    · intro h F
      simpa only [v, Equiv.symm_apply_apply, Q, h_add, h_smul ht.le] using h (e F)
    · intro h G
      simpa only [v,Q,h_add,h_smul ht.le] using h (e.symm G)
  rw [bodyVolume_eq_sum_facePyramids hQ h₀Q, ← Finset.sum_coe_sort,
    ← e.sum_comp (fun F ↦ volume.real (facePyramid F.val)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F _
  change (m+1 : ℝ) * volume.real (facePyramid (exposedFace Q (u F).val)) = _
  rw [volume_facePyramid_eq_support_mul_area Q (u F) (support_pos_of_zero_mem_interior h₀Q (hnu F)),
    ← projectedFace_volume, show Q = K+t • L from rfl, h_add, h_smul ht.le, projectedFace_add,
    projectedFace_smul L _ ht]
  field_simp
def sweptFace (K L : Body (m+1)) (u : Sphere (m+1)) (s t : ℝ) : Set (Space (m+1)) :=
  {x | ∃ r ∈ Icc s t, x ∈ exposedFace (K+r • L) u.val}
theorem isCompact_sweptFace (K L : Body (m+1)) (u : Sphere (m+1)) {s t : ℝ} (hs : 0 < s) :
    IsCompact (sweptFace K L u s t) := by
  let p := fun q : ℝ × Space (m+1) × Space (m+1) ↦ q.2.1 + q.1 • q.2.2
  have he : sweptFace K L u s t =
      p '' (Icc s t ×ˢ (exposedFace K u.val ×ˢ exposedFace L u.val)) := by
    ext x
    constructor
    · rintro ⟨r,hr,hx⟩
      rw [exposedFace_add, exposedFace_smul_body L _ (hs.trans_le hr.1)] at hx
      obtain ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩ := hx
      exact ⟨(r,a,b),⟨hr,ha,hb⟩,rfl⟩
    · rintro ⟨⟨r,a,b⟩,⟨hr,ha,hb⟩,rfl⟩
      refine ⟨r,hr,?_⟩
      rw [exposedFace_add, exposedFace_smul_body L _ (hs.trans_le hr.1)]
      exact Set.add_mem_add ha (Set.smul_mem_smul_set hb)
  rw [he]
  exact (isCompact_Icc.prod (((isExposed_exposedFace K u.val).isCompact K.isCompact).prod
    ((isExposed_exposedFace L u.val).isCompact L.isCompact))).image (by dsimp [p]; fun_prop)
private theorem real_volume_prod_sections {T : Set (ℝ × Space m)} (hc : IsCompact T) :
    volume.real T = ∫ y : ℝ, volume.real ((fun x : Space m ↦ (y,x)) ⁻¹' T) := by
  have hi : Integrable (T.indicator (1 : ℝ × Space m → ℝ)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, integrable_indicator_iff hc.measurableSet]
    exact integrableOn_const hc.measure_lt_top.ne
  rw [← integral_indicator_one hc.measurableSet, Measure.volume_eq_prod, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with y
  exact integral_indicator_one (hc.measurableSet.preimage (by fun_prop : Measurable (fun x : Space m ↦ (y,x))))
theorem volume_sweptFace (K L : Body (m+1)) (u : Sphere (m+1)) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (hg : 0 < h L u.val) :
    volume.real (sweptFace K L u s t) =
      h L u.val * ∫ r in s..t, bodyVolume (projectedFace (K+r • L) u) := by
  classical
  let H := h K u.val
  let g := h L u.val
  let A := localNormalcoordinates u
  let T := A '' sweptFace K L u s t
  let κ := fun y : ℝ ↦ (y-H)/g
  let J := Icc (H+s*g) (H+t*g)
  let f := fun r : ℝ ↦ bodyVolume (projectedFace (K+r • L) u)
  have hg' : 0 < g := hg
  have hcard (r : ℝ) : κ (H+r*g) = r := by simp [κ, hg'.ne']
  have coord (r : ℝ) (hr : 0 < r) (x : Space (m+1)) (hx : x ∈ exposedFace (K+r • L) u.val) :
      (A x).1 = H + r*g := by
    rw [show (A x).1 = ⟪u.val,x⟫ from localNormalcoordinates_fst _ _, hx.2, h_add, h_smul hr.le]
  have belongs (r : ℝ) (hr : r ∈ Icc s t) : H+r*g ∈ J :=
    ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_right hr.1 hg'.le),
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hr.2 hg'.le)⟩
  have slices (y : ℝ) : volume.real ((fun x : Space m ↦ (y,x)) ⁻¹' T) = J.indicator (f ∘ κ) y := by
    by_cases hy : y ∈ J
    · rw [indicator_of_mem hy]
      have hr : κ y ∈ Icc s t := ⟨(le_div_iff₀ hg').mpr (by linarith [hy.1]),
        (div_le_iff₀ hg').mpr (by linarith [hy.2])⟩
      change volume.real _ = volume.real ((fun x ↦ (A x).2) '' exposedFace (K+κ y • L) u.val)
      congr 1
      ext x
      constructor
      · rintro ⟨q,⟨r,hr',hq⟩,hqx⟩
        have hyr : H+r*g = y := (coord r (hs.trans_le hr'.1) q hq).symm.trans (congrArg Prod.fst hqx)
        have he : κ y = r := hyr ▸ hcard r
        exact ⟨q, he.symm ▸ hq, congrArg Prod.snd hqx⟩
      · rintro ⟨q,hq,he⟩
        refine ⟨q,⟨κ y,hr,hq⟩,Prod.ext ?_ he⟩
        rw [coord _ (hs.trans_le hr.1) q hq]
        dsimp [κ]
        field_simp [hg'.ne']
        ring
    · rw [indicator_of_notMem hy]
      have hempty : ((fun x : Space m ↦ (y,x)) ⁻¹' T) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x ⟨q,⟨r,hr,hq⟩,hqx⟩
        have he : H+r*g = y := (coord r (hs.trans_le hr.1) q hq).symm.trans (congrArg Prod.fst hqx)
        exact hy (he ▸ belongs r hr)
      simp [hempty]
  change (volume (sweptFace K L u s t)).toReal = _
  rw [← localNormalcoordinates_volume u (sweptFace K L u s t)]
  change volume.real T = _
  rw [real_volume_prod_sections ((isCompact_sweptFace K L u hs).image A.continuous_of_finiteDimensional)]
  change (∫ y : ℝ, volume.real ((fun x : Space m ↦ (y,x)) ⁻¹' T)) = _
  rw [show (∫ y : ℝ, volume.real ((fun x : Space m ↦ (y,x)) ⁻¹' T)) =
    ∫ y, J.indicator (f ∘ κ) y from integral_congr_ae (.of_forall slices)]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (add_le_add (le_refl H) (mul_le_mul_of_nonneg_right hst hg'.le))]
  change (∫ y in (H+s*g)..(H+t*g), f ((y-H)/g)) = g * ∫ r in s..t, f r
  rw [intervalIntegral.integral_comp_sub_right (fun y ↦ f (y/g)) H,
    intervalIntegral.integral_comp_div f hg'.ne']
  simp [hg'.ne', smul_eq_mul]
private def arrival (K L : Body (m+1)) (u : Sphere (m+1)) (x : Space (m+1)) :=
  normalForm L u.val x - h K u.val / h L u.val
private theorem arrival_le_iff {K L : Body (m+1)} {u : Sphere (m+1)} (hg : 0 < h L u.val)
    (x : Space (m+1)) (r : ℝ) :
    arrival K L u x ≤ r ↔ ⟪u.val,x⟫ ≤ h K u.val + r * h L u.val := by
  change (h L u.val)⁻¹ * ⟪u.val,x⟫ - h K u.val / h L u.val ≤ r ↔ _
  rw [inv_mul_eq_div, ← sub_div, div_le_iff₀ hg]
  constructor <;> intro hh <;> linarith
private theorem arrival_eq_iff {K L : Body (m+1)} {u : Sphere (m+1)} (hg : 0 < h L u.val)
    (x : Space (m+1)) (r : ℝ) :
    arrival K L u x = r ↔ ⟪u.val,x⟫ = h K u.val + r * h L u.val := by
  change (h L u.val)⁻¹ * ⟪u.val,x⟫ - h K u.val / h L u.val = r ↔ _
  rw [inv_mul_eq_div, ← sub_div, div_eq_iff hg.ne']
  constructor <;> intro hh <;> linarith
private theorem arrival_le_of_mem {K L : Body (m+1)} {u : Sphere (m+1)} (hg : 0 < h L u.val)
    {x : Space (m+1)} {r : ℝ} (hr : 0 ≤ r) (hx : x ∈ K+r • L) : arrival K L u x ≤ r := by
  apply (arrival_le_iff hg x r).mpr
  simpa only [h_add, h_smul hr] using
    (show ⟪u.val,x⟫ ≤ h (K+r • L) u.val from le_support _ (innerSL ℝ u.val) hx)
private theorem arrival_eq_of_mem_face {K L : Body (m+1)} {u : Sphere (m+1)} (hg : 0 < h L u.val)
    {x : Space (m+1)} {r : ℝ} (hr : 0 ≤ r) (hx : x ∈ exposedFace (K+r • L) u.val) :
    arrival K L u x = r := (arrival_eq_iff hg x r).mpr (by simpa only [h_add, h_smul hr] using hx.2)
private theorem volume_level_linear (f : Space m →ₗ[ℝ] ℝ) (a : ℝ) (hex : ∃ y, f y ≠ a) :
    volume {x | f x = a} = 0 := by
  let T : AffineSubspace ℝ (Space m) :=
    { carrier := {x | f x = a}
      smul_vsub_vadd_mem' := by
        intro c x y z hx hy hz
        change f (c • (x-y) + z) = a
        change f x = a at hx
        change f y = a at hy
        change f z = a at hz
        simp [hx,hy,hz] }
  apply Measure.addHaar_affineSubspace volume T
  intro htop
  obtain ⟨y,hy⟩ := hex
  apply hy
  change y ∈ T
  rw [htop]
  exact Set.mem_univ y
theorem aeDisjoint_sweptFaces (K L : Body (m+1)) {u v : Sphere (m+1)}
    {s t : ℝ} (hs : 0 < s) (hu : 0 < h L u.val) (hv : 0 < h L v.val)
    (hne : exposedFace (K+L) u.val ≠ exposedFace (K+L) v.val) :
    AEDisjoint volume (sweptFace K L u s t) (sweptFace K L v s t) := by
  let f := normalForm L u.val - normalForm L v.val
  let c := h K u.val / h L u.val - h K v.val / h L v.val
  have hlevel (x : Space (m+1)) : f x = c ↔ arrival K L u x = arrival K L v x := by
    simp only [f,c,arrival,LinearMap.sub_apply]
    constructor <;> intro he <;> linarith
  have hp : ∃ x, f x ≠ c := by
    by_contra! hall
    apply hne
    ext x
    change (_ ∧ _ = _) ↔ (_ ∧ _ = _)
    simp only [h_add]
    have eu := arrival_eq_iff (K := K) hu x 1
    have ev := arrival_eq_iff (K := K) hv x 1
    simp only [one_mul] at eu ev
    rw [← eu, ← ev, (hlevel x).mp (hall x)]
  apply measure_mono_null (t := {x | f x = c}) _ (volume_level_linear f c hp)
  rintro x ⟨⟨r,hr,hrx⟩,⟨q,hq,hqx⟩⟩
  apply (hlevel x).mpr
  have eu := arrival_eq_of_mem_face hu (hs.trans_le hr.1).le hrx
  have ev := arrival_eq_of_mem_face hv (hs.trans_le hq.1).le hqx
  exact le_antisymm ((arrival_le_of_mem hu (hs.trans_le hq.1).le hqx.1).trans_eq ev.symm)
    ((arrival_le_of_mem hv (hs.trans_le hr.1).le hrx.1).trans_eq eu.symm)
theorem facet_pencil_volume_increment {K L : Body (m+1)} (hK : IsPolytope K) (hL : IsPolytope L)
    (hK₀ : (0 : Space (m+1)) ∈ interior (K : Set (Space (m+1))))
    (hL₀ : (0 : Space (m+1)) ∈ interior (L : Set (Space (m+1)))) :
    ∃ u : (F : polytopeFaces (K+L) (hK.add hL)) → Sphere (m+1),
      (∀ F, F.val = exposedFace (K+L) (u F).val) ∧
      ∀ s t : ℝ, 0 < s → s ≤ t →
        bodyVolume (K+t • L) - bodyVolume (K+s • L) =
          ∑ F, h L (u F).val * ∫ r in s..t, bodyVolume (projectedFace (K+r • L) (u F)) := by
  classical
  let faces := polytopeFaces (K+L) (hK.add hL)
  obtain ⟨u,hu,hpencil⟩ := facet_pencil_formula hK hL hK₀ (interior_subset hL₀)
  refine ⟨u,hu,?_⟩
  intro s t hs hst
  let Q (r : ℝ) := K+r • L
  let A (i : faces) := sweptFace K L (u i) s t
  have hi (i : faces) : (u i).val ≠ 0 := by
    intro he
    have hn := mem_sphere_zero_iff_norm.mp (u i).property
    simp only [he, norm_zero, zero_ne_one] at hn
  have hg (i : faces) : 0 < h L (u i).val := support_pos_of_zero_mem_interior hL₀ (hi i)
  have hp (r : ℝ) (hr : 0 < r) (x : Space (m+1)) :
      x ∈ Q r ↔ ∀ i : faces, arrival K L (u i) x ≤ r := by
    change x ∈ ((K+r • L : Body (m+1)) : Set (Space (m+1))) ↔ _
    rw [(hpencil r hr).1]
    simp only [mem_iInter, mem_setOf_eq, arrival_le_iff (hg _)]
    rfl
  have ht := hs.trans_le hst
  have hcover : (Q t : Set (Space (m+1))) = (Q s : Set (Space (m+1))) ∪ ⋃ i, A i := by
    ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · intro hxt
      by_cases hxs : x ∈ Q s
      · exact Or.inl hxs
      · right
        have hn : ¬ ∀ i, arrival K L (u i) x ≤ s := fun hall ↦ hxs ((hp s hs x).mpr hall)
        push Not at hn
        obtain ⟨j,hj⟩ := hn
        letI : Nonempty faces := ⟨j⟩
        obtain ⟨i,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset faces)
          (fun i ↦ arrival K L (u i) x) Finset.univ_nonempty
        let r := arrival K L (u i) x
        have hsr : s < r := hj.trans_le (hmax j (Finset.mem_univ _))
        have hrx : x ∈ Q r := (hp r (hs.trans hsr) x).mpr (fun j ↦ hmax j (Finset.mem_univ _))
        refine ⟨i,r,⟨hsr.le,(hp t ht x).mp hxt i⟩,hrx,?_⟩
        rw [h_add, h_smul (hs.trans hsr).le]
        exact (arrival_eq_iff (hg i) x r).mp rfl
    · rintro (hx | ⟨i,r,hr,hx⟩)
      · exact (hp t ht x).mpr fun i ↦ ((hp s hs x).mp hx i).trans hst
      · exact (hp t ht x).mpr fun j ↦ (arrival_le_of_mem (hg j) (hs.trans_le hr.1).le hx.1).trans hr.2
  have hc (i : faces) : IsCompact (A i) := isCompact_sweptFace _ _ _ hs
  have hd (i j : faces) (hn : i ≠ j) : AEDisjoint volume (A i) (A j) := by
    apply aeDisjoint_sweptFaces _ _ hs (hg i) (hg j)
    exact fun he ↦ hn (Subtype.ext ((hu i).trans (he.trans (hu j).symm)))
  have hsum : volume.real (⋃ i, A i) = ∑ i, volume.real (A i) := by
    simpa using (measureReal_biUnion_finset₀ (μ := volume) (s := Finset.univ) (f := A)
      (fun i _ j _ hij ↦ hd i j hij) (fun i _ ↦ (hc i).measurableSet.nullMeasurableSet)
      (fun i _ ↦ (hc i).measure_lt_top.ne))
  have hdis : AEDisjoint volume (Q s : Set (Space (m+1))) (⋃ i, A i) := by
    rw [AEDisjoint, inter_iUnion, measure_iUnion_null_iff]
    intro i
    let c := h K (u i).val + s * h L (u i).val
    have hcpos : 0 < c := add_pos (support_pos_of_zero_mem_interior hK₀ (hi i)) (mul_pos hs (hg i))
    apply measure_mono_null (t := {x | (innerSL ℝ (u i).val) x = c}) _
      (volume_level_linear _ _ ⟨0, by simpa using hcpos.ne⟩)
    rintro x ⟨hxs,r,hr,hxf⟩
    have he := arrival_eq_of_mem_face (hg i) (hs.trans_le hr.1).le hxf
    have hr' := (hp s hs x).mp hxs i
    exact (arrival_eq_iff (hg i) x s).mp (le_antisymm hr' (hr.1.trans_eq he.symm))
  have hcu : IsCompact (⋃ i, A i) := isCompact_iUnion hc
  have hvol : bodyVolume (Q t) = bodyVolume (Q s) + ∑ i, volume.real (A i) := by
    unfold bodyVolume
    rw [hcover, measureReal_union₀ hcu.measurableSet.nullMeasurableSet hdis
      (Q s).isCompact.measure_lt_top.ne hcu.measure_lt_top.ne, hsum]
  change bodyVolume (Q t) - bodyVolume (Q s) = _
  rw [hvol, add_sub_cancel_left]
  exact Finset.sum_congr rfl (fun i _ ↦ volume_sweptFace _ _ _ hs hst (hg i))
end AFEquality
end
end

section
noncomputable section
namespace AFEquality.FacetMatrix
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace Pointwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem ae_independent_active_normals {n : ℕ} (u : ι → Space n) :
    ∀ᵐ b : ι → ℝ, ∀ I : Finset ι, (∃ x : Space n, ∀ i : I, ⟪u i,x⟫ = b i) →
      Function.Surjective (fun x : Space n => fun i : I => ⟪u i,x⟫) := by
  classical
  apply ae_all_iff.2
  intro I
  let E : Space n →ₗ[ℝ] (I → ℝ) := LinearMap.pi fun i => (innerSL ℝ (u i)).toLinearMap
  let π : (ι → ℝ) →ₗ[ℝ] (I → ℝ) := LinearMap.pi fun i => LinearMap.proj (i : ι)
  have hπ : Function.Surjective π := by
    intro y
    refine ⟨fun i => if hi : i ∈ I then y ⟨i,hi⟩ else 0, funext fun i => ?_⟩
    change (if hi : (i : ι) ∈ I then y ⟨i,hi⟩ else 0) = y i
    simp
  by_cases he : Function.Surjective E
  · exact Eventually.of_forall fun _ _ => he
  let bad := E.range.comap π
  have hbad : bad ≠ ⊤ := by
    intro h
    have hn := LinearMap.range_le_iff_comap.mpr h
    rw [LinearMap.range_eq_top.mpr hπ] at hn
    exact he (LinearMap.range_eq_top.mp (top_le_iff.mp hn))
  have hz := MeasureTheory.Measure.addHaar_submodule (MeasureTheory.volume : MeasureTheory.Measure (ι → ℝ)) bad hbad
  have hao : ∀ᵐ b : ι → ℝ, b ∉ bad := (MeasureTheory.ae_iff.mpr (by simpa using hz))
  filter_upwards [hao] with b hb
  rintro ⟨x,hx⟩
  exact (hb ⟨x,funext hx⟩).elim
theorem dense_simple_heights {n : ℕ} (u : ι → Space n) :
    Dense {b : ι → ℝ | ∀ (I : Finset ι) (x : Space n), (∀ i : I, ⟪u i,x⟫ = b i) → I.card ≤ n} := by
  apply MeasureTheory.Measure.dense_of_ae (μ := MeasureTheory.volume)
  filter_upwards [ae_independent_active_normals u] with b hb
  intro I x hx
  let E : Space n →ₗ[ℝ] (I → ℝ) := LinearMap.pi fun i => (innerSL ℝ (u i)).toLinearMap
  have hE : Function.Surjective E := hb I ⟨x,hx⟩
  simpa using LinearMap.finrank_le_finrank_of_surjective hE
def supportRegion {n : ℕ} (u : ι → Space n) (b : ι → ℝ) : Set (Space n) :=
  {x | ∀ i, ⟪u i,x⟫ ≤ b i}
omit [DecidableEq ι] in
private theorem feasible_perturbation {n : ℕ} (u : ι → Space n) (b : ι → ℝ)
    {x v : Space n} (hx : x ∈ supportRegion u b)
    (hv : ∀ i, ⟪u i,x⟫ = b i → ⟪u i,v⟫ = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, x+t • v ∈ supportRegion u b := by
  apply eventually_all.2
  intro i
  by_cases he : ⟪u i,x⟫ = b i
  · apply Eventually.of_forall
    intro t
    simp [inner_add_right, real_inner_smul_right, hv i he, he]
  · have H : ⟪u i,x⟫ < b i := lt_of_le_of_ne (hx i) he
    have hg : Continuous (fun t : ℝ => ⟪u i,x+t • v⟫) := by fun_prop
    apply Eventually.mono ((isOpen_Iio.preimage hg).mem_nhds (show (0 : ℝ) ∈ _ by simpa using H))
    intro t ht
    exact le_of_lt ht
theorem active_normals_separate_extreme {n : ℕ} (u : ι → Space n) (b : ι → ℝ)
    {x y : Space n} (hx : x ∈ (supportRegion u b).extremePoints ℝ)
    (hy : ∀ i, ⟪u i,x⟫ = b i → ⟪u i,y⟫ = b i) : x = y := by
  have hnull (i) (hi : ⟪u i,x⟫ = b i) : ⟪u i,x-y⟫ = 0 := by rw [inner_sub_right, hi, hy i hi, sub_self]
  have hpos := feasible_perturbation u b hx.1 hnull
  have hneg := feasible_perturbation (v := -(x-y)) u b hx.1 (fun i hi => by rw [inner_neg_right, hnull i hi, neg_zero])
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ x+t • (x-y) ∈ supportRegion u b ∧ x+t • (-(x-y)) ∈ supportRegion u b :=
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and ((hpos.and hneg).filter_mono nhdsWithin_le_nhds)
  obtain ⟨t,ht,hp,hm⟩ := he.exists
  have H := hx.2 hp (by simpa [smul_neg,sub_eq_add_neg] using hm) (mem_openSegment_add_sub x (t • (x-y)))
  have hz : t • (x-y) = 0 := by simpa using H
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left ht.ne')
theorem finite_extremePoints_supportRegion {n : ℕ} (u : ι → Space n) (b : ι → ℝ) :
    ((supportRegion u b).extremePoints ℝ).Finite := by
  classical
  let active := fun x : Space n => Finset.univ.filter (fun i => ⟪u i,x⟫ = b i)
  apply Set.Finite.of_injOn (f := active) (t := Set.univ) (fun _ _ => Set.mem_univ _) _ (Set.finite_univ)
  intro x hx y hy he
  apply active_normals_separate_extreme u b hx
  intro i hi
  have hi' : i ∈ active x := Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩
  rw [he] at hi'
  exact (Finset.mem_filter.mp hi').2
theorem isPolytope_of_supportRegion {n : ℕ} (K : Body n) (u : ι → Space n) (b : ι → ℝ)
    (he : (K : Set (Space n)) = supportRegion u b) : IsPolytope K := by
  have hf : ((K : Set (Space n)).extremePoints ℝ).Finite := he ▸ finite_extremePoints_supportRegion u b
  refine ⟨_,hf,?_⟩
  exact (closure_convexHull_extremePoints K.isCompact K.convex).symm.trans (hf.isCompact_convexHull ℝ).isClosed.closure_eq
omit [Fintype ι] [DecidableEq ι] in
theorem supportRegion_isClosed {n : ℕ} (u : ι → Space n) (b : ι → ℝ) : IsClosed (supportRegion u b) := by
  rw [show supportRegion u b = ⋂ i, {x | ⟪u i,x⟫ ≤ b i} by ext; simp [supportRegion]]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
omit [Fintype ι] [DecidableEq ι] in
private theorem isClosed_active_heights {n : ℕ} (u : ι → Space n) (I : Finset ι)
    (X : Set (Space n)) (hX : IsCompact X) :
    IsClosed {b : ι → ℝ | ∃ x ∈ X, x ∈ supportRegion u b ∧ ∀ i : I, ⟪u i,x⟫ = b i} := by
  letI : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let T : Set ((ι → ℝ) × X) :=
    (⋂ i, {p | ⟪u i,p.2.val⟫ ≤ p.1 i}) ∩ (⋂ i : I, {p | ⟪u i,p.2.val⟫ = p.1 i})
  have hT : IsClosed T := (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)).inter
    (isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop))
  have hp := isClosedMap_fst_of_compactSpace T hT
  convert hp using 1
  ext b
  simp only [Set.mem_setOf_eq, Set.mem_image, Prod.exists, Subtype.exists, exists_prop, Set.mem_inter_iff,
    Set.mem_iInter, T, supportRegion]
  constructor
  · rintro ⟨x,hx,hp,ha⟩; exact ⟨b,x,hx,⟨hp,ha⟩,rfl⟩
  · rintro ⟨_,x,hx,⟨hp,ha⟩,rfl⟩; exact ⟨x,hx,hp,ha⟩
theorem eventually_active_sets_refine {n : ℕ} (u : ι → Space n) (h : ι → ℝ)
    (hh : ∀ i, 0 < h i) (hc : IsCompact (supportRegion u h)) :
    ∀ᶠ b in 𝓝 h, ∀ (I : Finset ι), (∃ x ∈ supportRegion u b, ∀ i : I, ⟪u i,x⟫ = b i) →
      ∃ y ∈ supportRegion u h, ∀ i : I, ⟪u i,y⟫ = h i := by
  classical
  let X := (fun x : Space n => (2 : ℝ) • x) '' supportRegion u h
  have hX : IsCompact X := hc.image (by fun_prop)
  have bound : ∀ᶠ b in 𝓝 h, supportRegion u b ⊆ X := by
    have hp : ∀ᶠ b in 𝓝 h, ∀ i, b i < 2*h i := eventually_all.2 fun i =>
      (isOpen_lt (continuous_apply i) continuous_const).mem_nhds (by dsimp; linarith [hh i])
    filter_upwards [hp] with b hb
    intro x hx
    refine ⟨(2:ℝ)⁻¹ • x,?_,by simp [smul_smul]⟩
    intro i
    rw [real_inner_smul_right]
    linarith [hx i, hb i]
  apply eventually_all.2
  intro I
  by_cases he : ∃ y ∈ supportRegion u h, ∀ i : I, ⟪u i,y⟫ = h i
  · exact Eventually.of_forall fun _ _ => he
  have no : h ∈ {b : ι → ℝ | ∃ x ∈ X, x ∈ supportRegion u b ∧ ∀ i : I, ⟪u i,x⟫ = b i}ᶜ :=
    fun ⟨x,_,hx,ha⟩ => he ⟨x,hx,ha⟩
  filter_upwards [(isClosed_active_heights u I X hX).isOpen_compl.mem_nhds no, bound] with b hbad hb
  rintro ⟨x,hx,ha⟩
  exact (hbad ⟨x,hb hx,hx,ha⟩).elim
omit [DecidableEq ι] in
private theorem feasible_inward {n : ℕ} (u : ι → Space n) (b : ι → ℝ)
    {x v : Space n} (hx : x ∈ supportRegion u b)
    (hv : ∀ i, ⟪u i,x⟫ = b i → ⟪u i,v⟫ ≤ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x+t • v ∈ supportRegion u b := by
  apply eventually_all.2
  intro i
  by_cases he : ⟪u i,x⟫ = b i
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    rw [inner_add_right, real_inner_smul_right, he]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le (hv i he))
  · have H : ⟪u i,x⟫ < b i := lt_of_le_of_ne (hx i) he
    have hg : Continuous (fun t : ℝ => ⟪u i,x+t • v⟫) := by fun_prop
    have ht := (isOpen_Iio.preimage hg).mem_nhds (show (0 : ℝ) ∈ _ by simpa using H)
    filter_upwards [mem_nhdsWithin_of_mem_nhds ht] with t h
    exact le_of_lt h
theorem transfer_supporting_normal {n : ℕ} (u : ι → Space n) {b h : ι → ℝ}
    {x y : Space n} (hx : x ∈ supportRegion u b)
    (active : ∀ i, ⟪u i,x⟫ = b i → ⟪u i,y⟫ = h i) (v : Space n)
    (maximal : ∀ z ∈ supportRegion u b, ⟪v,z⟫ ≤ ⟪v,x⟫) :
    ∀ z ∈ supportRegion u h, ⟪v,z⟫ ≤ ⟪v,y⟫ := by
  intro z hz
  have hstep := feasible_inward u b hx (v := z-y) (fun i hi => by rw [inner_sub_right, active i hi]; exact sub_nonpos.mpr (hz i))
  obtain ⟨t,ht,hm⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and hstep).exists
  have H := maximal _ hm
  rw [inner_add_right, real_inner_smul_right, inner_sub_right, add_le_iff_nonpos_right] at H
  by_contra! hn
  exact (mul_pos ht (sub_pos.mpr hn)).not_ge H
theorem eventually_normal_cones_refine {n : ℕ} (u : ι → Space n) (h : ι → ℝ)
    (hh : ∀ i, 0 < h i) (hc : IsCompact (supportRegion u h)) :
    ∀ᶠ b in 𝓝 h, ∀ x ∈ supportRegion u b, ∃ y ∈ supportRegion u h, ∀ v : Space n,
      (∀ z ∈ supportRegion u b, ⟪v,z⟫ ≤ ⟪v,x⟫) → ∀ z ∈ supportRegion u h, ⟪v,z⟫ ≤ ⟪v,y⟫ := by
  classical
  filter_upwards [eventually_active_sets_refine u h hh hc] with b hb
  intro x hx
  let I := Finset.univ.filter (fun i => ⟪u i,x⟫ = b i)
  obtain ⟨y,hy,ha⟩ := hb I ⟨x,hx,fun i => (Finset.mem_filter.mp i.property).2⟩
  exact ⟨y,hy,transfer_supporting_normal u hx (fun i hi => ha ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)⟩
private theorem exposedFace_iff_maximal {n : ℕ} (K : Body n) {x : Space n} (hx : x ∈ K) (u : Space n) :
    x ∈ exposedFace K u ↔ ∀ z ∈ K, ⟪u,z⟫ ≤ ⟪u,x⟫ := by
  constructor
  · exact fun hu z hz => hu.2 ▸ le_support K (innerSL ℝ u) hz
  · intro H
    exact ⟨hx,le_antisymm (le_support K (innerSL ℝ u) hx) ((support_le K _).mpr H)⟩
private theorem eventually_tilt_normal {n : ℕ} (R : Body n) (hR : IsPolytope R) (u v x : Space n)
    (he : exposedFace R u = exposedFace R v) (hx : x ∈ exposedFace R u) :
    ∀ᶠ t : ℝ in 𝓝 0, x ∈ exposedFace R (u-t • v) := by
  classical
  obtain ⟨V,hV,hK⟩ := hR
  letI : Fintype V := hV.fintype
  have hxv : x ∈ exposedFace R v := he ▸ hx
  have hi : ∀ᶠ t : ℝ in 𝓝 0, ∀ w : V, ⟪u-t • v,w.val⟫ ≤ ⟪u-t • v,x⟫ := by
    apply eventually_all.2
    intro w
    have hw : w.val ∈ (R : Set _) := by rw [hK]; exact subset_convexHull ℝ V w.property
    have hu : ⟪u,w.val⟫ ≤ AFEquality.h R u := le_support R (innerSL ℝ u) hw
    rcases hu.eq_or_lt with hw' | hw'
    · have wv : w.val ∈ exposedFace R v := he ▸ show w.val ∈ exposedFace R u from ⟨hw,hw'⟩
      apply Eventually.of_forall
      intro t
      simp [inner_sub_left, real_inner_smul_left, hw', wv.2, hx.2, hxv.2]
    · have hf (z : Space n) : Continuous fun t : ℝ => ⟪u-t • v,z⟫ := by fun_prop
      have ht := (isOpen_lt (hf w.val) (hf x)).mem_nhds (show (0 : ℝ) ∈ _ by simp [hx.2, hw'])
      exact Eventually.mono ht fun _ h => le_of_lt h
  filter_upwards [hi] with t ht
  apply (exposedFace_iff_maximal R hx.1 _).2
  intro z hz
  have inc : V ⊆ {w | ⟪u-t • v,w⟫ ≤ ⟪u-t • v,x⟫} := fun w hw => ht ⟨w,hw⟩
  exact convexHull_min inc (convex_halfSpace_le (innerSL ℝ (u-t • v)).toLinearMap.isLinear _) (hK ▸ hz)
theorem face_equality_of_vertex_cones {n : ℕ} (R K : Body n) (hR : IsPolytope R)
    (hcones : ∀ x ∈ (R : Set (Space n)).extremePoints ℝ, ∃ y ∈ K, ∀ v : Space n, (∀ z ∈ R, ⟪v,z⟫ ≤ ⟪v,x⟫) → ∀ z ∈ K, ⟪v,z⟫ ≤ ⟪v,y⟫)
    (u v : Space n) (he : exposedFace R u = exposedFace R v) : exposedFace K u = exposedFace K v := by
  have inc (p q : Space n) (heq : exposedFace R p = exposedFace R q) : exposedFace K p ⊆ exposedFace K q := by
    have hF := isExposed_exposedFace R p
    obtain ⟨x,hvertex⟩ := (hF.isCompact R.isCompact).extremePoints_nonempty (exposedFace_nonempty R p)
    have hx := hvertex.1
    have hxq : x ∈ exposedFace R q := heq ▸ hx
    obtain ⟨y,hy,transfer⟩ := hcones x (hF.isExtreme.extremePoints_subset_extremePoints hvertex)
    have keep (w : Space n) (hw : x ∈ exposedFace R w) : y ∈ exposedFace K w :=
      (exposedFace_iff_maximal K hy w).2 (transfer w ((exposedFace_iff_maximal R hx.1 w).1 hw))
    have hyp := keep p hx
    have hyq := keep q hxq
    have ht := (eventually_tilt_normal R hR p q x heq hx).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    obtain ⟨t,ht,htx⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and ht).exists
    have hyt := (exposedFace_iff_maximal K hy _).1 (keep _ htx)
    intro z hz
    have hz' := hyt z hz.1
    simp only [inner_sub_left, real_inner_smul_left, hz.2, hyp.2, hyq.2] at hz'
    refine ⟨hz.1,le_antisymm (le_support K (innerSL ℝ q) hz.1) ?_⟩
    by_contra! H
    nlinarith only [hz',mul_pos ht (sub_pos.mpr H)]
  exact (inc u v he).antisymm (inc v u he.symm)
noncomputable def activeSet {n : ℕ} (u : ι → Space n) (b : ι → ℝ) (x : Space n) : Finset ι :=
  Finset.univ.filter (fun i => ⟪u i,x⟫ = b i)
private theorem extreme_active_injective {n : ℕ} (u : ι → Space n) (b : ι → ℝ) (x : Space n)
    (hx : x ∈ (supportRegion u b).extremePoints ℝ) :
    Function.Injective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫) := by
  intro v w h
  have he : x = x+(v-w) := active_normals_separate_extreme u b hx (fun i hi => by
    have hj : i ∈ activeSet u b x := Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩
    have h' : ⟪u i,v⟫ = ⟪u i,w⟫ := congrFun h ⟨i,hj⟩
    rw [inner_add_right, inner_sub_right, h', sub_self, add_zero, hi])
  exact sub_eq_zero.mp (show v-w=0 by simpa using he.symm)
omit [Fintype ι] [DecidableEq ι] in
theorem convex_supportRegion {n : ℕ} (u : ι → Space n) (b : ι → ℝ) : Convex ℝ (supportRegion u b) := by
  intro x hx y hy a c ha hc hac i
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc
    _ ≤ a*b i + c*b i := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hc)
    _ = b i := by rw [←add_mul,hac,one_mul]
theorem exists_simple_refinement_of_supportRegion {n : ℕ} (K : Body n) (u : ι → Space n) (h : ι → ℝ)
    (hp : ∀ i, 0 < h i) (hK : (K : Set (Space n)) = supportRegion u h)
    {U : Set (ι → ℝ)} (hU : U ∈ 𝓝 h) :
    ∃ (b : ι → ℝ) (R : Body n), b ∈ U ∧ (R : Set (Space n)) = supportRegion u b ∧
      IsPolytope R ∧ (0 : Space n) ∈ interior (R : Set _) ∧
      (∀ x ∈ (R : Set (Space n)).extremePoints ℝ,
        Function.Bijective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫)) ∧
      ∀ s t : Space n, exposedFace R s = exposedFace R t → exposedFace K s = exposedFace K t := by
  classical
  have hd := MeasureTheory.Measure.dense_of_ae (μ := volume) (ae_independent_active_normals u)
  have hnear : ∀ᶠ b : ι → ℝ in 𝓝 h, ∀ i, 0 < b i ∧ b i < 2*h i := by
    apply eventually_all.2
    intro i
    have h1 : ∀ᶠ b : ι → ℝ in 𝓝 h, 0 < b i := (isOpen_lt continuous_const (continuous_apply i)).mem_nhds (hp i)
    have h2 : ∀ᶠ b : ι → ℝ in 𝓝 h, b i < 2*h i := (isOpen_lt (continuous_apply i) continuous_const).mem_nhds (by dsimp; linarith [hp i])
    exact h1.and h2
  have hc : IsCompact (supportRegion u h) := hK ▸ K.isCompact
  have hnormal := eventually_normal_cones_refine u h hp hc
  obtain ⟨b, hgood, hb, hbU, hcone⟩ := ((mem_closure_iff_frequently.mp (hd h)).and_eventually
    (hnear.and (Eventually.and hU hnormal))).exists
  have h0 : (0 : Space n) ∈ interior (supportRegion u b) := by
    apply mem_interior_iff_mem_nhds.mpr
    apply eventually_all.2
    intro i
    have H := (isOpen_lt (show Continuous (fun x : Space n => ⟪u i,x⟫) by fun_prop) continuous_const).mem_nhds
      (show (0:Space n) ∈ _ by simpa using (hb i).1)
    exact Eventually.mono H fun _ hx => le_of_lt hx
  have hcmp : IsCompact (supportRegion u b) := by
    apply (hc.image (show Continuous (fun x : Space n => (2:ℝ) • x) by fun_prop)).of_isClosed_subset (supportRegion_isClosed u b)
    intro x hx
    refine ⟨(2:ℝ)⁻¹ • x,?_,by simp [smul_smul]⟩
    intro i
    rw [real_inner_smul_right]
    linarith [hx i,(hb i).2]
  let R : Body n := ⟨_, convex_supportRegion u b, hcmp, ⟨0,interior_subset h0⟩⟩
  have hR : IsPolytope R := isPolytope_of_supportRegion R u b rfl
  refine ⟨b,R,hbU,rfl,hR,h0,?_,face_equality_of_vertex_cones R K hR ?_⟩
  · intro x hx
    exact ⟨extreme_active_injective u b x hx, hgood _ ⟨x,fun i => (Finset.mem_filter.mp i.property).2⟩⟩
  · intro x hx
    change ∃ y ∈ (K : Set _), ∀ v : Space n, (∀ z ∈ supportRegion u b, ⟪v,z⟫ ≤ ⟪v,x⟫) → ∀ z ∈ (K : Set _), ⟪v,z⟫ ≤ ⟪v,y⟫
    rw [hK]
    exact hcone x hx.1
theorem exists_simple_refinement {n : ℕ} (K : Body (n+1)) (hK : IsPolytope K)
    (h0 : (0 : Space (n+1)) ∈ interior (K : Set _)) :
    ∃ (u : polytopeFaces K hK → Sphere (n+1)) (b : polytopeFaces K hK → ℝ) (R : Body (n+1)),
      (R : Set (Space (n+1))) = supportRegion (fun i => (u i).val) b ∧ IsPolytope R ∧
      (0 : Space (n+1)) ∈ interior (R : Set _) ∧
      (∀ x ∈ (R : Set (Space (n+1))).extremePoints ℝ,
        Function.Bijective (fun y : Space (n+1) => fun i : activeSet (fun j => (u j).val) b x => ⟪(u i).val,y⟫)) ∧
      ∀ s t : Space (n+1), exposedFace R s = exposedFace R t → exposedFace K s = exposedFace K t := by
  classical
  choose u hu using fun F : polytopeFaces K hK => exists_unitNormal_of_mem_polytopeFaces F.property
  have he := polytope_eq_iInter_face_halfspaces hK h0 u hu
  have hp (i) : 0 < AFEquality.h K (u i).val := by
    apply support_pos_of_zero_mem_interior h0
    intro hv
    have hnorm := mem_sphere_zero_iff_norm.mp (u i).property
    simp [hv] at hnorm
  have hr : (K : Set (Space (n+1))) = supportRegion (fun i => (u i).val) (fun i => AFEquality.h K (u i).val) := by
    ext; rw [he]; simp [supportRegion]
  obtain ⟨b,R,_,hm,hp,hc,hV,hF⟩ := exists_simple_refinement_of_supportRegion K _ _ hp hr (U := univ) Filter.univ_mem
  exact ⟨u,b,R,hm,hp,hc,hV,hF⟩
end AFEquality.FacetMatrix
end
end

section
noncomputable section
namespace AFEquality
open Set MeasureTheory
open scoped RealInnerProductSpace Pointwise Topology
variable {n m : ℕ}
def faceRefines (A B : Body n) : Prop :=
  ∀ u v : Space n, exposedFace A u = exposedFace A v → exposedFace B u = exposedFace B v
theorem faceRefines.refl (K : Body n) : faceRefines K K := fun _ _ h => h
theorem faceRefines.trans {K L P : Body n} (h : faceRefines K L) (g : faceRefines L P) :
    faceRefines K P := fun u v he => g u v (h u v he)
theorem faceRefines.left (K L : Body n) : faceRefines (K+L) K := by
  intro u v he
  have inc (p q : Space n) (h : exposedFace (K+L) p ⊆ exposedFace (K+L) q) :
      exposedFace K p ⊆ exposedFace K q :=
    ((Set.ext_iff.mp (faceNormalCone_add K L p) q).mp h).1
  exact (inc _ _ he.subset).antisymm (inc _ _ he.symm.subset)
theorem faceRefines.right (K L : Body n) : faceRefines (K+L) L :=
  add_comm L K ▸ faceRefines.left L K
theorem faceRefines.add {A K L : Body n} (hK : faceRefines A K) (hL : faceRefines A L) :
    faceRefines A (K+L) := by
  intro u v he
  rw [exposedFace_add,exposedFace_add,hK _ _ he,hL _ _ he]
theorem faceRefines.zero (A : Body n) : faceRefines A 0 := by
  have hz (u : Space n) : exposedFace 0 u = {0} := by
    ext x
    change (x ∈ ({0} : Set (Space n)) ∧ _ = _) ↔ x = 0
    exact ⟨fun h => h.1,fun he => ⟨he,by simp [he]⟩⟩
  exact fun _ _ _ => (hz _).trans (hz _).symm
theorem faceRefines.smul {A K : Body n} (h : faceRefines A K) {r : ℝ} (hr : 0 ≤ r) :
    faceRefines A (r • K) := by
  rcases hr.eq_or_lt with rfl | hr
  · have he : (0 : ℝ) • K = 0 := SetLike.ext' (Set.zero_smul_set K.nonempty)
    rw [he]
    exact faceRefines.zero A
  · intro u v he
    rw [exposedFace_smul_body K u hr, exposedFace_smul_body K v hr,h u v he]
theorem faceRefines.sum {ι : Type*} {A : Body n} (I : Finset ι) (C : ι → Body n)
    (hc : ∀ i ∈ I, faceRefines A (C i)) : faceRefines A (∑ i ∈ I, C i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using faceRefines.zero A
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hc _ (Finset.mem_insert_self ..)).add (ih fun i hi => hc _ (Finset.mem_insert_of_mem hi))
theorem faceRefines.summand {ι : Type*} [DecidableEq ι] (I : Finset ι) (C : ι → Body n) {i : ι}
    (hi : i ∈ I) : faceRefines (∑ j ∈ I, C j) (C i) := by
  rw [← Finset.add_sum_erase I C hi]
  exact faceRefines.left _ _
private theorem normal_nonzero (u : Sphere n) : u.val ≠ 0 :=
  fun h => by simpa [h] using mem_sphere_zero_iff_norm.mp u.property
theorem unitNormal_eq_of_face_area_ne_zero (K : Body (m+1)) {u v : Sphere (m+1)}
    (h₀ : (0 : Space (m+1)) ∈ interior (K : Set _))
    (hf : exposedFace K u.val = exposedFace K v.val) (ha : exposedFaceArea K u ≠ 0) : u = v := by
  have hu := support_pos_of_zero_mem_interior h₀ (normal_nonzero u)
  have hv := support_pos_of_zero_mem_interior h₀ (normal_nonzero v)
  let w := h K v.val • u.val - h K u.val • v.val
  by_contra hne
  have hw : w ≠ 0 := by
    intro he
    have heq := sub_eq_zero.mp he
    have hs := congrArg norm heq
    simp only [norm_smul,Real.norm_of_nonneg hu.le,Real.norm_of_nonneg hv.le,
      mem_sphere_zero_iff_norm.mp u.property,mem_sphere_zero_iff_norm.mp v.property,mul_one] at hs
    have heq' : h K u.val • u.val = h K u.val • v.val := hs ▸ heq
    exact hne (Subtype.ext (by
      simpa [smul_smul,hu.ne'] using congrArg (fun z : Space (m+1) => (h K u.val)⁻¹ • z) heq'))
  have hproper : (ℝ ∙ w)ᗮ ≠ ⊤ := by
    intro he
    have hm : w ∈ (ℝ ∙ w)ᗮ := he ▸ Submodule.mem_top
    exact hw (inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hm))
  have sub : facePyramid (exposedFace K u.val) ⊆ ((ℝ ∙ w)ᗮ : Submodule ℝ (Space (m+1))) := by
    rintro _ ⟨⟨t,a⟩,⟨_,ha⟩,rfl⟩
    apply Submodule.smul_mem
    have ha' : a ∈ exposedFace K v.val := hf ▸ ha
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    simp only [w,inner_sub_left,real_inner_smul_left,ha.2,ha'.2]
    ring
  have hz := measure_mono_null sub (Measure.addHaar_submodule volume _ hproper)
  have he := volume_facePyramid_eq_support_mul_area K u hu
  rw [measureReal_def,hz,ENNReal.toReal_zero] at he
  exact (div_ne_zero (mul_ne_zero hu.ne' ha) (by positivity)) he.symm
def faceRepresentative (A : Body n) (hA : IsPolytope A) (F : polytopeFaces A hA) : Sphere n :=
  (exists_unitNormal_of_mem_polytopeFaces F.property).choose
theorem faceRepresentative_spec (A : Body n) (hA : IsPolytope A) (F : polytopeFaces A hA) :
    F.val = exposedFace A (faceRepresentative A hA F).val :=
  (exists_unitNormal_of_mem_polytopeFaces F.property).choose_spec
def polytopeNormals (A : Body n) (hA : IsPolytope A) : Finset (Sphere n) := by
  classical
  exact Finset.univ.image (faceRepresentative A hA)
theorem mem_polytopeNormals_of_area_ne_zero (A B : Body (m+1)) (hA : IsPolytope A)
    (h₀ : (0 : Space (m+1)) ∈ interior (B : Set _)) (refines : faceRefines A B)
    (u : Sphere (m+1)) (ha : exposedFaceArea B u ≠ 0) : u ∈ polytopeNormals A hA := by
  classical
  let F : polytopeFaces A hA := ⟨exposedFace A u.val,mem_polytopeFaces.mpr ⟨u.val,normal_nonzero u,rfl⟩⟩
  have he := unitNormal_eq_of_face_area_ne_zero B h₀
    (refines _ _ (faceRepresentative_spec A hA F)) ha
  exact Finset.mem_image.mpr ⟨F,Finset.mem_univ _,he.symm⟩
theorem sum_faces_eq_sum_polytopeNormals {K A : Body (m+1)} (hK : IsPolytope K)
    (hA : IsPolytope A) (p : (F : polytopeFaces K hK) → Sphere (m+1))
    (hp : ∀ F, F.val = exposedFace K (p F).val) (f : Sphere (m+1) → ℝ)
    (hf : ∀ u, f u ≠ 0 → ∃ B : Body (m+1),
      (0 : Space (m+1)) ∈ interior (B : Set _) ∧ faceRefines K B ∧ faceRefines A B ∧
        exposedFaceArea B u ≠ 0) :
    ∑ F, f (p F) = ∑ u ∈ polytopeNormals A hA, f u := by
  classical
  let S := Finset.univ.image p
  let T := polytopeNormals A hA
  have inj : Function.Injective p := by
    intro i j he
    exact Subtype.ext ((hp i).trans ((congrArg (fun u : Sphere (m+1) => exposedFace K u.val) he).trans (hp j).symm))
  have hs : ∀ u, f u ≠ 0 → u ∈ S ∧ u ∈ T := by
    intro u h
    obtain ⟨B,h₀,rK,rA,ha⟩ := hf u h
    let F : polytopeFaces K hK := ⟨exposedFace K u.val,mem_polytopeFaces.mpr ⟨u.val,normal_nonzero u,rfl⟩⟩
    have he : u = p F := unitNormal_eq_of_face_area_ne_zero B h₀ (rK _ _ (hp F)) ha
    exact ⟨Finset.mem_image.mpr ⟨F,Finset.mem_univ _,he.symm⟩,mem_polytopeNormals_of_area_ne_zero _ _ hA h₀ rA u ha⟩
  calc
    _ = ∑ u ∈ S, f u := (Finset.sum_image (fun i _ j _ e => inj e)).symm
    _ = ∑ u ∈ S ∩ T, f u := (Finset.sum_subset Finset.inter_subset_left (by
      intro u hu hn
      by_contra h
      exact hn (Finset.mem_inter.mpr (hs u h)))).symm
    _ = _ := Finset.sum_subset Finset.inter_subset_right (by
      intro u hu hn
      by_contra h
      exact hn (Finset.mem_inter.mpr (hs u h)))
theorem bodyVolume_le_add (K L : Body n) : bodyVolume K ≤ bodyVolume (K+L) := by
  obtain ⟨x,hx⟩ := L.nonempty
  rw [← bodyVolume_add_point K x]
  exact measureReal_mono (show (K+pointBody x : Body n) ≤ K+L by
    rintro _ ⟨a,ha,b,hb,rfl⟩
    obtain rfl : b = x := hb
    exact Set.add_mem_add ha hx) (K+L).isCompact.measure_ne_top
theorem volumeDifferences_eq_zero_of_sum_null (D : List (Body n)) (K : Body n)
    (hz : bodyVolume (K+D.sum) = 0) : volumeDifferences D K = 0 := by
  induction D generalizing K with
  | nil => simpa [volumeDifferences] using hz
  | cons a s ih =>
    change volumeDifferences s (K+a) - volumeDifferences s K = 0
    have big : bodyVolume (K+a+s.sum) = 0 := by simpa [add_assoc] using hz
    have small := bodyVolume_le_add (K+s.sum) a
    rw [add_right_comm,big] at small
    rw [ih _ big,ih _ (small.antisymm ENNReal.toReal_nonneg),sub_self]
theorem mixedVolume_eq_zero_of_sum_null (D : Fin n → Body n) (hz : bodyVolume (∑ i, D i) = 0) :
    mixedVolume D = 0 := by
  have hn : bodyVolume (0+(List.ofFn D).sum) = 0 := by simpa [Fin.sum_ofFn] using hz
  simp [mixedVolume, volumeDifferences_eq_zero_of_sum_null _ _ hn]
@[simp] theorem projectedFace_zero (u : Sphere (m+1)) : projectedFace 0 u = 0 := by
  apply SetLike.coe_injective
  ext x
  change (∃ a ∈ exposedFace (0 : Body (m+1)) u.val, _ = x) ↔ x = 0
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain rfl : a = 0 := ha.1
    exact map_zero _
  · rintro rfl
    exact ⟨0,⟨rfl,by simp⟩,map_zero _⟩
theorem projectedFace_sum {ι : Type*} (I : Finset ι) (C : ι → Body (m+1)) (u : Sphere (m+1)) :
    projectedFace (∑ i ∈ I, C i) u = ∑ i ∈ I, projectedFace (C i) u := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,projectedFace_add,ih]
theorem mixed_face_weight_supported (Q : Body (m+1)) (C : Fin m → Body (m+1))
    (hA : IsPolytope (Q + ∑ i, C i)) (h₀ : (0 : Space (m+1)) ∈ interior ((Q + ∑ i, C i : Body (m+1)) : Set _))
    (u : Sphere (m+1)) (hw : mixedVolume (fun i => projectedFace (C i) u) ≠ 0) :
    u ∈ polytopeNormals (Q + ∑ i, C i) hA := by
  apply mem_polytopeNormals_of_area_ne_zero _ _ hA h₀ (faceRefines.refl _) u
  intro hz
  apply hw
  apply mixedVolume_eq_zero_of_sum_null
  have hle := bodyVolume_le_add (projectedFace (∑ i, C i) u) (projectedFace Q u)
  rw [add_comm (projectedFace (∑ i, C i) u) (projectedFace Q u),← projectedFace_add,
    projectedFace_volume (Q + ∑ i, C i) u,hz,projectedFace_sum] at hle
  exact hle.antisymm ENNReal.toReal_nonneg
theorem finiteMeasure_of_face_weights (S : Finset (Sphere n)) (w : Sphere n → ℝ)
    (hw : ∀ u ∈ S, 0 ≤ w u) :
    ∃ μ : FiniteMeasure (Sphere n), ∀ P : Body n,
      ∫ u, sphereSupport P u ∂μ = ∑ u ∈ S, h P u.val * w u := by
  classical
  let α (u : Sphere n) := Real.toNNReal (w u)
  let atom (u : Sphere n) : FiniteMeasure (Sphere n) := α u • ⟨Measure.dirac u,inferInstance⟩
  refine ⟨∑ u ∈ S, atom u,fun P => ?_⟩
  rw [FiniteMeasure.toMeasure_sum]
  have hint (u : Sphere n) : Integrable (sphereSupport P) (atom u : Measure _) := by
    exact (integrable_dirac (by simp)).smul_measure_nnreal
  rw [integral_finsetSum_measure (fun u _ => hint u)]
  apply Finset.sum_congr rfl
  intro u hu
  change (∫ v, sphereSupport P v ∂(α u • Measure.dirac u)) = _
  rw [integral_smul_nnreal_measure,integral_dirac]
  change (Real.toNNReal (w u) : ℝ) * h P u.val = _
  rw [Real.coe_toNNReal _ (hw u hu),mul_comm]
theorem tendsto_smul_body_zero (Q : Body n) :
    Filter.Tendsto (fun t : ℝ => t • Q) (𝓝 0) (𝓝 0) := by
  obtain ⟨R,hR,hb⟩ := Q.isBounded.exists_pos_norm_le
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hε hR)] with t ht
  have ht' : ‖t‖ < ε/R := by simpa [Real.norm_eq_abs,Metric.mem_ball] using ht
  have hlt := (lt_div_iff₀ hR).mp ht'
  apply lt_of_le_of_lt _ hlt
  apply Metric.hausdorffDist_le_of_mem_dist (mul_nonneg (norm_nonneg _) hR.le)
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨0,rfl,?_⟩
    simpa [dist_zero_right,norm_smul] using mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg t)
  · intro y hy
    obtain rfl : y = 0 := hy
    obtain ⟨x,hx⟩ := Q.nonempty
    refine ⟨t • x,Set.smul_mem_smul_set hx,?_⟩
    simpa [dist_zero_left,norm_smul] using mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg t)
private theorem continuous_volumeDifferences_base (D : List (Body n)) :
    Continuous (volumeDifferences D) := by
  induction D with
  | nil => exact continuous_bodyVolume n
  | cons a s ih =>
    exact (ih.comp ((continuous_body_add n).comp (continuous_id.prodMk (continuous_const (y := a))))).sub ih
theorem remove_auxiliary_base (Q P : Body (m+1)) (C : Fin m → Body (m+1)) (value : ℝ)
    (h : ∀ t : ℝ, 0 < t → volumeDifferences (List.ofFn C) (t • Q + P) -
      volumeDifferences (List.ofFn C) (t • Q) = value) :
    ((m+1).factorial : ℝ) * mixedVolume (Fin.cons P C) = value := by
  let F (B : Body (m+1)) := volumeDifferences (List.ofFn C) (B+P) - volumeDifferences (List.ofFn C) B
  have hc : Continuous F := (continuous_volumeDifferences_base _).comp
    ((continuous_body_add _).comp (continuous_id.prodMk continuous_const)) |>.sub
      (continuous_volumeDifferences_base _)
  have lim := hc.continuousAt.tendsto.comp ((tendsto_smul_body_zero Q).mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  have eqv : F 0 = value := tendsto_nhds_unique lim
    (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht using (h t ht).symm))
  unfold mixedVolume
  rw [List.ofFn_cons]
  change _ * (F 0 / _) = value
  rw [eqv]
  field_simp
end AFEquality
end
end

section
noncomputable section
namespace AFEquality.FacetMatrix
open Set
open scoped RealInnerProductSpace
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem sum_active_exposes_vertex (K : Body n) (u : ι → Space n) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion u b) {x : Space n} (hx : x ∈ K)
    (separate : Function.Injective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫)) :
    exposedFace K (∑ i ∈ activeSet u b x, u i) = {x} := by
  classical
  let A := activeSet u b x
  let w := ∑ i ∈ A, u i
  have eqb (i : ι) (hi : i ∈ A) : ⟪u i,x⟫ = b i := (Finset.mem_filter.mp hi).2
  have eqv : ⟪w,x⟫ = ∑ i ∈ A, b i := by
    rw [sum_inner]
    exact Finset.sum_congr rfl eqb
  have bound (y : Space n) (hy : y ∈ K) : ⟪w,y⟫ ≤ ⟪w,x⟫ := by
    rw [eqv, sum_inner]
    exact Finset.sum_le_sum fun i _ => (he ▸ hy : y ∈ supportRegion u b) i
  have hw : ⟪w,x⟫ = h K w := le_antisymm (le_support K (innerSL ℝ w) hx) ((support_le K _).2 bound)
  ext y
  constructor
  · intro hy
    have heq : ⟪w,y⟫ = ⟪w,x⟫ := hy.2.trans hw.symm
    have hsum : ∑ i ∈ A, (b i-⟪u i,y⟫) = 0 := by
      rw [Finset.sum_sub_distrib, ← sum_inner, heq, eqv, sub_self]
    have nonneg (i) (_ : i ∈ A) : 0 ≤ b i-⟪u i,y⟫ :=
      sub_nonneg.mpr ((he ▸ hy.1 : y ∈ supportRegion u b) i)
    apply separate
    funext i
    exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg nonneg).mp hsum i i.property)).symm.trans
      (eqb i i.property).symm
  · rintro rfl
    exact ⟨hx,hw⟩
private theorem exposed_singleton_add_ray (K : Body n) {w v x : Space n}
    (hw : exposedFace K w = {x}) (hv : x ∈ exposedFace K v) {t : ℝ} (ht : 0 ≤ t) :
    exposedFace K (w+t • v) = {x} := by
  have hx : x ∈ exposedFace K w := hw ▸ mem_singleton _
  have bound (y : Space n) (hy : y ∈ K) : ⟪w+t • v,y⟫ ≤ ⟪w+t • v,x⟫ := by
    simp only [inner_add_left,real_inner_smul_left,hx.2,hv.2]
    exact add_le_add (le_support K (innerSL ℝ w) hy)
      (mul_le_mul_of_nonneg_left (le_support K (innerSL ℝ v) hy) ht)
  have ha : ⟪w+t • v,x⟫ = h K (w+t • v) :=
    le_antisymm (le_support K (innerSL ℝ (w+t • v)) hx.1) ((support_le K _).2 bound)
  ext y
  constructor
  · intro hy
    have h := hy.2.trans ha.symm
    simp only [inner_add_left,real_inner_smul_left] at h
    rw [← hw]
    refine ⟨hy.1, le_antisymm (le_support K (innerSL ℝ w) hy.1) ?_⟩
    have H := mul_le_mul_of_nonneg_left (le_support K (innerSL ℝ v) hy.1) ht
    change t * ⟪v,y⟫ ≤ t * AFEquality.h K v at H
    rw [← hv.2] at H
    rw [← hx.2]
    linarith
  · rintro rfl
    exact ⟨hx.1,ha⟩
theorem coarse_face_contains_vertex_normal_cone (K P : Body n) {w x : Space n}
    (href : faceRefines K P) (hvert : exposedFace K w = {x})
    {y : Space n} (hy : y ∈ exposedFace P w) {v : Space n} (hx : x ∈ exposedFace K v) :
    y ∈ exposedFace P v := by
  refine ⟨hy.1, le_antisymm (le_support P (innerSL ℝ v) hy.1) ?_⟩
  obtain ⟨z,hz⟩ := exposedFace_nonempty P v
  by_contra! he
  change ⟪v,y⟫ < h P v at he
  let d := h P v - ⟪v,y⟫
  have hd : 0 < d := sub_pos.mpr he
  let a := ⟪w,y⟫ - ⟪w,z⟫
  have ha : 0 ≤ a := sub_nonneg.mpr (hy.2 ▸ le_support P (innerSL ℝ w) hz.1)
  let t := (a+1)/d
  have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
  have equal := href w (w+t • v) (hvert.trans (exposed_singleton_add_ray K hvert hx ht).symm)
  have hyy : y ∈ exposedFace P (w+t • v) := equal ▸ hy
  have H := le_support P (innerSL ℝ (w+t • v)) hz.1
  change ⟪w+t • v,z⟫ ≤ h P (w+t • v) at H
  rw [← hyy.2] at H
  simp only [inner_add_left,real_inner_smul_left,hz.2] at H
  have cancel : t*d = a+1 := div_mul_cancel₀ _ hd.ne'
  dsimp only [d,a] at cancel
  linarith only [H, cancel, mul_sub t (h P v) ⟪v,y⟫]
theorem eq_of_support_on_simple_fan (K P Q : Body n) (u : ι → Space n) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion u b)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Injective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫))
    (hp : faceRefines K P) (hq : faceRefines K Q)
    (hh : ∀ i, h K (u i) = b i → h P (u i) = h Q (u i)) : P = Q := by
  classical
  apply support_injective
  funext f
  let v := (InnerProductSpace.toDual ℝ (Space n)).symm f
  have hv : innerSL ℝ v = f := ContinuousLinearMap.ext fun y =>
    (InnerProductSpace.toDual_symm_apply (x := y) (y := f))
  rw [← hv]
  let F := exposedFace K v
  have hF := isExposed_exposedFace K v
  obtain ⟨x,hx⟩ := (hF.isCompact K.isCompact).extremePoints_nonempty (exposedFace_nonempty K v)
  have xext := hF.isExtreme.extremePoints_subset_extremePoints hx
  let w := ∑ i ∈ activeSet u b x, u i
  have hw := sum_active_exposes_vertex K u b he hx.1.1 (simple x xext)
  obtain ⟨p,hp'⟩ := exposedFace_nonempty P w
  obtain ⟨q,hq'⟩ := exposedFace_nonempty Q w
  have hpoint : p = q := by
    apply simple x xext
    funext i
    have hei : ⟪u i,x⟫ = b i := (Finset.mem_filter.mp i.property).2
    have hi : h K (u i) = b i := le_antisymm
      ((support_le K _).mpr fun y hy => (he ▸ hy : y ∈ supportRegion u b) i)
      (hei ▸ le_support K (innerSL ℝ (u i)) hx.1.1)
    have xi : x ∈ exposedFace K (u i) := ⟨hx.1.1,hei.trans hi.symm⟩
    exact (coarse_face_contains_vertex_normal_cone K P hp hw hp' xi).2.trans
      ((hh i hi).trans (coarse_face_contains_vertex_normal_cone K Q hq hw hq' xi).2.symm)
  have pp := (coarse_face_contains_vertex_normal_cone K P hp hw hp' hx.1).2
  have qq := (coarse_face_contains_vertex_normal_cone K Q hq hw hq' hx.1).2
  exact pp.symm.trans (hpoint ▸ qq)
theorem supportRegion_of_coarser_fan (K P : Body n) (u : ι → Space n) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion u b)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Injective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫))
    (hp : faceRefines K P) : (P : Set _) = supportRegion u (fun i => h P (u i)) := by
  classical
  ext z
  constructor
  · exact fun hz i => le_support P (innerSL ℝ (u i)) hz
  · intro hz
    apply (mem_iff_le_support P z).mpr
    intro f
    let v := (InnerProductSpace.toDual ℝ (Space n)).symm f
    have hv : innerSL ℝ v = f := ContinuousLinearMap.ext fun y =>
      (InnerProductSpace.toDual_symm_apply (x := y) (y := f))
    rw [← hv]
    let F := exposedFace K v
    have hF := isExposed_exposedFace K v
    obtain ⟨x,hx⟩ := (hF.isCompact K.isCompact).extremePoints_nonempty (exposedFace_nonempty K v)
    have xext := hF.isExtreme.extremePoints_subset_extremePoints hx
    let w := ∑ i ∈ activeSet u b x, u i
    have hw := sum_active_exposes_vertex K u b he hx.1.1 (simple x xext)
    obtain ⟨p,ph⟩ := exposedFace_nonempty P w
    have px (i) (hi : ⟪u i,x⟫ = b i) : ⟪u i,p⟫ = h P (u i) := by
      have hi' : h K (u i) ≤ b i := (support_le K _).mpr fun y hy => (he ▸ hy : y ∈ supportRegion u b) i
      exact (coarse_face_contains_vertex_normal_cone K P hp hw ph
        ⟨hx.1.1, le_antisymm (le_support K (innerSL ℝ (u i)) hx.1.1) (hi ▸ hi')⟩).2
    have vbound (y : Space n) (hy : y ∈ supportRegion u b) : ⟪v,y⟫ ≤ ⟪v,x⟫ := by
      rw [← he] at hy
      exact hx.1.2 ▸ le_support K (innerSL ℝ v) hy
    have bound := transfer_supporting_normal u (he ▸ hx.1.1 : x ∈ supportRegion u b) px v vbound z hz
    exact bound.trans_eq (coarse_face_contains_vertex_normal_cone K P hp hw ph hx.1).2
end AFEquality.FacetMatrix
end
end

section
noncomputable section
namespace AFEquality.FacetMatrix
open Set Filter
open scoped Topology RealInnerProductSpace Pointwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
private theorem vertex_continuation (u : ι → Space n) (h : ι → ℝ) (x : Space n)
    (hx : x ∈ supportRegion u h)
    (simple : Function.Bijective (fun y : Space n => fun i : activeSet u h x => ⟪u i,y⟫)) :
    ∃ V : (ι → ℝ) → Space n, Continuous V ∧ V h = x ∧
      (∀ b i, ⟪u i,x⟫ = h i → ⟪u i,V b⟫ = b i) ∧
      ∀ᶠ b in 𝓝 h, V b ∈ supportRegion u b := by
  classical
  let I := activeSet u h x
  let E : Space n →ₗ[ℝ] (I → ℝ) := LinearMap.pi fun i => (innerSL ℝ (u i)).toLinearMap
  let e := LinearEquiv.ofBijective E simple
  let V := fun b : ι → ℝ => e.symm (fun j : I => b j)
  have hV : Continuous V := e.symm.toLinearMap.continuous_of_finiteDimensional.comp (continuous_pi fun i : I => continuous_apply (i:ι))
  have base : V h = x := by
    apply e.injective
    rw [show e (V h) = _ from e.apply_symm_apply _]
    exact funext fun i => (Finset.mem_filter.mp i.property).2.symm
  have contact (b : ι → ℝ) (i : ι) (hi : ⟪u i,x⟫ = h i) : ⟪u i,V b⟫ = b i :=
    congrFun (e.apply_symm_apply (fun j : I => b j)) ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  refine ⟨V,hV,base,contact,eventually_all.2 fun i => ?_⟩
  by_cases hi : ⟪u i,x⟫ = h i
  · exact Eventually.of_forall fun b => (contact b i hi).le
  · have hi' : ⟪u i,V h⟫ < h i := base ▸ lt_of_le_of_ne (hx i) hi
    have cont : Continuous (fun b => ⟪u i,V b⟫) := continuous_const.inner hV
    exact Eventually.mono ((isOpen_lt cont (continuous_apply i)).mem_nhds hi') fun _ hb => le_of_lt hb
private theorem exists_touching_vertex (K : Body n) (w : Space n) :
    ∃ x ∈ (K : Set (Space n)).extremePoints ℝ, ⟪w,x⟫ = AFEquality.h K w := by
  have hF := isExposed_exposedFace K w
  obtain ⟨x,hx⟩ := (hF.isCompact K.isCompact).extremePoints_nonempty (exposedFace_nonempty K w)
  exact ⟨x,hF.isExtreme.extremePoints_subset_extremePoints hx,hx.1.2⟩
theorem eventually_realize_support_heights (K : Body n) (u : ι → Space n) (h : ι → ℝ)
    (hh : ∀ i, 0 < h i) (hK : (K : Set (Space n)) = supportRegion u h) (hpoly : IsPolytope K)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Bijective (fun y : Space n => fun i : activeSet u h x => ⟪u i,y⟫)) :
    ∀ᶠ b in 𝓝 h, ∃ R : Body n, (R : Set (Space n)) = supportRegion u b ∧ IsPolytope R ∧
      (0 : Space n) ∈ interior (R : Set _) ∧ faceRefines K R ∧ faceRefines R K ∧
      ∀ i, AFEquality.h K (u i) = h i → AFEquality.h R (u i) = b i := by
  classical
  let E := (K : Set (Space n)).extremePoints ℝ
  have hE : E.Finite := by
    dsimp only [E]
    rw [hK]
    exact finite_extremePoints_supportRegion u h
  letI : Fintype E := hE.fintype
  have continuation (x : E) := vertex_continuation u h x.val (hK ▸ x.property.1) (simple _ x.property)
  choose V cont base contact nearby using continuation
  have allnear : ∀ᶠ b in 𝓝 h, ∀ x : E, V x b ∈ supportRegion u b := eventually_all.2 nearby
  have hn := eventually_normal_cones_refine u h hh (hK ▸ K.isCompact)
  have height : ∀ᶠ b : ι → ℝ in 𝓝 h, ∀ i, 0 < b i ∧ b i < 2*h i := by
    apply eventually_all.2
    intro i
    have h1 : ∀ᶠ b : ι → ℝ in 𝓝 h, 0 < b i := (isOpen_lt continuous_const (continuous_apply i)).mem_nhds (hh i)
    have h2 : ∀ᶠ b : ι → ℝ in 𝓝 h, b i < 2*h i := (isOpen_lt (continuous_apply i) continuous_const).mem_nhds (by dsimp; linarith [hh i])
    exact h1.and h2
  filter_upwards [allnear,hn,height] with b hb hcone hheight
  have h0 : (0 : Space n) ∈ interior (supportRegion u b) := by
    apply mem_interior_iff_mem_nhds.mpr
    apply eventually_all.2
    intro i
    have H : ∀ᶠ x : Space n in 𝓝 0, ⟪u i,x⟫ < b i :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp [hheight i])
    exact H.mono fun _ hx => hx.le
  have hc : IsCompact (supportRegion u b) := by
    have hk : IsCompact (supportRegion u h) := hK ▸ K.isCompact
    apply (hk.image (show Continuous (fun x : Space n => (2:ℝ) • x) by fun_prop)).of_isClosed_subset (supportRegion_isClosed u b)
    intro x hx
    refine ⟨(2:ℝ)⁻¹ • x,?_,by simp [smul_smul]⟩
    intro i
    rw [real_inner_smul_right]
    linarith [hx i,(hheight i).2]
  let R : Body n := ⟨_,convex_supportRegion u b,hc,⟨0,interior_subset h0⟩⟩
  have hR : IsPolytope R := isPolytope_of_supportRegion R u b rfl
  refine ⟨R,rfl,hR,h0,face_equality_of_vertex_cones K R hpoly ?_,face_equality_of_vertex_cones R K hR ?_,?_⟩
  · intro x hx
    let e : E := ⟨x,hx⟩
    refine ⟨V e b,hb e,?_⟩
    change ∀ v, (∀ z ∈ (K : Set _), ⟪v,z⟫ ≤ ⟪v,x⟫) → ∀ z ∈ supportRegion u b, ⟪v,z⟫ ≤ ⟪v,V e b⟫
    rw [hK]
    exact transfer_supporting_normal u (hK ▸ hx.1) (contact e b)
  · intro x hx
    change ∃ y ∈ (K : Set _), ∀ v : Space n, (∀ z ∈ supportRegion u b, ⟪v,z⟫ ≤ ⟪v,x⟫) → ∀ z ∈ (K : Set _), ⟪v,z⟫ ≤ ⟪v,y⟫
    rw [hK]
    exact hcone x hx.1
  · intro i hi
    obtain ⟨x,hx,he⟩ := exists_touching_vertex K (u i)
    let e : E := ⟨x,hx⟩
    have H := le_support R (innerSL ℝ (u i)) (hb e)
    change ⟪u i,V e b⟫ ≤ _ at H
    rw [contact e b i (he.trans hi)] at H
    exact le_antisymm ((support_le R _).2 fun z hz => (show z ∈ supportRegion u b from hz) i) H
theorem signed_support_realization (K : Body n) (u : ι → Space n) (h : ι → ℝ)
    (hh : ∀ i, 0 < h i) (hK : (K : Set (Space n)) = supportRegion u h) (hpoly : IsPolytope K)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Bijective (fun y : Space n => fun i : activeSet u h x => ⟪u i,y⟫)) (v : ι → ℝ) :
    ∃ (R : Body n) (a : ℝ), 0 < a ∧ IsPolytope R ∧ faceRefines K R ∧ faceRefines R K ∧
      ∀ i, AFEquality.h K (u i) = h i → AFEquality.h R (u i) = v i + a*h i := by
  have H := eventually_realize_support_heights K u h hh hK hpoly simple
  have hc : Continuous (fun t : ℝ => fun i => h i + t*v i) := by fun_prop
  have lim : Tendsto (fun t : ℝ => fun i => h i+t*v i) (𝓝[>] 0) (𝓝 h) := by
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,R,_,hR,_,hKR,hRK,he⟩ := (hpos.and (lim.eventually H)).exists
  have hti := inv_pos.mpr ht
  refine ⟨t⁻¹ • R,t⁻¹,hti,hR.smul _,hKR.smul hti.le,?_,?_⟩
  · intro p q hEq
    apply hRK p q
    rw [exposedFace_smul_body _ _ hti, exposedFace_smul_body _ _ hti] at hEq
    have h' := congrArg (fun S : Set (Space n) => t • S) hEq
    simpa only [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] using h'
  · intro i hi
    rw [h_smul hti.le, he i hi]
    field_simp
    ring
end AFEquality.FacetMatrix
end
end

section
noncomputable section
namespace AFEquality.FacetMatrix
open Set
open scoped RealInnerProductSpace Pointwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
theorem conic_sum_value (f : Body n → ℝ) (f0 : f 0 = 0)
    (fa : ∀ P Q, f (P+Q) = f P + f Q)
    (fs : ∀ (c : ℝ), 0 ≤ c → ∀ P, f (c • P) = c * f P)
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (X : ι → Body n) :
    f (∑ i ∈ s, w i • X i) = ∑ i ∈ s, w i * f (X i) := by
  induction s using Finset.induction_on with
  | empty => simp [f0]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, fa, fs _ (hw i), ih]
theorem exists_support_basis (K : Body n) (u : ι → Space n) (b : ι → ℝ)
    (hb : ∀ i, 0 < b i) (he : (K : Set _) = supportRegion u b) (hk : IsPolytope K)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Bijective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫)) :
    ∃ (X : ι → Body n) (a : ι → ℝ), (∀ i, 0 < a i) ∧ (∀ i, IsPolytope (X i)) ∧
      (∀ i, faceRefines K (X i) ∧ faceRefines (X i) K) ∧
      ∀ i j, h K (u j) = b j → h (X i) (u j) = (if j=i then 1 else 0) + a i * b j := by
  choose X a ha hx hkr hrk coords using fun i : ι =>
    signed_support_realization K u b hb he hk simple (fun j => if j=i then 1 else 0)
  exact ⟨X,a,ha,hx,fun i => ⟨hkr i,hrk i⟩,coords⟩
theorem value_from_support_basis (K : Body n) (u : ι → Space n) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion u b)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Injective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫))
    (X : ι → Body n) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hr : ∀ i, faceRefines K (X i))
    (coords : ∀ i j, h K (u j) = b j → h (X i) (u j) = (if j=i then 1 else 0) + a i * b j)
    (f : Body n → ℝ) (f0 : f 0 = 0) (fa : ∀ P Q, f (P+Q) = f P + f Q)
    (fs : ∀ (c : ℝ), 0 ≤ c → ∀ P, f (c • P) = c * f P) (P : Body n) (hP : faceRefines K P) :
    f P = ∑ i, h P (u i) * (f (X i) - a i * f K) := by
  classical
  let v := fun i => h P (u i)
  let p := fun i => max (v i) 0
  let q := fun i => max (-v i) 0
  have hp (i) : 0 ≤ p i := le_max_right _ _
  have hq (i) : 0 ≤ q i := le_max_right _ _
  have diff (i) : p i - q i = v i := by
    by_cases h : 0 ≤ v i <;> simp [p,q,le_of_not_ge, *]
  let B := fun w : ι → ℝ => ∑ i, w i • X i
  let A := fun w : ι → ℝ => ∑ i, w i * a i
  have pos (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) : 0 ≤ A w :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (ha i)
  have ref (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) : faceRefines K (B w) :=
    faceRefines.sum _ _ fun i _ => (hr i).smul (hw i)
  have supp (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (j : ι) (ht : h K (u j) = b j) :
      h (B w) (u j) = w j + A w * b j := by
    trans ∑ i, w i * h (X i) (u j)
    · exact conic_sum_value (fun Q => h Q (u j)) (h_zero _) (fun _ _ => h_add ..)
        (fun c hc Q => h_smul hc Q (u j)) Finset.univ w hw X
    simp only [coords _ _ ht, mul_add, Finset.sum_add_distrib, A, Finset.sum_mul, mul_assoc]
    congr 1
    simp [mul_ite]
  have bodies : P + B q + A p • K = B p + A q • K := by
    apply eq_of_support_on_simple_fan K _ _ u b he simple
      ((hP.add (ref q hq)).add ((faceRefines.refl K).smul (pos p hp)))
      ((ref p hp).add ((faceRefines.refl K).smul (pos q hq)))
    intro j hj
    rw [h_add, h_add, h_add, h_smul (pos p hp), h_smul (pos q hq), supp p hp j hj, supp q hq j hj, hj]
    change v j + _ + _ = _
    linarith only [diff j]
  have H := congrArg f bodies
  simp only [fa, fs _ (pos p hp), fs _ (pos q hq), B, conic_sum_value f f0 fa fs _ p hp X,
    conic_sum_value f f0 fa fs _ q hq X] at H
  rw [show (∑ i, h P (u i)*(f (X i)-a i*f K)) =
    (∑ i, p i*f (X i))-(∑ i, q i*f (X i)) - A p*f K + A q*f K by
      simp only [A,Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        change v i * _ = _
        rw [← diff i]
        ring]
  linarith only [H]
theorem exists_minkowski_complement_on_simple_fan (K P : Body n) (u : ι → Space n) (b : ι → ℝ)
    (hb : ∀ i, 0 < b i) (he : (K : Set _) = supportRegion u b) (hk : IsPolytope K)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Bijective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫))
    (href : faceRefines K P) :
    ∃ (c : ℝ) (T : Body n), 0 < c ∧ IsPolytope T ∧ faceRefines K T ∧ P+T = c • K := by
  obtain ⟨T,c,hc,poly,ref,_,hv⟩ := signed_support_realization K u b hb he hk simple
    (fun i => -h P (u i))
  refine ⟨c,T,hc,poly,ref,eq_of_support_on_simple_fan K _ _ u b he (fun x hx => (simple x hx).1)
    (href.add ref) ((faceRefines.refl K).smul hc.le) ?_⟩
  intro j hj
  rw [h_add,h_smul hc.le,hv j hj,hj]
  ring
end AFEquality.FacetMatrix
end
end

section
noncomputable section
open MeasureTheory
namespace AFEquality
theorem volumeDifferences_at_base {m : ℕ} (B A : Body (m+1)) (C : Fin m → Body (m+1)) :
    volumeDifferences (A :: List.ofFn C) B =
      ((m+1).factorial : ℝ) *
        (mixedVolume (Fin.cons (B+A) C) - mixedVolume (Fin.cons B C)) := by
  have hfac : ((m+1).factorial : ℝ) ≠ 0 := by positivity
  simp only [mixedVolume, List.ofFn_cons, volumeDifferences, List.foldr_cons, fwdDiff, zero_add]
  field_simp
  ring
theorem volumeDifferences_base_of_area {m : ℕ} {C : Fin m → Body (m+1)}
    {μ : Measure (Sphere (m+1))} (hμ : IsMixedAreaMeasure C μ) (B A : Body (m+1)) :
    volumeDifferences (A :: List.ofFn C) B =
      ((m+1).factorial : ℝ) * mixedVolume (Fin.cons A C) := by
  letI := hμ.1
  have hI (K : Body (m+1)) : Integrable (sphereSupport K) μ :=
    (sphereSupport K).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : (∫ u, sphereSupport (B+A) u ∂μ) =
      (∫ u, sphereSupport B u ∂μ) + ∫ u, sphereSupport A u ∂μ := by
    change (∫ u : Sphere (m+1), h (B+A) u.val ∂μ) = _
    simp_rw [h_add]
    exact integral_add (hI B) (hI A)
  simp only [hμ.2] at hsum
  have hd : ((m+1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← mul_add, mul_right_inj' hd] at hsum
  rw [volumeDifferences_at_base, hsum, add_sub_cancel_left]
theorem volumeDifferences_base_of_polytope_tests {m : ℕ} (C : Fin m → Body (m+1))
    (μ : FiniteMeasure (Sphere (m+1))) (h : ∀ K : Body (m+1), IsPolytope K →
      (∫ u, sphereSupport K u ∂μ) = ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons K C))
    (B A : Body (m+1)) : volumeDifferences (A :: List.ofFn C) B =
      ((m+1).factorial : ℝ) * mixedVolume (Fin.cons A C) :=
  volumeDifferences_base_of_area (isMixedAreaMeasure_of_polytope_tests μ h) B A
theorem mixedVolume_mono_of_area {m : ℕ} {C : Fin m → Body (m+1)}
    {μ : Measure (Sphere (m+1))} (hμ : IsMixedAreaMeasure C μ)
    {K L : Body (m+1)} (hKL : (K : Set (Space (m+1))) ⊆ L) :
    mixedVolume (Fin.cons K C) ≤ mixedVolume (Fin.cons L C) := by
  letI := hμ.1
  have hI (B : Body (m+1)) : Integrable (sphereSupport B) μ :=
    (sphereSupport B).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have H := integral_mono (hI K) (hI L) fun u => (support_le K (innerSL ℝ u.val)).mpr
    fun _ hx => le_support L _ (hKL hx)
  rw [hμ.2, hμ.2] at H
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < ((m+1 : ℕ) : ℝ))).mp H
theorem mixedVolume_nonneg_of_area {m : ℕ} {C : Fin m → Body (m+1)}
    {μ : Measure (Sphere (m+1))} (hμ : IsMixedAreaMeasure C μ) (K : Body (m+1)) :
    0 ≤ mixedVolume (Fin.cons K C) := by
  obtain ⟨x, hx⟩ := K.nonempty
  have hs : (pointBody x : Set (Space (m+1))) ⊆ K := Set.singleton_subset_iff.mpr hx
  have h := mixedVolume_mono_of_area hμ hs
  rw [mixedVolume_point (Ks := Fin.cons (pointBody x) C) 0 x (Fin.cons_zero ..)] at h
  exact h
theorem integrated_projected_differences {m : ℕ} (A : Body (m+2))
    (C : Fin m → Body (m+2)) (π : Body (m+2) → Body (m+1))
    {μ : Measure (Sphere (m+1))} (hμ : IsMixedAreaMeasure (π ∘ C) μ)
    (B : ℝ → Body (m+1)) (s t : ℝ) :
    (∫ r in s..t, volumeDifferences ((A :: List.ofFn C).map π) (B r)) =
      (t-s) * ((m+1).factorial : ℝ) * mixedVolume (Fin.cons (π A) (π ∘ C)) := by
  simp only [List.map_cons, List.map_ofFn]
  simp_rw [volumeDifferences_base_of_area hμ]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_assoc]
theorem volumeDifferences_shell {m : ℕ} {ι : Type*} [Fintype ι]
    (P : Body (m+1)) (s t : ℝ) (D : Set (Body (m+1))) (w : ι → ℝ)
    (π : ι → Body (m+1) → Body m)
    (hπ : ∀ i K A, π i (K+A) = π i K + π i A)
    (hI : ∀ K ∈ D, ∀ i, IntervalIntegrable (fun r : ℝ => bodyVolume (π i (K+r • P))) volume s t)
    (hV : ∀ K ∈ D, bodyVolume (K+t • P) - bodyVolume (K+s • P) =
      ∑ i, w i * ∫ r in s..t, bodyVolume (π i (K+r • P))) :
    ∀ (L : List (Body (m+1))), (∀ K ∈ D, ∀ A ∈ L, K+A ∈ D) → ∀ K ∈ D,
      (∀ i, IntervalIntegrable
        (fun r : ℝ => volumeDifferences (L.map (π i)) (π i (K+r • P))) volume s t) ∧
      volumeDifferences L (K+t • P) - volumeDifferences L (K+s • P) =
        ∑ i, w i * ∫ r in s..t, volumeDifferences (L.map (π i)) (π i (K+r • P)) := by
  intro L
  induction L with
  | nil => exact fun _ K hK => ⟨hI K hK, hV K hK⟩
  | cons A L ih =>
    intro hD K hK
    have hD' : ∀ B ∈ D, ∀ X ∈ L, B+X ∈ D :=
      fun B hB X hX => hD B hB X (List.mem_cons_of_mem A hX)
    obtain ⟨i₀,v₀⟩ := ih hD' K hK
    obtain ⟨i₁,v₁⟩ := ih hD' (K+A) (hD K hK A (List.mem_cons_self ..))
    have face (i : ι) (r : ℝ) :
        volumeDifferences ((A::L).map (π i)) (π i (K+r • P)) =
        volumeDifferences (L.map (π i)) (π i (K+A+r • P)) -
        volumeDifferences (L.map (π i)) (π i (K+r • P)) := by
      have eq : π i (K+r • P) + π i A = π i (K+A+r • P) := by
        rw [← hπ i (K+r • P) A, add_right_comm K (r • P) A]
      exact congrArg (fun X => volumeDifferences (L.map (π i)) X -
        volumeDifferences (L.map (π i)) (π i (K+r • P))) eq
    simp_rw [face]
    refine ⟨fun i => (i₁ i).sub (i₀ i), ?_⟩
    simp_rw [intervalIntegral.integral_sub (i₁ _) (i₀ _), mul_sub]
    rw [Finset.sum_sub_distrib, ← v₁, ← v₀]
    change (volumeDifferences L (K+t • P+A) - volumeDifferences L (K+t • P)) -
      (volumeDifferences L (K+s • P+A) - volumeDifferences L (K+s • P)) = _
    rw [add_right_comm K (t • P) A, add_right_comm K (s • P) A]
    abel
theorem mixedVolume_update_first {m : ℕ} (D : Fin (m+1) → Body (m+1)) (i : Fin (m+1))
    (P : Body (m+1)) :
    mixedVolume (Function.update D i P) =
      mixedVolume (Fin.cons P (Fin.tail (D ∘ Equiv.swap 0 i))) := by
  classical
  let σ := Equiv.swap 0 i
  have hs : σ 0 = i := Equiv.swap_apply_left 0 i
  rw [← mixedVolume_perm (Function.update D i P) σ]
  congr 1
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [Function.comp_apply, hs]
  · have hn : σ k.succ ≠ i := fun h => Fin.succ_ne_zero k (σ.injective (h.trans hs.symm))
    change Function.update D i P (σ k.succ) = D (σ k.succ)
    exact Function.update_of_ne hn _ _
end AFEquality
end
end

section
namespace AFEquality
variable {k n : ℕ}
theorem differences_translate_slot (A : Body n) (Ks : List (Body n)) (v : Space n) :
    volumeDifferences ((A + pointBody v) :: Ks) = volumeDifferences (A :: Ks) := by
  funext P
  change volumeDifferences Ks (P+(A+pointBody v)) - volumeDifferences Ks P = _
  rw [← add_assoc, volumeDifferences_add_point]
  rfl
theorem afVolume_comm (K L : Body (k+2)) (C : Fin k → Body (k+2)) :
    afVolume K L C = afVolume L K C := by
  unfold afVolume mixedVolume
  simp only [List.ofFn_cons]
  rw [volumeDifferences_perm (List.Perm.swap _ _ _)]
@[simp] theorem afVolume_translate (K L : Body (k+2)) (C : Fin k → Body (k+2))
    (v : Space (k+2)) : afVolume (K + pointBody v) L C = afVolume K L C := by
  unfold afVolume mixedVolume
  simp only [List.ofFn_cons, differences_translate_slot]
@[simp] theorem afVolume_translate_right (K L : Body (k+2)) (C : Fin k → Body (k+2))
    (v : Space (k+2)) : afVolume K (L + pointBody v) C = afVolume K L C := by
  rw [afVolume_comm, afVolume_translate, afVolume_comm]
theorem translated_pair (L : Body (k+2)) (v : Space (k+2)) (C : Fin k → Body (k+2))
    (s : Set (Sphere (k+2))) :
    AFEqualityCase (L + pointBody v) L C ∧ EqualityOn C (L + pointBody v) L s := by
  constructor
  · simp [AFEqualityCase, pow_two]
  · refine ⟨1, zero_lt_one, v, 0, Fin.elim0, Fin.elim0, fun i => i.elim0, ?_⟩
    simp [Set.EqOn]
end AFEquality
end

section
noncomputable section
namespace AFEquality
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Pointwise Topology
variable {n m : ℕ}
theorem exists_centered_polytope (n : ℕ) :
    ∃ Q : Body n, IsPolytope Q ∧ (0 : Space n) ∈ interior (Q : Set _) := by
  obtain ⟨b,hi,_⟩ := exists_mem_interior_convexHull_affineBasis
    (s := (univ : Set (Space n))) (x := (0 : Space n)) univ_mem
  let V := range b
  exact ⟨⟨convexHull ℝ V,convex_convexHull _ _,(finite_range b).isCompact_convexHull _,
    ⟨0,interior_subset hi⟩⟩,⟨V,finite_range b,rfl⟩,hi⟩
theorem isPolytope_pointBody (x : Space n) : IsPolytope (pointBody x) :=
  ⟨{x},finite_singleton _,(convexHull_singleton (𝕜 := ℝ) x).symm⟩
theorem mem_interior_body_add (K L : Body n) {x y : Space n} (hx : x ∈ K)
    (hy : y ∈ interior (L : Set _)) : x+y ∈ interior ((K+L : Body n) : Set _) :=
  subset_interior_add_right (Set.add_mem_add hx hy)
theorem smul_body_centered (Q : Body n) (hQ : (0 : Space n) ∈ interior (Q : Set _))
    {t : ℝ} (ht : 0 < t) : (0 : Space n) ∈ interior ((t • Q : Body n) : Set _) := by
  change (0 : Space n) ∈ interior (t • (Q : Set _))
  rw [interior_smul₀ ht.ne']
  simpa using (smul_mem_smul_set (a := t) hQ)
theorem mixedVolume_translate_first (P : Body (m+1)) (C : Fin m → Body (m+1)) (v : Space (m+1)) :
    mixedVolume (Fin.cons (P+pointBody v) C) = mixedVolume (Fin.cons P C) := by
  simp only [mixedVolume,List.ofFn_cons,differences_translate_slot]
theorem integral_point_eq_zero_of_centered_tests {C : Fin m → Body (m+1)}
    (μ : FiniteMeasure (Sphere (m+1))) (tests : ∀ P : Body (m+1), IsPolytope P →
      (0 : Space (m+1)) ∈ interior (P : Set _) → ∫ u, sphereSupport P u ∂μ =
        ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons P C)) (v : Space (m+1)) :
    ∫ u, sphereSupport (pointBody v) u ∂μ = 0 := by
  obtain ⟨Q,hQ,hQ₀⟩ := exists_centered_polytope (m+1)
  let V : Set (Space (m+1)) := {0,-v}
  have hvf : V.Finite := (finite_singleton _).insert _
  have hv0 : (0 : Space (m+1)) ∈ V := by simp [V]
  have hv1 : -v ∈ V := by simp [V]
  let H : Body (m+1) := ⟨convexHull ℝ V,convex_convexHull _ _,hvf.isCompact_convexHull _,
    ⟨0,subset_convexHull _ _ hv0⟩⟩
  have hh : IsPolytope H := ⟨V,hvf,rfl⟩
  let K := H+Q
  have hk₀ : (0 : Space (m+1)) ∈ interior (K : Set _) := by
    simpa only [K,add_zero] using mem_interior_body_add H Q (subset_convexHull ℝ V hv0) hQ₀
  have hkv : -v ∈ interior (K : Set _) := by
    simpa only [K,add_zero] using mem_interior_body_add H Q (subset_convexHull ℝ V hv1) hQ₀
  have hk' : (0 : Space (m+1)) ∈ interior ((K+pointBody v : Body (m+1)) : Set _) := by
    rw [add_comm K]
    simpa using mem_interior_body_add (pointBody v) K (x := v) rfl hkv
  have eq := (tests (K+pointBody v) ((hh.add hQ).add (isPolytope_pointBody _)) hk').trans
    ((congrArg (fun a : ℝ => ((m+1 : ℕ) : ℝ)*a) (mixedVolume_translate_first K C v)).trans
      (tests K (hh.add hQ) hk₀).symm)
  have integ (P : Body (m+1)) : Integrable (sphereSupport P) (μ : Measure _) :=
    (sphereSupport P).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have add (u : Sphere _) : sphereSupport (K+pointBody v) u =
      sphereSupport K u + sphereSupport (pointBody v) u := h_add ..
  simp_rw [add] at eq
  rw [integral_add (integ _) (integ _)] at eq
  linarith
theorem isMixedAreaMeasure_of_centered_tests {C : Fin m → Body (m+1)}
    (μ : FiniteMeasure (Sphere (m+1))) (tests : ∀ P : Body (m+1), IsPolytope P →
      (0 : Space (m+1)) ∈ interior (P : Set _) → ∫ u, sphereSupport P u ∂μ =
        ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons P C)) : IsMixedAreaMeasure C μ := by
  obtain ⟨Q,hQ,hQ₀⟩ := exists_centered_polytope (m+1)
  let S := {P : Body (m+1) | ∫ u, sphereSupport P u ∂μ = ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons P C)}
  have closed : IsClosed S := isClosed_eq
    ((continuous_sphere_integral (μ : Measure (Sphere (m+1)))).comp (lipschitz_sphereSupport (m+1)).continuous)
    (continuous_areaValue_body C)
  apply isMixedAreaMeasure_of_polytope_tests μ
  intro P hP
  obtain ⟨x,hx⟩ := P.nonempty
  have full (B : Body (m+1)) (hB : IsPolytope B) (hi : x ∈ interior (B : Set _)) : B ∈ S := by
    have hc : (0 : Space (m+1)) ∈ interior ((B + pointBody (-x) : Body (m+1)) : Set _) := by
      rw [add_comm B]
      simpa using mem_interior_body_add (pointBody (-x)) B (x := -x) rfl hi
    have he := tests _ (hB.add (isPolytope_pointBody _)) hc
    have add (u : Sphere _) : sphereSupport (B+pointBody (-x)) u =
        sphereSupport B u + sphereSupport (pointBody (-x)) u := h_add ..
    have integ (K : Body (m+1)) : Integrable (sphereSupport K) (μ : Measure _) :=
      (sphereSupport K).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw [add] at he
    rwa [integral_add (integ _) (integ _),integral_point_eq_zero_of_centered_tests μ tests,add_zero,
      mixedVolume_translate_first] at he
  have lim : Tendsto (fun t : ℝ => P+t • Q) (𝓝[>] 0) (𝓝 P) := by
    have h : Tendsto (fun t : ℝ => P+t • Q) (𝓝 0) (𝓝 (P+0)) :=
      ((continuous_body_add _).tendsto (P,0)).comp
        (tendsto_const_nhds.prodMk_nhds (tendsto_smul_body_zero Q))
    simpa using h.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  apply closed.mem_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  apply full _ (hP.add (hQ.smul t))
  simpa only [add_zero] using mem_interior_body_add P (t • Q) hx (smul_body_centered Q hQ₀ ht)
theorem volumeDifferences_translate_references (k : ℕ) (C : Fin k → Body n) (v : Fin k → Space n) :
    volumeDifferences (List.ofFn (fun i => C i+pointBody (v i))) = volumeDifferences (List.ofFn C) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.ofFn_succ (f := C),differences_translate_slot]
    exact congrArg (fwdDiff (C 0)) (ih (C ∘ Fin.succ) (v ∘ Fin.succ))
theorem mixedVolume_translate_references (K : Body (m+1)) (C : Fin m → Body (m+1))
    (v : Fin m → Space (m+1)) :
    mixedVolume (Fin.cons K (fun i => C i + pointBody (v i))) = mixedVolume (Fin.cons K C) := by
  simp only [mixedVolume,List.ofFn_cons]
  exact congrArg (fun f : Body (m+1) → ℝ => fwdDiff K f 0 / ((m+1).factorial : ℝ))
    (volumeDifferences_translate_references _ C v)
theorem dense_full_polytopes (n : ℕ) :
    Dense {P : Body n | IsPolytope P ∧ (interior (P : Set (Space n))).Nonempty} := by
  obtain ⟨Q,hQ,hQ₀⟩ := exists_centered_polytope n
  intro K
  apply closure_minimal _ isClosed_closure ((dense_polytopes n) K)
  intro P hP
  obtain ⟨x,hx⟩ := P.nonempty
  have lim : Tendsto (fun t : ℝ => P+t • Q) (𝓝[>] 0) (𝓝 P) := by
    have h : Tendsto (fun t : ℝ => P+t • Q) (𝓝 0) (𝓝 (P+0)) :=
      ((continuous_body_add _).tendsto (P,0)).comp
        (tendsto_const_nhds.prodMk_nhds (tendsto_smul_body_zero Q))
    simpa using h.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  apply mem_closure_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  refine ⟨IsPolytope.add hP (hQ.smul t),x,?_⟩
  simpa only [add_zero] using mem_interior_body_add P (t • Q) hx (smul_body_centered Q hQ₀ ht)
theorem existsUnique_area_of_centered_polytope_formula
    (hp : ∀ D : Fin m → Body (m+1), (∀ i, IsPolytope (D i)) →
      (∀ i, (0 : Space (m+1)) ∈ interior (D i : Set _)) →
      ∃ μ : FiniteMeasure (Sphere (m+1)), ∀ P : Body (m+1), IsPolytope P →
        (0 : Space (m+1)) ∈ interior (P : Set _) →
        ∫ u, sphereSupport P u ∂μ = ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons P D))
    (C : Fin m → Body (m+1)) : ∃! μ : Measure (Sphere (m+1)), IsMixedAreaMeasure C μ := by
  let P : Set (Fin m → Body (m+1)) := univ.pi fun _ : Fin m =>
    {K : Body (m+1) | IsPolytope K ∧ (interior (K : Set (Space (m+1)))).Nonempty}
  apply existsUnique_area_of_dense_references P (dense_pi _ (fun _ _ => dense_full_polytopes _)) _ C
  intro D hD
  choose x hx using fun i => (hD i trivial).2
  let F (i : Fin m) := D i + pointBody (-x i)
  have pf (i) : IsPolytope (F i) := (IsPolytope.add (hD i trivial).1 (isPolytope_pointBody _))
  have center (i) : (0 : Space (m+1)) ∈ interior (F i : Set _) := by
    dsimp only [F]
    rw [add_comm (D i) (pointBody (-x i))]
    simpa using mem_interior_body_add (pointBody (-x i)) (D i) (x := -x i) rfl (hx i)
  obtain ⟨μ,hm⟩ := hp F pf center
  have rep := isMixedAreaMeasure_of_centered_tests μ hm
  exact ⟨μ,rep.1,fun K => (rep.2 K).trans (congrArg (fun a : ℝ => ((m+1 : ℕ) : ℝ)*a)
    (mixedVolume_translate_references K D (fun i => -x i)))⟩
end AFEquality
end
end

section
noncomputable section
namespace AFEquality
open Set MeasureTheory Metric
open scoped Pointwise Topology RealInnerProductSpace
variable {m : ℕ}
theorem continuous_body_dilation (K : Body m) : Continuous fun r : ℝ ↦ r • K := by
  obtain ⟨M,hM,hbound⟩ := K.isBounded.exists_pos_norm_le
  have hdist (s t : ℝ) (x : Space m) (hx : x ∈ K) :
      dist (s • x) (t • x) ≤ M * dist s t := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (hbound x hx) dist_nonneg).trans_eq (mul_comm _ _)
  have hLip : LipschitzWith ⟨M,hM.le⟩ (fun r : ℝ ↦ r • K) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    apply hausdorffDist_le_of_mem_dist (mul_nonneg hM.le dist_nonneg)
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨t • x, smul_mem_smul_set hx, hdist s t x hx⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨s • x, smul_mem_smul_set hx, (hdist t s x hx).trans_eq (by rw [dist_comm t s])⟩
  exact hLip.continuous
theorem intervalIntegrable_projectedFace_pencil (K P : Body (m+1)) (u : Sphere (m+1))
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    IntervalIntegrable (fun r : ℝ ↦ bodyVolume (projectedFace (K+r • P) u)) volume s t := by
  have hc : Continuous (fun r : ℝ ↦ bodyVolume (projectedFace K u+r • projectedFace P u)) :=
    (continuous_bodyVolume m).comp ((continuous_body_add m).comp
      (continuous_const.prodMk (continuous_body_dilation (projectedFace P u))))
  apply ContinuousOn.intervalIntegrable_of_Icc hst
  apply hc.continuousOn.congr
  intro r hr
  change bodyVolume (projectedFace (K+r • P) u) = bodyVolume (projectedFace K u+r • projectedFace P u)
  rw [projectedFace_add,projectedFace_smul P u (hs.trans_le hr.1)]
theorem facet_pencil_volume_increment_fixedNormals {A K P : Body (m+1)}
    (hA : IsPolytope A) (hK : IsPolytope K) (hP : IsPolytope P)
    (hK₀ : (0 : Space (m+1)) ∈ interior (K : Set _))
    (hP₀ : (0 : Space (m+1)) ∈ interior (P : Set _))
    (hAK : faceRefines A K) (hAP : faceRefines A P) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    bodyVolume (K+t • P) - bodyVolume (K+s • P) =
      ∑ u ∈ polytopeNormals A hA, h P u.val * ∫ r in s..t, bodyVolume (projectedFace (K+r • P) u) := by
  classical
  obtain ⟨p,hp,hinc⟩ := facet_pencil_volume_increment hK hP hK₀ hP₀
  rw [hinc s t hs hst]
  apply sum_faces_eq_sum_polytopeNormals (hK.add hP) hA p hp
    (fun u ↦ h P u.val * ∫ r in s..t, bodyVolume (projectedFace (K+r • P) u))
  intro u hn
  have hex : ∃ r ∈ Ioo s t, bodyVolume (projectedFace (K+r • P) u) ≠ 0 := by
    by_contra! hall
    have hz : (∫ r in s..t, bodyVolume (projectedFace (K+r • P) u)) = ∫ _ in s..t, (0 : ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le hst (fun {r} hr ↦ hall r hr)
    exact hn (by simp [hz])
  obtain ⟨r,hr,ha⟩ := hex
  have hr₀ := hs.trans hr.1
  refine ⟨K+r • P,?_,?_,hAK.add (hAP.smul hr₀.le),ha⟩
  · apply interior_mono (s := (K : Set (Space (m+1)))) _ hK₀
    intro x hx
    exact ⟨x,hx,r • (0 : Space (m+1)),smul_mem_smul_set (interior_subset hP₀),by simp⟩
  · intro u v he
    exact (exposedFace_pencil_eq_iff K P u v hr₀).mpr he
theorem facet_pencil_volume_increment_fixedNormals_subtype {A K P : Body (m+1)}
    (hA : IsPolytope A) (hK : IsPolytope K) (hP : IsPolytope P)
    (hK₀ : (0 : Space (m+1)) ∈ interior (K : Set _))
    (hP₀ : (0 : Space (m+1)) ∈ interior (P : Set _))
    (hAK : faceRefines A K) (hAP : faceRefines A P) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    bodyVolume (K+t • P) - bodyVolume (K+s • P) = ∑ u : polytopeNormals A hA,
      h P u.val.val * ∫ r in s..t, bodyVolume (projectedFace (K+r • P) u.val) := by
  rw [Finset.sum_coe_sort (polytopeNormals A hA)
    (fun u ↦ h P u.val * ∫ r in s..t, bodyVolume (projectedFace (K+r • P) u))]
  exact facet_pencil_volume_increment_fixedNormals hA hK hP hK₀ hP₀ hAK hAP hs hst
theorem facet_pencil_volume_increment_integral_sum {A K P : Body (m+1)}
    (hA : IsPolytope A) (hK : IsPolytope K) (hP : IsPolytope P)
    (hK₀ : (0 : Space (m+1)) ∈ interior (K : Set _))
    (hP₀ : (0 : Space (m+1)) ∈ interior (P : Set _))
    (hAK : faceRefines A K) (hAP : faceRefines A P) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    bodyVolume (K+t • P) - bodyVolume (K+s • P) =
      ∫ r in s..t, ∑ u ∈ polytopeNormals A hA, h P u.val * bodyVolume (projectedFace (K+r • P) u) := by
  rw [facet_pencil_volume_increment_fixedNormals hA hK hP hK₀ hP₀ hAK hAP hs hst,
    intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul]
  · exact fun u _ ↦ (intervalIntegrable_projectedFace_pencil K P u hs hst).const_mul _
end AFEquality
end
end

section
noncomputable section
namespace AFEquality
open Set MeasureTheory
open scoped RealInnerProductSpace
private def pole (s : ℝ) (hs : |s| = 1) : Sphere 1 :=
  ⟨EuclideanSpace.single 0 s, mem_sphere_zero_iff_norm.mpr (by simpa using hs)⟩
def positivePole : Sphere 1 := pole 1 (by norm_num)
def negativePole : Sphere 1 := pole (-1) (by norm_num)
private theorem positive_inner (x : Space 1) : ⟪positivePole.val, x⟫ = x 0 := by
  simp [positivePole, pole, EuclideanSpace.inner_single_left]
private theorem negative_inner (x : Space 1) : ⟪negativePole.val, x⟫ = -x 0 := by
  simp [negativePole, pole, EuclideanSpace.inner_single_left]
theorem bodyVolume_line (K : Body 1) :
    bodyVolume K = sphereSupport K positivePole + sphereSupport K negativePole := by
  let e := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  let a := -h K negativePole.val
  let b := h K positivePole.val
  obtain ⟨x,hx⟩ := exposedFace_nonempty K negativePole.val
  obtain ⟨y,hy⟩ := exposedFace_nonempty K positivePole.val
  have hx' : e x = a := by
    change x 0 = -h K negativePole.val
    have hh := hx.2
    rw [negative_inner] at hh
    linarith
  have hy' : e y = b := by
    change y 0 = h K positivePole.val
    simpa only [positive_inner] using hy.2
  have hle (z : Space 1) (hz : z ∈ K) : e z ∈ Icc a b := by
    have h₁ : ⟪negativePole.val,z⟫ ≤ h K negativePole.val := le_support K (innerSL ℝ negativePole.val) hz
    have h₂ : ⟪positivePole.val,z⟫ ≤ h K positivePole.val := le_support K (innerSL ℝ positivePole.val) hz
    rw [negative_inner] at h₁
    rw [positive_inner] at h₂
    exact ⟨by change -h K negativePole.val ≤ z 0; linarith, h₂⟩
  have hab := (hle x hx.1).2
  rw [hx'] at hab
  let f : Space 1 →ₗ[ℝ] ℝ := EuclideanSpace.projₗ (0 : Fin 1)
  have hconv : Convex ℝ (e '' (K : Set (Space 1))) := K.convex.linear_image f
  have hset : e '' (K : Set (Space 1)) = Icc a b := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact hle z hz
    · rw [← segment_eq_Icc hab]
      exact hconv.segment_subset ⟨x,hx.1,hx'⟩ ⟨y,hy.1,hy'⟩
  have hv := he.symm.measure_preimage_equiv (K : Set _)
  rw [e.preimage_symm, hset, Real.volume_Icc] at hv
  change (volume (K : Set (Space 1))).toReal = _
  rw [← hv, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  change b - (-h K negativePole.val) = b + h K negativePole.val
  ring
def lineAreaMeasure : Measure (Sphere 1) :=
  Measure.dirac positivePole + Measure.dirac negativePole
theorem lineAreaMeasure_represents (C : Fin 0 → Body 1) : IsMixedAreaMeasure C lineAreaMeasure := by
  refine ⟨(inferInstance : IsFiniteMeasure (Measure.dirac positivePole + Measure.dirac negativePole)),
    fun K => ?_⟩
  have he : Fin.cons K C = fun _ : Fin 1 => K := funext (fun j =>
    Fin.cases rfl (fun i => i.elim0) j)
  rw [he, mixedVolume_self, bodyVolume_line]
  simp [lineAreaMeasure, integral_add_measure, integrable_dirac]
end AFEquality
end
end

section
noncomputable section
open Set MeasureTheory
open scoped Pointwise NNReal
namespace AFEquality
private theorem sum_isPolytope {ι : Type*} {n : ℕ} (I : Finset ι) (C : ι → Body n)
    (hc : ∀ i, IsPolytope (C i)) : IsPolytope (∑ i ∈ I, C i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isPolytope_pointBody (0 : Space n)
  | insert i I hi ih => rw [Finset.sum_insert hi]; exact (hc i).add ih
private theorem zero_mem_sum {ι : Type*} {n : ℕ} (I : Finset ι) (C : ι → Body n)
    (hc : ∀ i, (0 : Space n) ∈ C i) : (0 : Space n) ∈ ∑ i ∈ I, C i := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact rfl
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact ⟨0,hc i,0,ih,zero_add 0⟩
private theorem centered_add_right {n : ℕ} (K L : Body n) (hK : (0 : Space n) ∈ K)
    (hL : (0 : Space n) ∈ interior (L : Set _)) :
    (0 : Space n) ∈ interior ((K+L : Body n) : Set _) := by
  simpa using mem_interior_body_add K L hK hL
private theorem succ_smul_body {n : ℕ} (P : Body n) {t : ℝ} (ht : 0 ≤ t) :
    (t+1) • P = t • P + P := by
  let a : ℝ≥0 := ⟨t, ht⟩
  change (a+1) • P = a • P + P
  exact (add_smul a (1 : ℝ≥0) P).trans (congrArg (fun X => a • P + X) (one_smul ℝ≥0 P))
private theorem polarized_pencil {m : ℕ}
    (lower : ∀ D : Fin m → Body (m+1), ∃ μ : Measure (Sphere (m+1)), IsMixedAreaMeasure D μ)
    (Q P : Body (m+2)) (C : Fin (m+1) → Body (m+2))
    (hq : IsPolytope Q) (hp : IsPolytope P) (hc : ∀ i, IsPolytope (C i))
    (q₀ : (0 : Space (m+2)) ∈ interior (Q : Set _))
    (p₀ : (0 : Space (m+2)) ∈ interior (P : Set _))
    (c₀ : ∀ i, (0 : Space (m+2)) ∈ C i) :
    let M := (Q+P) + ∑ i, C i
    let hm := (hq.add hp).add (sum_isPolytope Finset.univ C hc)
    ((m+2).factorial : ℝ) * mixedVolume (Fin.cons P C) =
      ((m+1).factorial : ℝ) * ∑ u ∈ polytopeNormals M hm,
        h P u.val * mixedVolume (fun j => projectedFace (C j) u) := by
  classical
  dsimp only
  let M := (Q+P) + ∑ i, C i
  have hm : IsPolytope M := (hq.add hp).add (sum_isPolytope Finset.univ C hc)
  let U := polytopeNormals M hm
  have rQP : faceRefines M (Q+P) := faceRefines.left (Q+P) (∑ i, C i)
  have rQ := rQP.trans (faceRefines.left Q P)
  have rP := rQP.trans (faceRefines.right Q P)
  have rC (i) : faceRefines M (C i) :=
    (faceRefines.right (Q+P) _).trans (faceRefines.summand Finset.univ C (Finset.mem_univ i))
  let D := {K : Body (m+2) | IsPolytope K ∧ (0 : Space (m+2)) ∈ interior (K : Set _) ∧ faceRefines M K}
  apply remove_auxiliary_base (Q+P) P C
  intro t ht
  have hts : t ≤ t+1 := by linarith
  let π (u : U) (K : Body (m+2)) := projectedFace K u.val
  have K₀ : t • Q ∈ D := ⟨hq.smul t, smul_body_centered _ q₀ ht, rQ.smul ht.le⟩
  have step : ∀ B ∈ D, ∀ A ∈ List.ofFn C, B+A ∈ D := by
    rintro B ⟨bpoly,bc,br⟩ A ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    have cen := centered_add_right _ _ (c₀ i) bc
    rw [add_comm (C i) B] at cen
    exact ⟨bpoly.add (hc i), cen, br.add (rC i)⟩
  have eq := (volumeDifferences_shell P t (t+1) D (fun u : U => h P u.val.val) π
    (fun u K A => projectedFace_add K A u.val)
    (fun B _ u => intervalIntegrable_projectedFace_pencil B P u.val ht hts)
    (fun B hB => facet_pencil_volume_increment_fixedNormals_subtype hm hB.1 hp hB.2.1 p₀
      hB.2.2 rP ht hts) (List.ofFn C) step (t • Q) K₀).2
  have value (u : U) :
      (∫ r in t..t+1, volumeDifferences ((List.ofFn C).map (π u)) (π u (t • Q+r • P))) =
        ((m+1).factorial : ℝ) * mixedVolume (fun j => projectedFace (C j) u.val) := by
    obtain ⟨μ,area⟩ := lower (π u ∘ Fin.tail C)
    have H := integrated_projected_differences (C 0) (Fin.tail C) (π u) area
      (fun r => π u (t • Q+r • P)) t (t+1)
    rw [show t+1-t=1 by ring,one_mul] at H
    have ev : Fin.cons (π u (C 0)) (π u ∘ Fin.tail C) =
        (fun j => projectedFace (C j) u.val) :=
      Fin.cons_self_tail (fun j => projectedFace (C j) u.val)
    rw [ev] at H
    rw [List.ofFn_succ (f := C)]
    exact H
  simp_rw [value] at eq
  rw [succ_smul_body P ht.le, ← add_assoc (t • Q) (t • P) P, ← smul_add t Q P] at eq
  rw [eq, Finset.mul_sum]
  rw [Finset.sum_coe_sort U (fun u => h P u.val *
    (((m+1).factorial : ℝ) * mixedVolume (fun j => projectedFace (C j) u)))]
  exact Finset.sum_congr rfl (fun _ _ => by ring)
theorem sum_eq_of_common_support {ι : Type*} [DecidableEq ι] (S T : Finset ι)
    (f : ι → ℝ) (hs : ∀ i, f i ≠ 0 → i ∈ S) (ht : ∀ i, f i ≠ 0 → i ∈ T) :
    ∑ i ∈ S, f i = ∑ i ∈ T, f i := by
  calc _ = ∑ i ∈ S ∩ T, f i := (Finset.sum_subset Finset.inter_subset_left (by
         intro i his hn
         by_contra h
         exact hn (Finset.mem_inter.mpr ⟨his,ht i h⟩))).symm
       _ = _ := Finset.sum_subset Finset.inter_subset_right (by
         intro i hit hn
         by_contra h
         exact hn (Finset.mem_inter.mpr ⟨hs i h,hit⟩))
theorem centered_polytopal_facet_formula {m : ℕ}
    (lower : ∀ D : Fin m → Body (m+1), ∃ μ : Measure (Sphere (m+1)), IsMixedAreaMeasure D μ)
    (C : Fin (m+1) → Body (m+2)) (hc : ∀ i, IsPolytope (C i))
    (c₀ : ∀ i, (0 : Space (m+2)) ∈ C i) :
    ∃ S : Finset (Sphere (m+2)),
      (∀ u, 0 ≤ mixedVolume (fun i => projectedFace (C i) u)) ∧
      (∀ u, mixedVolume (fun i => projectedFace (C i) u) ≠ 0 → u ∈ S) ∧
      ∀ P : Body (m+2), IsPolytope P → (0 : Space (m+2)) ∈ interior (P : Set _) →
        ∑ u ∈ S, h P u.val * mixedVolume (fun i => projectedFace (C i) u) =
          ((m+2 : ℕ) : ℝ) * mixedVolume (Fin.cons P C) := by
  classical
  obtain ⟨Q,hq,q₀⟩ := exists_centered_polytope (m+2)
  let sumC := ∑ i, C i
  have hC : IsPolytope sumC := sum_isPolytope Finset.univ C hc
  have hC₀ : (0 : Space (m+2)) ∈ sumC := zero_mem_sum Finset.univ C c₀
  let S := polytopeNormals (Q+sumC) (hq.add hC)
  let W (u : Sphere (m+2)) := mixedVolume (fun i => projectedFace (C i) u)
  have supp (B : Body (m+2)) (hB : IsPolytope B) (b₀ : (0 : Space (m+2)) ∈ interior (B : Set _))
      (u : Sphere (m+2)) (hw : W u ≠ 0) : u ∈ polytopeNormals (B+sumC) (hB.add hC) := by
    apply mixed_face_weight_supported B C (hB.add hC) _ u hw
    simpa only [add_comm sumC B] using centered_add_right sumC B hC₀ b₀
  refine ⟨S, fun u => ?_, supp Q hq q₀, fun P hp p₀ => ?_⟩
  · let E (i : Fin (m+1)) := projectedFace (C i) u
    obtain ⟨μ,area⟩ := lower (Fin.tail E)
    have hh := mixedVolume_nonneg_of_area area (E 0)
    rw [Fin.cons_self_tail E] at hh
    exact hh
  · have hb := polarized_pencil lower Q P C hq hp hc q₀ p₀ c₀
    let T := polytopeNormals ((Q+P)+sumC) ((hq.add hp).add hC)
    let f (u : Sphere (m+2)) := h P u.val * W u
    have he : ∑ u ∈ S, f u = ∑ u ∈ T, f u :=
      sum_eq_of_common_support S T f
        (fun u hu => supp Q hq q₀ u (right_ne_zero_of_mul hu))
        (fun u hu => supp (Q+P) (hq.add hp) (centered_add_right _ _ (interior_subset q₀) p₀)
          u (right_ne_zero_of_mul hu))
    change ∑ u ∈ S, f u = _
    change ((m+2).factorial : ℝ) * _ = ((m+1).factorial : ℝ) * ∑ u ∈ T, f u at hb
    rw [he]
    have fac : ((m+1).factorial : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ fac
    rw [← hb, Nat.factorial_succ, Nat.cast_mul]
    ring
theorem existsUnique_mixedAreaMeasure (m : ℕ) (C : Fin m → Body (m+1)) :
    ∃! μ : Measure (Sphere (m+1)), IsMixedAreaMeasure C μ := by
  induction m with
  | zero =>
    have h := lineAreaMeasure_represents C
    exact ⟨lineAreaMeasure,h,fun _ hν => hν.unique h⟩
  | succ m ih =>
    apply existsUnique_area_of_centered_polytope_formula _ C
    intro D hd d₀
    obtain ⟨S,hn,_,formula⟩ := centered_polytopal_facet_formula
      (fun E => (ih E).exists) D hd (fun i => interior_subset (d₀ i))
    obtain ⟨μ,hμ⟩ := finiteMeasure_of_face_weights S
      (fun u => mixedVolume (fun j => projectedFace (D j) u)) (fun u _ => hn u)
    exact ⟨μ,fun P hp p₀ => (hμ P).trans (formula P hp p₀)⟩
def mixedAreaMeasure {m : ℕ} (C : Fin m → Body (m+1)) : FiniteMeasure (Sphere (m+1)) :=
  let H := (existsUnique_mixedAreaMeasure m C).exists
  ⟨H.choose, H.choose_spec.1⟩
theorem mixedAreaMeasure_represents {m : ℕ} (C : Fin m → Body (m+1)) :
    IsMixedAreaMeasure C (mixedAreaMeasure C) :=
  (existsUnique_mixedAreaMeasure m C).exists.choose_spec
end AFEquality
end
end

section
noncomputable section
namespace AFEquality
open Set
open scoped RealInnerProductSpace
variable {m : ℕ}
def rotateNormal (u : Sphere (m+1)) : Space (m+1) ≃ₗᵢ[ℝ] Space (m+1) :=
  Submodule.reflection (ℝ ∙ (u.val - EuclideanSpace.single 0 (1 : ℝ)))ᗮ
theorem rotateNormal_self (u : Sphere (m+1)) :
    rotateNormal u u.val = EuclideanSpace.single 0 (1 : ℝ) := by
  apply Submodule.reflection_sub
  simp
def normalCoordinates (u : Sphere (m+1)) : Space (m+1) →ₗ[ℝ] (ℝ × Space m) where
  toFun x := ((rotateNormal u x) 0,
    WithLp.toLp 2 (fun j ↦ (rotateNormal u x) ((0 : Fin (m+1)).succAbove j)))
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl
theorem normalCoordinates_fst (u : Sphere (m+1)) (x : Space (m+1)) :
    (normalCoordinates u x).1 = ⟪u.val,x⟫ := by
  rw [← (rotateNormal u).inner_map_map u.val x, rotateNormal_self, EuclideanSpace.inner_single_left]
  simp [normalCoordinates]
def tangentCoordinates (u : Sphere (m+1)) : Space (m+1) →ₗ[ℝ] Space m :=
  (LinearMap.snd ℝ ℝ (Space m)).comp (normalCoordinates u)
theorem coe_projectedFace_eq_image_tangentCoordinates (K : Body (m+1)) (u : Sphere (m+1)) :
    (projectedFace K u : Set (Space m)) = tangentCoordinates u '' exposedFace K u.val := rfl
theorem tangentCoordinates_inner (u : Sphere (m+1)) (v x : Space (m+1)) :
    ⟪tangentCoordinates u v,tangentCoordinates u x⟫ = ⟪v,x⟫ - ⟪u.val,v⟫ * ⟪u.val,x⟫ := by
  have split : ⟪rotateNormal u v,rotateNormal u x⟫ =
      (normalCoordinates u v).1 * (normalCoordinates u x).1 +
        ⟪tangentCoordinates u v,tangentCoordinates u x⟫ := by
    rw [PiLp.inner_apply, Fin.sum_univ_succAbove _ (0 : Fin (m+1)),PiLp.inner_apply]
    change ⟪(rotateNormal u v) 0,(rotateNormal u x) 0⟫ +
      (∑ j : Fin m, ⟪(rotateNormal u v) ((0 : Fin (m+1)).succAbove j),
        (rotateNormal u x) ((0 : Fin (m+1)).succAbove j)⟫) = _
    rw [Real.inner_apply ((rotateNormal u v) 0) ((rotateNormal u x) 0)]
    rfl
  rw [(rotateNormal u).inner_map_map,normalCoordinates_fst,normalCoordinates_fst] at split
  linarith
end AFEquality
end
end

section
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace AFEquality
theorem projectedFace_pointBody {n : ℕ} (x : Space (n+1)) (u : Sphere (n+1)) :
    projectedFace (pointBody x) u = pointBody (tangentCoordinates u x) := by
  have face : exposedFace (pointBody x) u.val = {x} := by
    ext y
    change (y ∈ ({x} : Set _) ∧ _) ↔ y ∈ ({x} : Set _)
    simp only [mem_singleton_iff, h_point]
    exact ⟨And.left, fun h => ⟨h, h ▸ rfl⟩⟩
  apply SetLike.coe_injective
  change tangentCoordinates u '' exposedFace (pointBody x) u.val = {tangentCoordinates u x}
  rw [face, Set.image_singleton]
private theorem mixedVolume_translated_tuple {m : ℕ} (D : Fin (m+1) → Body (m+1))
    (v : Fin (m+1) → Space (m+1)) :
    mixedVolume (fun i => D i + pointBody (v i)) = mixedVolume D := by
  let F := fun i => D i + pointBody (v i)
  change mixedVolume F = _
  rw [← Fin.cons_self_tail F]
  change mixedVolume (Fin.cons (D 0 + pointBody (v 0))
    (fun j => Fin.tail D j + pointBody (Fin.tail v j))) = _
  rw [mixedVolume_translate_first, mixedVolume_translate_references, Fin.cons_self_tail]
theorem mixed_face_weight_translate {m : ℕ} (C : Fin (m+1) → Body (m+2))
    (v : Fin (m+1) → Space (m+2)) (u : Sphere (m+2)) :
    mixedVolume (fun i => projectedFace (C i + pointBody (v i)) u) =
      mixedVolume (fun i => projectedFace (C i) u) := by
  simp_rw [projectedFace_add, projectedFace_pointBody]
  exact mixedVolume_translated_tuple _ _
theorem polytopal_face_weights_all_tests {m : ℕ} (C : Fin (m+1) → Body (m+2))
    (hc : ∀ i, IsPolytope (C i)) :
    ∃ S : Finset (Sphere (m+2)),
      (∀ u, 0 ≤ mixedVolume (fun i => projectedFace (C i) u)) ∧
      (∀ u, mixedVolume (fun i => projectedFace (C i) u) ≠ 0 → u ∈ S) ∧
      ∀ P : Body (m+2),
        ∑ u ∈ S, h P u.val * mixedVolume (fun i => projectedFace (C i) u) =
          ((m+2 : ℕ) : ℝ) * mixedVolume (Fin.cons P C) := by
  classical
  choose x hx using fun i => (C i).nonempty
  let D := fun i => C i + pointBody (-x i)
  have hD (i) : IsPolytope (D i) := (hc i).add (isPolytope_pointBody _)
  have cen (i) : (0 : Space (m+2)) ∈ D i := by
    exact ⟨x i, hx i, -x i, rfl, add_neg_cancel _⟩
  obtain ⟨S,hn,hs,formula⟩ := centered_polytopal_facet_formula
    (fun E => (existsUnique_mixedAreaMeasure m E).exists) D hD cen
  let W := fun u : Sphere (m+2) => mixedVolume (fun i => projectedFace (C i) u)
  have w (u : Sphere (m+2)) : mixedVolume (fun i => projectedFace (D i) u) = W u :=
    mixed_face_weight_translate C (fun i => -x i) u
  simp_rw [w] at hs hn formula
  obtain ⟨μ,hμ⟩ := finiteMeasure_of_face_weights S W (fun u _ => hn u)
  have area : IsMixedAreaMeasure C μ := by
    apply isMixedAreaMeasure_of_centered_tests
    intro P hp p₀
    rw [hμ P, formula P hp p₀]
    exact congrArg (fun a : ℝ => ((m+2 : ℕ) : ℝ) * a)
      (mixedVolume_translate_references P C (fun i => -x i))
  exact ⟨S,hn,hs,fun P => (hμ P).symm.trans (area.2 P)⟩
end AFEquality
end
end

section
noncomputable section
namespace AFEquality.FacetMatrix
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
theorem faceRefines_pointBody {n : ℕ} (K : Body n) (x : Space n) :
    faceRefines K (pointBody x) := by
  have face (v : Space n) : exposedFace (pointBody x) v = {x} := by
    ext y
    change (y ∈ ({x} : Set _) ∧ _) ↔ y ∈ ({x} : Set _)
    exact ⟨And.left,fun h => ⟨h,by rw [show y = x from h,h_point]⟩⟩
  intro v w _
  rw [face,face]
private theorem boundary_of_exposed {n : ℕ} (K : Body n) (v x : Space n)
    (hpos : 0 < h K v) (hx : x ∈ exposedFace K v) : x ∈ frontier (K : Set _) := by
  refine ⟨subset_closure hx.1, ?_⟩
  intro hi
  have H : Continuous (fun t : ℝ => t • x) := by fun_prop
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝[>] 1) (𝓝 x) := by
    simpa using ((H.tendsto 1).mono_left (show 𝓝[>] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds))
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t := self_mem_nhdsWithin
  obtain ⟨t,ht1,htx⟩ := (ev.and (ht.eventually (mem_interior_iff_mem_nhds.mp hi))).exists
  have hle := le_support K (innerSL ℝ v) htx
  change ⟪v,t • x⟫ ≤ h K v at hle
  rw [real_inner_smul_right,hx.2] at hle
  linarith [mul_lt_mul_of_pos_right ht1 hpos]
theorem positive_facet_normal_in_range {n : ℕ} {ι : Type*} [Fintype ι]
    (K : Body (n+1)) (u : ι → Sphere (n+1)) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion (fun i => (u i).val) b)
    (h0 : (0 : Space (n+1)) ∈ interior (K : Set _)) (v : Sphere (n+1))
    (hv : exposedFaceArea K v ≠ 0) : ∃ i, u i = v ∧ h K (u i).val = b i := by
  classical
  let T := {i : ι // h K (u i).val = b i}
  let P := facePyramid (exposedFace K v.val)
  let Q := fun i : T => facePyramid (exposedFace K (u i).val)
  have pos (w : Sphere (n+1)) : 0 < h K w.val :=
    support_pos_of_zero_mem_interior h0 (fun h => by simpa [h] using mem_sphere_zero_iff_norm.mp w.property)
  have cover : P ⊆ ⋃ i : T, P ∩ Q i := by
    intro y hy
    obtain ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩ := hy
    have ex : ∃ i, ⟪(u i).val,x⟫ = b i := by
      by_contra! hall
      apply (boundary_of_exposed K v.val x (pos v) hx).2
      rw [he]
      apply mem_interior_iff_mem_nhds.mpr
      apply eventually_all.2
      intro i
      have strict : ⟪(u i).val,x⟫ < b i :=
        lt_of_le_of_ne ((he ▸ hx.1 : x ∈ supportRegion (fun i => (u i).val) b) i) (hall i)
      have H : ∀ᶠ y in 𝓝 x, ⟪(u i).val,y⟫ < b i :=
        (isOpen_lt (show Continuous (fun y => ⟪(u i).val,y⟫) by fun_prop) continuous_const).mem_nhds strict
      exact H.mono fun _ hy => hy.le
    obtain ⟨i,hi⟩ := ex
    have hp : h K (u i).val = b i := le_antisymm
      ((support_le K _).mpr fun z hz => (he ▸ hz : z ∈ supportRegion (fun i => (u i).val) b) i)
      (hi ▸ le_support K (innerSL ℝ (u i).val) hx.1)
    refine mem_iUnion.mpr ⟨⟨i,hp⟩, ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩, ?_⟩
    exact ⟨⟨t,x⟩,⟨ht,⟨hx.1,hi.trans hp.symm⟩⟩,rfl⟩
  by_contra hbad
  have null (i : T) : volume (P ∩ Q i) = 0 :=
    aeDisjoint_facePyramids (pos v) (pos (u i)) fun eq =>
      hbad ⟨i,(unitNormal_eq_of_face_area_ne_zero K h0 eq hv).symm,i.property⟩
  have zero := measure_mono_null cover (measure_iUnion_null null)
  have hh := volume_facePyramid_eq_support_mul_area K v (pos v)
  change volume P = 0 at zero
  change volume.real P = _ at hh
  rw [measureReal_def,zero,ENNReal.toReal_zero] at hh
  exact (div_ne_zero (mul_ne_zero (pos v).ne' hv) (by positivity)) hh.symm
end AFEquality.FacetMatrix
end
end

section
noncomputable section
namespace AFEquality.FacetMatrix
open Set
open scoped Pointwise RealInnerProductSpace
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem mixedVolume_on_support_chart (K : Body (m+2)) (u : ι → Sphere (m+2)) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion (fun i => (u i).val) b)
    (h0 : (0 : Space (m+2)) ∈ interior (K : Set _)) (hu : Function.Injective u)
    (simple : ∀ x ∈ (K : Set (Space (m+2))).extremePoints ℝ,
      Function.Injective (fun y : Space (m+2) => fun i : activeSet (fun i => (u i).val) b x => ⟪(u i).val,y⟫))
    (C : Fin (m+1) → Body (m+2)) (hc : ∀ i, IsPolytope (C i)) (href : ∀ i, faceRefines K (C i))
    (P : Body (m+2)) :
    ∑ i, h P (u i).val * mixedVolume (fun j => projectedFace (C j) (u i)) =
      ((m+2 : ℕ) : ℝ) * mixedVolume (Fin.cons P C) := by
  classical
  let W := fun v : Sphere (m+2) => mixedVolume (fun j => projectedFace (C j) v)
  let f := fun v : Sphere (m+2) => h P v.val * W v
  let S := ∑ j, C j
  obtain ⟨x,hx⟩ := S.nonempty
  let B := K + (S + pointBody (-x))
  have cen : (0 : Space (m+2)) ∈ interior (B : Set _) := by
    have hS : (0 : Space (m+2)) ∈ S + pointBody (-x) := ⟨x,hx,-x,rfl,add_neg_cancel _⟩
    simpa [B,add_comm K] using mem_interior_body_add (S + pointBody (-x)) K hS h0
  have refB : faceRefines K B := (faceRefines.refl K).add
    ((faceRefines.sum Finset.univ C (fun j _ => href j)).add (faceRefines_pointBody K (-x)))
  have capture (v : Sphere (m+2)) (hv : W v ≠ 0) : v ∈ Finset.univ.image u := by
    have pos : exposedFaceArea B v ≠ 0 := by
      intro hz
      apply hv
      apply mixedVolume_eq_zero_of_sum_null
      have hle := bodyVolume_le_add (projectedFace S v) (projectedFace (K+pointBody (-x)) v)
      have eq : S+(K+pointBody (-x)) = B := by dsimp only [B]; abel
      rw [← projectedFace_add,eq,projectedFace_volume B v,hz] at hle
      change bodyVolume (∑ j, projectedFace (C j) v) = 0
      rw [← projectedFace_sum]
      exact hle.antisymm ENNReal.toReal_nonneg
    obtain ⟨j,hj,_⟩ := positive_facet_normal_in_range B u _ (supportRegion_of_coarser_fan K B _ b he simple refB) cen v pos
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
  obtain ⟨U,_,support,formula⟩ := polytopal_face_weights_all_tests C hc
  change ∑ i, f (u i) = _
  rw [← Finset.sum_image (f := f) (s := Finset.univ) (g := u) (fun _ _ _ _ h => hu h)]
  exact (sum_eq_of_common_support _ _ f
    (fun v hv => capture v (fun hw => hv (by simp [f,hw]))) (fun v hv => support v (fun hw => hv (by simp [f,W,hw])))).trans (formula P)
end AFEquality.FacetMatrix
end
end

section
noncomputable section
namespace AFEquality
open MeasureTheory Filter
open scoped Topology NNReal
variable {k : ℕ} {C : Fin k → Body (k+2)}
private theorem test_integrable (T : Body (k+2)) (μ : Measure (Sphere (k+2))) [IsFiniteMeasure μ] :
    Integrable (sphereSupport T) μ :=
  (sphereSupport T).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem afVolume_perturb {L : Body (k+2)} {μ : Measure (Sphere (k+2))}
    (hμ : IsMixedAreaMeasure (Fin.cons L C) μ) (K T : Body (k+2)) {t : ℝ} (ht : 0 ≤ t) :
    afVolume (K+t • T) L C = afVolume K L C + t * afVolume T L C := by
  letI := hμ.1
  have hf (u : Sphere (k+2)) : sphereSupport (K+t • T) u =
      sphereSupport K u + t * sphereSupport T u := by
    change h (K+t • T) _ = _
    rw [h_add, h_smul ht]
    rfl
  have hh := hμ.2 (K+t • T)
  simp_rw [hf] at hh
  rw [integral_add (test_integrable K μ) ((test_integrable T μ).const_mul _),
    integral_const_mul, hμ.2 K, hμ.2 T] at hh
  have hd : 0 < ((k+2 : ℕ) : ℝ) := by positivity
  change ((k+2 : ℕ) : ℝ) * afVolume K L C + t * (((k+2 : ℕ) : ℝ) * afVolume T L C) =
    ((k+2 : ℕ) : ℝ) * afVolume (K+t • T) L C at hh
  apply mul_left_cancel₀ hd.ne'
  linear_combination -hh
theorem afVolume_nonneg_of_measure {L : Body (k+2)} {μ : Measure (Sphere (k+2))}
    (hμ : IsMixedAreaMeasure (Fin.cons L C) μ) (K : Body (k+2)) : 0 ≤ afVolume K L C := by
  obtain ⟨x,hx⟩ := K.nonempty
  let P := K + pointBody (-x)
  have hzero : (0 : Space (k+2)) ∈ P := by
    exact ⟨x,hx,-x,rfl,add_neg_cancel x⟩
  have hn (u : Sphere (k+2)) : 0 ≤ sphereSupport P u := by
    simpa [sphereSupport, h] using le_support P (innerSL ℝ u.val) hzero
  have hpos := integral_nonneg (μ := μ) (f := fun u => sphereSupport P u) hn
  rw [hμ.2] at hpos
  change 0 ≤ ((k+2 : ℕ) : ℝ) * afVolume (K+pointBody (-x)) L C at hpos
  rw [afVolume_translate] at hpos
  exact nonneg_of_mul_nonneg_right hpos (by positivity)
private theorem slope {b c : ℝ} (hs : ∀ t : ℝ, 0 < t → 0 ≤ t*b + t^2*c) : 0 ≤ b := by
  apply le_of_tendsto_of_tendsto (f := fun _ : ℝ => 0) (g := fun t : ℝ => b+t*c)
    (b := 𝓝[>] (0 : ℝ)) tendsto_const_nhds
  · have hc : Continuous fun t : ℝ => b+t*c := by fun_prop
    simpa using (hc.continuousAt (x := 0)).continuousWithinAt.tendsto
  · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
    apply nonneg_of_mul_nonneg_right (a := t) _ ht
    nlinarith only [hs t ht]
private theorem tangent {p q r x y z : ℝ} (he : q^2 = p*r)
    (h : ∀ t : ℝ, 0 < t → (p+2*t*x+t^2*z)*r ≤ (q+t*y)^2) :
    x*r ≤ q*y := by
  have hs : 0 ≤ 2*(q*y-x*r) := by
    apply slope (c := y^2-z*r)
    intro t ht
    nlinarith only [h t ht, he]
  linarith
theorem equality_iff_proportional_measure
    (μ : Body (k+2) → Measure (Sphere (k+2)))
    (area : ∀ L, IsMixedAreaMeasure (Fin.cons L C) (μ L))
    (af : ∀ K L, afVolume K K C * afVolume L L C ≤ afVolume K L C ^ 2)
    (K L : Body (k+2)) (hp : 0 < afVolume K L C) :
    AFEqualityCase K L C ↔ ∃ a : ℝ≥0, 0 < a ∧ μ K = a • μ L := by
  let V := fun P Q => afVolume P Q C
  have symm (P Q) : V P Q = V Q P := afVolume_comm ..
  have lin (P Q T) {t : ℝ} (ht : 0 ≤ t) : V (P+t • T) Q = V P Q + t*V T Q :=
    afVolume_perturb (area Q) P T ht
  have swap (P Q T) {t : ℝ} (ht : 0 ≤ t) : V P (Q+t • T) = V P Q + t*V P T := by
    rw [symm, lin _ _ _ ht, symm Q P, symm T P]
  have step (P Q T) (he : V P Q ^ 2 = V P P * V Q Q) : V T P * V Q Q ≤ V P Q * V T Q := by
    apply tangent (z := V T T) he
    intro t ht
    have hh : V (P+t • T) (P+t • T) * V Q Q ≤ V (P+t • T) Q ^ 2 := af _ _
    rw [lin _ _ _ ht.le, lin _ _ _ ht.le, swap _ _ _ ht.le, swap _ _ _ ht.le, symm P T] at hh
    linarith only [hh]
  constructor
  · intro he
    change V K L ^ 2 = V K K * V L L at he
    have hq : 0 < V K L := hp
    have hr : 0 < V L L := by
      have hn : 0 ≤ V L L := afVolume_nonneg_of_measure (area L) L
      by_contra! h
      have hh := le_antisymm h hn
      rw [hh, mul_zero] at he
      nlinarith
    let a : ℝ≥0 := ⟨V K L / V L L, (div_pos hq hr).le⟩
    refine ⟨a, div_pos hq hr, ?_⟩
    letI := (area K).1
    letI := (area L).1
    apply measure_ext_support
    intro T
    rw [integral_smul_nnreal_measure, (area K).2, (area L).2]
    have h₁ := step K L T he
    have he' : V L K ^ 2 = V L L * V K K := by rw [symm L K, mul_comm, he]
    have h₂ := step L K T he'
    rw [symm L K] at h₂
    have h₃ := mul_le_mul_of_nonneg_right h₂ hr.le
    have hh : V K L * (V K L * V T L) ≤ V K L * (V T K * V L L) := by
      calc
        V K L * (V K L * V T L) = (V T L * V K K) * V L L := by
          linear_combination (V T L) * he
        _ ≤ _ := by simpa only [mul_assoc] using h₃
    have heq := le_antisymm h₁ (le_of_mul_le_mul_left hh hq)
    change ((k+2 : ℕ) : ℝ) * V T K = (V K L / V L L) * (((k+2 : ℕ) : ℝ) * V T L)
    field_simp
    exact heq
  · rintro ⟨a, -, ha⟩
    have ht (T) : V T K = (a:ℝ)*V T L := by
      have hh := (area K).2 T
      rw [ha, integral_smul_nnreal_measure, (area L).2] at hh
      apply mul_left_cancel₀ (show ((k+2 : ℕ) : ℝ) ≠ 0 by positivity)
      change (a:ℝ)*(((k+2 : ℕ) : ℝ)*V T L) = ((k+2 : ℕ) : ℝ)*V T K at hh
      linear_combination -hh
    change V K L ^ 2 = V K K * V L L
    rw [ht K]
    have hl := ht L
    rw [symm L K] at hl
    linear_combination V K L * hl
end AFEquality
end
end

section
noncomputable section
namespace AFEquality
open MeasureTheory
open scoped NNReal
variable {k : ℕ} {C : Fin k → Body (k+2)}
theorem afVolume_add_of_measure {L : Body (k+2)} {μ : Measure (Sphere (k+2))}
    (hμ : IsMixedAreaMeasure (Fin.cons L C) μ) (P Q : Body (k+2)) :
    afVolume (P+Q) L C = afVolume P L C + afVolume Q L C := by
  simpa using afVolume_perturb hμ P Q (t := 1) zero_le_one
theorem zero_area_of_ball_pairing {L : Body (k+2)} {μ : Measure (Sphere (k+2))}
    (hμ : IsMixedAreaMeasure (Fin.cons L C) μ) (he : afVolume (ballBody _) L C = 0) :
    μ = 0 := by
  letI := hμ.1
  have hh := hμ.2 (ballBody _)
  have hB (u : Sphere (k+2)) : sphereSupport (ballBody _) u = 1 := h_unitBall u
  simp_rw [hB] at hh
  change _ = ((k+2 : ℕ) : ℝ) * afVolume (ballBody _) L C at hh
  rw [he,mul_zero,integral_const] at hh
  apply Measure.measure_univ_eq_zero.mp
  have hz : (μ Set.univ).toReal = 0 := by simpa [measureReal_def] using hh
  exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top μ Set.univ)
theorem degeneratePair_equal_measures (μ : Body (k+2) → Measure (Sphere (k+2)))
    (area : ∀ P, IsMixedAreaMeasure (Fin.cons P C) (μ P))
    (af : ∀ P Q, afVolume P P C * afVolume Q Q C ≤ afVolume P Q C ^ 2)
    {M N : Body (k+2)} (hd : DegeneratePair C M N) : μ M = μ N := by
  let B := ballBody (k+2)
  let V := fun P Q => afVolume P Q C
  have comm (P Q) : V P Q = V Q P := afVolume_comm ..
  have add₁ (P Q T) : V (P+Q) T = V P T + V Q T :=
    afVolume_add_of_measure (area T) P Q
  have add₂ (P Q T) : V P (Q+T) = V P Q + V P T := by
    rw [comm, add₁, comm Q, comm T]
  have nn (P Q) : 0 ≤ V P Q := afVolume_nonneg_of_measure (area Q) P
  have hmn : V M N = 0 := hd.2.1
  have hc : V M B = V N B := hd.2.2
  have hb : V B M = V B N := (comm B M).trans (hc.trans (comm N B))
  rcases (nn B M).eq_or_lt with hz | hp
  · rw [zero_area_of_ball_pairing (area M) hz.symm,
      zero_area_of_ball_pairing (area N) (hz.trans hb).symm]
  let s := V B B + 2*V B M
  have hs : 0 < s := by dsimp [s]; linarith [nn B B]
  have cross : V (B+M) (B+N) = s := by
    rw [add₁, add₂, add₂, hmn, comm M B, ← hb]
    dsimp [s]
    ring
  have left : V (B+M) (B+M) = s+V M M := by
    rw [add₁, add₂, add₂, comm M B]
    dsimp [s]
    ring
  have right : V (B+N) (B+N) = s+V N N := by
    rw [add₁, add₂, add₂, comm N B, ← hb]
    dsimp [s]
    ring
  have haf : V (B+M) (B+M) * V (B+N) (B+N) ≤ V (B+M) (B+N)^2 := af _ _
  rw [cross,left,right] at haf
  have zeroSum : V M M + V N N ≤ 0 := by
    apply le_of_mul_le_mul_left (a := s) _ hs
    nlinarith only [haf, mul_nonneg (nn M M) (nn N N)]
  have hm : V M M = 0 := by linarith [nn M M, nn N N]
  have hn : V N N = 0 := by linarith [nn M M, nn N N]
  have e : AFEqualityCase (B+M) (B+N) C := by
    change V (B+M) (B+N)^2 = V (B+M) (B+M) * V (B+N) (B+N)
    rw [cross,left,right,hm,hn]
    ring
  obtain ⟨a,-,ha⟩ := (equality_iff_proportional_measure μ area af (B+M) (B+N)
    (show 0 < V (B+M) (B+N) by rwa [cross])).mp e
  have pair (T) : V T (B+M) = (a:ℝ) * V T (B+N) := by
    have he := (area (B+M)).2 T
    rw [ha, integral_smul_nnreal_measure, (area (B+N)).2] at he
    apply mul_left_cancel₀ (show ((k+2 : ℕ) : ℝ) ≠ 0 by positivity)
    change (a:ℝ)*(((k+2 : ℕ) : ℝ)*V T (B+N)) = ((k+2 : ℕ) : ℝ)*V T (B+M) at he
    linear_combination -he
  have sb := pair B
  rw [add₂,add₂,← hb] at sb
  have ha1 : (a:ℝ) = 1 := by
    apply mul_right_cancel₀ (show V B B + V B M ≠ 0 by linarith [nn B B])
    simpa only [one_mul] using sb.symm
  letI := (area M).1
  letI := (area N).1
  apply measure_ext_support
  intro T
  rw [(area M).2, (area N).2]
  have hh := pair T
  rw [ha1,one_mul,add₂,add₂] at hh
  exact congrArg (fun z : ℝ => ((k+2 : ℕ) : ℝ)*z) (add_left_cancel hh)
end AFEquality
end
end

section
noncomputable section
namespace AFEquality
namespace FacetMatrix
open Matrix WithLp
open scoped Matrix BigOperators RealInnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def ridgeMatrix (w cosine : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => w i j - if i = j then ∑ k, w i k * cosine i k else 0
theorem ridgeMatrix_mulVec (w cosine : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    (ridgeMatrix w cosine *ᵥ x) i = ∑ j, w i j * (x j - cosine i j * x i) := by
  change (∑ j, (w i j - if i = j then ∑ k, w i k * cosine i k else 0) * x j) = _
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, zero_mul]
  congr 1
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intros
  ring
theorem ridgeMatrix_isSymm {w : Matrix ι ι ℝ} (hs : w.IsSymm) (cosine : Matrix ι ι ℝ) :
    (ridgeMatrix w cosine).IsSymm := by
  apply IsSymm.ext
  intro i j
  by_cases hij : i = j
  · subst j; rfl
  · simp [ridgeMatrix, hij, Ne.symm hij, hs.apply i j]
theorem ridgeMatrix_offdiag {w : Matrix ι ι ℝ} (hw : ∀ i j, i ≠ j → 0 ≤ w i j)
    (cosine : Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j) : 0 ≤ ridgeMatrix w cosine i j := by
  simpa only [ridgeMatrix, if_neg hij, sub_zero] using hw i j hij
theorem ridgeMatrix_connected {w : Matrix ι ι ℝ}
    (hc : ∀ i j, Relation.ReflTransGen (fun i j => i ≠ j ∧ 0 < w i j) i j)
    (cosine : Matrix ι ι ℝ) (i j : ι) :
    Relation.ReflTransGen (fun i j => 0 < ridgeMatrix w cosine i j) i j := by
  induction hc i j with
  | refl => exact .refl
  | tail _ hj ih => exact ih.tail (by simpa only [ridgeMatrix, if_neg hj.1, sub_zero] using hj.2)
omit [DecidableEq ι] in
private theorem form_comm {A : Matrix ι ι ℝ} (hs : A.IsSymm) (x y : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  simpa only [hs.eq] using dotProduct_transpose_mulVec A x y
omit [DecidableEq ι] in
theorem reverse_cauchy_schwarz {A : Matrix ι ι ℝ} (hs : A.IsSymm) (p : ι → ℝ)
    (hneg : ∀ z, p ⬝ᵥ z = 0 → z ⬝ᵥ (A *ᵥ z) ≤ 0) (x y : ι → ℝ)
    (hy : 0 ≤ y ⬝ᵥ (A *ᵥ y)) :
    (x ⬝ᵥ (A *ᵥ x)) * (y ⬝ᵥ (A *ᵥ y)) ≤ (x ⬝ᵥ (A *ᵥ y)) ^ 2 := by
  rcases hy.eq_or_lt with he | hp
  · rw [← he, mul_zero]; positivity
  have ha : p ⬝ᵥ y ≠ 0 := fun h => hp.not_ge (hneg y h)
  let a := p ⬝ᵥ y
  let b := p ⬝ᵥ x
  let z := a • x - b • y
  have hz : p ⬝ᵥ z = 0 := by simp only [z, dotProduct_sub, dotProduct_smul, smul_eq_mul, a, b]; ring
  have hQ := hneg z hz
  simp only [z, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, form_comm hs y x] at hQ
  have hscaled : a ^ 2 * ((x ⬝ᵥ (A *ᵥ x)) * (y ⬝ᵥ (A *ᵥ y)) - (x ⬝ᵥ (A *ᵥ y)) ^ 2) ≤ 0 := by
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg hQ hy,
      sq_nonneg (b * (y ⬝ᵥ (A *ᵥ y)) - a * (x ⬝ᵥ (A *ᵥ y)))]
  by_contra! hbad
  exact (mul_pos (sq_pos_of_ne_zero ha) (sub_pos.mpr hbad)).not_ge hscaled
omit [DecidableEq ι] in
theorem dirichlet_identity {A : Matrix ι ι ℝ} (hs : A.IsSymm) (p t : ι → ℝ)
    (hp : A *ᵥ p = p) :
    ∑ i, ∑ j, A i j * p i * p j * (t i - t j)^2 =
      2 * ((p * t) ⬝ᵥ (p * t) - (p * t) ⬝ᵥ (A *ᵥ (p * t))) := by
  have row (i : ι) : ∑ j, A i j * p j = p i := congrFun hp i
  have hdiag : ∑ i, ∑ j, A i j * p i * p j * t i ^ 2 = (p * t) ⬝ᵥ (p * t) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = (p i * t i) * (p i * t i)
    calc
      _ = (p i * t i ^ 2) * ∑ j, A i j * p j := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      _ = _ := by rw [row]; ring
  have hcol : ∑ i, ∑ j, A i j * p i * p j * t j ^ 2 = (p * t) ⬝ᵥ (p * t) := by
    rw [Finset.sum_comm, ← hdiag]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs.apply]; ring
  have hcross : ∑ i, ∑ j, A i j * p i * p j * t i * t j = (p * t) ⬝ᵥ (A *ᵥ (p * t)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = (p i * t i) * ∑ j, A i j * (p j * t j)
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  calc
    _ = (∑ i, ∑ j, A i j * p i * p j * t i ^ 2) + (∑ i, ∑ j, A i j * p i * p j * t j ^ 2) - 2 * (∑ i, ∑ j, A i j * p i * p j * t i * t j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by rw [hdiag, hcol, hcross]; ring
theorem perron_bound_and_rigidity [Nonempty ι] {A : Matrix ι ι ℝ} (hs : A.IsSymm)
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < A i j) i j)
    (p : ι → ℝ) (hpos : ∀ i, 0 < p i) (hp : A *ᵥ p = p) (x : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ x ∧ (x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ x → ∃ c : ℝ, x = c • p) := by
  classical
  let t := fun i => x i / p i
  have he : p * t = x := by ext i; exact mul_div_cancel₀ _ (hpos i).ne'
  have h := dirichlet_identity hs p t hp
  rw [he] at h
  let W := fun i j => A i j * p i * p j * (t i - t j)^2
  have hW (i j : ι) : 0 ≤ W i j := by
    by_cases hij : i = j
    · simp [W, hij]
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hoff i j hij) (hpos i).le) (hpos j).le) (sq_nonneg _)
  have hw : 0 ≤ ∑ i, ∑ j, W i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hW i j
  change ∑ i, ∑ j, W i j = _ at h
  constructor
  · linarith
  intro heq
  have hz : ∑ i, ∑ j, W i j = 0 := by rw [h, heq]; ring
  have edge (i j : ι) (hij : 0 < A i j) : t i = t j := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hW i j)).mp hz i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hW i j)).mp hi j (Finset.mem_univ j)
    change A i j * p i * p j * (t i - t j)^2 = 0 at hj
    have hd := (mul_eq_zero.mp hj).resolve_left (mul_pos (mul_pos hij (hpos i)) (hpos j)).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hd)
  let o : ι := Classical.choice inferInstance
  have constant (i : ι) : t o = t i := by
    induction hconn o i with
    | refl => rfl
    | tail _ hi ih => exact ih.trans (edge _ _ hi)
  refine ⟨t o, funext fun i => ?_⟩
  change x i = t o * p i
  rw [constant i]
  exact (div_mul_cancel₀ _ (hpos i).ne').symm
omit [DecidableEq ι] in
theorem sum_local_inequalities (weight diagonal mixed lower : ι → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hd : ∀ i, 0 < diagonal i)
    (hlocal : ∀ i, lower i * diagonal i ≤ mixed i ^ 2) :
    (∑ i, weight i * lower i) ≤ ∑ i, weight i / diagonal i * mixed i ^ 2 := by
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ weight i * (mixed i ^ 2 / diagonal i) := mul_le_mul_of_nonneg_left ((le_div_iff₀ (hd i)).2 (hlocal i)) (hw i)
    _ = _ := by ring
omit [DecidableEq ι] in
private theorem real_inner_dot (u v : EuclideanSpace ℝ ι) :
    ⟪u, v⟫ = (⇑u ⬝ᵥ ⇑v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
theorem nonpos_on_perron_orthogonal [Nonempty ι] {A : Matrix ι ι ℝ} (hs : A.IsSymm)
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < A i j) i j)
    (p : ι → ℝ) (hpos : ∀ i, 0 < p i) (hp : A *ᵥ p = p)
    (hbochner : ∀ v, v ⬝ᵥ (A *ᵥ v) ≤ (A *ᵥ v) ⬝ᵥ (A *ᵥ v))
    (x : ι → ℝ) (hx : p ⬝ᵥ x = 0) : x ⬝ᵥ (A *ᵥ x) ≤ 0 := by
  classical
  let hA : A.IsHermitian := isHermitian_iff_isSymm.mpr hs
  let b := hA.eigenvectorBasis
  have hspectral := b.sum_inner_mul_inner (toLp 2 x) (toLp 2 (A *ᵥ x))
  simp only [real_inner_dot] at hspectral
  change (∑ i, (x ⬝ᵥ ⇑(b i)) * (⇑(b i) ⬝ᵥ (A *ᵥ x))) = x ⬝ᵥ (A *ᵥ x) at hspectral
  rw [← hspectral]
  apply Finset.sum_nonpos
  intro i _
  let e : ι → ℝ := b i
  let l := hA.eigenvalues i
  have he : A *ᵥ e = l • e := hA.mulVec_eigenvectorBasis i
  have hunit : e ⬝ᵥ e = 1 := by
    change ⇑(b i) ⬝ᵥ ⇑(b i) = 1
    rw [← real_inner_dot, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  have term : e ⬝ᵥ (A *ᵥ x) = l * (x ⬝ᵥ e) := by
    rw [form_comm hs e x, he, dotProduct_smul, smul_eq_mul]
  change (x ⬝ᵥ e) * (e ⬝ᵥ (A *ᵥ x)) ≤ 0
  rw [term]
  by_cases hl : l ≤ 0
  · nlinarith only [mul_nonpos_of_nonpos_of_nonneg hl (sq_nonneg (x ⬝ᵥ e))]
  have hpf := perron_bound_and_rigidity hs hoff hconn p hpos hp e
  have hupper := hpf.1
  have hlower := hbochner e
  simp only [he, dotProduct_smul, smul_dotProduct, smul_eq_mul, hunit, mul_one] at hupper hlower
  have hlone : l = 1 := by
    by_contra hn
    have ht := mul_pos (lt_of_not_ge hl) (sub_pos.mpr (lt_of_le_of_ne hupper hn))
    nlinarith only [ht, hlower]
  have heq : e ⬝ᵥ (A *ᵥ e) = e ⬝ᵥ e := by rw [he, hlone, one_smul]
  obtain ⟨c, hc⟩ := hpf.2 heq
  have hz : x ⬝ᵥ e = 0 := by rw [hc, dotProduct_smul, dotProduct_comm x p, hx, smul_zero]
  rw [hz, zero_mul]
theorem alexandrov_fenchel [Nonempty ι] {A : Matrix ι ι ℝ} (hs : A.IsSymm)
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < A i j) i j)
    (p : ι → ℝ) (hpos : ∀ i, 0 < p i) (hp : A *ᵥ p = p)
    (hbochner : ∀ v, v ⬝ᵥ (A *ᵥ v) ≤ (A *ᵥ v) ⬝ᵥ (A *ᵥ v))
    (x y : ι → ℝ) (hy : 0 ≤ y ⬝ᵥ (A *ᵥ y)) :
    (x ⬝ᵥ (A *ᵥ x)) * (y ⬝ᵥ (A *ᵥ y)) ≤ (x ⬝ᵥ (A *ᵥ y)) ^ 2 :=
  reverse_cauchy_schwarz hs p (nonpos_on_perron_orthogonal hs hoff hconn p hpos hp hbochner) x y hy
theorem alexandrov_fenchel_of_facet_induction [Nonempty ι] {M : Matrix ι ι ℝ}
    (hs : M.IsSymm) (hoff : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < M i j) i j)
    (h : ι → ℝ) (hh : ∀ i, 0 < h i) (hfacet : ∀ i, 0 < (M *ᵥ h) i)
    (localDiagonal : (ι → ℝ) → ι → ℝ)
    (hdecomp : ∀ v, v ⬝ᵥ (M *ᵥ v) = ∑ i, h i * localDiagonal v i)
    (hlower : ∀ v i, localDiagonal v i * (M *ᵥ h) i ≤ ((M *ᵥ v) i)^2)
    (x y : ι → ℝ) (hy : 0 ≤ y ⬝ᵥ (M *ᵥ y)) :
    (x ⬝ᵥ (M *ᵥ x)) * (y ⬝ᵥ (M *ᵥ y)) ≤ (x ⬝ᵥ (M *ᵥ y))^2 := by
  classical
  let d := fun i => Real.sqrt (h i / (M *ᵥ h) i)
  have hd (i) : 0 < d i := Real.sqrt_pos.2 (div_pos (hh i) (hfacet i))
  have hd2 (i) : d i ^ 2 = h i / (M *ᵥ h) i := Real.sq_sqrt (div_pos (hh i) (hfacet i)).le
  let A : Matrix ι ι ℝ := fun i j => d i * M i j * d j
  have hAs : A.IsSymm := by
    apply IsSymm.ext
    intro i j
    change d j * M j i * d i = d i * M i j * d j
    rw [hs.apply]; ring
  have hAo (i j) (hij : i ≠ j) : 0 ≤ A i j :=
    mul_nonneg (mul_nonneg (hd i).le (hoff i j hij)) (hd j).le
  have hAc (i j) : Relation.ReflTransGen (fun i j => 0 < A i j) i j := by
    induction hconn i j with
    | refl => exact .refl
    | tail _ hj ih => exact ih.tail (mul_pos (mul_pos (hd _) hj) (hd _))
  have hAact (v : ι → ℝ) (i) : (A *ᵥ v) i = d i * (M *ᵥ (d * v)) i := by
    change (∑ j, d i * M i j * d j * v j) = d i * ∑ j, M i j * (d j * v j)
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  have hform (v w : ι → ℝ) : v ⬝ᵥ (A *ᵥ w) = (d * v) ⬝ᵥ (M *ᵥ (d * w)) := by
    apply Finset.sum_congr rfl
    intro i _
    change v i * (A *ᵥ w) i = (d i * v i) * (M *ᵥ (d * w)) i
    rw [hAact]; ring
  have hcancel (v : ι → ℝ) : d * (v / d) = v := by ext i; exact mul_div_cancel₀ _ (hd i).ne'
  have hp : A *ᵥ (h / d) = h / d := by
    ext i
    rw [hAact, hcancel]
    change d i * (M *ᵥ h) i = h i / d i
    apply (eq_div_iff (hd i).ne').2
    calc
      _ = d i ^ 2 * (M *ᵥ h) i := by ring
      _ = _ := by rw [hd2, div_mul_cancel₀ _ (hfacet i).ne']
  have hboch (v : ι → ℝ) : v ⬝ᵥ (A *ᵥ v) ≤ (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
    rw [hform, hdecomp]
    refine (sum_local_inequalities h (M *ᵥ h) (M *ᵥ (d * v)) (localDiagonal (d * v))
      (fun i => (hh i).le) hfacet (hlower (d * v))).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [← hd2, hAact]; ring
  have hresult := alexandrov_fenchel hAs hAo hAc (h / d) (fun i => div_pos (hh i) (hd i)) hp hboch
    (x / d) (y / d) (by rw [hform, hcancel]; exact hy)
  simpa only [hform, hcancel] using hresult
end FacetMatrix
end AFEquality
end
end

section
noncomputable section
namespace AFEquality.FacetMatrix
open Matrix
open scoped Matrix
variable {ι X : Type*} [Fintype ι] [DecidableEq ι]
theorem isSymm_of_signed_support (M : Matrix ι ι ℝ) (s : X → ι → ℝ) (H : X)
    (realize : ∀ v : ι → ℝ, ∃ P : X, ∃ t : ℝ, v = s P - t • s H)
    (comm : ∀ P Q, s P ⬝ᵥ (M *ᵥ s Q) = s Q ⬝ᵥ (M *ᵥ s P)) : M.IsSymm := by
  classical
  have symmetric (v w : ι → ℝ) : v ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ (M *ᵥ v) := by
    obtain ⟨P,t,rfl⟩ := realize v
    obtain ⟨Q,r,rfl⟩ := realize w
    simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    rw [comm P Q,comm H Q,comm P H]
    ring
  apply IsSymm.ext
  intro i j
  simpa only [Matrix.mulVec_single_one, single_dotProduct, one_mul,Matrix.col_apply] using
    symmetric (Pi.single j 1) (Pi.single i 1)
theorem quadratic_of_signed_chart (M : Matrix ι ι ℝ) (s : X → ι → ℝ) (H : X)
    (F : ι → X → X → ℝ) (h : ι → ℝ)
    (comm : ∀ P Q, s P ⬝ᵥ (M *ᵥ s Q) = s Q ⬝ᵥ (M *ᵥ s P))
    (expand : ∀ P Q, s P ⬝ᵥ (M *ᵥ s Q) = ∑ i, h i * F i P Q)
    (v : ι → ℝ) (P : X) (t : ℝ) (signed : v = s P - t • s H) :
    v ⬝ᵥ (M *ᵥ v) = ∑ i, h i * (F i P P - 2*t*F i P H + t^2*F i H H) := by
  subst v
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul,smul_eq_mul]
  rw [comm H P]
  simp only [expand,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)
end AFEquality.FacetMatrix
end
end

section
noncomputable section
namespace AFEquality.FacetMatrix
open Matrix Set
open scoped Matrix RealInnerProductSpace NNReal
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
def facetRow (H : Body (m+3)) (D : Fin m → Body (m+3)) (u : Sphere (m+3))
    (P : Body (m+3)) : ℝ :=
  afVolume (projectedFace P u) (projectedFace H u) (fun i => projectedFace (D i) u) / (m+3 : ℝ)
theorem facetRow_add (H : Body (m+3)) (D : Fin m → Body (m+3)) (u : Sphere (m+3))
    (P Q : Body (m+3)) : facetRow H D u (P+Q) = facetRow H D u P + facetRow H D u Q := by
  unfold facetRow
  rw [projectedFace_add,afVolume_add_of_measure (mixedAreaMeasure_represents _) _ _,add_div]
theorem facetRow_zero (H : Body (m+3)) (D : Fin m → Body (m+3)) (u : Sphere (m+3)) :
    facetRow H D u 0 = 0 := by
  have eq := facetRow_add H D u 0 0
  rw [zero_add] at eq
  linarith
theorem facetRow_smul (H : Body (m+3)) (D : Fin m → Body (m+3)) (u : Sphere (m+3))
    (c : ℝ) (hc : 0 ≤ c) (P : Body (m+3)) : facetRow H D u (c • P) = c * facetRow H D u P := by
  rcases hc.eq_or_lt with h|h
  · subst c
    rw [show (0 : ℝ) • P = 0 from SetLike.ext' (Set.zero_smul_set P.nonempty),facetRow_zero,zero_mul]
  let C := fun i => projectedFace (D i) u
  let V := fun P => afVolume P (projectedFace H u) C
  have val : V 0 = 0 := by
    have H' := afVolume_add_of_measure (mixedAreaMeasure_represents (Fin.cons (projectedFace H u) C)) 0 0
    rw [zero_add] at H'
    change V 0 = V 0 + V 0 at H'
    linarith
  have eq := afVolume_perturb (mixedAreaMeasure_represents (Fin.cons (projectedFace H u) C)) 0 (projectedFace P u) h.le
  rw [zero_add] at eq
  change V (c • projectedFace P u) = V 0 + c * V (projectedFace P u) at eq
  rw [val,zero_add] at eq
  unfold facetRow
  rw [projectedFace_smul P u h]
  change V (c • projectedFace P u) / _ = c * (V (projectedFace P u) / _)
  rw [eq,mul_div_assoc]
theorem mixed_pairing_from_rows (K H : Body (m+3)) (D : Fin m → Body (m+3))
    (u : ι → Sphere (m+3)) (b : ι → ℝ) (he : (K : Set _) = supportRegion (fun i => (u i).val) b)
    (h0 : (0 : Space (m+3)) ∈ interior (K : Set _)) (hu : Function.Injective u)
    (simple : ∀ x ∈ (K : Set (Space (m+3))).extremePoints ℝ,
      Function.Injective (fun y : Space (m+3) => fun i : activeSet (fun i => (u i).val) b x => ⟪(u i).val,y⟫))
    (polyH : IsPolytope H) (polyD : ∀ i, IsPolytope (D i)) (refH : faceRefines K H)
    (refD : ∀ i, faceRefines K (D i)) (P Q : Body (m+3)) (polyQ : IsPolytope Q) (refQ : faceRefines K Q) :
    ∑ i, h P (u i).val * facetRow H D (u i) Q = afVolume P Q (Fin.cons H D) := by
  let C : Fin (m+2) → Body (m+3) := Fin.cons Q (Fin.cons H D)
  have hc (j) : IsPolytope (C j) := Fin.cases polyQ (fun k => Fin.cases polyH polyD k) j
  have hr (j) : faceRefines K (C j) := Fin.cases refQ (fun k => Fin.cases refH refD k) j
  have hC := mixedVolume_on_support_chart K u b he h0 hu simple C hc hr P
  have cv (i) : mixedVolume (fun j => projectedFace (C j) (u i)) =
      afVolume (projectedFace Q (u i)) (projectedFace H (u i)) (fun j => projectedFace (D j) (u i)) := by
    apply congrArg mixedVolume
    funext j
    exact Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) j
  simp_rw [cv] at hC
  unfold facetRow
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div,hC]
  push_cast
  field_simp [afVolume,C,show (m+3 : ℝ) ≠ 0 by positivity]
  change (_ : ℝ) * mixedVolume (Fin.cons P C) = _ * mixedVolume (Fin.cons P C)
  ring
def supportMatrix (K H : Body (m+3)) (D : Fin m → Body (m+3)) (u : ι → Sphere (m+3))
    (X : ι → Body (m+3)) (a : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => facetRow H D (u i) (X j) - a j * facetRow H D (u i) K
theorem supportMatrix_mulVec (K H : Body (m+3)) (D : Fin m → Body (m+3))
    (u : ι → Sphere (m+3)) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion (fun i => (u i).val) b)
    (simple : ∀ x ∈ (K : Set (Space (m+3))).extremePoints ℝ,
      Function.Injective (fun y : Space (m+3) => fun i : activeSet (fun i => (u i).val) b x => ⟪(u i).val,y⟫))
    (X : ι → Body (m+3)) (a : ι → ℝ) (ha : ∀ j, 0 ≤ a j) (refX : ∀ i, faceRefines K (X i))
    (coord : ∀ j i, h K (u i).val = b i → h (X j) (u i).val = (if i=j then 1 else 0) + a j * b i)
    (Q : Body (m+3)) (refQ : faceRefines K Q) (i : ι) :
    ((supportMatrix K H D u X a) *ᵥ (fun i => h Q (u i).val)) i = facetRow H D (u i) Q := by
  have eq := value_from_support_basis K (fun i => (u i).val) b he simple X a ha refX coord
    (facetRow H D (u i)) (facetRow_zero H D (u i)) (facetRow_add H D (u i)) (facetRow_smul H D (u i)) Q refQ
  simpa only [supportMatrix,Matrix.mulVec,dotProduct,mul_comm] using eq.symm
end AFEquality.FacetMatrix
end
end

section
noncomputable section
namespace AFEquality.FacetMatrix
open Set Filter
open scoped Topology RealInnerProductSpace
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem exists_relative_interior_point (K : Body m) (u : ι → Space m) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion u b)
    (simple : ∀ x ∈ (K : Set (Space m)).extremePoints ℝ,
      Function.Surjective (fun y : Space m => fun i : activeSet u b x => ⟪u i,y⟫))
    (i : ι) (tight : h K (u i) = b i) :
    ∃ y : Space m, ⟪u i,y⟫ = b i ∧ ∀ j, j ≠ i → ⟪u j,y⟫ < b j := by
  classical
  have F := isExposed_exposedFace K (u i)
  obtain ⟨x,hx⟩ := (F.isCompact K.isCompact).extremePoints_nonempty (exposedFace_nonempty K (u i))
  let I := activeSet u b x
  have xi := hx.1.2.trans tight
  obtain ⟨d,hd⟩ := simple x (F.isExtreme.extremePoints_subset_extremePoints hx)
    (fun j : I => if j.val=i then 0 else -1)
  have active (j : ι) (hj : ⟪u j,x⟫ = b j) :
      ⟪u j,d⟫ = (if j=i then 0 else -1) :=
    congrFun hd ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  have ev (j : ι) : ∀ᶠ t : ℝ in 𝓝[>] 0, j ≠ i → ⟪u j,x+t • d⟫ < b j := by
    by_cases hj : ⟪u j,x⟫ = b j
    · filter_upwards [self_mem_nhdsWithin] with t ht hji
      rw [inner_add_right,real_inner_smul_right,hj,active j hj,if_neg hji]
      change 0 < t at ht
      linarith
    · have lt : ⟪u j,x⟫ < b j := lt_of_le_of_ne ((he ▸ hx.1.1 : x ∈ supportRegion u b) j) hj
      have eh : ∀ᶠ t : ℝ in 𝓝 0, ⟪u j,x+t • d⟫ < b j :=
        (isOpen_lt (show Continuous (fun t : ℝ => ⟪u j,x+t • d⟫) by fun_prop) continuous_const).mem_nhds
          (show (0:ℝ) ∈ _ by simpa using lt)
      have eh' : ∀ᶠ t : ℝ in 𝓝[>] 0, ⟪u j,x+t • d⟫ < b j := nhdsWithin_le_nhds eh
      exact eh'.mono fun _ ht _ => ht
  obtain ⟨t,ht⟩ := (eventually_all.2 ev).exists
  exact ⟨x+t • d, by rw [inner_add_right,real_inner_smul_right,xi,active i xi,if_pos rfl,mul_zero,add_zero],ht⟩
theorem projectedFace_interior_of_simple (K : Body (m+1)) (u : ι → Sphere (m+1)) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion (fun j => (u j).val) b)
    (simple : ∀ x ∈ (K : Set (Space (m+1))).extremePoints ℝ,
      Function.Surjective (fun y : Space (m+1) => fun i : activeSet (fun j => (u j).val) b x => ⟪(u i).val,y⟫))
    (i : ι) (tight : h K (u i).val = b i) :
    (interior (projectedFace K (u i) : Set (Space m))).Nonempty := by
  obtain ⟨x,xi,strict⟩ := exists_relative_interior_point K _ b he simple i tight
  let J : Space m →ₗ[ℝ] Space (m+1) :=
    { toFun := fun z => WithLp.toLp 2 (Fin.cons 0 (fun k => z k))
      map_add' := fun z w => by ext k; refine Fin.cases ?_ (fun j => ?_) k <;> simp
      map_smul' := fun c z => by ext k; refine Fin.cases ?_ (fun j => ?_) k <;> simp }
  let L := (rotateNormal (u i)).symm.toLinearEquiv.toLinearMap.comp J
  have first (z : Space m) : ⟪(u i).val,L z⟫ = 0 := by
    rw [← normalCoordinates_fst]
    change ((rotateNormal (u i)) ((rotateNormal (u i)).symm (J z))) 0 = 0
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have last (z : Space m) : tangentCoordinates (u i) (L z) = z := by
    change WithLp.toLp 2 (fun k => ((rotateNormal (u i)) ((rotateNormal (u i)).symm (J z))) (Fin.succAbove 0 k)) = z
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext k
    simp [J,Fin.zero_succAbove]
  let z := tangentCoordinates (u i) x
  let Y := fun w : Space m => x + L (w-z)
  have cY : Continuous Y := continuous_const.add (L.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
  have base : Y z = x := by simp [Y]
  have ev (j : ι) : ∀ᶠ w in 𝓝 z, ⟪(u j).val,Y w⟫ ≤ b j := by
    by_cases hj : j=i
    · subst j
      exact Eventually.of_forall fun w => by dsimp [Y]; rw [inner_add_right, first,add_zero,xi]
    · have start : ⟪(u j).val,Y z⟫ < b j := base ▸ strict j hj
      have eh : ∀ᶠ w in 𝓝 z, ⟪(u j).val,Y w⟫ < b j :=
        (isOpen_lt (show Continuous (fun w => ⟪(u j).val,Y w⟫) from continuous_const.inner cY) continuous_const).mem_nhds start
      exact eh.mono fun _ hw => le_of_lt hw
  refine ⟨z,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [eventually_all.2 ev] with w hw
  rw [coe_projectedFace_eq_image_tangentCoordinates]
  have mem : Y w ∈ (K : Set _) := by rw [he]; exact hw
  refine ⟨Y w,⟨mem,?_⟩,?_⟩
  · dsimp only [Y]
    rw [inner_add_right,first,add_zero,xi,tight]
  · dsimp only [Y]
    rw [map_add,last]
    change z+(w-z)=w
    abel
end AFEquality.FacetMatrix
end
end

section
noncomputable section
namespace AFEquality
open Set MeasureTheory Metric
open scoped RealInnerProductSpace
variable {n : ℕ}
def shiftedSupports (n : ℕ) : Set C(Sphere n, ℝ) :=
  {f | ∃ (K : Body n) (R : ℝ), f = sphereSupport K - ContinuousMap.const _ R}
theorem dense_shiftedSupports (n : ℕ) : Dense (shiftedSupports n) := by
  rw [Metric.dense_iff]
  intro f ε hε
  have he : 0 < ε/2 := by positivity
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) _ he
  let M := ‖f‖
  let A := 4*M/δ^2
  let R := M+A
  have hM : 0 ≤ M := norm_nonneg _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hR (v : Sphere n) : A ≤ R+f v := by
    have hv : -M ≤ f v := f.neg_norm_le_apply v
    dsimp only [R]
    linarith
  let p := fun v : Sphere n => (R+f v) • v.val
  let S := insert 0 (range p)
  have hp : Continuous p := (continuous_const.add f.continuous).smul continuous_subtype_val
  have hc : IsCompact S := (isCompact_range hp).insert _
  let K : Body n := ⟨closure (convexHull ℝ S), (convex_convexHull _ _).closure,
    isCompact_iff_totallyBounded_isComplete.mpr
      ⟨(totallyBounded_convexHull.mpr hc.totallyBounded).closure,isClosed_closure.isComplete⟩,
    ⟨0,subset_closure (subset_convexHull ℝ S (mem_insert _ _))⟩⟩
  have hu (u : Sphere n) : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have lower (u : Sphere n) : R+f u ≤ h K u.val := by
    have hi := le_support K (innerSL ℝ u.val) (x := p u)
      (subset_closure (subset_convexHull ℝ S (mem_insert_of_mem _ (mem_range_self u))))
    change ⟪u.val,(R+f u) • u.val⟫ ≤ _ at hi
    simpa only [h, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] using hi
  have upper (u : Sphere n) : h K u.val ≤ R+f u+ε/2 := by
    let l := innerSL ℝ u.val
    let b := R+f u+ε/2
    apply (support_le K l).mpr
    change closure (convexHull ℝ S) ⊆ {x | l x ≤ b}
    apply closure_minimal _ (isClosed_le l.continuous continuous_const)
    apply convexHull_min _ (convex_halfSpace_le l.toLinearMap.isLinear b)
    rintro x (hx | ⟨v,rfl⟩)
    · subst x
      simp only [mem_setOf_eq, map_zero, b]
      linarith [hR u]
    · change ⟪u.val, (R+f v) • v.val⟫ ≤ _
      rw [real_inner_smul_right]
      have hdot : ⟪u.val,v.val⟫ ≤ 1 := by simpa [hu] using real_inner_le_norm u.val v.val
      change (R+f v)*⟪u.val,v.val⟫ ≤ R+f u+ε/2
      by_cases close : dist v u < δ
      · have hv := hmod close
        rw [Real.dist_eq, abs_lt] at hv
        have hmul := mul_le_mul_of_nonneg_left hdot (hA.trans (hR v))
        linarith
      · have hdist : δ ≤ ‖u.val-v.val‖ := by
          change δ ≤ dist u.val v.val
          exact (not_lt.mp close).trans_eq (dist_comm v u)
        have hsq := sq_le_sq' (by linarith [norm_nonneg (u.val-v.val)]) hdist
        rw [norm_sub_sq_real, hu, hu] at hsq
        have hgap : δ^2/2 ≤ 1-⟪u.val,v.val⟫ := by linarith
        have hcost := mul_le_mul (hR v) hgap (by positivity) (hA.trans (hR v))
        have hAcost : A * (δ^2/2) = 2*M := by dsimp [A]; field_simp; ring
        rw [hAcost] at hcost
        have hfu : -M ≤ f u := f.neg_norm_le_apply u
        have hfv : f v ≤ M := f.apply_le_norm v
        nlinarith
  refine ⟨sphereSupport K - ContinuousMap.const _ R, ?_, ⟨K,R,rfl⟩⟩
  change dist (sphereSupport K - ContinuousMap.const _ R) f < ε
  apply lt_of_le_of_lt (b := ε/2) _ (by linarith)
  apply (ContinuousMap.dist_le he.le).mpr
  intro u
  rw [Real.dist_eq, abs_le]
  change -(ε/2) ≤ h K u.val - R - f u ∧ h K u.val - R - f u ≤ ε/2
  constructor <;> linarith [lower u,upper u]
theorem measure_eq_of_support_integral_le {μ ν : Measure (Sphere n)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (mass : μ.real univ = ν.real univ)
    (leq : ∀ K : Body n, ∫ u, sphereSupport K u ∂μ ≤ ∫ u, sphereSupport K u ∂ν) : μ = ν := by
  let A := fun (f : C(Sphere n, ℝ)) => ∫ u, f u ∂μ
  let B := fun (f : C(Sphere n, ℝ)) => ∫ u, f u ∂ν
  have h : shiftedSupports n ⊆ {f | A f ≤ B f} := by
    rintro _ ⟨K,R,rfl⟩
    change (∫ u, sphereSupport K u - R ∂μ) ≤ ∫ u, sphereSupport K u - R ∂ν
    rw [integral_sub, integral_sub, integral_const, integral_const, mass]
    · exact sub_le_sub_right (leq K) _
    all_goals
      first
      | exact integrable_const _
      | exact (sphereSupport K).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hall (f : C(Sphere n, ℝ)) := closure_minimal h
    (isClosed_le (continuous_sphere_integral μ) (continuous_sphere_integral ν)) ((dense_shiftedSupports n) f)
  apply measure_ext_support
  intro K
  refine le_antisymm (leq K) ?_
  have hh := hall (-sphereSupport K)
  change (∫ u, -sphereSupport K u ∂μ) ≤ ∫ u, -sphereSupport K u ∂ν at hh
  rw [integral_neg,integral_neg] at hh
  exact neg_le_neg_iff.mp hh
end AFEquality
end
end

section
noncomputable section
namespace AFEquality
open MeasureTheory Set
variable {k : ℕ} {C : Fin k → Body (k+2)}
theorem area_reciprocity (μ : Body (k+2) → Measure (Sphere (k+2)))
    (area : ∀ P, IsMixedAreaMeasure (Fin.cons P C) (μ P)) (P Q : Body (k+2)) :
    ∫ u, sphereSupport P u ∂μ Q = ∫ u, sphereSupport Q u ∂μ P := by
  rw [(area Q).2, (area P).2]
  exact congrArg (fun z : ℝ => ((k+2 : ℕ) : ℝ)*z) (afVolume_comm P Q C)
theorem area_eq_of_agree_on_ball_support (μ : Body (k+2) → Measure (Sphere (k+2)))
    (area : ∀ P, IsMixedAreaMeasure (Fin.cons P C) (μ P)) {P Q : Body (k+2)}
    (he : EqOn (sphereSupport P) (sphereSupport Q) (μ (ballBody _)).support) : μ P = μ Q := by
  let B := ballBody (k+2)
  have integrable (K T : Body (k+2)) : Integrable (sphereSupport K) (μ T) := by
    letI := (area T).1
    exact (sphereSupport K).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ball_mass (K : Body (k+2)) : (∫ u, sphereSupport B u ∂μ K) = (μ K).real univ := by
    have hb (u : Sphere (k+2)) : sphereSupport B u = 1 := h_unitBall u
    simp [hb]
  have lift (K H : Body (k+2)) (hKH : ∀ u, sphereSupport K u ≤ sphereSupport H u)
      (agree : EqOn (sphereSupport K) (sphereSupport H) (μ B).support) : μ K = μ H := by
    letI := (area K).1
    letI := (area H).1
    apply measure_eq_of_support_integral_le
    · rw [← ball_mass K, ← ball_mass H, area_reciprocity μ area B K, area_reciprocity μ area B H]
      exact integral_congr_ae (Filter.mem_of_superset Measure.support_mem_ae (fun _ hu => agree hu))
    · intro T
      rw [area_reciprocity μ area T K, area_reciprocity μ area T H]
      exact integral_mono (integrable K T) (integrable H T) hKH
  let H := hullPair P Q
  have hh (u : Sphere (k+2)) :
      sphereSupport H u = max (sphereSupport P u) (sphereSupport Q u) := h_hullPair P Q _
  have hP := lift P H (fun u => (le_max_left _ _).trans_eq (hh u).symm)
    (fun u hu => by rw [hh,he hu,max_self])
  have hQ := lift Q H (fun u => (le_max_right _ _).trans_eq (hh u).symm)
    (fun u hu => by rw [hh,he hu,max_self])
  exact hP.trans hQ.symm
theorem area_support_subset_ball (μ : Body (k+2) → Measure (Sphere (k+2)))
    (area : ∀ P, IsMixedAreaMeasure (Fin.cons P C) (μ P)) (T : Body (k+2)) :
    (μ T).support ⊆ (μ (ballBody _)).support := by
  let B := ballBody (k+2)
  intro u hu
  by_contra outside
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp (μ B).isOpen_compl_support u outside
  let R := 1+δ^2/2
  let H := hullPair B (pointBody (R • u.val))
  have unit (w : Sphere (k+2)) : ‖w.val‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
  have cap (w : Sphere (k+2)) :
      sphereSupport H w = max 1 (R*inner ℝ w.val u.val) := by
    change h (hullPair (ballBody _) _) _ = _
    rw [h_hullPair,h_unitBall,h_point,real_inner_smul_right]
  have agrees : EqOn (sphereSupport B) (sphereSupport H) (μ B).support := by
    intro w hw
    have hd : δ ≤ ‖w.val-u.val‖ := by
      apply le_of_not_gt
      exact fun hd => hball (show w ∈ Metric.ball u δ from hd) hw
    have hs := sq_le_sq' (by linarith [norm_nonneg (w.val-u.val)]) hd
    rw [norm_sub_sq_real,unit,unit] at hs
    have hdot : inner ℝ w.val u.val ≤ 1-δ^2/2 := by linarith
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hle := mul_le_mul_of_nonneg_left hdot hR
    rw [cap, max_eq_left]
    · exact h_unitBall w
    · dsimp only [R] at hle ⊢
      nlinarith only [hle,sq_nonneg (δ^2/2)]
  have same := area_eq_of_agree_on_ball_support μ area agrees
  have he : (∫ w, sphereSupport B w ∂μ T) = ∫ w, sphereSupport H w ∂μ T := by
    rw [area_reciprocity μ area B T,area_reciprocity μ area H T,same]
  letI := (area T).1
  have intg (P : Body (k+2)) : Integrable (sphereSupport P) (μ T) :=
    (sphereSupport P).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cmp (w : Sphere (k+2)) : sphereSupport B w ≤ sphereSupport H w := by
    rw [cap, show sphereSupport B w = 1 from h_unitBall w]
    exact le_max_left _ _
  have ae := (integral_eq_iff_of_ae_le (intg B) (intg H) (Filter.Eventually.of_forall cmp)).mp he
  have atU := Measure.support_subset_of_isClosed (isClosed_eq (sphereSupport B).continuous
    (sphereSupport H).continuous) ae hu
  change sphereSupport B u = sphereSupport H u at atU
  rw [cap,show sphereSupport B u = 1 from h_unitBall u,real_inner_self_eq_norm_sq,unit] at atU
  have hR : 1 < R := by dsimp [R]; linarith [sq_pos_of_pos hδ]
  simp only [one_pow,mul_one,max_eq_right hR.le] at atU
  exact hR.ne atU
theorem equality_of_supported_decomposition (μ : Body (k+2) → Measure (Sphere (k+2)))
    (area : ∀ P, IsMixedAreaMeasure (Fin.cons P C) (μ P))
    (af : ∀ P Q, afVolume P P C * afVolume Q Q C ≤ afVolume P Q C ^ 2)
    {K L : Body (k+2)} (hd : EqualityOn C K L (μ (ballBody _)).support) : AFEqualityCase K L C := by
  obtain ⟨a,ha,v,m,M,N,deg,e⟩ := hd
  have measureEq := area_eq_of_agree_on_ball_support μ area e
  have matchPair (P Q : Body (k+2)) (he : μ P = μ Q) (T : Body (k+2)) :
      afVolume P T C = afVolume Q T C := by
    have h := (area P).2 T
    rw [he,(area Q).2] at h
    have hv : afVolume T Q C = afVolume T P C :=
      mul_left_cancel₀ (show ((k+2 : ℕ) : ℝ) ≠ 0 by positivity) h
    rw [afVolume_comm P T, afVolume_comm Q T, hv]
  have hzero (T : Body (k+2)) : afVolume 0 T C = 0 :=
    mixedVolume_point 0 0 (by simp [pointBody]; rfl)
  have add (P Q T) := afVolume_add_of_measure (area T) P Q
  have pairing (F : Fin m → Body (k+2)) (I : Finset (Fin m)) (T : Body (k+2)) :
      afVolume (∑ i ∈ I, F i) T C = ∑ i ∈ I, afVolume (F i) T C := by
    induction I using Finset.induction_on with
    | empty => simp [hzero]
    | insert j J hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, add, ih]
  have pairs (i : Fin m) (T) : afVolume (M i) T C = afVolume (N i) T C :=
    matchPair _ _ (degeneratePair_equal_measures μ area af (deg i)) T
  have prop (T) : afVolume K T C = a * afVolume L T C := by
    have hh := matchPair _ _ measureEq T
    rw [add, add, afVolume_translate, pairing, pairing] at hh
    simp_rw [pairs] at hh
    have hscale := afVolume_perturb (area T) 0 L ha.le
    simp only [zero_add, hzero] at hscale
    exact (add_right_cancel hh).trans hscale
  unfold AFEqualityCase
  rw [prop K, afVolume_comm L K]
  linear_combination (afVolume K L C) * (prop L)
end AFEquality
end
end

section
noncomputable section
namespace AFEquality
open Set MeasureTheory
variable {k : ℕ}
set_option maxHeartbeats 650000 in
private theorem continuous_pairing {X : Type*} [TopologicalSpace X]
    {U V : X → Body (k+2)} {C : X → Fin k → Body (k+2)} (hU : Continuous U)
    (hV : Continuous V) (hC : Continuous C) : Continuous fun x => afVolume (U x) (V x) (C x) := by
  apply (continuous_mixedVolume _).comp
  apply continuous_pi
  intro i
  refine Fin.cases hU (fun j => ?_) i
  exact Fin.cases hV (fun a => (continuous_apply a).comp hC) j
set_option maxHeartbeats 650000 in
theorem af_of_polytopal_inequality
    (hp : ∀ (P Q : Body (k+2)) (D : Fin k → Body (k+2)), IsPolytope P → IsPolytope Q →
      (∀ i, IsPolytope (D i)) → afVolume P P D * afVolume Q Q D ≤ afVolume P Q D ^ 2)
    (P Q : Body (k+2)) (D : Fin k → Body (k+2)) :
    afVolume P P D * afVolume Q Q D ≤ afVolume P Q D ^ 2 := by
  let S := {x : Body (k+2) × Body (k+2) × (Fin k → Body (k+2)) |
    afVolume x.1 x.1 x.2.2 * afVolume x.2.1 x.2.1 x.2.2 ≤ afVolume x.1 x.2.1 x.2.2 ^ 2}
  have hD : Continuous (fun x : Body (k+2) × Body (k+2) × (Fin k → Body (k+2)) => x.2.2) :=
    continuous_snd.comp continuous_snd
  have hQ : Continuous (fun x : Body (k+2) × Body (k+2) × (Fin k → Body (k+2)) => x.2.1) :=
    continuous_fst.comp continuous_snd
  have hS : IsClosed S := isClosed_le
    ((continuous_pairing continuous_fst continuous_fst hD).mul (continuous_pairing hQ hQ hD))
    ((continuous_pairing continuous_fst hQ hD).pow 2)
  let T := {K : Body (k+2) | IsPolytope K}
  let A := Set.univ.pi (fun _ : Fin k => T)
  have hd : Dense (T ×ˢ (T ×ˢ A)) :=
    (dense_polytopes _).prod ((dense_polytopes _).prod (dense_pi _ fun _ _ => dense_polytopes _))
  have hin : T ×ˢ (T ×ˢ A) ⊆ S := by
    rintro ⟨K,L,C⟩ ⟨hK,hL,hC⟩
    exact hp K L C hK hL fun i => hC i trivial
  exact closure_minimal hin hS (hd (P,Q,D))
set_option maxHeartbeats 650000 in
theorem sufficient_of_polytopal_inputs
    (facet : ∀ C : Fin (k+1) → Body (k+2), (∀ i, IsPolytope (C i)) →
      ∃ μ : FiniteMeasure (Sphere (k+2)), ∀ P : Body (k+2), IsPolytope P →
        ∫ u, sphereSupport P u ∂μ = ((k+2 : ℕ) : ℝ) * mixedVolume (Fin.cons P C))
    (af : ∀ (P Q : Body (k+2)) (D : Fin k → Body (k+2)), IsPolytope P → IsPolytope Q →
      (∀ i, IsPolytope (D i)) → afVolume P P D * afVolume Q Q D ≤ afVolume P Q D ^ 2)
    (C : Fin k → Body (k+2)) :
    ∃ μ : Measure (Sphere (k+2)), IsMixedAreaMeasure (Fin.cons (ballBody _) C) μ ∧
      ∀ K L, EqualityOn C K L μ.support → AFEqualityCase K L C := by
  have h (T : Body (k+2)) := (existsUnique_area_of_polytope_formula facet (Fin.cons T C)).exists
  choose μ area using h
  exact ⟨μ (ballBody _),area _,fun _ _ => equality_of_supported_decomposition μ area
    (fun K L => af_of_polytopal_inequality af K L C)⟩
end AFEquality
end
end

section
noncomputable section
namespace AFEquality
namespace FacetMatrix
open Matrix Set Filter MeasureTheory
open scoped Matrix BigOperators NNReal RealInnerProductSpace Topology Pointwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {m : ℕ}
theorem faceRefines_positive_pencil {n : ℕ} {R K : Body n} (href : faceRefines R K)
    {t : ℝ} (ht : 0 < t) : faceRefines R (K+t • R) ∧ faceRefines (K+t • R) R := by
  refine ⟨href.add ((faceRefines.refl R).smul ht.le), ?_⟩
  intro u v he
  exact faceRefines.right K R u v ((exposedFace_pencil_eq_iff K R u v ht).1 he)
theorem common_fan_approximation {n : ℕ} (K : ι → Body n) (hp : ∀ i, IsPolytope (K i)) :
    ∃ R : Body n, IsPolytope R ∧ (0 : Space n) ∈ interior (R : Set _) ∧
      (∀ i, Filter.Tendsto (fun t : ℝ => K i+t • R) (𝓝[>] 0) (𝓝 (K i))) ∧
      ∀ i (t : ℝ), 0 < t → IsPolytope (K i+t • R) ∧
        (interior ((K i+t • R : Body n) : Set (Space n))).Nonempty ∧
        faceRefines R (K i+t • R) ∧ faceRefines (K i+t • R) R := by
  classical
  obtain ⟨Q,hQ,h0⟩ := exists_centered_polytope n
  let S := ∑ i, K i
  have hs : IsPolytope S := by
    change IsPolytope (∑ i ∈ Finset.univ, K i)
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact isPolytope_pointBody (0 : Space n)
    | insert i F hi ih => rw [Finset.sum_insert hi]; exact (hp i).add ih
  obtain ⟨z,hz⟩ := S.nonempty
  let R := (S + pointBody (-z)) + Q
  have hc : (0 : Space n) ∈ S + pointBody (-z) := ⟨z,hz,-z,rfl,add_neg_cancel z⟩
  have hR : (0 : Space n) ∈ interior (R : Set _) := by
    simpa [R] using mem_interior_body_add (S+pointBody (-z)) Q hc h0
  have hpoly : IsPolytope R := (hs.add (isPolytope_pointBody _)).add hQ
  refine ⟨R,hpoly,hR,?_,?_⟩
  · intro i
    have H : Filter.Tendsto (fun t : ℝ => K i+t • R) (𝓝 0) (𝓝 (K i+0)) :=
      ((continuous_body_add _).tendsto (K i,0)).comp
        (tendsto_const_nhds.prodMk_nhds (tendsto_smul_body_zero R))
    simpa using H.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  · intro i t ht
    have href : faceRefines R (K i) := ((faceRefines.left (S+pointBody (-z)) Q).trans
      (faceRefines.left S (pointBody (-z)))).trans (faceRefines.summand Finset.univ K (Finset.mem_univ i))
    obtain ⟨x,hx⟩ := (K i).nonempty
    have inside := mem_interior_body_add (K i) (t • R) hx (smul_body_centered R hR ht)
    exact ⟨(hp i).add (hpoly.smul t), ⟨x,by simpa using inside⟩, faceRefines_positive_pencil href ht⟩
theorem af_of_common_fan_polytopes {k : ℕ}
    (common : ∀ R : Body (k+2), IsPolytope R → (0 : Space (k+2)) ∈ interior (R : Set _) →
      ∀ (K L : Body (k+2)) (D : Fin k → Body (k+2)),
        (∀ P ∈ Set.range (Fin.cons K (Fin.cons L D)), IsPolytope P ∧ (interior (P : Set (Space (k+2)))).Nonempty ∧
          faceRefines R P ∧ faceRefines P R) →
        afVolume K K D * afVolume L L D ≤ afVolume K L D^2)
    (K L : Body (k+2)) (D : Fin k → Body (k+2)) :
    afVolume K K D * afVolume L L D ≤ afVolume K L D^2 := by
  apply af_of_polytopal_inequality _ K L D
  intro A B E hA hB hE
  let S : Fin (k+2) → Body (k+2) := Fin.cons A (Fin.cons B E)
  have hp (j) : IsPolytope (S j) := Fin.cases hA (fun i => Fin.cases hB hE i) j
  obtain ⟨R,hR,h0,lim,member⟩ := common_fan_approximation S hp
  let pencil := fun (P : Body (k+2)) (t : ℝ) => P+t • R
  let F := fun (t : ℝ) (i : Fin k) => pencil (E i) t
  have pair (P Q : Body (k+2)) (hP : Tendsto (pencil P) (𝓝[>] 0) (𝓝 P))
      (hQ : Tendsto (pencil Q) (𝓝[>] 0) (𝓝 Q)) :
      Tendsto (fun t => afVolume (pencil P t) (pencil Q t) (F t)) (𝓝[>] 0) (𝓝 (afVolume P Q E)) := by
    apply (continuous_mixedVolume (k+2)).continuousAt.tendsto.comp
    apply tendsto_pi_nhds.2
    intro j
    exact Fin.cases hP (fun i => Fin.cases hQ (fun z => lim z.succ.succ) i) j
  have hA' : Tendsto (pencil A) (𝓝[>] 0) (𝓝 A) := lim 0
  have hB' : Tendsto (pencil B) (𝓝[>] 0) (𝓝 B) := lim (0 : Fin (k+1)).succ
  apply le_of_tendsto_of_tendsto ((pair A A hA' hA').mul (pair B B hB' hB')) ((pair A B hA' hB').pow 2)
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
  apply common R hR h0
  rintro _ ⟨i,rfl⟩
  induction i using Fin.cases with
  | zero => exact member 0 t ht
  | succ j =>
    induction j using Fin.cases with
    | zero => exact member (0 : Fin (k+1)).succ t ht
    | succ j => exact member j.succ.succ t ht
private theorem support_subadd_normal {n : ℕ} (K : Body n) (u v : Space n) :
    AFEquality.h K (u+v) ≤ AFEquality.h K u + AFEquality.h K v := by
  apply (support_le _ _).2
  intro x hx
  change ⟪u+v,x⟫ ≤ _
  rw [inner_add_left]
  exact add_le_add (le_support K (innerSL ℝ u) hx) (le_support K (innerSL ℝ v) hx)
theorem exposedFaces_meet_iff {n : ℕ} (K : Body n) (u v : Space n) :
    (exposedFace K u ∩ exposedFace K v).Nonempty ↔
      AFEquality.h K (u+v) = AFEquality.h K u + AFEquality.h K v := by
  constructor
  · rintro ⟨x,hu,hv⟩
    refine le_antisymm (support_subadd_normal K u v) ?_
    have h := le_support K (innerSL ℝ (u+v)) hu.1
    change ⟪u+v,x⟫ ≤ _ at h
    rwa [inner_add_left, hu.2, hv.2] at h
  · intro h
    obtain ⟨x,hx⟩ := exposedFace_nonempty K (u+v)
    have he := hx.2
    rw [inner_add_left, h] at he
    have hu : ⟪u,x⟫ ≤ AFEquality.h K u := le_support K (innerSL ℝ u) hx.1
    have hv : ⟪v,x⟫ ≤ AFEquality.h K v := le_support K (innerSL ℝ v) hx.1
    exact ⟨x,⟨hx.1,by linarith⟩,⟨hx.1,by linarith⟩⟩
theorem exposedFaces_meet_add_iff {n : ℕ} (K L : Body n) (u v : Space n) :
    (exposedFace (K+L) u ∩ exposedFace (K+L) v).Nonempty ↔
      (exposedFace K u ∩ exposedFace K v).Nonempty ∧ (exposedFace L u ∩ exposedFace L v).Nonempty := by
  simp only [exposedFaces_meet_iff, h_add]
  constructor
  · intro h
    have hK := support_subadd_normal K u v
    have hL := support_subadd_normal L u v
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hK,hL⟩
    rw [hK,hL]
    ring
theorem projectedFace_support_at_meeting_normal {n : ℕ} (K : Body (n+1)) (u : Sphere (n+1))
    (v : Space (n+1))
    (hinter : (exposedFace K u.val ∩ exposedFace K v).Nonempty) :
    AFEquality.h (projectedFace K u) (tangentCoordinates u v) = AFEquality.h K v - ⟪u.val,v⟫ * AFEquality.h K u.val := by
  let π := tangentCoordinates u
  have himage := coe_projectedFace_eq_image_tangentCoordinates K u
  have hπ := tangentCoordinates_inner u
  apply le_antisymm
  · apply (support_le _ _).2
    intro z hz
    change z ∈ ((projectedFace K u : Body n) : Set (Space n)) at hz
    rw [himage] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    change ⟪tangentCoordinates u v, tangentCoordinates u x⟫ ≤ _
    rw [hπ, hx.2]
    exact sub_le_sub_right (le_support K (innerSL ℝ v) hx.1) _
  · obtain ⟨x,hu,hv⟩ := hinter
    have hx : π x ∈ projectedFace K u := by rw [← SetLike.mem_coe, himage]; exact ⟨x,hu,rfl⟩
    have ht := le_support (projectedFace K u) (innerSL ℝ (π v)) hx
    change ⟪tangentCoordinates u v,tangentCoordinates u x⟫ ≤ _ at ht
    rwa [hπ, hu.2, hv.2] at ht
theorem projectedFace_support_unit_tangent {n : ℕ} (K : Body (n+1)) (u v : Sphere (n+1))
    (hinter : (exposedFace K u.val ∩ exposedFace K v.val).Nonempty) :
    AFEquality.h (projectedFace K u) (‖tangentCoordinates u v.val‖⁻¹ • tangentCoordinates u v.val) =
      (AFEquality.h K v.val - ⟪u.val,v.val⟫ * AFEquality.h K u.val) / ‖tangentCoordinates u v.val‖ := by
  rw [h_smul_normal _ _ (inv_nonneg.mpr (norm_nonneg _)), projectedFace_support_at_meeting_normal K u v.val hinter]
  ring
theorem norm_tangentCoordinates_sq {n : ℕ} (u v : Sphere (n+1)) :
    ‖tangentCoordinates u v.val‖^2 = 1 - ⟪u.val,v.val⟫^2 := by
  have hv := mem_sphere_zero_iff_norm.mp v.property
  rw [← real_inner_self_eq_norm_sq, tangentCoordinates_inner, real_inner_self_eq_norm_sq, hv]
  ring
theorem norm_tangentCoordinates_swap {n : ℕ} (u v : Sphere (n+1)) :
    ‖tangentCoordinates u v.val‖ = ‖tangentCoordinates v u.val‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_tangentCoordinates_sq, norm_tangentCoordinates_sq, real_inner_comm u.val v.val]
theorem ridgeMatrix_support_row {n : ℕ} (K : Body (n+1)) (u : ι → Sphere (n+1))
    (ridgeMass : Matrix ι ι ℝ) (i : ι)
    (meet : ∀ j, ridgeMass i j ≠ 0 → (exposedFace K (u i).val ∩ exposedFace K (u j).val).Nonempty) :
    (ridgeMatrix (fun i j => ridgeMass i j / ‖tangentCoordinates (u i) (u j).val‖)
      (fun i j => ⟪(u i).val,(u j).val⟫) *ᵥ (fun j => sphereSupport K (u j))) i =
      ∑ j, ridgeMass i j * AFEquality.h (projectedFace K (u i))
        (‖tangentCoordinates (u i) (u j).val‖⁻¹ • tangentCoordinates (u i) (u j).val) := by
  refine (ridgeMatrix_mulVec (fun i j => ridgeMass i j / ‖tangentCoordinates (u i) (u j).val‖)
    (fun i j => ⟪(u i).val,(u j).val⟫) (fun j => sphereSupport K (u j)) i).trans ?_
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : ridgeMass i j = 0
  · simp [hj]
  · rw [projectedFace_support_unit_tangent K (u i) (u j) (meet j hj)]
    change _ * (AFEquality.h K _ - _ * AFEquality.h K _) = _
    ring
theorem ridgeWeight_isSymm {n : ℕ} (u : ι → Sphere (n+1)) (ridgeMass : Matrix ι ι ℝ)
    (hs : ridgeMass.IsSymm) :
    Matrix.IsSymm (fun i j => ridgeMass i j / ‖tangentCoordinates (u i) (u j).val‖) := by
  apply IsSymm.ext
  intro i j
  rw [hs.apply i j, norm_tangentCoordinates_swap (u j) (u i)]
theorem signed_facet_inequality (P H : Body (m+2)) (D : Fin m → Body (m+2)) (t : ℝ)
    (h : afVolume P P D * afVolume H H D ≤ afVolume P H D ^ 2) :
    (afVolume P P D - 2*t*afVolume P H D + t^2*afVolume H H D) * afVolume H H D ≤
      (afVolume P H D - t * afVolume H H D)^2 := by
  nlinarith only [h]
theorem alexandrov_fenchel_of_projected_facets
    (u : ι → Sphere (m+3)) (H : Body (m+3)) (D : Fin m → Body (m+3))
    (hP : IsPolytope H) (hD : ∀ j, IsPolytope (D j))
    (lower : ∀ (S T : Body (m+2)) (F : Fin m → Body (m+2)), IsPolytope S → IsPolytope T →
      (∀ j, IsPolytope (F j)) → afVolume S S F * afVolume T T F ≤ afVolume S T F ^ 2)
    (h : ι → ℝ) (hh : ∀ i, h i = sphereSupport H (u i))
    (hzero : (0 : Space (m+3)) ∈ interior (H : Set (Space (m+3))))
    (M : Matrix ι ι ℝ) (hs : M.IsSymm) (hoff : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < M i j) i j)
    (P : (ι → ℝ) → Body (m+3)) (hpoly : ∀ v, IsPolytope (P v)) (t : (ι → ℝ) → ℝ)
    (F : ι → Fin m → Body (m+2)) (hF : ∀ i j, F i j = projectedFace (D j) (u i))
    (facetPositive : ∀ i, 0 < afVolume (projectedFace H (u i)) (projectedFace H (u i)) (F i))
    (mass : ∀ i, (M *ᵥ h) i = afVolume (projectedFace H (u i)) (projectedFace H (u i)) (F i) / (m+3 : ℝ))
    (row : ∀ v i, (M *ᵥ v) i = (afVolume (projectedFace (P v) (u i)) (projectedFace H (u i)) (F i) -
      t v * afVolume (projectedFace H (u i)) (projectedFace H (u i)) (F i)) / (m+3 : ℝ))
    (decomp : ∀ v, v ⬝ᵥ (M *ᵥ v) = ∑ i, h i *
      ((afVolume (projectedFace (P v) (u i)) (projectedFace (P v) (u i)) (F i) -
        2*t v*afVolume (projectedFace (P v) (u i)) (projectedFace H (u i)) (F i) +
        (t v)^2*afVolume (projectedFace H (u i)) (projectedFace H (u i)) (F i)) / (m+3 : ℝ)))
    (x y : ι → ℝ) (hy : 0 ≤ y ⬝ᵥ (M *ᵥ y)) :
    (x ⬝ᵥ (M *ᵥ x)) * (y ⬝ᵥ (M *ᵥ y)) ≤ (x ⬝ᵥ (M *ᵥ y))^2 := by
  have hn : 0 < (m+3 : ℝ) := by positivity
  have hpos (i) : 0 < h i := by
    rw [hh i]
    apply support_pos_of_zero_mem_interior hzero
    intro hi
    have hnorm := mem_sphere_zero_iff_norm.mp (u i).property
    simp [hi] at hnorm
  apply alexandrov_fenchel_of_facet_induction hs hoff hconn h hpos
    (fun i => mass i ▸ div_pos (facetPositive i) hn) _ decomp _ x y hy
  intro v i
  rw [mass, row, div_pow]
  rw [div_mul_div_comm, ← sq]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply signed_facet_inequality
  apply lower _ _ _ (projectedFace_isPolytope (hpoly _) _) (projectedFace_isPolytope hP _)
  intro j
  rw [hF]
  exact projectedFace_isPolytope (hD j) _
end FacetMatrix
end AFEquality
end
end

section
noncomputable section
namespace AFEquality.FacetMatrix
open Set
open scoped RealInnerProductSpace Pointwise
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem contact_of_refines_simple (K P : Body n) (u : ι → Space n) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion u b)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Injective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫))
    (hp : faceRefines K P) {v w : Space n} (hit : (exposedFace K v ∩ exposedFace K w).Nonempty) :
    (exposedFace P v ∩ exposedFace P w).Nonempty := by
  have hF := isExposed_exposedFace K (v+w)
  obtain ⟨x,hx⟩ := (hF.isCompact K.isCompact).extremePoints_nonempty (exposedFace_nonempty K (v+w))
  have xext := hF.isExtreme.extremePoints_subset_extremePoints hx
  have eq := hx.1.2
  rw [inner_add_left, (exposedFaces_meet_iff K v w).mp hit] at eq
  have h1 : ⟪v,x⟫ ≤ h K v := le_support K (innerSL ℝ v) hx.1.1
  have h2 : ⟪w,x⟫ ≤ h K w := le_support K (innerSL ℝ w) hx.1.1
  have xv : x ∈ exposedFace K v := ⟨hx.1.1,by linarith⟩
  have xw : x ∈ exposedFace K w := ⟨hx.1.1,by linarith⟩
  have hw := sum_active_exposes_vertex K u b he hx.1.1 (simple x xext)
  obtain ⟨z,hz⟩ := exposedFace_nonempty P (∑ i ∈ activeSet u b x, u i)
  exact ⟨z,coarse_face_contains_vertex_normal_cone K P hp hw hz xv,
    coarse_face_contains_vertex_normal_cone K P hp hw hz xw⟩
theorem basis_facet_variation (K X : Body (n+1)) (u : ι → Sphere (n+1))
    (b : ι → ℝ) (he : (K : Set _) = supportRegion (fun i => (u i).val) b)
    (simple : ∀ x ∈ (K : Set (Space (n+1))).extremePoints ℝ,
      Function.Injective (fun y : Space (n+1) => fun i : activeSet (fun i => (u i).val) b x => ⟪(u i).val,y⟫))
    (href : faceRefines K X) {a : ℝ} (ha : 0 < a) (j : ι)
    (coord : ∀ i, h X (u i).val = (if i=j then 1 else 0) + a*h K (u i).val)
    (i : ι) (hij : i ≠ j) :
    ((a • projectedFace K (u i) : Body n) : Set _) ⊆ (projectedFace X (u i) : Set (Space n)) ∧
    ((exposedFace K (u i).val ∩ exposedFace K (u j).val).Nonempty →
      h (projectedFace X (u i)) (tangentCoordinates (u i) (u j).val) =
      1 + h (a • projectedFace K (u i)) (tangentCoordinates (u i) (u j).val)) := by
  have hX := supportRegion_of_coarser_fan K X _ _ he simple href
  have expand : ((a • K : Body (n+1)) : Set _) ⊆ (X : Set (Space (n+1))) := by
    rintro _ ⟨z,hz,rfl⟩
    apply hX.symm.subset
    intro k
    change ⟪(u k).val,a • z⟫ ≤ h X (u k).val
    rw [real_inner_smul_right,coord]
    have bound := mul_le_mul_of_nonneg_left (le_support K (innerSL ℝ (u k).val) hz) ha.le
    change a*⟪(u k).val,z⟫ ≤ a*h K (u k).val at bound
    split <;> linarith
  have hei : h X (u i).val = h (a • K) (u i).val := by simp [coord,hij,h_smul ha.le]
  constructor
  · rw [← projectedFace_smul _ _ ha, coe_projectedFace_eq_image_tangentCoordinates]
    intro z hz
    rw [coe_projectedFace_eq_image_tangentCoordinates]
    apply image_mono _ hz
    intro y hy
    exact ⟨expand hy.1,hy.2.trans hei.symm⟩
  · intro meet
    have meet' := contact_of_refines_simple K X _ _ he simple href meet
    rw [projectedFace_support_at_meeting_normal X _ _ meet', h_smul ha.le,
      projectedFace_support_at_meeting_normal K _ _ meet, coord, coord]
    simp [hij]
    ring
end AFEquality.FacetMatrix
end
end

section
noncomputable section
namespace AFEquality
open MeasureTheory Set
open scoped NNReal Pointwise
variable {m : ℕ}
variable (μ : (Fin (m+1) → Body (m+2)) → Measure (Sphere (m+2)))
variable (area : ∀ D, IsMixedAreaMeasure D (μ D))
include area
private theorem area_permute (D : Fin (m+1) → Body (m+2)) (σ : Equiv.Perm (Fin (m+1))) :
    μ (D ∘ σ) = μ D := by
  apply (area (D ∘ σ)).unique
  refine ⟨(area D).1,fun K => ?_⟩
  rw [(area D).2]
  unfold mixedVolume
  rw [List.ofFn_cons, List.ofFn_cons, volumeDifferences_perm ((σ.ofFn_comp_perm D).cons K)]
private theorem area_update_head (D : Fin (m+1) → Body (m+2)) (i : Fin (m+1)) (P : Body (m+2)) :
    μ (Function.update D i P) = μ (Fin.cons P (Fin.tail (D ∘ Equiv.swap 0 i))) := by
  classical
  let σ := Equiv.swap 0 i
  have hs : σ 0 = i := Equiv.swap_apply_left 0 i
  rw [← area_permute μ area (Function.update D i P) σ]
  congr 1
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [Function.comp_apply,hs]
  · change Function.update D i P (σ k.succ) = D (σ k.succ)
    exact Function.update_of_ne (fun he => Fin.succ_ne_zero k (σ.injective (he.trans hs.symm))) _ _
private theorem area_first_smul_add (C : Fin m → Body (m+2)) (P R : Body (m+2)) (t : ℝ≥0) :
    μ (Fin.cons (t • P+R) C) = t • μ (Fin.cons P C) + μ (Fin.cons R C) := by
  let M := fun K : Body (m+2) => μ (Fin.cons K C)
  have repr (K) : IsMixedAreaMeasure (Fin.cons K C) (M K) := area _
  letI : ∀ K, IsFiniteMeasure (M K) := fun K => (repr K).1
  change M (t • P+R) = t • M P + M R
  apply measure_ext_support
  intro K
  have hI (L Q : Body (m+2)) : Integrable (sphereSupport L) (M Q) :=
    (sphereSupport L).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [area_reciprocity M repr K (t • P+R), integral_add_measure ((hI K P).smul_measure_nnreal) (hI K R),
    integral_smul_nnreal_measure,area_reciprocity M repr K P,area_reciprocity M repr K R]
  have he (u : Sphere (m+2)) : sphereSupport (t • P+R) u = (t:ℝ) * sphereSupport P u + sphereSupport R u := by
    change h ((t:ℝ) • P+R) u.val = _
    rw [h_add,h_smul t.coe_nonneg]
    rfl
  simp_rw [he]
  rw [integral_add ((hI P K).const_mul _) (hI R K),integral_const_mul]
  rfl
theorem mixedArea_update_summand (D : Fin (m+1) → Body (m+2)) (i : Fin (m+1))
    (t : ℝ≥0) (R : Body (m+2)) :
    μ (Function.update D i (t • D i+R)) = t • μ D + μ (Function.update D i R) := by
  have first := area_update_head μ area D i (D i)
  rw [Function.update_eq_self] at first
  rw [area_update_head μ area D i (t • D i+R),area_first_smul_add μ area,
    ← first,← area_update_head μ area D i R]
theorem mixedArea_summand_domination (D E : Fin (m+1) → Body (m+2)) (t : Fin (m+1) → ℝ≥0)
    (summand : ∀ i, ∃ R : Body (m+2), E i = t i • D i + R) :
    (∏ i, t i) • μ D ≤ μ E := by
  classical
  have step (s : Finset (Fin (m+1))) :
      (∏ i ∈ s, t i) • μ D ≤ μ (s.piecewise E D) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      obtain ⟨R,hR⟩ := summand i
      let F := s.piecewise E D
      have he : F i = D i := Finset.piecewise_eq_of_notMem _ _ _ hi
      have eq := mixedArea_update_summand μ area F i (t i) R
      rw [he,← hR] at eq
      rw [Finset.prod_insert hi, mul_smul,Finset.piecewise_insert, eq]
      refine le_trans ?_ (Measure.le_add_right le_rfl)
      intro S
      simp only [Measure.smul_apply,ENNReal.smul_def,smul_eq_mul]
      exact mul_le_mul_right (ih S) _
  simpa only [Finset.piecewise_univ] using step Finset.univ
def groupSum {n k : ℕ} (D : Fin k → Body n) (I : Finset (Fin k)) : Body n := ∑ i ∈ I, D i
theorem mixedArea_thickened_domination (D : Fin (m+1) → Body (m+2)) (I : Finset (Fin (m+1)))
    (t : ℝ≥0) :
    t ^ Iᶜ.card • μ D ≤
      μ (fun _ => groupSum D I + t • (groupSum D Iᶜ + ballBody (m+2))) := by
  classical
  let T := fun i : Fin (m+1) => if i ∈ I then (1 : ℝ≥0) else t
  have hf : Finset.univ.filter (fun i => i ∉ I) = Iᶜ := by ext i; simp
  have ht : (∏ i, T i) = t ^ Iᶜ.card := by simp [T,Finset.prod_ite,hf]
  rw [← ht]
  apply mixedArea_summand_domination μ area
  intro i
  by_cases hi : i ∈ I
  · refine ⟨groupSum D (I.erase i) + t • (groupSum D Iᶜ + ballBody _),?_⟩
    have he : D i + groupSum D (I.erase i) = groupSum D I := Finset.add_sum_erase _ _ hi
    simp only [T,if_pos hi,one_smul, ← add_assoc, he]
  · have hc := Finset.mem_compl.mpr hi
    have he : D i + groupSum D (Iᶜ.erase i) = groupSum D Iᶜ := Finset.add_sum_erase _ _ hc
    refine ⟨groupSum D I + t • (groupSum D (Iᶜ.erase i) + ballBody _),?_⟩
    simp only [T,if_neg hi,← he,smul_add]
    abel
end AFEquality
end
end

section
noncomputable section
namespace AFEquality
open MeasureTheory Set
open scoped NNReal Pointwise
theorem bodyVolume_lt_of_proper_inclusion {n : ℕ} {Q P : Body n}
    (inc : (Q : Set (Space n)) ⊆ (P : Set _)) (full : (interior (P : Set (Space n))).Nonempty)
    (proper : ¬ (P : Set (Space n)) ⊆ (Q : Set _)) : bodyVolume Q < bodyVolume P := by
  have hn : ¬ interior (P : Set (Space n)) ⊆ (Q : Set _) := by
    intro h
    have hc := closure_minimal h Q.isCompact.isClosed
    rw [P.convex.closure_interior_eq_closure_of_nonempty_interior full,P.isCompact.isClosed.closure_eq] at hc
    exact proper hc
  have nonempty : (interior (P : Set (Space n)) \ (Q : Set (Space n))).Nonempty := by
    obtain ⟨x,hx,hq⟩ := Set.not_subset.mp hn
    exact ⟨x,hx,hq⟩
  have hpos := (isOpen_interior.sdiff Q.isCompact.isClosed).measure_pos volume nonempty
  have hs : interior (P : Set (Space n)) \ (Q : Set (Space n)) ⊆
      (P : Set (Space n)) \ (Q : Set (Space n)) :=
    fun _ hx => ⟨interior_subset hx.1,hx.2⟩
  have hmeasure := hpos.trans_le (measure_mono hs)
  have hr := ENNReal.toReal_pos hmeasure.ne' (measure_ne_top_of_subset (fun _ hx => hx.1) P.isCompact.measure_ne_top)
  change 0 < volume.real ((P : Set (Space n)) \ (Q : Set (Space n))) at hr
  rw [measureReal_sdiff inc Q.isCompact.measurableSet P.isCompact.measure_ne_top] at hr
  exact sub_pos.mp hr
variable {m : ℕ}
variable (μ : (Fin (m+1) → Body (m+2)) → Measure (Sphere (m+2)))
variable (area : ∀ D, IsMixedAreaMeasure D (μ D))
include area
theorem mixedVolume_lt_of_summands {P Q : Body (m+2)}
    (inc : (Q : Set (Space (m+2))) ⊆ (P : Set _)) (volumeGap : bodyVolume Q < bodyVolume P)
    (E : Fin (m+1) → Body (m+2))
    (summand : ∀ i B, (B = P ∨ B = Q) → ∃ (c : ℝ≥0) (R : Body (m+2)), 0 < c ∧ E i = c • B + R) :
    mixedVolume (Fin.cons Q E) < mixedVolume (Fin.cons P E) := by
  classical
  letI : ∀ D, IsFiniteMeasure (μ D) := fun D => (area D).1
  have hi (B : Body (m+2)) (D) : Integrable (sphereSupport B) (μ D) :=
    (sphereSupport B).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  by_contra! rev
  have zero (D : Fin (m+1) → Body (m+2)) (hD : ∀ i, D i = P ∨ D i = Q) :
      mixedVolume (Fin.cons P D) = mixedVolume (Fin.cons Q D) := by
    choose c R pos eq using fun i => summand i (D i) (hD i)
    have hdom := mixedArea_summand_domination μ area D E c fun i => ⟨R i,eq i⟩
    let f := fun u : Sphere (m+2) => sphereSupport P u - sphereSupport Q u
    have hpos (u : Sphere (m+2)) : 0 ≤ f u := sub_nonneg.mpr
      ((support_le Q (innerSL ℝ u.val)).mpr fun _ hx => le_support P _ (inc hx))
    have H := integral_mono_measure hdom (Filter.Eventually.of_forall hpos) ((hi P E).sub (hi Q E))
    change (∫ u, sphereSupport P u - sphereSupport Q u ∂((∏ i, c i) • μ D)) ≤
      ∫ u, sphereSupport P u - sphereSupport Q u ∂(μ E) at H
    rw [integral_smul_nnreal_measure, integral_sub (hi P D) (hi Q D),integral_sub (hi P E) (hi Q E),
      (area D).2, (area D).2, (area E).2, (area E).2] at H
    have cp : 0 < ((∏ i, c i : ℝ≥0) : ℝ) := by exact_mod_cast Finset.prod_pos fun i _ => pos i
    have dp : 0 < ((m+2 : ℕ) : ℝ) := by positivity
    have en : ((m+2 : ℕ) : ℝ)*mixedVolume (Fin.cons P E) -
        ((m+2 : ℕ) : ℝ)*mixedVolume (Fin.cons Q E) ≤ 0 := sub_nonpos.mpr (mul_le_mul_of_nonneg_left rev dp.le)
    have hle := H.trans en
    change ((∏ i, c i : ℝ≥0):ℝ) * _ ≤ 0 at hle
    rw [← mul_sub] at hle
    have H' := nonpos_of_mul_nonpos_right hle cp
    exact le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_right H' dp))
      (mixedVolume_mono_of_area (area D) inc)
  have same (s : Finset (Fin (m+2))) :
      mixedVolume (s.piecewise (fun _ => P) (fun _ => Q)) = bodyVolume Q := by
    induction s using Finset.induction_on with
    | empty => simp [mixedVolume_self]
    | insert i s hmem ih =>
      let D := s.piecewise (fun _ : Fin (m+2) => P) (fun _ => Q)
      have he : D i = Q := Finset.piecewise_eq_of_notMem _ _ _ hmem
      have hf := mixedVolume_update_first D i (D i)
      rw [Function.update_eq_self,he] at hf
      rw [Finset.piecewise_insert, mixedVolume_update_first]
      exact (zero _ (fun k => by
        by_cases hk : (Equiv.swap 0 i) k.succ ∈ s <;>
          simp [Fin.tail,Finset.piecewise,hk])).trans (hf.symm.trans ih)
  have eq := same Finset.univ
  rw [Finset.piecewise_univ,mixedVolume_self] at eq
  exact volumeGap.ne eq.symm
end AFEquality
end
end

section
noncomputable section
namespace AFEquality.FacetMatrix
open Set
open scoped Pointwise RealInnerProductSpace NNReal
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem summand_of_positive_pencil {n : ℕ} (K E B : Body n) (u : ι → Space n) (b : ι → ℝ)
    (hb : ∀ i, 0 < b i) (he : (K : Set _) = supportRegion u b) (hk : IsPolytope K)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Bijective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫))
    (href : faceRefines K B) (pencil : ∃ (t : ℝ) (J : Body n), 0 < t ∧ E = J + t • K) :
    ∃ (c : ℝ≥0) (T : Body n), 0 < c ∧ E = c • B + T := by
  obtain ⟨a,L,ha,_,_,eq⟩ := exists_minkowski_complement_on_simple_fan K B u b hb he hk simple href
  obtain ⟨t,J,ht,rfl⟩ := pencil
  let c := t/a
  have hc : 0 < c := div_pos ht ha
  refine ⟨⟨c,hc.le⟩,J+c • L,by exact_mod_cast hc,?_⟩
  change J+t • K = c • B + (J+c • L)
  have hc' : c * a = t := div_mul_cancel₀ _ ha.ne'
  rw [← hc',← smul_smul,← eq,smul_add]
  abel
private theorem project_positive_summand {n : ℕ} (E B : Body (n+1)) (u : Sphere (n+1))
    (summand : ∃ (c : ℝ≥0) (T : Body (n+1)), 0 < c ∧ E = c • B + T) :
    ∃ (c : ℝ≥0) (T : Body n), 0 < c ∧ projectedFace E u = c • projectedFace B u + T := by
  obtain ⟨c,T,hc,rfl⟩ := summand
  refine ⟨c,projectedFace T u,hc,?_⟩
  change projectedFace ((c:ℝ) • B + T) u = (c:ℝ) • projectedFace B u + _
  rw [projectedFace_add,projectedFace_smul B u (show 0 < (c:ℝ) from hc)]
theorem supportMatrix_positive_on_contacts (K H : Body (m+3)) (D : Fin m → Body (m+3))
    (u : ι → Sphere (m+3)) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion (fun i => (u i).val) b)
    (simple : ∀ x ∈ (K : Set (Space (m+3))).extremePoints ℝ,
      Function.Bijective (fun y : Space (m+3) => fun i : activeSet (fun i => (u i).val) b x => ⟪(u i).val,y⟫))
    (tight : ∀ i, h K (u i).val = b i)
    (X : ι → Body (m+3)) (a : ι → ℝ) (ha : ∀ j, 0 < a j) (refX : ∀ i, faceRefines K (X i))
    (coord : ∀ j i, h (X j) (u i).val = (if i=j then 1 else 0) + a j * h K (u i).val)
    (summand : ∀ i B, faceRefines K B → ∃ (c : ℝ≥0) (T : Body (m+3)), 0 < c ∧ (Fin.cons H D : Fin (m+1) → Body (m+3)) i = c • B + T)
    (i j : ι) (ne : i ≠ j) : 0 ≤ supportMatrix K H D u X a i j ∧
    ((exposedFace K (u i).val ∩ exposedFace K (u j).val).Nonempty → 0 < supportMatrix K H D u X a i j) := by
  let z := u i
  let Q := projectedFace (a j • K) z
  let P := projectedFace (X j) z
  let E : Fin (m+1) → Body (m+2) := Fin.cons (projectedFace H z) (fun k => projectedFace (D k) z)
  have facet_eq : Q = a j • projectedFace K z := projectedFace_smul K z (ha j)
  obtain ⟨inc,gap⟩ := basis_facet_variation K (X j) u b he (fun x hx => (simple x hx).1)
    (refX j) (ha j) j (coord j) i ne
  rw [← facet_eq] at inc gap
  have key : supportMatrix K H D u X a i j =
      (mixedVolume (Fin.cons P E) - mixedVolume (Fin.cons Q E)) / (m+3 : ℝ) := by
    change facetRow H D z (X j) - a j * facetRow H D z K = _
    rw [← facetRow_smul H D z _ (ha j).le,facetRow,facetRow,← sub_div]
    rfl
  rw [key]
  have den : 0 < (m+3:ℝ) := by positivity
  constructor
  · exact div_nonneg (sub_nonneg.mpr (mixedVolume_mono_of_area (mixedAreaMeasure_represents E) inc)) den.le
  · intro meet
    have notsubset : ¬ (P : Set (Space (m+2))) ⊆ (Q : Set _) := by
      intro sub
      have bound := (support_le P (innerSL ℝ (tangentCoordinates z (u j).val))).mpr fun _ hx => le_support Q _ (sub hx)
      change h P _ ≤ h Q _ at bound
      linarith only [bound,gap meet]
    have interiorQ : (interior (Q : Set (Space (m+2)))).Nonempty := by
      rw [facet_eq,ConvexBody.coe_smul,interior_smul₀ (ha j).ne']
      exact (projectedFace_interior_of_simple K u b he (fun x hx => (simple x hx).2) i (tight i)).smul_set
    have inc' : (Q : Set (Space (m+2))) ⊆ (P : Set _) := inc
    have vol := bodyVolume_lt_of_proper_inclusion inc' (interiorQ.mono (interior_mono inc')) notsubset
    apply div_pos (sub_pos.mpr _) den
    apply mixedVolume_lt_of_summands (fun F => (mixedAreaMeasure F).toMeasure) mixedAreaMeasure_represents inc' vol E
    intro k Y choice
    have ident : E k = projectedFace ((Fin.cons H D : Fin (m+1) → Body (m+3)) k) z := by
      refine Fin.cases ?_ (fun l => ?_) k <;> rfl
    rw [ident]
    rcases choice with rfl|rfl
    · exact project_positive_summand _ (X j) z (summand k (X j) (refX j))
    · exact project_positive_summand _ (a j • K) z (summand k _ ((faceRefines.refl K).smul (ha j).le))
theorem facetRow_self_positive (K H : Body (m+3)) (D : Fin m → Body (m+3)) (u : Sphere (m+3))
    (full : (interior (projectedFace H u : Set (Space (m+2)))).Nonempty)
    (refH : faceRefines K H)
    (summand : ∀ i B, faceRefines K B → ∃ (c : ℝ≥0) (T : Body (m+3)), 0 < c ∧ (Fin.cons H D : Fin (m+1) → Body (m+3)) i = c • B + T) :
    0 < afVolume (projectedFace H u) (projectedFace H u) (fun j => projectedFace (D j) u) := by
  let P := projectedFace H u
  let E : Fin (m+1) → Body (m+2) := Fin.cons P (fun j => projectedFace (D j) u)
  obtain ⟨x,hx⟩ := exposedFace_nonempty H u.val
  let Q := pointBody (tangentCoordinates u x)
  have inc : (Q : Set (Space (m+2))) ⊆ (P : Set _) := by
    apply Set.singleton_subset_iff.mpr
    change tangentCoordinates u x ∈ (projectedFace H u : Set _)
    rw [coe_projectedFace_eq_image_tangentCoordinates]
    exact ⟨x,hx,rfl⟩
  have vP : 0 < bodyVolume P := ENNReal.toReal_pos
    (MeasureTheory.Measure.measure_pos_of_nonempty_interior MeasureTheory.volume full).ne' P.isCompact.measure_ne_top
  have vQ : bodyVolume Q = 0 := by
    change MeasureTheory.volume.real ({tangentCoordinates u x} : Set (Space (m+2))) = 0
    simp [MeasureTheory.measureReal_def]
  have bound := mixedVolume_lt_of_summands (fun F => (mixedAreaMeasure F).toMeasure) mixedAreaMeasure_represents inc
    (lt_of_eq_of_lt vQ vP) E (by
      intro k Y choice
      have eq : E k = projectedFace ((Fin.cons H D : Fin (m+1) → Body (m+3)) k) u := by
        refine Fin.cases ?_ (fun _ => ?_) k <;> rfl
      rw [eq]
      rcases choice with rfl|rfl
      · exact project_positive_summand _ H u (summand k H refH)
      · simpa only [projectedFace_pointBody] using
          project_positive_summand _ (pointBody x) u (summand k _ (faceRefines_pointBody K x)))
  rw [mixedVolume_point (Ks := Fin.cons Q E) 0 (tangentCoordinates u x) (Fin.cons_zero ..)] at bound
  exact bound
end AFEquality.FacetMatrix
end
end

section
noncomputable section
namespace AFEquality.FacetMatrix
open Set
open scoped RealInnerProductSpace
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem supportRegion_tight (K : Body n) (u : ι → Space n) (b : ι → ℝ)
    (hb : ∀ i, 0 < b i) (he : (K : Set _) = supportRegion u b) :
    (K : Set (Space n)) = supportRegion (fun i : {i // h K (u i) = b i} => u i) (fun i => b i) := by
  classical
  ext z
  constructor
  · exact fun hz i => (he ▸ hz : z ∈ supportRegion u b) i
  · intro hz
    by_contra hn
    have bad : ∃ i, b i < ⟪u i,z⟫ := by
      by_contra! hall
      exact hn (he.symm ▸ hall)
    obtain ⟨k,hk⟩ := bad
    let r := fun i => ⟪u i,z⟫ / b i
    obtain ⟨i,_,greatest⟩ := Finset.exists_max_image Finset.univ r ⟨k,Finset.mem_univ _⟩
    have hmax : 1 < r i := ((one_lt_div (hb k)).mpr hk).trans_le (greatest k (Finset.mem_univ _))
    have hr : 0 < r i := zero_lt_one.trans hmax
    let y := (r i)⁻¹ • z
    have ye (j : ι) : ⟪u j,y⟫ = ⟪u j,z⟫ / r i := by simp [y,div_eq_inv_mul,real_inner_smul_right]
    have hy : y ∈ supportRegion u b := by
      intro j
      rw [ye,div_le_iff₀ hr]
      have := (div_le_iff₀ (hb j)).mp (greatest j (Finset.mem_univ _))
      linarith only [this, mul_comm (b j) (r i)]
    have equality : ⟪u i,y⟫ = b i := by rw [ye,div_eq_iff hr.ne']; dsimp [r]; field_simp [(hb i).ne']
    have hyK : y ∈ (K : Set _) := by rw [he]; exact hy
    have ht : h K (u i) = b i := le_antisymm
      ((support_le K _).mpr fun x hx => (he ▸ hx : x ∈ supportRegion u b) i)
      (equality ▸ le_support K (innerSL ℝ (u i)) hyK)
    have bound := hz ⟨i,ht⟩
    exact hmax.not_ge ((div_le_one (hb i)).mpr bound)
theorem tight_presentation_simple (K : Body n) (u : ι → Space n) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion u b)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Bijective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫)) :
    Function.Injective (fun i : {i // h K (u i) = b i} => u i) ∧
    ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Bijective (fun y : Space n => fun i : activeSet
        (fun j : {i // h K (u i) = b i} => u j) (fun j => b j) x => ⟪u i.val.val,y⟫) := by
  classical
  let T := {i // h K (u i) = b i}
  constructor
  · intro j k eq
    change u j.val = u k.val at eq
    by_contra neq
    have ne : k.val ≠ j.val := fun e => neq (Subtype.ext e.symm)
    obtain ⟨x,hx,rest⟩ := exists_relative_interior_point K u b he (fun x h => (simple x h).2) j.val j.property
    have ht := rest k.val ne
    have hbj : b j.val = b k.val := j.property.symm.trans ((congrArg (h K) eq).trans k.property)
    rw [← eq, hx,hbj] at ht
    exact (lt_irrefl _ ht)
  · intro x hx
    let I := activeSet u b x
    let J := activeSet (fun j : T => u j) (fun j => b j) x
    have tight (i : I) : h K (u i) = b i := by
      have hi : ⟪u i,x⟫ = b i := (Finset.mem_filter.mp i.property).2
      exact le_antisymm ((support_le K _).mpr fun z hz => (he ▸ hz : z ∈ supportRegion u b) i)
        (hi ▸ le_support K (innerSL ℝ (u i)) hx.1)
    let e : I ≃ J :=
      { toFun i := ⟨⟨i,tight i⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp i.property).2⟩⟩
        invFun j := ⟨j.val.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp j.property).2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    constructor
    · intro y z hy
      apply (simple x hx).1
      exact funext fun i => congrFun hy (e i)
    · intro v
      obtain ⟨y,hy⟩ := (simple x hx).2 (fun i => v (e i))
      refine ⟨y,funext fun j => ?_⟩
      have H := congrFun hy (e.symm j)
      change ⟪u j.val.val,y⟫ = v (e (e.symm j)) at H
      simpa only [Equiv.apply_symm_apply] using H
end AFEquality.FacetMatrix
end
end

section
noncomputable section
namespace AFEquality.FacetMatrix
open Set
open scoped RealInnerProductSpace Pointwise
structure SimpleFacetChart (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  body : Body n
  poly : IsPolytope body
  centered : (0 : Space n) ∈ interior (body : Set _)
  normal : ι → Sphere n
  injective : Function.Injective normal
  present : (body : Set _) = supportRegion (fun i => (normal i).val) (fun i => h body (normal i).val)
  simple : ∀ x ∈ (body : Set (Space n)).extremePoints ℝ,
    Function.Bijective (fun y : Space n => fun i : activeSet (fun j => (normal j).val)
      (fun j => h body (normal j).val) x => ⟪(normal i).val,y⟫)
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem SimpleFacetChart.height_pos (A : SimpleFacetChart n ι) (i : ι) : 0 < h A.body (A.normal i).val := by
  apply support_pos_of_zero_mem_interior A.centered
  intro hv
  simpa [hv] using mem_sphere_zero_iff_norm.mp (A.normal i).property
theorem exists_simple_facet_chart (K : Body (n+1)) (poly : IsPolytope K)
    (centered : (0 : Space (n+1)) ∈ interior (K : Set _)) :
    ∃ (ι : Type) (ft : Fintype ι) (de : DecidableEq ι) (_ : Nonempty ι)
      (A : @SimpleFacetChart (n+1) ι ft de), faceRefines A.body K := by
  classical
  obtain ⟨u,b,R,he,hp,h0,hs,ref⟩ := exists_simple_refinement K poly centered
  let T := {i // h R (u i).val = b i}
  let un := fun i : T => u i
  have hb (i) : 0 < b i := lt_of_lt_of_le (support_pos_of_zero_mem_interior h0
    (fun hr => by simpa [hr] using mem_sphere_zero_iff_norm.mp (u i).property))
    ((support_le R _).mpr fun x hx => (he ▸ hx : x ∈ supportRegion (fun i => (u i).val) b) i)
  have tight := supportRegion_tight R _ b hb he
  obtain ⟨inj,simple⟩ := tight_presentation_simple R (fun i => (u i).val) b he hs
  have bh : (fun i : T => b i.val) = fun i => h R (un i).val := funext fun i => i.property.symm
  rw [bh] at tight simple
  have nonempty : Nonempty T := by
    by_contra hn
    letI : IsEmpty T := not_nonempty_iff.mp hn
    obtain ⟨x,hx⟩ := R.isCompact.extremePoints_nonempty R.nonempty
    obtain ⟨z,w,ne⟩ := exists_pair_ne (Space (n+1))
    apply ne
    apply (simple x hx).1
    exact funext fun j => isEmptyElim j.val
  exact ⟨T,inferInstance,inferInstance,nonempty,
    ⟨R,hp,h0,un,fun _ _ eq => inj (congrArg Subtype.val eq),tight,simple⟩,ref⟩
theorem SimpleFacetChart.signed_pencil (A : SimpleFacetChart n ι) (H : Body n)
    (B : Body n) (polyB : IsPolytope B) (refB : faceRefines A.body B)
    {t : ℝ} (ht : 0 < t) (hH : H = B+t • A.body) (v : ι → ℝ) :
    ∃ (P : Body n) (c : ℝ), IsPolytope P ∧ faceRefines A.body P ∧ 0 < c ∧
      ∀ i, h P (A.normal i).val - c*h H (A.normal i).val = v i := by
  obtain ⟨Q,a,ha,hQ,ref,_,coord⟩ :=
    signed_support_realization A.body (fun j => (A.normal j).val) (fun j => h A.body (A.normal j).val)
      A.height_pos A.present A.poly A.simple v
  let c := a/t
  have hc : 0 < c := div_pos ha ht
  have ct : c*t = a := div_mul_cancel₀ a ht.ne'
  refine ⟨Q+c • B,c,hQ.add (polyB.smul c),ref.add (refB.smul hc.le),hc,?_⟩
  intro i
  rw [hH,h_add,h_add,h_smul hc.le,h_smul ht.le,coord i rfl]
  nlinarith only [congrArg (fun r => r*h A.body (A.normal i).val) ct]
end AFEquality.FacetMatrix
end
end

section
noncomputable section
namespace AFEquality.FacetMatrix
open Set Filter
open scoped Topology RealInnerProductSpace
private theorem closed_cover_chain {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (B : Set X) (hB : IsPreconnected B) (F : ι → Set X) (closed : ∀ i, IsClosed (F i))
    (cover : ∀ x ∈ B, ∃ i, x ∈ F i) (hit : ∀ i, (B ∩ F i).Nonempty) (i j : ι) :
    Relation.ReflTransGen (fun a b => a ≠ b ∧ (B ∩ (F a ∩ F b)).Nonempty) i j := by
  classical
  let R := fun a b => a ≠ b ∧ (B ∩ (F a ∩ F b)).Nonempty
  let S := {k : ι | Relation.ReflTransGen R i k}
  by_contra hj
  let A := ⋃ k ∈ S, F k
  let C := ⋃ k ∈ Sᶜ, F k
  have ha : IsClosed A := S.toFinite.isClosed_biUnion fun k _ => closed k
  have hc : IsClosed C := Sᶜ.toFinite.isClosed_biUnion fun k _ => closed k
  have hb : B ⊆ A ∪ C := by
    intro x hx
    obtain ⟨k,hk⟩ := cover x hx
    by_cases h : k ∈ S
    · exact Or.inl (mem_iUnion₂.mpr ⟨k,h,hk⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨k,h,hk⟩)
  obtain ⟨xi,hxi,hix⟩ := hit i
  obtain ⟨xj,hxj,hjx⟩ := hit j
  obtain ⟨x,hx,hA,hC⟩ := isPreconnected_closed_iff.mp hB A C ha hc hb
    ⟨xi,hxi,mem_iUnion₂.mpr ⟨i,Relation.ReflTransGen.refl,hix⟩⟩
    ⟨xj,hxj,mem_iUnion₂.mpr ⟨j,hj,hjx⟩⟩
  obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp hA
  obtain ⟨l,hl,hxl⟩ := mem_iUnion₂.mp hC
  exact hl ((show Relation.ReflTransGen R i k from hk).tail
    ⟨fun e => hl (e ▸ hk),x,hx,hxk,hxl⟩)
theorem connected_facet_contacts {ι : Type*} [Fintype ι] {n : ℕ}
    (K : Body (n+2)) (u : ι → Space (n+2)) (b : ι → ℝ)
    (hb : ∀ i, 0 < b i) (h0 : (0 : Space (n+2)) ∈ interior (K : Set _))
    (he : (K : Set _) = supportRegion u b) (tight : ∀ i, h K (u i) = b i) (i j : ι) :
    Relation.ReflTransGen (fun a c => a ≠ c ∧ (exposedFace K (u a) ∩ exposedFace K (u c)).Nonempty) i j := by
  classical
  let B := frontier (K : Set (Space (n+2)))
  obtain ⟨e,_,_,eq⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    K.convex ⟨0,h0⟩ K.isCompact.isBounded
  have rank : 1 < Module.rank ℝ (Space (n+2)) := by
    apply lt_of_not_ge
    intro hn
    have h := (FiniteDimensional.finrank_le_iff_rank_le (K := ℝ)
      (V := Space (n+2)) (n := 1)).mpr (by simpa using hn)
    simp only [finrank_euclideanSpace_fin] at h
    omega
  have hB : IsPreconnected B := e.isInducing.isPreconnected_image.mp
    (eq ▸ isPreconnected_sphere rank 0 1)
  let F := fun i => exposedFace K (u i)
  have hc (i) : IsClosed (F i) := ((isExposed_exposedFace K (u i)).isCompact K.isCompact).isClosed
  have cover (x) (hx : x ∈ B) : ∃ i, x ∈ F i := by
    have hxK := K.isCompact.isClosed.closure_subset_iff.mpr Subset.rfl hx.1
    by_contra! hnone
    have strict (i) : ⟪u i,x⟫ < b i :=
      lt_of_le_of_ne ((he ▸ hxK : x ∈ supportRegion u b) i)
        (fun h => hnone i ⟨hxK,h.trans (tight i).symm⟩)
    apply hx.2
    rw [he]
    apply mem_interior_iff_mem_nhds.mpr
    apply eventually_all.2
    intro i
    have hlt : ∀ᶠ y : Space (n+2) in 𝓝 x, ⟪u i,y⟫ < b i :=
      (isOpen_lt (show Continuous (fun y => ⟪u i,y⟫) by fun_prop) continuous_const).mem_nhds (strict i)
    exact hlt.mono fun _ hy => hy.le
  have hit (i) : (B ∩ F i).Nonempty := by
    obtain ⟨x,hx⟩ := exposedFace_nonempty K (u i)
    refine ⟨x,⟨subset_closure hx.1,?_⟩,hx⟩
    intro hi
    have nh := mem_interior_iff_mem_nhds.mp hi
    have ht : Tendsto (fun t : ℝ => t • x) (𝓝[>] 1) (𝓝 x) := by
      have H : Continuous (fun t : ℝ => t • x) := by fun_prop
      simpa using ((H.tendsto 1).mono_left
        (show 𝓝[>] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds))
    have ev : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t := self_mem_nhdsWithin
    obtain ⟨t,ht1,htx⟩ := (ev.and (ht.eventually nh)).exists
    have hle := (he ▸ htx : t • x ∈ supportRegion u b) i
    rw [real_inner_smul_right,hx.2,tight] at hle
    linarith [mul_lt_mul_of_pos_right ht1 (hb i)]
  induction closed_cover_chain B hB F hc cover hit i j with
  | refl => exact .refl
  | tail _ edge ih =>
    obtain ⟨hne,x,_,ha,hc'⟩ := edge
    exact ih.tail ⟨hne,x,ha,hc'⟩
end AFEquality.FacetMatrix
end
end

section
noncomputable section
namespace AFEquality.FacetMatrix
open Set Matrix
open scoped Matrix Pointwise RealInnerProductSpace NNReal
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem swap_first_third (P Q H : Body (m+3)) (D : Fin m → Body (m+3)) :
    afVolume P Q (Fin.cons H D) = afVolume H Q (Fin.cons P D) := by
  unfold afVolume mixedVolume
  simp only [List.ofFn_cons]
  apply congrArg (fun r : ℝ => r / _)
  apply congrArg (fun f : Body (m+3) → ℝ => f 0)
  apply volumeDifferences_perm
  exact ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)).trans (List.Perm.swap _ _ _)
theorem af_on_simple_chart (A : SimpleFacetChart (m+3) ι)
    (H B : Body (m+3)) (D : Fin m → Body (m+3)) {r : ℝ} (hr : 0 < r)
    (hpencil : H = B+r • A.body) (polyB : IsPolytope B) (refB : faceRefines A.body B)
    (centerH : (0 : Space (m+3)) ∈ interior (H : Set _))
    (polyD : ∀ j, IsPolytope (D j)) (refD : ∀ j, faceRefines A.body (D j))
    (Dpen : ∀ j, ∃ (t : ℝ) (J : Body (m+3)), 0 < t ∧ D j = J+t • A.body)
    (lower : ∀ (S T : Body (m+2)) (F : Fin m → Body (m+2)), IsPolytope S → IsPolytope T →
      (∀ i, IsPolytope (F i)) → afVolume S S F * afVolume T T F ≤ afVolume S T F^2)
    (P Q : Body (m+3)) (pP : IsPolytope P) (pQ : IsPolytope Q)
    (rP : faceRefines A.body P) (rQ : faceRefines A.body Q) :
    afVolume P P (Fin.cons H D) * afVolume Q Q (Fin.cons H D) ≤ afVolume P Q (Fin.cons H D)^2 := by
  classical
  let G := A.body
  let u := A.normal
  let b := fun i => h G (u i).val
  let V := {L : Body (m+3) // IsPolytope L ∧ faceRefines G L}
  let s := fun L : V => fun i => h L.val (u i).val
  have polyH : IsPolytope H := hpencil ▸ polyB.add (A.poly.smul r)
  have refH : faceRefines G H := hpencil ▸ refB.add ((faceRefines.refl G).smul hr.le)
  let hH : V := ⟨H,polyH,refH⟩
  let p : V := ⟨P,pP,rP⟩
  let q : V := ⟨Q,pQ,rQ⟩
  have pres : (G : Set _) = supportRegion (fun i => (u i).val) b := A.present
  obtain ⟨X,a,ha,polyX,refs,coord⟩ := exists_support_basis G (fun i => (u i).val) b
    A.height_pos pres A.poly A.simple
  let M := supportMatrix G H D u X a
  have row (L : V) (i : ι) : (M *ᵥ s L) i = facetRow H D (u i) L.val :=
    supportMatrix_mulVec G H D u b pres (fun x hx => (A.simple x hx).1) X a
      (fun j => (ha j).le) (fun j => (refs j).1) coord L.val L.property.2 i
  have calc_pair (L T : V) : s L ⬝ᵥ (M *ᵥ s T) = afVolume L.val T.val (Fin.cons H D) := by
    change (∑ i, h L.val (u i).val * (M *ᵥ s T) i) = _
    simp_rw [row]
    exact mixed_pairing_from_rows G H D u b pres A.centered A.injective (fun x hx => (A.simple x hx).1)
      polyH polyD refH refD L.val T.val T.property.1 T.property.2
  have sym (L T : V) : s L ⬝ᵥ (M *ᵥ s T) = s T ⬝ᵥ (M *ᵥ s L) := by
    rw [calc_pair,calc_pair,afVolume_comm]
  choose S t pS rS ht coordS using A.signed_pencil H B polyB refB hr hpencil
  let sv := fun v : ι → ℝ => (⟨S v,pS v,rS v⟩ : V)
  have signed (v : ι → ℝ) : v = s (sv v) - t v • s hH := funext fun i => (coordS v i).symm
  have symmetric := isSymm_of_signed_support M s hH (fun v => ⟨sv v,t v,signed v⟩) sym
  have pencil (k : Fin (m+1)) : ∃ (t : ℝ) (J : Body (m+3)), 0 < t ∧ (Fin.cons H D : Fin (m+1) → Body (m+3)) k = J+t • G :=
    Fin.cases ⟨r,B,hr,hpencil⟩ Dpen k
  have summand (k) (Y : Body (m+3)) (ref : faceRefines G Y) :=
    summand_of_positive_pencil G ((Fin.cons H D : Fin (m+1) → Body (m+3)) k) Y (fun i => (u i).val) b A.height_pos pres A.poly A.simple ref (pencil k)
  have weight (i j) (ne : i ≠ j) := supportMatrix_positive_on_contacts G H D u b pres A.simple
    (fun _ => rfl) X a ha (fun j => (refs j).1) (fun j i => coord j i rfl) summand i j ne
  have conn (i j : ι) : Relation.ReflTransGen (fun i j => 0 < M i j) i j := by
    induction connected_facet_contacts G (fun i => (u i).val) b A.height_pos A.centered pres (fun _ => rfl) i j with
    | refl => exact .refl
    | tail _ edge ih => exact ih.tail ((weight _ _ edge.1).2 edge.2)
  let F := fun i j => projectedFace (D j) (u i)
  have full (i : ι) : (interior (projectedFace H (u i) : Set (Space (m+2)))).Nonempty := by
    have fi := projectedFace_interior_of_simple G u b pres (fun x hx => (A.simple x hx).2) i rfl
    rw [hpencil,projectedFace_add,projectedFace_smul _ _ hr]
    obtain ⟨x,hx⟩ := (projectedFace B (u i)).nonempty
    obtain ⟨y,hy⟩ := fi
    apply Exists.intro (x+r • y)
    apply mem_interior_body_add _ _ hx
    rw [ConvexBody.coe_smul,interior_smul₀ hr.ne']
    exact smul_mem_smul_set hy
  have expd (P Q : V) : s P ⬝ᵥ (M *ᵥ s Q) =
      ∑ i, s hH i * (afVolume (projectedFace P.val (u i)) (projectedFace Q.val (u i)) (F i) / (m+3 : ℝ)) := by
    rw [calc_pair,swap_first_third]
    exact (mixed_pairing_from_rows G P.val D u b pres A.centered A.injective
      (fun x hx => (A.simple x hx).1) P.property.1 polyD P.property.2 refD H Q.val Q.property.1 Q.property.2).symm.trans
      (Finset.sum_congr rfl fun i _ => by
        change h H (u i).val * (afVolume _ _ _ / _) = _
        rw [afVolume_comm])
  have hi := alexandrov_fenchel_of_projected_facets u H D polyH polyD lower (s hH) (fun _ => rfl) centerH
    M symmetric (fun i j n => (weight i j n).1) conn S pS t F (fun _ _ => rfl)
    (fun i => facetRow_self_positive G H D (u i) (full i) refH summand) (row hH)
    (fun v i => by
      conv_lhs => rw [signed v,Matrix.mulVec_sub,Matrix.mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,row,row]
      dsimp only [facetRow,sv,hH,F]
      ring)
    (fun v => by
      have e := quadratic_of_signed_chart M s hH
        (fun i L T => afVolume (projectedFace L.val (u i)) (projectedFace T.val (u i)) (F i) / (m+3:ℝ)) (s hH)
        sym expd v (sv v) (t v) (signed v)
      apply e.trans
      exact Finset.sum_congr rfl (fun i _ => by dsimp only [sv,hH]; ring))
    (s p) (s q) (by rw [calc_pair]; exact afVolume_nonneg_of_measure (mixedAreaMeasure_represents _) _)
  simpa only [calc_pair] using hi
end AFEquality.FacetMatrix
end
end

section
noncomputable section
namespace AFEquality
namespace Extrusion
open Set MeasureTheory
open scoped Pointwise NNReal
variable {n : ℕ}
private def fiber {X : Type*} (T : Set (ℝ × X)) (y : X) : Set ℝ :=
  (fun t => (t,y)) ⁻¹' T
private theorem interval_add {a b r : ℝ} (hab : a ≤ b) (hr : 0 ≤ r) :
    Icc a b + Icc 0 r = Icc a (b+r) := by
  ext t
  constructor
  · rintro ⟨x, ⟨hx,hx'⟩, z, ⟨hz,hz'⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨ht,ht'⟩
    by_cases h : t ≤ b
    · exact ⟨t,⟨ht,h⟩,0,⟨le_rfl,hr⟩,add_zero _⟩
    · exact ⟨b,⟨hab,le_rfl⟩,t-b,⟨by linarith,by linarith⟩,by ring⟩
private theorem fiber_add {X : Type*} [AddZeroClass X] (T : Set (ℝ × X)) (r : ℝ) (y : X) :
    fiber (T + Icc 0 r ×ˢ {0}) y = fiber T y + Icc 0 r := by
  ext t
  constructor
  · rintro ⟨⟨x,p⟩,hp,⟨z,q⟩,⟨hz,hq⟩,he⟩
    obtain rfl : q = 0 := hq
    obtain rfl : p = y := by simpa using congrArg Prod.snd he
    exact ⟨x,hp,z,hz,congrArg Prod.fst he⟩
  · rintro ⟨x,hx,z,hz,rfl⟩
    exact ⟨(x,y),hx,(z,0),⟨hz,rfl⟩,by simp⟩
theorem volume_extrude (T : Set (ℝ × (Fin n → ℝ))) (hc : IsCompact T) (hv : Convex ℝ T)
    {r : ℝ} (hr : 0 ≤ r) :
    volume (T + Icc 0 r ×ˢ {0}) = volume T + ENNReal.ofReal r * volume (Prod.snd '' T) := by
  classical
  let P := Prod.snd '' T
  have hP : MeasurableSet P := (hc.image continuous_snd).measurableSet
  have hT : MeasurableSet (T + Icc 0 r ×ˢ {0}) :=
    (hc.add (isCompact_Icc.prod isCompact_singleton)).measurableSet
  have per (y : Fin n → ℝ) :
      volume (fiber (T + Icc 0 r ×ˢ {0}) y) =
        volume (fiber T y) + P.indicator (fun _ => ENNReal.ofReal r) y := by
    rw [fiber_add]
    by_cases hy : y ∈ P
    · obtain ⟨⟨x,p⟩,hx,rfl⟩ := hy
      have hne : (fiber T p).Nonempty := ⟨x,hx⟩
      have hcompact : IsCompact (fiber T p) := by
        apply (hc.image continuous_fst).of_isClosed_subset
          (hc.isClosed.preimage (Continuous.prodMk_left p))
        exact fun t ht => ⟨(t,p),ht,rfl⟩
      have hconv : Convex ℝ (fiber T p) := by
        intro a ha b hb s t hs ht hst
        have hh := hv ha hb hs ht hst
        simpa [fiber, ← add_smul, hst] using hh
      have he := eq_Icc_of_connected_compact (hconv.isConnected hne) hcompact
      have hab := csInf_le_csSup hne hcompact.bddBelow hcompact.bddAbove
      have hp : p ∈ P := ⟨(x,p),hx,rfl⟩
      rw [indicator_of_mem hp, he, interval_add hab hr, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_add (sub_nonneg.mpr hab) hr]
      congr 1
      ring
    · have hempty : fiber T y = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => hy ⟨(x,y),hx,rfl⟩
      simp [hempty, hy]
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hT, Measure.prod_apply_symm hc.measurableSet]
  change (∫⁻ y, volume (fiber (T + Icc 0 r ×ˢ {0}) y)) = _
  simp_rw [per]
  have hm : Measurable (fun y => volume (fiber T y)) := measurable_measure_prodMk_right hc.measurableSet
  rw [lintegral_add_left hm,
    lintegral_indicator hP, setLIntegral_const]
  simp [P, fiber]
private def split (i : Fin (n+1)) : Space (n+1) →ₗ[ℝ] ℝ × (Fin n → ℝ) where
  toFun x := (x i, fun j => x (i.succAbove j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private def splitEquiv (i : Fin (n+1)) : Space (n+1) ≃ᵐ ℝ × (Fin n → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i)
private theorem split_volume (i : Fin (n+1)) (T : Set (Space (n+1))) :
    volume (split i '' T) = volume T := by
  have hp : MeasurePreserving (splitEquiv i) volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).comp
      (PiLp.volume_preserving_ofLp (Fin (n+1)))
  change volume (splitEquiv i '' T) = _
  rw [MeasurableEquiv.image_eq_preimage_symm]
  exact hp.symm.measure_preimage_equiv T
private def axis (i : Fin (n+1)) : ℝ →ₗ[ℝ] Space (n+1) :=
  LinearMap.toSpanSingleton ℝ _ (PiLp.single 2 i (1 : ℝ))
private theorem split_axis (i : Fin (n+1)) (t : ℝ) : split i (axis i t) = (t,0) := by
  apply Prod.ext
  · change (axis i t).ofLp i = t
    simp [axis]
  · funext j
    change (axis i t).ofLp (i.succAbove j) = 0
    simp [axis, Fin.succAbove_ne]
def axisSegment (i : Fin (n+1)) (r : ℝ≥0) : Body (n+1) :=
  ⟨axis i '' Icc 0 (r:ℝ), (convex_Icc _ _).linear_image _,
    isCompact_Icc.image (axis i).continuous_of_finiteDimensional,
    (nonempty_Icc.mpr r.2).image _⟩
def dropCoordinate (i : Fin (n+1)) : Space (n+1) →ₗ[ℝ] Space n where
  toFun x := WithLp.toLp 2 (fun j => x (i.succAbove j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def project (i : Fin (n+1)) (K : Body (n+1)) : Body n :=
  ⟨dropCoordinate i '' (K : Set _), K.convex.linear_image _,
    K.isCompact.image (dropCoordinate i).continuous_of_finiteDimensional, K.nonempty.image _⟩
theorem project_add (i : Fin (n+1)) (K L : Body (n+1)) :
    project i (K+L) = project i K + project i L :=
  SetLike.coe_injective (Set.image_add (dropCoordinate i))
@[simp] theorem project_zero (i : Fin (n+1)) : project i 0 = 0 := by
  apply SetLike.coe_injective
  change dropCoordinate i '' {0} = {0}
  simp
theorem bodyVolume_add_axisSegment (K : Body (n+1)) (i : Fin (n+1)) (r : ℝ≥0) :
    bodyVolume (K + axisSegment i r) = bodyVolume K + r * bodyVolume (project i K) := by
  let T := split i '' (K : Set _)
  have hseg : split i '' (axisSegment i r : Set (Space (n+1))) = Icc 0 (r:ℝ) ×ˢ {0} := by
    change split i '' (axis i '' Icc 0 (r:ℝ)) = _
    rw [image_image]
    simp only [split_axis]
    exact prod_singleton.symm
  have hproj : volume (Prod.snd '' T) = volume (project i K : Set (Space n)) := by
    let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
    have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin n)
    have hp : (project i K : Set (Space n)) = e '' (Prod.snd '' T) := by
      dsimp only [T]
      rw [image_image, image_image]
      rfl
    rw [hp, e.image_eq_preimage_symm, he.symm.measure_preimage_equiv]
  have eq := volume_extrude T (K.isCompact.image (split i).continuous_of_finiteDimensional)
    (K.convex.linear_image (split i)) r.2
  rw [hproj] at eq
  dsimp only [T] at eq
  rw [split_volume] at eq
  have big : volume ((K + axisSegment i r : Body (n+1)) : Set (Space (n+1))) =
      volume (K : Set (Space (n+1))) + ENNReal.ofReal r * volume (project i K : Set (Space n)) := by
    rw [← split_volume i, ConvexBody.coe_add, Set.image_add, hseg]
    exact eq
  have realEq := congrArg ENNReal.toReal big
  rw [ENNReal.toReal_add K.isCompact.measure_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (project i K).isCompact.measure_ne_top),
    ENNReal.toReal_mul] at realEq
  simpa [bodyVolume, measureReal_def] using realEq
private theorem differences_axis (Ks : List (Body (n+1))) (K : Body (n+1))
    (i : Fin (n+1)) (r : ℝ≥0) :
    volumeDifferences (Ks ++ [axisSegment i r]) K =
      (r:ℝ) * volumeDifferences (Ks.map (project i)) (project i K) := by
  induction Ks generalizing K with
  | nil =>
    change bodyVolume (K + axisSegment i r) - bodyVolume K = _
    rw [bodyVolume_add_axisSegment]
    change bodyVolume K + (r:ℝ) * bodyVolume (project i K) - bodyVolume K =
      (r:ℝ) * bodyVolume (project i K)
    ring
  | cons a as ih =>
    change volumeDifferences (as ++ [axisSegment i r]) (K+a) -
      volumeDifferences (as ++ [axisSegment i r]) K =
      (r:ℝ) * (volumeDifferences (as.map (project i)) (project i K + project i a) -
        volumeDifferences (as.map (project i)) (project i K))
    rw [ih, ih, project_add, mul_sub]
theorem mixedVolume_axisSegment (i : Fin (n+1)) (r : ℝ≥0) (Ks : Fin n → Body (n+1)) :
    ((n+1 : ℕ) : ℝ) * mixedVolume (Fin.cons (axisSegment i r) Ks) =
      (r:ℝ) * mixedVolume (project i ∘ Ks) := by
  unfold mixedVolume
  rw [List.ofFn_cons, volumeDifferences_perm (List.perm_append_singleton _ _).symm, differences_axis, project_zero,
    List.map_ofFn, Nat.factorial_succ, Nat.cast_mul]
  field_simp
end Extrusion
end AFEquality
end
end

section
noncomputable section
namespace AFEquality
namespace Planar
open Set MeasureTheory
open scoped Pointwise
private def fiber (S : Set (ℝ × ℝ)) (x : ℝ) : Set ℝ := (fun y => (x,y)) ⁻¹' S
private def width (S : Set (ℝ × ℝ)) (x : ℝ) := volume.real (fiber S x)
private theorem fiber_compact {S : Set (ℝ × ℝ)} (hs : IsCompact S) (x : ℝ) : IsCompact (fiber S x) :=
  (hs.image continuous_snd).of_isClosed_subset (hs.isClosed.preimage (Continuous.prodMk_right x))
    (fun y hy => ⟨(x,y),hy,rfl⟩)
private theorem exists_interval {S : Set ℝ} (hs : IsCompact S) (hc : Convex ℝ S) (hn : S.Nonempty) :
    ∃ a b : ℝ, a ≤ b ∧ S = Icc a b :=
  ⟨sInf S, sSup S, csInf_le_csSup hn hs.bddBelow hs.bddAbove, eq_Icc_of_connected_compact (hc.isConnected hn) hs⟩
private theorem fiber_interval {S : Set (ℝ × ℝ)} (hs : IsCompact S) (hc : Convex ℝ S) {x : ℝ}
    (hx : x ∈ Prod.fst '' S) : ∃ a b : ℝ, a ≤ b ∧ fiber S x = Icc a b := by
  obtain ⟨⟨u,y⟩,hy,rfl⟩ := hx
  apply exists_interval (fiber_compact hs u) _ ⟨y,hy⟩
  intro v hv w hw a b ha hb hab
  change (u, a • v + b • w) ∈ S
  convert hc hv hw ha hb hab using 1
  ext <;> simp
  rw [← add_mul, hab, one_mul]
private theorem integral_width {S : Set (ℝ × ℝ)} (hs : IsCompact S) :
    Integrable (width S) ∧ (∫ x, width S x) = volume.real S := by
  have hi : Integrable (S.indicator (1 : ℝ × ℝ → ℝ)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, integrable_indicator_iff hs.measurableSet]
    exact integrableOn_const hs.measure_lt_top.ne
  have he (x : ℝ) : (∫ y : ℝ, S.indicator (1 : ℝ × ℝ → ℝ) (x,y)) = width S x :=
    integral_indicator_one (hs.measurableSet.preimage (by fun_prop : Measurable (fun y : ℝ => (x,y))))
  constructor
  · simpa only [he] using hi.integral_prod_left
  · rw [← integral_indicator_one hs.measurableSet, Measure.volume_eq_prod, integral_prod _ hi]
    simp_rw [he]
private theorem width_add {S T : Set (ℝ × ℝ)} (hs : IsCompact S) (ht : IsCompact T)
    (hsc : Convex ℝ S) (htc : Convex ℝ T) {x y : ℝ}
    (hx : x ∈ Prod.fst '' S) (hy : y ∈ Prod.fst '' T) :
    width S x + width T y ≤ width (S+T) (x+y) := by
  obtain ⟨a,b,hab,he⟩ := fiber_interval hs hsc hx
  obtain ⟨c,d,hcd,hf⟩ := fiber_interval ht htc hy
  have inc : Icc (a+c) (b+d) ⊆ fiber (S+T) (x+y) := by
    rintro z ⟨hz,hz'⟩
    by_cases h : z ≤ b+c
    · have hu : z-c ∈ fiber S x := he ▸ ⟨by linarith, by linarith⟩
      have hv : c ∈ fiber T y := hf ▸ ⟨le_rfl,hcd⟩
      exact ⟨(x,z-c),hu,(y,c),hv,by ext <;> simp⟩
    · have hu : b ∈ fiber S x := he ▸ ⟨hab,le_rfl⟩
      have hv : z-b ∈ fiber T y := hf ▸ ⟨by linarith,by linarith⟩
      exact ⟨(x,b),hu,(y,z-b),hv,by ext <;> simp⟩
  have H := measureReal_mono (μ := volume) inc (fiber_compact (hs.add ht) _).measure_lt_top.ne
  simp only [width, he, hf, Real.volume_real_Icc_of_le hab, Real.volume_real_Icc_of_le hcd]
  rw [Real.volume_real_Icc_of_le (add_le_add hab hcd)] at H
  linarith
private theorem outside {S : Set (ℝ × ℝ)} {x : ℝ} (hx : x ∉ Prod.fst '' S) : width S x = 0 := by
  have he : fiber S x = ∅ := eq_empty_iff_forall_notMem.mpr (fun y hy => hx ⟨(x,y),hy,rfl⟩)
  simp [width, he]
private theorem affine_integral {S : Set (ℝ × ℝ)} (hs : IsCompact S) {r : ℝ} (hr : 0 < r) (a : ℝ) :
    Integrable (fun t : ℝ => width S (a + r*t)) ∧
    (∫ t : ℝ, width S (a + r*t)) = volume.real S / r := by
  have hi := (measurePreserving_add_left volume a).integrable_comp_of_integrable (integral_width hs).1
  constructor
  · exact (integrable_comp_mul_left_iff (fun z => width S (a+z)) hr.ne').2 hi
  · rw [Measure.integral_comp_mul_left (fun z => width S (a+z)), integral_add_left_eq_self,
      abs_of_pos (inv_pos.mpr hr), (integral_width hs).2]
    simp [div_eq_inv_mul]
private theorem shadow {S : Set (ℝ × ℝ)} (hs : IsCompact S) (hsc : Convex ℝ S) (hn : S.Nonempty) :
    ∃ a b : ℝ, a ≤ b ∧ Prod.fst '' S = Icc a b :=
  exists_interval (hs.image continuous_fst) (hsc.linear_image (LinearMap.fst ℝ ℝ ℝ)) (hn.image _)
private theorem area_zero_of_shadow_point {S : Set (ℝ × ℝ)} {a : ℝ}
    (hs : Prod.fst '' S = Icc a a) : volume.real S = 0 := by
  have inc : S ⊆ ({a} : Set ℝ) ×ˢ (univ : Set ℝ) := by
    intro p hp
    have hx : p.1 ∈ Icc a a := hs ▸ ⟨p,hp,rfl⟩
    exact ⟨le_antisymm hx.2 hx.1, mem_univ _⟩
  have hz := measure_mono_null inc (by simp [Measure.volume_eq_prod] : volume (({a} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0)
  simp [measureReal_def, hz]
theorem bonnesen {S T : Set (ℝ × ℝ)} (hs : IsCompact S) (ht : IsCompact T)
    (hsc : Convex ℝ S) (htc : Convex ℝ T) {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hS : Prod.fst '' S = Icc a b) (hT : Prod.fst '' T = Icc c d) :
    volume.real S / (b-a) + volume.real T / (d-c) ≤ volume.real (S+T) / ((b-a)+(d-c)) := by
  have hw := sub_pos.mpr hab
  have hv := sub_pos.mpr hcd
  have ha := affine_integral hs hw a
  have hb := affine_integral ht hv c
  have hc := affine_integral (hs.add ht) (add_pos hw hv) (a+c)
  rw [←ha.2, ←hb.2, ←hc.2, ←integral_add ha.1 hb.1]
  apply integral_mono (ha.1.add hb.1) hc.1
  intro t
  change width S (a+(b-a)*t) + width T (c+(d-c)*t) ≤ width (S+T) ((a+c)+((b-a)+(d-c))*t)
  have pos_iff (l w : ℝ) (hw : 0 < w) : l+w*t ∈ Icc l (l+w) ↔ t ∈ Icc 0 1 := by
    simp only [mem_Icc, le_add_iff_nonneg_right, add_le_add_iff_left, mul_nonneg_iff_of_pos_left hw]
    exact and_congr_right fun _ => by simpa only [mul_one] using (mul_le_mul_iff_right₀ hw : w*t ≤ w*1 ↔ t ≤ 1)
  have haend : a+(b-a) = b := by ring
  have hcend : c+(d-c) = d := by ring
  have eS : a+(b-a)*t ∈ Prod.fst '' S ↔ t ∈ Icc 0 1 := by simpa only [hS, haend] using pos_iff a (b-a) hw
  have eT : c+(d-c)*t ∈ Prod.fst '' T ↔ t ∈ Icc 0 1 := by simpa only [hT, hcend] using pos_iff c (d-c) hv
  by_cases h : t ∈ Icc (0 : ℝ) 1
  · rw [show (a+c)+((b-a)+(d-c))*t = (a+(b-a)*t)+(c+(d-c)*t) by ring]
    exact width_add hs ht hsc htc (eS.2 h) (eT.2 h)
  · rw [outside (fun hx => h (eS.1 hx)), outside (fun hy => h (eT.1 hy)), add_zero]
    exact ENNReal.toReal_nonneg
private theorem mixed_area_bound {S T : Set (ℝ × ℝ)} (hs : IsCompact S) (ht : IsCompact T)
    (hsc : Convex ℝ S) (htc : Convex ℝ T) (hne : S.Nonempty) (htne : T.Nonempty) :
    volume.real S * volume.real T ≤ ((volume.real (S+T) - volume.real S - volume.real T)/2)^2 := by
  obtain ⟨a,b,hab,hS⟩ := shadow hs hsc hne
  obtain ⟨c,d,hcd,hT⟩ := shadow ht htc htne
  rcases hab.eq_or_lt with rfl | hab
  · rw [area_zero_of_shadow_point hS, zero_mul]; positivity
  rcases hcd.eq_or_lt with rfl | hcd
  · rw [area_zero_of_shadow_point hT, mul_zero]; positivity
  let A := volume.real S
  let B := volume.real T
  let C := volume.real (S+T) - A - B
  let w := b-a
  let v := d-c
  have hw : 0 < w := sub_pos.mpr hab
  have hv : 0 < v := sub_pos.mpr hcd
  have H := (le_div_iff₀ (add_pos hw hv)).mp (bonnesen hs ht hsc htc hab hcd hS hT)
  let u := A*v/w
  let z := B*w/v
  have he : (A/w + B/v)*(w+v) = A + B + (u+z) := by dsimp [u,z]; field_simp; ring
  change (A/w+B/v)*(w+v) ≤ _ at H
  rw [he] at H
  have hC : u+z ≤ C := by dsimp [C]; linarith
  have hu : 0 ≤ u := div_nonneg (mul_nonneg ENNReal.toReal_nonneg hv.le) hw.le
  have hz : 0 ≤ z := div_nonneg (mul_nonneg ENNReal.toReal_nonneg hw.le) hv.le
  have hp : u*z = A*B := by dsimp [u,z]; field_simp
  change A*B ≤ (C/2)^2
  nlinarith only [mul_self_le_mul_self (add_nonneg hu hz) hC, sq_nonneg (u-z), hp]
private def coord : Space 2 →ₗ[ℝ] ℝ × ℝ where
  toFun x := (x 0,x 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private theorem coord_volume (K : Body 2) : volume.real (coord '' (K : Set _)) = bodyVolume K := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  change (volume (e '' (K : Set _))).toReal = _
  rw [MeasurableEquiv.image_eq_preimage_symm, hp.symm.measure_preimage_equiv]
  rfl
private theorem afVolume_eq (K L : Body 2) (C : Fin 0 → Body 2) :
    afVolume K L C = (bodyVolume (K+L) - bodyVolume K - bodyVolume L)/2 := by
  have hz : bodyVolume (0 : Body 2) = 0 := by
    change (volume ({0} : Set (Space 2))).toReal = 0
    simp
  simp [afVolume, mixedVolume, volumeDifferences, fwdDiff, hz, Nat.factorial]
private theorem afVolume_self (K : Body 2) (C : Fin 0 → Body 2) : afVolume K K C = bodyVolume K := by
  rw [afVolume_eq, ← two_nsmul, bodyVolume_nsmul]
  norm_num; ring
theorem alexandrov_fenchel (K L : Body 2) (C : Fin 0 → Body 2) :
    afVolume K K C * afVolume L L C ≤ afVolume K L C ^ 2 := by
  rw [afVolume_self, afVolume_self, afVolume_eq]
  have h := mixed_area_bound (K.isCompact.image coord.continuous_of_finiteDimensional)
    (L.isCompact.image coord.continuous_of_finiteDimensional) (K.convex.linear_image coord)
    (L.convex.linear_image coord) (K.nonempty.image coord) (L.nonempty.image coord)
  rw [← Set.image_add coord] at h
  rw [← ConvexBody.coe_add, coord_volume, coord_volume, coord_volume] at h
  exact h
end Planar
namespace Extrusion
open scoped NNReal
theorem afVolume_axisSegment_reference {m : ℕ} (i : Fin (m+3)) (r : ℝ≥0)
    (K L : Body (m+3)) (D : Fin m → Body (m+3)) :
    ((m+3 : ℕ) : ℝ) * afVolume K L (Fin.cons (axisSegment i r) D) =
      (r : ℝ) * afVolume (project i K) (project i L) (project i ∘ D) := by
  have swap : afVolume K L (Fin.cons (axisSegment i r) D) =
      mixedVolume (Fin.cons (axisSegment i r) (Fin.cons K (Fin.cons L D))) := by
    unfold afVolume mixedVolume
    simp only [List.ofFn_cons]
    rw [volumeDifferences_perm (((List.Perm.swap _ _ _).cons K).trans (List.Perm.swap _ _ _))]
  rw [swap, mixedVolume_axisSegment]
  simp only [Fin.comp_cons, afVolume]
theorem alexandrov_fenchel_axisSegment_reference {m : ℕ} (i : Fin (m+3)) (r : ℝ≥0)
    (K L : Body (m+3)) (D : Fin m → Body (m+3))
    (h : afVolume (project i K) (project i K) (project i ∘ D) *
      afVolume (project i L) (project i L) (project i ∘ D) ≤
      afVolume (project i K) (project i L) (project i ∘ D)^2) :
    afVolume K K (Fin.cons (axisSegment i r) D) * afVolume L L (Fin.cons (axisSegment i r) D) ≤
      afVolume K L (Fin.cons (axisSegment i r) D)^2 := by
  have hd : 0 < ((m+3 : ℕ) : ℝ)^2 := by positivity
  apply (mul_le_mul_iff_right₀ hd).mp
  have ht := mul_le_mul_of_nonneg_left h (sq_nonneg (r : ℝ))
  linear_combination (norm := (ring_nf; exact le_rfl)) ht +
    (((m+3 : ℕ) : ℝ) * afVolume L L (Fin.cons (axisSegment i r) D)) * afVolume_axisSegment_reference i r K K D +
    ((r : ℝ) * afVolume (project i K) (project i K) (project i ∘ D)) * afVolume_axisSegment_reference i r L L D -
    (((m+3 : ℕ) : ℝ) * afVolume K L (Fin.cons (axisSegment i r) D) +
      (r : ℝ) * afVolume (project i K) (project i L) (project i ∘ D)) * afVolume_axisSegment_reference i r K L D
theorem alexandrov_fenchel_segment_three (i : Fin 3) (r : ℝ≥0) (K L : Body 3) :
    afVolume K K (fun _ : Fin 1 => axisSegment i r) * afVolume L L (fun _ : Fin 1 => axisSegment i r) ≤
      afVolume K L (fun _ : Fin 1 => axisSegment i r)^2 := by
  let D : Fin 0 → Body 3 := Fin.elim0
  have he : (fun _ : Fin 1 => axisSegment i r) = Fin.cons (axisSegment i r) D :=
    funext fun j => Fin.cases rfl (fun t => t.elim0) j
  rw [he]
  exact alexandrov_fenchel_axisSegment_reference i r K L D (Planar.alexandrov_fenchel ..)
end Extrusion
end AFEquality
end
end

section
noncomputable section
namespace AFEquality
open Set Filter
open scoped Topology Pointwise
open FacetMatrix
theorem alexandrov_fenchel (m : ℕ) (K L : Body (m+2)) (C : Fin m → Body (m+2)) :
    afVolume K K C * afVolume L L C ≤ afVolume K L C ^ 2 := by
  induction m with
  | zero => exact Planar.alexandrov_fenchel K L C
  | succ m ih =>
    apply af_of_common_fan_polytopes _ K L C
    intro R polyR centerR P Q E common
    obtain ⟨ι,ft,de,ne,A,ref⟩ := exists_simple_facet_chart R polyR centerR
    letI := ft
    letI := de
    letI := ne
    let all : Fin (m+3) → Body (m+3) := Fin.cons P (Fin.cons Q E)
    have data (i) : IsPolytope (all i) ∧ faceRefines A.body (all i) := by
      obtain ⟨poly,_,hr,_⟩ := common (all i) ⟨i,rfl⟩
      exact ⟨poly,ref.trans hr⟩
    have pol (i) : IsPolytope (E i) := (data i.succ.succ).1
    have rf (i) : faceRefines A.body (E i) := (data i.succ.succ).2
    obtain ⟨x,hx⟩ := (E 0).nonempty
    let B := E 0 + pointBody (-x)
    have origin : (0 : Space (m+3)) ∈ B := ⟨x,hx,-x,rfl,add_neg_cancel _⟩
    have pB := (pol 0).add (isPolytope_pointBody (-x))
    let H := fun t : ℝ => B + t • A.body
    let D := fun (t : ℝ) (i : Fin m) => E i.succ + t • A.body
    let F : ℝ → Fin (m+1) → Body (m+3) := fun t => Fin.cons (H t) (D t)
    let C' : Fin (m+1) → Body (m+3) := Fin.cons B (Fin.tail E)
    have lim (B : Body (m+3)) : Tendsto (fun t : ℝ => B+t • A.body) (𝓝[>] 0) (𝓝 B) := by
      have H : Tendsto (fun t : ℝ => B+t • A.body) (𝓝 0) (𝓝 (B+0)) :=
        ((continuous_body_add _).tendsto (B,0)).comp
          (tendsto_const_nhds.prodMk_nhds (tendsto_smul_body_zero A.body))
      simpa using H.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    have limit (Y Z : Body (m+3)) : Tendsto (fun t : ℝ => afVolume Y Z (F t))
        (𝓝[>] 0) (𝓝 (afVolume Y Z C')) := by
      apply (continuous_mixedVolume (m+3)).continuousAt.tendsto.comp
      apply tendsto_pi_nhds.2
      intro i
      exact Fin.cases tendsto_const_nhds (fun j => Fin.cases tendsto_const_nhds
        (fun k => Fin.cases (lim B) (fun l => lim (E l.succ)) k) j) i
    have remove_translation (Y Z : Body (m+3)) : afVolume Y Z C' = afVolume Y Z E := by
      change afVolume Y Z (Fin.cons (E 0 + pointBody (-x)) (Fin.tail E)) = _
      rw [swap_first_third,afVolume_translate,swap_first_third,Fin.cons_self_tail]
    have approx : afVolume P P C' * afVolume Q Q C' ≤ afVolume P Q C'^2 := by
      apply le_of_tendsto_of_tendsto ((limit P P).mul (limit Q Q)) ((limit P Q).pow 2)
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht
      have cen : (0 : Space (m+3)) ∈ interior (H t : Set _) := by
        simpa [H] using mem_interior_body_add B (t • A.body) origin (smul_body_centered _ A.centered ht)
      exact af_on_simple_chart A (H t) B (D t) ht rfl pB ((rf 0).add (faceRefines_pointBody A.body (-x))) cen
        (fun j => (pol j.succ).add (A.poly.smul t)) (fun j => (rf j.succ).add ((faceRefines.refl A.body).smul ht.le))
        (fun j => ⟨t,E j.succ,ht,rfl⟩) (fun Y Z F _ _ _ => ih Y Z F)
        P Q (data 0).1 (data (0 : Fin (m+2)).succ).1 (data 0).2 (data (0 : Fin (m+2)).succ).2
    simpa only [remove_translation] using approx
end AFEquality
end
end

section
noncomputable section
namespace GapKS
open MeasureTheory Set 
open scoped ENNReal
open AFEquality
variable {d : ℕ} {Ω : Type} [Fintype Ω] {x : Fin d}
  {r : Option (Fin d) → Option (Fin d) → Prop} (A : Catalogue x r Ω)
def Catalogue.coeff (j : ℕ) : ℝ := ∑ w : Ω, if A.off w = j then (1:ℝ) else 0
theorem Catalogue.coeffFormula (nu : (slice x r 1 0).Nonempty)
    (nt : (slice x r 0 1).Nonempty) (i j : ℕ) (e : i+j=d) :
    volumeDifferences (List.replicate i (sliceBody nu) ++ List.replicate j (sliceBody nt)) 0 =
      A.coeff j := by
  refine extract _ _ i j e A.off ?_ ?_
  · intro w
    have q := A.upper w none
    rw [Fintype.card_fin] at q
    unfold Catalogue.off
    omega
  · intro u t
    rw [bodySumVolume,A.sliceVolume (by positivity) (by positivity), Fintype.card_fin]
theorem coeffLog (i j m : ℕ) (e : i+j=m) {x : Fin (m+2)}
    {r : Option (Fin (m+2)) → Option (Fin (m+2)) → Prop} (D : Catalogue x r Ω)
    [Nonempty Ω] :
    D.coeff j * D.coeff (j+2) ≤ D.coeff (j+1) ^ 2 := by
  have nu : (slice x r 1 0).Nonempty := ⟨0,sliceZero x r zero_le_one⟩
  have nt : (slice x r 0 1).Nonempty := D.feasible
  let K := sliceBody nu
  let L := sliceBody nt
  let P := List.replicate i K
  let Q := List.replicate j L
  let C := (P++Q).get
  have len : (P++Q).length = m := by simp [P,Q,e]
  let F : Fin m → Body (m+2) := fun b => C (Fin.cast len.symm b)
  have ofn : List.ofFn F = P++Q := by
    apply List.ext_getElem
    · simp [len]
    intro k h k'
    rw [List.getElem_ofFn]
    rfl
  have k2 : afVolume K K F = D.coeff j / ((m+2).factorial : ℝ) := by
    unfold afVolume mixedVolume
    rw [List.ofFn_cons,List.ofFn_cons,ofn,← D.coeffFormula nu nt (i+2) j (by omega)]
    simp only [P,Q,List.replicate_succ,List.cons_append,K,L]
  have k1 : afVolume K L F = D.coeff (j+1) / ((m+2).factorial : ℝ) := by
    unfold afVolume mixedVolume
    rw [List.ofFn_cons,List.ofFn_cons,ofn,← D.coeffFormula nu nt (i+1) (j+1) (by omega)]
    rw [volumeDifferences_perm ((List.perm_middle (a:=L) (l₁:=P) (l₂:=Q)).symm.cons K)]
    simp only [P,Q,List.replicate_succ,List.cons_append,K,L]
  have k0 : afVolume L L F = D.coeff (j+2) / ((m+2).factorial : ℝ) := by
    unfold afVolume mixedVolume
    rw [List.ofFn_cons,List.ofFn_cons,ofn,← D.coeffFormula nu nt i (j+2) (by omega)]
    rw [volumeDifferences_perm ((List.perm_middle (a:=L) (l₁:=P) (l₂:=Q)).symm.cons L)]
    rw [volumeDifferences_perm (List.perm_middle (a:=L) (l₁:=P) (l₂:=L::Q)).symm]
    simp only [P,Q,List.replicate_succ,K,L]
  have af := alexandrov_fenchel m K L F
  rw [k2,k1,k0,div_mul_div_comm,div_pow,←sq] at af
  exact (div_le_div_iff_of_pos_right (by positivity)).mp af
end GapKS
end
end

section
namespace Resolution
open Balance
def distCount (W : List (List Nat)) (x y k : Nat) : Nat :=
  W.countP (fun w => decide (w.idxOf y = w.idxOf x+k))
def KS1984 : Prop :=
  ∀ (r : Nat → Nat → Prop) (labels : List Nat) (W : List (List Nat)),
    Strict r → Uniform r labels W →
    ∀ x ∈ labels, ∀ y ∈ labels, x ≠ y → ∀ k : Nat, 1 < k →
      distCount W x y (k-1) * distCount W x y (k+1) ≤ distCount W x y k ^ 2
end Resolution
end

section
noncomputable section
namespace GapKS
open Balance
variable {d x y : ℕ} {p : List ℕ} {r : ℕ → ℕ → Prop} {W : List (List ℕ)}
def book (C : Chart d p x y) (U : Balance.Uniform r p W) (w₀ : ↥(hits W x y)) :
    Catalogue C.root (C.pull r) ↥(hits W x y) where
  pos w i := w.val.idxOf (C.lab i)
  inj w := by
    intro i j h
    apply C.inj
    by_contra e
    have m := (hit_mem.mp w.property).1
    exact distinct_index (U.sees m (C.mem i)) (U.sees m (C.mem j)) e h
  upper w i := by
    have m := (hit_mem.mp w.property).1
    have b := List.idxOf_lt_length_of_mem (U.sees m (C.mem i))
    rw [Fintype.card_fin]
    rwa [(U.perm m).length_eq,C.size] at b
  xy w := by
    rw [C.first,C.last]
    exact (hit_mem.mp w.property).2
  extendsR w i j h := by
    have m := (hit_mem.mp w.property).1
    exact U.position m _ (U.sees m (C.mem i)) _ (U.sees m (C.mem j)) h
  unique v w h := by
    have a := U.perm (hit_mem.mp v.property).1
    have b := U.perm (hit_mem.mp w.property).1
    refine Subtype.ext (agree _ _ (a.nodup_iff.mpr U.points) (b.nodup_iff.mpr U.points)
      (a.trans b.symm) ?_)
    intro i hi j hj
    obtain ⟨k,rfl⟩ := C.onto i (a.subset hi)
    obtain ⟨l,rfl⟩ := C.onto j (a.subset hj)
    exact h k l
  realize z e h := by
    let f (i : ℕ) := z (Function.invFun C.lab i)
    have red (i) : f (C.lab i) = z i := congrArg z (Function.leftInverse_invFun C.inj i)
    have fx : f x = z (some C.root) := (congrArg f C.first.symm).trans (red _)
    have fy : f y = z none := (congrArg f C.last.symm).trans (red _)
    have mono : ∀ i ∈ p, ∀ j ∈ p, r i j → f i ≤ f j := by
      intro i hi j hj d
      obtain ⟨a,rfl⟩ := C.onto i hi
      obtain ⟨b,rfl⟩ := C.onto j hj
      rw [red,red]
      exact h _ _ d
    have hx : x ∈ p := C.first ▸ C.mem (some C.root)
    have hy : y ∈ p := C.last ▸ C.mem none
    obtain ⟨w,ord⟩ := sortedWord U w₀ f hx hy (by rwa [fx,fy]) mono
    refine ⟨w,?_⟩
    intro i j ij
    simpa only [red] using ord _ (C.mem i) _ (C.mem j) ij
theorem book_coeff (C : Chart d p x y) (U : Balance.Uniform r p W)
    (w₀ : ↥(hits W x y)) (j : ℕ) :
    (book C U w₀).coeff j = (Resolution.distCount W x y (j+1) : ℝ) := by
  let test (w : List ℕ) := w.idxOf y = w.idxOf x + (j+1)
  let score (w : List ℕ) := if test w then (1:ℝ) else 0
  have eq (w : ↥(hits W x y)) : (book C U w₀).off w = j ↔ test w.val := by
    have h := (hit_mem.mp w.property).2
    change w.val.idxOf (C.lab none) - w.val.idxOf (C.lab (some C.root)) -1 = j ↔ _
    rw [C.first,C.last]
    unfold test
    omega
  calc
    (book C U w₀).coeff j = ∑ w : ↥(hits W x y), score w.val := by
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [eq,score]
    _ = ∑ w ∈ hits W x y, score w := by
      exact (Finset.sum_subtype (hits W x y) (fun _ => Iff.rfl) score).symm
    _ = ((Finset.filter test (hits W x y)).card : ℝ) := Finset.sum_boole test _
    _ = (Resolution.distCount W x y (j+1) : ℝ) := by
      let g (w : List ℕ) := decide (w.idxOf y = w.idxOf x + (j+1))
      have a : Finset.filter test (hits W x y) = (W.filter g).toFinset := by
        ext w
        simp only [Finset.mem_filter,hit_mem,List.mem_toFinset,List.mem_filter,
          g,decide_eq_true_eq,test]
        constructor
        · exact fun h => ⟨h.1.1,h.2⟩
        · intro h
          exact ⟨⟨h.1,by omega⟩,h.2⟩
      rw [a,List.toFinset_card_of_nodup (U.unique.filter g)]
      unfold Resolution.distCount
      rw [List.countP_eq_length_filter]
end GapKS
end
end

section
namespace GapKS
open Balance Resolution
theorem kahn_saks : KS1984 := by
  intro r p W _ U x hx y hy ne k hk
  by_cases zero : distCount W x y (k+1) = 0
  · rw [zero,mul_zero]
    exact Nat.zero_le _
  have pos := Nat.pos_of_ne_zero zero
  obtain ⟨w,hw,g⟩ := List.countP_pos_iff.mp pos
  have eq : w.idxOf y = w.idxOf x + (k+1) := of_decide_eq_true g
  have ub := List.idxOf_lt_length_of_mem (U.sees hw hy)
  rw [(U.perm hw).length_eq] at ub
  let m := p.length-3
  let j := k-2
  obtain ⟨C⟩ := makeChart (d:=m+2) U.points hx hy ne (by unfold m;omega)
  let w₀ : ↥(hits W x y) := ⟨w,hit_mem.mpr ⟨hw,by omega⟩⟩
  let : Nonempty ↥(hits W x y) := ⟨w₀⟩
  have a := coeffLog (m-j) j m (by unfold m j;omega) (book C U w₀)
  rw [book_coeff,book_coeff,book_coeff,show j+2+1=k+1 by unfold j;omega,
      show j+1+1=k by unfold j;omega,show j+1=k-1 by unfold j;omega] at a
  exact_mod_cast a
end GapKS
end

theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H1_R1.H1 := by
  intro r p W ir tr nd un all
  exact GapKS.kahn_saks r p W ⟨ir,@tr⟩ ⟨nd,un,all⟩
