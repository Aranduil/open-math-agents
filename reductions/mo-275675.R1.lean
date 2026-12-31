import OMAStatements.S_mo_275675

/-!
# Planar configurations: connected components within labeled order types

The signs of the nonzero triangle determinants partition the configuration space into
clopen realization spaces. This gives the component sum without any isotopy assumption.
For at most nine points, path connectedness of the nonempty spaces converts the small
component counts into enumeration of realized labeled order types. At all sizes each
realized order type contributes at least one component, so a lower growth bound on
labeled order types gives the same lower bound on components.
-/

namespace OMA.R_mo_275675_R1

open OMA.S_mo_275675 Set
open scoped BigOperators Classical

private def orderFiber {n : ℕ} (s : OrientationPattern n) : Set (Configuration n) :=
  {p | orientationPattern p.val = s}

private lemma isClopen_sign {n : ℕ} (t : IncreasingTriple n) (b : Bool) :
    IsClopen {p : Configuration n |
      decide (0 < areaDet (p.val t.val.1) (p.val t.val.2.1) (p.val t.val.2.2)) = b} := by
  let det : Configuration n → ℝ := fun p =>
    areaDet (p.val t.val.1) (p.val t.val.2.1) (p.val t.val.2.2)
  have hpoint (i : Fin n) : Continuous (fun p : Configuration n => p.val i) :=
    (continuous_apply i : Continuous (fun f : Fin n → Point => f i)).comp continuous_subtype_val
  have hcont : Continuous det := by
    unfold det areaDet
    let hi := hpoint t.val.1
    let hj := hpoint t.val.2.1
    let hk := hpoint t.val.2.2
    exact ((hj.fst.sub hi.fst).mul (hk.snd.sub hi.snd)).sub
      ((hj.snd.sub hi.snd).mul (hk.fst.sub hi.fst))
  have hnegative : {p | det p < 0} = {p | 0 < det p}ᶜ := by
    ext p
    simp only [mem_ofPred_eq, mem_compl_iff]
    exact ⟨fun h => not_lt_of_ge h.le, fun h => lt_of_le_of_ne (le_of_not_gt h) (p.property t)⟩
  have hpos : IsClopen {p | 0 < det p} := by
    refine ⟨isOpen_compl_iff.mp ?_, isOpen_lt continuous_const hcont⟩
    rw [← hnegative]
    exact isOpen_lt hcont continuous_const
  cases b
  · simpa only [decide_eq_false_iff_not, compl_ofPred] using hpos.compl
  · simpa only [decide_eq_true_eq] using hpos

private lemma isClopen_orderFiber {n : ℕ} (s : OrientationPattern n) :
    IsClopen (orderFiber s) := by
  have heq : orderFiber s = ⋂ t : IncreasingTriple n,
      {p | decide (0 < areaDet (p.val t.val.1) (p.val t.val.2.1) (p.val t.val.2.2)) = s t} := by
    ext p
    simp only [orderFiber, mem_ofPred_eq, mem_iInter]
    exact ⟨fun h t => congrFun h t, funext⟩
  rw [heq]
  exact isClopen_iInter_of_finite (fun t => isClopen_sign t (s t))

private def orderFiberHomeomorph {n : ℕ} (s : OrientationPattern n) :
    orderFiber s ≃ₜ realization s where
  toFun p := ⟨p.val.val, p.val.property, p.property⟩
  invFun p := ⟨⟨p.val, p.property.1⟩, p.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private def componentCongr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : ConnectedComponents X ≃ ConnectedComponents Y where
  toFun := e.continuous.connectedComponentsMap
  invFun := e.symm.continuous.connectedComponentsMap
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    change ConnectedComponents.mk (e.symm (e x)) = ConnectedComponents.mk x
    rw [e.symm_apply_apply]
  right_inv c := by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    change ConnectedComponents.mk (e (e.symm y)) = ConnectedComponents.mk y
    rw [e.apply_symm_apply]

private noncomputable def componentDecomposition (n : ℕ) :
    ConnectedComponents (Configuration n) ≃
      Σ s : OrientationPattern n, ConnectedComponents (realization s) := by
  have hdisj : Pairwise (fun s t : OrientationPattern n => Disjoint (orderFiber s) (orderFiber t)) := by
    intro s t hst
    exact Set.disjoint_left.mpr (fun _ hs ht => hst (hs.symm.trans ht))
  have hcover : ⋃ s : OrientationPattern n, orderFiber s = univ :=
    iUnion_eq_univ_iff.mpr (fun p => ⟨orientationPattern p.val, rfl⟩)
  exact (ConnectedComponents.equivOfIsClopen isClopen_orderFiber hdisj hcover).trans
    (Equiv.sigmaCongrRight (fun s => componentCongr (orderFiberHomeomorph s)))

private lemma labeled_eq_sum (n : ℕ) :
    labeledTypeCount n = ∑ s : OrientationPattern n, if (realization s).Nonempty then 1 else 0 := by
  rw [labeledTypeCount, Nat.card_eq_fintype_card, Finset.sum_boole]
  exact Fintype.card_subtype _

private lemma has_realized_type (n : ℕ) : 0 < labeledTypeCount n := by
  let p : Fin n → Point := fun i => ((i.val : ℝ), (i.val : ℝ) ^ 2)
  have hp : GeneralPosition p := by
    rintro ⟨⟨i, j, k⟩, hij, hjk⟩
    have h₁ : (i.val : ℝ) < j.val := by exact_mod_cast hij
    have h₂ : (j.val : ℝ) < k.val := by exact_mod_cast hjk
    have hdet : areaDet (p i) (p j) (p k) =
        ((j.val : ℝ) - i.val) * ((k.val : ℝ) - i.val) * ((k.val : ℝ) - j.val) := by
      simp only [areaDet, p]
      ring
    change areaDet (p i) (p j) (p k) ≠ 0
    rw [hdet]
    exact (mul_pos (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr (h₁.trans h₂))) (sub_pos.mpr h₂)).ne'
  exact Finite.card_pos_iff.mpr ⟨⟨orientationPattern p, p, hp, rfl⟩⟩

/-- Each planar order-type realization has finitely many connected components. -/
def H1 : Prop :=
  ∀ (n : ℕ) (s : OrientationPattern n), Finite (ConnectedComponents (realization s))

/-- Small order types: path connectedness of nonempty realizations and their labeled counts. -/
def H2 : Prop :=
  (∀ (n : ℕ) (s : OrientationPattern n), n ≤ 9 →
    (realization s).Nonempty → IsPathConnected (realization s)) ∧
  (labeledTypeCount 3 = 2 ∧ labeledTypeCount 4 = 14 ∧ labeledTypeCount 5 = 264 ∧
    labeledTypeCount 6 = 11904 ∧ labeledTypeCount 7 = 1198560 ∧
    labeledTypeCount 8 = 257847120 ∧ labeledTypeCount 9 = 114950747520)

/-- Lower bound on the growth of realized labeled order types when adding a point. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (1 + n.choose 2 + n * (n - 2) + 3 * n.choose 4) * labeledTypeCount n ≤
      labeledTypeCount (n + 1)

/-- Asymptotic bounds use labeled order types below and all connected components above. -/
def H4 : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
    4 * (n : ℝ) * Real.log n - C * n ≤ Real.log (labeledTypeCount n : ℝ)) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
    Real.log (componentCount n : ℝ) ≤ 4 * (n : ℝ) * Real.log n + C * n)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_275675.main := by
  intro h₁ ⟨h₂, hcounts⟩ hgrowth ⟨h₅, h₆⟩
  have hsum (n : ℕ) :
      Finite (ConnectedComponents (Configuration n)) ∧ componentCount n =
        ∑ s : OrientationPattern n, Nat.card (ConnectedComponents (realization s)) := by
    let (s : OrientationPattern n) : Finite (ConnectedComponents (realization s)) := h₁ n s
    exact ⟨(componentDecomposition n).finite_iff.mpr inferInstance,
      (Nat.card_congr (componentDecomposition n)).trans Nat.card_sigma⟩
  have hsmall (n : ℕ) (hn : n ≤ 9) : componentCount n = labeledTypeCount n := by
    rw [(hsum n).2, labeled_eq_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : (realization s).Nonempty
    · rw [if_pos hs]
      let : ConnectedSpace (realization s) :=
        isConnected_iff_connectedSpace.mp ((h₂ n s hn hs).isConnected)
      exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
    · rw [if_neg hs]
      let : IsEmpty (realization s) := ⟨fun p => hs ⟨p.val, p.property⟩⟩
      let : IsEmpty (ConnectedComponents (realization s)) :=
        ConnectedComponents.isEmpty_iff_isEmpty.mpr inferInstance
      exact Nat.card_of_isEmpty
  have hle (n : ℕ) : labeledTypeCount n ≤ componentCount n := by
    rw [labeled_eq_sum, (hsum n).2]
    apply Finset.sum_le_sum
    intro s _
    by_cases hs : (realization s).Nonempty
    · rw [if_pos hs]
      let : Nonempty (realization s) := ⟨⟨hs.choose, hs.choose_spec⟩⟩
      let : Finite (ConnectedComponents (realization s)) := h₁ n s
      exact Finite.card_pos
    · rw [if_neg hs]
      exact Nat.zero_le _
  refine ⟨hsum, h₂, ?_, hgrowth, ?_⟩
  · simpa only [hsmall 3 (by decide), hsmall 4 (by decide), hsmall 5 (by decide),
      hsmall 6 (by decide), hsmall 7 (by decide), hsmall 8 (by decide), hsmall 9 (by decide)] using hcounts
  · obtain ⟨C, hC, hlow⟩ := h₅
    obtain ⟨D, hD, hupp⟩ := h₆
    refine ⟨max C D, hC.trans_le (le_max_left C D), fun n hn => ?_⟩
    have hlog : Real.log (labeledTypeCount n : ℝ) ≤ Real.log (componentCount n : ℝ) :=
      Real.log_le_log (by exact_mod_cast has_realized_type n) (by exact_mod_cast hle n)
    have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hCmax := mul_le_mul_of_nonneg_right (le_max_left C D) hn₀
    have hDmax := mul_le_mul_of_nonneg_right (le_max_right C D) hn₀
    rw [abs_le]
    constructor
    · linarith [hlow n hn]
    · linarith [hupp n hn]

end OMA.R_mo_275675_R1
